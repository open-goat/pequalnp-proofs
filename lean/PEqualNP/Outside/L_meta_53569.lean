import PEqualNP.Defs.Represents

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit53569 : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [19, 18]⟩
  ], 20⟩

theorem L_meta_53569 :
    PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (848892 : ℕ).testBit (6 * u.val + v.val)) 11 := by
  refine ⟨circuit53569, ?_, by decide +kernel, by decide +kernel⟩
  simp [Monotone2, circuit53569]

end PEqualNP.Outside
