import PEqualNP.Defs.Represents

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def circuit53582 : Circuit :=
  ⟨[
    ⟨.or, [4, 9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [3, 17]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.or, [19, 18]⟩
  ], 20⟩

theorem L_meta_53582 :
    PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (902973 : ℕ).testBit (6 * u.val + v.val)) 11 := by
  refine ⟨circuit53582, ?_, by decide +kernel, by decide +kernel⟩
  simp [Monotone2, circuit53582]

end PEqualNP.Outside
