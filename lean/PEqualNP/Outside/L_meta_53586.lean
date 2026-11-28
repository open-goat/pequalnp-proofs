import PEqualNP.Defs.Represents

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit53586 : Circuit :=
  ⟨[
    ⟨.or, [6, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [3, 17]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [19, 18]⟩
  ], 20⟩

theorem L_meta_53586 :
    PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (904045 : ℕ).testBit (6 * u.val + v.val)) 11 := by
  refine ⟨circuit53586, ?_, by decide +kernel, by decide +kernel⟩
  simp [Monotone2, circuit53586]

end PEqualNP.Outside
