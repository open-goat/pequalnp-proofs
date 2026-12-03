import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135824

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [4, 9]⟩,
    ⟨.or, [14, 3]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [16, 2]⟩,
    ⟨.or, [17, 7]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [19, 5]⟩,
    ⟨.or, [20, 11]⟩, ⟨.not, [17]⟩, ⟨.and, [12, 21]⟩,
    ⟨.and, [15, 18]⟩, ⟨.and, [13, 22]⟩, ⟨.or, [23, 24]⟩,
    ⟨.or, [26, 25]⟩], 27⟩

end PEqualNP.Outside.L_meta_135824

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_135824 :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧
      C.size ≤ 16 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5760582255 (6 * i.val + j.val)) C) := by
  refine ⟨L_meta_135824.witness, ?_, by decide +kernel, by decide +kernel,
    by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, L_meta_135824.witness]
