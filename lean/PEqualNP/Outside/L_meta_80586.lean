import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80586

open PEqualNP.CircuitLowerBounds

-- Circuit from lean/PEqualNP/Outside/L_meta_68560.lean at
-- 742f62df2a35b2e8dddd9e9b1945dbe095b7694a. Its exact size is 19.
private def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [11, 16]⟩,
    ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.and, [18, 21]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.and, [14, 22]⟩, ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [4, 25]⟩, ⟨GateOp.or, [27, 28]⟩, ⟨GateOp.or, [26, 29]⟩], 30⟩

end PEqualNP.Outside.L_meta_80586

open PEqualNP.Outside.L_meta_80586 in
theorem PEqualNP.Outside.L_meta_80586 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57969921678 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
