import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66460

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [1, 16]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [12, 18]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [12, 20]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.and, [13, 9]⟩,
    ⟨GateOp.and, [19, 10]⟩,
    ⟨GateOp.and, [17, 11]⟩,
    ⟨GateOp.or, [21, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

theorem witness_monotone2 : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [witness, PEqualNP.MetaComplexity.Monotone2]

theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  decide

theorem witness_size : witness.size ≤ 19 := by
  decide

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36790184501 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_66460

theorem PEqualNP.Outside.L_meta_66460 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36790184501 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66460.witness,
    PEqualNP.Outside.L_meta_66460.witness_monotone2,
    PEqualNP.Outside.L_meta_66460.witness_readsBack,
    PEqualNP.Outside.L_meta_66460.witness_size,
    PEqualNP.Outside.L_meta_66460.witness_represents⟩
