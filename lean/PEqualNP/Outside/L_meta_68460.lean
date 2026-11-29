import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68460

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.and, [3, 14]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.and, [5, 18]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

theorem witness_monotone2 : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [witness, PEqualNP.MetaComplexity.Monotone2]

theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  decide

theorem witness_size : witness.size ≤ 18 := by
  decide

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15985091105 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_68460

theorem PEqualNP.Outside.L_meta_68460 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15985091105 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68460.witness,
    PEqualNP.Outside.L_meta_68460.witness_monotone2,
    PEqualNP.Outside.L_meta_68460.witness_readsBack,
    PEqualNP.Outside.L_meta_68460.witness_size,
    PEqualNP.Outside.L_meta_68460.witness_represents⟩
