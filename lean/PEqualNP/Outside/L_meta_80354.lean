import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80354

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [2, 16]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.and, [3, 19]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [4, 21]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [12, 23]⟩, ⟨GateOp.and, [5, 24]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [26, 17]⟩, ⟨GateOp.or, [27, 20]⟩, ⟨GateOp.or, [28, 22]⟩, ⟨GateOp.or, [29, 25]⟩], 30⟩

theorem witness_gates : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 12 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65111611418 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_80354

theorem PEqualNP.Outside.L_meta_80354 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65111611418 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80354.witness,
   PEqualNP.Outside.L_meta_80354.witness_gates,
   PEqualNP.Outside.L_meta_80354.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_80354.witness_rep⟩
