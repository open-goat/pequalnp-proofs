import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62874

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.and, [17, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787969 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62874

theorem PEqualNP.Outside.L_meta_62874 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787969 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_62874.witness, PEqualNP.Outside.L_meta_62874.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_62874.witness_represents⟩
