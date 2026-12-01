import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123467

open PEqualNP.CircuitLowerBounds

/-- A circuit of six gates (one NOT) for the table, found by exhaustive search. -/
def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [12, 9]⟩,
    ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [11, 14]⟩], 15⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  decide +kernel

theorem witness_size : witness.size ≤ 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400737 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_123467

theorem PEqualNP.Outside.L_meta_123467 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400737 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_123467.witness, PEqualNP.Outside.L_meta_123467.witness_fanInTwo,
    PEqualNP.Outside.L_meta_123467.witness_readsBack, PEqualNP.Outside.L_meta_123467.witness_size,
    PEqualNP.Outside.L_meta_123467.witness_represents⟩
