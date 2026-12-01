import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123467

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit := ⟨
  [⟨GateOp.or, [5, 1]⟩,
   ⟨GateOp.or, [1, 0]⟩,
   ⟨GateOp.and, [9, 11]⟩,
   ⟨GateOp.not, [12]⟩,
   ⟨GateOp.or, [10, 9]⟩,
   ⟨GateOp.and, [14, 13]⟩], 15⟩

theorem fanin : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : NestedCover.ReadsBack 10 C := by
  decide

theorem size : C.size ≤ 6 := by
  simp [C, Circuit.size]

theorem rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400737 (5 * i.val + j.val)) C := by
  decide

end PEqualNP.Outside.L_meta_123467

theorem PEqualNP.Outside.L_meta_123467 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400737 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_123467.C,
    PEqualNP.Outside.L_meta_123467.fanin,
    PEqualNP.Outside.L_meta_123467.reads,
    PEqualNP.Outside.L_meta_123467.size,
    PEqualNP.Outside.L_meta_123467.rep⟩
