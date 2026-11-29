import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72649

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.or, [18, 16]⟩,
    ⟨.or, [19, 17]⟩], 20⟩

theorem witnessMono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

end PEqualNP.Outside.L_meta_72649

theorem PEqualNP.Outside.L_meta_72649 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497903 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_72649.witness, PEqualNP.Outside.L_meta_72649.witnessMono, by decide +kernel, by decide, by decide +kernel⟩
