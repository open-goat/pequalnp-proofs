import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65868

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [19, 20]⟩], 21⟩

theorem mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h|h|h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  decide

end PEqualNP.Outside.L_meta_65868

theorem PEqualNP.Outside.L_meta_65868 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20421764 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65868.witness, PEqualNP.Outside.L_meta_65868.mono, PEqualNP.Outside.L_meta_65868.reads, by decide, by decide⟩
