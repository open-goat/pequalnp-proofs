import PEqualNP.Defs
import Mathlib.Tactic.IntervalCases

namespace PEqualNP.Outside.L_meta_73925

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨.or, [5,7]⟩,
      ⟨.or, [10,8]⟩,
      ⟨.and, [0,11]⟩,
      ⟨.or, [6,7]⟩,
      ⟨.or, [13,8]⟩,
      ⟨.and, [1,14]⟩,
      ⟨.or, [5,6]⟩,
      ⟨.or, [16,7]⟩,
      ⟨.or, [17,8]⟩,
      ⟨.and, [2,18]⟩,
      ⟨.or, [16,9]⟩,
      ⟨.and, [3,20]⟩,
      ⟨.or, [17,9]⟩,
      ⟨.and, [4,22]⟩,
      ⟨.or, [12,15]⟩,
      ⟨.or, [24,19]⟩,
      ⟨.or, [25,21]⟩,
      ⟨.or, [26,23]⟩],
    output := 27 }

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem valid :
  PEqualNP.MetaComplexity.Monotone2 witness ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness ∧
  witness.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755661 (5 * i.val + j.val)) witness := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · intro j hj
    change j < 18 at hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, witness]

end PEqualNP.Outside.L_meta_73925

theorem PEqualNP.Outside.L_meta_73925 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755661 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73925.witness, PEqualNP.Outside.L_meta_73925.valid⟩
