import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72274 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658497 (5 * i.val + j.val)) C) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 2]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.or, [11, 8]⟩,
      ⟨.not, [1]⟩,
      ⟨.or, [3, 4]⟩,
      ⟨.and, [10, 12]⟩,
      ⟨.and, [5, 13]⟩,
      ⟨.and, [14, 9]⟩,
      ⟨.and, [3, 6]⟩,
      ⟨.and, [4, 7]⟩,
      ⟨.or, [15, 16]⟩,
      ⟨.or, [17, 18]⟩,
      ⟨.or, [20, 21]⟩,
      ⟨.or, [22, 19]⟩], 23⟩
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [circuit, PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff]
  · intro j hj wire hwire
    have bound : j < 14 := by simpa [circuit] using hj
    interval_cases j <;>
      simp [circuit, PEqualNP.MetaComplexity.NestedCover.gateAt] at hwire <;> omega
