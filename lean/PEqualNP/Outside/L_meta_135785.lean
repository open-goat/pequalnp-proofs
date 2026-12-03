import Mathlib
import PEqualNP.Defs

-- The search started from the complement circuit in lean/PEqualNP/Outside/L_meta_65206.lean
-- at 3fc53a1c43e3ebeb30fa63900b2ba1d9fc776b4b and resynthesized its gates.
-- The finite verification follows the pattern in lean/PEqualNP/Outside/L_meta_115998.lean
-- at the same commit, with the witness and truth table replaced.
theorem PEqualNP.Outside.L_meta_135785 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [4, 7]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [13, 17]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [12, 19]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.not, [21]⟩], 22⟩
  refine ⟨C, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro g hg
    letI : DecidableEq PEqualNP.CircuitLowerBounds.GateOp :=
      PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    have all : C.gates.all (fun h => decide (h.op = .and ∨ h.op = .or ∨ h.op = .not) &&
        decide (h.inputs.length ≤ 2)) = true := by decide +kernel
    have fits := List.all_eq_true.mp all g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using fits.1, fits.2⟩
  · have all : ∀ k : Fin C.gates.length, (PEqualNP.MetaComplexity.NestedCover.gateAt C k.val).inputs.all
        (fun i => decide (i < 10 + k.val)) = true := by decide +kernel
    intro j hj i hi
    simpa using List.all_eq_true.mp (all ⟨j, hj⟩) i hi
