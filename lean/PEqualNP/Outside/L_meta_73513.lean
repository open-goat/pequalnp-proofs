import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_meta_73513 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724975 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [4, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 11]⟩,
      ⟨.or, [10, 12]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 14]⟩,
      ⟨.not, [2]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [15, 17]⟩,
      ⟨.or, [9, 18]⟩, ⟨.not, [19]⟩, ⟨.or, [13, 20]⟩,
      ⟨.not, [21]⟩], 22⟩
  refine ⟨C, ?_, ?_, by decide +kernel, ?_⟩
  · intro g hg
    letI : DecidableEq PEqualNP.CircuitLowerBounds.GateOp :=
      PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    have all : C.gates.all (fun h =>
        decide (h.op = .and ∨ h.op = .or ∨ h.op = .not) &&
        decide (h.inputs.length ≤ 2)) = true := by decide +kernel
    have fits := List.all_eq_true.mp all g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using fits.1, fits.2⟩
  · have all : ∀ k : Fin C.gates.length,
        (PEqualNP.MetaComplexity.NestedCover.gateAt C k.val).inputs.all
          (fun i => decide (i < 10 + k.val)) = true := by decide +kernel
    intro j hj i hi
    simpa using List.all_eq_true.mp (all ⟨j, hj⟩) i hi
  · decide +kernel
