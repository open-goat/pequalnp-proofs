import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_meta_73407 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689991 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [10, 12]⟩,
      ⟨.or, [8, 9]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [0, 7]⟩,
      ⟨.or, [1, 2]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [17, 20]⟩,
      ⟨.and, [16, 21]⟩, ⟨.or, [13, 22]⟩, ⟨.not, [23]⟩], 24⟩
  refine ⟨C, ?_, ?_, by decide +kernel, ?_⟩
  · intro g hg
    letI : DecidableEq PEqualNP.CircuitLowerBounds.GateOp :=
      PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    have all : C.gates.all (fun h => decide (h.op = .and ∨ h.op = .or ∨ h.op = .not) &&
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
