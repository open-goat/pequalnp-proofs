import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134060

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  PEqualNP.CircuitLowerBounds.Circuit.mk [⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 17]⟩] 18

private lemma h64 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    wit.eval [b0, b1, b2, b3, b4, b5] =
      (18401707503240824904 : ℕ).testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) := by
  decide +kernel

private lemma hidx (x : Fin 6 → Bool) :
    PEqualNP.MetaComplexity.tableIndex x =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) + (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
  simp [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]

private lemma hof (x : Fin 6 → Bool) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
  simp [List.ofFn_succ]

theorem prove_upper :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401707503240824904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, ?_⟩
  intro x
  dsimp only
  rw [hof, hidx]
  exact h64 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_134060

theorem PEqualNP.Outside.L_meta_134060 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401707503240824904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Outside.L_meta_134060.prove_upper
