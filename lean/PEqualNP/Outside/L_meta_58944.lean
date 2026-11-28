import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_58944 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344505 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨{
    gates :=
      Gate.mk GateOp.or (List.cons 0 (List.cons 4 List.nil)) ::
      Gate.mk GateOp.or (List.cons 1 (List.cons 2 List.nil)) ::
      Gate.mk GateOp.or (List.cons 1 (List.cons 3 List.nil)) ::
      Gate.mk GateOp.or (List.cons 2 (List.cons 6 List.nil)) ::
      Gate.mk GateOp.or (List.cons 6 (List.cons 8 List.nil)) ::
      Gate.mk GateOp.not (List.cons 7 List.nil) ::
      Gate.mk GateOp.and (List.cons 0 (List.cons 11 List.nil)) ::
      Gate.mk GateOp.not (List.cons 9 List.nil) ::
      Gate.mk GateOp.and (List.cons 1 (List.cons 13 List.nil)) ::
      Gate.mk GateOp.not (List.cons 10 List.nil) ::
      Gate.mk GateOp.and (List.cons 2 (List.cons 15 List.nil)) ::
      Gate.mk GateOp.and (List.cons 3 (List.cons 4 List.nil)) ::
      Gate.mk GateOp.or (List.cons 12 (List.cons 14 List.nil)) ::
      Gate.mk GateOp.or (List.cons 16 (List.cons 17 List.nil)) ::
      Gate.mk GateOp.or (List.cons 18 (List.cons 19 List.nil)) ::
      List.nil
    output := 20
  }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
