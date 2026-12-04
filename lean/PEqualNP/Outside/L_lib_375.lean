import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_375 :
  ∀ (N : ℕ) (rho : ℕ → Option Bool) (C : PEqualNP.CircuitLowerBounds.Circuit)
      (marked : Finset (Fin C.gates.length)),
    let vals := (PEqualNP.SyntacticFold.pass N rho C).2
    (∀ j ∈ marked,
      let g := C.gates.get j
      (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
      ∃ a b : ℕ, g.inputs = [a, b] ∧ a < N + j.val ∧ b < N + j.val ∧
        ∃ bit : Bool,
          vals.getD a (PEqualNP.SyntacticFold.Val.const false) =
            PEqualNP.SyntacticFold.Val.const bit ∨
          vals.getD b (PEqualNP.SyntacticFold.Val.const false) =
            PEqualNP.SyntacticFold.Val.const bit) →
    (PEqualNP.SyntacticFold.pass N rho C).1.length + marked.card ≤ C.gates.length := by
  decide +kernel
