import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148303_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [9, 8]⟩], 10⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem s0 : C0.size ≤ 5 := by decide

theorem e0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18446744073709341900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_148303_aux

open PEqualNP.Outside.L_meta_148303_aux in
theorem PEqualNP.Outside.L_meta_148303 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709341900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨C0, m0, s0, e0⟩
