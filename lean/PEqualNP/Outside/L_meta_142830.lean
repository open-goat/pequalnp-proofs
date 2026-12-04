import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142830_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.not, [9]⟩], 10⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem s0 : C0.size ≤ 5 := by decide

theorem e0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (6125270432410064129 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_142830_aux

open PEqualNP.Outside.L_meta_142830_aux in
theorem PEqualNP.Outside.L_meta_142830 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125270432410064129 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨C0, m0, s0, e0⟩
