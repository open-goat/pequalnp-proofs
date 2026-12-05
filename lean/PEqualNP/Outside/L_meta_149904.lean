import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149904 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12285969866803904512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 0]⟩,
      ⟨.or, [1, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [10, 9]⟩], 11⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
