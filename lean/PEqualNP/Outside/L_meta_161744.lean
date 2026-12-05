import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161744 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (255790860 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.not, [7]⟩,
      ⟨.and, [8, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [11, 10]⟩], 12⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
