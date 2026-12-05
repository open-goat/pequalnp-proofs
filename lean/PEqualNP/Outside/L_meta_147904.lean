import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147904 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17343362169041846272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
