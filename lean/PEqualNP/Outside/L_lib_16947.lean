import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16947 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17655733439758713032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [13, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
