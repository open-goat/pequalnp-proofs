import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148578

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_148578

theorem PEqualNP.Outside.L_meta_148578 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835269986148417536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
