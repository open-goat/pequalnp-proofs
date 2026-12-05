import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161910

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_161910

theorem PEqualNP.Outside.L_meta_161910 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348130476097859776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
