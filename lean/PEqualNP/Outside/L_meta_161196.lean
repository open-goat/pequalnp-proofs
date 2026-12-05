import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161196

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_161196

theorem PEqualNP.Outside.L_meta_161196 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692905217 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
