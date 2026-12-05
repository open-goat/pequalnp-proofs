import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160221

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_160221

theorem PEqualNP.Outside.L_meta_160221 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574251045037056000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
