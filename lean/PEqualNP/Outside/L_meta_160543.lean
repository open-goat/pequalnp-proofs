import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160543

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_160543

theorem PEqualNP.Outside.L_meta_160543 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430888811413311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
