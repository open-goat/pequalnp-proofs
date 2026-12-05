import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159050

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [5, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_159050

open PEqualNP.Outside.L_meta_159050 in
theorem PEqualNP.Outside.L_meta_159050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18415217845510078223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
