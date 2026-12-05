import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153722 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708489404362588245 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [0]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 5]⟩,
      ⟨.not, [3]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [12, 11]⟩], 13⟩
  refine ⟨circuit, ?_, ?_, ?_⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
