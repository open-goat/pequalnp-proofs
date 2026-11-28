import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58415

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [9, 17]⟩, ⟨.or, [16, 18]⟩], 19⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem solve : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115516 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_58415

theorem PEqualNP.Outside.L_meta_58415 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115516 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_58415.solve
