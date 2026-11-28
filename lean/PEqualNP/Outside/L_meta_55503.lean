import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55503

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 10]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩], 16⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem solve : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311723 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_55503

theorem PEqualNP.Outside.L_meta_55503 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311723 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_55503.solve
