import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58125

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [11, 15]⟩], 16⟩

theorem cm_fan : FanInTwo cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_size : cm.size ≤ 13 := by decide

theorem cm_ok : ∀ i j : Fin 6, cm.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375607 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58125

theorem PEqualNP.Outside.L_meta_58125 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375607 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58125.cm, PEqualNP.Outside.L_meta_58125.cm_fan, PEqualNP.Outside.L_meta_58125.cm_size, PEqualNP.Outside.L_meta_58125.cm_ok⟩
