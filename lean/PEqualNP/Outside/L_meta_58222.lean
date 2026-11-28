import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58222

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [13, 15]⟩], 16⟩

theorem cm_fan : FanInTwo cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_size : cm.size ≤ 13 := by decide

theorem cm_ok : ∀ i j : Fin 6, cm.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551465 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58222

theorem PEqualNP.Outside.L_meta_58222 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551465 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58222.cm, PEqualNP.Outside.L_meta_58222.cm_fan, PEqualNP.Outside.L_meta_58222.cm_size, PEqualNP.Outside.L_meta_58222.cm_ok⟩
