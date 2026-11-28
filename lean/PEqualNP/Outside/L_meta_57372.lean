import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57372

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [6, 9]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [10, 15]⟩], 16⟩

theorem cm_fan : FanInTwo cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_size : cm.size ≤ 12 := by decide

theorem cm_ok : ∀ i j : Fin 6, cm.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198582 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57372

theorem PEqualNP.Outside.L_meta_57372 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198582 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57372.cm, PEqualNP.Outside.L_meta_57372.cm_fan, PEqualNP.Outside.L_meta_57372.cm_size, PEqualNP.Outside.L_meta_57372.cm_ok⟩
