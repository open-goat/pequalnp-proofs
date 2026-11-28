import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57440

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cm : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [14, 15]⟩], 16⟩

theorem cm_fan : FanInTwo cm := by
  intro g hg
  simp only [cm, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cm_size : cm.size ≤ 12 := by decide

theorem cm_ok : ∀ i j : Fin 6, cm.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311214 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57440

theorem PEqualNP.Outside.L_meta_57440 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311214 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57440.cm, PEqualNP.Outside.L_meta_57440.cm_fan, PEqualNP.Outside.L_meta_57440.cm_size, PEqualNP.Outside.L_meta_57440.cm_ok⟩
