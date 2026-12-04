import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139264_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 9]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139264_aux

theorem PEqualNP.Outside.L_meta_139264 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18421975047387783347 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact ⟨PEqualNP.Outside.L_meta_139264_aux.C0, PEqualNP.Outside.L_meta_139264_aux.fan, by decide, by decide +kernel⟩
