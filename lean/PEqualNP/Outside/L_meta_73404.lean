import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73404

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def witness : List Gate :=
  [⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [0, 11]⟩,
   ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [12, 14]⟩,
   ⟨GateOp.not, [16, 17]⟩, ⟨GateOp.and, [18, 17]⟩]

theorem witnessFanIn : FanInTwo ⟨witness, 19⟩ := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witnessReadsBack : ReadsBack 10 ⟨witness, 19⟩ := by
  intro j hj i hi
  have hj10 : j < 10 := by
    simpa [Circuit.size, witness] using hj
  interval_cases j <;> simp [gateAt, witness] at hi ⊢ <;> omega

end PEqualNP.Outside.L_meta_73404

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_meta_73404 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 10 ∧
      PEqualNP.Represents.Represents
        (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689961 (5 * i.val + j.val)) C := by
  refine ⟨⟨PEqualNP.Outside.L_meta_73404.witness, 19⟩, ?_, ?_, ?_, ?_⟩
  · exact PEqualNP.Outside.L_meta_73404.witnessFanIn
  · exact PEqualNP.Outside.L_meta_73404.witnessReadsBack
  · decide
  · decide +kernel
