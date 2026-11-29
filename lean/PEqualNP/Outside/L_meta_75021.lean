import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_75021

def theCircuit : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [6, 7]⟩
      , ⟨GateOp.and, [1, 6]⟩
      , ⟨GateOp.and, [2, 10]⟩
      , ⟨GateOp.and, [3, 8]⟩
      , ⟨GateOp.or, [5, 4]⟩
      , ⟨GateOp.or, [14, 11]⟩
      , ⟨GateOp.or, [15, 12]⟩
      , ⟨GateOp.or, [16, 13]⟩ ]
    output := 17 }

end PEqualNP.Outside.L_meta_75021

theorem PEqualNP.Outside.L_meta_75021 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808033 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_75021.theCircuit, ?_, ?_, ?_, ?_⟩
  · intro g hg
    letI : DecidableEq GateOp := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    simp only [PEqualNP.Outside.L_meta_75021.theCircuit, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro j hj i hi
    have hj8 : j < 8 := by
      simpa [PEqualNP.Outside.L_meta_75021.theCircuit] using hj
    interval_cases j <;>
      (simp [PEqualNP.Outside.L_meta_75021.theCircuit, gateAt] at hi
       rcases hi with rfl | rfl <;> omega)
  · decide
  · decide
