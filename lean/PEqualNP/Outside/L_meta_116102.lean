import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116102_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      { op := GateOp.and, inputs := [9, 4] },
      { op := GateOp.or, inputs := [0, 7] },
      { op := GateOp.or, inputs := [6, 1] },
      { op := GateOp.or, inputs := [5, 2] },
      { op := GateOp.or, inputs := [12, 13] },
      { op := GateOp.and, inputs := [11, 14] },
      { op := GateOp.or, inputs := [10, 15] },
      { op := GateOp.or, inputs := [13, 8] },
      { op := GateOp.or, inputs := [3, 6] },
      { op := GateOp.and, inputs := [17, 18] },
      { op := GateOp.or, inputs := [16, 19] }
    ],
    output := 20 }

theorem ckt_mono : PEqualNP.MetaComplexity.FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ckt_back : NestedCover.ReadsBack 10 ckt := by
  unfold NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_116102_aux

theorem PEqualNP.Outside.L_meta_116102 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17078403 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_116102_aux.ckt, PEqualNP.Outside.L_meta_116102_aux.ckt_mono, PEqualNP.Outside.L_meta_116102_aux.ckt_back, by decide, ?_⟩
  decide +kernel
