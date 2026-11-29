import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62542_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [1, 7] },
      { op := GateOp.or, inputs := [5, 8] },
      { op := GateOp.and, inputs := [4, 11] },
      { op := GateOp.or, inputs := [0, 10] },
      { op := GateOp.or, inputs := [3, 5] },
      { op := GateOp.and, inputs := [13, 14] },
      { op := GateOp.or, inputs := [2, 6] },
      { op := GateOp.or, inputs := [10, 14] },
      { op := GateOp.and, inputs := [16, 17] },
      { op := GateOp.or, inputs := [15, 18] },
      { op := GateOp.or, inputs := [12, 19] }
    ],
    output := 20 }

theorem ckt_mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ckt_back : NestedCover.ReadsBack 10 ckt := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem ckt_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9639009 (5 * i.val + j.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_62542_aux

theorem PEqualNP.Outside.L_meta_62542 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9639009 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_62542_aux.ckt, PEqualNP.Outside.L_meta_62542_aux.ckt_mono, PEqualNP.Outside.L_meta_62542_aux.ckt_back, by decide, PEqualNP.Outside.L_meta_62542_aux.ckt_rep⟩
