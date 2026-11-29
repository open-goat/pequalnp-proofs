import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80130_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 10]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [9, 17]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [20, 19]⟩, ⟨.or, [18, 23]⟩, ⟨.or, [3, 22]⟩, ⟨.and, [21, 25]⟩, ⟨.or, [24, 26]⟩], 27⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9316801350 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80130_aux

theorem PEqualNP.Outside.L_meta_80130 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9316801350 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80130_aux.main
