import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76264_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [18, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [2, 23]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [5, 25]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 26]⟩], 30⟩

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
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15323271515 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76264_aux

theorem PEqualNP.Outside.L_meta_76264 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15323271515 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76264_aux.main
