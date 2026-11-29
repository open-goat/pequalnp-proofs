import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80166_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.and, [0, 9]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [25, 15]⟩, ⟨.or, [26, 18]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 24]⟩], 29⟩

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
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1725149768 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80166_aux

theorem PEqualNP.Outside.L_meta_80166 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1725149768 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80166_aux.main
