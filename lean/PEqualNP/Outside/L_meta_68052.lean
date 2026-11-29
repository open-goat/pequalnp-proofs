import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68052_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [15, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [17, 2]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [24, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [28, 11]⟩, ⟨.and, [1, 29]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [31, 20]⟩, ⟨.or, [32, 23]⟩, ⟨.or, [33, 27]⟩, ⟨.or, [34, 30]⟩], 35⟩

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
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25604348889 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68052_aux

theorem PEqualNP.Outside.L_meta_68052 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25604348889 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68052_aux.main
