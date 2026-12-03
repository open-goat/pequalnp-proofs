import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135829_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [11, 3]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [14, 20]⟩, ⟨.or, [18, 17]⟩, ⟨.not, [23]⟩, ⟨.or, [21, 24]⟩, ⟨.or, [22, 25]⟩], 26⟩

theorem legal : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem fewNot : PEqualNP.NotBracket.notCount witness ≤ 1 := by decide

end PEqualNP.Outside.L_meta_135829_aux

theorem PEqualNP.Outside.L_meta_135829 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8847592269 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_135829_aux.witness, PEqualNP.Outside.L_meta_135829_aux.legal, ?_, PEqualNP.Outside.L_meta_135829_aux.fewNot, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide +kernel
