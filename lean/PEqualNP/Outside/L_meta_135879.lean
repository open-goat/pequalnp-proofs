import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135879

open PEqualNP.CircuitLowerBounds

-- The four intersections form the zero entries; the last gate complements their union.
def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [3, 16]⟩,
    ⟨.and, [18, 14]⟩,
    ⟨.and, [19, 13]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [24, 22]⟩,
    ⟨.or, [25, 23]⟩,
    ⟨.not, [26]⟩], 27⟩

lemma witness_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_135879

open PEqualNP.Outside.L_meta_135879 in
theorem PEqualNP.Outside.L_meta_135879 :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧
      C.size ≤ 16 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8417664589 (6 * i.val + j.val)) C) :=
  ⟨witness, witness_fan, by decide, by decide, by decide, by decide +kernel⟩
