import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132390_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [14, 6]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132390_aux

theorem PEqualNP.Outside.L_meta_132390 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17903963733260443680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132390_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132390_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
