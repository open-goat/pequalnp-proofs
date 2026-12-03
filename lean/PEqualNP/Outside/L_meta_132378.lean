import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132378_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [11]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132378_aux

theorem PEqualNP.Outside.L_meta_132378 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3612466412408979584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132378_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132378_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
