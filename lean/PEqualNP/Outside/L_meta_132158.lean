import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132158_aux

theorem PEqualNP.Outside.L_meta_132158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17725981216081922762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132158_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132158_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
