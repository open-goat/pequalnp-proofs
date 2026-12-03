import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132436_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [13, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132436_aux

theorem PEqualNP.Outside.L_meta_132436 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148804316876292288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132436_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132436_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
