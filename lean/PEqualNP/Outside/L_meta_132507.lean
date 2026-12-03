import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132507_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 10]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132507_aux

theorem PEqualNP.Outside.L_meta_132507 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608630465711034304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132507_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132507_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
