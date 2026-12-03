import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132421_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132421_aux

theorem PEqualNP.Outside.L_meta_132421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70951111678199944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132421_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132421_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
