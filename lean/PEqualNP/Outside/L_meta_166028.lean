import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166028_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [4, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_166028_aux

theorem PEqualNP.Outside.L_meta_166028 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027773184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_166028_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166028_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
