import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132558_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [13, 8]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132558_aux

theorem PEqualNP.Outside.L_meta_132558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233703715107569168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132558_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132558_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
