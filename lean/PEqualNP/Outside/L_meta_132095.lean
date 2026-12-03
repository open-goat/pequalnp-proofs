import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132095_aux

theorem PEqualNP.Outside.L_meta_132095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12306273761212499200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132095_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132095_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
