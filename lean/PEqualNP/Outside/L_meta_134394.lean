import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134394_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [10]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134394_aux

theorem PEqualNP.Outside.L_meta_134394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6859931331659361440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_134394_aux.witness,
   by simp [PEqualNP.Outside.L_meta_134394_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
