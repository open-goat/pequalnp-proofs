import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132477_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [14, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132477_aux

theorem PEqualNP.Outside.L_meta_132477 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446516406685999585 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132477_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132477_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
