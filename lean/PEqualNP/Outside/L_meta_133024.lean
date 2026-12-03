import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133024_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133024_aux

theorem PEqualNP.Outside.L_meta_133024 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13814815017426507088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133024_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133024_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
