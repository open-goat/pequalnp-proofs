import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133139_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [11]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 8]⟩], 18⟩

end PEqualNP.Outside.L_meta_133139_aux

theorem PEqualNP.Outside.L_meta_133139 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299225719389532288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133139_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133139_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
