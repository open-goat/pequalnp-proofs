import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133049_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [9]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [14, 1]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133049_aux

theorem PEqualNP.Outside.L_meta_133049 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14609900129700850210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133049_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133049_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
