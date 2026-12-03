import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133000_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133000_aux

theorem PEqualNP.Outside.L_meta_133000 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611451308128087948 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133000_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133000_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
