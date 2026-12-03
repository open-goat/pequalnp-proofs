import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133039_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133039_aux

theorem PEqualNP.Outside.L_meta_133039 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12254294584635227388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133039_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133039_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
