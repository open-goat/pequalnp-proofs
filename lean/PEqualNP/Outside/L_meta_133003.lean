import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133003_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [13]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133003_aux

theorem PEqualNP.Outside.L_meta_133003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444764336308123511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133003_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133003_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
