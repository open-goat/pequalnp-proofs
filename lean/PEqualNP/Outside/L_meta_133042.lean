import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133042_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133042_aux

theorem PEqualNP.Outside.L_meta_133042 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339271381824766047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133042_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133042_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
