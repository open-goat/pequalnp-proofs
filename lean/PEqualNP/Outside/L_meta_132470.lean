import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132470_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [13, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132470_aux

theorem PEqualNP.Outside.L_meta_132470 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9839764704422365327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132470_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132470_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
