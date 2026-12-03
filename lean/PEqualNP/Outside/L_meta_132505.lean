import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132505_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132505_aux

theorem PEqualNP.Outside.L_meta_132505 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5791418353616666624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132505_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132505_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
