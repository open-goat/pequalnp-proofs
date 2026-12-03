import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132423_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [12, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [14, 0]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132423_aux

theorem PEqualNP.Outside.L_meta_132423 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11719107997089988604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132423_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132423_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
