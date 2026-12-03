import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132411_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132411_aux

theorem PEqualNP.Outside.L_meta_132411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527180724644610132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132411_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132411_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
