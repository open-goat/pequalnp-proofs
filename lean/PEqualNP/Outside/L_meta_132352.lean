import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132352_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [14]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_132352_aux

theorem PEqualNP.Outside.L_meta_132352 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12681860936986535796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132352_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132352_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
