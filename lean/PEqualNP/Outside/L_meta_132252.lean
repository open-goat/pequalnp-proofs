import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132252_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [12]⟩, ⟨.not, [11]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132252_aux

theorem PEqualNP.Outside.L_meta_132252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12823353360433659903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132252_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132252_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
