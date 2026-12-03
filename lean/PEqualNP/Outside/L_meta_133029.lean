import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133029_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_133029_aux

theorem PEqualNP.Outside.L_meta_133029 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370130922084861952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133029_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133029_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
