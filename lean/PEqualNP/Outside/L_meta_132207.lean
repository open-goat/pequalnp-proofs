import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132207_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132207_aux

theorem PEqualNP.Outside.L_meta_132207 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4933672496776323072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132207_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132207_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
