import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132544_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [6]⟩, ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132544_aux

theorem PEqualNP.Outside.L_meta_132544 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961072112545535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132544_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132544_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
