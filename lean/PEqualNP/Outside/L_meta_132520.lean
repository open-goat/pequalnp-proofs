import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132520_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_132520_aux

theorem PEqualNP.Outside.L_meta_132520 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17051930702149820471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132520_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132520_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
