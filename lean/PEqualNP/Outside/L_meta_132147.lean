import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132147_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132147_aux

theorem PEqualNP.Outside.L_meta_132147 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (940994210910196992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132147_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132147_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
