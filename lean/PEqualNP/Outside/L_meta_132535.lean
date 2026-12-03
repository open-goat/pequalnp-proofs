import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132535_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [12, 4]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 11]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132535_aux

theorem PEqualNP.Outside.L_meta_132535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361693164156222980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132535_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132535_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
