import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132236_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132236_aux

theorem PEqualNP.Outside.L_meta_132236 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12144423322624525059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132236_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132236_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
