import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133027_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 9]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133027_aux

theorem PEqualNP.Outside.L_meta_133027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746975829142931978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133027_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133027_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
