import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132997_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132997_aux

theorem PEqualNP.Outside.L_meta_132997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131837276352105642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132997_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132997_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
