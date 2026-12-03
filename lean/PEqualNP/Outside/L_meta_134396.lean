import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134396_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134396_aux

theorem PEqualNP.Outside.L_meta_134396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16492433504475300878 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_134396_aux.witness,
   by simp [PEqualNP.Outside.L_meta_134396_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
