import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133015_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [14, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133015_aux

theorem PEqualNP.Outside.L_meta_133015 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12804209488532975631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133015_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133015_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
