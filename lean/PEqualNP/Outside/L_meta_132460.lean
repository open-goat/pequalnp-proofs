import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132460_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132460_aux

theorem PEqualNP.Outside.L_meta_132460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17164250328398626837 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132460_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132460_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
