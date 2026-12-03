import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133025_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [14, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133025_aux

theorem PEqualNP.Outside.L_meta_133025 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423007455850375253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133025_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133025_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
