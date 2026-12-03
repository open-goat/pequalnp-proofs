import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133079_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133079_aux

theorem PEqualNP.Outside.L_meta_133079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446683086684571658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133079_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133079_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
