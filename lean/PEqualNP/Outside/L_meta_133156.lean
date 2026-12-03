import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133156_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_133156_aux

theorem PEqualNP.Outside.L_meta_133156 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835270258929402863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133156_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133156_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
