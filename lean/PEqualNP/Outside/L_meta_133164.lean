import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133164_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133164_aux

theorem PEqualNP.Outside.L_meta_133164 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835199900514165667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133164_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133164_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
