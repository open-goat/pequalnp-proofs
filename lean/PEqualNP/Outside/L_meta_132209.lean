import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132209_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132209_aux

theorem PEqualNP.Outside.L_meta_132209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294089725803787002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132209_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132209_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
