import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132385_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132385_aux

theorem PEqualNP.Outside.L_meta_132385 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062522518532849797 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132385_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132385_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
