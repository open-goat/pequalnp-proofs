import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132465_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [11]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132465_aux

theorem PEqualNP.Outside.L_meta_132465 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13326354639226209541 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132465_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132465_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
