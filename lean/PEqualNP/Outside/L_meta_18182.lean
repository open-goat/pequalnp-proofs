import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18182_aux

-- one explicit circuit (engine/families/xcirc: annealing / exact synthesis on the points the statement asks for)
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 27]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 29]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [26, 31]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [24, 33]⟩, ⟨.or, [19, 22]⟩, ⟨.or, [25, 35]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [26, 37]⟩, ⟨.and, [28, 30]⟩, ⟨.or, [28, 30]⟩, ⟨.and, [32, 40]⟩, ⟨.or, [39, 41]⟩, ⟨.and, [34, 36]⟩, ⟨.or, [34, 36]⟩, ⟨.and, [38, 44]⟩, ⟨.or, [43, 45]⟩, ⟨.or, [42, 46]⟩], 47⟩

end PEqualNP.Outside.L_meta_18182_aux

open PEqualNP.Outside.L_meta_18182_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_18182 : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 9 => decide (u ≠ v)) 30 := by
  unfold PEqualNP.Represents.RepSizeAtMost
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
