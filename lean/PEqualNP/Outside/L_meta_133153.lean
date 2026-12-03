import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_133153 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (14828662222355542449 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 3]⟩,
      ⟨.and, [2, 4]⟩,
      ⟨.and, [1, 5]⟩,
      ⟨.or, [0, 7]⟩,
      ⟨.or, [0, 1]⟩,
      ⟨.not, [7]⟩,
      ⟨.not, [10]⟩,
      ⟨.and, [2, 9]⟩,
      ⟨.and, [6, 8]⟩,
      ⟨.or, [1, 11]⟩,
      ⟨.or, [12, 14]⟩,
      ⟨.or, [13, 16]⟩,
      ⟨.and, [15, 17]⟩], 18⟩ ?_
  decide +kernel
