import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148702 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322083230534656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 7]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
