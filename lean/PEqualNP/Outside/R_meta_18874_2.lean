import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18874_2
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.TopForm.IsAO2 (25 : ℕ) x1 →
        (25 : ℕ) ≤ x1.output ∧ x1.output + (1 : ℕ) = (25 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isAnd x1 (x1.output - (25 : ℕ)) →
        (∀ (x3 : Fin (25 : ℕ) → Bool), x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (12 : ℕ)) (x5 : Fin (13 : ℕ)), (x4.succ = x5 ∨ x4.succ = x5 + (1 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x4.succ = x5 + (3 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x4.succ = x5 + (9 : Fin ((12 : ℕ) + (1 : ℕ)))) ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (12 : ℕ) x5) = Bool.true) →
        (58 : ℕ) ≤ x1.size)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.TopForm.IsAO2 (25 : ℕ) x1 →
        (25 : ℕ) ≤ x1.output ∧ x1.output + (1 : ℕ) = (25 : ℕ) + x1.size →
        PEqualNP.ReadTwo.isOr x1 (x1.output - (25 : ℕ)) →
        (∀ (x3 : Fin (25 : ℕ) → Bool), x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (12 : ℕ)) (x5 : Fin (13 : ℕ)), (x4.succ = x5 ∨ x4.succ = x5 + (1 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x4.succ = x5 + (3 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x4.succ = x5 + (9 : Fin ((12 : ℕ) + (1 : ℕ)))) ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (12 : ℕ) x5) = Bool.true) →
        (58 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 (25 : ℕ) x1 → (∀ (x3 : Fin (25 : ℕ) → Bool), x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (12 : ℕ)) (x5 : Fin (13 : ℕ)), (x4.succ = x5 ∨ x4.succ = x5 + (1 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x4.succ = x5 + (3 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x4.succ = x5 + (9 : Fin ((12 : ℕ) + (1 : ℕ)))) ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (12 : ℕ) x5) = Bool.true) → (58 : ℕ) ≤ x1.size := by
  intro C hAO2 hSpec
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
  have hLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool),
      (gs.foldl step s).length = s.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s; simp
    | append_singleton gs g ih =>
      intro s
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step, List.length_append, List.length_singleton]
      rw [ih s]
      omega
  have hPref : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (i : ℕ),
      i < s.length → (gs.foldl step s).getD i false = s.getD i false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s i _; rfl
    | append_singleton gs g ih =>
      intro s i hi
      have hl : (gs.foldl step s).length = s.length + gs.length := hLen gs s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step s) ++ [_]).getD i false = s.getD i false
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ih s i hi
  have hTrue : C.eval (List.ofFn (fun (_ : Fin (25 : ℕ)) => true)) = true :=
    (hSpec (fun _ => true)).mpr ⟨(0 : Fin (12 : ℕ)), (1 : Fin (13 : ℕ)), Or.inl rfl, rfl, rfl⟩
  have hOutLt : C.output < (25 : ℕ) + C.size := by
    by_contra hge
    have hge : (25 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn (fun (_ : Fin (25 : ℕ)) => true))).getD C.output false = true := hTrue
    have hl : (C.gates.foldl step (List.ofFn (fun (_ : Fin (25 : ℕ)) => true))).length = (25 : ℕ) + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn (fun (_ : Fin (25 : ℕ)) => true))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : (25 : ℕ) ≤ C.output := by
    by_contra hlt
    have hlt : C.output < (25 : ℕ) := Nat.lt_of_not_ge hlt
    let w0 : Fin (25 : ℕ) := ⟨C.output, hlt⟩
    let fS : Fin (25 : ℕ) → Bool := fun i => decide (i = w0)
    have hCfS : C.eval (List.ofFn fS) = false := by
      cases h : C.eval (List.ofFn fS)
      · rfl
      · rcases (hSpec fS).mp h with ⟨p, l, _, hp, hl⟩
        have hpw : Fin.castAdd (13 : ℕ) p = w0 := of_decide_eq_true hp
        have hlw : Fin.natAdd (12 : ℕ) l = w0 := of_decide_eq_true hl
        have hval : (↑(Fin.castAdd (13 : ℕ) p) : ℕ) = (↑(Fin.natAdd (12 : ℕ) l) : ℕ) :=
          congrArg Fin.val (hpw.trans hlw.symm)
        have hpl : (↑p : ℕ) = (12 : ℕ) + (↑l : ℕ) := hval
        omega
    have hev : (C.gates.foldl step (List.ofFn fS)).getD C.output false = false := hCfS
    rw [hPref C.gates (List.ofFn fS) C.output (by rw [List.length_ofFn]; exact hlt)] at hev
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
    simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
    change decide (w0 = w0) = false at hev
    rw [decide_eq_true rfl] at hev
    exact Bool.noConfusion hev
  let k : ℕ := C.output - (25 : ℕ) + (1 : ℕ)
  have hkLe : k ≤ C.gates.length := by
    change C.output < (25 : ℕ) + C.gates.length at hOutLt
    dsimp only [k]
    omega
  let C' : PEqualNP.CircuitLowerBounds.Circuit := { gates := C.gates.take k, output := C.output }
  have hC'Len : C'.gates.length = k := by
    change (C.gates.take k).length = k
    rw [List.length_take]
    exact Nat.min_eq_left hkLe
  have hC'SzLe : C'.size ≤ C.size := by
    change C'.gates.length ≤ C.gates.length
    rw [hC'Len]
    exact hkLe
  have hC'AO2 : PEqualNP.TopForm.IsAO2 (25 : ℕ) C' := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact hAO2.1 g (List.mem_of_mem_take hg)
    · intro j hj i hi
      have hjk : j < k := by rw [hC'Len] at hj; exact hj
      have hjC : j < C.gates.length := Nat.lt_of_lt_of_le hjk hkLe
      have hgaEq : PEqualNP.MetaComplexity.NestedCover.gateAt C' j = PEqualNP.MetaComplexity.NestedCover.gateAt C j := by
        change (C.gates.take k).getD j _ = C.gates.getD j _
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hjC, List.getElem_take]
      rw [hgaEq] at hi
      exact hAO2.2.1 j hjC i hi
    · intro g hg
      exact hAO2.2.2 g (List.mem_of_mem_take hg)
  have hC'Eval : ∀ (f : Fin (25 : ℕ) → Bool), C'.eval (List.ofFn f) = C.eval (List.ofFn f) := by
    intro f
    change ((C.gates.take k).foldl step (List.ofFn f)).getD C.output false =
      (C.gates.foldl step (List.ofFn f)).getD C.output false
    have hl : ((C.gates.take k).foldl step (List.ofFn f)).length = (25 : ℕ) + k := by
      rw [hLen, List.length_ofFn, List.length_take, Nat.min_eq_left hkLe]
    have hR : C.gates.foldl step (List.ofFn f) =
        (C.gates.drop k).foldl step ((C.gates.take k).foldl step (List.ofFn f)) := by
      rw [← List.foldl_append, List.take_append_drop]
    rw [hR]
    exact (hPref (C.gates.drop k) ((C.gates.take k).foldl step (List.ofFn f)) C.output (by rw [hl]; dsimp only [k]; omega)).symm
  have hC'Spec : ∀ (x3 : Fin (25 : ℕ) → Bool), C'.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (12 : ℕ)) (x5 : Fin (13 : ℕ)), (x4.succ = x5 ∨ x4.succ = x5 + (1 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x4.succ = x5 + (3 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x4.succ = x5 + (9 : Fin ((12 : ℕ) + (1 : ℕ)))) ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (12 : ℕ) x5) = Bool.true := by
    intro f
    rw [hC'Eval f]
    exact hSpec f
  have hC'OutEq : C'.output + (1 : ℕ) = (25 : ℕ) + C'.size := by
    change C.output + (1 : ℕ) = (25 : ℕ) + C'.gates.length
    rw [hC'Len]
    dsimp only [k]
    omega
  have hkLt' : C'.output - (25 : ℕ) < C'.gates.length := by
    rw [hC'Len]
    dsimp only [C', k]
    omega
  have hgaOut' : PEqualNP.MetaComplexity.NestedCover.gateAt C' (C'.output - (25 : ℕ)) = C'.gates[C'.output - (25 : ℕ)]'hkLt' :=
    List.getD_eq_getElem _ _ hkLt'
  have h58' : (58 : ℕ) ≤ C'.size := by
    rcases hC'AO2.1 (C'.gates[C'.output - (25 : ℕ)]'hkLt') (List.getElem_mem hkLt') with hAnd | hOr
    · exact hOutAnd C' hC'AO2 ⟨hOutGe, hC'OutEq⟩ ⟨hkLt', by rw [hgaOut']; exact hAnd⟩ hC'Spec
    · exact hOutOr C' hC'AO2 ⟨hOutGe, hC'OutEq⟩ ⟨hkLt', by rw [hgaOut']; exact hOr⟩ hC'Spec
  exact Nat.le_trans h58' hC'SzLe
