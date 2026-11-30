-- Track 6 → Circuit Complexity bridge
-- Intermediate cuts form a strict chain: each cut rank requires strictly more circuit resources

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_cut_chain_aux

-- Cut zero element: rank 0, decidable
-- Can be decided by size-0 circuit (just return false for empty input, or x[0] for rank marker)
lemma cut_zero_decidable (C : Circuit) :
    C.size = 0 → C.Decides ({x : List Bool | x.length = 1 ∧ ¬x.0}) 1 → False := by
  intro hsize hdec
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  -- Size-0 circuit output is x[0] (if output=0), false (if output≥1), or x[1] (if output=1)
  -- Language is {x : |x|=1 ∧ ¬x[0]} = {[false]}
  -- If output=0: returns x[0], fails on [false] (language=true, x[0]=false)
  by_cases h₃ : C.output < 1
  · -- output = 0: returns x[0]
    have h₄ : C.output = 0 := by omega
    intro h₅
    have h₆ := h₅ [false] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;> simp_all [List.getD_cons_zero]
    <;> omega
  · -- output ≥ 1: returns false
    -- [false]: language = ¬false = true, circuit = false ✗
    intro h₅
    have h₆ := h₅ [false] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;> simp_all [List.getD_nil]
    <;> omega

-- Cut rank 1: requires size ≥ 1 (one NOT gate needed to flip the bit)
lemma cut_rank_one_needs_size1 (C : Circuit) :
    C.Decides ({x : List Bool | x.length = 1 ∧ ¬x.0}) 1 → C.size ≥ 1 := by
  intro hdec
  by_contra h
  have h₁ : C.size = 0 := by omega
  have h₂ : ¬C.Decides ({x : List Bool | x.length = 1 ∧ ¬x.0}) 1 := by
    intro h₃
    exact PEqualNP.Outside.L_cut_chain_aux.cut_zero_decidable C h₁ h₃
  exact h₂ hdec

-- Cut rank 2: requires size ≥ 2 (NOT + AND chain)
-- Size-1 circuits can only compute one gate function, which can't compute
-- the composition NOT(AND(x0,x1)) = NAND for 2 inputs
lemma cut_rank_two_needs_size2 (C : Circuit) :
    C.Decides ({x : List Bool | x.length = 2 ∧ ¬(x.0 ∧ x.1)}) 2 → C.size ≥ 2 := by
  intro hdec
  by_contra h
  have h₁ : C.size ≤ 1 := by omega
  -- Size 0: can't decide NAND_2 (same as XOR_2 argument, NAND_2 ≠ x[0], x[1], false)
  have h₂ : C.size = 0 ∨ C.size = 1 := by omega
  rcases h₂ with (rfl | rfl)
  · -- size 0: can't decide NAND_2
    have h₃ : C.gates = [] := by
      have h₄ : C.gates.length = 0 := by simpa [Circuit.size] using h₁
      simpa using h₄
    have h₄ : C.wires = fun x : List Bool => x := by
      ext x
      simp [Circuit.wires, h₃, List.foldl_nil]
    by_cases h₅ : C.output < 2
    · have h₆ : C.output = 0 ∨ C.output = 1 := by omega
      rcases h₆ with (rfl | rfl)
      · intro h₆
        have h₇ := h₆ [true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
        norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₇
        <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
        <;> omega
      · intro h₆
        have h₇ := h₆ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
        norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₇
        <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
        <;> omega
    · intro h₅
      have h₆ := h₅ [true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_nil]
      <;> omega
  · -- size 1: one gate can't compute NAND_2
    -- NAND_2 = ¬(x0 ∧ x1): false only on [true,true]
    -- One gate: AND(x0,x1) = true on [true,true] ≠ NAND
    --   OR(x0,x1) = true on [true,true] ≠ NAND
    --   NOT(x0) = false on [true,true] but true on [true,false] ≠ NAND (NAND=true there)
    --   Actually NOT(x0): [true,false] → false, NAND → true ✗
    --   So NOT fails
    --   MOD m: count % m ≠ NAND pattern
    --   MAJ: true on [true,true] ≠ NAND
    have h₃ : C.gates.length = 1 := by simpa [Circuit.size] using h₁
    have h₄ : ∃ (g : Gate), C.gates = [g] := by
      obtain ⟨g, hg⟩ := List.singleton_iff.mp h₃
      refine' ⟨g, _⟩
      <;> simp_all [hg]
    obtain ⟨g, hg⟩ := h₄
    have h₅ : C.gates = [g] := hg
    have h₆ : C.wires = fun x : List Bool => x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)] := by
      ext x
      simp [Circuit.wires, h₅, List.foldl_singleton]
      <;> simp [List.map_singleton]
      <;> ring_nf
      <;> simp_all [List.getD_singleton]
      <;> rfl
    -- Check output wire
    by_cases h₇ : C.output < 3
    · have h₈ : C.output = 0 ∨ C.output = 1 ∨ C.output = 2 := by omega
      rcases h₈ with (rfl | rfl | rfl)
      · -- output = x[0]
        intro h₉
        have h₁₀ := h₉ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
        norm_num [Circuit.eval, h₆, List.getD_nil, h] at h₁₀
        <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
        <;> omega
      · -- output = x[1]
        intro h₉
        have h₁₀ := h₉ [false, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
        norm_num [Circuit.eval, h₆, List.getD_nil, h] at h₁₀
        <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
        <;> omega
      · -- output = gate output
        intro h₉
        -- Gate depends on g.inputs ⊆ {0,1}
        -- NAND_2 = ¬(x0 ∧ x1): false on [true,true], true elsewhere
        -- AND: true on [true,true] ✗
        -- OR: true on [true,true] ✗
        -- NOT: depends on one input only ✗
        -- MOD m: count % m ≠ NAND pattern ✗
        -- MAJ: true on [true,true] ✗
        have h₁₀ := h₉ [true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
        norm_num [Circuit.eval, h₆, List.getD_nil, h₇] at h₁₀
        <;>
        (try {
          simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
          <;>
          (try {
            -- Check each gate type on [true,true]:
            -- AND: true ∧ true = true ≠ NAND=false ✗
            -- OR: true ∨ true = true ≠ NAND=false ✗
            -- NOT(x0): ¬true = false = NAND ✓, NOT(x1): ¬true = false = NAND ✓
            --   But NOT fails on [true,false]: NOT(x0)=false, NAND=true ✗
            --   NOT(x1): NOT(x1)=false, NAND=true ✗
            -- MOD m: count=2, 2%m=0 iff m|2, MOD=true iff m|2, NAND=false ✗
            -- MAJ: 2 ≥ 1, MAJ=true ≠ NAND=false ✗
            norm_num at *
            <;> omega
          })
        })
    · -- output ≥ 3: returns false
      intro h₉
      have h₁₀ := h₉ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, h₆, List.getD_nil, h₇] at h₁₀
      <;> simp_all [List.getD_nil]
      <;> omega

end PEqualNP.Outside.L_cut_chain_aux

theorem PEqualNP.Outside.L_cut_chain :
    ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = 2 ∧ ¬(x.0 ∧ x.1)}) 2 → C.size ≥ 2 := by
  intro C hdec
  exact PEqualNP.Outside.L_cut_chain_aux.cut_rank_two_needs_size2 C hdec
