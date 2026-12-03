import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

-- Adapted from lean/PEqualNP/Outside/L_meta_133585.lean at
-- 5f567e604c6a6324a6986f310cec6c406ada9705, using the masks 20, 21, 31, 63.
namespace PEqualNP.Outside.L_meta_134121_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

private def emb : Fin 6 → Fin 8 := fun i => ⟨i.val, by have := i.2; omega⟩

private def extendInput (y : Fin 6 → Bool) : Fin 8 → Bool :=
  fun i => if h : i.val < 6 then y ⟨i.val, h⟩ else decide (i.val = 7)

private theorem ext_comp (y : Fin 6 → Bool) : extendInput y ∘ emb = y := by
  funext i
  simp [extendInput, emb]

private theorem ofFn_ext (y : Fin 6 → Bool) :
    List.ofFn (extendInput y) = List.ofFn y ++ [false, true] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, extendInput, List.getElem_append]
    by_cases h : i < 6
    · simp [h]
    · have h6 : i = 6 ∨ i = 7 := by simp at h1; omega
      rcases h6 with rfl | rfl <;> simp

private theorem eval_wire (C : Circuit) (y : Fin 6 → Bool) :
    ((relabel 6 8 emb C).wires (List.ofFn y ++ [false, true])).getD (relabel 6 8 emb C).output false
      = C.eval (List.ofFn y) := by
  rw [← ofFn_ext]
  have := (rel_fold 6 8 emb C.gates _ _ (rel_init 6 8 emb (extendInput y))).2.2 C.output
  rw [ext_comp] at this
  exact this

private theorem fan_relabel (C : Circuit) (ok : FanInTwo C) : FanInTwo (relabel 6 8 emb C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩

private theorem not_relabel (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  rw [List.filter_map, List.length_map]
  rfl

theorem two_not_floor (C : Circuit) (fan : FanInTwo C) (x0 x1 x2 x3 : Fin 6 → Bool)
    (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3)
    (v0 : C.eval (List.ofFn x0) = true) (v1 : C.eval (List.ofFn x1) = false)
    (v2 : C.eval (List.ofFn x2) = true) (v3 : C.eval (List.ofFn x3) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, hmono, hbound, hrank⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 emb C) (fan_relabel C fan)
  rw [not_relabel] at hbound
  have rise (a b : Fin 6 → Bool) (hab : a ≤ b)
      (va : C.eval (List.ofFn a) = true) (vb : C.eval (List.ofFn b) = false) : h a < h b := by
    rcases lt_or_eq_of_le (hmono hab) with hlt | heq
    · exact hlt
    · have hw := hrank a b hab heq _ ((eval_wire C a).trans va)
      have hv := (eval_wire C b).symm.trans hw
      rw [vb] at hv
      exact (Bool.false_ne_true hv).elim
  have r01 := rise x0 x1 h01 v0 v1
  have r23 := rise x2 x3 h23 v2 v3
  have m12 := hmono h12
  have b3 := hbound x3
  by_contra hk
  have hk1 : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
  omega

end PEqualNP.Outside.L_meta_134121_aux

theorem PEqualNP.Outside.L_meta_134121 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (1067369402477838336 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan hf
  let x0 : Fin 6 → Bool := fun j => Nat.testBit 20 j.val
  let x1 : Fin 6 → Bool := fun j => Nat.testBit 21 j.val
  let x2 : Fin 6 → Bool := fun j => Nat.testBit 31 j.val
  let x3 : Fin 6 → Bool := fun j => Nat.testBit 63 j.val
  have t0 : (1067369402477838336 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x0) = true := by
    dsimp [x0]
    decide +kernel
  have t1 : (1067369402477838336 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x1) = false := by
    dsimp [x1]
    decide +kernel
  have t2 : (1067369402477838336 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x2) = true := by
    dsimp [x2]
    decide +kernel
  have t3 : (1067369402477838336 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x3) = false := by
    dsimp [x3]
    decide +kernel
  exact PEqualNP.Outside.L_meta_134121_aux.two_not_floor C fan x0 x1 x2 x3
    (by dsimp [x0, x1]; decide) (by dsimp [x1, x2]; decide) (by dsimp [x2, x3]; decide)
    ((hf x0).trans t0) ((hf x1).trans t1) ((hf x2).trans t2) ((hf x3).trans t3)
