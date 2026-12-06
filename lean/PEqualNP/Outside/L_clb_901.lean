import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_clb_901_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

def emb (n : ℕ) : Fin n → Fin (n + 2) := fun i => ⟨i.val, by have := i.2; omega⟩

def ext (n : ℕ) (y : Fin n → Bool) : Fin (n + 2) → Bool :=
  fun i => if h : i.val < n then y ⟨i.val, h⟩ else decide (i.val = n + 1)

theorem ext_comp (n : ℕ) (y : Fin n → Bool) : ext n y ∘ emb n = y := by
  funext i
  simp [ext, emb]

theorem ofFn_ext (n : ℕ) (y : Fin n → Bool) : List.ofFn (ext n y) = List.ofFn y ++ [false, true] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, ext, List.getElem_append]
    by_cases h : i < n
    · simp [h]
    · have h6 : i = n ∨ i = n + 1 := by simp at h1; omega
      rcases h6 with rfl | rfl <;> simp

theorem eval_wire (n : ℕ) (C : Circuit) (y : Fin n → Bool) :
    ((relabel n (n + 2) (emb n) C).wires (List.ofFn y ++ [false, true])).getD (relabel n (n + 2) (emb n) C).output false
      = C.eval (List.ofFn y) := by
  rw [← ofFn_ext]
  have := (rel_fold n (n + 2) (emb n) C.gates _ _ (rel_init n (n + 2) (emb n) (ext n y))).2.2 C.output
  rw [ext_comp] at this
  exact this

theorem fan_relabel (n : ℕ) (C : Circuit) (ok : FanInTwo C) : FanInTwo (relabel n (n + 2) (emb n) C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩

theorem not_relabel (n : ℕ) (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel n (n + 2) (emb n) C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  rw [List.filter_map, List.length_map]
  rfl

end PEqualNP.Outside.L_clb_901_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_clb_901_aux in
/-- For every number of inputs n: a fan-in-two AND/OR/NOT circuit whose output reads true, false, true, false
along an increasing chain of inputs x0 ≤ x1 ≤ x2 ≤ x3 has at least two NOT gates. -/
theorem PEqualNP.Outside.L_clb_901_aux.two_not_general (n : ℕ) (C : Circuit) (fan : FanInTwo C) (x0 x1 x2 x3 : Fin n → Bool)
    (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3)
    (v0 : C.eval (List.ofFn x0) = true) (v1 : C.eval (List.ofFn x1) = false)
    (v2 : C.eval (List.ofFn x2) = true) (v3 : C.eval (List.ofFn x3) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, hmono, hbound, hrank⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := n) (PEqualNP.MetaComplexity.Helpers.PermInputs.relabel n (n + 2) (emb n) C) (fan_relabel n C fan)
  rw [not_relabel] at hbound
  have r01 : h x0 < h x1 := by
    by_contra hn
    have heq : h x0 = h x1 := le_antisymm (hmono h01) (not_lt.mp hn)
    have := hrank x0 x1 h01 heq _ ((eval_wire n C x0).trans v0)
    have h2 := (eval_wire n C x1).symm.trans this
    rw [v1] at h2
    exact Bool.false_ne_true h2
  have r23 : h x2 < h x3 := by
    by_contra hn
    have heq : h x2 = h x3 := le_antisymm (hmono h23) (not_lt.mp hn)
    have := hrank x2 x3 h23 heq _ ((eval_wire n C x2).trans v2)
    have h2 := (eval_wire n C x3).symm.trans this
    rw [v3] at h2
    exact Bool.false_ne_true h2
  have m12 := hmono h12
  have b3 := hbound x3
  by_contra hk
  have hk1 : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
  omega

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_clb_901_aux.count_eq (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C) :
    (C.gates.filter (fun g => g.op.eval [true] = false)).length = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro g hg
  have h0 := (fan g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
  rcases h0 with h | h | h <;> simp [h, GateOp.eval]

theorem PEqualNP.Outside.L_clb_901 :
    ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (x0 x1 x2 x3 : Fin n → Bool), PEqualNP.MetaComplexity.FanInTwo C → (∀ i : Fin n, x0 i = true → x1 i = true) → (∀ i : Fin n, x1 i = true → x2 i = true) → (∀ i : Fin n, x2 i = true → x3 i = true) → C.eval (List.ofFn x0) = true → C.eval (List.ofFn x1) = false → C.eval (List.ofFn x2) = true → C.eval (List.ofFn x3) = false → 2 ≤ (C.gates.filter (fun g => g.op.eval [true] = false)).length := by
  intro n C x0 x1 x2 x3 fan h01 h12 h23 v0 v1 v2 v3
  rw [PEqualNP.Outside.L_clb_901_aux.count_eq C fan]
  have le : ∀ (a b : Fin n → Bool), (∀ i : Fin n, a i = true → b i = true) → a ≤ b := by
    intro a b h i
    cases ha : a i
    · exact Bool.false_le _
    · rw [h i ha]
  exact PEqualNP.Outside.L_clb_901_aux.two_not_general n C fan x0 x1 x2 x3 (le _ _ h01) (le _ _ h12) (le _ _ h23) v0 v1 v2 v3
