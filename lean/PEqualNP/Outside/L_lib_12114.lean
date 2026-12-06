import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_12114_aux

-- Gate-order argument adapted from the RD61 Markov kernel.
open PEqualNP.CircuitLowerBounds

def IsNot (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

def Legal (g : Gate) : Prop :=
  g.op = .and ∨ g.op = .or ∨ g.op = .not

def Edge (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false = true → b.getD i false = true

def output (g : Gate) (xs : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => xs.getD i false)

def advance (xs : List Bool) (g : Gate) : List Bool := xs ++ [output g xs]
def run (gs : List Gate) (xs : List Bool) : List Bool := gs.foldl advance xs

private theorem all_ordered {a b : List Bool} (h : Edge a b) (xs : List Nat) :
    (xs.map fun i => a.getD i false).all id = true →
      (xs.map fun i => b.getD i false).all id = true := by
  intro ha
  simp only [List.all_eq_true, List.mem_map, id_eq] at ha ⊢
  rintro _ ⟨i, hi, rfl⟩
  exact h.2 i (ha _ ⟨i, hi, rfl⟩)

private theorem any_ordered {a b : List Bool} (h : Edge a b) (xs : List Nat) :
    (xs.map fun i => a.getD i false).any id = true →
      (xs.map fun i => b.getD i false).any id = true := by
  intro ha
  simp only [List.any_eq_true, List.mem_map, id_eq] at ha ⊢
  obtain ⟨_, ⟨i, hi, rfl⟩, hbit⟩ := ha
  exact ⟨_, ⟨i, hi, rfl⟩, h.2 i hbit⟩

private theorem extend {a b : List Bool} (h : Edge a b) {g : Gate}
    (hout : output g a = true → output g b = true) :
    Edge (advance a g) (advance b g) := by
  refine ⟨by simp [advance, h.1], ?_⟩
  intro i hi
  by_cases hin : i < a.length
  · have hin' : i < b.length := h.1 ▸ hin
    unfold advance at hi ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hin, ← List.getD_eq_getElem?_getD] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hin', ← List.getD_eq_getElem?_getD]
    exact h.2 i hi
  · have hnotA : a.length ≤ i := Nat.le_of_not_gt hin
    have hnotB : b.length ≤ i := h.1 ▸ hnotA
    unfold advance at hi ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hnotA] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hnotB, ← h.1]
    by_cases he : i = a.length
    · simpa [he] using hout (by simpa [he] using hi)
    · cases hsub : i - a.length with
      | zero => omega
      | succ k => simp [hsub] at hi

private theorem step_mono {g : Gate} (hlegal : Legal g) (hn : IsNot g = false)
    {a b : List Bool} (he : Edge a b) : Edge (advance a g) (advance b g) := by
  apply extend he
  rcases hlegal with h | h | h
  · simpa only [output, h, GateOp.eval] using all_ordered he g.inputs
  · simpa only [output, h, GateOp.eval] using any_ordered he g.inputs
  · simp [IsNot, h] at hn

private theorem not_step {g : Gate} (hn : g.op = .not)
    {a b c d : List Bool} (ha : Edge a b) (hb : Edge b c) (hc : Edge c d) :
    Edge (advance a g) (advance b g) ∨ Edge (advance c g) (advance d g) := by
  by_cases hab : output g a = true → output g b = true
  · exact Or.inl (extend ha hab)
  · apply Or.inr
    apply extend hc
    intro ht
    cases hin : g.inputs with
    | nil => simp [output, hn, hin, GateOp.eval]
    | cons i is =>
      have eg (z : List Bool) : output g z = !(z.getD i false) := by
        simp only [output, hn, hin, List.map_cons, GateOp.eval, List.headD_cons]
      have hbi : b.getD i false = true := by
        cases hbit : b.getD i false with
        | false => exact (hab (fun _ => by rw [eg, hbit]; rfl)).elim
        | true => rfl
      have hci := hb.2 i hbi
      rw [eg, hci] at ht
      contradiction

private theorem count_cons (g : Gate) (gs : List Gate) :
    (g :: gs).countP IsNot = gs.countP IsNot + (if IsNot g then 1 else 0) := by
  exact List.countP_cons

private theorem no_not (gs : List Gate) (legal : ∀ g ∈ gs, Legal g)
    (none : gs.countP IsNot = 0) {a b : List Bool} (h : Edge a b) :
    Edge (run gs a) (run gs b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    have hn : IsNot g = false := by
      rw [count_cons] at none
      cases hg : IsNot g <;> simp [hg] at none ⊢
    have hrest : gs.countP IsNot = 0 := by simpa [count_cons, hn] using none
    exact ih (fun q hq => legal q (List.mem_cons_of_mem _ hq)) hrest
      (step_mono (legal g List.mem_cons_self) hn h)

theorem one_not_edges (gs : List Gate) (legal : ∀ g ∈ gs, Legal g)
    (few : gs.countP IsNot ≤ 1) {a b c d : List Bool}
    (ha : Edge a b) (hb : Edge b c) (hc : Edge c d) :
    Edge (run gs a) (run gs b) ∨ Edge (run gs c) (run gs d) := by
  induction gs generalizing a b c d with
  | nil => exact Or.inl ha
  | cons g gs ih =>
    have hg := legal g List.mem_cons_self
    have rest : ∀ q ∈ gs, Legal q := fun q hq => legal q (List.mem_cons_of_mem _ hq)
    cases hgnot : IsNot g with
    | false =>
      exact ih rest (by simpa [count_cons, hgnot] using few)
        (step_mono hg hgnot ha) (step_mono hg hgnot hb) (step_mono hg hgnot hc)
    | true =>
      have gnot : g.op = .not := by
        rcases hg with h | h | h <;> simp_all [IsNot]
      have hzero : gs.countP IsNot = 0 := by
        rw [count_cons, hgnot] at few
        change gs.countP IsNot + 1 ≤ 1 at few
        omega
      rcases not_step gnot ha hb hc with e | e
      · exact Or.inl (no_not gs rest hzero e)
      · exact Or.inr (no_not gs rest hzero e)

theorem two_drops_implies_two_nots (C : Circuit) (legal : ∀ g ∈ C.gates, Legal g)
    {a b c d : List Bool} (ha : Edge a b) (hb : Edge b c) (hc : Edge c d)
    (fa : C.eval a = true) (fb : C.eval b = false)
    (fc : C.eval c = true) (fd : C.eval d = false) :
    2 ≤ C.gates.countP IsNot := by
  by_contra shortage
  have few : C.gates.countP IsNot ≤ 1 := by omega
  rcases one_not_edges C.gates legal few ha hb hc with edge | edge
  · have h : C.eval b = true := edge.2 C.output fa
    exact Bool.noConfusion (fb.symm.trans h)
  · have h : C.eval d = true := edge.2 C.output fc
    exact Bool.noConfusion (fd.symm.trans h)

def bits (m : Nat) (i : Fin 6) : Bool := m.testBit i.val

theorem input_edge (a b : Nat) (h : ∀ i, bits a i = true → bits b i = true) :
    Edge (List.ofFn (bits a)) (List.ofFn (bits b)) := by
  refine ⟨by simp, ?_⟩
  intro i hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hi ⊢
  by_cases hlt : i < 6
  · simp [hlt] at hi ⊢
    exact h ⟨i, hlt⟩ hi
  · simp [hlt] at hi

theorem not_count (C : Circuit) : C.gates.countP IsNot = PEqualNP.NotBracket.notCount C := by
  let _ : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  have predicate : IsNot = fun g : Gate => decide (g.op = GateOp.not) := by
    funext g
    cases g with
    | mk op inputs => cases op <;> rfl
  rw [predicate, List.countP_eq_length_filter]
  rfl

theorem gate_legal (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C) :
    ∀ g ∈ C.gates, Legal g := by
  intro g hg
  simpa [Legal] using (fan g hg).1

end PEqualNP.Outside.L_lib_12114_aux

open PEqualNP.Outside.L_lib_12114_aux

theorem PEqualNP.Outside.L_lib_12114 :
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (12345487340321435888 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan computes
  rw [← not_count]
  apply two_drops_implies_two_nots C (gate_legal C fan)
    (input_edge 32 34 (by decide)) (input_edge 34 38 (by decide)) (input_edge 38 39 (by decide))
  all_goals rw [computes]; decide +kernel
