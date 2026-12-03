import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135200

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def tick (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl tick w

private def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g :: gs, w =>
    let a := tick w g
    match g.op with
    | .not => (g.op.eval (g.inputs.map fun i => w.getD i false)) :: code gs a
    | _ => code gs a

private def mark (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

private theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [code, h, mark, ih]

private def ordered (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

private theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a = true → b = true) : ordered (x ++ [a]) (y ++ [b]) := by
  refine ⟨by simp [w.1], ?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before, List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by rw [← w.1]; omega), ← w.1]
    cases hdiff : i - x.length with
    | zero => simpa using ab
    | succ k => simp

private theorem output_order {gs : List Gate}
    (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : code gs x = code gs y) :
    ordered (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a ∈ gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (run gs (tick x g)) (run gs (tick y g))
    rcases ops g (List.mem_cons_self ..) with h | h | h
    · apply ih rest (extend_order w ?_) (by simpa only [code, tick, h] using same)
      simp only [h, GateOp.eval, List.all_eq_true, List.mem_map, forall_exists_index, and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code, tick, h] using same)
      simp only [h, GateOp.eval, List.any_eq_true, List.mem_map]
      rintro ⟨z, ⟨i, hi, rfl⟩, yes⟩
      exact ⟨_, ⟨i, hi, rfl⟩, w.2 i yes⟩
    · simp only [code, h, List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact fun e => same.1.symm.trans e

private def driverNumber : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 2 ^ bs.length) + driverNumber bs

private theorem driver_bound (l : List Bool) : driverNumber l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b bs ih => cases b <;> simp [driverNumber, Nat.pow_succ] <;> omega

private theorem driver_injective {a b : List Bool} (len : a.length = b.length)
    (num : driverNumber a = driverNumber b) : a = b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sz : xs.length = ys.length := by simpa using len
      have h1 := driver_bound xs
      have h2 := driver_bound ys
      rw [sz] at h1
      cases x <;> cases y <;> simp [driverNumber, sz] at num ⊢ <;> first | exact ih sz num | omega

private theorem driver_mono (gs : List Gate)
    (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {a b : List Bool} (ab : ordered a b) :
    driverNumber (code gs a) ≤ driverNumber (code gs b) := by
  induction gs generalizing a b with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    have tailops (x) (hx : x ∈ gs) := ops x (List.mem_cons_of_mem _ hx)
    rcases ops g (List.mem_cons_self ..) with eq | eq | eq
    · simp only [code, eq]
      apply ih tailops (extend_order ab ?_)
      simp only [eq, GateOp.eval, List.all_eq_true, List.mem_map, forall_exists_index, and_imp]
      intro all z i hi ei
      subst z
      exact ab.2 i (all _ _ hi rfl)
    · simp only [code, eq]
      apply ih tailops (extend_order ab ?_)
      simp only [eq, GateOp.eval, List.any_eq_true, List.mem_map]
      rintro ⟨z, ⟨i, hi, rfl⟩, yes⟩
      exact ⟨_, ⟨i, hi, rfl⟩, ab.2 i yes⟩
    · let out (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
      have anti : out b = true → out a = true := by
        cases inp : g.inputs with
        | nil => simp [out, eq, inp, GateOp.eval]
        | cons i more =>
          simp only [out, eq, inp, GateOp.eval, List.map_cons, List.headD_cons, Bool.not_eq_true']
          intro bz
          cases az : a.getD i false
          · rfl
          · have := ab.2 i az
            simp_all
      have len : (code gs (tick a g)).length = (code gs (tick b g)).length := by simp [code_len]
      change driverNumber (code (g :: gs) a) ≤ driverNumber (code (g :: gs) b)
      simp only [code, eq]
      rw [← eq]
      change driverNumber (out a :: code gs (tick a g)) ≤ driverNumber (out b :: code gs (tick b g))
      by_cases same : out a = out b
      · have next : ordered (tick a g) (tick b g) :=
          extend_order ab (by change out a = true → out b = true; rw [same]; exact id)
        simpa only [driverNumber, same, len, Nat.add_le_add_iff_left] using
          Nat.add_le_add_left (ih tailops next) (if out b then 0 else 2 ^ (code gs (tick b g)).length)
      · have zero : out b = false := by cases hb : out b <;> simp_all
        have one : out a = true := by cases ha : out a <;> simp_all
        have bound := driver_bound (code gs (tick a g))
        rw [len] at bound
        simp only [driverNumber, one, zero, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
        omega

def mkInput (m : Nat) : Fin 6 → Bool := fun i => m.testBit i.1

private theorem input_order {x y : Fin 6 → Bool} (xy : ∀ i, x i = true → y i = true) :
    ordered (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases h : i < 6
  · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getD_eq_getElem _ _ (by simp [h])]
    simpa only [List.getElem_ofFn] using xy ⟨i, h⟩
  · simp [Nat.le_of_not_gt h]

theorem two_not_of_chain (T m0 m1 m2 m3 : Nat)
    (h01 : ∀ i : Fin 6, mkInput m0 i = true → mkInput m1 i = true)
    (h12 : ∀ i : Fin 6, mkInput m1 i = true → mkInput m2 i = true)
    (h23 : ∀ i : Fin 6, mkInput m2 i = true → mkInput m3 i = true)
    (b0 : T.testBit (tableIndex (mkInput m0)) = true)
    (b1 : T.testBit (tableIndex (mkInput m1)) = false)
    (b2 : T.testBit (tableIndex (mkInput m2)) = true)
    (b3 : T.testBit (tableIndex (mkInput m3)) = false)
    (C : Circuit) (hfan : FanInTwo C)
    (heval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  have ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or ∨ g.op = .not := fun g hg => (hfan g hg).1
  let h (x : Fin 6 → Bool) := driverNumber (code C.gates (List.ofFn x))
  have hstep : ∀ x y : Fin 6 → Bool, (∀ i, x i = true → y i = true) →
      h x = h y → C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
    intro x y xy eq hx
    have same : code C.gates (List.ofFn x) = code C.gates (List.ofFn y) :=
      driver_injective (by simp [code_len]) eq
    exact (output_order ops (input_order xy) same).2 C.output hx
  have hle01 : h (mkInput m0) ≤ h (mkInput m1) := driver_mono C.gates ops (input_order h01)
  have hle12 : h (mkInput m1) ≤ h (mkInput m2) := driver_mono C.gates ops (input_order h12)
  have hle23 : h (mkInput m2) ≤ h (mkInput m3) := driver_mono C.gates ops (input_order h23)
  have hne01 : h (mkInput m0) ≠ h (mkInput m1) := by
    intro eq
    have ht := hstep (mkInput m0) (mkInput m1) h01 eq (by rw [heval, b0])
    rw [heval, b1] at ht
    exact Bool.false_ne_true ht
  have hne23 : h (mkInput m2) ≠ h (mkInput m3) := by
    intro eq
    have ht := hstep (mkInput m2) (mkInput m3) h23 eq (by rw [heval, b2])
    rw [heval, b3] at ht
    exact Bool.false_ne_true ht
  have hsz : (C.gates.filter mark).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases eq : g.op <;> simp [mark, eq]
  have hbound : h (mkInput m3) < 2 ^ PEqualNP.NotBracket.notCount C := by
    simpa only [h, code_len, hsz] using driver_bound (code C.gates (List.ofFn (mkInput m3)))
  have h2 : 2 < 2 ^ PEqualNP.NotBracket.notCount C := by omega
  cases hc : PEqualNP.NotBracket.notCount C with
  | zero => rw [hc] at h2; omega
  | succ k =>
    cases k with
    | zero => rw [hc] at h2; omega
    | succ k' => omega

end PEqualNP.Outside.L_meta_135200

theorem PEqualNP.Outside.L_meta_135200 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (17287330706850613503 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) :=
  PEqualNP.Outside.L_meta_135200.two_not_of_chain 17287330706850613503 0 8 40 44
    (by decide) (by decide) (by decide)
    (by rw [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]; decide)
    (by rw [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]; decide)
    (by rw [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]; decide)
    (by rw [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]; decide)
