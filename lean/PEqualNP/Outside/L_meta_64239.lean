import PEqualNP.Defs
import Mathlib.Data.Tree.Basic

namespace PEqualNP.Outside.L_meta_64239

-- The circuit-to-live-set lemmas are adapted from lean/PEqualNP/Outside/L_meta_61581.lean
-- at cdcdf6105ed4950df4c9366bf6aa476d43ff49c7 (Bastian Milan, Apache-2.0).
-- Restricting away one of each duplicated pair removes two distinct gate steps.
-- The finite check on the resulting 4 by 4 matrix uses its 63 directed cuts.

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 25

def ops (x y : W) : List W := [x &&& y, x ||| y]

def goal : W := 18130183

def rawInputs : List W := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

def inputs : List W := rawInputs

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 25 × Fin 25) (w : W) : Prop :=
  w.getLsbD i.1.val = true ∧ w.getLsbD i.2.val = false

theorem ops_differs (i : Fin 25 × Fin 25) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD i.1.val <;> cases a.getLsbD i.2.val <;>
    cases b.getLsbD i.1.val <;> cases b.getLsbD i.2.val <;> simp

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 25 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 25) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 25) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 25, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 25 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 25 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 25 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 25 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 25) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 25 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def A : Fin 5 → Fin 5 → Bool := fun (u : Fin 5) (v : Fin 5) => (18130183 : ℕ).testBit (5 * u.val + v.val)

def samp (k : Fin 25) : Fin 5 × Fin 5 := (⟨k.val / 5, by omega⟩, ⟨k.val % 5, by omega⟩)

theorem input_rows : ∀ k : Fin 25,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 25, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 25) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem inputs_nodup : inputs.Nodup := by decide +kernel

def cutIndex : Fin 10 → Fin 25 × Fin 25 := ![(0, 5), (8, 3), (10, 5), (15, 5), (20, 5), (0, 3), (1, 3), (2, 3), (8, 5), (24, 21)]

theorem goal_differs : ∀ i : Fin 10, differs (cutIndex i) goal := by
  unfold differs
  decide +kernel

theorem cuts_unique : ∀ (i j : Fin 10),
    differs (cutIndex i) (inputs.getD j.val 0) ↔ i = j := by
  unfold differs
  decide +kernel

theorem all_inputs {k : ℕ} {s : Finset W} (hsub : s ⊆ inputs.toFinset)
    (hl : live basicOps goal k s) : s = inputs.toFinset := by
  apply Finset.Subset.antisymm hsub
  intro x hx
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  let j : Fin 10 := ⟨i, hi⟩
  obtain ⟨w, hw, hd⟩ := live_separates (differs (cutIndex j))
    (goal_differs j) (ops_differs _) hl
  obtain ⟨i', hi', he'⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hsub hw))
  let j' : Fin 10 := ⟨i', hi'⟩
  have value : inputs.getD j'.val 0 = w := by
    simpa [j', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using he'
  have eq := (cuts_unique j j').mp (value ▸ hd)
  have value' : inputs.getD j.val 0 = x := by
    simpa [j, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using he
  rw [eq, value] at value'
  exact value' ▸ hw

abbrev V := BitVec 16

def opsS (x y : V) : List V := [x &&& y, x ||| y]

def goalS : V := 65024

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOpsS (a b : V) : Finset V := (opsS a b).toFinset

def differsS (i : Fin 7 × Fin 9) (w : V) : Prop :=
  w.getLsbD (9 + i.1.val) = true ∧ w.getLsbD i.2.val = false

theorem ops_differsS (i : Fin 7 × Fin 9) (a b : V) (z : V) (hz : z ∈ basicOpsS a b)
    (hd : differsS i z) : differsS i a ∨ differsS i b := by
  simp only [basicOpsS, opsS, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differsS at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (9 + i.1.val) <;> cases a.getLsbD i.2.val <;>
    cases b.getLsbD (9 + i.1.val) <;> cases b.getLsbD i.2.val <;> simp

theorem goal_differsS : ∀ i : Fin 7 × Fin 9, differsS i goalS := by
  unfold differsS
  decide +kernel

def cutRow (i : ℕ) (w : V) : BitVec 7 :=
  if w.getLsbD i then 0 else (w >>> 9).setWidth 7

def rowCuts (i : ℕ) (ws : List V) : BitVec 7 := ws.foldr (fun w v => cutRow i w ||| v) 0

def allCuts (ws : List V) : Bool := (List.range 9).all fun i => rowCuts i ws == -1

theorem rowCuts_spec (ws : List V) (p : Fin 7) (n : Fin 9) :
    (rowCuts n.val ws).getLsbD p.val = true ↔ ∃ w ∈ ws, differsS (p, n) w := by
  induction ws with
  | nil => simp [rowCuts]
  | cons a as ih =>
    change (cutRow n.val a ||| rowCuts n.val as).getLsbD p.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hh : p.val < 16 := by omega
    cases h : a.getLsbD n.val <;> simp [cutRow, h, differsS, p.isLt, hh, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List V} (h : live basicOpsS goalS k ws.toFinset) :
    allCuts ws = true := by
  apply List.all_eq_true.mpr
  intro n hn
  have hn' := List.mem_range.mp hn
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getElem_eq
  intro p hp
  have hw := live_separates (differsS (⟨p, hp⟩, ⟨n, hn'⟩)) (goal_differsS _) (ops_differsS _) h
  have hb := (rowCuts_spec ws ⟨p, hp⟩ ⟨n, hn'⟩).mpr (by simpa using hw)
  change (rowCuts n ws)[p] = (BitVec.allOnes 7)[p]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hp] using hb

theorem ops_swap (a b : V) : basicOpsS a b = basicOpsS b a := by
  ext z
  simp [basicOpsS, opsS, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : V) (r : List V) : List (List V) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List V} {a b : V} {needed : Finset V}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List V} (hn : ws.Nodup) (hs : ws.toFinset = {goalS}) : ws = [goalS] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def canon (l : List V) : List V := l.insertionSort (fun a b => a.toNat ≤ b.toNat)

theorem canon_perm (l : List V) : (canon l).Perm l := List.perm_insertionSort _ l

theorem canon_toFinset (l : List V) : (canon l).toFinset = l.toFinset := by
  ext v
  simp only [List.mem_toFinset]
  exact (canon_perm l).mem_iff

theorem canon_nodup {l : List V} (h : l.Nodup) : (canon l).Nodup := (canon_perm l).nodup_iff.mpr h

theorem canon_length (l : List V) : (canon l).length = l.length := (canon_perm l).length_eq
theorem extend_live {m n : ℕ} {s : Finset V} (le : m ≤ n) (h : live basicOpsS goalS m s) :
    live basicOpsS goalS n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

def inputsS : List V := [1539, 2076, 12384, 49536, 20996, 1192, 10497, 32850]

def cutIndexS : Fin 8 → Fin 7 × Fin 9 := ![(0, 2), (2, 0), (3, 2), (5, 2), (0, 0), (1, 0), (2, 2), (6, 7)]

theorem inputs_nodupS : inputsS.Nodup := by decide +kernel

theorem cuts_uniqueS : ∀ (i j : Fin 8),
    differsS (cutIndexS i) (inputsS.getD j.val 0) ↔ i = j := by
  unfold differsS
  decide +kernel

theorem all_inputsS {k : ℕ} {s : Finset V} (hsub : s ⊆ inputsS.toFinset)
    (hl : live basicOpsS goalS k s) : s = inputsS.toFinset := by
  apply Finset.Subset.antisymm hsub
  intro x hx
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  let j : Fin 8 := ⟨i, hi⟩
  obtain ⟨w, hw, hd⟩ := live_separates (differsS (cutIndexS j))
    (goal_differsS (cutIndexS j)) (ops_differsS _) hl
  obtain ⟨i', hi', he'⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hsub hw))
  let j' : Fin 8 := ⟨i', hi'⟩
  have value : inputsS.getD j'.val 0 = w := by
    simpa [j', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using he'
  have eq := (cuts_uniqueS j j').mp (value ▸ hd)
  have value' : inputsS.getD j.val 0 = x := by
    simpa [j, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using he
  rw [eq, value] at value'
  exact value' ▸ hw

def branches (k : ℕ) (ws : List V) (a b : V) (r : List V) : List (List V) :=
  (opsS a b).flatMap fun z =>
    if ws.contains z then [] else
      (keepChoices a b r).filterMap fun l =>
        if l.length ≤ k && allCuts (z :: l) then some (canon (z :: l)) else none

def nexts (k : ℕ) (ws : List V) : List (List V) :=
  (pairs ws).flatMap (fun (a, b, r) => branches k ws a b r)

theorem mem_branches {k : ℕ} {ws r kept : List V} {a b z : V}
    (hz : z ∈ basicOpsS a b) (hno : z ∉ ws) (hk : kept ∈ keepChoices a b r)
    (hsize : kept.length ≤ k) (hcuts : allCuts (z :: kept) = true) :
    canon (z :: kept) ∈ branches k ws a b r := by
  have hcontains : ws.contains z = false := by simpa using hno
  simp only [branches, List.mem_flatMap]
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  rw [hcontains]
  simp only [Bool.false_eq_true, ite_false]
  exact List.mem_filterMap.mpr ⟨kept, hk, by simp [hsize, hcuts]⟩

theorem nexts_complete {k : ℕ} {ws : List V} (hn : ws.Nodup) (hne : ws ≠ [goalS])
    (hl : live basicOpsS goalS (k + 1) ws.toFinset) :
    ∃ c ∈ nexts k ws, c.Nodup ∧ live basicOpsS goalS k c.toFinset := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact (hne (singleton_list hn done)).elim
  obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have go {a b : V} (hmem : (a, b, r) ∈ pairs ws) (perm : ws.Perm (a :: b :: r))
      (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOpsS a b) :
      ∃ c ∈ nexts k ws, c.Nodup ∧ live basicOpsS goalS k c.toFinset := by
    obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
    have hznew : z ∉ kept := by
      intro hu
      apply hout
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
    have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
    have hchild : live basicOpsS goalS k (z :: kept).toFinset := by
      simpa [hfin] using tail
    have hc := live_card hchild
    rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
    refine ⟨_, List.mem_flatMap.mpr ⟨(a, b, r), hmem,
      mem_branches hop (fun h => hout (List.mem_toFinset.mpr h)) hk (by omega) (cuts_full hchild)⟩,
      canon_nodup hnd, ?_⟩
    simpa only [canon_toFinset] using hchild
  rcases hm with direct | swap
  · exact go direct hp hs hz
  · exact go swap (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)


-- Packed frontier keys are exact lists of sixteen-bit wire values with a terminal digit.
def pack : List V → ℕ
  | [] => 1
  | v :: vs => v.toNat + 65536 * pack vs

def unpack : ℕ → ℕ → List V
  | 0, _ => []
  | n + 1, v => if v = 1 then [] else BitVec.ofNat 16 (v % 65536) :: unpack n (v / 65536)

theorem pack_pos (l : List V) : 0 < pack l := by
  induction l with
  | nil => decide
  | cons a as ih => simp only [pack]; omega

theorem unpack_pack (l : List V) (n : ℕ) (h : l.length ≤ n) : unpack n (pack l) = l := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons a as ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have hap : a.toNat < 65536 := a.isLt
      have hp := pack_pos as
      have hne : a.toNat + 65536 * pack as ≠ 1 := by omega
      rw [unpack, pack, if_neg hne, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hap,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hap, Nat.zero_add]
      rw [ih n (by simpa using h)]
      simp

def lookupKey (x : ℕ) : BinaryTree ℕ → Bool
  | .nil => false
  | .node y l r => if x = y then true else if x < y then lookupKey x l else lookupKey x r

def everyKey (f : ℕ → Bool) : BinaryTree ℕ → Bool
  | .nil => true
  | .node y l r => f y && everyKey f l && everyKey f r

theorem lookup_sound {f : ℕ → Bool} {x : ℕ} {t : BinaryTree ℕ}
    (hall : everyKey f t = true) (hx : lookupKey x t = true) : f x = true := by
  induction t with
  | nil => simp [lookupKey] at hx
  | node y l r il ir =>
    simp only [everyKey, Bool.and_eq_true] at hall
    unfold lookupKey at hx
    split at hx
    · rename_i h
      simpa only [h] using hall.1.1
    · split at hx
      · exact il hall.1.2 hx
      · exact ir hall.2 hx

theorem every_node {f : ℕ → Bool} {x : ℕ} {l r : BinaryTree ℕ}
    (hx : f x = true) (hl : everyKey f l = true) (hr : everyKey f r = true) :
    everyKey f (.node x l r) = true := by simp [everyKey, hx, hl, hr]

def validate (table : ℕ → BinaryTree ℕ) (k x : ℕ) : Bool :=
  let ws := unpack (k + 1) x
  ws != [goalS] &&
    match k with
    | 0 => true
    | j + 1 => (nexts j ws).all fun c => lookupKey (pack c) (table j)

theorem table_sound {table : ℕ → BinaryTree ℕ}
    (ok : ∀ k ≤ 9, everyKey (validate table k) (table k) = true)
    {k : ℕ} (hk : k ≤ 9) {ws : List V} (hn : ws.Nodup)
    (hm : lookupKey (pack ws) (table k) = true) : ¬ live basicOpsS goalS k ws.toFinset := by
  induction k generalizing ws with
  | zero =>
    intro hl
    have h := lookup_sound (ok 0 hk) hm
    rw [singleton_list hn hl] at h
    simp [validate, unpack_pack] at h
  | succ k ih =>
    intro hl
    have hcard := live_card hl
    rw [List.toFinset_card_of_nodup hn] at hcard
    have h := lookup_sound (ok (k + 1) hk) hm
    simp only [validate, unpack_pack ws (k + 1 + 1) hcard, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨s, hs, hsn, hl'⟩ := nexts_complete hn h.1 hl
    exact ih (by omega) hsn (List.all_eq_true.mp h.2 s hs) hl'

def tier0 : BinaryTree ℕ := .nil

def tier1 : BinaryTree ℕ := .nil

def q2_0 : BinaryTree ℕ :=
  .node 0x1ef83d2043c60 (.node 0x1ef83b4605a1c (.node 0x1ef83b0605e1c (.node 0x1ef83b0605e04 .nil .nil) .nil) (.node 0x1ef83bc605204 (.node 0x1ef83b8605604 .nil .nil) .nil)) (.node 0x1ef83de043060 (.node 0x1ef83da1c3460 (.node 0x1ef83da043460 .nil .nil) .nil) (.node 0x1ef83de1c3060 .nil .nil))

def tier2 : BinaryTree ℕ := q2_0

def q3_0 : BinaryTree ℕ :=
  .node 0x1c180b67356042800 (.node 0x1c18080527e043feb (.node 0x1c0005a1c34602f03 (.node 0x1c00052043ce82f03 (.node 0x1c00052043c602f03 .nil .nil) (.node 0x1c0005a0434e82f03 .nil .nil)) (.node 0x1c0005e1c30602f03 (.node 0x1c0005e0430602f03 .nil .nil) (.node 0x1c18080527e043f63 .nil .nil))) (.node 0x1c180b07252042e00 (.node 0x1c180b0605e042f03 (.node 0x1c18080527e1c3f63 .nil .nil) (.node 0x1c180b0605e1c2f03 .nil .nil)) (.node 0x1c180b4605a1c2f03 (.node 0x1c180b0727e042f03 .nil .nil) (.node 0x1c180b67352042c00 .nil .nil)))) (.node 0x1c5a8ae537a043060 (.node 0x1c5a8865352043800 (.node 0x1c4005a1c30602f03 (.node 0x1c180bc6052042f03 .nil .nil) (.node 0x1c580b67352042800 .nil .nil)) (.node 0x1c5a886537a043961 (.node 0x1c5a886537a043860 .nil .nil) (.node 0x1c5a8965352042800 .nil .nil))) (.node 0x1c800520434e82f03 (.node 0x1c783b0605e1c2901 (.node 0x1c6005a1c30602901 .nil .nil) (.node 0x1c783b4605a1c2901 .nil .nil)) (.node 0x1d204c1803c602f03 (.node 0x1cc00520430602f03 .nil .nil) .nil)))

def q3_1 : BinaryTree ℕ :=
  .node 0x1e981b0725a040600 (.node 0x1e800520434e80603 (.node 0x1da1cc78334602901 (.node 0x1da04c18034e82f03 (.node 0x1d5a8865352042800 .nil .nil) (.node 0x1da1cc18034602f03 .nil .nil)) (.node 0x1de1cc18030602f03 (.node 0x1de04c18030602f03 .nil .nil) (.node 0x1de1cc78330602901 .nil .nil))) (.node 0x1e9818e0052043060 (.node 0x1e98186005a1c3060 (.node 0x1e98180525e1c3660 .nil .nil) (.node 0x1e981885e56043660 .nil .nil)) (.node 0x1e981b0605e1c0603 (.node 0x1e981b0605a1c0600 .nil .nil) (.node 0x1e981b07252040e00 .nil .nil)))) (.node 0x1e981b87252040600 (.node 0x1e981b4605a1c0603 (.node 0x1e981b0725e042f03 (.node 0x1e981b0725e040603 .nil .nil) (.node 0x1e981b0725e1c3663 .nil .nil)) (.node 0x1e981b86052040600 (.node 0x1e981b6725604081c .nil .nil) (.node 0x1e981b86056040603 .nil .nil))) (.node 0x1e981bc6052040603 (.node 0x1e981b87e56043663 (.node 0x1e981b87256040603 .nil .nil) (.node 0x1e981b87eb6735604 .nil .nil)) (.node 0x1e981da0434600603 (.node 0x1e981da0430600600 .nil .nil) .nil)))

def q3_2 : BinaryTree ℕ :=
  .node 0x1ef81885e52043660 (.node 0x1ef03c81c520434e8 (.node 0x1e981de1c30600603 (.node 0x1e981da1c34600603 (.node 0x1e981da1c30600600 .nil .nil) (.node 0x1e981de0430600603 .nil .nil)) (.node 0x1eda8ae5352043060 (.node 0x1eda886537a043060 .nil .nil) (.node 0x1ef03c4a85a1c3060 .nil .nil))) (.node 0x1ef03da1c306004a8 (.node 0x1ef03d20430600cbc (.node 0x1ef03ccbc52043060 .nil .nil) (.node 0x1ef03d20434e8081c .nil .nil)) (.node 0x1ef8180525e1c3060 (.node 0x1ef8180525a1c3660 .nil .nil) (.node 0x1ef8186525a1c3060 .nil .nil)))) (.node 0x1ef8380005e043060 (.node 0x1ef81b0725604081c (.node 0x1ef818e5e52043060 (.node 0x1ef81885e56043060 .nil .nil) (.node 0x1ef81b07252040e1c .nil .nil)) (.node 0x1ef83800052043c60 (.node 0x1ef81b6725204081c .nil .nil) (.node 0x1ef8380005a1c3460 .nil .nil))) (.node 0x1ef83880056043060 (.node 0x1ef8384005a1c3060 (.node 0x1ef8380005e1c3060 .nil .nil) (.node 0x1ef83880052043460 .nil .nil)) (.node 0x1ef83881c56043060 (.node 0x1ef83881c52043460 .nil .nil) .nil)))

def q3_3 : BinaryTree ℕ :=
  .node 0x1f060da1c2f0304a8 (.node 0x1ef83d20430600c00 (.node 0x1ef83b0605604081c (.node 0x1ef83b06052040c00 (.node 0x1ef838c1c52043060 .nil .nil) (.node 0x1ef83b06052040c1c .nil .nil)) (.node 0x1ef83b4605204081c (.node 0x1ef83b0605a1c0400 .nil .nil) (.node 0x1ef83b86052040400 .nil .nil))) (.node 0x1ef83da0430600400 (.node 0x1ef83d2043460081c (.node 0x1ef83d20430600c1c .nil .nil) (.node 0x1ef83d6043060081c .nil .nil)) (.node 0x1f060d2042f030cbc (.node 0x1ef83da1c30600400 .nil .nil) .nil))) (.node 0x1f5e8a80052040603 (.node 0x1f1e0da1c34e82f03 (.node 0x1f060ef035a1c04a8 (.node 0x1f060ef0352040cbc .nil .nil) (.node 0x1f1e0d2043cfc2f03 .nil .nil)) (.node 0x1f4e8ef035204081c (.node 0x1f4e8d2042f03081c .nil .nil) (.node 0x1f5e8860352042800 .nil .nil))) (.node 0x1fa04f9e1060304a8 (.node 0x1f5e8d2043cfc2f03 (.node 0x1f5e8d20428000603 .nil .nil) (.node 0x1fa04e98134e80603 .nil .nil)) (.node 0x1fa1cf9e1060304a8 (.node 0x1fa04f9f3060304a8 .nil .nil) .nil)))

def tier3 : BinaryTree ℕ := (.node 0x1e981da0434e82f03 (.node 0x1d204c1803ce82f03 q3_0 q3_1) (.node 0x1ef838c0052043060 q3_2 q3_3))

def q4_0 : BinaryTree ℕ :=
  .node 0x1c000520434e82f030cbc (.node 0x1c000520430602f030c1c (.node 0x18000706052042f030cbc (.node 0x180006f03520434e8081c (.node 0x180006f03520430600cbc .nil .nil) (.node 0x180006f035a1c306004a8 .nil .nil)) (.node 0x1800074e852042f03081c (.node 0x1800070605a1c2f0304a8 .nil .nil) (.node 0x1c000520430602f030c00 .nil .nil))) (.node 0x1c000520434e828000603 (.node 0x1c000520430602f030cbc (.node 0x1c000520430602f030ca8 .nil .nil) (.node 0x1c000520434602f03081c .nil .nil)) (.node 0x1c000520434e82f03081c (.node 0x1c000520434e82f030800 .nil .nil) .nil))) (.node 0x1c0005a0430602f0304a8 (.node 0x1c00052043cfc30602f03 (.node 0x1c0005204387c34e82f03 (.node 0x1c000520438602f0304a8 .nil .nil) (.node 0x1c00052043ce829010603 .nil .nil)) (.node 0x1c000560430602f03081c (.node 0x1c00052043cfc34e82f03 .nil .nil) .nil)) (.node 0x1c0005a1c30602f0304a8 (.node 0x1c0005a1c306029010600 (.node 0x1c0005a0434e829010603 .nil .nil) (.node 0x1c0005a1c30602f030400 .nil .nil)) (.node 0x1c0005a1c346029010603 (.node 0x1c0005a1c30602f030cbc .nil .nil) .nil)))

def q4_1 : BinaryTree ℕ :=
  .node 0x1c1808052520436632c00 (.node 0x1c180800052043ce82f03 (.node 0x1c0005ebc520430602f03 (.node 0x1c0005a1c56ac30602f03 (.node 0x1c0005a1c520434e82f03 .nil .nil) (.node 0x1c0005e1c306029010603 .nil .nil)) (.node 0x1c180800052043c602f03 (.node 0x1c0005ebc5a1c30602f03 .nil .nil) .nil)) (.node 0x1c18080005e1c30602f03 (.node 0x1c18080005a1c34602f03 (.node 0x1c18080005a0434e82f03 .nil .nil) (.node 0x1c18080005e0430602f03 .nil .nil)) (.node 0x1c1808052520434e82e00 (.node 0x1c1808052520430602e00 .nil .nil) .nil))) (.node 0x1c180805252043cf82f03 (.node 0x1c180805252043ce02f03 (.node 0x1c180805252043c602f03 (.node 0x1c1808052520436eb2c00 .nil .nil) (.node 0x1c180805252043c702f03 .nil .nil)) (.node 0x1c180805252043ce82f03 (.node 0x1c180805252043ce82e03 .nil .nil) .nil)) (.node 0x1c180805252043f632c00 (.node 0x1c180805252043ee82f03 (.node 0x1c180805252043e602f03 .nil .nil) (.node 0x1c180805252043f033cfc .nil .nil)) (.node 0x1c180805252043feb2c00 (.node 0x1c180805252043f632c1c .nil .nil) .nil)))

def q4_2 : BinaryTree ℕ :=
  .node 0x1c18080525a1c3f632400 (.node 0x1c18080525a1c34602f03 (.node 0x1c18080525a043ce82f03 (.node 0x1c18080525a0434602f03 (.node 0x1c1808052560438602f03 .nil .nil) (.node 0x1c18080525a0434e82f03 .nil .nil)) (.node 0x1c18080525a1c30602e00 (.node 0x1c18080525a1434e82f03 .nil .nil) (.node 0x1c18080525a1c34002f03 .nil .nil))) (.node 0x1c18080525a1c3c602f03 (.node 0x1c18080525a1c36602f01 (.node 0x1c18080525a1c34e02f03 .nil .nil) (.node 0x1c18080525a1c36602f03 .nil .nil)) (.node 0x1c18080525a1c3f0334e8 (.node 0x1c18080525a1c3e602f03 .nil .nil) .nil))) (.node 0x1c18080525e1c34602f03 (.node 0x1c18080525e1430602f03 (.node 0x1c18080525e0434e82f03 (.node 0x1c18080525e0430602f03 .nil .nil) (.node 0x1c18080525e043c602f03 .nil .nil)) (.node 0x1c18080525e1c30602f03 (.node 0x1c18080525e1c30602f01 .nil .nil) .nil)) (.node 0x1c18080527a0434e82e03 (.node 0x1c180805272643f030cbc (.node 0x1c18080525e1c36602901 .nil .nil) (.node 0x1c180805276043f63081c .nil .nil)) (.node 0x1c18080527a043ce80603 (.node 0x1c18080527a0434e82f03 .nil .nil) .nil)))

def q4_3 : BinaryTree ℕ :=
  .node 0x1c18086535204280014a8 (.node 0x1c18086005a1c30602901 (.node 0x1c18084005a1c30602f03 (.node 0x1c18080527e0434e82f03 (.node 0x1c18080527e0430602f03 .nil .nil) (.node 0x1c18080527e1c30602f03 .nil .nil)) (.node 0x1c18084525e1c30602f03 (.node 0x1c18084525a1c34602f03 .nil .nil) .nil)) (.node 0x1c18086035a1c34602901 (.node 0x1c180860352043ce82901 (.node 0x1c1808603520434e82800 .nil .nil) (.node 0x1c18086035a0434e82901 .nil .nil)) (.node 0x1c18086525a1c30602f01 (.node 0x1c18086035e1c30602901 .nil .nil) .nil))) (.node 0x1c1808653560438602901 (.node 0x1c180865352043c602f03 (.node 0x1c1808653520434e82c00 (.node 0x1c1808653520430602c00 .nil .nil) (.node 0x1c18086535204380004a8 .nil .nil)) (.node 0x1c1808653560430602800 (.node 0x1c180865352043ce82f03 .nil .nil) .nil)) (.node 0x1c18086535e0430602f03 (.node 0x1c18086535a1c34602f03 (.node 0x1c18086535a0434e82f03 .nil .nil) (.node 0x1c18086535e0430602901 .nil .nil)) (.node 0x1c18086537a0430602ca8 (.node 0x1c18086535e1c30602f03 .nil .nil) .nil)))

def q4_4 : BinaryTree ℕ :=
  .node 0x1c180885e560436602901 (.node 0x1c18088525a0434e82f03 (.node 0x1c180881c520434602f03 (.node 0x1c18086537b0556ac3860 (.node 0x1c18086537a04396104a8 .nil .nil) (.node 0x1c1808800520434e82f03 .nil .nil)) (.node 0x1c180881c560430602f03 (.node 0x1c180881c520434e82f03 .nil .nil) (.node 0x1c180885252043ce82f03 .nil .nil))) (.node 0x1c180885e52043c602f03 (.node 0x1c180885e520434e82f01 (.node 0x1c180885c520434e82f03 .nil .nil) (.node 0x1c180885e520436602f01 .nil .nil)) (.node 0x1c180885e560430602f01 (.node 0x1c180885e52043ce82f03 .nil .nil) .nil))) (.node 0x1c1808c00520430602f03 (.node 0x1c180885e5a1c34602f03 (.node 0x1c180885e560736e82901 (.node 0x1c180885e560736602901 .nil .nil) (.node 0x1c180885e5a0434e82f03 .nil .nil)) (.node 0x1c180885e5e1c30602f03 (.node 0x1c180885e5e0430602f03 .nil .nil) .nil)) (.node 0x1c1808c5e5e1c30602f03 (.node 0x1c1808c5252043c602f03 (.node 0x1c1808c1c520430602f03 .nil .nil) (.node 0x1c1808c525e0430602f03 .nil .nil)) (.node 0x1c180905252043cfc2f03 (.node 0x1c1808e5e520430602f01 .nil .nil) .nil)))

def q4_5 : BinaryTree ℕ :=
  .node 0x1c180b06056042f03081c (.node 0x1c180af03881c520434e8 (.node 0x1c180ae53520430602ca8 (.node 0x1c180a800520434e80603 (.node 0x1c18096535204280004a8 .nil .nil) (.node 0x1c180a8527a0434e80603 .nil .nil)) (.node 0x1c180af0384a85a1c3060 (.node 0x1c180ae537a04306004a8 .nil .nil) .nil)) (.node 0x1c180b06052042f030ca8 (.node 0x1c180b06052042f030c00 (.node 0x1c180af038cbc52043060 .nil .nil) (.node 0x1c180b06052042f030c1c .nil .nil)) (.node 0x1c180b06052043cfc2f03 (.node 0x1c180b06052042f030cbc .nil .nil) .nil))) (.node 0x1c180b0605a1c56ac2f03 (.node 0x1c180b0605a1c2f0304a8 (.node 0x1c180b0605a1c29010600 (.node 0x1c180b0605a042f0304a8 .nil .nil) (.node 0x1c180b0605a1c2f030400 .nil .nil)) (.node 0x1c180b0605a1c34e82f03 (.node 0x1c180b0605a1c2f030cbc .nil .nil) .nil)) (.node 0x1c180b06084a85a1c2f03 (.node 0x1c180b0605ebc52042f03 (.node 0x1c180b0605e1c29010603 .nil .nil) (.node 0x1c180b0605ebc5a1c2f03 .nil .nil)) (.node 0x1c180b060af0352040cbc (.node 0x1c180b0608cbc52042f03 .nil .nil) .nil)))

def q4_6 : BinaryTree ℕ :=
  .node 0x1c180b07252043ce82f03 (.node 0x1c180b07252042f010e1c (.node 0x1c180b07252042c000603 (.node 0x1c180b072520428000600 (.node 0x1c180b07052042f030cbc .nil .nil) (.node 0x1c180b072520429010e00 .nil .nil)) (.node 0x1c180b07252042f010cbc (.node 0x1c180b07252042e032ca8 .nil .nil) .nil)) (.node 0x1c180b07252042f032cbc (.node 0x1c180b07252042f032c1c (.node 0x1c180b07252042f032c00 .nil .nil) (.node 0x1c180b07252042f032ca8 .nil .nil)) (.node 0x1c180b07252043c7c2f03 (.node 0x1c180b07252043c602f03 .nil .nil) .nil))) (.node 0x1c180b0725a0434e82f03 (.node 0x1c180b07256042f01081c (.node 0x1c180b07252043cfc2f03 (.node 0x1c180b07252043cfc2e03 .nil .nil) (.node 0x1c180b072560428000603 .nil .nil)) (.node 0x1c180b0725a0429010600 (.node 0x1c180b0725604387c2f03 .nil .nil) .nil)) (.node 0x1c180b0725e042f032901 (.node 0x1c180b0725a1c56ac2f01 (.node 0x1c180b0725a1c34602f03 .nil .nil) (.node 0x1c180b0725e0429010603 .nil .nil)) (.node 0x1c180b0725e1c30602f03 (.node 0x1c180b0725e0430602f03 .nil .nil) .nil)))

def q4_7 : BinaryTree ℕ :=
  .node 0x1c180b4e8881c52042f03 (.node 0x1c180b0727a042f0304a8 (.node 0x1c180b07276ec5a1c2f03 (.node 0x1c180b07272042f030cbc (.node 0x1c180b0725ebc52042f01 .nil .nil) (.node 0x1c180b07276042f03081c .nil .nil)) (.node 0x1c180b0727a042e0304a8 (.node 0x1c180b0727a042ca80603 .nil .nil) .nil)) (.node 0x1c180b4605a1c29010603 (.node 0x1c180b0727efc52042f03 (.node 0x1c180b0727b055ebc2f03 .nil .nil) (.node 0x1c180b46052042f03081c .nil .nil)) (.node 0x1c180b4725a1c34602f03 (.node 0x1c180b47252043c7c2f03 .nil .nil) .nil))) (.node 0x1c180b6735604387c2901 (.node 0x1c180b67256042901081c (.node 0x1c180b4e8b0605a1c2f03 (.node 0x1c180b4e8af035204081c .nil .nil) (.node 0x1c180b67252042f01081c .nil .nil)) (.node 0x1c180b67352043cfc2f03 (.node 0x1c180b673520428000400 .nil .nil) .nil)) (.node 0x1c180b87252043ce82f03 (.node 0x1c180b86052042f0304a8 (.node 0x1c180b6735a1c34e82f03 .nil .nil) (.node 0x1c180b872520429010600 .nil .nil)) (.node 0x1c180b8727a04060304a8 (.node 0x1c180b872560429010603 .nil .nil) .nil)))

def q4_8 : BinaryTree ℕ :=
  .node 0x1c58086035a1c30602901 (.node 0x1c400520430602f03081c (.node 0x1c180b87eb67356042901 (.node 0x1c180b87cb4e852042f03 (.node 0x1c180b87c520434e82f03 .nil .nil) (.node 0x1c180b87e560436632901 .nil .nil)) (.node 0x1c180bcfcb06052042f03 (.node 0x1c180bc7252043c602f03 .nil .nil) (.node 0x1c380885e560734e82901 .nil .nil))) (.node 0x1c58080525a1c34602f03 (.node 0x1c4a8c0005a1c30602f03 (.node 0x1c4005a1c306029010603 .nil .nil) (.node 0x1c5808052520436632800 .nil .nil)) (.node 0x1c58084525a1c30602f03 (.node 0x1c58080525e1c30602f03 .nil .nil) .nil))) (.node 0x1c580b0725a0429010603 (.node 0x1c58086535a1c30602f03 (.node 0x1c5808653520438602901 (.node 0x1c5808653520430602800 .nil .nil) (.node 0x1c58086535a0430602901 .nil .nil)) (.node 0x1c580b072520428000603 (.node 0x1c580b0605a1c29010603 .nil .nil) .nil)) (.node 0x1c580b87e520436632901 (.node 0x1c580b6735204387c2901 (.node 0x1c580b0725a1c36632901 .nil .nil) (.node 0x1c580b872520429010603 .nil .nil)) (.node 0x1c5a88052520428001603 (.node 0x1c580b87eb67352042901 .nil .nil) .nil)))

def q4_9 : BinaryTree ℕ :=
  .node 0x1c5a88653520430602800 (.node 0x1c5a880527a0438600603 (.node 0x1c5a880525a0434e82f03 (.node 0x1c5a8805252043c602f03 (.node 0x1c5a88052520438602e03 .nil .nil) (.node 0x1c5a8805252043ce82f03 .nil .nil)) (.node 0x1c5a880527a0430602e03 (.node 0x1c5a880525e0430602f03 .nil .nil) .nil)) (.node 0x1c5a886035a0430602901 (.node 0x1c5a88603520430602800 (.node 0x1c5a880527a0439610603 .nil .nil) (.node 0x1c5a88603520438602901 .nil .nil)) (.node 0x1c5a88653520430000800 (.node 0x1c5a88653520428001000 .nil .nil) .nil))) (.node 0x1c5a88653520438682901 (.node 0x1c5a88653520438602901 (.node 0x1c5a88653520436632800 (.node 0x1c5a88653520434e82800 .nil .nil) (.node 0x1c5a88653520438602800 .nil .nil)) (.node 0x1c5a88653520438602f03 (.node 0x1c5a8865352043860291d .nil .nil) .nil)) (.node 0x1c5a8865352043961281c (.node 0x1c5a8865352043901387c (.node 0x1c5a88653520438702901 .nil .nil) (.node 0x1c5a88653520439612800 .nil .nil)) (.node 0x1c5a886535a0430602901 (.node 0x1c5a8865352043ce82901 .nil .nil) .nil)))

def q4_10 : BinaryTree ℕ :=
  .node 0x1c5a8ae53520430602800 (.node 0x1c5a886537b0552043860 (.node 0x1c5a8865372043961081c (.node 0x1c5a886535a0438602901 (.node 0x1c5a886535a0434e82901 .nil .nil) (.node 0x1c5a88653720430600800 .nil .nil)) (.node 0x1c5a886537a0430602901 (.node 0x1c5a886537a0430602800 .nil .nil) .nil)) (.node 0x1c5a896535204387c2901 (.node 0x1c5a88e535a0430602901 (.node 0x1c5a88e53520438602901 .nil .nil) (.node 0x1c5a89052520428000603 .nil .nil)) (.node 0x1c5a8a8527a0430600603 (.node 0x1c5a8a800520430600603 .nil .nil) .nil))) (.node 0x1c600520430602901081c (.node 0x1c5a8b673865352042800 (.node 0x1c5a8b07286535a042901 (.node 0x1c5a8b072865352042800 .nil .nil) (.node 0x1c5a8b072a80052040603 .nil .nil)) (.node 0x1c5a8b8728e5352042901 (.node 0x1c5a8b872865352042901 .nil .nil) .nil)) (.node 0x1c78080525e1c30602901 (.node 0x1c603c5a85a1c30602901 (.node 0x1c603c4a85a1c30602901 .nil .nil) (.node 0x1c78080525a1c36602901 .nil .nil)) (.node 0x1c78086535a1c30602901 (.node 0x1c78086525a1c30602901 .nil .nil) .nil)))

def q4_11 : BinaryTree ℕ :=
  .node 0x1c783b060520429010c1c (.node 0x1c78380005a1c34602901 (.node 0x1c780b072520429010e1c (.node 0x1c780885e560730602901 (.node 0x1c780885e560430602901 .nil .nil) (.node 0x1c7808e5e520430602901 .nil .nil)) (.node 0x1c780b67252042901081c (.node 0x1c780b07256042901081c .nil .nil) .nil)) (.node 0x1c783881c520434e82f03 (.node 0x1c78384005a1c30602901 (.node 0x1c78380005e1c30602901 .nil .nil) (.node 0x1c783881c520434602901 .nil .nil)) (.node 0x1c7838c1c520430602901 (.node 0x1c783881c560430602901 .nil .nil) .nil))) (.node 0x1c800520434e829010603 (.node 0x1c783b0605a1c2f0304a8 (.node 0x1c783b06056042901081c (.node 0x1c783b06052042f030cbc .nil .nil) (.node 0x1c783b0605a1c29010400 .nil .nil)) (.node 0x1c800520430602f0304a8 (.node 0x1c783b46052042901081c .nil .nil) .nil)) (.node 0x1c81cc603520434e82901 (.node 0x1c81cc000520434e82f03 (.node 0x1c8005a1c30602f0304a8 .nil .nil) (.node 0x1c81cc180520434e82f03 .nil .nil)) (.node 0x1c98080525a0434e82f03 (.node 0x1c980805252043ce82f03 .nil .nil) .nil)))

def q4_12 : BinaryTree ℕ :=
  .node 0x1d18080527a7c2f0304a8 (.node 0x1cda88653520438602901 (.node 0x1cd80805252043c602f03 (.node 0x1ccbcc000520430602f03 (.node 0x1c980885e520434e82f03 .nil .nil) (.node 0x1ccbcc603520430602901 .nil .nil)) (.node 0x1cd808c52520430602f03 (.node 0x1cd8080525e0430602f03 .nil .nil) (.node 0x1cda8805252043ce82f03 .nil .nil))) (.node 0x1d180805252043cfc2f03 (.node 0x1cda886535a0430602901 (.node 0x1cda8865352043ce82901 .nil .nil) (.node 0x1cda88e53520430602901 .nil .nil)) (.node 0x1d180805272642f030cbc (.node 0x1d18080525a1c34e82f03 .nil .nil) .nil))) (.node 0x1d204c18030602f030cbc (.node 0x1d204c18030602f030c00 (.node 0x1d204c00030602f030cbc (.node 0x1d18086535204280004a8 .nil .nil) (.node 0x1d204c00034e82f03081c .nil .nil)) (.node 0x1d204c18030602f030ca8 (.node 0x1d204c18030602f030c1c .nil .nil) .nil)) (.node 0x1d204c18034e82f03081c (.node 0x1d204c18034e828000603 (.node 0x1d204c18034602f03081c .nil .nil) (.node 0x1d204c18034e82f030800 .nil .nil)) (.node 0x1d204c18038602f0304a8 (.node 0x1d204c18034e82f030cbc .nil .nil) .nil)))

def q4_13 : BinaryTree ℕ :=
  .node 0x1d204c4a830602f03081c (.node 0x1d204c1808cbc30602f03 (.node 0x1d204c1805a1c34e82f03 (.node 0x1d204c1803cfc30602f03 (.node 0x1d204c1803ce829010603 .nil .nil) (.node 0x1d204c1803cfc34e82f03 .nil .nil)) (.node 0x1d204c180881c34e82f03 (.node 0x1d204c1805ebc30602f03 .nil .nil) .nil)) (.node 0x1d204c180b4e82f03081c (.node 0x1d204c180af0334e8081c (.node 0x1d204c180af0330600cbc .nil .nil) (.node 0x1d204c180b0602f030cbc .nil .nil)) (.node 0x1d204c1d234e82f03081c (.node 0x1d204c1d230602f030cbc .nil .nil) .nil))) (.node 0x1d204c783306029010c1c (.node 0x1d204c5a8386029010603 (.node 0x1d204c5a830602f030cbc (.node 0x1d204c5a8306028000603 .nil .nil) (.node 0x1d204c5a834e82f03081c .nil .nil)) (.node 0x1d204c60334e82901081c (.node 0x1d204c603306029010cbc .nil .nil) .nil)) (.node 0x1d214c18030602f030cbc (.node 0x1d204c78334602901081c (.node 0x1d204c78330602f030cbc .nil .nil) (.node 0x1d204c78334e82f03081c .nil .nil)) (.node 0x1d256c0005a1c34e82f03 (.node 0x1d214c18034e82f03081c .nil .nil) .nil)))

def q4_14 : BinaryTree ℕ :=
  .node 0x1d256c5a85a1c34e82f03 (.node 0x1d256c1805e1c30602f03 (.node 0x1d256c1805a0434e82f03 (.node 0x1d256c18052043ce82f03 (.node 0x1d256c18052043c602f03 .nil .nil) (.node 0x1d256c18056ac38602f03 .nil .nil)) (.node 0x1d256c1805e0430602f03 (.node 0x1d256c1805a1c34602f03 .nil .nil) .nil)) (.node 0x1d256c1805ebc34e82f03 (.node 0x1d256c1805ebc30602f01 (.node 0x1d256c1805eac30602f03 .nil .nil) (.node 0x1d256c1805ebc30602f03 .nil .nil)) (.node 0x1d256c4a85a1c30602f03 (.node 0x1d256c1807b053ce80603 .nil .nil) .nil))) (.node 0x1d604c18030602f03081c (.node 0x1d384c603306029010cbc (.node 0x1d256c5a87b0538600603 (.node 0x1d256c5a85ebc30602f03 .nil .nil) (.node 0x1d384b072460329010cbc .nil .nil)) (.node 0x1d5a886535204387c2901 (.node 0x1d5a88052520428000603 .nil .nil) .nil)) (.node 0x1d604c7d330602901081c (.node 0x1d604c78330602901081c (.node 0x1d604c5a830602f03081c .nil .nil) (.node 0x1d604c7ab30602901081c .nil .nil)) (.node 0x1d656c1805e1c30602f03 (.node 0x1d604c7fb30602901081c .nil .nil) .nil)))

def q4_15 : BinaryTree ℕ :=
  .node 0x1da1cc18056ac30602f03 (.node 0x1da1cc180306029010600 (.node 0x1da04c18034e829010603 (.node 0x1d657c5a85a1c30602f03 (.node 0x1d657c1805ebc30602f03 .nil .nil) (.node 0x1da04c18030602f0304a8 .nil .nil)) (.node 0x1da1cc00030602f0304a8 (.node 0x1da04c5a8306029010603 .nil .nil) .nil)) (.node 0x1da1cc180346029010603 (.node 0x1da1cc18030602f0304a8 (.node 0x1da1cc18030602f030400 .nil .nil) (.node 0x1da1cc18030602f030cbc .nil .nil)) (.node 0x1da1cc180520434e82f03 (.node 0x1da1cc18034e830602f03 .nil .nil) .nil))) (.node 0x1da1cc6033060290104a8 (.node 0x1da1cc180af03306004a8 (.node 0x1da1cc18084a830602f03 (.node 0x1da1cc1805ebc30602f03 .nil .nil) (.node 0x1da1cc1808cbc30602f03 .nil .nil)) (.node 0x1da1cc580306029010603 (.node 0x1da1cc180b0602f0304a8 .nil .nil) .nil)) (.node 0x1da1cd6acc18030602f03 (.node 0x1da1cc78330602f0304a8 (.node 0x1da1cc783306029010400 .nil .nil) (.node 0x1da1cd204c18034e82f03 .nil .nil)) (.node 0x1da56c1805eac30602f03 (.node 0x1da56c1805a0434e82f03 .nil .nil) .nil)))

def q4_16 : BinaryTree ℕ :=
  .node 0x1e8005a1c3060060304a8 (.node 0x1de56c1805e0430602f03 (.node 0x1da5ec1805ebc30602f01 (.node 0x1da5ec1805a1c34602f03 (.node 0x1da5ec18056ac30602f01 .nil .nil) (.node 0x1da5ec1805e1c30602f03 .nil .nil)) (.node 0x1da5ec1807b0534e82f03 (.node 0x1da5ec1805ebc30602f03 .nil .nil) (.node 0x1de1cc180306029010603 .nil .nil))) (.node 0x1debcda1cc18030602f03 (.node 0x1de5fc1805ebc30602f03 (.node 0x1de5ec1805e1c30602f03 .nil .nil) (.node 0x1debcd204c18030602f03 .nil .nil)) (.node 0x1e80052043060060304a8 (.node 0x1e180b07252042f030cbc .nil .nil) .nil))) (.node 0x1e901d20430600cbc0603 (.node 0x1e901c4a85a1c30600603 (.node 0x1e901885e520434e80603 (.node 0x1e800b0725204060304a8 .nil .nil) (.node 0x1e901b07252040cbc0603 .nil .nil)) (.node 0x1e901ccbc520430600603 (.node 0x1e901c81c520434e80603 .nil .nil) .nil)) (.node 0x1e901da1c3060060304a8 (.node 0x1e901d2565a1c34e80603 (.node 0x1e901d20434e8081c0603 .nil .nil) (.node 0x1e901d2565ebc30600603 .nil .nil)) (.node 0x1e901da5e56ac30600603 (.node 0x1e901da5e520434e80603 .nil .nil) .nil)))

def q4_17 : BinaryTree ℕ :=
  .node 0x1e9818052520430600e00 (.node 0x1e980b07252042e0304a8 (.node 0x1e98086537a04306004a8 (.node 0x1e98080527a0434e80603 (.node 0x1e9808052520434e82e03 .nil .nil) (.node 0x1e98086535204386004a8 .nil .nil)) (.node 0x1e980ae535204306004a8 (.node 0x1e980a852520434e80603 .nil .nil) .nil)) (.node 0x1e98180005a1c30600600 (.node 0x1e980b8725204060304a8 (.node 0x1e980b0727a04060304a8 .nil .nil) (.node 0x1e980b87e520434e80603 .nil .nil)) (.node 0x1e98180005e1c30600603 (.node 0x1e98180005a1c34600603 .nil .nil) .nil))) (.node 0x1e9818052560438600603 (.node 0x1e981805252043c602f03 (.node 0x1e9818052520438600600 (.node 0x1e9818052520436600e1c .nil .nil) (.node 0x1e981805252043c600603 .nil .nil)) (.node 0x1e981805256043660081c (.node 0x1e981805252043ce82f03 .nil .nil) .nil)) (.node 0x1e98180525a0434e82f03 (.node 0x1e98180525a0430600600 (.node 0x1e98180525604387c3663 .nil .nil) (.node 0x1e98180525a0434600603 .nil .nil)) (.node 0x1e98180525a1c30600e00 (.node 0x1e98180525a1c30600600 .nil .nil) .nil)))

def q4_18 : BinaryTree ℕ :=
  .node 0x1e98184005a1c30600603 (.node 0x1e98180525e1c30600600 (.node 0x1e98180525a1c36600603 (.node 0x1e98180525a1c34602f03 (.node 0x1e98180525a1c34600603 .nil .nil) (.node 0x1e98180525a1c36600600 .nil .nil)) (.node 0x1e98180525e0430602f03 (.node 0x1e98180525e0430600603 .nil .nil) .nil)) (.node 0x1e98180525e1c36633060 (.node 0x1e98180525e1c30602f03 (.node 0x1e98180525e1c30600603 .nil .nil) (.node 0x1e98180525e1c34600603 .nil .nil)) (.node 0x1e98180527a7c160304a8 (.node 0x1e98180527a0434e80603 .nil .nil) .nil))) (.node 0x1e98186525a1c56ac3060 (.node 0x1e981860384a85a1c3060 (.node 0x1e98184525e1c30600603 (.node 0x1e98184525a1c34600603 .nil .nil) (.node 0x1e981860052043060081c .nil .nil)) (.node 0x1e98186525a1c30600600 (.node 0x1e981865256043060081c .nil .nil) .nil)) (.node 0x1e9818800560430600603 (.node 0x1e9818800520434600603 (.node 0x1e9818800520430600600 .nil .nil) (.node 0x1e9818800520434e82f03 .nil .nil)) (.node 0x1e981881c520434600603 (.node 0x1e981881c520430600600 .nil .nil) .nil)))

def q4_19 : BinaryTree ℕ :=
  .node 0x1e981885e560430600600 (.node 0x1e981885e520432600400 (.node 0x1e9818852520434e82f03 (.node 0x1e9818852520430600600 (.node 0x1e981881c560430600603 .nil .nil) (.node 0x1e9818852520434600603 .nil .nil)) (.node 0x1e981885e520430600600 (.node 0x1e9818852560430600603 .nil .nil) .nil)) (.node 0x1e981885e520434e82603 (.node 0x1e981885e520434602f03 (.node 0x1e981885e520434600603 .nil .nil) (.node 0x1e981885e520434680603 .nil .nil)) (.node 0x1e981885e520436600603 (.node 0x1e981885e520436600600 .nil .nil) .nil))) (.node 0x1e981885e5a1c30600600 (.node 0x1e981885e560434600603 (.node 0x1e981885e5604306006ab (.node 0x1e981885e560430600603 .nil .nil) (.node 0x1e981885e560430602f03 .nil .nil)) (.node 0x1e981885e560c30600603 (.node 0x1e981885e560436633060 .nil .nil) .nil)) (.node 0x1e981885e7264160304a8 (.node 0x1e981885e5e1c30600603 (.node 0x1e981885e5a1c34600603 .nil .nil) (.node 0x1e981885e720434e80603 .nil .nil)) (.node 0x1e9818c00520430600603 (.node 0x1e981885e865356043060 .nil .nil) .nil)))

def q4_20 : BinaryTree ℕ :=
  .node 0x1e981b0605a04060304a8 (.node 0x1e981a852520434e80603 (.node 0x1e9818e038ca852043060 (.node 0x1e9818c5e560430600603 (.node 0x1e9818c5e520434600603 .nil .nil) (.node 0x1e9818c5e5e1c30600603 .nil .nil)) (.node 0x1e981a800520434e80603 (.node 0x1e9818e5e520430600600 .nil .nil) (.node 0x1e981a81c520434e80603 .nil .nil))) (.node 0x1e981b06052040c1c0603 (.node 0x1e981b0005a1c060304a8 (.node 0x1e981a85e520434e80603 .nil .nil) (.node 0x1e981b0605204081c0600 .nil .nil)) (.node 0x1e981b0605604081c0603 (.node 0x1e981b06052042f030cbc .nil .nil) .nil))) (.node 0x1e981b0605ebc5a1c0603 (.node 0x1e981b0605a1c2f0304a8 (.node 0x1e981b0605a1c060304a8 (.node 0x1e981b0605a1c06030400 .nil .nil) (.node 0x1e981b0605a1c0cbc0603 .nil .nil)) (.node 0x1e981b0605a1c56ac0603 (.node 0x1e981b0605a1c34e80603 .nil .nil) .nil)) (.node 0x1e981b072520408000600 (.node 0x1e981b06086035a1c04a8 (.node 0x1e981b06084a85a1c0603 .nil .nil) (.node 0x1e981b0625a1c060304a8 .nil .nil)) (.node 0x1e981b07252040c000603 (.node 0x1e981b0725204081c0600 .nil .nil) .nil)))

def q4_21 : BinaryTree ℕ :=
  .node 0x1e981b0725604081c0600 (.node 0x1e981b07252042f030c1c (.node 0x1e981b07252040e1c0600 (.node 0x1e981b07252040e030ca8 (.node 0x1e981b07252040c3c0603 .nil .nil) (.node 0x1e981b07252040e030cbc .nil .nil)) (.node 0x1e981b07252042f030c00 (.node 0x1e981b07252040e1c0603 .nil .nil) .nil)) (.node 0x1e981b07252043c7c0603 (.node 0x1e981b072520436630c1c (.node 0x1e981b07252042f030ca8 .nil .nil) (.node 0x1e981b0725204387c0600 .nil .nil)) (.node 0x1e981b072560408000603 (.node 0x1e981b07252043cfc2f03 .nil .nil) .nil))) (.node 0x1e981b072560c081c0603 (.node 0x1e981b07256042f03081c (.node 0x1e981b0725604081c06ab (.node 0x1e981b0725604081c0603 .nil .nil) (.node 0x1e981b07256040c1c0603 .nil .nil)) (.node 0x1e981b0725604387c0603 (.node 0x1e981b07256043663081c .nil .nil) .nil)) (.node 0x1e981b0725a040cbc0603 (.node 0x1e981b0725a04060304a8 (.node 0x1e981b0725a0406030400 .nil .nil) (.node 0x1e981b0725a040ca80603 .nil .nil)) (.node 0x1e981b0725a042f0304a8 (.node 0x1e981b0725a040e0304a8 .nil .nil) .nil)))

def q4_22 : BinaryTree ℕ :=
  .node 0x1e981b0725e1c52040603 (.node 0x1e981b0725a1c34e82f03 (.node 0x1e981b0725a1c160304a8 (.node 0x1e981b0725a0c060304a8 (.node 0x1e981b0725a0456ac0603 .nil .nil) (.node 0x1e981b0725a1c14a80603 .nil .nil)) (.node 0x1e981b0725a1c34600603 (.node 0x1e981b0725a1c30600600 .nil .nil) .nil)) (.node 0x1e981b0725a1c56ac0600 (.node 0x1e981b0725a1c52040600 (.node 0x1e981b0725a1c36630400 .nil .nil) (.node 0x1e981b0725a1c56040603 .nil .nil)) (.node 0x1e981b0725e1c30600603 (.node 0x1e981b0725a1c56ac2f03 .nil .nil) .nil))) (.node 0x1e981b07286535604081c (.node 0x1e981b07276ec5a1c0603 (.node 0x1e981b0725eac5a040603 (.node 0x1e981b0725e1c56040603 .nil .nil) (.node 0x1e981b0725ebc52042f03 .nil .nil)) (.node 0x1e981b0727b055ebc0603 (.node 0x1e981b0727a04060304a8 .nil .nil) .nil)) (.node 0x1e981b072885e56040603 (.node 0x1e981b07286535a1c56ac (.node 0x1e981b07286535a0404a8 .nil .nil) (.node 0x1e981b072885e52040600 .nil .nil)) (.node 0x1e981b4605204081c0603 (.node 0x1e981b2725204081c0400 .nil .nil) .nil)))

def q4_23 : BinaryTree ℕ :=
  .node 0x1e981b8608653520404a8 (.node 0x1e981b860520406030400 (.node 0x1e981b4e8b0605a1c0603 (.node 0x1e981b4725604081c0603 (.node 0x1e981b47252043c7c0603 .nil .nil) (.node 0x1e981b4725a1c34600603 .nil .nil)) (.node 0x1e981b673b0725604081c (.node 0x1e981b6725204081c0600 .nil .nil) .nil)) (.node 0x1e981b860520434e80603 (.node 0x1e981b86052040cbc0603 (.node 0x1e981b8605204060304a8 .nil .nil) (.node 0x1e981b86052042f0304a8 .nil .nil)) (.node 0x1e981b8605a1c060304a8 (.node 0x1e981b86056ac52040603 .nil .nil) .nil))) (.node 0x1e981b87252040ca80603 (.node 0x1e981b8685204060304a8 (.node 0x1e981b8608e03520404a8 (.node 0x1e981b8608ca852040603 .nil .nil) (.node 0x1e981b8625204060304a8 .nil .nil)) (.node 0x1e981b8725204060304a8 (.node 0x1e981b872520406030400 .nil .nil) .nil)) (.node 0x1e981b872520434e80603 (.node 0x1e981b87252040e0304a8 (.node 0x1e981b87252040cbc0603 .nil .nil) (.node 0x1e981b87252042f0304a8 .nil .nil)) (.node 0x1e981b87256ac52040603 (.node 0x1e981b87252043ce80603 .nil .nil) .nil)))

def q4_24 : BinaryTree ℕ :=
  .node 0x1e981b87eb07256040603 (.node 0x1e981b87e520430600600 (.node 0x1e981b87c520434e80603 (.node 0x1e981b8728e53520404a8 (.node 0x1e981b8728653520404a8 .nil .nil) (.node 0x1e981b87a5204060304a8 .nil .nil)) (.node 0x1e981b87e520414a80603 (.node 0x1e981b87cb4e852040603 .nil .nil) (.node 0x1e981b87e5204160304a8 .nil .nil))) (.node 0x1e981b87e520436630400 (.node 0x1e981b87e520434e80603 (.node 0x1e981b87e520434600603 .nil .nil) (.node 0x1e981b87e520434e82f03 .nil .nil)) (.node 0x1e981b87eb07252040600 (.node 0x1e981b87e560430600603 .nil .nil) .nil))) (.node 0x1e981c5a8b0605a1c0603 (.node 0x1e981c5a886035a1c3060 (.node 0x1e981bc7e520434600603 (.node 0x1e981b87eb67352040400 .nil .nil) (.node 0x1e981bce8b86052040603 .nil .nil)) (.node 0x1e981c5a886535a043060 (.node 0x1e981c5a8865352043860 .nil .nil) .nil)) (.node 0x1e981c78380525a1c3460 (.node 0x1e981c5a8b86052040603 (.node 0x1e981c5a8b0725a040603 .nil .nil) (.node 0x1e981c5a8b87252040603 .nil .nil)) (.node 0x1e981c783885e52043460 (.node 0x1e981c78380525e1c3060 .nil .nil) .nil)))

def q4_25 : BinaryTree ℕ :=
  .node 0x1e981d2565e1c30600603 (.node 0x1e981d20434e82f03081c (.node 0x1e981d20430600c1c0603 (.node 0x1e981c783b0725604081c (.node 0x1e981c783b07252040c1c .nil .nil) (.node 0x1e981d2043060081c0600 .nil .nil)) (.node 0x1e981d2043460081c0603 (.node 0x1e981d20430602f030cbc .nil .nil) .nil)) (.node 0x1e981d2565a1c30600600 (.node 0x1e981d204387c34e80603 (.node 0x1e981d2043860060304a8 .nil .nil) (.node 0x1e981d25656ac38600603 .nil .nil)) (.node 0x1e981d2565a1c34e82f03 (.node 0x1e981d2565a1c34600603 .nil .nil) .nil))) (.node 0x1e981da04306006030400 (.node 0x1e981d6565e1c30600603 (.node 0x1e981d6043060081c0603 (.node 0x1e981d2565ebc30602f03 .nil .nil) (.node 0x1e981d60486533060081c .nil .nil)) (.node 0x1e981d7acb0725a1c0603 (.node 0x1e981d7ac86535a1c3060 .nil .nil) .nil)) (.node 0x1e981da0434e829010603 (.node 0x1e981da0430600cbc0603 (.node 0x1e981da043060060304a8 .nil .nil) (.node 0x1e981da0430602f0304a8 .nil .nil)) (.node 0x1e981da0456ac30600603 (.node 0x1e981da0434e830600603 .nil .nil) .nil)))

def q4_26 : BinaryTree ℕ :=
  .node 0x1e981da1c84a830600603 (.node 0x1e981da1c306006030400 (.node 0x1e981da04b860060304a8 (.node 0x1e981da048e03306004a8 (.node 0x1e981da048ca830600603 .nil .nil) (.node 0x1e981da04b072060304a8 .nil .nil)) (.node 0x1e981da0c3060060304a8 (.node 0x1e981da04c5a830600603 .nil .nil) .nil)) (.node 0x1e981da1c34e830600603 (.node 0x1e981da1c30600cbc0603 (.node 0x1e981da1c3060060304a8 .nil .nil) (.node 0x1e981da1c30602f0304a8 .nil .nil)) (.node 0x1e981da1c5ebc30600603 (.node 0x1e981da1c56ac30600603 .nil .nil) .nil))) (.node 0x1e981da565eac30600603 (.node 0x1e981da1cc5a830600603 (.node 0x1e981da1c8cbc30600603 (.node 0x1e981da1c8603306004a8 .nil .nil) (.node 0x1e981da1cb060060304a8 .nil .nil)) (.node 0x1e981da5656ac30600603 (.node 0x1e981da1cd6ac30600603 .nil .nil) .nil)) (.node 0x1e981da5e560430600603 (.node 0x1e981da5e520434600603 (.node 0x1e981da5e520430600600 .nil .nil) (.node 0x1e981da5e520434e82f03 .nil .nil)) (.node 0x1e981da5e56ac30600603 (.node 0x1e981da5e56ac30600600 .nil .nil) .nil)))

def q4_27 : BinaryTree ℕ :=
  .node 0x1e981debcda1c30600603 (.node 0x1e981da5e7b0534e80603 (.node 0x1e981da5e5ebc30600600 (.node 0x1e981da5e5a1c34600603 (.node 0x1e981da5e5a1c30600600 .nil .nil) (.node 0x1e981da5e5e1c30600603 .nil .nil)) (.node 0x1e981da5e5ebc30602f03 (.node 0x1e981da5e5ebc30600603 .nil .nil) .nil)) (.node 0x1e981de5e560430600603 (.node 0x1e981da5eb07256ac0603 (.node 0x1e981da5e865356ac3060 .nil .nil) (.node 0x1e981da5ed7ac30600603 .nil .nil)) (.node 0x1e981deacda0430600603 (.node 0x1e981de5e5e1c30600603 .nil .nil) .nil))) (.node 0x1ed8184525a1c30600603 (.node 0x1eb81b0725204081c0400 (.node 0x1eb8180525a1c30600400 (.node 0x1e981dfbcda5e30600603 .nil .nil) (.node 0x1eb81885e520430600400 .nil .nil)) (.node 0x1ed8180525e1c30600603 (.node 0x1ed8180525a1c34600603 .nil .nil) .nil)) (.node 0x1ed81b07252040c1c0603 (.node 0x1ed81885e560430600603 (.node 0x1ed81885e520434600603 .nil .nil) (.node 0x1ed818c5e520430600603 .nil .nil)) (.node 0x1ed81b4725204081c0603 (.node 0x1ed81b0725604081c0603 .nil .nil) .nil)))

def q4_28 : BinaryTree ℕ :=
  .node 0x1ef81885e520430600600 (.node 0x1ef03c81c5204306004a8 (.node 0x1ef03c000520430600cbc (.node 0x1eda88653520430602800 (.node 0x1eda880527a0430600603 .nil .nil) (.node 0x1eda8a852520430600603 .nil .nil)) (.node 0x1ef03c0005a1c306004a8 (.node 0x1ef03c000520434e8081c .nil .nil) (.node 0x1ef03c4a852043060081c .nil .nil))) (.node 0x1ef81805256043060081c (.node 0x1ef818052520430600e1c (.node 0x1ef03d2043060081c04a8 .nil .nil) (.node 0x1ef81805252043660081c .nil .nil)) (.node 0x1ef81865252043060081c (.node 0x1ef8180525a1c30600600 .nil .nil) .nil))) (.node 0x1ef83840052043060081c (.node 0x1ef83800052043460081c (.node 0x1ef838000520430600c00 (.node 0x1ef81b0725204081c0600 .nil .nil) (.node 0x1ef838000520430600c1c .nil .nil)) (.node 0x1ef8380005a1c30600400 (.node 0x1ef83800056043060081c .nil .nil) .nil)) (.node 0x1ef83b0605204081c0400 (.node 0x1ef83881c520430600400 (.node 0x1ef838800520430600400 .nil .nil) (.node 0x1ef83881c520434e82f03 .nil .nil)) (.node 0x1ef83b0605a1c060304a8 (.node 0x1ef83b06052042f030cbc .nil .nil) .nil)))

def q4_29 : BinaryTree ℕ :=
  .node 0x1ef83e98180525e1c3060 (.node 0x1ef83d2043060081c0400 (.node 0x1ef83c18080525e043060 (.node 0x1ef83c180805252043c60 (.node 0x1ef83b8605204060304a8 .nil .nil) (.node 0x1ef83c18080525a1c3460 .nil .nil)) (.node 0x1ef83c5a886535a1c3060 (.node 0x1ef83c18080525e1c3060 .nil .nil) .nil)) (.node 0x1ef83da1c3060060304a8 (.node 0x1ef83d20434e82f03081c (.node 0x1ef83d20430602f030cbc .nil .nil) (.node 0x1ef83da043060060304a8 .nil .nil)) (.node 0x1ef83e98180525a1c3460 (.node 0x1ef83da1c30602f0304a8 .nil .nil) .nil))) (.node 0x1f060c18052042f030cbc (.node 0x1ef83e981b0725604081c (.node 0x1ef83e981885e56043060 (.node 0x1ef83e981885e52043460 .nil .nil) (.node 0x1ef83e981b07252040c1c .nil .nil)) (.node 0x1f060c0005a1c2f0304a8 (.node 0x1f060c00052042f030cbc .nil .nil) .nil)) (.node 0x1f060c81c52042f0304a8 (.node 0x1f060c603520429010cbc (.node 0x1f060c1805a1c2f0304a8 .nil .nil) (.node 0x1f060c6035a1c290104a8 .nil .nil)) (.node 0x1f060d2042f03081c04a8 (.node 0x1f060d20429010cbc0603 .nil .nil) .nil)))

def q4_30 : BinaryTree ℕ :=
  .node 0x1f1e0c5a8865352042800 (.node 0x1f1e0800052043cfc2f03 (.node 0x1f060e9815a1c060304a8 (.node 0x1f060e90152040cbc0603 (.node 0x1f060da1c2901060304a8 .nil .nil) (.node 0x1f060e9015a1c060304a8 .nil .nil)) (.node 0x1f072d38429010cbc0603 (.node 0x1f060ef035204081c04a8 .nil .nil) .nil)) (.node 0x1f1e086035a1c34e82901 (.node 0x1f1e086035204280004a8 (.node 0x1f1e080005a1c34e82f03 .nil .nil) (.node 0x1f1e0860352043cfc2901 .nil .nil)) (.node 0x1f1e0a8005204060304a8 (.node 0x1f1e0881c520434e82f03 .nil .nil) .nil))) (.node 0x1f1e0da1c34e829010603 (.node 0x1f1e0d204387c2f0304a8 (.node 0x1f1e0d20430602f030cbc (.node 0x1f1e0d2042800060304a8 .nil .nil) (.node 0x1f1e0d20434e82f03081c .nil .nil)) (.node 0x1f1e0da1c30602f0304a8 (.node 0x1f1e0d2043cfc29010603 .nil .nil) .nil)) (.node 0x1f276e9815a1c34e80603 (.node 0x1f204e98134e8081c0603 (.node 0x1f1f2a8005204060304a8 .nil .nil) (.node 0x1f276c1805a1c34e82f03 .nil .nil)) (.node 0x1f4e8c60352042901081c (.node 0x1f4e8c00052042f03081c .nil .nil) .nil)))

def q4_31 : BinaryTree ℕ :=
  .node 0x1f872e9815204060304a8 (.node 0x1f5e8d20434e82f03081c (.node 0x1f5e886035204387c2901 (.node 0x1f5e88000520428000603 (.node 0x1f4e8e9015204081c0603 .nil .nil) (.node 0x1f5e8800052043cfc2f03 .nil .nil)) (.node 0x1f5e8c5a8865352042800 (.node 0x1f5e8860352043cfc2901 .nil .nil) .nil)) (.node 0x1f5e8e981b87e52040603 (.node 0x1f5e8d2043cfc29010603 (.node 0x1f5e8d204387c29010603 .nil .nil) (.node 0x1f5e8e981b0725a1c0603 .nil .nil)) (.node 0x1f860e9815a1c060304a8 (.node 0x1f860e9815204060304a8 .nil .nil) .nil))) (.node 0x1f9e1a81c5204060304a8 (.node 0x1f981b87e5204060304a8 (.node 0x1f981885e7264060304a8 (.node 0x1f98180527a7c060304a8 .nil .nil) (.node 0x1f981b0725a1c060304a8 .nil .nil)) (.node 0x1f9e1a8005204060304a8 (.node 0x1f9e1a0005a1c060304a8 .nil .nil) .nil)) (.node 0x1fa04e981b072060304a8 (.node 0x1f9f3a8005204060304a8 (.node 0x1f9e1f204081c060304a8 .nil .nil) (.node 0x1fa04e9813060060304a8 .nil .nil)) (.node 0x1fa7ee981520434e80603 (.node 0x1fa1ce9813060060304a8 .nil .nil) .nil)))

def tier4 : BinaryTree ℕ := (.node 0x1da5ec0005ebc30602f03 (.node 0x1c180b8727b0556ac0603 (.node 0x1c18086537a04386004a8 (.node 0x1c1808052560436632800 (.node 0x1c0005a1c34e830602f03 q4_0 q4_1) (.node 0x1c18080527a7c3f0304a8 q4_2 q4_3)) (.node 0x1c180b060af035a1c04a8 (.node 0x1c18090525a1c34e82f03 q4_4 q4_5) (.node 0x1c180b0725e1c36632901 q4_6 q4_7))) (.node 0x1c9808852520434e82f03 (.node 0x1c5a886535a0430602f03 (.node 0x1c5a88052520438000603 q4_8 q4_9) (.node 0x1c780885e520436602901 q4_10 q4_11)) (.node 0x1d256c0005ebc30602f03 (.node 0x1d204c180387c34e82f03 q4_12 q4_13) (.node 0x1d657c1805a1c34e82f03 q4_14 q4_15)))) (.node 0x1e981b8725a04060304a8 (.node 0x1e9818c1c520430600603 (.node 0x1e98180525a1c32600400 (.node 0x1e901da5e5ebc30600603 q4_16 q4_17) (.node 0x1e981881c520434e82f03 q4_18 q4_19)) (.node 0x1e981b0725a0434e80603 (.node 0x1e981b07252040c1c0603 q4_20 q4_21) (.node 0x1e981b47252040c1c0603 q4_22 q4_23))) (.node 0x1eda88052520430602e03 (.node 0x1e981da048653306004a8 (.node 0x1e981c783885e56043060 q4_24 q4_25) (.node 0x1e981da5e56ac30602f03 q4_26 q4_27)) (.node 0x1f060d38429010cbc0603 (.node 0x1ef83b0605a1c2f0304a8 q4_28 q4_29) (.node 0x1f4e8d2042901081c0603 q4_30 q4_31)))))

def q5_0 : BinaryTree ℕ :=
  .node 0x1c180b06052042f030cbc (.node 0x1c18080525a0434e82f03 (.node 0x1c0005a1c30602f0304a8 (.node 0x1c000520434e82f03081c (.node 0x1c000520430602f030cbc .nil .nil) .nil) (.node 0x1c180805252043ce82f03 (.node 0x1c180805252043c602f03 .nil .nil) .nil)) (.node 0x1c18080525e1c30602f03 (.node 0x1c18080525e0430602f03 (.node 0x1c18080525a1c34602f03 .nil .nil) .nil) (.node 0x1c180881c520434e82f03 .nil .nil))) (.node 0x1c5a88653520438602901 (.node 0x1c180b0725a1c34e82f03 (.node 0x1c180b07252043cfc2f03 (.node 0x1c180b0605a1c2f0304a8 .nil .nil) .nil) (.node 0x1c5a88653520430602800 .nil .nil)) (.node 0x1d204c18034e82f03081c (.node 0x1d204c18030602f030cbc (.node 0x1c5a886535a0430602901 .nil .nil) .nil) (.node 0x1d256c1805a1c34e82f03 .nil .nil)))

def q5_1 : BinaryTree ℕ :=
  .node 0x1e981b0725204081c0600 (.node 0x1e981885e520430600600 (.node 0x1e98180525a1c30600600 (.node 0x1da5ec1805ebc30602f03 (.node 0x1da1cc18030602f0304a8 .nil .nil) .nil) (.node 0x1e98180525e1c30600603 (.node 0x1e98180525a1c34600603 .nil .nil) .nil)) (.node 0x1e981885e560430600603 (.node 0x1e981885e520434e82f03 (.node 0x1e981885e520434600603 .nil .nil) .nil) (.node 0x1e981b0605a1c060304a8 .nil .nil))) (.node 0x1e981b0725a1c34e80603 (.node 0x1e981b0725604081c0603 (.node 0x1e981b07252042f030cbc (.node 0x1e981b07252040c1c0603 .nil .nil) .nil) (.node 0x1e981b0725a04060304a8 .nil .nil)) (.node 0x1e981b8725204060304a8 (.node 0x1e981b8605204060304a8 (.node 0x1e981b0725a1c56ac0603 .nil .nil) .nil) (.node 0x1e981b87e520434e80603 .nil .nil)))

def q5_2 : BinaryTree ℕ :=
  .node 0x180006901520430600cbc0603 (.node 0x18000520444a830602f03081c (.node 0x1e981da5e5ebc30600603 (.node 0x1e981da5e56ac30600603 (.node 0x1e981da1c3060060304a8 .nil .nil) .nil) (.node 0x180005204400034e82f03081c (.node 0x180005204400030602f030cbc .nil .nil) .nil)) (.node 0x180005a1c400030602f0304a8 (.node 0x180005204460334e82901081c (.node 0x1800052044603306029010cbc .nil .nil) .nil) (.node 0x180005a1c46033060290104a8 .nil .nil))) (.node 0x18000706052042f03081c04a8 (.node 0x180006f0352043060081c04a8 (.node 0x1800069015a1c3060060304a8 (.node 0x180006901520434e8081c0603 .nil .nil) .nil) (.node 0x180007060520429010cbc0603 .nil .nil)) (.node 0x1c000520430602800060304a8 (.node 0x1800074e852042901081c0603 (.node 0x1800070605a1c2901060304a8 .nil .nil) .nil) (.node 0x1c000520430602901081c0600 .nil .nil)))

def q5_3 : BinaryTree ℕ :=
  .node 0x1c000520434e8290108000603 (.node 0x1c000520430602f030cbc04a8 (.node 0x1c000520430602f03080004a8 (.node 0x1c0005204306029010cbc0603 (.node 0x1c0005204306029010ca80603 .nil .nil) .nil) (.node 0x1c000520430602f03081c04a8 (.node 0x1c000520430602f03081c0400 .nil .nil) .nil)) (.node 0x1c000520430602f0329010cbc (.node 0x1c000520430602f030cbc081c (.node 0x1c000520430602f030cbc0603 .nil .nil) .nil) (.node 0x1c000520434602901081c0603 .nil .nil))) (.node 0x1c000520434e82f032901081c (.node 0x1c000520434e82f03081c04a8 (.node 0x1c000520434e829010cbc0603 (.node 0x1c000520434e82901081c0603 .nil .nil) .nil) (.node 0x1c000520434e82f03081c0603 .nil .nil)) (.node 0x1c0005204387c30602f0304a8 (.node 0x1c000520438602901060304a8 (.node 0x1c000520434e830602f03081c .nil .nil) .nil) (.node 0x1c0005204387c34e829010603 .nil .nil)))

def q5_4 : BinaryTree ℕ :=
  .node 0x1c0005a1c34e8306029010603 (.node 0x1c0005a1c30602901060304a8 (.node 0x1c00056ac520430602f03081c (.node 0x1c000560430602901081c0603 (.node 0x1c00052043cfc34e829010603 .nil .nil) .nil) (.node 0x1c0005a1c3060290106030400 (.node 0x1c0005a0430602901060304a8 .nil .nil) .nil)) (.node 0x1c0005a1c30602f03081c04a8 (.node 0x1c0005a1c30602f03060304a8 (.node 0x1c0005a1c306029010cbc0603 .nil .nil) .nil) (.node 0x1c0005a1c30602f03290104a8 .nil .nil))) (.node 0x1c0005ebc5a1c306029010603 (.node 0x1c0005a1c56ac306029010603 (.node 0x1c0005a1c520434e829010603 (.node 0x1c0005a1c520430602f0304a8 .nil .nil) .nil) (.node 0x1c0005ebc5204306029010603 .nil .nil)) (.node 0x1c00080525a1c30602f0304a8 (.node 0x1c0008052520434e82f03081c (.node 0x1c0008052520430602f030cbc .nil .nil) .nil) (.node 0x1c000885e520434e829010603 .nil .nil)))

def q5_5 : BinaryTree ℕ :=
  .node 0x1c18080005204387c34e82f03 (.node 0x1c1808000520434e828000603 (.node 0x1c1808000520430602f030ca8 (.node 0x1c1808000520430602f030c1c (.node 0x1c1808000520430602f030c00 .nil .nil) .nil) (.node 0x1c1808000520434602f03081c (.node 0x1c1808000520430602f030cbc .nil .nil) .nil)) (.node 0x1c1808000520434e82f030cbc (.node 0x1c1808000520434e82f03081c (.node 0x1c1808000520434e82f030800 .nil .nil) .nil) (.node 0x1c1808000520438602f0304a8 .nil .nil))) (.node 0x1c18080005a0430602f0304a8 (.node 0x1c180800052043cfc34e82f03 (.node 0x1c180800052043cfc30602f03 (.node 0x1c180800052043ce829010603 .nil .nil) .nil) (.node 0x1c1808000560430602f03081c .nil .nil)) (.node 0x1c18080005a1c30602f030400 (.node 0x1c18080005a1c306029010600 (.node 0x1c18080005a0434e829010603 .nil .nil) .nil) (.node 0x1c18080005a1c30602f0304a8 .nil .nil)))

def q5_6 : BinaryTree ℕ :=
  .node 0x1c1808010520430602f030cbc (.node 0x1c18080005ebc520430602f03 (.node 0x1c18080005a1c520434e82f03 (.node 0x1c18080005a1c34e830602f03 (.node 0x1c18080005a1c346029010603 .nil .nil) .nil) (.node 0x1c18080005e1c306029010603 (.node 0x1c18080005a1c56ac30602f03 .nil .nil) .nil)) (.node 0x1c1808002520434e82f03081c (.node 0x1c1808002520430602f030cbc (.node 0x1c18080005ebc5a1c30602f03 .nil .nil) .nil) (.node 0x1c18080025a1c30602f0304a8 .nil .nil))) (.node 0x1c18080405a1c30602f0304a8 (.node 0x1c1808040520430602f030cbc (.node 0x1c18080105a1c30602f0304a8 (.node 0x1c1808010520434e82f03081c .nil .nil) .nil) (.node 0x1c1808040520434e82f03081c .nil .nil)) (.node 0x1c1808052520430002f030cbc (.node 0x1c180805252042800160304a8 (.node 0x1c18080525204280014a80603 .nil .nil) .nil) (.node 0x1c18080525204306028000600 .nil .nil)))

def q5_7 : BinaryTree ℕ :=
  .node 0x1c1808052520430602f030c3c (.node 0x1c1808052520430602f030c00 (.node 0x1c1808052520430602e032ca8 (.node 0x1c1808052520430602e030cbc (.node 0x1c1808052520430602c000603 .nil .nil) .nil) (.node 0x1c1808052520430602f010e1c (.node 0x1c1808052520430602f010cbc .nil .nil) .nil)) (.node 0x1c1808052520430602f030c1c (.node 0x1c1808052520430602f030c10 (.node 0x1c1808052520430602f030c04 .nil .nil) .nil) (.node 0x1c1808052520430602f030c20 .nil .nil))) (.node 0x1c1808052520430602f030cb8 (.node 0x1c1808052520430602f030ca8 (.node 0x1c1808052520430602f030c9c (.node 0x1c1808052520430602f030c80 .nil .nil) .nil) (.node 0x1c1808052520430602f030cac .nil .nil)) (.node 0x1c1808052520430602f030e00 (.node 0x1c1808052520430602f030cfc (.node 0x1c1808052520430602f030cbc .nil .nil) .nil) (.node 0x1c1808052520430602f030e1c .nil .nil)))

def q5_8 : BinaryTree ℕ :=
  .node 0x1c1808052520434002f03081c (.node 0x1c1808052520430602f032cbc (.node 0x1c1808052520430602f032c00 (.node 0x1c1808052520430602f031cbc (.node 0x1c1808052520430602f030ebc .nil .nil) .nil) (.node 0x1c1808052520430602f032ca8 (.node 0x1c1808052520430602f032c1c .nil .nil) .nil)) (.node 0x1c1808052520430e02f030cbc (.node 0x1c1808052520430702f030cbc (.node 0x1c1808052520430682f030cbc .nil .nil) .nil) (.node 0x1c1808052520432602f030cbc .nil .nil))) (.node 0x1c1808052520434602f030cbc (.node 0x1c1808052520434602f03081c (.node 0x1c1808052520434602f030800 (.node 0x1c18080525204346028000603 .nil .nil) .nil) (.node 0x1c1808052520434602f030c1c .nil .nil)) (.node 0x1c1808052520434e02f03081c (.node 0x1c1808052520434a82f03081c (.node 0x1c1808052520434682f03081c .nil .nil) .nil) (.node 0x1c1808052520434e826030800 .nil .nil)))

def q5_9 : BinaryTree ℕ :=
  .node 0x1c1808052520434e82f03085c (.node 0x1c1808052520434e82f030804 (.node 0x1c1808052520434e82e032800 (.node 0x1c1808052520434e82e03081c (.node 0x1c1808052520434e82c000603 .nil .nil) .nil) (.node 0x1c1808052520434e82f030800 (.node 0x1c1808052520434e82f01081c .nil .nil) .nil)) (.node 0x1c1808052520434e82f03081c (.node 0x1c1808052520434e82f030810 (.node 0x1c1808052520434e82f030808 .nil .nil) .nil) (.node 0x1c1808052520434e82f03083c .nil .nil))) (.node 0x1c1808052520434e82f030c1c (.node 0x1c1808052520434e82f030a1c (.node 0x1c1808052520434e82f030a00 (.node 0x1c1808052520434e82f03089c .nil .nil) .nil) (.node 0x1c1808052520434e82f030c00 .nil .nil)) (.node 0x1c1808052520434e82f032800 (.node 0x1c1808052520434e82f03181c (.node 0x1c1808052520434e82f030ca8 .nil .nil) .nil) (.node 0x1c1808052520434e82f03281c .nil .nil)))

def q5_10 : BinaryTree ℕ :=
  .node 0x1c1808052520438602f030400 (.node 0x1c18080525204366328000400 (.node 0x1c18080525204366029010e1c (.node 0x1c1808052520434f82f03081c (.node 0x1c1808052520434e82f032c1c .nil .nil) .nil) (.node 0x1c1808052520436602f03081c (.node 0x1c1808052520436602f01081c .nil .nil) .nil)) (.node 0x1c18080525204386029010600 (.node 0x1c180805252043800060304a8 (.node 0x1c1808052520436e82f03081c .nil .nil) .nil) (.node 0x1c1808052520438602e0304a8 .nil .nil))) (.node 0x1c1808052520438682f0304a8 (.node 0x1c1808052520438602f030cbc (.node 0x1c1808052520438602f030ca8 (.node 0x1c1808052520438602f0304a8 .nil .nil) .nil) (.node 0x1c18080525204386034e82f03 .nil .nil)) (.node 0x1c18080525204387c34602f03 (.node 0x1c18080525204387c2f0314a8 (.node 0x1c1808052520438702f0304a8 .nil .nil) .nil) (.node 0x1c18080525204387c34e82e03 .nil .nil)))

def q5_11 : BinaryTree ℕ :=
  .node 0x1c180805252043ce828000603 (.node 0x1c180805252043c602f030cbc (.node 0x1c180805252043c602f030603 (.node 0x1c180805252043c602f0304a8 (.node 0x1c180805252043c6029010603 .nil .nil) .nil) (.node 0x1c180805252043c602f030c00 (.node 0x1c180805252043c602f03081c .nil .nil) .nil)) (.node 0x1c180805252043c7c30602f03 (.node 0x1c180805252043c6030602f03 (.node 0x1c180805252043c602f032901 .nil .nil) .nil) (.node 0x1c180805252043c7c34602f03 .nil .nil))) (.node 0x1c180805252043ce82f030800 (.node 0x1c180805252043ce82f0304a8 (.node 0x1c180805252043ce829010e03 (.node 0x1c180805252043ce829010603 .nil .nil) .nil) (.node 0x1c180805252043ce82f030603 .nil .nil)) (.node 0x1c180805252043ce82f032901 (.node 0x1c180805252043ce82f030ca8 (.node 0x1c180805252043ce82f03081c .nil .nil) .nil) (.node 0x1c180805252043ce830602f03 .nil .nil)))

def q5_12 : BinaryTree ℕ :=
  .node 0x1c180805252043cfc39010603 (.node 0x1c180805252043cfc30602f03 (.node 0x1c180805252043cfc29011603 (.node 0x1c180805252043cf829010603 (.node 0x1c180805252043ce838602f03 .nil .nil) .nil) (.node 0x1c180805252043cfc30602e03 (.node 0x1c180805252043cfc2f031000 .nil .nil) .nil)) (.node 0x1c180805252043cfc36632f03 (.node 0x1c180805252043cfc34e82f03 (.node 0x1c180805252043cfc34e82e03 .nil .nil) .nil) (.node 0x1c180805252043cfc36eb2f03 .nil .nil))) (.node 0x1c180805252043f03387c04a8 (.node 0x1c180805252043f0330600cbc (.node 0x1c180805252043de93cfc2f03 (.node 0x1c180805252043cfc39612f03 .nil .nil) .nil) (.node 0x1c180805252043f0334e8081c .nil .nil)) (.node 0x1c180805252043feb3cfc2f03 (.node 0x1c180805252043f633cfc2f03 (.node 0x1c180805252043f632400081c .nil .nil) .nil) (.node 0x1c18080525204481c34e82f03 .nil .nil)))

def q5_13 : BinaryTree ℕ :=
  .node 0x1c1808052560434e82f03081c (.node 0x1c1808052560430602f030800 (.node 0x1c1808052521434e82f03081c (.node 0x1c1808052521430602f030cbc (.node 0x1c1808052520c30602f030cbc .nil .nil) .nil) (.node 0x1c1808052560430602f01081c (.node 0x1c18080525604306028000603 .nil .nil) .nil)) (.node 0x1c1808052560430602f030cbc (.node 0x1c1808052560430602f030c1c (.node 0x1c1808052560430602f03081c .nil .nil) .nil) (.node 0x1c1808052560434602f03081c .nil .nil))) (.node 0x1c1808052560736602901081c (.node 0x1c18080525604387c30602f03 (.node 0x1c18080525604386029010603 (.node 0x1c1808052560436602901081c .nil .nil) .nil) (.node 0x1c18080525604387c36632901 .nil .nil)) (.node 0x1c180805256ac520438602f03 (.node 0x1c1808052560c30602f03081c (.node 0x1c1808052560736e82901081c .nil .nil) .nil) (.node 0x1c18080525a04306029010600 .nil .nil)))

def q5_14 : BinaryTree ℕ :=
  .node 0x1c18080525a0434e82f032901 (.node 0x1c18080525a0434e829010e03 (.node 0x1c18080525a0430602f030cbc (.node 0x1c18080525a0430602f030ca8 (.node 0x1c18080525a0430602f0304a8 .nil .nil) .nil) (.node 0x1c18080525a0434e829010603 (.node 0x1c18080525a04346029010603 .nil .nil) .nil)) (.node 0x1c18080525a0434e82f030800 (.node 0x1c18080525a0434e82f030603 (.node 0x1c18080525a0434e82f0304a8 .nil .nil) .nil) (.node 0x1c18080525a0434e82f03081c .nil .nil))) (.node 0x1c18080525a0456ac30602f03 (.node 0x1c18080525a043ce829010603 (.node 0x1c18080525a0438602f0304a8 (.node 0x1c18080525a0434e830602f03 .nil .nil) .nil) (.node 0x1c18080525a04520434e82f03 .nil .nil)) (.node 0x1c18080525a1434e829010603 (.node 0x1c18080525a1430602f0304a8 (.node 0x1c18080525a0c30602f0304a8 .nil .nil) .nil) (.node 0x1c18080525a1c30002f0304a8 .nil .nil)))

def q5_15 : BinaryTree ℕ :=
  .node 0x1c18080525a1c30602f0304ac (.node 0x1c18080525a1c30602f030400 (.node 0x1c18080525a1c30602e0304a8 (.node 0x1c18080525a1c30602b010400 (.node 0x1c18080525a1c306029010e00 .nil .nil) .nil) (.node 0x1c18080525a1c30602f010600 (.node 0x1c18080525a1c30602f0104a8 .nil .nil) .nil)) (.node 0x1c18080525a1c30602f030480 (.node 0x1c18080525a1c30602f030420 (.node 0x1c18080525a1c30602f030408 .nil .nil) .nil) (.node 0x1c18080525a1c30602f0304a8 .nil .nil))) (.node 0x1c18080525a1c30602f030c00 (.node 0x1c18080525a1c30602f030600 (.node 0x1c18080525a1c30602f0304e8 (.node 0x1c18080525a1c30602f0304b8 .nil .nil) .nil) (.node 0x1c18080525a1c30602f0306a8 .nil .nil)) (.node 0x1c18080525a1c30602f030e00 (.node 0x1c18080525a1c30602f030ca8 (.node 0x1c18080525a1c30602f030c1c .nil .nil) .nil) (.node 0x1c18080525a1c30602f030ea8 .nil .nil)))

def q5_16 : BinaryTree ℕ :=
  .node 0x1c18080525a1c34602f03081c (.node 0x1c18080525a1c346029010603 (.node 0x1c18080525a1c30e02f0304a8 (.node 0x1c18080525a1c30602f0324a8 (.node 0x1c18080525a1c30602f032400 .nil .nil) .nil) (.node 0x1c18080525a1c32602f0304a8 (.node 0x1c18080525a1c326029010400 .nil .nil) .nil)) (.node 0x1c18080525a1c34602f0304a8 (.node 0x1c18080525a1c34602f030400 (.node 0x1c18080525a1c34602d010603 .nil .nil) .nil) (.node 0x1c18080525a1c34602f030603 .nil .nil))) (.node 0x1c18080525a1c34e82f031000 (.node 0x1c18080525a1c34e029010603 (.node 0x1c18080525a1c346030602f03 (.node 0x1c18080525a1c34602f032901 .nil .nil) .nil) (.node 0x1c18080525a1c34e829011603 .nil .nil)) (.node 0x1c18080525a1c366334e82f03 (.node 0x1c18080525a1c366029010603 (.node 0x1c18080525a1c366029010600 .nil .nil) .nil) (.node 0x1c18080525a1c38602f0304a8 .nil .nil)))

def q5_17 : BinaryTree ℕ :=
  .node 0x1c18080525e04306029010603 (.node 0x1c18080525a1c44a830602f03 (.node 0x1c18080525a1c3cfc30602f03 (.node 0x1c18080525a1c3a602f0304a8 (.node 0x1c18080525a1c396134e82f03 .nil .nil) .nil) (.node 0x1c18080525a1c3f6334e82f03 (.node 0x1c18080525a1c3f03306004a8 .nil .nil) .nil)) (.node 0x1c18080525a1c560734e82f03 (.node 0x1c18080525a1c560430602f03 (.node 0x1c18080525a1c520434602f03 .nil .nil) .nil) (.node 0x1c18080525a1c56ac30602f01 .nil .nil))) (.node 0x1c18080525e0430602f030cbc (.node 0x1c18080525e0430602f03081c (.node 0x1c18080525e0430602f030603 (.node 0x1c18080525e0430602f0304a8 .nil .nil) .nil) (.node 0x1c18080525e0430602f030c00 .nil .nil)) (.node 0x1c18080525e1c306029010600 (.node 0x1c18080525e04520430602f03 (.node 0x1c18080525e0430602f032901 .nil .nil) .nil) (.node 0x1c18080525e1c306029010603 .nil .nil)))

def q5_18 : BinaryTree ℕ :=
  .node 0x1c18080525e1c5a1c30602f03 (.node 0x1c18080525e1c30602f032901 (.node 0x1c18080525e1c30602f030603 (.node 0x1c18080525e1c30602f0304a8 (.node 0x1c18080525e1c30602f030400 .nil .nil) .nil) (.node 0x1c18080525e1c30602f030c1c (.node 0x1c18080525e1c30602f03081c .nil .nil) .nil)) (.node 0x1c18080525e1c520430602f03 (.node 0x1c18080525e1c366330602901 (.node 0x1c18080525e1c346029010603 .nil .nil) .nil) (.node 0x1c18080525e1c560430602f03 .nil .nil))) (.node 0x1c18080525ebc520434e82f03 (.node 0x1c18080525ebc520430602f01 (.node 0x1c18080525eac5a0430602f03 (.node 0x1c18080525eac520430602f03 .nil .nil) .nil) (.node 0x1c18080525ebc520430602f03 .nil .nil)) (.node 0x1c18080525ebc5a1c30602f03 (.node 0x1c18080525ebc5a1c30602f01 (.node 0x1c18080525ebc560730602f03 .nil .nil) .nil) (.node 0x1c18080525ebc5e1f30602f03 .nil .nil)))

def q5_19 : BinaryTree ℕ :=
  .node 0x1c180805272643f03081c04a8 (.node 0x1c1808052720434e808000603 (.node 0x1c1808052706052042f030cbc (.node 0x1c18080526f035a1c306004a8 (.node 0x1c18080526f03520434e8081c .nil .nil) .nil) (.node 0x1c1808052720430602f030cbc (.node 0x1c180805270605a1c2f0304a8 .nil .nil) .nil)) (.node 0x1c180805272642f0310000cbc (.node 0x1c18080527264290116030cbc (.node 0x1c1808052720434e82f03081c .nil .nil) .nil) (.node 0x1c1808052726439010cbc0603 .nil .nil))) (.node 0x1c180805276ec5a1c30602f03 (.node 0x1c1808052760430602f03081c (.node 0x1c180805274e852042f03081c (.node 0x1c180805272645a1c34e82f03 .nil .nil) .nil) (.node 0x1c1808052760434e82f03081c .nil .nil)) (.node 0x1c18080527a0430602f0304a8 (.node 0x1c18080527a0430602e0304a8 (.node 0x1c18080527a0430602ca80603 .nil .nil) .nil) (.node 0x1c18080527a0434e828000603 .nil .nil)))

def q5_20 : BinaryTree ℕ :=
  .node 0x1c18080527b055a1c34e82f03 (.node 0x1c18080527a7c2f03100004a8 (.node 0x1c18080527a1c30602f0304a8 (.node 0x1c18080527a043961060304a8 (.node 0x1c18080527a043860060304a8 .nil .nil) .nil) (.node 0x1c18080527a7c2901160304a8 (.node 0x1c18080527a1c3961060304a8 .nil .nil) .nil)) (.node 0x1c18080527b0552043ce80603 (.node 0x1c18080527a7c520434e82f03 (.node 0x1c18080527a7c3901060304a8 .nil .nil) .nil) (.node 0x1c18080527b0556ac38600603 .nil .nil))) (.node 0x1c18080527efc5a1c30602f03 (.node 0x1c18080527efc520430602f03 (.node 0x1c18080527b1d5ebc30602f03 (.node 0x1c18080527b055ebc30602f03 .nil .nil) .nil) (.node 0x1c18080527efc520434e82f03 .nil .nil)) (.node 0x1c18080527f1f5ebc30602f03 (.node 0x1c18080527f075ebc30602f03 (.node 0x1c18080527f075a1c34e82f03 .nil .nil) .nil) (.node 0x1c1808053520430602f030cbc .nil .nil)))

def q5_21 : BinaryTree ℕ :=
  .node 0x1c1808252520430602f030cbc (.node 0x1c180805a520434e82f03081c (.node 0x1c1808056520434e82f03081c (.node 0x1c1808056520430602f030cbc (.node 0x1c18080535a1c30602f0304a8 .nil .nil) .nil) (.node 0x1c180805a520430602f030cbc (.node 0x1c18080565a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1c1808072520434e82f03081c (.node 0x1c1808072520430602f030cbc (.node 0x1c180805a5a1c30602f0304a8 .nil .nil) .nil) (.node 0x1c18080725a1c30602f0304a8 .nil .nil))) (.node 0x1c1808452520430602f030c1c (.node 0x1c1808400520430602f03081c (.node 0x1c18082525a1c30602f0304a8 (.node 0x1c1808252520434e82f03081c .nil .nil) .nil) (.node 0x1c18084005a1c306029010603 .nil .nil)) (.node 0x1c1808452520434e82f03081c (.node 0x1c1808452520434602f03081c (.node 0x1c1808452520430602f030cbc .nil .nil) .nil) (.node 0x1c1808452560430602f03081c .nil .nil)))

def q5_22 : BinaryTree ℕ :=
  .node 0x1c18086035204306029010cbc (.node 0x1c18084a880525a1c30602f03 (.node 0x1c18084525a1c346029010603 (.node 0x1c18084525a1c30602f0304a8 (.node 0x1c18084525a1c30602f030400 .nil .nil) .nil) (.node 0x1c18084a880005a1c30602f03 (.node 0x1c18084525e1c306029010603 .nil .nil) .nil)) (.node 0x1c18086035204306029010c1c (.node 0x1c180860352043060280004a8 (.node 0x1c1808600520430602901081c .nil .nil) .nil) (.node 0x1c18086035204306029010ca8 .nil .nil))) (.node 0x1c1808603520434e829010cbc (.node 0x1c1808603520434e829010800 (.node 0x1c1808603520434602901081c (.node 0x1c1808603520430602f030cbc .nil .nil) .nil) (.node 0x1c1808603520434e82901081c .nil .nil)) (.node 0x1c18086035204387c34e82901 (.node 0x1c180860352043860290104a8 (.node 0x1c1808603520434e82f03081c .nil .nil) .nil) (.node 0x1c180860352043cfc30602901 .nil .nil)))

def q5_23 : BinaryTree ℕ :=
  .node 0x1c18086035ebc5a1c30602901 (.node 0x1c18086035a1c30602f0304a8 (.node 0x1c18086035a1c306029010400 (.node 0x1c18086035a043060290104a8 (.node 0x1c1808603560430602901081c .nil .nil) .nil) (.node 0x1c18086035a1c306029010cbc (.node 0x1c18086035a1c3060290104a8 .nil .nil) .nil)) (.node 0x1c18086035a1c56ac30602901 (.node 0x1c18086035a1c520434e82901 (.node 0x1c18086035a1c34e830602901 .nil .nil) .nil) (.node 0x1c18086035ebc520430602901 .nil .nil))) (.node 0x1c1808652520430602f01081c (.node 0x1c18086435204306029010cbc (.node 0x1c1808613520434e82901081c (.node 0x1c180860384a85a1c30602901 .nil .nil) .nil) (.node 0x1c18086435a1c3060290104a8 .nil .nil)) (.node 0x1c18086525a1c56ac30602901 (.node 0x1c18086525a1c306029010600 (.node 0x1c1808652560430602901081c .nil .nil) .nil) (.node 0x1c180865352042800100004a8 .nil .nil)))

def q5_24 : BinaryTree ℕ :=
  .node 0x1c1808653520430602f030c1c (.node 0x1c1808653520430602ca82800 (.node 0x1c18086535204306029010c00 (.node 0x1c180865352043060280004a8 (.node 0x1c18086535204306028000400 .nil .nil) .nil) (.node 0x1c18086535204306029010cac (.node 0x1c18086535204306029010ca8 .nil .nil) .nil)) (.node 0x1c1808653520430602d010cbc (.node 0x1c1808653520430602d010c1c (.node 0x1c1808653520430602ca82901 .nil .nil) .nil) (.node 0x1c1808653520430602f030c00 .nil .nil))) (.node 0x1c1808653520434602f03081c (.node 0x1c18086535204346029010cbc (.node 0x1c18086535204346029010c1c (.node 0x1c1808653520430602f030ca8 .nil .nil) .nil) (.node 0x1c1808653520434602d01081c .nil .nil)) (.node 0x1c1808653520434e828000603 (.node 0x1c1808653520434e8280004a8 (.node 0x1c1808653520434a82901081c .nil .nil) .nil) (.node 0x1c1808653520434e829010c1c .nil .nil)))

def q5_25 : BinaryTree ℕ :=
  .node 0x1c180865352043868290104a8 (.node 0x1c18086535204386029010400 (.node 0x1c1808653520434e82f030cbc (.node 0x1c1808653520434e82f030800 (.node 0x1c1808653520434e82d01081c .nil .nil) .nil) (.node 0x1c180865352043860280004a8 (.node 0x1c180865352043663280004a8 .nil .nil) .nil)) (.node 0x1c180865352043860291d04a8 (.node 0x1c18086535204386029010ca8 (.node 0x1c180865352043860290104a8 .nil .nil) .nil) (.node 0x1c1808653520438602f0304a8 .nil .nil))) (.node 0x1c180865352043961280004a8 (.node 0x1c18086535204387c34e82f03 (.node 0x1c18086535204387c290114a8 (.node 0x1c180865352043870290104a8 .nil .nil) .nil) (.node 0x1c180865352043901387c04a8 .nil .nil)) (.node 0x1c180865352043ce829010603 (.node 0x1c180865352043ce8290104a8 (.node 0x1c180865352043961281c04a8 .nil .nil) .nil) (.node 0x1c180865352043ce829010ca8 .nil .nil)))

def q5_26 : BinaryTree ℕ :=
  .node 0x1c1808653560c30602901081c (.node 0x1c1808653560430602d01081c (.node 0x1c1808653560430602901081c (.node 0x1c18086535604306029010800 (.node 0x1c180865352043cfc34e82f03 .nil .nil) .nil) (.node 0x1c18086535604306029010cbc (.node 0x1c18086535604306029010c1c .nil .nil) .nil)) (.node 0x1c1808653560434e82901081c (.node 0x1c1808653560434602901081c (.node 0x1c1808653560430602f03081c .nil .nil) .nil) (.node 0x1c18086535604387c30602901 .nil .nil))) (.node 0x1c18086535a04306029010ca8 (.node 0x1c18086535a04306029010400 (.node 0x1c180865356ac520438602901 (.node 0x1c180865356ac520430602800 .nil .nil) .nil) (.node 0x1c18086535a043060290104a8 .nil .nil)) (.node 0x1c18086535a0434e829010603 (.node 0x1c18086535a0434e8290104a8 (.node 0x1c18086535a0430602f0304a8 .nil .nil) .nil) (.node 0x1c18086535a043860290104a8 .nil .nil)))

def q5_27 : BinaryTree ℕ :=
  .node 0x1c18086535a1c560430602901 (.node 0x1c18086535a1c30602f030cbc (.node 0x1c18086535a1c3060290106a8 (.node 0x1c18086535a1c306029010600 (.node 0x1c18086535a0c3060290104a8 .nil .nil) .nil) (.node 0x1c18086535a1c30602f030400 (.node 0x1c18086535a1c30602b0104a8 .nil .nil) .nil)) (.node 0x1c18086535a1c34e830602f03 (.node 0x1c18086535a1c346029010603 (.node 0x1c18086535a1c3260290104a8 .nil .nil) .nil) (.node 0x1c18086535a1c520434e82f03 .nil .nil))) (.node 0x1c18086535eac520430602901 (.node 0x1c18086535e1c306029010603 (.node 0x1c18086535a1c56ac30602f03 (.node 0x1c18086535a1c560734e82901 .nil .nil) .nil) (.node 0x1c18086535e1c560430602901 .nil .nil)) (.node 0x1c18086535ebc520434e82901 (.node 0x1c18086535ebc520430602f03 (.node 0x1c18086535eac5a0430602901 .nil .nil) .nil) (.node 0x1c18086535ebc560730602901 .nil .nil)))

def q5_28 : BinaryTree ℕ :=
  .node 0x1c180881c520430602f030400 (.node 0x1c18086537b055204386004a8 (.node 0x1c18086537a043060280004a8 (.node 0x1c180865372043961081c04a8 (.node 0x1c180865372043060080004a8 .nil .nil) .nil) (.node 0x1c18086537b05520430600ca8 (.node 0x1c18086537a043060290104a8 .nil .nil) .nil)) (.node 0x1c1808800520434e829010603 (.node 0x1c1808800520430602f0304a8 (.node 0x1c18086537b0556ac30600800 .nil .nil) .nil) (.node 0x1c180881c5204306029010600 .nil .nil))) (.node 0x1c180881c520434e82f0304a8 (.node 0x1c180881c5204346029010603 (.node 0x1c180881c520430602f030cbc (.node 0x1c180881c520430602f0304a8 .nil .nil) .nil) (.node 0x1c180881c520434e829010603 .nil .nil)) (.node 0x1c180881c520434e82f032901 (.node 0x1c180881c520434e82f03081c (.node 0x1c180881c520434e82f030603 .nil .nil) .nil) (.node 0x1c180881c520434e830602f03 .nil .nil)))

def q5_29 : BinaryTree ℕ :=
  .node 0x1c18088525204346029010603 (.node 0x1c180881c8603520434e82901 (.node 0x1c180881c8000520434e82f03 (.node 0x1c180881c5a1c30602f0304a8 (.node 0x1c180881c56ac520430602f03 .nil .nil) .nil) (.node 0x1c180881c84a8520430602f03 (.node 0x1c180881c8052520434e82f03 .nil .nil) .nil)) (.node 0x1c1808852520430602f030ca8 (.node 0x1c18088525204306029010600 (.node 0x1c180881e520434e829010603 .nil .nil) .nil) (.node 0x1c1808852520430602f030cbc .nil .nil))) (.node 0x1c1808852520434e82f032901 (.node 0x1c1808852520434e82f030800 (.node 0x1c1808852520434e829010e03 (.node 0x1c1808852520434e829010603 .nil .nil) .nil) (.node 0x1c1808852520434e82f03081c .nil .nil)) (.node 0x1c18088525604306029010603 (.node 0x1c180885252043ce829010603 (.node 0x1c1808852520438602f0304a8 .nil .nil) .nil) (.node 0x1c18088525a0430602f0304a8 .nil .nil)))

def q5_30 : BinaryTree ℕ :=
  .node 0x1c180885e520430602f010600 (.node 0x1c180885c520430602f0304a8 (.node 0x1c18088527b0556ac30600603 (.node 0x1c18088527b05520434e80603 (.node 0x1c18088525a1c30602f0304a8 .nil .nil) .nil) (.node 0x1c180885a520434e829010603 (.node 0x1c1808856520434e829010603 .nil .nil) .nil)) (.node 0x1c180885e520430602b010400 (.node 0x1c180885e5204306029010600 (.node 0x1c180885c520434e829010603 .nil .nil) .nil) (.node 0x1c180885e520430602f0104a8 .nil .nil))) (.node 0x1c180885e5204346029010603 (.node 0x1c180885e520430602f030ca8 (.node 0x1c180885e520430602f030c1c (.node 0x1c180885e520430602f030c00 .nil .nil) .nil) (.node 0x1c180885e5204326029010400 .nil .nil)) (.node 0x1c180885e520434602f032901 (.node 0x1c180885e520434602f03081c (.node 0x1c180885e520434602d010603 .nil .nil) .nil) (.node 0x1c180885e5204346829010603 .nil .nil)))

def q5_31 : BinaryTree ℕ :=
  .node 0x1c180885e520434e82d010603 (.node 0x1c180885e520434e829010703 (.node 0x1c180885e520434e829010600 (.node 0x1c180885e520434e828000603 (.node 0x1c180885e520434e029010603 .nil .nil) .nil) (.node 0x1c180885e520434e829010613 (.node 0x1c180885e520434e829010603 .nil .nil) .nil)) (.node 0x1c180885e520434e829012603 (.node 0x1c180885e520434e829011603 (.node 0x1c180885e520434e829010e03 .nil .nil) .nil) (.node 0x1c180885e520434e82b010603 .nil .nil))) (.node 0x1c180885e520434f829010603 (.node 0x1c180885e520434e82f03291d (.node 0x1c180885e520434e82f030cbc (.node 0x1c180885e520434e82f030800 .nil .nil) .nil) (.node 0x1c180885e520434e82f032da9 .nil .nil)) (.node 0x1c180885e520436e829010603 (.node 0x1c180885e5204366029010603 (.node 0x1c180885e5204366029010600 .nil .nil) .nil) (.node 0x1c180885e520438602f0304a8 .nil .nil)))

def q5_32 : BinaryTree ℕ :=
  .node 0x1c180885e56043060290106ab (.node 0x1c180885e52043de934e82f03 (.node 0x1c180885e52043ce829010603 (.node 0x1c180885e5204396134e82f03 (.node 0x1c180885e5204390134e80603 .nil .nil) .nil) (.node 0x1c180885e52043cfc34e82f03 (.node 0x1c180885e52043cfc30602f03 .nil .nil) .nil)) (.node 0x1c180885e5604306029010600 (.node 0x1c180885e521434e829010603 (.node 0x1c180885e5204460334e82901 .nil .nil) .nil) (.node 0x1c180885e5604306029010603 .nil .nil))) (.node 0x1c180885e560434e829010603 (.node 0x1c180885e560430602f032901 (.node 0x1c180885e560430602f03081c (.node 0x1c180885e560430602d010603 .nil .nil) .nil) (.node 0x1c180885e5604346029010603 .nil .nil)) (.node 0x1c180885e56073060290106a8 (.node 0x1c180885e5607306029010600 (.node 0x1c180885e5604366330602901 .nil .nil) .nil) (.node 0x1c180885e56073260290104a8 .nil .nil)))

def q5_33 : BinaryTree ℕ :=
  .node 0x1c180885e5a1c56ac30602f03 (.node 0x1c180885e5a1c30602f030400 (.node 0x1c180885e5a0430602f0304a8 (.node 0x1c180885e56ac520430602f01 (.node 0x1c180885e560c306029010603 .nil .nil) .nil) (.node 0x1c180885e5a1c306029010600 (.node 0x1c180885e5a0434e829010603 .nil .nil) .nil)) (.node 0x1c180885e5a1c34e830602f03 (.node 0x1c180885e5a1c346029010603 (.node 0x1c180885e5a1c30602f030cbc .nil .nil) .nil) (.node 0x1c180885e5a1c520434e82f03 .nil .nil))) (.node 0x1c180885e720434e829010603 (.node 0x1c180885e5ebc5a1c30602f03 (.node 0x1c180885e5ebc520430602f03 (.node 0x1c180885e5e1c306029010603 .nil .nil) .nil) (.node 0x1c180885e6901520434e80603 .nil .nil)) (.node 0x1c180885e74e8520429010603 (.node 0x1c180885e72643901060304a8 (.node 0x1c180885e72642901160304a8 .nil .nil) .nil) (.node 0x1c180885e7b05520434e82f03 .nil .nil)))

def q5_34 : BinaryTree ℕ :=
  .node 0x1c1808c5e5204346029010603 (.node 0x1c1808c1c5204306029010603 (.node 0x1c180887e520434e829010603 (.node 0x1c180885e8653560430602901 (.node 0x1c180885e8603520434e82901 .nil .nil) .nil) (.node 0x1c1808a5e520434e829010603 (.node 0x1c1808a525a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1c1808c5e520430602d010603 (.node 0x1c1808c52520430602f030cbc (.node 0x1c1808c52520430602f030c00 .nil .nil) .nil) (.node 0x1c1808c5e520430602f030c1c .nil .nil))) (.node 0x1c1808cbc8052520430602f03 (.node 0x1c1808c5e5e1c306029010603 (.node 0x1c1808c5e5604306029010603 (.node 0x1c1808c5e520434e829010603 .nil .nil) .nil) (.node 0x1c1808cbc8000520430602f03 .nil .nil)) (.node 0x1c1808e535204306029010ca8 (.node 0x1c1808cbc881c520430602f03 (.node 0x1c1808cbc8603520430602901 .nil .nil) .nil) (.node 0x1c1808e5352043860290104a8 .nil .nil)))

def q5_35 : BinaryTree ℕ :=
  .node 0x1c18090525a1c34e829010603 (.node 0x1c1809052520430602f030cbc (.node 0x1c1808e5f520434e82f03081c (.node 0x1c1808e5f520430602f030cbc (.node 0x1c1808e5e5204306029010600 .nil .nil) .nil) (.node 0x1c180905252042800060304a8 (.node 0x1c1808e5f5a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1c180905252043cfc29010603 (.node 0x1c18090525204387c2f0304a8 (.node 0x1c1809052520434e82f03081c .nil .nil) .nil) (.node 0x1c18090525a1c30602f0304a8 .nil .nil))) (.node 0x1c180a0525a1c30602f0304a8 (.node 0x1c180a052520430602f030cbc (.node 0x1c180985e520434e829010603 (.node 0x1c18096535204387c290104a8 .nil .nil) .nil) (.node 0x1c180a052520434e82f03081c .nil .nil)) (.node 0x1c180a852520430602ca80603 (.node 0x1c180a80052043060060304a8 (.node 0x1c180a452520434e82f03081c .nil .nil) .nil) (.node 0x1c180a852520434e828000603 .nil .nil)))

def q5_36 : BinaryTree ℕ :=
  .node 0x1c180af038000520430600cbc (.node 0x1c180a90186035a1c306004a8 (.node 0x1c180a90184a85a1c30600603 (.node 0x1c180a85e520434e829010603 (.node 0x1c180a8527a043060060304a8 .nil .nil) .nil) (.node 0x1c180a9018603520434e8081c (.node 0x1c180a9018603520430600cbc .nil .nil) .nil)) (.node 0x1c180a9018cbc520430600603 (.node 0x1c180a901885e520434e80603 (.node 0x1c180a901881c520434e80603 .nil .nil) .nil) (.node 0x1c180ae5352043060280004a8 .nil .nil))) (.node 0x1c180af0380525a1c306004a8 (.node 0x1c180af038052520430600cbc (.node 0x1c180af0380005a1c306004a8 (.node 0x1c180af038000520434e8081c .nil .nil) .nil) (.node 0x1c180af038052520434e8081c .nil .nil)) (.node 0x1c180af038603520434e8081c (.node 0x1c180af038603520430600cbc (.node 0x1c180af0384a852043060081c .nil .nil) .nil) (.node 0x1c180af0386035a1c306004a8 .nil .nil)))

def q5_37 : BinaryTree ℕ :=
  .node 0x1c180b06052042f030cbc0603 (.node 0x1c180b060520429010cbc0603 (.node 0x1c180b06052042901081c0600 (.node 0x1c180b06052042800060304a8 (.node 0x1c180b052520429010cbc0603 .nil .nil) .nil) (.node 0x1c180b060520429010ca80603 (.node 0x1c180b060520429010c1c0603 .nil .nil) .nil)) (.node 0x1c180b06052042f03081c04a8 (.node 0x1c180b06052042f03081c0400 (.node 0x1c180b06052042f03080004a8 .nil .nil) .nil) (.node 0x1c180b06052042f030cbc04a8 .nil .nil))) (.node 0x1c180b0605204387c2f0304a8 (.node 0x1c180b060520430602f030cbc (.node 0x1c180b06052042f0329010cbc (.node 0x1c180b06052042f030cbc081c .nil .nil) .nil) (.node 0x1c180b060520434e82f03081c .nil .nil)) (.node 0x1c180b06056ac52042f03081c (.node 0x1c180b06056042901081c0603 (.node 0x1c180b06052043cfc29010603 .nil .nil) .nil) (.node 0x1c180b0605a042901060304a8 .nil .nil)))

def q5_38 : BinaryTree ℕ :=
  .node 0x1c180b0605ebc5a1c29010603 (.node 0x1c180b0605a1c30602f0304a8 (.node 0x1c180b0605a1c2f03060304a8 (.node 0x1c180b0605a1c29010cbc0603 (.node 0x1c180b0605a1c2901060304a8 .nil .nil) .nil) (.node 0x1c180b0605a1c2f03290104a8 (.node 0x1c180b0605a1c2f03081c04a8 .nil .nil) .nil)) (.node 0x1c180b0605a1c56ac29010603 (.node 0x1c180b0605a1c52042f0304a8 (.node 0x1c180b0605a1c34e829010603 .nil .nil) .nil) (.node 0x1c180b0605ebc520429010603 .nil .nil))) (.node 0x1c180b06084a852042f03081c (.node 0x1c180b060805252042f030cbc (.node 0x1c180b06080005a1c2f0304a8 (.node 0x1c180b060800052042f030cbc .nil .nil) .nil) (.node 0x1c180b06080525a1c2f0304a8 .nil .nil)) (.node 0x1c180b06086035a1c290104a8 (.node 0x1c180b0608603520429010cbc (.node 0x1c180b06084a85a1c29010603 .nil .nil) .nil) (.node 0x1c180b060881c52042f0304a8 .nil .nil)))

def q5_39 : BinaryTree ℕ :=
  .node 0x1c180b0725204290108000600 (.node 0x1c180b070520429010cbc0603 (.node 0x1c180b060af035204081c04a8 (.node 0x1c180b060a9015a1c060304a8 (.node 0x1c180b060a90152040cbc0603 .nil .nil) .nil) (.node 0x1c180b0625a1c2901060304a8 (.node 0x1c180b062520429010cbc0603 .nil .nil) .nil)) (.node 0x1c180b07252042800060304a8 (.node 0x1c180b0725204280006030400 (.node 0x1c180b07052042f03081c04a8 .nil .nil) .nil) (.node 0x1c180b072520428000cbc0603 .nil .nil))) (.node 0x1c180b072520429010c9c0603 (.node 0x1c180b072520429010c1c0603 (.node 0x1c180b072520429010c000603 (.node 0x1c180b07252042901081c0600 .nil .nil) .nil) (.node 0x1c180b072520429010c3c0603 .nil .nil)) (.node 0x1c180b072520429010cb80603 (.node 0x1c180b072520429010cac0603 (.node 0x1c180b072520429010ca80603 .nil .nil) .nil) (.node 0x1c180b072520429010cbc0600 .nil .nil)))

def q5_40 : BinaryTree ℕ :=
  .node 0x1c180b0725204290126030cbc (.node 0x1c180b072520429010e1c0600 (.node 0x1c180b072520429010cfc0603 (.node 0x1c180b072520429010cbc0703 (.node 0x1c180b072520429010cbc0643 .nil .nil) .nil) (.node 0x1c180b072520429010e030cbc (.node 0x1c180b072520429010e030ca8 .nil .nil) .nil)) (.node 0x1c180b0725204290116030cbc (.node 0x1c180b072520429010ebc0603 (.node 0x1c180b072520429010e1c0603 .nil .nil) .nil) (.node 0x1c180b072520429011cbc0603 .nil .nil))) (.node 0x1c180b07252042cbc29010603 (.node 0x1c180b07252042ca828000603 (.node 0x1c180b07252042b010cbc0603 (.node 0x1c180b07252042b01081c0400 .nil .nil) .nil) (.node 0x1c180b07252042ca829010603 .nil .nil)) (.node 0x1c180b07252042e03280004a8 (.node 0x1c180b07252042d010cbc0603 (.node 0x1c180b07252042d010c1c0603 .nil .nil) .nil) (.node 0x1c180b07252042f01081c04a8 .nil .nil)))

def q5_41 : BinaryTree ℕ :=
  .node 0x1c180b07252042f032dbd0cbc (.node 0x1c180b07252042f0329010c00 (.node 0x1c180b07252042f0324a8081c (.node 0x1c180b07252042f032400081c (.node 0x1c180b07252042f0320000cbc .nil .nil) .nil) (.node 0x1c180b07252042f03281c04a8 (.node 0x1c180b07252042f03280004a8 .nil .nil) .nil)) (.node 0x1c180b07252042f03291d0cbc (.node 0x1c180b07252042f0329010ca8 (.node 0x1c180b07252042f0329010c1c .nil .nil) .nil) (.node 0x1c180b07252042f032da90cbc .nil .nil))) (.node 0x1c180b072520434e828000603 (.node 0x1c180b072520430602f030ca8 (.node 0x1c180b072520430602f030c1c (.node 0x1c180b072520430602f030c00 .nil .nil) .nil) (.node 0x1c180b072520434602f03081c .nil .nil)) (.node 0x1c180b0725204366329010c1c (.node 0x1c180b072520434e82f030cbc (.node 0x1c180b072520434e82f030800 .nil .nil) .nil) (.node 0x1c180b072520438602f0304a8 .nil .nil)))

def q5_42 : BinaryTree ℕ :=
  .node 0x1c180b07252043cfc2f0304a8 (.node 0x1c180b072520439612f030cbc (.node 0x1c180b0725204387c2f030cbc (.node 0x1c180b0725204387c2f030400 (.node 0x1c180b0725204387c2e0304a8 .nil .nil) .nil) (.node 0x1c180b072520439010cbc0603 (.node 0x1c180b0725204387c34e82f03 .nil .nil) .nil)) (.node 0x1c180b07252043cfc28000603 (.node 0x1c180b07252043ce829010603 (.node 0x1c180b07252043c7c29010603 .nil .nil) .nil) (.node 0x1c180b07252043cfc29010603 .nil .nil))) (.node 0x1c180b07252043cfc30602f03 (.node 0x1c180b07252043cfc2f030cbc (.node 0x1c180b07252043cfc2f03081c (.node 0x1c180b07252043cfc2f030603 .nil .nil) .nil) (.node 0x1c180b07252043cfc2f032901 .nil .nil)) (.node 0x1c180b0725204460329010cbc (.node 0x1c180b07252043cfc387c2f03 (.node 0x1c180b07252043cfc34e82f03 .nil .nil) .nil) (.node 0x1c180b07252044cbc29010603 .nil .nil)))

def q5_43 : BinaryTree ℕ :=
  .node 0x1c180b0725604387c29010603 (.node 0x1c180b072560429010cbc0603 (.node 0x1c180b07256042901081c0603 (.node 0x1c180b07256042901081c0600 (.node 0x1c180b0725604290108000603 .nil .nil) .nil) (.node 0x1c180b072560429010c1c0603 (.node 0x1c180b07256042901081c06ab .nil .nil) .nil)) (.node 0x1c180b072560430602f03081c (.node 0x1c180b07256042f032901081c (.node 0x1c180b07256042d01081c0603 .nil .nil) .nil) (.node 0x1c180b072560436632901081c .nil .nil))) (.node 0x1c180b0725a04290106030400 (.node 0x1c180b07256ac52042f01081c (.node 0x1c180b07256ac520428000603 (.node 0x1c180b072560c2901081c0603 .nil .nil) .nil) (.node 0x1c180b07256ac5204387c2f03 .nil .nil)) (.node 0x1c180b0725a0429010cbc0603 (.node 0x1c180b0725a0429010ca80603 (.node 0x1c180b0725a042901060304a8 .nil .nil) .nil) (.node 0x1c180b0725a0429010e0304a8 .nil .nil)))

def q5_44 : BinaryTree ℕ :=
  .node 0x1c180b0725a1c34e82f0304a8 (.node 0x1c180b0725a1c2901160304a8 (.node 0x1c180b0725a0456ac29010603 (.node 0x1c180b0725a0434e829010603 (.node 0x1c180b0725a0430602f0304a8 .nil .nil) .nil) (.node 0x1c180b0725a1c290114a80603 (.node 0x1c180b0725a0c2901060304a8 .nil .nil) .nil)) (.node 0x1c180b0725a1c30602f030cbc (.node 0x1c180b0725a1c30602f030400 (.node 0x1c180b0725a1c306029010600 .nil .nil) .nil) (.node 0x1c180b0725a1c346029010603 .nil .nil))) (.node 0x1c180b0725a1c366329010400 (.node 0x1c180b0725a1c34e82f032901 (.node 0x1c180b0725a1c34e82f03081c (.node 0x1c180b0725a1c34e82f030603 .nil .nil) .nil) (.node 0x1c180b0725a1c34e830602f03 .nil .nil)) (.node 0x1c180b0725a1c520429010600 (.node 0x1c180b0725a1c39612f0304a8 (.node 0x1c180b0725a1c3901060304a8 .nil .nil) .nil) (.node 0x1c180b0725a1c520434e82f03 .nil .nil)))

def q5_45 : BinaryTree ℕ :=
  .node 0x1c180b0725ebc52042f032901 (.node 0x1c180b0725e1c560429010603 (.node 0x1c180b0725a1c56ac30602f03 (.node 0x1c180b0725a1c56ac2f032901 (.node 0x1c180b0725a1c56ac29010600 .nil .nil) .nil) (.node 0x1c180b0725e1c520429010603 (.node 0x1c180b0725e1c306029010603 .nil .nil) .nil)) (.node 0x1c180b0725ebc520429010600 (.node 0x1c180b0725eac5a0429010603 (.node 0x1c180b0725eac520429010603 .nil .nil) .nil) (.node 0x1c180b0725ebc520429010603 .nil .nil))) (.node 0x1c180b07272040800060304a8 (.node 0x1c180b0725ebc5a1c30602f03 (.node 0x1c180b0725ebc560729010603 (.node 0x1c180b0725ebc520430602f03 .nil .nil) .nil) (.node 0x1c180b072690152040cbc0603 .nil .nil)) (.node 0x1c180b072726452042f030cbc (.node 0x1c180b07272042f03081c04a8 (.node 0x1c180b072720429010cbc0603 .nil .nil) .nil) (.node 0x1c180b07272645a1c2f0304a8 .nil .nil)))

def q5_46 : BinaryTree ℕ :=
  .node 0x1c180b0727efc520429010603 (.node 0x1c180b0727b0552042f030cbc (.node 0x1c180b0727a042901060304a8 (.node 0x1c180b0727a042800060304a8 (.node 0x1c180b07276ec5a1c29010603 .nil .nil) .nil) (.node 0x1c180b0727b0552040ca80603 (.node 0x1c180b0727a7c52042f0304a8 .nil .nil) .nil)) (.node 0x1c180b0727b055a1c2f0304a8 (.node 0x1c180b0727b0556ac2f03081c (.node 0x1c180b0727b0556ac08000603 .nil .nil) .nil) (.node 0x1c180b0727b055ebc29010603 .nil .nil))) (.node 0x1c180b0728653520429010ca8 (.node 0x1c180b0728603520429010cbc (.node 0x1c180b07280525a1c34e82f03 (.node 0x1c180b072805252043cfc2f03 .nil .nil) .nil) (.node 0x1c180b07286535204280004a8 .nil .nil)) (.node 0x1c180b07286535a1c56ac2901 (.node 0x1c180b07286535a04290104a8 (.node 0x1c180b072865356042901081c .nil .nil) .nil) (.node 0x1c180b072885e520429010600 .nil .nil)))

def q5_47 : BinaryTree ℕ :=
  .node 0x1c180b472520434602f03081c (.node 0x1c180b272520429010cbc0603 (.node 0x1c180b072a90152040cbc0603 (.node 0x1c180b072a8005204060304a8 (.node 0x1c180b0728cbc520429010603 .nil .nil) .nil) (.node 0x1c180b27252042901081c0400 (.node 0x1c180b07a520429010cbc0603 .nil .nil) .nil)) (.node 0x1c180b472520429010cbc0603 (.node 0x1c180b472520429010c1c0603 (.node 0x1c180b46052042901081c0603 .nil .nil) .nil) (.node 0x1c180b47252042d01081c0603 .nil .nil))) (.node 0x1c180b4e8805252042f03081c (.node 0x1c180b4725a1c346029010603 (.node 0x1c180b47256042901081c0603 (.node 0x1c180b47252043c7c29010603 .nil .nil) .nil) (.node 0x1c180b4e8800052042f03081c .nil .nil)) (.node 0x1c180b4e8885e520429010603 (.node 0x1c180b4e8881c520429010603 (.node 0x1c180b4e8860352042901081c .nil .nil) .nil) (.node 0x1c180b4e8a9015204081c0603 .nil .nil)))

def q5_48 : BinaryTree ℕ :=
  .node 0x1c180b6735a1c30602f0304a8 (.node 0x1c180b673520434e82f03081c (.node 0x1c180b67252042901081c0600 (.node 0x1c180b4fa805252043cfc2f03 (.node 0x1c180b4e8b0605a1c29010603 .nil .nil) .nil) (.node 0x1c180b673520430602f030cbc (.node 0x1c180b67352042800060304a8 .nil .nil) .nil)) (.node 0x1c180b67352043cfc29010603 (.node 0x1c180b6735204387c2f0304a8 (.node 0x1c180b6735204387c29010400 .nil .nil) .nil) (.node 0x1c180b673560430602901081c .nil .nil))) (.node 0x1c180b87252042800060304a8 (.node 0x1c180b673b07256042901081c (.node 0x1c180b67386535204280004a8 (.node 0x1c180b6735a1c34e829010603 .nil .nil) .nil) (.node 0x1c180b86052042901060304a8 .nil .nil)) (.node 0x1c180b872520429010ca80603 (.node 0x1c180b87252042901060304a8 (.node 0x1c180b8725204290106030400 .nil .nil) .nil) (.node 0x1c180b872520429010cbc0603 .nil .nil)))

def q5_49 : BinaryTree ℕ :=
  .node 0x1c180b87c520430602f0304a8 (.node 0x1c180b8725a042901060304a8 (.node 0x1c180b872520438602f0304a8 (.node 0x1c180b872520434e829010603 (.node 0x1c180b87252042f03290104a8 .nil .nil) .nil) (.node 0x1c180b87256ac520429010603 (.node 0x1c180b87252043ce829010603 .nil .nil) .nil)) (.node 0x1c180b8728e535204290104a8 (.node 0x1c180b87286535204290104a8 (.node 0x1c180b8727b055204060304a8 .nil .nil) .nil) (.node 0x1c180b87a52042901060304a8 .nil .nil))) (.node 0x1c180b87e52042901160304a8 (.node 0x1c180b87cb4e8520429010603 (.node 0x1c180b87cb06052042f0304a8 (.node 0x1c180b87c520434e829010603 .nil .nil) .nil) (.node 0x1c180b87e5204290114a80603 .nil .nil)) (.node 0x1c180b87e5204346029010603 (.node 0x1c180b87e520430602f030cbc (.node 0x1c180b87e5204306029010600 .nil .nil) .nil) (.node 0x1c180b87e520434e828000603 .nil .nil)))

def q5_50 : BinaryTree ℕ :=
  .node 0x1c180b87eb072560429010603 (.node 0x1c180b87e520439612f0304a8 (.node 0x1c180b87e5204366329010400 (.node 0x1c180b87e520434e82f032901 (.node 0x1c180b87e520434e82f03081c .nil .nil) .nil) (.node 0x1c180b87e52043901060304a8 (.node 0x1c180b87e5204387c34e82f03 .nil .nil) .nil)) (.node 0x1c180b87e5a1c30602f0304a8 (.node 0x1c180b87e5604306029010603 (.node 0x1c180b87e52043cfc30602f03 .nil .nil) .nil) (.node 0x1c180b87eb072520429010600 .nil .nil))) (.node 0x1c180c000520434e82f03081c (.node 0x1c180bcfcb060520429010603 (.node 0x1c180bc7e5204346029010603 (.node 0x1c180b87eb673520429010400 .nil .nil) .nil) (.node 0x1c180c000520430602f030cbc .nil .nil)) (.node 0x1c180c052520434e82f03081c (.node 0x1c180c052520430602f030cbc (.node 0x1c180c0005a1c30602f0304a8 .nil .nil) .nil) (.node 0x1c180c0525a1c30602f0304a8 .nil .nil)))

def q5_51 : BinaryTree ℕ :=
  .node 0x1c1a0885e520434e829010603 (.node 0x1c1888052520434e82f03081c (.node 0x1c181885e520434e829010603 (.node 0x1c18180525a1c30602f0304a8 (.node 0x1c1818052520434e82f03081c .nil .nil) .nil) (.node 0x1c1888052520430602f030cbc (.node 0x1c181b072520429010cbc0603 .nil .nil) .nil)) (.node 0x1c1a08052520434e82f03081c (.node 0x1c1a08052520430602f030cbc (.node 0x1c188b072520429010cbc0603 .nil .nil) .nil) (.node 0x1c1a080525a1c30602f0304a8 .nil .nil))) (.node 0x1c3808052560734e82901081c (.node 0x1c3808052520430602f030cbc (.node 0x1c1d28000520434e82f03081c (.node 0x1c1d28000520430602f030cbc .nil .nil) .nil) (.node 0x1c3808052520434e82f03081c .nil .nil)) (.node 0x1c38086535a1c3060290104a8 (.node 0x1c38080525a1c30602f0304a8 (.node 0x1c38080525a1c306029010400 .nil .nil) .nil) (.node 0x1c380885e5204306029010400 .nil .nil)))

def q5_52 : BinaryTree ℕ :=
  .node 0x1c58080525204306028000603 (.node 0x1c4a88052520430602f03081c (.node 0x1c380b072520429010cbc0603 (.node 0x1c380b07252042901081c0400 (.node 0x1c380885e56073060290104a8 .nil .nil) .nil) (.node 0x1c4008653520430602901081c (.node 0x1c400520430602901081c0603 .nil .nil) .nil)) (.node 0x1c4a8c0005a1c306029010603 (.node 0x1c4a8c000520430602f03081c (.node 0x1c4a88653520430602901081c .nil .nil) .nil) (.node 0x1c58080005a1c306029010603 .nil .nil))) (.node 0x1c58080525204386029010603 (.node 0x1c5808052520434602f03081c (.node 0x1c5808052520430602f030cbc (.node 0x1c5808052520430602f030c1c .nil .nil) .nil) (.node 0x1c5808052520434e82f03081c .nil .nil)) (.node 0x1c58080525a04306029010603 (.node 0x1c5808052560430602f03081c (.node 0x1c58080525204387c36632901 .nil .nil) .nil) (.node 0x1c58080525a1c306029010603 .nil .nil)))

def q5_53 : BinaryTree ℕ :=
  .node 0x1c5808653520430602901081c (.node 0x1c58080525e1c306029010603 (.node 0x1c58080525a1c30602f030603 (.node 0x1c58080525a1c30602f0304a8 (.node 0x1c58080525a1c30602f030400 .nil .nil) .nil) (.node 0x1c58080525a1c366330602901 (.node 0x1c58080525a1c346029010603 .nil .nil) .nil)) (.node 0x1c5808603520430602901081c (.node 0x1c58084525a1c306029010603 (.node 0x1c5808452520430602f03081c .nil .nil) .nil) (.node 0x1c58086535204306029010800 .nil .nil))) (.node 0x1c5808653520434602901081c (.node 0x1c5808653520430602d01081c (.node 0x1c58086535204306029010cbc (.node 0x1c58086535204306029010c1c .nil .nil) .nil) (.node 0x1c5808653520430602f03081c .nil .nil)) (.node 0x1c5808653560430602901081c (.node 0x1c58086535204387c30602901 (.node 0x1c5808653520434e82901081c .nil .nil) .nil) (.node 0x1c58086535a1c306029010603 .nil .nil)))

def q5_54 : BinaryTree ℕ :=
  .node 0x1c5808c5e5204306029010603 (.node 0x1c580885e520434e829010603 (.node 0x1c580885e5204306029010603 (.node 0x1c58088525204306029010603 (.node 0x1c580881c5204306029010603 .nil .nil) .nil) (.node 0x1c580885e5204346029010603 (.node 0x1c580885e520430602d010603 .nil .nil) .nil)) (.node 0x1c580885e5a1c306029010603 (.node 0x1c580885e5604306029010603 (.node 0x1c580885e5204366330602901 .nil .nil) .nil) (.node 0x1c580885e8653520430602901 .nil .nil))) (.node 0x1c580b072520429010cbc0603 (.node 0x1c580b07252042901081c0603 (.node 0x1c580b0725204290108000603 (.node 0x1c580b06052042901081c0603 .nil .nil) .nil) (.node 0x1c580b072520429010c1c0603 .nil .nil)) (.node 0x1c580b0725204387c29010603 (.node 0x1c580b072520436632901081c (.node 0x1c580b07252042d01081c0603 .nil .nil) .nil) (.node 0x1c580b07256042901081c0603 .nil .nil)))

def q5_55 : BinaryTree ℕ :=
  .node 0x1c5a080525a1c306029010603 (.node 0x1c580b673b07252042901081c (.node 0x1c580b072885e520429010603 (.node 0x1c580b072865352042901081c (.node 0x1c580b0725a1c520429010603 .nil .nil) .nil) (.node 0x1c580b673520430602901081c (.node 0x1c580b47252042901081c0603 .nil .nil) .nil)) (.node 0x1c5888653520430602901081c (.node 0x1c580b87eb072520429010603 (.node 0x1c580b87e5204306029010603 .nil .nil) .nil) (.node 0x1c588b07252042901081c0603 .nil .nil))) (.node 0x1c5a88000520434e82f03081c (.node 0x1c5a880005204306028000603 (.node 0x1c5a0885e5204306029010603 (.node 0x1c5a08653520430602901081c .nil .nil) .nil) (.node 0x1c5a88000520430602f030cbc .nil .nil)) (.node 0x1c5a880525204280010000603 (.node 0x1c5a880005a04306029010603 (.node 0x1c5a880005204386029010603 .nil .nil) .nil) (.node 0x1c5a880525204300008000603 .nil .nil)))

def q5_56 : BinaryTree ℕ :=
  .node 0x1c5a880525204366328000603 (.node 0x1c5a88052520430602f030ca8 (.node 0x1c5a88052520430602e032800 (.node 0x1c5a88052520430602e03081c (.node 0x1c5a880525204306028000603 .nil .nil) .nil) (.node 0x1c5a88052520430602f030c1c (.node 0x1c5a88052520430602f030c00 .nil .nil) .nil)) (.node 0x1c5a88052520434e82f030800 (.node 0x1c5a88052520434e828000603 (.node 0x1c5a88052520434602f03081c .nil .nil) .nil) (.node 0x1c5a88052520434e82f030cbc .nil .nil))) (.node 0x1c5a88052520438602f0304a8 (.node 0x1c5a880525204386029010e03 (.node 0x1c5a880525204386029010603 (.node 0x1c5a880525204386028000603 .nil .nil) .nil) (.node 0x1c5a8805252043860291d0603 .nil .nil)) (.node 0x1c5a880525204387029010603 (.node 0x1c5a880525204386829010603 (.node 0x1c5a88052520438602f030603 .nil .nil) .nil) (.node 0x1c5a880525204387c29011603 .nil .nil)))

def q5_57 : BinaryTree ℕ :=
  .node 0x1c5a880525a04306029010603 (.node 0x1c5a8805252043ce829010603 (.node 0x1c5a8805252043901387c0603 (.node 0x1c5a880525204387c36632f03 (.node 0x1c5a880525204387c34e82f03 .nil .nil) .nil) (.node 0x1c5a8805252043961281c0603 (.node 0x1c5a880525204396128000603 .nil .nil) .nil)) (.node 0x1c5a88052560430602f03081c (.node 0x1c5a8805252043cfc34e82f03 (.node 0x1c5a8805252043cfc30602f03 .nil .nil) .nil) (.node 0x1c5a88052560732602901081c .nil .nil))) (.node 0x1c5a880525a04386029010603 (.node 0x1c5a880525a0430602f030603 (.node 0x1c5a880525a0430602f0304a8 (.node 0x1c5a880525a04306029010e03 .nil .nil) .nil) (.node 0x1c5a880525a0434e829010603 .nil .nil)) (.node 0x1c5a880525a1c520434e82f03 (.node 0x1c5a880525a1c460330602901 (.node 0x1c5a880525a14306029010603 .nil .nil) .nil) (.node 0x1c5a880525a1c560730602f03 .nil .nil)))

def q5_58 : BinaryTree ℕ :=
  .node 0x1c5a886035204306029010800 (.node 0x1c5a880527a04306029010603 (.node 0x1c5a880527204306008000603 (.node 0x1c5a8805270605a1c29010603 (.node 0x1c5a8805269015a1c30600603 .nil .nil) .nil) (.node 0x1c5a880527a04306028000603 (.node 0x1c5a8805272043961081c0603 .nil .nil) .nil)) (.node 0x1c5a88452520430602f03081c (.node 0x1c5a88400520430602f03081c (.node 0x1c5a880527b05520438600603 .nil .nil) .nil) (.node 0x1c5a88600520430602901081c .nil .nil))) (.node 0x1c5a886035204387c30602901 (.node 0x1c5a88603520430602f03081c (.node 0x1c5a886035204306029010cbc (.node 0x1c5a88603520430602901081c .nil .nil) .nil) (.node 0x1c5a88603520434e82901081c .nil .nil)) (.node 0x1c5a88643520430602901081c (.node 0x1c5a88613520430602901081c (.node 0x1c5a886035a1c520430602901 .nil .nil) .nil) (.node 0x1c5a88652520430602901081c .nil .nil)))

def q5_59 : BinaryTree ℕ :=
  .node 0x1c5a88653520430602901083c (.node 0x1c5a886535204306029010804 (.node 0x1c5a886535204306028000603 (.node 0x1c5a8865352043060280004a8 (.node 0x1c5a886535204306020000800 .nil .nil) .nil) (.node 0x1c5a886535204306029010800 (.node 0x1c5a88653520430602800081c .nil .nil) .nil)) (.node 0x1c5a88653520430602901081c (.node 0x1c5a886535204306029010810 (.node 0x1c5a886535204306029010808 .nil .nil) .nil) (.node 0x1c5a88653520430602901081e .nil .nil))) (.node 0x1c5a886535204306029010ca8 (.node 0x1c5a886535204306029010a1c (.node 0x1c5a88653520430602901089c (.node 0x1c5a88653520430602901085c .nil .nil) .nil) (.node 0x1c5a886535204306029010c1c .nil .nil)) (.node 0x1c5a88653520430602901281c (.node 0x1c5a886535204306029012800 (.node 0x1c5a88653520430602901181c .nil .nil) .nil) (.node 0x1c5a88653520430602903081c .nil .nil)))

def q5_60 : BinaryTree ℕ :=
  .node 0x1c5a88653520434602901081c (.node 0x1c5a88653520430622901081c (.node 0x1c5a88653520430602d01081c (.node 0x1c5a88653520430602b01081c (.node 0x1c5a88653520430602981081c .nil .nil) .nil) (.node 0x1c5a88653520430602f030cbc (.node 0x1c5a88653520430602f030800 .nil .nil) .nil)) (.node 0x1c5a88653520430e02901081c (.node 0x1c5a88653520430702901081c (.node 0x1c5a88653520430682901081c .nil .nil) .nil) (.node 0x1c5a88653520432602901081c .nil .nil))) (.node 0x1c5a886535204386029010603 (.node 0x1c5a88653520434e82f03081c (.node 0x1c5a88653520434e829010cbc (.node 0x1c5a88653520434e829010800 .nil .nil) .nil) (.node 0x1c5a8865352043860290104a8 .nil .nil)) (.node 0x1c5a886535204386030602901 (.node 0x1c5a88653520438602901081c (.node 0x1c5a886535204386029010800 .nil .nil) .nil) (.node 0x1c5a886535204387c29011000 .nil .nil)))

def q5_61 : BinaryTree ℕ :=
  .node 0x1c5a886535a043060290104a8 (.node 0x1c5a8865352043961387c2901 (.node 0x1c5a886535204387c36632901 (.node 0x1c5a886535204387c34e82901 (.node 0x1c5a886535204387c30602f03 .nil .nil) .nil) (.node 0x1c5a88653520439612000081c (.node 0x1c5a88653520439013060081c .nil .nil) .nil)) (.node 0x1c5a886535204481c30602901 (.node 0x1c5a8865352043cfc34e82901 (.node 0x1c5a8865352043cfc30602901 .nil .nil) .nil) (.node 0x1c5a88653560430602901081c .nil .nil))) (.node 0x1c5a886535a1c520430602f03 (.node 0x1c5a886535a0430602901081c (.node 0x1c5a886535a04306029010800 (.node 0x1c5a886535a04306029010603 .nil .nil) .nil) (.node 0x1c5a886535a04520430602901 .nil .nil)) (.node 0x1c5a886535ebc520430602901 (.node 0x1c5a886535a1c560730602901 (.node 0x1c5a886535a1c520434e82901 .nil .nil) .nil) (.node 0x1c5a88653690152043060081c .nil .nil)))

def q5_62 : BinaryTree ℕ :=
  .node 0x1c5a8881c8653520430602901 (.node 0x1c5a886538052520430602800 (.node 0x1c5a886537a7c520430602901 (.node 0x1c5a8865372645a1c30602901 (.node 0x1c5a88653720430602901081c .nil .nil) .nil) (.node 0x1c5a886537b055a1c30602901 (.node 0x1c5a886537b05520430600800 .nil .nil) .nil)) (.node 0x1c5a888005204306029010603 (.node 0x1c5a8865380525a0430602901 (.node 0x1c5a886538052520438602901 .nil .nil) .nil) (.node 0x1c5a8881c8603520430602901 .nil .nil))) (.node 0x1c5a888525a04306029010603 (.node 0x1c5a88852520434e829010603 (.node 0x1c5a888525204306029010e03 (.node 0x1c5a888525204306029010603 .nil .nil) .nil) (.node 0x1c5a888525204386029010603 .nil .nil)) (.node 0x1c5a888565204306029010603 (.node 0x1c5a888528653520430602901 (.node 0x1c5a888527b05520430600603 .nil .nil) .nil) (.node 0x1c5a8885e8603520430602901 .nil .nil)))

def q5_63 : BinaryTree ℕ :=
  .node 0x1c5a8a8525204306029010603 (.node 0x1c5a88e538852520430602901 (.node 0x1c5a88e535204306029010800 (.node 0x1c5a88cfe8653520430602901 (.node 0x1c5a88c1c8653520430602901 .nil .nil) .nil) (.node 0x1c5a88e53520430602901081c .nil .nil)) (.node 0x1c5a8a653520430602901081c (.node 0x1c5a89653520430602901081c (.node 0x1c5a890525204387c29010603 .nil .nil) .nil) (.node 0x1c5a8a8525204306028000603 .nil .nil))) (.node 0x1c5a8ad01865352043060081c (.node 0x1c5a8a901881c520430600603 (.node 0x1c5a8a901865352043060081c (.node 0x1c5a8a901860352043060081c .nil .nil) .nil) (.node 0x1c5a8a901885e520430600603 .nil .nil)) (.node 0x1c5a8b060860352042901081c (.node 0x1c5a8b05252042901081c0603 (.node 0x1c5a8af03860352043060081c .nil .nil) .nil) (.node 0x1c5a8b060865352042901081c .nil .nil)))

def q5_64 : BinaryTree ℕ :=
  .node 0x1c5a8b0728852520429010603 (.node 0x1c5a8b0728653520429010800 (.node 0x1c5a8b0728052520428000603 (.node 0x1c5a8b060a9015204081c0603 (.node 0x1c5a8b060885e520429010603 .nil .nil) .nil) (.node 0x1c5a8b072860352042901081c (.node 0x1c5a8b07280525a0429010603 .nil .nil) .nil)) (.node 0x1c5a8b07286535a1c52042901 (.node 0x1c5a8b07286535204387c2901 (.node 0x1c5a8b0728653520429010cbc .nil .nil) .nil) (.node 0x1c5a8b072881c520429010603 .nil .nil))) (.node 0x1c5a8b67386535204387c2901 (.node 0x1c5a8b460865352042901081c (.node 0x1c5a8b072a9015204081c0603 (.node 0x1c5a8b072885e865352042901 .nil .nil) .nil) (.node 0x1c5a8b4fa865352042901081c .nil .nil)) (.node 0x1c5a8b87e8653520430602901 (.node 0x1c5a8b8728852520429010603 (.node 0x1c5a8b8728052520429010603 .nil .nil) .nil) (.node 0x1c5a8b87eb072865352042901 .nil .nil)))

def q5_65 : BinaryTree ℕ :=
  .node 0x1c603c0005204306029010cbc (.node 0x1c5a8c18086535a1c30602f03 (.node 0x1c5a8c1808653520430602800 (.node 0x1c5a8c18086035a1c30602901 (.node 0x1c5a8c0525a1c306029010603 .nil .nil) .nil) (.node 0x1c5a8c18086535a0430602901 (.node 0x1c5a8c1808653520438602901 .nil .nil) .nil)) (.node 0x1c5a8c180b0725a0429010603 (.node 0x1c5a8c180b072520428000603 (.node 0x1c5a8c180b0605a1c29010603 .nil .nil) .nil) (.node 0x1c5a8c180b872520429010603 .nil .nil))) (.node 0x1c603c1805a1c3060290104a8 (.node 0x1c603c1805204306029010cbc (.node 0x1c603c0005a1c3060290104a8 (.node 0x1c603c000520434e82901081c .nil .nil) .nil) (.node 0x1c603c180520434e82901081c .nil .nil)) (.node 0x1c653c5a8520430602901081c (.node 0x1c603c5a8520430602901081c (.node 0x1c603c4a8520430602901081c .nil .nil) .nil) (.node 0x1c78080525204306029010e1c .nil .nil)))

def q5_66 : BinaryTree ℕ :=
  .node 0x1c78380005204306029010c1c (.node 0x1c7808653520430602901081c (.node 0x1c78080525a1c306029010600 (.node 0x1c7808052560730602901081c (.node 0x1c7808052560430602901081c .nil .nil) .nil) (.node 0x1c7808652520430602901081c (.node 0x1c78080525a1c306029010603 .nil .nil) .nil)) (.node 0x1c780b07252042901081c0600 (.node 0x1c780885e5204306029010603 (.node 0x1c780885e5204306029010600 .nil .nil) .nil) (.node 0x1c780b07252042901081c0603 .nil .nil))) (.node 0x1c78380005a1c306029010400 (.node 0x1c7838000520434e82f03081c (.node 0x1c7838000520434602901081c (.node 0x1c7838000520430602f030cbc .nil .nil) .nil) (.node 0x1c7838000560430602901081c .nil .nil)) (.node 0x1c783881c5204306029010400 (.node 0x1c7838400520430602901081c (.node 0x1c78380005a1c30602f0304a8 .nil .nil) .nil) (.node 0x1c783881c520430602f0304a8 .nil .nil)))

def q5_67 : BinaryTree ℕ :=
  .node 0x1c783c5a886535a1c30602901 (.node 0x1c783c18080525e1c30602901 (.node 0x1c783b06052042f03081c04a8 (.node 0x1c783b060520429010cbc0603 (.node 0x1c783b06052042901081c0400 .nil .nil) .nil) (.node 0x1c783c18080525a1c34602901 (.node 0x1c783b0605a1c2901060304a8 .nil .nil) .nil)) (.node 0x1c783c180b072520429010c1c (.node 0x1c783c180885e560430602901 (.node 0x1c783c180885e520434602901 .nil .nil) .nil) (.node 0x1c783c180b07256042901081c .nil .nil))) (.node 0x1c7fb8400520430602901081c (.node 0x1c7ab8400520430602901081c (.node 0x1c7a88653520430602901081c (.node 0x1c7a88052560730602901081c .nil .nil) .nil) (.node 0x1c7d38400520430602901081c .nil .nil)) (.node 0x1c81cc000520430602f0304a8 (.node 0x1c8005a1c30602901060304a8 (.node 0x1c800520430602901060304a8 .nil .nil) .nil) (.node 0x1c81cc000520434e829010603 .nil .nil)))

def q5_68 : BinaryTree ℕ :=
  .node 0x1c98080525a0430602f0304a8 (.node 0x1c9808052520434e829010e03 (.node 0x1c85ec180520434e829010603 (.node 0x1c81cc60352043060290104a8 (.node 0x1c81cc180520434e829010603 .nil .nil) .nil) (.node 0x1c9808052520430602f030cbc (.node 0x1c9808052520430602f030ca8 .nil .nil) .nil)) (.node 0x1c9808052520438602f0304a8 (.node 0x1c9808052520434e82f03081c (.node 0x1c9808052520434e82f030800 .nil .nil) .nil) (.node 0x1c980805252043ce829010603 .nil .nil))) (.node 0x1c98086535a043060290104a8 (.node 0x1c98086535204306029010ca8 (.node 0x1c98080525a1c30602f0304a8 (.node 0x1c98080525a0434e829010603 .nil .nil) .nil) (.node 0x1c980865352043860290104a8 .nil .nil)) (.node 0x1c980885e520430602f0304a8 (.node 0x1c9808852520434e829010603 (.node 0x1c9808852520430602f0304a8 .nil .nil) .nil) (.node 0x1c980885e520434e829010603 .nil .nil)))

def q5_69 : BinaryTree ℕ :=
  .node 0x1cda880525204306029010e03 (.node 0x1c99cc180885e520434e82f03 (.node 0x1c980b072520429010e0304a8 (.node 0x1c980b072520429010cbc0603 (.node 0x1c980b072520429010ca80603 .nil .nil) .nil) (.node 0x1c980b87252042901060304a8 (.node 0x1c980b0725a042901060304a8 .nil .nil) .nil)) (.node 0x1cd808052520430602f030c00 (.node 0x1ccbcc0005204306029010603 (.node 0x1cb8080525a1c30602f0304a8 .nil .nil) .nil) (.node 0x1cd808052520430602f030cbc .nil .nil))) (.node 0x1cda886535204306029010800 (.node 0x1cda8805252043ce829010603 (.node 0x1cda880525204386029010603 (.node 0x1cda88052520430602f030ca8 .nil .nil) .nil) (.node 0x1cda880525a04306029010603 .nil .nil)) (.node 0x1cda888525204306029010603 (.node 0x1cda886535204306029010ca8 (.node 0x1cda88653520430602901081c .nil .nil) .nil) (.node 0x1d180805252042800060304a8 .nil .nil)))

def q5_70 : BinaryTree ℕ :=
  .node 0x1d180885e72642901060304a8 (.node 0x1d1808052726429010cbc0603 (.node 0x1d180805252043cfc29010603 (.node 0x1d18080525204387c2f0304a8 (.node 0x1d1808052520434e82f03081c .nil .nil) .nil) (.node 0x1d18080525a1c34e829010603 (.node 0x1d18080525a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1d18086535204387c290104a8 (.node 0x1d18080527a7c2901060304a8 (.node 0x1d180805272642f03081c04a8 .nil .nil) .nil) (.node 0x1d180885e520434e829010603 .nil .nil))) (.node 0x1d204c00030602f03081c04a8 (.node 0x1d180b87e52042901060304a8 (.node 0x1d180b0725a1c2901060304a8 (.node 0x1d180b072520429010cbc0603 .nil .nil) .nil) (.node 0x1d204c000306029010cbc0603 .nil .nil)) (.node 0x1d204c18030602901081c0600 (.node 0x1d204c18030602800060304a8 (.node 0x1d204c00034e82901081c0603 .nil .nil) .nil) (.node 0x1d204c180306029010c1c0603 .nil .nil)))

def q5_71 : BinaryTree ℕ :=
  .node 0x1d204c18034e82901081c0603 (.node 0x1d204c18030602f030cbc0603 (.node 0x1d204c18030602f03081c0400 (.node 0x1d204c18030602f03080004a8 (.node 0x1d204c180306029010cbc0603 .nil .nil) .nil) (.node 0x1d204c18030602f030cbc04a8 (.node 0x1d204c18030602f03081c04a8 .nil .nil) .nil)) (.node 0x1d204c18034602901081c0603 (.node 0x1d204c18030602f0329010cbc (.node 0x1d204c18030602f030cbc081c .nil .nil) .nil) (.node 0x1d204c18034e8290108000603 .nil .nil))) (.node 0x1d204c18034e830602f03081c (.node 0x1d204c18034e82f03081c0603 (.node 0x1d204c18034e82f03081c04a8 (.node 0x1d204c18034e829010cbc0603 .nil .nil) .nil) (.node 0x1d204c18034e82f032901081c .nil .nil)) (.node 0x1d204c180387c34e829010603 (.node 0x1d204c180387c30602f0304a8 (.node 0x1d204c18038602901060304a8 .nil .nil) .nil) (.node 0x1d204c1803cfc306029010603 .nil .nil)))

def q5_72 : BinaryTree ℕ :=
  .node 0x1d204c18084a830602f03081c (.node 0x1d204c1805ebc306029010603 (.node 0x1d204c18056ac30602f03081c (.node 0x1d204c180520434e82f03081c (.node 0x1d204c180520430602f030cbc .nil .nil) .nil) (.node 0x1d204c1805a1c34e829010603 (.node 0x1d204c1805a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1d204c180805230602f030cbc (.node 0x1d204c180800034e82f03081c (.node 0x1d204c180800030602f030cbc .nil .nil) .nil) (.node 0x1d204c180805234e82f03081c .nil .nil))) (.node 0x1d204c180885e34e829010603 (.node 0x1d204c180881c30602f0304a8 (.node 0x1d204c180860334e82901081c (.node 0x1d204c1808603306029010cbc .nil .nil) .nil) (.node 0x1d204c180881c34e829010603 .nil .nil)) (.node 0x1d204c180a90134e8081c0603 (.node 0x1d204c180a90130600cbc0603 (.node 0x1d204c1808cbc306029010603 .nil .nil) .nil) (.node 0x1d204c180af033060081c04a8 .nil .nil)))

def q5_73 : BinaryTree ℕ :=
  .node 0x1d204c5a8306029010cbc0603 (.node 0x1d204c1d234e82901081c0603 (.node 0x1d204c180b4e82901081c0603 (.node 0x1d204c180b07229010cbc0603 (.node 0x1d204c180b0602f03081c04a8 .nil .nil) .nil) (.node 0x1d204c1d230602f03081c04a8 (.node 0x1d204c1d2306029010cbc0603 .nil .nil) .nil)) (.node 0x1d204c5a83060290108000603 (.node 0x1d204c58030602901081c0603 (.node 0x1d204c4a830602901081c0603 .nil .nil) .nil) (.node 0x1d204c5a830602901081c0603 .nil .nil))) (.node 0x1d204c5a85a1c306029010603 (.node 0x1d204c5a834e82901081c0603 (.node 0x1d204c5a830602f03081c0603 (.node 0x1d204c5a830602f03081c04a8 .nil .nil) .nil) (.node 0x1d204c5a8387c306029010603 .nil .nil)) (.node 0x1d204c5a8881c306029010603 (.node 0x1d204c5a8865330602901081c (.node 0x1d204c5a8860330602901081c .nil .nil) .nil) (.node 0x1d204c5a8885e306029010603 .nil .nil)))

def q5_74 : BinaryTree ℕ :=
  .node 0x1d214c5a830602901081c0603 (.node 0x1d204c78330602f03081c04a8 (.node 0x1d204c60330602901081c04a8 (.node 0x1d204c5a8b0722901081c0603 (.node 0x1d204c5a8b0602901081c0603 .nil .nil) .nil) (.node 0x1d204c783306029010cbc0603 (.node 0x1d204c78330602901081c0400 .nil .nil) .nil)) (.node 0x1d214c18030602f03081c04a8 (.node 0x1d214c180306029010cbc0603 (.node 0x1d204c78334e82901081c0603 .nil .nil) .nil) (.node 0x1d214c18034e82901081c0603 .nil .nil))) (.node 0x1d256c0005a1c34e829010603 (.node 0x1d256c00056ac30602f03081c (.node 0x1d256c000520434e82f03081c (.node 0x1d256c000520430602f030cbc .nil .nil) .nil) (.node 0x1d256c0005a1c30602f0304a8 .nil .nil)) (.node 0x1d256c180520430602f030c1c (.node 0x1d256c180520430602f030c00 (.node 0x1d256c0005ebc306029010603 .nil .nil) .nil) (.node 0x1d256c180520430602f030ca8 .nil .nil)))

def q5_75 : BinaryTree ℕ :=
  .node 0x1d256c18056ac30602f01081c (.node 0x1d256c18052043ce829010603 (.node 0x1d256c180520434e82f030cbc (.node 0x1d256c180520434e82f030800 (.node 0x1d256c180520434e828000603 .nil .nil) .nil) (.node 0x1d256c1805204387c34e82f03 (.node 0x1d256c180520438602f0304a8 .nil .nil) .nil)) (.node 0x1d256c180560430602f03081c (.node 0x1d256c18052043cfc34e82f03 (.node 0x1d256c18052043cfc30602f03 .nil .nil) .nil) (.node 0x1d256c18056ac306028000603 .nil .nil))) (.node 0x1d256c18056ac387c30602f03 (.node 0x1d256c18056ac34e82f03081c (.node 0x1d256c18056ac30602f030cbc (.node 0x1d256c18056ac30602f030800 .nil .nil) .nil) (.node 0x1d256c18056ac386029010603 .nil .nil)) (.node 0x1d256c1805a1c306029010600 (.node 0x1d256c1805a0434e829010603 (.node 0x1d256c1805a0430602f0304a8 .nil .nil) .nil) (.node 0x1d256c1805a1c30602f030400 .nil .nil)))

def q5_76 : BinaryTree ℕ :=
  .node 0x1d256c1805ebc306029010600 (.node 0x1d256c1805a1c34e830602f03 (.node 0x1d256c1805a1c34e82f030603 (.node 0x1d256c1805a1c34e82f0304a8 (.node 0x1d256c1805a1c346029010603 .nil .nil) .nil) (.node 0x1d256c1805a1c34e82f032901 (.node 0x1d256c1805a1c34e82f03081c .nil .nil) .nil)) (.node 0x1d256c1805e1c306029010603 (.node 0x1d256c1805a1c56ac30602f03 (.node 0x1d256c1805a1c520434e82f03 .nil .nil) .nil) (.node 0x1d256c1805eac306029010603 .nil .nil))) (.node 0x1d256c1805ebc30602f030cbc (.node 0x1d256c1805ebc30602f030603 (.node 0x1d256c1805ebc30602f0304a8 (.node 0x1d256c1805ebc306029010603 .nil .nil) .nil) (.node 0x1d256c1805ebc30602f03081c .nil .nil)) (.node 0x1d256c1805ebc520430602f03 (.node 0x1d256c1805ebc34e829010603 (.node 0x1d256c1805ebc30602f032901 .nil .nil) .nil) (.node 0x1d256c1805ebc56ac30602f03 .nil .nil)))

def q5_77 : BinaryTree ℕ :=
  .node 0x1d256c5a85204306028000603 (.node 0x1d256c18080525a1c34e82f03 (.node 0x1d256c1807b0534e808000603 (.node 0x1d256c1807b0530602f030cbc (.node 0x1d256c1807b0530600ca80603 .nil .nil) .nil) (.node 0x1d256c1807b053860060304a8 (.node 0x1d256c1807b0534e82f03081c .nil .nil) .nil)) (.node 0x1d256c4a85a1c306029010603 (.node 0x1d256c4a8520430602f03081c (.node 0x1d256c18080525ebc30602f03 .nil .nil) .nil) (.node 0x1d256c5805a1c306029010603 .nil .nil))) (.node 0x1d256c5a85a04306029010603 (.node 0x1d256c5a85204386029010603 (.node 0x1d256c5a8520434e82f03081c (.node 0x1d256c5a8520430602f030cbc .nil .nil) .nil) (.node 0x1d256c5a856ac30602f03081c .nil .nil)) (.node 0x1d256c5a85a1c34e829010603 (.node 0x1d256c5a85a1c30602f030603 (.node 0x1d256c5a85a1c30602f0304a8 .nil .nil) .nil) (.node 0x1d256c5a85ebc306029010603 .nil .nil)))

def q5_78 : BinaryTree ℕ :=
  .node 0x1d384c60330602901081c04a8 (.node 0x1d384c000306029010cbc0603 (.node 0x1d384865370602901081c04a8 (.node 0x1d3848052706029010cbc0603 (.node 0x1d38480524603306029010cbc .nil .nil) .nil) (.node 0x1d384b07246032901081c04a8 (.node 0x1d384b072400029010cbc0603 .nil .nil) .nil)) (.node 0x1d384c5a886535a1c30602901 (.node 0x1d384c18080525a1c34e82f03 (.node 0x1d384c052306029010cbc0603 .nil .nil) .nil) (.node 0x1d384c5a8b0725a1c29010603 .nil .nil))) (.node 0x1d5a88653520430602901081c (.node 0x1d384d256c18034e82f03081c (.node 0x1d384d256c18030602f030cbc (.node 0x1d384c65330602901081c04a8 .nil .nil) .nil) (.node 0x1d5a880525204387c29010603 .nil .nil)) (.node 0x1d604c5a830602901081c0603 (.node 0x1d604c180865330602901081c (.node 0x1d604c18030602901081c0603 .nil .nil) .nil) (.node 0x1d604c5a8865330602901081c .nil .nil)))

def q5_79 : BinaryTree ℕ :=
  .node 0x1d7acc18086535a1c30602901 (.node 0x1d657c1805a1c34e829010603 (.node 0x1d657c180520434e82f03081c (.node 0x1d657c180520430602f030cbc (.node 0x1d656c1805e1c306029010603 .nil .nil) .nil) (.node 0x1d657c1805a1c30602f0304a8 (.node 0x1d657c18056ac30602f03081c .nil .nil) .nil)) (.node 0x1d657c5a85a1c306029010603 (.node 0x1d657c5a8520430602f03081c (.node 0x1d657c1805ebc306029010603 .nil .nil) .nil) (.node 0x1d6acd204c18030602f03081c .nil .nil))) (.node 0x1da1cc18030602901060304a8 (.node 0x1da1cc00030602901060304a8 (.node 0x1da04c18030602901060304a8 (.node 0x1d7acc180b0725a1c29010603 .nil .nil) .nil) (.node 0x1da1cc1803060290106030400 .nil .nil)) (.node 0x1da1cc18030602f03081c04a8 (.node 0x1da1cc18030602f03060304a8 (.node 0x1da1cc180306029010cbc0603 .nil .nil) .nil) (.node 0x1da1cc18030602f03290104a8 .nil .nil)))

def q5_80 : BinaryTree ℕ :=
  .node 0x1da1cc1808cbc306029010603 (.node 0x1da1cc180800030602f0304a8 (.node 0x1da1cc18056ac306029010603 (.node 0x1da1cc180520434e829010603 (.node 0x1da1cc180520430602f0304a8 .nil .nil) .nil) (.node 0x1da1cc1805ebc306029010603 (.node 0x1da1cc1805a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1da1cc18086033060290104a8 (.node 0x1da1cc18084a8306029010603 (.node 0x1da1cc180805230602f0304a8 .nil .nil) .nil) (.node 0x1da1cc180881c30602f0304a8 .nil .nil))) (.node 0x1da1cd204c18030602f0304a8 (.node 0x1da1cc5a8c180306029010603 (.node 0x1da1cc180b0602901060304a8 (.node 0x1da1cc180a9013060060304a8 .nil .nil) .nil) (.node 0x1da1cc78330602901060304a8 .nil .nil)) (.node 0x1da1cd6acc180306029010603 (.node 0x1da1cd204c5a8306029010603 (.node 0x1da1cd204c18034e829010603 .nil .nil) .nil) (.node 0x1da56c180520434e829010603 .nil .nil)))

def q5_81 : BinaryTree ℕ :=
  .node 0x1da5ec180520430602f030cbc (.node 0x1da5ec000520434e829010603 (.node 0x1da56c1805eac306029010603 (.node 0x1da56c1805a0434e829010603 (.node 0x1da56c1805a0430602f0304a8 .nil .nil) .nil) (.node 0x1da56c5a85a04306029010603 (.node 0x1da56c5a85204306029010603 .nil .nil) .nil)) (.node 0x1da5ec0005ebc306029010603 (.node 0x1da5ec0005a1c30602f0304a8 (.node 0x1da5ec00056ac306029010603 .nil .nil) .nil) (.node 0x1da5ec1805204306029010600 .nil .nil))) (.node 0x1da5ec1805604306029010603 (.node 0x1da5ec180520434e82f03081c (.node 0x1da5ec180520434e829010603 (.node 0x1da5ec1805204346029010603 .nil .nil) .nil) (.node 0x1da5ec180520434e82f032901 .nil .nil)) (.node 0x1da5ec18056ac30602f03081c (.node 0x1da5ec18056ac306029010603 (.node 0x1da5ec18056ac306029010600 .nil .nil) .nil) (.node 0x1da5ec18056ac30602f032901 .nil .nil)))

def q5_82 : BinaryTree ℕ :=
  .node 0x1da5ec1805ebc30602f0304a8 (.node 0x1da5ec1805a1c520434e82f03 (.node 0x1da5ec1805a1c30602f030cbc (.node 0x1da5ec1805a1c30602f0304a8 (.node 0x1da5ec1805a1c30602f030400 .nil .nil) .nil) (.node 0x1da5ec1805a1c34e830602f03 (.node 0x1da5ec1805a1c346029010603 .nil .nil) .nil)) (.node 0x1da5ec1805ebc306029010600 (.node 0x1da5ec1805e1c306029010603 (.node 0x1da5ec1805a1c56ac30602f03 .nil .nil) .nil) (.node 0x1da5ec1805ebc306029010603 .nil .nil))) (.node 0x1da5ec1805ebc5a1c30602f03 (.node 0x1da5ec1805ebc30602f032901 (.node 0x1da5ec1805ebc30602f03081c (.node 0x1da5ec1805ebc30602f030603 .nil .nil) .nil) (.node 0x1da5ec1805ebc520430602f03 .nil .nil)) (.node 0x1da5ec1807b1d30602f0304a8 (.node 0x1da5ec1807b0534e829010603 (.node 0x1da5ec1807b0530602f0304a8 .nil .nil) .nil) (.node 0x1da5ec18080525ebc30602f03 .nil .nil)))

def q5_83 : BinaryTree ℕ :=
  .node 0x1de5ec1805e1c306029010603 (.node 0x1da5ed384c18034e829010603 (.node 0x1da5ec5805a1c306029010603 (.node 0x1da5ec5805204306029010603 (.node 0x1da5ec180b07256ac29010603 .nil .nil) .nil) (.node 0x1da5ec5a8b072520429010603 (.node 0x1da5ec5a88653520430602901 .nil .nil) .nil)) (.node 0x1db9cda5ec18030602f0304a8 (.node 0x1da5ed7acc180306029010603 (.node 0x1da5ed384c5a8306029010603 .nil .nil) .nil) (.node 0x1de5ec1805604306029010603 .nil .nil))) (.node 0x1dfbcda5ec180306029010603 (.node 0x1debcd204c180306029010603 (.node 0x1de5fc1805ebc306029010603 (.node 0x1de5fc1805a1c30602f0304a8 .nil .nil) .nil) (.node 0x1debcda1cc180306029010603 .nil .nil)) (.node 0x1e18080525a1c30602f0304a8 (.node 0x1e1808052520434e82f03081c (.node 0x1e1808052520430602f030cbc .nil .nil) .nil) (.node 0x1e180865352043060080004a8 .nil .nil)))

def q5_84 : BinaryTree ℕ :=
  .node 0x1e901c000520430600cbc0603 (.node 0x1e9018052520430600cbc0603 (.node 0x1e180b07252042f03081c04a8 (.node 0x1e180b072520429010cbc0603 (.node 0x1e180b07252040800060304a8 .nil .nil) .nil) (.node 0x1e5a88653520430602901081c (.node 0x1e5808052520434e82f03081c .nil .nil) .nil)) (.node 0x1e901885e52043060060304a8 (.node 0x1e90180525a1c3060060304a8 (.node 0x1e9018052520434e8081c0603 .nil .nil) .nil) (.node 0x1e901b0725204081c060304a8 .nil .nil))) (.node 0x1e901d2043060081c060304a8 (.node 0x1e901c4a852043060081c0603 (.node 0x1e901c0005a1c3060060304a8 (.node 0x1e901c000520434e8081c0603 .nil .nil) .nil) (.node 0x1e901c81c52043060060304a8 .nil .nil)) (.node 0x1e901d25656ac3060081c0603 (.node 0x1e901d256520434e8081c0603 (.node 0x1e901d256520430600cbc0603 .nil .nil) .nil) (.node 0x1e901d2565a1c3060060304a8 .nil .nil)))

def q5_85 : BinaryTree ℕ :=
  .node 0x1e980885e52043060060304a8 (.node 0x1e98080525a1c3060060304a8 (.node 0x1e9808052520434e828000603 (.node 0x1e9808052520430602e0304a8 (.node 0x1e901da5e5a1c3060060304a8 .nil .nil) .nil) (.node 0x1e98080525204387c34e80603 (.node 0x1e980805252043860060304a8 .nil .nil) .nil)) (.node 0x1e980865352043060280004a8 (.node 0x1e980865352043060081c04a8 (.node 0x1e98080527a043060060304a8 .nil .nil) .nil) (.node 0x1e98086535204387c306004a8 .nil .nil))) (.node 0x1e980b87e52043060060304a8 (.node 0x1e980b07252042800060304a8 (.node 0x1e980b0725204081c060304a8 (.node 0x1e980a85252043060060304a8 .nil .nil) .nil) (.node 0x1e980b0725204387c060304a8 .nil .nil)) (.node 0x1e9818000520430600c1c0603 (.node 0x1e981800052043060081c0600 (.node 0x1e980b87eb0725204060304a8 .nil .nil) .nil) (.node 0x1e9818000520430602f030cbc .nil .nil)))

def q5_86 : BinaryTree ℕ :=
  .node 0x1e98180005a1c56ac30600603 (.node 0x1e98180005a1c306006030400 (.node 0x1e98180005204387c34e80603 (.node 0x1e981800052043860060304a8 (.node 0x1e9818000520434e82f03081c .nil .nil) .nil) (.node 0x1e98180005a043060060304a8 (.node 0x1e981800056043060081c0603 .nil .nil) .nil)) (.node 0x1e98180005a1c30602f0304a8 (.node 0x1e98180005a1c30600cbc0603 (.node 0x1e98180005a1c3060060304a8 .nil .nil) .nil) (.node 0x1e98180005a1c34e830600603 .nil .nil))) (.node 0x1e98180525204306008000600 (.node 0x1e98180105a1c3060060304a8 (.node 0x1e98180025a1c3060060304a8 (.node 0x1e98180005ebc5a1c30600603 .nil .nil) .nil) (.node 0x1e98180405a1c3060060304a8 .nil .nil)) (.node 0x1e9818052520430600c1c0603 (.node 0x1e9818052520430600c000603 (.node 0x1e981805252043060081c0600 .nil .nil) .nil) (.node 0x1e9818052520430600c3c0603 .nil .nil)))

def q5_87 : BinaryTree ℕ :=
  .node 0x1e9818052520434602f03081c (.node 0x1e9818052520430602f030ca8 (.node 0x1e9818052520430600e1c0603 (.node 0x1e9818052520430600e1c0600 (.node 0x1e9818052520430600e030cbc .nil .nil) .nil) (.node 0x1e9818052520430602f030c1c (.node 0x1e9818052520430602f030c00 .nil .nil) .nil)) (.node 0x1e981805252043460081c0603 (.node 0x1e98180525204346008000603 (.node 0x1e981805252043260081c0400 .nil .nil) .nil) (.node 0x1e9818052520434600c1c0603 .nil .nil))) (.node 0x1e9818052520434e82f030800 (.node 0x1e9818052520434e828000603 (.node 0x1e9818052520434e82603081c (.node 0x1e981805252043468081c0603 .nil .nil) .nil) (.node 0x1e9818052520434e8281c0603 .nil .nil)) (.node 0x1e981805252043660081c0603 (.node 0x1e981805252043660081c0600 (.node 0x1e9818052520434e82f030cbc .nil .nil) .nil) (.node 0x1e98180525204366330600c1c .nil .nil)))

def q5_88 : BinaryTree ℕ :=
  .node 0x1e98180525204387c30600600 (.node 0x1e98180525204386034e80603 (.node 0x1e9818052520438600cbc0603 (.node 0x1e9818052520438600ca80603 (.node 0x1e981805252043860060304a8 .nil .nil) .nil) (.node 0x1e9818052520438602f0304a8 (.node 0x1e9818052520438600e0304a8 .nil .nil) .nil)) (.node 0x1e98180525204387c14a80603 (.node 0x1e981805252043870060304a8 (.node 0x1e981805252043868060304a8 .nil .nil) .nil) (.node 0x1e98180525204387c160304a8 .nil .nil))) (.node 0x1e981805252043c7c34600603 (.node 0x1e98180525204387c36630400 (.node 0x1e98180525204387c34e82f03 (.node 0x1e98180525204387c34600603 .nil .nil) .nil) (.node 0x1e981805252043c7c30600603 .nil .nil)) (.node 0x1e981805252043cfc30602f03 (.node 0x1e981805252043ce838600603 (.node 0x1e981805252043ce829010603 .nil .nil) .nil) (.node 0x1e981805252043cfc34e82f03 .nil .nil)))

def q5_89 : BinaryTree ℕ :=
  .node 0x1e981805256ac520438600603 (.node 0x1e9818052560430602f03081c (.node 0x1e981805256043060081c0603 (.node 0x1e981805256043060081c0600 (.node 0x1e98180525604306008000603 .nil .nil) .nil) (.node 0x1e9818052560430600c1c0603 (.node 0x1e981805256043060081c06ab .nil .nil) .nil)) (.node 0x1e98180525604387c30600603 (.node 0x1e9818052560436633060081c (.node 0x1e981805256043460081c0603 .nil .nil) .nil) (.node 0x1e9818052560c3060081c0603 .nil .nil))) (.node 0x1e98180525a0430600e0304a8 (.node 0x1e98180525a0430600ca80603 (.node 0x1e98180525a043060060304a8 (.node 0x1e98180525a04306006030400 .nil .nil) .nil) (.node 0x1e98180525a0430600cbc0603 .nil .nil)) (.node 0x1e98180525a0434e830600603 (.node 0x1e98180525a0434e829010603 (.node 0x1e98180525a0430602f0304a8 .nil .nil) .nil) (.node 0x1e98180525a043860060304a8 .nil .nil)))

def q5_90 : BinaryTree ℕ :=
  .node 0x1e98180525a1c3060060304ac (.node 0x1e98180525a1c306006030400 (.node 0x1e98180525a1c3000060304a8 (.node 0x1e98180525a143060060304a8 (.node 0x1e98180525a0c3060060304a8 .nil .nil) .nil) (.node 0x1e98180525a1c3060060004a8 (.node 0x1e98180525a1c306004000200 .nil .nil) .nil)) (.node 0x1e98180525a1c306006030480 (.node 0x1e98180525a1c306006030420 (.node 0x1e98180525a1c306006030408 .nil .nil) .nil) (.node 0x1e98180525a1c3060060304a8 .nil .nil))) (.node 0x1e98180525a1c3060064304a8 (.node 0x1e98180525a1c3060060305a8 (.node 0x1e98180525a1c3060060304e8 (.node 0x1e98180525a1c3060060304b8 .nil .nil) .nil) (.node 0x1e98180525a1c306006030600 .nil .nil)) (.node 0x1e98180525a1c3060081c0600 (.node 0x1e98180525a1c3060070304a8 (.node 0x1e98180525a1c306006a80603 .nil .nil) .nil) (.node 0x1e98180525a1c30600c1c0603 .nil .nil)))

def q5_91 : BinaryTree ℕ :=
  .node 0x1e98180525a1c346006030400 (.node 0x1e98180525a1c306029010600 (.node 0x1e98180525a1c3060160304a8 (.node 0x1e98180525a1c306014a80603 (.node 0x1e98180525a1c30600e0304a8 .nil .nil) .nil) (.node 0x1e98180525a1c3060260304a8 (.node 0x1e98180525a1c306024a80603 .nil .nil) .nil)) (.node 0x1e98180525a1c3062060304a8 (.node 0x1e98180525a1c30602f030cbc (.node 0x1e98180525a1c30602f030400 .nil .nil) .nil) (.node 0x1e98180525a1c3260060304a8 .nil .nil))) (.node 0x1e98180525a1c34e830602f03 (.node 0x1e98180525a1c346029010603 (.node 0x1e98180525a1c3460081c0603 (.node 0x1e98180525a1c3460060304a8 .nil .nil) .nil) (.node 0x1e98180525a1c346030600603 .nil .nil)) (.node 0x1e98180525a1c3860060304a8 (.node 0x1e98180525a1c366334e80603 (.node 0x1e98180525a1c366330600400 .nil .nil) .nil) (.node 0x1e98180525a1c396134e80603 .nil .nil)))

def q5_92 : BinaryTree ℕ :=
  .node 0x1e98180525e1c306006030400 (.node 0x1e98180525a1c520434600603 (.node 0x1e98180525a1c4ca830600603 (.node 0x1e98180525a1c4603306004a8 (.node 0x1e98180525a1c44a830600603 .nil .nil) .nil) (.node 0x1e98180525a1c520430600600 (.node 0x1e98180525a1c4e03306004a8 .nil .nil) .nil)) (.node 0x1e98180525a1c56ac30600600 (.node 0x1e98180525a1c560430600603 (.node 0x1e98180525a1c520434e82f03 .nil .nil) .nil) (.node 0x1e98180525a1c56ac30602f03 .nil .nil))) (.node 0x1e98180525e1c520430600603 (.node 0x1e98180525e1c30600c1c0603 (.node 0x1e98180525e1c3060081c0603 (.node 0x1e98180525e1c3060060304a8 .nil .nil) .nil) (.node 0x1e98180525e1c306029010603 .nil .nil)) (.node 0x1e98180525eac5a0430600603 (.node 0x1e98180525e1c5a1c30600603 (.node 0x1e98180525e1c560430600603 .nil .nil) .nil) (.node 0x1e98180525ebc520430602f03 .nil .nil)))

def q5_93 : BinaryTree ℕ :=
  .node 0x1e98180527a043060060304a8 (.node 0x1e981805272641603081c04a8 (.node 0x1e98180525ebc5e1f30600603 (.node 0x1e98180525ebc5a1c30602f03 (.node 0x1e98180525ebc5a1c30600603 .nil .nil) .nil) (.node 0x1e9818052720434e8081c0603 (.node 0x1e981805270605a1c060304a8 .nil .nil) .nil)) (.node 0x1e981805278605204060304a8 (.node 0x1e981805276ec5a1c30600603 (.node 0x1e981805272645a1c34e80603 .nil .nil) .nil) (.node 0x1e981805278605a1c060304a8 .nil .nil))) (.node 0x1e98180527b055ebc30600603 (.node 0x1e98180527a7c520434e80603 (.node 0x1e98180527a7c1000060304a8 (.node 0x1e98180527a1c3060060304a8 .nil .nil) .nil) (.node 0x1e98180527b055a1c34e80603 .nil .nil)) (.node 0x1e98180565a1c3060060304a8 (.node 0x1e98180527efc5a1c30600603 (.node 0x1e98180527b1d5ebc30600603 .nil .nil) .nil) (.node 0x1e981805a5a1c3060060304a8 .nil .nil)))

def q5_94 : BinaryTree ℕ :=
  .node 0x1e981860380005a1c306004a8 (.node 0x1e981845256043060081c0603 (.node 0x1e981840052043060081c0603 (.node 0x1e98182525a1c3060060304a8 (.node 0x1e981825252043060081c0400 .nil .nil) .nil) (.node 0x1e981845252043460081c0603 (.node 0x1e9818452520430600c1c0603 .nil .nil) .nil)) (.node 0x1e98184a880005a1c30600603 (.node 0x1e98184525a1c3060060304a8 (.node 0x1e98184525a1c306006030400 .nil .nil) .nil) (.node 0x1e98184a880525a1c30600603 .nil .nil))) (.node 0x1e981865256ac52043060081c (.node 0x1e981865252043060081c04a8 (.node 0x1e981860384a852043060081c (.node 0x1e981860380525a1c306004a8 .nil .nil) .nil) (.node 0x1e981865252043060081c0600 .nil .nil)) (.node 0x1e981865380525a04306004a8 (.node 0x1e9818653805256043060081c (.node 0x1e981865380525204386004a8 .nil .nil) .nil) (.node 0x1e981865380525a1c56ac3060 .nil .nil)))

def q5_95 : BinaryTree ℕ :=
  .node 0x1e981880086535204306004a8 (.node 0x1e9818800520430602f0304a8 (.node 0x1e981880052043060060304a8 (.node 0x1e98188005204306006030400 (.node 0x1e981865384a852043060081c .nil .nil) .nil) (.node 0x1e9818800520430600cbc0603 .nil .nil)) (.node 0x1e981880056ac520430600603 (.node 0x1e9818800520434e830600603 (.node 0x1e9818800520434e829010603 .nil .nil) .nil) (.node 0x1e98188005a1c3060060304a8 .nil .nil))) (.node 0x1e981881c52043060060304a8 (.node 0x1e981880852043060060304a8 (.node 0x1e981880452043060060304a8 (.node 0x1e981880252043060060304a8 .nil .nil) .nil) (.node 0x1e981881c5204306006030400 .nil .nil)) (.node 0x1e981881c520434e829010603 (.node 0x1e981881c520430602f0304a8 (.node 0x1e981881c520430600cbc0603 .nil .nil) .nil) (.node 0x1e981881c520434e830600603 .nil .nil)))

def q5_96 : BinaryTree ℕ :=
  .node 0x1e9818852520430600e0304a8 (.node 0x1e981884052043060060304a8 (.node 0x1e981881c86035204306004a8 (.node 0x1e981881c84a8520430600603 (.node 0x1e981881c5a1c3060060304a8 .nil .nil) .nil) (.node 0x1e981881e52043060060304a8 (.node 0x1e981881c86535204306004a8 .nil .nil) .nil)) (.node 0x1e9818852520430600ca80603 (.node 0x1e981885252043060060304a8 (.node 0x1e98188525204306006030400 .nil .nil) .nil) (.node 0x1e9818852520430600cbc0603 .nil .nil))) (.node 0x1e981885256ac520430600603 (.node 0x1e9818852520434e830600603 (.node 0x1e9818852520434e829010603 (.node 0x1e9818852520430602f0304a8 .nil .nil) .nil) (.node 0x1e981885252043860060304a8 .nil .nil)) (.node 0x1e981885286535204306004a8 (.node 0x1e98188525a1c3060060304a8 (.node 0x1e98188525a043060060304a8 .nil .nil) .nil) (.node 0x1e981885652043060060304a8 .nil .nil)))

def q5_97 : BinaryTree ℕ :=
  .node 0x1e981885e52043060060304b8 (.node 0x1e981885e5204306006030408 (.node 0x1e981885e5204306004000200 (.node 0x1e981885e52043000060304a8 (.node 0x1e981885c52043060060304a8 .nil .nil) .nil) (.node 0x1e981885e5204306006030400 (.node 0x1e981885e52043060060004a8 .nil .nil) .nil)) (.node 0x1e981885e52043060060304a8 (.node 0x1e981885e5204306006030480 (.node 0x1e981885e5204306006030420 .nil .nil) .nil) (.node 0x1e981885e52043060060304ac .nil .nil))) (.node 0x1e981885e52043060064304a8 (.node 0x1e981885e5204306006030600 (.node 0x1e981885e52043060060305a8 (.node 0x1e981885e52043060060304e8 .nil .nil) .nil) (.node 0x1e981885e52043060061304a8 .nil .nil)) (.node 0x1e981885e52043060070304a8 (.node 0x1e981885e5204306006ab0400 (.node 0x1e981885e5204306006a80603 .nil .nil) .nil) (.node 0x1e981885e52043060081c0600 .nil .nil)))

def q5_98 : BinaryTree ℕ :=
  .node 0x1e981885e52043068060304a8 (.node 0x1e981885e52043060260304a8 (.node 0x1e981885e5204306014a80603 (.node 0x1e981885e520430600e0304a8 (.node 0x1e981885e520430600ca80603 .nil .nil) .nil) (.node 0x1e981885e5204306024a80603 (.node 0x1e981885e52043060160304a8 .nil .nil) .nil)) (.node 0x1e981885e520430602f030cbc (.node 0x1e981885e520430602f030400 (.node 0x1e981885e5204306029010600 .nil .nil) .nil) (.node 0x1e981885e52043062060304a8 .nil .nil))) (.node 0x1e981885e52043460081c0603 (.node 0x1e981885e5204346006030400 (.node 0x1e981885e52043260060304a8 (.node 0x1e981885e52043070060304a8 .nil .nil) .nil) (.node 0x1e981885e52043460060304a8 .nil .nil)) (.node 0x1e981885e520434e820000603 (.node 0x1e981885e5204346030600603 (.node 0x1e981885e5204346029010603 .nil .nil) .nil) (.node 0x1e981885e520434e8291d0603 .nil .nil)))

def q5_99 : BinaryTree ℕ :=
  .node 0x1e981885e520444a830600603 (.node 0x1e981885e5204366334e80603 (.node 0x1e981885e520434e82f032901 (.node 0x1e981885e520434e82f03081c (.node 0x1e981885e520434e82f030603 .nil .nil) .nil) (.node 0x1e981885e5204366330600400 (.node 0x1e981885e520434e830602f03 .nil .nil) .nil)) (.node 0x1e981885e5204396134e80603 (.node 0x1e981885e5204387c34e80603 (.node 0x1e981885e52043860060304a8 .nil .nil) .nil) (.node 0x1e981885e52043cfc30600603 .nil .nil))) (.node 0x1e981885e56043060060304a8 (.node 0x1e981885e52143060060304a8 (.node 0x1e981885e520c3060060304a8 (.node 0x1e981885e52044603306004a8 .nil .nil) .nil) (.node 0x1e981885e5604306006030400 .nil .nil)) (.node 0x1e981885e5604520430600603 (.node 0x1e981885e5604306029010603 (.node 0x1e981885e56043060081c0603 .nil .nil) .nil) (.node 0x1e981885e56ac520430600600 .nil .nil)))

def q5_100 : BinaryTree ℕ :=
  .node 0x1e981885e72043060060304a8 (.node 0x1e981885e5a1c34e830600603 (.node 0x1e981885e5a1c306006030400 (.node 0x1e981885e5a043060060304a8 (.node 0x1e981885e56ac560730600603 .nil .nil) .nil) (.node 0x1e981885e5a1c30602f0304a8 (.node 0x1e981885e5a1c30600cbc0603 .nil .nil) .nil)) (.node 0x1e981885e5ebc5a1c30600603 (.node 0x1e981885e5ebc520430600603 (.node 0x1e981885e5a1c56ac30600603 .nil .nil) .nil) (.node 0x1e981885e70605204060304a8 .nil .nil))) (.node 0x1e981885e7b0556ac30600603 (.node 0x1e981885e76ec520430600603 (.node 0x1e981885e7264520434e80603 (.node 0x1e981885e72641000060304a8 .nil .nil) .nil) (.node 0x1e981885e7b05520434e80603 .nil .nil)) (.node 0x1e981885e8052520434e82f03 (.node 0x1e981885e8052520434600603 (.node 0x1e981885e8052520430600600 .nil .nil) .nil) (.node 0x1e981885e8052560430600603 .nil .nil)))

def q5_101 : BinaryTree ℕ :=
  .node 0x1e9818cbc881c520430600603 (.node 0x1e9818c5e5204306006030400 (.node 0x1e981885e865356ac52043060 (.node 0x1e981885e8653520430600400 (.node 0x1e981885e86035204306004a8 .nil .nil) .nil) (.node 0x1e9818a5e52043060060304a8 (.node 0x1e981887e52043060060304a8 .nil .nil) .nil)) (.node 0x1e9818ca88800520430600603 (.node 0x1e9818c5e520430600c1c0603 (.node 0x1e9818c5e52043060060304a8 .nil .nil) .nil) (.node 0x1e9818ca8885e520430600603 .nil .nil))) (.node 0x1e98190525a1c3060060304a8 (.node 0x1e9818e5388525204306004a8 (.node 0x1e9818e03885e5204306004a8 (.node 0x1e9818e0388005204306004a8 .nil .nil) .nil) (.node 0x1e98190525204387c060304a8 .nil .nil)) (.node 0x1e981a0005a1c3060060304a8 (.node 0x1e981a000520434e8081c0603 (.node 0x1e981985e52043060060304a8 .nil .nil) .nil) (.node 0x1e981a052520434e8081c0603 .nil .nil)))

def q5_102 : BinaryTree ℕ :=
  .node 0x1e981b0605204081c06030400 (.node 0x1e981a95f885e520434e80603 (.node 0x1e981a85252043060060304a8 (.node 0x1e981a81c52043060060304a8 (.node 0x1e981a80052043060060304a8 .nil .nil) .nil) (.node 0x1e981a953885e520434e80603 (.node 0x1e981a85e52043060060304a8 .nil .nil) .nil)) (.node 0x1e981b0525204081c060304a8 (.node 0x1e981b0005204081c060304a8 (.node 0x1e981af53885e5204306004a8 .nil .nil) .nil) (.node 0x1e981b06052040800060304a8 .nil .nil))) (.node 0x1e981b060520434e8081c0603 (.node 0x1e981b060520429010cbc0603 (.node 0x1e981b06052040cbc081c0603 (.node 0x1e981b0605204081c060304a8 .nil .nil) .nil) (.node 0x1e981b06052042f03081c04a8 .nil .nil)) (.node 0x1e981b0605a1c081c060304a8 (.node 0x1e981b06056ac5204081c0603 (.node 0x1e981b0605204387c060304a8 .nil .nil) .nil) (.node 0x1e981b0605a1c2901060304a8 .nil .nil)))

def q5_103 : BinaryTree ℕ :=
  .node 0x1e981b0725204080006030400 (.node 0x1e981b06086535204081c04a8 (.node 0x1e981b06080525a1c060304a8 (.node 0x1e981b06080005a1c060304a8 (.node 0x1e981b0605a1c5204060304a8 .nil .nil) .nil) (.node 0x1e981b06086035204081c04a8 (.node 0x1e981b06084a85204081c0603 .nil .nil) .nil)) (.node 0x1e981b0625204081c060304a8 (.node 0x1e981b060885e5204060304a8 (.node 0x1e981b060881c5204060304a8 .nil .nil) .nil) (.node 0x1e981b0705204081c060304a8 .nil .nil))) (.node 0x1e981b0725204081c04000200 (.node 0x1e981b07252040808060304a8 (.node 0x1e981b07252040804060304a8 (.node 0x1e981b07252040800060304a8 .nil .nil) .nil) (.node 0x1e981b07252040810060304a8 .nil .nil)) (.node 0x1e981b0725204081c06030408 (.node 0x1e981b0725204081c06030400 (.node 0x1e981b0725204081c060004a8 .nil .nil) .nil) (.node 0x1e981b0725204081c06030420 .nil .nil)))

def q5_104 : BinaryTree ℕ :=
  .node 0x1e981b0725204081c070304a8 (.node 0x1e981b0725204081c06030600 (.node 0x1e981b0725204081c060304b8 (.node 0x1e981b0725204081c060304ac (.node 0x1e981b0725204081c060304a8 .nil .nil) .nil) (.node 0x1e981b0725204081c060305a8 (.node 0x1e981b0725204081c060304e8 .nil .nil) .nil)) (.node 0x1e981b0725204081c06a80603 (.node 0x1e981b0725204081c064304a8 (.node 0x1e981b0725204081c061304a8 .nil .nil) .nil) (.node 0x1e981b0725204081c06ab0400 .nil .nil))) (.node 0x1e981b07252040c1c06030400 (.node 0x1e981b0725204085c060304a8 (.node 0x1e981b0725204083c060304a8 (.node 0x1e981b0725204081e060304a8 .nil .nil) .nil) (.node 0x1e981b07252040a1c060304a8 .nil .nil)) (.node 0x1e981b07252040ca808000603 (.node 0x1e981b07252040c1c081c0603 (.node 0x1e981b07252040c1c060304a8 .nil .nil) .nil) (.node 0x1e981b07252040ca8081c0603 .nil .nil)))

def q5_105 : BinaryTree ℕ :=
  .node 0x1e981b07252042901081c0600 (.node 0x1e981b0725204181c060304a8 (.node 0x1e981b07252040e1f0cbc0603 (.node 0x1e981b07252040e03081c04a8 (.node 0x1e981b07252040e03080004a8 .nil .nil) .nil) (.node 0x1e981b07252041603081c04a8 (.node 0x1e981b072520414a8081c0603 .nil .nil) .nil)) (.node 0x1e981b07252042800060304a8 (.node 0x1e981b07252042603081c04a8 (.node 0x1e981b072520424a8081c0603 .nil .nil) .nil) (.node 0x1e981b0725204281c060304a8 .nil .nil))) (.node 0x1e981b07252042f03081c0400 (.node 0x1e981b0725204291d0cbc0603 (.node 0x1e981b072520429010ca80603 (.node 0x1e981b072520429010c1c0603 .nil .nil) .nil) (.node 0x1e981b07252042f03080004a8 .nil .nil)) (.node 0x1e981b07252042f030cbc081c (.node 0x1e981b07252042f030cbc0603 (.node 0x1e981b07252042f030cbc04a8 .nil .nil) .nil) (.node 0x1e981b07252042f0329010cbc .nil .nil)))

def q5_106 : BinaryTree ℕ :=
  .node 0x1e981b0725204387c34e80603 (.node 0x1e981b07252043663081c0400 (.node 0x1e981b07252043460081c0603 (.node 0x1e981b072520430602f030cbc (.node 0x1e981b072520430600c1c0603 .nil .nil) .nil) (.node 0x1e981b072520434e82f03081c (.node 0x1e981b072520434e808000603 .nil .nil) .nil)) (.node 0x1e981b0725204387c0cbc0603 (.node 0x1e981b0725204387c06030400 (.node 0x1e981b07252043860060304a8 .nil .nil) .nil) (.node 0x1e981b0725204387c2f0304a8 .nil .nil))) (.node 0x1e981b072520444a8081c0603 (.node 0x1e981b07252043cfc29010603 (.node 0x1e981b07252043cfc081c0603 (.node 0x1e981b072520439610cbc0603 .nil .nil) .nil) (.node 0x1e981b07252043cfc387c0603 .nil .nil)) (.node 0x1e981b0725204481c060304a8 (.node 0x1e981b07252044800060304a8 (.node 0x1e981b07252044603081c04a8 .nil .nil) .nil) (.node 0x1e981b072520c081c060304a8 .nil .nil)))

def q5_107 : BinaryTree ℕ :=
  .node 0x1e981b0725a04081c060304a8 (.node 0x1e981b07256ac5204081c0600 (.node 0x1e981b07256043060081c0603 (.node 0x1e981b07256042901081c0603 (.node 0x1e981b0725604081c060304a8 .nil .nil) .nil) (.node 0x1e981b07256ac520408000603 (.node 0x1e981b07256045204081c0603 .nil .nil) .nil)) (.node 0x1e981b07256ac5607081c0603 (.node 0x1e981b07256ac5204387c0603 (.node 0x1e981b07256ac52042f03081c .nil .nil) .nil) (.node 0x1e981b0725a040800060304a8 .nil .nil))) (.node 0x1e981b0725a1c306006030400 (.node 0x1e981b0725a045204060304a8 (.node 0x1e981b0725a043060060304a8 (.node 0x1e981b0725a042901060304a8 .nil .nil) .nil) (.node 0x1e981b0725a1c1000060304a8 .nil .nil)) (.node 0x1e981b0725a1c34e8060304a8 (.node 0x1e981b0725a1c30602f0304a8 (.node 0x1e981b0725a1c30600cbc0603 .nil .nil) .nil) (.node 0x1e981b0725a1c34e8081c0603 .nil .nil)))

def q5_108 : BinaryTree ℕ :=
  .node 0x1e981b0725a1c56ac29010603 (.node 0x1e981b0725a1c52042f0304a8 (.node 0x1e981b0725a1c3961060304a8 (.node 0x1e981b0725a1c3663060304a8 (.node 0x1e981b0725a1c34e830600603 .nil .nil) .nil) (.node 0x1e981b0725a1c52040cbc0603 (.node 0x1e981b0725a1c520406030400 .nil .nil) .nil)) (.node 0x1e981b0725a1c56ac060304a8 (.node 0x1e981b0725a1c5607060304a8 (.node 0x1e981b0725a1c520434e80603 .nil .nil) .nil) (.node 0x1e981b0725a1c56ac081c0603 .nil .nil))) (.node 0x1e981b0725ebc5a1c30600603 (.node 0x1e981b0725ebc5204081c0603 (.node 0x1e981b0725a1c56ac52040603 (.node 0x1e981b0725a1c56ac30600603 .nil .nil) .nil) (.node 0x1e981b0725ebc520429010603 .nil .nil)) (.node 0x1e981b07272645a1c060304a8 (.node 0x1e981b0727204081c060304a8 (.node 0x1e981b0725ebc5a1c52040603 .nil .nil) .nil) (.node 0x1e981b07276ec5204081c0603 .nil .nil)))

def q5_109 : BinaryTree ℕ :=
  .node 0x1e981b07284a85204081c0603 (.node 0x1e981b072805252042f030cbc (.node 0x1e981b0727b055a1c060304a8 (.node 0x1e981b0727b0556ac081c0603 (.node 0x1e981b0727b0552040cbc0603 .nil .nil) .nil) (.node 0x1e981b072805252040c1c0603 (.node 0x1e981b07280525204081c0600 .nil .nil) .nil)) (.node 0x1e981b07280525a1c34e80603 (.node 0x1e981b07280525a04060304a8 (.node 0x1e981b07280525604081c0603 .nil .nil) .nil) (.node 0x1e981b07280525a1c56ac0603 .nil .nil))) (.node 0x1e981b072865356ac5204081c (.node 0x1e981b07286535204081c0400 (.node 0x1e981b07286535204080004a8 (.node 0x1e981b07286035204081c04a8 .nil .nil) .nil) (.node 0x1e981b07286535204387c04a8 .nil .nil)) (.node 0x1e981b072881c5204060304a8 (.node 0x1e981b07288005204060304a8 (.node 0x1e981b07286535a1c520404a8 .nil .nil) .nil) (.node 0x1e981b07288525204060304a8 .nil .nil)))

def q5_110 : BinaryTree ℕ :=
  .node 0x1e981b072af535204081c04a8 (.node 0x1e981b072a4a85204081c0603 (.node 0x1e981b072885e520434e80603 (.node 0x1e981b072885e52042f0304a8 (.node 0x1e981b072885e52040cbc0603 .nil .nil) .nil) (.node 0x1e981b072885e8653520404a8 (.node 0x1e981b072885e56ac52040603 .nil .nil) .nil)) (.node 0x1e981b072a81c5204060304a8 (.node 0x1e981b072a8005204060304a8 (.node 0x1e981b072a6035204081c04a8 .nil .nil) .nil) (.node 0x1e981b072a95352040cbc0603 .nil .nil))) (.node 0x1e981b47252043460081c0603 (.node 0x1e981b4725204081c06030400 (.node 0x1e981b2725204081c060304a8 (.node 0x1e981b07a5204081c060304a8 .nil .nil) .nil) (.node 0x1e981b4725204081c060304a8 .nil .nil)) (.node 0x1e981b8605204081c060304a8 (.node 0x1e981b673b0725204081c0400 (.node 0x1e981b4e8b0605204081c0603 .nil .nil) .nil) (.node 0x1e981b86052042901060304a8 .nil .nil)))

def q5_111 : BinaryTree ℕ :=
  .node 0x1e981b872b0725204060304a8 (.node 0x1e981b87252042901060304a8 (.node 0x1e981b860885e5204060304a8 (.node 0x1e981b86088005204060304a8 (.node 0x1e981b86080525204060304a8 .nil .nil) .nil) (.node 0x1e981b8725204081c060304a8 (.node 0x1e981b87252040800060304a8 .nil .nil) .nil)) (.node 0x1e981b87280525204060304a8 (.node 0x1e981b87252043860060304a8 (.node 0x1e981b87252043060060304a8 .nil .nil) .nil) (.node 0x1e981b87288525204060304a8 .nil .nil))) (.node 0x1e981b87e52043060060304a8 (.node 0x1e981b87e52041000060304a8 (.node 0x1e981b87cb0605204060304a8 (.node 0x1e981b87c52043060060304a8 .nil .nil) .nil) (.node 0x1e981b87e5204306006030400 .nil .nil)) (.node 0x1e981b87e520434e8060304a8 (.node 0x1e981b87e520430602f0304a8 (.node 0x1e981b87e520430600cbc0603 .nil .nil) .nil) (.node 0x1e981b87e520434e8081c0603 .nil .nil)))

def q5_112 : BinaryTree ℕ :=
  .node 0x1e981b87eb072520406030400 (.node 0x1e981b87e56ac520430600603 (.node 0x1e981b87e5204387c34e80603 (.node 0x1e981b87e52043663060304a8 (.node 0x1e981b87e520434e830600603 .nil .nil) .nil) (.node 0x1e981b87e52043cfc30600603 (.node 0x1e981b87e52043961060304a8 .nil .nil) .nil)) (.node 0x1e981b87e86535204306004a8 (.node 0x1e981b87e8052520434e80603 (.node 0x1e981b87e5a1c3060060304a8 .nil .nil) .nil) (.node 0x1e981b87e885e520434e80603 .nil .nil))) (.node 0x1e981b87eb07256ac52040603 (.node 0x1e981b87eb07252042f0304a8 (.node 0x1e981b87eb07252040cbc0603 (.node 0x1e981b87eb0725204060304a8 .nil .nil) .nil) (.node 0x1e981b87eb072520434e80603 .nil .nil)) (.node 0x1e981b87eb6735204060304a8 (.node 0x1e981b87eb4fa5204060304a8 (.node 0x1e981b87eb0728653520404a8 .nil .nil) .nil) (.node 0x1e981b973b07252040cbc0603 .nil .nil)))

def q5_113 : BinaryTree ℕ :=
  .node 0x1e981c180885e520430600600 (.node 0x1e981c18086035a1c306004a8 (.node 0x1e981c18080525a1c30600600 (.node 0x1e981c0525a1c3060060304a8 (.node 0x1e981c0005a1c3060060304a8 .nil .nil) .nil) (.node 0x1e981c18080525e1c30600603 (.node 0x1e981c18080525a1c34600603 .nil .nil) .nil)) (.node 0x1e981c18086535a04306004a8 (.node 0x1e981c180865356043060081c (.node 0x1e981c18086535204386004a8 .nil .nil) .nil) (.node 0x1e981c18086535a1c56ac3060 .nil .nil))) (.node 0x1e981c180b0725204081c0600 (.node 0x1e981c180885e560430600603 (.node 0x1e981c180885e520434e82f03 (.node 0x1e981c180885e520434600603 .nil .nil) .nil) (.node 0x1e981c180b0605a1c060304a8 .nil .nil)) (.node 0x1e981c180b0725604081c0603 (.node 0x1e981c180b07252042f030cbc (.node 0x1e981c180b07252040c1c0603 .nil .nil) .nil) (.node 0x1e981c180b0725a04060304a8 .nil .nil)))

def q5_114 : BinaryTree ℕ :=
  .node 0x1e981c5a880525a0430600603 (.node 0x1e981c580865352043060081c (.node 0x1e981c180b8725204060304a8 (.node 0x1e981c180b8605204060304a8 (.node 0x1e981c180b0725a1c56ac0603 .nil .nil) .nil) (.node 0x1e981c58080525a1c30600603 (.node 0x1e981c180b87e520434e80603 .nil .nil) .nil)) (.node 0x1e981c5a880005a1c30600603 (.node 0x1e981c580b0725204081c0603 (.node 0x1e981c580885e520430600603 .nil .nil) .nil) (.node 0x1e981c5a88052520438600603 .nil .nil))) (.node 0x1e981c5a886535a1c52043060 (.node 0x1e981c5a886535204387c3060 (.node 0x1e981c5a88653520430600800 (.node 0x1e981c5a8860352043060081c .nil .nil) .nil) (.node 0x1e981c5a886535a1c30600603 .nil .nil)) (.node 0x1e981c5a88852520430600603 (.node 0x1e981c5a8881c520430600603 (.node 0x1e981c5a88800520430600603 .nil .nil) .nil) (.node 0x1e981c5a8885e5a1c30600603 .nil .nil)))

def q5_115 : BinaryTree ℕ :=
  .node 0x1e981c783805252043460081c (.node 0x1e981c5a8b07286535204081c (.node 0x1e981c5a8b0725204387c0603 (.node 0x1e981c5a8b072520408000603 (.node 0x1e981c5a8b0605204081c0603 .nil .nil) .nil) (.node 0x1e981c5a8b0725a1c52040603 (.node 0x1e981c5a8b0725a1c30600603 .nil .nil) .nil)) (.node 0x1e981c5a8b87eb07252040603 (.node 0x1e981c5a8b87e520430600603 (.node 0x1e981c5a8b072885e52040603 .nil .nil) .nil) (.node 0x1e981c7838052520430600c1c .nil .nil))) (.node 0x1e981c80052043060060304a8 (.node 0x1e981c783885e520430600400 (.node 0x1e981c78380525a1c30600400 (.node 0x1e981c783805256043060081c .nil .nil) .nil) (.node 0x1e981c783b0725204081c0400 .nil .nil)) (.node 0x1e981c85252043060060304a8 (.node 0x1e981c81c52043060060304a8 (.node 0x1e981c8005a1c3060060304a8 .nil .nil) .nil) (.node 0x1e981c8525a1c3060060304a8 .nil .nil)))

def q5_116 : BinaryTree ℕ :=
  .node 0x1e981d20434e83060081c0603 (.node 0x1e981d2043060081c060304a8 (.node 0x1e981cdbcb0725204081c0603 (.node 0x1e981cdbc885e520430600603 (.node 0x1e981cdbc80525a1c30600603 .nil .nil) .nil) (.node 0x1e981d2043060081c06030400 (.node 0x1e981d20430600800060304a8 .nil .nil) .nil)) (.node 0x1e981d20430602f03081c04a8 (.node 0x1e981d204306029010cbc0603 (.node 0x1e981d20430600cbc081c0603 .nil .nil) .nil) (.node 0x1e981d20434e82901081c0603 .nil .nil))) (.node 0x1e981d20486033060081c04a8 (.node 0x1e981d2045a1c3060060304a8 (.node 0x1e981d20456ac3060081c0603 (.node 0x1e981d204387c3060060304a8 .nil .nil) .nil) (.node 0x1e981d20484a83060081c0603 .nil .nil)) (.node 0x1e981d204885e3060060304a8 (.node 0x1e981d204881c3060060304a8 (.node 0x1e981d20486533060081c04a8 .nil .nil) .nil) (.node 0x1e981d204b060081c060304a8 .nil .nil)))

def q5_117 : BinaryTree ℕ :=
  .node 0x1e981d25656ac306008000603 (.node 0x1e981d25652043460081c0603 (.node 0x1e981d25652043060081c0600 (.node 0x1e981d2143060081c060304a8 (.node 0x1e981d204c5a83060081c0603 .nil .nil) .nil) (.node 0x1e981d256520430602f030cbc (.node 0x1e981d256520430600c1c0603 .nil .nil) .nil)) (.node 0x1e981d2565204387c34e80603 (.node 0x1e981d25652043860060304a8 (.node 0x1e981d256520434e82f03081c .nil .nil) .nil) (.node 0x1e981d25656043060081c0603 .nil .nil))) (.node 0x1e981d2565a1c306006030400 (.node 0x1e981d25656ac387c30600603 (.node 0x1e981d25656ac30602f03081c (.node 0x1e981d25656ac3060081c0600 .nil .nil) .nil) (.node 0x1e981d2565a043060060304a8 .nil .nil)) (.node 0x1e981d2565a1c34e829010603 (.node 0x1e981d2565a1c30602f0304a8 (.node 0x1e981d2565a1c30600cbc0603 .nil .nil) .nil) (.node 0x1e981d2565a1c34e830600603 .nil .nil)))

def q5_118 : BinaryTree ℕ :=
  .node 0x1e981d384b0725a1c060304a8 (.node 0x1e981d256865356ac3060081c (.node 0x1e981d2565ebc5a1c30600603 (.node 0x1e981d2565ebc306029010603 (.node 0x1e981d2565ebc3060081c0603 .nil .nil) .nil) (.node 0x1e981d2567b0534e8081c0603 (.node 0x1e981d2567b0530600cbc0603 .nil .nil) .nil)) (.node 0x1e981d256c5a85a1c30600603 (.node 0x1e981d256b07256ac081c0603 (.node 0x1e981d256885e56ac30600603 .nil .nil) .nil) (.node 0x1e981d38486535a1c306004a8 .nil .nil))) (.node 0x1e981d7ac885e520430600603 (.node 0x1e981d7ac80525a1c30600603 (.node 0x1e981d6acd2043060081c0603 (.node 0x1e981d65656043060081c0603 .nil .nil) .nil) (.node 0x1e981d7ac865352043060081c .nil .nil)) (.node 0x1e981da043060081c060304a8 (.node 0x1e981d7acd2563060081c0603 (.node 0x1e981d7acb0725204081c0603 .nil .nil) .nil) (.node 0x1e981da0430602901060304a8 .nil .nil)))

def q5_119 : BinaryTree ℕ :=
  .node 0x1e981da1c881c3060060304a8 (.node 0x1e981da1c30602901060304a8 (.node 0x1e981da04885e3060060304a8 (.node 0x1e981da0488003060060304a8 (.node 0x1e981da0480523060060304a8 .nil .nil) .nil) (.node 0x1e981da1c3060081c060304a8 (.node 0x1e981da04c1803060060304a8 .nil .nil) .nil)) (.node 0x1e981da1c80003060060304a8 (.node 0x1e981da1c5a1c3060060304a8 (.node 0x1e981da1c52043060060304a8 .nil .nil) .nil) (.node 0x1e981da1c80523060060304a8 .nil .nil))) (.node 0x1e981da5e5204306006030400 (.node 0x1e981da5652043060060304a8 (.node 0x1e981da1cd2043060060304a8 (.node 0x1e981da1cc1803060060304a8 .nil .nil) .nil) (.node 0x1e981da565a043060060304a8 .nil .nil)) (.node 0x1e981da5e520430602f0304a8 (.node 0x1e981da5e520430600cbc0603 (.node 0x1e981da5e52043060060304a8 .nil .nil) .nil) (.node 0x1e981da5e520434e829010603 .nil .nil)))

def q5_120 : BinaryTree ℕ :=
  .node 0x1e981da5e5ebc3060060304a8 (.node 0x1e981da5e5a1c3060060304a8 (.node 0x1e981da5e56ac306029010603 (.node 0x1e981da5e56ac3060081c0603 (.node 0x1e981da5e56ac3060060304a8 .nil .nil) .nil) (.node 0x1e981da5e5a1c306006030400 (.node 0x1e981da5e56ac520430600603 .nil .nil) .nil)) (.node 0x1e981da5e5a1c34e830600603 (.node 0x1e981da5e5a1c30602f0304a8 (.node 0x1e981da5e5a1c30600cbc0603 .nil .nil) .nil) (.node 0x1e981da5e5a1c56ac30600603 .nil .nil))) (.node 0x1e981da5e7b053060060304a8 (.node 0x1e981da5e5ebc520430600603 (.node 0x1e981da5e5ebc306029010603 (.node 0x1e981da5e5ebc3060081c0603 .nil .nil) .nil) (.node 0x1e981da5e5ebc5a1c30600603 .nil .nil)) (.node 0x1e981da5e80525ebc30600603 (.node 0x1e981da5e805256ac30600603 (.node 0x1e981da5e7b1d3060060304a8 .nil .nil) .nil) (.node 0x1e981da5e86535204306004a8 .nil .nil)))

def q5_121 : BinaryTree ℕ :=
  .node 0x1eb8180525a1c3060060304a8 (.node 0x1e981da5ed25656ac30600603 (.node 0x1e981da5ec1805ebc30600603 (.node 0x1e981da5ec18056ac30600603 (.node 0x1e981da5eb0725204060304a8 .nil .nil) .nil) (.node 0x1e981da5ec5a85a1c30600603 (.node 0x1e981da5ec5a8520430600603 .nil .nil) .nil)) (.node 0x1e981dfbc80525a1c30600603 (.node 0x1e981db9cda5e3060060304a8 (.node 0x1e981da5ed3843060060304a8 .nil .nil) .nil) (.node 0x1eb81805252043060081c0400 .nil .nil))) (.node 0x1ed81805256043060081c0603 (.node 0x1ed818052520430600c1c0603 (.node 0x1eb81b0725204081c060304a8 (.node 0x1eb81885e52043060060304a8 .nil .nil) .nil) (.node 0x1ed81805252043460081c0603 .nil .nil)) (.node 0x1ed81845252043060081c0603 (.node 0x1ed8180525a1c3060060304a8 (.node 0x1ed8180525a1c306006030400 .nil .nil) .nil) (.node 0x1ed81885e5204306006030400 .nil .nil)))

def q5_122 : BinaryTree ℕ :=
  .node 0x1ef81805252043060081c0600 (.node 0x1ed81c580b0725204081c0603 (.node 0x1ed81c58080525a1c30600603 (.node 0x1ed81b0725204081c060304a8 (.node 0x1ed81b0725204081c06030400 .nil .nil) .nil) (.node 0x1ed81c580885e520430600603 (.node 0x1ed81c580865352043060081c .nil .nil) .nil)) (.node 0x1eda98052520434e82f03081c (.node 0x1eda98052520430602f030cbc (.node 0x1eda880525204306028000603 .nil .nil) .nil) (.node 0x1ef03c00052043060081c04a8 .nil .nil))) (.node 0x1ef8380005a1c30602f0304a8 (.node 0x1ef838000520434e82f03081c (.node 0x1ef838000520430602f030cbc (.node 0x1ef83800052043060081c0400 .nil .nil) .nil) (.node 0x1ef8380005a1c3060060304a8 .nil .nil)) (.node 0x1ef83881c520430602f0304a8 (.node 0x1ef83881c52043060060304a8 (.node 0x1ef83880052043060060304a8 .nil .nil) .nil) (.node 0x1ef83b0605204081c060304a8 .nil .nil)))

def q5_123 : BinaryTree ℕ :=
  .node 0x1ef83e9818052520430600c1c (.node 0x1ef83c18086535a1c306004a8 (.node 0x1ef83c180805252043460081c (.node 0x1ef83c1808052520430600c1c (.node 0x1ef83c1808052520430600c00 .nil .nil) .nil) (.node 0x1ef83c18080525a1c30600400 (.node 0x1ef83c180805256043060081c .nil .nil) .nil)) (.node 0x1ef83d2043060081c060304a8 (.node 0x1ef83c5a8865352043060081c (.node 0x1ef83c5a880525a1c30600603 .nil .nil) .nil) (.node 0x1ef83d20430602f03081c04a8 .nil .nil))) (.node 0x1ef83e981b0725204081c0400 (.node 0x1ef83e98180525a1c30600400 (.node 0x1ef83e981805256043060081c (.node 0x1ef83e981805252043460081c .nil .nil) .nil) (.node 0x1ef83e981885e520430600400 .nil .nil)) (.node 0x1f060c0005a1c2901060304a8 (.node 0x1f060c00052042f03081c04a8 (.node 0x1f060c000520429010cbc0603 .nil .nil) .nil) (.node 0x1f060c180520429010cbc0603 .nil .nil)))

def q5_124 : BinaryTree ℕ :=
  .node 0x1f1e0800052042800060304a8 (.node 0x1f060e9015204081c060304a8 (.node 0x1f060c81c52042901060304a8 (.node 0x1f060c60352042901081c04a8 (.node 0x1f060c1805a1c2901060304a8 .nil .nil) .nil) (.node 0x1f060d3842901081c060304a8 (.node 0x1f060d2042901081c060304a8 .nil .nil) .nil)) (.node 0x1f072d3842901081c060304a8 (.node 0x1f072c180520429010cbc0603 (.node 0x1f060e9815204081c060304a8 .nil .nil) .nil) (.node 0x1f072e9815204081c060304a8 .nil .nil))) (.node 0x1f1e080005a1c30602f0304a8 (.node 0x1f1e080005204387c2f0304a8 (.node 0x1f1e08000520434e82f03081c (.node 0x1f1e08000520430602f030cbc .nil .nil) .nil) (.node 0x1f1e0800052043cfc29010603 .nil .nil)) (.node 0x1f1e08603520434e82901081c (.node 0x1f1e086035204306029010cbc (.node 0x1f1e080005a1c34e829010603 .nil .nil) .nil) (.node 0x1f1e086035204387c290104a8 .nil .nil)))

def q5_125 : BinaryTree ℕ :=
  .node 0x1f1e0d20430602f03081c04a8 (.node 0x1f1e0c180b07252042f030cbc (.node 0x1f1e0c180805252043cfc2f03 (.node 0x1f1e0881c520434e829010603 (.node 0x1f1e0881c520430602f0304a8 .nil .nil) .nil) (.node 0x1f1e0c18086535204280004a8 (.node 0x1f1e0c18080525a1c34e82f03 .nil .nil) .nil)) (.node 0x1f1e0c5a886535204387c2901 (.node 0x1f1e0c5a88052520428000603 (.node 0x1f1e0c180b0725a1c2f0304a8 .nil .nil) .nil) (.node 0x1f1e0d204306029010cbc0603 .nil .nil))) (.node 0x1f1e0e981b0725a1c060304a8 (.node 0x1f1e0da1c30602901060304a8 (.node 0x1f1e0d204387c2901060304a8 (.node 0x1f1e0d20434e82901081c0603 .nil .nil) .nil) (.node 0x1f1e0e98186535204387c04a8 .nil .nil)) (.node 0x1f204e9813060081c060304a8 (.node 0x1f1f2e981b87e5204060304a8 (.node 0x1f1e0e981b87e5204060304a8 .nil .nil) .nil) (.node 0x1f204e981b072081c060304a8 .nil .nil)))

def q5_126 : BinaryTree ℕ :=
  .node 0x1f5e88603520434e82901081c (.node 0x1f4e8c00052042901081c0603 (.node 0x1f276c1805a1c34e829010603 (.node 0x1f276c1805a1c30602f0304a8 (.node 0x1f276c180520434e82f03081c .nil .nil) .nil) (.node 0x1f276e9815a1c3060060304a8 (.node 0x1f276e981520434e8081c0603 .nil .nil) .nil)) (.node 0x1f5e8800052043cfc29010603 (.node 0x1f5e880005204387c29010603 (.node 0x1f5e88000520434e82f03081c .nil .nil) .nil) (.node 0x1f5e88603520430602901081c .nil .nil))) (.node 0x1f5e8c5a88052520428000603 (.node 0x1f5e8c180b0725a1c29010603 (.node 0x1f5e8c180805252043cfc2f03 (.node 0x1f5e8c1808052520428000603 .nil .nil) .nil) (.node 0x1f5e8c180b87e520429010603 .nil .nil)) (.node 0x1f5e8d20434e82901081c0603 (.node 0x1f5e8d20430602901081c0603 (.node 0x1f5e8c5a886535204387c2901 .nil .nil) .nil) (.node 0x1f5e8e98180525204387c0603 .nil .nil)))

def q5_127 : BinaryTree ℕ :=
  .node 0x1f9e1e981b87e5204060304a8 (.node 0x1f98180527264081c060304a8 (.node 0x1f98180525204387c060304a8 (.node 0x1f5e8e981b0725204081c0603 (.node 0x1f5e8e981885e520430600603 .nil .nil) .nil) (.node 0x1f98180525a1c3060060304a8 .nil .nil)) (.node 0x1f9e1a0005204081c060304a8 (.node 0x1f981b0725204081c060304a8 (.node 0x1f981885e52043060060304a8 .nil .nil) .nil) (.node 0x1f9e1e981b0725a1c060304a8 .nil .nil))) (.node 0x1fa7ee9815a1c3060060304a8 (.node 0x1fa7ec1805a1c30602f0304a8 (.node 0x1fa7ec180520434e829010603 (.node 0x1f9f3e981b87e5204060304a8 .nil .nil) .nil) (.node 0x1fa7ee98152043060060304a8 .nil .nil)) (.node 0x1fb85e981da5e3060060304a8 (.node 0x1fb85e981b0725a1c060304a8 (.node 0x1fa7ee981b0725204060304a8 .nil .nil) .nil) (.node 0x1fb9de981da5e3060060304a8 .nil .nil)))

def tier5 : BinaryTree ℕ := (.node 0x1c5a8b060881c520429010603 (.node 0x1c180885e5204387c34e82f03 (.node 0x1c18080525a1c30602f0314a8 (.node 0x1c1808052520430602f030ea8 (.node 0x1c00052043cfc306029010603 (.node 0x1e981da043060060304a8 (.node 0x1d256c1805ebc30602f03 q5_0 q5_1) (.node 0x1c0005204306029010c1c0603 q5_2 q5_3)) (.node 0x1c18080005a1c30602f030cbc (.node 0x1c000b072520429010cbc0603 q5_4 q5_5) (.node 0x1c18080525204306029010e00 q5_6 q5_7))) (.node 0x1c180805252043ce834e82f03 (.node 0x1c1808052520434e82f032c00 (.node 0x1c1808052520434e828000603 q5_8 q5_9) (.node 0x1c180805252043a602f0304a8 q5_10 q5_11)) (.node 0x1c18080525a0430602f030400 (.node 0x1c180805252044cbc30602f03 q5_12 q5_13) (.node 0x1c18080525a1c306029010600 q5_14 q5_15)))) (.node 0x1c180865352043000080004a8 (.node 0x1c18080527a0434e829010603 (.node 0x1c18080525e1c30602d010603 (.node 0x1c18080525a1c390134e80603 q5_16 q5_17) (.node 0x1c18080526f03520430600cbc q5_18 q5_19)) (.node 0x1c18084525a1c30602d010603 (.node 0x1c1808053520434e82f03081c q5_20 q5_21) (.node 0x1c180860352043cfc34e82901 q5_22 q5_23))) (.node 0x1c18086535ebc5a1c30602f03 (.node 0x1c180865352043cfc30602f03 (.node 0x1c1808653520434e829010ca8 q5_24 q5_25) (.node 0x1c18086535a0456ac30602901 q5_26 q5_27)) (.node 0x1c18088525a0434e829010603 (.node 0x1c180881c5604306029010603 q5_28 q5_29) (.node 0x1c180885e520434a829010603 q5_30 q5_31))))) (.node 0x1c180b4e8b06052042f03081c (.node 0x1c180b072520429010cbc0603 (.node 0x1c180a852520434e829010603 (.node 0x1c180885e7b0556ac30602f03 (.node 0x1c180885e560734e829010200 q5_32 q5_33) (.node 0x1c1808e535a043060290104a8 q5_34 q5_35)) (.node 0x1c180b0605a1c290106030400 (.node 0x1c180af03881c5204306004a8 q5_36 q5_37) (.node 0x1c180b0608cbc520429010603 q5_38 q5_39))) (.node 0x1c180b0725a042f03290104a8 (.node 0x1c180b0725204387c29010600 (.node 0x1c180b07252042f01081c0600 q5_40 q5_41) (.node 0x1c180b072520c29010cbc0603 q5_42 q5_43)) (.node 0x1c180b07276ec52042f03081c (.node 0x1c180b0725a1c560429010603 q5_44 q5_45) (.node 0x1c180b072885e560429010603 q5_46 q5_47)))) (.node 0x1c5a880525204306026030800 (.node 0x1c380885e520434e829010603 (.node 0x1c180b87e520434e829010603 (.node 0x1c180b872520429010e0304a8 q5_48 q5_49) (.node 0x1c1818052520430602f030cbc q5_50 q5_51)) (.node 0x1c58086535a1c520430602901 (.node 0x1c58080525a1c30602d010603 q5_52 q5_53) (.node 0x1c580b0725a1c306029010603 q5_54 q5_55))) (.node 0x1c5a8865352043060291d0800 (.node 0x1c5a880525ebc520430602f03 (.node 0x1c5a880525204387c30602e03 q5_56 q5_57) (.node 0x1c5a88653520430002901081c q5_58 q5_59)) (.node 0x1c5a88653706052042901081c (.node 0x1c5a886535204387c30602800 q5_60 q5_61) (.node 0x1c5a8885e8653520434e82901 q5_62 q5_63)))))) (.node 0x1e981881c56ac520430600603 (.node 0x1da1cc18034e8306029010603 (.node 0x1d204c1803cfc34e829010603 (.node 0x1c81cc180520430602f0304a8 (.node 0x1c7808052520436602901081c (.node 0x1c5a8c0005a1c306029010603 q5_64 q5_65) (.node 0x1c783881c520434e829010603 q5_66 q5_67)) (.node 0x1d1808052520430602f030cbc (.node 0x1c9808e5352043060290104a8 q5_68 q5_69) (.node 0x1d204c180306029010ca80603 q5_70 q5_71))) (.node 0x1d256c1805a1c30602f030cbc (.node 0x1d204c5a8a9013060081c0603 (.node 0x1d204c180b06029010cbc0603 q5_72 q5_73) (.node 0x1d256c180520434602f03081c q5_74 q5_75)) (.node 0x1d256c5a87b05306008000603 (.node 0x1d256c1805ebc5a1c30602f03 q5_76 q5_77) (.node 0x1d656c180560430602f03081c q5_78 q5_79)))) (.node 0x1e98180525204386006030400 (.node 0x1e180885e520434e829010603 (.node 0x1da5ec1805a1c306029010600 (.node 0x1da56c18056ac306029010603 q5_80 q5_81) (.node 0x1da5ec180865356ac30602901 q5_82 q5_83)) (.node 0x1e981800052043460081c0603 (.node 0x1e901da5e52043060060304a8 q5_84 q5_85) (.node 0x1e9818052520430600e030ca8 q5_86 q5_87))) (.node 0x1e98180525a1c3cfc30600603 (.node 0x1e98180525a0456ac30600603 (.node 0x1e981805252043cfc39610603 q5_88 q5_89) (.node 0x1e98180525a1c30600ca80603 q5_90 q5_91)) (.node 0x1e98180725a1c3060060304a8 (.node 0x1e98180525ebc5a1c30600600 q5_92 q5_93) (.node 0x1e9818653840052043060081c q5_94 q5_95))))) (.node 0x1e981b87e520434e829010603 (.node 0x1e981b0725204081c06030480 (.node 0x1e981885e56ac520430602f03 (.node 0x1e981885e520430600c1c0603 (.node 0x1e981885a52043060060304a8 q5_96 q5_97) (.node 0x1e981885e520434e82f0304a8 q5_98 q5_99)) (.node 0x1e981a0525a1c3060060304a8 (.node 0x1e981885e84a8520430600603 q5_100 q5_101) (.node 0x1e981b0605a1c3060060304a8 q5_102 q5_103))) (.node 0x1e981b0725a1c34e829010603 (.node 0x1e981b07252043060081c0600 (.node 0x1e981b07252040cbc08000603 q5_104 q5_105) (.node 0x1e981b0725604081c06030400 q5_106 q5_107)) (.node 0x1e981b072885e520406030400 (.node 0x1e981b0727a7c5204060304a8 q5_108 q5_109) (.node 0x1e981b86052043060060304a8 q5_110 q5_111)))) (.node 0x1e981da5e520434e830600603 (.node 0x1e981c85e52043060060304a8 (.node 0x1e981c180b0725a1c34e80603 (.node 0x1e981b973b87e5204060304a8 q5_112 q5_113) (.node 0x1e981c5a8885e865352043060 q5_114 q5_115)) (.node 0x1e981d2565a1c56ac30600603 (.node 0x1e981d204b072081c060304a8 q5_116 q5_117) (.node 0x1e981da0452043060060304a8 q5_118 q5_119))) (.node 0x1f060c18052042f03081c04a8 (.node 0x1ed81885e52043060060304a8 (.node 0x1e981da5e885e56ac30600603 q5_120 q5_121) (.node 0x1ef83b06052042f03081c04a8 q5_122 q5_123)) (.node 0x1f276c180520430602f030cbc (.node 0x1f1e086035a1c3060290104a8 q5_124 q5_125) (.node 0x1f5e8e98180525a1c30600603 q5_126 q5_127)))))))

def q6_0 : BinaryTree ℕ :=
  .node 0x1c1808052520434602f03081c (.node 0x1c1808000520434e82f03081c (.node 0x1c000520434e82901081c0603 (.node 0x1c000520430602f03081c04a8 (.node 0x1c0005204306029010cbc0603 .nil .nil) .nil) (.node 0x1c1808000520430602f030cbc (.node 0x1c0005a1c30602901060304a8 .nil .nil) .nil)) (.node 0x1c1808052520430602f030c1c (.node 0x1c1808052520430602f030c00 (.node 0x1c18080005a1c30602f0304a8 .nil .nil) .nil) (.node 0x1c1808052520430602f030ca8 .nil .nil))) (.node 0x1c180805252043ce829010603 (.node 0x1c1808052520434e82f030cbc (.node 0x1c1808052520434e82f030800 (.node 0x1c1808052520434e828000603 .nil .nil) .nil) (.node 0x1c18080525204387c34e82f03 (.node 0x1c1808052520438602f0304a8 .nil .nil) .nil)) (.node 0x1c1808052560430602f03081c (.node 0x1c180805252043cfc34e82f03 (.node 0x1c180805252043cfc30602f03 .nil .nil) .nil) (.node 0x1c18080525a0430602f0304a8 .nil .nil)))

def q6_1 : BinaryTree ℕ :=
  .node 0x1c18086035204306029010cbc (.node 0x1c18080525a1c520434e82f03 (.node 0x1c18080525a1c30602f030cbc (.node 0x1c18080525a1c30602f030400 (.node 0x1c18080525a1c306029010600 .nil .nil) .nil) (.node 0x1c18080525a1c34e830602f03 (.node 0x1c18080525a1c346029010603 .nil .nil) .nil)) (.node 0x1c18080525ebc520430602f03 (.node 0x1c18080525e1c306029010603 (.node 0x1c18080525a1c56ac30602f03 .nil .nil) .nil) (.node 0x1c18080525ebc5a1c30602f03 .nil .nil))) (.node 0x1c1808653520434e829010cbc (.node 0x1c180865352043060280004a8 (.node 0x1c18086035a1c3060290104a8 (.node 0x1c1808603520434e82901081c .nil .nil) .nil) (.node 0x1c1808653520430602f030cbc (.node 0x1c18086535204306029010ca8 .nil .nil) .nil)) (.node 0x1c1808653560430602901081c (.node 0x1c180865352043860290104a8 (.node 0x1c1808653520434e82f03081c .nil .nil) .nil) (.node 0x1c18086535a043060290104a8 .nil .nil)))

def q6_2 : BinaryTree ℕ :=
  .node 0x1c180885e5a1c30602f0304a8 (.node 0x1c180885e520430602f030cbc (.node 0x1c180881c520434e829010603 (.node 0x1c180881c520430602f0304a8 (.node 0x1c18086535a1c56ac30602901 .nil .nil) .nil) (.node 0x1c180885e5204306029010600 (.node 0x1c1808852520434e829010603 .nil .nil) .nil)) (.node 0x1c180885e520434e82f032901 (.node 0x1c180885e520434e82f03081c (.node 0x1c180885e5204346029010603 .nil .nil) .nil) (.node 0x1c180885e5604306029010603 .nil .nil))) (.node 0x1c180b072520429010c1c0603 (.node 0x1c180b0605a1c2901060304a8 (.node 0x1c180b06052042f03081c04a8 (.node 0x1c180b060520429010cbc0603 .nil .nil) .nil) (.node 0x1c180b07252042901081c0600 (.node 0x1c180b07252042800060304a8 .nil .nil) .nil)) (.node 0x1c180b072520430602f030cbc (.node 0x1c180b07252042f0329010cbc (.node 0x1c180b072520429010ca80603 .nil .nil) .nil) (.node 0x1c180b072520434e82f03081c .nil .nil)))

def q6_3 : BinaryTree ℕ :=
  .node 0x1c5808653520430602901081c (.node 0x1c180b0725a1c56ac29010603 (.node 0x1c180b0725a042901060304a8 (.node 0x1c180b07256042901081c0603 (.node 0x1c180b07252043cfc29010603 .nil .nil) .nil) (.node 0x1c180b0725a1c34e829010603 (.node 0x1c180b0725a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1c180b87e520434e829010603 (.node 0x1c180b87252042901060304a8 (.node 0x1c180b0725ebc520429010603 .nil .nil) .nil) (.node 0x1c58080525a1c306029010603 .nil .nil))) (.node 0x1c5a880525204386029010603 (.node 0x1c5a880525204306028000603 (.node 0x1c580b07252042901081c0603 (.node 0x1c580885e5204306029010603 .nil .nil) .nil) (.node 0x1c5a88052520434e82f03081c (.node 0x1c5a88052520430602f030cbc .nil .nil) .nil)) (.node 0x1c5a886535204306029010800 (.node 0x1c5a88603520430602901081c (.node 0x1c5a880525a04306029010603 .nil .nil) .nil) (.node 0x1c5a886535204306029010cbc .nil .nil)))

def q6_4 : BinaryTree ℕ :=
  .node 0x1d204c5a830602901081c0603 (.node 0x1c5a8b072865352042901081c (.node 0x1c5a886535a1c520430602901 (.node 0x1c5a886535204387c30602901 (.node 0x1c5a88653520434e82901081c .nil .nil) .nil) (.node 0x1c5a8885e8653520430602901 (.node 0x1c5a888525204306029010603 .nil .nil) .nil)) (.node 0x1d204c18030602f03081c04a8 (.node 0x1d204c180306029010cbc0603 (.node 0x1c5a8b072885e520429010603 .nil .nil) .nil) (.node 0x1d204c18034e82901081c0603 .nil .nil))) (.node 0x1d256c1805ebc306029010603 (.node 0x1d256c18056ac30602f03081c (.node 0x1d256c180520434e82f03081c (.node 0x1d256c180520430602f030cbc .nil .nil) .nil) (.node 0x1d256c1805a1c34e829010603 (.node 0x1d256c1805a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1da5ec180520434e829010603 (.node 0x1da1cc18030602901060304a8 (.node 0x1d256c5a85a1c306029010603 .nil .nil) .nil) (.node 0x1da5ec18056ac306029010603 .nil .nil)))

def q6_5 : BinaryTree ℕ :=
  .node 0x1e98180525a043060060304a8 (.node 0x1e981805252043460081c0603 (.node 0x1e981805252043060081c0600 (.node 0x1e98180005a1c3060060304a8 (.node 0x1da5ec1805ebc306029010603 .nil .nil) .nil) (.node 0x1e9818052520430602f030cbc (.node 0x1e9818052520430600c1c0603 .nil .nil) .nil)) (.node 0x1e98180525204387c34e80603 (.node 0x1e981805252043860060304a8 (.node 0x1e9818052520434e82f03081c .nil .nil) .nil) (.node 0x1e981805256043060081c0603 .nil .nil))) (.node 0x1e98180525ebc5a1c30600603 (.node 0x1e98180525a1c30602f0304a8 (.node 0x1e98180525a1c30600cbc0603 (.node 0x1e98180525a1c306006030400 .nil .nil) .nil) (.node 0x1e98180525a1c56ac30600603 (.node 0x1e98180525a1c34e830600603 .nil .nil) .nil)) (.node 0x1e981885252043060060304a8 (.node 0x1e981881c52043060060304a8 (.node 0x1e981880052043060060304a8 .nil .nil) .nil) (.node 0x1e981885e5204306006030400 .nil .nil)))

def q6_6 : BinaryTree ℕ :=
  .node 0x1e981b072520429010cbc0603 (.node 0x1e981885e86535204306004a8 (.node 0x1e981885e520434e830600603 (.node 0x1e981885e520434e829010603 (.node 0x1e981885e520430602f0304a8 .nil .nil) .nil) (.node 0x1e981885e5a1c3060060304a8 (.node 0x1e981885e56ac520430600603 .nil .nil) .nil)) (.node 0x1e981b0725204081c06030400 (.node 0x1e981b07252040800060304a8 (.node 0x1e981b0605204081c060304a8 .nil .nil) .nil) (.node 0x1e981b07252040cbc081c0603 .nil .nil))) (.node 0x1e981b0725a1c5204060304a8 (.node 0x1e981b0725204387c060304a8 (.node 0x1e981b072520434e8081c0603 (.node 0x1e981b07252042f03081c04a8 .nil .nil) .nil) (.node 0x1e981b0725a1c3060060304a8 (.node 0x1e981b07256ac5204081c0603 .nil .nil) .nil)) (.node 0x1e981b87e52043060060304a8 (.node 0x1e981b072885e5204060304a8 (.node 0x1e981b07286535204081c04a8 .nil .nil) .nil) (.node 0x1e981b87eb0725204060304a8 .nil .nil)))

def q6_7 : BinaryTree ℕ :=
  .node 0x180005204400034e82901081c0603 (.node 0x1e981d2565a1c3060060304a8 (.node 0x1e981c5a8b0725204081c0603 (.node 0x1e981c5a8885e520430600603 (.node 0x1e981c5a8865352043060081c .nil .nil) .nil) (.node 0x1e981d25656ac3060081c0603 (.node 0x1e981d2043060081c060304a8 .nil .nil) .nil)) (.node 0x1800052044000306029010cbc0603 (.node 0x1e981da5e5a1c3060060304a8 (.node 0x1e981da5e52043060060304a8 .nil .nil) .nil) (.node 0x180005204400030602f03081c04a8 .nil .nil))) (.node 0x18000706052042901081c060304a8 (.node 0x180005a1c400030602901060304a8 (.node 0x180005204460330602901081c04a8 (.node 0x18000520444a830602901081c0603 .nil .nil) .nil) (.node 0x18000690152043060081c060304a8 .nil .nil)) (.node 0x1c000520430602901081c060304a8 (.node 0x1c000520430602901081c06030400 (.node 0x1c0005204306029010800060304a8 .nil .nil) .nil) (.node 0x1c0005204306029010cbc060304a8 .nil .nil)))

def q6_8 : BinaryTree ℕ :=
  .node 0x1c0008052520434e82901081c0603 (.node 0x1c00056ac520430602901081c0603 (.node 0x1c000520434e82901081c060304a8 (.node 0x1c000520430602f032901081c04a8 (.node 0x1c000520430602f03081c060304a8 .nil .nil) .nil) (.node 0x1c0005204387c30602901060304a8 (.node 0x1c000520434e830602901081c0603 .nil .nil) .nil)) (.node 0x1c00080525204306029010cbc0603 (.node 0x1c0005a1c520430602901060304a8 (.node 0x1c0005a1c30602901081c060304a8 .nil .nil) .nil) (.node 0x1c0008052520430602f03081c04a8 .nil .nil))) (.node 0x1c1808000520430602901081c0600 (.node 0x1c000885e520430602901060304a8 (.node 0x1c0008653520430602901081c04a8 (.node 0x1c00080525a1c30602901060304a8 .nil .nil) .nil) (.node 0x1c1808000520430602800060304a8 (.node 0x1c000b07252042901081c060304a8 .nil .nil) .nil)) (.node 0x1c18080005204306029010cbc0603 (.node 0x1c18080005204306029010ca80603 (.node 0x1c18080005204306029010c1c0603 .nil .nil) .nil) (.node 0x1c1808000520430602f03080004a8 .nil .nil)))

def q6_9 : BinaryTree ℕ :=
  .node 0x1c1808000520434e82f03081c0603 (.node 0x1c1808000520434602901081c0603 (.node 0x1c1808000520430602f030cbc0603 (.node 0x1c1808000520430602f030cbc04a8 (.node 0x1c1808000520430602f03081c04a8 .nil .nil) .nil) (.node 0x1c1808000520430602f0329010cbc (.node 0x1c1808000520430602f030cbc081c .nil .nil) .nil)) (.node 0x1c1808000520434e829010cbc0603 (.node 0x1c1808000520434e82901081c0603 (.node 0x1c1808000520434e8290108000603 .nil .nil) .nil) (.node 0x1c1808000520434e82f03081c04a8 .nil .nil))) (.node 0x1c180800052043cfc306029010603 (.node 0x1c1808000520438602901060304a8 (.node 0x1c1808000520434e830602f03081c (.node 0x1c1808000520434e82f032901081c .nil .nil) .nil) (.node 0x1c18080005204387c34e829010603 (.node 0x1c18080005204387c30602f0304a8 .nil .nil) .nil)) (.node 0x1c180800056ac520430602f03081c (.node 0x1c1808000560430602901081c0603 (.node 0x1c180800052043cfc34e829010603 .nil .nil) .nil) (.node 0x1c18080005a0430602901060304a8 .nil .nil)))

def q6_10 : BinaryTree ℕ :=
  .node 0x1c18080005ebc5a1c306029010603 (.node 0x1c18080005a1c34e8306029010603 (.node 0x1c18080005a1c30602f03060304a8 (.node 0x1c18080005a1c306029010cbc0603 (.node 0x1c18080005a1c30602901060304a8 .nil .nil) .nil) (.node 0x1c18080005a1c30602f03290104a8 (.node 0x1c18080005a1c30602f03081c04a8 .nil .nil) .nil)) (.node 0x1c18080005a1c56ac306029010603 (.node 0x1c18080005a1c520434e829010603 (.node 0x1c18080005a1c520430602f0304a8 .nil .nil) .nil) (.node 0x1c18080005ebc5204306029010603 .nil .nil))) (.node 0x1c1808010520430602f03081c04a8 (.node 0x1c1808002520434e82901081c0603 (.node 0x1c1808002520430602f03081c04a8 (.node 0x1c18080025204306029010cbc0603 .nil .nil) .nil) (.node 0x1c18080105204306029010cbc0603 (.node 0x1c18080025a1c30602901060304a8 .nil .nil) .nil)) (.node 0x1c18080405204306029010cbc0603 (.node 0x1c18080105a1c30602901060304a8 (.node 0x1c1808010520434e82901081c0603 .nil .nil) .nil) (.node 0x1c1808040520430602f03081c04a8 .nil .nil)))

def q6_11 : BinaryTree ℕ :=
  .node 0x1c1808052520430602901081c0600 (.node 0x1c1808052520430602603080004a8 (.node 0x1c1808052520430000800060304a8 (.node 0x1c1808052520428001000060304a8 (.node 0x1c18080405a1c30602901060304a8 .nil .nil) .nil) (.node 0x1c1808052520430002f03081c04a8 (.node 0x1c18080525204300029010cbc0603 .nil .nil) .nil)) (.node 0x1c18080525204306028000cbc0603 (.node 0x1c1808052520430602800060304a8 (.node 0x1c180805252043060280006030400 .nil .nil) .nil) (.node 0x1c180805252043060290108000600 .nil .nil))) (.node 0x1c18080525204306029010cac0603 (.node 0x1c18080525204306029010c3c0603 (.node 0x1c18080525204306029010c1c0603 (.node 0x1c18080525204306029010c000603 .nil .nil) .nil) (.node 0x1c18080525204306029010ca80603 (.node 0x1c18080525204306029010c9c0603 .nil .nil) .nil)) (.node 0x1c18080525204306029010cbc0603 (.node 0x1c18080525204306029010cbc0600 (.node 0x1c18080525204306029010cb80603 .nil .nil) .nil) (.node 0x1c18080525204306029010cbc0643 .nil .nil)))

def q6_12 : BinaryTree ℕ :=
  .node 0x1c1808052520430602b01081c0400 (.node 0x1c18080525204306029010ebc0603 (.node 0x1c18080525204306029010e030cbc (.node 0x1c18080525204306029010e030ca8 (.node 0x1c18080525204306029010cfc0603 .nil .nil) .nil) (.node 0x1c18080525204306029010e1c0603 (.node 0x1c18080525204306029010e1c0600 .nil .nil) .nil)) (.node 0x1c180805252043060290126030cbc (.node 0x1c18080525204306029011cbc0603 (.node 0x1c180805252043060290116030cbc .nil .nil) .nil) (.node 0x1c18080525204306029030cbc0603 .nil .nil))) (.node 0x1c1808052520430602d010cbc0603 (.node 0x1c1808052520430602ca829010603 (.node 0x1c1808052520430602ca828000603 (.node 0x1c1808052520430602b010cbc0603 .nil .nil) .nil) (.node 0x1c1808052520430602d010c1c0603 (.node 0x1c1808052520430602cbc29010603 .nil .nil) .nil)) (.node 0x1c1808052520430602f01081c04a8 (.node 0x1c1808052520430602e03280004a8 (.node 0x1c1808052520430602e03081c04a8 .nil .nil) .nil) (.node 0x1c1808052520430602f01081c0600 .nil .nil)))

def q6_13 : BinaryTree ℕ :=
  .node 0x1c1808052520430602f03081c04b8 (.node 0x1c1808052520430602f03081c0408 (.node 0x1c1808052520430602f03080804a8 (.node 0x1c1808052520430602f03080404a8 (.node 0x1c1808052520430602f03080004a8 .nil .nil) .nil) (.node 0x1c1808052520430602f03081c0400 (.node 0x1c1808052520430602f03081004a8 .nil .nil) .nil)) (.node 0x1c1808052520430602f03081c04a8 (.node 0x1c1808052520430602f03081c0480 (.node 0x1c1808052520430602f03081c0420 .nil .nil) .nil) (.node 0x1c1808052520430602f03081c04ac .nil .nil))) (.node 0x1c1808052520430602f03089c04a8 (.node 0x1c1808052520430602f03081c06a8 (.node 0x1c1808052520430602f03081c0600 (.node 0x1c1808052520430602f03081c04e8 .nil .nil) .nil) (.node 0x1c1808052520430602f03085c04a8 (.node 0x1c1808052520430602f03083c04a8 .nil .nil) .nil)) (.node 0x1c1808052520430602f030c0004a8 (.node 0x1c1808052520430602f030a1c04a8 (.node 0x1c1808052520430602f030a0004a8 .nil .nil) .nil) (.node 0x1c1808052520430602f030c000603 .nil .nil)))

def q6_14 : BinaryTree ℕ :=
  .node 0x1c1808052520430602f030cbc0002 (.node 0x1c1808052520430602f030ca80603 (.node 0x1c1808052520430602f030c1c0603 (.node 0x1c1808052520430602f030c1c04a8 (.node 0x1c1808052520430602f030c1c0400 .nil .nil) .nil) (.node 0x1c1808052520430602f030ca804a8 (.node 0x1c1808052520430602f030c1c081c .nil .nil) .nil)) (.node 0x1c1808052520430602f030cbc0000 (.node 0x1c1808052520430602f030ca8081c (.node 0x1c1808052520430602f030ca80800 .nil .nil) .nil) (.node 0x1c1808052520430602f030cbc0001 .nil .nil))) (.node 0x1c1808052520430602f030cbc0080 (.node 0x1c1808052520430602f030cbc0010 (.node 0x1c1808052520430602f030cbc0008 (.node 0x1c1808052520430602f030cbc0004 .nil .nil) .nil) (.node 0x1c1808052520430602f030cbc0040 (.node 0x1c1808052520430602f030cbc0020 .nil .nil) .nil)) (.node 0x1c1808052520430602f030cbc0400 (.node 0x1c1808052520430602f030cbc0200 (.node 0x1c1808052520430602f030cbc0100 .nil .nil) .nil) (.node 0x1c1808052520430602f030cbc06ab .nil .nil)))

def q6_15 : BinaryTree ℕ :=
  .node 0x1c1808052520430602f03281c04a8 (.node 0x1c1808052520430602f03181c04a8 (.node 0x1c1808052520430602f030ebf0cbc (.node 0x1c1808052520430602f030e1f0cbc (.node 0x1c1808052520430602f030cbc0c00 .nil .nil) .nil) (.node 0x1c1808052520430602f0314a8081c (.node 0x1c1808052520430602f0310000cbc .nil .nil) .nil)) (.node 0x1c1808052520430602f0324a8081c (.node 0x1c1808052520430602f032400081c (.node 0x1c1808052520430602f0320000cbc .nil .nil) .nil) (.node 0x1c1808052520430602f03280004a8 .nil .nil))) (.node 0x1c1808052520430602f032da90cbc (.node 0x1c1808052520430602f0329010ca8 (.node 0x1c1808052520430602f0329010c1c (.node 0x1c1808052520430602f0329010c00 .nil .nil) .nil) (.node 0x1c1808052520430602f03291d0cbc .nil .nil)) (.node 0x1c1808052520430602fab2f030cbc (.node 0x1c1808052520430602f1f2f030cbc (.node 0x1c1808052520430602f032dbd0cbc .nil .nil) .nil) (.node 0x1c1808052520430602fbf2f030cbc .nil .nil)))

def q6_16 : BinaryTree ℕ :=
  .node 0x1c1808052520434602901081c0603 (.node 0x1c1808052520430e02f03081c04a8 (.node 0x1c18080525204307029010cbc0603 (.node 0x1c1808052520430682f03081c04a8 (.node 0x1c18080525204306829010cbc0603 .nil .nil) .nil) (.node 0x1c1808052520430e029010cbc0603 (.node 0x1c1808052520430702f03081c04a8 .nil .nil) .nil)) (.node 0x1c1808052520432602f03081c04a8 (.node 0x1c18080525204326029010cbc0603 (.node 0x1c1808052520432602901081c0400 .nil .nil) .nil) (.node 0x1c180805252043460290108000603 .nil .nil))) (.node 0x1c1808052520434602f03081c0603 (.node 0x1c1808052520434602d01081c0603 (.node 0x1c18080525204346029010cbc0603 (.node 0x1c18080525204346029010c1c0603 .nil .nil) .nil) (.node 0x1c1808052520434602f03081c04a8 (.node 0x1c1808052520434602f03081c0400 .nil .nil) .nil)) (.node 0x1c1808052520434682901081c0603 (.node 0x1c18080525204346030602f03081c (.node 0x1c1808052520434602f032901081c .nil .nil) .nil) (.node 0x1c1808052520434a82901081c0603 .nil .nil)))

def q6_17 : BinaryTree ℕ :=
  .node 0x1c1808052520434e82901081c0703 (.node 0x1c1808052520434e8290108080603 (.node 0x1c1808052520434e82800081c0603 (.node 0x1c1808052520434e82800060304a8 (.node 0x1c1808052520434e8200008000603 .nil .nil) .nil) (.node 0x1c1808052520434e8290108040603 (.node 0x1c1808052520434e8290108000603 .nil .nil) .nil)) (.node 0x1c1808052520434e82901081c0603 (.node 0x1c1808052520434e82901081c0600 (.node 0x1c1808052520434e8290108100603 .nil .nil) .nil) (.node 0x1c1808052520434e82901081c0613 .nil .nil))) (.node 0x1c1808052520434e829010c1c0603 (.node 0x1c1808052520434e82901085c0603 (.node 0x1c1808052520434e82901083c0603 (.node 0x1c1808052520434e82901081e0603 .nil .nil) .nil) (.node 0x1c1808052520434e829010a1c0603 (.node 0x1c1808052520434e82901089c0603 .nil .nil) .nil)) (.node 0x1c1808052520434e829010e03081c (.node 0x1c1808052520434e829010e030800 (.node 0x1c1808052520434e829010ca80603 .nil .nil) .nil) (.node 0x1c1808052520434e829011603081c .nil .nil)))

def q6_18 : BinaryTree ℕ :=
  .node 0x1c1808052520434e82f03081c0002 (.node 0x1c1808052520434e82d01081c0603 (.node 0x1c1808052520434e82901281c0603 (.node 0x1c1808052520434e8290128000603 (.node 0x1c1808052520434e829012603081c .nil .nil) .nil) (.node 0x1c1808052520434e82b01081c0603 (.node 0x1c1808052520434e82903081c0603 .nil .nil) .nil)) (.node 0x1c1808052520434e82f03081c0000 (.node 0x1c1808052520434e82f0308000603 (.node 0x1c1808052520434e82f03080004a8 .nil .nil) .nil) (.node 0x1c1808052520434e82f03081c0001 .nil .nil))) (.node 0x1c1808052520434e82f03081c0080 (.node 0x1c1808052520434e82f03081c0010 (.node 0x1c1808052520434e82f03081c0008 (.node 0x1c1808052520434e82f03081c0004 .nil .nil) .nil) (.node 0x1c1808052520434e82f03081c0040 (.node 0x1c1808052520434e82f03081c0020 .nil .nil) .nil)) (.node 0x1c1808052520434e82f03081c0400 (.node 0x1c1808052520434e82f03081c0200 (.node 0x1c1808052520434e82f03081c0100 .nil .nil) .nil) (.node 0x1c1808052520434e82f03081c06ab .nil .nil)))

def q6_19 : BinaryTree ℕ :=
  .node 0x1c1808052520434e82f032da9081c (.node 0x1c1808052520434e82f032000081c (.node 0x1c1808052520434e82f030cbc081c (.node 0x1c1808052520434e82f030cbc0603 (.node 0x1c1808052520434e82f030cbc04a8 .nil .nil) .nil) (.node 0x1c1808052520434e82f031000081c (.node 0x1c1808052520434e82f030e1f081c .nil .nil) .nil)) (.node 0x1c1808052520434e82f0329010cbc (.node 0x1c1808052520434e82f0329010800 (.node 0x1c1808052520434e82f032400081c .nil .nil) .nil) (.node 0x1c1808052520434e82f03291d081c .nil .nil))) (.node 0x1c1808052520434f82901081c0603 (.node 0x1c1808052520434e8306028000603 (.node 0x1c1808052520434e82fab2f03081c (.node 0x1c1808052520434e82f1f2f03081c .nil .nil) .nil) (.node 0x1c1808052520434e830602f030cbc (.node 0x1c1808052520434e830602f030800 .nil .nil) .nil)) (.node 0x1c1808052520436632800060304a8 (.node 0x1c1808052520436602901081c0603 (.node 0x1c1808052520436602901081c0600 .nil .nil) .nil) (.node 0x1c180805252043663306029010c1c .nil .nil)))

def q6_20 : BinaryTree ℕ :=
  .node 0x1c1808052520438602f03060304a8 (.node 0x1c1808052520438602901060304a8 (.node 0x1c1808052520436eb34e82f03081c (.node 0x1c1808052520436e82901081c0603 (.node 0x1c18080525204366334e82f03081c .nil .nil) .nil) (.node 0x1c180805252043860290106030400 (.node 0x1c1808052520438602800060304a8 .nil .nil) .nil)) (.node 0x1c18080525204386029010e0304a8 (.node 0x1c18080525204386029010cbc0603 (.node 0x1c18080525204386029010ca80603 .nil .nil) .nil) (.node 0x1c180805252043860291d060304a8 .nil .nil))) (.node 0x1c1808052520438682901060304a8 (.node 0x1c1808052520438602f03290104a8 (.node 0x1c1808052520438602f03081c04a8 (.node 0x1c1808052520438602f03080004a8 .nil .nil) .nil) (.node 0x1c18080525204386034e829010603 (.node 0x1c18080525204386030602f0304a8 .nil .nil) .nil)) (.node 0x1c18080525204387c2901160304a8 (.node 0x1c18080525204387c290114a80603 (.node 0x1c1808052520438702901060304a8 .nil .nil) .nil) (.node 0x1c18080525204387c2f03100004a8 .nil .nil)))

def q6_21 : BinaryTree ℕ :=
  .node 0x1c18080525204387c366329010400 (.node 0x1c18080525204387c34e82f0304a8 (.node 0x1c18080525204387c30602f030cbc (.node 0x1c18080525204387c30602f030400 (.node 0x1c18080525204387c30602e0304a8 .nil .nil) .nil) (.node 0x1c18080525204387c34e828000603 (.node 0x1c18080525204387c346029010603 .nil .nil) .nil)) (.node 0x1c18080525204387c34e82f032901 (.node 0x1c18080525204387c34e82f03081c (.node 0x1c18080525204387c34e82f030603 .nil .nil) .nil) (.node 0x1c18080525204387c34e830602f03 .nil .nil))) (.node 0x1c180805252043961281c060304a8 (.node 0x1c18080525204390134e8081c0603 (.node 0x1c18080525204390130600cbc0603 (.node 0x1c18080525204387c36632f0304a8 .nil .nil) .nil) (.node 0x1c1808052520439612800060304a8 (.node 0x1c180805252043901387c060304a8 .nil .nil) .nil)) (.node 0x1c180805252043961387c2f0304a8 (.node 0x1c18080525204396134e82f03081c (.node 0x1c18080525204396130602f030cbc .nil .nil) .nil) (.node 0x1c180805252043c7c306029010603 .nil .nil)))

def q6_22 : BinaryTree ℕ :=
  .node 0x1c180805252043cfc30602f0304a8 (.node 0x1c180805252043ce834e829010603 (.node 0x1c180805252043ce82901081c0603 (.node 0x1c180805252043ce8290108000603 (.node 0x1c180805252043ce82901060304a8 .nil .nil) .nil) (.node 0x1c180805252043ce8306029010603 (.node 0x1c180805252043ce829010ca80603 .nil .nil) .nil)) (.node 0x1c180805252043cfc306028000603 (.node 0x1c180805252043cfc290110000603 (.node 0x1c180805252043ce8386029010603 .nil .nil) .nil) (.node 0x1c180805252043cfc306029010603 .nil .nil))) (.node 0x1c180805252043cfc34e829010603 (.node 0x1c180805252043cfc30602f030cbc (.node 0x1c180805252043cfc30602f03081c (.node 0x1c180805252043cfc30602f030603 .nil .nil) .nil) (.node 0x1c180805252043cfc34e828000603 (.node 0x1c180805252043cfc30602f032901 .nil .nil) .nil)) (.node 0x1c180805252043cfc34e82f03081c (.node 0x1c180805252043cfc34e82f030603 (.node 0x1c180805252043cfc34e82f0304a8 .nil .nil) .nil) (.node 0x1c180805252043cfc34e82f032901 .nil .nil)))

def q6_23 : BinaryTree ℕ :=
  .node 0x1c180805252043feb34e82f03081c (.node 0x1c180805252043de93cfc29010603 (.node 0x1c180805252043cfc387c30602f03 (.node 0x1c180805252043cfc36eb29010603 (.node 0x1c180805252043cfc366329010603 .nil .nil) .nil) (.node 0x1c180805252043de934e82f03081c (.node 0x1c180805252043cfc396129010603 .nil .nil) .nil)) (.node 0x1c180805252043f6334e82f03081c (.node 0x1c180805252043f6330602f030cbc (.node 0x1c180805252043f033060081c04a8 .nil .nil) .nil) (.node 0x1c180805252043f63387c2f0304a8 .nil .nil))) (.node 0x1c18080525204460334e82901081c (.node 0x1c1808052520444a830602f03081c (.node 0x1c18080525204400034e82f03081c (.node 0x1c18080525204400030602f030cbc .nil .nil) .nil) (.node 0x1c180805252044603306029010cbc .nil .nil)) (.node 0x1c180805252044cbc306029010603 (.node 0x1c18080525204481c34e829010603 (.node 0x1c18080525204481c30602f0304a8 .nil .nil) .nil) (.node 0x1c1808052520c306029010cbc0603 .nil .nil)))

def q6_24 : BinaryTree ℕ :=
  .node 0x1c1808052560430602f03081c0400 (.node 0x1c1808052560430602901081c0603 (.node 0x1c1808052521434e82901081c0603 (.node 0x1c1808052521430602f03081c04a8 (.node 0x1c18080525214306029010cbc0603 .nil .nil) .nil) (.node 0x1c1808052560430602901081c0600 (.node 0x1c180805256043060290108000603 .nil .nil) .nil)) (.node 0x1c18080525604306029010cbc0603 (.node 0x1c18080525604306029010c1c0603 (.node 0x1c1808052560430602901081c06ab .nil .nil) .nil) (.node 0x1c1808052560430602d01081c0603 .nil .nil))) (.node 0x1c18080525604366330602901081c (.node 0x1c1808052560430602f032901081c (.node 0x1c1808052560430602f03081c0603 (.node 0x1c1808052560430602f03081c04a8 .nil .nil) .nil) (.node 0x1c1808052560434e82901081c0603 (.node 0x1c1808052560434602901081c0603 .nil .nil) .nil)) (.node 0x1c1808052560730602901081c0600 (.node 0x1c18080525604520430602f03081c (.node 0x1c18080525604387c306029010603 .nil .nil) .nil) (.node 0x1c1808052560730602901081c06a8 .nil .nil)))

def q6_25 : BinaryTree ℕ :=
  .node 0x1c180805256ac5204387c30602f03 (.node 0x1c180805256ac520430602f01081c (.node 0x1c18080525607520434e82f03081c (.node 0x1c18080525607520430602f030cbc (.node 0x1c1808052560734e82901081c0200 .nil .nil) .nil) (.node 0x1c180805256ac5204306028000603 (.node 0x1c1808052560c30602901081c0603 .nil .nil) .nil)) (.node 0x1c180805256ac520434e82f03081c (.node 0x1c180805256ac520430602f030cbc (.node 0x1c180805256ac520430602f030800 .nil .nil) .nil) (.node 0x1c180805256ac5204386029010603 .nil .nil))) (.node 0x1c18080525a04306029010e0304a8 (.node 0x1c18080525a0430602901060304a8 (.node 0x1c18080525a043060290106030400 (.node 0x1c180805256ac560730602f03081c .nil .nil) .nil) (.node 0x1c18080525a04306029010cbc0603 (.node 0x1c18080525a04306029010ca80603 .nil .nil) .nil)) (.node 0x1c18080525a0430602f03081c04a8 (.node 0x1c18080525a0430602f03080004a8 (.node 0x1c18080525a0430602f03060304a8 .nil .nil) .nil) (.node 0x1c18080525a0430602f03290104a8 .nil .nil)))

def q6_26 : BinaryTree ℕ :=
  .node 0x1c18080525a1c30602800060304a8 (.node 0x1c18080525a04520434e829010603 (.node 0x1c18080525a0434e8306029010603 (.node 0x1c18080525a0434e82901081c0603 (.node 0x1c18080525a0434e8290108000603 .nil .nil) .nil) (.node 0x1c18080525a04520430602f0304a8 (.node 0x1c18080525a0438602901060304a8 .nil .nil) .nil)) (.node 0x1c18080525a1430602901060304a8 (.node 0x1c18080525a0c30602901060304a8 (.node 0x1c18080525a0456ac306029010603 .nil .nil) .nil) (.node 0x1c18080525a1c30002901060304a8 .nil .nil))) (.node 0x1c18080525a1c3060290106030480 (.node 0x1c18080525a1c3060290106030400 (.node 0x1c18080525a1c30602901060004a8 (.node 0x1c18080525a1c3060290104000200 .nil .nil) .nil) (.node 0x1c18080525a1c3060290106030420 (.node 0x1c18080525a1c3060290106030408 .nil .nil) .nil)) (.node 0x1c18080525a1c30602901060304b8 (.node 0x1c18080525a1c30602901060304ac (.node 0x1c18080525a1c30602901060304a8 .nil .nil) .nil) (.node 0x1c18080525a1c30602901060304e8 .nil .nil)))

def q6_27 : BinaryTree ℕ :=
  .node 0x1c18080525a1c3060290124a80603 (.node 0x1c18080525a1c306029010c1c0603 (.node 0x1c18080525a1c3060290106a80603 (.node 0x1c18080525a1c30602901064304a8 (.node 0x1c18080525a1c3060290106030600 .nil .nil) .nil) (.node 0x1c18080525a1c30602901081c0600 (.node 0x1c18080525a1c30602901070304a8 .nil .nil) .nil)) (.node 0x1c18080525a1c3060290114a80603 (.node 0x1c18080525a1c306029010e0304a8 (.node 0x1c18080525a1c306029010ca80603 .nil .nil) .nil) (.node 0x1c18080525a1c30602901160304a8 .nil .nil))) (.node 0x1c18080525a1c30602d01060304a8 (.node 0x1c18080525a1c30602981060304a8 (.node 0x1c18080525a1c30602903060304a8 (.node 0x1c18080525a1c30602901260304a8 .nil .nil) .nil) (.node 0x1c18080525a1c30602d0106030400 (.node 0x1c18080525a1c30602b01060304a8 .nil .nil) .nil)) (.node 0x1c18080525a1c30602f0304a80002 (.node 0x1c18080525a1c30602f0304a80001 (.node 0x1c18080525a1c30602f0304a80000 .nil .nil) .nil) (.node 0x1c18080525a1c30602f0304a80004 .nil .nil)))

def q6_28 : BinaryTree ℕ :=
  .node 0x1c18080525a1c30602f03081c0400 (.node 0x1c18080525a1c30602f0304a80200 (.node 0x1c18080525a1c30602f0304a80040 (.node 0x1c18080525a1c30602f0304a80020 (.node 0x1c18080525a1c30602f0304a80010 .nil .nil) .nil) (.node 0x1c18080525a1c30602f0304a80100 (.node 0x1c18080525a1c30602f0304a80080 .nil .nil) .nil)) (.node 0x1c18080525a1c30602f0306ab04a8 (.node 0x1c18080525a1c30602f0306030400 (.node 0x1c18080525a1c30602f0304a80400 .nil .nil) .nil) (.node 0x1c18080525a1c30602f03080004a8 .nil .nil))) (.node 0x1c18080525a1c30602f03100004a8 (.node 0x1c18080525a1c30602f030cbc0603 (.node 0x1c18080525a1c30602f030cbc04a8 (.node 0x1c18080525a1c30602f030a0004a8 .nil .nil) .nil) (.node 0x1c18080525a1c30602f030e1f04a8 (.node 0x1c18080525a1c30602f030cbc081c .nil .nil) .nil)) (.node 0x1c18080525a1c30602f0329010cbc (.node 0x1c18080525a1c30602f0329010400 (.node 0x1c18080525a1c30602f03200004a8 .nil .nil) .nil) (.node 0x1c18080525a1c30602f03291d04a8 .nil .nil)))

def q6_29 : BinaryTree ℕ :=
  .node 0x1c18080525a1c34e830602f0304a8 (.node 0x1c18080525a1c3460290106030400 (.node 0x1c18080525a1c30622901060304a8 (.node 0x1c18080525a1c30602fab2f0304a8 (.node 0x1c18080525a1c30602f1f2f0304a8 .nil .nil) .nil) (.node 0x1c18080525a1c32602901060304a8 (.node 0x1c18080525a1c30e02901060304a8 .nil .nil) .nil)) (.node 0x1c18080525a1c3460306029010603 (.node 0x1c18080525a1c34602901081c0603 (.node 0x1c18080525a1c34602901060304a8 .nil .nil) .nil) (.node 0x1c18080525a1c34e8290110000603 .nil .nil))) (.node 0x1c18080525a1c366334e829010603 (.node 0x1c18080525a1c34e830602f032901 (.node 0x1c18080525a1c34e830602f03081c (.node 0x1c18080525a1c34e830602f030603 .nil .nil) .nil) (.node 0x1c18080525a1c366330602f0304a8 (.node 0x1c18080525a1c3663306029010400 .nil .nil) .nil)) (.node 0x1c18080525a1c39013060060304a8 (.node 0x1c18080525a1c387c30602f0304a8 (.node 0x1c18080525a1c38602901060304a8 .nil .nil) .nil) (.node 0x1c18080525a1c39612000060304a8 .nil .nil)))

def q6_30 : BinaryTree ℕ :=
  .node 0x1c18080525a1c520434e82f0304a8 (.node 0x1c18080525a1c46033060290104a8 (.node 0x1c18080525a1c3f6330602f0304a8 (.node 0x1c18080525a1c3cfc306029010603 (.node 0x1c18080525a1c396134e829010603 .nil .nil) .nil) (.node 0x1c18080525a1c44a8306029010603 (.node 0x1c18080525a1c400030602f0304a8 .nil .nil) .nil)) (.node 0x1c18080525a1c520430602f030cbc (.node 0x1c18080525a1c520430602f030400 (.node 0x1c18080525a1c5204306029010600 .nil .nil) .nil) (.node 0x1c18080525a1c5204346029010603 .nil .nil))) (.node 0x1c18080525a1c560730602f0304a8 (.node 0x1c18080525a1c520434e82f032901 (.node 0x1c18080525a1c520434e82f03081c (.node 0x1c18080525a1c520434e82f030603 .nil .nil) .nil) (.node 0x1c18080525a1c5604306029010603 (.node 0x1c18080525a1c520434e830602f03 .nil .nil) .nil)) (.node 0x1c18080525a1c56ac30602f0304a8 (.node 0x1c18080525a1c56ac306029010600 (.node 0x1c18080525a1c560734e829010603 .nil .nil) .nil) (.node 0x1c18080525a1c56ac30602f030603 .nil .nil)))

def q6_31 : BinaryTree ℕ :=
  .node 0x1c18080525eac5204306029010603 (.node 0x1c18080525e1c306029010c1c0603 (.node 0x1c18080525e1c3060290106030400 (.node 0x1c18080525a1c56ac520430602f03 (.node 0x1c18080525a1c56ac30602f032901 .nil .nil) .nil) (.node 0x1c18080525e1c30602901081c0603 (.node 0x1c18080525e1c30602901060304a8 .nil .nil) .nil)) (.node 0x1c18080525e1c5a1c306029010603 (.node 0x1c18080525e1c5604306029010603 (.node 0x1c18080525e1c5204306029010603 .nil .nil) .nil) (.node 0x1c18080525e1f5a1c30602f0304a8 .nil .nil))) (.node 0x1c18080525ebc520430602f030603 (.node 0x1c18080525ebc5204306029010603 (.node 0x1c18080525ebc5204306029010600 (.node 0x1c18080525eac5a04306029010603 .nil .nil) .nil) (.node 0x1c18080525ebc520430602f0304a8 .nil .nil)) (.node 0x1c18080525ebc520430602f032901 (.node 0x1c18080525ebc520430602f030cbc (.node 0x1c18080525ebc520430602f03081c .nil .nil) .nil) (.node 0x1c18080525ebc520434e829010603 .nil .nil)))

def q6_32 : BinaryTree ℕ :=
  .node 0x1c18080526901520434e8081c0603 (.node 0x1c18080525ebc5a1c30602f03081c (.node 0x1c18080525ebc5a1c306029010603 (.node 0x1c18080525ebc5a1c306029010600 (.node 0x1c18080525ebc56ac520430602f03 .nil .nil) .nil) (.node 0x1c18080525ebc5a1c30602f030603 (.node 0x1c18080525ebc5a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1c18080525ebc5e1f306029010603 (.node 0x1c18080525ebc5a1c520430602f03 (.node 0x1c18080525ebc5a1c30602f032901 .nil .nil) .nil) (.node 0x1c18080526901520430600cbc0603 .nil .nil))) (.node 0x1c1808052720430600800060304a8 (.node 0x1c18080527060520429010cbc0603 (.node 0x1c18080526f0352043060081c04a8 (.node 0x1c180805269015a1c3060060304a8 .nil .nil) .nil) (.node 0x1c180805270605a1c2901060304a8 (.node 0x1c1808052706052042f03081c04a8 .nil .nil) .nil)) (.node 0x1c1808052720434e82901081c0603 (.node 0x1c1808052720430602f03081c04a8 (.node 0x1c18080527204306029010cbc0603 .nil .nil) .nil) (.node 0x1c180805272043961081c060304a8 .nil .nil)))

def q6_33 : BinaryTree ℕ :=
  .node 0x1c180805276ec5a1c306029010603 (.node 0x1c180805272645a1c30602f0304a8 (.node 0x1c180805272643901081c060304a8 (.node 0x1c180805272642f031000081c04a8 (.node 0x1c1808052726429011603081c04a8 .nil .nil) .nil) (.node 0x1c18080527264520434e82f03081c (.node 0x1c18080527264520430602f030cbc .nil .nil) .nil)) (.node 0x1c180805276ec520430602f03081c (.node 0x1c180805274e852042901081c0603 (.node 0x1c180805272645a1c34e829010603 .nil .nil) .nil) (.node 0x1c180805276ec520434e82f03081c .nil .nil))) (.node 0x1c18080527a7c520434e829010603 (.node 0x1c18080527a1c30602901060304a8 (.node 0x1c18080527a0430602901060304a8 (.node 0x1c18080527a0430602800060304a8 .nil .nil) .nil) (.node 0x1c18080527a7c520430602f0304a8 (.node 0x1c18080527a7c29011000060304a8 .nil .nil) .nil)) (.node 0x1c18080527b05520430602f030cbc (.node 0x1c18080527b05520430600ca80603 (.node 0x1c18080527a7c5a1c30602f0304a8 .nil .nil) .nil) (.node 0x1c18080527b05520434e808000603 .nil .nil)))

def q6_34 : BinaryTree ℕ :=
  .node 0x1c18080527efc5a1c306029010603 (.node 0x1c18080527b055ebc306029010603 (.node 0x1c18080527b0556ac30602f03081c (.node 0x1c18080527b0556ac306008000603 (.node 0x1c18080527b0552043860060304a8 .nil .nil) .nil) (.node 0x1c18080527b055a1c34e829010603 (.node 0x1c18080527b055a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1c18080527efc5204306029010603 (.node 0x1c18080527b1d5ebc306029010603 (.node 0x1c18080527b1d5a1c30602f0304a8 .nil .nil) .nil) (.node 0x1c18080527efc520434e829010603 .nil .nil))) (.node 0x1c18080528000520430602f030cbc (.node 0x1c18080527f0756ac30602f03081c (.node 0x1c18080527f07520434e82f03081c (.node 0x1c18080527f07520430602f030cbc .nil .nil) .nil) (.node 0x1c18080527f1f5a1c30602f0304a8 (.node 0x1c18080527f075a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1c18080535204306029010cbc0603 (.node 0x1c180805280005a1c30602f0304a8 (.node 0x1c18080528000520434e82f03081c .nil .nil) .nil) (.node 0x1c1808053520430602f03081c04a8 .nil .nil)))

def q6_35 : BinaryTree ℕ :=
  .node 0x1c1808072520430602f03081c04a8 (.node 0x1c180805a5204306029010cbc0603 (.node 0x1c1808056520430602f03081c04a8 (.node 0x1c18080565204306029010cbc0603 (.node 0x1c18080535a1c30602901060304a8 .nil .nil) .nil) (.node 0x1c18080565a1c30602901060304a8 (.node 0x1c1808056520434e82901081c0603 .nil .nil) .nil)) (.node 0x1c180805a5a1c30602901060304a8 (.node 0x1c180805a520434e82901081c0603 (.node 0x1c180805a520430602f03081c04a8 .nil .nil) .nil) (.node 0x1c18080725204306029010cbc0603 .nil .nil))) (.node 0x1c1808252520434e82901081c0603 (.node 0x1c1808252520430602901081c0400 (.node 0x1c18080725a1c30602901060304a8 (.node 0x1c1808072520434e82901081c0603 .nil .nil) .nil) (.node 0x1c1808252520430602f03081c04a8 (.node 0x1c18082525204306029010cbc0603 .nil .nil) .nil)) (.node 0x1c18084525204306029010c1c0603 (.node 0x1c1808400520430602901081c0603 (.node 0x1c18082525a1c30602901060304a8 .nil .nil) .nil) (.node 0x1c18084525204306029010cbc0603 .nil .nil)))

def q6_36 : BinaryTree ℕ :=
  .node 0x1c18084a880525a1c306029010603 (.node 0x1c18084525a1c3060290106030400 (.node 0x1c1808452520434602901081c0603 (.node 0x1c1808452520430602f03081c04a8 (.node 0x1c1808452520430602f03081c0400 .nil .nil) .nil) (.node 0x1c1808452560430602901081c0603 (.node 0x1c1808452520434e82901081c0603 .nil .nil) .nil)) (.node 0x1c18084a880005a1c306029010603 (.node 0x1c18084a88000520430602f03081c (.node 0x1c18084525a1c30602901060304a8 .nil .nil) .nil) (.node 0x1c18084a88052520430602f03081c .nil .nil))) (.node 0x1c1808603520430602901081c04a8 (.node 0x1c18084fa80525a1c30602f0304a8 (.node 0x1c18084fa8052520434e82f03081c (.node 0x1c18084fa8052520430602f030cbc .nil .nil) .nil) (.node 0x1c1808603520430602901081c0400 (.node 0x1c1808603520430602901080004a8 .nil .nil) .nil)) (.node 0x1c18086035204306029010cbc081c (.node 0x1c18086035204306029010cbc0603 (.node 0x1c18086035204306029010cbc04a8 .nil .nil) .nil) (.node 0x1c1808603520430602f03081c04a8 .nil .nil)))

def q6_37 : BinaryTree ℕ :=
  .node 0x1c180860380525204306029010cbc (.node 0x1c18086035a1c30602901081c04a8 (.node 0x1c18086035204387c3060290104a8 (.node 0x1c1808603520434e830602901081c (.node 0x1c1808603520434e82901081c0603 .nil .nil) .nil) (.node 0x1c18086035a1c30602901060304a8 (.node 0x1c180860356ac520430602901081c .nil .nil) .nil)) (.node 0x1c18086038000520434e82901081c (.node 0x1c180860380005204306029010cbc (.node 0x1c18086035a1c52043060290104a8 .nil .nil) .nil) (.node 0x1c180860380005a1c3060290104a8 .nil .nil))) (.node 0x1c1808652520430602901081c04a8 (.node 0x1c180860384a8520430602901081c (.node 0x1c180860380525a1c3060290104a8 (.node 0x1c18086038052520434e82901081c .nil .nil) .nil) (.node 0x1c1808643520430602901081c04a8 (.node 0x1c1808613520430602901081c04a8 .nil .nil) .nil)) (.node 0x1c1808653520430002901081c04a8 (.node 0x1c180865256ac520430602901081c (.node 0x1c1808652520430602901081c0600 .nil .nil) .nil) (.node 0x1c1808653520430602000080004a8 .nil .nil)))

def q6_38 : BinaryTree ℕ :=
  .node 0x1c1808653520430602901081c04a8 (.node 0x1c1808653520430602901081004a8 (.node 0x1c1808653520430602901080004a8 (.node 0x1c180865352043060290108000400 (.node 0x1c1808653520430602800081c04a8 .nil .nil) .nil) (.node 0x1c1808653520430602901080804a8 (.node 0x1c1808653520430602901080404a8 .nil .nil) .nil)) (.node 0x1c1808653520430602901081c0420 (.node 0x1c1808653520430602901081c0408 (.node 0x1c1808653520430602901081c0400 .nil .nil) .nil) (.node 0x1c1808653520430602901081c0480 .nil .nil))) (.node 0x1c1808653520430602901083c04a8 (.node 0x1c1808653520430602901081c0600 (.node 0x1c1808653520430602901081c05a8 (.node 0x1c1808653520430602901081c04ac .nil .nil) .nil) (.node 0x1c1808653520430602901081e04a8 (.node 0x1c1808653520430602901081c06a8 .nil .nil) .nil)) (.node 0x1c18086535204306029010a1c04a8 (.node 0x1c1808653520430602901089c04a8 (.node 0x1c1808653520430602901085c04a8 .nil .nil) .nil) (.node 0x1c18086535204306029010c1c0400 .nil .nil)))

def q6_39 : BinaryTree ℕ :=
  .node 0x1c1808653520430602901280004a8 (.node 0x1c18086535204306029010cbc0400 (.node 0x1c18086535204306029010ca80603 (.node 0x1c18086535204306029010ca804a8 (.node 0x1c18086535204306029010c1c0603 .nil .nil) .nil) (.node 0x1c18086535204306029010ca8081c (.node 0x1c18086535204306029010ca80800 .nil .nil) .nil)) (.node 0x1c1808653520430602901181c04a8 (.node 0x1c180865352043060290114a8081c (.node 0x1c18086535204306029010cbc06ab .nil .nil) .nil) (.node 0x1c180865352043060290124a8081c .nil .nil))) (.node 0x1c1808653520430602b01081c04a8 (.node 0x1c180865352043060291d080004a8 (.node 0x1c1808653520430602903081c04a8 (.node 0x1c1808653520430602901281c04a8 .nil .nil) .nil) (.node 0x1c1808653520430602981081c04a8 .nil .nil)) (.node 0x1c1808653520430602da929010cbc (.node 0x1c1808653520430602d01081c04a8 (.node 0x1c1808653520430602d01081c0400 .nil .nil) .nil) (.node 0x1c1808653520430602f03080004a8 .nil .nil)))

def q6_40 : BinaryTree ℕ :=
  .node 0x1c1808653520434602901081c04a8 (.node 0x1c1808653520430682901081c04a8 (.node 0x1c1808653520430602f030cbc081c (.node 0x1c1808653520430602f030cbc0603 (.node 0x1c1808653520430602f030cbc04a8 .nil .nil) .nil) (.node 0x1c1808653520430622901081c04a8 (.node 0x1c1808653520430602f0329010cbc .nil .nil) .nil)) (.node 0x1c1808653520432602901081c04a8 (.node 0x1c1808653520430e02901081c04a8 (.node 0x1c1808653520430702901081c04a8 .nil .nil) .nil) (.node 0x1c1808653520434602901081c0400 .nil .nil))) (.node 0x1c1808653520434e829010cbc04a8 (.node 0x1c1808653520434e8290108000603 (.node 0x1c1808653520434e82901080004a8 (.node 0x1c1808653520434602901081c0603 .nil .nil) .nil) (.node 0x1c1808653520434e82901081c06ab (.node 0x1c1808653520434e82901081c0400 .nil .nil) .nil)) (.node 0x1c1808653520434e829010e1f081c (.node 0x1c1808653520434e829010cbc081c (.node 0x1c1808653520434e829010cbc0603 .nil .nil) .nil) (.node 0x1c1808653520434e82da92901081c .nil .nil)))

def q6_41 : BinaryTree ℕ :=
  .node 0x1c18086535204387c3060280004a8 (.node 0x1c1808653520438602901060304a8 (.node 0x1c1808653520434e8306029010cbc (.node 0x1c1808653520434e82f032901081c (.node 0x1c1808653520434e82f03081c0603 .nil .nil) .nil) (.node 0x1c180865352043663306029010cbc (.node 0x1c1808653520434e830602f03081c .nil .nil) .nil)) (.node 0x1c1808653520438603060290104a8 (.node 0x1c1808653520438602901081c04a8 (.node 0x1c1808653520438602901080004a8 .nil .nil) .nil) (.node 0x1c18086535204387c2901100004a8 .nil .nil))) (.node 0x1c1808653520439013060081c04a8 (.node 0x1c18086535204387c34e8290104a8 (.node 0x1c18086535204387c30602f0304a8 (.node 0x1c18086535204387c306029010400 .nil .nil) .nil) (.node 0x1c18086535204387c3663290104a8 (.node 0x1c18086535204387c34e829010603 .nil .nil) .nil)) (.node 0x1c180865352043cfc3060290104a8 (.node 0x1c180865352043961387c290104a8 (.node 0x1c1808653520439612000081c04a8 .nil .nil) .nil) (.node 0x1c180865352043cfc306029010603 .nil .nil)))

def q6_42 : BinaryTree ℕ :=
  .node 0x1c180865356ac5204306029010800 (.node 0x1c1808653560430602901081c04a8 (.node 0x1c18086535204481c3060290104a8 (.node 0x1c1808653520444a830602901081c (.node 0x1c180865352043cfc34e829010603 .nil .nil) .nil) (.node 0x1c1808653560430602901081c0400 (.node 0x1c1808653520c30602901081c04a8 .nil .nil) .nil)) (.node 0x1c180865356075204306029010cbc (.node 0x1c18086535604520430602901081c (.node 0x1c1808653560430602901081c0603 .nil .nil) .nil) (.node 0x1c18086535607520434e82901081c .nil .nil))) (.node 0x1c18086535a0430602901060304a8 (.node 0x1c180865356ac520434e82901081c (.node 0x1c180865356ac520430602f03081c (.node 0x1c180865356ac5204306029010cbc .nil .nil) .nil) (.node 0x1c180865356ac560730602901081c (.node 0x1c180865356ac5204387c30602901 .nil .nil) .nil)) (.node 0x1c18086535a0452043060290104a8 (.node 0x1c18086535a0430602901081c04a8 (.node 0x1c18086535a0430602901080004a8 .nil .nil) .nil) (.node 0x1c18086535a1c3060290104a80200 .nil .nil)))

def q6_43 : BinaryTree ℕ :=
  .node 0x1c18086535a1c520434e829010603 (.node 0x1c18086535a1c34e8306029010603 (.node 0x1c18086535a1c30602f03060304a8 (.node 0x1c18086535a1c306029010cbc0603 (.node 0x1c18086535a1c3060290106ab04a8 .nil .nil) .nil) (.node 0x1c18086535a1c30602f03290104a8 (.node 0x1c18086535a1c30602f03081c04a8 .nil .nil) .nil)) (.node 0x1c18086535a1c520430602f0304a8 (.node 0x1c18086535a1c5204306029010400 (.node 0x1c18086535a1c36633060290104a8 .nil .nil) .nil) (.node 0x1c18086535a1c520434e8290104a8 .nil .nil))) (.node 0x1c18086535ebc52043060290104a8 (.node 0x1c18086535a1c56ac306029010603 (.node 0x1c18086535a1c56ac3060290104a8 (.node 0x1c18086535a1c56073060290104a8 .nil .nil) .nil) (.node 0x1c18086535a1c56ac520430602901 (.node 0x1c18086535a1c56ac30602901081c .nil .nil) .nil)) (.node 0x1c18086535ebc5a1c306029010603 (.node 0x1c18086535ebc56ac520430602901 (.node 0x1c18086535ebc5204306029010603 .nil .nil) .nil) (.node 0x1c1808653690152043060081c04a8 .nil .nil)))

def q6_44 : BinaryTree ℕ :=
  .node 0x1c18086538052520434e82f03081c (.node 0x1c18086537b055a1c3060290104a8 (.node 0x1c18086537a7c52043060290104a8 (.node 0x1c180865372645a1c3060290104a8 (.node 0x1c1808653720430602901081c04a8 .nil .nil) .nil) (.node 0x1c18086537b0556ac30602901081c (.node 0x1c18086537b0552043060080004a8 .nil .nil) .nil)) (.node 0x1c18086538052520430602f030cbc (.node 0x1c180865380525204306029010ca8 (.node 0x1c1808653805252043060280004a8 .nil .nil) .nil) (.node 0x1c18086538052520434e829010cbc .nil .nil))) (.node 0x1c18086538400520430602901081c (.node 0x1c180865380525a043060290104a8 (.node 0x1c18086538052560430602901081c (.node 0x1c1808653805252043860290104a8 .nil .nil) .nil) (.node 0x1c180865380525a1c56ac30602901 (.node 0x1c180865380525a1c30602f0304a8 .nil .nil) .nil)) (.node 0x1c180881c52043060290106030400 (.node 0x1c1808800520430602901060304a8 (.node 0x1c180865384a8520430602901081c .nil .nil) .nil) (.node 0x1c180881c520430602901060304a8 .nil .nil)))

def q6_45 : BinaryTree ℕ :=
  .node 0x1c180881c8052520430602f0304a8 (.node 0x1c180881c520434e8306029010603 (.node 0x1c180881c520430602f03290104a8 (.node 0x1c180881c520430602f03081c04a8 (.node 0x1c180881c520430602f03060304a8 .nil .nil) .nil) (.node 0x1c180881c520434e82901081c0603 (.node 0x1c180881c520434e82901060304a8 .nil .nil) .nil)) (.node 0x1c180881c8000520430602f0304a8 (.node 0x1c180881c5a1c30602901060304a8 (.node 0x1c180881c56ac5204306029010603 .nil .nil) .nil) (.node 0x1c180881c8000520434e829010603 .nil .nil))) (.node 0x1c180885252043060290106030400 (.node 0x1c180881c860352043060290104a8 (.node 0x1c180881c84a85204306029010603 (.node 0x1c180881c8052520434e829010603 .nil .nil) .nil) (.node 0x1c180881e520430602901060304a8 (.node 0x1c180881c865352043060290104a8 .nil .nil) .nil)) (.node 0x1c18088525204306029010cbc0603 (.node 0x1c18088525204306029010ca80603 (.node 0x1c1808852520430602901060304a8 .nil .nil) .nil) (.node 0x1c18088525204306029010e0304a8 .nil .nil)))

def q6_46 : BinaryTree ℕ :=
  .node 0x1c18088527b0552043060060304a8 (.node 0x1c1808852520434e8306029010603 (.node 0x1c1808852520434e82901060304a8 (.node 0x1c1808852520430602f03290104a8 (.node 0x1c1808852520430602f03081c04a8 .nil .nil) .nil) (.node 0x1c1808852520434e82901081c0603 (.node 0x1c1808852520434e8290108000603 .nil .nil) .nil)) (.node 0x1c18088525a0430602901060304a8 (.node 0x1c180885256ac5204306029010603 (.node 0x1c1808852520438602901060304a8 .nil .nil) .nil) (.node 0x1c18088525a1c30602901060304a8 .nil .nil))) (.node 0x1c180885e520430002901060304a8 (.node 0x1c1808856520430602901060304a8 (.node 0x1c1808852865352043060290104a8 (.node 0x1c18088528052520434e829010603 .nil .nil) .nil) (.node 0x1c180885c520430602901060304a8 (.node 0x1c180885a520430602901060304a8 .nil .nil) .nil)) (.node 0x1c180885e520430602901060004a8 (.node 0x1c180885e52043060290104000200 (.node 0x1c180885e520430602800060304a8 .nil .nil) .nil) (.node 0x1c180885e52043060290106030400 .nil .nil)))

def q6_47 : BinaryTree ℕ :=
  .node 0x1c180885e52043060290106a80603 (.node 0x1c180885e520430602901060304e8 (.node 0x1c180885e520430602901060304a8 (.node 0x1c180885e52043060290106030480 (.node 0x1c180885e52043060290106030420 .nil .nil) .nil) (.node 0x1c180885e520430602901060304b8 (.node 0x1c180885e520430602901060304ac .nil .nil) .nil)) (.node 0x1c180885e520430602901061304a8 (.node 0x1c180885e52043060290106030600 (.node 0x1c180885e520430602901060305a8 .nil .nil) .nil) (.node 0x1c180885e520430602901064304a8 .nil .nil))) (.node 0x1c180885e5204306029010ca80603 (.node 0x1c180885e520430602901081c0600 (.node 0x1c180885e520430602901070304a8 (.node 0x1c180885e52043060290106ab0400 .nil .nil) .nil) (.node 0x1c180885e5204306029010c1c0603 .nil .nil)) (.node 0x1c180885e520430602901160304a8 (.node 0x1c180885e52043060290114a80603 (.node 0x1c180885e5204306029010e0304a8 .nil .nil) .nil) (.node 0x1c180885e52043060290124a80603 .nil .nil)))

def q6_48 : BinaryTree ℕ :=
  .node 0x1c180885e520430602f0329010cbc (.node 0x1c180885e520430602f03081c0400 (.node 0x1c180885e520430602d0106030400 (.node 0x1c180885e520430602b01060304a8 (.node 0x1c180885e520430602981060304a8 .nil .nil) .nil) (.node 0x1c180885e520430602f03080004a8 (.node 0x1c180885e520430602d01060304a8 .nil .nil) .nil)) (.node 0x1c180885e520430602f030cbc081c (.node 0x1c180885e520430602f030cbc0603 (.node 0x1c180885e520430602f030cbc04a8 .nil .nil) .nil) (.node 0x1c180885e520430602f0329010400 .nil .nil))) (.node 0x1c180885e520430e02901060304a8 (.node 0x1c180885e520430622901060304a8 (.node 0x1c180885e520430602f032da904a8 (.node 0x1c180885e520430602f03291d04a8 .nil .nil) .nil) (.node 0x1c180885e520430702901060304a8 (.node 0x1c180885e520430682901060304a8 .nil .nil) .nil)) (.node 0x1c180885e520434602901060304a8 (.node 0x1c180885e52043460290106030400 (.node 0x1c180885e520432602901060304a8 .nil .nil) .nil) (.node 0x1c180885e520434602901081c0603 .nil .nil)))

def q6_49 : BinaryTree ℕ :=
  .node 0x1c180885e520434e8290106030100 (.node 0x1c180885e520434e8290106030010 (.node 0x1c180885e520434e8290106030002 (.node 0x1c180885e520434e8290106030001 (.node 0x1c180885e520434e8290106030000 .nil .nil) .nil) (.node 0x1c180885e520434e8290106030008 (.node 0x1c180885e520434e8290106030004 .nil .nil) .nil)) (.node 0x1c180885e520434e8290106030048 (.node 0x1c180885e520434e8290106030040 (.node 0x1c180885e520434e8290106030020 .nil .nil) .nil) (.node 0x1c180885e520434e8290106030080 .nil .nil))) (.node 0x1c180885e520434e829010e1f0603 (.node 0x1c180885e520434e8290106ab0603 (.node 0x1c180885e520434e8290106030400 (.node 0x1c180885e520434e8290106030200 .nil .nil) .nil) (.node 0x1c180885e520434e829010cbc0603 (.node 0x1c180885e520434e8290108000603 .nil .nil) .nil)) (.node 0x1c180885e520434e8291d29010603 (.node 0x1c180885e520434e8290120000603 (.node 0x1c180885e520434e8290110000603 .nil .nil) .nil) (.node 0x1c180885e520434e82da929010603 .nil .nil)))

def q6_50 : BinaryTree ℕ :=
  .node 0x1c180885e5204387c30602f0304a8 (.node 0x1c180885e520434e830602f032901 (.node 0x1c180885e520434e82f0329010603 (.node 0x1c180885e520434e82f03290104a8 (.node 0x1c180885e520434e82f03081c0603 .nil .nil) .nil) (.node 0x1c180885e520434e830602f03081c (.node 0x1c180885e520434e82f032901081c .nil .nil) .nil)) (.node 0x1c180885e520436eb34e829010603 (.node 0x1c180885e5204366334e829010603 (.node 0x1c180885e52043663306029010400 .nil .nil) .nil) (.node 0x1c180885e520438602901060304a8 .nil .nil))) (.node 0x1c180885e52043cfc34e829010603 (.node 0x1c180885e5204396130602f0304a8 (.node 0x1c180885e520439013060060304a8 (.node 0x1c180885e5204387c34e829010603 .nil .nil) .nil) (.node 0x1c180885e52043cfc306029010603 (.node 0x1c180885e5204396134e829010603 .nil .nil) .nil)) (.node 0x1c180885e520444a8306029010603 (.node 0x1c180885e5204400034e829010603 (.node 0x1c180885e52043de934e829010603 .nil .nil) .nil) (.node 0x1c180885e520446033060290104a8 .nil .nil)))

def q6_51 : BinaryTree ℕ :=
  .node 0x1c180885e56ac520434e829010603 (.node 0x1c180885e56073060290104a80200 (.node 0x1c180885e560430602901060304a8 (.node 0x1c180885e56043060290106030400 (.node 0x1c180885e521430602901060304a8 .nil .nil) .nil) (.node 0x1c180885e56045204306029010603 (.node 0x1c180885e560430602901081c0603 .nil .nil) .nil)) (.node 0x1c180885e56ac520430602f03081c (.node 0x1c180885e56ac5204306029010600 (.node 0x1c180885e5607520434e829010603 .nil .nil) .nil) (.node 0x1c180885e56ac520430602f032901 .nil .nil))) (.node 0x1c180885e5a1c30602f03081c04a8 (.node 0x1c180885e5a1c3060290106030400 (.node 0x1c180885e5a0430602901060304a8 (.node 0x1c180885e56ac5607306029010603 .nil .nil) .nil) (.node 0x1c180885e5a1c30602f03060304a8 (.node 0x1c180885e5a1c306029010cbc0603 .nil .nil) .nil)) (.node 0x1c180885e5a1c520430602f0304a8 (.node 0x1c180885e5a1c34e8306029010603 (.node 0x1c180885e5a1c30602f03290104a8 .nil .nil) .nil) (.node 0x1c180885e5a1c520434e829010603 .nil .nil)))

def q6_52 : BinaryTree ℕ :=
  .node 0x1c180885e7b05520434e829010603 (.node 0x1c180885e726429011000060304a8 (.node 0x1c180885e690152043060060304a8 (.node 0x1c180885e5ebc5a1c306029010603 (.node 0x1c180885e5ebc5204306029010603 .nil .nil) .nil) (.node 0x1c180885e720430602901060304a8 (.node 0x1c180885e706052042901060304a8 .nil .nil) .nil)) (.node 0x1c180885e76ec520434e829010603 (.node 0x1c180885e76ec5204306029010603 (.node 0x1c180885e7264520434e829010603 .nil .nil) .nil) (.node 0x1c180885e7b05520430602f0304a8 .nil .nil))) (.node 0x1c180885e8052520434e82f03081c (.node 0x1c180885e80525204306029010600 (.node 0x1c180885e8000520434e829010603 (.node 0x1c180885e7b0556ac306029010603 .nil .nil) .nil) (.node 0x1c180885e80525204346029010603 (.node 0x1c180885e8052520430602f030cbc .nil .nil) .nil)) (.node 0x1c180885e80525a1c30602f0304a8 (.node 0x1c180885e80525604306029010603 (.node 0x1c180885e8052520434e82f032901 .nil .nil) .nil) (.node 0x1c180885e84a85204306029010603 .nil .nil)))

def q6_53 : BinaryTree ℕ :=
  .node 0x1c1808cbc80005204306029010603 (.node 0x1c180887e520430602901060304a8 (.node 0x1c180885e8653520434e8290104a8 (.node 0x1c180885e86535204306029010400 (.node 0x1c180885e860352043060290104a8 .nil .nil) .nil) (.node 0x1c180885e865356ac520430602901 (.node 0x1c180885e8653520434e829010603 .nil .nil) .nil)) (.node 0x1c1808c5e520430602901060304a8 (.node 0x1c1808c5e52043060290106030400 (.node 0x1c1808a5e520430602901060304a8 .nil .nil) .nil) (.node 0x1c1808c5e5204306029010c1c0603 .nil .nil))) (.node 0x1c1808cfe885e520434e829010603 (.node 0x1c1808cfe8052520430602f030cbc (.node 0x1c1808cbc881c5204306029010603 (.node 0x1c1808cbc80525204306029010603 .nil .nil) .nil) (.node 0x1c1808cfe865352043060290104a8 (.node 0x1c1808cfe8052520434e829010603 .nil .nil) .nil)) (.node 0x1c1808e53885252043060290104a8 (.node 0x1c1808e53520430602901081c04a8 (.node 0x1c1808e53520430602901080004a8 .nil .nil) .nil) (.node 0x1c1808e5f5204306029010cbc0603 .nil .nil)))

def q6_54 : BinaryTree ℕ :=
  .node 0x1c180a0525204306029010cbc0603 (.node 0x1c1809052520434e82901081c0603 (.node 0x1c1808e5f885e520434e829010603 (.node 0x1c1808e5f5a1c30602901060304a8 (.node 0x1c1808e5f520434e82901081c0603 .nil .nil) .nil) (.node 0x1c1809052520430602f03081c04a8 (.node 0x1c18090525204306029010cbc0603 .nil .nil) .nil)) (.node 0x1c1809653520430602901081c04a8 (.node 0x1c18090525a1c30602901060304a8 (.node 0x1c18090525204387c2901060304a8 .nil .nil) .nil) (.node 0x1c180985e520430602901060304a8 .nil .nil))) (.node 0x1c180a852520430602901060304a8 (.node 0x1c180a0525a1c30602901060304a8 (.node 0x1c180a052520434e82901081c0603 (.node 0x1c180a052520430602f03081c04a8 .nil .nil) .nil) (.node 0x1c180a852520430602800060304a8 (.node 0x1c180a653520430602901081c04a8 .nil .nil) .nil)) (.node 0x1c180a9018000520434e8081c0603 (.node 0x1c180a9018000520430600cbc0603 (.node 0x1c180a85e520430602901060304a8 .nil .nil) .nil) (.node 0x1c180a90180005a1c3060060304a8 .nil .nil)))

def q6_55 : BinaryTree ℕ :=
  .node 0x1c180a953885e520434e829010603 (.node 0x1c180a901881c52043060060304a8 (.node 0x1c180a90184a852043060081c0603 (.node 0x1c180a90180525a1c3060060304a8 (.node 0x1c180a9018052520434e8081c0603 .nil .nil) .nil) (.node 0x1c180a901865352043060081c04a8 (.node 0x1c180a901860352043060081c04a8 .nil .nil) .nil)) (.node 0x1c180a9538052520434e82f03081c (.node 0x1c180a9538052520430602f030cbc (.node 0x1c180a901885e52043060060304a8 .nil .nil) .nil) (.node 0x1c180a95380525a1c30602f0304a8 .nil .nil))) (.node 0x1c180af538052520430602f030cbc (.node 0x1c180af03805252043060081c04a8 (.node 0x1c180af03800052043060081c04a8 (.node 0x1c180a95f885e520434e829010603 .nil .nil) .nil) (.node 0x1c180af03860352043060081c04a8 .nil .nil)) (.node 0x1c180af53885e52043060290104a8 (.node 0x1c180af5380525a1c30602f0304a8 (.node 0x1c180af538052520434e82f03081c .nil .nil) .nil) (.node 0x1c180b05252042901081c060304a8 .nil .nil)))

def q6_56 : BinaryTree ℕ :=
  .node 0x1c180b06056ac52042901081c0603 (.node 0x1c180b06052042f032901081c04a8 (.node 0x1c180b060520429010cbc060304a8 (.node 0x1c180b06052042901081c060304a8 (.node 0x1c180b06052042901081c06030400 .nil .nil) .nil) (.node 0x1c180b06052042f03081c060304a8 (.node 0x1c180b060520429010cbc081c0603 .nil .nil) .nil)) (.node 0x1c180b060520434e82901081c0603 (.node 0x1c180b060520430602f03081c04a8 (.node 0x1c180b0605204306029010cbc0603 .nil .nil) .nil) (.node 0x1c180b0605204387c2901060304a8 .nil .nil))) (.node 0x1c180b06080005a1c2901060304a8 (.node 0x1c180b0605a1c52042901060304a8 (.node 0x1c180b0605a1c30602901060304a8 (.node 0x1c180b0605a1c2901081c060304a8 .nil .nil) .nil) (.node 0x1c180b060800052042f03081c04a8 (.node 0x1c180b0608000520429010cbc0603 .nil .nil) .nil)) (.node 0x1c180b06080525a1c2901060304a8 (.node 0x1c180b060805252042f03081c04a8 (.node 0x1c180b0608052520429010cbc0603 .nil .nil) .nil) (.node 0x1c180b06084a852042901081c0603 .nil .nil)))

def q6_57 : BinaryTree ℕ :=
  .node 0x1c180b072520429010804060304a8 (.node 0x1c180b07052042901081c060304a8 (.node 0x1c180b060885e52042901060304a8 (.node 0x1c180b060881c52042901060304a8 (.node 0x1c180b060865352042901081c04a8 .nil .nil) .nil) (.node 0x1c180b06252042901081c060304a8 (.node 0x1c180b060a9015204081c060304a8 .nil .nil) .nil)) (.node 0x1c180b07252042901080006030400 (.node 0x1c180b07252042800081c060304a8 (.node 0x1c180b072520420000800060304a8 .nil .nil) .nil) (.node 0x1c180b072520429010800060304a8 .nil .nil))) (.node 0x1c180b07252042901081c06030408 (.node 0x1c180b07252042901081c04000200 (.node 0x1c180b072520429010810060304a8 (.node 0x1c180b072520429010808060304a8 .nil .nil) .nil) (.node 0x1c180b07252042901081c06030400 (.node 0x1c180b07252042901081c060004a8 .nil .nil) .nil)) (.node 0x1c180b07252042901081c060304a8 (.node 0x1c180b07252042901081c06030480 (.node 0x1c180b07252042901081c06030420 .nil .nil) .nil) (.node 0x1c180b07252042901081c060304ac .nil .nil)))

def q6_58 : BinaryTree ℕ :=
  .node 0x1c180b07252042901085c060304a8 (.node 0x1c180b07252042901081c06a80603 (.node 0x1c180b07252042901081c06030600 (.node 0x1c180b07252042901081c060305a8 (.node 0x1c180b07252042901081c060304e8 .nil .nil) .nil) (.node 0x1c180b07252042901081c064304a8 (.node 0x1c180b07252042901081c061304a8 .nil .nil) .nil)) (.node 0x1c180b07252042901081e060304a8 (.node 0x1c180b07252042901081c070304a8 (.node 0x1c180b07252042901081c06ab0400 .nil .nil) .nil) (.node 0x1c180b07252042901083c060304a8 .nil .nil))) (.node 0x1c180b072520429010ca8060304a8 (.node 0x1c180b072520429010c1c06030400 (.node 0x1c180b072520429010a1c060304a8 (.node 0x1c180b07252042901089c060304a8 .nil .nil) .nil) (.node 0x1c180b072520429010c1c081c0603 (.node 0x1c180b072520429010c1c060304a8 .nil .nil) .nil)) (.node 0x1c180b072520429010cbc06030000 (.node 0x1c180b072520429010ca8081c0603 (.node 0x1c180b072520429010ca808000603 .nil .nil) .nil) (.node 0x1c180b072520429010cbc06030001 .nil .nil)))

def q6_59 : BinaryTree ℕ :=
  .node 0x1c180b072520429010cbc06ab0603 (.node 0x1c180b072520429010cbc06030040 (.node 0x1c180b072520429010cbc06030010 (.node 0x1c180b072520429010cbc06030008 (.node 0x1c180b072520429010cbc06030004 .nil .nil) .nil) (.node 0x1c180b072520429010cbc06030030 (.node 0x1c180b072520429010cbc06030020 .nil .nil) .nil)) (.node 0x1c180b072520429010cbc06030200 (.node 0x1c180b072520429010cbc06030100 (.node 0x1c180b072520429010cbc06030080 .nil .nil) .nil) (.node 0x1c180b072520429010cbc06030400 .nil .nil))) (.node 0x1c180b0725204290110000cbc0603 (.node 0x1c180b072520429010e03081c04a8 (.node 0x1c180b072520429010e03080004a8 (.node 0x1c180b072520429010cbc08000603 .nil .nil) .nil) (.node 0x1c180b072520429010ebf0cbc0603 (.node 0x1c180b072520429010e1f0cbc0603 .nil .nil) .nil)) (.node 0x1c180b07252042901181c060304a8 (.node 0x1c180b072520429011603081c04a8 (.node 0x1c180b0725204290114a8081c0603 .nil .nil) .nil) (.node 0x1c180b0725204290120000cbc0603 .nil .nil)))

def q6_60 : BinaryTree ℕ :=
  .node 0x1c180b07252042f032000081c04a8 (.node 0x1c180b07252042b01081c060304a8 (.node 0x1c180b07252042901281c060304a8 (.node 0x1c180b072520429012800060304a8 (.node 0x1c180b072520429012603081c04a8 .nil .nil) .nil) (.node 0x1c180b07252042981081c060304a8 (.node 0x1c180b0725204291d29010cbc0603 .nil .nil) .nil)) (.node 0x1c180b07252042da929010cbc0603 (.node 0x1c180b07252042d01081c060304a8 (.node 0x1c180b07252042d01081c06030400 .nil .nil) .nil) (.node 0x1c180b07252042dbd29010cbc0603 .nil .nil))) (.node 0x1c180b07252042f03291d081c04a8 (.node 0x1c180b07252042f0329010cbc04a8 (.node 0x1c180b07252042f032901081c0400 (.node 0x1c180b07252042f032901080004a8 .nil .nil) .nil) (.node 0x1c180b07252042f0329010cbc081c (.node 0x1c180b07252042f0329010cbc0603 .nil .nil) .nil)) (.node 0x1c180b072520430602901081c0600 (.node 0x1c180b072520430602800060304a8 (.node 0x1c180b07252042f032da9081c04a8 .nil .nil) .nil) (.node 0x1c180b0725204306029010c1c0603 .nil .nil)))

def q6_61 : BinaryTree ℕ :=
  .node 0x1c180b072520434e82f03081c0603 (.node 0x1c180b072520430602f0329010cbc (.node 0x1c180b072520430602f030cbc04a8 (.node 0x1c180b072520430602f03081c0400 (.node 0x1c180b072520430602f03080004a8 .nil .nil) .nil) (.node 0x1c180b072520430602f030cbc081c (.node 0x1c180b072520430602f030cbc0603 .nil .nil) .nil)) (.node 0x1c180b072520434e829010cbc0603 (.node 0x1c180b072520434e8290108000603 (.node 0x1c180b072520434602901081c0603 .nil .nil) .nil) (.node 0x1c180b072520434e82f03081c04a8 .nil .nil))) (.node 0x1c180b0725204387c2800060304a8 (.node 0x1c180b072520436632901081c0400 (.node 0x1c180b072520434e830602f03081c (.node 0x1c180b072520434e82f032901081c .nil .nil) .nil) (.node 0x1c180b072520438602901060304a8 (.node 0x1c180b0725204366329010cbc0603 .nil .nil) .nil)) (.node 0x1c180b0725204387c2f03060304a8 (.node 0x1c180b0725204387c29010cbc0603 (.node 0x1c180b0725204387c290106030400 .nil .nil) .nil) (.node 0x1c180b0725204387c2f03081c04a8 .nil .nil)))

def q6_62 : BinaryTree ℕ :=
  .node 0x1c180b07252043cfc387c29010603 (.node 0x1c180b07252043cfc2901060304a8 (.node 0x1c180b07252043901081c060304a8 (.node 0x1c180b0725204387c34e829010603 (.node 0x1c180b0725204387c30602f0304a8 .nil .nil) .nil) (.node 0x1c180b072520439612f03081c04a8 (.node 0x1c180b0725204396129010cbc0603 .nil .nil) .nil)) (.node 0x1c180b07252043cfc306029010603 (.node 0x1c180b07252043cfc29010cbc0603 (.node 0x1c180b07252043cfc2901081c0603 .nil .nil) .nil) (.node 0x1c180b07252043cfc34e829010603 .nil .nil))) (.node 0x1c180b07256042901081c06030400 (.node 0x1c180b072520446032901081c04a8 (.node 0x1c180b072520444a82901081c0603 (.node 0x1c180b0725204400029010cbc0603 .nil .nil) .nil) (.node 0x1c180b072520c2901081c060304a8 (.node 0x1c180b0725204481c2901060304a8 .nil .nil) .nil)) (.node 0x1c180b072560452042901081c0603 (.node 0x1c180b072560430602901081c0603 (.node 0x1c180b07256042901081c060304a8 .nil .nil) .nil) (.node 0x1c180b0725607520429010cbc0603 .nil .nil)))

def q6_63 : BinaryTree ℕ :=
  .node 0x1c180b0725a1c29011000060304a8 (.node 0x1c180b07256ac56072901081c0603 (.node 0x1c180b07256ac52042f032901081c (.node 0x1c180b07256ac520429010cbc0603 (.node 0x1c180b07256ac52042901081c0600 .nil .nil) .nil) (.node 0x1c180b07256ac5204387c29010603 (.node 0x1c180b07256ac520430602f03081c .nil .nil) .nil)) (.node 0x1c180b0725a0430602901060304a8 (.node 0x1c180b0725a042901081c060304a8 (.node 0x1c180b0725a0429010800060304a8 .nil .nil) .nil) (.node 0x1c180b0725a0452042901060304a8 .nil .nil))) (.node 0x1c180b0725a1c30602f03290104a8 (.node 0x1c180b0725a1c30602f03060304a8 (.node 0x1c180b0725a1c306029010cbc0603 (.node 0x1c180b0725a1c3060290106030400 .nil .nil) .nil) (.node 0x1c180b0725a1c30602f03081c04a8 .nil .nil)) (.node 0x1c180b0725a1c34e8306029010603 (.node 0x1c180b0725a1c34e82901081c0603 (.node 0x1c180b0725a1c34e82901060304a8 .nil .nil) .nil) (.node 0x1c180b0725a1c36632901060304a8 .nil .nil)))

def q6_64 : BinaryTree ℕ :=
  .node 0x1c180b0725ebc52042901060304a8 (.node 0x1c180b0725a1c56072901060304a8 (.node 0x1c180b0725a1c52042f03290104a8 (.node 0x1c180b0725a1c520429010cbc0603 (.node 0x1c180b0725a1c5204290106030400 .nil .nil) .nil) (.node 0x1c180b0725a1c520434e829010603 (.node 0x1c180b0725a1c520430602f0304a8 .nil .nil) .nil)) (.node 0x1c180b0725a1c56ac306029010603 (.node 0x1c180b0725a1c56ac2901081c0603 (.node 0x1c180b0725a1c56ac2901060304a8 .nil .nil) .nil) (.node 0x1c180b0725a1c56ac520429010603 .nil .nil))) (.node 0x1c180b0725ebc5a1c520429010603 (.node 0x1c180b0725ebc5204306029010603 (.node 0x1c180b0725ebc520429010cbc0603 (.node 0x1c180b0725ebc52042901081c0603 .nil .nil) .nil) (.node 0x1c180b0725ebc5a1c306029010603 (.node 0x1c180b0725ebc56ac520429010603 .nil .nil) .nil)) (.node 0x1c180b0727264520429010cbc0603 (.node 0x1c180b07272042901081c060304a8 (.node 0x1c180b07269015204081c060304a8 .nil .nil) .nil) (.node 0x1c180b072726452042f03081c04a8 .nil .nil)))

def q6_65 : BinaryTree ℕ :=
  .node 0x1c180b0728052520429010c1c0603 (.node 0x1c180b0727b0556ac2901081c0603 (.node 0x1c180b0727b0552040800060304a8 (.node 0x1c180b0727a7c52042901060304a8 (.node 0x1c180b07276ec52042901081c0603 .nil .nil) .nil) (.node 0x1c180b0727b0552042f03081c04a8 (.node 0x1c180b0727b05520429010cbc0603 .nil .nil) .nil)) (.node 0x1c180b072805252042800060304a8 (.node 0x1c180b0728000520429010cbc0603 (.node 0x1c180b0727b055a1c2901060304a8 .nil .nil) .nil) (.node 0x1c180b072805252042901081c0600 .nil .nil))) (.node 0x1c180b072805252043cfc29010603 (.node 0x1c180b0728052520430602f030cbc (.node 0x1c180b072805252042f0329010cbc (.node 0x1c180b0728052520429010ca80603 .nil .nil) .nil) (.node 0x1c180b07280525204387c2f0304a8 (.node 0x1c180b0728052520434e82f03081c .nil .nil) .nil)) (.node 0x1c180b07280525a1c30602f0304a8 (.node 0x1c180b07280525a042901060304a8 (.node 0x1c180b072805256042901081c0603 .nil .nil) .nil) (.node 0x1c180b07280525a1c34e829010603 .nil .nil)))

def q6_66 : BinaryTree ℕ :=
  .node 0x1c180b07286535a1c5204290104a8 (.node 0x1c180b072865352042901081c0400 (.node 0x1c180b07284fa520429010cbc0603 (.node 0x1c180b07284a852042901081c0603 (.node 0x1c180b07280525ebc520429010603 .nil .nil) .nil) (.node 0x1c180b072865352042901080004a8 (.node 0x1c180b072860352042901081c04a8 .nil .nil) .nil)) (.node 0x1c180b07286535204387c290104a8 (.node 0x1c180b0728653520429010cbc0603 (.node 0x1c180b0728653520429010cbc04a8 .nil .nil) .nil) (.node 0x1c180b072865356ac52042901081c .nil .nil))) (.node 0x1c180b072885e520434e829010603 (.node 0x1c180b072885e5204290106030400 (.node 0x1c180b072885252042901060304a8 (.node 0x1c180b072881c52042901060304a8 .nil .nil) .nil) (.node 0x1c180b072885e52042f03290104a8 (.node 0x1c180b072885e520429010cbc0603 .nil .nil) .nil)) (.node 0x1c180b0728cfe52042901060304a8 (.node 0x1c180b072885e86535204290104a8 (.node 0x1c180b072885e56ac520429010603 .nil .nil) .nil) (.node 0x1c180b0728cfe520429010cbc0603 .nil .nil)))

def q6_67 : BinaryTree ℕ :=
  .node 0x1c180b4fa8052520429010cbc0603 (.node 0x1c180b47252042901081c060304a8 (.node 0x1c180b07a52042901081c060304a8 (.node 0x1c180b072af5352042901081c04a8 (.node 0x1c180b072a953520429010cbc0603 .nil .nil) .nil) (.node 0x1c180b47252042901081c06030400 (.node 0x1c180b27252042901081c060304a8 .nil .nil) .nil)) (.node 0x1c180b4e8805252042901081c0603 (.node 0x1c180b4e8800052042901081c0603 (.node 0x1c180b472520434602901081c0603 .nil .nil) .nil) (.node 0x1c180b4e8b06052042901081c0603 .nil .nil))) (.node 0x1c180b4fab072520429010cbc0603 (.node 0x1c180b4fa865352042901081c04a8 (.node 0x1c180b4fa805252043cfc29010603 (.node 0x1c180b4fa8052520434e82f03081c .nil .nil) .nil) (.node 0x1c180b4fa885e520434e829010603 (.node 0x1c180b4fa885e52042901060304a8 .nil .nil) .nil)) (.node 0x1c180b673520430602f03081c04a8 (.node 0x1c180b6735204306029010cbc0603 (.node 0x1c180b673520430602901081c0400 .nil .nil) .nil) (.node 0x1c180b673520434e82901081c0603 .nil .nil)))

def q6_68 : BinaryTree ℕ :=
  .node 0x1c180b872b07252042901060304a8 (.node 0x1c180b87252042901081c060304a8 (.node 0x1c180b673b07252042901081c0400 (.node 0x1c180b67386535204387c290104a8 (.node 0x1c180b6735a1c30602901060304a8 .nil .nil) .nil) (.node 0x1c180b872520429010800060304a8 (.node 0x1c180b673b072520429010cbc0603 .nil .nil) .nil)) (.node 0x1c180b872805252042901060304a8 (.node 0x1c180b872520438602901060304a8 (.node 0x1c180b872520430602901060304a8 .nil .nil) .nil) (.node 0x1c180b872885252042901060304a8 .nil .nil))) (.node 0x1c180b87e520430602901060304a8 (.node 0x1c180b87e520429011000060304a8 (.node 0x1c180b87cb06052042901060304a8 (.node 0x1c180b87c520430602901060304a8 .nil .nil) .nil) (.node 0x1c180b87e52043060290106030400 (.node 0x1c180b87e520430602800060304a8 .nil .nil) .nil)) (.node 0x1c180b87e520430602f03290104a8 (.node 0x1c180b87e520430602f03081c04a8 (.node 0x1c180b87e5204306029010cbc0603 .nil .nil) .nil) (.node 0x1c180b87e520434e82901060304a8 .nil .nil)))

def q6_69 : BinaryTree ℕ :=
  .node 0x1c180b87e885e520434e829010603 (.node 0x1c180b87e52043cfc306029010603 (.node 0x1c180b87e5204387c30602f0304a8 (.node 0x1c180b87e520436632901060304a8 (.node 0x1c180b87e520434e8306029010603 .nil .nil) .nil) (.node 0x1c180b87e520439612901060304a8 (.node 0x1c180b87e5204387c34e829010603 .nil .nil) .nil)) (.node 0x1c180b87e8052520434e829010603 (.node 0x1c180b87e5a1c30602901060304a8 (.node 0x1c180b87e56ac5204306029010603 .nil .nil) .nil) (.node 0x1c180b87e865352043060290104a8 .nil .nil))) (.node 0x1c180b87eb072520434e829010603 (.node 0x1c180b87eb07252042901060304a8 (.node 0x1c180b87eb0725204290106030400 (.node 0x1c180b87eb07252042800060304a8 .nil .nil) .nil) (.node 0x1c180b87eb07252042f03290104a8 (.node 0x1c180b87eb072520429010cbc0603 .nil .nil) .nil)) (.node 0x1c180b87eb4fa52042901060304a8 (.node 0x1c180b87eb07286535204290104a8 (.node 0x1c180b87eb07256ac520429010603 .nil .nil) .nil) (.node 0x1c180b87eb67352042901060304a8 .nil .nil)))

def q6_70 : BinaryTree ℕ :=
  .node 0x1c180c052520430602f03081c04a8 (.node 0x1c180c0005204306029010cbc0603 (.node 0x1c180bcfe885e520434e829010603 (.node 0x1c180bcfe8052520434e829010603 (.node 0x1c180b973b87e52042901060304a8 .nil .nil) .nil) (.node 0x1c180bcfeb072520429010cbc0603 (.node 0x1c180bcfeb07252042901060304a8 .nil .nil) .nil)) (.node 0x1c180c0005a1c30602901060304a8 (.node 0x1c180c000520434e82901081c0603 (.node 0x1c180c000520430602f03081c04a8 .nil .nil) .nil) (.node 0x1c180c0525204306029010cbc0603 .nil .nil))) (.node 0x1c18180525a1c30602901060304a8 (.node 0x1c18180525204306029010cbc0603 (.node 0x1c180c0525a1c30602901060304a8 (.node 0x1c180c052520434e82901081c0603 .nil .nil) .nil) (.node 0x1c1818052520434e82901081c0603 (.node 0x1c1818052520430602f03081c04a8 .nil .nil) .nil)) (.node 0x1c18880525204306029010cbc0603 (.node 0x1c181b07252042901081c060304a8 (.node 0x1c181885e520430602901060304a8 .nil .nil) .nil) (.node 0x1c1888052520430602f03081c04a8 .nil .nil)))

def q6_71 : BinaryTree ℕ :=
  .node 0x1c1d28000520434e82901081c0603 (.node 0x1c1a080525a1c30602901060304a8 (.node 0x1c1a080525204306029010cbc0603 (.node 0x1c188b07252042901081c060304a8 (.node 0x1c1888653520430602901081c04a8 .nil .nil) .nil) (.node 0x1c1a08052520434e82901081c0603 (.node 0x1c1a08052520430602f03081c04a8 .nil .nil) .nil)) (.node 0x1c1d280005204306029010cbc0603 (.node 0x1c1a0885e520430602901060304a8 (.node 0x1c1a08653520430602901081c04a8 .nil .nil) .nil) (.node 0x1c1d28000520430602f03081c04a8 .nil .nil))) (.node 0x1c1d2c180b072520429010cbc0603 (.node 0x1c1d2c18080525a1c30602f0304a8 (.node 0x1c1d2c1808052520434e82f03081c (.node 0x1c1d2c1808052520430602f030cbc .nil .nil) .nil) (.node 0x1c1d2c180885e520434e829010603 .nil .nil)) (.node 0x1c3808052520430602f03081c04a8 (.node 0x1c38080525204306029010cbc0603 (.node 0x1c3808052520430602901081c0400 .nil .nil) .nil) (.node 0x1c3808052520434e82901081c0603 .nil .nil)))

def q6_72 : BinaryTree ℕ :=
  .node 0x1c58080525204306029010cbc0603 (.node 0x1c4a8c000520430602901081c0603 (.node 0x1c380885e520430602901060304a8 (.node 0x1c3808653520430602901081c04a8 (.node 0x1c38080525a1c30602901060304a8 .nil .nil) .nil) (.node 0x1c4a88052520430602901081c0603 (.node 0x1c380b07252042901081c060304a8 .nil .nil) .nil)) (.node 0x1c5808052520430602901081c0603 (.node 0x1c580805252043060290108000603 (.node 0x1c5808000520430602901081c0603 .nil .nil) .nil) (.node 0x1c58080525204306029010c1c0603 .nil .nil))) (.node 0x1c5808052520434e82901081c0603 (.node 0x1c5808052520430602f03081c04a8 (.node 0x1c5808052520430602f03081c0400 (.node 0x1c5808052520430602d01081c0603 .nil .nil) .nil) (.node 0x1c5808052520434602901081c0603 (.node 0x1c5808052520430602f03081c0603 .nil .nil) .nil)) (.node 0x1c5808052560430602901081c0603 (.node 0x1c58080525204387c306029010603 (.node 0x1c58080525204366330602901081c .nil .nil) .nil) (.node 0x1c58080525a1c3060290106030400 .nil .nil)))

def q6_73 : BinaryTree ℕ :=
  .node 0x1c580885e80525204306029010603 (.node 0x1c5808653520430602901081c0603 (.node 0x1c5808452520430602901081c0603 (.node 0x1c58080525a1c5204306029010603 (.node 0x1c58080525a1c30602901081c0603 .nil .nil) .nil) (.node 0x1c5808653520430602901081c04a8 (.node 0x1c5808653520430602901081c0400 .nil .nil) .nil)) (.node 0x1c580885e520430602901060304a8 (.node 0x1c580885e52043060290106030400 (.node 0x1c58086538052520430602901081c .nil .nil) .nil) (.node 0x1c580885e520430602901081c0603 .nil .nil))) (.node 0x1c580c1808653520430602901081c (.node 0x1c580b072520430602901081c0603 (.node 0x1c580b07252042901081c060304a8 (.node 0x1c580b07252042901081c06030400 .nil .nil) .nil) (.node 0x1c580c18080525a1c306029010603 (.node 0x1c580b072805252042901081c0603 .nil .nil) .nil)) (.node 0x1c5888052520430602901081c0603 (.node 0x1c580c180b07252042901081c0603 (.node 0x1c580c180885e5204306029010603 .nil .nil) .nil) (.node 0x1c5a08052520430602901081c0603 .nil .nil)))

def q6_74 : BinaryTree ℕ :=
  .node 0x1c5a88052520430002901081c0603 (.node 0x1c5a880005204387c306029010603 (.node 0x1c5a88000520430602f03081c04a8 (.node 0x1c5a880005204306029010cbc0603 (.node 0x1c5a88000520430602901081c0603 .nil .nil) .nil) (.node 0x1c5a88000520434e82901081c0603 (.node 0x1c5a88000520430602f03081c0603 .nil .nil) .nil)) (.node 0x1c5a88010520430602901081c0603 (.node 0x1c5a88002520430602901081c0603 (.node 0x1c5a880005a1c5204306029010603 .nil .nil) .nil) (.node 0x1c5a88040520430602901081c0603 .nil .nil))) (.node 0x1c5a8805252043060290108080603 (.node 0x1c5a88052520430602800081c0603 (.node 0x1c5a88052520430602800060304a8 (.node 0x1c5a8805252043060200008000603 .nil .nil) .nil) (.node 0x1c5a8805252043060290108040603 (.node 0x1c5a8805252043060290108000603 .nil .nil) .nil)) (.node 0x1c5a88052520430602901081c0603 (.node 0x1c5a88052520430602901081c0600 (.node 0x1c5a8805252043060290108100603 .nil .nil) .nil) (.node 0x1c5a88052520430602901081c0613 .nil .nil)))

def q6_75 : BinaryTree ℕ :=
  .node 0x1c5a88052520430602901181c0603 (.node 0x1c5a880525204306029010c1c0603 (.node 0x1c5a88052520430602901085c0603 (.node 0x1c5a88052520430602901083c0603 (.node 0x1c5a88052520430602901081e0603 .nil .nil) .nil) (.node 0x1c5a880525204306029010a1c0603 (.node 0x1c5a88052520430602901089c0603 .nil .nil) .nil)) (.node 0x1c5a880525204306029010e03081c (.node 0x1c5a880525204306029010e030800 (.node 0x1c5a880525204306029010ca80603 .nil .nil) .nil) (.node 0x1c5a880525204306029011603081c .nil .nil))) (.node 0x1c5a88052520430602981081c0603 (.node 0x1c5a88052520430602901281c0603 (.node 0x1c5a8805252043060290128000603 (.node 0x1c5a880525204306029012603081c .nil .nil) .nil) (.node 0x1c5a8805252043060291d08000603 (.node 0x1c5a88052520430602903081c0603 .nil .nil) .nil)) (.node 0x1c5a88052520430602f03080004a8 (.node 0x1c5a88052520430602d01081c0603 (.node 0x1c5a88052520430602b01081c0603 .nil .nil) .nil) (.node 0x1c5a88052520430602f0308000603 .nil .nil)))

def q6_76 : BinaryTree ℕ :=
  .node 0x1c5a88052520432602901081c0603 (.node 0x1c5a88052520430602f0329010cbc (.node 0x1c5a88052520430602f030cbc0603 (.node 0x1c5a88052520430602f030cbc04a8 (.node 0x1c5a88052520430602f03081c06ab .nil .nil) .nil) (.node 0x1c5a88052520430602f030e1f081c (.node 0x1c5a88052520430602f030cbc081c .nil .nil) .nil)) (.node 0x1c5a88052520430702901081c0603 (.node 0x1c5a88052520430682901081c0603 (.node 0x1c5a88052520430622901081c0603 .nil .nil) .nil) (.node 0x1c5a88052520430e02901081c0603 .nil .nil))) (.node 0x1c5a88052520434e82f032901081c (.node 0x1c5a88052520434e829010cbc0603 (.node 0x1c5a88052520434e8290108000603 (.node 0x1c5a88052520434602901081c0603 .nil .nil) .nil) (.node 0x1c5a88052520434e82f03081c0603 (.node 0x1c5a88052520434e82f03081c04a8 .nil .nil) .nil)) (.node 0x1c5a88052520438602901060304a8 (.node 0x1c5a880525204366330602f03081c (.node 0x1c5a88052520434e830602f03081c .nil .nil) .nil) (.node 0x1c5a8805252043860290108000603 .nil .nil)))

def q6_77 : BinaryTree ℕ :=
  .node 0x1c5a8805252043cfc306029010603 (.node 0x1c5a880525204387c34e829010603 (.node 0x1c5a880525204387c306028000603 (.node 0x1c5a880525204387c290110000603 (.node 0x1c5a8805252043860306029010603 .nil .nil) .nil) (.node 0x1c5a880525204387c30602f030603 (.node 0x1c5a880525204387c30602f0304a8 .nil .nil) .nil)) (.node 0x1c5a88052520439612000081c0603 (.node 0x1c5a88052520439013060081c0603 (.node 0x1c5a880525204387c366329010603 .nil .nil) .nil) (.node 0x1c5a8805252043961387c29010603 .nil .nil))) (.node 0x1c5a88052560730602901081c0200 (.node 0x1c5a880525204481c306029010603 (.node 0x1c5a880525204460330602901081c (.node 0x1c5a8805252043cfc34e829010603 .nil .nil) .nil) (.node 0x1c5a88052560430602901081c0603 (.node 0x1c5a88052521430602901081c0603 .nil .nil) .nil)) (.node 0x1c5a880525a0430602901060304a8 (.node 0x1c5a8805256ac520430602f03081c (.node 0x1c5a880525607520430602f03081c .nil .nil) .nil) (.node 0x1c5a880525a043060290108000603 .nil .nil)))

def q6_78 : BinaryTree ℕ :=
  .node 0x1c5a8805272645a1c306029010603 (.node 0x1c5a880525a1c5607306029010603 (.node 0x1c5a880525a1c520430602f0304a8 (.node 0x1c5a880525a1c4000306029010603 (.node 0x1c5a880525a045204306029010603 .nil .nil) .nil) (.node 0x1c5a880525a1c520434e829010603 (.node 0x1c5a880525a1c520430602f030603 .nil .nil) .nil)) (.node 0x1c5a88052706052042901081c0603 (.node 0x1c5a88052690152043060081c0603 (.node 0x1c5a880525ebc5204306029010603 .nil .nil) .nil) (.node 0x1c5a88052720430602901081c0603 .nil .nil))) (.node 0x1c5a88252520430602901081c0603 (.node 0x1c5a880527b055a1c306029010603 (.node 0x1c5a880527b055204306008000603 (.node 0x1c5a880527a7c5204306029010603 .nil .nil) .nil) (.node 0x1c5a88056520430602901081c0603 (.node 0x1c5a88053520430602901081c0603 .nil .nil) .nil)) (.node 0x1c5a884fa8052520430602f03081c (.node 0x1c5a88452520430602901081c0603 (.node 0x1c5a88400520430602901081c0603 .nil .nil) .nil) (.node 0x1c5a88603520430602901081c04a8 .nil .nil)))

def q6_79 : BinaryTree ℕ :=
  .node 0x1c5a88653520430602901081c0020 (.node 0x1c5a88653520430602901081c0001 (.node 0x1c5a88653520430602901080004a8 (.node 0x1c5a886038052520430602901081c (.node 0x1c5a886038000520430602901081c .nil .nil) .nil) (.node 0x1c5a88653520430602901081c0000 (.node 0x1c5a8865352043060290108000603 .nil .nil) .nil)) (.node 0x1c5a88653520430602901081c0008 (.node 0x1c5a88653520430602901081c0004 (.node 0x1c5a88653520430602901081c0002 .nil .nil) .nil) (.node 0x1c5a88653520430602901081c0010 .nil .nil))) (.node 0x1c5a88653520430602901081c0400 (.node 0x1c5a88653520430602901081c0100 (.node 0x1c5a88653520430602901081c0080 (.node 0x1c5a88653520430602901081c0040 .nil .nil) .nil) (.node 0x1c5a88653520430602901081c0200 .nil .nil)) (.node 0x1c5a886535204306029010cbc04a8 (.node 0x1c5a88653520430602901081c0800 (.node 0x1c5a88653520430602901081c06ab .nil .nil) .nil) (.node 0x1c5a886535204306029010cbc0603 .nil .nil)))

def q6_80 : BinaryTree ℕ :=
  .node 0x1c5a88653520434e830602901081c (.node 0x1c5a88653520430602f03081c04a8 (.node 0x1c5a886535204306029012000081c (.node 0x1c5a886535204306029011000081c (.node 0x1c5a886535204306029010e1f081c .nil .nil) .nil) (.node 0x1c5a88653520430602da92901081c (.node 0x1c5a8865352043060291d2901081c .nil .nil) .nil)) (.node 0x1c5a88653520434e82901081c04a8 (.node 0x1c5a88653520430602f032901081c (.node 0x1c5a88653520430602f03081c0603 .nil .nil) .nil) (.node 0x1c5a88653520434e82901081c0603 .nil .nil))) (.node 0x1c5a886535204400030602901081c (.node 0x1c5a886535204387c306029010603 (.node 0x1c5a886535204387c3060290104a8 (.node 0x1c5a886535204366330602901081c .nil .nil) .nil) (.node 0x1c5a886535204396130602901081c (.node 0x1c5a886535204387c30602901081c .nil .nil) .nil)) (.node 0x1c5a886535a1c52043060290104a8 (.node 0x1c5a8865356ac520430602901081c (.node 0x1c5a886535607520430602901081c .nil .nil) .nil) (.node 0x1c5a886535a1c5204306029010603 .nil .nil)))

def q6_81 : BinaryTree ℕ :=
  .node 0x1c5a8865384fa520430602901081c (.node 0x1c5a886538052520430602f03081c (.node 0x1c5a886538000520430602901081c (.node 0x1c5a886537b05520430602901081c (.node 0x1c5a886537264520430602901081c .nil .nil) .nil) (.node 0x1c5a8865380525204306029010cbc (.node 0x1c5a8865380525204306029010800 .nil .nil) .nil)) (.node 0x1c5a8865380525a1c520430602901 (.node 0x1c5a8865380525204387c30602901 (.node 0x1c5a886538052520434e82901081c .nil .nil) .nil) (.node 0x1c5a886538400520430602901081c .nil .nil))) (.node 0x1c5a88852520430602901081c0603 (.node 0x1c5a8881c80525204306029010603 (.node 0x1c5a8881c80005204306029010603 (.node 0x1c5a886fb8653520430602901081c .nil .nil) .nil) (.node 0x1c5a8885252043060290108000603 (.node 0x1c5a88852520430602901060304a8 .nil .nil) .nil)) (.node 0x1c5a8885e8052520434e829010603 (.node 0x1c5a8885e80005204306029010603 (.node 0x1c5a8885280525204306029010603 .nil .nil) .nil) (.node 0x1c5a8885e865352043060290104a8 .nil .nil)))

def q6_82 : BinaryTree ℕ :=
  .node 0x1c5a8af538653520430602901081c (.node 0x1c5a8a052520430602901081c0603 (.node 0x1c5a88cfe80525204306029010603 (.node 0x1c5a8885e86538052520430602901 (.node 0x1c5a8885e8653520430602901081c .nil .nil) .nil) (.node 0x1c5a89052520430602901081c0603 (.node 0x1c5a88e5f8653520430602901081c .nil .nil) .nil)) (.node 0x1c5a8a9538653520430602901081c (.node 0x1c5a8a901805252043060081c0603 (.node 0x1c5a8a901800052043060081c0603 .nil .nil) .nil) (.node 0x1c5a8a953885e5204306029010603 .nil .nil))) (.node 0x1c5a8b07280525204387c29010603 (.node 0x1c5a8b072800052042901081c0603 (.node 0x1c5a8b060805252042901081c0603 (.node 0x1c5a8b060800052042901081c0603 .nil .nil) .nil) (.node 0x1c5a8b0728052520429010cbc0603 (.node 0x1c5a8b07280525204290108000603 .nil .nil) .nil)) (.node 0x1c5a8b072865352042901081c0603 (.node 0x1c5a8b072865352042901081c04a8 (.node 0x1c5a8b07280525a1c520429010603 .nil .nil) .nil) (.node 0x1c5a8b0728653520430602901081c .nil .nil)))

def q6_83 : BinaryTree ℕ :=
  .node 0x1c5a8c052520430602901081c0603 (.node 0x1c5a8b4fa805252042901081c0603 (.node 0x1c5a8b072885e5204306029010603 (.node 0x1c5a8b072885e52042901081c0603 (.node 0x1c5a8b072885e52042901060304a8 .nil .nil) .nil) (.node 0x1c5a8b072a95352042901081c0603 (.node 0x1c5a8b072885e8052520429010603 .nil .nil) .nil)) (.node 0x1c5a8b87eb0728052520429010603 (.node 0x1c5a8b87e80525204306029010603 (.node 0x1c5a8b6738653520430602901081c .nil .nil) .nil) (.node 0x1c5a8c000520430602901081c0603 .nil .nil))) (.node 0x1c5a8c18080525a04306029010603 (.node 0x1c5a8c1808052520430602f030cbc (.node 0x1c5a8c18080525204306028000603 (.node 0x1c5a8c18080005a1c306029010603 .nil .nil) .nil) (.node 0x1c5a8c18080525204386029010603 (.node 0x1c5a8c1808052520434e82f03081c .nil .nil) .nil)) (.node 0x1c5a8c1808603520430602901081c (.node 0x1c5a8c18080525a1c30602f030603 (.node 0x1c5a8c18080525a1c30602f0304a8 .nil .nil) .nil) (.node 0x1c5a8c18086535204306029010800 .nil .nil)))

def q6_84 : BinaryTree ℕ :=
  .node 0x1c5a8c180b06052042901081c0603 (.node 0x1c5a8c180881c5204306029010603 (.node 0x1c5a8c18086535204387c30602901 (.node 0x1c5a8c1808653520434e82901081c (.node 0x1c5a8c1808653520430602f03081c .nil .nil) .nil) (.node 0x1c5a8c18086535a1c520430602901 (.node 0x1c5a8c18086535a1c306029010603 .nil .nil) .nil)) (.node 0x1c5a8c180885e5a1c306029010603 (.node 0x1c5a8c180885e520434e829010603 (.node 0x1c5a8c18088525204306029010603 .nil .nil) .nil) (.node 0x1c5a8c180885e8653520430602901 .nil .nil))) (.node 0x1c5a8c180b072865352042901081c (.node 0x1c5a8c180b0725204387c29010603 (.node 0x1c5a8c180b072520429010cbc0603 (.node 0x1c5a8c180b0725204290108000603 .nil .nil) .nil) (.node 0x1c5a8c180b0725a1c520429010603 (.node 0x1c5a8c180b0725a1c306029010603 .nil .nil) .nil)) (.node 0x1c5a8c180b87eb072520429010603 (.node 0x1c5a8c180b87e5204306029010603 (.node 0x1c5a8c180b072885e520429010603 .nil .nil) .nil) (.node 0x1c5a8c1d280525a1c306029010603 .nil .nil)))

def q6_85 : BinaryTree ℕ :=
  .node 0x1c7838000520430602f03081c04a8 (.node 0x1c653c180520430602901081c04a8 (.node 0x1c5fac5a88653520430602901081c (.node 0x1c5a8c1d2b07252042901081c0603 (.node 0x1c5a8c1d2885e5204306029010603 .nil .nil) .nil) (.node 0x1c603c180520430602901081c04a8 (.node 0x1c603c000520430602901081c04a8 .nil .nil) .nil)) (.node 0x1c7838000520430602901081c0400 (.node 0x1c7808052520430602901081c0603 (.node 0x1c7808052520430602901081c0600 .nil .nil) .nil) (.node 0x1c78380005204306029010cbc0603 .nil .nil))) (.node 0x1c783c1808052520430602f030cbc (.node 0x1c783881c520430602901060304a8 (.node 0x1c78380005a1c30602901060304a8 (.node 0x1c7838000520434e82901081c0603 .nil .nil) .nil) (.node 0x1c783c18080525204306029010c1c (.node 0x1c783b06052042901081c060304a8 .nil .nil) .nil)) (.node 0x1c783c1808052560430602901081c (.node 0x1c783c1808052520434e82f03081c (.node 0x1c783c1808052520434602901081c .nil .nil) .nil) (.node 0x1c783c18080525a1c306029010400 .nil .nil)))

def q6_86 : BinaryTree ℕ :=
  .node 0x1c783c5a8b07252042901081c0603 (.node 0x1c783c180b07252042901081c0400 (.node 0x1c783c18086535a1c3060290104a8 (.node 0x1c783c1808653520434e82901081c (.node 0x1c783c18086535204306029010cbc .nil .nil) .nil) (.node 0x1c783c180885e520434e829010603 (.node 0x1c783c180885e5204306029010400 .nil .nil) .nil)) (.node 0x1c783c5a88653520430602901081c (.node 0x1c783c5a880525a1c306029010603 (.node 0x1c783c180b072520429010cbc0603 .nil .nil) .nil) (.node 0x1c783c5a8885e5204306029010603 .nil .nil))) (.node 0x1c81cc180520430602901060304a8 (.node 0x1c7d3c5a88653520430602901081c (.node 0x1c7abc5a88653520430602901081c (.node 0x1c7a88052520430602901081c0603 .nil .nil) .nil) (.node 0x1c81cc000520430602901060304a8 (.node 0x1c7fbc5a88653520430602901081c .nil .nil) .nil)) (.node 0x1c98080525204306029010cbc0603 (.node 0x1c98080525204306029010ca80603 (.node 0x1c85ec180520430602901060304a8 .nil .nil) .nil) (.node 0x1c98080525204306029010e0304a8 .nil .nil)))

def q6_87 : BinaryTree ℕ :=
  .node 0x1c980b072520429010800060304a8 (.node 0x1c98080525a1c30602901060304a8 (.node 0x1c9808052520434e82901081c0603 (.node 0x1c9808052520434e8290108000603 (.node 0x1c9808052520430602f03081c04a8 .nil .nil) .nil) (.node 0x1c98080525a0430602901060304a8 (.node 0x1c9808052520438602901060304a8 .nil .nil) .nil)) (.node 0x1c9808852520430602901060304a8 (.node 0x1c9808653520430602901081c04a8 (.node 0x1c9808653520430602901080004a8 .nil .nil) .nil) (.node 0x1c980885e520430602901060304a8 .nil .nil))) (.node 0x1c99cc180885e520430602f0304a8 (.node 0x1c99cc1808052520434e82f03081c (.node 0x1c99cc1808052520430602f030cbc (.node 0x1c980b07252042901081c060304a8 .nil .nil) .nil) (.node 0x1c99cc18080525a1c30602f0304a8 .nil .nil)) (.node 0x1c99cc5a88653520430602901081c (.node 0x1c99cc180b072520429010cbc0603 (.node 0x1c99cc180885e520434e829010603 .nil .nil) .nil) (.node 0x1c99cc5a8b07252042901081c0603 .nil .nil)))

def q6_88 : BinaryTree ℕ :=
  .node 0x1d1808052520430602f03081c04a8 (.node 0x1cdbcc180885e5204306029010603 (.node 0x1cda880525204306029010ca80603 (.node 0x1cda88052520430602901081c0603 (.node 0x1cda8805252043060290108000603 .nil .nil) .nil) (.node 0x1cdbcc18080525a1c306029010603 (.node 0x1cdbcc1808052520430602f030cbc .nil .nil) .nil)) (.node 0x1cdbcc5a88653520430602901081c (.node 0x1cdbcc180b072520429010cbc0603 (.node 0x1cdbcc180b07252042901081c0603 .nil .nil) .nil) (.node 0x1d18080525204306029010cbc0603 .nil .nil))) (.node 0x1d180885e520430602901060304a8 (.node 0x1d18080525a1c30602901060304a8 (.node 0x1d18080525204387c2901060304a8 (.node 0x1d1808052520434e82901081c0603 .nil .nil) .nil) (.node 0x1d1808653520430602901081c04a8 (.node 0x1d180805272642901081c060304a8 .nil .nil) .nil)) (.node 0x1d204c180306029010800060304a8 (.node 0x1d204c00030602901081c060304a8 (.node 0x1d180b07252042901081c060304a8 .nil .nil) .nil) (.node 0x1d204c18030602901081c06030400 .nil .nil)))

def q6_89 : BinaryTree ℕ :=
  .node 0x1d204c18056ac30602901081c0603 (.node 0x1d204c18034e830602901081c0603 (.node 0x1d204c18030602f03081c060304a8 (.node 0x1d204c180306029010cbc081c0603 (.node 0x1d204c180306029010cbc060304a8 .nil .nil) .nil) (.node 0x1d204c18034e82901081c060304a8 (.node 0x1d204c18030602f032901081c04a8 .nil .nil) .nil)) (.node 0x1d204c180520430602f03081c04a8 (.node 0x1d204c1805204306029010cbc0603 (.node 0x1d204c180387c30602901060304a8 .nil .nil) .nil) (.node 0x1d204c180520434e82901081c0603 .nil .nil))) (.node 0x1d204c180805230602f03081c04a8 (.node 0x1d204c180800030602f03081c04a8 (.node 0x1d204c1808000306029010cbc0603 (.node 0x1d204c1805a1c30602901060304a8 .nil .nil) .nil) (.node 0x1d204c1808052306029010cbc0603 (.node 0x1d204c180800034e82901081c0603 .nil .nil) .nil)) (.node 0x1d204c180860330602901081c04a8 (.node 0x1d204c18084a830602901081c0603 (.node 0x1d204c180805234e82901081c0603 .nil .nil) .nil) (.node 0x1d204c180865330602901081c04a8 .nil .nil)))

def q6_90 : BinaryTree ℕ :=
  .node 0x1d204c78330602901081c060304a8 (.node 0x1d204c5a830602901081c060304a8 (.node 0x1d204c180b0602901081c060304a8 (.node 0x1d204c180a9013060081c060304a8 (.node 0x1d204c180885e30602901060304a8 .nil .nil) .nil) (.node 0x1d204c1d230602901081c060304a8 (.node 0x1d204c180b0722901081c060304a8 .nil .nil) .nil)) (.node 0x1d204c5a8805230602901081c0603 (.node 0x1d204c5a8800030602901081c0603 (.node 0x1d204c5a8520430602901081c0603 .nil .nil) .nil) (.node 0x1d204c5a8c18030602901081c0603 .nil .nil))) (.node 0x1d256c0005a1c30602901060304a8 (.node 0x1d256c000520430602f03081c04a8 (.node 0x1d256c0005204306029010cbc0603 (.node 0x1d214c18030602901081c060304a8 .nil .nil) .nil) (.node 0x1d256c00056ac30602901081c0603 (.node 0x1d256c000520434e82901081c0603 .nil .nil) .nil)) (.node 0x1d256c1805204306029010c1c0603 (.node 0x1d256c180520430602901081c0600 (.node 0x1d256c180520430602800060304a8 .nil .nil) .nil) (.node 0x1d256c1805204306029010ca80603 .nil .nil)))

def q6_91 : BinaryTree ℕ :=
  .node 0x1d256c180520434e82f032901081c (.node 0x1d256c180520434602901081c0603 (.node 0x1d256c180520430602f030cbc0603 (.node 0x1d256c180520430602f030cbc04a8 (.node 0x1d256c180520430602f03081c0400 .nil .nil) .nil) (.node 0x1d256c180520430602f0329010cbc (.node 0x1d256c180520430602f030cbc081c .nil .nil) .nil)) (.node 0x1d256c180520434e82f03081c04a8 (.node 0x1d256c180520434e829010cbc0603 (.node 0x1d256c180520434e8290108000603 .nil .nil) .nil) (.node 0x1d256c180520434e82f03081c0603 .nil .nil))) (.node 0x1d256c18052043cfc34e829010603 (.node 0x1d256c1805204387c30602f0304a8 (.node 0x1d256c180520438602901060304a8 (.node 0x1d256c180520434e830602f03081c .nil .nil) .nil) (.node 0x1d256c18052043cfc306029010603 (.node 0x1d256c1805204387c34e829010603 .nil .nil) .nil)) (.node 0x1d256c18056ac30602901081c0600 (.node 0x1d256c18056ac3060290108000603 (.node 0x1d256c180560430602901081c0603 .nil .nil) .nil) (.node 0x1d256c18056ac306029010cbc0603 .nil .nil)))

def q6_92 : BinaryTree ℕ :=
  .node 0x1d256c1805a1c30602f03290104a8 (.node 0x1d256c1805a0430602901060304a8 (.node 0x1d256c18056ac34e82901081c0603 (.node 0x1d256c18056ac30602f032901081c (.node 0x1d256c18056ac30602f03081c0603 .nil .nil) .nil) (.node 0x1d256c18056ac520430602f03081c (.node 0x1d256c18056ac387c306029010603 .nil .nil) .nil)) (.node 0x1d256c1805a1c30602f03060304a8 (.node 0x1d256c1805a1c306029010cbc0603 (.node 0x1d256c1805a1c3060290106030400 .nil .nil) .nil) (.node 0x1d256c1805a1c30602f03081c04a8 .nil .nil))) (.node 0x1d256c1805a1c56ac306029010603 (.node 0x1d256c1805a1c34e8306029010603 (.node 0x1d256c1805a1c34e82901081c0603 (.node 0x1d256c1805a1c34e82901060304a8 .nil .nil) .nil) (.node 0x1d256c1805a1c520434e829010603 (.node 0x1d256c1805a1c520430602f0304a8 .nil .nil) .nil)) (.node 0x1d256c1805ebc306029010cbc0603 (.node 0x1d256c1805ebc30602901081c0603 (.node 0x1d256c1805ebc30602901060304a8 .nil .nil) .nil) (.node 0x1d256c1805ebc5204306029010603 .nil .nil)))

def q6_93 : BinaryTree ℕ :=
  .node 0x1d256c18080525ebc306029010603 (.node 0x1d256c1808052520430602f030cbc (.node 0x1d256c1807b05306029010cbc0603 (.node 0x1d256c1807b0530600800060304a8 (.node 0x1d256c1805ebc5a1c306029010603 .nil .nil) .nil) (.node 0x1d256c1807b0534e82901081c0603 (.node 0x1d256c1807b0530602f03081c04a8 .nil .nil) .nil)) (.node 0x1d256c18080525a1c30602f0304a8 (.node 0x1d256c180805256ac30602f03081c (.node 0x1d256c1808052520434e82f03081c .nil .nil) .nil) (.node 0x1d256c18080525a1c34e829010603 .nil .nil))) (.node 0x1d256c4a8520430602901081c0603 (.node 0x1d256c180885e56ac306029010603 (.node 0x1d256c180885e520434e829010603 (.node 0x1d256c180865356ac30602901081c .nil .nil) .nil) (.node 0x1d256c180b07256ac2901081c0603 (.node 0x1d256c180b072520429010cbc0603 .nil .nil) .nil)) (.node 0x1d256c5a85204306029010cbc0603 (.node 0x1d256c5a852043060290108000603 (.node 0x1d256c580520430602901081c0603 .nil .nil) .nil) (.node 0x1d256c5a8520430602f03081c04a8 .nil .nil)))

def q6_94 : BinaryTree ℕ :=
  .node 0x1d256c5a8b07252042901081c0603 (.node 0x1d256c5a85a1c5204306029010603 (.node 0x1d256c5a856ac30602901081c0603 (.node 0x1d256c5a85204387c306029010603 (.node 0x1d256c5a8520434e82901081c0603 .nil .nil) .nil) (.node 0x1d256c5a85a1c30602901081c0603 (.node 0x1d256c5a85a1c30602901060304a8 .nil .nil) .nil)) (.node 0x1d256c5a88653520430602901081c (.node 0x1d256c5a880525a1c306029010603 (.node 0x1d256c5a87b0530602901081c0603 .nil .nil) .nil) (.node 0x1d256c5a8885e5204306029010603 .nil .nil))) (.node 0x1d384b07240002901081c060304a8 (.node 0x1d3848052460330602901081c04a8 (.node 0x1d38480524000306029010cbc0603 (.node 0x1d256c5a8c1805a1c306029010603 .nil .nil) .nil) (.node 0x1d3848653400030602901081c04a8 (.node 0x1d384805270602901081c060304a8 .nil .nil) .nil)) (.node 0x1d384c1808052520430602f030cbc (.node 0x1d384c05230602901081c060304a8 (.node 0x1d384c00030602901081c060304a8 .nil .nil) .nil) (.node 0x1d384c1808052520434e82f03081c .nil .nil)))

def q6_95 : BinaryTree ℕ :=
  .node 0x1d384d256c18030602f03081c04a8 (.node 0x1d384c5a880525a1c306029010603 (.node 0x1d384c180885e520434e829010603 (.node 0x1d384c18086535a1c3060290104a8 (.node 0x1d384c18080525a1c34e829010603 .nil .nil) .nil) (.node 0x1d384c180b0725a1c2901060304a8 (.node 0x1d384c180b072520429010cbc0603 .nil .nil) .nil)) (.node 0x1d384c5a8b07252042901081c0603 (.node 0x1d384c5a8885e5204306029010603 (.node 0x1d384c5a88653520430602901081c .nil .nil) .nil) (.node 0x1d384d256c180306029010cbc0603 .nil .nil))) (.node 0x1d657c1805204306029010cbc0603 (.node 0x1d5a88052520430602901081c0603 (.node 0x1d384d256c5a830602901081c0603 (.node 0x1d384d256c18034e82901081c0603 .nil .nil) .nil) (.node 0x1d656c180560430602901081c0603 .nil .nil)) (.node 0x1d657c18056ac30602901081c0603 (.node 0x1d657c180520434e82901081c0603 (.node 0x1d657c180520430602f03081c04a8 .nil .nil) .nil) (.node 0x1d657c1805a1c30602901060304a8 .nil .nil)))

def q6_96 : BinaryTree ℕ :=
  .node 0x1da1cc18030602901081c060304a8 (.node 0x1d7acc180885e5204306029010603 (.node 0x1d6acd204c18030602901081c0603 (.node 0x1d657c5a88653520430602901081c (.node 0x1d657c5a8520430602901081c0603 .nil .nil) .nil) (.node 0x1d7acc1808653520430602901081c (.node 0x1d7acc18080525a1c306029010603 .nil .nil) .nil)) (.node 0x1d7acd256c18030602901081c0603 (.node 0x1d7acc5a88653520430602901081c (.node 0x1d7acc180b07252042901081c0603 .nil .nil) .nil) (.node 0x1d7acd256c5a830602901081c0603 .nil .nil))) (.node 0x1da1cd204c18030602901060304a8 (.node 0x1da1cc180800030602901060304a8 (.node 0x1da1cc1805a1c30602901060304a8 (.node 0x1da1cc180520430602901060304a8 .nil .nil) .nil) (.node 0x1da1cc180881c30602901060304a8 (.node 0x1da1cc180805230602901060304a8 .nil .nil) .nil)) (.node 0x1da5ec000520430602901060304a8 (.node 0x1da56c1805a0430602901060304a8 (.node 0x1da56c180520430602901060304a8 .nil .nil) .nil) (.node 0x1da5ec0005a1c30602901060304a8 .nil .nil)))

def q6_97 : BinaryTree ℕ :=
  .node 0x1da5ec1805a1c3060290106030400 (.node 0x1da5ec180520434e82901081c0603 (.node 0x1da5ec180520430602f03081c04a8 (.node 0x1da5ec1805204306029010cbc0603 (.node 0x1da5ec180520430602901060304a8 .nil .nil) .nil) (.node 0x1da5ec180520434e82901060304a8 (.node 0x1da5ec180520430602f03290104a8 .nil .nil) .nil)) (.node 0x1da5ec18056ac30602901081c0603 (.node 0x1da5ec18056ac30602901060304a8 (.node 0x1da5ec180520434e8306029010603 .nil .nil) .nil) (.node 0x1da5ec18056ac5204306029010603 .nil .nil))) (.node 0x1da5ec1805a1c34e8306029010603 (.node 0x1da5ec1805a1c30602f03060304a8 (.node 0x1da5ec1805a1c306029010cbc0603 (.node 0x1da5ec1805a1c30602901060304a8 .nil .nil) .nil) (.node 0x1da5ec1805a1c30602f03290104a8 (.node 0x1da5ec1805a1c30602f03081c04a8 .nil .nil) .nil)) (.node 0x1da5ec1805a1c56ac306029010603 (.node 0x1da5ec1805a1c520434e829010603 (.node 0x1da5ec1805a1c520430602f0304a8 .nil .nil) .nil) (.node 0x1da5ec1805ebc30602901060304a8 .nil .nil)))

def q6_98 : BinaryTree ℕ :=
  .node 0x1da5ec180885e56ac306029010603 (.node 0x1da5ec180805256ac306029010603 (.node 0x1da5ec1807b0530602901060304a8 (.node 0x1da5ec1805ebc5a1c306029010603 (.node 0x1da5ec1805ebc5204306029010603 .nil .nil) .nil) (.node 0x1da5ec1808052520434e829010603 (.node 0x1da5ec1807b1d30602901060304a8 .nil .nil) .nil)) (.node 0x1da5ec180865352043060290104a8 (.node 0x1da5ec18080525ebc306029010603 (.node 0x1da5ec18080525a1c30602f0304a8 .nil .nil) .nil) (.node 0x1da5ec180885e520434e829010603 .nil .nil))) (.node 0x1da5ed256c18056ac306029010603 (.node 0x1da5ec5a8c1805204306029010603 (.node 0x1da5ec5a880525204306029010603 (.node 0x1da5ec180b07252042901060304a8 .nil .nil) .nil) (.node 0x1da5ed256c180520434e829010603 (.node 0x1da5ec5a8c1805a1c306029010603 .nil .nil) .nil)) (.node 0x1db9cc18080525a1c30602f0304a8 (.node 0x1da5ed384c18030602901060304a8 (.node 0x1da5ed256c5a85204306029010603 .nil .nil) .nil) (.node 0x1db9cda5ec18030602901060304a8 .nil .nil)))

def q6_99 : BinaryTree ℕ :=
  .node 0x1e901805252043060081c060304a8 (.node 0x1e18080525a1c30602901060304a8 (.node 0x1e18080525204306029010cbc0603 (.node 0x1e1808052520430600800060304a8 (.node 0x1dfbcc18080525a1c306029010603 .nil .nil) .nil) (.node 0x1e1808052520434e82901081c0603 (.node 0x1e1808052520430602f03081c04a8 .nil .nil) .nil)) (.node 0x1e180b07252042901081c060304a8 (.node 0x1e180885e520430602901060304a8 (.node 0x1e1808653520430602901081c04a8 .nil .nil) .nil) (.node 0x1e5a88052520430602901081c0603 .nil .nil))) (.node 0x1e9818000520430600800060304a8 (.node 0x1e980805252043060081c060304a8 (.node 0x1e901d25652043060081c060304a8 (.node 0x1e901c00052043060081c060304a8 .nil .nil) .nil) (.node 0x1e98080525204387c3060060304a8 (.node 0x1e9808052520430602800060304a8 .nil .nil) .nil)) (.node 0x1e9818000520430600cbc081c0603 (.node 0x1e981800052043060081c060304a8 (.node 0x1e981800052043060081c06030400 .nil .nil) .nil) (.node 0x1e98180005204306029010cbc0603 .nil .nil)))

def q6_100 : BinaryTree ℕ :=
  .node 0x1e981805252043000081c060304a8 (.node 0x1e98180005a1c30602901060304a8 (.node 0x1e98180005204387c3060060304a8 (.node 0x1e9818000520434e83060081c0603 (.node 0x1e9818000520434e82901081c0603 .nil .nil) .nil) (.node 0x1e98180005a1c3060081c060304a8 (.node 0x1e981800056ac52043060081c0603 .nil .nil) .nil)) (.node 0x1e981801052043060081c060304a8 (.node 0x1e981800252043060081c060304a8 (.node 0x1e98180005a1c52043060060304a8 .nil .nil) .nil) (.node 0x1e981804052043060081c060304a8 .nil .nil))) (.node 0x1e981805252043060081c04000200 (.node 0x1e9818052520430600804060304a8 (.node 0x1e9818052520430600800060304a8 (.node 0x1e981805252043060080006030400 .nil .nil) .nil) (.node 0x1e9818052520430600810060304a8 (.node 0x1e9818052520430600808060304a8 .nil .nil) .nil)) (.node 0x1e981805252043060081c06030408 (.node 0x1e981805252043060081c06030400 (.node 0x1e981805252043060081c060004a8 .nil .nil) .nil) (.node 0x1e981805252043060081c06030420 .nil .nil)))

def q6_101 : BinaryTree ℕ :=
  .node 0x1e981805252043060081c070304a8 (.node 0x1e981805252043060081c06030600 (.node 0x1e981805252043060081c060304b8 (.node 0x1e981805252043060081c060304ac (.node 0x1e981805252043060081c060304a8 .nil .nil) .nil) (.node 0x1e981805252043060081c060305a8 (.node 0x1e981805252043060081c060304e8 .nil .nil) .nil)) (.node 0x1e981805252043060081c06a80603 (.node 0x1e981805252043060081c064304a8 (.node 0x1e981805252043060081c061304a8 .nil .nil) .nil) (.node 0x1e981805252043060081c06ab0400 .nil .nil))) (.node 0x1e9818052520430600c1c060304a8 (.node 0x1e981805252043060085c060304a8 (.node 0x1e981805252043060083c060304a8 (.node 0x1e981805252043060081e060304a8 .nil .nil) .nil) (.node 0x1e9818052520430600c1c06030400 (.node 0x1e9818052520430600a1c060304a8 .nil .nil) .nil)) (.node 0x1e9818052520430600ca8081c0603 (.node 0x1e9818052520430600ca808000603 (.node 0x1e9818052520430600c1c081c0603 .nil .nil) .nil) (.node 0x1e9818052520430600cbc08000603 .nil .nil)))

def q6_102 : BinaryTree ℕ :=
  .node 0x1e98180525204306029010c1c0603 (.node 0x1e98180525204306024a8081c0603 (.node 0x1e98180525204306014a8081c0603 (.node 0x1e9818052520430600e1f0cbc0603 (.node 0x1e9818052520430600e03081c04a8 .nil .nil) .nil) (.node 0x1e981805252043060181c060304a8 (.node 0x1e9818052520430601603081c04a8 .nil .nil) .nil)) (.node 0x1e981805252043060281c060304a8 (.node 0x1e9818052520430602800060304a8 (.node 0x1e9818052520430602603081c04a8 .nil .nil) .nil) (.node 0x1e9818052520430602901081c0600 .nil .nil))) (.node 0x1e9818052520430602f030cbc0603 (.node 0x1e9818052520430602f03080004a8 (.node 0x1e981805252043060291d0cbc0603 (.node 0x1e98180525204306029010ca80603 .nil .nil) .nil) (.node 0x1e9818052520430602f030cbc04a8 (.node 0x1e9818052520430602f03081c0400 .nil .nil) .nil)) (.node 0x1e981805252043062081c060304a8 (.node 0x1e9818052520430602f0329010cbc (.node 0x1e9818052520430602f030cbc081c .nil .nil) .nil) (.node 0x1e981805252043068081c060304a8 .nil .nil)))

def q6_103 : BinaryTree ℕ :=
  .node 0x1e9818052520434e82f03081c0603 (.node 0x1e9818052520434e82000081c0603 (.node 0x1e981805252043460081c060304a8 (.node 0x1e981805252043460081c06030400 (.node 0x1e981805252043260081c060304a8 .nil .nil) .nil) (.node 0x1e9818052520434603060081c0603 (.node 0x1e9818052520434602901081c0603 .nil .nil) .nil)) (.node 0x1e9818052520434e8291d081c0603 (.node 0x1e9818052520434e829010cbc0603 (.node 0x1e9818052520434e8290108000603 .nil .nil) .nil) (.node 0x1e9818052520434e82f03081c04a8 .nil .nil))) (.node 0x1e98180525204366334e8081c0603 (.node 0x1e9818052520434e830602f03081c (.node 0x1e9818052520434e8306008000603 (.node 0x1e9818052520434e82f032901081c .nil .nil) .nil) (.node 0x1e9818052520436633060081c0400 .nil .nil)) (.node 0x1e9818052520438602901060304a8 (.node 0x1e981805252043860081c060304a8 (.node 0x1e9818052520438600800060304a8 .nil .nil) .nil) (.node 0x1e9818052520438603060060304a8 .nil .nil)))

def q6_104 : BinaryTree ℕ :=
  .node 0x1e981805252043961387c060304a8 (.node 0x1e98180525204387c34e829010603 (.node 0x1e98180525204387c30602f0304a8 (.node 0x1e98180525204387c30600cbc0603 (.node 0x1e98180525204387c306006030400 .nil .nil) .nil) (.node 0x1e98180525204387c34e8081c0603 (.node 0x1e98180525204387c34e8060304a8 .nil .nil) .nil)) (.node 0x1e98180525204396130600cbc0603 (.node 0x1e98180525204387c3663060304a8 (.node 0x1e98180525204387c34e830600603 .nil .nil) .nil) (.node 0x1e98180525204396134e8081c0603 .nil .nil))) (.node 0x1e9818052520446033060081c04a8 (.node 0x1e981805252043cfc34e829010603 (.node 0x1e981805252043cfc306029010603 (.node 0x1e981805252043cfc3060081c0603 .nil .nil) .nil) (.node 0x1e9818052520444a83060081c0603 (.node 0x1e981805252043cfc387c30600603 .nil .nil) .nil)) (.node 0x1e9818052520c3060081c060304a8 (.node 0x1e98180525204481c3060060304a8 (.node 0x1e9818052520448003060060304a8 .nil .nil) .nil) (.node 0x1e981805252143060081c060304a8 .nil .nil)))

def q6_105 : BinaryTree ℕ :=
  .node 0x1e98180525a0430602901060304a8 (.node 0x1e981805256ac520430602f03081c (.node 0x1e9818052560452043060081c0603 (.node 0x1e9818052560430602901081c0603 (.node 0x1e981805256043060081c060304a8 .nil .nil) .nil) (.node 0x1e981805256ac52043060081c0600 (.node 0x1e981805256ac5204306008000603 .nil .nil) .nil)) (.node 0x1e98180525a0430600800060304a8 (.node 0x1e981805256ac56073060081c0603 (.node 0x1e981805256ac5204387c30600603 .nil .nil) .nil) (.node 0x1e98180525a043060081c060304a8 .nil .nil))) (.node 0x1e98180525a1c3060060304a80008 (.node 0x1e98180525a1c3060060304a80001 (.node 0x1e98180525a1c3060060304a80000 (.node 0x1e98180525a0452043060060304a8 .nil .nil) .nil) (.node 0x1e98180525a1c3060060304a80004 (.node 0x1e98180525a1c3060060304a80002 .nil .nil) .nil)) (.node 0x1e98180525a1c3060060304a80040 (.node 0x1e98180525a1c3060060304a80020 (.node 0x1e98180525a1c3060060304a80010 .nil .nil) .nil) (.node 0x1e98180525a1c3060060304a80080 .nil .nil)))

def q6_106 : BinaryTree ℕ :=
  .node 0x1e98180525a1c3060290106030400 (.node 0x1e98180525a1c30600cbc060304a8 (.node 0x1e98180525a1c306006ab060304a8 (.node 0x1e98180525a1c3060060304a80400 (.node 0x1e98180525a1c3060060304a80200 .nil .nil) .nil) (.node 0x1e98180525a1c3060081c06030400 (.node 0x1e98180525a1c30600800060304a8 .nil .nil) .nil)) (.node 0x1e98180525a1c30601000060304a8 (.node 0x1e98180525a1c30600e1f060304a8 (.node 0x1e98180525a1c30600cbc081c0603 .nil .nil) .nil) (.node 0x1e98180525a1c30602000060304a8 .nil .nil))) (.node 0x1e98180525a1c30602f03290104a8 (.node 0x1e98180525a1c30602da9060304a8 (.node 0x1e98180525a1c3060291d060304a8 (.node 0x1e98180525a1c306029010cbc0603 .nil .nil) .nil) (.node 0x1e98180525a1c30602f03081c04a8 (.node 0x1e98180525a1c30602f03060304a8 .nil .nil) .nil)) (.node 0x1e98180525a1c34e8306029010603 (.node 0x1e98180525a1c34e83060081c0603 (.node 0x1e98180525a1c34e83060060304a8 .nil .nil) .nil) (.node 0x1e98180525a1c36633060060304a8 .nil .nil)))

def q6_107 : BinaryTree ℕ :=
  .node 0x1e98180525a1c56ac3060081c0603 (.node 0x1e98180525a1c520430602f0304a8 (.node 0x1e98180525a1c48003060060304a8 (.node 0x1e98180525a1c40003060060304a8 (.node 0x1e98180525a1c39613060060304a8 .nil .nil) .nil) (.node 0x1e98180525a1c520430600cbc0603 (.node 0x1e98180525a1c5204306006030400 .nil .nil) .nil)) (.node 0x1e98180525a1c56073060060304a8 (.node 0x1e98180525a1c520434e830600603 (.node 0x1e98180525a1c520434e829010603 .nil .nil) .nil) (.node 0x1e98180525a1c56ac3060060304a8 .nil .nil))) (.node 0x1e98180525ebc5a1c3060060304a8 (.node 0x1e98180525e1f5a1c3060060304a8 (.node 0x1e98180525a1c56ac520430600603 (.node 0x1e98180525a1c56ac306029010603 .nil .nil) .nil) (.node 0x1e98180525ebc5204306029010603 (.node 0x1e98180525ebc52043060081c0603 .nil .nil) .nil)) (.node 0x1e98180525ebc5a1c520430600603 (.node 0x1e98180525ebc5a1c306029010603 (.node 0x1e98180525ebc5a1c3060081c0603 .nil .nil) .nil) (.node 0x1e981805270605204081c060304a8 .nil .nil)))

def q6_108 : BinaryTree ℕ :=
  .node 0x1e98180527b1d5a1c3060060304a8 (.node 0x1e98180527a7c5a1c3060060304a8 (.node 0x1e981805272645a1c3060060304a8 (.node 0x1e98180527264520434e8081c0603 (.node 0x1e981805272641000081c060304a8 .nil .nil) .nil) (.node 0x1e98180527a7c52043060060304a8 (.node 0x1e981805276ec52043060081c0603 .nil .nil) .nil)) (.node 0x1e98180527b0556ac3060081c0603 (.node 0x1e98180527b05520434e8081c0603 (.node 0x1e98180527b05520430600cbc0603 .nil .nil) .nil) (.node 0x1e98180527b055a1c3060060304a8 .nil .nil))) (.node 0x1e981845252043060081c06030400 (.node 0x1e981805a52043060081c060304a8 (.node 0x1e981805652043060081c060304a8 (.node 0x1e981805280005a1c3060060304a8 .nil .nil) .nil) (.node 0x1e981825252043060081c060304a8 (.node 0x1e981807252043060081c060304a8 .nil .nil) .nil)) (.node 0x1e98184a8805252043060081c0603 (.node 0x1e98184a8800052043060081c0603 (.node 0x1e981845252043060081c060304a8 .nil .nil) .nil) (.node 0x1e98184fa80525a1c3060060304a8 .nil .nil)))

def q6_109 : BinaryTree ℕ :=
  .node 0x1e9818800520430602901060304a8 (.node 0x1e9818653805256ac52043060081c (.node 0x1e9818653805252043060080004a8 (.node 0x1e9818653800052043060081c04a8 (.node 0x1e9818603805252043060081c04a8 .nil .nil) .nil) (.node 0x1e981865380525204387c306004a8 (.node 0x1e9818653805252043060081c0400 .nil .nil) .nil)) (.node 0x1e981865384fa52043060081c04a8 (.node 0x1e981865380525a1c5204306004a8 (.node 0x1e981865380525a1c3060060304a8 .nil .nil) .nil) (.node 0x1e981880052043060081c060304a8 .nil .nil))) (.node 0x1e9818852520430600800060304a8 (.node 0x1e981881c520430602901060304a8 (.node 0x1e981881c52043060081c060304a8 (.node 0x1e9818800805252043060060304a8 .nil .nil) .nil) (.node 0x1e981881c805252043060060304a8 (.node 0x1e981881c800052043060060304a8 .nil .nil) .nil)) (.node 0x1e9818852805252043060060304a8 (.node 0x1e9818852520430602901060304a8 (.node 0x1e981885252043060081c060304a8 .nil .nil) .nil) (.node 0x1e981885e52043060060304a80000 .nil .nil)))

def q6_110 : BinaryTree ℕ :=
  .node 0x1e981885e5204306006ab060304a8 (.node 0x1e981885e52043060060304a80040 (.node 0x1e981885e52043060060304a80008 (.node 0x1e981885e52043060060304a80004 (.node 0x1e981885e52043060060304a80002 .nil .nil) .nil) (.node 0x1e981885e52043060060304a80020 (.node 0x1e981885e52043060060304a80010 .nil .nil) .nil)) (.node 0x1e981885e52043060060304a80200 (.node 0x1e981885e52043060060304a80100 (.node 0x1e981885e52043060060304a80080 .nil .nil) .nil) (.node 0x1e981885e52043060060304a80400 .nil .nil))) (.node 0x1e981885e520430601000060304a8 (.node 0x1e981885e520430600cbc060304a8 (.node 0x1e981885e52043060081c06030400 (.node 0x1e981885e520430600800060304a8 .nil .nil) .nil) (.node 0x1e981885e520430600e1f060304a8 (.node 0x1e981885e520430600cbc081c0603 .nil .nil) .nil)) (.node 0x1e981885e5204306029010cbc0603 (.node 0x1e981885e52043060290106030400 (.node 0x1e981885e520430602000060304a8 .nil .nil) .nil) (.node 0x1e981885e52043060291d060304a8 .nil .nil)))

def q6_111 : BinaryTree ℕ :=
  .node 0x1e981885e520439613060060304a8 (.node 0x1e981885e520434e83060060304a8 (.node 0x1e981885e520430602f03290104a8 (.node 0x1e981885e520430602f03081c04a8 (.node 0x1e981885e520430602f03060304a8 .nil .nil) .nil) (.node 0x1e981885e520434e82901081c0603 (.node 0x1e981885e520434e82901060304a8 .nil .nil) .nil)) (.node 0x1e981885e520436633060060304a8 (.node 0x1e981885e520434e8306029010603 (.node 0x1e981885e520434e83060081c0603 .nil .nil) .nil) (.node 0x1e981885e5204387c3060060304a8 .nil .nil))) (.node 0x1e981885e56ac5204306029010603 (.node 0x1e981885e56ac52043060060304a8 (.node 0x1e981885e560752043060060304a8 (.node 0x1e981885e520440003060060304a8 .nil .nil) .nil) (.node 0x1e981885e56ac52043060081c0603 .nil .nil)) (.node 0x1e981885e5a1c52043060060304a8 (.node 0x1e981885e5a1c30602901060304a8 (.node 0x1e981885e5a1c3060081c060304a8 .nil .nil) .nil) (.node 0x1e981885e726452043060060304a8 .nil .nil)))

def q6_112 : BinaryTree ℕ :=
  .node 0x1e981885e865352043060081c04a8 (.node 0x1e981885e8052520434e830600603 (.node 0x1e981885e8052520430600cbc0603 (.node 0x1e981885e80525204306006030400 (.node 0x1e981885e800052043060060304a8 .nil .nil) .nil) (.node 0x1e981885e8052520434e829010603 (.node 0x1e981885e8052520430602f0304a8 .nil .nil) .nil)) (.node 0x1e981885e84fa52043060060304a8 (.node 0x1e981885e80525a1c3060060304a8 (.node 0x1e981885e805256ac520430600603 .nil .nil) .nil) (.node 0x1e981885e865352043060060304a8 .nil .nil))) (.node 0x1e981905252043060081c060304a8 (.node 0x1e981885e880052043060060304a8 (.node 0x1e981885e865380525204306004a8 (.node 0x1e981885e865352043060290104a8 .nil .nil) .nil) (.node 0x1e9818e5f885e52043060060304a8 (.node 0x1e9818cfe885e52043060060304a8 .nil .nil) .nil)) (.node 0x1e981a9538052520430600cbc0603 (.node 0x1e981a05252043060081c060304a8 (.node 0x1e981a00052043060081c060304a8 .nil .nil) .nil) (.node 0x1e981a9538052520434e8081c0603 .nil .nil)))

def q6_113 : BinaryTree ℕ :=
  .node 0x1e981b0725204081c060304a80004 (.node 0x1e981b06080005204081c060304a8 (.node 0x1e981af53805252043060081c04a8 (.node 0x1e981a95f885e52043060060304a8 (.node 0x1e981a953885e52043060060304a8 .nil .nil) .nil) (.node 0x1e981b06052043060081c060304a8 (.node 0x1e981b06052042901081c060304a8 .nil .nil) .nil)) (.node 0x1e981b0725204081c060304a80001 (.node 0x1e981b0725204081c060304a80000 (.node 0x1e981b06080525204081c060304a8 .nil .nil) .nil) (.node 0x1e981b0725204081c060304a80002 .nil .nil))) (.node 0x1e981b0725204081c060304a80100 (.node 0x1e981b0725204081c060304a80020 (.node 0x1e981b0725204081c060304a80010 (.node 0x1e981b0725204081c060304a80008 .nil .nil) .nil) (.node 0x1e981b0725204081c060304a80080 (.node 0x1e981b0725204081c060304a80040 .nil .nil) .nil)) (.node 0x1e981b0725204081c06ab060304a8 (.node 0x1e981b0725204081c060304a80400 (.node 0x1e981b0725204081c060304a80200 .nil .nil) .nil) (.node 0x1e981b0725204081c0800060304a8 .nil .nil)))

def q6_114 : BinaryTree ℕ :=
  .node 0x1e981b07252042f032901081c04a8 (.node 0x1e981b072520429010cbc060304a8 (.node 0x1e981b07252042000081c060304a8 (.node 0x1e981b07252041000081c060304a8 (.node 0x1e981b07252040e1f081c060304a8 .nil .nil) .nil) (.node 0x1e981b07252042901081c06030400 (.node 0x1e981b072520429010800060304a8 .nil .nil) .nil)) (.node 0x1e981b07252042da9081c060304a8 (.node 0x1e981b0725204291d081c060304a8 (.node 0x1e981b072520429010cbc081c0603 .nil .nil) .nil) (.node 0x1e981b07252042f03081c060304a8 .nil .nil))) (.node 0x1e981b072520434e8081c060304a8 (.node 0x1e981b072520430600cbc081c0603 (.node 0x1e981b07252043060081c06030400 (.node 0x1e981b072520430600800060304a8 .nil .nil) .nil) (.node 0x1e981b072520430602f03081c04a8 (.node 0x1e981b0725204306029010cbc0603 .nil .nil) .nil)) (.node 0x1e981b07252043663081c060304a8 (.node 0x1e981b072520434e83060081c0603 (.node 0x1e981b072520434e82901081c0603 .nil .nil) .nil) (.node 0x1e981b0725204387c081c060304a8 .nil .nil)))

def q6_115 : BinaryTree ℕ :=
  .node 0x1e981b0725a1c52042901060304a8 (.node 0x1e981b07256ac52042901081c0603 (.node 0x1e981b07252044000081c060304a8 (.node 0x1e981b07252043961081c060304a8 (.node 0x1e981b0725204387c3060060304a8 .nil .nil) .nil) (.node 0x1e981b07256ac5204081c060304a8 (.node 0x1e981b07256075204081c060304a8 .nil .nil) .nil)) (.node 0x1e981b0725a1c30602901060304a8 (.node 0x1e981b0725a1c3060081c060304a8 (.node 0x1e981b07256ac52043060081c0603 .nil .nil) .nil) (.node 0x1e981b0725a1c5204081c060304a8 .nil .nil))) (.node 0x1e981b07280525204081c06030400 (.node 0x1e981b0727b055204081c060304a8 (.node 0x1e981b07272645204081c060304a8 (.node 0x1e981b0725a1c52043060060304a8 .nil .nil) .nil) (.node 0x1e981b072805252040800060304a8 (.node 0x1e981b07280005204081c060304a8 .nil .nil) .nil)) (.node 0x1e981b072805252042f03081c04a8 (.node 0x1e981b0728052520429010cbc0603 (.node 0x1e981b072805252040cbc081c0603 .nil .nil) .nil) (.node 0x1e981b0728052520434e8081c0603 .nil .nil)))

def q6_116 : BinaryTree ℕ :=
  .node 0x1e981b072885e52043060060304a8 (.node 0x1e981b072865352042901081c04a8 (.node 0x1e981b07280525a1c5204060304a8 (.node 0x1e981b07280525a1c3060060304a8 (.node 0x1e981b072805256ac5204081c0603 .nil .nil) .nil) (.node 0x1e981b07286535204081c060304a8 (.node 0x1e981b07284fa5204081c060304a8 .nil .nil) .nil)) (.node 0x1e981b072885e5204081c060304a8 (.node 0x1e981b072865380525204081c04a8 (.node 0x1e981b072865352043060081c04a8 .nil .nil) .nil) (.node 0x1e981b072885e52042901060304a8 .nil .nil))) (.node 0x1e981b87e52043060081c060304a8 (.node 0x1e981b072a9535204081c060304a8 (.node 0x1e981b072a0005204081c060304a8 (.node 0x1e981b072885e80525204060304a8 .nil .nil) .nil) (.node 0x1e981b673b0725204081c060304a8 (.node 0x1e981b4fab0725204081c060304a8 .nil .nil) .nil)) (.node 0x1e981b87e805252043060060304a8 (.node 0x1e981b87e5204387c3060060304a8 (.node 0x1e981b87e520430602901060304a8 .nil .nil) .nil) (.node 0x1e981b87e885e52043060060304a8 .nil .nil)))

def q6_117 : BinaryTree ℕ :=
  .node 0x1e981c180805252043460081c0603 (.node 0x1e981c05252043060081c060304a8 (.node 0x1e981b87eb07280525204060304a8 (.node 0x1e981b87eb07252043060060304a8 (.node 0x1e981b87eb07252042901060304a8 .nil .nil) .nil) (.node 0x1e981c00052043060081c060304a8 (.node 0x1e981b973b0725204081c060304a8 .nil .nil) .nil)) (.node 0x1e981c1808052520430600c1c0603 (.node 0x1e981c180805252043060081c0600 (.node 0x1e981c18080005a1c3060060304a8 .nil .nil) .nil) (.node 0x1e981c1808052520430602f030cbc .nil .nil))) (.node 0x1e981c18080525a1c306006030400 (.node 0x1e981c18080525204387c34e80603 (.node 0x1e981c180805252043860060304a8 (.node 0x1e981c1808052520434e82f03081c .nil .nil) .nil) (.node 0x1e981c18080525a043060060304a8 (.node 0x1e981c180805256043060081c0603 .nil .nil) .nil)) (.node 0x1e981c18080525a1c34e830600603 (.node 0x1e981c18080525a1c30602f0304a8 (.node 0x1e981c18080525a1c30600cbc0603 .nil .nil) .nil) (.node 0x1e981c18080525a1c56ac30600603 .nil .nil)))

def q6_118 : BinaryTree ℕ :=
  .node 0x1e981c180885e5204306006030400 (.node 0x1e981c18086535a1c3060060304a8 (.node 0x1e981c180865352043060081c0400 (.node 0x1e981c180865352043060080004a8 (.node 0x1e981c180860352043060081c04a8 .nil .nil) .nil) (.node 0x1e981c180865356ac52043060081c (.node 0x1e981c18086535204387c306004a8 .nil .nil) .nil)) (.node 0x1e981c180881c52043060060304a8 (.node 0x1e981c180880052043060060304a8 (.node 0x1e981c18086535a1c5204306004a8 .nil .nil) .nil) (.node 0x1e981c180885252043060060304a8 .nil .nil))) (.node 0x1e981c180885e5a1c3060060304a8 (.node 0x1e981c180885e520434e829010603 (.node 0x1e981c180885e520430602f0304a8 (.node 0x1e981c180885e520430600cbc0603 .nil .nil) .nil) (.node 0x1e981c180885e56ac520430600603 (.node 0x1e981c180885e520434e830600603 .nil .nil) .nil)) (.node 0x1e981c180b07252040800060304a8 (.node 0x1e981c180b0605204081c060304a8 (.node 0x1e981c180885e86535204306004a8 .nil .nil) .nil) (.node 0x1e981c180b0725204081c06030400 .nil .nil)))

def q6_119 : BinaryTree ℕ :=
  .node 0x1e981c180b87eb0725204060304a8 (.node 0x1e981c180b0725a1c3060060304a8 (.node 0x1e981c180b072520434e8081c0603 (.node 0x1e981c180b07252042f03081c04a8 (.node 0x1e981c180b072520429010cbc0603 .nil .nil) .nil) (.node 0x1e981c180b07256ac5204081c0603 (.node 0x1e981c180b0725204387c060304a8 .nil .nil) .nil)) (.node 0x1e981c180b072885e5204060304a8 (.node 0x1e981c180b07286535204081c04a8 (.node 0x1e981c180b0725a1c5204060304a8 .nil .nil) .nil) (.node 0x1e981c180b87e52043060060304a8 .nil .nil))) (.node 0x1e981c580805252043060081c0603 (.node 0x1e981c1d2885e52043060060304a8 (.node 0x1e981c1d2865352043060081c04a8 (.node 0x1e981c1d280525a1c3060060304a8 .nil .nil) .nil) (.node 0x1e981c1d2b0725204081c060304a8 .nil .nil)) (.node 0x1e981c5a880525204387c30600603 (.node 0x1e981c5a880525204306008000603 (.node 0x1e981c5a8800052043060081c0603 .nil .nil) .nil) (.node 0x1e981c5a880525a1c3060060304a8 .nil .nil)))

def q6_120 : BinaryTree ℕ :=
  .node 0x1e981c5a8b0725204081c060304a8 (.node 0x1e981c5a88653805252043060081c (.node 0x1e981c5a8865352043060081c04a8 (.node 0x1e981c5a880525a1c520430600603 (.node 0x1e981c5a880525a1c306029010603 .nil .nil) .nil) (.node 0x1e981c5a88653520430602901081c (.node 0x1e981c5a8865352043060081c0603 .nil .nil) .nil)) (.node 0x1e981c5a8885e5204306029010603 (.node 0x1e981c5a8885e52043060081c0603 (.node 0x1e981c5a8885e52043060060304a8 .nil .nil) .nil) (.node 0x1e981c5a8885e8052520430600603 .nil .nil))) (.node 0x1e981c5a8c180885e520430600603 (.node 0x1e981c5a8b07280525204081c0603 (.node 0x1e981c5a8b07252043060081c0603 (.node 0x1e981c5a8b07252042901081c0603 .nil .nil) .nil) (.node 0x1e981c5a8c180865352043060081c (.node 0x1e981c5a8c18080525a1c30600603 .nil .nil) .nil)) (.node 0x1e981c78380525a1c3060060304a8 (.node 0x1e981c783805252043060081c0400 (.node 0x1e981c5a8c180b0725204081c0603 .nil .nil) .nil) (.node 0x1e981c783885e52043060060304a8 .nil .nil)))

def q6_121 : BinaryTree ℕ :=
  .node 0x1e981d204c1803060081c060304a8 (.node 0x1e981cdbc805252043060081c0603 (.node 0x1e981c99c885e52043060060304a8 (.node 0x1e981c99c865352043060081c04a8 (.node 0x1e981c99c80525a1c3060060304a8 .nil .nil) .nil) (.node 0x1e981c9de885e52043060060304a8 (.node 0x1e981c99cb0725204081c060304a8 .nil .nil) .nil)) (.node 0x1e981d20480003060081c060304a8 (.node 0x1e981d20452043060081c060304a8 (.node 0x1e981d20430602901081c060304a8 .nil .nil) .nil) (.node 0x1e981d20480523060081c060304a8 .nil .nil))) (.node 0x1e981d256520434e82901081c0603 (.node 0x1e981d256520430600cbc081c0603 (.node 0x1e981d25652043060081c06030400 (.node 0x1e981d256520430600800060304a8 .nil .nil) .nil) (.node 0x1e981d256520430602f03081c04a8 (.node 0x1e981d2565204306029010cbc0603 .nil .nil) .nil)) (.node 0x1e981d25656ac3060081c060304a8 (.node 0x1e981d2565204387c3060060304a8 (.node 0x1e981d256520434e83060081c0603 .nil .nil) .nil) (.node 0x1e981d25656ac30602901081c0603 .nil .nil)))

def q6_122 : BinaryTree ℕ :=
  .node 0x1e981d256c1805a1c3060060304a8 (.node 0x1e981d25680525a1c3060060304a8 (.node 0x1e981d2565a1c52043060060304a8 (.node 0x1e981d2565a1c30602901060304a8 (.node 0x1e981d2565a1c3060081c060304a8 .nil .nil) .nil) (.node 0x1e981d256805256ac3060081c0603 (.node 0x1e981d2567b053060081c060304a8 .nil .nil) .nil)) (.node 0x1e981d256b0725204081c060304a8 (.node 0x1e981d256885e52043060060304a8 (.node 0x1e981d256865352043060081c04a8 .nil .nil) .nil) (.node 0x1e981d256c18056ac3060081c0603 .nil .nil))) (.node 0x1e981d384d2563060081c060304a8 (.node 0x1e981d384865352043060081c04a8 (.node 0x1e981d38480525a1c3060060304a8 (.node 0x1e981d256c5a852043060081c0603 .nil .nil) .nil) (.node 0x1e981d384b0725204081c060304a8 (.node 0x1e981d384885e52043060060304a8 .nil .nil) .nil)) (.node 0x1e981da5e520430602901060304a8 (.node 0x1e981da5e52043060081c060304a8 (.node 0x1e981d7ac805252043060081c0603 .nil .nil) .nil) (.node 0x1e981da5e5a1c3060081c060304a8 .nil .nil)))

def q6_123 : BinaryTree ℕ :=
  .node 0x1e99de981b0725204081c060304a8 (.node 0x1e981da5ec1805a1c3060060304a8 (.node 0x1e981da5e80525a1c3060060304a8 (.node 0x1e981da5e805252043060060304a8 (.node 0x1e981da5e5a1c52043060060304a8 .nil .nil) .nil) (.node 0x1e981da5ec18052043060060304a8 (.node 0x1e981da5e885e52043060060304a8 .nil .nil) .nil)) (.node 0x1e99de98180525a1c3060060304a8 (.node 0x1e981db9c80525a1c3060060304a8 (.node 0x1e981da5ed25652043060060304a8 .nil .nil) .nil) (.node 0x1e99de981885e52043060060304a8 .nil .nil))) (.node 0x1ed81805252043060081c06030400 (.node 0x1e9d3e981b0725204081c060304a8 (.node 0x1e9d3e981885e52043060060304a8 (.node 0x1e9d3e98180525a1c3060060304a8 .nil .nil) .nil) (.node 0x1eb81805252043060081c060304a8 (.node 0x1e9dfe981885e52043060060304a8 .nil .nil) .nil)) (.node 0x1eda980525204306029010cbc0603 (.node 0x1ed81c580805252043060081c0603 (.node 0x1ed81805252043060081c060304a8 .nil .nil) .nil) (.node 0x1eda98052520430602f03081c04a8 .nil .nil)))

def q6_124 : BinaryTree ℕ :=
  .node 0x1ef83c18080525a1c30602f0304a8 (.node 0x1ef838000520430602f03081c04a8 (.node 0x1eda9e981885e52043060060304a8 (.node 0x1eda9e98180525a1c3060060304a8 (.node 0x1eda9c5a88653520430602901081c .nil .nil) .nil) (.node 0x1ef83800052043060081c060304a8 (.node 0x1eda9e981b0725204081c060304a8 .nil .nil) .nil)) (.node 0x1ef83c1808052520434e82f03081c (.node 0x1ef83c1808052520430602f030cbc (.node 0x1ef83c180805252043060081c0400 .nil .nil) .nil) (.node 0x1ef83c18080525a1c3060060304a8 .nil .nil))) (.node 0x1ef83e981b0725204081c060304a8 (.node 0x1ef83e981805252043060081c0400 (.node 0x1ef83c5a8805252043060081c0603 (.node 0x1ef83c180865352043060081c04a8 .nil .nil) .nil) (.node 0x1ef83e981885e52043060060304a8 (.node 0x1ef83e98180525a1c3060060304a8 .nil .nil) .nil)) (.node 0x1f072c18052042901081c060304a8 (.node 0x1f060c18052042901081c060304a8 (.node 0x1f060c00052042901081c060304a8 .nil .nil) .nil) (.node 0x1f1e080005204306029010cbc0603 .nil .nil)))

def q6_125 : BinaryTree ℕ :=
  .node 0x1f1e0c18080525a1c30602f0304a8 (.node 0x1f1e0c180805252042800060304a8 (.node 0x1f1e080005a1c30602901060304a8 (.node 0x1f1e080005204387c2901060304a8 (.node 0x1f1e08000520434e82901081c0603 .nil .nil) .nil) (.node 0x1f1e0881c520430602901060304a8 (.node 0x1f1e08603520430602901081c04a8 .nil .nil) .nil)) (.node 0x1f1e0c18080525204387c2f0304a8 (.node 0x1f1e0c1808052520434e82f03081c (.node 0x1f1e0c1808052520430602f030cbc .nil .nil) .nil) (.node 0x1f1e0c180805252043cfc29010603 .nil .nil))) (.node 0x1f1e0c180b0725a1c2901060304a8 (.node 0x1f1e0c180885e520434e829010603 (.node 0x1f1e0c18086535204387c290104a8 (.node 0x1f1e0c18080525a1c34e829010603 .nil .nil) .nil) (.node 0x1f1e0c180b07252042f03081c04a8 (.node 0x1f1e0c180b072520429010cbc0603 .nil .nil) .nil)) (.node 0x1f1e0c5a880525a1c306029010603 (.node 0x1f1e0c5a880525204387c29010603 (.node 0x1f1e0c180b87e52042901060304a8 .nil .nil) .nil) (.node 0x1f1e0c5a88653520430602901081c .nil .nil)))

def q6_126 : BinaryTree ℕ :=
  .node 0x1f276c180520430602f03081c04a8 (.node 0x1f1e0e981b0725204081c060304a8 (.node 0x1f1e0e98180525a1c3060060304a8 (.node 0x1f1e0e98180525204387c060304a8 (.node 0x1f1e0d20430602901081c060304a8 .nil .nil) .nil) (.node 0x1f1e0e981885e52043060060304a8 (.node 0x1f1e0e981865352043060081c04a8 .nil .nil) .nil)) (.node 0x1f1f2e981b0725204081c060304a8 (.node 0x1f1f2c180b87e52042901060304a8 (.node 0x1f1f2c180b072520429010cbc0603 .nil .nil) .nil) (.node 0x1f276c1805204306029010cbc0603 .nil .nil))) (.node 0x1f5e88000520430602901081c0603 (.node 0x1f276c180b072520429010cbc0603 (.node 0x1f276c1805a1c30602901060304a8 (.node 0x1f276c180520434e82901081c0603 .nil .nil) .nil) (.node 0x1f276e981b0725204081c060304a8 (.node 0x1f276e98152043060081c060304a8 .nil .nil) .nil)) (.node 0x1f5e8c18080525204387c29010603 (.node 0x1f5e8c1808052520434e82f03081c (.node 0x1f5e88000520434e82901081c0603 .nil .nil) .nil) (.node 0x1f5e8c180805252043cfc29010603 .nil .nil)))

def q6_127 : BinaryTree ℕ :=
  .node 0x1f9e1e981b0725204081c060304a8 (.node 0x1f5e8e981805252043060081c0603 (.node 0x1f5e8c180b07252042901081c0603 (.node 0x1f5e8c180885e520434e829010603 (.node 0x1f5e8c180885e5204306029010603 .nil .nil) .nil) (.node 0x1f5e8c5a88653520430602901081c (.node 0x1f5e8c5a880525204387c29010603 .nil .nil) .nil)) (.node 0x1f9e1e98180525a1c3060060304a8 (.node 0x1f9e1e98180525204387c060304a8 (.node 0x1f981805252043060081c060304a8 .nil .nil) .nil) (.node 0x1f9e1e981885e52043060060304a8 .nil .nil))) (.node 0x1fb85e98180525a1c3060060304a8 (.node 0x1fa7ec1805a1c30602901060304a8 (.node 0x1fa7ec180520430602901060304a8 (.node 0x1f9f3e981b0725204081c060304a8 .nil .nil) .nil) (.node 0x1fa7ec180b07252042901060304a8 .nil .nil)) (.node 0x1fb85e981d2563060081c060304a8 (.node 0x1fb85e981b0725204081c060304a8 (.node 0x1fb85e981885e52043060060304a8 .nil .nil) .nil) (.node 0x1fb9de98180525a1c3060060304a8 .nil .nil)))

def tier6 : BinaryTree ℕ := (.node 0x1c180b0725a1c39612901060304a8 (.node 0x1c18080525ebc5607306029010603 (.node 0x1c18080525204306229010cbc0603 (.node 0x1c0005204306029010cbc081c0603 (.node 0x1c5a88653520430602f03081c (.node 0x1c18086535a1c30602f0304a8 (.node 0x1c18080525a0434e829010603 q6_0 q6_1) (.node 0x1c180b0725204387c2f0304a8 q6_2 q6_3)) (.node 0x1e981885e520430600cbc0603 (.node 0x1da5ec1805a1c30602f0304a8 q6_4 q6_5) (.node 0x1e981c5a880525a1c30600603 q6_6 q6_7))) (.node 0x1c18080525204306029010cbc0703 (.node 0x1c18080005a1c3060290106030400 (.node 0x1c1808000520430602f03081c0400 q6_8 q6_9) (.node 0x1c1808040520434e82901081c0603 q6_10 q6_11)) (.node 0x1c1808052520430602f030c00081c (.node 0x1c1808052520430602f0308000400 q6_12 q6_13) (.node 0x1c1808052520430602f030cbc0800 q6_14 q6_15)))) (.node 0x1c1808052520c30602f03081c04a8 (.node 0x1c18080525204366330602f030cbc (.node 0x1c1808052520434e82901181c0603 (.node 0x1c1808052520434e02901081c0603 q6_16 q6_17) (.node 0x1c1808052520434e82f03081c0800 q6_18 q6_19)) (.node 0x1c180805252043c7c346029010603 (.node 0x1c18080525204387c306029010600 q6_20 q6_21) (.node 0x1c180805252043cfc34e830602f03 q6_22 q6_23))) (.node 0x1c18080525a1c30602f0304a80008 (.node 0x1c18080525a0434e82901060304a8 (.node 0x1c1808052560732602901081c04a8 q6_24 q6_25) (.node 0x1c18080525a1c30602901060305a8 q6_26 q6_27)) (.node 0x1c18080525a1c396130602f0304a8 (.node 0x1c18080525a1c30602f032da904a8 q6_28 q6_29) (.node 0x1c18080525a1c56ac30602f03081c q6_30 q6_31))))) (.node 0x1c180885e520430602901260304a8 (.node 0x1c1808653520430602f03081c0400 (.node 0x1c1808452520430602d01081c0603 (.node 0x1c18080527b05520434e82f03081c (.node 0x1c18080527264290110000cbc0603 q6_32 q6_33) (.node 0x1c1808053520434e82901081c0603 q6_34 q6_35)) (.node 0x1c1808653520430602800060304a8 (.node 0x1c1808603520434e82901081c04a8 q6_36 q6_37) (.node 0x1c18086535204306029010c1c04a8 q6_38 q6_39))) (.node 0x1c1808653706052042901081c04a8 (.node 0x1c180865352043cfc34e8290104a8 (.node 0x1c1808653520434e82f03081c04a8 q6_40 q6_41) (.node 0x1c18086535a1c3060290106030400 q6_42 q6_43)) (.node 0x1c1808852520430602f03080004a8 (.node 0x1c180881c5204306029010cbc0603 q6_44 q6_45) (.node 0x1c180885e52043060290106030408 q6_46 q6_47)))) (.node 0x1c180b060520429010800060304a8 (.node 0x1c180885e5a1c56ac306029010603 (.node 0x1c180885e520434e82f03081c04a8 (.node 0x1c180885e52043460306029010603 q6_48 q6_49) (.node 0x1c180885e520c30602901060304a8 q6_50 q6_51)) (.node 0x1c1808e5f520430602f03081c04a8 (.node 0x1c180885e84fa520434e829010603 q6_52 q6_53) (.node 0x1c180a9018052520430600cbc0603 q6_54 q6_55))) (.node 0x1c180b0725204290124a8081c0603 (.node 0x1c180b07252042901081c060304b8 (.node 0x1c180b060860352042901081c04a8 q6_56 q6_57) (.node 0x1c180b072520429010cbc06030002 q6_58 q6_59)) (.node 0x1c180b0725204387c2f03290104a8 (.node 0x1c180b0725204306029010ca80603 q6_60 q6_61) (.node 0x1c180b07256ac5204290108000603 q6_62 q6_63)))))) (.node 0x1d657c180865356ac30602901081c (.node 0x1c5a886535204306029010cbc081c (.node 0x1c3808052560730602901081c04a8 (.node 0x1c180b6735204387c2901060304a8 (.node 0x1c180b07280525a1c56ac29010603 (.node 0x1c180b07272645a1c2901060304a8 q6_64 q6_65) (.node 0x1c180b072a9015204081c060304a8 q6_66 q6_67)) (.node 0x1c180b973b072520429010cbc0603 (.node 0x1c180b87e520434e82901081c0603 q6_68 q6_69) (.node 0x1c1888052520434e82901081c0603 q6_70 q6_71))) (.node 0x1c5a88052520430602f03081c0400 (.node 0x1c5a8800052043060290108000603 (.node 0x1c58080525a1c30602901060304a8 q6_72 q6_73) (.node 0x1c5a88052520430602901081c0643 q6_74 q6_75)) (.node 0x1c5a880525a0430602901081c0603 (.node 0x1c5a88052520438602901081c0603 q6_76 q6_77) (.node 0x1c5a88603520430602901081c0603 q6_78 q6_79)))) (.node 0x1c9dec180885e520434e829010603 (.node 0x1c5a8c18086535204306029010cbc (.node 0x1c5a8885e86535204306029010603 (.node 0x1c5a886535a1c520430602901081c q6_80 q6_81) (.node 0x1c5a8b0728653805252042901081c q6_82 q6_83)) (.node 0x1c783c18080525a1c30602f0304a8 (.node 0x1c5a8c1d28653520430602901081c q6_84 q6_85) (.node 0x1c9808052520430602f03080004a8 q6_86 q6_87))) (.node 0x1d256c18056ac30602f03081c04a8 (.node 0x1d204c180881c30602901060304a8 (.node 0x1d204c18030602901081c060304a8 q6_88 q6_89) (.node 0x1d256c180520430602f03080004a8 q6_90 q6_91)) (.node 0x1d256c5a8520430602f03081c0603 (.node 0x1d256c1805ebc56ac306029010603 q6_92 q6_93) (.node 0x1d384c18080525a1c30602f0304a8 q6_94 q6_95))))) (.node 0x1e981885e7b0552043060060304a8 (.node 0x1e98180525204387c1000060304a8 (.node 0x1e9818000520430602f03081c04a8 (.node 0x1da5ec1805ebc30602901081c0603 (.node 0x1da5ec18052043060290106030400 q6_96 q6_97) (.node 0x1de5fc1805a1c30602901060304a8 q6_98 q6_99)) (.node 0x1e9818052520430600e03080004a8 (.node 0x1e981805252043060081c06030480 q6_100 q6_101) (.node 0x1e981805252043070081c060304a8 q6_102 q6_103))) (.node 0x1e981805272043060081c060304a8 (.node 0x1e98180525a1c3060060304a80100 (.node 0x1e981805256043060081c06030400 q6_104 q6_105) (.node 0x1e98180525a1c387c3060060304a8 q6_106 q6_107)) (.node 0x1e981885e52043060060304a80001 (.node 0x1e9818603800052043060081c04a8 q6_108 q6_109) (.node 0x1e981885e520430602da9060304a8 q6_110 q6_111)))) (.node 0x1e981c5a880525a1c3060081c0603 (.node 0x1e981b07280525204387c060304a8 (.node 0x1e981b07252040cbc081c060304a8 (.node 0x1e981a95380525a1c3060060304a8 q6_112 q6_113) (.node 0x1e981b0725204387c2901060304a8 q6_114 q6_115)) (.node 0x1e981c18080525ebc5a1c30600603 (.node 0x1e981b87eb0725204081c060304a8 q6_116 q6_117) (.node 0x1e981c180b07252040cbc081c0603 q6_118 q6_119))) (.node 0x1eda98052520434e82901081c0603 (.node 0x1e981d25656ac52043060081c0603 (.node 0x1e981c783b0725204081c060304a8 q6_120 q6_121) (.node 0x1e981da5e5a1c30602901060304a8 q6_122 q6_123)) (.node 0x1f1e0c5a8885e5204306029010603 (.node 0x1f1e08000520430602f03081c04a8 q6_124 q6_125) (.node 0x1f5e8c18080525a1c306029010603 q6_126 q6_127)))))))

def q7_0 : BinaryTree ℕ :=
  .node 0x1c1808052520430602800060304a8 (.node 0x1e981885e52043060060304a8 (.node 0x1c180885e520434e829010603 (.node 0x1c1808052520434e82f03081c (.node 0x1c1808052520430602f030cbc .nil .nil) (.node 0x1c18080525a1c30602f0304a8 .nil .nil)) (.node 0x1c5a88653520430602901081c (.node 0x1c180b072520429010cbc0603 .nil .nil) (.node 0x1e98180525a1c3060060304a8 .nil .nil))) (.node 0x1c1808000520430602f03081c04a8 (.node 0x1c000520430602901081c060304a8 (.node 0x1e981b0725204081c060304a8 .nil .nil) (.node 0x1c18080005204306029010cbc0603 .nil .nil)) (.node 0x1c18080005a1c30602901060304a8 (.node 0x1c1808000520434e82901081c0603 .nil .nil) .nil))) (.node 0x1c1808052520430602f030cbc081c (.node 0x1c1808052520430602f03080004a8 (.node 0x1c18080525204306029010c1c0603 (.node 0x1c1808052520430602901081c0600 .nil .nil) (.node 0x1c18080525204306029010ca80603 .nil .nil)) (.node 0x1c1808052520430602f030cbc04a8 (.node 0x1c1808052520430602f03081c0400 .nil .nil) (.node 0x1c1808052520430602f030cbc0603 .nil .nil))) (.node 0x1c1808052520434e829010cbc0603 (.node 0x1c1808052520434602901081c0603 (.node 0x1c1808052520430602f0329010cbc .nil .nil) (.node 0x1c1808052520434e8290108000603 .nil .nil)) (.node 0x1c1808052520434e82f03081c0603 (.node 0x1c1808052520434e82f03081c04a8 .nil .nil) .nil)))

def q7_1 : BinaryTree ℕ :=
  .node 0x1c18080525a1c34e8306029010603 (.node 0x1c180805256ac520430602f03081c (.node 0x1c18080525204387c34e829010603 (.node 0x1c1808052520438602901060304a8 (.node 0x1c1808052520434e830602f03081c .nil .nil) (.node 0x1c18080525204387c30602f0304a8 .nil .nil)) (.node 0x1c180805252043cfc34e829010603 (.node 0x1c180805252043cfc306029010603 .nil .nil) (.node 0x1c1808052560430602901081c0603 .nil .nil))) (.node 0x1c18080525a1c30602f03060304a8 (.node 0x1c18080525a1c3060290106030400 (.node 0x1c18080525a0430602901060304a8 .nil .nil) (.node 0x1c18080525a1c306029010cbc0603 .nil .nil)) (.node 0x1c18080525a1c30602f03290104a8 (.node 0x1c18080525a1c30602f03081c04a8 .nil .nil) .nil))) (.node 0x1c1808653520430602901081c0400 (.node 0x1c18080525ebc5204306029010603 (.node 0x1c18080525a1c520434e829010603 (.node 0x1c18080525a1c520430602f0304a8 .nil .nil) (.node 0x1c18080525a1c56ac306029010603 .nil .nil)) (.node 0x1c1808603520430602901081c04a8 (.node 0x1c18080525ebc5a1c306029010603 .nil .nil) (.node 0x1c1808653520430602901080004a8 .nil .nil))) (.node 0x1c1808653520434e82901081c04a8 (.node 0x1c18086535204306029010cbc0603 (.node 0x1c18086535204306029010cbc04a8 .nil .nil) (.node 0x1c1808653520430602f03081c04a8 .nil .nil)) (.node 0x1c18086535204387c3060290104a8 (.node 0x1c1808653520434e82901081c0603 .nil .nil) .nil)))

def q7_2 : BinaryTree ℕ :=
  .node 0x1c180885e865352043060290104a8 (.node 0x1c180885e520430602f03290104a8 (.node 0x1c1808852520430602901060304a8 (.node 0x1c18086535a1c52043060290104a8 (.node 0x1c18086535a1c30602901060304a8 .nil .nil) (.node 0x1c180881c520430602901060304a8 .nil .nil)) (.node 0x1c180885e5204306029010cbc0603 (.node 0x1c180885e52043060290106030400 .nil .nil) (.node 0x1c180885e520430602f03081c04a8 .nil .nil))) (.node 0x1c180885e56ac5204306029010603 (.node 0x1c180885e520434e82901081c0603 (.node 0x1c180885e520434e82901060304a8 .nil .nil) (.node 0x1c180885e520434e8306029010603 .nil .nil)) (.node 0x1c180885e8052520434e829010603 (.node 0x1c180885e5a1c30602901060304a8 .nil .nil) .nil))) (.node 0x1c180b072520430602f03081c04a8 (.node 0x1c180b072520429010cbc060304a8 (.node 0x1c180b072520429010800060304a8 (.node 0x1c180b06052042901081c060304a8 .nil .nil) (.node 0x1c180b07252042901081c06030400 .nil .nil)) (.node 0x1c180b07252042f032901081c04a8 (.node 0x1c180b072520429010cbc081c0603 .nil .nil) (.node 0x1c180b0725204306029010cbc0603 .nil .nil))) (.node 0x1c180b0725a1c30602901060304a8 (.node 0x1c180b0725204387c2901060304a8 (.node 0x1c180b072520434e82901081c0603 .nil .nil) (.node 0x1c180b07256ac52042901081c0603 .nil .nil)) (.node 0x1c180b0728052520429010cbc0603 (.node 0x1c180b0725a1c52042901060304a8 .nil .nil) .nil)))

def q7_3 : BinaryTree ℕ :=
  .node 0x1c5a886538052520430602901081c (.node 0x1c5a88052520430602f03081c04a8 (.node 0x1c5808052520430602901081c0603 (.node 0x1c180b87e520430602901060304a8 (.node 0x1c180b072885e52042901060304a8 .nil .nil) (.node 0x1c180b87eb07252042901060304a8 .nil .nil)) (.node 0x1c5a8805252043060290108000603 (.node 0x1c5a88000520430602901081c0603 .nil .nil) (.node 0x1c5a880525204306029010cbc0603 .nil .nil))) (.node 0x1c5a880525a1c5204306029010603 (.node 0x1c5a88052520434e82901081c0603 (.node 0x1c5a88052520430602f03081c0603 .nil .nil) (.node 0x1c5a880525204387c306029010603 .nil .nil)) (.node 0x1c5a88653520430602901081c0603 (.node 0x1c5a88653520430602901081c04a8 .nil .nil) .nil))) (.node 0x1d204c18030602901081c060304a8 (.node 0x1c5a8c1808653520430602901081c (.node 0x1c5a8b072805252042901081c0603 (.node 0x1c5a8885e80525204306029010603 .nil .nil) (.node 0x1c5a8c18080525a1c306029010603 .nil .nil)) (.node 0x1c5a8c180b07252042901081c0603 (.node 0x1c5a8c180885e5204306029010603 .nil .nil) .nil)) (.node 0x1d256c18056ac30602901081c0603 (.node 0x1d256c180520430602f03081c04a8 (.node 0x1d256c1805204306029010cbc0603 .nil .nil) (.node 0x1d256c180520434e82901081c0603 .nil .nil)) (.node 0x1d256c5a8520430602901081c0603 (.node 0x1d256c1805a1c30602901060304a8 .nil .nil) .nil)))

def q7_4 : BinaryTree ℕ :=
  .node 0x1e9818653805252043060081c04a8 (.node 0x1e9818052520434e82901081c0603 (.node 0x1e981805252043060081c06030400 (.node 0x1e981800052043060081c060304a8 (.node 0x1da5ec1805a1c30602901060304a8 .nil .nil) (.node 0x1e9818052520430600800060304a8 .nil .nil)) (.node 0x1e98180525204306029010cbc0603 (.node 0x1e9818052520430600cbc081c0603 .nil .nil) (.node 0x1e9818052520430602f03081c04a8 .nil .nil))) (.node 0x1e98180525a1c3060081c060304a8 (.node 0x1e98180525204387c3060060304a8 (.node 0x1e9818052520434e83060081c0603 .nil .nil) (.node 0x1e981805256ac52043060081c0603 .nil .nil)) (.node 0x1e98180525a1c52043060060304a8 (.node 0x1e98180525a1c30602901060304a8 .nil .nil) .nil))) (.node 0x1e981c180865352043060081c04a8 (.node 0x1e981b07252042901081c060304a8 (.node 0x1e981885e520430602901060304a8 (.node 0x1e981885e52043060081c060304a8 .nil .nil) (.node 0x1e981885e805252043060060304a8 .nil .nil)) (.node 0x1e981b07280525204081c060304a8 (.node 0x1e981b07252043060081c060304a8 .nil .nil) (.node 0x1e981c18080525a1c3060060304a8 .nil .nil))) (.node 0x1e981d25652043060081c060304a8 (.node 0x1e981c180b0725204081c060304a8 (.node 0x1e981c180885e52043060060304a8 .nil .nil) (.node 0x1e981c5a8805252043060081c0603 .nil .nil)) (.node 0x1c0008052520430602901081c060304a8 (.node 0x180005204400030602901081c060304a8 .nil .nil) .nil)))

def q7_5 : BinaryTree ℕ :=
  .node 0x1c1808040520430602901081c060304a8 (.node 0x1c1808000520434e830602901081c0603 (.node 0x1c18080005204306029010cbc081c0603 (.node 0x1c1808000520430602901081c060304a8 (.node 0x1c1808000520430602901081c06030400 .nil .nil) (.node 0x1c18080005204306029010cbc060304a8 .nil .nil)) (.node 0x1c1808000520430602f032901081c04a8 (.node 0x1c1808000520430602f03081c060304a8 .nil .nil) (.node 0x1c1808000520434e82901081c060304a8 .nil .nil))) (.node 0x1c18080005a1c520430602901060304a8 (.node 0x1c180800056ac520430602901081c0603 (.node 0x1c18080005204387c30602901060304a8 .nil .nil) (.node 0x1c18080005a1c30602901081c060304a8 .nil .nil)) (.node 0x1c1808010520430602901081c060304a8 (.node 0x1c1808002520430602901081c060304a8 .nil .nil) .nil))) (.node 0x1c18080525204306029010810060304a8 (.node 0x1c1808052520430602901080006030400 (.node 0x1c18080525204306020000800060304a8 (.node 0x1c1808052520430002901081c060304a8 .nil .nil) (.node 0x1c1808052520430602800081c060304a8 .nil .nil)) (.node 0x1c18080525204306029010804060304a8 (.node 0x1c18080525204306029010800060304a8 .nil .nil) (.node 0x1c18080525204306029010808060304a8 .nil .nil))) (.node 0x1c1808052520430602901081c06030408 (.node 0x1c1808052520430602901081c060004a8 (.node 0x1c1808052520430602901081c04000200 .nil .nil) (.node 0x1c1808052520430602901081c06030400 .nil .nil)) (.node 0x1c1808052520430602901081c06030480 (.node 0x1c1808052520430602901081c06030420 .nil .nil) .nil)))

def q7_6 : BinaryTree ℕ :=
  .node 0x1c18080525204306029010c1c06030400 (.node 0x1c1808052520430602901081c06ab0400 (.node 0x1c1808052520430602901081c06030600 (.node 0x1c1808052520430602901081c060304e8 (.node 0x1c1808052520430602901081c060304b8 .nil .nil) (.node 0x1c1808052520430602901081c060305a8 .nil .nil)) (.node 0x1c1808052520430602901081c064304a8 (.node 0x1c1808052520430602901081c061304a8 .nil .nil) (.node 0x1c1808052520430602901081c06a80603 .nil .nil))) (.node 0x1c1808052520430602901085c060304a8 (.node 0x1c1808052520430602901081e060304a8 (.node 0x1c1808052520430602901081c070304a8 .nil .nil) (.node 0x1c1808052520430602901083c060304a8 .nil .nil)) (.node 0x1c18080525204306029010a1c060304a8 (.node 0x1c1808052520430602901089c060304a8 .nil .nil) .nil))) (.node 0x1c18080525204306029010cbc06030002 (.node 0x1c18080525204306029010ca808000603 (.node 0x1c18080525204306029010c1c081c0603 (.node 0x1c18080525204306029010c1c060304a8 .nil .nil) (.node 0x1c18080525204306029010ca8060304a8 .nil .nil)) (.node 0x1c18080525204306029010cbc06030000 (.node 0x1c18080525204306029010ca8081c0603 .nil .nil) (.node 0x1c18080525204306029010cbc06030001 .nil .nil))) (.node 0x1c18080525204306029010cbc06030020 (.node 0x1c18080525204306029010cbc06030008 (.node 0x1c18080525204306029010cbc06030004 .nil .nil) (.node 0x1c18080525204306029010cbc06030010 .nil .nil)) (.node 0x1c18080525204306029010cbc06030080 (.node 0x1c18080525204306029010cbc06030040 .nil .nil) .nil)))

def q7_7 : BinaryTree ℕ :=
  .node 0x1c18080525204306029012603081c04a8 (.node 0x1c18080525204306029010ebf0cbc0603 (.node 0x1c18080525204306029010cbc08000603 (.node 0x1c18080525204306029010cbc06030400 (.node 0x1c18080525204306029010cbc06030200 .nil .nil) (.node 0x1c18080525204306029010cbc06ab0603 .nil .nil)) (.node 0x1c18080525204306029010e03081c04a8 (.node 0x1c18080525204306029010e03080004a8 .nil .nil) (.node 0x1c18080525204306029010e1f0cbc0603 .nil .nil))) (.node 0x1c1808052520430602901181c060304a8 (.node 0x1c180805252043060290114a8081c0603 (.node 0x1c180805252043060290110000cbc0603 .nil .nil) (.node 0x1c18080525204306029011603081c04a8 .nil .nil)) (.node 0x1c180805252043060290124a8081c0603 (.node 0x1c180805252043060290120000cbc0603 .nil .nil) .nil))) (.node 0x1c1808052520430602b01081c060304a8 (.node 0x1c180805252043060291d0800060304a8 (.node 0x1c1808052520430602901281c060304a8 (.node 0x1c18080525204306029012800060304a8 .nil .nil) (.node 0x1c1808052520430602903081c060304a8 .nil .nil)) (.node 0x1c1808052520430602981081c060304a8 (.node 0x1c180805252043060291d29010cbc0603 .nil .nil) .nil)) (.node 0x1c1808052520430602dbd29010cbc0603 (.node 0x1c1808052520430602d01081c060304a8 (.node 0x1c1808052520430602d01081c06030400 .nil .nil) (.node 0x1c1808052520430602da929010cbc0603 .nil .nil)) (.node 0x1c1808052520430602f03081c04a80000 (.node 0x1c1808052520430602f030800060304a8 .nil .nil) .nil)))

def q7_8 : BinaryTree ℕ :=
  .node 0x1c1808052520430602f030cbc081c04a8 (.node 0x1c1808052520430602f03081c04a80100 (.node 0x1c1808052520430602f03081c04a80010 (.node 0x1c1808052520430602f03081c04a80004 (.node 0x1c1808052520430602f03081c04a80002 .nil .nil) (.node 0x1c1808052520430602f03081c04a80008 .nil .nil)) (.node 0x1c1808052520430602f03081c04a80040 (.node 0x1c1808052520430602f03081c04a80020 .nil .nil) (.node 0x1c1808052520430602f03081c04a80080 .nil .nil))) (.node 0x1c1808052520430602f03081c06ab04a8 (.node 0x1c1808052520430602f03081c04a80400 (.node 0x1c1808052520430602f03081c04a80200 .nil .nil) (.node 0x1c1808052520430602f03081c06030400 .nil .nil)) (.node 0x1c1808052520430602f030cbc060304a8 (.node 0x1c1808052520430602f03081c080004a8 .nil .nil) .nil))) (.node 0x1c1808052520430602f0329010cbc0603 (.node 0x1c1808052520430602f032000081c04a8 (.node 0x1c1808052520430602f030e1f081c04a8 (.node 0x1c1808052520430602f030cbc081c0603 .nil .nil) (.node 0x1c1808052520430602f031000081c04a8 .nil .nil)) (.node 0x1c1808052520430602f032901081c0400 (.node 0x1c1808052520430602f032901080004a8 .nil .nil) (.node 0x1c1808052520430602f0329010cbc04a8 .nil .nil))) (.node 0x1c1808052520430602f1f2f03081c04a8 (.node 0x1c1808052520430602f03291d081c04a8 (.node 0x1c1808052520430602f0329010cbc081c .nil .nil) (.node 0x1c1808052520430602f032da9081c04a8 .nil .nil)) (.node 0x1c1808052520430622901081c060304a8 (.node 0x1c1808052520430602fab2f03081c04a8 .nil .nil) .nil)))

def q7_9 : BinaryTree ℕ :=
  .node 0x1c1808052520434e82901081c06030040 (.node 0x1c1808052520434e82901081c06030000 (.node 0x1c1808052520434602901081c06030400 (.node 0x1c1808052520430e02901081c060304a8 (.node 0x1c1808052520430702901081c060304a8 .nil .nil) (.node 0x1c1808052520432602901081c060304a8 .nil .nil)) (.node 0x1c18080525204346030602901081c0603 (.node 0x1c1808052520434602901081c060304a8 .nil .nil) (.node 0x1c1808052520434e829010800060304a8 .nil .nil))) (.node 0x1c1808052520434e82901081c06030008 (.node 0x1c1808052520434e82901081c06030002 (.node 0x1c1808052520434e82901081c06030001 .nil .nil) (.node 0x1c1808052520434e82901081c06030004 .nil .nil)) (.node 0x1c1808052520434e82901081c06030020 (.node 0x1c1808052520434e82901081c06030010 .nil .nil) .nil))) (.node 0x1c1808052520434e829010cbc081c0603 (.node 0x1c1808052520434e82901081c06030400 (.node 0x1c1808052520434e82901081c06030100 (.node 0x1c1808052520434e82901081c06030080 .nil .nil) (.node 0x1c1808052520434e82901081c06030200 .nil .nil)) (.node 0x1c1808052520434e82901081c08000603 (.node 0x1c1808052520434e82901081c06ab0603 .nil .nil) (.node 0x1c1808052520434e829010cbc060304a8 .nil .nil))) (.node 0x1c1808052520434e8291d2901081c0603 (.node 0x1c1808052520434e829011000081c0603 (.node 0x1c1808052520434e829010e1f081c0603 .nil .nil) (.node 0x1c1808052520434e829012000081c0603 .nil .nil)) (.node 0x1c1808052520434e82f03081c060304a8 (.node 0x1c1808052520434e82da92901081c0603 .nil .nil) .nil)))

def q7_10 : BinaryTree ℕ :=
  .node 0x1c18080525204387c29011000060304a8 (.node 0x1c180805252043663306029010cbc0603 (.node 0x1c1808052520434e830602f03081c04a8 (.node 0x1c1808052520434e83060290108000603 (.node 0x1c1808052520434e82f032901081c0603 .nil .nil) (.node 0x1c1808052520434e8306029010cbc0603 .nil .nil)) (.node 0x1c1808052520434e830602f032901081c (.node 0x1c1808052520434e830602f03081c0603 .nil .nil) (.node 0x1c18080525204366330602901081c0400 .nil .nil))) (.node 0x1c18080525204386029010800060304a8 (.node 0x1c18080525204366334e82901081c0603 (.node 0x1c18080525204366330602f03081c04a8 .nil .nil) (.node 0x1c1808052520436eb34e82901081c0603 .nil .nil)) (.node 0x1c18080525204386030602901060304a8 (.node 0x1c1808052520438602901081c060304a8 .nil .nil) .nil))) (.node 0x1c18080525204387c34e82901081c0603 (.node 0x1c18080525204387c30602f03060304a8 (.node 0x1c18080525204387c3060290106030400 (.node 0x1c18080525204387c30602800060304a8 .nil .nil) (.node 0x1c18080525204387c306029010cbc0603 .nil .nil)) (.node 0x1c18080525204387c30602f03290104a8 (.node 0x1c18080525204387c30602f03081c04a8 .nil .nil) (.node 0x1c18080525204387c34e82901060304a8 .nil .nil))) (.node 0x1c1808052520439612000081c060304a8 (.node 0x1c18080525204387c36632901060304a8 (.node 0x1c18080525204387c34e8306029010603 .nil .nil) (.node 0x1c1808052520439013060081c060304a8 .nil .nil)) (.node 0x1c18080525204396130602f03081c04a8 (.node 0x1c180805252043961306029010cbc0603 .nil .nil) .nil)))

def q7_11 : BinaryTree ℕ :=
  .node 0x1c18080525204460330602901081c04a8 (.node 0x1c180805252043cfc387c306029010603 (.node 0x1c180805252043cfc306029010cbc0603 (.node 0x1c180805252043cfc30602901060304a8 (.node 0x1c180805252043961387c2901060304a8 .nil .nil) (.node 0x1c180805252043cfc30602901081c0603 .nil .nil)) (.node 0x1c180805252043cfc34e82901081c0603 (.node 0x1c180805252043cfc34e82901060304a8 .nil .nil) (.node 0x1c180805252043cfc34e8306029010603 .nil .nil))) (.node 0x1c18080525204400030602f03081c04a8 (.node 0x1c180805252043f6330602f03081c04a8 (.node 0x1c180805252043de934e82901081c0603 .nil .nil) (.node 0x1c180805252044000306029010cbc0603 .nil .nil)) (.node 0x1c1808052520444a830602901081c0603 (.node 0x1c18080525204400034e82901081c0603 .nil .nil) .nil))) (.node 0x1c1808052560730602901081c04a80200 (.node 0x1c1808052560430602901081c06030400 (.node 0x1c1808052520c30602901081c060304a8 (.node 0x1c18080525204481c30602901060304a8 .nil .nil) (.node 0x1c1808052521430602901081c060304a8 .nil .nil)) (.node 0x1c18080525604520430602901081c0603 (.node 0x1c1808052560430602901081c060304a8 .nil .nil) .nil)) (.node 0x1c180805256ac52043060290108000603 (.node 0x1c18080525607520430602f03081c04a8 (.node 0x1c180805256075204306029010cbc0603 .nil .nil) (.node 0x1c18080525607520434e82901081c0603 .nil .nil)) (.node 0x1c180805256ac5204306029010cbc0603 (.node 0x1c180805256ac520430602901081c0600 .nil .nil) .nil)))

def q7_12 : BinaryTree ℕ :=
  .node 0x1c18080525a1c30602901060304a80020 (.node 0x1c18080525a04520430602901060304a8 (.node 0x1c180805256ac5204387c306029010603 (.node 0x1c180805256ac520430602f032901081c (.node 0x1c180805256ac520430602f03081c0603 .nil .nil) (.node 0x1c180805256ac520434e82901081c0603 .nil .nil)) (.node 0x1c18080525a04306029010800060304a8 (.node 0x1c180805256ac560730602901081c0603 .nil .nil) (.node 0x1c18080525a0430602901081c060304a8 .nil .nil))) (.node 0x1c18080525a1c30602901060304a80004 (.node 0x1c18080525a1c30602901060304a80001 (.node 0x1c18080525a1c30602901060304a80000 .nil .nil) (.node 0x1c18080525a1c30602901060304a80002 .nil .nil)) (.node 0x1c18080525a1c30602901060304a80010 (.node 0x1c18080525a1c30602901060304a80008 .nil .nil) .nil))) (.node 0x1c18080525a1c30602901081c06030400 (.node 0x1c18080525a1c30602901060304a80200 (.node 0x1c18080525a1c30602901060304a80080 (.node 0x1c18080525a1c30602901060304a80040 .nil .nil) (.node 0x1c18080525a1c30602901060304a80100 .nil .nil)) (.node 0x1c18080525a1c3060290106ab060304a8 (.node 0x1c18080525a1c30602901060304a80400 .nil .nil) (.node 0x1c18080525a1c306029010800060304a8 .nil .nil))) (.node 0x1c18080525a1c306029011000060304a8 (.node 0x1c18080525a1c306029010cbc081c0603 (.node 0x1c18080525a1c306029010cbc060304a8 .nil .nil) (.node 0x1c18080525a1c306029010e1f060304a8 .nil .nil)) (.node 0x1c18080525a1c3060291d2901060304a8 (.node 0x1c18080525a1c306029012000060304a8 .nil .nil) .nil)))

def q7_13 : BinaryTree ℕ :=
  .node 0x1c18080525a1c520434e82901060304a8 (.node 0x1c18080525a1c396130602901060304a8 (.node 0x1c18080525a1c34e830602901060304a8 (.node 0x1c18080525a1c30602f032901060304a8 (.node 0x1c18080525a1c30602f03081c060304a8 .nil .nil) (.node 0x1c18080525a1c30602f032901081c04a8 .nil .nil)) (.node 0x1c18080525a1c366330602901060304a8 (.node 0x1c18080525a1c34e830602901081c0603 .nil .nil) (.node 0x1c18080525a1c387c30602901060304a8 .nil .nil))) (.node 0x1c18080525a1c520430602f03060304a8 (.node 0x1c18080525a1c52043060290106030400 (.node 0x1c18080525a1c400030602901060304a8 .nil .nil) (.node 0x1c18080525a1c5204306029010cbc0603 .nil .nil)) (.node 0x1c18080525a1c520430602f03290104a8 (.node 0x1c18080525a1c520430602f03081c04a8 .nil .nil) .nil))) (.node 0x1c18080525ebc520430602901060304a8 (.node 0x1c18080525a1c56ac30602901060304a8 (.node 0x1c18080525a1c520434e8306029010603 (.node 0x1c18080525a1c520434e82901081c0603 .nil .nil) (.node 0x1c18080525a1c560730602901060304a8 .nil .nil)) (.node 0x1c18080525a1c56ac5204306029010603 (.node 0x1c18080525a1c56ac30602901081c0603 .nil .nil) (.node 0x1c18080525e1f5a1c30602901060304a8 .nil .nil))) (.node 0x1c18080525ebc5a1c30602901060304a8 (.node 0x1c18080525ebc5204306029010cbc0603 (.node 0x1c18080525ebc520430602901081c0603 .nil .nil) (.node 0x1c18080525ebc56ac5204306029010603 .nil .nil)) (.node 0x1c18080525ebc5a1c5204306029010603 (.node 0x1c18080525ebc5a1c30602901081c0603 .nil .nil) .nil)))

def q7_14 : BinaryTree ℕ :=
  .node 0x1c18080527b05520434e82901081c0603 (.node 0x1c180805276ec520430602901081c0603 (.node 0x1c180805272645204306029010cbc0603 (.node 0x1c1808052720430602901081c060304a8 (.node 0x1c1808052706052042901081c060304a8 .nil .nil) (.node 0x1c1808052726429011000081c060304a8 .nil .nil)) (.node 0x1c18080527264520434e82901081c0603 (.node 0x1c18080527264520430602f03081c04a8 .nil .nil) (.node 0x1c180805272645a1c30602901060304a8 .nil .nil))) (.node 0x1c18080527b05520430600800060304a8 (.node 0x1c18080527a7c520430602901060304a8 (.node 0x1c180805276ec520434e82901081c0603 .nil .nil) (.node 0x1c18080527a7c5a1c30602901060304a8 .nil .nil)) (.node 0x1c18080527b05520430602f03081c04a8 (.node 0x1c18080527b055204306029010cbc0603 .nil .nil) .nil))) (.node 0x1c180805280005a1c30602901060304a8 (.node 0x1c18080527f07520430602f03081c04a8 (.node 0x1c18080527b055a1c30602901060304a8 (.node 0x1c18080527b0556ac30602901081c0603 .nil .nil) (.node 0x1c18080527b1d5a1c30602901060304a8 .nil .nil)) (.node 0x1c18080528000520430602f03081c04a8 (.node 0x1c180805280005204306029010cbc0603 .nil .nil) (.node 0x1c18080528000520434e82901081c0603 .nil .nil))) (.node 0x1c1808072520430602901081c060304a8 (.node 0x1c1808056520430602901081c060304a8 (.node 0x1c1808053520430602901081c060304a8 .nil .nil) (.node 0x1c180805a520430602901081c060304a8 .nil .nil)) (.node 0x1c1808452520430602901081c06030400 (.node 0x1c1808252520430602901081c060304a8 .nil .nil) .nil)))

def q7_15 : BinaryTree ℕ :=
  .node 0x1c1808653520430602901081c04a80008 (.node 0x1c18086038000520430602901081c04a8 (.node 0x1c18084fa8052520430602f03081c04a8 (.node 0x1c18084a88052520430602901081c0603 (.node 0x1c18084a88000520430602901081c0603 .nil .nil) (.node 0x1c18084fa80525204306029010cbc0603 .nil .nil)) (.node 0x1c18084fa80525a1c30602901060304a8 (.node 0x1c18084fa8052520434e82901081c0603 .nil .nil) (.node 0x1c1808603520430602901081c060304a8 .nil .nil))) (.node 0x1c1808653520430602901081c04a80001 (.node 0x1c18086535204306029010800060304a8 (.node 0x1c18086038052520430602901081c04a8 .nil .nil) (.node 0x1c1808653520430602901081c04a80000 .nil .nil)) (.node 0x1c1808653520430602901081c04a80004 (.node 0x1c1808653520430602901081c04a80002 .nil .nil) .nil))) (.node 0x1c1808653520430602901081c04a80400 (.node 0x1c1808653520430602901081c04a80080 (.node 0x1c1808653520430602901081c04a80020 (.node 0x1c1808653520430602901081c04a80010 .nil .nil) (.node 0x1c1808653520430602901081c04a80040 .nil .nil)) (.node 0x1c1808653520430602901081c04a80200 (.node 0x1c1808653520430602901081c04a80100 .nil .nil) .nil)) (.node 0x1c18086535204306029010cbc060304a8 (.node 0x1c1808653520430602901081c06ab04a8 (.node 0x1c1808653520430602901081c06030400 .nil .nil) (.node 0x1c1808653520430602901081c080004a8 .nil .nil)) (.node 0x1c18086535204306029010cbc081c0603 (.node 0x1c18086535204306029010cbc081c04a8 .nil .nil) .nil)))

def q7_16 : BinaryTree ℕ :=
  .node 0x1c18086535607520430602901081c04a8 (.node 0x1c1808653520434e830602901081c04a8 (.node 0x1c1808653520430602da92901081c04a8 (.node 0x1c18086535204306029012000081c04a8 (.node 0x1c18086535204306029011000081c04a8 .nil .nil) (.node 0x1c180865352043060291d2901081c04a8 .nil .nil)) (.node 0x1c1808653520430602f032901081c04a8 (.node 0x1c1808653520430602f03081c060304a8 .nil .nil) (.node 0x1c1808653520434e82901081c060304a8 .nil .nil))) (.node 0x1c18086535204387c30602901081c04a8 (.node 0x1c18086535204366330602901081c04a8 (.node 0x1c1808653520434e830602901081c0603 .nil .nil) (.node 0x1c18086535204387c30602901060304a8 .nil .nil)) (.node 0x1c18086535204400030602901081c04a8 (.node 0x1c18086535204396130602901081c04a8 .nil .nil) .nil))) (.node 0x1c18086538000520430602901081c04a8 (.node 0x1c18086535a1c520430602901060304a8 (.node 0x1c180865356ac520430602901081c0603 (.node 0x1c180865356ac520430602901081c04a8 .nil .nil) (.node 0x1c18086535a1c30602901081c060304a8 .nil .nil)) (.node 0x1c18086537264520430602901081c04a8 (.node 0x1c18086535a1c520430602901081c04a8 .nil .nil) (.node 0x1c18086537b05520430602901081c04a8 .nil .nil))) (.node 0x1c180865380525204306029010cbc0603 (.node 0x1c18086538052520430602901081c0400 (.node 0x1c18086538052520430602901080004a8 .nil .nil) (.node 0x1c180865380525204306029010cbc04a8 .nil .nil)) (.node 0x1c18086538052520434e82901081c04a8 (.node 0x1c18086538052520430602f03081c04a8 .nil .nil) .nil)))

def q7_17 : BinaryTree ℕ :=
  .node 0x1c180885e520430602901060304a80002 (.node 0x1c180881c8000520430602901060304a8 (.node 0x1c180865380525a1c52043060290104a8 (.node 0x1c1808653805256ac520430602901081c (.node 0x1c180865380525204387c3060290104a8 .nil .nil) (.node 0x1c180865380525a1c30602901060304a8 .nil .nil)) (.node 0x1c18086fb8653520430602901081c04a8 (.node 0x1c180865384fa520430602901081c04a8 .nil .nil) (.node 0x1c180881c520430602901081c060304a8 .nil .nil))) (.node 0x1c18088528052520430602901060304a8 (.node 0x1c18088525204306029010800060304a8 (.node 0x1c180881c8052520430602901060304a8 .nil .nil) (.node 0x1c1808852520430602901081c060304a8 .nil .nil)) (.node 0x1c180885e520430602901060304a80001 (.node 0x1c180885e520430602901060304a80000 .nil .nil) .nil))) (.node 0x1c180885e520430602901060304a80200 (.node 0x1c180885e520430602901060304a80020 (.node 0x1c180885e520430602901060304a80008 (.node 0x1c180885e520430602901060304a80004 .nil .nil) (.node 0x1c180885e520430602901060304a80010 .nil .nil)) (.node 0x1c180885e520430602901060304a80080 (.node 0x1c180885e520430602901060304a80040 .nil .nil) (.node 0x1c180885e520430602901060304a80100 .nil .nil))) (.node 0x1c180885e520430602901081c06030400 (.node 0x1c180885e52043060290106ab060304a8 (.node 0x1c180885e520430602901060304a80400 .nil .nil) (.node 0x1c180885e5204306029010800060304a8 .nil .nil)) (.node 0x1c180885e5204306029010cbc081c0603 (.node 0x1c180885e5204306029010cbc060304a8 .nil .nil) .nil)))

def q7_18 : BinaryTree ℕ :=
  .node 0x1c180885e5607520430602901060304a8 (.node 0x1c180885e520434e82901081c060304a8 (.node 0x1c180885e520430602da92901060304a8 (.node 0x1c180885e5204306029012000060304a8 (.node 0x1c180885e5204306029011000060304a8 .nil .nil) (.node 0x1c180885e52043060291d2901060304a8 .nil .nil)) (.node 0x1c180885e520430602f032901060304a8 (.node 0x1c180885e520430602f03081c060304a8 .nil .nil) (.node 0x1c180885e520430602f032901081c04a8 .nil .nil))) (.node 0x1c180885e5204387c30602901060304a8 (.node 0x1c180885e520434e830602901081c0603 (.node 0x1c180885e520434e830602901060304a8 .nil .nil) (.node 0x1c180885e5204366330602901060304a8 .nil .nil)) (.node 0x1c180885e5204400030602901060304a8 (.node 0x1c180885e5204396130602901060304a8 .nil .nil) .nil))) (.node 0x1c180885e805252043060290106030400 (.node 0x1c180885e5a1c520430602901060304a8 (.node 0x1c180885e56ac520430602901081c0603 (.node 0x1c180885e56ac520430602901060304a8 .nil .nil) (.node 0x1c180885e5a1c30602901081c060304a8 .nil .nil)) (.node 0x1c180885e7b05520430602901060304a8 (.node 0x1c180885e7264520430602901060304a8 .nil .nil) (.node 0x1c180885e8000520430602901060304a8 .nil .nil))) (.node 0x1c180885e8052520434e82901060304a8 (.node 0x1c180885e8052520430602f03081c04a8 (.node 0x1c180885e80525204306029010cbc0603 .nil .nil) (.node 0x1c180885e8052520430602f03290104a8 .nil .nil)) (.node 0x1c180885e8052520434e8306029010603 (.node 0x1c180885e8052520434e82901081c0603 .nil .nil) .nil)))

def q7_19 : BinaryTree ℕ :=
  .node 0x1c180a901805252043060081c060304a8 (.node 0x1c1808cfe885e520430602901060304a8 (.node 0x1c180885e8653520430602901081c04a8 (.node 0x1c180885e84fa520430602901060304a8 (.node 0x1c180885e80525a1c30602901060304a8 .nil .nil) (.node 0x1c180885e8653520430602901060304a8 .nil .nil)) (.node 0x1c1808cfe8052520430602901060304a8 (.node 0x1c180885e8653805252043060290104a8 .nil .nil) (.node 0x1c1808cfe80525204306029010cbc0603 .nil .nil))) (.node 0x1c1809052520430602901081c060304a8 (.node 0x1c1808e5f8653520430602901081c04a8 (.node 0x1c1808e5f520430602901081c060304a8 .nil .nil) (.node 0x1c1808e5f885e520430602901060304a8 .nil .nil)) (.node 0x1c180a901800052043060081c060304a8 (.node 0x1c180a052520430602901081c060304a8 .nil .nil) .nil))) (.node 0x1c180a95f885e520430602901060304a8 (.node 0x1c180a95380525a1c30602901060304a8 (.node 0x1c180a9538052520430602f03081c04a8 (.node 0x1c180a95380525204306029010cbc0603 .nil .nil) (.node 0x1c180a9538052520434e82901081c0603 .nil .nil)) (.node 0x1c180a953885e520430602901060304a8 (.node 0x1c180a9538653520430602901081c04a8 .nil .nil) .nil)) (.node 0x1c180b060520430602901081c060304a8 (.node 0x1c180af538052520430602f03081c04a8 (.node 0x1c180af538052520430602901081c04a8 .nil .nil) (.node 0x1c180af538653520430602901081c04a8 .nil .nil)) (.node 0x1c180b060805252042901081c060304a8 (.node 0x1c180b060800052042901081c060304a8 .nil .nil) .nil)))

def q7_20 : BinaryTree ℕ :=
  .node 0x1c180b072520429010e1f081c060304a8 (.node 0x1c180b07252042901081c060304a80080 (.node 0x1c180b07252042901081c060304a80008 (.node 0x1c180b07252042901081c060304a80002 (.node 0x1c180b07252042901081c060304a80001 .nil .nil) (.node 0x1c180b07252042901081c060304a80004 .nil .nil)) (.node 0x1c180b07252042901081c060304a80020 (.node 0x1c180b07252042901081c060304a80010 .nil .nil) (.node 0x1c180b07252042901081c060304a80040 .nil .nil))) (.node 0x1c180b07252042901081c06ab060304a8 (.node 0x1c180b07252042901081c060304a80200 (.node 0x1c180b07252042901081c060304a80100 .nil .nil) (.node 0x1c180b07252042901081c060304a80400 .nil .nil)) (.node 0x1c180b072520429010cbc081c060304a8 (.node 0x1c180b07252042901081c0800060304a8 .nil .nil) .nil))) (.node 0x1c180b0725204306029010cbc060304a8 (.node 0x1c180b07252042da92901081c060304a8 (.node 0x1c180b072520429012000081c060304a8 (.node 0x1c180b072520429011000081c060304a8 .nil .nil) (.node 0x1c180b0725204291d2901081c060304a8 .nil .nil)) (.node 0x1c180b0725204306029010800060304a8 (.node 0x1c180b07252042f032901081c060304a8 .nil .nil) (.node 0x1c180b072520430602901081c06030400 .nil .nil))) (.node 0x1c180b072520434e82901081c060304a8 (.node 0x1c180b072520430602f03081c060304a8 (.node 0x1c180b0725204306029010cbc081c0603 .nil .nil) (.node 0x1c180b072520430602f032901081c04a8 .nil .nil)) (.node 0x1c180b072520436632901081c060304a8 (.node 0x1c180b072520434e830602901081c0603 .nil .nil) .nil)))

def q7_21 : BinaryTree ℕ :=
  .node 0x1c180b0728052520429010cbc060304a8 (.node 0x1c180b0725a1c52042901081c060304a8 (.node 0x1c180b072560752042901081c060304a8 (.node 0x1c180b072520439612901081c060304a8 (.node 0x1c180b0725204387c30602901060304a8 .nil .nil) (.node 0x1c180b072520440002901081c060304a8 .nil .nil)) (.node 0x1c180b07256ac520430602901081c0603 (.node 0x1c180b07256ac52042901081c060304a8 .nil .nil) (.node 0x1c180b0725a1c30602901081c060304a8 .nil .nil))) (.node 0x1c180b072800052042901081c060304a8 (.node 0x1c180b072726452042901081c060304a8 (.node 0x1c180b0725a1c520430602901060304a8 .nil .nil) (.node 0x1c180b0727b0552042901081c060304a8 .nil .nil)) (.node 0x1c180b072805252042901081c06030400 (.node 0x1c180b0728052520429010800060304a8 .nil .nil) .nil))) (.node 0x1c180b07280525a1c30602901060304a8 (.node 0x1c180b0728052520430602f03081c04a8 (.node 0x1c180b072805252042f032901081c04a8 (.node 0x1c180b0728052520429010cbc081c0603 .nil .nil) (.node 0x1c180b07280525204306029010cbc0603 .nil .nil)) (.node 0x1c180b07280525204387c2901060304a8 (.node 0x1c180b0728052520434e82901081c0603 .nil .nil) (.node 0x1c180b072805256ac52042901081c0603 .nil .nil))) (.node 0x1c180b0728653520430602901081c04a8 (.node 0x1c180b07284fa52042901081c060304a8 (.node 0x1c180b07280525a1c52042901060304a8 .nil .nil) (.node 0x1c180b072865352042901081c060304a8 .nil .nil)) (.node 0x1c180b072885e52042901081c060304a8 (.node 0x1c180b0728653805252042901081c04a8 .nil .nil) .nil)))

def q7_22 : BinaryTree ℕ :=
  .node 0x1c180b87eb072805252042901060304a8 (.node 0x1c180b673b07252042901081c060304a8 (.node 0x1c180b4fa8052520434e82901081c0603 (.node 0x1c180b072a95352042901081c060304a8 (.node 0x1c180b072885e805252042901060304a8 .nil .nil) (.node 0x1c180b4fa805252042901081c060304a8 .nil .nil)) (.node 0x1c180b673520430602901081c060304a8 (.node 0x1c180b4fab07252042901081c060304a8 .nil .nil) (.node 0x1c180b6738653520430602901081c04a8 .nil .nil))) (.node 0x1c180b87e885e520430602901060304a8 (.node 0x1c180b87e5204387c30602901060304a8 (.node 0x1c180b87e520430602901081c060304a8 .nil .nil) (.node 0x1c180b87e8052520430602901060304a8 .nil .nil)) (.node 0x1c180b87eb072520430602901060304a8 (.node 0x1c180b87eb07252042901081c060304a8 .nil .nil) .nil))) (.node 0x1c1d2c18080525204306029010cbc0603 (.node 0x1c1818052520430602901081c060304a8 (.node 0x1c180c000520430602901081c060304a8 (.node 0x1c180b973b07252042901081c060304a8 .nil .nil) (.node 0x1c180c052520430602901081c060304a8 .nil .nil)) (.node 0x1c1a08052520430602901081c060304a8 (.node 0x1c1888052520430602901081c060304a8 .nil .nil) (.node 0x1c1d28000520430602901081c060304a8 .nil .nil))) (.node 0x1c1d2c1808653520430602901081c04a8 (.node 0x1c1d2c1808052520434e82901081c0603 (.node 0x1c1d2c1808052520430602f03081c04a8 .nil .nil) (.node 0x1c1d2c18080525a1c30602901060304a8 .nil .nil)) (.node 0x1c1d2c180b07252042901081c060304a8 (.node 0x1c1d2c180885e520430602901060304a8 .nil .nil) .nil)))

def q7_23 : BinaryTree ℕ :=
  .node 0x1c5a88052520430602901081c06030100 (.node 0x1c5a88052520430602901081c06030002 (.node 0x1c5a88000520430602901081c060304a8 (.node 0x1c5808052520430602901081c060304a8 (.node 0x1c5808052520430602901081c06030400 .nil .nil) (.node 0x1c580c1808052520430602901081c0603 .nil .nil)) (.node 0x1c5a88052520430602901081c06030000 (.node 0x1c5a880525204306029010800060304a8 .nil .nil) (.node 0x1c5a88052520430602901081c06030001 .nil .nil))) (.node 0x1c5a88052520430602901081c06030020 (.node 0x1c5a88052520430602901081c06030008 (.node 0x1c5a88052520430602901081c06030004 .nil .nil) (.node 0x1c5a88052520430602901081c06030010 .nil .nil)) (.node 0x1c5a88052520430602901081c06030080 (.node 0x1c5a88052520430602901081c06030040 .nil .nil) .nil))) (.node 0x1c5a880525204306029010e1f081c0603 (.node 0x1c5a88052520430602901081c08000603 (.node 0x1c5a88052520430602901081c06030400 (.node 0x1c5a88052520430602901081c06030200 .nil .nil) (.node 0x1c5a88052520430602901081c06ab0603 .nil .nil)) (.node 0x1c5a880525204306029010cbc081c0603 (.node 0x1c5a880525204306029010cbc060304a8 .nil .nil) .nil)) (.node 0x1c5a88052520430602da92901081c0603 (.node 0x1c5a880525204306029012000081c0603 (.node 0x1c5a880525204306029011000081c0603 .nil .nil) (.node 0x1c5a8805252043060291d2901081c0603 .nil .nil)) (.node 0x1c5a88052520430602f032901081c04a8 (.node 0x1c5a88052520430602f03081c060304a8 .nil .nil) .nil)))

def q7_24 : BinaryTree ℕ :=
  .node 0x1c5a884fa8052520430602901081c0603 (.node 0x1c5a880525607520430602901081c0603 (.node 0x1c5a880525204387c30602901060304a8 (.node 0x1c5a88052520434e830602901081c0603 (.node 0x1c5a88052520434e82901081c060304a8 .nil .nil) (.node 0x1c5a880525204366330602901081c0603 .nil .nil)) (.node 0x1c5a880525204396130602901081c0603 (.node 0x1c5a880525204387c30602901081c0603 .nil .nil) (.node 0x1c5a880525204400030602901081c0603 .nil .nil))) (.node 0x1c5a880527264520430602901081c0603 (.node 0x1c5a880525a1c520430602901060304a8 (.node 0x1c5a8805256ac520430602901081c0603 .nil .nil) (.node 0x1c5a880525a1c520430602901081c0603 .nil .nil)) (.node 0x1c5a880528000520430602901081c0603 (.node 0x1c5a880527b05520430602901081c0603 .nil .nil) .nil))) (.node 0x1c5a8b0728052520430602901081c0603 (.node 0x1c5a8885e8052520430602901060304a8 (.node 0x1c5a886538052520430602901081c04a8 (.node 0x1c5a88653520430602901081c060304a8 .nil .nil) (.node 0x1c5a886538052520430602901081c0603 .nil .nil)) (.node 0x1c5a8a9538052520430602901081c0603 (.node 0x1c5a8885e8052520430602901081c0603 .nil .nil) (.node 0x1c5a8b072805252042901081c060304a8 .nil .nil))) (.node 0x1c5a8c1808052520430602f03081c04a8 (.node 0x1c5a8c180805252043060290108000603 (.node 0x1c5a8c1808000520430602901081c0603 .nil .nil) (.node 0x1c5a8c18080525204306029010cbc0603 .nil .nil)) (.node 0x1c5a8c1808052520434e82901081c0603 (.node 0x1c5a8c1808052520430602f03081c0603 .nil .nil) .nil)))

def q7_25 : BinaryTree ℕ :=
  .node 0x1c7838000520430602901081c060304a8 (.node 0x1c5a8c180885e520430602901081c0603 (.node 0x1c5a8c1808653520430602901081c04a8 (.node 0x1c5a8c18080525a1c30602901081c0603 (.node 0x1c5a8c18080525a1c30602901060304a8 .nil .nil) (.node 0x1c5a8c18080525a1c5204306029010603 .nil .nil)) (.node 0x1c5a8c18086538052520430602901081c (.node 0x1c5a8c1808653520430602901081c0603 .nil .nil) (.node 0x1c5a8c180885e520430602901060304a8 .nil .nil))) (.node 0x1c5a8c180b072805252042901081c0603 (.node 0x1c5a8c180b07252042901081c060304a8 (.node 0x1c5a8c180885e80525204306029010603 .nil .nil) (.node 0x1c5a8c180b072520430602901081c0603 .nil .nil)) (.node 0x1c5fac5a88052520430602901081c0603 (.node 0x1c5a8c1d28052520430602901081c0603 .nil .nil) .nil))) (.node 0x1c783c180b07252042901081c060304a8 (.node 0x1c783c1808052520434e82901081c0603 (.node 0x1c783c18080525204306029010cbc0603 (.node 0x1c783c1808052520430602901081c0400 .nil .nil) (.node 0x1c783c1808052520430602f03081c04a8 .nil .nil)) (.node 0x1c783c1808653520430602901081c04a8 (.node 0x1c783c18080525a1c30602901060304a8 .nil .nil) (.node 0x1c783c180885e520430602901060304a8 .nil .nil))) (.node 0x1c98080525204306029010800060304a8 (.node 0x1c7abc5a88052520430602901081c0603 (.node 0x1c783c5a88052520430602901081c0603 .nil .nil) (.node 0x1c7d3c1808653520430602901081c04a8 .nil .nil)) (.node 0x1c99cc18080525204306029010cbc0603 (.node 0x1c9808052520430602901081c060304a8 .nil .nil) .nil)))

def q7_26 : BinaryTree ℕ :=
  .node 0x1d256c000520430602901081c060304a8 (.node 0x1cdbcc1808052520430602901081c0603 (.node 0x1c99cc180885e520430602901060304a8 (.node 0x1c99cc18080525a1c30602901060304a8 (.node 0x1c99cc1808052520434e82901081c0603 .nil .nil) (.node 0x1c99cc1808653520430602901081c04a8 .nil .nil)) (.node 0x1c99cc5a88052520430602901081c0603 (.node 0x1c99cc180b07252042901081c060304a8 .nil .nil) (.node 0x1c9dec180885e520430602901060304a8 .nil .nil))) (.node 0x1d204c180520430602901081c060304a8 (.node 0x1cdbcc5a88052520430602901081c0603 (.node 0x1cdbcc18080525204306029010cbc0603 .nil .nil) (.node 0x1d1808052520430602901081c060304a8 .nil .nil)) (.node 0x1d204c180805230602901081c060304a8 (.node 0x1d204c180800030602901081c060304a8 .nil .nil) .nil))) (.node 0x1d256c180520434e830602901081c0603 (.node 0x1d256c1805204306029010cbc081c0603 (.node 0x1d256c180520430602901081c06030400 (.node 0x1d256c1805204306029010800060304a8 .nil .nil) (.node 0x1d256c1805204306029010cbc060304a8 .nil .nil)) (.node 0x1d256c180520430602f032901081c04a8 (.node 0x1d256c180520430602f03081c060304a8 .nil .nil) (.node 0x1d256c180520434e82901081c060304a8 .nil .nil))) (.node 0x1d256c1805a1c30602901081c060304a8 (.node 0x1d256c18056ac30602901081c060304a8 (.node 0x1d256c1805204387c30602901060304a8 .nil .nil) (.node 0x1d256c18056ac520430602901081c0603 .nil .nil)) (.node 0x1d256c1807b0530602901081c060304a8 (.node 0x1d256c1805a1c520430602901060304a8 .nil .nil) .nil)))

def q7_27 : BinaryTree ℕ :=
  .node 0x1d384c18080525a1c30602901060304a8 (.node 0x1d256c5a8520430602901081c060304a8 (.node 0x1d256c18080525a1c30602901060304a8 (.node 0x1d256c1808052520434e82901081c0603 (.node 0x1d256c1808052520430602f03081c04a8 .nil .nil) (.node 0x1d256c180805256ac30602901081c0603 .nil .nil)) (.node 0x1d256c180885e520430602901060304a8 (.node 0x1d256c1808653520430602901081c04a8 .nil .nil) (.node 0x1d256c180b07252042901081c060304a8 .nil .nil))) (.node 0x1d384c18080525204306029010cbc0603 (.node 0x1d256c5a8c180520430602901081c0603 (.node 0x1d256c5a88052520430602901081c0603 .nil .nil) (.node 0x1d3848052400030602901081c060304a8 .nil .nil)) (.node 0x1d384c1808052520434e82901081c0603 (.node 0x1d384c1808052520430602f03081c04a8 .nil .nil) .nil))) (.node 0x1d657c1808653520430602901081c04a8 (.node 0x1d384c5a88052520430602901081c0603 (.node 0x1d384c180885e520430602901060304a8 (.node 0x1d384c1808653520430602901081c04a8 .nil .nil) (.node 0x1d384c180b07252042901081c060304a8 .nil .nil)) (.node 0x1d657c180520430602901081c060304a8 (.node 0x1d384d256c18030602901081c060304a8 .nil .nil) .nil)) (.node 0x1da5ec1805a1c30602901081c060304a8 (.node 0x1d7acc5a88052520430602901081c0603 (.node 0x1d7acc1808052520430602901081c0603 .nil .nil) (.node 0x1da5ec180520430602901081c060304a8 .nil .nil)) (.node 0x1da5ec1808052520430602901060304a8 (.node 0x1da5ec1805a1c520430602901060304a8 .nil .nil) .nil)))

def q7_28 : BinaryTree ℕ :=
  .node 0x1e981805252043060081c060304a80100 (.node 0x1e981805252043060081c060304a80002 (.node 0x1e1808052520430602901081c060304a8 (.node 0x1da5ed256c180520430602901060304a8 (.node 0x1da5ec180885e520430602901060304a8 .nil .nil) (.node 0x1db9cc18080525a1c30602901060304a8 .nil .nil)) (.node 0x1e981805252043060081c060304a80000 (.node 0x1e9818000520430602901081c060304a8 .nil .nil) (.node 0x1e981805252043060081c060304a80001 .nil .nil))) (.node 0x1e981805252043060081c060304a80020 (.node 0x1e981805252043060081c060304a80008 (.node 0x1e981805252043060081c060304a80004 .nil .nil) (.node 0x1e981805252043060081c060304a80010 .nil .nil)) (.node 0x1e981805252043060081c060304a80080 (.node 0x1e981805252043060081c060304a80040 .nil .nil) .nil))) (.node 0x1e9818052520430602000081c060304a8 (.node 0x1e981805252043060081c0800060304a8 (.node 0x1e981805252043060081c060304a80400 (.node 0x1e981805252043060081c060304a80200 .nil .nil) (.node 0x1e981805252043060081c06ab060304a8 .nil .nil)) (.node 0x1e9818052520430600e1f081c060304a8 (.node 0x1e9818052520430600cbc081c060304a8 .nil .nil) (.node 0x1e9818052520430601000081c060304a8 .nil .nil))) (.node 0x1e98180525204306029010cbc081c0603 (.node 0x1e9818052520430602901081c06030400 (.node 0x1e98180525204306029010800060304a8 .nil .nil) (.node 0x1e98180525204306029010cbc060304a8 .nil .nil)) (.node 0x1e9818052520430602da9081c060304a8 (.node 0x1e981805252043060291d081c060304a8 .nil .nil) .nil)))

def q7_29 : BinaryTree ℕ :=
  .node 0x1e98180525a1c520430602901060304a8 (.node 0x1e9818052520439613060081c060304a8 (.node 0x1e9818052520434e830602901081c0603 (.node 0x1e9818052520434e82901081c060304a8 (.node 0x1e9818052520430602f032901081c04a8 .nil .nil) (.node 0x1e9818052520434e83060081c060304a8 .nil .nil)) (.node 0x1e98180525204387c3060081c060304a8 (.node 0x1e9818052520436633060081c060304a8 .nil .nil) (.node 0x1e98180525204387c30602901060304a8 .nil .nil))) (.node 0x1e981805256ac520430602901081c0603 (.node 0x1e9818052560752043060081c060304a8 (.node 0x1e9818052520440003060081c060304a8 .nil .nil) (.node 0x1e981805256ac52043060081c060304a8 .nil .nil)) (.node 0x1e98180525a1c52043060081c060304a8 (.node 0x1e98180525a1c30602901081c060304a8 .nil .nil) .nil))) (.node 0x1e981885e520430602901081c060304a8 (.node 0x1e98184fa805252043060081c060304a8 (.node 0x1e98180527b0552043060081c060304a8 (.node 0x1e9818052726452043060081c060304a8 .nil .nil) (.node 0x1e9818052800052043060081c060304a8 .nil .nil)) (.node 0x1e98186538052520430602901081c04a8 (.node 0x1e9818653805252043060081c060304a8 .nil .nil) .nil)) (.node 0x1e981b072520430602901081c060304a8 (.node 0x1e981885e8052520430602901060304a8 (.node 0x1e981885e805252043060081c060304a8 .nil .nil) (.node 0x1e981a953805252043060081c060304a8 .nil .nil)) (.node 0x1e981b072805252043060081c060304a8 (.node 0x1e981b072805252042901081c060304a8 .nil .nil) .nil)))

def q7_30 : BinaryTree ℕ :=
  .node 0x1e981c1808653805252043060081c04a8 (.node 0x1e981c18080525204387c3060060304a8 (.node 0x1e981c18080525204306029010cbc0603 (.node 0x1e981c180805252043060081c06030400 (.node 0x1e981c1808052520430600800060304a8 .nil .nil) (.node 0x1e981c1808052520430600cbc081c0603 .nil .nil)) (.node 0x1e981c1808052520434e82901081c0603 (.node 0x1e981c1808052520430602f03081c04a8 .nil .nil) (.node 0x1e981c1808052520434e83060081c0603 .nil .nil))) (.node 0x1e981c18080525a1c52043060060304a8 (.node 0x1e981c18080525a1c3060081c060304a8 (.node 0x1e981c180805256ac52043060081c0603 .nil .nil) (.node 0x1e981c18080525a1c30602901060304a8 .nil .nil)) (.node 0x1e981c1808653520430602901081c04a8 (.node 0x1e981c180865352043060081c060304a8 .nil .nil) .nil))) (.node 0x1e981c5a8805252043060081c060304a8 (.node 0x1e981c180b07252042901081c060304a8 (.node 0x1e981c180885e520430602901060304a8 (.node 0x1e981c180885e52043060081c060304a8 .nil .nil) (.node 0x1e981c180885e805252043060060304a8 .nil .nil)) (.node 0x1e981c180b07280525204081c060304a8 (.node 0x1e981c180b07252043060081c060304a8 .nil .nil) (.node 0x1e981c1d2805252043060081c060304a8 .nil .nil))) (.node 0x1e981c99c805252043060081c060304a8 (.node 0x1e981c5a8c180805252043060081c0603 (.node 0x1e981c5a88052520430602901081c0603 .nil .nil) (.node 0x1e981c783805252043060081c060304a8 .nil .nil)) (.node 0x1e981d256805252043060081c060304a8 (.node 0x1e981d256520430602901081c060304a8 .nil .nil) .nil)))

def q7_31 : BinaryTree ℕ :=
  .node 0x1f1e0c18080525a1c30602901060304a8 (.node 0x1ef83c1808052520430602f03081c04a8 (.node 0x1eda98052520430602901081c060304a8 (.node 0x1e99de981805252043060081c060304a8 (.node 0x1e981d384805252043060081c060304a8 .nil .nil) (.node 0x1e9d3e981805252043060081c060304a8 .nil .nil)) (.node 0x1eda9e981805252043060081c060304a8 (.node 0x1eda9c5a88052520430602901081c0603 .nil .nil) (.node 0x1ef83c180805252043060081c060304a8 .nil .nil))) (.node 0x1f1e0c1808052520430602f03081c04a8 (.node 0x1f1e08000520430602901081c060304a8 (.node 0x1ef83e981805252043060081c060304a8 .nil .nil) (.node 0x1f1e0c18080525204306029010cbc0603 .nil .nil)) (.node 0x1f1e0c18080525204387c2901060304a8 (.node 0x1f1e0c1808052520434e82901081c0603 .nil .nil) .nil))) (.node 0x1f276c180520430602901081c060304a8 (.node 0x1f1e0c5a88052520430602901081c0603 (.node 0x1f1e0c180885e520430602901060304a8 (.node 0x1f1e0c1808653520430602901081c04a8 .nil .nil) (.node 0x1f1e0c180b07252042901081c060304a8 .nil .nil)) (.node 0x1f1f2c180b07252042901081c060304a8 (.node 0x1f1e0e981805252043060081c060304a8 .nil .nil) .nil)) (.node 0x1f5e8c5a88052520430602901081c0603 (.node 0x1f5e8c1808052520430602901081c0603 (.node 0x1f276c180b07252042901081c060304a8 .nil .nil) (.node 0x1f5e8c1808052520434e82901081c0603 .nil .nil)) (.node 0x1fb85e981805252043060081c060304a8 (.node 0x1f9e1e981805252043060081c060304a8 .nil .nil) .nil)))

def tier7 : BinaryTree ℕ := (.node 0x1c18086535204306029010e1f081c04a8 (.node 0x1c1808052520430602f03081c04a80001 (.node 0x1da5ec180520430602901060304a8 (.node 0x1c180865356ac520430602901081c (.node 0x1c1808052520434e82f032901081c q7_0 q7_1) (.node 0x1c180b072865352042901081c04a8 q7_2 q7_3)) (.node 0x1c1808052520430602901081c060304ac (.node 0x1c18080005204306029010800060304a8 q7_4 q7_5) (.node 0x1c18080525204306029010cbc06030100 q7_6 q7_7))) (.node 0x1c180805256ac520430602f03081c04a8 (.node 0x1c1808052520434e82f032901081c04a8 (.node 0x1c1808052520430682901081c060304a8 q7_8 q7_9) (.node 0x1c18080525204396134e82901081c0603 q7_10 q7_11)) (.node 0x1c1808052690152043060081c060304a8 (.node 0x1c18080525a1c30602da92901060304a8 q7_12 q7_13) (.node 0x1c1808452520430602901081c060304a8 q7_14 q7_15)))) (.node 0x1c5a88052520430602f032901081c0603 (.node 0x1c180b07252042901081c060304a80000 (.node 0x1c180885e5204306029010e1f060304a8 (.node 0x1c18086538052520434e82901081c0603 q7_16 q7_17) (.node 0x1c180885e805256ac5204306029010603 q7_18 q7_19)) (.node 0x1c180b072885e520430602901060304a8 (.node 0x1c180b0725204387c2901081c060304a8 q7_20 q7_21) (.node 0x1c3808052520430602901081c060304a8 q7_22 q7_23))) (.node 0x1da5ec18080525a1c30602901060304a8 (.node 0x1c99cc1808052520430602f03081c04a8 (.node 0x1c5a8c18080525204387c306029010603 q7_24 q7_25) (.node 0x1d256c18080525204306029010cbc0603 q7_26 q7_27)) (.node 0x1e981c180800052043060081c060304a8 (.node 0x1e9818052520430602f03081c060304a8 q7_28 q7_29) (.node 0x1e981d256c18052043060081c060304a8 q7_30 q7_31)))))

def q8_0 : BinaryTree ℕ :=
  .node 0x1c1808000520430602901081c060304a8 (.node 0x1c1808653520430602901081c04a8 (.node 0x1c1808052520434e82901081c0603 (.node 0x1c1808052520430602f03081c04a8 (.node 0x1c18080525204306029010cbc0603 .nil .nil) .nil) (.node 0x1c18080525a1c30602901060304a8 .nil .nil)) (.node 0x1c5a88052520430602901081c0603 (.node 0x1c180b07252042901081c060304a8 (.node 0x1c180885e520430602901060304a8 .nil .nil) .nil) (.node 0x1e981805252043060081c060304a8 .nil .nil))) (.node 0x1c1808052520430602f03081c060304a8 (.node 0x1c18080525204306029010cbc060304a8 (.node 0x1c1808052520430602901081c06030400 (.node 0x1c18080525204306029010800060304a8 .nil .nil) .nil) (.node 0x1c18080525204306029010cbc081c0603 .nil .nil)) (.node 0x1c1808052520434e830602901081c0603 (.node 0x1c1808052520434e82901081c060304a8 (.node 0x1c1808052520430602f032901081c04a8 .nil .nil) .nil) (.node 0x1c18080525204387c30602901060304a8 .nil .nil)))

def q8_1 : BinaryTree ℕ :=
  .node 0x1c5a8c1808052520430602901081c0603 (.node 0x1c180885e520430602901081c060304a8 (.node 0x1c1808653520430602901081c060304a8 (.node 0x1c18080525a1c520430602901060304a8 (.node 0x1c18080525a1c30602901081c060304a8 .nil .nil) .nil) (.node 0x1c18086538052520430602901081c04a8 .nil .nil)) (.node 0x1c180b072805252042901081c060304a8 (.node 0x1c180b072520430602901081c060304a8 (.node 0x1c180885e8052520430602901060304a8 .nil .nil) .nil) (.node 0x1c5a88052520430602901081c060304a8 .nil .nil))) (.node 0x1c1808052520430602901081c060304a80001 (.node 0x1e981c180805252043060081c060304a8 (.node 0x1e9818052520430602901081c060304a8 (.node 0x1d256c180520430602901081c060304a8 .nil .nil) .nil) (.node 0x1c1808052520430602901081c060304a80000 .nil .nil)) (.node 0x1c1808052520430602901081c060304a80008 (.node 0x1c1808052520430602901081c060304a80004 (.node 0x1c1808052520430602901081c060304a80002 .nil .nil) .nil) (.node 0x1c1808052520430602901081c060304a80010 .nil .nil)))

def q8_2 : BinaryTree ℕ :=
  .node 0x1c18080525204306029011000081c060304a8 (.node 0x1c1808052520430602901081c060304a80400 (.node 0x1c1808052520430602901081c060304a80100 (.node 0x1c1808052520430602901081c060304a80080 (.node 0x1c1808052520430602901081c060304a80040 .nil .nil) .nil) (.node 0x1c1808052520430602901081c060304a80200 .nil .nil)) (.node 0x1c18080525204306029010cbc081c060304a8 (.node 0x1c1808052520430602901081c0800060304a8 (.node 0x1c1808052520430602901081c06ab060304a8 .nil .nil) .nil) (.node 0x1c18080525204306029010e1f081c060304a8 .nil .nil))) (.node 0x1c1808052520434e830602901081c060304a8 (.node 0x1c1808052520430602da92901081c060304a8 (.node 0x1c180805252043060291d2901081c060304a8 (.node 0x1c18080525204306029012000081c060304a8 .nil .nil) .nil) (.node 0x1c1808052520430602f032901081c060304a8 .nil .nil)) (.node 0x1c18080525204396130602901081c060304a8 (.node 0x1c18080525204387c30602901081c060304a8 (.node 0x1c18080525204366330602901081c060304a8 .nil .nil) .nil) (.node 0x1c18080525204400030602901081c060304a8 .nil .nil)))

def q8_3 : BinaryTree ℕ :=
  .node 0x1c180b0728052520430602901081c060304a8 (.node 0x1c18080528000520430602901081c060304a8 (.node 0x1c18080527264520430602901081c060304a8 (.node 0x1c18080525a1c520430602901081c060304a8 (.node 0x1c180805256ac520430602901081c060304a8 .nil .nil) .nil) (.node 0x1c18080527b05520430602901081c060304a8 .nil .nil)) (.node 0x1c180885e8052520430602901081c060304a8 (.node 0x1c18086538052520430602901081c060304a8 (.node 0x1c18084fa8052520430602901081c060304a8 .nil .nil) .nil) (.node 0x1c180a9538052520430602901081c060304a8 .nil .nil))) (.node 0x1d256c1808052520430602901081c060304a8 (.node 0x1c783c1808052520430602901081c060304a8 (.node 0x1c5a8c1808052520430602901081c060304a8 (.node 0x1c1d2c1808052520430602901081c060304a8 .nil .nil) .nil) (.node 0x1c99cc1808052520430602901081c060304a8 .nil .nil)) (.node 0x1e981c1808052520430602901081c060304a8 (.node 0x1d384c1808052520430602901081c060304a8 .nil .nil) (.node 0x1f1e0c1808052520430602901081c060304a8 .nil .nil)))

def tier8 : BinaryTree ℕ := (.node 0x1c1808052520430602901081c060304a80020 (.node 0x1c180805256ac520430602901081c0603 q8_0 q8_1) (.node 0x1c18080525607520430602901081c060304a8 q8_2 q8_3))

def q9_0 : BinaryTree ℕ :=
  .node 0x1c1808052520430602901081c060304a8 .nil .nil

def tier9 : BinaryTree ℕ := q9_0

def frontier : ℕ → BinaryTree ℕ
  | 0 => tier0
  | 1 => tier1
  | 2 => tier2
  | 3 => tier3
  | 4 => tier4
  | 5 => tier5
  | 6 => tier6
  | 7 => tier7
  | 8 => tier8
  | 9 => tier9
  | _ => .nil

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem tier0_ok : everyKey (validate frontier 0) tier0 = true :=
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem tier1_ok : everyKey (validate frontier 1) tier1 = true :=
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q2_0_ok : everyKey (validate frontier 2) q2_0 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem tier2_ok : everyKey (validate frontier 2) tier2 = true :=
  q2_0_ok

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q3_0_ok : everyKey (validate frontier 3) q3_0 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q3_1_ok : everyKey (validate frontier 3) q3_1 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q3_2_ok : everyKey (validate frontier 3) q3_2 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q3_3_ok : everyKey (validate frontier 3) q3_3 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem tier3_ok : everyKey (validate frontier 3) tier3 = true :=
  (every_node (by decide +kernel) (every_node (by decide +kernel) q3_0_ok q3_1_ok) (every_node (by decide +kernel) q3_2_ok q3_3_ok))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_0_ok : everyKey (validate frontier 4) q4_0 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_1_ok : everyKey (validate frontier 4) q4_1 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_2_ok : everyKey (validate frontier 4) q4_2 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_3_ok : everyKey (validate frontier 4) q4_3 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_4_ok : everyKey (validate frontier 4) q4_4 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_5_ok : everyKey (validate frontier 4) q4_5 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_6_ok : everyKey (validate frontier 4) q4_6 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_7_ok : everyKey (validate frontier 4) q4_7 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_8_ok : everyKey (validate frontier 4) q4_8 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_9_ok : everyKey (validate frontier 4) q4_9 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_10_ok : everyKey (validate frontier 4) q4_10 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_11_ok : everyKey (validate frontier 4) q4_11 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_12_ok : everyKey (validate frontier 4) q4_12 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_13_ok : everyKey (validate frontier 4) q4_13 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_14_ok : everyKey (validate frontier 4) q4_14 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_15_ok : everyKey (validate frontier 4) q4_15 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_16_ok : everyKey (validate frontier 4) q4_16 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_17_ok : everyKey (validate frontier 4) q4_17 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_18_ok : everyKey (validate frontier 4) q4_18 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_19_ok : everyKey (validate frontier 4) q4_19 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_20_ok : everyKey (validate frontier 4) q4_20 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_21_ok : everyKey (validate frontier 4) q4_21 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_22_ok : everyKey (validate frontier 4) q4_22 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_23_ok : everyKey (validate frontier 4) q4_23 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_24_ok : everyKey (validate frontier 4) q4_24 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_25_ok : everyKey (validate frontier 4) q4_25 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_26_ok : everyKey (validate frontier 4) q4_26 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_27_ok : everyKey (validate frontier 4) q4_27 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_28_ok : everyKey (validate frontier 4) q4_28 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_29_ok : everyKey (validate frontier 4) q4_29 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_30_ok : everyKey (validate frontier 4) q4_30 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q4_31_ok : everyKey (validate frontier 4) q4_31 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem tier4_ok : everyKey (validate frontier 4) tier4 = true :=
  (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q4_0_ok q4_1_ok) (every_node (by decide +kernel) q4_2_ok q4_3_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q4_4_ok q4_5_ok) (every_node (by decide +kernel) q4_6_ok q4_7_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q4_8_ok q4_9_ok) (every_node (by decide +kernel) q4_10_ok q4_11_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q4_12_ok q4_13_ok) (every_node (by decide +kernel) q4_14_ok q4_15_ok)))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q4_16_ok q4_17_ok) (every_node (by decide +kernel) q4_18_ok q4_19_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q4_20_ok q4_21_ok) (every_node (by decide +kernel) q4_22_ok q4_23_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q4_24_ok q4_25_ok) (every_node (by decide +kernel) q4_26_ok q4_27_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q4_28_ok q4_29_ok) (every_node (by decide +kernel) q4_30_ok q4_31_ok)))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_0_ok : everyKey (validate frontier 5) q5_0 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_1_ok : everyKey (validate frontier 5) q5_1 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_2_ok : everyKey (validate frontier 5) q5_2 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_3_ok : everyKey (validate frontier 5) q5_3 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_4_ok : everyKey (validate frontier 5) q5_4 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_5_ok : everyKey (validate frontier 5) q5_5 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_6_ok : everyKey (validate frontier 5) q5_6 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_7_ok : everyKey (validate frontier 5) q5_7 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_8_ok : everyKey (validate frontier 5) q5_8 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_9_ok : everyKey (validate frontier 5) q5_9 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_10_ok : everyKey (validate frontier 5) q5_10 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_11_ok : everyKey (validate frontier 5) q5_11 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_12_ok : everyKey (validate frontier 5) q5_12 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_13_ok : everyKey (validate frontier 5) q5_13 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_14_ok : everyKey (validate frontier 5) q5_14 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_15_ok : everyKey (validate frontier 5) q5_15 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_16_ok : everyKey (validate frontier 5) q5_16 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_17_ok : everyKey (validate frontier 5) q5_17 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_18_ok : everyKey (validate frontier 5) q5_18 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_19_ok : everyKey (validate frontier 5) q5_19 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_20_ok : everyKey (validate frontier 5) q5_20 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_21_ok : everyKey (validate frontier 5) q5_21 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_22_ok : everyKey (validate frontier 5) q5_22 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_23_ok : everyKey (validate frontier 5) q5_23 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_24_ok : everyKey (validate frontier 5) q5_24 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_25_ok : everyKey (validate frontier 5) q5_25 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_26_ok : everyKey (validate frontier 5) q5_26 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_27_ok : everyKey (validate frontier 5) q5_27 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_28_ok : everyKey (validate frontier 5) q5_28 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_29_ok : everyKey (validate frontier 5) q5_29 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_30_ok : everyKey (validate frontier 5) q5_30 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_31_ok : everyKey (validate frontier 5) q5_31 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_32_ok : everyKey (validate frontier 5) q5_32 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_33_ok : everyKey (validate frontier 5) q5_33 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_34_ok : everyKey (validate frontier 5) q5_34 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_35_ok : everyKey (validate frontier 5) q5_35 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_36_ok : everyKey (validate frontier 5) q5_36 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_37_ok : everyKey (validate frontier 5) q5_37 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_38_ok : everyKey (validate frontier 5) q5_38 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_39_ok : everyKey (validate frontier 5) q5_39 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_40_ok : everyKey (validate frontier 5) q5_40 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_41_ok : everyKey (validate frontier 5) q5_41 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_42_ok : everyKey (validate frontier 5) q5_42 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_43_ok : everyKey (validate frontier 5) q5_43 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_44_ok : everyKey (validate frontier 5) q5_44 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_45_ok : everyKey (validate frontier 5) q5_45 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_46_ok : everyKey (validate frontier 5) q5_46 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_47_ok : everyKey (validate frontier 5) q5_47 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_48_ok : everyKey (validate frontier 5) q5_48 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_49_ok : everyKey (validate frontier 5) q5_49 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_50_ok : everyKey (validate frontier 5) q5_50 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_51_ok : everyKey (validate frontier 5) q5_51 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_52_ok : everyKey (validate frontier 5) q5_52 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_53_ok : everyKey (validate frontier 5) q5_53 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_54_ok : everyKey (validate frontier 5) q5_54 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_55_ok : everyKey (validate frontier 5) q5_55 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_56_ok : everyKey (validate frontier 5) q5_56 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_57_ok : everyKey (validate frontier 5) q5_57 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_58_ok : everyKey (validate frontier 5) q5_58 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_59_ok : everyKey (validate frontier 5) q5_59 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_60_ok : everyKey (validate frontier 5) q5_60 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_61_ok : everyKey (validate frontier 5) q5_61 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_62_ok : everyKey (validate frontier 5) q5_62 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_63_ok : everyKey (validate frontier 5) q5_63 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_64_ok : everyKey (validate frontier 5) q5_64 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_65_ok : everyKey (validate frontier 5) q5_65 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_66_ok : everyKey (validate frontier 5) q5_66 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_67_ok : everyKey (validate frontier 5) q5_67 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_68_ok : everyKey (validate frontier 5) q5_68 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_69_ok : everyKey (validate frontier 5) q5_69 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_70_ok : everyKey (validate frontier 5) q5_70 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_71_ok : everyKey (validate frontier 5) q5_71 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_72_ok : everyKey (validate frontier 5) q5_72 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_73_ok : everyKey (validate frontier 5) q5_73 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_74_ok : everyKey (validate frontier 5) q5_74 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_75_ok : everyKey (validate frontier 5) q5_75 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_76_ok : everyKey (validate frontier 5) q5_76 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_77_ok : everyKey (validate frontier 5) q5_77 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_78_ok : everyKey (validate frontier 5) q5_78 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_79_ok : everyKey (validate frontier 5) q5_79 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_80_ok : everyKey (validate frontier 5) q5_80 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_81_ok : everyKey (validate frontier 5) q5_81 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_82_ok : everyKey (validate frontier 5) q5_82 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_83_ok : everyKey (validate frontier 5) q5_83 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_84_ok : everyKey (validate frontier 5) q5_84 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_85_ok : everyKey (validate frontier 5) q5_85 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_86_ok : everyKey (validate frontier 5) q5_86 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_87_ok : everyKey (validate frontier 5) q5_87 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_88_ok : everyKey (validate frontier 5) q5_88 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_89_ok : everyKey (validate frontier 5) q5_89 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_90_ok : everyKey (validate frontier 5) q5_90 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_91_ok : everyKey (validate frontier 5) q5_91 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_92_ok : everyKey (validate frontier 5) q5_92 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_93_ok : everyKey (validate frontier 5) q5_93 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_94_ok : everyKey (validate frontier 5) q5_94 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_95_ok : everyKey (validate frontier 5) q5_95 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_96_ok : everyKey (validate frontier 5) q5_96 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_97_ok : everyKey (validate frontier 5) q5_97 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_98_ok : everyKey (validate frontier 5) q5_98 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_99_ok : everyKey (validate frontier 5) q5_99 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_100_ok : everyKey (validate frontier 5) q5_100 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_101_ok : everyKey (validate frontier 5) q5_101 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_102_ok : everyKey (validate frontier 5) q5_102 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_103_ok : everyKey (validate frontier 5) q5_103 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_104_ok : everyKey (validate frontier 5) q5_104 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_105_ok : everyKey (validate frontier 5) q5_105 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_106_ok : everyKey (validate frontier 5) q5_106 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_107_ok : everyKey (validate frontier 5) q5_107 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_108_ok : everyKey (validate frontier 5) q5_108 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_109_ok : everyKey (validate frontier 5) q5_109 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_110_ok : everyKey (validate frontier 5) q5_110 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_111_ok : everyKey (validate frontier 5) q5_111 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_112_ok : everyKey (validate frontier 5) q5_112 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_113_ok : everyKey (validate frontier 5) q5_113 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_114_ok : everyKey (validate frontier 5) q5_114 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_115_ok : everyKey (validate frontier 5) q5_115 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_116_ok : everyKey (validate frontier 5) q5_116 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_117_ok : everyKey (validate frontier 5) q5_117 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_118_ok : everyKey (validate frontier 5) q5_118 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_119_ok : everyKey (validate frontier 5) q5_119 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_120_ok : everyKey (validate frontier 5) q5_120 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_121_ok : everyKey (validate frontier 5) q5_121 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_122_ok : everyKey (validate frontier 5) q5_122 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_123_ok : everyKey (validate frontier 5) q5_123 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_124_ok : everyKey (validate frontier 5) q5_124 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_125_ok : everyKey (validate frontier 5) q5_125 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_126_ok : everyKey (validate frontier 5) q5_126 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q5_127_ok : everyKey (validate frontier 5) q5_127 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem tier5_ok : everyKey (validate frontier 5) tier5 = true :=
  (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_0_ok q5_1_ok) (every_node (by decide +kernel) q5_2_ok q5_3_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_4_ok q5_5_ok) (every_node (by decide +kernel) q5_6_ok q5_7_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_8_ok q5_9_ok) (every_node (by decide +kernel) q5_10_ok q5_11_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_12_ok q5_13_ok) (every_node (by decide +kernel) q5_14_ok q5_15_ok)))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_16_ok q5_17_ok) (every_node (by decide +kernel) q5_18_ok q5_19_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_20_ok q5_21_ok) (every_node (by decide +kernel) q5_22_ok q5_23_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_24_ok q5_25_ok) (every_node (by decide +kernel) q5_26_ok q5_27_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_28_ok q5_29_ok) (every_node (by decide +kernel) q5_30_ok q5_31_ok))))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_32_ok q5_33_ok) (every_node (by decide +kernel) q5_34_ok q5_35_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_36_ok q5_37_ok) (every_node (by decide +kernel) q5_38_ok q5_39_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_40_ok q5_41_ok) (every_node (by decide +kernel) q5_42_ok q5_43_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_44_ok q5_45_ok) (every_node (by decide +kernel) q5_46_ok q5_47_ok)))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_48_ok q5_49_ok) (every_node (by decide +kernel) q5_50_ok q5_51_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_52_ok q5_53_ok) (every_node (by decide +kernel) q5_54_ok q5_55_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_56_ok q5_57_ok) (every_node (by decide +kernel) q5_58_ok q5_59_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_60_ok q5_61_ok) (every_node (by decide +kernel) q5_62_ok q5_63_ok)))))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_64_ok q5_65_ok) (every_node (by decide +kernel) q5_66_ok q5_67_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_68_ok q5_69_ok) (every_node (by decide +kernel) q5_70_ok q5_71_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_72_ok q5_73_ok) (every_node (by decide +kernel) q5_74_ok q5_75_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_76_ok q5_77_ok) (every_node (by decide +kernel) q5_78_ok q5_79_ok)))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_80_ok q5_81_ok) (every_node (by decide +kernel) q5_82_ok q5_83_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_84_ok q5_85_ok) (every_node (by decide +kernel) q5_86_ok q5_87_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_88_ok q5_89_ok) (every_node (by decide +kernel) q5_90_ok q5_91_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_92_ok q5_93_ok) (every_node (by decide +kernel) q5_94_ok q5_95_ok))))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_96_ok q5_97_ok) (every_node (by decide +kernel) q5_98_ok q5_99_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_100_ok q5_101_ok) (every_node (by decide +kernel) q5_102_ok q5_103_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_104_ok q5_105_ok) (every_node (by decide +kernel) q5_106_ok q5_107_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_108_ok q5_109_ok) (every_node (by decide +kernel) q5_110_ok q5_111_ok)))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_112_ok q5_113_ok) (every_node (by decide +kernel) q5_114_ok q5_115_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_116_ok q5_117_ok) (every_node (by decide +kernel) q5_118_ok q5_119_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_120_ok q5_121_ok) (every_node (by decide +kernel) q5_122_ok q5_123_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q5_124_ok q5_125_ok) (every_node (by decide +kernel) q5_126_ok q5_127_ok)))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_0_ok : everyKey (validate frontier 6) q6_0 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_1_ok : everyKey (validate frontier 6) q6_1 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_2_ok : everyKey (validate frontier 6) q6_2 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_3_ok : everyKey (validate frontier 6) q6_3 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_4_ok : everyKey (validate frontier 6) q6_4 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_5_ok : everyKey (validate frontier 6) q6_5 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_6_ok : everyKey (validate frontier 6) q6_6 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_7_ok : everyKey (validate frontier 6) q6_7 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_8_ok : everyKey (validate frontier 6) q6_8 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_9_ok : everyKey (validate frontier 6) q6_9 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_10_ok : everyKey (validate frontier 6) q6_10 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_11_ok : everyKey (validate frontier 6) q6_11 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_12_ok : everyKey (validate frontier 6) q6_12 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_13_ok : everyKey (validate frontier 6) q6_13 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_14_ok : everyKey (validate frontier 6) q6_14 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_15_ok : everyKey (validate frontier 6) q6_15 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_16_ok : everyKey (validate frontier 6) q6_16 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_17_ok : everyKey (validate frontier 6) q6_17 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_18_ok : everyKey (validate frontier 6) q6_18 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_19_ok : everyKey (validate frontier 6) q6_19 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_20_ok : everyKey (validate frontier 6) q6_20 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_21_ok : everyKey (validate frontier 6) q6_21 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_22_ok : everyKey (validate frontier 6) q6_22 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_23_ok : everyKey (validate frontier 6) q6_23 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_24_ok : everyKey (validate frontier 6) q6_24 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_25_ok : everyKey (validate frontier 6) q6_25 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_26_ok : everyKey (validate frontier 6) q6_26 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_27_ok : everyKey (validate frontier 6) q6_27 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_28_ok : everyKey (validate frontier 6) q6_28 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_29_ok : everyKey (validate frontier 6) q6_29 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_30_ok : everyKey (validate frontier 6) q6_30 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_31_ok : everyKey (validate frontier 6) q6_31 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_32_ok : everyKey (validate frontier 6) q6_32 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_33_ok : everyKey (validate frontier 6) q6_33 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_34_ok : everyKey (validate frontier 6) q6_34 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_35_ok : everyKey (validate frontier 6) q6_35 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_36_ok : everyKey (validate frontier 6) q6_36 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_37_ok : everyKey (validate frontier 6) q6_37 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_38_ok : everyKey (validate frontier 6) q6_38 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_39_ok : everyKey (validate frontier 6) q6_39 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_40_ok : everyKey (validate frontier 6) q6_40 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_41_ok : everyKey (validate frontier 6) q6_41 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_42_ok : everyKey (validate frontier 6) q6_42 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_43_ok : everyKey (validate frontier 6) q6_43 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_44_ok : everyKey (validate frontier 6) q6_44 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_45_ok : everyKey (validate frontier 6) q6_45 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_46_ok : everyKey (validate frontier 6) q6_46 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_47_ok : everyKey (validate frontier 6) q6_47 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_48_ok : everyKey (validate frontier 6) q6_48 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_49_ok : everyKey (validate frontier 6) q6_49 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_50_ok : everyKey (validate frontier 6) q6_50 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_51_ok : everyKey (validate frontier 6) q6_51 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_52_ok : everyKey (validate frontier 6) q6_52 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_53_ok : everyKey (validate frontier 6) q6_53 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_54_ok : everyKey (validate frontier 6) q6_54 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_55_ok : everyKey (validate frontier 6) q6_55 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_56_ok : everyKey (validate frontier 6) q6_56 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_57_ok : everyKey (validate frontier 6) q6_57 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_58_ok : everyKey (validate frontier 6) q6_58 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_59_ok : everyKey (validate frontier 6) q6_59 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_60_ok : everyKey (validate frontier 6) q6_60 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_61_ok : everyKey (validate frontier 6) q6_61 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_62_ok : everyKey (validate frontier 6) q6_62 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_63_ok : everyKey (validate frontier 6) q6_63 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_64_ok : everyKey (validate frontier 6) q6_64 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_65_ok : everyKey (validate frontier 6) q6_65 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_66_ok : everyKey (validate frontier 6) q6_66 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_67_ok : everyKey (validate frontier 6) q6_67 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_68_ok : everyKey (validate frontier 6) q6_68 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_69_ok : everyKey (validate frontier 6) q6_69 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_70_ok : everyKey (validate frontier 6) q6_70 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_71_ok : everyKey (validate frontier 6) q6_71 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_72_ok : everyKey (validate frontier 6) q6_72 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_73_ok : everyKey (validate frontier 6) q6_73 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_74_ok : everyKey (validate frontier 6) q6_74 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_75_ok : everyKey (validate frontier 6) q6_75 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_76_ok : everyKey (validate frontier 6) q6_76 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_77_ok : everyKey (validate frontier 6) q6_77 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_78_ok : everyKey (validate frontier 6) q6_78 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_79_ok : everyKey (validate frontier 6) q6_79 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_80_ok : everyKey (validate frontier 6) q6_80 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_81_ok : everyKey (validate frontier 6) q6_81 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_82_ok : everyKey (validate frontier 6) q6_82 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_83_ok : everyKey (validate frontier 6) q6_83 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_84_ok : everyKey (validate frontier 6) q6_84 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_85_ok : everyKey (validate frontier 6) q6_85 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_86_ok : everyKey (validate frontier 6) q6_86 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_87_ok : everyKey (validate frontier 6) q6_87 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_88_ok : everyKey (validate frontier 6) q6_88 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_89_ok : everyKey (validate frontier 6) q6_89 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_90_ok : everyKey (validate frontier 6) q6_90 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_91_ok : everyKey (validate frontier 6) q6_91 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_92_ok : everyKey (validate frontier 6) q6_92 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_93_ok : everyKey (validate frontier 6) q6_93 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_94_ok : everyKey (validate frontier 6) q6_94 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_95_ok : everyKey (validate frontier 6) q6_95 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_96_ok : everyKey (validate frontier 6) q6_96 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_97_ok : everyKey (validate frontier 6) q6_97 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_98_ok : everyKey (validate frontier 6) q6_98 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_99_ok : everyKey (validate frontier 6) q6_99 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_100_ok : everyKey (validate frontier 6) q6_100 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_101_ok : everyKey (validate frontier 6) q6_101 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_102_ok : everyKey (validate frontier 6) q6_102 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_103_ok : everyKey (validate frontier 6) q6_103 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_104_ok : everyKey (validate frontier 6) q6_104 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_105_ok : everyKey (validate frontier 6) q6_105 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_106_ok : everyKey (validate frontier 6) q6_106 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_107_ok : everyKey (validate frontier 6) q6_107 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_108_ok : everyKey (validate frontier 6) q6_108 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_109_ok : everyKey (validate frontier 6) q6_109 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_110_ok : everyKey (validate frontier 6) q6_110 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_111_ok : everyKey (validate frontier 6) q6_111 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_112_ok : everyKey (validate frontier 6) q6_112 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_113_ok : everyKey (validate frontier 6) q6_113 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_114_ok : everyKey (validate frontier 6) q6_114 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_115_ok : everyKey (validate frontier 6) q6_115 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_116_ok : everyKey (validate frontier 6) q6_116 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_117_ok : everyKey (validate frontier 6) q6_117 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_118_ok : everyKey (validate frontier 6) q6_118 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_119_ok : everyKey (validate frontier 6) q6_119 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_120_ok : everyKey (validate frontier 6) q6_120 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_121_ok : everyKey (validate frontier 6) q6_121 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_122_ok : everyKey (validate frontier 6) q6_122 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_123_ok : everyKey (validate frontier 6) q6_123 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_124_ok : everyKey (validate frontier 6) q6_124 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_125_ok : everyKey (validate frontier 6) q6_125 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_126_ok : everyKey (validate frontier 6) q6_126 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q6_127_ok : everyKey (validate frontier 6) q6_127 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem tier6_ok : everyKey (validate frontier 6) tier6 = true :=
  (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_0_ok q6_1_ok) (every_node (by decide +kernel) q6_2_ok q6_3_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_4_ok q6_5_ok) (every_node (by decide +kernel) q6_6_ok q6_7_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_8_ok q6_9_ok) (every_node (by decide +kernel) q6_10_ok q6_11_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_12_ok q6_13_ok) (every_node (by decide +kernel) q6_14_ok q6_15_ok)))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_16_ok q6_17_ok) (every_node (by decide +kernel) q6_18_ok q6_19_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_20_ok q6_21_ok) (every_node (by decide +kernel) q6_22_ok q6_23_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_24_ok q6_25_ok) (every_node (by decide +kernel) q6_26_ok q6_27_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_28_ok q6_29_ok) (every_node (by decide +kernel) q6_30_ok q6_31_ok))))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_32_ok q6_33_ok) (every_node (by decide +kernel) q6_34_ok q6_35_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_36_ok q6_37_ok) (every_node (by decide +kernel) q6_38_ok q6_39_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_40_ok q6_41_ok) (every_node (by decide +kernel) q6_42_ok q6_43_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_44_ok q6_45_ok) (every_node (by decide +kernel) q6_46_ok q6_47_ok)))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_48_ok q6_49_ok) (every_node (by decide +kernel) q6_50_ok q6_51_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_52_ok q6_53_ok) (every_node (by decide +kernel) q6_54_ok q6_55_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_56_ok q6_57_ok) (every_node (by decide +kernel) q6_58_ok q6_59_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_60_ok q6_61_ok) (every_node (by decide +kernel) q6_62_ok q6_63_ok)))))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_64_ok q6_65_ok) (every_node (by decide +kernel) q6_66_ok q6_67_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_68_ok q6_69_ok) (every_node (by decide +kernel) q6_70_ok q6_71_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_72_ok q6_73_ok) (every_node (by decide +kernel) q6_74_ok q6_75_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_76_ok q6_77_ok) (every_node (by decide +kernel) q6_78_ok q6_79_ok)))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_80_ok q6_81_ok) (every_node (by decide +kernel) q6_82_ok q6_83_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_84_ok q6_85_ok) (every_node (by decide +kernel) q6_86_ok q6_87_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_88_ok q6_89_ok) (every_node (by decide +kernel) q6_90_ok q6_91_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_92_ok q6_93_ok) (every_node (by decide +kernel) q6_94_ok q6_95_ok))))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_96_ok q6_97_ok) (every_node (by decide +kernel) q6_98_ok q6_99_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_100_ok q6_101_ok) (every_node (by decide +kernel) q6_102_ok q6_103_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_104_ok q6_105_ok) (every_node (by decide +kernel) q6_106_ok q6_107_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_108_ok q6_109_ok) (every_node (by decide +kernel) q6_110_ok q6_111_ok)))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_112_ok q6_113_ok) (every_node (by decide +kernel) q6_114_ok q6_115_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_116_ok q6_117_ok) (every_node (by decide +kernel) q6_118_ok q6_119_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_120_ok q6_121_ok) (every_node (by decide +kernel) q6_122_ok q6_123_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q6_124_ok q6_125_ok) (every_node (by decide +kernel) q6_126_ok q6_127_ok)))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_0_ok : everyKey (validate frontier 7) q7_0 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_1_ok : everyKey (validate frontier 7) q7_1 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_2_ok : everyKey (validate frontier 7) q7_2 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_3_ok : everyKey (validate frontier 7) q7_3 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_4_ok : everyKey (validate frontier 7) q7_4 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_5_ok : everyKey (validate frontier 7) q7_5 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_6_ok : everyKey (validate frontier 7) q7_6 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_7_ok : everyKey (validate frontier 7) q7_7 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_8_ok : everyKey (validate frontier 7) q7_8 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_9_ok : everyKey (validate frontier 7) q7_9 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_10_ok : everyKey (validate frontier 7) q7_10 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_11_ok : everyKey (validate frontier 7) q7_11 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_12_ok : everyKey (validate frontier 7) q7_12 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_13_ok : everyKey (validate frontier 7) q7_13 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_14_ok : everyKey (validate frontier 7) q7_14 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_15_ok : everyKey (validate frontier 7) q7_15 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_16_ok : everyKey (validate frontier 7) q7_16 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_17_ok : everyKey (validate frontier 7) q7_17 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_18_ok : everyKey (validate frontier 7) q7_18 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_19_ok : everyKey (validate frontier 7) q7_19 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_20_ok : everyKey (validate frontier 7) q7_20 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_21_ok : everyKey (validate frontier 7) q7_21 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_22_ok : everyKey (validate frontier 7) q7_22 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_23_ok : everyKey (validate frontier 7) q7_23 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_24_ok : everyKey (validate frontier 7) q7_24 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_25_ok : everyKey (validate frontier 7) q7_25 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_26_ok : everyKey (validate frontier 7) q7_26 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_27_ok : everyKey (validate frontier 7) q7_27 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_28_ok : everyKey (validate frontier 7) q7_28 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_29_ok : everyKey (validate frontier 7) q7_29 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_30_ok : everyKey (validate frontier 7) q7_30 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q7_31_ok : everyKey (validate frontier 7) q7_31 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem tier7_ok : everyKey (validate frontier 7) tier7 = true :=
  (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q7_0_ok q7_1_ok) (every_node (by decide +kernel) q7_2_ok q7_3_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q7_4_ok q7_5_ok) (every_node (by decide +kernel) q7_6_ok q7_7_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q7_8_ok q7_9_ok) (every_node (by decide +kernel) q7_10_ok q7_11_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q7_12_ok q7_13_ok) (every_node (by decide +kernel) q7_14_ok q7_15_ok)))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q7_16_ok q7_17_ok) (every_node (by decide +kernel) q7_18_ok q7_19_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q7_20_ok q7_21_ok) (every_node (by decide +kernel) q7_22_ok q7_23_ok))) (every_node (by decide +kernel) (every_node (by decide +kernel) (every_node (by decide +kernel) q7_24_ok q7_25_ok) (every_node (by decide +kernel) q7_26_ok q7_27_ok)) (every_node (by decide +kernel) (every_node (by decide +kernel) q7_28_ok q7_29_ok) (every_node (by decide +kernel) q7_30_ok q7_31_ok)))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q8_0_ok : everyKey (validate frontier 8) q8_0 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q8_1_ok : everyKey (validate frontier 8) q8_1 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q8_2_ok : everyKey (validate frontier 8) q8_2 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q8_3_ok : everyKey (validate frontier 8) q8_3 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem tier8_ok : everyKey (validate frontier 8) tier8 = true :=
  (every_node (by decide +kernel) (every_node (by decide +kernel) q8_0_ok q8_1_ok) (every_node (by decide +kernel) q8_2_ok q8_3_ok))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem q9_0_ok : everyKey (validate frontier 9) q9_0 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 40000000 in
theorem tier9_ok : everyKey (validate frontier 9) tier9 = true :=
  q9_0_ok

theorem frontier_ok (k : ℕ) (hk : k ≤ 9) : everyKey (validate frontier k) (frontier k) = true := by
  interval_cases k
  exacts [tier0_ok, tier1_ok, tier2_ok, tier3_ok, tier4_ok, tier5_ok, tier6_ok, tier7_ok, tier8_ok, tier9_ok]

theorem root_checked : lookupKey (pack (canon inputsS)) (frontier 9) = true := by decide +kernel

theorem small_impossible {k : ℕ} (hk : k ≤ 9) (h : build basicOpsS goalS k inputsS.toFinset) : False := by
  obtain ⟨s, hsub, hl⟩ := compress h
  have hset := all_inputsS hsub hl
  have hl' : live basicOpsS goalS 9 (canon inputsS).toFinset := by
    rw [canon_toFinset, ← hset]
    exact extend_live hk hl
  exact table_sound frontier_ok (by decide) (canon_nodup inputs_nodupS) root_checked hl'

def coords (b : Bool) : List (Fin 25) :=
  if b then [3, 4, 5, 6, 9, 16, 19, 21, 23, 0, 1, 8, 15, 18, 20, 24]
  else [3, 4, 5, 7, 9, 17, 19, 22, 23, 0, 2, 8, 15, 18, 20, 24]

def project (b : Bool) (w : W) : V :=
  (BitVec.ofBoolListLE ((coords b).map fun j => w.getLsbD j.val)).cast (by
    simp only [List.length_map]
    cases b <;> decide)

theorem coords_length (b : Bool) : (coords b).length = 16 := by cases b <;> decide

theorem project_bit (b : Bool) (w : W) (i : ℕ) (h : i < 16) :
    (project b w).getLsbD i = w.getLsbD ((coords b).getD i 0).val := by
  have hi : i < (coords b).length := by simpa only [coords_length] using h
  simp [project, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem project_and (b : Bool) (x y : W) : project b (x &&& y) = project b x &&& project b y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_and, project_bit _ _ _ hi]

theorem project_or (b : Bool) (x y : W) : project b (x ||| y) = project b x ||| project b y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_or, project_bit _ _ _ hi]

def projectSet (b : Bool) (s : Finset W) : Finset V := (s.image (project b)).erase 0

theorem project_mem {b : Bool} {s : Finset W} {x : W} (hx : x ∈ s) (hn : project b x ≠ 0) :
    project b x ∈ projectSet b s :=
  Finset.mem_erase.mpr ⟨hn, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

theorem projectSet_insert (b : Bool) (s : Finset W) (z : W) :
    projectSet b (insert z s) =
      if project b z = 0 then projectSet b s else insert (project b z) (projectSet b s) := by
  ext w
  simp only [projectSet, Finset.image_insert, Finset.mem_erase, Finset.mem_insert]
  split <;> simp only [Finset.mem_erase, Finset.mem_insert] <;> grind

theorem projectSet_skip {b : Bool} {s : Finset W} {z : W}
    (h : project b z = 0 ∨ project b z ∈ projectSet b s) :
    projectSet b (insert z s) = projectSet b s := by
  rw [projectSet_insert]
  split
  · rfl
  · rename_i hn
    exact Finset.insert_eq_of_mem (h.resolve_left hn)

theorem project_inputs (b : Bool) : projectSet b inputs.toFinset = inputsS.toFinset := by
  cases b <;> decide +kernel

theorem project_goal (b : Bool) : project b goal = goalS := by cases b <;> decide +kernel

theorem goalS_nonzero : goalS ≠ 0 := by decide +kernel

abbrev Comb := W × W × W

def trail : Finset W → List Comb → Prop
  | s, [] => goal ∈ s
  | s, g :: gs => g.1 ∈ s ∧ g.2.1 ∈ s ∧ g.1 ≠ g.2.1 ∧ g.2.2 ∈ basicOps g.1 g.2.1 ∧
      trail (insert g.2.2 s) gs

theorem exists_trail {k : ℕ} {s : Finset W} (h : build basicOps goal k s) :
    ∃ tr, tr.length ≤ k ∧ trail s tr := by
  induction k generalizing s with
  | zero => exact ⟨[], Nat.le_refl _, h⟩
  | succ k ih =>
    rcases h with he | ⟨a, ha, b, hb, hab, z, hz, h⟩
    · obtain ⟨tr, ht, hp⟩ := ih he
      exact ⟨tr, by omega, hp⟩
    · obtain ⟨tr, ht, hp⟩ := ih h
      exact ⟨(a, b, z) :: tr, by simpa only [List.length_cons] using Nat.succ_le_succ ht,
        ha, hb, hab, hz, hp⟩

theorem trail_build {s : Finset W} {tr : List Comb} (h : trail s tr) :
    build basicOps goal tr.length s := by
  induction tr generalizing s with
  | nil => exact h
  | cons g gs ih =>
    obtain ⟨ha, hb, hn, hz, ht⟩ := h
    exact .inr ⟨_, ha, _, hb, hn, _, hz, ih ht⟩

def uses (x : W) (g : Comb) : Prop := g.1 = x ∨ g.2.1 = x

theorem trail_drop_unused {x : W} (hx : goal ≠ x) {s : Finset W} {tr : List Comb}
    (h : trail (insert x s) tr) (hno : ∀ g ∈ tr, ¬ uses x g) : trail s tr := by
  induction tr generalizing s with
  | nil => exact (Finset.mem_insert.mp h).resolve_left hx
  | cons g gs ih =>
    obtain ⟨ha, hb, hn, hz, ht⟩ := h
    obtain ⟨hna, hnb⟩ : g.1 ≠ x ∧ g.2.1 ≠ x := by simpa [uses, not_or] using hno g (by simp)
    refine ⟨(Finset.mem_insert.mp ha).resolve_left hna, (Finset.mem_insert.mp hb).resolve_left hnb,
      hn, hz, ih ?_ (fun c hc => hno c (List.mem_cons_of_mem _ hc))⟩
    rw [Finset.insert_comm]
    exact ht

theorem trail_uses {x : W} (hx : x ∈ inputs.toFinset) (hg : goal ≠ x)
    {tr : List Comb} (ht : trail inputs.toFinset tr) : ∃ g ∈ tr, uses x g := by
  by_contra! hno
  have ht' : trail ((inputs.toFinset).erase x) tr :=
    trail_drop_unused hg (by simpa only [Finset.insert_erase hx] using ht) hno
  obtain ⟨s, hsub, hs⟩ := compress (trail_build ht')
  have eq := all_inputs (hsub.trans (Finset.erase_subset _ _)) hs
  have he : x ∈ s := by rwa [eq]
  exact (Finset.mem_erase.mp (hsub he)).1 rfl

def paid (b : Bool) (g : Comb) : Bool := project b g.1 != 0 && project b g.2.1 != 0

theorem project_trail (b : Bool) {s : Finset W} {tr : List Comb} (ht : trail s tr) :
    build basicOpsS goalS (tr.filter (paid b)).length (projectSet b s) := by
  induction tr generalizing s with
  | nil =>
    change goalS ∈ projectSet b s
    rw [← project_goal b]
    exact project_mem ht (by rw [project_goal]; exact goalS_nonzero)
  | cons g gs ih =>
    obtain ⟨a, c, z⟩ := g
    obtain ⟨ha, hc, _, hz, ht⟩ := ht
    have htail := ih ht
    have hop : project b z = project b a &&& project b c ∨
        project b z = project b a ||| project b c := by
      simp [basicOps, ops] at hz
      rcases hz with rfl | rfl
      · exact .inl (project_and b a c)
      · exact .inr (project_or b a c)
    have hm {x : W} (hx : x ∈ s) : project b x = 0 ∨ project b x ∈ projectSet b s :=
      if hn : project b x = 0 then .inl hn else .inr (project_mem hx hn)
    by_cases hza : project b a = 0
    · have hskip : project b z = 0 ∨ project b z ∈ projectSet b s := by
        rcases hop with h | h
        · left; simpa [hza] using h
        · have hzero : (0 : V) ||| project b c = project b c := BitVec.zero_or
          rw [h, hza, hzero]; exact hm hc
      rw [projectSet_skip hskip] at htail
      simpa [List.filter_cons, paid, hza] using htail
    by_cases hzc : project b c = 0
    · have hskip : project b z = 0 ∨ project b z ∈ projectSet b s := by
        rcases hop with h | h
        · left; simpa [hzc] using h
        · have hzero : project b a ||| (0 : V) = project b a := BitVec.or_zero
          rw [h, hzc, hzero]; exact hm ha
      rw [projectSet_skip hskip] at htail
      simpa [List.filter_cons, paid, hza, hzc] using htail
    have hp : paid b (a, c, z) = true := by
      simp only [paid, Prod.fst, Prod.snd, Bool.and_eq_true, bne_iff_ne]
      exact ⟨hza, hzc⟩
    simp only [List.filter_cons, hp, ite_true, List.length_cons]
    by_cases hzz : project b z = 0
    · rw [projectSet_skip (.inl hzz)] at htail
      exact .inl htail
    by_cases he : project b a = project b c
    · have hval : project b z = project b a := by
        rcases hop with h | h <;> simpa [← he] using h
      have hskip : project b z ∈ projectSet b s := by rw [hval]; exact project_mem ha hza
      rw [projectSet_skip (.inr hskip)] at htail
      exact .inl htail
    · rw [projectSet_insert, if_neg hzz] at htail
      refine .inr ⟨_, project_mem ha hza, _, project_mem hc hzc, he, _, ?_, htail⟩
      simpa [basicOpsS, opsS] using hop

def rowClone : W := 31744

def colClone : Bool → W
  | false => 2164802
  | true => 4329604

theorem clone_mem (b : Bool) : colClone b ∈ inputs.toFinset := by cases b <;> decide +kernel

theorem clone_ne (b : Bool) : goal ≠ colClone b := by cases b <;> decide +kernel

theorem project_drops (b : Bool) : project b rowClone = 0 ∧ project b (colClone b) = 0 := by
  cases b <;> decide +kernel

theorem choose_drop {g : Comb} (h : uses rowClone g) : ∃ b, ¬ uses (colClone b) g := by
  by_contra! hno
  have ha := hno false
  have hb := hno true
  have e₁ : rowClone ≠ colClone false := by decide
  have e₂ : rowClone ≠ colClone true := by decide
  have e₃ : colClone false ≠ colClone true := by decide
  simp only [uses] at h ha hb
  grind

theorem not_paid {b : Bool} {g : Comb} {x : W} (h : uses x g) (hx : project b x = 0) :
    paid b g = false := by
  rcases h with h | h <;> simp [paid, h, hx]

theorem two_distinct {α : Type} {l : List α} {a c : α} (ha : a ∈ l) (hc : c ∈ l) (hne : a ≠ c) :
    2 ≤ l.length := by
  cases l with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil => simp_all
    | cons y ys => simp

theorem trim_trail {tr : List Comb} (ht : trail inputs.toFinset tr) :
    ∃ b, (tr.filter (paid b)).length + 2 ≤ tr.length := by
  obtain ⟨g, hg, hrow⟩ := trail_uses (x := rowClone) (by decide) (by decide) ht
  obtain ⟨b, hnc⟩ := choose_drop hrow
  obtain ⟨c, hc, hcol⟩ := trail_uses (clone_mem b) (clone_ne b) ht
  have hne : g ≠ c := fun eq => hnc (eq.symm ▸ hcol)
  obtain ⟨hd₁, hd₂⟩ := project_drops b
  have hg' : g ∈ tr.filter (fun g => !(paid b g)) := by simp [hg, not_paid hrow hd₁]
  have hc' : c ∈ tr.filter (fun g => !(paid b g)) := by simp [hc, not_paid hcol hd₂]
  have htwo := two_distinct hg' hc' hne
  refine ⟨b, ?_⟩
  have hlen := List.length_eq_length_filter_add (l := tr) (paid b)
  omega

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 11)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨tr, hk, ht⟩ := exists_trail (get_build C hm hr)
  obtain ⟨b, hb⟩ := trim_trail ht
  have hs' : C.gates.length ≤ 11 := hs
  have h := project_trail b ht
  rw [project_inputs] at h
  exact small_impossible (by omega) h

end PEqualNP.Outside.L_meta_64239

theorem PEqualNP.Outside.L_meta_64239 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18130183 (5 * i.val + j.val)) C) := by
  exact fun ⟨C, hm, _, hs, hr⟩ => PEqualNP.Outside.L_meta_64239.no_small C hm hs hr
