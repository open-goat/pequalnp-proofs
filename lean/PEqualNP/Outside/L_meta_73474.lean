import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73474

-- Live-wire compilation and cut search adapted from L_meta_61581.lean
-- at 585136f7cbcdba904750b4d68b2022e30ce049a8, under Apache-2.0.
-- That file credits Bastian Milan, L_meta_6343.lean, PR 12547,
-- via L_meta_20636.lean, for the live-wire reduction.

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

abbrev W := BitVec 300

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 150 := ((x >>> 150) &&& ~~~x).setWidth 150

def cuts (ws : List W) : BitVec 150 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 150) ++ (0 : BitVec 150)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0xfffffffc0300c0300c0300c0300c0300c0300c0300c03, 0xfffff000000001c0701c0701c0701c0701c0701c0701c0701c, 0xfffff0000000000000e0380e0380e0380e0380e0380e0380e0380e0, 0xffffffffff0000000000000000010040100401004010040100401004010040100, 0xffffffffff00000000000000000000000000020080200802008020080200802008020080200, 0x3ff00000003ff003ff003ff00000ffc0000000000000000000000000000000000000, 0xffc0000000ffc000000000000003ff0002409024090240902409024090240902409024, 0x3ff00000003ff000000000000000ffc000004812048120481204812048120481204812048, 0xffc0000000ffc00ffc00000000020180601806018060180601806018060180601, 0xffc000000000000000000000000000000000019264992649926499264992649926499264992]

def inputs : List W := rawInputs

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

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 150) (w : W) : Prop :=
  w.getLsbD (150 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 150) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (150 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (150 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 150, differs i goal := by
  unfold differs
  decide +kernel

theorem cuts_spec (ws : List W) (i : Fin 150) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 300 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 150)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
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

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 300 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 300) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 300) :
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
    · exact ⟨BitVec.allOnes 300, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 300 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 300 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 300 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 300 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 300) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 300 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def cached (k : ℕ) : Bool := (k == 5) || (k == 7) || (k == 9)

def canon (l : List W) : List W := l.insertionSort (fun a b => a.toNat ≤ b.toNat)

theorem canon_perm (l : List W) : (canon l).Perm l := List.perm_insertionSort _ l

theorem canon_toFinset (l : List W) : (canon l).toFinset = l.toFinset := by
  ext v
  simp only [List.mem_toFinset]
  exact (canon_perm l).mem_iff

theorem canon_nodup {l : List W} (h : l.Nodup) : (canon l).Nodup := (canon_perm l).nodup_iff.mpr h

theorem canon_length (l : List W) : (canon l).length = l.length := (canon_perm l).length_eq

def canonB (c : Bool) (l : List W) : List W := if c then canon l else l

theorem canonB_toFinset (c : Bool) (l : List W) : (canonB c l).toFinset = l.toFinset := by
  cases c
  · rfl
  · exact canon_toFinset l

theorem canonB_nodup {c : Bool} {l : List W} (h : l.Nodup) : (canonB c l).Nodup := by
  cases c
  · exact h
  · exact canon_nodup h

theorem canonB_length (c : Bool) (l : List W) : (canonB c l).length = l.length := by
  cases c
  · rfl
  · exact canon_length l

def ltL : List W → List W → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a.toNat < b.toNat) || (a == b && ltL as bs)

inductive Tbl where
  | leaf : Tbl
  | node : Tbl → List W → ℕ → Tbl → Tbl

def Tbl.find : Tbl → List W → Option ℕ
  | .leaf, _ => none
  | .node l key k r, ws => if ws == key then some k else if ltL ws key then l.find ws else r.find ws

def Tbl.entries : Tbl → List (List W × ℕ)
  | .leaf => []
  | .node l ws k r => (ws, k) :: (l.entries ++ r.entries)

theorem Tbl.find_mem : ∀ (t : Tbl) (ws : List W) (k : ℕ),
    t.find ws = some k → (ws, k) ∈ t.entries := by
  intro t
  induction t with
  | leaf => simp [Tbl.find]
  | node l key n r ihl ihr =>
    intro ws k h
    by_cases he : ws = key
    · subst ws
      simp [Tbl.find] at h
      subst k
      simp [Tbl.entries]
    · simp only [Tbl.find, beq_iff_eq, if_neg he] at h
      split at h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihl _ _ h))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihr _ _ h))

def memB (w : W) : List W → Bool
  | [] => false
  | a :: as => a == w || memB w as

theorem memB_iff (w : W) (l : List W) : memB w l = true ↔ w ∈ l := by
  induction l with
  | nil => simp [memB]
  | cons a as ih =>
    simp only [memB, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact .inl h.symm
      · exact .inr h
    · rintro (h | h)
      · exact .inl h.symm
      · exact .inr h

def nodupB : List W → Bool
  | [] => true
  | a :: as => !memB a as && nodupB as

theorem nodupB_iff (l : List W) : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons a as ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hm => ?_, h2⟩
      rw [(memB_iff a as).mpr hm] at h1
      exact Bool.noConfusion h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      cases hb : memB a as with
      | false => rfl
      | true => exact absurd ((memB_iff a as).mp hb) h1

def dispatchC (cb : Bool) (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (canonB cb (w :: r))) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (canonB cb (w :: a :: r))) ||
                       ((v ||| sep b == -1) && next (extra - 1) (canonB cb (w :: b :: r))))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (canonB cb (w :: a :: b :: r)))

theorem dispatchC_complete {cb : Bool} {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (canonB cb (z :: kept)) = true) :
    dispatchC cb extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

def knownT (T : Tbl) (ws : List W) (k : ℕ) : Bool :=
  cached (k) && (match T.find ws with
    | some k' => decide (k ≤ k')
    | none => false)

theorem knownT_spec {T : Tbl} {ws : List W} {k : ℕ} (h : knownT T ws k = true) :
    ∃ k', T.find ws = some k' ∧ k ≤ k' := by
  unfold knownT at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, h2⟩ := h
  cases hf : T.find ws with
  | none => rw [hf] at h2; simp at h2
  | some k' => rw [hf] at h2; exact ⟨k', rfl, by simpa using h2⟩

def optT (T : Tbl) : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
      (!(knownT T ws (k + 1)) && (pairs ws).any (fun (a, b, r) => dispatchC (cached (k)) extra (optT T k) a b r))

def expT (T : Tbl) (k extra : ℕ) (ws : List W) : Bool :=
  ws == [goal] || (pairs ws).any (fun (a, b, r) => dispatchC (cached (k - 1)) extra (optT T (k - 1)) a b r)

def chk (T : Tbl) (e : List W × ℕ) : Bool :=
  decide (1 ≤ e.2) && nodupB e.1 && decide (e.1.length ≤ e.2 + 1) && !(expT T e.2 (e.2 + 1 - e.1.length) e.1)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem expand_dead {T : Tbl} {cb : Bool} {j K0 extra : ℕ} {ws : List W}
    (hS : ∀ (e : ℕ) (c : List W), c.Nodup → e + c.length = K0 + 1 → optT T K0 e c = false →
      ¬ live basicOps goal j c.toFinset)
    (hne : ws ≠ [goal]) (hn : ws.Nodup) (room : extra + ws.length = K0 + 2)
    (hjK : j ≤ K0)
    (hany : (pairs ws).any (fun (a, b, r) => dispatchC cb extra (optT T K0) a b r) = false) :
    ¬ live basicOps goal (j + 1) ws.toFinset := by
  intro h
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact hne (singleton_list hn done)
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (hmem : (a, b, r) ∈ pairs ws) (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) : False := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps goal j (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      have hfalse : dispatchC cb extra (optT T K0) a b r = false := by
        have hx := List.any_eq_false.mp hany (a, b, r) hmem
        simpa using hx
      have hchild : optT T K0 (K0 - kept.length) (canonB cb (z :: kept)) = false := by
        cases hv : optT T K0 (K0 - kept.length) (canonB cb (z :: kept)) with
        | false => rfl
        | true =>
          have ht := dispatchC_complete (cb := cb) (k := K0) (extra := extra) (optT T K0) hop hk (by omega) (by omega)
            (cuts_full hl) hv
          rw [ht] at hfalse
          exact Bool.noConfusion hfalse
      have hroom : (K0 - kept.length) + (canonB cb (z :: kept)).length = K0 + 1 := by
        rw [canonB_length, List.length_cons]; omega
      have hdead := hS (K0 - kept.length) (canonB cb (z :: kept)) (canonB_nodup hnd) hroom hchild
      apply hdead
      rw [canonB_toFinset]; exact hl
    rcases hm with direct | swap
    · exact go direct hp hs hz
    · exact go swap (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)

theorem table_sound {T : Tbl} (hv : ∀ e ∈ T.entries, chk T e = true) :
    ∀ j : ℕ,
      (∀ (K' e : ℕ) (c : List W), j ≤ K' → c.Nodup → e + c.length = K' + 1 →
          optT T K' e c = false → ¬ live basicOps goal j c.toFinset) ∧
      (∀ (ws : List W) (k : ℕ), (ws, k) ∈ T.entries → j ≤ k → ¬ live basicOps goal j ws.toFinset) := by
  have entry : ∀ (ws : List W) (k : ℕ), (ws, k) ∈ T.entries →
      1 ≤ k ∧ ws.Nodup ∧ ws.length ≤ k + 1 ∧ expT T k (k + 1 - ws.length) ws = false := by
    intro ws k hmem
    have hchk := hv _ hmem
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hchk
    exact ⟨h1, (nodupB_iff ws).mp h2, h3, h4⟩
  intro j
  induction j with
  | zero =>
    constructor
    · intro K' e c _ hn _ hopt hl
      have hc : c = [goal] := singleton_list hn hl
      rw [hc] at hopt
      cases K' <;> simp [optT] at hopt
    · intro ws k hmem _ hl
      obtain ⟨_, hn, _, h4⟩ := entry ws k hmem
      have hc : ws = [goal] := singleton_list hn hl
      rw [hc] at h4
      simp [expT] at h4
  | succ j ih =>
    obtain ⟨ihS, _⟩ := ih
    have hQ : ∀ (ws : List W) (k : ℕ), (ws, k) ∈ T.entries → j + 1 ≤ k →
        ¬ live basicOps goal (j + 1) ws.toFinset := by
      intro ws k hmem hjk
      obtain ⟨h1, hn, h3, h4⟩ := entry ws k hmem
      obtain ⟨K0, hK0⟩ : ∃ K0, k = K0 + 1 := ⟨k - 1, by omega⟩
      rw [hK0] at h4 h3 hjk
      simp only [expT, Bool.or_eq_false_iff, Nat.add_sub_cancel] at h4
      obtain ⟨hne, hany⟩ := h4
      exact expand_dead (fun e c hcn hroom hopt => ihS K0 e c (by omega) hcn hroom hopt)
        (by simpa using hne) hn (by omega) (by omega) hany
    refine ⟨?_, hQ⟩
    intro K' e c hjK hn hroom hopt
    obtain ⟨K0, hK0⟩ : ∃ K0, K' = K0 + 1 := ⟨K' - 1, by omega⟩
    rw [hK0] at hopt hroom hjK
    simp only [optT, Bool.or_eq_false_iff] at hopt
    obtain ⟨hne, hrest⟩ := hopt
    cases hk : knownT T c (K0 + 1) with
    | true =>
      obtain ⟨k'', hf, hle⟩ := knownT_spec hk
      exact hQ c k'' (T.find_mem c k'' hf) (by omega)
    | false =>
      rw [hk] at hrest
      have hany : (pairs c).any (fun (a, b, r) => dispatchC (cached (K0)) e (optT T K0) a b r) = false := by
        simpa using hrest
      exact expand_dead (fun e' c' hcn hroom' hopt' => ihS K0 e' c' (by omega) hcn hroom' hopt')
        (by simpa using hne) hn (by omega) (by omega) hany

theorem all_of_chunks {β : Type} (F : β → Bool) (n : ℕ) : ∀ (m : ℕ) (L : List β), L.length ≤ n * m →
    (∀ j < m, ((L.drop (n * j)).take n).all F = true) → L.all F = true := by
  intro m
  induction m with
  | zero =>
    intro L hl _
    have h0 : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [h0]
  | succ m ih =>
    intro L hl h
    rw [← List.take_append_drop n L, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (L.drop n) ?_ ?_⟩
    · rw [List.length_drop]
      rw [Nat.mul_succ] at hl
      generalize n * m = t at *
      omega
    · intro j hj
      have e : List.drop (n * j) (List.drop n L) = List.drop (n * (j + 1)) L := by
        rw [List.drop_drop]
        congr 1
        ring
      rw [e]
      exact h (j + 1) (by omega)


def w0 : W := 0xfffff0000000000000000000000000000000000000000
def w1 : W := 0xfffffffc0300c0300c0300c0300c0300c0300c0300c03
def w2 : W := 0xffc00000000000000000000000000000000000000000000000
def w3 : W := 0xfffff000000001c0701c0701c0701c0701c0701c0701c0701c
def w4 : W := 0xffc0000000000000000000000000000000000000000000000000000
def w5 : W := 0xffc00ffc00000000000000000000000000000000000000000000000
def w6 : W := 0xffc00fffff000000001c0701c0701c0701c0701c0701c0701c0701c
def w7 : W := 0xfffff0000000000000e0380e0380e0380e0380e0380e0380e0380e0
def w8 : W := 0xfffffffc0000000000e0380e0380e0380e0380e0380e0380e0380e0
def w9 : W := 0xffffffffff00000000fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w10 : W := 0xffc0000000ffc00ffc00000000000000000000000000000000000000000000000
def w11 : W := 0xffc0000000ffc00ffc00000000020180601806018060180601806018060180601
def w12 : W := 0xffc0000000ffc00ffc00fffff0020180601806018060180601806018060180601
def w13 : W := 0xffc0000000ffc00ffc00fffffffe0380e0380e0380e0380e0380e0380e0380e03
def w14 : W := 0xffffffffff0000000000000000010040100401004010040100401004010040100
def w15 : W := 0xffffffffff0000000000fffff0010040100401004010040100401004010040100
def w16 : W := 0xffffffffff0000000000fffffffd0340d0340d0340d0340d0340d0340d0340d03
def w17 : W := 0xffffffffff00000ffc00000000010040100401004010040100401004010040100
def w18 : W := 0xffffffffff00000fffff000000011c4711c4711c4711c4711c4711c4711c4711c
def w19 : W := 0xffffffffffffc0000000000000010040100401004010040100401004010040100
def w20 : W := 0xffffffffffffc00ffc00000000010040100401004010040100401004010040100
def w21 : W := 0xfffffffffffffff0000000000001e0781e0781e0781e0781e0781e0781e0781e0
def w22 : W := 0xffffffffffffffffffff00000001fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc
def w23 : W := 0x3ff00000003ff003ff003ff00000ffc0000000000000000000000000000000000000
def w24 : W := 0x3ff00000003ff003ff003fffffffffc0000000000000000000000000000000000000
def w25 : W := 0x3ff00000003ff003ff003fffffffffc0300c0300c0300c0300c0300c0300c0300c03
def w26 : W := 0x3ff00000003ff003fffffff00000ffc0000000000000000000000000000000000000
def w27 : W := 0x3ff00000003ff003fffffff00000ffc1c0701c0701c0701c0701c0701c0701c0701c
def w28 : W := 0x3ff00000003fffffff003ff00000ffc0000000000000000000000000000000000000
def w29 : W := 0x3ff00000003fffffff003ff00000ffce0380e0380e0380e0380e0380e0380e0380e0
def w30 : W := 0x3ff00000003ffffffffffff00000ffc0000000000000000000000000000000000000
def w31 : W := 0x3ff00000003ffffffffffff00000ffcfc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w32 : W := 0x3ffffc00003ffffffffffff00000ffc0000000000000000000000000000000000000
def w33 : W := 0x3ffffc00003ffffffffffff00000ffe0180601806018060180601806018060180601
def w34 : W := 0x3ffffc00003fffffffffffffffffffe0380e0380e0380e0380e0380e0380e0380e03
def w35 : W := 0x3ffffffffffff003ff003ff00000ffd0040100401004010040100401004010040100
def w36 : W := 0xffc0000000ffc000000000000003ff0002409024090240902409024090240902409024
def w37 : W := 0xffc0000000ffc0000000ffc00003ff0002409024090240902409024090240902409024
def w38 : W := 0xffc0000000ffc0000000fffff003ff0003c0f03c0f03c0f03c0f03c0f03c0f03c0f03c
def w39 : W := 0xffc0000000ffc00ffc0000000003ff0002409024090240902409024090240902409024
def w40 : W := 0xffc0000000ffc00ffc00ffc00003ff0002409024090240902409024090240902409024
def w41 : W := 0xffc0000000ffc00ffc00fffff003ff0003c0f03c0f03c0f03c0f03c0f03c0f03c0f03c
def w42 : W := 0xffc0000000ffc00fffff00000003ff000e4390e4390e4390e4390e4390e4390e4390e4
def w43 : W := 0xffc0000000ffc00fffffffc00003ff000e4390e4390e4390e4390e4390e4390e4390e4
def w44 : W := 0xffc0000000ffc00ffffffffff003ff000fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w45 : W := 0xfffff00000fffff003ff003ff003ffffc2409024090240902409024090240902409024
def w46 : W := 0xfffff00000fffff003fffffff003ffffc3c0f03c0f03c0f03c0f03c0f03c0f03c0f03c
def w47 : W := 0xfffff00000ffffffffff003ff003ffffce4390e4390e4390e4390e4390e4390e4390e4
def w48 : W := 0xfffff00000fffffffffffffff003ffffcfc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w49 : W := 0x3ff00000003ff000000000000000ffc000004812048120481204812048120481204812048
def w50 : W := 0x3ff00000003ff0000000000ffc00ffc000004812048120481204812048120481204812048
def w51 : W := 0x3ff00000003ff0000000000fffffffc000005c1705c1705c1705c1705c1705c1705c1705c
def w52 : W := 0x3ff00000003ff00000ffc0000000ffc000004812048120481204812048120481204812048
def w53 : W := 0x3ff00000003ff00000ffc00ffc00ffc000004812048120481204812048120481204812048
def w54 : W := 0x3ff00000003ff00000ffc00fffffffc000005c1705c1705c1705c1705c1705c1705c1705c
def w55 : W := 0x3ff00000003ff00000fffff00000ffc00000e83a0e83a0e83a0e83a0e83a0e83a0e83a0e8
def w56 : W := 0x3ff00000003ff00000fffffffc00ffc00000e83a0e83a0e83a0e83a0e83a0e83a0e83a0e8
def w57 : W := 0x3ff00000003ff00000ffffffffffffc00000fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w58 : W := 0x3ff003ff003ff003ff003ff003ffffc00ffc4812048120481204812048120481204812048
def w59 : W := 0x3ff003ff003ff003ff003fffffffffc00ffc5c1705c1705c1705c1705c1705c1705c1705c
def w60 : W := 0x3ff003ff003ff003fffffff003ffffc00ffce83a0e83a0e83a0e83a0e83a0e83a0e83a0e8
def w61 : W := 0x3ff003ff003ff003ffffffffffffffc00ffcfc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w62 : W := 0x3ffffc00003ffffc000000000000fffff0006c1b06c1b06c1b06c1b06c1b06c1b06c1b06c
def w63 : W := 0x3ffffc00003ffffc0000000ffc00fffff0006c1b06c1b06c1b06c1b06c1b06c1b06c1b06c
def w64 : W := 0x3ffffc00003ffffc0000000ffffffffff0007c1f07c1f07c1f07c1f07c1f07c1f07c1f07c
def w65 : W := 0x3ffffc00003ffffc00ffc0000000fffff0006c1b06c1b06c1b06c1b06c1b06c1b06c1b06c
def w66 : W := 0x3ffffc00003ffffc00ffc00ffc00fffff0006c1b06c1b06c1b06c1b06c1b06c1b06c1b06c
def w67 : W := 0x3ffffc00003ffffc00ffc00ffffffffff0007c1f07c1f07c1f07c1f07c1f07c1f07c1f07c
def w68 : W := 0x3ffffc00003ffffc00fffff00000fffff000ec3b0ec3b0ec3b0ec3b0ec3b0ec3b0ec3b0ec
def w69 : W := 0x3ffffc00003ffffc00fffffffc00fffff000ec3b0ec3b0ec3b0ec3b0ec3b0ec3b0ec3b0ec
def w70 : W := 0x3ffffc00003ffffc00fffffffffffffff000fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w71 : W := 0x3fffffff003fffffff003ff003fffffffffc6c1b06c1b06c1b06c1b06c1b06c1b06c1b06c
def w72 : W := 0x3fffffff003fffffff003ffffffffffffffc7c1f07c1f07c1f07c1f07c1f07c1f07c1f07c
def w73 : W := 0x3fffffff003ffffffffffff003fffffffffcec3b0ec3b0ec3b0ec3b0ec3b0ec3b0ec3b0ec
def w74 : W := 0x3fffffff003ffffffffffffffffffffffffcfc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w75 : W := 0xffc000000000000000000000000000000000000000000000000000000000000000000000000
def w76 : W := 0xffc000000000000000000000000000000000019264992649926499264992649926499264992
def w77 : W := 0xffc000000000000000000000000000fffff0019264992649926499264992649926499264992
def w78 : W := 0xffc000000000000000000000000000fffffffc0300c0300c0300c0300c0300c0300c0300c03
def w79 : W := 0xffc000000000000000000000000000fffffffd9364d9364d9364d9364d9364d9364d9364d93
def w80 : W := 0xffc0000000000000000000000ffc00000000000000000000000000000000000000000000000
def w81 : W := 0xffc0000000000000000000000ffc00000000019264992649926499264992649926499264992
def w82 : W := 0xffc0000000000000000000000fffff000000001c0701c0701c0701c0701c0701c0701c0701c
def w83 : W := 0xffc0000000000000000000000fffff000000019e6799e6799e6799e6799e6799e6799e6799e
def w84 : W := 0xffc00000000000000000ffc0000000000000000000000000000000000000000000000000000
def w85 : W := 0xffc00000000000000000ffc0000000000000019264992649926499264992649926499264992
def w86 : W := 0xffc00000000000000000ffc00ffc00000000000000000000000000000000000000000000000
def w87 : W := 0xffc00000000000000000ffc00ffc00000000019264992649926499264992649926499264992
def w88 : W := 0xffc00000000000000000ffc00fffff000000001c0701c0701c0701c0701c0701c0701c0701c
def w89 : W := 0xffc00000000000000000ffc00fffff000000019e6799e6799e6799e6799e6799e6799e6799e
def w90 : W := 0xffc00000000000000000fffff0000000000000e0380e0380e0380e0380e0380e0380e0380e0
def w91 : W := 0xffc00000000000000000fffff0000000000001f27c9f27c9f27c9f27c9f27c9f27c9f27c9f2
def w92 : W := 0xffc00000000000000000fffffffc0000000000e0380e0380e0380e0380e0380e0380e0380e0
def w93 : W := 0xffc00000000000000000fffffffc0000000001f27c9f27c9f27c9f27c9f27c9f27c9f27c9f2
def w94 : W := 0xffc00000000000000000ffffffffff00000000fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w95 : W := 0xffc00000000000000000ffffffffff00000001fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe
def w96 : W := 0xffc0000000ffffffffff0000000000000000010040100401004010040100401004010040100
def w97 : W := 0xffc0000000ffffffffff0000000000000000019264992649926499264992649926499264992
def w98 : W := 0xffc0000000ffffffffff0000000000fffff0019264992649926499264992649926499264992
def w99 : W := 0xffc0000000ffffffffff0000000000fffffffd9364d9364d9364d9364d9364d9364d9364d93
def w100 : W := 0xffc0000000ffffffffff00000ffc00000000010040100401004010040100401004010040100
def w101 : W := 0xffc0000000ffffffffff00000ffc00000000019264992649926499264992649926499264992
def w102 : W := 0xffc0000000ffffffffff00000fffff000000019e6799e6799e6799e6799e6799e6799e6799e
def w103 : W := 0xffc0000000ffffffffffffc0000000000000010040100401004010040100401004010040100
def w104 : W := 0xffc0000000ffffffffffffc0000000000000019264992649926499264992649926499264992
def w105 : W := 0xffc0000000ffffffffffffc00ffc00000000010040100401004010040100401004010040100
def w106 : W := 0xffc0000000ffffffffffffc00ffc00000000019264992649926499264992649926499264992
def w107 : W := 0xffc0000000fffffffffffffff0000000000001f27c9f27c9f27c9f27c9f27c9f27c9f27c9f2
def w108 : W := 0xffc0000000ffffffffffffffffffff00000001fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe
def w109 : W := 0xffc00003ff00000003ff003ff003ff00000ffc0000000000000000000000000000000000000
def w110 : W := 0xffc00003ff00000003ff003ff003ff00000ffd9264992649926499264992649926499264992
def w111 : W := 0xffc00003ff00000003ff003ff003fffffffffd9364d9364d9364d9364d9364d9364d9364d93
def w112 : W := 0xffc00003ff00000003ff003fffffff00000ffc0000000000000000000000000000000000000
def w113 : W := 0xffc00003ff00000003ff003fffffff00000ffd9e6799e6799e6799e6799e6799e6799e6799e
def w114 : W := 0xffc00003ff00000003fffffff003ff00000ffc0000000000000000000000000000000000000
def w115 : W := 0xffc00003ff00000003fffffff003ff00000ffdf27c9f27c9f27c9f27c9f27c9f27c9f27c9f2
def w116 : W := 0xffc00003ff00000003ffffffffffff00000ffc0000000000000000000000000000000000000
def w117 : W := 0xffc00003ff00000003ffffffffffff00000ffdfe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe
def w118 : W := 0xffc00003ffffffffffff003ff003ff00000ffd9264992649926499264992649926499264992
def w119 : W := 0xffc00ffc0000000ffc000000000000003ff0002409024090240902409024090240902409024
def w120 : W := 0xffc00ffc0000000ffc000000000000003ff001b66d9b66d9b66d9b66d9b66d9b66d9b66d9b6
def w121 : W := 0xffc00ffc0000000ffc0000000ffc00003ff0002409024090240902409024090240902409024
def w122 : W := 0xffc00ffc0000000ffc0000000fffff003ff0003c0f03c0f03c0f03c0f03c0f03c0f03c0f03c
def w123 : W := 0xffc00ffc0000000ffc0000000fffff003ff001be6f9be6f9be6f9be6f9be6f9be6f9be6f9be
def w124 : W := 0xffc00ffc0000000ffc00ffc0000000003ff0002409024090240902409024090240902409024
def w125 : W := 0xffc00ffc0000000ffc00ffc00ffc00003ff0002409024090240902409024090240902409024
def w126 : W := 0xffc00ffc0000000ffc00ffc00fffff003ff0003c0f03c0f03c0f03c0f03c0f03c0f03c0f03c
def w127 : W := 0xffc00ffc0000000ffc00fffff00000003ff000e4390e4390e4390e4390e4390e4390e4390e4
def w128 : W := 0xffc00ffc0000000ffc00fffff00000003ff001f67d9f67d9f67d9f67d9f67d9f67d9f67d9f6
def w129 : W := 0xffc00ffc0000000ffc00fffffffc00003ff000e4390e4390e4390e4390e4390e4390e4390e4
def w130 : W := 0xffc00ffc0000000ffc00ffffffffff003ff000fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w131 : W := 0xffc00ffc0000000ffc00ffffffffff003ff001fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe
def w132 : W := 0xfffff00000003ff000000000000000ffc000004812048120481204812048120481204812048
def w133 : W := 0xfffff00000003ff000000000000000ffc00001da769da769da769da769da769da769da769da
def w134 : W := 0xfffff00000003ff0000000000ffc00ffc000004812048120481204812048120481204812048
def w135 : W := 0xfffff00000003ff0000000000fffffffc000005c1705c1705c1705c1705c1705c1705c1705c
def w136 : W := 0xfffff00000003ff0000000000fffffffc00001de779de779de779de779de779de779de779de
def w137 : W := 0xfffff00000003ff00000ffc0000000ffc000004812048120481204812048120481204812048
def w138 : W := 0xfffff00000003ff00000ffc00ffc00ffc000004812048120481204812048120481204812048
def w139 : W := 0xfffff00000003ff00000ffc00fffffffc000005c1705c1705c1705c1705c1705c1705c1705c
def w140 : W := 0xfffff00000003ff00000fffff00000ffc00000e83a0e83a0e83a0e83a0e83a0e83a0e83a0e8
def w141 : W := 0xfffff00000003ff00000fffff00000ffc00001fa7e9fa7e9fa7e9fa7e9fa7e9fa7e9fa7e9fa
def w142 : W := 0xfffff00000003ff00000fffffffc00ffc00000e83a0e83a0e83a0e83a0e83a0e83a0e83a0e8
def w143 : W := 0xfffff00000003ff00000ffffffffffffc00000fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w144 : W := 0xfffff00000003ff00000ffffffffffffc00001fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe
def w145 : W := 0xfffffffc0000000000000000000000000000000000000000000000000000000000000000000
def w146 : W := 0xfffffffc00003ffffc000000000000fffff0006c1b06c1b06c1b06c1b06c1b06c1b06c1b06c
def w147 : W := 0xfffffffc00003ffffc000000000000fffff001fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe
def w148 : W := 0xfffffffc00003ffffc0000000ffc00fffff0006c1b06c1b06c1b06c1b06c1b06c1b06c1b06c
def w149 : W := 0xfffffffc00003ffffc0000000ffffffffff0007c1f07c1f07c1f07c1f07c1f07c1f07c1f07c
def w150 : W := 0xfffffffc00003ffffc0000000ffffffffff001fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe
def w151 : W := 0xfffffffc00003ffffc00ffc0000000fffff0006c1b06c1b06c1b06c1b06c1b06c1b06c1b06c
def w152 : W := 0xfffffffc00003ffffc00fffff00000fffff000ec3b0ec3b0ec3b0ec3b0ec3b0ec3b0ec3b0ec
def w153 : W := 0xfffffffc00003ffffc00fffff00000fffff001fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe
def w154 : W := 0xfffffffc00003ffffc00fffffffffffffff000fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc
def w155 : W := 0xfffffffc00003ffffc00fffffffffffffff001fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe
def w156 : W := 0xffffffffff00000000000000000000000000020080200802008020080200802008020080200
def w157 : W := 0xffffffffff00000000000000000000fffff0020080200802008020080200802008020080200
def w158 : W := 0xffffffffff00000000000000000000fffffffe0380e0380e0380e0380e0380e0380e0380e03
def w159 : W := 0xffffffffff00000003ff003ff003ff00000ffc0000000000000000000000000000000000000
def w160 : W := 0xffffffffff00000003ff003ff003ff00000ffe0080200802008020080200802008020080200
def w161 : W := 0xffffffffffffc0000000ffc00ffc00000000020180601806018060180601806018060180601
def w162 : W := 0xffffffffffffc0000000ffc00ffc00fffff0020180601806018060180601806018060180601
def w163 : W := 0xffffffffffffc0000000ffc00ffc00fffffffe0380e0380e0380e0380e0380e0380e0380e03
def w164 : W := 0xffffffffffffc00003ffffffffffff00000ffe0180601806018060180601806018060180601

set_option maxRecDepth 20000 in
def TT : Tbl :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w0, w3, w7, w11, w23, w62, w97, w156] 7 .leaf)
      [w0, w3, w7, w14, w23, w62, w76, w161] 7 .leaf)
      [w0, w3, w11, w14, w23, w62, w91, w156] 7 (.node .leaf
      [w0, w3, w11, w14, w23, w68, w76, w156] 7 .leaf))
      [w0, w7, w11, w14, w23, w62, w83, w156] 7 (.node (.node .leaf
      [w0, w7, w11, w14, w23, w64, w76, w156] 7 .leaf)
      [w0, w9, w11, w14, w23, w62, w76, w156] 7 (.node .leaf
      [w0, w9, w23, w62, w97, w161] 5 .leaf)))
      [w0, w14, w23, w62, w95, w161] 5 (.node (.node (.node .leaf
      [w0, w14, w23, w64, w91, w161] 5 .leaf)
      [w0, w14, w23, w68, w83, w161] 5 (.node .leaf
      [w0, w14, w23, w70, w76, w161] 5 .leaf))
      [w1, w2, w7, w11, w14, w23, w36, w49, w76, w156] 9 (.node (.node .leaf
      [w1, w2, w7, w11, w23, w62, w97, w156] 7 .leaf)
      [w1, w2, w7, w14, w23, w62, w76, w161] 7 (.node .leaf
      [w1, w2, w7, w23, w36, w49, w97, w161] 7 .leaf))))
      [w1, w2, w11, w14, w23, w62, w91, w156] 7 (.node (.node (.node (.node (.node .leaf
      [w1, w2, w11, w14, w23, w68, w76, w156] 7 .leaf)
      [w1, w2, w14, w23, w36, w49, w91, w161] 7 .leaf)
      [w1, w2, w14, w23, w36, w55, w76, w161] 7 (.node .leaf
      [w1, w2, w14, w23, w42, w49, w76, w161] 7 .leaf))
      [w1, w3, w4, w11, w14, w23, w36, w49, w76, w156] 9 (.node (.node .leaf
      [w1, w3, w4, w11, w23, w62, w97, w156] 7 .leaf)
      [w1, w3, w4, w14, w23, w62, w76, w161] 7 (.node .leaf
      [w1, w3, w4, w23, w36, w49, w97, w161] 7 .leaf)))
      [w1, w3, w7, w11, w14, w23, w36, w49, w75, w156] 9 (.node (.node (.node .leaf
      [w1, w3, w7, w11, w14, w23, w36, w49, w76, w160] 9 .leaf)
      [w1, w3, w7, w11, w14, w23, w36, w49, w76, w161] 9 (.node .leaf
      [w1, w3, w7, w11, w14, w23, w36, w49, w79, w156] 9 .leaf))
      [w1, w3, w7, w11, w14, w23, w36, w49, w83, w156] 9 (.node (.node .leaf
      [w1, w3, w7, w11, w14, w23, w36, w49, w91, w156] 9 .leaf)
      [w1, w3, w7, w11, w14, w23, w36, w49, w97, w156] 9 (.node .leaf
      [w1, w3, w7, w11, w14, w23, w36, w49, w110, w156] 9 .leaf)))))
      [w1, w3, w7, w11, w14, w23, w36, w49, w120, w156] 9 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w3, w7, w11, w14, w23, w36, w49, w133, w156] 9 .leaf)
      [w1, w3, w7, w11, w14, w23, w36, w51, w76, w156] 9 .leaf)
      [w1, w3, w7, w11, w14, w23, w36, w55, w76, w156] 9 (.node .leaf
      [w1, w3, w7, w11, w14, w23, w36, w58, w76, w156] 9 .leaf))
      [w1, w3, w7, w11, w14, w23, w36, w62, w76, w156] 9 (.node (.node .leaf
      [w1, w3, w7, w11, w14, w23, w38, w49, w76, w156] 9 .leaf)
      [w1, w3, w7, w11, w14, w23, w42, w49, w76, w156] 9 (.node .leaf
      [w1, w3, w7, w11, w14, w23, w45, w49, w76, w156] 9 .leaf)))
      [w1, w3, w7, w11, w14, w23, w49, w62, w76, w156] 9 (.node (.node (.node .leaf
      [w1, w3, w7, w11, w14, w23, w62, w76, w156] 9 .leaf)
      [w1, w3, w7, w11, w14, w23, w62, w145] 7 (.node .leaf
      [w1, w3, w7, w11, w14, w23, w146, w156] 7 .leaf))
      [w1, w3, w7, w11, w14, w62, w109, w156] 7 (.node (.node .leaf
      [w1, w3, w7, w11, w14, w62, w110, w160] 7 .leaf)
      [w1, w3, w7, w11, w14, w71, w76, w160] 7 (.node .leaf
      [w1, w3, w7, w11, w14, w71, w110, w156] 7 .leaf))))
      [w1, w3, w7, w11, w23, w35, w36, w49, w76, w156] 9 (.node (.node (.node (.node .leaf
      [w1, w3, w7, w11, w23, w36, w49, w76, w97, w156] 9 .leaf)
      [w1, w3, w7, w11, w23, w36, w49, w97, w156] 9 (.node .leaf
      [w1, w3, w7, w11, w23, w62, w96, w156] 7 .leaf))
      [w1, w3, w7, w11, w23, w62, w97, w156] 7 (.node (.node .leaf
      [w1, w3, w7, w11, w23, w62, w97, w160] 7 .leaf)
      [w1, w3, w7, w11, w23, w62, w97, w161] 7 (.node .leaf
      [w1, w3, w7, w11, w23, w62, w118, w156] 7 .leaf)))
      [w1, w3, w7, w11, w23, w71, w97, w156] 7 (.node (.node (.node .leaf
      [w1, w3, w7, w11, w35, w62, w76, w160] 7 .leaf)
      [w1, w3, w7, w11, w35, w71, w76, w156] 7 (.node .leaf
      [w1, w3, w7, w11, w36, w49, w118, w160] 7 .leaf))
      [w1, w3, w7, w11, w36, w58, w97, w160] 7 (.node (.node .leaf
      [w1, w3, w7, w11, w36, w58, w118, w156] 7 .leaf)
      [w1, w3, w7, w11, w45, w49, w97, w160] 7 (.node .leaf
      [w1, w3, w7, w11, w45, w49, w118, w156] 7 .leaf))))))
      [w1, w3, w7, w11, w45, w58, w97, w156] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w3, w7, w13, w14, w23, w36, w49, w76, w156] 9 .leaf)
      [w1, w3, w7, w14, w23, w33, w36, w49, w76, w156] 9 .leaf)
      [w1, w3, w7, w14, w23, w36, w49, w76, w156, w161] 9 (.node .leaf
      [w1, w3, w7, w14, w23, w36, w49, w76, w161] 9 .leaf))
      [w1, w3, w7, w14, w23, w36, w132, w161] 7 (.node (.node .leaf
      [w1, w3, w7, w14, w23, w49, w119, w161] 7 .leaf)
      [w1, w3, w7, w14, w23, w62, w75, w161] 7 (.node .leaf
      [w1, w3, w7, w14, w23, w62, w76, w161] 7 .leaf)))
      [w1, w3, w7, w14, w23, w62, w76, w164] 7 (.node (.node (.node .leaf
      [w1, w3, w7, w14, w23, w62, w83, w161] 7 .leaf)
      [w1, w3, w7, w14, w23, w62, w91, w161] 7 (.node .leaf
      [w1, w3, w7, w14, w23, w62, w97, w161] 7 .leaf))
      [w1, w3, w7, w14, w23, w62, w110, w161] 7 (.node (.node .leaf
      [w1, w3, w7, w14, w23, w62, w120, w161] 7 .leaf)
      [w1, w3, w7, w14, w23, w62, w133, w161] 7 (.node .leaf
      [w1, w3, w7, w14, w23, w62, w147, w161] 7 .leaf))))
      [w1, w3, w7, w14, w23, w64, w76, w161] 7 (.node (.node (.node (.node .leaf
      [w1, w3, w7, w14, w23, w68, w76, w161] 7 .leaf)
      [w1, w3, w7, w14, w23, w71, w76, w161] 7 (.node .leaf
      [w1, w3, w7, w14, w33, w62, w110, w156] 7 .leaf))
      [w1, w3, w7, w14, w33, w71, w76, w156] 7 (.node (.node .leaf
      [w1, w3, w7, w14, w36, w49, w109, w161] 7 .leaf)
      [w1, w3, w7, w14, w36, w49, w110, w164] 7 (.node .leaf
      [w1, w3, w7, w14, w36, w58, w76, w164] 7 .leaf)))
      [w1, w3, w7, w14, w36, w58, w110, w161] 7 (.node (.node (.node .leaf
      [w1, w3, w7, w14, w45, w49, w76, w164] 7 .leaf)
      [w1, w3, w7, w14, w45, w49, w110, w161] 7 (.node .leaf
      [w1, w3, w7, w14, w45, w58, w76, w161] 7 .leaf))
      [w1, w3, w7, w23, w33, w62, w97, w156] 7 (.node (.node .leaf
      [w1, w3, w7, w23, w35, w62, w76, w161] 7 .leaf)
      [w1, w3, w7, w23, w36, w49, w96, w161] 7 (.node .leaf
      [w1, w3, w7, w23, w36, w49, w97, w161] 7 .leaf)))))
      [w1, w3, w7, w23, w36, w49, w97, w164] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w3, w7, w23, w36, w49, w118, w161] 7 .leaf)
      [w1, w3, w7, w23, w36, w58, w97, w161] 7 .leaf)
      [w1, w3, w7, w23, w36, w62, w97, w161] 7 (.node .leaf
      [w1, w3, w7, w23, w45, w49, w97, w161] 7 .leaf))
      [w1, w3, w7, w23, w49, w62, w97, w161] 7 (.node (.node .leaf
      [w1, w3, w7, w23, w62, w76, w97, w161] 7 .leaf)
      [w1, w3, w7, w23, w62, w97, w156, w161] 7 (.node .leaf
      [w1, w3, w7, w23, w62, w97, w161] 7 .leaf)))
      [w1, w3, w7, w33, w35, w62, w76, w156] 7 (.node (.node (.node .leaf
      [w1, w3, w7, w33, w36, w49, w118, w156] 7 .leaf)
      [w1, w3, w7, w33, w36, w58, w97, w156] 7 (.node .leaf
      [w1, w3, w7, w33, w45, w49, w97, w156] 7 .leaf))
      [w1, w3, w7, w35, w36, w49, w76, w164] 7 (.node (.node .leaf
      [w1, w3, w7, w35, w36, w58, w76, w161] 7 .leaf)
      [w1, w3, w7, w35, w45, w49, w76, w161] 7 (.node .leaf
      [w1, w3, w7, w62, w118, w164] 5 .leaf))))
      [w1, w3, w7, w71, w97, w164] 5 (.node (.node (.node (.node .leaf
      [w1, w3, w7, w71, w118, w161] 5 .leaf)
      [w1, w3, w9, w11, w14, w23, w36, w49, w76, w156] 9 (.node .leaf
      [w1, w3, w9, w11, w23, w62, w97, w156] 7 .leaf))
      [w1, w3, w9, w14, w23, w62, w76, w161] 7 (.node (.node .leaf
      [w1, w3, w9, w23, w36, w49, w97, w161] 7 .leaf)
      [w1, w3, w11, w14, w21, w23, w36, w49, w76, w156] 9 (.node .leaf
      [w1, w3, w11, w14, w23, w29, w36, w49, w76, w156] 9 .leaf)))
      [w1, w3, w11, w14, w23, w36, w42, w49, w76, w156] 9 (.node (.node (.node .leaf
      [w1, w3, w11, w14, w23, w36, w49, w55, w76, w156] 9 .leaf)
      [w1, w3, w11, w14, w23, w36, w49, w76, w91, w156] 9 (.node .leaf
      [w1, w3, w11, w14, w23, w36, w49, w91, w156] 9 .leaf))
      [w1, w3, w11, w14, w23, w36, w55, w76, w156] 9 (.node (.node .leaf
      [w1, w3, w11, w14, w23, w36, w140, w156] 7 .leaf)
      [w1, w3, w11, w14, w23, w42, w49, w76, w156] 9 (.node .leaf
      [w1, w3, w11, w14, w23, w42, w132, w156] 7 .leaf)))))))
      [w1, w3, w11, w14, w23, w49, w127, w156] 7 (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w3, w11, w14, w23, w55, w119, w156] 7 .leaf)
      [w1, w3, w11, w14, w23, w62, w85, w156] 7 .leaf)
      [w1, w3, w11, w14, w23, w62, w90, w156] 7 (.node .leaf
      [w1, w3, w11, w14, w23, w62, w91, w156] 7 .leaf))
      [w1, w3, w11, w14, w23, w62, w91, w160] 7 (.node (.node .leaf
      [w1, w3, w11, w14, w23, w62, w91, w161] 7 .leaf)
      [w1, w3, w11, w14, w23, w62, w95, w156] 7 (.node .leaf
      [w1, w3, w11, w14, w23, w62, w107, w156] 7 .leaf)))
      [w1, w3, w11, w14, w23, w62, w115, w156] 7 (.node (.node (.node .leaf
      [w1, w3, w11, w14, w23, w62, w128, w156] 7 .leaf)
      [w1, w3, w11, w14, w23, w62, w141, w156] 7 (.node .leaf
      [w1, w3, w11, w14, w23, w62, w153, w156] 7 .leaf))
      [w1, w3, w11, w14, w23, w64, w91, w156] 7 (.node (.node .leaf
      [w1, w3, w11, w14, w23, w65, w76, w156] 7 .leaf)
      [w1, w3, w11, w14, w23, w68, w75, w156] 7 (.node .leaf
      [w1, w3, w11, w14, w23, w68, w76, w156] 7 .leaf))))
      [w1, w3, w11, w14, w23, w68, w76, w160] 7 (.node (.node (.node (.node (.node .leaf
      [w1, w3, w11, w14, w23, w68, w76, w161] 7 .leaf)
      [w1, w3, w11, w14, w23, w68, w79, w156] 7 .leaf)
      [w1, w3, w11, w14, w23, w68, w83, w156] 7 (.node .leaf
      [w1, w3, w11, w14, w23, w68, w91, w156] 7 .leaf))
      [w1, w3, w11, w14, w23, w68, w97, w156] 7 (.node (.node .leaf
      [w1, w3, w11, w14, w23, w68, w110, w156] 7 .leaf)
      [w1, w3, w11, w14, w23, w68, w120, w156] 7 (.node .leaf
      [w1, w3, w11, w14, w23, w68, w128, w156] 7 .leaf)))
      [w1, w3, w11, w14, w23, w68, w133, w156] 7 (.node (.node (.node .leaf
      [w1, w3, w11, w14, w23, w68, w141, w156] 7 .leaf)
      [w1, w3, w11, w14, w23, w68, w147, w156] 7 (.node .leaf
      [w1, w3, w11, w14, w23, w68, w153, w156] 7 .leaf))
      [w1, w3, w11, w14, w23, w70, w76, w156] 7 (.node (.node .leaf
      [w1, w3, w11, w14, w23, w71, w91, w156] 7 .leaf)
      [w1, w3, w11, w14, w23, w73, w76, w156] 7 (.node .leaf
      [w1, w3, w11, w14, w28, w62, w76, w156] 7 .leaf)))))
      [w1, w3, w11, w14, w29, w62, w76, w160] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w3, w11, w14, w36, w49, w115, w160] 7 .leaf)
      [w1, w3, w11, w14, w36, w55, w109, w156] 7 .leaf)
      [w1, w3, w11, w14, w36, w55, w110, w160] 7 (.node .leaf
      [w1, w3, w11, w14, w36, w58, w91, w160] 7 .leaf))
      [w1, w3, w11, w14, w36, w60, w76, w160] 7 (.node (.node .leaf
      [w1, w3, w11, w14, w42, w49, w109, w156] 7 .leaf)
      [w1, w3, w11, w14, w42, w49, w110, w160] 7 (.node .leaf
      [w1, w3, w11, w14, w42, w58, w76, w160] 7 .leaf)))
      [w1, w3, w11, w14, w42, w58, w110, w156] 7 (.node (.node (.node .leaf
      [w1, w3, w11, w14, w45, w49, w91, w160] 7 .leaf)
      [w1, w3, w11, w14, w45, w55, w76, w160] 7 (.node .leaf
      [w1, w3, w11, w14, w45, w55, w110, w156] 7 .leaf))
      [w1, w3, w11, w14, w45, w58, w91, w156] 7 (.node (.node .leaf
      [w1, w3, w11, w14, w47, w49, w76, w160] 7 .leaf)
      [w1, w3, w11, w14, w68, w159] 5 (.node .leaf
      [w1, w3, w11, w19, w23, w62, w76, w156] 7 .leaf))))
      [w1, w3, w11, w21, w23, w62, w97, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w3, w11, w23, w29, w62, w97, w156] 7 .leaf)
      [w1, w3, w11, w23, w35, w62, w91, w156] 7 (.node .leaf
      [w1, w3, w11, w23, w35, w68, w76, w156] 7 .leaf))
      [w1, w3, w11, w23, w36, w49, w104, w156] 7 (.node (.node .leaf
      [w1, w3, w11, w23, w36, w52, w97, w156] 7 .leaf)
      [w1, w3, w11, w23, w36, w55, w96, w156] 7 (.node .leaf
      [w1, w3, w11, w23, w39, w49, w97, w156] 7 .leaf)))
      [w1, w3, w11, w23, w42, w49, w96, w156] 7 (.node (.node (.node .leaf
      [w1, w3, w11, w23, w42, w62, w97, w156] 7 .leaf)
      [w1, w3, w11, w23, w55, w62, w97, w156] 7 (.node .leaf
      [w1, w3, w11, w23, w62, w68, w97, w156] 7 .leaf))
      [w1, w3, w11, w23, w62, w91, w97, w156] 7 (.node (.node .leaf
      [w1, w3, w11, w23, w62, w97, w107, w156] 7 .leaf)
      [w1, w3, w11, w28, w36, w49, w97, w156] 7 (.node .leaf
      [w1, w3, w11, w29, w35, w62, w76, w156] 7 .leaf))))))
      [w1, w3, w11, w29, w36, w49, w97, w160] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w3, w11, w35, w36, w49, w91, w160] 7 .leaf)
      [w1, w3, w11, w35, w36, w55, w76, w160] 7 .leaf)
      [w1, w3, w11, w35, w36, w58, w91, w156] 7 (.node .leaf
      [w1, w3, w11, w35, w36, w60, w76, w156] 7 .leaf))
      [w1, w3, w11, w35, w42, w49, w76, w160] 7 (.node (.node .leaf
      [w1, w3, w11, w35, w42, w58, w76, w156] 7 .leaf)
      [w1, w3, w11, w35, w45, w49, w91, w156] 7 (.node .leaf
      [w1, w3, w11, w35, w45, w55, w76, w156] 7 .leaf)))
      [w1, w3, w11, w35, w47, w49, w76, w156] 7 (.node (.node (.node .leaf
      [w1, w3, w13, w14, w23, w68, w76, w156] 7 .leaf)
      [w1, w3, w14, w21, w23, w62, w76, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w29, w62, w76, w161] 7 .leaf))
      [w1, w3, w14, w23, w33, w62, w91, w156] 7 (.node (.node .leaf
      [w1, w3, w14, w23, w33, w68, w76, w156] 7 .leaf)
      [w1, w3, w14, w23, w36, w49, w84, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w36, w49, w85, w161] 7 .leaf))))
      [w1, w3, w14, w23, w36, w49, w90, w161] 7 (.node (.node (.node (.node .leaf
      [w1, w3, w14, w23, w36, w49, w91, w161] 7 .leaf)
      [w1, w3, w14, w23, w36, w49, w91, w164] 7 (.node .leaf
      [w1, w3, w14, w23, w36, w49, w95, w161] 7 .leaf))
      [w1, w3, w14, w23, w36, w49, w107, w161] 7 (.node (.node .leaf
      [w1, w3, w14, w23, w36, w49, w115, w161] 7 .leaf)
      [w1, w3, w14, w23, w36, w49, w128, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w36, w49, w141, w161] 7 .leaf)))
      [w1, w3, w14, w23, w36, w51, w91, w161] 7 (.node (.node (.node .leaf
      [w1, w3, w14, w23, w36, w52, w76, w161] 7 .leaf)
      [w1, w3, w14, w23, w36, w55, w75, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w36, w55, w76, w161] 7 .leaf))
      [w1, w3, w14, w23, w36, w55, w76, w164] 7 (.node (.node .leaf
      [w1, w3, w14, w23, w36, w55, w83, w161] 7 .leaf)
      [w1, w3, w14, w23, w36, w55, w91, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w36, w55, w97, w161] 7 .leaf)))))
      [w1, w3, w14, w23, w36, w55, w110, w161] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w3, w14, w23, w36, w55, w120, w161] 7 .leaf)
      [w1, w3, w14, w23, w36, w55, w133, w161] 7 .leaf)
      [w1, w3, w14, w23, w36, w55, w141, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w36, w57, w76, w161] 7 .leaf))
      [w1, w3, w14, w23, w36, w58, w91, w161] 7 (.node (.node .leaf
      [w1, w3, w14, w23, w36, w60, w76, w161] 7 .leaf)
      [w1, w3, w14, w23, w36, w62, w91, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w36, w68, w76, w161] 7 .leaf)))
      [w1, w3, w14, w23, w38, w49, w91, w161] 7 (.node (.node (.node .leaf
      [w1, w3, w14, w23, w38, w55, w76, w161] 7 .leaf)
      [w1, w3, w14, w23, w39, w49, w76, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w42, w49, w75, w161] 7 .leaf))
      [w1, w3, w14, w23, w42, w49, w76, w161] 7 (.node (.node .leaf
      [w1, w3, w14, w23, w42, w49, w76, w164] 7 .leaf)
      [w1, w3, w14, w23, w42, w49, w83, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w42, w49, w91, w161] 7 .leaf))))
      [w1, w3, w14, w23, w42, w49, w97, w161] 7 (.node (.node (.node (.node .leaf
      [w1, w3, w14, w23, w42, w49, w110, w161] 7 .leaf)
      [w1, w3, w14, w23, w42, w49, w120, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w42, w49, w128, w161] 7 .leaf))
      [w1, w3, w14, w23, w42, w49, w133, w161] 7 (.node (.node .leaf
      [w1, w3, w14, w23, w42, w51, w76, w161] 7 .leaf)
      [w1, w3, w14, w23, w42, w55, w76, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w42, w58, w76, w161] 7 .leaf)))
      [w1, w3, w14, w23, w42, w62, w76, w161] 7 (.node (.node (.node .leaf
      [w1, w3, w14, w23, w42, w68, w76, w161] 7 .leaf)
      [w1, w3, w14, w23, w44, w49, w76, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w45, w49, w91, w161] 7 .leaf))
      [w1, w3, w14, w23, w45, w55, w76, w161] 7 (.node (.node .leaf
      [w1, w3, w14, w23, w47, w49, w76, w161] 7 .leaf)
      [w1, w3, w14, w23, w49, w62, w91, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w49, w68, w76, w161] 7 .leaf))))))))
      [w1, w3, w14, w23, w55, w62, w76, w161] 7 (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w3, w14, w23, w55, w68, w76, w161] 7 .leaf)
      [w1, w3, w14, w23, w62, w68, w76, w161] 7 .leaf)
      [w1, w3, w14, w23, w62, w76, w91, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w62, w91, w156, w161] 7 .leaf))
      [w1, w3, w14, w23, w62, w91, w161] 7 (.node (.node .leaf
      [w1, w3, w14, w23, w68, w76, w156, w161] 7 .leaf)
      [w1, w3, w14, w23, w68, w76, w161] 7 (.node .leaf
      [w1, w3, w14, w23, w151, w161] 5 .leaf)))
      [w1, w3, w14, w23, w152, w161] 5 (.node (.node (.node .leaf
      [w1, w3, w14, w28, w36, w49, w76, w161] 7 .leaf)
      [w1, w3, w14, w29, w33, w62, w76, w156] 7 (.node .leaf
      [w1, w3, w14, w29, w36, w49, w76, w164] 7 .leaf))
      [w1, w3, w14, w33, w36, w49, w115, w156] 7 (.node (.node .leaf
      [w1, w3, w14, w33, w36, w55, w110, w156] 7 .leaf)
      [w1, w3, w14, w33, w36, w58, w91, w156] 7 (.node .leaf
      [w1, w3, w14, w33, w36, w60, w76, w156] 7 .leaf))))
      [w1, w3, w14, w33, w42, w49, w110, w156] 7 (.node (.node (.node (.node (.node .leaf
      [w1, w3, w14, w33, w42, w58, w76, w156] 7 .leaf)
      [w1, w3, w14, w33, w45, w49, w91, w156] 7 .leaf)
      [w1, w3, w14, w33, w45, w55, w76, w156] 7 (.node .leaf
      [w1, w3, w14, w33, w47, w49, w76, w156] 7 .leaf))
      [w1, w3, w14, w62, w114, w161] 5 (.node (.node .leaf
      [w1, w3, w14, w62, w115, w164] 5 .leaf)
      [w1, w3, w14, w68, w109, w161] 5 (.node .leaf
      [w1, w3, w14, w68, w110, w164] 5 .leaf)))
      [w1, w3, w14, w71, w91, w164] 5 (.node (.node (.node .leaf
      [w1, w3, w14, w73, w76, w164] 5 .leaf)
      [w1, w3, w19, w23, w36, w49, w76, w161] 7 (.node .leaf
      [w1, w3, w21, w23, w36, w49, w97, w161] 7 .leaf))
      [w1, w3, w23, w29, w36, w49, w97, w161] 7 (.node (.node .leaf
      [w1, w3, w23, w35, w36, w49, w91, w161] 7 .leaf)
      [w1, w3, w23, w35, w36, w55, w76, w161] 7 (.node .leaf
      [w1, w3, w23, w35, w42, w49, w76, w161] 7 .leaf)))))
      [w1, w3, w23, w36, w42, w49, w97, w161] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w3, w23, w36, w49, w55, w97, w161] 7 .leaf)
      [w1, w3, w23, w36, w49, w91, w97, w161] 7 .leaf)
      [w1, w3, w23, w36, w49, w97, w107, w161] 7 (.node .leaf
      [w1, w3, w23, w62, w103, w161] 5 .leaf))
      [w1, w3, w23, w62, w104, w161] 5 (.node (.node .leaf
      [w1, w3, w23, w65, w97, w161] 5 .leaf)
      [w1, w3, w23, w68, w96, w161] 5 (.node .leaf
      [w1, w3, w28, w62, w97, w161] 5 .leaf)))
      [w1, w3, w29, w33, w36, w49, w97, w156] 7 (.node (.node (.node .leaf
      [w1, w3, w29, w35, w36, w49, w76, w161] 7 .leaf)
      [w1, w3, w29, w62, w97, w164] 5 (.node .leaf
      [w1, w3, w33, w35, w36, w49, w91, w156] 7 .leaf))
      [w1, w3, w33, w35, w36, w55, w76, w156] 7 (.node (.node .leaf
      [w1, w3, w33, w35, w42, w49, w76, w156] 7 .leaf)
      [w1, w3, w35, w62, w91, w164] 5 (.node .leaf
      [w1, w3, w35, w68, w76, w164] 5 .leaf))))
      [w1, w3, w35, w71, w91, w161] 5 (.node (.node (.node (.node .leaf
      [w1, w3, w35, w73, w76, w161] 5 .leaf)
      [w1, w4, w11, w14, w23, w62, w83, w156] 7 (.node .leaf
      [w1, w4, w11, w14, w23, w64, w76, w156] 7 .leaf))
      [w1, w4, w14, w23, w36, w49, w83, w161] 7 (.node (.node .leaf
      [w1, w4, w14, w23, w36, w51, w76, w161] 7 .leaf)
      [w1, w4, w14, w23, w38, w49, w76, w161] 7 (.node .leaf
      [w1, w5, w11, w14, w23, w62, w76, w156] 7 .leaf)))
      [w1, w5, w11, w23, w36, w49, w97, w156] 7 (.node (.node (.node .leaf
      [w1, w5, w14, w23, w36, w49, w76, w161] 7 .leaf)
      [w1, w5, w23, w62, w97, w161] 5 (.node .leaf
      [w1, w6, w11, w14, w23, w62, w76, w156] 7 .leaf))
      [w1, w6, w11, w23, w36, w49, w97, w156] 7 (.node (.node .leaf
      [w1, w6, w14, w23, w36, w49, w76, w161] 7 .leaf)
      [w1, w6, w23, w62, w97, w161] 5 (.node .leaf
      [w1, w7, w9, w11, w14, w23, w36, w49, w76, w156] 9 .leaf))))))
      [w1, w7, w9, w11, w23, w62, w97, w156] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w7, w9, w14, w23, w62, w76, w161] 7 .leaf)
      [w1, w7, w9, w23, w36, w49, w97, w161] 7 .leaf)
      [w1, w7, w11, w14, w18, w23, w36, w49, w76, w156] 9 (.node .leaf
      [w1, w7, w11, w14, w23, w27, w36, w49, w76, w156] 9 .leaf))
      [w1, w7, w11, w14, w23, w36, w38, w49, w76, w156] 9 (.node (.node .leaf
      [w1, w7, w11, w14, w23, w36, w49, w51, w76, w156] 9 .leaf)
      [w1, w7, w11, w14, w23, w36, w49, w76, w83, w156] 9 (.node .leaf
      [w1, w7, w11, w14, w23, w36, w49, w83, w156] 9 .leaf)))
      [w1, w7, w11, w14, w23, w36, w51, w76, w156] 9 (.node (.node (.node .leaf
      [w1, w7, w11, w14, w23, w36, w135, w156] 7 .leaf)
      [w1, w7, w11, w14, w23, w38, w49, w76, w156] 9 (.node .leaf
      [w1, w7, w11, w14, w23, w38, w132, w156] 7 .leaf))
      [w1, w7, w11, w14, w23, w49, w122, w156] 7 (.node (.node .leaf
      [w1, w7, w11, w14, w23, w51, w119, w156] 7 .leaf)
      [w1, w7, w11, w14, w23, w62, w81, w156] 7 (.node .leaf
      [w1, w7, w11, w14, w23, w62, w82, w156] 7 .leaf))))
      [w1, w7, w11, w14, w23, w62, w83, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w7, w11, w14, w23, w62, w83, w160] 7 .leaf)
      [w1, w7, w11, w14, w23, w62, w83, w161] 7 (.node .leaf
      [w1, w7, w11, w14, w23, w62, w95, w156] 7 .leaf))
      [w1, w7, w11, w14, w23, w62, w102, w156] 7 (.node (.node .leaf
      [w1, w7, w11, w14, w23, w62, w113, w156] 7 .leaf)
      [w1, w7, w11, w14, w23, w62, w123, w156] 7 (.node .leaf
      [w1, w7, w11, w14, w23, w62, w136, w156] 7 .leaf)))
      [w1, w7, w11, w14, w23, w62, w150, w156] 7 (.node (.node (.node .leaf
      [w1, w7, w11, w14, w23, w63, w76, w156] 7 .leaf)
      [w1, w7, w11, w14, w23, w64, w75, w156] 7 (.node .leaf
      [w1, w7, w11, w14, w23, w64, w76, w156] 7 .leaf))
      [w1, w7, w11, w14, w23, w64, w76, w160] 7 (.node (.node .leaf
      [w1, w7, w11, w14, w23, w64, w76, w161] 7 .leaf)
      [w1, w7, w11, w14, w23, w64, w79, w156] 7 (.node .leaf
      [w1, w7, w11, w14, w23, w64, w83, w156] 7 .leaf)))))
      [w1, w7, w11, w14, w23, w64, w91, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w7, w11, w14, w23, w64, w97, w156] 7 .leaf)
      [w1, w7, w11, w14, w23, w64, w110, w156] 7 .leaf)
      [w1, w7, w11, w14, w23, w64, w120, w156] 7 (.node .leaf
      [w1, w7, w11, w14, w23, w64, w123, w156] 7 .leaf))
      [w1, w7, w11, w14, w23, w64, w133, w156] 7 (.node (.node .leaf
      [w1, w7, w11, w14, w23, w64, w136, w156] 7 .leaf)
      [w1, w7, w11, w14, w23, w64, w147, w156] 7 (.node .leaf
      [w1, w7, w11, w14, w23, w64, w150, w156] 7 .leaf)))
      [w1, w7, w11, w14, w23, w68, w83, w156] 7 (.node (.node (.node .leaf
      [w1, w7, w11, w14, w23, w70, w76, w156] 7 .leaf)
      [w1, w7, w11, w14, w23, w71, w83, w156] 7 (.node .leaf
      [w1, w7, w11, w14, w23, w72, w76, w156] 7 .leaf))
      [w1, w7, w11, w14, w26, w62, w76, w156] 7 (.node (.node .leaf
      [w1, w7, w11, w14, w27, w62, w76, w160] 7 .leaf)
      [w1, w7, w11, w14, w36, w49, w113, w160] 7 (.node .leaf
      [w1, w7, w11, w14, w36, w51, w109, w156] 7 .leaf))))
      [w1, w7, w11, w14, w36, w51, w110, w160] 7 (.node (.node (.node (.node .leaf
      [w1, w7, w11, w14, w36, w58, w83, w160] 7 .leaf)
      [w1, w7, w11, w14, w36, w59, w76, w160] 7 (.node .leaf
      [w1, w7, w11, w14, w38, w49, w109, w156] 7 .leaf))
      [w1, w7, w11, w14, w38, w49, w110, w160] 7 (.node (.node .leaf
      [w1, w7, w11, w14, w38, w58, w76, w160] 7 .leaf)
      [w1, w7, w11, w14, w38, w58, w110, w156] 7 (.node .leaf
      [w1, w7, w11, w14, w45, w49, w83, w160] 7 .leaf)))
      [w1, w7, w11, w14, w45, w51, w76, w160] 7 (.node (.node (.node .leaf
      [w1, w7, w11, w14, w45, w51, w110, w156] 7 .leaf)
      [w1, w7, w11, w14, w45, w58, w83, w156] 7 (.node .leaf
      [w1, w7, w11, w14, w46, w49, w76, w160] 7 .leaf))
      [w1, w7, w11, w14, w64, w159] 5 (.node (.node .leaf
      [w1, w7, w11, w17, w23, w62, w76, w156] 7 .leaf)
      [w1, w7, w11, w18, w23, w62, w97, w156] 7 (.node .leaf
      [w1, w7, w11, w23, w27, w62, w97, w156] 7 .leaf)))))))
      [w1, w7, w11, w23, w35, w62, w83, w156] 7 (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w7, w11, w23, w35, w64, w76, w156] 7 .leaf)
      [w1, w7, w11, w23, w36, w49, w101, w156] 7 .leaf)
      [w1, w7, w11, w23, w36, w50, w97, w156] 7 (.node .leaf
      [w1, w7, w11, w23, w36, w51, w96, w156] 7 .leaf))
      [w1, w7, w11, w23, w37, w49, w97, w156] 7 (.node (.node .leaf
      [w1, w7, w11, w23, w38, w49, w96, w156] 7 .leaf)
      [w1, w7, w11, w23, w38, w62, w97, w156] 7 (.node .leaf
      [w1, w7, w11, w23, w51, w62, w97, w156] 7 .leaf)))
      [w1, w7, w11, w23, w62, w64, w97, w156] 7 (.node (.node (.node .leaf
      [w1, w7, w11, w23, w62, w83, w97, w156] 7 .leaf)
      [w1, w7, w11, w23, w62, w97, w102, w156] 7 (.node .leaf
      [w1, w7, w11, w26, w36, w49, w97, w156] 7 .leaf))
      [w1, w7, w11, w27, w35, w62, w76, w156] 7 (.node (.node .leaf
      [w1, w7, w11, w27, w36, w49, w97, w160] 7 .leaf)
      [w1, w7, w11, w35, w36, w49, w83, w160] 7 (.node .leaf
      [w1, w7, w11, w35, w36, w51, w76, w160] 7 .leaf))))
      [w1, w7, w11, w35, w36, w58, w83, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w7, w11, w35, w36, w59, w76, w156] 7 .leaf)
      [w1, w7, w11, w35, w38, w49, w76, w160] 7 (.node .leaf
      [w1, w7, w11, w35, w38, w58, w76, w156] 7 .leaf))
      [w1, w7, w11, w35, w45, w49, w83, w156] 7 (.node (.node .leaf
      [w1, w7, w11, w35, w45, w51, w76, w156] 7 .leaf)
      [w1, w7, w11, w35, w46, w49, w76, w156] 7 (.node .leaf
      [w1, w7, w13, w14, w23, w64, w76, w156] 7 .leaf)))
      [w1, w7, w14, w18, w23, w62, w76, w161] 7 (.node (.node (.node .leaf
      [w1, w7, w14, w23, w27, w62, w76, w161] 7 .leaf)
      [w1, w7, w14, w23, w33, w62, w83, w156] 7 (.node .leaf
      [w1, w7, w14, w23, w33, w64, w76, w156] 7 .leaf))
      [w1, w7, w14, w23, w36, w49, w80, w161] 7 (.node (.node .leaf
      [w1, w7, w14, w23, w36, w49, w81, w161] 7 .leaf)
      [w1, w7, w14, w23, w36, w49, w82, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w36, w49, w83, w161] 7 .leaf)))))
      [w1, w7, w14, w23, w36, w49, w83, w164] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w7, w14, w23, w36, w49, w95, w161] 7 .leaf)
      [w1, w7, w14, w23, w36, w49, w102, w161] 7 .leaf)
      [w1, w7, w14, w23, w36, w49, w113, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w36, w49, w123, w161] 7 .leaf))
      [w1, w7, w14, w23, w36, w49, w136, w161] 7 (.node (.node .leaf
      [w1, w7, w14, w23, w36, w50, w76, w161] 7 .leaf)
      [w1, w7, w14, w23, w36, w51, w75, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w36, w51, w76, w161] 7 .leaf)))
      [w1, w7, w14, w23, w36, w51, w76, w164] 7 (.node (.node (.node .leaf
      [w1, w7, w14, w23, w36, w51, w83, w161] 7 .leaf)
      [w1, w7, w14, w23, w36, w51, w91, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w36, w51, w97, w161] 7 .leaf))
      [w1, w7, w14, w23, w36, w51, w110, w161] 7 (.node (.node .leaf
      [w1, w7, w14, w23, w36, w51, w120, w161] 7 .leaf)
      [w1, w7, w14, w23, w36, w51, w133, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w36, w51, w136, w161] 7 .leaf))))
      [w1, w7, w14, w23, w36, w55, w83, w161] 7 (.node (.node (.node (.node .leaf
      [w1, w7, w14, w23, w36, w57, w76, w161] 7 .leaf)
      [w1, w7, w14, w23, w36, w58, w83, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w36, w59, w76, w161] 7 .leaf))
      [w1, w7, w14, w23, w36, w62, w83, w161] 7 (.node (.node .leaf
      [w1, w7, w14, w23, w36, w64, w76, w161] 7 .leaf)
      [w1, w7, w14, w23, w37, w49, w76, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w38, w49, w75, w161] 7 .leaf)))
      [w1, w7, w14, w23, w38, w49, w76, w161] 7 (.node (.node (.node .leaf
      [w1, w7, w14, w23, w38, w49, w76, w164] 7 .leaf)
      [w1, w7, w14, w23, w38, w49, w83, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w38, w49, w91, w161] 7 .leaf))
      [w1, w7, w14, w23, w38, w49, w97, w161] 7 (.node (.node .leaf
      [w1, w7, w14, w23, w38, w49, w110, w161] 7 .leaf)
      [w1, w7, w14, w23, w38, w49, w120, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w38, w49, w123, w161] 7 .leaf))))))
      [w1, w7, w14, w23, w38, w49, w133, w161] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w7, w14, w23, w38, w51, w76, w161] 7 .leaf)
      [w1, w7, w14, w23, w38, w55, w76, w161] 7 .leaf)
      [w1, w7, w14, w23, w38, w58, w76, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w38, w62, w76, w161] 7 .leaf))
      [w1, w7, w14, w23, w38, w64, w76, w161] 7 (.node (.node .leaf
      [w1, w7, w14, w23, w42, w49, w83, w161] 7 .leaf)
      [w1, w7, w14, w23, w42, w51, w76, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w44, w49, w76, w161] 7 .leaf)))
      [w1, w7, w14, w23, w45, w49, w83, w161] 7 (.node (.node (.node .leaf
      [w1, w7, w14, w23, w45, w51, w76, w161] 7 .leaf)
      [w1, w7, w14, w23, w46, w49, w76, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w49, w62, w83, w161] 7 .leaf))
      [w1, w7, w14, w23, w49, w64, w76, w161] 7 (.node (.node .leaf
      [w1, w7, w14, w23, w51, w62, w76, w161] 7 .leaf)
      [w1, w7, w14, w23, w51, w64, w76, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w62, w64, w76, w161] 7 .leaf))))
      [w1, w7, w14, w23, w62, w76, w83, w161] 7 (.node (.node (.node (.node .leaf
      [w1, w7, w14, w23, w62, w83, w156, w161] 7 .leaf)
      [w1, w7, w14, w23, w62, w83, w161] 7 (.node .leaf
      [w1, w7, w14, w23, w64, w76, w156, w161] 7 .leaf))
      [w1, w7, w14, w23, w64, w76, w161] 7 (.node (.node .leaf
      [w1, w7, w14, w23, w148, w161] 5 .leaf)
      [w1, w7, w14, w23, w149, w161] 5 (.node .leaf
      [w1, w7, w14, w26, w36, w49, w76, w161] 7 .leaf)))
      [w1, w7, w14, w27, w33, w62, w76, w156] 7 (.node (.node (.node .leaf
      [w1, w7, w14, w27, w36, w49, w76, w164] 7 .leaf)
      [w1, w7, w14, w33, w36, w49, w113, w156] 7 (.node .leaf
      [w1, w7, w14, w33, w36, w51, w110, w156] 7 .leaf))
      [w1, w7, w14, w33, w36, w58, w83, w156] 7 (.node (.node .leaf
      [w1, w7, w14, w33, w36, w59, w76, w156] 7 .leaf)
      [w1, w7, w14, w33, w38, w49, w110, w156] 7 (.node .leaf
      [w1, w7, w14, w33, w38, w58, w76, w156] 7 .leaf)))))
      [w1, w7, w14, w33, w45, w49, w83, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w7, w14, w33, w45, w51, w76, w156] 7 .leaf)
      [w1, w7, w14, w33, w46, w49, w76, w156] 7 .leaf)
      [w1, w7, w14, w62, w112, w161] 5 (.node .leaf
      [w1, w7, w14, w62, w113, w164] 5 .leaf))
      [w1, w7, w14, w64, w109, w161] 5 (.node (.node .leaf
      [w1, w7, w14, w64, w110, w164] 5 .leaf)
      [w1, w7, w14, w71, w83, w164] 5 (.node .leaf
      [w1, w7, w14, w72, w76, w164] 5 .leaf)))
      [w1, w7, w17, w23, w36, w49, w76, w161] 7 (.node (.node (.node .leaf
      [w1, w7, w18, w23, w36, w49, w97, w161] 7 .leaf)
      [w1, w7, w23, w27, w36, w49, w97, w161] 7 (.node .leaf
      [w1, w7, w23, w35, w36, w49, w83, w161] 7 .leaf))
      [w1, w7, w23, w35, w36, w51, w76, w161] 7 (.node (.node .leaf
      [w1, w7, w23, w35, w38, w49, w76, w161] 7 .leaf)
      [w1, w7, w23, w36, w38, w49, w97, w161] 7 (.node .leaf
      [w1, w7, w23, w36, w49, w51, w97, w161] 7 .leaf))))
      [w1, w7, w23, w36, w49, w83, w97, w161] 7 (.node (.node (.node (.node .leaf
      [w1, w7, w23, w36, w49, w97, w102, w161] 7 .leaf)
      [w1, w7, w23, w62, w100, w161] 5 (.node .leaf
      [w1, w7, w23, w62, w101, w161] 5 .leaf))
      [w1, w7, w23, w63, w97, w161] 5 (.node (.node .leaf
      [w1, w7, w23, w64, w96, w161] 5 .leaf)
      [w1, w7, w26, w62, w97, w161] 5 (.node .leaf
      [w1, w7, w27, w33, w36, w49, w97, w156] 7 .leaf)))
      [w1, w7, w27, w35, w36, w49, w76, w161] 7 (.node (.node (.node .leaf
      [w1, w7, w27, w62, w97, w164] 5 .leaf)
      [w1, w7, w33, w35, w36, w49, w83, w156] 7 (.node .leaf
      [w1, w7, w33, w35, w36, w51, w76, w156] 7 .leaf))
      [w1, w7, w33, w35, w38, w49, w76, w156] 7 (.node (.node .leaf
      [w1, w7, w35, w62, w83, w164] 5 .leaf)
      [w1, w7, w35, w64, w76, w164] 5 (.node .leaf
      [w1, w7, w35, w71, w83, w161] 5 .leaf)))))))))
      [w1, w7, w35, w72, w76, w161] 5 (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w8, w11, w14, w23, w62, w76, w156] 7 .leaf)
      [w1, w8, w11, w23, w36, w49, w97, w156] 7 .leaf)
      [w1, w8, w14, w23, w36, w49, w76, w161] 7 (.node .leaf
      [w1, w8, w23, w62, w97, w161] 5 .leaf))
      [w1, w9, w11, w14, w23, w36, w49, w76, w156] 9 (.node (.node .leaf
      [w1, w9, w11, w14, w23, w36, w132, w156] 7 .leaf)
      [w1, w9, w11, w14, w23, w49, w119, w156] 7 (.node .leaf
      [w1, w9, w11, w14, w23, w62, w75, w156] 7 .leaf)))
      [w1, w9, w11, w14, w23, w62, w76, w156] 7 (.node (.node (.node .leaf
      [w1, w9, w11, w14, w23, w62, w76, w160] 7 .leaf)
      [w1, w9, w11, w14, w23, w62, w76, w161] 7 (.node .leaf
      [w1, w9, w11, w14, w23, w62, w79, w156] 7 .leaf))
      [w1, w9, w11, w14, w23, w62, w83, w156] 7 (.node (.node .leaf
      [w1, w9, w11, w14, w23, w62, w91, w156] 7 .leaf)
      [w1, w9, w11, w14, w23, w62, w95, w156] 7 (.node .leaf
      [w1, w9, w11, w14, w23, w62, w97, w156] 7 .leaf))))
      [w1, w9, w11, w14, w23, w62, w110, w156] 7 (.node (.node (.node (.node (.node .leaf
      [w1, w9, w11, w14, w23, w62, w120, w156] 7 .leaf)
      [w1, w9, w11, w14, w23, w62, w133, w156] 7 .leaf)
      [w1, w9, w11, w14, w23, w62, w147, w156] 7 (.node .leaf
      [w1, w9, w11, w14, w23, w64, w76, w156] 7 .leaf))
      [w1, w9, w11, w14, w23, w68, w76, w156] 7 (.node (.node .leaf
      [w1, w9, w11, w14, w23, w70, w76, w156] 7 .leaf)
      [w1, w9, w11, w14, w23, w71, w76, w156] 7 (.node .leaf
      [w1, w9, w11, w14, w36, w49, w109, w156] 7 .leaf)))
      [w1, w9, w11, w14, w36, w49, w110, w160] 7 (.node (.node (.node .leaf
      [w1, w9, w11, w14, w36, w58, w76, w160] 7 .leaf)
      [w1, w9, w11, w14, w36, w58, w110, w156] 7 (.node .leaf
      [w1, w9, w11, w14, w45, w49, w76, w160] 7 .leaf))
      [w1, w9, w11, w14, w45, w49, w110, w156] 7 (.node (.node .leaf
      [w1, w9, w11, w14, w45, w58, w76, w156] 7 .leaf)
      [w1, w9, w11, w14, w62, w159] 5 (.node .leaf
      [w1, w9, w11, w23, w35, w62, w76, w156] 7 .leaf)))))
      [w1, w9, w11, w23, w36, w49, w96, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w9, w11, w23, w36, w49, w97, w156] 7 .leaf)
      [w1, w9, w11, w23, w36, w49, w97, w160] 7 .leaf)
      [w1, w9, w11, w23, w36, w49, w97, w161] 7 (.node .leaf
      [w1, w9, w11, w23, w36, w49, w118, w156] 7 .leaf))
      [w1, w9, w11, w23, w36, w58, w97, w156] 7 (.node (.node .leaf
      [w1, w9, w11, w23, w36, w62, w97, w156] 7 .leaf)
      [w1, w9, w11, w23, w45, w49, w97, w156] 7 (.node .leaf
      [w1, w9, w11, w23, w49, w62, w97, w156] 7 .leaf)))
      [w1, w9, w11, w23, w62, w76, w97, w156] 7 (.node (.node (.node .leaf
      [w1, w9, w11, w23, w62, w97, w156] 7 .leaf)
      [w1, w9, w11, w35, w36, w49, w76, w160] 7 (.node .leaf
      [w1, w9, w11, w35, w36, w58, w76, w156] 7 .leaf))
      [w1, w9, w11, w35, w45, w49, w76, w156] 7 (.node (.node .leaf
      [w1, w9, w11, w62, w118, w160] 5 .leaf)
      [w1, w9, w11, w71, w97, w160] 5 (.node .leaf
      [w1, w9, w11, w71, w118, w156] 5 .leaf))))
      [w1, w9, w13, w14, w23, w62, w76, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w9, w14, w23, w33, w62, w76, w156] 7 .leaf)
      [w1, w9, w14, w23, w36, w49, w75, w161] 7 (.node .leaf
      [w1, w9, w14, w23, w36, w49, w76, w161] 7 .leaf))
      [w1, w9, w14, w23, w36, w49, w76, w164] 7 (.node (.node .leaf
      [w1, w9, w14, w23, w36, w49, w83, w161] 7 .leaf)
      [w1, w9, w14, w23, w36, w49, w91, w161] 7 (.node .leaf
      [w1, w9, w14, w23, w36, w49, w95, w161] 7 .leaf)))
      [w1, w9, w14, w23, w36, w49, w97, w161] 7 (.node (.node (.node .leaf
      [w1, w9, w14, w23, w36, w49, w110, w161] 7 .leaf)
      [w1, w9, w14, w23, w36, w49, w120, w161] 7 (.node .leaf
      [w1, w9, w14, w23, w36, w49, w133, w161] 7 .leaf))
      [w1, w9, w14, w23, w36, w51, w76, w161] 7 (.node (.node .leaf
      [w1, w9, w14, w23, w36, w55, w76, w161] 7 .leaf)
      [w1, w9, w14, w23, w36, w57, w76, w161] 7 (.node .leaf
      [w1, w9, w14, w23, w36, w58, w76, w161] 7 .leaf))))))
      [w1, w9, w14, w23, w36, w62, w76, w161] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w9, w14, w23, w38, w49, w76, w161] 7 .leaf)
      [w1, w9, w14, w23, w42, w49, w76, w161] 7 .leaf)
      [w1, w9, w14, w23, w44, w49, w76, w161] 7 (.node .leaf
      [w1, w9, w14, w23, w45, w49, w76, w161] 7 .leaf))
      [w1, w9, w14, w23, w49, w62, w76, w161] 7 (.node (.node .leaf
      [w1, w9, w14, w23, w62, w76, w156, w161] 7 .leaf)
      [w1, w9, w14, w23, w62, w76, w161] 7 (.node .leaf
      [w1, w9, w14, w23, w146, w161] 5 .leaf)))
      [w1, w9, w14, w33, w36, w49, w110, w156] 7 (.node (.node (.node .leaf
      [w1, w9, w14, w33, w36, w58, w76, w156] 7 .leaf)
      [w1, w9, w14, w33, w45, w49, w76, w156] 7 (.node .leaf
      [w1, w9, w14, w62, w109, w161] 5 .leaf))
      [w1, w9, w14, w62, w110, w164] 5 (.node (.node .leaf
      [w1, w9, w14, w71, w76, w164] 5 .leaf)
      [w1, w9, w14, w71, w110, w161] 5 (.node .leaf
      [w1, w9, w23, w33, w36, w49, w97, w156] 7 .leaf))))
      [w1, w9, w23, w35, w36, w49, w76, w161] 7 (.node (.node (.node (.node .leaf
      [w1, w9, w23, w36, w49, w76, w97, w161] 7 .leaf)
      [w1, w9, w23, w36, w49, w97, w156, w161] 7 (.node .leaf
      [w1, w9, w23, w36, w49, w97, w161] 7 .leaf))
      [w1, w9, w23, w62, w96, w161] 5 (.node (.node .leaf
      [w1, w9, w23, w62, w97, w161] 5 .leaf)
      [w1, w9, w23, w62, w97, w164] 5 (.node .leaf
      [w1, w9, w23, w62, w118, w161] 5 .leaf)))
      [w1, w9, w23, w71, w97, w161] 5 (.node (.node (.node .leaf
      [w1, w9, w33, w35, w36, w49, w76, w156] 7 .leaf)
      [w1, w9, w33, w62, w118, w156] 5 (.node .leaf
      [w1, w9, w33, w71, w97, w156] 5 .leaf))
      [w1, w9, w35, w62, w76, w164] 5 (.node (.node .leaf
      [w1, w9, w35, w71, w76, w161] 5 .leaf)
      [w1, w9, w36, w49, w118, w164] 5 (.node .leaf
      [w1, w9, w36, w58, w97, w164] 5 .leaf)))))
      [w1, w9, w36, w58, w118, w161] 5 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w9, w45, w49, w97, w164] 5 .leaf)
      [w1, w9, w45, w49, w118, w161] 5 .leaf)
      [w1, w9, w45, w58, w97, w161] 5 (.node .leaf
      [w1, w10, w14, w23, w36, w49, w76, w156] 7 .leaf))
      [w1, w10, w23, w62, w97, w156] 5 (.node (.node .leaf
      [w1, w11, w14, w18, w23, w62, w91, w156] 7 .leaf)
      [w1, w11, w14, w18, w23, w68, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w21, w23, w62, w83, w156] 7 .leaf)))
      [w1, w11, w14, w21, w23, w64, w76, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w22, w23, w62, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w27, w62, w91, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w27, w68, w76, w156] 7 .leaf))
      [w1, w11, w14, w23, w29, w62, w83, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w29, w64, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w31, w62, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w49, w87, w156] 7 .leaf))))
      [w1, w11, w14, w23, w36, w49, w89, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w36, w49, w93, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w49, w94, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w49, w95, w156] 7 .leaf))
      [w1, w11, w14, w23, w36, w49, w95, w160] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w36, w49, w95, w161] 7 .leaf)
      [w1, w11, w14, w23, w36, w49, w108, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w49, w117, w156] 7 .leaf)))
      [w1, w11, w14, w23, w36, w49, w131, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w36, w49, w144, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w50, w91, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w51, w85, w156] 7 .leaf))
      [w1, w11, w14, w23, w36, w51, w90, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w36, w51, w91, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w51, w91, w160] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w51, w91, w161] 7 .leaf)))))))
      [w1, w11, w14, w23, w36, w51, w95, w156] 7 (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w36, w51, w107, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w51, w115, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w51, w128, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w51, w141, w156] 7 .leaf))
      [w1, w11, w14, w23, w36, w51, w144, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w36, w52, w83, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w53, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w54, w76, w156] 7 .leaf)))
      [w1, w11, w14, w23, w36, w55, w81, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w36, w55, w82, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w55, w83, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w55, w83, w160] 7 .leaf))
      [w1, w11, w14, w23, w36, w55, w83, w161] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w36, w55, w95, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w55, w102, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w55, w113, w156] 7 .leaf))))
      [w1, w11, w14, w23, w36, w55, w123, w156] 7 (.node (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w36, w55, w136, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w55, w144, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w56, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w57, w75, w156] 7 .leaf))
      [w1, w11, w14, w23, w36, w57, w76, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w36, w57, w76, w160] 7 .leaf)
      [w1, w11, w14, w23, w36, w57, w76, w161] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w57, w79, w156] 7 .leaf)))
      [w1, w11, w14, w23, w36, w57, w83, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w36, w57, w91, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w57, w95, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w57, w97, w156] 7 .leaf))
      [w1, w11, w14, w23, w36, w57, w110, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w36, w57, w120, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w57, w133, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w57, w136, w156] 7 .leaf)))))
      [w1, w11, w14, w23, w36, w57, w141, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w36, w57, w144, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w58, w95, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w59, w91, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w60, w83, w156] 7 .leaf))
      [w1, w11, w14, w23, w36, w61, w76, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w36, w62, w95, w156] 7 .leaf)
      [w1, w11, w14, w23, w36, w64, w91, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w36, w68, w83, w156] 7 .leaf)))
      [w1, w11, w14, w23, w36, w70, w76, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w37, w49, w91, w156] 7 .leaf)
      [w1, w11, w14, w23, w37, w55, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w38, w49, w85, w156] 7 .leaf))
      [w1, w11, w14, w23, w38, w49, w90, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w38, w49, w91, w156] 7 .leaf)
      [w1, w11, w14, w23, w38, w49, w91, w160] 7 (.node .leaf
      [w1, w11, w14, w23, w38, w49, w91, w161] 7 .leaf))))
      [w1, w11, w14, w23, w38, w49, w95, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w38, w49, w107, w156] 7 .leaf)
      [w1, w11, w14, w23, w38, w49, w115, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w38, w49, w128, w156] 7 .leaf))
      [w1, w11, w14, w23, w38, w49, w131, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w38, w49, w141, w156] 7 .leaf)
      [w1, w11, w14, w23, w38, w51, w91, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w38, w52, w76, w156] 7 .leaf)))
      [w1, w11, w14, w23, w38, w55, w75, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w38, w55, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w38, w55, w76, w160] 7 (.node .leaf
      [w1, w11, w14, w23, w38, w55, w76, w161] 7 .leaf))
      [w1, w11, w14, w23, w38, w55, w79, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w38, w55, w83, w156] 7 .leaf)
      [w1, w11, w14, w23, w38, w55, w91, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w38, w55, w97, w156] 7 .leaf))))))
      [w1, w11, w14, w23, w38, w55, w110, w156] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w38, w55, w120, w156] 7 .leaf)
      [w1, w11, w14, w23, w38, w55, w123, w156] 7 .leaf)
      [w1, w11, w14, w23, w38, w55, w133, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w38, w55, w141, w156] 7 .leaf))
      [w1, w11, w14, w23, w38, w57, w76, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w38, w58, w91, w156] 7 .leaf)
      [w1, w11, w14, w23, w38, w60, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w38, w62, w91, w156] 7 .leaf)))
      [w1, w11, w14, w23, w38, w64, w91, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w38, w68, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w38, w70, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w39, w49, w83, w156] 7 .leaf))
      [w1, w11, w14, w23, w39, w51, w76, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w40, w49, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w41, w49, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w42, w49, w81, w156] 7 .leaf))))
      [w1, w11, w14, w23, w42, w49, w82, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w42, w49, w83, w156] 7 .leaf)
      [w1, w11, w14, w23, w42, w49, w83, w160] 7 (.node .leaf
      [w1, w11, w14, w23, w42, w49, w83, w161] 7 .leaf))
      [w1, w11, w14, w23, w42, w49, w95, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w42, w49, w102, w156] 7 .leaf)
      [w1, w11, w14, w23, w42, w49, w113, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w42, w49, w123, w156] 7 .leaf)))
      [w1, w11, w14, w23, w42, w49, w131, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w42, w49, w136, w156] 7 .leaf)
      [w1, w11, w14, w23, w42, w50, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w42, w51, w75, w156] 7 .leaf))
      [w1, w11, w14, w23, w42, w51, w76, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w42, w51, w76, w160] 7 .leaf)
      [w1, w11, w14, w23, w42, w51, w76, w161] 7 (.node .leaf
      [w1, w11, w14, w23, w42, w51, w79, w156] 7 .leaf)))))
      [w1, w11, w14, w23, w42, w51, w83, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w42, w51, w91, w156] 7 .leaf)
      [w1, w11, w14, w23, w42, w51, w97, w156] 7 .leaf)
      [w1, w11, w14, w23, w42, w51, w110, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w42, w51, w120, w156] 7 .leaf))
      [w1, w11, w14, w23, w42, w51, w128, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w42, w51, w133, w156] 7 .leaf)
      [w1, w11, w14, w23, w42, w51, w136, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w42, w55, w83, w156] 7 .leaf)))
      [w1, w11, w14, w23, w42, w57, w76, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w42, w58, w83, w156] 7 .leaf)
      [w1, w11, w14, w23, w42, w59, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w42, w62, w83, w156] 7 .leaf))
      [w1, w11, w14, w23, w42, w64, w76, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w42, w68, w83, w156] 7 .leaf)
      [w1, w11, w14, w23, w42, w70, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w43, w49, w76, w156] 7 .leaf))))
      [w1, w11, w14, w23, w44, w49, w75, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w44, w49, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w44, w49, w76, w160] 7 (.node .leaf
      [w1, w11, w14, w23, w44, w49, w76, w161] 7 .leaf))
      [w1, w11, w14, w23, w44, w49, w79, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w44, w49, w83, w156] 7 .leaf)
      [w1, w11, w14, w23, w44, w49, w91, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w44, w49, w95, w156] 7 .leaf)))
      [w1, w11, w14, w23, w44, w49, w97, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w44, w49, w110, w156] 7 .leaf)
      [w1, w11, w14, w23, w44, w49, w120, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w44, w49, w123, w156] 7 .leaf))
      [w1, w11, w14, w23, w44, w49, w128, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w44, w49, w131, w156] 7 .leaf)
      [w1, w11, w14, w23, w44, w49, w133, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w44, w51, w76, w156] 7 .leaf))))))))
      [w1, w11, w14, w23, w44, w55, w76, w156] 7 (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w44, w57, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w44, w58, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w44, w62, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w44, w64, w76, w156] 7 .leaf))
      [w1, w11, w14, w23, w44, w68, w76, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w44, w70, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w45, w49, w95, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w45, w51, w91, w156] 7 .leaf)))
      [w1, w11, w14, w23, w45, w55, w83, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w45, w57, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w46, w49, w91, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w46, w55, w76, w156] 7 .leaf))
      [w1, w11, w14, w23, w47, w49, w83, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w47, w51, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w48, w49, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w49, w62, w95, w156] 7 .leaf))))
      [w1, w11, w14, w23, w49, w64, w91, w156] 7 (.node (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w49, w68, w83, w156] 7 .leaf)
      [w1, w11, w14, w23, w49, w70, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w51, w62, w91, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w51, w64, w91, w156] 7 .leaf))
      [w1, w11, w14, w23, w51, w68, w76, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w51, w70, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w55, w62, w83, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w55, w64, w76, w156] 7 .leaf)))
      [w1, w11, w14, w23, w55, w68, w83, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w55, w70, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w57, w62, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w57, w64, w76, w156] 7 .leaf))
      [w1, w11, w14, w23, w57, w68, w76, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w57, w70, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w62, w64, w91, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w62, w68, w83, w156] 7 .leaf)))))
      [w1, w11, w14, w23, w62, w70, w76, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w11, w14, w23, w62, w76, w95, w156] 7 .leaf)
      [w1, w11, w14, w23, w62, w83, w91, w156] 7 .leaf)
      [w1, w11, w14, w23, w62, w83, w95, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w62, w91, w95, w156] 7 .leaf))
      [w1, w11, w14, w23, w62, w95, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w64, w68, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w64, w70, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w64, w76, w91, w156] 7 .leaf)))
      [w1, w11, w14, w23, w64, w91, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w23, w68, w70, w76, w156] 7 .leaf)
      [w1, w11, w14, w23, w68, w76, w83, w156] 7 (.node .leaf
      [w1, w11, w14, w23, w68, w83, w156] 7 .leaf))
      [w1, w11, w14, w23, w70, w76, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w23, w70, w145] 5 .leaf)
      [w1, w11, w14, w23, w154, w156] 5 (.node .leaf
      [w1, w11, w14, w26, w36, w49, w91, w156] 7 .leaf))))
      [w1, w11, w14, w26, w36, w55, w76, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w11, w14, w26, w42, w49, w76, w156] 7 .leaf)
      [w1, w11, w14, w27, w29, w62, w76, w156] 7 (.node .leaf
      [w1, w11, w14, w27, w36, w49, w91, w160] 7 .leaf))
      [w1, w11, w14, w27, w36, w55, w76, w160] 7 (.node (.node .leaf
      [w1, w11, w14, w27, w42, w49, w76, w160] 7 .leaf)
      [w1, w11, w14, w28, w36, w49, w83, w156] 7 (.node .leaf
      [w1, w11, w14, w28, w36, w51, w76, w156] 7 .leaf)))
      [w1, w11, w14, w28, w38, w49, w76, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w14, w29, w36, w49, w83, w160] 7 .leaf)
      [w1, w11, w14, w29, w36, w51, w76, w160] 7 (.node .leaf
      [w1, w11, w14, w29, w38, w49, w76, w160] 7 .leaf))
      [w1, w11, w14, w30, w36, w49, w76, w156] 7 (.node (.node .leaf
      [w1, w11, w14, w31, w36, w49, w76, w160] 7 .leaf)
      [w1, w11, w14, w62, w117, w160] 5 (.node .leaf
      [w1, w11, w14, w64, w115, w160] 5 .leaf))))))
      [w1, w11, w14, w68, w113, w160] 5 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w11, w14, w70, w109, w156] 5 .leaf)
      [w1, w11, w14, w70, w110, w160] 5 .leaf)
      [w1, w11, w14, w71, w95, w160] 5 (.node .leaf
      [w1, w11, w14, w72, w91, w160] 5 .leaf))
      [w1, w11, w14, w73, w83, w160] 5 (.node (.node .leaf
      [w1, w11, w14, w74, w76, w160] 5 .leaf)
      [w1, w11, w17, w23, w36, w49, w91, w156] 7 (.node .leaf
      [w1, w11, w17, w23, w36, w55, w76, w156] 7 .leaf)))
      [w1, w11, w17, w23, w42, w49, w76, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w18, w21, w23, w62, w76, w156] 7 .leaf)
      [w1, w11, w18, w23, w36, w49, w107, w156] 7 (.node .leaf
      [w1, w11, w18, w23, w36, w55, w97, w156] 7 .leaf))
      [w1, w11, w18, w23, w42, w49, w97, w156] 7 (.node (.node .leaf
      [w1, w11, w19, w23, w36, w49, w83, w156] 7 .leaf)
      [w1, w11, w19, w23, w36, w51, w76, w156] 7 (.node .leaf
      [w1, w11, w19, w23, w38, w49, w76, w156] 7 .leaf))))
      [w1, w11, w20, w23, w36, w49, w76, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w11, w21, w23, w36, w49, w102, w156] 7 .leaf)
      [w1, w11, w21, w23, w36, w51, w97, w156] 7 (.node .leaf
      [w1, w11, w21, w23, w38, w49, w97, w156] 7 .leaf))
      [w1, w11, w22, w23, w36, w49, w97, w156] 7 (.node (.node .leaf
      [w1, w11, w23, w31, w36, w49, w97, w156] 7 .leaf)
      [w1, w11, w23, w35, w36, w49, w95, w156] 7 (.node .leaf
      [w1, w11, w23, w35, w36, w51, w91, w156] 7 .leaf)))
      [w1, w11, w23, w35, w36, w55, w83, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w23, w35, w36, w57, w76, w156] 7 .leaf)
      [w1, w11, w23, w35, w38, w49, w91, w156] 7 (.node .leaf
      [w1, w11, w23, w35, w38, w55, w76, w156] 7 .leaf))
      [w1, w11, w23, w35, w42, w49, w83, w156] 7 (.node (.node .leaf
      [w1, w11, w23, w35, w42, w51, w76, w156] 7 .leaf)
      [w1, w11, w23, w35, w44, w49, w76, w156] 7 (.node .leaf
      [w1, w11, w23, w36, w44, w49, w97, w156] 7 .leaf)))))
      [w1, w11, w23, w36, w49, w57, w97, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w11, w23, w36, w49, w95, w97, w156] 7 .leaf)
      [w1, w11, w23, w36, w49, w97, w108, w156] 7 .leaf)
      [w1, w11, w23, w36, w49, w102, w107, w156] 7 (.node .leaf
      [w1, w11, w23, w36, w51, w55, w97, w156] 7 .leaf))
      [w1, w11, w23, w38, w42, w49, w97, w156] 7 (.node (.node .leaf
      [w1, w11, w23, w62, w106, w156] 5 .leaf)
      [w1, w11, w23, w66, w97, w156] 5 (.node .leaf
      [w1, w11, w23, w70, w96, w156] 5 .leaf)))
      [w1, w11, w27, w29, w36, w49, w97, w156] 7 (.node (.node (.node .leaf
      [w1, w11, w27, w35, w36, w49, w91, w156] 7 .leaf)
      [w1, w11, w27, w35, w36, w55, w76, w156] 7 (.node .leaf
      [w1, w11, w27, w35, w42, w49, w76, w156] 7 .leaf))
      [w1, w11, w29, w35, w36, w49, w83, w156] 7 (.node (.node .leaf
      [w1, w11, w29, w35, w36, w51, w76, w156] 7 .leaf)
      [w1, w11, w29, w35, w38, w49, w76, w156] 7 (.node .leaf
      [w1, w11, w30, w62, w97, w156] 5 .leaf))))
      [w1, w11, w31, w35, w36, w49, w76, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w11, w31, w62, w97, w160] 5 .leaf)
      [w1, w11, w35, w62, w95, w160] 5 (.node .leaf
      [w1, w11, w35, w64, w91, w160] 5 .leaf))
      [w1, w11, w35, w68, w83, w160] 5 (.node (.node .leaf
      [w1, w11, w35, w70, w76, w160] 5 .leaf)
      [w1, w11, w35, w71, w95, w156] 5 (.node .leaf
      [w1, w11, w35, w72, w91, w156] 5 .leaf)))
      [w1, w11, w35, w73, w83, w156] 5 (.node (.node (.node .leaf
      [w1, w11, w35, w74, w76, w156] 5 .leaf)
      [w1, w13, w14, w23, w36, w57, w76, w156] 7 (.node .leaf
      [w1, w13, w14, w23, w38, w55, w76, w156] 7 .leaf))
      [w1, w13, w14, w23, w42, w51, w76, w156] 7 (.node (.node .leaf
      [w1, w13, w14, w23, w44, w49, w76, w156] 7 .leaf)
      [w1, w14, w18, w23, w36, w49, w91, w161] 7 (.node .leaf
      [w1, w14, w18, w23, w36, w55, w76, w161] 7 .leaf)))))))
      [w1, w14, w18, w23, w42, w49, w76, w161] 7 (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w14, w21, w23, w36, w49, w83, w161] 7 .leaf)
      [w1, w14, w21, w23, w36, w51, w76, w161] 7 .leaf)
      [w1, w14, w21, w23, w38, w49, w76, w161] 7 (.node .leaf
      [w1, w14, w22, w23, w36, w49, w76, w161] 7 .leaf))
      [w1, w14, w23, w27, w36, w49, w91, w161] 7 (.node (.node .leaf
      [w1, w14, w23, w27, w36, w55, w76, w161] 7 .leaf)
      [w1, w14, w23, w27, w42, w49, w76, w161] 7 (.node .leaf
      [w1, w14, w23, w29, w36, w49, w83, w161] 7 .leaf)))
      [w1, w14, w23, w29, w36, w51, w76, w161] 7 (.node (.node (.node .leaf
      [w1, w14, w23, w29, w38, w49, w76, w161] 7 .leaf)
      [w1, w14, w23, w31, w36, w49, w76, w161] 7 (.node .leaf
      [w1, w14, w23, w33, w36, w49, w95, w156] 7 .leaf))
      [w1, w14, w23, w33, w36, w51, w91, w156] 7 (.node (.node .leaf
      [w1, w14, w23, w33, w36, w55, w83, w156] 7 .leaf)
      [w1, w14, w23, w33, w36, w57, w76, w156] 7 (.node .leaf
      [w1, w14, w23, w33, w38, w49, w91, w156] 7 .leaf))))
      [w1, w14, w23, w33, w38, w55, w76, w156] 7 (.node (.node (.node (.node .leaf
      [w1, w14, w23, w33, w42, w49, w83, w156] 7 .leaf)
      [w1, w14, w23, w33, w42, w51, w76, w156] 7 (.node .leaf
      [w1, w14, w23, w33, w44, w49, w76, w156] 7 .leaf))
      [w1, w14, w23, w36, w38, w49, w91, w161] 7 (.node (.node .leaf
      [w1, w14, w23, w36, w38, w55, w76, w161] 7 .leaf)
      [w1, w14, w23, w36, w42, w49, w83, w161] 7 (.node .leaf
      [w1, w14, w23, w36, w42, w51, w76, w161] 7 .leaf)))
      [w1, w14, w23, w36, w44, w49, w76, w161] 7 (.node (.node (.node .leaf
      [w1, w14, w23, w36, w49, w51, w91, w161] 7 .leaf)
      [w1, w14, w23, w36, w49, w55, w83, w161] 7 (.node .leaf
      [w1, w14, w23, w36, w49, w57, w76, w161] 7 .leaf))
      [w1, w14, w23, w36, w49, w76, w95, w161] 7 (.node (.node .leaf
      [w1, w14, w23, w36, w49, w83, w91, w161] 7 .leaf)
      [w1, w14, w23, w36, w49, w83, w95, w161] 7 (.node .leaf
      [w1, w14, w23, w36, w49, w91, w95, w161] 7 .leaf)))))
      [w1, w14, w23, w36, w49, w95, w156, w161] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w14, w23, w36, w49, w95, w161] 7 .leaf)
      [w1, w14, w23, w36, w51, w55, w76, w161] 7 .leaf)
      [w1, w14, w23, w36, w51, w57, w76, w161] 7 (.node .leaf
      [w1, w14, w23, w36, w51, w76, w91, w161] 7 .leaf))
      [w1, w14, w23, w36, w51, w91, w156, w161] 7 (.node (.node .leaf
      [w1, w14, w23, w36, w51, w91, w161] 7 .leaf)
      [w1, w14, w23, w36, w55, w57, w76, w161] 7 (.node .leaf
      [w1, w14, w23, w36, w55, w76, w83, w161] 7 .leaf)))
      [w1, w14, w23, w36, w55, w83, w156, w161] 7 (.node (.node (.node .leaf
      [w1, w14, w23, w36, w55, w83, w161] 7 .leaf)
      [w1, w14, w23, w36, w57, w76, w156, w161] 7 (.node .leaf
      [w1, w14, w23, w36, w57, w76, w161] 7 .leaf))
      [w1, w14, w23, w36, w138, w161] 5 (.node (.node .leaf
      [w1, w14, w23, w36, w139, w161] 5 .leaf)
      [w1, w14, w23, w36, w142, w161] 5 (.node .leaf
      [w1, w14, w23, w36, w143, w161] 5 .leaf))))
      [w1, w14, w23, w38, w42, w49, w76, w161] 7 (.node (.node (.node (.node .leaf
      [w1, w14, w23, w38, w44, w49, w76, w161] 7 .leaf)
      [w1, w14, w23, w38, w49, w55, w76, w161] 7 (.node .leaf
      [w1, w14, w23, w38, w49, w76, w91, w161] 7 .leaf))
      [w1, w14, w23, w38, w49, w91, w156, w161] 7 (.node (.node .leaf
      [w1, w14, w23, w38, w49, w91, w161] 7 .leaf)
      [w1, w14, w23, w38, w55, w76, w156, w161] 7 (.node .leaf
      [w1, w14, w23, w38, w55, w76, w161] 7 .leaf)))
      [w1, w14, w23, w38, w137, w161] 5 (.node (.node (.node .leaf
      [w1, w14, w23, w38, w140, w161] 5 .leaf)
      [w1, w14, w23, w42, w44, w49, w76, w161] 7 (.node .leaf
      [w1, w14, w23, w42, w49, w51, w76, w161] 7 .leaf))
      [w1, w14, w23, w42, w49, w76, w83, w161] 7 (.node (.node .leaf
      [w1, w14, w23, w42, w49, w83, w156, w161] 7 .leaf)
      [w1, w14, w23, w42, w49, w83, w161] 7 (.node .leaf
      [w1, w14, w23, w42, w51, w76, w156, w161] 7 .leaf))))))
      [w1, w14, w23, w42, w51, w76, w161] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w14, w23, w42, w134, w161] 5 .leaf)
      [w1, w14, w23, w42, w135, w161] 5 .leaf)
      [w1, w14, w23, w44, w49, w76, w156, w161] 7 (.node .leaf
      [w1, w14, w23, w44, w49, w76, w161] 7 .leaf))
      [w1, w14, w23, w44, w132, w161] 5 (.node (.node .leaf
      [w1, w14, w23, w49, w125, w161] 5 .leaf)
      [w1, w14, w23, w49, w126, w161] 5 (.node .leaf
      [w1, w14, w23, w49, w129, w161] 5 .leaf)))
      [w1, w14, w23, w49, w130, w161] 5 (.node (.node (.node .leaf
      [w1, w14, w23, w51, w124, w161] 5 .leaf)
      [w1, w14, w23, w51, w127, w161] 5 (.node .leaf
      [w1, w14, w23, w55, w121, w161] 5 .leaf))
      [w1, w14, w23, w55, w122, w161] 5 (.node (.node .leaf
      [w1, w14, w23, w57, w119, w161] 5 .leaf)
      [w1, w14, w23, w62, w86, w161] 5 (.node .leaf
      [w1, w14, w23, w62, w87, w161] 5 .leaf))))
      [w1, w14, w23, w62, w88, w161] 5 (.node (.node (.node (.node .leaf
      [w1, w14, w23, w62, w89, w161] 5 .leaf)
      [w1, w14, w23, w62, w92, w161] 5 (.node .leaf
      [w1, w14, w23, w62, w93, w161] 5 .leaf))
      [w1, w14, w23, w62, w94, w161] 5 (.node (.node .leaf
      [w1, w14, w23, w62, w95, w161] 5 .leaf)
      [w1, w14, w23, w62, w95, w164] 5 (.node .leaf
      [w1, w14, w23, w62, w108, w161] 5 .leaf)))
      [w1, w14, w23, w62, w117, w161] 5 (.node (.node (.node .leaf
      [w1, w14, w23, w62, w131, w161] 5 .leaf)
      [w1, w14, w23, w62, w144, w161] 5 (.node .leaf
      [w1, w14, w23, w62, w155, w161] 5 .leaf))
      [w1, w14, w23, w63, w91, w161] 5 (.node (.node .leaf
      [w1, w14, w23, w64, w84, w161] 5 .leaf)
      [w1, w14, w23, w64, w85, w161] 5 (.node .leaf
      [w1, w14, w23, w64, w90, w161] 5 .leaf)))))
      [w1, w14, w23, w64, w91, w161] 5 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w14, w23, w64, w91, w164] 5 .leaf)
      [w1, w14, w23, w64, w95, w161] 5 .leaf)
      [w1, w14, w23, w64, w107, w161] 5 (.node .leaf
      [w1, w14, w23, w64, w115, w161] 5 .leaf))
      [w1, w14, w23, w64, w128, w161] 5 (.node (.node .leaf
      [w1, w14, w23, w64, w131, w161] 5 .leaf)
      [w1, w14, w23, w64, w141, w161] 5 (.node .leaf
      [w1, w14, w23, w64, w144, w161] 5 .leaf)))
      [w1, w14, w23, w64, w153, w161] 5 (.node (.node (.node .leaf
      [w1, w14, w23, w64, w155, w161] 5 .leaf)
      [w1, w14, w23, w65, w83, w161] 5 (.node .leaf
      [w1, w14, w23, w66, w76, w161] 5 .leaf))
      [w1, w14, w23, w67, w76, w161] 5 (.node (.node .leaf
      [w1, w14, w23, w68, w80, w161] 5 .leaf)
      [w1, w14, w23, w68, w81, w161] 5 (.node .leaf
      [w1, w14, w23, w68, w82, w161] 5 .leaf))))
      [w1, w14, w23, w68, w83, w161] 5 (.node (.node (.node (.node .leaf
      [w1, w14, w23, w68, w83, w164] 5 .leaf)
      [w1, w14, w23, w68, w95, w161] 5 (.node .leaf
      [w1, w14, w23, w68, w102, w161] 5 .leaf))
      [w1, w14, w23, w68, w113, w161] 5 (.node (.node .leaf
      [w1, w14, w23, w68, w123, w161] 5 .leaf)
      [w1, w14, w23, w68, w131, w161] 5 (.node .leaf
      [w1, w14, w23, w68, w136, w161] 5 .leaf)))
      [w1, w14, w23, w68, w144, w161] 5 (.node (.node (.node .leaf
      [w1, w14, w23, w68, w150, w161] 5 .leaf)
      [w1, w14, w23, w68, w155, w161] 5 (.node .leaf
      [w1, w14, w23, w69, w76, w161] 5 .leaf))
      [w1, w14, w23, w70, w75, w161] 5 (.node (.node .leaf
      [w1, w14, w23, w70, w76, w161] 5 .leaf)
      [w1, w14, w23, w70, w76, w164] 5 (.node .leaf
      [w1, w14, w23, w70, w83, w161] 5 .leaf))))))))))
      [w1, w14, w23, w70, w91, w161] 5 (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w14, w23, w70, w95, w161] 5 .leaf)
      [w1, w14, w23, w70, w97, w161] 5 .leaf)
      [w1, w14, w23, w70, w110, w161] 5 (.node .leaf
      [w1, w14, w23, w70, w120, w161] 5 .leaf))
      [w1, w14, w23, w70, w123, w161] 5 (.node (.node .leaf
      [w1, w14, w23, w70, w128, w161] 5 .leaf)
      [w1, w14, w23, w70, w131, w161] 5 (.node .leaf
      [w1, w14, w23, w70, w133, w161] 5 .leaf)))
      [w1, w14, w23, w70, w136, w161] 5 (.node (.node (.node .leaf
      [w1, w14, w23, w70, w141, w161] 5 .leaf)
      [w1, w14, w23, w70, w144, w161] 5 (.node .leaf
      [w1, w14, w23, w70, w147, w161] 5 .leaf))
      [w1, w14, w23, w70, w150, w161] 5 (.node (.node .leaf
      [w1, w14, w23, w70, w153, w161] 5 .leaf)
      [w1, w14, w23, w70, w155, w161] 5 (.node .leaf
      [w1, w14, w23, w71, w95, w161] 5 .leaf))))
      [w1, w14, w23, w72, w91, w161] 5 (.node (.node (.node (.node (.node .leaf
      [w1, w14, w23, w73, w83, w161] 5 .leaf)
      [w1, w14, w23, w74, w76, w161] 5 .leaf)
      [w1, w14, w26, w62, w91, w161] 5 (.node .leaf
      [w1, w14, w26, w68, w76, w161] 5 .leaf))
      [w1, w14, w27, w29, w36, w49, w76, w161] 7 (.node (.node .leaf
      [w1, w14, w27, w33, w36, w49, w91, w156] 7 .leaf)
      [w1, w14, w27, w33, w36, w55, w76, w156] 7 (.node .leaf
      [w1, w14, w27, w33, w42, w49, w76, w156] 7 .leaf)))
      [w1, w14, w27, w62, w91, w164] 5 (.node (.node (.node .leaf
      [w1, w14, w27, w68, w76, w164] 5 .leaf)
      [w1, w14, w28, w62, w83, w161] 5 (.node .leaf
      [w1, w14, w28, w64, w76, w161] 5 .leaf))
      [w1, w14, w29, w33, w36, w49, w83, w156] 7 (.node (.node .leaf
      [w1, w14, w29, w33, w36, w51, w76, w156] 7 .leaf)
      [w1, w14, w29, w33, w38, w49, w76, w156] 7 (.node .leaf
      [w1, w14, w29, w62, w83, w164] 5 .leaf)))))
      [w1, w14, w29, w64, w76, w164] 5 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w14, w30, w62, w76, w161] 5 .leaf)
      [w1, w14, w31, w33, w36, w49, w76, w156] 7 .leaf)
      [w1, w14, w31, w62, w76, w164] 5 (.node .leaf
      [w1, w14, w32, w62, w76, w156] 5 .leaf))
      [w1, w14, w33, w62, w117, w156] 5 (.node (.node .leaf
      [w1, w14, w33, w64, w115, w156] 5 .leaf)
      [w1, w14, w33, w68, w113, w156] 5 (.node .leaf
      [w1, w14, w33, w70, w110, w156] 5 .leaf)))
      [w1, w14, w33, w71, w95, w156] 5 (.node (.node (.node .leaf
      [w1, w14, w33, w72, w91, w156] 5 .leaf)
      [w1, w14, w33, w73, w83, w156] 5 (.node .leaf
      [w1, w14, w33, w74, w76, w156] 5 .leaf))
      [w1, w14, w36, w49, w116, w161] 5 (.node (.node .leaf
      [w1, w14, w36, w49, w117, w164] 5 .leaf)
      [w1, w14, w36, w51, w114, w161] 5 (.node .leaf
      [w1, w14, w36, w51, w115, w164] 5 .leaf))))
      [w1, w14, w36, w55, w112, w161] 5 (.node (.node (.node (.node .leaf
      [w1, w14, w36, w55, w113, w164] 5 .leaf)
      [w1, w14, w36, w57, w109, w161] 5 (.node .leaf
      [w1, w14, w36, w57, w110, w164] 5 .leaf))
      [w1, w14, w36, w58, w95, w164] 5 (.node (.node .leaf
      [w1, w14, w36, w59, w91, w164] 5 .leaf)
      [w1, w14, w36, w60, w83, w164] 5 (.node .leaf
      [w1, w14, w36, w61, w76, w164] 5 .leaf)))
      [w1, w14, w38, w49, w114, w161] 5 (.node (.node (.node .leaf
      [w1, w14, w38, w49, w115, w164] 5 .leaf)
      [w1, w14, w38, w55, w109, w161] 5 (.node .leaf
      [w1, w14, w38, w55, w110, w164] 5 .leaf))
      [w1, w14, w38, w58, w91, w164] 5 (.node (.node .leaf
      [w1, w14, w38, w60, w76, w164] 5 .leaf)
      [w1, w14, w42, w49, w112, w161] 5 (.node .leaf
      [w1, w14, w42, w49, w113, w164] 5 .leaf))))))
      [w1, w14, w42, w51, w109, w161] 5 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w14, w42, w51, w110, w164] 5 .leaf)
      [w1, w14, w42, w58, w83, w164] 5 .leaf)
      [w1, w14, w42, w59, w76, w164] 5 (.node .leaf
      [w1, w14, w44, w49, w109, w161] 5 .leaf))
      [w1, w14, w44, w49, w110, w164] 5 (.node (.node .leaf
      [w1, w14, w44, w58, w76, w164] 5 .leaf)
      [w1, w14, w44, w58, w110, w161] 5 (.node .leaf
      [w1, w14, w45, w49, w95, w164] 5 .leaf)))
      [w1, w14, w45, w51, w91, w164] 5 (.node (.node (.node .leaf
      [w1, w14, w45, w55, w83, w164] 5 .leaf)
      [w1, w14, w45, w57, w76, w164] 5 (.node .leaf
      [w1, w14, w45, w57, w110, w161] 5 .leaf))
      [w1, w14, w45, w58, w95, w161] 5 (.node (.node .leaf
      [w1, w14, w46, w49, w91, w164] 5 .leaf)
      [w1, w14, w46, w55, w76, w164] 5 (.node .leaf
      [w1, w14, w47, w49, w83, w164] 5 .leaf))))
      [w1, w14, w47, w51, w76, w164] 5 (.node (.node (.node (.node .leaf
      [w1, w14, w48, w49, w76, w164] 5 .leaf)
      [w1, w17, w23, w62, w91, w161] 5 (.node .leaf
      [w1, w17, w23, w68, w76, w161] 5 .leaf))
      [w1, w18, w21, w23, w36, w49, w76, w161] 7 (.node (.node .leaf
      [w1, w18, w23, w62, w107, w161] 5 .leaf)
      [w1, w18, w23, w68, w97, w161] 5 (.node .leaf
      [w1, w19, w23, w62, w83, w161] 5 .leaf)))
      [w1, w19, w23, w64, w76, w161] 5 (.node (.node (.node .leaf
      [w1, w20, w23, w62, w76, w161] 5 .leaf)
      [w1, w21, w23, w62, w102, w161] 5 (.node .leaf
      [w1, w21, w23, w64, w97, w161] 5 .leaf))
      [w1, w22, w23, w62, w97, w161] 5 (.node (.node .leaf
      [w1, w23, w31, w62, w97, w161] 5 .leaf)
      [w1, w23, w35, w62, w95, w161] 5 (.node .leaf
      [w1, w23, w35, w64, w91, w161] 5 .leaf)))))
      [w1, w23, w35, w68, w83, w161] 5 (.node (.node (.node (.node (.node (.node .leaf
      [w1, w23, w35, w70, w76, w161] 5 .leaf)
      [w1, w23, w36, w49, w105, w161] 5 .leaf)
      [w1, w23, w36, w49, w106, w161] 5 (.node .leaf
      [w1, w23, w36, w51, w103, w161] 5 .leaf))
      [w1, w23, w36, w53, w97, w161] 5 (.node (.node .leaf
      [w1, w23, w36, w55, w100, w161] 5 .leaf)
      [w1, w23, w36, w57, w96, w161] 5 (.node .leaf
      [w1, w23, w38, w49, w103, w161] 5 .leaf)))
      [w1, w23, w38, w55, w96, w161] 5 (.node (.node (.node .leaf
      [w1, w23, w40, w49, w97, w161] 5 .leaf)
      [w1, w23, w42, w49, w100, w161] 5 (.node .leaf
      [w1, w23, w42, w51, w96, w161] 5 .leaf))
      [w1, w23, w44, w49, w96, w161] 5 (.node (.node .leaf
      [w1, w23, w44, w62, w97, w161] 5 .leaf)
      [w1, w23, w57, w62, w97, w161] 5 (.node .leaf
      [w1, w23, w62, w70, w97, w161] 5 .leaf))))
      [w1, w23, w62, w95, w97, w161] 5 (.node (.node (.node (.node .leaf
      [w1, w23, w62, w97, w108, w161] 5 .leaf)
      [w1, w23, w62, w102, w107, w161] 5 (.node .leaf
      [w1, w23, w64, w68, w97, w161] 5 .leaf))
      [w1, w27, w29, w62, w97, w161] 5 (.node (.node .leaf
      [w1, w27, w35, w62, w91, w161] 5 .leaf)
      [w1, w27, w35, w68, w76, w161] 5 (.node .leaf
      [w1, w29, w35, w62, w83, w161] 5 .leaf)))
      [w1, w29, w35, w64, w76, w161] 5 (.node (.node (.node .leaf
      [w1, w30, w36, w49, w97, w161] 5 .leaf)
      [w1, w31, w33, w62, w97, w156] 5 (.node .leaf
      [w1, w31, w35, w62, w76, w161] 5 .leaf))
      [w1, w31, w36, w49, w97, w164] 5 (.node (.node .leaf
      [w1, w32, w36, w49, w97, w156] 5 .leaf)
      [w1, w33, w35, w62, w95, w156] 5 (.node .leaf
      [w1, w33, w35, w64, w91, w156] 5 .leaf)))))))
      [w1, w33, w35, w68, w83, w156] 5 (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w1, w33, w35, w70, w76, w156] 5 .leaf)
      [w1, w35, w36, w49, w95, w164] 5 .leaf)
      [w1, w35, w36, w51, w91, w164] 5 (.node .leaf
      [w1, w35, w36, w55, w83, w164] 5 .leaf))
      [w1, w35, w36, w57, w76, w164] 5 (.node (.node .leaf
      [w1, w35, w36, w58, w95, w161] 5 .leaf)
      [w1, w35, w36, w59, w91, w161] 5 (.node .leaf
      [w1, w35, w36, w60, w83, w161] 5 .leaf)))
      [w1, w35, w36, w61, w76, w161] 5 (.node (.node (.node .leaf
      [w1, w35, w38, w49, w91, w164] 5 .leaf)
      [w1, w35, w38, w55, w76, w164] 5 (.node .leaf
      [w1, w35, w38, w58, w91, w161] 5 .leaf))
      [w1, w35, w38, w60, w76, w161] 5 (.node (.node .leaf
      [w1, w35, w42, w49, w83, w164] 5 .leaf)
      [w1, w35, w42, w51, w76, w164] 5 (.node .leaf
      [w1, w35, w42, w58, w83, w161] 5 .leaf))))
      [w1, w35, w42, w59, w76, w161] 5 (.node (.node (.node (.node (.node .leaf
      [w1, w35, w44, w49, w76, w164] 5 .leaf)
      [w1, w35, w44, w58, w76, w161] 5 .leaf)
      [w1, w35, w45, w49, w95, w161] 5 (.node .leaf
      [w1, w35, w45, w51, w91, w161] 5 .leaf))
      [w1, w35, w45, w55, w83, w161] 5 (.node (.node .leaf
      [w1, w35, w45, w57, w76, w161] 5 .leaf)
      [w1, w35, w46, w49, w91, w161] 5 (.node .leaf
      [w1, w35, w46, w55, w76, w161] 5 .leaf)))
      [w1, w35, w47, w49, w83, w161] 5 (.node (.node (.node .leaf
      [w1, w35, w47, w51, w76, w161] 5 .leaf)
      [w1, w35, w48, w49, w76, w161] 5 (.node .leaf
      [w2, w7, w11, w14, w23, w62, w79, w156] 7 .leaf))
      [w2, w7, w13, w14, w23, w62, w76, w156] 7 (.node (.node .leaf
      [w2, w13, w14, w23, w36, w55, w76, w156] 7 .leaf)
      [w2, w13, w14, w23, w42, w49, w76, w156] 7 (.node .leaf
      [w3, w4, w11, w14, w23, w62, w79, w156] 7 .leaf)))))
      [w3, w4, w13, w14, w23, w62, w76, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w3, w7, w11, w13, w14, w23, w36, w49, w76, w156] 9 .leaf)
      [w3, w7, w11, w13, w23, w62, w97, w156] 7 .leaf)
      [w3, w7, w11, w14, w16, w23, w36, w49, w76, w156] 9 (.node .leaf
      [w3, w7, w11, w14, w23, w25, w36, w49, w76, w156] 9 .leaf))
      [w3, w7, w11, w14, w23, w36, w49, w76, w79, w156] 9 (.node (.node .leaf
      [w3, w7, w11, w14, w23, w36, w49, w76, w156, w158] 9 .leaf)
      [w3, w7, w11, w14, w23, w36, w49, w79, w156] 9 (.node .leaf
      [w3, w7, w11, w14, w23, w36, w132, w158] 7 .leaf)))
      [w3, w7, w11, w14, w23, w49, w119, w158] 7 (.node (.node (.node .leaf
      [w3, w7, w11, w14, w23, w62, w75, w158] 7 .leaf)
      [w3, w7, w11, w14, w23, w62, w76, w157] 7 (.node .leaf
      [w3, w7, w11, w14, w23, w62, w77, w156] 7 .leaf))
      [w3, w7, w11, w14, w23, w62, w78, w156] 7 (.node (.node .leaf
      [w3, w7, w11, w14, w23, w62, w79, w156] 7 .leaf)
      [w3, w7, w11, w14, w23, w62, w79, w160] 7 (.node .leaf
      [w3, w7, w11, w14, w23, w62, w99, w156] 7 .leaf))))
      [w3, w7, w11, w14, w23, w62, w111, w156] 7 (.node (.node (.node (.node .leaf
      [w3, w7, w11, w14, w23, w71, w79, w156] 7 .leaf)
      [w3, w7, w11, w14, w24, w62, w76, w156] 7 (.node .leaf
      [w3, w7, w11, w14, w25, w62, w76, w160] 7 .leaf))
      [w3, w7, w11, w14, w25, w71, w76, w156] 7 (.node (.node .leaf
      [w3, w7, w11, w14, w36, w49, w109, w158] 7 .leaf)
      [w3, w7, w11, w14, w36, w49, w111, w160] 7 (.node .leaf
      [w3, w7, w11, w14, w36, w58, w79, w160] 7 .leaf)))
      [w3, w7, w11, w14, w36, w58, w111, w156] 7 (.node (.node (.node .leaf
      [w3, w7, w11, w14, w45, w49, w79, w160] 7 .leaf)
      [w3, w7, w11, w14, w45, w49, w111, w156] 7 (.node .leaf
      [w3, w7, w11, w14, w45, w58, w79, w156] 7 .leaf))
      [w3, w7, w11, w15, w23, w62, w76, w156] 7 (.node (.node .leaf
      [w3, w7, w11, w16, w23, w62, w97, w156] 7 .leaf)
      [w3, w7, w11, w23, w25, w62, w97, w156] 7 (.node .leaf
      [w3, w7, w11, w23, w35, w62, w79, w156] 7 .leaf))))))
      [w3, w7, w11, w23, w36, w49, w96, w158] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w3, w7, w11, w23, w62, w79, w97, w156] 7 .leaf)
      [w3, w7, w11, w23, w62, w97, w99, w156] 7 .leaf)
      [w3, w7, w11, w23, w62, w97, w156, w158] 7 (.node .leaf
      [w3, w7, w11, w25, w35, w62, w76, w156] 7 .leaf))
      [w3, w7, w11, w25, w36, w49, w97, w160] 7 (.node (.node .leaf
      [w3, w7, w11, w25, w36, w58, w97, w156] 7 .leaf)
      [w3, w7, w11, w25, w45, w49, w97, w156] 7 (.node .leaf
      [w3, w7, w11, w35, w36, w49, w79, w160] 7 .leaf)))
      [w3, w7, w11, w35, w36, w58, w79, w156] 7 (.node (.node (.node .leaf
      [w3, w7, w11, w35, w45, w49, w79, w156] 7 .leaf)
      [w3, w7, w12, w14, w23, w62, w76, w156] 7 (.node .leaf
      [w3, w7, w13, w14, w23, w36, w49, w76, w156] 9 .leaf))
      [w3, w7, w13, w14, w23, w36, w132, w156] 7 (.node (.node .leaf
      [w3, w7, w13, w14, w23, w49, w119, w156] 7 .leaf)
      [w3, w7, w13, w14, w23, w62, w75, w156] 7 (.node .leaf
      [w3, w7, w13, w14, w23, w62, w76, w156] 7 .leaf))))
      [w3, w7, w13, w14, w23, w62, w76, w160] 7 (.node (.node (.node (.node .leaf
      [w3, w7, w13, w14, w23, w62, w76, w161] 7 .leaf)
      [w3, w7, w13, w14, w23, w62, w79, w156] 7 (.node .leaf
      [w3, w7, w13, w14, w23, w62, w83, w156] 7 .leaf))
      [w3, w7, w13, w14, w23, w62, w91, w156] 7 (.node (.node .leaf
      [w3, w7, w13, w14, w23, w62, w97, w156] 7 .leaf)
      [w3, w7, w13, w14, w23, w62, w110, w156] 7 (.node .leaf
      [w3, w7, w13, w14, w23, w62, w120, w156] 7 .leaf)))
      [w3, w7, w13, w14, w23, w62, w133, w156] 7 (.node (.node (.node .leaf
      [w3, w7, w13, w14, w23, w62, w147, w156] 7 .leaf)
      [w3, w7, w13, w14, w23, w64, w76, w156] 7 (.node .leaf
      [w3, w7, w13, w14, w23, w68, w76, w156] 7 .leaf))
      [w3, w7, w13, w14, w23, w71, w76, w156] 7 (.node (.node .leaf
      [w3, w7, w13, w14, w36, w49, w109, w156] 7 .leaf)
      [w3, w7, w13, w14, w36, w49, w110, w160] 7 (.node .leaf
      [w3, w7, w13, w14, w36, w58, w76, w160] 7 .leaf)))))
      [w3, w7, w13, w14, w36, w58, w110, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w3, w7, w13, w14, w45, w49, w76, w160] 7 .leaf)
      [w3, w7, w13, w14, w45, w49, w110, w156] 7 .leaf)
      [w3, w7, w13, w14, w45, w58, w76, w156] 7 (.node .leaf
      [w3, w7, w13, w14, w62, w159] 5 .leaf))
      [w3, w7, w13, w23, w35, w62, w76, w156] 7 (.node (.node .leaf
      [w3, w7, w13, w23, w36, w49, w96, w156] 7 .leaf)
      [w3, w7, w13, w23, w36, w49, w97, w161] 7 (.node .leaf
      [w3, w7, w13, w35, w36, w49, w76, w160] 7 .leaf)))
      [w3, w7, w13, w35, w36, w58, w76, w156] 7 (.node (.node (.node .leaf
      [w3, w7, w13, w35, w45, w49, w76, w156] 7 .leaf)
      [w3, w7, w14, w16, w23, w62, w76, w161] 7 (.node .leaf
      [w3, w7, w14, w23, w25, w62, w76, w161] 7 .leaf))
      [w3, w7, w14, w23, w33, w62, w79, w156] 7 (.node (.node .leaf
      [w3, w7, w14, w23, w34, w62, w76, w156] 7 .leaf)
      [w3, w7, w14, w23, w36, w49, w75, w163] 7 (.node .leaf
      [w3, w7, w14, w23, w62, w76, w79, w161] 7 .leaf))))
      [w3, w7, w14, w23, w62, w76, w156, w163] 7 (.node (.node (.node (.node .leaf
      [w3, w7, w14, w23, w62, w76, w158, w161] 7 .leaf)
      [w3, w7, w14, w23, w62, w76, w161, w163] 7 (.node .leaf
      [w3, w7, w14, w23, w62, w79, w156, w161] 7 .leaf))
      [w3, w7, w14, w23, w146, w163] 5 (.node (.node .leaf
      [w3, w7, w14, w25, w36, w58, w76, w161] 7 .leaf)
      [w3, w7, w14, w25, w45, w49, w76, w161] 7 (.node .leaf
      [w3, w7, w14, w33, w36, w58, w79, w156] 7 .leaf)))
      [w3, w7, w14, w33, w45, w49, w79, w156] 7 (.node (.node (.node .leaf
      [w3, w7, w14, w34, w36, w58, w76, w156] 7 .leaf)
      [w3, w7, w14, w34, w45, w49, w76, w156] 7 (.node .leaf
      [w3, w7, w14, w62, w109, w163] 5 .leaf))
      [w3, w7, w16, w23, w36, w49, w97, w161] 7 (.node (.node .leaf
      [w3, w7, w23, w25, w36, w49, w97, w161] 7 .leaf)
      [w3, w7, w23, w36, w49, w79, w97, w161] 7 (.node .leaf
      [w3, w7, w23, w36, w49, w97, w99, w161] 7 .leaf))))))))
      [w3, w7, w23, w36, w49, w97, w158, w161] 7 (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w3, w7, w23, w36, w49, w97, w161, w163] 7 .leaf)
      [w3, w7, w23, w62, w96, w163] 5 .leaf)
      [w3, w7, w23, w62, w97, w162] 5 (.node .leaf
      [w3, w7, w23, w62, w98, w161] 5 .leaf))
      [w3, w7, w24, w62, w97, w161] 5 (.node (.node .leaf
      [w3, w7, w25, w35, w36, w49, w76, w161] 7 .leaf)
      [w3, w7, w25, w71, w97, w161] 5 (.node .leaf
      [w3, w7, w33, w35, w36, w49, w79, w156] 7 .leaf)))
      [w3, w7, w34, w35, w36, w49, w76, w156] 7 (.node (.node (.node .leaf
      [w3, w9, w11, w14, w23, w62, w79, w156] 7 .leaf)
      [w3, w9, w13, w14, w23, w62, w76, w156] 7 (.node .leaf
      [w3, w11, w13, w14, w23, w62, w91, w156] 7 .leaf))
      [w3, w11, w13, w14, w23, w68, w76, w156] 7 (.node (.node .leaf
      [w3, w11, w14, w16, w23, w62, w91, w156] 7 .leaf)
      [w3, w11, w14, w16, w23, w68, w76, w156] 7 (.node .leaf
      [w3, w11, w14, w21, w23, w62, w79, w156] 7 .leaf))))
      [w3, w11, w14, w23, w25, w62, w91, w156] 7 (.node (.node (.node (.node (.node .leaf
      [w3, w11, w14, w23, w25, w68, w76, w156] 7 .leaf)
      [w3, w11, w14, w23, w29, w62, w79, w156] 7 .leaf)
      [w3, w11, w14, w23, w36, w49, w90, w158] 7 (.node .leaf
      [w3, w11, w14, w23, w36, w52, w79, w156] 7 .leaf))
      [w3, w11, w14, w23, w36, w55, w75, w158] 7 (.node (.node .leaf
      [w3, w11, w14, w23, w36, w55, w78, w156] 7 .leaf)
      [w3, w11, w14, w23, w39, w49, w79, w156] 7 (.node .leaf
      [w3, w11, w14, w23, w42, w49, w75, w158] 7 .leaf)))
      [w3, w11, w14, w23, w42, w49, w78, w156] 7 (.node (.node (.node .leaf
      [w3, w11, w14, w23, w42, w62, w79, w156] 7 .leaf)
      [w3, w11, w14, w23, w55, w62, w79, w156] 7 (.node .leaf
      [w3, w11, w14, w23, w62, w68, w79, w156] 7 .leaf))
      [w3, w11, w14, w23, w62, w79, w91, w156] 7 (.node (.node .leaf
      [w3, w11, w14, w23, w62, w91, w156, w158] 7 .leaf)
      [w3, w11, w14, w23, w68, w76, w156, w158] 7 (.node .leaf
      [w3, w11, w14, w23, w152, w158] 5 .leaf)))))
      [w3, w11, w14, w25, w29, w62, w76, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w3, w11, w14, w25, w36, w49, w91, w160] 7 .leaf)
      [w3, w11, w14, w25, w36, w55, w76, w160] 7 .leaf)
      [w3, w11, w14, w25, w36, w58, w91, w156] 7 (.node .leaf
      [w3, w11, w14, w25, w36, w60, w76, w156] 7 .leaf))
      [w3, w11, w14, w25, w42, w49, w76, w160] 7 (.node (.node .leaf
      [w3, w11, w14, w25, w42, w58, w76, w156] 7 .leaf)
      [w3, w11, w14, w25, w45, w49, w91, w156] 7 (.node .leaf
      [w3, w11, w14, w25, w45, w55, w76, w156] 7 .leaf)))
      [w3, w11, w14, w25, w47, w49, w76, w156] 7 (.node (.node (.node .leaf
      [w3, w11, w14, w28, w36, w49, w79, w156] 7 .leaf)
      [w3, w11, w14, w29, w36, w49, w79, w160] 7 (.node .leaf
      [w3, w11, w14, w68, w109, w158] 5 .leaf))
      [w3, w11, w16, w21, w23, w62, w76, w156] 7 (.node (.node .leaf
      [w3, w11, w16, w23, w36, w49, w107, w156] 7 .leaf)
      [w3, w11, w16, w23, w36, w55, w97, w156] 7 (.node .leaf
      [w3, w11, w16, w23, w42, w49, w97, w156] 7 .leaf))))
      [w3, w11, w19, w23, w36, w49, w79, w156] 7 (.node (.node (.node (.node .leaf
      [w3, w11, w21, w23, w36, w49, w99, w156] 7 .leaf)
      [w3, w11, w23, w36, w49, w99, w107, w156] 7 (.node .leaf
      [w3, w11, w23, w68, w96, w158] 5 .leaf))
      [w3, w11, w25, w29, w36, w49, w97, w156] 7 (.node (.node .leaf
      [w3, w11, w25, w35, w36, w49, w91, w156] 7 .leaf)
      [w3, w11, w25, w35, w36, w55, w76, w156] 7 (.node .leaf
      [w3, w11, w25, w35, w42, w49, w76, w156] 7 .leaf)))
      [w3, w11, w29, w35, w36, w49, w79, w156] 7 (.node (.node (.node .leaf
      [w3, w13, w14, w21, w23, w62, w76, w156] 7 .leaf)
      [w3, w13, w14, w23, w29, w62, w76, w156] 7 (.node .leaf
      [w3, w13, w14, w23, w36, w49, w90, w156] 7 .leaf))
      [w3, w13, w14, w23, w36, w49, w91, w161] 7 (.node (.node .leaf
      [w3, w13, w14, w23, w36, w52, w76, w156] 7 .leaf)
      [w3, w13, w14, w23, w36, w55, w75, w156] 7 (.node .leaf
      [w3, w13, w14, w23, w36, w55, w76, w156] 7 .leaf))))))
      [w3, w13, w14, w23, w36, w55, w76, w160] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w3, w13, w14, w23, w36, w55, w76, w161] 7 .leaf)
      [w3, w13, w14, w23, w36, w55, w79, w156] 7 .leaf)
      [w3, w13, w14, w23, w36, w55, w83, w156] 7 (.node .leaf
      [w3, w13, w14, w23, w36, w55, w91, w156] 7 .leaf))
      [w3, w13, w14, w23, w36, w55, w97, w156] 7 (.node (.node .leaf
      [w3, w13, w14, w23, w36, w55, w110, w156] 7 .leaf)
      [w3, w13, w14, w23, w36, w55, w120, w156] 7 (.node .leaf
      [w3, w13, w14, w23, w36, w55, w133, w156] 7 .leaf)))
      [w3, w13, w14, w23, w36, w55, w141, w156] 7 (.node (.node (.node .leaf
      [w3, w13, w14, w23, w36, w57, w76, w156] 7 .leaf)
      [w3, w13, w14, w23, w36, w60, w76, w156] 7 (.node .leaf
      [w3, w13, w14, w23, w36, w68, w76, w156] 7 .leaf))
      [w3, w13, w14, w23, w38, w55, w76, w156] 7 (.node (.node .leaf
      [w3, w13, w14, w23, w39, w49, w76, w156] 7 .leaf)
      [w3, w13, w14, w23, w42, w49, w75, w156] 7 (.node .leaf
      [w3, w13, w14, w23, w42, w49, w76, w156] 7 .leaf))))
      [w3, w13, w14, w23, w42, w49, w76, w160] 7 (.node (.node (.node (.node .leaf
      [w3, w13, w14, w23, w42, w49, w76, w161] 7 .leaf)
      [w3, w13, w14, w23, w42, w49, w79, w156] 7 (.node .leaf
      [w3, w13, w14, w23, w42, w49, w83, w156] 7 .leaf))
      [w3, w13, w14, w23, w42, w49, w91, w156] 7 (.node (.node .leaf
      [w3, w13, w14, w23, w42, w49, w97, w156] 7 .leaf)
      [w3, w13, w14, w23, w42, w49, w110, w156] 7 (.node .leaf
      [w3, w13, w14, w23, w42, w49, w120, w156] 7 .leaf)))
      [w3, w13, w14, w23, w42, w49, w128, w156] 7 (.node (.node (.node .leaf
      [w3, w13, w14, w23, w42, w49, w133, w156] 7 .leaf)
      [w3, w13, w14, w23, w42, w51, w76, w156] 7 (.node .leaf
      [w3, w13, w14, w23, w42, w55, w76, w156] 7 .leaf))
      [w3, w13, w14, w23, w42, w58, w76, w156] 7 (.node (.node .leaf
      [w3, w13, w14, w23, w42, w62, w76, w156] 7 .leaf)
      [w3, w13, w14, w23, w42, w68, w76, w156] 7 (.node .leaf
      [w3, w13, w14, w23, w44, w49, w76, w156] 7 .leaf)))))
      [w3, w13, w14, w23, w45, w55, w76, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w3, w13, w14, w23, w47, w49, w76, w156] 7 .leaf)
      [w3, w13, w14, w23, w49, w68, w76, w156] 7 .leaf)
      [w3, w13, w14, w23, w55, w62, w76, w156] 7 (.node .leaf
      [w3, w13, w14, w23, w55, w68, w76, w156] 7 .leaf))
      [w3, w13, w14, w23, w62, w68, w76, w156] 7 (.node (.node .leaf
      [w3, w13, w14, w23, w68, w76, w156] 7 .leaf)
      [w3, w13, w14, w23, w68, w145] 5 (.node .leaf
      [w3, w13, w14, w23, w152, w156] 5 .leaf)))
      [w3, w13, w14, w28, w36, w49, w76, w156] 7 (.node (.node (.node .leaf
      [w3, w13, w14, w29, w36, w49, w76, w160] 7 .leaf)
      [w3, w13, w14, w68, w109, w156] 5 (.node .leaf
      [w3, w13, w14, w68, w110, w160] 5 .leaf))
      [w3, w13, w14, w73, w76, w160] 5 (.node (.node .leaf
      [w3, w13, w19, w23, w36, w49, w76, w156] 7 .leaf)
      [w3, w13, w21, w23, w36, w49, w97, w156] 7 (.node .leaf
      [w3, w13, w23, w35, w36, w55, w76, w156] 7 .leaf))))
      [w3, w13, w23, w35, w42, w49, w76, w156] 7 (.node (.node (.node (.node .leaf
      [w3, w13, w23, w68, w96, w156] 5 .leaf)
      [w3, w13, w29, w35, w36, w49, w76, w156] 7 (.node .leaf
      [w3, w13, w35, w68, w76, w160] 5 .leaf))
      [w3, w13, w35, w73, w76, w156] 5 (.node (.node .leaf
      [w3, w14, w16, w23, w36, w49, w91, w161] 7 .leaf)
      [w3, w14, w16, w23, w36, w55, w76, w161] 7 (.node .leaf
      [w3, w14, w16, w23, w42, w49, w76, w161] 7 .leaf)))
      [w3, w14, w23, w25, w36, w49, w91, w161] 7 (.node (.node (.node .leaf
      [w3, w14, w23, w25, w36, w55, w76, w161] 7 .leaf)
      [w3, w14, w23, w25, w42, w49, w76, w161] 7 (.node .leaf
      [w3, w14, w23, w34, w36, w55, w76, w156] 7 .leaf))
      [w3, w14, w23, w34, w42, w49, w76, w156] 7 (.node (.node .leaf
      [w3, w14, w23, w36, w49, w79, w91, w161] 7 .leaf)
      [w3, w14, w23, w36, w49, w91, w158, w161] 7 (.node .leaf
      [w3, w14, w23, w36, w49, w91, w161, w163] 7 .leaf)))))))
      [w3, w14, w23, w36, w55, w76, w156, w163] 7 (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w3, w14, w23, w36, w55, w76, w158, w161] 7 .leaf)
      [w3, w14, w23, w36, w55, w76, w161, w163] 7 .leaf)
      [w3, w14, w23, w36, w137, w163] 5 (.node .leaf
      [w3, w14, w23, w36, w140, w163] 5 .leaf))
      [w3, w14, w23, w42, w49, w76, w156, w163] 7 (.node (.node .leaf
      [w3, w14, w23, w42, w49, w76, w158, w161] 7 .leaf)
      [w3, w14, w23, w42, w49, w76, w161, w163] 7 (.node .leaf
      [w3, w14, w23, w42, w132, w163] 5 .leaf)))
      [w3, w14, w23, w49, w124, w163] 5 (.node (.node (.node .leaf
      [w3, w14, w23, w49, w127, w163] 5 .leaf)
      [w3, w14, w23, w55, w119, w163] 5 (.node .leaf
      [w3, w14, w23, w62, w84, w163] 5 .leaf))
      [w3, w14, w23, w62, w90, w163] 5 (.node (.node .leaf
      [w3, w14, w23, w62, w91, w162] 5 .leaf)
      [w3, w14, w23, w68, w75, w163] 5 (.node .leaf
      [w3, w14, w23, w68, w76, w162] 5 .leaf))))
      [w3, w14, w24, w62, w91, w161] 5 (.node (.node (.node (.node .leaf
      [w3, w14, w24, w68, w76, w161] 5 .leaf)
      [w3, w14, w25, w29, w36, w49, w76, w161] 7 (.node .leaf
      [w3, w14, w25, w71, w91, w161] 5 .leaf))
      [w3, w14, w25, w73, w76, w161] 5 (.node (.node .leaf
      [w3, w14, w29, w33, w36, w49, w79, w156] 7 .leaf)
      [w3, w14, w29, w34, w36, w49, w76, w156] 7 (.node .leaf
      [w3, w14, w34, w73, w76, w156] 5 .leaf)))
      [w3, w14, w36, w49, w114, w163] 5 (.node (.node (.node .leaf
      [w3, w14, w36, w55, w109, w163] 5 .leaf)
      [w3, w14, w42, w49, w109, w163] 5 (.node .leaf
      [w3, w15, w23, w62, w91, w161] 5 .leaf))
      [w3, w15, w23, w68, w76, w161] 5 (.node (.node .leaf
      [w3, w16, w21, w23, w36, w49, w76, w161] 7 .leaf)
      [w3, w16, w23, w62, w107, w161] 5 (.node .leaf
      [w3, w16, w23, w68, w97, w161] 5 .leaf)))))
      [w3, w23, w36, w49, w103, w163] 5 (.node (.node (.node (.node (.node (.node .leaf
      [w3, w23, w36, w55, w96, w163] 5 .leaf)
      [w3, w23, w42, w49, w96, w163] 5 .leaf)
      [w3, w23, w62, w99, w107, w161] 5 (.node .leaf
      [w3, w25, w29, w62, w97, w161] 5 .leaf))
      [w3, w25, w35, w62, w91, w161] 5 (.node (.node .leaf
      [w3, w25, w35, w68, w76, w161] 5 .leaf)
      [w3, w34, w35, w68, w76, w156] 5 (.node .leaf
      [w4, w13, w14, w23, w36, w51, w76, w156] 7 .leaf)))
      [w4, w13, w14, w23, w38, w49, w76, w156] 7 (.node (.node (.node .leaf
      [w5, w11, w14, w23, w36, w49, w79, w156] 7 .leaf)
      [w5, w13, w14, w23, w36, w49, w76, w156] 7 (.node .leaf
      [w6, w11, w14, w23, w36, w49, w79, w156] 7 .leaf))
      [w6, w13, w14, w23, w36, w49, w76, w156] 7 (.node (.node .leaf
      [w7, w9, w11, w14, w23, w62, w79, w156] 7 .leaf)
      [w7, w9, w13, w14, w23, w62, w76, w156] 7 (.node .leaf
      [w7, w11, w13, w14, w23, w62, w83, w156] 7 .leaf))))
      [w7, w11, w13, w14, w23, w64, w76, w156] 7 (.node (.node (.node (.node .leaf
      [w7, w11, w14, w16, w23, w62, w83, w156] 7 .leaf)
      [w7, w11, w14, w16, w23, w64, w76, w156] 7 (.node .leaf
      [w7, w11, w14, w18, w23, w62, w79, w156] 7 .leaf))
      [w7, w11, w14, w23, w25, w62, w83, w156] 7 (.node (.node .leaf
      [w7, w11, w14, w23, w25, w64, w76, w156] 7 .leaf)
      [w7, w11, w14, w23, w27, w62, w79, w156] 7 (.node .leaf
      [w7, w11, w14, w23, w36, w49, w82, w158] 7 .leaf)))
      [w7, w11, w14, w23, w36, w50, w79, w156] 7 (.node (.node (.node .leaf
      [w7, w11, w14, w23, w36, w51, w75, w158] 7 .leaf)
      [w7, w11, w14, w23, w36, w51, w78, w156] 7 (.node .leaf
      [w7, w11, w14, w23, w37, w49, w79, w156] 7 .leaf))
      [w7, w11, w14, w23, w38, w49, w75, w158] 7 (.node (.node .leaf
      [w7, w11, w14, w23, w38, w49, w78, w156] 7 .leaf)
      [w7, w11, w14, w23, w38, w62, w79, w156] 7 (.node .leaf
      [w7, w11, w14, w23, w51, w62, w79, w156] 7 .leaf))))))
      [w7, w11, w14, w23, w62, w64, w79, w156] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w7, w11, w14, w23, w62, w79, w83, w156] 7 .leaf)
      [w7, w11, w14, w23, w62, w83, w156, w158] 7 .leaf)
      [w7, w11, w14, w23, w64, w76, w156, w158] 7 (.node .leaf
      [w7, w11, w14, w23, w149, w158] 5 .leaf))
      [w7, w11, w14, w25, w27, w62, w76, w156] 7 (.node (.node .leaf
      [w7, w11, w14, w25, w36, w49, w83, w160] 7 .leaf)
      [w7, w11, w14, w25, w36, w51, w76, w160] 7 (.node .leaf
      [w7, w11, w14, w25, w36, w58, w83, w156] 7 .leaf)))
      [w7, w11, w14, w25, w36, w59, w76, w156] 7 (.node (.node (.node .leaf
      [w7, w11, w14, w25, w38, w49, w76, w160] 7 .leaf)
      [w7, w11, w14, w25, w38, w58, w76, w156] 7 (.node .leaf
      [w7, w11, w14, w25, w45, w49, w83, w156] 7 .leaf))
      [w7, w11, w14, w25, w45, w51, w76, w156] 7 (.node (.node .leaf
      [w7, w11, w14, w25, w46, w49, w76, w156] 7 .leaf)
      [w7, w11, w14, w26, w36, w49, w79, w156] 7 (.node .leaf
      [w7, w11, w14, w27, w36, w49, w79, w160] 7 .leaf))))
      [w7, w11, w14, w64, w109, w158] 5 (.node (.node (.node (.node .leaf
      [w7, w11, w16, w18, w23, w62, w76, w156] 7 .leaf)
      [w7, w11, w16, w23, w36, w49, w102, w156] 7 (.node .leaf
      [w7, w11, w16, w23, w36, w51, w97, w156] 7 .leaf))
      [w7, w11, w16, w23, w38, w49, w97, w156] 7 (.node (.node .leaf
      [w7, w11, w17, w23, w36, w49, w79, w156] 7 .leaf)
      [w7, w11, w18, w23, w36, w49, w99, w156] 7 (.node .leaf
      [w7, w11, w23, w36, w49, w99, w102, w156] 7 .leaf)))
      [w7, w11, w23, w64, w96, w158] 5 (.node (.node (.node .leaf
      [w7, w11, w25, w27, w36, w49, w97, w156] 7 .leaf)
      [w7, w11, w25, w35, w36, w49, w83, w156] 7 (.node .leaf
      [w7, w11, w25, w35, w36, w51, w76, w156] 7 .leaf))
      [w7, w11, w25, w35, w38, w49, w76, w156] 7 (.node (.node .leaf
      [w7, w11, w27, w35, w36, w49, w79, w156] 7 .leaf)
      [w7, w13, w14, w18, w23, w62, w76, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w27, w62, w76, w156] 7 .leaf)))))
      [w7, w13, w14, w23, w36, w49, w82, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w7, w13, w14, w23, w36, w49, w83, w161] 7 .leaf)
      [w7, w13, w14, w23, w36, w50, w76, w156] 7 .leaf)
      [w7, w13, w14, w23, w36, w51, w75, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w36, w51, w76, w156] 7 .leaf))
      [w7, w13, w14, w23, w36, w51, w76, w160] 7 (.node (.node .leaf
      [w7, w13, w14, w23, w36, w51, w76, w161] 7 .leaf)
      [w7, w13, w14, w23, w36, w51, w79, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w36, w51, w83, w156] 7 .leaf)))
      [w7, w13, w14, w23, w36, w51, w91, w156] 7 (.node (.node (.node .leaf
      [w7, w13, w14, w23, w36, w51, w97, w156] 7 .leaf)
      [w7, w13, w14, w23, w36, w51, w110, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w36, w51, w120, w156] 7 .leaf))
      [w7, w13, w14, w23, w36, w51, w133, w156] 7 (.node (.node .leaf
      [w7, w13, w14, w23, w36, w51, w136, w156] 7 .leaf)
      [w7, w13, w14, w23, w36, w57, w76, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w36, w59, w76, w156] 7 .leaf))))
      [w7, w13, w14, w23, w36, w64, w76, w156] 7 (.node (.node (.node (.node .leaf
      [w7, w13, w14, w23, w37, w49, w76, w156] 7 .leaf)
      [w7, w13, w14, w23, w38, w49, w75, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w38, w49, w76, w156] 7 .leaf))
      [w7, w13, w14, w23, w38, w49, w76, w160] 7 (.node (.node .leaf
      [w7, w13, w14, w23, w38, w49, w76, w161] 7 .leaf)
      [w7, w13, w14, w23, w38, w49, w79, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w38, w49, w83, w156] 7 .leaf)))
      [w7, w13, w14, w23, w38, w49, w91, w156] 7 (.node (.node (.node .leaf
      [w7, w13, w14, w23, w38, w49, w97, w156] 7 .leaf)
      [w7, w13, w14, w23, w38, w49, w110, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w38, w49, w120, w156] 7 .leaf))
      [w7, w13, w14, w23, w38, w49, w123, w156] 7 (.node (.node .leaf
      [w7, w13, w14, w23, w38, w49, w133, w156] 7 .leaf)
      [w7, w13, w14, w23, w38, w51, w76, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w38, w55, w76, w156] 7 .leaf)))))))))
      [w7, w13, w14, w23, w38, w58, w76, w156] 7 (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w7, w13, w14, w23, w38, w62, w76, w156] 7 .leaf)
      [w7, w13, w14, w23, w38, w64, w76, w156] 7 .leaf)
      [w7, w13, w14, w23, w42, w51, w76, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w44, w49, w76, w156] 7 .leaf))
      [w7, w13, w14, w23, w45, w51, w76, w156] 7 (.node (.node .leaf
      [w7, w13, w14, w23, w46, w49, w76, w156] 7 .leaf)
      [w7, w13, w14, w23, w49, w64, w76, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w51, w62, w76, w156] 7 .leaf)))
      [w7, w13, w14, w23, w51, w64, w76, w156] 7 (.node (.node (.node .leaf
      [w7, w13, w14, w23, w62, w64, w76, w156] 7 .leaf)
      [w7, w13, w14, w23, w64, w76, w156] 7 (.node .leaf
      [w7, w13, w14, w23, w64, w145] 5 .leaf))
      [w7, w13, w14, w23, w149, w156] 5 (.node (.node .leaf
      [w7, w13, w14, w26, w36, w49, w76, w156] 7 .leaf)
      [w7, w13, w14, w27, w36, w49, w76, w160] 7 (.node .leaf
      [w7, w13, w14, w64, w109, w156] 5 .leaf))))
      [w7, w13, w14, w64, w110, w160] 5 (.node (.node (.node (.node (.node .leaf
      [w7, w13, w14, w72, w76, w160] 5 .leaf)
      [w7, w13, w17, w23, w36, w49, w76, w156] 7 .leaf)
      [w7, w13, w18, w23, w36, w49, w97, w156] 7 (.node .leaf
      [w7, w13, w23, w35, w36, w51, w76, w156] 7 .leaf))
      [w7, w13, w23, w35, w38, w49, w76, w156] 7 (.node (.node .leaf
      [w7, w13, w23, w64, w96, w156] 5 .leaf)
      [w7, w13, w27, w35, w36, w49, w76, w156] 7 (.node .leaf
      [w7, w13, w35, w64, w76, w160] 5 .leaf)))
      [w7, w13, w35, w72, w76, w156] 5 (.node (.node (.node .leaf
      [w7, w14, w16, w23, w36, w49, w83, w161] 7 .leaf)
      [w7, w14, w16, w23, w36, w51, w76, w161] 7 (.node .leaf
      [w7, w14, w16, w23, w38, w49, w76, w161] 7 .leaf))
      [w7, w14, w23, w25, w36, w49, w83, w161] 7 (.node (.node .leaf
      [w7, w14, w23, w25, w36, w51, w76, w161] 7 .leaf)
      [w7, w14, w23, w25, w38, w49, w76, w161] 7 (.node .leaf
      [w7, w14, w23, w34, w36, w51, w76, w156] 7 .leaf)))))
      [w7, w14, w23, w34, w38, w49, w76, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w7, w14, w23, w36, w49, w79, w83, w161] 7 .leaf)
      [w7, w14, w23, w36, w49, w83, w158, w161] 7 .leaf)
      [w7, w14, w23, w36, w49, w83, w161, w163] 7 (.node .leaf
      [w7, w14, w23, w36, w51, w76, w156, w163] 7 .leaf))
      [w7, w14, w23, w36, w51, w76, w158, w161] 7 (.node (.node .leaf
      [w7, w14, w23, w36, w51, w76, w161, w163] 7 .leaf)
      [w7, w14, w23, w36, w134, w163] 5 (.node .leaf
      [w7, w14, w23, w36, w135, w163] 5 .leaf)))
      [w7, w14, w23, w38, w49, w76, w156, w163] 7 (.node (.node (.node .leaf
      [w7, w14, w23, w38, w49, w76, w158, w161] 7 .leaf)
      [w7, w14, w23, w38, w49, w76, w161, w163] 7 (.node .leaf
      [w7, w14, w23, w38, w132, w163] 5 .leaf))
      [w7, w14, w23, w49, w121, w163] 5 (.node (.node .leaf
      [w7, w14, w23, w49, w122, w163] 5 .leaf)
      [w7, w14, w23, w51, w119, w163] 5 (.node .leaf
      [w7, w14, w23, w62, w80, w163] 5 .leaf))))
      [w7, w14, w23, w62, w82, w163] 5 (.node (.node (.node (.node .leaf
      [w7, w14, w23, w62, w83, w162] 5 .leaf)
      [w7, w14, w23, w64, w75, w163] 5 (.node .leaf
      [w7, w14, w23, w64, w76, w162] 5 .leaf))
      [w7, w14, w24, w62, w83, w161] 5 (.node (.node .leaf
      [w7, w14, w24, w64, w76, w161] 5 .leaf)
      [w7, w14, w25, w27, w36, w49, w76, w161] 7 (.node .leaf
      [w7, w14, w25, w71, w83, w161] 5 .leaf)))
      [w7, w14, w25, w72, w76, w161] 5 (.node (.node (.node .leaf
      [w7, w14, w27, w33, w36, w49, w79, w156] 7 .leaf)
      [w7, w14, w27, w34, w36, w49, w76, w156] 7 (.node .leaf
      [w7, w14, w34, w72, w76, w156] 5 .leaf))
      [w7, w14, w36, w49, w112, w163] 5 (.node (.node .leaf
      [w7, w14, w36, w51, w109, w163] 5 .leaf)
      [w7, w14, w38, w49, w109, w163] 5 (.node .leaf
      [w7, w15, w23, w62, w83, w161] 5 .leaf))))))
      [w7, w15, w23, w64, w76, w161] 5 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w7, w16, w18, w23, w36, w49, w76, w161] 7 .leaf)
      [w7, w16, w23, w62, w102, w161] 5 .leaf)
      [w7, w16, w23, w64, w97, w161] 5 (.node .leaf
      [w7, w23, w36, w49, w100, w163] 5 .leaf))
      [w7, w23, w36, w51, w96, w163] 5 (.node (.node .leaf
      [w7, w23, w38, w49, w96, w163] 5 .leaf)
      [w7, w23, w62, w99, w102, w161] 5 (.node .leaf
      [w7, w25, w27, w62, w97, w161] 5 .leaf)))
      [w7, w25, w35, w62, w83, w161] 5 (.node (.node (.node .leaf
      [w7, w25, w35, w64, w76, w161] 5 .leaf)
      [w7, w34, w35, w64, w76, w156] 5 (.node .leaf
      [w8, w11, w14, w23, w36, w49, w79, w156] 7 .leaf))
      [w8, w13, w14, w23, w36, w49, w76, w156] 7 (.node (.node .leaf
      [w9, w11, w13, w14, w23, w62, w76, w156] 7 .leaf)
      [w9, w11, w13, w23, w36, w49, w97, w156] 7 (.node .leaf
      [w9, w11, w14, w16, w23, w62, w76, w156] 7 .leaf))))
      [w9, w11, w14, w23, w25, w62, w76, w156] 7 (.node (.node (.node (.node .leaf
      [w9, w11, w14, w23, w36, w49, w75, w158] 7 .leaf)
      [w9, w11, w14, w23, w36, w49, w78, w156] 7 (.node .leaf
      [w9, w11, w14, w23, w36, w49, w79, w156] 7 .leaf))
      [w9, w11, w14, w23, w36, w49, w79, w160] 7 (.node (.node .leaf
      [w9, w11, w14, w23, w36, w49, w99, w156] 7 .leaf)
      [w9, w11, w14, w23, w36, w49, w111, w156] 7 (.node .leaf
      [w9, w11, w14, w23, w36, w58, w79, w156] 7 .leaf)))
      [w9, w11, w14, w23, w36, w62, w79, w156] 7 (.node (.node (.node .leaf
      [w9, w11, w14, w23, w45, w49, w79, w156] 7 .leaf)
      [w9, w11, w14, w23, w49, w62, w79, w156] 7 (.node .leaf
      [w9, w11, w14, w23, w62, w76, w79, w156] 7 .leaf))
      [w9, w11, w14, w23, w62, w76, w156, w158] 7 (.node (.node .leaf
      [w9, w11, w14, w23, w62, w79, w156] 7 .leaf)
      [w9, w11, w14, w23, w146, w158] 5 (.node .leaf
      [w9, w11, w14, w25, w36, w49, w76, w160] 7 .leaf)))))
      [w9, w11, w14, w25, w36, w58, w76, w156] 7 (.node (.node (.node (.node (.node (.node .leaf
      [w9, w11, w14, w25, w45, w49, w76, w156] 7 .leaf)
      [w9, w11, w14, w62, w109, w158] 5 .leaf)
      [w9, w11, w14, w62, w111, w160] 5 (.node .leaf
      [w9, w11, w14, w71, w79, w160] 5 .leaf))
      [w9, w11, w14, w71, w111, w156] 5 (.node (.node .leaf
      [w9, w11, w16, w23, w36, w49, w97, w156] 7 .leaf)
      [w9, w11, w23, w25, w36, w49, w97, w156] 7 (.node .leaf
      [w9, w11, w23, w35, w36, w49, w79, w156] 7 .leaf)))
      [w9, w11, w23, w36, w49, w79, w97, w156] 7 (.node (.node (.node .leaf
      [w9, w11, w23, w36, w49, w97, w99, w156] 7 .leaf)
      [w9, w11, w23, w36, w49, w97, w156, w158] 7 (.node .leaf
      [w9, w11, w23, w62, w96, w158] 5 .leaf))
      [w9, w11, w23, w62, w97, w157] 5 (.node (.node .leaf
      [w9, w11, w23, w62, w98, w156] 5 .leaf)
      [w9, w11, w24, w62, w97, w156] 5 (.node .leaf
      [w9, w11, w25, w35, w36, w49, w76, w156] 7 .leaf))))
      [w9, w11, w25, w62, w97, w160] 5 (.node (.node (.node (.node .leaf
      [w9, w11, w25, w71, w97, w156] 5 .leaf)
      [w9, w11, w35, w62, w79, w160] 5 (.node .leaf
      [w9, w11, w35, w71, w79, w156] 5 .leaf))
      [w9, w12, w23, w62, w97, w156] 5 (.node (.node .leaf
      [w9, w13, w14, w23, w36, w49, w75, w156] 7 .leaf)
      [w9, w13, w14, w23, w36, w49, w76, w156] 7 (.node .leaf
      [w9, w13, w14, w23, w36, w49, w76, w160] 7 .leaf)))
      [w9, w13, w14, w23, w36, w49, w76, w161] 7 (.node (.node (.node .leaf
      [w9, w13, w14, w23, w36, w49, w79, w156] 7 .leaf)
      [w9, w13, w14, w23, w36, w49, w83, w156] 7 (.node .leaf
      [w9, w13, w14, w23, w36, w49, w91, w156] 7 .leaf))
      [w9, w13, w14, w23, w36, w49, w95, w156] 7 (.node (.node .leaf
      [w9, w13, w14, w23, w36, w49, w97, w156] 7 .leaf)
      [w9, w13, w14, w23, w36, w49, w110, w156] 7 (.node .leaf
      [w9, w13, w14, w23, w36, w49, w120, w156] 7 .leaf)))))))
      [w9, w13, w14, w23, w36, w49, w133, w156] 7 (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w9, w13, w14, w23, w36, w51, w76, w156] 7 .leaf)
      [w9, w13, w14, w23, w36, w55, w76, w156] 7 .leaf)
      [w9, w13, w14, w23, w36, w57, w76, w156] 7 (.node .leaf
      [w9, w13, w14, w23, w36, w58, w76, w156] 7 .leaf))
      [w9, w13, w14, w23, w36, w62, w76, w156] 7 (.node (.node .leaf
      [w9, w13, w14, w23, w38, w49, w76, w156] 7 .leaf)
      [w9, w13, w14, w23, w42, w49, w76, w156] 7 (.node .leaf
      [w9, w13, w14, w23, w44, w49, w76, w156] 7 .leaf)))
      [w9, w13, w14, w23, w45, w49, w76, w156] 7 (.node (.node (.node .leaf
      [w9, w13, w14, w23, w49, w62, w76, w156] 7 .leaf)
      [w9, w13, w14, w23, w62, w76, w156] 7 (.node .leaf
      [w9, w13, w14, w23, w62, w145] 5 .leaf))
      [w9, w13, w14, w23, w146, w156] 5 (.node (.node .leaf
      [w9, w13, w14, w62, w109, w156] 5 .leaf)
      [w9, w13, w14, w62, w110, w160] 5 (.node .leaf
      [w9, w13, w14, w71, w76, w160] 5 .leaf))))
      [w9, w13, w14, w71, w110, w156] 5 (.node (.node (.node (.node .leaf
      [w9, w13, w23, w35, w36, w49, w76, w156] 7 .leaf)
      [w9, w13, w23, w62, w96, w156] 5 (.node .leaf
      [w9, w13, w23, w62, w97, w161] 5 .leaf))
      [w9, w13, w35, w62, w76, w160] 5 (.node (.node .leaf
      [w9, w13, w35, w71, w76, w156] 5 .leaf)
      [w9, w14, w16, w23, w36, w49, w76, w161] 7 (.node .leaf
      [w9, w14, w23, w25, w36, w49, w76, w161] 7 .leaf)))
      [w9, w14, w23, w33, w36, w49, w79, w156] 7 (.node (.node (.node .leaf
      [w9, w14, w23, w34, w36, w49, w76, w156] 7 .leaf)
      [w9, w14, w23, w36, w49, w76, w79, w161] 7 (.node .leaf
      [w9, w14, w23, w36, w49, w76, w156, w163] 7 .leaf))
      [w9, w14, w23, w36, w49, w76, w158, w161] 7 (.node (.node .leaf
      [w9, w14, w23, w36, w49, w76, w161, w163] 7 .leaf)
      [w9, w14, w23, w36, w49, w79, w156, w161] 7 (.node .leaf
      [w9, w14, w23, w36, w132, w163] 5 .leaf)))))
      [w9, w14, w23, w49, w119, w163] 5 (.node (.node (.node (.node (.node (.node .leaf
      [w9, w14, w23, w62, w75, w163] 5 .leaf)
      [w9, w14, w23, w62, w76, w162] 5 .leaf)
      [w9, w14, w23, w62, w77, w161] 5 (.node .leaf
      [w9, w14, w24, w62, w76, w161] 5 .leaf))
      [w9, w14, w25, w71, w76, w161] 5 (.node (.node .leaf
      [w9, w14, w33, w71, w79, w156] 5 .leaf)
      [w9, w14, w34, w71, w76, w156] 5 (.node .leaf
      [w9, w14, w36, w49, w109, w163] 5 .leaf)))
      [w9, w15, w23, w62, w76, w161] 5 (.node (.node (.node .leaf
      [w9, w16, w23, w62, w97, w161] 5 .leaf)
      [w9, w23, w25, w62, w97, w161] 5 (.node .leaf
      [w9, w23, w36, w49, w96, w163] 5 .leaf))
      [w9, w23, w62, w79, w97, w161] 5 (.node (.node .leaf
      [w9, w23, w62, w97, w99, w161] 5 .leaf)
      [w9, w23, w62, w97, w158, w161] 5 (.node .leaf
      [w9, w23, w62, w97, w161, w163] 5 .leaf))))
      [w9, w25, w35, w62, w76, w161] 5 (.node (.node (.node (.node .leaf
      [w9, w25, w36, w58, w97, w161] 5 .leaf)
      [w9, w25, w45, w49, w97, w161] 5 (.node .leaf
      [w9, w33, w35, w62, w79, w156] 5 .leaf))
      [w9, w34, w35, w62, w76, w156] 5 (.node (.node .leaf
      [w10, w14, w23, w62, w79, w156] 5 .leaf)
      [w10, w16, w23, w62, w76, w156] 5 (.node .leaf
      [w10, w23, w36, w49, w99, w156] 5 .leaf)))
      [w11, w13, w14, w23, w36, w49, w95, w156] 7 (.node (.node (.node .leaf
      [w11, w13, w14, w23, w36, w51, w91, w156] 7 .leaf)
      [w11, w13, w14, w23, w36, w55, w83, w156] 7 (.node .leaf
      [w11, w13, w14, w23, w36, w57, w76, w156] 7 .leaf))
      [w11, w13, w14, w23, w38, w49, w91, w156] 7 (.node (.node .leaf
      [w11, w13, w14, w23, w38, w55, w76, w156] 7 .leaf)
      [w11, w13, w14, w23, w42, w49, w83, w156] 7 (.node .leaf
      [w11, w13, w14, w23, w42, w51, w76, w156] 7 .leaf))))))
      [w11, w13, w14, w23, w44, w49, w76, w156] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w11, w14, w16, w23, w36, w49, w95, w156] 7 .leaf)
      [w11, w14, w16, w23, w36, w51, w91, w156] 7 .leaf)
      [w11, w14, w16, w23, w36, w55, w83, w156] 7 (.node .leaf
      [w11, w14, w16, w23, w36, w57, w76, w156] 7 .leaf))
      [w11, w14, w16, w23, w38, w49, w91, w156] 7 (.node (.node .leaf
      [w11, w14, w16, w23, w38, w55, w76, w156] 7 .leaf)
      [w11, w14, w16, w23, w42, w49, w83, w156] 7 (.node .leaf
      [w11, w14, w16, w23, w42, w51, w76, w156] 7 .leaf)))
      [w11, w14, w16, w23, w44, w49, w76, w156] 7 (.node (.node (.node .leaf
      [w11, w14, w22, w23, w36, w49, w79, w156] 7 .leaf)
      [w11, w14, w23, w25, w36, w49, w95, w156] 7 (.node .leaf
      [w11, w14, w23, w25, w36, w51, w91, w156] 7 .leaf))
      [w11, w14, w23, w25, w36, w55, w83, w156] 7 (.node (.node .leaf
      [w11, w14, w23, w25, w36, w57, w76, w156] 7 .leaf)
      [w11, w14, w23, w25, w38, w49, w91, w156] 7 (.node .leaf
      [w11, w14, w23, w25, w38, w55, w76, w156] 7 .leaf))))
      [w11, w14, w23, w25, w42, w49, w83, w156] 7 (.node (.node (.node (.node .leaf
      [w11, w14, w23, w25, w42, w51, w76, w156] 7 .leaf)
      [w11, w14, w23, w25, w44, w49, w76, w156] 7 (.node .leaf
      [w11, w14, w23, w31, w36, w49, w79, w156] 7 .leaf))
      [w11, w14, w23, w36, w44, w49, w79, w156] 7 (.node (.node .leaf
      [w11, w14, w23, w36, w49, w57, w79, w156] 7 .leaf)
      [w11, w14, w23, w36, w49, w79, w95, w156] 7 (.node .leaf
      [w11, w14, w23, w36, w49, w95, w156, w158] 7 .leaf)))
      [w11, w14, w23, w36, w51, w55, w79, w156] 7 (.node (.node (.node .leaf
      [w11, w14, w23, w36, w51, w91, w156, w158] 7 .leaf)
      [w11, w14, w23, w36, w55, w83, w156, w158] 7 (.node .leaf
      [w11, w14, w23, w36, w57, w76, w156, w158] 7 .leaf))
      [w11, w14, w23, w36, w143, w158] 5 (.node (.node .leaf
      [w11, w14, w23, w38, w42, w49, w79, w156] 7 .leaf)
      [w11, w14, w23, w38, w49, w91, w156, w158] 7 (.node .leaf
      [w11, w14, w23, w38, w55, w76, w156, w158] 7 .leaf)))))
      [w11, w14, w23, w38, w140, w158] 5 (.node (.node (.node (.node (.node (.node .leaf
      [w11, w14, w23, w42, w49, w83, w156, w158] 7 .leaf)
      [w11, w14, w23, w42, w51, w76, w156, w158] 7 .leaf)
      [w11, w14, w23, w42, w135, w158] 5 (.node .leaf
      [w11, w14, w23, w44, w49, w76, w156, w158] 7 .leaf))
      [w11, w14, w23, w44, w132, w158] 5 (.node (.node .leaf
      [w11, w14, w23, w49, w130, w158] 5 .leaf)
      [w11, w14, w23, w51, w127, w158] 5 (.node .leaf
      [w11, w14, w23, w55, w122, w158] 5 .leaf)))
      [w11, w14, w23, w57, w119, w158] 5 (.node (.node (.node .leaf
      [w11, w14, w23, w62, w94, w158] 5 .leaf)
      [w11, w14, w23, w62, w95, w157] 5 (.node .leaf
      [w11, w14, w23, w64, w90, w158] 5 .leaf))
      [w11, w14, w23, w64, w91, w157] 5 (.node (.node .leaf
      [w11, w14, w23, w66, w79, w156] 5 .leaf)
      [w11, w14, w23, w68, w82, w158] 5 (.node .leaf
      [w11, w14, w23, w68, w83, w157] 5 .leaf))))
      [w11, w14, w23, w70, w75, w158] 5 (.node (.node (.node (.node .leaf
      [w11, w14, w23, w70, w76, w157] 5 .leaf)
      [w11, w14, w23, w70, w78, w156] 5 (.node .leaf
      [w11, w14, w24, w62, w95, w156] 5 .leaf))
      [w11, w14, w24, w64, w91, w156] 5 (.node (.node .leaf
      [w11, w14, w24, w68, w83, w156] 5 .leaf)
      [w11, w14, w24, w70, w76, w156] 5 (.node .leaf
      [w11, w14, w25, w27, w36, w49, w91, w156] 7 .leaf)))
      [w11, w14, w25, w27, w36, w55, w76, w156] 7 (.node (.node (.node .leaf
      [w11, w14, w25, w27, w42, w49, w76, w156] 7 .leaf)
      [w11, w14, w25, w29, w36, w49, w83, w156] 7 (.node .leaf
      [w11, w14, w25, w29, w36, w51, w76, w156] 7 .leaf))
      [w11, w14, w25, w29, w38, w49, w76, w156] 7 (.node (.node .leaf
      [w11, w14, w25, w31, w36, w49, w76, w156] 7 .leaf)
      [w11, w14, w25, w62, w95, w160] 5 (.node .leaf
      [w11, w14, w25, w64, w91, w160] 5 .leaf))))))))
      [w11, w14, w25, w68, w83, w160] 5 (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w11, w14, w25, w70, w76, w160] 5 .leaf)
      [w11, w14, w25, w71, w95, w156] 5 .leaf)
      [w11, w14, w25, w72, w91, w156] 5 (.node .leaf
      [w11, w14, w25, w73, w83, w156] 5 .leaf))
      [w11, w14, w25, w74, w76, w156] 5 (.node (.node .leaf
      [w11, w14, w27, w29, w36, w49, w79, w156] 7 .leaf)
      [w11, w14, w30, w62, w79, w156] 5 (.node .leaf
      [w11, w14, w31, w62, w79, w160] 5 .leaf)))
      [w11, w14, w36, w57, w109, w158] 5 (.node (.node (.node .leaf
      [w11, w14, w38, w55, w109, w158] 5 .leaf)
      [w11, w14, w42, w51, w109, w158] 5 (.node .leaf
      [w11, w14, w44, w49, w109, w158] 5 .leaf))
      [w11, w15, w23, w62, w95, w156] 5 (.node (.node .leaf
      [w11, w15, w23, w64, w91, w156] 5 .leaf)
      [w11, w15, w23, w68, w83, w156] 5 (.node .leaf
      [w11, w15, w23, w70, w76, w156] 5 .leaf))))
      [w11, w16, w18, w23, w36, w49, w91, w156] 7 (.node (.node (.node (.node (.node .leaf
      [w11, w16, w18, w23, w36, w55, w76, w156] 7 .leaf)
      [w11, w16, w18, w23, w42, w49, w76, w156] 7 .leaf)
      [w11, w16, w21, w23, w36, w49, w83, w156] 7 (.node .leaf
      [w11, w16, w21, w23, w36, w51, w76, w156] 7 .leaf))
      [w11, w16, w21, w23, w38, w49, w76, w156] 7 (.node (.node .leaf
      [w11, w16, w22, w23, w36, w49, w76, w156] 7 .leaf)
      [w11, w16, w23, w62, w108, w156] 5 (.node .leaf
      [w11, w16, w23, w64, w107, w156] 5 .leaf)))
      [w11, w16, w23, w68, w102, w156] 5 (.node (.node (.node .leaf
      [w11, w16, w23, w70, w97, w156] 5 .leaf)
      [w11, w18, w21, w23, w36, w49, w79, w156] 7 (.node .leaf
      [w11, w20, w23, w62, w79, w156] 5 .leaf))
      [w11, w22, w23, w62, w99, w156] 5 (.node (.node .leaf
      [w11, w23, w36, w57, w96, w158] 5 .leaf)
      [w11, w23, w38, w55, w96, w158] 5 (.node .leaf
      [w11, w23, w42, w51, w96, w158] 5 .leaf)))))
      [w11, w23, w44, w49, w96, w158] 5 (.node (.node (.node (.node (.node (.node .leaf
      [w11, w23, w62, w99, w108, w156] 5 .leaf)
      [w11, w25, w31, w62, w97, w156] 5 .leaf)
      [w11, w25, w35, w62, w95, w156] 5 (.node .leaf
      [w11, w25, w35, w64, w91, w156] 5 .leaf))
      [w11, w25, w35, w68, w83, w156] 5 (.node (.node .leaf
      [w11, w25, w35, w70, w76, w156] 5 .leaf)
      [w11, w31, w35, w62, w79, w156] 5 (.node .leaf
      [w12, w14, w23, w62, w95, w156] 5 .leaf)))
      [w12, w14, w23, w64, w91, w156] 5 (.node (.node (.node .leaf
      [w12, w14, w23, w68, w83, w156] 5 .leaf)
      [w12, w14, w23, w70, w76, w156] 5 (.node .leaf
      [w13, w14, w18, w23, w36, w55, w76, w156] 7 .leaf))
      [w13, w14, w18, w23, w42, w49, w76, w156] 7 (.node (.node .leaf
      [w13, w14, w21, w23, w36, w51, w76, w156] 7 .leaf)
      [w13, w14, w21, w23, w38, w49, w76, w156] 7 (.node .leaf
      [w13, w14, w22, w23, w36, w49, w76, w156] 7 .leaf))))
      [w13, w14, w23, w27, w36, w55, w76, w156] 7 (.node (.node (.node (.node .leaf
      [w13, w14, w23, w27, w42, w49, w76, w156] 7 .leaf)
      [w13, w14, w23, w29, w36, w51, w76, w156] 7 (.node .leaf
      [w13, w14, w23, w29, w38, w49, w76, w156] 7 .leaf))
      [w13, w14, w23, w31, w36, w49, w76, w156] 7 (.node (.node .leaf
      [w13, w14, w23, w36, w38, w55, w76, w156] 7 .leaf)
      [w13, w14, w23, w36, w42, w51, w76, w156] 7 (.node .leaf
      [w13, w14, w23, w36, w44, w49, w76, w156] 7 .leaf)))
      [w13, w14, w23, w36, w49, w57, w76, w156] 7 (.node (.node (.node .leaf
      [w13, w14, w23, w36, w51, w55, w76, w156] 7 .leaf)
      [w13, w14, w23, w36, w51, w57, w76, w156] 7 (.node .leaf
      [w13, w14, w23, w36, w55, w57, w76, w156] 7 .leaf))
      [w13, w14, w23, w36, w57, w76, w156] 7 (.node (.node .leaf
      [w13, w14, w23, w36, w143, w156] 5 .leaf)
      [w13, w14, w23, w38, w42, w49, w76, w156] 7 (.node .leaf
      [w13, w14, w23, w38, w44, w49, w76, w156] 7 .leaf))))))
      [w13, w14, w23, w38, w49, w55, w76, w156] 7 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w13, w14, w23, w38, w55, w76, w156] 7 .leaf)
      [w13, w14, w23, w38, w140, w156] 5 .leaf)
      [w13, w14, w23, w42, w44, w49, w76, w156] 7 (.node .leaf
      [w13, w14, w23, w42, w49, w51, w76, w156] 7 .leaf))
      [w13, w14, w23, w42, w51, w76, w156] 7 (.node (.node .leaf
      [w13, w14, w23, w42, w135, w156] 5 .leaf)
      [w13, w14, w23, w44, w49, w76, w156] 7 (.node .leaf
      [w13, w14, w23, w44, w132, w156] 5 .leaf)))
      [w13, w14, w23, w49, w130, w156] 5 (.node (.node (.node .leaf
      [w13, w14, w23, w51, w127, w156] 5 .leaf)
      [w13, w14, w23, w55, w122, w156] 5 (.node .leaf
      [w13, w14, w23, w57, w119, w156] 5 .leaf))
      [w13, w14, w23, w62, w94, w156] 5 (.node (.node .leaf
      [w13, w14, w23, w62, w95, w161] 5 .leaf)
      [w13, w14, w23, w64, w90, w156] 5 (.node .leaf
      [w13, w14, w23, w64, w91, w161] 5 .leaf))))
      [w13, w14, w23, w66, w76, w156] 5 (.node (.node (.node (.node .leaf
      [w13, w14, w23, w67, w76, w156] 5 .leaf)
      [w13, w14, w23, w68, w82, w156] 5 (.node .leaf
      [w13, w14, w23, w68, w83, w161] 5 .leaf))
      [w13, w14, w23, w69, w76, w156] 5 (.node (.node .leaf
      [w13, w14, w23, w70, w75, w156] 5 .leaf)
      [w13, w14, w23, w70, w76, w156] 5 (.node .leaf
      [w13, w14, w23, w70, w76, w160] 5 .leaf)))
      [w13, w14, w23, w70, w76, w161] 5 (.node (.node (.node .leaf
      [w13, w14, w23, w70, w79, w156] 5 .leaf)
      [w13, w14, w23, w70, w83, w156] 5 (.node .leaf
      [w13, w14, w23, w70, w91, w156] 5 .leaf))
      [w13, w14, w23, w70, w95, w156] 5 (.node (.node .leaf
      [w13, w14, w23, w70, w97, w156] 5 .leaf)
      [w13, w14, w23, w70, w110, w156] 5 (.node .leaf
      [w13, w14, w23, w70, w120, w156] 5 .leaf)))))
      [w13, w14, w23, w70, w123, w156] 5 (.node (.node (.node (.node (.node (.node .leaf
      [w13, w14, w23, w70, w128, w156] 5 .leaf)
      [w13, w14, w23, w70, w131, w156] 5 .leaf)
      [w13, w14, w23, w70, w133, w156] 5 (.node .leaf
      [w13, w14, w23, w70, w136, w156] 5 .leaf))
      [w13, w14, w23, w70, w141, w156] 5 (.node (.node .leaf
      [w13, w14, w23, w70, w144, w156] 5 .leaf)
      [w13, w14, w23, w70, w147, w156] 5 (.node .leaf
      [w13, w14, w23, w70, w150, w156] 5 .leaf)))
      [w13, w14, w23, w70, w153, w156] 5 (.node (.node (.node .leaf
      [w13, w14, w23, w70, w155, w156] 5 .leaf)
      [w13, w14, w23, w74, w76, w156] 5 (.node .leaf
      [w13, w14, w26, w68, w76, w156] 5 .leaf))
      [w13, w14, w27, w29, w36, w49, w76, w156] 7 (.node (.node .leaf
      [w13, w14, w27, w68, w76, w160] 5 .leaf)
      [w13, w14, w28, w64, w76, w156] 5 (.node .leaf
      [w13, w14, w29, w64, w76, w160] 5 .leaf))))
      [w13, w14, w30, w62, w76, w156] 5 (.node (.node (.node (.node .leaf
      [w13, w14, w31, w62, w76, w160] 5 .leaf)
      [w13, w14, w36, w57, w109, w156] 5 (.node .leaf
      [w13, w14, w36, w57, w110, w160] 5 .leaf))
      [w13, w14, w36, w61, w76, w160] 5 (.node (.node .leaf
      [w13, w14, w38, w55, w109, w156] 5 .leaf)
      [w13, w14, w38, w55, w110, w160] 5 (.node .leaf
      [w13, w14, w38, w60, w76, w160] 5 .leaf)))
      [w13, w14, w42, w51, w109, w156] 5 (.node (.node (.node .leaf
      [w13, w14, w42, w51, w110, w160] 5 .leaf)
      [w13, w14, w42, w59, w76, w160] 5 (.node .leaf
      [w13, w14, w44, w49, w109, w156] 5 .leaf))
      [w13, w14, w44, w49, w110, w160] 5 (.node (.node .leaf
      [w13, w14, w44, w58, w76, w160] 5 .leaf)
      [w13, w14, w44, w58, w110, w156] 5 (.node .leaf
      [w13, w14, w45, w57, w76, w160] 5 .leaf)))))))
      [w13, w14, w45, w57, w110, w156] 5 (.node (.node (.node (.node (.node (.node (.node (.node .leaf
      [w13, w14, w46, w55, w76, w160] 5 .leaf)
      [w13, w14, w47, w51, w76, w160] 5 .leaf)
      [w13, w14, w48, w49, w76, w160] 5 (.node .leaf
      [w13, w17, w23, w68, w76, w156] 5 .leaf))
      [w13, w18, w21, w23, w36, w49, w76, w156] 7 (.node (.node .leaf
      [w13, w18, w23, w68, w97, w156] 5 .leaf)
      [w13, w19, w23, w64, w76, w156] 5 (.node .leaf
      [w13, w20, w23, w62, w76, w156] 5 .leaf)))
      [w13, w21, w23, w64, w97, w156] 5 (.node (.node (.node .leaf
      [w13, w22, w23, w62, w97, w156] 5 .leaf)
      [w13, w23, w35, w70, w76, w156] 5 (.node .leaf
      [w13, w23, w36, w57, w96, w156] 5 .leaf))
      [w13, w23, w38, w55, w96, w156] 5 (.node (.node .leaf
      [w13, w23, w42, w51, w96, w156] 5 .leaf)
      [w13, w23, w44, w49, w96, w156] 5 (.node .leaf
      [w13, w27, w35, w68, w76, w156] 5 .leaf))))
      [w13, w29, w35, w64, w76, w156] 5 (.node (.node (.node (.node .leaf
      [w13, w31, w35, w62, w76, w156] 5 .leaf)
      [w13, w35, w36, w57, w76, w160] 5 (.node .leaf
      [w13, w35, w36, w61, w76, w156] 5 .leaf))
      [w13, w35, w38, w55, w76, w160] 5 (.node (.node .leaf
      [w13, w35, w38, w60, w76, w156] 5 .leaf)
      [w13, w35, w42, w51, w76, w160] 5 (.node .leaf
      [w13, w35, w42, w59, w76, w156] 5 .leaf)))
      [w13, w35, w44, w49, w76, w160] 5 (.node (.node (.node .leaf
      [w13, w35, w44, w58, w76, w156] 5 .leaf)
      [w13, w35, w45, w57, w76, w156] 5 (.node .leaf
      [w13, w35, w46, w55, w76, w156] 5 .leaf))
      [w13, w35, w47, w51, w76, w156] 5 (.node (.node .leaf
      [w13, w35, w48, w49, w76, w156] 5 .leaf)
      [w14, w16, w23, w62, w95, w161] 5 (.node .leaf
      [w14, w16, w23, w64, w91, w161] 5 .leaf)))))
      [w14, w16, w23, w68, w83, w161] 5 (.node (.node (.node (.node (.node (.node .leaf
      [w14, w16, w23, w70, w76, w161] 5 .leaf)
      [w14, w23, w25, w62, w95, w161] 5 .leaf)
      [w14, w23, w25, w64, w91, w161] 5 (.node .leaf
      [w14, w23, w25, w68, w83, w161] 5 .leaf))
      [w14, w23, w25, w70, w76, w161] 5 (.node (.node .leaf
      [w14, w23, w34, w70, w76, w156] 5 .leaf)
      [w14, w23, w36, w49, w86, w163] 5 (.node .leaf
      [w14, w23, w36, w49, w88, w163] 5 .leaf)))
      [w14, w23, w36, w49, w92, w163] 5 (.node (.node (.node .leaf
      [w14, w23, w36, w49, w94, w163] 5 .leaf)
      [w14, w23, w36, w51, w84, w163] 5 (.node .leaf
      [w14, w23, w36, w51, w90, w163] 5 .leaf))
      [w14, w23, w36, w55, w80, w163] 5 (.node (.node .leaf
      [w14, w23, w36, w55, w82, w163] 5 .leaf)
      [w14, w23, w36, w57, w75, w163] 5 (.node .leaf
      [w14, w23, w38, w49, w84, w163] 5 .leaf))))
      [w14, w23, w38, w49, w90, w163] 5 (.node (.node (.node (.node .leaf
      [w14, w23, w38, w55, w75, w163] 5 .leaf)
      [w14, w23, w42, w49, w80, w163] 5 (.node .leaf
      [w14, w23, w42, w49, w82, w163] 5 .leaf))
      [w14, w23, w42, w51, w75, w163] 5 (.node (.node .leaf
      [w14, w23, w44, w49, w75, w163] 5 .leaf)
      [w14, w23, w62, w79, w95, w161] 5 (.node .leaf
      [w14, w23, w62, w95, w158, w161] 5 .leaf)))
      [w14, w23, w62, w95, w161, w163] 5 (.node (.node (.node .leaf
      [w14, w23, w64, w91, w158, w161] 5 .leaf)
      [w14, w23, w64, w91, w161, w163] 5 (.node .leaf
      [w14, w23, w68, w83, w158, w161] 5 .leaf))
      [w14, w23, w68, w83, w161, w163] 5 (.node (.node .leaf
      [w14, w23, w70, w76, w156, w163] 5 .leaf)
      [w14, w23, w70, w76, w158, w161] 5 (.node .leaf
      [w14, w23, w70, w76, w161, w163] 5 .leaf))))))
      [w14, w25, w27, w62, w91, w161] 5 (.node (.node (.node (.node (.node (.node (.node .leaf
      [w14, w25, w27, w68, w76, w161] 5 .leaf)
      [w14, w25, w29, w62, w83, w161] 5 .leaf)
      [w14, w25, w29, w64, w76, w161] 5 (.node .leaf
      [w14, w25, w31, w62, w76, w161] 5 .leaf))
      [w14, w25, w36, w58, w95, w161] 5 (.node (.node .leaf
      [w14, w25, w36, w59, w91, w161] 5 .leaf)
      [w14, w25, w36, w60, w83, w161] 5 (.node .leaf
      [w14, w25, w36, w61, w76, w161] 5 .leaf)))
      [w14, w25, w38, w58, w91, w161] 5 (.node (.node (.node .leaf
      [w14, w25, w38, w60, w76, w161] 5 .leaf)
      [w14, w25, w42, w58, w83, w161] 5 (.node .leaf
      [w14, w25, w42, w59, w76, w161] 5 .leaf))
      [w14, w25, w44, w58, w76, w161] 5 (.node (.node .leaf
      [w14, w25, w45, w49, w95, w161] 5 .leaf)
      [w14, w25, w45, w51, w91, w161] 5 (.node .leaf
      [w14, w25, w45, w55, w83, w161] 5 .leaf))))
      [w14, w25, w45, w57, w76, w161] 5 (.node (.node (.node (.node .leaf
      [w14, w25, w46, w49, w91, w161] 5 .leaf)
      [w14, w25, w46, w55, w76, w161] 5 (.node .leaf
      [w14, w25, w47, w49, w83, w161] 5 .leaf))
      [w14, w25, w47, w51, w76, w161] 5 (.node (.node .leaf
      [w14, w25, w48, w49, w76, w161] 5 .leaf)
      [w14, w27, w34, w68, w76, w156] 5 (.node .leaf
      [w14, w29, w34, w64, w76, w156] 5 .leaf)))
      [w14, w31, w33, w62, w79, w156] 5 (.node (.node (.node .leaf
      [w14, w31, w34, w62, w76, w156] 5 .leaf)
      [w14, w32, w36, w49, w79, w156] 5 (.node .leaf
      [w14, w34, w36, w61, w76, w156] 5 .leaf))
      [w14, w34, w38, w60, w76, w156] 5 (.node (.node .leaf
      [w14, w34, w42, w59, w76, w156] 5 .leaf)
      [w14, w34, w44, w58, w76, w156] 5 (.node .leaf
      [w14, w34, w45, w57, w76, w156] 5 .leaf)))))
      [w14, w34, w46, w55, w76, w156] 5 (.node (.node (.node (.node (.node (.node .leaf
      [w14, w34, w47, w51, w76, w156] 5 .leaf)
      [w14, w34, w48, w49, w76, w156] 5 .leaf)
      [w16, w18, w23, w62, w91, w161] 5 (.node .leaf
      [w16, w18, w23, w68, w76, w161] 5 .leaf))
      [w16, w21, w23, w62, w83, w161] 5 (.node (.node .leaf
      [w16, w21, w23, w64, w76, w161] 5 .leaf)
      [w16, w22, w23, w62, w76, w161] 5 (.node .leaf
      [w16, w23, w36, w49, w108, w161] 5 .leaf)))
      [w16, w23, w36, w51, w107, w161] 5 (.node (.node (.node .leaf
      [w16, w23, w36, w55, w102, w161] 5 .leaf)
      [w16, w23, w36, w57, w97, w161] 5 (.node .leaf
      [w16, w23, w38, w49, w107, w161] 5 .leaf))
      [w16, w23, w38, w55, w97, w161] 5 (.node (.node .leaf
      [w16, w23, w42, w49, w102, w161] 5 .leaf)
      [w16, w23, w42, w51, w97, w161] 5 (.node .leaf
      [w16, w23, w44, w49, w97, w161] 5 .leaf))))
      [w16, w32, w36, w49, w76, w156] 5 (.node (.node (.node (.node .leaf
      [w23, w36, w49, w99, w108, w161] 5 .leaf)
      [w25, w31, w36, w49, w97, w161] 5 (.node .leaf
      [w25, w35, w36, w49, w95, w161] 5 .leaf))
      [w25, w35, w36, w51, w91, w161] 5 (.node (.node .leaf
      [w25, w35, w36, w55, w83, w161] 5 .leaf)
      [w25, w35, w36, w57, w76, w161] 5 (.node .leaf
      [w25, w35, w38, w49, w91, w161] 5 .leaf)))
      [w25, w35, w38, w55, w76, w161] 5 (.node (.node (.node .leaf
      [w25, w35, w42, w49, w83, w161] 5 .leaf)
      [w25, w35, w42, w51, w76, w161] 5 (.node .leaf
      [w25, w35, w44, w49, w76, w161] 5 .leaf))
      [w34, w35, w36, w57, w76, w156] 5 (.node (.node .leaf
      [w34, w35, w38, w55, w76, w156] 5 .leaf)
      [w34, w35, w42, w51, w76, w156] 5 (.node .leaf
      [w34, w35, w44, w49, w76, w156] 5 .leaf)))))))))))

def ents : List (List W × ℕ) := TT.entries

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_0 : ((ents.drop (16 * 0)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_1 : ((ents.drop (16 * 1)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_2 : ((ents.drop (16 * 2)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_3 : ((ents.drop (16 * 3)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_4 : ((ents.drop (16 * 4)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_5 : ((ents.drop (16 * 5)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_6 : ((ents.drop (16 * 6)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_7 : ((ents.drop (16 * 7)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_8 : ((ents.drop (16 * 8)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_9 : ((ents.drop (16 * 9)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_10 : ((ents.drop (16 * 10)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_11 : ((ents.drop (16 * 11)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_12 : ((ents.drop (16 * 12)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_13 : ((ents.drop (16 * 13)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_14 : ((ents.drop (16 * 14)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_15 : ((ents.drop (16 * 15)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_16 : ((ents.drop (16 * 16)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_17 : ((ents.drop (16 * 17)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_18 : ((ents.drop (16 * 18)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_19 : ((ents.drop (16 * 19)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_20 : ((ents.drop (16 * 20)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_21 : ((ents.drop (16 * 21)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_22 : ((ents.drop (16 * 22)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_23 : ((ents.drop (16 * 23)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_24 : ((ents.drop (16 * 24)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_25 : ((ents.drop (16 * 25)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_26 : ((ents.drop (16 * 26)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_27 : ((ents.drop (16 * 27)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_28 : ((ents.drop (16 * 28)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_29 : ((ents.drop (16 * 29)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_30 : ((ents.drop (16 * 30)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_31 : ((ents.drop (16 * 31)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_32 : ((ents.drop (16 * 32)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_33 : ((ents.drop (16 * 33)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_34 : ((ents.drop (16 * 34)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_35 : ((ents.drop (16 * 35)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_36 : ((ents.drop (16 * 36)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_37 : ((ents.drop (16 * 37)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_38 : ((ents.drop (16 * 38)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_39 : ((ents.drop (16 * 39)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_40 : ((ents.drop (16 * 40)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_41 : ((ents.drop (16 * 41)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_42 : ((ents.drop (16 * 42)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_43 : ((ents.drop (16 * 43)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_44 : ((ents.drop (16 * 44)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_45 : ((ents.drop (16 * 45)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_46 : ((ents.drop (16 * 46)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_47 : ((ents.drop (16 * 47)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_48 : ((ents.drop (16 * 48)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_49 : ((ents.drop (16 * 49)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_50 : ((ents.drop (16 * 50)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_51 : ((ents.drop (16 * 51)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_52 : ((ents.drop (16 * 52)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_53 : ((ents.drop (16 * 53)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_54 : ((ents.drop (16 * 54)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_55 : ((ents.drop (16 * 55)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_56 : ((ents.drop (16 * 56)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_57 : ((ents.drop (16 * 57)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_58 : ((ents.drop (16 * 58)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_59 : ((ents.drop (16 * 59)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_60 : ((ents.drop (16 * 60)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_61 : ((ents.drop (16 * 61)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_62 : ((ents.drop (16 * 62)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_63 : ((ents.drop (16 * 63)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_64 : ((ents.drop (16 * 64)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_65 : ((ents.drop (16 * 65)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_66 : ((ents.drop (16 * 66)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_67 : ((ents.drop (16 * 67)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_68 : ((ents.drop (16 * 68)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_69 : ((ents.drop (16 * 69)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_70 : ((ents.drop (16 * 70)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_71 : ((ents.drop (16 * 71)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_72 : ((ents.drop (16 * 72)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_73 : ((ents.drop (16 * 73)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_74 : ((ents.drop (16 * 74)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_75 : ((ents.drop (16 * 75)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_76 : ((ents.drop (16 * 76)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_77 : ((ents.drop (16 * 77)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_78 : ((ents.drop (16 * 78)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_79 : ((ents.drop (16 * 79)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_80 : ((ents.drop (16 * 80)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_81 : ((ents.drop (16 * 81)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_82 : ((ents.drop (16 * 82)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_83 : ((ents.drop (16 * 83)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_84 : ((ents.drop (16 * 84)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_85 : ((ents.drop (16 * 85)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_86 : ((ents.drop (16 * 86)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_87 : ((ents.drop (16 * 87)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_88 : ((ents.drop (16 * 88)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_89 : ((ents.drop (16 * 89)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_90 : ((ents.drop (16 * 90)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_91 : ((ents.drop (16 * 91)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_92 : ((ents.drop (16 * 92)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_93 : ((ents.drop (16 * 93)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_94 : ((ents.drop (16 * 94)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_95 : ((ents.drop (16 * 95)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_96 : ((ents.drop (16 * 96)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_97 : ((ents.drop (16 * 97)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_98 : ((ents.drop (16 * 98)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_99 : ((ents.drop (16 * 99)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_100 : ((ents.drop (16 * 100)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_101 : ((ents.drop (16 * 101)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_102 : ((ents.drop (16 * 102)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_103 : ((ents.drop (16 * 103)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_104 : ((ents.drop (16 * 104)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_105 : ((ents.drop (16 * 105)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_106 : ((ents.drop (16 * 106)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_107 : ((ents.drop (16 * 107)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_108 : ((ents.drop (16 * 108)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_109 : ((ents.drop (16 * 109)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_110 : ((ents.drop (16 * 110)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_111 : ((ents.drop (16 * 111)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_112 : ((ents.drop (16 * 112)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_113 : ((ents.drop (16 * 113)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_114 : ((ents.drop (16 * 114)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_115 : ((ents.drop (16 * 115)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_116 : ((ents.drop (16 * 116)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_117 : ((ents.drop (16 * 117)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_118 : ((ents.drop (16 * 118)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_119 : ((ents.drop (16 * 119)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_120 : ((ents.drop (16 * 120)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_121 : ((ents.drop (16 * 121)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_122 : ((ents.drop (16 * 122)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_123 : ((ents.drop (16 * 123)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_124 : ((ents.drop (16 * 124)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_125 : ((ents.drop (16 * 125)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_126 : ((ents.drop (16 * 126)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_127 : ((ents.drop (16 * 127)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_128 : ((ents.drop (16 * 128)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_129 : ((ents.drop (16 * 129)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_130 : ((ents.drop (16 * 130)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_131 : ((ents.drop (16 * 131)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_132 : ((ents.drop (16 * 132)).take 16).all (chk TT) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_all : ents.all (chk TT) = true :=
  all_of_chunks (chk TT) 16 133 ents (by decide +kernel) (fun j hj => by
    interval_cases j
    exacts [cert_0, cert_1, cert_2, cert_3, cert_4, cert_5, cert_6, cert_7, cert_8, cert_9, cert_10, cert_11, cert_12, cert_13, cert_14, cert_15, cert_16, cert_17, cert_18, cert_19, cert_20, cert_21, cert_22, cert_23, cert_24, cert_25, cert_26, cert_27, cert_28, cert_29, cert_30, cert_31, cert_32, cert_33, cert_34, cert_35, cert_36, cert_37, cert_38, cert_39, cert_40, cert_41, cert_42, cert_43, cert_44, cert_45, cert_46, cert_47, cert_48, cert_49, cert_50, cert_51, cert_52, cert_53, cert_54, cert_55, cert_56, cert_57, cert_58, cert_59, cert_60, cert_61, cert_62, cert_63, cert_64, cert_65, cert_66, cert_67, cert_68, cert_69, cert_70, cert_71, cert_72, cert_73, cert_74, cert_75, cert_76, cert_77, cert_78, cert_79, cert_80, cert_81, cert_82, cert_83, cert_84, cert_85, cert_86, cert_87, cert_88, cert_89, cert_90, cert_91, cert_92, cert_93, cert_94, cert_95, cert_96, cert_97, cert_98, cert_99, cert_100, cert_101, cert_102, cert_103, cert_104, cert_105, cert_106, cert_107, cert_108, cert_109, cert_110, cert_111, cert_112, cert_113, cert_114, cert_115, cert_116, cert_117, cert_118, cert_119, cert_120, cert_121, cert_122, cert_123, cert_124, cert_125, cert_126, cert_127, cert_128, cert_129, cert_130, cert_131, cert_132])

def frontOK (l : List W) : Bool :=
  (cuts l != -1) || !(optT TT 10 (11 - l.length) (canon l))

def front := inputs.sublists

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem front_0 : ((front.drop (128 * 0)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem front_1 : ((front.drop (128 * 1)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem front_2 : ((front.drop (128 * 2)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem front_3 : ((front.drop (128 * 3)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem front_4 : ((front.drop (128 * 4)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem front_5 : ((front.drop (128 * 5)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem front_6 : ((front.drop (128 * 6)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem front_7 : ((front.drop (128 * 7)).take 128).all frontOK = true := by
  decide +kernel

theorem front_all : front.all frontOK = true :=
  all_of_chunks frontOK 128 8 front (by decide +kernel) (fun j hj => by
    interval_cases j
    exacts [front_0, front_1, front_2, front_3, front_4, front_5, front_6, front_7])

def A : Fin 5 → Fin 5 → Bool := fun u v => (24618279 : ℕ).testBit (5 * u.val + v.val)

def posL : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 4)]

def negL : List (Fin 5 × Fin 5) :=
  [(0, 3), (0, 4), (1, 1), (1, 2), (1, 4), (2, 1), (2, 2), (2, 4), (3, 4), (4, 3)]

def samp (k : Fin 300) : Fin 5 × Fin 5 :=
  if k.val < 150 then negL.getD (k.val % 10) (0, 0) else posL.getD ((k.val - 150) / 10) (0, 0)

theorem input_rows : ∀ k : Fin 300,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 300, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 300) :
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

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 10)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hl3 : live basicOps goal 10 S := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hl3
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp front_all l hmem
  have hcut : cuts l = -1 := cuts_full (by rw [hlS]; exact hl3)
  have hopt : optT TT 10 (11 - l.length) (canon l) = false := by
    simpa [frontOK, hcut] using hrow
  have hS := (table_sound (T := TT) (fun e he => List.all_eq_true.mp cert_all e he) 10).1
  have hdead := hS 10 (11 - l.length) (canon l) (Nat.le_refl _) (canon_nodup hnd)
    (by rw [canon_length]; omega) hopt
  apply hdead
  rw [canon_toFinset, hlS]; exact hl3

end PEqualNP.Outside.L_meta_73474

theorem PEqualNP.Outside.L_meta_73474 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618279 (5 * i.val + j.val)) C) := by
  exact fun ⟨C, hm, _, hs, hr⟩ => PEqualNP.Outside.L_meta_73474.no_small C hm hs hr
