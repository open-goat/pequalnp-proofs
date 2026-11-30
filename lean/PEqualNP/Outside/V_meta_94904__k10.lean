import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_94904__k10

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

abbrev W := BitVec 228

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 114 := ((x >>> 114) ^^^ x).setWidth 114
def cuts (ws : List W) : BitVec 114 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 114) ++ (0 : BitVec 114)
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

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 114) (w : W) : Prop :=
  w.getLsbD (114+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 114) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 114+i.val < 228 := by omega
  have hi' : i.val < 228 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 114) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 114)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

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

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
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

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

/-- one operation of `dispatch` (join session: the check is cut into one lemma per first gate) -/
def dispatchOp (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) (w : W) : Bool :=
  let v := sep w ||| cuts r
  ((v == -1) && next extra (w :: r)) ||
  ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                     ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
  ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

theorem dispatch_ops (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) :
    dispatch extra next a b r = (ops a b).any (dispatchOp extra next a b r) := rfl

/-- the search below the first gate: pair number `i` of the wires, operation number `j` -/
def part (n e : ℕ) (ws : List W) (i j : ℕ) : Bool :=
  dispatchOp e (optimized n) ((pairs ws).getD i (0, 0, [])).1 ((pairs ws).getD i (0, 0, [])).2.1
    ((pairs ws).getD i (0, 0, [])).2.2
    ((ops ((pairs ws).getD i (0, 0, [])).1 ((pairs ws).getD i (0, 0, [])).2.1).getD j 0)

/-- `part` with the pair and the new wire written out (so each lemma below starts from plain numbers) -/
theorem part_eq (n e : ℕ) (ws : List W) (i j : ℕ) (A B : W) (R : List W) (Z : W)
    (h1 : (pairs ws).getD i (0, 0, []) = (A, B, R)) (h2 : (ops A B).getD j 0 = Z) :
    part n e ws i j = dispatchOp e (optimized n) A B R Z := by
  simp only [part, h1, h2]

theorem optimized_split (n e : ℕ) (ws : List W) (L : ℕ) (hL : (pairs ws).length = L)
    (hg : (ws == [goal] || ws == [~~~goal]) = false)
    (h : ∀ i, i < L → ∀ j, j < 4 → part n e ws i j = false) : optimized (n + 1) e ws = false := by
  simp only [optimized, hg, Bool.false_or, List.any_eq_false]
  rintro ⟨a, b, r⟩ hx
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
  simp only [dispatch_ops, List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
  intro w hw
  obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp hw
  have hj4 : j < 4 := by simpa [ops] using hj
  have h2 := h i (hL ▸ hi) j hj4
  simp only [part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, he,
    List.getElem?_eq_getElem hj, hwj] at h2
  exact h2

theorem search_split (n : ℕ) (inputs : List W)
    (hmain : optimized n (n + 1 - inputs.length) inputs = false)
    (hrest : (inputs.sublists.any fun ws =>
      (!(ws == inputs)) && (decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws)) = false) :
    search n inputs = false := by
  simp only [search, List.any_eq_false] at hrest ⊢
  intro ws hws
  by_cases e : ws = inputs
  · subst e; simp [hmain]
  · have h := hrest ws hws
    simpa [e] using h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 228 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 228)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 228) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 228) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 228) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#228)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def target (x : Fin 7 → Bool) : Bool :=
  Nat.testBit (116096339484797853434783027578734598015) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 7)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 228,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 228) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 7) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 8 inputs nd (lift low run)))

def rows : List W :=
  [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W),
   (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W),
   (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W),
   (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W),
   (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W),
   (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W),
   (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [8, 14]⟩, ⟨.not, [15]⟩], 16⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W)
    [(0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xffffffeb5acf5ad67eb3d6f59eb7c0000000000000000f0000000000f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W)
    [(0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xffffffffffffffffffffffffffffc018006bdeffdef7ffbff7fdffbff#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W)
    [(0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x00000014a530a529814c290a6148000800218c6e8c63701ba368dd1b0#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W)
    [(0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x00000000000000000000000000000010004a5291529480a4549522a40#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x10f493f5ad79ad6bc75e6b9af35c40000000000e0000700380601c030#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xffffffffffffffffffffffffffffc42924adef7eef7bffdfbbeefddff#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xef0b6c0a5286529438a194650ca3800800218c608c630f182308c118f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x00000000000000000000000000000421248c6310631880c4188620c40#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xa509243e0f91f07c8be47d1f23e88000000180600c0300180300c0180#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xffffffffffffffffffffffffffffe94a492f8feefc7f7ffbbf6fddfbf#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x5af6dbc1f06e0f83741b82e0dc17400800200c0e80607f03a0681d03f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x00000000000000000000000000002942490e0380701c00e01c0700e00#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xc60e383ff021ff8113ff801ffc01000000018c000c60001ba000dd000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xfffffffffffffffffffffffffffff18b8e2ffc6effe37fffe36fff1bf#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x39f1c7c00fde007eec007fe003fec0080020006e80037f000368001bf#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x000000000000000000000000000031838e0e7000738000e4400722000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xf80fc03ffffe000023ffffe00002000000018c6e8000001ba36800000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xfffffffffffffffffffffffffffffe0bf02fffff8c637ffffff8dd1bf#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x07f03fc00001ffffdc00001ffffdc008002000000c637f000000dd1bf#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x00000000000000000000000000003e03f00e7391000000e45c9000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0xfff0003ffffffffffc0800004000000800018c6e8c637f00000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0xfffffffffffffffffffffffffffffffc002fffffffffff1ba368dd1bf#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0x000fffc00000000003f7ffffbfffc000002000000000001ba368dd1bf#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0x00000000000000000000000000003ff4000e7391739c8000000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_0 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x10f493e10849084246124290921440000008421042108084108420840#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_1 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xffffffffffffffffffffffffffffc43124ce739f739cffe7dcf73ee7f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_2 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xef0b6c0a5286529438a194650ca380100042108110840f2044110220f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_3 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x00000014a530a529814c290a614804212484210e2108704388621c430#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_0 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xa509242a0a8150540aa0541502a08000000a0280501400a0140500a00#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_1 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xffffffff5fdffafefff7ffffbfffe952494fd3f17e9f8ffc5f97e2fcf#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_2 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x5af6dbc1504e0a82741382e09c1740100040501102808f0440902204f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_3 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x000000140510a0288144290a21482942490581602c0b00580b02c0580#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_0 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xc60e382b50015a8012b380159c010000000a5000528000a4400522000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_1 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xfffffffffaefffd77fffd6fffeb7f1938e4ffe917ff48ffff497ffa4f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_2 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x39f1c7c00ace00566c0056e002b6c0100040029100148f00149000a4f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_3 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x00000014a020a501014c000a600031838e05ac002d60005ba002dd000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_0 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xf80fc02b5ace000022b3d6e000020000000a5291000000a4549000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_1 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xffffffffffff5ad67ffffff59eb7fe13f04fffffd2948ffffffd22a4f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_2 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x07f03fc000015ad65c0000159eb5c0100040000052948f00000522a4f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_3 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x00000014a5300000014c290000003e03f005ad6e8000005bab6800000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_0 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0xfff0002b5acf5ad67c00000000000010000a529152948f00000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_1 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0xfffffffffffffffffebbd6f5deb7fffc004fffffffffffa4549522a4f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_2 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0x000fffc00000000002b3d6f59eb7c00000400000000000a4549522a4f#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_3 : dispatchOp 2 (optimized 7) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0x00000014a530a5298008000040003fec0005ad6ead6b7000000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_0 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x000000340d11a0688344691a23480000000c0300601800c0180600c00#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_1 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xb5fdb7ffaff9fd7fcffe7f9ff3fced636d8fe3fe7f1ff0ff9fe7fcff0#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_2 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x10f493c1a0680d03441a0280d01444212480601e0300f00780e03c070#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_3 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xa509240a0280501408a0140500a0a942490380e01c0700380701c0380#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_0 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x00041035a021ad01035e001af0000001040c6000630000c780063c000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_1 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xd6febbfffd79ffebd7ffeb9fff5d75a3ae8fff1e7ff8f0fff8e7ffc70#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_2 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x10f083c00d58006ac4006b80035c44202080031e0018f00018e000c70#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_3 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xc60a280a5000528010a180050c0131828a039c001ce000386001c3000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_0 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x10048035ad780000035e6b8000000401200c631e000000c798e000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_1 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xf8ffd3ffffffad6be7fffffaf35e7e23f48fffffe318f0fffffe3cc70#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_2 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x00f013c00001ad6bc400001af35c4020048000006318f00000063cc70#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_3 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xe80b400a5286000020a1946000023a02d0039ce180000038671800000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_0 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0x10f00035ad79ad6bc408000040000420000c631e6318f000000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_1 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0xfff493ffffffffffff5e6b9af35c7ffd248fffffffffffc798e63cc70#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_2 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0x000493c00000000003566b9ab35c400124800000000000c798e63cc70#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_3 : dispatchOp 2 (optimized 7) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0xef00000a528652943800000000003bdc00039ce19ce70f00000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_0 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x8408203e0001f00003e4001f20002102080f80007c0000f80007c0000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_1 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xe70f3c3fffb1fffd9bfffd1fffe9b9c3cf0fffe07fff00ffff07fff80#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_2 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x210104000f90007c88007d0003e88840410003e0001f00001f0000f80#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_3 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x42061801f0200f81101b8000dc01108186007c0003e00007e0003f000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_0 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xa009003e0f90000003e47d0000002802400f83e0000000f81f0000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_1 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xfd0fe43ffffff07cabffffff23eabf43f90ffffffc1f00ffffffc0f80#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_2 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x050024000001f07c8800001f23e88140090000007c1f00000007c0f80#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_3 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x5806c001f06e0000201b82e000021601b0007c1f80000007e0f800000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_0 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0xa500003e0f91f07c8800000000002940000f83e07c1f0000000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_1 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0xfff9243fffffffffffec7d1f63e8bffe490ffffffffffff81f07c0f80#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_2 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0x000924000000000003e47d1f23e8800249000000000000f81f07c0f80#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_3 : dispatchOp 2 (optimized 7) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0x5af00001f06e0f8374080000400016bc00007c1f83e0ff00000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_0 : dispatchOp 2 (optimized 7) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xc00e003ff020000003ff800000003003800ffc00000000ffe00000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_1 : dispatchOp 2 (optimized 7) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0xfe0ff83fffffff8133fffffffc033f83fe0fffffffe000ffffffff000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_2 : dispatchOp 2 (optimized 7) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x060038000001ff811000001ffc0101800e0000007fe000000007ff000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_3 : dispatchOp 2 (optimized 7) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
    (0x3801c0000fde000020007fe000020e00700003ff800000001ff800000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_0 : dispatchOp 2 (optimized 7) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0xc600003ff021ff811008000040003180000ffc007fe00000000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_1 : dispatchOp 2 (optimized 7) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0xfffe383fffffffffffff801ffc013fff8e0fffffffffffffe007ff000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_2 : dispatchOp 2 (optimized 7) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0x000e38000000000003f7801fbc0100038e000000000000ffe007ff000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_3 : dispatchOp 2 (optimized 7) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
    (0x39f000000fde007eec00000000000e7c000003ff801fff00000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_0 : dispatchOp 2 (optimized 7) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)]
    (0xf800003ffffe00002008000000003e00000fffff80000000000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_1 : dispatchOp 2 (optimized 7) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)]
    (0xffffc03fffffffffffffffe040023ffff00ffffffffffffffff800000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_2 : dispatchOp 2 (optimized 7) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)]
    (0x000fc0000000000003f7ffe000020003f0000000000000fffff800000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_3 : dispatchOp 2 (optimized 7) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
    [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)]
    (0x07f000000001ffffdc000000400001fc000000007fffff00000000000#228 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : search 8 rows = false := by
  refine search_split 8 rows ?_ (by decide +kernel)
  refine optimized_split 7 2 rows 21 (by decide +kernel) (by decide +kernel) ?_
  intro i hi j hj
  interval_cases i
  · interval_cases j
    · exact (part_eq 7 2 rows 0 0 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W)
        [(0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xffffffeb5acf5ad67eb3d6f59eb7c0000000000000000f0000000000f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_0_0
    · exact (part_eq 7 2 rows 0 1 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W)
        [(0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xffffffffffffffffffffffffffffc018006bdeffdef7ffbff7fdffbff#228 : W) (by decide +kernel) (by decide +kernel)).trans p_0_1
    · exact (part_eq 7 2 rows 0 2 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W)
        [(0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x00000014a530a529814c290a6148000800218c6e8c63701ba368dd1b0#228 : W) (by decide +kernel) (by decide +kernel)).trans p_0_2
    · exact (part_eq 7 2 rows 0 3 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W)
        [(0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x00000000000000000000000000000010004a5291529480a4549522a40#228 : W) (by decide +kernel) (by decide +kernel)).trans p_0_3
  · interval_cases j
    · exact (part_eq 7 2 rows 1 0 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x10f493f5ad79ad6bc75e6b9af35c40000000000e0000700380601c030#228 : W) (by decide +kernel) (by decide +kernel)).trans p_1_0
    · exact (part_eq 7 2 rows 1 1 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xffffffffffffffffffffffffffffc42924adef7eef7bffdfbbeefddff#228 : W) (by decide +kernel) (by decide +kernel)).trans p_1_1
    · exact (part_eq 7 2 rows 1 2 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xef0b6c0a5286529438a194650ca3800800218c608c630f182308c118f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_1_2
    · exact (part_eq 7 2 rows 1 3 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x00000000000000000000000000000421248c6310631880c4188620c40#228 : W) (by decide +kernel) (by decide +kernel)).trans p_1_3
  · interval_cases j
    · exact (part_eq 7 2 rows 2 0 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xa509243e0f91f07c8be47d1f23e88000000180600c0300180300c0180#228 : W) (by decide +kernel) (by decide +kernel)).trans p_2_0
    · exact (part_eq 7 2 rows 2 1 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xffffffffffffffffffffffffffffe94a492f8feefc7f7ffbbf6fddfbf#228 : W) (by decide +kernel) (by decide +kernel)).trans p_2_1
    · exact (part_eq 7 2 rows 2 2 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x5af6dbc1f06e0f83741b82e0dc17400800200c0e80607f03a0681d03f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_2_2
    · exact (part_eq 7 2 rows 2 3 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x00000000000000000000000000002942490e0380701c00e01c0700e00#228 : W) (by decide +kernel) (by decide +kernel)).trans p_2_3
  · interval_cases j
    · exact (part_eq 7 2 rows 3 0 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xc60e383ff021ff8113ff801ffc01000000018c000c60001ba000dd000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_3_0
    · exact (part_eq 7 2 rows 3 1 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xfffffffffffffffffffffffffffff18b8e2ffc6effe37fffe36fff1bf#228 : W) (by decide +kernel) (by decide +kernel)).trans p_3_1
    · exact (part_eq 7 2 rows 3 2 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x39f1c7c00fde007eec007fe003fec0080020006e80037f000368001bf#228 : W) (by decide +kernel) (by decide +kernel)).trans p_3_2
    · exact (part_eq 7 2 rows 3 3 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x000000000000000000000000000031838e0e7000738000e4400722000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_3_3
  · interval_cases j
    · exact (part_eq 7 2 rows 4 0 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xf80fc03ffffe000023ffffe00002000000018c6e8000001ba36800000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_4_0
    · exact (part_eq 7 2 rows 4 1 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xfffffffffffffffffffffffffffffe0bf02fffff8c637ffffff8dd1bf#228 : W) (by decide +kernel) (by decide +kernel)).trans p_4_1
    · exact (part_eq 7 2 rows 4 2 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x07f03fc00001ffffdc00001ffffdc008002000000c637f000000dd1bf#228 : W) (by decide +kernel) (by decide +kernel)).trans p_4_2
    · exact (part_eq 7 2 rows 4 3 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x00000000000000000000000000003e03f00e7391000000e45c9000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_4_3
  · interval_cases j
    · exact (part_eq 7 2 rows 5 0 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0xfff0003ffffffffffc0800004000000800018c6e8c637f00000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_5_0
    · exact (part_eq 7 2 rows 5 1 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0xfffffffffffffffffffffffffffffffc002fffffffffff1ba368dd1bf#228 : W) (by decide +kernel) (by decide +kernel)).trans p_5_1
    · exact (part_eq 7 2 rows 5 2 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0x000fffc00000000003f7ffffbfffc000002000000000001ba368dd1bf#228 : W) (by decide +kernel) (by decide +kernel)).trans p_5_2
    · exact (part_eq 7 2 rows 5 3 (0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0x00000000000000000000000000003ff4000e7391739c8000000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_5_3
  · interval_cases j
    · exact (part_eq 7 2 rows 6 0 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x10f493e10849084246124290921440000008421042108084108420840#228 : W) (by decide +kernel) (by decide +kernel)).trans p_6_0
    · exact (part_eq 7 2 rows 6 1 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xffffffffffffffffffffffffffffc43124ce739f739cffe7dcf73ee7f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_6_1
    · exact (part_eq 7 2 rows 6 2 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xef0b6c0a5286529438a194650ca380100042108110840f2044110220f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_6_2
    · exact (part_eq 7 2 rows 6 3 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x00000014a530a529814c290a614804212484210e2108704388621c430#228 : W) (by decide +kernel) (by decide +kernel)).trans p_6_3
  · interval_cases j
    · exact (part_eq 7 2 rows 7 0 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xa509242a0a8150540aa0541502a08000000a0280501400a0140500a00#228 : W) (by decide +kernel) (by decide +kernel)).trans p_7_0
    · exact (part_eq 7 2 rows 7 1 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xffffffff5fdffafefff7ffffbfffe952494fd3f17e9f8ffc5f97e2fcf#228 : W) (by decide +kernel) (by decide +kernel)).trans p_7_1
    · exact (part_eq 7 2 rows 7 2 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x5af6dbc1504e0a82741382e09c1740100040501102808f0440902204f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_7_2
    · exact (part_eq 7 2 rows 7 3 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x000000140510a0288144290a21482942490581602c0b00580b02c0580#228 : W) (by decide +kernel) (by decide +kernel)).trans p_7_3
  · interval_cases j
    · exact (part_eq 7 2 rows 8 0 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xc60e382b50015a8012b380159c010000000a5000528000a4400522000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_8_0
    · exact (part_eq 7 2 rows 8 1 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xfffffffffaefffd77fffd6fffeb7f1938e4ffe917ff48ffff497ffa4f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_8_1
    · exact (part_eq 7 2 rows 8 2 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x39f1c7c00ace00566c0056e002b6c0100040029100148f00149000a4f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_8_2
    · exact (part_eq 7 2 rows 8 3 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x00000014a020a501014c000a600031838e05ac002d60005ba002dd000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_8_3
  · interval_cases j
    · exact (part_eq 7 2 rows 9 0 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xf80fc02b5ace000022b3d6e000020000000a5291000000a4549000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_9_0
    · exact (part_eq 7 2 rows 9 1 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xffffffffffff5ad67ffffff59eb7fe13f04fffffd2948ffffffd22a4f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_9_1
    · exact (part_eq 7 2 rows 9 2 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x07f03fc000015ad65c0000159eb5c0100040000052948f00000522a4f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_9_2
    · exact (part_eq 7 2 rows 9 3 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x00000014a5300000014c290000003e03f005ad6e8000005bab6800000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_9_3
  · interval_cases j
    · exact (part_eq 7 2 rows 10 0 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0xfff0002b5acf5ad67c00000000000010000a529152948f00000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_10_0
    · exact (part_eq 7 2 rows 10 1 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0xfffffffffffffffffebbd6f5deb7fffc004fffffffffffa4549522a4f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_10_1
    · exact (part_eq 7 2 rows 10 2 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0x000fffc00000000002b3d6f59eb7c00000400000000000a4549522a4f#228 : W) (by decide +kernel) (by decide +kernel)).trans p_10_2
    · exact (part_eq 7 2 rows 10 3 (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0x00000014a530a5298008000040003fec0005ad6ead6b7000000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_10_3
  · interval_cases j
    · exact (part_eq 7 2 rows 11 0 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x000000340d11a0688344691a23480000000c0300601800c0180600c00#228 : W) (by decide +kernel) (by decide +kernel)).trans p_11_0
    · exact (part_eq 7 2 rows 11 1 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xb5fdb7ffaff9fd7fcffe7f9ff3fced636d8fe3fe7f1ff0ff9fe7fcff0#228 : W) (by decide +kernel) (by decide +kernel)).trans p_11_1
    · exact (part_eq 7 2 rows 11 2 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x10f493c1a0680d03441a0280d01444212480601e0300f00780e03c070#228 : W) (by decide +kernel) (by decide +kernel)).trans p_11_2
    · exact (part_eq 7 2 rows 11 3 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xa509240a0280501408a0140500a0a942490380e01c0700380701c0380#228 : W) (by decide +kernel) (by decide +kernel)).trans p_11_3
  · interval_cases j
    · exact (part_eq 7 2 rows 12 0 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x00041035a021ad01035e001af0000001040c6000630000c780063c000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_12_0
    · exact (part_eq 7 2 rows 12 1 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xd6febbfffd79ffebd7ffeb9fff5d75a3ae8fff1e7ff8f0fff8e7ffc70#228 : W) (by decide +kernel) (by decide +kernel)).trans p_12_1
    · exact (part_eq 7 2 rows 12 2 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x10f083c00d58006ac4006b80035c44202080031e0018f00018e000c70#228 : W) (by decide +kernel) (by decide +kernel)).trans p_12_2
    · exact (part_eq 7 2 rows 12 3 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xc60a280a5000528010a180050c0131828a039c001ce000386001c3000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_12_3
  · interval_cases j
    · exact (part_eq 7 2 rows 13 0 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x10048035ad780000035e6b8000000401200c631e000000c798e000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_13_0
    · exact (part_eq 7 2 rows 13 1 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xf8ffd3ffffffad6be7fffffaf35e7e23f48fffffe318f0fffffe3cc70#228 : W) (by decide +kernel) (by decide +kernel)).trans p_13_1
    · exact (part_eq 7 2 rows 13 2 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x00f013c00001ad6bc400001af35c4020048000006318f00000063cc70#228 : W) (by decide +kernel) (by decide +kernel)).trans p_13_2
    · exact (part_eq 7 2 rows 13 3 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xe80b400a5286000020a1946000023a02d0039ce180000038671800000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_13_3
  · interval_cases j
    · exact (part_eq 7 2 rows 14 0 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0x10f00035ad79ad6bc408000040000420000c631e6318f000000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_14_0
    · exact (part_eq 7 2 rows 14 1 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0xfff493ffffffffffff5e6b9af35c7ffd248fffffffffffc798e63cc70#228 : W) (by decide +kernel) (by decide +kernel)).trans p_14_1
    · exact (part_eq 7 2 rows 14 2 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0x000493c00000000003566b9ab35c400124800000000000c798e63cc70#228 : W) (by decide +kernel) (by decide +kernel)).trans p_14_2
    · exact (part_eq 7 2 rows 14 3 (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0xef00000a528652943800000000003bdc00039ce19ce70f00000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_14_3
  · interval_cases j
    · exact (part_eq 7 2 rows 15 0 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x8408203e0001f00003e4001f20002102080f80007c0000f80007c0000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_15_0
    · exact (part_eq 7 2 rows 15 1 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xe70f3c3fffb1fffd9bfffd1fffe9b9c3cf0fffe07fff00ffff07fff80#228 : W) (by decide +kernel) (by decide +kernel)).trans p_15_1
    · exact (part_eq 7 2 rows 15 2 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x210104000f90007c88007d0003e88840410003e0001f00001f0000f80#228 : W) (by decide +kernel) (by decide +kernel)).trans p_15_2
    · exact (part_eq 7 2 rows 15 3 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x42061801f0200f81101b8000dc01108186007c0003e00007e0003f000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_15_3
  · interval_cases j
    · exact (part_eq 7 2 rows 16 0 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xa009003e0f90000003e47d0000002802400f83e0000000f81f0000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_16_0
    · exact (part_eq 7 2 rows 16 1 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xfd0fe43ffffff07cabffffff23eabf43f90ffffffc1f00ffffffc0f80#228 : W) (by decide +kernel) (by decide +kernel)).trans p_16_1
    · exact (part_eq 7 2 rows 16 2 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x050024000001f07c8800001f23e88140090000007c1f00000007c0f80#228 : W) (by decide +kernel) (by decide +kernel)).trans p_16_2
    · exact (part_eq 7 2 rows 16 3 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x5806c001f06e0000201b82e000021601b0007c1f80000007e0f800000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_16_3
  · interval_cases j
    · exact (part_eq 7 2 rows 17 0 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0xa500003e0f91f07c8800000000002940000f83e07c1f0000000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_17_0
    · exact (part_eq 7 2 rows 17 1 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0xfff9243fffffffffffec7d1f63e8bffe490ffffffffffff81f07c0f80#228 : W) (by decide +kernel) (by decide +kernel)).trans p_17_1
    · exact (part_eq 7 2 rows 17 2 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0x000924000000000003e47d1f23e8800249000000000000f81f07c0f80#228 : W) (by decide +kernel) (by decide +kernel)).trans p_17_2
    · exact (part_eq 7 2 rows 17 3 (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0x5af00001f06e0f8374080000400016bc00007c1f83e0ff00000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_17_3
  · interval_cases j
    · exact (part_eq 7 2 rows 18 0 (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xc00e003ff020000003ff800000003003800ffc00000000ffe00000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_18_0
    · exact (part_eq 7 2 rows 18 1 (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0xfe0ff83fffffff8133fffffffc033f83fe0fffffffe000ffffffff000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_18_1
    · exact (part_eq 7 2 rows 18 2 (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x060038000001ff811000001ffc0101800e0000007fe000000007ff000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_18_2
    · exact (part_eq 7 2 rows 18 3 (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)]
        (0x3801c0000fde000020007fe000020e00700003ff800000001ff800000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_18_3
  · interval_cases j
    · exact (part_eq 7 2 rows 19 0 (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0xc600003ff021ff811008000040003180000ffc007fe00000000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_19_0
    · exact (part_eq 7 2 rows 19 1 (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0xfffe383fffffffffffff801ffc013fff8e0fffffffffffffe007ff000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_19_1
    · exact (part_eq 7 2 rows 19 2 (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0x000e38000000000003f7801fbc0100038e000000000000ffe007ff000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_19_2
    · exact (part_eq 7 2 rows 19 3 (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W)]
        (0x39f000000fde007eec00000000000e7c000003ff801fff00000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_19_3
  · interval_cases j
    · exact (part_eq 7 2 rows 20 0 (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)]
        (0xf800003ffffe00002008000000003e00000fffff80000000000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_20_0
    · exact (part_eq 7 2 rows 20 1 (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)]
        (0xffffc03fffffffffffffffe040023ffff00ffffffffffffffff800000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_20_1
    · exact (part_eq 7 2 rows 20 2 (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)]
        (0x000fc0000000000003f7ffe000020003f0000000000000fffff800000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_20_2
    · exact (part_eq 7 2 rows 20 3 (0xf80fc03ffffe000023ffffe000023e03f00fffff800000fffff800000#228 : W) (0xfff0003ffffffffffc08000040003ffc000fffffffffff00000000000#228 : W)
        [(0xffffffffffffffffffffffffffffc00800218c6e8c637f1ba368dd1bf#228 : W), (0xffffffeb5acf5ad67eb3d6f59eb7c010004a529152948fa4549522a4f#228 : W), (0x10f493f5ad79ad6bc75e6b9af35c4421248c631e6318f0c798e63cc70#228 : W), (0xa509243e0f91f07c8be47d1f23e8a942490f83e07c1f00f81f07c0f80#228 : W), (0xc60e383ff021ff8113ff801ffc0131838e0ffc007fe000ffe007ff000#228 : W)]
        (0x07f000000001ffffdc000000400001fc000000007fffff00000000000#228 : W) (by decide +kernel) (by decide +kernel)).trans p_20_3

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 7 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 228, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem orderStep (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ (w v : List Bool), w.length = v.length →
      (∀ i, w.getD i false = true → v.getD i false = true) →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length
        = (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) v).length ∧
      ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).getD i false = true →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) v).getD i false = true := by
  induction gs with
  | nil => intro w v hl hm; exact ⟨hl, hm⟩
  | cons g gs ih =>
    intro w v hl hm
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    · simp [hl]
    · have hab : g.op.eval (g.inputs.map fun i => w.getD i false) = true →
          g.op.eval (g.inputs.map fun i => v.getD i false) = true := by
        rcases hg g (List.mem_cons_self) with h | h
        · rw [h]; simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
          rintro H x ⟨j, hj, rfl⟩
          exact hm j (H _ ⟨j, hj, rfl⟩)
        · rw [h]; simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
          rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
          exact ⟨_, ⟨j, hj, rfl⟩, hm j hx⟩
      intro i hi
      rcases lt_trichotomy i w.length with h1 | h1 | h1
      · rw [List.getD_append _ _ _ _ h1] at hi
        rw [List.getD_append _ _ _ _ (hl ▸ h1)]
        exact hm i hi
      · subst h1
        rw [List.getD_append_right _ _ _ _ le_rfl] at hi
        rw [hl, List.getD_append_right _ _ _ _ le_rfl] at *
        simp at hi ⊢
        exact hab hi
      · rw [List.getD_eq_default] at hi
        · simp at hi
        · simp; omega

theorem base {n : ℕ} (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true) :
    ∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true := by
  intro i hi
  by_cases h : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, Option.getD] at hi ⊢
    simp_all
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    simp at hi

theorem mono_eval (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) {n : ℕ}
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  have hg : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    have := (hC g hg).1
    simpa using this
  exact (orderStep C.gates hg (List.ofFn x) (List.ofFn y) (by simp) (base x y hxy)).2 C.output

theorem checked : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096339484797853434783027578734598015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096339484797853434783027578734598015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  constructor
  · exact ⟨witness, by simp [FanInTwo,witness], by decide, witness_ok⟩
  · intro s hs
    obtain ⟨C, fits, size, computes⟩ := hs
    have h := bound_from_search rows rfl (by decide) reject sample_ok C.gates C.output fits computes
    by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
    · obtain ⟨g, mem, op⟩ := hasNot
      have short : binaryCost C.gates < C.size :=
        (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr
          ⟨g, mem, by simp [isBinary, op]⟩
      omega
    · have mono : Monotone2 C := by
        intro g mem
        obtain ⟨op, cap⟩ := fits g mem
        have no : g.op ≠ GateOp.not := fun h => hasNot ⟨g, mem, h⟩
        exact ⟨by simpa [no] using op, cap⟩
      let x0 : Fin 7 → Bool := fun i => Nat.testBit 3 i.val
      let x1 : Fin 7 → Bool := fun i => Nat.testBit 7 i.val
      have hle : ∀ j : Fin 7, x0 j = true → x1 j = true := by decide
      have imp := mono_eval C mono x0 x1 hle
      rw [computes, computes] at imp
      exact False.elim ((by decide +kernel : ¬ ((116096339484797853434783027578734598015 : ℕ).testBit (tableIndex x0) = true →
         (116096339484797853434783027578734598015 : ℕ).testBit (tableIndex x1) = true)) imp)

end PEqualNP.Outside.V_meta_94904__k10

theorem PEqualNP.Outside.V_meta_94904__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096339484797853434783027578734598015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096339484797853434783027578734598015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  PEqualNP.Outside.V_meta_94904__k10.checked
