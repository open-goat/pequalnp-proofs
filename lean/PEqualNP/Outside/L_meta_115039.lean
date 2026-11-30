import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115039

-- Signed search and circuit compilation adapted from L_meta_13471.lean at
-- 2391bb6af910f783cc2d892dfdc5bfff198ea358.

-- The signed live-wire search is taken from the project proof of L-meta-1449,
-- which adapted the finite search of L-meta-1429.
-- The live-wire compression argument follows the project proof of L-meta-703.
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

-- The upper and lower halves represent opposite target labels on 1023 pairs of assignments.
abbrev W := BitVec 2046
-- Free complementation leaves four binary choices up to output polarity.
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 1023 := ((x >>> 1023) ^^^ x).setWidth 1023
def cuts (ws : List W) : BitVec 1023 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 1023) ++ (0 : BitVec 1023)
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

def differs (i : Fin 1023) (w : W) : Prop :=
  w.getLsbD (1023+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 1023) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 1023+i.val < 2046 := by omega
  have hi' : i.val < 2046 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 1023) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

set_option maxRecDepth 100000 in
theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 1023)[j]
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

open PEqualNP.CircuitLowerBounds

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
  · change reachable av (BitVec.allOnes 2046 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 2046)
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

private def bit (k : Fin 2046) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 2046) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 2046) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#2046)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      BitVec.getElem_zero,bit0,Bool.not_false] <;> rfl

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
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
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
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by rw [eq, BitVec.not_not]), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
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
def ins : List W := [0x3fffffffe00000000fffffffffffffffffffffffffffffffff000000007ffffffffffffffffffffffffffffffff800000003fffffffffffffffffffffffffffffffffffffffffffffffff000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000003ffffffffffffffffffffffff8012012480090092400480492002402490012012480090092400480492002402490012012480090092400480492002402490012012480090092400480492002402490012012480090092400480492002402490012012480090092400480492002402490012012480090092400480492002402490012012480090092400480492, 0x3ffffffffffffffff000000007fffffffc00000001ffffffffffffffff800000003fffffffe00000000ffffffffffffffffc00000001ffffffff000000007ffffffffffffffffffffffffffffffff800000003fffffffe00000000ffffffff800000003fffffffe00000000fffffffffffffffffffffffffffffffffffffffffa4a4544912522a248929151244948a89224a4544912522a248929151244948a89224a4544912522a248929151244948a89224a4544912522a248929151244948a89224a4544912522a248929151244948a89224a4544912522a248929151244948a89224a4544912522a248929151244948a89224a4544912522a24892915124, 0x3ffffffffffffffffffffffff80000000000000001ffffffffffffffffffffffffc0000000000000000ffffffffffffffffffffffffe00000000000000007fffffffc00000001ffffffffffffffffffffffffc0000000000000000ffffffffffffffffc0000000000000000ffffffffffffffffc00000001ffffffff000000004938998e249c4cc7124e266389271331c4938998e249c4cc7124e266389271331c4938998e249c4cc7124e266389271331c4938998e249c4cc7124e266389271331c4938998e249c4cc7124e266389271331c4938998e249c4cc7124e266389271331c4938998e249c4cc7124e266389271331c4938998e249c4cc7124e26638, 0x3ffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffff80000000000000001fffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000ffffffffffffffffffffffffe000000000000000071c0e1f038e070f81c70387c0e381c3e071c0e1f038e070f81c70387c0e381c3e071c0e1f038e070f81c70387c0e381c3e071c0e1f038e070f81c70387c0e381c3e071c0e1f038e070f81c70387c0e381c3e071c0e1f038e070f81c70387c0e381c3e071c0e1f038e070f81c70387c0e381c3e071c0e1f038e070f81c70387c0, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000007e00fe003f007f001f803f800fc01fc007e00fe003f007f001f803f800fc01fc007e00fe003f007f001f803f800fc01fc007e00fe003f007f001f803f800fc01fc007e00fe003f007f001f803f800fc01fc007e00fe003f007f001f803f800fc01fc007e00fe003f007f001f803f800fc01fc007e00fe003f007f001f803f800, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff00003fff80001fffc0000fffe00007fff00003fff80001fffc0000fffe00007fff00003fff80001fffc0000fffe00007fff00003fff80001fffc0000fffe00007fff00003fff80001fffc0000fffe00007fff00003fff80001fffc0000fffe00007fff00003fff80001fffc0000fffe00007fff00003fff80001fffc0000]

theorem nd : ins.Nodup := by decide +kernel

-- A wire whose alternate evaluation disagrees with the restricted row is constant
-- until some binary gate can be skipped. Not gates never consume binary budget.
def ConstWire (z : W) : Prop := z = 0 ∨ z = ~~~0

theorem const_not {z : W} (h : ConstWire z) : ConstWire (~~~z) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl BitVec.not_not

set_option maxRecDepth 5000 in
theorem constant_and {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y)
    (h : ConstWire x ∨ ConstWire y) : holds av (x &&& y) := by
  rcases h with (rfl | rfl) | (rfl | rfl)
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact Or.inl rfl
  · change holds av (BitVec.allOnes 2046 &&& y)
    rwa [BitVec.allOnes_and]
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact Or.inl rfl
  · change holds av (x &&& BitVec.allOnes 2046)
    rwa [BitVec.and_allOnes]

theorem constant_or {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y)
    (h : ConstWire x ∨ ConstWire y) : holds av (x ||| y) := by
  have hh := constant_and (holds_not hx) (holds_not hy) (h.elim
    (fun p => Or.inl (const_not p)) (fun p => Or.inr (const_not p)))
  simpa only [BitVec.not_and, BitVec.not_not] using holds_not hh

def agrees (k : Fin 2046) (w : List W) (alt : List Bool) : Prop :=
  ∀ i, ConstWire (w.getD i 0) ∨ alt.getD i false = bit k (w.getD i 0)

set_option maxRecDepth 5000 in
theorem advance (k : Fin 2046) (w : List W) (alt : List Bool) (g : Gate)
    (av : Finset W) (hv : ∀ u ∈ w, holds av u) (hg : legal g) (h : agrees k w alt)
    (hskip : isBinary g = true → ¬ holds av (action w g)) :
    ConstWire (action w g) ∨ g.op.eval (g.inputs.map fun i => alt.getD i false) = bit k (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
  all_goals rcases hop with rfl|rfl|rfl
  all_goals simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
    List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
    List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
    Bool.and_true,Bool.or_false,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes] at hskip ⊢
  all_goals first
    | exact Or.inl (Or.inl rfl)
    | exact Or.inl (Or.inr rfl)
    | exact h i
    | rcases h i with hi | hi
      · exact Or.inl (const_not hi)
      · exact Or.inr (by simpa only [bit, BitVec.getElem_not] using congrArg Bool.not hi)
    | apply Or.inr
      rcases h i with hi | hi
      · exact (hskip rfl (constant_and (available_read hv i) (available_read hv j) (Or.inl hi))).elim
      rcases h j with hj | hj
      · exact (hskip rfl (constant_and (available_read hv i) (available_read hv j) (Or.inr hj))).elim
      simpa only [bit, BitVec.getElem_and] using congrArg₂ (· && ·) hi hj
    | apply Or.inr
      rcases h i with hi | hi
      · exact (hskip rfl (constant_or (available_read hv i) (available_read hv j) (Or.inl hi))).elim
      rcases h j with hj | hj
      · exact (hskip rfl (constant_or (available_read hv i) (available_read hv j) (Or.inr hj))).elim
      simpa only [bit, BitVec.getElem_or] using congrArg₂ (· || ·) hi hj

theorem agrees_append {k : Fin 2046} {w : List W} {alt : List Bool} {z : W} {b : Bool}
    (hlen : alt.length = w.length) (h : agrees k w alt) (hz : ConstWire z ∨ b = bit k z) :
    agrees k (w ++ [z]) (alt ++ [b]) := by
  intro i
  by_cases hi : i < w.length
  · have hi' : i < alt.length := by omega
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_append_left hi'] using h i
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
    by_cases he : i = w.length
    · simpa [he] using hz
    · left; left
      have hn : i - w.length ≠ 0 := by omega
      simp [List.getElem?_cons, hn]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem compile_strict (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal)
    (k : Fin 2046) (alt : List Bool) (hlen : alt.length = w.length)
    (ha : agrees k w alt) (hne : (gs.foldl step alt).getD out false ≠ bit k goal) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ ∃ j, j < binaryCost gs ∧ build basicOps t j av := by
  induction gs generalizing w av alt with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    rcases ha out with hc | heq
    · rw [hv] at hc
      rcases hc with hc | hc
      · exact ((by decide : goal ≠ 0) hc).elim
      · exact ((by decide : goal ≠ ~~~0) hc).elim
    · rw [hv] at heq
      exact (hne heq).elim
  | cons g gs ih =>
    have hg0 := hg g (by simp)
    have hg' : ∀ t ∈ gs, legal t := fun t ht => hg t (by simp [ht])
    let z := action w g
    have ev : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k
      simpa only [List.foldl_cons, action_spec w g hg0] using he k
    have hw' {A : Finset W} (old : ∀ u ∈ w, holds A u) (new : holds A z) :
        ∀ u ∈ w ++ [z], holds A u := by
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact old u hu
      · exact (List.mem_singleton.mp hu) ▸ new
    have recurse {A : Finset W} (old : ∀ u ∈ w, holds A u) (new : holds A z)
        (noCheap : isBinary g = true → ¬ holds av z) :=
      ih hg' (w ++ [z]) A (hw' old new) ev (step alt g)
        (by simp [step, hlen]) (agrees_append hlen ha (advance k w alt g av hw hg0 ha noCheap))
        (by simpa only [List.foldl_cons] using hne)
    have hstep := gate_reach w av hw g hg0
    cases neg : isBinary g
    · simp only [neg, Bool.false_eq_true, ite_false] at hstep
      simpa [binaryCost, neg] using recurse hw hstep (by simp [neg])
    · have len : binaryCost (g :: gs) = binaryCost gs + 1 := by simp [binaryCost, neg]
      rw [len]
      by_cases hc : holds av z
      · obtain ⟨t, ht, run⟩ := compile gs out hg' (w ++ [z]) av (hw' hw hc) ev
        exact ⟨t, ht, binaryCost gs, by omega, run⟩
      · simp only [neg, ite_true] at hstep
        obtain ⟨a,ha',b,hb',ne,new,op,rep⟩ := hstep.resolve_left hc
        obtain ⟨t, ht, j, hj, run⟩ := recurse (fun u hu => holds_insert (hw u hu)) rep (fun _ => hc)
        exact ⟨t, ht, j+1, by omega, Or.inr ⟨a,ha',b,hb',ne,new,op,run⟩⟩

def target (x : Fin 7 → Bool) : Bool :=
  Nat.testBit 312259105410070777041906705642883172488
    (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

theorem alt_spec :
    target (Fin.snoc (fun i : Fin 6 => bit (1188 : Fin 2046) (ins.getD i.val 0)) false) ≠
      bit (1188 : Fin 2046) goal := by decide +kernel

theorem wire_list (b : Bool) (k : Fin 2046) :
    List.ofFn (Fin.snoc (fun i : Fin 6 => bit k (ins.getD i.val 0)) b) =
      ins.map (bit k) ++ [b] := by
  rw [List.ofFn_succ', Fin.snoc_last]
  congr 1
def witness7 : Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [4, 6]⟩,
    ⟨.or, [9, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 2]⟩,
    ⟨.and, [8, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩


theorem witness7_eval : ∀ x : Fin 7 → Bool, witness7.eval (List.ofFn x) = target x := by
  decide +kernel

theorem fold_action (gs : List Gate) (w : List W) (k : Fin 2046) (hg : ∀ g ∈ gs, legal g) :
    gs.foldl step (w.map (bit k)) =
      (gs.foldl (fun w g => w ++ [action w g]) w).map (bit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, action_spec w g (hg g (by simp))]; apply ih
    exact fun t ht => hg t (by simp [ht])

set_option maxRecDepth 5000 in
theorem ones_bit (k : Fin 2046) : bit k (~~~(0 : W)) = true :=
  BitVec.getElem_allOnes k.val k.isLt

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row_spec (k : Fin 2046) :
    target (Fin.snoc (fun i : Fin 6 => bit k (ins.getD i.val 0)) true) = bit k goal := by
  have htrue := ones_bit k
  let w := ins ++ [~~~(0 : W)]
  have hm : w.map (bit k) = ins.map (bit k) ++ [true] := by
    simp only [w, List.map_append, List.map_cons, List.map_nil, htrue]
  rw [← witness7_eval, wire_list, ← hm]
  change (witness7.gates.foldl step (w.map (bit k))).getD witness7.output false = _
  have hok : ∀ g ∈ witness7.gates, legal g := by simp [witness7, legal]
  have out : (witness7.gates.foldl (fun w g => w ++ [action w g]) w).getD witness7.output 0 = goal := by
    decide +kernel
  rw [fold_action _ _ _ hok, read_bit, out]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem lower_of_reject (reject : search 7 ins = false) (C : Circuit)
    (ok : ∀ g ∈ C.gates, legal g)
    (evalC : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) : 9 ≤ binaryCost C.gates := by
  let w := ins ++ [~~~0]
  let k : Fin 2046 := 1188
  let alt := ins.map (bit k) ++ [false]
  have hv : ∀ u ∈ ins, holds ins.toFinset u := fun u hu =>
    .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have hw : ∀ u ∈ w, holds ins.toFinset u := by
    intro u hu
    rcases List.mem_append.mp hu with hi | hi
    · exact hv u hi
    · exact (List.mem_singleton.mp hi) ▸ Or.inr (Or.inl rfl)
  have he (q : Fin 2046) : (C.gates.foldl step (w.map (bit q))).getD C.output false = bit q goal := by
    have htrue := ones_bit q
    have hm : w.map (bit q) = ins.map (bit q) ++ [true] := by
      simp only [w, List.map_append, List.map_cons, List.map_nil, htrue]
    rw [hm, ← wire_list]
    exact (evalC _).trans (row_spec q)
  have hne : (C.gates.foldl step alt).getD C.output false ≠ bit k goal := by
    rw [show alt = List.ofFn (Fin.snoc (fun i : Fin 6 => bit k (ins.getD i.val 0)) false) from (wire_list false k).symm]
    exact fun h => alt_spec ((evalC _).symm.trans h)
  have ha : agrees k w alt := by
    apply agrees_append (by simp)
    · intro i; exact Or.inr (read_bit ins i k)
    · exact Or.inl (Or.inr rfl)
  obtain ⟨t, ht, j, hj, hbuild⟩ := compile_strict C.gates C.output ok w ins.toFinset hw he k alt (by simp [w, alt]) ha hne
  by_contra! hsmall
  have lift {a b : ℕ} (hle : a ≤ b) (run : build basicOps t a ins.toFinset) : build basicOps t b ins.toFinset := by
    induction hle with
    | refl => exact run
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 7 ins nd (lift (by omega) hbuild)))

theorem finish_of_reject (reject : search 7 ins = false) (s : ℕ)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target s) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool,
      C.eval (List.ofFn x) = target x := by
  obtain ⟨C, ok, bound, evalC⟩ := h
  by_cases hn : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hm, hop⟩ := hn
    have hcount : binaryCost C.gates < C.size :=
      List.length_filter_lt_length_iff_exists.mpr ⟨g, hm, by simp [isBinary, hop]⟩
    have hlow := lower_of_reject reject C ok evalC
    refine ⟨witness7, by simp [PEqualNP.MetaComplexity.Monotone2, witness7], ?_, witness7_eval⟩
    change 10 ≤ s
    omega
  · refine ⟨C, ?_, bound, evalC⟩
    intro g hm
    obtain ⟨hop, cap⟩ := ok g hm
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at hop
    exact ⟨hop.elim Or.inl (fun e => e.elim Or.inr (fun eq => (hn ⟨g, hm, eq⟩).elim)), cap⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
theorem reject : search 7 ins = false := by decide +kernel

end PEqualNP.Outside.L_meta_115039

open PEqualNP.Outside.L_meta_115039 in
theorem PEqualNP.Outside.L_meta_115039 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259105410070777041906705642883172488 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259105410070777041906705642883172488 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) :=
  finish_of_reject reject
