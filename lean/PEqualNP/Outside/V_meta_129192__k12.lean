import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129192__k12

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

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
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

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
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
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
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
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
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

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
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

abbrev Z := ℕ × ℕ

def st (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def bor (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
def band (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x
def bnot (x : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false x
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := rfl
theorem bor_eq (x y : Bool) : bor x y = (x || y) := by cases x <;> rfl
theorem band_eq (x y : Bool) : band x y = (x && y) := by cases x <;> rfl
theorem bnot_eq (x : Bool) : bnot x = !x := by cases x <;> rfl

def sepN (P x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 128) x) P
def enc (w : W) : Z := (w.toNat, (sep w).toNat)
def cutsZ (zs : List Z) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun z _ ih => Nat.lor z.2 ih) zs
def isGoalZ (G M : ℕ) (zs : List Z) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z t _ => List.rec (motive := fun _ => Bool) (bor (Nat.beq z.1 G) (Nat.beq z.1 M)) (fun _ _ _ => false) t) zs
def revApp (pre t : List Z) : List Z :=
  List.rec (motive := fun _ => List Z → List Z) (fun acc => acc) (fun x _ ih acc => ih (x :: acc)) pre t
def stL (l : List Z) (k : List Z → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k []) (fun x t _ => k (x :: t)) l
def forceL (l : List Z) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun z _ ih k => st z.1 fun a => st z.2 fun b => ih (fun r => k ((a, b) :: r))) l
abbrev Z3 := Z × ℕ
def stripK (t : List Z3) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun p _ ih k => Prod.rec (motive := fun _ => Bool) (fun z _ => ih (fun r => k (z :: r))) p) t
def mkR (pre : List Z) (t : List Z3) (k : List Z → Bool) : Bool :=
  stripK t fun s => stL (revApp pre s) k
def sufFin (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c c' : ℕ) : Bool := k ((z, c) :: ts) c'
def sufStep (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c : ℕ) : Bool := st (Nat.lor z.2 c) (sufFin k z ts c)
def sufK (zs : List Z) : (List Z3 → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z3 → ℕ → Bool) → Bool) (fun k => k [] 0) (fun z _ ih k => ih (sufStep k z)) zs
def stepB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (zb : Z) (suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (zb :: pre) (Nat.lor zb.2 cp)) true (f zb pre t (Nat.lor cp suf))
def loopB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun b t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepB f t ih pre cp) b) t pre cp
def stepA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (za : Z) (_suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (za :: pre) (Nat.lor za.2 cp)) true (loopB (f za) t pre cp)
def loopA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (ws : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun a t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepA f t ih pre cp) a) ws pre cp
def tryZ (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (next extra ((w, sw) :: r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (next e ((w, sw) :: a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (next e ((w, sw) :: b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => next e ((w, sw) :: a :: b :: r)))))
def tryR (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (mkR pre t fun r => next extra ((w, sw) :: r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (mkR pre t fun r => next e ((w, sw) :: a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (mkR pre t fun r => next e ((w, sw) :: b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => mkR pre t fun r => next e ((w, sw) :: a :: b :: r)))))
def dispB (P M F extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryZ P M extra next base a b r))
    (bor (st (Nat.lor a.1 b.1) (tryZ P M extra next base a b r))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryZ P M extra next base a b r))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryZ P M extra next base a b r))))
def dispR (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryR P M extra next base a b pre t))
    (bor (st (Nat.lor a.1 b.1) (tryR P M extra next base a b pre t))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryR P M extra next base a b pre t))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryR P M extra next base a b pre t))))
def dispH (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  Bool.rec (motive := fun _ => Bool) (dispR P M F extra next a b base pre t)
    (mkR pre t fun r => dispB P M F extra next base a b r) (Nat.ble 2 extra)
def dispZ (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (r : List Z) : Bool :=
  st (cutsZ r) fun base => dispB P M F extra next base a b r
def dispHf (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  dispH P M F extra next a b base pre t
def try0d (nx : List Z → Bool) (w sw : ℕ) (r : List Z) : Bool := nx ((w, sw) :: r)
def try0e (nx : List Z → Bool) (pre : List Z) (t : List Z3) (w sw : ℕ) : Bool := mkR pre t (try0d nx w sw)
def try0c (P : ℕ) (nx : List Z → Bool) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) (try0e nx pre t w)
def disp0 (P M F : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land b.1 (Nat.sub F a.1)) (try0c P nx pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land b.1 (Nat.sub F a.1))) base) M))
        true
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 (Nat.sub F b.1)) (try0c P nx pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land a.1 (Nat.sub F b.1))) base) M)))
      true
      (Bool.rec (motive := fun _ => Bool) false (st (Nat.lor a.1 b.1) (try0c P nx pre t))
        (Nat.beq (Nat.lor (sepN P (Nat.lor a.1 b.1)) base) M)))
    true
    (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 b.1) (try0c P nx pre t))
      (Nat.beq (Nat.lor (sepN P (Nat.land a.1 b.1)) base) M))
def fastK (P M F : ℕ) (nx : List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool := loopA (disp0 P M F nx) ts [] 0
def genK (P M F extra : ℕ) (next : ℕ → List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool :=
  loopA (dispHf P M F extra next) ts [] 0
def optimizedZ (P M F G k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalZ G M zs)
    (fun _ ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra ih)) (sufK zs (fastK P M F (ih 0)))
        (Nat.beq extra 0))
      true (isGoalZ G M zs)) k
def zipK (P : ℕ) (ws : List ℕ) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => st w fun w' => st (sepN P w') fun s => ih (fun r => k ((w', s) :: r))) ws
def searchZ (n : ℕ) (inputs : List ℕ) : Bool :=
  st (Nat.pow 2 128) fun P => st (Nat.sub P 1) fun M => st (Nat.sub (Nat.pow 2 256) 1) fun F => st (Nat.mul M P) fun G =>
    zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedZ P M F G n e s)

theorem revApp_eq (pre t : List Z) : revApp pre t = pre.reverse ++ t := by
  induction pre generalizing t with
  | nil => rfl
  | cons x pre ih => show revApp pre (x :: t) = _; rw [ih]; simp

theorem stL_eq (l : List Z) (k : List Z → Bool) : stL l k = k l := by
  cases l <;> rfl

theorem forceL_eq (l : List Z) (k : List Z → Bool) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons z t ih =>
    show st z.1 (fun a => st z.2 fun b => forceL t (fun r => k ((a, b) :: r))) = _
    rw [st_eq, st_eq, ih]

def triples : List Z → List Z3
  | [] => []
  | z :: t => (z, cutsZ t) :: triples t

theorem strip_triples (t : List Z) : (triples t).map Prod.fst = t := by
  induction t with
  | nil => rfl
  | cons z t ih => simp [triples, ih]

theorem stripK_eq (t : List Z3) (k : List Z → Bool) : stripK t k = k (t.map Prod.fst) := by
  induction t generalizing k with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨z, c⟩ := p
    show stripK t (fun r => k (z :: r)) = _
    rw [ih]; rfl

theorem mkR_eq (pre : List Z) (t : List Z3) (k : List Z → Bool) :
    mkR pre t k = k (pre.reverse ++ t.map Prod.fst) := by
  unfold mkR
  rw [stripK_eq, stL_eq, revApp_eq]

theorem rec_or (x y : Bool) : Bool.rec (motive := fun _ => Bool) y true x = (x || y) := by cases x <;> rfl
theorem rec_and (x y : Bool) : Bool.rec (motive := fun _ => Bool) false y x = (x && y) := by cases x <;> rfl

theorem sufK_eq (zs : List Z) (k : List Z3 → ℕ → Bool) : sufK zs k = k (triples zs) (cutsZ zs) := by
  induction zs generalizing k with
  | nil => rfl
  | cons z t ih =>
    show sufK t (sufStep k z) = _
    rw [ih]; rfl

theorem cutsZ_append (x y : List Z) : cutsZ (x ++ y) = Nat.lor (cutsZ x) (cutsZ y) := by
  induction x with
  | nil => show cutsZ y = Nat.lor 0 (cutsZ y); simp
  | cons z t ih =>
    show Nat.lor z.2 (cutsZ (t ++ y)) = Nat.lor (Nat.lor z.2 (cutsZ t)) (cutsZ y)
    rw [ih]; exact (Nat.lor_assoc _ _ _).symm

theorem cutsZ_reverse (x : List Z) : cutsZ x.reverse = cutsZ x := by
  induction x with
  | nil => rfl
  | cons z t ih =>
    rw [List.reverse_cons, cutsZ_append, ih]
    show Nat.lor (cutsZ t) (Nat.lor z.2 0) = Nat.lor z.2 (cutsZ t)
    rw [show Nat.lor z.2 0 = z.2 from Nat.or_zero _]; exact Nat.lor_comm _ _

theorem loopB_eq (f : Z → List Z → List Z3 → ℕ → Bool) (g : Z → ℕ → List Z → Bool)
    (hf : ∀ b pre t base, f b pre t base = g b base (pre.reverse ++ t.map Prod.fst)) (t pre : List Z) :
    loopB f (triples t) pre (cutsZ pre) =
      (singles t).any (fun p => g p.1 (cutsZ (pre.reverse ++ p.2)) (pre.reverse ++ p.2)) := by
  induction t generalizing pre with
  | nil => rfl
  | cons b t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopB f (triples t) (b :: pre) (Nat.lor b.2 (cutsZ pre))) true
      (f b pre (triples t) (Nat.lor (cutsZ pre) (cutsZ t))) = _
    rw [rec_or, hf, strip_triples, show Nat.lor b.2 (cutsZ pre) = cutsZ (b :: pre) from rfl, ih,
      ← cutsZ_reverse pre, ← cutsZ_append]
    simp [singles, List.any_map, Function.comp_def]

theorem loopA_eq (f : Z → Z → List Z → List Z3 → ℕ → Bool) (g : Z → Z → ℕ → List Z → Bool)
    (hf : ∀ a b pre t base, f a b pre t base = g a b base (pre.reverse ++ t.map Prod.fst)) (ws pre : List Z) :
    loopA f (triples ws) pre (cutsZ pre) =
      (pairs ws).any (fun p => g p.1 p.2.1 (cutsZ (pre.reverse ++ p.2.2)) (pre.reverse ++ p.2.2)) := by
  induction ws generalizing pre with
  | nil => rfl
  | cons a t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopA f (triples t) (a :: pre) (Nat.lor a.2 (cutsZ pre))) true
      (loopB (f a) (triples t) pre (cutsZ pre)) = _
    rw [rec_or, loopB_eq (f a) (g a) (hf a), show Nat.lor a.2 (cutsZ pre) = cutsZ (a :: pre) from rfl, ih]
    simp [pairs, List.any_map, List.any_append, Function.comp_def]

theorem tryR_eq (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) :
    tryR P M extra next base a b pre t w = tryZ P M extra next base a b (pre.reverse ++ t.map Prod.fst) w := by
  unfold tryR tryZ
  simp only [mkR_eq]

theorem dispR_eq (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispR P M F extra next a b base pre t = dispB P M F extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispR dispB
  simp only [st_eq, tryR_eq]

theorem dispH_eq (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispH P M F extra next a b base pre t = dispB P M F extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispH
  cases Nat.ble 2 extra with
  | false => exact dispR_eq P M F extra next a b base pre t
  | true => exact mkR_eq pre t _

theorem tryZ_zero (P M : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) :
    tryZ P M 0 next base a b r w = (Nat.beq (Nat.lor (sepN P w) base) M && next 0 ((w, sepN P w) :: r)) := by
  unfold tryZ
  simp only [st_eq, bor_eq, band_eq, bnot_eq]
  simp [show Nat.ble 2 0 = false from rfl]

theorem disp0_eq (P M F : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) :
    disp0 P M F (next 0) a b pre t base = dispB P M F 0 next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold disp0 dispB try0c try0e try0d
  simp only [st_eq, rec_or, rec_and, bor_eq, mkR_eq, tryZ_zero]

theorem optimizedZ_succ (P M F G k extra : ℕ) (zs : List Z) :
    optimizedZ P M F G (k + 1) extra zs =
      (isGoalZ G M zs || (pairs zs).any (fun p => dispZ P M F extra (optimizedZ P M F G k) p.1 p.2.1 p.2.2)) := by
  show Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra (optimizedZ P M F G k)))
        (sufK zs (fastK P M F (optimizedZ P M F G k 0))) (Nat.beq extra 0))
      true (isGoalZ G M zs) = _
  rw [rec_or]
  congr 1
  cases he : Nat.beq extra 0 with
  | true =>
    have e0 : extra = 0 := Nat.eq_of_beq_eq_true he
    subst e0
    show sufK zs (fastK P M F (optimizedZ P M F G k 0)) = _
    rw [sufK_eq]
    have h := loopA_eq (disp0 P M F (optimizedZ P M F G k 0))
      (fun a b base r => dispB P M F 0 (optimizedZ P M F G k) base a b r)
      (fun a b pre t base => disp0_eq P M F _ a b pre t base) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (disp0 P M F (optimizedZ P M F G k 0)) (triples zs) [] 0 = _
    rw [h]
    simp [dispZ, st_eq]
  | false =>
    show sufK zs (genK P M F extra (optimizedZ P M F G k)) = _
    rw [sufK_eq]
    have h := loopA_eq (dispHf P M F extra (optimizedZ P M F G k))
      (fun a b base r => dispB P M F extra (optimizedZ P M F G k) base a b r)
      (fun a b pre t base => dispH_eq P M F extra _ a b base pre t) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (dispHf P M F extra (optimizedZ P M F G k)) (triples zs) [] 0 = _
    rw [h]
    simp [dispZ, st_eq]

theorem singles_map {α β : Type} (g : α → β) (l : List α) :
    singles (l.map g) = (singles l).map (fun p => (g p.1, p.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [singles, ih, Function.comp_def]

theorem pairs_map {α β : Type} (g : α → β) (l : List α) :
    pairs (l.map g) = (pairs l).map (fun p => (g p.1, g p.2.1, p.2.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [pairs, ih, singles_map, Function.comp_def]

theorem sepN_enc (w : W) : sepN (2 ^ 128) w.toNat = (sep w).toNat := by
  show ((w.toNat >>> 128) ^^^ w.toNat) % 2 ^ 128 = _
  rw [Nat.xor_mod_two_pow]
  simp [sep]

theorem cutsZ_enc (ws : List W) : cutsZ (ws.map enc) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    show Nat.lor (sep w).toNat (cutsZ (t.map enc)) = _
    rw [ih]; simp [cuts]

theorem beq_full (x : BitVec 128) : Nat.beq x.toNat (2 ^ 128 - 1) = (x == -1) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem beq_word (x y : W) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem isGoalZ_enc (ws : List W) :
    isGoalZ goal.toNat (~~~goal).toNat (ws.map enc) = (ws == [goal] || ws == [~~~goal]) := by
  cases ws with
  | nil => rfl
  | cons w t =>
    cases t with
    | nil =>
      show bor (Nat.beq w.toNat goal.toNat) (Nat.beq w.toNat (~~~goal).toNat) = _
      rw [bor_eq, beq_word, beq_word]; simp
    | cons u t => simp [isGoalZ]

theorem tryZ_enc (extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b w : W) (r : List W) :
    tryZ (2 ^ 128) (2 ^ 128 - 1) extra nextN (cuts r).toNat (enc a) (enc b) (r.map enc) w.toNat =
      (((sep w ||| cuts r == -1) && next extra (w :: r)) ||
      ((extra != 0) && (((sep w ||| cuts r ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                         ((sep w ||| cuts r ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
      ((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))) := by
  have e1 : ((w.toNat, (sep w).toNat) :: r.map enc) = (w :: r).map enc := rfl
  have e2 : ((w.toNat, (sep w).toNat) :: enc a :: r.map enc) = (w :: a :: r).map enc := rfl
  have e3 : ((w.toNat, (sep w).toNat) :: enc b :: r.map enc) = (w :: b :: r).map enc := rfl
  have e4 : ((w.toNat, (sep w).toNat) :: enc a :: enc b :: r.map enc) = (w :: a :: b :: r).map enc := rfl
  have o1 : Nat.lor (sep w).toNat (cuts r).toNat = (sep w ||| cuts r).toNat := by simp
  have o2 : Nat.lor (sep w ||| cuts r).toNat (enc a).2 = (sep w ||| cuts r ||| sep a).toNat := by simp [enc]
  have o3 : Nat.lor (sep w ||| cuts r).toNat (enc b).2 = (sep w ||| cuts r ||| sep b).toNat := by simp [enc]
  have o4 : Nat.lor (sep w ||| cuts r ||| sep a).toNat (enc b).2 = (sep w ||| cuts r ||| sep a ||| sep b).toNat := by simp [enc]
  unfold tryZ
  simp only [st_eq, bor_eq, band_eq, bnot_eq]
  rw [sepN_enc, o1, o2, o3, o4, e1, e2, e3, e4, hn, hn, hn, hn, beq_full, beq_full, beq_full, beq_full]
  have hb : ∀ m : ℕ, Nat.beq (m + 1) 0 = false := fun _ => rfl
  have hl1 : Nat.ble 2 1 = false := rfl
  have hl2 : ∀ m : ℕ, Nat.ble 2 (m + 1 + 1) = true := fun m => by simp [Nat.ble_eq]
  cases extra with
  | zero => simp
  | succ m => cases m <;> simp [hb, hl1, hl2, Bool.or_assoc]

theorem dispZ_enc (extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b : W) (r : List W) :
    dispZ (2 ^ 128) (2 ^ 128 - 1) (2 ^ 256 - 1) extra nextN (enc a) (enc b) (r.map enc) = dispatch extra next a b r := by
  have a1 : Nat.land (enc a).1 (enc b).1 = (a &&& b).toNat := by simp [enc]
  have a2 : Nat.lor (enc a).1 (enc b).1 = (a ||| b).toNat := by simp [enc]
  have a3 : Nat.land (enc a).1 (Nat.sub (2 ^ 256 - 1) (enc b).1) = (a &&& ~~~b).toNat := by simp [enc]
  have a4 : Nat.land (enc b).1 (Nat.sub (2 ^ 256 - 1) (enc a).1) = (b &&& ~~~a).toNat := by simp [enc]
  unfold dispZ dispB
  simp only [st_eq, bor_eq]
  rw [cutsZ_enc, a1, a2, a3, a4, tryZ_enc extra nextN next hn, tryZ_enc extra nextN next hn,
    tryZ_enc extra nextN next hn, tryZ_enc extra nextN next hn]
  simp [dispatch, ops, Bool.or_assoc, BitVec.or_comm]

theorem optimizedZ_enc (k : ℕ) : ∀ (extra : ℕ) (ws : List W),
    optimizedZ (2 ^ 128) (2 ^ 128 - 1) (2 ^ 256 - 1) goal.toNat k extra (ws.map enc) = optimized k extra ws := by
  have gm : (2 ^ 128 - 1 : ℕ) = (~~~goal).toNat := by decide +kernel
  induction k with
  | zero =>
    intro extra ws
    show isGoalZ goal.toNat (2 ^ 128 - 1) (ws.map enc) = _
    rw [gm, isGoalZ_enc]; simp [optimized]
  | succ k ih =>
    intro extra ws
    rw [optimizedZ_succ, gm, isGoalZ_enc, pairs_map, List.any_map, ← gm]
    simp only [optimized]
    congr 1
    apply congrArg (fun f => List.any (pairs ws) f)
    funext p
    obtain ⟨a, b, r⟩ := p
    simpa using dispZ_enc extra _ _ ih a b r

theorem zipK_eq (P : ℕ) (ws : List ℕ) (k : List Z → Bool) :
    zipK P ws k = k (ws.map fun w => (w, sepN P w)) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w t ih =>
    show st w (fun w' => st (sepN P w') fun s => zipK P t (fun r => k ((w', s) :: r))) = _
    rw [st_eq, st_eq, ih]; rfl

theorem searchZ_enc (n : ℕ) (inputs : List W) : searchZ n (inputs.map BitVec.toNat) = search n inputs := by
  have gm : (Nat.mul (Nat.sub (Nat.pow 2 128) 1) (Nat.pow 2 128)) = goal.toNat := by decide +kernel
  have hz : ((inputs.map BitVec.toNat).map fun w => (w, sepN (2 ^ 128) w)) = inputs.map enc := by
    rw [List.map_map]; apply List.map_congr_left; intro w _
    show (w.toNat, sepN (2 ^ 128) w.toNat) = enc w
    rw [sepN_enc]; rfl
  unfold searchZ search
  simp only [st_eq]
  rw [zipK_eq, gm]
  show ((List.map (fun w => (w, sepN (2 ^ 128) w)) (List.map BitVec.toNat inputs)).sublists.any _) = _
  rw [hz, List.sublists_map, List.any_map]
  apply congrArg (fun f => List.any inputs.sublists f)
  funext s
  simp only [Function.comp, forceL_eq, List.length_map, cutsZ_enc]
  rw [show Nat.sub (Nat.pow 2 128) 1 = 2 ^ 128 - 1 from rfl, show Nat.sub (Nat.pow 2 256) 1 = 2 ^ 256 - 1 from rfl,
    show Nat.pow 2 128 = 2 ^ 128 from rfl, beq_full, optimizedZ_enc, Bool.and_assoc]

theorem search_of_fast (n : ℕ) (inputs : List W) (h : searchZ n (inputs.map BitVec.toNat) = false) :
    search n inputs = false := by
  rw [← searchZ_enc]; exact h

def cP : ℕ := Nat.pow 2 128
def cM : ℕ := Nat.sub cP 1
def cF : ℕ := Nat.sub (Nat.pow 2 256) 1
def cG : ℕ := Nat.mul cM cP

def eqL (x y : List Z) : Bool :=
  List.rec (motive := fun _ => List Z → Bool)
    (fun y => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) y)
    (fun a _ ih y => List.rec (motive := fun _ => Bool) false
      (fun b t _ => band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (ih t))) y) x y
def lookup (e : ℕ) (zs : List Z) (memo : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (band (Nat.beq m.1 e) (eqL m.2 zs)) ih) memo
def optimizedM (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalZ G M zs)
    (fun j ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra ih)) (sufK zs (fastK P M F (ih 0)))
          (Nat.beq extra 0))
        true (isGoalZ G M zs))
      false (band (Nat.beq j cut) (lookup extra zs memo))) k
def zipMemo (P : ℕ) (mw : List (ℕ × List ℕ)) : (List (ℕ × List Z) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (ℕ × List Z) → Bool) → Bool) (fun k => k [])
    (fun m _ ih k => st m.1 fun e => zipK P m.2 fun zs => ih (fun r => k ((e, zs) :: r))) mw
def anyRec (f : ℕ × List Z → Bool) (l : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (f m) ih) l
def runG (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ)) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipMemo P group fun grp =>
      anyRec (fun m => optimizedM P M F G memo cut k m.1 m.2) grp
def runS (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedM P M F G memo cut n e s)
def zl (ws : List ℕ) : List Z := ws.map fun w => (w, sepN cP w)
def Dead (k e : ℕ) (ws : List ℕ) : Prop := optimizedZ cP cM cF cG k e (zl ws) = false

theorem eqL_eq : ∀ (x y : List Z), eqL x y = true → x = y := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons b t => exact absurd (show false = true from h) (by decide)
  | cons a s ih =>
    intro y h
    cases y with
    | nil => exact absurd (show false = true from h) (by decide)
    | cons b t =>
      have h' : band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (eqL s t)) = true := h
      rw [band_eq, band_eq] at h'
      simp only [Bool.and_eq_true] at h'
      obtain ⟨h1, h2, h3⟩ := h'
      rw [ih t h3, Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)]

theorem lookup_mem (e : ℕ) (zs : List Z) : ∀ memo : List (ℕ × List Z), lookup e zs memo = true → (e, zs) ∈ memo := by
  intro memo
  induction memo with
  | nil => intro h; exact absurd (show false = true from h) (by decide)
  | cons m t ih =>
    intro h
    have h' : bor (band (Nat.beq m.1 e) (eqL m.2 zs)) (lookup e zs t) = true := h
    rw [bor_eq, band_eq] at h'
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with ⟨h1, h2⟩ | h3
    · have hme : m = (e, zs) := Prod.ext (Nat.eq_of_beq_eq_true h1) (eqL_eq _ _ h2)
      rw [hme]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h3)

theorem optimizedM_eq (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut : ℕ)
    (hm : ∀ m ∈ memo, optimizedZ P M F G (cut + 1) m.1 m.2 = false) :
    ∀ (k e : ℕ) (zs : List Z), optimizedM P M F G memo cut k e zs = optimizedZ P M F G k e zs := by
  intro k
  induction k with
  | zero => intro e zs; rfl
  | succ j ih =>
    intro e zs
    have hfun : optimizedM P M F G memo cut j = optimizedZ P M F G j := funext fun e => funext fun zs => ih e zs
    show Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F e (optimizedM P M F G memo cut j)))
            (sufK zs (fastK P M F (optimizedM P M F G memo cut j 0))) (Nat.beq e 0))
          true (isGoalZ G M zs))
        false (band (Nat.beq j cut) (lookup e zs memo)) = optimizedZ P M F G (j + 1) e zs
    rw [hfun]
    cases hc : band (Nat.beq j cut) (lookup e zs memo) with
    | false => rfl
    | true =>
      rw [band_eq] at hc
      simp only [Bool.and_eq_true] at hc
      have hj := Nat.eq_of_beq_eq_true hc.1
      have hd := hm _ (lookup_mem e zs memo hc.2)
      subst hj
      exact hd.symm

theorem zipMemo_eq (P : ℕ) (mw : List (ℕ × List ℕ)) (k : List (ℕ × List Z) → Bool) :
    zipMemo P mw k = k (mw.map fun m => (m.1, m.2.map fun w => (w, sepN P w))) := by
  induction mw generalizing k with
  | nil => rfl
  | cons m t ih =>
    show st m.1 (fun e => zipK P m.2 fun zs => zipMemo P t (fun r => k ((e, zs) :: r))) = _
    rw [st_eq, zipK_eq, ih]; rfl

theorem anyRec_false (f : ℕ × List Z → Bool) : ∀ l : List (ℕ × List Z), anyRec f l = false → ∀ m ∈ l, f m = false := by
  intro l
  induction l with
  | nil => intro _ m hm; cases hm
  | cons a t ih =>
    intro h m hm
    have h' : bor (f a) (anyRec f t) = false := h
    rw [bor_eq] at h'
    simp only [Bool.or_eq_false_iff] at h'
    rcases List.mem_cons.mp hm with rfl | ht
    · exact h'.1
    · exact ih h'.2 m ht

theorem memo_dead (mw : List (ℕ × List ℕ)) (k : ℕ) (hm : ∀ m ∈ mw, Dead k m.1 m.2) :
    ∀ x ∈ (mw.map fun m => (m.1, m.2.map fun w => (w, sepN cP w))), optimizedZ cP cM cF cG k x.1 x.2 = false := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hm y hy

theorem dead_group (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ))
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runG mw cut k group = false) : ∀ m ∈ group, Dead k m.1 m.2 := by
  unfold runG at h
  simp only [st_eq, zipMemo_eq] at h
  intro m hmem
  have hd := anyRec_false _ _ h (m.1, m.2.map fun w => (w, sepN cP w)) (List.mem_map.mpr ⟨m, hmem, rfl⟩)
  rw [optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at hd
  exact hd

theorem searchZ_c (n : ℕ) (inputs : List ℕ) : searchZ n inputs = ((zl inputs).sublists.any fun s =>
    decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) cM && optimizedZ cP cM cF cG n (n + 1 - s.length) s)) := by
  unfold searchZ
  simp only [st_eq, zipK_eq, forceL_eq]
  rfl

theorem search_of_run (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ)
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runS mw cut n inputs = false) : searchZ n inputs = false := by
  rw [searchZ_c]
  unfold runS at h
  simp only [st_eq, zipMemo_eq, zipK_eq, forceL_eq, optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at h
  exact h

theorem all_nil {p : ℕ × List ℕ → Prop} : ∀ m ∈ ([] : List (ℕ × List ℕ)), p m := by
  intro m hm; cases hm

theorem all_append {p : ℕ × List ℕ → Prop} {l1 l2 : List (ℕ × List ℕ)} (h1 : ∀ m ∈ l1, p m) (h2 : ∀ m ∈ l2, p m) :
    ∀ m ∈ l1 ++ l2, p m := by
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact h1 m h
  · exact h2 m h

def tbl : ℕ := 219628877600575436

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit tbl (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 9 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    9 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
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
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 9 inputs nd (lift low run)))

def rows : List W := [
  (0xa20710b547c72456#64 ++ 0xeccc4e5e525b3b6c#64 ++ 0xe993d961d069a139#64 ++ 0x5ccc061e565b3b6c#64 : BitVec 256),
  (0xa054045d20da4411#64 ++ 0x5f0dad863602240#64 ++ 0x1bffbe3b5d73deef#64 ++ 0xd0f5f8faeb6d6e75#64 : BitVec 256),
  (0xfc7da7777567e85b#64 ++ 0x7a50e5e87cfc3df0#64 ++ 0x2abe852800039ec6#64 ++ 0x8000e0e07c7c3c70#64 : BitVec 256),
  (0x702d822f219a0411#64 ++ 0x7fa0ff107f803f80#64 ++ 0xed1c4dd6b78fa59d#64 ++ 0xaf0aff057f92bf8a#64 : BitVec 256),
  (0x90d236d8a67e5b31#64 ++ 0x1fff90807fffc000#64 ++ 0x734c27eb1cab81a8#64 ++ 0x5fff00007fffd000#64 : BitVec 256),
  (0xac7d2ffdaadb6ffd#64 ++ 0x9ffffffff3602240#64 ++ 0x5421328542646654#64 ++ 0x7fffffff80000000#64 : BitVec 256)]

def rowsN : List ℕ := [
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa20710b547c72456 64) 0xeccc4e5e525b3b6c) 64) 0xe993d961d069a139) 64) 0x5ccc061e565b3b6c,
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa054045d20da4411 64) 0x5f0dad863602240) 64) 0x1bffbe3b5d73deef) 64) 0xd0f5f8faeb6d6e75,
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfc7da7777567e85b 64) 0x7a50e5e87cfc3df0) 64) 0x2abe852800039ec6) 64) 0x8000e0e07c7c3c70,
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x702d822f219a0411 64) 0x7fa0ff107f803f80) 64) 0xed1c4dd6b78fa59d) 64) 0xaf0aff057f92bf8a,
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x90d236d8a67e5b31 64) 0x1fff90807fffc000) 64) 0x734c27eb1cab81a8) 64) 0x5fff00007fffd000,
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xac7d2ffdaadb6ffd 64) 0x9ffffffff3602240) 64) 0x5421328542646654) 64) 0x7fffffff80000000]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rows_nat : rows.map BitVec.toNat = rowsN := by decide +kernel

def wireWords : Array ℕ := #[0,
  0xa004001500c2041004c04a5842402240099398215061802950c4001a42492a64,
  0xa20710b547c72456eccc4e5e525b3b6ce993d961d069a1395ccc061e565b3b6c,
  0xa054045d20da441105f0dad8636022401bffbe3b5d73deefd0f5f8faeb6d6e75,
  0xfc7da7777567e85b7a50e5e87cfc3df02abe852800039ec68000e0e07c7c3c70,
  0x702d822f219a04117fa0ff107f803f80ed1c4dd6b78fa59daf0aff057f92bf8a,
  0x90d236d8a67e5b311fff90807fffc000734c27eb1cab81a85fff00007fffd000,
  0xac7d2ffdaadb6ffd9ffffffff360224054213285426466547fffffff80000000,
  0xa25714fd67df6457edfcdede737b3b6cfbffff7bdd7bffffdcfdfefeff7f7f7d,
  0x20310a047052046e80c0406101b192ce0004140800821100c08060414121108,
  0x500448201840010130908021200000126c261a0d125ec68031f8e0a9244411,
  0xa005003545472052684044485058396028928120000180000000000054583860,
  0xfe7fb7f777e7ec5ffedceffe7eff3ffcebbfdd69d06bbfffdccce6fe7e7f3f7c,
  0x202108002800404848c0a160203020cc1015841d06821395ccc061e0203030c,
  0x5c78a7423020c8091210a1a02ca40490022c040800021ec68000e0e028240410,
  0x20050025018204106c804e1052003b00e91049409009a1190c08060456123b08,
  0xf22f92bf67df2457ffecff5e7fdb3feced9fddf7f7efa5bdffceff1f7fdbbfee,
  0x8202109046452046804c004e005b006c008390214060002050c4001a00490064,
  0x5028820a201800011320b1002d800480040c049627860484a302f90129808482,
  0x80021090064600100ccc0000525b000061000161102981285ccc0000565b1000,
  0xb2d736fde7ff7f77ffffdede7ffffb6cfbdfffebdceba1b95fff061e7ffffb6c,
  0x2205002541812446e0004e5e00003b6c8893d800c04020110000061e00002b6c,
  0x10d02648a0385b21133390802da4c000124c268a0c8200800333000029a4c000,
  0xa00500b502c324548ccc4e5e5240224040011001406020105ccc061e00000000,
  0xae7f3ffdefdf6ffffffffffff37b3b6cfdb3fbe5d26de77d7fffffffd65b3b6c,
  0x20210004504000260000000001b192ca992c9609009812900000000565b3b6c,
  0xc782f48a8184ba91333b1a1a120000014202284020446442333f9e180000000,
  0xa0540455204240110050c0c8606020400abe842800039ec68000e0e0686c2c70,
  0xfc7da77f75ffec5b7ff0fff87ffc3ff03bffbf3b5d73deefd0f5f8faff7d7e75,
  0x80098040005a01a100300020011413a135d70402950f5181a83014205,
  0x5c29a3225525a84a7a0025201c9c1db020000100000000000000000014101000,
  0x2004000d209a041105a0da1063002200091c0c121503848d8000f8006b002e00,
  0xf07d867f21da44117ff0ffd87fe03fc0ffffffffffffffffffffffffffffffff,
  0x8050045000404000005000c80060004012e3b22948705a6250f500fa806d4075,
  0x50298222010000007a0025001c801d80e40041c4a28c21102f0a07051492918a,
  0x80500458205a401105f0908063600000134c262b1c2380a850f500006b6d4000,
  0xb0d636dda6fe5f311fffdad87fffe2407bffbffb5dfbdfefdffff8fafffffe75,
  0x200400050080040000004a580000224008b3981041505e478000f8fa80002e75,
  0x1082328086241b201a0f00001c9fc000600001c0008801000f0a000014929000,
  0xa054045d20da441105f0dad863602240102132014060464450f5f8fa80000000,
  0xac7d2ffdaadb6ffd9ffffffff36022405fffbebf5f77feffffffffffeb6d6e75,
  0xbde8c3a1d1398ab800000006b6d6e75,
  0xc292ba08a012bec9a0f25279000000044000084020420102f0a070500000000,
  0x702d8227210200117a00e5007c803d80281c0500000384848000e0007c103c00,
  0xfc7da77f75ffec5b7ff0fff87ffc3ff0efbecdfeb78fbfdfaf0affe57ffebffa,
  0x8c5025505465e84a005000e8007c007002a2802800001a42000000e0006c0070,
  0x80098040005a01a1003000200c50048d6b78c21192f0a1f050382838a,
  0x90502650246648111a5080807cfc0000220c052800038080000000007c7c1000,
  0xfcffb7fff77ffb7b7ffff5e87ffffdf07bfea7eb1cab9feedfffe0e07ffffc70,
  0x6c2d81275101a04a6000656800003df008b2800000001e468000e0e000002c70,
  0x8210888218132005af10000303c000514022c31ca801285fff00000383c000,
  0xac7d2775204368591a50e5e87060204000200000000006440000e0e000000000,
  0xfc7dafffffffeffffffffffffffc3ff07ebfb7ad4267fed6fffffffffc7c3c70,
  0x5000800255248002600000000c9c1db02a9e852800039882800000007c7c3c70,
  0x8888a9807a485af1a178300020054013285426460107fff1f1f80000000,
  0x10000208201a00111fa090007f800000610c05c2148b81880f0a00007f929000,
  0xf0ffb6ffa7fe5f317fffff907fffff80ff5c6fffbfafa5bdffffff057fffff8a,
  0x602d80270180040060006f1000003f808c104814a3042415a000ff0500002f8a,
  0x80d234d086645b20005f0080007fc000124022290820002050f50000006d4000,
  0x202d022d209a04111fa0ff107300220044000084020424142f0aff0500000000,
  0xfc7dafffabdb6ffdffffffffffe03fc0fd3d7fd7f7efe7ddffffffffff92bf8a,
  0x5000800201000000600000000c801d80a91c4d52b58b8189800000007f92bf8a,
  0x8c502dd08a416bec805f00ef80600040102132014060424050f500fa80000000,
  0x805026d8a25a4b311fff90807360000050002281002000005fff000000000000,
  0xbcff3ffdaeff7ffd9fffffffffffe240776d37ef5eefe7fc7fffffffffffd000,
  0x1082100004241000000000000c9fc000234c056a1c8b81a8000000007fffd000,
  0x2c2d0925088124cc80006f7f8000224004211004424466542000ffff80000000,
  0x0,
  0xa004001500420010004040484040204008928020000180000000000040482860,
  0xfc7da77775e7ec5b7ed0eff87efc3ff02bbf9d2950639eefd0c4e0fa7e7d3e74,
  0x80040004800a1002000200010118015060002950c4001a02010204,
  0x5c79a7627525e84b7a10a5a03cbc1db0222c050800021ec68000e0e03c341410,
  0x200400050082041004804a104200220009100800100180090000000042002a00,
  0xf02d823f21da04117fe0ff587fc03fc0ed9fddf7f7efa5bdffceff1f7fdbbfee,
  0x80000010004000000040004800400040008390214060002050c4001a00490064,
  0x5029822a211800017b20b5003d801d80e40c45d6a78e2594af0aff053d92958a,
  0x800000100042001004c0000042400000010000211021802850c4000042490000,
  0xb0d636dda6fe5f311fffdad87fffe2407bdfbfeb5ceb81a95fff001a7ffffa64,
  0x200400050080040000004a580000224008939800404000010000001a00002a64,
  0x10d236c8a63c5b211b3f90803dbfc000724c27ca0c8a01800f3b00003db6d000,
  0xa004001500c2041004c04a5842402240000110014060000050c4001a00000000,
  0xac7d2ffdaadb6ffd9ffffffff36022405db3baa55265e67d7fffffffc2492a64,
  0x9928820100180290000000042492a64,
  0xc792fe8aa196bed9b3fb5a7b120000054202284020466542f3bffe580000000,
  0xa0550475654760536850c4c8707839602abe852800039ec68000e0e07c7c3c70,
  0xfe7fb7ff77ffec5ffffcfffe7fff3ffcfbffff7bdd7bffffdcfdfefeff7f7f7d,
  0x20210880298040485ac1a160303020cd1417a53dd7861395cfd1e1e8303430d,
  0x5c28a30210208808120021200c84049000000000000000000000000000000000,
  0x2005002d219a04116da0de1073003b00e91c4d52950ba59d8c08fe047f123f08,
  0xf27f96ff67df6457fffcffde7ffb3fecffffffffffffffffffffffffffffffff,
  0x825214d046456046805c00ce007b006c12e3b22948705a6250f500fa806d4075,
  0x5028820200000000120021000c80048004000084228400002302010100808082,
  0x805214d8265e40110dfc9080737b0000734c276b1c2b81a85cfd00007f7f5000,
  0xb2d736fde7ff7f77ffffdede7ffffb6cfbfffffbddfbffffdffffefeffffff7d,
  0x2205002541812446e0004e5e00003b6c88b3d810c1507e578000fefe80002f7d,
  0x1080220080201b20120300000c84c00000000080008000000302000000808000,
  0xa05504fd22db64558dfcdede7360224050213201406066545cfdfefe80000000,
  0xae7f3ffdefdf6ffffffffffff37b3b6cffffffffdf7fffffffffffffff7f7f7d,
  0x20210004504000260000000001b192cabdecd7a9d1b99ab800000007f7f7f7d,
  0xc282b0088000ba8120321218000000004000084020400002302010100000000,
  0x1002045052042680004001018192020000100000000000000000014101000,
  0xfe7fb7f77767e85ffa5ce5ee7cff3dfceabec568800bbfd68c08e6e47c7e3d78,
  0x202108002000004800c00060003000cc0004040800821100c08060400020108,
  0xfc7ca7573062c8191250e1e86ce424d00abe842800039ec68000e0e0686c2c70,
  0x10020010000006800040010001900e0004140800821100c08060414121108,
  0x722f92af679f2457ffacff167f9b3faced1c4dd6b78fa59daf0aff057f92bf8a,
  0x202108046052046800c0006001b002c00000000000000000000000000000000,
  0x702c820f209a041117a0fb106f8026800d1c0c963787848da302f9016b80ae82,
  0x2108006040000080c0000101b000060000140000801000c08000014121000,
  0x92d336f8e77f7b77ffff94867fffd92cf34c67eb9caba1b85fff06047fffd108,
  0x201002041012046e00004060000192c80004000800020100000060400000108,
  0x90d02658a07a5b3117f390806fe4c000134c26ab1ca380a853f700006bedc000,
  0x100a002012044880c04061000000040000000000020100c08060400000000,
  0xae7f3ffdefdf6ffffffffffff37b3b6cf42173c5c26c67547fffffff94121108,
  0x20210004504000260000000001b192ca0004140800801000000000014121108,
  0xac7c2f5da8da4fb917f3fbf9e3602240142132854264464473f7f9fb80000000,
  0x500440200040010010808020200000022c040800021ec68000e0e028240410,
  0xfc7da77f757fe85b7b70f5e87dfc3df03afea73a0d13dec68031f8e0fd7c7c71,
  0x8001800000120100001000000104022120d1040000031180081004001,
  0xfc2da3375567a85a7a4065685cdc3df028928120000180000000000054583860,
  0x8201800010120900021000000000c0412050204848000f80029000400,
  0x707d866f219a44117fb0ff907fa03f80ff7c6fdebf9fffdfaf3bffe5ffb6ff9b,
  0x5004400000400000100080002000001260220808105a42003100e080244011,
  0x702d8227018204107e806f105e803f80ed1049c4b28da1192f0a07055692bb8a,
  0x500448201840010130908021200000124c260a0c0200800031000029244000,
  0x90d236d8a67e5b311fff90807fffc000736c27fb1dbbdfeedffff8e0ffffd411,
  0x20001001105e468000f8e080000411,
  0x9082329086661b301ecf00005edfc000610001e110a981285fce000056db9000,
  0x50044820184001013090802120000010202200000046440031f8e080000000,
  0xac7d2ffdaadb6ffd9ffffffff3602240566d369f4f767ed6ffffffffa9244411,
  0x24c041a0d1218828000000029244411,
  0xac2d2bb58ac32ffc9ecf6f7fd240224044011085426420107fce071f00000000,
  0xa055047d65df64536df0ded873783b603bffbf3b5d73deefd0f5f8faff7d7e75,
  0x5004482098440105b09a9023200200136d3e1b5d725eefd0f5f8faab254615,
  0x2005002501020010680044005000390028100100000180000000000054103800,
  0xf02d823f65df24537fe0ff587fd83fe0ed9ecdf6b78fa59daf0aff057fdabfea,
  0x8000001044452042004000480058006000828020000000000000000000480060,
  0x5028820a2098040117a0bb102f800680c50c4cd6b78e259daf0aff052b82878a,
  0x8000001004460010084000005058000020000120000180000000000054581000,
  0xb0d736fde77f7b737fffd4c87ffff9607bdea7eb1cab81a85fff00007ffff860,
  0x2005002541012042600044480000396008928000000000000000000000002860,
  0x10d236c8a2385b2117bf90802fa7c000534c26cb1caa01a85fff00002ba7c000,
  0xa005003500432050084044485040204000000000000000000000000000000000,
  0xac7d2ffdefdf6ffffffffffff3783b607cb3b3a54265e6547fffffffd4583860,
  0x45040002600000000018192028928120000180000000000054583860,
  0xc782fc8aa984fad97bfbbb7a320020054213285426466547fffffff80000000,
  0xa054045520c2441104d0cad8626022400bbf9c2950639eefd0c4e0fa6a6d2e74,
  0x5e2bb3a25725a84efa0c25261c9f1dbce0004140800821100c08060414121108,
  0x702d8227218204117e80ef107e803f80e91c4d40900ba59d8c08e6047e123f08,
  0xfe7fb7ff77ffec5ffffcfffe7fff3ffcefbfddfff7efbfffffceffff7fffbffe,
  0x8e5235d05665e84e805c00ee007f007c02a3902940601a6250c400fa006d0074,
  0x800180000012010000100000004000096278400002302190101808082,
  0x905236d0266648111edc80807eff0000630c0569102b81a85ccc00007e7f1000,
  0xfeffb7fff7ffff7ffffffffe7ffffffcfbffffebdcebbfffdfffe6fe7fffff7c,
  0x6e2d81275181a44ee0006f7e00003ffc88b3d800c0403e578000e6fe00002f7c,
  0x80000880181320012310000100c000104022820c800000033300000180c000,
  0xac7d27f522c36c5d9edceffe7260224040211001406026545ccce6fe00000000,
  0xfe7fbfffffffefffffffffffffff3ffcffbfffedd26ffffffffffffffe7f3f7c,
  0x5202900255248002600000000c9f1dbcab9ecd68900b99ab800000007e7f3f7c,
  0x808881803a0012310018100000014002284020440002333190180000000,
  0xa25614dd22da441585fcdade6363224cdbfffe7bdd7bffffdcfdfefeeb6f6f7d,
  0xa054045d205a40110170d0c8616020401afea63a0d13dec68031f8e0e96c6c71,
  0x80040004800a1002000200c1004840900821190c08060402020308,
  0x722f92af239a0415ffacff167f833f8ced1d5dd7f7efa5bdffceff1f7f93bf8e,
  0x202108002000004800c00060003000c000110014060002050c4001a00010004,
  0x702d822f211a00117b20f5007d803d802c1c059627878484a302f9017d90bc82,
  0x2108002000000048c00000203000041000041102801285ccc000002030000,
  0x92d236d8a6fe5f359fff9a967fffc20cf34d7febdceba1b95fff061e7fffd30c,
  0x20000000080040480000a160000020c80015800c04020110000061e0000030c,
  0x90d02658a47e5b311b7390807dfcc000324c27aa0c838080033300007dfcd000,
  0x8002800404848c0a160200020040011001406020105ccc061e00000000,
  0xae7f3ffdaadb6ffd9ffffffff363224cd5217ac5d26c677d7fffffff8203030c,
  0x202100000000000000000000003000c8100484090080129000000000203030c,
  0xac7d2f7da85b6bf91b73f5e9f160204014202284020446442333f9e180000000,
  0xfc7ca75f30facc1917f0fbf86fe426d01bffbe3b5d73deefd0f5f8faeb6d6e75,
  0xa004001d00da041005e05a584340224019d3ba335d71c02950f5181ac3496a65,
  0x50288202200000011200a1002c800480000c0400000204848000e00028000400,
  0x7c7da76f31bacc197fb0ffb07fa43f90ef3c4ddeb78fbfdfaf0affe57fb6bf9a,
  0xc5025401020c808001000a0002400100220000800001a42000000e000240010,
  0x2005002d019a04106da05e1053003b00ed1049d6b78da1192f0a1f055792bb8a,
  0x1050264020204801121080802ca40000020c0408000200800000000028240000,
  0xdcfab7dab67edb391fffb1a07fffc490736c27eb1cab9feedfffe0e07fffd410,
  0x4c2881021000800800002120000004900020000000001e468000e0e000000410,
  0x80821098865e13300def1000535bc000714023e31ca981285fff000057dbd000,
  0xc782740200048091210a1a02020000000200000000006440000e0e000000000,
  0xfc7dafffbafbeffd9fffffffffe426d0562d368d42667ed6ffffffffa8240410,
  0x5000800210208000000000000c840490020c0408000218828000000028240410,
  0xa00508bd8adb27f48def5e5fd340224054013285426460107fff1f1f80000000,
  0xa055047d21da44116df0ded873603b40fbffff7bdd7bffffdcfdfefeff7f7f7d,
  0x8050045820584001017090c82160004012efb63b4d725ee6d0f5f8faa96d4475,
  0xfc7da77775e7ec5b7ed0eff87efc3ff0ebbecd68900bbfdf8c08e6e47e7e3f78,
  0xdc78a7527465e84b1250a1e82cfc04f002ae842800021ec68000e0e0286c0470,
  0x200100c8000005200000061000140100981080c08000056121000,
  0xb0d736fda7fe5f317fffde907ffffb00fb5c6feb9caba1b95fff06047ffffb08,
  0x200500250180040060004e1000003b0088104800800020110000060400002b08,
  0x90d236d8a67c5b21137f90802dffc000124c26ab0ca200a053f7000029edc000,
  0x20050025008204100c804e105200220040000000000020100c08060400000000,
  0xac7d2ffdabdb6ffdfffffffff3603b40fd317bc5d26de75d7fffffffd6123b08,
  0x10000006000000000001900a9104940900981090000000056123b08,
  0x8c782fd8aa596bed937fb1efa1600040142132854264464473f7f9fb80000000,
  0xa004001d20da041105e0da5863402240099f9c33556384add0c4f81a6b492e64,
  0x522b92a247052046fa0c25061c9b1dace40041c4a28c21102f0a07051492918a,
  0xf02d8237654720537a40e5487cd83de0289e8520000384848000e0007c583c60,
  0x20210880298040485ac1a160303020cc50158d7f7ec21397fce1f1f0383838e,
  0x90021298265e00111fec90007fdb0000610c05e314ab81a85fce00007fdb9000,
  0xf2ffb6ffe7ff7f77ffffffde7fffffecffdfffffffefa5bdffffff1f7fffffee,
  0x622d802741812446e0006f5e00003fec8c93d814e3442415a000ff1f00002fee,
  0xd0244080205b20001300800024c00012402208080000000031000000244000,
  0xa02d02bd22db24559fecff5e7340224044011085426424147fceff1f00000000,
  0xfe7fbfffefdf6ffffffffffffffb3fecfdbffff7f7efe7fdffffffffffdbbfee,
  0x5202900245040002600000000c9b1daca99ecd72b58b81a9800000007fdbbfee,
  0xc502d4088004ba8001300a1802000001020220000004240003100e080000000,
  0xa25614dd66df645785fcdade637b226c1bffbe3b5d73deefd0f5f8faeb6d6e75,
  0x2054044d209a441105b0da90632022001b7c2e1a1d13decf8031f8e0eb246e11,
  0xfe7fb7f77767e85ffa5ce5ee7cff3dfc2abf952940639ee6d0c4e0fa7c7d3c74,
  0x7c7da7673122c8197a10e5a07ca43d902a3c050800039ec68000e0e07c343c10,
  0x8002109006440000004c0000005b0000000000210020002050c4000000490000,
  0x92d236d8e67f7b779fff90ce7fffc06c73cfb7eb5ceb81a85fff001a7fffd064,
  0x2000000400120468000004e0000006c00839000404000000000001a00000064,
  0x10d02648a03a5b311fb390807fa4c000734c27ca1c8b81880f3b00007fb6d000,
  0x8000009002412044804c004e00400040000110014060000050c4001a00000000,
  0xae7f3ffdeedf6fff9ffffffff37b226c54a3b2a5426466747fffffff80490064,
  0x20210004404000200000000001b002c00828020000000200000000000490064,
  0x2c7d2f6da89a4fb91fb3ffb1f320220054202284020466542f3bffe580000000,
  0xf07c865f20da441117f0fbd86fe026c01fffbebf7ff7deeff3f7f9fbebedeef7,
  0xa054045500c2441004d04ad8426022401bf3ba295871da6b50f500fac26d6a75,
  0xfc7da77f757fe85b7b70f5e87dfc3df02ebe85be27879ec6a302f9e17dfcbcf2,
  0xac5525755567e85a685044e8507c39702ab2812800019a42000000e0547c3870,
  0x1000020820180001132090002d800000000c0482048200800302000029808000,
  0xd0fab6daa67e5b311fffb1807fffc480774c27ff3faf85acfffff9017fffd482,
  0x402880020000000000002100000004800400001423040404a000f90100000482,
  0x80d234d086665b300cdf0080527fc00073402369182981285cfd0000567f5000,
  0x280208201800011320b1002100000004000084020404042302f90100000000,
  0xfc7dafffaadb6ffd9fffffffffe026c0542d369767e666d4ffffffffa9808482,
  0x5000800200000000000000000c800480000c0412258200808000000029808482,
  0xac552df58ac36ffc8cdf4effd260224050213201406062505cfd06fe80000000,
  0xa05614dd26de44110dfcdad8737b22407bffbf7b5d7bdfefdcfdf8faff7f7e75,
  0x2054044d209844010130dad8212022401affbe1a4d525ec78031f8faa9246e75,
  0xfc7fb7f77767e85b7edce5e87eff3df06bbe8569102b9feedccce0e07e7f3c70,
  0x7c7da7677121e84b7210e5e82ca43df00abe840800021ec68000e0e028242c70,
  0xf02f92bf27de04117fecff107fdb3f80ed1c4df7b7afa5bdffceff057fdbbf8a,
  0x702d822f219804017320ff102d803f808c1c4c96a7862495a302ff052980af8a,
  0x80000090024200100ccc00005240000040000001002000005ccc000000000000,
  0xac7f3ffdaedf6ffd9ffffffff37b2240752133e5526de77c7fffffffd65b1000,
  0x210000404000000000000001b0000210001601009812800000000565b1000,
  0x2c7d2f6da8996fed9333ffffa120224014213284424466542333ffff80000000,
  0xa054045d20da441105f0dad8636022401bdfbe2b5c6380a950f5001a6b6d6a64,
  0x128332a0c7253b66fa0f04061c9fd92ce00041c0808821100f0a060414929108,
  0xb0552675656768537a50c4c87cfc39602a9e852800038080000000007c7c3860,
  0x28210888298172485af1a160303c20cd1417ac3dce821395fff061e0383c30c,
  0x3005022d219a04117fa0de107f803b00e91c4dc2948ba1990f0a06047f92bb08,
  0x82d234d0c6657b66805f00ce007fc06c12c3b2294860002050f5001a006d4064,
  0xa05526fda2db6f759fffdede7360224050013281406020105fff061e00000000,
  0xbeff3ffdefff7ffffffffffffffffb6cffffffefdeefe7fd7ffffffffffffb6c,
  0x1282100045241002600000000c9fd92cabdecd6a9c8b81a9000000007ffffb6c,
  0xc28090008000088000021218000000004200004020446442000f9e180000000,
  0xa255047d61db6457e5f0dede63603b6c9bfffe3bdd73feffd0f5fefeeb6d6f7d,
  0x80500458205a401105f0908063600000136c263b1d33deeed0f5f8e0eb6d4411,
  0xfe7da77775e7ec5ffa50effe7cfc3ffcaabfdd28c043bed78000e6fe7c7c3f7c,
  0xdc78a7523466c8191a50a1a07cfc0490222c052800039ec68000e0e07c7c1410,
  0x722d822f619b2457ffa0ff5e7f803feced9fddd6f7cfa59daf0aff1f7f92bfee,
  0x5028820a201a00111fa0b1007f800480650c05d6378f858caf0af9017f929482,
  0x200500250081244480004e5e0000224000011000404020100000061e00000000,
  0xae7d2ffdebdb6ffffffffffff3603b6cdcb3fa85c26466557fffffff80002b6c,
  0x200000041000002600000000000192c8892c800800000010000000000002b6c,
  0x8c782fd8aa5a4bb91fffb1a1f360000054202285022446447ffff9e180000000,
  0xb0d4265da0fa5f3117f3dad86fe4e2401bffbebb5df3deefd3f7f8faebedee75,
  0xa004001500c2041004c04a584240224009b398315171de6fd0c4f8fac2492e75,
  0xfcfda77ff57ffb7b7b73f5e87dfcfdf03afea7aa0c839ec68333e0e07dfcfc70,
  0xec2d81375547a05a6840656850583df028b2812000019e468000e0e054583c70,
  0x70fda66fa1ba5f317fb3ff907fa4ff80ff5c6fdebf8fa59daf3bff057fb6ff8a,
  0x602d8027018204106c806f1052003f80ed104954b30da51dac08ff0556123f8a,
  0x502648a0184b21133390802120000010002280000000000333000000000000,
  0xbcfd2ffdaafb7ffd9fffffffffe4e240566d368f4ee666d47fffffffa9a4c000,
  0x1080000000201000000000000c84c000024c040a0c8200800000000029a4c000,
  0xac2d09b50ac324dc8ccc6f7fd240224044211005426466547cccffff80000000,
  0xa05504fd22db64558dfcdede736022405bffbe3b5d73feffdcfdfefeeb6d6e75,
  0x5004482018400101309080212000001bfeae3a1d13deef8031f8e0eb6d6e75,
  0xfc7da7f777e7ec5ffedceffe7efc3ff06abf95294063bed6dccce6fe7c7c3c70,
  0x5c78a7427524c80b7210a1a02cbc1db02abe852800039ec68000e0e07c7c3c70,
  0xf02d82bf23db2455ffecff5e7fc03fc0ed1d5dd7f7efa59dffceff1f7f92bf8a,
  0x5028820a211800017320b1002d801d80ad1c4dd6b78f858da302f9017f92bf8a,
  0xb0d736fda6ff7f759fffdede7fffe240734d37eb5ceba1b85fff061e7fffd000,
  0x10d23648a43c5b21133390802dbfc000334c27ea1c8b81a8033300007fffd000,
  0xa054045d20da441105f0dad86360224019b3ba215061c66d50f5f8fac2492a64,
  0xe2b3ba0cf052beefa0f2527901b192ce40041c4820c21102f0a070514121108,
  0xac7d27756547685b7a50e5e87078396028b28120000186440000e0e054583860,
  0x20218888a9807a485af1a178303020cd5017ac5d26c61397fff1f1f8203030c,
  0x202d022d219a04117fa0ff1073003b00ed1049c4920da51d2f0aff0556123b08,
  0x8e523dd0ce456bee805f00ef807b006c10a3b2214060426050f500fa80490064,
  0x805236d8a65e4b311fff9080737b0000710023e1102981285fff0000565b1000,
  0x2e2d0925498124cee0006f7f80003b6c8cb3d804c24466552000ffff80002b6c,
  0xa256145d65de441365f0dad8637b3b6cbbffff7bdd7bdfefd0f5f8faff7f7f7d,
  0xa054045d20da441105f0dad863602240126d361b4d725ec6d0f5f8faa9244411,
  0xfe7fb7777567e85b7a50e5e87cff3dfcabbecd68900b9fef8000e0e07e7f3f7c,
  0xfc7da7773063e8591a50e5e87ce424d0022c040800021ec68000e0e028240410,
  0x722f922f659e04137fa0ff107f9b3faced9ecdf6b78fa5bdaf0aff057fdbbfee,
  0x702d822f209a04111fa0ff107f802680440c049627862494af0aff0529808482,
  0x92d236d8e77e5b337fff90807fffd92cfbdeefeb9cab81a95fff00007ffffb6c,
  0x90d026d8a27a5b311fff90807fe4c000524c268b0ca200805fff000029a4c000,
  0xac7c2f5da8da4fb917f3fbf9e36022401fffbebf5f77deeff3f7f9fbeb6d6e75,
  0xa004001500c2041004c04a58424022400bdf9c3b5d7398abd0c4001a6b6d6e75,
  0xfc7daf7ffd7febfb7b73f5e9fdfc3df03ebea7ac0207dec6a333f9e1fc7c3c70,
  0xf00580375567a052684044485cdc3df02a9e852800039882800000007c7c3c70,
  0x7c7daf6fa99a4fb97fb3ffb1ffa03f80fd3c6fd6b78fe7ddaf3bffe5ff92bf8a,
  0x70058027018204106c804e105e803f80e91c4d52b58ba1998c0806047f92bf8a,
  0x9cfa3fd8ae7e5bb91fffb1a1ffffc000776c27ef1eafc7ec7ffff9e1ffffd000,
  0x90821090066610100ccc00005edfc000634c056b1cab81a85ccc00007fffd000,
  0xa25714f567c76457ecdccede727b3b6cebbfdd69d06bbfffdccce6fe7e7f3f7c,
  0x20310a047852446ec8c0e16121b1b2ce1015941d06821395ccc061e1613130c,
  0x20040005200200110000c00060002000081c0400000384848000e00068002c00,
  0xf07d867f21da44117ff0ffd87fe03fc0efbecdfeb78fbfdfaf0affe57ffebffa,
  0x8050045000404000005000c80060004002a2802800001a42000000e0006c0070,
  0x5029822a019804007fa03f101f801f80e50049d6b78c21192f0a1f051792938a,
  0x80500450204240110050808060600000020c04280003808000000000686c0000,
  0xb0d636dda67e5b311fffd0c87fffe0407bfea7eb1cab9feedfffe0e07ffffc70,
  0x2004000500000000000040480000204008b2800000001e468000e0e000002c70,
  0x10823288863c1b201faf10001f9fc000714023c31ca801285fff00001793d000,
  0xa0540455204240110050c0c86060204000200000000006440000e0e000000000,
  0xac7d2ffdaadb6ffd9ffffffff36022405ebfb6ad4267fed6ffffffffe86c2c70,
  0xa9e84280003988280000000686c2c70,
  0xc292ba88a992fec9faf3f379300020054013285426460107fff1f1f80000000,
  0xa005003545c724526cc04e5852583b60299399215061802950c4001a56593a64,
  0x5c78a74a3038c8091330b1a02da40490126c261a0d125ec68031f8e0a9244411,
  0x702d822f219a04117fa0ff107f803f80291c0d121503848d8000f8007f103e00,
  0xfc7da77f75ffec5b7ff0fff87ffc3ff0ffffffffffffffffffffffffffffffff,
  0x8c5025505465e84a005000e8007c007012e3b22948705a6250f500fa806d4075,
  0xc40040c4a28c21102f0a07050082818a,
  0x90502658247e48111ff090807ffc0000334c272b1c2380a850f500007f7d5000,
  0xfcffb7fff7ffff7b7ffffff87ffffff07bffbffb5dfbdfefdffff8fafffffe75,
  0x6c2d81275181a44a60006f7800003ff008b3981041505e478000f8fa80002e75,
  0x82108082001320000f00000003c000400000c0008801000f0a000000828000,
  0xac7d277d20db6c591ff0fff873602240102132014060464450f5f8fa80000000,
  0xfc7dafffffffeffffffffffffffc3ff07fffbfbf5f77feffffffffffff7d7e75,
  0x5000800255248002600000000c9c1db02bde8d3a1d1398ab800000007f7d7e75,
  0x8808a0003a4800f00078000000044000084020420102f0a070500000000,
  0xa20710bd47df2456edec5e5e535b3b6cf9d3fb73dd79e1395cfd1e1ed75b7b6d,
  0xa20710b547472056e84c444e505b396ce892c1608009a1100c080604545a3968,
  0x80098040005a01a100300020001000812150000090000180003000200,
  0x702d822f219a04117fa0ff107f803f80fd5d7fd7ffffe5bdffffff1fff93ff8f,
  0x104132014870402050f5001a80014005,
  0x702d8227210200117a00e5007c803d80ec1c45c4a28fa594af0ae7057c92bd8a,
  0x80018000005a0100003000000114022031c20002850f5000003014000,
  0x90d236d8a6fe5f311fff9a907fffc200734d3ffb5dfbc1a95fff181affffd205,
  0x80040000000a100000020000011810415040010000181a80000205,
  0x90d236d0a6665b311a5f80807cffc000620c05e8008b81800f0a00007cfe9000,
  0x80098040005a01a1003000200100132014060400050f5181a80000000,
  0xac7d2ffdaadb6ffd9ffffffff360224055613a975f74667d7fffffff83014205,
  0x14008121d1000290000000003014205,
  0xac7d2ff5aa436bfd9a5fe5eff060204044200084020426542f0ae7e500000000,
  0xfe2fb3b757e7ac5efecc6f7e5edf3ffce993d961d069a1395ccc061e565b3b6c,
  0xa206109502c2041484cc4a5e4243224cc993d861d069a1395ccc061e424b2b6c,
  0x50298222010000007a0025001c801d8020000100000000000000000014101000,
  0x7c2da32f75bfac5b7fa0ff307f9c3fb0ed1c4dd6b78fa59daf0aff057f92bf8a,
  0xc0021005425a84a00000020001c003000000000000000000000000000000000,
  0x2004000d209a041105a0da1063002200cd1c4cd6b78fa59daf0aff056b82af8a,
  0x10002200042408001a0000001c9c000020000100000000000000000014101000,
  0xdcfbb7faf77ffb7b7fffb5a07fffddb0734c27eb1cab81a85fff00007fffd000,
  0x4c2981225101a04a6000252000001db000000000000000000000000000000000,
  0x80d214d8a25a533105ff90806363c000534c26eb1cab81a85fff00006befc000,
  0xc292320000128481a0025201000000000000000000000000000000000000000,
  0xfc7dafffffffeffffffffffffffc3ff074213385426466547fffffff94101000,
  0x5000800255248002600000000c9c1db020000100000000000000000014101000,
  0xa0540cddaada47b585ffdadfe360224054213285426466547fffffff80000000,
  0xa20710bd67df2457edecde5e735b3b6ce99fdd73d56ba5bddcccfe1e7f5b3f6c,
  0x820310b047452046e84c044e105b196ce083d161c06821305ccc061e145b116c,
  0xfc7da77f75ffec5b7ff0fff87ffc3ff02bbe8d3a15039ecf8000f8e07f7c3e70,
  0xdc79a7725565e84a7a5025e81cfc1df022a2812800001a42000000e0147c1070,
  0x8201a001105a0900063000000010c040214038088000000006b000000,
  0xb0d636dda6fe5f311fffda907fffe2007b5c2ffb1dab85addffff8007ffffe00,
  0x200400050080040000004a100000220008100810010004058000f80000002e00,
  0x90d236d086645b201a5f00801cffc000724023e908a801205fff000014ffd000,
  0x2004000d209a041105a0da106300220000000000000004040000f80000000000,
  0xac7d2ffdaadb6ffd9ffffffff36022405d3d3e975767e6ddffffffffeb002e00,
  0x91c0c1215038089800000006b002e00,
  0x8c792ff08a416bec9a5f25ef9060004054213285426462507fff07ff80000000,
  0xa005003501c204106cc04e5852403b40e993d961d069a1395ccc061e565b3b6c,
  0x5078864a201840011330b1802da00480166c269e2f965ec6a333f9e1a9a4c493,
  0xf07d8677214240117a50e5c87ce03dc02abe852800039ec68000e0e07c7c3c70,
  0x80098040005a01a1003000200d5417ad7fffc61397fff1f1f8383c38f,
  0x90500658205a40111ff090807fe00000734c27eb1cab81a85fff00007fffd000,
  0xf0ffb6ffa7fe5f317fffffd87fffffc0ffffffffffffffffffffffffffffffff,
  0x602d80270180040060006f5800003fc08cb3d814e3547e57a000ffff80002fff,
  0x82308086241b20000f0000001fc00000000000000000000000000000000000,
  0xa07d067d20da44111ff0ffd87360224054213285426466547fffffff80000000,
  0xfc7dafffabdb6ffdffffffffffe03fc0ffffffffffffffffffffffffffffffff,
  0x5000800201000000600000000c801d80abdecd7abd9b99ab800000007fffffff,
  0xc0029808a012bec800f00278000000000000000000000000000000000000000,
  0xa25714f547c76456ecdc4ede527b3b6cfbf3fb69d879fb7b5cfd06fed67f7b7d,
  0x220710a547872456ec8c4e16521b3b2ce91049409009a1190c08060456123b08,
  0xfc7da7777567e85b7a50e5e87cfc3df03affb7294873dee6d0f5e0fafc7d7c75,
  0x7c2da3277527a85b7a00e5207c9c3db0281c0500000384848000e0007c103c00,
  0x80500450004040000050008000600000124022290820002050f50000006d4000,
  0x90d236d8a67e5b311fff90c87fffc04073efb7eb5cfbdbea5fff00faffffd075,
  0x480000004000a3900040505a42000000fa80000075,
  0x10823288a63e1b311faf90007f9fc000610c05c2148b81880f0a00007f929000,
  0x8050045000404000005000c800600040102132014060424050f500fa80000000,
  0xac7d2ffdaadb6ffd9ffffffff360224056e3b2ad4a747e767fffffff806d4075,
  0x2c280280810182200000000006d4075,
  0x2c2d2badaa9b2ffd9fafff37f300220044000084020424142f0aff0500000000,
  0xf22f92b747c72456fecc6f5e5edb3feced93d9e5f2eda1397fce071f56dbbbee,
  0xa206109546c7245684cc4a5e425b226c099398215061802950c4001a42492a64,
  0xfc7da7777567e85b7a50e5e87cfc3df0eebec5eca28fbfd6af0ae7e57cfebdfa,
  0xac5425557467e85b0050c0e8607c20700abe842800039ec68000e0e0686c2c70,
  0x10000200000000001a0000001c800000600001c0008801000f0a000014929000,
  0xd0fbb6faa77e5b317fffb5807fffdd80f74c67efbeafa1b87fff07057fffd18a,
  0x40298022010000006000250000001d8084004004a2042010200007050000018a,
  0x80d234d8a67e5b3105ff9080637fc000134c262b1c2380a850f500006b6d4000,
  0x290220000000001a0025001000000044000084020420102f0a070500000000,
  0xfc7dafffabdb6ffdffffffffffe03fc0f42173c5e2ec67547fffffff9492918a,
  0x5000800201000000600000000c801d80a0004140a0880100000000001492918a,
  0xac542dddaadb6ffd85ffdaffe3602240102132014060464450f5f8fa80000000,
  0xa25714fd67df6457edfcdede737b3b6cfbdfff6bdc6ba1b95cfd061e7f7f7b6c,
  0x220710a547852446e80c4e5e101b3b6ce893d940c04821110c08061e14123b6c,
  0xfc7da77f757fe85b7ff0f5e87ffc3df03bfea72b1c239eeed0f5e0e07f7d7c70,
  0x7c2da3275525a84a7a0065681c9c3df028b2810000001e468000e0e014103c70,
  0xf07d867f21da44117ff0ff907fe03f80ff5c6fffbfafa5bdffffff057fffff8a,
  0x702d8227018004007a006f101c803f80ec1049d4a38c2515af0aff051492bf8a,
  0x80500458205a401105f0908063600000100022010020000050f5000000000000,
  0xac7d2ffdaadb6ffd9ffffffff3602240576d36af5e67e6fc7fffffffeb6d4000,
  0x34c042a1c0380a8000000006b6d4000,
  0x2c2d2ba58a812fec9a0f6f7f9000224044211084424466542f0affff80000000,
  0xa006109506c604100ccc4a58525b224069939961506981295ccc001a565b3a64,
  0x10d02648a0385b21133390802da4c000126c269a0d925ec68333f8e0a9a4c411,
  0xb0542655246648111a50c0c87cfc20402abe852800039ec68000e0e07c7c3c70,
  0x8210888298172005af1a100303c20051413ad35df841295fff181a8383c205,
  0x3004020d209a04111fa0da107f802200691c0dd2158b858d8f0af8007f92be00,
  0x80d234d086645b20005f00c8007fc04012e3b22948705a6250f500fa806d4075,
  0xa05426dda2da4f311fffdad87360224050213281406046445ffff8fa80000000,
  0xbcff3ffdaeff7ffd9fffffffffffe2407fffbfff5ffffffffffffffffffffe75,
  0x1082100004241000000000000c9fc0002bde8d7a1d9b99ab800000007ffffe75,
  0xc290920080120cc800025278000000004000004020420102000070500000000,
  0xa20710b547c72456eccc4e5e525b3b6ce9b3d971d179ff7fdcccfefed65b3f7d,
  0x820310b047472056eccc0406525b192ce10041619029a1385ccc0604565b1108,
  0xfc7da77775e7ec5b7a50eff87cfc3ff02abf9d384153dec78000f8fafc7c3e75,
  0xdc79a7727567e85b7a50a5a07cfc1db0220c052800038080000000007c7c1000,
  0x702d822f219a04117fa0ff587f803fc0edbfddd6f7dfffdfaf0affffff92bfff,
  0x5029822a211a00117fa0b5007f801d80e50c45c6b68fa1982f0a07057f92918a,
  0x200400050080040000004a580000224000211000404046440000f8fa80000000,
  0xac7d2ffdaadb6ffd9ffffffff36022405cb3ba9543747e57ffffffff80002e75,
  0x8928810011018038000000000002e75,
  0x8c792ff8aa5b6bfd9fffb5a7f360000054002285022420107fff070500000000,
  0xb28732b5c7e73f76fecf4e5e5edffb6ce993d9e1d0e9a1395fce061e56dbbb6c,
  0xa205003541c32456e4c04e5e42403b6c8993d821d061a03950c4061e42492b6c,
  0xfcffb7f7f767fb7b7a5fe5e87cfffdf06abe85e8008b9fc68f0ae0e07cfebc70,
  0xec7d85777143e05b6050e5e860603df00abe842800039ec68000e0e0686c2c70,
  0x70afb2afa7be1f317fafff107f9fff80ed1c4dd6b78fa59daf0aff057f92bf8a,
  0x602d802f219a041165a0ff1063003f808d1c4c16b707a49da000ff056b002f8a,
  0x228082000b201a0f00001000000040000080000000000f0a000000000000,
  0xbcff3ffdaeff7ffd9fffffffffffe240742133c542ec67547fffffff94929000,
  0x1082100004241000000000000c9fc00020000140008801000000000014929000,
  0xac7d0d7d28db64dd85f0ffffe3602240142132054264665470f5ffff80000000,
  0xa25714fd67df6457edfcdede737b3b6cf9b3fb61d069e77d5cfdfefed65b3b6c,
  0x20310a047052046e80c0406101b192ce992c9609009a1390c080604565b3b6c,
  0xfc7da77f75ffec5b7ff0fff87ffc3ff03abfb7294063dec6d0f5f8fafc7c3c70,
  0x5c29a3225525a84a7a0025201c9c1db02a9e852800039882800000007c7c3c70,
  0xf07d867f21da44117ff0ffd87fe03fc0fd3d7fd7f7efe7ddffffffffff92bf8a,
  0x50298222010000007a0025001c801d80ed1c4dd6b78fa199af0a07057f92bf8a,
  0xb0d636dda6fe5f311fffdad87fffe240736d37eb5cebc7ec5ffff8faffffd000,
  0x1082328086241b201a0f00001c9fc000634c05ea1c8b81a80f0a00007fffd000,
  0xa00500b502c324548ccc4e5e52402240499398215061a0395ccc061e42492a64,
  0xc782f48a8184ba91333b1a1a1200000166c269e0f165ec6a333f9e1a9244411,
  0xac7d2775204368591a50e5e8706020400abe842800039ec68000e0e0686c2c70,
  0x8888a9807a485af1a178300020055413a975f7460397fff1f1f83014205,
  0x202d022d209a04111fa0ff10730022004d1c0c961707a49daf0aff056b002e00,
  0x8c502dd08a416bec805f00ef8060004012e3b22948705a6250f500fa806d4075,
  0x805026d8a25a4b311fff908073600000534c26ab1c2380a85fff00006b6d4000,
  0x2c2d0925088124cc80006f7f800022400cb3981443547e57a000ffff80002e75,
  0xa20710b547c72456eccc4e5e525b3b6cebdfdd7bdd7bb9bbdccc061e7f7f7f7d,
  0xa20710b547c72456eccc4e5e525b3b6ce0015141c06821105ccc061e14121108,
  0xfc7da7777567e85b7a50e5e87cfc3df02bfe8d3a1d139eef8000e0e07f7d7e75,
  0xfc7da7777567e85b7a50e5e87cfc3df020200100000006440000e0e014101000,
  0x702d822f219a04117fa0ff107f803f80efdecdfebf9fbdbfaf0aff057fffffff,
  0x702d822f219a04117fa0ff107f803f80e40041c4a28c25142f0aff051492918a,
  0x90d236d8a67e5b311fff90807fffc0007bdeaffb1dbb99abdfff00007ffffe75,
  0x90d236d8a67e5b311fff90807fffc000700023c100a801005fff000014929000,
  0xae2f3bb5cfc72ffefecf6f7fd25b3b6ced93d9e5d26da1397fce071f565b3b6c,
  0xa206101545c6041264c04a58425b3b6ca993d961d069812950c4001a565b3b6c,
  0xfc7daff7ff67ebfffa5fe5effcfc3df06ebe85ac0207bed6af0ae7e57c7c3c70,
  0xf05484577566c0136050c0c86cfc3df02abe852800039ec68000e0e07c7c3c70,
  0x7c2dabafab9b2ffdffafff37ff803f80ed1c4dd6b78fa59daf0aff057f92bf8a,
  0x7004800f219a041165a0da106f803f80a91c4d52b58b858d8000f8007f92bf8a,
  0x9cfb3ff8ae7f7bfd9fffb5a7ffffc000774c27ef1eafa1b87fff07057fffd000,
  0x90d21458247e501105f090806fffc000334c276b1cab81a850f500007fffd000,
  0xf22f92b767c72457feccef5e7edb3fece99fdd61d06ba5bddccce61e7e5b3f6c,
  0x8202109046c5244684cc0a5e025b026cc183d861d06821395ccc061e024b036c,
  0xf07d867f21da44117ff0ffd87fe03fc03bffbf3b5d73deefd0f5f8faff7d7e75,
  0x8050045800d8440005f01ad80360024013e3ba3b5d705a6b50f518fa836d4275,
  0x10000200200200111a0080007c800000200c050000038080000000007c101000,
  0xf0ffb6ffa77e5b317ffff5807ffffd807b5c27eb1cab85acdfffe0007ffffc00,
  0x602d8027010000006000650000003d8008100000000004048000e00000002c00,
  0x80d234d8867c5b2005ff1080037fc000534022eb1ca801285fff000003efc000,
  0x202d0225200200111a00e5007000200000000000000004040000e00000000000,
  0xfc7dafffabdb6ffdffffffffffe03fc07c3d37854267e6d4fffffffffc103c00,
  0x5000800201000000600000000c801d80281c050000038080800000007c103c00,
  0x8c502dd88ad96fec85ff1aff8360024054213285426462507fff1fff80000000,
  0xa005003545c724526cc04e5852583b60e992c9609009a1190c080604565a3b68,
  0x5c78a74a3038c8091330b1a02da40490062c049e27861ec6a302f9e129a48492,
  0xa054045d20da441105f0dad8636022400bbe8c3a15039ecf8000f8e06b6c2e70,
  0x5c29a3225525a84a7a0025201c9c1db0e40041c4a28c21102f0a07051492918a,
  0x90502658247e48111ff090807ffc0000630c05ea148b81880f0a00007ffe9000,
  0xfcffb7fff7ffff7b7ffffff87ffffff0fffeefffbfafbfffffffffe57ffffffa,
  0x6c2d81275181a44a60006f7800003ff08cb2c814a3043e57a000ffe500002ffa,
  0x82108082001320000f00000003c000104022010820002050f5000000014000,
  0xac7d277d20db6c591ff0fff87360224044200084020426542f0affe500000000,
  0xfc7dafffffffeffffffffffffffc3ff0ffbffffff7efffdffffffffffffebffa,
  0x5000800255248002600000000c9c1db0ab9ecd7ab58b998b800000007ffebffa,
  0x8808a0003a4800f000780000000100132014060400050f5001a80000000,
  0xae5735f557e7ec5eecdc4efe527f3b7cebb3d969d069bb7b5ccc06fe567f3b7c,
  0x220710a503820414ec8c4e1652033b0ce9115941d069a1395ccc061e56133b0c,
  0xac54255d74ffec5b05f0daf8637c22701bffbe3b5d73deefd0f5f8faeb6d6e75,
  0x2004000d209a041105a0da1063002200195d3e135d73c4add0f5f81aeb016e05,
  0x805024500464480000500080007c0000020000280000000000000000006c0000,
  0x9cd237d8f67ffb7b1fff90e87fffc07073eea7eb1cab9bea5fff00e07fffd070,
  0xc0001005001a04a000000680000007000a2800000001a42000000e000000070,
  0x10821288a21a13311faf90007f83c000714c27c31cab81a85fff00007f93d000,
  0x8c50255000416848005000e8006000400020000000000240000000e000000000,
  0xac7d2ffdfeffefff9ffffffff37c227056a3b2ad42647e567fffffff806c0070,
  0x5424800200000000001c0030028280280000180200000000006c0070,
  0x202d0aadaa9a07b59fafff17f300220054013285426464147fffff1f80000000,
  0xa20710bd47df2456edec5e5e535b3b6ced93d9f7f7eda1397fce1f1f57dbbbee,
  0xa20710b547472056e84c444e505b396c289391214061802050c4001a54593864,
  0xa054045d20da441105f0dad863602240dffffeffffffffffffffffffebefefff,
  0xa0540455204240110050c0c8606020401affb6294873dee6d0f5e0fae86d6c75,
  0x80018000005a0100003000000410000c2148801080f0a000003828000,
  0x90d236d8a6fe5f311fff9a907fffc200f74c6fffbfafa1b97fff1f057fffd38a,
  0x80040000000a100000020084004814a304201120001f050000038a,
  0x90d236d0a6665b311a5f80807cffc000324c2729082380a050f500007c7d5000,
  0x80098040005a01a100300020044000084020420102f0a1f0500000000,
  0xac7d2ffdaadb6ffd9ffffffff3602240d5217ad7f7ec675d7fffffff8382838a,
  0x81004852b5880109000000000382838a,
  0xac7d2ff5aa436bfd9a5fe5eff0602040102132014060464450f5e0fa80000000,
  0xb25736f567e76c57fedccede7eff3b6ceb9fdd69d06ba1b95ccc061e7e7f3b6c,
  0x220710a543812446e48c4e5e02033b6cc993d841d06821395ccc061e02032b6c,
  0xb054265d24fe4c111ff0dad87ffc22403bffbf3b5d73deefd0f5f8faff7d7e75,
  0x2004000d0098040005a05a580300224019f3ba135d705e6fd0f5f8fa83016e75,
  0xf07da67f25fe4c117ff0ff907ffc3f80ef1c4dfeb78fa59daf0aff057ffebf8a,
  0x602d802f0198040065a07f1003003f80cd1048d6b78c251daf0aff050382af8a,
  0x80502650204248111a5080807060000000000000000000000000000000000000,
  0xbc7d2ffdaeff6ffd9ffffffffffc2240762d37ad4267e6d47ffffffffc7c1000,
  0x1000000004240000000000000c9c0000220c052800038080000000007c7c1000,
  0x2c2d09ad8a9927ec85af7f7f8300224054213285426466547fffffff80000000,
  0xa00710b5474720526ccc4448525b396069928161102981285ccc0000565b3860,
  0x5cf8a74ab038db291333b1a02da4c490126c268a0c821ec68333e0e029a4c410,
  0xa054045d205a401105f0d0c8636020401bfea62b1c239eeed0f5e0e06b6d6c70,
  0x5cabb3a2d725bb6a7a0f25201c9fddb0600001c0008801000f0a000014929000,
  0x702d822f211a00117fa0f5007f803d80691c05c2148b858c8f0ae0007f92bc00,
  0x8cd235d0d665fb6a005f00e8007fc07012e2a22908201a6250f500e0006d4070,
  0xac7d27fda25b6b791ffff5e87360204050202281002006445fffe0e000000000,
  0xfcffbffffffffffffffffffffffffff07fffb7ef5eeffffefffffffffffffc70,
  0x5082900255249002600000000c9fddb02bde856a1c8b99aa800000007ffffc70,
  0x8000880048480000a1780000200040110044244601020001f1f80000000,
  0xee2f91b757c7a45eeccc6f7e525b3ffce9b3d961d069bf7fdccce6fe565b3f7c,
  0x8202109006c604148ccc0a16525b020ce1015961d069a1395ccc061e565b130c,
  0xec7d857f71dbe45b65f0fff863603ff01bffbe3b5d73deefd0f5f8faeb6d6e75,
  0x8050045820da441105f09a9063600200134d3e3b5d73c0a950f5181aeb6d4205,
  0x7c2d832f719ba45b7fa0ff787f803ff0edbecdd6b78fbfdfaf0affe57f92bffa,
  0x10000208209a04111fa09a107f800200e50c4dd6b78fa1992f0a1f057f92938a,
  0x2c2d012500012048000065680000204000200000000006440000e0e000000000,
  0xec7daffffbdbeffffffffffff3603ff05cb3b28542647e56ffffffff80002c70,
  0x40008002510080026000000000001db008928000000018028000000000002c70,
  0x80502ed8aada4fb59fff9a97f360020054013285426460107fff1f1f80000000,
  0xa28710bdc7df3776edef5e5e535bfb6cf9d3fbe3dce9a1395fff061e57dbfb6c,
  0xa205003545c72456e8404e5e50583b6ca893d920c041a0110000061e54583b6c,
  0xa0d614dda2da573105ffdad86363e2405bffbefb5dfbdfefdffff8faebefee75,
  0xa054045520c244110050cad8606022400abf9c384153dec78000f8fae86c2e75,
  0x70af92afa39a17317fafff107f83ff80fd5c6fd7bfafa5bdffffff057f93ff8a,
  0x702d8227218204117a00ef107c803f80ac1c4d14a307a495a000ff057c103f8a,
  0x888218032005af10000300000050002281002000005fff000000000000,
  0xacff3ffdaadb7ffd9ffffffff363e240556132c75eec677c7fffffff8383c000,
  0x82100000001000000000000003c000014000421c880128000000000383c000,
  0xac7d2f7528c36cdd9a50effff060224004211004424466542000ffff80000000,
  0xae7f37f567c76c5ffedceffe727b3b6ce9b3d961d069a77d5ccce6fe565b3b6c,
  0x202108047840406e48c0a16021b1b2ce993d961d069a1395ccc061e565b3b6c,
  0xac7d277d20db6c591ff0fff8736022401bffbe3b5d73deefd0f5f8faeb6d6e75,
  0x80098040005a01a10030002001bdfbe3b5d73d8abd0f5181aeb6d6e75,
  0xfc7da77f21db6c597ff0fff87fe03fc0ed3c4dd6b78fa7ddaf0affe57f92bf8a,
  0x5000800a0198040065a01a100f801f80ed1c4dd6b78fa199af0a1f057f92bf8a,
  0xbcff37fda67f7b791ffff5e87fffe040736c27eb1cab87ec5fffe0e07fffd000,
  0x10821088863c132005af10000f9fc000734c27eb1cab81a85fff00007fffd000,
  0xa00500b547c72456eccc4e5e52583b60689391214061a0105ccc061e54583860,
  0x5c78af4ab838cba91333b1a1ada40490162c268c02065ec6a333f9e1a8240410,
  0xa054045d20da441105f0dad8636022401abfb6294063dec6d0f5f8fae86c2c70,
  0x5c29aba2df25abeefa0f25279c9c1db064000184020420102f0a070514101000,
  0x702d822f219a04117fa0ff107f803f806c1c05840207a494af0aff057c103c00,
  0x8c502dd0de65ebee805f00ef807c007012a3b22940605a4250f500fa806c0070,
  0x905026d8a67e4b311fff90807ffc0000720c27a9002380805fff00007c7c1000,
  0x6c2d89275981a4cee0006f7f80003ff00cb3900442447e56a000ffff80002c70,
  0xf20790b757e7a456eccc4e5e5edf3ffceb9fdd69d06bb9bbdccc061e7e7f3f7c,
  0xa20710b502c324548ccc4e5e5243224cc1015841d06821395ccc061e0203030c,
  0xf054845f75fec41365f0dad86ffc3ff03bffbf3b5d73deefd0f5f8faff7d7e75,
  0xa054045d20da441105f0dad86360224011613a135d70466d50f5f8fa83014205,
  0x702d822f75be84137fa0ff107f9c3fb0ef9ecdfeb78fbd9faf0aff057ffebffa,
  0x202d022d209a04111fa0ff1073002200c50048d6b78c251d2f0aff050382838a,
  0xd0d2b6daf77edb337fff90807fffddb07bdea7eb1cab99aadfff00007ffffc70,
  0x80d236d8a25a5b311fff90807363c000514022c31ca801285fff00000383c000,
  0xa20718bdcfdf27f6edef5e5fd35b3b6cfd93fbe5d26de1397fff1f1fd65b3b6c,
  0xa20710354547205268404448505b396ca992c9609009812900000000565b3b6c,
  0xa0540cddaada47b585ffdadfe36022405fffbebf5f77feffffffffffeb6d6e75,
  0xa0540455204240110050c0c8606020400bfe8c3a1d139eef8000e0e06b6d6e75,
  0x702d8aafab9a07b5ffafff17ff803f80fd1d7fd7f7efe59dffffff1fff92bf8a,
  0x702d8227210200117a00e5007c803d80a91c4d52b58b858d8000e0007f92bf8a,
  0x90d23ed8aefe5fb59fff9a97ffffc200774d37ef5eefe1b87fff1f1fffffd000,
  0x90d23650246658111a5080807cffc000234c056a1c8b81a8000000007fffd000,
  0xb20712bd67df2457ffecde5e7fdb3b6ce99fdde3d4eba1b95fce061e7fdbbb6c,
  0xa20710b547c52446e04c4e5e005b3b6c8893d821c060203150c4061e00492b6c,
  0xb054065d20da44111ff0dad87fe022407bffbffb5dfbdfefdffff8fafffffe75,
  0xa054045500c0440000504ad8006022401af3ba3949705e67d0f5f8fa806d6e75,
  0xfc7da77f757fe85b7ff0f5e87ffc3df06bbe85ea148b9fce8f0ae0e07ffebc70,
  0xec7da5775565e84a605065e8007c3df00ab2802800001e468000e0e0006c2c70,
  0x208201a00111fa090007300000040000080000000000f0a000000000000,
  0xbc7d2ffdaadb6ffd9fffffffffe02240752d37c756efe7dc7fffffffff929000,
  0x1000000000000000000000000c800000210c0542148b8188000000007f929000,
  0xac7d2df58ac16fec805f6fff80602240142132054264665470f5ffff80000000,
  0xa00710b507c604106ccc4e10525b3b00e91049619029a1395ccc0604565b3b08,
  0x50f8a64aa0385b211333b1802da4c480164c269e2f860484a333f90129a4c482,
  0xa054045d20da441105f0da90636022001b5c2e3b1d2384add0f5f8006b6d6e00,
  0x50abb2a287241b207a0f25001c9fdd80e40041c4a28c21102f0a07051492918a,
  0xf07da677256648117a50e5807cfc3d802a1c0528000384848000e0007c7c3c00,
  0x8210888298172005af1a100303c200d5406ad7bfac21397fff1f050383c38a,
  0xa07d26fda2da4f311fffff907360220054002285022424147fffff0500000000,
  0xfcffbfffafff7ffdffffffffffffffc0ff7d7fffffefe7fdffffffffffffff8a,
  0x5082900205241000600000000c9fdd80ab5c4d7abd8b81a9800000007fffff8a,
  0xc000900080120cc8000006f800000400021100040404240000000fa80000000,
  0xe22f90b747c72456eccc6f5e525b3feced93d975f36da53dfcccff1f565b3fee,
  0x82021090464720568ccc004e525b006c61839161506981285ccc001a565b1064,
  0xe07d847f21da441165f0ffd863603fc09ffffe3fff77fefff0f5ffffeb6d6fff,
  0x80500458205a401105f090c86360004013efb62b5c73daea50f500faeb6d4075,
  0xfc7da77775e7ec5b7a50eff87cfc3ff0aebecd3ca307bed7a000ffe57c7c3ffa,
  0x9c5027507467e85b1a5080e87cfc007022ae852800039ac2000000e07c7c1070,
  0x202d00250080040000006f100000220004000004020424142000ff0500000000,
  0xec7dafffabdb6ffdfffffffff3603fc0dc317a95e3646655ffffffff80002f8a,
  0x40008002010000006000000000001d8088104810a10000018000000000002f8a,
  0x8c502fd8aa5b6bfd9fff90eff360004050213281406042405fff00fa80000000,
  0xa2d734f5c7e77f76ecdf4ede527ffb6cfbd3fb69d869a1395cfd061e567f7b6c,
  0x2205002541832456ec804e5e52003b6ce993d940d049a1190c08061e56123b6c,
  0xa0d634dda6fe5f3105ffdad8637fe2401bffbe3b5d73deefd0f5f8faeb6d6e75,
  0x2004000d209a041105a0da586300224009bf9c125553decf8000f8faeb002e75,
  0xfcffb7f7f767fb7b7a5fe5e87cfffdf03afea72908239ee6d0f5e0e07c7d7c70,
  0x7c2d83277103a05b7a00e5687c803df028be850000039ec68000e0e07c103c70,
  0x805024d082404b20005f008000600000100022010020000050f5000000000000,
  0xacff3ffdaeff7ffd9ffffffff37fe240566132ad4a6466747fffffff806d4000,
  0x8210000424100000000000001fc000024000280800002000000000006d4000,
  0x2c2d0b2d289b24dd9fa0ff7ff300224044211084424466542f0affff80000000,
  0xa22f12bd67df2457ffecff5e735b3b6ced93d9e5d26da53d7fceff1f565b3b6c,
  0x8202109047452046e04c004e005b196ca993d961d069812950c4001a565b3b6c,
  0xa07d067d20da44111ff0ffd8736022405fffbebf5f77feffffffffffeb6d6e75,
  0x8050045000404000005000c8006000401bffbe3b5d73daebd0f500faeb6d6e75,
  0xfc7da77f75ffec5b7ff0fff87ffc3ff06ebe85ac0207bed6af0affe57c7c3c70,
  0xdc50a5525565e84a605000e80cfc1df02abe852800039ac2800000e07c7c3c70,
  0xb0ff36fda6fe5f311fffff907fffe200774c27ef1eafa5bc7fffff057fffd000,
  0x90d234d086645b20005f00800cffc000334c276b1cab81a850f500007fffd000,
  0xa00500b503c32454eccc4e5e52403b40e9115941d069a1195ccc061e56123b08,
  0x5c78af4aa8184ba91333b1a1ada00480142c2696278646c4a333f9e1a9808482,
  0xa054045d20da441105f0dad863602240193d3e135563c6cdd0f5f8faeb002e00,
  0x5c29aba28b012becfa0f25279c801d80e40041c4a28c21102f0a07051492918a,
  0xfc7da777214368597a50e5e87ce03dc0283c0500000386c48000e0e07c103c00,
  0x8888a9807a485af1a1783000200d5017ad7f7ec61197fff1f1f8382838a,
  0x905026d8a25a4b311fff90807fe00000710c27c314ab81885fff00007f929000,
  0x6c2d8927098124cce0006f7f80003fc08c315814e3446655a000ffff80002f8a,
  0xf20790b747c72456eccc4e5e5edb3fece99fdd73f5eba1b9dccc061e7fdbbfee,
  0xa20710b546c724568ccc4e5e525b226c40839021406020305ccc061e00490064,
  0xf054845f21da441165f0dad86fe03fc0bbffff7bfdfbdfefd0f5f8faffffffff,
  0xa054045d20da441105f0dad86360224012e3b22948705e6650f5f8fa806d4075,
  0xfc7da7777567e85b7a50e5e87cfc3df0abbecd7ab58b9fcf8000e0e07ffebffa,
  0xac7d27757467e85b1a50e5e8707c207002a2802800001e460000e0e0006c0070,
  0xd0d2b6daa77e5b317fff90807fffdd80fb5c6ffbbdab81a9dfff00007fffff8a,
  0x80d236d8a67e5b311fff9080737fc000524022a9082000205fff0000006d4000,
  0xae573df5cfc76ffeecdf4effd27b3b6cf9b3fb61d069e3795cfd06fed65b3b6c,
  0x22071025458604126c804e10521b3b2ce992c9609009a1390c080604565b3b6c,
  0xac542dddaadb6ffd85ffdaffe36022401bffbe3b5d73deefd0f5f8faeb6d6e75,
  0x2004000d209a041105a0da10630022000bde8c3a1d139caf8000f8006b6d6e75,
  0xfc7daff7ff67ebfffa5fe5effcfc3df03abfb7294063dec6d0f5e0fafc7c3c70,
  0x702d8227752680137a00e5007c9c3db02a9e852800039c868000e0007c7c3c70,
  0x9cd23fd8ae7f7bfd9fff90efffffc040736d37eb5cebc3e85fff00faffffd000,
  0x10821208243e10111fa090007f9fc000634c05ea1c8b81a80f0a00007fffd000,
  0xa25736fde7df6f77ffffdede737b3b6cf993fbe1d069a1395fff061e565b3b6c,
  0x2207102545852446e0004e5e001b3b6ca993d960d049a1390000061e565b3b6c,
  0xa05426dda2da4f311fffdad8736022405bffbebb5d73deefdffff8faeb6d6e75,
  0x200400050080040000004a58000022400bff9c3a5d53deef8000f8faeb6d6e75,
  0xfc7da7fff77feb7b7ffff5e87ffc3df07abea7a900239ec6dfffe0e07c7c3c70,
  0x7c2d81275525a04a600065680c9c3df02abe852800039ec68000e0e07c7c3c70,
  0xf07da6ffa3da4f317fffff907fe03f80fd1c6fd7b7afa59dffffff057f92bf8a,
  0x702d80270180040060006f100c803f80ad1c4d56b78fa59da000ff057f92bf8a,
  0xa00710b506c724548ccc4e5e525b2240610111615069a1385ccc061e565b1000,
  0x1cf82f48a8385ba91333b1a1ada4c000166c268e0e8646c42333f9e1a9a4c000,
  0xa054045d20da441105f0dad863602240136d362b5c63c6ec50f5f8faeb6d4000,
  0x1cab3ba08e253bec9a0f25279c9fc000640001c4028c21102f0a070514929000,
  0xbc7d2775246768591a50e5e87cfc2040222c0528000386c40000e0e07c7c1000,
  0x8218888a9817a485af1a178303c200554132c75eec61387fff1f1f8383c000,
  0x302d022d209a04111fa0ff107f802200650c05c6168fa59c2f0aff057f929000,
  0x8cd23dd08e657bec805f00ef807fc040126132294860426050f500fa806d4000,
  0xb28710b547e73456eccc4e5e5edffb6cebdfdd6bdceba1b95ccc061e7ffffb6c,
  0xa20500b543c32456eccc4e5e52403b6cc893d801c06020115ccc061e00002b6c,
  0xb0d6145d24fe541105f0dad86fffe2403bffbf7b5dfbdfefd0f5f8fafffffe75,
  0xa054045d20da441105f0dad86360224018b3ba1141705e47d0f5f8fa80002e75,
  0xfcffb7777567f85b7a50e5e87cfffdf02bfe856a1c8b9fee8000e0e07ffffc70,
  0xec7da7777143e85b7a50e5e870603df008b2800000001e468000e0e000002c70,
  0x70af922f25be14117fa0ff107f9fff80ef5c4dfebf8fa5bdaf0aff057fffff8a,
  0x602d822f219a04117fa0ff1073003f80cc104894a3042415af0aff0500002f8a,
  0xae2f19b54fc724deeccc6f7fd25b3b6cedb3d965d26de77d7cccffffd65b3b6c,
  0x82021090474600126ccc0000525b192ce992c961902981295ccc0000565b3b6c,
  0xac7d0d7d28db64dd85f0ffffe36022401fffbe3f5f77fefff0f5ffffeb6d6e75,
  0x80500458205a401105f09080636000001bdeae3b1d3398abd0f500006b6d6e75,
  0xfc7daf777de7ecdffa50effffcfc3ff02ebf952c4247fed6a000fffffc7c3c70,
  0xd050a6527566c8137a5080807cfc1db02a9e852800039882800000007c7c3c70,
  0x7c2d8b2f299b24ddffa0ff7fff803fc0ed3d5dd6f7cfe7ddaf0affffff92bf8a,
  0x5000820a211a00117fa090007f801d80e91c4dd2b58b81898f0a00007f92bf8a]

def decodeW : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => if v == 0 then [] else wireWords[v % 1024]?.getD 0 :: decodeW n (v / 1024)

def decodeGroup (packedStates : List ℕ) : List (ℕ × List ℕ) :=
  packedStates.map fun v => (v % 16, decodeW 12 (v / 16))

def g1_1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008011, 0x1c060140400c02004010, 0x1c060140400c022, 0x70180501003004021, 0x70180501003008021, 0x1c060140400c02004020, 0x70180501003008431, 0x1c060140400c02004430, 0x70180501003004091, 0x70180501003008091, 0x1c060140400c02004090, 0x7018050100200c011]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_1 : ∀ m ∈ g1_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_1 all_nil (by decide +kernel)

def g1_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060140400803004010, 0x1c0601404008032, 0x70180501002004031, 0x7018050100200c031, 0x1c060140400803004030, 0x7018050100200c431, 0x1c060140400803004430, 0x701805010020040a1, 0x7018050100200c0a1, 0x1c0601404008030040a0, 0x70180500c02010441, 0x1c060140300804004440]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_2 : ∀ m ∈ g1_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_2 all_nil (by decide +kernel)

def g1_3 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02010451, 0x1c060140300804004450, 0x70180500c02010461, 0x1c060140300804004460, 0x70180500c02010471, 0x1c060140300804004470, 0x70180400c02014481, 0x1c060100300805004480, 0x70180400c02014491, 0x1c060100300805004490, 0x70180400c020144a1, 0x1c0601003008050044a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_3 : ∀ m ∈ g1_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_3 all_nil (by decide +kernel)

def g1_4 : List (ℕ × List ℕ) := decodeGroup [0x70180400c020144b1, 0x1c0601003008050044b0, 0x70140400c020184c1, 0x1c0501003008060044c0, 0x1c05010030084d2, 0x70140400c020044d1, 0x70140400c020184d1, 0x1c0501003008060044d0, 0x70140400c020184e1, 0x1c0501003008060044e0, 0x1c05010030084f2, 0x70140400c020044f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_4 : ∀ m ∈ g1_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_4 all_nil (by decide +kernel)

def g1_5 : List (ℕ × List ℕ) := decodeGroup [0x70140400c020184f1, 0x1c0501003008060044f0, 0x60140400c0201c501, 0x18050100300807004500, 0x60140400c0201c511, 0x18050100300807004510, 0x60140400c0201c521, 0x18050100300807004520, 0x60140400c0201c531, 0x18050100300807004530, 0x1c060140400403008010, 0x70180501001008081]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_5 : ∀ m ∈ g1_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_5 all_nil (by decide +kernel)

def g1_6 : List (ℕ × List ℕ) := decodeGroup [0x7018050100100c081, 0x1c060140400403008080, 0x7018050100100c091, 0x1c060140400403008090, 0x701805010010080a1, 0x1c0601404004030080a0, 0x70180500c010100b1, 0x1c0601403004040080b0, 0x1c0601403004040080c0, 0x1c0601403004040080d0, 0x70180500c010100e1, 0x1c0601403004040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_6 : ∀ m ∈ g1_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_6 all_nil (by decide +kernel)

def g1_7 : List (ℕ × List ℕ) := decodeGroup [0x70180400c010140f1, 0x1c0601003004050080f0, 0x1c060100300405008100, 0x1c060100300405008110, 0x70180400c01014121, 0x1c060100300405008120, 0x70140400c01018131, 0x1c050100300406008130, 0x1c050100300406008140, 0x1c050100300406008150, 0x70140400c01018161, 0x1c050100300406008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_7 : ∀ m ∈ g1_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_7 all_nil (by decide +kernel)

def g1_8 : List (ℕ × List ℕ) := decodeGroup [0x18050100300407008170, 0x60140400c0101c181, 0x18050100300407008180, 0x60140400c0101c191, 0x18050100300407008190, 0x180501003004070081a0, 0x1c06014020040400c1b0, 0x1c06014020040400c1c0, 0x1c06014020040400c1d0, 0x1c06014020040400c1e0, 0x1c06010020040500c1f0, 0x1c06010020040500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_8 : ∀ m ∈ g1_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_8 all_nil (by decide +kernel)

def g1_9 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020040500c210, 0x1c06010020040500c220, 0x1c05010020040600c230, 0x1c05010020040600c240, 0x1c05010020040600c250, 0x1c05010020040600c260, 0x1805010020040700c270, 0x1805010020040700c280, 0x1805010020040700c290, 0x1805010020040700c2a0, 0x1c0600c02004050102b0, 0x1c0600c02004050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_9 : ∀ m ∈ g1_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_9 all_nil (by decide +kernel)

def g1_10 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02004050102d0, 0x1c0600c02004050102e0, 0x1c0500c02004060102f0, 0x1c0500c0200406010300, 0x1c0500c0200406010310, 0x1c0500c0200406010320, 0x180500c0200407010330, 0x180500c0200407010340, 0x180500c0200407010350, 0x180500c0200407010360, 0x1c0400c0200406014370, 0x1c0400c0200406014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_10 : ∀ m ∈ g1_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_10 all_nil (by decide +kernel)

def g1_11 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0200406014390, 0x1c0400c02004060143a0, 0x180400c02004070143b0, 0x180400c02004070143c0, 0x180400c02004070143d0, 0x180400c02004070143e0, 0x140400c02004070183f0, 0x140400c0200407018400, 0x140400c0200407018410, 0x140400c0200407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_11 : ∀ m ∈ g1_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_11 all_nil (by decide +kernel)

def g1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008012]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1 : ∀ m ∈ g1, Dead 8 m.1 m.2 :=
  dead_group (g1_1 ++ (g1_2 ++ (g1_3 ++ (g1_4 ++ (g1_5 ++ (g1_6 ++ (g1_7 ++ (g1_8 ++ (g1_9 ++ (g1_10 ++ g1_11)))))))))) 6 8 g1 (all_append d1_1 (all_append d1_2 (all_append d1_3 (all_append d1_4 (all_append d1_5 (all_append d1_6 (all_append d1_7 (all_append d1_8 (all_append d1_9 (all_append d1_10 d1_11)))))))))) (by decide +kernel)

def g2_1 : List (ℕ × List ℕ) := decodeGroup [0x1c060140400c022, 0x70180501003020021, 0x70180501003008021, 0x1c060140400c02020020, 0x70180501003008081, 0x1c060140400c02020080, 0x701805010030200a1, 0x701805010030080a1, 0x1c060140400c020200a0, 0x70180501003008431, 0x1c060140400c02020430, 0x1c0601404008032]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_1 : ∀ m ∈ g2_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_1 all_nil (by decide +kernel)

def g2_2 : List (ℕ × List ℕ) := decodeGroup [0x70180501002020031, 0x7018050100200c031, 0x1c060140400803020030, 0x7018050100200c081, 0x1c060140400803020080, 0x70180501002020091, 0x7018050100200c091, 0x1c060140400803020090, 0x7018050100200c431, 0x1c060140400803020430, 0x70180500c02010541, 0x1c060140300804020540]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_2 : ∀ m ∈ g2_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_2 all_nil (by decide +kernel)

def g2_3 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02010551, 0x1c060140300804020550, 0x70180500c02010561, 0x1c060140300804020560, 0x70180500c02010571, 0x1c060140300804020570, 0x70180400c02014581, 0x1c060100300805020580, 0x70180400c02014591, 0x1c060100300805020590, 0x70180400c020145a1, 0x1c0601003008050205a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_3 : ∀ m ∈ g2_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_3 all_nil (by decide +kernel)

def g2_4 : List (ℕ × List ℕ) := decodeGroup [0x70180400c020145b1, 0x1c0601003008050205b0, 0x1c05010030085c2, 0x70140400c020205c1, 0x70140400c020185c1, 0x1c0501003008060205c0, 0x70140400c020185d1, 0x1c0501003008060205d0, 0x1c05010030085e2, 0x70140400c020205e1, 0x70140400c020185e1, 0x1c0501003008060205e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_4 : ∀ m ∈ g2_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_4 all_nil (by decide +kernel)

def g2_5 : List (ℕ × List ℕ) := decodeGroup [0x70140400c020185f1, 0x1c0501003008060205f0, 0x180501003008602, 0x60140400c02020601, 0x60140400c0201c601, 0x18050100300807020600, 0x60140400c0201c611, 0x18050100300807020610, 0x180501003008622, 0x60140400c02020621, 0x60140400c0201c621, 0x18050100300807020620]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_5 : ∀ m ∈ g2_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_5 all_nil (by decide +kernel)

def g2_6 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0201c631, 0x18050100300807020630, 0x70180501008008011, 0x7018050100800c011, 0x1c060140402003008010, 0x1c060140402003008080, 0x70180501008008091, 0x1c060140402003008090, 0x7018050100800c0a1, 0x1c0601404020030080a0, 0x1c0601403020040080b0, 0x1c0601403020040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_6 : ∀ m ∈ g2_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_6 all_nil (by decide +kernel)

def g2_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0601403020040080d0, 0x1c0601403020040080e0, 0x1c0601003020050080f0, 0x1c060100302005008100, 0x1c060100302005008110, 0x1c060100302005008120, 0x1c050100302006008130, 0x70140400c08018141, 0x1c050100302006008140, 0x70140400c08018151, 0x1c050100302006008150, 0x1c050100302006008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_7 : ∀ m ∈ g2_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_7 all_nil (by decide +kernel)

def g2_8 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0801c171, 0x18050100302007008170, 0x18050100302007008180, 0x18050100302007008190, 0x60140400c0801c1a1, 0x180501003020070081a0, 0x1c06014020200400c1b0, 0x1c06014020200400c1c0, 0x1c06014020200400c1d0, 0x1c06014020200400c1e0, 0x1c06010020200500c1f0, 0x1c06010020200500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_8 : ∀ m ∈ g2_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_8 all_nil (by decide +kernel)

def g2_9 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020200500c210, 0x1c06010020200500c220, 0x1c05010020200600c230, 0x1c05010020200600c240, 0x1c05010020200600c250, 0x1c05010020200600c260, 0x1805010020200700c270, 0x1805010020200700c280, 0x1805010020200700c290, 0x1805010020200700c2a0, 0x1c0600c02020050102b0, 0x1c0600c02020050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_9 : ∀ m ∈ g2_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_9 all_nil (by decide +kernel)

def g2_10 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02020050102d0, 0x1c0600c02020050102e0, 0x1c0500c02020060102f0, 0x1c0500c0202006010300, 0x1c0500c0202006010310, 0x1c0500c0202006010320, 0x180500c0202007010330, 0x180500c0202007010340, 0x180500c0202007010350, 0x180500c0202007010360, 0x1c0400c0202006014370, 0x1c0400c0202006014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_10 : ∀ m ∈ g2_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_10 all_nil (by decide +kernel)

def g2_11 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0202006014390, 0x1c0400c02020060143a0, 0x180400c02020070143b0, 0x180400c02020070143c0, 0x180400c02020070143d0, 0x180400c02020070143e0, 0x140400c02020070183f0, 0x140400c0202007018400, 0x140400c0202007018410, 0x140400c0202007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_11 : ∀ m ∈ g2_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_11 all_nil (by decide +kernel)

def g2 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008082]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2 : ∀ m ∈ g2, Dead 8 m.1 m.2 :=
  dead_group (g2_1 ++ (g2_2 ++ (g2_3 ++ (g2_4 ++ (g2_5 ++ (g2_6 ++ (g2_7 ++ (g2_8 ++ (g2_9 ++ (g2_10 ++ g2_11)))))))))) 6 8 g2 (all_append d2_1 (all_append d2_2 (all_append d2_3 (all_append d2_4 (all_append d2_5 (all_append d2_6 (all_append d2_7 (all_append d2_8 (all_append d2_9 (all_append d2_10 d2_11)))))))))) (by decide +kernel)

def g3_1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008091, 0x1c060140400c02024090, 0x1c060140400c022, 0x70180501003024021, 0x70180501003008021, 0x1c060140400c02024020, 0x70180501003008431, 0x1c060140400c02024430, 0x70180501003024011, 0x70180501003008011, 0x1c060140400c02024010, 0x7018050100200c431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_1 : ∀ m ∈ g3_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_1 all_nil (by decide +kernel)

def g3_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060140400803024430, 0x70180501002024081, 0x7018050100200c081, 0x1c060140400803024080, 0x7018050100200c091, 0x1c060140400803024090, 0x1c0601404008032, 0x70180501002024031, 0x7018050100200c031, 0x1c060140400803024030, 0x70180500c02010641, 0x1c060140300804024640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_2 : ∀ m ∈ g3_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_2 all_nil (by decide +kernel)

def g3_3 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02010651, 0x1c060140300804024650, 0x70180500c02010661, 0x1c060140300804024660, 0x70180500c02010671, 0x1c060140300804024670, 0x70180400c02014681, 0x1c060100300805024680, 0x70180400c02014691, 0x1c060100300805024690, 0x70180400c020146a1, 0x1c0601003008050246a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_3 : ∀ m ∈ g3_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_3 all_nil (by decide +kernel)

def g3_4 : List (ℕ × List ℕ) := decodeGroup [0x70180400c020146b1, 0x1c0601003008050246b0, 0x70140400c020186c1, 0x1c0501003008060246c0, 0x70140400c020186d1, 0x1c0501003008060246d0, 0x70140400c020186e1, 0x1c0501003008060246e0, 0x70140400c020186f1, 0x1c0501003008060246f0, 0x60140400c0201c701, 0x18050100300807024700]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_4 : ∀ m ∈ g3_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_4 all_nil (by decide +kernel)

def g3_5 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0201c711, 0x18050100300807024710, 0x60140400c0201c721, 0x18050100300807024720, 0x60140400c0201c731, 0x18050100300807024730, 0x7018050100900c011, 0x1c060140402403008010, 0x70180501009008081, 0x1c060140402403008080, 0x1c060140402403008090, 0x1c06014040240a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_5 : ∀ m ∈ g3_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_5 all_nil (by decide +kernel)

def g3_6 : List (ℕ × List ℕ) := decodeGroup [0x701805010090080a1, 0x7018050100900c0a1, 0x1c0601404024030080a0, 0x1c0601403024040080b0, 0x1c0601403024040080c0, 0x1c0601403024040080d0, 0x1c0601403024040080e0, 0x1c0601003024050080f0, 0x1c060100302405008100, 0x1c060100302405008110, 0x1c060100302405008120, 0x1c050100302406008130]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_6 : ∀ m ∈ g3_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_6 all_nil (by decide +kernel)

def g3_7 : List (ℕ × List ℕ) := decodeGroup [0x70140400c09018141, 0x1c050100302406008140, 0x70140400c09018151, 0x1c050100302406008150, 0x1c050100302406008160, 0x60140400c0901c171, 0x18050100302407008170, 0x18050100302407008180, 0x18050100302407008190, 0x60140400c0901c1a1, 0x180501003024070081a0, 0x1c06014020240400c1b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_7 : ∀ m ∈ g3_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_7 all_nil (by decide +kernel)

def g3_8 : List (ℕ × List ℕ) := decodeGroup [0x1c06014020240400c1c0, 0x1c06014020240400c1d0, 0x1c06014020240400c1e0, 0x1c06010020240500c1f0, 0x1c06010020240500c200, 0x1c06010020240500c210, 0x1c06010020240500c220, 0x1c05010020240600c230, 0x1c05010020240600c240, 0x1c05010020240600c250, 0x1c05010020240600c260, 0x1805010020240700c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_8 : ∀ m ∈ g3_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_8 all_nil (by decide +kernel)

def g3_9 : List (ℕ × List ℕ) := decodeGroup [0x1805010020240700c280, 0x1805010020240700c290, 0x1805010020240700c2a0, 0x1c0600c02024050102b0, 0x1c0600c02024050102c0, 0x1c0600c02024050102d0, 0x1c0600c02024050102e0, 0x1c0500c02024060102f0, 0x1c0500c0202406010300, 0x1c0500c0202406010310, 0x1c0500c0202406010320, 0x180500c0202407010330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_9 : ∀ m ∈ g3_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_9 all_nil (by decide +kernel)

def g3_10 : List (ℕ × List ℕ) := decodeGroup [0x180500c0202407010340, 0x180500c0202407010350, 0x180500c0202407010360, 0x1c0400c0202406014370, 0x1c0400c0202406014380, 0x1c0400c0202406014390, 0x1c0400c02024060143a0, 0x180400c02024070143b0, 0x180400c02024070143c0, 0x180400c02024070143d0, 0x180400c02024070143e0, 0x140400c02024070183f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_10 : ∀ m ∈ g3_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_10 all_nil (by decide +kernel)

def g3_11 : List (ℕ × List ℕ) := decodeGroup [0x140400c0202407018400, 0x140400c0202407018410, 0x140400c0202407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_11 : ∀ m ∈ g3_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_11 all_nil (by decide +kernel)

def g3 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008092]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3 : ∀ m ∈ g3, Dead 8 m.1 m.2 :=
  dead_group (g3_1 ++ (g3_2 ++ (g3_3 ++ (g3_4 ++ (g3_5 ++ (g3_6 ++ (g3_7 ++ (g3_8 ++ (g3_9 ++ (g3_10 ++ g3_11)))))))))) 6 8 g3 (all_append d3_1 (all_append d3_2 (all_append d3_3 (all_append d3_4 (all_append d3_5 (all_append d3_6 (all_append d3_7 (all_append d3_8 (all_append d3_9 (all_append d3_10 d3_11)))))))))) (by decide +kernel)

def g4_1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008431, 0x1c060140400c02028430, 0x70180501003028081, 0x70180501003008081, 0x1c060140400c02028080, 0x701805010030080a1, 0x1c060140400c020280a0, 0x1c060140400c022, 0x70180501003028021, 0x70180501003008021, 0x1c060140400c02028020, 0x7018050100200c0a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_1 : ∀ m ∈ g4_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_1 all_nil (by decide +kernel)

def g4_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0601404008030280a0, 0x1c0601404008032, 0x70180501002028031, 0x7018050100200c031, 0x1c060140400803028030, 0x7018050100200c431, 0x1c060140400803028430, 0x70180501002028011, 0x7018050100200c011, 0x1c060140400803028010, 0x70180500c02010741, 0x1c060140300804028740]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_2 : ∀ m ∈ g4_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_2 all_nil (by decide +kernel)

def g4_3 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02010751, 0x1c060140300804028750, 0x70180500c02010761, 0x1c060140300804028760, 0x70180500c02010771, 0x1c060140300804028770, 0x70180400c02014781, 0x1c060100300805028780, 0x70180400c02014791, 0x1c060100300805028790, 0x70180400c020147a1, 0x1c0601003008050287a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_3 : ∀ m ∈ g4_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_3 all_nil (by decide +kernel)

def g4_4 : List (ℕ × List ℕ) := decodeGroup [0x70180400c020147b1, 0x1c0601003008050287b0, 0x70140400c020187c1, 0x1c0501003008060287c0, 0x70140400c020187d1, 0x1c0501003008060287d0, 0x70140400c020187e1, 0x1c0501003008060287e0, 0x70140400c020187f1, 0x1c0501003008060287f0, 0x60140400c0201c801, 0x18050100300807028800]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_4 : ∀ m ∈ g4_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_4 all_nil (by decide +kernel)

def g4_5 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0201c811, 0x18050100300807028810, 0x60140400c0201c821, 0x18050100300807028820, 0x60140400c0201c831, 0x18050100300807028830, 0x7018050100a008011, 0x1c060140402803008010, 0x7018050100a00c081, 0x1c060140402803008080, 0x1c0601404028092, 0x7018050100a008091]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_5 : ∀ m ∈ g4_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_5 all_nil (by decide +kernel)

def g4_6 : List (ℕ × List ℕ) := decodeGroup [0x7018050100a00c091, 0x1c060140402803008090, 0x1c0601404028030080a0, 0x70180500c0a0100b1, 0x1c0601403028040080b0, 0x1c0601403028040080c0, 0x1c0601403028040080d0, 0x70180500c0a0100e1, 0x1c0601403028040080e0, 0x70180400c0a0140f1, 0x1c0601003028050080f0, 0x1c060100302805008100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_6 : ∀ m ∈ g4_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_6 all_nil (by decide +kernel)

def g4_7 : List (ℕ × List ℕ) := decodeGroup [0x1c060100302805008110, 0x70180400c0a014121, 0x1c060100302805008120, 0x70140400c0a018131, 0x1c050100302806008130, 0x1c050100302806008140, 0x1c050100302806008150, 0x70140400c0a018161, 0x1c050100302806008160, 0x18050100302807008170, 0x60140400c0a01c181, 0x18050100302807008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_7 : ∀ m ∈ g4_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_7 all_nil (by decide +kernel)

def g4_8 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0a01c191, 0x18050100302807008190, 0x180501003028070081a0, 0x1c06014020280400c1b0, 0x1c06014020280400c1c0, 0x1c06014020280400c1d0, 0x1c06014020280400c1e0, 0x1c06010020280500c1f0, 0x1c06010020280500c200, 0x1c06010020280500c210, 0x1c06010020280500c220, 0x1c05010020280600c230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_8 : ∀ m ∈ g4_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_8 all_nil (by decide +kernel)

def g4_9 : List (ℕ × List ℕ) := decodeGroup [0x1c05010020280600c240, 0x1c05010020280600c250, 0x1c05010020280600c260, 0x1805010020280700c270, 0x1805010020280700c280, 0x1805010020280700c290, 0x1805010020280700c2a0, 0x1c0600c02028050102b0, 0x1c0600c02028050102c0, 0x1c0600c02028050102d0, 0x1c0600c02028050102e0, 0x1c0500c02028060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_9 : ∀ m ∈ g4_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_9 all_nil (by decide +kernel)

def g4_10 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0202806010300, 0x1c0500c0202806010310, 0x1c0500c0202806010320, 0x180500c0202807010330, 0x180500c0202807010340, 0x180500c0202807010350, 0x180500c0202807010360, 0x1c0400c0202806014370, 0x1c0400c0202806014380, 0x1c0400c0202806014390, 0x1c0400c02028060143a0, 0x180400c02028070143b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_10 : ∀ m ∈ g4_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_10 all_nil (by decide +kernel)

def g4_11 : List (ℕ × List ℕ) := decodeGroup [0x180400c02028070143c0, 0x180400c02028070143d0, 0x180400c02028070143e0, 0x140400c02028070183f0, 0x140400c0202807018400, 0x140400c0202807018410, 0x140400c0202807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_11 : ∀ m ∈ g4_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_11 all_nil (by decide +kernel)

def g4 : List (ℕ × List ℕ) := decodeGroup [0x701805010030080a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4 : ∀ m ∈ g4, Dead 8 m.1 m.2 :=
  dead_group (g4_1 ++ (g4_2 ++ (g4_3 ++ (g4_4 ++ (g4_5 ++ (g4_6 ++ (g4_7 ++ (g4_8 ++ (g4_9 ++ (g4_10 ++ g4_11)))))))))) 6 8 g4 (all_append d4_1 (all_append d4_2 (all_append d4_3 (all_append d4_4 (all_append d4_5 (all_append d4_6 (all_append d4_7 (all_append d4_8 (all_append d4_9 (all_append d4_10 d4_11)))))))))) (by decide +kernel)

def g5_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080b1, 0x1c06014030100202c0b0, 0x1c0601403010022, 0x70180500c0402c021, 0x70180500c04008021, 0x1c06014030100202c020, 0x70180500c04008431, 0x1c06014030100202c430, 0x70180500c0402c0d1, 0x70180500c040080d1, 0x1c06014030100202c0d0, 0x70180500c020100b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_1 : ∀ m ∈ g5_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_1 all_nil (by decide +kernel)

def g5_2 : List (ℕ × List ℕ) := decodeGroup [0x1c06014030080402c0b0, 0x1c0601403008042, 0x70180500c0202c041, 0x70180500c02010041, 0x1c06014030080402c040, 0x70180500c02010431, 0x1c06014030080402c430, 0x70180500c0202c0e1, 0x70180500c020100e1, 0x1c06014030080402c0e0, 0x7018050100200c441, 0x1c06014040080302c440]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_2 : ∀ m ∈ g5_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_2 all_nil (by decide +kernel)

def g5_3 : List (ℕ × List ℕ) := decodeGroup [0x7018050100200c841, 0x1c06014040080302c840, 0x7018050100200c641, 0x1c06014040080302c640, 0x7018050100200c851, 0x1c06014040080302c850, 0x70180301002014861, 0x1c0600c040080502c860, 0x70180301002014871, 0x1c0600c040080502c870, 0x70180301002014881, 0x1c0600c040080502c880]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_3 : ∀ m ∈ g5_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_3 all_nil (by decide +kernel)

def g5_4 : List (ℕ × List ℕ) := decodeGroup [0x70180301002014891, 0x1c0600c040080502c890, 0x701403010020188a1, 0x1c0500c040080602c8a0, 0x701403010020188b1, 0x1c0500c040080602c8b0, 0x701403010020188c1, 0x1c0500c040080602c8c0, 0x701403010020188d1, 0x1c0500c040080602c8d0, 0x6014030100201c8e1, 0x180500c040080702c8e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_4 : ∀ m ∈ g5_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_4 all_nil (by decide +kernel)

def g5_5 : List (ℕ × List ℕ) := decodeGroup [0x6014030100201c8f1, 0x180500c040080702c8f0, 0x6014030100201c901, 0x180500c040080702c900, 0x6014030100201c911, 0x180500c040080702c910, 0x1c060140302c040080b0, 0x70180500c0b0080c1, 0x70180500c0b0100c1, 0x1c060140302c040080c0, 0x70180500c0b0100d1, 0x1c060140302c040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_5 : ∀ m ∈ g5_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_5 all_nil (by decide +kernel)

def g5_6 : List (ℕ × List ℕ) := decodeGroup [0x70180500c0b0080e1, 0x1c060140302c040080e0, 0x7018050100b00c011, 0x1c060140402c03008010, 0x1c060140402c03008080, 0x1c060140402c03008090, 0x7018050100b00c0a1, 0x1c060140402c030080a0, 0x7018030100b0140f1, 0x1c0600c0402c050080f0, 0x1c0600c0402c05008100, 0x1c0600c0402c05008110]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_6 : ∀ m ∈ g5_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_6 all_nil (by decide +kernel)

def g5_7 : List (ℕ × List ℕ) := decodeGroup [0x7018030100b014121, 0x1c0600c0402c05008120, 0x1c0500c0402c06008130, 0x7014030100b018141, 0x1c0500c0402c06008140, 0x7014030100b018151, 0x1c0500c0402c06008150, 0x1c0500c0402c06008160, 0x6014030100b01c171, 0x180500c0402c07008170, 0x180500c0402c07008180, 0x180500c0402c07008190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_7 : ∀ m ∈ g5_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_7 all_nil (by decide +kernel)

def g5_8 : List (ℕ × List ℕ) := decodeGroup [0x6014030100b01c1a1, 0x180500c0402c070081a0, 0x1c060140202c030101b0, 0x1c060140202c030101c0, 0x1c060140202c030101e0, 0x1c060140202c030101d0, 0x1c0600c0202c050102b0, 0x1c0600c0202c050102c0, 0x1c0600c0202c050102d0, 0x1c0600c0202c050102e0, 0x1c0500c0202c060102f0, 0x1c0500c0202c06010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_8 : ∀ m ∈ g5_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_8 all_nil (by decide +kernel)

def g5_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0202c06010310, 0x1c0500c0202c06010320, 0x180500c0202c07010330, 0x180500c0202c07010340, 0x180500c0202c07010350, 0x180500c0202c07010360, 0x1c060100202c0500c1f0, 0x1c060100202c0500c200, 0x1c060100202c0500c210, 0x1c060100202c0500c220, 0x1c050100202c0600c230, 0x1c050100202c0600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_9 : ∀ m ∈ g5_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_9 all_nil (by decide +kernel)

def g5_10 : List (ℕ × List ℕ) := decodeGroup [0x1c050100202c0600c250, 0x1c050100202c0600c260, 0x18050100202c0700c270, 0x18050100202c0700c280, 0x18050100202c0700c290, 0x18050100202c0700c2a0, 0x1c030100202c06014370, 0x1c030100202c06014380, 0x1c030100202c06014390, 0x1c030100202c060143a0, 0x18030100202c070143b0, 0x18030100202c070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_10 : ∀ m ∈ g5_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_10 all_nil (by decide +kernel)

def g5_11 : List (ℕ × List ℕ) := decodeGroup [0x18030100202c070143d0, 0x18030100202c070143e0, 0x14030100202c070183f0, 0x14030100202c07018400, 0x14030100202c07018410, 0x14030100202c07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_11 : ∀ m ∈ g5_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_11 all_nil (by decide +kernel)

def g5 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5 : ∀ m ∈ g5, Dead 8 m.1 m.2 :=
  dead_group (g5_1 ++ (g5_2 ++ (g5_3 ++ (g5_4 ++ (g5_5 ++ (g5_6 ++ (g5_7 ++ (g5_8 ++ (g5_9 ++ (g5_10 ++ g5_11)))))))))) 6 8 g5 (all_append d5_1 (all_append d5_2 (all_append d5_3 (all_append d5_4 (all_append d5_5 (all_append d5_6 (all_append d5_7 (all_append d5_8 (all_append d5_9 (all_append d5_10 d5_11)))))))))) (by decide +kernel)

def g6_1 : List (ℕ × List ℕ) := decodeGroup [0x1c0601403010022, 0x70180500c04030021, 0x70180500c04008021, 0x1c060140301002030020, 0x70180500c040080c1, 0x1c0601403010020300c0, 0x70180500c040300e1, 0x70180500c040080e1, 0x1c0601403010020300e0, 0x70180500c04008431, 0x1c060140301002030430, 0x1c0601403008042]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_1 : ∀ m ∈ g6_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_1 all_nil (by decide +kernel)

def g6_2 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02030041, 0x70180500c02010041, 0x1c060140300804030040, 0x70180500c020100c1, 0x1c0601403008040300c0, 0x70180500c020300d1, 0x70180500c020100d1, 0x1c0601403008040300d0, 0x70180500c02010431, 0x1c060140300804030430, 0x7018050100200c921, 0x1c060140400803030920]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_2 : ∀ m ∈ g6_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_2 all_nil (by decide +kernel)

def g6_3 : List (ℕ × List ℕ) := decodeGroup [0x7018050100200c551, 0x1c060140400803030550, 0x7018050100200c931, 0x1c060140400803030930, 0x7018050100200c761, 0x1c060140400803030760, 0x70180301002014941, 0x1c0600c0400805030940, 0x70180301002014951, 0x1c0600c0400805030950, 0x70180301002014961, 0x1c0600c0400805030960]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_3 : ∀ m ∈ g6_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_3 all_nil (by decide +kernel)

def g6_4 : List (ℕ × List ℕ) := decodeGroup [0x70180301002014971, 0x1c0600c0400805030970, 0x70140301002018981, 0x1c0500c0400806030980, 0x70140301002018991, 0x1c0500c0400806030990, 0x701403010020189a1, 0x1c0500c04008060309a0, 0x701403010020189b1, 0x1c0500c04008060309b0, 0x6014030100201c9c1, 0x180500c04008070309c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_4 : ∀ m ∈ g6_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_4 all_nil (by decide +kernel)

def g6_5 : List (ℕ × List ℕ) := decodeGroup [0x6014030100201c9d1, 0x180500c04008070309d0, 0x6014030100201c9e1, 0x180500c04008070309e0, 0x6014030100201c9f1, 0x180500c04008070309f0, 0x70180500c0c0080b1, 0x70180500c0c0100b1, 0x1c0601403030040080b0, 0x1c0601403030040080c0, 0x70180500c0c0080d1, 0x1c0601403030040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_5 : ∀ m ∈ g6_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_5 all_nil (by decide +kernel)

def g6_6 : List (ℕ × List ℕ) := decodeGroup [0x70180500c0c0100e1, 0x1c0601403030040080e0, 0x1c060140403003008010, 0x1c060140403003008080, 0x1c060140403003008090, 0x1c0601404030030080a0, 0x1c0600c04030050080f0, 0x1c0600c0403005008100, 0x1c0600c0403005008110, 0x1c0600c0403005008120, 0x1c0500c0403006008130, 0x1c0500c0403006008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_6 : ∀ m ∈ g6_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_6 all_nil (by decide +kernel)

def g6_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0403006008150, 0x1c0500c0403006008160, 0x180500c0403007008170, 0x180500c0403007008180, 0x180500c0403007008190, 0x180500c04030070081a0, 0x1c0601402030030101b0, 0x1c0601402030030101c0, 0x1c0601402030030101e0, 0x1c0601402030030101d0, 0x1c0600c02030050102b0, 0x1c0600c02030050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_7 : ∀ m ∈ g6_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_7 all_nil (by decide +kernel)

def g6_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02030050102d0, 0x1c0600c02030050102e0, 0x1c0500c02030060102f0, 0x1c0500c0203006010300, 0x1c0500c0203006010310, 0x1c0500c0203006010320, 0x180500c0203007010330, 0x180500c0203007010340, 0x180500c0203007010350, 0x180500c0203007010360, 0x1c06010020300500c1f0, 0x1c06010020300500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_8 : ∀ m ∈ g6_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_8 all_nil (by decide +kernel)

def g6_9 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020300500c210, 0x1c06010020300500c220, 0x1c05010020300600c230, 0x1c05010020300600c240, 0x1c05010020300600c250, 0x1c05010020300600c260, 0x1805010020300700c270, 0x1805010020300700c280, 0x1805010020300700c290, 0x1805010020300700c2a0, 0x1c030100203006014370, 0x1c030100203006014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_9 : ∀ m ∈ g6_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_9 all_nil (by decide +kernel)

def g6_10 : List (ℕ × List ℕ) := decodeGroup [0x1c030100203006014390, 0x1c0301002030060143a0, 0x180301002030070143b0, 0x180301002030070143c0, 0x180301002030070143d0, 0x180301002030070143e0, 0x140301002030070183f0, 0x14030100203007018400, 0x14030100203007018410, 0x14030100203007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_10 : ∀ m ∈ g6_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_10 all_nil (by decide +kernel)

def g6 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6 : ∀ m ∈ g6, Dead 8 m.1 m.2 :=
  dead_group (g6_1 ++ (g6_2 ++ (g6_3 ++ (g6_4 ++ (g6_5 ++ (g6_6 ++ (g6_7 ++ (g6_8 ++ (g6_9 ++ g6_10))))))))) 6 8 g6 (all_append d6_1 (all_append d6_2 (all_append d6_3 (all_append d6_4 (all_append d6_5 (all_append d6_6 (all_append d6_7 (all_append d6_8 (all_append d6_9 d6_10))))))))) (by decide +kernel)

def g7_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080d1, 0x1c0601403010020340d0, 0x1c0601403010022, 0x70180500c04034021, 0x70180500c04008021, 0x1c060140301002034020, 0x70180500c04008431, 0x1c060140301002034430, 0x70180500c040340b1, 0x70180500c040080b1, 0x1c0601403010020340b0, 0x70180500c02010431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_1 : ∀ m ∈ g7_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_1 all_nil (by decide +kernel)

def g7_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060140300804034430, 0x70180500c020340c1, 0x70180500c020100c1, 0x1c0601403008040340c0, 0x70180500c020100d1, 0x1c0601403008040340d0, 0x1c0601403008042, 0x70180500c02034041, 0x70180500c02010041, 0x1c060140300804034040, 0x7018050100200c461, 0x1c060140400803034460]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_2 : ∀ m ∈ g7_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_2 all_nil (by decide +kernel)

def g7_3 : List (ℕ × List ℕ) := decodeGroup [0x7018050100200ca01, 0x1c060140400803034a00, 0x7018050100200c661, 0x1c060140400803034660, 0x7018050100200ca11, 0x1c060140400803034a10, 0x70180301002014a21, 0x1c0600c0400805034a20, 0x70180301002014a31, 0x1c0600c0400805034a30, 0x70180301002014a41, 0x1c0600c0400805034a40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_3 : ∀ m ∈ g7_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_3 all_nil (by decide +kernel)

def g7_4 : List (ℕ × List ℕ) := decodeGroup [0x70180301002014a51, 0x1c0600c0400805034a50, 0x70140301002018a61, 0x1c0500c0400806034a60, 0x1c0500c04008a72, 0x70140301002034a71, 0x70140301002018a71, 0x1c0500c0400806034a70, 0x70140301002018a81, 0x1c0500c0400806034a80, 0x1c0500c04008a92, 0x70140301002034a91]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_4 : ∀ m ∈ g7_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_4 all_nil (by decide +kernel)

def g7_5 : List (ℕ × List ℕ) := decodeGroup [0x70140301002018a91, 0x1c0500c0400806034a90, 0x6014030100201caa1, 0x180500c0400807034aa0, 0x6014030100201cab1, 0x180500c0400807034ab0, 0x6014030100201cac1, 0x180500c0400807034ac0, 0x6014030100201cad1, 0x180500c0400807034ad0, 0x70180500c0d0100b1, 0x1c0601403034040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_5 : ∀ m ∈ g7_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_5 all_nil (by decide +kernel)

def g7_6 : List (ℕ × List ℕ) := decodeGroup [0x70180500c0d0080c1, 0x1c0601403034040080c0, 0x1c0601403034040080d0, 0x1c06014030340e2, 0x70180500c0d0080e1, 0x70180500c0d0100e1, 0x1c0601403034040080e0, 0x1c060140403403008010, 0x1c060140403403008080, 0x1c060140403403008090, 0x1c0601404034030080a0, 0x1c0600c04034050080f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_6 : ∀ m ∈ g7_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_6 all_nil (by decide +kernel)

def g7_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c0403405008100, 0x1c0600c0403405008110, 0x1c0600c0403405008120, 0x1c0500c0403406008130, 0x1c0500c0403406008140, 0x1c0500c0403406008150, 0x1c0500c0403406008160, 0x180500c0403407008170, 0x180500c0403407008180, 0x180500c0403407008190, 0x180500c04034070081a0, 0x1c0601402034030101b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_7 : ∀ m ∈ g7_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_7 all_nil (by decide +kernel)

def g7_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0601402034030101c0, 0x1c0601402034030101e0, 0x1c0601402034030101d0, 0x1c0600c02034050102b0, 0x1c0600c02034050102c0, 0x1c0600c02034050102d0, 0x1c0600c02034050102e0, 0x1c0500c02034060102f0, 0x1c0500c0203406010300, 0x1c0500c0203406010310, 0x1c0500c0203406010320, 0x180500c0203407010330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_8 : ∀ m ∈ g7_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_8 all_nil (by decide +kernel)

def g7_9 : List (ℕ × List ℕ) := decodeGroup [0x180500c0203407010340, 0x180500c0203407010350, 0x180500c0203407010360, 0x1c06010020340500c1f0, 0x1c06010020340500c200, 0x1c06010020340500c210, 0x1c06010020340500c220, 0x1c05010020340600c230, 0x1c05010020340600c240, 0x1c05010020340600c250, 0x1c05010020340600c260, 0x1805010020340700c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_9 : ∀ m ∈ g7_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_9 all_nil (by decide +kernel)

def g7_10 : List (ℕ × List ℕ) := decodeGroup [0x1805010020340700c280, 0x1805010020340700c290, 0x1805010020340700c2a0, 0x1c030100203406014370, 0x1c030100203406014380, 0x1c030100203406014390, 0x1c0301002034060143a0, 0x180301002034070143b0, 0x180301002034070143c0, 0x180301002034070143d0, 0x180301002034070143e0, 0x140301002034070183f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_10 : ∀ m ∈ g7_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_10 all_nil (by decide +kernel)

def g7_11 : List (ℕ × List ℕ) := decodeGroup [0x14030100203407018400, 0x14030100203407018410, 0x14030100203407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_11 : ∀ m ∈ g7_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_11 all_nil (by decide +kernel)

def g7 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7 : ∀ m ∈ g7, Dead 8 m.1 m.2 :=
  dead_group (g7_1 ++ (g7_2 ++ (g7_3 ++ (g7_4 ++ (g7_5 ++ (g7_6 ++ (g7_7 ++ (g7_8 ++ (g7_9 ++ (g7_10 ++ g7_11)))))))))) 6 8 g7 (all_append d7_1 (all_append d7_2 (all_append d7_3 (all_append d7_4 (all_append d7_5 (all_append d7_6 (all_append d7_7 (all_append d7_8 (all_append d7_9 (all_append d7_10 d7_11)))))))))) (by decide +kernel)

def g8_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c04008431, 0x1c060140301002038430, 0x70180500c040380c1, 0x70180500c040080c1, 0x1c0601403010020380c0, 0x70180500c040080e1, 0x1c0601403010020380e0, 0x1c0601403010022, 0x70180500c04038021, 0x70180500c04008021, 0x1c060140301002038020, 0x70180500c020100e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_1 : ∀ m ∈ g8_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_1 all_nil (by decide +kernel)

def g8_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0601403008040380e0, 0x1c0601403008042, 0x70180500c02038041, 0x70180500c02010041, 0x1c060140300804038040, 0x70180500c02010431, 0x1c060140300804038430, 0x70180500c020380b1, 0x70180500c020100b1, 0x1c0601403008040380b0, 0x7018050100200c741, 0x1c060140400803038740]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_2 : ∀ m ∈ g8_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_2 all_nil (by decide +kernel)

def g8_3 : List (ℕ × List ℕ) := decodeGroup [0x7018050100200cae1, 0x1c060140400803038ae0, 0x7018050100200c571, 0x1c060140400803038570, 0x7018050100200caf1, 0x1c060140400803038af0, 0x70180301002014b01, 0x1c0600c0400805038b00, 0x1c0600c04008b12, 0x70180301002038b11, 0x70180301002014b11, 0x1c0600c0400805038b10]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_3 : ∀ m ∈ g8_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_3 all_nil (by decide +kernel)

def g8_4 : List (ℕ × List ℕ) := decodeGroup [0x70180301002014b21, 0x1c0600c0400805038b20, 0x1c0600c04008b32, 0x70180301002038b31, 0x70180301002014b31, 0x1c0600c0400805038b30, 0x70140301002018b41, 0x1c0500c0400806038b40, 0x70140301002018b51, 0x1c0500c0400806038b50, 0x70140301002018b61, 0x1c0500c0400806038b60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_4 : ∀ m ∈ g8_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_4 all_nil (by decide +kernel)

def g8_5 : List (ℕ × List ℕ) := decodeGroup [0x70140301002018b71, 0x1c0500c0400806038b70, 0x6014030100201cb81, 0x180500c0400807038b80, 0x6014030100201cb91, 0x180500c0400807038b90, 0x6014030100201cba1, 0x180500c0400807038ba0, 0x6014030100201cbb1, 0x180500c0400807038bb0, 0x70180500c0e0080b1, 0x1c0601403038040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_5 : ∀ m ∈ g8_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_5 all_nil (by decide +kernel)

def g8_6 : List (ℕ × List ℕ) := decodeGroup [0x70180500c0e0100c1, 0x1c0601403038040080c0, 0x1c06014030380d2, 0x70180500c0e0080d1, 0x70180500c0e0100d1, 0x1c0601403038040080d0, 0x1c0601403038040080e0, 0x7018050100e00c011, 0x1c060140403803008010, 0x1c060140403803008080, 0x1c060140403803008090, 0x7018050100e00c0a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_6 : ∀ m ∈ g8_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_6 all_nil (by decide +kernel)

def g8_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0601404038030080a0, 0x7018030100e0140f1, 0x1c0600c04038050080f0, 0x1c0600c0403805008100, 0x1c0600c0403805008110, 0x7018030100e014121, 0x1c0600c0403805008120, 0x1c0500c0403806008130, 0x7014030100e018141, 0x1c0500c0403806008140, 0x7014030100e018151, 0x1c0500c0403806008150]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_7 : ∀ m ∈ g8_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_7 all_nil (by decide +kernel)

def g8_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0403806008160, 0x6014030100e01c171, 0x180500c0403807008170, 0x180500c0403807008180, 0x180500c0403807008190, 0x6014030100e01c1a1, 0x180500c04038070081a0, 0x1c0601402038030101b0, 0x1c0601402038030101c0, 0x1c0601402038030101e0, 0x1c0601402038030101d0, 0x1c0600c02038050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_8 : ∀ m ∈ g8_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_8 all_nil (by decide +kernel)

def g8_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02038050102c0, 0x1c0600c02038050102d0, 0x1c0600c02038050102e0, 0x1c0500c02038060102f0, 0x1c0500c0203806010300, 0x1c0500c0203806010310, 0x1c0500c0203806010320, 0x180500c0203807010330, 0x180500c0203807010340, 0x180500c0203807010350, 0x180500c0203807010360, 0x1c06010020380500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_9 : ∀ m ∈ g8_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_9 all_nil (by decide +kernel)

def g8_10 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020380500c200, 0x1c06010020380500c210, 0x1c06010020380500c220, 0x1c05010020380600c230, 0x1c05010020380600c240, 0x1c05010020380600c250, 0x1c05010020380600c260, 0x1805010020380700c270, 0x1805010020380700c280, 0x1805010020380700c290, 0x1805010020380700c2a0, 0x1c030100203806014370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_10 : ∀ m ∈ g8_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_10 all_nil (by decide +kernel)

def g8_11 : List (ℕ × List ℕ) := decodeGroup [0x1c030100203806014380, 0x1c030100203806014390, 0x1c0301002038060143a0, 0x180301002038070143b0, 0x180301002038070143c0, 0x180301002038070143d0, 0x180301002038070143e0, 0x140301002038070183f0, 0x14030100203807018400, 0x14030100203807018410, 0x14030100203807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_11 : ∀ m ∈ g8_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_11 all_nil (by decide +kernel)

def g8 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8 : ∀ m ∈ g8, Dead 8 m.1 m.2 :=
  dead_group (g8_1 ++ (g8_2 ++ (g8_3 ++ (g8_4 ++ (g8_5 ++ (g8_6 ++ (g8_7 ++ (g8_8 ++ (g8_9 ++ (g8_10 ++ g8_11)))))))))) 6 8 g8 (all_append d8_1 (all_append d8_2 (all_append d8_3 (all_append d8_4 (all_append d8_5 (all_append d8_6 (all_append d8_7 (all_append d8_8 (all_append d8_9 (all_append d8_10 d8_11)))))))))) (by decide +kernel)

def g9_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400c050080f1, 0x1c06010030140203c0f0, 0x1c0601003014022, 0x70180400c0503c021, 0x70180400c05008021, 0x1c06010030140203c020, 0x70180400c05008431, 0x1c06010030140203c430, 0x70180400c0503c111, 0x70180400c05008111, 0x1c06010030140203c110, 0x70180400c020140f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_1 : ∀ m ∈ g9_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_1 all_nil (by decide +kernel)

def g9_2 : List (ℕ × List ℕ) := decodeGroup [0x1c06010030080503c0f0, 0x1c0601003008052, 0x70180400c0203c051, 0x70180400c02014051, 0x1c06010030080503c050, 0x70180400c02014431, 0x1c06010030080503c430, 0x70180400c0203c121, 0x70180400c02014121, 0x1c06010030080503c120, 0x7018040140200c481, 0x1c06010050080303c480]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_2 : ∀ m ∈ g9_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_2 all_nil (by decide +kernel)

def g9_3 : List (ℕ × List ℕ) := decodeGroup [0x7018040140200cbc1, 0x1c06010050080303cbc0, 0x7018040140200c681, 0x1c06010050080303c680, 0x7018040140200cbd1, 0x1c06010050080303cbd0, 0x70180301402010861, 0x1c0600c050080403c860, 0x70180301402010be1, 0x1c0600c050080403cbe0, 0x70180301402010a21, 0x1c0600c050080403ca20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_3 : ∀ m ∈ g9_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_3 all_nil (by decide +kernel)

def g9_4 : List (ℕ × List ℕ) := decodeGroup [0x70180301402010bf1, 0x1c0600c050080403cbf0, 0x70100301402018c01, 0x1c0400c050080603cc00, 0x70100301402018c11, 0x1c0400c050080603cc10, 0x70100301402018c21, 0x1c0400c050080603cc20, 0x70100301402018c31, 0x1c0400c050080603cc30, 0x6010030140201cc41, 0x180400c050080703cc40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_4 : ∀ m ∈ g9_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_4 all_nil (by decide +kernel)

def g9_5 : List (ℕ × List ℕ) := decodeGroup [0x6010030140201cc51, 0x180400c050080703cc50, 0x6010030140201cc61, 0x180400c050080703cc60, 0x6010030140201cc71, 0x180400c050080703cc70, 0x1c060100303c050080f0, 0x70180400c0f008101, 0x70180400c0f014101, 0x1c060100303c05008100, 0x70180400c0f014111, 0x1c060100303c05008110]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_5 : ∀ m ∈ g9_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_5 all_nil (by decide +kernel)

def g9_6 : List (ℕ × List ℕ) := decodeGroup [0x70180400c0f008121, 0x1c060100303c05008120, 0x7018040140f00c011, 0x1c060100503c03008010, 0x1c060100503c03008080, 0x1c060100503c03008090, 0x7018040140f00c0a1, 0x1c060100503c030080a0, 0x7018030140f0100b1, 0x1c0600c0503c040080b0, 0x1c0600c0503c040080c0, 0x1c0600c0503c040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_6 : ∀ m ∈ g9_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_6 all_nil (by decide +kernel)

def g9_7 : List (ℕ × List ℕ) := decodeGroup [0x7018030140f0100e1, 0x1c0600c0503c040080e0, 0x1c0400c0503c06008130, 0x7010030140f018141, 0x1c0400c0503c06008140, 0x7010030140f018151, 0x1c0400c0503c06008150, 0x1c0400c0503c06008160, 0x6010030140f01c171, 0x180400c0503c07008170, 0x180400c0503c07008180, 0x180400c0503c07008190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_7 : ∀ m ∈ g9_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_7 all_nil (by decide +kernel)

def g9_8 : List (ℕ × List ℕ) := decodeGroup [0x6010030140f01c1a1, 0x180400c0503c070081a0, 0x1c060100203c030141f0, 0x1c060100203c03014200, 0x1c060100203c03014220, 0x1c060100203c03014210, 0x1c0600c0203c040142b0, 0x7018030080f0102c1, 0x1c0600c0203c040142c0, 0x7018030080f0102e1, 0x1c0600c0203c040142e0, 0x1c0600c0203c040142d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_8 : ∀ m ∈ g9_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_8 all_nil (by decide +kernel)

def g9_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0203c06014370, 0x1c0400c0203c06014380, 0x1c0400c0203c06014390, 0x1c0400c0203c060143a0, 0x180400c0203c070143b0, 0x180400c0203c070143c0, 0x180400c0203c070143d0, 0x180400c0203c070143e0, 0x1c060140203c0400c1b0, 0x1c060140203c0400c1c0, 0x1c060140203c0400c1d0, 0x1c060140203c0400c1e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_9 : ∀ m ∈ g9_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_9 all_nil (by decide +kernel)

def g9_10 : List (ℕ × List ℕ) := decodeGroup [0x1c040140203c0600c230, 0x1c040140203c0600c240, 0x1c040140203c0600c250, 0x1c040140203c0600c260, 0x18040140203c0700c270, 0x18040140203c0700c280, 0x18040140203c0700c290, 0x18040140203c0700c2a0, 0x1c030140203c060102f0, 0x1c030140203c06010300, 0x1c030140203c06010310, 0x1c030140203c06010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_10 : ∀ m ∈ g9_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_10 all_nil (by decide +kernel)

def g9_11 : List (ℕ × List ℕ) := decodeGroup [0x18030140203c07010330, 0x18030140203c07010340, 0x18030140203c07010350, 0x18030140203c07010360, 0x10030140203c070183f0, 0x10030140203c07018400, 0x10030140203c07018410, 0x10030140203c07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_11 : ∀ m ∈ g9_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_11 all_nil (by decide +kernel)

def g9 : List (ℕ × List ℕ) := decodeGroup [0x70180400c050080f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9 : ∀ m ∈ g9, Dead 8 m.1 m.2 :=
  dead_group (g9_1 ++ (g9_2 ++ (g9_3 ++ (g9_4 ++ (g9_5 ++ (g9_6 ++ (g9_7 ++ (g9_8 ++ (g9_9 ++ (g9_10 ++ g9_11)))))))))) 6 8 g9 (all_append d9_1 (all_append d9_2 (all_append d9_3 (all_append d9_4 (all_append d9_5 (all_append d9_6 (all_append d9_7 (all_append d9_8 (all_append d9_9 (all_append d9_10 d9_11)))))))))) (by decide +kernel)

def g10_1 : List (ℕ × List ℕ) := decodeGroup [0x1c0601003014022, 0x70180400c05040021, 0x70180400c05008021, 0x1c060100301402040020, 0x70180400c05008101, 0x1c060100301402040100, 0x70180400c05040121, 0x70180400c05008121, 0x1c060100301402040120, 0x70180400c05008431, 0x1c060100301402040430, 0x1c0601003008052]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_1 : ∀ m ∈ g10_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_1 all_nil (by decide +kernel)

def g10_2 : List (ℕ × List ℕ) := decodeGroup [0x70180400c02040051, 0x70180400c02014051, 0x1c060100300805040050, 0x70180400c02014101, 0x1c060100300805040100, 0x70180400c02040111, 0x70180400c02014111, 0x1c060100300805040110, 0x70180400c02014431, 0x1c060100300805040430, 0x7018040140200cc81, 0x1c060100500803040c80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_2 : ∀ m ∈ g10_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_2 all_nil (by decide +kernel)

def g10_3 : List (ℕ × List ℕ) := decodeGroup [0x7018040140200c591, 0x1c060100500803040590, 0x7018040140200cc91, 0x1c060100500803040c90, 0x7018040140200c7a1, 0x1c0601005008030407a0, 0x70180301402010ca1, 0x1c0600c0500804040ca0, 0x70180301402010951, 0x1c0600c0500804040950, 0x70180301402010cb1, 0x1c0600c0500804040cb0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_3 : ∀ m ∈ g10_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_3 all_nil (by decide +kernel)

def g10_4 : List (ℕ × List ℕ) := decodeGroup [0x70180301402010b21, 0x1c0600c0500804040b20, 0x70100301402018cc1, 0x1c0400c0500806040cc0, 0x70100301402018cd1, 0x1c0400c0500806040cd0, 0x70100301402018ce1, 0x1c0400c0500806040ce0, 0x70100301402018cf1, 0x1c0400c0500806040cf0, 0x6010030140201cd01, 0x180400c0500807040d00]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_4 : ∀ m ∈ g10_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_4 all_nil (by decide +kernel)

def g10_5 : List (ℕ × List ℕ) := decodeGroup [0x6010030140201cd11, 0x180400c0500807040d10, 0x6010030140201cd21, 0x180400c0500807040d20, 0x6010030140201cd31, 0x180400c0500807040d30, 0x70180400c100080f1, 0x70180400c100140f1, 0x1c0601003040050080f0, 0x1c060100304005008100, 0x70180400c10008111, 0x1c060100304005008110]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_5 : ∀ m ∈ g10_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_5 all_nil (by decide +kernel)

def g10_6 : List (ℕ × List ℕ) := decodeGroup [0x70180400c10014121, 0x1c060100304005008120, 0x1c060100504003008010, 0x1c060100504003008080, 0x1c060100504003008090, 0x1c0601005040030080a0, 0x1c0600c05040040080b0, 0x1c0600c05040040080c0, 0x1c0600c05040040080d0, 0x1c0600c05040040080e0, 0x1c0400c0504006008130, 0x1c0400c0504006008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_6 : ∀ m ∈ g10_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_6 all_nil (by decide +kernel)

def g10_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0504006008150, 0x1c0400c0504006008160, 0x180400c0504007008170, 0x180400c0504007008180, 0x180400c0504007008190, 0x180400c05040070081a0, 0x1c0601002040030141f0, 0x1c060100204003014200, 0x1c060100204003014220, 0x1c060100204003014210, 0x1c0600c02040040142b0, 0x1c0600c02040040142c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_7 : ∀ m ∈ g10_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_7 all_nil (by decide +kernel)

def g10_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02040040142e0, 0x1c0600c02040040142d0, 0x1c0400c0204006014370, 0x1c0400c0204006014380, 0x1c0400c0204006014390, 0x1c0400c02040060143a0, 0x180400c02040070143b0, 0x180400c02040070143c0, 0x180400c02040070143d0, 0x180400c02040070143e0, 0x1c06014020400400c1b0, 0x1c06014020400400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_8 : ∀ m ∈ g10_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_8 all_nil (by decide +kernel)

def g10_9 : List (ℕ × List ℕ) := decodeGroup [0x1c06014020400400c1d0, 0x1c06014020400400c1e0, 0x1c04014020400600c230, 0x1c04014020400600c240, 0x1c04014020400600c250, 0x1c04014020400600c260, 0x1804014020400700c270, 0x1804014020400700c280, 0x1804014020400700c290, 0x1804014020400700c2a0, 0x1c0301402040060102f0, 0x1c030140204006010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_9 : ∀ m ∈ g10_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_9 all_nil (by decide +kernel)

def g10_10 : List (ℕ × List ℕ) := decodeGroup [0x1c030140204006010310, 0x1c030140204006010320, 0x18030140204007010330, 0x18030140204007010340, 0x18030140204007010350, 0x18030140204007010360, 0x100301402040070183f0, 0x10030140204007018400, 0x10030140204007018410, 0x10030140204007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_10 : ∀ m ∈ g10_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_10 all_nil (by decide +kernel)

def g10 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008102]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10 : ∀ m ∈ g10, Dead 8 m.1 m.2 :=
  dead_group (g10_1 ++ (g10_2 ++ (g10_3 ++ (g10_4 ++ (g10_5 ++ (g10_6 ++ (g10_7 ++ (g10_8 ++ (g10_9 ++ g10_10))))))))) 6 8 g10 (all_append d10_1 (all_append d10_2 (all_append d10_3 (all_append d10_4 (all_append d10_5 (all_append d10_6 (all_append d10_7 (all_append d10_8 (all_append d10_9 d10_10))))))))) (by decide +kernel)

def g11_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008111, 0x1c060100301402044110, 0x1c0601003014022, 0x70180400c05044021, 0x70180400c05008021, 0x1c060100301402044020, 0x70180400c05008431, 0x1c060100301402044430, 0x70180400c050440f1, 0x70180400c050080f1, 0x1c0601003014020440f0, 0x70180400c02014431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_1 : ∀ m ∈ g11_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_1 all_nil (by decide +kernel)

def g11_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060100300805044430, 0x70180400c02044101, 0x70180400c02014101, 0x1c060100300805044100, 0x70180400c02014111, 0x1c060100300805044110, 0x1c0601003008052, 0x70180400c02044051, 0x70180400c02014051, 0x1c060100300805044050, 0x7018040140200c4a1, 0x1c0601005008030444a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_2 : ∀ m ∈ g11_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_2 all_nil (by decide +kernel)

def g11_3 : List (ℕ × List ℕ) := decodeGroup [0x7018040140200cd41, 0x1c060100500803044d40, 0x7018040140200c6a1, 0x1c0601005008030446a0, 0x7018040140200cd51, 0x1c060100500803044d50, 0x70180301402010881, 0x1c0600c0500804044880, 0x70180301402010d61, 0x1c0600c0500804044d60, 0x70180301402010a41, 0x1c0600c0500804044a40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_3 : ∀ m ∈ g11_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_3 all_nil (by decide +kernel)

def g11_4 : List (ℕ × List ℕ) := decodeGroup [0x70180301402010d71, 0x1c0600c0500804044d70, 0x70100301402018d81, 0x1c0400c0500806044d80, 0x1c0400c05008d92, 0x70100301402044d91, 0x70100301402018d91, 0x1c0400c0500806044d90, 0x70100301402018da1, 0x1c0400c0500806044da0, 0x1c0400c05008db2, 0x70100301402044db1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_4 : ∀ m ∈ g11_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_4 all_nil (by decide +kernel)

def g11_5 : List (ℕ × List ℕ) := decodeGroup [0x70100301402018db1, 0x1c0400c0500806044db0, 0x6010030140201cdc1, 0x180400c0500807044dc0, 0x6010030140201cdd1, 0x180400c0500807044dd0, 0x6010030140201cde1, 0x180400c0500807044de0, 0x6010030140201cdf1, 0x180400c0500807044df0, 0x70180400c110140f1, 0x1c0601003044050080f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_5 : ∀ m ∈ g11_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_5 all_nil (by decide +kernel)

def g11_6 : List (ℕ × List ℕ) := decodeGroup [0x70180400c11008101, 0x1c060100304405008100, 0x1c060100304405008110, 0x70180400c11008121, 0x70180400c11014121, 0x1c060100304405008120, 0x1c060100504403008010, 0x1c060100504403008080, 0x1c060100504403008090, 0x1c0601005044030080a0, 0x1c0600c05044040080b0, 0x1c0600c05044040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_6 : ∀ m ∈ g11_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_6 all_nil (by decide +kernel)

def g11_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c05044040080d0, 0x1c0600c05044040080e0, 0x1c0400c0504406008130, 0x1c0400c0504406008140, 0x1c0400c0504406008150, 0x1c0400c0504406008160, 0x180400c0504407008170, 0x180400c0504407008180, 0x180400c0504407008190, 0x180400c05044070081a0, 0x1c0601002044030141f0, 0x1c060100204403014200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_7 : ∀ m ∈ g11_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_7 all_nil (by decide +kernel)

def g11_8 : List (ℕ × List ℕ) := decodeGroup [0x1c060100204403014220, 0x1c060100204403014210, 0x1c0600c02044040142b0, 0x701803008110102c1, 0x1c0600c02044040142c0, 0x701803008110102e1, 0x1c0600c02044040142e0, 0x1c0600c02044040142d0, 0x1c0400c0204406014370, 0x1c0400c0204406014380, 0x1c0400c0204406014390, 0x1c0400c02044060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_8 : ∀ m ∈ g11_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_8 all_nil (by decide +kernel)

def g11_9 : List (ℕ × List ℕ) := decodeGroup [0x180400c02044070143b0, 0x180400c02044070143c0, 0x180400c02044070143d0, 0x180400c02044070143e0, 0x1c06014020440400c1b0, 0x1c06014020440400c1c0, 0x1c06014020440400c1d0, 0x1c06014020440400c1e0, 0x1c04014020440600c230, 0x1c04014020440600c240, 0x1c04014020440600c250, 0x1c04014020440600c260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_9 : ∀ m ∈ g11_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_9 all_nil (by decide +kernel)

def g11_10 : List (ℕ × List ℕ) := decodeGroup [0x1804014020440700c270, 0x1804014020440700c280, 0x1804014020440700c290, 0x1804014020440700c2a0, 0x1c0301402044060102f0, 0x1c030140204406010300, 0x1c030140204406010310, 0x1c030140204406010320, 0x18030140204407010330, 0x18030140204407010340, 0x18030140204407010350, 0x18030140204407010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_10 : ∀ m ∈ g11_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_10 all_nil (by decide +kernel)

def g11_11 : List (ℕ × List ℕ) := decodeGroup [0x100301402044070183f0, 0x10030140204407018400, 0x10030140204407018410, 0x10030140204407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_11 : ∀ m ∈ g11_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_11 all_nil (by decide +kernel)

def g11 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008112]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11 : ∀ m ∈ g11, Dead 8 m.1 m.2 :=
  dead_group (g11_1 ++ (g11_2 ++ (g11_3 ++ (g11_4 ++ (g11_5 ++ (g11_6 ++ (g11_7 ++ (g11_8 ++ (g11_9 ++ (g11_10 ++ g11_11)))))))))) 6 8 g11 (all_append d11_1 (all_append d11_2 (all_append d11_3 (all_append d11_4 (all_append d11_5 (all_append d11_6 (all_append d11_7 (all_append d11_8 (all_append d11_9 (all_append d11_10 d11_11)))))))))) (by decide +kernel)

def g12_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008431, 0x1c060100301402048430, 0x70180400c05048101, 0x70180400c05008101, 0x1c060100301402048100, 0x70180400c05008121, 0x1c060100301402048120, 0x1c0601003014022, 0x70180400c05048021, 0x70180400c05008021, 0x1c060100301402048020, 0x70180400c02014121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_1 : ∀ m ∈ g12_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_1 all_nil (by decide +kernel)

def g12_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060100300805048120, 0x1c0601003008052, 0x70180400c02048051, 0x70180400c02014051, 0x1c060100300805048050, 0x70180400c02014431, 0x1c060100300805048430, 0x70180400c020480f1, 0x70180400c020140f1, 0x1c0601003008050480f0, 0x7018040140200c781, 0x1c060100500803048780]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_2 : ∀ m ∈ g12_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_2 all_nil (by decide +kernel)

def g12_3 : List (ℕ × List ℕ) := decodeGroup [0x7018040140200ce01, 0x1c060100500803048e00, 0x7018040140200c5b1, 0x1c0601005008030485b0, 0x7018040140200ce11, 0x1c060100500803048e10, 0x70180301402010b01, 0x1c0600c0500804048b00, 0x70180301402010e21, 0x1c0600c0500804048e20, 0x70180301402010971, 0x1c0600c0500804048970]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_3 : ∀ m ∈ g12_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_3 all_nil (by decide +kernel)

def g12_4 : List (ℕ × List ℕ) := decodeGroup [0x70180301402010e31, 0x1c0600c0500804048e30, 0x70100301402018e41, 0x1c0400c0500806048e40, 0x70100301402018e51, 0x1c0400c0500806048e50, 0x70100301402018e61, 0x1c0400c0500806048e60, 0x70100301402018e71, 0x1c0400c0500806048e70, 0x6010030140201ce81, 0x180400c0500807048e80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_4 : ∀ m ∈ g12_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_4 all_nil (by decide +kernel)

def g12_5 : List (ℕ × List ℕ) := decodeGroup [0x6010030140201ce91, 0x180400c0500807048e90, 0x6010030140201cea1, 0x180400c0500807048ea0, 0x6010030140201ceb1, 0x180400c0500807048eb0, 0x70180400c120080f1, 0x1c0601003048050080f0, 0x70180400c12014101, 0x1c060100304805008100, 0x70180400c12008111, 0x70180400c12014111]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_5 : ∀ m ∈ g12_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_5 all_nil (by decide +kernel)

def g12_6 : List (ℕ × List ℕ) := decodeGroup [0x1c060100304805008110, 0x1c060100304805008120, 0x7018040141200c011, 0x1c060100504803008010, 0x1c060100504803008080, 0x1c060100504803008090, 0x7018040141200c0a1, 0x1c0601005048030080a0, 0x701803014120100b1, 0x1c0600c05048040080b0, 0x1c0600c05048040080c0, 0x1c0600c05048040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_6 : ∀ m ∈ g12_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_6 all_nil (by decide +kernel)

def g12_7 : List (ℕ × List ℕ) := decodeGroup [0x701803014120100e1, 0x1c0600c05048040080e0, 0x1c0400c0504806008130, 0x70100301412018141, 0x1c0400c0504806008140, 0x70100301412018151, 0x1c0400c0504806008150, 0x1c0400c0504806008160, 0x6010030141201c171, 0x180400c0504807008170, 0x180400c0504807008180, 0x180400c0504807008190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_7 : ∀ m ∈ g12_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_7 all_nil (by decide +kernel)

def g12_8 : List (ℕ × List ℕ) := decodeGroup [0x6010030141201c1a1, 0x180400c05048070081a0, 0x1c0601002048030141f0, 0x1c060100204803014200, 0x1c060100204803014220, 0x1c060100204803014210, 0x1c0600c02048040142b0, 0x1c0600c02048040142c0, 0x1c0600c02048040142e0, 0x1c0600c02048040142d0, 0x1c0400c0204806014370, 0x1c0400c0204806014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_8 : ∀ m ∈ g12_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_8 all_nil (by decide +kernel)

def g12_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0204806014390, 0x1c0400c02048060143a0, 0x180400c02048070143b0, 0x180400c02048070143c0, 0x180400c02048070143d0, 0x180400c02048070143e0, 0x1c06014020480400c1b0, 0x1c06014020480400c1c0, 0x1c06014020480400c1d0, 0x1c06014020480400c1e0, 0x1c04014020480600c230, 0x1c04014020480600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_9 : ∀ m ∈ g12_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_9 all_nil (by decide +kernel)

def g12_10 : List (ℕ × List ℕ) := decodeGroup [0x1c04014020480600c250, 0x1c04014020480600c260, 0x1804014020480700c270, 0x1804014020480700c280, 0x1804014020480700c290, 0x1804014020480700c2a0, 0x1c0301402048060102f0, 0x1c030140204806010300, 0x1c030140204806010310, 0x1c030140204806010320, 0x18030140204807010330, 0x18030140204807010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_10 : ∀ m ∈ g12_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_10 all_nil (by decide +kernel)

def g12_11 : List (ℕ × List ℕ) := decodeGroup [0x18030140204807010350, 0x18030140204807010360, 0x100301402048070183f0, 0x10030140204807018400, 0x10030140204807018410, 0x10030140204807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_11 : ∀ m ∈ g12_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_11 all_nil (by decide +kernel)

def g12 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008122]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12 : ∀ m ∈ g12, Dead 8 m.1 m.2 :=
  dead_group (g12_1 ++ (g12_2 ++ (g12_3 ++ (g12_4 ++ (g12_5 ++ (g12_6 ++ (g12_7 ++ (g12_8 ++ (g12_9 ++ (g12_10 ++ g12_11)))))))))) 6 8 g12 (all_append d12_1 (all_append d12_2 (all_append d12_3 (all_append d12_4 (all_append d12_5 (all_append d12_6 (all_append d12_7 (all_append d12_8 (all_append d12_9 (all_append d12_10 d12_11)))))))))) (by decide +kernel)

def g13_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008131, 0x1c05010030180204c130, 0x1c0501003018022, 0x70140400c0604c021, 0x70140400c06008021, 0x1c05010030180204c020, 0x70140400c06008431, 0x1c05010030180204c430, 0x70140400c0604c151, 0x70140400c06008151, 0x1c05010030180204c150, 0x70140400c02018131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_1 : ∀ m ∈ g13_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_1 all_nil (by decide +kernel)

def g13_2 : List (ℕ × List ℕ) := decodeGroup [0x1c05010030080604c130, 0x1c0501003008062, 0x70140400c0204c061, 0x70140400c02018061, 0x1c05010030080604c060, 0x70140400c02018431, 0x1c05010030080604c430, 0x70140400c0204c161, 0x70140400c02018161, 0x1c05010030080604c160, 0x7014040180200c4c1, 0x1c05010060080304c4c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_2 : ∀ m ∈ g13_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_2 all_nil (by decide +kernel)

def g13_3 : List (ℕ × List ℕ) := decodeGroup [0x7014040180200cec1, 0x1c05010060080304cec0, 0x7014040180200c6c1, 0x1c05010060080304c6c0, 0x7014040180200ced1, 0x1c05010060080304ced0, 0x701403018020108a1, 0x1c0500c060080404c8a0, 0x70140301802010ee1, 0x1c0500c060080404cee0, 0x70140301802010a61, 0x1c0500c060080404ca60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_3 : ∀ m ∈ g13_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_3 all_nil (by decide +kernel)

def g13_4 : List (ℕ × List ℕ) := decodeGroup [0x70140301802010ef1, 0x1c0500c060080404cef0, 0x70100301802014c01, 0x1c0400c060080504cc00, 0x70100301802014f01, 0x1c0400c060080504cf00, 0x70100301802014d81, 0x1c0400c060080504cd80, 0x70100301802014f11, 0x1c0400c060080504cf10, 0x5010030180201cf21, 0x140400c060080704cf20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_4 : ∀ m ∈ g13_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_4 all_nil (by decide +kernel)

def g13_5 : List (ℕ × List ℕ) := decodeGroup [0x5010030180201cf31, 0x140400c060080704cf30, 0x5010030180201cf41, 0x140400c060080704cf40, 0x5010030180201cf51, 0x140400c060080704cf50, 0x1c050100304c06008130, 0x1c050100304c142, 0x70140400c13008141, 0x70140400c13018141, 0x1c050100304c06008140, 0x70140400c13018151]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_5 : ∀ m ∈ g13_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_5 all_nil (by decide +kernel)

def g13_6 : List (ℕ × List ℕ) := decodeGroup [0x1c050100304c06008150, 0x70140400c13008161, 0x1c050100304c06008160, 0x7014040181300c011, 0x1c050100604c03008010, 0x1c050100604c03008080, 0x1c050100604c03008090, 0x7014040181300c0a1, 0x1c050100604c030080a0, 0x1c0500c0604c040080b0, 0x1c0500c0604c040080c0, 0x1c0500c0604c040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_6 : ∀ m ∈ g13_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_6 all_nil (by decide +kernel)

def g13_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0604c040080e0, 0x1c0400c0604c050080f0, 0x1c0400c0604c05008100, 0x1c0400c0604c05008110, 0x1c0400c0604c05008120, 0x5010030181301c171, 0x140400c0604c07008170, 0x140400c0604c07008180, 0x140400c0604c07008190, 0x5010030181301c1a1, 0x140400c0604c070081a0, 0x7014040081300c231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_7 : ∀ m ∈ g13_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_7 all_nil (by decide +kernel)

def g13_8 : List (ℕ × List ℕ) := decodeGroup [0x1c050100204c03018230, 0x1c050100204c03018240, 0x1c050100204c03018260, 0x7014040081300c251, 0x1c050100204c03018250, 0x1c0500c0204c040182f0, 0x1c0500c0204c04018300, 0x1c0500c0204c04018320, 0x1c0500c0204c04018310, 0x1c0400c0204c05018370, 0x1c0400c0204c05018380, 0x1c0400c0204c050183a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_8 : ∀ m ∈ g13_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_8 all_nil (by decide +kernel)

def g13_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0204c05018390, 0x5010030081301c3f1, 0x140400c0204c070183f0, 0x140400c0204c07018400, 0x140400c0204c07018410, 0x5010030081301c421, 0x140400c0204c07018420, 0x1c050180204c0400c1b0, 0x1c050180204c0400c1c0, 0x1c050180204c0400c1d0, 0x1c050180204c0400c1e0, 0x1c040180204c0500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_9 : ∀ m ∈ g13_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_9 all_nil (by decide +kernel)

def g13_10 : List (ℕ × List ℕ) := decodeGroup [0x1c040180204c0500c200, 0x1c040180204c0500c210, 0x1c040180204c0500c220, 0x14040180204c0700c270, 0x14040180204c0700c280, 0x14040180204c0700c290, 0x14040180204c0700c2a0, 0x1c030180204c050102b0, 0x1c030180204c050102c0, 0x1c030180204c050102d0, 0x1c030180204c050102e0, 0x14030180204c07010330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_10 : ∀ m ∈ g13_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_10 all_nil (by decide +kernel)

def g13_11 : List (ℕ × List ℕ) := decodeGroup [0x14030180204c07010340, 0x14030180204c07010350, 0x14030180204c07010360, 0x10030180204c070143b0, 0x10030180204c070143c0, 0x10030180204c070143d0, 0x10030180204c070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_11 : ∀ m ∈ g13_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_11 all_nil (by decide +kernel)

def g13 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008132]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13 : ∀ m ∈ g13, Dead 8 m.1 m.2 :=
  dead_group (g13_1 ++ (g13_2 ++ (g13_3 ++ (g13_4 ++ (g13_5 ++ (g13_6 ++ (g13_7 ++ (g13_8 ++ (g13_9 ++ (g13_10 ++ g13_11)))))))))) 6 8 g13 (all_append d13_1 (all_append d13_2 (all_append d13_3 (all_append d13_4 (all_append d13_5 (all_append d13_6 (all_append d13_7 (all_append d13_8 (all_append d13_9 (all_append d13_10 d13_11)))))))))) (by decide +kernel)

def g14_1 : List (ℕ × List ℕ) := decodeGroup [0x1c0501003018022, 0x70140400c06050021, 0x70140400c06008021, 0x1c050100301802050020, 0x70140400c06008141, 0x1c050100301802050140, 0x70140400c06050161, 0x70140400c06008161, 0x1c050100301802050160, 0x70140400c06008431, 0x1c050100301802050430, 0x1c0501003008062]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_1 : ∀ m ∈ g14_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_1 all_nil (by decide +kernel)

def g14_2 : List (ℕ × List ℕ) := decodeGroup [0x70140400c02050061, 0x70140400c02018061, 0x1c050100300806050060, 0x70140400c02018141, 0x1c050100300806050140, 0x70140400c02050151, 0x70140400c02018151, 0x1c050100300806050150, 0x70140400c02018431, 0x1c050100300806050430, 0x7014040180200cf61, 0x1c050100600803050f60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_2 : ∀ m ∈ g14_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_2 all_nil (by decide +kernel)

def g14_3 : List (ℕ × List ℕ) := decodeGroup [0x7014040180200c5d1, 0x1c0501006008030505d0, 0x7014040180200cf71, 0x1c050100600803050f70, 0x7014040180200c7e1, 0x1c0501006008030507e0, 0x70140301802010f81, 0x1c0500c0600804050f80, 0x70140301802010991, 0x1c0500c0600804050990, 0x70140301802010f91, 0x1c0500c0600804050f90]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_3 : ∀ m ∈ g14_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_3 all_nil (by decide +kernel)

def g14_4 : List (ℕ × List ℕ) := decodeGroup [0x70140301802010b61, 0x1c0500c0600804050b60, 0x70100301802014fa1, 0x1c0400c0600805050fa0, 0x70100301802014cd1, 0x1c0400c0600805050cd0, 0x70100301802014fb1, 0x1c0400c0600805050fb0, 0x70100301802014e61, 0x1c0400c0600805050e60, 0x140400c06008fc2, 0x50100301802050fc1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_4 : ∀ m ∈ g14_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_4 all_nil (by decide +kernel)

def g14_5 : List (ℕ × List ℕ) := decodeGroup [0x5010030180201cfc1, 0x140400c0600807050fc0, 0x5010030180201cfd1, 0x140400c0600807050fd0, 0x140400c06008fe2, 0x50100301802050fe1, 0x5010030180201cfe1, 0x140400c0600807050fe0, 0x5010030180201cff1, 0x140400c0600807050ff0, 0x1c0501003050132, 0x70140400c14008131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_5 : ∀ m ∈ g14_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_5 all_nil (by decide +kernel)

def g14_6 : List (ℕ × List ℕ) := decodeGroup [0x70140400c14018131, 0x1c050100305006008130, 0x1c050100305006008140, 0x70140400c14008151, 0x1c050100305006008150, 0x70140400c14018161, 0x1c050100305006008160, 0x1c050100605003008010, 0x7014040181400c081, 0x1c050100605003008080, 0x7014040181400c091, 0x1c050100605003008090]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_6 : ∀ m ∈ g14_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_6 all_nil (by decide +kernel)

def g14_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0501006050030080a0, 0x701403018140100b1, 0x1c0500c06050040080b0, 0x1c0500c06050040080c0, 0x1c0500c06050040080d0, 0x701403018140100e1, 0x1c0500c06050040080e0, 0x701003018140140f1, 0x1c0400c06050050080f0, 0x1c0400c0605005008100, 0x1c0400c0605005008110, 0x70100301814014121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_7 : ∀ m ∈ g14_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_7 all_nil (by decide +kernel)

def g14_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0605005008120, 0x140400c0605007008170, 0x5010030181401c181, 0x140400c0605007008180, 0x5010030181401c191, 0x140400c0605007008190, 0x140400c06050070081a0, 0x1c050100205003018230, 0x7014040081400c241, 0x1c050100205003018240, 0x7014040081400c261, 0x1c050100205003018260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_8 : ∀ m ∈ g14_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_8 all_nil (by decide +kernel)

def g14_9 : List (ℕ × List ℕ) := decodeGroup [0x1c050100205003018250, 0x701403008140102f1, 0x1c0500c02050040182f0, 0x1c0500c0205004018300, 0x1c0500c0205004018320, 0x70140300814010311, 0x1c0500c0205004018310, 0x70100300814014371, 0x1c0400c0205005018370, 0x1c0400c0205005018380, 0x1c0400c02050050183a0, 0x70100300814014391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_9 : ∀ m ∈ g14_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_9 all_nil (by decide +kernel)

def g14_10 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0205005018390, 0x140400c02050070183f0, 0x5010030081401c401, 0x140400c0205007018400, 0x5010030081401c411, 0x140400c0205007018410, 0x140400c0205007018420, 0x1c05018020500400c1b0, 0x1c05018020500400c1c0, 0x1c05018020500400c1d0, 0x1c05018020500400c1e0, 0x1c04018020500500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_10 : ∀ m ∈ g14_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_10 all_nil (by decide +kernel)

def g14_11 : List (ℕ × List ℕ) := decodeGroup [0x1c04018020500500c200, 0x1c04018020500500c210, 0x1c04018020500500c220, 0x1404018020500700c270, 0x1404018020500700c280, 0x1404018020500700c290, 0x1404018020500700c2a0, 0x1c0301802050050102b0, 0x1c0301802050050102c0, 0x1c0301802050050102d0, 0x1c0301802050050102e0, 0x14030180205007010330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_11 : ∀ m ∈ g14_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_11 all_nil (by decide +kernel)

def g14_12 : List (ℕ × List ℕ) := decodeGroup [0x14030180205007010340, 0x14030180205007010350, 0x14030180205007010360, 0x100301802050070143b0, 0x100301802050070143c0, 0x100301802050070143d0, 0x100301802050070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_12 : ∀ m ∈ g14_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_12 all_nil (by decide +kernel)

def g14 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008142]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14 : ∀ m ∈ g14, Dead 8 m.1 m.2 :=
  dead_group (g14_1 ++ (g14_2 ++ (g14_3 ++ (g14_4 ++ (g14_5 ++ (g14_6 ++ (g14_7 ++ (g14_8 ++ (g14_9 ++ (g14_10 ++ (g14_11 ++ g14_12))))))))))) 6 8 g14 (all_append d14_1 (all_append d14_2 (all_append d14_3 (all_append d14_4 (all_append d14_5 (all_append d14_6 (all_append d14_7 (all_append d14_8 (all_append d14_9 (all_append d14_10 (all_append d14_11 d14_12))))))))))) (by decide +kernel)

def g15_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008151, 0x1c050100301802054150, 0x1c0501003018022, 0x70140400c06054021, 0x70140400c06008021, 0x1c050100301802054020, 0x70140400c06008431, 0x1c050100301802054430, 0x70140400c06054131, 0x70140400c06008131, 0x1c050100301802054130, 0x70140400c02018431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_1 : ∀ m ∈ g15_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_1 all_nil (by decide +kernel)

def g15_2 : List (ℕ × List ℕ) := decodeGroup [0x1c050100300806054430, 0x70140400c02054141, 0x70140400c02018141, 0x1c050100300806054140, 0x70140400c02018151, 0x1c050100300806054150, 0x1c0501003008062, 0x70140400c02054061, 0x70140400c02018061, 0x1c050100300806054060, 0x7014040180200c4e1, 0x1c0501006008030544e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_2 : ∀ m ∈ g15_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_2 all_nil (by decide +kernel)

def g15_3 : List (ℕ × List ℕ) := decodeGroup [0x7014040180200d001, 0x1c050100600803055000, 0x7014040180200c6e1, 0x1c0501006008030546e0, 0x7014040180200d011, 0x1c050100600803055010, 0x701403018020108c1, 0x1c0500c06008040548c0, 0x70140301802011021, 0x1c0500c0600804055020, 0x70140301802010a81, 0x1c0500c0600804054a80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_3 : ∀ m ∈ g15_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_3 all_nil (by decide +kernel)

def g15_4 : List (ℕ × List ℕ) := decodeGroup [0x70140301802011031, 0x1c0500c0600804055030, 0x70100301802014c21, 0x1c0400c0600805054c20, 0x70100301802015041, 0x1c0400c0600805055040, 0x70100301802014da1, 0x1c0400c0600805054da0, 0x70100301802015051, 0x1c0400c0600805055050, 0x5010030180201d061, 0x140400c0600807055060]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_4 : ∀ m ∈ g15_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_4 all_nil (by decide +kernel)

def g15_5 : List (ℕ × List ℕ) := decodeGroup [0x5010030180201d071, 0x140400c0600807055070, 0x5010030180201d081, 0x140400c0600807055080, 0x5010030180201d091, 0x140400c0600807055090, 0x70140400c15018131, 0x1c050100305406008130, 0x70140400c15008141, 0x1c050100305406008140, 0x1c050100305406008150, 0x1c0501003054162]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_5 : ∀ m ∈ g15_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_5 all_nil (by decide +kernel)

def g15_6 : List (ℕ × List ℕ) := decodeGroup [0x70140400c15008161, 0x70140400c15018161, 0x1c050100305406008160, 0x1c050100605403008010, 0x7014040181500c081, 0x1c050100605403008080, 0x7014040181500c091, 0x1c050100605403008090, 0x1c0501006054030080a0, 0x701403018150100b1, 0x1c0500c06054040080b0, 0x1c0500c06054040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_6 : ∀ m ∈ g15_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_6 all_nil (by decide +kernel)

def g15_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c06054040080d0, 0x701403018150100e1, 0x1c0500c06054040080e0, 0x701003018150140f1, 0x1c0400c06054050080f0, 0x1c0400c0605405008100, 0x1c0400c0605405008110, 0x70100301815014121, 0x1c0400c0605405008120, 0x140400c0605407008170, 0x5010030181501c181, 0x140400c0605407008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_7 : ∀ m ∈ g15_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_7 all_nil (by decide +kernel)

def g15_8 : List (ℕ × List ℕ) := decodeGroup [0x5010030181501c191, 0x140400c0605407008190, 0x140400c06054070081a0, 0x7014040081500c231, 0x1c050100205403018230, 0x1c050100205403018240, 0x1c050100205403018260, 0x7014040081500c251, 0x1c050100205403018250, 0x1c0500c02054040182f0, 0x1c0500c0205404018300, 0x1c0500c0205404018320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_8 : ∀ m ∈ g15_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_8 all_nil (by decide +kernel)

def g15_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0205404018310, 0x1c0400c0205405018370, 0x1c0400c0205405018380, 0x1c0400c02054050183a0, 0x1c0400c0205405018390, 0x5010030081501c3f1, 0x140400c02054070183f0, 0x140400c0205407018400, 0x140400c0205407018410, 0x5010030081501c421, 0x140400c0205407018420, 0x1c05018020540400c1b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_9 : ∀ m ∈ g15_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_9 all_nil (by decide +kernel)

def g15_10 : List (ℕ × List ℕ) := decodeGroup [0x1c05018020540400c1c0, 0x1c05018020540400c1d0, 0x1c05018020540400c1e0, 0x1c04018020540500c1f0, 0x1c04018020540500c200, 0x1c04018020540500c210, 0x1c04018020540500c220, 0x1404018020540700c270, 0x1404018020540700c280, 0x1404018020540700c290, 0x1404018020540700c2a0, 0x1c0301802054050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_10 : ∀ m ∈ g15_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_10 all_nil (by decide +kernel)

def g15_11 : List (ℕ × List ℕ) := decodeGroup [0x1c0301802054050102c0, 0x1c0301802054050102d0, 0x1c0301802054050102e0, 0x14030180205407010330, 0x14030180205407010340, 0x14030180205407010350, 0x14030180205407010360, 0x100301802054070143b0, 0x100301802054070143c0, 0x100301802054070143d0, 0x100301802054070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_11 : ∀ m ∈ g15_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_11 all_nil (by decide +kernel)

def g15 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008152]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15 : ∀ m ∈ g15, Dead 8 m.1 m.2 :=
  dead_group (g15_1 ++ (g15_2 ++ (g15_3 ++ (g15_4 ++ (g15_5 ++ (g15_6 ++ (g15_7 ++ (g15_8 ++ (g15_9 ++ (g15_10 ++ g15_11)))))))))) 6 8 g15 (all_append d15_1 (all_append d15_2 (all_append d15_3 (all_append d15_4 (all_append d15_5 (all_append d15_6 (all_append d15_7 (all_append d15_8 (all_append d15_9 (all_append d15_10 d15_11)))))))))) (by decide +kernel)

def g16_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008431, 0x1c050100301802058430, 0x70140400c06058141, 0x70140400c06008141, 0x1c050100301802058140, 0x70140400c06008161, 0x1c050100301802058160, 0x1c0501003018022, 0x70140400c06058021, 0x70140400c06008021, 0x1c050100301802058020, 0x70140400c02018161]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_1 : ∀ m ∈ g16_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_1 all_nil (by decide +kernel)

def g16_2 : List (ℕ × List ℕ) := decodeGroup [0x1c050100300806058160, 0x1c0501003008062, 0x70140400c02058061, 0x70140400c02018061, 0x1c050100300806058060, 0x70140400c02018431, 0x1c050100300806058430, 0x70140400c02058131, 0x70140400c02018131, 0x1c050100300806058130, 0x7014040180200c7c1, 0x1c0501006008030587c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_2 : ∀ m ∈ g16_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_2 all_nil (by decide +kernel)

def g16_3 : List (ℕ × List ℕ) := decodeGroup [0x7014040180200d0a1, 0x1c0501006008030590a0, 0x7014040180200c5f1, 0x1c0501006008030585f0, 0x7014040180200d0b1, 0x1c0501006008030590b0, 0x70140301802010b41, 0x1c0500c0600804058b40, 0x701403018020110c1, 0x1c0500c06008040590c0, 0x701403018020109b1, 0x1c0500c06008040589b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_3 : ∀ m ∈ g16_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_3 all_nil (by decide +kernel)

def g16_4 : List (ℕ × List ℕ) := decodeGroup [0x701403018020110d1, 0x1c0500c06008040590d0, 0x70100301802014e41, 0x1c0400c0600805058e40, 0x701003018020150e1, 0x1c0400c06008050590e0, 0x70100301802014cf1, 0x1c0400c0600805058cf0, 0x701003018020150f1, 0x1c0400c06008050590f0, 0x5010030180201d101, 0x140400c0600807059100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_4 : ∀ m ∈ g16_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_4 all_nil (by decide +kernel)

def g16_5 : List (ℕ × List ℕ) := decodeGroup [0x5010030180201d111, 0x140400c0600807059110, 0x5010030180201d121, 0x140400c0600807059120, 0x5010030180201d131, 0x140400c0600807059130, 0x70140400c16008131, 0x1c050100305806008130, 0x70140400c16018141, 0x1c050100305806008140, 0x1c0501003058152, 0x70140400c16008151]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_5 : ∀ m ∈ g16_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_5 all_nil (by decide +kernel)

def g16_6 : List (ℕ × List ℕ) := decodeGroup [0x70140400c16018151, 0x1c050100305806008150, 0x1c050100305806008160, 0x7014040181600c011, 0x1c050100605803008010, 0x1c050100605803008080, 0x1c050100605803008090, 0x7014040181600c0a1, 0x1c0501006058030080a0, 0x1c0500c06058040080b0, 0x1c0500c06058040080c0, 0x1c0500c06058040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_6 : ∀ m ∈ g16_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_6 all_nil (by decide +kernel)

def g16_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c06058040080e0, 0x1c0400c06058050080f0, 0x1c0400c0605805008100, 0x1c0400c0605805008110, 0x1c0400c0605805008120, 0x5010030181601c171, 0x140400c0605807008170, 0x140400c0605807008180, 0x140400c0605807008190, 0x5010030181601c1a1, 0x140400c06058070081a0, 0x1c050100205803018230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_7 : ∀ m ∈ g16_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_7 all_nil (by decide +kernel)

def g16_8 : List (ℕ × List ℕ) := decodeGroup [0x7014040081600c241, 0x1c050100205803018240, 0x7014040081600c261, 0x1c050100205803018260, 0x1c050100205803018250, 0x701403008160102f1, 0x1c0500c02058040182f0, 0x1c0500c0205804018300, 0x1c0500c0205804018320, 0x70140300816010311, 0x1c0500c0205804018310, 0x70100300816014371]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_8 : ∀ m ∈ g16_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_8 all_nil (by decide +kernel)

def g16_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0205805018370, 0x1c0400c0205805018380, 0x1c0400c02058050183a0, 0x70100300816014391, 0x1c0400c0205805018390, 0x140400c02058070183f0, 0x5010030081601c401, 0x140400c0205807018400, 0x5010030081601c411, 0x140400c0205807018410, 0x140400c0205807018420, 0x1c05018020580400c1b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_9 : ∀ m ∈ g16_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_9 all_nil (by decide +kernel)

def g16_10 : List (ℕ × List ℕ) := decodeGroup [0x1c05018020580400c1c0, 0x1c05018020580400c1d0, 0x1c05018020580400c1e0, 0x1c04018020580500c1f0, 0x1c04018020580500c200, 0x1c04018020580500c210, 0x1c04018020580500c220, 0x1404018020580700c270, 0x1404018020580700c280, 0x1404018020580700c290, 0x1404018020580700c2a0, 0x1c0301802058050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_10 : ∀ m ∈ g16_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_10 all_nil (by decide +kernel)

def g16_11 : List (ℕ × List ℕ) := decodeGroup [0x1c0301802058050102c0, 0x1c0301802058050102d0, 0x1c0301802058050102e0, 0x14030180205807010330, 0x14030180205807010340, 0x14030180205807010350, 0x14030180205807010360, 0x100301802058070143b0, 0x100301802058070143c0, 0x100301802058070143d0, 0x100301802058070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_11 : ∀ m ∈ g16_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_11 all_nil (by decide +kernel)

def g16 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008162]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16 : ∀ m ∈ g16, Dead 8 m.1 m.2 :=
  dead_group (g16_1 ++ (g16_2 ++ (g16_3 ++ (g16_4 ++ (g16_5 ++ (g16_6 ++ (g16_7 ++ (g16_8 ++ (g16_9 ++ (g16_10 ++ g16_11)))))))))) 6 8 g16 (all_append d16_1 (all_append d16_2 (all_append d16_3 (all_append d16_4 (all_append d16_5 (all_append d16_6 (all_append d16_7 (all_append d16_8 (all_append d16_9 (all_append d16_10 d16_11)))))))))) (by decide +kernel)

def g17_1 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008171, 0x18050100301c0205c170, 0x18050100301c022, 0x60140400c0705c021, 0x60140400c07008021, 0x18050100301c0205c020, 0x60140400c07008431, 0x18050100301c0205c430, 0x60140400c0705c191, 0x60140400c07008191, 0x18050100301c0205c190, 0x60140400c0201c171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_1 : ∀ m ∈ g17_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_1 all_nil (by decide +kernel)

def g17_2 : List (ℕ × List ℕ) := decodeGroup [0x1805010030080705c170, 0x180501003008072, 0x60140400c0205c071, 0x60140400c0201c071, 0x1805010030080705c070, 0x60140400c0201c431, 0x1805010030080705c430, 0x60140400c0205c1a1, 0x60140400c0201c1a1, 0x1805010030080705c1a0, 0x60140401c0200c501, 0x1805010070080305c500]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_2 : ∀ m ∈ g17_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_2 all_nil (by decide +kernel)

def g17_3 : List (ℕ × List ℕ) := decodeGroup [0x60140401c0200d141, 0x1805010070080305d140, 0x60140401c0200c701, 0x1805010070080305c700, 0x60140401c0200d151, 0x1805010070080305d150, 0x60140301c020108e1, 0x180500c070080405c8e0, 0x60140301c02011161, 0x180500c070080405d160, 0x60140301c02010aa1, 0x180500c070080405caa0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_3 : ∀ m ∈ g17_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_3 all_nil (by decide +kernel)

def g17_4 : List (ℕ × List ℕ) := decodeGroup [0x60140301c02011171, 0x180500c070080405d170, 0x60100301c02014c41, 0x180400c070080505cc40, 0x60100301c02015181, 0x180400c070080505d180, 0x60100301c02014dc1, 0x180400c070080505cdc0, 0x60100301c02015191, 0x180400c070080505d190, 0x50100301c02018f21, 0x140400c070080605cf20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_4 : ∀ m ∈ g17_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_4 all_nil (by decide +kernel)

def g17_5 : List (ℕ × List ℕ) := decodeGroup [0x140400c070091a2, 0x50100301c0205d1a1, 0x50100301c020191a1, 0x140400c070080605d1a0, 0x50100301c02019061, 0x140400c070080605d060, 0x140400c070091b2, 0x50100301c0205d1b1, 0x50100301c020191b1, 0x140400c070080605d1b0, 0x18050100305c07008170, 0x18050100305c182]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_5 : ∀ m ∈ g17_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_5 all_nil (by decide +kernel)

def g17_6 : List (ℕ × List ℕ) := decodeGroup [0x60140400c17008181, 0x60140400c1701c181, 0x18050100305c07008180, 0x60140400c1701c191, 0x18050100305c07008190, 0x60140400c170081a1, 0x18050100305c070081a0, 0x18050100705c03008010, 0x60140401c1700c081, 0x18050100705c03008080, 0x60140401c1700c091, 0x18050100705c03008090]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_6 : ∀ m ∈ g17_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_6 all_nil (by decide +kernel)

def g17_7 : List (ℕ × List ℕ) := decodeGroup [0x18050100705c030080a0, 0x60140301c170100b1, 0x180500c0705c040080b0, 0x180500c0705c040080c0, 0x180500c0705c040080d0, 0x60140301c170100e1, 0x180500c0705c040080e0, 0x60100301c170140f1, 0x180400c0705c050080f0, 0x180400c0705c05008100, 0x180400c0705c05008110, 0x60100301c17014121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_7 : ∀ m ∈ g17_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_7 all_nil (by decide +kernel)

def g17_8 : List (ℕ × List ℕ) := decodeGroup [0x180400c0705c05008120, 0x50100301c17018131, 0x140400c0705c06008130, 0x140400c0705c06008140, 0x140400c0705c06008150, 0x50100301c17018161, 0x140400c0705c06008160, 0x6014040081700c271, 0x18050100205c0301c270, 0x18050100205c0301c280, 0x18050100205c0301c2a0, 0x6014040081700c291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_8 : ∀ m ∈ g17_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_8 all_nil (by decide +kernel)

def g17_9 : List (ℕ × List ℕ) := decodeGroup [0x18050100205c0301c290, 0x180500c0205c0401c330, 0x180500c0205c0401c340, 0x180500c0205c0401c360, 0x180500c0205c0401c350, 0x180400c0205c0501c3b0, 0x180400c0205c0501c3c0, 0x180400c0205c0501c3e0, 0x180400c0205c0501c3d0, 0x501003008170183f1, 0x140400c0205c0601c3f0, 0x140400c0205c0601c400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_9 : ∀ m ∈ g17_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_9 all_nil (by decide +kernel)

def g17_10 : List (ℕ × List ℕ) := decodeGroup [0x140400c0205c0601c420, 0x50100300817018411, 0x140400c0205c0601c410, 0x180501c0205c0400c1b0, 0x180501c0205c0400c1c0, 0x180501c0205c0400c1d0, 0x180501c0205c0400c1e0, 0x180401c0205c0500c1f0, 0x180401c0205c0500c200, 0x180401c0205c0500c210, 0x180401c0205c0500c220, 0x140401c0205c0600c230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_10 : ∀ m ∈ g17_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_10 all_nil (by decide +kernel)

def g17_11 : List (ℕ × List ℕ) := decodeGroup [0x140401c0205c0600c240, 0x140401c0205c0600c250, 0x140401c0205c0600c260, 0x180301c0205c050102b0, 0x180301c0205c050102c0, 0x180301c0205c050102d0, 0x180301c0205c050102e0, 0x140301c0205c060102f0, 0x140301c0205c06010300, 0x140301c0205c06010310, 0x140301c0205c06010320, 0x100301c0205c06014370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_11 : ∀ m ∈ g17_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_11 all_nil (by decide +kernel)

def g17_12 : List (ℕ × List ℕ) := decodeGroup [0x100301c0205c06014380, 0x100301c0205c06014390, 0x100301c0205c060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_12 : ∀ m ∈ g17_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_12 all_nil (by decide +kernel)

def g17 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008172]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17 : ∀ m ∈ g17, Dead 8 m.1 m.2 :=
  dead_group (g17_1 ++ (g17_2 ++ (g17_3 ++ (g17_4 ++ (g17_5 ++ (g17_6 ++ (g17_7 ++ (g17_8 ++ (g17_9 ++ (g17_10 ++ (g17_11 ++ g17_12))))))))))) 6 8 g17 (all_append d17_1 (all_append d17_2 (all_append d17_3 (all_append d17_4 (all_append d17_5 (all_append d17_6 (all_append d17_7 (all_append d17_8 (all_append d17_9 (all_append d17_10 (all_append d17_11 d17_12))))))))))) (by decide +kernel)

def g18_1 : List (ℕ × List ℕ) := decodeGroup [0x18050100301c022, 0x60140400c07060021, 0x60140400c07008021, 0x18050100301c02060020, 0x60140400c07008181, 0x18050100301c02060180, 0x60140400c070601a1, 0x60140400c070081a1, 0x18050100301c020601a0, 0x60140400c07008431, 0x18050100301c02060430, 0x180501003008072]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_1 : ∀ m ∈ g18_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_1 all_nil (by decide +kernel)

def g18_2 : List (ℕ × List ℕ) := decodeGroup [0x60140400c02060071, 0x60140400c0201c071, 0x18050100300807060070, 0x60140400c0201c181, 0x18050100300807060180, 0x60140400c02060191, 0x60140400c0201c191, 0x18050100300807060190, 0x60140400c0201c431, 0x18050100300807060430, 0x60140401c0200d1c1, 0x180501007008030611c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_2 : ∀ m ∈ g18_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_2 all_nil (by decide +kernel)

def g18_3 : List (ℕ × List ℕ) := decodeGroup [0x60140401c0200c611, 0x18050100700803060610, 0x60140401c0200d1d1, 0x180501007008030611d0, 0x60140401c0200c821, 0x18050100700803060820, 0x60140301c020111e1, 0x180500c07008040611e0, 0x60140301c020109d1, 0x180500c07008040609d0, 0x60140301c020111f1, 0x180500c07008040611f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_3 : ∀ m ∈ g18_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_3 all_nil (by decide +kernel)

def g18_4 : List (ℕ × List ℕ) := decodeGroup [0x60140301c02010ba1, 0x180500c0700804060ba0, 0x60100301c02015201, 0x180400c0700805061200, 0x60100301c02014d11, 0x180400c0700805060d10, 0x60100301c02015211, 0x180400c0700805061210, 0x60100301c02014ea1, 0x180400c0700805060ea0, 0x140400c07009222, 0x50100301c02061221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_4 : ∀ m ∈ g18_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_4 all_nil (by decide +kernel)

def g18_5 : List (ℕ × List ℕ) := decodeGroup [0x50100301c02019221, 0x140400c0700806061220, 0x50100301c02018fd1, 0x140400c0700806060fd0, 0x140400c07009232, 0x50100301c02061231, 0x50100301c02019231, 0x140400c0700806061230, 0x50100301c02019121, 0x140400c0700806061120, 0x180501003060172, 0x60140400c18008171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_5 : ∀ m ∈ g18_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_5 all_nil (by decide +kernel)

def g18_6 : List (ℕ × List ℕ) := decodeGroup [0x60140400c1801c171, 0x18050100306007008170, 0x18050100306007008180, 0x60140400c18008191, 0x18050100306007008190, 0x60140400c1801c1a1, 0x180501003060070081a0, 0x60140401c1800c011, 0x18050100706003008010, 0x18050100706003008080, 0x18050100706003008090, 0x60140401c1800c0a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_6 : ∀ m ∈ g18_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_6 all_nil (by decide +kernel)

def g18_7 : List (ℕ × List ℕ) := decodeGroup [0x180501007060030080a0, 0x180500c07060040080b0, 0x180500c07060040080c0, 0x180500c07060040080d0, 0x180500c07060040080e0, 0x180400c07060050080f0, 0x180400c0706005008100, 0x180400c0706005008110, 0x180400c0706005008120, 0x140400c0706006008130, 0x50100301c18018141, 0x140400c0706006008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_7 : ∀ m ∈ g18_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_7 all_nil (by decide +kernel)

def g18_8 : List (ℕ × List ℕ) := decodeGroup [0x50100301c18018151, 0x140400c0706006008150, 0x140400c0706006008160, 0x1805010020600301c270, 0x1805010020600301c280, 0x1805010020600301c2a0, 0x1805010020600301c290, 0x180500c020600401c330, 0x180500c020600401c340, 0x180500c020600401c360, 0x180500c020600401c350, 0x180400c020600501c3b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_8 : ∀ m ∈ g18_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_8 all_nil (by decide +kernel)

def g18_9 : List (ℕ × List ℕ) := decodeGroup [0x180400c020600501c3c0, 0x180400c020600501c3e0, 0x180400c020600501c3d0, 0x140400c020600601c3f0, 0x140400c020600601c400, 0x140400c020600601c420, 0x140400c020600601c410, 0x180501c020600400c1b0, 0x180501c020600400c1c0, 0x180501c020600400c1d0, 0x180501c020600400c1e0, 0x180401c020600500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_9 : ∀ m ∈ g18_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_9 all_nil (by decide +kernel)

def g18_10 : List (ℕ × List ℕ) := decodeGroup [0x180401c020600500c200, 0x180401c020600500c210, 0x180401c020600500c220, 0x140401c020600600c230, 0x140401c020600600c240, 0x140401c020600600c250, 0x140401c020600600c260, 0x180301c02060050102b0, 0x180301c02060050102c0, 0x180301c02060050102d0, 0x180301c02060050102e0, 0x140301c02060060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_10 : ∀ m ∈ g18_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_10 all_nil (by decide +kernel)

def g18_11 : List (ℕ × List ℕ) := decodeGroup [0x140301c0206006010300, 0x140301c0206006010310, 0x140301c0206006010320, 0x100301c0206006014370, 0x100301c0206006014380, 0x100301c0206006014390, 0x100301c02060060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_11 : ∀ m ∈ g18_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_11 all_nil (by decide +kernel)

def g18 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008182]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18 : ∀ m ∈ g18, Dead 8 m.1 m.2 :=
  dead_group (g18_1 ++ (g18_2 ++ (g18_3 ++ (g18_4 ++ (g18_5 ++ (g18_6 ++ (g18_7 ++ (g18_8 ++ (g18_9 ++ (g18_10 ++ g18_11)))))))))) 6 8 g18 (all_append d18_1 (all_append d18_2 (all_append d18_3 (all_append d18_4 (all_append d18_5 (all_append d18_6 (all_append d18_7 (all_append d18_8 (all_append d18_9 (all_append d18_10 d18_11)))))))))) (by decide +kernel)

def g19_1 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008191, 0x18050100301c02064190, 0x18050100301c022, 0x60140400c07064021, 0x60140400c07008021, 0x18050100301c02064020, 0x60140400c07008431, 0x18050100301c02064430, 0x60140400c07064171, 0x60140400c07008171, 0x18050100301c02064170, 0x60140400c0201c431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_1 : ∀ m ∈ g19_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_1 all_nil (by decide +kernel)

def g19_2 : List (ℕ × List ℕ) := decodeGroup [0x18050100300807064430, 0x60140400c02064181, 0x60140400c0201c181, 0x18050100300807064180, 0x60140400c0201c191, 0x18050100300807064190, 0x180501003008072, 0x60140400c02064071, 0x60140400c0201c071, 0x18050100300807064070, 0x60140401c0200c521, 0x18050100700803064520]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_2 : ∀ m ∈ g19_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_2 all_nil (by decide +kernel)

def g19_3 : List (ℕ × List ℕ) := decodeGroup [0x60140401c0200d241, 0x18050100700803065240, 0x60140401c0200c721, 0x18050100700803064720, 0x60140401c0200d251, 0x18050100700803065250, 0x60140301c02010901, 0x180500c0700804064900, 0x60140301c02011261, 0x180500c0700804065260, 0x60140301c02010ac1, 0x180500c0700804064ac0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_3 : ∀ m ∈ g19_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_3 all_nil (by decide +kernel)

def g19_4 : List (ℕ × List ℕ) := decodeGroup [0x60140301c02011271, 0x180500c0700804065270, 0x60100301c02014c61, 0x180400c0700805064c60, 0x60100301c02015281, 0x180400c0700805065280, 0x60100301c02014de1, 0x180400c0700805064de0, 0x60100301c02015291, 0x180400c0700805065290, 0x50100301c02018f41, 0x140400c0700806064f40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_4 : ∀ m ∈ g19_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_4 all_nil (by decide +kernel)

def g19_5 : List (ℕ × List ℕ) := decodeGroup [0x50100301c020192a1, 0x140400c07008060652a0, 0x50100301c02019081, 0x140400c0700806065080, 0x50100301c020192b1, 0x140400c07008060652b0, 0x60140400c1901c171, 0x18050100306407008170, 0x60140400c19008181, 0x18050100306407008180, 0x18050100306407008190, 0x60140400c190081a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_5 : ∀ m ∈ g19_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_5 all_nil (by decide +kernel)

def g19_6 : List (ℕ × List ℕ) := decodeGroup [0x60140400c1901c1a1, 0x180501003064070081a0, 0x60140401c1900c011, 0x18050100706403008010, 0x18050100706403008080, 0x18050100706403008090, 0x60140401c1900c0a1, 0x180501007064030080a0, 0x180500c07064040080b0, 0x180500c07064040080c0, 0x180500c07064040080d0, 0x180500c07064040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_6 : ∀ m ∈ g19_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_6 all_nil (by decide +kernel)

def g19_7 : List (ℕ × List ℕ) := decodeGroup [0x180400c07064050080f0, 0x180400c0706405008100, 0x180400c0706405008110, 0x180400c0706405008120, 0x140400c0706406008130, 0x50100301c19018141, 0x140400c0706406008140, 0x50100301c19018151, 0x140400c0706406008150, 0x140400c0706406008160, 0x6014040081900c271, 0x1805010020640301c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_7 : ∀ m ∈ g19_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_7 all_nil (by decide +kernel)

def g19_8 : List (ℕ × List ℕ) := decodeGroup [0x1805010020640301c280, 0x1805010020640301c2a0, 0x6014040081900c291, 0x1805010020640301c290, 0x180500c020640401c330, 0x180500c020640401c340, 0x180500c020640401c360, 0x180500c020640401c350, 0x180400c020640501c3b0, 0x180400c020640501c3c0, 0x180400c020640501c3e0, 0x180400c020640501c3d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_8 : ∀ m ∈ g19_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_8 all_nil (by decide +kernel)

def g19_9 : List (ℕ × List ℕ) := decodeGroup [0x501003008190183f1, 0x140400c020640601c3f0, 0x140400c020640601c400, 0x140400c020640601c420, 0x50100300819018411, 0x140400c020640601c410, 0x180501c020640400c1b0, 0x180501c020640400c1c0, 0x180501c020640400c1d0, 0x180501c020640400c1e0, 0x180401c020640500c1f0, 0x180401c020640500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_9 : ∀ m ∈ g19_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_9 all_nil (by decide +kernel)

def g19_10 : List (ℕ × List ℕ) := decodeGroup [0x180401c020640500c210, 0x180401c020640500c220, 0x140401c020640600c230, 0x140401c020640600c240, 0x140401c020640600c250, 0x140401c020640600c260, 0x180301c02064050102b0, 0x180301c02064050102c0, 0x180301c02064050102d0, 0x180301c02064050102e0, 0x140301c02064060102f0, 0x140301c0206406010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_10 : ∀ m ∈ g19_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_10 all_nil (by decide +kernel)

def g19_11 : List (ℕ × List ℕ) := decodeGroup [0x140301c0206406010310, 0x140301c0206406010320, 0x100301c0206406014370, 0x100301c0206406014380, 0x100301c0206406014390, 0x100301c02064060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_11 : ∀ m ∈ g19_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_11 all_nil (by decide +kernel)

def g19 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008192]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19 : ∀ m ∈ g19, Dead 8 m.1 m.2 :=
  dead_group (g19_1 ++ (g19_2 ++ (g19_3 ++ (g19_4 ++ (g19_5 ++ (g19_6 ++ (g19_7 ++ (g19_8 ++ (g19_9 ++ (g19_10 ++ g19_11)))))))))) 6 8 g19 (all_append d19_1 (all_append d19_2 (all_append d19_3 (all_append d19_4 (all_append d19_5 (all_append d19_6 (all_append d19_7 (all_append d19_8 (all_append d19_9 (all_append d19_10 d19_11)))))))))) (by decide +kernel)

def g20_1 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008431, 0x18050100301c02068430, 0x60140400c07068181, 0x60140400c07008181, 0x18050100301c02068180, 0x60140400c070081a1, 0x18050100301c020681a0, 0x18050100301c022, 0x60140400c07068021, 0x60140400c07008021, 0x18050100301c02068020, 0x60140400c0201c1a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_1 : ∀ m ∈ g20_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_1 all_nil (by decide +kernel)

def g20_2 : List (ℕ × List ℕ) := decodeGroup [0x180501003008070681a0, 0x180501003008072, 0x60140400c02068071, 0x60140400c0201c071, 0x18050100300807068070, 0x60140400c0201c431, 0x18050100300807068430, 0x60140400c02068171, 0x60140400c0201c171, 0x18050100300807068170, 0x60140401c0200c801, 0x18050100700803068800]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_2 : ∀ m ∈ g20_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_2 all_nil (by decide +kernel)

def g20_3 : List (ℕ × List ℕ) := decodeGroup [0x60140401c0200d2c1, 0x180501007008030692c0, 0x60140401c0200c631, 0x18050100700803068630, 0x60140401c0200d2d1, 0x180501007008030692d0, 0x60140301c02010b81, 0x180500c0700804068b80, 0x60140301c020112e1, 0x180500c07008040692e0, 0x60140301c020109f1, 0x180500c07008040689f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_3 : ∀ m ∈ g20_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_3 all_nil (by decide +kernel)

def g20_4 : List (ℕ × List ℕ) := decodeGroup [0x60140301c020112f1, 0x180500c07008040692f0, 0x60100301c02014e81, 0x180400c0700805068e80, 0x60100301c02015301, 0x180400c0700805069300, 0x60100301c02014d31, 0x180400c0700805068d30, 0x60100301c02015311, 0x180400c0700805069310, 0x50100301c02019101, 0x140400c0700806069100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_4 : ∀ m ∈ g20_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_4 all_nil (by decide +kernel)

def g20_5 : List (ℕ × List ℕ) := decodeGroup [0x50100301c02019321, 0x140400c0700806069320, 0x50100301c02018ff1, 0x140400c0700806068ff0, 0x50100301c02019331, 0x140400c0700806069330, 0x60140400c1a008171, 0x18050100306807008170, 0x60140400c1a01c181, 0x18050100306807008180, 0x60140400c1a008191, 0x60140400c1a01c191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_5 : ∀ m ∈ g20_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_5 all_nil (by decide +kernel)

def g20_6 : List (ℕ × List ℕ) := decodeGroup [0x18050100306807008190, 0x180501003068070081a0, 0x18050100706803008010, 0x60140401c1a00c081, 0x18050100706803008080, 0x60140401c1a00c091, 0x18050100706803008090, 0x180501007068030080a0, 0x60140301c1a0100b1, 0x180500c07068040080b0, 0x180500c07068040080c0, 0x180500c07068040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_6 : ∀ m ∈ g20_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_6 all_nil (by decide +kernel)

def g20_7 : List (ℕ × List ℕ) := decodeGroup [0x60140301c1a0100e1, 0x180500c07068040080e0, 0x60100301c1a0140f1, 0x180400c07068050080f0, 0x180400c0706805008100, 0x180400c0706805008110, 0x60100301c1a014121, 0x180400c0706805008120, 0x50100301c1a018131, 0x140400c0706806008130, 0x140400c0706806008140, 0x140400c0706806008150]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_7 : ∀ m ∈ g20_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_7 all_nil (by decide +kernel)

def g20_8 : List (ℕ × List ℕ) := decodeGroup [0x50100301c1a018161, 0x140400c0706806008160, 0x1805010020680301c270, 0x1805010020680301c280, 0x1805010020680301c2a0, 0x1805010020680301c290, 0x180500c020680401c330, 0x180500c020680401c340, 0x180500c020680401c360, 0x180500c020680401c350, 0x180400c020680501c3b0, 0x180400c020680501c3c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_8 : ∀ m ∈ g20_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_8 all_nil (by decide +kernel)

def g20_9 : List (ℕ × List ℕ) := decodeGroup [0x180400c020680501c3e0, 0x180400c020680501c3d0, 0x140400c020680601c3f0, 0x140400c020680601c400, 0x140400c020680601c420, 0x140400c020680601c410, 0x180501c020680400c1b0, 0x180501c020680400c1c0, 0x180501c020680400c1d0, 0x180501c020680400c1e0, 0x180401c020680500c1f0, 0x180401c020680500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_9 : ∀ m ∈ g20_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_9 all_nil (by decide +kernel)

def g20_10 : List (ℕ × List ℕ) := decodeGroup [0x180401c020680500c210, 0x180401c020680500c220, 0x140401c020680600c230, 0x140401c020680600c240, 0x140401c020680600c250, 0x140401c020680600c260, 0x180301c02068050102b0, 0x180301c02068050102c0, 0x180301c02068050102d0, 0x180301c02068050102e0, 0x140301c02068060102f0, 0x140301c0206806010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_10 : ∀ m ∈ g20_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_10 all_nil (by decide +kernel)

def g20_11 : List (ℕ × List ℕ) := decodeGroup [0x140301c0206806010310, 0x140301c0206806010320, 0x100301c0206806014370, 0x100301c0206806014380, 0x100301c0206806014390, 0x100301c02068060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_11 : ∀ m ∈ g20_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_11 all_nil (by decide +kernel)

def g20 : List (ℕ × List ℕ) := decodeGroup [0x60140400c070081a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20 : ∀ m ∈ g20, Dead 8 m.1 m.2 :=
  dead_group (g20_1 ++ (g20_2 ++ (g20_3 ++ (g20_4 ++ (g20_5 ++ (g20_6 ++ (g20_7 ++ (g20_8 ++ (g20_9 ++ (g20_10 ++ g20_11)))))))))) 6 8 g20 (all_append d20_1 (all_append d20_2 (all_append d20_3 (all_append d20_4 (all_append d20_5 (all_append d20_6 (all_append d20_7 (all_append d20_8 (all_append d20_9 (all_append d20_10 d20_11)))))))))) (by decide +kernel)

def g21_1 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1b1, 0x1c06014020100306c1b0, 0x1c0601402010032, 0x7018050080406c031, 0x7018050080400c031, 0x1c06014020100306c030, 0x7018050080400c431, 0x1c06014020100306c430, 0x7018050080406c1d1, 0x7018050080400c1d1, 0x1c06014020100306c1d0, 0x701805008030101b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_1 : ∀ m ∈ g21_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_1 all_nil (by decide +kernel)

def g21_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060140200c0406c1b0, 0x1c060140200c042, 0x7018050080306c041, 0x70180500803010041, 0x1c060140200c0406c040, 0x70180500803010431, 0x1c060140200c0406c430, 0x7018050080306c1e1, 0x701805008030101e1, 0x1c060140200c0406c1e0, 0x70180501003008441, 0x1c060140400c0206c440]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_2 : ∀ m ∈ g21_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_2 all_nil (by decide +kernel)

def g21_3 : List (ℕ × List ℕ) := decodeGroup [0x70180501003009341, 0x1c060140400c0206d340, 0x70180501003008741, 0x1c060140400c0206c740, 0x70180501003009351, 0x1c060140400c0206d350, 0x70180201003015361, 0x1c060080400c0506d360, 0x1c060080400d372, 0x7018020100306d371, 0x70180201003015371, 0x1c060080400c0506d370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_3 : ∀ m ∈ g21_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_3 all_nil (by decide +kernel)

def g21_4 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015381, 0x1c060080400c0506d380, 0x1c060080400d392, 0x7018020100306d391, 0x70180201003015391, 0x1c060080400c0506d390, 0x701402010030193a1, 0x1c050080400c0606d3a0, 0x701402010030193b1, 0x1c050080400c0606d3b0, 0x701402010030193c1, 0x1c050080400c0606d3c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_4 : ∀ m ∈ g21_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_4 all_nil (by decide +kernel)

def g21_5 : List (ℕ × List ℕ) := decodeGroup [0x701402010030193d1, 0x1c050080400c0606d3d0, 0x6014020100301d3e1, 0x18050080400c0706d3e0, 0x6014020100301d3f1, 0x18050080400c0706d3f0, 0x6014020100301d401, 0x18050080400c0706d400, 0x6014020100301d411, 0x18050080400c0706d410, 0x1c060140206c0400c1b0, 0x7018050081b00c1c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_5 : ∀ m ∈ g21_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_5 all_nil (by decide +kernel)

def g21_6 : List (ℕ × List ℕ) := decodeGroup [0x7018050081b0101c1, 0x1c060140206c0400c1c0, 0x7018050081b0101d1, 0x1c060140206c0400c1d0, 0x7018050081b00c1e1, 0x1c060140206c0400c1e0, 0x1c060140406c0200c010, 0x1c060140406c0200c080, 0x1c060140406c0200c0a0, 0x1c060140406c0200c090, 0x1c060080406c0500c1f0, 0x1c060080406c0500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_6 : ∀ m ∈ g21_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_6 all_nil (by decide +kernel)

def g21_7 : List (ℕ × List ℕ) := decodeGroup [0x1c060080406c0500c210, 0x1c060080406c0500c220, 0x1c050080406c0600c230, 0x1c050080406c0600c240, 0x1c050080406c0600c250, 0x1c050080406c0600c260, 0x18050080406c0700c270, 0x18050080406c0700c280, 0x18050080406c0700c290, 0x18050080406c0700c2a0, 0x1c060140306c020100b0, 0x1c060140306c020100c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_7 : ∀ m ∈ g21_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_7 all_nil (by decide +kernel)

def g21_8 : List (ℕ × List ℕ) := decodeGroup [0x1c060140306c020100e0, 0x1c060140306c020100d0, 0x70180200c1b0142b1, 0x1c060080306c050102b0, 0x1c060080306c050102c0, 0x1c060080306c050102d0, 0x70180200c1b0142e1, 0x1c060080306c050102e0, 0x1c050080306c060102f0, 0x1c050080306c06010300, 0x1c050080306c06010310, 0x1c050080306c06010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_8 : ∀ m ∈ g21_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_8 all_nil (by decide +kernel)

def g21_9 : List (ℕ × List ℕ) := decodeGroup [0x18050080306c07010330, 0x18050080306c07010340, 0x18050080306c07010350, 0x18050080306c07010360, 0x1c060100306c050080f0, 0x1c060100306c05008100, 0x1c060100306c05008110, 0x1c060100306c05008120, 0x1c050100306c06008130, 0x1c050100306c06008140, 0x1c050100306c06008150, 0x1c050100306c06008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_9 : ∀ m ∈ g21_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_9 all_nil (by decide +kernel)

def g21_10 : List (ℕ × List ℕ) := decodeGroup [0x18050100306c07008170, 0x18050100306c07008180, 0x18050100306c07008190, 0x18050100306c070081a0, 0x1c020100306c06014370, 0x1c020100306c06014380, 0x1c020100306c06014390, 0x1c020100306c060143a0, 0x18020100306c070143b0, 0x18020100306c070143c0, 0x18020100306c070143d0, 0x18020100306c070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_10 : ∀ m ∈ g21_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_10 all_nil (by decide +kernel)

def g21_11 : List (ℕ × List ℕ) := decodeGroup [0x14020100306c070183f0, 0x14020100306c07018400, 0x14020100306c07018410, 0x14020100306c07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_11 : ∀ m ∈ g21_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_11 all_nil (by decide +kernel)

def g21 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21 : ∀ m ∈ g21, Dead 8 m.1 m.2 :=
  dead_group (g21_1 ++ (g21_2 ++ (g21_3 ++ (g21_4 ++ (g21_5 ++ (g21_6 ++ (g21_7 ++ (g21_8 ++ (g21_9 ++ (g21_10 ++ g21_11)))))))))) 6 8 g21 (all_append d21_1 (all_append d21_2 (all_append d21_3 (all_append d21_4 (all_append d21_5 (all_append d21_6 (all_append d21_7 (all_append d21_8 (all_append d21_9 (all_append d21_10 d21_11)))))))))) (by decide +kernel)

def g22_1 : List (ℕ × List ℕ) := decodeGroup [0x1c0601402010032, 0x70180500804070031, 0x7018050080400c031, 0x1c060140201003070030, 0x7018050080400c1c1, 0x1c0601402010030701c0, 0x701805008040701e1, 0x7018050080400c1e1, 0x1c0601402010030701e0, 0x7018050080400c431, 0x1c060140201003070430, 0x1c060140200c042]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_1 : ∀ m ∈ g22_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_1 all_nil (by decide +kernel)

def g22_2 : List (ℕ × List ℕ) := decodeGroup [0x70180500803070041, 0x70180500803010041, 0x1c060140200c04070040, 0x701805008030101c1, 0x1c060140200c040701c0, 0x701805008030701d1, 0x701805008030101d1, 0x1c060140200c040701d0, 0x70180500803010431, 0x1c060140200c04070430, 0x1c060140400d422, 0x70180501003071421]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_2 : ∀ m ∈ g22_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_2 all_nil (by decide +kernel)

def g22_3 : List (ℕ × List ℕ) := decodeGroup [0x70180501003009421, 0x1c060140400c02071420, 0x70180501003008551, 0x1c060140400c02070550, 0x1c060140400d432, 0x70180501003071431, 0x70180501003009431, 0x1c060140400c02071430, 0x70180501003008661, 0x1c060140400c02070660, 0x70180201003015441, 0x1c060080400c05071440]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_3 : ∀ m ∈ g22_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_3 all_nil (by decide +kernel)

def g22_4 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015451, 0x1c060080400c05071450, 0x70180201003015461, 0x1c060080400c05071460, 0x70180201003015471, 0x1c060080400c05071470, 0x1c050080400d482, 0x70140201003071481, 0x70140201003019481, 0x1c050080400c06071480, 0x70140201003019491, 0x1c050080400c06071490]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_4 : ∀ m ∈ g22_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_4 all_nil (by decide +kernel)

def g22_5 : List (ℕ × List ℕ) := decodeGroup [0x1c050080400d4a2, 0x701402010030714a1, 0x701402010030194a1, 0x1c050080400c060714a0, 0x701402010030194b1, 0x1c050080400c060714b0, 0x18050080400d4c2, 0x601402010030714c1, 0x6014020100301d4c1, 0x18050080400c070714c0, 0x6014020100301d4d1, 0x18050080400c070714d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_5 : ∀ m ∈ g22_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_5 all_nil (by decide +kernel)

def g22_6 : List (ℕ × List ℕ) := decodeGroup [0x18050080400d4e2, 0x601402010030714e1, 0x6014020100301d4e1, 0x18050080400c070714e0, 0x6014020100301d4f1, 0x18050080400c070714f0, 0x7018050081c00c1b1, 0x7018050081c0101b1, 0x1c06014020700400c1b0, 0x1c06014020700400c1c0, 0x7018050081c00c1d1, 0x1c06014020700400c1d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_6 : ∀ m ∈ g22_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_6 all_nil (by decide +kernel)

def g22_7 : List (ℕ × List ℕ) := decodeGroup [0x7018050081c0101e1, 0x1c06014020700400c1e0, 0x1c06014040700200c010, 0x1c06014040700200c080, 0x1c06014040700200c0a0, 0x1c06014040700200c090, 0x1c06008040700500c1f0, 0x1c06008040700500c200, 0x1c06008040700500c210, 0x1c06008040700500c220, 0x1c05008040700600c230, 0x1c05008040700600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_7 : ∀ m ∈ g22_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_7 all_nil (by decide +kernel)

def g22_8 : List (ℕ × List ℕ) := decodeGroup [0x1c05008040700600c250, 0x1c05008040700600c260, 0x1805008040700700c270, 0x1805008040700700c280, 0x1805008040700700c290, 0x1805008040700700c2a0, 0x1c0601403070020100b0, 0x1c0601403070020100c0, 0x1c0601403070020100e0, 0x1c0601403070020100d0, 0x1c0600803070050102b0, 0x70180200c1c0142c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_8 : ∀ m ∈ g22_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_8 all_nil (by decide +kernel)

def g22_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0600803070050102c0, 0x70180200c1c0142d1, 0x1c0600803070050102d0, 0x1c0600803070050102e0, 0x1c0500803070060102f0, 0x1c050080307006010300, 0x1c050080307006010310, 0x1c050080307006010320, 0x60140200c1c01c331, 0x18050080307007010330, 0x18050080307007010340, 0x18050080307007010350]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_9 : ∀ m ∈ g22_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_9 all_nil (by decide +kernel)

def g22_10 : List (ℕ × List ℕ) := decodeGroup [0x60140200c1c01c361, 0x18050080307007010360, 0x1c0601003070050080f0, 0x1c060100307005008100, 0x1c060100307005008110, 0x1c060100307005008120, 0x1c050100307006008130, 0x1c050100307006008140, 0x1c050100307006008150, 0x1c050100307006008160, 0x18050100307007008170, 0x18050100307007008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_10 : ∀ m ∈ g22_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_10 all_nil (by decide +kernel)

def g22_11 : List (ℕ × List ℕ) := decodeGroup [0x18050100307007008190, 0x180501003070070081a0, 0x1c020100307006014370, 0x1c020100307006014380, 0x1c020100307006014390, 0x1c0201003070060143a0, 0x180201003070070143b0, 0x180201003070070143c0, 0x180201003070070143d0, 0x180201003070070143e0, 0x140201003070070183f0, 0x14020100307007018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_11 : ∀ m ∈ g22_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_11 all_nil (by decide +kernel)

def g22_12 : List (ℕ × List ℕ) := decodeGroup [0x14020100307007018410, 0x14020100307007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_12 : ∀ m ∈ g22_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_12 all_nil (by decide +kernel)

def g22 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22 : ∀ m ∈ g22, Dead 8 m.1 m.2 :=
  dead_group (g22_1 ++ (g22_2 ++ (g22_3 ++ (g22_4 ++ (g22_5 ++ (g22_6 ++ (g22_7 ++ (g22_8 ++ (g22_9 ++ (g22_10 ++ (g22_11 ++ g22_12))))))))))) 6 8 g22 (all_append d22_1 (all_append d22_2 (all_append d22_3 (all_append d22_4 (all_append d22_5 (all_append d22_6 (all_append d22_7 (all_append d22_8 (all_append d22_9 (all_append d22_10 (all_append d22_11 d22_12))))))))))) (by decide +kernel)

def g23_1 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1d1, 0x1c0601402010030741d0, 0x1c0601402010032, 0x70180500804074031, 0x7018050080400c031, 0x1c060140201003074030, 0x7018050080400c431, 0x1c060140201003074430, 0x701805008040741b1, 0x7018050080400c1b1, 0x1c0601402010030741b0, 0x70180500803010431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_1 : ∀ m ∈ g23_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_1 all_nil (by decide +kernel)

def g23_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060140200c04074430, 0x701805008030741c1, 0x701805008030101c1, 0x1c060140200c040741c0, 0x701805008030101d1, 0x1c060140200c040741d0, 0x1c060140200c042, 0x70180500803074041, 0x70180500803010041, 0x1c060140200c04074040, 0x70180501003008461, 0x1c060140400c02074460]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_2 : ∀ m ∈ g23_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_2 all_nil (by decide +kernel)

def g23_3 : List (ℕ × List ℕ) := decodeGroup [0x70180501003009501, 0x1c060140400c02075500, 0x70180501003008761, 0x1c060140400c02074760, 0x70180501003009511, 0x1c060140400c02075510, 0x70180201003015521, 0x1c060080400c05075520, 0x70180201003015531, 0x1c060080400c05075530, 0x70180201003015541, 0x1c060080400c05075540]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_3 : ∀ m ∈ g23_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_3 all_nil (by decide +kernel)

def g23_4 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015551, 0x1c060080400c05075550, 0x70140201003019561, 0x1c050080400c06075560, 0x70140201003019571, 0x1c050080400c06075570, 0x70140201003019581, 0x1c050080400c06075580, 0x70140201003019591, 0x1c050080400c06075590, 0x6014020100301d5a1, 0x18050080400c070755a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_4 : ∀ m ∈ g23_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_4 all_nil (by decide +kernel)

def g23_5 : List (ℕ × List ℕ) := decodeGroup [0x6014020100301d5b1, 0x18050080400c070755b0, 0x6014020100301d5c1, 0x18050080400c070755c0, 0x6014020100301d5d1, 0x18050080400c070755d0, 0x7018050081d0101b1, 0x1c06014020740400c1b0, 0x7018050081d00c1c1, 0x1c06014020740400c1c0, 0x1c06014020740400c1d0, 0x1c06014020741e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_5 : ∀ m ∈ g23_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_5 all_nil (by decide +kernel)

def g23_6 : List (ℕ × List ℕ) := decodeGroup [0x7018050081d00c1e1, 0x7018050081d0101e1, 0x1c06014020740400c1e0, 0x1c06014040740200c010, 0x1c06014040740200c080, 0x1c06014040740200c0a0, 0x1c06014040740200c090, 0x1c06008040740500c1f0, 0x1c06008040740500c200, 0x1c06008040740500c210, 0x1c06008040740500c220, 0x1c05008040740600c230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_6 : ∀ m ∈ g23_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_6 all_nil (by decide +kernel)

def g23_7 : List (ℕ × List ℕ) := decodeGroup [0x1c05008040740600c240, 0x1c05008040740600c250, 0x1c05008040740600c260, 0x1805008040740700c270, 0x1805008040740700c280, 0x1805008040740700c290, 0x1805008040740700c2a0, 0x1c0601403074020100b0, 0x1c0601403074020100c0, 0x1c0601403074020100e0, 0x1c0601403074020100d0, 0x70180200c1d0142b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_7 : ∀ m ∈ g23_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_7 all_nil (by decide +kernel)

def g23_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0600803074050102b0, 0x1c0600803074050102c0, 0x1c0600803074050102d0, 0x70180200c1d0142e1, 0x1c0600803074050102e0, 0x1c0500803074060102f0, 0x1c050080307406010300, 0x1c050080307406010310, 0x1c050080307406010320, 0x18050080307407010330, 0x18050080307407010340, 0x18050080307407010350]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_8 : ∀ m ∈ g23_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_8 all_nil (by decide +kernel)

def g23_9 : List (ℕ × List ℕ) := decodeGroup [0x18050080307407010360, 0x1c0601003074050080f0, 0x1c060100307405008100, 0x1c060100307405008110, 0x1c060100307405008120, 0x1c050100307406008130, 0x1c050100307406008140, 0x1c050100307406008150, 0x1c050100307406008160, 0x18050100307407008170, 0x18050100307407008180, 0x18050100307407008190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_9 : ∀ m ∈ g23_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_9 all_nil (by decide +kernel)

def g23_10 : List (ℕ × List ℕ) := decodeGroup [0x180501003074070081a0, 0x1c020100307406014370, 0x1c020100307406014380, 0x1c020100307406014390, 0x1c0201003074060143a0, 0x180201003074070143b0, 0x180201003074070143c0, 0x180201003074070143d0, 0x180201003074070143e0, 0x140201003074070183f0, 0x14020100307407018400, 0x14020100307407018410]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_10 : ∀ m ∈ g23_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_10 all_nil (by decide +kernel)

def g23_11 : List (ℕ × List ℕ) := decodeGroup [0x14020100307407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_11 : ∀ m ∈ g23_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_11 all_nil (by decide +kernel)

def g23 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23 : ∀ m ∈ g23, Dead 8 m.1 m.2 :=
  dead_group (g23_1 ++ (g23_2 ++ (g23_3 ++ (g23_4 ++ (g23_5 ++ (g23_6 ++ (g23_7 ++ (g23_8 ++ (g23_9 ++ (g23_10 ++ g23_11)))))))))) 6 8 g23 (all_append d23_1 (all_append d23_2 (all_append d23_3 (all_append d23_4 (all_append d23_5 (all_append d23_6 (all_append d23_7 (all_append d23_8 (all_append d23_9 (all_append d23_10 d23_11)))))))))) (by decide +kernel)

def g24_1 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c431, 0x1c060140201003078430, 0x701805008040781c1, 0x7018050080400c1c1, 0x1c0601402010030781c0, 0x7018050080400c1e1, 0x1c0601402010030781e0, 0x1c0601402010032, 0x70180500804078031, 0x7018050080400c031, 0x1c060140201003078030, 0x701805008030101e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_1 : ∀ m ∈ g24_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_1 all_nil (by decide +kernel)

def g24_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060140200c040781e0, 0x1c060140200c042, 0x70180500803078041, 0x70180500803010041, 0x1c060140200c04078040, 0x70180500803010431, 0x1c060140200c04078430, 0x701805008030781b1, 0x701805008030101b1, 0x1c060140200c040781b0, 0x70180501003008641, 0x1c060140400c02078640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_2 : ∀ m ∈ g24_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_2 all_nil (by decide +kernel)

def g24_3 : List (ℕ × List ℕ) := decodeGroup [0x701805010030095e1, 0x1c060140400c020795e0, 0x70180501003008571, 0x1c060140400c02078570, 0x701805010030095f1, 0x1c060140400c020795f0, 0x70180201003015601, 0x1c060080400c05079600, 0x70180201003015611, 0x1c060080400c05079610, 0x70180201003015621, 0x1c060080400c05079620]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_3 : ∀ m ∈ g24_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_3 all_nil (by decide +kernel)

def g24_4 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015631, 0x1c060080400c05079630, 0x70140201003019641, 0x1c050080400c06079640, 0x70140201003019651, 0x1c050080400c06079650, 0x70140201003019661, 0x1c050080400c06079660, 0x70140201003019671, 0x1c050080400c06079670, 0x6014020100301d681, 0x18050080400c07079680]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_4 : ∀ m ∈ g24_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_4 all_nil (by decide +kernel)

def g24_5 : List (ℕ × List ℕ) := decodeGroup [0x6014020100301d691, 0x18050080400c07079690, 0x6014020100301d6a1, 0x18050080400c070796a0, 0x6014020100301d6b1, 0x18050080400c070796b0, 0x7018050081e00c1b1, 0x1c06014020780400c1b0, 0x7018050081e0101c1, 0x1c06014020780400c1c0, 0x1c06014020781d2, 0x7018050081e00c1d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_5 : ∀ m ∈ g24_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_5 all_nil (by decide +kernel)

def g24_6 : List (ℕ × List ℕ) := decodeGroup [0x7018050081e0101d1, 0x1c06014020780400c1d0, 0x1c06014020780400c1e0, 0x1c06014040780200c010, 0x1c06014040780200c080, 0x1c06014040780200c0a0, 0x1c06014040780200c090, 0x1c06008040780500c1f0, 0x1c06008040780500c200, 0x1c06008040780500c210, 0x1c06008040780500c220, 0x1c05008040780600c230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_6 : ∀ m ∈ g24_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_6 all_nil (by decide +kernel)

def g24_7 : List (ℕ × List ℕ) := decodeGroup [0x1c05008040780600c240, 0x1c05008040780600c250, 0x1c05008040780600c260, 0x1805008040780700c270, 0x1805008040780700c280, 0x1805008040780700c290, 0x1805008040780700c2a0, 0x1c0601403078020100b0, 0x1c0601403078020100c0, 0x1c0601403078020100e0, 0x1c0601403078020100d0, 0x1c0600803078050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_7 : ∀ m ∈ g24_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_7 all_nil (by decide +kernel)

def g24_8 : List (ℕ × List ℕ) := decodeGroup [0x70180200c1e0142c1, 0x1c0600803078050102c0, 0x70180200c1e0142d1, 0x1c0600803078050102d0, 0x1c0600803078050102e0, 0x1c0500803078060102f0, 0x1c050080307806010300, 0x1c050080307806010310, 0x1c050080307806010320, 0x60140200c1e01c331, 0x18050080307807010330, 0x18050080307807010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_8 : ∀ m ∈ g24_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_8 all_nil (by decide +kernel)

def g24_9 : List (ℕ × List ℕ) := decodeGroup [0x18050080307807010350, 0x60140200c1e01c361, 0x18050080307807010360, 0x1c0601003078050080f0, 0x1c060100307805008100, 0x1c060100307805008110, 0x1c060100307805008120, 0x1c050100307806008130, 0x1c050100307806008140, 0x1c050100307806008150, 0x1c050100307806008160, 0x18050100307807008170]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_9 : ∀ m ∈ g24_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_9 all_nil (by decide +kernel)

def g24_10 : List (ℕ × List ℕ) := decodeGroup [0x18050100307807008180, 0x18050100307807008190, 0x180501003078070081a0, 0x1c020100307806014370, 0x1c020100307806014380, 0x1c020100307806014390, 0x1c0201003078060143a0, 0x180201003078070143b0, 0x180201003078070143c0, 0x180201003078070143d0, 0x180201003078070143e0, 0x140201003078070183f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_10 : ∀ m ∈ g24_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_10 all_nil (by decide +kernel)

def g24_11 : List (ℕ × List ℕ) := decodeGroup [0x14020100307807018400, 0x14020100307807018410, 0x14020100307807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_11 : ∀ m ∈ g24_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_11 all_nil (by decide +kernel)

def g24 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24 : ∀ m ∈ g24, Dead 8 m.1 m.2 :=
  dead_group (g24_1 ++ (g24_2 ++ (g24_3 ++ (g24_4 ++ (g24_5 ++ (g24_6 ++ (g24_7 ++ (g24_8 ++ (g24_9 ++ (g24_10 ++ g24_11)))))))))) 6 8 g24 (all_append d24_1 (all_append d24_2 (all_append d24_3 (all_append d24_4 (all_append d24_5 (all_append d24_6 (all_append d24_7 (all_append d24_8 (all_append d24_9 (all_append d24_10 d24_11)))))))))) (by decide +kernel)

def g25_1 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c1f1, 0x1c06010020140307c1f0, 0x1c0601002014032, 0x7018040080507c031, 0x7018040080500c031, 0x1c06010020140307c030, 0x7018040080500c431, 0x1c06010020140307c430, 0x7018040080507c211, 0x7018040080500c211, 0x1c06010020140307c210, 0x701804008030141f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_1 : ∀ m ∈ g25_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_1 all_nil (by decide +kernel)

def g25_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060100200c0507c1f0, 0x1c060100200c052, 0x7018040080307c051, 0x70180400803014051, 0x1c060100200c0507c050, 0x70180400803014431, 0x1c060100200c0507c430, 0x7018040080307c221, 0x70180400803014221, 0x1c060100200c0507c220, 0x70180401403008481, 0x1c060100500c0207c480]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_2 : ∀ m ∈ g25_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_2 all_nil (by decide +kernel)

def g25_3 : List (ℕ × List ℕ) := decodeGroup [0x701804014030096c1, 0x1c060100500c0207d6c0, 0x70180401403008781, 0x1c060100500c0207c780, 0x701804014030096d1, 0x1c060100500c0207d6d0, 0x70180201403011361, 0x1c060080500c0407d360, 0x1c060080500d6e2, 0x7018020140307d6e1, 0x701802014030116e1, 0x1c060080500c0407d6e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_3 : ∀ m ∈ g25_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_3 all_nil (by decide +kernel)

def g25_4 : List (ℕ × List ℕ) := decodeGroup [0x70180201403011521, 0x1c060080500c0407d520, 0x1c060080500d6f2, 0x7018020140307d6f1, 0x701802014030116f1, 0x1c060080500c0407d6f0, 0x70100201403019701, 0x1c040080500c0607d700, 0x70100201403019711, 0x1c040080500c0607d710, 0x70100201403019721, 0x1c040080500c0607d720]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_4 : ∀ m ∈ g25_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_4 all_nil (by decide +kernel)

def g25_5 : List (ℕ × List ℕ) := decodeGroup [0x70100201403019731, 0x1c040080500c0607d730, 0x6010020140301d741, 0x18040080500c0707d740, 0x6010020140301d751, 0x18040080500c0707d750, 0x6010020140301d761, 0x18040080500c0707d760, 0x6010020140301d771, 0x18040080500c0707d770, 0x1c060100207c0500c1f0, 0x7018040081f00c201]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_5 : ∀ m ∈ g25_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_5 all_nil (by decide +kernel)

def g25_6 : List (ℕ × List ℕ) := decodeGroup [0x7018040081f014201, 0x1c060100207c0500c200, 0x7018040081f014211, 0x1c060100207c0500c210, 0x7018040081f00c221, 0x1c060100207c0500c220, 0x1c060100507c0200c010, 0x1c060100507c0200c080, 0x1c060100507c0200c0a0, 0x1c060100507c0200c090, 0x1c060080507c0400c1b0, 0x1c060080507c0400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_6 : ∀ m ∈ g25_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_6 all_nil (by decide +kernel)

def g25_7 : List (ℕ × List ℕ) := decodeGroup [0x1c060080507c0400c1d0, 0x1c060080507c0400c1e0, 0x1c040080507c0600c230, 0x1c040080507c0600c240, 0x1c040080507c0600c250, 0x1c040080507c0600c260, 0x18040080507c0700c270, 0x18040080507c0700c280, 0x18040080507c0700c290, 0x18040080507c0700c2a0, 0x1c060100307c020140f0, 0x1c060100307c02014100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_7 : ∀ m ∈ g25_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_7 all_nil (by decide +kernel)

def g25_8 : List (ℕ × List ℕ) := decodeGroup [0x1c060100307c02014120, 0x1c060100307c02014110, 0x1c060080307c040142b0, 0x1c060080307c040142c0, 0x1c060080307c040142e0, 0x1c060080307c040142d0, 0x1c040080307c06014370, 0x1c040080307c06014380, 0x1c040080307c06014390, 0x1c040080307c060143a0, 0x18040080307c070143b0, 0x18040080307c070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_8 : ∀ m ∈ g25_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_8 all_nil (by decide +kernel)

def g25_9 : List (ℕ × List ℕ) := decodeGroup [0x18040080307c070143d0, 0x18040080307c070143e0, 0x1c060140307c040080b0, 0x1c060140307c040080c0, 0x1c060140307c040080d0, 0x1c060140307c040080e0, 0x1c040140307c06008130, 0x1c040140307c06008140, 0x1c040140307c06008150, 0x1c040140307c06008160, 0x18040140307c07008170, 0x18040140307c07008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_9 : ∀ m ∈ g25_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_9 all_nil (by decide +kernel)

def g25_10 : List (ℕ × List ℕ) := decodeGroup [0x18040140307c07008190, 0x18040140307c070081a0, 0x1c020140307c060102f0, 0x1c020140307c06010300, 0x1c020140307c06010310, 0x1c020140307c06010320, 0x18020140307c07010330, 0x18020140307c07010340, 0x18020140307c07010350, 0x18020140307c07010360, 0x10020140307c070183f0, 0x10020140307c07018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_10 : ∀ m ∈ g25_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_10 all_nil (by decide +kernel)

def g25_11 : List (ℕ × List ℕ) := decodeGroup [0x10020140307c07018410, 0x10020140307c07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_11 : ∀ m ∈ g25_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_11 all_nil (by decide +kernel)

def g25 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c1f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25 : ∀ m ∈ g25, Dead 8 m.1 m.2 :=
  dead_group (g25_1 ++ (g25_2 ++ (g25_3 ++ (g25_4 ++ (g25_5 ++ (g25_6 ++ (g25_7 ++ (g25_8 ++ (g25_9 ++ (g25_10 ++ g25_11)))))))))) 6 8 g25 (all_append d25_1 (all_append d25_2 (all_append d25_3 (all_append d25_4 (all_append d25_5 (all_append d25_6 (all_append d25_7 (all_append d25_8 (all_append d25_9 (all_append d25_10 d25_11)))))))))) (by decide +kernel)

def g26_1 : List (ℕ × List ℕ) := decodeGroup [0x1c0601002014032, 0x70180400805080031, 0x7018040080500c031, 0x1c060100201403080030, 0x7018040080500c201, 0x1c060100201403080200, 0x70180400805080221, 0x7018040080500c221, 0x1c060100201403080220, 0x7018040080500c431, 0x1c060100201403080430, 0x1c060100200c052]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_1 : ∀ m ∈ g26_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_1 all_nil (by decide +kernel)

def g26_2 : List (ℕ × List ℕ) := decodeGroup [0x70180400803080051, 0x70180400803014051, 0x1c060100200c05080050, 0x70180400803014201, 0x1c060100200c05080200, 0x70180400803080211, 0x70180400803014211, 0x1c060100200c05080210, 0x70180400803014431, 0x1c060100200c05080430, 0x1c060100500d782, 0x70180401403081781]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_2 : ∀ m ∈ g26_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_2 all_nil (by decide +kernel)

def g26_3 : List (ℕ × List ℕ) := decodeGroup [0x70180401403009781, 0x1c060100500c02081780, 0x70180401403008591, 0x1c060100500c02080590, 0x1c060100500d792, 0x70180401403081791, 0x70180401403009791, 0x1c060100500c02081790, 0x701804014030086a1, 0x1c060100500c020806a0, 0x1c060080500d7a2, 0x701802014030817a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_3 : ∀ m ∈ g26_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_3 all_nil (by decide +kernel)

def g26_4 : List (ℕ × List ℕ) := decodeGroup [0x701802014030117a1, 0x1c060080500c040817a0, 0x70180201403011451, 0x1c060080500c04081450, 0x1c060080500d7b2, 0x701802014030817b1, 0x701802014030117b1, 0x1c060080500c040817b0, 0x70180201403011621, 0x1c060080500c04081620, 0x1c040080500d7c2, 0x701002014030817c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_4 : ∀ m ∈ g26_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_4 all_nil (by decide +kernel)

def g26_5 : List (ℕ × List ℕ) := decodeGroup [0x701002014030197c1, 0x1c040080500c060817c0, 0x701002014030197d1, 0x1c040080500c060817d0, 0x1c040080500d7e2, 0x701002014030817e1, 0x701002014030197e1, 0x1c040080500c060817e0, 0x701002014030197f1, 0x1c040080500c060817f0, 0x18040080500d802, 0x60100201403081801]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_5 : ∀ m ∈ g26_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_5 all_nil (by decide +kernel)

def g26_6 : List (ℕ × List ℕ) := decodeGroup [0x6010020140301d801, 0x18040080500c07081800, 0x6010020140301d811, 0x18040080500c07081810, 0x18040080500d822, 0x60100201403081821, 0x6010020140301d821, 0x18040080500c07081820, 0x6010020140301d831, 0x18040080500c07081830, 0x7018040082000c1f1, 0x701804008200141f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_6 : ∀ m ∈ g26_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_6 all_nil (by decide +kernel)

def g26_7 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020800500c1f0, 0x1c06010020800500c200, 0x7018040082000c211, 0x1c06010020800500c210, 0x70180400820014221, 0x1c06010020800500c220, 0x1c06010050800200c010, 0x1c06010050800200c080, 0x1c06010050800200c0a0, 0x1c06010050800200c090, 0x1c06008050800400c1b0, 0x1c06008050800400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_7 : ∀ m ∈ g26_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_7 all_nil (by decide +kernel)

def g26_8 : List (ℕ × List ℕ) := decodeGroup [0x1c06008050800400c1d0, 0x1c06008050800400c1e0, 0x1c04008050800600c230, 0x1c04008050800600c240, 0x1c04008050800600c250, 0x1c04008050800600c260, 0x1804008050800700c270, 0x1804008050800700c280, 0x1804008050800700c290, 0x1804008050800700c2a0, 0x1c0601003080020140f0, 0x1c060100308002014100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_8 : ∀ m ∈ g26_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_8 all_nil (by decide +kernel)

def g26_9 : List (ℕ × List ℕ) := decodeGroup [0x1c060100308002014120, 0x1c060100308002014110, 0x1c0600803080040142b0, 0x70180200c200102c1, 0x1c0600803080040142c0, 0x70180200c200102e1, 0x1c0600803080040142e0, 0x1c0600803080040142d0, 0x1c040080308006014370, 0x1c040080308006014380, 0x1c040080308006014390, 0x1c0400803080060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_9 : ∀ m ∈ g26_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_9 all_nil (by decide +kernel)

def g26_10 : List (ℕ × List ℕ) := decodeGroup [0x60100200c2001c3b1, 0x180400803080070143b0, 0x180400803080070143c0, 0x180400803080070143d0, 0x60100200c2001c3e1, 0x180400803080070143e0, 0x1c0601403080040080b0, 0x1c0601403080040080c0, 0x1c0601403080040080d0, 0x1c0601403080040080e0, 0x1c040140308006008130, 0x1c040140308006008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_10 : ∀ m ∈ g26_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_10 all_nil (by decide +kernel)

def g26_11 : List (ℕ × List ℕ) := decodeGroup [0x1c040140308006008150, 0x1c040140308006008160, 0x18040140308007008170, 0x18040140308007008180, 0x18040140308007008190, 0x180401403080070081a0, 0x1c0201403080060102f0, 0x1c020140308006010300, 0x1c020140308006010310, 0x1c020140308006010320, 0x18020140308007010330, 0x18020140308007010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_11 : ∀ m ∈ g26_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_11 all_nil (by decide +kernel)

def g26_12 : List (ℕ × List ℕ) := decodeGroup [0x18020140308007010350, 0x18020140308007010360, 0x100201403080070183f0, 0x10020140308007018400, 0x10020140308007018410, 0x10020140308007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_12 : ∀ m ∈ g26_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_12 all_nil (by decide +kernel)

def g26 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c202]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26 : ∀ m ∈ g26, Dead 8 m.1 m.2 :=
  dead_group (g26_1 ++ (g26_2 ++ (g26_3 ++ (g26_4 ++ (g26_5 ++ (g26_6 ++ (g26_7 ++ (g26_8 ++ (g26_9 ++ (g26_10 ++ (g26_11 ++ g26_12))))))))))) 6 8 g26 (all_append d26_1 (all_append d26_2 (all_append d26_3 (all_append d26_4 (all_append d26_5 (all_append d26_6 (all_append d26_7 (all_append d26_8 (all_append d26_9 (all_append d26_10 (all_append d26_11 d26_12))))))))))) (by decide +kernel)

def g27_1 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c211, 0x1c060100201403084210, 0x1c0601002014032, 0x70180400805084031, 0x7018040080500c031, 0x1c060100201403084030, 0x7018040080500c431, 0x1c060100201403084430, 0x701804008050841f1, 0x7018040080500c1f1, 0x1c0601002014030841f0, 0x70180400803014431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_1 : ∀ m ∈ g27_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_1 all_nil (by decide +kernel)

def g27_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060100200c05084430, 0x70180400803084201, 0x70180400803014201, 0x1c060100200c05084200, 0x70180400803014211, 0x1c060100200c05084210, 0x1c060100200c052, 0x70180400803084051, 0x70180400803014051, 0x1c060100200c05084050, 0x701804014030084a1, 0x1c060100500c020844a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_2 : ∀ m ∈ g27_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_2 all_nil (by decide +kernel)

def g27_3 : List (ℕ × List ℕ) := decodeGroup [0x70180401403009841, 0x1c060100500c02085840, 0x701804014030087a1, 0x1c060100500c020847a0, 0x70180401403009851, 0x1c060100500c02085850, 0x70180201403011381, 0x1c060080500c04085380, 0x70180201403011861, 0x1c060080500c04085860, 0x70180201403011541, 0x1c060080500c04085540]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_3 : ∀ m ∈ g27_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_3 all_nil (by decide +kernel)

def g27_4 : List (ℕ × List ℕ) := decodeGroup [0x70180201403011871, 0x1c060080500c04085870, 0x70100201403019881, 0x1c040080500c06085880, 0x70100201403019891, 0x1c040080500c06085890, 0x701002014030198a1, 0x1c040080500c060858a0, 0x701002014030198b1, 0x1c040080500c060858b0, 0x6010020140301d8c1, 0x18040080500c070858c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_4 : ∀ m ∈ g27_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_4 all_nil (by decide +kernel)

def g27_5 : List (ℕ × List ℕ) := decodeGroup [0x6010020140301d8d1, 0x18040080500c070858d0, 0x6010020140301d8e1, 0x18040080500c070858e0, 0x6010020140301d8f1, 0x18040080500c070858f0, 0x701804008210141f1, 0x1c06010020840500c1f0, 0x7018040082100c201, 0x1c06010020840500c200, 0x1c06010020840500c210, 0x1c0601002084222]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_5 : ∀ m ∈ g27_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_5 all_nil (by decide +kernel)

def g27_6 : List (ℕ × List ℕ) := decodeGroup [0x7018040082100c221, 0x70180400821014221, 0x1c06010020840500c220, 0x1c06010050840200c010, 0x1c06010050840200c080, 0x1c06010050840200c0a0, 0x1c06010050840200c090, 0x1c06008050840400c1b0, 0x1c06008050840400c1c0, 0x1c06008050840400c1d0, 0x1c06008050840400c1e0, 0x1c04008050840600c230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_6 : ∀ m ∈ g27_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_6 all_nil (by decide +kernel)

def g27_7 : List (ℕ × List ℕ) := decodeGroup [0x1c04008050840600c240, 0x1c04008050840600c250, 0x1c04008050840600c260, 0x1804008050840700c270, 0x1804008050840700c280, 0x1804008050840700c290, 0x1804008050840700c2a0, 0x1c0601003084020140f0, 0x1c060100308402014100, 0x1c060100308402014120, 0x1c060100308402014110, 0x1c0600803084040142b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_7 : ∀ m ∈ g27_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_7 all_nil (by decide +kernel)

def g27_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0600803084040142c0, 0x1c0600803084040142e0, 0x1c0600803084040142d0, 0x1c040080308406014370, 0x1c040080308406014380, 0x1c040080308406014390, 0x1c0400803084060143a0, 0x180400803084070143b0, 0x180400803084070143c0, 0x180400803084070143d0, 0x180400803084070143e0, 0x1c0601403084040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_8 : ∀ m ∈ g27_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_8 all_nil (by decide +kernel)

def g27_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0601403084040080c0, 0x1c0601403084040080d0, 0x1c0601403084040080e0, 0x1c040140308406008130, 0x1c040140308406008140, 0x1c040140308406008150, 0x1c040140308406008160, 0x18040140308407008170, 0x18040140308407008180, 0x18040140308407008190, 0x180401403084070081a0, 0x1c0201403084060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_9 : ∀ m ∈ g27_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_9 all_nil (by decide +kernel)

def g27_10 : List (ℕ × List ℕ) := decodeGroup [0x1c020140308406010300, 0x1c020140308406010310, 0x1c020140308406010320, 0x18020140308407010330, 0x18020140308407010340, 0x18020140308407010350, 0x18020140308407010360, 0x100201403084070183f0, 0x10020140308407018400, 0x10020140308407018410, 0x10020140308407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_10 : ∀ m ∈ g27_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_10 all_nil (by decide +kernel)

def g27 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c212]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27 : ∀ m ∈ g27, Dead 8 m.1 m.2 :=
  dead_group (g27_1 ++ (g27_2 ++ (g27_3 ++ (g27_4 ++ (g27_5 ++ (g27_6 ++ (g27_7 ++ (g27_8 ++ (g27_9 ++ g27_10))))))))) 6 8 g27 (all_append d27_1 (all_append d27_2 (all_append d27_3 (all_append d27_4 (all_append d27_5 (all_append d27_6 (all_append d27_7 (all_append d27_8 (all_append d27_9 d27_10))))))))) (by decide +kernel)

def g28_1 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c431, 0x1c060100201403088430, 0x70180400805088201, 0x7018040080500c201, 0x1c060100201403088200, 0x7018040080500c221, 0x1c060100201403088220, 0x1c0601002014032, 0x70180400805088031, 0x7018040080500c031, 0x1c060100201403088030, 0x70180400803014221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_1 : ∀ m ∈ g28_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_1 all_nil (by decide +kernel)

def g28_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060100200c05088220, 0x1c060100200c052, 0x70180400803088051, 0x70180400803014051, 0x1c060100200c05088050, 0x70180400803014431, 0x1c060100200c05088430, 0x701804008030881f1, 0x701804008030141f1, 0x1c060100200c050881f0, 0x70180401403008681, 0x1c060100500c02088680]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_2 : ∀ m ∈ g28_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_2 all_nil (by decide +kernel)

def g28_3 : List (ℕ × List ℕ) := decodeGroup [0x70180401403009901, 0x1c060100500c02089900, 0x701804014030085b1, 0x1c060100500c020885b0, 0x70180401403009911, 0x1c060100500c02089910, 0x70180201403011601, 0x1c060080500c04089600, 0x70180201403011921, 0x1c060080500c04089920, 0x70180201403011471, 0x1c060080500c04089470]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_3 : ∀ m ∈ g28_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_3 all_nil (by decide +kernel)

def g28_4 : List (ℕ × List ℕ) := decodeGroup [0x70180201403011931, 0x1c060080500c04089930, 0x70100201403019941, 0x1c040080500c06089940, 0x70100201403019951, 0x1c040080500c06089950, 0x70100201403019961, 0x1c040080500c06089960, 0x70100201403019971, 0x1c040080500c06089970, 0x6010020140301d981, 0x18040080500c07089980]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_4 : ∀ m ∈ g28_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_4 all_nil (by decide +kernel)

def g28_5 : List (ℕ × List ℕ) := decodeGroup [0x6010020140301d991, 0x18040080500c07089990, 0x6010020140301d9a1, 0x18040080500c070899a0, 0x6010020140301d9b1, 0x18040080500c070899b0, 0x7018040082200c1f1, 0x1c06010020880500c1f0, 0x70180400822014201, 0x1c06010020880500c200, 0x1c0601002088212, 0x7018040082200c211]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_5 : ∀ m ∈ g28_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_5 all_nil (by decide +kernel)

def g28_6 : List (ℕ × List ℕ) := decodeGroup [0x70180400822014211, 0x1c06010020880500c210, 0x1c06010020880500c220, 0x1c06010050880200c010, 0x1c06010050880200c080, 0x1c06010050880200c0a0, 0x1c06010050880200c090, 0x1c06008050880400c1b0, 0x1c06008050880400c1c0, 0x1c06008050880400c1d0, 0x1c06008050880400c1e0, 0x1c04008050880600c230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_6 : ∀ m ∈ g28_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_6 all_nil (by decide +kernel)

def g28_7 : List (ℕ × List ℕ) := decodeGroup [0x1c04008050880600c240, 0x1c04008050880600c250, 0x1c04008050880600c260, 0x1804008050880700c270, 0x1804008050880700c280, 0x1804008050880700c290, 0x1804008050880700c2a0, 0x1c0601003088020140f0, 0x1c060100308802014100, 0x1c060100308802014120, 0x1c060100308802014110, 0x1c0600803088040142b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_7 : ∀ m ∈ g28_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_7 all_nil (by decide +kernel)

def g28_8 : List (ℕ × List ℕ) := decodeGroup [0x70180200c220102c1, 0x1c0600803088040142c0, 0x70180200c220102e1, 0x1c0600803088040142e0, 0x1c0600803088040142d0, 0x1c040080308806014370, 0x1c040080308806014380, 0x1c040080308806014390, 0x1c0400803088060143a0, 0x60100200c2201c3b1, 0x180400803088070143b0, 0x180400803088070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_8 : ∀ m ∈ g28_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_8 all_nil (by decide +kernel)

def g28_9 : List (ℕ × List ℕ) := decodeGroup [0x180400803088070143d0, 0x60100200c2201c3e1, 0x180400803088070143e0, 0x1c0601403088040080b0, 0x1c0601403088040080c0, 0x1c0601403088040080d0, 0x1c0601403088040080e0, 0x1c040140308806008130, 0x1c040140308806008140, 0x1c040140308806008150, 0x1c040140308806008160, 0x18040140308807008170]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_9 : ∀ m ∈ g28_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_9 all_nil (by decide +kernel)

def g28_10 : List (ℕ × List ℕ) := decodeGroup [0x18040140308807008180, 0x18040140308807008190, 0x180401403088070081a0, 0x1c0201403088060102f0, 0x1c020140308806010300, 0x1c020140308806010310, 0x1c020140308806010320, 0x18020140308807010330, 0x18020140308807010340, 0x18020140308807010350, 0x18020140308807010360, 0x100201403088070183f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_10 : ∀ m ∈ g28_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_10 all_nil (by decide +kernel)

def g28_11 : List (ℕ × List ℕ) := decodeGroup [0x10020140308807018400, 0x10020140308807018410, 0x10020140308807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_11 : ∀ m ∈ g28_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_11 all_nil (by decide +kernel)

def g28 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c222]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28 : ∀ m ∈ g28, Dead 8 m.1 m.2 :=
  dead_group (g28_1 ++ (g28_2 ++ (g28_3 ++ (g28_4 ++ (g28_5 ++ (g28_6 ++ (g28_7 ++ (g28_8 ++ (g28_9 ++ (g28_10 ++ g28_11)))))))))) 6 8 g28 (all_append d28_1 (all_append d28_2 (all_append d28_3 (all_append d28_4 (all_append d28_5 (all_append d28_6 (all_append d28_7 (all_append d28_8 (all_append d28_9 (all_append d28_10 d28_11)))))))))) (by decide +kernel)

def g29_1 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c231, 0x1c05010020180308c230, 0x1c0501002018032, 0x7014040080608c031, 0x7014040080600c031, 0x1c05010020180308c030, 0x7014040080600c431, 0x1c05010020180308c430, 0x7014040080608c251, 0x7014040080600c251, 0x1c05010020180308c250, 0x70140400803018231]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_1 : ∀ m ∈ g29_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_1 all_nil (by decide +kernel)

def g29_2 : List (ℕ × List ℕ) := decodeGroup [0x1c050100200c0608c230, 0x1c050100200c062, 0x7014040080308c061, 0x70140400803018061, 0x1c050100200c0608c060, 0x70140400803018431, 0x1c050100200c0608c430, 0x7014040080308c261, 0x70140400803018261, 0x1c050100200c0608c260, 0x701404018030084c1, 0x1c050100600c0208c4c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_2 : ∀ m ∈ g29_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_2 all_nil (by decide +kernel)

def g29_3 : List (ℕ × List ℕ) := decodeGroup [0x1c050100600d9c2, 0x7014040180308d9c1, 0x701404018030099c1, 0x1c050100600c0208d9c0, 0x701404018030087c1, 0x1c050100600c0208c7c0, 0x1c050100600d9d2, 0x7014040180308d9d1, 0x701404018030099d1, 0x1c050100600c0208d9d0, 0x701402018030113a1, 0x1c050080600c0408d3a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_3 : ∀ m ∈ g29_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_3 all_nil (by decide +kernel)

def g29_4 : List (ℕ × List ℕ) := decodeGroup [0x701402018030119e1, 0x1c050080600c0408d9e0, 0x70140201803011561, 0x1c050080600c0408d560, 0x701402018030119f1, 0x1c050080600c0408d9f0, 0x70100201803015701, 0x1c040080600c0508d700, 0x70100201803015a01, 0x1c040080600c0508da00, 0x70100201803015881, 0x1c040080600c0508d880]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_4 : ∀ m ∈ g29_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_4 all_nil (by decide +kernel)

def g29_5 : List (ℕ × List ℕ) := decodeGroup [0x70100201803015a11, 0x1c040080600c0508da10, 0x5010020180301da21, 0x14040080600c0708da20, 0x5010020180301da31, 0x14040080600c0708da30, 0x5010020180301da41, 0x14040080600c0708da40, 0x5010020180301da51, 0x14040080600c0708da50, 0x1c050100208c0600c230, 0x1c050100208c242]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_5 : ∀ m ∈ g29_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_5 all_nil (by decide +kernel)

def g29_6 : List (ℕ × List ℕ) := decodeGroup [0x7014040082300c241, 0x70140400823018241, 0x1c050100208c0600c240, 0x70140400823018251, 0x1c050100208c0600c250, 0x7014040082300c261, 0x1c050100208c0600c260, 0x1c050100608c0200c010, 0x1c050100608c0200c080, 0x1c050100608c0200c0a0, 0x1c050100608c0200c090, 0x1c050080608c0400c1b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_6 : ∀ m ∈ g29_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_6 all_nil (by decide +kernel)

def g29_7 : List (ℕ × List ℕ) := decodeGroup [0x1c050080608c0400c1c0, 0x1c050080608c0400c1d0, 0x1c050080608c0400c1e0, 0x1c040080608c0500c1f0, 0x1c040080608c0500c200, 0x1c040080608c0500c210, 0x1c040080608c0500c220, 0x14040080608c0700c270, 0x14040080608c0700c280, 0x14040080608c0700c290, 0x14040080608c0700c2a0, 0x70140400c23008131]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_7 : ∀ m ∈ g29_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_7 all_nil (by decide +kernel)

def g29_8 : List (ℕ × List ℕ) := decodeGroup [0x1c050100308c02018130, 0x1c050100308c02018140, 0x1c050100308c02018160, 0x70140400c23008151, 0x1c050100308c02018150, 0x70140200c230102f1, 0x1c050080308c040182f0, 0x1c050080308c04018300, 0x1c050080308c04018320, 0x70140200c23010311, 0x1c050080308c04018310, 0x70100200c23014371]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_8 : ∀ m ∈ g29_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_8 all_nil (by decide +kernel)

def g29_9 : List (ℕ × List ℕ) := decodeGroup [0x1c040080308c05018370, 0x1c040080308c05018380, 0x1c040080308c050183a0, 0x70100200c23014391, 0x1c040080308c05018390, 0x14040080308c070183f0, 0x50100200c2301c401, 0x14040080308c07018400, 0x50100200c2301c411, 0x14040080308c07018410, 0x14040080308c07018420, 0x1c050180308c040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_9 : ∀ m ∈ g29_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_9 all_nil (by decide +kernel)

def g29_10 : List (ℕ × List ℕ) := decodeGroup [0x1c050180308c040080c0, 0x1c050180308c040080d0, 0x1c050180308c040080e0, 0x1c040180308c050080f0, 0x1c040180308c05008100, 0x1c040180308c05008110, 0x1c040180308c05008120, 0x14040180308c07008170, 0x14040180308c07008180, 0x14040180308c07008190, 0x14040180308c070081a0, 0x1c020180308c050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_10 : ∀ m ∈ g29_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_10 all_nil (by decide +kernel)

def g29_11 : List (ℕ × List ℕ) := decodeGroup [0x1c020180308c050102c0, 0x1c020180308c050102d0, 0x1c020180308c050102e0, 0x14020180308c07010330, 0x14020180308c07010340, 0x14020180308c07010350, 0x14020180308c07010360, 0x10020180308c070143b0, 0x10020180308c070143c0, 0x10020180308c070143d0, 0x10020180308c070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_11 : ∀ m ∈ g29_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_11 all_nil (by decide +kernel)

def g29 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c232]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29 : ∀ m ∈ g29, Dead 8 m.1 m.2 :=
  dead_group (g29_1 ++ (g29_2 ++ (g29_3 ++ (g29_4 ++ (g29_5 ++ (g29_6 ++ (g29_7 ++ (g29_8 ++ (g29_9 ++ (g29_10 ++ g29_11)))))))))) 6 8 g29 (all_append d29_1 (all_append d29_2 (all_append d29_3 (all_append d29_4 (all_append d29_5 (all_append d29_6 (all_append d29_7 (all_append d29_8 (all_append d29_9 (all_append d29_10 d29_11)))))))))) (by decide +kernel)

def g30_1 : List (ℕ × List ℕ) := decodeGroup [0x1c0501002018032, 0x70140400806090031, 0x7014040080600c031, 0x1c050100201803090030, 0x7014040080600c241, 0x1c050100201803090240, 0x70140400806090261, 0x7014040080600c261, 0x1c050100201803090260, 0x7014040080600c431, 0x1c050100201803090430, 0x1c050100200c062]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_1 : ∀ m ∈ g30_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_1 all_nil (by decide +kernel)

def g30_2 : List (ℕ × List ℕ) := decodeGroup [0x70140400803090061, 0x70140400803018061, 0x1c050100200c06090060, 0x70140400803018241, 0x1c050100200c06090240, 0x70140400803090251, 0x70140400803018251, 0x1c050100200c06090250, 0x70140400803018431, 0x1c050100200c06090430, 0x1c050100600da62, 0x70140401803091a61]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_2 : ∀ m ∈ g30_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_2 all_nil (by decide +kernel)

def g30_3 : List (ℕ × List ℕ) := decodeGroup [0x70140401803009a61, 0x1c050100600c02091a60, 0x701404018030085d1, 0x1c050100600c020905d0, 0x1c050100600da72, 0x70140401803091a71, 0x70140401803009a71, 0x1c050100600c02091a70, 0x701404018030086e1, 0x1c050100600c020906e0, 0x70140201803011a81, 0x1c050080600c04091a80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_3 : ∀ m ∈ g30_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_3 all_nil (by decide +kernel)

def g30_4 : List (ℕ × List ℕ) := decodeGroup [0x70140201803011491, 0x1c050080600c04091490, 0x70140201803011a91, 0x1c050080600c04091a90, 0x70140201803011661, 0x1c050080600c04091660, 0x70100201803015aa1, 0x1c040080600c05091aa0, 0x701002018030157d1, 0x1c040080600c050917d0, 0x70100201803015ab1, 0x1c040080600c05091ab0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_4 : ∀ m ∈ g30_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_4 all_nil (by decide +kernel)

def g30_5 : List (ℕ × List ℕ) := decodeGroup [0x70100201803015961, 0x1c040080600c05091960, 0x14040080600dac2, 0x50100201803091ac1, 0x5010020180301dac1, 0x14040080600c07091ac0, 0x5010020180301dad1, 0x14040080600c07091ad0, 0x14040080600dae2, 0x50100201803091ae1, 0x5010020180301dae1, 0x14040080600c07091ae0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_5 : ∀ m ∈ g30_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_5 all_nil (by decide +kernel)

def g30_6 : List (ℕ × List ℕ) := decodeGroup [0x5010020180301daf1, 0x14040080600c07091af0, 0x1c0501002090232, 0x7014040082400c231, 0x70140400824018231, 0x1c05010020900600c230, 0x1c05010020900600c240, 0x7014040082400c251, 0x1c05010020900600c250, 0x70140400824018261, 0x1c05010020900600c260, 0x1c05010060900200c010]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_6 : ∀ m ∈ g30_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_6 all_nil (by decide +kernel)

def g30_7 : List (ℕ × List ℕ) := decodeGroup [0x1c05010060900200c080, 0x1c05010060900200c0a0, 0x1c05010060900200c090, 0x1c05008060900400c1b0, 0x1c05008060900400c1c0, 0x1c05008060900400c1d0, 0x1c05008060900400c1e0, 0x1c04008060900500c1f0, 0x1c04008060900500c200, 0x1c04008060900500c210, 0x1c04008060900500c220, 0x1404008060900700c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_7 : ∀ m ∈ g30_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_7 all_nil (by decide +kernel)

def g30_8 : List (ℕ × List ℕ) := decodeGroup [0x1404008060900700c280, 0x1404008060900700c290, 0x1404008060900700c2a0, 0x1c050100309002018130, 0x70140400c24008141, 0x1c050100309002018140, 0x70140400c24008161, 0x1c050100309002018160, 0x1c050100309002018150, 0x1c0500803090040182f0, 0x1c050080309004018300, 0x1c050080309004018320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_8 : ∀ m ∈ g30_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_8 all_nil (by decide +kernel)

def g30_9 : List (ℕ × List ℕ) := decodeGroup [0x1c050080309004018310, 0x1c040080309005018370, 0x1c040080309005018380, 0x1c0400803090050183a0, 0x1c040080309005018390, 0x50100200c2401c3f1, 0x140400803090070183f0, 0x14040080309007018400, 0x14040080309007018410, 0x50100200c2401c421, 0x14040080309007018420, 0x1c0501803090040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_9 : ∀ m ∈ g30_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_9 all_nil (by decide +kernel)

def g30_10 : List (ℕ × List ℕ) := decodeGroup [0x1c0501803090040080c0, 0x1c0501803090040080d0, 0x1c0501803090040080e0, 0x1c0401803090050080f0, 0x1c040180309005008100, 0x1c040180309005008110, 0x1c040180309005008120, 0x14040180309007008170, 0x14040180309007008180, 0x14040180309007008190, 0x140401803090070081a0, 0x1c0201803090050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_10 : ∀ m ∈ g30_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_10 all_nil (by decide +kernel)

def g30_11 : List (ℕ × List ℕ) := decodeGroup [0x1c0201803090050102c0, 0x1c0201803090050102d0, 0x1c0201803090050102e0, 0x14020180309007010330, 0x14020180309007010340, 0x14020180309007010350, 0x14020180309007010360, 0x100201803090070143b0, 0x100201803090070143c0, 0x100201803090070143d0, 0x100201803090070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_11 : ∀ m ∈ g30_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_11 all_nil (by decide +kernel)

def g30 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c242]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30 : ∀ m ∈ g30, Dead 8 m.1 m.2 :=
  dead_group (g30_1 ++ (g30_2 ++ (g30_3 ++ (g30_4 ++ (g30_5 ++ (g30_6 ++ (g30_7 ++ (g30_8 ++ (g30_9 ++ (g30_10 ++ g30_11)))))))))) 6 8 g30 (all_append d30_1 (all_append d30_2 (all_append d30_3 (all_append d30_4 (all_append d30_5 (all_append d30_6 (all_append d30_7 (all_append d30_8 (all_append d30_9 (all_append d30_10 d30_11)))))))))) (by decide +kernel)

def g31_1 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c251, 0x1c050100201803094250, 0x1c0501002018032, 0x70140400806094031, 0x7014040080600c031, 0x1c050100201803094030, 0x7014040080600c431, 0x1c050100201803094430, 0x70140400806094231, 0x7014040080600c231, 0x1c050100201803094230, 0x70140400803018431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_1 : ∀ m ∈ g31_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_1 all_nil (by decide +kernel)

def g31_2 : List (ℕ × List ℕ) := decodeGroup [0x1c050100200c06094430, 0x70140400803094241, 0x70140400803018241, 0x1c050100200c06094240, 0x70140400803018251, 0x1c050100200c06094250, 0x1c050100200c062, 0x70140400803094061, 0x70140400803018061, 0x1c050100200c06094060, 0x701404018030084e1, 0x1c050100600c020944e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_2 : ∀ m ∈ g31_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_2 all_nil (by decide +kernel)

def g31_3 : List (ℕ × List ℕ) := decodeGroup [0x70140401803009b01, 0x1c050100600c02095b00, 0x701404018030087e1, 0x1c050100600c020947e0, 0x70140401803009b11, 0x1c050100600c02095b10, 0x701402018030113c1, 0x1c050080600c040953c0, 0x70140201803011b21, 0x1c050080600c04095b20, 0x70140201803011581, 0x1c050080600c04095580]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_3 : ∀ m ∈ g31_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_3 all_nil (by decide +kernel)

def g31_4 : List (ℕ × List ℕ) := decodeGroup [0x70140201803011b31, 0x1c050080600c04095b30, 0x70100201803015721, 0x1c040080600c05095720, 0x70100201803015b41, 0x1c040080600c05095b40, 0x701002018030158a1, 0x1c040080600c050958a0, 0x70100201803015b51, 0x1c040080600c05095b50, 0x5010020180301db61, 0x14040080600c07095b60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_4 : ∀ m ∈ g31_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_4 all_nil (by decide +kernel)

def g31_5 : List (ℕ × List ℕ) := decodeGroup [0x5010020180301db71, 0x14040080600c07095b70, 0x5010020180301db81, 0x14040080600c07095b80, 0x5010020180301db91, 0x14040080600c07095b90, 0x70140400825018231, 0x1c05010020940600c230, 0x7014040082500c241, 0x1c05010020940600c240, 0x1c05010020940600c250, 0x1c0501002094262]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_5 : ∀ m ∈ g31_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_5 all_nil (by decide +kernel)

def g31_6 : List (ℕ × List ℕ) := decodeGroup [0x7014040082500c261, 0x70140400825018261, 0x1c05010020940600c260, 0x1c05010060940200c010, 0x1c05010060940200c080, 0x1c05010060940200c0a0, 0x1c05010060940200c090, 0x1c05008060940400c1b0, 0x1c05008060940400c1c0, 0x1c05008060940400c1d0, 0x1c05008060940400c1e0, 0x1c04008060940500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_6 : ∀ m ∈ g31_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_6 all_nil (by decide +kernel)

def g31_7 : List (ℕ × List ℕ) := decodeGroup [0x1c04008060940500c200, 0x1c04008060940500c210, 0x1c04008060940500c220, 0x1404008060940700c270, 0x1404008060940700c280, 0x1404008060940700c290, 0x1404008060940700c2a0, 0x70140400c25008131, 0x1c050100309402018130, 0x1c050100309402018140, 0x1c050100309402018160, 0x70140400c25008151]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_7 : ∀ m ∈ g31_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_7 all_nil (by decide +kernel)

def g31_8 : List (ℕ × List ℕ) := decodeGroup [0x1c050100309402018150, 0x70140200c250102f1, 0x1c0500803094040182f0, 0x1c050080309404018300, 0x1c050080309404018320, 0x70140200c25010311, 0x1c050080309404018310, 0x70100200c25014371, 0x1c040080309405018370, 0x1c040080309405018380, 0x1c0400803094050183a0, 0x70100200c25014391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_8 : ∀ m ∈ g31_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_8 all_nil (by decide +kernel)

def g31_9 : List (ℕ × List ℕ) := decodeGroup [0x1c040080309405018390, 0x140400803094070183f0, 0x50100200c2501c401, 0x14040080309407018400, 0x50100200c2501c411, 0x14040080309407018410, 0x14040080309407018420, 0x1c0501803094040080b0, 0x1c0501803094040080c0, 0x1c0501803094040080d0, 0x1c0501803094040080e0, 0x1c0401803094050080f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_9 : ∀ m ∈ g31_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_9 all_nil (by decide +kernel)

def g31_10 : List (ℕ × List ℕ) := decodeGroup [0x1c040180309405008100, 0x1c040180309405008110, 0x1c040180309405008120, 0x14040180309407008170, 0x14040180309407008180, 0x14040180309407008190, 0x140401803094070081a0, 0x1c0201803094050102b0, 0x1c0201803094050102c0, 0x1c0201803094050102d0, 0x1c0201803094050102e0, 0x14020180309407010330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_10 : ∀ m ∈ g31_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_10 all_nil (by decide +kernel)

def g31_11 : List (ℕ × List ℕ) := decodeGroup [0x14020180309407010340, 0x14020180309407010350, 0x14020180309407010360, 0x100201803094070143b0, 0x100201803094070143c0, 0x100201803094070143d0, 0x100201803094070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_11 : ∀ m ∈ g31_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_11 all_nil (by decide +kernel)

def g31 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c252]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31 : ∀ m ∈ g31, Dead 8 m.1 m.2 :=
  dead_group (g31_1 ++ (g31_2 ++ (g31_3 ++ (g31_4 ++ (g31_5 ++ (g31_6 ++ (g31_7 ++ (g31_8 ++ (g31_9 ++ (g31_10 ++ g31_11)))))))))) 6 8 g31 (all_append d31_1 (all_append d31_2 (all_append d31_3 (all_append d31_4 (all_append d31_5 (all_append d31_6 (all_append d31_7 (all_append d31_8 (all_append d31_9 (all_append d31_10 d31_11)))))))))) (by decide +kernel)

def g32_1 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c431, 0x1c050100201803098430, 0x70140400806098241, 0x7014040080600c241, 0x1c050100201803098240, 0x7014040080600c261, 0x1c050100201803098260, 0x1c0501002018032, 0x70140400806098031, 0x7014040080600c031, 0x1c050100201803098030, 0x70140400803018261]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_1 : ∀ m ∈ g32_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_1 all_nil (by decide +kernel)

def g32_2 : List (ℕ × List ℕ) := decodeGroup [0x1c050100200c06098260, 0x1c050100200c062, 0x70140400803098061, 0x70140400803018061, 0x1c050100200c06098060, 0x70140400803018431, 0x1c050100200c06098430, 0x70140400803098231, 0x70140400803018231, 0x1c050100200c06098230, 0x701404018030086c1, 0x1c050100600c020986c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_2 : ∀ m ∈ g32_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_2 all_nil (by decide +kernel)

def g32_3 : List (ℕ × List ℕ) := decodeGroup [0x70140401803009ba1, 0x1c050100600c02099ba0, 0x701404018030085f1, 0x1c050100600c020985f0, 0x70140401803009bb1, 0x1c050100600c02099bb0, 0x70140201803011641, 0x1c050080600c04099640, 0x70140201803011bc1, 0x1c050080600c04099bc0, 0x701402018030114b1, 0x1c050080600c040994b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_3 : ∀ m ∈ g32_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_3 all_nil (by decide +kernel)

def g32_4 : List (ℕ × List ℕ) := decodeGroup [0x70140201803011bd1, 0x1c050080600c04099bd0, 0x70100201803015941, 0x1c040080600c05099940, 0x70100201803015be1, 0x1c040080600c05099be0, 0x701002018030157f1, 0x1c040080600c050997f0, 0x70100201803015bf1, 0x1c040080600c05099bf0, 0x5010020180301dc01, 0x14040080600c07099c00]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_4 : ∀ m ∈ g32_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_4 all_nil (by decide +kernel)

def g32_5 : List (ℕ × List ℕ) := decodeGroup [0x5010020180301dc11, 0x14040080600c07099c10, 0x5010020180301dc21, 0x14040080600c07099c20, 0x5010020180301dc31, 0x14040080600c07099c30, 0x7014040082600c231, 0x1c05010020980600c230, 0x70140400826018241, 0x1c05010020980600c240, 0x1c0501002098252, 0x7014040082600c251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_5 : ∀ m ∈ g32_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_5 all_nil (by decide +kernel)

def g32_6 : List (ℕ × List ℕ) := decodeGroup [0x70140400826018251, 0x1c05010020980600c250, 0x1c05010020980600c260, 0x1c05010060980200c010, 0x1c05010060980200c080, 0x1c05010060980200c0a0, 0x1c05010060980200c090, 0x1c05008060980400c1b0, 0x1c05008060980400c1c0, 0x1c05008060980400c1d0, 0x1c05008060980400c1e0, 0x1c04008060980500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_6 : ∀ m ∈ g32_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_6 all_nil (by decide +kernel)

def g32_7 : List (ℕ × List ℕ) := decodeGroup [0x1c04008060980500c200, 0x1c04008060980500c210, 0x1c04008060980500c220, 0x1404008060980700c270, 0x1404008060980700c280, 0x1404008060980700c290, 0x1404008060980700c2a0, 0x1c050100309802018130, 0x70140400c26008141, 0x1c050100309802018140, 0x70140400c26008161, 0x1c050100309802018160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_7 : ∀ m ∈ g32_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_7 all_nil (by decide +kernel)

def g32_8 : List (ℕ × List ℕ) := decodeGroup [0x1c050100309802018150, 0x1c0500803098040182f0, 0x1c050080309804018300, 0x1c050080309804018320, 0x1c050080309804018310, 0x1c040080309805018370, 0x1c040080309805018380, 0x1c0400803098050183a0, 0x1c040080309805018390, 0x50100200c2601c3f1, 0x140400803098070183f0, 0x14040080309807018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_8 : ∀ m ∈ g32_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_8 all_nil (by decide +kernel)

def g32_9 : List (ℕ × List ℕ) := decodeGroup [0x14040080309807018410, 0x50100200c2601c421, 0x14040080309807018420, 0x1c0501803098040080b0, 0x1c0501803098040080c0, 0x1c0501803098040080d0, 0x1c0501803098040080e0, 0x1c0401803098050080f0, 0x1c040180309805008100, 0x1c040180309805008110, 0x1c040180309805008120, 0x14040180309807008170]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_9 : ∀ m ∈ g32_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_9 all_nil (by decide +kernel)

def g32_10 : List (ℕ × List ℕ) := decodeGroup [0x14040180309807008180, 0x14040180309807008190, 0x140401803098070081a0, 0x1c0201803098050102b0, 0x1c0201803098050102c0, 0x1c0201803098050102d0, 0x1c0201803098050102e0, 0x14020180309807010330, 0x14020180309807010340, 0x14020180309807010350, 0x14020180309807010360, 0x100201803098070143b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_10 : ∀ m ∈ g32_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_10 all_nil (by decide +kernel)

def g32_11 : List (ℕ × List ℕ) := decodeGroup [0x100201803098070143c0, 0x100201803098070143d0, 0x100201803098070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_11 : ∀ m ∈ g32_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_11 all_nil (by decide +kernel)

def g32 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c262]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32 : ∀ m ∈ g32, Dead 8 m.1 m.2 :=
  dead_group (g32_1 ++ (g32_2 ++ (g32_3 ++ (g32_4 ++ (g32_5 ++ (g32_6 ++ (g32_7 ++ (g32_8 ++ (g32_9 ++ (g32_10 ++ g32_11)))))))))) 6 8 g32 (all_append d32_1 (all_append d32_2 (all_append d32_3 (all_append d32_4 (all_append d32_5 (all_append d32_6 (all_append d32_7 (all_append d32_8 (all_append d32_9 (all_append d32_10 d32_11)))))))))) (by decide +kernel)

def g33_1 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c271, 0x18050100201c0309c270, 0x18050100201c032, 0x6014040080709c031, 0x6014040080700c031, 0x18050100201c0309c030, 0x6014040080700c431, 0x18050100201c0309c430, 0x6014040080709c291, 0x6014040080700c291, 0x18050100201c0309c290, 0x6014040080301c271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_1 : ∀ m ∈ g33_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_1 all_nil (by decide +kernel)

def g33_2 : List (ℕ × List ℕ) := decodeGroup [0x18050100200c0709c270, 0x18050100200c072, 0x6014040080309c071, 0x6014040080301c071, 0x18050100200c0709c070, 0x6014040080301c431, 0x18050100200c0709c430, 0x6014040080309c2a1, 0x6014040080301c2a1, 0x18050100200c0709c2a0, 0x60140401c03008501, 0x18050100700c0209c500]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_2 : ∀ m ∈ g33_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_2 all_nil (by decide +kernel)

def g33_3 : List (ℕ × List ℕ) := decodeGroup [0x60140401c03009c41, 0x18050100700c0209dc40, 0x60140401c03008801, 0x18050100700c0209c800, 0x60140401c03009c51, 0x18050100700c0209dc50, 0x60140201c030113e1, 0x18050080700c0409d3e0, 0x60140201c03011c61, 0x18050080700c0409dc60, 0x60140201c030115a1, 0x18050080700c0409d5a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_3 : ∀ m ∈ g33_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_3 all_nil (by decide +kernel)

def g33_4 : List (ℕ × List ℕ) := decodeGroup [0x60140201c03011c71, 0x18050080700c0409dc70, 0x60100201c03015741, 0x18040080700c0509d740, 0x60100201c03015c81, 0x18040080700c0509dc80, 0x60100201c030158c1, 0x18040080700c0509d8c0, 0x60100201c03015c91, 0x18040080700c0509dc90, 0x50100201c03019a21, 0x14040080700c0609da20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_4 : ∀ m ∈ g33_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_4 all_nil (by decide +kernel)

def g33_5 : List (ℕ × List ℕ) := decodeGroup [0x50100201c03019ca1, 0x14040080700c0609dca0, 0x50100201c03019b61, 0x14040080700c0609db60, 0x50100201c03019cb1, 0x14040080700c0609dcb0, 0x18050100209c0700c270, 0x18050100209c282, 0x6014040082700c281, 0x6014040082701c281, 0x18050100209c0700c280, 0x6014040082701c291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_5 : ∀ m ∈ g33_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_5 all_nil (by decide +kernel)

def g33_6 : List (ℕ × List ℕ) := decodeGroup [0x18050100209c0700c290, 0x6014040082700c2a1, 0x18050100209c0700c2a0, 0x18050100709c0200c010, 0x18050100709c0200c080, 0x18050100709c0200c0a0, 0x18050100709c0200c090, 0x18050080709c0400c1b0, 0x18050080709c0400c1c0, 0x18050080709c0400c1d0, 0x18050080709c0400c1e0, 0x18040080709c0500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_6 : ∀ m ∈ g33_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_6 all_nil (by decide +kernel)

def g33_7 : List (ℕ × List ℕ) := decodeGroup [0x18040080709c0500c200, 0x18040080709c0500c210, 0x18040080709c0500c220, 0x14040080709c0600c230, 0x14040080709c0600c240, 0x14040080709c0600c250, 0x14040080709c0600c260, 0x60140400c27008171, 0x18050100309c0201c170, 0x18050100309c0201c180, 0x18050100309c0201c1a0, 0x60140400c27008191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_7 : ∀ m ∈ g33_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_7 all_nil (by decide +kernel)

def g33_8 : List (ℕ × List ℕ) := decodeGroup [0x18050100309c0201c190, 0x60140200c27010331, 0x18050080309c0401c330, 0x18050080309c0401c340, 0x18050080309c0401c360, 0x60140200c27010351, 0x18050080309c0401c350, 0x60100200c270143b1, 0x18040080309c0501c3b0, 0x18040080309c0501c3c0, 0x18040080309c0501c3e0, 0x60100200c270143d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_8 : ∀ m ∈ g33_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_8 all_nil (by decide +kernel)

def g33_9 : List (ℕ × List ℕ) := decodeGroup [0x18040080309c0501c3d0, 0x50100200c270183f1, 0x14040080309c0601c3f0, 0x14040080309c0601c400, 0x14040080309c0601c420, 0x50100200c27018411, 0x14040080309c0601c410, 0x180501c0309c040080b0, 0x180501c0309c040080c0, 0x180501c0309c040080d0, 0x180501c0309c040080e0, 0x180401c0309c050080f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_9 : ∀ m ∈ g33_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_9 all_nil (by decide +kernel)

def g33_10 : List (ℕ × List ℕ) := decodeGroup [0x180401c0309c05008100, 0x180401c0309c05008110, 0x180401c0309c05008120, 0x140401c0309c06008130, 0x140401c0309c06008140, 0x140401c0309c06008150, 0x140401c0309c06008160, 0x180201c0309c050102b0, 0x180201c0309c050102c0, 0x180201c0309c050102d0, 0x180201c0309c050102e0, 0x140201c0309c060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_10 : ∀ m ∈ g33_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_10 all_nil (by decide +kernel)

def g33_11 : List (ℕ × List ℕ) := decodeGroup [0x140201c0309c06010300, 0x140201c0309c06010310, 0x140201c0309c06010320, 0x100201c0309c06014370, 0x100201c0309c06014380, 0x100201c0309c06014390, 0x100201c0309c060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_11 : ∀ m ∈ g33_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_11 all_nil (by decide +kernel)

def g33 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c272]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33 : ∀ m ∈ g33, Dead 8 m.1 m.2 :=
  dead_group (g33_1 ++ (g33_2 ++ (g33_3 ++ (g33_4 ++ (g33_5 ++ (g33_6 ++ (g33_7 ++ (g33_8 ++ (g33_9 ++ (g33_10 ++ g33_11)))))))))) 6 8 g33 (all_append d33_1 (all_append d33_2 (all_append d33_3 (all_append d33_4 (all_append d33_5 (all_append d33_6 (all_append d33_7 (all_append d33_8 (all_append d33_9 (all_append d33_10 d33_11)))))))))) (by decide +kernel)

def g34_1 : List (ℕ × List ℕ) := decodeGroup [0x18050100201c032, 0x601404008070a0031, 0x6014040080700c031, 0x18050100201c030a0030, 0x6014040080700c281, 0x18050100201c030a0280, 0x601404008070a02a1, 0x6014040080700c2a1, 0x18050100201c030a02a0, 0x6014040080700c431, 0x18050100201c030a0430, 0x18050100200c072]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_1 : ∀ m ∈ g34_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_1 all_nil (by decide +kernel)

def g34_2 : List (ℕ × List ℕ) := decodeGroup [0x601404008030a0071, 0x6014040080301c071, 0x18050100200c070a0070, 0x6014040080301c281, 0x18050100200c070a0280, 0x601404008030a0291, 0x6014040080301c291, 0x18050100200c070a0290, 0x6014040080301c431, 0x18050100200c070a0430, 0x60140401c03009cc1, 0x18050100700c020a1cc0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_2 : ∀ m ∈ g34_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_2 all_nil (by decide +kernel)

def g34_3 : List (ℕ × List ℕ) := decodeGroup [0x60140401c03008611, 0x18050100700c020a0610, 0x60140401c03009cd1, 0x18050100700c020a1cd0, 0x60140401c03008721, 0x18050100700c020a0720, 0x60140201c03011ce1, 0x18050080700c040a1ce0, 0x60140201c030114d1, 0x18050080700c040a14d0, 0x60140201c03011cf1, 0x18050080700c040a1cf0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_3 : ∀ m ∈ g34_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_3 all_nil (by decide +kernel)

def g34_4 : List (ℕ × List ℕ) := decodeGroup [0x60140201c030116a1, 0x18050080700c040a16a0, 0x60100201c03015d01, 0x18040080700c050a1d00, 0x60100201c03015811, 0x18040080700c050a1810, 0x60100201c03015d11, 0x18040080700c050a1d10, 0x60100201c030159a1, 0x18040080700c050a19a0, 0x50100201c03019d21, 0x14040080700c060a1d20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_4 : ∀ m ∈ g34_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_4 all_nil (by decide +kernel)

def g34_5 : List (ℕ × List ℕ) := decodeGroup [0x50100201c03019ad1, 0x14040080700c060a1ad0, 0x50100201c03019d31, 0x14040080700c060a1d30, 0x50100201c03019c21, 0x14040080700c060a1c20, 0x1805010020a0272, 0x6014040082800c271, 0x6014040082801c271, 0x1805010020a00700c270, 0x1805010020a00700c280, 0x6014040082800c291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_5 : ∀ m ∈ g34_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_5 all_nil (by decide +kernel)

def g34_6 : List (ℕ × List ℕ) := decodeGroup [0x1805010020a00700c290, 0x6014040082801c2a1, 0x1805010020a00700c2a0, 0x1805010070a00200c010, 0x1805010070a00200c080, 0x1805010070a00200c0a0, 0x1805010070a00200c090, 0x1805008070a00400c1b0, 0x1805008070a00400c1c0, 0x1805008070a00400c1d0, 0x1805008070a00400c1e0, 0x1804008070a00500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_6 : ∀ m ∈ g34_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_6 all_nil (by decide +kernel)

def g34_7 : List (ℕ × List ℕ) := decodeGroup [0x1804008070a00500c200, 0x1804008070a00500c210, 0x1804008070a00500c220, 0x1404008070a00600c230, 0x1404008070a00600c240, 0x1404008070a00600c250, 0x1404008070a00600c260, 0x1805010030a00201c170, 0x1805010030a00201c180, 0x1805010030a00201c1a0, 0x1805010030a00201c190, 0x1805008030a00401c330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_7 : ∀ m ∈ g34_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_7 all_nil (by decide +kernel)

def g34_8 : List (ℕ × List ℕ) := decodeGroup [0x1805008030a00401c340, 0x1805008030a00401c360, 0x1805008030a00401c350, 0x1804008030a00501c3b0, 0x1804008030a00501c3c0, 0x1804008030a00501c3e0, 0x1804008030a00501c3d0, 0x1404008030a00601c3f0, 0x1404008030a00601c400, 0x1404008030a00601c420, 0x1404008030a00601c410, 0x180501c030a0040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_8 : ∀ m ∈ g34_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_8 all_nil (by decide +kernel)

def g34_9 : List (ℕ × List ℕ) := decodeGroup [0x180501c030a0040080c0, 0x180501c030a0040080d0, 0x180501c030a0040080e0, 0x180401c030a0050080f0, 0x180401c030a005008100, 0x180401c030a005008110, 0x180401c030a005008120, 0x140401c030a006008130, 0x140401c030a006008140, 0x140401c030a006008150, 0x140401c030a006008160, 0x180201c030a0050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_9 : ∀ m ∈ g34_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_9 all_nil (by decide +kernel)

def g34_10 : List (ℕ × List ℕ) := decodeGroup [0x180201c030a0050102c0, 0x180201c030a0050102d0, 0x180201c030a0050102e0, 0x140201c030a0060102f0, 0x140201c030a006010300, 0x140201c030a006010310, 0x140201c030a006010320, 0x100201c030a006014370, 0x100201c030a006014380, 0x100201c030a006014390, 0x100201c030a0060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_10 : ∀ m ∈ g34_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_10 all_nil (by decide +kernel)

def g34 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c282]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34 : ∀ m ∈ g34, Dead 8 m.1 m.2 :=
  dead_group (g34_1 ++ (g34_2 ++ (g34_3 ++ (g34_4 ++ (g34_5 ++ (g34_6 ++ (g34_7 ++ (g34_8 ++ (g34_9 ++ g34_10))))))))) 6 8 g34 (all_append d34_1 (all_append d34_2 (all_append d34_3 (all_append d34_4 (all_append d34_5 (all_append d34_6 (all_append d34_7 (all_append d34_8 (all_append d34_9 d34_10))))))))) (by decide +kernel)

def g35_1 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c291, 0x18050100201c030a4290, 0x18050100201c032, 0x601404008070a4031, 0x6014040080700c031, 0x18050100201c030a4030, 0x6014040080700c431, 0x18050100201c030a4430, 0x601404008070a4271, 0x6014040080700c271, 0x18050100201c030a4270, 0x6014040080301c431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_1 : ∀ m ∈ g35_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_1 all_nil (by decide +kernel)

def g35_2 : List (ℕ × List ℕ) := decodeGroup [0x18050100200c070a4430, 0x601404008030a4281, 0x6014040080301c281, 0x18050100200c070a4280, 0x6014040080301c291, 0x18050100200c070a4290, 0x18050100200c072, 0x601404008030a4071, 0x6014040080301c071, 0x18050100200c070a4070, 0x60140401c03008521, 0x18050100700c020a4520]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_2 : ∀ m ∈ g35_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_2 all_nil (by decide +kernel)

def g35_3 : List (ℕ × List ℕ) := decodeGroup [0x18050100700dd42, 0x60140401c030a5d41, 0x60140401c03009d41, 0x18050100700c020a5d40, 0x60140401c03008821, 0x18050100700c020a4820, 0x18050100700dd52, 0x60140401c030a5d51, 0x60140401c03009d51, 0x18050100700c020a5d50, 0x60140201c03011401, 0x18050080700c040a5400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_3 : ∀ m ∈ g35_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_3 all_nil (by decide +kernel)

def g35_4 : List (ℕ × List ℕ) := decodeGroup [0x18050080700dd62, 0x60140201c030a5d61, 0x60140201c03011d61, 0x18050080700c040a5d60, 0x60140201c030115c1, 0x18050080700c040a55c0, 0x18050080700dd72, 0x60140201c030a5d71, 0x60140201c03011d71, 0x18050080700c040a5d70, 0x60100201c03015761, 0x18040080700c050a5760]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_4 : ∀ m ∈ g35_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_4 all_nil (by decide +kernel)

def g35_5 : List (ℕ × List ℕ) := decodeGroup [0x18040080700dd82, 0x60100201c030a5d81, 0x60100201c03015d81, 0x18040080700c050a5d80, 0x60100201c030158e1, 0x18040080700c050a58e0, 0x18040080700dd92, 0x60100201c030a5d91, 0x60100201c03015d91, 0x18040080700c050a5d90, 0x50100201c03019a41, 0x14040080700c060a5a40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_5 : ∀ m ∈ g35_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_5 all_nil (by decide +kernel)

def g35_6 : List (ℕ × List ℕ) := decodeGroup [0x14040080700dda2, 0x50100201c030a5da1, 0x50100201c03019da1, 0x14040080700c060a5da0, 0x50100201c03019b81, 0x14040080700c060a5b80, 0x14040080700ddb2, 0x50100201c030a5db1, 0x50100201c03019db1, 0x14040080700c060a5db0, 0x6014040082901c271, 0x1805010020a40700c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_6 : ∀ m ∈ g35_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_6 all_nil (by decide +kernel)

def g35_7 : List (ℕ × List ℕ) := decodeGroup [0x6014040082900c281, 0x1805010020a40700c280, 0x1805010020a40700c290, 0x1805010020a42a2, 0x6014040082900c2a1, 0x6014040082901c2a1, 0x1805010020a40700c2a0, 0x1805010070a40200c010, 0x1805010070a40200c080, 0x1805010070a40200c0a0, 0x1805010070a40200c090, 0x1805008070a40400c1b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_7 : ∀ m ∈ g35_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_7 all_nil (by decide +kernel)

def g35_8 : List (ℕ × List ℕ) := decodeGroup [0x1805008070a40400c1c0, 0x1805008070a40400c1d0, 0x1805008070a40400c1e0, 0x1804008070a40500c1f0, 0x1804008070a40500c200, 0x1804008070a40500c210, 0x1804008070a40500c220, 0x1404008070a40600c230, 0x1404008070a40600c240, 0x1404008070a40600c250, 0x1404008070a40600c260, 0x60140400c29008171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_8 : ∀ m ∈ g35_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_8 all_nil (by decide +kernel)

def g35_9 : List (ℕ × List ℕ) := decodeGroup [0x1805010030a40201c170, 0x1805010030a40201c180, 0x1805010030a40201c1a0, 0x60140400c29008191, 0x1805010030a40201c190, 0x60140200c29010331, 0x1805008030a40401c330, 0x1805008030a40401c340, 0x1805008030a40401c360, 0x60140200c29010351, 0x1805008030a40401c350, 0x60100200c290143b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_9 : ∀ m ∈ g35_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_9 all_nil (by decide +kernel)

def g35_10 : List (ℕ × List ℕ) := decodeGroup [0x1804008030a40501c3b0, 0x1804008030a40501c3c0, 0x1804008030a40501c3e0, 0x60100200c290143d1, 0x1804008030a40501c3d0, 0x50100200c290183f1, 0x1404008030a40601c3f0, 0x1404008030a40601c400, 0x1404008030a40601c420, 0x50100200c29018411, 0x1404008030a40601c410, 0x180501c030a4040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_10 : ∀ m ∈ g35_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_10 all_nil (by decide +kernel)

def g35_11 : List (ℕ × List ℕ) := decodeGroup [0x180501c030a4040080c0, 0x180501c030a4040080d0, 0x180501c030a4040080e0, 0x180401c030a4050080f0, 0x180401c030a405008100, 0x180401c030a405008110, 0x180401c030a405008120, 0x140401c030a406008130, 0x140401c030a406008140, 0x140401c030a406008150, 0x140401c030a406008160, 0x180201c030a4050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_11 : ∀ m ∈ g35_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_11 all_nil (by decide +kernel)

def g35_12 : List (ℕ × List ℕ) := decodeGroup [0x180201c030a4050102c0, 0x180201c030a4050102d0, 0x180201c030a4050102e0, 0x140201c030a4060102f0, 0x140201c030a406010300, 0x140201c030a406010310, 0x140201c030a406010320, 0x100201c030a406014370, 0x100201c030a406014380, 0x100201c030a406014390, 0x100201c030a4060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_12 : ∀ m ∈ g35_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_12 all_nil (by decide +kernel)

def g35 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c292]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35 : ∀ m ∈ g35, Dead 8 m.1 m.2 :=
  dead_group (g35_1 ++ (g35_2 ++ (g35_3 ++ (g35_4 ++ (g35_5 ++ (g35_6 ++ (g35_7 ++ (g35_8 ++ (g35_9 ++ (g35_10 ++ (g35_11 ++ g35_12))))))))))) 6 8 g35 (all_append d35_1 (all_append d35_2 (all_append d35_3 (all_append d35_4 (all_append d35_5 (all_append d35_6 (all_append d35_7 (all_append d35_8 (all_append d35_9 (all_append d35_10 (all_append d35_11 d35_12))))))))))) (by decide +kernel)

def g36_1 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c431, 0x18050100201c030a8430, 0x601404008070a8281, 0x6014040080700c281, 0x18050100201c030a8280, 0x6014040080700c2a1, 0x18050100201c030a82a0, 0x18050100201c032, 0x601404008070a8031, 0x6014040080700c031, 0x18050100201c030a8030, 0x6014040080301c2a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_1 : ∀ m ∈ g36_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_1 all_nil (by decide +kernel)

def g36_2 : List (ℕ × List ℕ) := decodeGroup [0x18050100200c070a82a0, 0x18050100200c072, 0x601404008030a8071, 0x6014040080301c071, 0x18050100200c070a8070, 0x6014040080301c431, 0x18050100200c070a8430, 0x601404008030a8271, 0x6014040080301c271, 0x18050100200c070a8270, 0x60140401c03008701, 0x18050100700c020a8700]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_2 : ∀ m ∈ g36_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_2 all_nil (by decide +kernel)

def g36_3 : List (ℕ × List ℕ) := decodeGroup [0x18050100700ddc2, 0x60140401c030a9dc1, 0x60140401c03009dc1, 0x18050100700c020a9dc0, 0x60140401c03008631, 0x18050100700c020a8630, 0x18050100700ddd2, 0x60140401c030a9dd1, 0x60140401c03009dd1, 0x18050100700c020a9dd0, 0x60140201c03011681, 0x18050080700c040a9680]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_3 : ∀ m ∈ g36_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_3 all_nil (by decide +kernel)

def g36_4 : List (ℕ × List ℕ) := decodeGroup [0x60140201c03011de1, 0x18050080700c040a9de0, 0x60140201c030114f1, 0x18050080700c040a94f0, 0x60140201c03011df1, 0x18050080700c040a9df0, 0x60100201c03015981, 0x18040080700c050a9980, 0x60100201c03015e01, 0x18040080700c050a9e00, 0x60100201c03015831, 0x18040080700c050a9830]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_4 : ∀ m ∈ g36_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_4 all_nil (by decide +kernel)

def g36_5 : List (ℕ × List ℕ) := decodeGroup [0x60100201c03015e11, 0x18040080700c050a9e10, 0x50100201c03019c01, 0x14040080700c060a9c00, 0x14040080700de22, 0x50100201c030a9e21, 0x50100201c03019e21, 0x14040080700c060a9e20, 0x50100201c03019af1, 0x14040080700c060a9af0, 0x14040080700de32, 0x50100201c030a9e31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_5 : ∀ m ∈ g36_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_5 all_nil (by decide +kernel)

def g36_6 : List (ℕ × List ℕ) := decodeGroup [0x50100201c03019e31, 0x14040080700c060a9e30, 0x6014040082a00c271, 0x1805010020a80700c270, 0x6014040082a01c281, 0x1805010020a80700c280, 0x1805010020a8292, 0x6014040082a00c291, 0x6014040082a01c291, 0x1805010020a80700c290, 0x1805010020a80700c2a0, 0x1805010070a80200c010]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_6 : ∀ m ∈ g36_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_6 all_nil (by decide +kernel)

def g36_7 : List (ℕ × List ℕ) := decodeGroup [0x1805010070a80200c080, 0x1805010070a80200c0a0, 0x1805010070a80200c090, 0x1805008070a80400c1b0, 0x1805008070a80400c1c0, 0x1805008070a80400c1d0, 0x1805008070a80400c1e0, 0x1804008070a80500c1f0, 0x1804008070a80500c200, 0x1804008070a80500c210, 0x1804008070a80500c220, 0x1404008070a80600c230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_7 : ∀ m ∈ g36_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_7 all_nil (by decide +kernel)

def g36_8 : List (ℕ × List ℕ) := decodeGroup [0x1404008070a80600c240, 0x1404008070a80600c250, 0x1404008070a80600c260, 0x1805010030a80201c170, 0x1805010030a80201c180, 0x1805010030a80201c1a0, 0x1805010030a80201c190, 0x1805008030a80401c330, 0x1805008030a80401c340, 0x1805008030a80401c360, 0x1805008030a80401c350, 0x1804008030a80501c3b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_8 : ∀ m ∈ g36_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_8 all_nil (by decide +kernel)

def g36_9 : List (ℕ × List ℕ) := decodeGroup [0x1804008030a80501c3c0, 0x1804008030a80501c3e0, 0x1804008030a80501c3d0, 0x1404008030a80601c3f0, 0x1404008030a80601c400, 0x1404008030a80601c420, 0x1404008030a80601c410, 0x180501c030a8040080b0, 0x180501c030a8040080c0, 0x180501c030a8040080d0, 0x180501c030a8040080e0, 0x180401c030a8050080f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_9 : ∀ m ∈ g36_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_9 all_nil (by decide +kernel)

def g36_10 : List (ℕ × List ℕ) := decodeGroup [0x180401c030a805008100, 0x180401c030a805008110, 0x180401c030a805008120, 0x140401c030a806008130, 0x140401c030a806008140, 0x140401c030a806008150, 0x140401c030a806008160, 0x180201c030a8050102b0, 0x180201c030a8050102c0, 0x180201c030a8050102d0, 0x180201c030a8050102e0, 0x140201c030a8060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_10 : ∀ m ∈ g36_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_10 all_nil (by decide +kernel)

def g36_11 : List (ℕ × List ℕ) := decodeGroup [0x140201c030a806010300, 0x140201c030a806010310, 0x140201c030a806010320, 0x100201c030a806014370, 0x100201c030a806014380, 0x100201c030a806014390, 0x100201c030a8060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_11 : ∀ m ∈ g36_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_11 all_nil (by decide +kernel)

def g36 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c2a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36 : ∀ m ∈ g36, Dead 8 m.1 m.2 :=
  dead_group (g36_1 ++ (g36_2 ++ (g36_3 ++ (g36_4 ++ (g36_5 ++ (g36_6 ++ (g36_7 ++ (g36_8 ++ (g36_9 ++ (g36_10 ++ g36_11)))))))))) 6 8 g36 (all_append d36_1 (all_append d36_2 (all_append d36_3 (all_append d36_4 (all_append d36_5 (all_append d36_6 (all_append d36_7 (all_append d36_8 (all_append d36_9 (all_append d36_10 d36_11)))))))))) (by decide +kernel)

def g37_1 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102b1, 0x1c0600c02014040ac2b0, 0x1c0600c02014042, 0x701803008050ac041, 0x70180300805010041, 0x1c0600c02014040ac040, 0x70180300805010431, 0x1c0600c02014040ac430, 0x701803008050ac2d1, 0x701803008050102d1, 0x1c0600c02014040ac2d0, 0x701803008040142b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_1 : ∀ m ∈ g37_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_1 all_nil (by decide +kernel)

def g37_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02010050ac2b0, 0x1c0600c02010052, 0x701803008040ac051, 0x70180300804014051, 0x1c0600c02010050ac050, 0x70180300804014431, 0x1c0600c02010050ac430, 0x701803008040ac2e1, 0x701803008040142e1, 0x1c0600c02010050ac2e0, 0x70180301404008861, 0x1c0600c05010020ac860]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_2 : ∀ m ∈ g37_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_2 all_nil (by decide +kernel)

def g37_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301404009e41, 0x1c0600c05010020ade40, 0x70180301404008b01, 0x1c0600c05010020acb00, 0x70180301404009e51, 0x1c0600c05010020ade50, 0x7018020140400d361, 0x1c0600805010030ad360, 0x7018020140400de61, 0x1c0600805010030ade60, 0x7018020140400d601, 0x1c0600805010030ad600]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_3 : ∀ m ∈ g37_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_3 all_nil (by decide +kernel)

def g37_4 : List (ℕ × List ℕ) := decodeGroup [0x7018020140400de71, 0x1c0600805010030ade70, 0x700c0201404019e81, 0x1c0300805010060ade80, 0x700c0201404019e91, 0x1c0300805010060ade90, 0x700c0201404019ea1, 0x1c0300805010060adea0, 0x700c0201404019eb1, 0x1c0300805010060adeb0, 0x600c020140401dec1, 0x180300805010070adec0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_4 : ∀ m ∈ g37_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_4 all_nil (by decide +kernel)

def g37_5 : List (ℕ × List ℕ) := decodeGroup [0x600c020140401ded1, 0x180300805010070aded0, 0x600c020140401dee1, 0x180300805010070adee0, 0x600c020140401def1, 0x180300805010070adef0, 0x1c0600c020ac050102b0, 0x7018030082b0102c1, 0x7018030082b0142c1, 0x1c0600c020ac050102c0, 0x7018030082b0142d1, 0x1c0600c020ac050102d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_5 : ∀ m ∈ g37_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_5 all_nil (by decide +kernel)

def g37_6 : List (ℕ × List ℕ) := decodeGroup [0x7018030082b0102e1, 0x1c0600c020ac050102e0, 0x1c0600c050ac020100b0, 0x1c0600c050ac020100c0, 0x1c0600c050ac020100e0, 0x1c0600c050ac020100d0, 0x7018020142b00c1b1, 0x1c06008050ac030101b0, 0x1c06008050ac030101c0, 0x1c06008050ac030101e0, 0x7018020142b00c1d1, 0x1c06008050ac030101d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_6 : ∀ m ∈ g37_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_6 all_nil (by decide +kernel)

def g37_7 : List (ℕ × List ℕ) := decodeGroup [0x1c03008050ac060102f0, 0x1c03008050ac06010300, 0x1c03008050ac06010310, 0x1c03008050ac06010320, 0x600c020142b01c331, 0x1803008050ac07010330, 0x1803008050ac07010340, 0x1803008050ac07010350, 0x600c020142b01c361, 0x1803008050ac07010360, 0x1c0600c040ac020140f0, 0x1c0600c040ac02014100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_7 : ∀ m ∈ g37_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_7 all_nil (by decide +kernel)

def g37_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c040ac02014120, 0x1c0600c040ac02014110, 0x1c06008040ac030141f0, 0x1c06008040ac03014200, 0x1c06008040ac03014220, 0x1c06008040ac03014210, 0x1c03008040ac06014370, 0x1c03008040ac06014380, 0x1c03008040ac06014390, 0x1c03008040ac060143a0, 0x1803008040ac070143b0, 0x1803008040ac070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_8 : ∀ m ∈ g37_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_8 all_nil (by decide +kernel)

def g37_9 : List (ℕ × List ℕ) := decodeGroup [0x1803008040ac070143d0, 0x1803008040ac070143e0, 0x1c06014040ac03008010, 0x1c06014040ac03008080, 0x1c06014040ac03008090, 0x1c06014040ac030080a0, 0x1c03014040ac06008130, 0x1c03014040ac06008140, 0x1c03014040ac06008150, 0x1c03014040ac06008160, 0x1803014040ac07008170, 0x1803014040ac07008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_9 : ∀ m ∈ g37_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_9 all_nil (by decide +kernel)

def g37_10 : List (ℕ × List ℕ) := decodeGroup [0x1803014040ac07008190, 0x1803014040ac070081a0, 0x1c02014040ac0600c230, 0x1c02014040ac0600c240, 0x1c02014040ac0600c250, 0x1c02014040ac0600c260, 0x1802014040ac0700c270, 0x1802014040ac0700c280, 0x1802014040ac0700c290, 0x1802014040ac0700c2a0, 0xc02014040ac070183f0, 0xc02014040ac07018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_10 : ∀ m ∈ g37_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_10 all_nil (by decide +kernel)

def g37_11 : List (ℕ × List ℕ) := decodeGroup [0xc02014040ac07018410, 0xc02014040ac07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_11 : ∀ m ∈ g37_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_11 all_nil (by decide +kernel)

def g37 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37 : ∀ m ∈ g37, Dead 8 m.1 m.2 :=
  dead_group (g37_1 ++ (g37_2 ++ (g37_3 ++ (g37_4 ++ (g37_5 ++ (g37_6 ++ (g37_7 ++ (g37_8 ++ (g37_9 ++ (g37_10 ++ g37_11)))))))))) 6 8 g37 (all_append d37_1 (all_append d37_2 (all_append d37_3 (all_append d37_4 (all_append d37_5 (all_append d37_6 (all_append d37_7 (all_append d37_8 (all_append d37_9 (all_append d37_10 d37_11)))))))))) (by decide +kernel)

def g38_1 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02014042, 0x701803008050b0041, 0x70180300805010041, 0x1c0600c02014040b0040, 0x701803008050102c1, 0x1c0600c02014040b02c0, 0x701803008050b02e1, 0x701803008050102e1, 0x1c0600c02014040b02e0, 0x70180300805010431, 0x1c0600c02014040b0430, 0x1c0600c02010052]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_1 : ∀ m ∈ g38_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_1 all_nil (by decide +kernel)

def g38_2 : List (ℕ × List ℕ) := decodeGroup [0x701803008040b0051, 0x70180300804014051, 0x1c0600c02010050b0050, 0x701803008040142c1, 0x1c0600c02010050b02c0, 0x701803008040b02d1, 0x701803008040142d1, 0x1c0600c02010050b02d0, 0x70180300804014431, 0x1c0600c02010050b0430, 0x1c0600c05011f02, 0x701803014040b1f01]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_2 : ∀ m ∈ g38_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_2 all_nil (by decide +kernel)

def g38_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301404009f01, 0x1c0600c05010020b1f00, 0x70180301404008951, 0x1c0600c05010020b0950, 0x1c0600c05011f12, 0x701803014040b1f11, 0x70180301404009f11, 0x1c0600c05010020b1f10, 0x70180301404008a41, 0x1c0600c05010020b0a40, 0x7018020140400df21, 0x1c0600805010030b1f20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_3 : ∀ m ∈ g38_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_3 all_nil (by decide +kernel)

def g38_4 : List (ℕ × List ℕ) := decodeGroup [0x7018020140400d451, 0x1c0600805010030b1450, 0x7018020140400df31, 0x1c0600805010030b1f30, 0x7018020140400d541, 0x1c0600805010030b1540, 0x1c0300805011f42, 0x700c02014040b1f41, 0x700c0201404019f41, 0x1c0300805010060b1f40, 0x700c0201404019f51, 0x1c0300805010060b1f50]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_4 : ∀ m ∈ g38_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_4 all_nil (by decide +kernel)

def g38_5 : List (ℕ × List ℕ) := decodeGroup [0x1c0300805011f62, 0x700c02014040b1f61, 0x700c0201404019f61, 0x1c0300805010060b1f60, 0x700c0201404019f71, 0x1c0300805010060b1f70, 0x180300805011f82, 0x600c02014040b1f81, 0x600c020140401df81, 0x180300805010070b1f80, 0x600c020140401df91, 0x180300805010070b1f90]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_5 : ∀ m ∈ g38_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_5 all_nil (by decide +kernel)

def g38_6 : List (ℕ × List ℕ) := decodeGroup [0x180300805011fa2, 0x600c02014040b1fa1, 0x600c020140401dfa1, 0x180300805010070b1fa0, 0x600c020140401dfb1, 0x180300805010070b1fb0, 0x7018030082c0102b1, 0x7018030082c0142b1, 0x1c0600c020b0050102b0, 0x1c0600c020b0050102c0, 0x7018030082c0102d1, 0x1c0600c020b0050102d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_6 : ∀ m ∈ g38_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_6 all_nil (by decide +kernel)

def g38_7 : List (ℕ × List ℕ) := decodeGroup [0x7018030082c0142e1, 0x1c0600c020b0050102e0, 0x1c0600c050b0020100b0, 0x1c0600c050b0020100c0, 0x1c0600c050b0020100e0, 0x1c0600c050b0020100d0, 0x1c06008050b0030101b0, 0x7018020142c00c1c1, 0x1c06008050b0030101c0, 0x7018020142c00c1e1, 0x1c06008050b0030101e0, 0x1c06008050b0030101d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_7 : ∀ m ∈ g38_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_7 all_nil (by decide +kernel)

def g38_8 : List (ℕ × List ℕ) := decodeGroup [0x1c03008050b0060102f0, 0x1c03008050b006010300, 0x1c03008050b006010310, 0x1c03008050b006010320, 0x1803008050b007010330, 0x1803008050b007010340, 0x1803008050b007010350, 0x1803008050b007010360, 0x7018030102c0080f1, 0x1c0600c040b0020140f0, 0x1c0600c040b002014100, 0x1c0600c040b002014120]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_8 : ∀ m ∈ g38_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_8 all_nil (by decide +kernel)

def g38_9 : List (ℕ × List ℕ) := decodeGroup [0x7018030102c008111, 0x1c0600c040b002014110, 0x1c06008040b0030141f0, 0x7018020102c00c201, 0x1c06008040b003014200, 0x7018020102c00c221, 0x1c06008040b003014220, 0x1c06008040b003014210, 0x700c020102c018371, 0x1c03008040b006014370, 0x1c03008040b006014380, 0x1c03008040b006014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_9 : ∀ m ∈ g38_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_9 all_nil (by decide +kernel)

def g38_10 : List (ℕ × List ℕ) := decodeGroup [0x700c020102c0183a1, 0x1c03008040b0060143a0, 0x1803008040b0070143b0, 0x600c020102c01c3c1, 0x1803008040b0070143c0, 0x600c020102c01c3d1, 0x1803008040b0070143d0, 0x1803008040b0070143e0, 0x1c06014040b003008010, 0x1c06014040b003008080, 0x1c06014040b003008090, 0x1c06014040b0030080a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_10 : ∀ m ∈ g38_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_10 all_nil (by decide +kernel)

def g38_11 : List (ℕ × List ℕ) := decodeGroup [0x1c03014040b006008130, 0x1c03014040b006008140, 0x1c03014040b006008150, 0x1c03014040b006008160, 0x1803014040b007008170, 0x1803014040b007008180, 0x1803014040b007008190, 0x1803014040b0070081a0, 0x1c02014040b00600c230, 0x1c02014040b00600c240, 0x1c02014040b00600c250, 0x1c02014040b00600c260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_11 : ∀ m ∈ g38_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_11 all_nil (by decide +kernel)

def g38_12 : List (ℕ × List ℕ) := decodeGroup [0x1802014040b00700c270, 0x1802014040b00700c280, 0x1802014040b00700c290, 0x1802014040b00700c2a0, 0xc02014040b0070183f0, 0xc02014040b007018400, 0xc02014040b007018410, 0xc02014040b007018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_12 : ∀ m ∈ g38_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_12 all_nil (by decide +kernel)

def g38 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38 : ∀ m ∈ g38, Dead 8 m.1 m.2 :=
  dead_group (g38_1 ++ (g38_2 ++ (g38_3 ++ (g38_4 ++ (g38_5 ++ (g38_6 ++ (g38_7 ++ (g38_8 ++ (g38_9 ++ (g38_10 ++ (g38_11 ++ g38_12))))))))))) 6 8 g38 (all_append d38_1 (all_append d38_2 (all_append d38_3 (all_append d38_4 (all_append d38_5 (all_append d38_6 (all_append d38_7 (all_append d38_8 (all_append d38_9 (all_append d38_10 (all_append d38_11 d38_12))))))))))) (by decide +kernel)

def g39_1 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102d1, 0x1c0600c02014040b42d0, 0x1c0600c02014042, 0x701803008050b4041, 0x70180300805010041, 0x1c0600c02014040b4040, 0x70180300805010431, 0x1c0600c02014040b4430, 0x701803008050b42b1, 0x701803008050102b1, 0x1c0600c02014040b42b0, 0x70180300804014431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_1 : ∀ m ∈ g39_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_1 all_nil (by decide +kernel)

def g39_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02010050b4430, 0x701803008040b42c1, 0x701803008040142c1, 0x1c0600c02010050b42c0, 0x701803008040142d1, 0x1c0600c02010050b42d0, 0x1c0600c02010052, 0x701803008040b4051, 0x70180300804014051, 0x1c0600c02010050b4050, 0x70180301404008881, 0x1c0600c05010020b4880]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_2 : ∀ m ∈ g39_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_2 all_nil (by decide +kernel)

def g39_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301404009fc1, 0x1c0600c05010020b5fc0, 0x70180301404008b21, 0x1c0600c05010020b4b20, 0x70180301404009fd1, 0x1c0600c05010020b5fd0, 0x7018020140400d381, 0x1c0600805010030b5380, 0x7018020140400dfe1, 0x1c0600805010030b5fe0, 0x7018020140400d621, 0x1c0600805010030b5620]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_3 : ∀ m ∈ g39_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_3 all_nil (by decide +kernel)

def g39_4 : List (ℕ × List ℕ) := decodeGroup [0x7018020140400dff1, 0x1c0600805010030b5ff0, 0x700c020140401a001, 0x1c0300805010060b6000, 0x700c020140401a011, 0x1c0300805010060b6010, 0x700c020140401a021, 0x1c0300805010060b6020, 0x700c020140401a031, 0x1c0300805010060b6030, 0x600c020140401e041, 0x180300805010070b6040]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_4 : ∀ m ∈ g39_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_4 all_nil (by decide +kernel)

def g39_5 : List (ℕ × List ℕ) := decodeGroup [0x600c020140401e051, 0x180300805010070b6050, 0x600c020140401e061, 0x180300805010070b6060, 0x600c020140401e071, 0x180300805010070b6070, 0x7018030082d0142b1, 0x1c0600c020b4050102b0, 0x7018030082d0102c1, 0x1c0600c020b4050102c0, 0x1c0600c020b4050102d0, 0x1c0600c020b42e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_5 : ∀ m ∈ g39_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_5 all_nil (by decide +kernel)

def g39_6 : List (ℕ × List ℕ) := decodeGroup [0x7018030082d0102e1, 0x7018030082d0142e1, 0x1c0600c020b4050102e0, 0x1c0600c050b4020100b0, 0x1c0600c050b4020100c0, 0x1c0600c050b4020100e0, 0x1c0600c050b4020100d0, 0x1c06008050b4030101b0, 0x7018020142d00c1c1, 0x1c06008050b4030101c0, 0x7018020142d00c1e1, 0x1c06008050b4030101e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_6 : ∀ m ∈ g39_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_6 all_nil (by decide +kernel)

def g39_7 : List (ℕ × List ℕ) := decodeGroup [0x1c06008050b4030101d0, 0x1c03008050b4060102f0, 0x1c03008050b406010300, 0x1c03008050b406010310, 0x1c03008050b406010320, 0x1803008050b407010330, 0x1803008050b407010340, 0x1803008050b407010350, 0x1803008050b407010360, 0x1c0600c040b4020140f0, 0x1c0600c040b402014100, 0x1c0600c040b402014120]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_7 : ∀ m ∈ g39_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_7 all_nil (by decide +kernel)

def g39_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c040b402014110, 0x1c06008040b4030141f0, 0x1c06008040b403014200, 0x1c06008040b403014220, 0x1c06008040b403014210, 0x1c03008040b406014370, 0x1c03008040b406014380, 0x1c03008040b406014390, 0x1c03008040b4060143a0, 0x1803008040b4070143b0, 0x1803008040b4070143c0, 0x1803008040b4070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_8 : ∀ m ∈ g39_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_8 all_nil (by decide +kernel)

def g39_9 : List (ℕ × List ℕ) := decodeGroup [0x1803008040b4070143e0, 0x1c06014040b403008010, 0x1c06014040b403008080, 0x1c06014040b403008090, 0x1c06014040b4030080a0, 0x1c03014040b406008130, 0x1c03014040b406008140, 0x1c03014040b406008150, 0x1c03014040b406008160, 0x1803014040b407008170, 0x1803014040b407008180, 0x1803014040b407008190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_9 : ∀ m ∈ g39_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_9 all_nil (by decide +kernel)

def g39_10 : List (ℕ × List ℕ) := decodeGroup [0x1803014040b4070081a0, 0x1c02014040b40600c230, 0x1c02014040b40600c240, 0x1c02014040b40600c250, 0x1c02014040b40600c260, 0x1802014040b40700c270, 0x1802014040b40700c280, 0x1802014040b40700c290, 0x1802014040b40700c2a0, 0xc02014040b4070183f0, 0xc02014040b407018400, 0xc02014040b407018410]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_10 : ∀ m ∈ g39_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_10 all_nil (by decide +kernel)

def g39_11 : List (ℕ × List ℕ) := decodeGroup [0xc02014040b407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_11 : ∀ m ∈ g39_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_11 all_nil (by decide +kernel)

def g39 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39 : ∀ m ∈ g39, Dead 8 m.1 m.2 :=
  dead_group (g39_1 ++ (g39_2 ++ (g39_3 ++ (g39_4 ++ (g39_5 ++ (g39_6 ++ (g39_7 ++ (g39_8 ++ (g39_9 ++ (g39_10 ++ g39_11)))))))))) 6 8 g39 (all_append d39_1 (all_append d39_2 (all_append d39_3 (all_append d39_4 (all_append d39_5 (all_append d39_6 (all_append d39_7 (all_append d39_8 (all_append d39_9 (all_append d39_10 d39_11)))))))))) (by decide +kernel)

def g40_1 : List (ℕ × List ℕ) := decodeGroup [0x70180300805010431, 0x1c0600c02014040b8430, 0x701803008050b82c1, 0x701803008050102c1, 0x1c0600c02014040b82c0, 0x701803008050102e1, 0x1c0600c02014040b82e0, 0x1c0600c02014042, 0x701803008050b8041, 0x70180300805010041, 0x1c0600c02014040b8040, 0x701803008040142e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_1 : ∀ m ∈ g40_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_1 all_nil (by decide +kernel)

def g40_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c02010050b82e0, 0x1c0600c02010052, 0x701803008040b8051, 0x70180300804014051, 0x1c0600c02010050b8050, 0x70180300804014431, 0x1c0600c02010050b8430, 0x701803008040b82b1, 0x701803008040142b1, 0x1c0600c02010050b82b0, 0x70180301404008a21, 0x1c0600c05010020b8a20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_2 : ∀ m ∈ g40_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_2 all_nil (by decide +kernel)

def g40_3 : List (ℕ × List ℕ) := decodeGroup [0x7018030140400a081, 0x1c0600c05010020ba080, 0x70180301404008971, 0x1c0600c05010020b8970, 0x7018030140400a091, 0x1c0600c05010020ba090, 0x7018020140400d521, 0x1c0600805010030b9520, 0x7018020140400e0a1, 0x1c0600805010030ba0a0, 0x7018020140400d471, 0x1c0600805010030b9470]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_3 : ∀ m ∈ g40_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_3 all_nil (by decide +kernel)

def g40_4 : List (ℕ × List ℕ) := decodeGroup [0x7018020140400e0b1, 0x1c0600805010030ba0b0, 0x700c020140401a0c1, 0x1c0300805010060ba0c0, 0x700c020140401a0d1, 0x1c0300805010060ba0d0, 0x700c020140401a0e1, 0x1c0300805010060ba0e0, 0x700c020140401a0f1, 0x1c0300805010060ba0f0, 0x600c020140401e101, 0x180300805010070ba100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_4 : ∀ m ∈ g40_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_4 all_nil (by decide +kernel)

def g40_5 : List (ℕ × List ℕ) := decodeGroup [0x600c020140401e111, 0x180300805010070ba110, 0x600c020140401e121, 0x180300805010070ba120, 0x600c020140401e131, 0x180300805010070ba130, 0x7018030082e0102b1, 0x1c0600c020b8050102b0, 0x7018030082e0142c1, 0x1c0600c020b8050102c0, 0x1c0600c020b82d2, 0x7018030082e0102d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_5 : ∀ m ∈ g40_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_5 all_nil (by decide +kernel)

def g40_6 : List (ℕ × List ℕ) := decodeGroup [0x7018030082e0142d1, 0x1c0600c020b8050102d0, 0x1c0600c020b8050102e0, 0x1c0600c050b8020100b0, 0x1c0600c050b8020100c0, 0x1c0600c050b8020100e0, 0x1c0600c050b8020100d0, 0x7018020142e00c1b1, 0x1c06008050b8030101b0, 0x1c06008050b8030101c0, 0x1c06008050b8030101e0, 0x7018020142e00c1d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_6 : ∀ m ∈ g40_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_6 all_nil (by decide +kernel)

def g40_7 : List (ℕ × List ℕ) := decodeGroup [0x1c06008050b8030101d0, 0x1c03008050b8060102f0, 0x1c03008050b806010300, 0x1c03008050b806010310, 0x1c03008050b806010320, 0x600c020142e01c331, 0x1803008050b807010330, 0x1803008050b807010340, 0x1803008050b807010350, 0x600c020142e01c361, 0x1803008050b807010360, 0x7018030102e0080f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_7 : ∀ m ∈ g40_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_7 all_nil (by decide +kernel)

def g40_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c040b8020140f0, 0x1c0600c040b802014100, 0x1c0600c040b802014120, 0x7018030102e008111, 0x1c0600c040b802014110, 0x1c06008040b8030141f0, 0x7018020102e00c201, 0x1c06008040b803014200, 0x7018020102e00c221, 0x1c06008040b803014220, 0x1c06008040b803014210, 0x700c020102e018371]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_8 : ∀ m ∈ g40_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_8 all_nil (by decide +kernel)

def g40_9 : List (ℕ × List ℕ) := decodeGroup [0x1c03008040b806014370, 0x1c03008040b806014380, 0x1c03008040b806014390, 0x700c020102e0183a1, 0x1c03008040b8060143a0, 0x1803008040b8070143b0, 0x600c020102e01c3c1, 0x1803008040b8070143c0, 0x600c020102e01c3d1, 0x1803008040b8070143d0, 0x1803008040b8070143e0, 0x1c06014040b803008010]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_9 : ∀ m ∈ g40_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_9 all_nil (by decide +kernel)

def g40_10 : List (ℕ × List ℕ) := decodeGroup [0x1c06014040b803008080, 0x1c06014040b803008090, 0x1c06014040b8030080a0, 0x1c03014040b806008130, 0x1c03014040b806008140, 0x1c03014040b806008150, 0x1c03014040b806008160, 0x1803014040b807008170, 0x1803014040b807008180, 0x1803014040b807008190, 0x1803014040b8070081a0, 0x1c02014040b80600c230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_10 : ∀ m ∈ g40_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_10 all_nil (by decide +kernel)

def g40_11 : List (ℕ × List ℕ) := decodeGroup [0x1c02014040b80600c240, 0x1c02014040b80600c250, 0x1c02014040b80600c260, 0x1802014040b80700c270, 0x1802014040b80700c280, 0x1802014040b80700c290, 0x1802014040b80700c2a0, 0xc02014040b8070183f0, 0xc02014040b807018400, 0xc02014040b807018410, 0xc02014040b807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_11 : ∀ m ∈ g40_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_11 all_nil (by decide +kernel)

def g40 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40 : ∀ m ∈ g40, Dead 8 m.1 m.2 :=
  dead_group (g40_1 ++ (g40_2 ++ (g40_3 ++ (g40_4 ++ (g40_5 ++ (g40_6 ++ (g40_7 ++ (g40_8 ++ (g40_9 ++ (g40_10 ++ g40_11)))))))))) 6 8 g40 (all_append d40_1 (all_append d40_2 (all_append d40_3 (all_append d40_4 (all_append d40_5 (all_append d40_6 (all_append d40_7 (all_append d40_8 (all_append d40_9 (all_append d40_10 d40_11)))))))))) (by decide +kernel)

def g41_1 : List (ℕ × List ℕ) := decodeGroup [0x701403008060102f1, 0x1c0500c02018040bc2f0, 0x1c0500c02018042, 0x701403008060bc041, 0x70140300806010041, 0x1c0500c02018040bc040, 0x70140300806010431, 0x1c0500c02018040bc430, 0x701403008060bc311, 0x70140300806010311, 0x1c0500c02018040bc310, 0x701403008040182f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_1 : ∀ m ∈ g41_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_1 all_nil (by decide +kernel)

def g41_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c02010060bc2f0, 0x1c0500c02010062, 0x701403008040bc061, 0x70140300804018061, 0x1c0500c02010060bc060, 0x70140300804018431, 0x1c0500c02010060bc430, 0x701403008040bc321, 0x70140300804018321, 0x1c0500c02010060bc320, 0x701403018040088a1, 0x1c0500c06010020bc8a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_2 : ∀ m ∈ g41_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_2 all_nil (by decide +kernel)

def g41_3 : List (ℕ × List ℕ) := decodeGroup [0x7014030180400a141, 0x1c0500c06010020be140, 0x70140301804008b41, 0x1c0500c06010020bcb40, 0x7014030180400a151, 0x1c0500c06010020be150, 0x7014020180400d3a1, 0x1c0500806010030bd3a0, 0x7014020180400e161, 0x1c0500806010030be160, 0x7014020180400d641, 0x1c0500806010030bd640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_3 : ∀ m ∈ g41_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_3 all_nil (by decide +kernel)

def g41_4 : List (ℕ × List ℕ) := decodeGroup [0x7014020180400e171, 0x1c0500806010030be170, 0x700c0201804015e81, 0x1c0300806010050bde80, 0x700c0201804016181, 0x1c0300806010050be180, 0x700c0201804016001, 0x1c0300806010050be000, 0x700c0201804016191, 0x1c0300806010050be190, 0x500c020180401e1a1, 0x140300806010070be1a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_4 : ∀ m ∈ g41_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_4 all_nil (by decide +kernel)

def g41_5 : List (ℕ × List ℕ) := decodeGroup [0x500c020180401e1b1, 0x140300806010070be1b0, 0x500c020180401e1c1, 0x140300806010070be1c0, 0x500c020180401e1d1, 0x140300806010070be1d0, 0x1c0500c020bc060102f0, 0x1c0500c020bc302, 0x7014030082f010301, 0x7014030082f018301, 0x1c0500c020bc06010300, 0x7014030082f018311]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_5 : ∀ m ∈ g41_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_5 all_nil (by decide +kernel)

def g41_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c020bc06010310, 0x7014030082f010321, 0x1c0500c020bc06010320, 0x1c0500c060bc020100b0, 0x1c0500c060bc020100c0, 0x1c0500c060bc020100e0, 0x1c0500c060bc020100d0, 0x1c05008060bc030101b0, 0x1c05008060bc030101c0, 0x1c05008060bc030101e0, 0x1c05008060bc030101d0, 0x1c03008060bc050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_6 : ∀ m ∈ g41_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_6 all_nil (by decide +kernel)

def g41_7 : List (ℕ × List ℕ) := decodeGroup [0x1c03008060bc050102c0, 0x1c03008060bc050102d0, 0x1c03008060bc050102e0, 0x1403008060bc07010330, 0x1403008060bc07010340, 0x1403008060bc07010350, 0x1403008060bc07010360, 0x1c0500c040bc02018130, 0x7014030102f008141, 0x1c0500c040bc02018140, 0x7014030102f008161, 0x1c0500c040bc02018160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_7 : ∀ m ∈ g41_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_7 all_nil (by decide +kernel)

def g41_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c040bc02018150, 0x7014020102f00c231, 0x1c05008040bc03018230, 0x1c05008040bc03018240, 0x1c05008040bc03018260, 0x7014020102f00c251, 0x1c05008040bc03018250, 0x700c020102f014371, 0x1c03008040bc05018370, 0x1c03008040bc05018380, 0x1c03008040bc050183a0, 0x700c020102f014391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_8 : ∀ m ∈ g41_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_8 all_nil (by decide +kernel)

def g41_9 : List (ℕ × List ℕ) := decodeGroup [0x1c03008040bc05018390, 0x500c020102f01c3f1, 0x1403008040bc070183f0, 0x1403008040bc07018400, 0x1403008040bc07018410, 0x500c020102f01c421, 0x1403008040bc07018420, 0x1c05018040bc03008010, 0x1c05018040bc03008080, 0x1c05018040bc03008090, 0x1c05018040bc030080a0, 0x1c03018040bc050080f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_9 : ∀ m ∈ g41_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_9 all_nil (by decide +kernel)

def g41_10 : List (ℕ × List ℕ) := decodeGroup [0x1c03018040bc05008100, 0x1c03018040bc05008110, 0x1c03018040bc05008120, 0x1403018040bc07008170, 0x1403018040bc07008180, 0x1403018040bc07008190, 0x1403018040bc070081a0, 0x1c02018040bc0500c1f0, 0x1c02018040bc0500c200, 0x1c02018040bc0500c210, 0x1c02018040bc0500c220, 0x1402018040bc0700c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_10 : ∀ m ∈ g41_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_10 all_nil (by decide +kernel)

def g41_11 : List (ℕ × List ℕ) := decodeGroup [0x1402018040bc0700c280, 0x1402018040bc0700c290, 0x1402018040bc0700c2a0, 0xc02018040bc070143b0, 0xc02018040bc070143c0, 0xc02018040bc070143d0, 0xc02018040bc070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_11 : ∀ m ∈ g41_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_11 all_nil (by decide +kernel)

def g41 : List (ℕ × List ℕ) := decodeGroup [0x701403008060102f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41 : ∀ m ∈ g41, Dead 8 m.1 m.2 :=
  dead_group (g41_1 ++ (g41_2 ++ (g41_3 ++ (g41_4 ++ (g41_5 ++ (g41_6 ++ (g41_7 ++ (g41_8 ++ (g41_9 ++ (g41_10 ++ g41_11)))))))))) 6 8 g41 (all_append d41_1 (all_append d41_2 (all_append d41_3 (all_append d41_4 (all_append d41_5 (all_append d41_6 (all_append d41_7 (all_append d41_8 (all_append d41_9 (all_append d41_10 d41_11)))))))))) (by decide +kernel)

def g42_1 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c02018042, 0x701403008060c0041, 0x70140300806010041, 0x1c0500c02018040c0040, 0x70140300806010301, 0x1c0500c02018040c0300, 0x701403008060c0321, 0x70140300806010321, 0x1c0500c02018040c0320, 0x70140300806010431, 0x1c0500c02018040c0430, 0x1c0500c02010062]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_1 : ∀ m ∈ g42_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_1 all_nil (by decide +kernel)

def g42_2 : List (ℕ × List ℕ) := decodeGroup [0x701403008040c0061, 0x70140300804018061, 0x1c0500c02010060c0060, 0x70140300804018301, 0x1c0500c02010060c0300, 0x701403008040c0311, 0x70140300804018311, 0x1c0500c02010060c0310, 0x70140300804018431, 0x1c0500c02010060c0430, 0x7014030180400a1e1, 0x1c0500c06010020c21e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_2 : ∀ m ∈ g42_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_2 all_nil (by decide +kernel)

def g42_3 : List (ℕ × List ℕ) := decodeGroup [0x70140301804008991, 0x1c0500c06010020c0990, 0x7014030180400a1f1, 0x1c0500c06010020c21f0, 0x70140301804008a81, 0x1c0500c06010020c0a80, 0x7014020180400e201, 0x1c0500806010030c2200, 0x7014020180400d491, 0x1c0500806010030c1490, 0x7014020180400e211, 0x1c0500806010030c2210]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_3 : ∀ m ∈ g42_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_3 all_nil (by decide +kernel)

def g42_4 : List (ℕ × List ℕ) := decodeGroup [0x7014020180400d581, 0x1c0500806010030c1580, 0x700c0201804016221, 0x1c0300806010050c2220, 0x700c0201804015f51, 0x1c0300806010050c1f50, 0x700c0201804016231, 0x1c0300806010050c2230, 0x700c02018040160e1, 0x1c0300806010050c20e0, 0x500c020180401e241, 0x140300806010070c2240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_4 : ∀ m ∈ g42_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_4 all_nil (by decide +kernel)

def g42_5 : List (ℕ × List ℕ) := decodeGroup [0x500c020180401e251, 0x140300806010070c2250, 0x500c020180401e261, 0x140300806010070c2260, 0x500c020180401e271, 0x140300806010070c2270, 0x1c0500c020c02f2, 0x701403008300102f1, 0x701403008300182f1, 0x1c0500c020c0060102f0, 0x1c0500c020c006010300, 0x70140300830010311]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_5 : ∀ m ∈ g42_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_5 all_nil (by decide +kernel)

def g42_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c020c006010310, 0x70140300830018321, 0x1c0500c020c006010320, 0x1c0500c060c0020100b0, 0x1c0500c060c0020100c0, 0x1c0500c060c0020100e0, 0x1c0500c060c0020100d0, 0x1c05008060c0030101b0, 0x1c05008060c0030101c0, 0x1c05008060c0030101e0, 0x1c05008060c0030101d0, 0x1c03008060c0050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_6 : ∀ m ∈ g42_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_6 all_nil (by decide +kernel)

def g42_7 : List (ℕ × List ℕ) := decodeGroup [0x1c03008060c0050102c0, 0x1c03008060c0050102d0, 0x1c03008060c0050102e0, 0x1403008060c007010330, 0x1403008060c007010340, 0x1403008060c007010350, 0x1403008060c007010360, 0x1c0500c040c002018130, 0x1c0500c040c002018140, 0x1c0500c040c002018160, 0x1c0500c040c002018150, 0x1c05008040c003018230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_7 : ∀ m ∈ g42_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_7 all_nil (by decide +kernel)

def g42_8 : List (ℕ × List ℕ) := decodeGroup [0x1c05008040c003018240, 0x1c05008040c003018260, 0x1c05008040c003018250, 0x1c03008040c005018370, 0x1c03008040c005018380, 0x1c03008040c0050183a0, 0x1c03008040c005018390, 0x1403008040c0070183f0, 0x1403008040c007018400, 0x1403008040c007018410, 0x1403008040c007018420, 0x1c05018040c003008010]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_8 : ∀ m ∈ g42_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_8 all_nil (by decide +kernel)

def g42_9 : List (ℕ × List ℕ) := decodeGroup [0x1c05018040c003008080, 0x1c05018040c003008090, 0x1c05018040c0030080a0, 0x1c03018040c0050080f0, 0x1c03018040c005008100, 0x1c03018040c005008110, 0x1c03018040c005008120, 0x1403018040c007008170, 0x1403018040c007008180, 0x1403018040c007008190, 0x1403018040c0070081a0, 0x1c02018040c00500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_9 : ∀ m ∈ g42_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_9 all_nil (by decide +kernel)

def g42_10 : List (ℕ × List ℕ) := decodeGroup [0x1c02018040c00500c200, 0x1c02018040c00500c210, 0x1c02018040c00500c220, 0x1402018040c00700c270, 0x1402018040c00700c280, 0x1402018040c00700c290, 0x1402018040c00700c2a0, 0xc02018040c0070143b0, 0xc02018040c0070143c0, 0xc02018040c0070143d0, 0xc02018040c0070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_10 : ∀ m ∈ g42_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_10 all_nil (by decide +kernel)

def g42 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010302]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42 : ∀ m ∈ g42, Dead 8 m.1 m.2 :=
  dead_group (g42_1 ++ (g42_2 ++ (g42_3 ++ (g42_4 ++ (g42_5 ++ (g42_6 ++ (g42_7 ++ (g42_8 ++ (g42_9 ++ g42_10))))))))) 6 8 g42 (all_append d42_1 (all_append d42_2 (all_append d42_3 (all_append d42_4 (all_append d42_5 (all_append d42_6 (all_append d42_7 (all_append d42_8 (all_append d42_9 d42_10))))))))) (by decide +kernel)

def g43_1 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010311, 0x1c0500c02018040c4310, 0x1c0500c02018042, 0x701403008060c4041, 0x70140300806010041, 0x1c0500c02018040c4040, 0x70140300806010431, 0x1c0500c02018040c4430, 0x701403008060c42f1, 0x701403008060102f1, 0x1c0500c02018040c42f0, 0x70140300804018431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_1 : ∀ m ∈ g43_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_1 all_nil (by decide +kernel)

def g43_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c02010060c4430, 0x701403008040c4301, 0x70140300804018301, 0x1c0500c02010060c4300, 0x70140300804018311, 0x1c0500c02010060c4310, 0x1c0500c02010062, 0x701403008040c4061, 0x70140300804018061, 0x1c0500c02010060c4060, 0x701403018040088c1, 0x1c0500c06010020c48c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_2 : ∀ m ∈ g43_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_2 all_nil (by decide +kernel)

def g43_3 : List (ℕ × List ℕ) := decodeGroup [0x7014030180400a281, 0x1c0500c06010020c6280, 0x70140301804008b61, 0x1c0500c06010020c4b60, 0x7014030180400a291, 0x1c0500c06010020c6290, 0x7014020180400d3c1, 0x1c0500806010030c53c0, 0x7014020180400e2a1, 0x1c0500806010030c62a0, 0x7014020180400d661, 0x1c0500806010030c5660]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_3 : ∀ m ∈ g43_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_3 all_nil (by decide +kernel)

def g43_4 : List (ℕ × List ℕ) := decodeGroup [0x7014020180400e2b1, 0x1c0500806010030c62b0, 0x700c0201804015ea1, 0x1c0300806010050c5ea0, 0x1c03008060122c2, 0x700c02018040c62c1, 0x700c02018040162c1, 0x1c0300806010050c62c0, 0x700c0201804016021, 0x1c0300806010050c6020, 0x1c03008060122d2, 0x700c02018040c62d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_4 : ∀ m ∈ g43_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_4 all_nil (by decide +kernel)

def g43_5 : List (ℕ × List ℕ) := decodeGroup [0x700c02018040162d1, 0x1c0300806010050c62d0, 0x500c020180401e2e1, 0x140300806010070c62e0, 0x500c020180401e2f1, 0x140300806010070c62f0, 0x500c020180401e301, 0x140300806010070c6300, 0x500c020180401e311, 0x140300806010070c6310, 0x701403008310182f1, 0x1c0500c020c4060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_5 : ∀ m ∈ g43_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_5 all_nil (by decide +kernel)

def g43_6 : List (ℕ × List ℕ) := decodeGroup [0x70140300831010301, 0x1c0500c020c406010300, 0x1c0500c020c406010310, 0x70140300831010321, 0x70140300831018321, 0x1c0500c020c406010320, 0x1c0500c060c4020100b0, 0x1c0500c060c4020100c0, 0x1c0500c060c4020100e0, 0x1c0500c060c4020100d0, 0x1c05008060c4030101b0, 0x1c05008060c4030101c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_6 : ∀ m ∈ g43_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_6 all_nil (by decide +kernel)

def g43_7 : List (ℕ × List ℕ) := decodeGroup [0x1c05008060c4030101e0, 0x1c05008060c4030101d0, 0x1c03008060c4050102b0, 0x1c03008060c4050102c0, 0x1c03008060c4050102d0, 0x1c03008060c4050102e0, 0x1403008060c407010330, 0x1403008060c407010340, 0x1403008060c407010350, 0x1403008060c407010360, 0x1c0500c040c402018130, 0x70140301031008141]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_7 : ∀ m ∈ g43_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_7 all_nil (by decide +kernel)

def g43_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c040c402018140, 0x70140301031008161, 0x1c0500c040c402018160, 0x1c0500c040c402018150, 0x7014020103100c231, 0x1c05008040c403018230, 0x1c05008040c403018240, 0x1c05008040c403018260, 0x7014020103100c251, 0x1c05008040c403018250, 0x700c0201031014371, 0x1c03008040c405018370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_8 : ∀ m ∈ g43_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_8 all_nil (by decide +kernel)

def g43_9 : List (ℕ × List ℕ) := decodeGroup [0x1c03008040c405018380, 0x1c03008040c4050183a0, 0x700c0201031014391, 0x1c03008040c405018390, 0x500c020103101c3f1, 0x1403008040c4070183f0, 0x1403008040c407018400, 0x1403008040c407018410, 0x500c020103101c421, 0x1403008040c407018420, 0x1c05018040c403008010, 0x1c05018040c403008080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_9 : ∀ m ∈ g43_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_9 all_nil (by decide +kernel)

def g43_10 : List (ℕ × List ℕ) := decodeGroup [0x1c05018040c403008090, 0x1c05018040c4030080a0, 0x1c03018040c4050080f0, 0x1c03018040c405008100, 0x1c03018040c405008110, 0x1c03018040c405008120, 0x1403018040c407008170, 0x1403018040c407008180, 0x1403018040c407008190, 0x1403018040c4070081a0, 0x1c02018040c40500c1f0, 0x1c02018040c40500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_10 : ∀ m ∈ g43_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_10 all_nil (by decide +kernel)

def g43_11 : List (ℕ × List ℕ) := decodeGroup [0x1c02018040c40500c210, 0x1c02018040c40500c220, 0x1402018040c40700c270, 0x1402018040c40700c280, 0x1402018040c40700c290, 0x1402018040c40700c2a0, 0xc02018040c4070143b0, 0xc02018040c4070143c0, 0xc02018040c4070143d0, 0xc02018040c4070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_11 : ∀ m ∈ g43_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_11 all_nil (by decide +kernel)

def g43 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010312]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43 : ∀ m ∈ g43, Dead 8 m.1 m.2 :=
  dead_group (g43_1 ++ (g43_2 ++ (g43_3 ++ (g43_4 ++ (g43_5 ++ (g43_6 ++ (g43_7 ++ (g43_8 ++ (g43_9 ++ (g43_10 ++ g43_11)))))))))) 6 8 g43 (all_append d43_1 (all_append d43_2 (all_append d43_3 (all_append d43_4 (all_append d43_5 (all_append d43_6 (all_append d43_7 (all_append d43_8 (all_append d43_9 (all_append d43_10 d43_11)))))))))) (by decide +kernel)

def g44_1 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010431, 0x1c0500c02018040c8430, 0x701403008060c8301, 0x70140300806010301, 0x1c0500c02018040c8300, 0x70140300806010321, 0x1c0500c02018040c8320, 0x1c0500c02018042, 0x701403008060c8041, 0x70140300806010041, 0x1c0500c02018040c8040, 0x70140300804018321]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_1 : ∀ m ∈ g44_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_1 all_nil (by decide +kernel)

def g44_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c02010060c8320, 0x1c0500c02010062, 0x701403008040c8061, 0x70140300804018061, 0x1c0500c02010060c8060, 0x70140300804018431, 0x1c0500c02010060c8430, 0x701403008040c82f1, 0x701403008040182f1, 0x1c0500c02010060c82f0, 0x70140301804008a61, 0x1c0500c06010020c8a60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_2 : ∀ m ∈ g44_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_2 all_nil (by decide +kernel)

def g44_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c06012322, 0x701403018040ca321, 0x7014030180400a321, 0x1c0500c06010020ca320, 0x701403018040089b1, 0x1c0500c06010020c89b0, 0x1c0500c06012332, 0x701403018040ca331, 0x7014030180400a331, 0x1c0500c06010020ca330, 0x7014020180400d561, 0x1c0500806010030c9560]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_3 : ∀ m ∈ g44_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_3 all_nil (by decide +kernel)

def g44_4 : List (ℕ × List ℕ) := decodeGroup [0x7014020180400e341, 0x1c0500806010030ca340, 0x7014020180400d4b1, 0x1c0500806010030c94b0, 0x7014020180400e351, 0x1c0500806010030ca350, 0x700c02018040160c1, 0x1c0300806010050ca0c0, 0x700c0201804016361, 0x1c0300806010050ca360, 0x700c0201804015f71, 0x1c0300806010050c9f70]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_4 : ∀ m ∈ g44_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_4 all_nil (by decide +kernel)

def g44_5 : List (ℕ × List ℕ) := decodeGroup [0x700c0201804016371, 0x1c0300806010050ca370, 0x500c020180401e381, 0x140300806010070ca380, 0x500c020180401e391, 0x140300806010070ca390, 0x500c020180401e3a1, 0x140300806010070ca3a0, 0x500c020180401e3b1, 0x140300806010070ca3b0, 0x701403008320102f1, 0x1c0500c020c8060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_5 : ∀ m ∈ g44_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_5 all_nil (by decide +kernel)

def g44_6 : List (ℕ × List ℕ) := decodeGroup [0x70140300832018301, 0x1c0500c020c806010300, 0x70140300832010311, 0x70140300832018311, 0x1c0500c020c806010310, 0x1c0500c020c806010320, 0x1c0500c060c8020100b0, 0x1c0500c060c8020100c0, 0x1c0500c060c8020100e0, 0x1c0500c060c8020100d0, 0x1c05008060c8030101b0, 0x1c05008060c8030101c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_6 : ∀ m ∈ g44_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_6 all_nil (by decide +kernel)

def g44_7 : List (ℕ × List ℕ) := decodeGroup [0x1c05008060c8030101e0, 0x1c05008060c8030101d0, 0x1c03008060c8050102b0, 0x1c03008060c8050102c0, 0x1c03008060c8050102d0, 0x1c03008060c8050102e0, 0x1403008060c807010330, 0x1403008060c807010340, 0x1403008060c807010350, 0x1403008060c807010360, 0x1c0500c040c802018130, 0x1c0500c040c802018140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_7 : ∀ m ∈ g44_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_7 all_nil (by decide +kernel)

def g44_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c040c802018160, 0x1c0500c040c802018150, 0x1c05008040c803018230, 0x1c05008040c803018240, 0x1c05008040c803018260, 0x1c05008040c803018250, 0x1c03008040c805018370, 0x1c03008040c805018380, 0x1c03008040c8050183a0, 0x1c03008040c805018390, 0x1403008040c8070183f0, 0x1403008040c807018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_8 : ∀ m ∈ g44_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_8 all_nil (by decide +kernel)

def g44_9 : List (ℕ × List ℕ) := decodeGroup [0x1403008040c807018410, 0x1403008040c807018420, 0x1c05018040c803008010, 0x1c05018040c803008080, 0x1c05018040c803008090, 0x1c05018040c8030080a0, 0x1c03018040c8050080f0, 0x1c03018040c805008100, 0x1c03018040c805008110, 0x1c03018040c805008120, 0x1403018040c807008170, 0x1403018040c807008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_9 : ∀ m ∈ g44_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_9 all_nil (by decide +kernel)

def g44_10 : List (ℕ × List ℕ) := decodeGroup [0x1403018040c807008190, 0x1403018040c8070081a0, 0x1c02018040c80500c1f0, 0x1c02018040c80500c200, 0x1c02018040c80500c210, 0x1c02018040c80500c220, 0x1402018040c80700c270, 0x1402018040c80700c280, 0x1402018040c80700c290, 0x1402018040c80700c2a0, 0xc02018040c8070143b0, 0xc02018040c8070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_10 : ∀ m ∈ g44_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_10 all_nil (by decide +kernel)

def g44_11 : List (ℕ × List ℕ) := decodeGroup [0xc02018040c8070143d0, 0xc02018040c8070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_11 : ∀ m ∈ g44_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_11 all_nil (by decide +kernel)

def g44 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010322]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44 : ∀ m ∈ g44, Dead 8 m.1 m.2 :=
  dead_group (g44_1 ++ (g44_2 ++ (g44_3 ++ (g44_4 ++ (g44_5 ++ (g44_6 ++ (g44_7 ++ (g44_8 ++ (g44_9 ++ (g44_10 ++ g44_11)))))))))) 6 8 g44 (all_append d44_1 (all_append d44_2 (all_append d44_3 (all_append d44_4 (all_append d44_5 (all_append d44_6 (all_append d44_7 (all_append d44_8 (all_append d44_9 (all_append d44_10 d44_11)))))))))) (by decide +kernel)

def g45_1 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010331, 0x180500c0201c040cc330, 0x180500c0201c042, 0x601403008070cc041, 0x60140300807010041, 0x180500c0201c040cc040, 0x60140300807010431, 0x180500c0201c040cc430, 0x601403008070cc351, 0x60140300807010351, 0x180500c0201c040cc350, 0x6014030080401c331]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_1 : ∀ m ∈ g45_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_1 all_nil (by decide +kernel)

def g45_2 : List (ℕ × List ℕ) := decodeGroup [0x180500c02010070cc330, 0x180500c02010072, 0x601403008040cc071, 0x6014030080401c071, 0x180500c02010070cc070, 0x6014030080401c431, 0x180500c02010070cc430, 0x601403008040cc361, 0x6014030080401c361, 0x180500c02010070cc360, 0x60140301c040088e1, 0x180500c07010020cc8e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_2 : ∀ m ∈ g45_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_2 all_nil (by decide +kernel)

def g45_3 : List (ℕ × List ℕ) := decodeGroup [0x60140301c0400a3c1, 0x180500c07010020ce3c0, 0x60140301c04008b81, 0x180500c07010020ccb80, 0x60140301c0400a3d1, 0x180500c07010020ce3d0, 0x60140201c0400d3e1, 0x180500807010030cd3e0, 0x60140201c0400e3e1, 0x180500807010030ce3e0, 0x60140201c0400d681, 0x180500807010030cd680]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_3 : ∀ m ∈ g45_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_3 all_nil (by decide +kernel)

def g45_4 : List (ℕ × List ℕ) := decodeGroup [0x60140201c0400e3f1, 0x180500807010030ce3f0, 0x600c0201c04015ec1, 0x180300807010050cdec0, 0x180300807012402, 0x600c0201c040ce401, 0x600c0201c04016401, 0x180300807010050ce400, 0x600c0201c04016041, 0x180300807010050ce040, 0x180300807012412, 0x600c0201c040ce411]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_4 : ∀ m ∈ g45_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_4 all_nil (by decide +kernel)

def g45_5 : List (ℕ × List ℕ) := decodeGroup [0x600c0201c04016411, 0x180300807010050ce410, 0x500c0201c0401a1a1, 0x140300807010060ce1a0, 0x500c0201c0401a421, 0x140300807010060ce420, 0x500c0201c0401a2e1, 0x140300807010060ce2e0, 0x500c0201c0401a431, 0x140300807010060ce430, 0x180500c020cc07010330, 0x180500c020cc342]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_5 : ∀ m ∈ g45_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_5 all_nil (by decide +kernel)

def g45_6 : List (ℕ × List ℕ) := decodeGroup [0x60140300833010341, 0x6014030083301c341, 0x180500c020cc07010340, 0x6014030083301c351, 0x180500c020cc07010350, 0x60140300833010361, 0x180500c020cc07010360, 0x180500c070cc020100b0, 0x180500c070cc020100c0, 0x180500c070cc020100e0, 0x180500c070cc020100d0, 0x1805008070cc030101b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_6 : ∀ m ∈ g45_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_6 all_nil (by decide +kernel)

def g45_7 : List (ℕ × List ℕ) := decodeGroup [0x60140201c3300c1c1, 0x1805008070cc030101c0, 0x60140201c3300c1e1, 0x1805008070cc030101e0, 0x1805008070cc030101d0, 0x600c0201c330142b1, 0x1803008070cc050102b0, 0x1803008070cc050102c0, 0x1803008070cc050102d0, 0x600c0201c330142e1, 0x1803008070cc050102e0, 0x1403008070cc060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_7 : ∀ m ∈ g45_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_7 all_nil (by decide +kernel)

def g45_8 : List (ℕ × List ℕ) := decodeGroup [0x1403008070cc06010300, 0x1403008070cc06010310, 0x1403008070cc06010320, 0x180500c040cc0201c170, 0x180500c040cc0201c180, 0x180500c040cc0201c1a0, 0x180500c040cc0201c190, 0x6014020103300c271, 0x1805008040cc0301c270, 0x1805008040cc0301c280, 0x1805008040cc0301c2a0, 0x6014020103300c291]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_8 : ∀ m ∈ g45_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_8 all_nil (by decide +kernel)

def g45_9 : List (ℕ × List ℕ) := decodeGroup [0x1805008040cc0301c290, 0x600c02010330143b1, 0x1803008040cc0501c3b0, 0x1803008040cc0501c3c0, 0x1803008040cc0501c3e0, 0x600c02010330143d1, 0x1803008040cc0501c3d0, 0x1403008040cc0601c3f0, 0x1403008040cc0601c400, 0x1403008040cc0601c420, 0x1403008040cc0601c410, 0x180501c040cc03008010]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_9 : ∀ m ∈ g45_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_9 all_nil (by decide +kernel)

def g45_10 : List (ℕ × List ℕ) := decodeGroup [0x180501c040cc03008080, 0x180501c040cc03008090, 0x180501c040cc030080a0, 0x180301c040cc050080f0, 0x180301c040cc05008100, 0x180301c040cc05008110, 0x180301c040cc05008120, 0x140301c040cc06008130, 0x140301c040cc06008140, 0x140301c040cc06008150, 0x140301c040cc06008160, 0x180201c040cc0500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_10 : ∀ m ∈ g45_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_10 all_nil (by decide +kernel)

def g45_11 : List (ℕ × List ℕ) := decodeGroup [0x180201c040cc0500c200, 0x180201c040cc0500c210, 0x180201c040cc0500c220, 0x140201c040cc0600c230, 0x140201c040cc0600c240, 0x140201c040cc0600c250, 0x140201c040cc0600c260, 0xc0201c040cc06014370, 0xc0201c040cc06014380, 0xc0201c040cc06014390, 0xc0201c040cc060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_11 : ∀ m ∈ g45_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_11 all_nil (by decide +kernel)

def g45 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010332]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45 : ∀ m ∈ g45, Dead 8 m.1 m.2 :=
  dead_group (g45_1 ++ (g45_2 ++ (g45_3 ++ (g45_4 ++ (g45_5 ++ (g45_6 ++ (g45_7 ++ (g45_8 ++ (g45_9 ++ (g45_10 ++ g45_11)))))))))) 6 8 g45 (all_append d45_1 (all_append d45_2 (all_append d45_3 (all_append d45_4 (all_append d45_5 (all_append d45_6 (all_append d45_7 (all_append d45_8 (all_append d45_9 (all_append d45_10 d45_11)))))))))) (by decide +kernel)

def g46_1 : List (ℕ × List ℕ) := decodeGroup [0x180500c0201c042, 0x601403008070d0041, 0x60140300807010041, 0x180500c0201c040d0040, 0x60140300807010341, 0x180500c0201c040d0340, 0x601403008070d0361, 0x60140300807010361, 0x180500c0201c040d0360, 0x60140300807010431, 0x180500c0201c040d0430, 0x180500c02010072]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_1 : ∀ m ∈ g46_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_1 all_nil (by decide +kernel)

def g46_2 : List (ℕ × List ℕ) := decodeGroup [0x601403008040d0071, 0x6014030080401c071, 0x180500c02010070d0070, 0x6014030080401c341, 0x180500c02010070d0340, 0x601403008040d0351, 0x6014030080401c351, 0x180500c02010070d0350, 0x6014030080401c431, 0x180500c02010070d0430, 0x180500c07012442, 0x60140301c040d2441]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_2 : ∀ m ∈ g46_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_2 all_nil (by decide +kernel)

def g46_3 : List (ℕ × List ℕ) := decodeGroup [0x60140301c0400a441, 0x180500c07010020d2440, 0x60140301c040089d1, 0x180500c07010020d09d0, 0x180500c07012452, 0x60140301c040d2451, 0x60140301c0400a451, 0x180500c07010020d2450, 0x60140301c04008ac1, 0x180500c07010020d0ac0, 0x60140201c0400e461, 0x180500807010030d2460]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_3 : ∀ m ∈ g46_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_3 all_nil (by decide +kernel)

def g46_4 : List (ℕ × List ℕ) := decodeGroup [0x60140201c0400d4d1, 0x180500807010030d14d0, 0x60140201c0400e471, 0x180500807010030d2470, 0x60140201c0400d5c1, 0x180500807010030d15c0, 0x600c0201c04016481, 0x180300807010050d2480, 0x600c0201c04015f91, 0x180300807010050d1f90, 0x600c0201c04016491, 0x180300807010050d2490]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_4 : ∀ m ∈ g46_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_4 all_nil (by decide +kernel)

def g46_5 : List (ℕ × List ℕ) := decodeGroup [0x600c0201c04016121, 0x180300807010050d2120, 0x1403008070124a2, 0x500c0201c040d24a1, 0x500c0201c0401a4a1, 0x140300807010060d24a0, 0x500c0201c0401a251, 0x140300807010060d2250, 0x1403008070124b2, 0x500c0201c040d24b1, 0x500c0201c0401a4b1, 0x140300807010060d24b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_5 : ∀ m ∈ g46_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_5 all_nil (by decide +kernel)

def g46_6 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c0401a3a1, 0x140300807010060d23a0, 0x180500c020d0332, 0x60140300834010331, 0x6014030083401c331, 0x180500c020d007010330, 0x180500c020d007010340, 0x60140300834010351, 0x180500c020d007010350, 0x6014030083401c361, 0x180500c020d007010360, 0x180500c070d0020100b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_6 : ∀ m ∈ g46_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_6 all_nil (by decide +kernel)

def g46_7 : List (ℕ × List ℕ) := decodeGroup [0x180500c070d0020100c0, 0x180500c070d0020100e0, 0x180500c070d0020100d0, 0x1805008070d0030101b0, 0x1805008070d0030101c0, 0x1805008070d0030101e0, 0x1805008070d0030101d0, 0x1803008070d0050102b0, 0x1803008070d0050102c0, 0x1803008070d0050102d0, 0x1803008070d0050102e0, 0x1403008070d0060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_7 : ∀ m ∈ g46_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_7 all_nil (by decide +kernel)

def g46_8 : List (ℕ × List ℕ) := decodeGroup [0x1403008070d006010300, 0x1403008070d006010310, 0x1403008070d006010320, 0x180500c040d00201c170, 0x180500c040d00201c180, 0x180500c040d00201c1a0, 0x180500c040d00201c190, 0x1805008040d00301c270, 0x1805008040d00301c280, 0x1805008040d00301c2a0, 0x1805008040d00301c290, 0x1803008040d00501c3b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_8 : ∀ m ∈ g46_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_8 all_nil (by decide +kernel)

def g46_9 : List (ℕ × List ℕ) := decodeGroup [0x1803008040d00501c3c0, 0x1803008040d00501c3e0, 0x1803008040d00501c3d0, 0x1403008040d00601c3f0, 0x1403008040d00601c400, 0x1403008040d00601c420, 0x1403008040d00601c410, 0x180501c040d003008010, 0x180501c040d003008080, 0x180501c040d003008090, 0x180501c040d0030080a0, 0x180301c040d0050080f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_9 : ∀ m ∈ g46_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_9 all_nil (by decide +kernel)

def g46_10 : List (ℕ × List ℕ) := decodeGroup [0x180301c040d005008100, 0x180301c040d005008110, 0x180301c040d005008120, 0x140301c040d006008130, 0x140301c040d006008140, 0x140301c040d006008150, 0x140301c040d006008160, 0x180201c040d00500c1f0, 0x180201c040d00500c200, 0x180201c040d00500c210, 0x180201c040d00500c220, 0x140201c040d00600c230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_10 : ∀ m ∈ g46_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_10 all_nil (by decide +kernel)

def g46_11 : List (ℕ × List ℕ) := decodeGroup [0x140201c040d00600c240, 0x140201c040d00600c250, 0x140201c040d00600c260, 0xc0201c040d006014370, 0xc0201c040d006014380, 0xc0201c040d006014390, 0xc0201c040d0060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_11 : ∀ m ∈ g46_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_11 all_nil (by decide +kernel)

def g46 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010342]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46 : ∀ m ∈ g46, Dead 8 m.1 m.2 :=
  dead_group (g46_1 ++ (g46_2 ++ (g46_3 ++ (g46_4 ++ (g46_5 ++ (g46_6 ++ (g46_7 ++ (g46_8 ++ (g46_9 ++ (g46_10 ++ g46_11)))))))))) 6 8 g46 (all_append d46_1 (all_append d46_2 (all_append d46_3 (all_append d46_4 (all_append d46_5 (all_append d46_6 (all_append d46_7 (all_append d46_8 (all_append d46_9 (all_append d46_10 d46_11)))))))))) (by decide +kernel)

def g47_1 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010351, 0x180500c0201c040d4350, 0x180500c0201c042, 0x601403008070d4041, 0x60140300807010041, 0x180500c0201c040d4040, 0x60140300807010431, 0x180500c0201c040d4430, 0x601403008070d4331, 0x60140300807010331, 0x180500c0201c040d4330, 0x6014030080401c431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_1 : ∀ m ∈ g47_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_1 all_nil (by decide +kernel)

def g47_2 : List (ℕ × List ℕ) := decodeGroup [0x180500c02010070d4430, 0x601403008040d4341, 0x6014030080401c341, 0x180500c02010070d4340, 0x6014030080401c351, 0x180500c02010070d4350, 0x180500c02010072, 0x601403008040d4071, 0x6014030080401c071, 0x180500c02010070d4070, 0x60140301c04008901, 0x180500c07010020d4900]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_2 : ∀ m ∈ g47_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_2 all_nil (by decide +kernel)

def g47_3 : List (ℕ × List ℕ) := decodeGroup [0x60140301c0400a4c1, 0x180500c07010020d64c0, 0x60140301c04008ba1, 0x180500c07010020d4ba0, 0x60140301c0400a4d1, 0x180500c07010020d64d0, 0x60140201c0400d401, 0x180500807010030d5400, 0x60140201c0400e4e1, 0x180500807010030d64e0, 0x60140201c0400d6a1, 0x180500807010030d56a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_3 : ∀ m ∈ g47_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_3 all_nil (by decide +kernel)

def g47_4 : List (ℕ × List ℕ) := decodeGroup [0x60140201c0400e4f1, 0x180500807010030d64f0, 0x600c0201c04015ee1, 0x180300807010050d5ee0, 0x600c0201c04016501, 0x180300807010050d6500, 0x600c0201c04016061, 0x180300807010050d6060, 0x600c0201c04016511, 0x180300807010050d6510, 0x500c0201c0401a1c1, 0x140300807010060d61c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_4 : ∀ m ∈ g47_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_4 all_nil (by decide +kernel)

def g47_5 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c0401a521, 0x140300807010060d6520, 0x500c0201c0401a301, 0x140300807010060d6300, 0x500c0201c0401a531, 0x140300807010060d6530, 0x6014030083501c331, 0x180500c020d407010330, 0x60140300835010341, 0x180500c020d407010340, 0x180500c020d407010350, 0x60140300835010361]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_5 : ∀ m ∈ g47_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_5 all_nil (by decide +kernel)

def g47_6 : List (ℕ × List ℕ) := decodeGroup [0x6014030083501c361, 0x180500c020d407010360, 0x180500c070d4020100b0, 0x180500c070d4020100c0, 0x180500c070d4020100e0, 0x180500c070d4020100d0, 0x1805008070d4030101b0, 0x1805008070d4030101c0, 0x1805008070d4030101e0, 0x1805008070d4030101d0, 0x1803008070d4050102b0, 0x1803008070d4050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_6 : ∀ m ∈ g47_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_6 all_nil (by decide +kernel)

def g47_7 : List (ℕ × List ℕ) := decodeGroup [0x1803008070d4050102d0, 0x1803008070d4050102e0, 0x1403008070d4060102f0, 0x1403008070d406010300, 0x1403008070d406010310, 0x1403008070d406010320, 0x180500c040d40201c170, 0x180500c040d40201c180, 0x180500c040d40201c1a0, 0x180500c040d40201c190, 0x6014020103500c271, 0x1805008040d40301c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_7 : ∀ m ∈ g47_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_7 all_nil (by decide +kernel)

def g47_8 : List (ℕ × List ℕ) := decodeGroup [0x1805008040d40301c280, 0x1805008040d40301c2a0, 0x6014020103500c291, 0x1805008040d40301c290, 0x600c02010350143b1, 0x1803008040d40501c3b0, 0x1803008040d40501c3c0, 0x1803008040d40501c3e0, 0x600c02010350143d1, 0x1803008040d40501c3d0, 0x1403008040d40601c3f0, 0x1403008040d40601c400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_8 : ∀ m ∈ g47_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_8 all_nil (by decide +kernel)

def g47_9 : List (ℕ × List ℕ) := decodeGroup [0x1403008040d40601c420, 0x1403008040d40601c410, 0x180501c040d403008010, 0x180501c040d403008080, 0x180501c040d403008090, 0x180501c040d4030080a0, 0x180301c040d4050080f0, 0x180301c040d405008100, 0x180301c040d405008110, 0x180301c040d405008120, 0x140301c040d406008130, 0x140301c040d406008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_9 : ∀ m ∈ g47_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_9 all_nil (by decide +kernel)

def g47_10 : List (ℕ × List ℕ) := decodeGroup [0x140301c040d406008150, 0x140301c040d406008160, 0x180201c040d40500c1f0, 0x180201c040d40500c200, 0x180201c040d40500c210, 0x180201c040d40500c220, 0x140201c040d40600c230, 0x140201c040d40600c240, 0x140201c040d40600c250, 0x140201c040d40600c260, 0xc0201c040d406014370, 0xc0201c040d406014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_10 : ∀ m ∈ g47_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_10 all_nil (by decide +kernel)

def g47_11 : List (ℕ × List ℕ) := decodeGroup [0xc0201c040d406014390, 0xc0201c040d4060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_11 : ∀ m ∈ g47_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_11 all_nil (by decide +kernel)

def g47 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010352]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47 : ∀ m ∈ g47, Dead 8 m.1 m.2 :=
  dead_group (g47_1 ++ (g47_2 ++ (g47_3 ++ (g47_4 ++ (g47_5 ++ (g47_6 ++ (g47_7 ++ (g47_8 ++ (g47_9 ++ (g47_10 ++ g47_11)))))))))) 6 8 g47 (all_append d47_1 (all_append d47_2 (all_append d47_3 (all_append d47_4 (all_append d47_5 (all_append d47_6 (all_append d47_7 (all_append d47_8 (all_append d47_9 (all_append d47_10 d47_11)))))))))) (by decide +kernel)

def g48_1 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010431, 0x180500c0201c040d8430, 0x601403008070d8341, 0x60140300807010341, 0x180500c0201c040d8340, 0x60140300807010361, 0x180500c0201c040d8360, 0x180500c0201c042, 0x601403008070d8041, 0x60140300807010041, 0x180500c0201c040d8040, 0x6014030080401c361]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_1 : ∀ m ∈ g48_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_1 all_nil (by decide +kernel)

def g48_2 : List (ℕ × List ℕ) := decodeGroup [0x180500c02010070d8360, 0x180500c02010072, 0x601403008040d8071, 0x6014030080401c071, 0x180500c02010070d8070, 0x6014030080401c431, 0x180500c02010070d8430, 0x601403008040d8331, 0x6014030080401c331, 0x180500c02010070d8330, 0x60140301c04008aa1, 0x180500c07010020d8aa0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_2 : ∀ m ∈ g48_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_2 all_nil (by decide +kernel)

def g48_3 : List (ℕ × List ℕ) := decodeGroup [0x60140301c0400a541, 0x180500c07010020da540, 0x60140301c040089f1, 0x180500c07010020d89f0, 0x60140301c0400a551, 0x180500c07010020da550, 0x60140201c0400d5a1, 0x180500807010030d95a0, 0x60140201c0400e561, 0x180500807010030da560, 0x60140201c0400d4f1, 0x180500807010030d94f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_3 : ∀ m ∈ g48_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_3 all_nil (by decide +kernel)

def g48_4 : List (ℕ × List ℕ) := decodeGroup [0x60140201c0400e571, 0x180500807010030da570, 0x600c0201c04016101, 0x180300807010050da100, 0x600c0201c04016581, 0x180300807010050da580, 0x600c0201c04015fb1, 0x180300807010050d9fb0, 0x600c0201c04016591, 0x180300807010050da590, 0x500c0201c0401a381, 0x140300807010060da380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_4 : ∀ m ∈ g48_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_4 all_nil (by decide +kernel)

def g48_5 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c0401a5a1, 0x140300807010060da5a0, 0x500c0201c0401a271, 0x140300807010060da270, 0x500c0201c0401a5b1, 0x140300807010060da5b0, 0x60140300836010331, 0x180500c020d807010330, 0x6014030083601c341, 0x180500c020d807010340, 0x60140300836010351, 0x6014030083601c351]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_5 : ∀ m ∈ g48_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_5 all_nil (by decide +kernel)

def g48_6 : List (ℕ × List ℕ) := decodeGroup [0x180500c020d807010350, 0x180500c020d807010360, 0x180500c070d8020100b0, 0x180500c070d8020100c0, 0x180500c070d8020100e0, 0x180500c070d8020100d0, 0x1805008070d8030101b0, 0x60140201c3600c1c1, 0x1805008070d8030101c0, 0x60140201c3600c1e1, 0x1805008070d8030101e0, 0x1805008070d8030101d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_6 : ∀ m ∈ g48_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_6 all_nil (by decide +kernel)

def g48_7 : List (ℕ × List ℕ) := decodeGroup [0x600c0201c360142b1, 0x1803008070d8050102b0, 0x1803008070d8050102c0, 0x1803008070d8050102d0, 0x600c0201c360142e1, 0x1803008070d8050102e0, 0x1403008070d8060102f0, 0x1403008070d806010300, 0x1403008070d806010310, 0x1403008070d806010320, 0x180500c040d80201c170, 0x180500c040d80201c180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_7 : ∀ m ∈ g48_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_7 all_nil (by decide +kernel)

def g48_8 : List (ℕ × List ℕ) := decodeGroup [0x180500c040d80201c1a0, 0x180500c040d80201c190, 0x1805008040d80301c270, 0x1805008040d80301c280, 0x1805008040d80301c2a0, 0x1805008040d80301c290, 0x1803008040d80501c3b0, 0x1803008040d80501c3c0, 0x1803008040d80501c3e0, 0x1803008040d80501c3d0, 0x1403008040d80601c3f0, 0x1403008040d80601c400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_8 : ∀ m ∈ g48_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_8 all_nil (by decide +kernel)

def g48_9 : List (ℕ × List ℕ) := decodeGroup [0x1403008040d80601c420, 0x1403008040d80601c410, 0x180501c040d803008010, 0x180501c040d803008080, 0x180501c040d803008090, 0x180501c040d8030080a0, 0x180301c040d8050080f0, 0x180301c040d805008100, 0x180301c040d805008110, 0x180301c040d805008120, 0x140301c040d806008130, 0x140301c040d806008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_9 : ∀ m ∈ g48_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_9 all_nil (by decide +kernel)

def g48_10 : List (ℕ × List ℕ) := decodeGroup [0x140301c040d806008150, 0x140301c040d806008160, 0x180201c040d80500c1f0, 0x180201c040d80500c200, 0x180201c040d80500c210, 0x180201c040d80500c220, 0x140201c040d80600c230, 0x140201c040d80600c240, 0x140201c040d80600c250, 0x140201c040d80600c260, 0xc0201c040d806014370, 0xc0201c040d806014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_10 : ∀ m ∈ g48_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_10 all_nil (by decide +kernel)

def g48_11 : List (ℕ × List ℕ) := decodeGroup [0xc0201c040d806014390, 0xc0201c040d8060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_11 : ∀ m ∈ g48_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_11 all_nil (by decide +kernel)

def g48 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010362]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48 : ∀ m ∈ g48, Dead 8 m.1 m.2 :=
  dead_group (g48_1 ++ (g48_2 ++ (g48_3 ++ (g48_4 ++ (g48_5 ++ (g48_6 ++ (g48_7 ++ (g48_8 ++ (g48_9 ++ (g48_10 ++ g48_11)))))))))) 6 8 g48 (all_append d48_1 (all_append d48_2 (all_append d48_3 (all_append d48_4 (all_append d48_5 (all_append d48_6 (all_append d48_7 (all_append d48_8 (all_append d48_9 (all_append d48_10 d48_11)))))))))) (by decide +kernel)

def g49_1 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014371, 0x1c0400c02018050dc370, 0x1c0400c02018052, 0x701003008060dc051, 0x70100300806014051, 0x1c0400c02018050dc050, 0x70100300806014431, 0x1c0400c02018050dc430, 0x701003008060dc391, 0x70100300806014391, 0x1c0400c02018050dc390, 0x70100300805018371]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_1 : ∀ m ∈ g49_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_1 all_nil (by decide +kernel)

def g49_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c02014060dc370, 0x1c0400c02014062, 0x701003008050dc061, 0x70100300805018061, 0x1c0400c02014060dc060, 0x70100300805018431, 0x1c0400c02014060dc430, 0x701003008050dc3a1, 0x701003008050183a1, 0x1c0400c02014060dc3a0, 0x70100301805008c01, 0x1c0400c06014020dcc00]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_2 : ∀ m ∈ g49_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_2 all_nil (by decide +kernel)

def g49_3 : List (ℕ × List ℕ) := decodeGroup [0x7010030180500a5c1, 0x1c0400c06014020de5c0, 0x70100301805008e41, 0x1c0400c06014020dce40, 0x7010030180500a5d1, 0x1c0400c06014020de5d0, 0x7010020180500d701, 0x1c0400806014030dd700, 0x7010020180500e5e1, 0x1c0400806014030de5e0, 0x7010020180500d941, 0x1c0400806014030dd940]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_3 : ∀ m ∈ g49_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_3 all_nil (by decide +kernel)

def g49_4 : List (ℕ × List ℕ) := decodeGroup [0x7010020180500e5f1, 0x1c0400806014030de5f0, 0x700c0201805011e81, 0x1c0300806014040dde80, 0x700c0201805012601, 0x1c0300806014040de600, 0x700c02018050120c1, 0x1c0300806014040de0c0, 0x700c0201805012611, 0x1c0300806014040de610, 0x400c020180501e621, 0x100300806014070de620]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_4 : ∀ m ∈ g49_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_4 all_nil (by decide +kernel)

def g49_5 : List (ℕ × List ℕ) := decodeGroup [0x400c020180501e631, 0x100300806014070de630, 0x400c020180501e641, 0x100300806014070de640, 0x400c020180501e651, 0x100300806014070de650, 0x1c0400c020dc06014370, 0x1c0400c020dc382, 0x70100300837014381, 0x70100300837018381, 0x1c0400c020dc06014380, 0x70100300837018391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_5 : ∀ m ∈ g49_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_5 all_nil (by decide +kernel)

def g49_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c020dc06014390, 0x701003008370143a1, 0x1c0400c020dc060143a0, 0x1c0400c060dc020140f0, 0x1c0400c060dc02014100, 0x1c0400c060dc02014120, 0x1c0400c060dc02014110, 0x1c04008060dc030141f0, 0x1c04008060dc03014200, 0x1c04008060dc03014220, 0x1c04008060dc03014210, 0x1c03008060dc040142b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_6 : ∀ m ∈ g49_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_6 all_nil (by decide +kernel)

def g49_7 : List (ℕ × List ℕ) := decodeGroup [0x700c02018370102c1, 0x1c03008060dc040142c0, 0x700c02018370102e1, 0x1c03008060dc040142e0, 0x1c03008060dc040142d0, 0x1003008060dc070143b0, 0x1003008060dc070143c0, 0x1003008060dc070143d0, 0x1003008060dc070143e0, 0x1c0400c050dc02018130, 0x70100301437008141, 0x1c0400c050dc02018140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_7 : ∀ m ∈ g49_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_7 all_nil (by decide +kernel)

def g49_8 : List (ℕ × List ℕ) := decodeGroup [0x70100301437008161, 0x1c0400c050dc02018160, 0x1c0400c050dc02018150, 0x7010020143700c231, 0x1c04008050dc03018230, 0x1c04008050dc03018240, 0x1c04008050dc03018260, 0x7010020143700c251, 0x1c04008050dc03018250, 0x700c02014370102f1, 0x1c03008050dc040182f0, 0x1c03008050dc04018300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_8 : ∀ m ∈ g49_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_8 all_nil (by decide +kernel)

def g49_9 : List (ℕ × List ℕ) := decodeGroup [0x1c03008050dc04018320, 0x700c0201437010311, 0x1c03008050dc04018310, 0x400c020143701c3f1, 0x1003008050dc070183f0, 0x1003008050dc07018400, 0x1003008050dc07018410, 0x400c020143701c421, 0x1003008050dc07018420, 0x1c04018050dc03008010, 0x1c04018050dc03008080, 0x1c04018050dc03008090]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_9 : ∀ m ∈ g49_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_9 all_nil (by decide +kernel)

def g49_10 : List (ℕ × List ℕ) := decodeGroup [0x1c04018050dc030080a0, 0x1c03018050dc040080b0, 0x1c03018050dc040080c0, 0x1c03018050dc040080d0, 0x1c03018050dc040080e0, 0x1003018050dc07008170, 0x1003018050dc07008180, 0x1003018050dc07008190, 0x1003018050dc070081a0, 0x1c02018050dc0400c1b0, 0x1c02018050dc0400c1c0, 0x1c02018050dc0400c1d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_10 : ∀ m ∈ g49_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_10 all_nil (by decide +kernel)

def g49_11 : List (ℕ × List ℕ) := decodeGroup [0x1c02018050dc0400c1e0, 0x1002018050dc0700c270, 0x1002018050dc0700c280, 0x1002018050dc0700c290, 0x1002018050dc0700c2a0, 0xc02018050dc07010330, 0xc02018050dc07010340, 0xc02018050dc07010350, 0xc02018050dc07010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_11 : ∀ m ∈ g49_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_11 all_nil (by decide +kernel)

def g49 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014372]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49 : ∀ m ∈ g49, Dead 8 m.1 m.2 :=
  dead_group (g49_1 ++ (g49_2 ++ (g49_3 ++ (g49_4 ++ (g49_5 ++ (g49_6 ++ (g49_7 ++ (g49_8 ++ (g49_9 ++ (g49_10 ++ g49_11)))))))))) 6 8 g49 (all_append d49_1 (all_append d49_2 (all_append d49_3 (all_append d49_4 (all_append d49_5 (all_append d49_6 (all_append d49_7 (all_append d49_8 (all_append d49_9 (all_append d49_10 d49_11)))))))))) (by decide +kernel)

def g50_1 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c02018052, 0x701003008060e0051, 0x70100300806014051, 0x1c0400c02018050e0050, 0x70100300806014381, 0x1c0400c02018050e0380, 0x701003008060e03a1, 0x701003008060143a1, 0x1c0400c02018050e03a0, 0x70100300806014431, 0x1c0400c02018050e0430, 0x1c0400c02014062]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_1 : ∀ m ∈ g50_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_1 all_nil (by decide +kernel)

def g50_2 : List (ℕ × List ℕ) := decodeGroup [0x701003008050e0061, 0x70100300805018061, 0x1c0400c02014060e0060, 0x70100300805018381, 0x1c0400c02014060e0380, 0x701003008050e0391, 0x70100300805018391, 0x1c0400c02014060e0390, 0x70100300805018431, 0x1c0400c02014060e0430, 0x7010030180500a661, 0x1c0400c06014020e2660]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_2 : ∀ m ∈ g50_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_2 all_nil (by decide +kernel)

def g50_3 : List (ℕ × List ℕ) := decodeGroup [0x70100301805008cd1, 0x1c0400c06014020e0cd0, 0x7010030180500a671, 0x1c0400c06014020e2670, 0x70100301805008da1, 0x1c0400c06014020e0da0, 0x7010020180500e681, 0x1c0400806014030e2680, 0x7010020180500d7d1, 0x1c0400806014030e17d0, 0x7010020180500e691, 0x1c0400806014030e2690]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_3 : ∀ m ∈ g50_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_3 all_nil (by decide +kernel)

def g50_4 : List (ℕ × List ℕ) := decodeGroup [0x7010020180500d8a1, 0x1c0400806014030e18a0, 0x700c02018050126a1, 0x1c0300806014040e26a0, 0x700c0201805011f51, 0x1c0300806014040e1f50, 0x700c02018050126b1, 0x1c0300806014040e26b0, 0x700c0201805012021, 0x1c0300806014040e2020, 0x400c020180501e6c1, 0x100300806014070e26c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_4 : ∀ m ∈ g50_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_4 all_nil (by decide +kernel)

def g50_5 : List (ℕ × List ℕ) := decodeGroup [0x400c020180501e6d1, 0x100300806014070e26d0, 0x400c020180501e6e1, 0x100300806014070e26e0, 0x400c020180501e6f1, 0x100300806014070e26f0, 0x1c0400c020e0372, 0x70100300838014371, 0x70100300838018371, 0x1c0400c020e006014370, 0x1c0400c020e006014380, 0x70100300838014391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_5 : ∀ m ∈ g50_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_5 all_nil (by decide +kernel)

def g50_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c020e006014390, 0x701003008380183a1, 0x1c0400c020e0060143a0, 0x1c0400c060e0020140f0, 0x1c0400c060e002014100, 0x1c0400c060e002014120, 0x1c0400c060e002014110, 0x1c04008060e0030141f0, 0x1c04008060e003014200, 0x1c04008060e003014220, 0x1c04008060e003014210, 0x1c03008060e0040142b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_6 : ∀ m ∈ g50_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_6 all_nil (by decide +kernel)

def g50_7 : List (ℕ × List ℕ) := decodeGroup [0x1c03008060e0040142c0, 0x1c03008060e0040142e0, 0x1c03008060e0040142d0, 0x1003008060e0070143b0, 0x1003008060e0070143c0, 0x1003008060e0070143d0, 0x1003008060e0070143e0, 0x1c0400c050e002018130, 0x1c0400c050e002018140, 0x1c0400c050e002018160, 0x1c0400c050e002018150, 0x1c04008050e003018230]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_7 : ∀ m ∈ g50_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_7 all_nil (by decide +kernel)

def g50_8 : List (ℕ × List ℕ) := decodeGroup [0x1c04008050e003018240, 0x1c04008050e003018260, 0x1c04008050e003018250, 0x1c03008050e0040182f0, 0x1c03008050e004018300, 0x1c03008050e004018320, 0x1c03008050e004018310, 0x1003008050e0070183f0, 0x1003008050e007018400, 0x1003008050e007018410, 0x1003008050e007018420, 0x1c04018050e003008010]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_8 : ∀ m ∈ g50_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_8 all_nil (by decide +kernel)

def g50_9 : List (ℕ × List ℕ) := decodeGroup [0x1c04018050e003008080, 0x1c04018050e003008090, 0x1c04018050e0030080a0, 0x1c03018050e0040080b0, 0x1c03018050e0040080c0, 0x1c03018050e0040080d0, 0x1c03018050e0040080e0, 0x1003018050e007008170, 0x1003018050e007008180, 0x1003018050e007008190, 0x1003018050e0070081a0, 0x1c02018050e00400c1b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_9 : ∀ m ∈ g50_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_9 all_nil (by decide +kernel)

def g50_10 : List (ℕ × List ℕ) := decodeGroup [0x1c02018050e00400c1c0, 0x1c02018050e00400c1d0, 0x1c02018050e00400c1e0, 0x1002018050e00700c270, 0x1002018050e00700c280, 0x1002018050e00700c290, 0x1002018050e00700c2a0, 0xc02018050e007010330, 0xc02018050e007010340, 0xc02018050e007010350, 0xc02018050e007010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_10 : ∀ m ∈ g50_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_10 all_nil (by decide +kernel)

def g50 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014382]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50 : ∀ m ∈ g50, Dead 8 m.1 m.2 :=
  dead_group (g50_1 ++ (g50_2 ++ (g50_3 ++ (g50_4 ++ (g50_5 ++ (g50_6 ++ (g50_7 ++ (g50_8 ++ (g50_9 ++ g50_10))))))))) 6 8 g50 (all_append d50_1 (all_append d50_2 (all_append d50_3 (all_append d50_4 (all_append d50_5 (all_append d50_6 (all_append d50_7 (all_append d50_8 (all_append d50_9 d50_10))))))))) (by decide +kernel)

def g51_1 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014391, 0x1c0400c02018050e4390, 0x1c0400c02018052, 0x701003008060e4051, 0x70100300806014051, 0x1c0400c02018050e4050, 0x70100300806014431, 0x1c0400c02018050e4430, 0x701003008060e4371, 0x70100300806014371, 0x1c0400c02018050e4370, 0x70100300805018431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_1 : ∀ m ∈ g51_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_1 all_nil (by decide +kernel)

def g51_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c02014060e4430, 0x701003008050e4381, 0x70100300805018381, 0x1c0400c02014060e4380, 0x70100300805018391, 0x1c0400c02014060e4390, 0x1c0400c02014062, 0x701003008050e4061, 0x70100300805018061, 0x1c0400c02014060e4060, 0x70100301805008c21, 0x1c0400c06014020e4c20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_2 : ∀ m ∈ g51_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_2 all_nil (by decide +kernel)

def g51_3 : List (ℕ × List ℕ) := decodeGroup [0x7010030180500a701, 0x1c0400c06014020e6700, 0x70100301805008e61, 0x1c0400c06014020e4e60, 0x7010030180500a711, 0x1c0400c06014020e6710, 0x7010020180500d721, 0x1c0400806014030e5720, 0x7010020180500e721, 0x1c0400806014030e6720, 0x7010020180500d961, 0x1c0400806014030e5960]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_3 : ∀ m ∈ g51_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_3 all_nil (by decide +kernel)

def g51_4 : List (ℕ × List ℕ) := decodeGroup [0x7010020180500e731, 0x1c0400806014030e6730, 0x700c0201805011ea1, 0x1c0300806014040e5ea0, 0x700c0201805012741, 0x1c0300806014040e6740, 0x700c02018050120e1, 0x1c0300806014040e60e0, 0x700c0201805012751, 0x1c0300806014040e6750, 0x400c020180501e761, 0x100300806014070e6760]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_4 : ∀ m ∈ g51_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_4 all_nil (by decide +kernel)

def g51_5 : List (ℕ × List ℕ) := decodeGroup [0x400c020180501e771, 0x100300806014070e6770, 0x400c020180501e781, 0x100300806014070e6780, 0x400c020180501e791, 0x100300806014070e6790, 0x70100300839018371, 0x1c0400c020e406014370, 0x70100300839014381, 0x1c0400c020e406014380, 0x1c0400c020e406014390, 0x1c0400c020e43a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_5 : ∀ m ∈ g51_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_5 all_nil (by decide +kernel)

def g51_6 : List (ℕ × List ℕ) := decodeGroup [0x701003008390143a1, 0x701003008390183a1, 0x1c0400c020e4060143a0, 0x1c0400c060e4020140f0, 0x1c0400c060e402014100, 0x1c0400c060e402014120, 0x1c0400c060e402014110, 0x1c04008060e4030141f0, 0x1c04008060e403014200, 0x1c04008060e403014220, 0x1c04008060e403014210, 0x1c03008060e4040142b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_6 : ∀ m ∈ g51_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_6 all_nil (by decide +kernel)

def g51_7 : List (ℕ × List ℕ) := decodeGroup [0x1c03008060e4040142c0, 0x1c03008060e4040142e0, 0x1c03008060e4040142d0, 0x1003008060e4070143b0, 0x1003008060e4070143c0, 0x1003008060e4070143d0, 0x1003008060e4070143e0, 0x1c0400c050e402018130, 0x70100301439008141, 0x1c0400c050e402018140, 0x70100301439008161, 0x1c0400c050e402018160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_7 : ∀ m ∈ g51_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_7 all_nil (by decide +kernel)

def g51_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c050e402018150, 0x7010020143900c231, 0x1c04008050e403018230, 0x1c04008050e403018240, 0x1c04008050e403018260, 0x7010020143900c251, 0x1c04008050e403018250, 0x700c02014390102f1, 0x1c03008050e4040182f0, 0x1c03008050e404018300, 0x1c03008050e404018320, 0x700c0201439010311]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_8 : ∀ m ∈ g51_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_8 all_nil (by decide +kernel)

def g51_9 : List (ℕ × List ℕ) := decodeGroup [0x1c03008050e404018310, 0x400c020143901c3f1, 0x1003008050e4070183f0, 0x1003008050e407018400, 0x1003008050e407018410, 0x400c020143901c421, 0x1003008050e407018420, 0x1c04018050e403008010, 0x1c04018050e403008080, 0x1c04018050e403008090, 0x1c04018050e4030080a0, 0x1c03018050e4040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_9 : ∀ m ∈ g51_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_9 all_nil (by decide +kernel)

def g51_10 : List (ℕ × List ℕ) := decodeGroup [0x1c03018050e4040080c0, 0x1c03018050e4040080d0, 0x1c03018050e4040080e0, 0x1003018050e407008170, 0x1003018050e407008180, 0x1003018050e407008190, 0x1003018050e4070081a0, 0x1c02018050e40400c1b0, 0x1c02018050e40400c1c0, 0x1c02018050e40400c1d0, 0x1c02018050e40400c1e0, 0x1002018050e40700c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_10 : ∀ m ∈ g51_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_10 all_nil (by decide +kernel)

def g51_11 : List (ℕ × List ℕ) := decodeGroup [0x1002018050e40700c280, 0x1002018050e40700c290, 0x1002018050e40700c2a0, 0xc02018050e407010330, 0xc02018050e407010340, 0xc02018050e407010350, 0xc02018050e407010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_11 : ∀ m ∈ g51_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_11 all_nil (by decide +kernel)

def g51 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014392]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51 : ∀ m ∈ g51, Dead 8 m.1 m.2 :=
  dead_group (g51_1 ++ (g51_2 ++ (g51_3 ++ (g51_4 ++ (g51_5 ++ (g51_6 ++ (g51_7 ++ (g51_8 ++ (g51_9 ++ (g51_10 ++ g51_11)))))))))) 6 8 g51 (all_append d51_1 (all_append d51_2 (all_append d51_3 (all_append d51_4 (all_append d51_5 (all_append d51_6 (all_append d51_7 (all_append d51_8 (all_append d51_9 (all_append d51_10 d51_11)))))))))) (by decide +kernel)

def g52_1 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014431, 0x1c0400c02018050e8430, 0x701003008060e8381, 0x70100300806014381, 0x1c0400c02018050e8380, 0x701003008060143a1, 0x1c0400c02018050e83a0, 0x1c0400c02018052, 0x701003008060e8051, 0x70100300806014051, 0x1c0400c02018050e8050, 0x701003008050183a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_1 : ∀ m ∈ g52_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_1 all_nil (by decide +kernel)

def g52_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c02014060e83a0, 0x1c0400c02014062, 0x701003008050e8061, 0x70100300805018061, 0x1c0400c02014060e8060, 0x70100300805018431, 0x1c0400c02014060e8430, 0x701003008050e8371, 0x70100300805018371, 0x1c0400c02014060e8370, 0x70100301805008d81, 0x1c0400c06014020e8d80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_2 : ∀ m ∈ g52_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_2 all_nil (by decide +kernel)

def g52_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c060167a2, 0x701003018050ea7a1, 0x7010030180500a7a1, 0x1c0400c06014020ea7a0, 0x70100301805008cf1, 0x1c0400c06014020e8cf0, 0x1c0400c060167b2, 0x701003018050ea7b1, 0x7010030180500a7b1, 0x1c0400c06014020ea7b0, 0x7010020180500d881, 0x1c0400806014030e9880]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_3 : ∀ m ∈ g52_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_3 all_nil (by decide +kernel)

def g52_4 : List (ℕ × List ℕ) := decodeGroup [0x7010020180500e7c1, 0x1c0400806014030ea7c0, 0x7010020180500d7f1, 0x1c0400806014030e97f0, 0x7010020180500e7d1, 0x1c0400806014030ea7d0, 0x700c0201805012001, 0x1c0300806014040ea000, 0x700c02018050127e1, 0x1c0300806014040ea7e0, 0x700c0201805011f71, 0x1c0300806014040e9f70]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_4 : ∀ m ∈ g52_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_4 all_nil (by decide +kernel)

def g52_5 : List (ℕ × List ℕ) := decodeGroup [0x700c02018050127f1, 0x1c0300806014040ea7f0, 0x400c020180501e801, 0x100300806014070ea800, 0x400c020180501e811, 0x100300806014070ea810, 0x400c020180501e821, 0x100300806014070ea820, 0x400c020180501e831, 0x100300806014070ea830, 0x7010030083a014371, 0x1c0400c020e806014370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_5 : ∀ m ∈ g52_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_5 all_nil (by decide +kernel)

def g52_6 : List (ℕ × List ℕ) := decodeGroup [0x7010030083a018381, 0x1c0400c020e806014380, 0x1c0400c020e8392, 0x7010030083a014391, 0x7010030083a018391, 0x1c0400c020e806014390, 0x1c0400c020e8060143a0, 0x1c0400c060e8020140f0, 0x1c0400c060e802014100, 0x1c0400c060e802014120, 0x1c0400c060e802014110, 0x1c04008060e8030141f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_6 : ∀ m ∈ g52_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_6 all_nil (by decide +kernel)

def g52_7 : List (ℕ × List ℕ) := decodeGroup [0x1c04008060e803014200, 0x1c04008060e803014220, 0x1c04008060e803014210, 0x1c03008060e8040142b0, 0x700c020183a0102c1, 0x1c03008060e8040142c0, 0x700c020183a0102e1, 0x1c03008060e8040142e0, 0x1c03008060e8040142d0, 0x1003008060e8070143b0, 0x1003008060e8070143c0, 0x1003008060e8070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_7 : ∀ m ∈ g52_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_7 all_nil (by decide +kernel)

def g52_8 : List (ℕ × List ℕ) := decodeGroup [0x1003008060e8070143e0, 0x1c0400c050e802018130, 0x1c0400c050e802018140, 0x1c0400c050e802018160, 0x1c0400c050e802018150, 0x1c04008050e803018230, 0x1c04008050e803018240, 0x1c04008050e803018260, 0x1c04008050e803018250, 0x1c03008050e8040182f0, 0x1c03008050e804018300, 0x1c03008050e804018320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_8 : ∀ m ∈ g52_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_8 all_nil (by decide +kernel)

def g52_9 : List (ℕ × List ℕ) := decodeGroup [0x1c03008050e804018310, 0x1003008050e8070183f0, 0x1003008050e807018400, 0x1003008050e807018410, 0x1003008050e807018420, 0x1c04018050e803008010, 0x1c04018050e803008080, 0x1c04018050e803008090, 0x1c04018050e8030080a0, 0x1c03018050e8040080b0, 0x1c03018050e8040080c0, 0x1c03018050e8040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_9 : ∀ m ∈ g52_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_9 all_nil (by decide +kernel)

def g52_10 : List (ℕ × List ℕ) := decodeGroup [0x1c03018050e8040080e0, 0x1003018050e807008170, 0x1003018050e807008180, 0x1003018050e807008190, 0x1003018050e8070081a0, 0x1c02018050e80400c1b0, 0x1c02018050e80400c1c0, 0x1c02018050e80400c1d0, 0x1c02018050e80400c1e0, 0x1002018050e80700c270, 0x1002018050e80700c280, 0x1002018050e80700c290]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_10 : ∀ m ∈ g52_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_10 all_nil (by decide +kernel)

def g52_11 : List (ℕ × List ℕ) := decodeGroup [0x1002018050e80700c2a0, 0xc02018050e807010330, 0xc02018050e807010340, 0xc02018050e807010350, 0xc02018050e807010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_11 : ∀ m ∈ g52_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_11 all_nil (by decide +kernel)

def g52 : List (ℕ × List ℕ) := decodeGroup [0x701003008060143a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52 : ∀ m ∈ g52, Dead 8 m.1 m.2 :=
  dead_group (g52_1 ++ (g52_2 ++ (g52_3 ++ (g52_4 ++ (g52_5 ++ (g52_6 ++ (g52_7 ++ (g52_8 ++ (g52_9 ++ (g52_10 ++ g52_11)))))))))) 6 8 g52 (all_append d52_1 (all_append d52_2 (all_append d52_3 (all_append d52_4 (all_append d52_5 (all_append d52_6 (all_append d52_7 (all_append d52_8 (all_append d52_9 (all_append d52_10 d52_11)))))))))) (by decide +kernel)

def g53_1 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143b1, 0x180400c0201c050ec3b0, 0x180400c0201c052, 0x601003008070ec051, 0x60100300807014051, 0x180400c0201c050ec050, 0x60100300807014431, 0x180400c0201c050ec430, 0x601003008070ec3d1, 0x601003008070143d1, 0x180400c0201c050ec3d0, 0x6010030080501c3b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_1 : ∀ m ∈ g53_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_1 all_nil (by decide +kernel)

def g53_2 : List (ℕ × List ℕ) := decodeGroup [0x180400c02014070ec3b0, 0x180400c02014072, 0x601003008050ec071, 0x6010030080501c071, 0x180400c02014070ec070, 0x6010030080501c431, 0x180400c02014070ec430, 0x601003008050ec3e1, 0x6010030080501c3e1, 0x180400c02014070ec3e0, 0x60100301c05008c41, 0x180400c07014020ecc40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_2 : ∀ m ∈ g53_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_2 all_nil (by decide +kernel)

def g53_3 : List (ℕ × List ℕ) := decodeGroup [0x60100301c0500a841, 0x180400c07014020ee840, 0x60100301c05008e81, 0x180400c07014020ece80, 0x60100301c0500a851, 0x180400c07014020ee850, 0x60100201c0500d741, 0x180400807014030ed740, 0x60100201c0500e861, 0x180400807014030ee860, 0x60100201c0500d981, 0x180400807014030ed980]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_3 : ∀ m ∈ g53_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_3 all_nil (by decide +kernel)

def g53_4 : List (ℕ × List ℕ) := decodeGroup [0x60100201c0500e871, 0x180400807014030ee870, 0x600c0201c05011ec1, 0x180300807014040edec0, 0x600c0201c05012881, 0x180300807014040ee880, 0x600c0201c05012101, 0x180300807014040ee100, 0x600c0201c05012891, 0x180300807014040ee890, 0x400c0201c0501a621, 0x100300807014060ee620]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_4 : ∀ m ∈ g53_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_4 all_nil (by decide +kernel)

def g53_5 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c0501a8a1, 0x100300807014060ee8a0, 0x400c0201c0501a761, 0x100300807014060ee760, 0x400c0201c0501a8b1, 0x100300807014060ee8b0, 0x180400c020ec070143b0, 0x6010030083b0143c1, 0x6010030083b01c3c1, 0x180400c020ec070143c0, 0x6010030083b01c3d1, 0x180400c020ec070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_5 : ∀ m ∈ g53_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_5 all_nil (by decide +kernel)

def g53_6 : List (ℕ × List ℕ) := decodeGroup [0x6010030083b0143e1, 0x180400c020ec070143e0, 0x180400c070ec020140f0, 0x180400c070ec02014100, 0x180400c070ec02014120, 0x180400c070ec02014110, 0x1804008070ec030141f0, 0x60100201c3b00c201, 0x1804008070ec03014200, 0x60100201c3b00c221, 0x1804008070ec03014220, 0x1804008070ec03014210]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_6 : ∀ m ∈ g53_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_6 all_nil (by decide +kernel)

def g53_7 : List (ℕ × List ℕ) := decodeGroup [0x1803008070ec040142b0, 0x1803008070ec040142c0, 0x1803008070ec040142e0, 0x1803008070ec040142d0, 0x1003008070ec06014370, 0x1003008070ec06014380, 0x1003008070ec06014390, 0x1003008070ec060143a0, 0x180400c050ec0201c170, 0x180400c050ec0201c180, 0x180400c050ec0201c1a0, 0x180400c050ec0201c190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_7 : ∀ m ∈ g53_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_7 all_nil (by decide +kernel)

def g53_8 : List (ℕ × List ℕ) := decodeGroup [0x6010020143b00c271, 0x1804008050ec0301c270, 0x1804008050ec0301c280, 0x1804008050ec0301c2a0, 0x6010020143b00c291, 0x1804008050ec0301c290, 0x600c020143b010331, 0x1803008050ec0401c330, 0x1803008050ec0401c340, 0x1803008050ec0401c360, 0x600c020143b010351, 0x1803008050ec0401c350]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_8 : ∀ m ∈ g53_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_8 all_nil (by decide +kernel)

def g53_9 : List (ℕ × List ℕ) := decodeGroup [0x1003008050ec0601c3f0, 0x1003008050ec0601c400, 0x1003008050ec0601c420, 0x1003008050ec0601c410, 0x180401c050ec03008010, 0x180401c050ec03008080, 0x180401c050ec03008090, 0x180401c050ec030080a0, 0x180301c050ec040080b0, 0x180301c050ec040080c0, 0x180301c050ec040080d0, 0x180301c050ec040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_9 : ∀ m ∈ g53_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_9 all_nil (by decide +kernel)

def g53_10 : List (ℕ × List ℕ) := decodeGroup [0x100301c050ec06008130, 0x100301c050ec06008140, 0x100301c050ec06008150, 0x100301c050ec06008160, 0x180201c050ec0400c1b0, 0x180201c050ec0400c1c0, 0x180201c050ec0400c1d0, 0x180201c050ec0400c1e0, 0x100201c050ec0600c230, 0x100201c050ec0600c240, 0x100201c050ec0600c250, 0x100201c050ec0600c260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_10 : ∀ m ∈ g53_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_10 all_nil (by decide +kernel)

def g53_11 : List (ℕ × List ℕ) := decodeGroup [0xc0201c050ec060102f0, 0xc0201c050ec06010300, 0xc0201c050ec06010310, 0xc0201c050ec06010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_11 : ∀ m ∈ g53_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_11 all_nil (by decide +kernel)

def g53 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53 : ∀ m ∈ g53, Dead 8 m.1 m.2 :=
  dead_group (g53_1 ++ (g53_2 ++ (g53_3 ++ (g53_4 ++ (g53_5 ++ (g53_6 ++ (g53_7 ++ (g53_8 ++ (g53_9 ++ (g53_10 ++ g53_11)))))))))) 6 8 g53 (all_append d53_1 (all_append d53_2 (all_append d53_3 (all_append d53_4 (all_append d53_5 (all_append d53_6 (all_append d53_7 (all_append d53_8 (all_append d53_9 (all_append d53_10 d53_11)))))))))) (by decide +kernel)

def g54_1 : List (ℕ × List ℕ) := decodeGroup [0x180400c0201c052, 0x601003008070f0051, 0x60100300807014051, 0x180400c0201c050f0050, 0x601003008070143c1, 0x180400c0201c050f03c0, 0x601003008070f03e1, 0x601003008070143e1, 0x180400c0201c050f03e0, 0x60100300807014431, 0x180400c0201c050f0430, 0x180400c02014072]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_1 : ∀ m ∈ g54_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_1 all_nil (by decide +kernel)

def g54_2 : List (ℕ × List ℕ) := decodeGroup [0x601003008050f0071, 0x6010030080501c071, 0x180400c02014070f0070, 0x6010030080501c3c1, 0x180400c02014070f03c0, 0x601003008050f03d1, 0x6010030080501c3d1, 0x180400c02014070f03d0, 0x6010030080501c431, 0x180400c02014070f0430, 0x180400c070168c2, 0x60100301c050f28c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_2 : ∀ m ∈ g54_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_2 all_nil (by decide +kernel)

def g54_3 : List (ℕ × List ℕ) := decodeGroup [0x60100301c0500a8c1, 0x180400c07014020f28c0, 0x60100301c05008d11, 0x180400c07014020f0d10, 0x180400c070168d2, 0x60100301c050f28d1, 0x60100301c0500a8d1, 0x180400c07014020f28d0, 0x60100301c05008de1, 0x180400c07014020f0de0, 0x60100201c0500e8e1, 0x180400807014030f28e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_3 : ∀ m ∈ g54_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_3 all_nil (by decide +kernel)

def g54_4 : List (ℕ × List ℕ) := decodeGroup [0x60100201c0500d811, 0x180400807014030f1810, 0x60100201c0500e8f1, 0x180400807014030f28f0, 0x60100201c0500d8e1, 0x180400807014030f18e0, 0x180300807016902, 0x600c0201c050f2901, 0x600c0201c05012901, 0x180300807014040f2900, 0x600c0201c05011f91, 0x180300807014040f1f90]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_4 : ∀ m ∈ g54_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_4 all_nil (by decide +kernel)

def g54_5 : List (ℕ × List ℕ) := decodeGroup [0x180300807016912, 0x600c0201c050f2911, 0x600c0201c05012911, 0x180300807014040f2910, 0x600c0201c05012061, 0x180300807014040f2060, 0x100300807016922, 0x400c0201c050f2921, 0x400c0201c0501a921, 0x100300807014060f2920, 0x400c0201c0501a6d1, 0x100300807014060f26d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_5 : ∀ m ∈ g54_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_5 all_nil (by decide +kernel)

def g54_6 : List (ℕ × List ℕ) := decodeGroup [0x100300807016932, 0x400c0201c050f2931, 0x400c0201c0501a931, 0x100300807014060f2930, 0x400c0201c0501a821, 0x100300807014060f2820, 0x6010030083c0143b1, 0x6010030083c01c3b1, 0x180400c020f0070143b0, 0x180400c020f0070143c0, 0x6010030083c0143d1, 0x180400c020f0070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_6 : ∀ m ∈ g54_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_6 all_nil (by decide +kernel)

def g54_7 : List (ℕ × List ℕ) := decodeGroup [0x6010030083c01c3e1, 0x180400c020f0070143e0, 0x180400c070f0020140f0, 0x180400c070f002014100, 0x180400c070f002014120, 0x180400c070f002014110, 0x1804008070f0030141f0, 0x1804008070f003014200, 0x1804008070f003014220, 0x1804008070f003014210, 0x1803008070f0040142b0, 0x600c0201c3c0102c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_7 : ∀ m ∈ g54_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_7 all_nil (by decide +kernel)

def g54_8 : List (ℕ × List ℕ) := decodeGroup [0x1803008070f0040142c0, 0x600c0201c3c0102e1, 0x1803008070f0040142e0, 0x1803008070f0040142d0, 0x1003008070f006014370, 0x1003008070f006014380, 0x1003008070f006014390, 0x1003008070f0060143a0, 0x180400c050f00201c170, 0x180400c050f00201c180, 0x180400c050f00201c1a0, 0x180400c050f00201c190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_8 : ∀ m ∈ g54_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_8 all_nil (by decide +kernel)

def g54_9 : List (ℕ × List ℕ) := decodeGroup [0x1804008050f00301c270, 0x1804008050f00301c280, 0x1804008050f00301c2a0, 0x1804008050f00301c290, 0x1803008050f00401c330, 0x1803008050f00401c340, 0x1803008050f00401c360, 0x1803008050f00401c350, 0x1003008050f00601c3f0, 0x1003008050f00601c400, 0x1003008050f00601c420, 0x1003008050f00601c410]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_9 : ∀ m ∈ g54_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_9 all_nil (by decide +kernel)

def g54_10 : List (ℕ × List ℕ) := decodeGroup [0x180401c050f003008010, 0x180401c050f003008080, 0x180401c050f003008090, 0x180401c050f0030080a0, 0x180301c050f0040080b0, 0x180301c050f0040080c0, 0x180301c050f0040080d0, 0x180301c050f0040080e0, 0x100301c050f006008130, 0x100301c050f006008140, 0x100301c050f006008150, 0x100301c050f006008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_10 : ∀ m ∈ g54_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_10 all_nil (by decide +kernel)

def g54_11 : List (ℕ × List ℕ) := decodeGroup [0x180201c050f00400c1b0, 0x180201c050f00400c1c0, 0x180201c050f00400c1d0, 0x180201c050f00400c1e0, 0x100201c050f00600c230, 0x100201c050f00600c240, 0x100201c050f00600c250, 0x100201c050f00600c260, 0xc0201c050f0060102f0, 0xc0201c050f006010300, 0xc0201c050f006010310, 0xc0201c050f006010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_11 : ∀ m ∈ g54_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_11 all_nil (by decide +kernel)

def g54 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54 : ∀ m ∈ g54, Dead 8 m.1 m.2 :=
  dead_group (g54_1 ++ (g54_2 ++ (g54_3 ++ (g54_4 ++ (g54_5 ++ (g54_6 ++ (g54_7 ++ (g54_8 ++ (g54_9 ++ (g54_10 ++ g54_11)))))))))) 6 8 g54 (all_append d54_1 (all_append d54_2 (all_append d54_3 (all_append d54_4 (all_append d54_5 (all_append d54_6 (all_append d54_7 (all_append d54_8 (all_append d54_9 (all_append d54_10 d54_11)))))))))) (by decide +kernel)

def g55_1 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143d1, 0x180400c0201c050f43d0, 0x180400c0201c052, 0x601003008070f4051, 0x60100300807014051, 0x180400c0201c050f4050, 0x60100300807014431, 0x180400c0201c050f4430, 0x601003008070f43b1, 0x601003008070143b1, 0x180400c0201c050f43b0, 0x6010030080501c431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_1 : ∀ m ∈ g55_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_1 all_nil (by decide +kernel)

def g55_2 : List (ℕ × List ℕ) := decodeGroup [0x180400c02014070f4430, 0x601003008050f43c1, 0x6010030080501c3c1, 0x180400c02014070f43c0, 0x6010030080501c3d1, 0x180400c02014070f43d0, 0x180400c02014072, 0x601003008050f4071, 0x6010030080501c071, 0x180400c02014070f4070, 0x60100301c05008c61, 0x180400c07014020f4c60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_2 : ∀ m ∈ g55_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_2 all_nil (by decide +kernel)

def g55_3 : List (ℕ × List ℕ) := decodeGroup [0x60100301c0500a941, 0x180400c07014020f6940, 0x60100301c05008ea1, 0x180400c07014020f4ea0, 0x60100301c0500a951, 0x180400c07014020f6950, 0x60100201c0500d761, 0x180400807014030f5760, 0x60100201c0500e961, 0x180400807014030f6960, 0x60100201c0500d9a1, 0x180400807014030f59a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_3 : ∀ m ∈ g55_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_3 all_nil (by decide +kernel)

def g55_4 : List (ℕ × List ℕ) := decodeGroup [0x60100201c0500e971, 0x180400807014030f6970, 0x600c0201c05011ee1, 0x180300807014040f5ee0, 0x600c0201c05012981, 0x180300807014040f6980, 0x600c0201c05012121, 0x180300807014040f6120, 0x600c0201c05012991, 0x180300807014040f6990, 0x400c0201c0501a641, 0x100300807014060f6640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_4 : ∀ m ∈ g55_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_4 all_nil (by decide +kernel)

def g55_5 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c0501a9a1, 0x100300807014060f69a0, 0x400c0201c0501a781, 0x100300807014060f6780, 0x400c0201c0501a9b1, 0x100300807014060f69b0, 0x6010030083d01c3b1, 0x180400c020f4070143b0, 0x6010030083d0143c1, 0x180400c020f4070143c0, 0x180400c020f4070143d0, 0x180400c020f43e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_5 : ∀ m ∈ g55_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_5 all_nil (by decide +kernel)

def g55_6 : List (ℕ × List ℕ) := decodeGroup [0x6010030083d0143e1, 0x6010030083d01c3e1, 0x180400c020f4070143e0, 0x180400c070f4020140f0, 0x180400c070f402014100, 0x180400c070f402014120, 0x180400c070f402014110, 0x1804008070f4030141f0, 0x1804008070f403014200, 0x1804008070f403014220, 0x1804008070f403014210, 0x1803008070f4040142b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_6 : ∀ m ∈ g55_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_6 all_nil (by decide +kernel)

def g55_7 : List (ℕ × List ℕ) := decodeGroup [0x600c0201c3d0102c1, 0x1803008070f4040142c0, 0x600c0201c3d0102e1, 0x1803008070f4040142e0, 0x1803008070f4040142d0, 0x1003008070f406014370, 0x1003008070f406014380, 0x1003008070f406014390, 0x1003008070f4060143a0, 0x180400c050f40201c170, 0x180400c050f40201c180, 0x180400c050f40201c1a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_7 : ∀ m ∈ g55_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_7 all_nil (by decide +kernel)

def g55_8 : List (ℕ × List ℕ) := decodeGroup [0x180400c050f40201c190, 0x6010020143d00c271, 0x1804008050f40301c270, 0x1804008050f40301c280, 0x1804008050f40301c2a0, 0x6010020143d00c291, 0x1804008050f40301c290, 0x600c020143d010331, 0x1803008050f40401c330, 0x1803008050f40401c340, 0x1803008050f40401c360, 0x600c020143d010351]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_8 : ∀ m ∈ g55_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_8 all_nil (by decide +kernel)

def g55_9 : List (ℕ × List ℕ) := decodeGroup [0x1803008050f40401c350, 0x1003008050f40601c3f0, 0x1003008050f40601c400, 0x1003008050f40601c420, 0x1003008050f40601c410, 0x180401c050f403008010, 0x180401c050f403008080, 0x180401c050f403008090, 0x180401c050f4030080a0, 0x180301c050f4040080b0, 0x180301c050f4040080c0, 0x180301c050f4040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_9 : ∀ m ∈ g55_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_9 all_nil (by decide +kernel)

def g55_10 : List (ℕ × List ℕ) := decodeGroup [0x180301c050f4040080e0, 0x100301c050f406008130, 0x100301c050f406008140, 0x100301c050f406008150, 0x100301c050f406008160, 0x180201c050f40400c1b0, 0x180201c050f40400c1c0, 0x180201c050f40400c1d0, 0x180201c050f40400c1e0, 0x100201c050f40600c230, 0x100201c050f40600c240, 0x100201c050f40600c250]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_10 : ∀ m ∈ g55_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_10 all_nil (by decide +kernel)

def g55_11 : List (ℕ × List ℕ) := decodeGroup [0x100201c050f40600c260, 0xc0201c050f4060102f0, 0xc0201c050f406010300, 0xc0201c050f406010310, 0xc0201c050f406010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_11 : ∀ m ∈ g55_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_11 all_nil (by decide +kernel)

def g55 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55 : ∀ m ∈ g55, Dead 8 m.1 m.2 :=
  dead_group (g55_1 ++ (g55_2 ++ (g55_3 ++ (g55_4 ++ (g55_5 ++ (g55_6 ++ (g55_7 ++ (g55_8 ++ (g55_9 ++ (g55_10 ++ g55_11)))))))))) 6 8 g55 (all_append d55_1 (all_append d55_2 (all_append d55_3 (all_append d55_4 (all_append d55_5 (all_append d55_6 (all_append d55_7 (all_append d55_8 (all_append d55_9 (all_append d55_10 d55_11)))))))))) (by decide +kernel)

def g56_1 : List (ℕ × List ℕ) := decodeGroup [0x60100300807014431, 0x180400c0201c050f8430, 0x601003008070f83c1, 0x601003008070143c1, 0x180400c0201c050f83c0, 0x601003008070143e1, 0x180400c0201c050f83e0, 0x180400c0201c052, 0x601003008070f8051, 0x60100300807014051, 0x180400c0201c050f8050, 0x6010030080501c3e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_1 : ∀ m ∈ g56_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_1 all_nil (by decide +kernel)

def g56_2 : List (ℕ × List ℕ) := decodeGroup [0x180400c02014070f83e0, 0x180400c02014072, 0x601003008050f8071, 0x6010030080501c071, 0x180400c02014070f8070, 0x6010030080501c431, 0x180400c02014070f8430, 0x601003008050f83b1, 0x6010030080501c3b1, 0x180400c02014070f83b0, 0x60100301c05008dc1, 0x180400c07014020f8dc0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_2 : ∀ m ∈ g56_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_2 all_nil (by decide +kernel)

def g56_3 : List (ℕ × List ℕ) := decodeGroup [0x60100301c0500a9c1, 0x180400c07014020fa9c0, 0x60100301c05008d31, 0x180400c07014020f8d30, 0x60100301c0500a9d1, 0x180400c07014020fa9d0, 0x60100201c0500d8c1, 0x180400807014030f98c0, 0x60100201c0500e9e1, 0x180400807014030fa9e0, 0x60100201c0500d831, 0x180400807014030f9830]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_3 : ∀ m ∈ g56_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_3 all_nil (by decide +kernel)

def g56_4 : List (ℕ × List ℕ) := decodeGroup [0x60100201c0500e9f1, 0x180400807014030fa9f0, 0x600c0201c05012041, 0x180300807014040fa040, 0x600c0201c05012a01, 0x180300807014040faa00, 0x600c0201c05011fb1, 0x180300807014040f9fb0, 0x600c0201c05012a11, 0x180300807014040faa10, 0x400c0201c0501a801, 0x100300807014060fa800]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_4 : ∀ m ∈ g56_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_4 all_nil (by decide +kernel)

def g56_5 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c0501aa21, 0x100300807014060faa20, 0x400c0201c0501a6f1, 0x100300807014060fa6f0, 0x400c0201c0501aa31, 0x100300807014060faa30, 0x6010030083e0143b1, 0x180400c020f8070143b0, 0x6010030083e01c3c1, 0x180400c020f8070143c0, 0x180400c020f83d2, 0x6010030083e0143d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_5 : ∀ m ∈ g56_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_5 all_nil (by decide +kernel)

def g56_6 : List (ℕ × List ℕ) := decodeGroup [0x6010030083e01c3d1, 0x180400c020f8070143d0, 0x180400c020f8070143e0, 0x180400c070f8020140f0, 0x180400c070f802014100, 0x180400c070f802014120, 0x180400c070f802014110, 0x1804008070f8030141f0, 0x60100201c3e00c201, 0x1804008070f803014200, 0x60100201c3e00c221, 0x1804008070f803014220]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_6 : ∀ m ∈ g56_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_6 all_nil (by decide +kernel)

def g56_7 : List (ℕ × List ℕ) := decodeGroup [0x1804008070f803014210, 0x1803008070f8040142b0, 0x1803008070f8040142c0, 0x1803008070f8040142e0, 0x1803008070f8040142d0, 0x1003008070f806014370, 0x1003008070f806014380, 0x1003008070f806014390, 0x1003008070f8060143a0, 0x180400c050f80201c170, 0x180400c050f80201c180, 0x180400c050f80201c1a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_7 : ∀ m ∈ g56_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_7 all_nil (by decide +kernel)

def g56_8 : List (ℕ × List ℕ) := decodeGroup [0x180400c050f80201c190, 0x1804008050f80301c270, 0x1804008050f80301c280, 0x1804008050f80301c2a0, 0x1804008050f80301c290, 0x1803008050f80401c330, 0x1803008050f80401c340, 0x1803008050f80401c360, 0x1803008050f80401c350, 0x1003008050f80601c3f0, 0x1003008050f80601c400, 0x1003008050f80601c420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_8 : ∀ m ∈ g56_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_8 all_nil (by decide +kernel)

def g56_9 : List (ℕ × List ℕ) := decodeGroup [0x1003008050f80601c410, 0x180401c050f803008010, 0x180401c050f803008080, 0x180401c050f803008090, 0x180401c050f8030080a0, 0x180301c050f8040080b0, 0x180301c050f8040080c0, 0x180301c050f8040080d0, 0x180301c050f8040080e0, 0x100301c050f806008130, 0x100301c050f806008140, 0x100301c050f806008150]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_9 : ∀ m ∈ g56_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_9 all_nil (by decide +kernel)

def g56_10 : List (ℕ × List ℕ) := decodeGroup [0x100301c050f806008160, 0x180201c050f80400c1b0, 0x180201c050f80400c1c0, 0x180201c050f80400c1d0, 0x180201c050f80400c1e0, 0x100201c050f80600c230, 0x100201c050f80600c240, 0x100201c050f80600c250, 0x100201c050f80600c260, 0xc0201c050f8060102f0, 0xc0201c050f806010300, 0xc0201c050f806010310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_10 : ∀ m ∈ g56_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_10 all_nil (by decide +kernel)

def g56_11 : List (ℕ × List ℕ) := decodeGroup [0xc0201c050f806010320]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_11 : ∀ m ∈ g56_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_11 all_nil (by decide +kernel)

def g56 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56 : ∀ m ∈ g56, Dead 8 m.1 m.2 :=
  dead_group (g56_1 ++ (g56_2 ++ (g56_3 ++ (g56_4 ++ (g56_5 ++ (g56_6 ++ (g56_7 ++ (g56_8 ++ (g56_9 ++ (g56_10 ++ g56_11)))))))))) 6 8 g56 (all_append d56_1 (all_append d56_2 (all_append d56_3 (all_append d56_4 (all_append d56_5 (all_append d56_6 (all_append d56_7 (all_append d56_8 (all_append d56_9 (all_append d56_10 d56_11)))))))))) (by decide +kernel)

def g57_1 : List (ℕ × List ℕ) := decodeGroup [0x501003008070183f1, 0x140400c0201c060fc3f0, 0x140400c0201c062, 0x501003008070fc061, 0x50100300807018061, 0x140400c0201c060fc060, 0x50100300807018431, 0x140400c0201c060fc430, 0x501003008070fc411, 0x50100300807018411, 0x140400c0201c060fc410, 0x5010030080601c3f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_1 : ∀ m ∈ g57_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_1 all_nil (by decide +kernel)

def g57_2 : List (ℕ × List ℕ) := decodeGroup [0x140400c02018070fc3f0, 0x140400c02018072, 0x501003008060fc071, 0x5010030080601c071, 0x140400c02018070fc070, 0x5010030080601c431, 0x140400c02018070fc430, 0x501003008060fc421, 0x5010030080601c421, 0x140400c02018070fc420, 0x50100301c06008f21, 0x140400c07018020fcf20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_2 : ∀ m ∈ g57_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_2 all_nil (by decide +kernel)

def g57_3 : List (ℕ × List ℕ) := decodeGroup [0x140400c0701aa42, 0x50100301c060fea41, 0x50100301c0600aa41, 0x140400c07018020fea40, 0x50100301c06009101, 0x140400c07018020fd100, 0x140400c0701aa52, 0x50100301c060fea51, 0x50100301c0600aa51, 0x140400c07018020fea50, 0x50100201c0600da21, 0x140400807018030fda20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_3 : ∀ m ∈ g57_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_3 all_nil (by decide +kernel)

def g57_4 : List (ℕ × List ℕ) := decodeGroup [0x50100201c0600ea61, 0x140400807018030fea60, 0x50100201c0600dc01, 0x140400807018030fdc00, 0x50100201c0600ea71, 0x140400807018030fea70, 0x500c0201c060121a1, 0x140300807018040fe1a0, 0x500c0201c06012a81, 0x140300807018040fea80, 0x500c0201c06012381, 0x140300807018040fe380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_4 : ∀ m ∈ g57_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_4 all_nil (by decide +kernel)

def g57_5 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c06012a91, 0x140300807018040fea90, 0x400c0201c06016621, 0x100300807018050fe620, 0x400c0201c06016aa1, 0x100300807018050feaa0, 0x400c0201c06016801, 0x100300807018050fe800, 0x400c0201c06016ab1, 0x100300807018050feab0, 0x140400c020fc070183f0, 0x140400c020fc402]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_5 : ∀ m ∈ g57_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_5 all_nil (by decide +kernel)

def g57_6 : List (ℕ × List ℕ) := decodeGroup [0x5010030083f018401, 0x5010030083f01c401, 0x140400c020fc07018400, 0x5010030083f01c411, 0x140400c020fc07018410, 0x5010030083f018421, 0x140400c020fc07018420, 0x50100301c3f008131, 0x140400c070fc02018130, 0x140400c070fc02018140, 0x140400c070fc02018160, 0x50100301c3f008151]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_6 : ∀ m ∈ g57_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_6 all_nil (by decide +kernel)

def g57_7 : List (ℕ × List ℕ) := decodeGroup [0x140400c070fc02018150, 0x1404008070fc03018230, 0x50100201c3f00c241, 0x1404008070fc03018240, 0x50100201c3f00c261, 0x1404008070fc03018260, 0x1404008070fc03018250, 0x500c0201c3f0102f1, 0x1403008070fc040182f0, 0x1403008070fc04018300, 0x1403008070fc04018320, 0x500c0201c3f010311]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_7 : ∀ m ∈ g57_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_7 all_nil (by decide +kernel)

def g57_8 : List (ℕ × List ℕ) := decodeGroup [0x1403008070fc04018310, 0x400c0201c3f014371, 0x1003008070fc05018370, 0x1003008070fc05018380, 0x1003008070fc050183a0, 0x400c0201c3f014391, 0x1003008070fc05018390, 0x5010030183f008171, 0x140400c060fc0201c170, 0x140400c060fc0201c180, 0x140400c060fc0201c1a0, 0x5010030183f008191]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_8 : ∀ m ∈ g57_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_8 all_nil (by decide +kernel)

def g57_9 : List (ℕ × List ℕ) := decodeGroup [0x140400c060fc0201c190, 0x5010020183f00c271, 0x1404008060fc0301c270, 0x1404008060fc0301c280, 0x1404008060fc0301c2a0, 0x5010020183f00c291, 0x1404008060fc0301c290, 0x1403008060fc0401c330, 0x1403008060fc0401c340, 0x1403008060fc0401c360, 0x1403008060fc0401c350, 0x1003008060fc0501c3b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_9 : ∀ m ∈ g57_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_9 all_nil (by decide +kernel)

def g57_10 : List (ℕ × List ℕ) := decodeGroup [0x1003008060fc0501c3c0, 0x1003008060fc0501c3e0, 0x1003008060fc0501c3d0, 0x140401c060fc03008010, 0x140401c060fc03008080, 0x140401c060fc03008090, 0x140401c060fc030080a0, 0x140301c060fc040080b0, 0x140301c060fc040080c0, 0x140301c060fc040080d0, 0x140301c060fc040080e0, 0x100301c060fc050080f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_10 : ∀ m ∈ g57_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_10 all_nil (by decide +kernel)

def g57_11 : List (ℕ × List ℕ) := decodeGroup [0x100301c060fc05008100, 0x100301c060fc05008110, 0x100301c060fc05008120, 0x140201c060fc0400c1b0, 0x140201c060fc0400c1c0, 0x140201c060fc0400c1d0, 0x140201c060fc0400c1e0, 0x100201c060fc0500c1f0, 0x100201c060fc0500c200, 0x100201c060fc0500c210, 0x100201c060fc0500c220, 0xc0201c060fc050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_11 : ∀ m ∈ g57_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_11 all_nil (by decide +kernel)

def g57_12 : List (ℕ × List ℕ) := decodeGroup [0xc0201c060fc050102c0, 0xc0201c060fc050102d0, 0xc0201c060fc050102e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_12 : ∀ m ∈ g57_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_12 all_nil (by decide +kernel)

def g57 : List (ℕ × List ℕ) := decodeGroup [0x501003008070183f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57 : ∀ m ∈ g57, Dead 8 m.1 m.2 :=
  dead_group (g57_1 ++ (g57_2 ++ (g57_3 ++ (g57_4 ++ (g57_5 ++ (g57_6 ++ (g57_7 ++ (g57_8 ++ (g57_9 ++ (g57_10 ++ (g57_11 ++ g57_12))))))))))) 6 8 g57 (all_append d57_1 (all_append d57_2 (all_append d57_3 (all_append d57_4 (all_append d57_5 (all_append d57_6 (all_append d57_7 (all_append d57_8 (all_append d57_9 (all_append d57_10 (all_append d57_11 d57_12))))))))))) (by decide +kernel)

def g58_1 : List (ℕ × List ℕ) := decodeGroup [0x140400c0201c062, 0x50100300807100061, 0x50100300807018061, 0x140400c0201c06100060, 0x50100300807018401, 0x140400c0201c06100400, 0x50100300807100421, 0x50100300807018421, 0x140400c0201c06100420, 0x50100300807018431, 0x140400c0201c06100430, 0x140400c02018072]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_1 : ∀ m ∈ g58_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_1 all_nil (by decide +kernel)

def g58_2 : List (ℕ × List ℕ) := decodeGroup [0x50100300806100071, 0x5010030080601c071, 0x140400c0201807100070, 0x5010030080601c401, 0x140400c0201807100400, 0x50100300806100411, 0x5010030080601c411, 0x140400c0201807100410, 0x5010030080601c431, 0x140400c0201807100430, 0x140400c0701aac2, 0x50100301c06102ac1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_2 : ∀ m ∈ g58_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_2 all_nil (by decide +kernel)

def g58_3 : List (ℕ × List ℕ) := decodeGroup [0x50100301c0600aac1, 0x140400c0701802102ac0, 0x50100301c06008fd1, 0x140400c0701802100fd0, 0x140400c0701aad2, 0x50100301c06102ad1, 0x50100301c0600aad1, 0x140400c0701802102ad0, 0x50100301c06009081, 0x140400c0701802101080, 0x50100201c0600eae1, 0x14040080701803102ae0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_3 : ∀ m ∈ g58_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_3 all_nil (by decide +kernel)

def g58_4 : List (ℕ × List ℕ) := decodeGroup [0x50100201c0600dad1, 0x14040080701803101ad0, 0x50100201c0600eaf1, 0x14040080701803102af0, 0x50100201c0600db81, 0x14040080701803101b80, 0x500c0201c06012b01, 0x14030080701804102b00, 0x500c0201c06012251, 0x14030080701804102250, 0x500c0201c06012b11, 0x14030080701804102b10]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_4 : ∀ m ∈ g58_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_4 all_nil (by decide +kernel)

def g58_5 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c06012301, 0x14030080701804102300, 0x400c0201c06016b21, 0x10030080701805102b20, 0x400c0201c060166d1, 0x100300807018051026d0, 0x400c0201c06016b31, 0x10030080701805102b30, 0x400c0201c06016781, 0x10030080701805102780, 0x140400c021003f2, 0x501003008400183f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_5 : ∀ m ∈ g58_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_5 all_nil (by decide +kernel)

def g58_6 : List (ℕ × List ℕ) := decodeGroup [0x5010030084001c3f1, 0x140400c02100070183f0, 0x140400c0210007018400, 0x50100300840018411, 0x140400c0210007018410, 0x5010030084001c421, 0x140400c0210007018420, 0x140400c0710002018130, 0x50100301c40008141, 0x140400c0710002018140, 0x50100301c40008161, 0x140400c0710002018160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_6 : ∀ m ∈ g58_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_6 all_nil (by decide +kernel)

def g58_7 : List (ℕ × List ℕ) := decodeGroup [0x140400c0710002018150, 0x50100201c4000c231, 0x14040080710003018230, 0x14040080710003018240, 0x14040080710003018260, 0x50100201c4000c251, 0x14040080710003018250, 0x140300807100040182f0, 0x14030080710004018300, 0x14030080710004018320, 0x14030080710004018310, 0x10030080710005018370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_7 : ∀ m ∈ g58_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_7 all_nil (by decide +kernel)

def g58_8 : List (ℕ × List ℕ) := decodeGroup [0x10030080710005018380, 0x100300807100050183a0, 0x10030080710005018390, 0x140400c061000201c170, 0x140400c061000201c180, 0x140400c061000201c1a0, 0x140400c061000201c190, 0x1404008061000301c270, 0x1404008061000301c280, 0x1404008061000301c2a0, 0x1404008061000301c290, 0x1403008061000401c330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_8 : ∀ m ∈ g58_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_8 all_nil (by decide +kernel)

def g58_9 : List (ℕ × List ℕ) := decodeGroup [0x1403008061000401c340, 0x1403008061000401c360, 0x1403008061000401c350, 0x1003008061000501c3b0, 0x1003008061000501c3c0, 0x1003008061000501c3e0, 0x1003008061000501c3d0, 0x140401c0610003008010, 0x140401c0610003008080, 0x140401c0610003008090, 0x140401c06100030080a0, 0x140301c06100040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_9 : ∀ m ∈ g58_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_9 all_nil (by decide +kernel)

def g58_10 : List (ℕ × List ℕ) := decodeGroup [0x140301c06100040080c0, 0x140301c06100040080d0, 0x140301c06100040080e0, 0x100301c06100050080f0, 0x100301c0610005008100, 0x100301c0610005008110, 0x100301c0610005008120, 0x140201c061000400c1b0, 0x140201c061000400c1c0, 0x140201c061000400c1d0, 0x140201c061000400c1e0, 0x100201c061000500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_10 : ∀ m ∈ g58_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_10 all_nil (by decide +kernel)

def g58_11 : List (ℕ × List ℕ) := decodeGroup [0x100201c061000500c200, 0x100201c061000500c210, 0x100201c061000500c220, 0xc0201c06100050102b0, 0xc0201c06100050102c0, 0xc0201c06100050102d0, 0xc0201c06100050102e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_11 : ∀ m ∈ g58_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_11 all_nil (by decide +kernel)

def g58 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018402]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58 : ∀ m ∈ g58, Dead 8 m.1 m.2 :=
  dead_group (g58_1 ++ (g58_2 ++ (g58_3 ++ (g58_4 ++ (g58_5 ++ (g58_6 ++ (g58_7 ++ (g58_8 ++ (g58_9 ++ (g58_10 ++ g58_11)))))))))) 6 8 g58 (all_append d58_1 (all_append d58_2 (all_append d58_3 (all_append d58_4 (all_append d58_5 (all_append d58_6 (all_append d58_7 (all_append d58_8 (all_append d58_9 (all_append d58_10 d58_11)))))))))) (by decide +kernel)

def g59_1 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018411, 0x140400c0201c06104410, 0x140400c0201c062, 0x50100300807104061, 0x50100300807018061, 0x140400c0201c06104060, 0x50100300807018431, 0x140400c0201c06104430, 0x501003008071043f1, 0x501003008070183f1, 0x140400c0201c061043f0, 0x5010030080601c431]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_1 : ∀ m ∈ g59_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_1 all_nil (by decide +kernel)

def g59_2 : List (ℕ × List ℕ) := decodeGroup [0x140400c0201807104430, 0x50100300806104401, 0x5010030080601c401, 0x140400c0201807104400, 0x5010030080601c411, 0x140400c0201807104410, 0x140400c02018072, 0x50100300806104071, 0x5010030080601c071, 0x140400c0201807104070, 0x50100301c06008f41, 0x140400c0701802104f40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_2 : ∀ m ∈ g59_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_2 all_nil (by decide +kernel)

def g59_3 : List (ℕ × List ℕ) := decodeGroup [0x50100301c0600ab41, 0x140400c0701802106b40, 0x50100301c06009121, 0x140400c0701802105120, 0x50100301c0600ab51, 0x140400c0701802106b50, 0x50100201c0600da41, 0x14040080701803105a40, 0x50100201c0600eb61, 0x14040080701803106b60, 0x50100201c0600dc21, 0x14040080701803105c20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_3 : ∀ m ∈ g59_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_3 all_nil (by decide +kernel)

def g59_4 : List (ℕ × List ℕ) := decodeGroup [0x50100201c0600eb71, 0x14040080701803106b70, 0x500c0201c060121c1, 0x140300807018041061c0, 0x500c0201c06012b81, 0x14030080701804106b80, 0x500c0201c060123a1, 0x140300807018041063a0, 0x500c0201c06012b91, 0x14030080701804106b90, 0x400c0201c06016641, 0x10030080701805106640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_4 : ∀ m ∈ g59_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_4 all_nil (by decide +kernel)

def g59_5 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c06016ba1, 0x10030080701805106ba0, 0x400c0201c06016821, 0x10030080701805106820, 0x400c0201c06016bb1, 0x10030080701805106bb0, 0x5010030084101c3f1, 0x140400c02104070183f0, 0x50100300841018401, 0x140400c0210407018400, 0x140400c0210407018410, 0x140400c02104422]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_5 : ∀ m ∈ g59_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_5 all_nil (by decide +kernel)

def g59_6 : List (ℕ × List ℕ) := decodeGroup [0x50100300841018421, 0x5010030084101c421, 0x140400c0210407018420, 0x140400c0710402018130, 0x50100301c41008141, 0x140400c0710402018140, 0x50100301c41008161, 0x140400c0710402018160, 0x140400c0710402018150, 0x50100201c4100c231, 0x14040080710403018230, 0x14040080710403018240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_6 : ∀ m ∈ g59_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_6 all_nil (by decide +kernel)

def g59_7 : List (ℕ × List ℕ) := decodeGroup [0x14040080710403018260, 0x50100201c4100c251, 0x14040080710403018250, 0x140300807104040182f0, 0x14030080710404018300, 0x14030080710404018320, 0x14030080710404018310, 0x10030080710405018370, 0x10030080710405018380, 0x100300807104050183a0, 0x10030080710405018390, 0x50100301841008171]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_7 : ∀ m ∈ g59_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_7 all_nil (by decide +kernel)

def g59_8 : List (ℕ × List ℕ) := decodeGroup [0x140400c061040201c170, 0x140400c061040201c180, 0x140400c061040201c1a0, 0x50100301841008191, 0x140400c061040201c190, 0x5010020184100c271, 0x1404008061040301c270, 0x1404008061040301c280, 0x1404008061040301c2a0, 0x5010020184100c291, 0x1404008061040301c290, 0x1403008061040401c330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_8 : ∀ m ∈ g59_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_8 all_nil (by decide +kernel)

def g59_9 : List (ℕ × List ℕ) := decodeGroup [0x1403008061040401c340, 0x1403008061040401c360, 0x1403008061040401c350, 0x1003008061040501c3b0, 0x1003008061040501c3c0, 0x1003008061040501c3e0, 0x1003008061040501c3d0, 0x140401c0610403008010, 0x140401c0610403008080, 0x140401c0610403008090, 0x140401c06104030080a0, 0x140301c06104040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_9 : ∀ m ∈ g59_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_9 all_nil (by decide +kernel)

def g59_10 : List (ℕ × List ℕ) := decodeGroup [0x140301c06104040080c0, 0x140301c06104040080d0, 0x140301c06104040080e0, 0x100301c06104050080f0, 0x100301c0610405008100, 0x100301c0610405008110, 0x100301c0610405008120, 0x140201c061040400c1b0, 0x140201c061040400c1c0, 0x140201c061040400c1d0, 0x140201c061040400c1e0, 0x100201c061040500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_10 : ∀ m ∈ g59_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_10 all_nil (by decide +kernel)

def g59_11 : List (ℕ × List ℕ) := decodeGroup [0x100201c061040500c200, 0x100201c061040500c210, 0x100201c061040500c220, 0xc0201c06104050102b0, 0xc0201c06104050102c0, 0xc0201c06104050102d0, 0xc0201c06104050102e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_11 : ∀ m ∈ g59_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_11 all_nil (by decide +kernel)

def g59 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018412]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59 : ∀ m ∈ g59, Dead 8 m.1 m.2 :=
  dead_group (g59_1 ++ (g59_2 ++ (g59_3 ++ (g59_4 ++ (g59_5 ++ (g59_6 ++ (g59_7 ++ (g59_8 ++ (g59_9 ++ (g59_10 ++ g59_11)))))))))) 6 8 g59 (all_append d59_1 (all_append d59_2 (all_append d59_3 (all_append d59_4 (all_append d59_5 (all_append d59_6 (all_append d59_7 (all_append d59_8 (all_append d59_9 (all_append d59_10 d59_11)))))))))) (by decide +kernel)

def g60_1 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018431, 0x140400c0201c06108430, 0x50100300807108401, 0x50100300807018401, 0x140400c0201c06108400, 0x50100300807018421, 0x140400c0201c06108420, 0x140400c0201c062, 0x50100300807108061, 0x50100300807018061, 0x140400c0201c06108060, 0x5010030080601c421]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_1 : ∀ m ∈ g60_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_1 all_nil (by decide +kernel)

def g60_2 : List (ℕ × List ℕ) := decodeGroup [0x140400c0201807108420, 0x140400c02018072, 0x50100300806108071, 0x5010030080601c071, 0x140400c0201807108070, 0x5010030080601c431, 0x140400c0201807108430, 0x501003008061083f1, 0x5010030080601c3f1, 0x140400c02018071083f0, 0x50100301c06009061, 0x140400c0701802109060]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_2 : ∀ m ∈ g60_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_2 all_nil (by decide +kernel)

def g60_3 : List (ℕ × List ℕ) := decodeGroup [0x50100301c0600abc1, 0x140400c070180210abc0, 0x50100301c06008ff1, 0x140400c0701802108ff0, 0x50100301c0600abd1, 0x140400c070180210abd0, 0x50100201c0600db61, 0x14040080701803109b60, 0x50100201c0600ebe1, 0x1404008070180310abe0, 0x50100201c0600daf1, 0x14040080701803109af0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_3 : ∀ m ∈ g60_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_3 all_nil (by decide +kernel)

def g60_4 : List (ℕ × List ℕ) := decodeGroup [0x50100201c0600ebf1, 0x1404008070180310abf0, 0x500c0201c060122e1, 0x1403008070180410a2e0, 0x500c0201c06012c01, 0x1403008070180410ac00, 0x500c0201c06012271, 0x1403008070180410a270, 0x500c0201c06012c11, 0x1403008070180410ac10, 0x400c0201c06016761, 0x1003008070180510a760]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_4 : ∀ m ∈ g60_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_4 all_nil (by decide +kernel)

def g60_5 : List (ℕ × List ℕ) := decodeGroup [0x400c0201c06016c21, 0x1003008070180510ac20, 0x400c0201c060166f1, 0x1003008070180510a6f0, 0x400c0201c06016c31, 0x1003008070180510ac30, 0x501003008420183f1, 0x140400c02108070183f0, 0x5010030084201c401, 0x140400c0210807018400, 0x140400c02108412, 0x50100300842018411]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_5 : ∀ m ∈ g60_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_5 all_nil (by decide +kernel)

def g60_6 : List (ℕ × List ℕ) := decodeGroup [0x5010030084201c411, 0x140400c0210807018410, 0x140400c0210807018420, 0x50100301c42008131, 0x140400c0710802018130, 0x140400c0710802018140, 0x140400c0710802018160, 0x50100301c42008151, 0x140400c0710802018150, 0x14040080710803018230, 0x50100201c4200c241, 0x14040080710803018240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_6 : ∀ m ∈ g60_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_6 all_nil (by decide +kernel)

def g60_7 : List (ℕ × List ℕ) := decodeGroup [0x50100201c4200c261, 0x14040080710803018260, 0x14040080710803018250, 0x500c0201c420102f1, 0x140300807108040182f0, 0x14030080710804018300, 0x14030080710804018320, 0x500c0201c42010311, 0x14030080710804018310, 0x400c0201c42014371, 0x10030080710805018370, 0x10030080710805018380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_7 : ∀ m ∈ g60_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_7 all_nil (by decide +kernel)

def g60_8 : List (ℕ × List ℕ) := decodeGroup [0x100300807108050183a0, 0x400c0201c42014391, 0x10030080710805018390, 0x140400c061080201c170, 0x140400c061080201c180, 0x140400c061080201c1a0, 0x140400c061080201c190, 0x1404008061080301c270, 0x1404008061080301c280, 0x1404008061080301c2a0, 0x1404008061080301c290, 0x1403008061080401c330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_8 : ∀ m ∈ g60_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_8 all_nil (by decide +kernel)

def g60_9 : List (ℕ × List ℕ) := decodeGroup [0x1403008061080401c340, 0x1403008061080401c360, 0x1403008061080401c350, 0x1003008061080501c3b0, 0x1003008061080501c3c0, 0x1003008061080501c3e0, 0x1003008061080501c3d0, 0x140401c0610803008010, 0x140401c0610803008080, 0x140401c0610803008090, 0x140401c06108030080a0, 0x140301c06108040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_9 : ∀ m ∈ g60_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_9 all_nil (by decide +kernel)

def g60_10 : List (ℕ × List ℕ) := decodeGroup [0x140301c06108040080c0, 0x140301c06108040080d0, 0x140301c06108040080e0, 0x100301c06108050080f0, 0x100301c0610805008100, 0x100301c0610805008110, 0x100301c0610805008120, 0x140201c061080400c1b0, 0x140201c061080400c1c0, 0x140201c061080400c1d0, 0x140201c061080400c1e0, 0x100201c061080500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_10 : ∀ m ∈ g60_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_10 all_nil (by decide +kernel)

def g60_11 : List (ℕ × List ℕ) := decodeGroup [0x100201c061080500c200, 0x100201c061080500c210, 0x100201c061080500c220, 0xc0201c06108050102b0, 0xc0201c06108050102c0, 0xc0201c06108050102d0, 0xc0201c06108050102e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_11 : ∀ m ∈ g60_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_11 all_nil (by decide +kernel)

def g60 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018422]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60 : ∀ m ∈ g60, Dead 8 m.1 m.2 :=
  dead_group (g60_1 ++ (g60_2 ++ (g60_3 ++ (g60_4 ++ (g60_5 ++ (g60_6 ++ (g60_7 ++ (g60_8 ++ (g60_9 ++ (g60_10 ++ g60_11)))))))))) 6 8 g60 (all_append d60_1 (all_append d60_2 (all_append d60_3 (all_append d60_4 (all_append d60_5 (all_append d60_6 (all_append d60_7 (all_append d60_8 (all_append d60_9 (all_append d60_10 d60_11)))))))))) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rejectN : searchZ 9 rowsN = false :=
  search_of_run (g1 ++ (g2 ++ (g3 ++ (g4 ++ (g5 ++ (g6 ++ (g7 ++ (g8 ++ (g9 ++ (g10 ++ (g11 ++ (g12 ++ (g13 ++ (g14 ++ (g15 ++ (g16 ++ (g17 ++ (g18 ++ (g19 ++ (g20 ++ (g21 ++ (g22 ++ (g23 ++ (g24 ++ (g25 ++ (g26 ++ (g27 ++ (g28 ++ (g29 ++ (g30 ++ (g31 ++ (g32 ++ (g33 ++ (g34 ++ (g35 ++ (g36 ++ (g37 ++ (g38 ++ (g39 ++ (g40 ++ (g41 ++ (g42 ++ (g43 ++ (g44 ++ (g45 ++ (g46 ++ (g47 ++ (g48 ++ (g49 ++ (g50 ++ (g51 ++ (g52 ++ (g53 ++ (g54 ++ (g55 ++ (g56 ++ (g57 ++ (g58 ++ (g59 ++ g60))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 7 9 rowsN (all_append d1 (all_append d2 (all_append d3 (all_append d4 (all_append d5 (all_append d6 (all_append d7 (all_append d8 (all_append d9 (all_append d10 (all_append d11 (all_append d12 (all_append d13 (all_append d14 (all_append d15 (all_append d16 (all_append d17 (all_append d18 (all_append d19 (all_append d20 (all_append d21 (all_append d22 (all_append d23 (all_append d24 (all_append d25 (all_append d26 (all_append d27 (all_append d28 (all_append d29 (all_append d30 (all_append d31 (all_append d32 (all_append d33 (all_append d34 (all_append d35 (all_append d36 (all_append d37 (all_append d38 (all_append d39 (all_append d40 (all_append d41 (all_append d42 (all_append d43 (all_append d44 (all_append d45 (all_append d46 (all_append d47 (all_append d48 (all_append d49 (all_append d50 (all_append d51 (all_append d52 (all_append d53 (all_append d54 (all_append d55 (all_append d56 (all_append d57 (all_append d58 (all_append d59 d60))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

theorem reject : search 9 rows = false :=
  search_of_fast 9 rows (by rw [rows_nat]; exact rejectN)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

def Below (w v : List Bool) : Prop :=
  w.length = v.length ∧ ∀ i, w.getD i false = true → v.getD i false = true

def plain (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

theorem below_snoc {w v : List Bool} (h : Below w v) {c e : Bool} (hc : c = true → e = true) :
    Below (w ++ [c]) (v ++ [e]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rcases Nat.lt_trichotomy i w.length with lt | eq | gt
  · rw [List.getD_append _ _ _ _ lt] at hi
    rw [List.getD_append _ _ _ _ (h.1 ▸ lt)]
    exact h.2 i hi
  · subst eq
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)] at hi
    rw [h.1, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getD_cons_zero] at hi ⊢
    exact hc hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem below_step {w v : List Bool} (h : Below w v) (g : Gate) (hg : plain g) :
    Below (step w g) (step v g) := by
  apply below_snoc h
  rcases hg with e | e
  · rw [e]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro all x ⟨j, hj, rfl⟩
    exact h.2 j (all _ ⟨j, hj, rfl⟩)
  · rw [e]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
    exact ⟨_, ⟨j, hj, rfl⟩, h.2 j hx⟩

theorem below_fold (gs : List Gate) (hg : ∀ g ∈ gs, plain g) :
    ∀ {w v : List Bool}, Below w v → Below (gs.foldl step w) (gs.foldl step v) := by
  induction gs with
  | nil => intro w v h; exact h
  | cons g gs ih =>
    intro w v h
    exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)) (below_step h g (hg g List.mem_cons_self))

theorem below_inputs {n : ℕ} (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases h : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, dite_true, Option.getD_some] at hi ⊢
    exact hxy _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem eval_fold (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (gs.foldl step x).getD o false := rfl

theorem no_not {n : ℕ} (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, plain g)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨gs, o⟩ (List.ofFn x) = true) : Circuit.eval ⟨gs, o⟩ (List.ofFn y) = true := by
  rw [eval_fold] at hx ⊢
  exact (below_fold gs hg (below_inputs x y hxy)).2 o hx

def reads (g : Gate) (w : List Bool) : Bool := (g.inputs.map fun i => w.getD i false).headD false

theorem reads_below (g : Gate) {w v : List Bool} (h : Below w v) (hr : reads g w = true) :
    reads g v = true := by
  unfold reads at hr ⊢
  cases hi : g.inputs with
  | nil => rw [hi] at hr; simp at hr
  | cons a rest =>
    rw [hi] at hr
    simp only [List.map_cons, List.headD_cons] at hr ⊢
    exact h.2 a hr

theorem one_drop {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x) = true)
    (hy : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn y) = false) :
    reads g (pre.foldl step (List.ofFn x)) = false ∧ reads g (pre.foldl step (List.ofFn y)) = true := by
  have early := below_fold pre hpre (below_inputs x y hxy)
  rw [eval_fold, List.foldl_append, List.foldl_cons] at hx hy
  have shape (w : List Bool) : step w g = w ++ [!reads g w] := by
    simp only [step, hg, GateOp.eval, reads]
  rw [shape] at hx hy
  cases rx : reads g (pre.foldl step (List.ofFn x)) <;>
    cases ry : reads g (pre.foldl step (List.ofFn y))
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !false) (e := !false) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)
  · exact ⟨rfl, rfl⟩
  · rw [reads_below g early rx] at ry
    exact absurd ry (by simp)
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !true) (e := !true) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)

theorem two_drops {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x1 x2 x3 x4 : Fin n → Bool)
    (h12 : ∀ j, x1 j = true → x2 j = true) (h23 : ∀ j, x2 j = true → x3 j = true)
    (h34 : ∀ j, x3 j = true → x4 j = true)
    (e1 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x1) = true)
    (e2 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x2) = false)
    (e3 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x3) = true)
    (e4 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x4) = false) : False := by
  have a := (one_drop pre post g o hg hpre hpost x1 x2 h12 e1 e2).2
  have b := (one_drop pre post g o hg hpre hpost x3 x4 h34 e3 e4).1
  rw [reads_below g (below_fold pre hpre (below_inputs x2 x3 h23)) a] at b
  exact absurd b (by simp)

theorem split_not (gs : List Gate) (hl : ∀ g ∈ gs, legal g) :
    (∀ g ∈ gs, plain g) ∨
    (binaryCost gs + 1 ≤ gs.length ∧ ∃ pre g post, gs = pre ++ g :: post ∧ g.op = GateOp.not ∧
      (∀ t ∈ pre, plain t) ∧ (∀ t ∈ post, plain t)) ∨
    binaryCost gs + 2 ≤ gs.length := by
  induction gs with
  | nil => exact .inl (by simp)
  | cons a t ih =>
    have cap : binaryCost t ≤ t.length := List.length_filter_le _ _
    rcases (hl a List.mem_cons_self).1 with op | op | op
    all_goals have ih := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inl op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inl op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inr op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inr op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inr (.inl ⟨by rw [cost, List.length_cons]; omega, [], a, t, rfl, op, by simp, h0⟩)
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))

def p1 : Fin 6 → Bool := fun j => Nat.testBit 9 j.val
theorem v1 : target p1 = true := by decide +kernel
def p2 : Fin 6 → Bool := fun j => Nat.testBit 13 j.val
theorem v2 : target p2 = false := by decide +kernel
def p3 : Fin 6 → Bool := fun j => Nat.testBit 31 j.val
theorem v3 : target p3 = true := by decide +kernel
def p4 : Fin 6 → Bool := fun j => Nat.testBit 63 j.val
theorem v4 : target p4 = false := by decide +kernel
theorem le12 : ∀ j, p1 j = true → p2 j = true := by decide
theorem le23 : ∀ j, p2 j = true → p3 j = true := by decide
theorem le34 : ∀ j, p3 j = true → p4 j = true := by decide

set_option maxHeartbeats 0 in
theorem lower (s : ℕ) : HasCircuitSize 6 target s → 12 ≤ s := by
  rintro ⟨⟨gs,o⟩, fits, size, computes⟩
  have low := bound_from_search rows rfl (by decide) reject sample_ok gs o fits computes
  have e1 := (computes p1).trans v1
  have e2 := (computes p2).trans v2
  have e3 := (computes p3).trans v3
  have e4 := (computes p4).trans v4
  change gs.length ≤ s at size
  rcases split_not gs fits with h0 | ⟨_, pre, g, post, eq, hg, hpre, hpost⟩ | h2
  · have e := no_not gs o h0 p1 p2 le12 e1
    exact (Bool.false_ne_true (e2.symm.trans e)).elim
  · exact (two_drops pre post g o hg hpre hpost p1 p2 p3 p4 le12 le23 le34
      (by simpa [eq] using e1) (by simpa [eq] using e2)
      (by simpa [eq] using e3) (by simpa [eq] using e4)).elim
  · omega

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [14, 5]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 13]⟩], 17⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.V_meta_129192__k12

theorem PEqualNP.Outside.V_meta_129192__k12 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (219628877600575436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (219628877600575436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129192__k12.upper, PEqualNP.Outside.V_meta_129192__k12.lower⟩
