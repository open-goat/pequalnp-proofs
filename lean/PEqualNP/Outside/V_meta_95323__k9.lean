import PEqualNP.Defs

-- Lower bound by the live-set separation search of PrinsYin's public proof V_meta_93855__k8 (PR 91440): the generic lemmas are reused from it (Apache-2.0 repository);
-- the sample words `ins`, the bound and the witness are this row's own.

namespace PEqualNP.Outside.V_meta_95323__k9

open PEqualNP.CircuitLowerBounds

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

abbrev W := BitVec 128

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 64 := ((x >>> 64) ^^^ x).setWidth 64
def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)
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

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 64+i.val < 128 := by omega
  have hi' : i.val < 128 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem goal_differs {t : W} (ht : t = goal ∨ t = ~~~goal) : ∀ i, differs i t := by
  rcases ht with rfl | rfl <;> unfold differs <;> decide +kernel

theorem cuts_spec (ws : List W) (i : Fin 64) :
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
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs hg _) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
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

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_mono {av av' : Finset W} (sub : av ⊆ av') {x : W} (h : holds av x) :
    holds av' x :=
  h.imp_right (Or.imp_right fun ⟨a,ha,e⟩ => ⟨a,sub ha,e⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem and_ones (x : W) : x &&& ~~~0 = x :=
  (congrArg (x &&& ·) (BitVec.not_zero (n := 128))).trans BitVec.and_allOnes

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · rw [BitVec.and_comm, and_ones]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · rw [and_ones]; exact .inl oldx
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

private def bit (k : Fin 128) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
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

theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 128) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#128)[k.val] = false; simp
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
    and_ones]

  · exact .inl (.inr (.inl rfl))
  · exact .inl (.inl rfl)
  · exact .inr (.inl rfl)
  · exact .inl (available_read hw _)
  · exact .inl (available_read hw _)
  · exact holds_not (available_read hw _)
  · exact and_reach (available_read hw _) (available_read hw _)
  · exact or_reach (available_read hw _) (available_read hw _)
  · exact holds_not (available_read hw _)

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
    · exact False.elim ((by decide +kernel : goal ≠ 0) zero)
    · exact False.elim ((by decide +kernel : goal ≠ ~~~0) ones)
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
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_mono (Finset.subset_insert _ _) (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def ins : List W := [
  0xd0542d0542d0542dd8d7ed8d7ed8d7ed,
  0xb0683b0683b0683bbf683bf683bf683b,
  0xe0200e0200e0200e8721e8721e8721e,
  0x28834288342883423d8b43d8b43d8b43,
  0xca8f8ca8f8ca8f8ccb8facb8facb8fac,
  0xcf3f0cf3f0cf3f00ef7f0ef7f0ef7f0,
  0xfc000fc000fc000cfc00cfc00cfc00]

def pickBits : ℕ → List W → List W
  | _, [] => []
  | m, a :: rest => if m % 2 = 1 then a :: pickBits (m / 2) rest else pickBits (m / 2) rest

def gfun (n : ℕ) (ws : List W) : Bool :=
  decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem any_false_of_all {α β : Type} (l : List α) (f : α → β) (g : β → Bool)
    (h : ∀ x ∈ l, g (f x) = false) : (l.map f).any g = false := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.any_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem any_false_idx {α : Type} (f : α → Bool) (d : α) :
    ∀ (l : List α), (∀ j, j < l.length → f (l.getD j d) = false) → l.any f = false
  | [], _ => rfl
  | a :: t, h => by
    have h0 : f a = false := by simpa using h 0 (by simp)
    have ht : t.any f = false := any_false_idx f d t (fun j hj => by simpa using h (j + 1) (by simpa using hj))
    simp only [List.any_cons]
    rw [h0, ht]
    rfl

theorem optimized_succ (k extra : ℕ) (ws : List W) :
    optimized (k + 1) extra ws = ((ws == [goal] || ws == [~~~goal]) ||
      (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)) := rfl

def dummyTriple : W × W × List W := (0, 0, [])

def topOf (E K : ℕ) (ws : List W) (j : ℕ) : Bool :=
  match (pairs ws).getD j dummyTriple with
  | (a, b, r) => dispatch E (optimized K) a b r

theorem sublists_eq : ins.sublists = (List.range 128).map (fun m => pickBits m ins) := by decide +kernel

theorem part_0 : gfun 7 (pickBits 0 ins) = false := by decide +kernel

theorem part_1 : gfun 7 (pickBits 1 ins) = false := by decide +kernel

theorem part_2 : gfun 7 (pickBits 2 ins) = false := by decide +kernel

theorem part_3 : gfun 7 (pickBits 3 ins) = false := by decide +kernel

theorem part_4 : gfun 7 (pickBits 4 ins) = false := by decide +kernel

theorem part_5 : gfun 7 (pickBits 5 ins) = false := by decide +kernel

theorem part_6 : gfun 7 (pickBits 6 ins) = false := by decide +kernel

theorem part_7 : gfun 7 (pickBits 7 ins) = false := by decide +kernel

theorem part_8 : gfun 7 (pickBits 8 ins) = false := by decide +kernel

theorem part_9 : gfun 7 (pickBits 9 ins) = false := by decide +kernel

theorem part_10 : gfun 7 (pickBits 10 ins) = false := by decide +kernel

theorem part_11 : gfun 7 (pickBits 11 ins) = false := by decide +kernel

theorem part_12 : gfun 7 (pickBits 12 ins) = false := by decide +kernel

theorem part_13 : gfun 7 (pickBits 13 ins) = false := by decide +kernel

theorem part_14 : gfun 7 (pickBits 14 ins) = false := by decide +kernel

theorem part_15 : gfun 7 (pickBits 15 ins) = false := by decide +kernel

theorem part_16 : gfun 7 (pickBits 16 ins) = false := by decide +kernel

theorem part_17 : gfun 7 (pickBits 17 ins) = false := by decide +kernel

theorem part_18 : gfun 7 (pickBits 18 ins) = false := by decide +kernel

theorem part_19 : gfun 7 (pickBits 19 ins) = false := by decide +kernel

theorem part_20 : gfun 7 (pickBits 20 ins) = false := by decide +kernel

theorem part_21 : gfun 7 (pickBits 21 ins) = false := by decide +kernel

theorem part_22 : gfun 7 (pickBits 22 ins) = false := by decide +kernel

theorem part_23 : gfun 7 (pickBits 23 ins) = false := by decide +kernel

theorem part_24 : gfun 7 (pickBits 24 ins) = false := by decide +kernel

theorem part_25 : gfun 7 (pickBits 25 ins) = false := by decide +kernel

theorem part_26 : gfun 7 (pickBits 26 ins) = false := by decide +kernel

theorem part_27 : gfun 7 (pickBits 27 ins) = false := by decide +kernel

theorem part_28 : gfun 7 (pickBits 28 ins) = false := by decide +kernel

theorem part_29 : gfun 7 (pickBits 29 ins) = false := by decide +kernel

theorem part_30 : gfun 7 (pickBits 30 ins) = false := by decide +kernel

theorem part_31 : gfun 7 (pickBits 31 ins) = false := by decide +kernel

theorem part_32 : gfun 7 (pickBits 32 ins) = false := by decide +kernel

theorem part_33 : gfun 7 (pickBits 33 ins) = false := by decide +kernel

theorem part_34 : gfun 7 (pickBits 34 ins) = false := by decide +kernel

theorem part_35 : gfun 7 (pickBits 35 ins) = false := by decide +kernel

theorem part_36 : gfun 7 (pickBits 36 ins) = false := by decide +kernel

theorem part_37 : gfun 7 (pickBits 37 ins) = false := by decide +kernel

theorem part_38 : gfun 7 (pickBits 38 ins) = false := by decide +kernel

theorem part_39 : gfun 7 (pickBits 39 ins) = false := by decide +kernel

theorem part_40 : gfun 7 (pickBits 40 ins) = false := by decide +kernel

theorem part_41 : gfun 7 (pickBits 41 ins) = false := by decide +kernel

theorem part_42 : gfun 7 (pickBits 42 ins) = false := by decide +kernel

theorem part_43 : gfun 7 (pickBits 43 ins) = false := by decide +kernel

theorem part_44 : gfun 7 (pickBits 44 ins) = false := by decide +kernel

theorem part_45 : gfun 7 (pickBits 45 ins) = false := by decide +kernel

theorem part_46 : gfun 7 (pickBits 46 ins) = false := by decide +kernel

theorem part_47 : gfun 7 (pickBits 47 ins) = false := by decide +kernel

theorem part_48 : gfun 7 (pickBits 48 ins) = false := by decide +kernel

theorem part_49 : gfun 7 (pickBits 49 ins) = false := by decide +kernel

theorem part_50 : gfun 7 (pickBits 50 ins) = false := by decide +kernel

theorem part_51 : gfun 7 (pickBits 51 ins) = false := by decide +kernel

theorem part_52 : gfun 7 (pickBits 52 ins) = false := by decide +kernel

theorem part_53 : gfun 7 (pickBits 53 ins) = false := by decide +kernel

theorem part_54 : gfun 7 (pickBits 54 ins) = false := by decide +kernel

theorem part_55 : gfun 7 (pickBits 55 ins) = false := by decide +kernel

theorem part_56 : gfun 7 (pickBits 56 ins) = false := by decide +kernel

theorem part_57 : gfun 7 (pickBits 57 ins) = false := by decide +kernel

theorem part_58 : gfun 7 (pickBits 58 ins) = false := by decide +kernel

theorem part_59 : gfun 7 (pickBits 59 ins) = false := by decide +kernel

theorem part_60 : gfun 7 (pickBits 60 ins) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_61_0 : topOf 3 6 (pickBits 61 ins) 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_61_1 : topOf 3 6 (pickBits 61 ins) 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_61_2 : topOf 3 6 (pickBits 61 ins) 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_61_3 : topOf 3 6 (pickBits 61 ins) 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_61_4 : topOf 3 6 (pickBits 61 ins) 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_61_5 : topOf 3 6 (pickBits 61 ins) 5 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_61_6 : topOf 3 6 (pickBits 61 ins) 6 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_61_7 : topOf 3 6 (pickBits 61 ins) 7 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_61_8 : topOf 3 6 (pickBits 61 ins) 8 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_61_9 : topOf 3 6 (pickBits 61 ins) 9 = false := by decide +kernel

theorem part_61 : gfun 7 (pickBits 61 ins) = false := by
  have hlen : (pickBits 61 ins).length = 5 := by decide +kernel
  have hgoal : (((pickBits 61 ins) == [goal]) || ((pickBits 61 ins) == [~~~goal])) = false := by decide +kernel
  have hnp : (pairs (pickBits 61 ins)).length = 10 := by decide +kernel
  have hany : ((pairs (pickBits 61 ins)).any (fun (a, b, r) => dispatch 3 (optimized 6) a b r)) = false := by
    refine any_false_idx _ dummyTriple _ ?_
    intro j hj
    rw [hnp] at hj
    interval_cases j
    exacts [top_61_0, top_61_1, top_61_2, top_61_3, top_61_4, top_61_5, top_61_6, top_61_7, top_61_8, top_61_9]
  have hE : 7 + 1 - (pickBits 61 ins).length = 3 := by rw [hlen]
  have hopt : optimized 7 3 (pickBits 61 ins) = false := by
    have e := optimized_succ 6 3 (pickBits 61 ins)
    rw [hgoal, Bool.false_or, hany] at e
    exact e
  unfold gfun
  rw [hE, hopt]
  simp

theorem part_62 : gfun 7 (pickBits 62 ins) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_0 : topOf 2 6 (pickBits 63 ins) 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_1 : topOf 2 6 (pickBits 63 ins) 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_2 : topOf 2 6 (pickBits 63 ins) 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_3 : topOf 2 6 (pickBits 63 ins) 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_4 : topOf 2 6 (pickBits 63 ins) 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_5 : topOf 2 6 (pickBits 63 ins) 5 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_6 : topOf 2 6 (pickBits 63 ins) 6 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_7 : topOf 2 6 (pickBits 63 ins) 7 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_8 : topOf 2 6 (pickBits 63 ins) 8 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_9 : topOf 2 6 (pickBits 63 ins) 9 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_10 : topOf 2 6 (pickBits 63 ins) 10 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_11 : topOf 2 6 (pickBits 63 ins) 11 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_12 : topOf 2 6 (pickBits 63 ins) 12 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_13 : topOf 2 6 (pickBits 63 ins) 13 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_63_14 : topOf 2 6 (pickBits 63 ins) 14 = false := by decide +kernel

theorem part_63 : gfun 7 (pickBits 63 ins) = false := by
  have hlen : (pickBits 63 ins).length = 6 := by decide +kernel
  have hgoal : (((pickBits 63 ins) == [goal]) || ((pickBits 63 ins) == [~~~goal])) = false := by decide +kernel
  have hnp : (pairs (pickBits 63 ins)).length = 15 := by decide +kernel
  have hany : ((pairs (pickBits 63 ins)).any (fun (a, b, r) => dispatch 2 (optimized 6) a b r)) = false := by
    refine any_false_idx _ dummyTriple _ ?_
    intro j hj
    rw [hnp] at hj
    interval_cases j
    exacts [top_63_0, top_63_1, top_63_2, top_63_3, top_63_4, top_63_5, top_63_6, top_63_7, top_63_8, top_63_9, top_63_10, top_63_11, top_63_12, top_63_13, top_63_14]
  have hE : 7 + 1 - (pickBits 63 ins).length = 2 := by rw [hlen]
  have hopt : optimized 7 2 (pickBits 63 ins) = false := by
    have e := optimized_succ 6 2 (pickBits 63 ins)
    rw [hgoal, Bool.false_or, hany] at e
    exact e
  unfold gfun
  rw [hE, hopt]
  simp

theorem part_64 : gfun 7 (pickBits 64 ins) = false := by decide +kernel

theorem part_65 : gfun 7 (pickBits 65 ins) = false := by decide +kernel

theorem part_66 : gfun 7 (pickBits 66 ins) = false := by decide +kernel

theorem part_67 : gfun 7 (pickBits 67 ins) = false := by decide +kernel

theorem part_68 : gfun 7 (pickBits 68 ins) = false := by decide +kernel

theorem part_69 : gfun 7 (pickBits 69 ins) = false := by decide +kernel

theorem part_70 : gfun 7 (pickBits 70 ins) = false := by decide +kernel

theorem part_71 : gfun 7 (pickBits 71 ins) = false := by decide +kernel

theorem part_72 : gfun 7 (pickBits 72 ins) = false := by decide +kernel

theorem part_73 : gfun 7 (pickBits 73 ins) = false := by decide +kernel

theorem part_74 : gfun 7 (pickBits 74 ins) = false := by decide +kernel

theorem part_75 : gfun 7 (pickBits 75 ins) = false := by decide +kernel

theorem part_76 : gfun 7 (pickBits 76 ins) = false := by decide +kernel

theorem part_77 : gfun 7 (pickBits 77 ins) = false := by decide +kernel

theorem part_78 : gfun 7 (pickBits 78 ins) = false := by decide +kernel

theorem part_79 : gfun 7 (pickBits 79 ins) = false := by decide +kernel

theorem part_80 : gfun 7 (pickBits 80 ins) = false := by decide +kernel

theorem part_81 : gfun 7 (pickBits 81 ins) = false := by decide +kernel

theorem part_82 : gfun 7 (pickBits 82 ins) = false := by decide +kernel

theorem part_83 : gfun 7 (pickBits 83 ins) = false := by decide +kernel

theorem part_84 : gfun 7 (pickBits 84 ins) = false := by decide +kernel

theorem part_85 : gfun 7 (pickBits 85 ins) = false := by decide +kernel

theorem part_86 : gfun 7 (pickBits 86 ins) = false := by decide +kernel

theorem part_87 : gfun 7 (pickBits 87 ins) = false := by decide +kernel

theorem part_88 : gfun 7 (pickBits 88 ins) = false := by decide +kernel

theorem part_89 : gfun 7 (pickBits 89 ins) = false := by decide +kernel

theorem part_90 : gfun 7 (pickBits 90 ins) = false := by decide +kernel

theorem part_91 : gfun 7 (pickBits 91 ins) = false := by decide +kernel

theorem part_92 : gfun 7 (pickBits 92 ins) = false := by decide +kernel

theorem part_93 : gfun 7 (pickBits 93 ins) = false := by decide +kernel

theorem part_94 : gfun 7 (pickBits 94 ins) = false := by decide +kernel

theorem part_95 : gfun 7 (pickBits 95 ins) = false := by decide +kernel

theorem part_96 : gfun 7 (pickBits 96 ins) = false := by decide +kernel

theorem part_97 : gfun 7 (pickBits 97 ins) = false := by decide +kernel

theorem part_98 : gfun 7 (pickBits 98 ins) = false := by decide +kernel

theorem part_99 : gfun 7 (pickBits 99 ins) = false := by decide +kernel

theorem part_100 : gfun 7 (pickBits 100 ins) = false := by decide +kernel

theorem part_101 : gfun 7 (pickBits 101 ins) = false := by decide +kernel

theorem part_102 : gfun 7 (pickBits 102 ins) = false := by decide +kernel

theorem part_103 : gfun 7 (pickBits 103 ins) = false := by decide +kernel

theorem part_104 : gfun 7 (pickBits 104 ins) = false := by decide +kernel

theorem part_105 : gfun 7 (pickBits 105 ins) = false := by decide +kernel

theorem part_106 : gfun 7 (pickBits 106 ins) = false := by decide +kernel

theorem part_107 : gfun 7 (pickBits 107 ins) = false := by decide +kernel

theorem part_108 : gfun 7 (pickBits 108 ins) = false := by decide +kernel

theorem part_109 : gfun 7 (pickBits 109 ins) = false := by decide +kernel

theorem part_110 : gfun 7 (pickBits 110 ins) = false := by decide +kernel

theorem part_111 : gfun 7 (pickBits 111 ins) = false := by decide +kernel

theorem part_112 : gfun 7 (pickBits 112 ins) = false := by decide +kernel

theorem part_113 : gfun 7 (pickBits 113 ins) = false := by decide +kernel

theorem part_114 : gfun 7 (pickBits 114 ins) = false := by decide +kernel

theorem part_115 : gfun 7 (pickBits 115 ins) = false := by decide +kernel

theorem part_116 : gfun 7 (pickBits 116 ins) = false := by decide +kernel

theorem part_117 : gfun 7 (pickBits 117 ins) = false := by decide +kernel

theorem part_118 : gfun 7 (pickBits 118 ins) = false := by decide +kernel

theorem part_119 : gfun 7 (pickBits 119 ins) = false := by decide +kernel

theorem part_120 : gfun 7 (pickBits 120 ins) = false := by decide +kernel

theorem part_121 : gfun 7 (pickBits 121 ins) = false := by decide +kernel

theorem part_122 : gfun 7 (pickBits 122 ins) = false := by decide +kernel

theorem part_123 : gfun 7 (pickBits 123 ins) = false := by decide +kernel

theorem part_124 : gfun 7 (pickBits 124 ins) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_0 : topOf 2 6 (pickBits 125 ins) 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_1 : topOf 2 6 (pickBits 125 ins) 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_2 : topOf 2 6 (pickBits 125 ins) 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_3 : topOf 2 6 (pickBits 125 ins) 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_4 : topOf 2 6 (pickBits 125 ins) 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_5 : topOf 2 6 (pickBits 125 ins) 5 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_6 : topOf 2 6 (pickBits 125 ins) 6 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_7 : topOf 2 6 (pickBits 125 ins) 7 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_8 : topOf 2 6 (pickBits 125 ins) 8 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_9 : topOf 2 6 (pickBits 125 ins) 9 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_10 : topOf 2 6 (pickBits 125 ins) 10 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_11 : topOf 2 6 (pickBits 125 ins) 11 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_12 : topOf 2 6 (pickBits 125 ins) 12 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_13 : topOf 2 6 (pickBits 125 ins) 13 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_125_14 : topOf 2 6 (pickBits 125 ins) 14 = false := by decide +kernel

theorem part_125 : gfun 7 (pickBits 125 ins) = false := by
  have hlen : (pickBits 125 ins).length = 6 := by decide +kernel
  have hgoal : (((pickBits 125 ins) == [goal]) || ((pickBits 125 ins) == [~~~goal])) = false := by decide +kernel
  have hnp : (pairs (pickBits 125 ins)).length = 15 := by decide +kernel
  have hany : ((pairs (pickBits 125 ins)).any (fun (a, b, r) => dispatch 2 (optimized 6) a b r)) = false := by
    refine any_false_idx _ dummyTriple _ ?_
    intro j hj
    rw [hnp] at hj
    interval_cases j
    exacts [top_125_0, top_125_1, top_125_2, top_125_3, top_125_4, top_125_5, top_125_6, top_125_7, top_125_8, top_125_9, top_125_10, top_125_11, top_125_12, top_125_13, top_125_14]
  have hE : 7 + 1 - (pickBits 125 ins).length = 2 := by rw [hlen]
  have hopt : optimized 7 2 (pickBits 125 ins) = false := by
    have e := optimized_succ 6 2 (pickBits 125 ins)
    rw [hgoal, Bool.false_or, hany] at e
    exact e
  unfold gfun
  rw [hE, hopt]
  simp

theorem part_126 : gfun 7 (pickBits 126 ins) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_0 : topOf 1 6 (pickBits 127 ins) 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_1 : topOf 1 6 (pickBits 127 ins) 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_2 : topOf 1 6 (pickBits 127 ins) 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_3 : topOf 1 6 (pickBits 127 ins) 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_4 : topOf 1 6 (pickBits 127 ins) 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_5 : topOf 1 6 (pickBits 127 ins) 5 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_6 : topOf 1 6 (pickBits 127 ins) 6 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_7 : topOf 1 6 (pickBits 127 ins) 7 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_8 : topOf 1 6 (pickBits 127 ins) 8 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_9 : topOf 1 6 (pickBits 127 ins) 9 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_10 : topOf 1 6 (pickBits 127 ins) 10 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_11 : topOf 1 6 (pickBits 127 ins) 11 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_12 : topOf 1 6 (pickBits 127 ins) 12 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_13 : topOf 1 6 (pickBits 127 ins) 13 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_14 : topOf 1 6 (pickBits 127 ins) 14 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_15 : topOf 1 6 (pickBits 127 ins) 15 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_16 : topOf 1 6 (pickBits 127 ins) 16 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_17 : topOf 1 6 (pickBits 127 ins) 17 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_18 : topOf 1 6 (pickBits 127 ins) 18 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_19 : topOf 1 6 (pickBits 127 ins) 19 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem top_127_20 : topOf 1 6 (pickBits 127 ins) 20 = false := by decide +kernel

theorem part_127 : gfun 7 (pickBits 127 ins) = false := by
  have hlen : (pickBits 127 ins).length = 7 := by decide +kernel
  have hgoal : (((pickBits 127 ins) == [goal]) || ((pickBits 127 ins) == [~~~goal])) = false := by decide +kernel
  have hnp : (pairs (pickBits 127 ins)).length = 21 := by decide +kernel
  have hany : ((pairs (pickBits 127 ins)).any (fun (a, b, r) => dispatch 1 (optimized 6) a b r)) = false := by
    refine any_false_idx _ dummyTriple _ ?_
    intro j hj
    rw [hnp] at hj
    interval_cases j
    exacts [top_127_0, top_127_1, top_127_2, top_127_3, top_127_4, top_127_5, top_127_6, top_127_7, top_127_8, top_127_9, top_127_10, top_127_11, top_127_12, top_127_13, top_127_14, top_127_15, top_127_16, top_127_17, top_127_18, top_127_19, top_127_20]
  have hE : 7 + 1 - (pickBits 127 ins).length = 1 := by rw [hlen]
  have hopt : optimized 7 1 (pickBits 127 ins) = false := by
    have e := optimized_succ 6 1 (pickBits 127 ins)
    rw [hgoal, Bool.false_or, hany] at e
    exact e
  unfold gfun
  rw [hE, hopt]
  simp

theorem parts : ∀ m ∈ List.range 128, gfun 7 (pickBits m ins) = false := by
  intro m hm
  have hm' : m < 128 := List.mem_range.mp hm
  interval_cases m
  exacts [part_0, part_1, part_2, part_3, part_4, part_5, part_6, part_7, part_8, part_9, part_10, part_11, part_12, part_13, part_14, part_15, part_16, part_17, part_18, part_19, part_20, part_21, part_22, part_23, part_24, part_25, part_26, part_27, part_28, part_29, part_30, part_31, part_32, part_33, part_34, part_35, part_36, part_37, part_38, part_39, part_40, part_41, part_42, part_43, part_44, part_45, part_46, part_47, part_48, part_49, part_50, part_51, part_52, part_53, part_54, part_55, part_56, part_57, part_58, part_59, part_60, part_61, part_62, part_63, part_64, part_65, part_66, part_67, part_68, part_69, part_70, part_71, part_72, part_73, part_74, part_75, part_76, part_77, part_78, part_79, part_80, part_81, part_82, part_83, part_84, part_85, part_86, part_87, part_88, part_89, part_90, part_91, part_92, part_93, part_94, part_95, part_96, part_97, part_98, part_99, part_100, part_101, part_102, part_103, part_104, part_105, part_106, part_107, part_108, part_109, part_110, part_111, part_112, part_113, part_114, part_115, part_116, part_117, part_118, part_119, part_120, part_121, part_122, part_123, part_124, part_125, part_126, part_127]

theorem noSmall : search 7 ins = false := by
  have h : search 7 ins = ((List.range 128).map (fun m => pickBits m ins)).any (gfun 7) := by
    unfold search
    rw [sublists_eq]
    rfl
  rw [h]
  exact any_false_of_all (List.range 128) (fun m => pickBits m ins) (gfun 7) parts

def table (x : Fin 7 → Bool) : Bool :=
  (0x1111111f111f111f1111151f111f151f : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

theorem sample : ∀ j : Fin 128, table (fun i => (ins.getD i.val 0)[j.val]) = goal[j.val] := by
  decide +kernel

theorem manyBinary (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = table x) :
    7 < binaryCost gs := by
  by_contra! low
  have evaluate (k : Fin 128) : (gs.foldl step (ins.map (bit k))).getD o false = bit k goal := by
    have same : List.ofFn (fun i : Fin 7 => bit k (ins.getD i.val 0)) = ins.map (bit k) := by
      apply List.ext_getElem (by simp [ins])
      intro i hi hj
      have hlt : i < ins.length := by simpa using hj
      simp only [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs, o⟩ (ins.map (bit k)) = bit k goal
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg ins ins.toFinset
    (fun u hu => .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)) evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a ins.toFinset) :
      build basicOps t b ins.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.false_ne_true
    (noSmall.symm.trans (search_complete ht 7 ins (by decide +kernel) (lift low run)))


def Below (x y : List Bool) : Prop := List.Forall₂ (fun a b => a = true → b = true) x y

theorem readBelow {x y : List Bool} (h : Below x y) (i : Nat) :
    x.getD i false = true → y.getD i false = true := by
  unfold Below at h
  induction h generalizing i with
  | nil => simp
  | cons hh ht ih => cases i with
    | zero => exact hh
    | succ i => exact ih i

def gateResult (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

theorem gateBelow {x y : List Bool} (h : Below x y) (g : Gate)
    (op : g.op = .and ∨ g.op = .or) : gateResult x g = true → gateResult y g = true := by
  unfold gateResult
  rcases op with op | op
  · rw [op]
    intro hx
    apply List.all_eq_true.mpr
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact readBelow h i (List.all_eq_true.mp hx _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  · rw [op]
    intro hx
    obtain ⟨b, hb, ht⟩ := List.any_eq_true.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, readBelow h i ht⟩

theorem belowPush {x y : List Bool} {a b : Bool} (h : Below x y)
    (hv : a = true → b = true) : Below (x ++ [a]) (y ++ [b]) := by
  unfold Below at h ⊢
  induction h with
  | nil => exact .cons hv .nil
  | cons hh ht ih => exact .cons hh ih

theorem wiresBelow (gs : List Gate) (fit : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (x y : List Bool) (h : Below x y) :
    Below (gs.foldl (fun w g => w ++ [gateResult w g]) x)
      (gs.foldl (fun w g => w ++ [gateResult w g]) y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun k hk => fit k (List.mem_cons_of_mem _ hk)) _ _
      (belowPush h (gateBelow h g (fit g List.mem_cons_self)))

theorem mustNegate (gs : List Gate) (o : Nat) (fit : ∀ g ∈ gs, legal g)
    (eval : ∀ x : Fin 7 → Bool, (Circuit.mk gs o).eval (List.ofFn x) = table x) :
    ∃ g ∈ gs, g.op = .not := by
  by_contra absent
  have nn (g : Gate) (hg : g ∈ gs) : g.op = .and ∨ g.op = .or :=
    (fit g hg).1.imp_right (fun h => h.resolve_right fun e => absent ⟨g,hg,e⟩)
  let x : Fin 7 → Bool := fun _ => false
  let y : Fin 7 → Bool := fun _ => true
  have input : Below (List.ofFn x) (List.ofFn y) := by
    change List.Forall₂ (fun a b : Bool => a = true → b = true)
      [false, false, false, false, false, false, false] [true, true, true, true, true, true, true]
    repeat' apply List.Forall₂.cons
    all_goals first | exact List.Forall₂.nil | simp
  have hx : table x = true := by decide +kernel
  have hy : table y = false := by decide +kernel
  have outr := readBelow (wiresBelow gs nn (List.ofFn x) (List.ofFn y) input) o
  change (Circuit.mk gs o).eval (List.ofFn x) = true →
    (Circuit.mk gs o).eval (List.ofFn y) = true at outr
  rw [eval x, eval y, hx, hy] at outr
  exact Bool.false_ne_true (outr rfl)

def witness : Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 table 9 :=
  ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, by decide +kernel⟩

theorem lower (s : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 table s) : 9 ≤ s := by
  obtain ⟨⟨gs, o⟩, fit, size, eval⟩ := h
  change gs.length ≤ s at size
  have legalG : ∀ g ∈ gs, legal g := by
    intro g hg
    simpa only [legal, Set.mem_insert_iff, Set.mem_singleton_iff] using fit g hg
  obtain ⟨g, hg, eq⟩ := mustNegate gs o legalG eval
  have short : binaryCost gs < gs.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨g, hg, by simp [isBinary, eq]⟩
  have enough := manyBinary gs o legalG eval
  omega

end PEqualNP.Outside.V_meta_95323__k9

theorem PEqualNP.Outside.V_meta_95323__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237273764650321393103623099679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237273764650321393103623099679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95323__k9.upper, PEqualNP.Outside.V_meta_95323__k9.lower⟩
