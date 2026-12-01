import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_117893.SmallBody.Signed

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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

abbrev W := BitVec 476

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 238 := ((x >>> 238) ^^^ x).setWidth 238
def cuts (ws : List W) : BitVec 238 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 238) ++ (0 : BitVec 238)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

def differs (i : Fin 238) (w : W) : Prop :=
  w.getLsbD (238+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem ops_differs (i : Fin 238) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 238+i.val < 476 := by omega
  have hi' : i.val < 476 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cuts_spec (ws : List W) (i : Fin 238) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 238)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 476 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 476)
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 476) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 476) :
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 476) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#476)[k.val] = false; simp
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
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

def F (x : Fin 7 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 1 && x 5) || (x 2 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 5 && x 6)
end PEqualNP.Outside.L_meta_117893.SmallBody.Signed
namespace PEqualNP.Outside.L_meta_117893.SmallBody
open PEqualNP.CircuitLowerBounds
def gates : List Gate := [⟨.or,[5,6]⟩, ⟨.or,[1,2]⟩, ⟨.and,[8,7]⟩, ⟨.or,[3,4]⟩, ⟨.or,[10,6]⟩, ⟨.and,[0,11]⟩, ⟨.and,[1,4]⟩, ⟨.and,[5,6]⟩, ⟨.or,[9,12]⟩, ⟨.or,[13,14]⟩, ⟨.or,[15,16]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem fits : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [gates, List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bridge : ∀ x : Fin 7 → Bool, decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) = Signed.F x := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem exactGates : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gates,17⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by decide +kernel
end PEqualNP.Outside.L_meta_117893.SmallBody

namespace PEqualNP.Outside.L_meta_117893.SmallBody.Signed
abbrev targetSign (g : W) := g = goal ∨ g = ~~~goal
def finish (av : Finset W) (k : Nat) := ∃ t, targetSign t ∧ build basicOps t k av

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem finish_more {av k} (h : finish av k) : finish av (k+1) := by
  obtain ⟨t, ht, run⟩ := h
  exact ⟨t, ht, Or.inl run⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem finish_step {av k a b z} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b)
    (hz : z ∈ basicOps a b) (h : finish (insert z av) k) : finish av (k+1) := by
  obtain ⟨t, ht, run⟩ := h
  exact ⟨t, ht, Or.inr ⟨a,ha,b,hb,hab,z,hz,run⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem target_nonzero {g} (h : targetSign g) : g ≠ (0 : W) ∧ g ≠ ~~~(0 : W) := by
  rcases h with rfl | rfl <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem finish_of_holds {av g} (h : targetSign g) (known : holds av g) : finish av 0 := by
  rcases known with zero | ones | ⟨t, ht, eq | eq⟩
  · exact ((target_nonzero h).1 zero).elim
  · exact ((target_nonzero h).2 ones).elim
  · exact ⟨t, eq ▸ h, ht⟩
  · have ht' : t = ~~~g := by rw [eq, BitVec.not_not]
    exact ⟨t, by rcases h with rfl | rfl <;> first | exact .inr ht' | exact .inl (ht'.trans BitVec.not_not), ht⟩

def Pullback := {f : W → W //
    (∀ x y, f (x &&& y) = f x &&& f y) ∧ (∀ x y, f (x ||| y) = f x ||| f y) ∧
    (∀ x, f (~~~x) = ~~~f x) ∧ f goal = goal}

namespace Pullback
def fn (p : Pullback) : W → W := p.val
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem mapAnd (p : Pullback) (x y : W) : p.fn (x &&& y) = p.fn x &&& p.fn y := p.property.1 x y
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem mapOr (p : Pullback) (x y : W) : p.fn (x ||| y) = p.fn x ||| p.fn y := p.property.2.1 x y
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem mapNot (p : Pullback) (x : W) : p.fn (~~~x) = ~~~p.fn x := p.property.2.2.1 x
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem mapGoal (p : Pullback) : p.fn goal = goal := p.property.2.2.2
end Pullback

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem mapped_goal (p : Pullback) {g} (hg : targetSign g) : targetSign (p.fn g) := by
  rcases hg with rfl | rfl
  · exact .inl p.mapGoal
  · exact .inr (by rw [p.mapNot,p.mapGoal])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem mapped_reach (p : Pullback) {av a b z} (hz : z ∈ basicOps a b)
    (ha : holds av (p.fn a)) (hb : holds av (p.fn b)) : reachable av (p.fn z) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp only [p.mapAnd,p.mapOr,p.mapNot]
  · exact and_reach ha hb
  · exact or_reach ha hb
  · exact and_reach ha (holds_not hb)
  · exact and_reach hb (holds_not ha)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem mapped_zero (p : Pullback) {av a b z} (hz : z ∈ basicOps a b)
    (ha : holds av (p.fn a)) (hb : holds av (p.fn b)) (zero : p.fn a = 0 ∨ p.fn b = 0) :
    holds av (p.fn z) := by
  have h0 : holds av (0 : W) := .inl rfl
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
  have zAnd (w : W) : (0 : W) &&& w = 0 := BitVec.zero_and
  have andZ (w : W) : w &&& (0 : W) = 0 := BitVec.and_zero
  have zOr (w : W) : (0 : W) ||| w = w := BitVec.zero_or
  have orZ (w : W) : w ||| (0 : W) = w := BitVec.or_zero
  have andN (w : W) : w &&& ~~~(0 : W) = w := BitVec.and_allOnes
  rcases zero with za | zb <;> rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [p.mapAnd,p.mapOr,p.mapNot, * ,
      zAnd,andZ,zOr,orZ,andN] <;> assumption

abbrev inStock (p : Pullback) (av s : Finset W) := ∀ x ∈ s, holds av (p.fn x)
abbrev marked (p : Pullback) (s : Finset W) := ∃ v ∈ s, p.fn v = 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem project_live (p : Pullback) {g} (hg : targetSign g) (n : Nat) (s av : Finset W)
    (run : live basicOps g n s) (known : inStock p av s) :
    finish av n ∧ (marked p s → n ≠ 0 ∧ finish av (n-1)) := by
  induction n generalizing s av with
  | zero =>
    change s = {g} at run
    subst s
    refine ⟨finish_of_holds (mapped_goal p hg) (known g (by simp)), ?_⟩
    rintro ⟨m, hm, hzero⟩
    rw [Finset.mem_singleton.mp hm] at hzero
    exact ((target_nonzero (mapped_goal p hg)).1 hzero).elim
  | succ n ih =>
    rcases run with skip | ⟨a,ha,b,hb,hab,z,hz,hnew,r,hs,tail⟩
    · obtain ⟨ok,save⟩ := ih s av skip known
      exact ⟨finish_more ok,fun _ => ⟨Nat.succ_ne_zero _,by simpa using ok⟩⟩
    · have sub : r ⊆ s := by
        rw [hs]
        exact fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
      have stock {A : Finset W} (old : inStock p A s) (h : holds A (p.fn z)) : inStock p A (insert z r) := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hr
        · exact h
        · exact old u (sub hr)
      have reach := mapped_reach p hz (known a ha) (known b hb)
      have normal : finish av (n+1) := by
        rcases reach with held | ⟨u,hu,v,hv,ne,w,op,rep⟩
        · exact finish_more (ih _ av tail (stock known held)).1
        · exact finish_step hu hv ne op (ih _ (insert w av) tail
              (stock (fun t ht => holds_insert (known t ht)) rep)).1
      refine ⟨normal,?_⟩
      rintro ⟨m,hm,hm0⟩
      refine ⟨Nat.succ_ne_zero _, ?_⟩
      change finish av n
      by_cases consume : m = a ∨ m = b
      · have zero : p.fn a = 0 ∨ p.fn b = 0 := by rcases consume with rfl|rfl <;> simp [hm0]
        exact (ih _ av tail (stock known (mapped_zero p hz (known a ha) (known b hb) zero))).1
      · have mr : m ∈ r := by
          rw [hs] at hm
          simpa [Finset.mem_insert, not_or.mp consume |>.1, not_or.mp consume |>.2] using hm
        have m' : marked p (insert z r) := ⟨m,Finset.mem_insert_of_mem mr,hm0⟩
        rcases reach with held | ⟨u,hu,v,hv,ne,w,op,rep⟩
        · exact (ih _ av tail (stock known held)).1
        · obtain ⟨hn,less⟩ := (ih _ (insert w av) tail
              (stock (fun t ht => holds_insert (known t ht)) rep)).2 m'
          have succ := finish_step hu hv ne op less
          convert succ using 1 <;> omega
end PEqualNP.Outside.L_meta_117893.SmallBody.Signed

namespace PEqualNP.Outside.L_meta_117893.SmallBody.Signed
def rootRows : List W := [(((((((((762122 * 1000000000000000 + 386166680354296) * 1000000000000000 + 582309572641267) * 1000000000000000 + 447138685687483) * 1000000000000000 + 816686397655129) * 1000000000000000 + 122653463413389) * 1000000000000000 + 97531093685644) * 1000000000000000 + 190275436228354) * 1000000000000000 + 238247273787028) * 1000000000000000 + 570122619515847),(((((((((762145 * 1000000000000000 + 639327777201034) * 1000000000000000 + 125617000502289) * 1000000000000000 + 932026105503416) * 1000000000000000 + 677391800081864) * 1000000000000000 + 33721225301177) * 1000000000000000 + 420732198363754) * 1000000000000000 + 516627842711584) * 1000000000000000 + 786173129445965) * 1000000000000000 + 961072664839160),(((((((((194347138 * 1000000000000000 + 752582524170931) * 1000000000000000 + 746965802095576) * 1000000000000000 + 912622369184489) * 1000000000000000 + 65394102662352) * 1000000000000000 + 122426277533807) * 1000000000000000 + 658086525752448) * 1000000000000000 + 181835786413419) * 1000000000000000 + 736234227473838) * 1000000000000000 + 748196004690944),((((((((108947 * 1000000000000000 + 711730586516241) * 1000000000000000 + 750769423876614) * 1000000000000000 + 506914679026230) * 1000000000000000 + 362166747606087) * 1000000000000000 + 911118339234129) * 1000000000000000 + 851894860633179) * 1000000000000000 + 313359203823115) * 1000000000000000 + 329527607726145),((((((((132830 * 1000000000000000 + 942276563806569) * 1000000000000000 + 213186039870160) * 1000000000000000 + 383445367842732) * 1000000000000000 + 908627803823814) * 1000000000000000 + 221895830767015) * 1000000000000000 + 137453498507499) * 1000000000000000 + 145468670743817) * 1000000000000000 + 471223118504074),((((((((9915 * 1000000000000000 + 840753315993877) * 1000000000000000 + 329610966621344) * 1000000000000000 + 39549913732383) * 1000000000000000 + 19176533969073) * 1000000000000000 + 524304440030202) * 1000000000000000 + 361536533873939) * 1000000000000000 + 453494007432607) * 1000000000000000 + 712139607688464),((((((((158653 * 1000000000000000 + 441335709577814) * 1000000000000000 + 395154992417655) * 1000000000000000 + 184489236156227) * 1000000000000000 + 31074270030515) * 1000000000000000 + 686358068400032) * 1000000000000000 + 118237253924017) * 1000000000000000 + 848509460706983) * 1000000000000000 + 794440298334756)]
def rows11 : List W := [((((((((5672882194181 * 1000000000000000 + 511163668658619) * 1000000000000000 + 157170032092367) * 1000000000000000 + 136745768294573) * 1000000000000000 + 96449454594610) * 1000000000000000 + 835501647706301) * 1000000000000000 + 701917274890820) * 1000000000000000 + 556015218820885) * 1000000000000000 + 513889588911331),((((((((10 * 1000000000000000 + 328994587134436) * 1000000000000000 + 418967145379664) * 1000000000000000 + 966666834100097) * 1000000000000000 + 937802668772454) * 1000000000000000 + 61633033706583) * 1000000000000000 + 115975734400293) * 1000000000000000 + 552603135132001) * 1000000000000000 + 821880590262524),((((((((10820174 * 1000000000000000 + 426158301377702) * 1000000000000000 + 627061177321456) * 1000000000000000 + 953174475057680) * 1000000000000000 + 290032442335307) * 1000000000000000 + 191914062327076) * 1000000000000000 + 481192662747867) * 1000000000000000 + 173544340649569) * 1000000000000000 + 401893909167872),(((((((((24382712 * 1000000000000000 + 95545637358047) * 1000000000000000 + 707519219461679) * 1000000000000000 + 248520540591453) * 1000000000000000 + 799725411019782) * 1000000000000000 + 717083015729355) * 1000000000000000 + 880115923610799) * 1000000000000000 + 217144034038114) * 1000000000000000 + 530998754768671) * 1000000000000000 + 824595207660581),(((((((((5 * 1000000000000000 + 814709783534114) * 1000000000000000 + 131735157417875) * 1000000000000000 + 855868035162990) * 1000000000000000 + 817397470678719) * 1000000000000000 + 709372158071549) * 1000000000000000 + 361695224658211) * 1000000000000000 + 244435526186096) * 1000000000000000 + 584238504737227) * 1000000000000000 + 295939396520264),(((((((((24388654 * 1000000000000000 + 734633894942813) * 1000000000000000 + 603963168648659) * 1000000000000000 + 624648211703933) * 1000000000000000 + 537558208441554) * 1000000000000000 + 810894950695948) * 1000000000000000 + 599262403709054) * 1000000000000000 + 413112162272982) * 1000000000000000 + 817379914084137) * 1000000000000000 + 811763108549266)]
def restrictRaw : List W := [((((((((5672882194181 * 1000000000000000 + 511163668658619) * 1000000000000000 + 157170032092367) * 1000000000000000 + 136745768294573) * 1000000000000000 + 96449454594610) * 1000000000000000 + 835501647706301) * 1000000000000000 + 701917274890820) * 1000000000000000 + 556015218820885) * 1000000000000000 + 513889588911331),((((((((10 * 1000000000000000 + 328994587134436) * 1000000000000000 + 418967145379664) * 1000000000000000 + 966666834100097) * 1000000000000000 + 937802668772454) * 1000000000000000 + 61633033706583) * 1000000000000000 + 115975734400293) * 1000000000000000 + 552603135132001) * 1000000000000000 + 821880590262524),((((((((10820174 * 1000000000000000 + 426158301377702) * 1000000000000000 + 627061177321456) * 1000000000000000 + 953174475057680) * 1000000000000000 + 290032442335307) * 1000000000000000 + 191914062327076) * 1000000000000000 + 481192662747867) * 1000000000000000 + 173544340649569) * 1000000000000000 + 401893909167872),0x0,(((((((((24382712 * 1000000000000000 + 95545637358047) * 1000000000000000 + 707519219461679) * 1000000000000000 + 248520540591453) * 1000000000000000 + 799725411019782) * 1000000000000000 + 717083015729355) * 1000000000000000 + 880115923610799) * 1000000000000000 + 217144034038114) * 1000000000000000 + 530998754768671) * 1000000000000000 + 824595207660581),(((((((((5 * 1000000000000000 + 814709783534114) * 1000000000000000 + 131735157417875) * 1000000000000000 + 855868035162990) * 1000000000000000 + 817397470678719) * 1000000000000000 + 709372158071549) * 1000000000000000 + 361695224658211) * 1000000000000000 + 244435526186096) * 1000000000000000 + 584238504737227) * 1000000000000000 + 295939396520264),(((((((((24388654 * 1000000000000000 + 734633894942813) * 1000000000000000 + 603963168648659) * 1000000000000000 + 624648211703933) * 1000000000000000 + 537558208441554) * 1000000000000000 + 810894950695948) * 1000000000000000 + 599262403709054) * 1000000000000000 + 413112162272982) * 1000000000000000 + 817379914084137) * 1000000000000000 + 811763108549266)]
def selector : Nat := (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((257386376962945 * 1000000000000000 + 455475269026407) * 1000000000000000 + 600391058827601) * 1000000000000000 + 540207573456034) * 1000000000000000 + 487382664323024) * 1000000000000000 + 487016182384831) * 1000000000000000 + 264432784107452) * 1000000000000000 + 49181906302089) * 1000000000000000 + 771707487928227) * 1000000000000000 + 973329294753482) * 1000000000000000 + 117552350636552) * 1000000000000000 + 582920541801308) * 1000000000000000 + 638018637805213) * 1000000000000000 + 383223479043578) * 1000000000000000 + 174079577580484) * 1000000000000000 + 248952149234544) * 1000000000000000 + 80680977051572) * 1000000000000000 + 766278663153195) * 1000000000000000 + 619160639825469) * 1000000000000000 + 276798644569491) * 1000000000000000 + 380416447174435) * 1000000000000000 + 30487673907684) * 1000000000000000 + 635619045796109) * 1000000000000000 + 874644369203760) * 1000000000000000 + 45656248328309) * 1000000000000000 + 512064034538935) * 1000000000000000 + 105768621268466) * 1000000000000000 + 358684572488215) * 1000000000000000 + 78611224522969) * 1000000000000000 + 314169996473469) * 1000000000000000 + 561563430848765) * 1000000000000000 + 384654630980350) * 1000000000000000 + 53932409622119) * 1000000000000000 + 604848499573609) * 1000000000000000 + 867221404974628) * 1000000000000000 + 998644923526216) * 1000000000000000 + 585414742061161) * 1000000000000000 + 957056262905208) * 1000000000000000 + 670907599809386) * 1000000000000000 + 753602713607490) * 1000000000000000 + 201781221200143) * 1000000000000000 + 922062716421218) * 1000000000000000 + 61179409084735) * 1000000000000000 + 265896649271079) * 1000000000000000 + 94265029670062) * 1000000000000000 + 509128114388491) * 1000000000000000 + 392661791028977) * 1000000000000000 + 146585081119756) * 1000000000000000 + 868323544862859) * 1000000000000000 + 441929790487027) * 1000000000000000 + 250058546839727) * 1000000000000000 + 242270902264089) * 1000000000000000 + 203423000493359) * 1000000000000000 + 613337066138568) * 1000000000000000 + 617450678157663) * 1000000000000000 + 503378954698204) * 1000000000000000 + 439645973089283) * 1000000000000000 + 430317629744732) * 1000000000000000 + 463341452783690) * 1000000000000000 + 476908457001126) * 1000000000000000 + 979783229189952) * 1000000000000000 + 829641734584894) * 1000000000000000 + 326468266158921) * 1000000000000000 + 334740968044472) * 1000000000000000 + 621210737240185) * 1000000000000000 + 731434722391811) * 1000000000000000 + 134602744691687) * 1000000000000000 + 432452537605275) * 1000000000000000 + 932243275688621) * 1000000000000000 + 171456530125472) * 1000000000000000 + 206309347918453) * 1000000000000000 + 152362964709502) * 1000000000000000 + 389621990621327) * 1000000000000000 + 933529588073370) * 1000000000000000 + 412838478683929) * 1000000000000000 + 230249038408061) * 1000000000000000 + 459446920679564) * 1000000000000000 + 86536600096476) * 1000000000000000 + 277983400468886) * 1000000000000000 + 359426712023362) * 1000000000000000 + 162135669593926) * 1000000000000000 + 833963176665416) * 1000000000000000 + 787368852109579) * 1000000000000000 + 451046713275453) * 1000000000000000 + 382941594105229) * 1000000000000000 + 460748089689089)
end PEqualNP.Outside.L_meta_117893.SmallBody.Signed

namespace PEqualNP.Outside.L_meta_117893.SmallBody.Signed
def sourceCode (v : Nat) (k : Nat) : Nat := ((v >>> (9*k)) % 512) % 476

def projectCode (v : Nat) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 476 => w.getLsbD (sourceCode v i.val))).cast List.length_ofFn

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem code_bit (v : Nat) (w : W) {k : Nat} (hk : k < 476) :
    (projectCode v w).getLsbD k = w.getLsbD (sourceCode v k) := by
  have len : k < (List.ofFn fun i : Fin 476 => w.getLsbD (sourceCode v i.val)).length := by
    rw [List.length_ofFn]
    exact hk
  rw [projectCode, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem len]
  exact List.getElem_ofFn ..

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem code_and (v : Nat) (a b : W) : projectCode v (a &&& b) = projectCode v a &&& projectCode v b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, code_bit _ _ hi]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem code_or (v : Nat) (a b : W) : projectCode v (a ||| b) = projectCode v a ||| projectCode v b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, code_bit _ _ hi]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem code_not (v : Nat) (a : W) : projectCode v (~~~a) = ~~~(projectCode v a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bound : sourceCode v i < 476 := Nat.mod_lt _ (by decide)
  simp only [BitVec.getLsbD_not, code_bit _ _ hi, hi, bound, decide_true, Bool.true_and]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem selectedGoal (code : Nat) (h : ∀ i : Fin 476,
    goal.getLsbD (sourceCode code i.val) = goal.getLsbD i.val) : projectCode code goal = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (code_bit code goal hi).trans (h ⟨i,hi⟩)

def useCode (n : Nat) (hc : projectCode n goal = goal) : Pullback :=
  ⟨projectCode n,code_and n,code_or n,code_not n,hc⟩
end PEqualNP.Outside.L_meta_117893.SmallBody.Signed

namespace PEqualNP.Outside.L_meta_117893.SmallBody.Signed
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cuts_superset {g} (hg : targetSign g) {k : Nat} {s : Finset W} (ws : List W)
    (sub : s ⊆ ws.toFinset) (run : live basicOps g k s) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  obtain ⟨w,hw,sep⟩ := live_separates (differs ⟨j,hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j,hj⟩) run
  have hb := (cuts_spec ws ⟨j,hj⟩).mpr ⟨w,List.mem_toFinset.mp (sub hw),sep⟩
  change (cuts ws)[j] = (BitVec.allOnes 238)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem removeRaw (n : Nat) (p : Pullback) (ws dst : List W) (key : W)
    (loses : cuts (ws.filter (fun w => w != key)) ≠ -1) (zero : p.fn key = 0)
    (stock : inStock p dst.toFinset ws.toFinset) (h : finish ws.toFinset (n+1)) :
    finish dst.toFinset n := by
  obtain ⟨g,hg,builds⟩ := h
  obtain ⟨s,sub,run⟩ := compress builds
  have uses : key ∈ s := by
    by_contra absent
    apply loses (cuts_superset hg _ (fun w hw => ?_) run)
    have neq : w ≠ key := fun e => absent (e ▸ hw)
    simp [List.mem_toFinset.mp (sub hw),neq]
  exact ((project_live p hg (n+1) s _ run (fun w hw => stock w (sub hw))).2 ⟨key,uses,zero⟩).2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem stockOfRows (p : Pullback) (ws dst raw : List W) (m : Nat) (width : ws.length = m)
    (image : ∀ j : Fin m, p.fn (ws.getD j.val 0) = raw.getD j.val 0)
    (h : ∀ j : Fin m, raw.getD j.val 0 = 0 ∨ raw.getD j.val 0 ∈ dst) :
    inStock p dst.toFinset ws.toFinset := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
  let i : Fin m := ⟨j,width ▸ hj⟩
  have row : ws.getD i.val 0 = ws[j] := by
    simp only [i,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  rw [← row,image]
  rcases h i with z | known
  · exact .inl z
  · exact .inr (.inr ⟨_,List.mem_toFinset.mpr known,.inl rfl⟩)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem graphMapGoal : projectCode selector goal = goal := selectedGoal _ (by decide +kernel)
def graphMap := useCode selector graphMapGoal
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem projectedBit0 : ∀ k : Fin 476, (rootRows.getD 0 0).getLsbD (sourceCode selector k.val) = (restrictRaw.getD 0 0).getLsbD k.val := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem projectedBit1 : ∀ k : Fin 476, (rootRows.getD 1 0).getLsbD (sourceCode selector k.val) = (restrictRaw.getD 1 0).getLsbD k.val := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem projectedBit2 : ∀ k : Fin 476, (rootRows.getD 2 0).getLsbD (sourceCode selector k.val) = (restrictRaw.getD 2 0).getLsbD k.val := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem projectedBit3 : ∀ k : Fin 476, (rootRows.getD 3 0).getLsbD (sourceCode selector k.val) = (restrictRaw.getD 3 0).getLsbD k.val := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem projectedBit4 : ∀ k : Fin 476, (rootRows.getD 4 0).getLsbD (sourceCode selector k.val) = (restrictRaw.getD 4 0).getLsbD k.val := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem projectedBit5 : ∀ k : Fin 476, (rootRows.getD 5 0).getLsbD (sourceCode selector k.val) = (restrictRaw.getD 5 0).getLsbD k.val := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem projectedBit6 : ∀ k : Fin 476, (rootRows.getD 6 0).getLsbD (sourceCode selector k.val) = (restrictRaw.getD 6 0).getLsbD k.val := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem graphImage (j : Fin 7) : graphMap.fn (rootRows.getD j.val 0) = restrictRaw.getD j.val 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (projectCode selector _).getLsbD k = _
  rw [code_bit _ _ hk]
  fin_cases j
  · exact projectedBit0 ⟨k,hk⟩
  · exact projectedBit1 ⟨k,hk⟩
  · exact projectedBit2 ⟨k,hk⟩
  · exact projectedBit3 ⟨k,hk⟩
  · exact projectedBit4 ⟨k,hk⟩
  · exact projectedBit5 ⟨k,hk⟩
  · exact projectedBit6 ⟨k,hk⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem deleteLeaf (h : finish rootRows.toFinset 9) : finish rows11.toFinset 8 :=
  removeRaw 8 graphMap rootRows rows11 (rootRows.getD 3 0) (by decide +kernel)
    ((graphImage (3 : Fin 7)).trans (by decide +kernel))
    (stockOfRows _ rootRows rows11 restrictRaw 7 rfl graphImage (by decide +kernel)) h
end PEqualNP.Outside.L_meta_117893.SmallBody.Signed

namespace PEqualNP.Outside.L_meta_117893.SmallBody.Signed
abbrev dead (n : Nat) (ws : List W) :=
  ∀ g : W, (g = goal ∨ g = ~~~goal) → ¬live basicOps g n ws.toFinset

def insertWire (x : W) : List W → List W
  | [] => [x]
  | a::r => if x.toNat ≤ a.toNat then x::a::r else a::insertWire x r
def ordered (ws : List W) := ws.foldr insertWire []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem insertWire_set (x : W) (ws : List W) : (insertWire x ws).toFinset = insert x ws.toFinset := by
  induction ws with
  | nil => simp [insertWire]
  | cons a r ih =>
    by_cases h : x.toNat ≤ a.toNat
    · simp [insertWire,h]
    · simp [insertWire,h,ih,Finset.insert_comm]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem ordered_set (ws : List W) : (ordered ws).toFinset = ws.toFinset := by
  induction ws with
  | nil => rfl
  | cons a r ih =>
    change (insertWire a (ordered r)).toFinset = _
    rw [insertWire_set, ih, List.toFinset_cons]

def candidates (n : Nat) (ws : List W) : List (List W) :=
  (pairs ws).flatMap fun (a,b,r) =>
    (ops a b).flatMap fun z =>
      if z ∈ ws then [] else
      ((keepChoices a b r).filter (fun kept => decide (kept.length ≤ n) && (cuts (z::kept) == -1))).map
        (fun kept => ordered (z::kept))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem dead_split (n : Nat) (ws : List W) (nd : ws.Nodup) (h₀ : ws ≠ [goal] ∧ ws ≠ [~~~goal])
    (all : ∀ c ∈ candidates n ws, dead n c) : dead (n+1) ws := by
  intro g hg h
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · have he := singleton_list nd done
    rcases hg with rfl | rfl
    · exact h₀.1 he
    · exact h₀.2 he
  obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have go {a b : W} (pair : (a,b,r) ∈ pairs ws) (perm : ws.Perm (a::b::r))
      (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) : False := by
    obtain ⟨kept,hk,hnk,hfin⟩ := recover_kept perm nd hset
    have hznew : z ∉ kept := by
      intro hu
      apply hout
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
    have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew,hnk⟩
    have hl : live basicOps g n (z :: kept).toFinset := by simpa [hfin] using tail
    have sz := live_card hl
    rw [List.toFinset_card_of_nodup hnd, List.length_cons] at sz
    have sz' : kept.length ≤ n := by omega
    have hcut := cuts_full hg hl
    have out : z ∉ ws := fun mem => hout (List.mem_toFinset.mpr mem)
    have mem : ordered (z::kept) ∈ candidates n ws := by
      refine List.mem_flatMap.mpr ⟨(a,b,r),pair,?_⟩
      refine List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩
      simpa only [out,ite_false,List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using
        (show ∃ w, (w ∈ keepChoices a b r ∧ w.length ≤ n ∧ cuts (z::w) = -1) ∧ ordered (z::w) = ordered (z::kept) from
          ⟨kept,⟨hk,sz',hcut⟩,rfl⟩)
    apply all _ mem g hg
    simpa only [ordered_set] using hl
  rcases hm with pair | pair
  · exact go pair hp hs hz
  · exact go pair (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem dead_leaf (n : Nat) (ws : List W) (nd : ws.Nodup)
    (h : optimized n (n+1-ws.length) ws = false) : dead n ws := by
  intro g hg run
  have sz := live_card run
  rw [List.toFinset_card_of_nodup nd] at sz
  exact Bool.noConfusion (h.symm.trans (optimized_complete hg n ws _ nd (by omega) run))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem all_dead_cons {n : Nat} {x : List W} {xs : List (List W)}
    (h : dead n x) (hs : ∀ y ∈ xs, dead n y) : ∀ y ∈ x::xs, dead n y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hmem
  · exact h
  · exact hs _ hmem
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem all_dead_nil (n : Nat) : ∀ y ∈ ([] : List (List W)), dead n y := by simp

def goodChild (n : Nat) (known : List (List W)) (c : List W) : Bool :=
  known.contains c || (decide c.Nodup && !(optimized n (n+1-c.length) c))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem dead_split_checked (n : Nat) (ws : List W) (listed : List (List W)) (nd : ws.Nodup)
   (noOut : ws ≠ [goal] ∧ ws ≠ [~~~goal]) (known : ∀ c ∈ listed, dead n c)
   (pass : (candidates n ws).all (goodChild n listed) = true) : dead (n+1) ws := by
  apply dead_split n ws nd noOut
  intro c hc
  have good := List.all_eq_true.mp pass c hc
  simp only [goodChild,Bool.or_eq_true,List.contains_iff_mem,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at good
  rcases good with mem | ⟨hn,hr⟩
  · exact known c mem
  · exact dead_leaf n c hn hr

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem scan_block {α : Type} (xs : List α) (p : α → Bool) (i k : Nat)
    (a : ((xs.drop i).take k).all p = true) (b : (xs.drop (i+k)).all p = true) :
    (xs.drop i).all p = true := by
  rw [← List.take_append_drop k (xs.drop i),List.all_append,a,Bool.true_and,List.drop_drop]
  simpa [Nat.add_comm] using b

end PEqualNP.Outside.L_meta_117893.SmallBody.Signed

namespace PEqualNP.Outside.L_meta_117893.SmallBody.Signed
def v11_0 : W := ((((8250730994 * 1000000000000000 + 533577025895393) * 1000000000000000 + 548774930635401) * 1000000000000000 + 459883159032713) * 1000000000000000 + 797467352862850)
def v11_1 : W := ((((13805182062 * 1000000000000000 + 853575674702844) * 1000000000000000 + 41140118527080) * 1000000000000000 + 872121409822171) * 1000000000000000 + 321592113676360)
def v11_2 : W := ((((16070092947 * 1000000000000000 + 671736290325231) * 1000000000000000 + 910293385844555) * 1000000000000000 + 686010477862863) * 1000000000000000 + 111833868599440)
def v11_3 : W := ((((27610363302 * 1000000000000000 + 954884757192896) * 1000000000000000 + 665029034491929) * 1000000000000000 + 837642657014869) * 1000000000000000 + 663601515448576)
def v11_4 : W := ((((30414696652 * 1000000000000000 + 500008082646740) * 1000000000000000 + 951249905056549) * 1000000000000000 + 343822925594769) * 1000000000000000 + 639684587164160)
def v11_5 : W := ((((51775746606 * 1000000000000000 + 525173686251637) * 1000000000000000 + 375982076555848) * 1000000000000000 + 779477458542211) * 1000000000000000 + 855751084769280)
def v11_6 : W := ((((173851322032 * 1000000000000000 + 73991535742271) * 1000000000000000 + 980751797056562) * 1000000000000000 + 93998694421454) * 1000000000000000 + 982185149334561)
def v11_7 : W := ((((292057317215 * 1000000000000000 + 87326516898175) * 1000000000000000 + 359492434490434) * 1000000000000000 + 255131213468450) * 1000000000000000 + 243727087181860)
def v11_8 : W := (((((((37576 * 1000000000000000 + 609653369826010) * 1000000000000000 + 916528610638822) * 1000000000000000 + 160701437092549) * 1000000000000000 + 28647430056658) * 1000000000000000 + 875626205057840) * 1000000000000000 + 350123864371275) * 1000000000000000 + 273566128439548)
def v11_9 : W := (((((((5038531542382 * 1000000000000000 + 220346639901327) * 1000000000000000 + 308925263176008) * 1000000000000000 + 594392275562734) * 1000000000000000 + 761400272348760) * 1000000000000000 + 621933851711186) * 1000000000000000 + 751399125635831) * 1000000000000000 + 112254100660252)
def v11_10 : W := ((((((((10 * 1000000000000000 + 323960971223198) * 1000000000000000 + 400420770589182) * 1000000000000000 + 52165711259085) * 1000000000000000 + 546213078275664) * 1000000000000000 + 967626279605253) * 1000000000000000 + 647383940912003) * 1000000000000000 + 610050002841696) * 1000000000000000 + 290109433648291)
def v11_11 : W := ((((((((10 * 1000000000000000 + 328994587134436) * 1000000000000000 + 418967145379664) * 1000000000000000 + 966666834100097) * 1000000000000000 + 937510611455238) * 1000000000000000 + 974306516808407) * 1000000000000000 + 756483299909859) * 1000000000000000 + 297471921663551) * 1000000000000000 + 578153503080664)
def v11_12 : W := ((((((((10 * 1000000000000000 + 328994587134436) * 1000000000000000 + 418967145379664) * 1000000000000000 + 966666834100097) * 1000000000000000 + 937786598679506) * 1000000000000000 + 389896743381351) * 1000000000000000 + 205682348555737) * 1000000000000000 + 866592657269138) * 1000000000000000 + 710046721663084)
def v11_13 : W := ((((((((10 * 1000000000000000 + 328994587134436) * 1000000000000000 + 418967145379664) * 1000000000000000 + 966666834100097) * 1000000000000000 + 937788863590391) * 1000000000000000 + 208057359003739) * 1000000000000000 + 74835615873212) * 1000000000000000 + 680481725309830) * 1000000000000000 + 500288476586164)
def v11_14 : W := ((((((((10 * 1000000000000000 + 328994587134436) * 1000000000000000 + 418967145379664) * 1000000000000000 + 966666834100097) * 1000000000000000 + 937802668772454) * 1000000000000000 + 61633033706583) * 1000000000000000 + 115975734400293) * 1000000000000000 + 552603135132001) * 1000000000000000 + 821880590262524)
def v11_15 : W := ((((((((10820164 * 1000000000000000 + 97163714280842) * 1000000000000000 + 817747401767802) * 1000000000000000 + 903036251596404) * 1000000000000000 + 512931210655402) * 1000000000000000 + 158928458677152) * 1000000000000000 + 240843133405413) * 1000000000000000 + 971065069888842) * 1000000000000000 + 853579447344896)
def v11_16 : W := ((((((((10820174 * 1000000000000000 + 426158301377702) * 1000000000000000 + 627061177321456) * 1000000000000000 + 953174475057680) * 1000000000000000 + 290032442335307) * 1000000000000000 + 191914062327076) * 1000000000000000 + 481192662747867) * 1000000000000000 + 173544340649569) * 1000000000000000 + 401893909167872)
def v11_17 : W := ((((((((10820174 * 1000000000000000 + 426158301415279) * 1000000000000000 + 236714547147467) * 1000000000000000 + 869703085696502) * 1000000000000000 + 450733879427856) * 1000000000000000 + 220561492383735) * 1000000000000000 + 356818867805707) * 1000000000000000 + 523668205020844) * 1000000000000000 + 675460037607420)
def v11_18 : W := ((((((((5672882194171 * 1000000000000000 + 187207613066564) * 1000000000000000 + 958549526614029) * 1000000000000000 + 479004197370483) * 1000000000000000 + 753039061384891) * 1000000000000000 + 535268886348479) * 1000000000000000 + 207875392201713) * 1000000000000000 + 754811209324714) * 1000000000000000 + 804263099309059)
def v11_19 : W := ((((((((5672882194181 * 1000000000000000 + 511163668658619) * 1000000000000000 + 157170032092367) * 1000000000000000 + 136745768294573) * 1000000000000000 + 96449454594610) * 1000000000000000 + 835501647706301) * 1000000000000000 + 701917274890820) * 1000000000000000 + 556015218820885) * 1000000000000000 + 513889588911331)
def v11_20 : W := ((((((((5672882194181 * 1000000000000000 + 516202200201001) * 1000000000000000 + 377516671993694) * 1000000000000000 + 445671031470581) * 1000000000000000 + 690841730157345) * 1000000000000000 + 596901920055062) * 1000000000000000 + 323851126602007) * 1000000000000000 + 307414344456716) * 1000000000000000 + 626143689571583)
def v11_21 : W := (((((((((5 * 1000000000000000 + 809031377662026) * 1000000000000000 + 359222094568448) * 1000000000000000 + 733022546872324) * 1000000000000000 + 554788852653302) * 1000000000000000 + 304140577600319) * 1000000000000000 + 466504151348738) * 1000000000000000 + 942645190108555) * 1000000000000000 + 576373314084083) * 1000000000000000 + 404188677645349)
def v11_22 : W := (((((((((5 * 1000000000000000 + 814709783534114) * 1000000000000000 + 131735157417875) * 1000000000000000 + 855868035162990) * 1000000000000000 + 817397470678719) * 1000000000000000 + 709372158071549) * 1000000000000000 + 361695224658211) * 1000000000000000 + 244435526186096) * 1000000000000000 + 584238504737227) * 1000000000000000 + 295939396520264)
def v11_23 : W := (((((((((24382712 * 1000000000000000 + 95545637358047) * 1000000000000000 + 707519219461679) * 1000000000000000 + 248520540591453) * 1000000000000000 + 799725411019782) * 1000000000000000 + 717083015729355) * 1000000000000000 + 880115923610799) * 1000000000000000 + 217144034038114) * 1000000000000000 + 530998754768671) * 1000000000000000 + 824595207660581)
def v11_24 : W := (((((((((24388654 * 1000000000000000 + 734633894942813) * 1000000000000000 + 603963168648659) * 1000000000000000 + 624648211703933) * 1000000000000000 + 537558208441554) * 1000000000000000 + 810894950695948) * 1000000000000000 + 599262403709054) * 1000000000000000 + 413112162272982) * 1000000000000000 + 817379914084137) * 1000000000000000 + 811763108549266)
def v11_25 : W := (((((((((24388654 * 1000000000000000 + 734633894942823) * 1000000000000000 + 932957755783096) * 1000000000000000 + 43615357083598) * 1000000000000000 + 504225042541652) * 1000000000000000 + 748681549375454) * 1000000000000000 + 989159147090405) * 1000000000000000 + 618794510828720) * 1000000000000000 + 683972571353276) * 1000000000000000 + 521809830212350)
def v11_26 : W := (((((((((24388660 * 1000000000000000 + 543665272604839) * 1000000000000000 + 963185263217108) * 1000000000000000 + 357670758576258) * 1000000000000000 + 92347061094857) * 1000000000000000 + 115035528296268) * 1000000000000000 + 65766555057793) * 1000000000000000 + 355757352381538) * 1000000000000000 + 393753228168221) * 1000000000000000 + 215951786194615)
def v11_27 : W := (((((((((24388660 * 1000000000000000 + 549343678476927) * 1000000000000000 + 735698326066535) * 1000000000000000 + 480516246866924) * 1000000000000000 + 354955679120274) * 1000000000000000 + 520215333020891) * 1000000000000000 + 435783942115628) * 1000000000000000 + 281565611903230) * 1000000000000000 + 622140960279153) * 1000000000000000 + 251951420300250)
def sn11_1 : List W := [v11_14,v11_16,v11_20,v11_22,v11_23,v11_24]
def hn11_1 : List (List W) := []
def cn11_1 : List (List W) := candidates 6 sn11_1
def sn11_2 : List W := [v11_14,v11_16,v11_19,v11_20,v11_22,v11_23,v11_24]
def hn11_2 : List (List W) := []
def cn11_2 : List (List W) := candidates 6 sn11_2
def sn11_3 : List W := [v11_14,v11_16,v11_18,v11_22,v11_23,v11_24]
def hn11_3 : List (List W) := []
def cn11_3 : List (List W) := candidates 6 sn11_3
def sn11_4 : List W := [v11_14,v11_16,v11_18,v11_19,v11_22,v11_23,v11_24]
def hn11_4 : List (List W) := []
def cn11_4 : List (List W) := candidates 6 sn11_4
def sn11_5 : List W := [v11_9,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_5 : List (List W) := []
def cn11_5 : List (List W) := candidates 6 sn11_5
def sn11_6 : List W := [v11_6,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_6 : List (List W) := []
def cn11_6 : List (List W) := candidates 6 sn11_6
def sn11_7 : List W := [v11_10,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_7 : List (List W) := []
def cn11_7 : List (List W) := candidates 6 sn11_7
def sn11_8 : List W := [v11_0,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_8 : List (List W) := []
def cn11_8 : List (List W) := candidates 6 sn11_8
def sn11_9 : List W := [v11_14,v11_17,v11_19,v11_22,v11_23,v11_24]
def hn11_9 : List (List W) := []
def cn11_9 : List (List W) := candidates 6 sn11_9
def sn11_10 : List W := [v11_14,v11_16,v11_17,v11_19,v11_22,v11_23,v11_24]
def hn11_10 : List (List W) := []
def cn11_10 : List (List W) := candidates 6 sn11_10
def sn11_11 : List W := [v11_8,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_11 : List (List W) := []
def cn11_11 : List (List W) := candidates 6 sn11_11
def sn11_12 : List W := [v11_14,v11_15,v11_19,v11_22,v11_23,v11_24]
def hn11_12 : List (List W) := []
def cn11_12 : List (List W) := candidates 6 sn11_12
def sn11_13 : List W := [v11_7,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_13 : List (List W) := []
def cn11_13 : List (List W) := candidates 6 sn11_13
def sn11_14 : List W := [v11_11,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_14 : List (List W) := []
def cn11_14 : List (List W) := candidates 6 sn11_14
def sn11_15 : List W := [v11_1,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_15 : List (List W) := []
def cn11_15 : List (List W) := candidates 6 sn11_15
def sn11_16 : List W := [v11_13,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_16 : List (List W) := []
def cn11_16 : List (List W) := candidates 6 sn11_16
def sn11_17 : List W := [v11_2,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_17 : List (List W) := []
def cn11_17 : List (List W) := candidates 6 sn11_17
def sn11_18 : List W := [v11_14,v11_16,v11_19,v11_22,v11_23,v11_24,v11_25]
def hn11_18 : List (List W) := []
def cn11_18 : List (List W) := candidates 6 sn11_18
def sn11_19 : List W := [v11_12,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_19 : List (List W) := []
def cn11_19 : List (List W) := candidates 6 sn11_19
def sn11_20 : List W := [v11_3,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_20 : List (List W) := []
def cn11_20 : List (List W) := candidates 6 sn11_20
def sn11_21 : List W := [v11_4,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_21 : List (List W) := []
def cn11_21 : List (List W) := candidates 6 sn11_21
def sn11_22 : List W := [v11_14,v11_16,v11_19,v11_22,v11_24,v11_26]
def hn11_22 : List (List W) := []
def cn11_22 : List (List W) := candidates 6 sn11_22
def sn11_23 : List W := [v11_14,v11_16,v11_19,v11_22,v11_23,v11_24,v11_26]
def hn11_23 : List (List W) := []
def cn11_23 : List (List W) := candidates 6 sn11_23
def sn11_24 : List W := [v11_14,v11_16,v11_19,v11_21,v11_22,v11_24]
def hn11_24 : List (List W) := []
def cn11_24 : List (List W) := candidates 6 sn11_24
def sn11_25 : List W := [v11_14,v11_16,v11_19,v11_21,v11_22,v11_23,v11_24]
def hn11_25 : List (List W) := []
def cn11_25 : List (List W) := candidates 6 sn11_25
def sn11_26 : List W := [v11_5,v11_14,v11_16,v11_19,v11_22,v11_23,v11_24]
def hn11_26 : List (List W) := []
def cn11_26 : List (List W) := candidates 6 sn11_26
def sn11_27 : List W := [v11_14,v11_16,v11_19,v11_22,v11_23,v11_24,v11_27]
def hn11_27 : List (List W) := []
def cn11_27 : List (List W) := candidates 6 sn11_27
def hn11_0 : List (List W) := [sn11_1,sn11_2,sn11_3,sn11_4,sn11_5,sn11_6,sn11_7,sn11_8,sn11_9,sn11_10,sn11_11,sn11_12,sn11_13,sn11_14,sn11_15,sn11_16,sn11_17,sn11_18,sn11_19,sn11_20,sn11_21,sn11_22,sn11_23,sn11_24,sn11_25,sn11_26,sn11_27]
def cn11_0 : List (List W) := candidates 7 rows11
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_0 : ((cn11_1.drop 0).take 1).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_1 : ((cn11_1.drop 1).take 1).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_2 : ((cn11_1.drop 2).take 2).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_3 : ((cn11_1.drop 4).take 9).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_4 : ((cn11_1.drop 13).take 6).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_5 : ((cn11_1.drop 19).take 9).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_6 : ((cn11_1.drop 28).take 15).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_7 : ((cn11_1.drop 43).take 8).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_8 : ((cn11_1.drop 51).take 1).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_9 : ((cn11_1.drop 52).take 8).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_10 : ((cn11_1.drop 60).take 10).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_11 : ((cn11_1.drop 70).take 1).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_1_12 : ((cn11_1.drop 71).take 4).all (goodChild 6 hn11_1) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_1 : dead 7 sn11_1 := by
  apply dead_split_checked 6 sn11_1 hn11_1 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_1 (goodChild 6 hn11_1) 0 1 bn11_1_0 (scan_block cn11_1 (goodChild 6 hn11_1) 1 1 bn11_1_1 (scan_block cn11_1 (goodChild 6 hn11_1) 2 2 bn11_1_2 (scan_block cn11_1 (goodChild 6 hn11_1) 4 9 bn11_1_3 (scan_block cn11_1 (goodChild 6 hn11_1) 13 6 bn11_1_4 (scan_block cn11_1 (goodChild 6 hn11_1) 19 9 bn11_1_5 (scan_block cn11_1 (goodChild 6 hn11_1) 28 15 bn11_1_6 (scan_block cn11_1 (goodChild 6 hn11_1) 43 8 bn11_1_7 (scan_block cn11_1 (goodChild 6 hn11_1) 51 1 bn11_1_8 (scan_block cn11_1 (goodChild 6 hn11_1) 52 8 bn11_1_9 (scan_block cn11_1 (goodChild 6 hn11_1) 60 10 bn11_1_10 (scan_block cn11_1 (goodChild 6 hn11_1) 70 1 bn11_1_11 (scan_block cn11_1 (goodChild 6 hn11_1) 71 4 bn11_1_12 (by decide +kernel))))))))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_2_0 : ((cn11_2.drop 0).take 2).all (goodChild 6 hn11_2) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_2_1 : ((cn11_2.drop 2).take 27).all (goodChild 6 hn11_2) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_2_2 : ((cn11_2.drop 29).take 13).all (goodChild 6 hn11_2) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_2_3 : ((cn11_2.drop 42).take 6).all (goodChild 6 hn11_2) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_2_4 : ((cn11_2.drop 48).take 1).all (goodChild 6 hn11_2) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_2_5 : ((cn11_2.drop 49).take 13).all (goodChild 6 hn11_2) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_2 : dead 7 sn11_2 := by
  apply dead_split_checked 6 sn11_2 hn11_2 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_2 (goodChild 6 hn11_2) 0 2 bn11_2_0 (scan_block cn11_2 (goodChild 6 hn11_2) 2 27 bn11_2_1 (scan_block cn11_2 (goodChild 6 hn11_2) 29 13 bn11_2_2 (scan_block cn11_2 (goodChild 6 hn11_2) 42 6 bn11_2_3 (scan_block cn11_2 (goodChild 6 hn11_2) 48 1 bn11_2_4 (scan_block cn11_2 (goodChild 6 hn11_2) 49 13 bn11_2_5 (by decide +kernel)))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_3_0 : ((cn11_3.drop 0).take 21).all (goodChild 6 hn11_3) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_3_1 : ((cn11_3.drop 21).take 43).all (goodChild 6 hn11_3) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_3 : dead 7 sn11_3 := by
  apply dead_split_checked 6 sn11_3 hn11_3 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_3 (goodChild 6 hn11_3) 0 21 bn11_3_0 (scan_block cn11_3 (goodChild 6 hn11_3) 21 43 bn11_3_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_4_0 : ((cn11_4.drop 0).take 42).all (goodChild 6 hn11_4) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_4_1 : ((cn11_4.drop 42).take 7).all (goodChild 6 hn11_4) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_4 : dead 7 sn11_4 := by
  apply dead_split_checked 6 sn11_4 hn11_4 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_4 (goodChild 6 hn11_4) 0 42 bn11_4_0 (scan_block cn11_4 (goodChild 6 hn11_4) 42 7 bn11_4_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_5_0 : ((cn11_5.drop 0).take 27).all (goodChild 6 hn11_5) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_5_1 : ((cn11_5.drop 27).take 17).all (goodChild 6 hn11_5) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_5 : dead 7 sn11_5 := by
  apply dead_split_checked 6 sn11_5 hn11_5 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_5 (goodChild 6 hn11_5) 0 27 bn11_5_0 (scan_block cn11_5 (goodChild 6 hn11_5) 27 17 bn11_5_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_6_0 : ((cn11_6.drop 0).take 25).all (goodChild 6 hn11_6) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_6_1 : ((cn11_6.drop 25).take 21).all (goodChild 6 hn11_6) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_6_2 : ((cn11_6.drop 46).take 12).all (goodChild 6 hn11_6) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_6 : dead 7 sn11_6 := by
  apply dead_split_checked 6 sn11_6 hn11_6 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_6 (goodChild 6 hn11_6) 0 25 bn11_6_0 (scan_block cn11_6 (goodChild 6 hn11_6) 25 21 bn11_6_1 (scan_block cn11_6 (goodChild 6 hn11_6) 46 12 bn11_6_2 (by decide +kernel))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_7_0 : ((cn11_7.drop 0).take 31).all (goodChild 6 hn11_7) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_7_1 : ((cn11_7.drop 31).take 15).all (goodChild 6 hn11_7) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_7 : dead 7 sn11_7 := by
  apply dead_split_checked 6 sn11_7 hn11_7 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_7 (goodChild 6 hn11_7) 0 31 bn11_7_0 (scan_block cn11_7 (goodChild 6 hn11_7) 31 15 bn11_7_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_8_0 : ((cn11_8.drop 0).take 28).all (goodChild 6 hn11_8) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_8_1 : ((cn11_8.drop 28).take 22).all (goodChild 6 hn11_8) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_8 : dead 7 sn11_8 := by
  apply dead_split_checked 6 sn11_8 hn11_8 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_8 (goodChild 6 hn11_8) 0 28 bn11_8_0 (scan_block cn11_8 (goodChild 6 hn11_8) 28 22 bn11_8_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_9_0 : ((cn11_9.drop 0).take 5).all (goodChild 6 hn11_9) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_9_1 : ((cn11_9.drop 5).take 1).all (goodChild 6 hn11_9) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_9_2 : ((cn11_9.drop 6).take 1).all (goodChild 6 hn11_9) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_9_3 : ((cn11_9.drop 7).take 2).all (goodChild 6 hn11_9) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_9_4 : ((cn11_9.drop 9).take 10).all (goodChild 6 hn11_9) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_9_5 : ((cn11_9.drop 19).take 7).all (goodChild 6 hn11_9) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_9_6 : ((cn11_9.drop 26).take 11).all (goodChild 6 hn11_9) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_9_7 : ((cn11_9.drop 37).take 16).all (goodChild 6 hn11_9) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_9_8 : ((cn11_9.drop 53).take 15).all (goodChild 6 hn11_9) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_9_9 : ((cn11_9.drop 68).take 4).all (goodChild 6 hn11_9) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_9_10 : ((cn11_9.drop 72).take 1).all (goodChild 6 hn11_9) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_9 : dead 7 sn11_9 := by
  apply dead_split_checked 6 sn11_9 hn11_9 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_9 (goodChild 6 hn11_9) 0 5 bn11_9_0 (scan_block cn11_9 (goodChild 6 hn11_9) 5 1 bn11_9_1 (scan_block cn11_9 (goodChild 6 hn11_9) 6 1 bn11_9_2 (scan_block cn11_9 (goodChild 6 hn11_9) 7 2 bn11_9_3 (scan_block cn11_9 (goodChild 6 hn11_9) 9 10 bn11_9_4 (scan_block cn11_9 (goodChild 6 hn11_9) 19 7 bn11_9_5 (scan_block cn11_9 (goodChild 6 hn11_9) 26 11 bn11_9_6 (scan_block cn11_9 (goodChild 6 hn11_9) 37 16 bn11_9_7 (scan_block cn11_9 (goodChild 6 hn11_9) 53 15 bn11_9_8 (scan_block cn11_9 (goodChild 6 hn11_9) 68 4 bn11_9_9 (scan_block cn11_9 (goodChild 6 hn11_9) 72 1 bn11_9_10 (by decide +kernel))))))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_10_0 : ((cn11_10.drop 0).take 14).all (goodChild 6 hn11_10) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_10_1 : ((cn11_10.drop 14).take 24).all (goodChild 6 hn11_10) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_10_2 : ((cn11_10.drop 38).take 20).all (goodChild 6 hn11_10) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_10 : dead 7 sn11_10 := by
  apply dead_split_checked 6 sn11_10 hn11_10 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_10 (goodChild 6 hn11_10) 0 14 bn11_10_0 (scan_block cn11_10 (goodChild 6 hn11_10) 14 24 bn11_10_1 (scan_block cn11_10 (goodChild 6 hn11_10) 38 20 bn11_10_2 (by decide +kernel))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_11_0 : ((cn11_11.drop 0).take 31).all (goodChild 6 hn11_11) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_11_1 : ((cn11_11.drop 31).take 13).all (goodChild 6 hn11_11) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_11 : dead 7 sn11_11 := by
  apply dead_split_checked 6 sn11_11 hn11_11 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_11 (goodChild 6 hn11_11) 0 31 bn11_11_0 (scan_block cn11_11 (goodChild 6 hn11_11) 31 13 bn11_11_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_12_0 : ((cn11_12.drop 0).take 21).all (goodChild 6 hn11_12) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_12_1 : ((cn11_12.drop 21).take 43).all (goodChild 6 hn11_12) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_12 : dead 7 sn11_12 := by
  apply dead_split_checked 6 sn11_12 hn11_12 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_12 (goodChild 6 hn11_12) 0 21 bn11_12_0 (scan_block cn11_12 (goodChild 6 hn11_12) 21 43 bn11_12_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_13_0 : ((cn11_13.drop 0).take 20).all (goodChild 6 hn11_13) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_13_1 : ((cn11_13.drop 20).take 17).all (goodChild 6 hn11_13) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_13_2 : ((cn11_13.drop 37).take 11).all (goodChild 6 hn11_13) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_13_3 : ((cn11_13.drop 48).take 5).all (goodChild 6 hn11_13) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_13 : dead 7 sn11_13 := by
  apply dead_split_checked 6 sn11_13 hn11_13 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_13 (goodChild 6 hn11_13) 0 20 bn11_13_0 (scan_block cn11_13 (goodChild 6 hn11_13) 20 17 bn11_13_1 (scan_block cn11_13 (goodChild 6 hn11_13) 37 11 bn11_13_2 (scan_block cn11_13 (goodChild 6 hn11_13) 48 5 bn11_13_3 (by decide +kernel)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_14_0 : ((cn11_14.drop 0).take 30).all (goodChild 6 hn11_14) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_14_1 : ((cn11_14.drop 30).take 15).all (goodChild 6 hn11_14) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_14 : dead 7 sn11_14 := by
  apply dead_split_checked 6 sn11_14 hn11_14 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_14 (goodChild 6 hn11_14) 0 30 bn11_14_0 (scan_block cn11_14 (goodChild 6 hn11_14) 30 15 bn11_14_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_15_0 : ((cn11_15.drop 0).take 23).all (goodChild 6 hn11_15) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_15_1 : ((cn11_15.drop 23).take 16).all (goodChild 6 hn11_15) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_15_2 : ((cn11_15.drop 39).take 10).all (goodChild 6 hn11_15) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_15_3 : ((cn11_15.drop 49).take 2).all (goodChild 6 hn11_15) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_15 : dead 7 sn11_15 := by
  apply dead_split_checked 6 sn11_15 hn11_15 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_15 (goodChild 6 hn11_15) 0 23 bn11_15_0 (scan_block cn11_15 (goodChild 6 hn11_15) 23 16 bn11_15_1 (scan_block cn11_15 (goodChild 6 hn11_15) 39 10 bn11_15_2 (scan_block cn11_15 (goodChild 6 hn11_15) 49 2 bn11_15_3 (by decide +kernel)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_16_0 : ((cn11_16.drop 0).take 28).all (goodChild 6 hn11_16) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_16_1 : ((cn11_16.drop 28).take 17).all (goodChild 6 hn11_16) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_16 : dead 7 sn11_16 := by
  apply dead_split_checked 6 sn11_16 hn11_16 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_16 (goodChild 6 hn11_16) 0 28 bn11_16_0 (scan_block cn11_16 (goodChild 6 hn11_16) 28 17 bn11_16_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_17_0 : ((cn11_17.drop 0).take 32).all (goodChild 6 hn11_17) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_17_1 : ((cn11_17.drop 32).take 16).all (goodChild 6 hn11_17) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_17 : dead 7 sn11_17 := by
  apply dead_split_checked 6 sn11_17 hn11_17 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_17 (goodChild 6 hn11_17) 0 32 bn11_17_0 (scan_block cn11_17 (goodChild 6 hn11_17) 32 16 bn11_17_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_18_0 : ((cn11_18.drop 0).take 24).all (goodChild 6 hn11_18) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_18_1 : ((cn11_18.drop 24).take 21).all (goodChild 6 hn11_18) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_18 : dead 7 sn11_18 := by
  apply dead_split_checked 6 sn11_18 hn11_18 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_18 (goodChild 6 hn11_18) 0 24 bn11_18_0 (scan_block cn11_18 (goodChild 6 hn11_18) 24 21 bn11_18_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_19_0 : ((cn11_19.drop 0).take 25).all (goodChild 6 hn11_19) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_19_1 : ((cn11_19.drop 25).take 22).all (goodChild 6 hn11_19) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_19_2 : ((cn11_19.drop 47).take 1).all (goodChild 6 hn11_19) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_19 : dead 7 sn11_19 := by
  apply dead_split_checked 6 sn11_19 hn11_19 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_19 (goodChild 6 hn11_19) 0 25 bn11_19_0 (scan_block cn11_19 (goodChild 6 hn11_19) 25 22 bn11_19_1 (scan_block cn11_19 (goodChild 6 hn11_19) 47 1 bn11_19_2 (by decide +kernel))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_20_0 : ((cn11_20.drop 0).take 31).all (goodChild 6 hn11_20) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_20_1 : ((cn11_20.drop 31).take 21).all (goodChild 6 hn11_20) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_20 : dead 7 sn11_20 := by
  apply dead_split_checked 6 sn11_20 hn11_20 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_20 (goodChild 6 hn11_20) 0 31 bn11_20_0 (scan_block cn11_20 (goodChild 6 hn11_20) 31 21 bn11_20_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_21_0 : ((cn11_21.drop 0).take 28).all (goodChild 6 hn11_21) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_21_1 : ((cn11_21.drop 28).take 22).all (goodChild 6 hn11_21) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_21 : dead 7 sn11_21 := by
  apply dead_split_checked 6 sn11_21 hn11_21 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_21 (goodChild 6 hn11_21) 0 28 bn11_21_0 (scan_block cn11_21 (goodChild 6 hn11_21) 28 22 bn11_21_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_22_0 : ((cn11_22.drop 0).take 7).all (goodChild 6 hn11_22) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_22_1 : ((cn11_22.drop 7).take 1).all (goodChild 6 hn11_22) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_22_2 : ((cn11_22.drop 8).take 11).all (goodChild 6 hn11_22) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_22_3 : ((cn11_22.drop 19).take 27).all (goodChild 6 hn11_22) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_22_4 : ((cn11_22.drop 46).take 11).all (goodChild 6 hn11_22) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_22_5 : ((cn11_22.drop 57).take 13).all (goodChild 6 hn11_22) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_22 : dead 7 sn11_22 := by
  apply dead_split_checked 6 sn11_22 hn11_22 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_22 (goodChild 6 hn11_22) 0 7 bn11_22_0 (scan_block cn11_22 (goodChild 6 hn11_22) 7 1 bn11_22_1 (scan_block cn11_22 (goodChild 6 hn11_22) 8 11 bn11_22_2 (scan_block cn11_22 (goodChild 6 hn11_22) 19 27 bn11_22_3 (scan_block cn11_22 (goodChild 6 hn11_22) 46 11 bn11_22_4 (scan_block cn11_22 (goodChild 6 hn11_22) 57 13 bn11_22_5 (by decide +kernel)))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_23_0 : ((cn11_23.drop 0).take 22).all (goodChild 6 hn11_23) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_23_1 : ((cn11_23.drop 22).take 28).all (goodChild 6 hn11_23) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_23_2 : ((cn11_23.drop 50).take 7).all (goodChild 6 hn11_23) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_23 : dead 7 sn11_23 := by
  apply dead_split_checked 6 sn11_23 hn11_23 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_23 (goodChild 6 hn11_23) 0 22 bn11_23_0 (scan_block cn11_23 (goodChild 6 hn11_23) 22 28 bn11_23_1 (scan_block cn11_23 (goodChild 6 hn11_23) 50 7 bn11_23_2 (by decide +kernel))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_24_0 : ((cn11_24.drop 0).take 21).all (goodChild 6 hn11_24) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_24_1 : ((cn11_24.drop 21).take 43).all (goodChild 6 hn11_24) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_24 : dead 7 sn11_24 := by
  apply dead_split_checked 6 sn11_24 hn11_24 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_24 (goodChild 6 hn11_24) 0 21 bn11_24_0 (scan_block cn11_24 (goodChild 6 hn11_24) 21 43 bn11_24_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_25_0 : ((cn11_25.drop 0).take 39).all (goodChild 6 hn11_25) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_25_1 : ((cn11_25.drop 39).take 10).all (goodChild 6 hn11_25) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_25 : dead 7 sn11_25 := by
  apply dead_split_checked 6 sn11_25 hn11_25 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_25 (goodChild 6 hn11_25) 0 39 bn11_25_0 (scan_block cn11_25 (goodChild 6 hn11_25) 39 10 bn11_25_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_26_0 : ((cn11_26.drop 0).take 29).all (goodChild 6 hn11_26) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_26_1 : ((cn11_26.drop 29).take 19).all (goodChild 6 hn11_26) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_26 : dead 7 sn11_26 := by
  apply dead_split_checked 6 sn11_26 hn11_26 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_26 (goodChild 6 hn11_26) 0 29 bn11_26_0 (scan_block cn11_26 (goodChild 6 hn11_26) 29 19 bn11_26_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_27_0 : ((cn11_27.drop 0).take 37).all (goodChild 6 hn11_27) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_27_1 : ((cn11_27.drop 37).take 9).all (goodChild 6 hn11_27) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_27 : dead 7 sn11_27 := by
  apply dead_split_checked 6 sn11_27 hn11_27 (by decide +kernel) (by decide +kernel)
  · exact all_dead_nil 6
  · exact (scan_block cn11_27 (goodChild 6 hn11_27) 0 37 bn11_27_0 (scan_block cn11_27 (goodChild 6 hn11_27) 37 9 bn11_27_1 (by decide +kernel)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_0 : ((cn11_0.drop 0).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_1 : ((cn11_0.drop 1).take 6).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_2 : ((cn11_0.drop 7).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_3 : ((cn11_0.drop 8).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_4 : ((cn11_0.drop 9).take 2).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_5 : ((cn11_0.drop 11).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_6 : ((cn11_0.drop 12).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_7 : ((cn11_0.drop 13).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_8 : ((cn11_0.drop 14).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_9 : ((cn11_0.drop 15).take 2).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_10 : ((cn11_0.drop 17).take 2).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_11 : ((cn11_0.drop 19).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_12 : ((cn11_0.drop 20).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_13 : ((cn11_0.drop 21).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_14 : ((cn11_0.drop 22).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_15 : ((cn11_0.drop 23).take 4).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_16 : ((cn11_0.drop 27).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_17 : ((cn11_0.drop 28).take 3).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_18 : ((cn11_0.drop 31).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_19 : ((cn11_0.drop 32).take 3).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_20 : ((cn11_0.drop 35).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_21 : ((cn11_0.drop 36).take 3).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_22 : ((cn11_0.drop 39).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_23 : ((cn11_0.drop 40).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_24 : ((cn11_0.drop 41).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_25 : ((cn11_0.drop 42).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_26 : ((cn11_0.drop 43).take 2).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_27 : ((cn11_0.drop 45).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_28 : ((cn11_0.drop 46).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_29 : ((cn11_0.drop 47).take 2).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_30 : ((cn11_0.drop 49).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_31 : ((cn11_0.drop 50).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_32 : ((cn11_0.drop 51).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_33 : ((cn11_0.drop 52).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_34 : ((cn11_0.drop 53).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_35 : ((cn11_0.drop 54).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_36 : ((cn11_0.drop 55).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_37 : ((cn11_0.drop 56).take 5).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_38 : ((cn11_0.drop 61).take 3).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_39 : ((cn11_0.drop 64).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bn11_0_40 : ((cn11_0.drop 65).take 1).all (goodChild 7 hn11_0) = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem n11_0 : dead 8 rows11 := by
  apply dead_split_checked 7 rows11 hn11_0 (by decide +kernel) (by decide +kernel)
  · exact all_dead_cons n11_1 (all_dead_cons n11_2 (all_dead_cons n11_3 (all_dead_cons n11_4 (all_dead_cons n11_5 (all_dead_cons n11_6 (all_dead_cons n11_7 (all_dead_cons n11_8 (all_dead_cons n11_9 (all_dead_cons n11_10 (all_dead_cons n11_11 (all_dead_cons n11_12 (all_dead_cons n11_13 (all_dead_cons n11_14 (all_dead_cons n11_15 (all_dead_cons n11_16 (all_dead_cons n11_17 (all_dead_cons n11_18 (all_dead_cons n11_19 (all_dead_cons n11_20 (all_dead_cons n11_21 (all_dead_cons n11_22 (all_dead_cons n11_23 (all_dead_cons n11_24 (all_dead_cons n11_25 (all_dead_cons n11_26 (all_dead_cons n11_27 (all_dead_nil 7)))))))))))))))))))))))))))
  · exact (scan_block cn11_0 (goodChild 7 hn11_0) 0 1 bn11_0_0 (scan_block cn11_0 (goodChild 7 hn11_0) 1 6 bn11_0_1 (scan_block cn11_0 (goodChild 7 hn11_0) 7 1 bn11_0_2 (scan_block cn11_0 (goodChild 7 hn11_0) 8 1 bn11_0_3 (scan_block cn11_0 (goodChild 7 hn11_0) 9 2 bn11_0_4 (scan_block cn11_0 (goodChild 7 hn11_0) 11 1 bn11_0_5 (scan_block cn11_0 (goodChild 7 hn11_0) 12 1 bn11_0_6 (scan_block cn11_0 (goodChild 7 hn11_0) 13 1 bn11_0_7 (scan_block cn11_0 (goodChild 7 hn11_0) 14 1 bn11_0_8 (scan_block cn11_0 (goodChild 7 hn11_0) 15 2 bn11_0_9 (scan_block cn11_0 (goodChild 7 hn11_0) 17 2 bn11_0_10 (scan_block cn11_0 (goodChild 7 hn11_0) 19 1 bn11_0_11 (scan_block cn11_0 (goodChild 7 hn11_0) 20 1 bn11_0_12 (scan_block cn11_0 (goodChild 7 hn11_0) 21 1 bn11_0_13 (scan_block cn11_0 (goodChild 7 hn11_0) 22 1 bn11_0_14 (scan_block cn11_0 (goodChild 7 hn11_0) 23 4 bn11_0_15 (scan_block cn11_0 (goodChild 7 hn11_0) 27 1 bn11_0_16 (scan_block cn11_0 (goodChild 7 hn11_0) 28 3 bn11_0_17 (scan_block cn11_0 (goodChild 7 hn11_0) 31 1 bn11_0_18 (scan_block cn11_0 (goodChild 7 hn11_0) 32 3 bn11_0_19 (scan_block cn11_0 (goodChild 7 hn11_0) 35 1 bn11_0_20 (scan_block cn11_0 (goodChild 7 hn11_0) 36 3 bn11_0_21 (scan_block cn11_0 (goodChild 7 hn11_0) 39 1 bn11_0_22 (scan_block cn11_0 (goodChild 7 hn11_0) 40 1 bn11_0_23 (scan_block cn11_0 (goodChild 7 hn11_0) 41 1 bn11_0_24 (scan_block cn11_0 (goodChild 7 hn11_0) 42 1 bn11_0_25 (scan_block cn11_0 (goodChild 7 hn11_0) 43 2 bn11_0_26 (scan_block cn11_0 (goodChild 7 hn11_0) 45 1 bn11_0_27 (scan_block cn11_0 (goodChild 7 hn11_0) 46 1 bn11_0_28 (scan_block cn11_0 (goodChild 7 hn11_0) 47 2 bn11_0_29 (scan_block cn11_0 (goodChild 7 hn11_0) 49 1 bn11_0_30 (scan_block cn11_0 (goodChild 7 hn11_0) 50 1 bn11_0_31 (scan_block cn11_0 (goodChild 7 hn11_0) 51 1 bn11_0_32 (scan_block cn11_0 (goodChild 7 hn11_0) 52 1 bn11_0_33 (scan_block cn11_0 (goodChild 7 hn11_0) 53 1 bn11_0_34 (scan_block cn11_0 (goodChild 7 hn11_0) 54 1 bn11_0_35 (scan_block cn11_0 (goodChild 7 hn11_0) 55 1 bn11_0_36 (scan_block cn11_0 (goodChild 7 hn11_0) 56 5 bn11_0_37 (scan_block cn11_0 (goodChild 7 hn11_0) 61 3 bn11_0_38 (scan_block cn11_0 (goodChild 7 hn11_0) 64 1 bn11_0_39 (scan_block cn11_0 (goodChild 7 hn11_0) 65 1 bn11_0_40 (by decide +kernel))))))))))))))))))))))))))))))))))))))))))
def essential (ws : List W) := ws.sublists.all fun sub => (cuts sub != -1) || (sub == ws)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem finish_impossible (n : Nat) (ws : List W) (hess : essential ws = true)
    (reject : dead n ws) : ¬ finish ws.toFinset n := by
  classical
  rintro ⟨g,hg,run⟩
  obtain ⟨s,sub,hl⟩ := compress run
  let take := ws.filter (· ∈ s)
  have eq : take.toFinset = s := by
    ext w
    simp only [take,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun h => List.mem_toFinset.mp (sub h)
  have live' : live basicOps g n take.toFinset := eq.symm ▸ hl
  have mask := cuts_full hg live'
  have same := List.all_eq_true.mp hess take (List.mem_sublists.mpr (List.filter_sublist ..))
  simp only [mask,bne_self_eq_false,Bool.false_or,beq_iff_eq] at same
  exact reject g hg (same ▸ live')

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem impossibleRoot {g} (hg : targetSign g) (b : build basicOps g 9 rootRows.toFinset) : False :=
  finish_impossible 8 rows11 (by decide +kernel) n11_0 (deleteLeaf ⟨g,hg,b⟩)
open PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem trueRows : ∀ k : Fin 476, F (fun i => (rootRows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem boundActual (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = F x) : 9 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ rootRows, holds rootRows.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu,.inl rfl⟩)
  obtain ⟨g,hs,run⟩ := compile gs o hg rootRows rootRows.toFinset init (by
    intro k
    let read (w : W) := w[k.val]
    let x (i : Fin 7) : Bool := read (rootRows.getD i.val 0)
    have width : rootRows.length = 7 := rfl
    have same : List.ofFn x = rootRows.map read := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < rootRows.length := by simpa using hj
        simp only [List.getElem_ofFn,List.getElem_map,x,List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt,Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (rootRows.map read) = (~~~goal)[k.val]
    rw [←same,he]
    exact trueRows k)
  have lift {a b : Nat} (le : a ≤ b) (r : build basicOps g a rootRows.toFinset) : build basicOps g b rootRows.toFinset := by
    induction le with
    | refl => exact r
    | step _ ih => exact Or.inl ih
  exact impossibleRoot hs (lift low run)
end PEqualNP.Outside.L_meta_117893.SmallBody.Signed

namespace PEqualNP.Outside.L_meta_117893.SmallResult

open PEqualNP.Outside.L_meta_117893.SmallBody
open PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in

theorem noSavings : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o legal _ computes
  by_cases hasNot : ∃ g ∈ gs, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : Signed.binaryCost gs < gs.length :=
      (List.length_filter_lt_length_iff_exists (p := Signed.isBinary)).mpr ⟨g,mem,by simp [Signed.isBinary,op]⟩
    have lb := Signed.boundActual gs o (fun t ht => legal t ht) (fun x => (computes x).trans (bridge x))
    exact ⟨gates,17,fits,by have n : gates.length = 11 := rfl; omega,exactGates⟩
  · refine ⟨gs,o,fun g hg => ⟨?_,(legal g hg).2⟩,le_rfl,computes⟩
    rcases (legal g hg).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g,hg,h⟩).elim

end PEqualNP.Outside.L_meta_117893.SmallResult

namespace PEqualNP.Outside.L_meta_117893.TwinLift

open PEqualNP.CircuitLowerBounds

def stepG (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map (fun i => ws.getD i false))]

def rewire (r : Nat → Nat) (g : Gate) : Gate := ⟨g.op, g.inputs.map r⟩

theorem foldSim (r : Nat → Nat) (hf : ∀ i, i < 7 → r i < 9)
    (hi : ∀ i, 7 ≤ i → r i = i + 2) (gs : List Gate) (xs ys : List Bool)
    (hlen : ys.length = xs.length + 2) (hmin : 7 ≤ xs.length)
    (hxs : ∀ i, ys.getD (r i) false = xs.getD i false) :
    ∀ i, ((gs.map (rewire r)).foldl stepG ys).getD (r i) false =
      (gs.foldl stepG xs).getD i false := by
  induction gs generalizing xs ys with
  | nil => exact hxs
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hg : (rewire r g).op.eval ((rewire r g).inputs.map (fun j => ys.getD j false)) =
        g.op.eval (g.inputs.map fun i => xs.getD i false) := by
      simp only [rewire, List.map_map, Function.comp_def, hxs]
    apply ih
    · simp [stepG, hlen, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [stepG]; omega
    · intro i
      unfold stepG
      rw [hg]
      by_cases hx : i < xs.length
      · have hy : r i < ys.length := by
          by_cases he : i < 7
          · have := hf i he
            omega
          · rw [hi i (by omega)]
            omega
        rw [List.getD_append _ _ _ _ hy, List.getD_append _ _ _ _ hx, hxs]
      · have he := hi i (by omega)
        rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
        congr 1
        omega

def ren (i : Nat) : Nat := if i < 7 then ([8, 2, 3, 4, 6, 5, 7] : List ℕ).getD i 0 else i + 2

def merged (x : Fin 8 → Bool) : Fin 7 → Bool := ![x 0 || x 1, x 2, x 3, x 4, x 6, x 5, x 7]

def firstGate : Gate := ⟨.or, [0, 1]⟩

theorem renSmall (i : Nat) (hi : i < 7) : ren i < 9 := by
  interval_cases i <;> decide

theorem renBig (i : Nat) (hi : 7 ≤ i) : ren i = i + 2 := by simp [ren, Nat.not_lt.mpr hi]

theorem initMap (x : Fin 8 → Bool) (i : Nat) :
    (stepG (List.ofFn x) firstGate).getD (ren i) false = (List.ofFn (merged x)).getD i false := by
  by_cases h : i < 7
  · interval_cases i <;> simp [stepG, firstGate, GateOp.eval, ren, merged, List.ofFn_succ, List.getD]
  · have he : 7 ≤ i := by omega
    rw [renBig _ he, List.getD_eq_default _ _ (by simp [stepG]; omega),
      List.getD_eq_default _ _ (by simp; omega)]

theorem evalLift (gs : List Gate) (out : Nat) (x : Fin 8 → Bool) :
    Circuit.eval ⟨firstGate :: gs.map (rewire ren), ren out⟩ (List.ofFn x) =
      Circuit.eval ⟨gs, out⟩ (List.ofFn (merged x)) := by
  apply foldSim ren renSmall renBig gs (List.ofFn (merged x)) (stepG (List.ofFn x) firstGate)
  · simp [stepG]
  · simp
  · exact initMap x

theorem basisLift (gs : List Gate)
    (hs : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ firstGate :: gs.map (rewire ren), (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  rintro g (hg : g ∈ _)
  rcases List.mem_cons.1 hg with rfl | h
  · exact ⟨Or.inr rfl, by decide⟩
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.1 h
    simpa [rewire] using hs v hv

end PEqualNP.Outside.L_meta_117893.TwinLift

namespace PEqualNP.Outside.L_meta_117893.Elim
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def negOp : GateOp → Bool
  | .not => true
  | _ => false

def negGate (g : Gate) : Bool := negOp g.op

def oneNeg (gs : List Gate) : Prop :=
  ∀ i j : Fin gs.length, (gs.get i).op = .not → (gs.get j).op = .not → i = j

theorem negGate_iff (g : Gate) : negGate g = true ↔ g.op = .not := by
  rcases g with ⟨o,is⟩
  cases o <;> simp [negGate,negOp]

theorem pairwise_count (gs : List Gate) :
    gs.Pairwise (fun a b => negGate a = true → negGate b ≠ true) ↔ gs.countP negGate ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.pairwise_cons,ih,List.countP_cons]
    by_cases h : negGate g = true
    · simp only [h,true_implies,if_true]
      rw [← List.countP_eq_zero]
      omega
    · simp [h]

theorem oneNeg_count (gs : List Gate) : oneNeg gs ↔ gs.countP negGate ≤ 1 := by
  rw [← pairwise_count,List.pairwise_iff_get]
  constructor
  · intro h i j hij hi hj
    exact (ne_of_lt hij) (h i j ((negGate_iff _).1 hi) ((negGate_iff _).1 hj))
  · intro h i j hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h i j hlt ((negGate_iff _).2 hi) ((negGate_iff _).2 hj)
    · exact h j i hlt ((negGate_iff _).2 hj) ((negGate_iff _).2 hi)

theorem simplify_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

theorem simplify_neg (o : GateOp) (m : ℕ) (ins : List Stat) :
    (simplify o m ins).1.toList.countP negGate ≤ (if negOp o then 1 else 0) := by
  cases h : (simplify o m ins).1 with
  | none => simp
  | some g =>
    have hop := simplify_op o m ins g (by rw [h]; rfl)
    simp [List.countP_cons,negGate,hop]

theorem elim_neg (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    (elim n gs acc).2.countP negGate ≤ acc.2.countP negGate + gs.countP negGate := by
  induction gs generalizing acc with
  | nil => simp [elim]
  | cons g gs ih =>
    rw [elim_cons,List.countP_cons]
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep,List.countP_append,negGate]
    have hs := simplify_neg g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    change (acc.2.countP negGate + (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList.countP negGate) + gs.countP negGate ≤
      acc.2.countP negGate + (gs.countP negGate + if negOp g.op then 1 else 0)
    omega

theorem norm_neg (gs : List Gate) : (gs.map normGate).countP negGate = gs.countP negGate := by
  have e : negGate ∘ normGate = negGate := by
    funext g
    rcases g with ⟨op,i⟩
    cases op <;> rfl
  rw [List.countP_map,e]

theorem gate_elim_one_not (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (C : Circuit) (ok : FanInTwo C) (one : oneNeg C.gates)
    (hev : ∀ x : Fin (n+1) → Bool, C.eval (List.ofFn x) = f x) :
    ∃ D : Circuit, FanInTwo D ∧ oneNeg D.gates ∧ D.gates.length + 1 ≤ C.gates.length ∧
      ∀ y : Fin n → Bool, D.eval (List.ofFn y) = f (Fin.snoc y b) := by
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ C.gates.length := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    have hneg : acc.2.countP negGate ≤ C.gates.countP negGate := by
      have h := elim_neg n gs (initStats n b, [])
      simpa only [hacc,hgs,List.countP_nil,Nat.zero_add,norm_neg] using h
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), (oneNeg_count _).2 (hneg.trans ((oneNeg_count _).1 one)), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.L_meta_117893.Elim

namespace PEqualNP.Outside.L_meta_117893.Permute
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TwinLift

def reorder (y : Fin 8 → Bool) : Fin 8 → Bool := ![y 0, y 7, y 1, y 2, y 3, y 5, y 4, y 6]
def perm (i : ℕ) : ℕ := if i < 8 then ([0, 7, 1, 2, 3, 5, 4, 6] : List ℕ).getD i 0 else i

theorem permSmall (i : ℕ) (h : i < 8) : perm i < 8 := by interval_cases i <;> decide

theorem permBig (i : ℕ) (h : 8 ≤ i) : perm i = i := by simp [perm, Nat.not_lt.mpr h]

theorem sim (gs : List Gate) (xs ys : List Bool) (hlen : ys.length = xs.length)
    (hmin : 8 ≤ xs.length) (hxs : ∀ i, ys.getD (perm i) false = xs.getD i false) :
    ∀ i, ((gs.map (rewire perm)).foldl stepG ys).getD (perm i) false =
      (gs.foldl stepG xs).getD i false := by
  induction gs generalizing xs ys with
  | nil => exact hxs
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hg : (rewire perm g).op.eval ((rewire perm g).inputs.map (fun j => ys.getD j false)) =
        g.op.eval (g.inputs.map fun i => xs.getD i false) := by
      simp only [rewire, List.map_map, Function.comp_def, hxs]
    apply ih
    · simp [stepG, hlen]
    · simp [stepG]; omega
    · intro i
      unfold stepG
      rw [hg]
      by_cases hx : i < xs.length
      · have hy : perm i < ys.length := by
          by_cases he : i < 8
          · have := permSmall i he
            omega
          · rw [permBig i (by omega)]
            omega
        rw [List.getD_append _ _ _ _ hy, List.getD_append _ _ _ _ hx, hxs]
      · have he := permBig i (by omega)
        rw [he, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hlen]

def circuit (gs : List Gate) (o : ℕ) : Circuit := ⟨gs.map (rewire perm), perm o⟩

theorem eval (gs : List Gate) (o : ℕ) (y : Fin 8 → Bool) :
    (circuit gs o).eval (List.ofFn y) = Circuit.eval ⟨gs,o⟩ (List.ofFn (reorder y)) := by
  apply sim gs (List.ofFn (reorder y)) (List.ofFn y) (by simp) (by simp)
  intro i
  by_cases h : i < 8
  · interval_cases i <;> simp [perm, reorder, List.ofFn_succ, List.getD]
  · rw [permBig _ (by omega), List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]

theorem ok (gs : List Gate) (o : ℕ) (legal : FanInTwo ⟨gs,o⟩) :
    FanInTwo (circuit gs o) := by
  rintro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hg
  simpa [rewire] using legal v hv

theorem one (gs : List Gate) (o : ℕ) (h : Elim.oneNeg gs) :
    Elim.oneNeg (circuit gs o).gates := by
  apply (Elim.oneNeg_count _).2
  change (gs.map (rewire perm)).countP Elim.negGate ≤ 1
  rw [List.countP_map]
  exact (Elim.oneNeg_count _).1 h

end PEqualNP.Outside.L_meta_117893.Permute

namespace PEqualNP.Outside.L_meta_117893.Target

def edge {n : ℕ} (es : List ℕ) (x : Fin n → Bool) := decide (∃ i < es.length / 2,
    (List.ofFn x).getD (es.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (es.getD (2 * i + 1) 0) false = true)
def graph7 : (Fin 7 → Bool) → Bool := edge [0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 5, 6]
def graph8 : (Fin 8 → Bool) → Bool := edge [0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7]
def standard (x : Fin 8 → Bool) : Bool := graph8 (Permute.reorder x)

theorem dep : ∃ x : Fin 8 → Bool, standard (Function.update x (Fin.last 7) (!x (Fin.last 7))) ≠ standard x :=
  ⟨fun i => decide (i = 3), by decide +kernel⟩

theorem nonconst : ∃ y y' : Fin 7 → Bool,
    standard (Fin.snoc y false) ≠ standard (Fin.snoc y' false) :=
  ⟨fun _ => false, fun i => decide (i = 0 ∨ i = 3), by decide +kernel⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem restrict_correct : ∀ x : Fin 7 → Bool, standard (Fin.snoc x false) = graph7 x := by
  intro x
  have eq : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] := by funext i; fin_cases i <;> rfl
  suffices h : ∀ a b c d e u v : Bool, standard (Fin.snoc ![a,b,c,d,e,u,v] false) = graph7 ![a,b,c,d,e,u,v] by
    conv_lhs => rw [eq]
    conv_rhs => rw [eq]
    exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem lift_correct : ∀ x : Fin 8 → Bool, graph7 (TwinLift.merged x) = graph8 x := by
  intro x
  have eq : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  suffices h : ∀ a b c d e u v w : Bool,
      graph7 (TwinLift.merged ![a,b,c,d,e,u,v,w]) = graph8 ![a,b,c,d,e,u,v,w] by
    conv_lhs => rw [eq]
    conv_rhs => rw [eq]
    exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  decide +kernel
end PEqualNP.Outside.L_meta_117893.Target

open PEqualNP.Outside.L_meta_117893 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_117893 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gs o legal one computes
  have valid : FanInTwo ⟨gs,o⟩ := by
    intro g hg
    obtain ⟨op, len⟩ := legal g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using op,len⟩
  obtain ⟨D, okD, oneD, saving, evalD⟩ := Elim.gate_elim_one_not 7 Target.standard false
    Target.dep Target.nonconst (Permute.circuit gs o) (Permute.ok gs o valid) (Permute.one gs o one)
    (fun y => (Permute.eval gs o y).trans (computes (Permute.reorder y)))
  have opsD : ∀ g ∈ D.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨op,len⟩ := okD g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using op,len⟩
  obtain ⟨M, j, basis, short, good⟩ := SmallResult.noSavings D.gates D.output opsD oneD
    (fun x => (evalD x).trans (Target.restrict_correct x))
  refine ⟨TwinLift.firstGate :: M.map (TwinLift.rewire TwinLift.ren), TwinLift.ren j,
    TwinLift.basisLift _ basis, ?_, ?_⟩
  · simp only [Permute.circuit, List.length_map] at saving
    simp only [List.length_cons, List.length_map]
    omega
  · intro x
    exact (TwinLift.evalLift _ _ x).trans ((good (TwinLift.merged x)).trans (Target.lift_correct x))
