import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123732__k9

-- The signed live-wire search follows L-meta-8623, L-meta-8463 and L-meta-1449, Apache-2.0.
-- A monotone copy of it handles circuits without NOT gates.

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

-- Bit positions 0 through 149 sample false rows and 150 through 299 sample true rows.
abbrev W := BitVec 300
-- Free complementation leaves four binary choices up to output polarity.
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 150 := ((x >>> 150) ^^^ x).setWidth 150
def cuts (ws : List W) : BitVec 150 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 150) ++ (0 : BitVec 150)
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

def differs (i : Fin 150) (w : W) : Prop :=
  w.getLsbD (150+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 150) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 150+i.val < 300 := by omega
  have hi' : i.val < 300 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 150) :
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
  change (cuts ws)[j] = (BitVec.allOnes 150)[j]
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

-- Monotone variant of the live-wire search (AND/OR gates, no complements): a pair is cut by a wire that is true on
-- its true row and false on its false row. Used for circuits without NOT gates.
def mops (x y : W) : List W := [x &&& y, x ||| y]
def msep (x : W) : BitVec 150 := ((x >>> 150) &&& ~~~x).setWidth 150
def mcuts (ws : List W) : BitVec 150 := ws.foldr (fun w v => msep w ||| v) 0

abbrev mbasicOps (a b : W) : Finset W := (mops a b).toFinset

def mdiffers (i : Fin 150) (w : W) : Prop :=
  w.getLsbD (150+i.val) = true ∧ w.getLsbD i.val = false

theorem mops_differs (i : Fin 150) (a b : W) (z : W) (hz : z ∈ mbasicOps a b)
    (hd : mdiffers i z) : mdiffers i a ∨ mdiffers i b := by
  simp only [mbasicOps, mops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold mdiffers at hd ⊢
  rcases hz with rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hd ⊢ <;>
    revert hd <;>
    cases a.getLsbD (150+i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (150+i.val) <;> cases b.getLsbD i.val <;> simp

theorem mcuts_spec (ws : List W) (i : Fin 150) :
    (mcuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, mdiffers i w := by
  induction ws with
  | nil => simp [mcuts]
  | cons a rest ih =>
    change (msep a ||| mcuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hiW : i.val < 300 := by omega
    simp [msep, i.isLt, hiW, mdiffers, Nat.add_comm]

theorem mcuts_full {k : ℕ} {ws : List W}
    (h : live mbasicOps goal k ws.toFinset) : mcuts ws = -1 := by
  have hd : ∀ i, mdiffers i goal := by unfold mdiffers; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (mdiffers ⟨j, hj⟩) (hd ⟨j,hj⟩) (mops_differs ⟨j, hj⟩) h
  have hbit := (mcuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (mcuts ws)[j] = (BitVec.allOnes 150)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem mops_swap (a b : W) : mbasicOps a b = mbasicOps b a := by
  ext z
  simp only [mbasicOps, mops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    BitVec.and_comm a b, BitVec.or_comm a b]

def mdispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := mcuts r
  (mops a b).any fun w =>
    let v := msep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| msep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| msep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| msep a ||| msep b == -1) && next (extra - 2) (w :: a :: b :: r))

def moptimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal])
  | k + 1, extra, ws => (ws == [goal]) ||
    (pairs ws).any (fun (a, b, r) => mdispatch extra (moptimized k) a b r)

theorem mdispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ mbasicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : mcuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    mdispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [mcuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem moptimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live mbasicOps goal n ws.toFinset) :
    moptimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [moptimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [moptimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ mbasicOps a b) :
          mdispatch extra (moptimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live mbasicOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply mdispatch_complete (k := k) (extra := extra) (moptimized k) hop hk (by omega) (by omega) (mcuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [moptimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (mops_swap a b ▸ hz)⟩

def msearch (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (mcuts ws == -1) && moptimized n (n+1-ws.length) ws

theorem msearch_complete (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build mbasicOps goal n inputs.toFinset) : msearch n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live mbasicOps goal n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, mcuts_full hl', moptimized_complete n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩


-- Splitting a search into one kernel check per root and per first pair of live wires (the kernel frees its
-- caches between declarations).
theorem search_false_of_roots (n : ℕ) (inputs : List W) (roots : List (List W))
    (hroots : inputs.sublists.filter (fun ws => decide (ws.length ≤ n+1) && (cuts ws == -1)) = roots)
    (hall : ∀ j, j < roots.length → optimized n (n+1-(roots.getD j []).length) (roots.getD j []) = false) :
    search n inputs = false := by
  rw [search, List.any_eq_false]
  intro ws hws hc
  have hcond : (decide (ws.length ≤ n + 1) && (cuts ws == -1)) = true := by
    revert hc
    cases (decide (ws.length ≤ n + 1) && (cuts ws == -1)) <;> simp
  have hmem : ws ∈ roots := hroots ▸ List.mem_filter.mpr ⟨hws, hcond⟩
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  have h := hall j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjeq] at h
  rw [hcond, Bool.true_and] at hc
  exact Bool.false_ne_true (h.symm.trans hc)

theorem optimized_false_of_parts (K E : ℕ) (ws : List W)
    (hdone : (ws == [goal] || ws == [~~~goal]) = false)
    (hparts : ∀ j, j < (pairs ws).length → dispatch E (optimized K) ((pairs ws).getD j (0, 0, [])).1
      ((pairs ws).getD j (0, 0, [])).2.1 ((pairs ws).getD j (0, 0, [])).2.2 = false) :
    optimized (K + 1) E ws = false := by
  simp only [optimized, hdone, Bool.false_or]
  rw [List.any_eq_false]
  intro p hp
  obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
  have h := hparts j hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hpj] at h
  obtain ⟨a, b, r⟩ := p
  exact fun hc => Bool.false_ne_true (h.symm.trans hc)

theorem msearch_false_of_roots (n : ℕ) (inputs : List W) (roots : List (List W))
    (hroots : inputs.sublists.filter (fun ws => decide (ws.length ≤ n+1) && (mcuts ws == -1)) = roots)
    (hall : ∀ j, j < roots.length → moptimized n (n+1-(roots.getD j []).length) (roots.getD j []) = false) :
    msearch n inputs = false := by
  rw [msearch, List.any_eq_false]
  intro ws hws hc
  have hcond : (decide (ws.length ≤ n + 1) && (mcuts ws == -1)) = true := by
    revert hc
    cases (decide (ws.length ≤ n + 1) && (mcuts ws == -1)) <;> simp
  have hmem : ws ∈ roots := hroots ▸ List.mem_filter.mpr ⟨hws, hcond⟩
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  have h := hall j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjeq] at h
  rw [hcond, Bool.true_and] at hc
  exact Bool.false_ne_true (h.symm.trans hc)

theorem moptimized_false_of_parts (K E : ℕ) (ws : List W)
    (hdone : (ws == [goal]) = false)
    (hparts : ∀ j, j < (pairs ws).length → mdispatch E (moptimized K) ((pairs ws).getD j (0, 0, [])).1
      ((pairs ws).getD j (0, 0, [])).2.1 ((pairs ws).getD j (0, 0, [])).2.2 = false) :
    moptimized (K + 1) E ws = false := by
  simp only [moptimized, hdone, Bool.false_or]
  rw [List.any_eq_false]
  intro p hp
  obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
  have h := hparts j hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hpj] at h
  obtain ⟨a, b, r⟩ := p
  exact fun hc => Bool.false_ne_true (h.symm.trans hc)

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
  · change reachable av (BitVec.allOnes 300 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 300)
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

private def bit (k : Fin 300) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 300) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 300) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#300)[k.val] = false; simp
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
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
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

def mholds (av : Finset W) (z : W) : Prop := z = 0 ∨ z = ~~~0 ∨ z ∈ av

theorem mholds_insert {av : Finset W} {z a : W} (h : mholds av z) : mholds (insert a av) z := by
  rcases h with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def mreachable (av : Finset W) (z : W) : Prop :=
  mholds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ mbasicOps a b, mholds (insert w av) z

set_option maxRecDepth 20000 in
theorem w_zero_and (y : W) : (0 : W) &&& y = 0 := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp
set_option maxRecDepth 20000 in
theorem w_and_zero (x : W) : x &&& (0 : W) = 0 := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp
set_option maxRecDepth 20000 in
theorem w_ones_and (y : W) : (~~~0 : W) &&& y = y := by
  change BitVec.allOnes 300 &&& y = y
  exact BitVec.allOnes_and
set_option maxRecDepth 20000 in
theorem w_and_ones (x : W) : x &&& (~~~0 : W) = x := by
  change x &&& BitVec.allOnes 300 = x
  exact BitVec.and_allOnes
set_option maxRecDepth 20000 in
theorem w_zero_or (y : W) : (0 : W) ||| y = y := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp
set_option maxRecDepth 20000 in
theorem w_or_zero (x : W) : x ||| (0 : W) = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp
set_option maxRecDepth 20000 in
theorem w_ones_or (y : W) : (~~~0 : W) ||| y = ~~~0 := by
  change BitVec.allOnes 300 ||| y = BitVec.allOnes 300
  exact BitVec.allOnes_or
set_option maxRecDepth 20000 in
theorem w_or_ones (x : W) : x ||| (~~~0 : W) = ~~~0 := by
  change x ||| BitVec.allOnes 300 = BitVec.allOnes 300
  exact BitVec.or_allOnes

theorem mand_reach {av : Finset W} {x y : W} (hx : mholds av x) (hy : mholds av y) :
    mreachable av (x &&& y) := by
  have oldx := hx
  rcases hx with rfl|rfl|ha
  · rw [w_zero_and]; exact .inl (.inl rfl)
  · rw [w_ones_and]; exact .inl hy
  rcases hy with rfl|rfl|hb
  · rw [w_and_zero]; exact .inl (.inl rfl)
  · rw [w_and_ones]; exact .inl oldx
  by_cases h : x = y
  · subst y; rw [BitVec.and_self]; exact .inl oldx
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [mbasicOps, mops], .inr (.inr (Finset.mem_insert_self ..))⟩

theorem mor_reach {av : Finset W} {x y : W} (hx : mholds av x) (hy : mholds av y) :
    mreachable av (x ||| y) := by
  have oldx := hx
  rcases hx with rfl|rfl|ha
  · rw [w_zero_or]; exact .inl hy
  · rw [w_ones_or]; exact .inl (.inr (.inl rfl))
  rcases hy with rfl|rfl|hb
  · rw [w_or_zero]; exact .inl oldx
  · rw [w_or_ones]; exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst y; rw [BitVec.or_self]; exact .inl oldx
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [mbasicOps, mops], .inr (.inr (Finset.mem_insert_self ..))⟩

def mlegal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

theorem mavailable_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, mholds av u) (i : ℕ) :
    mholds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem mgate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, mholds av u)
    (g : Gate) (hg : mlegal g) : mreachable av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl <;> simp only [action,List.map_nil,List.map_cons,List.foldr_nil,
    List.foldr_cons, w_or_zero, w_and_ones]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (mavailable_read hw _)
    | exact mand_reach (mavailable_read hw _) (mavailable_read hw _)
    | exact mor_reach (mavailable_read hw _) (mavailable_read hw _)

set_option maxRecDepth 4000 in
theorem mcompile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, mlegal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, mholds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build mbasicOps goal (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ mavailable_read hw out
    rcases h with zero|ones|ht
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact ht
  | cons g gs ih =>
    let z := action w g
    have hgm := hg g (by simp)
    have hgl : legal g := by
      unfold legal
      exact ⟨hgm.1.elim Or.inl (fun h => Or.inr (Or.inl h)), hgm.2⟩
    have stepOK := action_spec w g hgl
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, mholds A u) (new : mholds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := mgate_reach w av hw g hgm
    have bin : isBinary g = true := by
      rcases hgm.1 with h | h <;> simp [isBinary, h]
    have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,bin]
    rw [len]
    rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a,ha,b,hb,ne,new,op,cont (insert new av) (fun u hu => mholds_insert (hw u hu)) rep⟩

-- The sample: all 150 pairs of a true and a false promised input of the table. The first 5 wires are
-- the rows, the next 5 the columns.
def inputs : List W := [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144]

abbrev tbl : Fin 5 → Fin 5 → Bool := fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803779 (5 * i.val + j.val)

theorem inputs_distinct : inputs.Nodup := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sample_points : ∀ k : Fin 300, ∃ u : Fin 5, ∃ v : Fin 5,
    inputs.map (bit k) = PEqualNP.Represents.oneEach u v ∧ bit k goal = tbl u v := by
  decide +kernel

theorem bound_from_impossible (n : ℕ)
    (impossible : ∀ t, t = goal ∨ t = ~~~goal → build basicOps t n inputs.toFinset → False)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (hr : ∀ u v, (gs.foldl step (PEqualNP.Represents.oneEach u v)).getD o false = tbl u v) :
    n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 300) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k goal := by
    obtain ⟨u, v, h1, h2⟩ := sample_points k
    rw [h1, h2]
    exact hr u v
  obtain ⟨t,ht,run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible t ht (lift low run)

theorem mbound_from_impossible (n : ℕ)
    (impossible : build mbasicOps goal n inputs.toFinset → False)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, mlegal g)
    (hr : ∀ u v, (gs.foldl step (PEqualNP.Represents.oneEach u v)).getD o false = tbl u v) :
    n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, mholds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr (List.mem_toFinset.mpr hu))
  have evaluate (k : Fin 300) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k goal := by
    obtain ⟨u, v, h1, h2⟩ := sample_points k
    rw [h1, h2]
    exact hr u v
  have run := mcompile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build mbasicOps goal a inputs.toFinset) :
      build mbasicOps goal b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible (lift low run)

def frroots : List (List W) := [[0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2], [0xfffffffc0038007000e001c0038007000e001c0038007, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2], [0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0x28a25144a28945128a25144a28945128a25144], [0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0xfffffffc0038007000e001c0038007000e001c0038007, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144], [0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2, 0x28a25144a28945128a25144a28945128a25144]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_eq : inputs.sublists.filter (fun ws => decide (ws.length ≤ 7+1) && (cuts ws == -1)) = frroots := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_0 : optimized 7 (7 + 1 - (frroots.getD 0 []).length) (frroots.getD 0 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_1 : optimized 7 (7 + 1 - (frroots.getD 1 []).length) (frroots.getD 1 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_2 : optimized 7 (7 + 1 - (frroots.getD 2 []).length) (frroots.getD 2 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_3 : optimized 7 (7 + 1 - (frroots.getD 3 []).length) (frroots.getD 3 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_4 : optimized 7 (7 + 1 - (frroots.getD 4 []).length) (frroots.getD 4 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_5 : optimized 7 (7 + 1 - (frroots.getD 5 []).length) (frroots.getD 5 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_6 : optimized 7 (7 + 1 - (frroots.getD 6 []).length) (frroots.getD 6 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_7 : optimized 7 (7 + 1 - (frroots.getD 7 []).length) (frroots.getD 7 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_8 : optimized 7 (7 + 1 - (frroots.getD 8 []).length) (frroots.getD 8 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_9 : optimized 7 (7 + 1 - (frroots.getD 9 []).length) (frroots.getD 9 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_10 : optimized 7 (7 + 1 - (frroots.getD 10 []).length) (frroots.getD 10 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_11 : optimized 7 (7 + 1 - (frroots.getD 11 []).length) (frroots.getD 11 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_12 : optimized 7 (7 + 1 - (frroots.getD 12 []).length) (frroots.getD 12 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_13 : optimized 7 (7 + 1 - (frroots.getD 13 []).length) (frroots.getD 13 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_14 : optimized 7 (7 + 1 - (frroots.getD 14 []).length) (frroots.getD 14 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_15 : optimized 7 (7 + 1 - (frroots.getD 15 []).length) (frroots.getD 15 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_16 : optimized 7 (7 + 1 - (frroots.getD 16 []).length) (frroots.getD 16 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_17 : optimized 7 (7 + 1 - (frroots.getD 17 []).length) (frroots.getD 17 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_18 : optimized 7 (7 + 1 - (frroots.getD 18 []).length) (frroots.getD 18 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_0 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 0 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 0 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 0 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_1 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 1 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 1 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 1 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_2 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 2 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 2 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 2 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_3 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 3 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 3 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 3 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_4 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 4 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 4 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 4 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_5 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 5 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 5 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 5 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_6 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 6 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 6 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 6 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_7 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 7 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 7 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 7 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_8 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 8 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 8 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 8 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_9 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 9 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 9 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 9 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_10 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 10 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 10 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 10 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_11 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 11 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 11 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 11 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_12 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 12 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 12 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 12 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_13 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 13 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 13 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 13 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_14 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 14 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 14 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 14 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_15 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 15 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 15 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 15 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_16 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 16 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 16 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 16 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_17 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 17 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 17 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 17 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_18 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 18 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 18 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 18 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_19 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 19 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 19 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 19 (0, 0, [])).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_19_20 : dispatch 1 (optimized 6) ((pairs (frroots.getD 19 [])).getD 20 (0, 0, [])).1 ((pairs (frroots.getD 19 [])).getD 20 (0, 0, [])).2.1 ((pairs (frroots.getD 19 [])).getD 20 (0, 0, [])).2.2 = false := by
  decide +kernel

theorem frroots_19_len : (pairs (frroots.getD 19 [])).length = 21 := by decide +kernel

theorem frroots_19 : optimized 7 (7 + 1 - (frroots.getD 19 []).length) (frroots.getD 19 []) = false := by
  show optimized (6 + 1) 1 (frroots.getD 19 []) = false
  exact optimized_false_of_parts 6 1 _ (by decide +kernel) (fun p hp => match p, hp with
    | 0, _ => frroots_19_0
    | 1, _ => frroots_19_1
    | 2, _ => frroots_19_2
    | 3, _ => frroots_19_3
    | 4, _ => frroots_19_4
    | 5, _ => frroots_19_5
    | 6, _ => frroots_19_6
    | 7, _ => frroots_19_7
    | 8, _ => frroots_19_8
    | 9, _ => frroots_19_9
    | 10, _ => frroots_19_10
    | 11, _ => frroots_19_11
    | 12, _ => frroots_19_12
    | 13, _ => frroots_19_13
    | 14, _ => frroots_19_14
    | 15, _ => frroots_19_15
    | 16, _ => frroots_19_16
    | 17, _ => frroots_19_17
    | 18, _ => frroots_19_18
    | 19, _ => frroots_19_19
    | 20, _ => frroots_19_20
    | p + 21, h => absurd h (by rw [frroots_19_len]; omega))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_20 : optimized 7 (7 + 1 - (frroots.getD 20 []).length) (frroots.getD 20 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_21 : optimized 7 (7 + 1 - (frroots.getD 21 []).length) (frroots.getD 21 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_22 : optimized 7 (7 + 1 - (frroots.getD 22 []).length) (frroots.getD 22 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_23 : optimized 7 (7 + 1 - (frroots.getD 23 []).length) (frroots.getD 23 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_24 : optimized 7 (7 + 1 - (frroots.getD 24 []).length) (frroots.getD 24 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_25 : optimized 7 (7 + 1 - (frroots.getD 25 []).length) (frroots.getD 25 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_26 : optimized 7 (7 + 1 - (frroots.getD 26 []).length) (frroots.getD 26 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_27 : optimized 7 (7 + 1 - (frroots.getD 27 []).length) (frroots.getD 27 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_28 : optimized 7 (7 + 1 - (frroots.getD 28 []).length) (frroots.getD 28 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_29 : optimized 7 (7 + 1 - (frroots.getD 29 []).length) (frroots.getD 29 []) = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem frroots_30 : optimized 7 (7 + 1 - (frroots.getD 30 []).length) (frroots.getD 30 []) = false := by
  decide +kernel

theorem frroots_len : frroots.length = 31 := by decide +kernel

theorem reject_small : search 7 inputs = false :=
  search_false_of_roots 7 inputs frroots frroots_eq (fun j hj => match j, hj with
    | 0, _ => frroots_0
    | 1, _ => frroots_1
    | 2, _ => frroots_2
    | 3, _ => frroots_3
    | 4, _ => frroots_4
    | 5, _ => frroots_5
    | 6, _ => frroots_6
    | 7, _ => frroots_7
    | 8, _ => frroots_8
    | 9, _ => frroots_9
    | 10, _ => frroots_10
    | 11, _ => frroots_11
    | 12, _ => frroots_12
    | 13, _ => frroots_13
    | 14, _ => frroots_14
    | 15, _ => frroots_15
    | 16, _ => frroots_16
    | 17, _ => frroots_17
    | 18, _ => frroots_18
    | 19, _ => frroots_19
    | 20, _ => frroots_20
    | 21, _ => frroots_21
    | 22, _ => frroots_22
    | 23, _ => frroots_23
    | 24, _ => frroots_24
    | 25, _ => frroots_25
    | 26, _ => frroots_26
    | 27, _ => frroots_27
    | 28, _ => frroots_28
    | 29, _ => frroots_29
    | 30, _ => frroots_30
    | j + 31, h => absurd h (by rw [frroots_len]; omega))

theorem no_small (t : W) (sign : t = goal ∨ t = ~~~goal)
    (run : build basicOps t 7 inputs.toFinset) : False :=
  Bool.noConfusion ((search_complete sign 7 inputs inputs_distinct run).symm.trans reject_small)

def mrroots : List (List W) := [[0xfffffffc0038007000e001c0038007000e001c0038007, 0x7fff0000000003c007800f001e003c007800f001e003c0078, 0xfffffffffff8000000000000c00180030006000c00180030006000c00180, 0x7fff00000000000000000000000f001e003c007800f001e003c007800f001e00, 0xfffffffffff8000000000000000000000000030006000c00180030006000c00180030006000, 0x3fff800000000003fff80000001fffc1040208041008201040208041008201040208, 0x1fffc00000000001fffc0000000fffe00002080410082010402080410082010402080410, 0xfffe00000007fff00000001400a8015002a005400a8015002a005400a801, 0xfffe00000007fff0000000000000000000000005100a20144028805100a20144028805100a2]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem mrroots_eq : inputs.sublists.filter (fun ws => decide (ws.length ≤ 8+1) && (mcuts ws == -1)) = mrroots := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem mrroots_0 : moptimized 8 (8 + 1 - (mrroots.getD 0 []).length) (mrroots.getD 0 []) = false := by
  decide +kernel

theorem mrroots_len : mrroots.length = 1 := by decide +kernel

theorem mreject_small : msearch 8 inputs = false :=
  msearch_false_of_roots 8 inputs mrroots mrroots_eq (fun j hj => match j, hj with
    | 0, _ => mrroots_0
    | j + 1, h => absurd h (by rw [mrroots_len]; omega))

theorem mno_small (run : build mbasicOps goal 8 inputs.toFinset) : False :=
  Bool.noConfusion ((msearch_complete 8 inputs inputs_distinct run).symm.trans mreject_small)

-- A circuit of 9 gates; the output is the last gate.
def witness : Circuit := ⟨[⟨.or, [1, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 17]⟩], 18⟩

def fanInTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanInTwoB_sound (C : Circuit) (h : fanInTwoB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

def readsBackB (C : Circuit) : Bool :=
  (List.range C.gates.length).all fun j => (NestedCover.gateAt C j).inputs.all fun i => decide (i < 10 + j)

theorem readsBackB_sound (C : Circuit) (h : readsBackB C = true) : NestedCover.ReadsBack 10 C := by
  intro j hj i hi
  have h1 := List.all_eq_true.1 h j (List.mem_range.2 hj)
  have h2 := List.all_eq_true.1 h1 i hi
  exact of_decide_eq_true h2

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem value_upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 9 ∧
    PEqualNP.Represents.Represents tbl C :=
  ⟨witness, fanInTwoB_sound _ (by decide +kernel), readsBackB_sound _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

theorem value_lower (C : Circuit) (hF : FanInTwo C) (_hR : NestedCover.ReadsBack 10 C)
    (hrep : PEqualNP.Represents.Represents tbl C) : 9 ≤ C.size := by
  obtain ⟨gates, o⟩ := C
  have hF' : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 := hF
  have hg : ∀ g ∈ gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hF' g hgm
    unfold legal
    exact ⟨hop, hlen⟩
  have hr : ∀ u v, (gates.foldl step (PEqualNP.Represents.oneEach u v)).getD o false = tbl u v :=
    fun u v => hrep u v
  have hsz : Circuit.size ⟨gates, o⟩ = gates.length := rfl
  have hle : binaryCost gates ≤ gates.length := List.length_filter_le _ _
  by_cases hasNot : ∃ g ∈ gates, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : binaryCost gates < gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, mem, by simp [isBinary, op]⟩
    have bound := bound_from_impossible 7 no_small gates o hg hr
    omega
  · have hm : ∀ g ∈ gates, mlegal g := by
      intro g mem
      obtain ⟨op, cap⟩ := hF' g mem
      change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
      unfold mlegal
      exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hasNot ⟨g, mem, eq⟩).elim)), cap⟩
    have bound := mbound_from_impossible 8 mno_small gates o hm hr
    omega

end PEqualNP.Outside.V_meta_123732__k9

theorem PEqualNP.Outside.V_meta_123732__k9 :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803779 (5 * i.val + j.val)) C) ∧
    (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803779 (5 * i.val + j.val)) C →
      9 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123732__k9.value_upper, fun C hF hR hrep => PEqualNP.Outside.V_meta_123732__k9.value_lower C hF hR hrep⟩
