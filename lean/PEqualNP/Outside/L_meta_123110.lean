import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123110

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
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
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

def insertW (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertW x ys

def canon : List W → List W
  | [] => []
  | x :: xs => insertW x (canon xs)

theorem insertW_perm (x : W) : ∀ l : List W, (insertW x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertW
    split
    · exact List.Perm.refl _
    · exact ((insertW_perm x ys).cons y).trans (List.Perm.swap _ _ _)

theorem canon_perm : ∀ l : List W, (canon l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertW_perm x (canon xs)).trans ((canon_perm xs).cons x)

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
    (pairs ws).any (fun (a, b, r) => dispatch extra (fun e l => optimized k e (canon l)) a b r)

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
          dispatch extra (fun e l => optimized k e (canon l)) a b r = true := by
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
        have hcn : (canon (z :: kept)).Perm (z :: kept) := canon_perm _
        apply dispatch_complete (k := k) (extra := extra) (fun e l => optimized k e (canon l)) hop hk (by omega) (by omega) (cuts_full hg hl)
        refine ih _ _ (hcn.nodup_iff.mpr hnd) ?_ (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl)
        rw [hcn.length_eq]; simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) (canon ws)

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
  have hcn : (canon ws).Perm ws := canon_perm ws
  have hopt : optimized n (n+1-ws.length) (canon ws) = true :=
    optimized_complete hg n (canon ws) _ (hcn.nodup_iff.mpr hnd) (by rw [hcn.length_eq]; omega) (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl')
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', hopt]⟩

def kidsOf (extra : ℕ) (a b : W) (r : List W) (w : W) : List (ℕ × List W) :=
  let v := sep w ||| cuts r
  (if v == -1 then [(extra, canon (w :: r))] else []) ++
  (if extra != 0 && (v ||| sep a == -1) then [(extra - 1, canon (w :: a :: r))] else []) ++
  (if extra != 0 && (v ||| sep b == -1) then [(extra - 1, canon (w :: b :: r))] else []) ++
  (if extra ≥ 2 && (v ||| sep a ||| sep b == -1) then [(extra - 2, canon (w :: a :: b :: r))] else [])

def children (c : ℕ × List W) : List (ℕ × List W) :=
  (pairs c.2).flatMap fun p => (ops p.1 p.2.1).flatMap fun w => kidsOf c.1 p.1 p.2.1 p.2.2 w

def goalFree (ws : List W) : Bool := !(ws == [goal] || ws == [~~~goal])

theorem dispatch_false {extra k : ℕ} {a b : W} {r : List W}
    (h : ∀ w ∈ ops a b, ∀ c ∈ kidsOf extra a b r w, optimized k c.1 c.2 = false) :
    dispatch extra (fun e l => optimized k e (canon l)) a b r = false := by
  unfold dispatch
  rw [List.any_eq_false]
  intro w hw hcon
  have h1 := h w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hcon
  rcases hcon with (⟨hv, hn⟩ | ⟨hx, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx, hv⟩, hn⟩
  · have := h1 (extra, canon (w :: r)) (by simp [kidsOf, hv])
    simp_all
  · have := h1 (extra - 1, canon (w :: a :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 1, canon (w :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 2, canon (w :: a :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all

theorem opt_false {k e : ℕ} {ws : List W} (hg : goalFree ws = true)
    (h : ∀ c ∈ children (e, ws), optimized k c.1 c.2 = false) :
    optimized (k + 1) e ws = false := by
  unfold optimized
  rw [Bool.or_eq_false_iff]
  refine ⟨by simpa [goalFree] using hg, ?_⟩
  rw [List.any_eq_false]
  rintro ⟨a, b, r⟩ hx hcon
  have key := dispatch_false (extra := e) (k := k) (a := a) (b := b) (r := r)
    (fun w hw c hc => h c (List.mem_flatMap.mpr ⟨(a, b, r), hx, List.mem_flatMap.mpr ⟨w, hw, hc⟩⟩))
  simp_all

def FalseAt (k : ℕ) (L : List (ℕ × List W)) : Prop := ∀ c ∈ L, optimized k c.1 c.2 = false

theorem falseAt_expand {k : ℕ} {L : List (ℕ × List W)}
    (hg : ∀ c ∈ L, goalFree c.2 = true) (h : FalseAt k (L.flatMap children)) : FalseAt (k + 1) L := by
  intro c hc
  exact opt_false (hg c hc) (fun c' hc' => h c' (List.mem_flatMap.mpr ⟨c, hc, hc'⟩))

def expandN : ℕ → List (ℕ × List W) → List (ℕ × List W)
  | 0, L => L
  | d + 1, L => expandN d (L.flatMap children)

def allGoalFree : ℕ → List (ℕ × List W) → Bool
  | 0, _ => true
  | d + 1, L => L.all (fun c => goalFree c.2) && allGoalFree d (L.flatMap children)

theorem falseAt_expandN : ∀ (d : ℕ) {j : ℕ} {L : List (ℕ × List W)},
    allGoalFree d L = true → FalseAt j (expandN d L) → FalseAt (j + d) L
  | 0, _, _, _, h => h
  | d + 1, j, L, hg, h => by
    simp only [allGoalFree, Bool.and_eq_true, List.all_eq_true] at hg
    exact falseAt_expand hg.1 (falseAt_expandN d hg.2 h)

def level0 (n : ℕ) (inputs : List W) : List (ℕ × List W) :=
  (inputs.sublists.filter (fun ws => decide (ws.length ≤ n + 1) && (cuts ws == -1))).map
    (fun ws => (n + 1 - ws.length, canon ws))

theorem search_of_false {n : ℕ} {inputs : List W} (h : FalseAt n (level0 n inputs)) :
    search n inputs = false := by
  unfold search
  rw [List.any_eq_false]
  intro ws hws hcon
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcon
  obtain ⟨⟨hl, hc⟩, ho⟩ := hcon
  have hmem : (n + 1 - ws.length, canon ws) ∈ level0 n inputs := by
    simp only [level0, List.mem_map, List.mem_filter]
    exact ⟨ws, ⟨hws, by simp [hl, hc]⟩, rfl⟩
  have := h _ hmem
  simp_all

theorem search_false_of_chunks {n d j : ℕ} {inputs : List W} (hj : j + d = n)
    (hg : allGoalFree d (level0 n inputs) = true)
    (hl : FalseAt j (expandN d (level0 n inputs))) : search n inputs = false := by
  subst hj
  exact search_of_false (falseAt_expandN d hg hl)

def chunkOK (j : ℕ) (L : List (ℕ × List W)) : Bool := L.all fun c => !optimized j c.1 c.2

theorem falseAt_of_chunkOK {j : ℕ} {L : List (ℕ × List W)} (h : chunkOK j L = true) : FalseAt j L := by
  intro c hc
  have := List.all_eq_true.mp h c hc
  simpa using this

def hashW (acc : ℕ) (w : W) : ℕ := (acc * 31 + w.toNat) % 1000003

def hashS (nb : ℕ) (c : ℕ × List W) : ℕ := (c.2.foldl hashW c.1) % nb

def inB (bk : List (List (ℕ × List W))) (c : ℕ × List W) : Bool :=
  (bk.getD (hashS bk.length c) []).any fun x => decide (x = c)

theorem inB_mem {bk : List (List (ℕ × List W))} {c : ℕ × List W} (h : inB bk c = true) :
    c ∈ bk.flatten := by
  unfold inB at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  rw [List.mem_flatten]
  by_cases hi : hashS bk.length x < bk.length
  · exact ⟨bk.getD (hashS bk.length x) [], by simp [List.getD_eq_getElem?_getD, hi], hx⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)] at hx

def windowsF (j : ℕ) (L : List (List (ℕ × List W))) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => chunkOK j ((L.drop a).take s).flatten && windowsF j L (a + s) rest

theorem falseAt_of_windowsF {j : ℕ} {L : List (List (ℕ × List W))} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsF j L a sizes = true → FalseAt j (L.drop a).flatten
  | [], a, h => by
    intro c hc
    simp only [windowsF, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsF, Bool.and_eq_true] at h
    have h1 := falseAt_of_chunkOK h.1
    have h2 := falseAt_of_windowsF rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split, List.flatten_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsF_cons {j : ℕ} {L : List (List (ℕ × List W))} {a s : ℕ} {rest : List ℕ}
    (h1 : chunkOK j ((L.drop a).take s).flatten = true)
    (h2 : windowsF j L (a + s) rest = true) : windowsF j L a (s :: rest) = true := by
  simp [windowsF, h1, h2]

theorem windowsF_nil {j : ℕ} {L : List (List (ℕ × List W))} {a : ℕ} (h : (L.drop a).isEmpty = true) :
    windowsF j L a [] = true := h

theorem dispatch_mono {extra : ℕ} {n1 n2 : ℕ → List W → Bool} (a b : W) (r : List W)
    (h : ∀ e l, n2 e l = true → n1 e l = true) :
    dispatch extra n2 a b r = true → dispatch extra n1 a b r = true := by
  unfold dispatch
  simp only [List.any_eq_true]
  rintro ⟨w, hw, hx⟩
  refine ⟨w, hw, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hx ⊢
  rcases hx with (⟨hv, hn⟩ | ⟨hx1, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx1, hv⟩, hn⟩
  · exact Or.inl (Or.inl ⟨hv, h _ _ hn⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inl ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inr ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inr ⟨⟨hx1, hv⟩, h _ _ hn⟩

def optB (S : ℕ × List W → Bool) : ℕ → ℕ → List W → Bool
  | 0, e, ws => S (e, ws)
  | k + 1, e, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch e (fun e' l => optB S k e' (canon l)) a b r)

theorem optB_sound (S : ℕ × List W → Bool) (J : ℕ)
    (hS : ∀ c, S c = false → optimized J c.1 c.2 = false) :
    ∀ (k e : ℕ) (ws : List W), optB S k e ws = false → optimized (J + k) e ws = false
  | 0, e, ws, h => hS (e, ws) h
  | k + 1, e, ws, h => by
    have ih := optB_sound S J hS k
    unfold optB at h
    rw [Bool.or_eq_false_iff] at h
    show optimized ((J + k) + 1) e ws = false
    unfold optimized
    rw [Bool.or_eq_false_iff]
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [List.any_eq_false] at h2 ⊢
    rintro ⟨a, b, r⟩ hp hcon
    apply h2 (a, b, r) hp
    refine dispatch_mono a b r ?_ hcon
    intro e' l hl
    by_contra hne
    have hf : optB S k e' (canon l) = false := by simpa using hne
    have := ih e' (canon l) hf
    simp_all

def chunkB (S : ℕ × List W → Bool) (d : ℕ) (L : List (ℕ × List W)) : Bool :=
  L.all fun c => !optB S d c.1 c.2

def windowsG (f : List (ℕ × List W) → Bool) (L : List (ℕ × List W)) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => f ((L.drop a).take s) && windowsG f L (a + s) rest

theorem windowsG_sound {f : List (ℕ × List W) → Bool} {P : ℕ × List W → Prop}
    (hf : ∀ X, f X = true → ∀ c ∈ X, P c) {L : List (ℕ × List W)} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsG f L a sizes = true → ∀ c ∈ L.drop a, P c
  | [], a, h => by
    intro c hc
    simp only [windowsG, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsG, Bool.and_eq_true] at h
    have h1 := hf _ h.1
    have h2 := windowsG_sound hf rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsG_cons {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a s : ℕ} {rest : List ℕ}
    (h1 : f ((L.drop a).take s) = true) (h2 : windowsG f L (a + s) rest = true) :
    windowsG f L a (s :: rest) = true := by
  simp [windowsG, h1, h2]

theorem windowsG_nil {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a : ℕ}
    (h : (L.drop a).isEmpty = true) : windowsG f L a [] = true := h

theorem search_false_B {n dp J d : ℕ} {inputs : List W} {bk : List (List (ℕ × List W))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB bk c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB bk c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB bk c = true := by simpa using hc
    exact hBF c (inB_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB bk c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB bk c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem getD_mem_or_nil {α : Type} (l : List (List α)) (i : ℕ) :
    l.getD i [] ∈ l ∨ l.getD i [] = [] := by
  by_cases hi : i < l.length
  · left
    simp [List.getD_eq_getElem?_getD, hi]
  · right
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)]

def inB2 (g nb : ℕ) (bk2 : List (List (List (ℕ × List W)))) (c : ℕ × List W) : Bool :=
  ((bk2.getD (hashS nb c / g) []).getD (hashS nb c % g) []).any fun x => decide (x = c)

theorem inB2_mem {g nb : ℕ} {bk2 : List (List (List (ℕ × List W)))} {c : ℕ × List W}
    (h : inB2 g nb bk2 c = true) : c ∈ bk2.flatten.flatten := by
  unfold inB2 at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  have hG := getD_mem_or_nil bk2 (hashS nb x / g)
  have hB := getD_mem_or_nil (bk2.getD (hashS nb x / g) []) (hashS nb x % g)
  rw [List.mem_flatten]
  rcases hB with hB | hB
  · rcases hG with hG | hG
    · exact ⟨_, List.mem_flatten.mpr ⟨_, hG, hB⟩, hx⟩
    · rw [hG] at hB
      simp at hB
  · rw [hB] at hx
    simp at hx

theorem search_false_B2 {n dp J d g nb : ℕ} {inputs : List W} {bk2 : List (List (List (ℕ × List W)))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk2.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g nb bk2 c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk2.flatten.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB2 g nb bk2 c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g nb bk2 c = true := by simpa using hc
    exact hBF c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem search_false_C2 {n dp J d g1 nb1 g2 nb2 : ℕ} {inputs : List W}
    {bkA bkB : List (List (List (ℕ × List W)))} {sa sb sc : List ℕ}
    (hj : J + 1 + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hC : windowsF J bkB.flatten 0 sc = true)
    (hB : windowsG (chunkB (fun c => !inB2 g2 nb2 bkB c) 1) bkA.flatten.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g1 nb1 bkA c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hCF : FalseAt J bkB.flatten.flatten := by
    have := falseAt_of_windowsF sc 0 hC
    simpa using this
  have hS2 : ∀ c, (fun c => !inB2 g2 nb2 bkB c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g2 nb2 bkB c = true := by simpa using hc
    exact hCF c (inB2_mem hin)
  have hP2 : ∀ c ∈ bkA.flatten.flatten, optimized (J + 1) c.1 c.2 = false := by
    have h1 : ∀ c ∈ (bkA.flatten.flatten).drop 0, optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false := by
      refine windowsG_sound (P := fun c => optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false) ?_ sb 0 hB
      intro X hX c hc
      have := List.all_eq_true.mp hX c hc
      simpa using this
    intro c hc
    exact optB_sound _ J hS2 1 c.1 c.2 (h1 c (by simpa using hc))
  have hS1 : ∀ c, (fun c => !inB2 g1 nb1 bkA c) c = false → optimized (J + 1) c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g1 nb1 bkA c = true := by simpa using hc
    exact hP2 c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + 1 + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ (J + 1) hS1 d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + 1 + d) (d := dp) hj hg hF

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
  · change reachable av (BitVec.allOnes 128 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 128)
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

set_option maxRecDepth 5000 in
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

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (3941132936 * 2 ^ 32 + 3934832776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 128,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 128) :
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
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 8 inputs nd (lift low run)))

def rows : List W :=
  [(0x00010743350cd615#64 ++ 0xefcf0fc7ff1ffe3f#64 : BitVec 128),
   (0x009470988a6228ea#64 ++ 0x7ff4f0f88fe23fff#64 : BitVec 128),
   (0x4368bb2f0cbc334c#64 ++ 0x33f8ff3f0cfc33cc#64 : BitVec 128),
   (0x207e0035d0d743b0#64 ++ 0xbaff003ff0ffc3f0#64 : BitVec 128),
   (0x153fddc000fbbc00#64 ++ 0xc37fffc000fffc00#64 : BitVec 128),
   (0x0ebfeefeef000000#64 ++ 0x03bfffffff000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [6, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0001054000089400 0xc34f0fc0001ffc00

def z1 : W := mkw 0x009470988a6228ea 0x7ff4f0f88fe23fff

def z2 : W := mkw 0x0ebfeefeef000000 0x03bfffffff000000

def z3 : W := mkw 0x153fdfc335fffe15 0xefffffc7fffffe3f

def z4 : W := mkw 0x207e0035d0d743b0 0xbaff003ff0ffc3f0

def z5 : W := mkw 0x4368bb2f0cbc334c 0x33f8ff3f0cfc33cc

def z6 : W := mkw 0x00010743350cd615 0xefcf0fc7ff1ffe3f

def z7 : W := mkw 0x153fddc000fbbc00 0xc37fffc000fffc00

def z8 : W := mkw 0x207e0034c0d301a0 0x927f003800ffc1c0

def z9 : W := mkw 0x15bef8988af328ea 0x1030f03800e001c0

def z10 : W := mkw 0x003e000000d30000 0x827f000000ffc000

def z11 : W := mkw 0x20400035d00443b0 0x3880003ff00003f0

def z12 : W := mkw 0x0001074225089405 0x45000fc00f003c0f

def z13 : W := mkw 0x008070880a20284a 0x4500f0c00f003c0f

def z14 : W := mkw 0x0000300808202048 0x33f0f0380ce033cc

def z15 : W := mkw 0x43688b27049c1304 0x00080f07001c0000

def z16 : W := mkw 0x0001064225000000 0x038f0fc7ff000000

def z17 : W := mkw 0x0ebfefffff0cd615 0xefffffffff1ffe3f

def z18 : W := mkw 0x1501ddc00028bc00 0xc34fffc0001ffc00

def z19 : W := mkw 0x0ebfcef6e7000000 0x000f0fc7f3000000

def z20 : W := mkw 0x0100990000283000 0x0100ff0000003000

def z21 : W := mkw 0x0a80223fff044215 0x2c80003fff00023f

def z22 : W := mkw 0x0ebfeeffff044215 0x2fbfffffff00023f

def z23 : W := mkw 0x0000020304040204 0x208000070c00020c

def z24 : W := mkw 0x000104403100c411 0xcc0700c0f303cc33

def z25 : W := mkw 0x1501ddc00028bc00 0x4100ffc000003c00

def z26 : W := mkw 0x357fddf5d0ffffb0 0xfbfffffff0fffff0

def z27 : W := mkw 0x2ebfeefeff4340b0 0x8bbfffffff03c030

def z28 : W := mkw 0x4140110110bcf75d 0xfc40000000ffffff

def z29 : W := mkw 0x4369bf6f3dbcf75d 0xffffffffffffffff

def z30 : W := mkw 0x207e0035c0d703a0 0x32f8003f00fc03c0

def z31 : W := mkw 0x00944090824208a2 0x4c0400c083020c33

def z32 : W := mkw 0x152b9d4000b9b400 0x837bff0000fdf000

def z33 : W := mkw 0x3140110110ffffb0 0xf840000000fffff0

def z34 : W := mkw 0x00010743350cd615 0x800b0f07701dc000

def z35 : W := mkw 0x009577dbbf6efeff 0xffffffffffffffff

def z36 : W := mkw 0x009460988a000000 0x03b4f0f88f000000

def z37 : W := mkw 0x0ebffefeef6228ea 0x7fffffffffe23fff

def z38 : W := mkw 0x043fcfc3350cd615 0xefffffc7ff1ffe3f

def z39 : W := mkw 0x1100110000fbbc00 0xc040000000fffc00

def z40 : W := mkw 0x00003008086228ea 0x7ff0f0380ce23fff

def z41 : W := mkw 0x00000303140c5214 0xabcf0f07fc1ff23c

def z42 : W := mkw 0x00150753b54ed6b5 0xffff0fffffffffff

def z43 : W := mkw 0x1128990000fbbc00 0xc378ff0000fffc00

def z44 : W := mkw 0x0000000000000000 0x6fc400c08f023e3f

def z45 : W := mkw 0x0000020335044215 0x2c800007ff00023f

def z46 : W := mkw 0x153ed88000f32800 0x0030f00000e00000

def z47 : W := mkw 0x0128990000b83000 0x0378ff0000fc3000

def z48 : W := mkw 0x577fffef0cffbf4c 0xf3ffffff0cffffcc

def z49 : W := mkw 0x0aa8aa3eef000000 0x03b8ff3fff000000

def z50 : W := mkw 0x141744c000438c00 0xc00700c00003cc00

def z51 : W := mkw 0x6140110110ff73fc 0xb840000000fff3fc

def z52 : W := mkw 0x0001064335044210 0xabcf0fc7ff1fc230

def z53 : W := mkw 0x0000020335044215 0x0000000770000000

def z54 : W := mkw 0x009470988a6228ea 0x1030f03800e001c0

def z55 : W := mkw 0x1100010000999400 0x80000000001dc000

def z56 : W := mkw 0x4be8bb3fefbc334c 0x33f8ff3ffffc33cc

def z57 : W := mkw 0x341744d0d043ccb0 0xc80700c0f003cc30

def z58 : W := mkw 0x00000303040c1204 0x00080f07001c0000

def z59 : W := mkw 0x0000000110044210 0xaacf0007f01fc230

def z60 : W := mkw 0x207e0034c0d301a0 0x1030003800e001c0

def z61 : W := mkw 0x4369bf6f2dbcb74d 0x77f8ffff0ffc3fcf

def z62 : W := mkw 0x009470988a6228ea 0x5c34f0f883e20df3

def z63 : W := mkw 0x206b0767759dd715 0xefcf0fc7ff1ffe3f

def z64 : W := mkw 0x0000020225000005 0x040000000f00000f

def z65 : W := mkw 0x0000300808202048 0x7ff4f0f88fe23fff

def z66 : W := mkw 0x0014408000000000 0x0334f0c000000000

def z67 : W := mkw 0x1fbfeffeef999400 0x83bfffffff1dc000

def z68 : W := mkw 0x4f81ffca2f28304c 0x0100ffc00f00300c

def z69 : W := mkw 0x023eaa3ecc000000 0x03bfff3ffc000000

def z70 : W := mkw 0x0ebeeabece000000 0x03b8ff3f0c000000

def z71 : W := mkw 0x0014508000622800 0x4374f0c000e23c00

def z72 : W := mkw 0x152b8d4000999400 0x800b0f00001dc000

def z73 : W := mkw 0x003e000000000000 0x023f000000000000

def z74 : W := mkw 0x20400035d0d743b0 0xb8c0003ff0ffc3f0

def z75 : W := mkw 0x00000101100cd615 0xeecf0007f01ffe3f

def z76 : W := mkw 0x4368bb2f0cbc334c 0x1038ff3f00fc01c0

def z77 : W := mkw 0x4368ba2e0cb02148 0x13b8ff3f0ce001c0

def z78 : W := mkw 0x357fdde550ffff10 0xc37fffc770fffc00

def z79 : W := mkw 0x013cd98000fa3800 0x437cffc000fe3c00

def z80 : W := mkw 0x15bfddd082fbbca2 0xcf7fffc083fffc33

def z81 : W := mkw 0x20fe40b5d2d74bb2 0xfeff00fff3ffcff3

def z82 : W := mkw 0x043fccc000d30000 0x837fffc000ffc000

def z83 : W := mkw 0x2effeeffffd743b0 0xbbffffffffffc3f0

def z84 : W := mkw 0x0e2a882440000000 0x0000000000000000

def z85 : W := mkw 0x0001064225000000 0x000b0f0770000000

def z86 : W := mkw 0x0000030204081004 0x01000f000c00300c

def z87 : W := mkw 0x4368b82c08b02148 0x1030f03800e001c0

def z88 : W := mkw 0x637ebb3fdcff73fc 0xbbffff3ffcfff3fc

def z89 : W := mkw 0x20964090d24348b2 0xcc0700c0f303cc33

def z90 : W := mkw 0x149774d88a63acea 0xfff7f0f88fe3ffff

def z91 : W := mkw 0x4240222f0c04034c 0x3080003f0c0003cc

def z92 : W := mkw 0x0000330b0c2c324c 0x33f8ff3f0cfc33cc

def z93 : W := mkw 0x0228aa2e0c000000 0x03b8ff3f0c000000

def z94 : W := mkw 0x153fdcc000f32800 0x033fffc000e00000

def z95 : W := mkw 0x637e8b37d4df53b4 0xbaff0f3ff0ffc3f0

def z96 : W := mkw 0x0a80223eef000000 0x0080003fff000000

def z97 : W := mkw 0x4140110100bc334c 0x3040000000fc33cc

def z98 : W := mkw 0x2c9744d0f34340b0 0x880700c0f303c030

def z99 : W := mkw 0x000104413104c611 0xeecf00c7f31fce33

def z100 : W := mkw 0x01299d4000b8b400 0xc37fffc000fffc00

def z101 : W := mkw 0x0e2bae6e6d000000 0x03bbff3f7c000000

def z102 : W := mkw 0x043fccc000000000 0x033fffc000000000

def z103 : W := mkw 0x0001064225000000 0x01000fc00f000000

def z104 : W := mkw 0x4368bb2e0cb8314c 0x1130ff380ce031cc

def z105 : W := mkw 0x00140010804200a0 0x7ff400f88fe23fff

def z106 : W := mkw 0x00140010804200a0 0x3af4003880e203f0

def z107 : W := mkw 0x0e9766feef000000 0x008700ffff000000

def z108 : W := mkw 0x00010541100cd610 0xebcf0fc7f01ffe30

def z109 : W := mkw 0x1529ddc000b8bc00 0x4378ffc000fc3c00

def z110 : W := mkw 0x008020188a0000ea 0x3c8000388f0003ff

def z111 : W := mkw 0x15bffdc80afbbc4a 0xc77fffc00ffffc0f

def z112 : W := mkw 0x0068002500940300 0x32f8003f00fc03c0

def z113 : W := mkw 0x206a002550954310 0x800b0007701dc000

def z114 : W := mkw 0x053fddc000b83000 0x037fffc000fc3000

def z115 : W := mkw 0x0001054000089400 0xefcf0fc08f1ffe3f

def z116 : W := mkw 0x003e001080d300a0 0xbaff003880ffc3f0

def z117 : W := mkw 0x007c003580d603a0 0x3afc003f80fe03f0

def z118 : W := mkw 0x203e0010d0d340b0 0x8a7f0000f0ffc030

def z119 : W := mkw 0x20fe70bddaf76bfa 0xbafff03ff0ffc3f0

def z120 : W := mkw 0x0ebfeefeef000000 0x0130fff80f000000

def z121 : W := mkw 0x152b9d4000fbbc00 0xc04b0f0000fffc00

def z122 : W := mkw 0x0ebffefeef622800 0x43ffffffffe23c00

def z123 : W := mkw 0x0068302d08b42348 0x33f8f03f0cfc33cc

def z124 : W := mkw 0x207e0035d0d743b0 0xffff00ffffffffff

def z125 : W := mkw 0x577fdfe704ffbf04 0xc37fffc700fffc00

def z126 : W := mkw 0x20160010d04340b0 0xbaf70038f0e3c3f0

def z127 : W := mkw 0x1fbffffeeffbbc00 0xc3fffffffffffc00

def z128 : W := mkw 0x141744c03143cc11 0xcc0700c0f303cc33

def z129 : W := mkw 0x0128980000b02000 0x0030f00000e00000

def z130 : W := mkw 0x4368b82d08b42348 0x32f8f03f00fc03c0

def z131 : W := mkw 0x00944090824208a2 0x6fc400c08f023e3f

def z132 : W := mkw 0x0e2b8e6665000000 0x000b0f0770000000

def z133 : W := mkw 0x02288a2604000000 0x00080f0700000000

def z134 : W := mkw 0x0eabeeee6f000000 0x010bffc77f000000

def z135 : W := mkw 0x153fddd080fbbca0 0xfbfffff880fffff0

def z136 : W := mkw 0x4268aa2f0c04034c 0x33b8ff3f0c0003cc

def z137 : W := mkw 0x2effeefeefd301a0 0x13bfffffffe001c0

def z138 : W := mkw 0x15bffdd88afbbcea 0xfffffff88fffffff

def z139 : W := mkw 0x152bddc000b9bc00 0xc10bffc0001dfc00

def z140 : W := mkw 0x0cbf44f4e3000000 0x02bf00fff3000000

def z141 : W := mkw 0x207e0035d0d743b0 0x38b0003ff0e003f0

def z142 : W := mkw 0x003e0034c0000000 0x02bf003ff0000000

def z143 : W := mkw 0x6368bb2f1cff73fc 0xbbf8ff3f0cfff3fc

def z144 : W := mkw 0x008060880a000000 0x0100f0c00f000000

def z145 : W := mkw 0x2040000110d743b0 0xb840000000ffc3f0

def z146 : W := mkw 0x0014708808622848 0x73f4f0f80ce23fcc

def z147 : W := mkw 0x001555c0006abc00 0xc37fffc000fffc00

def z148 : W := mkw 0x00000101100cd615 0xec400000001ffe3f

def z149 : W := mkw 0x0ebee8bcca000000 0x0030f03800000000

def z150 : W := mkw 0x0a81267eef000000 0x038f0fffff000000

def z151 : W := mkw 0x20fe70bccaf329ea 0x7ff4f0f88fe23fff

def z152 : W := mkw 0x4301bf4a2d28b44d 0x4500ffc00f003c0f

def z153 : W := mkw 0x4340bb0b0cbc334c 0x3140ff000cfc33cc

def z154 : W := mkw 0x0c9744d0e3000000 0x000700c0f3000000

def z155 : W := mkw 0x627e223fdcd743fc 0xbaff003ffcffc3fc

def z156 : W := mkw 0x003f0676e5000000 0x03bf0fffff000000

def z157 : W := mkw 0x63fefbbfdeff7bfe 0xffffffffffffffff

def z158 : W := mkw 0x043fccf4c0000000 0x03bffffff0000000

def z159 : W := mkw 0x576b8f67049d9704 0x800b0f07001dc000

def z160 : W := mkw 0x008177ca2f28bc4f 0x4500ffc00f003c0f

def z161 : W := mkw 0x4300bb0a0c28304c 0x0100ff000c00300c

def z162 : W := mkw 0x2040000110954310 0x80000000001dc000

def z163 : W := mkw 0x00010743350cd615 0xed400fc00f1ffe3f

def z164 : W := mkw 0x063feeee0c000000 0x03bfffff0c000000

def z165 : W := mkw 0x20160010d04340b0 0x88070000f003c030

def z166 : W := mkw 0x009574d8bb62ecfb 0xfff7f0f8ffe3ffff

def z167 : W := mkw 0x43fcf8bc8af229ea 0x7ff4f0f88fe23fff

def z168 : W := mkw 0x43688b27049c1304 0x32f80f3f00fc03c0

def z169 : W := mkw 0x6240223fdc0443fc 0x3880003ffc0003fc

def z170 : W := mkw 0x0000000110044210 0xa8400000001fc230

def z171 : W := mkw 0x0c964090c2000000 0x0000000000000000

def z172 : W := mkw 0x4240322f0c24234c 0x33f0f03f0ce033cc

def z173 : W := mkw 0x227eaa3fdcd743b0 0xbbffff3ffcffc3f0

def z174 : W := mkw 0x00010743040c9604 0xe3cf0fc70c1ffe0c

def z175 : W := mkw 0x20fe70bddaf76bfa 0xfffff0ffffffffff

def z176 : W := mkw 0x43688b27049c1304 0x23c80f070c1c320c

def z177 : W := mkw 0x0ebfeffeef089400 0xc3ffffffff1ffc00

def z178 : W := mkw 0x4300bb0a0c28304c 0x33f0ff380ce033cc

def z179 : W := mkw 0x404000010004034c 0x30000000000003cc

def z180 : W := mkw 0x153fddc000fbbc00 0xefffffc08ffffe3f

def z181 : W := mkw 0x43fcfbbf8efe3bee 0x7ffcffff8ffe3fff

def z182 : W := mkw 0x410011000028304c 0x000000000000300c

def z183 : W := mkw 0x0ebfeefeef000000 0x003bff3f70000000

def z184 : W := mkw 0x4368bb2f0cbc334c 0x7ffcffff8ffe3fff

def z185 : W := mkw 0x207e0035d0d743b0 0xb870003800ffc3f0

def z186 : W := mkw 0x007e0035c0940300 0x32ff003ff0fc03c0

def z187 : W := mkw 0x15bef8988af328ea 0x7ff4f0f88fe23fff

def z188 : W := mkw 0x207f0475f1d7c7b1 0xfeff00fff3ffcff3

def z189 : W := mkw 0x41400101009c1304 0x00000000001c0000

def z190 : W := mkw 0x437cfbaf0cfe3b4c 0x73fcffff0cfe3fcc

def z191 : W := mkw 0x43689b2704bc3304 0x0378ff0700fc3000

def z192 : W := mkw 0x207e50b5d0f76bb0 0xfbfff0fff0fffff0

def z193 : W := mkw 0x149744d082438ca2 0xcc0700c08303cc33

def z194 : W := mkw 0x00010743350cd615 0xc34f0fc7701ffc00

def z195 : W := mkw 0x4340bb2f0c2c334c 0x3180ff3f0c0033cc

def z196 : W := mkw 0x0228ab2f0c0c1204 0x23f8ff3f0c1c320c

def z197 : W := mkw 0x4140110100fe3bee 0x7c40000000fe3fff

def z198 : W := mkw 0x0e3f8e76e5000000 0x02bf0f3ff0000000

def z199 : W := mkw 0x009420188a4200ea 0x3ef400388fe203ff

def z200 : W := mkw 0x0001074225089405 0xc74f0fc00f1ffc0f

def z201 : W := mkw 0x636a8b27549d5314 0x800b0f07701dc000

def z202 : W := mkw 0x0ebfffffff6efeff 0xffffffffffffffff

def z203 : W := mkw 0x153fddc000fbbcea 0xff7fffc000ffffff

def z204 : W := mkw 0x4368b92c08b83148 0x1378ff3800fc31c0

def z205 : W := mkw 0x43fcfbbf8ebc334c 0x33fcffff8ffc33cc

def z206 : W := mkw 0x4fffffffeffe3bee 0x7ffffffffffe3fff

def z207 : W := mkw 0x43698f67359cd715 0xefcf0fc7ff1ffe3f

def z208 : W := mkw 0x0c9774d8eb6228ea 0x7ff7f0f8ffe23fff

def z209 : W := mkw 0x008070988a2028ea 0x7d80f0f88f003fff

def z210 : W := mkw 0x0000000000000000 0x824f0000001fc000

def z211 : W := mkw 0x207e0237f5d743b5 0xbeff003fffffc3ff

def z212 : W := mkw 0x2e6b8e6775954310 0x800b0f07701dc000

def z213 : W := mkw 0x0e97eedaef000000 0x0107ffc0ff000000

def z214 : W := mkw 0x152b8d4000999400 0xc34f0fc0001ffc00

def z215 : W := mkw 0x3fffffffffffffb0 0xfbfffffffffffff0

def z216 : W := mkw 0x153fddf4c0fbbc00 0xc3fffffff0fffc00

def z217 : W := mkw 0x0ebfeefeefd30000 0x83ffffffffffc000

def z218 : W := mkw 0x43e8fbaf0ebc3b4e 0x77f8ffff0ffc3fcf

def z219 : W := mkw 0x0016000000430000 0x800700000003c000

def z220 : W := mkw 0x153fdfc304ffbe04 0xe3ffffc70cfffe0c

def z221 : W := mkw 0x00000303040c1204 0x23c80f070c1c320c

def z222 : W := mkw 0x0068002400900100 0x1030003800e001c0

def z223 : W := mkw 0x4300bb0b0c2c324c 0x23c8ff070c1c320c

def z224 : W := mkw 0x009470988a6228ea 0x33f0f0380ce033cc

def z225 : W := mkw 0x02bcfabe8e6228ea 0x7ffcffff8fe23fff

def z226 : W := mkw 0x4368bb2f3dbc735d 0x3ff8ff3ffffc33ff

def z227 : W := mkw 0x357fddf4c0fbbda0 0xd37ffff800fffdc0

def z228 : W := mkw 0x43698f67359cd715 0x800b0f07701dc000

def z229 : W := mkw 0x4fffffffefbc334c 0x33fffffffffc33cc

def z230 : W := mkw 0x008177cb3f2cfe5f 0xefcfffc7ff1ffe3f

def z231 : W := mkw 0x041744c000000000 0x000700c000000000

def z232 : W := mkw 0x207e0035d0d743b0 0x903b003f70fdc1c0

def z233 : W := mkw 0x153fcdc000db9c00 0xc00f0fc0001fcc00

def z234 : W := mkw 0x0cbfccd0e3000000 0x033fffc0f3000000

def z235 : W := mkw 0x0ebfeeca2f000000 0x033fffc00f000000

def z236 : W := mkw 0x153fddc000fbbc00 0x803bff0000fdc000

def z237 : W := mkw 0x0ebffefeef6228ea 0x13bfffffffe001c0

def z238 : W := mkw 0x4368bb2f1cbc735c 0xbbffff3ffcfff3fc

def z239 : W := mkw 0x0128b90808b83048 0x33f8ff380cfc33cc

def z240 : W := mkw 0x0268aa2f0c940300 0x33f8ff3f0cfc03c0

def z241 : W := mkw 0x2ac0223fff0443b0 0x3880003fff0003f0

def z242 : W := mkw 0x207f0677f5d743b0 0xbbff0fffffffc3f0

def z243 : W := mkw 0x1f3fdfe665fbbc00 0xc37fffc770fffc00

def z244 : W := mkw 0x043fcdc000089400 0xc37fffc0001ffc00

def z245 : W := mkw 0x002a000000910000 0x800b0000001dc000

def z246 : W := mkw 0x0a81277fff0cd615 0xefcf0fffff1ffe3f

def z247 : W := mkw 0x152b8f43359dd615 0x800b0f07701dc000

def z248 : W := mkw 0x0229ae6e2d000000 0x03bfffffff000000

def z249 : W := mkw 0x20400001100443b0 0x38000000000003f0

def z250 : W := mkw 0x008020188a0000ea 0x10000038000001c0

def z251 : W := mkw 0x0ebffefeef202048 0x33ffffffffe033cc

def z252 : W := mkw 0x637eb83cc8f321e8 0x1030f03800e001c0

def z253 : W := mkw 0x4301bf4b3d2cf65d 0xefcfffc7ff1ffe3f

def z254 : W := mkw 0x008070880a20284a 0x6fc4f0c08f023e3f

def z255 : W := mkw 0x153fddc00028bc00 0x433fffc000003c00

def z256 : W := mkw 0x000107423508d415 0xcd070fc0ff03fc3f

def z257 : W := mkw 0x2effeeffff0443b0 0x3bbfffffff0003f0

def z258 : W := mkw 0x003e0034c0d30000 0x82ff003ff0ffc000

def z259 : W := mkw 0x0000000010004010 0x88070000f003c030

def z260 : W := mkw 0x0ebfeefeef4200a0 0x3bffffffffe203f0

def z261 : W := mkw 0x0200aa0a0c000000 0x0100ff000c000000

def z262 : W := mkw 0x0c9764d8eb000000 0x03b7f0f8ff000000

def z263 : W := mkw 0x42c0223f8e0403ee 0x3c80003f8f0003ff

def z264 : W := mkw 0x0000020335044215 0xaecf0007ff1fc23f

def z265 : W := mkw 0x4268222f0c94034c 0x32f8003f0cfc03cc

def z266 : W := mkw 0x0000000000000000 0x434400c000023c00

def z267 : W := mkw 0x0228ba2e0c202048 0x33f8ff3f0ce033cc

def z268 : W := mkw 0x00000034c0000000 0x0080003ff0000000

def z269 : W := mkw 0x1ebfeefeef438c00 0xc3bfffffff03cc00

def z270 : W := mkw 0x0001044021000000 0x000700c0f3000000

def z271 : W := mkw 0x1dbfddd0e3fbbc00 0xc37fffc0f3fffc00

def z272 : W := mkw 0x0e81efca2f089405 0x4500ffc00f003c0f

def z273 : W := mkw 0x1595fdd88a6abcea 0x7ff4fff88fe23fff

def z274 : W := mkw 0x1fbffdfccafbbc00 0xc37ffff800fffc00

def z275 : W := mkw 0x02bceabe8e000000 0x03bcffff8f000000

def z276 : W := mkw 0x1f81ffca2f28bc00 0x4100ffc00f003c00

def z277 : W := mkw 0x0328bb2e0cb83000 0x03f8ff3f0cfc3000

def z278 : W := mkw 0x0094739b8e6e3aee 0x7ffcffff8ffe3fff

def z279 : W := mkw 0x4f6bbf6f6dbc334c 0x33fbff3f7cfc33cc

def z280 : W := mkw 0x0e81eeca2f000000 0x0100ffc00f000000

def z281 : W := mkw 0x1501dfc22528bc05 0x4500ffc00f003c0f

def z282 : W := mkw 0x207f0777f5dfd7b5 0xffff0fffffffffff

def z283 : W := mkw 0x4368ab2f0c9c134c 0x30880f3f0c1c03cc

def z284 : W := mkw 0x00010743250c1204 0x23cf0fc7ff1c320c

def z285 : W := mkw 0x41d471998afe3bee 0x7ff4f0f88ffe3fff

def z286 : W := mkw 0x20170753f54fd6b5 0xefcf0fc7ff1ffe3f

def z287 : W := mkw 0x00001000006228ea 0x7c40000000e23fff

def z288 : W := mkw 0x1114518000fbbc00 0xc374f0c000fffc00

def z289 : W := mkw 0x777fffffdcfffffc 0xfbfffffffcfffffc

def z290 : W := mkw 0x4328bb0a0cb8304c 0x0378ff000cfc300c

def z291 : W := mkw 0x4368b82c08b02148 0x33f0f0380ce033cc

def z292 : W := mkw 0x4368b92d08bc334c 0x3070f03800fc33cc

def z293 : W := mkw 0x009460988a000000 0x6ff4f0f88f023e3f

def z294 : W := mkw 0x008020080a00004a 0x040000000f00000f

def z295 : W := mkw 0x2effeeffff954310 0x83bfffffff1dc000

def z296 : W := mkw 0x0094409082000000 0x000400c083000000

def z297 : W := mkw 0x003e000110d74210 0xaaff0007f0ffc230

def z298 : W := mkw 0x2efffefffff76bfa 0xffffffffffffffff

def z299 : W := mkw 0x577fffef3dffff5d 0xffffffffffffffff

def z300 : W := mkw 0x4368bb2f0cbc334c 0x0108ff070c1c300c

def z301 : W := mkw 0x0000100000202048 0x3040000000e033cc

def z302 : W := mkw 0x20d470999af76bfa 0xfff4f0f88fffffff

def z303 : W := mkw 0x20ff77ffffffffff 0xffffffffffffffff

def z304 : W := mkw 0x141745c0004b9c00 0xc34f0fc0001ffc00

def z305 : W := mkw 0x0c03044061000000 0x0003000070000000

def z306 : W := mkw 0x0000020225000000 0x00800007ff000000

def z307 : W := mkw 0x357ed8b5d0f76bb0 0xbafff03ff0ffc3f0

def z308 : W := mkw 0x636abb2f5cbd735c 0xb3fbff3f7cfdf3cc

def z309 : W := mkw 0x4340332f0cbc334c 0x30c0003f0cfc33cc

def z310 : W := mkw 0x317e1135d0ffffb0 0xfaff003ff0fffff0

def z311 : W := mkw 0x1fbffffeef28bc00 0x43bfffffff003c00

def z312 : W := mkw 0x577efbaf0cff3b4c 0x33f8ff3f0cfc33cc

def z313 : W := mkw 0x4300b80808202048 0x0000f00000000000

def z314 : W := mkw 0x0c9744d0e34208a2 0x4c0700c0f3020c33

def z315 : W := mkw 0x0229af6f3d0cd615 0xefffffffff1ffe3f

def z316 : W := mkw 0x0014508000622800 0x0030f00000e00000

def z317 : W := mkw 0x357f8d75d0dfd7b0 0xbaff0f3ff0ffc3f0

def z318 : W := mkw 0x0000200808000048 0x308000380c0003cc

def z319 : W := mkw 0x00010743350cd615 0xc50b0fc77f1dfc0f

def z320 : W := mkw 0x207e0034c0d301a0 0x3af4003880e203f0

def z321 : W := mkw 0x6fffffffffff73fc 0xbbfffffffffff3fc

def z322 : W := mkw 0x4328bb2e0c28304c 0x03b8ff3f0c00300c

def z323 : W := mkw 0x00140011904642b0 0xbaff003ff0ffc3f0

def z324 : W := mkw 0x15018d4000089400 0x00000f0000000000

def z325 : W := mkw 0x152a880000910000 0x0000000000000000

def z326 : W := mkw 0x0000000110044210 0x800b0007701dc000

def z327 : W := mkw 0x4368ab2f0c9c1304 0x03b8ff3f0c1c0000

def z328 : W := mkw 0x153f8d4000db9400 0x827f0f0000ffc000

def z329 : W := mkw 0x0ebfeefeef4208a2 0x4fbfffffff020c33

def z330 : W := mkw 0x1000000000438c00 0xc00000000003cc00

def z331 : W := mkw 0x00945090826228a2 0x4f74f0c083e23c33

def z332 : W := mkw 0x0e80e8880a000000 0x0000f00000000000

def z333 : W := mkw 0x00010743350cd615 0xec4b0f07701ffe3f

def z334 : W := mkw 0x00010743350cd615 0x838f0fc7ff1dc000

def z335 : W := mkw 0x0000020335044215 0x6fc400c7ff023e3f

def z336 : W := mkw 0x1515ddc0006abc00 0x4374ffc000e23c00

def z337 : W := mkw 0x153ed88000f32800 0x4374f0c000e23c00

def z338 : W := mkw 0x0001044000008400 0xc00700c00003cc00

def z339 : W := mkw 0x20400237f50443b5 0x3c80003fff0003ff

def z340 : W := mkw 0x00000303040c1204 0x6fcc0fc78f1e3e3f

def z341 : W := mkw 0x206a002550954310 0xb2fb003f70fdc3c0

def z342 : W := mkw 0x0100110000b83000 0x0040000000fc3000

def z343 : W := mkw 0x153fcdc000999400 0x833fffc0001dc000

def z344 : W := mkw 0x0000300808202048 0x1030f03800e001c0

def z345 : W := mkw 0x0ebeeabeef000000 0x00b0f03fff000000

def z346 : W := mkw 0x43008b0204081004 0x00000f0000000000

def z347 : W := mkw 0x009470988a6228ea 0x7c70f03800e23fff

def z348 : W := mkw 0x0001064225000000 0x6fcf0fc7ff023e3f

def z349 : W := mkw 0x043fdcc000622800 0x437fffc000e23c00

def z350 : W := mkw 0x15bfffdbbffffeff 0xffffffffffffffff

def z351 : W := mkw 0x1501ddc000fbbc00 0xc140ffc000fffc00

def z352 : W := mkw 0x141747c3354fde15 0xefcf0fc7ff1ffe3f

def z353 : W := mkw 0x00000101000c1204 0x20400000001c320c

def z354 : W := mkw 0x1fbffefeeff32800 0x03bfffffffe00000

def z355 : W := mkw 0x00944090824208a2 0x7ef400f883e20ff3

def z356 : W := mkw 0x0014001080000000 0x02b4003880000000

def z357 : W := mkw 0x008070880a20284a 0x77f0f0f80fe03fcf

def z358 : W := mkw 0x0ea9eeee2f000000 0x03b8ffff0f000000

def z359 : W := mkw 0x009544d0b342ccb3 0xcc0700c0f303cc33

def z360 : W := mkw 0x0080221bbf0442ff 0x3c80003fff0003ff

def z361 : W := mkw 0x008070880a6228ea 0x7d40f0c00fe23fff

def z362 : W := mkw 0x0200222e0c000000 0x0080003f0c000000

def z363 : W := mkw 0x01bcf9988afa38ea 0x7ffcfff88ffe3fff

def z364 : W := mkw 0x4fbffffeef28304c 0x03bfffffff00300c

def z365 : W := mkw 0x0001074225089405 0x00000f0000000000

def z366 : W := mkw 0x0ebfecfcca000000 0x033ffff800000000

def z367 : W := mkw 0x153fddc031fbfc11 0xcf7fffc0f3fffc33

def z368 : W := mkw 0x153fdfc225fbbc05 0xc77fffc00ffffc0f

def z369 : W := mkw 0x477fffef0cbc334c 0x33ffffff0cfc33cc

def z370 : W := mkw 0x173fffee0cfbbc00 0xc3ffffff0cfffc00

def z371 : W := mkw 0x0ebfefffff0cd615 0x83bfffffff1dc000

def z372 : W := mkw 0x003e0034c0000000 0x0030003800000000

def z373 : W := mkw 0x207e0035d0954310 0x82bf003ff01dc000

def z374 : W := mkw 0x617e1135d0ff73fc 0xbaff003ff0fff3fc

def z375 : W := mkw 0x4394fb9a8e6a38ee 0x7ff4fff88fe23fff

def z376 : W := mkw 0x0001374b3d2cf65d 0xffffffffffffffff

def z377 : W := mkw 0x437ebb2f0cff334c 0xb3ffff3f0cfff3cc

def z378 : W := mkw 0x6368bb3fdcbc73fc 0x3bf8ff3ffcfc33fc

def z379 : W := mkw 0x009566daaf000000 0x03bfffffff000000

def z380 : W := mkw 0x0e2b8e6665000000 0x038f0fc7ff000000

def z381 : W := mkw 0x0000000000000000 0x32f0003800e003c0

def z382 : W := mkw 0x20fe70bccaf329ea 0x1030f03800e001c0

def z383 : W := mkw 0x0000000000000000 0x0000000000000000

def z384 : W := mkw 0x4fffffffffbcf75d 0xffffffffffffffff

def z385 : W := mkw 0x2efee8bddad743b0 0xbafff03ff0ffc3f0

def z386 : W := mkw 0x0001074225089400 0xc3cf0fc7ff1ffc00

def z387 : W := mkw 0x008020188a000000 0x008000388f000000

def z388 : W := mkw 0x009470988a20284a 0x47b4f0f88f003c0f

def z389 : W := mkw 0x43fdffffbffeffff 0xffffffffffffffff

def z390 : W := mkw 0x00000101100cd615 0x80000000001dc000

def z391 : W := mkw 0x0001044000000000 0x030f0fc000000000

def z392 : W := mkw 0x0028880000000000 0x0338ff0000000000

def z393 : W := mkw 0x000106433504c615 0xec8700c7ff03ce3f

def z394 : W := mkw 0x0000000000000000 0x450000c00f003c0f

def z395 : W := mkw 0x009576daaf6228ea 0x7fffffffffe23fff

def z396 : W := mkw 0x4ffefbbfcebc334c 0x33f8ff3f0cfc33cc

def z397 : W := mkw 0x0e3fcee665000000 0x033fffc770000000

def z398 : W := mkw 0x0e2b8f67750cd615 0x800b0f07701dc000

def z399 : W := mkw 0x207e1035d0f76bfa 0xfeff003ff0ffffff

def z400 : W := mkw 0x0000000000000000 0x6c40000000023e3f

def z401 : W := mkw 0x43fcfbbf8efe3bee 0x33f8ff3f0cfc33cc

def z402 : W := mkw 0x0068002500940300 0x00080007001c0000

def z403 : W := mkw 0x4f6b8f67659c1304 0x000b0f07701c0000

def z404 : W := mkw 0x0ebfecfceb000000 0x0037f0f8f3000000

def z405 : W := mkw 0x15bffdd88afbbc00 0xc3fffff88ffffc00

def z406 : W := mkw 0x20400034c00001a0 0x10000038000001c0

def z407 : W := mkw 0x20400035d00443b0 0xbacf003ff01fc3f0

def z408 : W := mkw 0x637eb83dd8f763f8 0xbafff03ff0ffc3f0

def z409 : W := mkw 0x00000000004200a0 0x3840000000e203f0

def z410 : W := mkw 0x00010743350cd615 0xcc0f0fc7f31fcc33

def z411 : W := mkw 0x119471988afbbcea 0xfff4f0f88fffffff

def z412 : W := mkw 0x00010743350cd615 0xa3cb0f077c1df20c

def z413 : W := mkw 0x08800010e3000000 0x00000000f3000000

def z414 : W := mkw 0x00000000000000ea 0x3c000000000003ff

def z415 : W := mkw 0x0014408000420800 0x400400c000020c00

def z416 : W := mkw 0x0a80220a2f000000 0x000000000f000000

def z417 : W := mkw 0x009460988a4208a2 0x4fb4f0f88f020c33

def z418 : W := mkw 0x1fbef8bccaf32800 0x0030f03800e00000

def z419 : W := mkw 0x15bffdd88afbbcea 0xd37ffff800fffdc0

def z420 : W := mkw 0x043ec88000000000 0x0030f00000000000

def z421 : W := mkw 0x0a00022665000000 0x0000000770000000

def z422 : W := mkw 0x4368bb2f1cbcf75d 0xfff8ff3f0cffffff

def z423 : W := mkw 0x1416408000430800 0x0000000000000000

def z424 : W := mkw 0x00010541100cd615 0xef4f0fc0001ffe3f

def z425 : W := mkw 0x2040002550044310 0x0000000770000000

def z426 : W := mkw 0x0000020204000000 0x03880f070c000000

def z427 : W := mkw 0x0ebfeffeef089405 0x47bfffffff003c0f

def z428 : W := mkw 0x0e81feca2f20284a 0x4500ffc00f003c0f

def z429 : W := mkw 0x1fbfffca2ffbbc00 0xc37fffc00ffffc00

def z430 : W := mkw 0x013e990000fb3000 0x837fff0000fff000

def z431 : W := mkw 0x003e000000d30000 0x0030000000e00000

def z432 : W := mkw 0x4240222f3d04435d 0x3c80003fff0003ff

def z433 : W := mkw 0x0e81eefeef000000 0x0180ffffff000000

def z434 : W := mkw 0x00143018886220e8 0x3bf4f0388ce233fc

def z435 : W := mkw 0x20fe203ddad743fa 0xbeff003fffffc3ff

def z436 : W := mkw 0x0080408002000802 0x440000c003000c03

def z437 : W := mkw 0x207e0035d00443b0 0x3abf003ff00003f0

def z438 : W := mkw 0x2cff44f5f3d743b0 0xbaff00fff3ffc3f0

def z439 : W := mkw 0x4368882400900100 0x0000000000000000

def z440 : W := mkw 0x00680327049c1304 0x33f80f3f0cfc33cc

def z441 : W := mkw 0x0000010000089400 0xc0400000001ffc00

def z442 : W := mkw 0x009470999a666afa 0xfffff0ffffffffff

def z443 : W := mkw 0x0e018e4225000000 0x00000f0000000000

def z444 : W := mkw 0x0ebfefffef0c1204 0x23ffffffff1c320c

def z445 : W := mkw 0x0001064335044215 0x2f8f0fc7ff00023f

def z446 : W := mkw 0x0e2b8f67750cd615 0xefcf0fc7ff1ffe3f

def z447 : W := mkw 0x009460988a0000ea 0x3fb4f0f88f0003ff

def z448 : W := mkw 0x1581fdc80a28bc4a 0x4500ffc00f003c0f

def z449 : W := mkw 0x008030188a2020ea 0x3ff0f0388fe033ff

def z450 : W := mkw 0x157fdde500ffbf00 0xf3ffffff00ffffc0

def z451 : W := mkw 0x0c9744d0f300c411 0xcc0700c0f303cc33

def z452 : W := mkw 0x0128890000981000 0x00080f00001c0000

def z453 : W := mkw 0x4369bf6f3dbcf75d 0xb3fbff3f7cfdf3cc

def z454 : W := mkw 0x357fdff7f5ffffb5 0xffffffffffffffff

def z455 : W := mkw 0x0ebfeefeff00c411 0xcfbfffffff03cc33

def z456 : W := mkw 0x577ef8ac08f32948 0x1030f03800e001c0

def z457 : W := mkw 0x153ed98000fbbc00 0xc070f00000fffc00

def z458 : W := mkw 0x00010541310cd615 0xec4700c0f31ffe3f

def z459 : W := mkw 0x007e002500d70300 0xb2ff003f00ffc3c0

def z460 : W := mkw 0x00944090824208a2 0x0000000000000000

def z461 : W := mkw 0x1101174335fffe15 0xefcf0fc7fffffe3f

def z462 : W := mkw 0x20000000104340b0 0x880000000003c030

def z463 : W := mkw 0x009470988a6228ea 0x3af4f03880e203f0

def z464 : W := mkw 0x1c9744d0e3438c00 0xc00700c0f303cc00

def z465 : W := mkw 0x557fddc100ffbf4c 0xf37fffc000ffffcc

def z466 : W := mkw 0x009470988a6228ea 0x3cb0f0388fe003ff

def z467 : W := mkw 0x0168992500bc3300 0x33f8ff3f00fc33c0

def z468 : W := mkw 0x5140110100ffbf4c 0xf040000000ffffcc

def z469 : W := mkw 0x0000000000000000 0x4c0400c083020c33

def z470 : W := mkw 0x003e508000f32800 0xc37ff0c000fffc00

def z471 : W := mkw 0x0a9472beef6228ea 0x7ff4f0ffffe23fff

def z472 : W := mkw 0x00145080006228ea 0x7f74f0c000e23fff

def z473 : W := mkw 0x0000000000000000 0x23c000000c00320c

def z474 : W := mkw 0x009470988a6228ea 0x5374f0f800e23dc0

def z475 : W := mkw 0x206a0035d09543b0 0xb88b003ff01dc3f0

def z476 : W := mkw 0x20c0203dda0443fa 0x3c80003fff0003ff

def z477 : W := mkw 0x0068002510944310 0xbaff003ff0ffc3f0

def z478 : W := mkw 0x0ebffefeef20284a 0x47bfffffff003c0f

def z479 : W := mkw 0x003f0777f50cd615 0xefff0fffff1ffe3f

def z480 : W := mkw 0x00945090826228ea 0x7c4400c083e23fff

def z481 : W := mkw 0x151755c000fbbc00 0xc04700c000fffc00

def z482 : W := mkw 0x2040000000d301a0 0x1000000000e001c0

def z483 : W := mkw 0x2040000110d743b0 0xbacf0007f0ffc3f0

def z484 : W := mkw 0x009470988a6228ea 0x5530f0f80fe03dcf

def z485 : W := mkw 0x4240022704040304 0x0000000700000000

def z486 : W := mkw 0x2002000050014010 0x800300007001c000

def z487 : W := mkw 0x207e0035d0d743b0 0x880f0007f01fc030

def z488 : W := mkw 0x5769ffef0cbcbf4c 0x73f8ffff0cfc3fcc

def z489 : W := mkw 0x4240232f0c0c134c 0x33c80f3f0c1c33cc

def z490 : W := mkw 0x206a002440910100 0x0000000000000000

def z491 : W := mkw 0x00010743350cd615 0xaacf0f07f01fc230

def z492 : W := mkw 0x5368bb2f0cffbf4c 0xf3f8ff3f0cffffcc

def z493 : W := mkw 0x20560035d04743b0 0xb887003ff003c3f0

def z494 : W := mkw 0x00690767359cd715 0xffff0fffffffffff

def z495 : W := mkw 0x0000010000081000 0x03480f00001c3000

def z496 : W := mkw 0x0094729bbf666aff 0x7ff4f0ffffe23fff

def z497 : W := mkw 0x00000303350cd615 0xecc00007ff1ffe3f

def z498 : W := mkw 0x1517ddc0006bbc00 0xc107ffc00003fc00

def z499 : W := mkw 0x0000000110044215 0x2c0000000000023f

def z500 : W := mkw 0x0e95fedaaf6228ea 0x7ff4fff88fe23fff

def z501 : W := mkw 0x153fddc110fffe15 0xef7fffc000fffe3f

def z502 : W := mkw 0x4168990100bc334c 0x3378ff0000fc33cc

def z503 : W := mkw 0x00fc70bd8af62bea 0x7ffcf0ff8ffe3fff

def z504 : W := mkw 0x43e8bb3f8ebc33ee 0x3ff8ff3f8ffc33ff

def z505 : W := mkw 0x00140010804200a0 0x0804000080020030

def z506 : W := mkw 0x140144c000008c00 0x400000c000000c00

def z507 : W := mkw 0x0ebfeefeef000000 0x6fffffffff023e3f

def z508 : W := mkw 0x01289b0304bc3204 0x23f8ff070cfc320c

def z509 : W := mkw 0x143f44c000d38c00 0xc27f00c000ffcc00

def z510 : W := mkw 0x009567dbbf0cd615 0xefffffffff1ffe3f

def z511 : W := mkw 0x4241276f3d0cd75d 0xffcf0fffff1fffff

def z512 : W := mkw 0x153fdfc225fbbc00 0xc3ffffc7fffffc00

def z513 : W := mkw 0x207e0034c0d301a0 0x12bf003ff0e001c0

def z514 : W := mkw 0x0081275bbf0cd6ff 0xffcf0fffff1fffff

def z515 : W := mkw 0x4140130304bc334c 0x33c80f070cfc33cc

def z516 : W := mkw 0x4fe9ffef2fbc334c 0x33f8ffff0ffc33cc

def z517 : W := mkw 0x0e81eeca2f000000 0x038fffc7ff000000

def z518 : W := mkw 0x0000000110044210 0xefcf00c7ff1ffe3f

def z519 : W := mkw 0x357ed8b4c0f329a0 0x1030f03800e001c0

def z520 : W := mkw 0x1501dfc3352cfe15 0xefcfffc7ff1ffe3f

def z521 : W := mkw 0x009470880a62284a 0x4774f0c00fe23c0f

def z522 : W := mkw 0x2effefffffdfd7b5 0xffffffffffffffff

def z523 : W := mkw 0x143fccc000438c00 0xc33fffc00003cc00

def z524 : W := mkw 0x0a9462beef000000 0x03b4f0ffff000000

def z525 : W := mkw 0x00be70bcca6228ea 0x7ffff0ffffe23fff

def z526 : W := mkw 0x4ffef8bccab02148 0x1030f03800e001c0

def z527 : W := mkw 0x0a80203cca000000 0x0000003800000000

def z528 : W := mkw 0x0ebee8bcca000000 0x02bff03ff0000000

def z529 : W := mkw 0x577ffdec08fbbd48 0xd37ffff800fffdc0

def z530 : W := mkw 0x1fbffffeeffbbcea 0xffffffffffffffff

def z531 : W := mkw 0x0000000000d30000 0x8040000000ffc000

def z532 : W := mkw 0x357fddc110ffffb0 0xfb7fffc000fffff0

def z533 : W := mkw 0x2e7f8e77f5d743b0 0xbaff0f3ff0ffc3f0

def z534 : W := mkw 0x0ebfeefeef0000ea 0x3fbfffffff0003ff

def z535 : W := mkw 0x000106423500c411 0xcf8f0fc7ff03cc33

def z536 : W := mkw 0x4effeeffef04034c 0x33bfffffff0003cc

def z537 : W := mkw 0x0001074225089405 0x478f0fc7ff003c0f

def z538 : W := mkw 0x4ac0223fef04034c 0x3080003fff0003cc

def z539 : W := mkw 0x008020188a0000ea 0x7fc400f88f023fff

def z540 : W := mkw 0x43fcf8bc8af229ea 0x1030f03800e001c0

def z541 : W := mkw 0x4141174335bcf75d 0xffcf0fc7ffffffff

def z542 : W := mkw 0x207f0777f5dfd7b5 0xbaff0f3ff0ffc3f0

def z543 : W := mkw 0x4369bf6f0cbcb74c 0xf3ffffff0cffffcc

def z544 : W := mkw 0x207e000110d743b0 0xba7f000000ffc3f0

def z545 : W := mkw 0x009470988a6228ea 0x4d04f0c08f023c3f

def z546 : W := mkw 0x0000000000000000 0x028f0007f0000000

def z547 : W := mkw 0x4369bf6f2dbc334c 0x33fffffffffc33cc

def z548 : W := mkw 0x153fdcc000f3ac00 0xc037f0c000e3cc00

def z549 : W := mkw 0x000104403100c411 0x800300007001c000

def z550 : W := mkw 0x00160010c0000000 0x00070000f0000000

def z551 : W := mkw 0x00000303350c5215 0x2fc80f07ff1c323f

def z552 : W := mkw 0x0000000000000000 0x038400c08f000000

def z553 : W := mkw 0x0001054000089400 0x800b0f00001dc000

def z554 : W := mkw 0x008070880a20284a 0x0000f00000000000

def z555 : W := mkw 0x0000100000622800 0x4040000000e23c00

def z556 : W := mkw 0x0c8144c023000000 0x000000c003000000

def z557 : W := mkw 0x00000010800000a0 0x38800038800003f0

def z558 : W := mkw 0x0001074225089405 0x6fc40fc08f023e3f

def z559 : W := mkw 0x0e95eedaaf000000 0x03b4fff88f000000

def z560 : W := mkw 0x04bffcd88a6228ea 0x7ffffff88fe23fff

def z561 : W := mkw 0x217e9935d0ff73b0 0xbbffff3ff0fff3f0

def z562 : W := mkw 0x1100110110fffe15 0xec40000000fffe3f

def z563 : W := mkw 0x0fbffffeefb83000 0x03fffffffffc3000

def z564 : W := mkw 0x347f44f5d0d7cfb0 0xfaff00fff0ffcff0

def z565 : W := mkw 0x000010000020284a 0x4400000000003c0f

def z566 : W := mkw 0x0000000000000000 0x2ac4000080020230

def z567 : W := mkw 0x207e002550d74310 0x827f000770ffc000

def z568 : W := mkw 0x2041074335dfd7b5 0xffcf0fc7ffffffff

def z569 : W := mkw 0x00001000006228ea 0x1000000000e001c0

def z570 : W := mkw 0x009575d88a6abcea 0xfffffff88fffffff

def z571 : W := mkw 0x0401ccc000000000 0x0100ffc000000000

def z572 : W := mkw 0x00145090806228a0 0x7bf4f0f880e23ff0

def z573 : W := mkw 0x009460988a4208ea 0x7c8400f88f020fff

def z574 : W := mkw 0x1100110000fbbcea 0xfc40000000ffffff

def z575 : W := mkw 0x008030188a6228ea 0x7cc000388fe23fff

def z576 : W := mkw 0x2afe223fffd743b0 0xbaff003fffffc3f0

def z577 : W := mkw 0x20170450f143c4b1 0xcc0700c0f303cc33

def z578 : W := mkw 0x0eabae7eef000000 0x008b0f3fff000000

def z579 : W := mkw 0x437ebb3fccbc334c 0x33ffff3ffcfc33cc

def z580 : W := mkw 0x42d472bf8e662bee 0x7ff4f0ff8fe23fff

def z581 : W := mkw 0x0c9746d2e7000000 0x038f0fc7ff000000

def z582 : W := mkw 0x4368ba2f0cb4234c 0x30b0f03f0ce003cc

def z583 : W := mkw 0x4200220a0c00004c 0x000000000c00000c

def z584 : W := mkw 0x043fcec225000000 0x03bfffc7ff000000

def z585 : W := mkw 0x2040100110f76bfa 0xfc40000000ffffff

def z586 : W := mkw 0x353fddd0d0fbfcb0 0xcb7fffc0f0fffc30

def z587 : W := mkw 0x4240202c08000148 0x10000038000001c0

def z588 : W := mkw 0x003e0034c04200a0 0x3aff003ff0e203f0

def z589 : W := mkw 0x4fffefffef9c1304 0x03bfffffff1c0000

def z590 : W := mkw 0x1101154000fbbc00 0xc34f0fc000fffc00

def z591 : W := mkw 0x00000101100cd615 0xefc400c08f1ffe3f

def z592 : W := mkw 0x001557c3356efe15 0xefffffc7fffffe3f

def z593 : W := mkw 0x57ffffff8effbfee 0xffffffff8fffffff

def z594 : W := mkw 0x00be60bcca000000 0x03bff0ffff000000

def z595 : W := mkw 0x4380fb8a0e28384e 0x4500ffc00f003c0f

def z596 : W := mkw 0x003f054000db9400 0xc37f0fc000fffc00

def z597 : W := mkw 0x356b8d65509dd710 0x800b0f07701dc000

def z598 : W := mkw 0x009547d3b74edeb7 0xefcf0fc7ff1ffe3f

def z599 : W := mkw 0x20560011d0d743b0 0xb8470000f0ffc3f0

def z600 : W := mkw 0x009460988a000000 0x0030f03800000000

def z601 : W := mkw 0x0ebef8bcca6228ea 0x1030f03800e001c0

def z602 : W := mkw 0x0000300808202048 0x0100f0000c00300c

def z603 : W := mkw 0x000104403100c411 0xefc700c0ff03fe3f

def z604 : W := mkw 0x20967098da6368fa 0xfff7f0f8ffe3ffff

def z605 : W := mkw 0x00001101106efeff 0xfc40000000ffffff

def z606 : W := mkw 0x000000001000c411 0xcc0000000003cc33

def z607 : W := mkw 0x2efee8bccad301a0 0x1030f03800e001c0

def z608 : W := mkw 0x0000010000089405 0x4400000000003c0f

def z609 : W := mkw 0x153fddc000fbbc00 0x4130ffc000e03c00

def z610 : W := mkw 0x207e0034d0d341b0 0x98370038f0e3c1f0

def z611 : W := mkw 0x1500d88000202800 0x0000f00000000000

def z612 : W := mkw 0x43689b2704bc334c 0x30480f0700fc33cc

def z613 : W := mkw 0x153ed88000f32800 0x827ff00000ffc000

def z614 : W := mkw 0x2054001190d743b0 0xbaf4003880ffc3f0

def z615 : W := mkw 0x00140010804200a0 0x1030003800e001c0

def z616 : W := mkw 0x0001044021008401 0x440000c003000c03

def z617 : W := mkw 0x00001000006228ea 0x7fc400c08fe23fff

def z618 : W := mkw 0x0228a82c08000000 0x0030f03800000000

def z619 : W := mkw 0x00000303140cd615 0xefc80f070c1ffe3f

def z620 : W := mkw 0x20000010d00040b0 0x08000000f0000030

def z621 : W := mkw 0x4140100000b02148 0x1000000000e001c0

def z622 : W := mkw 0x00010743350cd615 0xac8b0f07ff1dc23f

def z623 : W := mkw 0x00be70988af328ea 0xfffff0f88fffffff

def z624 : W := mkw 0x0001054000089400 0x41000fc000003c00

def z625 : W := mkw 0x0014508000622800 0x6ff4f0c08fe23e3f

def z626 : W := mkw 0x04bfecd88a000000 0x03bffff88f000000

def z627 : W := mkw 0x000105403108d411 0xcf4f0fc0f31ffc33

def z628 : W := mkw 0x009470988a6228ea 0x13b4f0f88fe001c0

def z629 : W := mkw 0x009470988a622800 0x43f4f0f88fe23c00

def z630 : W := mkw 0x0abe223eef000000 0x02bf003fff000000

def z631 : W := mkw 0x00010743250c9605 0x67c80fc70f1c3e0f

def z632 : W := mkw 0x1403044000018400 0x800300000001c000

def z633 : W := mkw 0x009577daaf6abcef 0x7ff4fff88fe23fff

def z634 : W := mkw 0x0028002400000000 0x02b8003f00000000

def z635 : W := mkw 0x01299f4335bcf615 0xefffffc7fffffe3f

def z636 : W := mkw 0x207e0135d0dfd7b5 0xfeff003ff0ffffff

def z637 : W := mkw 0x0000000100040200 0x22c80007001c0200

def z638 : W := mkw 0x0000508000202800 0x4100f0c000003c00

def z639 : W := mkw 0x141754c00063ac00 0xc377f0c000e3fc00

def z640 : W := mkw 0x20d470bdda666bfa 0x7ff4f0ffffe23fff

def z641 : W := mkw 0x2040010110dfd7b5 0xfc40000000ffffff

def z642 : W := mkw 0x0a80223eef0000ea 0x3c80003fff0003ff

def z643 : W := mkw 0x0e81efcb3f0cd615 0xefcfffc7ff1ffe3f

def z644 : W := mkw 0x0ebfeeffff044210 0xabffffffff1fc230

def z645 : W := mkw 0x206b0767759dd715 0x800b0f07701dc000

def z646 : W := mkw 0x20410777f50cd7b5 0xffcf0fffff1fffff

def z647 : W := mkw 0x0040002500040300 0x3080003f000003c0

def z648 : W := mkw 0x4168112500bc334c 0x32f8003f00fc33cc

def z649 : W := mkw 0x153fdfc335fffe15 0xc37fffc770fffc00

def z650 : W := mkw 0x0ebef8bcca6228ea 0x7ff4f0f88fe23fff

def z651 : W := mkw 0x207e303dd8f763f8 0xbbfff03ffcfff3fc

def z652 : W := mkw 0x0c9747d3f70cd615 0xefcf0fc7ff1ffe3f

def z653 : W := mkw 0x1fbffffffffffe15 0xeffffffffffffe3f

def z654 : W := mkw 0x20160010c04300a0 0x0000000000000000

def z655 : W := mkw 0x20160011d04742b0 0xaacf0007f01fc230

def z656 : W := mkw 0x0014000000420000 0x0274000000e20000

def z657 : W := mkw 0x437cbb3f8cfe33ec 0x3bfcff3f8cfe33fc

def z658 : W := mkw 0x247fccf5d0d743b0 0xbbfffffff0ffc3f0

def z659 : W := mkw 0x5fffffffefffbf4c 0xf3ffffffffffffcc

def z660 : W := mkw 0x110011000028bc00 0x4000000000003c00

def z661 : W := mkw 0x206a002550954310 0xaacf0007f01fc230

def z662 : W := mkw 0x207f0575d0dfd7b0 0xfbff0ffff0fffff0

def z663 : W := mkw 0x0000100000202000 0x0370f00000e03000

def z664 : W := mkw 0x113e110000fbbc00 0xc27f000000fffc00

def z665 : W := mkw 0x042b8c4000000000 0x000b0f0000000000

def z666 : W := mkw 0x4140310908bc334c 0x33f0f0380cfc33cc

def z667 : W := mkw 0x153ffdc808fbbc48 0xf3fffff80cffffcc

def z668 : W := mkw 0x153fddc110fffe10 0xebffffc7f0fffe30

def z669 : W := mkw 0x153ed98000fb3800 0x0378ff0000fc3000

def z670 : W := mkw 0x4368bb2f0cfe3bee 0x7ff8ff3f0cfe3fff

def z671 : W := mkw 0x009470988a202048 0x33f4f0f88fe033cc

def z672 : W := mkw 0x203e0034d04340b0 0x8abf003ff003c030

def z673 : W := mkw 0x4ffffefeefb02148 0x13bfffffffe001c0

def z674 : W := mkw 0x00000000004208a2 0x4c00000000020c33

def z675 : W := mkw 0x576bbf6f0cbdb74c 0xb3fbff3f0cfdf3cc

def z676 : W := mkw 0x1f2b8f6665999400 0x800b0f07701dc000

def z677 : W := mkw 0x207e0337d4df53b4 0xbbff0f3ffcfff3fc

def z678 : W := mkw 0x0000200808000000 0x03b0f0380c000000

def z679 : W := mkw 0x002a002440000000 0x000b000770000000

def z680 : W := mkw 0x00010743350cd615 0x6d800fc7ff003e3f

def z681 : W := mkw 0x0028000000900000 0x0278000000fc0000

def z682 : W := mkw 0x009471999a6efeff 0xfff4f0f88fffffff

def z683 : W := mkw 0x20680035d09443b0 0x3af8003ff0fc03f0

def z684 : W := mkw 0x0000000110044210 0x28800007f0000230

def z685 : W := mkw 0x206a002550d743b0 0xb84b000770ffc3f0

def z686 : W := mkw 0x35fffdfddafffffa 0xffffffffffffffff

def z687 : W := mkw 0x20fe60bddad743b0 0xbbfff0ffffffc3f0

def z688 : W := mkw 0x0000000000000000 0x2c8000008f00023f

def z689 : W := mkw 0x00011743356efeff 0xffcf0fc7ffffffff

def z690 : W := mkw 0x009460988a4200a0 0x3bf4f0f88fe203f0

def z691 : W := mkw 0x003e0035d0044210 0xaaff003ff01fc230

def z692 : W := mkw 0x637fbf7ffdfff7fd 0xffffffffffffffff

def z693 : W := mkw 0x20540035d04643b0 0x3af4003ff0e203f0

def z694 : W := mkw 0x0040000100940300 0x3040000000fc03c0

def z695 : W := mkw 0x2068002510d743b0 0xbaf8003f00ffc3f0

def z696 : W := mkw 0x00800010820000a2 0x0c00000083000033

def z697 : W := mkw 0x00141010806228ea 0x7ef4003880e23fff

def z698 : W := mkw 0x0effeeffef940300 0x33fffffffffc03c0

def z699 : W := mkw 0x573fffca0cfbbc4c 0xc37fffc00cfffc0c

def z700 : W := mkw 0x152b8f43359dd615 0xefcf0fc7ff1ffe3f

def z701 : W := mkw 0x1100100000f32800 0x0000000000e00000

def z702 : W := mkw 0x0000000031004011 0x0c000000f3000033

def z703 : W := mkw 0x003f074335dfd615 0xefff0fc7fffffe3f

def z704 : W := mkw 0x0ebee8bcca000000 0x03b4f0f88f000000

def z705 : W := mkw 0x637ebb3fccff33ec 0x33f8ff3f0cfc33cc

def z706 : W := mkw 0x5701ffca0c28bc4c 0x4100ffc00c003c0c

def z707 : W := mkw 0x04bfeedaaf000000 0x03bfffffff000000

def z708 : W := mkw 0x01019d400028b400 0xc34fffc0001ffc00

def z709 : W := mkw 0x153fddc000fbbc00 0xc03fffc000ffcc00

def z710 : W := mkw 0x2effeefeef910100 0x03bfffffff000000

def z711 : W := mkw 0x565766ef0c478f4c 0xf08700ff0c03cfcc

def z712 : W := mkw 0x0128990000b83000 0x837fff0000fff000

def z713 : W := mkw 0x153fddc000fbbc00 0xc170ffc000fffc00

def z714 : W := mkw 0x013ed98000fb3800 0xc37fffc000fffc00

def z715 : W := mkw 0x4368bb2f3dbcf75d 0xfff8ff3fffffffff

def z716 : W := mkw 0x4be8bb2f2fbc334c 0x33f8ff3f0ffc33cc

def z717 : W := mkw 0x0ebfeefeef000000 0x010fffc7ff000000

def z718 : W := mkw 0x247fccc110d743b0 0xbb7fffc000ffc3f0

def z719 : W := mkw 0x153fddc000fbbc00 0xebffffc080fffe30

def z720 : W := mkw 0x207e0035d0d743b0 0xb2fb003f70fdc3c0

def z721 : W := mkw 0x1dbfddd0c2fbbc00 0xc37fffc000fffc00

def z722 : W := mkw 0x0e81eeca2f000000 0x0180ffc7ff000000

def z723 : W := mkw 0x0168992400b83100 0x1378ff3800fc31c0

def z724 : W := mkw 0x2ec1eecb3fd743b0 0xb940ffc00fffc3f0

def z725 : W := mkw 0x0a80223fff044215 0x0080003fff000000

def z726 : W := mkw 0x009544d0a34208a2 0x4c0700c0f3020c33

def z727 : W := mkw 0x15abad588a9994ea 0xbc8b0f388f1dc3ff

def z728 : W := mkw 0x4368bb2e0cb8314c 0x1030ff3800e001c0

def z729 : W := mkw 0x43fccbb786de1ba6 0x4c0c0fc7831e0c33

def z730 : W := mkw 0x4368ba2e0cb02148 0x33f8ff3f0ce033cc

def z731 : W := mkw 0x043fcef6e5000000 0x03bfffffff000000

def z732 : W := mkw 0x357e8835d0d743b0 0xbaff003ff0ffc3f0

def z733 : W := mkw 0x0ebfeefeef420800 0x43bfffffff020c00

def z734 : W := mkw 0x00bf66feef000000 0x03bfffffff000000

def z735 : W := mkw 0x357fddf4c0fbbda0 0xfbfffff880fffff0

def z736 : W := mkw 0x0c9544d0a34208a2 0x4c0400c083020c33

def z737 : W := mkw 0x0ebfeeee6f000000 0x033fffc77f000000

def z738 : W := mkw 0x1ebfeefeef018400 0x83bfffffff01c000

def z739 : W := mkw 0x4168992500bc334c 0x33f8ff3f00fc33cc

def z740 : W := mkw 0x4dd755d1e3bc334c 0x304700c0f3fc33cc

def z741 : W := mkw 0x207e0035d0d743b0 0xb8bb003ff0fdc3f0

def z742 : W := mkw 0x2240223fdc0443b0 0x3880003ffc0003f0

def z743 : W := mkw 0x4369bc6c39b0e559 0xdc37f0f8f3e3cdf3

def z744 : W := mkw 0x0228aa2e0c000000 0x33f8ff3f0ce003c0

def z745 : W := mkw 0x009577dbbf6efeff 0x903bff3f70fdc1c0

def z746 : W := mkw 0x4368bb2f2dbc334c 0x33f8ff3ffffc33cc

def z747 : W := mkw 0x0ebfeefeef000005 0x07bfffffff00000f

def z748 : W := mkw 0x0001264a2d000000 0x03bfffffff000000

def z749 : W := mkw 0x153fddc000fbbc00 0xe3ffffc00cfffe0c

def z750 : W := mkw 0x0268ab2f0c9c1304 0x33f8ff3f0cfc33cc

def z751 : W := mkw 0x0ebfeefeef000000 0x2bffffffff020230

def z752 : W := mkw 0x207f0776e5db95a5 0x55300ff80fe03dcf

def z753 : W := mkw 0x4368bb2f3dbc735d 0xbfffff3ffffff3ff

def z754 : W := mkw 0x0c9744d0e34208a2 0x000700c0f3000000

def z755 : W := mkw 0x0ebee9bdda0cd615 0xec70f038001ffe3f

def z756 : W := mkw 0x206a0035d0d743b0 0xb8cb003ff0ffc3f0

def z757 : W := mkw 0x0ebfeefeef000000 0x003ffffff3000000

def z758 : W := mkw 0x153fddc000fbbcea 0xd37fffc000fffdc0

def z759 : W := mkw 0x353fddd0c0fbbca0 0xc37fffc000fffc00

def z760 : W := mkw 0x0ebfeefeef000000 0x43ffffffff023c00

def z761 : W := mkw 0x4300bb0a0c28304c 0x1130ff380ce031cc

def z762 : W := mkw 0x01299d4000b8b400 0x837bff0000fdf000

def z763 : W := mkw 0x0ebfeefeef4208a2 0x03bfffffff000000

def z764 : W := mkw 0x1ebfeefeef438ca2 0xcfbfffffff03cc33

def z765 : W := mkw 0x4368bb2f0cbc334c 0x33ffff3ffcfc33cc

def z766 : W := mkw 0x0268aa2e0c900100 0x13b8ff3f0ce001c0

def z767 : W := mkw 0x0a80aa3eef000000 0x0180ff3fff000000

def z768 : W := mkw 0x0ebfeefeef000000 0x23ffffffff00320c

def z769 : W := mkw 0x153fddc000fbbca2 0xcf7fffc000fffc33

def z770 : W := mkw 0x02beeabece000000 0x03bfffffff000000

def z771 : W := mkw 0x003e8834c0000000 0x03bfff3ff0000000

def z772 : W := mkw 0x4140110110feffff 0xfc40000000ffffff

def z773 : W := mkw 0x007c003590d643b0 0xbaff003ff0ffc3f0

def z774 : W := mkw 0x009470988a6228ea 0x7ffff0ffffe23fff

def z775 : W := mkw 0x4368ba2f0cb4234c 0x33b8ff3f0ce003cc

def z776 : W := mkw 0x009544d0a3428ca3 0x4c0400c083020c33

def z777 : W := mkw 0x4368ab2f0c9c1304 0x33f8ff3f0cfc03c0

def z778 : W := mkw 0x0e95eefeef000000 0x03b4ffffff000000

def z779 : W := mkw 0x247fccf5d00443b0 0x3bbffffff00003f0

def z780 : W := mkw 0x003e001190d742b0 0xbaff003ff0ffc3f0

def z781 : W := mkw 0x577fdde400fbbd00 0xc37fffc000fffc00

def z782 : W := mkw 0x637e8835d0d743b0 0xbaff003ff0ffc3f0

def z783 : W := mkw 0x3541ddf5d02cffb0 0x7980fffff0003ff0

def z784 : W := mkw 0x207e002550d74310 0xb2ff003f70ffc3c0

def z785 : W := mkw 0x009544d082428ca2 0xcc0700c08303cc33

def z786 : W := mkw 0x003e0034c0d300a0 0xbaff003ff0ffc3f0

def z787 : W := mkw 0x2ac0223fff0443fa 0x3c80003fff0003ff

def z788 : W := mkw 0x4368b92c08b83148 0x1038ff3800fc01c0

def z789 : W := mkw 0x2e7e8835d0d743b0 0xbaff003ff0ffc3f0

def z790 : W := mkw 0x153fcdc000999400 0x803bff00001dc000

def z791 : W := mkw 0x2ac0223fff0443b5 0x3c80003fff0003ff

def z792 : W := mkw 0x0014528335666a15 0x6ff4f0c7ffe23e3f

def z793 : W := mkw 0x149744d0b343ccb3 0xcc0700c0f303cc33

def z794 : W := mkw 0x1501ddc00028bc00 0xc10bffc0001dfc00

def z795 : W := mkw 0x0e95eedaaf000000 0x03bfffffff000000

def z796 : W := mkw 0x207e0035d0d743b5 0xbeff003ff0ffc3ff

def z797 : W := mkw 0x1dbfddd0e3fbbca2 0xcf7fffc0f3fffc33

def z798 : W := mkw 0x143fccc000d38c00 0xc37fffc000ffcc00

def z799 : W := mkw 0x0200ba0a0c202048 0x33f0ff380ce033cc

def z800 : W := mkw 0x1ebfeefeef430800 0x03bfffffff000000

def z801 : W := mkw 0x0ebfeefeef420000 0x03ffffffffe20000

def z802 : W := mkw 0x0401cec225000000 0x038fffc7ff000000

def z803 : W := mkw 0x009470988a6228ea 0xfffff0f88fffffff

def z804 : W := mkw 0x0a80223fff044210 0x2880003fff000230

def z805 : W := mkw 0x20c0223fff0443ff 0x3c80003fff0003ff

def z806 : W := mkw 0x347e40b5d0d74bb0 0xbaff003ff0ffc3f0

def z807 : W := mkw 0x0001074225089400 0xefcf0fc7ff1ffe3f

def z808 : W := mkw 0x6316bb1adc6b70fc 0x8907ff00fc03f03c

def z809 : W := mkw 0x0e3fcee665000000 0x03bfffc7ff000000

def z810 : W := mkw 0x1529ddc000b8bc00 0xc37fffc000fffc00

def z811 : W := mkw 0x1c9744d0e3438ca2 0xcc0700c0f303cc33

def z812 : W := mkw 0x0ebfeefeef000048 0x33bfffffff0003cc

def z813 : W := mkw 0x4368bb2f1cbcf75d 0xb3f8ff3f0cfdf3cc

def z814 : W := mkw 0x152bddc000b9bc00 0x800bff00001dc000

def z815 : W := mkw 0x2efef8bccaf329ea 0x1030f03800e001c0

def z816 : W := mkw 0x6140110110ff7bfe 0xfc40000000ffffff

def z817 : W := mkw 0x00143018886220e8 0x7ff4f0f88fe23fff

def z818 : W := mkw 0x20fe40b5d2d74bb2 0xffff00ffffffffff

def z819 : W := mkw 0x349744d0d243ccb2 0xcc0700c0f303cc33

def z820 : W := mkw 0x0ebfeefeef000000 0x2fbfffffff00023f

def z821 : W := mkw 0x207e8835d0d743b0 0xbbffff3ff0ffc3f0

def z822 : W := mkw 0x0ebfeefeef4208a2 0x6fffffffff023e3f

def z823 : W := mkw 0x0a9566feef000000 0x03bfffffff000000

def z824 : W := mkw 0x20540035d04643b0 0xbaff003ff0ffc3f0

def z825 : W := mkw 0x0ebfeefeef0000ea 0x13bfffffff0001c0

def z826 : W := mkw 0x4368bb2e0cb83148 0x13f8ff3f0cfc31c0

def z827 : W := mkw 0x11299d4000fbbc00 0xc37fffc000fffc00

def z828 : W := mkw 0x153fcdc000db9400 0x837fffc000ffc000

def z829 : W := mkw 0x0ebfeefeef000000 0x33ffffffffe003c0

def z830 : W := mkw 0x153fddc000fbbc00 0xc10fffc0001ffc00

def z831 : W := mkw 0x557fddc000fbbd48 0xd37fffc000fffdc0

def z832 : W := mkw 0x149670988a6328ea 0x7ff4f0f88fe23fff

def z833 : W := mkw 0x000115400028b400 0xc37fffc000fffc00

def z834 : W := mkw 0x6240222f1c0443fc 0x3880003f0c0003fc

def z835 : W := mkw 0x6140110110bd735c 0xb040000000fdf3cc

def z836 : W := mkw 0x0014708808622848 0x7ff4f0f88fe23fff

def z837 : W := mkw 0x152b9d4000b9b400 0x810bff00001df000

def z838 : W := mkw 0x013f9d4000fbb400 0xc37fffc000fffc00

def z839 : W := mkw 0x0ebfeefeef0000a2 0x0fbfffffff000033

def z840 : W := mkw 0x0e2b9e66656228ea 0x7c4b0f0770e23fff

def z841 : W := mkw 0x42c0223fbf0443ff 0x3c80003fff0003ff

def z842 : W := mkw 0x00010541100cd610 0xefcf0fc7ff1ffe3f

def z843 : W := mkw 0x0228bb2f0c2c324c 0x33f8ff3f0cfc33cc

def z844 : W := mkw 0x357fddf4c0fbbda0 0xd3fffffff0fffdc0

def z845 : W := mkw 0x0eabeeee6f000000 0x000bff0770000000

def z846 : W := mkw 0x008070988a2028ea 0x7ff0f0f88fe03fff

def z847 : W := mkw 0x0e2bae6e6d000000 0x03bfffffff000000

def z848 : W := mkw 0x153fddc000fbbca0 0xfb7fffc000fffff0

def z849 : W := mkw 0x0128bb0b0cbc324c 0x33f8ff3f0cfc33cc

def z850 : W := mkw 0x153eda8335f76a15 0x2cb0f007ffe0023f

def z851 : W := mkw 0x15bfddd082fbbca2 0xefffffc08ffffe3f

def z852 : W := mkw 0x20ea70ad5ab56b5a 0xc50bf0c77f1dfc0f

def z853 : W := mkw 0x2c9744d0f34348b2 0xcc0700c0f303cc33

def z854 : W := mkw 0x007e002510d74310 0xbaff003ff0ffc3f0

def z855 : W := mkw 0x4240222f1c04435c 0x3880003ffc0003fc

def z856 : W := mkw 0x2c9744d0e34300a0 0x000700c0f3000000

def z857 : W := mkw 0x0080220b3f04425f 0x2c800007ff00023f

def z858 : W := mkw 0x4368bb2f0cbc334c 0x30b8ff3f0cfc03cc

def z859 : W := mkw 0x043fddc0006abc00 0xc37fffc000fffc00

def z860 : W := mkw 0x00003008086228ea 0x7ff4f0f88fe23fff

def z861 : W := mkw 0x001545c000089400 0xc37fffc0001ffc00

def z862 : W := mkw 0x63fef8bccaf329ea 0x1030f03800e001c0

def z863 : W := mkw 0x153fddc000fbbc4a 0xc77fffc000fffc0f

def z864 : W := mkw 0x4368ba2e0cb02148 0x1038ff3f00e001c0

def z865 : W := mkw 0x4168b90908bc334c 0x33f8ff380cfc33cc

def z866 : W := mkw 0x152bddc000b9bc00 0xc37bffc000fdfc00

def z867 : W := mkw 0x4368ba2e0cb02148 0x1130ff380ce001c0

def z868 : W := mkw 0x0e3feeee6d000000 0x03bfffff7c000000

def z869 : W := mkw 0x0128990000b83000 0x33f8ff3800fc33c0

def z870 : W := mkw 0x0e3fae7eed000000 0x03bfff3ffc000000

def z871 : W := mkw 0x0228ba2e0c202048 0x13b8ff3f0ce001c0

def z872 : W := mkw 0x153fdde400fbbc00 0xc3ffffff00fffc00

def z873 : W := mkw 0x6ac0223fff0443fc 0x3880003fff0003fc

def z874 : W := mkw 0x009470988a202048 0x7ff4f0f88fe23fff

def z875 : W := mkw 0x6240222f5c04435c 0x3080003f7c0003cc

def z876 : W := mkw 0x003e880000d30000 0x837fff0000ffc000

def z877 : W := mkw 0x0ebfeefeef4208ea 0x7fbfffffff020fff

def z878 : W := mkw 0x153fddc021fbbc00 0xc37fffc0f3fffc00

def z879 : W := mkw 0x00944393864e1aa6 0x6fcc0fc78f1e3e3f

def z880 : W := mkw 0x0268ba2f0cb42348 0x33f8ff3f0cfc33cc

def z881 : W := mkw 0x153fddd080fbbcea 0xfffffff880ffffff

def z882 : W := mkw 0x0100b90808283048 0x33f0ff380ce033cc

def z883 : W := mkw 0x4368bb2f0cbc334c 0x13b8ff3f0cfc01c0

def z884 : W := mkw 0x063feeee2d000000 0x03bfffffff000000

def z885 : W := mkw 0x1517ddc000fbbc00 0xc147ffc000fffc00

def z886 : W := mkw 0x4368b92d08bc3348 0x33f8ff3f00fc33c0

def z887 : W := mkw 0x003e0035d04642b0 0xbaff003ff0ffc3f0

def z888 : W := mkw 0x4381ffca2f28bc4f 0x4500ffc00f003c0f

def z889 : W := mkw 0x1100110110fffe15 0xc040000000fffc00

def z890 : W := mkw 0x153fddf4c0fbbc00 0xc37ffff800fffc00

def z891 : W := mkw 0x153fddd080fbbca0 0xcb7fffc080fffc30

def z892 : W := mkw 0x157fdde400fbbd00 0xd37ffff800fffdc0

def z893 : W := mkw 0x043fcec225000000 0x033fffc770000000

def z894 : W := mkw 0x207e0035d0954310 0xb2ff003ff0fdc3c0

def z895 : W := mkw 0x4368bb2f1cbcf75d 0xffffff3ffcffffff

def z896 : W := mkw 0x0ea9eefeef000000 0x03b8ffffff000000

def z897 : W := mkw 0x2effeefeefd301a0 0x3bffffffffe203f0

def z898 : W := mkw 0x4240222f1c04435d 0x3c80003f0c0003ff

def z899 : W := mkw 0x1515ddc000fbbc00 0xc374ffc000fffc00

def z900 : W := mkw 0x0ebfeefeefd300a0 0xbbffffffffffc3f0

def z901 : W := mkw 0x000134483920e459 0xfff7f0f8ffe3ffff

def z902 : W := mkw 0x153fddc000fbbc00 0x837bff0000fdf000

def z903 : W := mkw 0x0c9744d0f342ccb3 0xcc0700c0f303cc33

def z904 : W := mkw 0x152b9d4000b9b400 0xc37fffc000fffc00

def z905 : W := mkw 0x0ebfeefeef0000ea 0x7fffffffff023fff

def z906 : W := mkw 0x4368bb2f1cbc735d 0x3ff8ff3f0cfc33ff

def z907 : W := mkw 0x153fddc000b9b400 0x837fffc000fdf000

def z908 : W := mkw 0x4b68bb2f6dbc334c 0x33f8ff3f7cfc33cc

def z909 : W := mkw 0x4368bb2f1cbc735c 0xffffffffffffffff

def z910 : W := mkw 0x4effeefeef000148 0x13bfffffff0001c0

def z911 : W := mkw 0x1d3fddc061fbbc00 0xc37fffc070fffc00

def z912 : W := mkw 0x0ea9eeee2f000000 0x03bfffffff000000

def z913 : W := mkw 0x009470988a6228ea 0x7d70f0f80fe23fff

def z914 : W := mkw 0x5140110110ffff5d 0xfc40000000ffffff

def z915 : W := mkw 0x4368bb2f3dbc735d 0x33f8ff3f7cfc33cc

def z916 : W := mkw 0x0ebfeefeef910000 0x83bfffffff1dc000

def z917 : W := mkw 0x3140110110ffff10 0xc040000000fffc00

def z918 : W := mkw 0x5701ffca2d28bc4d 0x4500ffc00f003c0f

def z919 : W := mkw 0x0ebfecfcca000000 0x03bffffff0000000

def z920 : W := mkw 0x113e1134c0fbbc00 0xc2ff003ff0fffc00

def z921 : W := mkw 0x4140330b0cbc334c 0x33f8ff3f0cfc33cc

def z922 : W := mkw 0x2cfe40b5d2d743b0 0xbaff003ff0ffc3f0

def z923 : W := mkw 0x356b8f67759dd715 0x800b0f07701dc000

def z924 : W := mkw 0x143fcdc0004b9c00 0xc37fffc0001ffc00

def z925 : W := mkw 0x0abe223eefd30000 0x82ff003fffffc000

def z926 : W := mkw 0x0ebfeefeef430000 0x83bfffffff03c000

def z927 : W := mkw 0x4368bb2f0cbc334c 0x32f8ff3f00fc03c0

def z928 : W := mkw 0x4240332f0c2c334c 0x33f8ff3f0cfc33cc

def z929 : W := mkw 0x0ebfeefeef008400 0xc3bfffffff03cc00

def z930 : W := mkw 0x1f81ffca2f28bc4a 0x4500ffc00f003c0f

def z931 : W := mkw 0x0c9744d0e34200a0 0x080700c0f3020030

def z932 : W := mkw 0x153fddc000fbbc00 0x833fffc000fdc000

def z933 : W := mkw 0x1b80333eeffbbc00 0xc0c0003ffffffc00

def z934 : W := mkw 0x11001101102cfe15 0xec400000001ffe3f

def z935 : W := mkw 0x0ebfeefeef4200a0 0x0bbfffffff020030

def z936 : W := mkw 0x4368bb2f0cbcb74d 0x77f8ff3f0cfc3fcf

def z937 : W := mkw 0x153fddc000fbbc48 0xf37fffc000ffffcc

def z938 : W := mkw 0x0eabeefeef000000 0x018bffffff000000

def z939 : W := mkw 0x008030188a2020ea 0x7ff4f0f88fe23fff

def z940 : W := mkw 0x012a990000b93000 0x837bff0000fdf000

def z941 : W := mkw 0x0ebfeeca2f000000 0x03bfffc7ff000000

def z942 : W := mkw 0x009460988a4200a0 0x7ff4f0f88fe23fff

def z943 : W := mkw 0x4368bb2f2dbc334d 0x37f8ff3f0ffc33cf

def z944 : W := mkw 0x6240223ffd0443fd 0x3c80003fff0003ff

def z945 : W := mkw 0x4268ba2f0c24234c 0x33f8ff3f0ce033cc

def z946 : W := mkw 0x4368bb2f0cbc334c 0x77f8ffff0ffc3fcf

def z947 : W := mkw 0x4240222f3d04435d 0x3080003f7c0003cc

def z948 : W := mkw 0x0168b92d08bc3348 0x33f8ff3f0cfc33cc

def z949 : W := mkw 0x436abb2f0cbd334c 0xb3fbff3f0cfdf3cc

def z950 : W := mkw 0x241744d0d04340b0 0x880700c0f003c030

def z951 : W := mkw 0x053fddc000fb3000 0x837fffc000fff000

def z952 : W := mkw 0x553fddc000fbbc4c 0xc37fffc000fffc0c

def z953 : W := mkw 0x0ebfeefeef900000 0x03fffffffffc0000

def z954 : W := mkw 0x0ebfeefeef4200ea 0x3fffffffffe203ff

def z955 : W := mkw 0x1ebfeefeefd38c00 0xc3ffffffffffcc00

def z956 : W := mkw 0x1581ffca2f28bc4f 0x4500ffc00f003c0f

def z957 : W := mkw 0x053fddc000b8b400 0xc37fffc000fffc00

def z958 : W := mkw 0x4140110110bc735d 0x3c40000000fc33ff

def z959 : W := mkw 0x153fddc000fbbc00 0xcf7fffc083fffc33

def z960 : W := mkw 0x4300bb0b0c2c324c 0x33f8ff3f0cfc33cc

def z961 : W := mkw 0x0ebeeabeef000000 0x03b8ff3fff000000

def z962 : W := mkw 0x1517ddc0006bbc00 0xc34fffc0001ffc00

def z963 : W := mkw 0x008070880a20284a 0x7ff4f0f88fe23fff

def z964 : W := mkw 0x0eabae7eef000000 0x03bbff3fff000000

def z965 : W := mkw 0x0eabeeee6f000000 0x03bbffff7f000000

def z966 : W := mkw 0x0a28aa2e6d000000 0x03b8ff3f7c000000

def z967 : W := mkw 0x7140110110fffffc 0xf840000000fffffc

def z968 : W := mkw 0x0ebfeefeef0000a0 0x3bbfffffff0003f0

def z969 : W := mkw 0x41001101102cf65d 0xec400000001ffe3f

def z970 : W := mkw 0x0c967098ca6228ea 0x7ff4f0f88fe23fff

def z971 : W := mkw 0x207e40b5d0d74bb0 0xfaff00fff0ffcff0

def z972 : W := mkw 0x1100110110fffe10 0xe840000000fffe30

def z973 : W := mkw 0x207e0035d0d74bb2 0xfeff003ff0ffcff3

def z974 : W := mkw 0x0ebfeefeef000000 0x03bbff3f7c000000

def z975 : W := mkw 0x0228aa2e2d000000 0x03b8ff3fff000000

def z976 : W := mkw 0x4268aa2f0c94034c 0x33f8ff3f0cfc03cc

def z977 : W := mkw 0x0e2bcee665000000 0x010bffc770000000

def z978 : W := mkw 0x4200220b3d04425d 0x2c800007ff00023f

def z979 : W := mkw 0x153fddc00028bc00 0xc37fffc0001ffc00

def z980 : W := mkw 0x4368bb2f1cbc735c 0xbbf8ff3f0cfff3fc

def z981 : W := mkw 0x153fddc000fbbc00 0xc77fffc00ffffc0f

def z982 : W := mkw 0x008070880a6228ea 0x7ff0f0f80fe23fff

def z983 : W := mkw 0x2e6b8f67759dd715 0x800b0f07701dc000

def z984 : W := mkw 0x113e990000fbbc00 0xc37fff0000fffc00

def z985 : W := mkw 0x1100990000fbbc00 0xc140ff0000fffc00

def z986 : W := mkw 0x4368bb2e0cb8314c 0x1378ff380cfc31cc

def z987 : W := mkw 0x0228aa2e0c000000 0x03bfff3ffc000000

def z988 : W := mkw 0x04bfecfcca000000 0x03bfffffff000000

def z989 : W := mkw 0x0229ae6e2d000000 0x03bbff3f7c000000

def z990 : W := mkw 0x0e2b8e6665000000 0x033bff0770000000

def z991 : W := mkw 0x153fddd080fbbca0 0xfffffff88fffffff

def z992 : W := mkw 0x6368bb2f5cbc735c 0x33f8ff3f7cfc33cc

def z993 : W := mkw 0x0abeaa3eef000000 0x03bfff3fff000000

def z994 : W := mkw 0x3c9744d0f343ccb0 0xc80700c0f303cc30

def z995 : W := mkw 0x0cbfccf4e3000000 0x03bffffff3000000

def z996 : W := mkw 0x0ebfeefeef000000 0x00bbff3fff000000

def z997 : W := mkw 0x4fffeefeef900100 0x03bfffffff000000

def z998 : W := mkw 0x4368bb2f0cbc334c 0x1138ff3f0cfc31cc

def z999 : W := mkw 0x357fddc000fbbda0 0xd37fffc000fffdc0

def z1000 : W := mkw 0x0000310808283048 0x33f8ff380cfc33cc

def z1001 : W := mkw 0x0000330a0c28304c 0x33f0ff380ce033cc

def z1002 : W := mkw 0x1128990000b9b400 0x8378ff0000fdf000

def z1003 : W := mkw 0x043fccc000910000 0x833fffc0001dc000

def z1004 : W := mkw 0x008166ca2f000000 0x038fffc7ff000000

def z1005 : W := mkw 0x0100110110bcf615 0xec40000000fffe3f

def z1006 : W := mkw 0x2054001190d743b0 0xbaff003ff0ffc3f0

def z1007 : W := mkw 0x00298d4000089400 0xc37fffc0001ffc00

def z1008 : W := mkw 0x003f55c000fbbc00 0xc37fffc000fffc00

def z1009 : W := mkw 0x0effeefeef900100 0x13bfffffffe001c0

def z1010 : W := mkw 0x141744d080438ca0 0xc80700c08003cc30

def z1011 : W := mkw 0x153fdcc000f32800 0x837fffc000ffc000

def z1012 : W := mkw 0x1fbfeefeef910000 0x03bfffffff000000

def z1013 : W := mkw 0x0c9766daef000000 0x03bfffffff000000

def z1014 : W := mkw 0x049744d0824208a2 0x4c0700c083020c33

def z1015 : W := mkw 0x152b8d4000999400 0x833bff00001dc000

def z1016 : W := mkw 0x007e0035d0944310 0xbaff003ff0ffc3f0

def z1017 : W := mkw 0x043fcce440000000 0x033fffc770000000

def z1018 : W := mkw 0x0a80223fff0442ff 0x3c80003fff0003ff

def z1019 : W := mkw 0x153fdde440fbbc00 0xc37fffc770fffc00

def z1020 : W := mkw 0x000155c00028bc00 0xc34fffc0001ffc00

def z1021 : W := mkw 0x4ebfeefeef00004c 0x03bfffffff00000c

def z1022 : W := mkw 0x0ebfeefeef4200a0 0x13bfffffffe001c0

def z1023 : W := mkw 0x0128990000b8b400 0xc378ff0000fffc00

def z1024 : W := mkw 0x0000320a0c202048 0x33f8ff3f0ce033cc

def z1025 : W := mkw 0x247ec8b5d0d743b0 0xbafff03ff0ffc3f0

def z1026 : W := mkw 0x1100110110fffeff 0xfc40000000ffffff

def z1027 : W := mkw 0x0068332f0cbc334c 0x33f8ff3f0cfc33cc

def z1028 : W := mkw 0x4368bb2f1cbcf75d 0xfffcffff8fffffff

def z1029 : W := mkw 0x207e0035d0d743b0 0xfeff003ff0ffffff

def z1030 : W := mkw 0x20560035d0d743b0 0xb8c7003ff0ffc3f0

def z1031 : W := mkw 0x141755c0006bbc00 0xc37fffc000fffc00

def z1032 : W := mkw 0x4368b92d08bc334c 0x3378ff3800fc33cc

def z1033 : W := mkw 0x2effeefeef0001a0 0x13bfffffff0001c0

def z1034 : W := mkw 0x0000000110044210 0xbaff003ff0ffc3f0

def z1035 : W := mkw 0x2140110110ff73b0 0xb840000000fff3f0

def z1036 : W := mkw 0x0ebfeefeef4208a2 0x7fffffffffe20ff3

def z1037 : W := mkw 0x0ebfeefeef000000 0x013bffff7f000000

def z1038 : W := mkw 0x4328bb0a0cb8304c 0x33f8ff380cfc33cc

def z1039 : W := mkw 0x209744d0f343ccb3 0xcc0700c0f303cc33

def z1040 : W := mkw 0x0128990000fb3000 0x8378ff0000fff000

def z1041 : W := mkw 0x4368bb2f0cbc334c 0x3170ff380cfc33cc

def z1042 : W := mkw 0x152bddc000fbbc00 0xc14bffc000fffc00

def z1043 : W := mkw 0x152b9d4000fbbc00 0xc37bff0000fffc00

def z1044 : W := mkw 0x0401cdc000089400 0xc34fffc0001ffc00

def z1045 : W := mkw 0x1f3fdde440fbbc00 0xc37fffc000fffc00

def z1046 : W := mkw 0x023fae7eed000000 0x03bfffffff000000

def z1047 : W := mkw 0x0068882500940300 0x33f8ff3f00fc03c0

def z1048 : W := mkw 0x207e0035d0d743b0 0xfbff00fff0fffff0

def z1049 : W := mkw 0x4368bb2f0cbc334c 0x33fcffff8ffc33cc

def z1050 : W := mkw 0x576b8f67359dd715 0x800b0f07701dc000

def z1051 : W := mkw 0x3140110110fffffa 0xfc40000000ffffff

def z1052 : W := mkw 0x0ebfeefeef000802 0x47bfffffff000c03

def z1053 : W := mkw 0x1529ddc000fbbc00 0xc378ffc000fffc00

def z1054 : W := mkw 0x149744d082438ca2 0xc00700c00003cc00

def z1055 : W := mkw 0x00145090806228a0 0x7ff4f0f88fe23fff

def z1056 : W := mkw 0x008070891a246a5a 0xefcff0c7ff1ffe3f

def z1057 : W := mkw 0x207e0035d0d743b0 0xbeff003fffffc3ff

def z1058 : W := mkw 0x0e81ffca2f28bc4f 0x4500ffc00f003c0f

def z1059 : W := mkw 0x0e2bae6e6d000000 0x003bff3f70000000

def z1060 : W := mkw 0x153fddc000fbbc00 0x827fff0000ffc000

def z1061 : W := mkw 0x4368ba2f0cb42348 0x33f8ff3f0cfc03c0

def z1062 : W := mkw 0x00150752a54a94a5 0x7ff40ff88fe23fff

def z1063 : W := mkw 0x153fddc000fbbc00 0xf3fffff800ffffc0

def z1064 : W := mkw 0x3140110110ffffb5 0xfc40000000ffffff

def z1065 : W := mkw 0x00001101106efe15 0xec40000000fffe3f

def z1066 : W := mkw 0x0200222f3d044215 0x2c80003fff00023f

def z1067 : W := mkw 0x009470988a6228ea 0x7db0f0f88fe03fff

def z1068 : W := mkw 0x0ebfeefeef000000 0x01b0ffffff000000

def z1069 : W := mkw 0x357fdde440fbbd00 0xc37fffc000fffc00

def z1070 : W := mkw 0x0aa9ae7eef000000 0x03bfffffff000000

def z1071 : W := mkw 0x0abceabeef000000 0x03bcffffff000000

def z1072 : W := mkw 0x1dbfddc023fbbc00 0xc37fffc003fffc00

def z1073 : W := mkw 0x207e0035d0d743b0 0xbbff00ffffffc3f0

def z1074 : W := mkw 0x207e0034c0d301a0 0x92ff003ff0ffc1c0

def z1075 : W := mkw 0x153f9d4000fbb400 0x837fff0000fff000

def z1076 : W := mkw 0x20160011d04742b0 0xbaff003ff0ffc3f0

def z1077 : W := mkw 0x4340bb2f0c2c334c 0x33f0ff3f0ce033cc

def z1078 : W := mkw 0x00967098ca6228ea 0x7ff7f0f8ffe23fff

def z1079 : W := mkw 0x4f81ffca2f28b44d 0x4500ffc00f003c0f

def z1080 : W := mkw 0x153fddc000fbbc05 0xc77fffc000fffc0f

def z1081 : W := mkw 0x15bfddd082fbbca2 0xc37fffc000fffc00

def z1082 : W := mkw 0x153fddc000fbbcea 0xffffffc08fffffff

def z1083 : W := mkw 0x0e81eeee6f000000 0x0100ffc77f000000

def z1084 : W := mkw 0x341744d0c0438ca0 0xc00700c00003cc00

def z1085 : W := mkw 0x4368bb2f0cbc334c 0x7ff8ff3f0cfe3fff

def z1086 : W := mkw 0x0ebfeefeef000000 0x83ffffffff1fc000

def z1087 : W := mkw 0x2068002510d743b0 0xbaff003ff0ffc3f0

def z1088 : W := mkw 0x153fddd080fbbc00 0xc3fffff880fffc00

def z1089 : W := mkw 0x0001064335044210 0xefcf0fc7ff1ffe3f

def z1090 : W := mkw 0x00001101102cf65d 0xfc40000000ffffff

def z1091 : W := mkw 0x02bdeefeaf000000 0x03bfffffff000000

def z1092 : W := mkw 0x43689b2704bc3304 0x33f8ff3f00fc33c0

def z1093 : W := mkw 0x0ebfcef6e7000000 0x033fffc7f3000000

def z1094 : W := mkw 0x576abb2f0cbd334c 0x33f8ff3f0cfc33cc

def z1095 : W := mkw 0x001546c225000000 0x03bfffc7ff000000

def z1096 : W := mkw 0x206a002550d743b0 0xbafb003f70ffc3f0

def z1097 : W := mkw 0x4368b92c08b83148 0x1130ff3800e031c0

def z1098 : W := mkw 0x153fddc000fbbc00 0xef7fffc000fffe3f

def z1099 : W := mkw 0x0ebfeefeef000000 0x02bfff3ff0000000

def z1100 : W := mkw 0x013dddc000fabc00 0xc37fffc000fffc00

def z1101 : W := mkw 0x153ed98000fb3800 0x837fff0000fff000

def z1102 : W := mkw 0x207e0035d0d743b0 0xbbff003ffcfff3fc

def z1103 : W := mkw 0x4368bb2e0cb8314c 0x13b8ff3f0ce031cc

def z1104 : W := mkw 0x0ebfeefeef00004a 0x07bfffffff00000f

def z1105 : W := mkw 0x153fddc000fbbc00 0xc13bffc000fdfc00

def z1106 : W := mkw 0x153fcdc000999400 0xc37fffc0001ffc00

def z1107 : W := mkw 0x0028b80808202048 0x33f8ff380ce033cc

def z1108 : W := mkw 0x4140110110bcf75d 0xb040000000fdf3cc

def z1109 : W := mkw 0x1501ddc00028bc00 0xc140ffc0001ffc00

def z1110 : W := mkw 0x43e8bb2f0ebc334e 0x37f8ff3f0ffc33cf

def z1111 : W := mkw 0x4368bb2f0cbc3b4e 0x77f8ff3f0cfc3fcf

def z1112 : W := mkw 0x0ebfeefeef008401 0x47bfffffff000c03

def z1113 : W := mkw 0x20400035d0d743b0 0xbacf003ff0ffc3f0

def z1114 : W := mkw 0x00010743350cd615 0xcd0f0fc7ff1ffc3f

def z1115 : W := mkw 0x0a80220b3f044215 0x2c800007ff00023f

def z1116 : W := mkw 0x4328bb2e0c28304c 0x33f8ff3f0ce033cc

def z1117 : W := mkw 0x4340bb0b0cbc334c 0x33f0ff380cfc33cc

def z1118 : W := mkw 0x113cd98000fbbc00 0xc37cffc000fffc00

def z1119 : W := mkw 0x152b9d4000b9b400 0x803bff0000fdc000

def z1120 : W := mkw 0x0001374a2d28b44d 0x4500ffc00f003c0f

def z1121 : W := mkw 0x4368bb2f0cbc334c 0x73fcffff0cfe3fcc

def z1122 : W := mkw 0x207e0035d0d743b0 0x927f003f70ffc1c0

def z1123 : W := mkw 0x152bddc000b9bc00 0xc34fffc0001ffc00

def z1124 : W := mkw 0x6140110110bc73fc 0x3840000000fc33fc

def z1125 : W := mkw 0x207e0035d0d743b0 0xfeff00fff3ffcff3

def z1126 : W := mkw 0x4368bb2f0cbc334c 0x3ff8ff3f8ffc33ff

def z1127 : W := mkw 0x153fcdc000db9c00 0xc33fffc0001fcc00

def z1128 : W := mkw 0x0ebfeefeef000000 0x033fffff70000000

def z1129 : W := mkw 0x043fcdc000089400 0x833fffc0001dc000

def z1130 : W := mkw 0x207e0035d0d743b0 0x983f003ff0ffc1f0

def z1131 : W := mkw 0x15bfddc002fbbc02 0xc77fffc003fffc03

def z1132 : W := mkw 0x152bcdc000999400 0x810bffc0001dc000

def z1133 : W := mkw 0x153fddc000fbbc00 0xc3ffffc08ffffc00

def z1134 : W := mkw 0x4368bb2f0cbcb74c 0xf3f8ff3f0cffffcc

def z1135 : W := mkw 0x4368bb2e0cb8314c 0x33f0ff380ce033cc

def z1136 : W := mkw 0x0ebeeabece000000 0x03bfff3ffc000000

def z1137 : W := mkw 0x0228aa3ecc000000 0x03b8ff3ffc000000

def z1138 : W := mkw 0x111555c000fbbc00 0xc37fffc000fffc00

def z1139 : W := mkw 0x153fddc021fbbc01 0xc77fffc003fffc03

def z1140 : W := mkw 0x043fcdc000db9400 0xc37fffc000fffc00

def z1141 : W := mkw 0x15bfddd082fbbca2 0xfffffff883fffff3

def z1142 : W := mkw 0x4f6b8f67759cd715 0x800b0f07701dc000

def z1143 : W := mkw 0x0e3fcee665000000 0x003bff0770000000

def z1144 : W := mkw 0x0128b90808b83048 0x1378ff3800fc31c0

def z1145 : W := mkw 0x0e2bae6e6d000000 0x010bff077c000000

def z1146 : W := mkw 0x4368bb2f0cbc334c 0x31b0ff3f0ce033cc

def z1147 : W := mkw 0x043fccc000000000 0x837fffc0001fc000

def z1148 : W := mkw 0x35fef8bccaf329ea 0x1030f03800e001c0

def z1149 : W := mkw 0x4140110110bc735c 0xb840000000fff3fc

def z1150 : W := mkw 0x207e40b5d0d743b0 0xbbfff0fff0ffc3f0

def z1151 : W := mkw 0x153fddf4c0fbbca0 0xfbfffffff0fffff0

def z1152 : W := mkw 0x2ebfeefeef4300a0 0x03bfffffff000000

def z1153 : W := mkw 0x4368bb2f0cbc334c 0x3078ff3f00fc33cc

def z1154 : W := mkw 0x4368bb2f0cbc334c 0xb3ffff3f0cfff3cc

def z1155 : W := mkw 0x207e0035d0d743b0 0xb87b003f70ffc3f0

def z1156 : W := mkw 0x1515ddc0006abc00 0xc37fffc000fffc00

def z1157 : W := mkw 0x15bfddd082fbbcea 0xff7fffc083ffffff

def z1158 : W := mkw 0x4368bb2f0cbc334c 0x3bfcff3f8cfe33fc

def z1159 : W := mkw 0x636abb2f5cbd735c 0xbbffff3ffcfff3fc

def z1160 : W := mkw 0x0ebfeefeefd30000 0x03bfffffffe00000

def z1161 : W := mkw 0x636b8f67759dd715 0x800b0f07701dc000

def z1162 : W := mkw 0x153ed98000fbbc00 0xc378ff0000fffc00

def z1163 : W := mkw 0x6140110110fff7fd 0xfc40000000ffffff

def z1164 : W := mkw 0x00010743350cd615 0xffff0fffffffffff

def z1165 : W := mkw 0x0368bb2f0cbc3300 0x33f8ff3f0cfc33c0

def z1166 : W := mkw 0x009670988a6328ea 0xfff7f0f88fe3ffff

def z1167 : W := mkw 0x4368bb2f0cbc334c 0x1378ff3f00fc31c0

def z1168 : W := mkw 0x2040110110ffffff 0xfc40000000ffffff

def z1169 : W := mkw 0x0068002510944310 0xb2fb003f70fdc3c0

def z1170 : W := mkw 0x0eabeeee6f000000 0x038fffc7ff000000

def z1171 : W := mkw 0x00000303140c5214 0xefcf0fc7ff1ffe3f

def z1172 : W := mkw 0x206a0035d09543b0 0xbafb003ff0fdc3f0

def z1173 : W := mkw 0x0cbfced2e7000000 0x03bfffc7ff000000

def z1174 : W := mkw 0x2ac0223fff044310 0x0080003fff000000

def z1175 : W := mkw 0x1501ddc000fbbc00 0xc34fffc000fffc00

def z1176 : W := mkw 0x341744d0f143ccb1 0xcc0700c0f303cc33

def z1177 : W := mkw 0x206a002550954310 0x903b003f70fdc1c0

def z1178 : W := mkw 0x20fe40b5d2d74bb2 0xbaff003ff0ffc3f0

def z1179 : W := mkw 0x0e81eefeef000000 0x038fffffff000000

def z1180 : W := mkw 0x20967098ca6328ea 0x7ff4f0f88fe23fff

def z1181 : W := mkw 0x0080221bbf044215 0x2c80003fff00023f

def z1182 : W := mkw 0x1501ddc000b9bc00 0xc100ffc0001dfc00

def z1183 : W := mkw 0x153fddc000b9bc00 0xc33fffc0001dfc00

def z1184 : W := mkw 0x4f6abb2f4cbc334c 0x33f8ff3f0cfc33cc

def z1185 : W := mkw 0x043fccc000000000 0x03bfffc7f0000000

def z1186 : W := mkw 0x153fddd080fbbca0 0xd37ffff800fffdc0

def z1187 : W := mkw 0x063feefecc000000 0x03bffffffc000000

def z1188 : W := mkw 0x4368b92c08b83148 0x33f8ff380cfc33cc

def z1189 : W := mkw 0x6368bb2f1cbd735c 0xb3f8ff3f0cfdf3cc

def z1190 : W := mkw 0x0ebfeefeef000000 0x4fbfffffff020c33

def z1191 : W := mkw 0x153fddc000fbbc00 0xc3ffffc7f0fffc00

def z1192 : W := mkw 0x0e3fcef6e5000000 0x03bffffff0000000

def z1193 : W := mkw 0x022aaa2e4c000000 0x03bbff3f7c000000

def z1194 : W := mkw 0x1ebfeefeef008c00 0x43bfffffff000c00

def z1195 : W := mkw 0x0ebfeefeef4200a0 0x7fffffffffe23fff

def z1196 : W := mkw 0x1fbef8bccaf328ea 0x1030f03800e001c0

def z1197 : W := mkw 0x00011642256228ea 0x7fcf0fc7ffe23fff

def z1198 : W := mkw 0x01689b2704bc3304 0x33f8ff3f0cfc33cc

def z1199 : W := mkw 0x2c9744d0f343c4b1 0xcc0700c0f303cc33

def z1200 : W := mkw 0x4ac0223fff04435d 0x3c80003fff0003ff

def z1201 : W := mkw 0x0328bb2e0cb83048 0x33f8ff3f0cfc33cc

def z1202 : W := mkw 0x00001101102cfe5f 0xec400000001ffe3f

def z1203 : W := mkw 0x149544d082428ca2 0x4c0400c083020c33

def z1204 : W := mkw 0x00298e4225000000 0x03bfffc7ff000000

def z1205 : W := mkw 0x636abb2f4cbd334c 0x33f8ff3f0cfc33cc

def z1206 : W := mkw 0x009461999a0cd615 0xeff4f0f88f1ffe3f

def z1207 : W := mkw 0x2effeefeefd301a0 0x93ffffffffffc1c0

def z1208 : W := mkw 0x20fe40b5d2d743b0 0xbaff00fff3ffc3f0

def z1209 : W := mkw 0x0000220b3d04425d 0x3c80003fff0003ff

def z1210 : W := mkw 0x153fddd0c0fbbc00 0xc37fffc0f0fffc00

def z1211 : W := mkw 0x0e97eefeef000000 0x0187ffffff000000

def z1212 : W := mkw 0x153fddc000fbbc00 0xc07bff0000fffc00

def z1213 : W := mkw 0x4301bf4a2d28b44d 0x0100ff000c00300c

def z1214 : W := mkw 0x20fe0035d2d743b2 0xbeff003ff3ffc3f3

def z1215 : W := mkw 0x1dbfddf4e3fbbc00 0xc3fffffff3fffc00

def z1216 : W := mkw 0x0ebfeefeef000000 0x47bfffffff003c0f

def z1217 : W := mkw 0x008125588a0894ea 0xffcf0ff88f1fffff

def z1218 : W := mkw 0x0e97eedaef000000 0x038fffc7ff000000

def z1219 : W := mkw 0x5368bb2f0cbdb74c 0xb3f8ff3f0cfdf3cc

def z1220 : W := mkw 0x5f81ffca2f28bc4c 0x4100ffc00f003c0c

def z1221 : W := mkw 0x207e0035d0d743b0 0x92bf003ff0fdc1c0

def z1222 : W := mkw 0x4368bb2f1cbc735c 0xb3fbff3f7cfdf3cc

def z1223 : W := mkw 0x5368bb2f0cbcbf4c 0x73f8ff3f0cfc3fcc

def z1224 : W := mkw 0x0e81eeca2f000000 0x010bffc77f000000

def z1225 : W := mkw 0x4368bb2f1cbc735c 0x3bf8ff3ffcfc33fc

def z1226 : W := mkw 0x15bfddd082fbbc00 0xc37fffc083fffc00

def z1227 : W := mkw 0x007e0035c0d70300 0xb2ff003ff0ffc3c0

def z1228 : W := mkw 0x206a002550954310 0xbaff003ff0ffc3f0

def z1229 : W := mkw 0x20680035d09443b0 0xbaff003ff0ffc3f0

def z1230 : W := mkw 0x4368bb2f3dbc735d 0x7ffcfffffffe3fff

def z1231 : W := mkw 0x62c0223fde0443fe 0x3c80003fff0003ff

def z1232 : W := mkw 0x0201ae4a2d000000 0x038fffc7ff000000

def z1233 : W := mkw 0x043fdcc000f32800 0xc37fffc000fffc00

def z1234 : W := mkw 0x436abb2f4cbc334c 0x33fbff3f7cfc33cc

def z1235 : W := mkw 0x4368b82c08b02148 0x1338ff3800e001c0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(1,[z0,z1,z2,z3,z4,z5]),(0,[z6,z1,z2,z7,z8,z4,z5]),(0,[z6,z1,z2,z7,z9,z4,z5]),(0,[z6,z10,z1,z2,z7,z11,z5])],[(0,[z12,z6,z13,z1,z2,z7,z5]),(0,[z14,z6,z1,z2,z7,z4,z15])],[(1,[z16,z1,z17,z7,z4,z5]),(1,[z6,z1,z2,z18,z4,z5]),(0,[z6,z1,z19,z2,z7,z4,z5]),(0,[z6,z1,z20,z2,z7,z4,z5])],[(0,[z6,z1,z21,z2,z17,z4,z5]),(0,[z6,z1,z2,z22,z7,z4,z5]),(0,[z23,z6,z1,z2,z7,z4,z5]),(0,[z14,z24,z6,z1,z2,z7,z4]),(0,[z6,z13,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z25,z7,z26,z5]),(0,[z6,z1,z2,z7,z4,z27,z5])],[(0,[z6,z1,z7,z4,z28,z5,z29]),(0,[z6,z1,z2,z7,z30,z4,z5])],[(0,[z6,z31,z1,z2,z32,z4,z5]),(1,[z6,z1,z7,z4,z33,z5])],[(0,[z34,z6,z35,z2,z7,z4,z5]),(0,[z6,z36,z2,z37,z7,z4,z5]),(0,[z6,z1,z38,z2,z7,z4,z5]),(0,[z6,z1,z2,z39,z25,z4,z5]),(0,[z40,z6,z1,z2,z7,z4,z5]),(0,[z41,z6,z1,z2,z7,z4,z5])],[(0,[z6,z42,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z43,z7,z4,z5])]],
   [[(1,[z44,z35,z2,z7,z4,z5]),(0,[z45,z6,z1,z2,z46,z4,z5]),(0,[z6,z1,z47,z2,z7,z4,z48]),(0,[z6,z1,z49,z50,z7,z4,z5]),(1,[z6,z1,z7,z4,z5,z51])],[(0,[z52,z6,z1,z2,z7,z4,z5])],[(0,[z53,z6,z1,z2,z7,z4,z5]),(0,[z34,z54,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z55,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z56]),(1,[z6,z1,z2,z7,z4,z57])],[(0,[z58,z6,z1,z2,z7,z4,z5]),(0,[z45,z6,z1,z2,z25,z4,z5]),(0,[z59,z6,z1,z2,z7,z60,z5]),(0,[z6,z1,z2,z7,z4,z5,z61]),(0,[z6,z62,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z63,z4,z5])],[(0,[z64,z6,z1,z2,z7,z4,z5]),(1,[z65,z6,z2,z7,z4,z5]),(0,[z6,z66,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z67,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z68]),(1,[z6,z1,z69,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z4,z5]),(0,[z6,z1,z70,z2,z7,z4,z5]),(0,[z6,z71,z1,z2,z72,z4,z5]),(0,[z6,z73,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z74,z4,z5]),(0,[z75,z6,z1,z2,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z76,z5]),(0,[z6,z1,z2,z7,z4,z77,z5]),(0,[z6,z1,z2,z7,z4,z78,z5]),(0,[z6,z1,z79,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z80,z4,z5]),(1,[z6,z1,z2,z7,z81,z5]),(0,[z6,z1,z82,z2,z4,z83,z5]),(0,[z6,z1,z2,z7,z4,z33,z5])],[(0,[z6,z1,z84,z2,z7,z4,z5]),(0,[z85,z6,z1,z2,z7,z4,z5]),(0,[z86,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z87,z88]),(0,[z6,z1,z2,z7,z4,z89,z5]),(0,[z6,z1,z2,z90,z7,z4,z5]),(0,[z6,z1,z2,z50,z4,z91,z5])]],
   [[(1,[z92,z6,z1,z2,z7,z4]),(0,[z16,z6,z1,z93,z7,z4,z5]),(0,[z6,z1,z2,z94,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z95]),(0,[z6,z1,z96,z7,z4,z97,z5]),(0,[z6,z1,z2,z7,z4,z98,z5]),(0,[z99,z6,z1,z2,z7,z4,z5])],[(0,[z6,z1,z100,z2,z7,z4,z5]),(0,[z6,z31,z1,z101,z7,z4,z5]),(0,[z6,z10,z1,z102,z2,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z51])],[(0,[z103,z6,z1,z2,z7,z4,z5]),(0,[z0,z6,z1,z2,z25,z4,z5]),(0,[z59,z6,z1,z2,z7,z4,z104]),(0,[z6,z105,z1,z2,z7,z4,z5]),(0,[z6,z106,z1,z2,z7,z4,z5]),(0,[z6,z1,z107,z2,z7,z4,z5])],[(0,[z108,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z109,z7,z4,z5])],[(0,[z45,z6,z110,z1,z2,z4,z5]),(0,[z6,z1,z2,z7,z111,z4,z5]),(0,[z6,z112,z1,z2,z7,z113,z5]),(0,[z6,z1,z114,z2,z7,z4,z5])],[(0,[z6,z1,z2,z72,z46,z4,z5]),(0,[z115,z6,z1,z2,z7,z4,z5]),(0,[z6,z116,z1,z2,z7,z4,z5]),(0,[z6,z117,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z118,z4,z5])],[(0,[z6,z1,z2,z7,z4,z119,z5]),(0,[z6,z1,z120,z2,z7,z4,z5]),(0,[z6,z1,z2,z121,z7,z4,z5]),(0,[z6,z1,z2,z122,z7,z4,z5]),(0,[z6,z123,z1,z2,z7,z4,z5])],[(0,[z44,z6,z1,z2,z7,z124,z5]),(0,[z6,z1,z2,z7,z4,z5,z125]),(0,[z6,z1,z2,z7,z126,z4,z5]),(0,[z6,z1,z7,z127,z4,z83,z5])]],
   [[(0,[z6,z1,z2,z128,z7,z4,z5]),(0,[z6,z1,z129,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z130,z5]),(0,[z6,z131,z1,z2,z7,z4,z5]),(0,[z6,z36,z1,z132,z7,z4,z5]),(0,[z6,z1,z133,z2,z7,z4,z5]),(0,[z6,z1,z134,z2,z7,z4,z5]),(0,[z6,z106,z1,z2,z135,z4,z5]),(0,[z6,z1,z2,z7,z4,z136,z5])],[(0,[z6,z1,z7,z60,z4,z137,z5]),(0,[z6,z1,z2,z25,z138,z4,z5]),(0,[z6,z1,z2,z139,z7,z4,z5]),(1,[z6,z1,z101,z7,z4,z5]),(0,[z6,z1,z140,z2,z7,z4,z5])],[(0,[z6,z1,z2,z7,z141,z4,z5]),(0,[z6,z1,z2,z7,z138,z4,z5]),(0,[z6,z142,z1,z93,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z143])],[(0,[z0,z6,z110,z1,z2,z4,z5]),(0,[z6,z144,z1,z2,z7,z4,z5]),(1,[z6,z1,z134,z7,z4,z5]),(0,[z6,z142,z1,z2,z7,z145,z5]),(0,[z6,z146,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z48])],[(1,[z6,z147,z1,z2,z4,z5]),(0,[z148,z6,z1,z149,z7,z4,z5]),(0,[z6,z1,z150,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z151,z5]),(1,[z6,z1,z2,z7,z152,z5]),(0,[z6,z1,z2,z7,z4,z153,z5]),(0,[z6,z1,z154,z7,z4,z97,z5]),(0,[z6,z1,z2,z7,z4,z5,z155])],[],[(0,[z6,z156,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z157]),(1,[z6,z31,z2,z7,z4,z15]),(0,[z6,z1,z2,z39,z4,z91,z5]),(0,[z6,z1,z158,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z159])],[(1,[z6,z160,z1,z2,z7,z5]),(0,[z59,z6,z1,z2,z7,z161,z5]),(0,[z6,z1,z2,z7,z162,z4,z5]),(0,[z6,z1,z2,z39,z4,z26,z5]),(0,[z163,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z164,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z165,z161,z5])]],
   [[(0,[z6,z1,z166,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z167]),(0,[z6,z10,z1,z47,z2,z4,z5])],[(0,[z6,z1,z96,z2,z138,z4,z5]),(0,[z6,z1,z2,z7,z4,z168,z5]),(0,[z6,z1,z2,z4,z91,z5,z48]),(0,[z6,z1,z2,z7,z4,z5,z169])],[(0,[z170,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z171,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z172,z5]),(0,[z6,z1,z2,z7,z4,z173,z5]),(0,[z174,z6,z1,z2,z7,z4,z5])],[(0,[z44,z6,z2,z7,z4,z15,z5]),(0,[z45,z6,z1,z2,z4,z91,z5]),(1,[z12,z1,z2,z7,z60,z5]),(0,[z6,z2,z7,z113,z4,z175,z5]),(0,[z6,z112,z1,z2,z7,z165,z5])],[(0,[z6,z1,z2,z7,z4,z176,z5]),(0,[z6,z1,z2,z177,z7,z4,z5]),(0,[z45,z6,z1,z2,z4,z26,z5]),(0,[z6,z1,z2,z7,z4,z178,z5]),(1,[z6,z1,z2,z25,z11,z5]),(0,[z6,z1,z47,z2,z4,z5,z48])],[(0,[z6,z1,z47,z2,z7,z4,z87]),(0,[z6,z1,z47,z2,z127,z4,z5]),(0,[z6,z1,z2,z7,z4,z179,z5])],[(1,[z6,z1,z2,z180,z4,z5]),(0,[z6,z31,z1,z2,z7,z4,z181]),(0,[z6,z1,z2,z7,z4,z182,z5])],[(0,[z44,z6,z1,z183,z7,z4,z5]),(0,[z44,z6,z1,z2,z7,z4,z184]),(0,[z6,z1,z2,z7,z185,z4,z5]),(0,[z6,z186,z1,z2,z7,z4,z5]),(0,[z6,z1,z7,z4,z33,z26,z5])]],
   [[(0,[z6,z1,z2,z7,z187,z4,z5]),(0,[z6,z1,z2,z7,z4,z29,z181]),(0,[z6,z1,z100,z2,z4,z5,z29]),(0,[z6,z1,z2,z7,z4,z188,z5]),(0,[z6,z1,z2,z7,z4,z189,z5]),(0,[z6,z1,z2,z7,z4,z5,z190]),(0,[z6,z1,z2,z7,z4,z191,z5]),(0,[z6,z1,z2,z50,z7,z4,z91])],[(0,[z6,z1,z2,z3,z138,z4,z5]),(0,[z6,z1,z2,z7,z4,z192,z5]),(0,[z6,z1,z2,z193,z7,z4,z5]),(0,[z194,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z195,z5])],[(0,[z6,z1,z196,z2,z7,z4,z5]),(0,[z0,z6,z1,z2,z4,z91,z5]),(0,[z45,z6,z1,z2,z3,z4,z5]),(0,[z24,z6,z31,z1,z2,z7,z4]),(0,[z6,z1,z2,z7,z4,z197,z5])],[(0,[z0,z6,z1,z2,z4,z26,z5]),(0,[z6,z1,z198,z2,z7,z4,z5]),(0,[z14,z6,z1,z2,z7,z4,z161]),(0,[z6,z199,z1,z2,z7,z4,z5]),(0,[z200,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z201])],[(0,[z6,z1,z2,z202,z7,z4,z5]),(1,[z6,z1,z2,z203,z4,z5])],[(1,[z6,z1,z2,z7,z4,z204]),(0,[z6,z1,z2,z7,z4,z5,z205]),(0,[z6,z1,z2,z7,z4,z5,z206]),(0,[z6,z1,z102,z2,z72,z4,z5]),(0,[z14,z6,z31,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z207]),(0,[z6,z1,z208,z2,z7,z4,z5]),(0,[z6,z209,z1,z2,z7,z4,z5])],[(0,[z210,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z211,z5]),(0,[z6,z1,z2,z7,z4,z212,z5]),(0,[z6,z1,z2,z7,z4,z98,z83]),(0,[z6,z1,z2,z50,z7,z165,z4]),(0,[z6,z1,z213,z2,z7,z4,z5])],[(0,[z6,z1,z2,z214,z7,z4,z5]),(1,[z24,z1,z2,z7,z4,z87]),(0,[z6,z110,z1,z2,z72,z4,z5]),(0,[z6,z1,z2,z7,z4,z215,z5]),(0,[z6,z1,z2,z7,z216,z4,z5]),(1,[z6,z1,z217,z7,z4,z5]),(0,[z6,z1,z69,z7,z4,z5,z88])]],
   [[(0,[z6,z1,z2,z72,z4,z91,z5]),(0,[z6,z1,z2,z7,z4,z5,z218]),(0,[z6,z219,z1,z2,z7,z4,z5])],[(0,[z148,z6,z1,z2,z7,z4,z77]),(0,[z0,z6,z1,z2,z3,z4,z5]),(0,[z6,z1,z2,z7,z220,z4,z5]),(0,[z221,z6,z1,z2,z7,z4,z29]),(0,[z6,z1,z2,z72,z4,z26,z5])],[(0,[z6,z222,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z223,z5]),(0,[z6,z224,z1,z2,z7,z4,z5]),(1,[z6,z106,z2,z7,z175,z5]),(0,[z6,z1,z93,z7,z127,z4,z5]),(0,[z6,z1,z225,z2,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z5,z226]),(1,[z6,z1,z2,z4,z227,z5]),(0,[z6,z1,z2,z7,z4,z15,z29]),(0,[z6,z2,z7,z4,z5,z228,z29]),(0,[z6,z1,z154,z2,z7,z4,z229])],[(0,[z6,z230,z1,z2,z7,z4,z5]),(0,[z6,z2,z7,z4,z15,z5,z181]),(0,[z6,z1,z231,z2,z7,z4,z5]),(0,[z6,z1,z93,z2,z7,z4,z229]),(0,[z6,z112,z1,z93,z2,z7,z4])],[(1,[z6,z1,z2,z7,z232,z5]),(0,[z6,z1,z149,z2,z7,z4,z5]),(0,[z6,z110,z2,z72,z7,z4,z5]),(0,[z6,z1,z2,z233,z7,z4,z5]),(0,[z6,z1,z234,z2,z7,z4,z5])],[(0,[z148,z6,z1,z93,z7,z4,z5]),(0,[z221,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z235,z2,z7,z4,z5])],[(0,[z44,z6,z1,z2,z236,z4,z5]),(0,[z6,z1,z2,z237,z7,z4,z5]),(1,[z6,z1,z2,z7,z4,z238]),(1,[z6,z2,z7,z4,z5,z228]),(0,[z6,z1,z239,z2,z7,z4,z5]),(0,[z6,z31,z1,z2,z50,z7,z4]),(0,[z6,z1,z240,z2,z7,z4,z5])]],
   [[(0,[z0,z6,z71,z1,z2,z4,z5]),(0,[z6,z1,z93,z132,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z15,z5]),(0,[z6,z1,z2,z4,z241,z83,z5]),(0,[z6,z1,z2,z217,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z242,z5]),(0,[z59,z6,z112,z1,z2,z7,z5]),(0,[z6,z1,z2,z7,z243,z4,z5]),(0,[z6,z112,z1,z2,z7,z175,z5])],[(0,[z6,z1,z244,z2,z7,z4,z5]),(0,[z6,z245,z1,z2,z7,z4,z5]),(0,[z6,z1,z7,z127,z4,z97,z5]),(0,[z6,z1,z246,z2,z7,z4,z5]),(0,[z6,z1,z47,z2,z50,z4,z5])],[(0,[z54,z1,z35,z2,z7,z4,z5]),(0,[z6,z1,z2,z247,z7,z4,z5]),(0,[z6,z1,z248,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z249,z4,z5])],[(0,[z6,z160,z1,z35,z2,z7,z5]),(0,[z6,z250,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z251,z7,z4,z5]),(0,[z6,z142,z1,z2,z7,z83,z5]),(0,[z6,z1,z2,z7,z4,z5,z252]),(0,[z6,z1,z2,z7,z4,z253,z5])],[(0,[z6,z112,z1,z2,z7,z4,z161])],[(0,[z59,z6,z13,z1,z2,z7,z5])],[(0,[z6,z254,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z255,z7,z4,z5])]],
   [[(0,[z16,z6,z1,z102,z7,z4,z5])],[(0,[z34,z6,z54,z2,z7,z4,z5]),(1,[z6,z1,z244,z2,z4,z5]),(0,[z6,z31,z1,z154,z2,z7,z4]),(1,[z6,z1,z96,z39,z4,z5]),(0,[z256,z6,z1,z2,z7,z4,z5])],[(0,[z6,z1,z2,z32,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z257,z5])],[(0,[z6,z258,z1,z2,z7,z4,z5])],[(0,[z259,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z102,z132,z7,z4,z5]),(1,[z6,z1,z260,z7,z4,z5]),(0,[z6,z106,z1,z2,z7,z113,z5]),(0,[z6,z1,z261,z2,z7,z4,z5])],[(0,[z6,z1,z2,z60,z4,z227,z5]),(0,[z6,z1,z2,z7,z4,z87,z181]),(0,[z6,z31,z1,z2,z7,z4,z5]),(0,[z6,z1,z262,z2,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z104,z5]),(0,[z6,z1,z2,z7,z4,z263,z5]),(0,[z6,z1,z2,z7,z4,z57,z5]),(0,[z264,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z265,z5])],[(0,[z266,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z267,z2,z37,z7,z4]),(0,[z268,z6,z1,z2,z7,z4,z5]),(1,[z6,z1,z7,z269,z4,z5])]],
   [[(0,[z6,z1,z2,z236,z7,z4,z5]),(0,[z270,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z271,z4,z5])],[(0,[z16,z6,z1,z39,z7,z4,z5]),(0,[z6,z1,z272,z2,z7,z4,z5]),(0,[z6,z1,z2,z46,z138,z4,z5]),(0,[z6,z1,z2,z7,z273,z4,z5])],[(0,[z44,z34,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z274,z4,z5]),(0,[z6,z1,z275,z2,z7,z4,z5]),(0,[z6,z142,z1,z102,z7,z4,z5]),(0,[z6,z1,z2,z7,z276,z4,z5]),(1,[z6,z1,z2,z4,z241,z5])],[(0,[z6,z36,z1,z37,z7,z4,z5]),(0,[z6,z1,z277,z2,z7,z4,z5]),(0,[z6,z1,z82,z2,z7,z4,z5])],[(0,[z6,z1,z278,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z279]),(1,[z6,z1,z280,z7,z145,z5]),(0,[z6,z1,z2,z7,z165,z4,z161])],[(1,[z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z281,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z282,z5]),(0,[z6,z1,z2,z7,z4,z283,z5]),(0,[z6,z1,z2,z260,z7,z4,z5]),(0,[z6,z1,z2,z127,z4,z91,z5]),(0,[z284,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z285,z5]),(0,[z6,z1,z2,z7,z286,z4,z5])],[(0,[z148,z1,z149,z2,z7,z4,z5]),(0,[z148,z287,z6,z1,z7,z4,z5]),(0,[z6,z1,z2,z127,z4,z26,z5])],[(0,[z6,z1,z2,z288,z7,z4,z5]),(0,[z6,z1,z2,z25,z72,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z289]),(0,[z6,z1,z2,z7,z4,z290,z5])]],
   [[(0,[z6,z1,z2,z7,z4,z291,z5]),(0,[z6,z1,z2,z7,z4,z292,z5]),(0,[z6,z293,z1,z2,z7,z4,z5]),(0,[z59,z1,z2,z7,z4,z282,z5]),(0,[z6,z294,z1,z2,z7,z4,z5]),(1,[z6,z1,z2,z32,z4,z5]),(0,[z6,z1,z7,z145,z4,z97,z5]),(0,[z6,z1,z2,z7,z269,z4,z5]),(1,[z6,z1,z2,z50,z4,z91])],[(0,[z6,z1,z2,z7,z4,z204,z5]),(0,[z6,z1,z2,z7,z4,z295,z5])],[(0,[z6,z296,z1,z2,z7,z4,z5])],[(0,[z6,z297,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z298,z5]),(0,[z6,z142,z1,z39,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z5,z299]),(0,[z6,z1,z2,z7,z4,z300,z5]),(0,[z6,z10,z1,z2,z7,z26,z5]),(0,[z6,z1,z2,z7,z161,z5,z88])],[(0,[z59,z6,z1,z2,z7,z4,z238]),(0,[z6,z1,z2,z37,z7,z4,z5]),(0,[z301,z6,z1,z2,z7,z4,z5]),(1,[z6,z1,z82,z2,z4,z5]),(0,[z6,z1,z2,z7,z4,z302,z5])],[(0,[z34,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z303,z5]),(0,[z6,z1,z2,z304,z7,z4,z5]),(0,[z6,z1,z305,z2,z7,z4,z5]),(0,[z6,z1,z2,z50,z7,z4,z48])],[(0,[z306,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z307,z5]),(0,[z287,z6,z1,z132,z7,z4,z5]),(0,[z287,z6,z132,z2,z7,z4,z5]),(0,[z6,z1,z96,z2,z72,z4,z5]),(0,[z6,z1,z2,z7,z113,z4,z5]),(0,[z6,z1,z2,z7,z113,z4,z308]),(0,[z6,z1,z2,z7,z4,z309,z5])]],
   [[(0,[z6,z1,z2,z7,z4,z5,z184]),(0,[z6,z1,z2,z7,z4,z310,z5]),(0,[z6,z1,z2,z7,z311,z4,z5])],[(0,[z6,z1,z2,z7,z4,z5,z312]),(0,[z6,z1,z2,z7,z4,z313,z5]),(0,[z6,z1,z314,z2,z37,z7,z4]),(0,[z6,z1,z315,z2,z7,z4,z5])],[(0,[z6,z316,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z317,z5])],[(0,[z6,z1,z2,z7,z4,z124,z5]),(0,[z16,z6,z1,z2,z7,z4,z5]),(0,[z318,z6,z1,z2,z7,z4,z5]),(0,[z319,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z154,z2,z271,z4,z5])],[(0,[z6,z1,z2,z7,z320,z4,z5]),(0,[z6,z31,z1,z47,z2,z7,z4]),(0,[z6,z1,z2,z7,z4,z5,z321]),(0,[z6,z1,z2,z7,z4,z322,z5]),(0,[z6,z1,z2,z11,z4,z91,z5])],[(0,[z6,z323,z1,z2,z7,z4,z5]),(0,[z6,z2,z72,z7,z138,z4,z5]),(0,[z6,z1,z2,z324,z7,z4,z5]),(0,[z6,z1,z2,z11,z4,z26,z5])],[(0,[z6,z1,z2,z325,z7,z4,z5]),(0,[z326,z6,z1,z2,z7,z4,z5]),(0,[z45,z0,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z327,z5]),(0,[z6,z1,z2,z328,z7,z4,z5]),(0,[z6,z31,z1,z329,z7,z4,z5]),(0,[z6,z1,z2,z330,z7,z4,z5]),(0,[z6,z331,z1,z2,z7,z4,z5])],[(0,[z6,z54,z1,z2,z7,z4,z5]),(0,[z44,z6,z1,z2,z180,z4,z5]),(0,[z6,z1,z332,z2,z7,z4,z5]),(0,[z24,z1,z2,z7,z4,z87,z5]),(0,[z333,z6,z1,z2,z7,z4,z5]),(0,[z6,z132,z2,z37,z7,z4,z5]),(0,[z334,z6,z1,z2,z7,z4,z5]),(0,[z335,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z336,z7,z4,z5])]],
   [[(0,[z6,z1,z2,z337,z7,z4,z5]),(0,[z338,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z339,z4,z5]),(0,[z340,z6,z1,z2,z7,z4,z5]),(0,[z6,z31,z1,z2,z7,z341,z5]),(0,[z6,z1,z342,z2,z7,z4,z5])],[(0,[z16,z6,z1,z280,z7,z4,z5]),(0,[z6,z1,z2,z343,z7,z4,z5])],[(0,[z344,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z345,z2,z7,z4,z5]),(0,[z6,z106,z1,z2,z139,z4,z5]),(0,[z6,z1,z2,z7,z4,z346,z5])],[(0,[z6,z347,z1,z2,z7,z4,z5]),(0,[z6,z1,z39,z7,z145,z4,z5]),(0,[z6,z1,z280,z7,z145,z4,z5])],[(0,[z0,z1,z2,z7,z3,z4,z5]),(0,[z6,z1,z2,z7,z60,z175,z5]),(0,[z6,z1,z2,z7,z4,z87,z5]),(1,[z6,z36,z37,z7,z4,z5]),(0,[z348,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z349,z2,z7,z4,z5]),(0,[z6,z1,z102,z96,z7,z4,z5])],[(0,[z6,z1,z2,z7,z350,z4,z5]),(0,[z14,z6,z1,z93,z2,z7,z4]),(0,[z6,z142,z1,z2,z7,z4,z5]),(0,[z6,z142,z1,z2,z351,z4,z5]),(0,[z6,z1,z2,z352,z7,z4,z5])],[(0,[z353,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z47,z2,z138,z4,z5])],[(0,[z92,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z354,z4,z5]),(0,[z6,z1,z132,z2,z7,z4,z5]),(0,[z6,z1,z2,z4,z5,z169,z88]),(0,[z6,z355,z1,z2,z7,z4,z5])]],
   [[(0,[z59,z6,z106,z1,z2,z7,z5]),(0,[z1,z2,z7,z4,z87,z5,z29]),(0,[z6,z356,z1,z2,z7,z4,z5]),(1,[z6,z1,z2,z7,z341,z5]),(0,[z6,z357,z1,z2,z7,z4,z5]),(0,[z6,z1,z358,z2,z7,z4,z5])],[(1,[z6,z1,z359,z2,z7,z4]),(0,[z6,z106,z1,z2,z7,z175,z5]),(0,[z6,z1,z102,z2,z11,z4,z5])],[(0,[z6,z360,z1,z2,z7,z4,z5]),(0,[z287,z6,z1,z2,z203,z4,z5]),(0,[z6,z361,z1,z2,z7,z4,z5]),(0,[z6,z10,z1,z2,z25,z4,z5])],[(0,[z92,z6,z1,z35,z2,z7,z4]),(0,[z6,z1,z362,z2,z7,z4,z5]),(0,[z6,z142,z1,z280,z7,z4,z5]),(0,[z6,z1,z363,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z364])],[(0,[z365,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z366,z2,z7,z4,z5]),(0,[z45,z6,z1,z2,z7,z4,z204]),(0,[z6,z1,z2,z7,z367,z4,z5]),(0,[z6,z1,z49,z2,z7,z4,z5])],[],[(0,[z44,z6,z1,z2,z7,z232,z5]),(0,[z12,z6,z106,z1,z2,z7,z5])],[(0,[z6,z1,z2,z7,z368,z4,z5]),(0,[z6,z1,z37,z39,z7,z4,z5]),(1,[z6,z71,z2,z138,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z369]),(0,[z6,z1,z2,z7,z370,z4,z5]),(1,[z6,z1,z2,z7,z165,z161])]],
   [[(0,[z6,z1,z2,z371,z7,z4,z5]),(0,[z6,z372,z1,z2,z7,z4,z5]),(0,[z221,z14,z6,z1,z2,z7,z4]),(0,[z6,z1,z2,z7,z373,z4,z5]),(1,[z6,z1,z102,z127,z4,z5]),(0,[z6,z1,z7,z145,z4,z83,z5]),(0,[z6,z1,z2,z7,z4,z5,z374]),(0,[z6,z1,z2,z7,z4,z5,z375])],[(0,[z12,z6,z1,z2,z7,z4,z5]),(0,[z6,z376,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z377]),(0,[z6,z1,z2,z7,z4,z5,z378])],[(0,[z6,z1,z379,z35,z7,z4,z5])],[(0,[z6,z1,z380,z2,z7,z4,z5]),(1,[z221,z1,z2,z7,z4,z29]),(0,[z6,z1,z2,z50,z7,z4,z29]),(0,[z381,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z382,z5])],[(0,[z383,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z180,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z384]),(0,[z45,z6,z71,z1,z2,z4,z5]),(0,[z221,z6,z1,z2,z7,z4,z87])],[(0,[z6,z1,z2,z7,z4,z385,z5]),(0,[z6,z31,z1,z2,z80,z4,z5]),(0,[z6,z1,z2,z7,z4,z91,z5])],[(0,[z45,z6,z1,z96,z2,z4,z5]),(0,[z6,z1,z2,z7,z4,z15,z87]),(0,[z6,z31,z1,z2,z7,z4,z15]),(0,[z386,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z26,z5]),(1,[z6,z1,z49,z7,z4,z5])],[(0,[z16,z6,z36,z1,z7,z4,z5]),(0,[z6,z387,z1,z2,z7,z4,z5]),(0,[z6,z1,z102,z37,z7,z4,z5]),(0,[z6,z388,z1,z2,z7,z4,z5])]],
   [[(0,[z6,z1,z2,z7,z4,z5,z389]),(0,[z390,z6,z1,z2,z7,z4,z5]),(0,[z391,z6,z1,z2,z7,z4,z5]),(0,[z6,z13,z1,z2,z7,z113,z5]),(0,[z6,z392,z1,z2,z7,z4,z5]),(0,[z393,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z50,z7,z4,z5])],[(0,[z394,z6,z1,z2,z7,z4,z5]),(0,[z44,z6,z35,z2,z7,z4,z5]),(0,[z6,z1,z395,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z396]),(0,[z6,z1,z2,z7,z4,z161,z29])],[(0,[z6,z1,z2,z72,z3,z4,z5]),(0,[z6,z1,z2,z7,z203,z4,z5]),(0,[z6,z110,z1,z2,z7,z4,z5]),(0,[z6,z112,z1,z2,z7,z5,z88])],[(0,[z6,z1,z2,z7,z232,z4,z5]),(0,[z6,z1,z2,z7,z152,z5,z29]),(0,[z6,z1,z397,z2,z7,z4,z5]),(0,[z14,z6,z1,z2,z7,z4,z88])],[(0,[z6,z1,z398,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z3,z4,z5]),(0,[z6,z1,z2,z7,z4,z399,z5]),(0,[z6,z13,z2,z7,z113,z4,z5]),(0,[z6,z1,z2,z351,z7,z4,z5])],[(0,[z400,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z359,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z401]),(0,[z0,z6,z1,z96,z2,z4,z5]),(0,[z6,z402,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z403])],[(0,[z6,z1,z404,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z405,z4,z5]),(0,[z6,z1,z2,z7,z4,z161,z5])],[(0,[z6,z1,z2,z7,z406,z4,z5]),(0,[z6,z1,z2,z7,z407,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z408]),(0,[z409,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z229])]],
   [[(1,[z6,z1,z2,z343,z4,z5]),(0,[z410,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z39,z7,z127,z4,z5]),(0,[z6,z1,z280,z7,z127,z4,z5]),(0,[z6,z1,z2,z411,z7,z4,z5])],[(0,[z6,z1,z359,z35,z2,z7,z4]),(0,[z16,z1,z2,z17,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z227,z5]),(0,[z412,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z413,z2,z7,z4,z5])],[(0,[z414,z6,z1,z2,z7,z4,z5]),(0,[z6,z415,z1,z2,z7,z4,z5]),(0,[z6,z1,z416,z2,z7,z4,z5]),(0,[z6,z417,z1,z2,z7,z4,z5]),(0,[z6,z10,z1,z2,z4,z91,z5])],[(0,[z6,z1,z2,z7,z418,z4,z5]),(0,[z6,z10,z1,z2,z4,z26,z5])],[(0,[z6,z1,z2,z7,z419,z4,z5]),(0,[z6,z1,z21,z2,z7,z4,z5]),(0,[z6,z1,z420,z2,z7,z4,z5]),(0,[z6,z1,z421,z2,z7,z4,z5]),(1,[z14,z6,z2,z7,z4,z181])],[(1,[z6,z1,z2,z7,z4,z422]),(0,[z1,z2,z46,z7,z3,z4,z5]),(0,[z6,z1,z2,z423,z7,z4,z5]),(0,[z424,z6,z1,z2,z7,z4,z5])],[(0,[z16,z6,z1,z7,z4,z97,z5]),(0,[z6,z1,z2,z7,z425,z4,z5]),(1,[z6,z1,z240,z2,z7,z4])],[(0,[z426,z6,z1,z2,z7,z4,z5]),(0,[z1,z149,z2,z17,z7,z4,z5]),(0,[z6,z1,z2,z427,z7,z4,z5]),(0,[z6,z1,z428,z2,z7,z4,z5]),(0,[z6,z1,z2,z39,z7,z4,z5]),(1,[z6,z1,z93,z7,z4,z229])]],
   [[(1,[z6,z110,z2,z72,z4,z5]),(0,[z6,z1,z2,z7,z429,z4,z5]),(0,[z6,z1,z430,z2,z7,z4,z5])],[(1,[z6,z1,z2,z7,z4,z76]),(0,[z6,z431,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z4,z432,z5,z29]),(0,[z6,z1,z37,z7,z4,z83,z5]),(0,[z6,z10,z1,z433,z7,z4,z5]),(0,[z6,z434,z1,z2,z7,z4,z5])],[(1,[z6,z1,z7,z4,z28,z5]),(0,[z287,z6,z1,z37,z7,z4,z5]),(0,[z6,z1,z314,z2,z7,z4,z5]),(0,[z6,z10,z1,z217,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z435,z5]),(0,[z6,z1,z2,z7,z4,z81,z5]),(0,[z6,z1,z2,z25,z11,z4,z5])],[(0,[z6,z360,z1,z35,z2,z4,z5]),(0,[z45,z6,z1,z2,z7,z4,z5]),(0,[z6,z436,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z437,z4,z5]),(0,[z6,z1,z2,z7,z4,z438,z5]),(0,[z6,z1,z2,z7,z11,z4,z5])],[(0,[z6,z112,z1,z2,z7,z4,z88])],[(0,[z6,z1,z35,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z439,z5]),(0,[z6,z1,z2,z17,z7,z4,z5]),(0,[z6,z440,z1,z2,z7,z4,z5])],[(0,[z441,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z442,z2,z7,z4,z5]),(0,[z6,z36,z1,z2,z7,z4,z5]),(0,[z6,z1,z443,z2,z7,z4,z5])]],
   [[(0,[z6,z1,z2,z444,z7,z4,z5]),(1,[z6,z1,z2,z7,z4,z308]),(0,[z445,z6,z1,z2,z7,z4,z5]),(1,[z6,z1,z2,z351,z4,z5]),(0,[z6,z142,z1,z7,z4,z97,z5]),(1,[z6,z1,z430,z2,z4,z5]),(1,[z6,z1,z2,z4,z5,z169])],[(0,[z6,z1,z379,z2,z7,z4,z5]),(0,[z6,z1,z446,z2,z7,z4,z5]),(0,[z6,z112,z1,z2,z50,z7,z4])],[(0,[z6,z1,z2,z7,z175,z161,z5]),(0,[z6,z447,z1,z2,z7,z4,z5]),(0,[z6,z1,z430,z2,z4,z5,z88])],[(0,[z16,z6,z1,z17,z7,z4,z5]),(0,[z0,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z28,z5]),(0,[z6,z1,z2,z7,z448,z4,z5]),(0,[z6,z1,z96,z2,z11,z4,z5]),(0,[z6,z449,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z450,z4,z5])],[(0,[z6,z1,z451,z2,z7,z4,z5]),(1,[z6,z1,z2,z4,z432,z5]),(0,[z6,z1,z452,z2,z7,z4,z5])],[(0,[z6,z1,z93,z7,z4,z5,z229]),(0,[z6,z1,z47,z2,z11,z4,z5])],[(1,[z6,z1,z2,z135,z4,z5])],[(0,[z6,z1,z2,z7,z4,z5,z453]),(0,[z6,z1,z2,z7,z4,z454,z5]),(0,[z6,z1,z2,z7,z113,z282,z5]),(1,[z6,z1,z248,z7,z4,z5]),(0,[z6,z1,z248,z7,z4,z5,z29]),(0,[z6,z1,z2,z455,z7,z4,z5]),(0,[z6,z1,z47,z2,z7,z4,z91]),(0,[z6,z1,z2,z7,z4,z5,z456])]],
   [[(0,[z6,z1,z2,z457,z7,z4,z5]),(0,[z6,z1,z132,z39,z7,z4,z5]),(0,[z6,z106,z2,z7,z4,z175,z5]),(0,[z6,z1,z240,z2,z7,z4,z83]),(0,[z458,z6,z1,z2,z7,z4,z5]),(0,[z6,z459,z1,z2,z7,z4,z5])],[(0,[z44,z14,z6,z2,z7,z4,z5]),(0,[z6,z460,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z152,z5]),(0,[z6,z1,z2,z72,z7,z4,z5]),(0,[z6,z1,z2,z461,z7,z4,z5])],[(0,[z6,z1,z2,z7,z462,z4,z5]),(0,[z6,z1,z2,z25,z7,z4,z5])],[(0,[z6,z463,z1,z2,z7,z4,z5]),(0,[z6,z71,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z464,z4,z5]),(0,[z6,z1,z93,z96,z7,z4,z5]),(0,[z6,z112,z1,z154,z2,z7,z4])],[(0,[z6,z1,z47,z2,z72,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z465]),(0,[z6,z1,z2,z7,z165,z4,z88])],[(0,[z6,z466,z1,z2,z7,z4,z5]),(0,[z6,z106,z1,z134,z7,z4,z5]),(0,[z6,z13,z1,z2,z7,z175,z5]),(0,[z6,z1,z467,z2,z7,z4,z26]),(0,[z6,z1,z2,z7,z4,z5,z468])],[(0,[z469,z6,z1,z2,z7,z4,z5]),(1,[z6,z360,z1,z2,z4,z5]),(1,[z6,z1,z397,z7,z4,z5]),(0,[z6,z470,z1,z2,z7,z4,z5]),(0,[z6,z1,z471,z2,z7,z4,z5]),(0,[z6,z472,z1,z2,z7,z4,z5])],[(0,[z473,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z132,z17,z7,z4,z5]),(1,[z287,z6,z132,z7,z4,z5]),(0,[z6,z31,z2,z7,z4,z15,z5]),(0,[z6,z112,z1,z2,z7,z4,z5])]],
   [[(0,[z6,z147,z1,z2,z7,z4,z5]),(0,[z6,z474,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z475,z4,z5]),(0,[z6,z1,z2,z7,z4,z476,z5]),(1,[z6,z13,z2,z7,z113,z5]),(0,[z6,z31,z1,z2,z7,z4,z161])],[(1,[z6,z1,z21,z2,z4,z5]),(0,[z24,z6,z1,z2,z7,z4,z29]),(0,[z6,z477,z1,z2,z7,z5,z29]),(0,[z6,z1,z2,z478,z7,z4,z5]),(0,[z6,z479,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z83,z5]),(0,[z6,z480,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z481,z7,z4,z5])],[(0,[z6,z1,z2,z7,z482,z4,z5]),(0,[z6,z1,z2,z7,z483,z4,z5]),(0,[z6,z484,z1,z2,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z485,z5]),(1,[z6,z1,z154,z7,z4,z97]),(0,[z6,z1,z433,z2,z7,z4,z5]),(1,[z6,z1,z47,z2,z4,z48])],[(0,[z6,z1,z2,z7,z486,z4,z5]),(0,[z6,z1,z2,z7,z487,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z488])],[(0,[z6,z1,z2,z7,z4,z489,z5]),(0,[z6,z1,z2,z18,z7,z4,z5]),(1,[z6,z1,z314,z2,z7,z4])],[(0,[z6,z1,z2,z7,z490,z4,z5]),(0,[z16,z6,z1,z7,z4,z83,z5]),(0,[z24,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z138,z4,z91,z5]),(0,[z491,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z492]),(0,[z6,z1,z2,z7,z493,z4,z5]),(0,[z6,z494,z1,z2,z7,z4,z5])],[(0,[z495,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z496,z2,z7,z4,z5]),(0,[z6,z1,z2,z138,z4,z26,z5]),(0,[z6,z1,z2,z7,z4,z175,z5]),(0,[z497,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z154,z2,z7,z165,z4])]],
   [[(0,[z6,z1,z93,z2,z7,z165,z4]),(0,[z6,z1,z2,z498,z7,z4,z5])],[(0,[z499,z6,z1,z2,z7,z4,z5]),(0,[z148,z6,z1,z102,z7,z4,z5]),(0,[z6,z1,z154,z2,z7,z4,z29]),(1,[z6,z1,z329,z7,z4,z5]),(0,[z6,z1,z500,z2,z7,z4,z5])],[(0,[z6,z1,z2,z7,z501,z4,z5]),(0,[z6,z1,z93,z2,z7,z4,z29]),(0,[z6,z1,z2,z7,z4,z502,z5]),(1,[z6,z142,z1,z7,z83,z5]),(1,[z6,z10,z1,z2,z26,z5])],[(0,[z6,z6,z1,z2,z7,z4,z5]),(0,[z59,z6,z1,z2,z7,z282,z5]),(0,[z6,z1,z503,z2,z7,z4,z5])],[(0,[z44,z1,z35,z2,z7,z4,z5]),(0,[z6,z1,z37,z7,z4,z97,z5])],[(0,[z6,z160,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z504]),(0,[z6,z505,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z506,z7,z4,z5])],[(1,[z6,z1,z507,z7,z4,z5]),(0,[z6,z1,z508,z2,z7,z4,z5]),(0,[z59,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z93,z37,z7,z4,z5]),(0,[z6,z1,z154,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z165,z4,z5]),(0,[z6,z1,z2,z509,z7,z4,z5])],[(0,[z6,z1,z510,z2,z7,z4,z5]),(0,[z6,z1,z93,z2,z7,z4,z5]),(0,[z6,z1,z2,z25,z7,z11,z5]),(0,[z6,z1,z2,z7,z4,z511,z5])]],
   [[(0,[z34,z6,z2,z7,z4,z15,z5]),(0,[z6,z1,z2,z7,z512,z4,z5]),(0,[z6,z1,z2,z7,z513,z4,z5]),(0,[z6,z1,z132,z280,z7,z4,z5]),(0,[z6,z514,z1,z2,z7,z4,z5]),(0,[z6,z142,z1,z7,z4,z83,z5])],[(0,[z6,z1,z2,z7,z4,z515,z5]),(0,[z12,z6,z1,z2,z7,z282,z5]),(0,[z14,z6,z1,z2,z7,z4,z181]),(0,[z6,z1,z2,z7,z4,z5,z516])],[(0,[z148,z6,z1,z39,z7,z4,z5]),(0,[z45,z6,z1,z102,z2,z4,z5]),(0,[z6,z1,z132,z7,z4,z83,z5]),(1,[z6,z1,z2,z193,z7,z4]),(0,[z6,z1,z2,z329,z7,z4,z5]),(0,[z6,z1,z467,z2,z7,z4,z5])],[(0,[z16,z6,z1,z149,z7,z4,z5]),(1,[z6,z1,z517,z7,z4,z5]),(0,[z518,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z280,z2,z7,z145,z5])],[(0,[z44,z6,z54,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z113,z60,z5]),(0,[z6,z1,z2,z7,z4,z519,z5]),(0,[z6,z1,z2,z520,z7,z4,z5]),(0,[z6,z521,z1,z2,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z522,z5]),(0,[z6,z1,z2,z523,z7,z4,z5])],[(0,[z6,z1,z17,z37,z7,z4,z5]),(0,[z6,z1,z2,z50,z7,z4,z87]),(0,[z6,z1,z524,z2,z7,z4,z5]),(0,[z6,z1,z102,z2,z127,z4,z5]),(0,[z6,z1,z525,z2,z7,z4,z5]),(0,[z6,z142,z1,z2,z216,z4,z5]),(0,[z6,z112,z1,z47,z2,z7,z4])],[(0,[z6,z1,z2,z507,z7,z4,z5]),(0,[z65,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z526])]],
   [[(0,[z6,z1,z527,z2,z7,z4,z5]),(0,[z6,z1,z528,z2,z7,z4,z5]),(1,[z6,z1,z100,z2,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z529]),(0,[z6,z1,z2,z7,z530,z4,z5]),(0,[z531,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z532,z5])],[(0,[z148,z6,z1,z17,z7,z4,z5]),(0,[z148,z6,z1,z2,z7,z4,z422]),(0,[z0,z6,z1,z102,z2,z4,z5]),(0,[z6,z477,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z533,z5]),(0,[z6,z110,z1,z534,z7,z4,z5]),(0,[z535,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z536])],[(0,[z537,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z538])],[(0,[z6,z539,z1,z2,z7,z4,z5]),(0,[z6,z1,z267,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z540]),(0,[z6,z1,z102,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z541,z5])],[(0,[z6,z1,z2,z7,z4,z542,z5]),(0,[z6,z1,z2,z7,z4,z5,z543]),(0,[z6,z1,z2,z7,z4,z161,z87]),(0,[z6,z1,z239,z2,z7,z138,z4]),(0,[z6,z1,z2,z7,z544,z4,z5]),(0,[z6,z1,z2,z7,z145,z4,z5]),(1,[z6,z1,z2,z43,z4,z5]),(0,[z6,z545,z1,z2,z7,z4,z5])],[(0,[z546,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z547]),(0,[z6,z1,z2,z548,z7,z4,z5])],[(0,[z287,z6,z1,z2,z343,z4,z5])],[(0,[z549,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z132,z149,z7,z4,z5]),(0,[z6,z550,z1,z2,z7,z4,z5]),(0,[z551,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z7,z4,z5,z51,z88])]],
   [[(0,[z552,z6,z1,z2,z7,z4,z5]),(0,[z553,z6,z1,z2,z7,z4,z5]),(0,[z6,z554,z1,z2,z7,z4,z5]),(0,[z555,z6,z1,z2,z7,z4,z5]),(1,[z6,z1,z2,z80,z4,z5]),(0,[z6,z1,z2,z7,z341,z4,z5]),(0,[z6,z1,z556,z2,z7,z4,z5])],[(0,[z45,z6,z1,z47,z2,z4,z5]),(0,[z557,z6,z1,z2,z7,z4,z5]),(0,[z558,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z559,z2,z7,z4,z5]),(0,[z6,z1,z560,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z561,z5])],[(0,[z44,z6,z1,z2,z7,z4,z76]),(0,[z6,z147,z1,z35,z2,z4,z5]),(0,[z6,z1,z562,z7,z3,z4,z5]),(0,[z14,z6,z1,z2,z50,z7,z4]),(1,[z6,z1,z467,z2,z7,z4]),(0,[z6,z1,z2,z563,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z564,z5])],[(0,[z6,z1,z517,z2,z7,z4,z5]),(0,[z221,z1,z2,z7,z4,z5,z29]),(0,[z565,z6,z1,z2,z7,z4,z5]),(0,[z6,z31,z1,z2,z7,z81,z5]),(0,[z6,z1,z102,z2,z39,z4,z5])],[(0,[z566,z6,z1,z2,z7,z4,z5]),(0,[z148,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z567,z4,z5]),(0,[z6,z1,z2,z7,z568,z4,z5]),(0,[z6,z1,z2,z7,z4,z97,z5])],[(0,[z569,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z570,z2,z7,z4,z5]),(0,[z45,z6,z1,z2,z7,z4,z226]),(0,[z6,z1,z571,z2,z7,z4,z5]),(0,[z6,z572,z1,z2,z7,z4,z5]),(0,[z6,z573,z1,z2,z7,z4,z5])],[(1,[z45,z1,z2,z46,z4,z5]),(0,[z6,z1,z2,z574,z7,z4,z5]),(0,[z6,z106,z1,z260,z7,z4,z5]),(0,[z6,z575,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z576,z5]),(1,[z6,z112,z1,z2,z7,z88])],[]],
   [[(0,[z0,z6,z1,z47,z2,z4,z5]),(0,[z6,z1,z2,z7,z577,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z228]),(1,[z6,z1,z267,z2,z7,z4]),(0,[z6,z1,z578,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z113,z161,z5]),(0,[z6,z1,z2,z7,z4,z5,z579]),(0,[z6,z1,z2,z7,z4,z580,z5])],[(0,[z44,z6,z1,z2,z7,z4,z5]),(1,[z6,z1,z2,z7,z4,z226]),(0,[z6,z1,z2,z7,z282,z175,z5]),(0,[z6,z1,z581,z2,z7,z4,z5])],[(0,[z148,z6,z1,z280,z7,z4,z5]),(0,[z6,z1,z2,z46,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z582,z5]),(0,[z6,z1,z2,z7,z60,z4,z5]),(1,[z6,z1,z158,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z583,z5])],[(0,[z6,z1,z584,z7,z3,z4,z5]),(0,[z6,z110,z1,z397,z7,z4,z5]),(0,[z6,z1,z2,z7,z585,z4,z5]),(0,[z6,z1,z93,z154,z7,z4,z5]),(0,[z6,z1,z50,z7,z269,z4,z5]),(0,[z6,z1,z2,z7,z4,z586,z5])],[(0,[z148,z6,z1,z7,z4,z83,z5]),(0,[z0,z6,z1,z2,z46,z4,z5]),(0,[z6,z1,z2,z7,z4,z587,z5]),(0,[z6,z588,z1,z2,z7,z4,z5]),(0,[z14,z6,z1,z154,z2,z7,z4]),(0,[z6,z1,z2,z7,z4,z5,z589])],[(0,[z6,z1,z2,z590,z7,z4,z5]),(0,[z591,z6,z1,z2,z7,z4,z5]),(0,[z14,z6,z2,z7,z4,z5,z181])],[(0,[z12,z6,z1,z2,z7,z60,z5]),(0,[z65,z6,z2,z7,z4,z5,z29]),(0,[z287,z6,z1,z2,z7,z4,z5]),(0,[z6,z592,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z593]),(0,[z6,z1,z594,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z595])],[(0,[z6,z596,z1,z2,z7,z4,z5]),(1,[z6,z1,z534,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z597,z5])]],
   [[(0,[z6,z1,z183,z2,z7,z4,z5]),(0,[z1,z2,z7,z60,z4,z282,z5]),(0,[z14,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z598,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z599,z4,z5])],[(0,[z6,z600,z1,z2,z7,z4,z5]),(0,[z6,z1,z601,z2,z7,z4,z5]),(0,[z602,z6,z1,z2,z7,z4,z5]),(0,[z603,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z604,z5])],[(0,[z605,z6,z1,z2,z7,z4,z5]),(0,[z606,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z607,z5]),(0,[z6,z1,z93,z7,z145,z4,z5])],[(0,[z608,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z609,z7,z4,z5]),(0,[z12,z1,z2,z7,z60,z4,z5]),(0,[z6,z1,z2,z7,z610,z4,z5]),(0,[z6,z1,z96,z39,z7,z4,z5])],[(0,[z6,z1,z2,z611,z7,z4,z5]),(0,[z6,z1,z2,z18,z60,z4,z5]),(0,[z6,z1,z2,z7,z4,z612,z5]),(0,[z6,z1,z280,z2,z7,z83,z5]),(1,[z6,z1,z2,z7,z4,z98])],[(0,[z6,z1,z2,z613,z7,z4,z5]),(0,[z6,z1,z2,z7,z614,z4,z5]),(0,[z6,z1,z132,z7,z4,z97,z5]),(0,[z6,z10,z1,z96,z2,z4,z5])],[(0,[z6,z615,z1,z2,z7,z4,z5]),(0,[z616,z6,z1,z2,z7,z4,z5])],[(0,[z617,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z618,z2,z7,z4,z5]),(1,[z6,z1,z584,z7,z4,z5]),(0,[z6,z71,z1,z2,z138,z4,z5]),(0,[z6,z71,z2,z7,z138,z4,z5]),(0,[z619,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z620,z4,z5])]],
   [[(0,[z6,z1,z2,z7,z4,z621,z5]),(0,[z622,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z534,z7,z4,z5]),(0,[z6,z1,z2,z25,z127,z4,z5]),(0,[z6,z1,z7,z4,z97,z5,z229]),(0,[z6,z1,z623,z2,z7,z4,z5])],[(0,[z624,z6,z1,z2,z7,z4,z5]),(0,[z6,z625,z1,z2,z7,z4,z5]),(0,[z6,z1,z626,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z127,z4,z5]),(0,[z627,z6,z1,z2,z7,z4,z5])],[(0,[z6,z628,z1,z2,z7,z4,z5]),(0,[z221,z24,z1,z2,z7,z4,z5]),(0,[z6,z31,z1,z93,z2,z7,z4]),(0,[z6,z1,z154,z2,z43,z4,z5])],[(0,[z6,z1,z2,z7,z4,z5,z181]),(0,[z6,z629,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z241,z5]),(0,[z6,z1,z630,z2,z7,z4,z5]),(0,[z631,z6,z1,z2,z7,z4,z5])],[(1,[z605,z6,z1,z7,z4,z5]),(0,[z6,z1,z2,z632,z7,z4,z5])],[(0,[z6,z1,z633,z2,z7,z4,z5]),(0,[z6,z634,z1,z2,z7,z4,z5]),(0,[z6,z1,z635,z2,z7,z4,z5])],[(0,[z6,z1,z1,z2,z7,z4,z5]),(1,[z6,z1,z2,z7,z124,z5]),(1,[z6,z1,z379,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z636,z5]),(0,[z6,z1,z2,z7,z7,z4,z5]),(0,[z637,z6,z1,z2,z7,z4,z5]),(0,[z6,z71,z110,z2,z7,z4,z5]),(0,[z638,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z639,z7,z4,z5]),(0,[z6,z1,z102,z7,z145,z4,z5])],[(0,[z6,z1,z2,z7,z4,z640,z5])]],
   [[(0,[z148,z6,z36,z1,z7,z4,z5]),(0,[z6,z1,z2,z7,z641,z4,z5]),(1,[z6,z1,z2,z139,z4,z5]),(0,[z6,z1,z96,z2,z127,z4,z5]),(0,[z6,z1,z47,z2,z7,z165,z4]),(0,[z6,z1,z69,z2,z7,z4,z5])],[(0,[z6,z1,z642,z2,z7,z4,z5]),(1,[z6,z1,z2,z216,z4,z5]),(0,[z6,z1,z643,z2,z7,z4,z5])],[(0,[z12,z6,z1,z2,z7,z161,z5]),(0,[z6,z1,z47,z2,z7,z4,z29]),(0,[z6,z1,z2,z7,z4,z432,z5]),(1,[z6,z1,z2,z7,z4,z178])],[(0,[z6,z1,z2,z644,z7,z4,z5]),(1,[z59,z1,z2,z7,z282,z5]),(0,[z6,z1,z2,z7,z645,z4,z5])],[(0,[z59,z12,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z238]),(0,[z24,z6,z1,z2,z7,z4,z87]),(1,[z6,z1,z239,z2,z7,z4]),(0,[z6,z1,z2,z7,z135,z4,z5]),(0,[z6,z1,z2,z7,z646,z4,z5]),(0,[z6,z647,z1,z2,z7,z4,z5])],[(0,[z6,z1,z96,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z648,z5])],[(0,[z6,z1,z2,z7,z649,z4,z5]),(0,[z6,z1,z650,z2,z7,z4,z5]),(0,[z287,z6,z36,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z651,z5])],[(0,[z44,z6,z1,z507,z7,z4,z5]),(0,[z14,z6,z1,z47,z2,z7,z4]),(0,[z6,z1,z652,z2,z7,z4,z5]),(0,[z6,z1,z47,z2,z7,z4,z5])]],
   [[(0,[z6,z1,z2,z7,z653,z4,z5]),(0,[z6,z1,z584,z2,z7,z4,z5]),(1,[z6,z1,z562,z7,z4,z5]),(0,[z6,z1,z2,z7,z654,z4,z5]),(0,[z6,z1,z2,z7,z655,z4,z5]),(0,[z6,z656,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z657]),(0,[z6,z1,z2,z7,z4,z658,z5]),(0,[z6,z1,z2,z7,z4,z5,z659]),(0,[z6,z1,z2,z660,z7,z4,z5]),(0,[z6,z1,z154,z2,z7,z4,z97]),(0,[z6,z1,z2,z7,z4,z5,z88])],[(0,[z6,z1,z2,z7,z661,z4,z5]),(0,[z6,z1,z2,z7,z4,z662,z5]),(0,[z663,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z664,z7,z4,z5]),(0,[z6,z1,z93,z2,z7,z4,z97])],[(0,[z6,z1,z665,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z666,z5]),(0,[z6,z1,z2,z7,z667,z4,z5])],[(0,[z6,z1,z2,z7,z668,z4,z5]),(0,[z6,z1,z2,z669,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z670]),(0,[z6,z1,z96,z280,z7,z4,z5]),(0,[z6,z671,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z672,z4,z5]),(1,[z6,z1,z433,z7,z4,z5]),(0,[z6,z10,z1,z2,z7,z4,z5])],[(0,[z6,z323,z1,z35,z2,z7,z5]),(0,[z6,z1,z2,z7,z4,z5,z673]),(0,[z6,z1,z154,z2,z7,z4,z87]),(0,[z6,z1,z2,z7,z113,z4,z178])],[(0,[z6,z1,z93,z2,z7,z4,z87]),(0,[z674,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z675]),(0,[z6,z1,z96,z2,z39,z4,z5]),(0,[z6,z1,z96,z7,z4,z83,z5])],[(1,[z6,z1,z183,z7,z4,z5]),(1,[z6,z1,z2,z7,z4,z184]),(0,[z45,z1,z2,z46,z7,z4,z5]),(0,[z6,z1,z2,z7,z676,z4,z5]),(0,[z6,z1,z2,z7,z4,z57,z26])],[(0,[z6,z1,z2,z7,z4,z5,z422]),(0,[z148,z6,z1,z7,z4,z97,z5]),(0,[z6,z1,z2,z7,z4,z677,z5]),(0,[z678,z6,z1,z2,z7,z4,z5]),(0,[z6,z1,z47,z2,z39,z4,z5])]],
   [[(0,[z6,z106,z13,z2,z7,z4,z5]),(0,[z6,z31,z1,z2,z7,z4,z88])],[(0,[z6,z1,z149,z37,z7,z4,z5]),(0,[z6,z1,z2,z562,z7,z4,z5]),(1,[z6,z1,z7,z4,z137,z5]),(0,[z6,z679,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z193,z7,z138,z4]),(0,[z680,z6,z1,z2,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z29,z88]),(1,[z6,z477,z1,z2,z7,z5]),(0,[z6,z681,z1,z2,z7,z4,z5])],[(0,[z6,z1,z682,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z683,z4,z5])],[(0,[z684,z6,z1,z2,z7,z4,z5]),(1,[z6,z1,z2,z7,z4,z104]),(0,[z6,z1,z517,z7,z60,z4,z5]),(0,[z6,z1,z2,z7,z685,z4,z5]),(0,[z6,z1,z2,z7,z4,z686,z5])],[(0,[z6,z1,z2,z7,z4,z5,z29]),(0,[z6,z1,z2,z7,z4,z687,z5])],[(0,[z688,z6,z1,z2,z7,z4,z5]),(0,[z605,z6,z1,z35,z7,z4,z5]),(0,[z6,z689,z1,z2,z7,z4,z5]),(0,[z6,z690,z1,z2,z7,z4,z5])],[(0,[z6,z691,z1,z2,z7,z4,z5]),(1,[z148,z1,z149,z7,z4,z5]),(0,[z6,z1,z102,z2,z138,z4,z5])]],
   [[],[(0,[z6,z1,z2,z7,z4,z5,z692]),(0,[z6,z110,z1,z2,z138,z4,z5]),(0,[z6,z1,z2,z7,z693,z4,z5]),(0,[z6,z694,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z695,z4,z5])],[(0,[z287,z16,z6,z1,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z137,z5]),(0,[z6,z1,z2,z7,z4,z5,z5]),(0,[z6,z696,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z308]),(0,[z6,z697,z1,z2,z7,z4,z5]),(1,[z6,z1,z2,z271,z4,z5]),(0,[z6,z1,z2,z698,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z699])],[(1,[z6,z323,z1,z2,z7,z5]),(0,[z6,z1,z2,z700,z7,z4,z5]),(0,[z6,z1,z102,z7,z127,z4,z5]),(0,[z6,z1,z158,z7,z4,z26,z5])],[(1,[z34,z54,z2,z7,z4,z5]),(0,[z14,z34,z6,z2,z7,z4,z5]),(0,[z6,z1,z244,z2,z17,z4,z5]),(0,[z6,z1,z2,z701,z7,z4,z5]),(0,[z12,z6,z112,z1,z2,z7,z5]),(0,[z6,z1,z280,z37,z7,z4,z5])],[(1,[z6,z1,z2,z7,z4,z77]),(0,[z702,z6,z1,z2,z7,z4,z5]),(0,[z221,z6,z31,z1,z2,z7,z4]),(0,[z6,z1,z280,z2,z7,z4,z5]),(0,[z6,z703,z1,z2,z7,z4,z5])],[(1,[z6,z1,z2,z236,z4,z5]),(0,[z6,z1,z704,z2,z7,z4,z5]),(0,[z148,z16,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z5,z705]),(0,[z6,z1,z101,z2,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z5,z706])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z6,z1,z707,z7,z4,z5]),(0,[z6,z1,z2,z7,z152,z5]),(0,[z6,z248,z7,z4,z5,z228]),(0,[z6,z1,z329,z80,z4,z5]),(0,[z6,z1,z101,z32,z4,z5])],[(0,[z6,z1,z397,z138,z4,z5]),(0,[z6,z142,z1,z240,z7,z4]),(0,[z6,z1,z708,z2,z4,z5])],[(0,[z6,z1,z2,z709,z4,z5]),(0,[z6,z1,z7,z4,z710,z5]),(0,[z6,z1,z2,z7,z4,z711])],[(0,[z6,z1,z2,z180,z4,z76]),(0,[z605,z6,z1,z7,z4,z5]),(0,[z6,z160,z1,z2,z7,z5]),(0,[z6,z1,z712,z2,z4,z238]),(0,[z340,z1,z2,z7,z4,z29])],[(0,[z6,z1,z2,z713,z4,z5]),(0,[z6,z1,z714,z2,z4,z5]),(0,[z6,z1,z2,z7,z4,z715]),(0,[z6,z1,z2,z7,z4,z716])],[(0,[z6,z477,z1,z248,z7,z5]),(0,[z6,z1,z717,z7,z4,z5]),(0,[z6,z31,z2,z32,z4,z15]),(0,[z6,z1,z7,z4,z718,z5])],[(0,[z0,z1,z38,z2,z4,z5]),(0,[z6,z545,z2,z7,z113,z5]),(0,[z6,z10,z1,z2,z57,z26])],[(0,[z6,z1,z2,z719,z4,z5]),(0,[z6,z1,z2,z7,z720,z5]),(0,[z44,z92,z6,z2,z7,z4]),(0,[z6,z1,z244,z132,z4,z5]),(0,[z6,z1,z2,z721,z4,z5]),(0,[z6,z1,z722,z7,z4,z5]),(0,[z6,z1,z723,z2,z4,z227]),(0,[z6,z1,z248,z7,z152,z5]),(0,[z6,z1,z2,z7,z655,z161]),(0,[z6,z1,z2,z139,z4,z5]),(0,[z6,z1,z280,z7,z724,z5])]],
   [[(0,[z6,z1,z725,z2,z4,z5]),(0,[z6,z1,z726,z2,z7,z4]),(0,[z6,z71,z2,z727,z4,z5]),(0,[z6,z1,z2,z7,z4,z728]),(1,[z6,z2,z7,z4,z729]),(0,[z6,z1,z2,z25,z11,z5])],[(0,[z6,z1,z2,z7,z4,z730]),(0,[z16,z1,z643,z7,z4,z5]),(0,[z6,z1,z731,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z178])],[(0,[z6,z1,z2,z180,z4,z5]),(0,[z44,z323,z35,z2,z7,z5]),(0,[z6,z1,z2,z7,z732,z5]),(0,[z518,z1,z2,z7,z282,z5]),(0,[z6,z1,z733,z7,z4,z5]),(0,[z6,z1,z127,z4,z309,z5])],[(0,[z6,z1,z734,z7,z4,z5]),(0,[z6,z1,z2,z4,z735,z5]),(0,[z12,z1,z7,z60,z137,z5]),(0,[z6,z1,z239,z2,z7,z4]),(0,[z6,z1,z234,z127,z4,z5]),(0,[z6,z1,z736,z2,z7,z4])],[(0,[z6,z1,z102,z177,z4,z5]),(0,[z6,z1,z737,z7,z4,z5]),(0,[z6,z1,z7,z738,z4,z5]),(0,[z14,z6,z1,z430,z2,z4]),(0,[z6,z1,z2,z7,z4,z739]),(0,[z6,z1,z154,z7,z4,z740])],[(0,[z6,z1,z2,z7,z741,z5]),(0,[z6,z106,z260,z7,z175,z5]),(0,[z6,z1,z2,z4,z742,z5])],[(0,[z6,z1,z183,z7,z4,z76]),(0,[z24,z1,z2,z7,z4,z743]),(0,[z6,z1,z744,z2,z7,z4]),(0,[z6,z1,z280,z216,z4,z5])],[(0,[z6,z745,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z746]),(0,[z6,z1,z747,z7,z4,z5]),(0,[z6,z748,z1,z7,z4,z5]),(0,[z6,z31,z208,z2,z7,z4]),(0,[z6,z1,z7,z4,z740,z229]),(0,[z6,z10,z1,z217,z26,z5])]],
   [[(0,[z6,z1,z2,z749,z4,z5]),(0,[z6,z1,z750,z2,z7,z4]),(0,[z221,z65,z2,z7,z4,z29]),(0,[z6,z1,z2,z203,z4,z5])],[(0,[z6,z1,z751,z7,z4,z5]),(0,[z6,z1,z2,z7,z752,z5]),(0,[z6,z1,z2,z7,z4,z753])],[(0,[z6,z1,z433,z7,z4,z5])],[(0,[z6,z1,z754,z2,z7,z4]),(0,[z148,z1,z149,z7,z4,z422]),(0,[z148,z1,z755,z7,z4,z5]),(0,[z24,z1,z2,z7,z4,z87]),(0,[z6,z1,z2,z7,z756,z5]),(0,[z6,z1,z217,z7,z4,z5]),(0,[z6,z1,z271,z4,z97,z5])],[(0,[z6,z1,z757,z7,z4,z5]),(0,[z6,z1,z2,z758,z4,z5]),(0,[z6,z1,z2,z4,z759,z5]),(0,[z65,z6,z2,z7,z4,z181]),(0,[z6,z1,z2,z7,z89,z161]),(0,[z6,z1,z93,z329,z7,z4]),(0,[z6,z1,z216,z4,z83,z5])],[(0,[z6,z1,z760,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z761]),(0,[z16,z6,z1,z244,z4,z5]),(0,[z6,z575,z2,z72,z4,z5])],[(0,[z6,z323,z1,z379,z7,z5]),(0,[z6,z1,z240,z37,z7,z4]),(0,[z6,z106,z2,z7,z175,z5])],[(0,[z6,z1,z762,z2,z4,z5]),(0,[z6,z1,z763,z7,z4,z5]),(0,[z6,z1,z2,z4,z227,z5]),(0,[z6,z1,z7,z764,z4,z5])]],
   [[(0,[z287,z6,z682,z7,z4,z5]),(0,[z6,z142,z1,z7,z658,z5])],[(0,[z6,z1,z2,z7,z4,z765]),(0,[z6,z1,z712,z2,z4,z5]),(0,[z6,z477,z1,z2,z7,z5]),(0,[z6,z1,z766,z2,z7,z4]),(0,[z6,z13,z2,z7,z113,z178]),(0,[z6,z1,z82,z145,z4,z5])],[(0,[z44,z745,z2,z7,z4,z5]),(0,[z6,z1,z47,z2,z193,z4])],[(0,[z6,z1,z2,z7,z4,z104]),(0,[z6,z1,z93,z7,z4,z673]),(0,[z6,z1,z82,z132,z4,z5]),(0,[z6,z1,z102,z217,z4,z5]),(0,[z6,z1,z7,z4,z97,z740]),(0,[z6,z1,z467,z7,z4,z33]),(0,[z6,z1,z767,z7,z4,z5])],[(0,[z6,z1,z768,z7,z4,z5]),(0,[z1,z755,z2,z7,z4,z5]),(0,[z12,z1,z2,z7,z253,z5]),(0,[z6,z1,z93,z314,z7,z4])],[(0,[z6,z1,z2,z769,z4,z5]),(0,[z6,z31,z2,z7,z341,z15]),(0,[z6,z1,z47,z269,z4,z5])],[(0,[z6,z1,z2,z236,z4,z76]),(0,[z148,z1,z149,z7,z4,z5]),(0,[z6,z1,z93,z7,z4,z422]),(0,[z6,z1,z770,z7,z4,z5]),(0,[z6,z771,z1,z7,z4,z5]),(0,[z6,z1,z2,z4,z5,z711])],[(0,[z6,z147,z160,z1,z2,z5]),(0,[z6,z1,z7,z4,z772,z5]),(0,[z6,z773,z1,z2,z7,z5]),(0,[z6,z774,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z775]),(0,[z6,z1,z776,z2,z7,z4]),(0,[z6,z1,z2,z7,z4,z777]),(0,[z6,z1,z778,z7,z4,z5]),(0,[z6,z1,z2,z4,z779,z5])]],
   [[(0,[z6,z780,z1,z2,z7,z5]),(0,[z6,z2,z72,z727,z4,z5]),(0,[z6,z1,z47,z2,z4,z377])],[(0,[z6,z1,z2,z4,z5,z781]),(0,[z6,z1,z2,z7,z5,z782]),(0,[z65,z6,z2,z7,z4,z15]),(0,[z65,z6,z477,z2,z7,z5]),(0,[z6,z1,z2,z4,z783,z5])],[(0,[z115,z1,z2,z3,z4,z5]),(0,[z6,z477,z2,z7,z5,z228]),(0,[z551,z1,z2,z7,z4,z29]),(0,[z6,z1,z2,z7,z784,z5]),(0,[z340,z14,z6,z2,z7,z4]),(0,[z6,z142,z1,z216,z83,z5])],[(0,[z6,z1,z507,z7,z124,z5]),(0,[z16,z1,z244,z17,z4,z5]),(0,[z6,z1,z785,z2,z7,z4]),(0,[z6,z786,z1,z2,z7,z5]),(0,[z6,z1,z2,z4,z787,z5]),(0,[z6,z2,z7,z4,z15,z729]),(0,[z6,z392,z1,z127,z4,z5])],[(0,[z16,z6,z1,z82,z4,z5]),(0,[z59,z1,z2,z7,z752,z5]),(0,[z6,z116,z1,z2,z26,z5]),(0,[z6,z1,z2,z7,z4,z788]),(0,[z6,z31,z1,z49,z7,z4]),(0,[z6,z186,z1,z93,z7,z4])],[(0,[z605,z6,z147,z1,z4,z5]),(0,[z6,z1,z244,z2,z4,z5]),(0,[z65,z6,z2,z50,z7,z4]),(0,[z6,z1,z96,z39,z4,z5]),(0,[z6,z1,z96,z664,z4,z5]),(0,[z6,z1,z7,z145,z310,z5])],[(0,[z605,z6,z1,z359,z7,z4]),(0,[z6,z1,z2,z7,z789,z5]),(0,[z6,z1,z2,z790,z4,z5]),(0,[z221,z1,z2,z7,z152,z29]),(0,[z6,z31,z2,z7,z4,z729])],[]],
   [[(0,[z6,z1,z507,z180,z4,z5]),(0,[z44,z35,z2,z7,z4,z76]),(0,[z6,z1,z2,z4,z791,z5]),(0,[z6,z792,z1,z2,z4,z5]),(0,[z6,z1,z260,z7,z4,z5])],[(0,[z6,z1,z2,z18,z4,z5]),(0,[z603,z1,z2,z7,z4,z87])],[(0,[z6,z1,z2,z793,z7,z4]),(0,[z6,z1,z2,z794,z4,z5]),(0,[z6,z1,z96,z22,z4,z5]),(0,[z6,z131,z2,z7,z4,z15]),(0,[z6,z1,z47,z217,z4,z5])],[(0,[z44,z147,z35,z2,z4,z5]),(0,[z92,z6,z1,z379,z7,z4]),(0,[z6,z1,z795,z7,z4,z5]),(0,[z6,z1,z102,z512,z4,z5]),(0,[z6,z1,z2,z7,z796,z5]),(0,[z6,z1,z314,z2,z797,z4]),(0,[z6,z1,z7,z269,z4,z5]),(0,[z6,z1,z2,z798,z4,z5]),(0,[z6,z1,z799,z2,z7,z4]),(0,[z6,z1,z93,z698,z7,z4])],[(0,[z6,z1,z7,z800,z4,z5]),(0,[z6,z575,z132,z7,z4,z5]),(0,[z6,z1,z801,z7,z4,z5]),(0,[z6,z1,z802,z7,z4,z5])],[(0,[z6,z803,z2,z7,z4,z5]),(0,[z6,z1,z804,z2,z4,z5]),(0,[z6,z1,z158,z138,z4,z5])],[(0,[z44,z160,z35,z2,z7,z5]),(0,[z6,z1,z2,z4,z805,z5]),(0,[z6,z1,z2,z7,z806,z5]),(0,[z65,z24,z6,z2,z7,z4]),(0,[z6,z1,z69,z7,z4,z87]),(0,[z807,z1,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z161,z808])],[(0,[z44,z35,z2,z7,z4,z5]),(0,[z6,z1,z809,z7,z4,z5]),(0,[z6,z1,z2,z810,z4,z5]),(0,[z65,z6,z154,z2,z7,z4])]],
   [[(0,[z6,z1,z183,z7,z4,z184]),(0,[z1,z2,z7,z60,z752,z5]),(0,[z6,z1,z2,z7,z811,z4]),(0,[z6,z1,z812,z7,z4,z5]),(0,[z6,z1,z280,z7,z145,z5])],[(0,[z6,z1,z2,z7,z4,z813]),(0,[z6,z1,z2,z814,z4,z5]),(0,[z1,z2,z7,z4,z815,z5]),(0,[z6,z1,z2,z11,z5,z155])],[(0,[z1,z2,z7,z4,z743,z29]),(0,[z6,z1,z7,z4,z5,z816]),(0,[z6,z1,z7,z4,z724,z5])],[(0,[z6,z1,z507,z7,z4,z184]),(0,[z6,z817,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z818,z5]),(0,[z6,z1,z102,z530,z4,z5]),(0,[z6,z1,z2,z7,z4,z819]),(0,[z6,z1,z69,z4,z5,z169])],[(0,[z6,z1,z820,z7,z4,z5]),(0,[z16,z1,z510,z7,z4,z5]),(0,[z6,z1,z2,z32,z4,z5]),(0,[z6,z31,z1,z2,z43,z4]),(0,[z6,z1,z2,z7,z821,z5]),(0,[z6,z258,z1,z2,z26,z5]),(0,[z6,z1,z154,z271,z4,z97]),(0,[z6,z1,z2,z50,z4,z91])],[(0,[z605,z6,z360,z1,z4,z5]),(0,[z6,z1,z822,z7,z4,z5]),(0,[z6,z1,z571,z127,z4,z5])],[(0,[z6,z1,z823,z7,z4,z5]),(0,[z6,z1,z2,z7,z824,z5]),(0,[z6,z1,z825,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z826]),(0,[z6,z1,z2,z827,z4,z5]),(0,[z6,z1,z2,z828,z4,z5]),(0,[z6,z1,z829,z7,z4,z5]),(0,[z6,z1,z2,z830,z4,z5]),(0,[z6,z1,z82,z127,z4,z5]),(0,[z6,z1,z47,z2,z450,z4])],[(0,[z6,z1,z2,z4,z5,z831]),(0,[z6,z2,z832,z7,z4,z5]),(0,[z6,z1,z397,z72,z4,z5]),(0,[z6,z833,z1,z2,z4,z5]),(0,[z6,z1,z216,z4,z97,z5]),(0,[z6,z1,z2,z4,z5,z834])]],
   [[(0,[z1,z2,z7,z752,z282,z5]),(0,[z6,z1,z7,z4,z835,z308])],[(0,[z6,z836,z2,z7,z4,z5]),(0,[z6,z1,z82,z2,z4,z5]),(0,[z6,z1,z93,z7,z4,z56]),(0,[z6,z1,z2,z837,z4,z5])],[(0,[z6,z160,z1,z379,z7,z5]),(0,[z0,z1,z635,z2,z4,z5]),(0,[z6,z1,z584,z138,z4,z5]),(0,[z6,z1,z838,z2,z4,z5]),(0,[z6,z1,z839,z7,z4,z5]),(0,[z6,z1,z2,z7,z341,z88])],[(0,[z6,z13,z633,z2,z7,z5]),(1,[z6,z840,z7,z4,z5])],[(0,[z6,z1,z2,z4,z841,z5]),(0,[z45,z6,z1,z467,z2,z4]),(0,[z6,z1,z39,z4,z532,z5])],[(0,[z842,z1,z2,z7,z4,z5]),(0,[z6,z1,z7,z145,z5,z374])],[(0,[z6,z1,z843,z2,z7,z4]),(0,[z16,z1,z755,z7,z4,z5]),(0,[z6,z1,z2,z4,z844,z5]),(0,[z6,z1,z845,z7,z4,z5]),(0,[z24,z1,z598,z2,z7,z4]),(0,[z6,z846,z2,z7,z4,z5])],[(0,[z6,z1,z847,z7,z4,z5]),(0,[z6,z1,z2,z848,z4,z5]),(0,[z6,z1,z467,z2,z39,z4])]],
   [[(0,[z6,z1,z183,z236,z4,z5]),(0,[z6,z1,z849,z2,z7,z4]),(0,[z1,z2,z850,z3,z4,z5]),(0,[z6,z1,z2,z851,z4,z5]),(0,[z6,z1,z101,z7,z4,z5]),(0,[z6,z1,z2,z7,z852,z5]),(0,[z386,z6,z1,z102,z4,z5]),(0,[z6,z112,z1,z2,z7,z561])],[(0,[z617,z6,z132,z7,z4,z5]),(1,[z1,z2,z7,z4,z743]),(0,[z221,z2,z7,z4,z228,z29]),(0,[z6,z1,z2,z7,z4,z853]),(0,[z6,z1,z7,z4,z5,z835]),(0,[z6,z1,z82,z96,z4,z5]),(0,[z6,z1,z2,z7,z165,z808])],[(0,[z1,z745,z2,z7,z4,z5]),(0,[z6,z323,z1,z359,z2,z7]),(0,[z6,z854,z1,z2,z7,z5]),(0,[z6,z1,z2,z4,z855,z238]),(0,[z6,z1,z158,z216,z4,z5]),(0,[z6,z1,z2,z783,z26,z5]),(0,[z6,z1,z269,z4,z91,z5])],[(0,[z6,z1,z507,z236,z4,z5]),(0,[z6,z147,z1,z2,z4,z5]),(0,[z6,z1,z7,z4,z856,z137]),(0,[z6,z857,z1,z2,z4,z5]),(0,[z6,z10,z1,z2,z658,z5])],[(0,[z6,z1,z2,z7,z4,z858]),(0,[z6,z1,z859,z2,z4,z5]),(0,[z34,z2,z7,z4,z5,z207]),(0,[z860,z6,z2,z7,z4,z5]),(0,[z6,z1,z2,z4,z91,z226]),(0,[z6,z105,z2,z7,z175,z5]),(0,[z6,z861,z1,z2,z4,z5]),(0,[z1,z2,z7,z4,z5,z862]),(1,[z6,z1,z7,z724,z5])],[(0,[z6,z1,z2,z25,z141,z5]),(0,[z6,z1,z2,z863,z4,z5]),(0,[z6,z1,z2,z7,z4,z864]),(0,[z6,z1,z2,z7,z4,z865]),(0,[z6,z1,z2,z866,z4,z5]),(0,[z6,z31,z2,z7,z4,z15]),(0,[z6,z31,z2,z7,z4,z201]),(0,[z6,z1,z2,z7,z4,z867])],[(0,[z6,z1,z868,z7,z4,z5]),(0,[z6,z1,z869,z2,z7,z4]),(0,[z6,z1,z870,z7,z4,z5])],[(0,[z6,z1,z871,z2,z7,z4]),(0,[z45,z1,z2,z4,z519,z5]),(0,[z12,z1,z2,z7,z752,z5]),(0,[z6,z1,z2,z872,z4,z5]),(0,[z6,z1,z2,z4,z5,z873])]],
   [[(0,[z6,z36,z37,z7,z4,z5]),(0,[z6,z1,z134,z135,z4,z5]),(0,[z6,z112,z1,z2,z7,z808])],[(0,[z6,z874,z2,z7,z4,z5]),(0,[z0,z6,z1,z158,z4,z5]),(0,[z6,z1,z2,z4,z5,z875]),(0,[z6,z876,z1,z2,z4,z5]),(0,[z6,z1,z877,z7,z4,z5])],[(0,[z12,z1,z2,z7,z60,z5]),(0,[z65,z6,z47,z2,z7,z4]),(0,[z6,z112,z1,z69,z7,z4])],[(0,[z6,z1,z2,z878,z4,z5]),(0,[z1,z149,z755,z7,z4,z5]),(0,[z6,z879,z1,z2,z7,z4]),(0,[z6,z1,z880,z2,z7,z4]),(0,[z6,z1,z2,z881,z4,z5]),(0,[z6,z1,z882,z2,z7,z4]),(0,[z6,z112,z1,z430,z2,z88])],[(0,[z6,z1,z2,z7,z4,z883]),(0,[z6,z1,z884,z7,z4,z5]),(0,[z6,z1,z517,z18,z4,z5]),(0,[z6,z1,z240,z132,z7,z4])],[(0,[z44,z35,z507,z7,z4,z5]),(0,[z12,z1,z2,z60,z227,z5]),(0,[z6,z1,z2,z885,z4,z5])],[(0,[z6,z1,z2,z7,z4,z886]),(0,[z6,z355,z2,z7,z175,z5]),(0,[z6,z1,z329,z7,z81,z5]),(0,[z6,z1,z467,z2,z11,z4])],[(0,[z6,z887,z1,z2,z7,z5]),(0,[z6,z1,z2,z7,z5,z888]),(0,[z6,z1,z889,z7,z4,z5]),(0,[z6,z1,z2,z890,z4,z5]),(0,[z6,z1,z2,z891,z4,z5]),(0,[z14,z6,z225,z2,z7,z4]),(0,[z6,z1,z2,z32,z341,z5])]],
   [[(0,[z6,z1,z2,z892,z4,z5]),(0,[z619,z1,z2,z7,z4,z29])],[(0,[z6,z1,z893,z7,z4,z5]),(0,[z221,z1,z7,z4,z28,z29]),(0,[z6,z1,z2,z7,z894,z5]),(0,[z6,z1,z2,z7,z4,z895]),(0,[z6,z1,z7,z4,z5,z740]),(0,[z6,z1,z896,z7,z4,z5])],[(0,[z6,z1,z7,z4,z897,z5]),(0,[z6,z1,z2,z4,z898,z422]),(0,[z6,z1,z4,z137,z227,z5]),(0,[z6,z1,z2,z899,z4,z5]),(0,[z6,z1,z900,z7,z4,z5]),(0,[z6,z142,z1,z7,z173,z5])],[(0,[z605,z6,z160,z1,z7,z5]),(0,[z6,z901,z1,z2,z7,z4]),(0,[z6,z1,z100,z4,z28,z5]),(0,[z6,z71,z2,z138,z4,z5]),(0,[z6,z1,z7,z724,z83,z5]),(0,[z6,z1,z49,z7,z165,z4]),(0,[z6,z1,z2,z7,z165,z161])],[(0,[z6,z1,z2,z902,z4,z5]),(0,[z6,z1,z903,z2,z7,z4]),(0,[z6,z1,z2,z904,z4,z5]),(0,[z1,z755,z17,z7,z4,z5]),(0,[z148,z689,z1,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z204]),(0,[z0,z6,z1,z467,z2,z4]),(0,[z6,z1,z905,z7,z4,z5])],[(0,[z6,z1,z2,z7,z232,z76]),(0,[z92,z6,z323,z1,z2,z7]),(0,[z6,z1,z2,z7,z4,z906]),(0,[z6,z1,z49,z7,z4,z29]),(0,[z6,z1,z2,z907,z4,z5]),(0,[z6,z1,z2,z7,z4,z908]),(0,[z6,z1,z2,z7,z4,z909]),(0,[z6,z2,z7,z4,z729,z181]),(0,[z6,z1,z47,z2,z4,z492]),(0,[z6,z142,z1,z82,z83,z5]),(0,[z6,z1,z2,z50,z4,z711])],[(0,[z44,z379,z35,z7,z4,z5]),(0,[z6,z1,z7,z4,z5,z910]),(0,[z6,z31,z1,z430,z2,z4])],[(0,[z221,z1,z2,z7,z4,z29]),(0,[z6,z1,z2,z911,z4,z5])]],
   [[(0,[z6,z1,z2,z180,z124,z5]),(0,[z6,z1,z2,z4,z855,z5]),(0,[z6,z1,z912,z7,z4,z5]),(0,[z6,z1,z93,z7,z4,z28])],[(0,[z6,z913,z2,z7,z4,z5]),(0,[z6,z1,z7,z4,z5,z914]),(0,[z59,z494,z1,z2,z7,z5]),(0,[z6,z459,z1,z47,z2,z4])],[(0,[z6,z106,z442,z2,z7,z5])],[(0,[z6,z1,z2,z7,z4,z915]),(0,[z65,z6,z100,z2,z4,z5]),(0,[z6,z1,z916,z7,z4,z5]),(0,[z6,z1,z7,z4,z917,z5]),(0,[z6,z1,z101,z7,z341,z5])],[(0,[z6,z1,z2,z7,z232,z5]),(0,[z6,z1,z2,z7,z5,z918]),(0,[z6,z1,z919,z7,z4,z5]),(0,[z6,z1,z920,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z921]),(0,[z6,z1,z2,z4,z898,z5]),(0,[z6,z1,z2,z7,z922,z5]),(0,[z6,z2,z7,z4,z923,z5]),(0,[z6,z1,z49,z50,z4,z91])],[(0,[z6,z2,z7,z4,z5,z228]),(0,[z6,z1,z2,z924,z4,z5]),(0,[z6,z1,z2,z7,z4,z238]),(0,[z221,z1,z248,z7,z4,z29]),(0,[z6,z31,z329,z7,z4,z15]),(0,[z6,z1,z93,z2,z7,z341]),(0,[z6,z142,z1,z7,z98,z83])],[(0,[z6,z106,z2,z135,z175,z5]),(0,[z6,z1,z925,z2,z4,z5]),(0,[z6,z1,z926,z7,z4,z5])]],
   [[(0,[z0,z1,z2,z850,z4,z5]),(0,[z6,z1,z467,z2,z127,z4])],[(0,[z6,z1,z2,z7,z4,z927]),(0,[z6,z1,z2,z7,z4,z928]),(0,[z6,z1,z929,z7,z4,z5]),(0,[z6,z1,z2,z7,z930,z5]),(0,[z6,z13,z2,z7,z852,z5]),(0,[z6,z258,z1,z7,z83,z5])],[(0,[z6,z1,z7,z513,z83,z5]),(0,[z59,z42,z1,z2,z7,z5]),(0,[z287,z6,z132,z203,z4,z5]),(0,[z6,z71,z2,z193,z138,z4]),(0,[z6,z1,z931,z2,z7,z4])],[(0,[z6,z1,z2,z932,z4,z5]),(0,[z6,z1,z183,z7,z124,z5]),(0,[z6,z1,z2,z7,z124,z184]),(0,[z6,z1,z7,z4,z28,z422]),(0,[z6,z1,z37,z343,z4,z5]),(0,[z6,z1,z158,z72,z4,z5]),(0,[z6,z1,z96,z933,z4,z5]),(0,[z6,z1,z7,z4,z33,z57])],[(0,[z16,z6,z1,z240,z7,z4]),(0,[z6,z1,z642,z39,z4,z5])],[(0,[z44,z359,z35,z2,z7,z4]),(1,[z1,z2,z850,z4,z5]),(0,[z6,z1,z2,z727,z4,z5]),(0,[z6,z2,z7,z727,z4,z5]),(0,[z6,z1,z2,z80,z81,z5]),(0,[z6,z1,z934,z7,z4,z5])],[(0,[z6,z160,z1,z359,z2,z7]),(0,[z1,z2,z7,z4,z87,z743]),(0,[z6,z480,z132,z7,z4,z5]),(0,[z6,z1,z935,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z936]),(0,[z6,z417,z37,z7,z4,z5]),(0,[z6,z1,z2,z937,z4,z5]),(0,[z6,z1,z938,z7,z4,z5]),(0,[z6,z1,z467,z2,z72,z4])]],
   [[(0,[z6,z1,z183,z180,z4,z5]),(0,[z6,z1,z2,z180,z4,z184]),(0,[z6,z939,z2,z7,z4,z5]),(0,[z6,z1,z940,z2,z4,z308]),(0,[z6,z1,z940,z2,z4,z5]),(0,[z14,z6,z2,z7,z4,z181])],[(0,[z6,z1,z2,z7,z4,z422]),(0,[z6,z1,z941,z7,z4,z5]),(0,[z6,z1,z102,z676,z4,z5])],[(0,[z6,z942,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z943]),(0,[z6,z1,z2,z4,z5,z944]),(0,[z6,z1,z2,z7,z4,z743]),(0,[z6,z1,z2,z7,z4,z945])],[(0,[z6,z1,z2,z7,z4,z946]),(0,[z6,z2,z7,z4,z15,z453]),(0,[z6,z1,z2,z4,z947,z5]),(0,[z6,z1,z47,z2,z4,z543]),(0,[z6,z1,z100,z2,z152,z5]),(0,[z6,z1,z280,z7,z614,z5]),(0,[z6,z1,z948,z2,z7,z4]),(0,[z6,z1,z2,z7,z4,z949]),(0,[z14,z6,z363,z2,z7,z4]),(0,[z6,z1,z2,z7,z4,z950]),(0,[z6,z1,z951,z2,z4,z5]),(0,[z6,z1,z2,z4,z5,z952]),(0,[z6,z1,z93,z7,z4,z229]),(0,[z6,z1,z953,z7,z4,z5]),(0,[z6,z1,z158,z7,z4,z57]),(0,[z6,z1,z954,z7,z4,z5]),(0,[z6,z1,z7,z955,z4,z5])],[(0,[z6,z1,z2,z7,z956,z5]),(0,[z6,z110,z2,z72,z4,z5]),(0,[z6,z1,z2,z7,z487,z161]),(0,[z6,z142,z1,z241,z83,z5])],[(0,[z6,z1,z2,z7,z4,z76]),(0,[z6,z1,z957,z2,z4,z5]),(0,[z6,z1,z7,z4,z958,z226]),(0,[z12,z1,z517,z7,z60,z5]),(0,[z6,z7,z4,z28,z5,z228]),(0,[z6,z1,z2,z50,z4,z432]),(0,[z6,z1,z7,z464,z4,z97]),(0,[z6,z112,z1,z2,z43,z4]),(0,[z6,z1,z430,z2,z165,z4])],[(0,[z6,z1,z2,z959,z4,z5]),(0,[z6,z1,z2,z7,z4,z960]),(0,[z6,z1,z7,z4,z28,z5]),(0,[z6,z1,z961,z7,z4,z5]),(0,[z0,z1,z584,z3,z4,z5]),(0,[z59,z1,z2,z7,z282,z104]),(0,[z6,z1,z2,z962,z4,z5]),(0,[z6,z963,z2,z7,z4,z5]),(0,[z6,z1,z964,z7,z4,z5]),(0,[z6,z1,z2,z25,z693,z5]),(0,[z6,z1,z965,z7,z4,z5])],[(0,[z6,z2,z7,z4,z15,z184]),(0,[z6,z1,z430,z2,z4,z29]),(0,[z6,z1,z966,z7,z4,z5]),(0,[z6,z2,z7,z4,z852,z5]),(0,[z6,z1,z7,z4,z5,z967])]],
   [[(0,[z605,z92,z6,z1,z7,z4]),(0,[z16,z1,z38,z7,z4,z5]),(0,[z6,z1,z584,z72,z4,z5]),(0,[z6,z36,z267,z37,z7,z4]),(0,[z6,z1,z968,z7,z4,z5]),(0,[z6,z1,z101,z80,z4,z5]),(0,[z6,z1,z7,z4,z969,z5])],[(0,[z6,z1,z39,z501,z4,z5]),(0,[z6,z1,z4,z28,z432,z5]),(0,[z6,z1,z260,z135,z4,z5]),(0,[z6,z1,z2,z4,z241,z5]),(0,[z6,z1,z2,z25,z783,z5])],[(0,[z6,z588,z1,z7,z83,z5]),(0,[z6,z1,z240,z96,z7,z4]),(0,[z6,z1,z240,z7,z145,z4])],[(0,[z6,z1,z2,z236,z124,z5]),(0,[z6,z970,z2,z7,z4,z5]),(0,[z1,z2,z7,z4,z752,z5]),(0,[z6,z1,z2,z7,z971,z5]),(0,[z6,z1,z93,z7,z462,z4])],[(0,[z6,z1,z2,z7,z4,z5]),(0,[z6,z360,z1,z359,z2,z4]),(0,[z45,z6,z1,z158,z4,z5]),(0,[z6,z1,z972,z7,z4,z5]),(0,[z6,z1,z2,z7,z973,z5]),(0,[z6,z1,z2,z7,z4,z308]),(0,[z6,z1,z2,z351,z4,z5]),(0,[z6,z1,z430,z2,z4,z5])],[(0,[z6,z1,z974,z7,z4,z5]),(0,[z6,z1,z975,z7,z4,z5]),(0,[z6,z31,z2,z80,z4,z15]),(0,[z6,z1,z2,z7,z4,z976]),(0,[z6,z1,z977,z7,z4,z5]),(0,[z6,z1,z50,z269,z4,z91]),(0,[z6,z1,z2,z4,z978,z5])],[(0,[z6,z1,z2,z979,z4,z5]),(0,[z6,z1,z2,z7,z4,z980]),(1,[z6,z1,z7,z4,z740]),(1,[z6,z1,z2,z783,z5])],[(0,[z6,z1,z2,z981,z4,z5]),(0,[z6,z1,z2,z933,z4,z5]),(0,[z6,z982,z2,z7,z4,z5])]],
   [[(0,[z6,z1,z2,z4,z432,z5]),(0,[z45,z514,z1,z2,z4,z5]),(0,[z6,z1,z933,z127,z4,z5]),(0,[z6,z1,z4,z5,z51,z169])],[(0,[z6,z2,z7,z4,z983,z5]),(0,[z6,z1,z2,z984,z4,z5]),(0,[z6,z1,z2,z985,z4,z5])],[(0,[z6,z1,z507,z7,z232,z5]),(0,[z6,z147,z1,z379,z4,z5]),(0,[z6,z1,z2,z7,z4,z986]),(0,[z6,z1,z2,z135,z4,z5]),(0,[z6,z1,z2,z50,z80,z4]),(0,[z6,z1,z93,z216,z4,z5]),(0,[z6,z1,z47,z2,z4,z711])],[(0,[z6,z1,z248,z7,z4,z5]),(0,[z6,z1,z987,z7,z4,z238]),(0,[z6,z1,z93,z7,z4,z279]),(0,[z6,z1,z988,z7,z4,z5]),(0,[z6,z1,z154,z329,z7,z4]),(0,[z6,z10,z1,z158,z4,z5])],[(0,[z6,z1,z989,z7,z4,z5]),(0,[z148,z6,z1,z240,z7,z4]),(0,[z65,z6,z2,z7,z152,z5]),(0,[z6,z1,z990,z7,z4,z5])],[(0,[z44,z35,z2,z7,z124,z5]),(0,[z6,z1,z2,z991,z4,z5]),(0,[z6,z1,z517,z4,z227,z5]),(0,[z6,z1,z2,z7,z4,z992]),(0,[z6,z1,z993,z7,z4,z5])],[(0,[z45,z6,z1,z397,z4,z5]),(0,[z6,z539,z2,z72,z4,z5]),(0,[z6,z1,z723,z2,z7,z4]),(0,[z6,z1,z2,z7,z4,z994]),(0,[z6,z142,z1,z82,z4,z5]),(0,[z6,z1,z995,z7,z4,z5])],[(0,[z6,z1,z996,z7,z4,z5]),(0,[z6,z1,z7,z4,z5,z997]),(0,[z0,z1,z562,z3,z4,z5]),(0,[z6,z1,z248,z4,z432,z5])]],
   [[(0,[z6,z1,z2,z7,z4,z998]),(0,[z6,z1,z2,z4,z999,z5]),(0,[z1000,z6,z1,z2,z7,z4]),(0,[z99,z1,z2,z7,z4,z87])],[(0,[z1001,z6,z1,z2,z7,z4]),(0,[z6,z477,z1,z2,z432,z5]),(0,[z6,z1,z2,z1002,z4,z5]),(0,[z6,z1,z1003,z2,z4,z5])],[(0,[z287,z6,z840,z7,z4,z5]),(0,[z6,z1004,z1,z7,z4,z5]),(0,[z6,z1,z2,z4,z91,z378]),(0,[z6,z1,z1005,z7,z4,z5])],[(0,[z6,z1,z2,z236,z4,z184]),(0,[z6,z1,z2,z7,z1006,z5]),(0,[z16,z1,z21,z17,z4,z5]),(0,[z287,z6,z132,z7,z4,z5]),(0,[z6,z1007,z1,z2,z4,z5])],[(0,[z6,z1,z359,z379,z7,z4]),(0,[z6,z1008,z1,z2,z4,z5]),(0,[z92,z6,z160,z1,z2,z7]),(0,[z6,z1,z1009,z7,z4,z5]),(0,[z6,z477,z1,z154,z2,z7]),(0,[z6,z1,z2,z1010,z7,z4]),(0,[z14,z6,z1,z69,z7,z4])],[(0,[z6,z1,z2,z1011,z4,z5]),(0,[z6,z132,z840,z7,z4,z5])],[(0,[z44,z605,z35,z7,z4,z5]),(0,[z6,z1,z7,z1012,z4,z5]),(0,[z6,z1,z1013,z7,z4,z5]),(0,[z558,z1,z2,z7,z60,z5]),(0,[z6,z1,z1014,z2,z7,z4]),(0,[z6,z1,z2,z1015,z4,z5]),(0,[z6,z10,z1,z467,z2,z4])],[(0,[z6,z447,z37,z7,z4,z5]),(0,[z6,z1,z2,z797,z4,z5]),(0,[z6,z1,z630,z39,z4,z5]),(0,[z6,z142,z1,z7,z724,z5]),(0,[z6,z1,z154,z7,z4,z97])]],
   [[(0,[z6,z1,z47,z2,z620,z4])],[(0,[z6,z1016,z1,z2,z7,z5]),(0,[z6,z1,z1017,z7,z4,z5])],[(0,[z6,z1,z1018,z2,z4,z5]),(0,[z45,z1,z2,z46,z4,z204]),(0,[z6,z1,z2,z1019,z4,z5]),(0,[z6,z1020,z1,z2,z4,z5]),(0,[z6,z1,z7,z4,z5,z1021])],[(0,[z6,z1,z1022,z7,z4,z5]),(0,[z6,z1,z1023,z2,z4,z422]),(0,[z148,z1,z149,z7,z4,z77]),(0,[z45,z1,z2,z850,z4,z5]),(0,[z6,z106,z2,z7,z852,z5])],[(0,[z92,z34,z6,z2,z7,z4]),(0,[z1024,z6,z1,z2,z7,z4]),(0,[z6,z1,z467,z2,z138,z4])],[(0,[z44,z35,z183,z7,z4,z5]),(0,[z44,z35,z2,z7,z4,z184]),(0,[z6,z323,z147,z1,z2,z5]),(0,[z6,z1,z2,z7,z1025,z5]),(0,[z6,z1,z329,z7,z4,z5]),(0,[z6,z258,z1,z102,z4,z5]),(0,[z6,z1,z430,z69,z4,z5])],[(0,[z6,z1,z1026,z7,z4,z5]),(0,[z6,z1,z2,z850,z4,z5]),(0,[z65,z6,z2,z7,z4,z161]),(0,[z6,z10,z1,z2,z26,z5])],[(0,[z6,z1027,z1,z2,z7,z4]),(0,[z6,z1,z2,z7,z4,z1028]),(0,[z6,z697,z132,z7,z4,z5]),(0,[z6,z1,z2,z7,z341,z5]),(0,[z6,z1,z2,z7,z341,z308])]],
   [[(0,[z6,z1,z2,z7,z1029,z5]),(0,[z6,z1,z359,z2,z7,z4]),(0,[z34,z745,z2,z7,z4,z5]),(0,[z16,z6,z1,z343,z4,z5]),(0,[z6,z36,z314,z37,z7,z4]),(0,[z6,z1,z329,z32,z4,z5]),(0,[z6,z31,z2,z90,z7,z4])],[(0,[z65,z6,z2,z7,z4,z184]),(0,[z6,z100,z2,z4,z5,z228]),(0,[z6,z1,z2,z7,z1030,z5]),(0,[z6,z1,z2,z50,z4,z586])],[(0,[z6,z1,z507,z7,z4,z5]),(0,[z6,z1,z2,z1031,z4,z5]),(0,[z6,z1,z2,z7,z4,z1032]),(0,[z6,z1,z7,z4,z1033,z5]),(0,[z6,z1,z47,z2,z4,z432]),(0,[z6,z472,z2,z138,z4,z5]),(0,[z6,z1,z134,z139,z4,z5]),(0,[z1034,z6,z1,z2,z7,z5]),(0,[z6,z1,z217,z25,z4,z5]),(0,[z6,z1,z7,z4,z1035,z5]),(0,[z6,z1,z1036,z7,z4,z5])],[(0,[z6,z1,z1037,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z1038]),(0,[z6,z573,z2,z72,z4,z5]),(0,[z6,z1,z93,z271,z4,z5])],[(0,[z6,z1,z2,z7,z4,z1039]),(0,[z6,z293,z37,z7,z4,z5]),(0,[z6,z1,z314,z329,z7,z4]),(0,[z6,z71,z239,z2,z138,z4]),(0,[z6,z1,z2,z25,z437,z5]),(0,[z6,z1,z1040,z2,z4,z5])],[(0,[z14,z549,z6,z2,z7,z4]),(0,[z6,z1,z2,z7,z4,z1041]),(0,[z221,z1,z2,z7,z4,z743])],[(0,[z6,z1,z1023,z2,z4,z5]),(0,[z0,z6,z1,z397,z4,z5]),(0,[z45,z1,z246,z2,z4,z5]),(0,[z6,z1,z2,z1042,z4,z5]),(0,[z6,z1,z2,z1043,z4,z5]),(0,[z6,z1,z1044,z2,z4,z5])],[(0,[z6,z1,z2,z1045,z4,z5]),(0,[z6,z1,z517,z7,z4,z5]),(0,[z6,z71,z570,z2,z4,z5]),(0,[z6,z1,z1046,z7,z4,z5]),(0,[z6,z1,z102,z127,z4,z5])]],
   [[(1,[z1,z755,z7,z4,z5]),(0,[z6,z1,z766,z7,z4,z137]),(0,[z6,z1,z2,z432,z152,z5]),(0,[z6,z1,z49,z7,z4,z87]),(0,[z6,z1047,z1,z2,z7,z4])],[(0,[z6,z1,z2,z7,z1048,z5]),(0,[z591,z1,z149,z7,z4,z5]),(0,[z0,z1,z2,z520,z4,z5]),(0,[z6,z625,z2,z138,z4,z5]),(0,[z14,z6,z2,z7,z4,z729]),(0,[z6,z1,z2,z43,z165,z4]),(0,[z6,z1,z2,z4,z91,z711])],[(0,[z6,z1,z2,z7,z4,z1049])],[(0,[z6,z2,z7,z4,z5,z1050]),(0,[z6,z1,z2,z43,z4,z29]),(0,[z6,z1,z7,z4,z1051,z5]),(0,[z6,z2,z7,z852,z175,z5]),(0,[z6,z1,z1052,z7,z4,z5]),(0,[z6,z1,z2,z1053,z4,z5])],[(0,[z6,z1,z2,z1054,z7,z4]),(0,[z6,z1,z100,z2,z4,z5]),(0,[z6,z1055,z2,z7,z4,z5]),(0,[z6,z1056,z1,z2,z7,z5]),(0,[z6,z1,z47,z2,z4,z675])],[(0,[z6,z1,z2,z7,z1057,z5]),(0,[z44,z35,z2,z236,z4,z5]),(0,[z6,z1,z1058,z2,z7,z5]),(0,[z6,z323,z360,z1,z2,z5]),(0,[z6,z1,z1059,z7,z4,z5]),(0,[z6,z1,z49,z7,z4,z5])],[(0,[z6,z1,z2,z1060,z4,z5]),(0,[z6,z1,z2,z7,z4,z1061]),(0,[z6,z110,z496,z2,z4,z5]),(0,[z6,z1062,z1,z2,z7,z5]),(0,[z221,z1,z2,z4,z432,z29])],[(0,[z6,z1,z2,z1063,z4,z5]),(0,[z6,z1,z47,z2,z80,z4]),(0,[z6,z1,z102,z933,z4,z5]),(0,[z6,z1,z158,z11,z4,z5])]],
   [[(0,[z6,z1,z7,z4,z1064,z5]),(0,[z6,z1,z314,z7,z4,z97]),(0,[z1065,z6,z1,z7,z4,z5]),(0,[z6,z1,z47,z2,z667,z4]),(0,[z6,z1,z2,z43,z4,z5]),(0,[z6,z1,z1066,z2,z4,z5]),(0,[z6,z1,z2,z11,z783,z5]),(0,[z6,z112,z1,z49,z7,z4])],[(0,[z6,z360,z160,z1,z2,z5]),(0,[z6,z1067,z2,z7,z4,z5]),(0,[z6,z1,z1068,z7,z4,z5])],[(0,[z92,z6,z147,z1,z2,z4]),(0,[z1,z2,z850,z7,z4,z5])],[(1,[z745,z2,z7,z4,z5]),(0,[z6,z1,z2,z4,z1069,z5]),(0,[z6,z1,z1070,z7,z4,z5]),(0,[z6,z331,z2,z138,z4,z5]),(0,[z6,z1,z1071,z7,z4,z5]),(0,[z6,z1,z2,z1072,z4,z5]),(0,[z6,z10,z1,z2,z783,z5])],[(0,[z6,z1,z2,z80,z4,z5])],[(1,[z1,z2,z7,z752,z5]),(0,[z6,z1,z93,z7,z4,z740])],[(0,[z6,z1,z2,z7,z1073,z5]),(0,[z6,z1,z2,z7,z1074,z5]),(0,[z221,z65,z6,z2,z7,z4]),(0,[z6,z1,z2,z1075,z4,z5]),(0,[z6,z1,z467,z2,z7,z4]),(0,[z6,z1,z69,z7,z165,z4])],[(0,[z6,z1,z2,z7,z1076,z5]),(0,[z348,z1,z17,z7,z4,z5]),(0,[z6,z1,z2,z343,z4,z5]),(0,[z6,z1,z2,z193,z4,z91]),(0,[z6,z1,z2,z7,z4,z1077]),(0,[z14,z6,z1,z2,z43,z4])]],
   [[(0,[z148,z6,z1,z343,z4,z5]),(0,[z6,z1,z329,z7,z341,z5]),(0,[z6,z1,z39,z933,z4,z5]),(0,[z6,z1078,z2,z7,z4,z5])],[(0,[z6,z1,z2,z7,z5,z1079]),(0,[z6,z1,z2,z1080,z4,z5]),(0,[z6,z106,z2,z139,z175,z5]),(0,[z6,z112,z1,z2,z7,z173]),(0,[z6,z1,z430,z4,z5,z51])],[(0,[z6,z1,z2,z1081,z4,z5]),(0,[z6,z1,z2,z1082,z4,z5]),(0,[z45,z1,z2,z46,z4,z5]),(0,[z6,z1,z47,z2,z4,z529]),(0,[z6,z1,z1083,z7,z4,z5]),(0,[z6,z1,z2,z193,z80,z4]),(0,[z6,z1,z102,z216,z4,z5]),(0,[z6,z1,z217,z4,z91,z5]),(0,[z6,z1,z2,z7,z5,z808])],[(0,[z6,z1,z2,z7,z4,z1084]),(0,[z6,z110,z534,z72,z4,z5]),(0,[z6,z1,z744,z260,z7,z4]),(0,[z6,z1,z217,z4,z26,z5])],[(0,[z6,z1,z2,z7,z4,z1085]),(0,[z6,z1,z1086,z7,z4,z5])],[(0,[z6,z1,z2,z7,z1087,z5]),(0,[z6,z1,z2,z7,z4,z226]),(0,[z6,z1,z240,z2,z7,z4])],[(0,[z6,z1,z975,z7,z4,z226]),(0,[z6,z254,z2,z7,z113,z5]),(0,[z6,z1,z869,z2,z135,z4])],[(0,[z6,z1,z2,z1088,z4,z5]),(0,[z1089,z1,z2,z7,z4,z5]),(0,[z1090,z6,z1,z7,z4,z5])]],
   [[(0,[z6,z1,z1091,z7,z4,z5]),(0,[z14,z6,z278,z2,z7,z4]),(0,[z6,z1,z2,z7,z4,z1092]),(0,[z6,z1,z1093,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z1094]),(0,[z6,z1,z2,z4,z432,z226]),(0,[z59,z1,z2,z7,z282,z238]),(0,[z6,z1095,z1,z7,z4,z5])],[(0,[z6,z1,z430,z2,z4,z87]),(0,[z6,z1,z2,z7,z1096,z5]),(0,[z6,z1,z2,z7,z4,z1097])],[(0,[z6,z1,z2,z1098,z4,z5]),(0,[z6,z1,z1099,z7,z4,z5]),(0,[z6,z1,z1100,z2,z4,z5]),(0,[z6,z1,z534,z7,z4,z5]),(0,[z6,z1,z39,z216,z4,z5]),(0,[z6,z1,z154,z43,z4,z97])],[(0,[z6,z1,z2,z1101,z4,z5]),(0,[z41,z1,z2,z7,z4,z29])],[(0,[z6,z1,z2,z7,z1102,z5])],[(0,[z287,z6,z132,z343,z4,z5])],[(0,[z6,z1,z2,z7,z4,z1103]),(0,[z6,z477,z1,z2,z7,z161]),(0,[z6,z1,z1104,z7,z4,z5]),(0,[z6,z1,z2,z4,z5,z169])]],
   [[(0,[z6,z1,z2,z1105,z4,z5]),(0,[z6,z1,z2,z1106,z4,z5]),(0,[z6,z1107,z1,z2,z7,z4]),(0,[z6,z1,z2,z4,z711,z48])],[(0,[z6,z1,z7,z4,z1108,z5]),(0,[z6,z1,z2,z1109,z4,z5]),(0,[z393,z1,z2,z7,z4,z87]),(0,[z6,z1,z840,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z1110]),(0,[z6,z10,z1,z467,z2,z26])],[(0,[z6,z1,z183,z7,z232,z5]),(0,[z6,z1,z2,z7,z232,z184]),(0,[z6,z1,z2,z7,z4,z1111]),(0,[z6,z1,z82,z217,z4,z5])],[(0,[z6,z1,z260,z139,z4,z5]),(0,[z6,z1,z2,z50,z7,z341])],[(0,[z6,z1,z1112,z7,z4,z5]),(0,[z12,z1,z2,z18,z60,z5]),(0,[z6,z1,z7,z933,z4,z5]),(0,[z6,z1,z280,z7,z544,z5])],[(0,[z44,z92,z35,z2,z7,z4]),(0,[z6,z1,z2,z7,z1113,z5]),(0,[z6,z110,z397,z72,z4,z5]),(0,[z1114,z1,z2,z7,z4,z5]),(0,[z6,z1,z240,z82,z2,z4]),(0,[z6,z1,z1115,z2,z4,z5]),(0,[z6,z1,z2,z7,z4,z808])],[(0,[z6,z1,z2,z7,z4,z1116]),(0,[z6,z1,z101,z7,z81,z5]),(0,[z6,z1,z2,z7,z724,z5])],[(0,[z6,z1,z154,z7,z4,z28]),(0,[z6,z1,z2,z7,z4,z1117]),(0,[z6,z1,z2,z80,z341,z5]),(0,[z6,z1,z7,z4,z97,z143])]],
   [[(0,[z6,z477,z1,z2,z7,z238]),(0,[z6,z1,z82,z2,z4,z98])],[(0,[z6,z1,z280,z7,z185,z5]),(0,[z6,z1,z755,z7,z4,z5]),(0,[z6,z1,z2,z1118,z4,z5]),(0,[z6,z1,z96,z574,z4,z5])],[(0,[z6,z1,z2,z7,z124,z5]),(0,[z6,z1,z379,z7,z4,z5]),(0,[z221,z1,z100,z2,z4,z29]),(0,[z6,z1,z2,z1119,z4,z5]),(1,[z6,z2,z7,z852,z5]),(0,[z6,z1120,z1,z2,z7,z5])],[(0,[z6,z1,z2,z7,z4,z1121]),(0,[z6,z1,z2,z7,z1122,z5]),(0,[z54,z745,z2,z7,z4,z5]),(0,[z6,z1,z2,z1123,z4,z5]),(0,[z6,z31,z2,z7,z81,z15]),(0,[z6,z1,z7,z4,z5,z1124]),(0,[z6,z112,z1,z69,z7,z88])],[(0,[z6,z1,z2,z7,z1125,z5]),(0,[z6,z477,z1,z2,z7,z88]),(0,[z6,z1,z96,z4,z257,z5])],[(0,[z44,z35,z2,z180,z4,z5]),(0,[z6,z360,z1,z2,z4,z5]),(0,[z6,z1,z397,z7,z4,z5]),(0,[z6,z1,z154,z2,z7,z341]),(0,[z6,z1,z2,z216,z4,z5])],[(0,[z6,z1,z2,z7,z4,z1126]),(0,[z148,z1,z461,z7,z4,z5]),(0,[z6,z1,z2,z1127,z4,z5])],[(0,[z6,z1,z1128,z7,z4,z5]),(0,[z6,z1,z1129,z2,z4,z5]),(0,[z59,z1,z2,z7,z282,z5]),(0,[z6,z13,z2,z7,z113,z5]),(0,[z6,z13,z2,z7,z113,z308]),(0,[z6,z1,z2,z4,z875,z308])]],
   [[(0,[z6,z1,z21,z2,z4,z5]),(0,[z65,z6,z93,z2,z7,z4])],[(0,[z6,z1,z2,z7,z1130,z5]),(0,[z6,z1,z2,z1131,z4,z5]),(0,[z6,z1,z2,z7,z4,z729]),(0,[z6,z1,z2,z1132,z4,z5]),(1,[z6,z1,z2,z4,z711])],[(0,[z6,z1,z2,z236,z232,z5]),(0,[z0,z6,z1,z584,z4,z5]),(0,[z6,z1,z102,z67,z4,z5]),(0,[z6,z1,z47,z2,z4,z48])],[(0,[z6,z1,z2,z1133,z4,z5]),(0,[z6,z1,z2,z7,z4,z1134]),(0,[z6,z1,z100,z248,z4,z5])],[(0,[z6,z1,z2,z7,z4,z1135]),(0,[z6,z1,z562,z7,z4,z5]),(0,[z6,z1,z314,z2,z7,z4])],[(0,[z745,z35,z2,z7,z4,z5]),(0,[z6,z1,z1136,z7,z4,z5]),(0,[z6,z1,z1137,z7,z4,z5])],[(0,[z6,z1,z507,z7,z4,z76]),(0,[z6,z1,z2,z1138,z4,z5]),(0,[z6,z1,z2,z1139,z4,z5]),(0,[z6,z31,z101,z7,z4,z15]),(0,[z6,z31,z1,z69,z7,z4]),(0,[z6,z1,z523,z127,z4,z5])],[(0,[z6,z1,z1140,z2,z4,z5]),(0,[z6,z1,z2,z7,z161,z238]),(0,[z6,z1,z2,z1141,z4,z5])]],
   [[(0,[z6,z2,z7,z4,z5,z1142]),(0,[z6,z1,z1143,z7,z4,z5])],[(0,[z6,z1,z1144,z2,z7,z4]),(0,[z6,z1,z244,z37,z4,z5]),(0,[z12,z230,z1,z2,z7,z5]),(0,[z6,z36,z840,z7,z4,z5]),(0,[z6,z142,z1,z7,z83,z5]),(0,[z6,z142,z1,z351,z83,z5]),(0,[z6,z10,z1,z433,z26,z5]),(0,[z6,z1,z1145,z7,z4,z5])],[(0,[z6,z1,z183,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z184]),(0,[z6,z1,z2,z7,z4,z1146]),(0,[z6,z1,z1147,z2,z4,z5]),(0,[z1,z2,z7,z4,z1148,z5]),(0,[z6,z112,z1,z430,z2,z4])],[(0,[z6,z1,z7,z4,z1149,z238]),(0,[z6,z31,z166,z2,z7,z4]),(0,[z6,z1,z2,z7,z1150,z5]),(0,[z6,z1,z2,z1151,z4,z5])],[(0,[z44,z35,z2,z7,z232,z5]),(0,[z6,z1,z987,z7,z4,z5]),(0,[z6,z1,z966,z193,z7,z4]),(0,[z6,z1,z2,z7,z165,z564])],[(0,[z6,z1,z7,z4,z137,z5])],[],[(0,[z6,z1,z7,z4,z97,z422]),(0,[z6,z1,z7,z4,z1152,z5])]],
   [[(0,[z6,z1,z2,z7,z4,z1153]),(0,[z6,z1,z2,z7,z4,z1154])],[(0,[z6,z1,z2,z7,z1155,z5]),(0,[z6,z36,z395,z7,z4,z5]),(0,[z6,z1,z2,z193,z7,z4]),(0,[z6,z10,z1,z2,z561,z5])],[(0,[z6,z1,z2,z1156,z4,z5]),(0,[z6,z1,z314,z2,z1002,z4]),(0,[z14,z6,z1,z49,z7,z4]),(0,[z6,z1,z2,z1157,z4,z5])],[(0,[z6,z1,z2,z7,z4,z1158]),(0,[z6,z1,z2,z7,z4,z1159]),(0,[z499,z6,z1,z102,z4,z5]),(0,[z6,z1,z1160,z7,z4,z5]),(0,[z6,z2,z7,z4,z5,z1161]),(0,[z6,z1,z2,z11,z576,z5])],[],[(0,[z6,z1,z154,z7,z4,z27])],[(0,[z6,z1,z2,z1162,z4,z5]),(0,[z65,z6,z2,z7,z4,z88]),(0,[z6,z1,z2,z43,z4,z87]),(0,[z6,z1,z127,z4,z658,z5]),(0,[z6,z1,z2,z271,z4,z5])],[(0,[z6,z323,z1,z2,z7,z5]),(0,[z6,z1,z7,z4,z5,z1163]),(0,[z6,z1,z18,z4,z137,z5]),(0,[z6,z2,z727,z138,z4,z5]),(0,[z1164,z1,z2,z7,z4,z5]),(0,[z6,z1,z1165,z2,z7,z4]),(0,[z6,z1,z96,z217,z4,z5]),(0,[z6,z1166,z2,z7,z4,z5])]],
   [[(0,[z34,z54,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z1167]),(0,[z6,z1,z7,z1168,z4,z5]),(0,[z6,z1169,z1,z2,z7,z5]),(0,[z6,z1,z1170,z7,z4,z5]),(0,[z458,z1,z2,z7,z4,z87]),(0,[z1171,z1,z2,z7,z4,z5]),(0,[z6,z1,z47,z2,z7,z341])],[(0,[z605,z6,z323,z1,z7,z5]),(0,[z6,z1,z2,z7,z4,z77]),(0,[z0,z592,z1,z2,z4,z5]),(0,[z6,z1,z2,z7,z1172,z5]),(0,[z6,z1,z2,z464,z4,z91]),(0,[z6,z1,z7,z145,z724,z5]),(0,[z6,z1,z2,z7,z165,z438])],[(0,[z6,z1,z2,z236,z4,z5]),(0,[z6,z1,z47,z2,z4,z226])],[(0,[z6,z1,z1173,z7,z4,z5]),(0,[z45,z1,z2,z46,z4,z226]),(0,[z6,z1,z2,z4,z1174,z5]),(0,[z6,z1,z240,z7,z127,z4])],[(0,[z6,z1,z2,z1175,z4,z5]),(0,[z0,z1,z2,z3,z4,z5]),(0,[z6,z1,z2,z7,z4,z1176]),(0,[z6,z2,z7,z152,z5,z228]),(0,[z6,z1,z2,z7,z1177,z5]),(0,[z6,z840,z37,z7,z4,z5]),(0,[z6,z106,z134,z7,z175,z5]),(0,[z6,z10,z1,z158,z26,z5])],[(0,[z14,z6,z2,z7,z4,z184]),(0,[z6,z1,z2,z7,z1178,z5]),(0,[z6,z1,z1179,z7,z4,z5]),(0,[z6,z2,z7,z4,z1180,z5]),(0,[z6,z1181,z1,z2,z4,z5]),(0,[z6,z840,z2,z7,z4,z5]),(0,[z6,z1,z82,z37,z4,z5]),(0,[z6,z1,z2,z1182,z4,z5]),(0,[z6,z1,z2,z1183,z4,z5]),(0,[z6,z1,z2,z7,z161,z308]),(0,[z6,z2,z7,z4,z5,z729])],[(0,[z6,z1,z2,z7,z4,z1184]),(0,[z16,z1,z17,z7,z4,z5]),(0,[z6,z1,z1185,z7,z4,z5])],[(0,[z6,z1,z2,z1186,z4,z5]),(0,[z6,z477,z1,z2,z50,z7]),(1,[z6,z2,z727,z4,z5]),(0,[z6,z1,z1187,z7,z4,z5])]],
   [[(0,[z44,z376,z2,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z1188]),(0,[z148,z1,z7,z4,z541,z5])],[(0,[z6,z1,z7,z4,z1149,z5]),(0,[z6,z112,z1,z2,z7,z238]),(0,[z6,z690,z37,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z1189]),(0,[z6,z572,z2,z138,z4,z5]),(0,[z6,z1,z7,z4,z33,z5])],[(0,[z6,z1,z1190,z7,z4,z5]),(0,[z6,z1,z2,z1191,z4,z5]),(0,[z148,z6,z1,z244,z4,z5]),(0,[z65,z6,z7,z4,z28,z5]),(0,[z6,z1,z1192,z7,z4,z5]),(0,[z6,z1,z1193,z7,z4,z308]),(0,[z6,z1,z1193,z7,z4,z5]),(0,[z6,z1,z2,z7,z341,z161]),(0,[z6,z10,z1,z33,z26,z5]),(0,[z6,z1,z7,z1194,z4,z5])],[(0,[z335,z1,z2,z46,z4,z5]),(0,[z6,z1,z69,z7,z4,z29]),(0,[z6,z110,z2,z727,z4,z5])],[(0,[z6,z1,z93,z7,z4,z547]),(0,[z6,z1,z1195,z7,z4,z5]),(0,[z221,z376,z1,z2,z7,z4]),(0,[z1,z2,z7,z1196,z4,z5]),(0,[z6,z1,z2,z1010,z135,z4]),(0,[z6,z1,z158,z127,z4,z5]),(0,[z6,z1,z7,z4,z5,z51])],[(0,[z6,z1197,z1,z7,z4,z5]),(0,[z16,z1,z315,z7,z4,z5]),(0,[z6,z1,z1198,z2,z7,z4]),(0,[z6,z1,z132,z343,z4,z5]),(0,[z6,z1,z93,z251,z7,z4]),(0,[z6,z142,z1,z240,z7,z83]),(0,[z6,z112,z1,z2,z7,z88])],[(0,[z6,z1,z2,z7,z4,z1199]),(0,[z6,z1,z2,z4,z5,z1200]),(0,[z6,z1,z1201,z2,z7,z4]),(0,[z1202,z6,z1,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z57]),(0,[z6,z1,z2,z1203,z7,z4])],[(0,[z6,z1,z267,z2,z7,z4])]],
   [[(0,[z65,z6,z2,z7,z4,z5]),(0,[z44,z360,z35,z2,z4,z5]),(0,[z1,z2,z46,z850,z4,z5]),(0,[z6,z1,z69,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z740]),(0,[z6,z1204,z1,z7,z4,z5])],[(0,[z6,z1,z2,z7,z4,z1205]),(0,[z6,z1206,z1,z7,z4,z5]),(0,[z6,z1,z7,z4,z1207,z5]),(0,[z6,z1,z7,z4,z958,z5]),(0,[z6,z477,z1,z7,z28,z5]),(0,[z6,z1,z158,z7,z4,z5]),(1,[z6,z1,z2,z7,z808])],[(0,[z6,z1,z2,z180,z232,z5]),(0,[z6,z147,z1,z359,z2,z4]),(0,[z6,z2,z4,z432,z5,z228]),(0,[z6,z477,z1,z100,z2,z5]),(0,[z6,z1,z2,z7,z1208,z5]),(0,[z6,z1,z2,z7,z81,z5]),(0,[z1209,z6,z1,z2,z4,z5]),(0,[z6,z1,z2,z1210,z4,z5]),(0,[z6,z1,z1211,z7,z4,z5]),(0,[z6,z1,z2,z7,z783,z5])],[(0,[z6,z1,z2,z1212,z4,z5]),(0,[z6,z1,z2,z7,z1213,z5]),(0,[z6,z477,z1,z47,z2,z7]),(0,[z6,z1,z2,z7,z1214,z5])],[(0,[z92,z6,z1,z2,z7,z4]),(0,[z65,z6,z2,z4,z432,z5]),(0,[z6,z1,z2,z1215,z4,z5])],[(0,[z6,z1,z1216,z7,z4,z5]),(0,[z92,z6,z360,z1,z2,z4]),(0,[z6,z1217,z1,z2,z4,z5]),(0,[z45,z6,z1,z584,z4,z5]),(0,[z6,z1,z2,z32,z81,z5]),(0,[z6,z112,z1,z7,z51,z88])],[(0,[z6,z1,z2,z7,z161,z61]),(0,[z6,z1,z1218,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z1219]),(0,[z6,z1,z193,z7,z764,z4]),(0,[z6,z1,z2,z7,z5,z1220]),(0,[z6,z112,z1,z2,z169,z88])],[(0,[z6,z1,z2,z7,z1221,z5]),(0,[z6,z1,z2,z7,z4,z1222]),(0,[z65,z6,z248,z7,z4,z5]),(0,[z6,z1,z102,z243,z4,z5]),(0,[z6,z1,z2,z7,z4,z1223]),(0,[z6,z1,z93,z7,z4,z579])]],
   [[(0,[z6,z199,z2,z72,z4,z5]),(0,[z6,z1,z2,z4,z241,z98])],[(0,[z6,z1,z1224,z7,z4,z5]),(0,[z148,z6,z1,z82,z4,z5]),(0,[z6,z1,z2,z7,z4,z856]),(0,[z6,z1,z102,z249,z4,z5]),(0,[z6,z1,z96,z481,z4,z5]),(0,[z6,z1,z158,z39,z4,z5])],[(0,[z6,z1,z2,z7,z4,z1225]),(0,[z6,z1,z2,z4,z1084,z227]),(0,[z6,z1,z240,z2,z4,z241])],[(0,[z6,z477,z1,z93,z2,z7]),(0,[z6,z1,z2,z1226,z4,z5]),(0,[z6,z1227,z1,z2,z7,z5]),(0,[z6,z1,z2,z7,z4,z98]),(0,[z6,z1,z2,z7,z808,z88])],[(0,[z6,z360,z1,z379,z4,z5]),(0,[z6,z1,z2,z7,z1228,z5]),(0,[z6,z1,z2,z7,z1229,z5]),(0,[z221,z477,z1,z2,z7,z29]),(0,[z1,z2,z7,z4,z5,z743]),(0,[z6,z1,z2,z7,z4,z1230]),(0,[z6,z1,z2,z4,z5,z1231]),(0,[z6,z2,z7,z113,z852,z5]),(0,[z6,z1,z107,z39,z4,z5]),(0,[z6,z1,z467,z158,z7,z4])],[(0,[z6,z1,z7,z28,z152,z5]),(0,[z14,z6,z2,z7,z4,z375]),(1,[z6,z1,z933,z4,z5]),(0,[z6,z1,z1232,z7,z4,z5])],[(0,[z6,z1,z2,z7,z124,z76]),(0,[z6,z1,z584,z7,z4,z5]),(0,[z6,z1,z1233,z2,z4,z5])],[(0,[z148,z1,z7,z4,z607,z5]),(0,[z6,z1,z2,z8,z26,z5]),(0,[z45,z1,z2,z4,z511,z5]),(0,[z6,z1,z134,z7,z4,z5]),(0,[z6,z1,z2,z7,z4,z1234]),(0,[z6,z1,z931,z260,z7,z4]),(0,[z6,z112,z1,z2,z7,z308]),(0,[z6,z1,z2,z7,z4,z1235])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 8 256 bkB c

def parents : List (ℕ × List W) := expandN 0 (level0 8 rows)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem gf : allGoalFree 0 (level0 8 rows) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa0 : chunkB SA 2 ((parents.drop 0).take 1) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paend : ((parents.drop 1)).isEmpty = true := by
  decide +kernel

theorem windowsA : windowsG (chunkB SA 2) parents 0 [1] = true :=
  windowsG_cons pa0 (windowsG_nil paend)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 535) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 535).take 534) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1069).take 101) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1170)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [535, 534, 101] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 107).take 119).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 226).take 30).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [107, 119, 30] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_nil pcend)))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 8) (nb2 := 256) (by norm_num) gf windowsC windowsB windowsA

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 128, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem solve (s : ℕ) (hs : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨C, fits, size, computes⟩ := hs
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : binaryCost C.gates < C.size :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr
        ⟨g, mem, by simp [isBinary, op]⟩
    have bound := bound_from_search rows rfl (by decide) reject sample_ok C.gates C.output fits computes
    refine ⟨witness, by simp [Monotone2, witness], ?_, witness_ok⟩
    change 10 ≤ s
    omega
  · refine ⟨C, ?_, size, computes⟩
    intro g mem
    obtain ⟨op, cap⟩ := fits g mem
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hasNot ⟨g, mem, eq⟩).elim)), cap⟩

end PEqualNP.Outside.L_meta_123110

theorem PEqualNP.Outside.L_meta_123110 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3934832776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3934832776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_123110.solve