import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123195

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
  Nat.testBit (3941264040 * 2 ^ 32 + 3937053320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x4a80002026802495#64 ++ 0xfff8e1e1ff87ffff#64 : BitVec 128),
   (0x25014e8e913a924a#64 ++ 0x27ff5e9e91fa924f#64 : BitVec 128),
   (0xc60697171a5ce38c#64 ++ 0xc67f9f1f1e7ce38c#64 : BitVec 128),
   (0xb003e01bc06f0360#64 ++ 0xf85fe01fe07f03f0#64 : BitVec 128),
   (0x000bfbc00077d800#64 ++ 0x006fffe0007ffc00#64 : BitVec 128),
   (0x0013fdfdfd800000#64 ++ 0x0073ffffff800000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [10, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x000bfbc00077d800 0x006fffe0007ffc00

def z1 : W := mkw 0x0013fdfdfd800000 0x0073ffffff800000

def z2 : W := mkw 0x25014e8e913a924a 0x27ff5e9e91fa924f

def z3 : W := mkw 0x4a80002026802495 0xfff8e1e1ff87ffff

def z4 : W := mkw 0xb003e01bc06f0360 0xf85fe01fe07f03f0

def z5 : W := mkw 0xb003e01bc06f0360 0xf87fe1ffe07ffff0

def z6 : W := mkw 0xc60697171a5ce38c 0xc67f9f1f1e7ce38c

def z7 : W := mkw 0x4a80000002002495 0xff8800000007ffff

def z8 : W := mkw 0x4a93fdfdff802495 0xfffbffffff87ffff

def z9 : W := mkw 0x0002951518000000 0x00739f1f1e000000

def z10 : W := mkw 0x0003e019c0000000 0x0053e01fe0000000

def z11 : W := mkw 0xfa800002026f27f5 0xff8c0000007fffff

def z12 : W := mkw 0xb000001bc0080360 0xf858e01fe00703f0

def z13 : W := mkw 0x000968c000231800 0x0000000000000000

def z14 : W := mkw 0x000968c000231800 0x000060e000031c00

def z15 : W := mkw 0xb00be8dbc06f1b60 0xf85fe0ffe07f1ff0

def z16 : W := mkw 0x05000e841110900a 0x07a01e801180900f

def z17 : W := mkw 0xc6040202025ce38c 0xc60c0000007ce38c

def z18 : W := mkw 0x420411000a006084 0x000001000e006000

def z19 : W := mkw 0x2113fdfdfda21042 0x21f3ffffff821043

def z20 : W := mkw 0x4a80002026802495 0x07a001e01f80fc0f

def z21 : W := mkw 0x0000000000000000 0x0068e1e00007fc00

def z22 : W := mkw 0x000293000054c000 0x00071e0000780000

def z23 : W := mkw 0xb013fdfffdef0360 0xf87fffffffff03f0

def z24 : W := mkw 0x0013fdfdfd800000 0x27fbffffff82924f

def z25 : W := mkw 0x80028013004c0300 0xf85fe01fe07f03f0

def z26 : W := mkw 0x00014a8000329000 0x006f5e80007a9000

def z27 : W := mkw 0x250bffce917fda4a 0x27fffffe91fffe4f

def z28 : W := mkw 0x000293000054c000 0x006f9f00007ce000

def z29 : W := mkw 0x4a80002026802495 0xff900001ff8003ff

def z30 : W := mkw 0x001bfbf16cf7d800 0x006fffe16e7ffc00

def z31 : W := mkw 0x04014e8e91188208 0x067f5e9e91f8820c

def z32 : W := mkw 0x000a93000077d800 0x006f9f00007ffc00

def z33 : W := mkw 0x001168e8e5800000 0x000060e0e1800000

def z34 : W := mkw 0xe707df9f9b7ef3ce 0xe7ffdf9f9ffef3cf

def z35 : W := mkw 0x80028013004c0300 0xc05f801f007c0380

def z36 : W := mkw 0xb503ee9fd17f936a 0xfffffe9ff1ff93ff

def z37 : W := mkw 0x00095bc00032d800 0x006f5fe0007afc00

def z38 : W := mkw 0x0001400880000000 0x0053401e80000000

def z39 : W := mkw 0xb103e89bc16f1362 0xf9dfe09fe1ff13f3

def z40 : W := mkw 0x4200000002002084 0xc67881011e04e38c

def z41 : W := mkw 0x84069717185cc308 0x00071e1e00780000

def z42 : W := mkw 0x30016008c0230060 0x38006000e0030070

def z43 : W := mkw 0x35016e8ed13b926a 0x3fff7e9ef1fb927f

def z44 : W := mkw 0x000bfbc00010d800 0x0063ffe00000fc00

def z45 : W := mkw 0x6f800202023ab6df 0xff8c0000007fffff

def z46 : W := mkw 0x0013fdfdfd800000 0x00131e1fff800000

def z47 : W := mkw 0xb00bfbdbc07fdb60 0xf87fffffe07ffff0

def z48 : W := mkw 0xc60404171a08238c 0xc610001f1e00038c

def z49 : W := mkw 0x0003f9c000000000 0x006bffe00007fc00

def z50 : W := mkw 0x00014c8c91000000 0x27fb5e9e9182924f

def z51 : W := mkw 0xb013fddfd96f0360 0x00071e1e00780000

def z52 : W := mkw 0x00101de43d800000 0x00201fe01f800000

def z53 : W := mkw 0xb0000002006f0360 0xf80c0000007f03f0

def z54 : W := mkw 0x000bfbc00077d800 0x0007bf60007d6c00

def z55 : W := mkw 0x00115decbd800000 0x00735ffe9f800000

def z56 : W := mkw 0x9002a01140450120 0xd800a001600501b0

def z57 : W := mkw 0x00096ac000339800 0x006f7ee0007b9c00

def z58 : W := mkw 0x0000000000000000 0xc058800100040380

def z59 : W := mkw 0x0002800000440000 0x004f8000007c0000

def z60 : W := mkw 0x0000002024800000 0x0070e1e1ff800000

def z61 : W := mkw 0x000bffd51877d800 0x007fffff1e7ffc00

def z62 : W := mkw 0x80000002004c0300 0xc00c0000007c0380

def z63 : W := mkw 0x00014cacb5800000 0x0073ffffff800000

def z64 : W := mkw 0x0003dd9d99000000 0x0073df9f9f800000

def z65 : W := mkw 0xf6040202027fe3ec 0xfe0c0000007fe3fc

def z66 : W := mkw 0x00114cbdfd800000 0x00735e9fff800000

def z67 : W := mkw 0xb00bf15bc06f4b60 0xf85fe17fe07f6ff0

def z68 : W := mkw 0x6f80042eb78826df 0xfff8e1ffff87ffff

def z69 : W := mkw 0x0003e00000670000 0x004fe000007f0000

def z70 : W := mkw 0x9000000000450120 0xd8000000000501b0

def z71 : W := mkw 0x4a83e039e6802495 0xfffbe1ffff87ffff

def z72 : W := mkw 0xf607f71fda7fe3ec 0xfe7fff1ffe7fe3fc

def z73 : W := mkw 0x4f800ea43790b49f 0xfff8ffe1ff87ffff

def z74 : W := mkw 0xc60697171a5ce38c 0xfe7fff1ffe7fe3fc

def z75 : W := mkw 0x000bfbc00077d800 0x004ffe00007f0000

def z76 : W := mkw 0xb00be21bc07fdb60 0xf85fe01fe07ffff0

def z77 : W := mkw 0x04029706105cc208 0x067f9f1e107ce20c

def z78 : W := mkw 0xb000001bc0080360 0xf810001fe00003f0

def z79 : W := mkw 0x000bffcc9177d800 0x007ffffe91fffc00

def z80 : W := mkw 0x0002801100000000 0x0053801f00000000

def z81 : W := mkw 0x2501420a803a924a 0x27df401e807a924f

def z82 : W := mkw 0x0400060610188208 0x00071e1e00780000

def z83 : W := mkw 0x25014e8e913a924a 0x00071e1e00780000

def z84 : W := mkw 0x84028617105c8308 0xc67f9e1f107c838c

def z85 : W := mkw 0x000802000077d800 0x000c0000007ffc00

def z86 : W := mkw 0xfa93fdffffef27f5 0xffffffffffffffff

def z87 : W := mkw 0xb001600ac06f0360 0xf80c6000e07f03f0

def z88 : W := mkw 0x0880002024800411 0x39f0e1e1ff831c73

def z89 : W := mkw 0x0000000000000000 0x27f840809182924f

def z90 : W := mkw 0x000ab3400055c800 0x006fbf60007dec00

def z91 : W := mkw 0x00116cecf5800000 0x00737efef1800000

def z92 : W := mkw 0xc607ffd71a5ce38c 0xc67fffff1e7ce38c

def z93 : W := mkw 0xc60697171a5ce38c 0xc0079f1f0e7c6180

def z94 : W := mkw 0xc20691110a446184 0xc00081010e046180

def z95 : W := mkw 0x25080202007fda4a 0x278c0000007ffe4f

def z96 : W := mkw 0x6f814eaeb7bab6df 0xffffffffffffffff

def z97 : W := mkw 0x4a881be02690fc95 0x07a01fe01f80fc0f

def z98 : W := mkw 0x000bfbc00077d800 0x00071e0000780000

def z99 : W := mkw 0x0402971718188208 0x067f9f1f1e78820c

def z100 : W := mkw 0x460402000210e08c 0x060000000000e00c

def z101 : W := mkw 0x200bfbca807fda40 0x207ffffe807ffe40

def z102 : W := mkw 0x0413fffffd988208 0x067ffffffff8820c

def z103 : W := mkw 0x0013fde43d800000 0x0063ffe01f800000

def z104 : W := mkw 0x250bffce917fda4a 0x006ffffe007ffc00

def z105 : W := mkw 0x80029313005cc300 0xc07f9f1f007ce380

def z106 : W := mkw 0x000ab14000454800 0x0000a16000056c00

def z107 : W := mkw 0x2500040e9108024a 0x2790001e9180024f

def z108 : W := mkw 0xc60697171a5ce38c 0xc67fffff1e7fff8c

def z109 : W := mkw 0x4a80002026802495 0xffd8e001ff8703ff

def z110 : W := mkw 0x0001488881000000 0x0000408081800000

def z111 : W := mkw 0xc60697373edce38c 0xc67ffffffffce38c

def z112 : W := mkw 0xc60417061a5ce38c 0xc62c1f001e7ce38c

def z113 : W := mkw 0x0012b5757c800000 0x0073bf7f7e000000

def z114 : W := mkw 0x4a80002026802495 0xfff84081ff8293ff

def z115 : W := mkw 0x3013fdfdfda30060 0x3873ffffff830070

def z116 : W := mkw 0xf617ffffffffe3ec 0xfe7fffffffffe3fc

def z117 : W := mkw 0x2101488881221042 0x2180408081821043

def z118 : W := mkw 0xce8697373edce79d 0xffffffffffffffff

def z119 : W := mkw 0x4a8bfbe026f7fc95 0xffffffe1ffffffff

def z120 : W := mkw 0x0000000000000000 0xf858e001e00703f0

def z121 : W := mkw 0x0001400000220000 0x004f4000007a0000

def z122 : W := mkw 0x4a80002026802495 0xd800a1616e056db0

def z123 : W := mkw 0xef87dfbfbffef7df 0xffffffffffffffff

def z124 : W := mkw 0xe607d71f9a7ee3cc 0xe67fdf1f9e7ee3cc

def z125 : W := mkw 0x210bfbc88177d842 0x21efffe081fffc43

def z126 : W := mkw 0x0880002024800411 0x398060e0e1831c73

def z127 : W := mkw 0x460417041a10e08c 0x06201f001e00e00c

def z128 : W := mkw 0x4a80002026802495 0xd868e1e16e07fdb0

def z129 : W := mkw 0x0880002024800411 0x39800000e1800073

def z130 : W := mkw 0xc60c0202027ffb8c 0xc60c0000007fff8c

def z131 : W := mkw 0xc60fffd71a7ffb8c 0xc67fffff1e7fff8c

def z132 : W := mkw 0xc617ffdfdb5ce38c 0xc67f9f1f1e7ce38c

def z133 : W := mkw 0x84069717185cc308 0x00779f1f1e780000

def z134 : W := mkw 0xc204000002446184 0xc000000000046180

def z135 : W := mkw 0x67055f8e9b3af2ce 0x27ff5f9e9ffaf24f

def z136 : W := mkw 0x0002910000000000 0x00639f0000000000

def z137 : W := mkw 0x2001400a802a0240 0x205f401e807a0240

def z138 : W := mkw 0xfa83e03be6ef27f5 0xffffe1ffffffffff

def z139 : W := mkw 0x0012953dfd800000 0x00739f1fff800000

def z140 : W := mkw 0x0013fdddd9000000 0x00031e1e00000000

def z141 : W := mkw 0x0012b1716c800000 0x0000a1616e000000

def z142 : W := mkw 0x20014c8e912a0240 0x207f5e9e91fa0240

def z143 : W := mkw 0x4a93fdfdff802495 0xd873ffffff856db0

def z144 : W := mkw 0xc616973fffdce38c 0xc67f9f1ffffce38c

def z145 : W := mkw 0x25014e8e913a924a 0x006f5e9e007a9000

def z146 : W := mkw 0x80029517184c0300 0xc07f9f1f1e7c0380

def z147 : W := mkw 0xc7069f971b5cf38e 0xc7ff9f9f1ffcf38f

def z148 : W := mkw 0x0400060610188208 0x067f1e1e1078820c

def z149 : W := mkw 0x000019c000000000 0x00201fe000000000

def z150 : W := mkw 0x00000a8000109000 0x00201e8000009000

def z151 : W := mkw 0x6f814eaeb7bab6df 0xffff5e9ffffa93ff

def z152 : W := mkw 0x0000150418000000 0x00201f001e000000

def z153 : W := mkw 0x0002911108000000 0x000081010e000000

def z154 : W := mkw 0x298148a8a5a21453 0x398060e0e1831c73

def z155 : W := mkw 0x4a8ab16026c56c95 0xfff8e1e1ff87ffff

def z156 : W := mkw 0xb000001bc0080360 0x0000001e00000000

def z157 : W := mkw 0x00081bc00010d800 0x00201fe00000fc00

def z158 : W := mkw 0x84040202005cc308 0x0004000000780000

def z159 : W := mkw 0x25014e8e913a924a 0x067f1e1e1078820c

def z160 : W := mkw 0xc20400110a002184 0xc00000010e000180

def z161 : W := mkw 0x00014a8000329000 0x27ff5e8091fa924f

def z162 : W := mkw 0xb513fffffdff936a 0xffffffffffff93ff

def z163 : W := mkw 0x8000001300080300 0xc010001f00000380

def z164 : W := mkw 0x9003e019c0450120 0xd853e01fe00501b0

def z165 : W := mkw 0xe7054e8e937ef3ce 0xe7ff5e9e91fef3cf

def z166 : W := mkw 0xd606b7175a5de3ac 0xde7fbf1f7e7de3bc

def z167 : W := mkw 0x0003ec9dd1000000 0x0073fe9ff1800000

def z168 : W := mkw 0x25014e8e913a924a 0xfffffe9ff1ff93ff

def z169 : W := mkw 0x900ab15140454920 0xd800a16160056db0

def z170 : W := mkw 0x0003fdd518000000 0x0073ffff1e000000

def z171 : W := mkw 0x25096ece913b9a4a 0x27ff7efe91fb9e4f

def z172 : W := mkw 0xc614043fff88238c 0xc610001fff80038c

def z173 : W := mkw 0x460417041a10e08c 0xc6789f011e04e38c

def z174 : W := mkw 0x250bffce917fda4a 0x00071e1e00780000

def z175 : W := mkw 0xb003ec9fd16f0360 0xf87ffe9ff1ff03f0

def z176 : W := mkw 0x00014c8c91000000 0x00735e9e91800000

def z177 : W := mkw 0x0003fbc00054c000 0x006fffe0007ce000

def z178 : W := mkw 0x2013fdfffdaa0240 0x207ffffffffa0240

def z179 : W := mkw 0x040417041810c008 0x00001e0000000000

def z180 : W := mkw 0x2003e00a806f0240 0x205fe01e807f0240

def z181 : W := mkw 0x25000202003a924a 0x278c0000007a924f

def z182 : W := mkw 0x2500040e9108024a 0x0000001e00000000

def z183 : W := mkw 0xc6040202025ce38c 0xc67c81011e7ce38c

def z184 : W := mkw 0x6f814e8e933ab6df 0xffff5e9e91ffffff

def z185 : W := mkw 0x000be2000077d800 0x004fe000007ffc00

def z186 : W := mkw 0x2001400a802a0240 0xf85fe01fe07f03f0

def z187 : W := mkw 0x0013fdfdfd800000 0xf87bffffff8703f0

def z188 : W := mkw 0x0013fdfdfde70000 0x007fffffffff0000

def z189 : W := mkw 0xc60697171a5ce38c 0xc6171e1f1e78038c

def z190 : W := mkw 0x0000000000000000 0xf878e1e1e007fff0

def z191 : W := mkw 0x8013fdfffdcc0300 0xc07ffffffffc0380

def z192 : W := mkw 0x0003f9c000000000 0x0063ffe000000000

def z193 : W := mkw 0x001bfffdfdf7d800 0x007ffffffffffc00

def z194 : W := mkw 0x001968e8e5a31800 0x000060e0e1831c00

def z195 : W := mkw 0x2513fffffdba924a 0x27fffffffffa924f

def z196 : W := mkw 0xc216b1716ec46184 0xc000a1616e046180

def z197 : W := mkw 0x0000000200080200 0x005f001e00780200

def z198 : W := mkw 0x9013fdfdfdc50120 0xd873ffffff8501b0

def z199 : W := mkw 0x4200000002002084 0xc60800000004e38c

def z200 : W := mkw 0x0013fdddd9000000 0x00735e9e91800000

def z201 : W := mkw 0x2513ffdfd93a924a 0x27ff5e9e91fa924f

def z202 : W := mkw 0x05014e8c9110900a 0x07f35e9e9180900f

def z203 : W := mkw 0x000bf9c000675800 0x0000e1e000077c00

def z204 : W := mkw 0xb003e01bc06f0360 0x0007001e00780000

def z205 : W := mkw 0x4a80000002002495 0xff800000000003ff

def z206 : W := mkw 0xb503ee9fd17f936a 0xf85ffe1fe07f03f0

def z207 : W := mkw 0x9002a01140450120 0xf858e001e00703f0

def z208 : W := mkw 0x000bfbc00077d800 0x27ffffe091fffe4f

def z209 : W := mkw 0xb001400a806f0360 0xf85f401e807f03f0

def z210 : W := mkw 0x4a90043dff802495 0xff90001fff8003ff

def z211 : W := mkw 0x0880002024800411 0x3ff860e0f1839e7f

def z212 : W := mkw 0x25014e8e913a924a 0x205f5e1e807a0240

def z213 : W := mkw 0xce840202025ce79d 0xff8c0000007fffff

def z214 : W := mkw 0xff83eebff7ffb7ff 0xffffffffffffffff

def z215 : W := mkw 0x2001400a802a0240 0x0007001e00780000

def z216 : W := mkw 0xb000001bc06f0360 0xf81c001fe07f03f0

def z217 : W := mkw 0xb403e61fd07f8368 0xfe7ffe1ff07f83fc

def z218 : W := mkw 0x0000000000000000 0x0000a16000056c00

def z219 : W := mkw 0xc60406171a18a38c 0xc67f1e1f1e78838c

def z220 : W := mkw 0x0003e00000670000 0xf85fe001e07f03f0

def z221 : W := mkw 0x21014a8881329042 0x21ef5e8081fa9043

def z222 : W := mkw 0x4e8417243e90e49d 0x07a01fe01f80fc0f

def z223 : W := mkw 0x4a80002026802495 0xff88a1616e07ffff

def z224 : W := mkw 0x0000000000000000 0x007081011e000000

def z225 : W := mkw 0x0000000000000000 0x0048e00000070000

def z226 : W := mkw 0x00014a8000329000 0x006fffe0007ffc00

def z227 : W := mkw 0x25014eaeb5ba924a 0x27fffffffffa924f

def z228 : W := mkw 0xfa83e03be6ef27f5 0xf85fe17fee7f6ff0

def z229 : W := mkw 0x300968c8c0231860 0x380060e0e0031c70

def z230 : W := mkw 0xb002801bc04c0360 0xf85f801fe07c03f0

def z231 : W := mkw 0x84069717185cc308 0x067f1e1e1078820c

def z232 : W := mkw 0x050bffc41177d80a 0x07efffe011fffc0f

def z233 : W := mkw 0x25014e8e913a924a 0x07a71e9e11f8900f

def z234 : W := mkw 0x0000040c91000000 0x0010001e91800000

def z235 : W := mkw 0x000808c000001800 0x000000e000001c00

def z236 : W := mkw 0x4a80000002002495 0xfff840809187ffff

def z237 : W := mkw 0x0400060610188208 0x27ff5e9e91fa924f

def z238 : W := mkw 0x840fffd7187fdb08 0x00071e1e00780000

def z239 : W := mkw 0xb013fdfffdef0360 0x0077fffffff80000

def z240 : W := mkw 0x0003e00000000000 0x0043e00000000000

def z241 : W := mkw 0x30016008c0230060 0xf858e001e00703f0

def z242 : W := mkw 0x0000000000670000 0x000c0000007f0000

def z243 : W := mkw 0x0010043dfd800000 0x0010001fff800000

def z244 : W := mkw 0x4a80002026802495 0xf858e161ee076ff0

def z245 : W := mkw 0xb003f9dbc06f0360 0xf87fffffe07f03f0

def z246 : W := mkw 0x2100000881000042 0x2180000081800043

def z247 : W := mkw 0x0013fdfdfd800000 0x0003bf7f6e000000

def z248 : W := mkw 0xe707df9f9b7ef3ce 0xc67f9f1f1e7ce38c

def z249 : W := mkw 0x4a901de43f802495 0xfff8ffe1ff87ffff

def z250 : W := mkw 0xb013e8fbe5ef0360 0xf85fe0ffe1ff03f0

def z251 : W := mkw 0x0013fdfdfd800000 0x00231ffe1f800000

def z252 : W := mkw 0x4a80002026802495 0xff8860e0e187ffff

def z253 : W := mkw 0x000968c000231800 0x0068e1e00007fc00

def z254 : W := mkw 0x460697041a54e08c 0x066f9f001e7ce00c

def z255 : W := mkw 0x0000002024800000 0x002001e01f800000

def z256 : W := mkw 0x21014c8c91221042 0x21f35e9e91821043

def z257 : W := mkw 0xc60406171a5ce38c 0xc61c001f1e7ce38c

def z258 : W := mkw 0x2101488a812a1242 0x21df409e81fa1243

def z259 : W := mkw 0xb003e01bc0080360 0xf853e01fe00003f0

def z260 : W := mkw 0x000293000054c000 0x006fffe0007ffc00

def z261 : W := mkw 0xb013e43ffdef0360 0xf85fe01fffff03f0

def z262 : W := mkw 0x9003e01140670120 0xd84fe001607f01b0

def z263 : W := mkw 0xe717fffffffef3ce 0xe7fffffffffef3cf

def z264 : W := mkw 0xa503ce9f917e934a 0xe7ffde9f91fe93cf

def z265 : W := mkw 0xfa83e03be6ef27f5 0xffdfe01fffff03ff

def z266 : W := mkw 0x2510043ffd88024a 0x2790001fff80024f

def z267 : W := mkw 0x0000000000000000 0x0050e001e0000000

def z268 : W := mkw 0x0008000000454800 0x0000000000056c00

def z269 : W := mkw 0xb503e41fd16f036a 0xffdfe01ff1ff03ff

def z270 : W := mkw 0x6f814eaeb7bab6df 0x27ff5ffe9ffafe4f

def z271 : W := mkw 0x4200000002002084 0xfe78e101fe07e3fc

def z272 : W := mkw 0x301168e8e5a30060 0x380060e0e1830070

def z273 : W := mkw 0xf203e01bc26f23e4 0xfe7fe11ffe7fe3fc

def z274 : W := mkw 0xb003e01bc06f0360 0xd807a01f607d01b0

def z275 : W := mkw 0xe70fffdf9b7ffbce 0xe7ffffff9fffffcf

def z276 : W := mkw 0x4a92b1716e802495 0xd800a1616e056db0

def z277 : W := mkw 0xb5000202007f936a 0xff8c0000007f93ff

def z278 : W := mkw 0x000295353c800000 0x0073ffffff800000

def z279 : W := mkw 0x2500060e9118824a 0x27ff1e1e91f8824f

def z280 : W := mkw 0xca8691312ec46595 0xd800a1616e056db0

def z281 : W := mkw 0x300bfbc8c077d860 0x386fffe0e07ffc70

def z282 : W := mkw 0x00081bc00077d800 0x002c1fe0007ffc00

def z283 : W := mkw 0x0400060410108008 0x06201e001000800c

def z284 : W := mkw 0x000a9bc00054d800 0x006f9fe0007cfc00

def z285 : W := mkw 0x00000019c0000000 0x0010001fe0000000

def z286 : W := mkw 0xb003ea9bc07f9360 0xf87ffe9fe07f93f0

def z287 : W := mkw 0x0000000000000000 0x0000000000000000

def z288 : W := mkw 0xc60fffd71a7ffb8c 0xc67f9f1f1e7ce38c

def z289 : W := mkw 0xce8697373edce79d 0xffff9f1ffffce3ff

def z290 : W := mkw 0xc607f7171a7fe38c 0xc67fff1f1e7fe38c

def z291 : W := mkw 0xce8697171a5ce79d 0xffff9f1f1e7fffff

def z292 : W := mkw 0xb003e01bc06f0360 0xffffe09ff1ff93ff

def z293 : W := mkw 0x0013fdddd9000000 0x0063fffe00000000

def z294 : W := mkw 0x000bfbc00077d800 0x00271fe00078fc00

def z295 : W := mkw 0xc60697171a5ce38c 0x06271f1e1e78e00c

def z296 : W := mkw 0x0003f3000077c000 0x006fff00007fe000

def z297 : W := mkw 0x00181fe43d90d800 0x00201fe01f80fc00

def z298 : W := mkw 0x4a8295353e802495 0xfffbffffff87ffff

def z299 : W := mkw 0x0003e039e4800000 0x0073e1ffff800000

def z300 : W := mkw 0x0880002024800411 0x018000e001801c03

def z301 : W := mkw 0x0000041518000000 0x0010001f1e000000

def z302 : W := mkw 0x000ab14000454800 0x0000000000000000

def z303 : W := mkw 0x00101dfdfd800000 0x00301fffff800000

def z304 : W := mkw 0x001bfdfdfda31800 0x0073ffffff831c00

def z305 : W := mkw 0x0000002024800000 0x000060e0e1800000

def z306 : W := mkw 0xb003f51fd86f0360 0xf87fff1ffe7f03f0

def z307 : W := mkw 0x001ab1716cc54800 0x0000a1616e056c00

def z308 : W := mkw 0xc617ffffffdce38c 0xc67ffffffffce38c

def z309 : W := mkw 0x0000000000000000 0x27f8e1e09187fe4f

def z310 : W := mkw 0x000bfbc00077d800 0x006f5e80007a9000

def z311 : W := mkw 0x05000e861118920a 0x07ff1e9e11f8920f

def z312 : W := mkw 0xc60695171a4c638c 0xc610811f1e04638c

def z313 : W := mkw 0xb00bfbdbc07fdb60 0xf85ffe1fe07f03f0

def z314 : W := mkw 0xce8697373edce79d 0xc7ff9fff1ffcff8f

def z315 : W := mkw 0xce8404373e88279d 0xff90001fff8003ff

def z316 : W := mkw 0x25014e8e913a924a 0x27971e1e91f8024f

def z317 : W := mkw 0x000bf9c000231800 0x0063ffe000031c00

def z318 : W := mkw 0x900bfbd14077d920 0xd86fffe1607ffdb0

def z319 : W := mkw 0x000bfbc00077d800 0xf87fffe1e07ffff0

def z320 : W := mkw 0xc60684171a4c238c 0xc65f801f1e7c038c

def z321 : W := mkw 0xc20ffbd10a77f984 0xc06fffe10e7ffd80

def z322 : W := mkw 0x4200000002002084 0xc678e1e11e07ff8c

def z323 : W := mkw 0xb5014e8e917f936a 0xffff5e9e91ff93ff

def z324 : W := mkw 0xce84022226dce79d 0xfffce1e1ffffffff

def z325 : W := mkw 0x0000020000108000 0x006f1e0000788000

def z326 : W := mkw 0x001bffddd977d800 0x006ffffe007ffc00

def z327 : W := mkw 0x0001488000000000 0x00635e8000000000

def z328 : W := mkw 0x0002a00000450000 0x0000a00000050000

def z329 : W := mkw 0xb00bfbc2007fdb60 0xf86fffe0007ffff0

def z330 : W := mkw 0xce8404373e88279d 0xfff8e1ffff87ffff

def z331 : W := mkw 0x3000000000230060 0x3800000000030070

def z332 : W := mkw 0x250bfbc2007fda4a 0x27efffe0007ffe4f

def z333 : W := mkw 0x05000e841110900a 0x27f85e809182924f

def z334 : W := mkw 0x0013fdddd9000000 0x00739f1f1e000000

def z335 : W := mkw 0x25014e8e913a924a 0x27fffffe91fffe4f

def z336 : W := mkw 0x4a80002026802495 0xde78a1617e05efbc

def z337 : W := mkw 0x2503df9f993a924a 0x27ffdf9f9ffa924f

def z338 : W := mkw 0x25014c8e9108024a 0x27f35e9e9180024f

def z339 : W := mkw 0x4a88022026f7fc95 0xfffce1e1ffffffff

def z340 : W := mkw 0x0008000000231800 0x0000000000031c00

def z341 : W := mkw 0x4a80002026802495 0x07e8e1e01f87fc0f

def z342 : W := mkw 0x20000002002a0240 0x200c0000007a0240

def z343 : W := mkw 0x000bfbd9c077d800 0x007fffffe07ffc00

def z344 : W := mkw 0x1000200040010020 0x1800200060010030

def z345 : W := mkw 0xc6069302025ce38c 0xc66f9f00007ce38c

def z346 : W := mkw 0xc20695151a446184 0xc0739f1f1e046180

def z347 : W := mkw 0x0013e8f9e5800000 0x0053e0ffe1800000

def z348 : W := mkw 0xc60404171a08238c 0xc678811f1e04e38c

def z349 : W := mkw 0x460006061218a28c 0xc67f9f1f1e7ce38c

def z350 : W := mkw 0xca8691312ec46595 0xfff8e1e1ff87ffff

def z351 : W := mkw 0x4a93fdfdff802495 0xfff3ffffff8003ff

def z352 : W := mkw 0x4a8bfbe026f7fc95 0xd86fffe16e7ffdb0

def z353 : W := mkw 0xb0000002006f0360 0xf85ce001e07f03f0

def z354 : W := mkw 0xc60400020208238c 0xc60000000000038c

def z355 : W := mkw 0xc60ffbc2027ffb8c 0xc66fffe0007fff8c

def z356 : W := mkw 0x4f800ea43790b49f 0x07a01fe01f80fc0f

def z357 : W := mkw 0x0013fdddd9000000 0x0053fe1fe0000000

def z358 : W := mkw 0x001bfffdfd90d800 0x0073ffffff80fc00

def z359 : W := mkw 0xc607f71fda5ce38c 0xc67fff1ffe7ce38c

def z360 : W := mkw 0x000bf14000674800 0x004fe160007f6c00

def z361 : W := mkw 0x4a93fdfdff802495 0x07f3ffffff80fc0f

def z362 : W := mkw 0x00117decfd800000 0x00207fe0ff800000

def z363 : W := mkw 0x460404041a00208c 0x060000001e00000c

def z364 : W := mkw 0xb013f17becef0360 0xf85fe17fee7f03f0

def z365 : W := mkw 0x2503ee9fd13a924a 0x27fffe9ff1fa924f

def z366 : W := mkw 0x9002a013404d0320 0xd85fa01f607d03b0

def z367 : W := mkw 0xc2028013024c2384 0xc67f811f1e7ce38c

def z368 : W := mkw 0xb003e01bc06f0360 0xf817001fe07803f0

def z369 : W := mkw 0x00096ac00077d800 0x000c60e0007ffc00

def z370 : W := mkw 0xf607e21bc27fe3ec 0xfe5fe01fe07fe3fc

def z371 : W := mkw 0x0000000000000000 0x2058400080020240

def z372 : W := mkw 0x6f8bffeeb7fffedf 0xffffffffffffffff

def z373 : W := mkw 0x4a83e02026e72495 0xffffe1e1ffffffff

def z374 : W := mkw 0xa507df9f997ed34a 0x27ff5e9e91fa924f

def z375 : W := mkw 0x4a80002026802495 0xd80000016e0001b0

def z376 : W := mkw 0xc60e97171a7ffb8c 0xc67f9f1f1e7fff8c

def z377 : W := mkw 0x4a92b1716e802495 0xfff8e1e1ff87ffff

def z378 : W := mkw 0x001008e025800000 0x000000e001800000

def z379 : W := mkw 0x4a80000002002495 0xfff881011e07ffff

def z380 : W := mkw 0x000abbc00055d800 0x0020bfe00005fc00

def z381 : W := mkw 0xf707ff9fdb7ff3ee 0xffffff9ffffff3ff

def z382 : W := mkw 0x088bfbe024f7dc11 0x39efffe0e1fffc73

def z383 : W := mkw 0xb000000200080360 0xf8000000000003f0

def z384 : W := mkw 0x25014e8e913a924a 0x21875e9e81fa1043

def z385 : W := mkw 0xb503e21bc07f936a 0xffdfe01fe07f93ff

def z386 : W := mkw 0x0003f9d9c0000000 0x0073ffffe0000000

def z387 : W := mkw 0xc60e9fd71a5cfb8c 0xc67f9fff1e7cff8c

def z388 : W := mkw 0x050002000010900a 0x078000000000900f

def z389 : W := mkw 0x0000000000000000 0x067800001000820c

def z390 : W := mkw 0x0003f51dd8000000 0x0073ff1ffe000000

def z391 : W := mkw 0x0013fdfdfd800000 0x00037efee1800000

def z392 : W := mkw 0x00101dc419000000 0x00001e0000000000

def z393 : W := mkw 0x0000000000000000 0xd800a001600501b0

def z394 : W := mkw 0xf207f11bca6f63e4 0xf85fe11fee7f63f0

def z395 : W := mkw 0xf607e41fda6f23ec 0xfe5fe01ffe7f03fc

def z396 : W := mkw 0x4e8006263698a69d 0xffffffffffffffff

def z397 : W := mkw 0x0000040410000000 0x00731e1e10000000

def z398 : W := mkw 0x000be8c000671800 0x004fe0e0007f1c00

def z399 : W := mkw 0xc607df9f9b5ce38c 0xc67fdf9f9ffce38c

def z400 : W := mkw 0xb407f71fd87fc368 0xf85ffe1fe07f03f0

def z401 : W := mkw 0x25114ebffdba924a 0x27ff5e9ffffa924f

def z402 : W := mkw 0x2501440e912a024a 0x27df401e91fa024f

def z403 : W := mkw 0x211168e8e5a21042 0x218060e0e1821043

def z404 : W := mkw 0x6f80022226bab6df 0xfffce1e1ffffffff

def z405 : W := mkw 0x6f80042eb78826df 0xff90001fff8003ff

def z406 : W := mkw 0x0000000000000000 0x002001e00000fc00

def z407 : W := mkw 0x00016008c0000000 0x00006000e0000000

def z408 : W := mkw 0x00101de43d800000 0x0070ffe1ff800000

def z409 : W := mkw 0x00129df53d800000 0x00739fff1f800000

def z410 : W := mkw 0x00014e8c91329000 0x007f5e9e91fa9000

def z411 : W := mkw 0xc60697151a54e18c 0xc6209f011e04e18c

def z412 : W := mkw 0xe7040202027ef3ce 0xe78c0000007ef3cf

def z413 : W := mkw 0x00097bc00033d800 0x00207fe00003fc00

def z414 : W := mkw 0x000802000077d800 0x0004000000780000

def z415 : W := mkw 0x0000000000000000 0x0068408000029000

def z416 : W := mkw 0xb002a01bc04d0360 0xf810a01fe00503f0

def z417 : W := mkw 0x0002910000444000 0x0000810000046000

def z418 : W := mkw 0xda82a03166c525b5 0xfff8e1e1ff87ffff

def z419 : W := mkw 0xc60697171a5ce38c 0xc60f1e1e007ce38c

def z420 : W := mkw 0x25094e8e917fda4a 0x27ff5e9e91fffe4f

def z421 : W := mkw 0x001bfdfdfdc54800 0x0073ffffff856c00

def z422 : W := mkw 0x0003db800076d000 0x006fdf80007ef000

def z423 : W := mkw 0x000168c000000000 0x000060e000000000

def z424 : W := mkw 0x4a80002026802495 0xff9060e1ff831fff

def z425 : W := mkw 0x0002a01140000000 0x0000a00160000000

def z426 : W := mkw 0xb0000002006f0360 0x0004000000780000

def z427 : W := mkw 0x4a8802000277fc95 0xff8c0000007fffff

def z428 : W := mkw 0x4200002026802084 0xc678e1e1ff84e38c

def z429 : W := mkw 0xc607df971a7ef38c 0xc67fdf9f1e7ef38c

def z430 : W := mkw 0xb010043ffd880360 0xf810001fff8003f0

def z431 : W := mkw 0x0880002024800411 0xf9d8e0e1e1871ff3

def z432 : W := mkw 0x4a80002026802495 0xfff0e1e1ff8003ff

def z433 : W := mkw 0x0003e00000670000 0x0007000000780000

def z434 : W := mkw 0x251bfffffdffda4a 0x27fffffffffffe4f

def z435 : W := mkw 0x2513ffdfd93a924a 0x00071e1e00780000

def z436 : W := mkw 0x4a80002026802495 0x27f841e09f82fe4f

def z437 : W := mkw 0x001000316c800000 0x000000016e000000

def z438 : W := mkw 0x2100000000221042 0x2180000000021043

def z439 : W := mkw 0xce8697373edce79d 0xde7fbf7f7e7defbc

def z440 : W := mkw 0xb500041fd108036a 0xff90001ff18003ff

def z441 : W := mkw 0x8417fffffddcc308 0x0077fffffff80000

def z442 : W := mkw 0x00081bc00010d800 0x00001e0000000000

def z443 : W := mkw 0x9002a01140450120 0x0000000000000000

def z444 : W := mkw 0x0893fdfdfd800411 0x39f3ffffff831c73

def z445 : W := mkw 0x4a90043dff802495 0xfff8e1ffff87ffff

def z446 : W := mkw 0x4a8968e026a33c95 0xfff8e1e1ff87ffff

def z447 : W := mkw 0xb003f31bc07fc360 0xf87fff1fe07fe3f0

def z448 : W := mkw 0x000ab14000454800 0x0068e1e00007fc00

def z449 : W := mkw 0xa507df9f997ed34a 0x00071e1e00780000

def z450 : W := mkw 0x00094a800077d800 0x006f5e80007ffc00

def z451 : W := mkw 0x46141fe43f90e08c 0x06201fe01f80e00c

def z452 : W := mkw 0x2503ee8e917f924a 0x27fffe9e91ff924f

def z453 : W := mkw 0x25116eeef5ba924a 0x27ff7efef1fa924f

def z454 : W := mkw 0x000002000054c000 0x000c0000007ce000

def z455 : W := mkw 0x84069717185cc308 0xc05f9e1f007c0380

def z456 : W := mkw 0xca82803326cc2795 0xffffe1ffffffffff

def z457 : W := mkw 0x0003e019c0670000 0x005fe01fe07f0000

def z458 : W := mkw 0x0013fdfdfd800000 0x007bffffff87fc00

def z459 : W := mkw 0xc6068213025ce38c 0xc65f801f007ce38c

def z460 : W := mkw 0x8003e01bc04c0300 0xc05fe01fe07c0380

def z461 : W := mkw 0xb003e019c0670160 0xf800e001e00701f0

def z462 : W := mkw 0x4200000002002084 0xe7f8c1819f86f3cf

def z463 : W := mkw 0xc60417171a18e38c 0xc6301f1f1e00e38c

def z464 : W := mkw 0x4a80000002002495 0xd800000000056db0

def z465 : W := mkw 0x0400020200188208 0x060c00000078820c

def z466 : W := mkw 0xb0028013006f0360 0xf85f801f007f03f0

def z467 : W := mkw 0xb00bfbdbc07fdb60 0x006ffffe007ffc00

def z468 : W := mkw 0x4a80002026802495 0xff980001ff87ffff

def z469 : W := mkw 0xb003e01bc06f0360 0x0057e01fe0780000

def z470 : W := mkw 0x25000e86113a924a 0x27ac1e8011fa924f

def z471 : W := mkw 0xb003e01bc06f0360 0x3807601ee07b0070

def z472 : W := mkw 0x840fffd7187fdb08 0x006ffffe007ffc00

def z473 : W := mkw 0x2513fdfffd88024a 0x27f3ffffff80024f

def z474 : W := mkw 0x04014e86103a9208 0x067f5e9e107a920c

def z475 : W := mkw 0xfa8bfbfbe6fffff5 0xffffffffffffffff

def z476 : W := mkw 0x0000002024800000 0x0000a1616e000000

def z477 : W := mkw 0x001168c8c1000000 0x0000000000000000

def z478 : W := mkw 0xb503ee9fd17f936a 0x00071e1e00780000

def z479 : W := mkw 0x4a80002026802495 0xfff88101ff84e3ff

def z480 : W := mkw 0x3003e008c0670060 0x384fe000e07f0070

def z481 : W := mkw 0x001bfffdfdf7d800 0x0077fffffff80000

def z482 : W := mkw 0x4a82932026d4e495 0xffffffe1ffffffff

def z483 : W := mkw 0x4a901de43f802495 0x07a01fe01f80fc0f

def z484 : W := mkw 0x0000000000000000 0xfff8e081f18793ff

def z485 : W := mkw 0x0000000000000000 0x000060e000031c00

def z486 : W := mkw 0xc60697171a5ce38c 0xe7ffdf9f9ffef3cf

def z487 : W := mkw 0x2513fffffdba924a 0x0077fffffff80000

def z488 : W := mkw 0x0000000000000000 0xf8080000000703f0

def z489 : W := mkw 0x420295151a002084 0xc67b9f1f1e04e38c

def z490 : W := mkw 0x4e8417243e90e49d 0xfff8ffe1ff87ffff

def z491 : W := mkw 0xb001601bc02b0360 0xf810601fe00303f0

def z492 : W := mkw 0x001168e8e5800000 0x0070e1e1ff800000

def z493 : W := mkw 0x0003fdcc91000000 0x0073fffe91800000

def z494 : W := mkw 0xc60eb7571a5deb8c 0xc67fbf7f1e7def8c

def z495 : W := mkw 0x4a80002026802495 0xffa801e01f87ffff

def z496 : W := mkw 0x47041f841b10f08e 0x07a01f801f80f00f

def z497 : W := mkw 0x000bfbe024f7d800 0x007fffe1fffffc00

def z498 : W := mkw 0x25014a82003a924a 0x27ef5e80007a924f

def z499 : W := mkw 0x0400040610080208 0x0610001e1000020c

def z500 : W := mkw 0xb013fddfd96f0360 0xf85ffe1fe07f03f0

def z501 : W := mkw 0x000bfbc00077d800 0x0067ffe000780000

def z502 : W := mkw 0x0003f9c000670000 0x006fffe0007f0000

def z503 : W := mkw 0x0003ea8000779000 0x006ffe80007f9000

def z504 : W := mkw 0x0000000000000000 0x000800000007fc00

def z505 : W := mkw 0xb001401bc02a0360 0xf85f401fe07a03f0

def z506 : W := mkw 0xb503ee9fd17f936a 0x27ff5e9e91fa924f

def z507 : W := mkw 0x0100088001001002 0x0180008001801003

def z508 : W := mkw 0x8417ffdfd95cc308 0x00071e1e00780000

def z509 : W := mkw 0x0880002024800411 0x1800206060010c30

def z510 : W := mkw 0xda82a03166c525b5 0xd800a1616e056db0

def z511 : W := mkw 0x2503df8e917ed24a 0x27ffdf9e91fef24f

def z512 : W := mkw 0x460fffc41a77f88c 0x066fffe01e7ffc0c

def z513 : W := mkw 0x250000020008024a 0x278000000000024f

def z514 : W := mkw 0xc60695171a08238c 0xc6739f1f1e00038c

def z515 : W := mkw 0xfe87f73ffeffe7fd 0xffffffffffffffff

def z516 : W := mkw 0x4a80002026802495 0xc7f881e11f84ff8f

def z517 : W := mkw 0x0013fffdfdb29000 0x007ffffffffa9000

def z518 : W := mkw 0x0000000000000000 0x278800000002924f

def z519 : W := mkw 0xb003e01bc06f0360 0xf80f001e007f03f0

def z520 : W := mkw 0xb003e01bc06f0360 0x205f401e807a0240

def z521 : W := mkw 0x000bfbc00077d800 0x006f9f00007ce000

def z522 : W := mkw 0xb003e01bc06f0360 0xc05f801f007c0380

def z523 : W := mkw 0x0001600000230000 0x0000600000030000

def z524 : W := mkw 0x0003e019c0000000 0xf85be01fe00703f0

def z525 : W := mkw 0x25000606103a924a 0x27ff1e1e107a924f

def z526 : W := mkw 0x0000000000000000 0xf8100001e00003f0

def z527 : W := mkw 0x0002951518000000 0x00031e1e00000000

def z528 : W := mkw 0x2500040e9108024a 0x27f8409e9182924f

def z529 : W := mkw 0x000bf9c000454800 0x0063ffe000056c00

def z530 : W := mkw 0x4200000002002084 0xc61000011e00038c

def z531 : W := mkw 0x20014a8a803a9240 0x207f5e9e807a9240

def z532 : W := mkw 0xe706971f9b5ce3ce 0xe7ff9f1f9ffce3cf

def z533 : W := mkw 0xc616b7777edce38c 0xc67fbf7f7e7ce38c

def z534 : W := mkw 0x31016888c1231062 0x39806080e1831073

def z535 : W := mkw 0xc20691130a4c6384 0xc05f811f0e7c6380

def z536 : W := mkw 0x460417061a18e28c 0x067f1f1e1e78e20c

def z537 : W := mkw 0x040bffc6107fda08 0x067ffffe107ffe0c

def z538 : W := mkw 0x000802000077d800 0x006ce1e0007ffc00

def z539 : W := mkw 0x4a80000002002495 0x078000000000fc0f

def z540 : W := mkw 0x000bfbc00077d800 0x00077ee0007b1c00

def z541 : W := mkw 0x7a816028e6a324f5 0xfff8e1e1ff87ffff

def z542 : W := mkw 0x00014a8000329000 0x00071e0000780000

def z543 : W := mkw 0x0010043dfd800000 0x0070e1ffff800000

def z544 : W := mkw 0x4a80002026802495 0x078000001f80000f

def z545 : W := mkw 0x4a8bfbc00277fc95 0xffefffe0007fffff

def z546 : W := mkw 0xe704041f9b0823ce 0xe790001f9f8003cf

def z547 : W := mkw 0x001bffddd977d800 0x00071e1e00780000

def z548 : W := mkw 0x2000000a80080240 0x2010001e80000240

def z549 : W := mkw 0x0000002024800000 0x27f8e1e1ff82924f

def z550 : W := mkw 0x25014e8e913a924a 0x00775e9e91f80000

def z551 : W := mkw 0x460697151a10e08c 0x06739f1f1e00e00c

def z552 : W := mkw 0xb01bfffffdffdb60 0xf87ffffffffffff0

def z553 : W := mkw 0xe70697171a7ef3ce 0xe7ff9f1f1e7ef3cf

def z554 : W := mkw 0x0003e00000670000 0x006fe1e0007ffc00

def z555 : W := mkw 0x2003e01bc02a0240 0x205fe01fe07a0240

def z556 : W := mkw 0x001bffe43df7d800 0x006fffe01ffffc00

def z557 : W := mkw 0x0000002024800000 0x00100001ff800000

def z558 : W := mkw 0x088968e024a31c11 0x398060e0e1831c73

def z559 : W := mkw 0xc20691110a446184 0xc67881011e04e38c

def z560 : W := mkw 0x0013f9f9ed800000 0x0000e1e1ef800000

def z561 : W := mkw 0x4a83f9e026802495 0xfffbffe1ff87ffff

def z562 : W := mkw 0x000bfbc00077d800 0x000f1e00007ffc00

def z563 : W := mkw 0xb50bffdfd17fdb6a 0xfffffffff1ffffff

def z564 : W := mkw 0xb00bfbdbc07fdb60 0x00071e1e00780000

def z565 : W := mkw 0xfa83e01bc26f27f5 0xffdfe01fe07fffff

def z566 : W := mkw 0xfa80003be68827f5 0xff90001fff8003ff

def z567 : W := mkw 0xc6169ff73fdce38c 0xc67f9fff1ffce38c

def z568 : W := mkw 0x2001400880220040 0x2000400080020040

def z569 : W := mkw 0x4a8bfbe026f7fc95 0x07efffe01ffffc0f

def z570 : W := mkw 0x2101488881221042 0x27f840809182924f

def z571 : W := mkw 0x0008204000010800 0x0000206000010c00

def z572 : W := mkw 0xf60fffdfda7ffbec 0xfe7ffffffe7ffffc

def z573 : W := mkw 0x420293000254e084 0xc67f9f011e7ce38c

def z574 : W := mkw 0x089168e8e5800411 0x398060e0e1831c73

def z575 : W := mkw 0x0880000000000411 0x3980000000031c73

def z576 : W := mkw 0x0000000000000000 0x0060e1e000000000

def z577 : W := mkw 0x000297151854c000 0x007f9f1f1e7ce000

def z578 : W := mkw 0x25014a8a813a924a 0x278c408081fa924f

def z579 : W := mkw 0xfa80003be68827f5 0xfff8e1ffff87ffff

def z580 : W := mkw 0x4a80002026802495 0x07f0e1e1ff80fc0f

def z581 : W := mkw 0x05081fc41110d80a 0x07a01fe01180fc0f

def z582 : W := mkw 0x84069717185cc308 0x006f9f1e007ce000

def z583 : W := mkw 0x250bffce917fda4a 0x27ff5e9e91fa924f

def z584 : W := mkw 0x30000008c0000060 0x38000000e0000070

def z585 : W := mkw 0xc60693130a5ce38c 0xc60c81010e7ce38c

def z586 : W := mkw 0x0010206064800000 0x0000206060000000

def z587 : W := mkw 0x000013000010c000 0x00201f000000e000

def z588 : W := mkw 0x25000202003a924a 0x27fc408091fa924f

def z589 : W := mkw 0x4a80000002002495 0xffd8e001e007ffff

def z590 : W := mkw 0x0013f179ec800000 0x0053e17fee000000

def z591 : W := mkw 0x00000c8411000000 0x00201e8011800000

def z592 : W := mkw 0xf607f71fda7fe3ec 0xc67f9f1f1e7ce38c

def z593 : W := mkw 0xfa80002226ef27f5 0xfffce1e1ffffffff

def z594 : W := mkw 0xf60697171a7fe3ec 0xfe7f9f1f1e7fe3fc

def z595 : W := mkw 0x00116cfdfd800000 0x001060ffff800000

def z596 : W := mkw 0x3003e019c0230060 0x3853e01fe0030070

def z597 : W := mkw 0x0000000000000000 0x006881000004e000

def z598 : W := mkw 0xb003e01bc06f0360 0x004fe01e007f0000

def z599 : W := mkw 0x001bfbe8e5f7d800 0x006fffe0e1fffc00

def z600 : W := mkw 0x8002801100440100 0xc000800100040180

def z601 : W := mkw 0x0003f9c000000000 0x00031e0000000000

def z602 : W := mkw 0x9000001140000120 0xd8000001600001b0

def z603 : W := mkw 0x8003e013006f0300 0xc05fe01f007f0380

def z604 : W := mkw 0x05014e841132900a 0x07ef5e8011fa900f

def z605 : W := mkw 0x25014e8e913a924a 0x278f1e1e007a924f

def z606 : W := mkw 0x80028013004c0300 0x0007001e00780000

def z607 : W := mkw 0x0013fffdfdd4c000 0x007ffffffffce000

def z608 : W := mkw 0x4a80000002002495 0xffe8e1e00007ffff

def z609 : W := mkw 0x25095fce913ada4a 0x27ff5ffe91fafe4f

def z610 : W := mkw 0x05000e841110900a 0x00001e0000000000

def z611 : W := mkw 0x0000000000000000 0x38006000e0030070

def z612 : W := mkw 0x8404041718080308 0x0000001e00000000

def z613 : W := mkw 0x0000020000329000 0x000c0000007a9000

def z614 : W := mkw 0xc20693110a54e184 0xc06f9f010e7ce180

def z615 : W := mkw 0x001011602c800000 0x000001600e000000

def z616 : W := mkw 0xc6040606125ce38c 0xc67f1e1e107ce38c

def z617 : W := mkw 0x0001488000221000 0x0000408000021000

def z618 : W := mkw 0x4a814cacb7802495 0xfffbffffff87ffff

def z619 : W := mkw 0x05101fe43d90900a 0x07a01fe01f80900f

def z620 : W := mkw 0x3001600ac02b0260 0x385f601ee07b0270

def z621 : W := mkw 0xb883e03be4ef0771 0xf9dfe0ffe1ff1ff3

def z622 : W := mkw 0x0000000000000000 0x279000009180024f

def z623 : W := mkw 0x2d814eaeb5ba965b 0x3fff7efef1fb9e7f

def z624 : W := mkw 0x460c1fc41a10f88c 0x06201fe01e00fc0c

def z625 : W := mkw 0x6b8148a8a7a234d7 0xfff8e1e1ff87ffff

def z626 : W := mkw 0x800bfbd3007fdb00 0xc07fffff007fff80

def z627 : W := mkw 0x0012b57dfd800000 0x0010a17fff800000

def z628 : W := mkw 0x050004041100000a 0x078000001180000f

def z629 : W := mkw 0x30016008c0230060 0x0000000000000000

def z630 : W := mkw 0x4a80002026802495 0x000001600e006c00

def z631 : W := mkw 0xb003e002006f0360 0xf84fe000007f03f0

def z632 : W := mkw 0x4a80002026802495 0xdfa0a1e17f85fdbf

def z633 : W := mkw 0x210968c881231842 0x218060e081831c43

def z634 : W := mkw 0x0013f9f16c800000 0x0063ffe16e000000

def z635 : W := mkw 0x4213fdfdff802084 0xc67bffffff84e38c

def z636 : W := mkw 0x0003f9e024800000 0x0073ffe1ff800000

def z637 : W := mkw 0xb002a013406f0360 0xf80ca001607f03f0

def z638 : W := mkw 0xb407f71fd87fc368 0x00071e1e00780000

def z639 : W := mkw 0x00100028e5800000 0x00000000e1800000

def z640 : W := mkw 0x0000000000000000 0x2180408081821043

def z641 : W := mkw 0x000802000010d800 0x000000000000fc00

def z642 : W := mkw 0x0008114000004800 0x0000016000006c00

def z643 : W := mkw 0x2503ffce913a924a 0x27fffffe91fa924f

def z644 : W := mkw 0x00014c8c91000000 0x00031e1e00000000

def z645 : W := mkw 0xb0080202007fdb60 0xf80c0000007ffff0

def z646 : W := mkw 0x000ab3400077d800 0x000ca160007ffc00

def z647 : W := mkw 0x0012b15148000000 0x0000000000000000

def z648 : W := mkw 0x9012b1716cc50120 0xd800a1616e0501b0

def z649 : W := mkw 0xd206b1114a4561a4 0xd800a1016e0561b0

def z650 : W := mkw 0xce8ffff73effff9d 0xffffffffffffffff

def z651 : W := mkw 0xc20eb1510a456984 0xc000a1610e056d80

def z652 : W := mkw 0x4a80002026802495 0xd870e1e1ff856db0

def z653 : W := mkw 0x2401460e903a8248 0x267f5e1e907a824c

def z654 : W := mkw 0xf606971fda5ce3ec 0xfe7f9f1ffe7ce3fc

def z655 : W := mkw 0x4a9bfffdfff7fc95 0xffffffffffffffff

def z656 : W := mkw 0x25000e8e9118924a 0x27b01e9e9180924f

def z657 : W := mkw 0x0000000000000000 0x07a000801180900f

def z658 : W := mkw 0x4200000002002084 0xc00081010e046180

def z659 : W := mkw 0xe7054e9f9b3ab3ce 0xe7ff5e9f9ffa93cf

def z660 : W := mkw 0x4200000002002084 0x062001001e00e00c

def z661 : W := mkw 0x0013e43dfd800000 0x0053e01fff800000

def z662 : W := mkw 0x0000002024800000 0xf878e1e1ff8703f0

def z663 : W := mkw 0x0012b1716c800000 0x0070e1e1ff800000

def z664 : W := mkw 0x420bfbc00277f884 0xc67fffe11e7fff8c

def z665 : W := mkw 0x0000000000000000 0x0070408091800000

def z666 : W := mkw 0xb003e03be4ef0360 0xf87fe1ffffff03f0

def z667 : W := mkw 0xf604041fda0823ec 0xfe10001ffe0003fc

def z668 : W := mkw 0x0513fffdfd90900a 0x07f3ffffff80900f

def z669 : W := mkw 0x38816028e4a30471 0x398060e0e1831c73

def z670 : W := mkw 0x67014e8e933ab2ce 0xe7ffdf9f9ffef3cf

def z671 : W := mkw 0x0012bdf57d800000 0x0020bfe17f800000

def z672 : W := mkw 0xa003c01b806e0340 0xe05fc01f807e03c0

def z673 : W := mkw 0x25014e8c9132904a 0x27a05e809182904f

def z674 : W := mkw 0xce97ffffffdce79d 0xffffffffffffffff

def z675 : W := mkw 0x25115feebdba924a 0x27ff5ffe9ffa924f

def z676 : W := mkw 0x0010041dd9000000 0x0000001e00000000

def z677 : W := mkw 0xc217fdfdffc46184 0xc073ffffff846180

def z678 : W := mkw 0x0000002024800000 0x0078e1e1ff87fc00

def z679 : W := mkw 0x4a881be02690fc95 0xfff8ffe1ff87ffff

def z680 : W := mkw 0xb013fdfffd880360 0xf873ffffff8003f0

def z681 : W := mkw 0xb5014e9fd13a936a 0xffff5e9ff1fa93ff

def z682 : W := mkw 0xc617fdffff88238c 0xc673ffffff80038c

def z683 : W := mkw 0x4a9168e8e7802495 0xfff8e1e1ff87ffff

def z684 : W := mkw 0xc61ffffffffffb8c 0xc67fffffffffff8c

def z685 : W := mkw 0x2101488881221042 0x0000000000000000

def z686 : W := mkw 0x001004243d800000 0x000000001f800000

def z687 : W := mkw 0x4a8ab16026c56c95 0xd800a1616e056db0

def z688 : W := mkw 0x8006911108444100 0x0000000000000000

def z689 : W := mkw 0x0002b14000000000 0x0000a16000000000

def z690 : W := mkw 0x2001400a802a0240 0x27ff409e91fa924f

def z691 : W := mkw 0x0013f9e8e5800000 0x0063ffe0e1800000

def z692 : W := mkw 0x0003fbc000329000 0x006fffe0007a9000

def z693 : W := mkw 0x0880002024800411 0x39e8e1e0e187fc73

def z694 : W := mkw 0x4a80002026802495 0xf980e1e1ef877df3

def z695 : W := mkw 0x0003e019c0000000 0x0003001e00000000

def z696 : W := mkw 0x4a80002026802495 0x3fa061e0ff83fc7f

def z697 : W := mkw 0x4617fffdff90e08c 0x0673ffffff80e00c

def z698 : W := mkw 0x2500060e913a924a 0x279c001e91fa924f

def z699 : W := mkw 0x6f93ffffffbab6df 0xffffffffffffffff

def z700 : W := mkw 0x25000202003a924a 0x0004000000780000

def z701 : W := mkw 0x4a80002026802495 0xff90a161ff856fff

def z702 : W := mkw 0x25014c8e912a124a 0x2790409e9182124f

def z703 : W := mkw 0x4a814aa026b2b495 0xffffffe1ffffffff

def z704 : W := mkw 0x4a80002026802495 0xffb001e1ff80ffff

def z705 : W := mkw 0x6a81402aa6aa26d5 0xffffe1ffffffffff

def z706 : W := mkw 0x00081bc00010d800 0x0068ffe00007fc00

def z707 : W := mkw 0x0018063dfdf7d800 0x001c001ffffffc00

def z708 : W := mkw 0x001295357c800000 0x00739f1f7e000000

def z709 : W := mkw 0xc60406171a18a38c 0xc67f9f1f1e7ce38c

def z710 : W := mkw 0xb003e01bc06f0360 0xf80fa01f607f03f0

def z711 : W := mkw 0x6f814eaeb7bab6df 0xd807bf7f6e7d6db0

def z712 : W := mkw 0x0012b57dfd800000 0x0073bf7fff800000

def z713 : W := mkw 0xc20693130a5ce384 0xc07f9f1f0e7ce380

def z714 : W := mkw 0xb000001bc02a0360 0xf81c001fe07a03f0

def z715 : W := mkw 0xc60686171a5ca38c 0xc67f9e1f1e7c838c

def z716 : W := mkw 0xd60eb7575a5debac 0xde7fbf7f7e7defbc

def z717 : W := mkw 0x8013fdfdfdc40100 0xc073ffffff840180

def z718 : W := mkw 0x25014e8e913a924a 0x27ff5e9e91fffe4f

def z719 : W := mkw 0x2003e00a806f0240 0xf85fe01fe07f03f0

def z720 : W := mkw 0x0002951518440000 0x007f9f1f1e7c0000

def z721 : W := mkw 0x000abbc00077d800 0x002cbfe0007ffc00

def z722 : W := mkw 0x00097bc00033d800 0x006f7fe0007bfc00

def z723 : W := mkw 0x0400061718188208 0x067f1e1f1e78820c

def z724 : W := mkw 0x0002951518000000 0x00131e1f1e000000

def z725 : W := mkw 0x0c80062634988619 0x3fff7efef1fb9e7f

def z726 : W := mkw 0xb0081bdbc018db60 0xf8301fffe000fff0

def z727 : W := mkw 0xce8697171a5ce79d 0xffffdf9f9fffffff

def z728 : W := mkw 0x3013fdfdfda30060 0xf87bffffff8703f0

def z729 : W := mkw 0xb003e01bc06f0360 0xf87fe1ffe07f03f0

def z730 : W := mkw 0x00101dfdfd800000 0x00201ffe1f800000

def z731 : W := mkw 0xb003e01bc06f0360 0xf85fe01fe07ffff0

def z732 : W := mkw 0x4f881fe43790fc9f 0x07a01fe01f80fc0f

def z733 : W := mkw 0xc6040202025ce38c 0xc60400000078038c

def z734 : W := mkw 0xc60697171a5ce38c 0xc7ff9f9f1ffcf38f

def z735 : W := mkw 0x0003f3000077c000 0x006fffe0007ffc00

def z736 : W := mkw 0x250ab54e914d4a4a 0x2790a17e91856e4f

def z737 : W := mkw 0x35096eced13b9a6a 0x3fff7efef1fb9e7f

def z738 : W := mkw 0x0013fdfdfdc40000 0x007ffffffffc0000

def z739 : W := mkw 0x4a814aa026b2b495 0xffff5e81fffa93ff

def z740 : W := mkw 0x001bfdfdfd810800 0x0073ffffff810c00

def z741 : W := mkw 0x0013fdddd9000000 0x00231f1e1e000000

def z742 : W := mkw 0x4a93fddddb002495 0xff8b1e1e0007ffff

def z743 : W := mkw 0xb001401bc06f0360 0xf85f401fe07f03f0

def z744 : W := mkw 0xce8c0202027fff9d 0xff8c0000007fffff

def z745 : W := mkw 0xb0101de63def0360 0xf82c1fe01fff03f0

def z746 : W := mkw 0xef840202027ef7df 0xff8c0000007fffff

def z747 : W := mkw 0x25014e8e913a924a 0x3fff7e9ef1fb927f

def z748 : W := mkw 0x460006061218a28c 0x067f1f1e1e78e20c

def z749 : W := mkw 0x210bfbc88177d842 0x27ffffe091fffe4f

def z750 : W := mkw 0x25000e8e9118924a 0x27ff1e9e91f8924f

def z751 : W := mkw 0x84069717185cc308 0x00079f1f0e780000

def z752 : W := mkw 0x0003fddd99000000 0x0073ffff9f800000

def z753 : W := mkw 0x0002b55518000000 0x0073bf7f1e000000

def z754 : W := mkw 0x25014e8e913a924a 0x27ff7efe91fb9e4f

def z755 : W := mkw 0xb003e01bc06f0360 0xf85f801fe07c03f0

def z756 : W := mkw 0x000bfbc00077d800 0xffffffe1f1ffffff

def z757 : W := mkw 0xc60697171a18a38c 0xc67f9f1f1e78838c

def z758 : W := mkw 0xc60e97171a5cfb8c 0xc67f9f1f1e7cff8c

def z759 : W := mkw 0xc606b7175a5ce38c 0xc67fbf1f7e7ce38c

def z760 : W := mkw 0xb103e01bc06f1362 0xf9dfe01fe07f13f3

def z761 : W := mkw 0x2113fdfdfda21042 0x27fbffffff82924f

def z762 : W := mkw 0x9003e013406f0320 0xd85fe01f607f03b0

def z763 : W := mkw 0xb003e01bc06f0360 0xf817601fe07b03f0

def z764 : W := mkw 0x00081bc00054d800 0x002c1fe0007cfc00

def z765 : W := mkw 0x4e941fe43f90e49d 0x07a01fe01f80fc0f

def z766 : W := mkw 0x25014e8e913a924a 0x27f75e9e91f8024f

def z767 : W := mkw 0xc6156aeae7dce38c 0xc60c60e0e1fce38c

def z768 : W := mkw 0xc60697171a5ce38c 0xc67fff1ffe7ce38c

def z769 : W := mkw 0x2512b3736cba924a 0x278ca1616e7a924f

def z770 : W := mkw 0xc606b7571a5ce38c 0xc67fbf7f1e7ce38c

def z771 : W := mkw 0xb002801bc06f0360 0xf85f801fe07f03f0

def z772 : W := mkw 0x0000041518000000 0x00731e1f1e000000

def z773 : W := mkw 0xce8697171a5ce79d 0xffff9f1f1e7ce3ff

def z774 : W := mkw 0x4a8bfbe026f7fc95 0xff971e01fff803ff

def z775 : W := mkw 0xe70697171a5ce3ce 0xe7ff9f1f1e7ce3cf

def z776 : W := mkw 0x00101decbd800000 0x00301ffe9f800000

def z777 : W := mkw 0xc60c0202025cfb8c 0xc60c0000007cff8c

def z778 : W := mkw 0xe7054a8a837ef3ce 0xe78c408081fef3cf

def z779 : W := mkw 0x460406061a18a28c 0x067f1e1e1e78820c

def z780 : W := mkw 0x0000150418000000 0x00731f1e1e000000

def z781 : W := mkw 0x0013fdfdfda20000 0x007ffffffffa0000

def z782 : W := mkw 0x0002951dd8000000 0x00739f1ffe000000

def z783 : W := mkw 0xc60d6cd71a2b3b8c 0xc61060ff1e031f8c

def z784 : W := mkw 0xc60697171a5ce38c 0xc67fffff1e7ce38c

def z785 : W := mkw 0x46029706125ce28c 0xc67f9f1f1e7ce38c

def z786 : W := mkw 0x9502ae955155912a 0xdfa0be81718591bf

def z787 : W := mkw 0xda86b1316ec565b5 0xd800a1616e056db0

def z788 : W := mkw 0xf605620ac27fe3ec 0xfe0c6000e07fe3fc

def z789 : W := mkw 0x0013fdfdfde70000 0xf87fffffffff03f0

def z790 : W := mkw 0x25014e8e913a924a 0xfffffffff1ffffff

def z791 : W := mkw 0x2103dd9d99221042 0x21f3df9f9f821043

def z792 : W := mkw 0x0002951d99000000 0x00739f1f9f800000

def z793 : W := mkw 0xc6040202027fe38c 0xc60c0000007fe38c

def z794 : W := mkw 0x000bfbc00077d800 0x386fffe0e07ffc70

def z795 : W := mkw 0xb00be8dbc06f1b60 0xf85fe01fe07f03f0

def z796 : W := mkw 0xc6040606125ce38c 0xc67f9f1f1e7ce38c

def z797 : W := mkw 0xb003e01bc02a0360 0xf85fe01fe07a03f0

def z798 : W := mkw 0xc60c0202027ffb8c 0xc60c0000007ce38c

def z799 : W := mkw 0xc60697171a5ce38c 0xe67fdf1f9e7ee3cc

def z800 : W := mkw 0xe7040202027ef3ce 0xc60c0000007ce38c

def z801 : W := mkw 0xd6040202025de3ac 0xde0c0000007de3bc

def z802 : W := mkw 0xc60697171a5ce38c 0x066f9f1e1e7ce00c

def z803 : W := mkw 0xc70697171a5cf38e 0xc7ff9f1f1e7cf38f

def z804 : W := mkw 0x0013fdfdfd800000 0x0023bfff7f800000

def z805 : W := mkw 0xf60697171a5ce3ec 0xfe7f9f1f1e7ce3fc

def z806 : W := mkw 0x0013fdfdfdc50000 0x0073ffffff850000

def z807 : W := mkw 0xb001600ac06f0360 0xf85f601ee07f03f0

def z808 : W := mkw 0xb003f15bc06f0360 0xf85fe17fe07f03f0

def z809 : W := mkw 0x25014e8e913a924a 0x278f5e9e81fa924f

def z810 : W := mkw 0x7605770cda33e0ec 0x3e207f00fe03e07c

def z811 : W := mkw 0x211148e8a5a21042 0x218040e081821043

def z812 : W := mkw 0xb003f11bc06f0360 0xf87fff1fe07f03f0

def z813 : W := mkw 0xb103e89bc16f1362 0xf85fe01fe07f03f0

def z814 : W := mkw 0xf7040202027ff3ee 0xff8c0000007ff3ff

def z815 : W := mkw 0x00101df53d800000 0x00301fff1f800000

def z816 : W := mkw 0xd606b7175a5de3ac 0xfe7fff1ffe7fe3fc

def z817 : W := mkw 0x000bfbc00077d800 0x002f1fe0007ffc00

def z818 : W := mkw 0xc7040202025cf38e 0xc78c0000007cf38f

def z819 : W := mkw 0xf6040202025ce3ec 0xfe0c0000007ce3fc

def z820 : W := mkw 0x35016e8ed13b926a 0xfffffe9ff1ff93ff

def z821 : W := mkw 0xb003e01bc06f0360 0xfe7fe01ff07f83fc

def z822 : W := mkw 0x00095bc00032d800 0x00271fe00078fc00

def z823 : W := mkw 0x2501460e913a824a 0x27ff5e1e91fa824f

def z824 : W := mkw 0xc6040202025ce38c 0xe7fc408091fef3cf

def z825 : W := mkw 0x0003ea8000779000 0x006fffe0007ffc00

def z826 : W := mkw 0x9013fdfdfdc50120 0x0073ffffff800000

def z827 : W := mkw 0x0013fdddd9000000 0x00131e1f1e000000

def z828 : W := mkw 0x4e8004263688269d 0xff90001fff8003ff

def z829 : W := mkw 0x000bfbd10077d800 0x007fffff007ffc00

def z830 : W := mkw 0x0003dd9518000000 0x0073df9f1e000000

def z831 : W := mkw 0x2993fdfdfda21453 0x39f3ffffff831c73

def z832 : W := mkw 0x900bfbd14077d920 0xf87fffe1e07ffff0

def z833 : W := mkw 0x67040202023af2ce 0x278c0000007af24f

def z834 : W := mkw 0x0013fdfdfd800000 0x27fbffffff87fe4f

def z835 : W := mkw 0x0003fdddd8000000 0x0073fffffe000000

def z836 : W := mkw 0xc70697171b5ce38e 0xc7ff9f1f1ffce38f

def z837 : W := mkw 0x25014e8e913a924a 0x27ff5ffe91fafe4f

def z838 : W := mkw 0x0013fdddd9000000 0x0073ffff1e000000

def z839 : W := mkw 0x000bfbd9c077d800 0x006ffffe007ffc00

def z840 : W := mkw 0x25094e8e913b9a4a 0x27ff5e9e91fb9e4f

def z841 : W := mkw 0x0013fdfdfda30000 0x0073ffffff830000

def z842 : W := mkw 0x0002951518000000 0x007bffff1e07fc00

def z843 : W := mkw 0xc2029313025ce384 0xc67f9f1f1e7ce38c

def z844 : W := mkw 0x900bfbd9c077d920 0xd87fffffe07ffdb0

def z845 : W := mkw 0xb003c01bc06e0360 0xf85fc01fe07e03f0

def z846 : W := mkw 0xce94043fff88279d 0xff90001fff8003ff

def z847 : W := mkw 0xb001401bc02a0360 0xf817001fe07803f0

def z848 : W := mkw 0x0002951518000000 0x0073ffff1e000000

def z849 : W := mkw 0x0893fdfdfd800411 0x3ffbffffff839e7f

def z850 : W := mkw 0x25014e8e913a924a 0x07ff1e9e11f8920f

def z851 : W := mkw 0x301bfdfdfda31860 0x3873ffffff831c70

def z852 : W := mkw 0x25014e8e913a924a 0x27ffdf9f9ffa924f

def z853 : W := mkw 0xb013f15bc86f0360 0xf85fe01fe07f03f0

def z854 : W := mkw 0x0013fdfdfd800000 0x0073bf7f7e000000

def z855 : W := mkw 0xc60697171a5ce38c 0xc62f1f1e1e7ce38c

def z856 : W := mkw 0x0013fdfdfd800000 0x0053fe1fff800000

def z857 : W := mkw 0x000bfbd9c077d800 0xf87fffffe07ffff0

def z858 : W := mkw 0xc60697171a5ce38c 0xc67fdf9f9ffce38c

def z859 : W := mkw 0x311168e8e5a31062 0x398060e0e1831073

def z860 : W := mkw 0xc6040202025ce38c 0xfe5ce001e07fe3fc

def z861 : W := mkw 0xb003e01bc06f0360 0xf87fe11fe07fe3f0

def z862 : W := mkw 0xc60402020218e38c 0xc60000000000e38c

def z863 : W := mkw 0xc60697171a5ce38c 0x067f1f1e1e78e20c

def z864 : W := mkw 0x000bdbc00076d800 0x006fdfe0007efc00

def z865 : W := mkw 0x35016e8ed13b926a 0x27ff5e9e91fa924f

def z866 : W := mkw 0x80029717185cc300 0xc07f9f1f1e7ce380

def z867 : W := mkw 0x0000151518000000 0x00301f1f1e000000

def z868 : W := mkw 0x900bfbc00077d920 0xd86fffe0007ffdb0

def z869 : W := mkw 0x00116cecf5800000 0x0073ffffff800000

def z870 : W := mkw 0x3013fdfdfda30060 0x0073ffffff800000

def z871 : W := mkw 0xb003e01bc06f0360 0xf9dfe09fe1ff13f3

def z872 : W := mkw 0x000293000054c000 0x006fbf60007dec00

def z873 : W := mkw 0x000bf3400077c800 0x006fff60007fec00

def z874 : W := mkw 0xb000001bc0080360 0xf85f001fe07803f0

def z875 : W := mkw 0x00096ac00077d800 0x006f7ee0007ffc00

def z876 : W := mkw 0xc60697171a5ce38c 0xc05f9f1f0e7c6380

def z877 : W := mkw 0x0400060610188208 0x27ff1e1e91f8824f

def z878 : W := mkw 0x0013fdfdfd800000 0x3873ffffff830070

def z879 : W := mkw 0x00100cbdfd800000 0x00301e9fff800000

def z880 : W := mkw 0xc60d6ac2027ffb8c 0xc60c60e0007fff8c

def z881 : W := mkw 0x0003f9c000670000 0x006fffe0007ffc00

def z882 : W := mkw 0xce84022226dce79d 0xff8c60e0e1ffffff

def z883 : W := mkw 0x6f80042eb78826df 0x2790001e9f80024f

def z884 : W := mkw 0xce840202025ce79d 0xff8c0000007ce3ff

def z885 : W := mkw 0xe7040202025ce3ce 0xe78c0000007ce3cf

def z886 : W := mkw 0x25014e8e913a924a 0x27af1e9e11fa924f

def z887 : W := mkw 0x0002951518000000 0xc07b9f1f1e040380

def z888 : W := mkw 0x000bfbc8c077d800 0x006fffe0e07ffc00

def z889 : W := mkw 0xb003e01bc06f0360 0xd84fe01f607f01b0

def z890 : W := mkw 0xfa90043fff8827f5 0xff90001fff8003ff

def z891 : W := mkw 0x0013fdfdfd800000 0x27f3ffffff80024f

def z892 : W := mkw 0x84069717185cc308 0x067f9f1f1e78820c

def z893 : W := mkw 0x0000040410000000 0x00739f1f1e000000

def z894 : W := mkw 0x4a9ab1716ec56c95 0xd800a1616e056db0

def z895 : W := mkw 0x00129dfdfd800000 0x00739fffff800000

def z896 : W := mkw 0xce8404373e88279d 0xc790001f1f80038f

def z897 : W := mkw 0x2001400a802a0240 0xf85f401fe07a03f0

def z898 : W := mkw 0xc60417061a5ce38c 0xc67f1f1e1e7ce38c

def z899 : W := mkw 0xb503e01bc06f036a 0xffdfe01fe07f03ff

def z900 : W := mkw 0x000bfbc88177d800 0x006fffe081fffc00

def z901 : W := mkw 0x000ab3400077d800 0x006fbf60007ffc00

def z902 : W := mkw 0x000bfbc00077d800 0x004fff60007f6c00

def z903 : W := mkw 0x0013fdfdfd800000 0x0003ffffef800000

def z904 : W := mkw 0xc6040202025ce38c 0xe78c0000007ef3cf

def z905 : W := mkw 0xfa83e03be6ef27f5 0x07a701fe1ff8fc0f

def z906 : W := mkw 0xc6040202025ce38c 0xc66ce1e0007fff8c

def z907 : W := mkw 0x20014a8a803a9240 0x27ff5e9e91fa924f

def z908 : W := mkw 0x460002020218a28c 0xc60c0000007ce38c

def z909 : W := mkw 0x000bfbc00077d800 0x0067ffe0007d6c00

def z910 : W := mkw 0xb003f9dbc06f0360 0xf87fffffe07ffff0

def z911 : W := mkw 0xc60693130a5ce38c 0xc60c0000007ce38c

def z912 : W := mkw 0xb5014e8e913a936a 0xffff5e9e91fa93ff

def z913 : W := mkw 0x0003f51dd8000000 0x00739f1f1e000000

def z914 : W := mkw 0xc60697171a5ce38c 0xc65f9e1f1e7c038c

def z915 : W := mkw 0xc6040202027ef38c 0xc60c0000007ef38c

def z916 : W := mkw 0x050006061118820a 0x07ff1e1e11f8820f

def z917 : W := mkw 0xc6028617125ca38c 0xc67f9f1f1e7ce38c

def z918 : W := mkw 0x00101de43d800000 0x00731ffe1f800000

def z919 : W := mkw 0xda8ab17166c56db5 0xd800a1616e056db0

def z920 : W := mkw 0xb002a013406f0360 0xf85fa01f607f03f0

def z921 : W := mkw 0xda92b1716ec525b5 0xd800a1616e056db0

def z922 : W := mkw 0x0012b55558000000 0x00739f1f1e000000

def z923 : W := mkw 0xc60697171a5ce38c 0xc67f9f1f1e7fff8c

def z924 : W := mkw 0xc6040202025ce38c 0xc0040000007c6180

def z925 : W := mkw 0xb007f11bc86f4360 0xf85fe01fe07f03f0

def z926 : W := mkw 0xb003e89bc16f0360 0xf85fe09fe1ff03f0

def z927 : W := mkw 0x0012951dd9000000 0x00739f1f1e000000

def z928 : W := mkw 0x0013f57dfc800000 0x0073ff7ffe000000

def z929 : W := mkw 0x4f901fe43f90b49f 0x07a01fe01f80fc0f

def z930 : W := mkw 0x67000202023ab2ce 0xe78c0000007ef3cf

def z931 : W := mkw 0x6f90043fff8826df 0xff90001fff8003ff

def z932 : W := mkw 0x460297171a18a28c 0xc67f9f1f1e7ce38c

def z933 : W := mkw 0x460697171a18e28c 0x067f9f1f1e78e20c

def z934 : W := mkw 0x000bfbc00054d800 0x006fffe0007cfc00

def z935 : W := mkw 0x1013fdfdfd810020 0x1873ffffff810030

def z936 : W := mkw 0x4a814c8c93002495 0xfffb5e9e9187ffff

def z937 : W := mkw 0x00081bc00010d800 0x006f1fe00078fc00

def z938 : W := mkw 0x25014e8e913a924a 0x279f1e1e91fa924f

def z939 : W := mkw 0x000bfbc00032d800 0x006fffe0007afc00

def z940 : W := mkw 0x460417061a18e28c 0x06271f1e1e78e00c

def z941 : W := mkw 0x04029717185cc208 0x067f9f1f1e7ce20c

def z942 : W := mkw 0x0002971518108000 0x007f9f1f1e788000

def z943 : W := mkw 0x90028013404c0320 0xd85f801f607c03b0

def z944 : W := mkw 0xb002801bc04c0360 0xf817001fe07803f0

def z945 : W := mkw 0x35014e8e913b926a 0x3fff5e9e91fb927f

def z946 : W := mkw 0x20014c8e912a0240 0x27ff5e9e91fa924f

def z947 : W := mkw 0x001bfdfdfd801800 0x0073ffffff801c00

def z948 : W := mkw 0x000293000054c000 0x006f9fe0007cfc00

def z949 : W := mkw 0x00115decbd800000 0x0073ffffff800000

def z950 : W := mkw 0xc60697171a5ce38c 0xffffff9ffffff3ff

def z951 : W := mkw 0xc20695171a4c6384 0xc07f9f1f1e7c6380

def z952 : W := mkw 0x25094ece913a9a4a 0x27ff5efe91fa9e4f

def z953 : W := mkw 0xc60402020218a38c 0xc60c00000078838c

def z954 : W := mkw 0x0002951518000000 0x00231f1e1e000000

def z955 : W := mkw 0x0013fdfdfd800000 0x0053ff7fee000000

def z956 : W := mkw 0x000bfbc00077d800 0x0007ffe0007f7c00

def z957 : W := mkw 0x0013fdfdfd800000 0xfffbffffff8793ff

def z958 : W := mkw 0xb013fdfdfde70160 0xf873ffffff8701f0

def z959 : W := mkw 0x00129df53d800000 0x0073ffffff800000

def z960 : W := mkw 0x211148a8e5a21042 0x21804080e1821043

def z961 : W := mkw 0x800bfbd10077d900 0xc06fffe1007ffd80

def z962 : W := mkw 0x00014cacb5800000 0x00735e9fff800000

def z963 : W := mkw 0x25000606103a924a 0x27ff5e9e91fa924f

def z964 : W := mkw 0x2500060e9118824a 0x27971e1e91f8024f

def z965 : W := mkw 0x4e8c1fe43e90fc9d 0x07a01fe01f80fc0f

def z966 : W := mkw 0x000bfbc00077d800 0x007fffe1e07ffc00

def z967 : W := mkw 0xb001601bc06f0360 0xf81c601fe07f03f0

def z968 : W := mkw 0x299168e8e5a21453 0x398060e0e1831c73

def z969 : W := mkw 0x0002951518000000 0x0073df9f9f800000

def z970 : W := mkw 0x3003f51dd8230060 0x3873ff1ffe030070

def z971 : W := mkw 0x6a81402aa6aa26d5 0x27ff41fe9ffafe4f

def z972 : W := mkw 0x0113fdfdfd801002 0x01f3ffffff801003

def z973 : W := mkw 0x00097bc00077d800 0x002c7fe0007ffc00

def z974 : W := mkw 0x0013ddfdbd800000 0x0073dfff9f800000

def z975 : W := mkw 0x000a9bc00054d800 0x006fffe0007ffc00

def z976 : W := mkw 0xb003e01bc06f0360 0xf80f601ee07f03f0

def z977 : W := mkw 0x001bfdfdfdc54800 0x007bffffff87fc00

def z978 : W := mkw 0x84069717185cc308 0x00171e1f1e780000

def z979 : W := mkw 0x000bfbc00077d800 0xf86fffe0007ffff0

def z980 : W := mkw 0x0003f53dfc800000 0x0073ffffff800000

def z981 : W := mkw 0x0003fbc000329000 0x006fffe0007ffc00

def z982 : W := mkw 0xc60695171a4c238c 0xc67f9f1f1e7c038c

def z983 : W := mkw 0x4f841fa43f90f49f 0x07a01fe01f80fc0f

def z984 : W := mkw 0xb103e01bc16f0362 0xf9dfe01fe1ff03f3

def z985 : W := mkw 0xe307d9998b6671c6 0xe180c1818f8671c3

def z986 : W := mkw 0xc60697171a5ce38c 0xe7ffffff9fffffcf

def z987 : W := mkw 0x9013fdfdfd800120 0xd873ffffff8001b0

def z988 : W := mkw 0xb003e8dbc06f0360 0xf85fe0ffe07f03f0

def z989 : W := mkw 0xc60697171a5ce38c 0xc6179f1f1e7c638c

def z990 : W := mkw 0x25014e8e913a924a 0x27df5e1e91fa024f

def z991 : W := mkw 0x300bfbd9c077d860 0x387fffffe07ffc70

def z992 : W := mkw 0x000bfbc00077d800 0x006fbf60007dec00

def z993 : W := mkw 0xb00bf15bc06f4b60 0xf87fe1ffe07ffff0

def z994 : W := mkw 0x00094a800077d800 0x006fffe0007ffc00

def z995 : W := mkw 0xc60697171a5ce38c 0xc67f9fff1e7cff8c

def z996 : W := mkw 0xb002a01bc06f0360 0xf81ca01fe07f03f0

def z997 : W := mkw 0x0003d51d98000000 0x0073df1f9e000000

def z998 : W := mkw 0x2113fdfdfda21042 0x0073ffffff800000

def z999 : W := mkw 0x25014e8e9118824a 0x27ff5e9e91f8824f

def z1000 : W := mkw 0xb003e01bc06f0360 0xf87fe09fe07f93f0

def z1001 : W := mkw 0x089bfdfdfda31c11 0x39f3ffffff831c73

def z1002 : W := mkw 0x0002951518000000 0x067b9f1f1e00820c

def z1003 : W := mkw 0x0002951518000000 0x007b9f1f1e04e000

def z1004 : W := mkw 0x000bfbc00077d800 0x000f7ee0007ffc00

def z1005 : W := mkw 0x0003fd9dd9000000 0x0073ff9fff800000

def z1006 : W := mkw 0xc6040202025ce38c 0x060400000078e00c

def z1007 : W := mkw 0x9003e01bc04d0320 0xd85fe01fe07d03b0

def z1008 : W := mkw 0x8c8697373cdcc719 0x39877efee1fb1c73

def z1009 : W := mkw 0x0013f9f9ec800000 0x0073ffffee000000

def z1010 : W := mkw 0x3013fdfdfd800060 0x3873ffffff800070

def z1011 : W := mkw 0xc60697171a5ce38c 0xc0779f1f1e7c6180

def z1012 : W := mkw 0x25094e8e913ada4a 0x27ff5e9e91fafe4f

def z1013 : W := mkw 0x0013f53dfd800000 0x0073ff1fff800000

def z1014 : W := mkw 0x00081bc00077d800 0x00241fe00078fc00

def z1015 : W := mkw 0x301968e8e5a31860 0x380060e0e1831c70

def z1016 : W := mkw 0xc60e97171a5deb8c 0xc67f9f1f1e7def8c

def z1017 : W := mkw 0xce8697171a5ce79d 0xde7f9f1f1e7defbc

def z1018 : W := mkw 0x0012b5757c800000 0x0003bf7f6e000000

def z1019 : W := mkw 0x001bfdfdfdc54800 0x0073ffffff800000

def z1020 : W := mkw 0x0013fdfdfd800000 0x00237ffeff800000

def z1021 : W := mkw 0x25014e8e913a924a 0xe7ffde9f91fe93cf

def z1022 : W := mkw 0x25016e8e913b924a 0x27ff7e9e91fb924f

def z1023 : W := mkw 0x84069717185cc308 0xc07f9f1f1e7c0380

def z1024 : W := mkw 0x0013fdfdfd800000 0x207bffffff820240

def z1025 : W := mkw 0x001968e8e5a31800 0x000060e0e1800000

def z1026 : W := mkw 0x0013fdfdfd800000 0xf873ffffff8003f0

def z1027 : W := mkw 0xc6040202025ce38c 0xc65c8001007ce38c

def z1028 : W := mkw 0x000bfdd518231800 0x0073ffff1e031c00

def z1029 : W := mkw 0xb003e01bc06f0360 0xf87fe09ff1ff03f0

def z1030 : W := mkw 0x0003fdecb5800000 0x0073ffffff800000

def z1031 : W := mkw 0x0013fdfdfda21000 0x0073ffffff821000

def z1032 : W := mkw 0x0013fdfdfd800000 0x00331fffff800000

def z1033 : W := mkw 0x00015d8c99000000 0x00735f9e9f800000

def z1034 : W := mkw 0xb0028013006f0360 0xf85fe01fe07f03f0

def z1035 : W := mkw 0x0893fdfdfd800411 0x39f3ffffff800073

def z1036 : W := mkw 0xc6068202025ce38c 0xc64f8000007ce38c

def z1037 : W := mkw 0x000ab3400055c800 0x006fffe0007ffc00

def z1038 : W := mkw 0x00115dfdfd800000 0x00735fffff800000

def z1039 : W := mkw 0x000bfbc00077d800 0x000fbf60007ffc00

def z1040 : W := mkw 0x00114cacbd800000 0x00735e9e9f800000

def z1041 : W := mkw 0x2003e01bc02a0240 0xf85fe01fe07f03f0

def z1042 : W := mkw 0x4a981fe43f90fc95 0x07a01fe01f80fc0f

def z1043 : W := mkw 0xb000001bc06f0360 0xf814001fe07803f0

def z1044 : W := mkw 0x000bfbc00077d800 0x0027bfe0007dfc00

def z1045 : W := mkw 0x000bfbc00077d800 0xc07fffe1007fff80

def z1046 : W := mkw 0x001bfdfdfde74800 0x007fffffffff6c00

def z1047 : W := mkw 0x000bf9c000674800 0x006fffe0007f6c00

def z1048 : W := mkw 0xd606a213425de3ac 0xde0ca001607de3bc

def z1049 : W := mkw 0x05000e861118920a 0x27ff5e9e91fa924f

def z1050 : W := mkw 0x00029dd518000000 0x00739fff1e000000

def z1051 : W := mkw 0x000bfbc00077d800 0x006f9fe0007cfc00

def z1052 : W := mkw 0xc60697171a5ce38c 0xc0071e1f0e780180

def z1053 : W := mkw 0xc6040202025ce38c 0xc66c8100007ce38c

def z1054 : W := mkw 0x25014e8e913a924a 0xffff5e9e91ff93ff

def z1055 : W := mkw 0xef84043fbf8827df 0xff90001fff8003ff

def z1056 : W := mkw 0x3013fdfdfde70060 0x387fffffffff0070

def z1057 : W := mkw 0x2500022224ba924a 0x27fce1e1fffa924f

def z1058 : W := mkw 0x301168e8e5a30060 0x000060e0e1800000

def z1059 : W := mkw 0x00114cbdfd800000 0x00131e1fff800000

def z1060 : W := mkw 0x0013fdfdfd800000 0xf87bffffff87fff0

def z1061 : W := mkw 0x0013fdfdfd800000 0x0073ffffff856c00

def z1062 : W := mkw 0x84029717185c8308 0xc67f9f1f1e7c838c

def z1063 : W := mkw 0x84069717185cc308 0x007f9f1f1e7ce000

def z1064 : W := mkw 0x25116eced13a924a 0x27ff5e9e91fa924f

def z1065 : W := mkw 0x000a93400054c800 0x006f9f60007cec00

def z1066 : W := mkw 0x4e8006243690a49d 0x07a01fe01f80fc0f

def z1067 : W := mkw 0xc60eb7571a5deb8c 0xc67fffff1e7fff8c

def z1068 : W := mkw 0xc616b7575a5ce38c 0xc67f9f1f1e7ce38c

def z1069 : W := mkw 0xd60697171a5de3ac 0xde7f9f1f1e7de3bc

def z1070 : W := mkw 0xb003e01bc06f0360 0xf81f001fe07f03f0

def z1071 : W := mkw 0x0012bdfdfd800000 0x0030bfffff800000

def z1072 : W := mkw 0x00114cbdfd800000 0x0073ffffff800000

def z1073 : W := mkw 0x0893fdfdfd800411 0x39fbffffff87fc73

def z1074 : W := mkw 0xb003e01bc06f0360 0xf87fe11ffe7f03f0

def z1075 : W := mkw 0x0893fdfdfd800411 0x1873ffffff810c30

def z1076 : W := mkw 0xb003e01bc06f0360 0xf85f401fe07a03f0

def z1077 : W := mkw 0x25014e8e913a924a 0x27fffe9e91ff924f

def z1078 : W := mkw 0x0013fdfdfde70000 0x0077fffffff80000

def z1079 : W := mkw 0x460006061218a28c 0xc67f1e1f1e78838c

def z1080 : W := mkw 0x2500060e9118824a 0x27ff5e9e91fa924f

def z1081 : W := mkw 0x000bfbc88077d800 0x007ffffe807ffc00

def z1082 : W := mkw 0xb00be01bc06f1b60 0xf85fe01fe07f1ff0

def z1083 : W := mkw 0x00101dfdfd800000 0x0070ffffff800000

def z1084 : W := mkw 0x900bfbd14077d920 0x006fffe0007ffc00

def z1085 : W := mkw 0x05000e841110900a 0xfff8fe81f18793ff

def z1086 : W := mkw 0x000297151854c000 0x00779f1f1e780000

def z1087 : W := mkw 0xa003c01b806e0340 0xf85fe01fe07f03f0

def z1088 : W := mkw 0x0893fdfdfd800411 0xf9fbffffff871ff3

def z1089 : W := mkw 0xff800202027fb7ff 0xff8c0000007fffff

def z1090 : W := mkw 0xe7040202023ab3ce 0xe78c0000007a93cf

def z1091 : W := mkw 0x84069717185cc308 0x00271f1e1e780000

def z1092 : W := mkw 0x25014c8e912a024a 0x27ff5e9e91fa024f

def z1093 : W := mkw 0x389168e8e5a30471 0x398060e0e1831c73

def z1094 : W := mkw 0x0012b5757c800000 0x0073ffffff800000

def z1095 : W := mkw 0x0002b51558000000 0x0073bf1f7e000000

def z1096 : W := mkw 0x63014888832230c6 0xe7f8c1819f86f3cf

def z1097 : W := mkw 0x211bfdfdfda31842 0x21f3ffffff831c43

def z1098 : W := mkw 0x0013fdfdfd800000 0x007bffffff870000

def z1099 : W := mkw 0x0002951518000000 0x0073ff1ffe000000

def z1100 : W := mkw 0x0002951518000000 0x00039f1f0e000000

def z1101 : W := mkw 0xb00be01bc06f4b60 0xf85fe01fe07f6ff0

def z1102 : W := mkw 0xb003e01bc06f0360 0xffffe1fff1ffffff

def z1103 : W := mkw 0x0013fdfdfd800000 0x067bffffff80820c

def z1104 : W := mkw 0x0013fdfdfd800000 0x00137effff800000

def z1105 : W := mkw 0x210148a8a5a21042 0x218060e0e1821043

def z1106 : W := mkw 0x460417061a18e28c 0xc67f9f1f1e7ce38c

def z1107 : W := mkw 0x000a9bc00077d800 0x006f9fe0007ffc00

def z1108 : W := mkw 0x0013fdddd9000000 0x0073ff1ffe000000

def z1109 : W := mkw 0x211968e8e5a31842 0x218060e0e1831c43

def z1110 : W := mkw 0x0012953dfd800000 0x0073ffffff800000

def z1111 : W := mkw 0x050bfbc00077d80a 0x07efffe0007ffc0f

def z1112 : W := mkw 0x010bfbc00177d802 0x01efffe001fffc03

def z1113 : W := mkw 0xc60697171a5ce38c 0xc67fdf9f1e7ef38c

def z1114 : W := mkw 0x210bfbc00077d842 0x21efffe0007ffc43

def z1115 : W := mkw 0xc60697171a5ce38c 0xe7ff9f1f9ffce3cf

def z1116 : W := mkw 0x000bfbd10877d800 0x006fffe10e7ffc00

def z1117 : W := mkw 0x000a93000077d800 0x006fffe0007ffc00

def z1118 : W := mkw 0xc20697151a54e184 0xc07f9f1f1e7ce180

def z1119 : W := mkw 0xc6068213025ce38c 0xc60c8001007ce38c

def z1120 : W := mkw 0x0013fdfdfd800000 0x0063fffe1f800000

def z1121 : W := mkw 0x000bfbc00077d800 0x007fffe11e7ffc00

def z1122 : W := mkw 0x210bfbc88177d842 0x006fffe0007ffc00

def z1123 : W := mkw 0x0012bdf57d800000 0x0073bfff7f800000

def z1124 : W := mkw 0x000bfbc00077d800 0x00277fe0007bfc00

def z1125 : W := mkw 0x4e8417243e90e49d 0x06201f601e00ec0c

def z1126 : W := mkw 0x0003e019c0670000 0xf85fe01fe07f03f0

def z1127 : W := mkw 0x00116cfdfd800000 0x00737effff800000

def z1128 : W := mkw 0xc6040202025ce38c 0xc60c0000007fff8c

def z1129 : W := mkw 0xc60c0202025deb8c 0xc60c0000007def8c

def z1130 : W := mkw 0xce840202025ce79d 0xde0c0000007defbc

def z1131 : W := mkw 0xb003e01bc06f0360 0xf817a01fe07d03f0

def z1132 : W := mkw 0x460402020218e28c 0x060c00000078e20c

def z1133 : W := mkw 0x0013fdfdfde70000 0x007ffffffffffc00

def z1134 : W := mkw 0xb003f11bc06f4360 0xf85fe11fe07f63f0

def z1135 : W := mkw 0xfe840202027fe7fd 0xff8c0000007fffff

def z1136 : W := mkw 0xb00bf9dbc06f1b60 0xf87fffffe07f1ff0

def z1137 : W := mkw 0xb003e01bc06f0360 0xf857e01fe07803f0

def z1138 : W := mkw 0x8003e013006f0300 0xf85fe01fe07f03f0

def z1139 : W := mkw 0x0013fdfdfd800000 0x00739fff1f800000

def z1140 : W := mkw 0x901bfdfdfdc54920 0xd873ffffff856db0

def z1141 : W := mkw 0x2113fdfdfd800042 0x21f3ffffff800043

def z1142 : W := mkw 0x001168e8e5a30000 0x000060e0e1830000

def z1143 : W := mkw 0xc60697171a5ce38c 0xc6779f1f1e78038c

def z1144 : W := mkw 0x000bfbc00055c800 0x006fffe0007dec00

def z1145 : W := mkw 0xc60697171a5ce38c 0xc61f1e1f1e7ce38c

def z1146 : W := mkw 0x001bfbc8c177d800 0x006fffe0007ffc00

def z1147 : W := mkw 0xb001401bc02a0360 0xf85fe01fe07f03f0

def z1148 : W := mkw 0xb002a01bc04d0360 0xf85fa01fe07d03f0

def z1149 : W := mkw 0x00095bc00032d800 0x006fffe0007ffc00

def z1150 : W := mkw 0x05014e86113a920a 0x07ff5e9e11fa920f

def z1151 : W := mkw 0x0002951518444000 0x00739f1f1e046000

def z1152 : W := mkw 0x6f814aaaa7bab6df 0xff8c60e0e1ffffff

def z1153 : W := mkw 0x000abbc00055d800 0x006fbfe0007dfc00

def z1154 : W := mkw 0x000ab3400055c800 0x0007bf60007d6c00

def z1155 : W := mkw 0x0013fdfdfd800000 0x0063ffff6e000000

def z1156 : W := mkw 0x00101dfdfd800000 0x00101e1fff800000

def z1157 : W := mkw 0xca96b1716ec46595 0xd800a1616e056db0

def z1158 : W := mkw 0x460697061a5ce28c 0x067f9f1e1e7ce20c

def z1159 : W := mkw 0x25014e8e913a924a 0x27ffdf9e91fef24f

def z1160 : W := mkw 0x200bfbc88077d840 0x206fffe0807ffc40

def z1161 : W := mkw 0x3893fdfdfda30471 0x39f3ffffff831c73

def z1162 : W := mkw 0xc60697171a5ce38c 0xfe7f9f1f1e7fe3fc

def z1163 : W := mkw 0xb003f9dbc06f0360 0xf85ffe1fe07f03f0

def z1164 : W := mkw 0xc60406171a18a38c 0xc6171e1f1e78038c

def z1165 : W := mkw 0x0400060610188208 0x067f9f1f1e78820c

def z1166 : W := mkw 0x0013fdfdfd800000 0x21f3ffffff821043

def z1167 : W := mkw 0x25014e8e913a924a 0x27ff1e1e91f8824f

def z1168 : W := mkw 0xc606b7171a5de38c 0xc67fbf1f1e7de38c

def z1169 : W := mkw 0x80028013004c0300 0xd85fa01f607d03b0

def z1170 : W := mkw 0xb00bf9dbc06f4b60 0xf87fffffe07f6ff0

def z1171 : W := mkw 0x0402971718188208 0x00779f1f1e780000

def z1172 : W := mkw 0x0012953dfd800000 0x00131e1fff800000

def z1173 : W := mkw 0x0013fdfdfd800000 0x0013bf7fff800000

def z1174 : W := mkw 0x0013ddbdfd800000 0x0073df9fff800000

def z1175 : W := mkw 0x001295753c800000 0x00739f7f1e000000

def z1176 : W := mkw 0xb003e89bc06f0360 0xf87ffe9fe07f03f0

def z1177 : W := mkw 0x0013fdfdfd800000 0xd873ffffff8501b0

def z1178 : W := mkw 0xc6040202025ce38c 0xfe0c0000007fe3fc

def z1179 : W := mkw 0x0002951718080200 0x007f9f1f1e780200

def z1180 : W := mkw 0x0000020000108000 0x006fffe0007ffc00

def z1181 : W := mkw 0x0013fdfdfd800000 0x00031e1e1f800000

def z1182 : W := mkw 0x420297151a54e084 0xc67f9f1f1e7ce38c

def z1183 : W := mkw 0x000295353c800000 0x00739fff1f800000

def z1184 : W := mkw 0xb000001bc04c0360 0xf81c001fe07c03f0

def z1185 : W := mkw 0xce8404373e88279d 0xde10001f7e0003bc

def z1186 : W := mkw 0x00014c8c91000000 0x0073df9f9f800000

def z1187 : W := mkw 0x6f800202023ab6df 0xff8c0000007a93ff

def z1188 : W := mkw 0x0013fdf53d800000 0x0073ffff1f800000

def z1189 : W := mkw 0x4e8002020218a69d 0xff8c0000007fffff

def z1190 : W := mkw 0xc60697171a5ce38c 0xfe7ffffffe7ffffc

def z1191 : W := mkw 0x0010043dfd800000 0x00731e1fff800000

def z1192 : W := mkw 0x25014e8e913a924a 0x07f75e9e91f8900f

def z1193 : W := mkw 0xce8697171a5ce79d 0xc7ff9f1f1e7cff8f

def z1194 : W := mkw 0x001bfdfdfda31800 0x007bffffff87fc00

def z1195 : W := mkw 0x25014e8e913a924a 0x27fffffe91fa924f

def z1196 : W := mkw 0x0003f51518670000 0x007fff1f1e7f0000

def z1197 : W := mkw 0x2013fdfdfda20040 0x2073ffffff820040

def z1198 : W := mkw 0x25014e8e913a924a 0x27975e9e91fa124f

def z1199 : W := mkw 0x0003fdd518000000 0x00739f1f1e000000

def z1200 : W := mkw 0x000bfbc00077d800 0x27efffe0007ffe4f

def z1201 : W := mkw 0xb00be8dbc06f1b60 0xf87fe1ffe07ffff0

def z1202 : W := mkw 0x25096ece913b9a4a 0x27ff5e9e91fa924f

def z1203 : W := mkw 0x04014e86103a9208 0x27ff5e9e91fa924f

def z1204 : W := mkw 0x6f800202023ab6df 0x278c0000007afe4f

def z1205 : W := mkw 0x0013fdfdfd800000 0x0073ffffff831c00

def z1206 : W := mkw 0x0003f51518000000 0x0073ff1f1e000000

def z1207 : W := mkw 0x000bfbc00077d800 0x006f5fe0007afc00

def z1208 : W := mkw 0x25016ece913a924a 0x27ff7efe91fa924f

def z1209 : W := mkw 0xce840202025ce79d 0xc78c0000007cff8f

def z1210 : W := mkw 0x29814cacb5a21453 0x39f3ffffff831c73

def z1211 : W := mkw 0x0513fdfdfd80000a 0x07f3ffffff80000f

def z1212 : W := mkw 0x00029d9519000000 0x00739f9f1f800000

def z1213 : W := mkw 0xb003f11bc86f0360 0xf85fe11fee7f03f0

def z1214 : W := mkw 0xb00bfbd9c077d960 0xf86fffe1e07ffdf0

def z1215 : W := mkw 0x0010153dfd800000 0x00301f1fff800000

def z1216 : W := mkw 0x05000e861118920a 0x07a71e9e11f8900f

def z1217 : W := mkw 0x8006951518444100 0x00739f1f1e000000

def z1218 : W := mkw 0x211168e8e5a21042 0x000060e0e1800000

def z1219 : W := mkw 0xb10be8dbc16f1b62 0xf9dfe0ffe1ff1ff3

def z1220 : W := mkw 0xc60697171a5ce38c 0xde7fbf1f7e7de3bc

def z1221 : W := mkw 0x000ab55518454800 0x0073bf7f1e056c00

def z1222 : W := mkw 0x0400060610188208 0x07ff1e9e11f8920f

def z1223 : W := mkw 0xb002801bc04c0360 0xf85fe01fe07f03f0

def z1224 : W := mkw 0x00117dfdfd800000 0x00307fffff800000

def z1225 : W := mkw 0x25014e8e913a924a 0x27a75e9e91fa904f

def z1226 : W := mkw 0xb003e01bc06f0360 0xf85fe17fe07f6ff0

def z1227 : W := mkw 0x0013fdfdfd800000 0x00031e1f6e000000

def z1228 : W := mkw 0x001168e8e5a21000 0x000060e0e1821000

def z1229 : W := mkw 0x2401460e903a8248 0x27ff5e9e91fa924f

def z1230 : W := mkw 0x310bfbc8c177d862 0x39efffe0e1fffc73

def z1231 : W := mkw 0x0013fdfdfd800000 0x007bffffff84e000

def z1232 : W := mkw 0xc60406171a5ce38c 0xc67f1e1f1e7ce38c

def z1233 : W := mkw 0x0013fdfdfd800000 0x07f3ffffff80900f

def z1234 : W := mkw 0x000bfbc00077d800 0x00071f6000786c00

def z1235 : W := mkw 0xc607e202027fe38c 0xc64fe000007fe38c

def z1236 : W := mkw 0x0013fdfdfd800000 0xc07bffffff840380

def z1237 : W := mkw 0x0013fdecbd800000 0x0073fffe9f800000

def z1238 : W := mkw 0x001bfdfdfda31800 0x0073ffffff800000

def z1239 : W := mkw 0x25014e8e913a924a 0x07871e1e11f8000f

def z1240 : W := mkw 0x0003dd9d99000000 0x00739f1f1e000000

def z1241 : W := mkw 0xc60697171a5ce38c 0x06071e1e1e78000c

def z1242 : W := mkw 0x6f880202027ffedf 0xff8c0000007fffff

def z1243 : W := mkw 0x2500060e913a924a 0x27ff1e1e91fa924f

def z1244 : W := mkw 0x0013ecbdfd800000 0x0073fe9fff800000

def z1245 : W := mkw 0x9013fdfdfde70120 0xd87fffffffff01b0

def z1246 : W := mkw 0x000bfbc00077d800 0x21efffe081fffc43

def z1247 : W := mkw 0xf6040202027fe3ec 0xc60c0000007ce38c

def z1248 : W := mkw 0xc60697171a5ce38c 0xc60f9f1f0e7ce38c

def z1249 : W := mkw 0x0003ecbdf5800000 0x0073ffffff800000

def z1250 : W := mkw 0xfe84043ffe8827fd 0xff90001fff8003ff

def z1251 : W := mkw 0x00081bc00032d800 0x002c1fe0007afc00

def z1252 : W := mkw 0x460697151a54e08c 0x067f9f1f1e7ce00c

def z1253 : W := mkw 0x201168e8e5a20040 0x200060e0e1820040

def z1254 : W := mkw 0x398168a8e5a31473 0x398060e0e1831c73

def z1255 : W := mkw 0x00115decbd800000 0x00231ffe1f800000

def z1256 : W := mkw 0xb003e01bc06f0360 0xd807001f607801b0

def z1257 : W := mkw 0x298148a8a5a21453 0x39804080e1821073

def z1258 : W := mkw 0x9002b51558450120 0xd873bf1f7e0501b0

def z1259 : W := mkw 0xc60697171a5ce38c 0xc67fbf7f1e7def8c

def z1260 : W := mkw 0x00014a8000329000 0x006f5fe0007afc00

def z1261 : W := mkw 0xc6040202025ce38c 0xc67c0000107ce38c

def z1262 : W := mkw 0xff80043ff78827ff 0xff90001fff8003ff

def z1263 : W := mkw 0x9002a013404d0320 0xf85fe01fe07f03f0

def z1264 : W := mkw 0x3113fdfdfda31062 0x39f3ffffff831073

def z1265 : W := mkw 0x00014e8c91329000 0x27ff5e9e91fa924f

def z1266 : W := mkw 0x05014e8c9132900a 0x07ff5e9e91fa900f

def z1267 : W := mkw 0x001295353d800000 0x00739f1f1f800000

def z1268 : W := mkw 0x088295353c800411 0x39f3ffffff831c73

def z1269 : W := mkw 0x35014e8ed13a926a 0x3fff5e9ef1fa927f

def z1270 : W := mkw 0x0013fdfdfd800000 0x00031f7e0e000000

def z1271 : W := mkw 0x0003fbc00054c000 0x006fffe0007ffc00

def z1272 : W := mkw 0xb003e01bc06f0360 0xf85fe0ffe07f1ff0

def z1273 : W := mkw 0xb003e01bc06f0360 0xf807e01fe07f01f0

def z1274 : W := mkw 0x00129df53d800000 0x00231ffe1f800000

def z1275 : W := mkw 0xc60417171a18e38c 0xc67f1f1f1e78e38c

def z1276 : W := mkw 0xc60697171a5ce38c 0xc06f9f1f0e7ce180

def z1277 : W := mkw 0xb013e8dbc16f0360 0xf85fe01fe07f03f0

def z1278 : W := mkw 0x9003e019c0670120 0xd85fe01fe07f01b0

def z1279 : W := mkw 0x25000e86113a924a 0x27ff1e9e11fa924f

def z1280 : W := mkw 0x001bfdfdfd804800 0x0073ffffff806c00

def z1281 : W := mkw 0xc60697171a5ce38c 0xc67f1e1f1e78838c

def z1282 : W := mkw 0xc60eb7571a5deb8c 0xc67f9f1f1e7ce38c

def z1283 : W := mkw 0x000bfbc00077d800 0xd86fffe1607ffdb0

def z1284 : W := mkw 0x80029517184c0300 0x00779f1f1e780000

def z1285 : W := mkw 0xc60697171a5ce38c 0xc67fff1f1e7fe38c

def z1286 : W := mkw 0xb003e01bc06f0360 0xd857e01fe07d01b0

def z1287 : W := mkw 0xc60e97571a5ceb8c 0xc67f9f7f1e7cef8c

def z1288 : W := mkw 0x00014cacb5800000 0x00735ffe9f800000

def z1289 : W := mkw 0x388968e8e4a31c71 0x398060e0e1831c73

def z1290 : W := mkw 0x80028013004c0300 0xf85f801fe07c03f0

def z1291 : W := mkw 0x05014e8e9118920a 0x07ff5e9e91f8920f

def z1292 : W := mkw 0x0002951518000000 0xf87bff1ffe0703f0

def z1293 : W := mkw 0x0013fdddd9000000 0x00039f1f0e000000

def z1294 : W := mkw 0x300bfbc00077d860 0x386fffe0007ffc70

def z1295 : W := mkw 0x001bfdfdfde75800 0x0073ffffff877c00

def z1296 : W := mkw 0x00096ac000339800 0x006fffe0007ffc00

def z1297 : W := mkw 0xb003e01bc04c0360 0xf85fe01fe07c03f0

def z1298 : W := mkw 0x000bfbd14077d800 0x006fffe1607ffc00

def z1299 : W := mkw 0xc60697171a5ce38c 0xc6279f1f1e7ce18c

def z1300 : W := mkw 0x0013fdfdfd800000 0x00735e9fff800000

def z1301 : W := mkw 0x000295353c800000 0x00739f1fff800000

def z1302 : W := mkw 0x25096ece913b9a4a 0x27fffffe91fffe4f

def z1303 : W := mkw 0x8017fdfdfdc44100 0x0073ffffff800000

def z1304 : W := mkw 0x298148a8a5a21453 0x218040e081821c43

def z1305 : W := mkw 0xce8697171a5ce79d 0xffffff1ffe7fffff

def z1306 : W := mkw 0xc60697171a5ce38c 0x00071f1e0e786000

def z1307 : W := mkw 0x0013fdf57c800000 0x0073ffff7e000000

def z1308 : W := mkw 0xc60697171a5ce38c 0x06779f1f1e78e00c

def z1309 : W := mkw 0x8002951518440100 0xc0739f1f1e040180

def z1310 : W := mkw 0xca8691312ec46595 0xd80081016e0461b0

def z1311 : W := mkw 0xb003e01bc06f0360 0xd85fa01f607d03b0

def z1312 : W := mkw 0x000a9bc00054d800 0x00271fe00078fc00

def z1313 : W := mkw 0x8003e01bc04c0300 0xf85fe01fe07f03f0

def z1314 : W := mkw 0x300bfbc8c077d860 0xf87fffe1e07ffff0

def z1315 : W := mkw 0x000bfbc00077d800 0x207fffe0807ffe40

def z1316 : W := mkw 0x0003ddbdbd800000 0x0073ffffff800000

def z1317 : W := mkw 0x000295353c800000 0x0073bf7f7e000000

def z1318 : W := mkw 0x00117decfd800000 0x00737ffeff800000

def z1319 : W := mkw 0x300bfbc8c077d860 0x006fffe0007ffc00

def z1320 : W := mkw 0xc60697171a5ce38c 0xfe7f9f1ffe7ce3fc

def z1321 : W := mkw 0x089968e8e5a31c11 0x398060e0e1831c73

def z1322 : W := mkw 0x0000000200080200 0xf85fe01fe07f03f0

def z1323 : W := mkw 0xce8697171a5ce79d 0xffffffff1e7fffff

def z1324 : W := mkw 0x000bfbc00077d800 0x07efffe011fffc0f

def z1325 : W := mkw 0x298968e8a5a31c53 0x398060e0e1831c73

def z1326 : W := mkw 0x4f800ea43790b49f 0x07a01e801f80900f

def z1327 : W := mkw 0xc60eb342025deb8c 0xc60ca160007def8c

def z1328 : W := mkw 0x9013fdfdfdc50120 0xf87bffffff8703f0

def z1329 : W := mkw 0xb003e01bc06f0360 0xffdfe01fe07f93ff

def z1330 : W := mkw 0x04014e8e91188208 0x27ff5e9e91fa924f

def z1331 : W := mkw 0x800ffbd10877d900 0x006fffe0007ffc00

def z1332 : W := mkw 0x00081bc00077d800 0x006cffe0007ffc00

def z1333 : W := mkw 0xe70c0202027ffbce 0xe78c0000007fffcf

def z1334 : W := mkw 0x0013fdfdfdc44000 0x0073ffffff846000

def z1335 : W := mkw 0x00095bc00077d800 0x006f5fe0007ffc00

def z1336 : W := mkw 0xd60697175a5ce3ac 0xde7f9f1f7e7ce3bc

def z1337 : W := mkw 0x001bfbd14877d800 0x006fffe0007ffc00

def z1338 : W := mkw 0x0003db800076d000 0x006fffe0007ffc00

def z1339 : W := mkw 0xb000001bc06f0360 0xf85ce01fe07f03f0

def z1340 : W := mkw 0x3001600ac02b0260 0xf85fe01fe07f03f0

def z1341 : W := mkw 0x0013fdfdfd800000 0x00735ffe9f800000

def z1342 : W := mkw 0xb00bf15bc06f4b60 0xf85fe01fe07f03f0

def z1343 : W := mkw 0xe6040202027ee3cc 0xe60c0000007ee3cc

def z1344 : W := mkw 0xc60697171a5ce38c 0xe7ff9f1f1e7ef3cf

def z1345 : W := mkw 0x0000042434800000 0x0073ffffff800000

def z1346 : W := mkw 0x000bfbc00077d800 0x007fffe091fffc00

def z1347 : W := mkw 0x2500040e9108024a 0x27f8e1fe9187fe4f

def z1348 : W := mkw 0x0002951518000000 0x27fbdf9f9f82924f

def z1349 : W := mkw 0xb103e89bc16f1362 0xffffe09ff1ff93ff

def z1350 : W := mkw 0xb001400a806f0360 0xf85fe01fe07f03f0

def z1351 : W := mkw 0x000bfbc00077d800 0x0067ffe00078fc00

def z1352 : W := mkw 0xca8691312ec46595 0xc00081610e046d80

def z1353 : W := mkw 0x0013fdfdfd800000 0x0073ffffff80fc00

def z1354 : W := mkw 0x25016e8ed13a924a 0x27ff7e9ef1fa924f

def z1355 : W := mkw 0x00129dd519000000 0x00739f1f1e000000

def z1356 : W := mkw 0x0003f9f9e4800000 0x0073ffffff800000

def z1357 : W := mkw 0x0003fdf53c800000 0x0073ffffff800000

def z1358 : W := mkw 0x00014c9d99000000 0x00735e9f9f800000

def z1359 : W := mkw 0xf60c0202027ffbec 0xfe0c0000007ffffc

def z1360 : W := mkw 0xb003e01bc06f0360 0xffdfe01ff1ff03ff

def z1361 : W := mkw 0x9002a013404d0320 0xd807a01f607d01b0

def z1362 : W := mkw 0xb00be05bc06f0b60 0xf85fe07fe07f0ff0

def z1363 : W := mkw 0x25014e8e913a924a 0xffff5e9ff1fa93ff

def z1364 : W := mkw 0xc6069302025ce38c 0xc60c8100007ce38c

def z1365 : W := mkw 0x25014e8e913a924a 0x07ef5e9e11fa900f

def z1366 : W := mkw 0x0013fdddd9000000 0x0073df9f9f800000

def z1367 : W := mkw 0xc60697171a5ce38c 0xc6371f1f1e78e38c

def z1368 : W := mkw 0x100bfbc04077d820 0x186fffe0607ffc30

def z1369 : W := mkw 0xb00bf9dbc06f5b60 0xf85fe1ffe07f7ff0

def z1370 : W := mkw 0xca8eb1712ec56d95 0xd800a1616e056db0

def z1371 : W := mkw 0x0400170618188208 0x067f1f1e1e78820c

def z1372 : W := mkw 0x0893fdfdfd800411 0x01f3ffffff801c03

def z1373 : W := mkw 0xd606b7175a5de3ac 0xc67f9f1f1e7ce38c

def z1374 : W := mkw 0xfa880202027ffff5 0xff8c0000007fffff

def z1375 : W := mkw 0xb001601bc02b0360 0xf85f601fe07b03f0

def z1376 : W := mkw 0x001bfdfdfde71800 0x007fffffffff1c00

def z1377 : W := mkw 0x0013fdfdfd800000 0x007bffffff829000

def z1378 : W := mkw 0xb003e89bc06f1360 0xf85fe09fe07f13f0

def z1379 : W := mkw 0xc20295171a4c2384 0xc67f9f1f1e7ce38c

def z1380 : W := mkw 0x25014e8e913a924a 0x27b71e9e91f8924f

def z1381 : W := mkw 0x0013fdfdfd800000 0x00739f1fff800000

def z1382 : W := mkw 0x4e8417243e90e49d 0x07a01f001f80e00f

def z1383 : W := mkw 0x25014e8e913a924a 0x27fffe9ff1fa924f

def z1384 : W := mkw 0x000bfbc00077d800 0x067fffe0107ffe0c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z2,z7,z3,z8,z4,z6]),(0,[z9,z10,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z11])],[(0,[z0,z1,z2,z3,z12,z4,z6]),(0,[z13,z0,z1,z2,z3,z4,z6]),(0,[z14,z0,z1,z2,z3,z15,z6]),(0,[z0,z16,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z18,z3,z4,z6]),(0,[z0,z1,z19,z2,z3,z4,z6]),(0,[z0,z1,z2,z20,z3,z4,z6])],[(0,[z21,z0,z1,z2,z3,z5,z6]),(0,[z22,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z23,z17,z6]),(1,[z0,z24,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z25,z6])],[(0,[z26,z1,z2,z27,z3,z4,z6]),(0,[z28,z1,z2,z29,z3,z4,z6]),(0,[z0,z1,z30,z2,z3,z4,z6]),(0,[z0,z1,z31,z2,z3,z4,z6]),(0,[z32,z0,z1,z2,z3,z4,z6]),(0,[z0,z33,z1,z2,z3,z4,z17]),(0,[z0,z2,z3,z4,z17,z6,z34]),(0,[z0,z1,z2,z3,z35,z36,z6]),(1,[z37,z1,z2,z3,z4,z6])],[(0,[z38,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z39,z6]),(0,[z0,z1,z2,z40,z3,z41,z4]),(0,[z0,z1,z42,z43,z3,z4,z6])],[(0,[z0,z1,z2,z7,z3,z4,z6]),(0,[z44,z0,z1,z2,z3,z4,z6]),(1,[z0,z2,z3,z45,z4,z6])],[(0,[z21,z0,z46,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z47,z48,z6]),(0,[z49,z0,z1,z2,z3,z4,z6]),(0,[z50,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z51,z6]),(0,[z0,z52,z2,z3,z53,z4,z6]),(0,[z54,z0,z1,z2,z3,z4,z6]),(0,[z0,z55,z2,z3,z56,z4,z6]),(0,[z57,z0,z1,z2,z3,z4,z6]),(0,[z58,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z2,z3,z4,z6]),(0,[z59,z0,z1,z2,z3,z4,z6]),(0,[z9,z14,z0,z1,z2,z3,z4]),(0,[z60,z0,z1,z2,z7,z4,z6]),(0,[z9,z0,z61,z2,z3,z4,z6]),(0,[z0,z2,z3,z62,z4,z17,z6]),(1,[z63,z0,z2,z3,z4,z6]),(0,[z64,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z65])]],
   [[(0,[z0,z66,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z67,z6]),(0,[z0,z1,z2,z3,z68,z4,z6]),(0,[z9,z69,z0,z2,z3,z4,z6]),(0,[z14,z0,z1,z2,z3,z4,z48]),(0,[z0,z1,z2,z3,z70,z4,z6]),(0,[z0,z1,z2,z3,z71,z4,z6]),(0,[z0,z2,z3,z4,z17,z6,z72]),(0,[z0,z1,z2,z3,z73,z4,z6]),(1,[z0,z1,z2,z3,z4,z74]),(0,[z75,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z76,z6]),(0,[z0,z1,z77,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z78,z23,z6]),(0,[z0,z79,z1,z2,z3,z4,z6]),(0,[z0,z52,z1,z2,z3,z4,z6]),(0,[z80,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z81,z2,z3,z4,z6]),(0,[z0,z1,z82,z2,z3,z4,z6]),(0,[z0,z1,z16,z83,z3,z4,z6]),(0,[z0,z1,z2,z3,z84,z4,z6])],[(0,[z9,z85,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z86]),(0,[z9,z0,z2,z3,z87,z4,z6]),(0,[z0,z88,z2,z3,z4,z17,z6]),(0,[z89,z0,z24,z2,z3,z4,z6]),(1,[z90,z1,z2,z3,z4,z6]),(0,[z0,z91,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z92]),(0,[z28,z0,z2,z3,z4,z17,z6]),(0,[z89,z0,z1,z2,z3,z4,z93]),(0,[z89,z0,z1,z3,z4,z94,z6]),(0,[z0,z1,z2,z3,z41,z4,z6])],[(0,[z0,z1,z2,z95,z3,z4,z6]),(0,[z0,z1,z27,z3,z96,z4,z6]),(0,[z0,z1,z2,z3,z97,z4,z6]),(0,[z98,z1,z2,z3,z4,z47,z6]),(0,[z0,z1,z99,z2,z3,z4,z6]),(0,[z0,z2,z100,z3,z4,z17,z6]),(0,[z0,z1,z101,z2,z3,z4,z6]),(0,[z0,z1,z102,z2,z3,z4,z6])],[(0,[z0,z103,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z104,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z4,z6]),(0,[z0,z1,z2,z3,z105,z4,z6]),(0,[z9,z0,z33,z2,z3,z4,z6])],[(0,[z106,z1,z107,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z108]),(0,[z0,z1,z2,z109,z3,z4,z6]),(0,[z110,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z111]),(0,[z0,z1,z2,z3,z4,z112,z6]),(0,[z9,z0,z83,z2,z3,z4,z6]),(1,[z0,z113,z2,z3,z4,z6])]],
   [[(0,[z1,z2,z27,z3,z4,z48,z6]),(0,[z0,z1,z2,z114,z3,z4,z6]),(0,[z0,z1,z2,z115,z3,z4,z6])],[(0,[z0,z1,z107,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z116]),(0,[z9,z0,z1,z117,z2,z3,z4]),(0,[z0,z1,z2,z41,z4,z6,z118])],[(0,[z0,z1,z2,z27,z3,z4,z6]),(0,[z98,z0,z1,z2,z119,z4,z6]),(0,[z0,z1,z2,z3,z41,z4,z48]),(0,[z120,z0,z1,z2,z3,z35,z6])],[(0,[z121,z0,z1,z2,z3,z4,z6]),(0,[z89,z54,z1,z2,z3,z4,z6]),(0,[z89,z0,z1,z83,z3,z4,z6]),(0,[z0,z1,z122,z3,z96,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z123]),(0,[z0,z1,z2,z3,z4,z6,z124]),(1,[z1,z125,z2,z3,z4,z6]),(0,[z0,z1,z126,z117,z2,z3,z4]),(0,[z0,z1,z2,z20,z3,z35,z6]),(0,[z0,z1,z2,z127,z3,z6,z72])],[(0,[z0,z1,z2,z128,z3,z4,z6]),(0,[z0,z1,z129,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z48,z6]),(0,[z0,z2,z3,z4,z6,z130,z131]),(0,[z0,z1,z2,z3,z4,z6,z132]),(0,[z0,z1,z2,z7,z3,z133,z4])],[(0,[z0,z2,z3,z4,z134,z17,z6]),(0,[z0,z1,z2,z3,z135,z4,z6])],[(0,[z136,z0,z1,z2,z3,z4,z6]),(0,[z69,z0,z1,z2,z3,z78,z6]),(0,[z0,z1,z137,z2,z3,z78,z6]),(0,[z0,z1,z2,z3,z78,z6,z138]),(0,[z28,z0,z1,z2,z3,z4,z131]),(0,[z28,z0,z33,z1,z2,z3,z4]),(0,[z0,z139,z1,z2,z3,z4,z6]),(0,[z0,z140,z1,z2,z7,z4,z6]),(0,[z9,z0,z2,z3,z4,z6,z138])],[(0,[z9,z0,z141,z2,z3,z4,z6]),(0,[z0,z1,z142,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z143,z4,z6]),(0,[z0,z1,z16,z137,z3,z4,z6]),(0,[z0,z55,z1,z2,z3,z4,z6]),(1,[z0,z1,z43,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z144]),(0,[z0,z1,z145,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z146,z4]),(0,[z0,z1,z2,z3,z4,z6,z147]),(0,[z0,z1,z148,z126,z2,z3,z4])],[(0,[z149,z0,z1,z2,z3,z4,z6]),(0,[z150,z0,z1,z2,z3,z4,z6]),(1,[z0,z66,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z151,z4,z6]),(0,[z152,z0,z1,z2,z3,z4,z6]),(0,[z153,z9,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z154,z3,z4,z6]),(0,[z0,z1,z137,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z155,z4,z6]),(0,[z0,z1,z2,z3,z156,z4,z6]),(0,[z157,z1,z2,z3,z78,z4,z6]),(0,[z0,z1,z2,z3,z158,z4,z6]),(0,[z9,z0,z1,z2,z42,z3,z4]),(0,[z0,z1,z159,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z160,z6]),(0,[z161,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z162,z6]),(0,[z0,z1,z2,z3,z36,z6,z138])],[(0,[z0,z1,z2,z3,z163,z4,z6]),(0,[z0,z1,z2,z3,z164,z4,z6]),(0,[z9,z0,z2,z40,z3,z4,z6]),(0,[z0,z2,z3,z4,z17,z6,z165]),(0,[z0,z1,z148,z3,z4,z36,z6])],[(0,[z0,z1,z2,z3,z4,z6,z166])],[(0,[z167,z0,z1,z2,z3,z4,z6]),(0,[z120,z0,z1,z168,z3,z4,z6])],[(0,[z0,z1,z2,z3,z169,z4,z6]),(0,[z170,z0,z2,z3,z4,z6,z131]),(1,[z0,z1,z171,z3,z4,z6]),(0,[z9,z0,z126,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z172]),(1,[z0,z1,z148,z3,z4,z34]),(0,[z0,z1,z2,z173,z3,z4,z6])]],
   [[(0,[z85,z1,z2,z3,z4,z47,z6]),(0,[z0,z1,z2,z174,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z175,z6]),(0,[z176,z0,z52,z2,z3,z4,z6]),(0,[z177,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z178,z2,z3,z4,z6]),(0,[z0,z1,z148,z2,z127,z3,z4]),(0,[z0,z1,z179,z2,z3,z4,z6])],[(1,[z26,z1,z27,z3,z4,z6]),(0,[z0,z1,z180,z2,z3,z4,z6]),(0,[z9,z0,z181,z2,z3,z4,z6])],[(0,[z0,z1,z182,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z183,z6]),(0,[z0,z1,z2,z3,z184,z4,z6]),(0,[z185,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z186,z2,z3,z6]),(0,[z0,z1,z187,z2,z3,z4,z6])],[(0,[z69,z0,z188,z2,z3,z4,z6]),(1,[z9,z0,z2,z3,z4,z6]),(1,[z64,z0,z2,z3,z4,z6])],[(0,[z21,z0,z1,z2,z3,z4,z189]),(0,[z190,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z117,z2,z3,z4,z6]),(0,[z0,z113,z117,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z191,z4,z6])],[(1,[z192,z193,z2,z3,z4,z6]),(1,[z0,z1,z194,z2,z3,z4]),(0,[z0,z2,z195,z3,z4,z17,z6]),(0,[z0,z1,z2,z3,z4,z196,z6]),(0,[z197,z0,z1,z2,z3,z4,z6]),(1,[z0,z2,z3,z198,z4,z6]),(0,[z0,z1,z2,z40,z3,z4,z118])],[(0,[z0,z1,z2,z199,z3,z4,z6]),(0,[z0,z2,z3,z158,z4,z17,z6]),(0,[z63,z0,z2,z3,z96,z4,z6]),(0,[z0,z200,z1,z2,z3,z4,z6])],[(0,[z0,z2,z29,z3,z4,z17,z6]),(0,[z0,z1,z2,z201,z3,z4,z6]),(0,[z0,z1,z202,z2,z3,z4,z6]),(0,[z203,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z204,z4,z6]),(0,[z0,z1,z2,z42,z3,z4,z72])]],
   [[(0,[z0,z1,z2,z205,z3,z4,z6]),(0,[z0,z2,z3,z53,z4,z23,z6]),(0,[z0,z1,z2,z3,z4,z206,z6]),(0,[z0,z1,z2,z3,z207,z4,z6])],[(0,[z0,z1,z2,z3,z4,z131,z118]),(0,[z0,z1,z99,z2,z195,z3,z4]),(0,[z89,z208,z1,z2,z3,z4,z6]),(0,[z37,z1,z2,z3,z56,z4,z6])],[(0,[z0,z1,z2,z3,z209,z4,z6]),(0,[z0,z1,z2,z3,z210,z4,z6]),(0,[z0,z1,z211,z2,z3,z4,z6]),(0,[z0,z1,z212,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z213,z118])],[(1,[z0,z33,z2,z3,z4,z17]),(0,[z0,z1,z2,z3,z4,z6,z214]),(0,[z0,z1,z215,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z216,z4,z6]),(0,[z14,z1,z2,z3,z4,z48,z6]),(0,[z0,z1,z2,z3,z4,z217,z6])],[(0,[z218,z0,z1,z2,z3,z4,z6]),(0,[z106,z0,z1,z2,z3,z4,z219]),(0,[z21,z28,z1,z2,z3,z4,z6]),(0,[z220,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z221,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z222,z6])],[(0,[z157,z1,z193,z2,z3,z4,z6]),(0,[z0,z1,z2,z223,z3,z4,z6]),(0,[z224,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z83,z122,z3,z4,z6])],[(0,[z225,z0,z1,z2,z3,z4,z6]),(0,[z226,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z227,z3,z4,z6]),(1,[z0,z52,z2,z3,z53,z6]),(0,[z0,z1,z2,z3,z4,z6,z228])],[(0,[z0,z1,z2,z229,z3,z4,z6]),(1,[z0,z1,z2,z3,z230,z6]),(0,[z0,z2,z3,z41,z4,z17,z6]),(0,[z0,z1,z2,z3,z231,z4,z6]),(0,[z0,z1,z232,z2,z3,z4,z6]),(1,[z0,z1,z233,z3,z4,z6])],[(0,[z234,z0,z1,z2,z3,z4,z6]),(0,[z1,z107,z2,z27,z3,z4,z6]),(0,[z235,z0,z1,z2,z3,z4,z6]),(0,[z9,z0,z1,z148,z2,z3,z4])],[(0,[z0,z1,z2,z236,z3,z4,z6]),(0,[z0,z1,z117,z3,z4,z94,z6]),(0,[z0,z1,z237,z3,z4,z6,z118])],[(0,[z0,z1,z2,z3,z238,z4,z6]),(0,[z9,z0,z148,z2,z3,z4,z6]),(0,[z226,z1,z2,z3,z96,z4,z6]),(1,[z0,z1,z2,z20,z204,z6]),(0,[z0,z1,z2,z3,z4,z239,z6]),(1,[z0,z1,z2,z42,z127,z3])],[(0,[z240,z0,z1,z2,z3,z4,z6]),(0,[z26,z1,z2,z3,z4,z47,z6]),(0,[z63,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z94,z118]),(0,[z0,z1,z2,z241,z3,z4,z6])],[(0,[z242,z0,z1,z2,z3,z4,z6]),(0,[z0,z243,z181,z2,z3,z4,z6]),(0,[z157,z0,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z244,z3,z4,z6]),(0,[z0,z1,z2,z127,z3,z41,z4])],[(0,[z192,z0,z1,z2,z3,z245,z6]),(0,[z85,z0,z193,z2,z3,z4,z6]),(0,[z0,z1,z246,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z87,z4,z6]),(1,[z0,z247,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z248])]],
   [[(0,[z106,z98,z1,z2,z3,z4,z6]),(0,[z21,z1,z107,z2,z3,z4,z6]),(0,[z176,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z249,z4,z6]),(0,[z0,z1,z2,z3,z4,z250,z6]),(0,[z120,z0,z251,z2,z3,z4,z6])],[(0,[z9,z0,z2,z3,z4,z6,z131]),(0,[z9,z0,z2,z3,z4,z6,z118]),(0,[z0,z1,z2,z252,z3,z4,z6]),(0,[z0,z126,z2,z3,z4,z17,z6]),(0,[z253,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z53,z78,z6]),(0,[z0,z1,z2,z254,z3,z4,z6]),(0,[z28,z0,z1,z2,z3,z4,z6]),(0,[z0,z140,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z53,z4,z17,z6])],[(0,[z0,z2,z195,z3,z8,z4,z6]),(0,[z255,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z256,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z257,z6]),(0,[z14,z0,z139,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z35,z56,z6]),(0,[z0,z1,z2,z42,z127,z3,z6]),(0,[z0,z1,z258,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z259,z4,z6]),(0,[z28,z1,z2,z3,z4,z6,z131]),(0,[z0,z1,z148,z2,z3,z4,z131]),(0,[z260,z1,z2,z3,z4,z6,z118])],[(0,[z0,z1,z2,z3,z4,z261,z6]),(0,[z28,z157,z1,z2,z3,z4,z6]),(0,[z176,z0,z1,z195,z3,z4,z6]),(0,[z0,z1,z126,z2,z41,z4,z6])],[(0,[z0,z1,z2,z3,z262,z4,z6]),(0,[z98,z0,z2,z3,z4,z17,z6]),(1,[z0,z2,z3,z4,z17,z6]),(0,[z9,z0,z16,z2,z3,z4,z6])]],
   [[(0,[z176,z0,z2,z7,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z263])],[(0,[z28,z0,z1,z2,z3,z4,z48]),(0,[z0,z1,z2,z3,z264,z4,z6])],[(0,[z9,z0,z193,z2,z3,z4,z6]),(0,[z9,z0,z2,z29,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z265]),(0,[z0,z1,z2,z266,z3,z4,z6]),(0,[z267,z0,z1,z2,z3,z4,z6]),(0,[z0,z140,z2,z7,z3,z4,z6]),(0,[z9,z9,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z35,z4,z17,z6])],[(0,[z268,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z269,z6]),(0,[z0,z1,z2,z3,z133,z4,z6]),(0,[z120,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z270,z4,z6]),(0,[z0,z1,z2,z271,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z47,z6]),(0,[z14,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z272,z3,z4,z23]),(0,[z0,z1,z2,z3,z4,z6,z273])],[(0,[z0,z1,z2,z100,z3,z4,z6]),(0,[z89,z0,z1,z2,z3,z274,z6])],[(0,[z0,z1,z2,z3,z4,z6,z275]),(0,[z0,z1,z2,z3,z276,z4,z6]),(0,[z9,z0,z2,z122,z3,z4,z6])],[(1,[z0,z141,z181,z3,z4,z6]),(0,[z0,z2,z3,z96,z4,z17,z6]),(0,[z0,z1,z2,z3,z4,z277,z6]),(0,[z278,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z14,z0,z1,z279,z3,z4,z6]),(0,[z176,z0,z2,z195,z3,z4,z6]),(0,[z9,z0,z1,z2,z3,z41,z4]),(0,[z0,z1,z2,z3,z4,z6,z280]),(0,[z0,z1,z2,z281,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z245,z6]),(0,[z282,z0,z1,z2,z3,z4,z6]),(1,[z9,z0,z2,z3,z35,z4]),(0,[z0,z83,z2,z3,z4,z17,z6]),(0,[z0,z1,z283,z2,z3,z4,z6]),(1,[z0,z1,z168,z3,z4,z6]),(1,[z284,z1,z2,z3,z4,z6])],[(0,[z285,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z286,z6]),(0,[z0,z1,z188,z2,z3,z4,z6]),(0,[z28,z9,z0,z1,z2,z3,z4]),(0,[z0,z140,z2,z195,z3,z4,z6]),(0,[z287,z9,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z56,z198,z4,z6]),(1,[z120,z0,z1,z2,z6,z138]),(0,[z0,z1,z126,z2,z3,z41,z4])],[(0,[z0,z1,z2,z3,z4,z6,z288]),(0,[z0,z1,z2,z3,z4,z6,z289]),(0,[z0,z1,z2,z3,z4,z6,z290]),(1,[z0,z1,z2,z3,z4,z291]),(1,[z0,z1,z2,z3,z292,z6]),(0,[z89,z0,z1,z2,z96,z4,z6]),(0,[z0,z1,z125,z2,z3,z4,z6])],[(0,[z26,z9,z0,z2,z3,z4,z6]),(0,[z0,z293,z1,z2,z3,z4,z6]),(0,[z0,z141,z1,z181,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z23,z6]),(0,[z120,z294,z1,z2,z3,z4,z6]),(0,[z120,z0,z1,z2,z3,z4,z295]),(0,[z296,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z297,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z119,z4,z6]),(1,[z170,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z298,z4,z6]),(0,[z299,z0,z1,z2,z3,z4,z6])],[(0,[z0,z141,z181,z2,z3,z4,z6]),(0,[z9,z0,z2,z127,z3,z4,z6]),(0,[z0,z1,z24,z2,z3,z4,z6]),(0,[z0,z1,z300,z2,z3,z4,z6])],[(0,[z301,z0,z1,z2,z3,z4,z6]),(0,[z106,z0,z66,z2,z3,z4,z6]),(0,[z302,z0,z1,z2,z3,z4,z6]),(1,[z0,z303,z2,z3,z4,z6]),(0,[z69,z0,z1,z2,z3,z47,z6]),(0,[z0,z1,z137,z2,z3,z47,z6]),(1,[z0,z304,z2,z3,z4,z6]),(0,[z305,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z306,z6]),(0,[z294,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z35,z4,z6])]],
   [[(0,[z0,z1,z307,z2,z3,z4,z6]),(0,[z0,z1,z2,z195,z3,z4,z6]),(0,[z0,z33,z1,z2,z3,z4,z308]),(0,[z0,z1,z2,z42,z127,z3,z4])],[(0,[z309,z0,z1,z2,z3,z4,z6]),(0,[z310,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z16,z3,z56,z4,z6]),(0,[z0,z1,z3,z4,z6,z280,z118]),(0,[z0,z1,z311,z42,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z312,z6]),(0,[z0,z1,z2,z3,z4,z313,z6]),(0,[z9,z0,z2,z3,z4,z36,z6]),(0,[z0,z2,z3,z204,z4,z17,z6]),(0,[z0,z1,z2,z3,z4,z6,z314]),(0,[z0,z1,z2,z3,z4,z6,z315]),(0,[z0,z1,z2,z3,z25,z6,z118])],[(0,[z85,z0,z2,z3,z4,z17,z6]),(1,[z0,z1,z316,z3,z4,z6]),(0,[z0,z181,z2,z7,z3,z4,z6]),(0,[z317,z0,z2,z3,z4,z17,z6]),(0,[z89,z0,z1,z2,z3,z292,z6]),(0,[z0,z1,z16,z3,z96,z4,z6]),(0,[z0,z1,z148,z122,z3,z4,z6]),(1,[z1,z2,z3,z318,z4,z6]),(0,[z120,z319,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z320,z6]),(0,[z0,z33,z1,z2,z42,z3,z4]),(0,[z0,z1,z2,z3,z4,z321,z6])],[(0,[z0,z1,z2,z322,z3,z4,z6]),(1,[z0,z1,z16,z3,z56,z6])],[(0,[z98,z0,z1,z2,z29,z4,z6]),(0,[z0,z1,z2,z3,z4,z323,z6]),(0,[z0,z1,z2,z3,z4,z6,z308]),(0,[z0,z2,z3,z4,z17,z6,z324]),(0,[z0,z1,z2,z3,z56,z204,z6])],[(0,[z325,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z326,z2,z3,z4,z6]),(1,[z0,z2,z3,z4,z6,z213]),(0,[z0,z1,z2,z127,z3,z4,z118])]],
   [[(0,[z327,z0,z1,z2,z3,z4,z6]),(0,[z328,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z329,z6]),(1,[z260,z1,z2,z3,z4,z6]),(1,[z278,z0,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z330]),(0,[z0,z1,z2,z331,z3,z4,z6]),(0,[z0,z208,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z94,z6]),(0,[z0,z1,z2,z3,z41,z4,z34])],[(0,[z192,z0,z243,z2,z3,z4,z6]),(0,[z0,z1,z2,z332,z3,z4,z6]),(0,[z0,z2,z3,z8,z4,z23,z6]),(0,[z0,z1,z83,z2,z122,z4,z6]),(0,[z0,z1,z333,z2,z3,z4,z6]),(0,[z0,z334,z126,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z78,z4,z6]),(1,[z0,z2,z3,z4,z6,z130]),(0,[z0,z181,z2,z195,z3,z4,z6]),(0,[z0,z1,z186,z2,z3,z4,z6]),(0,[z0,z1,z148,z16,z3,z4,z6])],[(0,[z21,z0,z1,z335,z3,z4,z6]),(0,[z0,z1,z2,z3,z3,z4,z6]),(0,[z0,z1,z2,z336,z3,z4,z6]),(0,[z0,z1,z233,z2,z3,z4,z6]),(0,[z120,z0,z1,z2,z20,z4,z6])],[(0,[z0,z1,z279,z2,z3,z4,z6]),(0,[z9,z0,z2,z337,z3,z4,z6]),(0,[z89,z0,z1,z3,z96,z4,z6])],[(0,[z0,z1,z338,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z339,z4,z6]),(0,[z340,z0,z1,z2,z3,z4,z6]),(0,[z0,z107,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z341,z3,z4,z6]),(0,[z0,z1,z342,z2,z3,z4,z6]),(1,[z343,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z17,z6]),(0,[z0,z1,z344,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z34]),(0,[z0,z1,z2,z3,z41,z4,z72])],[(0,[z0,z1,z194,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z345,z6]),(0,[z0,z1,z2,z3,z4,z346,z6]),(1,[z9,z0,z2,z3,z4,z17]),(0,[z0,z1,z3,z4,z94,z6,z34]),(0,[z0,z347,z1,z2,z3,z4,z6])]],
   [[(0,[z26,z1,z2,z29,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z348,z6]),(0,[z0,z1,z2,z3,z4,z134,z6]),(0,[z0,z2,z3,z4,z94,z17,z6]),(0,[z0,z1,z2,z349,z3,z96,z4]),(0,[z0,z1,z2,z3,z4,z6,z350])],[(0,[z0,z243,z2,z3,z4,z23,z6]),(0,[z21,z98,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z351,z4,z6]),(0,[z0,z1,z2,z3,z352,z4,z6]),(0,[z0,z1,z2,z3,z4,z39,z6])],[(0,[z0,z1,z2,z3,z353,z4,z6])],[(0,[z0,z1,z2,z3,z4,z354,z6]),(0,[z0,z1,z107,z3,z4,z94,z6]),(0,[z1,z2,z3,z119,z4,z47,z6]),(0,[z0,z2,z3,z4,z17,z6,z355]),(0,[z0,z1,z16,z2,z3,z36,z6]),(1,[z0,z251,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z72])],[(0,[z26,z0,z1,z107,z3,z4,z6]),(0,[z1,z107,z2,z3,z4,z47,z6]),(0,[z153,z0,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z42,z3,z4,z6]),(0,[z0,z2,z3,z56,z4,z17,z6]),(0,[z0,z1,z2,z3,z356,z4,z6]),(0,[z0,z1,z2,z3,z56,z6,z138]),(0,[z0,z1,z148,z2,z40,z3,z4]),(0,[z1,z117,z125,z2,z3,z4,z6]),(0,[z0,z357,z1,z2,z3,z4,z6])],[(0,[z157,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z358,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z359]),(0,[z360,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z361,z4,z6]),(0,[z0,z362,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z363,z3,z4,z6]),(0,[z10,z0,z2,z3,z4,z23,z6]),(0,[z287,z0,z2,z3,z4,z17,z6])],[(0,[z9,z192,z0,z2,z3,z4,z6]),(0,[z0,z1,z194,z193,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z364,z6]),(0,[z0,z1,z2,z365,z3,z4,z6]),(0,[z0,z1,z117,z2,z3,z366,z6]),(0,[z0,z1,z2,z3,z4,z6,z74]),(0,[z0,z1,z2,z3,z4,z367,z6])]],
   [[(0,[z26,z0,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z3,z368,z4,z6]),(1,[z21,z1,z2,z119,z4,z6]),(0,[z0,z1,z148,z2,z3,z4,z48]),(0,[z369,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z17,z6,z370]),(0,[z371,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z127,z3,z56,z6]),(0,[z64,z0,z2,z3,z4,z6,z34]),(0,[z120,z0,z187,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z372,z4,z6]),(0,[z0,z1,z2,z3,z373,z4,z6]),(0,[z9,z157,z0,z2,z3,z4,z6]),(1,[z9,z0,z2,z3,z4,z308]),(0,[z9,z0,z1,z2,z3,z4,z118]),(0,[z0,z1,z2,z3,z374,z4,z6])],[(0,[z0,z1,z2,z375,z3,z4,z6]),(1,[z282,z1,z2,z3,z4,z6]),(0,[z0,z1,z148,z2,z3,z4,z94])],[(0,[z0,z1,z2,z3,z4,z6,z376]),(0,[z0,z1,z2,z3,z377,z4,z6]),(0,[z9,z0,z140,z2,z3,z4,z6]),(0,[z0,z378,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z379,z3,z4,z6]),(1,[z89,z0,z1,z96,z4,z6]),(0,[z380,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z381]),(0,[z120,z0,z1,z16,z2,z3,z6]),(0,[z0,z1,z2,z20,z3,z204,z6]),(0,[z0,z1,z126,z2,z3,z4,z118]),(0,[z0,z1,z382,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z383,z4,z6]),(0,[z0,z2,z3,z8,z4,z17,z6]),(0,[z0,z33,z1,z148,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z93,z6]),(0,[z0,z1,z384,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z385,z6]),(0,[z120,z0,z1,z2,z4,z6,z138]),(0,[z0,z1,z2,z43,z3,z4,z6])],[(0,[z192,z0,z193,z2,z3,z4,z6]),(0,[z98,z0,z1,z2,z3,z4,z6]),(0,[z21,z0,z1,z2,z3,z4,z108]),(0,[z0,z1,z2,z3,z4,z6,z108]),(0,[z386,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z387]),(1,[z0,z1,z2,z3,z15,z6]),(0,[z0,z1,z388,z2,z3,z4,z6]),(0,[z89,z9,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z17,z6,z138]),(0,[z0,z1,z2,z3,z4,z6,z324]),(0,[z389,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z56,z318,z4,z6]),(0,[z0,z1,z2,z3,z366,z4,z6]),(0,[z390,z0,z1,z2,z3,z4,z6])],[(0,[z21,z0,z1,z316,z3,z4,z6]),(0,[z0,z391,z1,z2,z3,z4,z6])]],
   [[(0,[z60,z0,z1,z2,z8,z4,z6]),(0,[z0,z392,z1,z2,z3,z4,z6]),(0,[z393,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z394])],[(0,[z106,z0,z1,z107,z3,z4,z6]),(0,[z0,z1,z148,z107,z3,z4,z6]),(0,[z21,z0,z1,z2,z119,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z395]),(0,[z0,z1,z2,z3,z198,z4,z6])],[(0,[z0,z1,z2,z127,z3,z36,z6]),(0,[z0,z1,z2,z3,z396,z4,z6]),(0,[z0,z1,z117,z2,z3,z4,z34]),(1,[z0,z19,z2,z3,z4,z6])],[(0,[z0,z243,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z3,z53,z47,z6]),(0,[z170,z0,z1,z2,z3,z4,z6]),(0,[z397,z9,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z17,z17,z6]),(0,[z398,z0,z1,z2,z3,z4,z6])],[(0,[z69,z1,z2,z3,z4,z47,z6]),(0,[z0,z1,z2,z3,z4,z6,z399]),(0,[z9,z0,z2,z3,z8,z4,z6]),(0,[z0,z1,z16,z2,z20,z3,z6]),(0,[z0,z1,z2,z3,z4,z400,z6])],[(0,[z0,z1,z2,z401,z3,z4,z6]),(0,[z21,z26,z1,z2,z3,z4,z6]),(0,[z106,z0,z2,z3,z4,z17,z6]),(0,[z0,z1,z402,z2,z3,z4,z6]),(1,[z0,z1,z403,z2,z3,z4]),(0,[z0,z1,z2,z3,z404,z4,z6]),(0,[z9,z0,z52,z2,z3,z4,z6]),(1,[z1,z2,z3,z405,z4,z6])],[(0,[z406,z0,z1,z2,z3,z4,z6]),(0,[z407,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z117,z3,z4,z94]),(0,[z0,z408,z1,z2,z3,z4,z6]),(1,[z0,z409,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z216,z6]),(0,[z0,z193,z2,z3,z4,z23,z6]),(0,[z410,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z27,z3,z4,z94,z6]),(0,[z0,z1,z2,z3,z4,z6,z165]),(0,[z0,z1,z2,z3,z4,z411,z6]),(0,[z0,z2,z3,z4,z6,z412,z34]),(0,[z0,z1,z117,z2,z3,z39,z6]),(0,[z0,z1,z117,z2,z3,z4,z72]),(0,[z413,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z414,z0,z1,z2,z3,z4,z6]),(0,[z415,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z416,z4,z6]),(0,[z417,z0,z1,z2,z3,z4,z6]),(0,[z10,z0,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z3,z4,z6,z418]),(1,[z0,z2,z3,z4,z6,z65]),(0,[z0,z409,z2,z42,z3,z4,z6])],[(1,[z176,z0,z195,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z419,z6])],[(0,[z0,z1,z2,z420,z3,z4,z6]),(1,[z0,z421,z2,z3,z4,z6]),(0,[z98,z1,z2,z29,z3,z4,z6]),(0,[z422,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z42,z281,z3,z4,z6])],[(0,[z423,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z424,z3,z4,z6]),(0,[z425,z0,z1,z2,z3,z4,z6]),(1,[z60,z0,z2,z8,z4,z6]),(0,[z0,z1,z2,z3,z426,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z355]),(0,[z0,z1,z2,z127,z3,z4,z6])],[(0,[z28,z106,z1,z2,z3,z4,z6]),(0,[z157,z1,z2,z3,z119,z4,z6]),(0,[z60,z0,z181,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z56,z4,z6]),(0,[z0,z137,z2,z3,z4,z17,z6])],[(0,[z0,z2,z27,z3,z4,z17,z6]),(1,[z106,z1,z107,z3,z4,z6]),(0,[z0,z1,z2,z3,z427,z4,z6]),(1,[z0,z1,z2,z3,z133,z4]),(0,[z0,z1,z2,z428,z3,z4,z6]),(0,[z260,z0,z1,z2,z3,z4,z6])],[(0,[z85,z243,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z429]),(0,[z0,z1,z2,z3,z4,z430,z6]),(0,[z9,z0,z2,z3,z96,z4,z6]),(0,[z0,z1,z122,z3,z4,z94,z6]),(0,[z0,z1,z431,z2,z3,z4,z6])],[(0,[z0,z1,z2,z432,z3,z4,z6]),(0,[z433,z0,z1,z2,z3,z4,z6]),(0,[z176,z0,z141,z2,z3,z4,z6]),(0,[z0,z140,z1,z2,z8,z4,z6]),(0,[z0,z1,z83,z2,z3,z4,z6]),(1,[z390,z0,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z434,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z370])],[(0,[z0,z1,z2,z3,z4,z189,z6]),(0,[z0,z1,z2,z435,z3,z4,z6]),(0,[z0,z1,z2,z436,z3,z4,z6]),(1,[z0,z2,z115,z3,z4,z6])],[(0,[z85,z0,z1,z2,z3,z4,z6]),(0,[z192,z1,z193,z2,z3,z4,z6]),(0,[z0,z437,z1,z2,z3,z4,z6]),(0,[z21,z9,z0,z2,z3,z4,z6]),(0,[z0,z1,z403,z2,z3,z4,z6]),(0,[z0,z1,z438,z2,z3,z4,z6]),(0,[z0,z33,z1,z2,z3,z41,z4]),(0,[z317,z0,z1,z2,z3,z4,z6]),(0,[z89,z0,z247,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z439])],[(0,[z0,z1,z2,z3,z4,z440,z6]),(0,[z0,z1,z2,z127,z20,z3,z6]),(0,[z0,z1,z2,z3,z441,z4,z6])],[(0,[z442,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z122,z3,z4,z17,z6]),(0,[z0,z1,z2,z3,z443,z4,z6]),(0,[z0,z1,z444,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z445,z4,z6]),(0,[z0,z1,z2,z3,z446,z4,z6])],[(0,[z85,z157,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z356,z96,z6]),(0,[z0,z1,z2,z3,z4,z6,z138])],[(0,[z0,z1,z2,z3,z4,z447,z6]),(0,[z176,z0,z1,z181,z3,z4,z6]),(1,[z0,z1,z2,z349,z3,z4]),(0,[z448,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z449,z4,z6])]],
   [[(0,[z450,z0,z1,z2,z3,z4,z6]),(0,[z136,z9,z0,z2,z3,z4,z6])],[(0,[z0,z193,z2,z3,z4,z17,z6]),(0,[z0,z243,z2,z3,z8,z4,z6]),(0,[z0,z1,z2,z3,z146,z4,z23]),(0,[z0,z1,z2,z451,z3,z4,z6])],[(0,[z192,z0,z2,z3,z4,z17,z6]),(0,[z0,z243,z52,z2,z3,z4,z6]),(0,[z0,z1,z83,z27,z3,z4,z6]),(0,[z0,z1,z2,z452,z3,z4,z6]),(0,[z9,z0,z2,z3,z53,z4,z6]),(0,[z0,z1,z2,z453,z3,z4,z6]),(0,[z454,z0,z2,z3,z4,z17,z6]),(0,[z89,z0,z2,z3,z4,z17,z6]),(1,[z0,z1,z137,z3,z36,z6]),(0,[z0,z1,z2,z3,z455,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z456])],[(0,[z457,z0,z1,z2,z3,z4,z6]),(0,[z0,z141,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z3,z318,z4,z6])],[(1,[z0,z458,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z459,z6]),(0,[z0,z1,z2,z3,z460,z4,z6]),(0,[z0,z1,z2,z3,z461,z4,z6]),(0,[z0,z1,z2,z462,z3,z4,z6]),(0,[z0,z1,z2,z40,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z463,z6]),(0,[z0,z1,z2,z464,z3,z4,z6]),(0,[z0,z1,z465,z2,z3,z4,z6]),(0,[z9,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z45,z96,z4,z6]),(1,[z0,z1,z2,z40,z4,z118])],[(1,[z0,z1,z2,z3,z368,z6]),(0,[z0,z1,z2,z3,z230,z4,z6]),(0,[z0,z1,z2,z3,z466,z4,z6]),(0,[z0,z33,z1,z117,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z467,z6]),(0,[z0,z1,z2,z3,z222,z6,z118])],[(0,[z0,z1,z2,z468,z3,z4,z6]),(0,[z1,z193,z2,z3,z4,z47,z6]),(0,[z0,z193,z181,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z219,z6]),(0,[z1,z107,z2,z29,z3,z4,z6]),(0,[z0,z1,z2,z3,z35,z78,z6]),(0,[z0,z1,z2,z3,z469,z4,z6]),(0,[z0,z1,z470,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z274,z4,z6]),(0,[z0,z1,z126,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z471,z4,z6]),(0,[z0,z1,z2,z3,z472,z4,z6])]],
   [[(0,[z0,z1,z2,z473,z3,z4,z6]),(0,[z157,z1,z2,z3,z4,z48,z6]),(0,[z0,z251,z1,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z17,z6,z131]),(0,[z0,z1,z474,z2,z3,z4,z6]),(0,[z0,z1,z181,z2,z3,z4,z6]),(0,[z9,z0,z2,z20,z3,z4,z6]),(0,[z0,z2,z3,z4,z17,z6,z118]),(0,[z0,z1,z137,z3,z4,z36,z6]),(0,[z0,z1,z237,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z475]),(0,[z476,z0,z1,z2,z3,z4,z6]),(0,[z0,z477,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z154,z3,z96,z4]),(0,[z0,z1,z2,z3,z4,z478,z6])],[(0,[z0,z1,z2,z479,z3,z4,z6]),(0,[z0,z1,z2,z480,z3,z4,z6]),(1,[z0,z187,z2,z3,z4,z6])],[(0,[z0,z1,z481,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z482,z4,z6]),(0,[z0,z1,z2,z3,z483,z4,z6]),(0,[z89,z0,z1,z2,z122,z4,z6]),(0,[z0,z1,z2,z3,z45,z4,z6]),(0,[z484,z0,z1,z2,z3,z4,z6])],[(0,[z287,z0,z1,z2,z3,z4,z6]),(0,[z485,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z486]),(0,[z0,z1,z2,z487,z3,z4,z6])],[(0,[z176,z0,z243,z2,z3,z4,z6]),(0,[z0,z1,z2,z335,z3,z4,z6]),(0,[z488,z0,z1,z2,z3,z4,z6]),(0,[z0,z343,z1,z2,z3,z4,z6])],[(0,[z26,z0,z1,z2,z3,z4,z6]),(1,[z9,z14,z0,z2,z3,z4]),(0,[z0,z1,z2,z489,z3,z4,z6]),(0,[z10,z343,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z490,z4,z6])]],
   [[(0,[z243,z1,z193,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z491,z4,z6]),(0,[z0,z141,z140,z2,z3,z4,z6]),(0,[z10,z0,z1,z2,z3,z23,z6]),(0,[z0,z33,z2,z3,z4,z17,z6]),(0,[z0,z492,z1,z2,z3,z4,z6])],[(0,[z493,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z494]),(0,[z0,z1,z2,z495,z3,z4,z6]),(0,[z0,z1,z2,z496,z3,z4,z6])],[(0,[z0,z497,z1,z2,z3,z4,z6]),(0,[z0,z117,z2,z3,z4,z17,z6]),(0,[z120,z0,z1,z2,z3,z4,z74])],[(0,[z0,z1,z498,z2,z3,z4,z6]),(0,[z26,z157,z1,z2,z3,z4,z6]),(0,[z0,z1,z499,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z41,z4,z6])],[(0,[z0,z1,z2,z3,z4,z500,z6]),(0,[z501,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z16,z2,z3,z56,z6])],[(0,[z0,z52,z181,z2,z3,z4,z6]),(0,[z60,z9,z0,z2,z3,z4,z6]),(0,[z502,z0,z1,z2,z3,z4,z6]),(0,[z503,z0,z1,z2,z3,z4,z6])],[(0,[z21,z0,z2,z3,z4,z17,z6])],[(0,[z504,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z505,z6]),(0,[z0,z1,z403,z2,z195,z3,z4]),(0,[z0,z1,z2,z272,z3,z4,z6])]],
   [[(0,[z0,z2,z3,z119,z4,z17,z6]),(0,[z0,z1,z2,z3,z204,z47,z6]),(0,[z9,z0,z2,z3,z4,z6,z6]),(0,[z0,z465,z2,z3,z4,z17,z6]),(0,[z0,z1,z117,z2,z127,z3,z4]),(0,[z0,z1,z2,z3,z4,z506,z6])],[(0,[z192,z85,z1,z2,z3,z4,z6]),(0,[z0,z141,z2,z3,z8,z4,z6]),(0,[z0,z1,z507,z2,z3,z4,z6]),(0,[z0,z1,z2,z127,z3,z35,z4]),(0,[z0,z409,z1,z2,z3,z4,z6])],[(0,[z0,z243,z1,z2,z3,z4,z6]),(0,[z26,z0,z1,z27,z3,z4,z6]),(0,[z0,z1,z2,z3,z508,z4,z6]),(0,[z0,z1,z509,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z5,z6]),(0,[z10,z282,z1,z2,z3,z4,z6]),(0,[z0,z33,z1,z2,z3,z4,z118]),(0,[z0,z1,z148,z117,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z510]),(0,[z0,z1,z2,z3,z4,z6,z213]),(0,[z0,z1,z2,z42,z3,z35,z6])],[(0,[z106,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z511,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z48,z6]),(0,[z0,z1,z148,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z35,z6,z72]),(0,[z0,z1,z2,z512,z3,z4,z6])],[(0,[z0,z1,z513,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z514,z6]),(0,[z157,z0,z1,z2,z3,z78,z6]),(0,[z0,z1,z2,z3,z4,z6,z515]),(0,[z0,z1,z2,z516,z3,z4,z6])],[(0,[z0,z1,z517,z2,z3,z4,z6]),(0,[z28,z1,z2,z27,z3,z4,z6]),(0,[z1,z2,z29,z3,z119,z4,z6]),(0,[z518,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z519,z4,z6]),(0,[z0,z2,z199,z3,z4,z17,z6]),(0,[z0,z1,z2,z3,z520,z4,z6]),(0,[z521,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z522,z4,z6])],[(0,[z9,z106,z0,z2,z3,z4,z6]),(1,[z0,z46,z2,z3,z4,z6]),(1,[z98,z1,z2,z29,z4,z6]),(0,[z523,z0,z1,z2,z3,z4,z6]),(0,[z69,z0,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z3,z4,z6,z130]),(1,[z9,z0,z117,z2,z3,z4]),(1,[z0,z2,z3,z4,z6,z412])]],
   [[(0,[z524,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z525,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z292,z6])],[(0,[z526,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z131]),(1,[z0,z139,z2,z3,z4,z6]),(0,[z527,z9,z0,z2,z3,z4,z6]),(0,[z9,z0,z137,z2,z3,z4,z6]),(0,[z90,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z118])],[(0,[z176,z0,z193,z2,z3,z4,z6]),(0,[z0,z1,z528,z2,z3,z4,z6]),(1,[z28,z1,z2,z3,z4,z131]),(0,[z60,z176,z0,z2,z3,z4,z6]),(0,[z529,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z291]),(0,[z0,z1,z3,z96,z4,z36,z6])],[(1,[z0,z1,z2,z3,z67,z6]),(0,[z0,z1,z2,z530,z3,z4,z6]),(0,[z0,z1,z531,z2,z3,z4,z6]),(0,[z0,z61,z1,z2,z3,z4,z6]),(0,[z120,z0,z1,z2,z127,z3,z6])],[(0,[z0,z140,z193,z2,z3,z4,z6]),(0,[z0,z1,z16,z2,z3,z78,z6]),(0,[z9,z14,z0,z2,z3,z4,z6]),(1,[z0,z1,z311,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z532]),(0,[z0,z1,z2,z3,z4,z48,z118]),(0,[z120,z0,z1,z2,z3,z204,z6])],[(0,[z0,z1,z107,z83,z3,z4,z6]),(1,[z0,z140,z2,z7,z4,z6]),(0,[z0,z2,z127,z3,z4,z17,z6])],[(0,[z0,z1,z148,z27,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z533]),(0,[z0,z1,z16,z2,z3,z4,z6]),(0,[z0,z1,z2,z534,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z535,z6]),(1,[z0,z1,z2,z536,z3,z4]),(0,[z0,z1,z537,z2,z3,z4,z6])]],
   [[(0,[z106,z0,z421,z2,z3,z4,z6]),(0,[z538,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z539,z3,z4,z6]),(1,[z9,z0,z2,z42,z3,z4]),(0,[z0,z1,z2,z3,z222,z4,z6])],[(1,[z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z316,z2,z3,z4,z6]),(0,[z540,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z193,z2,z3,z4,z6]),(0,[z0,z1,z2,z29,z3,z4,z6]),(1,[z157,z1,z2,z3,z78,z6]),(0,[z14,z0,z1,z171,z3,z4,z6])],[(0,[z9,z0,z1,z2,z3,z35,z4]),(0,[z0,z2,z42,z3,z4,z17,z6]),(0,[z0,z1,z2,z3,z541,z4,z6])],[(1,[z85,z243,z2,z3,z4,z6]),(0,[z542,z0,z1,z2,z3,z4,z6]),(0,[z0,z543,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z544,z3,z4,z6]),(0,[z176,z0,z2,z3,z4,z23,z6]),(0,[z0,z1,z2,z3,z545,z4,z6]),(0,[z9,z0,z117,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z546])],[(0,[z0,z1,z547,z2,z3,z4,z6]),(0,[z0,z1,z548,z2,z3,z4,z6]),(0,[z21,z0,z1,z2,z29,z4,z6]),(1,[z0,z1,z279,z3,z4,z6]),(0,[z0,z2,z3,z4,z17,z6,z6])],[(0,[z9,z98,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z47,z17,z6]),(0,[z549,z0,z1,z2,z3,z4,z6]),(0,[z0,z140,z2,z3,z4,z23,z6]),(0,[z0,z1,z550,z2,z3,z4,z6]),(0,[z0,z1,z2,z551,z3,z4,z6]),(0,[z0,z1,z2,z122,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z552,z6]),(0,[z69,z0,z303,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z553]),(0,[z0,z52,z1,z2,z3,z23,z6]),(0,[z9,z0,z2,z3,z204,z4,z6]),(0,[z554,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z25,z4,z6])]],
   [[(0,[z0,z1,z2,z171,z3,z4,z6]),(1,[z0,z1,z2,z154,z3,z4]),(0,[z0,z1,z148,z3,z4,z6,z34]),(0,[z0,z2,z3,z4,z6,z65,z72])],[(0,[z1,z2,z27,z3,z119,z4,z6]),(0,[z0,z2,z3,z4,z17,z48,z6]),(0,[z0,z1,z555,z2,z3,z4,z6]),(0,[z60,z0,z2,z3,z4,z17,z6]),(0,[z0,z1,z556,z2,z3,z4,z6]),(0,[z89,z0,z1,z2,z3,z4,z6])],[(0,[z557,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z558,z2,z3,z4,z6]),(0,[z1,z2,z29,z3,z4,z48,z6]),(0,[z0,z141,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z559,z6]),(0,[z0,z560,z1,z2,z3,z4,z6]),(1,[z294,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z295])],[(0,[z0,z1,z2,z3,z561,z4,z6]),(0,[z106,z1,z2,z3,z119,z4,z6]),(1,[z0,z188,z2,z3,z4,z6]),(0,[z0,z1,z2,z127,z3,z78,z6]),(0,[z562,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z62,z4,z6]),(0,[z120,z0,z1,z2,z3,z6,z138])],[(0,[z0,z1,z2,z3,z4,z563,z6]),(0,[z0,z1,z2,z3,z4,z564,z6]),(0,[z0,z1,z2,z3,z4,z6,z565]),(0,[z0,z1,z2,z3,z4,z23,z6]),(0,[z0,z1,z2,z20,z3,z6,z138])],[(0,[z0,z1,z2,z3,z119,z4,z6]),(0,[z0,z1,z117,z2,z3,z4,z131]),(0,[z0,z1,z2,z3,z4,z6,z566])],[(0,[z0,z52,z193,z2,z3,z4,z6]),(0,[z397,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z567]),(0,[z80,z9,z0,z2,z3,z4,z6]),(0,[z0,z1,z568,z2,z3,z4,z6]),(0,[z0,z1,z16,z3,z4,z94,z6]),(1,[z0,z1,z2,z3,z4,z166])],[(0,[z0,z1,z2,z536,z3,z4,z6]),(0,[z0,z1,z2,z3,z569,z4,z6]),(0,[z0,z1,z570,z2,z3,z4,z6])]],
   [[(0,[z0,z141,z1,z195,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z93]),(0,[z0,z1,z186,z2,z3,z96,z6]),(0,[z0,z1,z2,z536,z3,z56,z4])],[(0,[z571,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z572]),(0,[z301,z9,z0,z2,z3,z4,z6]),(1,[z319,z1,z2,z3,z4,z6])],[(0,[z192,z0,z1,z2,z3,z216,z6]),(0,[z0,z1,z2,z573,z3,z4,z6]),(0,[z0,z1,z574,z2,z3,z4,z6]),(0,[z0,z1,z575,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z36,z6]),(0,[z284,z1,z2,z42,z3,z4,z6])],[(0,[z576,z0,z1,z2,z3,z4,z6]),(1,[z577,z0,z1,z2,z3,z4]),(0,[z0,z243,z140,z2,z3,z4,z6]),(0,[z9,z0,z578,z2,z3,z4,z6]),(0,[z0,z1,z137,z2,z3,z56,z6]),(0,[z120,z0,z1,z233,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z579]),(0,[z28,z14,z1,z2,z3,z4,z6]),(0,[z14,z0,z1,z2,z3,z230,z6]),(0,[z10,z0,z1,z2,z3,z53,z6]),(0,[z0,z1,z2,z580,z3,z4,z6])],[(0,[z0,z1,z581,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z189]),(0,[z0,z1,z2,z3,z582,z4,z6]),(0,[z0,z1,z2,z3,z47,z23,z6]),(0,[z0,z1,z2,z3,z78,z204,z6])],[(0,[z0,z1,z421,z2,z3,z4,z6]),(0,[z0,z1,z2,z583,z3,z4,z6]),(0,[z176,z0,z2,z3,z4,z17,z6]),(0,[z60,z0,z140,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z354,z17,z6])],[(0,[z0,z1,z2,z584,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z585,z6]),(0,[z0,z586,z1,z2,z3,z4,z6]),(0,[z0,z181,z2,z3,z4,z23,z6]),(0,[z0,z33,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z56,z4,z36,z6]),(0,[z0,z1,z311,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z35,z47,z6]),(0,[z587,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z588,z2,z3,z4,z6]),(0,[z0,z140,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z589,z3,z4,z6]),(1,[z9,z0,z148,z2,z3,z4]),(1,[z54,z1,z2,z3,z4,z6]),(0,[z0,z590,z1,z2,z3,z4,z6]),(0,[z0,z334,z1,z2,z3,z4,z6])],[(0,[z591,z0,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z252,z3,z4,z6]),(0,[z9,z0,z1,z2,z3,z4,z17]),(0,[z0,z1,z2,z3,z4,z6,z592])],[],[(0,[z0,z1,z2,z3,z4,z15,z6]),(0,[z0,z1,z2,z3,z4,z6,z593]),(0,[z0,z1,z2,z3,z4,z6,z594])],[(0,[z0,z595,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z596,z3,z4,z6]),(0,[z0,z1,z2,z204,z4,z6,z138]),(0,[z0,z1,z2,z20,z204,z4,z6])],[(0,[z21,z0,z1,z2,z3,z4,z6]),(0,[z597,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z598,z4,z6]),(1,[z69,z1,z2,z3,z47,z6]),(0,[z0,z1,z2,z3,z4,z6,z6]),(0,[z0,z1,z2,z337,z3,z4,z6]),(0,[z0,z1,z599,z2,z3,z4,z6]),(0,[z0,z1,z137,z2,z3,z36,z6]),(0,[z0,z1,z2,z3,z600,z4,z6]),(0,[z0,z117,z19,z2,z3,z4,z6]),(1,[z1,z2,z281,z3,z4,z6])],[(0,[z601,z0,z1,z2,z3,z4,z6]),(0,[z152,z9,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z17,z6]),(0,[z0,z247,z1,z2,z3,z4,z6]),(0,[z0,z1,z83,z2,z96,z4,z6]),(1,[z0,z55,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z315,z118])],[(0,[z0,z1,z2,z3,z602,z4,z6]),(0,[z106,z0,z1,z2,z3,z4,z494]),(0,[z106,z1,z2,z3,z4,z48,z6]),(0,[z0,z1,z2,z3,z603,z4,z6]),(0,[z60,z0,z2,z3,z8,z4,z6])]],
   [[(0,[z157,z1,z107,z2,z3,z4,z6]),(0,[z0,z1,z604,z2,z3,z4,z6]),(0,[z0,z1,z605,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z606,z4,z6])],[(0,[z0,z1,z607,z2,z3,z4,z6]),(0,[z120,z0,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z3,z41,z4,z94]),(1,[z0,z1,z237,z3,z4,z6])],[(0,[z0,z1,z2,z608,z3,z4,z6]),(0,[z0,z1,z2,z3,z47,z6,z138]),(0,[z0,z1,z2,z609,z3,z4,z6]),(0,[z1,z2,z3,z4,z48,z6,z131]),(0,[z14,z0,z2,z3,z4,z17,z6]),(0,[z10,z0,z52,z2,z3,z4,z6]),(1,[z10,z0,z2,z3,z23,z6]),(0,[z0,z1,z610,z2,z3,z4,z6]),(0,[z611,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z126,z2,z40,z4,z6])],[(0,[z0,z1,z2,z3,z612,z4,z6]),(0,[z9,z0,z1,z2,z3,z4,z308]),(0,[z0,z2,z596,z3,z4,z17,z6]),(1,[z0,z1,z2,z3,z35,z72])],[(0,[z613,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z614,z6]),(0,[z9,z0,z2,z3,z4,z47,z6]),(0,[z0,z615,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z616,z6]),(0,[z0,z1,z2,z42,z3,z4,z6]),(0,[z390,z0,z2,z3,z4,z6,z72])],[(0,[z617,z0,z1,z2,z3,z4,z6]),(0,[z106,z0,z1,z2,z3,z505,z6]),(0,[z0,z1,z2,z3,z618,z4,z6]),(0,[z0,z1,z619,z2,z3,z4,z6]),(0,[z0,z1,z2,z620,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z621,z6])],[(0,[z622,z0,z1,z2,z3,z4,z6]),(0,[z69,z0,z1,z2,z3,z4,z6])],[(1,[z1,z2,z3,z4,z6,z315]),(0,[z0,z1,z2,z623,z3,z4,z6]),(0,[z284,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z458,z2,z3,z4,z6]),(0,[z28,z1,z2,z3,z4,z47,z6]),(0,[z0,z1,z2,z624,z3,z4,z6]),(0,[z9,z0,z2,z7,z3,z4,z6]),(0,[z0,z1,z2,z3,z625,z4,z6]),(0,[z0,z1,z2,z3,z626,z4,z6])],[(0,[z26,z106,z1,z2,z3,z4,z6]),(1,[z0,z1,z99,z2,z3,z4]),(0,[z0,z181,z2,z3,z4,z17,z6]),(0,[z89,z0,z1,z148,z3,z4,z6]),(0,[z120,z0,z1,z137,z2,z3,z6]),(0,[z0,z1,z2,z40,z4,z6,z118])],[(0,[z0,z627,z1,z2,z3,z4,z6]),(0,[z98,z1,z2,z27,z3,z4,z6]),(0,[z0,z1,z628,z2,z3,z4,z6]),(0,[z69,z157,z1,z2,z3,z4,z6]),(0,[z0,z52,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z629,z3,z4,z6])],[(0,[z0,z1,z2,z630,z3,z4,z6]),(0,[z0,z1,z2,z3,z204,z36,z6])],[(0,[z0,z1,z2,z3,z631,z4,z6]),(0,[z0,z2,z20,z3,z4,z17,z6]),(1,[z226,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z632,z3,z4,z6])],[(0,[z0,z1,z633,z2,z3,z4,z6]),(0,[z0,z634,z1,z2,z3,z4,z6]),(0,[z14,z0,z1,z2,z3,z4,z131]),(0,[z14,z0,z33,z1,z2,z3,z4]),(0,[z9,z0,z2,z3,z298,z4,z6]),(0,[z0,z256,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z635,z3,z4,z6]),(1,[z0,z1,z126,z2,z41,z4])],[(0,[z636,z0,z1,z2,z3,z4,z6]),(0,[z157,z0,z1,z2,z3,z47,z6]),(0,[z0,z1,z304,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z637,z4,z6]),(1,[z9,z0,z2,z3,z41,z4]),(1,[z208,z1,z2,z3,z4,z6]),(0,[z0,z1,z137,z2,z20,z3,z6]),(0,[z0,z1,z2,z3,z4,z638,z6])],[(0,[z9,z0,z2,z3,z4,z306,z6]),(0,[z9,z0,z2,z3,z35,z4,z6])]],
   [[(0,[z85,z0,z243,z2,z3,z4,z6]),(0,[z0,z639,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z195,z3,z4,z6]),(0,[z89,z0,z1,z2,z3,z4,z486]),(0,[z640,z0,z1,z2,z3,z4,z6])],[(0,[z641,z0,z1,z2,z3,z4,z6]),(0,[z106,z0,z1,z2,z3,z67,z6]),(0,[z642,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z78,z4,z17,z6]),(1,[z0,z1,z2,z3,z356,z6])],[(0,[z0,z1,z2,z643,z3,z4,z6]),(0,[z0,z193,z2,z3,z8,z4,z6]),(0,[z14,z0,z304,z2,z3,z4,z6]),(0,[z644,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z7,z3,z4,z291]),(0,[z0,z1,z2,z168,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z645,z6]),(0,[z646,z0,z1,z2,z3,z4,z6]),(0,[z0,z647,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z648,z4,z6]),(0,[z0,z52,z1,z2,z3,z53,z6]),(0,[z224,z9,z0,z2,z3,z4,z6]),(0,[z0,z148,z2,z3,z4,z17,z6]),(0,[z37,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z649])],[(0,[z9,z0,z107,z2,z3,z4,z6]),(0,[z21,z1,z2,z3,z119,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z650]),(0,[z0,z1,z2,z3,z4,z651,z6]),(0,[z0,z1,z2,z652,z3,z4,z6]),(0,[z0,z1,z2,z3,z8,z4,z6]),(0,[z0,z1,z2,z3,z146,z4,z6]),(0,[z0,z1,z88,z2,z3,z4,z6]),(0,[z90,z1,z117,z2,z3,z4,z6]),(0,[z0,z1,z117,z2,z40,z3,z4]),(1,[z0,z334,z2,z3,z4,z6]),(0,[z0,z1,z653,z2,z3,z4,z6])],[(0,[z9,z0,z2,z27,z3,z4,z6]),(0,[z0,z1,z16,z2,z3,z47,z6]),(0,[z0,z1,z2,z3,z4,z6,z654]),(0,[z0,z1,z2,z3,z35,z4,z72])],[(0,[z0,z1,z2,z3,z655,z4,z6]),(0,[z0,z1,z656,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z6,z308]),(0,[z657,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z83,z122,z4,z6]),(0,[z0,z1,z2,z658,z3,z4,z6])],[(0,[z1,z2,z3,z78,z4,z47,z6]),(0,[z0,z1,z2,z3,z41,z4,z131]),(0,[z0,z1,z2,z3,z4,z6,z659]),(0,[z0,z52,z140,z2,z3,z4,z6]),(0,[z0,z1,z2,z349,z3,z4,z6])]],
   [[(0,[z0,z1,z117,z2,z3,z4,z48]),(0,[z60,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z660,z3,z4,z6])],[(0,[z0,z0,z1,z2,z3,z4,z6]),(0,[z0,z661,z1,z2,z3,z4,z6]),(0,[z662,z0,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z94,z6]),(0,[z0,z663,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z664,z3,z4,z6])],[(0,[z0,z2,z7,z3,z4,z17,z6]),(0,[z10,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z118,z34]),(0,[z0,z1,z117,z2,z3,z4,z94])],[(0,[z9,z0,z243,z2,z3,z4,z6]),(0,[z21,z0,z458,z2,z3,z4,z6]),(0,[z0,z46,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z78,z4,z6]),(0,[z665,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z666,z6])],[(1,[z0,z1,z2,z3,z245,z6]),(0,[z0,z1,z2,z3,z56,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z667])],[(0,[z21,z0,z1,z2,z3,z368,z6]),(0,[z176,z9,z0,z2,z3,z4,z6]),(0,[z0,z33,z1,z2,z3,z35,z4]),(0,[z0,z1,z668,z2,z3,z4,z6]),(0,[z0,z1,z2,z669,z3,z4,z6]),(0,[z0,z1,z2,z3,z670,z4,z6])],[(0,[z9,z0,z2,z3,z4,z6,z34]),(0,[z0,z1,z2,z3,z96,z4,z6])],[(0,[z28,z9,z0,z2,z3,z4,z6]),(0,[z0,z671,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z672,z4,z6]),(0,[z0,z1,z2,z3,z4,z118,z72]),(0,[z0,z126,z444,z2,z3,z4,z6]),(0,[z0,z1,z673,z2,z3,z4,z6])]],
   [[(0,[z0,z52,z2,z3,z8,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z674]),(0,[z0,z1,z2,z675,z3,z4,z6]),(0,[z0,z1,z578,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z405,z4,z6])],[(0,[z0,z676,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z505,z4,z6]),(0,[z9,z369,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z677,z6])],[(0,[z678,z0,z1,z2,z3,z4,z6]),(0,[z106,z0,z1,z27,z3,z4,z6]),(0,[z1,z2,z3,z405,z96,z4,z6]),(0,[z0,z1,z148,z2,z3,z4,z34]),(1,[z0,z1,z3,z4,z6,z280])],[(0,[z0,z1,z2,z3,z679,z4,z6]),(0,[z0,z1,z2,z3,z4,z680,z6]),(0,[z0,z1,z2,z3,z4,z681,z6]),(1,[z28,z9,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z682]),(0,[z9,z0,z2,z3,z4,z6,z72]),(0,[z0,z1,z2,z3,z683,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z412]),(0,[z278,z0,z2,z3,z4,z6,z118])],[(0,[z577,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z684]),(0,[z0,z1,z2,z127,z3,z47,z6]),(0,[z527,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z486]),(0,[z0,z1,z685,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z366,z6])],[(0,[z0,z686,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z687,z4,z6]),(0,[z0,z1,z2,z3,z688,z4,z6]),(1,[z0,z444,z2,z3,z4,z6]),(0,[z0,z2,z42,z115,z3,z4,z6])],[(0,[z689,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z690,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z219]),(0,[z0,z1,z83,z3,z4,z36,z6]),(0,[z0,z1,z148,z2,z3,z4,z72])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z494]),(0,[z0,z1,z107,z3,z96,z4,z6]),(0,[z21,z1,z2,z3,z4,z48,z6]),(0,[z0,z691,z1,z2,z3,z4,z6]),(0,[z692,z0,z1,z2,z3,z4,z6]),(0,[z120,z9,z0,z2,z3,z4,z6])],[(0,[z157,z98,z1,z2,z3,z4,z6]),(0,[z0,z303,z1,z2,z3,z4,z6]),(0,[z0,z1,z693,z2,z3,z4,z6]),(0,[z0,z1,z3,z4,z36,z94,z6]),(0,[z0,z1,z2,z3,z56,z4,z166]),(0,[z0,z1,z2,z694,z3,z4,z6]),(0,[z0,z319,z1,z2,z3,z4,z6])],[(0,[z695,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z53,z4,z6]),(1,[z0,z1,z2,z3,z274,z6])],[(0,[z0,z2,z3,z4,z17,z6,z308]),(0,[z0,z2,z40,z3,z4,z17,z6]),(0,[z0,z1,z2,z696,z3,z4,z6])],[(0,[z192,z0,z1,z2,z3,z4,z6]),(0,[z577,z0,z1,z193,z2,z3,z4]),(0,[z454,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z295,z6]),(0,[z0,z1,z2,z697,z3,z4,z6])],[(0,[z0,z1,z1,z2,z3,z4,z6]),(0,[z0,z1,z698,z2,z3,z4,z6]),(1,[z0,z1,z335,z3,z4,z6]),(0,[z0,z1,z2,z3,z699,z4,z6]),(0,[z0,z1,z700,z2,z3,z4,z6]),(0,[z0,z113,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z701,z3,z4,z6]),(0,[z0,z1,z702,z2,z3,z4,z6]),(1,[z0,z1,z2,z272,z3,z4])],[(0,[z0,z1,z2,z3,z703,z4,z6]),(0,[z0,z1,z2,z704,z3,z4,z6]),(1,[z14,z1,z2,z3,z4,z48]),(1,[z9,z0,z2,z3,z4,z118]),(0,[z0,z2,z3,z4,z36,z17,z6]),(0,[z0,z1,z2,z3,z705,z4,z6]),(0,[z706,z0,z1,z2,z3,z4,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z10,z0,z2,z3,z146,z23]),(0,[z9,z2,z3,z318,z4,z6]),(0,[z0,z1,z16,z536,z3,z56])],[(0,[z707,z193,z2,z3,z4,z6]),(0,[z192,z194,z193,z2,z3,z4]),(0,[z0,z708,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z709]),(0,[z0,z1,z335,z3,z368,z6]),(0,[z0,z1,z2,z3,z710,z6])],[(0,[z106,z1,z528,z3,z4,z6]),(0,[z0,z1,z2,z711,z4,z6]),(0,[z0,z55,z2,z3,z4,z166])],[(0,[z0,z2,z3,z4,z17,z514]),(0,[z121,z1,z2,z3,z47,z6]),(0,[z0,z1,z171,z3,z15,z6]),(0,[z226,z9,z2,z3,z4,z6]),(0,[z9,z125,z2,z3,z4,z6]),(0,[z0,z1,z534,z3,z4,z94]),(0,[z0,z1,z148,z3,z4,z34]),(0,[z0,z1,z2,z20,z490,z6])],[(0,[z63,z0,z2,z349,z3,z4]),(0,[z0,z1,z126,z2,z41,z4])],[(0,[z149,z193,z2,z3,z4,z6]),(0,[z0,z712,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z713]),(0,[z0,z1,z2,z3,z714,z6]),(0,[z9,z0,z148,z122,z3,z4]),(0,[z0,z1,z2,z3,z274,z486])],[(0,[z0,z1,z2,z3,z4,z715]),(0,[z0,z1,z2,z3,z4,z716]),(0,[z0,z2,z3,z717,z4,z6])],[(0,[z0,z1,z718,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z456]),(0,[z0,z117,z3,z4,z94,z17])],[(0,[z0,z1,z719,z2,z3,z6]),(0,[z720,z0,z2,z3,z4,z6]),(0,[z253,z1,z2,z3,z4,z48]),(0,[z390,z0,z148,z2,z3,z4])],[(0,[z0,z1,z194,z2,z3,z4]),(0,[z721,z1,z2,z3,z4,z6]),(0,[z284,z33,z1,z2,z3,z4]),(0,[z722,z1,z2,z3,z4,z6]),(0,[z260,z278,z2,z3,z4,z6])],[(0,[z0,z1,z723,z2,z3,z4]),(0,[z724,z0,z2,z3,z4,z189]),(0,[z9,z98,z2,z29,z4,z6]),(1,[z188,z2,z3,z47,z6]),(0,[z0,z99,z2,z3,z8,z4]),(0,[z226,z1,z2,z154,z3,z4]),(0,[z0,z186,z2,z3,z45,z6]),(0,[z0,z1,z725,z2,z3,z4]),(0,[z0,z251,z233,z3,z4,z6])],[(0,[z0,z1,z2,z3,z726,z6]),(0,[z9,z0,z1,z279,z3,z4]),(0,[z0,z1,z2,z3,z4,z727])],[(0,[z1,z27,z3,z703,z4,z6]),(0,[z1,z335,z3,z4,z48,z6]),(0,[z9,z319,z2,z3,z4,z6]),(1,[z9,z0,z311,z3,z4]),(0,[z0,z1,z148,z496,z3,z4]),(0,[z0,z2,z728,z3,z4,z6])],[(0,[z0,z1,z2,z3,z729,z6]),(0,[z0,z730,z2,z3,z4,z6]),(0,[z170,z0,z2,z3,z4,z118]),(0,[z0,z2,z3,z4,z17,z553]),(0,[z0,z1,z43,z3,z35,z6])],[(0,[z226,z1,z27,z3,z4,z6]),(0,[z9,z0,z2,z3,z582,z4]),(0,[z0,z148,z3,z4,z17,z34])],[(0,[z0,z1,z2,z3,z731,z6]),(0,[z0,z1,z2,z3,z732,z6]),(0,[z9,z0,z2,z3,z4,z183]),(0,[z0,z2,z3,z25,z17,z6])]],
   [[(0,[z9,z0,z2,z3,z216,z6]),(0,[z0,z2,z3,z4,z733,z189]),(0,[z9,z0,z2,z3,z35,z306]),(0,[z0,z2,z42,z127,z3,z17]),(0,[z319,z1,z16,z2,z3,z6])],[(0,[z192,z61,z2,z3,z4,z6]),(0,[z0,z458,z2,z3,z4,z108]),(0,[z0,z187,z2,z3,z4,z74])],[(0,[z0,z458,z316,z3,z4,z6]),(0,[z0,z1,z2,z322,z4,z118]),(0,[z0,z2,z596,z3,z23,z6]),(0,[z0,z1,z2,z3,z4,z734]),(0,[z735,z1,z2,z3,z4,z6])],[(0,[z0,z2,z3,z356,z45,z6]),(0,[z278,z0,z2,z3,z25,z6])],[],[(0,[z26,z1,z736,z3,z4,z6]),(0,[z0,z1,z737,z3,z4,z6]),(0,[z120,z9,z0,z2,z3,z35])],[(0,[z0,z1,z335,z3,z5,z6]),(0,[z0,z738,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z133,z4]),(0,[z54,z1,z2,z3,z4,z486])],[(0,[z0,z139,z279,z3,z4,z6]),(0,[z9,z0,z2,z3,z158,z4]),(0,[z0,z2,z3,z133,z4,z17]),(0,[z1,z148,z125,z3,z4,z6])],[(0,[z260,z1,z2,z3,z4,z131]),(0,[z0,z1,z2,z20,z204,z6])],[(0,[z1,z2,z3,z739,z4,z6]),(0,[z0,z740,z2,z3,z4,z6]),(0,[z0,z126,z444,z2,z41,z4]),(0,[z0,z741,z2,z3,z4,z6])],[(0,[z0,z140,z2,z742,z4,z6])],[(0,[z98,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z743,z6]),(0,[z9,z0,z2,z3,z4,z345]),(0,[z0,z2,z3,z4,z6,z744]),(0,[z9,z14,z0,z2,z3,z15]),(0,[z1,z137,z2,z3,z318,z6])],[(0,[z176,z0,z337,z3,z4,z6]),(0,[z0,z1,z2,z3,z745,z6]),(0,[z397,z0,z337,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z746]),(0,[z0,z1,z747,z3,z4,z6])],[(0,[z1,z2,z3,z4,z48,z108]),(0,[z14,z139,z2,z3,z4,z48]),(0,[z294,z1,z233,z3,z4,z6]),(0,[z0,z1,z233,z3,z4,z295]),(0,[z0,z1,z2,z748,z3,z4]),(0,[z1,z749,z2,z3,z4,z6])],[(0,[z0,z1,z750,z3,z4,z6]),(0,[z0,z171,z3,z4,z17,z6]),(0,[z282,z2,z3,z4,z17,z6])]],
   [[(0,[z0,z2,z3,z222,z6,z213])],[],[(0,[z0,z1,z2,z3,z751,z4])],[(0,[z752,z0,z2,z3,z4,z6]),(0,[z753,z0,z2,z3,z4,z6]),(0,[z0,z1,z754,z3,z4,z6]),(0,[z0,z1,z2,z3,z755,z6]),(1,[z9,z0,z2,z3,z366]),(0,[z756,z1,z2,z3,z4,z6])],[(0,[z9,z14,z0,z279,z3,z4]),(0,[z197,z0,z1,z3,z36,z6])],[(0,[z577,z192,z193,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z757]),(0,[z0,z1,z2,z3,z4,z758]),(0,[z0,z1,z2,z3,z4,z759]),(0,[z0,z1,z2,z272,z3,z4]),(0,[z9,z0,z168,z3,z4,z6]),(0,[z260,z2,z3,z4,z6,z213])],[(0,[z0,z1,z2,z3,z760,z6]),(0,[z0,z761,z2,z3,z4,z6]),(0,[z0,z1,z311,z3,z4,z72])],[(0,[z0,z1,z2,z3,z762,z6]),(0,[z0,z1,z2,z3,z763,z6]),(0,[z9,z0,z1,z2,z3,z230]),(0,[z0,z1,z148,z3,z135,z4])],[(0,[z9,z577,z0,z2,z3,z4]),(0,[z0,z66,z2,z3,z4,z494]),(0,[z9,z2,z3,z4,z315,z118]),(0,[z764,z2,z3,z4,z17,z6])],[(0,[z1,z736,z27,z3,z4,z6]),(0,[z0,z1,z27,z3,z4,z219]),(0,[z0,z1,z2,z3,z765,z6]),(0,[z0,z1,z2,z3,z25,z6])],[(0,[z0,z1,z766,z3,z4,z6]),(0,[z136,z61,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z767]),(0,[z1,z281,z43,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z768]),(0,[z9,z0,z2,z3,z4,z367]),(0,[z0,z33,z1,z2,z3,z366]),(0,[z0,z1,z2,z3,z39,z6]),(0,[z0,z1,z2,z3,z366,z72])],[(0,[z0,z46,z2,z3,z4,z108]),(0,[z0,z2,z3,z45,z4,z6]),(0,[z208,z1,z2,z3,z4,z486])],[(0,[z106,z1,z107,z3,z4,z219]),(0,[z0,z1,z769,z3,z4,z6]),(0,[z9,z0,z2,z3,z35,z4])],[(0,[z0,z1,z2,z3,z4,z770]),(0,[z0,z1,z2,z3,z771,z6]),(0,[z0,z1,z148,z3,z4,z275]),(0,[z772,z0,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z773]),(0,[z26,z1,z2,z3,z5,z6]),(0,[z98,z1,z2,z774,z4,z6]),(0,[z0,z1,z2,z3,z4,z291]),(0,[z0,z2,z40,z4,z17,z118]),(0,[z0,z1,z2,z3,z292,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z775]),(1,[z9,z0,z237,z3,z4]),(0,[z0,z1,z2,z3,z274,z93]),(0,[z0,z1,z2,z40,z222,z118])],[(0,[z170,z0,z2,z3,z4,z6]),(0,[z0,z776,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z777]),(0,[z9,z0,z570,z2,z3,z4]),(0,[z0,z1,z215,z3,z36,z6])],[(0,[z9,z0,z2,z3,z4,z494]),(0,[z0,z2,z3,z4,z6,z778]),(0,[z0,z117,z19,z3,z4,z94])],[(0,[z0,z194,z2,z3,z4,z17]),(0,[z0,z1,z2,z779,z3,z4]),(0,[z343,z1,z2,z3,z23,z6]),(0,[z0,z1,z117,z3,z39,z94]),(0,[z390,z0,z2,z42,z3,z4])],[(0,[z780,z0,z2,z536,z3,z4])],[(0,[z0,z781,z2,z3,z4,z6]),(0,[z782,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z783]),(0,[z63,z0,z2,z154,z3,z4]),(0,[z90,z19,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z784]),(0,[z0,z1,z2,z785,z3,z4]),(0,[z0,z1,z2,z3,z786,z6]),(0,[z0,z1,z3,z4,z6,z787])],[(0,[z0,z307,z181,z3,z4,z6]),(0,[z0,z1,z316,z3,z4,z6]),(0,[z1,z2,z3,z318,z4,z6]),(0,[z0,z2,z769,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z788]),(0,[z0,z2,z596,z100,z3,z6]),(0,[z37,z1,z2,z3,z4,z166])],[(0,[z0,z1,z335,z3,z4,z189]),(0,[z294,z1,z2,z3,z4,z74])],[(0,[z0,z1,z16,z3,z56,z6])],[(0,[z0,z66,z2,z3,z67,z6]),(0,[z113,z125,z2,z3,z4,z6]),(0,[z0,z187,z233,z3,z4,z6])],[(0,[z0,z789,z2,z3,z4,z6]),(0,[z0,z1,z790,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z213]),(0,[z0,z140,z2,z252,z4,z6]),(0,[z0,z791,z2,z3,z4,z6])],[(0,[z9,z0,z633,z2,z3,z4]),(0,[z792,z0,z2,z3,z4,z6]),(0,[z260,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z793,z6]),(0,[z662,z0,z2,z8,z4,z6]),(0,[z301,z369,z2,z3,z4,z6])],[(0,[z794,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z795,z6]),(0,[z0,z1,z2,z3,z4,z796]),(0,[z0,z2,z3,z4,z767,z308]),(0,[z0,z1,z673,z3,z56,z6])],[(0,[z0,z2,z3,z4,z6,z130]),(0,[z0,z1,z2,z3,z797,z6]),(0,[z9,z0,z148,z27,z3,z4]),(0,[z0,z2,z3,z4,z6,z798]),(0,[z9,z90,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z799])]],
   [[(0,[z0,z66,z2,z3,z4,z6]),(0,[z9,z14,z0,z2,z3,z230]),(0,[z54,z24,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z800]),(0,[z0,z2,z3,z4,z801,z166]),(0,[z284,z2,z115,z3,z4,z6])],[(0,[z57,z1,z27,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z802]),(0,[z0,z1,z2,z3,z4,z803]),(0,[z527,z0,z2,z252,z4,z6]),(0,[z54,z1,z2,z3,z4,z93]),(0,[z0,z804,z2,z3,z4,z6]),(0,[z0,z1,z3,z705,z36,z6])],[(0,[z0,z1,z2,z3,z4,z805]),(0,[z0,z806,z2,z3,z4,z6]),(0,[z1,z2,z3,z47,z463,z6]),(0,[z9,z0,z2,z3,z807,z6]),(0,[z0,z1,z148,z337,z3,z4]),(0,[z454,z2,z3,z4,z6,z355])],[(0,[z260,z1,z2,z3,z4,z48]),(0,[z9,z343,z2,z3,z4,z6])],[(0,[z9,z0,z2,z3,z67,z6]),(0,[z380,z1,z2,z3,z78,z6]),(0,[z50,z0,z195,z3,z4,z6]),(0,[z0,z181,z3,z184,z4,z6]),(0,[z0,z2,z7,z742,z4,z6]),(0,[z1,z2,z3,z318,z4,z166])],[(0,[z0,z1,z2,z3,z808,z6]),(0,[z9,z0,z2,z3,z4,z92]),(0,[z9,z0,z311,z3,z4,z6]),(0,[z1,z237,z3,z4,z6,z315])],[(0,[z549,z0,z2,z8,z4,z6]),(0,[z9,z0,z809,z3,z4,z6]),(1,[z0,z1,z2,z3,z810])],[],[(0,[z26,z1,z27,z3,z4,z6]),(0,[z0,z2,z3,z8,z133,z4])],[(0,[z9,z0,z2,z3,z4,z111]),(0,[z0,z1,z811,z2,z3,z4]),(0,[z9,z0,z82,z2,z3,z4]),(0,[z63,z2,z3,z405,z4,z6]),(0,[z1,z125,z3,z4,z94,z6])],[(0,[z9,z0,z2,z3,z4,z6]),(0,[z64,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z17,z486])],[(0,[z9,z0,z2,z3,z812,z6]),(0,[z0,z33,z19,z2,z3,z4]),(0,[z0,z1,z2,z3,z813,z6]),(0,[z0,z2,z3,z4,z6,z814]),(0,[z0,z1,z148,z3,z39,z6])],[(0,[z1,z107,z335,z3,z4,z6]),(0,[z21,z9,z2,z119,z4,z6]),(0,[z0,z815,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z816])],[(0,[z85,z707,z2,z3,z4,z6]),(0,[z0,z465,z99,z2,z3,z4]),(0,[z817,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z818]),(0,[z0,z1,z2,z127,z3,z166])],[(0,[z753,z0,z2,z3,z4,z494]),(0,[z28,z9,z157,z2,z3,z4]),(0,[z0,z2,z3,z4,z6,z819]),(0,[z120,z0,z2,z17,z6,z138]),(0,[z0,z1,z820,z3,z4,z6])],[(0,[z0,z1,z2,z3,z505,z219]),(0,[z89,z0,z1,z96,z4,z6]),(0,[z0,z1,z148,z3,z292,z6]),(0,[z0,z1,z2,z3,z821,z6]),(0,[z822,z1,z2,z3,z4,z6]),(0,[z0,z1,z311,z127,z3,z4])]],
   [[(0,[z319,z1,z2,z127,z3,z6])],[(0,[z55,z2,z3,z318,z4,z6])],[(0,[z0,z1,z148,z3,z4,z532]),(0,[z0,z1,z823,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z147]),(0,[z9,z0,z117,z3,z4,z94]),(0,[z0,z33,z2,z3,z4,z17]),(0,[z0,z2,z3,z4,z824,z6]),(0,[z825,z1,z2,z3,z4,z6])],[(0,[z28,z1,z2,z3,z4,z108]),(0,[z28,z1,z2,z3,z4,z387]),(0,[z0,z1,z148,z3,z4,z381])],[(0,[z98,z1,z2,z114,z4,z6]),(0,[z0,z2,z3,z826,z4,z6])],[],[(0,[z0,z827,z2,z3,z4,z6]),(0,[z0,z181,z3,z4,z6,z165]),(0,[z208,z24,z2,z3,z4,z6]),(0,[z1,z2,z3,z828,z4,z6])],[(1,[z707,z2,z3,z4,z6]),(0,[z829,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z535]),(0,[z9,z0,z2,z3,z4,z166]),(0,[z208,z1,z2,z3,z4,z93]),(0,[z226,z2,z3,z45,z4,z6]),(0,[z0,z1,z3,z36,z411,z6])],[(0,[z830,z0,z2,z3,z4,z6]),(0,[z309,z0,z1,z96,z4,z6]),(0,[z9,z0,z2,z3,z4,z320]),(0,[z0,z2,z3,z742,z4,z6]),(0,[z0,z2,z831,z3,z4,z6])],[(0,[z1,z2,z3,z832,z4,z6]),(0,[z0,z1,z148,z3,z4,z546]),(0,[z0,z2,z3,z833,z4,z6])],[(0,[z28,z9,z2,z29,z3,z4]),(0,[z176,z0,z99,z195,z3,z4])],[(0,[z0,z1,z2,z3,z216,z6]),(0,[z0,z1,z2,z3,z35,z306])],[(0,[z0,z1,z279,z3,z230,z6]),(0,[z9,z0,z2,z3,z606,z4]),(0,[z0,z1,z83,z711,z4,z6]),(0,[z0,z1,z536,z3,z4,z36])],[(0,[z106,z1,z702,z3,z4,z6])],[(0,[z0,z834,z2,z3,z4,z6]),(0,[z0,z247,z2,z3,z4,z6])],[(1,[z1,z736,z3,z4,z6]),(0,[z835,z0,z2,z3,z4,z6]),(0,[z343,z1,z2,z3,z53,z6]),(1,[z0,z1,z711,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z836]),(0,[z0,z1,z837,z3,z4,z6]),(0,[z0,z838,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z48,z783]),(0,[z839,z1,z2,z3,z4,z6])],[(0,[z0,z1,z840,z3,z4,z6]),(0,[z243,z707,z2,z3,z4,z6]),(0,[z0,z841,z2,z3,z4,z6]),(0,[z260,z9,z0,z2,z3,z4])],[(0,[z842,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z843]),(0,[z0,z2,z3,z164,z23,z6])],[(0,[z720,z0,z1,z2,z3,z4]),(0,[z9,z0,z2,z3,z4,z616]),(0,[z1,z2,z3,z844,z4,z6])],[(0,[z0,z1,z2,z3,z845,z6]),(0,[z1,z2,z3,z262,z47,z6])],[(0,[z1,z2,z3,z4,z6,z846]),(0,[z0,z1,z16,z349,z3,z4]),(0,[z0,z1,z2,z3,z847,z6])],[(0,[z848,z0,z2,z3,z4,z108]),(0,[z9,z0,z2,z3,z231,z4]),(0,[z89,z63,z0,z96,z4,z6]),(0,[z0,z849,z2,z3,z4,z6]),(0,[z0,z1,z850,z3,z4,z6])],[(0,[z0,z2,z851,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z459]),(0,[z0,z1,z211,z2,z41,z4])],[],[(0,[z9,z0,z852,z3,z4,z6])],[],[(0,[z0,z2,z489,z3,z4,z17]),(0,[z9,z0,z2,z3,z35,z36])],[(0,[z21,z1,z2,z119,z368,z6]),(0,[z0,z1,z2,z3,z853,z6]),(0,[z0,z854,z2,z3,z4,z6])],[(0,[z106,z421,z107,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z855]),(0,[z9,z284,z2,z3,z4,z6]),(0,[z1,z2,z349,z3,z405,z4]),(0,[z0,z334,z148,z2,z3,z4])],[(0,[z0,z117,z791,z2,z3,z4]),(0,[z0,z1,z186,z168,z3,z6])],[(0,[z10,z0,z2,z3,z146,z4]),(0,[z9,z0,z2,z534,z3,z4]),(0,[z9,z0,z2,z629,z3,z4]),(0,[z294,z2,z3,z4,z17,z6]),(0,[z0,z2,z3,z4,z17,z295]),(0,[z0,z1,z148,z127,z3,z36])]],
   [[(0,[z0,z458,z2,z3,z4,z6]),(0,[z0,z46,z316,z3,z4,z6]),(0,[z0,z856,z2,z3,z4,z6]),(0,[z857,z1,z2,z3,z4,z6]),(0,[z9,z0,z148,z117,z3,z4]),(0,[z0,z1,z168,z3,z4,z6])],[(0,[z0,z243,z2,z3,z245,z6]),(0,[z0,z1,z2,z3,z4,z858]),(0,[z0,z1,z2,z859,z3,z4]),(0,[z0,z2,z3,z4,z860,z6])],[(0,[z0,z24,z2,z3,z274,z6])],[(0,[z0,z1,z2,z3,z861,z6]),(0,[z0,z2,z3,z4,z862,z6]),(0,[z0,z2,z272,z3,z4,z17]),(0,[z0,z1,z2,z3,z4,z863]),(0,[z864,z1,z2,z3,z4,z6]),(0,[z0,z1,z865,z3,z4,z6])],[(0,[z0,z1,z2,z3,z866,z4]),(0,[z772,z0,z2,z3,z4,z219]),(0,[z98,z1,z2,z109,z4,z6]),(0,[z867,z0,z2,z3,z4,z6]),(0,[z1,z2,z3,z868,z4,z6]),(0,[z0,z141,z578,z3,z4,z6]),(0,[z2,z3,z405,z4,z17,z6]),(0,[z0,z869,z2,z3,z4,z6]),(0,[z0,z1,z148,z462,z3,z4]),(0,[z0,z2,z870,z3,z4,z6]),(0,[z0,z1,z237,z3,z222,z6])],[(0,[z1,z2,z480,z3,z47,z6]),(0,[z0,z33,z1,z2,z3,z25]),(0,[z0,z2,z3,z4,z17,z93]),(0,[z0,z1,z2,z3,z871,z6]),(0,[z120,z0,z1,z2,z6,z456])],[(0,[z0,z304,z2,z3,z4,z6]),(0,[z0,z1,z16,z3,z169,z6]),(0,[z0,z103,z2,z3,z53,z6])],[(0,[z577,z0,z52,z2,z3,z4]),(0,[z872,z1,z2,z3,z4,z6]),(0,[z484,z0,z1,z2,z6,z138]),(0,[z873,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z874,z6])],[(0,[z0,z2,z3,z245,z17,z6]),(0,[z0,z99,z181,z2,z3,z4]),(0,[z0,z233,z3,z4,z17,z6])],[(0,[z0,z279,z3,z4,z17,z6]),(0,[z875,z1,z2,z3,z4,z6]),(0,[z9,z0,z148,z3,z4,z36]),(0,[z0,z1,z2,z3,z4,z876])],[(0,[z0,z2,z3,z4,z17,z189]),(0,[z0,z1,z877,z3,z4,z6]),(0,[z9,z0,z2,z3,z356,z6]),(0,[z9,z0,z2,z3,z508,z4]),(0,[z0,z878,z2,z3,z4,z6])],[],[(0,[z0,z879,z2,z3,z4,z6])],[(0,[z1,z2,z3,z78,z726,z6]),(0,[z0,z2,z3,z4,z6,z880]),(0,[z881,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z882]),(0,[z89,z226,z1,z96,z4,z6]),(0,[z1,z125,z2,z3,z366,z6]),(0,[z1,z2,z3,z883,z4,z6]),(0,[z260,z1,z3,z4,z6,z280])],[(0,[z0,z2,z3,z4,z6,z884])],[(0,[z0,z2,z3,z4,z6,z885]),(0,[z176,z0,z99,z2,z3,z4]),(0,[z0,z1,z886,z3,z4,z6]),(0,[z278,z0,z2,z3,z4,z6]),(0,[z0,z1,z3,z39,z94,z6]),(0,[z887,z0,z2,z3,z4,z6]),(0,[z2,z3,z4,z6,z213,z315])]],
   [[(0,[z0,z52,z2,z3,z637,z6]),(0,[z176,z0,z227,z3,z4,z6]),(0,[z888,z1,z2,z3,z4,z6]),(0,[z319,z1,z168,z3,z4,z6])],[(0,[z21,z1,z2,z119,z5,z6])],[(0,[z0,z1,z2,z3,z889,z6]),(0,[z0,z1,z335,z3,z4,z108]),(0,[z1,z2,z3,z4,z6,z890]),(0,[z0,z1,z168,z3,z35,z6])],[(0,[z9,z0,z148,z107,z3,z4]),(0,[z0,z891,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z892,z4]),(0,[z893,z0,z2,z349,z3,z4])],[(0,[z0,z1,z3,z894,z4,z6]),(0,[z0,z895,z2,z3,z4,z6]),(0,[z89,z9,z0,z96,z4,z6]),(0,[z0,z1,z148,z509,z3,z4]),(0,[z90,z1,z2,z3,z39,z6]),(0,[z1,z2,z3,z4,z6,z896])],[(0,[z0,z193,z2,z3,z245,z6]),(0,[z9,z0,z2,z3,z245,z6]),(0,[z343,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z289]),(0,[z0,z1,z897,z2,z3,z6]),(0,[z0,z1,z117,z3,z4,z651]),(0,[z0,z1,z2,z3,z4,z898]),(0,[z0,z2,z742,z8,z4,z6])],[(0,[z0,z1,z2,z3,z899,z6]),(0,[z0,z66,z2,z3,z4,z219])],[(0,[z900,z1,z2,z3,z4,z6]),(0,[z901,z1,z2,z3,z4,z6]),(0,[z902,z1,z2,z3,z4,z6]),(0,[z0,z903,z2,z3,z4,z6])],[(0,[z9,z0,z117,z2,z3,z366])],[(0,[z54,z1,z2,z3,z292,z6]),(0,[z0,z1,z83,z3,z292,z6]),(0,[z0,z1,z16,z3,z56,z166]),(0,[z0,z113,z2,z3,z39,z6])],[(0,[z9,z0,z2,z252,z41,z4]),(0,[z0,z2,z3,z4,z904,z486]),(0,[z0,z1,z2,z204,z6,z905])],[(0,[z0,z46,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z906,z6]),(0,[z0,z1,z907,z3,z4,z6]),(0,[z9,z0,z685,z2,z3,z4]),(0,[z0,z2,z3,z4,z882,z118]),(0,[z9,z0,z3,z4,z6,z280]),(0,[z0,z2,z908,z349,z3,z4])],[(0,[z0,z1,z148,z3,z4,z659]),(0,[z909,z1,z2,z3,z4,z6]),(0,[z10,z0,z2,z3,z306,z6]),(0,[z0,z33,z2,z115,z3,z4])],[(1,[z1,z2,z774,z4,z6]),(0,[z706,z1,z2,z3,z78,z6]),(0,[z0,z1,z2,z3,z910,z6]),(0,[z9,z0,z2,z3,z366,z6]),(0,[z0,z1,z3,z292,z94,z6]),(0,[z0,z2,z3,z4,z911,z6]),(0,[z0,z1,z16,z536,z3,z4])],[(0,[z0,z1,z3,z4,z912,z6]),(0,[z21,z1,z2,z703,z4,z6]),(0,[z720,z0,z188,z2,z3,z4]),(0,[z1,z2,z3,z373,z47,z6]),(0,[z28,z1,z2,z3,z4,z131]),(0,[z913,z0,z2,z3,z4,z6])],[(0,[z0,z421,z2,z3,z505,z6]),(0,[z0,z1,z2,z3,z4,z914]),(0,[z0,z1,z40,z4,z280,z118])]],
   [[(0,[z0,z2,z3,z4,z915,z6]),(0,[z9,z0,z2,z3,z4,z219]),(0,[z0,z1,z916,z3,z4,z6]),(0,[z10,z0,z2,z3,z745,z6]),(0,[z0,z1,z2,z3,z4,z917]),(0,[z0,z1,z311,z3,z4,z6]),(0,[z0,z918,z2,z3,z4,z6])],[(0,[z0,z1,z3,z4,z6,z919]),(0,[z0,z1,z2,z3,z920,z6]),(0,[z0,z1,z809,z3,z4,z6])],[(0,[z0,z1,z3,z4,z6,z921]),(0,[z0,z922,z2,z3,z4,z6])],[(0,[z9,z0,z2,z3,z274,z6]),(1,[z0,z1,z3,z786,z6]),(0,[z0,z1,z137,z168,z3,z6]),(0,[z294,z251,z2,z3,z4,z6]),(0,[z0,z251,z2,z3,z4,z295]),(0,[z284,z1,z43,z3,z4,z6])],[(0,[z14,z1,z171,z3,z4,z48])],[(0,[z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z923]),(0,[z28,z1,z2,z3,z4,z783])],[(0,[z0,z1,z2,z3,z812,z6]),(0,[z9,z0,z335,z3,z4,z6]),(0,[z0,z2,z3,z4,z924,z93]),(0,[z120,z0,z1,z168,z6,z138])],[(0,[z0,z1,z2,z3,z925,z6]),(0,[z0,z1,z2,z127,z3,z74])],[(0,[z85,z243,z2,z3,z4,z6]),(0,[z409,z2,z281,z3,z4,z6])],[(0,[z1,z193,z2,z3,z245,z6]),(0,[z0,z194,z304,z2,z3,z4]),(0,[z0,z2,z3,z67,z17,z6]),(0,[z0,z1,z279,z3,z15,z6])],[(0,[z0,z1,z2,z3,z926,z6])],[(0,[z0,z927,z2,z3,z4,z6]),(0,[z0,z928,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z929,z6]),(0,[z0,z141,z588,z3,z4,z6]),(0,[z0,z2,z3,z930,z4,z6])],[(0,[z1,z2,z3,z931,z4,z6]),(0,[z9,z413,z0,z2,z3,z4]),(0,[z0,z1,z117,z3,z4,z94])],[(0,[z1,z2,z3,z119,z5,z6]),(0,[z0,z1,z2,z932,z3,z4]),(0,[z0,z1,z2,z933,z3,z4]),(0,[z934,z1,z2,z3,z4,z6]),(0,[z0,z1,z137,z3,z786,z6]),(0,[z37,z2,z3,z198,z4,z6])],[(0,[z0,z2,z3,z4,z6,z65]),(1,[z9,z284,z2,z3,z4]),(0,[z208,z1,z2,z3,z292,z6]),(0,[z1,z2,z154,z3,z405,z4]),(0,[z0,z935,z2,z3,z4,z6])]],
   [[],[(0,[z457,z1,z2,z3,z47,z6]),(0,[z325,z1,z27,z3,z4,z6]),(0,[z0,z2,z3,z936,z4,z6]),(0,[z9,z0,z2,z3,z366,z4]),(0,[z9,z0,z2,z3,z4,z74]),(0,[z1,z2,z3,z318,z204,z6]),(0,[z937,z1,z2,z3,z4,z6])],[(0,[z0,z1,z938,z3,z4,z6]),(0,[z542,z1,z27,z3,z4,z6]),(0,[z939,z1,z2,z3,z4,z6]),(0,[z9,z117,z125,z2,z3,z4]),(0,[z9,z0,z2,z3,z222,z118]),(0,[z0,z1,z2,z3,z4,z166])],[(0,[z21,z1,z2,z119,z4,z189])],[(0,[z28,z9,z106,z2,z3,z4]),(0,[z0,z1,z2,z3,z133,z4]),(1,[z0,z2,z3,z745,z6]),(0,[z0,z1,z2,z940,z3,z4])],[(0,[z319,z1,z2,z3,z4,z6]),(0,[z170,z14,z0,z2,z3,z4])],[(0,[z49,z193,z2,z3,z4,z6]),(0,[z14,z1,z2,z3,z230,z48]),(0,[z1,z3,z4,z6,z280,z315])],[(0,[z0,z1,z941,z2,z3,z4]),(0,[z942,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z943,z6]),(0,[z1,z2,z29,z774,z4,z6]),(0,[z0,z247,z2,z3,z274,z6]),(0,[z294,z1,z2,z3,z4,z295]),(0,[z1,z2,z3,z25,z6,z315]),(0,[z0,z1,z2,z3,z944,z6])],[(0,[z157,z1,z2,z3,z416,z6]),(0,[z1,z2,z3,z4,z48,z494]),(0,[z0,z52,z2,z3,z353,z6]),(0,[z0,z1,z945,z3,z4,z6]),(0,[z0,z168,z3,z4,z17,z6])],[(0,[z0,z1,z946,z3,z4,z6]),(0,[z0,z1,z117,z453,z3,z4]),(0,[z208,z1,z3,z96,z4,z6])],[(0,[z192,z707,z2,z3,z4,z6]),(0,[z538,z243,z2,z3,z4,z6]),(0,[z0,z947,z2,z3,z4,z6]),(0,[z0,z1,z117,z3,z4,z649]),(0,[z948,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z40,z396,z4])],[(0,[z9,z0,z148,z2,z3,z4]),(0,[z0,z949,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z950]),(0,[z64,z0,z148,z2,z3,z4])],[],[(0,[z457,z0,z2,z3,z23,z6]),(0,[z9,z0,z2,z3,z4,z399]),(0,[z0,z1,z2,z3,z4,z951])],[(0,[z529,z193,z2,z3,z4,z6]),(0,[z106,z1,z736,z3,z4,z6]),(0,[z0,z1,z952,z3,z4,z6]),(0,[z0,z2,z7,z4,z6,z324]),(0,[z10,z343,z2,z3,z23,z6]),(0,[z0,z1,z2,z349,z3,z356])]],
   [[(1,[z9,z90,z2,z3,z4]),(1,[z9,z0,z2,z3,z25])],[(0,[z69,z1,z2,z3,z47,z6])],[(0,[z0,z2,z3,z4,z953,z6]),(0,[z0,z335,z3,z4,z17,z6]),(0,[z22,z9,z0,z2,z3,z4]),(0,[z954,z0,z2,z3,z4,z6]),(0,[z0,z955,z2,z3,z4,z6]),(0,[z89,z1,z405,z96,z4,z6])],[(0,[z9,z0,z2,z298,z41,z4])],[(0,[z14,z2,z3,z4,z17,z48]),(1,[z0,z769,z3,z4,z6]),(0,[z0,z1,z852,z3,z4,z6]),(0,[z956,z1,z2,z3,z4,z6]),(0,[z0,z957,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z35,z166]),(0,[z0,z2,z3,z4,z958,z6])],[],[(0,[z10,z0,z2,z3,z23,z6]),(0,[z317,z2,z3,z4,z354,z6]),(0,[z0,z959,z2,z3,z4,z6])],[(0,[z0,z1,z960,z2,z3,z4]),(0,[z319,z1,z2,z3,z35,z6])],[(0,[z161,z1,z27,z3,z4,z6]),(0,[z0,z33,z304,z2,z3,z4]),(0,[z9,z0,z171,z3,z4,z6]),(0,[z0,z2,z3,z146,z4,z17]),(0,[z37,z2,z3,z4,z17,z6]),(0,[z54,z247,z2,z3,z4,z6]),(0,[z1,z2,z3,z961,z4,z6])],[(0,[z0,z1,z27,z349,z3,z4]),(0,[z0,z2,z3,z4,z733,z6]),(0,[z157,z1,z2,z3,z12,z6]),(0,[z962,z0,z2,z3,z4,z6]),(0,[z0,z1,z963,z3,z4,z6]),(0,[z0,z1,z964,z3,z4,z6])],[(0,[z0,z1,z2,z3,z67,z494]),(0,[z0,z1,z2,z3,z965,z6]),(0,[z966,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z62,z146,z4]),(0,[z9,z0,z2,z3,z967,z6])],[(0,[z0,z1,z2,z968,z3,z4]),(0,[z9,z0,z186,z2,z3,z6]),(0,[z0,z2,z349,z3,z4,z17]),(0,[z969,z0,z2,z3,z4,z6]),(0,[z0,z1,z3,z222,z6,z280])],[],[(0,[z9,z0,z2,z970,z3,z4]),(0,[z0,z1,z148,z3,z4,z147])],[(0,[z9,z14,z0,z2,z3,z4]),(0,[z176,z0,z2,z3,z146,z4]),(0,[z120,z0,z1,z2,z705,z6]),(0,[z0,z1,z2,z3,z971,z6]),(0,[z0,z972,z2,z3,z4,z6]),(0,[z0,z1,z237,z3,z4,z94])],[(0,[z973,z1,z2,z3,z4,z6]),(0,[z0,z52,z2,z3,z87,z6]),(0,[z0,z974,z2,z3,z4,z6]),(0,[z975,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z494]),(0,[z278,z0,z3,z4,z6,z280]),(0,[z0,z409,z43,z3,z4,z6])],[(0,[z0,z2,z3,z158,z133,z4]),(0,[z9,z0,z2,z3,z976,z6]),(0,[z0,z977,z2,z3,z4,z6]),(0,[z1,z2,z127,z3,z318,z6])],[(0,[z317,z193,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z978,z4]),(0,[z369,z243,z2,z3,z4,z6])],[(0,[z979,z1,z2,z3,z4,z6]),(1,[z343,z2,z3,z23,z6]),(0,[z294,z187,z2,z3,z4,z6]),(0,[z0,z187,z2,z3,z4,z295]),(0,[z0,z1,z2,z3,z25,z74]),(0,[z980,z0,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z17,z108])],[(0,[z176,z0,z401,z3,z4,z6]),(0,[z26,z1,z609,z3,z4,z6]),(0,[z0,z1,z2,z3,z356,z6]),(0,[z0,z237,z3,z4,z6,z213])],[(0,[z981,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z222,z6]),(0,[z120,z0,z187,z2,z6,z138])],[(0,[z0,z1,z2,z3,z4,z982]),(0,[z0,z1,z2,z3,z983,z6])],[(0,[z0,z1,z2,z3,z984,z6]),(0,[z9,z0,z607,z2,z3,z4]),(0,[z9,z0,z438,z2,z3,z4]),(0,[z9,z284,z1,z2,z3,z4])],[(0,[z0,z1,z148,z3,z4,z985])],[(0,[z0,z1,z2,z3,z4,z986]),(0,[z0,z2,z3,z987,z4,z6]),(0,[z386,z0,z2,z3,z23,z6]),(0,[z90,z1,z2,z3,z4,z131]),(0,[z9,z0,z2,z3,z230,z6]),(0,[z9,z0,z233,z3,z4,z6]),(0,[z9,z0,z311,z2,z3,z4]),(0,[z0,z1,z2,z127,z3,z461])],[(0,[z577,z0,z2,z3,z4,z17]),(0,[z0,z1,z2,z127,z3,z366])],[(0,[z9,z0,z2,z3,z4,z767]),(0,[z484,z0,z1,z96,z4,z6]),(0,[z0,z1,z3,z786,z4,z6])],[(0,[z0,z316,z3,z4,z17,z6]),(0,[z9,z0,z2,z42,z127,z3]),(0,[z1,z186,z2,z3,z405,z6])],[(0,[z98,z1,z2,z29,z4,z6]),(0,[z208,z247,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z810,z72])],[(0,[z0,z1,z2,z3,z988,z6]),(0,[z0,z1,z2,z3,z4,z989])]],
   [[(0,[z0,z139,z2,z3,z4,z6]),(0,[z646,z243,z2,z3,z4,z6]),(0,[z226,z1,z107,z3,z4,z6]),(0,[z0,z1,z990,z3,z4,z6]),(0,[z0,z1,z2,z3,z807,z6]),(0,[z9,z0,z2,z20,z3,z35]),(0,[z0,z1,z2,z42,z3,z250]),(0,[z1,z2,z991,z3,z4,z6]),(0,[z992,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z993,z6])],[(0,[z0,z1,z2,z3,z67,z6]),(0,[z994,z1,z2,z3,z4,z6]),(0,[z9,z0,z311,z42,z3,z4]),(0,[z0,z1,z16,z3,z270,z6])],[(0,[z0,z1,z2,z3,z4,z995]),(0,[z0,z1,z16,z186,z3,z6])],[(0,[z0,z1,z2,z3,z996,z6]),(0,[z997,z0,z2,z3,z4,z6]),(0,[z0,z1,z237,z40,z4,z118])],[(0,[z106,z1,z107,z3,z505,z6]),(0,[z0,z1,z2,z252,z41,z4]),(0,[z0,z998,z2,z3,z4,z6])],[(0,[z170,z0,z148,z2,z3,z4]),(0,[z89,z0,z1,z349,z3,z4]),(0,[z1,z2,z3,z356,z405,z6]),(0,[z0,z1,z3,z4,z6,z280])],[(0,[z0,z1,z999,z3,z4,z6]),(0,[z0,z1,z2,z3,z1000,z6]),(0,[z0,z1001,z2,z3,z4,z6]),(0,[z28,z9,z0,z2,z3,z4]),(0,[z0,z33,z1,z279,z3,z4]),(0,[z9,z0,z2,z42,z3,z4]),(0,[z1002,z0,z2,z3,z4,z6])],[(0,[z1,z107,z736,z3,z4,z6]),(0,[z1003,z0,z2,z3,z4,z6]),(0,[z9,z1004,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z366,z6])],[(0,[z1,z2,z3,z4,z783,z131]),(0,[z2,z281,z3,z4,z17,z6]),(0,[z1005,z0,z2,z3,z4,z6])],[(0,[z0,z1,z168,z3,z204,z6])],[(0,[z0,z2,z3,z4,z1006,z6]),(0,[z89,z0,z1,z96,z274,z6])],[(0,[z0,z1,z2,z3,z1007,z6]),(0,[z0,z1,z237,z3,z4,z486]),(0,[z0,z1,z2,z40,z1008,z4])],[(0,[z28,z1,z2,z3,z4,z494]),(0,[z0,z1009,z2,z3,z4,z6]),(0,[z44,z1,z2,z3,z78,z6]),(0,[z0,z2,z1010,z3,z4,z6]),(0,[z0,z1,z2,z1008,z4,z118])],[(0,[z0,z1,z2,z3,z5,z189]),(0,[z9,z0,z2,z3,z230,z4]),(0,[z0,z140,z99,z2,z3,z4]),(0,[z0,z1,z2,z3,z274,z6])],[(0,[z28,z170,z0,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z4,z1011]),(0,[z0,z1,z2,z154,z3,z356]),(0,[z0,z1,z117,z3,z366,z94]),(0,[z0,z115,z43,z3,z4,z6])],[(0,[z0,z1,z1012,z3,z4,z6]),(0,[z0,z1,z335,z3,z4,z6]),(0,[z0,z1013,z2,z3,z4,z6]),(0,[z9,z90,z117,z2,z3,z4]),(0,[z0,z2,z40,z4,z213,z118])],[(0,[z0,z1,z137,z3,z681,z6]),(0,[z1014,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z1015,z3,z4]),(0,[z14,z1,z2,z3,z15,z48]),(0,[z0,z311,z3,z4,z17,z6]),(0,[z0,z3,z4,z6,z280,z213])],[(0,[z0,z1,z2,z3,z4,z1016]),(0,[z0,z304,z171,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1017])],[(0,[z0,z1,z2,z3,z366,z166]),(0,[z0,z1018,z2,z3,z4,z6])],[(0,[z0,z1019,z2,z3,z4,z6]),(0,[z157,z188,z2,z3,z4,z6]),(0,[z0,z2,z3,z230,z17,z6]),(0,[z0,z1020,z2,z3,z4,z6])],[(0,[z9,z875,z2,z3,z4,z6])],[(0,[z188,z2,z3,z4,z47,z6]),(0,[z0,z1,z1021,z3,z4,z6])],[(0,[z0,z1,z1022,z3,z4,z6]),(0,[z9,z0,z2,z3,z105,z4]),(0,[z398,z1,z2,z3,z47,z6]),(0,[z0,z256,z3,z4,z134,z6])],[(1,[z720,z0,z2,z3,z4])],[(0,[z0,z1,z107,z3,z4,z219])],[(0,[z0,z1,z2,z3,z1023,z4]),(0,[z0,z1024,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z985])],[(0,[z21,z1,z2,z119,z4,z108]),(0,[z0,z2,z154,z3,z4,z17]),(0,[z0,z1,z2,z6,z905,z138])],[(0,[z21,z1,z316,z119,z4,z6]),(0,[z0,z1,z1025,z2,z3,z4]),(0,[z0,z1026,z2,z3,z4,z6]),(0,[z9,z14,z0,z171,z3,z4])],[(0,[z54,z1,z2,z3,z4,z6]),(0,[z28,z1,z2,z3,z67,z6]),(0,[z176,z0,z769,z3,z4,z6]),(0,[z0,z2,z3,z4,z1027,z6])]],
   [[(0,[z14,z0,z1028,z2,z3,z4]),(0,[z0,z1,z2,z3,z1029,z6]),(0,[z0,z2,z272,z115,z3,z4])],[(0,[z1030,z0,z2,z3,z4,z6]),(0,[z21,z1,z2,z774,z4,z6]),(0,[z69,z1,z2,z3,z726,z6])],[(0,[z0,z1031,z2,z3,z4,z6]),(0,[z1,z107,z2,z3,z5,z6]),(0,[z1,z2,z3,z318,z6,z138])],[(0,[z193,z2,z3,z4,z245,z6]),(0,[z0,z1032,z2,z3,z4,z6]),(0,[z0,z33,z1,z2,z3,z230]),(0,[z0,z113,z2,z3,z4,z6]),(0,[z780,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z534,z127,z3]),(0,[z0,z55,z2,z536,z3,z4]),(0,[z120,z0,z1,z2,z74,z138]),(0,[z1033,z0,z2,z3,z4,z6])],[(0,[z2,z3,z318,z198,z4,z6])],[(0,[z577,z0,z2,z3,z8,z4]),(0,[z90,z1,z2,z3,z4,z48]),(0,[z0,z1,z2,z3,z1034,z6])],[(0,[z724,z0,z2,z3,z4,z6]),(0,[z0,z1035,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1036,z6]),(0,[z0,z304,z2,z3,z230,z6]),(0,[z1037,z1,z2,z3,z4,z6]),(0,[z90,z1,z117,z3,z4,z94])],[(0,[z0,z1038,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z953,z219]),(0,[z1,z335,z3,z119,z4,z6]),(0,[z1039,z1,z2,z3,z4,z6]),(0,[z125,z2,z3,z4,z17,z6])],[(0,[z386,z193,z2,z3,z4,z6]),(0,[z9,z340,z0,z2,z3,z4]),(0,[z9,z973,z2,z3,z4,z6])],[(0,[z0,z140,z2,z589,z4,z6]),(0,[z9,z284,z2,z42,z3,z4])],[(0,[z1,z2,z3,z4,z48,z289]),(0,[z0,z1040,z2,z3,z4,z6]),(0,[z28,z2,z3,z4,z130,z131]),(0,[z0,z113,z117,z3,z4,z94]),(0,[z0,z1,z3,z4,z94,z985]),(0,[z260,z1,z2,z3,z222,z6]),(0,[z278,z0,z2,z3,z222,z6])],[(0,[z678,z0,z2,z8,z4,z6]),(0,[z0,z1,z1041,z2,z3,z6])],[(0,[z0,z1,z2,z3,z1042,z6]),(1,[z1,z2,z3,z726,z6]),(0,[z0,z1,z2,z3,z1043,z6]),(0,[z1044,z1,z2,z3,z4,z6]),(0,[z1045,z1,z2,z3,z4,z6])],[(0,[z413,z1,z2,z3,z78,z6]),(0,[z0,z2,z3,z39,z17,z6]),(0,[z0,z1046,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z35,z74])],[(0,[z577,z192,z0,z2,z3,z4]),(0,[z0,z458,z335,z3,z4,z6]),(0,[z1047,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z439]),(0,[z9,z37,z2,z3,z4,z6])]],
   [[(0,[z0,z2,z3,z4,z17,z291]),(0,[z0,z1,z570,z3,z4,z94])],[(0,[z502,z193,z2,z3,z4,z6]),(0,[z343,z2,z3,z4,z23,z6]),(0,[z0,z2,z3,z4,z6,z1048]),(0,[z0,z1,z2,z1008,z4,z6])],[(0,[z0,z1,z1049,z3,z4,z6])],[(0,[z226,z1,z2,z3,z4,z6]),(0,[z0,z1,z171,z3,z4,z6]),(0,[z1050,z0,z2,z3,z4,z6]),(0,[z28,z9,z14,z2,z3,z4]),(0,[z120,z294,z1,z2,z6,z138]),(0,[z1051,z1,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z17,z376]),(0,[z0,z1,z2,z3,z4,z1052]),(0,[z220,z1,z2,z3,z47,z6]),(0,[z0,z88,z2,z8,z4,z6])],[(0,[z0,z1,z2,z3,z967,z6]),(0,[z208,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1053,z6]),(0,[z0,z52,z2,z3,z745,z6]),(0,[z9,z0,z1,z311,z3,z4]),(0,[z0,z1,z122,z4,z6,z350]),(0,[z0,z1,z2,z40,z25,z118])],[(0,[z0,z1,z1054,z3,z4,z6]),(1,[z260,z9,z2,z3,z4]),(0,[z0,z1,z186,z2,z3,z6])],[(0,[z9,z0,z2,z3,z15,z6]),(0,[z1,z2,z3,z4,z6,z1055])],[(0,[z203,z1,z107,z3,z4,z6]),(0,[z848,z0,z2,z3,z4,z6]),(0,[z502,z1,z2,z3,z47,z6]),(0,[z0,z2,z1056,z3,z4,z6]),(0,[z0,z1057,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z461,z4]),(0,[z0,z2,z3,z222,z17,z6]),(0,[z0,z2,z3,z62,z6,z370]),(0,[z0,z1,z2,z1058,z3,z4])],[(0,[z0,z2,z3,z198,z4,z6])],[(0,[z1,z2,z29,z68,z4,z6]),(0,[z1,z2,z3,z15,z48,z6]),(0,[z89,z0,z24,z96,z4,z6]),(0,[z0,z1059,z2,z3,z4,z6]),(0,[z0,z1,z168,z3,z4,z74])],[(0,[z0,z1,z633,z3,z4,z94]),(0,[z1,z656,z2,z3,z47,z6]),(0,[z390,z0,z2,z3,z35,z72])],[(0,[z106,z66,z107,z3,z4,z6]),(0,[z0,z1,z2,z3,z368,z189]),(0,[z0,z1060,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z976,z6]),(0,[z0,z2,z3,z292,z17,z6])],[(0,[z0,z1061,z2,z3,z4,z6]),(0,[z98,z2,z29,z4,z17,z6]),(0,[z0,z1,z2,z3,z1062,z4]),(0,[z260,z2,z3,z4,z17,z6]),(0,[z0,z24,z2,z3,z4,z486])],[(0,[z0,z1,z2,z3,z1063,z4]),(0,[z9,z0,z403,z2,z3,z4]),(0,[z0,z1,z1064,z3,z4,z6]),(0,[z2,z3,z318,z4,z17,z6])],[(0,[z157,z1,z2,z3,z726,z6]),(0,[z1065,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1066,z6]),(0,[z319,z1,z2,z3,z204,z6])]],
   [[(0,[z0,z1,z349,z122,z3,z4]),(0,[z0,z1,z2,z3,z4,z1067])],[(0,[z0,z1,z2,z3,z4,z1068]),(0,[z0,z1,z2,z3,z222,z6])],[(0,[z192,z193,z2,z3,z216,z6]),(0,[z1,z107,z3,z151,z4,z6]),(0,[z69,z2,z3,z47,z17,z6]),(0,[z9,z0,z702,z2,z3,z4]),(1,[z9,z0,z279,z3,z4]),(0,[z0,z1,z2,z3,z4,z1069]),(0,[z9,z2,z42,z281,z3,z4]),(0,[z0,z126,z2,z41,z4,z17])],[(0,[z0,z1,z2,z3,z245,z6]),(0,[z0,z1,z2,z3,z1070,z6]),(0,[z0,z1,z2,z3,z368,z108]),(0,[z343,z2,z3,z4,z17,z6]),(0,[z0,z1,z311,z42,z127,z3])],[(0,[z0,z1071,z2,z3,z4,z6]),(0,[z0,z1072,z2,z3,z4,z6]),(0,[z0,z1073,z2,z3,z4,z6]),(0,[z9,z0,z3,z4,z280,z118]),(0,[z208,z1,z3,z4,z94,z6]),(0,[z0,z1,z3,z711,z4,z6])],[(0,[z0,z1,z2,z3,z230,z6]),(0,[z9,z0,z2,z3,z1074,z6]),(0,[z0,z1,z233,z3,z4,z6]),(0,[z0,z1075,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1076,z6]),(0,[z0,z1,z1077,z3,z4,z6]),(0,[z0,z1078,z2,z3,z4,z6]),(0,[z0,z1,z2,z1079,z3,z4]),(0,[z157,z1,z2,z3,z491,z6]),(0,[z89,z0,z1,z396,z4,z6])],[(0,[z0,z1,z1080,z3,z4,z6]),(0,[z1081,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z767]),(0,[z0,z1,z620,z3,z36,z6])],[(0,[z0,z1,z2,z3,z1082,z6]),(0,[z0,z1,z2,z3,z67,z219]),(0,[z1,z107,z3,z169,z4,z6]),(0,[z0,z1083,z2,z3,z4,z6]),(0,[z0,z188,z2,z3,z47,z6]),(0,[z260,z9,z2,z3,z4,z118]),(0,[z260,z33,z1,z2,z3,z4]),(0,[z1,z2,z3,z1084,z4,z6]),(0,[z0,z1,z1085,z2,z3,z6]),(0,[z0,z1,z2,z42,z127,z3])],[(0,[z90,z1,z2,z3,z4,z494]),(0,[z1086,z0,z1,z2,z3,z4]),(0,[z9,z829,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1087,z6]),(0,[z0,z1088,z2,z3,z4,z6])],[(0,[z0,z46,z335,z3,z4,z6]),(0,[z0,z2,z3,z53,z745,z6]),(0,[z0,z2,z3,z4,z6,z1089]),(0,[z0,z1,z117,z623,z3,z4])],[(0,[z0,z2,z3,z4,z6,z1090]),(0,[z0,z1,z2,z3,z1091,z4]),(0,[z0,z1,z2,z20,z6,z905]),(0,[z2,z281,z115,z3,z4,z6]),(0,[z0,z2,z42,z115,z127,z3])],[(0,[z0,z1,z1092,z3,z4,z6]),(0,[z9,z0,z558,z2,z3,z4]),(0,[z0,z1,z2,z1093,z3,z4]),(0,[z9,z0,z1,z2,z3,z366]),(0,[z0,z1094,z2,z3,z4,z6]),(0,[z1095,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1096,z4])],[(0,[z0,z1097,z2,z3,z4,z6]),(0,[z0,z140,z2,z3,z146,z4]),(0,[z9,z0,z2,z3,z396,z4])],[(0,[z0,z1,z2,z3,z4,z219]),(0,[z0,z1098,z2,z3,z4,z6]),(0,[z390,z0,z2,z3,z41,z4])],[(0,[z9,z0,z2,z3,z4,z882]),(0,[z1099,z0,z2,z3,z4,z6])]],
   [[(0,[z9,z0,z2,z349,z3,z4]),(0,[z9,z0,z2,z3,z4,z213])],[(0,[z9,z106,z107,z3,z4,z6]),(0,[z9,z0,z2,z229,z3,z4]),(0,[z0,z2,z3,z4,z17,z594]),(0,[z1100,z0,z2,z3,z4,z93])],[(0,[z0,z1,z2,z3,z1101,z6]),(0,[z0,z1,z2,z3,z1102,z6]),(0,[z0,z1103,z2,z3,z4,z6])],[(0,[z98,z1,z2,z3,z67,z6]),(0,[z0,z1104,z2,z3,z4,z6]),(0,[z21,z1,z2,z482,z4,z6]),(0,[z0,z1,z1105,z2,z3,z4]),(0,[z9,z203,z0,z2,z3,z4]),(0,[z0,z1,z2,z1106,z3,z4]),(0,[z0,z1,z2,z127,z3,z810])],[(0,[z1107,z1,z2,z3,z4,z6]),(0,[z0,z2,z20,z204,z17,z6]),(0,[z0,z1108,z2,z3,z4,z6])],[(0,[z0,z1,z1109,z2,z3,z4]),(0,[z0,z1110,z2,z3,z4,z6]),(0,[z1,z1111,z2,z3,z4,z6]),(0,[z208,z1,z148,z3,z4,z6]),(0,[z1,z1112,z2,z3,z4,z6]),(0,[z0,z1,z16,z168,z3,z6]),(0,[z0,z311,z115,z3,z4,z6])],[(0,[z9,z0,z2,z3,z4,z112]),(0,[z9,z0,z2,z40,z4,z118])],[(0,[z21,z458,z2,z119,z4,z6]),(1,[z1,z2,z3,z4,z783]),(0,[z0,z2,z3,z25,z6,z213])],[(0,[z0,z1,z2,z3,z4,z1113]),(0,[z0,z1,z2,z3,z5,z108]),(0,[z1,z1114,z2,z3,z4,z6]),(0,[z9,z253,z0,z2,z3,z4]),(0,[z37,z1,z2,z536,z3,z4]),(0,[z284,z1,z311,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1115]),(0,[z1116,z1,z2,z3,z4,z6]),(0,[z1117,z1,z2,z3,z4,z6]),(0,[z9,z0,z1,z237,z3,z4]),(0,[z1095,z0,z2,z3,z4,z166])],[(0,[z14,z1,z279,z3,z4,z48]),(0,[z9,z0,z2,z3,z4,z674]),(0,[z89,z0,z1,z356,z96,z6]),(0,[z390,z0,z117,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1118]),(0,[z9,z282,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1119,z6]),(0,[z0,z1,z168,z3,z6,z138])],[(0,[z26,z27,z3,z4,z17,z6]),(0,[z0,z1120,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z533]),(0,[z0,z140,z2,z7,z4,z291]),(0,[z9,z0,z2,z669,z3,z4])],[(0,[z284,z1,z2,z3,z4,z6]),(0,[z9,z1121,z2,z3,z4,z6])],[(0,[z0,z66,z2,z3,z505,z6]),(1,[z9,z0,z2,z3,z230]),(0,[z63,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z745,z6]),(0,[z120,z0,z1,z2,z6,z138])],[(0,[z89,z0,z45,z96,z4,z6]),(0,[z1,z1122,z2,z3,z4,z6]),(0,[z0,z19,z2,z3,z39,z6]),(0,[z0,z1,z2,z3,z4,z74])]],
   [[(0,[z1,z2,z3,z4,z726,z6]),(0,[z80,z0,z2,z3,z306,z6]),(0,[z0,z1123,z2,z3,z4,z6]),(0,[z0,z1,z16,z3,z786,z6]),(0,[z1124,z1,z2,z3,z4,z6])],[(0,[z90,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1125,z6])],[(0,[z1126,z0,z1,z2,z3,z6]),(0,[z0,z1127,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1128,z108])],[(0,[z0,z2,z3,z4,z6,z1129]),(0,[z0,z304,z2,z3,z15,z6]),(0,[z0,z2,z3,z4,z346,z17]),(0,[z226,z1,z2,z3,z356,z6]),(0,[z0,z2,z3,z4,z6,z1130]),(0,[z120,z319,z1,z2,z6,z138])],[(0,[z577,z0,z2,z3,z4,z23]),(0,[z0,z1,z2,z3,z1131,z6]),(0,[z0,z2,z1132,z536,z3,z4]),(0,[z0,z1133,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1134,z6]),(0,[z9,z0,z42,z43,z3,z4]),(0,[z0,z2,z3,z4,z6,z1135])],[(0,[z0,z2,z3,z1136,z17,z6]),(0,[z0,z113,z2,z3,z366,z6])],[(0,[z0,z1,z2,z3,z1137,z6]),(0,[z26,z1,z2,z3,z67,z6]),(0,[z0,z1,z2,z3,z1138,z6]),(0,[z0,z3,z4,z17,z6,z280]),(0,[z0,z334,z126,z2,z41,z4])],[(0,[z0,z1,z107,z349,z3,z4]),(0,[z54,z1,z2,z3,z274,z6]),(0,[z0,z24,z2,z3,z4,z93]),(0,[z0,z1,z2,z3,z810,z6])],[(0,[z9,z208,z2,z3,z4,z6]),(0,[z0,z1139,z2,z3,z4,z6])],[(0,[z0,z88,z2,z158,z4,z6])],[(0,[z0,z2,z3,z1140,z4,z6]),(0,[z0,z1028,z2,z3,z4,z6])],[(0,[z0,z1141,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z742,z4,z6]),(0,[z260,z9,z2,z3,z4,z6])],[(0,[z0,z1142,z1,z2,z3,z4]),(0,[z0,z2,z3,z35,z17,z72])],[(0,[z0,z1,z2,z3,z4,z1143]),(0,[z0,z139,z171,z3,z4,z6]),(0,[z0,z16,z3,z56,z198,z6])],[(0,[z1144,z1,z2,z3,z4,z6]),(0,[z89,z9,z0,z148,z3,z4]),(0,[z319,z1,z2,z3,z4,z74]),(0,[z0,z1,z2,z127,z3,z314]),(0,[z390,z0,z2,z3,z4,z118])]],
   [[],[(0,[z28,z1,z335,z3,z4,z6]),(0,[z1004,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z42,z3,z35])],[(0,[z9,z0,z2,z573,z3,z4]),(0,[z720,z69,z0,z2,z3,z4]),(0,[z203,z1,z2,z3,z4,z48])],[(0,[z0,z1,z2,z3,z4,z1145]),(0,[z9,z13,z0,z2,z3,z4]),(0,[z9,z0,z2,z3,z191,z4])],[(0,[z9,z0,z465,z2,z3,z4]),(0,[z1,z1146,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z924,z6])],[(0,[z0,z1,z2,z3,z1147,z6])],[(0,[z0,z1,z2,z3,z1148,z6]),(0,[z9,z0,z237,z3,z4,z118]),(0,[z0,z43,z3,z4,z17,z6]),(0,[z1149,z1,z2,z3,z4,z6]),(0,[z0,z1,z237,z3,z4,z34])],[(0,[z0,z2,z3,z53,z6,z370]),(0,[z37,z55,z2,z3,z4,z6])],[(0,[z26,z9,z27,z3,z4,z6]),(0,[z9,z0,z2,z536,z3,z4])],[(0,[z9,z0,z77,z2,z3,z4]),(0,[z0,z2,z3,z505,z17,z6]),(0,[z59,z1,z2,z3,z47,z6]),(0,[z0,z1,z1150,z3,z4,z6]),(0,[z0,z1,z83,z244,z4,z6]),(1,[z0,z1,z3,z4,z985]),(0,[z0,z1,z237,z3,z25,z6])],[(0,[z1151,z0,z2,z3,z4,z6]),(0,[z448,z1,z107,z3,z4,z6])],[(0,[z9,z177,z0,z2,z3,z4]),(0,[z0,z1,z237,z3,z4,z72])],[(0,[z192,z193,z2,z3,z4,z6]),(0,[z21,z1,z2,z119,z4,z6]),(0,[z0,z1,z2,z3,z146,z47]),(0,[z9,z0,z2,z3,z35,z87]),(0,[z0,z1,z2,z3,z810,z4])],[(0,[z0,z2,z3,z1152,z4,z6])],[(0,[z0,z2,z3,z4,z17,z494]),(0,[z9,z0,z2,z3,z4,z132]),(0,[z208,z1,z2,z3,z274,z6])],[(0,[z226,z1,z335,z3,z4,z6]),(0,[z0,z403,z19,z2,z3,z4]),(0,[z9,z1116,z2,z3,z4,z6]),(0,[z9,z284,z0,z2,z3,z4]),(0,[z1153,z1,z2,z3,z4,z6]),(0,[z0,z1,z148,z3,z670,z4])]],
   [[(0,[z21,z2,z119,z4,z17,z6]),(0,[z0,z139,z2,z3,z230,z6]),(0,[z60,z0,z2,z618,z4,z6]),(0,[z524,z0,z2,z3,z23,z6]),(0,[z1154,z1,z2,z3,z4,z6])],[(0,[z0,z1155,z2,z3,z4,z6]),(0,[z1,z2,z3,z774,z4,z6]),(0,[z9,z0,z2,z154,z3,z4]),(0,[z0,z1156,z2,z3,z4,z6])],[(0,[z9,z0,z2,z3,z4,z144]),(0,[z0,z1,z2,z3,z15,z6]),(0,[z0,z1,z3,z4,z6,z1157]),(0,[z0,z465,z3,z4,z6,z165]),(0,[z0,z1,z186,z2,z154,z3]),(0,[z1,z2,z3,z35,z318,z6])],[(0,[z0,z1,z2,z1158,z3,z4]),(0,[z0,z1,z1159,z3,z4,z6]),(0,[z1,z2,z774,z119,z4,z6]),(0,[z9,z0,z2,z3,z4,z295]),(0,[z1,z1160,z2,z3,z4,z6]),(0,[z0,z2,z1161,z3,z4,z6])],[(0,[z1,z16,z3,z56,z318,z6])],[(0,[z0,z409,z311,z3,z4,z6])],[(0,[z0,z403,z2,z3,z4,z17]),(0,[z0,z1,z2,z3,z4,z1162]),(0,[z9,z0,z2,z241,z3,z4]),(0,[z0,z1,z2,z3,z292,z486])],[(0,[z0,z1,z316,z3,z368,z6]),(0,[z0,z52,z2,z3,z53,z6]),(0,[z9,z0,z2,z331,z3,z4]),(0,[z764,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1163,z6]),(0,[z0,z1,z2,z3,z4,z1164]),(0,[z0,z148,z3,z4,z412,z34]),(0,[z0,z1,z2,z127,z3,z25])],[(0,[z28,z9,z2,z3,z4,z47]),(0,[z0,z1,z1165,z2,z3,z4]),(0,[z0,z1166,z2,z3,z4,z6]),(0,[z0,z1,z3,z4,z94,z439]),(0,[z0,z2,z3,z198,z4,z166])],[(0,[z0,z243,z2,z3,z146,z4]),(0,[z0,z1,z1167,z3,z4,z6]),(0,[z0,z409,z2,z3,z4,z6])],[(0,[z1,z2,z29,z4,z6,z330]),(0,[z260,z1,z2,z40,z4,z118]),(0,[z278,z0,z2,z40,z4,z118])],[(0,[z0,z1,z2,z3,z4,z1168]),(0,[z1,z2,z3,z4,z6,z783]),(0,[z153,z0,z578,z3,z4,z6]),(0,[z0,z1,z2,z3,z1169,z6]),(0,[z1,z2,z281,z127,z3,z6])],[(0,[z176,z0,z195,z3,z4,z6]),(0,[z0,z1,z2,z3,z1170,z6]),(0,[z9,z90,z2,z3,z4,z6]),(0,[z1,z117,z125,z3,z4,z94]),(0,[z120,z0,z1,z2,z295,z138])],[(0,[z577,z1,z2,z3,z4,z47]),(0,[z0,z421,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z189]),(0,[z63,z0,z2,z3,z356,z6]),(0,[z0,z1,z1171,z2,z3,z4]),(0,[z0,z1172,z2,z3,z4,z6])],[(0,[z0,z1173,z2,z3,z4,z6]),(0,[z1,z27,z3,z4,z312,z6]),(0,[z28,z2,z3,z4,z17,z131]),(0,[z60,z0,z2,z8,z4,z6]),(0,[z208,z1,z83,z3,z4,z6])]],
   [[(0,[z0,z1174,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1074,z6]),(0,[z0,z1175,z2,z3,z4,z6]),(0,[z319,z1,z2,z3,z6,z138])],[(0,[z0,z2,z3,z4,z6,z801])],[(0,[z1,z148,z27,z3,z4,z48]),(0,[z9,z0,z2,z3,z4,z654])],[(0,[z0,z1,z2,z3,z1176,z6]),(0,[z577,z0,z181,z2,z3,z4]),(0,[z28,z1,z171,z3,z4,z6]),(0,[z120,z9,z0,z2,z6,z138]),(0,[z0,z2,z3,z4,z904,z6]),(0,[z0,z1177,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1178,z6]),(0,[z0,z1,z43,z127,z3,z6])],[(0,[z89,z0,z247,z96,z4,z6]),(0,[z1179,z0,z1,z2,z3,z4]),(0,[z1180,z1,z2,z3,z4,z6])],[(0,[z0,z1181,z2,z3,z4,z6]),(0,[z9,z2,z3,z405,z4,z6]),(0,[z0,z251,z168,z3,z4,z6]),(0,[z0,z1,z431,z2,z41,z4])],[(0,[z0,z2,z3,z4,z17,z6]),(0,[z176,z0,z2,z3,z133,z4]),(0,[z9,z0,z137,z3,z36,z6])],[(0,[z0,z1,z2,z1182,z3,z4]),(0,[z14,z1,z599,z2,z3,z4]),(0,[z1183,z0,z2,z3,z4,z6])],[(0,[z0,z1142,z188,z2,z3,z4]),(0,[z319,z1,z233,z3,z4,z6])],[(0,[z554,z1,z2,z3,z47,z6]),(0,[z28,z9,z369,z2,z3,z4])],[(0,[z0,z140,z2,z608,z4,z6]),(0,[z9,z0,z2,z3,z368,z6]),(0,[z0,z2,z3,z146,z53,z4]),(0,[z9,z0,z237,z3,z4,z6]),(0,[z0,z2,z3,z1184,z17,z6]),(0,[z1,z2,z3,z4,z6,z1185]),(0,[z1186,z0,z2,z3,z4,z6])],[(0,[z0,z2,z3,z1187,z4,z6]),(0,[z0,z1188,z2,z3,z4,z6]),(0,[z9,z0,z2,z596,z3,z4]),(0,[z0,z2,z3,z1189,z4,z6])],[(0,[z0,z1,z316,z3,z5,z6])],[(0,[z0,z1,z736,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1190]),(0,[z9,z0,z2,z3,z4,z585]),(0,[z343,z52,z2,z3,z4,z6]),(0,[z89,z0,z1,z711,z4,z6]),(0,[z0,z1191,z2,z3,z4,z6])],[(0,[z0,z141,z181,z3,z4,z6]),(0,[z0,z1,z1192,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1193]),(0,[z125,z19,z2,z3,z4,z6]),(0,[z0,z1194,z2,z3,z4,z6])],[(0,[z0,z1,z1195,z3,z4,z6]),(0,[z193,z2,z3,z47,z23,z6]),(0,[z1,z188,z2,z3,z47,z6]),(0,[z9,z0,z2,z3,z62,z4])]],
   [[(0,[z1196,z0,z2,z3,z4,z6]),(0,[z0,z1197,z2,z3,z4,z6]),(0,[z0,z1,z2,z462,z4,z118])],[(0,[z9,z0,z2,z3,z4,z257]),(0,[z9,z0,z2,z3,z4,z486]),(0,[z0,z1,z2,z4,z6,z905]),(0,[z0,z1,z2,z40,z4,z118])],[(0,[z0,z1,z1198,z3,z4,z6]),(0,[z9,z0,z99,z2,z3,z4])],[(0,[z1199,z0,z2,z3,z4,z6]),(0,[z1200,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z17,z166]),(0,[z0,z1,z2,z3,z1201,z6])],[(0,[z0,z141,z769,z3,z4,z6]),(0,[z226,z1,z186,z2,z3,z6]),(0,[z0,z1,z2,z20,z73,z6]),(0,[z90,z1,z2,z3,z366,z6]),(0,[z0,z1,z237,z127,z3,z4])],[(0,[z98,z1,z335,z3,z4,z6]),(0,[z1,z2,z3,z5,z48,z6]),(0,[z0,z1,z1202,z3,z4,z6])],[(0,[z0,z303,z2,z3,z4,z6]),(0,[z0,z1,z1203,z3,z4,z6]),(0,[z9,z0,z2,z3,z541,z4]),(0,[z319,z2,z3,z4,z17,z6]),(0,[z89,z0,z1,z96,z4,z486])],[(1,[z193,z2,z3,z245,z6]),(0,[z9,z0,z2,z3,z25,z118]),(0,[z0,z2,z3,z1204,z4,z6])],[(0,[z176,z577,z0,z2,z3,z4]),(0,[z0,z1205,z2,z3,z4,z6]),(0,[z1206,z0,z2,z3,z4,z6])],[(0,[z1,z171,z3,z4,z48,z6]),(0,[z9,z0,z256,z2,z3,z4]),(0,[z1207,z1,z2,z3,z4,z6]),(0,[z294,z1,z168,z3,z4,z6]),(0,[z0,z1,z168,z3,z4,z295])],[(0,[z0,z1,z1208,z3,z4,z6]),(0,[z454,z577,z0,z2,z3,z4]),(0,[z0,z2,z3,z4,z6,z1209])],[(0,[z9,z0,z2,z3,z505,z6]),(0,[z0,z2,z1210,z3,z4,z6])],[(0,[z0,z1211,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z25,z72])],[(0,[z0,z2,z3,z4,z1129,z494]),(0,[z54,z2,z3,z4,z17,z6]),(0,[z1212,z0,z2,z3,z4,z6])],[(0,[z577,z157,z1,z2,z3,z4]),(0,[z0,z181,z769,z3,z4,z6]),(0,[z60,z0,z2,z742,z4,z6]),(0,[z9,z0,z2,z3,z1213,z6]),(0,[z2,z3,z45,z405,z4,z6]),(0,[z319,z1,z137,z2,z3,z6])],[(0,[z9,z0,z83,z122,z4,z6]),(0,[z9,z0,z19,z2,z3,z4]),(0,[z1,z2,z3,z4,z1214,z6]),(0,[z0,z1,z3,z25,z6,z280]),(0,[z0,z1215,z2,z3,z4,z6])]],
   [[(0,[z0,z24,z2,z3,z292,z6]),(0,[z0,z1,z3,z786,z36,z6])],[(0,[z89,z208,z1,z96,z4,z6]),(0,[z0,z1,z2,z3,z292,z93])],[(0,[z0,z140,z2,z3,z133,z4]),(0,[z0,z1,z1216,z3,z4,z6]),(0,[z1,z2,z42,z281,z127,z3])],[(0,[z0,z1,z171,z3,z230,z6]),(0,[z0,z2,z3,z1217,z4,z6]),(0,[z0,z1,z1218,z2,z3,z4]),(0,[z0,z1,z237,z126,z3,z4]),(0,[z0,z334,z2,z3,z41,z4])],[(0,[z0,z2,z3,z216,z17,z6]),(0,[z0,z1,z349,z3,z4,z36])],[(0,[z0,z1,z2,z3,z1219,z6]),(0,[z21,z46,z2,z119,z4,z6]),(0,[z0,z1,z2,z3,z1184,z6]),(0,[z0,z247,z2,z3,z4,z486]),(0,[z0,z1,z2,z3,z4,z1220])],[(0,[z1221,z0,z2,z3,z4,z6]),(0,[z9,z0,z1028,z2,z3,z4]),(0,[z9,z0,z2,z3,z4,z17]),(0,[z0,z1,z1222,z3,z4,z6])],[(0,[z192,z193,z2,z3,z245,z6]),(0,[z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z1223,z6]),(0,[z0,z1224,z2,z3,z4,z6]),(0,[z28,z61,z1,z2,z3,z4]),(0,[z0,z137,z3,z36,z17,z6]),(0,[z0,z1,z1225,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1226,z6]),(0,[z0,z1,z3,z4,z985,z34])],[(0,[z26,z1,z335,z3,z4,z6]),(0,[z0,z421,z2,z3,z4,z494]),(0,[z1,z2,z3,z726,z47,z6]),(0,[z390,z0,z2,z3,z35,z4])],[(0,[z0,z1227,z2,z3,z4,z6]),(0,[z0,z251,z2,z3,z4,z6]),(0,[z0,z2,z551,z3,z4,z17])],[(0,[z0,z1228,z1,z2,z3,z4]),(0,[z0,z2,z3,z4,z6,z412]),(0,[z9,z0,z673,z2,z3,z4]),(0,[z0,z1,z1229,z3,z4,z6]),(0,[z0,z1,z2,z41,z1008,z4])],[(0,[z106,z1,z107,z3,z4,z494]),(0,[z9,z0,z2,z3,z4,z314]),(0,[z0,z1,z186,z3,z36,z6]),(0,[z0,z1,z258,z3,z36,z6]),(0,[z1,z2,z1230,z3,z4,z6])],[(0,[z0,z1231,z2,z3,z4,z6]),(0,[z0,z139,z2,z3,z15,z6]),(0,[z1,z125,z2,z3,z39,z6])],[(0,[z0,z1,z2,z3,z4,z1232]),(0,[z0,z1,z316,z3,z4,z189]),(0,[z9,z0,z2,z3,z84,z4])],[(0,[z0,z1233,z2,z3,z4,z6]),(0,[z89,z0,z1,z349,z96,z4]),(0,[z90,z113,z2,z3,z4,z6]),(0,[z0,z334,z117,z2,z3,z4]),(0,[z1,z2,z40,z4,z315,z118])]],
   [[(0,[z1,z633,z2,z3,z4,z48]),(0,[z0,z458,z2,z3,z368,z6]),(0,[z0,z181,z2,z3,z146,z4]),(0,[z9,z0,z2,z3,z4,z308]),(0,[z1234,z1,z2,z3,z4,z6]),(0,[z0,z1,z126,z2,z1008,z4])],[(0,[z282,z1,z2,z3,z4,z6]),(0,[z0,z52,z2,z3,z631,z6]),(0,[z0,z2,z3,z4,z1128,z6]),(0,[z0,z2,z3,z4,z6,z1235]),(0,[z0,z1,z237,z3,z4,z131]),(0,[z9,z0,z279,z3,z4,z6]),(0,[z226,z2,z3,z4,z17,z6])],[(0,[z9,z0,z2,z3,z4,z614]),(0,[z69,z303,z2,z3,z47,z6]),(0,[z0,z140,z2,z7,z4,z6]),(0,[z9,z0,z2,z41,z4,z118]),(0,[z0,z1236,z2,z3,z4,z6])],[(0,[z577,z0,z140,z2,z3,z4]),(0,[z0,z1237,z2,z3,z4,z6]),(0,[z0,z1,z83,z128,z4,z6]),(0,[z0,z1238,z2,z3,z4,z6]),(0,[z0,z1,z1239,z3,z4,z6]),(0,[z224,z0,z2,z298,z4,z6]),(0,[z208,z2,z3,z4,z17,z6]),(0,[z0,z2,z536,z3,z4,z17])],[],[(0,[z9,z0,z2,z3,z460,z4]),(0,[z0,z187,z168,z3,z4,z6])],[(0,[z157,z1,z2,z3,z78,z6]),(0,[z28,z170,z2,z3,z4,z131]),(0,[z0,z574,z2,z3,z4,z17]),(0,[z0,z1,z2,z3,z1136,z6]),(0,[z1240,z0,z2,z3,z4,z6])],[(0,[z28,z9,z61,z2,z3,z4]),(0,[z10,z282,z2,z3,z23,z6]),(0,[z9,z0,z2,z272,z3,z4]),(0,[z260,z9,z1,z2,z3,z4]),(0,[z0,z1,z2,z436,z204,z6]),(0,[z0,z1,z2,z241,z127,z3])],[(0,[z21,z1,z335,z119,z4,z6]),(0,[z0,z1,z2,z3,z4,z1241]),(0,[z0,z33,z2,z3,z4,z767])],[(0,[z0,z2,z3,z1242,z4,z6]),(0,[z0,z19,z2,z3,z4,z6]),(0,[z0,z922,z2,z154,z3,z4]),(0,[z0,z55,z16,z3,z56,z6])],[(0,[z0,z1,z1243,z3,z4,z6]),(0,[z0,z2,z970,z3,z4,z6]),(0,[z319,z251,z2,z3,z4,z6])],[(0,[z0,z421,z2,z3,z67,z6]),(0,[z0,z1244,z2,z3,z4,z6]),(0,[z0,z2,z3,z1245,z4,z6]),(0,[z9,z317,z0,z2,z3,z4]),(0,[z1246,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1247])],[(0,[z1,z2,z3,z405,z4,z6]),(0,[z0,z1,z2,z3,z4,z1248]),(0,[z0,z1,z403,z2,z3,z4]),(0,[z9,z0,z2,z3,z4,z93]),(0,[z1249,z0,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z1250])],[],[(0,[z106,z1,z107,z3,z67,z6]),(0,[z294,z1,z2,z3,z4,z6]),(0,[z360,z1,z2,z3,z47,z6]),(0,[z1251,z1,z2,z3,z4,z6]),(1,[z0,z2,z3,z4,z767]),(0,[z0,z1,z2,z3,z4,z295])],[(0,[z0,z1,z2,z1252,z3,z4]),(0,[z190,z1,z2,z119,z4,z6]),(0,[z63,z0,z186,z2,z3,z6]),(0,[z0,z1,z1253,z2,z3,z4]),(0,[z260,z1,z237,z3,z4,z6]),(0,[z278,z0,z237,z3,z4,z6])]],
   [[(0,[z9,z14,z2,z3,z4,z48]),(0,[z9,z0,z2,z3,z35,z56]),(0,[z0,z1,z2,z1254,z3,z4]),(0,[z1,z2,z3,z222,z6,z315])],[(0,[z0,z140,z2,z7,z133,z4]),(0,[z89,z0,z1,z96,z4,z93]),(0,[z0,z1255,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1256,z6]),(0,[z0,z1,z2,z1257,z3,z4]),(0,[z0,z2,z3,z1258,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1259]),(0,[z2,z3,z4,z17,z6,z315])],[(0,[z106,z1,z107,z3,z4,z6]),(0,[z1260,z1,z2,z3,z4,z6]),(0,[z0,z334,z2,z3,z4,z118])],[(0,[z0,z458,z2,z3,z5,z6]),(0,[z0,z1,z2,z229,z127,z3]),(0,[z0,z2,z3,z4,z1261,z6]),(0,[z1,z2,z3,z4,z6,z1262]),(0,[z0,z1,z2,z3,z1263,z6]),(0,[z0,z2,z1264,z3,z4,z6])],[(0,[z1265,z0,z1,z3,z4,z6]),(0,[z0,z1,z1266,z3,z4,z6]),(0,[z454,z9,z0,z2,z3,z4]),(0,[z1,z2,z3,z119,z67,z6]),(0,[z0,z1267,z2,z3,z4,z6]),(0,[z390,z0,z2,z3,z4,z6]),(0,[z0,z1268,z2,z3,z4,z6])],[(0,[z0,z1,z1269,z3,z4,z6]),(0,[z0,z1270,z2,z3,z4,z6])],[(0,[z0,z707,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z108]),(0,[z9,z0,z2,z3,z4,z387]),(0,[z1271,z1,z2,z3,z4,z6]),(0,[z0,z2,z115,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z324]),(0,[z2,z991,z3,z4,z17,z6])],[(0,[z0,z1,z2,z3,z1272,z6]),(0,[z9,z0,z1,z2,z3,z25]),(0,[z0,z16,z3,z56,z17,z6])],[(0,[z0,z2,z349,z3,z45,z4])],[(0,[z0,z46,z2,z3,z368,z6]),(0,[z0,z1,z2,z3,z1273,z6]),(0,[z0,z1274,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z17,z219])],[(0,[z242,z1,z2,z3,z47,z6]),(0,[z0,z1,z2,z3,z4,z1275]),(0,[z0,z1,z2,z3,z4,z1276]),(0,[z0,z1,z2,z3,z1277,z6]),(0,[z893,z0,z2,z3,z4,z6]),(0,[z0,z237,z3,z4,z17,z6])],[(0,[z0,z1,z2,z3,z505,z494]),(0,[z0,z1,z2,z349,z3,z4]),(0,[z120,z0,z251,z2,z6,z138])],[(0,[z0,z1,z2,z3,z1278,z6]),(0,[z9,z0,z2,z3,z35,z72]),(0,[z0,z1,z126,z2,z625,z4]),(0,[z0,z1,z233,z3,z4,z74])]],
   [[(0,[z0,z2,z3,z15,z17,z6]),(0,[z0,z1,z1279,z3,z4,z6]),(0,[z9,z0,z2,z3,z625,z4]),(0,[z9,z0,z43,z3,z4,z6]),(0,[z0,z247,z2,z3,z4,z93]),(0,[z284,z1,z2,z42,z127,z3])],[(0,[z0,z193,z2,z3,z146,z4]),(0,[z0,z1280,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z146,z4]),(0,[z152,z0,z2,z3,z87,z6]),(0,[z9,z54,z2,z3,z4,z6]),(0,[z0,z1,z122,z711,z4,z6]),(0,[z0,z1,z137,z3,z36,z6])],[(0,[z285,z0,z2,z3,z23,z6]),(0,[z0,z1,z2,z3,z4,z1281]),(0,[z0,z1,z2,z3,z4,z1282]),(0,[z106,z107,z3,z4,z17,z6]),(0,[z28,z1,z2,z3,z15,z6]),(0,[z0,z2,z3,z4,z213,z291]),(0,[z9,z0,z31,z2,z3,z4]),(0,[z1,z16,z2,z3,z318,z6]),(0,[z0,z1,z3,z4,z6,z985])],[(0,[z0,z186,z2,z3,z17,z6]),(0,[z1283,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1284,z4]),(0,[z1,z311,z281,z3,z4,z6])],[(0,[z0,z1,z2,z3,z368,z6]),(0,[z0,z1,z2,z3,z4,z1285]),(0,[z170,z0,z117,z2,z3,z4]),(0,[z0,z1,z2,z3,z1286,z6]),(0,[z0,z2,z908,z3,z4,z6]),(0,[z0,z1,z237,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1287]),(0,[z0,z2,z7,z404,z4,z6]),(0,[z1288,z0,z2,z3,z4,z6])],[(0,[z85,z661,z2,z3,z4,z6]),(0,[z0,z1,z2,z1289,z3,z4]),(0,[z0,z1,z2,z3,z1290,z6]),(0,[z157,z2,z3,z78,z17,z6])],[(0,[z85,z1,z2,z3,z245,z6]),(0,[z0,z1,z279,z3,z4,z131]),(0,[z0,z1,z1291,z3,z4,z6]),(0,[z9,z0,z148,z3,z4,z34]),(0,[z9,z0,z102,z2,z3,z4]),(0,[z9,z90,z1,z2,z3,z4]),(0,[z64,z0,z148,z3,z4,z34]),(0,[z0,z1,z237,z40,z3,z4])],[(0,[z1292,z0,z2,z3,z4,z6]),(0,[z9,z0,z126,z2,z41,z4]),(0,[z0,z1,z333,z3,z56,z6]),(0,[z1099,z0,z2,z3,z4,z74]),(0,[z0,z1,z42,z43,z127,z3])],[(0,[z433,z1,z2,z3,z47,z6]),(0,[z0,z1,z2,z3,z146,z78]),(0,[z9,z0,z2,z3,z482,z4]),(0,[z0,z187,z2,z3,z4,z6]),(0,[z0,z1293,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1178,z74])],[(0,[z325,z9,z0,z2,z3,z4]),(0,[z1,z2,z1294,z3,z4,z6]),(0,[z0,z1295,z2,z3,z4,z6]),(0,[z954,z0,z2,z3,z4,z295])],[(0,[z1,z707,z2,z3,z4,z6]),(0,[z309,z1,z2,z119,z4,z6]),(0,[z0,z1,z237,z3,z4,z48]),(0,[z0,z2,z3,z356,z17,z6]),(0,[z0,z1,z2,z3,z4,z486])],[(0,[z0,z304,z279,z3,z4,z6]),(0,[z0,z1,z99,z2,z3,z4]),(0,[z9,z2,z281,z3,z4,z6]),(0,[z0,z2,z3,z4,z17,z74]),(0,[z0,z2,z154,z831,z3,z4]),(0,[z1296,z1,z2,z3,z4,z6])],[(0,[z9,z0,z194,z2,z3,z4]),(0,[z0,z1,z2,z341,z204,z6])],[(0,[z0,z1,z2,z3,z1297,z6]),(0,[z0,z1,z2,z3,z35,z654]),(0,[z14,z1,z2,z3,z4,z783]),(0,[z90,z2,z3,z4,z17,z6]),(0,[z0,z1,z2,z3,z6,z905])]],
   [[(0,[z0,z46,z2,z3,z5,z6]),(0,[z0,z2,z3,z368,z17,z6]),(0,[z9,z0,z2,z3,z35,z47]),(0,[z1298,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z115,z3,z4]),(0,[z0,z1,z2,z3,z4,z1299]),(0,[z89,z0,z1,z154,z96,z4]),(0,[z0,z2,z536,z3,z198,z4])],[(0,[z0,z1300,z2,z3,z4,z6]),(0,[z1301,z0,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z446,z4]),(0,[z9,z0,z2,z3,z4,z419]),(0,[z0,z1,z1302,z3,z4,z6])],[(0,[z0,z181,z3,z648,z4,z6]),(0,[z9,z0,z2,z3,z41,z4]),(0,[z64,z0,z2,z3,z41,z4])],[(1,[z0,z2,z742,z4,z6]),(0,[z0,z2,z3,z1303,z4,z6]),(0,[z1,z2,z281,z3,z35,z6]),(0,[z0,z2,z3,z35,z65,z72])],[(0,[z14,z304,z2,z3,z4,z48]),(0,[z0,z1,z2,z1304,z3,z4])],[(0,[z617,z9,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1305]),(0,[z0,z1,z2,z3,z4,z1306])],[(0,[z0,z1,z2,z3,z505,z6]),(0,[z0,z1307,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1308]),(0,[z0,z2,z3,z366,z17,z6]),(0,[z0,z2,z3,z1309,z4,z6])],[(0,[z0,z458,z2,z3,z4,z189]),(0,[z9,z2,z3,z4,z6,z315])],[(0,[z0,z1,z3,z4,z6,z1310]),(0,[z0,z334,z2,z3,z4,z6]),(0,[z60,z0,z2,z298,z4,z6]),(0,[z0,z1,z2,z379,z4,z118]),(0,[z0,z1,z2,z3,z1311,z6]),(0,[z1312,z1,z2,z3,z4,z6])],[(0,[z523,z9,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z1213,z6]),(0,[z0,z1,z2,z3,z1313,z6]),(0,[z1,z2,z1314,z3,z4,z6])],[(0,[z28,z9,z2,z27,z3,z4]),(0,[z90,z33,z1,z2,z3,z4]),(0,[z0,z1,z83,z122,z4,z6]),(0,[z1315,z1,z2,z3,z4,z6]),(0,[z319,z187,z2,z3,z4,z6])],[(0,[z0,z1,z3,z4,z94,z486]),(0,[z1316,z0,z2,z3,z4,z6]),(0,[z1317,z0,z2,z3,z4,z6]),(0,[z0,z1318,z2,z3,z4,z6]),(0,[z1,z2,z1319,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1320])],[(0,[z0,z1,z1321,z2,z3,z4]),(0,[z9,z0,z148,z16,z3,z4]),(0,[z9,z0,z2,z20,z204,z6])],[(0,[z1,z2,z736,z3,z4,z6]),(0,[z9,z0,z117,z2,z3,z4]),(0,[z9,z0,z148,z578,z3,z4]),(0,[z0,z1,z711,z96,z4,z6]),(0,[z37,z1,z16,z3,z56,z6]),(0,[z64,z0,z117,z2,z3,z4])],[(0,[z577,z85,z0,z2,z3,z4]),(0,[z1121,z1,z2,z3,z4,z6]),(0,[z1100,z0,z2,z3,z4,z6]),(0,[z1322,z0,z1,z2,z3,z6])]],
   [[(0,[z157,z1,z2,z3,z259,z6]),(0,[z0,z1,z2,z3,z4,z1323]),(0,[z0,z2,z199,z4,z6,z324]),(0,[z1324,z1,z2,z3,z4,z6]),(0,[z260,z1,z2,z3,z25,z6])],[(0,[z28,z9,z2,z3,z4,z131]),(0,[z0,z343,z2,z3,z23,z6]),(0,[z0,z33,z1,z311,z3,z4]),(0,[z0,z1,z186,z2,z349,z3])],[(0,[z0,z1,z2,z1325,z3,z4]),(0,[z0,z1,z2,z3,z1326,z6])],[(0,[z0,z2,z3,z4,z6,z1327]),(0,[z9,z0,z279,z2,z3,z4]),(0,[z0,z1,z3,z96,z292,z6]),(0,[z0,z2,z3,z1328,z4,z6])],[(0,[z0,z1,z2,z3,z1329,z6]),(0,[z0,z1,z1330,z3,z4,z6])],[(0,[z1,z2,z3,z1331,z4,z6])],[(0,[z9,z0,z117,z2,z3,z39]),(0,[z9,z0,z2,z3,z455,z4]),(0,[z0,z1,z2,z536,z3,z4]),(0,[z1,z2,z536,z3,z318,z4])],[(0,[z0,z1,z690,z3,z36,z6])],[(0,[z0,z1,z316,z3,z4,z108]),(0,[z0,z2,z3,z5,z17,z6]),(0,[z9,z69,z2,z3,z47,z6]),(0,[z0,z2,z3,z745,z23,z6]),(0,[z0,z1,z3,z56,z786,z6]),(0,[z0,z1,z168,z127,z3,z6])],[(0,[z0,z256,z195,z3,z4,z6]),(0,[z0,z444,z2,z3,z4,z6]),(0,[z1332,z1,z2,z3,z4,z6]),(0,[z226,z1,z2,z349,z3,z4]),(0,[z0,z1,z2,z271,z4,z118])],[(0,[z0,z2,z3,z4,z6,z1333]),(0,[z0,z1334,z2,z3,z4,z6]),(0,[z1335,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1336]),(0,[z9,z157,z2,z3,z78,z6]),(0,[z9,z0,z2,z3,z491,z4]),(0,[z1,z1337,z2,z3,z4,z6]),(0,[z1338,z1,z2,z3,z4,z6])],[(0,[z0,z1,z279,z3,z4,z6]),(0,[z9,z294,z2,z3,z4,z6]),(0,[z0,z1,z148,z3,z4,z486]),(0,[z0,z2,z154,z3,z45,z4]),(0,[z0,z19,z2,z3,z366,z6]),(0,[z0,z1,z2,z3,z1008,z4])],[(0,[z0,z1,z2,z3,z1339,z6]),(0,[z260,z1,z2,z3,z4,z108]),(0,[z0,z1,z2,z1340,z3,z6]),(0,[z0,z409,z2,z42,z127,z3])],[(0,[z0,z1,z2,z774,z4,z6]),(0,[z9,z0,z2,z3,z25,z6]),(0,[z0,z1341,z2,z3,z4,z6])],[(0,[z185,z243,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1342,z6]),(0,[z0,z188,z2,z3,z78,z6]),(0,[z0,z2,z42,z970,z3,z4]),(0,[z0,z1,z2,z154,z3,z4]),(0,[z0,z2,z3,z4,z6,z1343])]],
   [[(0,[z0,z99,z2,z3,z4,z17]),(0,[z0,z1,z2,z3,z4,z1344]),(0,[z9,z0,z2,z3,z39,z6]),(0,[z120,z0,z1,z2,z6,z905])],[(0,[z0,z251,z2,z3,z4,z74]),(1,[z0,z1,z2,z6,z905])],[(0,[z0,z188,z2,z3,z4,z6]),(0,[z0,z46,z2,z3,z4,z189]),(0,[z9,z0,z2,z3,z4,z359]),(0,[z969,z0,z2,z3,z4,z486]),(0,[z1345,z0,z2,z3,z4,z6])],[(0,[z14,z1,z2,z3,z4,z48]),(0,[z0,z1,z279,z3,z4,z48]),(0,[z0,z2,z3,z8,z146,z4]),(0,[z9,z0,z2,z3,z4,z118]),(0,[z64,z0,z2,z3,z4,z118])],[(0,[z1,z221,z27,z3,z4,z6]),(0,[z1,z2,z229,z3,z4,z48]),(0,[z1346,z1,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z4,z291]),(0,[z9,z0,z2,z3,z292,z6]),(0,[z0,z2,z3,z4,z1006,z295])],[(0,[z1,z1347,z2,z3,z4,z6]),(0,[z0,z1,z693,z2,z41,z4]),(0,[z1348,z0,z2,z3,z4,z6]),(0,[z226,z63,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1349,z6])],[(0,[z190,z0,z1,z2,z6,z138]),(0,[z0,z24,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1350,z6]),(0,[z1351,z1,z2,z3,z4,z6]),(0,[z10,z0,z2,z272,z3,z23]),(0,[z0,z1,z3,z4,z6,z1352])],[(0,[z37,z1,z2,z3,z4,z6]),(0,[z0,z421,z2,z3,z4,z219]),(0,[z9,z0,z2,z3,z4,z532]),(0,[z28,z1,z2,z3,z5,z6]),(0,[z0,z1353,z2,z3,z4,z6]),(0,[z197,z9,z0,z2,z3,z4]),(0,[z0,z2,z3,z274,z17,z6]),(0,[z0,z1,z2,z3,z4,z93])],[(0,[z0,z1,z1354,z3,z4,z6]),(0,[z0,z2,z3,z4,z17,z767])],[(0,[z89,z0,z96,z4,z17,z6]),(0,[z89,z0,z1,z96,z292,z6]),(0,[z0,z1355,z2,z3,z4,z6])],[(0,[z577,z0,z1,z2,z3,z4]),(0,[z0,z140,z2,z236,z4,z6])],[(0,[z1356,z0,z2,z3,z4,z6]),(0,[z1357,z0,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z35,z78]),(0,[z1358,z0,z2,z3,z4,z6]),(0,[z9,z0,z2,z3,z441,z4]),(0,[z0,z1,z117,z3,z4,z985])],[(0,[z0,z1,z2,z3,z4,z189]),(0,[z9,z0,z316,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1359]),(0,[z170,z0,z2,z3,z41,z4]),(0,[z9,z0,z304,z2,z3,z4]),(0,[z0,z33,z2,z3,z4,z213])],[(0,[z0,z1,z2,z3,z1360,z6])],[(0,[z9,z0,z16,z3,z56,z6]),(0,[z0,z1,z2,z3,z1361,z6])],[(0,[z0,z1,z2,z3,z1362,z6]),(0,[z21,z28,z9,z2,z3,z4]),(0,[z0,z1,z1363,z3,z4,z6]),(0,[z9,z0,z237,z2,z3,z4])]],
   [[(0,[z0,z2,z3,z4,z1364,z6]),(0,[z0,z1,z16,z3,z207,z6])],[(0,[z0,z1,z1365,z3,z4,z6]),(0,[z0,z1366,z2,z3,z4,z6]),(0,[z319,z1,z2,z3,z4,z295]),(0,[z0,z1,z2,z42,z3,z810])],[(0,[z0,z1,z2,z3,z4,z1367]),(0,[z9,z0,z2,z3,z25,z4]),(0,[z1,z1368,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1369,z6]),(0,[z120,z0,z1,z233,z6,z138]),(0,[z284,z409,z2,z3,z4,z6])],[(0,[z1,z2,z3,z67,z48,z6]),(0,[z0,z1,z2,z3,z4,z108]),(0,[z0,z1,z3,z4,z6,z1370]),(0,[z0,z1,z1371,z2,z3,z4]),(0,[z9,z0,z568,z2,z3,z4]),(0,[z0,z2,z1132,z3,z4,z6])],[(0,[z1,z2,z281,z3,z4,z6]),(0,[z0,z1372,z2,z3,z4,z6])],[(0,[z59,z9,z0,z2,z3,z4]),(0,[z0,z55,z2,z3,z4,z6]),(0,[z0,z769,z195,z3,z4,z6]),(0,[z0,z181,z2,z3,z133,z4]),(0,[z0,z33,z1,z237,z3,z4]),(0,[z0,z83,z122,z4,z17,z6]),(0,[z0,z1,z2,z3,z4,z1373])],[(0,[z0,z2,z3,z4,z6,z1374]),(0,[z176,z0,z403,z195,z3,z4]),(0,[z0,z1,z16,z3,z461,z6])],[(0,[z1,z125,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1375,z6]),(0,[z9,z0,z148,z337,z3,z4]),(0,[z0,z1376,z2,z3,z4,z6])],[(0,[z0,z1377,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1378,z6]),(0,[z0,z1,z2,z3,z4,z1379]),(0,[z9,z0,z2,z3,z4,z567]),(0,[z0,z247,z2,z3,z292,z6])],[(0,[z9,z0,z2,z254,z3,z4]),(0,[z89,z54,z1,z96,z4,z6]),(0,[z0,z1,z2,z3,z810,z35])],[(0,[z1,z107,z2,z3,z67,z6]),(0,[z0,z1,z2,z3,z35,z72])],[(0,[z85,z2,z3,z4,z6,z355]),(0,[z0,z1,z43,z3,z4,z6])],[(0,[z0,z1,z1380,z3,z4,z6]),(0,[z0,z1,z2,z3,z146,z4]),(0,[z9,z0,z791,z2,z3,z4]),(0,[z278,z2,z3,z4,z6,z315])],[(0,[z0,z1381,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1382,z6]),(0,[z176,z0,z675,z3,z4,z6]),(0,[z89,z0,z1,z186,z96,z6])],[(0,[z1,z2,z3,z4,z6,z315]),(0,[z69,z188,z2,z3,z47,z6]),(0,[z284,z2,z3,z4,z17,z6]),(1,[z0,z1,z2,z1008,z4])],[(0,[z0,z1,z1383,z3,z4,z6]),(0,[z1384,z1,z2,z3,z4,z6])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 16 512 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 496) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 496).take 499) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 995).take 361) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1356)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [496, 499, 361] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 120).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 120).take 122).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 242).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 349).take 112).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 461).take 51).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [120, 122, 107, 112, 51] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_nil pcend)))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_123195

theorem PEqualNP.Outside.L_meta_123195 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3937053320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3937053320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_123195.solve