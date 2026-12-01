import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123193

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
  Nat.testBit (3941264040 * 2 ^ 32 + 3936938632) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x2a0000c09a04d095#64 ++ 0xfff387c7fe3ff1ff#64 : BitVec 128),
   (0x94053a1a44d2264a#64 ++ 0x9ffd7a3a47d23e4f#64 : BitVec 128),
   (0x181a5c2c69634b8c#64 ++ 0x19fe7c3c79e3cf8c#64 : BitVec 128),
   (0xc00f803701b80d60#64 ++ 0xe17f803f81fc0ff0#64 : BitVec 128),
   (0x002fef4001ffb000#64 ++ 0x01afffc001fff000#64 : BitVec 128),
   (0x004ff7bff6000000#64 ++ 0x01cffffffe000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 10]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x002fef4001ffb000 0x01afffc001fff000

def z1 : W := mkw 0x004ff7bff6000000 0x01cffffffe000000

def z2 : W := mkw 0x181a5c2c69634b8c 0x19fe7c3c79e3cf8c

def z3 : W := mkw 0x2a0000c09a04d095 0xfff387c7fe3ff1ff

def z4 : W := mkw 0x94053a1a44d2264a 0x9ffd7a3a47d23e4f

def z5 : W := mkw 0x9c3fff7e6dffffce 0x9ffffffe7fffffcf

def z6 : W := mkw 0xc00f803701b80d60 0xe17f803f81fc0ff0

def z7 : W := mkw 0x0020454000059000 0x000005c00001c000

def z8 : W := mkw 0x00206f400047b000 0x00807fc00003f000

def z9 : W := mkw 0xc000003700000d60 0xe050003f80000ff0

def z10 : W := mkw 0x0005321a44000000 0x000c783800000000

def z11 : W := mkw 0x002aef40016fb000 0x0082ffc0002ff000

def z12 : W := mkw 0x000f803700000000 0x014f803f80000000

def z13 : W := mkw 0xc02fef7701ffbd60 0xe1ffffff81fffff0

def z14 : W := mkw 0x0000004000049000 0x008007c00003f000

def z15 : W := mkw 0x1810080009634b8c 0x1830000001e3cf8c

def z16 : W := mkw 0x185fffbfff634b8c 0x19ffffffffe3cf8c

def z17 : W := mkw 0xbe0008c09ad6f6df 0xfff387c7ffffffff

def z18 : W := mkw 0x00407788f6000000 0x00807fc07e000000

def z19 : W := mkw 0x8005001200900440 0x817d003a01d00e40

def z20 : W := mkw 0x0000004000049000 0xe1f387c7803ff1f0

def z21 : W := mkw 0x0005321a44000000 0x01cd7a3a46000000

def z22 : W := mkw 0x2a0000400804d095 0xfe300000003ff1ff

def z23 : W := mkw 0x002fef0001fb2000 0x01ae7c0001e3c000

def z24 : W := mkw 0x1000180840420208 0x19fc783841c20e0c

def z25 : W := mkw 0x18105c086843428c 0x18807c007803c00c

def z26 : W := mkw 0xc40fa23705b82d62 0xe77f823f87fc3ff3

def z27 : W := mkw 0x000a002401200900 0x017e003c01e00f80

def z28 : W := mkw 0x400a802501280920 0x60028005802c01b0

def z29 : W := mkw 0x10053a1a44420208 0x19fd7a3a47c20e0c

def z30 : W := mkw 0x0800000008004084 0x19f204047823c18c

def z31 : W := mkw 0x8405221204902442 0x8601020206103043

def z32 : W := mkw 0x101a5c2c61630b08 0x000c783801c00e00

def z33 : W := mkw 0x9c1f7e3e6df36fce 0x9fff7e3e7ff3ffcf

def z34 : W := mkw 0x006fffbff7fb2000 0x01cfffffffc00000

def z35 : W := mkw 0x181a102c69204b8c 0x197e003c79e00f8c

def z36 : W := mkw 0xbe4ffffffed6f6df 0xffffffffffffffff

def z37 : W := mkw 0x002fef4001ffb000 0xe1ffffc781fff1f0

def z38 : W := mkw 0x006ffffff7ffb000 0x01effffffffff000

def z39 : W := mkw 0x083ac564292dd984 0x000285c4382dc180

def z40 : W := mkw 0x0000540860000000 0x00807c0078000000

def z41 : W := mkw 0x181008000843428c 0x180000000003c00c

def z42 : W := mkw 0xc04ff7bff7b80d60 0xe1fffffffffc0ff0

def z43 : W := mkw 0x000a542c60000000 0x01ce7c3c78000000

def z44 : W := mkw 0x000fe70000000000 0x018fffc000000000

def z45 : W := mkw 0x000fe78092000000 0x01cfffc7fe000000

def z46 : W := mkw 0x1c107e086c43628e 0x1e807e007e03f00f

def z47 : W := mkw 0x0045f79bf6000000 0x0081ffc3fe000000

def z48 : W := mkw 0xd810080009fb4fec 0xf830000001ffcffc

def z49 : W := mkw 0x802fef5201ffb440 0x81fffffa01fffe40

def z50 : W := mkw 0x180018084842428c 0x19fe7c3c79e3cf8c

def z51 : W := mkw 0x101a5c2c61630b08 0x017e783c01e00f80

def z52 : W := mkw 0xc00f800001b80d60 0xe13f800001fc0ff0

def z53 : W := mkw 0xc020084001ffbd60 0xe030000001fffff0

def z54 : W := mkw 0x004ff73f64000000 0x000c783800000000

def z55 : W := mkw 0xd81fdc3f69fb4fec 0xf9fffc3ff9ffcffc

def z56 : W := mkw 0x004ff788f6000000 0x018fffc07e000000

def z57 : W := mkw 0x002fef400047b000 0x018fffc00003f000

def z58 : W := mkw 0x0025ef4000dfb000 0x0081ffc0001ff000

def z59 : W := mkw 0x2a0fe7c09a04d095 0xffffffc7fe3ff1ff

def z60 : W := mkw 0x00052a0000d22000 0x01ad7a0001d23000

def z61 : W := mkw 0x942fff5a45ffb64a 0x9ffffffa47fffe4f

def z62 : W := mkw 0x000ff71a44000000 0x01cffffa46000000

def z63 : W := mkw 0x000a54acf2000000 0x01cffffffe000000

def z64 : W := mkw 0x081a442429214984 0x000204043821c180

def z65 : W := mkw 0x14003a084442220a 0x1e807a004602300f

def z66 : W := mkw 0xbe053adaded6f6df 0xffffffffffffffff

def z67 : W := mkw 0x002ac540012d9000 0x01a387c0003ff000

def z68 : W := mkw 0x800f801201b80440 0x817f803a01fc0e40

def z69 : W := mkw 0x2a0f80c09bbcd095 0xffff87c7fffff1ff

def z70 : W := mkw 0xd81f883709fb4fec 0xf97f803f81ffcffc

def z71 : W := mkw 0x2a4ff7fffe04d095 0xfffffffffe3ff1ff

def z72 : W := mkw 0x000a542c61200900 0x01fe7c3c79e00f80

def z73 : W := mkw 0x000a002401200900 0xe17f803f81fc0ff0

def z74 : W := mkw 0x842fef5205ffb442 0x87afffc207fff043

def z75 : W := mkw 0x002ac540012d9000 0x000285c0002dc000

def z76 : W := mkw 0x004010bff6000000 0x0040003ffe000000

def z77 : W := mkw 0x9425bb5a44deb64a 0x9ffdfbfa47de3e4f

def z78 : W := mkw 0x9420084001ffb64a 0x9e30000001fffe4f

def z79 : W := mkw 0x0040818192000000 0x000081c180000000

def z80 : W := mkw 0xc005801300980460 0xe0018003801c0070

def z81 : W := mkw 0x000fe73700000000 0x01cfffff80000000

def z82 : W := mkw 0x9400180840d2264a 0x9ffc783841d23e4f

def z83 : W := mkw 0x944fffbff6d2264a 0x9fffffffffd23e4f

def z84 : W := mkw 0x181a5c2c69634b8c 0x9fff7e3e7ff3ffcf

def z85 : W := mkw 0x181a5c2c69634b8c 0x188c7c3879c3ce0c

def z86 : W := mkw 0x000f800000000000 0x010f800000000000

def z87 : W := mkw 0x000a4c0001630000 0x01ae7c0001e3c000

def z88 : W := mkw 0x0005800000980000 0x00018000001c0000

def z89 : W := mkw 0x0045a39396000000 0x000183c386000000

def z90 : W := mkw 0x2a45a3d39e04d095 0xfff387c7fe3ff1ff

def z91 : W := mkw 0x002f884001ffb000 0x012f800001fff000

def z92 : W := mkw 0x2a0000809a004095 0xfe500007fe0001ff

def z93 : W := mkw 0x006ffffff647b000 0x01cffffffe03f000

def z94 : W := mkw 0x000f803700000000 0x000c003800000000

def z95 : W := mkw 0xfe0fbaffdffeffff 0xffffffffffffffff

def z96 : W := mkw 0x0020084001ffb000 0x0020000001fff000

def z97 : W := mkw 0x183fff6c69fffb8c 0x19fffffc79ffff8c

def z98 : W := mkw 0xd81f903f69b84fec 0xf97f803ff9fc0ffc

def z99 : W := mkw 0x2a4077c8fe04d095 0xfff3ffc7fe3ff1ff

def z100 : W := mkw 0x004ac5a5b2000000 0x000285c5b8000000

def z101 : W := mkw 0x0000000000000000 0x9ff102024612304f

def z102 : W := mkw 0x400a802501280920 0x0000000000000000

def z103 : W := mkw 0x00407788f6000000 0x01c3ffc7fe000000

def z104 : W := mkw 0x000f803701b80000 0x016f803f81fc0000

def z105 : W := mkw 0xd4053a3f44d22f6a 0xfffd7a3fc7d23fff

def z106 : W := mkw 0x2a4010bffe004095 0xfe50003ffe0001ff

def z107 : W := mkw 0xc00f803701b80d60 0xe0038007803c01f0

def z108 : W := mkw 0xc000003701b80d60 0xe070003f81fc0ff0

def z109 : W := mkw 0x0800000008004084 0x188004007803c00c

def z110 : W := mkw 0x1000180840420208 0x9ffd7a3a47d23e4f

def z111 : W := mkw 0x0025a340009cb000 0x01a387c0003ff000

def z112 : W := mkw 0x1830084009fffb8c 0x1830000001ffff8c

def z113 : W := mkw 0x000f802401b80900 0x017f803c01fc0f80

def z114 : W := mkw 0x002fef0001fb2000 0x000c780001c00000

def z115 : W := mkw 0x002fff6c61ffb000 0x01effffc79fff000

def z116 : W := mkw 0x00206f4001ffb000 0x00a07fc001fff000

def z117 : W := mkw 0xbe00084008d6f6df 0xfe30000001ffffff

def z118 : W := mkw 0x000f800001b80000 0x012f800001fc0000

def z119 : W := mkw 0x3a1a5cecfb67db9d 0xffffffffffffffff

def z120 : W := mkw 0x0025a30000982000 0x0000000000000000

def z121 : W := mkw 0x0025a340009cb000 0x000183c0001c3000

def z122 : W := mkw 0x1810102c68004b8c 0x1850003c78000f8c

def z123 : W := mkw 0x00002a0000422000 0x00807a0000023000

def z124 : W := mkw 0x944ff7bff600064a 0x9fdffffffe000e4f

def z125 : W := mkw 0x2a0000c09a04d095 0x600285c5b82dc1b0

def z126 : W := mkw 0x0005801300000000 0x0001800380000000

def z127 : W := mkw 0xc000000001b80d60 0xe030000001fc0ff0

def z128 : W := mkw 0x002fe74001bdb000 0x000387c0003df000

def z129 : W := mkw 0xc02fef5301ffb460 0xe1afffc381fff070

def z130 : W := mkw 0x3e003ac8de46f29f 0x1e807fc07e03f00f

def z131 : W := mkw 0x181fdc3f69634b8c 0x19fffc3ff9e3cf8c

def z132 : W := mkw 0xc00f803701b80d60 0xffff823fc7fe3fff

def z133 : W := mkw 0xc00f803701b80d60 0x012f803801fc0e00

def z134 : W := mkw 0x2a0000c09a04d095 0xfe3285c5b83ff1ff

def z135 : W := mkw 0x1000180840420208 0x000c783801c00e00

def z136 : W := mkw 0xd400080001fa2f6a 0xfe30000001fe3fff

def z137 : W := mkw 0x181fdc2c69fb4b8c 0x19fffc3c79ffcf8c

def z138 : W := mkw 0x004a77acf6000000 0x01ce7ffc7e000000

def z139 : W := mkw 0x0045779af6000000 0x01cd7ffa7e000000

def z140 : W := mkw 0x9400101a4400064a 0x0000003800000e00

def z141 : W := mkw 0x0800000008004084 0x9ff306067e33f1cf

def z142 : W := mkw 0x0000004000049000 0x01a387c0003ff000

def z143 : W := mkw 0x2a0000809a004095 0xff738007fe3c01ff

def z144 : W := mkw 0xbe1f7efefff7ffdf 0xffffffffffffffff

def z145 : W := mkw 0x14003a084442220a 0x1ffc7a3847c23e0f

def z146 : W := mkw 0x94053a1a44d2264a 0x000c783801c00e00

def z147 : W := mkw 0x1810000008004b8c 0x1810000000000f8c

def z148 : W := mkw 0x9400101a4400064a 0x9e50003a46000e4f

def z149 : W := mkw 0x000f803701200900 0x017f803f81e00f80

def z150 : W := mkw 0x000a002401200900 0x0002000400200180

def z151 : W := mkw 0x0000000000000000 0xe1738007803c01f0

def z152 : W := mkw 0x181a5c2c69634b8c 0xf9fffc3ff9ffcffc

def z153 : W := mkw 0x000a5c2c61630000 0x01ee7c3c79e3c000

def z154 : W := mkw 0x000000c092049000 0x01e387c7fe3ff000

def z155 : W := mkw 0xd40f883701fa2f6a 0xff7f803f81fe3fff

def z156 : W := mkw 0xe20580d3929c9471 0xe60183c3861c3073

def z157 : W := mkw 0x0000008092000000 0x01c387c7fe000000

def z158 : W := mkw 0x18507f88fe43428c 0x18807fc07e03c00c

def z159 : W := mkw 0x9400080000d2264a 0x9e30000001d23e4f

def z160 : W := mkw 0x2a0000c09a04d095 0x1e8007c07e03f00f

def z161 : W := mkw 0x0005220000000000 0x018d7a0000000000

def z162 : W := mkw 0xea0f80f79bbcddf5 0xffff87ffffffffff

def z163 : W := mkw 0x1000080000420208 0x1830000001c20e0c

def z164 : W := mkw 0x800f803700900440 0x817f803f81d00e40

def z165 : W := mkw 0x18105c0869634b8c 0x18b07c0079e3cf8c

def z166 : W := mkw 0x002fef4001ffb000 0x9fffffc247fff04f

def z167 : W := mkw 0x2a2fefc09bfff095 0x1fafffc07ffff00f

def z168 : W := mkw 0xc00f803701b80d60 0x000c003801c00e00

def z169 : W := mkw 0x144fffbff642220a 0x1fcffffffe02300f

def z170 : W := mkw 0x00053a1a44d22000 0x01ed7a3a47d23000

def z171 : W := mkw 0x0000000000000000 0x01a1020000123000

def z172 : W := mkw 0x2225a3c0929cb011 0xe60183c3861c3073

def z173 : W := mkw 0xc000000001b80d60 0xe173800781fc0ff0

def z174 : W := mkw 0x8005321a44900440 0x81fd7a3a47d00e40

def z175 : W := mkw 0x402fef6501ffb920 0x61afffc581fff1b0

def z176 : W := mkw 0x0000008092000000 0x00400007fe000000

def z177 : W := mkw 0x9405321a4490264a 0x9e51023a46103e4f

def z178 : W := mkw 0x220000c092049011 0xe60183c3861c3073

def z179 : W := mkw 0x181a5c2c69634b8c 0x000e7c3c39e1cf80

def z180 : W := mkw 0x0045b3bff6000000 0x004183fffe000000

def z181 : W := mkw 0x404ac5a5b3280920 0x600285c5b82c01b0

def z182 : W := mkw 0x0045a39396000000 0x01c387c7fe000000

def z183 : W := mkw 0xc00a003701200d60 0xe17e003f81e00ff0

def z184 : W := mkw 0x400f802501b80920 0x612f800581fc01b0

def z185 : W := mkw 0x18307f486847f28c 0x18807fc07803f00c

def z186 : W := mkw 0x181010086800428c 0x180000007800000c

def z187 : W := mkw 0x0810440028014084 0x000004003801c000

def z188 : W := mkw 0x2a2fefc09bfff095 0xffffffc7fffff1ff

def z189 : W := mkw 0x0040770864000000 0x0000780000000000

def z190 : W := mkw 0xb6053adad6d6b65b 0xfffdfbfbc7de3e7f

def z191 : W := mkw 0x804ff7bff6900440 0x81ffffffffd00e40

def z192 : W := mkw 0x2a0000400804d095 0xfff20404783ff1ff

def z193 : W := mkw 0x2a1a44e4bb25d995 0x600285c5b82dc1b0

def z194 : W := mkw 0x002fef4001ffb000 0x000efdc001edc000

def z195 : W := mkw 0x00206f400047b000 0x01a3ffc0003ff000

def z196 : W := mkw 0x2a4ff7bffe004095 0xffdffffffe0001ff

def z197 : W := mkw 0x000fe74000049000 0x01afffc0003ff000

def z198 : W := mkw 0xea2feff79bfffdf5 0xffffffffffffffff

def z199 : W := mkw 0xbe053a9aded266df 0xfffd7a3fffd23fff

def z200 : W := mkw 0x004ff7bff7b80000 0x01effffffffc0000

def z201 : W := mkw 0x2a0000c09a04d095 0x1fa387c07e3ff00f

def z202 : W := mkw 0x944fff3f64d2264a 0x9ffd7a3a47d23e4f

def z203 : W := mkw 0xd4053a1a45fa2f6a 0xfffd7a3a47fe3fff

def z204 : W := mkw 0x002a6f400167b000 0x01ae7fc001e3f000

def z205 : W := mkw 0xbe00109ade0046df 0xfe50003ffe000fff

def z206 : W := mkw 0xc02fef7701ffbd60 0x01affff801fffe00

def z207 : W := mkw 0x9c153a1a4df36fce 0x9ffd7a3a47f3ffcf

def z208 : W := mkw 0x181a5c2c69634b8c 0x183c783801e3cf8c

def z209 : W := mkw 0xd40fba3f45fa2f6a 0x9ffd7a3a47d23e4f

def z210 : W := mkw 0x140010084400020a 0x1e0000004600000f

def z211 : W := mkw 0x94053a1a44d2264a 0x1e8c7a3847c23e0f

def z212 : W := mkw 0xc00fe73701b80d60 0xe1ffffff81fc0ff0

def z213 : W := mkw 0x94003a0844d2264a 0x9eb07a0047d23e4f

def z214 : W := mkw 0x14053a1a4442220a 0x1fcd7a3a4602300f

def z215 : W := mkw 0x94052a0000d2264a 0x9fbd7a0001d23e4f

def z216 : W := mkw 0x10053a0840d22208 0x19fd7a3841d23e0c

def z217 : W := mkw 0x00256f4000d7b000 0x01ad7fc001d3f000

def z218 : W := mkw 0x081a4c2429634984 0x01ae7c0439e3c180

def z219 : W := mkw 0x006fff7f65ffb000 0x01affff801fff000

def z220 : W := mkw 0x944010bff600064a 0x9e50003ffe000e4f

def z221 : W := mkw 0xa60522d29694b453 0xe60183c3861c3073

def z222 : W := mkw 0x0000102c60000000 0x0040003c78000000

def z223 : W := mkw 0x94257f5a44d7b64a 0x9ffd7ffa47d3fe4f

def z224 : W := mkw 0x006fffc8f7ffb000 0x01afffc07ffff000

def z225 : W := mkw 0x400a802501280920 0x617e803d81ec0fb0

def z226 : W := mkw 0x00607fc8f647b000 0x00807fc07e03f000

def z227 : W := mkw 0xc00a803701280d60 0xe052803f802c0ff0

def z228 : W := mkw 0x0000000000000000 0x01c2040478000000

def z229 : W := mkw 0x9005181a40d20648 0x99fd783a41d20e4c

def z230 : W := mkw 0x2a0000c09a04d095 0xe17385c7b83dc1f0

def z231 : W := mkw 0x183fff2c69fb6b8c 0x19fe7c3c79e3cf8c

def z232 : W := mkw 0x181a5c2c6843428c 0x19ce7c3c7803c00c

def z233 : W := mkw 0xc00f803701b80d60 0x017e003c01e00f80

def z234 : W := mkw 0x004ff7bff6000000 0x9ffffffffe12304f

def z235 : W := mkw 0x1010102c60000b08 0x0000003800000e00

def z236 : W := mkw 0x2a0000809a004095 0xfff10207fe1231ff

def z237 : W := mkw 0xd83fff7f69ffffec 0xf9fffffff9fffffc

def z238 : W := mkw 0xc00f803701b80d60 0x600e803d81ec0fb0

def z239 : W := mkw 0x2a0000809a004095 0x1e0000007e00000f

def z240 : W := mkw 0x181a542c69214b8c 0x1852043c7821cf8c

def z241 : W := mkw 0x2a25a3c09a9cf095 0xfff387c7fe3ff1ff

def z242 : W := mkw 0x181a5c6c6967db8c 0x19fffffc79ffff8c

def z243 : W := mkw 0x085ff7bfff214984 0x01cffffffe21c180

def z244 : W := mkw 0x940f7e3e64d2264a 0x9fff7e3e7fd23e4f

def z245 : W := mkw 0x220000c092049011 0xe7c387c7fe1c3073

def z246 : W := mkw 0x002fef4001ffb000 0x008c7fc001c3f000

def z247 : W := mkw 0x0045a31304000000 0x0000000000000000

def z248 : W := mkw 0x004fffbff7630000 0x01efffffffe3c000

def z249 : W := mkw 0x002fef7701ffb000 0x01efffff81fff000

def z250 : W := mkw 0x187ffffffffffb8c 0x19ffffffffffff8c

def z251 : W := mkw 0x2a0000c09a04d095 0xfed007c7fe03f1ff

def z252 : W := mkw 0x94053a1a44d2264a 0xfffffa3fc7fe3fff

def z253 : W := mkw 0x2a0000c09a04d095 0xfe700007fe3ff1ff

def z254 : W := mkw 0x00200040012d9000 0x00000000002dc000

def z255 : W := mkw 0x94003a1a4442264a 0x9ed07a3a46023e4f

def z256 : W := mkw 0x0000101a44000000 0x0040003a46000000

def z257 : W := mkw 0x000f800001b80000 0x000c000001c00000

def z258 : W := mkw 0x004f90bff6000000 0x014f803ffe000000

def z259 : W := mkw 0x082fef4009fff084 0x19ffffc479fff18c

def z260 : W := mkw 0x94053a9ad6d2264a 0x9fffffffffd23e4f

def z261 : W := mkw 0x080a542c68004084 0x19fe7c3c7823c18c

def z262 : W := mkw 0x002fef0001fb2000 0x018fffc001c00000

def z263 : W := mkw 0x942fef4001ffb64a 0x9fbfffc001fffe4f

def z264 : W := mkw 0x3a1010acfa004b9d 0xfe50003ffe000fff

def z265 : W := mkw 0x481ac425292949a4 0x60028405b82dc1b0

def z266 : W := mkw 0xc005801300980460 0xe17d803b81dc0e70

def z267 : W := mkw 0x185010bffe004b8c 0x1850003ffe000f8c

def z268 : W := mkw 0x14407f88f642220a 0x1e807fc07e02300f

def z269 : W := mkw 0xd81fdc3f69fb4fec 0x19fe7c3c79e3cf8c

def z270 : W := mkw 0x00401088f6000000 0x000000007e000000

def z271 : W := mkw 0x1000180840420208 0x188078004002000c

def z272 : W := mkw 0x14003a084442220a 0x9ff17a024612304f

def z273 : W := mkw 0xc04ff73f65b80d60 0xe17ff83f81fc0ff0

def z274 : W := mkw 0x102fff4841ffb208 0x19fffff841fffe0c

def z275 : W := mkw 0x004fffbff6d22000 0x01efffffffd23000

def z276 : W := mkw 0xc04ff7bff6000d60 0xe1dffffffe000ff0

def z277 : W := mkw 0xc04ff73f65b80d60 0x000c783801c00e00

def z278 : W := mkw 0x2a0000c09a04d095 0xe60387c7be3df1f3

def z279 : W := mkw 0x18105c086843428c 0x19f27c047823c18c

def z280 : W := mkw 0xea0f80b79bb84df5 0xff7f803ffffc0fff

def z281 : W := mkw 0x2200004000049011 0xe6000000001c3073

def z282 : W := mkw 0x9405321a4400064a 0x9fdd7a3a46000e4f

def z283 : W := mkw 0x2a052ac09ad6f095 0xffffffc7fffff1ff

def z284 : W := mkw 0xc000000001b80d60 0x0000000001c00e00

def z285 : W := mkw 0xd85fffbffffb4fec 0xf9ffffffffffcffc

def z286 : W := mkw 0x2a0000809a004095 0x60000005b80001b0

def z287 : W := mkw 0x000a542c60000000 0x000c783800000000

def z288 : W := mkw 0x185a7facff634b8c 0x19fe7ffc7fe3cf8c

def z289 : W := mkw 0x000a440000000000 0x018e7c0000000000

def z290 : W := mkw 0x002a4c4001ffb000 0x01ae7c0001fff000

def z291 : W := mkw 0x400a802501280920 0xe1738007803c01f0

def z292 : W := mkw 0x1810182c69634b8c 0x1870003c79e3cf8c

def z293 : W := mkw 0xc025a353009cb460 0xe00183c3801c3070

def z294 : W := mkw 0xc02fef4001ffbd60 0xe1bfffc001fffff0

def z295 : W := mkw 0x000fef0001630000 0x01afffc001e3c000

def z296 : W := mkw 0x2a4ff7fffe04d095 0x61cffffffe2dc1b0

def z297 : W := mkw 0xaa0500d29a94d4d5 0xffff87ffffffffff

def z298 : W := mkw 0x8000001200000440 0x8050003a00000e40

def z299 : W := mkw 0x140008000042220a 0x1e0000000002300f

def z300 : W := mkw 0x8405221204902442 0x877d023a07d03e43

def z301 : W := mkw 0x2a0000c09a04d095 0xfe5183c7fe1c31ff

def z302 : W := mkw 0x000f800001b80000 0xe17f800781fc01f0

def z303 : W := mkw 0x0000008092000000 0x008007c07e000000

def z304 : W := mkw 0x2a4ac5e5ba04d095 0xfff387c7fe3ff1ff

def z305 : W := mkw 0xc81fc43729b94de4 0xe17f843fb9fdcff0

def z306 : W := mkw 0xc00faa3701fa2d60 0xe1fffa3f81fe3ff0

def z307 : W := mkw 0x183a7f6c6967fb8c 0x19fe7ffc79e3ff8c

def z308 : W := mkw 0xd81a5c3f69634fec 0xf9fe7c3ff9e3cffc

def z309 : W := mkw 0x3a1008400967db9d 0xfe30000001ffffff

def z310 : W := mkw 0x0000000000000000 0x8171000200100040

def z311 : W := mkw 0x004ff7bff6000000 0xe1fffffffe3c01f0

def z312 : W := mkw 0x8400001204000442 0x8600000206000043

def z313 : W := mkw 0xd810103f68004fec 0xf850003ff8000ffc

def z314 : W := mkw 0xbe0010dade04d6df 0xfff387fffe3fffff

def z315 : W := mkw 0x4000000001280920 0x60000000002c01b0

def z316 : W := mkw 0x941f7e3e65f32f4a 0x000c783801c00e00

def z317 : W := mkw 0xd40fba3f45fa2f6a 0xfffffa3fc7fe3fff

def z318 : W := mkw 0x2a20084009fff095 0xfe30000001fff1ff

def z319 : W := mkw 0x94053a1a44d2264a 0x9e3c783801d23e4f

def z320 : W := mkw 0xc00f803701b80d60 0x014f803f81c00e00

def z321 : W := mkw 0x0800000008004084 0x185000047800018c

def z322 : W := mkw 0xc000000000980460 0xe0000000001c0070

def z323 : W := mkw 0xc04fc5b7b3b80d60 0xe17f85ffb9fc0ff0

def z324 : W := mkw 0x10105c0860430208 0x0000780000000000

def z325 : W := mkw 0x000f6e0001f32000 0x01af7e0001f3f000

def z326 : W := mkw 0x2a206fc09a47f095 0xfff3ffc7fe3ff1ff

def z327 : W := mkw 0x002acd40016f9000 0x01aefdc001efc000

def z328 : W := mkw 0xd44fffbff7fa2f6a 0xfffffffffffe3fff

def z329 : W := mkw 0x0040103f64000000 0x0000003800000000

def z330 : W := mkw 0x0000000000000000 0x01c1020246000000

def z331 : W := mkw 0x220000c092049011 0xe77383c7863c31f3

def z332 : W := mkw 0x0000004000049000 0x00200000003ff000

def z333 : W := mkw 0x181a4c0009634b8c 0x19be7c0001e3cf8c

def z334 : W := mkw 0x220000c092049011 0xe7a387c3863ff073

def z335 : W := mkw 0x3a105cc8fa47d29d 0x1e807fc07e03f00f

def z336 : W := mkw 0x00200040009cb000 0x00000000001c3000

def z337 : W := mkw 0xc045a39396980460 0xe00183c3861c0070

def z338 : W := mkw 0x000fe70001b80000 0x01afffc001fc0000

def z339 : W := mkw 0x2a2ac5c09b2dd095 0xfff387c7fe3ff1ff

def z340 : W := mkw 0xc005003700900d60 0xe17d003f81d00ff0

def z341 : W := mkw 0xc00f80b793b80d60 0xe1ff87fffffc0ff0

def z342 : W := mkw 0x0000320844000000 0x00807a0046000000

def z343 : W := mkw 0x0810000009214984 0x000000000021c180

def z344 : W := mkw 0x2a0000400804d095 0xff738007803ff1ff

def z345 : W := mkw 0x94053a1a44d2264a 0x19fc783841c20e0c

def z346 : W := mkw 0x00206f0000432000 0x0000780000000000

def z347 : W := mkw 0x0000008092000000 0x9ff387c7fe12304f

def z348 : W := mkw 0x9405081200d2264a 0x9f7d003a01d23e4f

def z349 : W := mkw 0x0000000000000000 0x01238000003c0000

def z350 : W := mkw 0x2a206fc09a47f095 0x1e807fc07e03f00f

def z351 : W := mkw 0x002fff5a45ffb000 0x01effffa47fff000

def z352 : W := mkw 0x0000008092000000 0xe1f387c7fe3c01f0

def z353 : W := mkw 0x8005001200900440 0xe17f803f81fc0ff0

def z354 : W := mkw 0x101a5c2c61630b08 0x19fc783841c20e0c

def z355 : W := mkw 0x9c5fffbffff36fce 0x9ffffffffff3ffcf

def z356 : W := mkw 0xc00f803700980460 0xe14f803f801c0070

def z357 : W := mkw 0xdc1ffe3f6dfb6fee 0xfffffe3fffffffff

def z358 : W := mkw 0x2a0a00e49b24d995 0xffff87ffffffffff

def z359 : W := mkw 0x004fa3b796000000 0x014f83ff86000000

def z360 : W := mkw 0x105fffbff7630b08 0x01cfffffffc00e00

def z361 : W := mkw 0x181a5c086963428c 0x19ae7c0079e3c00c

def z362 : W := mkw 0x001a442421210900 0x0000000000000000

def z363 : W := mkw 0x0025ab4000deb000 0x01adfbc001de3000

def z364 : W := mkw 0x2a4ff7fffe04d095 0x1fcffffffe03f00f

def z365 : W := mkw 0x00004c0000430000 0x00807c000003c000

def z366 : W := mkw 0x000a4c4001679000 0x01afffc001fff000

def z367 : W := mkw 0x181a542c68004b8c 0x19de7c3c78000f8c

def z368 : W := mkw 0x004fe79396000000 0x018fffc386000000

def z369 : W := mkw 0x4000002500000920 0x60000005800001b0

def z370 : W := mkw 0xc02fc57701bd9d60 0xe17f85ff81fdcff0

def z371 : W := mkw 0x000a4c2401630900 0x01fe7c3c01e3cf80

def z372 : W := mkw 0x002fef4001ffb000 0x000dfbc001dc3000

def z373 : W := mkw 0x0800000008004084 0x000204043821c180

def z374 : W := mkw 0x0065a3d3969cb000 0x000183c3861c3000

def z375 : W := mkw 0x94053a1a44d2264a 0x860d7a3a07d03e43

def z376 : W := mkw 0xea00004009bcddf5 0xfe30000001ffffff

def z377 : W := mkw 0xbe053adaded6f6df 0x9ffd7ffa7fd3fe4f

def z378 : W := mkw 0x0005220000902000 0x0001020000103000

def z379 : W := mkw 0x8425a352049cb442 0x860183c2061c3043

def z380 : W := mkw 0x8405321a44902442 0x87cd7a3a46103043

def z381 : W := mkw 0x100a5c2c60420208 0x19fe7c3c79c20e0c

def z382 : W := mkw 0x2a0000400804d095 0x1e0000000003f00f

def z383 : W := mkw 0x105fff3f65630b08 0x000c783801c00e00

def z384 : W := mkw 0x94457f9af6d2264a 0x9ffd7ffa7fd23e4f

def z385 : W := mkw 0xc005803700980d60 0xe051803f801c0ff0

def z386 : W := mkw 0x2a4ac5e5ba04d095 0x600285c5b82dc1b0

def z387 : W := mkw 0x0000000000000000 0x0172000400200180

def z388 : W := mkw 0x004fe7a5b2000000 0x018fffc5b8000000

def z389 : W := mkw 0x9445bb9bd6d2264a 0x9ffdfbfbc7d23e4f

def z390 : W := mkw 0xea0f807709bcddf5 0xff7f803f81ffffff

def z391 : W := mkw 0x004ff7bff7200900 0x01ffffffffe00f80

def z392 : W := mkw 0x004ff7bff6000000 0x008c7ff87e000000

def z393 : W := mkw 0x0000000000000000 0x01a204000023c000

def z394 : W := mkw 0x0000000000000000 0x8601020206103043

def z395 : W := mkw 0x000ff72c60000000 0x01cffffc78000000

def z396 : W := mkw 0x844ff7bff6902442 0x87cffffffe103043

def z397 : W := mkw 0x940f7e1a45f3264a 0x9fff7e3a47f3fe4f

def z398 : W := mkw 0x004532bff6000000 0x01cd7a3ffe000000

def z399 : W := mkw 0x0000008092000000 0x000285c5b8000000

def z400 : W := mkw 0x0000000000000000 0xe0018003801c0070

def z401 : W := mkw 0x002fa34001bcb000 0x012f83c001fc3000

def z402 : W := mkw 0x942fff1a45fb264a 0x000c783801c00e00

def z403 : W := mkw 0xea0000f79a04ddf5 0xfff387fffe3fffff

def z404 : W := mkw 0x581adc2d696b4bac 0x79fefc3df9efcfbc

def z405 : W := mkw 0x000a440001210000 0x000204000021c000

def z406 : W := mkw 0x0005221204000000 0x0001020206000000

def z407 : W := mkw 0x3a0018c8da46d29d 0xffffffffffffffff

def z408 : W := mkw 0xc02f887701ffbd60 0xe17f803f81fffff0

def z409 : W := mkw 0x101a5c2c61630b08 0x01ae7c3801e3ce00

def z410 : W := mkw 0x2a0000c09a04d095 0xfe3183c3863ff1ff

def z411 : W := mkw 0x94053a1a44d2264a 0x01cd7a3a47c00e00

def z412 : W := mkw 0x002fef6401ffb900 0x01fffffc01ffff80

def z413 : W := mkw 0x080a002409204984 0x19fe043c79e3cf8c

def z414 : W := mkw 0x000a002400000000 0x014e003c00000000

def z415 : W := mkw 0x000fd43f60000000 0x01cffc3ff8000000

def z416 : W := mkw 0x9c1a5c3e6d634fce 0x9ffe7c3e7fe3cfcf

def z417 : W := mkw 0xc02fef3701fb2d60 0x000c783801c00e00

def z418 : W := mkw 0x9400080000d2264a 0x9ff1020247d23e4f

def z419 : W := mkw 0xc005801300980460 0xe1738007803c01f0

def z420 : W := mkw 0x000f804001bc9000 0x01af87c001fff000

def z421 : W := mkw 0xbe2fffdadffff6df 0xffffffffffffffff

def z422 : W := mkw 0x3e003ac8de46f29f 0xfff3ffc7fe3ff1ff

def z423 : W := mkw 0xc80f803709b84de4 0xf9ff843ff9ffcffc

def z424 : W := mkw 0x9c1f7e3e6df36fce 0x19fe7c3c79e3cf8c

def z425 : W := mkw 0x002008400047b000 0x000000000003f000

def z426 : W := mkw 0xd42fff7f45ffbf6a 0xffffffffc7ffffff

def z427 : W := mkw 0x2a0000c09a04d095 0xfeb007c07e3ff1ff

def z428 : W := mkw 0xea4ff7ffffbcddf5 0xffffffffffffffff

def z429 : W := mkw 0x6a0a80e59b2cd9b5 0xfff387c7fe3ff1ff

def z430 : W := mkw 0x94453abff6d2264a 0x9ffd7a3fffd23e4f

def z431 : W := mkw 0x1810080009634b8c 0x19f2040479e3cf8c

def z432 : W := mkw 0x0000000000000000 0xe0500007800001f0

def z433 : W := mkw 0x1810182c68424b8c 0x19fc783c79c20f8c

def z434 : W := mkw 0x0000000000000000 0x0143800780000000

def z435 : W := mkw 0xd01fdc3f61fb0f68 0xe17ff83f81fc0ff0

def z436 : W := mkw 0x0000003700000000 0x0040003f80000000

def z437 : W := mkw 0x2a0532dade04d095 0xfffffffffe3ff1ff

def z438 : W := mkw 0x8000000000900440 0x8030000001d00e40

def z439 : W := mkw 0xd01fdc3f61fb0f68 0x000c783801c00e00

def z440 : W := mkw 0x00052a0000d22000 0x9ffd7a0247d2304f

def z441 : W := mkw 0x181f7e3e6d634b8c 0x19ff7e3e7fe3cf8c

def z442 : W := mkw 0x941f7e3e65f32f4a 0x9ffd7a3a47d23e4f

def z443 : W := mkw 0x004fc5b7b2000000 0x014f85ffb8000000

def z444 : W := mkw 0x0000002400000900 0x0050003c00000f80

def z445 : W := mkw 0x183add6c696fdb8c 0x19fefdfc79efcf8c

def z446 : W := mkw 0x0000000000000000 0x0000000000000000

def z447 : W := mkw 0x94052a1204d2264a 0x9e31020207d23e4f

def z448 : W := mkw 0x00052a4000d6b000 0x01afffc001fff000

def z449 : W := mkw 0xc06ffffff7ffbd60 0xe1fffffffffffff0

def z450 : W := mkw 0x00208140000c9000 0x000081c0000c0000

def z451 : W := mkw 0x8405221204902442 0x9ff102024612304f

def z452 : W := mkw 0x2a2fefc09bfff095 0x61afffc5b9fff1b0

def z453 : W := mkw 0xc00f803700000d60 0xe15f803f80000ff0

def z454 : W := mkw 0x004ff7bff6000000 0x004c783ffe000000

def z455 : W := mkw 0x3a1a5cacfb634b9d 0xfffe7c3fffe3cfff

def z456 : W := mkw 0x004ff7bff6000000 0x000efdfdb8000000

def z457 : W := mkw 0x0005329ad6000000 0x01cffffffe000000

def z458 : W := mkw 0x0000080000420000 0x01ac780001c20000

def z459 : W := mkw 0x004010bff6000000 0x01c387fffe000000

def z460 : W := mkw 0x002fc54001bd9000 0x012f85c001fdc000

def z461 : W := mkw 0x981f5c3e69f34fcc 0x99ff7c3e79f3cfcc

def z462 : W := mkw 0xd405ba1b44da266a 0xfffdfa3bc7de3e7f

def z463 : W := mkw 0x000a4c0001630000 0x000c780001c00000

def z464 : W := mkw 0x081a442429214984 0x017e043c39e1cf80

def z465 : W := mkw 0x181a082409634b8c 0x197e003c01e3cf8c

def z466 : W := mkw 0x2a0000809a004095 0xfff20407fe23c1ff

def z467 : W := mkw 0xc00f803701b80d60 0x817d003a01d00e40

def z468 : W := mkw 0xea0000b79a004df5 0xfe50003ffe000fff

def z469 : W := mkw 0x004af7adf6000000 0x0082ffc5fe000000

def z470 : W := mkw 0x0000000000000000 0x19f000004002000c

def z471 : W := mkw 0xc00fb23f45b80d60 0xe1fffa3fc7fc0ff0

def z472 : W := mkw 0x004ad5adf2000000 0x01cefdfdf8000000

def z473 : W := mkw 0x181fff2c69634b8c 0x19fffffc79e3cf8c

def z474 : W := mkw 0x1010080001630b08 0x0000000001c00e00

def z475 : W := mkw 0x8445a39396902442 0x860183c386103043

def z476 : W := mkw 0x0005a30000000000 0x000183c000000000

def z477 : W := mkw 0x183a5c6c69fffb8c 0x19fe7c3c79ffff8c

def z478 : W := mkw 0x0025ab4001ffb000 0x002183c001fff000

def z479 : W := mkw 0x0000000000000000 0x60028005802c01b0

def z480 : W := mkw 0x181a5c2c69634b8c 0x18827c047823c18c

def z481 : W := mkw 0x181a5c2c69634b8c 0x185c783c79c00f8c

def z482 : W := mkw 0x00052a0000d22000 0x000c780001c00000

def z483 : W := mkw 0x0000000001b80000 0x0020000001fc0000

def z484 : W := mkw 0x004000a5b2000000 0x00000005b8000000

def z485 : W := mkw 0x000a000001200000 0x012e000001e00000

def z486 : W := mkw 0xc000001300000460 0xe000000380000070

def z487 : W := mkw 0x94053a5a44d6b64a 0x9ffffffa47fffe4f

def z488 : W := mkw 0x085ac5a5bb214984 0x000285c5b821c180

def z489 : W := mkw 0x2a0000c09a04d095 0xfe8187c3fe1ff07f

def z490 : W := mkw 0x94053a1a44d2264a 0x01ad7a3801d23e00

def z491 : W := mkw 0x14003a084442220a 0x0000780000000000

def z492 : W := mkw 0x94253a5a45ffb64a 0x9ffd7a3a47fffe4f

def z493 : W := mkw 0x0040238096000000 0x000003c006000000

def z494 : W := mkw 0xe20f80f793bc9d71 0xe77f83ff87fc3ff3

def z495 : W := mkw 0x000a442420000000 0x0002040438000000

def z496 : W := mkw 0x9c10103e6c004fce 0x9e50003e7e000fcf

def z497 : W := mkw 0x9c10080009f36fce 0x9e30000001f3ffcf

def z498 : W := mkw 0x004ad5bff6000000 0x004285fffe000000

def z499 : W := mkw 0x004077bff6000000 0x00c07ffffe000000

def z500 : W := mkw 0xc04ff7bff6980460 0xe1cffffffe1c0070

def z501 : W := mkw 0x080a4c0009634084 0x19fe7c0479e3c18c

def z502 : W := mkw 0x006fefe5b3ffb000 0x01afffc5b9fff000

def z503 : W := mkw 0xea0000c09bbcddf5 0xfff387c7ffffffff

def z504 : W := mkw 0x4000800100080020 0x60008001800c0030

def z505 : W := mkw 0xd40f903f45b80f6a 0xff7f803fc7fc0fff

def z506 : W := mkw 0x402ac565012d9920 0x600285c5802dc1b0

def z507 : W := mkw 0x002fefc093ffb000 0x01efffc7fffff000

def z508 : W := mkw 0x181a5cacfb634b8c 0x19ffffffffe3cf8c

def z509 : W := mkw 0x000faa0001fa2000 0x01affa0001fe3000

def z510 : W := mkw 0x3a3fffecfbfffb9d 0xffffffffffffffff

def z511 : W := mkw 0x940f3a3e45f22f4a 0x9fff7a3e47f23fcf

def z512 : W := mkw 0x3a1a5cecfb67db9d 0x79fefdfdf9efcfbc

def z513 : W := mkw 0x0000000001200900 0x0030000001e00f80

def z514 : W := mkw 0x1000100840000208 0x1850003840000e0c

def z515 : W := mkw 0xc000003700000d60 0xe173803f803c0ff0

def z516 : W := mkw 0x0000000000000000 0x9e5000024600004f

def z517 : W := mkw 0x004fe7b7b6000000 0x000387c7be000000

def z518 : W := mkw 0x185fffbffe43428c 0x19cffffffe03c00c

def z519 : W := mkw 0x000fef0000d22000 0x01afffc001d23000

def z520 : W := mkw 0x94053a1a44d2264a 0x9e817a024612304f

def z521 : W := mkw 0xc04f90bff7b80d60 0xe17f803ffffc0ff0

def z522 : W := mkw 0x9400181a44d2264a 0x9e70003a47d23e4f

def z523 : W := mkw 0x2a0000400804d095 0xffb387c0003ff1ff

def z524 : W := mkw 0x0000000000000000 0x9e3000000012304f

def z525 : W := mkw 0xc005801300980460 0x0000000000000000

def z526 : W := mkw 0x0000000000000000 0xe0300000003c01f0

def z527 : W := mkw 0x002fe740012d9000 0x018fffc0002dc000

def z528 : W := mkw 0x002fef0001fb2000 0x01ad7a0001d23000

def z529 : W := mkw 0xc02fef3701fb2d60 0xe17ff83f81fc0ff0

def z530 : W := mkw 0x2245a3d396049011 0xe60183c3861c3073

def z531 : W := mkw 0x000a002401200900 0x000c003801c00e00

def z532 : W := mkw 0x004ff7bff6000000 0x000dfbfb86000000

def z533 : W := mkw 0x0800000008004084 0xf9f38407f83fc1fc

def z534 : W := mkw 0xc04ff7bff7b80d60 0x01cfffffffc00e00

def z535 : W := mkw 0x940000000000064a 0x9e10000000000e4f

def z536 : W := mkw 0x224ff7fff6049011 0xe7cffffffe1c3073

def z537 : W := mkw 0x100a182c41620b08 0x19fe783c41e20f8c

def z538 : W := mkw 0x183fef4009fffb8c 0x19bfffc001ffff8c

def z539 : W := mkw 0x220000c092049011 0xfff183c3c61e307f

def z540 : W := mkw 0x2a0000c09a04d095 0x9ff107c27e13f04f

def z541 : W := mkw 0x2200008092000011 0xe600000386000073

def z542 : W := mkw 0xc00f803701b80d60 0xe03c003801fc0ff0

def z543 : W := mkw 0x181a4c2429634b8c 0x1832040439e3cf8c

def z544 : W := mkw 0x006fefd397ffb000 0x01afffc387fff000

def z545 : W := mkw 0x0000000000000000 0x1e8002004602300f

def z546 : W := mkw 0x103fff2c61fb2b08 0x000c783801c00e00

def z547 : W := mkw 0x006ff7fff72d9000 0x01cffffffe2dc000

def z548 : W := mkw 0x9405101a4490064a 0x9f7d003a47d00e4f

def z549 : W := mkw 0x000a802500000000 0x0002800580000000

def z550 : W := mkw 0x0020084001ffb000 0x01a387c001fff000

def z551 : W := mkw 0x081a542c69214984 0x01ce7c3c7821c180

def z552 : W := mkw 0x0000080001630000 0x0020000001e3c000

def z553 : W := mkw 0x14053a0844d2220a 0x1fad7a0047d2300f

def z554 : W := mkw 0x3a1a5c6c6967db9d 0xfffe7c3c79ffffff

def z555 : W := mkw 0x9400101a4400064a 0x9ff1023a46123e4f

def z556 : W := mkw 0x3a1008c09b67db9d 0xfff387c7ffffffff

def z557 : W := mkw 0x2a0000c09a04d095 0x7e8287c5fe2ff1bf

def z558 : W := mkw 0x2a0a4cc09b67d095 0xffffffc7fffff1ff

def z559 : W := mkw 0x004ff73f64000000 0x01cd7a3a46000000

def z560 : W := mkw 0x0020080001fb2000 0x0000000001c00000

def z561 : W := mkw 0x3a5fffffff67db9d 0xffffffffffffffff

def z562 : W := mkw 0x0000670000000000 0x00807fc000000000

def z563 : W := mkw 0x222fefc093ffb011 0xe7afffc387fff073

def z564 : W := mkw 0x3a1a5cecfb67db9d 0x1ffe7ffc7fe3ff8f

def z565 : W := mkw 0x2a2fef4009fff095 0xffbfffc001fff1ff

def z566 : W := mkw 0x081a442429214984 0x19f204047823c18c

def z567 : W := mkw 0x404ff7bff7280920 0x61cffffffe2c01b0

def z568 : W := mkw 0x18105c086843428c 0x19fc7c3879c3ce0c

def z569 : W := mkw 0xc000000000000d60 0xe010000000000ff0

def z570 : W := mkw 0xfa1fdcfffbffdffd 0xffffffffffffffff

def z571 : W := mkw 0x94053a1a44d2264a 0x817d783a01d00e40

def z572 : W := mkw 0x006ff7fff69cb000 0x01cffffffe1c3000

def z573 : W := mkw 0x000a800001280000 0x00028000002c0000

def z574 : W := mkw 0x0000000000000000 0x017c003801c00e00

def z575 : W := mkw 0x080000400804d084 0x19f387c4783ff18c

def z576 : W := mkw 0x185fff3f6d634b8c 0x19fe7c3c79e3cf8c

def z577 : W := mkw 0x084ff7bffe004084 0x19fffffffe23c18c

def z578 : W := mkw 0x9c157e1a6cd366ce 0x9ffd7e3a7fd3fe4f

def z579 : W := mkw 0x004ac5a5b2000000 0x01c387c7fe000000

def z580 : W := mkw 0x000ac50000000000 0x000285c000000000

def z581 : W := mkw 0x940fba1a45fa264a 0x9ffffa3a47fe3e4f

def z582 : W := mkw 0x002acd4001ffb000 0x002285c001fff000

def z583 : W := mkw 0x220000c092049011 0x600081c1800c0030

def z584 : W := mkw 0x2a0000c09a04d095 0x000005c03801c000

def z585 : W := mkw 0x2a2ac5c09b2dd095 0x600285c5b82dc1b0

def z586 : W := mkw 0x0400220004002002 0x0600020006003003

def z587 : W := mkw 0x944fffbff6d2264a 0x01cfffffffc00e00

def z588 : W := mkw 0xc405a21304982462 0xe6018203861c3073

def z589 : W := mkw 0xbe053a5a4cd6f6df 0xfffd7a3a47ffffff

def z590 : W := mkw 0x2a1a44e4bb25d995 0xfff387c7fe3ff1ff

def z591 : W := mkw 0x8005001200900440 0x9ffd023a47d23e4f

def z592 : W := mkw 0x0000000000000000 0xfff38207c63e31ff

def z593 : W := mkw 0x006fff3f65fb2000 0x000c783801c00000

def z594 : W := mkw 0x002ac50001290000 0x0000000000000000

def z595 : W := mkw 0x2a0f80f79a04d095 0xffff87fffe3ff1ff

def z596 : W := mkw 0x185ff7bffe004b8c 0x19dffffffe000f8c

def z597 : W := mkw 0x3a1010ecfa04db9d 0xfff387fffe3fffff

def z598 : W := mkw 0x000f80b792000000 0x01cf87fffe000000

def z599 : W := mkw 0x2a0a54ecfa04d095 0xfffffffffe3ff1ff

def z600 : W := mkw 0xc02fa37701bcbd60 0xe17f83ff81fc3ff0

def z601 : W := mkw 0x80052a1200d22440 0x81fd7a3a01d23e40

def z602 : W := mkw 0x2a0000400804d095 0xfff10202463ff1ff

def z603 : W := mkw 0x185a5cbfff634b8c 0x19fe7c3fffe3cf8c

def z604 : W := mkw 0x2a0000c09a04d095 0x1ff207c47e23f18f

def z605 : W := mkw 0x142fff4845ffb20a 0x1fafffc047fff00f

def z606 : W := mkw 0x2a4010fffe04d095 0xfff387fffe3ff1ff

def z607 : W := mkw 0xc000003700000d60 0x0000003800000e00

def z608 : W := mkw 0x006ac5e5b32d9000 0x000285c5b82dc000

def z609 : W := mkw 0x9400181a4442064a 0x9ffc783a47c20e4f

def z610 : W := mkw 0x14207f484447b20a 0x1e807fc04603f00f

def z611 : W := mkw 0x2a4077c8fe04d095 0x1e807fc07e03f00f

def z612 : W := mkw 0x083fef6429fff984 0x01afffc439fff180

def z613 : W := mkw 0xc00f807701bc9d60 0xe1ff87ff81fffff0

def z614 : W := mkw 0xd40fba3f45fa2f6a 0xe17ff83f81fc0ff0

def z615 : W := mkw 0x2a0000c09a04d095 0x61c387c7fe2dc1b0

def z616 : W := mkw 0xd40fba3f45fa2f6a 0x000c783801c00e00

def z617 : W := mkw 0x8400000000902442 0x8600000000103043

def z618 : W := mkw 0xc00f803701b80d60 0xe00d803b81dc0e70

def z619 : W := mkw 0x946ffffff7ffb64a 0x9ffffffffffffe4f

def z620 : W := mkw 0x84052a1204d22442 0x87ad7a0207d23043

def z621 : W := mkw 0x103fff6c61ffbb08 0x01affff801fffe00

def z622 : W := mkw 0x800f003601b00d40 0x817f003e01f00fc0

def z623 : W := mkw 0x3a105cc8fa47d29d 0xfff3ffc7fe3ff1ff

def z624 : W := mkw 0x004ac52520000000 0x0000000000000000

def z625 : W := mkw 0x0000080000d22000 0x0020000001d23000

def z626 : W := mkw 0x00252a4001ffb000 0x01ad7a0001fff000

def z627 : W := mkw 0xae0522d29e94f4d7 0xfff387c7fe3ff1ff

def z628 : W := mkw 0x0005001200000000 0x014d003a00000000

def z629 : W := mkw 0xea0580d39a9cd4f5 0xfff387c7fe3ff1ff

def z630 : W := mkw 0x185addadfb634b8c 0x19fefdfdf9e3cf8c

def z631 : W := mkw 0x004ff73f64000000 0x018ffff800000000

def z632 : W := mkw 0x000f803700000000 0xe17f803f803c01f0

def z633 : W := mkw 0x00404580b2000000 0x000005c038000000

def z634 : W := mkw 0x9400080000d2264a 0x0000000001c00e00

def z635 : W := mkw 0x9c053a1a4cd266ce 0x9fff7e3e7ff3ffcf

def z636 : W := mkw 0x000f763e64000000 0x01cf7e3e7e000000

def z637 : W := mkw 0xc00f801301b80460 0xe12f800381fc0070

def z638 : W := mkw 0x1810102c68004b8c 0x19f2043c7823cf8c

def z639 : W := mkw 0x9c1a5c2c69f36fce 0x9ffe7c3c79f3ffcf

def z640 : W := mkw 0x0000004000049000 0x000183c0001c3000

def z641 : W := mkw 0x2a0000400804d095 0x60000000002dc1b0

def z642 : W := mkw 0x0000004000049000 0x9ff387c2463ff04f

def z643 : W := mkw 0x0000100840000000 0x01cc783840000000

def z644 : W := mkw 0x6a0a80e59b2cd9b5 0x600285c5b82dc1b0

def z645 : W := mkw 0x0005000000900000 0x012d000001d00000

def z646 : W := mkw 0x0000008092000000 0x000183c386000000

def z647 : W := mkw 0xc00a002401b80d60 0xe17e003c01fc0ff0

def z648 : W := mkw 0x101a5c2c61630b08 0x01ce7c3c79c00e00

def z649 : W := mkw 0xc00a802501b80d60 0xe032800581fc0ff0

def z650 : W := mkw 0xc04010bff6000d60 0xe050003ffe000ff0

def z651 : W := mkw 0x8005001200900440 0x000c003801c00e00

def z652 : W := mkw 0x181f7e2c69f36b8c 0x19ff7e3c79f3ff8c

def z653 : W := mkw 0x080000809a004084 0x19f387c7fe23c18c

def z654 : W := mkw 0x2a0000c09a04d095 0x1fc387c7fe03f00f

def z655 : W := mkw 0x2a0000c09a04d095 0x79f285c5f82fc1bc

def z656 : W := mkw 0xd400103f44000f6a 0xfe50003fc6000fff

def z657 : W := mkw 0x940fff1a44d2264a 0x9ffffffa47d23e4f

def z658 : W := mkw 0x2a2008c09bfff095 0xfff387c7fffff1ff

def z659 : W := mkw 0x2a0000809a004095 0xffd387c7fe0001ff

def z660 : W := mkw 0x100a5c0841630208 0x19fe7c3841e3ce0c

def z661 : W := mkw 0xd81a5c2c69fb4fec 0xf9fe7c3c79ffcffc

def z662 : W := mkw 0x942fff1a45fb264a 0x9ffd7a3a47d23e4f

def z663 : W := mkw 0x18105c2c68434b8c 0x18d07c3c7803cf8c

def z664 : W := mkw 0x002fe740009cb000 0x018fffc0001c3000

def z665 : W := mkw 0x0045b39bd6000000 0x01cdfbfbc6000000

def z666 : W := mkw 0x000fe70000000000 0x000c780000000000

def z667 : W := mkw 0x2a6ffffffffff095 0xfffffffffffff1ff

def z668 : W := mkw 0x002fef4001ffb000 0x002c780001fff000

def z669 : W := mkw 0x8405221204902442 0x0000000000000000

def z670 : W := mkw 0x002023400004b000 0x000003c000003000

def z671 : W := mkw 0x0810002428004984 0x0000000438000180

def z672 : W := mkw 0xc005801301b80d60 0xe031800381fc0ff0

def z673 : W := mkw 0xc005001201b80d60 0xe17d003a01fc0ff0

def z674 : W := mkw 0x0040009396000000 0x0000000386000000

def z675 : W := mkw 0x0005321a44000000 0x9ffd7a3a4612304f

def z676 : W := mkw 0x9c153a3e6cd26fce 0x9ffd7a3e7fd23fcf

def z677 : W := mkw 0x0800000008004084 0x183000000023c18c

def z678 : W := mkw 0x2a0000c09a04d095 0xfe5285c7fe2dc1ff

def z679 : W := mkw 0x220000c092049011 0x060003c006003003

def z680 : W := mkw 0x1c1a7e2c6d636b8e 0x1ffe7e3c7fe3ff8f

def z681 : W := mkw 0x400f803701280920 0x614f803f802c01b0

def z682 : W := mkw 0x002fef0001fb2000 0x012ff80001fc0000

def z683 : W := mkw 0x004a54bff6000000 0x01ce7c3ffe000000

def z684 : W := mkw 0xc00f803701b80d60 0xe05c003f81c00ff0

def z685 : W := mkw 0x104fffbff6420208 0x19ffffffffc20e0c

def z686 : W := mkw 0xd00f983f41fa0f68 0xf9fff83fc1fe0ffc

def z687 : W := mkw 0xc04fa3b797b80d60 0xe17f83ff87fc0ff0

def z688 : W := mkw 0x183fff4869fff28c 0x19afffc079fff00c

def z689 : W := mkw 0x004ff73f64000000 0x014ff83f80000000

def z690 : W := mkw 0xc00fcc3701fb0d60 0xe1fffc3f81ffcff0

def z691 : W := mkw 0x0000004000049000 0x000285c0002dc000

def z692 : W := mkw 0x94053a1a44d2264a 0x9e5c783a47c00e4f

def z693 : W := mkw 0x2a00000008004095 0xfe100000000001ff

def z694 : W := mkw 0x000fcc0001fb0000 0x01affc0001ffc000

def z695 : W := mkw 0x942fff5a45ffb64a 0x01affff801fffe00

def z696 : W := mkw 0x0000000000000000 0x018387c000000000

def z697 : W := mkw 0x004ff7fff6049000 0x01effffffe3ff000

def z698 : W := mkw 0x000fb23f44000000 0x01cffa3fc6000000

def z699 : W := mkw 0xc00fd43f61b80d60 0xe1fffc3ff9fc0ff0

def z700 : W := mkw 0x940fba3f44d2264a 0x9ffffa3fc7d23e4f

def z701 : W := mkw 0xea0f80f79bbcddf5 0xe17f85ffb9fdcff0

def z702 : W := mkw 0x2a0000c09a04d095 0x61a387c5b83ff1b0

def z703 : W := mkw 0x944fff3f64d2264a 0x000c783801c00e00

def z704 : W := mkw 0x1810180849634b8c 0x19fc783841e3cf8c

def z705 : W := mkw 0x8005001200900440 0x8001000200100040

def z706 : W := mkw 0x004ff73f64000000 0x01ce7c3c78000000

def z707 : W := mkw 0x002fef4001ffb000 0x87afffc207fff043

def z708 : W := mkw 0xc04ff7bff7b80d60 0x81ffffffffd00e40

def z709 : W := mkw 0x000ff73f60000000 0x01cffffff8000000

def z710 : W := mkw 0x000fef4001679000 0x01afffc001fff000

def z711 : W := mkw 0x000a4c4001679000 0x01ae7fc001e3f000

def z712 : W := mkw 0x181a5c2c69634b8c 0x185e7c3c79e1cf8c

def z713 : W := mkw 0x3e107ec8fe47f29f 0x1e807fc07e03f00f

def z714 : W := mkw 0x2a2fef809bfb6095 0xfe5c7807ffc001ff

def z715 : W := mkw 0x004532bff6000000 0x01cffffffe000000

def z716 : W := mkw 0x004ff7bff6000000 0x018ffffdb8000000

def z717 : W := mkw 0x004af7bff6000000 0x00c2fffffe000000

def z718 : W := mkw 0x942fef4001ffb64a 0x9fffffc247fffe4f

def z719 : W := mkw 0xc00f803701b80d60 0xe05e803f81ec0ff0

def z720 : W := mkw 0x000acd0001630000 0x01aefdc001e3c000

def z721 : W := mkw 0x321a5cecf3679b19 0xe60dfbfb87dc3e73

def z722 : W := mkw 0x002fef6401ffb900 0xe1ffffff81fffff0

def z723 : W := mkw 0x0000674000049000 0x01a3ffc0003ff000

def z724 : W := mkw 0xc0206f770047bd60 0xe0d07fff8003fff0

def z725 : W := mkw 0x2a4ff77f6c04d095 0xfe3c7838003ff1ff

def z726 : W := mkw 0x00407788f6000000 0x01cc7ff87e000000

def z727 : W := mkw 0x004ad5bff6000000 0x01cefdfffe000000

def z728 : W := mkw 0x002ae740012d9000 0x0082ffc0002dc000

def z729 : W := mkw 0xc00fa23701b80d60 0xe1fffa3f81fc0ff0

def z730 : W := mkw 0x8c1f66362db16dc6 0x860306063e31f1c3

def z731 : W := mkw 0x404ff7bff7280920 0x01cffffffe000000

def z732 : W := mkw 0xc00f803701b80d60 0xe1ff843ff9fc0ff0

def z733 : W := mkw 0x181a5c2c69634b8c 0x9ffe7c3c79f3ffcf

def z734 : W := mkw 0x002acd4001ffb000 0x01aefdc001fff000

def z735 : W := mkw 0x8005329ad6900440 0xe1fffffffffc0ff0

def z736 : W := mkw 0x000f6e4001f7b000 0x01afffc001fff000

def z737 : W := mkw 0x004ff7bff6000000 0x9fdffffffe00004f

def z738 : W := mkw 0x185010acfe004b8c 0x1850003c7e000f8c

def z739 : W := mkw 0x002fef6401ffb900 0x01afffc401fff180

def z740 : W := mkw 0xd42fef4001ffbf6a 0xffbfffc001ffffff

def z741 : W := mkw 0x9400181a4442064a 0x9ffd7a3a47d23e4f

def z742 : W := mkw 0xc04ff7bff7200d60 0xe1ffffffffe00ff0

def z743 : W := mkw 0x006fef5305ffb000 0x01afffc001fff000

def z744 : W := mkw 0xd42fef7701ffbf6a 0xffffffff81ffffff

def z745 : W := mkw 0x6a4ac5e5bb2cd9b5 0x600285c5b82dc1b0

def z746 : W := mkw 0xea0f80f79bbcddf5 0x1e8c07f87fc3fe0f

def z747 : W := mkw 0xc00fa33701b80d60 0xe17f83ff81fc0ff0

def z748 : W := mkw 0x00206f400047b000 0x01ac7fc001c3f000

def z749 : W := mkw 0x0045779af6000000 0x00817fc27e000000

def z750 : W := mkw 0x404ff7bff6000920 0x61cffffffe0001b0

def z751 : W := mkw 0x002fef6421ffb000 0x01afffc439fff000

def z752 : W := mkw 0x002a6f400167b000 0x00827fc00023f000

def z753 : W := mkw 0x004ff7adf6000000 0x018fffc5fe000000

def z754 : W := mkw 0x3e0008400846f29f 0x1e0000000003f00f

def z755 : W := mkw 0x004ad5adf2000000 0x01cffffffe000000

def z756 : W := mkw 0x00002a400046b000 0x00807fc00003f000

def z757 : W := mkw 0x000a772c60000000 0x01ce7ffc78000000

def z758 : W := mkw 0x9405ba1b44d2264a 0x9ffdfa3bc7d23e4f

def z759 : W := mkw 0x84256f5204d7b442 0x86817fc20613f043

def z760 : W := mkw 0x004ae7a5b2000000 0x0082ffc5b8000000

def z761 : W := mkw 0x002fef5201ffb000 0x01effffa01fff000

def z762 : W := mkw 0x004fd5bff2000000 0x01cffdfff8000000

def z763 : W := mkw 0x0005228092000000 0x01cfffc7fe000000

def z764 : W := mkw 0xbe053adaded6f6df 0x600efdfdb9edcfb0

def z765 : W := mkw 0x94053a1a44d2264a 0x9ffffffa47d23e4f

def z766 : W := mkw 0xc02fef7701ffbd60 0xe1affffb81fffe70

def z767 : W := mkw 0x540aba2d456a2b2a 0x7e82fa05c62e31bf

def z768 : W := mkw 0x581a5c2c696b4bac 0x79fe7c3c79efcfbc

def z769 : W := mkw 0x000a6f0001630000 0x01ae7fc001e3c000

def z770 : W := mkw 0x002fef4001ffb000 0x012ffdc001fdc000

def z771 : W := mkw 0xc02fe77701bd9d60 0xe1ffffff81fdcff0

def z772 : W := mkw 0x0045b39bd6000000 0x01cffffffe000000

def z773 : W := mkw 0x3a1010acfa004b9d 0x1e50003c7e000f8f

def z774 : W := mkw 0x183f886409fffb8c 0x197f803c01ffff8c

def z775 : W := mkw 0xc04ff7bff7b80d60 0x600efdfdb9ec0fb0

def z776 : W := mkw 0x00407788f6000000 0x00007dc038000000

def z777 : W := mkw 0x185010bffe00428c 0x1840003ffe00000c

def z778 : W := mkw 0xea4010bffe004df5 0xfe50003ffe000fff

def z779 : W := mkw 0xfa1f887709ffdffd 0xff7f803f81ffffff

def z780 : W := mkw 0x000a002401200900 0x617e803d81ec0fb0

def z781 : W := mkw 0x842fef5205ffb442 0x87fffffa07fffe43

def z782 : W := mkw 0xfe0f887709feffff 0xff7f803f81ffffff

def z783 : W := mkw 0x1835b36c689cfb8c 0x185183fc781c3f8c

def z784 : W := mkw 0xd44ff7bff7b80f6a 0xfffffffffffc0fff

def z785 : W := mkw 0xc02fef5301ffb460 0xe1ffffc781fff1f0

def z786 : W := mkw 0x004a7788f6000000 0x018e7fc07e000000

def z787 : W := mkw 0x942ad55a452d964a 0x9e5285fa462dce4f

def z788 : W := mkw 0xc00f803701b80d60 0xe03d803b81fc0ff0

def z789 : W := mkw 0xc0407788f7b80d60 0xe0b07fc07ffc0ff0

def z790 : W := mkw 0xc02fef7701ffbd60 0x61affffd81ffffb0

def z791 : W := mkw 0x000a542c60000000 0x01cffffc78000000

def z792 : W := mkw 0x000fef3701630900 0x01ffffff81e3cf80

def z793 : W := mkw 0x942fef4001ffb64a 0x01afffc001fffe00

def z794 : W := mkw 0x8005321a44900440 0x9ffd7a3a47d23e4f

def z795 : W := mkw 0x006ff7bff6982000 0x01cffffffe000000

def z796 : W := mkw 0x581a5c2d69634bac 0x79fe7c3df9e3cfbc

def z797 : W := mkw 0x183008400967fb8c 0x1830000001e3ff8c

def z798 : W := mkw 0x1855ab939f634b8c 0x183183c387e3cf8c

def z799 : W := mkw 0x002fef6501ffb000 0x01afffc581fff000

def z800 : W := mkw 0xc00fcc7701ff9d60 0xe1ffffff81fffff0

def z801 : W := mkw 0x0025ef4000dfb000 0x00807fc00003f000

def z802 : W := mkw 0x00206f400047b000 0x1e807fc04603f00f

def z803 : W := mkw 0xc02fef7701ffbd60 0xe17ffdff81fdcff0

def z804 : W := mkw 0xc04ff7bff6000460 0xe1cffffffe000070

def z805 : W := mkw 0xc40fa23705b82d62 0xe17f803f81fc0ff0

def z806 : W := mkw 0xd815dc1b68db46ec 0xf881fc03f81fc07c

def z807 : W := mkw 0x404ff7bff7280920 0xe1fffffffe3c01f0

def z808 : W := mkw 0x9440779af600064a 0x9ed07ffa7e000e4f

def z809 : W := mkw 0x804ff7bff6900440 0x9fffffffffd23e4f

def z810 : W := mkw 0x004ff7bff6980000 0x01cffffffe1c0000

def z811 : W := mkw 0x004ff7bff6000000 0x0083ffc7fe000000

def z812 : W := mkw 0x006018fff7ffb000 0x0060003ffffff000

def z813 : W := mkw 0x144ff7bff600020a 0x1fcffffffe00000f

def z814 : W := mkw 0x944acda5b2d2264a 0x9e3285c5b9d23e4f

def z815 : W := mkw 0x181a5c2c69634b8c 0x183e7c3c39e3cf8c

def z816 : W := mkw 0x004ff7bff6000000 0x004efdfffe000000

def z817 : W := mkw 0x000fcc4001ff9000 0x01afffc001fff000

def z818 : W := mkw 0x94053a1a44d2264a 0x9ebc7a3847d23e4f

def z819 : W := mkw 0x14003a084442220a 0x1e8c7a3847c23e0f

def z820 : W := mkw 0xc04ff7bff6980460 0xe1ffffffffdc0e70

def z821 : W := mkw 0x181a5c2c69634b8c 0x79fefc3df9efcfbc

def z822 : W := mkw 0x004ff7adf2000000 0x01cffffdf8000000

def z823 : W := mkw 0x002fef7701ffb900 0x01ffffff81ffff80

def z824 : W := mkw 0xe245a3d3969c9471 0xe60183c3861c3073

def z825 : W := mkw 0x004ff7bff7210000 0x01cffffffe21c000

def z826 : W := mkw 0xea20084009fffdf5 0xfe30000001ffffff

def z827 : W := mkw 0xc00fa23705b80d60 0xe17f823f87fc0ff0

def z828 : W := mkw 0x004a77acf6000000 0x01cffffffe000000

def z829 : W := mkw 0x402fef6501ffb920 0x61fffffd81ffffb0

def z830 : W := mkw 0x94053a1a44d2264a 0xfffd7a3fc7d23fff

def z831 : W := mkw 0x004ff7bff7200900 0x01cffffffe200180

def z832 : W := mkw 0x0000678092000000 0x00807fc07e000000

def z833 : W := mkw 0x14206f400047b20a 0x1e807fc00003f00f

def z834 : W := mkw 0x004ff7bff6900000 0x01efffffffd00000

def z835 : W := mkw 0x944ff7bff690064a 0x9fffffffffd00e4f

def z836 : W := mkw 0x94053a1a44d2264a 0xfffdfa3bc7de3e7f

def z837 : W := mkw 0x004af7adf6000000 0x0002fdc5b8000000

def z838 : W := mkw 0xbe1010befe004fdf 0xfe50003ffe000fff

def z839 : W := mkw 0x404ff7bff7b80920 0x61effffffffc01b0

def z840 : W := mkw 0x00204d4000479000 0x00807dc00003c000

def z841 : W := mkw 0x2a00084008d6f095 0xfe30000001fff1ff

def z842 : W := mkw 0x000a54acf3200900 0xe1fffffffffc0ff0

def z843 : W := mkw 0x004ff7bff6902000 0x01cffffffe103000

def z844 : W := mkw 0x9445bb1b44d2264a 0x9ffd7a3a47d23e4f

def z845 : W := mkw 0x000a5c2c61630900 0x01fe7c3c79e3cf80

def z846 : W := mkw 0x002f6f4001f7b000 0x01af7fc001f3f000

def z847 : W := mkw 0x002aef40016fb000 0x01aeffc001eff000

def z848 : W := mkw 0x002fef4001ffb000 0x01efffc247fff000

def z849 : W := mkw 0x0025ef4000dfb000 0x01adffc001dff000

def z850 : W := mkw 0x181a5c2c69634b8c 0x017e7c3c39e1cf80

def z851 : W := mkw 0x944ff7bff690264a 0x9fdffffffe103e4f

def z852 : W := mkw 0xc02fef4001ffbd60 0xe1ffffc781fffff0

def z853 : W := mkw 0xc00f803701b80d60 0xf9ff803fc1fe0ffc

def z854 : W := mkw 0xfe0f90bfdfb84fff 0xff7f803ffffc0fff

def z855 : W := mkw 0x181a5c2c69634b8c 0x187c783c79e3cf8c

def z856 : W := mkw 0xc04fc53721b80d60 0xe17f803f81fc0ff0

def z857 : W := mkw 0x002fef4001ffb000 0x0083ffc0003ff000

def z858 : W := mkw 0x004ff7bff6000000 0x000fffffbe000000

def z859 : W := mkw 0x004077acf6000000 0x00c07ffc7e000000

def z860 : W := mkw 0x002ac540012d9000 0x018efdc0002dc000

def z861 : W := mkw 0x181a5c2c69634b8c 0x18bc7c3879e3cf8c

def z862 : W := mkw 0x0005329ad6000000 0x01cd7ffa7e000000

def z863 : W := mkw 0x181a5c2c69634b8c 0x99ff7c3e79f3cfcc

def z864 : W := mkw 0x94206f4000d7b64a 0x9eb07fc001d3fe4f

def z865 : W := mkw 0xbe00109ade0046df 0x9e50003a7e000e4f

def z866 : W := mkw 0x94053a1a44d2264a 0x9fff7e3e7fd23e4f

def z867 : W := mkw 0x842fef5205ffb442 0x01afffc001fff000

def z868 : W := mkw 0x404ff7bff7280920 0x61ffffffffec0fb0

def z869 : W := mkw 0xa625a3d2969cb453 0xe60183c3861c3073

def z870 : W := mkw 0x004ff79af6000000 0x01cffffa7e000000

def z871 : W := mkw 0x2a2008400847f095 0xfe300000003ff1ff

def z872 : W := mkw 0x002fef770047b000 0x01cfffff8003f000

def z873 : W := mkw 0x000a4c6401679900 0xe1ffffff81fffff0

def z874 : W := mkw 0x181a5c2c69634b8c 0x1ffe7e3c7fe3ff8f

def z875 : W := mkw 0x00206f4000d7b000 0x00a07fc001d3f000

def z876 : W := mkw 0x0020674000059000 0x00807fc00001c000

def z877 : W := mkw 0x003fef6421ffb900 0x01afffc001fff000

def z878 : W := mkw 0xc40f803701b82d62 0xe77f803f81fc3ff3

def z879 : W := mkw 0x804ff7bff7b00d40 0x81fffffffff00fc0

def z880 : W := mkw 0x0045f79bf6000000 0x01c3ffc7fe000000

def z881 : W := mkw 0x04206f400447b002 0x06807fc00603f003

def z882 : W := mkw 0x0000674000049000 0x00807fc00003f000

def z883 : W := mkw 0x00206f400047b000 0x0081ffc0001ff000

def z884 : W := mkw 0xc065a3d3969cb460 0xe00183c3861c3070

def z885 : W := mkw 0x002a6f400167b000 0x008c7fc001c3f000

def z886 : W := mkw 0x0000000000000000 0xe17f803f81fc0ff0

def z887 : W := mkw 0x04407788f6002002 0x06807fc07e003003

def z888 : W := mkw 0xbe05109ade9046df 0xff7f803ffffc0fff

def z889 : W := mkw 0xc04ff7bff7b80d60 0xfffffffffffe3fff

def z890 : W := mkw 0x002a6f640167b900 0x01fe7ffc01e3ff80

def z891 : W := mkw 0x000a54acf2000000 0x01ce7ffc7e000000

def z892 : W := mkw 0xc00f803701b80d60 0xe77f823f87fc3ff3

def z893 : W := mkw 0xc42fef5305ffb462 0xe7afffc387fff073

def z894 : W := mkw 0x800f003601b00d40 0xe17f803f81fc0ff0

def z895 : W := mkw 0x000ff79ad6000000 0x01cffffffe000000

def z896 : W := mkw 0x002fef6401ffb000 0x01effffc01fff000

def z897 : W := mkw 0x004a77acf6000000 0x00827fc47e000000

def z898 : W := mkw 0x402fef4001ffb920 0x61afffc001fff1b0

def z899 : W := mkw 0x002fef4001ffb000 0x01aefdc001efc000

def z900 : W := mkw 0xc44ff7bff7b82d62 0xe7fffffffffc3ff3

def z901 : W := mkw 0x404ff7bff6080020 0x61cffffffe0c0030

def z902 : W := mkw 0x000ff73e64000000 0x01cffffe7e000000

def z903 : W := mkw 0x00407788f6000000 0x0183ffc07e000000

def z904 : W := mkw 0xc02fc53701b90d60 0xe17f803f81fc0ff0

def z905 : W := mkw 0x002fef4001ffb000 0x01ffffc401fff180

def z906 : W := mkw 0x002fef4001ffb000 0xffffffc7c7fff1ff

def z907 : W := mkw 0x6a1ac4e5bb2dd9b5 0x600285c5b82dc1b0

def z908 : W := mkw 0xc00fe7b793b80d60 0xe1fffffffffc0ff0

def z909 : W := mkw 0x085010bffe004984 0x0040003ffe000180

def z910 : W := mkw 0x002acd40016f9000 0x0082fdc0002fc000

def z911 : W := mkw 0x004ff7bff7b80900 0x01fffffffffc0f80

def z912 : W := mkw 0x000a4c4001679000 0x01aefdc001efc000

def z913 : W := mkw 0x181a5c2c69634b8c 0x188e7c3c79e3cf8c

def z914 : W := mkw 0x1c1a5c2c6d634b8e 0x1ffe7c3c7fe3cf8f

def z915 : W := mkw 0x3a0018c8da46d29d 0x1e807fc07e03f00f

def z916 : W := mkw 0x0040f789f6000000 0x0080ffc1fe000000

def z917 : W := mkw 0xc04ff7bff7b80d60 0x61cfffffffec0fb0

def z918 : W := mkw 0xc00f803701b80d60 0xe05d803f81dc0ff0

def z919 : W := mkw 0x800f803700900440 0xe17f803f81fc0ff0

def z920 : W := mkw 0x002aef400047b000 0x0082ffc00003f000

def z921 : W := mkw 0x00003288d6000000 0x00807fc07e000000

def z922 : W := mkw 0x004ff7bff7b80000 0x01cfffffffc00000

def z923 : W := mkw 0xc02fef7701ffbd60 0x600efdfd81edcfb0

def z924 : W := mkw 0x00006f0000430000 0x00807fc00003c000

def z925 : W := mkw 0xc00f803701b80d60 0xe00f803f81fc0ff0

def z926 : W := mkw 0x004a77bff6000000 0x01ce7ffffe000000

def z927 : W := mkw 0xc02fef4001ffb460 0xe1afffc001fff070

def z928 : W := mkw 0x804ff7bff6900440 0x81cffffffe100040

def z929 : W := mkw 0x00003288d6000000 0x01c3ffc7fe000000

def z930 : W := mkw 0x2a4f90bffe004095 0xff7f803ffe3c01ff

def z931 : W := mkw 0x002aef40016fb000 0x00807fc00003f000

def z932 : W := mkw 0x9c30084009ffffce 0x9e30000001ffffcf

def z933 : W := mkw 0xc02fef7701ffb460 0xe1efffff81fff070

def z934 : W := mkw 0x00407788f6000000 0x0082ffc5fe000000

def z935 : W := mkw 0x000fe78093b80000 0xe1ffffc7fffc01f0

def z936 : W := mkw 0x14053a1a4442220a 0x1ffd7a3a47c23e0f

def z937 : W := mkw 0x004ff7bff6000000 0x000c7df838000000

def z938 : W := mkw 0x94003a0844d2264a 0x9ffc7a3847d23e4f

def z939 : W := mkw 0x142fef4001ffb20a 0x1fafffc001fff00f

def z940 : W := mkw 0xbe05085208d6f6df 0xff7f803f81ffffff

def z941 : W := mkw 0x000fe70000000000 0x01afffc00023c000

def z942 : W := mkw 0xc005003701b80d60 0xe17d003f81fc0ff0

def z943 : W := mkw 0x000f802401b80900 0xe17f803f81fc0ff0

def z944 : W := mkw 0x404af7adf7280920 0x6082ffc5fe2c01b0

def z945 : W := mkw 0x800f801201b80440 0xe17f803f81fc0ff0

def z946 : W := mkw 0x000fe77700049000 0xe1ffffff803ff1f0

def z947 : W := mkw 0x00206f4000dfb000 0x00807fc0001ff000

def z948 : W := mkw 0x000fe78092000000 0x018fffc07e000000

def z949 : W := mkw 0x0820084009fff084 0x1830000001fff18c

def z950 : W := mkw 0x004577bff6000000 0x01cd7ffffe000000

def z951 : W := mkw 0x181a5c2c69634b8c 0x01ce7c3c79e1cf80

def z952 : W := mkw 0xfe0010bfde004fff 0xfe50003ffe000fff

def z953 : W := mkw 0xc00a803701280d60 0xe17e803f81ec0ff0

def z954 : W := mkw 0xc44ff7bff6982462 0xe7cffffffe1c3073

def z955 : W := mkw 0xe225a3d3929cb471 0xe60183c3861c3073

def z956 : W := mkw 0xd4053a1a44da266a 0xfffd7a3a47de3e7f

def z957 : W := mkw 0x804ff7bff6000440 0x81dffffffe000e40

def z958 : W := mkw 0x002fe740009cb000 0x01afffc0003ff000

def z959 : W := mkw 0x081a4c2429634984 0x01fe7c3c39e3cf80

def z960 : W := mkw 0x000fb2bfd6000000 0x01cffffffe000000

def z961 : W := mkw 0xc04ff7bff7b80460 0xe1effffffffc0070

def z962 : W := mkw 0x004ff7bff7200900 0x01cfffffffc00e00

def z963 : W := mkw 0x004a55acf2000000 0x01ce7dfc78000000

def z964 : W := mkw 0x000a444000049000 0x01afffc0003ff000

def z965 : W := mkw 0x00256f4000d7b000 0x00817fc00013f000

def z966 : W := mkw 0xc005803700980d60 0xe17d803f81dc0ff0

def z967 : W := mkw 0x00406780b2000000 0x00807fc038000000

def z968 : W := mkw 0x002fef4001ffb000 0x008dffc001dff000

def z969 : W := mkw 0x181a5c2c69634b8c 0x19ff7e3e7fe3cf8c

def z970 : W := mkw 0x004077bff6000000 0x00807ff87e000000

def z971 : W := mkw 0x004ff788f7b80000 0x01afffc07ffc0000

def z972 : W := mkw 0x00407788f6000000 0x01c27fc47e000000

def z973 : W := mkw 0x004af7adf6000000 0x00807fc07e000000

def z974 : W := mkw 0x18105c086843428c 0x188c7c3879c3ce0c

def z975 : W := mkw 0x0000678092000000 0x01c3ffc7fe000000

def z976 : W := mkw 0x3e001088de00429f 0x1e0000007e00000f

def z977 : W := mkw 0x8045779af6900440 0x81fd7ffa7fd00e40

def z978 : W := mkw 0xc02fef7701ffbd60 0x01fffffc01ffff80

def z979 : W := mkw 0x00407788f6000000 0x1e807fc07e02300f

def z980 : W := mkw 0x002a4d4001679000 0x01ae7dc001e3c000

def z981 : W := mkw 0x404fe7a5b3b80920 0x61afffc5b9fc01b0

def z982 : W := mkw 0x004ff7bff6000000 0x01fffffffe200180

def z983 : W := mkw 0x3a1008400967db9d 0x7830000001efcfbc

def z984 : W := mkw 0x002fef6401ffb900 0x01affff801fffe00

def z985 : W := mkw 0x004ff7bff6000000 0x87cffffffe103043

def z986 : W := mkw 0x080a542c69204984 0x19fe7c3c79e3cf8c

def z987 : W := mkw 0x000fe74000049000 0x018fffc00003f000

def z988 : W := mkw 0xa645a3d39694b453 0xe60183c3861c3073

def z989 : W := mkw 0x002fef4001ffb900 0x01bfffc001ffff80

def z990 : W := mkw 0x004ff7bff6000000 0x004dfbfffe000000

def z991 : W := mkw 0x004ff7bff6000000 0xfffffffffe3e31ff

def z992 : W := mkw 0x94053a1a44d2264a 0x9e3d7a3a07d23e4f

def z993 : W := mkw 0x00206f400047b000 0x01a17fc00013f000

def z994 : W := mkw 0x3a5010bffe004b9d 0xfe50003ffe000fff

def z995 : W := mkw 0x94053a1a44d2264a 0x1ffc7a3847c23e0f

def z996 : W := mkw 0x000fe70000000000 0x01cfffc478000000

def z997 : W := mkw 0x94003a1a4442264a 0x9ffc7a3a47c23e4f

def z998 : W := mkw 0x002fef400047b000 0x008c7fc00003f000

def z999 : W := mkw 0x2a401088fe004095 0x1e0000007e00000f

def z1000 : W := mkw 0x804ff7bff7b80440 0x81fffffffffc0e40

def z1001 : W := mkw 0x402fef7701ffb920 0x61efffff81fff1b0

def z1002 : W := mkw 0x004ff7acf6000000 0x01cffffc7e000000

def z1003 : W := mkw 0xc04ff7bff7b80d60 0xe1cfffffffdc0e70

def z1004 : W := mkw 0x00407788f6000000 0x9ff17fc27e12304f

def z1005 : W := mkw 0x2a3ac5e4bb2dd995 0x600285c5b82dc1b0

def z1006 : W := mkw 0x181a5c2c69634b8c 0x01ae7c3c39e3cf80

def z1007 : W := mkw 0x004ac5a5b2000000 0x018efdc5b8000000

def z1008 : W := mkw 0x3a101088fa00429d 0x1e0000007e00000f

def z1009 : W := mkw 0x94053a1a44d2264a 0x9e8d7a3a47d23e4f

def z1010 : W := mkw 0x00405588f2000000 0x00807dc078000000

def z1011 : W := mkw 0x004ff7bff6000000 0x01effffffe123000

def z1012 : W := mkw 0xc02fef7701ffbd60 0xffffffffc7ffffff

def z1013 : W := mkw 0x804ff7bff6900440 0xe1fffffffffc0ff0

def z1014 : W := mkw 0xc00fc43701b80d60 0xe1fffc3f81fc0ff0

def z1015 : W := mkw 0x102fef4001ffb208 0x19bfffc001fffe0c

def z1016 : W := mkw 0x844ff7bff6902442 0x87ffffffffd03e43

def z1017 : W := mkw 0xc00faa7701febd60 0xe1ffffff81fffff0

def z1018 : W := mkw 0x105ff7bff6000b08 0x01cffffffe000e00

def z1019 : W := mkw 0x402aef65016fb920 0x6082ffc5802ff1b0

def z1020 : W := mkw 0x400a802501280920 0xe17f803f81fc0ff0

def z1021 : W := mkw 0x002fef4001ffb000 0x01efffc781fff000

def z1022 : W := mkw 0x004ff7bff6000000 0x01ffffffffc00e00

def z1023 : W := mkw 0x185f90bfff204b8c 0x197f803fffe00f8c

def z1024 : W := mkw 0xc00a802501b80d60 0xe17e803d81fc0ff0

def z1025 : W := mkw 0x00407788f6000000 0x0081ffc3fe000000

def z1026 : W := mkw 0x802fef5201ffb440 0x01affff801fffe00

def z1027 : W := mkw 0xc00fc53701b80d60 0xe17f85ff81fc0ff0

def z1028 : W := mkw 0x80052a1200d22440 0x9ffd7a3a47d23e4f

def z1029 : W := mkw 0xfa10084009ffdffd 0xfe30000001ffffff

def z1030 : W := mkw 0x002fef4001ffb000 0x1fafffc047fff00f

def z1031 : W := mkw 0x2a4010bffe004095 0x1e40003ffe00000f

def z1032 : W := mkw 0x844ff7bff6902442 0x9ffffffffe12304f

def z1033 : W := mkw 0x2a4010bffe004095 0x6040003ffe0001b0

def z1034 : W := mkw 0xc02fa33701b82d60 0xe17f803f81fc0ff0

def z1035 : W := mkw 0xc00f803701b80d60 0xe1ff823f81fe3ff0

def z1036 : W := mkw 0x002aef4001ffb000 0x00a2ffc001fff000

def z1037 : W := mkw 0x00001088d2000000 0x01cffffffe000000

def z1038 : W := mkw 0x802fef5201ffb440 0xe1ffffff81fffff0

def z1039 : W := mkw 0xfe00084009feffff 0xfe30000001ffffff

def z1040 : W := mkw 0x802fef7601ffbd40 0x81fffffe01ffffc0

def z1041 : W := mkw 0x00052a4000d6b000 0x01ad7fc001d3f000

def z1042 : W := mkw 0x002a6f400167b000 0x01afffc001fff000

def z1043 : W := mkw 0x2a05325a4c04d095 0xfffd7a3a463ff1ff

def z1044 : W := mkw 0x000fe7b792000000 0x01cffffffe000000

def z1045 : W := mkw 0x0025ab4000deb000 0x01afffc001fff000

def z1046 : W := mkw 0x94053a1a44d2264a 0x9e5d7a3a47d03e4f

def z1047 : W := mkw 0xc00f803701b80d60 0xe1ff843f81ffcff0

def z1048 : W := mkw 0x00206f4001ffb000 0x00807fc001c3f000

def z1049 : W := mkw 0xc00f803701b80d60 0x617e803d81ec0fb0

def z1050 : W := mkw 0x94053a1a44d2264a 0x1fad7a3847d23e0f

def z1051 : W := mkw 0xc04ff7bff7b80d60 0x01ffffffffe00f80

def z1052 : W := mkw 0x183add2c696b4b8c 0x19fe7c3c79e3cf8c

def z1053 : W := mkw 0xc04fd5bff3b80d60 0xe1fffdfff9fc0ff0

def z1054 : W := mkw 0x3a507fc8fe47d29d 0x1e807fc07e03f00f

def z1055 : W := mkw 0x00206f400047b000 0x00a07fc0003ff000

def z1056 : W := mkw 0x0000084000469000 0x01afffc001fff000

def z1057 : W := mkw 0xaa0500d29a94d4d5 0x9ffd07fa7fd3fe4f

def z1058 : W := mkw 0x2a0000c09a04d095 0xfe8387c7fe3ff1ff

def z1059 : W := mkw 0xc02fef5301ffb460 0xe1fffffb81fffe70

def z1060 : W := mkw 0x844ff7bff6000442 0x87cffffffe000043

def z1061 : W := mkw 0x402fef4101ffb020 0x61afffc181fff030

def z1062 : W := mkw 0x402fef6501ffb920 0x01afffc001fff000

def z1063 : W := mkw 0x002fef4001ffb000 0x81ffffc201fff040

def z1064 : W := mkw 0x002a6f400047b000 0x018e7fc00003f000

def z1065 : W := mkw 0x404ad5adf3280920 0x61fefdfdf9ec0fb0

def z1066 : W := mkw 0x94053a1a44d2264a 0x9edc7a3a47c23e4f

def z1067 : W := mkw 0xc000003701b80d60 0xe173803f81fc0ff0

def z1068 : W := mkw 0x101a5c2c61630b08 0x01ee7c3c79e3ce00

def z1069 : W := mkw 0x804ff7bff6900440 0x01cfffffffc00e00

def z1070 : W := mkw 0x004fe79396000000 0x01cfffc7fe000000

def z1071 : W := mkw 0x002fcd4001ff9000 0x01affdc001ffc000

def z1072 : W := mkw 0xc04ff7bff6980d60 0xe1dffffffe1c0ff0

def z1073 : W := mkw 0x002fef4001ffb000 0x002dfbc001fff000

def z1074 : W := mkw 0x004ff7bff6000000 0x008efffdfe000000

def z1075 : W := mkw 0x94053a1a44d2264a 0x9ffffa3fc7d23e4f

def z1076 : W := mkw 0xc02fef7701ffbd60 0xe1bffff801fffff0

def z1077 : W := mkw 0x00206f400047b000 0x0183ffc00003f000

def z1078 : W := mkw 0x006fef6521ffb000 0x01afffc001fff000

def z1079 : W := mkw 0x94053a1a44d2264a 0xfffd7a3a47fe3fff

def z1080 : W := mkw 0x002fef4000d7b000 0x01afffc001d3f000

def z1081 : W := mkw 0x002aef40016fb000 0x01a3ffc0003ff000

def z1082 : W := mkw 0x181a5c2c69634b8c 0x19ae7c3879e3ce0c

def z1083 : W := mkw 0x8c0522120c9064c6 0x9ff306067e33f1cf

def z1084 : W := mkw 0x002fe74000059000 0x018fffc00001c000

def z1085 : W := mkw 0x004ff7bff6000000 0x014ffdffb8000000

def z1086 : W := mkw 0xc00fe73701b80d60 0xe17ff83f81fc0ff0

def z1087 : W := mkw 0x2a0000c09a04d095 0xffff87ffffffffff

def z1088 : W := mkw 0x00407788f6000000 0x01c17fc27e000000

def z1089 : W := mkw 0x3e207fc8de47f29f 0x1e807fc07e03f00f

def z1090 : W := mkw 0x002fef4001ffb000 0x01ad7fc001d3f000

def z1091 : W := mkw 0x004fe7a5b2000000 0x000efdc5b8000000

def z1092 : W := mkw 0x004fe7b7b2000000 0x01cfffffb8000000

def z1093 : W := mkw 0xc04ff7bff6980460 0x01cffffffe000000

def z1094 : W := mkw 0xc00fc43701b90d60 0xe17f843f81fdcff0

def z1095 : W := mkw 0x80052a5200d6b440 0xe1ffffff81fffff0

def z1096 : W := mkw 0x002a6f4001ffb000 0x01ae7fc001fff000

def z1097 : W := mkw 0x00407788f6000000 0xe1f3ffc7fe3c01f0

def z1098 : W := mkw 0x002fef0001fb2000 0x01afffc001e3c000

def z1099 : W := mkw 0x185010adfa004b8c 0x1850003df8000f8c

def z1100 : W := mkw 0x002acd40016f9000 0x01afffc001fff000

def z1101 : W := mkw 0x004ff7bff6000000 0x81fffffffe100040

def z1102 : W := mkw 0x002fef7701ffb000 0xe1ffffff81fff1f0

def z1103 : W := mkw 0xc04ff7bff6980460 0xe1fffffffe3c01f0

def z1104 : W := mkw 0x004ff7bff6000000 0x01effffffe3c0000

def z1105 : W := mkw 0x000a4c0001630000 0x01afffc001e3c000

def z1106 : W := mkw 0xe605a2d3969cb473 0xe60183c3861c3073

def z1107 : W := mkw 0x00407788f6000000 0x00c07fc7fe000000

def z1108 : W := mkw 0x1810182c68424b8c 0x19fe7c3c79e3cf8c

def z1109 : W := mkw 0x2a401088fe004095 0xfe500007fe0001ff

def z1110 : W := mkw 0x004ff7bff7200900 0xe1fffffffffc0ff0

def z1111 : W := mkw 0x9405ba1a44da264a 0x9ffdfa3a47de3e4f

def z1112 : W := mkw 0x9005181a40d20648 0x9ffd7a3a47d23e4f

def z1113 : W := mkw 0x2a0008400967d095 0xfe30000001fff1ff

def z1114 : W := mkw 0x0000770860000000 0x00807fc078000000

def z1115 : W := mkw 0x400f802501b80920 0x617f803d81fc0fb0

def z1116 : W := mkw 0x3a101088fa00429d 0xfe500007fe0001ff

def z1117 : W := mkw 0xc00fb2bfd7b80d60 0xe1fffffffffc0ff0

def z1118 : W := mkw 0x0025ef400047b000 0x0081ffc00003f000

def z1119 : W := mkw 0x004a77acf7200900 0x01fe7ffc7fe00f80

def z1120 : W := mkw 0x080a4c2409634984 0x19fe7c3c79e3cf8c

def z1121 : W := mkw 0x10053a1a44420208 0x9ffd7a3a47d23e4f

def z1122 : W := mkw 0x0045779af6000000 0x008c7ff87e000000

def z1123 : W := mkw 0x000fe74001bc9000 0x01afffc001fff000

def z1124 : W := mkw 0x000f76bef6000000 0x01cffffffe000000

def z1125 : W := mkw 0x004077bff6000000 0x01c3fffffe000000

def z1126 : W := mkw 0x402fe777012d9920 0x61cfffff802dc1b0

def z1127 : W := mkw 0xc00f803701b80d60 0xe07c003f81fc0ff0

def z1128 : W := mkw 0x002a4c4001ffb000 0x01afffc001fff000

def z1129 : W := mkw 0x004ff788f6000000 0x008c7fc07e000000

def z1130 : W := mkw 0x000fef0000430000 0x018fffc00003c000

def z1131 : W := mkw 0x00002a400046b000 0x01a3ffc0003ff000

def z1132 : W := mkw 0x181a5c2c69634b8c 0x9ffe7c3e7fe3cfcf

def z1133 : W := mkw 0x2a00109ade004095 0xfe50003ffe0001ff

def z1134 : W := mkw 0x004ad5adf2000000 0x0082fdc5f8000000

def z1135 : W := mkw 0x000ad52c60000000 0x01cefdfc78000000

def z1136 : W := mkw 0x004af7adf6000000 0x01c3ffc7fe000000

def z1137 : W := mkw 0x181a5c2c69634b8c 0x18dc7c3c79c3cf8c

def z1138 : W := mkw 0xc02fef5201ffbd60 0xe1fffffa01fffff0

def z1139 : W := mkw 0xc01fc43721b90d60 0xe17f803f81fc0ff0

def z1140 : W := mkw 0x00206f400047b000 0x00007dc00001c000

def z1141 : W := mkw 0x000fe78092000000 0x018fffc5b8000000

def z1142 : W := mkw 0x94053a1a44d2264a 0x9e7c783a47d23e4f

def z1143 : W := mkw 0x00005488f2000000 0x01c3ffc7fe000000

def z1144 : W := mkw 0xbe4010bffe0046df 0xfe50003ffe000fff

def z1145 : W := mkw 0x002fe740012d9000 0x01afffc0003ff000

def z1146 : W := mkw 0x00256f4000d7b000 0x008c7fc001c3f000

def z1147 : W := mkw 0xc04077bff6000d60 0xe0d07ffffe000ff0

def z1148 : W := mkw 0x002fef4001ffb000 0x00ac7fc001fff000

def z1149 : W := mkw 0xc00f803701b80d60 0xff7f803f81fe3fff

def z1150 : W := mkw 0xbe00084008d6f6df 0x9e30000001d3fe4f

def z1151 : W := mkw 0x0040779bf6000000 0x00807fc3fe000000

def z1152 : W := mkw 0x2a2f884009fff095 0xff7f800781fff1ff

def z1153 : W := mkw 0x002fef4001ffb000 0x01fffff801fffe00

def z1154 : W := mkw 0x000fe72420000000 0x018fffc438000000

def z1155 : W := mkw 0x004ff7bff6000000 0x018ffff87e000000

def z1156 : W := mkw 0x2a2008400847f095 0x1e0000000003f00f

def z1157 : W := mkw 0x002fef4000dfb000 0x018fffc0001ff000

def z1158 : W := mkw 0x3a1a10acfb204b9d 0xff7f803ffffc0fff

def z1159 : W := mkw 0xc005801301b80d60 0xe17d803b81fc0ff0

def z1160 : W := mkw 0x942fef5201ffb64a 0x9ffffffa01fffe4f

def z1161 : W := mkw 0x181a5c2c69634b8c 0x19fffc3c79ffcf8c

def z1162 : W := mkw 0x181a5c2c69634b8c 0xf9fe7c3c79ffcffc

def z1163 : W := mkw 0x004ff7bff6000000 0xe1dffffffe0001f0

def z1164 : W := mkw 0x002fef40016f9000 0x01afffc001efc000

def z1165 : W := mkw 0x9400181a44d2264a 0x9ffc783a47d23e4f

def z1166 : W := mkw 0x402fef6501ffb920 0xe1ffffc781fff1f0

def z1167 : W := mkw 0x004ff7bff6000000 0x61cffffffe2c01b0

def z1168 : W := mkw 0x2a5ac5e5bb25d995 0x600285c5b82dc1b0

def z1169 : W := mkw 0x3a307fc8fa47f29d 0x1e807fc07e03f00f

def z1170 : W := mkw 0x18300840096fdb8c 0x1830000001efcf8c

def z1171 : W := mkw 0x1810182c69634b8c 0x19fc783c79e3cf8c

def z1172 : W := mkw 0x002fef4001ffb000 0x018fffc001c3f000

def z1173 : W := mkw 0x00206f400167b000 0x00a07fc001e3f000

def z1174 : W := mkw 0x00206f400047b000 0x9ff17fc24613f04f

def z1175 : W := mkw 0xc40f803705b80d62 0xe77f803f87fc0ff3

def z1176 : W := mkw 0x9400180840d2264a 0x9ffd7a3a47d23e4f

def z1177 : W := mkw 0xc00a803701b80d60 0xe072803f81fc0ff0

def z1178 : W := mkw 0x004ad5adf2000000 0x000efdfdb8000000

def z1179 : W := mkw 0xd83f887709ffffec 0xf97f803f81fffffc

def z1180 : W := mkw 0x80256f5200d7b440 0x81fd7ffa01d3fe40

def z1181 : W := mkw 0x000fd4bff2000000 0x01cffffffe000000

def z1182 : W := mkw 0x181008400967db8c 0x1830000001ffff8c

def z1183 : W := mkw 0x944ff7bff600064a 0x01cffffffe000e00

def z1184 : W := mkw 0x3a1010acfa004b9d 0x7850003df8000fbc

def z1185 : W := mkw 0x0045b3bff6000000 0x01cdfbfffe000000

def z1186 : W := mkw 0x3a30084009fffb9d 0xfe30000001ffffff

def z1187 : W := mkw 0xc04ff7bff6000d60 0xe1fffffffe3c0ff0

def z1188 : W := mkw 0x802fef4001ffb440 0x81bfffc001fffe40

def z1189 : W := mkw 0xd405ba1b44da266a 0xfffffa3fc7fe3fff

def z1190 : W := mkw 0x9400105a4404964a 0x9ff387fa463ffe4f

def z1191 : W := mkw 0xa60522d29694b453 0x860103c206103043

def z1192 : W := mkw 0x0005224000049000 0x01afffc0003ff000

def z1193 : W := mkw 0x004ff7bff6000000 0x008dfffbfe000000

def z1194 : W := mkw 0xd4053a1b44d2266a 0xfffd7a3bc7d23e7f

def z1195 : W := mkw 0x002fef4001ffb000 0x000fffc001fdf000

def z1196 : W := mkw 0xc025ef5300dfb460 0xe081ffc3801ff070

def z1197 : W := mkw 0x044ff7bff6002002 0x07cffffffe003003

def z1198 : W := mkw 0x3e001088de00429f 0xfe500007fe0001ff

def z1199 : W := mkw 0x3a0008400846d29d 0xfe30000001ffffff

def z1200 : W := mkw 0x9405bb1a44d2264a 0x9ffdfbfa47d23e4f

def z1201 : W := mkw 0x004a54bff6000000 0x01cffffffe000000

def z1202 : W := mkw 0x842fef4001ffb442 0x87afffc001fff043

def z1203 : W := mkw 0x400f803701280920 0x617f803f81ec0fb0

def z1204 : W := mkw 0x181a5c2c6843428c 0x19fe7c3c79c3ce0c

def z1205 : W := mkw 0x004ff7bff7280000 0x01cffffffe2c0000

def z1206 : W := mkw 0x802fef7701ffb440 0x81ffffff81fffe40

def z1207 : W := mkw 0x402acd65016f9920 0x61fefdfd81efcfb0

def z1208 : W := mkw 0x00206f4001ffb000 0x01a3ffc001fff000

def z1209 : W := mkw 0xc005003700900d60 0xe17f803f81fc0ff0

def z1210 : W := mkw 0x180a182c49624b8c 0x19fe7c3c79e3cf8c

def z1211 : W := mkw 0x18501088fe00428c 0x180000007e00000c

def z1212 : W := mkw 0x002fe74001bd9000 0x01afffc001fdc000

def z1213 : W := mkw 0x2a20084009fff095 0x1e20000001fff00f

def z1214 : W := mkw 0x000faa4001feb000 0x01afffc001fff000

def z1215 : W := mkw 0x2a20084009fff095 0x6020000001fff1b0

def z1216 : W := mkw 0x181a5c2c69634b8c 0x000c7c3839c1ce00

def z1217 : W := mkw 0xc02fef7701ffbd60 0xe1afffc781fff1f0

def z1218 : W := mkw 0x181a5c2c69634b8c 0x19fffffc79e3cf8c

def z1219 : W := mkw 0x320018c8d2469219 0xfffdfbfbc7de3e7f

def z1220 : W := mkw 0x004ff7bff6000000 0x01ce7ffc7e000000

def z1221 : W := mkw 0x181a5c2c69634b8c 0xf9fe7c3ff9e3cffc

def z1222 : W := mkw 0x181a5c2c69634b8c 0x19fffc3ff9e3cf8c

def z1223 : W := mkw 0xc04ff7bff7b80d60 0xe1cffffffe3c01f0

def z1224 : W := mkw 0xc045f79bf6980460 0xe081ffc3fe1c0070

def z1225 : W := mkw 0x004ff7bff7200000 0x01efffffffe00000

def z1226 : W := mkw 0x3a1008400967db9d 0x1e30000001e3ff8f

def z1227 : W := mkw 0x3a1008400847d29d 0xfe300000003ff1ff

def z1228 : W := mkw 0x00206f400047b000 0x0082ffc0002ff000

def z1229 : W := mkw 0x18105c2c68434b8c 0x19fc7c3c79c3cf8c

def z1230 : W := mkw 0xc04ff7bff6900d60 0xe1ffffffffd00ff0

def z1231 : W := mkw 0x2a052a809ad26095 0xfffd7a07ffd231ff

def z1232 : W := mkw 0xc00f803701b80d60 0x614f803f81ec0fb0

def z1233 : W := mkw 0x081a542c69214984 0x01fe7c3c79e1cf80

def z1234 : W := mkw 0x004ff7bff6000000 0x01effffffe23c000

def z1235 : W := mkw 0xc00fa23701b82d60 0xe17f823f81fc3ff0

def z1236 : W := mkw 0x00206f40016fb000 0x00807fc0002ff000

def z1237 : W := mkw 0x042fef4005ffb002 0x07afffc007fff003

def z1238 : W := mkw 0x002fef5205ffb000 0x01afffc207fff000

def z1239 : W := mkw 0x004fe780b2000000 0x018fffc038000000

def z1240 : W := mkw 0xc00f803701b80d60 0x612f803d81fc0fb0

def z1241 : W := mkw 0x000ff70860000000 0x018fffc078000000

def z1242 : W := mkw 0x004ff7bff6000000 0x01cd7ffa7e000000

def z1243 : W := mkw 0x1000180840420208 0x1ffc7a3847c23e0f

def z1244 : W := mkw 0x0045f788f6000000 0x0081ffc07e000000

def z1245 : W := mkw 0x944ff7bff600064a 0x9ffffffffe123e4f

def z1246 : W := mkw 0xc02fef7701ffbd60 0x81fffffa01fffe40

def z1247 : W := mkw 0xbe10084009f7ffdf 0xfe30000001ffffff

def z1248 : W := mkw 0x94053a1a44d2264a 0x9ffffa3a47fe3e4f

def z1249 : W := mkw 0x002fef7701ffb000 0x01affff801fff000

def z1250 : W := mkw 0x180a5c2c6842428c 0x19fe7c3c79e3cf8c

def z1251 : W := mkw 0x00005488f2000000 0x00807fc07e000000

def z1252 : W := mkw 0x8445779af6902442 0x86817fc27e103043

def z1253 : W := mkw 0x004ff73f64000000 0x01cffffc78000000

def z1254 : W := mkw 0x0025ef4001ffb000 0x00a1ffc001fff000

def z1255 : W := mkw 0x000fef4000d6b000 0x01afffc001fff000

def z1256 : W := mkw 0x004f77bef6000000 0x01cf7ffe7e000000

def z1257 : W := mkw 0x000fe74000049000 0x018fffc0002dc000

def z1258 : W := mkw 0x842fef5205ffb442 0x9fffffc247fff04f

def z1259 : W := mkw 0xc42fef7705ffbd62 0xe7ffffff87fffff3

def z1260 : W := mkw 0x000fef0001fb0000 0x01afffc001ffc000

def z1261 : W := mkw 0xc00a002401b80d60 0xe17f803f81fc0ff0

def z1262 : W := mkw 0xc005801300980460 0xe17f803f81fc0ff0

def z1263 : W := mkw 0x0830084009fff984 0x0020000001fff180

def z1264 : W := mkw 0x004ff7bff6000000 0x00cc7ffffe000000

def z1265 : W := mkw 0xc04ff7bff6000d60 0x01cffffffe000e00

def z1266 : W := mkw 0x6a2ac5e59b2dd9b5 0x600285c5b82dc1b0

def z1267 : W := mkw 0xd85f90bfffb84fec 0xf97f803ffffc0ffc

def z1268 : W := mkw 0x0045f79bf6000000 0x01cdfffbfe000000

def z1269 : W := mkw 0xc0206f4001ffbd60 0xe0b07fc001fffff0

def z1270 : W := mkw 0x002fef400047b000 0x01afffc0003ff000

def z1271 : W := mkw 0x002fef4001ffb000 0x9fbfffc001fff04f

def z1272 : W := mkw 0x3a1008400847d29d 0x1e0000000003f00f

def z1273 : W := mkw 0x14407788f600020a 0x1e807fc07e00000f

def z1274 : W := mkw 0x1c1a5c2c69636b8e 0x1ffe7c3c79e3ff8f

def z1275 : W := mkw 0x00256f400047b000 0x018d7fc00003f000

def z1276 : W := mkw 0x004ff7bff6000000 0xe1cffffffe1c0070

def z1277 : W := mkw 0xc02fef7701ffbd60 0x008c7ff801c3fe00

def z1278 : W := mkw 0x181010acfa004b8c 0x1850003ffe000f8c

def z1279 : W := mkw 0xc00a003701200d60 0xe17f803f81fc0ff0

def z1280 : W := mkw 0x00004c4000479000 0x00807fc00003f000

def z1281 : W := mkw 0x0045779af6000000 0x01cffffffe000000

def z1282 : W := mkw 0x180018084842428c 0x19fc7c3879c3ce0c

def z1283 : W := mkw 0x10053a0840d22208 0x9ffd7a3a47d23e4f

def z1284 : W := mkw 0x1810180849634b8c 0x19fe7c3c79e3cf8c

def z1285 : W := mkw 0x004ff788f6000000 0x01cfffc7fe000000

def z1286 : W := mkw 0x002fef400167b000 0x01afffc001e3f000

def z1287 : W := mkw 0x14003a084442220a 0xfff3fa07c63e31ff

def z1288 : W := mkw 0xc02fef6401ffbd60 0xe1fffffc01fffff0

def z1289 : W := mkw 0x006ff7bff7290000 0x01cffffffe000000

def z1290 : W := mkw 0x581adc2d696b4bac 0x19fe7c3c79e3cf8c

def z1291 : W := mkw 0x181adc2c696b4b8c 0x19fefc3c79efcf8c

def z1292 : W := mkw 0x802fef5201ffb440 0x81afffc201fff040

def z1293 : W := mkw 0x3e407fc8fe46f29f 0x1e807fc07e03f00f

def z1294 : W := mkw 0x00256f4000d7b000 0x01afffc001fff000

def z1295 : W := mkw 0x084010bffe004084 0x1850003ffe00018c

def z1296 : W := mkw 0x181a5c2c69634b8c 0x19ff7e3c79f3ff8c

def z1297 : W := mkw 0x004077adf6000000 0x00807fc5fe000000

def z1298 : W := mkw 0xd830084009ffffec 0xf830000001fffffc

def z1299 : W := mkw 0xea2f887709fffdf5 0xff7f803f81ffffff

def z1300 : W := mkw 0x005ff7bff7210900 0x01cffffffe000000

def z1301 : W := mkw 0xc04fa33705b80d60 0xe17f803f81fc0ff0

def z1302 : W := mkw 0xc00f803701b80d60 0xe1ff823fc7fc0ff0

def z1303 : W := mkw 0x00256f4001ffb000 0x01ad7fc001fff000

def z1304 : W := mkw 0x183008400847f28c 0x180000000003f00c

def z1305 : W := mkw 0x9400088092d2264a 0x9ff387c7ffd23e4f

def z1306 : W := mkw 0x400a802501280920 0x600e803d81ec0fb0

def z1307 : W := mkw 0x002fef4001ffb000 0x008effc001eff000

def z1308 : W := mkw 0x181a5c2c69634b8c 0x19fc7c3879c3ce0c

def z1309 : W := mkw 0x94053a1a44d2264a 0x1fcd7a3a47c23e0f

def z1310 : W := mkw 0x844ff7bff6902442 0x01cffffffe000000

def z1311 : W := mkw 0x004af788f6000000 0x0082ffc07e000000

def z1312 : W := mkw 0xc00fc43721b80d60 0xe17f843fb9fc0ff0

def z1313 : W := mkw 0x004fe7b7b6000000 0x018fffc7be000000

def z1314 : W := mkw 0x004ff79bf6000000 0x018fffc3fe000000

def z1315 : W := mkw 0xc04ff7bff7280d60 0xe1dffffffe2c0ff0

def z1316 : W := mkw 0x18105c086843428c 0x19fe7c3c79e3cf8c

def z1317 : W := mkw 0xc005001201b80d60 0xe17f803f81fc0ff0

def z1318 : W := mkw 0xc02fcd7701ff9d60 0xe1fffdff81ffcff0

def z1319 : W := mkw 0xc00f803701b80d60 0xe1ff87ff81fc0ff0

def z1320 : W := mkw 0xfa1f90bffbb84ffd 0xff7f803ffffc0fff

def z1321 : W := mkw 0x0045f79bf6000000 0x00807fc07e000000

def z1322 : W := mkw 0x94053a1a44d2264a 0x9fff7a3e47f23fcf

def z1323 : W := mkw 0x002fef4001ffb000 0x000c7dc001c1c000

def z1324 : W := mkw 0xc02fef5301ffb460 0x01afffc001fff000

def z1325 : W := mkw 0xc00fef3701fb0d60 0xe1ffffff81ffcff0

def z1326 : W := mkw 0x004ff7bff7b80000 0xe1fffffffffc01f0

def z1327 : W := mkw 0x94053a1a44d2264a 0x9fff7e3a47f3fe4f

def z1328 : W := mkw 0x002fef4001ffb000 0x01efffc479fff000

def z1329 : W := mkw 0xd44ff7bff6000f6a 0xffdffffffe000fff

def z1330 : W := mkw 0x002acd40016f9000 0x000efdc001edc000

def z1331 : W := mkw 0x802fef5201ffb440 0x9ffffffa47fffe4f

def z1332 : W := mkw 0x000ff7acf2000000 0x01cffffffe000000

def z1333 : W := mkw 0x004ff7bff6000900 0x01dffffffe000f80

def z1334 : W := mkw 0x00206f400047b000 0x01a27fc00023f000

def z1335 : W := mkw 0x103fef4001ffbb08 0x01afffc001fffe00

def z1336 : W := mkw 0x000a448092000000 0x01cfffc7fe000000

def z1337 : W := mkw 0xc02fef5301ffbd60 0xe1bfffc381fffff0

def z1338 : W := mkw 0x002fef40016fb000 0x018fffc0002ff000

def z1339 : W := mkw 0xc00fe77701bc9d60 0xe1ffffff81fffff0

def z1340 : W := mkw 0x2a1a44e4bb25d995 0x000205c43821c180

def z1341 : W := mkw 0x000a54acf2000000 0x01cefdfdf8000000

def z1342 : W := mkw 0x00252a4001ffb000 0x01afffc001fff000

def z1343 : W := mkw 0x002fef4001ffb000 0x61afffc581fff1b0

def z1344 : W := mkw 0xc00f803701b80d60 0xe03e803d81fc0ff0

def z1345 : W := mkw 0xc04ff7bff7b80d60 0xe1dfffffffc00ff0

def z1346 : W := mkw 0x9c5010bffe004fce 0x9e50003ffe000fcf

def z1347 : W := mkw 0xd85010bffe004fec 0xf850003ffe000ffc

def z1348 : W := mkw 0x2a0010acfa004095 0xfe50003ffe0001ff

def z1349 : W := mkw 0xc00fd4bff3b80d60 0xe1fffffffffc0ff0

def z1350 : W := mkw 0xc04ff7bff7b80d60 0xe17ffdffb9fc0ff0

def z1351 : W := mkw 0x0045f7bff6000000 0x00c1fffffe000000

def z1352 : W := mkw 0x14003a084442220a 0x9ffd7a3a47d23e4f

def z1353 : W := mkw 0x581adc2d696b4bac 0xf9fffc3ff9ffcffc

def z1354 : W := mkw 0x181a5c2c69634b8c 0x19ce7c3c79c3ce0c

def z1355 : W := mkw 0x3a001088da00429d 0xfe50003ffe000fff

def z1356 : W := mkw 0x004a77acf6000000 0x008c7ff87e000000

def z1357 : W := mkw 0x002fef4001ffb000 0x19ffffc041fff00c

def z1358 : W := mkw 0x002fef4001ffb000 0x002efdc001fff000

def z1359 : W := mkw 0x002fef5301ffb000 0x01afffc381fff000

def z1360 : W := mkw 0x002fe740012d9000 0x000efdc0002dc000

def z1361 : W := mkw 0x000fef0001f32000 0x01afffc001f3f000

def z1362 : W := mkw 0xc00a003701b80d60 0xe17e003f81fc0ff0

def z1363 : W := mkw 0x002fef4001ffb000 0xe1bfffc001fff1f0

def z1364 : W := mkw 0x181adc2d69634b8c 0x19fefc3df9e3cf8c

def z1365 : W := mkw 0x000fe70001210000 0x018fffc00021c000

def z1366 : W := mkw 0x14053a0844d2220a 0x1ffd7a3847d23e0f

def z1367 : W := mkw 0x0025ab4001ffb000 0x01adfbc001fff000

def z1368 : W := mkw 0xc02fef4001ffbd60 0x01afffc001fffe00

def z1369 : W := mkw 0x0020ef40004fb000 0x0080ffc0000ff000

def z1370 : W := mkw 0x004ff7bff6000000 0x1fcffffffe02300f

def z1371 : W := mkw 0x942fef5205ffb64a 0x9fbfffc207fffe4f

def z1372 : W := mkw 0xc02fef7701ffbd60 0x01efffff81fffe00

def z1373 : W := mkw 0x3a1a5c2c69634b9d 0xfffe7c3c79e3cfff

def z1374 : W := mkw 0x000f803701200900 0xe17f803f81fc0ff0

def z1375 : W := mkw 0xea4f90bfffb84df5 0xff7f803ffffc0fff

def z1376 : W := mkw 0x3a1a08640967db9d 0xff7f803f81ffffff

def z1377 : W := mkw 0x3a105cc8fa47d29d 0x18807dc07803c00c

def z1378 : W := mkw 0x004fe7a5b2000000 0x01cfffc7fe000000

def z1379 : W := mkw 0x0040779af6000000 0x00c07ffa7e000000

def z1380 : W := mkw 0xc04ff7bff7b80d60 0x008c7ff87fc00e00

def z1381 : W := mkw 0x181a5c2c69634b8c 0xfffffe3fffffffff

def z1382 : W := mkw 0x181a5c086963428c 0x19fe7c3879e3ce0c

def z1383 : W := mkw 0x222fef4001ffb011 0xe7afffc001fff073

def z1384 : W := mkw 0xc40fa23705b82d62 0xffff823fc7fe3fff

def z1385 : W := mkw 0x002fe74001bdb000 0x018fffc0003df000

def z1386 : W := mkw 0xc02fef6501ffbd60 0xe1bfffc581fffff0

def z1387 : W := mkw 0x004af7adf6000000 0x01cefffdfe000000

def z1388 : W := mkw 0x100a5c2c61630208 0x19fe7c3c79e3ce0c

def z1389 : W := mkw 0x9425bb1a44da264a 0x9ffd7a3a47d23e4f

def z1390 : W := mkw 0x004ff7bff6000000 0x19fffffffe02000c

def z1391 : W := mkw 0xc00ff73f61b80d60 0xe1fffffff9fc0ff0

def z1392 : W := mkw 0xc00f803701b80d60 0xff7f803fc7fc0fff

def z1393 : W := mkw 0x004ff7bff6000000 0x01cefdfdf8000000

def z1394 : W := mkw 0x224ff7bff6000011 0xe7cffffffe000073

def z1395 : W := mkw 0x185add2d69634b8c 0x19fe7c3c79e3cf8c

def z1396 : W := mkw 0x8465a3d3969cb442 0x860183c3861c3043

def z1397 : W := mkw 0x00206f400047b000 0xe1f3ffc7803ff1f0

def z1398 : W := mkw 0x000ff72c61b80900 0x01fffffc79fc0f80

def z1399 : W := mkw 0xbe20084009fff6df 0xfe30000001ffffff

def z1400 : W := mkw 0x180a5c084963428c 0x19fe7c3c79e3cf8c

def z1401 : W := mkw 0xd405ba1b44da266a 0x9ffd7a3a47d23e4f

def z1402 : W := mkw 0x002aef40016fb000 0x0002fdc0002dc000

def z1403 : W := mkw 0x002fef4001ffb000 0x018fffc001edc000

def z1404 : W := mkw 0xc04ff7bff7b80d60 0x01effffffffc0e00

def z1405 : W := mkw 0xfa1010bffa004ffd 0xfe50003ffe000fff

def z1406 : W := mkw 0x002fef4001ffb000 0xe1afffc381fff070

def z1407 : W := mkw 0x104ff7bff6000208 0x19dffffffe000e0c

def z1408 : W := mkw 0x18105c0869634b8c 0x19fc7c3879e3cf8c

def z1409 : W := mkw 0x0025ef4000dfb000 0x01a3ffc0003ff000

def z1410 : W := mkw 0x1830084009fff28c 0x1820000001fff00c

def z1411 : W := mkw 0x181add2c69634b8c 0x19fefdfc79e3cf8c

def z1412 : W := mkw 0x00457788f6000000 0x018d7fc07e000000

def z1413 : W := mkw 0x002fef4001ffb000 0x01ae7fc001e3f000

def z1414 : W := mkw 0xc005803701b80d60 0xe071803f81fc0ff0

def z1415 : W := mkw 0x3e0008400846f29f 0xfe300000003ff1ff

def z1416 : W := mkw 0xc04fe7b7b3b80d60 0xe1ffffffb9fc0ff0

def z1417 : W := mkw 0x00004c4000479000 0x01a3ffc0003ff000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z1,z2,z3,z4,z6]),(1,[z8,z1,z2,z3,z4,z9]),(0,[z10,z0,z1,z2,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z4,z6])],[(0,[z12,z1,z2,z3,z4,z6,z13]),(0,[z14,z8,z1,z2,z3,z4,z6]),(0,[z0,z15,z2,z16,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z17,z6]),(0,[z0,z18,z2,z3,z19,z4,z6])],[(0,[z20,z1,z2,z3,z4,z6,z13]),(0,[z21,z0,z2,z22,z3,z4,z6]),(0,[z23,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z24,z25,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z26]),(0,[z27,z0,z1,z2,z3,z28,z4])],[(0,[z0,z1,z29,z2,z3,z4,z6]),(0,[z0,z1,z30,z3,z31,z4,z6]),(0,[z0,z1,z32,z3,z4,z33,z6])],[(0,[z0,z1,z34,z2,z3,z4,z6]),(0,[z8,z1,z35,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z36,z6]),(1,[z37,z1,z2,z3,z4,z6])],[(0,[z8,z1,z38,z2,z3,z4,z6]),(0,[z0,z1,z39,z2,z3,z4,z6]),(0,[z40,z0,z1,z2,z3,z4,z6]),(0,[z0,z41,z2,z3,z4,z6,z42])],[(0,[z43,z44,z0,z2,z3,z4,z6]),(1,[z45,z0,z2,z3,z4,z6]),(0,[z12,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z46,z3,z4,z6]),(1,[z0,z47,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z48]),(0,[z0,z1,z2,z3,z49,z4,z6]),(0,[z1,z2,z3,z19,z49,z4,z6])],[(0,[z0,z18,z38,z2,z3,z4,z6]),(0,[z8,z1,z32,z2,z3,z4,z6]),(0,[z0,z1,z50,z2,z3,z4,z6]),(0,[z0,z1,z51,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z52,z6]),(0,[z1,z2,z3,z4,z6,z53,z13])],[(0,[z54,z1,z2,z3,z4,z6,z13]),(0,[z8,z1,z2,z3,z4,z6,z55]),(1,[z0,z56,z2,z3,z4,z6]),(0,[z57,z0,z1,z2,z3,z4,z6]),(0,[z58,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z59,z4,z6]),(1,[z60,z1,z2,z3,z61,z6]),(0,[z62,z0,z1,z2,z3,z4,z6]),(0,[z63,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z64,z32,z3,z4,z6]),(0,[z0,z1,z65,z2,z3,z66,z6]),(0,[z67,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z68,z4,z6]),(0,[z0,z1,z2,z3,z69,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z70]),(0,[z0,z2,z3,z71,z4,z6,z42]),(0,[z72,z0,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z6,z55]),(1,[z73,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z74,z4,z6])],[(0,[z75,z76,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z77,z6]),(0,[z0,z1,z2,z3,z4,z78,z6]),(0,[z0,z79,z1,z2,z3,z4,z6]),(1,[z0,z54,z2,z22,z4,z6]),(0,[z0,z1,z3,z4,z80,z6,z55])],[(0,[z1,z25,z2,z3,z4,z6,z13]),(0,[z81,z0,z1,z2,z3,z4,z6]),(1,[z8,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z82,z4,z6]),(0,[z0,z54,z2,z3,z4,z83,z6]),(1,[z0,z1,z84,z3,z4,z6]),(0,[z0,z1,z85,z2,z3,z4,z6])],[(0,[z86,z0,z1,z2,z3,z4,z6]),(0,[z87,z76,z1,z2,z3,z4,z6]),(0,[z88,z0,z1,z2,z3,z4,z6]),(0,[z0,z89,z1,z16,z3,z4,z6]),(0,[z0,z1,z2,z3,z90,z4,z6]),(0,[z21,z0,z1,z2,z3,z83,z6]),(0,[z91,z0,z1,z2,z3,z4,z6])],[(0,[z8,z1,z2,z92,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z13,z42]),(0,[z0,z1,z93,z2,z3,z4,z6]),(0,[z94,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z95])]],
   [[(0,[z96,z0,z76,z2,z3,z4,z6]),(0,[z87,z1,z2,z97,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z98]),(0,[z0,z1,z2,z3,z99,z4,z6])],[(0,[z0,z18,z2,z92,z3,z4,z6]),(0,[z43,z0,z100,z2,z3,z4,z6]),(0,[z101,z0,z1,z2,z3,z66,z6]),(0,[z0,z1,z2,z3,z102,z4,z6]),(0,[z0,z103,z1,z2,z3,z4,z6])],[(1,[z44,z38,z2,z3,z4,z6]),(0,[z104,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z105]),(0,[z0,z15,z2,z3,z4,z83,z6]),(0,[z1,z2,z3,z106,z71,z4,z6]),(0,[z0,z1,z2,z3,z4,z107,z6])],[(0,[z44,z0,z1,z2,z3,z4,z108]),(0,[z0,z1,z109,z2,z3,z4,z6]),(1,[z0,z1,z110,z2,z3,z6]),(0,[z111,z0,z1,z2,z3,z4,z6])],[(0,[z0,z2,z112,z97,z3,z4,z6]),(0,[z113,z0,z1,z2,z3,z4,z6]),(0,[z114,z1,z2,z3,z4,z6,z13]),(0,[z0,z115,z1,z2,z3,z4,z6]),(1,[z116,z1,z2,z3,z4,z6]),(0,[z12,z0,z1,z2,z3,z4,z42]),(0,[z0,z2,z3,z4,z117,z66,z6])],[(0,[z0,z0,z1,z2,z3,z4,z6]),(1,[z0,z2,z112,z3,z4,z6]),(0,[z118,z1,z2,z3,z4,z6,z13]),(2,[z2,z3,z4,z13,z42])],[(0,[z0,z2,z3,z119,z4,z6,z42]),(0,[z27,z0,z1,z2,z3,z4,z80])],[(0,[z96,z0,z2,z3,z4,z83,z6]),(0,[z120,z0,z1,z2,z3,z4,z6]),(1,[z121,z1,z122,z3,z4,z6]),(0,[z123,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z124,z6]),(0,[z8,z1,z2,z125,z3,z4,z6]),(0,[z126,z0,z1,z2,z3,z4,z6]),(1,[z12,z0,z2,z3,z4,z42]),(0,[z0,z2,z3,z4,z127,z6,z42]),(0,[z128,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z80,z6,z129]),(1,[z0,z1,z2,z3,z130,z4])]],
   [[(0,[z0,z18,z2,z16,z3,z4,z6]),(0,[z0,z1,z2,z131,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z80,z6]),(1,[z0,z1,z2,z3,z4,z132])],[(0,[z114,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z133,z6]),(0,[z0,z1,z2,z134,z3,z4,z6]),(0,[z0,z1,z135,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z136])],[(0,[z118,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z137,z3,z4,z6]),(1,[z0,z2,z3,z4,z13,z42]),(0,[z0,z64,z2,z3,z4,z6,z42]),(0,[z0,z138,z2,z3,z4,z80,z6]),(0,[z0,z139,z2,z3,z28,z4,z6])],[(0,[z44,z0,z15,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z140,z4,z6]),(0,[z0,z1,z24,z3,z4,z33,z6]),(0,[z0,z1,z141,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z130,z4,z66])],[(0,[z142,z60,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z80,z6,z13]),(0,[z8,z1,z2,z143,z3,z4,z6]),(0,[z0,z18,z64,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z144,z6]),(0,[z0,z1,z145,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z146,z4,z6])],[(0,[z0,z1,z147,z2,z3,z4,z6]),(0,[z60,z0,z1,z2,z3,z148,z6]),(0,[z149,z0,z1,z2,z3,z4,z6]),(0,[z150,z0,z1,z2,z3,z4,z6]),(0,[z151,z0,z1,z152,z3,z4,z6])],[(0,[z153,z0,z1,z2,z3,z4,z6]),(0,[z154,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z155]),(0,[z0,z1,z2,z3,z4,z6,z156])],[(0,[z157,z96,z0,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z83,z6,z13]),(0,[z8,z1,z2,z3,z28,z4,z6]),(0,[z0,z1,z2,z158,z3,z4,z6]),(0,[z0,z1,z2,z3,z159,z4,z6]),(0,[z0,z1,z25,z2,z160,z3,z4]),(0,[z0,z1,z2,z160,z3,z4,z6])]],
   [[(0,[z161,z0,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z6,z162]),(0,[z0,z1,z163,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z164,z4,z6]),(0,[z0,z1,z165,z2,z3,z4,z6]),(0,[z27,z58,z1,z2,z3,z4,z6]),(1,[z166,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z167,z4,z6]),(0,[z0,z1,z2,z160,z3,z4,z168]),(0,[z0,z1,z169,z2,z3,z4,z6])],[(0,[z170,z0,z1,z2,z3,z4,z6]),(0,[z171,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z172,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z173,z6]),(0,[z0,z1,z2,z3,z174,z4,z6]),(0,[z0,z18,z24,z2,z3,z4,z6]),(1,[z0,z1,z145,z2,z3,z6]),(0,[z151,z0,z1,z2,z160,z4,z6]),(0,[z0,z1,z2,z3,z175,z4,z6])],[(0,[z176,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z177,z4,z6]),(0,[z0,z18,z2,z97,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z33,z6]),(0,[z0,z1,z32,z2,z178,z4,z6]),(0,[z101,z0,z1,z84,z3,z4,z6]),(1,[z0,z1,z179,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z132])],[(0,[z96,z76,z1,z2,z3,z4,z6]),(0,[z0,z180,z1,z2,z3,z4,z6]),(0,[z21,z8,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z146,z4,z6,z42]),(0,[z0,z1,z2,z3,z181,z4,z6])],[(0,[z43,z0,z2,z22,z3,z4,z6]),(0,[z0,z1,z2,z160,z3,z19,z4])],[(0,[z0,z182,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z183,z6]),(0,[z0,z1,z2,z3,z184,z4,z6])],[(0,[z0,z1,z2,z185,z3,z4,z6]),(0,[z0,z1,z186,z2,z3,z4,z6]),(1,[z157,z0,z2,z71,z4,z6]),(0,[z21,z0,z2,z3,z4,z6,z42]),(0,[z0,z1,z187,z2,z3,z4,z6]),(0,[z0,z1,z2,z84,z3,z4,z6])]],
   [[(1,[z142,z1,z2,z188,z4,z6]),(0,[z1,z2,z16,z3,z4,z6,z13]),(0,[z0,z1,z41,z2,z3,z4,z6]),(0,[z0,z189,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z190,z6]),(0,[z0,z47,z1,z2,z3,z4,z6]),(1,[z0,z2,z3,z191,z4,z6])],[(0,[z0,z1,z2,z3,z4,z9,z6]),(0,[z1,z2,z3,z4,z66,z6,z13]),(0,[z0,z1,z2,z192,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z83,z6])],[(0,[z0,z1,z1,z2,z3,z4,z6]),(0,[z121,z0,z1,z2,z3,z4,z6]),(1,[z63,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z193,z4,z6]),(0,[z101,z194,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z160,z4,z168]),(1,[z195,z1,z2,z3,z4,z6])],[(0,[z114,z0,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z196,z4,z6]),(0,[z197,z0,z1,z2,z3,z4,z6]),(0,[z40,z0,z18,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z119,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z198]),(0,[z0,z1,z2,z3,z4,z199,z6]),(1,[z0,z200,z2,z3,z4,z6]),(0,[z0,z1,z2,z201,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z202,z6]),(0,[z0,z1,z2,z3,z4,z6,z203]),(1,[z204,z1,z2,z3,z4,z6]),(1,[z1,z2,z3,z4,z205,z6]),(1,[z1,z2,z3,z4,z6,z206])],[(0,[z0,z1,z2,z3,z4,z207,z6]),(0,[z0,z1,z208,z2,z3,z4,z6]),(0,[z101,z0,z1,z2,z3,z4,z132]),(0,[z0,z1,z2,z3,z4,z6,z209])],[(0,[z0,z1,z210,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z211,z6])],[(0,[z44,z0,z1,z2,z3,z4,z212]),(0,[z87,z1,z2,z3,z4,z61,z6]),(0,[z1,z2,z3,z4,z6,z13,z198]),(0,[z0,z1,z2,z3,z213,z4,z6]),(0,[z0,z1,z214,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z215,z4,z6]),(0,[z0,z1,z216,z2,z3,z4,z6]),(0,[z0,z1,z15,z2,z3,z4,z6]),(1,[z217,z1,z2,z3,z4,z6])],[(0,[z0,z1,z218,z2,z3,z4,z6]),(0,[z1,z2,z125,z3,z4,z6,z13]),(0,[z0,z1,z219,z2,z3,z4,z6]),(0,[z0,z1,z2,z125,z146,z4,z6])],[(0,[z1,z2,z178,z3,z4,z6,z13]),(0,[z0,z1,z2,z3,z4,z220,z6]),(0,[z0,z1,z3,z4,z221,z66,z6]),(0,[z0,z1,z2,z125,z3,z146,z6]),(1,[z11,z1,z2,z3,z4,z6])],[(0,[z222,z0,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z223,z6]),(0,[z0,z1,z224,z2,z3,z4,z6]),(0,[z27,z0,z47,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z53]),(1,[z0,z1,z2,z3,z225,z4]),(0,[z217,z1,z2,z3,z28,z4,z6])],[(0,[z0,z1,z226,z2,z3,z4,z6]),(0,[z1,z2,z3,z188,z4,z6,z13]),(0,[z0,z1,z2,z3,z4,z227,z6]),(0,[z228,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z229,z4,z6]),(0,[z101,z166,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z19,z191,z4,z6]),(0,[z0,z1,z2,z230,z3,z4,z6])],[(0,[z0,z1,z2,z231,z3,z4,z6]),(0,[z0,z1,z232,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z233,z6]),(0,[z151,z0,z1,z65,z2,z3,z4])],[(0,[z1,z122,z2,z92,z3,z4,z6]),(0,[z1,z2,z3,z148,z4,z6,z13]),(0,[z0,z1,z2,z3,z4,z9,z42]),(1,[z0,z100,z2,z3,z159,z6]),(1,[z0,z234,z2,z3,z4,z6]),(0,[z101,z0,z1,z179,z3,z4,z6])]],
   [[(0,[z0,z1,z235,z2,z3,z4,z6]),(0,[z0,z1,z2,z236,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z13,z237]),(0,[z0,z2,z3,z174,z4,z6,z42]),(0,[z0,z1,z64,z24,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z238,z6]),(0,[z0,z1,z2,z3,z4,z117,z6]),(0,[z0,z1,z2,z125,z3,z66,z6])],[(0,[z0,z1,z2,z239,z3,z4,z6]),(0,[z0,z1,z240,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z106,z4,z6])],[(0,[z0,z1,z2,z3,z241,z4,z6]),(0,[z0,z1,z2,z242,z3,z4,z6]),(0,[z0,z1,z2,z3,z148,z4,z6]),(0,[z0,z1,z243,z2,z3,z4,z6])],[(0,[z44,z0,z18,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z6,z13]),(0,[z0,z1,z2,z3,z4,z244,z6]),(0,[z0,z1,z2,z245,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z26]),(0,[z246,z0,z1,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z9,z6,z42]),(0,[z0,z247,z1,z2,z3,z4,z6]),(0,[z0,z1,z25,z2,z3,z4,z55])],[(0,[z44,z1,z122,z2,z3,z4,z6]),(0,[z0,z1,z248,z2,z3,z4,z6]),(0,[z0,z1,z122,z2,z3,z4,z6]),(0,[z1,z65,z2,z3,z4,z6,z13]),(0,[z12,z249,z1,z2,z3,z4,z6]),(0,[z101,z0,z1,z2,z4,z66,z6])],[(1,[z0,z1,z2,z3,z4,z212]),(0,[z0,z1,z2,z250,z3,z4,z6]),(0,[z114,z0,z1,z2,z92,z4,z6]),(0,[z0,z1,z2,z251,z3,z4,z6]),(0,[z151,z0,z1,z2,z3,z252,z6])],[(0,[z0,z1,z2,z253,z3,z4,z6]),(0,[z254,z0,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z61,z6]),(0,[z0,z1,z2,z3,z255,z4,z6])]],
   [[(0,[z256,z0,z1,z2,z3,z4,z6]),(0,[z257,z0,z1,z2,z3,z4,z6]),(0,[z118,z0,z18,z2,z3,z4,z6]),(0,[z0,z258,z1,z2,z3,z4,z6]),(0,[z157,z0,z2,z3,z159,z4,z6]),(0,[z0,z100,z2,z3,z159,z4,z6]),(0,[z0,z1,z259,z2,z3,z4,z6]),(0,[z0,z1,z32,z2,z119,z4,z6]),(0,[z0,z1,z2,z3,z31,z4,z6]),(1,[z0,z1,z25,z3,z4,z80]),(0,[z0,z103,z2,z3,z4,z168,z6])],[(0,[z0,z2,z3,z4,z61,z6,z42]),(0,[z0,z18,z2,z3,z4,z61,z6]),(0,[z1,z2,z160,z3,z4,z6,z13]),(0,[z0,z54,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z260,z6]),(0,[z0,z1,z261,z2,z3,z4,z6])],[(0,[z0,z76,z2,z3,z4,z6,z42]),(0,[z8,z1,z2,z3,z19,z4,z6]),(0,[z262,z0,z1,z2,z3,z4,z6]),(0,[z21,z0,z1,z2,z3,z159,z6]),(0,[z0,z1,z178,z3,z119,z4,z6])],[(0,[z0,z54,z1,z2,z71,z4,z6]),(1,[z1,z2,z3,z4,z263,z6]),(0,[z0,z18,z2,z3,z99,z4,z6]),(1,[z1,z2,z3,z264,z4,z6]),(0,[z0,z1,z64,z65,z2,z3,z6]),(0,[z0,z1,z2,z3,z265,z4,z6]),(0,[z0,z1,z25,z2,z3,z28,z4])],[(0,[z0,z1,z30,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z266,z6])],[(0,[z0,z1,z2,z3,z4,z127,z13]),(0,[z43,z8,z1,z2,z3,z4,z6]),(1,[z1,z2,z267,z3,z4,z6]),(1,[z0,z18,z2,z3,z4,z127]),(0,[z0,z1,z24,z3,z4,z6,z55])],[(0,[z1,z2,z97,z3,z4,z6,z13]),(0,[z0,z1,z268,z2,z3,z4,z6]),(0,[z73,z0,z1,z2,z3,z119,z4]),(1,[z0,z1,z2,z3,z252,z6]),(0,[z0,z1,z2,z3,z4,z6,z269])],[(0,[z142,z87,z1,z2,z3,z4,z6]),(0,[z270,z1,z2,z3,z4,z6,z13]),(0,[z0,z1,z271,z2,z3,z4,z6]),(0,[z0,z1,z145,z2,z3,z80,z6]),(0,[z0,z1,z65,z2,z3,z146,z6]),(0,[z0,z1,z272,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z212]),(1,[z1,z2,z3,z106,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z273]),(0,[z0,z1,z274,z2,z3,z4,z6]),(0,[z0,z1,z24,z65,z2,z3,z6])],[(0,[z0,z1,z275,z2,z3,z4,z6]),(0,[z8,z1,z25,z2,z3,z4,z6]),(1,[z0,z2,z3,z4,z6,z276]),(0,[z43,z0,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z4,z6,z277]),(0,[z0,z1,z2,z278,z3,z4,z6]),(0,[z0,z1,z279,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z280]),(0,[z0,z1,z2,z281,z3,z4,z6])],[(0,[z0,z1,z2,z3,z282,z4,z6]),(0,[z0,z1,z2,z3,z3,z4,z6]),(0,[z81,z1,z2,z3,z4,z6,z13]),(0,[z157,z0,z1,z2,z3,z4,z6]),(0,[z0,z100,z1,z2,z3,z4,z6]),(0,[z0,z18,z25,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z283,z4,z6]),(0,[z0,z1,z2,z3,z4,z284,z6]),(0,[z0,z2,z3,z4,z6,z42,z285]),(0,[z101,z0,z234,z2,z3,z4,z6]),(1,[z101,z0,z1,z2,z66,z6])],[(0,[z0,z1,z2,z286,z3,z4,z6]),(0,[z287,z0,z1,z2,z3,z4,z6]),(0,[z157,z0,z1,z2,z71,z4,z6]),(0,[z0,z1,z2,z3,z71,z4,z6]),(0,[z0,z1,z3,z119,z4,z6,z55])],[(0,[z18,z1,z2,z3,z4,z6,z13]),(0,[z0,z189,z18,z2,z3,z4,z6]),(0,[z0,z1,z2,z288,z3,z4,z6]),(1,[z57,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z129]),(0,[z101,z0,z1,z2,z3,z146,z6])],[(0,[z289,z0,z1,z2,z3,z4,z6]),(0,[z290,z0,z1,z2,z3,z4,z6]),(0,[z0,z18,z89,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z146,z4,z6]),(0,[z0,z1,z2,z3,z4,z66,z6]),(0,[z0,z1,z2,z3,z291,z4,z6])]],
   [[(0,[z0,z1,z292,z2,z3,z4,z6]),(0,[z121,z0,z18,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z293]),(0,[z0,z1,z2,z3,z4,z6,z294])],[(0,[z96,z0,z15,z2,z3,z4,z6]),(0,[z7,z8,z1,z2,z3,z4,z6]),(0,[z157,z0,z15,z2,z3,z4,z6]),(0,[z0,z100,z15,z2,z3,z4,z6])],[(0,[z121,z1,z122,z2,z3,z4,z6]),(0,[z75,z114,z1,z2,z3,z4,z6]),(0,[z60,z0,z18,z2,z3,z4,z6]),(0,[z1,z2,z3,z71,z4,z6,z13]),(0,[z295,z1,z2,z16,z3,z4,z6]),(0,[z0,z18,z2,z3,z159,z4,z6]),(0,[z0,z18,z2,z160,z3,z4,z6]),(0,[z0,z1,z110,z2,z3,z119,z6]),(0,[z0,z1,z2,z3,z296,z4,z6]),(0,[z0,z1,z2,z3,z4,z297,z6])],[(0,[z44,z1,z2,z3,z4,z6,z13]),(0,[z0,z1,z2,z3,z298,z4,z6]),(0,[z1,z2,z3,z19,z4,z6,z13]),(0,[z0,z1,z2,z3,z4,z6,z13]),(0,[z157,z0,z54,z2,z3,z4,z6]),(0,[z0,z100,z54,z2,z3,z4,z6]),(0,[z0,z299,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z300,z4,z6])],[(0,[z0,z1,z2,z301,z3,z4,z6]),(0,[z302,z0,z1,z2,z3,z4,z6]),(1,[z0,z2,z3,z4,z124,z6]),(0,[z303,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z193,z6])],[(0,[z0,z1,z2,z3,z304,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z305])],[(0,[z0,z1,z2,z3,z4,z6,z306]),(0,[z1,z2,z3,z4,z6,z13,z13]),(0,[z0,z1,z2,z307,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z308]),(0,[z0,z1,z2,z3,z309,z4,z6]),(0,[z310,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z252,z6])],[(0,[z12,z8,z1,z2,z3,z4,z6]),(1,[z0,z89,z15,z3,z4,z6]),(1,[z21,z0,z2,z3,z83,z6]),(0,[z57,z1,z2,z3,z4,z127,z6]),(0,[z0,z1,z311,z2,z3,z4,z6])]],
   [[(0,[z44,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z312,z4,z6]),(0,[z43,z0,z1,z16,z3,z4,z6]),(0,[z0,z18,z1,z2,z3,z4,z127]),(0,[z0,z1,z2,z3,z4,z6,z313]),(1,[z194,z1,z2,z3,z4,z6]),(1,[z1,z2,z3,z49,z4,z6])],[(0,[z75,z1,z2,z3,z148,z4,z6]),(0,[z0,z1,z2,z3,z4,z314,z6]),(0,[z8,z1,z2,z16,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z80,z6]),(0,[z0,z1,z2,z3,z315,z4,z6]),(0,[z0,z1,z2,z3,z4,z316,z6]),(0,[z0,z1,z2,z3,z66,z6,z317]),(0,[z0,z1,z2,z3,z4,z168,z6])],[(0,[z0,z2,z3,z318,z188,z4,z6]),(0,[z75,z0,z18,z2,z3,z4,z6]),(1,[z295,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z22,z3,z4,z6]),(0,[z0,z1,z2,z3,z319,z4,z6]),(0,[z0,z1,z2,z3,z4,z320,z6]),(0,[z0,z1,z2,z160,z3,z4,z162])],[(0,[z0,z1,z321,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z322,z6]),(0,[z0,z1,z2,z3,z4,z6,z323]),(0,[z12,z0,z2,z3,z4,z6,z42]),(0,[z1,z2,z3,z4,z127,z6,z294]),(0,[z0,z1,z324,z2,z3,z4,z6])],[(0,[z75,z1,z122,z2,z3,z4,z6]),(0,[z114,z1,z2,z92,z3,z4,z6]),(0,[z1,z2,z92,z3,z148,z4,z6]),(0,[z0,z18,z2,z3,z4,z9,z6]),(0,[z0,z1,z2,z3,z4,z6,z285]),(0,[z325,z0,z1,z2,z3,z4,z6])],[(0,[z157,z44,z0,z2,z3,z4,z6]),(0,[z1,z2,z3,z119,z4,z6,z13]),(0,[z8,z1,z2,z3,z326,z4,z6]),(0,[z8,z1,z64,z2,z3,z4,z6]),(1,[z1,z2,z3,z74,z4,z6]),(0,[z327,z1,z2,z3,z31,z4,z6])],[],[(0,[z0,z2,z3,z4,z6,z42,z328]),(0,[z1,z2,z3,z31,z74,z4,z6]),(0,[z0,z138,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z329,z1,z2,z3,z4,z6]),(0,[z89,z1,z2,z3,z4,z6,z13]),(0,[z330,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z31,z4,z6,z42]),(0,[z72,z0,z2,z3,z4,z6,z42]),(0,[z0,z1,z64,z3,z119,z4,z6]),(0,[z0,z1,z2,z331,z3,z4,z6])],[(0,[z332,z0,z1,z2,z3,z4,z6]),(0,[z8,z76,z1,z2,z3,z4,z6]),(0,[z0,z1,z333,z2,z3,z4,z6]),(1,[z2,z3,z4,z6,z13,z42]),(0,[z1,z64,z2,z3,z4,z6,z13])],[(0,[z142,z76,z1,z2,z3,z4,z6]),(0,[z118,z0,z1,z2,z3,z4,z9]),(0,[z8,z1,z24,z2,z3,z4,z6])],[(0,[z8,z1,z2,z97,z3,z4,z6]),(0,[z0,z1,z2,z334,z3,z4,z6]),(1,[z43,z0,z16,z3,z4,z6]),(0,[z0,z18,z15,z2,z3,z4,z6]),(0,[z197,z1,z2,z3,z71,z4,z6]),(0,[z0,z1,z2,z3,z4,z127,z6]),(0,[z0,z1,z2,z3,z335,z119,z4]),(0,[z195,z0,z1,z2,z3,z4,z6])],[(0,[z336,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z337,z42]),(0,[z338,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z108]),(0,[z0,z1,z2,z3,z339,z4,z6]),(0,[z0,z1,z2,z3,z4,z340,z6]),(0,[z0,z1,z2,z3,z4,z6,z341]),(0,[z0,z18,z54,z2,z3,z4,z6]),(0,[z1,z2,z3,z159,z4,z263,z6]),(0,[z342,z0,z18,z2,z3,z4,z6]),(0,[z0,z1,z30,z32,z3,z4,z6]),(0,[z204,z1,z2,z3,z4,z80,z6])],[(0,[z44,z8,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z188,z4,z6]),(0,[z1,z30,z2,z3,z4,z6,z13]),(0,[z0,z1,z343,z2,z3,z4,z6]),(0,[z0,z18,z224,z2,z3,z4,z6]),(0,[z0,z1,z2,z344,z3,z4,z6]),(0,[z0,z1,z3,z119,z4,z33,z6]),(0,[z0,z1,z2,z3,z345,z4,z6])],[(1,[z0,z1,z2,z3,z4,z6]),(0,[z1,z122,z2,z3,z4,z61,z6]),(0,[z346,z0,z1,z2,z3,z4,z6]),(0,[z0,z89,z1,z2,z3,z4,z6]),(0,[z347,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z348,z4,z6]),(1,[z0,z1,z2,z3,z335,z4])]],
   [[(0,[z121,z1,z2,z3,z4,z6,z13]),(0,[z349,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z350,z4,z6]),(0,[z123,z8,z1,z2,z3,z4,z6]),(0,[z0,z351,z1,z2,z3,z4,z6]),(0,[z352,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z353,z4,z6]),(0,[z0,z1,z354,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z355,z6]),(0,[z0,z1,z2,z3,z4,z356,z6]),(0,[z0,z1,z2,z3,z4,z6,z357]),(0,[z0,z1,z2,z3,z358,z4,z6]),(0,[z0,z359,z1,z2,z3,z4,z6]),(0,[z151,z0,z1,z2,z3,z211,z6])],[(0,[z44,z0,z2,z3,z4,z6,z42]),(0,[z60,z1,z2,z3,z4,z6,z13]),(0,[z1,z2,z3,z146,z4,z6,z13]),(0,[z8,z1,z2,z3,z4,z83,z6]),(0,[z0,z2,z3,z181,z4,z6,z42]),(0,[z0,z1,z360,z2,z3,z4,z6])],[(0,[z8,z1,z2,z3,z148,z4,z6]),(0,[z118,z8,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z4,z13]),(0,[z0,z1,z361,z2,z3,z4,z6]),(0,[z0,z2,z3,z309,z119,z4,z6]),(0,[z362,z0,z1,z2,z3,z4,z6]),(0,[z363,z0,z1,z2,z3,z4,z6])],[(0,[z8,z1,z2,z3,z119,z4,z6]),(0,[z0,z2,z22,z3,z71,z4,z6]),(0,[z0,z1,z2,z178,z3,z4,z6]),(0,[z0,z1,z2,z3,z364,z4,z6])],[(0,[z365,z0,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z148,z4,z6]),(0,[z0,z89,z15,z2,z3,z4,z6]),(1,[z366,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z168,z317])],[(0,[z0,z1,z367,z2,z3,z4,z6]),(0,[z0,z368,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z369,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z370]),(0,[z371,z1,z2,z3,z4,z6,z13]),(0,[z0,z100,z2,z3,z71,z4,z6])],[(0,[z60,z0,z1,z2,z3,z4,z6]),(0,[z118,z0,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z4,z6,z328]),(0,[z372,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z373,z2,z3,z4,z6]),(0,[z366,z1,z2,z3,z119,z4,z6])]],
   [[(0,[z0,z1,z374,z2,z3,z4,z6]),(0,[z0,z18,z122,z2,z3,z4,z6]),(0,[z12,z116,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z375,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z376]),(0,[z0,z1,z2,z3,z4,z377,z6])],[(0,[z96,z0,z18,z2,z3,z4,z6]),(0,[z378,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z92,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z379,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z6]),(0,[z0,z1,z2,z3,z380,z4,z6]),(0,[z157,z0,z18,z2,z3,z4,z6]),(0,[z0,z54,z2,z22,z3,z4,z6]),(0,[z0,z1,z381,z2,z3,z4,z6]),(0,[z0,z2,z382,z3,z4,z6,z42])],[(0,[z75,z1,z2,z3,z4,z6,z13]),(0,[z0,z1,z383,z2,z3,z4,z6]),(0,[z0,z24,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z4,z384,z6])],[(0,[z371,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z168,z6,z42]),(0,[z0,z18,z2,z3,z31,z4,z6]),(1,[z1,z2,z3,z175,z4,z6])],[(0,[z0,z1,z2,z3,z4,z385,z6]),(0,[z87,z1,z2,z3,z4,z6,z13]),(1,[z0,z2,z3,z4,z9,z42]),(0,[z0,z1,z2,z3,z386,z4,z6]),(0,[z387,z0,z1,z2,z3,z4,z6])],[(0,[z44,z0,z100,z2,z3,z4,z6]),(1,[z0,z388,z2,z3,z4,z6]),(0,[z346,z8,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z389,z6]),(0,[z0,z1,z2,z3,z4,z6,z390]),(0,[z327,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z391,z2,z3,z4,z6]),(1,[z0,z2,z3,z4,z117,z6]),(0,[z0,z1,z65,z2,z3,z4,z6])],[(0,[z0,z15,z2,z22,z3,z4,z6]),(0,[z338,z0,z2,z3,z4,z6,z42]),(0,[z0,z392,z1,z2,z3,z4,z6]),(0,[z11,z1,z2,z3,z19,z4,z6]),(0,[z0,z1,z2,z3,z28,z6,z317])],[(0,[z393,z0,z1,z2,z3,z4,z6]),(0,[z75,z0,z1,z2,z3,z4,z6]),(0,[z101,z1,z2,z3,z4,z6,z13]),(0,[z0,z1,z2,z3,z4,z6,z337]),(0,[z0,z18,z30,z2,z3,z4,z6]),(0,[z27,z0,z18,z2,z3,z4,z6]),(0,[z394,z0,z1,z2,z3,z4,z6])]],
   [[(1,[z395,z0,z2,z3,z4,z6]),(1,[z0,z2,z3,z396,z4,z6])],[(0,[z87,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z397,z6]),(0,[z0,z398,z1,z2,z3,z4,z6]),(0,[z399,z0,z1,z2,z3,z4,z6]),(0,[z400,z0,z1,z2,z3,z4,z6]),(0,[z401,z0,z1,z2,z3,z4,z6])],[(0,[z87,z44,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z402,z6]),(0,[z0,z1,z2,z3,z4,z6,z403]),(0,[z303,z0,z18,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z404,z4,z6])],[(0,[z405,z0,z1,z2,z3,z4,z6]),(0,[z365,z8,z1,z2,z3,z4,z6]),(0,[z406,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z407,z4,z6]),(0,[z0,z1,z2,z3,z225,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z408]),(0,[z0,z1,z409,z2,z3,z4,z6]),(0,[z0,z1,z2,z410,z3,z4,z6]),(0,[z0,z1,z2,z3,z411,z4,z6]),(0,[z0,z412,z1,z2,z3,z4,z6]),(0,[z0,z1,z25,z3,z4,z80,z6]),(0,[z101,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z413,z2,z3,z4,z6]),(0,[z0,z1,z65,z2,z160,z3,z4])],[(0,[z76,z1,z38,z2,z3,z4,z6]),(0,[z60,z8,z1,z2,z3,z4,z6]),(0,[z414,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z2,z3,z4,z83,z6]),(0,[z415,z0,z1,z2,z3,z4,z6])],[(0,[z0,z38,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z4,z416,z6]),(0,[z0,z1,z32,z178,z3,z4,z6])],[(0,[z395,z0,z2,z97,z3,z4,z6]),(0,[z121,z0,z2,z3,z4,z6,z42]),(0,[z1,z2,z3,z4,z6,z417,z13]),(0,[z0,z1,z2,z3,z418,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z42]),(0,[z73,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z419,z6]),(0,[z420,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z421,z6]),(0,[z60,z0,z1,z2,z3,z61,z6]),(0,[z0,z2,z3,z159,z4,z6,z42]),(0,[z0,z1,z2,z3,z422,z4,z6])],[(0,[z0,z1,z2,z2,z3,z4,z6]),(0,[z60,z0,z2,z3,z4,z6,z42]),(0,[z0,z18,z2,z288,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z423]),(0,[z0,z1,z2,z3,z4,z424,z6])],[(0,[z425,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z426]),(0,[z100,z1,z2,z3,z4,z6,z13]),(0,[z295,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z71,z4,z83,z6]),(0,[z342,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z427,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z66,z6]),(0,[z101,z0,z1,z24,z2,z3,z6]),(0,[z194,z0,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z9,z6,z13]),(0,[z8,z1,z93,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z428]),(0,[z0,z18,z18,z2,z3,z4,z6]),(0,[z0,z1,z65,z2,z3,z19,z6]),(0,[z0,z1,z2,z3,z429,z4,z6])],[(0,[z0,z1,z2,z3,z4,z430,z6]),(0,[z0,z1,z431,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z353,z4,z66]),(0,[z1,z2,z3,z4,z168,z6,z206])],[(0,[z43,z96,z0,z2,z3,z4,z6]),(0,[z75,z1,z2,z3,z188,z4,z6]),(0,[z432,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z433,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z13,z426]),(0,[z434,z0,z1,z2,z3,z4,z6]),(0,[z151,z0,z18,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z435]),(0,[z101,z0,z1,z64,z2,z3,z6]),(0,[z0,z1,z2,z3,z225,z31,z4]),(0,[z0,z1,z2,z3,z4,z6,z317])],[(0,[z436,z0,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z6,z13]),(0,[z0,z2,z3,z4,z9,z6,z276]),(0,[z0,z1,z2,z3,z437,z4,z6]),(0,[z0,z1,z2,z3,z438,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z439])],[(0,[z76,z1,z2,z92,z3,z4,z6]),(0,[z0,z1,z2,z3,z318,z4,z6]),(0,[z440,z0,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z307,z3,z4,z6]),(0,[z0,z1,z2,z441,z3,z4,z6]),(0,[z0,z100,z1,z2,z3,z83,z6]),(0,[z0,z1,z2,z3,z4,z442,z6]),(0,[z0,z443,z1,z2,z3,z4,z6])]],
   [[(0,[z44,z0,z2,z22,z3,z4,z6]),(0,[z444,z0,z1,z2,z3,z4,z6]),(0,[z75,z0,z1,z2,z3,z61,z6]),(0,[z1,z2,z3,z4,z61,z6,z13]),(0,[z0,z1,z2,z445,z3,z4,z6]),(0,[z0,z2,z3,z148,z4,z124,z6])],[(0,[z96,z1,z2,z3,z4,z6,z13]),(0,[z75,z0,z2,z3,z4,z6,z42]),(0,[z8,z0,z1,z2,z3,z4,z6]),(0,[z157,z1,z2,z3,z4,z6,z13]),(0,[z446,z1,z2,z3,z4,z6,z13]),(0,[z0,z1,z2,z3,z447,z4,z6]),(1,[z0,z1,z64,z3,z31,z6]),(1,[z448,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z168,z6,z162]),(1,[z0,z1,z2,z3,z19,z317]),(0,[z0,z1,z65,z2,z3,z4,z317])],[(0,[z0,z1,z2,z3,z4,z6,z449]),(0,[z450,z0,z1,z2,z3,z4,z6]),(1,[z75,z1,z2,z3,z148,z6]),(0,[z0,z1,z2,z3,z451,z4,z6]),(0,[z0,z1,z178,z3,z31,z4,z6]),(0,[z0,z1,z2,z3,z452,z4,z6]),(1,[z0,z139,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z453,z6]),(0,[z1,z122,z2,z97,z3,z4,z6]),(0,[z0,z454,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z455,z4,z6]),(1,[z0,z456,z2,z3,z4,z6]),(1,[z457,z0,z2,z3,z4,z6])],[(0,[z458,z0,z1,z2,z3,z4,z6]),(0,[z0,z459,z1,z2,z3,z4,z6]),(0,[z114,z1,z2,z3,z4,z61,z6]),(0,[z1,z2,z3,z4,z205,z66,z6]),(0,[z151,z0,z311,z2,z3,z4,z6]),(0,[z460,z0,z1,z2,z3,z4,z6])],[(1,[z0,z18,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z461,z6])],[(0,[z446,z0,z1,z2,z3,z4,z6]),(0,[z96,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z80,z6,z462]),(1,[z0,z1,z2,z3,z353,z4])],[(0,[z27,z1,z2,z3,z4,z6,z13]),(0,[z0,z1,z299,z2,z3,z4,z6]),(0,[z0,z249,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z277,z42]),(0,[z0,z1,z25,z3,z119,z4,z6])]],
   [[(0,[z463,z0,z1,z2,z3,z4,z6]),(0,[z121,z0,z1,z122,z3,z4,z6]),(0,[z425,z8,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z146,z4,z6]),(0,[z0,z1,z35,z2,z3,z4,z6]),(0,[z0,z1,z464,z2,z3,z4,z6])],[(0,[z44,z1,z38,z2,z3,z4,z6]),(0,[z0,z1,z38,z2,z3,z4,z6]),(0,[z0,z1,z465,z2,z3,z4,z6])],[(1,[z87,z1,z97,z3,z4,z6]),(0,[z0,z1,z2,z466,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z467,z6]),(0,[z0,z1,z2,z3,z4,z6,z468]),(0,[z0,z469,z2,z3,z19,z4,z6])],[(0,[z8,z1,z2,z3,z159,z4,z6]),(0,[z8,z1,z2,z160,z3,z4,z6]),(0,[z0,z1,z32,z2,z3,z4,z6]),(0,[z470,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z30,z24,z3,z4,z6]),(1,[z0,z2,z3,z309,z4,z6]),(1,[z0,z1,z50,z3,z4,z6])],[(0,[z425,z0,z2,z3,z4,z6,z42]),(1,[z0,z1,z30,z119,z4,z6]),(0,[z27,z0,z1,z2,z3,z4,z6]),(1,[z0,z311,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z471]),(0,[z0,z2,z3,z4,z83,z6,z42]),(0,[z116,z0,z1,z2,z3,z4,z6]),(1,[z0,z472,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z55])],[(0,[z0,z1,z2,z473,z3,z4,z6]),(0,[z0,z1,z474,z2,z3,z4,z6]),(0,[z0,z54,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z475,z4,z6]),(0,[z0,z18,z2,z3,z4,z127,z6])],[(0,[z476,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z477,z3,z4,z6]),(1,[z1,z2,z3,z4,z127,z13]),(0,[z478,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z31,z4,z6,z55]),(0,[z479,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z480,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z481,z2,z3,z4,z6])],[(0,[z0,z18,z2,z3,z188,z4,z6]),(0,[z482,z0,z1,z2,z3,z4,z6]),(0,[z0,z270,z18,z2,z3,z4,z6]),(0,[z0,z18,z2,z344,z3,z4,z6]),(0,[z0,z1,z64,z2,z125,z3,z6]),(0,[z0,z1,z2,z3,z19,z6,z317])],[(0,[z483,z0,z1,z2,z3,z4,z6]),(0,[z0,z484,z1,z2,z3,z4,z6]),(0,[z485,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z486,z6]),(0,[z0,z1,z2,z3,z4,z487,z6]),(1,[z8,z1,z2,z3,z4,z13]),(0,[z0,z1,z488,z2,z3,z4,z6]),(0,[z0,z1,z2,z489,z3,z4,z6]),(0,[z0,z1,z25,z2,z3,z4,z80])],[(0,[z44,z1,z2,z92,z3,z4,z6]),(0,[z0,z1,z2,z92,z3,z4,z6]),(0,[z0,z1,z2,z3,z490,z4,z6]),(0,[z0,z15,z2,z3,z4,z6,z42]),(1,[z0,z18,z2,z3,z4,z42]),(0,[z27,z0,z1,z2,z160,z3,z4]),(1,[z0,z1,z2,z125,z146,z6]),(0,[z0,z1,z491,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z492,z6]),(0,[z96,z8,z1,z2,z3,z4,z6]),(0,[z118,z0,z200,z2,z3,z4,z6]),(0,[z157,z8,z1,z2,z3,z4,z6]),(0,[z0,z493,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z335,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z494]),(0,[z27,z0,z391,z2,z3,z4,z6])],[(0,[z151,z1,z2,z3,z4,z6,z13]),(0,[z8,z1,z2,z3,z4,z9,z6]),(0,[z495,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z496,z6]),(0,[z0,z1,z2,z3,z4,z497,z6])],[(0,[z0,z498,z1,z2,z3,z4,z6]),(0,[z118,z0,z499,z2,z3,z4,z6]),(0,[z0,z2,z22,z3,z4,z6,z42]),(0,[z21,z0,z2,z3,z4,z83,z6]),(0,[z0,z1,z24,z2,z125,z3,z6]),(0,[z0,z1,z2,z3,z4,z6,z500]),(0,[z0,z1,z2,z3,z4,z317,z162])],[(0,[z87,z0,z18,z2,z3,z4,z6]),(0,[z0,z1,z501,z2,z3,z4,z6]),(0,[z0,z1,z502,z2,z3,z4,z6]),(0,[z0,z18,z2,z178,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z503]),(0,[z0,z1,z2,z3,z504,z4,z6])]],
   [[(0,[z96,z0,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z4,z6,z505]),(0,[z157,z0,z2,z3,z4,z6,z42]),(0,[z0,z100,z2,z3,z4,z6,z42]),(0,[z0,z18,z1,z2,z3,z4,z6]),(1,[z1,z2,z3,z4,z6,z129]),(0,[z101,z0,z456,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z127,z6,z13]),(0,[z0,z1,z2,z3,z506,z4,z6])],[(0,[z0,z507,z1,z2,z3,z4,z6]),(0,[z101,z0,z18,z2,z3,z4,z6]),(1,[z1,z2,z3,z4,z6,z294]),(0,[z151,z0,z1,z2,z3,z4,z6])],[(0,[z43,z0,z89,z2,z3,z4,z6]),(0,[z0,z1,z2,z508,z3,z4,z6]),(0,[z0,z1,z2,z125,z3,z4,z6]),(0,[z151,z0,z1,z2,z3,z4,z168]),(0,[z509,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z3,z404,z4,z6])],[(0,[z0,z1,z2,z3,z510,z4,z6]),(0,[z8,z1,z15,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z6,z6]),(0,[z0,z1,z2,z3,z4,z511,z6]),(0,[z0,z1,z2,z3,z512,z4,z6])],[(0,[z142,z0,z1,z2,z188,z4,z6]),(1,[z1,z2,z3,z4,z6,z13]),(0,[z513,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z514,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z515,z6]),(0,[z516,z0,z1,z2,z3,z4,z6]),(0,[z0,z517,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z518,z3,z4,z6])],[(0,[z8,z114,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z31,z4,z6,z13]),(0,[z519,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z32,z25,z3,z4,z6]),(0,[z0,z1,z2,z3,z520,z4,z6]),(0,[z151,z0,z1,z25,z2,z3,z4]),(0,[z151,z0,z1,z2,z3,z19,z4]),(0,[z195,z1,z2,z3,z4,z168,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z521]),(0,[z0,z122,z2,z3,z4,z6,z42]),(0,[z142,z114,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z143,z3,z4,z6]),(0,[z0,z89,z1,z15,z3,z4,z6]),(0,[z0,z2,z178,z3,z4,z6,z42]),(0,[z0,z18,z65,z2,z3,z4,z6]),(0,[z0,z1,z64,z3,z31,z4,z6]),(0,[z27,z0,z1,z25,z3,z4,z6]),(0,[z27,z0,z1,z2,z3,z4,z317]),(0,[z0,z1,z2,z3,z191,z4,z6])],[(0,[z0,z1,z2,z3,z522,z4,z6]),(0,[z0,z1,z2,z523,z3,z4,z6]),(0,[z45,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z65,z2,z3,z28,z6])],[(1,[z114,z1,z2,z92,z4,z6]),(0,[z524,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z525,z6]),(1,[z0,z1,z24,z3,z33,z6])],[(0,[z96,z0,z100,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z127,z9]),(0,[z526,z0,z1,z2,z3,z4,z6]),(1,[z527,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z28,z4,z6])],[(0,[z0,z1,z179,z2,z3,z4,z6]),(0,[z528,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z162]),(0,[z0,z1,z2,z3,z28,z4,z168])],[(1,[z0,z469,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z529]),(0,[z0,z1,z2,z530,z3,z4,z6]),(0,[z0,z18,z1,z2,z3,z4,z42]),(0,[z531,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z33,z6]),(0,[z151,z0,z1,z85,z3,z4,z6])],[(0,[z142,z1,z2,z3,z148,z4,z6]),(0,[z1,z2,z239,z3,z4,z6,z13]),(0,[z8,z0,z18,z2,z3,z4,z6]),(0,[z43,z0,z2,z16,z3,z4,z6]),(0,[z1,z2,z267,z16,z3,z4,z6]),(0,[z0,z532,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z264,z119,z4,z6]),(0,[z0,z1,z533,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z168,z6,z534])]],
   [[(0,[z0,z1,z2,z3,z535,z4,z6]),(0,[z142,z0,z18,z2,z3,z4,z6]),(0,[z151,z8,z1,z2,z3,z4,z6]),(0,[z0,z32,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z536,z3,z4,z6]),(0,[z0,z1,z3,z31,z4,z33,z6]),(0,[z0,z1,z537,z2,z3,z4,z6])],[(0,[z8,z1,z122,z2,z3,z4,z6]),(0,[z0,z1,z2,z538,z3,z4,z6]),(0,[z157,z0,z2,z3,z71,z4,z6]),(0,[z0,z1,z2,z539,z3,z4,z6]),(0,[z0,z456,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z540,z3,z4,z6])],[(0,[z142,z1,z122,z2,z3,z4,z6]),(0,[z60,z1,z2,z92,z3,z4,z6]),(0,[z0,z2,z3,z4,z33,z6,z42]),(0,[z0,z2,z3,z4,z6,z42,z42]),(0,[z0,z18,z2,z3,z4,z6,z42]),(1,[z0,z391,z2,z3,z4,z6]),(0,[z0,z37,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z541,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z542,z6]),(0,[z0,z1,z543,z2,z3,z4,z6]),(0,[z0,z65,z2,z3,z4,z6,z42])],[(0,[z8,z258,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z31,z4,z6]),(0,[z0,z1,z544,z2,z3,z4,z6]),(0,[z151,z0,z2,z3,z4,z6,z42]),(0,[z446,z0,z18,z2,z3,z4,z6]),(0,[z0,z1,z64,z2,z3,z6,z317]),(0,[z545,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z546,z2,z3,z4,z6]),(0,[z0,z1,z547,z2,z3,z4,z6]),(0,[z8,z54,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z548,z4,z6])],[(0,[z0,z270,z1,z2,z3,z4,z6]),(0,[z549,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z42,z428]),(1,[z0,z1,z85,z3,z4,z6])],[(0,[z76,z1,z2,z3,z4,z61,z6]),(0,[z550,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z551,z2,z3,z4,z6]),(0,[z0,z2,z3,z28,z4,z6,z42]),(0,[z0,z1,z2,z3,z193,z119,z6]),(1,[z0,z1,z2,z3,z6,z462])]],
   [[(0,[z552,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z92,z3,z4,z6,z13]),(1,[z8,z1,z2,z3,z4,z6]),(0,[z8,z1,z30,z2,z3,z4,z6]),(0,[z0,z1,z553,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z554,z4,z6]),(0,[z0,z2,z3,z4,z6,z42,z317]),(0,[z0,z18,z2,z3,z4,z6,z317]),(0,[z27,z412,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z555,z4,z6]),(0,[z0,z1,z2,z3,z556,z4,z6]),(0,[z0,z1,z24,z2,z3,z6,z317]),(0,[z0,z1,z64,z2,z3,z31,z6]),(0,[z0,z1,z2,z557,z3,z4,z6])],[(0,[z0,z1,z2,z3,z558,z4,z6]),(0,[z0,z1,z2,z3,z4,z4,z6]),(0,[z1,z2,z3,z4,z168,z6,z13]),(0,[z0,z559,z1,z2,z3,z4,z6])],[(0,[z560,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z561,z4,z6]),(0,[z0,z100,z1,z2,z3,z159,z6]),(0,[z562,z0,z18,z2,z3,z4,z6]),(0,[z0,z1,z30,z3,z119,z4,z6]),(0,[z0,z1,z2,z563,z3,z4,z6]),(0,[z0,z1,z2,z3,z564,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z534])],[(0,[z1,z2,z3,z506,z4,z6,z13]),(0,[z0,z89,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z565,z4,z6]),(1,[z0,z2,z3,z4,z6,z42])],[(0,[z0,z18,z100,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z42,z449]),(0,[z352,z0,z2,z3,z4,z6,z42]),(0,[z457,z0,z1,z2,z3,z4,z6])],[(0,[z96,z0,z2,z22,z3,z4,z6]),(0,[z12,z0,z1,z2,z3,z4,z127]),(0,[z0,z1,z24,z2,z3,z31,z6]),(0,[z0,z1,z566,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z567,z4,z6])],[(0,[z44,z0,z38,z2,z3,z4,z6]),(0,[z8,z100,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z223,z6]),(0,[z0,z1,z568,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z569,z6]),(0,[z0,z1,z2,z3,z4,z6,z570]),(1,[z0,z1,z2,z3,z4,z238]),(0,[z151,z0,z1,z2,z4,z6,z162]),(0,[z0,z1,z2,z3,z571,z4,z6])],[(0,[z0,z1,z572,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z71,z4,z6])],[(0,[z573,z0,z1,z2,z3,z4,z6]),(0,[z0,z493,z18,z2,z3,z4,z6]),(0,[z574,z0,z1,z2,z3,z4,z6])],[(0,[z87,z121,z1,z2,z3,z4,z6]),(0,[z0,z1,z575,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z66,z6]),(0,[z0,z18,z2,z3,z71,z4,z6]),(0,[z0,z1,z2,z576,z3,z4,z6])],[(1,[z0,z2,z3,z318,z4,z6]),(0,[z20,z0,z1,z2,z3,z4,z6]),(0,[z0,z18,z465,z2,z3,z4,z6]),(0,[z0,z1,z577,z2,z3,z4,z6]),(0,[z151,z27,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z578,z6]),(0,[z0,z579,z1,z2,z3,z4,z6])],[(0,[z1,z38,z2,z3,z4,z6,z13]),(0,[z1,z2,z3,z4,z6,z13,z42]),(0,[z0,z1,z110,z2,z3,z4,z6])],[(0,[z580,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z581,z6]),(0,[z582,z0,z1,z2,z3,z4,z6]),(0,[z527,z0,z1,z2,z3,z4,z6]),(0,[z0,z25,z2,z3,z4,z6,z42]),(0,[z0,z18,z32,z2,z3,z4,z6]),(0,[z0,z1,z2,z583,z3,z4,z6]),(0,[z0,z1,z2,z584,z3,z4,z6])],[(0,[z0,z1,z2,z3,z585,z4,z6]),(0,[z1,z2,z3,z159,z4,z6,z13]),(0,[z8,z1,z2,z3,z4,z6,z13]),(0,[z0,z1,z586,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z462]),(0,[z0,z1,z2,z3,z4,z587,z6]),(0,[z0,z1,z2,z3,z4,z6,z588])]],
   [[(0,[z142,z1,z2,z3,z4,z6,z13]),(0,[z0,z1,z2,z3,z4,z589,z6]),(0,[z0,z2,z3,z4,z6,z42,z55]),(0,[z0,z1,z2,z3,z590,z4,z6]),(0,[z0,z1,z2,z3,z591,z4,z6]),(0,[z592,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z593,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z276]),(0,[z0,z2,z3,z19,z4,z6,z42])],[(0,[z87,z8,z1,z2,z3,z4,z6])],[(0,[z44,z1,z2,z3,z4,z61,z6]),(0,[z1,z2,z92,z3,z188,z4,z6]),(0,[z594,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z61,z6]),(0,[z1,z186,z2,z3,z4,z6,z13]),(0,[z1,z2,z3,z4,z6,z13,z317]),(0,[z0,z1,z2,z3,z595,z4,z6])],[(0,[z0,z1,z2,z3,z4,z108,z6]),(0,[z0,z1,z2,z596,z3,z4,z6]),(0,[z0,z1,z2,z3,z597,z4,z6]),(0,[z598,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z28,z175,z4,z6])],[(0,[z44,z75,z1,z2,z3,z4,z6]),(0,[z142,z0,z1,z2,z3,z4,z6]),(0,[z21,z1,z2,z3,z4,z6,z13]),(0,[z101,z8,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z168,z6]),(0,[z0,z1,z2,z3,z599,z4,z6])],[(0,[z142,z44,z1,z2,z3,z4,z6]),(0,[z87,z0,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z4,z6,z600]),(0,[z8,z1,z2,z22,z3,z4,z6]),(1,[z412,z1,z2,z3,z4,z6]),(0,[z0,z166,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z19,z4,z6])],[(0,[z1,z2,z3,z601,z4,z6,z13]),(0,[z0,z1,z2,z602,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z168,z6]),(0,[z366,z0,z1,z2,z3,z4,z6]),(0,[z0,z472,z1,z2,z3,z4,z6]),(0,[z448,z1,z2,z3,z4,z66,z6])]],
   [[(0,[z0,z1,z2,z603,z3,z4,z6]),(0,[z0,z76,z18,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z13,z449]),(0,[z0,z18,z2,z22,z3,z4,z6]),(0,[z527,z1,z2,z3,z159,z4,z6]),(0,[z0,z1,z2,z604,z3,z4,z6]),(0,[z0,z1,z605,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z606,z4,z6]),(0,[z0,z1,z2,z3,z4,z607,z6]),(0,[z8,z18,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z4,z9]),(0,[z101,z0,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z31,z4,z26])],[(0,[z0,z1,z608,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z609,z4,z6]),(0,[z0,z1,z610,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z611,z4,z6]),(0,[z21,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z612,z2,z3,z4,z6])],[(0,[z8,z121,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z613]),(0,[z0,z1,z2,z3,z601,z4,z6]),(0,[z0,z1,z30,z2,z178,z4,z6]),(0,[z0,z1,z2,z3,z211,z4,z6]),(0,[z0,z1,z3,z28,z404,z4,z6])],[(1,[z0,z1,z32,z178,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z614])],[(0,[z0,z1,z2,z615,z3,z4,z6]),(0,[z0,z2,z3,z4,z80,z6,z42]),(0,[z0,z1,z25,z2,z3,z4,z6]),(0,[z101,z0,z1,z2,z3,z4,z238]),(0,[z0,z1,z50,z3,z4,z66,z6]),(0,[z0,z1,z2,z3,z4,z6,z616])],[(0,[z0,z1,z2,z3,z617,z4,z6]),(0,[z0,z18,z2,z125,z3,z4,z6])],[(0,[z0,z388,z1,z2,z3,z4,z6]),(0,[z0,z499,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z127,z6]),(0,[z43,z0,z18,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z618,z6]),(1,[z327,z1,z2,z3,z4,z6]),(0,[z0,z1,z25,z3,z31,z4,z6])]],
   [[(0,[z44,z96,z1,z2,z3,z4,z6]),(0,[z562,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z619,z6]),(0,[z0,z1,z2,z112,z3,z4,z6]),(0,[z0,z1,z2,z3,z620,z4,z6]),(1,[z18,z2,z3,z4,z6,z13]),(0,[z63,z0,z2,z3,z119,z4,z6]),(0,[z204,z0,z1,z2,z3,z4,z6]),(0,[z448,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z24,z178,z3,z4,z6]),(0,[z0,z2,z3,z31,z396,z4,z6])],[(0,[z44,z0,z76,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z188,z4,z6]),(0,[z8,z8,z1,z2,z3,z4,z6]),(0,[z0,z1,z621,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z622,z4,z6]),(0,[z0,z1,z2,z3,z623,z4,z6]),(0,[z0,z1,z2,z3,z4,z205,z6]),(0,[z0,z1,z2,z3,z4,z6,z206])],[(0,[z121,z0,z1,z97,z3,z4,z6]),(0,[z142,z1,z2,z3,z188,z4,z6]),(0,[z142,z8,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z13,z55]),(0,[z8,z89,z1,z2,z3,z4,z6]),(0,[z0,z624,z1,z2,z3,z4,z6]),(1,[z0,z2,z3,z4,z6,z500]),(1,[z0,z1,z568,z3,z4,z6])],[(0,[z0,z30,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z146,z4,z66,z6]),(0,[z0,z139,z1,z2,z3,z4,z6])],[(0,[z625,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z13,z42]),(0,[z626,z0,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z348,z4,z6]),(0,[z0,z1,z64,z2,z3,z33,z6]),(0,[z0,z1,z2,z3,z4,z627,z6]),(0,[z151,z0,z1,z2,z3,z4,z162])],[(1,[z8,z18,z2,z3,z4,z6]),(0,[z8,z0,z2,z3,z4,z6,z42]),(0,[z0,z54,z1,z2,z22,z4,z6]),(0,[z628,z0,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z28,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z629]),(0,[z101,z0,z1,z2,z125,z4,z6]),(1,[z0,z1,z3,z4,z221,z6])],[(0,[z87,z0,z1,z122,z3,z4,z6]),(0,[z142,z0,z2,z3,z4,z6,z42]),(0,[z446,z8,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z630,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z42,z162]),(0,[z0,z18,z2,z3,z4,z6,z162])]],
   [[(0,[z0,z631,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z178,z3,z4,z6]),(0,[z632,z0,z1,z2,z3,z4,z6]),(0,[z0,z633,z18,z2,z3,z4,z6])],[(0,[z44,z0,z2,z3,z4,z83,z6]),(0,[z0,z2,z16,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z634,z4,z6]),(1,[z249,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z33,z6]),(0,[z0,z1,z2,z3,z4,z635,z6]),(0,[z636,z0,z1,z2,z3,z4,z6]),(0,[z217,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z637,z6]),(0,[z60,z1,z2,z3,z4,z61,z6]),(0,[z75,z0,z1,z2,z3,z148,z6]),(0,[z1,z15,z2,z3,z4,z6,z13]),(0,[z0,z2,z3,z4,z66,z6,z42]),(0,[z0,z1,z24,z2,z3,z33,z6]),(0,[z457,z0,z2,z3,z4,z66,z6]),(1,[z0,z1,z152,z3,z4,z6]),(0,[z0,z1,z2,z3,z19,z4,z317])],[(0,[z0,z1,z638,z2,z3,z4,z6]),(0,[z157,z43,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z639,z6]),(0,[z446,z0,z2,z3,z4,z6,z42]),(0,[z0,z1,z65,z2,z3,z28,z4])],[(0,[z640,z0,z1,z2,z3,z4,z6]),(0,[z60,z75,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z641,z3,z4,z6])],[(0,[z45,z0,z2,z3,z188,z4,z6]),(0,[z642,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z22,z3,z4,z6,z13]),(0,[z8,z1,z2,z3,z4,z6,z6]),(0,[z27,z8,z1,z2,z3,z4,z6]),(0,[z643,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z16,z3,z4,z6]),(0,[z0,z472,z2,z3,z31,z4,z6]),(0,[z0,z1,z2,z3,z4,z80,z6]),(0,[z0,z1,z2,z3,z644,z4,z6])],[(0,[z76,z1,z122,z2,z3,z4,z6]),(0,[z645,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z293,z13]),(0,[z562,z8,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z548,z4,z6]),(0,[z0,z1,z2,z3,z28,z4,z162])],[(0,[z87,z0,z1,z97,z3,z4,z6]),(0,[z0,z388,z2,z3,z148,z4,z6]),(0,[z1,z210,z2,z3,z4,z6,z13]),(0,[z646,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z647,z6]),(0,[z0,z1,z648,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z649,z6]),(0,[z0,z2,z3,z4,z6,z650,z42]),(0,[z0,z1,z2,z3,z651,z4,z6]),(0,[z0,z1,z2,z3,z146,z6,z317])]],
   [[(0,[z0,z1,z2,z652,z3,z4,z6]),(0,[z0,z1,z653,z2,z3,z4,z6]),(0,[z157,z0,z1,z2,z22,z4,z6]),(0,[z0,z18,z2,z3,z4,z384,z6]),(0,[z0,z1,z2,z654,z3,z4,z6]),(0,[z0,z1,z2,z655,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z656])],[(0,[z0,z1,z2,z3,z4,z657,z6]),(0,[z8,z1,z65,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z326,z4,z6]),(0,[z12,z0,z18,z2,z3,z4,z6]),(0,[z27,z0,z2,z3,z4,z6,z42]),(0,[z0,z1,z64,z2,z3,z4,z6]),(0,[z0,z1,z25,z2,z3,z4,z317]),(1,[z0,z1,z65,z2,z3,z28]),(0,[z0,z1,z568,z3,z28,z4,z6])],[(0,[z0,z1,z2,z3,z658,z4,z6]),(0,[z0,z1,z2,z659,z3,z4,z6]),(0,[z0,z1,z660,z2,z3,z4,z6]),(0,[z0,z2,z125,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z4,z6,z661]),(0,[z0,z1,z32,z3,z4,z6,z55]),(0,[z0,z1,z2,z160,z4,z168,z6])],[(0,[z0,z1,z2,z3,z4,z662,z6]),(1,[z0,z499,z2,z3,z4,z6]),(0,[z0,z1,z663,z2,z3,z4,z6]),(0,[z664,z0,z1,z2,z3,z4,z6]),(0,[z0,z665,z1,z2,z3,z4,z6]),(0,[z27,z0,z1,z3,z4,z6,z55])],[(0,[z666,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z667,z4,z6]),(1,[z1,z2,z3,z4,z13,z42]),(0,[z668,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z669,z4,z6])],[(0,[z0,z76,z1,z2,z3,z4,z6]),(0,[z670,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z671,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z672,z6]),(0,[z0,z1,z2,z3,z4,z673,z6]),(0,[z151,z246,z1,z2,z3,z4,z6])],[(0,[z0,z674,z1,z2,z3,z4,z6]),(0,[z87,z75,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z188,z4,z6,z42]),(1,[z197,z1,z2,z3,z4,z6]),(0,[z675,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z24,z2,z3,z4,z6]),(1,[z0,z138,z2,z3,z4,z6]),(0,[z0,z469,z1,z2,z3,z4,z6])],[(1,[z96,z76,z2,z3,z4,z6]),(0,[z0,z1,z2,z97,z3,z4,z6]),(0,[z1,z122,z2,z3,z4,z6,z13]),(0,[z0,z1,z2,z3,z4,z676,z6]),(0,[z0,z1,z200,z2,z3,z4,z6]),(0,[z43,z1,z2,z3,z4,z6,z13]),(0,[z21,z0,z100,z2,z3,z4,z6])]],
   [[(0,[z1,z2,z3,z188,z4,z61,z6]),(0,[z0,z2,z3,z148,z4,z6,z42]),(0,[z0,z1,z677,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z650]),(0,[z151,z0,z392,z2,z3,z4,z6])],[(0,[z114,z0,z1,z2,z188,z4,z6]),(0,[z0,z1,z2,z678,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z263,z6]),(0,[z91,z0,z18,z2,z3,z4,z6]),(0,[z0,z1,z30,z2,z119,z4,z6]),(0,[z0,z1,z2,z3,z264,z4,z6]),(0,[z0,z1,z2,z679,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z237]),(0,[z142,z0,z1,z2,z92,z4,z6]),(0,[z1,z2,z3,z148,z4,z61,z6]),(0,[z1,z2,z3,z4,z6,z13,z162]),(0,[z0,z1,z2,z3,z4,z6,z417]),(0,[z0,z56,z2,z3,z4,z9,z6]),(0,[z43,z0,z1,z15,z3,z4,z6]),(0,[z0,z1,z2,z680,z3,z4,z6])],[(0,[z14,z0,z1,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z6,z42]),(0,[z0,z56,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z267,z3,z4,z6]),(0,[z0,z1,z2,z3,z681,z4,z6]),(1,[z58,z1,z2,z3,z4,z6]),(0,[z682,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z28,z19,z4])],[(0,[z0,z683,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z684,z6]),(0,[z43,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z6,z42]),(0,[z0,z1,z685,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z686]),(0,[z0,z2,z3,z4,z80,z6,z500])],[(0,[z96,z0,z38,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z687]),(0,[z0,z1,z2,z688,z3,z4,z6]),(1,[z246,z1,z2,z3,z4,z6]),(0,[z0,z689,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z690]),(0,[z0,z1,z2,z3,z4,z83,z6]),(1,[z151,z0,z1,z2,z4,z162]),(0,[z0,z2,z3,z28,z567,z4,z6])],[(0,[z691,z0,z1,z2,z3,z4,z6]),(0,[z1,z32,z2,z3,z4,z6,z13]),(0,[z0,z1,z2,z382,z3,z4,z6]),(0,[z0,z2,z3,z159,z4,z83,z6])]],
   [[(0,[z0,z1,z2,z3,z692,z4,z6]),(0,[z21,z0,z18,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z119,z4,z6]),(0,[z0,z1,z2,z3,z396,z4,z6]),(0,[z0,z1,z2,z3,z4,z221,z6]),(1,[z0,z392,z2,z3,z4,z6]),(1,[z0,z2,z3,z4,z6,z534])],[(0,[z0,z1,z2,z693,z3,z4,z6]),(0,[z1,z2,z3,z4,z33,z6,z13]),(0,[z8,z1,z2,z3,z4,z6,z317]),(0,[z694,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z695,z6])],[(0,[z696,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z697,z2,z3,z4,z6]),(0,[z0,z2,z160,z3,z4,z6,z42]),(0,[z0,z1,z234,z2,z3,z4,z6]),(0,[z698,z0,z1,z2,z3,z4,z6])],[(0,[z670,z8,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z699]),(0,[z0,z2,z22,z3,z159,z4,z6]),(0,[z0,z1,z2,z3,z4,z700,z6]),(0,[z27,z0,z1,z2,z3,z4,z55]),(0,[z0,z1,z2,z3,z4,z6,z701]),(1,[z0,z2,z3,z567,z4,z6])],[(0,[z76,z1,z2,z3,z4,z6,z13]),(0,[z114,z0,z18,z2,z3,z4,z6]),(0,[z118,z0,z1,z2,z3,z4,z13]),(0,[z1,z24,z2,z3,z4,z6,z13]),(0,[z151,z37,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z152,z3,z4,z6]),(1,[z0,z103,z2,z3,z4,z6])],[(0,[z395,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z702,z3,z4,z6]),(0,[z0,z633,z1,z2,z3,z4,z6])],[(0,[z8,z75,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z28,z4,z6,z13]),(0,[z0,z1,z2,z3,z4,z703,z6]),(0,[z0,z1,z704,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z705,z4,z6])],[(0,[z87,z1,z2,z92,z3,z4,z6]),(0,[z0,z2,z97,z3,z4,z6,z42]),(1,[z118,z1,z2,z3,z4,z13]),(0,[z157,z21,z0,z2,z3,z4,z6]),(0,[z0,z706,z1,z2,z3,z4,z6]),(1,[z27,z0,z1,z3,z4,z55]),(0,[z0,z1,z2,z3,z130,z4,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z44,z507,z2,z3,z4,z6]),(0,[z1,z2,z125,z146,z6,z13]),(0,[z707,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z708])],[(0,[z709,z2,z3,z4,z6,z13]),(0,[z710,z1,z2,z3,z4,z6]),(0,[z711,z1,z2,z3,z4,z6])],[(0,[z0,z1,z712,z3,z4,z6]),(0,[z45,z2,z3,z4,z6,z13]),(0,[z2,z3,z567,z4,z6,z13])],[(0,[z0,z270,z2,z3,z4,z42]),(0,[z2,z3,z4,z13,z277,z42]),(0,[z0,z1,z2,z3,z713,z4])],[(0,[z1,z2,z3,z714,z4,z6]),(0,[z0,z715,z2,z3,z4,z6]),(0,[z0,z716,z2,z3,z4,z6]),(0,[z0,z717,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z718,z6]),(0,[z0,z234,z84,z3,z4,z6]),(0,[z0,z1,z65,z568,z3,z28])],[(0,[z2,z92,z3,z4,z13,z42]),(0,[z1,z2,z3,z4,z672,z13])],[(0,[z0,z1,z2,z3,z4,z719]),(0,[z720,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z618,z42])],[(0,[z113,z1,z2,z3,z4,z13]),(0,[z0,z1,z30,z721,z4,z6]),(0,[z63,z2,z3,z264,z4,z6]),(0,[z73,z722,z1,z2,z3,z4])],[(0,[z642,z1,z2,z188,z4,z6]),(0,[z723,z18,z2,z3,z4,z6]),(0,[z2,z3,z175,z567,z4,z6])],[(0,[z8,z1,z2,z3,z4,z724]),(0,[z0,z1,z152,z3,z4,z6]),(0,[z139,z2,z3,z175,z4,z6])],[(1,[z0,z2,z725,z4,z6]),(0,[z0,z726,z2,z3,z4,z6])],[(0,[z0,z727,z2,z3,z4,z6]),(0,[z73,z1,z2,z3,z4,z13]),(0,[z0,z249,z2,z3,z4,z42]),(0,[z728,z18,z2,z3,z4,z6]),(0,[z0,z1,z178,z4,z627,z6]),(0,[z0,z456,z2,z3,z4,z238])],[(0,[z114,z1,z2,z143,z4,z6]),(0,[z0,z2,z3,z191,z4,z6])],[(0,[z75,z1,z2,z3,z555,z6]),(0,[z157,z8,z2,z71,z4,z6]),(0,[z0,z18,z2,z3,z4,z238])],[],[(0,[z1,z30,z119,z4,z6,z13]),(0,[z27,z0,z1,z2,z3,z462]),(0,[z0,z234,z2,z3,z4,z132])]],
   [[(0,[z1,z2,z3,z4,z6,z206]),(0,[z2,z3,z4,z13,z42,z162]),(0,[z456,z2,z3,z4,z6,z13]),(0,[z8,z2,z3,z4,z6,z500]),(0,[z8,z1,z568,z3,z4,z6]),(0,[z27,z0,z3,z4,z42,z55]),(0,[z57,z18,z2,z3,z4,z127]),(0,[z0,z1,z65,z2,z3,z28])],[(0,[z0,z1,z2,z3,z4,z729]),(0,[z1,z2,z92,z714,z4,z6]),(0,[z0,z1,z3,z31,z730,z6]),(0,[z0,z1,z2,z3,z146,z132]),(0,[z0,z2,z3,z731,z4,z6])],[(0,[z0,z499,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z732]),(0,[z0,z1,z733,z3,z4,z6])],[(0,[z734,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z735,z4,z6]),(0,[z736,z1,z2,z3,z4,z6])],[(0,[z0,z737,z2,z3,z4,z6]),(0,[z217,z1,z2,z3,z4,z6]),(0,[z60,z18,z2,z3,z61,z6]),(0,[z57,z1,z2,z3,z4,z13]),(0,[z1,z2,z738,z3,z4,z6]),(0,[z739,z1,z2,z3,z4,z6]),(0,[z2,z3,z49,z191,z4,z6]),(0,[z1,z2,z3,z4,z6,z740])],[(0,[z197,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z741,z6]),(0,[z0,z2,z3,z4,z6,z742]),(0,[z1,z2,z3,z74,z4,z26])],[(0,[z96,z2,z3,z4,z220,z6]),(0,[z11,z1,z2,z3,z4,z6]),(0,[z1,z743,z2,z3,z4,z6]),(0,[z0,z2,z382,z4,z6,z277])],[(0,[z1,z2,z3,z4,z6,z744]),(0,[z0,z18,z2,z3,z4,z672]),(0,[z0,z1,z2,z3,z745,z6]),(1,[z0,z1,z2,z4,z746])],[(0,[z0,z1,z2,z3,z4,z747]),(0,[z0,z2,z3,z4,z515,z42]),(0,[z186,z2,z3,z4,z13,z42]),(0,[z748,z1,z2,z3,z4,z6]),(0,[z0,z749,z2,z3,z4,z6]),(0,[z2,z3,z4,z6,z129,z500])],[(0,[z0,z234,z179,z3,z4,z6])],[(0,[z44,z547,z2,z3,z4,z6]),(0,[z58,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z750,z4,z6]),(0,[z2,z3,z191,z4,z6,z13]),(0,[z751,z1,z2,z3,z4,z6]),(0,[z249,z2,z3,z4,z6,z42]),(0,[z752,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z61,z212]),(0,[z0,z753,z2,z3,z4,z6]),(0,[z234,z2,z3,z4,z6,z13]),(0,[z0,z100,z2,z3,z159,z6])],[(0,[z246,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z754,z4,z6])],[(0,[z14,z1,z2,z326,z4,z6]),(0,[z0,z18,z110,z2,z3,z6]),(0,[z0,z1,z110,z178,z3,z6]),(0,[z0,z755,z2,z3,z4,z6]),(0,[z448,z1,z2,z3,z130,z4]),(0,[z756,z1,z2,z3,z130,z4]),(0,[z151,z0,z1,z2,z4,z162]),(0,[z0,z568,z3,z567,z4,z6])],[(0,[z757,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z758,z6]),(0,[z1,z30,z264,z119,z4,z6]),(0,[z0,z1,z141,z119,z4,z6])],[(0,[z1,z2,z3,z759,z4,z6]),(0,[z0,z392,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z26])]],
   [[(0,[z8,z760,z2,z3,z4,z6]),(0,[z72,z0,z16,z3,z4,z6]),(0,[z761,z1,z2,z3,z4,z6]),(0,[z0,z762,z2,z3,z4,z6])],[(0,[z121,z18,z122,z3,z4,z6]),(0,[z763,z0,z2,z3,z4,z6]),(0,[z0,z568,z3,z4,z6,z42]),(0,[z0,z1,z2,z4,z764,z6])],[(0,[z0,z1,z2,z3,z765,z6]),(0,[z8,z1,z24,z3,z33,z6]),(0,[z1,z2,z3,z4,z6,z766]),(0,[z73,z0,z1,z3,z4,z55]),(0,[z58,z391,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z767])],[(0,[z0,z2,z3,z4,z684,z42]),(0,[z1,z2,z3,z252,z6,z13]),(0,[z8,z138,z2,z3,z4,z6]),(0,[z0,z103,z2,z3,z4,z6]),(0,[z0,z1,z3,z768,z4,z6]),(0,[z0,z1,z24,z583,z3,z6])],[(0,[z0,z1,z65,z2,z3,z767])],[],[(0,[z81,z2,z3,z4,z6,z449]),(0,[z0,z30,z119,z4,z6,z42]),(0,[z769,z18,z2,z3,z4,z6]),(0,[z27,z0,z1,z3,z4,z55]),(0,[z770,z1,z2,z3,z4,z6]),(0,[z151,z37,z1,z2,z4,z162])],[(0,[z1,z2,z3,z4,z108,z13]),(0,[z8,z1,z2,z3,z4,z9]),(0,[z1,z2,z3,z4,z6,z771]),(0,[z0,z772,z2,z3,z4,z6]),(0,[z0,z1,z50,z125,z3,z6]),(0,[z1,z2,z3,z773,z4,z6])],[(0,[z154,z44,z2,z3,z4,z6]),(0,[z0,z2,z774,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z775]),(0,[z0,z776,z2,z3,z4,z6]),(1,[z0,z1,z721,z4,z6]),(0,[z0,z1,z65,z2,z3,z107]),(0,[z1,z3,z175,z404,z4,z6])],[(0,[z0,z100,z2,z3,z447,z6]),(0,[z1,z2,z777,z3,z4,z6]),(0,[z0,z1,z145,z25,z3,z6]),(0,[z1,z145,z2,z3,z6,z129]),(0,[z457,z0,z3,z4,z221,z6])],[(0,[z0,z76,z2,z3,z4,z212]),(0,[z1,z2,z3,z4,z6,z778]),(0,[z166,z18,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z779]),(0,[z780,z0,z1,z2,z3,z4])],[(0,[z37,z1,z2,z3,z4,z6]),(0,[z118,z1,z2,z3,z4,z724])],[(0,[z0,z1,z2,z3,z266,z317]),(0,[z1,z2,z3,z781,z4,z6]),(0,[z0,z2,z3,z4,z6,z782])],[(0,[z0,z2,z3,z4,z6,z276]),(0,[z76,z2,z3,z4,z6,z53]),(0,[z75,z2,z3,z148,z124,z6]),(0,[z8,z2,z3,z4,z6,z534]),(0,[z157,z527,z2,z3,z4,z6])],[(1,[z1,z783,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z784]),(0,[z1,z2,z3,z4,z6,z785]),(0,[z0,z1,z2,z3,z19,z252])],[(0,[z0,z786,z2,z3,z4,z6]),(0,[z1,z2,z3,z148,z787,z6]),(0,[z15,z2,z3,z4,z13,z42]),(0,[z101,z457,z0,z2,z66,z6])]],
   [[(0,[z0,z56,z2,z3,z4,z6]),(0,[z121,z1,z35,z3,z4,z6]),(0,[z8,z2,z3,z567,z4,z6])],[(0,[z0,z1,z2,z3,z4,z788]),(0,[z0,z2,z22,z4,z17,z6]),(1,[z0,z2,z3,z4,z789]),(0,[z1,z2,z3,z225,z74,z4]),(0,[z1,z2,z3,z4,z238,z790])],[(0,[z57,z1,z2,z3,z4,z6]),(0,[z791,z0,z2,z3,z4,z6]),(0,[z142,z18,z2,z188,z4,z6]),(0,[z792,z1,z2,z3,z4,z6]),(0,[z2,z22,z3,z4,z13,z42]),(0,[z101,z8,z1,z2,z66,z6]),(0,[z197,z100,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z793,z6]),(0,[z0,z2,z3,z794,z6,z42])],[(0,[z0,z795,z2,z3,z4,z6]),(0,[z0,z1,z3,z796,z4,z6]),(0,[z8,z2,z797,z3,z4,z6]),(0,[z0,z1,z798,z3,z4,z6]),(0,[z0,z54,z2,z22,z4,z6]),(0,[z799,z1,z2,z3,z4,z6]),(0,[z101,z0,z2,z66,z6,z42]),(0,[z1,z2,z3,z4,z6,z800]),(0,[z73,z801,z1,z2,z3,z4]),(0,[z802,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z803])],[(0,[z0,z2,z3,z4,z6,z804]),(0,[z0,z2,z3,z4,z42,z305]),(0,[z0,z1,z84,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z805]),(0,[z0,z1,z3,z4,z806,z55])],[(0,[z0,z2,z725,z71,z4,z6]),(0,[z0,z2,z3,z807,z4,z6])],[(0,[z0,z2,z3,z4,z808,z6]),(0,[z499,z2,z3,z4,z6,z13]),(0,[z8,z2,z3,z4,z9,z276])],[(0,[z44,z608,z2,z3,z4,z6]),(0,[z0,z2,z3,z809,z4,z6])],[(0,[z0,z810,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z238]),(0,[z0,z18,z2,z3,z4,z687]),(0,[z0,z811,z2,z3,z4,z6])],[],[(0,[z96,z812,z2,z3,z4,z6]),(0,[z813,z2,z3,z4,z6,z13]),(0,[z0,z1,z2,z3,z814,z6])],[(0,[z43,z0,z473,z3,z4,z6]),(0,[z139,z2,z3,z4,z6,z13]),(0,[z0,z1,z815,z3,z4,z6]),(0,[z63,z0,z30,z119,z4,z6])],[(0,[z122,z2,z3,z4,z13,z42]),(0,[z0,z816,z2,z3,z4,z6]),(0,[z2,z178,z3,z4,z13,z42]),(0,[z2,z3,z4,z13,z42,z55]),(0,[z817,z1,z2,z3,z4,z6]),(0,[z27,z412,z1,z3,z4,z55]),(0,[z0,z1,z2,z3,z28,z520])],[(0,[z0,z2,z3,z353,z4,z117])],[(0,[z0,z2,z3,z4,z108,z42]),(0,[z1,z2,z3,z184,z4,z13]),(0,[z0,z56,z2,z3,z4,z42]),(0,[z0,z1,z2,z3,z818,z6]),(0,[z0,z18,z2,z3,z225,z4]),(0,[z0,z1,z30,z407,z4,z6]),(0,[z0,z1,z819,z2,z3,z6]),(0,[z0,z2,z3,z4,z6,z820]),(0,[z0,z1,z821,z3,z4,z6])],[(0,[z0,z822,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z529,z42]),(0,[z823,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z4,z6,z824]),(0,[z0,z1,z2,z3,z4,z132])]],
   [[],[(0,[z0,z825,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z613]),(0,[z1,z2,z3,z6,z13,z462]),(0,[z2,z3,z4,z6,z13,z826]),(0,[z0,z1,z2,z3,z4,z827]),(0,[z0,z1,z64,z3,z31,z26])],[(0,[z73,z0,z2,z3,z309,z4]),(0,[z0,z828,z2,z3,z4,z6]),(0,[z1,z2,z3,z829,z4,z6]),(1,[z0,z1,z2,z764,z6]),(0,[z0,z1,z50,z3,z6,z317])],[(0,[z1,z2,z3,z353,z4,z205]),(0,[z469,z2,z3,z49,z4,z6])],[(0,[z0,z1,z2,z3,z830,z6]),(0,[z32,z2,z3,z4,z13,z42]),(0,[z157,z0,z2,z437,z4,z6])],[(0,[z1,z2,z160,z4,z168,z13]),(0,[z197,z2,z22,z3,z4,z6]),(0,[z0,z1,z32,z539,z4,z6]),(0,[z0,z831,z2,z3,z4,z6]),(0,[z217,z1,z568,z3,z4,z6])],[(0,[z832,z0,z2,z3,z4,z6]),(0,[z2,z3,z4,z33,z13,z42]),(0,[z1,z833,z2,z3,z4,z6]),(0,[z0,z472,z2,z3,z225,z4])],[(0,[z1,z122,z783,z3,z4,z6]),(0,[z0,z834,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z835,z6]),(0,[z18,z2,z738,z3,z4,z6])],[(0,[z121,z2,z3,z4,z13,z42]),(0,[z0,z1,z2,z3,z836,z6]),(0,[z0,z1,z145,z2,z3,z6]),(0,[z0,z837,z2,z3,z4,z6])],[(0,[z352,z2,z3,z4,z13,z42]),(0,[z0,z1,z179,z3,z4,z6]),(0,[z1,z2,z3,z4,z838,z6])],[(0,[z1,z122,z2,z3,z4,z212]),(0,[z8,z2,z112,z3,z4,z6]),(0,[z0,z2,z3,z839,z4,z6]),(0,[z0,z18,z25,z3,z4,z80]),(0,[z0,z1,z25,z3,z404,z4])],[(0,[z840,z1,z2,z3,z4,z6]),(0,[z27,z0,z1,z2,z3,z252])],[(0,[z0,z2,z3,z841,z4,z6]),(0,[z842,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z353,z317])],[(0,[z75,z1,z2,z3,z522,z6]),(0,[z1,z226,z2,z3,z4,z13]),(0,[z0,z843,z2,z3,z4,z6]),(0,[z142,z2,z318,z188,z4,z6]),(0,[z60,z2,z3,z4,z13,z42]),(0,[z0,z1,z2,z3,z844,z6]),(0,[z116,z2,z3,z4,z6,z42]),(0,[z845,z0,z3,z4,z6,z42])],[(0,[z0,z2,z3,z725,z4,z6]),(0,[z0,z2,z3,z159,z589,z6]),(0,[z73,z0,z1,z110,z2,z3])],[(0,[z76,z812,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z13,z42]),(0,[z0,z2,z3,z745,z6,z42]),(0,[z846,z1,z2,z3,z4,z6]),(0,[z847,z1,z2,z3,z4,z6])]],
   [[(0,[z114,z1,z2,z236,z4,z6]),(0,[z89,z2,z3,z4,z13,z42]),(0,[z848,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z252,z6])],[(0,[z195,z1,z2,z3,z4,z6]),(0,[z63,z0,z2,z3,z4,z6]),(0,[z63,z0,z2,z3,z335,z4]),(0,[z457,z2,z3,z4,z205,z6]),(0,[z0,z1,z2,z160,z4,z168])],[(0,[z338,z38,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z730,z6])],[(0,[z204,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z205,z6]),(0,[z849,z1,z2,z3,z4,z6]),(0,[z0,z1,z850,z3,z4,z6]),(0,[z0,z2,z3,z19,z191,z317])],[(0,[z0,z2,z3,z4,z851,z6]),(0,[z1,z2,z3,z4,z6,z852]),(0,[z0,z1,z2,z3,z4,z853]),(0,[z1,z2,z3,z4,z6,z854])],[(0,[z0,z1,z855,z3,z4,z6]),(0,[z0,z2,z3,z4,z183,z42]),(0,[z0,z1,z2,z3,z4,z856]),(0,[z857,z1,z2,z3,z4,z6])],[(0,[z8,z1,z3,z4,z221,z6]),(0,[z0,z858,z2,z3,z4,z6])],[(0,[z104,z0,z2,z3,z4,z42]),(0,[z0,z859,z2,z3,z4,z6]),(0,[z1,z2,z3,z175,z4,z6]),(0,[z860,z1,z2,z3,z4,z6]),(0,[z0,z1,z861,z3,z4,z6]),(0,[z0,z1,z2,z125,z764,z6]),(0,[z0,z311,z2,z3,z252,z6])],[(0,[z862,z0,z2,z3,z4,z6])],[(0,[z0,z1,z863,z3,z4,z6]),(0,[z101,z1,z2,z205,z66,z6])],[(0,[z25,z2,z3,z4,z13,z42]),(0,[z1,z2,z3,z4,z864,z6]),(0,[z0,z2,z125,z146,z6,z42]),(0,[z151,z0,z1,z152,z4,z162]),(0,[z1,z2,z3,z4,z865,z6])],[(0,[z0,z18,z2,z3,z4,z673])],[(0,[z270,z2,z3,z4,z13,z42]),(0,[z0,z1,z2,z3,z866,z6]),(0,[z0,z2,z160,z4,z168,z42])],[(0,[z8,z1,z2,z3,z4,z183]),(0,[z1,z2,z3,z601,z61,z6]),(0,[z0,z100,z2,z3,z418,z6]),(0,[z2,z3,z4,z6,z42,z778])],[(0,[z44,z2,z693,z3,z4,z6]),(0,[z395,z122,z2,z3,z4,z6]),(0,[z395,z8,z2,z3,z4,z6]),(0,[z72,z2,z3,z4,z13,z42]),(0,[z0,z234,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z193,z6]),(0,[z1,z2,z3,z867,z4,z6]),(0,[z722,z1,z2,z3,z4,z6]),(0,[z0,z1,z24,z3,z730,z6]),(0,[z0,z2,z3,z868,z4,z6])],[(0,[z0,z1,z3,z4,z869,z6]),(0,[z527,z100,z2,z3,z159,z6])]],
   [[(0,[z45,z75,z2,z3,z4,z6]),(0,[z0,z870,z2,z3,z4,z6]),(0,[z8,z2,z3,z871,z4,z6]),(0,[z204,z1,z2,z3,z6,z462]),(0,[z194,z456,z2,z3,z4,z6])],[(0,[z0,z813,z2,z3,z4,z6]),(0,[z8,z200,z2,z3,z4,z6]),(0,[z101,z0,z1,z2,z353,z66]),(0,[z0,z1,z85,z3,z211,z6])],[(0,[z0,z1,z783,z3,z4,z6]),(0,[z2,z3,z4,z417,z13,z42]),(0,[z391,z2,z3,z4,z6,z13]),(0,[z194,z18,z2,z3,z4,z6])],[(0,[z195,z2,z3,z4,z6,z42])],[(0,[z0,z226,z2,z3,z4,z42]),(0,[z872,z1,z2,z3,z4,z127]),(0,[z873,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z225,z868,z4])],[(0,[z0,z1,z2,z3,z4,z212]),(0,[z60,z2,z3,z61,z6,z42]),(0,[z118,z200,z2,z3,z4,z13]),(0,[z204,z2,z3,z4,z6,z42]),(0,[z101,z0,z2,z117,z66,z6])],[(0,[z0,z1,z65,z2,z3,z353])],[(0,[z27,z0,z1,z3,z404,z4])],[],[(0,[z2,z3,z4,z80,z13,z42]),(0,[z217,z2,z3,z4,z6,z42]),(0,[z0,z1,z874,z3,z4,z6])],[(0,[z197,z2,z3,z4,z6,z42]),(0,[z875,z1,z2,z3,z4,z6])],[(0,[z876,z1,z2,z3,z4,z6]),(0,[z11,z2,z3,z4,z6,z42]),(0,[z877,z1,z2,z3,z4,z6]),(0,[z166,z456,z2,z3,z4,z6])],[(0,[z8,z1,z2,z3,z4,z340]),(0,[z1,z3,z4,z221,z6,z13]),(0,[z0,z1,z2,z3,z4,z878]),(0,[z0,z18,z2,z3,z4,z127]),(0,[z0,z1,z145,z3,z6,z55]),(0,[z101,z0,z1,z50,z3,z6])],[(0,[z0,z1,z64,z3,z31,z6]),(0,[z0,z2,z3,z879,z4,z6])],[(0,[z0,z139,z2,z3,z4,z6]),(0,[z0,z1,z64,z3,z451,z6]),(0,[z0,z1,z2,z3,z252,z168])],[(0,[z0,z18,z2,z3,z4,z108]),(0,[z1,z186,z3,z4,z6,z293]),(0,[z20,z1,z2,z4,z6,z198]),(0,[z58,z2,z3,z4,z6,z42]),(0,[z0,z880,z2,z3,z4,z6]),(0,[z1,z881,z2,z3,z4,z6])]],
   [[(0,[z30,z2,z3,z4,z13,z42]),(0,[z103,z2,z3,z4,z6,z13]),(0,[z882,z1,z2,z3,z4,z6])],[(0,[z118,z2,z3,z4,z13,z42]),(0,[z457,z8,z2,z3,z4,z6]),(0,[z246,z2,z3,z4,z6,z42]),(0,[z0,z1,z65,z3,z28,z404])],[(0,[z883,z1,z2,z3,z4,z6])],[(0,[z75,z2,z3,z4,z13,z42]),(0,[z7,z1,z2,z3,z548,z6])],[(0,[z395,z2,z3,z4,z6,z13]),(0,[z1,z3,z4,z6,z13,z884]),(0,[z157,z197,z2,z71,z4,z6]),(0,[z885,z1,z2,z3,z4,z6]),(0,[z886,z0,z1,z2,z3,z4]),(0,[z0,z887,z2,z3,z4,z6])],[(0,[z96,z270,z2,z3,z4,z6]),(0,[z8,z1,z25,z3,z4,z80]),(0,[z1,z2,z3,z4,z888,z6]),(0,[z0,z2,z3,z4,z132,z889])],[(0,[z87,z1,z97,z3,z4,z6]),(0,[z2,z3,z4,z66,z13,z42])],[(0,[z425,z76,z2,z3,z4,z6]),(0,[z890,z1,z2,z3,z4,z6]),(0,[z0,z1,z50,z3,z4,z6]),(0,[z0,z2,z3,z309,z335,z4]),(0,[z0,z1,z110,z3,z33,z6]),(0,[z0,z1,z2,z3,z4,z806]),(0,[z0,z1,z2,z3,z651,z317]),(0,[z891,z0,z2,z3,z4,z6])],[(0,[z0,z1,z30,z119,z4,z6]),(0,[z0,z3,z567,z404,z4,z6])],[(0,[z81,z2,z3,z4,z13,z42]),(0,[z0,z18,z2,z3,z4,z542]),(0,[z0,z1,z2,z3,z4,z892]),(0,[z0,z1,z85,z3,z252,z6]),(0,[z1,z2,z3,z4,z6,z893])],[(0,[z57,z1,z2,z3,z4,z9]),(0,[z0,z18,z2,z3,z4,z789]),(0,[z0,z1,z30,z193,z119,z6]),(0,[z0,z1,z2,z3,z894,z4]),(0,[z0,z1,z65,z2,z3,z252])],[(0,[z0,z2,z3,z4,z124,z6]),(0,[z895,z0,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z252,z6]),(0,[z896,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z211,z6]),(0,[z0,z30,z309,z119,z4,z6])],[(0,[z75,z388,z2,z3,z148,z6]),(0,[z0,z897,z2,z3,z4,z6])],[(0,[z38,z2,z3,z4,z6,z212]),(0,[z1,z2,z3,z898,z4,z6]),(0,[z0,z2,z3,z252,z6,z42]),(0,[z899,z1,z2,z3,z4,z6])],[(0,[z43,z16,z3,z4,z6,z13]),(0,[z8,z47,z2,z3,z4,z6]),(0,[z0,z89,z15,z3,z4,z6]),(0,[z21,z0,z2,z3,z83,z6]),(0,[z0,z2,z3,z174,z83,z6]),(0,[z0,z2,z3,z4,z6,z900]),(0,[z366,z1,z30,z119,z4,z6]),(0,[z0,z2,z3,z901,z4,z6])],[(0,[z902,z0,z2,z3,z4,z6]),(0,[z0,z903,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z904]),(0,[z2,z3,z4,z205,z6,z42]),(0,[z905,z1,z2,z3,z4,z6]),(0,[z906,z1,z2,z3,z4,z6])]],
   [[(0,[z1,z2,z3,z353,z4,z13]),(0,[z37,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z907,z6])],[(0,[z295,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z908]),(0,[z2,z3,z4,z6,z13,z534])],[(0,[z0,z100,z2,z3,z4,z212]),(0,[z1,z909,z2,z3,z4,z6]),(0,[z910,z1,z2,z3,z4,z6]),(0,[z0,z311,z2,z3,z211,z6])],[(0,[z0,z911,z2,z3,z4,z6]),(0,[z2,z3,z4,z13,z13,z42]),(0,[z0,z3,z4,z221,z6,z42]),(0,[z912,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z74,z4,z6]),(0,[z2,z3,z148,z4,z13,z42]),(1,[z1,z2,z3,z4,z724]),(0,[z43,z0,z630,z3,z4,z6]),(0,[z204,z2,z3,z4,z6,z500]),(0,[z0,z1,z913,z3,z4,z6])],[(0,[z1,z122,z3,z4,z6,z293]),(0,[z1,z2,z3,z506,z148,z6]),(0,[z43,z2,z3,z4,z13,z42]),(0,[z1,z914,z3,z4,z6,z13])],[(0,[z1,z2,z3,z4,z6,z294]),(0,[z18,z2,z3,z4,z205,z6]),(0,[z18,z2,z3,z4,z6,z206]),(0,[z0,z1,z2,z3,z915,z4]),(0,[z0,z916,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z238,z917])],[(0,[z57,z2,z3,z4,z6,z42])],[(0,[z0,z1,z2,z3,z4,z918]),(0,[z2,z3,z4,z6,z13,z42]),(0,[z43,z0,z798,z3,z4,z6]),(0,[z0,z1,z2,z3,z919,z4]),(0,[z920,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z6,z13]),(0,[z812,z38,z2,z3,z4,z6]),(0,[z921,z0,z2,z3,z130,z4])],[(0,[z43,z0,z16,z3,z4,z6]),(0,[z151,z246,z1,z2,z4,z162]),(0,[z0,z1,z568,z3,z6,z317])],[(0,[z0,z922,z2,z3,z4,z6]),(0,[z8,z1,z110,z2,z3,z6]),(0,[z157,z0,z2,z599,z4,z6]),(0,[z0,z18,z2,z3,z4,z273]),(0,[z0,z1,z25,z3,z4,z806])],[(0,[z1,z2,z3,z4,z6,z923]),(0,[z924,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z925]),(0,[z0,z138,z145,z2,z3,z6])],[(0,[z0,z926,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z927]),(0,[z0,z2,z3,z928,z4,z6]),(0,[z0,z1,z84,z3,z4,z238]),(0,[z929,z0,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6]),(0,[z2,z160,z3,z4,z13,z42]),(0,[z1,z2,z3,z930,z4,z6]),(0,[z0,z1,z2,z3,z335,z4]),(0,[z931,z1,z2,z3,z4,z6])],[(0,[z527,z1,z2,z3,z4,z6]),(0,[z87,z395,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z932,z6]),(0,[z142,z1,z2,z326,z4,z6]),(0,[z1,z2,z3,z4,z471,z13]),(0,[z327,z1,z2,z3,z4,z26]),(0,[z1,z25,z3,z4,z80,z129])]],
   [[(0,[z1,z2,z3,z4,z6,z933]),(0,[z0,z934,z2,z3,z4,z6]),(0,[z1,z2,z3,z19,z49,z317])],[],[(0,[z935,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z164,z4,z42]),(0,[z0,z1,z2,z160,z422,z4])],[(0,[z0,z1,z936,z2,z3,z6]),(0,[z0,z18,z2,z3,z19,z317]),(0,[z0,z937,z2,z3,z4,z6])],[(0,[z366,z1,z2,z3,z4,z6]),(0,[z75,z18,z2,z3,z148,z6]),(0,[z1,z110,z2,z3,z6,z13]),(0,[z0,z1,z2,z3,z938,z6]),(0,[z939,z2,z3,z4,z6,z42]),(0,[z0,z2,z3,z4,z940,z6]),(0,[z366,z1,z2,z3,z335,z4])],[(0,[z0,z2,z22,z3,z4,z212]),(0,[z75,z2,z3,z148,z6,z42]),(0,[z941,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z942]),(0,[z1,z2,z3,z4,z13,z26]),(0,[z0,z391,z2,z3,z4,z6]),(0,[z457,z0,z2,z3,z353,z4]),(0,[z592,z0,z1,z2,z4,z162])],[(0,[z943,z0,z1,z2,z3,z4]),(0,[z0,z2,z3,z944,z4,z6]),(0,[z204,z138,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z945,z4]),(0,[z946,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z353,z4]),(0,[z0,z2,z160,z4,z168,z534])],[(0,[z2,z3,z4,z13,z42,z237]),(0,[z41,z2,z3,z4,z13,z42]),(0,[z947,z1,z2,z3,z4,z6]),(0,[z632,z0,z2,z3,z4,z42]),(0,[z448,z1,z50,z3,z4,z6]),(0,[z0,z1,z3,z353,z4,z221]),(0,[z948,z0,z2,z3,z4,z6])],[(0,[z8,z1,z2,z3,z4,z108]),(0,[z44,z226,z2,z3,z4,z6]),(1,[z1,z2,z714,z4,z6]),(0,[z0,z100,z2,z3,z814,z6]),(0,[z0,z949,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z6,z462]),(0,[z151,z0,z1,z2,z4,z297])],[(0,[z0,z2,z3,z4,z6,z826]),(0,[z60,z1,z2,z3,z787,z6]),(0,[z0,z950,z2,z3,z4,z6]),(0,[z0,z1,z951,z3,z4,z6]),(0,[z12,z249,z2,z3,z4,z42]),(0,[z1,z2,z3,z4,z6,z952])],[(0,[z0,z1,z2,z3,z4,z953]),(0,[z27,z2,z3,z4,z13,z42]),(0,[z347,z0,z2,z71,z4,z6]),(0,[z0,z2,z3,z4,z6,z954])],[(0,[z1,z3,z4,z6,z13,z955]),(0,[z0,z1,z2,z3,z6,z956])],[(0,[z2,z3,z71,z4,z13,z42]),(0,[z1,z2,z3,z4,z266,z13]),(0,[z27,z1,z3,z4,z13,z55]),(0,[z0,z2,z3,z4,z26,z900]),(0,[z195,z2,z3,z4,z6,z534]),(0,[z0,z139,z568,z3,z4,z6])]],
   [[],[(0,[z0,z2,z3,z957,z4,z6])],[(0,[z44,z248,z2,z3,z4,z6]),(0,[z958,z1,z2,z3,z4,z6]),(0,[z0,z1,z179,z3,z4,z238])],[],[(0,[z1,z2,z3,z4,z13,z98]),(0,[z8,z18,z2,z3,z4,z13]),(0,[z0,z1,z24,z3,z578,z6]),(0,[z0,z1,z64,z3,z730,z6])],[(0,[z0,z1,z959,z3,z4,z6]),(0,[z0,z1,z2,z3,z794,z6]),(0,[z0,z18,z2,z125,z146,z6]),(0,[z0,z1,z2,z3,z591,z317])],[(0,[z121,z122,z3,z4,z6,z42]),(0,[z8,z1,z2,z3,z211,z6]),(0,[z101,z0,z234,z2,z66,z6]),(0,[z960,z0,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z6,z961]),(0,[z2,z3,z4,z6,z13,z500]),(0,[z0,z962,z2,z3,z4,z6]),(0,[z0,z2,z3,z225,z396,z4]),(0,[z0,z963,z2,z3,z4,z6])],[(0,[z964,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z341]),(0,[z965,z1,z2,z3,z225,z4]),(0,[z0,z1,z2,z3,z252,z162]),(0,[z217,z2,z3,z567,z4,z6])],[(0,[z114,z1,z2,z714,z4,z6]),(0,[z8,z2,z3,z4,z9,z42])],[(0,[z0,z15,z477,z3,z4,z6]),(0,[z75,z1,z2,z3,z548,z6]),(0,[z8,z388,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z117,z6])],[(0,[z2,z3,z4,z127,z13,z42]),(0,[z73,z0,z18,z2,z3,z4]),(0,[z0,z1,z145,z25,z3,z80])],[(0,[z0,z1,z2,z3,z4,z966]),(0,[z8,z1,z2,z3,z225,z4]),(0,[z527,z100,z2,z3,z4,z6]),(0,[z0,z1,z65,z2,z3,z377])],[(0,[z8,z1,z2,z3,z4,z515]),(0,[z123,z1,z2,z3,z223,z6]),(0,[z8,z2,z3,z396,z4,z6]),(0,[z0,z18,z3,z404,z4,z6])],[],[(0,[z0,z967,z2,z3,z4,z6]),(0,[z968,z1,z2,z3,z4,z6])]],
   [[(0,[z142,z1,z2,z59,z4,z6]),(0,[z448,z1,z2,z3,z4,z6]),(0,[z756,z1,z2,z3,z4,z6]),(0,[z43,z0,z288,z3,z4,z6]),(0,[z0,z1,z969,z3,z4,z6])],[(0,[z0,z970,z2,z3,z4,z6])],[(0,[z412,z1,z2,z3,z4,z6]),(0,[z0,z971,z2,z3,z4,z6])],[(0,[z0,z972,z2,z3,z4,z6]),(0,[z101,z0,z1,z50,z66,z6]),(0,[z0,z469,z2,z3,z19,z317])],[(0,[z1,z2,z3,z787,z61,z6]),(0,[z1,z2,z3,z335,z4,z13]),(0,[z1,z179,z3,z4,z6,z13]),(0,[z0,z1,z30,z110,z119,z6])],[(0,[z1,z3,z404,z4,z6,z13]),(0,[z366,z63,z2,z3,z4,z6]),(0,[z1,z110,z2,z3,z264,z6]),(0,[z0,z1,z25,z3,z4,z588]),(0,[z0,z973,z2,z3,z4,z6]),(0,[z0,z1,z974,z3,z4,z6])],[(0,[z0,z2,z3,z4,z266,z42])],[(0,[z18,z2,z3,z74,z4,z6]),(0,[z0,z234,z2,z3,z4,z238])],[(0,[z0,z1,z2,z3,z4,z724]),(0,[z246,z1,z2,z3,z252,z6])],[(0,[z975,z8,z2,z3,z4,z6]),(0,[z18,z2,z3,z4,z6,z294]),(0,[z58,z47,z2,z3,z4,z6]),(0,[z1,z2,z3,z976,z130,z4]),(0,[z151,z0,z1,z2,z252,z162])],[(0,[z1,z2,z3,z215,z61,z6]),(0,[z1,z64,z3,z31,z6,z13]),(0,[z0,z2,z3,z309,z4,z6]),(0,[z0,z2,z3,z977,z4,z6]),(0,[z1,z2,z3,z4,z6,z978])],[(0,[z327,z1,z2,z3,z4,z6]),(0,[z87,z97,z3,z4,z6,z42]),(0,[z87,z2,z3,z4,z13,z42]),(0,[z101,z0,z456,z2,z66,z6]),(0,[z0,z392,z2,z3,z252,z6]),(0,[z0,z1,z2,z3,z28,z767])],[(0,[z1,z32,z178,z4,z6,z13])],[],[(0,[z0,z2,z3,z4,z408,z42]),(0,[z1,z2,z3,z4,z127,z13]),(0,[z8,z1,z2,z3,z19,z317])],[(0,[z527,z2,z22,z3,z4,z6]),(0,[z0,z1,z568,z3,z4,z6]),(0,[z0,z979,z2,z3,z4,z6]),(0,[z980,z1,z2,z3,z4,z6])]],
   [[(0,[z44,z115,z2,z3,z4,z6]),(0,[z0,z2,z3,z981,z4,z6]),(0,[z2,z3,z4,z13,z42,z285]),(0,[z8,z456,z2,z3,z4,z6]),(0,[z0,z971,z2,z3,z4,z42]),(0,[z249,z1,z2,z3,z4,z127]),(0,[z0,z18,z85,z3,z4,z6]),(0,[z0,z982,z2,z3,z4,z6]),(0,[z366,z2,z3,z309,z4,z6]),(0,[z0,z2,z3,z983,z4,z6])],[(0,[z388,z2,z92,z3,z4,z6]),(0,[z1,z65,z2,z3,z28,z13]),(0,[z984,z1,z2,z3,z4,z6]),(0,[z0,z985,z2,z3,z4,z6])],[(0,[z1,z122,z603,z3,z4,z6]),(0,[z75,z1,z2,z3,z787,z6]),(0,[z8,z18,z2,z3,z4,z6]),(0,[z448,z2,z3,z4,z6,z42])],[(0,[z8,z1,z2,z3,z353,z4]),(0,[z0,z1,z986,z3,z4,z6]),(0,[z987,z1,z2,z3,z4,z6])],[(0,[z0,z1,z3,z4,z988,z6]),(0,[z73,z0,z1,z30,z119,z4])],[(0,[z989,z1,z2,z3,z4,z6])],[(0,[z0,z990,z2,z3,z4,z6]),(0,[z0,z991,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z690,z42]),(0,[z0,z1,z141,z24,z3,z6]),(0,[z37,z1,z2,z3,z252,z6]),(0,[z0,z311,z85,z3,z4,z6])],[(0,[z0,z633,z2,z3,z348,z6]),(0,[z0,z1,z2,z764,z66,z6])],[(0,[z8,z311,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z992,z6]),(0,[z2,z267,z3,z4,z6,z42]),(0,[z993,z1,z2,z3,z4,z6])],[(0,[z2,z3,z396,z4,z6,z13]),(0,[z457,z2,z3,z4,z6,z13]),(0,[z8,z472,z2,z3,z4,z6]),(0,[z1,z2,z3,z994,z4,z6]),(0,[z0,z2,z3,z4,z814,z6]),(0,[z0,z1,z2,z3,z995,z6]),(0,[z0,z1,z2,z3,z353,z252]),(0,[z0,z1,z2,z3,z4,z746])],[(0,[z996,z0,z2,z3,z4,z6])],[(0,[z425,z1,z2,z3,z4,z212]),(0,[z8,z1,z2,z3,z193,z6]),(0,[z0,z3,z404,z4,z6,z42])],[(0,[z0,z1,z2,z3,z997,z6]),(0,[z338,z1,z2,z3,z4,z13]),(0,[z18,z2,z3,z175,z4,z6])],[(0,[z0,z1,z2,z714,z4,z6]),(0,[z75,z388,z2,z3,z4,z6]),(0,[z157,z0,z2,z99,z4,z6])],[(0,[z0,z760,z2,z3,z4,z6]),(0,[z998,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z6,z42,z462])]],
   [[(0,[z87,z112,z97,z3,z4,z6]),(0,[z1,z2,z3,z999,z4,z6]),(0,[z2,z3,z4,z9,z13,z42]),(0,[z8,z18,z2,z3,z4,z42]),(0,[z8,z1,z2,z125,z146,z6]),(0,[z73,z0,z1,z25,z3,z4]),(0,[z0,z1,z25,z152,z3,z4]),(0,[z0,z1,z152,z3,z211,z6])],[(0,[z114,z1,z2,z92,z4,z6]),(0,[z0,z2,z3,z1000,z4,z6]),(0,[z1,z2,z3,z4,z6,z724]),(0,[z0,z64,z3,z31,z6,z42]),(0,[z0,z1,z24,z3,z33,z6])],[(0,[z1,z2,z3,z1001,z4,z6])],[(0,[z96,z76,z2,z3,z4,z6]),(0,[z0,z1002,z2,z3,z4,z6]),(0,[z2,z3,z4,z13,z42,z328]),(0,[z0,z2,z3,z4,z6,z1003]),(0,[z27,z58,z1,z3,z4,z55])],[(0,[z0,z1004,z2,z3,z4,z6]),(0,[z166,z234,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z66,z132]),(0,[z0,z2,z3,z130,z4,z117])],[(0,[z0,z1,z2,z3,z1005,z6]),(0,[z0,z1,z1006,z3,z4,z6]),(0,[z392,z2,z3,z4,z6,z13])],[(0,[z0,z1007,z2,z3,z4,z6]),(0,[z1,z2,z3,z1008,z4,z6]),(0,[z1,z2,z3,z225,z4,z13]),(0,[z295,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z1009,z6]),(0,[z1,z2,z3,z1008,z335,z4])],[(0,[z425,z1,z2,z3,z4,z13]),(0,[z0,z2,z3,z4,z340,z42]),(0,[z0,z1,z110,z2,z3,z335]),(0,[z0,z1010,z2,z3,z4,z26]),(0,[z101,z194,z1,z2,z66,z6])],[(0,[z0,z1011,z2,z3,z4,z6]),(0,[z2,z3,z4,z13,z337,z42]),(0,[z8,z1,z3,z404,z4,z6]),(0,[z0,z65,z2,z3,z28,z42])],[(0,[z921,z0,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z132,z1012]),(0,[z1,z50,z3,z4,z205,z6])],[(0,[z0,z2,z3,z353,z4,z42]),(0,[z73,z1,z2,z3,z264,z4]),(0,[z0,z2,z3,z1013,z4,z6]),(0,[z0,z1,z2,z3,z767,z19])],[(0,[z0,z1,z2,z3,z4,z1014]),(0,[z1,z1015,z2,z3,z4,z6]),(0,[z0,z2,z3,z1016,z4,z6]),(0,[z1,z2,z3,z4,z6,z1017]),(0,[z448,z457,z2,z3,z4,z6])],[(0,[z0,z1018,z2,z3,z4,z6]),(0,[z1,z2,z3,z1019,z4,z6]),(0,[z151,z8,z1,z2,z4,z162]),(0,[z0,z2,z3,z4,z6,z534]),(0,[z2,z3,z4,z6,z294,z42]),(0,[z0,z1,z2,z3,z1020,z4])],[(0,[z371,z1,z97,z3,z4,z6]),(0,[z757,z8,z2,z3,z4,z6]),(0,[z327,z1,z64,z3,z31,z6])],[(0,[z562,z93,z2,z3,z4,z6])],[(0,[z371,z2,z3,z4,z13,z42]),(0,[z1021,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z567,z4,z6]),(0,[z0,z299,z2,z3,z181,z6]),(0,[z0,z1022,z2,z3,z4,z6])]],
   [[(0,[z371,z1,z3,z4,z6,z237]),(0,[z1,z2,z1023,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1024])],[(0,[z75,z1,z2,z3,z177,z6]),(0,[z142,z2,z188,z4,z6,z42]),(0,[z21,z2,z3,z83,z6,z13]),(0,[z197,z2,z3,z4,z83,z6]),(0,[z0,z1025,z2,z3,z4,z6]),(0,[z101,z0,z1,z2,z66,z132]),(0,[z1,z2,z3,z1026,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1027]),(0,[z0,z1,z2,z3,z1028,z6]),(0,[z1,z2,z3,z148,z199,z6]),(0,[z60,z1,z2,z3,z223,z6]),(0,[z8,z469,z2,z3,z4,z6]),(0,[z0,z2,z797,z3,z4,z6]),(0,[z0,z189,z2,z344,z4,z6]),(0,[z723,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1029]),(0,[z0,z1,z25,z3,z4,z107]),(0,[z194,z1,z84,z3,z4,z6]),(0,[z1030,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z1031,z4,z6])],[(0,[z0,z2,z3,z4,z6,z42]),(0,[z2,z3,z4,z13,z42,z42]),(0,[z0,z1,z30,z335,z119,z4]),(0,[z0,z2,z3,z1032,z4,z6]),(0,[z1,z2,z3,z1033,z4,z6]),(0,[z246,z1,z2,z3,z211,z6])],[(0,[z0,z1,z2,z3,z4,z1034]),(0,[z0,z1,z2,z3,z4,z1035]),(0,[z1036,z1,z2,z3,z4,z6]),(0,[z527,z2,z3,z4,z6,z42]),(0,[z1037,z0,z2,z3,z4,z6]),(0,[z1,z2,z3,z1038,z4,z6]),(0,[z0,z2,z3,z4,z6,z1039]),(0,[z151,z0,z1,z2,z211,z162])],[(0,[z96,z1,z2,z3,z4,z212]),(0,[z200,z2,z3,z4,z6,z13]),(0,[z1,z2,z3,z211,z6,z13]),(0,[z81,z0,z2,z3,z4,z42]),(0,[z27,z8,z1,z3,z4,z55]),(0,[z728,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z1040,z4,z6]),(0,[z0,z749,z2,z3,z225,z4]),(0,[z1041,z1,z2,z3,z4,z6])],[(0,[z2,z3,z4,z13,z42,z426]),(0,[z1042,z1,z2,z3,z4,z6]),(0,[z101,z0,z1,z179,z66,z6]),(0,[z0,z392,z2,z3,z211,z6])],[(0,[z299,z2,z3,z4,z13,z42]),(0,[z0,z2,z3,z1043,z4,z6]),(0,[z0,z1,z2,z3,z4,z238])],[(0,[z1044,z2,z3,z4,z6,z13]),(0,[z0,z56,z2,z3,z4,z127]),(0,[z0,z89,z465,z3,z4,z6]),(0,[z0,z100,z2,z3,z348,z6]),(0,[z1045,z1,z2,z3,z4,z6]),(0,[z0,z1,z152,z3,z252,z6])],[(0,[z0,z1,z2,z3,z1046,z6]),(0,[z0,z1,z2,z3,z4,z1047]),(0,[z709,z0,z2,z3,z4,z6]),(0,[z2,z3,z4,z13,z42,z317]),(0,[z1048,z1,z2,z3,z4,z6]),(0,[z366,z2,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z4,z1049]),(0,[z204,z1,z25,z3,z4,z80])],[(0,[z45,z0,z2,z3,z4,z6]),(0,[z1,z610,z2,z3,z4,z13]),(0,[z101,z0,z1,z2,z130,z66])],[(0,[z0,z56,z2,z3,z4,z108]),(0,[z8,z1,z85,z3,z4,z6]),(0,[z157,z0,z2,z725,z4,z6]),(0,[z249,z18,z2,z3,z4,z6]),(0,[z2,z3,z49,z4,z6,z42]),(0,[z27,z0,z1,z3,z4,z806])],[(0,[z20,z1,z2,z188,z4,z6]),(0,[z0,z1,z2,z3,z1050,z6]),(0,[z101,z0,z18,z2,z66,z6]),(0,[z0,z2,z3,z4,z6,z1051])],[(0,[z0,z1,z1052,z3,z4,z6]),(0,[z0,z2,z3,z225,z4,z42]),(0,[z2,z3,z4,z6,z206,z42]),(0,[z0,z1,z64,z3,z6,z588]),(0,[z0,z2,z3,z396,z4,z26]),(0,[z0,z2,z3,z4,z6,z1053]),(0,[z166,z1,z84,z3,z4,z6]),(0,[z194,z1,z2,z3,z4,z132])],[(0,[z60,z1,z2,z3,z61,z6]),(0,[z2,z3,z4,z13,z42,z449]),(0,[z0,z1,z2,z3,z1054,z4]),(0,[z1055,z1,z2,z3,z4,z6]),(0,[z0,z110,z2,z3,z6,z42]),(0,[z18,z2,z3,z4,z127,z294]),(0,[z1056,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z767,z4])],[(0,[z44,z2,z3,z4,z6,z449]),(0,[z1,z2,z3,z4,z13,z323]),(0,[z73,z0,z1,z2,z3,z4]),(0,[z0,z1,z3,z225,z4,z55]),(0,[z0,z1,z2,z3,z4,z1057]),(0,[z0,z65,z2,z3,z28,z567])]],
   [[(0,[z0,z1,z2,z1058,z4,z6]),(0,[z1,z2,z3,z4,z6,z1059])],[(0,[z0,z2,z3,z1060,z4,z6]),(0,[z388,z2,z3,z4,z61,z6]),(0,[z18,z2,z3,z4,z127,z13]),(0,[z0,z1,z3,z730,z4,z6]),(0,[z1,z2,z3,z1061,z4,z6])],[(0,[z0,z200,z2,z3,z4,z13]),(0,[z1,z2,z3,z1062,z4,z6]),(0,[z37,z1,z2,z3,z211,z6])],[(0,[z0,z18,z65,z2,z3,z28]),(1,[z0,z1,z3,z730,z6]),(0,[z1063,z1,z2,z3,z4,z6])],[(0,[z44,z38,z2,z3,z4,z108]),(0,[z1,z152,z3,z4,z6,z13]),(0,[z1064,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z1065,z4,z6])],[(0,[z0,z1,z2,z3,z764,z6])],[(0,[z270,z2,z3,z4,z6,z53]),(0,[z101,z1,z2,z66,z6,z13]),(0,[z0,z2,z3,z4,z835,z6]),(0,[z12,z0,z2,z3,z4,z789])],[(0,[z0,z1,z2,z3,z1066,z6]),(0,[z0,z2,z3,z181,z159,z6]),(0,[z0,z110,z2,z3,z309,z6]),(0,[z194,z1,z179,z3,z4,z6])],[(0,[z197,z18,z2,z3,z4,z6]),(0,[z166,z1,z2,z3,z4,z132])],[(0,[z0,z1,z2,z3,z4,z1067]),(0,[z0,z2,z112,z3,z4,z6]),(0,[z0,z1,z1068,z3,z4,z6]),(0,[z8,z2,z3,z318,z4,z6]),(0,[z2,z3,z264,z4,z6,z42]),(0,[z0,z2,z3,z1069,z4,z6])],[(0,[z0,z1070,z2,z3,z4,z6]),(0,[z0,z971,z2,z3,z4,z9]),(0,[z21,z0,z2,z3,z384,z6]),(0,[z1071,z1,z2,z3,z4,z6])],[(0,[z121,z1,z122,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1072]),(0,[z1073,z1,z2,z3,z4,z6]),(0,[z0,z1074,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1075,z6]),(0,[z0,z2,z3,z211,z6,z42]),(0,[z0,z1,z32,z331,z4,z6]),(0,[z138,z2,z3,z4,z6,z129])],[(0,[z43,z0,z2,z3,z4,z212]),(0,[z12,z8,z2,z3,z4,z42]),(0,[z63,z0,z110,z2,z3,z6]),(0,[z412,z391,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z13,z42]),(0,[z1,z2,z3,z4,z6,z1076])],[(0,[z18,z2,z3,z4,z6,z13]),(0,[z1077,z1,z2,z3,z4,z6]),(0,[z1,z1078,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1079,z6]),(0,[z246,z18,z2,z3,z4,z6])]],
   [[(0,[z60,z1,z2,z3,z487,z6]),(0,[z1080,z1,z2,z3,z4,z6]),(0,[z769,z1,z2,z3,z4,z6]),(0,[z1081,z1,z2,z3,z4,z6])],[(0,[z0,z1,z1082,z3,z4,z6]),(1,[z200,z2,z3,z4,z13]),(0,[z0,z2,z3,z611,z4,z42]),(0,[z0,z1,z3,z1083,z4,z6]),(0,[z1084,z1,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z6,z500]),(0,[z0,z3,z4,z6,z42,z884]),(0,[z166,z1,z179,z3,z4,z6]),(0,[z0,z1085,z2,z3,z4,z6]),(0,[z101,z0,z1,z2,z764,z6])],[(0,[z0,z1,z2,z3,z4,z1086]),(0,[z0,z1010,z2,z3,z4,z6]),(0,[z0,z1,z2,z1087,z4,z6])],[(0,[z44,z502,z2,z3,z4,z6]),(0,[z0,z1088,z2,z3,z4,z6])],[(0,[z76,z2,z3,z4,z78,z6]),(0,[z2,z382,z3,z4,z13,z42]),(0,[z43,z267,z16,z3,z4,z6]),(0,[z73,z0,z2,z3,z4,z42]),(0,[z0,z1,z3,z4,z221,z6])],[(0,[z0,z1,z2,z3,z1089,z4]),(0,[z24,z2,z3,z4,z13,z42]),(0,[z1,z2,z3,z353,z1038,z4]),(0,[z1090,z1,z2,z3,z4,z6])],[(0,[z0,z1091,z2,z3,z4,z6]),(0,[z1,z200,z2,z3,z4,z13]),(0,[z2,z3,z4,z168,z13,z42]),(0,[z412,z2,z3,z4,z6,z42])],[],[(0,[z118,z18,z2,z3,z4,z13]),(0,[z2,z3,z506,z4,z13,z42])],[(0,[z8,z18,z2,z3,z4,z9])],[(0,[z142,z1,z2,z3,z4,z212]),(0,[z1092,z2,z3,z4,z6,z13]),(0,[z157,z0,z2,z71,z4,z6]),(0,[z0,z152,z3,z4,z6,z42]),(0,[z91,z270,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1093]),(0,[z0,z1,z2,z125,z590,z6])],[(0,[z1,z2,z3,z4,z212,z13]),(0,[z194,z234,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1094]),(1,[z2,z3,z4,z13,z42]),(0,[z1,z2,z3,z1095,z4,z6]),(0,[z1096,z1,z2,z3,z4,z6]),(0,[z0,z1097,z2,z3,z4,z6])],[(0,[z114,z2,z92,z4,z6,z42]),(0,[z1098,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z335,z4,z42]),(0,[z0,z179,z3,z4,z6,z42]),(0,[z37,z18,z2,z3,z4,z6])],[(0,[z87,z1,z445,z3,z4,z6]),(0,[z100,z2,z3,z159,z6,z13]),(0,[z1,z50,z3,z4,z6,z13]),(0,[z0,z2,z3,z871,z4,z6]),(0,[z1,z2,z1099,z3,z4,z6]),(0,[z1100,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z200,z2,z3,z4,z6]),(0,[z845,z1,z3,z4,z6,z13]),(0,[z63,z8,z2,z3,z4,z6]),(1,[z0,z798,z3,z4,z6]),(0,[z327,z2,z3,z4,z6,z42]),(0,[z0,z1101,z2,z3,z4,z6])],[(0,[z1102,z1,z2,z3,z4,z6]),(0,[z151,z0,z392,z2,z4,z162])],[(0,[z38,z2,z3,z4,z13,z42]),(0,[z0,z2,z3,z4,z6,z1103])],[(0,[z845,z0,z1,z3,z4,z6]),(0,[z0,z1104,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z13,z42])],[(0,[z2,z3,z159,z4,z13,z42]),(0,[z1,z2,z3,z601,z6,z426]),(0,[z1105,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z4,z6,z1106])],[(0,[z0,z1107,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z13,z423]),(0,[z0,z138,z2,z3,z4,z6])],[(0,[z0,z1,z1108,z3,z4,z6]),(0,[z1,z2,z239,z4,z6,z417]),(0,[z0,z32,z178,z4,z6,z42]),(0,[z1,z2,z3,z1109,z4,z6])],[(1,[z0,z2,z3,z814,z6]),(0,[z0,z18,z84,z3,z4,z6]),(0,[z73,z0,z1110,z2,z3,z4])],[(0,[z0,z1,z2,z3,z1111,z6]),(0,[z0,z1,z2,z3,z193,z335]),(0,[z2,z3,z4,z117,z205,z6])],[(1,[z1,z2,z3,z787,z6]),(0,[z0,z1,z2,z3,z1112,z6]),(0,[z151,z0,z1,z2,z358,z4])],[(0,[z104,z1,z2,z3,z4,z13]),(0,[z0,z2,z3,z4,z600,z42]),(0,[z303,z0,z2,z99,z4,z6])],[(0,[z0,z1,z110,z25,z3,z6])],[(0,[z0,z2,z3,z1113,z4,z6]),(0,[z1114,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1115,z4]),(0,[z8,z1,z2,z3,z4,z529]),(0,[z114,z2,z3,z4,z13,z42]),(0,[z2,z3,z601,z4,z13,z42]),(0,[z1,z2,z3,z1116,z4,z6]),(0,[z0,z2,z3,z4,z6,z1117]),(0,[z151,z0,z1,z85,z4,z162])],[(0,[z1118,z1,z2,z3,z4,z6]),(0,[z0,z1119,z2,z3,z4,z6]),(0,[z1,z2,z3,z130,z4,z205])],[(0,[z0,z1,z1120,z3,z4,z6]),(0,[z0,z1,z1121,z2,z3,z6]),(0,[z116,z18,z2,z3,z4,z6]),(0,[z0,z1122,z2,z3,z4,z6]),(0,[z151,z0,z1,z2,z4,z746])],[(0,[z1123,z1,z2,z3,z4,z6]),(0,[z1124,z0,z2,z3,z4,z6]),(0,[z457,z0,z2,z3,z130,z4])]],
   [[(0,[z1,z2,z3,z4,z52,z13]),(0,[z0,z1125,z2,z3,z4,z6]),(0,[z8,z499,z2,z3,z4,z6]),(0,[z1,z2,z3,z1126,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1127]),(0,[z1128,z1,z2,z3,z4,z6]),(0,[z0,z18,z32,z178,z4,z6]),(0,[z0,z18,z2,z3,z130,z4])],[(0,[z0,z1129,z2,z3,z4,z6]),(0,[z1130,z1,z2,z3,z4,z6]),(0,[z0,z138,z2,z3,z6,z462]),(0,[z993,z1,z2,z3,z4,z238]),(0,[z1131,z1,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z212,z42]),(0,[z0,z1,z1132,z3,z4,z6]),(0,[z1,z2,z3,z1028,z6,z13]),(0,[z1,z2,z3,z1133,z4,z6]),(0,[z0,z1134,z2,z3,z4,z6]),(0,[z0,z1,z25,z3,z80,z462])],[(0,[z76,z2,z3,z196,z4,z6]),(0,[z1135,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z42,z26]),(0,[z1,z64,z3,z31,z74,z6]),(0,[z0,z1,z25,z3,z4,z80]),(0,[z0,z1136,z2,z3,z4,z6])],[(0,[z0,z1,z24,z2,z3,z26]),(0,[z0,z1,z2,z160,z623,z4])],[(0,[z101,z0,z1,z221,z66,z6])],[(0,[z1,z2,z3,z4,z263,z6]),(0,[z1,z2,z3,z264,z4,z6]),(0,[z0,z1,z1137,z3,z4,z6]),(0,[z311,z2,z3,z4,z6,z13]),(0,[z1,z93,z2,z3,z4,z13]),(0,[z1,z2,z3,z264,z335,z4]),(0,[z448,z1,z3,z4,z221,z6])],[(0,[z1,z2,z3,z4,z6,z1138]),(0,[z0,z1,z2,z3,z4,z1139]),(0,[z0,z1,z3,z730,z33,z6]),(0,[z0,z1,z64,z2,z3,z26]),(0,[z1140,z1,z2,z3,z4,z132]),(0,[z1141,z0,z2,z3,z4,z6]),(0,[z246,z1,z85,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1142,z6]),(0,[z8,z1,z2,z3,z4,z453]),(0,[z472,z2,z3,z74,z4,z6]),(0,[z1143,z0,z2,z3,z4,z6]),(0,[z2,z3,z4,z6,z206,z534])],[(0,[z54,z2,z3,z4,z13,z42]),(0,[z2,z3,z4,z13,z42,z428]),(0,[z1,z2,z3,z4,z1144,z6]),(0,[z1145,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z252,z6]),(0,[z1146,z1,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z6,z1147]),(0,[z1148,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1149]),(0,[z0,z18,z145,z2,z3,z6]),(0,[z0,z392,z85,z3,z4,z6]),(0,[z0,z2,z3,z4,z1150,z6])],[(0,[z0,z1151,z2,z3,z4,z6]),(0,[z0,z2,z3,z1152,z4,z6]),(0,[z73,z0,z1,z152,z3,z4]),(0,[z1153,z1,z2,z3,z4,z6]),(0,[z1154,z0,z2,z3,z4,z6])],[(0,[z81,z38,z2,z3,z4,z6]),(0,[z0,z1155,z2,z3,z4,z6]),(0,[z1,z2,z3,z19,z13,z317]),(0,[z0,z47,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z42,z70]),(0,[z0,z1,z2,z725,z4,z6])],[(0,[z0,z2,z3,z1156,z4,z6]),(0,[z1,z145,z2,z3,z6,z13]),(0,[z1,z65,z2,z3,z28,z175])],[(0,[z1157,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z159,z814,z6]),(0,[z0,z18,z152,z3,z4,z6])]],
   [[(0,[z57,z1,z2,z3,z4,z108]),(0,[z0,z1,z3,z225,z404,z4]),(0,[z27,z0,z1,z152,z3,z4]),(0,[z101,z0,z1,z2,z66,z6]),(0,[z0,z1,z3,z130,z4,z221])],[(0,[z0,z2,z3,z4,z83,z212]),(0,[z1,z2,z3,z4,z133,z13]),(0,[z8,z103,z2,z3,z4,z6])],[(0,[z1,z2,z3,z1158,z4,z6]),(0,[z0,z1,z2,z3,z4,z1159])],[(0,[z1,z2,z3,z4,z1160,z6])],[(0,[z0,z1,z1161,z3,z4,z6]),(0,[z1,z2,z3,z4,z13,z505]),(0,[z100,z2,z3,z4,z13,z42]),(0,[z210,z2,z3,z4,z13,z42]),(0,[z0,z1,z1162,z3,z4,z6]),(0,[z0,z18,z2,z160,z4,z168]),(0,[z195,z18,z2,z3,z4,z6])],[(0,[z142,z1,z2,z283,z4,z6]),(0,[z0,z54,z2,z725,z4,z6])],[(0,[z0,z1163,z2,z3,z4,z6]),(0,[z425,z258,z2,z3,z4,z6]),(0,[z43,z295,z16,z3,z4,z6]),(0,[z1164,z1,z2,z3,z4,z6]),(0,[z204,z18,z2,z3,z4,z6]),(0,[z0,z311,z152,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1165,z6]),(0,[z37,z1,z85,z3,z4,z6])],[(0,[z0,z100,z2,z3,z522,z6]),(0,[z1,z2,z3,z1166,z4,z6]),(0,[z11,z1,z2,z3,z19,z317])],[(0,[z0,z15,z798,z3,z4,z6]),(0,[z0,z1167,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1168,z6]),(0,[z217,z18,z2,z3,z4,z6]),(0,[z0,z1,z110,z2,z3,z6]),(0,[z0,z1,z2,z3,z297,z317])],[(0,[z0,z1,z2,z3,z1169,z4]),(0,[z0,z2,z1170,z3,z4,z6])],[(0,[z0,z1,z1171,z3,z4,z6]),(0,[z1,z2,z3,z4,z13,z521]),(0,[z194,z1,z2,z3,z4,z6]),(0,[z2,z3,z4,z53,z13,z42]),(0,[z1,z2,z3,z193,z6,z13]),(0,[z1172,z1,z2,z3,z4,z6]),(0,[z11,z18,z2,z3,z4,z6]),(0,[z0,z3,z4,z221,z117,z6]),(0,[z0,z1,z480,z2,z3,z317])],[(0,[z44,z2,z3,z4,z619,z6]),(0,[z21,z8,z2,z3,z83,z6])],[(0,[z142,z45,z2,z3,z4,z6]),(0,[z8,z56,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z699]),(0,[z1173,z1,z2,z3,z4,z6]),(0,[z63,z0,z2,z3,z193,z6])],[(0,[z2,z3,z309,z4,z6,z13]),(0,[z1174,z1,z2,z3,z4,z6])]],
   [[(0,[z87,z395,z97,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1175]),(0,[z0,z1,z2,z3,z1176,z6]),(0,[z0,z2,z3,z4,z42,z155]),(0,[z58,z18,z2,z3,z4,z6]),(0,[z366,z1,z110,z2,z3,z6]),(0,[z101,z166,z1,z2,z66,z6])],[(0,[z0,z1,z2,z3,z4,z1177]),(0,[z20,z2,z3,z4,z13,z42]),(0,[z8,z54,z2,z22,z4,z6]),(0,[z0,z1178,z2,z3,z4,z6])],[(0,[z44,z2,z3,z4,z13,z42]),(0,[z0,z2,z3,z4,z6,z1179]),(0,[z1,z2,z3,z4,z647,z13]),(0,[z1,z2,z3,z1180,z4,z6]),(0,[z1181,z0,z2,z3,z4,z6])],[(0,[z0,z1182,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1183,z6])],[(0,[z1,z2,z714,z188,z4,z6]),(0,[z1,z2,z3,z1184,z4,z6])],[(0,[z0,z1185,z2,z3,z4,z6]),(0,[z0,z145,z2,z3,z6,z42]),(0,[z562,z224,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z26]),(0,[z0,z1,z24,z2,z3,z132])],[(0,[z0,z2,z3,z1186,z4,z6]),(0,[z0,z2,z3,z4,z6,z1187]),(0,[z18,z2,z3,z4,z13,z42]),(0,[z0,z2,z3,z814,z83,z6])],[(0,[z166,z1,z2,z3,z4,z6]),(0,[z65,z2,z3,z4,z13,z42]),(0,[z0,z2,z798,z3,z4,z6]),(0,[z1,z2,z3,z1188,z4,z6]),(0,[z0,z1,z64,z110,z3,z6])],[(0,[z0,z18,z2,z3,z4,z212]),(0,[z1,z2,z3,z4,z673,z13]),(0,[z43,z0,z508,z3,z4,z6]),(0,[z0,z1,z64,z2,z3,z132])],[(0,[z18,z2,z3,z1109,z4,z6]),(0,[z0,z1,z2,z3,z6,z1189]),(0,[z0,z1,z24,z3,z6,z357]),(0,[z246,z311,z2,z3,z4,z6])],[],[(0,[z1,z2,z3,z1190,z4,z6]),(0,[z1,z2,z3,z4,z699,z13]),(0,[z2,z3,z28,z4,z13,z42]),(0,[z872,z1,z2,z3,z4,z13]),(0,[z338,z2,z3,z4,z6,z449]),(0,[z0,z1,z3,z4,z1191,z6])],[(0,[z1,z2,z3,z976,z4,z6]),(0,[z8,z1,z32,z178,z4,z6]),(0,[z8,z1,z2,z3,z130,z4]),(0,[z1192,z1,z2,z3,z4,z6]),(0,[z0,z1193,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z6,z1194]),(0,[z0,z1,z2,z3,z787,z6]),(0,[z469,z2,z3,z4,z6,z13]),(0,[z1195,z1,z2,z3,z4,z6]),(0,[z0,z472,z2,z3,z4,z26])],[(0,[z1,z2,z3,z4,z6,z1196]),(0,[z151,z0,z2,z4,z42,z162]),(0,[z0,z1197,z2,z3,z4,z6])],[(0,[z96,z258,z2,z3,z4,z6]),(0,[z142,z1,z2,z188,z4,z6]),(0,[z1,z2,z3,z1198,z4,z6])]],
   [[(0,[z1,z2,z3,z4,z238,z13]),(0,[z217,z1,z3,z404,z4,z6])],[(0,[z0,z2,z3,z1199,z4,z6]),(0,[z412,z47,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1200,z6]),(0,[z1,z2,z92,z597,z4,z6]),(0,[z56,z2,z3,z4,z6,z13])],[(0,[z0,z2,z3,z193,z6,z42])],[(0,[z0,z1201,z2,z3,z4,z6]),(0,[z1,z2,z3,z1202,z4,z6])],[(0,[z0,z1,z2,z3,z1203,z4]),(0,[z0,z1,z1204,z3,z4,z6]),(0,[z0,z1,z2,z3,z211,z6])],[(0,[z8,z1,z145,z2,z3,z6]),(0,[z157,z2,z106,z71,z4,z6])],[(0,[z0,z1,z3,z4,z6,z884]),(0,[z8,z1,z2,z3,z4,z227]),(0,[z0,z1205,z2,z3,z4,z6])],[(0,[z0,z200,z2,z3,z4,z9]),(0,[z1,z85,z3,z4,z6,z13]),(0,[z57,z18,z2,z3,z4,z6]),(0,[z0,z456,z84,z3,z4,z6]),(0,[z37,z311,z2,z3,z4,z6])],[(0,[z0,z388,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z684]),(0,[z142,z45,z2,z188,z4,z6]),(0,[z0,z2,z3,z4,z117,z6]),(0,[z1,z2,z3,z1206,z4,z6])],[(0,[z1,z2,z3,z1207,z4,z6]),(0,[z1,z2,z3,z130,z4,z13]),(0,[z8,z1,z152,z3,z4,z6])],[(0,[z338,z2,z3,z4,z13,z42]),(0,[z2,z3,z4,z13,z650,z42]),(0,[z1208,z1,z2,z3,z4,z6]),(0,[z527,z2,z3,z4,z83,z6]),(0,[z0,z18,z2,z3,z4,z323]),(0,[z101,z0,z1,z2,z407,z6]),(0,[z0,z1,z2,z3,z225,z4]),(1,[z0,z1,z3,z4,z806]),(0,[z0,z1,z50,z3,z353,z4])],[(0,[z395,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1209]),(0,[z0,z2,z3,z396,z4,z6]),(0,[z0,z2,z3,z193,z309,z6]),(0,[z0,z1,z1210,z3,z4,z6]),(0,[z11,z469,z2,z3,z4,z6])],[(0,[z0,z2,z22,z658,z4,z6]),(0,[z1,z2,z1211,z3,z4,z6]),(0,[z8,z2,z3,z191,z4,z6]),(0,[z0,z2,z22,z725,z4,z6]),(0,[z1212,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z193,z264,z6]),(0,[z0,z1088,z2,z3,z4,z238])],[(0,[z0,z1,z110,z3,z6,z55]),(0,[z0,z2,z3,z1213,z4,z6])],[(0,[z44,z697,z2,z3,z4,z6]),(0,[z8,z1,z2,z160,z4,z168]),(0,[z1214,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z1215,z4,z6]),(0,[z0,z1,z1216,z3,z4,z6])]],
   [[(0,[z87,z1,z473,z3,z4,z6]),(0,[z142,z1,z2,z558,z4,z6]),(0,[z1,z84,z3,z4,z6,z13]),(0,[z1,z2,z3,z4,z6,z1217])],[(0,[z0,z1,z1218,z3,z4,z6]),(0,[z8,z1,z65,z2,z3,z28]),(0,[z0,z1,z3,z1219,z4,z6]),(0,[z0,z1220,z2,z3,z4,z6])],[(0,[z1,z2,z3,z620,z61,z6])],[(0,[z0,z1,z1221,z3,z4,z6]),(0,[z0,z1,z1222,z3,z4,z6]),(0,[z0,z456,z2,z3,z4,z132])],[(0,[z8,z1,z2,z3,z4,z690]),(0,[z295,z18,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1223]),(0,[z0,z145,z2,z3,z6,z500])],[(0,[z425,z2,z3,z4,z13,z42]),(0,[z0,z2,z3,z681,z4,z42]),(0,[z0,z2,z3,z4,z6,z1224]),(0,[z0,z18,z2,z3,z4,z132]),(0,[z0,z1,z32,z721,z4,z6]),(0,[z27,z0,z391,z3,z4,z55])],[(0,[z0,z1225,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z385]),(0,[z1,z2,z3,z68,z4,z13]),(0,[z18,z2,z3,z4,z1160,z6]),(0,[z0,z1,z2,z230,z146,z6]),(0,[z0,z2,z3,z1226,z4,z6])],[(0,[z118,z499,z2,z3,z4,z13]),(0,[z0,z1,z3,z4,z6,z806]),(0,[z0,z2,z3,z1227,z4,z6]),(0,[z1228,z1,z2,z3,z4,z6])],[(0,[z0,z1,z1229,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1230])],[(0,[z91,z76,z2,z3,z4,z6]),(0,[z121,z1,z783,z3,z4,z6]),(0,[z1,z2,z3,z1231,z4,z6]),(0,[z872,z1,z2,z3,z4,z6]),(0,[z63,z2,z3,z4,z6,z13]),(0,[z365,z1,z307,z3,z4,z6]),(0,[z0,z50,z3,z4,z6,z42])],[(0,[z0,z1,z2,z3,z4,z1232]),(0,[z0,z1233,z3,z4,z6,z42]),(0,[z0,z1,z64,z3,z225,z31]),(0,[z1,z2,z3,z4,z6,z790])],[(0,[z0,z15,z2,z3,z4,z212]),(0,[z0,z1,z65,z50,z3,z6])],[(0,[z1,z2,z267,z3,z4,z6]),(0,[z0,z1234,z2,z3,z4,z6]),(0,[z2,z3,z4,z83,z13,z42]),(0,[z8,z100,z2,z3,z159,z6]),(0,[z8,z234,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1235]),(0,[z1236,z1,z2,z3,z4,z6]),(0,[z1,z1237,z2,z3,z4,z6]),(0,[z0,z456,z179,z3,z4,z6])],[(0,[z153,z44,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z52]),(0,[z0,z1,z914,z3,z4,z6]),(0,[z1238,z1,z2,z3,z4,z6]),(0,[z0,z1,z1233,z3,z4,z6]),(0,[z0,z1239,z2,z3,z4,z6])],[(0,[z1,z2,z3,z106,z4,z6]),(0,[z0,z1,z2,z3,z4,z1240]),(0,[z0,z85,z3,z4,z6,z42]),(0,[z1212,z2,z3,z4,z6,z42]),(0,[z0,z493,z465,z3,z4,z6]),(0,[z0,z18,z179,z3,z4,z6]),(0,[z0,z1,z25,z3,z225,z4]),(0,[z1241,z0,z2,z3,z4,z6]),(0,[z0,z1242,z2,z3,z4,z6]),(0,[z0,z1,z1243,z2,z3,z6])]],
   [[(0,[z8,z1,z2,z3,z4,z26]),(0,[z8,z392,z2,z3,z4,z6])],[(0,[z472,z2,z3,z4,z6,z13]),(0,[z0,z2,z3,z130,z4,z42]),(0,[z0,z18,z2,z3,z335,z4])],[(0,[z0,z1244,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1245,z6]),(0,[z157,z197,z2,z3,z4,z6]),(0,[z0,z1,z178,z721,z4,z6]),(0,[z0,z1,z2,z3,z353,z4]),(0,[z1,z2,z3,z4,z6,z1246])],[(0,[z2,z3,z4,z124,z6,z13]),(0,[z0,z2,z3,z4,z1247,z6])],[(0,[z44,z93,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1248,z6]),(0,[z142,z1,z2,z714,z4,z6]),(0,[z1249,z1,z2,z3,z4,z6]),(0,[z1123,z2,z3,z4,z6,z42])],[(0,[z76,z2,z3,z4,z6,z408]),(0,[z2,z16,z3,z4,z13,z42]),(0,[z89,z15,z3,z4,z6,z13]),(0,[z0,z1,z1250,z3,z4,z6]),(0,[z0,z1,z30,z110,z3,z6]),(0,[z1251,z0,z2,z3,z335,z4])],[(0,[z0,z2,z3,z1252,z4,z6])],[(0,[z0,z1253,z2,z3,z4,z6]),(0,[z1140,z1,z2,z3,z4,z6]),(0,[z366,z18,z2,z3,z4,z6])],[(0,[z1,z2,z92,z4,z6,z417])],[(0,[z388,z2,z3,z4,z6,z13]),(0,[z0,z472,z2,z3,z4,z6]),(0,[z1254,z1,z2,z3,z4,z6]),(0,[z1255,z1,z2,z3,z4,z6]),(0,[z0,z986,z3,z4,z6,z42]),(0,[z0,z1256,z2,z3,z4,z6]),(0,[z27,z0,z47,z3,z4,z55])],[(0,[z2,z3,z74,z4,z6,z42]),(0,[z1257,z1,z2,z3,z4,z6])],[(0,[z0,z798,z16,z3,z4,z6]),(0,[z0,z1,z2,z3,z193,z6]),(0,[z448,z2,z3,z4,z117,z6])],[(0,[z1,z2,z3,z4,z173,z13])],[(0,[z1,z122,z3,z455,z4,z6]),(0,[z2,z3,z318,z4,z6,z13]),(0,[z1,z2,z3,z1258,z4,z6])],[(0,[z2,z125,z3,z4,z13,z42]),(0,[z1,z2,z3,z4,z6,z1259]),(0,[z1,z2,z3,z4,z132,z13]),(0,[z8,z2,z3,z4,z6,z276]),(0,[z1260,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1261]),(0,[z0,z1,z2,z3,z4,z1262]),(0,[z0,z1263,z2,z3,z4,z6])],[(0,[z1,z2,z3,z49,z4,z6]),(0,[z12,z116,z2,z3,z4,z42])]],
   [[(0,[z0,z1264,z2,z3,z4,z6]),(0,[z302,z1,z2,z3,z4,z13]),(0,[z0,z2,z3,z4,z6,z889]),(0,[z151,z0,z311,z2,z4,z162])],[(0,[z0,z1,z3,z4,z6,z955]),(0,[z366,z1,z2,z3,z193,z6])],[(0,[z44,z147,z2,z3,z4,z6]),(0,[z1,z783,z97,z3,z4,z6]),(0,[z1,z2,z185,z3,z4,z13]),(0,[z2,z3,z188,z4,z13,z42]),(0,[z0,z2,z3,z4,z6,z1265]),(0,[z0,z41,z3,z4,z6,z337]),(0,[z0,z1,z2,z4,z746,z162])],[(0,[z0,z1,z2,z3,z1266,z6]),(0,[z1,z2,z3,z4,z6,z1267]),(0,[z0,z1268,z2,z3,z4,z6]),(0,[z0,z1,z2,z146,z764,z6])],[(0,[z1,z2,z3,z4,z6,z129]),(0,[z1,z2,z3,z4,z6,z1269]),(0,[z1270,z1,z2,z3,z4,z6]),(0,[z101,z0,z1,z84,z66,z6]),(0,[z0,z2,z3,z353,z1013,z4])],[(0,[z8,z1,z84,z3,z4,z6]),(0,[z1271,z1,z2,z3,z4,z6])],[(1,[z812,z2,z3,z4,z6]),(0,[z8,z56,z2,z3,z4,z9]),(0,[z0,z2,z3,z1272,z4,z6]),(0,[z0,z2,z3,z1272,z335,z4])],[(0,[z0,z1273,z2,z3,z4,z6]),(0,[z47,z2,z3,z4,z6,z13]),(0,[z295,z15,z2,z3,z4,z6]),(0,[z1,z939,z2,z3,z4,z6]),(0,[z0,z1,z1274,z3,z4,z6]),(0,[z0,z1,z2,z721,z4,z6]),(0,[z801,z1,z2,z3,z4,z6])],[(0,[z327,z1,z2,z3,z225,z4])],[(0,[z0,z270,z2,z3,z4,z212]),(0,[z1,z2,z3,z4,z13,z687]),(0,[z1,z2,z3,z4,z9,z724]),(0,[z0,z2,z3,z4,z320,z42]),(0,[z1275,z1,z2,z3,z4,z6]),(0,[z0,z1276,z2,z3,z4,z6]),(0,[z0,z1,z24,z25,z3,z317]),(0,[z101,z0,z1,z2,z66,z238]),(0,[z0,z2,z3,z754,z130,z4])],[(0,[z1,z2,z3,z4,z6,z1277]),(0,[z0,z15,z3,z4,z6,z337]),(0,[z1,z1278,z2,z3,z4,z6])],[(0,[z1,z2,z783,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z108]),(0,[z1,z812,z2,z3,z4,z6]),(0,[z96,z2,z3,z4,z6,z521]),(0,[z0,z1,z2,z3,z4,z1279]),(0,[z346,z1,z2,z143,z4,z6]),(0,[z43,z8,z16,z3,z4,z6]),(0,[z8,z89,z15,z3,z4,z6]),(0,[z0,z1,z2,z160,z4,z746])],[(0,[z45,z2,z92,z3,z4,z6]),(0,[z1280,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z127,z789]),(0,[z1280,z1,z2,z3,z335,z4]),(0,[z0,z1281,z2,z3,z4,z6]),(0,[z0,z1,z1282,z3,z4,z6])],[(0,[z0,z1,z110,z84,z3,z6])],[(0,[z12,z2,z3,z4,z13,z42]),(0,[z43,z295,z2,z3,z4,z6]),(0,[z73,z0,z1,z2,z3,z193])]],
   [[(0,[z483,z1,z2,z3,z4,z13]),(0,[z0,z1,z1283,z2,z3,z6]),(0,[z2,z3,z4,z13,z42,z198]),(0,[z8,z1,z2,z3,z4,z132]),(0,[z0,z1,z1284,z3,z4,z6]),(0,[z0,z54,z2,z344,z4,z6]),(0,[z1260,z2,z3,z4,z6,z42])],[(0,[z0,z1285,z2,z3,z4,z6]),(0,[z2,z3,z4,z117,z6,z13]),(0,[z0,z2,z158,z3,z4,z42]),(0,[z1286,z1,z2,z3,z4,z6]),(0,[z0,z469,z2,z3,z4,z6]),(0,[z194,z2,z3,z4,z6,z42]),(0,[z0,z1110,z2,z3,z4,z6]),(0,[z0,z1,z1287,z2,z3,z4])],[(0,[z1,z2,z3,z4,z6,z1288])],[(0,[z2,z97,z3,z4,z13,z42]),(0,[z0,z1289,z2,z3,z4,z6]),(0,[z0,z54,z2,z602,z4,z6]),(0,[z0,z2,z3,z4,z789,z42]),(0,[z0,z18,z64,z3,z31,z6]),(0,[z448,z18,z2,z3,z4,z6]),(0,[z0,z1,z3,z1290,z4,z6])],[(0,[z0,z1,z1291,z3,z4,z6]),(0,[z1,z2,z3,z4,z341,z13]),(0,[z1,z25,z3,z4,z80,z13]),(0,[z0,z1,z3,z721,z4,z6]),(0,[z1,z2,z3,z1292,z4,z6]),(0,[z448,z1,z2,z3,z353,z4])],[(0,[z96,z2,z538,z3,z4,z6]),(0,[z194,z1,z2,z3,z4,z238]),(0,[z1,z568,z3,z175,z4,z6])],[(0,[z157,z2,z71,z4,z6,z13]),(0,[z151,z0,z18,z2,z4,z162]),(0,[z217,z1,z65,z2,z3,z28])],[(0,[z0,z2,z3,z4,z42,z390]),(0,[z0,z1,z2,z3,z4,z789]),(0,[z72,z0,z3,z4,z6,z285]),(0,[z246,z1,z152,z3,z4,z6])],[(1,[z38,z2,z3,z4,z212]),(0,[z44,z224,z2,z3,z4,z6]),(0,[z2,z3,z4,z293,z13,z42])],[(0,[z8,z1,z2,z3,z4,z370]),(0,[z0,z973,z2,z3,z353,z4])],[(0,[z1,z2,z92,z606,z4,z6]),(0,[z8,z1,z179,z3,z4,z6]),(0,[z0,z1,z2,z3,z1293,z4]),(0,[z0,z1,z85,z3,z4,z6]),(0,[z0,z64,z3,z31,z396,z6]),(0,[z0,z392,z152,z3,z4,z6])],[(0,[z0,z2,z3,z4,z9,z42]),(0,[z0,z2,z3,z4,z6,z789]),(0,[z0,z472,z64,z3,z31,z6]),(0,[z457,z0,z50,z3,z4,z6])],[(0,[z87,z18,z97,z3,z4,z6]),(0,[z8,z1,z2,z3,z335,z4]),(0,[z166,z2,z3,z4,z6,z42]),(0,[z1294,z1,z2,z3,z4,z6])],[(0,[z1,z210,z2,z3,z506,z6]),(0,[z18,z2,z3,z4,z263,z6]),(0,[z18,z2,z3,z264,z4,z6]),(0,[z0,z18,z50,z3,z4,z6]),(0,[z1,z2,z3,z225,z829,z4])],[(0,[z0,z18,z30,z119,z4,z6]),(0,[z1,z1295,z2,z3,z4,z6])],[(0,[z0,z1,z1296,z3,z4,z6]),(0,[z0,z1297,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z724,z13]),(0,[z2,z3,z4,z6,z13,z1298]),(0,[z18,z2,z267,z3,z4,z6]),(0,[z1,z2,z3,z4,z26,z1259])]],
   [[(0,[z96,z2,z3,z565,z4,z6]),(0,[z2,z3,z19,z4,z13,z42]),(0,[z166,z1,z2,z3,z4,z238])],[(0,[z0,z2,z3,z4,z6,z1299]),(0,[z21,z2,z3,z4,z13,z42]),(0,[z0,z1300,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z613,z42]),(0,[z0,z1,z2,z3,z4,z1301]),(0,[z0,z1,z2,z3,z4,z1302]),(0,[z18,z2,z3,z106,z4,z6]),(0,[z1303,z1,z2,z3,z4,z6]),(0,[z0,z1,z272,z2,z3,z28])],[(0,[z562,z38,z2,z3,z4,z6]),(0,[z0,z2,z1304,z3,z4,z6]),(0,[z0,z2,z3,z1305,z4,z6]),(0,[z0,z2,z3,z4,z42,z423]),(0,[z0,z1274,z3,z4,z6,z42]),(0,[z0,z1,z2,z3,z1306,z4]),(0,[z0,z103,z2,z160,z4,z168]),(0,[z195,z103,z2,z3,z4,z6])],[(0,[z1307,z1,z2,z3,z4,z6]),(0,[z0,z1,z1308,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1309,z6]),(0,[z0,z224,z2,z3,z4,z42]),(0,[z0,z2,z3,z1310,z4,z6])],[(0,[z1,z122,z3,z379,z4,z6]),(0,[z0,z1311,z2,z3,z4,z6]),(0,[z0,z1,z721,z119,z4,z6]),(0,[z37,z1,z152,z3,z4,z6])],[(0,[z440,z1,z2,z3,z61,z6]),(0,[z0,z2,z3,z4,z227,z42]),(0,[z0,z1,z2,z3,z4,z1312]),(0,[z0,z18,z2,z3,z4,z173]),(0,[z0,z3,z4,z6,z42,z824])],[(0,[z0,z2,z3,z282,z83,z6]),(0,[z436,z0,z2,z3,z4,z42]),(0,[z0,z1313,z2,z3,z4,z6]),(0,[z0,z1314,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1315])],[(0,[z0,z15,z3,z475,z4,z6]),(0,[z352,z0,z2,z71,z4,z6]),(0,[z0,z1,z1316,z3,z4,z6])],[(0,[z2,z3,z119,z4,z13,z42]),(0,[z0,z1,z2,z3,z4,z1317]),(0,[z0,z2,z3,z4,z238,z42]),(0,[z1,z2,z3,z4,z6,z1318]),(0,[z0,z139,z3,z404,z4,z6])],[(0,[z157,z2,z3,z4,z13,z42]),(0,[z0,z138,z25,z3,z4,z80])],[],[(0,[z0,z1,z2,z3,z4,z1319]),(0,[z100,z2,z3,z159,z263,z6]),(0,[z1,z2,z3,z4,z6,z1320]),(0,[z246,z392,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z6,z746])],[(0,[z2,z112,z3,z4,z6,z13]),(0,[z64,z2,z3,z4,z13,z42])],[(0,[z1,z2,z3,z4,z787,z6]),(0,[z54,z2,z22,z4,z6,z13]),(0,[z0,z1,z25,z2,z3,z462])]],
   [[(0,[z73,z0,z1321,z2,z3,z4]),(0,[z0,z1,z2,z3,z19,z317])],[(0,[z75,z1,z2,z3,z148,z6])],[(0,[z0,z456,z2,z3,z4,z6]),(0,[z457,z0,z2,z3,z4,z6]),(0,[z18,z2,z3,z49,z4,z6]),(0,[z1,z2,z3,z6,z129,z462])],[(0,[z0,z1,z2,z3,z1322,z6])],[(0,[z0,z18,z2,z3,z4,z6]),(0,[z114,z18,z2,z92,z4,z6]),(0,[z0,z18,z24,z3,z33,z6]),(0,[z0,z1,z2,z3,z767,z6]),(0,[z1323,z1,z2,z3,z4,z6])],[(0,[z527,z18,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z1324]),(0,[z931,z1,z2,z3,z353,z4])],[(0,[z8,z1,z2,z3,z4,z212]),(0,[z1,z2,z3,z4,z6,z1325])],[(0,[z2,z3,z146,z4,z13,z42]),(0,[z975,z0,z2,z3,z4,z6]),(0,[z0,z1,z65,z2,z3,z291])],[(0,[z0,z1326,z2,z3,z4,z6]),(0,[z0,z268,z2,z3,z4,z42]),(0,[z1251,z0,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1327,z6]),(0,[z2,z239,z3,z4,z13,z42]),(0,[z1328,z1,z2,z3,z4,z6])],[(0,[z0,z812,z2,z3,z4,z6]),(0,[z0,z84,z3,z4,z6,z42])],[(0,[z44,z812,z2,z3,z4,z6]),(0,[z0,z311,z2,z3,z4,z6]),(0,[z425,z2,z3,z4,z6,z650]),(0,[z0,z2,z3,z19,z42,z317]),(0,[z0,z2,z3,z4,z6,z1329])],[(0,[z0,z2,z22,z4,z6,z277]),(0,[z37,z392,z2,z3,z4,z6])],[(0,[z45,z2,z3,z4,z61,z6]),(0,[z8,z18,z2,z3,z4,z127]),(0,[z0,z1321,z2,z3,z4,z6]),(0,[z1330,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z1331,z4,z6])],[(0,[z1332,z0,z2,z3,z4,z6]),(0,[z0,z1333,z2,z3,z4,z6]),(0,[z138,z2,z3,z4,z6,z13]),(0,[z8,z1,z64,z3,z31,z6]),(0,[z342,z0,z2,z3,z384,z6]),(0,[z1334,z1,z2,z3,z4,z6])],[(0,[z8,z139,z2,z3,z4,z6]),(0,[z1,z1335,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z917])]],
   [[(0,[z1336,z0,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z1337]),(0,[z1338,z1,z2,z3,z4,z6])],[(0,[z96,z2,z3,z4,z13,z42]),(0,[z87,z1,z242,z3,z4,z6]),(0,[z8,z1,z2,z3,z4,z13]),(0,[z1,z2,z3,z4,z6,z1339]),(0,[z0,z18,z2,z3,z6,z462]),(0,[z0,z1,z24,z3,z635,z6]),(0,[z0,z1,z2,z3,z1340,z6])],[(0,[z446,z2,z3,z4,z13,z42]),(0,[z0,z18,z2,z3,z4,z42]),(0,[z0,z1,z2,z125,z146,z6])],[(0,[z1,z2,z3,z350,z4,z13])],[(0,[z8,z1,z2,z3,z4,z306]),(0,[z2,z3,z106,z4,z6,z42]),(0,[z1341,z0,z2,z3,z4,z6])],[(0,[z249,z1,z2,z3,z4,z6]),(0,[z76,z2,z596,z3,z4,z6]),(0,[z1342,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z649])],[(0,[z1,z2,z3,z1266,z6,z13]),(0,[z0,z18,z2,z3,z4,z647]),(0,[z1343,z1,z2,z3,z4,z6])],[(0,[z1,z568,z3,z4,z6,z13]),(0,[z0,z2,z3,z6,z500,z462])],[(0,[z157,z0,z2,z59,z4,z6]),(0,[z8,z2,z3,z309,z4,z6]),(0,[z8,z1,z50,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1344]),(0,[z0,z1,z2,z3,z767,z317])],[(0,[z8,z1,z30,z119,z4,z6]),(0,[z21,z0,z2,z3,z260,z6]),(0,[z2,z3,z175,z4,z6,z42]),(0,[z574,z0,z1,z2,z3,z317])],[(0,[z0,z2,z3,z4,z6,z1345]),(0,[z1,z2,z3,z4,z1346,z6]),(0,[z0,z1,z3,z404,z4,z6]),(0,[z0,z25,z3,z4,z80,z500]),(0,[z204,z1,z145,z2,z3,z6])],[(0,[z1,z2,z3,z4,z542,z13]),(0,[z1,z2,z3,z4,z6,z1347]),(0,[z0,z15,z3,z554,z4,z6])],[(0,[z0,z38,z2,z3,z4,z212]),(0,[z8,z2,z3,z4,z124,z6]),(0,[z0,z1092,z2,z3,z4,z6]),(0,[z2,z3,z174,z4,z13,z42]),(0,[z1,z2,z3,z1348,z4,z6]),(0,[z327,z2,z3,z396,z4,z6]),(0,[z1,z2,z160,z4,z168,z206])],[(0,[z44,z38,z2,z3,z4,z212]),(0,[z101,z2,z3,z4,z13,z42]),(0,[z675,z0,z2,z3,z83,z6]),(0,[z73,z366,z1,z2,z3,z4])],[(0,[z0,z2,z3,z380,z83,z6])],[(0,[z0,z2,z3,z4,z6,z1349]),(0,[z0,z2,z3,z4,z6,z1350])]],
   [[(0,[z0,z1351,z2,z3,z4,z6]),(0,[z1044,z0,z2,z3,z4,z6]),(0,[z0,z1,z1352,z2,z3,z6]),(0,[z0,z1,z3,z1353,z4,z6])],[(0,[z151,z2,z3,z4,z13,z42]),(0,[z0,z1,z1354,z3,z4,z6]),(0,[z0,z1,z2,z3,z300,z317]),(0,[z195,z1,z2,z160,z4,z168])],[(0,[z2,z3,z4,z6,z13,z276]),(0,[z1,z2,z3,z1355,z4,z6])],[(0,[z249,z1,z2,z3,z4,z42]),(0,[z0,z1356,z2,z3,z4,z6])],[(0,[z96,z2,z3,z4,z6,z650]),(0,[z149,z0,z2,z3,z4,z42]),(0,[z0,z1,z25,z3,z4,z419])],[(0,[z2,z3,z4,z61,z13,z42]),(0,[z1357,z1,z2,z3,z4,z6])],[(0,[z76,z2,z3,z4,z13,z42]),(0,[z0,z1,z24,z680,z3,z6])],[(0,[z1358,z1,z2,z3,z4,z6]),(1,[z249,z2,z3,z4,z42]),(0,[z11,z2,z3,z191,z4,z6])],[(0,[z1359,z1,z2,z3,z4,z6]),(0,[z1360,z1,z2,z3,z4,z6]),(0,[z0,z18,z2,z3,z4,z471]),(0,[z0,z2,z3,z4,z132,z42]),(0,[z412,z18,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z168,z746])],[(0,[z1361,z1,z2,z3,z4,z6]),(0,[z0,z776,z2,z3,z4,z132])],[(0,[z0,z1,z2,z3,z4,z1362]),(0,[z75,z1,z2,z3,z4,z212]),(0,[z1363,z1,z2,z3,z4,z6]),(0,[z0,z1,z1364,z3,z4,z6]),(0,[z1365,z1,z2,z3,z4,z6])],[(0,[z0,z1,z1366,z2,z3,z6]),(0,[z1367,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z356,z42]),(0,[z1,z2,z3,z4,z6,z1368]),(0,[z1369,z1,z2,z3,z4,z6]),(0,[z965,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z4,z80,z806])],[(0,[z87,z1,z783,z3,z4,z6]),(0,[z1,z2,z3,z4,z13,z273]),(0,[z840,z1,z2,z3,z4,z26]),(0,[z0,z1370,z2,z3,z4,z6]),(0,[z0,z1,z65,z568,z3,z6])],[(0,[z87,z1,z307,z3,z4,z6]),(0,[z1,z24,z3,z33,z6,z13]),(0,[z151,z1,z2,z4,z13,z162]),(0,[z2,z3,z309,z264,z4,z6]),(0,[z0,z1,z3,z265,z31,z6])],[(0,[z1,z2,z3,z4,z13,z280]),(0,[z1,z2,z3,z4,z1371,z6]),(0,[z1,z2,z3,z4,z6,z1372])],[(0,[z8,z1,z2,z3,z4,z6]),(0,[z87,z1,z2,z3,z4,z212]),(0,[z0,z1,z3,z1373,z4,z6]),(0,[z1,z2,z92,z4,z314,z6]),(0,[z352,z0,z2,z4,z6,z428]),(0,[z0,z50,z3,z4,z117,z6])]],
   [[(0,[z157,z0,z2,z3,z4,z212]),(0,[z1374,z0,z1,z2,z3,z4])],[(0,[z1,z38,z2,z3,z4,z212]),(0,[z327,z18,z2,z3,z4,z6])],[(0,[z0,z89,z798,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z1375]),(0,[z0,z2,z3,z1376,z4,z6]),(0,[z27,z0,z18,z3,z4,z55]),(0,[z0,z1,z2,z3,z1377,z4])],[(0,[z0,z1378,z2,z3,z4,z6]),(0,[z118,z1,z2,z3,z4,z13])],[(0,[z0,z1379,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z1012]),(0,[z0,z2,z3,z4,z6,z1380]),(0,[z73,z63,z0,z2,z3,z4]),(0,[z101,z448,z1,z2,z66,z6]),(0,[z0,z1,z50,z3,z130,z4]),(0,[z0,z1,z1381,z3,z4,z6])],[(0,[z0,z1,z1382,z3,z4,z6]),(0,[z1,z2,z1383,z3,z4,z6]),(0,[z0,z18,z568,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1384]),(0,[z0,z1,z84,z3,z4,z132])],[(0,[z0,z2,z3,z4,z385,z42])],[(0,[z142,z2,z3,z4,z13,z42]),(0,[z8,z391,z2,z3,z4,z6]),(0,[z1385,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z1386]),(0,[z0,z1387,z2,z3,z4,z6])],[(0,[z0,z1,z1388,z3,z4,z6]),(0,[z0,z1,z2,z3,z1389,z6]),(0,[z0,z2,z3,z4,z370,z42]),(0,[z0,z18,z3,z4,z221,z6]),(0,[z0,z1390,z2,z3,z4,z6]),(0,[z0,z1,z24,z84,z3,z6])],[(0,[z0,z2,z3,z4,z6,z1391]),(0,[z0,z1,z2,z3,z4,z1392]),(0,[z1,z2,z3,z4,z13,z305]),(0,[z0,z2,z22,z556,z4,z6]),(0,[z327,z472,z2,z3,z4,z6])],[(0,[z8,z1,z2,z3,z4,z408]),(0,[z0,z1393,z2,z3,z4,z6])],[(0,[z1,z2,z92,z3,z4,z212]),(0,[z0,z2,z3,z318,z4,z6]),(0,[z0,z18,z2,z3,z4,z521]),(0,[z0,z2,z1394,z3,z4,z6]),(0,[z0,z1,z64,z84,z3,z6]),(0,[z0,z1,z25,z2,z3,z252]),(0,[z0,z1,z25,z3,z564,z4])],[(0,[z45,z8,z2,z3,z4,z6]),(0,[z8,z1,z2,z3,z6,z462]),(0,[z0,z1,z1395,z3,z4,z6])],[(0,[z0,z1,z3,z1396,z4,z6]),(0,[z2,z3,z4,z263,z6,z42])],[(0,[z1397,z1,z2,z3,z4,z6]),(0,[z21,z0,z2,z3,z814,z6]),(0,[z0,z25,z3,z4,z80,z42])],[(0,[z1398,z0,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1399,z6]),(0,[z0,z1,z1400,z3,z4,z6]),(0,[z1,z2,z3,z4,z618,z13])]],
   [[(0,[z1,z959,z3,z4,z6,z13]),(0,[z592,z0,z1,z2,z66,z6]),(0,[z0,z139,z65,z2,z3,z28])],[(0,[z8,z2,z3,z4,z6,z42]),(0,[z73,z8,z1,z2,z3,z4]),(0,[z40,z0,z288,z3,z4,z6]),(0,[z0,z1,z2,z3,z6,z1401]),(0,[z1402,z1,z2,z3,z4,z6])],[(0,[z2,z3,z4,z212,z13,z42])],[(0,[z1403,z1,z2,z3,z4,z6]),(0,[z0,z1,z533,z119,z4,z6]),(0,[z2,z3,z74,z396,z4,z6]),(0,[z1,z3,z4,z221,z205,z6])],[(0,[z2,z3,z31,z4,z13,z42]),(0,[z0,z24,z3,z33,z6,z42]),(0,[z217,z139,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z6,z1404]),(0,[z670,z1,z35,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z1405]),(0,[z0,z1,z2,z540,z4,z168])],[(0,[z44,z38,z2,z3,z4,z6])],[(0,[z0,z2,z3,z174,z6,z328]),(0,[z1406,z1,z2,z3,z4,z6]),(0,[z103,z2,z3,z4,z6,z206])],[(0,[z116,z1,z2,z3,z4,z6]),(0,[z0,z1407,z2,z3,z4,z6]),(0,[z0,z1,z1408,z3,z4,z6])],[(0,[z8,z1,z2,z3,z4,z600]),(0,[z0,z2,z3,z4,z306,z42]),(0,[z1,z1120,z3,z4,z6,z13]),(0,[z2,z3,z4,z6,z129,z42]),(0,[z1409,z1,z2,z3,z4,z6]),(0,[z0,z2,z1410,z3,z4,z6])],[(0,[z0,z1,z1411,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1298]),(0,[z1,z2,z3,z4,z637,z13]),(0,[z18,z2,z3,z4,z6,z129]),(0,[z0,z1,z24,z46,z3,z6]),(0,[z0,z1,z179,z3,z4,z132])],[(0,[z0,z1412,z2,z3,z4,z6]),(0,[z12,z0,z2,z3,z4,z42]),(0,[z0,z1,z32,z178,z4,z6]),(0,[z1413,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z130,z4])],[],[(0,[z0,z1,z2,z3,z4,z1414]),(0,[z0,z2,z3,z4,z453,z42]),(0,[z0,z1,z64,z3,z512,z6]),(0,[z0,z2,z3,z1415,z4,z6])],[(0,[z2,z3,z181,z4,z13,z42]),(0,[z2,z3,z4,z6,z42,z1347]),(0,[z0,z1,z3,z31,z190,z6])],[(0,[z142,z388,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1416]),(0,[z1,z2,z3,z4,z649,z13]),(0,[z1417,z1,z2,z3,z4,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 494) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 494).take 490) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 984).take 463) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1447)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [494, 490, 463] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 110).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 110).take 112).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 222).take 96).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 318).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 425).take 87).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [110, 112, 96, 107, 87] = true :=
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

end PEqualNP.Outside.L_meta_123193

theorem PEqualNP.Outside.L_meta_123193 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3936938632) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3936938632) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_123193.solve