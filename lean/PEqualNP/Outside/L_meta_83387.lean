import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83387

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
  Nat.testBit (3936921768 * 2 ^ 32 + 2861082760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0xaa0000cd29a4d4d5#64 ++ 0xffff07ffffffffff#64 : BitVec 128),
   (0x54007a2294522a2a#64 ++ 0x7feffa239c723e3f#64 : BitVec 128),
   (0x9891bc34c69c334c#64 ++ 0x9943fc3ce79c33cc#64 : BitVec 128),
   (0x6044df40f81b43b0#64 ++ 0xe075ffc0f81fc3f0#64 : BitVec 128),
   (0x0033efbf001fbc00#64 ++ 0x0079ffff001ffc00#64 : BitVec 128),
   (0x000ff7fbff600000#64 ++ 0x0181ffffffe00000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [12, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x000ff7fbff600000 0x0181ffffffe00000

def z1 : W := mkw 0x0033efbf001fbc00 0x0079ffff001ffc00

def z2 : W := mkw 0x54007a2294522a2a 0x7feffa239c723e3f

def z3 : W := mkw 0x6044df40f81b43b0 0xe075ffc0f81fc3f0

def z4 : W := mkw 0x9891bc34c69c334c 0x9943fc3ce79c33cc

def z5 : W := mkw 0xaa0000cd29a4d4d5 0xffff07ffffffffff

def z6 : W := mkw 0xaa0ff7ffffe4d4d5 0xffffffffffffffff

def z7 : W := mkw 0x003ff7ffff6d9400 0x0191ffffffedc000

def z8 : W := mkw 0x6044df40f81b43b0 0xe004f800f80003f0

def z9 : W := mkw 0x000f85d96b200000 0x000005dc63800000

def z10 : W := mkw 0x5400080000122a2a 0x7e6e000000123e3f

def z11 : W := mkw 0x8a00000400849445 0x1e0a000000003c0f

def z12 : W := mkw 0x0000cf00001b0000 0x0000f80000000000

def z13 : W := mkw 0x0000cf00001b0000 0x0071ffc0001fc000

def z14 : W := mkw 0x00008c0000180000 0x0041fc00001c0000

def z15 : W := mkw 0xea44dfcdf9bfd7f5 0xe075ffdcfb9fc3f0

def z16 : W := mkw 0x00300804001fbc00 0x00780000001ffc00

def z17 : W := mkw 0x9881b430c680034c 0x9903fc3ce78003cc

def z18 : W := mkw 0x0001b430c6000000 0x0101fc3ce7800000

def z19 : W := mkw 0x0004d740f8000000 0x0001ffc0f8000000

def z20 : W := mkw 0x000ff732d6400000 0x0000f80000000000

def z21 : W := mkw 0xaa0000040084d4d5 0xfe7e0000001fffff

def z22 : W := mkw 0x2000004028004090 0xffff07e3fc7fffff

def z23 : W := mkw 0x54007a2294522a2a 0x66acfa0318620c33

def z24 : W := mkw 0x4400420210420822 0x66ac020318620c33

def z25 : W := mkw 0x60441040f80043b0 0xe0040000f80003f0

def z26 : W := mkw 0x4044df00d01b0320 0x0000f80000000000

def z27 : W := mkw 0x140020220440280a 0x1f8a002304603c0f

def z28 : W := mkw 0x2044854068094190 0x801005c0600dc1c0

def z29 : W := mkw 0x0003e7bb00000000 0x0001ffff00000000

def z30 : W := mkw 0x000c1040ff600000 0x01800000ffe00000

def z31 : W := mkw 0x000e43cb39600000 0x008003c318600000

def z32 : W := mkw 0xdc91fe36d6de3b6e 0xffeffe3ffffe3fff

def z33 : W := mkw 0x000000c929200000 0x018107ffffe00000

def z34 : W := mkw 0x4433efbf105fbc22 0x66fdffff187ffc33

def z35 : W := mkw 0x60444340380340b0 0x603403c01803c030

def z36 : W := mkw 0x4044df40f81b0320 0x0001ffc0f8000000

def z37 : W := mkw 0xaa0000040084d4d5 0x80100000000dc1c0

def z38 : W := mkw 0x0000000000000000 0x7fef02239c723e3f

def z39 : W := mkw 0x40005a0090120220 0x6065fa0098120230

def z40 : W := mkw 0x000b20bb07600000 0x0180003f07e00000

def z41 : W := mkw 0x98900804009c334c 0x98420000001c33cc

def z42 : W := mkw 0xf8d5ff74fe9f73fc 0xf977fffcff9ff3fc

def z43 : W := mkw 0x8800000400841044 0x9943043ce79c33cc

def z44 : W := mkw 0x98801004c684134c 0x9943043ce79c33cc

def z45 : W := mkw 0x2044d740f8094190 0x8011ffc0f80dc1c0

def z46 : W := mkw 0xaa2243cf29a7dcd5 0xffff07ffffffffff

def z47 : W := mkw 0x222243cb2923cc91 0x66bc03c31863cc33

def z48 : W := mkw 0x1000382084102208 0x1943f8208410320c

def z49 : W := mkw 0x220000c92920c491 0x66bc03c31863cc33

def z50 : W := mkw 0x000ff7fbff600000 0x7feffffffff23e3f

def z51 : W := mkw 0x000ff732d6400000 0x0181fa239c600000

def z52 : W := mkw 0x0022cf8b001b8c00 0x0079ffc3001fcc00

def z53 : W := mkw 0x0000722294400000 0x0181fa239c600000

def z54 : W := mkw 0x540ffffbff722a2a 0x7feffffffff23e3f

def z55 : W := mkw 0xea441040f9a043f5 0xff860000ffe003ff

def z56 : W := mkw 0xea44dfcdf9bfd7f5 0xffffffffffffffff

def z57 : W := mkw 0x0000080000122800 0x0068000000123c00

def z58 : W := mkw 0x0003f7bb94400000 0x0181ffff9c600000

def z59 : W := mkw 0x0022438b00038c00 0x003803c30003cc00

def z60 : W := mkw 0x88b3859d428d9544 0x801005dc638dc1c0

def z61 : W := mkw 0x20449d40e8194390 0x8051fdc0e01dc3c0

def z62 : W := mkw 0x0033ef32001b2800 0x0069fa2300123c00

def z63 : W := mkw 0x0011bc34c61c3000 0x0141fc3ce79c3000

def z64 : W := mkw 0x88918414428c1144 0x8000041c638c01c0

def z65 : W := mkw 0xba91bcfdefbcf7dd 0xffffffffffffffff

def z66 : W := mkw 0x604ffffbff7b43b0 0xe1f5ffffffffc3f0

def z67 : W := mkw 0x540010009440022a 0x7f8600009c60023f

def z68 : W := mkw 0x60441840f81b43b0 0xe0740000f81fc3f0

def z69 : W := mkw 0xaa0000040084d4d5 0xffff02239c7fffff

def z70 : W := mkw 0xaa0b20ff2fe4d4d5 0xffff07ffffffffff

def z71 : W := mkw 0x1011bc34841c3208 0x1943fc3c841c320c

def z72 : W := mkw 0x003befbf077fbc00 0x01f9ffff07fffc00

def z73 : W := mkw 0x0000df00c01b0300 0x8071ffc0e01fc3c0

def z74 : W := mkw 0x50d5ff30d61b2328 0x0000f80000000000

def z75 : W := mkw 0x000e43cb39600000 0x018107ffffe00000

def z76 : W := mkw 0x989ffffffffc334c 0x99c3fffffffc33cc

def z77 : W := mkw 0x0033859d000d9400 0x001005dc000dc000

def z78 : W := mkw 0x5433ffbf945fbe2a 0x7fffffff9c7ffe3f

def z79 : W := mkw 0xdc91bc34d6dc336e 0xffc7fc3cfffc33ff

def z80 : W := mkw 0x4077ff32d01b2b20 0x0000f80000000000

def z81 : W := mkw 0x000be7bb07600000 0x0181ffff07e00000

def z82 : W := mkw 0x8800008d00849444 0x997b07ffe79fffcc

def z83 : W := mkw 0x0033cf9d001f9400 0x0071ffdc001fc000

def z84 : W := mkw 0x0011acbd001cb400 0x0079ffff001ffc00

def z85 : W := mkw 0xb8d5bd74ee9d73dc 0x9953fdfce79df3cc

def z86 : W := mkw 0x0000302084000000 0x0101f82084000000

def z87 : W := mkw 0x604edfcbf97b43b0 0xe0f5ffc3f87fc3f0

def z88 : W := mkw 0x0003efbb001b0000 0x0071ffff001fc000

def z89 : W := mkw 0x0001841042000000 0x0000041c63800000

def z90 : W := mkw 0x6077fffff81fffb0 0xe07dfffff81ffff0

def z91 : W := mkw 0x0011ac34001c3000 0x0041fc3c001c3000

def z92 : W := mkw 0x98b3ffbfc69fbf4c 0x997bffffe79fffcc

def z93 : W := mkw 0x00009c00c0180300 0x8041fc00e01c03c0

def z94 : W := mkw 0x7444df40f81b6bba 0xfe7fffc0f81fffff

def z95 : W := mkw 0xaa00004029a040d5 0xff860000ffe003ff

def z96 : W := mkw 0x6044df40f81b43b0 0x8010fdc0600dc1c0

def z97 : W := mkw 0x880ff7ffffe41044 0x99c3fffffffc33cc

def z98 : W := mkw 0x00324b8f001fbc00 0x007803c3001ffc00

def z99 : W := mkw 0x7444ff62fc5b6bba 0xffffffe3fc7fffff

def z100 : W := mkw 0x604ff7fbff6043b0 0xe185ffffffe003f0

def z101 : W := mkw 0x0000cf8d001f9400 0x0079ffff001ffc00

def z102 : W := mkw 0x0004df40f8180300 0x8041ffc0f81c03c0

def z103 : W := mkw 0x4000df00901b0220 0x6075ffc0981fc230

def z104 : W := mkw 0x9891a434468c314c 0x9902043c678c31cc

def z105 : W := mkw 0x989120340684304c 0x1902003c0780300c

def z106 : W := mkw 0x2000004028004090 0xe07507c0f81fc3f0

def z107 : W := mkw 0x003320bf0004bc00 0x0008003f00003c00

def z108 : W := mkw 0x989138348694324c 0x1943f83c8790320c

def z109 : W := mkw 0x40441000d0000320 0x0000000000000000

def z110 : W := mkw 0xaa0ff7ffffe4d4d5 0x8191ffffffedc1c0

def z111 : W := mkw 0x404ffffbff7b0320 0x0181ffffffe00000

def z112 : W := mkw 0x109fff32d6582308 0x0000f80000000000

def z113 : W := mkw 0x54007aebbd722a2a 0x7feffffffff23e3f

def z114 : W := mkw 0x000c10c9ff600000 0x018107ffffe00000

def z115 : W := mkw 0x88919c14c29c1344 0x8041fc1ce39c03c0

def z116 : W := mkw 0xba0038edadb4f6dd 0xffffffffffffffff

def z117 : W := mkw 0x8a00008d01a49445 0x1f8a003f07e03c0f

def z118 : W := mkw 0x000fe7fb6b200000 0x0001ffff63800000

def z119 : W := mkw 0x6444df42f85b4bb2 0xe6fdffc3f87fcff3

def z120 : W := mkw 0x60400800001b43b0 0xe0740000001fc3f0

def z121 : W := mkw 0x1033ffbf841fbe08 0x197bffff841ffe0c

def z122 : W := mkw 0x0033ffbf945fbc00 0x01f9ffff9c7ffc00

def z123 : W := mkw 0x98801000c680034c 0x99020000e78003cc

def z124 : W := mkw 0x9891bc30c698234c 0x9902f800e78003cc

def z125 : W := mkw 0xaa0f85dd6ba4d4d5 0x801005dc638dc1c0

def z126 : W := mkw 0x5404ff62fc522a2a 0x7fefffe3fc723e3f

def z127 : W := mkw 0x60449540f80943b0 0xe01405c0f80dc3f0

def z128 : W := mkw 0x60444b40381b43b0 0xe07403c0181fc3f0

def z129 : W := mkw 0xea4fffffffffd7f5 0xffffffffffffffff

def z130 : W := mkw 0xea44df44f89fd7f5 0xfe7fffc0f81fffff

def z131 : W := mkw 0x140ff7fbff60280a 0x1f8bffffffe03c0f

def z132 : W := mkw 0xaa33efff29bffcd5 0xffffffffffffffff

def z133 : W := mkw 0x50007a2094122228 0x7967fa209c12323c

def z134 : W := mkw 0x0000004028000000 0x000107c0f8000000

def z135 : W := mkw 0x54007a2294522a2a 0x0000f80000000000

def z136 : W := mkw 0x540010009440022a 0x0000000000000000

def z137 : W := mkw 0x0033ef32001b2800 0x0000f80000000000

def z138 : W := mkw 0x6066dfcbf81bcfb0 0xe07dffc3f81fcff0

def z139 : W := mkw 0x744ffffbff7b6bba 0xffffffffffffffff

def z140 : W := mkw 0x6077ff72f81b6bb0 0xe075ffc0f81fc3f0

def z141 : W := mkw 0x000db470ff600000 0x0181fc3cffe00000

def z142 : W := mkw 0xba801040efa043dd 0xff860000ffe003ff

def z143 : W := mkw 0x0001a43000000000 0x0001fc3c00000000

def z144 : W := mkw 0x0001f632d6400000 0x0181fe3fffe00000

def z145 : W := mkw 0x000000c929200000 0x008003c318600000

def z146 : W := mkw 0x5433ff32945b2a2a 0x0000f80000000000

def z147 : W := mkw 0x9c91bc36c6dc3b4e 0x9fcbfc3fe7fc3fcf

def z148 : W := mkw 0x8a0ff7ffffe49445 0x1f8bffffffe03c0f

def z149 : W := mkw 0x000f95d9ff600000 0x018005dcffe00000

def z150 : W := mkw 0x7444df40fc5b43ba 0xfff7ffc0fc7fc3ff

def z151 : W := mkw 0x98b3bcbfc69cbf4c 0x994bfc3fe79c3fcc

def z152 : W := mkw 0x14006a220452280a 0x1febfa2304723c0f

def z153 : W := mkw 0x0000ef22001b2800 0x0079ffe3001ffc00

def z154 : W := mkw 0x540010009440022a 0x7fef02239c723e3f

def z155 : W := mkw 0x98b1bc34c69fbf4c 0x997bfc3ce79fffcc

def z156 : W := mkw 0x0000850000090000 0x001005c0000dc000

def z157 : W := mkw 0x40007a2290122a20 0x606dfa2398123e30

def z158 : W := mkw 0x0000000000000000 0x0000000000000000

def z159 : W := mkw 0x0033ef32001b2800 0x0071ffc0001fc000

def z160 : W := mkw 0x604c1040ff6043b0 0xe1840000ffe003f0

def z161 : W := mkw 0x8801b434c6841044 0x9943fc3ce79c33cc

def z162 : W := mkw 0xd891fe34d69e336c 0xf967fe3cff9e33fc

def z163 : W := mkw 0x0044850040090100 0x0000000000000000

def z164 : W := mkw 0x00006a2200122800 0x0000f80000000000

def z165 : W := mkw 0x0004434038000000 0x000003c018000000

def z166 : W := mkw 0x8891ac34429c3144 0x8041fc3c639c31c0

def z167 : W := mkw 0x1000382084102208 0x0000f80000000000

def z168 : W := mkw 0x00006a2200122800 0x0069fa2300123c00

def z169 : W := mkw 0x5401fe32d6522a2a 0x7feffe3ffff23e3f

def z170 : W := mkw 0xdc91bc34c69e3b6e 0xff6ffc3ce79e3fff

def z171 : W := mkw 0x60005a40b81242b0 0xe075ffc0f81fc3f0

def z172 : W := mkw 0xfe007aefbdf6feff 0xffffffffffffffff

def z173 : W := mkw 0xaa0000cd29a4d4d5 0xfefe03c3187fffff

def z174 : W := mkw 0x98b320bf0684bc4c 0x190a003f07803c0c

def z175 : W := mkw 0x6040cf00001b43b0 0xe075ffc0001fc3f0

def z176 : W := mkw 0x74407a22945b6bba 0xfffffa239c7fffff

def z177 : W := mkw 0x8800000400841044 0xffef063ffffe3fff

def z178 : W := mkw 0x000e73ebbd600000 0x0181fbe39c600000

def z179 : W := mkw 0x1091bc30c6182308 0x0000f80000000000

def z180 : W := mkw 0x000fc7db7b600000 0x008007df7be00000

def z181 : W := mkw 0x540ffffbff722a2a 0x0181ffffffe00000

def z182 : W := mkw 0xea4410cdf9a4d7f5 0xffff07ffffffffff

def z183 : W := mkw 0x204ff7fbff694190 0x8191ffffffedc1c0

def z184 : W := mkw 0x0001b430c6000000 0x0000f80000000000

def z185 : W := mkw 0x0033efbb001bac00 0x0038fbc30003cc00

def z186 : W := mkw 0x0023e7bb00038c00 0x0039ffff0003cc00

def z187 : W := mkw 0x00006a2200122800 0x7feffa239c723e3f

def z188 : W := mkw 0x1000382084102208 0x7feffa239c723e3f

def z189 : W := mkw 0x0033a5bf000dbc00 0x001805ff000dfc00

def z190 : W := mkw 0x0000000000000000 0x1f8a002304603c0f

def z191 : W := mkw 0x7477fffffc5fffba 0xfffffffffc7fffff

def z192 : W := mkw 0xa8000044288450d4 0xf97707fcff9ff3fc

def z193 : W := mkw 0x003fffffff7fbc00 0x01f9fffffffffc00

def z194 : W := mkw 0x140000000000280a 0x1e0a000000003c0f

def z195 : W := mkw 0xbe0020ef2de4fcdf 0xffff07ffffffffff

def z196 : W := mkw 0xaa00008d01a4d4d5 0xfffe003f07ffffff

def z197 : W := mkw 0xaa33efff29bffcd5 0x8079ffff639ffdc0

def z198 : W := mkw 0x989ff7ffffe4304c 0x1983ffffffe0300c

def z199 : W := mkw 0x604ff7fbff6340b0 0x61b5ffffffe3c030

def z200 : W := mkw 0xaa3ffffffffffcd5 0xffffffffffffffff

def z201 : W := mkw 0x0004854068000000 0x000005c060000000

def z202 : W := mkw 0x220ff7fbff60c491 0x67bdffffffe3cc33

def z203 : W := mkw 0x00001000c0000300 0x80000000e00003c0

def z204 : W := mkw 0xaa0c10cdffe4d4d5 0xffff07ffffffffff

def z205 : W := mkw 0x5411fe36945e3a2a 0x7feffe3f9c7e3e3f

def z206 : W := mkw 0xaa9184dd6bacd5d5 0x801005dc638dc1c0

def z207 : W := mkw 0x98bfffffffffbf4c 0x99fbffffffffffcc

def z208 : W := mkw 0x1000080000102208 0x184200000010320c

def z209 : W := mkw 0xaa3385dd29add4d5 0x801005dc638dc1c0

def z210 : W := mkw 0x8a00008d01a49445 0x0000001c03800000

def z211 : W := mkw 0xaa0000cd29a4d4d5 0x807907ff639ffdc0

def z212 : W := mkw 0x0000008d00049400 0x001005dc000dc000

def z213 : W := mkw 0x0000008d00049400 0x007907ff001ffc00

def z214 : W := mkw 0x9a91bcbdc7bcb74d 0x9fcbfc3fe7fc3fcf

def z215 : W := mkw 0x0004df40f81b0000 0x0071ffc0f81fc000

def z216 : W := mkw 0x60405a00901b43b0 0xe075fa00981fc3f0

def z217 : W := mkw 0xd8d5ff34d69f336c 0x9943fc3ce79c33cc

def z218 : W := mkw 0x5400282204522a2a 0x7fee002304723e3f

def z219 : W := mkw 0x60445340f80343b0 0xe03403c0f803c3f0

def z220 : W := mkw 0x4400420210420822 0x0000000000000000

def z221 : W := mkw 0x2040000000094190 0x80100000000dc1c0

def z222 : W := mkw 0x000fd7d9fb200000 0x0001ffdcfb800000

def z223 : W := mkw 0x220e43cb3960c491 0x66bc03c31863cc33

def z224 : W := mkw 0x0000008900000000 0x000107ff00000000

def z225 : W := mkw 0x0000100094400000 0x018000009c600000

def z226 : W := mkw 0x4000080000120220 0x6064000000120230

def z227 : W := mkw 0x889f85dd6bac1144 0x800005dc638c01c0

def z228 : W := mkw 0x00004a0000120000 0x0061fa0000120000

def z229 : W := mkw 0x0003e7fb29200000 0x0181ffffffe00000

def z230 : W := mkw 0xfe44ffeffdffffff 0xffffffffffffffff

def z231 : W := mkw 0x140b20bb0760280a 0x1f8a003f07e03c0f

def z232 : W := mkw 0x88918414428c1144 0x9943043ce79c33cc

def z233 : W := mkw 0x4044430010030020 0x0000000000000000

def z234 : W := mkw 0x9a9120bd07a4b44d 0x1f8a003f07e03c0f

def z235 : W := mkw 0x624443c93923c4b1 0x66bc03c31863cc33

def z236 : W := mkw 0x60400840281b43b0 0xe07507c0f81fc3f0

def z237 : W := mkw 0xaa0000cd29a4d4d5 0xff9605dcffedc3ff

def z238 : W := mkw 0x8891001402841044 0x0000001c03800000

def z239 : W := mkw 0x5400302294402a2a 0x7f8e00239c603e3f

def z240 : W := mkw 0x000ff772fe400000 0x0001ffc0f8000000

def z241 : W := mkw 0x8891b434c68c1144 0x8101fc3ce78c01c0

def z242 : W := mkw 0x0007f7fbf8000000 0x0001fffff8000000

def z243 : W := mkw 0xfe0ffffffff6feff 0xffffffffffffffff

def z244 : W := mkw 0xf8d1bc34c69f73fc 0xf977fc3ce79ff3fc

def z245 : W := mkw 0xaa0000040084d4d5 0xff7f043ce79fffff

def z246 : W := mkw 0x8a00000001a00045 0x1f82000007e0000f

def z247 : W := mkw 0x140000000440000a 0x1f8200000460000f

def z248 : W := mkw 0x40005a0090120220 0x7feffa239c723e3f

def z249 : W := mkw 0x60440040380040b0 0x6004000018000030

def z250 : W := mkw 0x0003f7bbc6000000 0x0101ffffe7800000

def z251 : W := mkw 0x000ff7fbff600000 0x0080fbc318600000

def z252 : W := mkw 0x98803820c690234c 0x9943f820e79033cc

def z253 : W := mkw 0x4000100090000220 0x6004000098000230

def z254 : W := mkw 0x00306a26001fbc00 0x0079fa23001ffc00

def z255 : W := mkw 0x000fb5f9ef200000 0x0101fdfce7800000

def z256 : W := mkw 0x0000420210400000 0x0080020318600000

def z257 : W := mkw 0x98903824849c334c 0x9943f820841c33cc

def z258 : W := mkw 0xf8d5bc74fe9c73fc 0xf947fc3cff9c33fc

def z259 : W := mkw 0x0033adbd001db400 0x0051fdfc001df000

def z260 : W := mkw 0xee0042cf39e6dcf7 0xffff07ffffffffff

def z261 : W := mkw 0xfe001040bde042ff 0xff860000ffe003ff

def z262 : W := mkw 0x98b3efbf069fbc4c 0x197bffff079ffc0c

def z263 : W := mkw 0x980038248494324c 0x9943fc3ce79c33cc

def z264 : W := mkw 0xaa0c1040ffe040d5 0xff860000ffe003ff

def z265 : W := mkw 0xbab3ffffefbfffdd 0xffffffffffffffff

def z266 : W := mkw 0x003fefff397fbc00 0x00f9ffff187ffc00

def z267 : W := mkw 0x0000282000102000 0x0041f82000103000

def z268 : W := mkw 0x2044854068094190 0xe07507c0f81fc3f0

def z269 : W := mkw 0x0003859900000000 0x000005dc00000000

def z270 : W := mkw 0x0001bc30c6180300 0x8141fc3ce79c03c0

def z271 : W := mkw 0x5400382084122a2a 0x7f6ff82084123e3f

def z272 : W := mkw 0x54007a2294522a2a 0x7e6ef80000123e3f

def z273 : W := mkw 0x540ff7fbff60022a 0x7f87ffffffe0023f

def z274 : W := mkw 0xba8010cdefa4d7dd 0xffff07ffffffffff

def z275 : W := mkw 0x003fff32d65b2800 0x0000f80000000000

def z276 : W := mkw 0x54004a0210522a2a 0x7eee020318723e3f

def z277 : W := mkw 0x0400000200400802 0x0688000300600c03

def z278 : W := mkw 0x6044cf40381b40b0 0x6075ffc0181fc030

def z279 : W := mkw 0x604cdf40ff7b43b0 0xe1f5ffc0ffffc3f0

def z280 : W := mkw 0xaa0000cd29a4d4d5 0x801005dc638dc1c0

def z281 : W := mkw 0x5403ffbb94522a2a 0x7fefffff9c723e3f

def z282 : W := mkw 0x5400180094522a2a 0x7fee00009c723e3f

def z283 : W := mkw 0x8a33efbf01bfbc45 0x1ffbffff07fffc0f

def z284 : W := mkw 0x6077efff381ffcb0 0x607dffff181ffc30

def z285 : W := mkw 0x0033e7bf0004bc00 0x0009ffff00003c00

def z286 : W := mkw 0x5433ff32945b2a2a 0x7feffa239c723e3f

def z287 : W := mkw 0x000000c929200000 0x7fef07fffff23e3f

def z288 : W := mkw 0xdc807a22d6d22b6e 0xffeffa23fff23fff

def z289 : W := mkw 0x74447b62bc536aba 0x7ffffbe39c73fe3f

def z290 : W := mkw 0xdc007a2694d63a6e 0xffeffe3ffffe3fff

def z291 : W := mkw 0x140072229440280a 0x1f8bfa239c603c0f

def z292 : W := mkw 0x0022438f00079c00 0x007907ff001ffc00

def z293 : W := mkw 0x220000c92920c491 0x001001c00001c000

def z294 : W := mkw 0x8800000400841044 0x98420000001c33cc

def z295 : W := mkw 0x003b20bf0764bc00 0x0188003f07e03c00

def z296 : W := mkw 0x8a3320bf01a4bc45 0x1f8a003f07e03c0f

def z297 : W := mkw 0x000ffffbff780300 0x81c1fffffffc03c0

def z298 : W := mkw 0x6045ff70fe1b43b0 0xe175fffcff9fc3f0

def z299 : W := mkw 0x0000008900008400 0x003803c30003cc00

def z300 : W := mkw 0x0011203400043000 0x0000003c00003000

def z301 : W := mkw 0xea005acdb9b6d6f5 0xffffffffffffffff

def z302 : W := mkw 0x0000520090000000 0x0001fa0098000000

def z303 : W := mkw 0x000ff7bbd7600000 0x0180f83f07e00000

def z304 : W := mkw 0xaa0000c929a040d5 0xff8707ffffe003ff

def z305 : W := mkw 0xf8dfffffffff73fc 0xf9f7fffffffff3fc

def z306 : W := mkw 0xaa4485cd69add5d5 0x801005dc638dc1c0

def z307 : W := mkw 0x2000004028004090 0xe0040000f80003f0

def z308 : W := mkw 0x0001203006000000 0x0100003c07800000

def z309 : W := mkw 0x1091bc30c6182308 0x1943f8208410320c

def z310 : W := mkw 0x2233efff293ffc91 0x66fdffff187ffc33

def z311 : W := mkw 0xaa4485cd69add5d5 0xffff07ffffffffff

def z312 : W := mkw 0x6073efbf001fffb0 0xe07dffff001ffff0

def z313 : W := mkw 0x70d5ff70fe1b63b8 0xe075ffc0f81fc3f0

def z314 : W := mkw 0x0000000000000000 0x007107c0001fc000

def z315 : W := mkw 0x0031ac34001fbc00 0x0079fc3c001ffc00

def z316 : W := mkw 0xaa0f85dd6ba4d4d5 0xffff07ffffffffff

def z317 : W := mkw 0x40007a2294520220 0x61e5fa239c720230

def z318 : W := mkw 0x204f85d96b294190 0x801005dc638dc1c0

def z319 : W := mkw 0x60700804001fffb0 0xe07c0000001ffff0

def z320 : W := mkw 0x002ff7fbff638c00 0x01b9ffffffe3cc00

def z321 : W := mkw 0x604e43cb396340b0 0x60b403c31863c030

def z322 : W := mkw 0x0033efff293fbc00 0x01f9fffffffffc00

def z323 : W := mkw 0x000ff7bbd6400000 0x0001ffff00000000

def z324 : W := mkw 0x0022018900018400 0x001001c00001c000

def z325 : W := mkw 0x9891ff34c69f334c 0x9973fffce79ff3cc

def z326 : W := mkw 0x543fffffff7fbe2a 0x7ffffffffffffe3f

def z327 : W := mkw 0x003000040004bc00 0x0008000000003c00

def z328 : W := mkw 0x404fff32d65b0320 0x0000f80000000000

def z329 : W := mkw 0x88900004008c1144 0x80000000000c01c0

def z330 : W := mkw 0xea44df40f9bb43f5 0xfff7ffc0ffffc3ff

def z331 : W := mkw 0x00009400c0000000 0x0001fc00e0000000

def z332 : W := mkw 0x000ffffbff7b0000 0x01f1ffffffffc000

def z333 : W := mkw 0x8811ac34009c3044 0x9943fc3ce79c33cc

def z334 : W := mkw 0x2000cf40281b4090 0xe075ffc0f81fc3f0

def z335 : W := mkw 0x1091bc34c61c3308 0x0041fc3c001c3000

def z336 : W := mkw 0x54007a2294522a2a 0x1f8af82304603c0f

def z337 : W := mkw 0x9891ac34009c334c 0x9843fc3c001c33cc

def z338 : W := mkw 0x0022430200030800 0x0000000000000000

def z339 : W := mkw 0x0000840040080100 0x80000400600c01c0

def z340 : W := mkw 0x889ff7ffffec1144 0x8181ffffffec01c0

def z341 : W := mkw 0x000e01c929200000 0x000001c000000000

def z342 : W := mkw 0xf8c41040fe8043fc 0xf9060000ff8003fc

def z343 : W := mkw 0xdc9ffffffffe3b6e 0xffeffffffffe3fff

def z344 : W := mkw 0x40005a0090120220 0x0000f80000000000

def z345 : W := mkw 0x4400420210420822 0x7fef02239c723e3f

def z346 : W := mkw 0x6044d740f80340b0 0x6035ffc0f803c030

def z347 : W := mkw 0x2004d740f8004090 0xe075ffc0f81fc3f0

def z348 : W := mkw 0x00100804001c3000 0x00400000001c3000

def z349 : W := mkw 0x5444ff22d45b2b2a 0x0000f80000000000

def z350 : W := mkw 0x0000000000000000 0x194300208410320c

def z351 : W := mkw 0x2044cf40681b4190 0x8071ffc0601fc1c0

def z352 : W := mkw 0x0004d700d0000000 0x0000f80000000000

def z353 : W := mkw 0x0000722294400000 0x7feffa239c723e3f

def z354 : W := mkw 0x606643cb3803ccb0 0x603c03c31803cc30

def z355 : W := mkw 0xba900804009cf7dd 0xfe7e0000001fffff

def z356 : W := mkw 0x8880000042800144 0x80000000638001c0

def z357 : W := mkw 0xaa0000c929a0c4d5 0xffbe03c3ffe3cfff

def z358 : W := mkw 0x0001b4f9ef200000 0x0181ffffffe00000

def z359 : W := mkw 0x0000000000000000 0x66ac020318620c33

def z360 : W := mkw 0xfe0008040096feff 0xfe7e0000001fffff

def z361 : W := mkw 0x000f851042000000 0x0000000000000000

def z362 : W := mkw 0xaa11acfd29bcf4d5 0xffffffffffffffff

def z363 : W := mkw 0x9891bc34c69c334c 0x1902f83c0780300c

def z364 : W := mkw 0x10b3ffbfc61fbf08 0x0079ffff001ffc00

def z365 : W := mkw 0x0011bc34c01c3300 0x8041fc3ce01c33c0

def z366 : W := mkw 0x5400fe22d45a2b2a 0xffeffe23fc7e3fff

def z367 : W := mkw 0x20009c40e8184390 0xe075ffc0f81fc3f0

def z368 : W := mkw 0x5491fe32d65a2b2a 0x0000f80000000000

def z369 : W := mkw 0x0033009d00049400 0x0000001c00000000

def z370 : W := mkw 0x4004df40f8120220 0x6065ffc0f8120230

def z371 : W := mkw 0xaa00004029a040d5 0xfff707c0ffffc3ff

def z372 : W := mkw 0x0011ef34001f3000 0x0071fffc001ff000

def z373 : W := mkw 0x00001000c6000000 0x01000000e7800000

def z374 : W := mkw 0x0000008d00049400 0x0008003f00003c00

def z375 : W := mkw 0x54007aaf9456be2a 0x7fffffff9c7ffe3f

def z376 : W := mkw 0x6044c740780b41b0 0xe03407c0780fc1f0

def z377 : W := mkw 0x60400000000340b0 0x603400000003c030

def z378 : W := mkw 0x220000c92920c491 0x67bd07ffffe3cc33

def z379 : W := mkw 0x64444342384348b2 0x66bc03c31863cc33

def z380 : W := mkw 0x54307a26945fbe2a 0x7ffffa239c7ffe3f

def z381 : W := mkw 0x0033efbf001fbc00 0x0008f83f00003c00

def z382 : W := mkw 0xaa0072efbde4d4d5 0xffffffffffffffff

def z383 : W := mkw 0xba91bc74efbc73dd 0xffc7fc3cfffc33ff

def z384 : W := mkw 0xaa33efbf009ffcd5 0xfe7fffff001fffff

def z385 : W := mkw 0x988ff7fbffe0034c 0x9983ffffffe003cc

def z386 : W := mkw 0x5433ffbf945fbe2a 0x0079ffff001ffc00

def z387 : W := mkw 0x607fffffff7fffb0 0xe1fdfffffffffff0

def z388 : W := mkw 0x6044ff62fc5b43b0 0xe1f5ffe3fc7fc3f0

def z389 : W := mkw 0x8a00008d01a49445 0x9fcb043fe7fc3fcf

def z390 : W := mkw 0xea400804009fd7f5 0xfe7e0000001fffff

def z391 : W := mkw 0xf8d4df44f89f73fc 0xf877ffc0f81ff3fc

def z392 : W := mkw 0x220000c92920c491 0x7fff03e39c73fe3f

def z393 : W := mkw 0x0033e7bf000d9400 0x0011ffff000dc000

def z394 : W := mkw 0x8800000400841044 0x8000041c638c01c0

def z395 : W := mkw 0x003320bf0004bc00 0x007907ff001ffc00

def z396 : W := mkw 0x0033efbf001fbc00 0x0010fddc000dc000

def z397 : W := mkw 0x000ff732d6400000 0x0101fc3ce7800000

def z398 : W := mkw 0x400ffffbff720220 0x61e5fffffff20230

def z399 : W := mkw 0x0011ee36001e3800 0x0069fe3f001e3c00

def z400 : W := mkw 0xfe91fefffffeffff 0xffffffffffffffff

def z401 : W := mkw 0x000fe7fb39600000 0x0081ffff18600000

def z402 : W := mkw 0x200000c929204090 0xe1f507ffffffc3f0

def z403 : W := mkw 0xfe33ffffbdfffeff 0xffffffffffffffff

def z404 : W := mkw 0x000a008b01600000 0x0080000300600000

def z405 : W := mkw 0x0000202200002800 0x0008002300003c00

def z406 : W := mkw 0x8800000000800044 0x99020000e78003cc

def z407 : W := mkw 0x54007a2294522a2a 0x6065fa0098120230

def z408 : W := mkw 0x76007aebbd72eebb 0x7ffffbe39c73fe3f

def z409 : W := mkw 0x988000000080034c 0x98020000000003cc

def z410 : W := mkw 0x98809c00c698034c 0x9943fc00e79c03cc

def z411 : W := mkw 0x440ff7fbff620822 0x67adffffffe20c33

def z412 : W := mkw 0x88b3efbf429fbd44 0x8079ffff639ffdc0

def z413 : W := mkw 0x6044dfcdf81fd7b0 0xe07dfffff81ffff0

def z414 : W := mkw 0x1433efbf045fbc0a 0x1ffbffff047ffc0f

def z415 : W := mkw 0x6055ff74f81f73b0 0xe075fffcf81ff3f0

def z416 : W := mkw 0x220000cd2924d491 0x66fd07ff187ffc33

def z417 : W := mkw 0x000000cd29249400 0x01f907fffffffc00

def z418 : W := mkw 0x0033ffbfc61fbc00 0x0179ffffe79ffc00

def z419 : W := mkw 0x003ff7ffff64bc00 0x0189ffffffe03c00

def z420 : W := mkw 0x000e430210400000 0x0000000000000000

def z421 : W := mkw 0xfe007a2694d6feff 0xfffffa239c7fffff

def z422 : W := mkw 0x7444ff62fc5b6bba 0xe075ffc0f81fc3f0

def z423 : W := mkw 0x60400000000043b0 0xe0040000000003f0

def z424 : W := mkw 0x74447a62fc526bba 0xffeffa23fc723fff

def z425 : W := mkw 0x00338d9d001fbc00 0x007805dc001ffc00

def z426 : W := mkw 0x54227bab9453ae2a 0x7ffffbe39c73fe3f

def z427 : W := mkw 0x9895ff74fe9c334c 0x9943fffcff9c33cc

def z428 : W := mkw 0x1091203006002008 0x0000000000000000

def z429 : W := mkw 0x000c1000d6400000 0x0000000000000000

def z430 : W := mkw 0x9891bc34c69c334c 0x9842f800001c33cc

def z431 : W := mkw 0x0011ac3000182000 0x0000f80000000000

def z432 : W := mkw 0x540038209450222a 0x7fc7f8209c70323f

def z433 : W := mkw 0xaa300804009ffcd5 0xfe7e0000001fffff

def z434 : W := mkw 0xba91bcfdefbcf7dd 0x9953fdfce79df3cc

def z435 : W := mkw 0xf8c4df40fe9b43fc 0xf977ffc0ff9fc3fc

def z436 : W := mkw 0x000072ebbd600000 0x0181ffffffe00000

def z437 : W := mkw 0x0033203200002800 0x0000000000000000

def z438 : W := mkw 0x0033efbf001fbc00 0x7fffffff9c7ffe3f

def z439 : W := mkw 0x0033ffbfc01fbf00 0x8079ffffe01fffc0

def z440 : W := mkw 0x000b72bb97600000 0x0181fa3f9fe00000

def z441 : W := mkw 0x5444ff22d45b2b2a 0x7feffa239c723e3f

def z442 : W := mkw 0x88009c04c09c1344 0x9943fc3ce79c33cc

def z443 : W := mkw 0x9891fe36d6dc334c 0x99c3fe3ffffc33cc

def z444 : W := mkw 0x2044004068004190 0x80000000600001c0

def z445 : W := mkw 0x74441040fc4043ba 0xff860000fc6003ff

def z446 : W := mkw 0x4077ffbfd01fbf20 0x0079ffff001ffc00

def z447 : W := mkw 0x00041040f8000000 0x00000000f8000000

def z448 : W := mkw 0x98b00804009fbf4c 0x987a0000001fffcc

def z449 : W := mkw 0x00226bab0013ac00 0x0079fbe30013fc00

def z450 : W := mkw 0x0005f770fe000000 0x0101fffcff800000

def z451 : W := mkw 0xaa0000442884d4d5 0xfe7f07c0f81fffff

def z452 : W := mkw 0x989fff36d6dc334c 0x9943fc3ce79c33cc

def z453 : W := mkw 0x5491fe32d65a2b2a 0x7feffa239c723e3f

def z454 : W := mkw 0x8833efbf009fbc44 0x997bffffe79fffcc

def z455 : W := mkw 0x00009c00c0180300 0x0000f80000000000

def z456 : W := mkw 0xaa9184dd6bacd5d5 0xffff07ffffffffff

def z457 : W := mkw 0x540062221442282a 0x7fae02231c623c3f

def z458 : W := mkw 0x4033ffbf901fbe20 0x607dffff981ffe30

def z459 : W := mkw 0xaa3385dd29add4d5 0xffff07ffffffffff

def z460 : W := mkw 0xaa0000cd29a4d4d5 0x995305fce79df3cc

def z461 : W := mkw 0x000f30fbff600000 0x0180003fffe00000

def z462 : W := mkw 0x5400520294420a2a 0x7fae02039c620e3f

def z463 : W := mkw 0x0033859d000d9400 0x007907ff001ffc00

def z464 : W := mkw 0x4000420010020020 0x6024020018020030

def z465 : W := mkw 0x0000430000030000 0x003003c00003c000

def z466 : W := mkw 0xaa03e7ff29a4d4d5 0xffffffffffffffff

def z467 : W := mkw 0x5400080000122a2a 0x0000000000000000

def z468 : W := mkw 0x60444340380340b0 0xe07507c0f81fc3f0

def z469 : W := mkw 0x2000000000004090 0xe0740000001fc3f0

def z470 : W := mkw 0x98900804009c334c 0x9943043ce79c33cc

def z471 : W := mkw 0x988c1040ffe0034c 0x99820000ffe003cc

def z472 : W := mkw 0x0033c79f000f9c00 0x003807df000fcc00

def z473 : W := mkw 0x54006a2200122a2a 0x7e6ffa2300123e3f

def z474 : W := mkw 0x98912834069c334c 0x9942003c079c33cc

def z475 : W := mkw 0xaa00cfcd29bfd4d5 0xffffffffffffffff

def z476 : W := mkw 0x60449c40f81843b0 0xe045fc00f81c03f0

def z477 : W := mkw 0x003328bf001fbc00 0x0078003f001ffc00

def z478 : W := mkw 0x0000000000000000 0x6065020098120230

def z479 : W := mkw 0xfe0010cdbde4d6ff 0xffff07ffffffffff

def z480 : W := mkw 0x1091bc30c6182308 0x0101fc3ce7800000

def z481 : W := mkw 0x000bb4bbc7600000 0x0181fc3fe7e00000

def z482 : W := mkw 0x6044ff62f81b6bb0 0xe07dffe3f81ffff0

def z483 : W := mkw 0x660042cb3962ccb3 0x66bc03c31863cc33

def z484 : W := mkw 0x9e0020af05e4bc4f 0x1f8a003f07e03c0f

def z485 : W := mkw 0xdc907a2694de3b6e 0xffeffa239c7e3fff

def z486 : W := mkw 0x8a0b20bf07e49445 0x1f8a003f07e03c0f

def z487 : W := mkw 0x4044df00d01b0320 0x6065fa0098120230

def z488 : W := mkw 0x0003e7bf00049400 0x0079ffff001ffc00

def z489 : W := mkw 0x540c7a62ff722a2a 0x7feffa23fff23e3f

def z490 : W := mkw 0x9891ac34069c304c 0x1943fc3c079c300c

def z491 : W := mkw 0x5433efbf001fbe2a 0x7e7fffff001ffe3f

def z492 : W := mkw 0x000b20fb2f600000 0x018107ffffe00000

def z493 : W := mkw 0xba9008cd29bcf7dd 0xffff07ffffffffff

def z494 : W := mkw 0x0033efbb001b2800 0x0001ffff00000000

def z495 : W := mkw 0xaa00004429a450d5 0xffc7043cfffc33ff

def z496 : W := mkw 0x0008000007600000 0x0180000007e00000

def z497 : W := mkw 0x002e43cb39638c00 0x00b803c31863cc00

def z498 : W := mkw 0x0033851000090000 0x0000000000000000

def z499 : W := mkw 0x98909c04c09c334c 0x9843fc00e01c33cc

def z500 : W := mkw 0x989000040084304c 0x180200000000300c

def z501 : W := mkw 0x1090080000182308 0x0000000000000000

def z502 : W := mkw 0xdc900804009e3b6e 0xfe6e0000001e3fff

def z503 : W := mkw 0x0091841042080100 0x0000000000000000

def z504 : W := mkw 0x00000800001b0000 0x00700000001fc000

def z505 : W := mkw 0x9891bcbdc69cb74c 0x997bffffe79fffcc

def z506 : W := mkw 0x60441040f80043b0 0xe07507c0f81fc3f0

def z507 : W := mkw 0x6044df40f81b43b0 0xffffffe3fc7fffff

def z508 : W := mkw 0x6044df00d01b43b0 0xe074f800001fc3f0

def z509 : W := mkw 0x200ff7fbff604090 0xe1f5ffffffffc3f0

def z510 : W := mkw 0xdc801000d6c0036e 0xff860000ffe003ff

def z511 : W := mkw 0x000f63fb3f600000 0x018003ff1fe00000

def z512 : W := mkw 0x9893ffbfc69c334c 0x9943ffffe79c33cc

def z513 : W := mkw 0x0000004029200000 0x01800000ffe00000

def z514 : W := mkw 0x0000420200020800 0x0028020300020c00

def z515 : W := mkw 0x1000202004002008 0x190200200400300c

def z516 : W := mkw 0x60448d40681b43b0 0xe07405c0601fc3f0

def z517 : W := mkw 0x1001bc30c6102208 0x1943fc3ce790320c

def z518 : W := mkw 0x1000100084000208 0x190200008400020c

def z519 : W := mkw 0x000ed7cbf9600000 0x0081ffc3f8600000

def z520 : W := mkw 0x0022008b00008c00 0x0008000300000c00

def z521 : W := mkw 0x6044dfc9f93b43b0 0xe1f5ffffffffc3f0

def z522 : W := mkw 0x54007a2294522a2a 0x0181fa239c600000

def z523 : W := mkw 0x0000008d00049400 0x7fff07ff9c7ffe3f

def z524 : W := mkw 0x0000000000000000 0x80410400e01c03c0

def z525 : W := mkw 0x4400722294420822 0x67adfa239c620c33

def z526 : W := mkw 0x540000000000022a 0x7e0600000000023f

def z527 : W := mkw 0x000fa5fb6f600000 0x018005ff67e00000

def z528 : W := mkw 0x0000000000000000 0x7e6e000000123e3f

def z529 : W := mkw 0x60445a40f81243b0 0xe065fa00f81203f0

def z530 : W := mkw 0x0033ef36001f3800 0x0041fc3c001c3000

def z531 : W := mkw 0x001fffffff7c3000 0x01c1fffffffc3000

def z532 : W := mkw 0xdc91fe36d6de3b6e 0x9943fc3ce79c33cc

def z533 : W := mkw 0x98b3efbf009fbf4c 0x987bffff001fffcc

def z534 : W := mkw 0xaa00004429a4d4d5 0xfffe0000ffffffff

def z535 : W := mkw 0xaa04d7cdf9a4d4d5 0xffffffffffffffff

def z536 : W := mkw 0x2044014028014090 0x001001c00001c000

def z537 : W := mkw 0xaa0000cd29a4d4d5 0xe07507dcfb9fc3f0

def z538 : W := mkw 0x9891fe36c69e3b4c 0x996bfe3fe79e3fcc

def z539 : W := mkw 0x10007a2284122a08 0x196bfa2384123e0c

def z540 : W := mkw 0xaa0ff7fbffe040d5 0xff87ffffffe003ff

def z541 : W := mkw 0x00336abf0016bc00 0x0069fa3f00123c00

def z542 : W := mkw 0x98913034c684334c 0x9902003ce78033cc

def z543 : W := mkw 0x9891bc34c69c334c 0xffeffe3ffffe3fff

def z544 : W := mkw 0x4400000000020822 0x662c000000020c33

def z545 : W := mkw 0xaa01b4fdefa4d4d5 0xffffffffffffffff

def z546 : W := mkw 0x0000080000180300 0x80400000001c03c0

def z547 : W := mkw 0xaa000000008040d5 0xfe060000000003ff

def z548 : W := mkw 0x604fff72fe5b43b0 0xe075ffc0f81fc3f0

def z549 : W := mkw 0x44006a2210522822 0x66edfa2318723c33

def z550 : W := mkw 0x003fffbfd65fbc00 0x0079ffff001ffc00

def z551 : W := mkw 0x5400080000122a2a 0x7fef02239c723e3f

def z552 : W := mkw 0x988000000680004c 0x190200000780000c

def z553 : W := mkw 0x6047fffbf81b43b0 0xe075fffff81fc3f0

def z554 : W := mkw 0x8a00008d01a49445 0x1ffb07ff07fffc0f

def z555 : W := mkw 0xaa009ccde9bcd7d5 0xffffffffffffffff

def z556 : W := mkw 0x4044df00d01b0320 0x8041fc00e01c03c0

def z557 : W := mkw 0xaa0000cd29a4d4d5 0xff8e003fffe03fff

def z558 : W := mkw 0x6044d740f80043b0 0xe005ffc0f80003f0

def z559 : W := mkw 0x540e7bebbd722a2a 0x7feffbe39c723e3f

def z560 : W := mkw 0x000c7262ff600000 0x0181fa23ffe00000

def z561 : W := mkw 0x0000c70000000000 0x0001ffc000000000

def z562 : W := mkw 0x000e53cbff600000 0x018003c3ffe00000

def z563 : W := mkw 0x9891b434c684304c 0x1903fc3ce780300c

def z564 : W := mkw 0xaa3320ff29a4fcd5 0xffff07ffffffffff

def z565 : W := mkw 0x8800000400841044 0x1902003c0780300c

def z566 : W := mkw 0x0030088d001fbc00 0x007907ff001ffc00

def z567 : W := mkw 0x000c004039600000 0x0080000018600000

def z568 : W := mkw 0x0000000000000000 0x0101043ce7800000

def z569 : W := mkw 0x54300804001fbe2a 0x7e7e0000001ffe3f

def z570 : W := mkw 0x0000008901200000 0x0180003f07e00000

def z571 : W := mkw 0x60409c00c01b43b0 0xe075fc00e01fc3f0

def z572 : W := mkw 0x540c1040ff60022a 0x7f860000ffe0023f

def z573 : W := mkw 0x000ff7fbff600000 0x0000fddc63800000

def z574 : W := mkw 0x540fff32d6522a2a 0x0000f80000000000

def z575 : W := mkw 0x54005a0090122a2a 0x7e6ffa0098123e3f

def z576 : W := mkw 0xf8d00804009f73fc 0xf8760000001ff3fc

def z577 : W := mkw 0x000ff772ff600000 0x0180f800ffe00000

def z578 : W := mkw 0x540b7abb97722a2a 0x7feffa3f9ff23e3f

def z579 : W := mkw 0x5400ff22945b2a2a 0x7fffffe39c7ffe3f

def z580 : W := mkw 0xaa00004029a040d5 0xffef0223fff23fff

def z581 : W := mkw 0x9891bc34c69c334c 0x8000fc1c638c01c0

def z582 : W := mkw 0x989dbc74fffc334c 0x99c3fc3cfffc33cc

def z583 : W := mkw 0x0000202204400000 0x0180002304600000

def z584 : W := mkw 0xdcb3ffbfd6dfbf6e 0xffffffffffffffff

def z585 : W := mkw 0xea4443cd39a7d4f5 0xffff07ffffffffff

def z586 : W := mkw 0x6044df40f81b43b0 0x6034fbc01803c030

def z587 : W := mkw 0xaa0000cd29a4d4d5 0xfe7e05dc639fffff

def z588 : W := mkw 0x0037fffff81fbc00 0x0079fffff81ffc00

def z589 : W := mkw 0x98b3bdbdc69db74c 0x9953fdfce79df3cc

def z590 : W := mkw 0xaa0000cd29a4d4d5 0x819107ffffedc1c0

def z591 : W := mkw 0xea77fffff9bffff5 0xffffffffffffffff

def z592 : W := mkw 0xa8d585546a8d51d4 0x801005dc638dc1c0

def z593 : W := mkw 0x0013efbf001c3000 0x0041ffff001c3000

def z594 : W := mkw 0x98919414c68c134c 0x9902041ce78c03cc

def z595 : W := mkw 0x540072229440022a 0x7f87fa239c60023f

def z596 : W := mkw 0xdc917a3696d63a6e 0x7feffa3f9ff23e3f

def z597 : W := mkw 0x0000000400041000 0x0041043c001c3000

def z598 : W := mkw 0x00006aaf0016bc00 0x0079ffff001ffc00

def z599 : W := mkw 0x000000c929200000 0x000005dc63800000

def z600 : W := mkw 0xea4008cd29bfd7f5 0xffff07ffffffffff

def z601 : W := mkw 0x10007a2294502208 0x19c3fa239c70320c

def z602 : W := mkw 0x00300004000d9400 0x00100000000dc000

def z603 : W := mkw 0x4400000010400022 0x6684000018600033

def z604 : W := mkw 0x00300800001b2800 0x0000000000000000

def z605 : W := mkw 0x003fefff6b3fbc00 0x0079ffff639ffc00

def z606 : W := mkw 0x54005a009452022a 0x7fe7fa009c72023f

def z607 : W := mkw 0xe8d5df54fa9f53f4 0xe075ffdcfb9fc3f0

def z608 : W := mkw 0xaa0000cd29a4d4d5 0x7fbe03ff1fe3fc3f

def z609 : W := mkw 0x143320bf0444bc0a 0x1f8a003f04603c0f

def z610 : W := mkw 0x7044ff60fc1b63b8 0xf977ffe0fc1ff3fc

def z611 : W := mkw 0x74007a62bc526aba 0xffffffe3fc7fffff

def z612 : W := mkw 0x2077efff681ffd90 0x8079ffff601ffdc0

def z613 : W := mkw 0x000cd740ff600000 0x0181ffc0ffe00000

def z614 : W := mkw 0x98b3ff36c69f3b4c 0x9943fc3ce79c33cc

def z615 : W := mkw 0x44005a0290520a22 0x66edfa0398720e33

def z616 : W := mkw 0x98901804c69c334c 0x99420000e79c33cc

def z617 : W := mkw 0x000f85d96b200000 0x018107ffffe00000

def z618 : W := mkw 0xba91bc34c69cf7dd 0xff7ffc3ce79fffff

def z619 : W := mkw 0x4422438b10438c22 0x66bc03c31863cc33

def z620 : W := mkw 0x109ffffbff782308 0x0181ffffffe00000

def z621 : W := mkw 0x0000622200000000 0x0001fa2300000000

def z622 : W := mkw 0x0002438b00000000 0x000003c300000000

def z623 : W := mkw 0x00007a2294522800 0x01e9fa239c723c00

def z624 : W := mkw 0x0000000000000000 0x7f8600009c60023f

def z625 : W := mkw 0xe844df44f89f53f4 0xf977fffcff9ff3fc

def z626 : W := mkw 0xaa0e43cf39e4d4d5 0xffff07ffffffffff

def z627 : W := mkw 0x003363bf0007bc00 0x003803ff0003fc00

def z628 : W := mkw 0x6074df44f81fffb0 0xe07dffc0f81ffff0

def z629 : W := mkw 0xaa0000cd29a4d4d5 0x9f9a05ff67edfdcf

def z630 : W := mkw 0x40400800001b0320 0x0000000000000000

def z631 : W := mkw 0x000ffffbff722800 0x01e9fffffff23c00

def z632 : W := mkw 0x0000000400049400 0x00780000001ffc00

def z633 : W := mkw 0x0200008901208401 0x0688000300600c03

def z634 : W := mkw 0xaa3008cd29bffcd5 0xffff07ffffffffff

def z635 : W := mkw 0xaa0000cd29a4d4d5 0xe6bc07df7befcdf3

def z636 : W := mkw 0xaa00004029a040d5 0x80000000638001c0

def z637 : W := mkw 0x0003e73200000000 0x0000f80000000000

def z638 : W := mkw 0xaa006aef29b6fcd5 0xffffffffffffffff

def z639 : W := mkw 0x0003efbb00122800 0x0069ffff00123c00

def z640 : W := mkw 0x2000004028004090 0x603403c01803c030

def z641 : W := mkw 0x0004d7c9f9200000 0x0181ffffffe00000

def z642 : W := mkw 0x0000000000000000 0x0069022300123c00

def z643 : W := mkw 0x54007a2294522a2a 0x1943f8208410320c

def z644 : W := mkw 0x540fff32d6522a2a 0x7feffa239c723e3f

def z645 : W := mkw 0x8a00008d01a49445 0x7fef023f9ff23e3f

def z646 : W := mkw 0x989bbcbfc7fc334c 0x99c3fc3fe7fc33cc

def z647 : W := mkw 0x003f85dd6b2d9400 0x001005dc638dc000

def z648 : W := mkw 0x54337abf9456be2a 0x7feffa3f9c723e3f

def z649 : W := mkw 0x989120340684304c 0x9943043ce79c33cc

def z650 : W := mkw 0x54007a2294522a2a 0x7f86f8009c60023f

def z651 : W := mkw 0x100ffffbff702208 0x19c3fffffff0320c

def z652 : W := mkw 0xba9120fd2fa4f4dd 0xffff07ffffffffff

def z653 : W := mkw 0x4000de00d01a0320 0xe065fe00f81e03f0

def z654 : W := mkw 0xfe0008cd29b6feff 0xffff07ffffffffff

def z655 : W := mkw 0xba9ffffffffcf7dd 0xffffffffffffffff

def z656 : W := mkw 0x60445b40b81342b0 0x6075fbc09813c230

def z657 : W := mkw 0x000c00406b200000 0x0000000063800000

def z658 : W := mkw 0x10b3ff32c61b2b08 0x0000f80000000000

def z659 : W := mkw 0x4044df00d01b0320 0x0071ffc0001fc000

def z660 : W := mkw 0x989b20bf07e4304c 0x1982003f07e0300c

def z661 : W := mkw 0x207785dd680dd590 0x801005dc600dc1c0

def z662 : W := mkw 0x0000000000000000 0x018102239c600000

def z663 : W := mkw 0x604fdfd9fb3b43b0 0xe075ffdcfb9fc3f0

def z664 : W := mkw 0xf8f7fffffe9ffffc 0xf97fffffff9ffffc

def z665 : W := mkw 0x1400382284502a0a 0x1fcbf82384703e0f

def z666 : W := mkw 0x10801000c6000308 0x0000000000000000

def z667 : W := mkw 0x98918c14429c334c 0x9842041c639c33cc

def z668 : W := mkw 0x0030cf04001fbc00 0x0079ffc0001ffc00

def z669 : W := mkw 0x440e43cb39620822 0x66ac03c318620c33

def z670 : W := mkw 0x220000000000c491 0x663c00000003cc33

def z671 : W := mkw 0xfe007a62bdf26aff 0xffeffa23fff23fff

def z672 : W := mkw 0x880000cd29a41044 0x99c307fffffc33cc

def z673 : W := mkw 0x6244dfc9f93bc7b1 0xe6fdffc3f87fcff3

def z674 : W := mkw 0xfad5fffdffbff7fd 0xffffffffffffffff

def z675 : W := mkw 0x9c91203606c4384e 0x1f8a003f07e03c0f

def z676 : W := mkw 0x0004f762fc400000 0x0181ffe3fc600000

def z677 : W := mkw 0x2033efff281ffc90 0xe07dfffff81ffff0

def z678 : W := mkw 0x220000c92920c491 0xe6fd07c3f87fcff3

def z679 : W := mkw 0x0033ef36001fbc00 0x0078f800001ffc00

def z680 : W := mkw 0x6077dfddf81fd7b0 0xe075ffdcf81fc3f0

def z681 : W := mkw 0x0000180080100200 0x0041f80080100200

def z682 : W := mkw 0xde007aaf95f6be6f 0x7feffa3f9ff23e3f

def z683 : W := mkw 0x140020220440280a 0x0000000000000000

def z684 : W := mkw 0x0033acbf001cbc00 0x0049fc3f001c3c00

def z685 : W := mkw 0x1091bc30c6182308 0x8041fc00e01c03c0

def z686 : W := mkw 0x0020000000038c00 0x003800000003cc00

def z687 : W := mkw 0x200000cd2804d490 0xe07d07fff81ffff0

def z688 : W := mkw 0x000ff7ffff649400 0x01f9fffffffffc00

def z689 : W := mkw 0x000b009903200000 0x0000001c03800000

def z690 : W := mkw 0x0000722294400000 0x0000f80000000000

def z691 : W := mkw 0xb891bc74ee9c73dc 0xf977fffcff9ff3fc

def z692 : W := mkw 0x8a0000cd29a49445 0x1f8b07ffffe03c0f

def z693 : W := mkw 0x9891bcfdefbc334c 0x99c3fffffffc33cc

def z694 : W := mkw 0x54007a2294522a2a 0x0069fa2300123c00

def z695 : W := mkw 0x2200004029204091 0x6684000018600033

def z696 : W := mkw 0x003ffffbff7b2800 0x0181ffffffe00000

def z697 : W := mkw 0x00118414000c1000 0x0000041c000c0000

def z698 : W := mkw 0x2000004028004090 0x801005c0600dc1c0

def z699 : W := mkw 0x140020220440280a 0x7fef02239c723e3f

def z700 : W := mkw 0x000b203206400000 0x0000000000000000

def z701 : W := mkw 0xfcd5ff76fedf7bfe 0xffffffffffffffff

def z702 : W := mkw 0x000320bb00000000 0x0000003f00000000

def z703 : W := mkw 0xaa00008d0084d4d5 0xfe7f07ff001fffff

def z704 : W := mkw 0x74400800001b6bba 0xfe7e0000001fffff

def z705 : W := mkw 0x989fbdfdefbc334c 0x9943fdfce79c33cc

def z706 : W := mkw 0x1000bc20c4182308 0x9943fc20e41c33cc

def z707 : W := mkw 0xdc91bc34d6dc336e 0x9943fc3ce79c33cc

def z708 : W := mkw 0x404ff7fbff600320 0x0181ffffffe00000

def z709 : W := mkw 0x002263ab00038c00 0x0039fbe30003cc00

def z710 : W := mkw 0x98b3959dc68d974c 0x991205dce78dc3cc

def z711 : W := mkw 0x0003f7fbbd600000 0x0181ffffffe00000

def z712 : W := mkw 0x98b3bc36c69c3b4c 0x9943fc3ce79c33cc

def z713 : W := mkw 0x0003e7bb06000000 0x0101ffff07800000

def z714 : W := mkw 0x9891bd34c69d334c 0x9953fdfce79df3cc

def z715 : W := mkw 0xaad585dd6badd5d5 0x801005dc638dc1c0

def z716 : W := mkw 0x6044cf40381b43b0 0xe075ffc0181fc3f0

def z717 : W := mkw 0x8a0120bd07a49445 0x1f8a003f07e03c0f

def z718 : W := mkw 0x8833efbf009fbc44 0x987bffff001fffcc

def z719 : W := mkw 0x5433959d944d962a 0x7f9605dc9c6dc23f

def z720 : W := mkw 0x98803824c694334c 0x9943fc3ce79c33cc

def z721 : W := mkw 0x607730fff804ffb0 0xe00c003ff8003ff0

def z722 : W := mkw 0x9a0020ad05a4b44d 0x1f8a003f07e03c0f

def z723 : W := mkw 0x003fefbf105fbc00 0x0079ffff001ffc00

def z724 : W := mkw 0x000ff7fbff690000 0x0191ffffffedc000

def z725 : W := mkw 0x0001b430c6080100 0x8101fc3ce78c01c0

def z726 : W := mkw 0x0001b470ee000000 0x0101fffcff800000

def z727 : W := mkw 0x20005240b8004090 0xe075ffc0f81fc3f0

def z728 : W := mkw 0x0003cf99001b0000 0x0071ffdc001fc000

def z729 : W := mkw 0x000ff7fbff600000 0x0001ffff63800000

def z730 : W := mkw 0x60449540f80943b0 0xe0040000f80003f0

def z731 : W := mkw 0x88b3efbf429fbd44 0x997bffffe79fffcc

def z732 : W := mkw 0x0000cf8d001f9400 0x0071ffdc001fc000

def z733 : W := mkw 0x0032cf8f001fbc00 0x0079ffc3001ffc00

def z734 : W := mkw 0x0033adbd001db400 0x0010fddc000dc000

def z735 : W := mkw 0x9891bc30c698234c 0x9903fc3ce78003cc

def z736 : W := mkw 0x7444df42f85b6bba 0xfeffffc3f87fffff

def z737 : W := mkw 0xcc91c61652ce1966 0xe6ac061f7bee0df3

def z738 : W := mkw 0x000fb530c6000000 0x0101fc3ce7800000

def z739 : W := mkw 0x000ff7bbd7600000 0x0181ffff07e00000

def z740 : W := mkw 0x000ff7fbff608400 0x01b9ffffffe3cc00

def z741 : W := mkw 0x98900804009c334c 0xfe6e0000001e3fff

def z742 : W := mkw 0xf8d563743e8770fc 0x793603fc1f83f03c

def z743 : W := mkw 0x98b3bd34c69d334c 0x9943fc3ce79c33cc

def z744 : W := mkw 0x540038209450222a 0x7feffa239c723e3f

def z745 : W := mkw 0x44006a2210522822 0x7feffa239c723e3f

def z746 : W := mkw 0xfe900804009effff 0xfe7e0000001fffff

def z747 : W := mkw 0x6045b470fe0043b0 0xe105fc3cff8003f0

def z748 : W := mkw 0x8a0020af01a4bc45 0x1f8a003f07e03c0f

def z749 : W := mkw 0x0091b430c6080100 0x0101fc3ce7800000

def z750 : W := mkw 0x0033efbf001fbc00 0x7e7fffff001ffe3f

def z751 : W := mkw 0x14006a220452280a 0x7feffa239c723e3f

def z752 : W := mkw 0x2000cf00001b4090 0xe075ffc0001fc3f0

def z753 : W := mkw 0x204ff7fbff614090 0x0191ffffffe1c000

def z754 : W := mkw 0xba900804009cf7dd 0x98520000001df3cc

def z755 : W := mkw 0x54006a2210522a2a 0x7eeffa2318723e3f

def z756 : W := mkw 0x0003e7bb00030000 0x0031ffff0003c000

def z757 : W := mkw 0x000b72bb97600000 0x0180f83f07e00000

def z758 : W := mkw 0x000fc7d96b200000 0x0001ffdc63800000

def z759 : W := mkw 0x0030cf8d001fbc00 0x0079ffff001ffc00

def z760 : W := mkw 0x540ff7fbff62282a 0x7fafffffffe23c3f

def z761 : W := mkw 0x54007a2294522a2a 0x7faefa231c623c3f

def z762 : W := mkw 0x0033efbf401fbd00 0x8079ffff601ffdc0

def z763 : W := mkw 0x20001840a8104290 0xe075ffc0f81fc3f0

def z764 : W := mkw 0x0001b430c6000000 0x8141fc3ce79c03c0

def z765 : W := mkw 0xaa0385dd29a4d4d5 0x801005dc638dc1c0

def z766 : W := mkw 0x98901804c09c334c 0x98420000e01c33cc

def z767 : W := mkw 0x109ff7fbff602008 0x0181ffffffe00000

def z768 : W := mkw 0x0003e7bb00000000 0x0101ffffe7800000

def z769 : W := mkw 0x5433efbf001fbe2a 0x0079ffff001ffc00

def z770 : W := mkw 0xdc904a0610de3b6e 0xfeee0203187e3fff

def z771 : W := mkw 0xf8d41844f89c73fc 0xf8460000f81c33fc

def z772 : W := mkw 0x88008c04009c1044 0x9943fc3ce79c33cc

def z773 : W := mkw 0x98809c04c69c134c 0x9943fc3ce79c33cc

def z774 : W := mkw 0x64441040f84043b2 0xe6840000f86003f3

def z775 : W := mkw 0x0001a43006000000 0x0101fc3c07800000

def z776 : W := mkw 0x2044d740f8094190 0x8010fdc0600dc1c0

def z777 : W := mkw 0x6044df40f81b43b0 0xfff7ffc0fc7fc3ff

def z778 : W := mkw 0x220ff7fbff604091 0x6785ffffffe00033

def z779 : W := mkw 0x9891ac34009c334c 0x9943fc3ce79c33cc

def z780 : W := mkw 0x88900804009c3144 0x80400000001c31c0

def z781 : W := mkw 0x0000c70000000000 0x0071ffc0001fc000

def z782 : W := mkw 0x2044df40f81b4190 0x8071ffc0f81fc1c0

def z783 : W := mkw 0x0004d7c9f9200000 0x0001ffdcfb800000

def z784 : W := mkw 0x540f8dd96b322a2a 0x7e6e05dc63923e3f

def z785 : W := mkw 0x0001f730c6000000 0x0101fffce7800000

def z786 : W := mkw 0x54337a3294522a2a 0x7feffa239c723e3f

def z787 : W := mkw 0x0033efbf001db400 0x0051ffff001df000

def z788 : W := mkw 0x0033e7bf000d9400 0x0010fddc000dc000

def z789 : W := mkw 0x0000cf00001b0000 0x0079ffe3001ffc00

def z790 : W := mkw 0x0000302084000000 0x7feffa239c723e3f

def z791 : W := mkw 0x00006b2200132800 0x0079fbe30013fc00

def z792 : W := mkw 0xaa0184dd6ba4d4d5 0x801005dc638dc1c0

def z793 : W := mkw 0x0033efbf001fbf00 0x8079ffff001fffc0

def z794 : W := mkw 0x002ff7fbff608c00 0x0189ffffffe00c00

def z795 : W := mkw 0x8a0320bf01a49445 0x1f8a003f07e03c0f

def z796 : W := mkw 0x000ff7fbff600000 0x01f1ffffffffc000

def z797 : W := mkw 0x8800cf04009f1044 0x9973fffce79ff3cc

def z798 : W := mkw 0x20001040e8004390 0xe0040000f80003f0

def z799 : W := mkw 0x222ff7fbff63cc91 0x67bdffffffe3cc33

def z800 : W := mkw 0x0033efbb001bac00 0x0079ffc3001fcc00

def z801 : W := mkw 0x660ff7fbff62ccb3 0x67bdffffffe3cc33

def z802 : W := mkw 0x000bb432c6400000 0x0101fc3ce7800000

def z803 : W := mkw 0x88b3efbf009fbd44 0x8079ffff001ffdc0

def z804 : W := mkw 0x000db470ef200000 0x0101fc3ce7800000

def z805 : W := mkw 0x000030e9ad200000 0x0181ffffffe00000

def z806 : W := mkw 0x88300804009fbc44 0x987a0000001fffcc

def z807 : W := mkw 0xaa0ff736d6c4d4d5 0xfe7ef800001fffff

def z808 : W := mkw 0x4000df00d01b0320 0xe075ffc0f81fc3f0

def z809 : W := mkw 0x540ff7fbff602a2a 0x7f8fffffffe03e3f

def z810 : W := mkw 0x1001b430c6002008 0x1903fc3ce780300c

def z811 : W := mkw 0x20449d40e8194390 0x8010fdc0600dc1c0

def z812 : W := mkw 0x9a9b20bf07e4b44d 0x1f8a003f07e03c0f

def z813 : W := mkw 0x0003b5b9c6000000 0x0101fdfce7800000

def z814 : W := mkw 0x000e73ebbd600000 0x0181ffffffe00000

def z815 : W := mkw 0x2044cf40681b4190 0xe075ffc0f81fc3f0

def z816 : W := mkw 0x98b1bc34c69f3b4c 0x9943fc3ce79c33cc

def z817 : W := mkw 0xaa0085cd29add4d5 0x801005dc638dc1c0

def z818 : W := mkw 0x2044df40f8194390 0x8051ffc0f81dc3c0

def z819 : W := mkw 0xbab00804009fffdd 0xfe7e0000001fffff

def z820 : W := mkw 0xaa0c1040ffe040d5 0x81800000ffe001c0

def z821 : W := mkw 0x620042c93922c4b1 0x66bc03c31863cc33

def z822 : W := mkw 0x0022cf02001b0800 0x0071ffc0001fc000

def z823 : W := mkw 0x0033efbf001fbc00 0x01f9ffff9c7ffc00

def z824 : W := mkw 0x540072229442282a 0x7faffa239c623c3f

def z825 : W := mkw 0x204c1040ff604190 0x81800000ffe001c0

def z826 : W := mkw 0xdc91bc36c6de3b6e 0xffeffc3fe7fe3fff

def z827 : W := mkw 0x0007f7fbf9200000 0x0181ffffffe00000

def z828 : W := mkw 0x0001b430c6000300 0x8101fc3ce78003c0

def z829 : W := mkw 0x000bf6bbd7600000 0x0181fe3fffe00000

def z830 : W := mkw 0x9891bc34c69e3b4c 0x996bfc3ce79e3fcc

def z831 : W := mkw 0x0000cf00001b2800 0x0079ffc0001ffc00

def z832 : W := mkw 0x1433efbf045fbc0a 0x7fffffff9c7ffe3f

def z833 : W := mkw 0x0000cf00001b0000 0x8071ffc0e01fc3c0

def z834 : W := mkw 0x220043c92923c491 0x66bc03c31863cc33

def z835 : W := mkw 0x00008c0000180000 0x0071ffc0001fc000

def z836 : W := mkw 0x6444df40f81b4bb2 0xe67dffc0f81fcff3

def z837 : W := mkw 0x8891b434c68c1144 0x9943fc3ce79c33cc

def z838 : W := mkw 0x54007a22945a2b2a 0xffeffa239c7e3fff

def z839 : W := mkw 0x200c1040ff604090 0xe1840000ffe003f0

def z840 : W := mkw 0x0000cf04001f9400 0x0079ffc0001ffc00

def z841 : W := mkw 0x604f8dd96b3b43b0 0xe07405dc639fc3f0

def z842 : W := mkw 0x54017a3296522a2a 0x7feffa3f9ff23e3f

def z843 : W := mkw 0x140ff7fbff60280a 0x0181ffffffe00000

def z844 : W := mkw 0x604ff7fbff6b41b0 0xe1b5ffffffefc1f0

def z845 : W := mkw 0x000028ad0014b400 0x0079ffff001ffc00

def z846 : W := mkw 0x0033cf10001b0000 0x0071ffc0001fc000

def z847 : W := mkw 0x74001040bc4042ba 0xff860000fc6003ff

def z848 : W := mkw 0x60441040f80043b0 0xffef0223fc723fff

def z849 : W := mkw 0x9e33efbf05ffbc4f 0x1ffbffff07fffc0f

def z850 : W := mkw 0x1433efbf001fbc0a 0x1e7bffff001ffc0f

def z851 : W := mkw 0x4400722294420822 0x7feffa239c723e3f

def z852 : W := mkw 0x5422538b94438e2a 0x7fbe03c39c63ce3f

def z853 : W := mkw 0x2044df40e81b4390 0x8071ffc0e01fc3c0

def z854 : W := mkw 0xaa0084cd69acd5d5 0x801005dc638dc1c0

def z855 : W := mkw 0x00009c00c0180300 0x8071ffc0e01fc3c0

def z856 : W := mkw 0x0033adbf001dbc00 0x0059fdff001dfc00

def z857 : W := mkw 0x0033efbf001fbc00 0x0038fbff0003fc00

def z858 : W := mkw 0x604008c9293b43b0 0xe1f507ffffffc3f0

def z859 : W := mkw 0x6044df40f93b43b0 0xe1f5ffc0ffffc3f0

def z860 : W := mkw 0xea0008040096d6f5 0xfe7e0000001fffff

def z861 : W := mkw 0x70441040fc0043b8 0xf9060000fc0003fc

def z862 : W := mkw 0xb8801040ee8043dc 0xf9060000ff8003fc

def z863 : W := mkw 0x0000520090000000 0x7feffa239c723e3f

def z864 : W := mkw 0x9c900804009c3b4e 0x9e4a0000001c3fcf

def z865 : W := mkw 0xf8d00804009c73fc 0xf8460000001c33fc

def z866 : W := mkw 0x8811bc34c09c3344 0x9943fc3ce79c33cc

def z867 : W := mkw 0xd891bc34c69e336c 0xf967fc3ce79e33fc

def z868 : W := mkw 0xf8d44b44389f73fc 0xf87603c0181ff3fc

def z869 : W := mkw 0x98900804009c304c 0x18420000001c300c

def z870 : W := mkw 0x6044df40f81b43b0 0xe014fdc0f80dc3f0

def z871 : W := mkw 0x440ff7fbff600022 0x6785ffffffe00033

def z872 : W := mkw 0x54907a22945a2b2a 0x7feffa239c723e3f

def z873 : W := mkw 0x88b00804009fbd44 0x80780000001ffdc0

def z874 : W := mkw 0x2000cf40281b4090 0x8071ffc0601fc1c0

def z875 : W := mkw 0xfe007aefbdf6feff 0x8010fddc638dc1c0

def z876 : W := mkw 0x644e43cb396348b2 0x66bc03c31863cc33

def z877 : W := mkw 0x9891bc34c69c334c 0x9973fffce79ff3cc

def z878 : W := mkw 0x0033adbd001db400 0x0079ffff001ffc00

def z879 : W := mkw 0x0033efbf061fbc00 0x0179ffff079ffc00

def z880 : W := mkw 0x0000cf00001b0300 0x8071ffc0001fc3c0

def z881 : W := mkw 0x9891bc34c69c334c 0x9902f83ce78033cc

def z882 : W := mkw 0x000be7fb2f600000 0x0181ffffffe00000

def z883 : W := mkw 0x0022efab001bac00 0x0079ffe3001ffc00

def z884 : W := mkw 0x0233efbf013fbc01 0x06f9ffff007ffc03

def z885 : W := mkw 0x5400382294502a2a 0x7fcff8239c703e3f

def z886 : W := mkw 0x9891bc34c69c334c 0xf967fe3cff9e33fc

def z887 : W := mkw 0x000ff7fbff600000 0x1f8bffffffe03c0f

def z888 : W := mkw 0x88919c14c29c1344 0x8000fc1c638c01c0

def z889 : W := mkw 0xd8d1bc34c69f336c 0x9943fc3ce79c33cc

def z890 : W := mkw 0xfe0c1040ffe042ff 0xff860000ffe003ff

def z891 : W := mkw 0x1033efbf001fbe08 0x187bffff001ffe0c

def z892 : W := mkw 0x604b28bb077b43b0 0xe1f4003f07ffc3f0

def z893 : W := mkw 0x000ff7fbff630000 0x01b1ffffffe3c000

def z894 : W := mkw 0x98900804009e3b4c 0x986a0000001e3fcc

def z895 : W := mkw 0x2000df40e81b4390 0xe075ffc0f81fc3f0

def z896 : W := mkw 0x000ff7fbff600000 0x0080ffdf7be00000

def z897 : W := mkw 0x000ff772fe400000 0x0101fffcff800000

def z898 : W := mkw 0x60441040fe0043b0 0xe1040000ff8003f0

def z899 : W := mkw 0x8a00cf8d01bf9445 0x1ffbffff07fffc0f

def z900 : W := mkw 0x0001b432c6400000 0x0181fc3fe7e00000

def z901 : W := mkw 0x98d5bd34c69d334c 0x9943fc3ce79c33cc

def z902 : W := mkw 0x9891bc34c69c334c 0x9902fc3c678c31cc

def z903 : W := mkw 0x000fb5fbef600000 0x0181fdffe7e00000

def z904 : W := mkw 0x6044df40f81b43b0 0xe034ffc0780fc1f0

def z905 : W := mkw 0x4073efbf001fbf20 0x0079ffff001ffc00

def z906 : W := mkw 0x7444df40fc5b43ba 0xe075ffc0f81fc3f0

def z907 : W := mkw 0x604cdf40f97b43b0 0xe0f5ffc0f87fc3f0

def z908 : W := mkw 0xaa324bcf29bffcd5 0xfefe03c3187fffff

def z909 : W := mkw 0x0007f7fbfe000000 0x0101ffffff800000

def z910 : W := mkw 0x000fd7dbfb600000 0x0081ffdffbe00000

def z911 : W := mkw 0x98901804c69c334c 0x98420000001c33cc

def z912 : W := mkw 0x400ff7fbff600220 0x6185ffffffe00230

def z913 : W := mkw 0x604e43cb396040b0 0x608403c318600030

def z914 : W := mkw 0x0011ad34001d3000 0x0051fdfc001df000

def z915 : W := mkw 0x98b3efbf429fbf4c 0x987bffff639fffcc

def z916 : W := mkw 0x000ff7fbff600000 0x0180f83fffe00000

def z917 : W := mkw 0x54007a2294522a2a 0x7f8ef8239c603e3f

def z918 : W := mkw 0x9cb320bf06c4bc4e 0x1f8a003f07e03c0f

def z919 : W := mkw 0x98901804849c334c 0x99420000841c33cc

def z920 : W := mkw 0x4044df00d01b0320 0x8071ffc0e01fc3c0

def z921 : W := mkw 0x00336bbf0017bc00 0x0079fbff0013fc00

def z922 : W := mkw 0x0077efbf401fbd00 0x0079ffff001ffc00

def z923 : W := mkw 0x60441040f92043b0 0xe1840000ffe003f0

def z924 : W := mkw 0xdc00080400963a6e 0xfe6e0000001e3fff

def z925 : W := mkw 0x88009c04c09c1344 0x8041fc1ce39c03c0

def z926 : W := mkw 0x10007a2284122a08 0x7feffa239c723e3f

def z927 : W := mkw 0x6044df40fe1b43b0 0xe175ffc0ff9fc3f0

def z928 : W := mkw 0x00004a0000120000 0x7feffa239c723e3f

def z929 : W := mkw 0x000fb4fbff600000 0x0181fc3fffe00000

def z930 : W := mkw 0x98900804009c334c 0x99430020841c33cc

def z931 : W := mkw 0xdc91bc36d6dc3b6e 0xffcffc3ffffc3fff

def z932 : W := mkw 0x002ff7fbff630800 0x0181ffffffe00000

def z933 : W := mkw 0xca44df8dd1bf9765 0x1f8af83f07e03c0f

def z934 : W := mkw 0x88919414c28c1144 0x8001fc1ce38c01c0

def z935 : W := mkw 0x000fe7fb3f600000 0x0181ffff1fe00000

def z936 : W := mkw 0x0033efbf001fbc00 0x0078fbc3001ffc00

def z937 : W := mkw 0x9800bc24c49c334c 0x9943fc3ce79c33cc

def z938 : W := mkw 0x0003b4bbc6000000 0x0101fc3fe7800000

def z939 : W := mkw 0xfad00804009ff7fd 0xfe7e0000001fffff

def z940 : W := mkw 0x1433efbf045fbc0a 0x0079ffff001ffc00

def z941 : W := mkw 0x0001b430c6000000 0x1943fc3ce790320c

def z942 : W := mkw 0x0001b430c6000000 0x0181fe3fffe00000

def z943 : W := mkw 0x9891b434c68c314c 0x9903fc3ce78c31cc

def z944 : W := mkw 0x54d5ff32d65b2b2a 0x0000f80000000000

def z945 : W := mkw 0x2201b4f9ef20c491 0x67bdffffffe3cc33

def z946 : W := mkw 0x20449540e8094190 0x8011fdc0e00dc1c0

def z947 : W := mkw 0x0001f632c6000000 0x0101fe3fe7800000

def z948 : W := mkw 0x98902824049c334c 0x99420020041c33cc

def z949 : W := mkw 0x0033ef32001b2800 0x0010fdc0000dc000

def z950 : W := mkw 0x660072ebbd62ccb3 0x67bdffffffe3cc33

def z951 : W := mkw 0x0005b470fe000000 0x0101fc3cff800000

def z952 : W := mkw 0x1001bc30c6182308 0x9943fc3ce79c33cc

def z953 : W := mkw 0x98903824849c334c 0x9943fc3ce79c33cc

def z954 : W := mkw 0x4033efbf101fbc20 0x607dffff181ffc30

def z955 : W := mkw 0x6044df40f81b43b0 0xe074fdc0601fc3f0

def z956 : W := mkw 0xdcb00804009fbf6e 0xfe7e0000001fffff

def z957 : W := mkw 0x60d5df50fa1b43b0 0xe075ffc0f81fc3f0

def z958 : W := mkw 0x7044df40f81b63b8 0xf877ffc0f81ff3fc

def z959 : W := mkw 0x0033efbf421fbc00 0x0079ffff639ffc00

def z960 : W := mkw 0x980008040094324c 0x98420000001c33cc

def z961 : W := mkw 0x0023e7bf00079c00 0x0079ffff001ffc00

def z962 : W := mkw 0x000ba4bb07600000 0x0181fc3f07e00000

def z963 : W := mkw 0x000fe7fb6f600000 0x0181ffff67e00000

def z964 : W := mkw 0x9891bc34c69c334c 0x8041fc1ce39c03c0

def z965 : W := mkw 0x20441040f8004190 0x80000000f80001c0

def z966 : W := mkw 0xaa0008040096fcd5 0xfe7e0000001fffff

def z967 : W := mkw 0x000ff7fbff600000 0x7f87ffffffe0023f

def z968 : W := mkw 0x9e9120bf07e4bc4f 0x1f8a003f07e03c0f

def z969 : W := mkw 0xaa3f85dd6badd4d5 0x801005dc638dc1c0

def z970 : W := mkw 0x6040df00c01b43b0 0xe075ffc0e01fc3f0

def z971 : W := mkw 0x0033efbf001fbc00 0x0179ffffe79ffc00

def z972 : W := mkw 0x8811ac34009c3044 0x8041fc3c639c31c0

def z973 : W := mkw 0x220042cb2922cc91 0x66bc03c31863cc33

def z974 : W := mkw 0x440ff7fbff620822 0x0181ffffffe00000

def z975 : W := mkw 0x98b3efbf009fbf4c 0x997bffffe79fffcc

def z976 : W := mkw 0xaa11ac7429bc70d5 0xffc7fc3cfffc33ff

def z977 : W := mkw 0x604c1040ff6040b0 0x61840000ffe00030

def z978 : W := mkw 0x4044cf00101b0020 0x0071ffc0001fc000

def z979 : W := mkw 0x9891bc36c69c3b4c 0x994bfc3fe79c3fcc

def z980 : W := mkw 0x222243cb2923cc91 0x003803c30003cc00

def z981 : W := mkw 0x000ff7fbff600300 0x8181ffffffe003c0

def z982 : W := mkw 0x000db430d6400000 0x0101fc3ce7800000

def z983 : W := mkw 0x0001ef30001b0000 0x0071fffc001fc000

def z984 : W := mkw 0x0004f7ebfd600000 0x0181ffffffe00000

def z985 : W := mkw 0x000befbb077b0000 0x01f1ffff07ffc000

def z986 : W := mkw 0x660e43cb3962ccb3 0x66bc03c31863cc33

def z987 : W := mkw 0x6444df42f85b4bb2 0xe075ffc0f81fc3f0

def z988 : W := mkw 0x0010cf04001f3000 0x0071ffc0001ff000

def z989 : W := mkw 0x0033efbb001bac00 0x0039ffff0003cc00

def z990 : W := mkw 0x0001a4f929200000 0x0181ffffffe00000

def z991 : W := mkw 0x00004a0000120000 0x0071ffc0001fc000

def z992 : W := mkw 0x60441040b80042b0 0x6004000098000230

def z993 : W := mkw 0x50007a2094122228 0x7feffa239c723e3f

def z994 : W := mkw 0x200ff7fbff604090 0x8191ffffffedc1c0

def z995 : W := mkw 0x0011ef30001b2000 0x0071ffc0001fc000

def z996 : W := mkw 0xaa4f85dd6badd5d5 0x801005dc638dc1c0

def z997 : W := mkw 0x2004df40f8184390 0xe075ffc0f81fc3f0

def z998 : W := mkw 0x10b3efbf001fbf08 0x0079ffff001ffc00

def z999 : W := mkw 0x000fe7fb39600000 0x0181ffffffe00000

def z1000 : W := mkw 0x000be7bb03200000 0x0001ffff03800000

def z1001 : W := mkw 0x9891bc34c69c334c 0x9fcbfc3fe7fc3fcf

def z1002 : W := mkw 0x000094c9e9200000 0x0181ffffffe00000

def z1003 : W := mkw 0x20009440e8004090 0xe075ffc0f81fc3f0

def z1004 : W := mkw 0x8891b434c68c1144 0x8000fc1c638c01c0

def z1005 : W := mkw 0x604ff7fbff6343b0 0xe1b5ffffffe3c3f0

def z1006 : W := mkw 0x000ed7cbf9600000 0x0181ffffffe00000

def z1007 : W := mkw 0x0020cf00001b8c00 0x0079ffc0001fcc00

def z1008 : W := mkw 0x0001b4f9ef200000 0x0101fdfce7800000

def z1009 : W := mkw 0x5433efbf001fbe2a 0x7fffffff9c7ffe3f

def z1010 : W := mkw 0x0000cf00001b0000 0x7fffffe39c7ffe3f

def z1011 : W := mkw 0x3444a5626c49699a 0x9f9a05e3646dfdcf

def z1012 : W := mkw 0x9881b434c684134c 0x9943fc3ce79c33cc

def z1013 : W := mkw 0x442ff7fbff638c22 0x67bdffffffe3cc33

def z1014 : W := mkw 0x1081b430c6000308 0x0101fc3ce7800000

def z1015 : W := mkw 0xba900804009c73dd 0xfe460000001c33ff

def z1016 : W := mkw 0x0000ef22001b2800 0x0071ffc0001fc000

def z1017 : W := mkw 0x000be7bb07600000 0x0180f83f07e00000

def z1018 : W := mkw 0x000ff7fbff600000 0x0101fdfce7800000

def z1019 : W := mkw 0x9c91bc34c69c3b4e 0x9f4bfc3ce79c3fcf

def z1020 : W := mkw 0x0003ef32001b0000 0x0071ffc0001fc000

def z1021 : W := mkw 0x000ff7fbff600000 0x0180fddcffe00000

def z1022 : W := mkw 0x6044df40f81b43b0 0xe07dffe3f81ffff0

def z1023 : W := mkw 0x000ff7bbd7600000 0x0181fa3f9fe00000

def z1024 : W := mkw 0x9e3320bf05e4bc4f 0x1f8a003f07e03c0f

def z1025 : W := mkw 0x88918c14429c1144 0x8041fc1c639c01c0

def z1026 : W := mkw 0x000df770ff600000 0x0181fffcffe00000

def z1027 : W := mkw 0x0033efbf105fbc00 0x00f9ffff187ffc00

def z1028 : W := mkw 0x98b00804009db74c 0x98520000001df3cc

def z1029 : W := mkw 0x040ff7fbff600802 0x0789ffffffe00c03

def z1030 : W := mkw 0x989008040094324c 0x184200000010320c

def z1031 : W := mkw 0x74441040fc4043ba 0xe0040000f80003f0

def z1032 : W := mkw 0x540b28bb07722a2a 0x7fee003f07f23e3f

def z1033 : W := mkw 0x624e43cb3963c4b1 0x66bc03c31863cc33

def z1034 : W := mkw 0xa8000044288450d4 0xffff07ffffffffff

def z1035 : W := mkw 0x98b00804009fbc4c 0x187a0000001ffc0c

def z1036 : W := mkw 0x220c1040ff604091 0x67840000ffe00033

def z1037 : W := mkw 0x0000cf00401b0100 0x8071ffc0601fc1c0

def z1038 : W := mkw 0x9891ac34469c314c 0x9943fc3c679c31cc

def z1039 : W := mkw 0x404ff7fbff630020 0x0181ffffffe00000

def z1040 : W := mkw 0x4433efbf001fbc22 0x667dffff001ffc33

def z1041 : W := mkw 0xaa04d744f884d4d5 0xfe7fffc0f81fffff

def z1042 : W := mkw 0xf8cc1040ffe043fc 0xf9860000ffe003fc

def z1043 : W := mkw 0x000b72fbbf600000 0x0181ffffffe00000

def z1044 : W := mkw 0x54007a22d6522a2a 0x7feffa23fff23e3f

def z1045 : W := mkw 0x0033efbb001b2800 0x0071ffff001fc000

def z1046 : W := mkw 0x0000622200000000 0x7feffa239c723e3f

def z1047 : W := mkw 0x54447a22d4522b2a 0x7feffa239c723e3f

def z1048 : W := mkw 0x2044c74068094190 0x8011ffc0600dc1c0

def z1049 : W := mkw 0xaa001040efa040d5 0xff860000ffe003ff

def z1050 : W := mkw 0x54407a22945b2b2a 0x7feffa239c723e3f

def z1051 : W := mkw 0x0033e7bf000f9c00 0x0039ffff000fcc00

def z1052 : W := mkw 0x74441840f8126bba 0xfe6e0000f8123fff

def z1053 : W := mkw 0x98a2538bc6838f4c 0x993a03c3e783cfcc

def z1054 : W := mkw 0x0033e7bf000d9400 0x0079ffff001ffc00

def z1055 : W := mkw 0x0009b430c7600000 0x0181fc3ce7e00000

def z1056 : W := mkw 0x0033efbf001fbc00 0x0078fddc001ffc00

def z1057 : W := mkw 0xe8d59454fa8c53f4 0xe004041cfb8c03f0

def z1058 : W := mkw 0x8a1120bd01a4b445 0x1f8a003f07e03c0f

def z1059 : W := mkw 0x3291bcf9ef38e799 0x66bcfbc31863cc33

def z1060 : W := mkw 0x9ab3efbf07bfbc4d 0x1ffbffff07fffc0f

def z1061 : W := mkw 0x60449d40e81b43b0 0xe075fdc0e01fc3f0

def z1062 : W := mkw 0xaa33ef7229bb68d5 0xff86f800ffe003ff

def z1063 : W := mkw 0x60441040f80043b0 0xff860000fc6003ff

def z1064 : W := mkw 0x0022c78b00038c00 0x0039ffc30003cc00

def z1065 : W := mkw 0x54007a2294522a2a 0x7fffffe39c7ffe3f

def z1066 : W := mkw 0x000fd7d9fb200000 0x0181ffffffe00000

def z1067 : W := mkw 0x54006a221452282a 0x7feffa231c723c3f

def z1068 : W := mkw 0x6044d740f80943b0 0xe015ffc0f80dc3f0

def z1069 : W := mkw 0x60449c40f81843b0 0xe075ffc0f81fc3f0

def z1070 : W := mkw 0x0001b4b9c7200000 0x0181fc3fe7e00000

def z1071 : W := mkw 0x98bb20bf07e4bc4c 0x198a003f07e03c0c

def z1072 : W := mkw 0x0033efbf001fbc00 0x607dffff981ffe30

def z1073 : W := mkw 0x5433efbf145fbc2a 0x7fffffff1c7ffc3f

def z1074 : W := mkw 0x4033efbf001fbe20 0x607dffff001ffe30

def z1075 : W := mkw 0xea4c1040ffe043f5 0xff860000ffe003ff

def z1076 : W := mkw 0x9891ac34069c304c 0x9943fc3ce79c33cc

def z1077 : W := mkw 0x0033ef32001b2800 0x0079ffe3001ffc00

def z1078 : W := mkw 0x0000302084000000 0x0101fc3ce7800000

def z1079 : W := mkw 0x000ff7fbff602800 0x0189ffffffe03c00

def z1080 : W := mkw 0x000bf7bb97600000 0x0181ffff9fe00000

def z1081 : W := mkw 0x64445242f8424bb2 0xe6ac0203f8620ff3

def z1082 : W := mkw 0x98900804009c334c 0xffef02239c7e3fff

def z1083 : W := mkw 0x220e43cb3960c491 0x009003c31861c000

def z1084 : W := mkw 0x220243cb2920c491 0x66bc03c31863cc33

def z1085 : W := mkw 0x989e4bcf39fc334c 0x98c203c3187c33cc

def z1086 : W := mkw 0x6444df40f85b43b2 0xe6f5ffc0f87fc3f3

def z1087 : W := mkw 0x74443062fc406bba 0xff8e0023fc603fff

def z1088 : W := mkw 0x100ff7fbff602008 0x1983ffffffe0300c

def z1089 : W := mkw 0x60441840f81843b0 0xe0440000f81c03f0

def z1090 : W := mkw 0x000ff732d6400000 0x0181fe3fffe00000

def z1091 : W := mkw 0x000ff7bbd7600000 0x0000f81c03800000

def z1092 : W := mkw 0xb8900844289c73dc 0xf87707c0f81ff3fc

def z1093 : W := mkw 0x000f73fbbf600000 0x0181fbff9fe00000

def z1094 : W := mkw 0x8a33efbf01bfbc45 0x9ffbffffe7ffffcf

def z1095 : W := mkw 0x003befbf065fbc00 0x0079ffff001ffc00

def z1096 : W := mkw 0x604cdf40fe5b43b0 0xe075ffc0f81fc3f0

def z1097 : W := mkw 0x88100804009c3044 0x98420000001c33cc

def z1098 : W := mkw 0x0033c79d000d9400 0x0011ffdc000dc000

def z1099 : W := mkw 0x20448d4068194190 0x8051fdc0601dc1c0

def z1100 : W := mkw 0x0031acbd001fbc00 0x0079ffff001ffc00

def z1101 : W := mkw 0xd891bc34d69c336c 0xf947fc3cff9c33fc

def z1102 : W := mkw 0x6044df40f81b43b0 0xe074fbc0181fc3f0

def z1103 : W := mkw 0x0000cf00001b0000 0x0010fdc0000dc000

def z1104 : W := mkw 0x0000ef22001b0000 0x0071ffe3001fc000

def z1105 : W := mkw 0x1091bc30c6182308 0x8141fc3ce79c03c0

def z1106 : W := mkw 0x000bf7bbc7600000 0x0181ffffe7e00000

def z1107 : W := mkw 0x0433efbf005fbc02 0x06f9ffff007ffc03

def z1108 : W := mkw 0x00004b0000130000 0x0071fbc00013c000

def z1109 : W := mkw 0x8891a434428c1144 0x8001fc3c638c01c0

def z1110 : W := mkw 0x0001a43042000000 0x0001fc3c63800000

def z1111 : W := mkw 0x70d4df40f81b63b8 0xe075ffc0f81fc3f0

def z1112 : W := mkw 0x98909c04c09c334c 0x9943fc3ce79c33cc

def z1113 : W := mkw 0x2223e7fb2923cc91 0x67bdffffffe3cc33

def z1114 : W := mkw 0x0003f7fbef200000 0x0181ffffffe00000

def z1115 : W := mkw 0x6244df40f93b43b1 0xe6f5ffc0f87fc3f3

def z1116 : W := mkw 0x9891bc34c69f334c 0x9973fc3ce79ff3cc

def z1117 : W := mkw 0x8800282400943044 0x9943fc3ce79c33cc

def z1118 : W := mkw 0x000b30bb87600000 0x0181f83f87e00000

def z1119 : W := mkw 0x8a33efbf01bfbc45 0x7fffffff9ffffe3f

def z1120 : W := mkw 0x0033a5bd000d9400 0x0011fdfc000dc000

def z1121 : W := mkw 0x0001b430d6400000 0x0181fc3cffe00000

def z1122 : W := mkw 0x0005b570ee000000 0x0101fdfce7800000

def z1123 : W := mkw 0x0013efbf001cb400 0x0079ffff001ffc00

def z1124 : W := mkw 0x0033efbf013fbc00 0x01f9ffff07fffc00

def z1125 : W := mkw 0x6044df40f81b43b0 0xe175fffcff9fc3f0

def z1126 : W := mkw 0xca005a8d91b69665 0x7feffa3f9ff23e3f

def z1127 : W := mkw 0x6044d740f80043b0 0xe075ffc0f81fc3f0

def z1128 : W := mkw 0x9891bc36c6dc334c 0x99c3fc3fe7fc33cc

def z1129 : W := mkw 0x222e43cb3963cc91 0x66bc03c31863cc33

def z1130 : W := mkw 0x5433efbf045fbe2a 0x7fffffff047ffe3f

def z1131 : W := mkw 0x9891bc34c69c334c 0x9902fc1ce78c03cc

def z1132 : W := mkw 0x9891bc34c69c334c 0xffc7fc3cfffc33ff

def z1133 : W := mkw 0x98900804009cb74c 0x987a0000001fffcc

def z1134 : W := mkw 0x98b320bf0084bc4c 0x180a003f00003c0c

def z1135 : W := mkw 0x8891bc34c29c3344 0x8041fc3ce39c33c0

def z1136 : W := mkw 0x54006a2200122a2a 0x7feffa239c723e3f

def z1137 : W := mkw 0x98b24b8f009fbf4c 0x987a03c3001fffcc

def z1138 : W := mkw 0x000df672ff600000 0x0181fe3fffe00000

def z1139 : W := mkw 0x7444df40fc5b43ba 0xffffffe3fc7fffff

def z1140 : W := mkw 0x989bbc36c6dc334c 0x9943fc3ce79c33cc

def z1141 : W := mkw 0xdc91bc34c69e3b6e 0xffeffe3ffffe3fff

def z1142 : W := mkw 0xdc900804009c336e 0xfe460000001c33ff

def z1143 : W := mkw 0x9891b434c684334c 0x9903fc3ce78033cc

def z1144 : W := mkw 0x000fb5f9ff600000 0x0181fdfcffe00000

def z1145 : W := mkw 0x00019410c2000000 0x0001fc1ce3800000

def z1146 : W := mkw 0x8891bc34c69c1344 0x8141fc3ce79c03c0

def z1147 : W := mkw 0x6044df40f81b43b0 0x8011ffc0f80dc1c0

def z1148 : W := mkw 0x0001b430c6000000 0x0000fc1c63800000

def z1149 : W := mkw 0x0003f7bbd6400000 0x0181ffffffe00000

def z1150 : W := mkw 0xd8d5bc34d69c336c 0x9943fc3ce79c33cc

def z1151 : W := mkw 0x204e43cb39614090 0x009003c31861c000

def z1152 : W := mkw 0x9a900804009cb74d 0x9e4a0000001c3fcf

def z1153 : W := mkw 0x8811bc34c69c3044 0x9943fc3ce79c33cc

def z1154 : W := mkw 0x0033efbf001f9400 0x0071ffff001fc000

def z1155 : W := mkw 0x9c91bc36c6dc3b4e 0x9943fc3ce79c33cc

def z1156 : W := mkw 0x000ff732d6400000 0x0000fc1c63800000

def z1157 : W := mkw 0x0000c70000030000 0x0031ffc00003c000

def z1158 : W := mkw 0x00009d00c0190300 0x8051fdc0e01dc3c0

def z1159 : W := mkw 0x54007a22945b2a2a 0x7ffffa239c7ffe3f

def z1160 : W := mkw 0x0003e7bb00008400 0x0039ffff0003cc00

def z1161 : W := mkw 0x98913834c694334c 0x9943f83ce79033cc

def z1162 : W := mkw 0x000ff7fbfb200000 0x0001fffffb800000

def z1163 : W := mkw 0x60001040b80042b0 0xe0040000f80003f0

def z1164 : W := mkw 0x004ff7fbff690100 0x0181ffffffe00000

def z1165 : W := mkw 0xba001040ada042dd 0xff860000ffe003ff

def z1166 : W := mkw 0x0003e7fb29200000 0x0001ffff63800000

def z1167 : W := mkw 0x604c1040f96043b0 0xe0840000f86003f0

def z1168 : W := mkw 0x54005a009452022a 0x7feffa239c723e3f

def z1169 : W := mkw 0x009ff7fbff680100 0x0181ffffffe00000

def z1170 : W := mkw 0xe8441044f88453f4 0xf947043cff9c33fc

def z1171 : W := mkw 0xdc91bc34d6dc336e 0xffeffe3ffffe3fff

def z1172 : W := mkw 0x0005f7f9ff200000 0x0181ffffffe00000

def z1173 : W := mkw 0x9890cf04009f334c 0x9873ffc0001ff3cc

def z1174 : W := mkw 0xea4410cdf9a4d7f5 0xff8e003fffe03fff

def z1175 : W := mkw 0x540ff7fbff620a2a 0x7fafffffffe20e3f

def z1176 : W := mkw 0x98b1bc34c69db74c 0x9953fc3ce79df3cc

def z1177 : W := mkw 0x9c91bc34c6dc334e 0x9fc3fc3ce7fc33cf

def z1178 : W := mkw 0x664443cb3963ccb3 0x66bc03c31863cc33

def z1179 : W := mkw 0x662243cb3963ccb3 0x66bc03c31863cc33

def z1180 : W := mkw 0xba8c1040ffe043dd 0xff860000ffe003ff

def z1181 : W := mkw 0x0003e7bb01200000 0x0181ffff07e00000

def z1182 : W := mkw 0x000b62bb07600000 0x0181fa3f07e00000

def z1183 : W := mkw 0xaa006a6229b268d5 0xffeffa23fff23fff

def z1184 : W := mkw 0x644ff7fbff6348b2 0x67bdffffffe3cc33

def z1185 : W := mkw 0x9891bc34c69cb74c 0x997bfc3ce79fffcc

def z1186 : W := mkw 0x54007a2294522a2a 0x7eeefa0318723e3f

def z1187 : W := mkw 0x0023efbb001b8c00 0x0079ffff001fcc00

def z1188 : W := mkw 0x00007a2294522800 0x7feffa239c723e3f

def z1189 : W := mkw 0x9891bc34c69c334c 0xff6ffc3ce79e3fff

def z1190 : W := mkw 0x54227b2294532a2a 0x7feffa239c723e3f

def z1191 : W := mkw 0x88b320bf0284bc44 0x0008003f03803c00

def z1192 : W := mkw 0x0001f630d6000000 0x0101fe3cff800000

def z1193 : W := mkw 0x0033cf9f001f9c00 0x0079ffdf001fcc00

def z1194 : W := mkw 0x604ff7fbff6943b0 0xe195ffffffedc3f0

def z1195 : W := mkw 0x7444df40f81b43ba 0xfe77ffc0f81fc3ff

def z1196 : W := mkw 0xaa9f85dd6bacd5d5 0x801005dc638dc1c0

def z1197 : W := mkw 0x0001f6fbff600000 0x0181ffffffe00000

def z1198 : W := mkw 0x2040cf00001b4190 0x8071ffc0001fc1c0

def z1199 : W := mkw 0x6044df40f81b43b0 0x8051fdc0e01dc3c0

def z1200 : W := mkw 0x000ff7bbd7600000 0x0181fc3fe7e00000

def z1201 : W := mkw 0x20009c40e8184390 0x8051fdc0e01dc3c0

def z1202 : W := mkw 0x9880108dc684974c 0x997b07ffe79fffcc

def z1203 : W := mkw 0x88b3efbf029fbc44 0x0079ffff039ffc00

def z1204 : W := mkw 0x00009400c0000000 0x0101fc3ce7800000

def z1205 : W := mkw 0x883320bf0084bc44 0x190a003f07803c0c

def z1206 : W := mkw 0x003c1844ff7fbc00 0x01f80000fffffc00

def z1207 : W := mkw 0x00326baf001fbc00 0x0079fbe3001ffc00

def z1208 : W := mkw 0x0011eebf001ebc00 0x0079ffff001ffc00

def z1209 : W := mkw 0xdc900804009e3b6e 0x98420000001c33cc

def z1210 : W := mkw 0xfcc41040fec043fe 0xff860000ffe003ff

def z1211 : W := mkw 0x540c7a22d6522a2a 0x7feffa239c723e3f

def z1212 : W := mkw 0x98b3efbf469fbd4c 0x997bffff679ffdcc

def z1213 : W := mkw 0x000ff7fbff600000 0x81c1fffffffc03c0

def z1214 : W := mkw 0x60441040f80043b0 0xe0450400f81c03f0

def z1215 : W := mkw 0x60445b40b81b43b0 0xe075fbc0981fc3f0

def z1216 : W := mkw 0xfe004acf39f6feff 0xfefe03c3187fffff

def z1217 : W := mkw 0x604c1040fe4043b0 0xe0040000f80003f0

def z1218 : W := mkw 0x60445a40f81243b0 0xe075ffc0f81fc3f0

def z1219 : W := mkw 0x140ff7fbff60280a 0x7feffffffff23e3f

def z1220 : W := mkw 0x6444df42f85b4bb2 0xffffffe3fc7fffff

def z1221 : W := mkw 0x003ff7fbff690000 0x0181ffffffe00000

def z1222 : W := mkw 0x0033efbf001fbc00 0x0071ffdc001fc000

def z1223 : W := mkw 0x20004a4028124090 0xe075ffc0f81fc3f0

def z1224 : W := mkw 0x6044df40f81b43b0 0x8071ffc0601fc1c0

def z1225 : W := mkw 0x0022cf8b001b8c00 0x0038fbc30003cc00

def z1226 : W := mkw 0x0011bc34c61c3300 0x8141fc3ce79c33c0

def z1227 : W := mkw 0x5400382084122a2a 0x7feffa239c723e3f

def z1228 : W := mkw 0x0033e7bf0007bc00 0x0039ffff0003fc00

def z1229 : W := mkw 0x6000de40f81a43b0 0xe075ffc0f81fc3f0

def z1230 : W := mkw 0x5401b430d640022a 0x7f87fc3cffe0023f

def z1231 : W := mkw 0x60441040f80043b0 0x80000000600001c0

def z1232 : W := mkw 0x0023e7bb00038c00 0x0038fbc30003cc00

def z1233 : W := mkw 0x62441040f92043b1 0xe6840000f86003f3

def z1234 : W := mkw 0x2044d740f8094190 0xe075ffc0f81fc3f0

def z1235 : W := mkw 0x60409c40e81b43b0 0xe075ffc0f81fc3f0

def z1236 : W := mkw 0x000ff7fbff600000 0x01e9fffffff23c00

def z1237 : W := mkw 0xcc00420610c61866 0xffef063ffffe3fff

def z1238 : W := mkw 0x6045f770fe0340b0 0x6135fffcff83c030

def z1239 : W := mkw 0xdc91bc34d6de3b6e 0xffeffc3cfffe3fff

def z1240 : W := mkw 0x00336abf0016bc00 0x0079ffff001ffc00

def z1241 : W := mkw 0x9891bc34c69c334c 0x8101fc3ce78c01c0

def z1242 : W := mkw 0x0001a43000000000 0x0101fc3ce7800000

def z1243 : W := mkw 0x000ff7fbff620800 0x01a9ffffffe20c00

def z1244 : W := mkw 0x0013efbf001f3000 0x0071ffff001ff000

def z1245 : W := mkw 0x0001a4bd00049400 0x0079ffff001ffc00

def z1246 : W := mkw 0xfac41040ffa043fd 0xff860000ffe003ff

def z1247 : W := mkw 0x60405a40b81b43b0 0xe075ffc0f81fc3f0

def z1248 : W := mkw 0xd8d00804009f336c 0x98420000001c33cc

def z1249 : W := mkw 0x98b3efbf069fbc4c 0x997bffffe79fffcc

def z1250 : W := mkw 0x2004df40f81b4090 0xe075ffc0f81fc3f0

def z1251 : W := mkw 0x0033ef36001fbc00 0x0079ffc0001ffc00

def z1252 : W := mkw 0x9881bc30c690234c 0x9943fc3ce79033cc

def z1253 : W := mkw 0x540e7b2294522a2a 0x7feffa239c723e3f

def z1254 : W := mkw 0x604ff7fbff6043b0 0xe1f5ffffffffc3f0

def z1255 : W := mkw 0x0033efbb001bac00 0x0010f9c00001c000

def z1256 : W := mkw 0x6044cf40681b43b0 0xe075ffc0601fc3f0

def z1257 : W := mkw 0x2044cf40681b4190 0x8010fdc0600dc1c0

def z1258 : W := mkw 0x0005d750fa000000 0x0001ffdcfb800000

def z1259 : W := mkw 0x000ff7fbff600000 0x0180fbff1fe00000

def z1260 : W := mkw 0x0000cf04001f1000 0x0071fffc001ff000

def z1261 : W := mkw 0x98b00804009cbf4c 0x984a0000001c3fcc

def z1262 : W := mkw 0x000fd7d9fb200000 0x0000fddc63800000

def z1263 : W := mkw 0x0022cf8f001f9c00 0x0079ffff001ffc00

def z1264 : W := mkw 0x20449d40e8194390 0xe075ffc0f81fc3f0

def z1265 : W := mkw 0x6066df42f81b4bb0 0xe075ffc0f81fc3f0

def z1266 : W := mkw 0x0000c7c929200000 0x0181ffffffe00000

def z1267 : W := mkw 0x0000cf02001b0800 0x0079ffc3001fcc00

def z1268 : W := mkw 0x606e43cb3963ccb0 0x60bc03c31863cc30

def z1269 : W := mkw 0x000c72ebff600000 0x0181ffffffe00000

def z1270 : W := mkw 0x108ff7fbff600308 0x0181ffffffe00000

def z1271 : W := mkw 0x8833efbf009fbc44 0xffffffffffffffff

def z1272 : W := mkw 0x60441040f80040b0 0x60040000f8000030

def z1273 : W := mkw 0x00224b8b00138c00 0x0079fbc30013cc00

def z1274 : W := mkw 0xdc90080400963a6e 0x7e6e000000123e3f

def z1275 : W := mkw 0x74441040f80043ba 0xfe060000f80003ff

def z1276 : W := mkw 0x60441040f80043b0 0xe0650200f81203f0

def z1277 : W := mkw 0xaa00722694c4d4d5 0xfffffa239c7fffff

def z1278 : W := mkw 0x000bb4bbc7600000 0x0180f83f07e00000

def z1279 : W := mkw 0x4400cf02105b0822 0x66fdffc3187fcc33

def z1280 : W := mkw 0x8800180480941244 0x9943fc3ce79c33cc

def z1281 : W := mkw 0x0033efbf001fbc00 0x0051fdfc001df000

def z1282 : W := mkw 0x0033cf9d001f9400 0x0010fddc000dc000

def z1283 : W := mkw 0x8a300804009fbc45 0x1e7a0000001ffc0f

def z1284 : W := mkw 0x9a91bc34c69cb74d 0x9f4bfc3ce79c3fcf

def z1285 : W := mkw 0x20441040e8004390 0x80000000e00003c0

def z1286 : W := mkw 0x10b3efbf061fbc08 0x0079ffff001ffc00

def z1287 : W := mkw 0xb8c41040ee8043dc 0x99020000e78003cc

def z1288 : W := mkw 0x0000ef20001b2000 0x0071ffe0001ff000

def z1289 : W := mkw 0x00306aaf001fbc00 0x0079ffff001ffc00

def z1290 : W := mkw 0x98900804009c334c 0x180200000000300c

def z1291 : W := mkw 0x0033efbf001fbc00 0x0038ffdf000fcc00

def z1292 : W := mkw 0x2000c74028004090 0xe075ffc0f81fc3f0

def z1293 : W := mkw 0x220443c93920c491 0x66bc03c31863cc33

def z1294 : W := mkw 0x6044df40f81b43b0 0xe1f5ffe3fc7fc3f0

def z1295 : W := mkw 0x0000cf89001b8400 0x0079ffc3001fcc00

def z1296 : W := mkw 0x000062af00049400 0x0079ffff001ffc00

def z1297 : W := mkw 0x0033e7bf000dbc00 0x0019ffff000dfc00

def z1298 : W := mkw 0x0033efbd001fb400 0x0071fffc001ff000

def z1299 : W := mkw 0x0033efbf001fbc00 0x197bffff841ffe0c

def z1300 : W := mkw 0x4040cf00001b0320 0x0071ffc0001fc000

def z1301 : W := mkw 0x98918c14429c334c 0x98420000001c33cc

def z1302 : W := mkw 0x9801bc34c694324c 0x9943fc3ce79c33cc

def z1303 : W := mkw 0x000ff7fbff600000 0x61e5fffffff20230

def z1304 : W := mkw 0x0003e7bb00090000 0x0011ffff000dc000

def z1305 : W := mkw 0x000ff7fbff680100 0x8181ffffffec01c0

def z1306 : W := mkw 0x98912834069c334c 0x98420000001c33cc

def z1307 : W := mkw 0x204ff7fbff604190 0x8181ffffffe001c0

def z1308 : W := mkw 0x8a0020af05e49445 0x1f8a003f07e03c0f

def z1309 : W := mkw 0x604e43c9392340b0 0x603403c01803c030

def z1310 : W := mkw 0x20008c4028184090 0xe075ffc0f81fc3f0

def z1311 : W := mkw 0x9c91bc36c6dc3b4e 0xffeffe3ffffe3fff

def z1312 : W := mkw 0x000072ab95600000 0x0181fa3f9fe00000

def z1313 : W := mkw 0x4401f632d6420822 0x67adfe3fffe20c33

def z1314 : W := mkw 0x0002cf8b001b0000 0x0071ffc3001fc000

def z1315 : W := mkw 0x604ff7fbff6040b0 0x6185ffffffe00030

def z1316 : W := mkw 0x98908c04409c334c 0x98420400601c33cc

def z1317 : W := mkw 0xaa000804009cd7d5 0xfe7e0000001fffff

def z1318 : W := mkw 0x000cd7c9ff600000 0x0181ffffffe00000

def z1319 : W := mkw 0x5400cf00001b2a2a 0x7e7fffc0001ffe3f

def z1320 : W := mkw 0xba9130fdefa4f7dd 0xff8e003fffe03fff

def z1321 : W := mkw 0x989138348694324c 0x9943fc3ce79c33cc

def z1322 : W := mkw 0xfe801040ffe043ff 0xff860000ffe003ff

def z1323 : W := mkw 0x00006aab0012ac00 0x0079fbe30013fc00

def z1324 : W := mkw 0x200000c929204090 0xffff07ffffffffff

def z1325 : W := mkw 0x2045b570ee094190 0x8111fdfce78dc1c0

def z1326 : W := mkw 0x10007a2294502208 0x7feffa239c723e3f

def z1327 : W := mkw 0x54007a22d4522b2a 0xffeffa23fc723fff

def z1328 : W := mkw 0x440ff7fbff620822 0x7feffffffff23e3f

def z1329 : W := mkw 0x20041040f8004090 0xe0040000f80003f0

def z1330 : W := mkw 0x98900804009f334c 0x98720000001ff3cc

def z1331 : W := mkw 0x0023e7bb00018400 0x0011ffff0001c000

def z1332 : W := mkw 0x8801b430c6800044 0x9903fc3ce78003cc

def z1333 : W := mkw 0x0033ef36001f3800 0x0071fffc001ff000

def z1334 : W := mkw 0x0033cf9d001fbc00 0x0079ffdc001ffc00

def z1335 : W := mkw 0x200ff7fbff604090 0x61b5ffffffe3c030

def z1336 : W := mkw 0x54007b2294532a2a 0x7ffffbe39c73fe3f

def z1337 : W := mkw 0x98b320bd0684b44c 0x1902003c0780300c

def z1338 : W := mkw 0x0004d740f8000000 0x0101fffcff800000

def z1339 : W := mkw 0xdc90180494dc336e 0xffc600009c7c33ff

def z1340 : W := mkw 0x88000804009c1344 0x98420000001c33cc

def z1341 : W := mkw 0x7444df40f81b6bba 0xe075ffc0f81fc3f0

def z1342 : W := mkw 0x200ff7fbff604090 0xffffffffffffffff

def z1343 : W := mkw 0x8833efbf009fbc44 0x197bffff079ffc0c

def z1344 : W := mkw 0x000fe7fb6b200000 0x0181ffffffe00000

def z1345 : W := mkw 0xe8c41040fa8043f4 0xe0040000fb8003f0

def z1346 : W := mkw 0x624ff7fbff63c4b1 0x67bdffffffe3cc33

def z1347 : W := mkw 0x143befbf077fbc0a 0x1ffbffff07fffc0f

def z1348 : W := mkw 0x0030cf00001b2800 0x0071ffc0001fc000

def z1349 : W := mkw 0x220ff7fbff60c491 0x0191ffffffe1c000

def z1350 : W := mkw 0x98900804009c334c 0x80000000000c01c0

def z1351 : W := mkw 0x0003f732c6000000 0x0101fc3ce7800000

def z1352 : W := mkw 0xd8900804009e336c 0xf8660000001e33fc

def z1353 : W := mkw 0xdcb3efbf009fbf6e 0xfe7fffff001fffff

def z1354 : W := mkw 0x0011cf14001f1000 0x0071ffdc001fc000

def z1355 : W := mkw 0x0033e7bf0004bc00 0x0079ffff001ffc00

def z1356 : W := mkw 0x7444df42fc5b4bba 0xffffffc3fc7fcfff

def z1357 : W := mkw 0x0033adbd001fbc00 0x0079fdfc001ffc00

def z1358 : W := mkw 0x0033efbb001bac00 0x0079fbe30013fc00

def z1359 : W := mkw 0x8801a43400841044 0x9943fc3ce79c33cc

def z1360 : W := mkw 0x0000c78d00049400 0x0079ffff001ffc00

def z1361 : W := mkw 0x0033efbf001fbc00 0x0018fdff000dfc00

def z1362 : W := mkw 0x000fd7d9ff600000 0x0181ffdcffe00000

def z1363 : W := mkw 0xaa100804009cf4d5 0xfe7e0000001fffff

def z1364 : W := mkw 0x1033efbf041fbc08 0x197bffff041ffc0c

def z1365 : W := mkw 0xb8d48d44689d73dc 0x985205c0601df3cc

def z1366 : W := mkw 0x6044df42f81b4bb0 0xe07dffc3f81fcff0

def z1367 : W := mkw 0x000fb5f9ef200000 0x0181ffffffe00000

def z1368 : W := mkw 0x1400ef22045b280a 0x1ffbffe3047ffc0f

def z1369 : W := mkw 0x8891cf14429f1144 0x8071ffdc639fc1c0

def z1370 : W := mkw 0x000ff7fbef200000 0x0101ffffe7800000

def z1371 : W := mkw 0x0000722294400000 0x0181fe3fffe00000

def z1372 : W := mkw 0x204ff7fbff694190 0xe1f5ffffffffc3f0

def z1373 : W := mkw 0x00226bab0013ac00 0x0038fbc30003cc00

def z1374 : W := mkw 0x989dbc34d6dc334c 0x9943fc3ce79c33cc

def z1375 : W := mkw 0x604edf42f85b43b0 0xe075ffc0f81fc3f0

def z1376 : W := mkw 0x6040cf40281b43b0 0xe075ffc0f81fc3f0

def z1377 : W := mkw 0x8800302484841044 0x9943fc3ce79c33cc

def z1378 : W := mkw 0xaa0485cd69a4d4d5 0x801005dc638dc1c0

def z1379 : W := mkw 0x8a0b20bf07e49445 0x0180003f07e00000

def z1380 : W := mkw 0x9cb3efbf06dfbc4e 0x1ffbffff07fffc0f

def z1381 : W := mkw 0x9881bc30c698034c 0x9943fc3ce79c03cc

def z1382 : W := mkw 0x5433efbf105fbe2a 0x7effffff187ffe3f

def z1383 : W := mkw 0x0001b4b9c6000000 0x0101ffffe7800000

def z1384 : W := mkw 0x0033cf9d001f9400 0x0079ffff001ffc00

def z1385 : W := mkw 0x540072229440022a 0x7feffa239c723e3f

def z1386 : W := mkw 0x00008d0000190000 0x0051fdc0001dc000

def z1387 : W := mkw 0xaab385dd6badd5d5 0x801005dc638dc1c0

def z1388 : W := mkw 0x606ff7fbff63ccb0 0x61bdffffffe3cc30

def z1389 : W := mkw 0x000ff7bbd6400000 0x0101ffffe7800000

def z1390 : W := mkw 0x54007a2294522a2a 0xffeffe23fc7e3fff

def z1391 : W := mkw 0x0011efbd001fb400 0x0079ffff001ffc00

def z1392 : W := mkw 0x6044cf40381b40b0 0xe075ffc0f81fc3f0

def z1393 : W := mkw 0x744ff7fbff6043ba 0xff87ffffffe003ff

def z1394 : W := mkw 0x0033efbf001fbc00 0x8079ffffe01fffc0

def z1395 : W := mkw 0x0005f730d6000000 0x0101fc3ce7800000

def z1396 : W := mkw 0x54005a0290522a2a 0x7eeffa0398723e3f

def z1397 : W := mkw 0x54005a0090122a2a 0x7feffa239c723e3f

def z1398 : W := mkw 0x40007a2294520220 0x7feffa239c723e3f

def z1399 : W := mkw 0xaa1184dd29acd4d5 0x801005dc638dc1c0

def z1400 : W := mkw 0x8891bc34c69c3144 0x8141fc3ce79c31c0

def z1401 : W := mkw 0x0033efbf001fbc00 0x66fdffff187ffc33

def z1402 : W := mkw 0x00226baf0017bc00 0x0079ffff001ffc00

def z1403 : W := mkw 0x340020622c40689a 0xffff07e3fc7fffff

def z1404 : W := mkw 0x0001b430c6000000 0x7feffe3ffff23e3f

def z1405 : W := mkw 0x604443c9392340b0 0x60b403c31863c030

def z1406 : W := mkw 0x4077efbf101fbc20 0x0079ffff001ffc00

def z1407 : W := mkw 0x0005f772fe400000 0x0181ffffffe00000

def z1408 : W := mkw 0x200e43cb39604090 0x60b403c31863c030

def z1409 : W := mkw 0xf8c41040f88043fc 0xf8060000f80003fc

def z1410 : W := mkw 0x000ff7fbff600000 0x0180fdff67e00000

def z1411 : W := mkw 0x0033ef32001b2800 0x0030fbc00003c000

def z1412 : W := mkw 0x744cdf40ff7b43ba 0xfff7ffc0ffffc3ff

def z1413 : W := mkw 0x540b7a3296522a2a 0x7feffa239c723e3f

def z1414 : W := mkw 0x60445240f80243b0 0xe0240200f80203f0

def z1415 : W := mkw 0x98900804009c334c 0x98430400e01c33cc

def z1416 : W := mkw 0x9c90282604dc3b4e 0x9fca0023047c3fcf

def z1417 : W := mkw 0x003fefbf421fbc00 0x0079ffff001ffc00

def z1418 : W := mkw 0x2001b470ee004090 0xe175fffcff9fc3f0

def z1419 : W := mkw 0xea444bcd39bfd7f5 0xfefe03c3187fffff

def z1420 : W := mkw 0x6044d740f80340b0 0xe075ffc0f81fc3f0

def z1421 : W := mkw 0x54807a22d6522b2a 0x7feffa239c723e3f

def z1422 : W := mkw 0x98b3efbf069fbf4c 0x997bffff079fffcc

def z1423 : W := mkw 0x8a3320bf0084bc45 0x1e0a003f00003c0f

def z1424 : W := mkw 0x0011ef36001f3800 0x0079ffff001ffc00

def z1425 : W := mkw 0x6244d7c9f923c4b1 0x67bdffffffe3cc33

def z1426 : W := mkw 0xaa0f30ffffe4d4d5 0xff8e003fffe03fff

def z1427 : W := mkw 0x200ff7fbff604090 0xe185ffffffe003f0

def z1428 : W := mkw 0x0003e7bb42000000 0x0001ffff63800000

def z1429 : W := mkw 0xde0008040096be6f 0x7e6e000000123e3f

def z1430 : W := mkw 0x604cdf40fb3b43b0 0xe075ffc0fb9fc3f0

def z1431 : W := mkw 0x6044df00d01b43b0 0xe075ffc0001fc3f0

def z1432 : W := mkw 0xf8d53074fe8473fc 0xf906003cff8033fc

def z1433 : W := mkw 0x2004d740f8004090 0x8011ffc0f80dc1c0

def z1434 : W := mkw 0x002ff7fbff618400 0x0191ffffffe1c000

def z1435 : W := mkw 0x0044cf00401b0100 0x0071ffc0001fc000

def z1436 : W := mkw 0x0003efbb001b2800 0x0079ffff001ffc00

def z1437 : W := mkw 0x003befbf033fbc00 0x0079ffff039ffc00

def z1438 : W := mkw 0x0001303086000000 0x0101f83c87800000

def z1439 : W := mkw 0xaa000804009fd4d5 0xfe7e0000001fffff

def z1440 : W := mkw 0x6044df40f81b43b0 0xf977ffe0fc1ff3fc

def z1441 : W := mkw 0x6040df00901b43b0 0xe075ffc0981fc3f0

def z1442 : W := mkw 0x000f72fbff600000 0x0181fa3fffe00000

def z1443 : W := mkw 0x8a0be7bf07e49445 0x1ffbffff07fffc0f

def z1444 : W := mkw 0xdcb1bc34c69fbf6e 0xff7ffc3ce79fffff

def z1445 : W := mkw 0x60449440f80843b0 0xe0040400f80c03f0

def z1446 : W := mkw 0x0030cf04001f9400 0x0071ffc0001fc000

def z1447 : W := mkw 0x5400722294402a2a 0x7f8ffa239c603e3f

def z1448 : W := mkw 0x000ff7fbff600000 0x0001ffdcfb800000

def z1449 : W := mkw 0x1001b430c6000208 0x1903fc3ce780020c

def z1450 : W := mkw 0xfe441040fde043ff 0xff860000ffe003ff

def z1451 : W := mkw 0x6044df40f81b43b0 0xe6fdffc3f87fcff3

def z1452 : W := mkw 0x9891ef34069f304c 0x1973fffc079ff00c

def z1453 : W := mkw 0x54b3ff32d65b2b2a 0x0000f80000000000

def z1454 : W := mkw 0x6045df50fa1b43b0 0xe075ffdcfb9fc3f0

def z1455 : W := mkw 0x0023efbb0013ac00 0x0079ffff0013fc00

def z1456 : W := mkw 0x9e006aaf05f6bc4f 0x1ffbffff07fffc0f

def z1457 : W := mkw 0xaa300804009ffcd5 0x80780000001ffdc0

def z1458 : W := mkw 0x54007a2294522a2a 0x7feffe3ffff23e3f

def z1459 : W := mkw 0x60441840f81243b0 0xe0640000f81203f0

def z1460 : W := mkw 0x4000cf00101b0020 0x6075ffc0181fc030

def z1461 : W := mkw 0x8881b430c6800144 0x8101fc3ce78001c0

def z1462 : W := mkw 0x000052c9b9200000 0x0181ffffffe00000

def z1463 : W := mkw 0x6044cf40781b41b0 0xe075ffc0781fc1f0

def z1464 : W := mkw 0x0001b430c6000000 0x0100f83c07800000

def z1465 : W := mkw 0x6044df40f81b43b0 0xfe7fffc0f81fffff

def z1466 : W := mkw 0x000ff7fbff600000 0x67adffffffe20c33

def z1467 : W := mkw 0x60449d40f81943b0 0xe055fdc0f81dc3f0

def z1468 : W := mkw 0x6044df40fc5b43b0 0xe1f5ffc0fc7fc3f0

def z1469 : W := mkw 0x6074df40f81b6bb0 0xe075ffc0f81fc3f0

def z1470 : W := mkw 0x220e43cb39604091 0x668403c318600033

def z1471 : W := mkw 0x88900804009c1344 0x80400000001c03c0

def z1472 : W := mkw 0x220042cb3960c491 0x66bc03c31863cc33

def z1473 : W := mkw 0x0031ef34001fbc00 0x0079fffc001ffc00

def z1474 : W := mkw 0x9811bc34849c324c 0x9943fc3ce79c33cc

def z1475 : W := mkw 0x0003e7bf00049400 0x0011ffff000dc000

def z1476 : W := mkw 0x8a3befbf07ffbc45 0x1ffbffff07fffc0f

def z1477 : W := mkw 0x8a3320bf01a4bc45 0x0008003f03803c00

def z1478 : W := mkw 0x9891b434c68c134c 0x9903fc3ce78c03cc

def z1479 : W := mkw 0xb8900804009c73dc 0xf8760000001ff3fc

def z1480 : W := mkw 0x540ff7fbff60022a 0x7feffffffff23e3f

def z1481 : W := mkw 0xaa001040bde040d5 0xff860000ffe003ff

def z1482 : W := mkw 0xfcd00804009f7bfe 0xfe7e0000001fffff

def z1483 : W := mkw 0x1091b430c6002008 0x0101fc3ce7800000

def z1484 : W := mkw 0xe8441040f88043f4 0xf9060000ff8003fc

def z1485 : W := mkw 0x98b1bc34c69cbf4c 0x994bfc3ce79c3fcc

def z1486 : W := mkw 0x9a9120bd07a4b44d 0x1902003c0780300c

def z1487 : W := mkw 0x00019c10c2180300 0x8041fc1ce39c03c0

def z1488 : W := mkw 0x989120bd0684b44c 0x190a003f07803c0c

def z1489 : W := mkw 0xb8d00804009d73dc 0x98520000001df3cc

def z1490 : W := mkw 0x9891bc34d6dc334c 0x99c3fc3cfffc33cc

def z1491 : W := mkw 0x0033efbf001fbc00 0x0011ffff000dc000

def z1492 : W := mkw 0x000bb4fbef600000 0x0181ffffffe00000

def z1493 : W := mkw 0x0001b470ef200000 0x0181fc3cffe00000

def z1494 : W := mkw 0x020ff7fbff608401 0x0789ffffffe00c03

def z1495 : W := mkw 0x74441040bc4042ba 0x7f8600009c60023f

def z1496 : W := mkw 0x604f30fbff6043b0 0xe184003fffe003f0

def z1497 : W := mkw 0x140072229440280a 0x7feffa239c723e3f

def z1498 : W := mkw 0x8800008d00849444 0xffff07ffffffffff

def z1499 : W := mkw 0x0000cf00001b0000 0x0030fbc00003c000

def z1500 : W := mkw 0x54447b2294532a2a 0x7feffa239c723e3f

def z1501 : W := mkw 0x0003e7bb00000000 0x0071ffff001fc000

def z1502 : W := mkw 0x0003efbf0016bc00 0x0079ffff001ffc00

def z1503 : W := mkw 0x6077df50f81b43b0 0xe075ffc0f81fc3f0

def z1504 : W := mkw 0x8a33efbf01bfbc45 0x0079ffff039ffc00

def z1505 : W := mkw 0xfe300804009ffeff 0xfe7e0000001fffff

def z1506 : W := mkw 0x000fa5f96b200000 0x0001fdfc63800000

def z1507 : W := mkw 0x98bbefbf07ffbc4c 0x19fbffff07fffc0c

def z1508 : W := mkw 0xba801040efa043dd 0x99020000e78003cc

def z1509 : W := mkw 0xaa7785dd69add5d5 0x801005dc638dc1c0

def z1510 : W := mkw 0x98b00804009f3b4c 0x98420000001c33cc

def z1511 : W := mkw 0x0000180080100200 0x7feffa239c723e3f

def z1512 : W := mkw 0x8801bc34c69c1344 0x9943fc3ce79c33cc

def z1513 : W := mkw 0xfe0030efbde4feff 0xff8e003fffe03fff

def z1514 : W := mkw 0x98919c14c29c334c 0x9843fc1ce39c33cc

def z1515 : W := mkw 0x5400108d9444962a 0x7fff07ff9c7ffe3f

def z1516 : W := mkw 0x40007a2290122a20 0x7feffa239c723e3f

def z1517 : W := mkw 0x000fe7fb6b200000 0x0000fddc63800000

def z1518 : W := mkw 0x8891ac34429c3144 0x9943fc3ce79c33cc

def z1519 : W := mkw 0xe8d00804009f53f4 0xe0740000001fc3f0

def z1520 : W := mkw 0x744c1040ff6043ba 0xff860000ffe003ff

def z1521 : W := mkw 0x54917a3296522a2a 0x7feffa239c723e3f

def z1522 : W := mkw 0x98919c14c69c134c 0x9943fc1ce79c03cc

def z1523 : W := mkw 0x9ab320bf07a4bc4d 0x1f8a003f07e03c0f

def z1524 : W := mkw 0x000ff7fbff600000 0x19c3fffffff0320c

def z1525 : W := mkw 0x00004a8d00169400 0x0079ffff001ffc00

def z1526 : W := mkw 0x1400382284502a0a 0x7feffa239c723e3f

def z1527 : W := mkw 0x604ff7fbff6340b0 0xe1f5ffffffffc3f0

def z1528 : W := mkw 0x604c1040fb2043b0 0xe0040000fb8003f0

def z1529 : W := mkw 0xfe400804009fffff 0xfe7e0000001fffff

def z1530 : W := mkw 0x54307a22945b2a2a 0x7feffa239c723e3f

def z1531 : W := mkw 0x003befbf017fbc00 0x00f9ffff007ffc00

def z1532 : W := mkw 0x0001f632d6400000 0x0101fc3ce7800000

def z1533 : W := mkw 0x000fb5f9ef200000 0x0000fddc63800000

def z1534 : W := mkw 0x60441040f80043b0 0x6004000018000030

def z1535 : W := mkw 0x0000282000102000 0x7feffa239c723e3f

def z1536 : W := mkw 0x604fdf50fa1b43b0 0xe075ffc0f81fc3f0

def z1537 : W := mkw 0x320038e9ad30e699 0x7ffffbe39c73fe3f

def z1538 : W := mkw 0x7444df40f81b6bba 0xffffffe3fc7fffff

def z1539 : W := mkw 0x0000efaf001fbc00 0x0079ffff001ffc00

def z1540 : W := mkw 0x000db4f9ff600000 0x0181ffffffe00000

def z1541 : W := mkw 0x0000cf00001b0000 0x6075ffc0981fc230

def z1542 : W := mkw 0x00b3efbf421fbd00 0x0079ffff001ffc00

def z1543 : W := mkw 0x0004df40f81b0300 0x8071ffc0f81fc3c0

def z1544 : W := mkw 0x9e0b20bf07e4bc4f 0x1f8a003f07e03c0f

def z1545 : W := mkw 0x0003efbf001f9400 0x0079ffff001ffc00

def z1546 : W := mkw 0x70c4df40fe1b43b8 0xe075ffc0f81fc3f0

def z1547 : W := mkw 0x220ff7fbff60c491 0x7ffffffffff3fe3f

def z1548 : W := mkw 0xea441040f88043f5 0xfe060000f80003ff

def z1549 : W := mkw 0x8a33efbf009fbc45 0x1e7bffff001ffc0f

def z1550 : W := mkw 0x0000c70000090000 0x0011ffc0000dc000

def z1551 : W := mkw 0xea400804009fd7f5 0xe0740000001fc3f0

def z1552 : W := mkw 0x400ff7fbff620020 0x61a5ffffffe20030

def z1553 : W := mkw 0x60445b40b81342b0 0xe075ffc0f81fc3f0

def z1554 : W := mkw 0x624443c93923c4b1 0x603403c01803c030

def z1555 : W := mkw 0x4000cf00001b0220 0x6075ffc0001fc230

def z1556 : W := mkw 0xba9008cd29bcf7dd 0xfefe03c3187fffff

def z1557 : W := mkw 0x1401b432c640280a 0x1f8bfc3fe7e03c0f

def z1558 : W := mkw 0x6000df40b81b42b0 0xe075ffc0f81fc3f0

def z1559 : W := mkw 0x6044df42f85b43b0 0xe0f5ffc3f87fc3f0

def z1560 : W := mkw 0x98b3efbf009fbc4c 0x187bffff001ffc0c

def z1561 : W := mkw 0x7044df40fc1b43b8 0xf977ffc0fc1fc3fc

def z1562 : W := mkw 0xba0008040094f6dd 0xfe7e0000001fffff

def z1563 : W := mkw 0x9891bc34c69c334c 0x9842fc1c639c33cc

def z1564 : W := mkw 0x9891bc34c69c334c 0x996bfe3fe79e3fcc

def z1565 : W := mkw 0x000ff7f9ff200000 0x0101fffcff800000

def z1566 : W := mkw 0xea441040f9a043f5 0xe0040000fb8003f0

def z1567 : W := mkw 0x0033efbf045fbc00 0x01f9ffff047ffc00

def z1568 : W := mkw 0x6044d740f80b41b0 0xe035ffc0f80fc1f0

def z1569 : W := mkw 0x4433efbf105fbc22 0x0079ffff001ffc00

def z1570 : W := mkw 0x00009c00c0180300 0x8141fc3ce79c03c0

def z1571 : W := mkw 0x626643cb3923ccb1 0x66bc03c31863cc33

def z1572 : W := mkw 0x000ff732d6400000 0x0100f83c07800000

def z1573 : W := mkw 0x220ff7fbff60c491 0xe7fdffffffffcff3

def z1574 : W := mkw 0x00338d9d001d9400 0x0051fddc001dc000

def z1575 : W := mkw 0xdc91bc34c69c336e 0xff47fc3ce79c33ff

def z1576 : W := mkw 0x0001723296400000 0x0181fa3f9fe00000

def z1577 : W := mkw 0x000bb4b9c7200000 0x0101fc3ce7800000

def z1578 : W := mkw 0x7444df40fc5b6bba 0xffffffc0fc7fffff

def z1579 : W := mkw 0x0023f7bbc6038c00 0x0139ffffe783cc00

def z1580 : W := mkw 0x4433efbf105fbc22 0x7fffffff9c7ffe3f

def z1581 : W := mkw 0x60445340f80343b0 0xe0040000f80003f0

def z1582 : W := mkw 0x000062eb29200000 0x0181ffffffe00000

def z1583 : W := mkw 0x003ff7fbff602800 0x0181ffffffe00000

def z1584 : W := mkw 0x0011acbd001cb400 0x0051fdfc001df000

def z1585 : W := mkw 0x6044df40f81b6bb0 0xe07dffc0f81ffff0

def z1586 : W := mkw 0x0022cf89001b8400 0x0071ffc0001fc000

def z1587 : W := mkw 0xea001040b9a042f5 0xff860000ffe003ff

def z1588 : W := mkw 0x0033efbf001fbc00 0x1ffbffff047ffc0f

def z1589 : W := mkw 0x0033acbf001cbc00 0x0079ffff001ffc00

def z1590 : W := mkw 0x60441840f81b43b0 0xe0040000f80003f0

def z1591 : W := mkw 0xaa041040f9a040d5 0xff860000ffe003ff

def z1592 : W := mkw 0x000ff772ff600000 0x0181fc3cffe00000

def z1593 : W := mkw 0x0030ef26001fbc00 0x0079ffe3001ffc00

def z1594 : W := mkw 0x00006a2200122800 0x0079ffe3001ffc00

def z1595 : W := mkw 0x88009404c0841044 0x9943fc3ce79c33cc

def z1596 : W := mkw 0x8801b434c6841044 0x8101fc3ce78c01c0

def z1597 : W := mkw 0x60441040fc4043b0 0xe1840000fc6003f0

def z1598 : W := mkw 0x540008c929322a2a 0x7fef07fffff23e3f

def z1599 : W := mkw 0xf8f00804009ffffc 0xf87e0000001ffffc

def z1600 : W := mkw 0x8a3b20bf07e4bc45 0x1f8a003f07e03c0f

def z1601 : W := mkw 0x9891bc34c69c334c 0x99c3fe3ffffc33cc

def z1602 : W := mkw 0x140ff7fbff60000a 0x1f83ffffffe0000f

def z1603 : W := mkw 0x8833efbf009fbc44 0x8079ffff639ffdc0

def z1604 : W := mkw 0x76001040bd6042bb 0x7f8600009c60023f

def z1605 : W := mkw 0x00008c8d001c9400 0x0079ffff001ffc00

def z1606 : W := mkw 0x544fff32d65b2b2a 0x0000f80000000000

def z1607 : W := mkw 0xaa001040e9a043d5 0xff860000ffe003ff

def z1608 : W := mkw 0xe8400804009f53f4 0xf8760000001ff3fc

def z1609 : W := mkw 0x989fbd34c69c334c 0x9943fc3ce79c33cc

def z1610 : W := mkw 0x8891ac34429c3144 0x8000fc1c638c01c0

def z1611 : W := mkw 0x6004df40f81242b0 0xe075ffc0f81fc3f0

def z1612 : W := mkw 0x0000cf89001b0000 0x0071ffff001fc000

def z1613 : W := mkw 0x70c41040fe0043b8 0xe0040000f80003f0

def z1614 : W := mkw 0xdc91bc34c69e3b6e 0x9943fc3ce79c33cc

def z1615 : W := mkw 0x540ff7fbff60022a 0x0181ffffffe00000

def z1616 : W := mkw 0x000f95d9eb200000 0x0001fddce3800000

def z1617 : W := mkw 0x0011ac34001c3000 0x0071fffc001ff000

def z1618 : W := mkw 0xea700804009ffff5 0xfe7e0000001fffff

def z1619 : W := mkw 0x44005a0290520a22 0x7feffa239c723e3f

def z1620 : W := mkw 0x100ff7fbff600208 0x1983ffffffe0020c

def z1621 : W := mkw 0x000fe7fb7b600000 0x0081ffff7be00000

def z1622 : W := mkw 0x88919c14c29c1344 0x9943fc3ce79c33cc

def z1623 : W := mkw 0x9891ac34429c334c 0x9843fc3c639c33cc

def z1624 : W := mkw 0x9891b434c684304c 0x9943fc3ce79c33cc

def z1625 : W := mkw 0x9891bc34c69c334c 0x8041fc3c639c31c0

def z1626 : W := mkw 0x9a91acbd07bcb44d 0x1ffbffff07fffc0f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z7,z2,z3,z4,z5]),(0,[z0,z1,z2,z8,z3,z4,z5])],[(1,[z9,z1,z10,z3,z4,z5]),(0,[z0,z1,z2,z3,z11,z4,z5]),(0,[z12,z13,z0,z2,z3,z4,z5]),(0,[z14,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z15])],[(0,[z0,z16,z1,z2,z3,z17,z5]),(0,[z18,z19,z1,z2,z3,z4,z5]),(0,[z20,z0,z1,z2,z3,z4,z21]),(0,[z0,z1,z22,z2,z3,z4,z5]),(0,[z0,z1,z23,z2,z3,z4,z5])],[(0,[z13,z0,z2,z3,z4,z21,z5]),(0,[z0,z24,z2,z25,z3,z4,z5]),(0,[z0,z1,z26,z2,z3,z4,z5])],[],[(0,[z0,z1,z27,z28,z3,z4,z5])],[(0,[z29,z30,z1,z2,z3,z4,z5]),(0,[z16,z1,z2,z3,z4,z21,z5]),(0,[z0,z1,z2,z2,z3,z4,z5]),(0,[z31,z0,z1,z2,z3,z5,z32]),(0,[z33,z0,z1,z2,z3,z4,z6]),(1,[z0,z34,z2,z3,z4,z5])],[(0,[z31,z0,z1,z2,z35,z3,z5])],[(0,[z0,z1,z36,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z37,z5]),(0,[z38,z0,z1,z39,z3,z4,z5])],[(0,[z9,z0,z1,z2,z3,z4,z5])],[(0,[z18,z40,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z41,z4,z5,z42]),(0,[z13,z0,z2,z3,z43,z4,z5]),(0,[z0,z1,z2,z3,z44,z4,z5])],[(0,[z0,z1,z45,z10,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z46]),(0,[z0,z1,z47,z2,z3,z4,z5]),(0,[z0,z1,z39,z2,z3,z4,z5]),(0,[z0,z1,z48,z49,z2,z3,z5]),(1,[z50,z1,z2,z3,z4,z5]),(0,[z51,z0,z1,z2,z3,z4,z5]),(1,[z0,z52,z2,z3,z4,z5])],[(0,[z53,z1,z2,z54,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z55,z56])],[(0,[z57,z0,z1,z2,z3,z4,z5]),(0,[z58,z0,z1,z2,z3,z4,z5]),(0,[z0,z59,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z60,z4,z5]),(0,[z0,z1,z28,z2,z4,z5,z56]),(0,[z0,z1,z61,z2,z3,z4,z5]),(0,[z0,z62,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z42])],[]],
   [[(0,[z0,z63,z1,z2,z3,z4,z5]),(0,[z18,z1,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z64,z5,z65])],[(0,[z53,z1,z2,z3,z66,z4,z5]),(0,[z13,z18,z1,z2,z3,z4,z5]),(0,[z13,z0,z67,z2,z3,z4,z5])],[(0,[z0,z1,z2,z68,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z69,z5]),(0,[z0,z1,z2,z3,z4,z5,z70]),(0,[z0,z1,z71,z2,z3,z4,z5])],[(1,[z0,z72,z2,z3,z4,z5])],[(1,[z73,z0,z1,z2,z4,z5])],[(0,[z53,z9,z1,z2,z3,z4,z5]),(0,[z40,z0,z1,z2,z66,z4,z5]),(0,[z13,z0,z48,z2,z3,z4,z5]),(0,[z0,z1,z74,z2,z3,z4,z5]),(0,[z75,z0,z1,z2,z3,z4,z5])],[(0,[z13,z0,z2,z3,z4,z76,z5]),(0,[z0,z77,z1,z78,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z79]),(0,[z0,z1,z80,z2,z3,z4,z5]),(0,[z81,z0,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z82,z4,z5]),(0,[z0,z83,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z43,z4,z65]),(1,[z0,z84,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z85])],[(0,[z86,z18,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z87,z4,z5]),(0,[z13,z0,z2,z3,z4,z5,z6])],[(0,[z53,z1,z2,z3,z4,z21,z5]),(1,[z88,z0,z2,z3,z4,z5]),(0,[z89,z18,z1,z2,z3,z4,z5]),(0,[z31,z0,z2,z25,z3,z4,z5]),(0,[z1,z2,z3,z90,z41,z4,z5]),(1,[z0,z91,z2,z3,z92,z5]),(0,[z93,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z10,z2,z94,z4,z5]),(0,[z18,z1,z2,z3,z4,z95,z5]),(1,[z0,z1,z2,z96,z4,z5]),(0,[z0,z1,z2,z3,z97,z4,z5])],[(0,[z20,z1,z2,z3,z41,z4,z5]),(0,[z13,z0,z26,z2,z3,z4,z5])],[(0,[z18,z98,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z99,z41,z4,z5]),(1,[z2,z25,z3,z100,z4,z5]),(0,[z0,z28,z2,z25,z3,z4,z5]),(0,[z0,z91,z1,z2,z3,z43,z5]),(0,[z0,z1,z48,z3,z4,z5,z32]),(0,[z101,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z26,z2,z3,z4,z56])],[(0,[z102,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z103,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z104,z4,z5]),(0,[z0,z1,z2,z35,z3,z105,z5])],[(0,[z0,z91,z2,z78,z3,z4,z5]),(0,[z93,z0,z1,z106,z2,z4,z5])],[(0,[z29,z1,z2,z54,z3,z4,z5]),(0,[z0,z107,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z108,z4,z5])]],
   [[(0,[z0,z1,z109,z2,z3,z4,z5])],[],[(0,[z1,z2,z3,z41,z4,z5,z32]),(0,[z0,z1,z2,z3,z4,z5,z110]),(0,[z0,z1,z111,z2,z3,z4,z5])],[(0,[z29,z1,z2,z3,z66,z4,z5]),(0,[z0,z1,z112,z2,z3,z4,z5]),(0,[z0,z1,z2,z113,z3,z4,z5]),(0,[z38,z0,z2,z25,z3,z4,z5]),(0,[z114,z0,z1,z2,z3,z4,z5]),(0,[z93,z0,z1,z2,z3,z105,z5])],[(0,[z13,z0,z39,z2,z3,z4,z5]),(0,[z0,z107,z1,z106,z2,z4,z5]),(0,[z0,z1,z2,z3,z115,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z116]),(0,[z93,z0,z1,z2,z117,z4,z5])],[(0,[z18,z0,z1,z2,z3,z5,z32]),(1,[z118,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z32]),(0,[z0,z1,z24,z2,z119,z4,z5])],[(0,[z13,z0,z16,z2,z3,z4,z5]),(0,[z40,z0,z1,z2,z120,z4,z5]),(0,[z13,z0,z2,z3,z4,z5,z42]),(0,[z0,z1,z121,z2,z3,z4,z5]),(0,[z38,z50,z1,z2,z3,z4,z5])],[(0,[z29,z9,z1,z2,z3,z4,z5]),(0,[z0,z1,z122,z2,z3,z4,z5]),(1,[z18,z1,z2,z3,z123,z5]),(1,[z13,z0,z2,z90,z4,z5]),(0,[z0,z1,z2,z3,z124,z4,z5])],[(0,[z18,z1,z49,z2,z3,z4,z5]),(1,[z0,z1,z3,z4,z5,z125]),(0,[z93,z0,z1,z49,z2,z3,z5])],[(0,[z0,z1,z2,z126,z3,z4,z5]),(0,[z1,z67,z2,z3,z41,z4,z5]),(0,[z0,z1,z2,z127,z3,z4,z5])],[(0,[z0,z1,z2,z128,z3,z4,z5]),(1,[z0,z1,z2,z3,z5,z79])],[(0,[z29,z1,z2,z3,z4,z21,z5]),(0,[z0,z1,z2,z3,z4,z5,z129]),(0,[z0,z1,z2,z3,z4,z5,z130]),(0,[z0,z2,z25,z3,z43,z4,z5]),(1,[z1,z131,z2,z3,z4,z5])],[(0,[z0,z1,z47,z2,z3,z5,z132]),(0,[z0,z1,z133,z2,z3,z4,z5])],[(0,[z134,z0,z1,z2,z3,z4,z5]),(0,[z18,z59,z1,z2,z3,z4,z5]),(0,[z1,z135,z2,z3,z41,z4,z5]),(0,[z0,z1,z136,z2,z3,z4,z5]),(0,[z0,z59,z137,z2,z3,z4,z5]),(0,[z0,z1,z34,z2,z3,z4,z5])],[(0,[z30,z0,z77,z2,z3,z4,z5]),(0,[z40,z0,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z138,z4,z5]),(0,[z0,z2,z3,z123,z4,z95,z5])],[(0,[z0,z1,z2,z3,z139,z4,z5]),(0,[z0,z1,z2,z3,z140,z4,z5]),(0,[z93,z0,z1,z28,z2,z4,z5])]],
   [[(1,[z141,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z142])],[(0,[z143,z0,z1,z2,z3,z4,z5]),(0,[z1,z2,z25,z3,z100,z4,z5]),(1,[z144,z1,z2,z3,z4,z5])],[(0,[z145,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z146,z3,z4,z5]),(1,[z0,z1,z2,z3,z147,z5])],[(0,[z29,z0,z16,z2,z3,z4,z5]),(0,[z18,z1,z27,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z100,z4,z5]),(0,[z0,z1,z2,z3,z148,z4,z5])],[],[(0,[z9,z1,z10,z2,z3,z4,z5]),(0,[z149,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z67,z2,z150,z4,z5]),(0,[z0,z1,z2,z3,z4,z151,z5]),(0,[z0,z107,z1,z28,z2,z4,z5]),(0,[z0,z152,z2,z25,z3,z4,z5]),(0,[z153,z0,z1,z2,z3,z4,z5])],[(0,[z30,z16,z1,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z4,z76,z5]),(0,[z0,z1,z154,z2,z3,z4,z5])],[(0,[z0,z16,z1,z2,z3,z155,z5]),(0,[z18,z1,z2,z120,z3,z4,z5]),(0,[z156,z13,z0,z2,z3,z4,z5]),(0,[z0,z1,z157,z2,z3,z4,z5]),(1,[z0,z1,z47,z2,z3,z5])],[(0,[z158,z0,z1,z2,z3,z4,z5]),(1,[z0,z159,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z160,z4,z5]),(1,[z0,z1,z2,z3,z161,z5]),(0,[z0,z1,z2,z3,z4,z5,z162]),(0,[z0,z1,z163,z2,z3,z4,z5]),(0,[z0,z1,z3,z64,z4,z5,z32])],[(0,[z0,z1,z72,z2,z3,z4,z5])],[(0,[z18,z77,z1,z2,z3,z4,z5]),(0,[z164,z0,z1,z2,z3,z4,z5])],[(0,[z165,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z166,z5]),(0,[z0,z1,z167,z2,z3,z4,z5])],[(0,[z168,z18,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z169,z3,z4,z5]),(0,[z13,z0,z2,z3,z4,z5,z32])],[(0,[z29,z0,z2,z3,z4,z92,z5]),(0,[z0,z1,z2,z3,z4,z5,z170]),(0,[z1,z2,z35,z3,z41,z4,z5]),(0,[z0,z1,z2,z171,z4,z5,z172])],[(0,[z18,z1,z2,z3,z4,z173,z5]),(0,[z0,z1,z2,z3,z4,z174,z5])]],
   [[(0,[z30,z0,z1,z2,z175,z4,z5]),(0,[z0,z1,z2,z3,z176,z4,z5]),(0,[z0,z1,z2,z3,z177,z4,z5]),(0,[z178,z0,z1,z2,z3,z4,z5])],[(0,[z0,z179,z2,z25,z3,z4,z5]),(0,[z180,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z119,z4,z5]),(0,[z0,z1,z2,z181,z3,z4,z5])],[(0,[z0,z2,z25,z3,z4,z5,z182]),(0,[z1,z28,z183,z2,z3,z4,z5])],[],[(0,[z184,z18,z1,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z4,z5,z65]),(0,[z0,z185,z2,z3,z43,z4,z5])],[(0,[z186,z1,z2,z3,z41,z4,z5]),(0,[z187,z0,z1,z3,z4,z5,z132]),(0,[z0,z1,z188,z2,z3,z4,z5])],[(0,[z0,z189,z1,z2,z3,z4,z5]),(0,[z190,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z191,z4,z5])],[(0,[z9,z16,z1,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z95,z5,z132])],[(0,[z0,z1,z2,z3,z4,z192,z5])],[(1,[z29,z193,z2,z3,z4,z5]),(0,[z0,z1,z194,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z195])],[(0,[z0,z2,z25,z35,z3,z4,z5]),(0,[z0,z1,z188,z3,z4,z5,z65])],[(0,[z0,z1,z2,z3,z4,z196,z5]),(0,[z59,z1,z2,z3,z41,z4,z5]),(1,[z0,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z197]),(0,[z0,z1,z2,z3,z4,z198,z5])],[(0,[z0,z2,z3,z4,z5,z142,z65])],[(0,[z19,z1,z2,z3,z41,z4,z5]),(0,[z0,z1,z2,z3,z90,z4,z5]),(0,[z0,z1,z2,z3,z199,z4,z5]),(0,[z0,z1,z179,z2,z3,z43,z5])],[(0,[z0,z1,z2,z3,z4,z5,z200]),(0,[z53,z18,z1,z2,z3,z4,z5]),(0,[z201,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z202,z2,z3,z4,z5])]],
   [[(0,[z203,z0,z1,z2,z3,z4,z5])],[(0,[z0,z2,z25,z3,z4,z92,z5])],[(0,[z0,z1,z2,z3,z4,z5,z204]),(0,[z0,z67,z2,z78,z3,z4,z5]),(0,[z0,z1,z2,z205,z3,z4,z5]),(1,[z0,z1,z3,z4,z5,z206])],[(0,[z30,z0,z2,z3,z4,z92,z5]),(0,[z0,z159,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z207,z5]),(0,[z1,z208,z2,z3,z41,z4,z5]),(0,[z13,z0,z1,z2,z105,z4,z5])],[(1,[z0,z1,z3,z4,z5,z209])],[(0,[z0,z1,z2,z3,z210,z4,z5]),(0,[z38,z0,z1,z3,z4,z5,z172])],[(0,[z18,z1,z2,z3,z4,z4,z5]),(0,[z0,z1,z2,z3,z4,z211,z5]),(0,[z38,z0,z1,z28,z3,z4,z5])],[(0,[z212,z0,z1,z2,z3,z4,z5]),(0,[z0,z77,z2,z3,z123,z4,z5]),(0,[z0,z39,z2,z25,z3,z4,z5])],[],[(0,[z213,z18,z1,z2,z3,z4,z5]),(0,[z213,z0,z67,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z214,z5])],[(0,[z215,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z216,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z217])],[(0,[z0,z1,z26,z2,z99,z4,z5])],[(0,[z0,z1,z218,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z4,z5,z32]),(0,[z0,z1,z2,z219,z3,z4,z5]),(0,[z0,z1,z220,z2,z3,z4,z5])],[(0,[z0,z2,z25,z3,z66,z4,z5]),(0,[z0,z91,z1,z2,z3,z4,z5]),(1,[z38,z0,z1,z3,z4,z172])],[(0,[z1,z24,z2,z3,z41,z4,z5])]],
   [[(0,[z0,z1,z221,z2,z3,z4,z5]),(0,[z222,z0,z1,z2,z3,z4,z5]),(0,[z101,z0,z2,z3,z4,z5,z56])],[(0,[z33,z0,z2,z25,z3,z4,z5]),(0,[z0,z1,z223,z2,z3,z4,z5]),(0,[z0,z1,z2,z99,z105,z4,z5]),(0,[z0,z1,z2,z105,z4,z5,z42])],[(1,[z13,z0,z2,z117,z4,z5])],[(0,[z224,z0,z1,z2,z3,z4,z5]),(0,[z225,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z226,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z227,z4,z5]),(0,[z228,z13,z0,z2,z3,z4,z5]),(0,[z229,z1,z2,z3,z4,z5,z132]),(0,[z0,z1,z2,z3,z4,z5,z230]),(0,[z0,z1,z24,z2,z3,z43,z5])],[(0,[z0,z1,z231,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z232,z4,z5]),(0,[z0,z1,z233,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z234,z5])],[(1,[z93,z18,z1,z2,z3,z5]),(0,[z0,z1,z39,z2,z99,z4,z5]),(0,[z0,z1,z2,z3,z235,z4,z5])],[(0,[z0,z1,z2,z236,z3,z4,z5]),(0,[z0,z2,z25,z3,z4,z21,z5]),(0,[z0,z1,z2,z3,z4,z237,z5]),(0,[z13,z0,z2,z3,z90,z4,z5]),(0,[z0,z1,z2,z3,z238,z4,z5])],[(0,[z9,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z239,z2,z3,z4,z5]),(0,[z0,z1,z28,z3,z99,z4,z5]),(0,[z240,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z241,z4,z5]),(0,[z242,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z243]),(0,[z0,z1,z2,z3,z4,z5,z244]),(0,[z0,z1,z2,z3,z4,z245,z5]),(1,[z0,z186,z2,z3,z4,z5]),(0,[z38,z0,z1,z3,z64,z4,z5])],[(0,[z18,z1,z28,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z246,z4,z5])],[(0,[z38,z168,z0,z1,z3,z4,z5]),(0,[z0,z1,z247,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z100,z4,z5]),(0,[z0,z1,z248,z3,z4,z5,z56])],[(1,[z33,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z249,z3,z4,z5]),(0,[z250,z0,z1,z2,z3,z4,z5]),(0,[z251,z0,z1,z2,z3,z4,z5])],[(0,[z19,z0,z1,z2,z117,z4,z5]),(0,[z0,z1,z2,z3,z252,z4,z5]),(0,[z0,z1,z253,z2,z3,z4,z5]),(0,[z0,z91,z1,z49,z2,z3,z5])],[(0,[z0,z254,z1,z2,z3,z4,z5]),(0,[z33,z19,z1,z2,z3,z4,z5]),(0,[z255,z1,z24,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z234,z5,z65])],[(0,[z256,z0,z1,z2,z3,z4,z5]),(0,[z13,z19,z0,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z257,z4,z5]),(0,[z40,z1,z2,z120,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z258]),(0,[z0,z259,z24,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z260]),(1,[z0,z2,z3,z4,z5,z261]),(0,[z0,z2,z3,z105,z4,z262,z5])],[(0,[z38,z13,z0,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z263,z5])],[(0,[z20,z0,z1,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z264,z6]),(0,[z0,z1,z2,z3,z4,z5,z265])],[(0,[z18,z1,z106,z2,z3,z4,z5]),(0,[z0,z1,z266,z2,z3,z4,z5]),(0,[z267,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z268,z2,z3,z4,z5])],[(0,[z18,z1,z2,z3,z99,z4,z5])],[(0,[z269,z0,z1,z2,z3,z4,z5]),(0,[z270,z0,z1,z2,z3,z4,z5]),(0,[z93,z18,z0,z1,z2,z3,z5]),(0,[z0,z1,z271,z2,z3,z4,z5]),(0,[z0,z1,z272,z2,z3,z4,z5]),(0,[z1,z67,z2,z273,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z274])],[(0,[z0,z1,z275,z2,z3,z4,z5]),(0,[z18,z1,z276,z2,z3,z4,z5]),(0,[z0,z1,z277,z2,z3,z4,z5])],[(0,[z18,z1,z2,z3,z4,z5,z132]),(0,[z0,z1,z2,z278,z3,z4,z5])],[(0,[z30,z0,z1,z2,z279,z4,z5]),(0,[z13,z40,z0,z2,z3,z4,z5]),(0,[z1,z28,z2,z3,z41,z4,z5]),(0,[z0,z77,z1,z3,z4,z280,z5]),(0,[z0,z107,z1,z2,z99,z4,z5]),(0,[z0,z1,z152,z2,z3,z4,z5])],[],[(0,[z0,z1,z2,z281,z3,z4,z5]),(0,[z0,z1,z282,z2,z3,z4,z5]),(0,[z1,z2,z3,z41,z4,z95,z5]),(1,[z0,z1,z27,z28,z4,z5]),(0,[z0,z2,z3,z117,z283,z4,z5])],[(0,[z0,z2,z25,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z284,z4,z5])],[(1,[z20,z1,z2,z3,z4,z21]),(0,[z0,z1,z2,z3,z166,z4,z5])],[(0,[z53,z0,z1,z10,z3,z4,z5]),(0,[z0,z285,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z286,z3,z4,z5])],[],[(0,[z287,z0,z1,z2,z3,z4,z5]),(0,[z13,z0,z239,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z288]),(0,[z0,z1,z2,z3,z289,z4,z5])]],
   [[(0,[z1,z2,z3,z123,z41,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z290])],[(0,[z0,z1,z193,z2,z3,z4,z5])],[(0,[z0,z1,z291,z2,z3,z4,z5]),(0,[z0,z292,z1,z2,z3,z4,z5])],[(0,[z0,z193,z2,z25,z3,z4,z5]),(0,[z13,z0,z1,z2,z120,z4,z5]),(0,[z0,z77,z2,z3,z4,z5,z132])],[(1,[z1,z183,z2,z3,z4,z5])],[],[(0,[z1,z2,z3,z66,z41,z4,z5]),(0,[z0,z1,z293,z2,z3,z4,z5])],[(0,[z31,z1,z2,z3,z41,z4,z5])],[(0,[z0,z2,z120,z25,z3,z4,z5]),(0,[z1,z2,z3,z294,z41,z4,z5])],[(0,[z0,z2,z25,z3,z4,z5,z42]),(0,[z0,z1,z2,z3,z117,z4,z5])],[(0,[z0,z1,z295,z2,z3,z4,z5]),(1,[z0,z1,z2,z296,z4,z5]),(0,[z0,z297,z1,z2,z3,z4,z5])],[(0,[z30,z0,z16,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z4,z5,z172]),(1,[z0,z1,z39,z99,z4,z5])],[(0,[z0,z1,z2,z3,z298,z4,z5]),(0,[z299,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z263,z4,z5])],[(0,[z1,z2,z3,z117,z41,z4,z5]),(0,[z0,z300,z1,z2,z3,z4,z5]),(0,[z0,z59,z2,z3,z123,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z301])],[(0,[z0,z1,z2,z3,z17,z4,z5]),(0,[z302,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z10,z2,z3,z241,z5]),(1,[z303,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z304,z5]),(0,[z1,z2,z54,z120,z3,z4,z5]),(0,[z18,z1,z2,z3,z123,z4,z5]),(1,[z0,z1,z2,z4,z174,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z305]),(1,[z18,z1,z2,z3,z76,z5]),(0,[z0,z1,z179,z2,z3,z4,z5])],[(0,[z0,z59,z1,z2,z3,z43,z5]),(1,[z0,z1,z2,z119,z4,z5]),(0,[z0,z1,z2,z35,z105,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z306])],[(0,[z18,z31,z1,z2,z3,z4,z5]),(0,[z0,z307,z2,z25,z3,z4,z5])],[],[(0,[z308,z0,z1,z2,z3,z4,z5]),(1,[z13,z2,z3,z41,z4,z5]),(0,[z0,z91,z77,z2,z3,z4,z5]),(0,[z0,z1,z309,z2,z3,z4,z5]),(0,[z0,z1,z310,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z5,z170]),(0,[z18,z1,z2,z78,z3,z4,z5]),(0,[z18,z20,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z311]),(1,[z0,z2,z3,z283,z4,z5])],[(0,[z0,z1,z2,z3,z312,z4,z5]),(0,[z0,z1,z2,z3,z313,z4,z5])],[(1,[z270,z0,z1,z2,z3,z5]),(0,[z93,z18,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z261])],[],[(0,[z13,z0,z193,z2,z3,z4,z5]),(0,[z314,z13,z0,z2,z3,z4,z5])],[(0,[z0,z315,z1,z2,z3,z4,z5]),(1,[z13,z0,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z316]),(0,[z0,z1,z317,z2,z3,z4,z5]),(0,[z0,z1,z318,z2,z3,z4,z5])],[(0,[z16,z1,z193,z2,z3,z4,z5]),(0,[z31,z0,z1,z2,z3,z43,z5]),(0,[z0,z1,z2,z3,z161,z5,z6]),(0,[z0,z1,z2,z3,z319,z4,z5]),(1,[z0,z107,z2,z25,z4,z5]),(0,[z59,z320,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z321,z4,z5]),(0,[z1,z179,z2,z3,z41,z4,z5]),(0,[z0,z1,z322,z2,z3,z4,z5]),(0,[z323,z0,z1,z2,z3,z4,z5])],[(0,[z18,z1,z2,z3,z64,z4,z5]),(0,[z0,z324,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z325,z5]),(0,[z0,z1,z106,z39,z2,z4,z5]),(0,[z0,z1,z2,z99,z4,z5,z56]),(0,[z0,z50,z1,z2,z3,z4,z5]),(0,[z93,z0,z1,z2,z35,z4,z5])],[(1,[z13,z0,z106,z2,z4,z5]),(0,[z250,z1,z2,z3,z4,z92,z5]),(0,[z0,z1,z179,z49,z2,z3,z5])]],
   [[(0,[z0,z1,z2,z326,z3,z4,z5]),(0,[z0,z327,z1,z2,z3,z4,z5]),(0,[z0,z1,z328,z2,z3,z4,z5]),(0,[z1,z2,z3,z329,z41,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z330])],[(0,[z331,z0,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z117,z4,z5]),(0,[z0,z332,z1,z2,z3,z4,z5]),(0,[z0,z1,z27,z2,z117,z4,z5])],[(0,[z0,z2,z54,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z333,z4,z5])],[(0,[z33,z1,z2,z120,z3,z4,z5]),(0,[z213,z168,z0,z2,z3,z4,z5]),(1,[z0,z1,z334,z2,z4,z5]),(0,[z0,z1,z335,z2,z3,z4,z5]),(0,[z0,z1,z336,z2,z3,z4,z5])],[(0,[z0,z52,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z337,z4,z5]),(0,[z19,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z24,z2,z3,z4,z5])],[(0,[z29,z0,z193,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z41,z4,z5]),(0,[z0,z338,z1,z2,z3,z4,z5]),(0,[z339,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z340,z4,z5])],[(0,[z341,z0,z1,z2,z3,z4,z5]),(0,[z91,z1,z2,z3,z41,z4,z5]),(0,[z0,z1,z28,z3,z4,z280,z5]),(0,[z0,z2,z3,z4,z5,z342,z42])],[(0,[z0,z1,z2,z3,z4,z5,z343]),(0,[z13,z0,z179,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z4,z5,z258])],[(0,[z0,z1,z344,z2,z3,z4,z5]),(0,[z0,z1,z345,z2,z3,z4,z5])],[(0,[z19,z0,z1,z106,z2,z4,z5]),(0,[z0,z1,z2,z346,z3,z4,z5]),(0,[z13,z0,z137,z2,z3,z4,z5])],[(0,[z0,z10,z2,z25,z3,z4,z5]),(1,[z18,z1,z2,z3,z92,z5]),(0,[z0,z52,z2,z3,z105,z4,z5])],[(0,[z0,z1,z347,z2,z4,z5,z6])],[],[(0,[z20,z1,z2,z54,z3,z4,z5]),(0,[z348,z1,z2,z3,z41,z4,z5]),(0,[z156,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z349,z3,z4,z5]),(0,[z350,z0,z1,z2,z3,z4,z5])],[(0,[z33,z13,z0,z2,z3,z4,z5]),(0,[z0,z1,z351,z2,z3,z4,z5]),(0,[z0,z1,z106,z26,z2,z4,z5])]],
   [[(0,[z352,z0,z1,z2,z3,z4,z5]),(1,[z13,z0,z28,z2,z4,z5])],[(1,[z353,z0,z1,z3,z4,z5])],[(0,[z20,z1,z2,z3,z66,z4,z5]),(1,[z255,z1,z2,z3,z4,z5]),(0,[z0,z1,z49,z24,z2,z3,z5])],[(0,[z0,z1,z2,z3,z354,z4,z5]),(1,[z250,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z4,z5,z355])],[(0,[z1,z39,z2,z3,z41,z4,z5]),(0,[z0,z1,z2,z3,z356,z4,z5]),(0,[z0,z1,z2,z3,z4,z357,z5]),(1,[z222,z1,z2,z3,z4,z5]),(0,[z358,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z4,z234,z5])],[(0,[z13,z0,z1,z2,z66,z4,z5]),(0,[z93,z0,z1,z2,z99,z4,z5]),(0,[z359,z0,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z360,z172])],[(0,[z361,z0,z1,z2,z3,z4,z5]),(0,[z9,z0,z1,z10,z3,z4,z5]),(0,[z158,z18,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z4,z325,z5]),(0,[z0,z1,z2,z25,z3,z4,z5])],[(0,[z0,z1,z2,z3,z329,z4,z5]),(0,[z168,z0,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z362]),(0,[z0,z1,z2,z3,z363,z4,z5]),(0,[z0,z1,z364,z2,z3,z4,z5])],[(1,[z18,z1,z2,z35,z3,z5]),(0,[z0,z365,z1,z2,z3,z4,z5]),(0,[z0,z59,z2,z3,z4,z5,z132]),(0,[z0,z1,z2,z366,z3,z4,z5]),(0,[z0,z1,z367,z2,z3,z4,z5])],[(0,[z0,z1,z45,z2,z3,z4,z5]),(0,[z0,z91,z2,z3,z4,z92,z5]),(0,[z0,z1,z2,z368,z3,z4,z5])],[(0,[z0,z369,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z150,z4,z5])],[(0,[z19,z0,z1,z28,z2,z4,z5]),(0,[z18,z0,z1,z2,z3,z43,z5]),(0,[z12,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z370,z2,z3,z4,z5])],[(0,[z13,z0,z24,z2,z3,z4,z5]),(0,[z0,z1,z131,z2,z3,z4,z5])],[],[(0,[z0,z1,z2,z3,z4,z371,z5]),(0,[z0,z372,z2,z3,z4,z5,z42]),(0,[z0,z1,z2,z3,z43,z5,z65])]],
   [[(1,[z81,z1,z2,z3,z4,z5]),(0,[z73,z0,z1,z2,z4,z92,z5]),(0,[z0,z1,z2,z3,z4,z95,z5]),(0,[z0,z1,z2,z35,z3,z64,z5]),(0,[z0,z1,z2,z3,z263,z5,z172])],[(0,[z29,z1,z193,z2,z3,z4,z5]),(0,[z373,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z3,z4,z5]),(0,[z168,z0,z2,z3,z4,z95,z5]),(0,[z374,z0,z1,z2,z3,z4,z5])],[(1,[z18,z1,z2,z3,z64,z5]),(0,[z0,z98,z1,z2,z3,z4,z5])],[],[(0,[z0,z1,z2,z375,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z306,z56]),(1,[z0,z1,z367,z2,z4,z5])],[(0,[z13,z0,z332,z2,z3,z4,z5]),(0,[z0,z1,z2,z376,z3,z4,z5])],[(0,[z0,z1,z2,z377,z3,z4,z5]),(0,[z1,z378,z2,z3,z41,z4,z5]),(0,[z0,z1,z2,z3,z379,z4,z5])],[(0,[z0,z1,z2,z380,z3,z4,z5]),(0,[z0,z381,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z382])],[(0,[z53,z0,z2,z25,z3,z4,z5]),(0,[z0,z2,z25,z3,z90,z4,z5]),(0,[z0,z109,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z4,z174,z92,z5]),(0,[z0,z1,z2,z3,z4,z5,z383])],[(1,[z18,z2,z25,z3,z4,z5])],[],[(1,[z0,z1,z2,z3,z321,z5]),(0,[z0,z1,z2,z3,z4,z5,z384]),(0,[z0,z1,z2,z3,z385,z4,z5]),(0,[z0,z1,z2,z386,z3,z4,z5])],[(0,[z1,z27,z131,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z387,z4,z5]),(0,[z0,z1,z2,z3,z388,z4,z5]),(0,[z40,z20,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z25,z3,z4,z5]),(0,[z13,z0,z1,z2,z25,z4,z5]),(0,[z0,z1,z49,z2,z3,z4,z5]),(0,[z0,z84,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z389,z4,z5]),(1,[z1,z2,z3,z4,z5,z390])]],
   [[(0,[z1,z2,z3,z41,z4,z5,z391])],[],[(0,[z0,z1,z27,z2,z3,z115,z5]),(0,[z0,z1,z392,z2,z3,z4,z5]),(0,[z0,z1,z2,z117,z105,z4,z5])],[(1,[z0,z393,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z391]),(0,[z0,z59,z1,z2,z3,z4,z5]),(0,[z0,z1,z183,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z394,z4,z5]),(0,[z0,z395,z1,z2,z3,z4,z5])],[(0,[z38,z1,z2,z3,z41,z4,z5]),(0,[z213,z0,z2,z25,z3,z4,z5]),(1,[z213,z0,z2,z3,z4,z132]),(1,[z0,z396,z2,z3,z4,z5]),(0,[z397,z1,z49,z2,z3,z4,z5])],[],[(0,[z18,z1,z2,z3,z4,z5,z56]),(0,[z0,z1,z398,z2,z3,z4,z5]),(0,[z0,z399,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z400]),(1,[z0,z1,z26,z2,z117,z4])],[(0,[z1,z2,z3,z64,z41,z4,z5]),(0,[z401,z0,z1,z2,z3,z4,z5])],[(0,[z13,z0,z2,z3,z4,z95,z5]),(0,[z0,z1,z28,z39,z2,z4,z5])],[(0,[z0,z16,z2,z25,z3,z4,z5]),(0,[z0,z1,z402,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z403]),(0,[z13,z13,z0,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z3,z4,z5]),(0,[z0,z1,z27,z2,z3,z4,z5]),(0,[z0,z1,z48,z24,z3,z4,z5])],[(0,[z404,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z125]),(0,[z405,z0,z1,z2,z3,z4,z5]),(0,[z0,z137,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z406,z4,z5]),(0,[z0,z1,z407,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z408,z4,z5])],[(0,[z29,z0,z2,z25,z3,z4,z5]),(0,[z81,z0,z1,z2,z3,z4,z5])],[(0,[z18,z1,z2,z3,z105,z4,z5])],[(0,[z0,z1,z2,z3,z409,z4,z5]),(0,[z0,z1,z2,z120,z3,z4,z5]),(0,[z0,z1,z2,z3,z410,z4,z5]),(0,[z1,z24,z411,z2,z3,z4,z5]),(1,[z0,z1,z24,z3,z64,z5])],[(0,[z31,z0,z1,z2,z3,z4,z5]),(1,[z0,z59,z2,z3,z123,z5]),(0,[z0,z1,z27,z106,z2,z4,z5])],[(0,[z1,z193,z2,z3,z41,z4,z5]),(0,[z53,z40,z1,z2,z3,z4,z5]),(0,[z40,z1,z2,z3,z41,z4,z5]),(1,[z0,z2,z3,z412,z4,z5]),(0,[z1,z49,z202,z2,z3,z4,z5])]],
   [[(0,[z0,z107,z1,z2,z105,z4,z5]),(0,[z0,z1,z2,z3,z413,z4,z5]),(1,[z0,z414,z2,z3,z4,z5]),(0,[z38,z0,z1,z135,z3,z4,z5])],[(0,[z19,z1,z2,z54,z3,z4,z5]),(0,[z0,z77,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z415,z4,z5]),(0,[z0,z1,z416,z2,z3,z4,z5])],[(0,[z417,z0,z1,z2,z3,z4,z5]),(0,[z0,z59,z1,z49,z2,z3,z5])],[(0,[z18,z1,z418,z2,z3,z4,z5]),(0,[z0,z1,z419,z2,z3,z4,z5])],[(0,[z1,z2,z120,z3,z41,z4,z5]),(0,[z420,z0,z1,z2,z3,z4,z5]),(0,[z0,z137,z2,z3,z4,z95,z5]),(0,[z0,z1,z2,z3,z235,z5,z56])],[(0,[z29,z0,z2,z3,z4,z95,z5]),(0,[z19,z1,z2,z3,z66,z4,z5]),(0,[z0,z1,z2,z3,z4,z173,z5])],[(0,[z13,z0,z49,z2,z3,z4,z5]),(1,[z0,z83,z2,z3,z4,z5])],[(0,[z353,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z421]),(0,[z0,z1,z2,z3,z422,z4,z5])],[(1,[z0,z1,z45,z2,z4,z5])],[(0,[z19,z9,z1,z2,z3,z4,z5]),(0,[z229,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z28,z26,z2,z4,z5])],[(0,[z0,z2,z423,z25,z3,z4,z5])],[],[(0,[z0,z77,z1,z67,z3,z4,z5])],[(0,[z18,z29,z1,z2,z3,z4,z5]),(0,[z31,z0,z1,z49,z2,z3,z5]),(0,[z0,z67,z2,z3,z4,z92,z5]),(0,[z0,z1,z2,z3,z424,z4,z5]),(0,[z0,z1,z48,z2,z3,z64,z5])],[(0,[z0,z425,z1,z2,z3,z4,z5]),(0,[z0,z2,z25,z25,z3,z4,z5]),(0,[z38,z0,z396,z2,z3,z4,z5])],[(0,[z0,z1,z2,z426,z3,z4,z5]),(0,[z0,z1,z27,z28,z2,z4,z5])]],
   [[],[(0,[z29,z40,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z427,z5]),(0,[z13,z0,z27,z2,z3,z4,z5]),(0,[z0,z1,z428,z2,z3,z4,z5])],[(0,[z429,z0,z1,z2,z3,z4,z5]),(0,[z143,z18,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z430,z4,z5]),(0,[z0,z431,z1,z2,z3,z4,z5]),(0,[z0,z1,z432,z2,z3,z4,z5])],[(1,[z13,z0,z2,z99,z4,z5]),(0,[z213,z0,z137,z2,z3,z4,z5]),(1,[z1,z2,z3,z4,z5,z433]),(0,[z0,z1,z2,z3,z4,z5,z434])],[(0,[z168,z0,z1,z78,z3,z4,z5]),(0,[z168,z0,z59,z2,z3,z4,z5])],[(0,[z13,z0,z2,z120,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z435]),(0,[z0,z1,z248,z2,z3,z4,z5])],[(0,[z31,z0,z1,z2,z3,z41,z5]),(0,[z0,z91,z1,z2,z3,z123,z5]),(0,[z436,z1,z2,z3,z4,z5,z172]),(0,[z0,z1,z179,z2,z3,z4,z65])],[(0,[z18,z1,z2,z3,z4,z280,z5]),(0,[z0,z437,z1,z2,z3,z4,z5]),(0,[z38,z0,z438,z2,z3,z4,z5]),(0,[z0,z1,z439,z2,z3,z4,z5])],[(0,[z18,z16,z1,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z4,z95,z5]),(0,[z0,z1,z2,z35,z3,z5,z32])],[(0,[z18,z137,z1,z2,z3,z4,z5]),(0,[z33,z0,z1,z2,z3,z4,z21]),(0,[z440,z1,z28,z2,z3,z4,z5]),(0,[z38,z0,z1,z2,z3,z4,z172]),(0,[z0,z1,z2,z441,z3,z4,z5])],[(0,[z30,z0,z2,z3,z4,z95,z5]),(1,[z18,z1,z2,z3,z5,z32]),(0,[z1,z2,z3,z41,z4,z4,z5]),(1,[z0,z1,z2,z3,z442,z5])],[],[(1,[z53,z1,z54,z3,z4,z5]),(0,[z0,z1,z334,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z443,z5]),(1,[z1,z2,z3,z41,z4,z5]),(0,[z18,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z4,z5]),(0,[z20,z1,z2,z3,z4,z21,z5])],[(0,[z30,z0,z193,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z279,z4,z5]),(0,[z1,z2,z54,z3,z41,z4,z5]),(0,[z19,z0,z1,z2,z99,z4,z5]),(0,[z40,z0,z1,z2,z117,z4,z5]),(1,[z187,z0,z1,z3,z4,z5])],[(0,[z13,z31,z0,z2,z3,z4,z5]),(0,[z0,z1,z444,z2,z3,z4,z5]),(0,[z0,z2,z3,z445,z99,z4,z5]),(0,[z0,z1,z446,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z283,z4,z5])]],
   [[(0,[z447,z0,z1,z2,z3,z4,z5]),(0,[z0,z27,z2,z25,z3,z4,z5]),(0,[z1,z2,z3,z4,z448,z92,z5])],[(1,[z31,z1,z2,z3,z41,z5]),(0,[z33,z20,z1,z2,z3,z4,z5]),(0,[z0,z449,z2,z3,z64,z4,z5]),(0,[z450,z0,z1,z2,z3,z4,z5])],[(0,[z9,z0,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z451,z5]),(0,[z13,z20,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z355])],[],[(0,[z0,z1,z2,z3,z4,z452,z5]),(0,[z0,z2,z25,z3,z117,z4,z5]),(0,[z0,z1,z2,z453,z3,z4,z5])],[(0,[z168,z13,z0,z2,z3,z4,z5]),(0,[z93,z13,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z333,z5,z132]),(1,[z0,z1,z135,z3,z4,z280]),(0,[z0,z1,z106,z2,z3,z117,z4]),(1,[z0,z2,z3,z454,z4,z5])],[(0,[z455,z0,z1,z2,z3,z4,z5])],[(0,[z1,z10,z2,z3,z41,z4,z5]),(1,[z0,z1,z188,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z456]),(0,[z0,z1,z457,z2,z3,z4,z5])],[(0,[z40,z0,z1,z28,z2,z4,z5]),(0,[z0,z1,z458,z2,z3,z4,z5]),(0,[z93,z0,z1,z2,z3,z64,z5])],[(1,[z0,z1,z2,z3,z115,z5])],[(0,[z0,z1,z2,z3,z4,z5,z459]),(0,[z13,z0,z59,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z460,z5])],[(0,[z18,z0,z1,z49,z2,z3,z5]),(0,[z13,z461,z0,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z94,z4,z5]),(0,[z0,z1,z462,z2,z3,z4,z5]),(1,[z1,z2,z3,z4,z5,z360]),(0,[z0,z463,z1,z2,z3,z4,z5]),(1,[z358,z1,z2,z3,z4,z5])],[(1,[z186,z2,z3,z41,z4,z5]),(0,[z0,z1,z464,z2,z3,z4,z5]),(0,[z0,z2,z3,z64,z412,z4,z5])],[(0,[z0,z1,z10,z2,z3,z5,z170]),(0,[z0,z107,z1,z2,z120,z4,z5]),(0,[z20,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z117,z4,z5,z56])]],
   [[(0,[z465,z13,z0,z2,z3,z4,z5]),(0,[z314,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z28,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z466])],[(0,[z308,z18,z1,z2,z3,z4,z5]),(0,[z33,z1,z2,z3,z41,z4,z5]),(0,[z0,z1,z67,z2,z3,z5,z79])],[(0,[z0,z1,z467,z2,z3,z4,z5]),(0,[z168,z0,z1,z3,z4,z280,z5]),(0,[z1,z2,z3,z4,z5,z355,z65]),(0,[z0,z1,z2,z468,z3,z4,z5])],[(0,[z0,z1,z469,z2,z3,z4,z5]),(0,[z18,z1,z135,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z470,z4,z5])],[(0,[z18,z0,z1,z2,z3,z41,z5]),(0,[z0,z1,z2,z3,z471,z4,z5])],[(0,[z0,z2,z3,z4,z92,z5,z132]),(0,[z0,z472,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z206,z65])],[(0,[z0,z1,z473,z2,z3,z4,z5]),(0,[z53,z13,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z474,z4,z5]),(0,[z0,z137,z1,z2,z3,z4,z95])],[(0,[z29,z0,z59,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z475]),(1,[z0,z2,z3,z4,z5,z55])],[(0,[z0,z1,z106,z2,z3,z4,z5])],[(0,[z1,z2,z3,z41,z4,z5,z132]),(0,[z0,z1,z2,z476,z3,z4,z5]),(0,[z0,z1,z2,z3,z99,z4,z5])],[],[(0,[z0,z1,z276,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z65,z32]),(1,[z0,z1,z2,z3,z235,z5]),(0,[z0,z84,z2,z3,z4,z5,z65])],[(0,[z0,z477,z1,z2,z3,z4,z5]),(0,[z228,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z132]),(0,[z478,z0,z1,z2,z3,z4,z5]),(0,[z358,z1,z2,z3,z4,z5,z65])],[(0,[z0,z1,z2,z3,z4,z5,z390])],[(0,[z331,z18,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z479])]],
   [[(0,[z18,z30,z1,z2,z3,z4,z5]),(0,[z0,z1,z480,z2,z3,z4,z5]),(0,[z13,z0,z1,z2,z90,z4,z5]),(0,[z0,z1,z39,z3,z99,z4,z5]),(1,[z0,z438,z2,z3,z4,z5]),(1,[z481,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z482,z4,z5]),(0,[z0,z1,z2,z3,z483,z4,z5])],[(0,[z213,z13,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z484,z5])],[(0,[z18,z1,z2,z3,z4,z5,z65]),(0,[z1,z2,z3,z41,z4,z5,z485]),(0,[z0,z1,z2,z3,z486,z4,z5]),(0,[z0,z253,z2,z25,z3,z4,z5]),(1,[z0,z1,z61,z2,z4,z5]),(0,[z0,z1,z487,z2,z3,z4,z5])],[(0,[z353,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z67,z2,z3,z166,z5]),(0,[z0,z1,z2,z35,z3,z5,z42]),(0,[z303,z1,z106,z2,z3,z4,z5]),(1,[z0,z1,z179,z49,z2,z3])],[(0,[z168,z1,z2,z3,z41,z4,z5]),(0,[z0,z1,z48,z2,z3,z5,z32]),(0,[z436,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z485])],[(0,[z1,z2,z3,z43,z41,z4,z5]),(1,[z488,z0,z2,z3,z4,z5]),(0,[z38,z0,z1,z2,z3,z4,z280])],[(0,[z0,z1,z2,z489,z3,z4,z5]),(0,[z18,z1,z10,z2,z3,z4,z5]),(0,[z13,z0,z28,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z442,z4,z5])],[],[(0,[z18,z1,z2,z35,z3,z4,z5]),(0,[z0,z1,z2,z3,z490,z4,z5])],[(1,[z0,z2,z491,z3,z4,z5]),(0,[z38,z0,z1,z2,z3,z4,z5]),(0,[z492,z0,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z41,z4,z5,z493]),(0,[z0,z494,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z495,z5])],[(1,[z0,z1,z223,z2,z3,z5])],[(0,[z1,z2,z3,z41,z4,z5,z172]),(0,[z187,z0,z1,z2,z3,z4,z5])],[(1,[z0,z1,z106,z2,z4,z56])]],
   [[(0,[z496,z0,z1,z2,z3,z4,z5]),(0,[z19,z1,z2,z3,z4,z21,z5]),(0,[z18,z1,z2,z3,z4,z92,z5]),(0,[z13,z0,z2,z3,z4,z5,z475])],[(0,[z0,z497,z1,z2,z3,z4,z5]),(0,[z40,z16,z1,z2,z3,z4,z5]),(0,[z0,z498,z1,z2,z3,z4,z5]),(0,[z13,z0,z106,z2,z3,z4,z5]),(0,[z0,z83,z27,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z172])],[(0,[z0,z1,z2,z3,z499,z4,z5]),(0,[z1,z2,z3,z500,z41,z4,z5]),(0,[z0,z1,z501,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z99,z4,z5]),(0,[z0,z1,z27,z2,z99,z4,z5]),(1,[z0,z1,z48,z3,z5,z32]),(0,[z1,z2,z3,z4,z5,z502,z32]),(0,[z0,z1,z106,z2,z3,z4,z56])],[(0,[z30,z0,z2,z25,z3,z4,z5]),(0,[z31,z0,z1,z2,z3,z123,z5]),(0,[z1,z2,z3,z4,z5,z433,z132]),(0,[z0,z1,z503,z2,z3,z4,z5])],[(0,[z504,z13,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z505,z5]),(0,[z0,z1,z2,z506,z3,z4,z5]),(0,[z144,z0,z1,z2,z3,z4,z5])],[(1,[z2,z25,z3,z41,z4,z5]),(0,[z13,z0,z2,z3,z4,z5,z132]),(0,[z0,z1,z2,z3,z123,z4,z5]),(1,[z0,z1,z2,z3,z43,z65])],[(0,[z40,z0,z1,z2,z3,z4,z5])],[(0,[z0,z91,z1,z2,z3,z92,z5]),(0,[z0,z1,z2,z3,z507,z4,z5])],[(0,[z0,z1,z2,z508,z3,z4,z5]),(1,[z1,z411,z2,z3,z4,z5]),(0,[z0,z449,z1,z2,z3,z4,z5]),(1,[z1,z509,z2,z3,z4,z5])],[(0,[z18,z1,z2,z54,z3,z4,z5]),(0,[z0,z2,z78,z25,z3,z4,z5])],[(0,[z1,z2,z3,z66,z4,z5,z6]),(0,[z0,z1,z2,z3,z4,z5,z510]),(0,[z511,z0,z1,z2,z3,z4,z5])],[(0,[z40,z0,z1,z106,z2,z4,z5]),(0,[z0,z1,z2,z78,z3,z4,z5])],[(0,[z13,z1,z2,z3,z41,z4,z5]),(0,[z168,z0,z2,z78,z3,z4,z5]),(0,[z0,z2,z25,z3,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z512,z5]),(0,[z18,z1,z2,z3,z66,z4,z5])],[(0,[z513,z0,z1,z2,z3,z4,z5])],[(1,[z0,z449,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z55])]],
   [[(0,[z1,z2,z35,z3,z199,z4,z5])],[(0,[z18,z9,z1,z2,z3,z4,z5]),(0,[z0,z107,z1,z2,z66,z4,z5]),(0,[z514,z0,z1,z2,z3,z4,z5]),(0,[z93,z0,z1,z2,z3,z5,z32]),(1,[z0,z185,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z433]),(0,[z0,z1,z515,z2,z3,z4,z5])],[(0,[z0,z1,z2,z516,z3,z4,z5])],[(0,[z0,z1,z517,z2,z3,z4,z5]),(0,[z9,z1,z2,z120,z3,z4,z5]),(0,[z270,z0,z1,z2,z3,z66,z5]),(0,[z0,z2,z3,z123,z4,z92,z5]),(0,[z0,z1,z2,z3,z64,z4,z5])],[(0,[z18,z1,z2,z3,z4,z21,z5])],[(0,[z0,z106,z2,z25,z3,z4,z5]),(0,[z0,z259,z1,z2,z3,z4,z5])],[(0,[z0,z1,z518,z2,z3,z4,z5]),(0,[z14,z13,z0,z2,z3,z4,z5]),(0,[z519,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z206])],[(0,[z0,z520,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z41,z41,z4,z5]),(0,[z0,z1,z2,z3,z521,z4,z5]),(1,[z1,z2,z273,z3,z4,z5]),(0,[z13,z0,z2,z3,z4,z5,z172]),(0,[z0,z1,z2,z3,z412,z4,z5])],[(0,[z1,z2,z25,z3,z41,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z209]),(0,[z0,z1,z414,z2,z3,z4,z5])],[(0,[z0,z1,z522,z2,z3,z4,z5]),(0,[z523,z0,z1,z2,z3,z4,z5]),(0,[z524,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z41,z4,z5]),(0,[z0,z1,z525,z2,z3,z4,z5]),(0,[z0,z1,z307,z2,z3,z4,z5]),(1,[z1,z2,z3,z4,z5,z502])],[(0,[z0,z1,z526,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z43,z4,z5]),(1,[z0,z1,z2,z150,z4,z5]),(0,[z13,z0,z2,z3,z123,z4,z5]),(1,[z320,z1,z2,z3,z4,z5]),(0,[z527,z0,z1,z2,z3,z4,z5])],[(0,[z528,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z529,z3,z4,z5]),(0,[z0,z91,z1,z2,z3,z64,z5]),(0,[z1,z2,z3,z4,z5,z390,z56]),(0,[z0,z530,z1,z2,z3,z4,z5])],[(0,[z0,z531,z1,z2,z3,z4,z5]),(0,[z0,z396,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z532])]],
   [[(1,[z0,z2,z3,z4,z533,z5]),(1,[z168,z0,z78,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z534,z5]),(0,[z0,z1,z2,z3,z4,z5,z535]),(0,[z0,z1,z135,z3,z4,z280,z5])],[(1,[z40,z1,z2,z120,z4,z5]),(0,[z18,z0,z1,z2,z3,z123,z5]),(1,[z0,z77,z67,z3,z4,z5]),(0,[z0,z1,z536,z2,z3,z4,z5])],[(0,[z18,z1,z67,z2,z3,z4,z5]),(0,[z13,z0,z2,z78,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z537,z5])],[(0,[z0,z1,z2,z3,z4,z538,z5]),(0,[z93,z0,z2,z25,z3,z4,z5]),(0,[z0,z1,z539,z2,z3,z4,z5]),(0,[z213,z0,z1,z2,z3,z4,z95]),(0,[z0,z1,z2,z3,z4,z5,z540]),(0,[z0,z541,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z542,z4,z5]),(0,[z0,z48,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z543,z5])],[(0,[z0,z1,z208,z2,z3,z4,z5]),(0,[z88,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z544,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z4,z5,z545]),(0,[z18,z1,z48,z2,z3,z4,z5]),(0,[z1,z2,z3,z41,z4,z280,z5])],[(0,[z18,z1,z2,z3,z4,z76,z5]),(0,[z0,z1,z2,z486,z4,z5,z6]),(0,[z0,z1,z334,z2,z4,z5,z132]),(1,[z0,z1,z248,z3,z4,z5])],[(0,[z33,z29,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z175,z4,z5]),(0,[z546,z1,z2,z3,z41,z4,z5]),(0,[z0,z137,z1,z2,z3,z4,z132])],[(0,[z13,z29,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z547,z5]),(0,[z18,z1,z2,z3,z4,z5,z6]),(0,[z0,z107,z1,z2,z25,z4,z5]),(0,[z0,z107,z2,z25,z3,z4,z5])],[(0,[z0,z1,z2,z3,z548,z4,z5]),(1,[z13,z0,z2,z105,z4,z5]),(0,[z13,z0,z1,z2,z117,z4,z5]),(0,[z0,z1,z549,z2,z3,z4,z5])],[(0,[z1,z27,z2,z3,z41,z4,z5]),(0,[z488,z0,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z64,z4,z5])],[(0,[z18,z1,z26,z2,z3,z4,z5]),(0,[z0,z186,z2,z3,z41,z4,z5])],[(0,[z0,z1,z378,z2,z3,z4,z5])],[(0,[z1,z501,z2,z3,z41,z4,z5]),(0,[z0,z1,z550,z2,z3,z4,z5]),(0,[z0,z1,z551,z2,z3,z4,z5]),(0,[z0,z137,z2,z78,z3,z4,z5]),(0,[z0,z77,z67,z2,z3,z4,z5]),(1,[z1,z2,z3,z4,z448,z5])]],
   [[],[(0,[z40,z1,z10,z2,z3,z4,z5]),(0,[z0,z159,z2,z3,z117,z4,z5])],[(0,[z0,z1,z2,z3,z552,z4,z5])],[(0,[z0,z1,z2,z3,z553,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z5]),(0,[z0,z1,z2,z3,z554,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z555]),(0,[z0,z1,z556,z2,z3,z4,z5])],[(0,[z33,z16,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z41,z4,z5]),(0,[z0,z1,z223,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z4,z557,z5]),(0,[z141,z59,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z558,z3,z4,z5]),(0,[z0,z1,z2,z559,z3,z4,z5])],[(0,[z18,z1,z39,z2,z3,z4,z5]),(0,[z560,z0,z1,z2,z3,z4,z5]),(0,[z561,z13,z0,z2,z3,z4,z5])],[(0,[z16,z1,z2,z3,z41,z4,z5]),(0,[z562,z0,z1,z2,z3,z4,z5])],[(0,[z53,z0,z1,z3,z4,z280,z5]),(0,[z0,z1,z2,z3,z563,z4,z5]),(0,[z18,z1,z2,z3,z4,z5,z42]),(0,[z0,z1,z2,z3,z4,z5,z564]),(0,[z0,z2,z25,z3,z424,z4,z5])],[(0,[z33,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z543,z5])],[(0,[z0,z1,z2,z3,z565,z4,z5])],[(0,[z0,z59,z1,z2,z3,z123,z5]),(0,[z0,z1,z49,z2,z3,z43,z4])],[(0,[z0,z1,z2,z3,z321,z66,z5]),(0,[z255,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z347,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z542,z4,z5]),(0,[z93,z0,z1,z2,z3,z5,z42]),(1,[z0,z372,z2,z3,z4,z5]),(1,[z0,z2,z3,z4,z5,z342])],[(0,[z0,z393,z1,z2,z3,z4,z5]),(0,[z137,z1,z2,z3,z41,z4,z5]),(0,[z0,z566,z1,z2,z3,z4,z5])],[(0,[z567,z0,z1,z2,z3,z4,z5]),(0,[z568,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z454,z4,z5])]],
   [[(0,[z30,z0,z59,z2,z3,z4,z5])],[(0,[z0,z26,z2,z25,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z493]),(1,[z0,z1,z2,z4,z484,z5])],[(1,[z0,z1,z2,z486,z4,z5]),(0,[z0,z1,z2,z569,z3,z4,z5]),(0,[z158,z0,z2,z25,z3,z4,z5])],[(0,[z570,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z571,z3,z4,z5]),(0,[z107,z1,z2,z3,z41,z4,z5])],[(1,[z0,z1,z2,z3,z17,z5])],[(0,[z0,z1,z2,z572,z3,z4,z5]),(1,[z573,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z574,z3,z4,z5]),(0,[z0,z1,z575,z2,z3,z4,z5]),(1,[z1,z2,z3,z4,z5,z576])],[(0,[z118,z0,z1,z2,z3,z4,z5]),(0,[z577,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z578,z3,z4,z5]),(0,[z18,z107,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z41,z4,z5,z56]),(0,[z0,z1,z2,z579,z3,z4,z5])],[(0,[z53,z1,z2,z3,z41,z4,z5]),(0,[z0,z1,z2,z3,z4,z580,z5]),(0,[z38,z0,z1,z2,z3,z581,z5])],[(0,[z0,z1,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z582,z5]),(0,[z583,z0,z1,z2,z3,z4,z5]),(0,[z33,z53,z1,z2,z3,z4,z5]),(1,[z19,z1,z2,z66,z4,z5]),(0,[z1,z2,z120,z3,z66,z4,z5]),(0,[z18,z18,z1,z2,z3,z4,z5])],[(0,[z168,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z584]),(0,[z13,z0,z2,z3,z4,z557,z5]),(0,[z0,z1,z2,z3,z4,z5,z585]),(0,[z0,z1,z2,z3,z4,z5,z56])],[(0,[z1,z2,z3,z409,z41,z4,z5])],[(0,[z158,z13,z0,z2,z3,z4,z5]),(0,[z213,z0,z2,z3,z4,z5,z132]),(0,[z0,z1,z2,z586,z3,z4,z5]),(0,[z0,z1,z179,z49,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z587,z5]),(0,[z0,z1,z588,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z4,z5,z32]),(0,[z1,z2,z3,z41,z105,z4,z5]),(0,[z0,z1,z2,z3,z4,z589,z5]),(0,[z13,z0,z91,z2,z3,z4,z5])]],
   [[(0,[z0,z49,z2,z25,z3,z4,z5]),(0,[z0,z1,z179,z2,z3,z64,z5])],[(0,[z0,z1,z2,z423,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z590,z5]),(0,[z0,z1,z2,z3,z4,z5,z591]),(0,[z0,z1,z2,z3,z4,z592,z5])],[(0,[z373,z18,z1,z2,z3,z4,z5]),(0,[z0,z593,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z594,z4,z5]),(0,[z0,z1,z2,z3,z105,z4,z5])],[(0,[z1,z2,z120,z3,z4,z21,z5]),(0,[z38,z0,z1,z2,z3,z543,z5])],[(0,[z18,z1,z2,z128,z3,z4,z5]),(0,[z0,z2,z3,z43,z454,z4,z5])],[(0,[z0,z1,z595,z2,z3,z4,z5]),(0,[z213,z1,z2,z3,z41,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z596])],[(0,[z0,z91,z1,z2,z3,z5,z32])],[(0,[z0,z1,z411,z2,z3,z4,z5]),(1,[z0,z1,z2,z507,z4,z5]),(0,[z0,z1,z509,z2,z3,z4,z5])],[(0,[z597,z0,z1,z2,z3,z4,z5]),(1,[z598,z0,z2,z3,z4,z5]),(0,[z0,z1,z135,z2,z3,z4,z172]),(1,[z0,z2,z3,z4,z262,z5])],[(0,[z0,z1,z418,z2,z3,z4,z5])],[(0,[z0,z10,z2,z491,z3,z4,z5]),(1,[z13,z0,z2,z120,z4,z5]),(0,[z0,z1,z438,z2,z3,z4,z5])],[(0,[z77,z1,z2,z3,z41,z4,z5]),(0,[z203,z0,z2,z25,z3,z4,z5]),(1,[z0,z2,z3,z445,z4,z5]),(0,[z0,z1,z2,z171,z3,z4,z5])],[(0,[z29,z1,z2,z3,z41,z4,z5]),(0,[z0,z1,z2,z175,z3,z4,z5]),(0,[z599,z0,z1,z2,z3,z4,z5]),(0,[z93,z31,z0,z1,z2,z3,z5]),(0,[z0,z186,z1,z2,z3,z4,z5]),(0,[z440,z0,z1,z2,z3,z4,z5])],[(0,[z13,z30,z0,z2,z3,z4,z5]),(0,[z38,z53,z0,z1,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z600]),(0,[z0,z1,z601,z2,z3,z4,z5]),(0,[z0,z1,z2,z35,z3,z43,z5])],[(0,[z40,z0,z1,z2,z99,z4,z5])]],
   [[(1,[z18,z1,z2,z3,z43,z5]),(0,[z0,z1,z3,z4,z5,z209,z132]),(0,[z38,z573,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z279,z4,z5]),(0,[z0,z602,z1,z2,z3,z4,z5]),(0,[z0,z1,z603,z2,z3,z4,z5]),(0,[z13,z0,z2,z579,z3,z4,z5]),(0,[z0,z1,z61,z24,z2,z4,z5]),(1,[z0,z1,z2,z171,z4,z5])],[(0,[z0,z604,z1,z2,z3,z4,z5]),(0,[z0,z1,z605,z2,z3,z4,z5]),(1,[z13,z0,z2,z25,z4,z5])],[(0,[z40,z1,z2,z3,z4,z5,z6]),(0,[z13,z0,z1,z2,z3,z4,z5])],[(0,[z33,z1,z10,z2,z3,z4,z5]),(0,[z0,z59,z67,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z4,z5,z56]),(0,[z0,z27,z414,z2,z3,z4,z5]),(0,[z0,z1,z48,z3,z4,z280,z5]),(0,[z0,z1,z2,z3,z4,z5,z342])],[(0,[z0,z1,z2,z491,z3,z4,z5]),(0,[z19,z0,z1,z2,z120,z4,z5]),(0,[z1,z2,z78,z3,z41,z4,z5]),(0,[z0,z2,z25,z3,z99,z4,z5]),(0,[z0,z1,z24,z2,z3,z64,z5]),(0,[z598,z0,z2,z3,z4,z5,z172])],[(0,[z0,z1,z2,z3,z4,z155,z5]),(0,[z213,z0,z2,z3,z123,z4,z5]),(0,[z213,z0,z1,z2,z3,z4,z132]),(0,[z222,z1,z27,z2,z3,z4,z5])],[(0,[z18,z1,z2,z169,z3,z4,z5])],[(0,[z0,z1,z2,z273,z3,z4,z5]),(0,[z13,z0,z1,z106,z2,z4,z5]),(0,[z0,z1,z606,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z4,z5,z132]),(0,[z0,z1,z2,z3,z4,z5,z607]),(0,[z0,z1,z2,z3,z483,z5,z172]),(0,[z0,z1,z2,z3,z4,z608,z5])],[(0,[z0,z1,z2,z3,z161,z4,z5]),(0,[z0,z91,z2,z25,z3,z4,z5])],[(0,[z86,z0,z1,z2,z3,z4,z5]),(0,[z1,z10,z2,z54,z3,z4,z5]),(0,[z0,z1,z609,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z105,z4,z5]),(0,[z0,z1,z2,z3,z610,z4,z5]),(1,[z93,z0,z1,z2,z5,z42]),(0,[z0,z1,z2,z3,z611,z4,z5]),(0,[z0,z1,z49,z2,z3,z5,z65])],[(0,[z89,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z612,z2,z3,z4,z5])],[(0,[z0,z320,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z96,z3,z4,z5]),(0,[z598,z0,z1,z2,z3,z4,z5])],[(0,[z613,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z280,z5])],[(0,[z0,z16,z1,z2,z3,z4,z5]),(0,[z1,z10,z2,z3,z66,z4,z5])],[(0,[z0,z137,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z614,z5]),(0,[z0,z1,z2,z3,z4,z5,z360]),(0,[z481,z0,z1,z2,z3,z4,z5])]],
   [[(1,[z0,z1,z2,z94,z4,z5])],[(0,[z30,z1,z2,z3,z41,z4,z5]),(0,[z9,z0,z1,z3,z4,z280,z5]),(1,[z1,z2,z3,z100,z4,z5]),(0,[z38,z0,z1,z2,z507,z4,z5])],[(0,[z9,z20,z1,z2,z3,z4,z5]),(1,[z2,z3,z41,z4,z533,z5]),(0,[z1,z106,z2,z3,z41,z4,z5]),(0,[z93,z13,z0,z2,z3,z4,z5])],[(0,[z0,z0,z1,z2,z3,z4,z5]),(0,[z29,z0,z2,z78,z3,z4,z5]),(0,[z213,z29,z0,z2,z3,z4,z5]),(1,[z0,z2,z3,z4,z5,z264]),(0,[z0,z91,z2,z3,z4,z95,z5]),(0,[z0,z1,z39,z3,z4,z280,z5]),(1,[z0,z1,z2,z3,z581,z5]),(0,[z0,z1,z615,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z616,z4,z5]),(0,[z0,z1,z351,z67,z2,z4,z5]),(0,[z617,z0,z1,z2,z3,z4,z5])],[(0,[z0,z348,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z618]),(0,[z0,z1,z619,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z490,z4,z5]),(0,[z0,z1,z620,z2,z3,z4,z5])],[(0,[z621,z0,z1,z2,z3,z4,z5]),(0,[z1,z10,z2,z3,z4,z21,z5])],[(0,[z622,z0,z1,z2,z3,z4,z5]),(0,[z623,z0,z1,z2,z3,z4,z5]),(0,[z624,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z442,z5,z56])],[(0,[z18,z1,z2,z3,z90,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z625])],[(0,[z38,z18,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z626]),(0,[z13,z0,z1,z28,z2,z4,z5]),(0,[z93,z0,z1,z2,z4,z5,z42]),(0,[z397,z0,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z155,z5]),(0,[z53,z0,z1,z54,z3,z4,z5]),(0,[z0,z627,z1,z2,z3,z4,z5])],[(0,[z73,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z628,z4,z5]),(0,[z0,z107,z1,z2,z90,z4,z5]),(0,[z0,z2,z25,z3,z4,z5,z172]),(0,[z0,z59,z1,z2,z3,z92,z5])],[(0,[z20,z0,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z629,z5])],[(0,[z13,z9,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z448,z5]),(0,[z303,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z630,z2,z3,z4,z5]),(0,[z450,z1,z2,z3,z4,z5,z42])]],
   [[(0,[z546,z0,z1,z2,z3,z4,z5]),(0,[z0,z631,z1,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z123,z4,z5])],[(0,[z632,z0,z1,z2,z3,z4,z5]),(0,[z1,z48,z2,z3,z41,z4,z5]),(0,[z1,z2,z3,z4,z21,z5,z6]),(0,[z0,z1,z3,z64,z4,z280,z5]),(0,[z0,z1,z633,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z634]),(0,[z1,z2,z54,z3,z4,z5,z6]),(0,[z168,z0,z77,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z635,z5])],[(0,[z9,z1,z2,z3,z41,z4,z5]),(0,[z19,z40,z1,z2,z3,z4,z5])],[(1,[z0,z1,z347,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z636,z5])],[(0,[z13,z0,z2,z3,z4,z280,z5]),(0,[z0,z2,z249,z25,z3,z4,z5])],[(0,[z144,z1,z2,z3,z4,z5,z32])],[(0,[z0,z1,z2,z3,z500,z4,z5]),(0,[z31,z0,z1,z2,z3,z92,z5]),(0,[z1,z2,z3,z41,z4,z533,z5]),(0,[z0,z1,z27,z39,z3,z4,z5]),(0,[z0,z1,z27,z2,z3,z147,z5])],[(0,[z637,z0,z1,z2,z3,z4,z5]),(0,[z30,z0,z2,z78,z3,z4,z5]),(0,[z18,z91,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z41,z4,z76,z5]),(0,[z0,z1,z2,z3,z4,z5,z638]),(0,[z0,z2,z78,z3,z123,z4,z5]),(1,[z81,z2,z25,z3,z4,z5]),(0,[z0,z1,z179,z2,z3,z5,z32])],[(0,[z639,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z640,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z533,z5]),(0,[z0,z1,z135,z2,z3,z4,z5]),(0,[z641,z1,z2,z3,z4,z5,z56])],[(0,[z18,z0,z1,z2,z3,z76,z5]),(0,[z461,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z48,z2,z3,z43,z5])],[(1,[z13,z0,z2,z66,z4,z5]),(0,[z1,z525,z2,z3,z41,z4,z5]),(0,[z642,z0,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z199,z4,z5])],[(0,[z0,z24,z34,z2,z3,z4,z5]),(1,[z1,z202,z2,z3,z4,z5])],[(0,[z88,z0,z2,z3,z66,z4,z5]),(0,[z0,z1,z643,z2,z3,z4,z5])],[(0,[z38,z9,z0,z1,z3,z4,z5]),(1,[z0,z1,z351,z2,z4,z5]),(0,[z0,z2,z25,z3,z64,z4,z5])]],
   [[(0,[z0,z1,z367,z2,z4,z5,z65])],[(0,[z0,z393,z10,z2,z3,z4,z5]),(1,[z440,z1,z2,z3,z4,z5])],[(0,[z93,z1,z2,z3,z41,z4,z5]),(0,[z0,z1,z2,z644,z3,z4,z5]),(1,[z101,z0,z2,z3,z4,z5])],[(0,[z0,z59,z1,z2,z3,z64,z5]),(0,[z0,z1,z2,z3,z645,z4,z5]),(1,[z450,z1,z2,z3,z4,z5])],[],[],[(0,[z184,z0,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z41,z4,z5,z65]),(0,[z33,z1,z2,z3,z4,z5,z6]),(0,[z573,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z576]),(1,[z0,z2,z3,z4,z5,z142])],[(1,[z30,z16,z2,z3,z4,z5]),(0,[z19,z0,z1,z2,z66,z4,z5]),(0,[z0,z1,z2,z3,z4,z646,z5]),(0,[z0,z2,z25,z3,z41,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z182])],[(0,[z0,z1,z647,z2,z3,z4,z5]),(0,[z0,z1,z2,z648,z3,z4,z5]),(0,[z213,z0,z91,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z649,z4,z5])],[(0,[z13,z0,z77,z2,z3,z4,z5]),(1,[z93,z13,z0,z2,z4,z5]),(0,[z0,z1,z650,z2,z3,z4,z5]),(0,[z0,z1,z651,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z652]),(0,[z0,z1,z2,z3,z4,z5,z65])],[(0,[z0,z1,z2,z3,z4,z5,z264]),(0,[z168,z0,z1,z67,z3,z4,z5]),(0,[z465,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z653,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z333,z5]),(0,[z0,z1,z26,z2,z117,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z654]),(0,[z0,z1,z2,z3,z4,z5,z655]),(0,[z93,z0,z107,z1,z2,z4,z5]),(0,[z0,z1,z2,z656,z3,z4,z5]),(0,[z481,z1,z2,z35,z3,z4,z5]),(0,[z0,z185,z1,z2,z3,z4,z5])],[(0,[z657,z0,z1,z2,z3,z4,z5]),(0,[z1,z26,z2,z3,z41,z4,z5]),(0,[z0,z67,z2,z25,z3,z4,z5]),(0,[z0,z1,z24,z2,z3,z5,z32])],[(0,[z0,z1,z10,z2,z3,z4,z5]),(0,[z31,z0,z1,z2,z3,z64,z5]),(0,[z118,z1,z67,z2,z3,z4,z5]),(0,[z0,z1,z658,z2,z3,z4,z5])],[(1,[z0,z2,z3,z160,z4,z5])]],
   [[(0,[z0,z1,z659,z2,z3,z4,z5]),(0,[z0,z1,z2,z35,z3,z4,z5])],[(0,[z53,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z241,z5]),(0,[z0,z1,z2,z3,z4,z660,z5]),(0,[z0,z1,z661,z2,z3,z4,z5]),(0,[z0,z135,z2,z25,z3,z4,z5]),(0,[z0,z1,z28,z2,z105,z4,z5])],[(0,[z662,z0,z1,z2,z3,z4,z5]),(1,[z18,z1,z2,z3,z4,z5]),(1,[z13,z18,z2,z3,z4,z5]),(0,[z13,z0,z135,z2,z3,z4,z5])],[(0,[z1,z2,z3,z41,z4,z92,z5])],[(0,[z0,z1,z39,z2,z117,z4,z5]),(0,[z153,z0,z2,z3,z99,z4,z5]),(0,[z0,z1,z106,z2,z4,z5,z56])],[(0,[z0,z2,z25,z3,z4,z280,z5])],[(0,[z29,z0,z77,z2,z3,z4,z5]),(0,[z213,z30,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z663,z4,z5]),(0,[z18,z0,z1,z2,z3,z92,z5]),(0,[z0,z1,z2,z3,z4,z5,z664]),(0,[z0,z91,z59,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z92,z5]),(1,[z397,z1,z2,z3,z4,z5])],[(0,[z168,z0,z2,z3,z4,z92,z5]),(0,[z0,z67,z2,z3,z4,z95,z5]),(0,[z93,z0,z1,z2,z3,z43,z5]),(0,[z0,z1,z665,z2,z3,z4,z5])],[(0,[z0,z1,z666,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z261,z172])],[(0,[z0,z1,z2,z3,z667,z4,z5]),(0,[z0,z2,z3,z160,z66,z4,z5]),(0,[z0,z77,z2,z25,z3,z4,z5])],[(0,[z38,z0,z77,z1,z3,z4,z5]),(0,[z0,z1,z106,z2,z105,z4,z5])],[(0,[z18,z1,z193,z2,z3,z4,z5]),(0,[z40,z0,z668,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z147,z5])],[(0,[z0,z1,z669,z2,z3,z4,z5]),(0,[z0,z1,z670,z2,z3,z4,z5]),(0,[z1,z49,z2,z3,z41,z4,z5]),(0,[z213,z0,z1,z2,z3,z4,z5]),(1,[z229,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z671])],[(0,[z561,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z581,z4,z5]),(0,[z1,z2,z3,z4,z5,z576,z42]),(0,[z1,z106,z509,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z672,z4,z5]),(0,[z0,z2,z25,z3,z554,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z502])],[(0,[z0,z1,z2,z54,z3,z4,z5]),(0,[z31,z0,z1,z2,z3,z76,z5]),(1,[z0,z1,z2,z3,z483,z5]),(1,[z0,z1,z3,z4,z5,z306])]],
   [[(0,[z19,z0,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z673,z4,z5])],[(1,[z18,z1,z49,z2,z3,z5]),(0,[z158,z1,z2,z3,z41,z4,z5]),(0,[z488,z0,z2,z3,z4,z5,z6]),(0,[z13,z0,z2,z3,z4,z5,z65]),(0,[z38,z0,z1,z48,z3,z4,z5]),(0,[z641,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z674])],[(0,[z29,z0,z1,z2,z3,z4,z5]),(0,[z9,z0,z1,z54,z3,z4,z5]),(0,[z0,z1,z2,z3,z66,z4,z5]),(0,[z18,z1,z2,z3,z117,z4,z5]),(0,[z18,z0,z1,z2,z35,z3,z5]),(0,[z0,z2,z78,z3,z4,z5,z132]),(0,[z13,z0,z107,z2,z3,z4,z5]),(1,[z0,z137,z2,z3,z4,z95]),(0,[z0,z1,z24,z3,z64,z4,z5]),(1,[z0,z1,z2,z35,z105,z5])],[(0,[z0,z1,z2,z4,z484,z5,z172])],[(0,[z0,z1,z2,z3,z4,z675,z5])],[(0,[z13,z0,z10,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z298,z4,z5])],[(0,[z33,z18,z1,z2,z3,z4,z5]),(0,[z0,z107,z1,z2,z117,z4,z5])],[(0,[z13,z18,z0,z2,z3,z4,z5]),(0,[z1,z2,z3,z41,z4,z21,z5]),(0,[z0,z1,z2,z3,z294,z4,z5]),(0,[z13,z0,z2,z35,z3,z4,z5]),(0,[z676,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z677,z2,z3,z4,z5])],[(0,[z0,z372,z1,z2,z3,z4,z5])],[(1,[z18,z1,z2,z3,z41,z5]),(0,[z18,z1,z179,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z21,z5]),(0,[z0,z1,z678,z2,z3,z4,z5])],[(0,[z13,z0,z1,z2,z99,z4,z5])],[(0,[z568,z18,z1,z2,z3,z4,z5]),(0,[z18,z0,z1,z2,z3,z64,z5])],[(0,[z504,z0,z1,z2,z3,z4,z5]),(0,[z1,z2,z346,z3,z41,z4,z5]),(0,[z0,z679,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z680,z4,z5]),(0,[z13,z0,z2,z3,z4,z92,z5]),(0,[z81,z1,z2,z25,z3,z4,z5]),(0,[z681,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z682])],[(0,[z0,z1,z3,z4,z5,z125,z6]),(0,[z0,z1,z26,z2,z3,z117,z4])]],
   [[(0,[z0,z1,z683,z2,z3,z4,z5]),(1,[z436,z1,z2,z3,z4,z5]),(0,[z0,z684,z1,z2,z3,z4,z5]),(0,[z0,z1,z685,z2,z3,z4,z5])],[(0,[z0,z2,z3,z41,z4,z533,z5]),(0,[z141,z0,z1,z2,z3,z4,z5]),(0,[z38,z0,z1,z2,z96,z4,z5])],[(0,[z0,z686,z1,z2,z3,z4,z5]),(0,[z0,z1,z687,z2,z3,z4,z5]),(0,[z0,z688,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z262,z5])],[(0,[z689,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z43,z4,z5])],[(0,[z690,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z280,z5,z172])],[(0,[z40,z0,z72,z2,z3,z4,z5]),(0,[z18,z0,z2,z25,z3,z4,z5]),(0,[z0,z444,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z445,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z691])],[(0,[z0,z1,z2,z296,z4,z5,z132])],[(0,[z13,z0,z2,z54,z3,z4,z5]),(0,[z0,z1,z2,z3,z692,z4,z5]),(0,[z0,z1,z2,z3,z4,z693,z5]),(0,[z0,z2,z25,z3,z4,z5,z56]),(0,[z0,z1,z2,z3,z296,z4,z5]),(0,[z0,z1,z694,z2,z3,z4,z5]),(0,[z0,z1,z49,z2,z35,z3,z5])],[(0,[z30,z0,z1,z2,z3,z4,z5]),(0,[z0,z77,z137,z2,z3,z4,z5]),(0,[z447,z0,z2,z25,z3,z4,z5]),(0,[z0,z1,z695,z2,z3,z4,z5]),(0,[z0,z1,z696,z2,z3,z4,z5])],[(1,[z0,z668,z2,z3,z4,z5]),(0,[z0,z1,z67,z2,z3,z4,z5]),(0,[z0,z697,z1,z2,z3,z4,z5]),(0,[z0,z1,z698,z2,z3,z4,z5]),(0,[z0,z1,z135,z2,z3,z4,z280]),(0,[z0,z1,z699,z2,z3,z4,z5])],[(0,[z16,z1,z2,z54,z3,z4,z5]),(0,[z700,z0,z1,z2,z3,z4,z5]),(0,[z0,z137,z2,z3,z4,z92,z5]),(0,[z0,z1,z2,z3,z4,z5,z701])],[(0,[z702,z0,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z66,z4,z5]),(0,[z0,z59,z1,z2,z3,z5,z32]),(1,[z641,z1,z2,z3,z4,z5])],[(0,[z0,z668,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z703,z5]),(0,[z0,z1,z2,z3,z4,z5,z545]),(0,[z1,z2,z3,z41,z4,z5,z6]),(0,[z0,z2,z25,z3,z105,z4,z5]),(0,[z0,z1,z2,z3,z704,z4,z5]),(0,[z0,z1,z48,z2,z3,z4,z5]),(1,[z0,z259,z2,z3,z4,z5])],[(0,[z16,z1,z2,z3,z66,z4,z5]),(0,[z0,z1,z2,z3,z4,z705,z5]),(0,[z0,z1,z2,z3,z4,z76,z5]),(0,[z0,z1,z706,z2,z3,z4,z5])],[(0,[z18,z1,z24,z2,z3,z4,z5]),(1,[z153,z0,z2,z3,z4,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z107,z2,z160,z4,z5]),(0,[z0,z1,z2,z3,z5,z707]),(0,[z1,z708,z2,z3,z4,z5]),(0,[z0,z414,z2,z3,z115,z5]),(0,[z0,z1,z2,z3,z235,z5]),(0,[z358,z1,z49,z2,z3,z5])],[(0,[z0,z709,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z710,z5]),(0,[z711,z1,z2,z3,z4,z5]),(0,[z93,z13,z0,z2,z5,z42]),(0,[z0,z1,z2,z3,z712,z5]),(0,[z713,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z714,z5]),(0,[z0,z2,z25,z35,z105,z5]),(0,[z0,z1,z3,z4,z5,z715])],[(0,[z0,z1,z2,z716,z4,z5]),(0,[z0,z393,z2,z94,z4,z5]),(0,[z18,z1,z2,z717,z4,z5]),(0,[z0,z2,z3,z718,z4,z5]),(0,[z0,z2,z719,z3,z4,z5]),(0,[z0,z1,z2,z3,z720,z5]),(0,[z0,z2,z3,z721,z4,z5]),(0,[z0,z1,z2,z4,z722,z5]),(0,[z598,z0,z3,z4,z280,z5])],[(0,[z18,z1,z2,z3,z284,z5]),(0,[z141,z1,z2,z3,z64,z5])],[(0,[z88,z19,z2,z66,z4,z5]),(0,[z0,z723,z2,z3,z4,z5]),(0,[z13,z724,z2,z3,z4,z5]),(0,[z0,z1,z2,z117,z4,z564]),(0,[z0,z59,z2,z3,z123,z5]),(0,[z229,z2,z3,z4,z95,z5]),(1,[z725,z1,z2,z3,z5]),(0,[z481,z1,z2,z3,z43,z5]),(0,[z726,z1,z2,z3,z4,z5])],[(0,[z287,z53,z1,z3,z4,z5]),(0,[z40,z1,z2,z3,z241,z5]),(0,[z13,z0,z2,z521,z4,z5]),(0,[z0,z2,z3,z412,z4,z5]),(0,[z0,z61,z2,z25,z4,z5])],[(0,[z29,z2,z3,z4,z547,z5]),(0,[z0,z1,z727,z2,z4,z5]),(0,[z728,z0,z2,z3,z4,z5]),(0,[z1,z223,z202,z2,z3,z5]),(0,[z0,z414,z2,z3,z4,z5]),(0,[z729,z1,z2,z3,z4,z5]),(0,[z0,z2,z730,z3,z4,z5]),(0,[z0,z2,z4,z484,z5,z261]),(0,[z0,z2,z3,z731,z4,z5])],[(0,[z0,z1,z2,z94,z5,z170]),(0,[z19,z1,z2,z521,z4,z5]),(0,[z0,z1,z61,z2,z43,z5]),(0,[z732,z0,z2,z3,z4,z5]),(0,[z0,z1,z179,z49,z2,z3])],[(0,[z18,z733,z2,z3,z4,z5]),(0,[z18,z2,z25,z3,z41,z5]),(0,[z13,z0,z2,z3,z483,z5]),(0,[z73,z0,z2,z123,z4,z5]),(0,[z0,z734,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z735,z5]),(0,[z0,z1,z2,z736,z4,z5]),(0,[z13,z28,z2,z41,z4,z5]),(0,[z0,z1,z347,z4,z5,z125]),(0,[z13,z2,z3,z4,z5,z502]),(0,[z0,z1,z24,z3,z5,z737]),(0,[z738,z1,z2,z3,z4,z5])],[(0,[z1,z402,z2,z3,z4,z6]),(0,[z18,z1,z293,z2,z3,z5]),(0,[z739,z2,z25,z3,z4,z5]),(0,[z740,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z741,z543,z5]),(1,[z0,z1,z2,z5,z742])],[(0,[z13,z332,z2,z120,z4,z5]),(0,[z0,z1,z2,z3,z743,z5]),(0,[z0,z1,z744,z3,z4,z5]),(0,[z0,z1,z745,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z746])],[(0,[z13,z0,z2,z94,z4,z5]),(0,[z1,z2,z3,z747,z4,z5]),(0,[z33,z488,z2,z3,z4,z5]),(0,[z0,z1,z2,z748,z4,z5]),(0,[z13,z0,z2,z35,z105,z5]),(0,[z1,z749,z2,z3,z4,z5])],[(0,[z561,z1,z2,z66,z4,z5]),(0,[z0,z750,z2,z3,z4,z5]),(0,[z0,z751,z25,z3,z4,z5]),(0,[z440,z1,z27,z28,z4,z5])],[(0,[z13,z270,z0,z2,z3,z5]),(0,[z0,z1,z752,z2,z4,z5]),(0,[z436,z2,z25,z3,z4,z5]),(0,[z1,z753,z2,z3,z4,z5]),(0,[z0,z1,z188,z3,z43,z65])]],
   [[(0,[z9,z1,z45,z2,z4,z5]),(0,[z18,z488,z2,z3,z4,z5]),(0,[z1,z480,z2,z3,z41,z5]),(0,[z13,z0,z2,z508,z4,z5]),(0,[z38,z0,z1,z3,z483,z172]),(0,[z1,z2,z3,z4,z5,z754])],[(0,[z1,z2,z3,z17,z21,z5]),(0,[z18,z1,z755,z3,z4,z5]),(0,[z1,z2,z3,z483,z41,z5]),(0,[z13,z0,z685,z2,z4,z5]),(0,[z0,z253,z3,z424,z4,z5]),(0,[z756,z0,z2,z3,z4,z5])],[(0,[z308,z1,z2,z128,z4,z5]),(0,[z93,z1,z2,z41,z5,z42]),(0,[z0,z2,z3,z166,z92,z5]),(0,[z2,z25,z3,z4,z5,z355]),(0,[z1,z334,z2,z4,z5,z433]),(0,[z0,z1,z296,z4,z5,z209]),(0,[z757,z1,z2,z3,z4,z5])],[(0,[z18,z1,z392,z2,z3,z5]),(0,[z18,z1,z2,z3,z214,z5]),(0,[z758,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z105,z214,z5])],[(0,[z0,z759,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z5,z217]),(0,[z0,z259,z2,z3,z64,z5]),(0,[z1,z2,z760,z3,z4,z5]),(0,[z0,z1,z761,z3,z4,z5])],[(0,[z93,z13,z2,z41,z4,z5]),(0,[z0,z762,z2,z3,z4,z5]),(0,[z0,z1,z763,z2,z4,z5]),(0,[z764,z1,z106,z2,z3,z5]),(0,[z358,z1,z2,z3,z43,z65])],[(0,[z0,z1,z3,z4,z5,z765]),(0,[z488,z9,z2,z3,z4,z5]),(0,[z270,z88,z0,z2,z3,z5]),(0,[z18,z1,z2,z3,z199,z5]),(0,[z1,z2,z3,z766,z4,z5]),(0,[z0,z1,z48,z3,z5,z32]),(0,[z1,z767,z2,z3,z4,z5]),(0,[z768,z2,z3,z454,z4,z5])],[(0,[z13,z0,z2,z3,z155,z5]),(0,[z0,z2,z769,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z770]),(1,[z2,z3,z4,z5,z771]),(0,[z13,z0,z2,z3,z772,z5]),(0,[z0,z1,z2,z3,z773,z5]),(0,[z213,z229,z2,z3,z4,z132]),(0,[z0,z2,z774,z119,z4,z5]),(0,[z0,z1,z106,z248,z4,z5])],[(0,[z33,z1,z2,z3,z4,z382]),(0,[z0,z1,z28,z218,z4,z5]),(0,[z775,z2,z25,z3,z4,z5]),(0,[z0,z1,z776,z2,z4,z5]),(0,[z13,z0,z2,z548,z4,z5]),(0,[z0,z1,z2,z777,z4,z5]),(0,[z0,z25,z3,z4,z5,z306]),(0,[z1,z778,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z779,z5]),(0,[z339,z18,z1,z2,z3,z5]),(0,[z13,z102,z0,z2,z4,z5]),(0,[z1,z2,z3,z780,z4,z5]),(0,[z781,z0,z2,z3,z4,z5]),(0,[z0,z91,z2,z3,z82,z5]),(0,[z0,z1,z27,z4,z5,z682]),(0,[z1,z188,z3,z4,z5,z355])],[(0,[z0,z1,z782,z2,z4,z5]),(0,[z13,z0,z2,z99,z4,z5]),(0,[z641,z2,z25,z3,z4,z5]),(0,[z783,z1,z2,z3,z4,z5])],[(1,[z1,z784,z3,z4,z5]),(0,[z13,z18,z2,z66,z4,z5]),(0,[z0,z59,z351,z2,z4,z5]),(0,[z13,z785,z2,z3,z4,z5]),(0,[z0,z1,z786,z3,z4,z5]),(0,[z59,z320,z2,z3,z123,z5]),(0,[z2,z3,z4,z5,z142,z355])],[(0,[z0,z787,z2,z3,z4,z5]),(0,[z1,z509,z2,z3,z4,z5]),(0,[z18,z1,z640,z2,z3,z5]),(0,[z1,z334,z2,z41,z4,z5]),(0,[z0,z788,z2,z3,z4,z5]),(1,[z13,z2,z100,z4,z5]),(0,[z789,z0,z2,z3,z4,z5])],[(0,[z373,z98,z2,z3,z4,z5]),(0,[z790,z18,z1,z3,z4,z5]),(0,[z13,z2,z3,z4,z448,z5]),(0,[z0,z2,z3,z554,z4,z132]),(0,[z0,z1,z47,z3,z5,z209])],[(0,[z0,z25,z3,z4,z5,z125]),(0,[z561,z332,z2,z3,z4,z5]),(0,[z791,z0,z2,z3,z4,z5]),(0,[z0,z1,z106,z2,z235,z56]),(0,[z0,z1,z4,z234,z5,z206])],[(0,[z1,z318,z10,z3,z4,z5]),(0,[z18,z1,z3,z4,z5,z792]),(0,[z18,z1,z27,z28,z4,z5]),(0,[z793,z2,z3,z41,z4,z5]),(0,[z1,z3,z41,z4,z5,z206]),(0,[z13,z0,z2,z552,z4,z5]),(0,[z794,z1,z2,z3,z4,z5]),(0,[z708,z2,z25,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z795,z4,z5]),(0,[z18,z0,z2,z3,z454,z5]),(0,[z33,z353,z1,z3,z4,z6]),(0,[z0,z159,z2,z105,z4,z5])],[(0,[z497,z1,z2,z3,z41,z5]),(0,[z13,z18,z2,z3,z5,z32]),(0,[z101,z18,z2,z3,z4,z5]),(0,[z13,z0,z444,z2,z4,z5]),(0,[z0,z1,z2,z3,z442,z5])],[(0,[z86,z1,z169,z3,z4,z5]),(0,[z13,z18,z2,z35,z3,z5]),(0,[z0,z2,z486,z4,z5,z264]),(0,[z523,z0,z2,z3,z4,z132]),(0,[z118,z1,z2,z3,z5,z79]),(0,[z13,z796,z2,z3,z4,z5]),(0,[z0,z2,z3,z797,z4,z5]),(0,[z0,z798,z2,z3,z4,z5]),(0,[z1,z47,z799,z2,z3,z5]),(0,[z0,z84,z2,z3,z5,z32]),(0,[z598,z436,z2,z3,z4,z5]),(0,[z0,z800,z2,z3,z4,z5]),(0,[z768,z1,z2,z3,z4,z5])],[(0,[z53,z1,z54,z3,z4,z5]),(0,[z213,z187,z0,z3,z4,z5]),(0,[z1,z2,z3,z483,z801,z5]),(0,[z2,z3,z4,z5,z390,z55]),(0,[z802,z1,z2,z3,z235,z5])],[(0,[z0,z2,z3,z803,z4,z5]),(0,[z804,z1,z2,z3,z4,z5]),(0,[z187,z0,z59,z3,z4,z5]),(0,[z805,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z806,z4,z5])],[(0,[z13,z0,z2,z563,z4,z5]),(0,[z18,z365,z1,z2,z3,z5]),(0,[z1,z2,z3,z4,z5,z807]),(0,[z0,z185,z2,z3,z4,z5]),(0,[z0,z1,z248,z3,z442,z5])],[(0,[z18,z186,z2,z3,z41,z5]),(0,[z0,z1,z808,z2,z4,z5]),(0,[z1,z2,z273,z150,z4,z5]),(0,[z1,z2,z809,z3,z4,z5]),(0,[z107,z1,z2,z100,z4,z5]),(0,[z1,z810,z2,z3,z4,z5]),(0,[z0,z1,z106,z2,z442,z5]),(0,[z0,z1,z811,z2,z4,z5])],[(0,[z0,z59,z2,z3,z333,z5]),(0,[z0,z2,z3,z442,z5,z55])],[(0,[z18,z1,z2,z3,z60,z5]),(0,[z31,z1,z2,z3,z41,z5]),(0,[z0,z1,z2,z4,z812,z5]),(0,[z813,z1,z2,z3,z4,z5]),(0,[z0,z91,z2,z3,z412,z5]),(0,[z0,z1,z28,z248,z4,z5]),(0,[z814,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z263,z484,z5])],[(0,[z0,z2,z3,z4,z95,z204]),(0,[z13,z0,z2,z321,z66,z5]),(0,[z0,z1,z815,z2,z4,z5])],[(0,[z0,z1,z2,z161,z486,z5]),(0,[z168,z0,z438,z3,z4,z5]),(0,[z0,z307,z2,z3,z4,z182])],[(0,[z0,z1,z2,z3,z816,z5]),(0,[z0,z1,z106,z2,z4,z535]),(0,[z13,z2,z120,z66,z4,z5]),(0,[z0,z1,z2,z35,z87,z5]),(0,[z13,z0,z3,z4,z5,z817]),(0,[z50,z2,z25,z3,z4,z5]),(0,[z0,z1,z3,z235,z5,z306])],[(0,[z0,z1,z818,z2,z4,z5]),(0,[z13,z0,z351,z2,z4,z5]),(0,[z0,z2,z3,z454,z4,z5]),(0,[z1,z2,z3,z4,z5,z819]),(0,[z0,z1,z135,z3,z4,z280]),(0,[z38,z1,z3,z4,z360,z172]),(0,[z0,z2,z3,z4,z5,z820])],[(0,[z1,z2,z273,z3,z4,z5]),(0,[z18,z1,z695,z2,z3,z5]),(0,[z0,z1,z2,z3,z821,z5]),(0,[z0,z822,z2,z3,z4,z5])],[(0,[z16,z2,z572,z3,z4,z5]),(0,[z0,z823,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z321,z5]),(0,[z1,z824,z3,z41,z4,z5]),(0,[z2,z25,z3,z4,z5,z390]),(0,[z1,z27,z131,z28,z4,z5]),(0,[z825,z183,z2,z3,z4,z5]),(0,[z0,z396,z2,z507,z4,z5])],[(0,[z0,z1,z2,z3,z5,z826]),(0,[z785,z1,z2,z3,z4,z5]),(0,[z13,z0,z677,z2,z4,z5]),(0,[z827,z1,z2,z3,z4,z5]),(0,[z828,z2,z25,z3,z4,z5]),(0,[z829,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z830,z5]),(0,[z831,z0,z2,z3,z4,z5]),(0,[z18,z1,z39,z99,z4,z5]),(0,[z1,z2,z3,z41,z581,z5]),(0,[z187,z0,z77,z3,z4,z5]),(0,[z13,z255,z2,z3,z4,z5]),(0,[z141,z1,z2,z3,z92,z5]),(0,[z1,z131,z2,z3,z147,z5]),(0,[z0,z1,z106,z248,z4,z56]),(0,[z0,z832,z2,z3,z4,z5]),(0,[z833,z0,z2,z454,z4,z5])],[(0,[z40,z1,z2,z68,z4,z5]),(0,[z320,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z150,z4,z5]),(0,[z13,z0,z834,z2,z3,z5]),(0,[z0,z1,z2,z105,z151,z5]),(0,[z0,z1,z2,z3,z115,z5]),(0,[z835,z0,z367,z2,z4,z5])],[(0,[z0,z1,z2,z836,z4,z5]),(0,[z0,z1,z2,z3,z837,z5]),(0,[z0,z1,z838,z3,z4,z5]),(0,[z185,z2,z3,z41,z4,z5])],[(0,[z18,z2,z3,z123,z95,z5]),(0,[z18,z1,z556,z2,z3,z5]),(0,[z93,z0,z1,z633,z2,z5]),(0,[z0,z839,z2,z3,z4,z5])],[(0,[z30,z2,z3,z4,z5,z540]),(0,[z1,z2,z3,z4,z5,z360]),(0,[z18,z1,z2,z4,z174,z5]),(0,[z840,z0,z2,z3,z4,z5]),(0,[z168,z0,z78,z3,z4,z5]),(0,[z73,z0,z2,z4,z5,z132]),(0,[z222,z1,z2,z99,z4,z5]),(0,[z0,z1,z2,z105,z5,z742])],[(0,[z1,z2,z3,z841,z4,z5]),(0,[z18,z393,z2,z3,z4,z5]),(0,[z18,z1,z842,z3,z4,z5]),(0,[z18,z1,z2,z3,z5,z162]),(0,[z1,z2,z346,z500,z4,z5]),(0,[z13,z2,z3,z4,z5,z576]),(0,[z1,z843,z2,z3,z4,z5]),(0,[z1,z2,z3,z844,z4,z5]),(0,[z38,z0,z1,z3,z4,z116]),(0,[z93,z450,z1,z2,z3,z5])],[(0,[z29,z418,z2,z3,z4,z5]),(0,[z40,z1,z2,z120,z4,z5]),(0,[z18,z1,z2,z3,z356,z5]),(0,[z18,z1,z2,z119,z4,z5]),(0,[z0,z1,z106,z2,z115,z5]),(0,[z845,z0,z2,z3,z4,z5])],[(0,[z270,z16,z1,z2,z3,z5]),(0,[z81,z16,z2,z3,z4,z5]),(0,[z0,z1,z28,z2,z442,z5]),(0,[z0,z846,z2,z3,z4,z5]),(0,[z0,z2,z3,z847,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5]),(0,[z73,z29,z0,z2,z4,z5]),(0,[z18,z1,z2,z3,z430,z5]),(0,[z18,z1,z2,z3,z5,z288]),(0,[z93,z18,z1,z2,z117,z5]),(1,[z18,z2,z3,z454,z5]),(0,[z38,z1,z3,z41,z4,z172]),(0,[z13,z0,z2,z3,z333,z5]),(0,[z0,z2,z848,z3,z4,z5]),(0,[z0,z2,z3,z333,z92,z5]),(0,[z229,z59,z2,z3,z4,z5]),(0,[z213,z2,z3,z4,z433,z132]),(0,[z0,z2,z4,z484,z849,z5])],[(0,[z0,z850,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z5,z290]),(0,[z1,z2,z3,z41,z543,z5]),(0,[z1,z851,z3,z41,z4,z5]),(0,[z0,z67,z719,z3,z4,z5]),(0,[z13,z50,z2,z3,z4,z5]),(0,[z0,z2,z25,z96,z4,z5]),(0,[z229,z1,z2,z296,z4,z5])],[(0,[z18,z1,z2,z3,z5,z170]),(0,[z18,z2,z3,z283,z4,z5]),(0,[z0,z2,z852,z3,z4,z5]),(0,[z0,z1,z853,z2,z4,z5]),(0,[z0,z1,z3,z4,z5,z854])],[(0,[z0,z2,z3,z337,z92,z5]),(0,[z855,z0,z1,z2,z4,z5]),(0,[z1,z3,z4,z5,z433,z209]),(0,[z0,z856,z2,z3,z4,z5]),(0,[z0,z857,z2,z3,z4,z5]),(0,[z0,z84,z3,z4,z5,z206])],[(0,[z1,z2,z858,z3,z4,z5]),(0,[z93,z18,z1,z2,z5,z42]),(0,[z186,z320,z2,z3,z4,z5]),(0,[z141,z1,z2,z3,z5,z32]),(0,[z187,z0,z1,z334,z4,z5]),(0,[z1,z2,z4,z234,z5,z355])],[(0,[z0,z1,z106,z2,z4,z555])],[(0,[z0,z1,z2,z859,z4,z5]),(0,[z13,z0,z2,z3,z241,z5]),(0,[z144,z1,z2,z35,z3,z5])],[(0,[z18,z1,z24,z3,z64,z5]),(0,[z13,z0,z2,z105,z4,z5]),(0,[z1,z2,z3,z4,z5,z860]),(0,[z0,z2,z3,z861,z4,z5]),(0,[z0,z2,z3,z4,z5,z862]),(0,[z0,z1,z106,z2,z442,z56])]],
   [[(0,[z0,z2,z78,z175,z4,z5]),(0,[z863,z0,z1,z3,z4,z5]),(0,[z1,z2,z3,z4,z864,z5])],[(0,[z18,z107,z2,z25,z4,z5]),(0,[z93,z18,z1,z28,z2,z5]),(0,[z1,z2,z3,z4,z5,z865]),(0,[z187,z229,z1,z3,z4,z5]),(0,[z0,z1,z334,z2,z333,z5])],[(0,[z18,z1,z2,z3,z379,z5]),(0,[z0,z1,z2,z3,z866,z5])],[(0,[z29,z320,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z448,z5]),(0,[z0,z2,z423,z175,z4,z5]),(0,[z0,z1,z2,z3,z5,z867]),(0,[z270,z0,z2,z3,z160,z5]),(0,[z1,z2,z3,z4,z5,z868]),(0,[z1,z2,z3,z869,z4,z5]),(0,[z0,z1,z2,z870,z4,z5]),(0,[z1,z871,z2,z3,z4,z5]),(0,[z73,z250,z1,z2,z4,z5]),(0,[z0,z1,z188,z3,z543,z5]),(0,[z0,z2,z35,z105,z262,z5])],[(0,[z0,z1,z872,z3,z4,z5]),(0,[z118,z2,z25,z3,z4,z5]),(0,[z2,z3,z873,z412,z4,z5]),(0,[z0,z1,z874,z2,z4,z5])],[(0,[z29,z688,z2,z3,z4,z5]),(0,[z1,z2,z3,z873,z4,z5]),(0,[z0,z1,z2,z3,z4,z875])],[(0,[z213,z0,z2,z175,z4,z5]),(0,[z0,z1,z2,z3,z876,z5]),(0,[z18,z2,z25,z3,z123,z5]),(0,[z13,z0,z2,z3,z877,z5]),(0,[z13,z0,z2,z721,z4,z5]),(0,[z0,z878,z2,z3,z4,z5])],[(0,[z33,z1,z45,z2,z4,z5]),(0,[z481,z1,z2,z3,z4,z5]),(0,[z18,z879,z2,z3,z4,z5]),(0,[z186,z378,z2,z3,z4,z5]),(0,[z880,z0,z2,z41,z4,z5]),(0,[z0,z438,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z881,z5]),(0,[z13,z144,z2,z3,z4,z5]),(0,[z882,z2,z25,z3,z4,z5]),(0,[z229,z1,z3,z4,z5,z209]),(0,[z0,z1,z2,z379,z105,z5]),(0,[z0,z883,z2,z3,z4,z5]),(0,[z0,z1,z28,z2,z115,z5]),(0,[z0,z884,z2,z3,z4,z5]),(0,[z0,z1,z248,z117,z4,z5]),(0,[z0,z1,z248,z3,z235,z5])],[(0,[z0,z2,z175,z4,z95,z5]),(0,[z18,z1,z334,z2,z4,z5]),(0,[z414,z2,z3,z41,z4,z5]),(0,[z488,z2,z3,z41,z4,z5]),(0,[z0,z1,z885,z3,z4,z5]),(0,[z0,z1,z2,z3,z886,z5]),(0,[z887,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z5,z742,z42]),(0,[z0,z1,z2,z3,z888,z5])],[(0,[z0,z1,z2,z3,z5,z889]),(0,[z18,z1,z2,z3,z454,z5]),(0,[z0,z2,z25,z3,z5,z79]),(0,[z13,z0,z2,z468,z4,z5]),(0,[z0,z185,z2,z3,z43,z65])],[(0,[z0,z2,z3,z4,z5,z890]),(0,[z18,z1,z45,z2,z4,z5]),(0,[z0,z891,z2,z3,z4,z5]),(0,[z0,z1,z2,z892,z4,z5]),(0,[z18,z1,z2,z3,z124,z5]),(0,[z0,z1,z49,z2,z3,z626]),(0,[z893,z1,z2,z3,z4,z5]),(0,[z0,z1,z61,z2,z4,z5]),(0,[z0,z1,z48,z293,z3,z5]),(0,[z0,z396,z2,z3,z581,z5])],[(0,[z287,z1,z2,z3,z4,z6]),(0,[z438,z2,z3,z41,z4,z5]),(0,[z1,z2,z3,z894,z4,z5]),(0,[z93,z0,z1,z2,z5,z607]),(0,[z38,z0,z1,z96,z4,z172])],[(0,[z13,z0,z3,z4,z5,z306]),(0,[z0,z1,z895,z2,z4,z5]),(0,[z896,z1,z2,z3,z4,z5]),(0,[z0,z259,z2,z3,z5,z32]),(0,[z897,z1,z2,z3,z4,z5]),(0,[z101,z641,z2,z3,z4,z5])],[(0,[z53,z1,z3,z4,z37,z5]),(0,[z0,z1,z2,z3,z43,z545])],[(0,[z488,z0,z2,z3,z4,z5]),(0,[z0,z2,z898,z3,z4,z5]),(0,[z93,z13,z18,z0,z2,z5]),(0,[z18,z0,z2,z3,z412,z5]),(0,[z2,z3,z41,z4,z5,z55]),(0,[z118,z2,z3,z4,z95,z5]),(0,[z13,z0,z2,z899,z4,z5]),(0,[z0,z2,z3,z899,z4,z5]),(0,[z900,z1,z2,z3,z147,z5]),(0,[z0,z1,z2,z3,z901,z5])],[(0,[z372,z2,z3,z41,z4,z5]),(0,[z141,z2,z25,z3,z4,z5]),(0,[z0,z137,z2,z3,z4,z495]),(0,[z0,z1,z2,z3,z902,z5])]],
   [[(0,[z18,z1,z2,z3,z207,z5]),(0,[z18,z67,z2,z3,z92,z5]),(0,[z353,z50,z1,z3,z4,z5]),(0,[z144,z2,z25,z3,z4,z5]),(0,[z1,z2,z4,z448,z174,z5]),(0,[z903,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z904,z4,z5])],[(0,[z0,z905,z2,z3,z4,z5]),(0,[z0,z1,z347,z223,z2,z5]),(0,[z0,z1,z2,z906,z4,z5]),(0,[z0,z372,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z342]),(0,[z0,z2,z25,z3,z147,z5]),(0,[z0,z59,z310,z2,z3,z5]),(0,[z187,z0,z438,z3,z4,z5])],[(0,[z0,z2,z491,z3,z4,z5]),(0,[z0,z1,z2,z907,z4,z5]),(0,[z19,z1,z2,z663,z4,z5]),(0,[z1,z2,z3,z4,z5,z908]),(0,[z1,z106,z2,z41,z4,z56]),(0,[z13,z0,z3,z4,z5,z125]),(0,[z909,z1,z2,z3,z4,z5]),(0,[z2,z25,z3,z4,z5,z433]),(0,[z229,z1,z334,z2,z4,z5]),(0,[z0,z2,z296,z283,z4,z5]),(0,[z910,z1,z2,z3,z4,z5])],[(0,[z30,z2,z569,z3,z4,z5]),(0,[z213,z0,z2,z3,z4,z638]),(1,[z13,z509,z2,z4,z5]),(0,[z1,z2,z3,z911,z4,z5]),(0,[z0,z396,z2,z3,z543,z5])],[(0,[z0,z1,z223,z2,z3,z5]),(0,[z13,z0,z2,z571,z4,z5]),(0,[z1,z912,z2,z3,z4,z5]),(0,[z13,z2,z25,z100,z4,z5]),(0,[z1,z2,z3,z913,z100,z5]),(0,[z0,z914,z2,z3,z4,z5]),(0,[z0,z26,z2,z117,z283,z4])],[(0,[z0,z2,z3,z4,z915,z5]),(0,[z0,z77,z154,z3,z4,z5]),(0,[z13,z916,z2,z3,z4,z5])],[(0,[z93,z13,z0,z49,z2,z5]),(0,[z0,z1,z917,z3,z4,z5]),(0,[z93,z0,z2,z25,z5,z42]),(0,[z481,z1,z49,z2,z3,z5]),(0,[z0,z1,z106,z2,z4,z56])],[(0,[z0,z1,z2,z4,z918,z5]),(0,[z1,z2,z3,z919,z4,z5]),(0,[z13,z0,z2,z611,z4,z5]),(0,[z0,z1,z920,z2,z4,z5]),(0,[z0,z921,z2,z3,z4,z5]),(0,[z0,z922,z2,z3,z4,z5])],[(0,[z13,z40,z2,z120,z4,z5]),(0,[z0,z2,z923,z3,z4,z5]),(0,[z0,z2,z25,z3,z161,z5]),(0,[z0,z3,z4,z5,z264,z125]),(0,[z203,z73,z0,z2,z4,z5]),(0,[z0,z1,z3,z4,z875,z172]),(0,[z1,z2,z3,z4,z5,z924])],[(0,[z0,z1,z2,z3,z17,z5]),(0,[z18,z1,z2,z4,z234,z5]),(0,[z0,z1,z2,z3,z925,z5])],[(0,[z0,z1,z926,z3,z4,z5])],[(0,[z29,z2,z3,z4,z448,z5]),(0,[z0,z1,z2,z927,z4,z5]),(0,[z1,z2,z3,z4,z5,z576]),(0,[z40,z186,z2,z3,z4,z5]),(0,[z31,z2,z3,z41,z533,z5]),(0,[z0,z2,z25,z3,z166,z5]),(0,[z928,z13,z0,z3,z4,z5]),(0,[z13,z0,z183,z2,z4,z5]),(0,[z0,z91,z2,z3,z505,z5]),(0,[z725,z1,z28,z2,z3,z5]),(0,[z93,z0,z1,z2,z5,z625]),(0,[z802,z1,z2,z3,z4,z5])],[(0,[z13,z461,z2,z120,z4,z5]),(0,[z2,z25,z3,z41,z4,z5]),(0,[z13,z929,z2,z3,z4,z5]),(0,[z13,z28,z183,z2,z4,z5]),(0,[z81,z2,z3,z100,z4,z5]),(0,[z1,z799,z2,z3,z4,z5]),(0,[z0,z438,z2,z3,z543,z5]),(0,[z0,z1,z2,z3,z43,z65])],[(0,[z19,z1,z183,z2,z4,z5]),(0,[z186,z2,z3,z500,z4,z5]),(0,[z213,z229,z2,z3,z4,z5]),(0,[z153,z0,z39,z99,z4,z5]),(0,[z1,z2,z3,z930,z4,z5])],[(0,[z9,z10,z491,z3,z4,z5]),(0,[z153,z18,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z931]),(0,[z73,z0,z137,z2,z4,z5]),(0,[z932,z1,z2,z3,z4,z5]),(0,[z0,z1,z26,z2,z4,z933])],[(0,[z1,z411,z2,z3,z4,z5]),(0,[z19,z1,z2,z66,z4,z5]),(0,[z0,z1,z2,z3,z934,z5]),(0,[z13,z2,z3,z100,z4,z5]),(0,[z935,z1,z2,z3,z4,z5])]],
   [[(0,[z18,z29,z2,z3,z92,z5]),(0,[z18,z936,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z937,z5]),(0,[z573,z396,z2,z3,z4,z5]),(0,[z0,z1,z49,z2,z3,z585])],[(0,[z33,z1,z2,z3,z4,z466]),(0,[z18,z1,z2,z3,z5,z343]),(0,[z1,z2,z346,z66,z4,z5]),(0,[z18,z185,z2,z3,z43,z5]),(0,[z31,z0,z2,z3,z533,z5]),(0,[z13,z0,z2,z476,z4,z5]),(0,[z938,z1,z2,z3,z4,z5]),(0,[z0,z2,z171,z4,z5,z261])],[(0,[z668,z2,z3,z41,z4,z5]),(0,[z0,z248,z25,z3,z4,z5])],[(0,[z13,z0,z2,z553,z4,z5]),(0,[z1,z2,z3,z448,z155,z5]),(0,[z1,z188,z3,z41,z4,z5]),(0,[z13,z0,z2,z554,z4,z5]),(0,[z1,z2,z3,z4,z5,z939])],[(0,[z33,z13,z2,z3,z4,z6]),(0,[z0,z1,z486,z4,z5,z125]),(0,[z0,z940,z2,z3,z4,z5])],[(0,[z1,z3,z41,z4,z5,z209]),(0,[z0,z1,z2,z3,z4,z807]),(0,[z0,z47,z2,z25,z3,z5]),(0,[z941,z1,z2,z3,z4,z5]),(0,[z942,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z943,z5]),(0,[z40,z1,z183,z2,z4,z5]),(0,[z598,z2,z3,z41,z4,z5]),(0,[z0,z449,z2,z3,z4,z5]),(0,[z0,z83,z2,z99,z4,z5]),(0,[z0,z1,z2,z944,z3,z4]),(0,[z0,z1,z2,z117,z4,z652]),(0,[z0,z2,z3,z43,z454,z65])],[(0,[z29,z2,z3,z4,z533,z5]),(0,[z53,z1,z113,z3,z4,z5]),(0,[z393,z2,z54,z3,z4,z5]),(0,[z1,z49,z945,z2,z3,z5]),(0,[z33,z488,z2,z3,z4,z6]),(0,[z828,z0,z2,z25,z3,z5])],[(0,[z18,z1,z946,z2,z4,z5]),(0,[z947,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z948,z4,z5]),(0,[z0,z949,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z737])],[(0,[z13,z0,z2,z68,z4,z5]),(0,[z13,z0,z2,z628,z4,z5]),(0,[z9,z1,z10,z3,z5,z170]),(0,[z18,z1,z188,z3,z4,z5]),(0,[z18,z1,z367,z2,z4,z5]),(0,[z2,z3,z803,z41,z4,z5]),(0,[z1,z2,z3,z950,z4,z5]),(0,[z951,z2,z25,z3,z4,z5]),(0,[z573,z438,z2,z3,z4,z5])],[(0,[z0,z1,z952,z2,z3,z5]),(0,[z0,z1,z2,z3,z953,z5]),(0,[z0,z1,z276,z3,z64,z5]),(0,[z488,z0,z223,z2,z3,z5]),(0,[z0,z152,z78,z3,z4,z5]),(0,[z0,z444,z351,z2,z4,z5]),(0,[z13,z0,z2,z565,z4,z5]),(0,[z0,z954,z2,z3,z4,z5]),(0,[z93,z0,z1,z2,z5,z701]),(0,[z0,z1,z48,z3,z5,z737]),(0,[z0,z34,z2,z119,z4,z5])],[(0,[z393,z2,z3,z66,z4,z5]),(0,[z18,z1,z2,z3,z43,z173]),(0,[z93,z13,z0,z2,z43,z5]),(0,[z436,z1,z3,z4,z280,z5])],[(0,[z0,z1,z2,z955,z4,z5]),(0,[z33,z1,z3,z4,z125,z6]),(0,[z598,z0,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z956]),(0,[z0,z1,z2,z957,z4,z5])],[(0,[z461,z16,z2,z3,z4,z5]),(0,[z1,z2,z958,z41,z4,z5]),(0,[z0,z367,z2,z25,z4,z5]),(0,[z1,z2,z296,z4,z5,z433])],[(0,[z1,z45,z183,z2,z4,z5]),(0,[z13,z0,z2,z120,z4,z5]),(0,[z0,z2,z3,z160,z321,z5]),(0,[z40,z1,z2,z3,z161,z5]),(0,[z18,z959,z2,z3,z4,z5]),(0,[z1,z2,z3,z960,z4,z5]),(0,[z961,z2,z3,z41,z4,z5]),(0,[z962,z1,z2,z3,z4,z5]),(0,[z101,z0,z2,z117,z4,z5])],[(0,[z73,z18,z0,z1,z2,z5]),(0,[z13,z0,z678,z2,z4,z5])]],
   [[(0,[z1,z45,z2,z66,z4,z5]),(0,[z963,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z964,z5])],[(0,[z0,z965,z45,z2,z4,z5]),(0,[z93,z18,z1,z2,z99,z5]),(0,[z1,z2,z3,z4,z5,z966]),(0,[z967,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z177,z65]),(0,[z0,z1,z2,z4,z968,z5]),(0,[z833,z0,z2,z43,z4,z5])],[(0,[z0,z1,z3,z4,z5,z969]),(0,[z0,z1,z2,z970,z4,z5]),(0,[z18,z1,z2,z3,z474,z5]),(0,[z1,z2,z3,z41,z563,z5]),(0,[z0,z971,z2,z3,z4,z5]),(0,[z168,z0,z579,z3,z4,z5]),(0,[z0,z77,z67,z150,z4,z5]),(0,[z0,z1,z2,z3,z913,z5]),(0,[z213,z0,z2,z3,z333,z132]),(0,[z0,z1,z2,z3,z972,z5])],[(0,[z0,z77,z2,z175,z4,z5]),(0,[z1,z2,z3,z4,z5,z502]),(0,[z73,z18,z1,z2,z4,z5]),(0,[z880,z2,z41,z4,z533,z5]),(0,[z0,z1,z973,z2,z3,z5]),(0,[z1,z974,z2,z3,z4,z5])],[(0,[z13,z0,z2,z500,z4,z5]),(0,[z18,z1,z2,z3,z43,z5]),(0,[z0,z2,z3,z4,z975,z5]),(0,[z0,z2,z3,z4,z5,z976]),(0,[z2,z3,z977,z199,z4,z5]),(0,[z0,z978,z2,z3,z4,z5])],[(0,[z29,z647,z2,z3,z4,z5]),(0,[z33,z393,z2,z3,z4,z5]),(0,[z88,z0,z2,z3,z321,z5]),(0,[z0,z1,z2,z3,z979,z5]),(0,[z0,z1,z2,z171,z4,z5]),(0,[z0,z1,z980,z2,z3,z5])],[(0,[z30,z320,z2,z3,z4,z5]),(0,[z13,z2,z120,z4,z21,z5]),(0,[z981,z1,z2,z3,z4,z5]),(0,[z982,z1,z2,z3,z4,z5])],[(0,[z0,z2,z3,z4,z533,z5]),(0,[z1,z784,z54,z3,z4,z5]),(0,[z0,z393,z2,z3,z241,z5]),(0,[z18,z983,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z340,z5]),(0,[z1,z2,z296,z41,z4,z5]),(0,[z984,z1,z2,z3,z4,z5])],[(0,[z33,z1,z2,z3,z161,z6]),(0,[z713,z2,z3,z4,z262,z5])],[(0,[z13,z9,z2,z120,z4,z5]),(0,[z985,z0,z2,z3,z4,z5]),(0,[z18,z396,z2,z3,z4,z5]),(0,[z348,z2,z3,z4,z533,z5]),(0,[z781,z0,z347,z2,z4,z5]),(0,[z0,z77,z67,z3,z4,z5])],[(0,[z1,z2,z3,z41,z155,z5]),(0,[z0,z1,z2,z3,z986,z5]),(0,[z18,z2,z3,z4,z5,z55]),(0,[z107,z2,z25,z41,z4,z5]),(0,[z13,z2,z3,z199,z4,z5]),(0,[z0,z1,z2,z99,z442,z5]),(0,[z1,z61,z411,z2,z4,z5]),(0,[z0,z1,z2,z987,z4,z5]),(0,[z0,z438,z2,z507,z4,z5])],[(0,[z18,z1,z536,z2,z3,z5]),(0,[z18,z1,z26,z2,z117,z4]),(0,[z988,z2,z3,z41,z4,z5]),(0,[z0,z989,z2,z3,z4,z5]),(0,[z13,z202,z2,z3,z4,z5]),(0,[z0,z1,z2,z35,z673,z5])],[(0,[z30,z1,z2,z3,z17,z5]),(0,[z831,z0,z2,z94,z4,z5]),(0,[z18,z1,z2,z656,z3,z5]),(0,[z83,z2,z3,z41,z4,z5]),(0,[z990,z1,z2,z3,z4,z5])],[(0,[z13,z270,z0,z2,z66,z5]),(0,[z991,z0,z2,z3,z4,z5]),(0,[z0,z2,z992,z3,z4,z5]),(0,[z0,z1,z993,z3,z4,z5])],[(0,[z18,z2,z3,z43,z454,z5]),(0,[z523,z168,z0,z3,z4,z5]),(0,[z1,z994,z2,z3,z4,z5]),(0,[z0,z995,z2,z3,z4,z5])],[(0,[z20,z1,z2,z3,z4,z451]),(0,[z18,z1,z2,z249,z3,z5]),(0,[z0,z1,z248,z3,z4,z5]),(0,[z0,z1,z27,z28,z147,z5]),(0,[z440,z1,z3,z4,z280,z5])]],
   [[(0,[z0,z1,z2,z175,z4,z5]),(0,[z53,z13,z2,z66,z4,z5]),(0,[z0,z1,z3,z4,z5,z996]),(0,[z0,z1,z997,z2,z4,z5]),(0,[z998,z2,z3,z41,z4,z5]),(0,[z13,z0,z2,z645,z4,z5]),(0,[z999,z1,z2,z3,z4,z5]),(0,[z1000,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1001,z5]),(0,[z1002,z1,z2,z3,z4,z5])],[(0,[z53,z1,z169,z3,z4,z5]),(0,[z18,z1,z2,z716,z4,z5]),(0,[z18,z1,z1003,z2,z4,z5]),(0,[z0,z1,z2,z3,z1004,z5]),(0,[z118,z59,z2,z3,z4,z5]),(0,[z0,z351,z2,z4,z92,z5]),(0,[z1,z2,z3,z1005,z4,z5])],[(0,[z29,z605,z2,z3,z4,z5]),(0,[z0,z295,z2,z25,z4,z5]),(0,[z168,z0,z719,z3,z4,z5]),(0,[z255,z259,z2,z3,z4,z5])],[(0,[z18,z59,z2,z3,z123,z5]),(0,[z18,z2,z3,z64,z412,z5]),(0,[z0,z1,z699,z28,z4,z5])],[(0,[z0,z1,z2,z94,z4,z5]),(0,[z18,z2,z3,z412,z4,z5]),(0,[z2,z3,z412,z41,z4,z5]),(0,[z202,z2,z25,z3,z4,z5]),(0,[z0,z1,z751,z3,z4,z5]),(0,[z1006,z1,z2,z3,z4,z5])],[(0,[z186,z2,z54,z3,z4,z5]),(0,[z18,z414,z2,z3,z4,z5]),(0,[z0,z1007,z2,z3,z4,z5]),(0,[z13,z0,z2,z4,z5,z596]),(0,[z1008,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z933])],[(0,[z13,z19,z2,z66,z4,z5]),(0,[z2,z3,z41,z4,z533,z5]),(0,[z13,z18,z2,z90,z4,z5]),(0,[z18,z1,z179,z49,z2,z3]),(0,[z0,z2,z1009,z3,z4,z5]),(0,[z1010,z0,z2,z3,z4,z5]),(0,[z0,z1,z1011,z3,z4,z5]),(0,[z255,z1,z2,z3,z64,z5])],[(0,[z0,z2,z3,z4,z5,z264]),(0,[z0,z1,z2,z3,z1012,z5]),(0,[z0,z1,z271,z3,z5,z32]),(0,[z1,z1013,z2,z3,z4,z5]),(0,[z13,z0,z2,z96,z4,z5]),(0,[z1,z1014,z2,z3,z4,z5]),(0,[z93,z0,z1,z2,z5,z85]),(0,[z0,z1,z2,z3,z581,z5])],[(0,[z18,z1,z2,z736,z4,z5]),(0,[z2,z25,z3,z747,z4,z5]),(0,[z1,z2,z3,z4,z5,z1015]),(0,[z1016,z0,z2,z3,z4,z5])],[(0,[z186,z2,z3,z66,z4,z5]),(0,[z1,z2,z3,z161,z41,z5]),(0,[z1,z2,z3,z41,z5,z618]),(0,[z13,z893,z2,z3,z4,z5]),(0,[z1017,z1,z2,z3,z4,z5]),(0,[z1018,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z958,z4,z5]),(0,[z73,z0,z67,z2,z4,z5]),(0,[z0,z1,z2,z99,z115,z5]),(0,[z0,z1,z106,z2,z4,z933])],[(0,[z0,z1,z2,z3,z1019,z5]),(0,[z546,z18,z1,z2,z3,z5]),(0,[z18,z83,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z649,z5]),(0,[z353,z1,z3,z41,z4,z5]),(0,[z33,z2,z25,z3,z4,z6]),(0,[z1020,z0,z2,z3,z4,z5]),(0,[z1021,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z1022,z4,z5]),(0,[z0,z25,z3,z4,z5,z206]),(0,[z1023,z1,z2,z3,z4,z5]),(0,[z255,z34,z2,z3,z4,z5])],[(0,[z0,z1,z45,z2,z241,z5]),(0,[z73,z1,z2,z41,z4,z5]),(0,[z1,z2,z3,z294,z4,z493]),(0,[z0,z1,z2,z4,z1024,z5]),(0,[z0,z67,z3,z4,z5,z671]),(0,[z13,z397,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1025,z5]),(0,[z2,z25,z3,z913,z100,z5])],[(0,[z1,z347,z2,z41,z4,z5]),(0,[z1026,z1,z2,z3,z4,z5]),(0,[z0,z2,z3,z82,z4,z132])],[(0,[z30,z2,z3,z4,z448,z5]),(0,[z0,z1027,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z807,z6]),(0,[z1,z2,z3,z4,z1028,z5]),(0,[z0,z1,z2,z3,z772,z5]),(0,[z0,z25,z3,z4,z5,z209]),(0,[z1,z1029,z2,z3,z4,z5])],[(0,[z1,z2,z3,z1030,z4,z5]),(0,[z1,z2,z3,z4,z21,z493]),(0,[z0,z2,z3,z4,z95,z274]),(0,[z0,z2,z3,z1031,z4,z5]),(0,[z101,z0,z2,z3,z442,z5])]],
   [[(0,[z1,z2,z1032,z3,z4,z5]),(0,[z0,z1,z2,z3,z1033,z5]),(0,[z1,z378,z2,z3,z4,z6]),(0,[z0,z2,z25,z3,z263,z5]),(0,[z828,z1,z2,z25,z3,z5]),(0,[z0,z1,z2,z3,z4,z1034]),(0,[z0,z1,z2,z3,z543,z5]),(0,[z2,z3,z4,z1035,z262,z5]),(0,[z0,z1,z2,z117,z4,z933]),(0,[z0,z1036,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z771]),(0,[z93,z13,z0,z2,z325,z5]),(0,[z2,z25,z3,z766,z4,z5]),(0,[z1037,z0,z1,z2,z4,z5]),(0,[z38,z0,z1,z3,z263,z5])],[(0,[z1,z2,z3,z321,z199,z5]),(0,[z1,z525,z3,z329,z4,z5]),(0,[z0,z48,z25,z3,z5,z32]),(0,[z789,z0,z2,z507,z4,z5])],[(0,[z13,z0,z2,z663,z4,z5]),(0,[z0,z1,z2,z3,z1038,z5]),(0,[z1,z1039,z2,z3,z4,z5])],[(0,[z0,z1040,z2,z3,z4,z5]),(0,[z18,z1,z3,z64,z280,z5]),(0,[z18,z1,z2,z3,z408,z5]),(0,[z1,z106,z2,z4,z390,z56])],[(0,[z1,z2,z54,z3,z17,z5]),(0,[z1,z2,z3,z4,z5,z1041]),(0,[z0,z2,z3,z4,z5,z1042]),(0,[z81,z2,z249,z3,z4,z5]),(0,[z1043,z1,z2,z3,z4,z5]),(0,[z738,z1,z2,z3,z483,z5])],[(0,[z0,z1,z1044,z3,z4,z5]),(0,[z0,z1045,z2,z3,z4,z5]),(0,[z0,z438,z2,z3,z581,z5])],[(0,[z1046,z0,z1,z3,z4,z5]),(0,[z13,z2,z90,z41,z4,z5]),(0,[z13,z0,z2,z3,z5,z79]),(0,[z0,z1,z1047,z3,z4,z5])],[(0,[z29,z0,z2,z3,z155,z5]),(0,[z0,z1,z1048,z2,z4,z5]),(0,[z1,z347,z2,z54,z4,z5]),(0,[z9,z1,z3,z4,z5,z110]),(0,[z0,z1,z347,z2,z4,z5]),(0,[z0,z2,z3,z4,z5,z1049]),(0,[z0,z59,z2,z3,z166,z5]),(0,[z13,z0,z2,z4,z608,z5]),(0,[z0,z1,z367,z2,z64,z5]),(0,[z0,z846,z2,z4,z484,z5])],[(0,[z1,z2,z3,z66,z17,z5]),(0,[z81,z2,z3,z4,z5,z258]),(0,[z0,z1,z2,z4,z484,z5]),(0,[z0,z1,z171,z4,z280,z5])],[(0,[z18,z1,z2,z3,z337,z5]),(0,[z0,z1,z2,z486,z4,z5]),(0,[z0,z1,z1050,z3,z4,z5]),(0,[z13,z18,z2,z3,z325,z5]),(0,[z18,z1,z2,z3,z325,z5]),(0,[z18,z1,z670,z2,z3,z5]),(0,[z13,z2,z99,z41,z4,z5]),(0,[z1051,z2,z3,z41,z4,z5]),(0,[z13,z0,z2,z610,z4,z5]),(0,[z13,z0,z556,z2,z4,z5])],[(0,[z0,z2,z3,z1052,z4,z5]),(0,[z20,z2,z25,z3,z4,z21]),(0,[z13,z0,z2,z3,z263,z5]),(1,[z0,z2,z3,z1053,z5]),(0,[z1,z2,z3,z483,z5,z360])],[(0,[z0,z1054,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z354,z5]),(0,[z18,z1,z2,z3,z97,z5]),(0,[z1055,z1,z2,z3,z4,z5]),(0,[z187,z0,z1,z3,z333,z5])],[(0,[z9,z1,z2,z3,z17,z5]),(0,[z573,z1,z2,z3,z4,z5]),(0,[z0,z1056,z2,z3,z4,z5]),(0,[z13,z0,z2,z673,z4,z5]),(0,[z0,z2,z3,z4,z5,z1057]),(0,[z0,z1,z2,z1058,z4,z5]),(1,[z0,z1,z1059,z2,z3]),(0,[z0,z84,z2,z4,z234,z5]),(0,[z0,z2,z3,z4,z1060,z5])],[(0,[z0,z2,z491,z94,z4,z5]),(0,[z187,z0,z78,z3,z4,z5]),(0,[z38,z0,z1,z3,z4,z301])],[(0,[z0,z1,z2,z1061,z4,z5]),(0,[z18,z1,z2,z3,z442,z5]),(0,[z13,z0,z2,z3,z147,z5]),(0,[z250,z91,z2,z3,z92,z5]),(1,[z0,z2,z3,z4,z1062]),(0,[z0,z2,z1063,z3,z4,z5])]],
   [[(0,[z0,z1064,z2,z3,z4,z5]),(0,[z13,z0,z2,z66,z4,z5]),(0,[z101,z2,z3,z41,z4,z5]),(0,[z13,z0,z1065,z3,z4,z5]),(0,[z107,z1,z509,z2,z4,z5]),(0,[z1066,z1,z2,z3,z4,z5]),(0,[z93,z1,z2,z5,z576,z42]),(0,[z839,z509,z2,z3,z4,z5])],[(0,[z13,z0,z698,z2,z4,z5]),(0,[z0,z1,z1067,z3,z4,z5]),(0,[z0,z1,z2,z4,z933,z56])],[(0,[z0,z1,z2,z1068,z4,z5]),(0,[z0,z1,z3,z4,z5,z817]),(0,[z0,z1,z2,z1069,z4,z5]),(0,[z38,z0,z1,z3,z263,z172]),(0,[z93,z450,z1,z2,z5,z42]),(0,[z1070,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z4,z1071,z5]),(0,[z186,z2,z3,z4,z533,z5]),(0,[z2,z3,z41,z4,z5,z342]),(0,[z1,z351,z2,z273,z4,z5])],[(0,[z13,z0,z2,z216,z4,z5]),(0,[z18,z1,z2,z3,z542,z5]),(0,[z13,z0,z2,z8,z4,z5]),(0,[z13,z0,z47,z2,z3,z5]),(0,[z0,z1072,z2,z3,z4,z5]),(0,[z0,z259,z2,z119,z4,z5]),(0,[z0,z24,z3,z64,z412,z5]),(0,[z0,z2,z1073,z3,z4,z5])],[(0,[z0,z1074,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1075]),(0,[z0,z668,z2,z117,z4,z5]),(0,[z0,z1,z2,z3,z1076,z5]),(0,[z0,z1077,z2,z3,z4,z5])],[(0,[z81,z72,z2,z3,z4,z5]),(0,[z1078,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z161,z5]),(0,[z0,z91,z2,z3,z589,z5]),(0,[z101,z0,z2,z3,z4,z5]),(0,[z358,z2,z3,z4,z5,z142])],[(0,[z9,z393,z10,z3,z4,z5]),(0,[z450,z1,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z227,z5]),(0,[z1079,z1,z2,z3,z4,z5]),(0,[z0,z351,z2,z25,z4,z5]),(0,[z1080,z2,z25,z3,z4,z5]),(0,[z1,z27,z28,z183,z4,z5])],[(0,[z29,z1,z2,z279,z4,z5]),(0,[z0,z1,z834,z2,z3,z5]),(0,[z73,z0,z91,z2,z92,z5]),(0,[z0,z1,z2,z115,z117,z5]),(0,[z93,z0,z1,z2,z5,z691])],[(1,[z18,z2,z3,z412,z5]),(0,[z13,z0,z2,z3,z166,z5]),(0,[z13,z0,z22,z2,z4,z5]),(0,[z0,z2,z3,z1081,z4,z5]),(0,[z0,z2,z25,z296,z4,z5]),(0,[z38,z0,z3,z4,z261,z172])],[(0,[z81,z193,z2,z3,z4,z5]),(0,[z18,z2,z3,z454,z4,z5]),(0,[z1,z2,z3,z1082,z4,z5]),(0,[z0,z1,z1083,z2,z3,z5])],[(0,[z0,z1,z1084,z2,z3,z5]),(0,[z19,z1,z2,z139,z4,z5]),(0,[z1,z2,z3,z4,z21,z600]),(0,[z18,z1,z2,z3,z82,z5]),(0,[z1,z2,z3,z4,z1085,z5]),(0,[z13,z0,z2,z680,z4,z5]),(0,[z0,z1,z2,z1086,z4,z5]),(0,[z0,z2,z1087,z99,z4,z5]),(0,[z0,z1,z39,z210,z4,z5]),(0,[z1,z1088,z2,z3,z4,z5]),(0,[z101,z0,z106,z2,z4,z5])],[(0,[z1,z2,z175,z41,z4,z5]),(0,[z2,z1089,z3,z41,z4,z5]),(0,[z213,z0,z351,z2,z4,z5]),(0,[z1090,z1,z2,z3,z4,z5])],[(0,[z29,z7,z2,z3,z4,z5]),(0,[z168,z0,z3,z4,z636,z5]),(0,[z303,z2,z25,z3,z4,z5]),(0,[z1091,z1,z2,z3,z4,z5]),(0,[z0,z259,z24,z3,z64,z5]),(0,[z0,z84,z188,z3,z4,z5]),(0,[z0,z84,z367,z2,z4,z5])],[(0,[z31,z1,z2,z3,z5,z502]),(0,[z1,z2,z3,z4,z5,z1092]),(0,[z488,z0,z347,z2,z4,z5]),(0,[z0,z2,z25,z4,z174,z5]),(0,[z0,z1,z2,z507,z4,z5]),(0,[z1093,z1,z2,z3,z4,z5])],[(0,[z53,z270,z1,z2,z3,z5]),(0,[z0,z1,z2,z117,z4,z70]),(0,[z18,z1,z2,z3,z115,z5]),(1,[z1,z2,z3,z1085,z5]),(0,[z18,z2,z25,z3,z76,z5]),(0,[z524,z13,z0,z2,z4,z5]),(0,[z13,z0,z2,z4,z262,z5]),(0,[z0,z2,z3,z4,z262,z5]),(0,[z2,z25,z3,z4,z5,z360]),(0,[z0,z2,z3,z4,z95,z1062]),(0,[z0,z1,z3,z64,z5,z737]),(0,[z0,z1,z24,z3,z408,z5]),(0,[z0,z2,z3,z1094,z4,z5])]],
   [[(0,[z488,z0,z2,z486,z4,z5]),(0,[z0,z2,z25,z119,z4,z5]),(0,[z1036,z202,z2,z3,z4,z5])],[(0,[z0,z45,z2,z25,z4,z5]),(0,[z0,z1095,z2,z3,z4,z5]),(0,[z93,z13,z18,z1,z2,z5]),(0,[z0,z334,z2,z25,z4,z5]),(0,[z101,z0,z2,z3,z235,z5])],[(0,[z0,z1,z2,z1096,z4,z5]),(0,[z0,z2,z78,z3,z333,z5]),(0,[z0,z2,z3,z445,z4,z5]),(0,[z13,z0,z2,z445,z4,z5]),(0,[z1,z2,z3,z1097,z333,z5]),(0,[z573,z1,z2,z3,z543,z5]),(0,[z0,z1,z248,z507,z4,z5])],[(0,[z16,z1,z2,z279,z4,z5]),(0,[z0,z1098,z2,z3,z4,z5]),(0,[z880,z1,z2,z41,z4,z5]),(0,[z0,z1,z1099,z2,z4,z5])],[(0,[z0,z2,z25,z3,z5,z170]),(0,[z13,z0,z2,z692,z4,z5]),(0,[z0,z77,z3,z4,z5,z197]),(0,[z13,z0,z2,z296,z4,z5]),(0,[z0,z59,z2,z3,z44,z5]),(0,[z0,z1,z48,z3,z5,z290])],[(0,[z16,z2,z3,z4,z533,z5]),(0,[z18,z1,z2,z377,z3,z5]),(0,[z0,z1100,z2,z3,z4,z5]),(0,[z880,z0,z2,z4,z533,z5]),(0,[z0,z1,z2,z3,z5,z1101]),(0,[z13,z81,z2,z25,z4,z5]),(0,[z0,z1,z28,z1011,z4,z5]),(0,[z101,z2,z3,z4,z5,z390])],[(0,[z18,z1,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z443,z5]),(0,[z393,z2,z3,z4,z21,z5]),(0,[z0,z1,z2,z1102,z4,z5]),(0,[z1103,z0,z2,z96,z4,z5])],[(0,[z1104,z0,z2,z3,z4,z5]),(0,[z0,z1,z1105,z2,z3,z5]),(0,[z33,z13,z2,z120,z4,z5]),(0,[z13,z18,z2,z3,z43,z5]),(0,[z0,z619,z2,z3,z123,z5]),(0,[z1000,z2,z3,z445,z4,z5]),(0,[z0,z1,z2,z3,z43,z116])],[(0,[z0,z1,z2,z279,z4,z5]),(0,[z270,z29,z1,z2,z3,z5]),(0,[z40,z1,z2,z148,z4,z5]),(0,[z93,z13,z18,z2,z4,z5]),(0,[z1106,z2,z25,z3,z4,z5]),(0,[z213,z0,z2,z3,z333,z5]),(0,[z0,z1107,z2,z3,z4,z5]),(0,[z0,z84,z2,z3,z43,z5])],[(0,[z1,z47,z2,z3,z41,z5]),(0,[z159,z2,z3,z41,z4,z5]),(0,[z0,z2,z3,z4,z5,z771]),(0,[z13,z0,z2,z25,z4,z5]),(0,[z1108,z0,z2,z3,z4,z5]),(0,[z13,z0,z268,z2,z4,z5]),(0,[z222,z1,z2,z3,z147,z5]),(0,[z1,z2,z3,z864,z147,z5]),(0,[z598,z2,z3,z4,z5,z360]),(0,[z93,z0,z1,z2,z192,z5])],[(0,[z0,z1,z2,z3,z1109,z5]),(0,[z1110,z1,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z412,z5]),(0,[z1,z2,z1111,z41,z4,z5]),(0,[z0,z223,z2,z25,z3,z5]),(0,[z991,z0,z2,z171,z4,z5])],[(0,[z9,z1,z218,z3,z4,z5]),(0,[z1,z45,z2,z4,z21,z5]),(0,[z0,z1,z2,z3,z1112,z5]),(0,[z1,z1113,z2,z3,z4,z5]),(0,[z1114,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z1115,z4,z5])],[(0,[z1,z2,z96,z41,z4,z5]),(0,[z13,z0,z2,z3,z1116,z5]),(0,[z2,z25,z3,z4,z5,z865]),(0,[z101,z0,z28,z2,z4,z5])],[(0,[z63,z1,z2,z3,z41,z5]),(0,[z0,z1,z784,z3,z4,z5]),(0,[z38,z18,z1,z3,z4,z172]),(0,[z18,z1,z2,z3,z452,z5]),(0,[z353,z0,z1,z3,z161,z5]),(0,[z0,z1,z2,z3,z1117,z5]),(0,[z1118,z1,z2,z3,z4,z5]),(0,[z942,z1,z2,z3,z543,z5]),(0,[z0,z1,z2,z483,z484,z5])],[(0,[z13,z0,z2,z423,z4,z5]),(0,[z30,z98,z2,z3,z4,z5]),(0,[z13,z0,z2,z11,z4,z5]),(0,[z2,z3,z160,z100,z4,z5]),(0,[z18,z1,z2,z3,z594,z5]),(0,[z2,z25,z3,z869,z4,z5]),(0,[z34,z2,z3,z41,z4,z5]),(0,[z2,z3,z41,z4,z262,z5]),(0,[z2,z25,z3,z4,z448,z5]),(0,[z0,z1,z3,z4,z280,z311]),(0,[z0,z2,z3,z1119,z4,z5]),(0,[z255,z1,z2,z3,z5,z32])],[(0,[z0,z1120,z2,z3,z4,z5]),(0,[z1,z2,z3,z41,z147,z5]),(0,[z1121,z1,z2,z3,z5,z79]),(0,[z13,z0,z3,z4,z5,z206]),(0,[z929,z1,z2,z3,z4,z5]),(0,[z1122,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z77,z282,z3,z4,z5]),(0,[z19,z1,z2,z11,z4,z5]),(0,[z0,z1123,z2,z3,z4,z5]),(0,[z0,z2,z3,z490,z92,z5])],[(0,[z13,z2,z66,z41,z4,z5]),(0,[z0,z1124,z2,z3,z4,z5]),(0,[z13,z18,z2,z117,z4,z5]),(0,[z18,z1,z2,z3,z235,z5]),(0,[z0,z1,z2,z1125,z4,z5]),(0,[z31,z1,z2,z3,z448,z5]),(0,[z835,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z1126]),(0,[z0,z396,z2,z96,z4,z5]),(0,[z93,z0,z1,z2,z5,z42])],[(0,[z0,z1,z2,z1127,z4,z5]),(0,[z13,z0,z307,z2,z4,z5]),(0,[z13,z0,z3,z4,z5,z209])],[(0,[z0,z1,z2,z3,z1128,z5]),(0,[z18,z1,z2,z3,z394,z5]),(0,[z229,z2,z78,z3,z4,z5]),(0,[z0,z179,z49,z2,z25,z3]),(0,[z0,z1,z2,z3,z483,z5]),(0,[z0,z1,z2,z507,z543,z5])],[(0,[z0,z1,z1129,z2,z3,z5]),(0,[z0,z2,z1130,z3,z4,z5]),(0,[z13,z18,z2,z298,z4,z5]),(0,[z0,z1,z2,z3,z1131,z5]),(0,[z0,z1,z2,z3,z1132,z5]),(0,[z1,z2,z3,z1133,z4,z5]),(0,[z0,z137,z2,z3,z4,z1062]),(0,[z38,z440,z1,z3,z4,z5]),(0,[z93,z0,z2,z5,z342,z42]),(0,[z101,z0,z106,z2,z4,z56])],[(0,[z270,z0,z107,z1,z2,z5]),(0,[z40,z1,z2,z704,z4,z5]),(0,[z18,z1,z49,z2,z3,z5]),(0,[z18,z438,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z1134,z5]),(0,[z0,z1,z2,z3,z1135,z5]),(0,[z38,z13,z0,z3,z4,z172])],[(0,[z0,z1,z1136,z3,z4,z5]),(0,[z19,z1,z318,z2,z4,z5]),(0,[z19,z1,z402,z2,z4,z5]),(0,[z1,z2,z3,z4,z1137,z5]),(0,[z1138,z1,z2,z3,z4,z5]),(0,[z0,z107,z2,z283,z4,z5])],[(0,[z18,z1,z416,z2,z3,z5]),(0,[z13,z1,z183,z2,z4,z5]),(0,[z0,z137,z2,z3,z4,z95]),(0,[z0,z1,z2,z1139,z4,z5]),(0,[z0,z1,z2,z35,z105,z5])],[(0,[z1,z2,z3,z100,z4,z5]),(0,[z0,z1,z2,z3,z1140,z5]),(0,[z18,z1,z61,z2,z4,z5]),(0,[z2,z3,z41,z4,z5,z771]),(0,[z0,z1,z2,z3,z5,z1141]),(0,[z1,z2,z3,z4,z5,z1142]),(0,[z13,z0,z2,z3,z1143,z5])],[(0,[z1144,z1,z2,z3,z4,z5]),(0,[z118,z2,z78,z3,z4,z5]),(0,[z13,z250,z2,z3,z4,z5]),(0,[z1145,z1,z2,z3,z115,z5]),(0,[z372,z2,z3,z4,z5,z576])],[(0,[z0,z1,z2,z3,z1146,z5]),(0,[z0,z1,z2,z1147,z4,z5]),(0,[z461,z1,z2,z120,z4,z5]),(0,[z18,z2,z25,z3,z92,z5]),(0,[z1148,z1,z2,z3,z4,z5]),(0,[z0,z1,z223,z2,z486,z5]),(0,[z1149,z1,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z5,z1150]),(0,[z0,z1,z1151,z2,z3,z5])],[(0,[z30,z0,z2,z3,z155,z5]),(0,[z18,z1,z2,z3,z43,z545]),(0,[z0,z1,z2,z1111,z4,z5])],[(0,[z1,z669,z2,z3,z41,z5]),(0,[z18,z2,z898,z3,z4,z5]),(0,[z18,z1,z2,z3,z177,z5]),(1,[z880,z0,z2,z4,z5]),(0,[z0,z27,z414,z28,z4,z5])],[(0,[z598,z0,z2,z4,z484,z5]),(0,[z1,z2,z3,z4,z1152,z5]),(0,[z397,z1,z179,z49,z2,z3])],[(0,[z9,z1,z282,z3,z4,z5]),(0,[z0,z1,z2,z3,z1153,z5]),(0,[z0,z1154,z2,z3,z4,z5]),(0,[z314,z0,z2,z3,z4,z475]),(0,[z13,z440,z2,z3,z4,z5]),(0,[z0,z334,z2,z4,z92,z5]),(0,[z187,z1,z3,z4,z5,z433]),(0,[z0,z1,z2,z3,z1155,z5]),(0,[z1156,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z21,z634]),(0,[z53,z1,z784,z3,z4,z5]),(0,[z18,z2,z3,z4,z5,z342]),(0,[z1157,z2,z3,z41,z4,z5]),(0,[z1,z872,z3,z41,z4,z5]),(0,[z1158,z0,z1,z2,z4,z5]),(0,[z13,z0,z1159,z3,z4,z5]),(0,[z1160,z202,z2,z3,z4,z5])]],
   [[(0,[z0,z16,z2,z175,z4,z5]),(0,[z18,z2,z491,z3,z4,z5]),(0,[z1145,z1,z2,z3,z4,z5]),(0,[z1,z248,z3,z41,z4,z5]),(0,[z13,z0,z2,z3,z1161,z5]),(0,[z73,z0,z2,z25,z4,z5]),(0,[z739,z1,z2,z3,z4,z5]),(0,[z0,z1,z367,z2,z5,z32]),(0,[z573,z1,z2,z507,z4,z5])],[(0,[z0,z1,z2,z3,z155,z5]),(0,[z13,z0,z2,z4,z660,z5]),(0,[z186,z2,z3,z294,z4,z5]),(0,[z1,z2,z3,z115,z41,z5]),(0,[z1162,z1,z2,z3,z4,z5]),(0,[z255,z2,z25,z3,z4,z5]),(0,[z0,z2,z1163,z3,z4,z5]),(0,[z1,z1164,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1165])],[(0,[z18,z1,z223,z2,z3,z5]),(0,[z13,z118,z2,z3,z4,z5]),(0,[z828,z0,z1,z2,z3,z5]),(0,[z250,z2,z25,z3,z4,z5]),(0,[z141,z1,z2,z3,z43,z5]),(0,[z0,z2,z1063,z507,z4,z5]),(0,[z1166,z1,z2,z3,z4,z5])],[(0,[z0,z2,z3,z1167,z4,z5]),(0,[z1,z24,z3,z64,z41,z5]),(0,[z0,z2,z25,z4,z234,z5])],[(0,[z436,z1,z2,z3,z4,z5]),(0,[z477,z1,z2,z66,z4,z5]),(0,[z18,z1,z106,z2,z4,z56]),(0,[z186,z2,z3,z4,z21,z5]),(0,[z0,z1,z1011,z39,z4,z5])],[(0,[z1,z2,z3,z5,z770,z32]),(0,[z13,z0,z2,z87,z4,z5]),(0,[z1157,z0,z2,z3,z4,z5]),(0,[z353,z13,z0,z3,z4,z5]),(0,[z13,z481,z2,z3,z4,z5]),(0,[z0,z1,z1168,z3,z4,z5]),(0,[z0,z2,z3,z4,z1062,z132]),(0,[z1,z1169,z2,z3,z4,z5])],[(0,[z93,z18,z107,z1,z2,z5]),(0,[z2,z25,z3,z4,z5,z576]),(0,[z0,z2,z3,z4,z5,z1170]),(0,[z0,z1,z2,z3,z5,z1171]),(0,[z1172,z1,z2,z3,z4,z5]),(0,[z481,z1,z2,z35,z105,z5])],[(0,[z18,z1,z2,z3,z17,z5]),(0,[z18,z2,z25,z35,z3,z5]),(0,[z18,z1,z48,z3,z5,z32]),(0,[z0,z2,z3,z1173,z4,z5])],[(0,[z187,z1,z3,z41,z4,z5]),(0,[z0,z2,z3,z4,z5,z1174]),(0,[z1,z2,z1175,z3,z4,z5]),(0,[z0,z1,z248,z99,z4,z5])],[(0,[z0,z1,z2,z3,z1176,z5]),(0,[z38,z0,z1,z3,z4,z382]),(0,[z2,z3,z41,z4,z5,z264]),(0,[z0,z77,z351,z2,z4,z5]),(0,[z0,z1,z2,z3,z1177,z5]),(0,[z0,z1,z2,z3,z1178,z5])],[(0,[z40,z1,z45,z2,z4,z5]),(0,[z18,z1,z2,z3,z43,z65]),(0,[z0,z1,z2,z3,z1179,z5]),(0,[z93,z144,z1,z2,z3,z5])],[(0,[z488,z2,z54,z3,z4,z5]),(0,[z168,z73,z0,z2,z4,z5]),(0,[z0,z1,z188,z3,z64,z5])],[(0,[z9,z1,z347,z2,z4,z5]),(0,[z1,z2,z120,z4,z5,z130]),(0,[z0,z2,z3,z4,z5,z1180]),(0,[z1181,z2,z3,z283,z4,z5])],[(0,[z0,z668,z2,z3,z4,z5]),(0,[z0,z965,z2,z3,z4,z5]),(0,[z775,z1,z2,z3,z4,z5]),(0,[z2,z3,z718,z41,z4,z5]),(0,[z1182,z1,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1183]),(0,[z0,z1,z432,z3,z5,z32]),(0,[z1,z2,z3,z1184,z4,z5])],[(0,[z0,z1,z2,z3,z1185,z5]),(0,[z89,z1,z276,z3,z4,z5]),(0,[z0,z1,z1186,z3,z4,z5]),(0,[z1187,z2,z3,z41,z4,z5]),(0,[z93,z13,z0,z2,z542,z5]),(0,[z0,z59,z2,z3,z1053,z5]),(0,[z213,z0,z47,z2,z3,z132]),(0,[z2,z3,z806,z454,z4,z5])],[(0,[z488,z2,z3,z66,z4,z5]),(0,[z561,z13,z2,z66,z4,z5]),(0,[z18,z1,z2,z3,z5,z485]),(0,[z18,z1,z2,z366,z3,z5]),(0,[z81,z2,z25,z3,z4,z5]),(0,[z0,z1,z1011,z99,z4,z5])]],
   [[(0,[z29,z2,z3,z100,z4,z5]),(0,[z1188,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z1189,z5]),(0,[z1,z2,z41,z4,z174,z5]),(0,[z33,z1,z2,z3,z4,z807]),(0,[z353,z0,z3,z4,z5,z264]),(0,[z0,z2,z78,z3,z166,z5]),(0,[z0,z1,z1190,z3,z4,z5]),(0,[z0,z1,z2,z1191,z4,z5])],[(0,[z18,z1,z2,z3,z257,z5]),(0,[z18,z2,z25,z3,z64,z5]),(0,[z13,z0,z2,z376,z4,z5]),(0,[z141,z59,z2,z3,z123,z5]),(0,[z1192,z1,z2,z3,z4,z5]),(0,[z0,z1193,z2,z3,z4,z5]),(0,[z358,z1,z2,z3,z64,z5]),(0,[z0,z159,z26,z2,z117,z4])],[(0,[z0,z668,z106,z2,z4,z5]),(0,[z1,z2,z3,z1194,z4,z5]),(0,[z131,z2,z25,z3,z4,z5]),(0,[z0,z259,z2,z3,z43,z5])],[(0,[z0,z1,z2,z1195,z4,z5]),(0,[z1,z2,z3,z199,z4,z5]),(0,[z270,z1,z2,z3,z5,z6]),(0,[z0,z2,z3,z263,z5,z261])],[(0,[z33,z1,z2,z3,z4,z535]),(0,[z18,z449,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1196]),(0,[z1,z202,z2,z3,z4,z5]),(0,[z13,z440,z28,z2,z4,z5]),(0,[z1197,z1,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z206,z355]),(0,[z0,z367,z2,z4,z5,z142])],[(0,[z0,z1,z1198,z2,z4,z5]),(0,[z790,z0,z1,z3,z4,z5]),(0,[z0,z77,z2,z3,z333,z5]),(0,[z13,z0,z2,z4,z675,z5]),(0,[z0,z414,z2,z3,z147,z5]),(0,[z1,z248,z3,z4,z5,z390]),(0,[z833,z0,z1,z2,z4,z5])],[(0,[z29,z2,z3,z160,z4,z5]),(0,[z18,z1,z2,z3,z667,z5]),(0,[z18,z185,z2,z3,z4,z5]),(0,[z0,z1,z223,z3,z5,z125]),(0,[z0,z1,z351,z2,z4,z5]),(0,[z13,z0,z2,z127,z4,z5]),(0,[z0,z91,z2,z3,z5,z584]),(0,[z1,z47,z2,z3,z5,z433]),(0,[z0,z1,z2,z1199,z4,z5]),(0,[z641,z2,z3,z4,z5,z55])],[(0,[z13,z18,z2,z3,z542,z5]),(0,[z13,z0,z27,z28,z4,z5]),(0,[z0,z106,z2,z25,z4,z56]),(0,[z0,z1,z2,z117,z4,z195]),(0,[z0,z1,z28,z4,z5,z15]),(0,[z1,z2,z4,z484,z5,z360])],[(0,[z440,z1,z2,z3,z4,z5]),(0,[z1,z10,z784,z3,z4,z5]),(0,[z18,z1,z276,z3,z64,z5]),(0,[z0,z2,z3,z4,z1053,z5])],[(0,[z18,z137,z2,z3,z92,z5]),(0,[z13,z131,z2,z3,z4,z5]),(0,[z81,z2,z3,z4,z95,z5]),(0,[z0,z2,z3,z774,z4,z5]),(0,[z1200,z1,z2,z3,z4,z5])],[(0,[z0,z34,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z360,z261]),(0,[z0,z1,z1201,z2,z4,z5]),(0,[z641,z1,z2,z117,z4,z5]),(0,[z641,z1,z2,z3,z235,z5]),(0,[z84,z2,z3,z4,z5,z355])],[(0,[z0,z2,z25,z3,z321,z5]),(0,[z0,z2,z3,z1202,z4,z5]),(0,[z0,z2,z3,z1203,z4,z5]),(0,[z0,z83,z2,z3,z147,z5]),(0,[z93,z0,z1,z2,z5,z742]),(0,[z0,z248,z3,z4,z5,z55]),(0,[z1204,z1,z2,z3,z442,z5]),(0,[z0,z1,z2,z1205,z4,z5])],[(1,[z1206,z2,z3,z4,z5]),(0,[z13,z0,z2,z139,z4,z5]),(0,[z0,z1207,z2,z3,z4,z5]),(0,[z13,z0,z2,z140,z4,z5]),(0,[z0,z1208,z2,z3,z4,z5]),(0,[z573,z1,z2,z3,z581,z5]),(0,[z598,z0,z2,z171,z4,z5]),(0,[z1,z2,z3,z4,z5,z1209])],[(0,[z18,z1,z2,z3,z427,z5]),(0,[z93,z18,z1,z2,z298,z5]),(0,[z18,z1,z2,z3,z505,z5]),(0,[z0,z2,z3,z4,z5,z142]),(0,[z0,z2,z3,z4,z5,z1210]),(0,[z101,z0,z248,z3,z4,z5])],[(0,[z30,z16,z2,z3,z4,z5]),(0,[z0,z1,z1211,z3,z4,z5]),(0,[z1,z2,z171,z41,z4,z5]),(0,[z13,z0,z2,z4,z5,z682]),(0,[z0,z152,z444,z3,z4,z5]),(0,[z2,z25,z3,z4,z5,z502]),(0,[z73,z1,z2,z4,z448,z5]),(0,[z0,z2,z3,z4,z1212,z5]),(0,[z1213,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z442,z5,z306]),(0,[z0,z2,z1214,z3,z4,z5])],[(0,[z0,z1,z2,z1215,z4,z5]),(0,[z13,z222,z2,z3,z4,z5])]],
   [[(0,[z1,z291,z54,z3,z4,z5]),(0,[z18,z971,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1216]),(0,[z0,z98,z2,z3,z123,z5]),(0,[z2,z3,z283,z41,z4,z5]),(0,[z0,z2,z3,z1217,z4,z5]),(0,[z1,z2,z3,z4,z21,z807]),(1,[z0,z719,z3,z4,z5]),(0,[z0,z1,z2,z1218,z4,z5]),(0,[z93,z13,z0,z2,z4,z5]),(0,[z13,z0,z2,z100,z4,z5]),(0,[z13,z0,z2,z148,z4,z5]),(0,[z0,z52,z2,z3,z4,z5]),(0,[z0,z1,z49,z2,z3,z46]),(0,[z1,z1219,z2,z3,z4,z5]),(0,[z0,z1,z2,z1220,z4,z5])],[(0,[z16,z2,z3,z160,z4,z5]),(0,[z1,z1221,z2,z3,z4,z5])],[(0,[z18,z1,z2,z150,z4,z5]),(0,[z0,z1,z2,z3,z333,z5]),(0,[z0,z2,z3,z333,z454,z5]),(0,[z0,z1222,z2,z3,z4,z5])],[(0,[z30,z16,z2,z175,z4,z5]),(0,[z0,z668,z28,z2,z4,z5]),(0,[z0,z1,z1223,z2,z4,z5]),(0,[z0,z1,z2,z1224,z4,z5]),(0,[z0,z1225,z2,z3,z4,z5])],[(0,[z0,z793,z2,z3,z4,z5]),(0,[z828,z1,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z342,z576]),(0,[z0,z1,z2,z43,z234,z65])],[(0,[z0,z1226,z1,z2,z3,z5]),(0,[z18,z2,z3,z4,z533,z5]),(0,[z0,z1,z1227,z3,z4,z5]),(0,[z1228,z2,z3,z41,z4,z5]),(0,[z641,z1,z28,z2,z4,z5]),(0,[z0,z1,z2,z1229,z4,z5]),(0,[z0,z61,z34,z2,z4,z5]),(0,[z0,z52,z106,z2,z4,z5])],[(0,[z0,z2,z3,z160,z4,z5]),(0,[z13,z0,z2,z160,z4,z5]),(0,[z1,z2,z1230,z3,z4,z5]),(0,[z229,z77,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z95,z479]),(0,[z50,z396,z2,z3,z4,z5]),(0,[z0,z2,z1231,z96,z4,z5]),(0,[z358,z84,z2,z3,z4,z5])],[(0,[z0,z72,z2,z3,z4,z5]),(0,[z88,z2,z3,z41,z4,z5]),(0,[z18,z77,z67,z3,z4,z5]),(0,[z0,z1232,z2,z3,z4,z5]),(0,[z598,z0,z2,z3,z483,z5]),(0,[z1,z2,z3,z43,z355,z65])],[(0,[z0,z1,z2,z3,z241,z5]),(0,[z13,z0,z39,z99,z4,z5]),(0,[z73,z0,z1,z2,z4,z5])],[(0,[z13,z18,z2,z3,z4,z5]),(0,[z2,z273,z25,z3,z4,z5]),(0,[z0,z2,z3,z1233,z4,z5])],[(0,[z0,z1,z1234,z2,z4,z5]),(0,[z0,z1,z2,z1235,z4,z5]),(0,[z1,z2,z3,z41,z1085,z5]),(0,[z1,z2,z3,z41,z5,z79]),(0,[z1236,z1,z2,z3,z4,z5]),(0,[z93,z13,z0,z2,z105,z5]),(0,[z0,z84,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1237])],[(0,[z13,z2,z54,z120,z4,z5]),(0,[z1,z2,z35,z3,z1238,z5]),(0,[z13,z0,z297,z2,z4,z5]),(0,[z0,z52,z2,z117,z4,z5])],[(0,[z0,z1,z2,z3,z5,z1239]),(0,[z2,z3,z41,z4,z5,z142]),(0,[z0,z77,z462,z3,z4,z5]),(0,[z0,z2,z3,z166,z95,z5]),(0,[z13,z0,z28,z239,z4,z5]),(0,[z13,z0,z2,z4,z174,z5]),(0,[z93,z0,z372,z2,z5,z42])],[(0,[z88,z0,z2,z3,z4,z5]),(0,[z18,z1,z248,z3,z4,z5]),(0,[z397,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z704,z4,z5]),(0,[z0,z91,z2,z3,z92,z5]),(0,[z0,z1240,z2,z3,z4,z5]),(0,[z0,z1,z2,z507,z581,z5])],[(0,[z18,z1,z2,z175,z4,z5]),(0,[z0,z1,z2,z3,z1241,z5]),(0,[z0,z1,z575,z99,z4,z5]),(0,[z13,z18,z106,z2,z4,z5]),(0,[z1242,z1,z2,z3,z4,z5]),(0,[z1243,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z119,z4,z5]),(0,[z0,z1,z2,z96,z4,z5]),(0,[z1,z2,z171,z4,z5,z360]),(0,[z0,z106,z2,z4,z55,z56])],[(0,[z0,z1244,z2,z3,z4,z5]),(0,[z1245,z18,z2,z3,z4,z5]),(0,[z0,z59,z334,z2,z4,z5]),(0,[z101,z0,z2,z99,z4,z5]),(0,[z50,z438,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1246])]],
   [[(0,[z0,z1,z2,z1247,z4,z5]),(0,[z0,z719,z78,z3,z4,z5]),(0,[z0,z1,z2,z3,z877,z5]),(0,[z0,z1,z2,z721,z4,z5]),(0,[z0,z59,z2,z3,z454,z5]),(0,[z1,z2,z3,z4,z5,z1248]),(0,[z0,z2,z3,z4,z1249,z5])],[(0,[z0,z1,z1250,z2,z4,z5]),(0,[z9,z1,z784,z3,z4,z5]),(0,[z0,z1251,z2,z3,z4,z5]),(0,[z0,z67,z3,z60,z4,z5]),(0,[z1,z2,z3,z780,z166,z5]),(0,[z0,z1,z2,z3,z881,z5]),(0,[z222,z1,z27,z28,z4,z5])],[(0,[z0,z1,z2,z3,z1252,z5]),(0,[z13,z0,z2,z3,z5,z170]),(0,[z1204,z1,z2,z3,z4,z5]),(0,[z0,z1,z1253,z3,z4,z5]),(0,[z118,z1,z2,z150,z4,z5]),(0,[z0,z24,z25,z3,z64,z5]),(0,[z509,z2,z25,z3,z4,z5]),(0,[z1,z2,z3,z1254,z4,z5])],[(0,[z229,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z366,z4,z5]),(0,[z0,z1255,z2,z3,z4,z5]),(0,[z450,z372,z2,z3,z4,z5]),(0,[z450,z2,z3,z4,z5,z342])],[(0,[z0,z1,z2,z1256,z4,z5]),(0,[z0,z1,z1257,z2,z4,z5]),(0,[z0,z1,z48,z3,z177,z5]),(0,[z1258,z1,z2,z3,z4,z5]),(0,[z1259,z1,z2,z3,z4,z5]),(0,[z1260,z0,z2,z3,z4,z5])],[(0,[z93,z18,z1,z2,z128,z5]),(0,[z18,z1,z2,z3,z581,z5]),(0,[z1,z2,z41,z4,z234,z5]),(0,[z1,z2,z3,z4,z1261,z5]),(0,[z1262,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z43,z41,z65]),(0,[z0,z1,z3,z4,z5,z306]),(0,[z0,z52,z28,z2,z4,z5]),(0,[z0,z1263,z2,z3,z4,z5])],[(0,[z0,z1,z3,z4,z280,z316]),(0,[z13,z0,z318,z2,z4,z5]),(0,[z13,z0,z402,z2,z4,z5]),(0,[z18,z1,z439,z2,z3,z5]),(0,[z1,z2,z507,z41,z4,z5]),(0,[z13,z0,z24,z3,z64,z5]),(0,[z0,z1,z2,z3,z43,z362]),(0,[z764,z0,z1,z2,z3,z5])],[(0,[z40,z393,z2,z3,z4,z5]),(0,[z13,z18,z49,z2,z3,z5]),(0,[z18,z1,z2,z3,z5,z532]),(0,[z0,z1,z1264,z2,z4,z5])],[(0,[z118,z1,z2,z3,z4,z5]),(0,[z1,z39,z99,z41,z4,z5]),(0,[z0,z1,z2,z1265,z4,z5]),(0,[z0,z84,z49,z2,z3,z5])],[(0,[z215,z0,z2,z25,z4,z5]),(1,[z73,z18,z1,z2,z5]),(0,[z52,z2,z3,z41,z4,z5]),(0,[z0,z961,z2,z3,z4,z5]),(0,[z1266,z13,z2,z3,z4,z5]),(0,[z828,z2,z25,z3,z100,z5]),(0,[z0,z1,z22,z39,z4,z5]),(0,[z1267,z0,z2,z119,z4,z5])],[(0,[z0,z1,z2,z3,z1268,z5]),(0,[z13,z2,z117,z41,z4,z5]),(0,[z1,z208,z3,z4,z5,z485]),(0,[z1269,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z90,z4,z5]),(0,[z183,z2,z25,z3,z4,z5]),(0,[z0,z109,z2,z3,z554,z4]),(0,[z641,z1,z2,z3,z442,z5])],[(0,[z0,z1,z3,z4,z5,z125]),(0,[z2,z25,z3,z4,z5,z771]),(0,[z882,z1,z2,z3,z4,z5]),(0,[z1,z1270,z2,z3,z4,z5])],[(0,[z18,z1,z2,z3,z538,z5]),(0,[z228,z0,z579,z3,z4,z5]),(0,[z0,z107,z2,z721,z4,z5]),(0,[z0,z2,z3,z1271,z4,z5]),(0,[z0,z438,z2,z96,z4,z5]),(0,[z756,z2,z3,z199,z4,z5])],[(0,[z18,z2,z78,z3,z123,z5]),(0,[z18,z1,z2,z3,z543,z5]),(0,[z0,z2,z1272,z3,z4,z5]),(0,[z504,z461,z2,z3,z4,z5])],[(0,[z30,z16,z2,z3,z17,z5]),(0,[z13,z18,z28,z2,z4,z5]),(0,[z0,z1273,z2,z3,z4,z5]),(0,[z1,z48,z3,z5,z502,z32]),(0,[z0,z1,z345,z3,z64,z5]),(0,[z1,z2,z3,z4,z5,z1274])]],
   [[(0,[z40,z1,z2,z516,z4,z5]),(0,[z168,z18,z2,z3,z92,z5]),(0,[z353,z18,z1,z3,z4,z5]),(0,[z13,z0,z334,z2,z4,z5])],[(0,[z18,z1,z2,z3,z41,z5]),(0,[z13,z18,z2,z3,z41,z5]),(0,[z1,z2,z3,z5,z1142,z79])],[(0,[z0,z2,z491,z3,z241,z5]),(0,[z13,z0,z45,z2,z4,z5]),(0,[z0,z2,z1275,z94,z4,z5]),(0,[z18,z372,z2,z3,z4,z5]),(0,[z1,z2,z3,z235,z41,z5]),(0,[z13,z0,z2,z1087,z4,z5]),(0,[z0,z2,z3,z1087,z4,z5]),(0,[z0,z2,z1276,z3,z4,z5]),(0,[z0,z372,z2,z105,z4,z5]),(0,[z0,z1,z179,z1059,z2,z3])],[(0,[z30,z2,z3,z100,z4,z5]),(0,[z1,z2,z3,z4,z5,z1277]),(0,[z13,z18,z2,z128,z4,z5]),(0,[z33,z1,z347,z2,z4,z5]),(0,[z13,z0,z2,z210,z4,z5]),(0,[z0,z1,z188,z3,z5,z32]),(0,[z1278,z1,z2,z3,z4,z5])],[(0,[z141,z1,z2,z3,z4,z5]),(0,[z18,z1,z1044,z3,z4,z5]),(0,[z18,z1,z2,z586,z3,z5]),(0,[z546,z13,z2,z41,z4,z5])],[(0,[z1,z2,z3,z241,z41,z5]),(0,[z0,z1279,z2,z3,z4,z5])],[(0,[z18,z2,z3,z4,z5,z1049]),(0,[z18,z1,z347,z2,z4,z5]),(0,[z81,z2,z3,z424,z4,z5]),(0,[z222,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z147,z5]),(0,[z0,z1,z2,z3,z1280,z5]),(0,[z255,z1,z2,z119,z4,z5]),(0,[z0,z1281,z2,z3,z4,z5]),(0,[z1,z2,z3,z801,z4,z5]),(0,[z0,z1282,z2,z3,z4,z5]),(0,[z2,z3,z1283,z283,z4,z5])],[(0,[z33,z1,z2,z3,z17,z5]),(0,[z331,z1,z2,z298,z4,z5]),(0,[z73,z18,z1,z2,z3,z5]),(0,[z18,z1,z2,z4,z484,z5]),(0,[z0,z1,z1065,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1284,z5]),(0,[z18,z1,z2,z486,z4,z5]),(0,[z0,z1285,z2,z3,z4,z5]),(0,[z187,z0,z1,z296,z4,z5]),(0,[z0,z1286,z2,z3,z4,z5])],[(0,[z93,z13,z18,z2,z3,z5]),(0,[z18,z2,z25,z3,z5,z32]),(0,[z13,z1,z2,z100,z4,z5]),(0,[z0,z2,z25,z3,z442,z5]),(0,[z0,z2,z3,z4,z5,z1287]),(0,[z358,z1,z2,z3,z5,z32]),(0,[z1148,z1,z2,z3,z581,z5])],[(0,[z1288,z0,z2,z3,z4,z5])],[(0,[z18,z270,z1,z2,z3,z5]),(0,[z353,z488,z0,z3,z4,z5]),(0,[z928,z0,z1,z3,z4,z5]),(0,[z0,z1,z47,z2,z3,z5]),(0,[z93,z153,z0,z2,z4,z5]),(0,[z1,z2,z3,z235,z5,z390])],[(0,[z1,z2,z558,z66,z4,z5]),(0,[z0,z1289,z2,z3,z4,z5]),(0,[z13,z10,z2,z66,z4,z5]),(0,[z18,z1,z2,z927,z4,z5]),(0,[z18,z1,z3,z64,z5,z32]),(0,[z81,z59,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z161,z5]),(0,[z1,z2,z3,z1290,z4,z5]),(0,[z916,z1,z2,z3,z4,z5]),(0,[z0,z1291,z2,z3,z4,z5]),(1,[z0,z1,z2,z4,z933])],[(0,[z0,z1,z1292,z2,z4,z5]),(0,[z353,z1,z54,z3,z4,z5]),(0,[z13,z20,z2,z66,z4,z5]),(0,[z40,z668,z2,z120,z4,z5]),(0,[z2,z3,z454,z41,z4,z5]),(0,[z12,z0,z2,z3,z4,z557]),(0,[z0,z84,z2,z3,z43,z65])],[(0,[z0,z1,z1293,z2,z3,z5]),(0,[z880,z0,z1,z2,z4,z5]),(0,[z203,z13,z0,z2,z4,z5]),(0,[z13,z0,z2,z108,z4,z5]),(0,[z93,z397,z1,z2,z3,z5])]],
   [[(0,[z0,z1,z2,z1294,z4,z5]),(0,[z1,z2,z784,z3,z4,z5]),(0,[z1,z2,z3,z1085,z76,z5]),(0,[z31,z2,z25,z3,z41,z5]),(0,[z153,z2,z3,z41,z4,z5]),(0,[z0,z1,z2,z3,z166,z5]),(0,[z0,z2,z3,z123,z1053,z5]),(0,[z1295,z0,z2,z3,z4,z5])],[(0,[z1296,z0,z2,z3,z4,z5]),(0,[z0,z1297,z2,z3,z4,z5]),(0,[z93,z18,z2,z25,z3,z5]),(0,[z31,z1,z202,z2,z3,z5]),(0,[z13,z0,z2,z4,z234,z5]),(0,[z0,z1,z3,z333,z5,z209]),(0,[z0,z1298,z2,z3,z4,z5]),(0,[z0,z1299,z2,z3,z4,z5])],[(0,[z1,z2,z3,z41,z5,z170]),(0,[z641,z1,z2,z3,z4,z5]),(0,[z353,z1,z3,z66,z4,z5]),(0,[z0,z347,z2,z25,z4,z5]),(0,[z488,z0,z3,z4,z5,z125]),(0,[z0,z1300,z2,z3,z4,z5]),(0,[z187,z13,z0,z3,z4,z5]),(0,[z0,z2,z3,z123,z5,z258]),(0,[z0,z2,z3,z333,z95,z5]),(0,[z1,z2,z3,z1301,z4,z5])],[(0,[z0,z1,z2,z3,z1302,z5]),(0,[z0,z135,z25,z3,z4,z280]),(0,[z141,z1,z49,z2,z3,z5]),(0,[z1303,z1,z2,z3,z4,z5]),(0,[z1304,z183,z2,z3,z4,z5]),(0,[z1305,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z1306,z4,z5])],[(0,[z1,z347,z2,z66,z4,z5]),(0,[z0,z259,z2,z3,z4,z5]),(0,[z1,z1307,z2,z3,z4,z5]),(0,[z13,z641,z2,z3,z4,z5]),(0,[z0,z1,z106,z2,z4,z301])],[(0,[z0,z1,z2,z1308,z4,z5]),(0,[z0,z1,z2,z3,z1309,z5]),(0,[z18,z88,z2,z3,z4,z5]),(0,[z18,z2,z3,z92,z5,z132]),(0,[z0,z2,z1089,z3,z4,z5])],[(0,[z153,z0,z2,z3,z4,z5]),(0,[z0,z1,z1310,z2,z4,z5]),(0,[z0,z1,z615,z99,z4,z5]),(0,[z641,z1,z248,z3,z4,z5]),(0,[z0,z1,z2,z3,z1311,z5])],[(0,[z186,z193,z2,z3,z4,z5]),(0,[z13,z0,z509,z2,z4,z5]),(0,[z13,z0,z2,z246,z4,z5]),(0,[z641,z1,z106,z2,z4,z5]),(0,[z1312,z1,z2,z3,z4,z5])],[(0,[z9,z1,z10,z3,z4,z5]),(0,[z1,z1313,z2,z3,z4,z5]),(0,[z81,z444,z2,z3,z4,z5]),(0,[z38,z0,z449,z3,z4,z5]),(0,[z0,z1,z179,z392,z2,z3])],[(0,[z19,z1,z509,z2,z4,z5]),(0,[z1314,z0,z2,z3,z4,z5]),(0,[z31,z1,z2,z3,z1085,z5]),(0,[z2,z3,z41,z1173,z4,z5]),(0,[z213,z0,z2,z3,z166,z5])],[(0,[z29,z72,z2,z3,z4,z5]),(0,[z488,z2,z3,z4,z21,z5]),(0,[z1,z2,z3,z1315,z4,z5]),(0,[z1,z2,z3,z1316,z4,z5]),(0,[z0,z1285,z61,z2,z4,z5]),(0,[z1,z2,z3,z4,z5,z1317])],[(0,[z30,z16,z2,z279,z4,z5]),(0,[z13,z0,z439,z2,z4,z5]),(0,[z1318,z1,z2,z3,z4,z5]),(0,[z0,z91,z2,z174,z92,z5])],[(0,[z1,z2,z3,z4,z21,z654]),(0,[z0,z2,z1319,z3,z4,z5]),(0,[z18,z1,z2,z507,z4,z5]),(0,[z0,z2,z3,z4,z5,z1320]),(0,[z358,z2,z25,z3,z4,z5]),(0,[z0,z1,z457,z3,z64,z5]),(0,[z0,z188,z3,z4,z5,z142])],[(0,[z18,z1,z2,z3,z616,z5]),(0,[z1,z2,z94,z41,z4,z5]),(0,[z18,z2,z3,z4,z262,z5]),(0,[z31,z1,z2,z3,z199,z5]),(0,[z0,z1,z1011,z2,z4,z5]),(0,[z900,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1321,z5]),(0,[z0,z2,z3,z4,z5,z1322]),(0,[z1323,z0,z2,z3,z4,z5])],[(0,[z29,z193,z2,z3,z4,z5]),(0,[z13,z0,z221,z2,z4,z5]),(0,[z0,z1,z1324,z2,z3,z4]),(0,[z1,z1325,z2,z3,z4,z5]),(0,[z0,z1,z1326,z3,z4,z5]),(0,[z1,z61,z2,z41,z4,z5]),(0,[z13,z2,z3,z4,z5,z355]),(0,[z13,z0,z2,z138,z4,z5]),(0,[z0,z1,z1327,z3,z4,z5]),(0,[z1037,z0,z2,z3,z4,z5]),(0,[z1,z1328,z2,z3,z4,z5])],[(0,[z143,z18,z2,z3,z92,z5]),(0,[z81,z107,z2,z25,z4,z5]),(0,[z0,z1,z61,z2,z5,z32])]],
   [[(0,[z18,z2,z3,z445,z4,z5]),(1,[z833,z0,z2,z4,z5])],[(0,[z1,z2,z3,z5,z502,z170]),(0,[z0,z1329,z2,z3,z4,z5]),(0,[z0,z2,z445,z150,z4,z5]),(0,[z13,z2,z3,z1330,z4,z5]),(0,[z13,z106,z509,z2,z4,z5]),(0,[z13,z0,z367,z2,z4,z5]),(0,[z213,z0,z2,z296,z4,z132]),(0,[z0,z1331,z2,z3,z4,z5])],[(0,[z18,z1,z2,z3,z409,z5]),(0,[z40,z1,z509,z2,z4,z5]),(0,[z0,z1,z2,z3,z1332,z5]),(0,[z0,z1333,z2,z3,z4,z5]),(0,[z358,z1,z3,z4,z5,z206])],[(0,[z50,z1,z2,z3,z4,z5]),(0,[z213,z18,z2,z3,z4,z132]),(0,[z488,z0,z2,z3,z161,z5]),(0,[z0,z347,z2,z4,z5,z264]),(0,[z0,z83,z27,z28,z4,z5]),(0,[z0,z259,z49,z2,z3,z5])],[(0,[z0,z1334,z2,z3,z4,z5]),(0,[z1,z2,z54,z3,z241,z5]),(0,[z84,z2,z3,z41,z4,z5]),(0,[z1,z1335,z2,z3,z4,z5])],[(0,[z16,z72,z2,z3,z4,z5]),(0,[z13,z0,z1336,z3,z4,z5]),(0,[z436,z1,z2,z4,z484,z5])],[(0,[z18,z1,z2,z279,z4,z5]),(0,[z0,z668,z2,z99,z4,z5]),(0,[z18,z1,z2,z3,z5,z510]),(0,[z18,z1,z2,z171,z4,z5]),(0,[z0,z1,z2,z4,z1337,z5]),(0,[z144,z1,z48,z3,z5,z32]),(0,[z0,z259,z61,z2,z4,z5]),(0,[z1338,z1,z2,z3,z4,z5])],[(0,[z1,z193,z2,z3,z17,z5]),(0,[z53,z13,z54,z3,z4,z5]),(0,[z31,z0,z2,z3,z454,z5]),(0,[z1,z2,z3,z4,z5,z1339]),(1,[z0,z1,z1011,z4,z5]),(0,[z481,z1,z2,z3,z64,z5]),(0,[z1,z2,z3,z1340,z442,z5])],[(0,[z1,z2,z3,z66,z241,z5]),(0,[z0,z45,z2,z491,z4,z5]),(0,[z40,z72,z2,z120,z4,z5]),(0,[z18,z1,z2,z3,z589,z5]),(0,[z13,z0,z106,z2,z4,z475])],[(0,[z18,z1,z2,z3,z512,z5]),(0,[z0,z1,z2,z1341,z4,z5]),(0,[z13,z0,z2,z3,z321,z5]),(0,[z1,z2,z3,z263,z41,z5]),(0,[z1,z2,z486,z41,z4,z5]),(0,[z187,z0,z3,z4,z92,z5]),(0,[z1,z1342,z2,z3,z4,z5]),(0,[z0,z2,z3,z1343,z4,z5])],[(0,[z77,z67,z3,z41,z4,z5]),(0,[z1,z838,z3,z41,z4,z5]),(0,[z1344,z1,z2,z3,z4,z5]),(0,[z339,z13,z0,z2,z4,z5]),(0,[z0,z1,z61,z2,z64,z5]),(0,[z0,z2,z3,z4,z5,z1345]),(0,[z1,z2,z3,z235,z1346,z5])],[(0,[z1,z2,z3,z17,z41,z5]),(0,[z0,z1347,z2,z3,z4,z5]),(0,[z0,z393,z2,z3,z5,z170]),(0,[z18,z1,z2,z3,z5,z770]),(0,[z0,z1348,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z235,z5]),(0,[z1,z1349,z2,z3,z4,z5]),(0,[z38,z436,z1,z3,z4,z172])],[(0,[z9,z10,z25,z3,z4,z5]),(0,[z9,z1,z2,z3,z241,z5])],[(0,[z18,z1120,z2,z3,z4,z5]),(0,[z31,z186,z2,z3,z41,z5]),(0,[z1,z2,z3,z1350,z4,z5]),(0,[z1,z2,z35,z41,z105,z5]),(0,[z0,z2,z3,z166,z412,z5]),(0,[z1351,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1352]),(0,[z2,z3,z4,z5,z502,z1353]),(0,[z0,z1354,z2,z3,z4,z5])],[(0,[z0,z1355,z2,z3,z4,z5]),(0,[z18,z1,z49,z2,z3,z43]),(0,[z0,z1,z2,z1356,z4,z5]),(0,[z1,z3,z4,z5,z306,z390])],[(0,[z18,z1,z2,z1125,z4,z5]),(0,[z118,z77,z2,z3,z4,z5]),(0,[z481,z2,z25,z3,z4,z5])]],
   [[(0,[z0,z1357,z2,z3,z4,z5]),(0,[z13,z0,z2,z176,z4,z5]),(1,[z828,z2,z25,z3,z5]),(0,[z0,z1358,z2,z3,z4,z5]),(0,[z641,z1,z106,z2,z4,z56])],[(0,[z0,z1,z2,z3,z1359,z5]),(0,[z1360,z0,z2,z3,z4,z5]),(0,[z18,z77,z2,z3,z123,z5]),(0,[z18,z1,z2,z3,z483,z5]),(0,[z0,z315,z2,z3,z92,z5]),(0,[z0,z1361,z2,z3,z4,z5]),(0,[z0,z1,z24,z119,z64,z5])],[(0,[z0,z1,z2,z717,z4,z5]),(0,[z1362,z1,z2,z3,z4,z5]),(0,[z13,z183,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1363]),(0,[z38,z0,z1,z3,z4,z172]),(0,[z0,z2,z4,z234,z1060,z5])],[(0,[z0,z193,z2,z175,z4,z5]),(0,[z18,z2,z249,z25,z3,z5]),(0,[z1,z48,z3,z41,z5,z32]),(0,[z2,z25,z3,z100,z4,z5]),(0,[z13,z0,z26,z2,z117,z4]),(0,[z0,z1,z2,z171,z483,z5])],[(0,[z1,z10,z3,z4,z5,z421]),(0,[z0,z1,z2,z94,z241,z5]),(0,[z18,z2,z3,z41,z533,z5]),(0,[z0,z1364,z2,z3,z4,z5]),(0,[z0,z3,z4,z5,z306,z55])],[(0,[z18,z1,z2,z94,z4,z5]),(0,[z18,z1,z2,z35,z105,z5]),(0,[z1,z2,z3,z4,z5,z1365]),(0,[z0,z1,z2,z1366,z4,z5]),(0,[z0,z2,z249,z3,z490,z5]),(0,[z1367,z1,z2,z3,z4,z5])],[(0,[z0,z1,z1159,z3,z4,z5]),(0,[z18,z1,z2,z3,z252,z5]),(0,[z1,z2,z273,z3,z5,z79]),(0,[z13,z0,z28,z99,z4,z5]),(0,[z0,z1368,z2,z3,z4,z5]),(0,[z0,z2,z3,z1369,z4,z5]),(0,[z0,z1,z48,z3,z543,z5])],[(0,[z0,z2,z4,z1134,z533,z5]),(0,[z13,z0,z2,z191,z4,z5])],[(0,[z13,z0,z2,z516,z4,z5]),(0,[z18,z2,z3,z4,z5,z264]),(0,[z1370,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z714,z5]),(0,[z38,z598,z0,z3,z4,z172]),(0,[z1371,z1,z2,z3,z4,z5])],[(0,[z1206,z193,z2,z3,z4,z5]),(0,[z18,z2,z3,z123,z92,z5]),(0,[z13,z0,z2,z298,z4,z5]),(0,[z73,z31,z0,z1,z2,z5]),(0,[z1,z1372,z2,z3,z4,z5])],[(0,[z29,z322,z2,z3,z4,z5]),(0,[z1,z2,z3,z321,z41,z5]),(0,[z18,z0,z2,z3,z533,z5]),(0,[z118,z77,z67,z3,z4,z5]),(0,[z0,z1,z2,z150,z5,z79]),(0,[z213,z0,z334,z2,z4,z132]),(0,[z0,z1,z3,z5,z737,z32])],[(0,[z0,z393,z45,z2,z4,z5]),(0,[z19,z1,z2,z298,z4,z5]),(0,[z13,z0,z612,z2,z4,z5]),(0,[z1,z131,z2,z3,z115,z5]),(0,[z0,z1373,z2,z3,z4,z5])],[(0,[z0,z473,z78,z3,z4,z5]),(0,[z73,z18,z1,z2,z92,z5]),(0,[z18,z1,z2,z3,z1238,z5]),(0,[z13,z0,z2,z4,z198,z5]),(0,[z0,z1,z188,z367,z4,z5])],[(0,[z0,z186,z2,z3,z4,z5]),(0,[z29,z2,z326,z3,z4,z5]),(0,[z0,z1,z2,z3,z1374,z5]),(0,[z1,z2,z3,z41,z5,z244]),(0,[z33,z1,z2,z3,z4,z545]),(0,[z0,z1,z2,z1375,z4,z5])],[(0,[z0,z1,z2,z1376,z4,z5]),(0,[z18,z1,z2,z3,z123,z5]),(0,[z13,z18,z2,z3,z123,z5]),(0,[z1,z2,z3,z1340,z4,z5]),(0,[z13,z0,z179,z49,z2,z3])],[(0,[z18,z1,z2,z3,z155,z5]),(0,[z0,z1,z2,z3,z1377,z5]),(0,[z0,z1,z3,z4,z5,z1378]),(0,[z19,z1,z2,z892,z4,z5]),(0,[z0,z609,z2,z25,z4,z5]),(0,[z0,z1,z2,z1379,z4,z5]),(0,[z0,z2,z4,z234,z5,z142])]],
   [[(0,[z0,z1,z45,z2,z5,z170]),(0,[z203,z18,z2,z25,z3,z5]),(0,[z33,z1,z2,z3,z4,z6]),(0,[z0,z1327,z25,z3,z4,z5]),(0,[z0,z2,z3,z4,z1380,z5])],[(0,[z1,z945,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1085,z5]),(0,[z1,z223,z2,z3,z41,z5]),(0,[z0,z1,z2,z3,z5,z79]),(0,[z13,z0,z2,z529,z4,z5]),(0,[z93,z0,z1,z2,z325,z5]),(0,[z0,z2,z1163,z171,z4,z5]),(0,[z0,z1,z367,z49,z2,z5])],[(0,[z0,z1,z2,z3,z1381,z5]),(0,[z1,z131,z2,z3,z4,z5]),(0,[z13,z18,z2,z99,z4,z5]),(1,[z93,z13,z18,z2,z5]),(0,[z983,z0,z2,z3,z4,z5]),(0,[z213,z118,z2,z3,z4,z5]),(0,[z0,z2,z25,z4,z5,z330]),(0,[z213,z0,z2,z3,z4,z362])],[(0,[z270,z0,z2,z25,z3,z5]),(0,[z13,z0,z2,z312,z4,z5]),(0,[z0,z2,z1382,z3,z4,z5]),(0,[z1383,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z333,z296,z5]),(0,[z0,z1384,z2,z3,z4,z5])],[(0,[z0,z1,z1385,z3,z4,z5]),(0,[z1,z501,z378,z2,z3,z4]),(0,[z0,z2,z3,z4,z5,z261]),(0,[z0,z2,z25,z3,z43,z65]),(0,[z255,z1,z2,z3,z43,z5]),(0,[z0,z1,z49,z2,z3,z260]),(0,[z436,z1,z2,z171,z4,z5])],[(0,[z53,z50,z1,z3,z4,z5]),(0,[z18,z1,z2,z3,z499,z5]),(0,[z143,z418,z2,z3,z4,z5]),(0,[z1386,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z1053,z92,z5]),(0,[z0,z1,z3,z4,z5,z1387]),(0,[z0,z1,z2,z3,z263,z5])],[(0,[z0,z77,z2,z3,z166,z5]),(0,[z13,z0,z661,z2,z4,z5]),(0,[z1,z2,z3,z1388,z4,z5]),(0,[z0,z1,z2,z96,z543,z5])],[(0,[z18,z1,z2,z3,z232,z5]),(0,[z935,z2,z25,z3,z4,z5]),(0,[z1389,z1,z2,z3,z4,z5]),(0,[z0,z1,z27,z28,z115,z5]),(0,[z0,z1,z1390,z3,z4,z5]),(0,[z0,z1391,z2,z3,z4,z5]),(0,[z1,z179,z49,z202,z2,z3])],[(0,[z144,z1,z2,z3,z4,z5]),(0,[z40,z1,z2,z892,z4,z5]),(0,[z18,z1,z2,z3,z614,z5]),(0,[z1,z2,z273,z3,z166,z5]),(0,[z250,z1,z2,z4,z174,z5]),(0,[z0,z1,z2,z1392,z4,z5]),(0,[z0,z307,z334,z2,z4,z5]),(0,[z2,z3,z445,z1393,z4,z5]),(0,[z0,z1394,z2,z3,z4,z5]),(0,[z0,z2,z3,z977,z4,z5]),(0,[z1395,z1,z2,z3,z4,z5])],[(0,[z1,z2,z54,z3,z161,z5]),(0,[z0,z1,z1396,z3,z4,z5]),(0,[z13,z0,z2,z319,z4,z5]),(0,[z982,z1,z47,z2,z3,z5])],[(0,[z1,z24,z411,z3,z64,z5])],[(0,[z18,z668,z2,z3,z4,z5]),(0,[z0,z1,z1397,z3,z4,z5])],[(0,[z13,z16,z2,z66,z4,z5]),(0,[z0,z1,z1398,z3,z4,z5]),(0,[z18,z418,z2,z3,z123,z5]),(0,[z18,z1,z1186,z3,z4,z5]),(0,[z0,z1,z2,z150,z166,z5]),(0,[z13,z0,z687,z2,z4,z5])],[(0,[z353,z9,z1,z3,z4,z5]),(0,[z1,z2,z3,z66,z161,z5]),(0,[z72,z2,z3,z41,z4,z5]),(0,[z187,z18,z1,z3,z4,z5]),(0,[z186,z2,z3,z329,z4,z5]),(0,[z0,z998,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1399])],[(0,[z0,z1,z2,z3,z1400,z5]),(0,[z0,z2,z175,z4,z92,z5]),(0,[z0,z1,z3,z4,z5,z792]),(0,[z2,z25,z3,z199,z4,z5]),(0,[z229,z2,z3,z4,z92,z5]),(0,[z0,z1,z27,z28,z4,z5]),(0,[z0,z1401,z2,z3,z4,z5]),(0,[z0,z1402,z2,z3,z4,z5]),(0,[z0,z1,z3,z263,z280,z5]),(0,[z0,z1,z1059,z2,z3,z5])],[(0,[z1,z2,z3,z161,z21,z5]),(0,[z0,z159,z2,z3,z4,z5]),(0,[z0,z1,z1403,z2,z4,z5]),(0,[z1304,z0,z2,z3,z4,z5])]],
   [[(0,[z40,z1,z2,z128,z4,z5]),(0,[z18,z1,z2,z3,z410,z5]),(0,[z1404,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z1405,z3,z5]),(0,[z0,z1406,z2,z3,z4,z5])],[(0,[z9,z1,z2,z3,z161,z5]),(0,[z270,z19,z1,z2,z3,z5]),(0,[z0,z77,z67,z3,z166,z5]),(0,[z107,z2,z25,z100,z4,z5]),(0,[z1407,z1,z2,z3,z4,z5]),(0,[z0,z1,z1408,z2,z3,z5])],[(0,[z0,z2,z3,z4,z5,z1409]),(0,[z1410,z1,z2,z3,z4,z5]),(1,[z0,z1,z3,z5,z737]),(0,[z255,z1,z24,z3,z64,z5]),(0,[z0,z1411,z2,z3,z4,z5])],[(0,[z0,z1,z2,z1412,z4,z5]),(0,[z0,z1,z1413,z3,z4,z5]),(0,[z2,z3,z41,z4,z5,z261]),(0,[z353,z0,z1,z347,z4,z5]),(0,[z0,z2,z1414,z3,z4,z5]),(0,[z573,z1,z2,z96,z4,z5]),(0,[z1,z2,z3,z1415,z4,z5])],[(0,[z0,z2,z3,z1275,z4,z5]),(0,[z13,z270,z0,z1,z2,z5]),(0,[z18,z1,z378,z2,z3,z5]),(0,[z18,z1,z351,z2,z4,z5]),(0,[z1,z2,z3,z4,z1416,z5]),(0,[z81,z2,z78,z3,z4,z5]),(0,[z118,z2,z3,z4,z92,z5]),(0,[z0,z2,z3,z235,z5,z55])],[(0,[z989,z2,z3,z41,z4,z5]),(0,[z725,z1,z183,z2,z3,z5])],[(0,[z1,z1206,z2,z3,z4,z5]),(0,[z0,z1417,z2,z3,z4,z5]),(0,[z0,z2,z3,z161,z5,z264]),(0,[z13,z0,z2,z238,z4,z5]),(0,[z50,z1,z2,z507,z4,z5]),(0,[z0,z1,z367,z2,z43,z5])],[(0,[z1,z1418,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1419]),(0,[z18,z1,z2,z3,z448,z5]),(0,[z0,z1,z2,z1420,z4,z5]),(0,[z13,z0,z2,z3,z442,z5]),(0,[z0,z1,z1421,z3,z4,z5]),(0,[z1386,z0,z61,z2,z4,z5])],[(0,[z0,z2,z3,z4,z1422,z5]),(0,[z1,z2,z3,z892,z4,z5]),(0,[z18,z34,z2,z3,z4,z5]),(0,[z1,z27,z28,z41,z4,z5]),(0,[z0,z1,z2,z1423,z4,z5]),(0,[z963,z2,z25,z3,z4,z5]),(1,[z828,z1,z2,z3,z5]),(0,[z0,z1424,z2,z3,z4,z5])],[(0,[z1,z2,z3,z1425,z4,z5]),(0,[z0,z2,z3,z4,z5,z1426]),(0,[z1427,z2,z25,z3,z4,z5]),(0,[z0,z1,z334,z4,z5,z209]),(0,[z1428,z2,z3,z412,z4,z5]),(0,[z0,z1,z106,z4,z306,z56]),(0,[z1,z2,z3,z4,z5,z1429])],[(0,[z0,z1,z2,z1430,z4,z5]),(0,[z0,z1,z2,z1431,z4,z5]),(0,[z18,z1207,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1432]),(0,[z0,z1,z2,z3,z4,z1062]),(0,[z0,z1,z1433,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z933])],[(0,[z13,z270,z0,z2,z4,z5]),(0,[z18,z2,z3,z4,z5,z142]),(0,[z1434,z1,z2,z3,z4,z5]),(0,[z0,z351,z2,z4,z95,z5]),(0,[z0,z1435,z2,z3,z4,z5]),(0,[z0,z2,z1205,z454,z4,z5])],[(0,[z1436,z0,z2,z3,z4,z5]),(0,[z0,z1437,z2,z3,z4,z5]),(0,[z1,z2,z3,z166,z41,z5]),(0,[z33,z1,z223,z2,z3,z6]),(0,[z0,z2,z25,z150,z4,z5]),(0,[z0,z2,z25,z3,z115,z5]),(0,[z320,z2,z25,z3,z4,z5]),(0,[z0,z1,z3,z64,z5,z434]),(0,[z764,z1,z2,z3,z4,z5])],[(0,[z18,z1,z2,z1215,z4,z5]),(0,[z13,z2,z25,z41,z4,z5]),(0,[z353,z1,z3,z4,z21,z5]),(0,[z0,z351,z2,z78,z4,z5]),(0,[z222,z83,z2,z3,z4,z5]),(0,[z38,z436,z1,z3,z4,z5])],[(0,[z18,z98,z2,z3,z123,z5]),(0,[z18,z1,z2,z3,z672,z5]),(0,[z0,z1,z2,z296,z4,z5]),(0,[z0,z1,z28,z457,z4,z5])],[(0,[z1438,z1,z2,z3,z4,z5]),(0,[z1,z347,z2,z4,z21,z5]),(0,[z13,z2,z3,z4,z5,z1439]),(0,[z13,z0,z106,z2,z117,z4]),(0,[z481,z1,z2,z3,z5,z32])]],
   [[(0,[z30,z186,z2,z3,z4,z5]),(0,[z19,z2,z160,z66,z4,z5]),(0,[z18,z1,z2,z3,z333,z5]),(0,[z1,z179,z49,z2,z3,z41]),(0,[z0,z1,z2,z1440,z4,z5]),(0,[z1,z106,z509,z2,z4,z56]),(0,[z0,z1,z49,z1059,z2,z3])],[(0,[z0,z1,z2,z1441,z4,z5]),(0,[z1442,z1,z2,z3,z4,z5]),(0,[z951,z1,z2,z3,z4,z5]),(0,[z0,z59,z2,z3,z412,z5]),(0,[z0,z1,z2,z3,z5,z737])],[(0,[z93,z0,z1,z2,z298,z5]),(0,[z0,z2,z3,z1443,z4,z5]),(0,[z0,z1,z2,z3,z5,z1444]),(0,[z13,z0,z135,z3,z4,z280]),(0,[z0,z2,z1445,z3,z4,z5])],[(0,[z0,z2,z25,z3,z4,z5]),(0,[z0,z1446,z2,z3,z4,z5]),(0,[z33,z1,z2,z3,z241,z5]),(0,[z18,z1,z2,z3,z533,z5]),(0,[z13,z0,z1447,z3,z4,z5]),(0,[z0,z1,z28,z239,z4,z5]),(0,[z213,z0,z2,z3,z4,z1062]),(0,[z1,z2,z3,z1393,z4,z5]),(0,[z1448,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z742])],[(0,[z9,z1,z10,z94,z4,z5]),(0,[z270,z1,z2,z120,z3,z5]),(0,[z18,z2,z3,z160,z4,z5]),(0,[z0,z1,z842,z3,z4,z5]),(0,[z1,z1449,z2,z3,z4,z5]),(0,[z13,z0,z2,z363,z4,z5]),(0,[z13,z0,z188,z3,z4,z5]),(0,[z0,z1,z3,z4,z280,z456]),(0,[z101,z0,z3,z4,z5,z306])],[(0,[z0,z59,z2,z3,z594,z5]),(0,[z81,z307,z2,z3,z4,z5]),(0,[z0,z334,z2,z4,z95,z5]),(0,[z0,z2,z3,z4,z5,z1450])],[(0,[z0,z1,z2,z3,z1116,z5]),(0,[z18,z1,z2,z3,z241,z5]),(0,[z131,z414,z2,z3,z4,z5]),(0,[z0,z1,z2,z1451,z4,z5])],[(0,[z18,z1,z2,z3,z582,z5]),(0,[z18,z1,z2,z1102,z4,z5]),(0,[z0,z1,z3,z4,z280,z459]),(0,[z13,z0,z2,z3,z115,z5]),(0,[z0,z2,z3,z4,z1452,z5]),(0,[z0,z1,z606,z99,z4,z5])],[(0,[z13,z2,z3,z41,z4,z5]),(0,[z18,z1,z2,z3,z5,z584]),(0,[z18,z84,z2,z3,z4,z5]),(0,[z1,z1427,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z5,z170]),(0,[z186,z2,z3,z4,z5,z391]),(0,[z0,z1,z2,z1453,z3,z4]),(0,[z0,z2,z3,z283,z4,z5]),(0,[z38,z0,z25,z3,z4,z172]),(0,[z0,z1,z3,z4,z5,z206])],[(0,[z13,z81,z2,z3,z4,z5]),(0,[z229,z1,z2,z3,z333,z5]),(0,[z38,z598,z0,z3,z4,z5])],[(0,[z270,z0,z1,z2,z3,z5]),(0,[z18,z91,z2,z3,z92,z5]),(0,[z641,z1,z2,z99,z4,z5])],[(0,[z0,z1,z2,z1454,z4,z5]),(0,[z1455,z2,z3,z41,z4,z5]),(0,[z0,z1,z3,z4,z5,z209]),(0,[z0,z2,z3,z4,z1456,z5]),(0,[z0,z1,z22,z2,z4,z56]),(0,[z1,z2,z3,z4,z5,z1457])],[(0,[z0,z1,z1458,z3,z4,z5]),(0,[z59,z2,z3,z123,z41,z5]),(0,[z137,z2,z3,z41,z4,z95]),(0,[z0,z1,z347,z2,z161,z5]),(0,[z0,z2,z1191,z412,z4,z5])],[(0,[z13,z0,z2,z3,z4,z5]),(0,[z0,z2,z1459,z3,z4,z5]),(0,[z0,z1460,z2,z3,z4,z5])],[(0,[z504,z13,z2,z66,z4,z5]),(0,[z353,z40,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z1461,z5]),(0,[z1462,z1,z2,z3,z4,z5]),(0,[z725,z0,z1,z2,z3,z5]),(0,[z0,z52,z2,z35,z105,z5])]],
   [[(0,[z184,z1,z2,z3,z4,z173]),(0,[z0,z1,z2,z1463,z4,z5]),(0,[z0,z107,z2,z25,z4,z5])],[(0,[z0,z1,z61,z24,z64,z5]),(0,[z38,z0,z1,z3,z4,z875]),(0,[z0,z1,z1059,z2,z3,z65])],[(0,[z0,z1,z2,z3,z1143,z5]),(0,[z1464,z1,z2,z3,z4,z5]),(0,[z50,z1,z2,z3,z581,z5]),(0,[z833,z0,z2,z3,z4,z5])],[(0,[z1,z10,z3,z4,z5,z485]),(0,[z0,z1,z2,z1465,z4,z5]),(0,[z186,z2,z3,z409,z4,z5]),(0,[z0,z1,z851,z3,z4,z5]),(0,[z33,z353,z1,z3,z4,z5]),(0,[z13,z0,z106,z2,z4,z5]),(0,[z0,z2,z171,z25,z4,z5])],[(0,[z0,z2,z175,z25,z4,z5]),(0,[z16,z2,z3,z4,z5,z384]),(0,[z1,z2,z120,z892,z4,z5]),(0,[z1,z2,z120,z4,z5,z391]),(0,[z18,z1,z3,z4,z5,z306]),(0,[z1466,z1,z2,z3,z4,z5])],[(1,[z13,z270,z0,z2,z5]),(0,[z0,z1,z2,z1467,z4,z5]),(0,[z0,z2,z3,z4,z849,z5])],[(0,[z0,z1,z2,z1468,z4,z5]),(0,[z0,z2,z160,z279,z4,z5]),(0,[z0,z1,z2,z1469,z4,z5]),(0,[z20,z1,z2,z3,z4,z69]),(0,[z0,z879,z2,z3,z4,z5]),(0,[z18,z102,z1,z2,z3,z5]),(0,[z77,z67,z273,z3,z4,z5])],[(0,[z30,z16,z2,z3,z155,z5]),(0,[z9,z50,z1,z3,z4,z5]),(0,[z1,z2,z3,z1137,z92,z5]),(0,[z18,z1,z2,z278,z3,z5]),(0,[z546,z1,z2,z4,z5,z391]),(1,[z13,z183,z2,z4,z5]),(0,[z0,z1,z334,z2,z4,z5]),(0,[z0,z1,z367,z4,z5,z206])],[(0,[z18,z137,z2,z3,z4,z95]),(0,[z0,z2,z25,z3,z543,z5]),(0,[z0,z1,z1470,z2,z3,z5]),(0,[z1,z2,z3,z1471,z115,z5])],[(0,[z353,z0,z25,z3,z4,z5]),(0,[z13,z0,z2,z117,z4,z5]),(0,[z13,z0,z2,z3,z235,z5]),(0,[z598,z0,z2,z3,z263,z5])],[(0,[z0,z1,z1472,z2,z3,z5]),(0,[z0,z1473,z2,z3,z4,z5]),(0,[z18,z1,z3,z4,z5,z125]),(0,[z0,z1,z2,z3,z1474,z5]),(0,[z0,z1,z2,z3,z1161,z5]),(0,[z1267,z0,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1035,z5])],[(0,[z13,z0,z2,z387,z4,z5]),(0,[z13,z0,z2,z388,z4,z5]),(0,[z0,z733,z2,z3,z4,z5]),(0,[z50,z1,z2,z3,z543,z5])],[(0,[z93,z18,z1,z2,z3,z5]),(0,[z1,z2,z3,z1238,z4,z5]),(0,[z13,z20,z2,z3,z4,z21]),(0,[z73,z0,z91,z2,z4,z5]),(0,[z0,z1,z39,z507,z4,z5]),(0,[z0,z52,z2,z99,z4,z5]),(0,[z1,z2,z3,z1350,z581,z5]),(0,[z1475,z0,z2,z3,z4,z5])],[(0,[z13,z2,z3,z4,z5,z390]),(0,[z0,z822,z2,z4,z234,z5])],[(0,[z0,z1206,z2,z3,z4,z5]),(0,[z73,z30,z0,z2,z4,z5]),(0,[z18,z1,z2,z3,z329,z5]),(0,[z524,z18,z1,z2,z3,z5]),(0,[z0,z2,z486,z1476,z4,z5]),(0,[z13,z0,z885,z3,z4,z5]),(0,[z0,z1,z2,z1477,z4,z5]),(0,[z1,z367,z2,z4,z5,z355]),(0,[z0,z1,z188,z4,z234,z5])],[(0,[z0,z1,z2,z3,z1478,z5]),(0,[z18,z1,z2,z3,z92,z5]),(0,[z18,z1,z2,z3,z470,z5]),(0,[z1,z2,z3,z1471,z4,z5]),(0,[z0,z1,z2,z3,z5,z1150]),(0,[z1,z2,z3,z4,z5,z1479])]],
   [[(0,[z0,z549,z78,z3,z4,z5]),(0,[z13,z0,z61,z2,z4,z5]),(0,[z213,z0,z334,z2,z4,z5]),(0,[z1,z2,z1480,z3,z4,z5]),(0,[z0,z1,z2,z96,z581,z5])],[(0,[z0,z2,z3,z4,z5,z1481]),(0,[z9,z186,z2,z3,z4,z5]),(0,[z93,z13,z31,z0,z2,z5]),(0,[z353,z0,z1,z223,z3,z5]),(0,[z0,z1329,z347,z2,z4,z5]),(0,[z0,z2,z25,z4,z484,z5]),(0,[z1,z2,z3,z4,z5,z1482]),(0,[z1,z1483,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1484])],[(0,[z1,z2,z3,z333,z41,z5]),(0,[z0,z2,z25,z486,z4,z5]),(0,[z0,z77,z67,z3,z5,z79]),(0,[z0,z1047,z25,z3,z4,z5]),(0,[z0,z24,z34,z3,z64,z5]),(0,[z0,z798,z367,z2,z4,z5])],[(0,[z0,z1,z755,z3,z4,z5]),(0,[z0,z1,z2,z3,z1485,z5]),(0,[z1,z2,z3,z409,z17,z5]),(0,[z0,z2,z491,z3,z5,z170]),(0,[z13,z0,z2,z506,z4,z5]),(0,[z13,z1,z509,z2,z4,z5]),(0,[z0,z1,z2,z4,z1486,z5]),(0,[z1,z1408,z509,z2,z3,z5])],[(0,[z0,z2,z25,z3,z17,z5]),(0,[z13,z2,z120,z41,z4,z5]),(0,[z18,z1,z2,z3,z608,z5]),(0,[z13,z0,z28,z2,z4,z5]),(0,[z93,z0,z159,z2,z4,z5]),(1,[z764,z1,z2,z3,z5]),(0,[z1,z2,z3,z1283,z4,z5]),(0,[z358,z1,z2,z4,z234,z5]),(0,[z0,z1,z188,z49,z3,z5])],[(0,[z353,z0,z1,z3,z4,z5]),(0,[z1487,z0,z1,z2,z3,z5]),(0,[z18,z1,z2,z3,z289,z5]),(0,[z1,z2,z3,z4,z5,z1439]),(0,[z573,z2,z25,z3,z4,z5]),(0,[z0,z91,z2,z3,z1053,z5]),(0,[z0,z1,z2,z1488,z4,z5]),(0,[z0,z2,z3,z4,z5,z1062]),(0,[z1,z2,z3,z4,z5,z1489])],[(0,[z0,z1,z2,z3,z1490,z5]),(0,[z255,z1,z2,z3,z4,z5]),(0,[z0,z1491,z2,z3,z4,z5]),(0,[z93,z18,z1,z2,z35,z5]),(0,[z13,z0,z2,z313,z4,z5]),(0,[z0,z91,z2,z3,z60,z5]),(0,[z1492,z1,z2,z3,z4,z5])],[(0,[z18,z1,z2,z3,z5,z502]),(0,[z1,z2,z3,z4,z5,z355]),(0,[z447,z2,z3,z100,z4,z5]),(0,[z0,z1,z334,z47,z2,z5]),(0,[z1493,z1,z2,z3,z4,z5]),(0,[z0,z39,z445,z99,z4,z5]),(0,[z1,z1494,z2,z3,z4,z5]),(0,[z0,z2,z3,z1495,z4,z5])],[(0,[z0,z2,z3,z1496,z4,z5]),(0,[z0,z1,z1497,z3,z4,z5]),(0,[z13,z0,z2,z128,z4,z5]),(0,[z1,z2,z119,z41,z4,z5]),(0,[z0,z1,z2,z3,z1498,z4]),(0,[z724,z1,z2,z3,z4,z5]),(0,[z1499,z0,z2,z3,z4,z5]),(0,[z0,z1,z1500,z3,z4,z5]),(0,[z1501,z0,z2,z3,z4,z5])],[(0,[z1502,z0,z2,z3,z4,z5]),(0,[z18,z1,z47,z2,z3,z5]),(0,[z0,z1,z2,z1503,z4,z5]),(0,[z0,z77,z438,z3,z4,z5]),(0,[z0,z2,z3,z1504,z4,z5])],[(0,[z19,z2,z25,z66,z4,z5]),(0,[z18,z1,z310,z2,z3,z5]),(0,[z1,z26,z2,z117,z41,z4]),(0,[z13,z0,z223,z2,z3,z5]),(0,[z1,z2,z3,z4,z5,z1505]),(0,[z1,z2,z3,z1330,z4,z5]),(0,[z1506,z1,z2,z3,z4,z5]),(0,[z38,z0,z1,z3,z543,z172])],[(0,[z0,z2,z1496,z66,z4,z5]),(0,[z465,z0,z2,z3,z542,z5]),(0,[z0,z91,z695,z2,z3,z5]),(0,[z213,z0,z3,z4,z209,z132]),(0,[z1428,z1,z2,z3,z4,z5]),(0,[z1181,z1,z2,z3,z4,z5])],[(0,[z0,z2,z3,z4,z1507,z5]),(0,[z13,z0,z106,z2,z4,z56]),(0,[z0,z825,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1508])],[(0,[z29,z332,z2,z3,z4,z5]),(0,[z91,z2,z3,z41,z92,z5]),(0,[z0,z1348,z2,z486,z4,z5]),(0,[z13,z73,z0,z2,z4,z5]),(0,[z93,z13,z0,z2,z64,z5]),(0,[z0,z1,z3,z4,z5,z1509]),(0,[z1,z2,z3,z4,z1510,z5]),(0,[z411,z34,z2,z3,z4,z5]),(0,[z1511,z0,z1,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1512,z5]),(0,[z449,z2,z3,z41,z4,z5]),(0,[z0,z2,z3,z4,z5,z1513]),(0,[z0,z2,z117,z899,z4,z5]),(0,[z0,z59,z2,z3,z542,z5]),(0,[z13,z0,z2,z415,z4,z5]),(0,[z0,z2,z3,z4,z95,z182])],[(0,[z0,z1,z2,z3,z1514,z5]),(0,[z0,z1515,z2,z3,z4,z5]),(0,[z13,z0,z48,z3,z5,z32]),(0,[z0,z1,z1516,z3,z4,z5]),(0,[z1517,z1,z2,z3,z4,z5])]],
   [[(0,[z18,z297,z1,z2,z3,z5]),(0,[z2,z1272,z3,z41,z4,z5]),(0,[z0,z1,z2,z3,z1518,z5]),(0,[z0,z2,z25,z278,z4,z5]),(0,[z1,z2,z3,z4,z5,z1519])],[(0,[z0,z2,z3,z1520,z4,z5]),(0,[z891,z2,z3,z41,z4,z5])],[(0,[z18,z259,z2,z3,z4,z5]),(0,[z1110,z1,z2,z3,z166,z5]),(0,[z13,z450,z2,z3,z4,z5]),(0,[z13,z0,z2,z3,z43,z65]),(0,[z0,z2,z4,z174,z262,z5]),(0,[z0,z1,z3,z4,z5,z875]),(0,[z436,z1,z2,z3,z483,z5])],[(0,[z20,z1,z2,z3,z4,z21]),(0,[z0,z137,z2,z3,z4,z557]),(0,[z222,z1,z2,z117,z4,z5]),(0,[z38,z0,z1,z4,z484,z172]),(0,[z0,z1,z1521,z3,z4,z5])],[(0,[z81,z1,z2,z3,z4,z5]),(0,[z40,z1,z2,z236,z4,z5]),(0,[z0,z988,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1522,z5]),(0,[z13,z0,z2,z3,z5,z931]),(0,[z13,z0,z2,z422,z4,z5]),(0,[z0,z1,z2,z4,z1523,z5]),(0,[z1524,z1,z2,z3,z4,z5]),(0,[z358,z1,z367,z2,z4,z5])],[(0,[z9,z1,z10,z3,z241,z5]),(0,[z0,z1228,z2,z3,z4,z5]),(1,[z18,z2,z3,z533,z5]),(0,[z18,z49,z2,z25,z3,z5]),(0,[z1,z2,z3,z294,z161,z5]),(0,[z2,z25,z3,z1315,z4,z5]),(0,[z1525,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z35,z675,z5]),(0,[z255,z1,z49,z2,z3,z5])],[(0,[z40,z1,z347,z2,z4,z5]),(0,[z18,z1,z2,z3,z64,z5]),(0,[z1,z2,z150,z41,z4,z5]),(0,[z1121,z1,z2,z3,z4,z5]),(0,[z0,z2,z25,z507,z4,z5]),(0,[z0,z1,z1526,z3,z4,z5])],[(0,[z0,z2,z25,z4,z5,z435]),(0,[z1,z2,z3,z1527,z4,z5])],[(0,[z0,z2,z3,z1528,z4,z5]),(1,[z1,z2,z892,z4,z5]),(0,[z31,z0,z2,z3,z412,z5]),(0,[z0,z1,z3,z161,z5,z125]),(0,[z1,z2,z3,z4,z5,z1529]),(0,[z255,z1,z61,z2,z4,z5]),(0,[z0,z1,z367,z2,z4,z5]),(0,[z93,z0,z372,z2,z4,z5])],[(0,[z0,z1,z1530,z3,z4,z5]),(0,[z0,z1531,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1053,z5]),(0,[z38,z0,z396,z3,z4,z172]),(0,[z1532,z1,z2,z3,z4,z5]),(0,[z0,z1,z188,z3,z43,z5])],[(0,[z40,z1,z2,z3,z17,z5]),(0,[z81,z2,z423,z3,z4,z5]),(0,[z83,z131,z2,z3,z4,z5]),(0,[z222,z414,z2,z3,z4,z5]),(0,[z1533,z1,z2,z3,z4,z5])],[(0,[z1,z183,z2,z3,z4,z5]),(0,[z1,z347,z509,z2,z4,z5]),(0,[z1307,z2,z25,z3,z4,z5]),(0,[z0,z2,z1534,z3,z4,z5])],[(0,[z213,z0,z2,z3,z4,z466]),(0,[z18,z1,z706,z2,z3,z5]),(0,[z259,z2,z3,z41,z4,z5]),(0,[z1,z3,z41,z4,z5,z306]),(0,[z38,z13,z0,z28,z4,z5]),(0,[z0,z1,z1336,z3,z4,z5]),(0,[z203,z0,z2,z3,z5,z258]),(0,[z1535,z0,z1,z3,z4,z5]),(0,[z141,z1,z2,z3,z123,z5]),(0,[z0,z1,z2,z442,z117,z5])],[(0,[z0,z1,z2,z1536,z4,z5]),(0,[z18,z1,z2,z3,z104,z5]),(0,[z0,z2,z25,z3,z913,z5]),(0,[z0,z2,z25,z3,z5,z1101]),(0,[z641,z1,z3,z4,z5,z306])],[(0,[z0,z77,z719,z3,z4,z5]),(0,[z13,z141,z2,z3,z4,z5]),(0,[z0,z1,z1537,z2,z3,z5])],[(0,[z168,z18,z78,z3,z4,z5]),(0,[z18,z2,z25,z3,z43,z5]),(0,[z0,z1,z2,z1538,z4,z5]),(0,[z1080,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z742]),(0,[z358,z1,z2,z3,z43,z5])]],
   [[(0,[z0,z2,z25,z279,z4,z5]),(0,[z0,z1,z2,z3,z321,z5]),(0,[z18,z1,z2,z3,z693,z5]),(0,[z13,z2,z500,z41,z4,z5]),(0,[z33,z1,z347,z2,z4,z6]),(0,[z1539,z0,z2,z3,z4,z5]),(0,[z0,z1,z61,z49,z2,z5])],[(0,[z30,z1206,z2,z3,z4,z5]),(0,[z18,z52,z2,z3,z4,z5]),(0,[z13,z1442,z2,z3,z4,z5]),(0,[z156,z0,z239,z3,z4,z5]),(0,[z13,z2,z3,z4,z5,z433]),(0,[z981,z2,z25,z3,z4,z5]),(0,[z1540,z1,z2,z3,z4,z5]),(0,[z0,z1,z47,z2,z296,z5]),(0,[z1037,z0,z2,z64,z4,z5]),(0,[z38,z573,z1,z3,z4,z172]),(0,[z1541,z0,z2,z3,z4,z5])],[(0,[z0,z1455,z2,z3,z4,z5]),(0,[z33,z1,z2,z486,z4,z6]),(0,[z0,z188,z25,z3,z4,z5]),(0,[z0,z1,z39,z99,z4,z5]),(0,[z0,z1542,z2,z3,z4,z5])],[(0,[z1543,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z1544,z5]),(0,[z1,z2,z3,z4,z5,z390]),(0,[z1545,z0,z2,z3,z4,z5]),(0,[z213,z0,z2,z3,z4,z475]),(0,[z0,z1,z2,z1546,z4,z5]),(0,[z0,z1,z26,z2,z645,z4]),(0,[z1,z1547,z2,z3,z4,z5])],[(0,[z2,z3,z41,z4,z5,z1409])],[(0,[z0,z59,z2,z175,z4,z5]),(0,[z303,z1,z2,z3,z4,z5]),(0,[z396,z2,z3,z41,z4,z5]),(0,[z0,z2,z3,z4,z5,z1548])],[(0,[z18,z30,z2,z3,z92,z5]),(0,[z0,z2,z3,z1549,z4,z5]),(0,[z880,z2,z3,z41,z4,z5]),(0,[z0,z1,z2,z4,z174,z5]),(0,[z0,z1,z462,z3,z64,z5]),(0,[z1037,z0,z2,z412,z4,z5])],[(0,[z0,z393,z2,z3,z4,z5]),(0,[z1,z2,z279,z41,z4,z5]),(0,[z18,z1,z2,z3,z705,z5]),(0,[z1550,z0,z45,z2,z4,z5]),(0,[z18,z1,z2,z3,z76,z5]),(0,[z118,z1,z351,z2,z4,z5]),(0,[z0,z91,z2,z3,z454,z5]),(0,[z1,z2,z3,z4,z5,z1551])],[(0,[z2,z491,z3,z41,z4,z5]),(0,[z13,z2,z66,z4,z5,z6]),(0,[z18,z72,z2,z3,z4,z5]),(0,[z93,z18,z1,z106,z2,z5]),(0,[z1242,z1,z2,z3,z333,z5]),(0,[z1,z1552,z2,z3,z4,z5]),(0,[z0,z1,z2,z119,z4,z5]),(0,[z0,z1,z2,z1553,z4,z5]),(0,[z38,z0,z1,z507,z4,z172]),(0,[z0,z1,z2,z3,z1554,z5])],[(0,[z0,z1555,z2,z3,z4,z5]),(0,[z0,z107,z2,z4,z262,z5]),(0,[z764,z1,z509,z2,z3,z5])],[(0,[z1,z525,z54,z3,z4,z5]),(0,[z13,z18,z2,z105,z4,z5]),(0,[z18,z1,z2,z3,z44,z5]),(0,[z18,z1,z945,z2,z3,z5]),(0,[z0,z334,z2,z78,z4,z5]),(0,[z13,z0,z2,z150,z4,z5]),(0,[z13,z0,z2,z4,z1452,z5]),(0,[z0,z1,z26,z2,z117,z4])],[(0,[z203,z18,z1,z2,z3,z5]),(0,[z1,z2,z3,z4,z5,z1556]),(0,[z0,z1,z719,z3,z4,z5]),(0,[z0,z2,z3,z483,z5,z261])],[(0,[z880,z0,z2,z3,z4,z5]),(0,[z0,z1,z351,z2,z5,z79]),(0,[z13,z303,z2,z3,z4,z5]),(0,[z13,z0,z2,z283,z4,z5]),(0,[z0,z107,z2,z445,z4,z5])],[(0,[z53,z1,z578,z3,z4,z5]),(0,[z18,z1,z2,z174,z92,z5]),(0,[z1,z1557,z2,z3,z4,z5]),(0,[z168,z0,z375,z3,z4,z5]),(0,[z0,z1,z2,z1558,z4,z5]),(0,[z0,z77,z334,z2,z4,z5]),(0,[z13,z2,z809,z3,z4,z5])],[(0,[z0,z1,z2,z1559,z4,z5]),(0,[z9,z1,z276,z3,z4,z5]),(0,[z0,z2,z3,z4,z1560,z5]),(0,[z0,z1,z2,z1561,z4,z5]),(0,[z0,z2,z3,z123,z5,z383]),(0,[z1331,z2,z3,z4,z5,z502])],[(0,[z0,z2,z25,z94,z4,z5]),(0,[z18,z1,z2,z96,z4,z5]),(0,[z13,z0,z365,z2,z4,z5]),(0,[z1,z2,z3,z333,z5,z433]),(0,[z1,z2,z3,z4,z5,z1562])]],
   [[(0,[z53,z54,z25,z3,z4,z5]),(0,[z0,z1,z1003,z2,z4,z5]),(0,[z1106,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z1346,z4,z5])],[(0,[z29,z1206,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1563,z5]),(0,[z0,z1,z2,z3,z1564,z5]),(0,[z13,z0,z28,z579,z4,z5]),(0,[z13,z303,z106,z2,z4,z5]),(0,[z1565,z1,z2,z3,z4,z5]),(0,[z0,z1,z24,z3,z64,z5])],[(0,[z13,z320,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z581,z5]),(0,[z38,z0,z1,z171,z4,z172]),(0,[z0,z2,z3,z4,z5,z1566])],[(0,[z0,z1567,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z646,z5]),(0,[z1,z2,z41,z4,z484,z5]),(1,[z1,z2,z3,z4,z807]),(0,[z0,z83,z2,z3,z115,z5]),(0,[z1,z2,z3,z263,z5,z360]),(0,[z1078,z1,z2,z3,z263,z5])],[(0,[z1,z2,z1568,z41,z4,z5]),(0,[z13,z2,z273,z3,z4,z5]),(0,[z0,z1569,z2,z3,z4,z5])],[(0,[z18,z1,z2,z346,z3,z5]),(0,[z18,z1,z2,z3,z406,z5]),(0,[z13,z0,z248,z3,z4,z5]),(0,[z0,z91,z2,z3,z325,z5])],[(0,[z13,z0,z2,z175,z4,z5]),(0,[z2,z3,z445,z41,z4,z5])],[(0,[z1245,z0,z2,z3,z4,z5]),(0,[z20,z1,z2,z3,z4,z173]),(0,[z18,z1,z202,z2,z3,z5]),(0,[z1570,z0,z1,z2,z3,z5])],[(0,[z33,z186,z2,z3,z4,z5]),(0,[z0,z659,z2,z25,z4,z5])],[(0,[z0,z2,z25,z3,z155,z5]),(0,[z1,z2,z3,z329,z241,z5]),(0,[z33,z2,z3,z4,z264,z6]),(0,[z38,z0,z1,z3,z4,z638]),(0,[z13,z0,z28,z4,z280,z5]),(0,[z0,z1,z2,z3,z1571,z5]),(0,[z91,z2,z3,z448,z92,z5]),(0,[z1572,z1,z2,z3,z4,z5])],[(0,[z2,z41,z4,z1134,z533,z5]),(0,[z0,z83,z2,z3,z4,z5]),(0,[z0,z2,z105,z4,z1452,z5])],[(0,[z18,z186,z2,z3,z4,z5]),(0,[z168,z78,z3,z41,z4,z5]),(0,[z13,z2,z3,z4,z5,z360]),(0,[z0,z1,z3,z43,z206,z65])],[(0,[z16,z1206,z2,z3,z4,z5]),(0,[z0,z1,z45,z2,z4,z5]),(0,[z18,z1,z2,z3,z471,z5]),(0,[z186,z2,z3,z4,z5,z485]),(0,[z1,z1573,z2,z3,z4,z5]),(0,[z0,z1,z367,z2,z43,z65])],[(0,[z9,z1,z45,z10,z4,z5]),(0,[z0,z668,z2,z120,z4,z5]),(0,[z2,z3,z41,z4,z1560,z5]),(0,[z13,z0,z2,z3,z581,z5]),(0,[z0,z1,z665,z3,z5,z32]),(0,[z0,z1574,z2,z3,z4,z5]),(0,[z1501,z509,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z5,z1575]),(0,[z13,z0,z2,z558,z4,z5]),(0,[z213,z18,z2,z3,z123,z5]),(0,[z0,z1,z351,z2,z166,z5]),(0,[z13,z758,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z1038,z5]),(0,[z0,z1,z3,z64,z543,z5]),(0,[z1,z2,z3,z960,z263,z5]),(0,[z1576,z1,z2,z3,z4,z5])],[(0,[z270,z19,z1,z2,z66,z5]),(0,[z568,z1,z2,z3,z4,z545]),(0,[z18,z1,z2,z3,z5,z79]),(0,[z18,z1,z2,z3,z1085,z5]),(0,[z1,z351,z2,z41,z4,z5]),(0,[z81,z2,z3,z554,z4,z5]),(0,[z828,z1,z2,z3,z100,z5]),(0,[z0,z83,z106,z2,z4,z5])]],
   [[(0,[z13,z106,z2,z41,z4,z5]),(0,[z13,z0,z706,z2,z4,z5]),(0,[z1577,z1,z2,z3,z4,z5]),(0,[z450,z1,z2,z35,z3,z5])],[(0,[z18,z2,z1382,z3,z4,z5]),(0,[z18,z1,z2,z3,z389,z5]),(0,[z796,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z1578,z4,z5]),(0,[z13,z18,z2,z3,z92,z5]),(0,[z18,z2,z3,z4,z5,z261]),(0,[z0,z103,z2,z25,z4,z5]),(0,[z13,z0,z2,z3,z1025,z5]),(0,[z0,z39,z25,z99,z4,z5]),(0,[z1160,z0,z2,z3,z4,z5])],[(0,[z417,z29,z2,z3,z4,z5]),(0,[z0,z1051,z2,z3,z4,z5]),(0,[z1579,z1,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z263,z5]),(0,[z303,z1,z106,z2,z4,z56]),(0,[z0,z1580,z2,z3,z4,z5])],[(0,[z393,z2,z3,z41,z4,z5]),(0,[z18,z1,z653,z2,z3,z5]),(0,[z18,z449,z2,z3,z64,z5]),(0,[z107,z1,z183,z2,z4,z5]),(0,[z0,z1067,z25,z3,z4,z5]),(0,[z222,z1,z2,z3,z115,z5]),(0,[z38,z0,z1,z3,z581,z172]),(0,[z0,z2,z1581,z3,z4,z5])],[(0,[z9,z1,z551,z3,z4,z5]),(0,[z1,z2,z3,z442,z41,z5]),(0,[z93,z13,z0,z2,z5,z32]),(0,[z0,z83,z2,z117,z4,z5]),(0,[z0,z1,z2,z171,z263,z5])],[(0,[z1582,z1,z2,z3,z4,z5]),(0,[z0,z77,z239,z3,z4,z5]),(0,[z13,z0,z2,z219,z4,z5]),(0,[z13,z0,z2,z3,z543,z5]),(0,[z1,z1583,z2,z3,z4,z5]),(0,[z187,z0,z25,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z433]),(0,[z270,z1,z10,z2,z3,z5]),(0,[z2,z3,z160,z41,z4,z5]),(0,[z18,z1,z1396,z3,z4,z5]),(0,[z18,z1,z2,z3,z147,z5]),(0,[z14,z0,z2,z3,z325,z5]),(0,[z13,z0,z106,z2,z4,z557]),(0,[z0,z1,z1059,z2,z3,z43])],[(0,[z0,z1,z824,z3,z4,z5]),(0,[z18,z1,z2,z3,z385,z5]),(0,[z1,z367,z2,z41,z4,z5]),(0,[z0,z1584,z2,z3,z4,z5])],[(0,[z0,z1,z2,z1585,z4,z5]),(0,[z1,z45,z2,z41,z4,z5]),(0,[z0,z1586,z2,z3,z4,z5])],[(0,[z250,z1,z2,z3,z4,z5]),(0,[z546,z270,z1,z2,z3,z5]),(0,[z81,z77,z2,z3,z4,z5]),(0,[z0,z1,z28,z507,z4,z5])],[(0,[z222,z1,z2,z3,z4,z5]),(0,[z13,z0,z2,z1496,z4,z5]),(0,[z613,z1,z2,z66,z4,z5]),(0,[z33,z1,z2,z3,z161,z5]),(0,[z0,z2,z3,z4,z5,z1587]),(0,[z0,z1588,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1353]),(0,[z0,z1,z2,z4,z234,z5]),(0,[z0,z1589,z2,z3,z4,z5])],[(0,[z0,z2,z1590,z3,z4,z5]),(0,[z13,z0,z2,z236,z4,z5]),(0,[z0,z2,z721,z90,z4,z5]),(0,[z0,z1,z3,z4,z280,z875]),(0,[z0,z2,z3,z43,z142,z65])],[(0,[z13,z29,z2,z66,z4,z5]),(0,[z1,z2,z892,z66,z4,z5]),(0,[z18,z1,z169,z3,z64,z5]),(0,[z18,z159,z2,z3,z4,z5]),(0,[z13,z229,z2,z3,z4,z5]),(0,[z912,z2,z25,z3,z4,z5]),(0,[z213,z187,z0,z3,z4,z132])],[(0,[z0,z2,z3,z4,z5,z1591]),(0,[z18,z1,z2,z3,z5,z32]),(0,[z18,z1,z2,z3,z161,z5]),(0,[z13,z0,z347,z2,z4,z5]),(0,[z13,z0,z2,z482,z4,z5]),(0,[z1592,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z442,z5,z390])],[(0,[z18,z1,z2,z35,z3,z5]),(0,[z38,z18,z1,z3,z64,z5]),(0,[z13,z0,z917,z3,z4,z5]),(0,[z13,z0,z2,z4,z484,z5]),(0,[z1,z411,z2,z119,z4,z5])]],
   [[(0,[z1550,z0,z2,z3,z4,z5]),(0,[z0,z1187,z2,z3,z4,z5]),(0,[z13,z0,z2,z486,z4,z5]),(0,[z0,z67,z3,z424,z4,z5]),(0,[z13,z0,z2,z413,z4,z5]),(0,[z440,z2,z25,z3,z4,z5]),(0,[z0,z2,z25,z3,z1076,z5]),(0,[z187,z0,z3,z4,z95,z5]),(0,[z222,z1,z106,z2,z4,z5]),(0,[z0,z83,z28,z2,z4,z5])],[(0,[z1,z2,z3,z41,z4,z5]),(0,[z0,z1593,z2,z3,z4,z5]),(0,[z18,z1,z2,z3,z166,z5]),(0,[z0,z77,z351,z67,z4,z5])],[(0,[z13,z0,z2,z3,z17,z5]),(0,[z0,z936,z2,z3,z4,z5]),(0,[z187,z0,z1,z3,z4,z5]),(0,[z450,z2,z25,z3,z4,z5]),(0,[z1594,z0,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1595,z5]),(0,[z40,z2,z120,z25,z4,z5]),(0,[z411,z2,z25,z3,z4,z5]),(0,[z0,z1,z2,z3,z1596,z5]),(0,[z397,z1,z2,z35,z3,z5])],[(0,[z0,z59,z2,z3,z616,z5]),(0,[z1,z45,z2,z54,z4,z5]),(0,[z725,z1,z2,z3,z4,z5])],[(0,[z0,z2,z1597,z3,z4,z5]),(0,[z1,z1598,z2,z3,z4,z5]),(0,[z373,z18,z2,z3,z92,z5]),(0,[z1,z2,z3,z4,z5,z1599]),(0,[z1,z1151,z183,z2,z3,z5])],[(0,[z229,z1,z47,z2,z3,z5])],[(0,[z598,z18,z2,z3,z4,z5]),(0,[z13,z0,z2,z490,z4,z5]),(0,[z0,z26,z2,z25,z117,z4]),(0,[z153,z0,z2,z105,z4,z5]),(0,[z259,z411,z2,z3,z4,z5]),(0,[z358,z1,z188,z3,z4,z5])],[(0,[z0,z1,z2,z1600,z4,z5]),(0,[z0,z1,z2,z3,z1601,z5]),(0,[z19,z1,z2,z321,z66,z5]),(0,[z168,z0,z426,z3,z4,z5]),(0,[z1,z1602,z2,z3,z4,z5]),(0,[z436,z13,z2,z3,z4,z5]),(0,[z0,z2,z3,z1603,z4,z5]),(0,[z0,z2,z3,z1604,z4,z5])],[(0,[z1,z231,z2,z120,z4,z5]),(0,[z13,z18,z2,z120,z4,z5]),(0,[z13,z18,z2,z3,z64,z5]),(0,[z1605,z0,z2,z3,z4,z5])],[(0,[z0,z1,z1447,z3,z4,z5]),(0,[z0,z1,z2,z1606,z3,z4]),(0,[z18,z1,z2,z3,z1137,z5]),(0,[z0,z1,z946,z2,z4,z5]),(0,[z0,z2,z25,z3,z333,z5]),(0,[z0,z84,z2,z3,z64,z5]),(0,[z0,z2,z3,z4,z5,z1607])],[(0,[z1,z2,z3,z241,z21,z5]),(0,[z13,z31,z2,z3,z41,z5]),(0,[z0,z223,z2,z3,z5,z264]),(0,[z13,z358,z2,z3,z4,z5]),(0,[z0,z1,z188,z3,z4,z5])],[(0,[z18,z1,z2,z296,z4,z5]),(0,[z562,z0,z2,z3,z92,z5])],[(0,[z18,z1,z685,z2,z3,z5]),(0,[z13,z0,z2,z424,z4,z5]),(0,[z13,z573,z2,z3,z4,z5]),(0,[z0,z2,z1231,z3,z4,z5]),(0,[z0,z59,z2,z3,z5,z510]),(1,[z1037,z0,z2,z4,z5])],[(0,[z18,z1,z2,z3,z151,z5]),(0,[z1,z2,z3,z4,z5,z1608])],[(0,[z0,z1,z2,z3,z1609,z5]),(0,[z546,z13,z0,z2,z4,z5]),(0,[z1,z2,z41,z4,z1134,z5]),(0,[z0,z1,z2,z3,z1610,z5]),(0,[z0,z1,z39,z611,z4,z5]),(0,[z0,z449,z24,z3,z64,z5])]],
   [[(0,[z0,z1,z2,z1611,z4,z5]),(0,[z0,z959,z2,z3,z4,z5]),(0,[z0,z2,z25,z3,z241,z5]),(0,[z1612,z0,z2,z3,z4,z5]),(0,[z1103,z0,z2,z3,z4,z5]),(0,[z436,z2,z3,z4,z5,z261])],[(0,[z1,z517,z2,z3,z41,z5]),(0,[z18,z2,z25,z3,z4,z5]),(0,[z13,z18,z2,z25,z4,z5]),(0,[z358,z1,z2,z3,z4,z5]),(1,[z880,z2,z41,z4,z5]),(0,[z118,z1,z2,z3,z166,z5]),(0,[z222,z1,z28,z2,z4,z5]),(0,[z436,z1,z2,z3,z263,z5]),(0,[z93,z0,z1,z2,z592,z5]),(0,[z0,z2,z3,z1613,z4,z5])],[(0,[z13,z9,z10,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1614]),(0,[z186,z2,z3,z41,z4,z5]),(0,[z1,z2,z1615,z3,z4,z5]),(0,[z0,z1,z106,z2,z4,z475]),(1,[z0,z2,z721,z4,z5]),(0,[z187,z0,z1,z47,z3,z5])],[(0,[z1,z595,z54,z3,z4,z5]),(0,[z0,z2,z3,z1476,z4,z5]),(1,[z0,z1,z3,z4,z875]),(0,[z1616,z1,z2,z3,z4,z5])],[(0,[z13,z0,z2,z507,z4,z5]),(0,[z38,z0,z438,z3,z4,z172]),(0,[z38,z0,z1,z171,z4,z5]),(0,[z0,z1617,z2,z3,z4,z5])],[(0,[z0,z1,z2,z1568,z4,z5]),(0,[z488,z40,z2,z3,z4,z5]),(0,[z213,z2,z3,z41,z4,z132]),(0,[z1,z3,z41,z4,z5,z125]),(0,[z1,z2,z3,z4,z5,z1618]),(0,[z397,z2,z25,z3,z4,z5])],[(0,[z18,z1,z2,z3,z294,z5]),(0,[z2,z3,z4,z448,z533,z5]),(0,[z13,z411,z2,z3,z4,z5]),(0,[z13,z509,z2,z3,z4,z5]),(0,[z1266,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z741,z4,z5]),(0,[z0,z1,z2,z3,z43,z555])],[(0,[z143,z0,z2,z3,z92,z5]),(0,[z18,z1,z3,z4,z5,z206]),(0,[z353,z0,z1,z486,z4,z5]),(0,[z0,z1,z1619,z3,z4,z5]),(0,[z0,z3,z4,z5,z206,z142])],[(0,[z270,z1,z2,z3,z41,z5]),(0,[z1,z2,z3,z1097,z4,z5]),(0,[z13,z0,z653,z2,z4,z5]),(0,[z0,z2,z25,z721,z4,z5]),(0,[z0,z1,z2,z35,z5,z742])],[(0,[z270,z20,z1,z2,z3,z5]),(0,[z1,z2,z1420,z41,z4,z5]),(0,[z1,z1620,z2,z3,z4,z5]),(0,[z1621,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1622,z5]),(0,[z50,z1,z2,z96,z4,z5])],[(0,[z0,z1,z2,z3,z1623,z5]),(0,[z13,z0,z469,z2,z4,z5]),(0,[z0,z1,z2,z3,z1624,z5]),(0,[z18,z1,z2,z1454,z4,z5]),(0,[z18,z1,z3,z4,z5,z209]),(0,[z13,z18,z2,z3,z76,z5]),(0,[z0,z137,z2,z3,z4,z580]),(0,[z213,z81,z2,z3,z4,z5]),(0,[z0,z1,z27,z1011,z4,z5]),(0,[z0,z1,z135,z3,z4,z875]),(0,[z0,z1,z1059,z2,z3,z4])],[(0,[z9,z393,z2,z3,z4,z5]),(0,[z18,z1,z1458,z3,z4,z5]),(0,[z0,z396,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1625,z5]),(0,[z0,z2,z3,z4,z1626,z5]),(0,[z229,z2,z25,z3,z4,z5]),(0,[z213,z0,z2,z3,z4,z132])],[(0,[z0,z2,z3,z4,z5,z55]),(0,[z1,z2,z35,z199,z105,z5])],[(0,[z13,z2,z41,z105,z4,z5]),(0,[z20,z1,z2,z3,z4,z807]),(0,[z0,z27,z28,z25,z4,z5]),(0,[z0,z449,z3,z4,z280,z5]),(0,[z38,z50,z1,z3,z4,z172])],[(0,[z13,z0,z2,z279,z4,z5]),(0,[z13,z0,z2,z171,z4,z5]),(0,[z0,z2,z25,z3,z483,z5])],[(0,[z0,z668,z2,z66,z4,z5]),(0,[z81,z2,z3,z4,z92,z5])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 16 512 bkA c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 466) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 466).take 459) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 925).take 465) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1390).take 200) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1590)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [466, 459, 465, 200] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 66).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 66).take 63).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 129).take 60).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 189).take 65).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 254).take 60).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 314).take 61).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 375).take 64).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc7 : chunkOK 5 ((bkB.flatten.drop 439).take 68).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc8 : chunkOK 5 ((bkB.flatten.drop 507).take 5).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [66, 63, 60, 65, 60, 61, 64, 68, 5] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_cons pc7 (windowsF_cons pc8 (windowsF_nil pcend)))))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_83387

theorem PEqualNP.Outside.L_meta_83387 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936921768 * 2 ^ 32 + 2861082760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936921768 * 2 ^ 32 + 2861082760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83387.solve
