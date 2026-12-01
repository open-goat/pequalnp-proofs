import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123100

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
  Nat.testBit (3941132928 * 2 ^ 32 + 3936938496) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x000106c2ae056e15#64 ++ 0xefcf0fc7fe3ffe3f#64 : BitVec 128),
   (0x4094715996d316cc#64 ++ 0xb3f4f1f99fd31fcc#64 : BitVec 128),
   (0x2168ba2e1b63a370#64 ++ 0xdbf8fe3e1fe3e3f0#64 : BitVec 128),
   (0x023e003541b801aa#64 ++ 0x1eff003fe1fc03ff#64 : BitVec 128),
   (0x167fdd8001fed800#64 ++ 0xe37fffc001fffc00#64 : BitVec 128),
   (0x0dbfeffffc000000#64 ++ 0x03bffffffe000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0000000000000000 0x0ecf0007e03c023f

def z1 : W := mkw 0x000106c2ae056e15 0xefcf0fc7fe3ffe3f

def z2 : W := mkw 0x023e003541b801aa 0x1eff003fe1fc03ff

def z3 : W := mkw 0x0dbfeffffc000000 0x03bffffffe000000

def z4 : W := mkw 0x167fddb541fed9aa 0xffffffffe1ffffff

def z5 : W := mkw 0x2168ba2e1b63a370 0xdbf8fe3e1fe3e3f0

def z6 : W := mkw 0x4094715996d316cc 0xb3f4f1f99fd31fcc

def z7 : W := mkw 0x0094615994900088 0x13f4f1f99fd003cc

def z8 : W := mkw 0x0fbfeffffdb801aa 0x1ffffffffffc03ff

def z9 : W := mkw 0x167fdd8001fed800 0xe37fffc001fffc00

def z10 : W := mkw 0x4094715996431644 0xa3b4f1f99e031c00

def z11 : W := mkw 0x0094615994000000 0x03b4f1f99e000000

def z12 : W := mkw 0x022a002441b801aa 0x1c4b000661fc03ff

def z13 : W := mkw 0x003e003541200120 0x1aff003fe1e003f0

def z14 : W := mkw 0x0000300812430240 0x93f0f0381fc303c0

def z15 : W := mkw 0x16174580009c5800 0x200701c0001c1c00

def z16 : W := mkw 0x0d81efcabc000000 0x0100ffc01e000000

def z17 : W := mkw 0x2169beeebf67ef75 0xffffffffffffffff

def z18 : W := mkw 0x2141becabe47ee55 0xe100ffc01e03fc00

def z19 : W := mkw 0x166b8c80012cc800 0x400b0e00002ce000

def z20 : W := mkw 0x0000000000046811 0x4c000000002ce033

def z21 : W := mkw 0x000002020a012210 0xcbc80e061e23e230

def z22 : W := mkw 0x000104c0a4044c05 0x240701c1e01c1c0f

def z23 : W := mkw 0x0980227ffc000000 0x0080003ffe000000

def z24 : W := mkw 0x1240100001fed800 0xe040000001fffc00

def z25 : W := mkw 0x01288a2608000000 0x00080e0600000000

def z26 : W := mkw 0x227e103543fba3fa 0xdeff003fe1ffe3ff

def z27 : W := mkw 0x000106c2ae056e15 0xe38f0fc7fe03fc00

def z28 : W := mkw 0x4094715996d316cc 0xbffff1ffffff1fff

def z29 : W := mkw 0x022a002441280122 0x1efb003e61ec03f3

def z30 : W := mkw 0x0028002401200120 0x1af8003e01e003f0

def z31 : W := mkw 0x0d97efdbfc000000 0x0107ffc1fe000000

def z32 : W := mkw 0x2141becabe47ee55 0xefcfffc7fe3ffe3f

def z33 : W := mkw 0x204010000363a370 0xd840000001e3e3f0

def z34 : W := mkw 0x0100aa0a18000000 0x0100fe001e000000

def z35 : W := mkw 0x0014410000901000 0x200401c000101c00

def z36 : W := mkw 0x023e003541b801aa 0x0c0f0007e03c003f

def z37 : W := mkw 0x0000320a1a432250 0xdbf8fe3e1fe3e3f0

def z38 : W := mkw 0x0401cd8000000000 0x0100ffc000000000

def z39 : W := mkw 0x023f06f7efbd6fbf 0xffff0fffffffffff

def z40 : W := mkw 0x237eba3f5bfba3fa 0xdbf8fe3e1fe3e3f0

def z41 : W := mkw 0x023e003541b801aa 0x1cb0003fe1c003ff

def z42 : W := mkw 0x0980227ffc0001aa 0x1c80003ffe0003ff

def z43 : W := mkw 0x0d81efcabe056e15 0xefcfffc7fe3ffe3f

def z44 : W := mkw 0x1ffffffffdfed800 0xe3fffffffffffc00

def z45 : W := mkw 0x21688a260920a130 0x48080e060020e030

def z46 : W := mkw 0x409441518490148c 0x200401c180101c0c

def z47 : W := mkw 0x023e0075c7b907ae 0xbfff01ffffff1fff

def z48 : W := mkw 0x4080714896431644 0xa100f1c01e031c00

def z49 : W := mkw 0x0200000001b801aa 0x1c40000001fc03ff

def z50 : W := mkw 0x16174591409c588a 0x240701c1e01c1c0f

def z51 : W := mkw 0x1dfffffffc46d800 0xe3bffffffe03fc00

def z52 : W := mkw 0x000106c2ae056e15 0xe1000fc01e03fc00

def z53 : W := mkw 0x2140ba0a1a43a250 0xc100fe001e03e000

def z54 : W := mkw 0x023e000001b80000 0x027f000001fc0000

def z55 : W := mkw 0x0d81effffc000000 0x0180fffffe000000

def z56 : W := mkw 0x0068880001208000 0x40080e000020e000

def z57 : W := mkw 0x2168b82c11628160 0x1030f03801c001c0

def z58 : W := mkw 0x377fffae1bfffb70 0xfbfffffe1ffffff0

def z59 : W := mkw 0x2100322e1a432370 0x9bf0f03e1fc303f0

def z60 : W := mkw 0x4094515186d316cc 0xb04401c181d31fcc

def z61 : W := mkw 0x2168b82c11628160 0x1af8f03e01e003f0

def z62 : W := mkw 0x0d2b8ee6ec000000 0x038f0fc7fe000000

def z63 : W := mkw 0x0068980001628000 0xc378fe0001e3e000

def z64 : W := mkw 0x1441dd800046d800 0xe100ffc00003fc00

def z65 : W := mkw 0x0080614894000000 0x0100f1c01e000000

def z66 : W := mkw 0x0014000000900000 0x0274000001d00000

def z67 : W := mkw 0x42967159d6db16ce 0xb7f7f1f9ffdf1fcf

def z68 : W := mkw 0x0dabefeefc000000 0x010bffc67e000000

def z69 : W := mkw 0x4000100002d316cc 0xb040000001d31fcc

def z70 : W := mkw 0x409441518691168c 0xa3c401c19e131e0c

def z71 : W := mkw 0x40802059960106cc 0x108000399e0003cc

def z72 : W := mkw 0x013eaa3f58000000 0x03bffe3ffe000000

def z73 : W := mkw 0x0001068228046811 0xef4f0fc6603ffc33

def z74 : W := mkw 0x0000304896430644 0xb3f4f1f99fd31fcc

def z75 : W := mkw 0x409577dbbed77edd 0xffffffffffffffff

def z76 : W := mkw 0x1ffef93d51fa9000 0x0030f03801c00000

def z77 : W := mkw 0x569745d1849c5c8c 0x200701c1801c1c0c

def z78 : W := mkw 0x56fffdd997ffdecc 0xf3fffff99fffffcc

def z79 : W := mkw 0x237e8a3749b8a1ba 0x5eff0e3fe1fce3ff

def z80 : W := mkw 0x0028002401200120 0x0808000600200030

def z81 : W := mkw 0x0000000002010200 0x83c000001e030200

def z82 : W := mkw 0x0128aa2e18000000 0x03b8fe3e1e000000

def z83 : W := mkw 0x0cbf45f5e4000000 0x02bf01ffe0000000

def z84 : W := mkw 0x400000000090148c 0x2000000000101c0c

def z85 : W := mkw 0x098126fffe056e15 0xefcf0ffffe3ffe3f

def z86 : W := mkw 0x204010000243a250 0xc00000000003e000

def z87 : W := mkw 0x0d2baeae78000000 0x03bbfe3e7e000000

def z88 : W := mkw 0x0e9745d1e498008a 0x040701c1e01c000f

def z89 : W := mkw 0x022a002441280122 0x0c0b0006602c0033

def z90 : W := mkw 0x167fdda441fed922 0xef7fffc661fffc33

def z91 : W := mkw 0x376b8ea6092ce930 0x480b0e06002ce030

def z92 : W := mkw 0x1641dd8001fed800 0xe140ffc001fffc00

def z93 : W := mkw 0x000106c2ae056e15 0xe3c40fc19e13fe0c

def z94 : W := mkw 0x2100222e1a012370 0x1880003e1e0003f0

def z95 : W := mkw 0x00000242ae012615 0xafc401c7fe131e3f

def z96 : W := mkw 0x000106822a056a11 0xcfcb0e067e2fe233

def z97 : W := mkw 0x0d80e90810000000 0x0000f00000000000

def z98 : W := mkw 0x0001048000044800 0xe34f0fc0003ffc00

def z99 : W := mkw 0x167fdfc2affffe15 0xefffffc7fffffe3f

def z100 : W := mkw 0x166b8c80012cc800 0xe34f0fc0003ffc00

def z101 : W := mkw 0x21688a260b21a330 0xcbc80e061e23e230

def z102 : W := mkw 0x0100222e18000000 0x0080003e1e000000

def z103 : W := mkw 0x0000000000000000 0x0000000000000000

def z104 : W := mkw 0x003e003540000000 0x02bf003fe0000000

def z105 : W := mkw 0x237eba3f5bfba3fa 0xdffffe3fffffe3ff

def z106 : W := mkw 0x163f458001bc5800 0x227f01c001fc1c00

def z107 : W := mkw 0x167fcd80012cc800 0x433fffc0002ce000

def z108 : W := mkw 0x2100220a1a012250 0x000000001e000000

def z109 : W := mkw 0x000106c2ac044c05 0x278f0fc7fe1c1c0f

def z110 : W := mkw 0x409577dbbed77edd 0xf3f4fff99fd3ffcc

def z111 : W := mkw 0x2ffffffffffba3fa 0xdfffffffffffe3ff

def z112 : W := mkw 0x167fdd8001fed9aa 0xff7fffc001ffffff

def z113 : W := mkw 0x42be717dd7fb17ee 0xbffff1ffffff1fff

def z114 : W := mkw 0x0129aeeebe056e15 0xeffffffffe3ffe3f

def z115 : W := mkw 0x0014001100900088 0x12f4003981d003cc

def z116 : W := mkw 0x257fffae1b63a370 0xdbfffffe1fe3e3f0

def z117 : W := mkw 0x127e100001fed800 0xe27f000001fffc00

def z118 : W := mkw 0x567fdd8003ffdecc 0xf37fffc001ffffcc

def z119 : W := mkw 0x0001068228046811 0x4c0b0e06602ce033

def z120 : W := mkw 0x00000035400001aa 0x1c80003fe00003ff

def z121 : W := mkw 0x0dbfeffffe056e15 0xeffffffffe3ffe3f

def z122 : W := mkw 0x167ed90001fa9000 0x0030f00001c00000

def z123 : W := mkw 0x1e9745d1e49c5800 0x200701c1e01c1c00

def z124 : W := mkw 0x000104c0a6054e05 0xa7c701c1fe1f1e0f

def z125 : W := mkw 0x4094715996d316cc 0xb130f1f81fc31dc0

def z126 : W := mkw 0x023e003541b801aa 0x1030003801c001c0

def z127 : W := mkw 0x0980224abc000000 0x000000001e000000

def z128 : W := mkw 0x000002020a056e15 0xefc80e061e3ffe3f

def z129 : W := mkw 0x2168ba2e1b63a370 0xd130fe381fc3e1c0

def z130 : W := mkw 0x0128aa2e19200120 0x1bf8fe3e1fe003f0

def z131 : W := mkw 0x0c03048060000000 0x0003000060000000

def z132 : W := mkw 0x063fcd8001b80000 0x037fffc001fc0000

def z133 : W := mkw 0x61d4fb5b9ed3b6dc 0xf3f4fff99fd3ffcc

def z134 : W := mkw 0x0dbfeffffc000000 0x0ffffffffe3c023f

def z135 : W := mkw 0x0980203d50000000 0x0000003800000000

def z136 : W := mkw 0x206810240363a370 0xdaf8003e01e3e3f0

def z137 : W := mkw 0x000106c2ac000000 0x0fcf0fc7fe3c023f

def z138 : W := mkw 0x000002020a012210 0xc1000e001e03e000

def z139 : W := mkw 0x0dbee93d50000000 0x0030f03800000000

def z140 : W := mkw 0x00000242ae012615 0x0c800007fe00023f

def z141 : W := mkw 0x0068980001628000 0x0030f00001c00000

def z142 : W := mkw 0x4080714896431644 0xb3f0f1f81fc31fc0

def z143 : W := mkw 0x053fefae18000000 0x03bffffe1e000000

def z144 : W := mkw 0x2dffeffffd20a130 0x4bbffffffe20e030

def z145 : W := mkw 0x0980227ffe012615 0x0c80003ffe00023f

def z146 : W := mkw 0x0000004086010604 0xa3c401c19e131e0c

def z147 : W := mkw 0x167fdf8229fef811 0xef7fffc661fffc33

def z148 : W := mkw 0x0fbfeffffdb801aa 0x13bfffffffc001c0

def z149 : W := mkw 0x61fcfb7f9ff3b7fc 0xfbfcffff9ff3fffc

def z150 : W := mkw 0x4094515184d2148c 0xa374f1c181d31c0c

def z151 : W := mkw 0x2168ba2e1b63a370 0x18b0f03e1fc003f0

def z152 : W := mkw 0x2dffffffff63a370 0xdbffffffffe3e3f0

def z153 : W := mkw 0x0dbfeffffc0001aa 0x1fbffffffe0003ff

def z154 : W := mkw 0x0dbfefcabc000000 0x033fffc01e000000

def z155 : W := mkw 0x4dbffffffed316cc 0xb3ffffffffd31fcc

def z156 : W := mkw 0x44bffdd996d316cc 0xb3fffff99fd31fcc

def z157 : W := mkw 0x0d9767fffc000000 0x008701fffe000000

def z158 : W := mkw 0x023e002441b80122 0x0e7f000661fc0033

def z159 : W := mkw 0x0014001100900088 0x1eff003fe1fc03ff

def z160 : W := mkw 0x0028002401200120 0x1eff003fe1fc03ff

def z161 : W := mkw 0x4080204896010644 0x000000001e000000

def z162 : W := mkw 0x2168ba2e1962a170 0x5838fe3e01e0e1f0

def z163 : W := mkw 0x0028002401200120 0x1030003801c001c0

def z164 : W := mkw 0x00000000000001aa 0x1c000000000003ff

def z165 : W := mkw 0x2100223f5a0123fa 0x1c80003ffe0003ff

def z166 : W := mkw 0x167fddb541fed9aa 0xf37ffff801fffdc0

def z167 : W := mkw 0x1455dd8000d6d800 0xe374ffc001d3fc00

def z168 : W := mkw 0x0001048002056e15 0xef4f0fc0003ffe3f

def z169 : W := mkw 0x0c9745d1e4000000 0x000701c1e0000000

def z170 : W := mkw 0x0dbfeffffc000000 0x0130fff81e000000

def z171 : W := mkw 0x0001068228000000 0x000b0e0660000000

def z172 : W := mkw 0x4d95ffdbbed316cc 0xb3f4fff99fd31fcc

def z173 : W := mkw 0x166bdd80016ed800 0xe10bffc0002ffc00

def z174 : W := mkw 0x000106c2ae056e15 0xe34f0fc01e3ffc00

def z175 : W := mkw 0x0d3f8eb768000000 0x02bf0e3fe0000000

def z176 : W := mkw 0x0f3f8eb769b801aa 0x1eff0e3fe1fc03ff

def z177 : W := mkw 0x16174580009c5800 0xe34f0fc0003ffc00

def z178 : W := mkw 0x0128a82c10000000 0x0030f03800000000

def z179 : W := mkw 0x0d2b8ee6ee056e15 0xefcf0fc7fe3ffe3f

def z180 : W := mkw 0x0094615996010604 0xa3f4f1f99e131e0c

def z181 : W := mkw 0x41bcfb7f9ed316cc 0xb3fcffff9fd31fcc

def z182 : W := mkw 0x0014510000d21000 0x0030f00001c00000

def z183 : W := mkw 0x2100226ebe012775 0x1c80003ffe0003ff

def z184 : W := mkw 0x00000242ae012615 0x0ecf0007fe3c023f

def z185 : W := mkw 0x2168b82c1363a370 0xd870f03801e3e3f0

def z186 : W := mkw 0x1401458000045800 0x200001c000001c00

def z187 : W := mkw 0x023e00354098008a 0x06bf003fe01c000f

def z188 : W := mkw 0x0d81efcabc000000 0x038fffc7fe000000

def z189 : W := mkw 0x003f06f7ee056e15 0xefff0ffffe3ffe3f

def z190 : W := mkw 0x1441dd800046d800 0xe34fffc0003ffc00

def z191 : W := mkw 0x4fbffffffffb17ee 0xbfffffffffff1fff

def z192 : W := mkw 0x21fcfb7f9f63a370 0xdbfcffff9fe3e3f0

def z193 : W := mkw 0x0014510000d21000 0xa374f1c001d31c00

def z194 : W := mkw 0x167ed90001fa9000 0x027ff00001fc0000

def z195 : W := mkw 0x104010000046d800 0xe00000000003fc00

def z196 : W := mkw 0x0d2b8ea668000000 0x000b0e0660000000

def z197 : W := mkw 0x0dbeeb7ffc000000 0x00b0f03ffe000000

def z198 : W := mkw 0x0028000001200000 0x0278000001e00000

def z199 : W := mkw 0x4c9775d9f6d316cc 0xb3f7f1f9ffd31fcc

def z200 : W := mkw 0x0000000000000000 0xa34401c000131c00

def z201 : W := mkw 0x021600114098008a 0x04070001e01c000f

def z202 : W := mkw 0x09be227ffc000000 0x02bf003ffe000000

def z203 : W := mkw 0x0dbee97dd4000000 0x03b4f1f99e000000

def z204 : W := mkw 0x0000000002056e15 0xeecf0007e03ffe3f

def z205 : W := mkw 0x0dbfeffffc044800 0xe3fffffffe3ffc00

def z206 : W := mkw 0x022b06e6ef2d6f37 0xefcf0fc7fe3ffe3f

def z207 : W := mkw 0x023f06c2afbd6e15 0xefff0fc7fffffe3f

def z208 : W := mkw 0x423e103543fb17ee 0xbeff003fe1ff1fff

def z209 : W := mkw 0x167fdd8001fed800 0xe130ffc001c3fc00

def z210 : W := mkw 0x1469dd800166d800 0xe378ffc001e3fc00

def z211 : W := mkw 0x409441518490148c 0x32f401f981d01fcc

def z212 : W := mkw 0x3240100003fffb70 0xf840000001fffff0

def z213 : W := mkw 0x16fffdd995fed800 0xe3fffff99ffffc00

def z214 : W := mkw 0x204010000367ef75 0xfc40000001ffffff

def z215 : W := mkw 0x0200000001b801aa 0x1ecf0007e1fc03ff

def z216 : W := mkw 0x043fcd8000000000 0x033fffc000000000

def z217 : W := mkw 0x2dfffffffd628160 0x13bfffffffc001c0

def z218 : W := mkw 0x003c003501b001a8 0x1afc003f81f003fc

def z219 : W := mkw 0x0d018e8228000000 0x00000e0000000000

def z220 : W := mkw 0x167f8cb541bcc9aa 0x5eff0e3fe1fce3ff

def z221 : W := mkw 0x54d5fdd996d7decc 0xf3f4fff99fd3ffcc

def z222 : W := mkw 0x023f048001bc4800 0xe37f0fc001fffc00

def z223 : W := mkw 0x60d4715997f3b7fc 0xfbf4f1f99ff3fffc

def z224 : W := mkw 0x1fbfeffffc9c5800 0x23bffffffe1c1c00

def z225 : W := mkw 0x2140b80810428040 0x0000f00000000000

def z226 : W := mkw 0x0000000000900088 0x1040000001d003cc

def z227 : W := mkw 0x0dbfeffffc900088 0x13ffffffffd003cc

def z228 : W := mkw 0x0000200810000000 0x03b0f0381e000000

def z229 : W := mkw 0x6194737f9ed337fc 0xbbf4f1ff9fd31ffc

def z230 : W := mkw 0x023f04f5e5bc4daf 0x3eff01ffe1fc1fff

def z231 : W := mkw 0x0dbfeffffc046811 0x4fbffffffe2ce033

def z232 : W := mkw 0x0000000002012210 0xc84000000023e230

def z233 : W := mkw 0x000106c2ac000000 0x038f0fc7fe000000

def z234 : W := mkw 0x2368ba2e1bfba3fa 0xdff8fe3e1fffe3ff

def z235 : W := mkw 0x1240100001fa9000 0x0000000001c00000

def z236 : W := mkw 0x2dfefb3f5b63a370 0xdbf8fe3e1fe3e3f0

def z237 : W := mkw 0x40000000020106cc 0x10000000000003cc

def z238 : W := mkw 0x0000020208000000 0x03880e061e000000

def z239 : W := mkw 0x0128aa2e1a012210 0xcbf8fe3e1e23e230

def z240 : W := mkw 0x1440d90000429000 0x0000f00000000000

def z241 : W := mkw 0x1657558001fed800 0xe04701c001fffc00

def z242 : W := mkw 0x023e0277efb927bf 0x1eff003ffffc03ff

def z243 : W := mkw 0x023e510001fa1000 0xa37ff1c001ff1c00

def z244 : W := mkw 0x000106c2ac044800 0xe3cf0fc7fe3ffc00

def z245 : W := mkw 0x2168aa2e1920a130 0x4bb8fe3e1e20e030

def z246 : W := mkw 0x0015558000d65800 0xe37fffc001fffc00

def z247 : W := mkw 0x0fbfeffffdb80000 0x03fffffffffc0000

def z248 : W := mkw 0x0001068228046811 0x4ecf0e07e03ce23f

def z249 : W := mkw 0x237eb83d51fa81ea 0x1030f03801c001c0

def z250 : W := mkw 0x377efb2e1bfbb370 0xdbf8fe3e1fe3e3f0

def z251 : W := mkw 0x4094715996d316cc 0xa104f1c19e131c0c

def z252 : W := mkw 0x0d2b8ea668046811 0x4c0b0e06602ce033

def z253 : W := mkw 0x0cbfcdd1e4000000 0x033fffc1e0000000

def z254 : W := mkw 0x5240100003ffdecc 0xf040000001ffffcc

def z255 : W := mkw 0x1240100003fffe15 0xec40000001fffe3f

def z256 : W := mkw 0x2de9ffeebf63a370 0xdbf8fffe1fe3e3f0

def z257 : W := mkw 0x1f7fdfa669fed800 0xe37fffc661fffc00

def z258 : W := mkw 0x0dbfeffffe056e15 0xe3bffffffe03fc00

def z259 : W := mkw 0x4080714896431644 0xa3c4f1c19e131e0c

def z260 : W := mkw 0x0000000002056e15 0xec400000003ffe3f

def z261 : W := mkw 0x2100222e1a012370 0xdbc80e3e1e23e3f0

def z262 : W := mkw 0x4dbef93d50d210c8 0x1030f03801c001c0

def z263 : W := mkw 0x4200100003fb17ee 0xbc40000001ff1fff

def z264 : W := mkw 0x400116c2aed77edd 0xffcf0fc7ffffffff

def z265 : W := mkw 0x2168ba2e1b63a370 0xdffffe3fffffe3ff

def z266 : W := mkw 0x409575d9b6d75ecd 0xb7f7f1f9ffdf1fcf

def z267 : W := mkw 0x003e000000000000 0x023f000000000000

def z268 : W := mkw 0x0c8145c0a4000000 0x000001c000000000

def z269 : W := mkw 0x027e983541fa81aa 0xdffffe3fe1ffe3ff

def z270 : W := mkw 0x2980227ffe012370 0x1880003ffe0003f0

def z271 : W := mkw 0x0d95efdbbc000000 0x03b4fff99e000000

def z272 : W := mkw 0x4094411100901088 0x0000000000000000

def z273 : W := mkw 0x2240100003fba3fa 0xdc40000001ffe3ff

def z274 : W := mkw 0x4dbffffffe431644 0xa3bffffffe031c00

def z275 : W := mkw 0x0168ba2e19628000 0xc3f8fe3e1fe3e000

def z276 : W := mkw 0x0da9efeebc000000 0x03b8fffe1e000000

def z277 : W := mkw 0x000106c2ae012210 0xcbcf0fc7fe23e230

def z278 : W := mkw 0x0001048000000000 0x030f0fc000000000

def z279 : W := mkw 0x0216000000980000 0x00070000001c0000

def z280 : W := mkw 0x4094711910d210c8 0x1030f03801c001c0

def z281 : W := mkw 0x377fff8a1bfffa50 0xe37fffc01ffffc00

def z282 : W := mkw 0x023e000001b801aa 0x1e7f000001fc03ff

def z283 : W := mkw 0x166b8ec2af2dee15 0xefcf0fc7fe3ffe3f

def z284 : W := mkw 0x0094611910000000 0x0030f03800000000

def z285 : W := mkw 0x2d6bbeae7b63a370 0xdbfbfe3e7fe3e3f0

def z286 : W := mkw 0x043fcfc2ac000000 0x03bfffc7fe000000

def z287 : W := mkw 0x377ffdac11fed960 0xf37ffff801fffdc0

def z288 : W := mkw 0x000106c2ae056e15 0xe5070fc1fe1ffc0f

def z289 : W := mkw 0x409547d3ae957e9d 0xefcf0fc7fe3ffe3f

def z290 : W := mkw 0x0dbeeb3f58000000 0x03b8fe3e1e000000

def z291 : W := mkw 0x1fffffcabdfed800 0xe37fffc01ffffc00

def z292 : W := mkw 0x043fcdb540000000 0x03bfffffe0000000

def z293 : W := mkw 0x12000000009c5800 0x20000000001c1c00

def z294 : W := mkw 0x2dfef93d51628160 0x1030f03801c001c0

def z295 : W := mkw 0x217cfb2e1bf3b370 0xfbfcfffe1ff3fff0

def z296 : W := mkw 0x167fdd8001fed800 0xefffffc7e1fffe3f

def z297 : W := mkw 0x2000000002012370 0x18000000000003f0

def z298 : W := mkw 0x0000100002430240 0x9040000001c303c0

def z299 : W := mkw 0x000002428e012614 0xebcc0fc79e33fe3c

def z300 : W := mkw 0x0000000002056e15 0xe00000000003fc00

def z301 : W := mkw 0x0000000000000000 0x024f0000003c0000

def z302 : W := mkw 0x167fdda401fed920 0xfbfffffe01fffff0

def z303 : W := mkw 0x1441dfc2ae47fe15 0xefcfffc7fe3ffe3f

def z304 : W := mkw 0x000106c2ae012615 0x0f8f0fc7fe00023f

def z305 : W := mkw 0x0001048000044800 0xe1000fc00003fc00

def z306 : W := mkw 0x00be617dd4000000 0x03bff1fffe000000

def z307 : W := mkw 0x023e003541b801aa 0x127f003801fc01c0

def z308 : W := mkw 0x2168ba6ebf63a775 0xdff8fe3fffe3e3ff

def z309 : W := mkw 0x00000035400001aa 0x1ecf003fe03c03ff

def z310 : W := mkw 0x0014710812d31240 0xb3f4f1f81fd31fc0

def z311 : W := mkw 0x6040100003f3b7fc 0xf840000001f3fffc

def z312 : W := mkw 0x0000000000000000 0x028f0007e0000000

def z313 : W := mkw 0x2dc1ffcabe43a250 0xc100ffc01e03e000

def z314 : W := mkw 0x000104c086054e04 0xe3cf0fc19e3ffe0c

def z315 : W := mkw 0x0000004086010604 0xafcf01c7fe3f1e3f

def z316 : W := mkw 0x00000242ae012615 0xcfc80e07fe23e23f

def z317 : W := mkw 0x0129aeeebc000000 0x03bffffffe000000

def z318 : W := mkw 0x01bceb7f9c000000 0x03bcffff9e000000

def z319 : W := mkw 0x2168aa2e1b21a370 0x58880e3e1e20e3f0

def z320 : W := mkw 0x40be717dd6d316cc 0xb3fff1ffffd31fcc

def z321 : W := mkw 0x0dbee93d50000000 0x02bff03fe0000000

def z322 : W := mkw 0x0014001100900088 0x1030003801c001c0

def z323 : W := mkw 0x4dbef97dd6d316cc 0xb3f4f1f99fd31fcc

def z324 : W := mkw 0x0d2a882440000000 0x0000000000000000

def z325 : W := mkw 0x0028002400000000 0x02b8003e00000000

def z326 : W := mkw 0x0014001100000000 0x02b4003980000000

def z327 : W := mkw 0x0200000001b80000 0x0040000001fc0000

def z328 : W := mkw 0x408000518400048c 0x000000018000000c

def z329 : W := mkw 0x0000300810420040 0x1030f03801c001c0

def z330 : W := mkw 0x0d3fcfa668000000 0x033fffc660000000

def z331 : W := mkw 0x0200000001b801aa 0x1000000001c001c0

def z332 : W := mkw 0x000002020a012210 0x088000061e000230

def z333 : W := mkw 0x167ed93541fa91aa 0x1030f03801c001c0

def z334 : W := mkw 0x0228002401b801aa 0x1ef8003e01fc03ff

def z335 : W := mkw 0x408126dbbe056edd 0xffcf0ffffe3fffff

def z336 : W := mkw 0x0dbfeffffd200120 0x1bffffffffe003f0

def z337 : W := mkw 0x161747c2ae9d7e15 0xefcf0fc7fe3ffe3f

def z338 : W := mkw 0x0014511100d21088 0xb3f4f1f981d31fcc

def z339 : W := mkw 0x0000000000000000 0x02c400018010020c

def z340 : W := mkw 0x00699c800166c800 0xe37fffc001fffc00

def z341 : W := mkw 0x0001048000044800 0xefcf0fc7e03ffe3f

def z342 : W := mkw 0x4dbffffffed77edd 0xffffffffffffffff

def z343 : W := mkw 0x409461599490148c 0x23b4f1f99e101c0c

def z344 : W := mkw 0x167fdd8001fed800 0x2037f1c001dc1c00

def z345 : W := mkw 0x002a002440000000 0x000b000660000000

def z346 : W := mkw 0x163f45b541bc59aa 0x3eff01ffe1fc1fff

def z347 : W := mkw 0x00140035409001aa 0x1ef4003fe1d003ff

def z348 : W := mkw 0x1dc1ffcabc46d800 0xe100ffc01e03fc00

def z349 : W := mkw 0x000106c2ae056e15 0xebc80fc61e23fe30

def z350 : W := mkw 0x167fdfc2affffe15 0xe37fffc01ffffc00

def z351 : W := mkw 0x023e003541b801aa 0x1af8003e01e003f0

def z352 : W := mkw 0x56fffdc897ffde44 0xe37fffc01ffffc00

def z353 : W := mkw 0x127e103541fed9aa 0xfeff003fe1ffffff

def z354 : W := mkw 0x000106c2ae056e15 0x2c8701c7fe1c1e3f

def z355 : W := mkw 0x210126eebe056f75 0xffcf0ffffe3fffff

def z356 : W := mkw 0x6180227f9e0127fc 0x1880003f9e0003fc

def z357 : W := mkw 0x021706d3ee9d6e9f 0xefcf0fc7fe3ffe3f

def z358 : W := mkw 0x043fcfc2ae056e15 0xefffffc7fe3ffe3f

def z359 : W := mkw 0x0dbfeffffc044c05 0x27bffffffe1c1c0f

def z360 : W := mkw 0x08800051e4000000 0x00000001e0000000

def z361 : W := mkw 0x4000300812d316cc 0xb3f0f0381fd31fcc

def z362 : W := mkw 0x04bfedd994000000 0x03bffff99e000000

def z363 : W := mkw 0x4014101102d316cc 0xb2f4003981d31fcc

def z364 : W := mkw 0x0000001100000088 0x10800039800003cc

def z365 : W := mkw 0x0200000001280122 0x0c000000002c0033

def z366 : W := mkw 0x409577dbbed316cc 0xb3ffffffffd31fcc

def z367 : W := mkw 0x237eb83d51fa81ea 0x1efff03fe1fc03ff

def z368 : W := mkw 0x0000002400000120 0x1880003e000003f0

def z369 : W := mkw 0x21689a260b63a370 0xd8480e0601e3e3f0

def z370 : W := mkw 0x61c0fb4a9e43b654 0xe100ffc01e03fc00

def z371 : W := mkw 0x1241148001fed800 0xe34f0fc001fffc00

def z372 : W := mkw 0x6168ba2e1bf3b7fc 0xfbf8fe3e1ff3fffc

def z373 : W := mkw 0x56fffdfdd7ffdfee 0xffffffffffffffff

def z374 : W := mkw 0x4dbfeffffc90148c 0x23bffffffe101c0c

def z375 : W := mkw 0x4094715994d210c8 0x13b4f1f99fc001c0

def z376 : W := mkw 0x40942059969106cc 0x12f400399fd003cc

def z377 : W := mkw 0x4080305996d316cc 0xb0c000399fd31fcc

def z378 : W := mkw 0x16030480000c4800 0x00030000000c0000

def z379 : W := mkw 0x00000035400001aa 0x10000038000001c0

def z380 : W := mkw 0x0000000000000000 0xc3480e000023e000

def z381 : W := mkw 0x4094735bbed336dd 0xbff4f1ffffd31fff

def z382 : W := mkw 0x61fcfb3f1bf3b3f8 0xdbf8fe3e1fe3e3f0

def z383 : W := mkw 0x0028880000000000 0x0338fe0000000000

def z384 : W := mkw 0x56fef91911fa90c8 0x1030f03801c001c0

def z385 : W := mkw 0x0dbffffffcd21000 0xa3ffffffffd31c00

def z386 : W := mkw 0x2168b82c13638360 0x93f0f0381fc303c0

def z387 : W := mkw 0x0000000000000000 0x04070001e01c000f

def z388 : W := mkw 0x2169beae3b67eb71 0xdffbfe3e7fefe3f3

def z389 : W := mkw 0x4000100002431644 0xa000000000031c00

def z390 : W := mkw 0x0fbfeffffc98008a 0x07bffffffe1c000f

def z391 : W := mkw 0x1657dd8000ded800 0xe107ffc0001ffc00

def z392 : W := mkw 0x063fcdb541b801aa 0x1fffffffe1fc03ff

def z393 : W := mkw 0x0c9765d9f4000000 0x03b7f1f9fe000000

def z394 : W := mkw 0x00000242ae012615 0x000000001e000000

def z395 : W := mkw 0x2168b82c11628160 0xd378fe3801e3e1c0

def z396 : W := mkw 0x000106c2ae056e15 0xed0b0fc67e2ffc33

def z397 : W := mkw 0x377ef92c11fa9160 0x1030f03801c001c0

def z398 : W := mkw 0x2140ba2e1a43a370 0xd980fe3e1e03e3f0

def z399 : W := mkw 0x163fcd80009c5800 0x233fffc0001c1c00

def z400 : W := mkw 0x023e003543bd6fbf 0xfeff003fe1ffffff

def z401 : W := mkw 0x1268980001fed800 0xe378fe0001fffc00

def z402 : W := mkw 0x00000277ee0127bf 0x1c80003ffe0003ff

def z403 : W := mkw 0x40946159969116cc 0x308401f99e101fcc

def z404 : W := mkw 0x21688a260920a130 0x5af80e3e01e0e3f0

def z405 : W := mkw 0x000104c0a4044c05 0xe74f0fc1e03ffc0f

def z406 : W := mkw 0x4080710810421040 0x0000f00000000000

def z407 : W := mkw 0x0000000001200120 0x1840000001e003f0

def z408 : W := mkw 0x023e003541280122 0x0ebf003fe02c0033

def z409 : W := mkw 0x77ffffff9ffffffc 0xfbffffff9ffffffc

def z410 : W := mkw 0x023f06f7edb801aa 0x1fff0ffffffc03ff

def z411 : W := mkw 0x167ed93541fa91aa 0x1efff03fe1fc03ff

def z412 : W := mkw 0x167fdd8003fffe15 0xef7fffc001fffe3f

def z413 : W := mkw 0x0dbffffffe430240 0x93ffffffffc303c0

def z414 : W := mkw 0x167fddb541fed800 0xe3ffffffe1fffc00

def z415 : W := mkw 0x4080714896d316cc 0xb140f1c01fd31fcc

def z416 : W := mkw 0x166b9c8001fed800 0xe04b0e0001fffc00

def z417 : W := mkw 0x4dbfeffffe0106cc 0x13bffffffe0003cc

def z418 : W := mkw 0x167fdd8001fed800 0x403bfe0001ece000

def z419 : W := mkw 0x0f2b8ea669280122 0x0c0b0e06602c0033

def z420 : W := mkw 0x1f6b8ea6692cc800 0x400b0e06602ce000

def z421 : W := mkw 0x0900022668000000 0x0000000660000000

def z422 : W := mkw 0x0068982401628120 0xdbf8fe3e01e3e3f0

def z423 : W := mkw 0x09a8aa7ffc000000 0x03b8fe3ffe000000

def z424 : W := mkw 0x167fdf820bfffa10 0xebffffc61ffffe30

def z425 : W := mkw 0x4000100002d77edd 0xfc40000001ffffff

def z426 : W := mkw 0x0001068228046811 0x40000e000000e000

def z427 : W := mkw 0x0001048000044800 0x200701c0001c1c00

def z428 : W := mkw 0x0000020228002011 0x0c00000660000033

def z429 : W := mkw 0x000106c2ae056e15 0xed400fc01e3ffe3f

def z430 : W := mkw 0x00699ec2af67ee15 0xefffffc7fffffe3f

def z431 : W := mkw 0x023e000001b80000 0x0eff0007e1fc023f

def z432 : W := mkw 0x167fddc0a5fedc05 0xe77fffc1e1fffc0f

def z433 : W := mkw 0x2168ba6e9f63a774 0xfbfcffff9ff3fffc

def z434 : W := mkw 0x1ffffdbd51fed800 0xe37ffff801fffc00

def z435 : W := mkw 0x161745c0a49c5c05 0x240701c1e01c1c0f

def z436 : W := mkw 0x022b06a6692c6933 0x4c0b0e06602ce033

def z437 : W := mkw 0x0000000000044800 0xe0400000003ffc00

def z438 : W := mkw 0x56fef95997fb96cc 0xb3f4f1f99fd31fcc

def z439 : W := mkw 0x2dfffffffe43a250 0xc3bffffffe03e000

def z440 : W := mkw 0x000106c2ae056e15 0xed800fc7fe03fe3f

def z441 : W := mkw 0x0bbe227ffdb801aa 0x1eff003ffffc03ff

def z442 : W := mkw 0x047fdd8001628000 0xc37fffc001e3e000

def z443 : W := mkw 0x204116c2af67ef75 0xffcf0fc7ffffffff

def z444 : W := mkw 0x54c1fdc89647de44 0xe100ffc01e03fc00

def z445 : W := mkw 0x003e003540900088 0x12ff003fe1d003cc

def z446 : W := mkw 0x167fdfc2adfed800 0xe3ffffc7fffffc00

def z447 : W := mkw 0x0001048020044801 0x04030000600c0003

def z448 : W := mkw 0x4080225bbe0126dd 0x1c80003ffe0003ff

def z449 : W := mkw 0x408177cabe477e55 0xe100ffc01e03fc00

def z450 : W := mkw 0x002906e6af256f35 0xffff0fffffffffff

def z451 : W := mkw 0x4094715994d214cc 0x3034f1f981d01dcc

def z452 : W := mkw 0x4294715997fb17ee 0xbff4f1f99fff1fff

def z453 : W := mkw 0x377fffbf5bfffbfa 0xffffffffffffffff

def z454 : W := mkw 0x2168882401208120 0x0000000000000000

def z455 : W := mkw 0x009567dbbc000000 0x03bffffffe000000

def z456 : W := mkw 0x0fbee93d51b801aa 0x1030f03801c001c0

def z457 : W := mkw 0x0000000000000000 0x0ac8000600200230

def z458 : W := mkw 0x4c9745d1e490148c 0x200701c1e0101c0c

def z459 : W := mkw 0x1441dfc2ae47fe15 0xe100ffc01e03fc00

def z460 : W := mkw 0x0000000000000000 0x12f0003801c003c0

def z461 : W := mkw 0x236a8a264928a132 0x4c0b0e06602ce033

def z462 : W := mkw 0x1fffeffffd2cc800 0x43bffffffe2ce000

def z463 : W := mkw 0x56ffddd185fedc8c 0xe37fffc181fffc0c

def z464 : W := mkw 0x00000242ae056e15 0xecc00007fe3ffe3f

def z465 : W := mkw 0x033eaa3f59b801aa 0x1ffffe3ffffc03ff

def z466 : W := mkw 0x0000000000044c05 0x24000000001c1c0f

def z467 : W := mkw 0x2168ba2e19628160 0x13b8fe3e1fc001c0

def z468 : W := mkw 0x022a000001280000 0x000b0000002c0000

def z469 : W := mkw 0x42964151c498148e 0x240701c1e01c1c0f

def z470 : W := mkw 0x0214001101b801aa 0x1ef4003981fc03ff

def z471 : W := mkw 0x0000100000420000 0x8370f00001c30000

def z472 : W := mkw 0x204012020b63a370 0xdbc80e061fe3e3f0

def z473 : W := mkw 0x56ffffdbbffffedd 0xffffffffffffffff

def z474 : W := mkw 0x023e003541b801aa 0x1c3b003e61ec01f3

def z475 : W := mkw 0x043fcd8000044800 0xe37fffc0003ffc00

def z476 : W := mkw 0x000106c2ac046811 0x4f8f0fc7fe2ce033

def z477 : W := mkw 0x001557c2aed77e15 0xefffffc7fffffe3f

def z478 : W := mkw 0x40fcf95997f396cc 0xf3fcfff99ff3ffcc

def z479 : W := mkw 0x204000000120a130 0x480000000020e030

def z480 : W := mkw 0x0216001141b801aa 0x1c470001e1fc03ff

def z481 : W := mkw 0x0016001140000000 0x00070001e0000000

def z482 : W := mkw 0x1617558000de5800 0xa377f1c001df1c00

def z483 : W := mkw 0x003e003540000000 0x0eff003fe03c023f

def z484 : W := mkw 0x043ec90000000000 0x0030f00000000000

def z485 : W := mkw 0x147fdd800046d800 0xe33fffc00003fc00

def z486 : W := mkw 0x023e02374bb923ba 0xdfff0e3fffffe3ff

def z487 : W := mkw 0x4094715996d316cc 0x10b0f0399fc003cc

def z488 : W := mkw 0x167fdff7efffffbf 0xffffffffffffffff

def z489 : W := mkw 0x61e8fb6e9f63b774 0xfbf8fffe1fe3fff0

def z490 : W := mkw 0x376bbeae1b6feb70 0xdbfbfe3e1fefe3f0

def z491 : W := mkw 0x0000004086010604 0xa10001c01e031c00

def z492 : W := mkw 0x0000020208002010 0x48080e060020e030

def z493 : W := mkw 0x023e513541fa11aa 0xbffff1ffe1ff1fff

def z494 : W := mkw 0x0000000002012615 0x0c0000000000023f

def z495 : W := mkw 0x022a002441280122 0x0ecf0007e03c023f

def z496 : W := mkw 0x000104c0a6056e15 0xec4701c1e03ffe3f

def z497 : W := mkw 0x4094711910d210c8 0xb374f1f801d31dc0

def z498 : W := mkw 0x023e303d53fb03ea 0x9ffff03fffff03ff

def z499 : W := mkw 0x2168ba2e1a43a250 0xc3b8fe3e1e03e000

def z500 : W := mkw 0x40802059960106cc 0xb3c401f99e131fcc

def z501 : W := mkw 0x0040100001628000 0xc040000001e3e000

def z502 : W := mkw 0x166b9c80016ec800 0xc37bfe0001efe000

def z503 : W := mkw 0x0ebf45f5e5b801aa 0x1eff01ffe1fc03ff

def z504 : W := mkw 0x0014410000000000 0x0334f1c000000000

def z505 : W := mkw 0x1ffffffffdfed9aa 0xffffffffffffffff

def z506 : W := mkw 0x204030081363a370 0xdbf0f0381fe3e3f0

def z507 : W := mkw 0x042b8c8000000000 0x000b0e0000000000

def z508 : W := mkw 0x21698ea62924e931 0x4c0b0e06602ce033

def z509 : W := mkw 0x167fdd9141fed88a 0xe77fffc1e1fffc0f

def z510 : W := mkw 0x0dbfeffffe012615 0x0fbffffffe00023f

def z511 : W := mkw 0x4994737ffed316cc 0xb3f4f1ffffd31fcc

def z512 : W := mkw 0x409545d1a4945c8d 0x240701c1e01c1c0f

def z513 : W := mkw 0x0000004084000000 0x038401c19e000000

def z514 : W := mkw 0x124116c2affffe15 0xefcf0fc7fffffe3f

def z515 : W := mkw 0x12400000012cc800 0x40000000002ce000

def z516 : W := mkw 0x0000100000d21000 0xa040000001d31c00

def z517 : W := mkw 0x167fdd8001fa9000 0x033fffc001c00000

def z518 : W := mkw 0x0000004086010604 0x008000019e00020c

def z519 : W := mkw 0x2169beae1b67eb70 0xfbfffffe1ffffff0

def z520 : W := mkw 0x3ffffffffffffb70 0xfbfffffffffffff0

def z521 : W := mkw 0x000106c2ac000000 0x01000fc01e000000

def z522 : W := mkw 0x21408a020800a010 0x40000e000000e000

def z523 : W := mkw 0x000106c2ae056e15 0x4c8b0e07fe2ce23f

def z524 : W := mkw 0x4000104086d316cc 0xb3c401c19fd31fcc

def z525 : W := mkw 0x043fdd8000d21000 0xa37fffc001d31c00

def z526 : W := mkw 0x4980227ffe0106cc 0x1080003ffe0003cc

def z527 : W := mkw 0x00280035412001aa 0x1ef8003fe1e003ff

def z528 : W := mkw 0x023e000001b80000 0x0030000001c00000

def z529 : W := mkw 0x0fbee93d51b801aa 0x1efff03fe1fc03ff

def z530 : W := mkw 0x00689a020b63a210 0xcbf8fe061fe3e230

def z531 : W := mkw 0x177fffae19fed800 0xe3fffffe1ffffc00

def z532 : W := mkw 0x0200003541b801aa 0x1cc0003fe1fc03ff

def z533 : W := mkw 0x0094715994d21000 0xa3f4f1f99fd31c00

def z534 : W := mkw 0x0000000002010604 0xa040000000131e0c

def z535 : W := mkw 0x0c9747d3ec000000 0x038f0fc7fe000000

def z536 : W := mkw 0x40bc717d97f317ec 0xbbfcf1ff9ff31ffc

def z537 : W := mkw 0x0c9745d1e4044c05 0x240701c1e01c1c0f

def z538 : W := mkw 0x0000000000000000 0x0c800007e000023f

def z539 : W := mkw 0x0000004086056e15 0xefc401c19e3ffe3f

def z540 : W := mkw 0x002802260b212330 0xdbf80e3e1fe3e3f0

def z541 : W := mkw 0x4080414084001404 0x200001c000001c00

def z542 : W := mkw 0x023e003541b80000 0x02ff003fe1fc0000

def z543 : W := mkw 0x00000242ac000000 0x00800007fe000000

def z544 : W := mkw 0x2140ba0a1a43a250 0xd3f0fe381fc3e3c0

def z545 : W := mkw 0x167ed90001fed800 0xe070f00001fffc00

def z546 : W := mkw 0x166b8ca4412cc922 0x4c0b0e06602ce033

def z547 : W := mkw 0x2140322e1b63a370 0xd8c0003e1fe3e3f0

def z548 : W := mkw 0x007cd90001f29000 0xe37cffc001f3fc00

def z549 : W := mkw 0x0dabaefffc000000 0x008b0e3ffe000000

def z550 : W := mkw 0x023e003541b801aa 0x12bf003fe1c001c0

def z551 : W := mkw 0x4094714896d31644 0xa374f1c01fd31c00

def z552 : W := mkw 0x023e001101b80088 0x12ff003981fc03cc

def z553 : W := mkw 0x000000114000008a 0x04000001e000000f

def z554 : W := mkw 0x023f04b541bc49aa 0xffff0fffe1ffffff

def z555 : W := mkw 0x000104c0a4044c05 0x2ecf01c7e03c1e3f

def z556 : W := mkw 0x2100202c10000160 0x10000038000001c0

def z557 : W := mkw 0x4d81ffcabe431644 0xa100ffc01e031c00

def z558 : W := mkw 0x4000100000d210c8 0x1000000001c001c0

def z559 : W := mkw 0x003e003540000000 0x0030003800000000

def z560 : W := mkw 0x0202000040080002 0x04030000600c0003

def z561 : W := mkw 0x0dbfeffffe010604 0xa3fffffffe131e0c

def z562 : W := mkw 0x000104c0a4000000 0x000701c1e0000000

def z563 : W := mkw 0x4094715996d77edd 0xfff4f1f99fffffff

def z564 : W := mkw 0x237fbeffffffefff 0xffffffffffffffff

def z565 : W := mkw 0x001506d3ae956e9d 0xffff0fffffffffff

def z566 : W := mkw 0x003e0035400001aa 0x1ebf003fe00003ff

def z567 : W := mkw 0x5fffffffffffdecc 0xf3ffffffffffffcc

def z568 : W := mkw 0x000136cabe476e55 0xffffffffffffffff

def z569 : W := mkw 0x0094415184000000 0x000401c180000000

def z570 : W := mkw 0x022a002441280122 0x0000000000000000

def z571 : W := mkw 0x023e003541b801aa 0x1c70003801fc03ff

def z572 : W := mkw 0x233e223f5bb923fa 0x1eff003ffffc03ff

def z573 : W := mkw 0x02160035409801aa 0x1c87003fe01c03ff

def z574 : W := mkw 0x0001048000044800 0x400b0e00002ce000

def z575 : W := mkw 0x0000004084000404 0x200401c180101c0c

def z576 : W := mkw 0x0000000000000000 0x0c0b0006602c0033

def z577 : W := mkw 0x42be717dd7fb17ee 0xb3f4f1f99fd31fcc

def z578 : W := mkw 0x0014301912d302c8 0x93f4f0399fd303cc

def z579 : W := mkw 0x000106822a056e15 0xec4b0e06603ffe3f

def z580 : W := mkw 0x023f06b769bc69bb 0x5eff0e3fe1fce3ff

def z581 : W := mkw 0x0080205994000000 0x008000399e000000

def z582 : W := mkw 0x1254510001fed800 0xe374f1c001fffc00

def z583 : W := mkw 0x000106c2ac046c15 0x6c0f0fc7e03cfc3f

def z584 : W := mkw 0x0dfffffffd628000 0xc3ffffffffe3e000

def z585 : W := mkw 0x2128aa2e1a012370 0x1bb8fe3e1e0003f0

def z586 : W := mkw 0x0c9747d3ee056e15 0xefcf0fc7fe3ffe3f

def z587 : W := mkw 0x003f06f7ec000000 0x03bf0ffffe000000

def z588 : W := mkw 0x4094711912d312c8 0x93f0f0381fc303c0

def z589 : W := mkw 0x217eba3f5b63a370 0xdbfffe3fffe3e3f0

def z590 : W := mkw 0x021704d1e49c4c8f 0x240701c1e01c1c0f

def z591 : W := mkw 0x0094715996430240 0x93f4f1f99fc303c0

def z592 : W := mkw 0x0fbfeffffd280122 0x0fbffffffe2c0033

def z593 : W := mkw 0x021600114098008a 0x0ecf0007e03c023f

def z594 : W := mkw 0x0dbfedfdf4000000 0x0037f1f9e0000000

def z595 : W := mkw 0x3368ba2e1bfffb70 0xfbf8fe3e1ffffff0

def z596 : W := mkw 0x569775d996df5ecc 0xb3f7f1f99fdf1fcc

def z597 : W := mkw 0x0000000000000000 0x0c400000003c023f

def z598 : W := mkw 0x000106c2ae010604 0xa3cf0fc7fe131e0c

def z599 : W := mkw 0x02be617dd5b801aa 0x1ffff1fffffc03ff

def z600 : W := mkw 0x236aba2e5b6ba372 0xdffbfe3e7fefe3f3

def z601 : W := mkw 0x023e002401b80120 0x1aff003e01fc03f0

def z602 : W := mkw 0x0068b80813638240 0xd3f8fe381fe3e3c0

def z603 : W := mkw 0x0d81efcabe056e15 0xe100ffc01e03fc00

def z604 : W := mkw 0x40802019100000c8 0x10000038000001c0

def z605 : W := mkw 0x0c96411140000000 0x0000000000000000

def z606 : W := mkw 0x000106f7ee056fbf 0xffcf0ffffe3fffff

def z607 : W := mkw 0x0000510000421000 0xa100f1c000031c00

def z608 : W := mkw 0x42be713d51fa11ea 0x1030f03801c001c0

def z609 : W := mkw 0x367fdd8003fffb70 0xfb7fffc001fffff0

def z610 : W := mkw 0x2168ba2e1b63a370 0xc908fe061e23e030

def z611 : W := mkw 0x000104c0a4044c05 0x200001c000001c00

def z612 : W := mkw 0x166a880001288000 0x0000000000000000

def z613 : W := mkw 0x0200000003bd6fbf 0xfc40000001ffffff

def z614 : W := mkw 0x167fdd9101fed888 0xf3fffff981ffffcc

def z615 : W := mkw 0x409575d996d75ecc 0xf3fffff99fffffcc

def z616 : W := mkw 0x2140ba0a1a43a250 0xcbc8fe061e23e230

def z617 : W := mkw 0x0dbfcff7ec000000 0x000f0fc7e0000000

def z618 : W := mkw 0x42be207dd7b907ee 0x1eff003ffffc03ff

def z619 : W := mkw 0x61fcf97d97f397ec 0xb3f4f1f99fd31fcc

def z620 : W := mkw 0x1240100001fed9aa 0xfc40000001ffffff

def z621 : W := mkw 0x56fffd9911fed8c8 0xf37ffff801fffdc0

def z622 : W := mkw 0x0000002440000122 0x0c00000660000033

def z623 : W := mkw 0x40803059964306cc 0x93f0f0399fc303cc

def z624 : W := mkw 0x2dbfeffffe012370 0x1bbffffffe0003f0

def z625 : W := mkw 0x2d6b8ea66920a130 0x480b0e066020e030

def z626 : W := mkw 0x61e8ba7f9f63a7fc 0xdbf8fe3f9fe3e3fc

def z627 : W := mkw 0x42be4175c5b815ae 0x3eff01ffe1fc1fff

def z628 : W := mkw 0x166b8e82292ce811 0x4c0b0e06602ce033

def z629 : W := mkw 0x3569ffae1b67fb70 0xfbf8fffe1fe3fff0

def z630 : W := mkw 0x0994637ffc000000 0x03b4f1fffe000000

def z631 : W := mkw 0x021600114098008a 0x16f70039e1dc03cf

def z632 : W := mkw 0x4094735b9ed336dc 0xfbfcffff9ff3fffc

def z633 : W := mkw 0x0040980000428000 0xc100fe000003e000

def z634 : W := mkw 0x022a0035412801aa 0x1c8b003fe02c03ff

def z635 : W := mkw 0x4094711912d316cc 0xb070f03801d31fcc

def z636 : W := mkw 0x023e003541b801aa 0x12f4003981d003cc

def z637 : W := mkw 0x40807159964316cc 0xb180f1f99e031fcc

def z638 : W := mkw 0x40946159960106cc 0x13b4f1f99e0003cc

def z639 : W := mkw 0x167fddc087ffde04 0xe3ffffc19ffffe0c

def z640 : W := mkw 0x020106c2afbd6fbf 0xffcf0fc7ffffffff

def z641 : W := mkw 0x0014001100900088 0x000400018010000c

def z642 : W := mkw 0x020000000098008a 0x04000000001c000f

def z643 : W := mkw 0x1616410000981000 0x0000000000000000

def z644 : W := mkw 0x61fcf93d11f291e8 0x1030f03801c001c0

def z645 : W := mkw 0x2140ba0a1b63a370 0xd940fe001fe3e3f0

def z646 : W := mkw 0x00000040a4000405 0x04000001e000000f

def z647 : W := mkw 0x0014514086d31604 0xa3f4f1c19fd31e0c

def z648 : W := mkw 0x2dffffffff67ef75 0xffffffffffffffff

def z649 : W := mkw 0x0fbfefffffbd6fbf 0xffffffffffffffff

def z650 : W := mkw 0x42bf77ffffff7fff 0xffffffffffffffff

def z651 : W := mkw 0x3541ff8a1a47fa50 0xe100ffc01e03fc00

def z652 : W := mkw 0x377fdfa609fef930 0xeb7fffc601fffc30

def z653 : W := mkw 0x0000200812010240 0x108000381e0003c0

def z654 : W := mkw 0x021600114098008a 0x0000000000000000

def z655 : W := mkw 0x377fffeebfffff75 0xffffffffffffffff

def z656 : W := mkw 0x6dfffffffff3b7fc 0xfbfffffffff3fffc

def z657 : W := mkw 0x21698ee6af25ef35 0xefcf0fc7fe3ffe3f

def z658 : W := mkw 0x4094717dd6d317ee 0xbff4f1ffffd31fff

def z659 : W := mkw 0x0000300812430240 0x8100f0001e030000

def z660 : W := mkw 0x2169beeebf63a370 0xdbffffffffe3e3f0

def z661 : W := mkw 0x1ffffffffffffe15 0xeffffffffffffe3f

def z662 : W := mkw 0x63fefb7fdffbb7fe 0xffffffffffffffff

def z663 : W := mkw 0x408177cabe477e55 0xefcfffc7fe3ffe3f

def z664 : W := mkw 0x42be713d51fa11ea 0x1efff03fe1fc03ff

def z665 : W := mkw 0x21689a260962a130 0xcb78fe0601e3e030

def z666 : W := mkw 0x0128ba2e1a430240 0x93f8fe3e1fc303c0

def z667 : W := mkw 0x4dbffffffcd210c8 0x13bfffffffc001c0

def z668 : W := mkw 0x167ed90001fa9000 0xa374f1c001d31c00

def z669 : W := mkw 0x206898000363a370 0xdb78fe0001e3e3f0

def z670 : W := mkw 0x0000003540000000 0x0080003fe0000000

def z671 : W := mkw 0x1ffffffffdfa9000 0x03bfffffffc00000

def z672 : W := mkw 0x009567dbbe056e15 0xeffffffffe3ffe3f

def z673 : W := mkw 0x0417458000000000 0x000701c000000000

def z674 : W := mkw 0x0dbfefbf78000000 0x003bfe3e60000000

def z675 : W := mkw 0x000106820a056a10 0xebcf0fc61e3ffe30

def z676 : W := mkw 0x2168ba3f5b63a3fa 0xdff8fe3fffe3e3ff

def z677 : W := mkw 0x167f8c8001bcc800 0x427f0e0001fce000

def z678 : W := mkw 0x2128222e1b212370 0x1af8003e1fe003f0

def z679 : W := mkw 0x027e980001fa8000 0xc37ffe0001ffe000

def z680 : W := mkw 0x0028302c13630360 0x9bf8f03e1fe303f0

def z681 : W := mkw 0x42be715997fb16cc 0xb3fff1f99fff1fcc

def z682 : W := mkw 0x2040100001628160 0x1000000001c001c0

def z683 : W := mkw 0x61fdffffbff7fffd 0xffffffffffffffff

def z684 : W := mkw 0x4080207dd60107ee 0x1c80003ffe0003ff

def z685 : W := mkw 0x217cba3f1bf3a3f8 0xdbfcfe3f9ff3e3fc

def z686 : W := mkw 0x2168ba0a1b63a250 0xc378fe001fe3e000

def z687 : W := mkw 0x167fcd8001bcd800 0x600f0fc0003cfc00

def z688 : W := mkw 0x098126fffc000000 0x038f0ffffe000000

def z689 : W := mkw 0x0dbfedbd50000000 0x033ffff800000000

def z690 : W := mkw 0x023e003541b801aa 0x14370039e1dc01cf

def z691 : W := mkw 0x0dbfeffffe012210 0xcbfffffffe23e230

def z692 : W := mkw 0x14418c800004c800 0x40000e000000e000

def z693 : W := mkw 0x1effddd1e5fed800 0xe37fffc1e1fffc00

def z694 : W := mkw 0x2169beeebf67ef75 0xfbf8fffe1fe3fff0

def z695 : W := mkw 0x4094711910d210c8 0x12f4f03981d003cc

def z696 : W := mkw 0x167ffd8813ffda40 0xf3fffff81fffffc0

def z697 : W := mkw 0x000002020a012210 0xcfcf0e07fe3fe23f

def z698 : W := mkw 0x167ed90001fa9000 0xc378fe0001e3e000

def z699 : W := mkw 0x2100022608002130 0x0800000600000030

def z700 : W := mkw 0x2168ba2e1b67ef75 0xfff8fe3e1fffffff

def z701 : W := mkw 0x52d4715997ffdecc 0xf3f4f1f99fffffcc

def z702 : W := mkw 0x29e8ba7fff63a370 0xdbf8fe3fffe3e3f0

def z703 : W := mkw 0x001400518691068c 0xb3f401f99fd31fcc

def z704 : W := mkw 0x4014510002d316cc 0xb374f1c001d31fcc

def z705 : W := mkw 0x023e001141b8008a 0x067f0001e1fc000f

def z706 : W := mkw 0x237eba2e1bfba370 0xdbfffe3e1fffe3f0

def z707 : W := mkw 0x2168ba2e1b63a370 0x58b8fe3e1fe0e3f0

def z708 : W := mkw 0x167fdda441fed922 0xfffffffe61fffff3

def z709 : W := mkw 0x204114c0a767ef75 0xfc4701c1e1ffffff

def z710 : W := mkw 0x4014101102d77edd 0xfeff003fe1ffffff

def z711 : W := mkw 0x3240100003fffbfa 0xfc40000001ffffff

def z712 : W := mkw 0x0dbfefeefc000000 0x033fffc67e000000

def z713 : W := mkw 0x09beaa7ffc000000 0x03bffe3ffe000000

def z714 : W := mkw 0x00bce95994000000 0x03bcfff99e000000

def z715 : W := mkw 0x40946159940000c8 0x13b4f1f99e0001c0

def z716 : W := mkw 0x053fefeebc000000 0x03bffffffe000000

def z717 : W := mkw 0x09be637ffc000000 0x03bff1fffe000000

def z718 : W := mkw 0x013caa3f18900088 0x13fcfe3f9fd003cc

def z719 : W := mkw 0x0014101102d302c8 0x92f4003981d303cc

def z720 : W := mkw 0x0d95efcabc000000 0x0334ffc01e000000

def z721 : W := mkw 0x1441dd800046d800 0xe107ffc0001ffc00

def z722 : W := mkw 0x0028202c10000000 0x03b8f03e1e000000

def z723 : W := mkw 0x2168ba2e1b63a370 0xdff8fe3e1fffe3ff

def z724 : W := mkw 0x0d80e94894000000 0x0100f1c01e000000

def z725 : W := mkw 0x01a8eb6e9c000000 0x03b8fffe1e000000

def z726 : W := mkw 0x0128aa2e19200120 0x13b8fe3e1fc001c0

def z727 : W := mkw 0x1e7fdd8061fed800 0xe37fffc061fffc00

def z728 : W := mkw 0x4094715996d316cc 0xb3b4f1f99fc31dc0

def z729 : W := mkw 0x0fbeeb3f59b801aa 0x1bf8fe3e1fe003f0

def z730 : W := mkw 0x0328aa2e19b801aa 0x1ff8fe3e1ffc03ff

def z731 : W := mkw 0x42aa716cd76b1766 0xad0bf1c67e2f1c33

def z732 : W := mkw 0x1455dd800046d800 0xe334ffc00003fc00

def z733 : W := mkw 0x1441dd8000d6d800 0xe140ffc001d3fc00

def z734 : W := mkw 0x35698ea60924e930 0x48080e060020e030

def z735 : W := mkw 0x2168b82c13638360 0xd3f8fe381fe3e3c0

def z736 : W := mkw 0x0000200810000000 0x0100f0001e000000

def z737 : W := mkw 0x0094615994000088 0x13b4f1f99e0003cc

def z738 : W := mkw 0x0401cfc2ac000000 0x038fffc7fe000000

def z739 : W := mkw 0x00bf67fffc000000 0x03bffffffe000000

def z740 : W := mkw 0x000106c2ac044800 0xefcf0fc7fe3ffe3f

def z741 : W := mkw 0x0094614894000000 0x0334f1c01e000000

def z742 : W := mkw 0x567fdd8001fed8c8 0xf37fffc001fffdc0

def z743 : W := mkw 0x227e103543fba3fa 0xd870003801e3e3f0

def z744 : W := mkw 0x0128aa2e18002010 0x4bb8fe3e1e20e030

def z745 : W := mkw 0x0dbfeffffc046811 0x43bffffffe00e000

def z746 : W := mkw 0x3240100003fffa50 0xe040000001fffc00

def z747 : W := mkw 0x023e413541b801aa 0x1ffff1ffe1fc03ff

def z748 : W := mkw 0x1fffeffffdbcd800 0x63bffffffe3cfc00

def z749 : W := mkw 0x167fdd9141fed9aa 0xff7fffc1e1ffffff

def z750 : W := mkw 0x327e103543fffbfa 0xfeff003fe1ffffff

def z751 : W := mkw 0x2168ba2e1a43a250 0xd3f8fe3e1fc3e3c0

def z752 : W := mkw 0x0dbfeffffc046811 0x4ffffffffe3ce23f

def z753 : W := mkw 0x61fccb778db0b5bc 0x680c0fc78030fc3c

def z754 : W := mkw 0x0ebf65fdf5b801aa 0x1ffff1fffffc03ff

def z755 : W := mkw 0x0128aa2e18000000 0x0ffffe3ffe3c023f

def z756 : W := mkw 0x0d95efdbbc900088 0x13f4fff99fd003cc

def z757 : W := mkw 0x0994635bbc000000 0x03b4f1f99e000000

def z758 : W := mkw 0x4000100002d316cc 0xb2f0003801d31fcc

def z759 : W := mkw 0x0094615994000000 0x0130f1f81e000000

def z760 : W := mkw 0x0d81effffc000000 0x0100fff81e000000

def z761 : W := mkw 0x0d81efcabc046811 0x4d0bffc67e2ce033

def z762 : W := mkw 0x0dbee97dd4000000 0x00b0f0399e000000

def z763 : W := mkw 0x0d3fcfe6ec000000 0x03bfffc7fe000000

def z764 : W := mkw 0x00bc617d94000000 0x03bcf1ff9e000000

def z765 : W := mkw 0x2168ba2e1b63a370 0xdbfffe3e1fffe3f0

def z766 : W := mkw 0x0f2b8ea6692c6933 0x4c0b0e06602ce033

def z767 : W := mkw 0x167edb42affbb615 0x0cb0f007ffc0023f

def z768 : W := mkw 0x0014414084000000 0x03b4f1c19e000000

def z769 : W := mkw 0x40947159d6d316ce 0xb7f4f1f9ffd31fcf

def z770 : W := mkw 0x206898000363a370 0xd8480e0001e3e3f0

def z771 : W := mkw 0x0dbfeffffc046c15 0x6fbffffffe3cfc3f

def z772 : W := mkw 0x009567dbbc000000 0x03b4fff99e000000

def z773 : W := mkw 0x1fbfeffffc9c5c05 0x27bffffffe1c1c0f

def z774 : W := mkw 0x000106820a056a10 0xefcf0fc7fe3ffe3f

def z775 : W := mkw 0x167fdd8001fed800 0xe3ffffc7e1fffc00

def z776 : W := mkw 0x0094615994900088 0x13b4f1f99fc001c0

def z777 : W := mkw 0x40807159964316cc 0xb3f0f1f99fc31fcc

def z778 : W := mkw 0x227e100003fba370 0xda7f000001ffe3f0

def z779 : W := mkw 0x4094715996d316cc 0x30b4f1f99fd01fcc

def z780 : W := mkw 0x1dc1efcabc04c800 0x4100ffc01e00e000

def z781 : W := mkw 0x2100224abe012655 0x000000001e000000

def z782 : W := mkw 0x063fcd8001bc4800 0xe37fffc001fffc00

def z783 : W := mkw 0x124116c2adfed800 0xe3cf0fc7fffffc00

def z784 : W := mkw 0x0f3e883541b801aa 0x1eff003fe1fc03ff

def z785 : W := mkw 0x2368ba2e1b6ba372 0xdff8fe3e1fefe3f3

def z786 : W := mkw 0x0fbfeffffc980000 0x03bffffffe1c0000

def z787 : W := mkw 0x0128ba2e1a432250 0xdbf8fe3e1fe3e3f0

def z788 : W := mkw 0x2140ba0a1a43a250 0xd130fe381fc3e1c0

def z789 : W := mkw 0x236aba2e1b6ba370 0xdbfbfe3e1fefe3f0

def z790 : W := mkw 0x0014711912d312c8 0xb3f4f1f99fd31fcc

def z791 : W := mkw 0x1469dd800166d800 0xe37fffc001fffc00

def z792 : W := mkw 0x0dbfeffffc000000 0x03b4fff99e000000

def z793 : W := mkw 0x0068980001628000 0xe37cffc001f3fc00

def z794 : W := mkw 0x1bc0327ffdfed800 0xe0c0003ffffffc00

def z795 : W := mkw 0x2cd755d1e763a370 0xd84701c1e1e3e3f0

def z796 : W := mkw 0x1641dd8000ded800 0xe100ffc0001ffc00

def z797 : W := mkw 0x409461599490148c 0x33f4f1f99fd01fcc

def z798 : W := mkw 0x377ef93d51fa91ea 0x1030f03801c001c0

def z799 : W := mkw 0x027e883541b881aa 0x5eff0e3fe1fce3ff

def z800 : W := mkw 0x1441ddb54046d9aa 0xfd80ffffe003ffff

def z801 : W := mkw 0x0dbfefeebc000000 0x03bffffe1e000000

def z802 : W := mkw 0x0054d90000d29000 0xe374ffc001d3fc00

def z803 : W := mkw 0x167fdd8001fed800 0xe33fffc001c3fc00

def z804 : W := mkw 0x167fdda441fed9aa 0xff7fffc661ffffff

def z805 : W := mkw 0x0128aa2e18000120 0x1bb8fe3e1e0003f0

def z806 : W := mkw 0x0fbfeffffc080002 0x07bffffffe0c0003

def z807 : W := mkw 0x08946159f4000000 0x03b4f1f9fe000000

def z808 : W := mkw 0x0fbfeffffc9801aa 0x1fbffffffe1c03ff

def z809 : W := mkw 0x013ceb2e18000000 0x03bcfffe1e000000

def z810 : W := mkw 0x409461599490148c 0x2104f1c19e101c0c

def z811 : W := mkw 0x2168ba0a1b63a250 0xd3f8fe381fe3e3c0

def z812 : W := mkw 0x4dbfeffffc90148c 0x33ffffffffd01fcc

def z813 : W := mkw 0x167fddb541fed9aa 0xf130fff801c3fdc0

def z814 : W := mkw 0x61c1ffcabe47fe55 0xe100ffc01e03fc00

def z815 : W := mkw 0x4095779b38d678d9 0x5c3bfe3e61ece1f3

def z816 : W := mkw 0x0dbfeffffc000122 0x0fbffffffe000033

def z817 : W := mkw 0x3fffeffffd2ce930 0x4bbffffffe2ce030

def z818 : W := mkw 0x0228002401b801aa 0x1eff003fe1fc03ff

def z819 : W := mkw 0x4dbfeffffc001404 0x23bffffffe001c00

def z820 : W := mkw 0x4094715996d316cc 0xbbfcf1ff9ff31ffc

def z821 : W := mkw 0x2240100003ffefff 0xfc40000001ffffff

def z822 : W := mkw 0x00298c8000044800 0xe37fffc0003ffc00

def z823 : W := mkw 0x409567dbbc945c8d 0x27bffffffe1c1c0f

def z824 : W := mkw 0x40001000024316cc 0xb000000000031fcc

def z825 : W := mkw 0x2dffeffffd24e931 0x4fbffffffe2ce033

def z826 : W := mkw 0x1fbfeffffdbc5800 0x23fffffffffc1c00

def z827 : W := mkw 0x1fbfeffffc0c4800 0x03bffffffe0c0000

def z828 : W := mkw 0x043fcd8002056e15 0xef7fffc0003ffe3f

def z829 : W := mkw 0x4dbfeffffc901088 0x03bffffffe000000

def z830 : W := mkw 0x2169bcecb566cd65 0x3437f1f9e1dc1dcf

def z831 : W := mkw 0x104010000247fe15 0xec400000003ffe3f

def z832 : W := mkw 0x2356ba1b5adba2da 0xc507fe01fe1fe00f

def z833 : W := mkw 0x4080714896431644 0xb3f4f1f99fd31fcc

def z834 : W := mkw 0x0128aa2e1b212330 0xdbf8fe3e1fe3e3f0

def z835 : W := mkw 0x1ffef93d51fa91aa 0x1030f03801c001c0

def z836 : W := mkw 0x4094515186d316cc 0xb2f401f981d31fcc

def z837 : W := mkw 0x2168ba2e1b63a370 0xdffbfe3e7fefe3f3

def z838 : W := mkw 0x42be413541b811aa 0x1eff003fe1fc03ff

def z839 : W := mkw 0x4094715996d316cc 0xb134f1f99fd31dcc

def z840 : W := mkw 0x4001148002d75ecc 0xf34f0fc001ffffcc

def z841 : W := mkw 0x56fef93d51fa91ea 0x1030f03801c001c0

def z842 : W := mkw 0x0128aa0a18000000 0x0338fe001e000000

def z843 : W := mkw 0x0014610810000000 0x03b4f1f81e000000

def z844 : W := mkw 0x03beeb7fddb801aa 0x1ffffffffffc03ff

def z845 : W := mkw 0x204010000363a370 0xdc40000001ffe3ff

def z846 : W := mkw 0x2dc1ffcabe47ee55 0xe100ffc01e03fc00

def z847 : W := mkw 0x166b8ea6692ce933 0x4c0b0e06602ce033

def z848 : W := mkw 0x166bdd80016ed800 0xe100ffc00003fc00

def z849 : W := mkw 0x167fdda401fed800 0xe3fffffe01fffc00

def z850 : W := mkw 0x1643dd80004ed800 0xe103ffc0000ffc00

def z851 : W := mkw 0x0094615994000000 0x03bff1fffe000000

def z852 : W := mkw 0x0bbe227fffb927bf 0x1eff003ffffc03ff

def z853 : W := mkw 0x1669dd8001fed800 0xe378ffc001fffc00

def z854 : W := mkw 0x0dabefeefc000000 0x0100ffc01e000000

def z855 : W := mkw 0x2100226e9e012774 0x1880003f9e0003fc

def z856 : W := mkw 0x4094715994d214cc 0x33b4f1f99fd01dcc

def z857 : W := mkw 0x0d2baeeefc000000 0x03bffffffe000000

def z858 : W := mkw 0x0fbeeb3f59b801aa 0x1ffffe3ffffc03ff

def z859 : W := mkw 0x0080205994000000 0x03b0f0399e000000

def z860 : W := mkw 0x2168ba2e1b63a370 0xdbfcfe3f9ff3e3fc

def z861 : W := mkw 0x0dbfeffffc000000 0x00b7f1fffe000000

def z862 : W := mkw 0x1441dd800046d800 0xe10bffc0002ffc00

def z863 : W := mkw 0x0f81efcabdb801aa 0x1d40ffc01ffc03ff

def z864 : W := mkw 0x21409a020b63a370 0xd8400e0001e3e3f0

def z865 : W := mkw 0x40001000024306cc 0x9040000001c303cc

def z866 : W := mkw 0x0d81effffc000000 0x038ffffffe000000

def z867 : W := mkw 0x0401cd8000044800 0xe100ffc00003fc00

def z868 : W := mkw 0x166b9e822bfffe15 0xec4b0e0661fffe3f

def z869 : W := mkw 0x4fbfeffffdb815ae 0x3ffffffffffc1fff

def z870 : W := mkw 0x0dabefcabc000000 0x010bffc01e000000

def z871 : W := mkw 0x6180227fde0127fe 0x1c80003ffe0003ff

def z872 : W := mkw 0x043fcf8208000000 0x03bfffc61e000000

def z873 : W := mkw 0x0094617dd4000000 0x03b4f1fffe000000

def z874 : W := mkw 0x00966159d4000000 0x03b7f1f9fe000000

def z875 : W := mkw 0x0094715996d31240 0xb3f4f1f99fd31fc0

def z876 : W := mkw 0x204010000363a3fa 0xdc40000001e3e3ff

def z877 : W := mkw 0x2168ba2e1b63a370 0xd378fe381fe3e1c0

def z878 : W := mkw 0x2140302c1363a370 0xd840003801e3e3f0

def z879 : W := mkw 0x0094615994901000 0x23b4f1f99e101c00

def z880 : W := mkw 0x09bceb7ffc000000 0x03bcfffffe000000

def z881 : W := mkw 0x167fdd9101fed888 0xe37fffc181fffc0c

def z882 : W := mkw 0x167fdd8000ded800 0xe33fffc0001ffc00

def z883 : W := mkw 0x167fdd80016ed800 0xe33fffc0002ffc00

def z884 : W := mkw 0x2dc1efcabc00a010 0x4100ffc01e00e000

def z885 : W := mkw 0x366b9c80036feb70 0xd84b0e0001efe3f0

def z886 : W := mkw 0x4000100002d312c8 0x9040000001c303c0

def z887 : W := mkw 0x0d81efcabc000000 0x0180ffc7fe000000

def z888 : W := mkw 0x0d81efcabc000000 0x0107ffc1fe000000

def z889 : W := mkw 0x167fdd9141fed800 0xe37fffc1e1fffc00

def z890 : W := mkw 0x0dbfeffffc000120 0x1bbffffffe0003f0

def z891 : W := mkw 0x167ed90001fa9000 0xe37cffc001f3fc00

def z892 : W := mkw 0x4200100003fb16cc 0xb040000001ff1fcc

def z893 : W := mkw 0x004010000367ee15 0xec40000001fffe3f

def z894 : W := mkw 0x0168ba2e19628120 0xdbf8fe3e1fe3e3f0

def z895 : W := mkw 0x6168ba2e1b63b774 0xfbf8fe3e1fe3fff0

def z896 : W := mkw 0x0481edc894000000 0x0100ffc01e000000

def z897 : W := mkw 0x4d2b9ea66ad316cc 0xb04b0e0661d31fcc

def z898 : W := mkw 0x237eaa3f59b8a1ba 0x5ffffe3ffffce3ff

def z899 : W := mkw 0x0080614894000000 0x0384f1c19e000000

def z900 : W := mkw 0x0dbfeffffd200120 0x13bfffffffc001c0

def z901 : W := mkw 0x166bdd80016ed800 0xe34fffc0003ffc00

def z902 : W := mkw 0x42be227fffb927ff 0x1eff003ffffc03ff

def z903 : W := mkw 0x42967159d6db16ce 0xb3f4f1f99fd31fcc

def z904 : W := mkw 0x4000100002d316cc 0xb34401c001d31fcc

def z905 : W := mkw 0x09a8aa7ffc000000 0x00b0f03ffe000000

def z906 : W := mkw 0x0f97efdbfc98008a 0x0507ffc1fe1c000f

def z907 : W := mkw 0x1fbfeffffc981000 0x03bffffffe000000

def z908 : W := mkw 0x0dbfeffffd200120 0x1ffffffffffc03ff

def z909 : W := mkw 0x009565d9b4044c05 0x27b7f1f9fe1c1c0f

def z910 : W := mkw 0x0dbfeffffc900000 0x03ffffffffd00000

def z911 : W := mkw 0x166bdd80016ed800 0xe37bffc001effc00

def z912 : W := mkw 0x063ec93541b801aa 0x1efff03fe1fc03ff

def z913 : W := mkw 0x204010000367eb70 0xf840000001fffff0

def z914 : W := mkw 0x4294715996db16ce 0xb7f4f1f99fdf1fcf

def z915 : W := mkw 0x0928aa2e78000000 0x03b8fe3e7e000000

def z916 : W := mkw 0x023e001101b80088 0x1eff003fe1fc03ff

def z917 : W := mkw 0x022a002441280122 0x1eff003fe1fc03ff

def z918 : W := mkw 0x2040100003638360 0x9040000001c303c0

def z919 : W := mkw 0x033eaa2e19b80000 0x03fffe3e1ffc0000

def z920 : W := mkw 0x01beeb7fdc000000 0x03bffffffe000000

def z921 : W := mkw 0x0fbfeffffc98008a 0x17ffffffffdc03cf

def z922 : W := mkw 0x0dbfeffffc044c05 0xe7fffffffe3ffc0f

def z923 : W := mkw 0x043fdd8000d65800 0xe37fffc001fffc00

def z924 : W := mkw 0x0d97efdbfc000000 0x0100ffc01e000000

def z925 : W := mkw 0x073fefae19b80120 0x1bfffffe1ffc03f0

def z926 : W := mkw 0x4000100002d77edd 0xf040000001d3ffcc

def z927 : W := mkw 0x0dbfeffffc002011 0x0fbffffffe000033

def z928 : W := mkw 0x0fbee97dd5b801aa 0x1ffff1fffffc03ff

def z929 : W := mkw 0x2168aa2e1920a130 0x4908fe061e20e030

def z930 : W := mkw 0x0001558000465800 0xe34fffc0003ffc00

def z931 : W := mkw 0x2168aa2e1920a130 0x5bf8fe3e1fe0e3f0

def z932 : W := mkw 0x2dffeffffd20a130 0x5bffffffffe0e3f0

def z933 : W := mkw 0x02966159d498008a 0x07b7f1f9fe1c000f

def z934 : W := mkw 0x61689a260bf3b7fc 0xf8480e0601f3fffc

def z935 : W := mkw 0x021600114098008a 0x1eff003fe1fc03ff

def z936 : W := mkw 0x42be617dd5b815ae 0x3ffff1fffffc1fff

def z937 : W := mkw 0x2168ba2e1b63a370 0xdff8fe3fffe3e3ff

def z938 : W := mkw 0x023f06f7efbd6fbf 0xf1300ff81fc3fdc0

def z939 : W := mkw 0x0dbfeffffc9001aa 0x1fffffffffd003ff

def z940 : W := mkw 0x0980227ffe0127bf 0x1c80003ffe0003ff

def z941 : W := mkw 0x0001558000465800 0xe100ffc00003fc00

def z942 : W := mkw 0x4dbfeffffc00048c 0x03bffffffe00000c

def z943 : W := mkw 0x5fbfeffffc9c5c8c 0x23bffffffe1c1c0c

def z944 : W := mkw 0x236aba2e5b6ba372 0xdbf8fe3e1fe3e3f0

def z945 : W := mkw 0x023e003541b801aa 0xdfff0e3fe1ffe3ff

def z946 : W := mkw 0x127e100003fffe15 0xeeff0007e1fffe3f

def z947 : W := mkw 0x167fddb541fed9aa 0xfbfffffe01fffff0

def z948 : W := mkw 0x2140ba0a1b63a370 0xdbf0fe381fe3e3f0

def z949 : W := mkw 0x2140aa0a1800a010 0x4100fe001e00e000

def z950 : W := mkw 0x022a003541b801aa 0x1ccb003fe1fc03ff

def z951 : W := mkw 0x56ebacd9972dcecc 0x508b0e399e2ce3cc

def z952 : W := mkw 0x0194eb5b9c000000 0x03b4fff99e000000

def z953 : W := mkw 0x0068b82c13638360 0xdbf8fe3e1fe3e3f0

def z954 : W := mkw 0x4000100002431644 0xb040000001c31fc0

def z955 : W := mkw 0x5e9745d1e49c5c8c 0x200701c1e01c1c0c

def z956 : W := mkw 0x4dbfeffffc945c8d 0x27bffffffe1c1c0f

def z957 : W := mkw 0x167fdda401fed920 0xffffffffe1ffffff

def z958 : W := mkw 0x371767ae1a9d7b70 0x388701fe1e1c1ff0

def z959 : W := mkw 0x22401000036ba372 0xdc40000001efe3f3

def z960 : W := mkw 0x033eaa3f5898008a 0x07bffe3ffe1c000f

def z961 : W := mkw 0x0216003541b801aa 0x1cc7003fe1fc03ff

def z962 : W := mkw 0x167fddb541fed922 0xefffffffe1fffc33

def z963 : W := mkw 0x0dbfeffffc000000 0x033ffff81e000000

def z964 : W := mkw 0x0dbfeffffc000000 0x03b8fffe1e000000

def z965 : W := mkw 0x0d81efcabc044800 0xe100ffc01e03fc00

def z966 : W := mkw 0x033eaa3f59b801aa 0x13b8fe3e1fc001c0

def z967 : W := mkw 0x0001148000464800 0xe37fffc001fffc00

def z968 : W := mkw 0x167fddb541fed9aa 0xff7ffff801ffffff

def z969 : W := mkw 0x4094711912d312c8 0xb3f4f1f81fd31fc0

def z970 : W := mkw 0x2fffeffffd28a132 0x4fbffffffe2ce033

def z971 : W := mkw 0x167fdda441fed922 0xe37fffc001fffc00

def z972 : W := mkw 0x0015559100d65888 0xffffffffe1ffffff

def z973 : W := mkw 0x023e413541b811aa 0x3eff01ffe1fc1fff

def z974 : W := mkw 0x2100227ffe0127ff 0x1c80003ffe0003ff

def z975 : W := mkw 0x0fbfeffffdb801aa 0x1bffffffffe003f0

def z976 : W := mkw 0x1fffeffffd2cc800 0xe3fffffffe3ffc00

def z977 : W := mkw 0x607c103503f3b7fc 0xfafc003f81f3fffc

def z978 : W := mkw 0x2068b8081363a370 0xdbf8fe381fe3e3f0

def z979 : W := mkw 0x2168ba2e1962a170 0x5bb8fe3e1fe0e1f0

def z980 : W := mkw 0x2168ba2e1b63a370 0xdbfffe3fffe3e3f0

def z981 : W := mkw 0x09a8aa6ebc000000 0x03b8fe3e1e000000

def z982 : W := mkw 0x0040100003638240 0xd040000001e3e3c0

def z983 : W := mkw 0x027ed93541fa91aa 0xffffffffe1ffffff

def z984 : W := mkw 0x0c966159d4000000 0x03b4f1f99e000000

def z985 : W := mkw 0x4d95efdbbc90148c 0x2104ffc19e101c0c

def z986 : W := mkw 0x0000100002d31240 0xb040000001d31fc0

def z987 : W := mkw 0x023f558001fe5800 0xe37fffc001fffc00

def z988 : W := mkw 0x0fbeeb7ffdb801aa 0x1cb0f03fffc003ff

def z989 : W := mkw 0x2100322e1a432370 0xdbf8fe3e1fe3e3f0

def z990 : W := mkw 0x167fdd8001fed922 0xef7fffc001fffc33

def z991 : W := mkw 0x009565d994000000 0x03bffff99e000000

def z992 : W := mkw 0x000002428e012614 0xefcf0fc7fe3ffe3f

def z993 : W := mkw 0x4094715996d316cc 0xb3f0f1f81fc31fc0

def z994 : W := mkw 0x1657dd9140ded88a 0xe507ffc1e01ffc0f

def z995 : W := mkw 0x163fcd80009c5800 0xe37fffc0003ffc00

def z996 : W := mkw 0x0dbfefcabc000000 0x0130ffc01e000000

def z997 : W := mkw 0x02be615995b80000 0x03fff1f99ffc0000

def z998 : W := mkw 0x0529efae18000000 0x03b8fffe1e000000

def z999 : W := mkw 0x0194637f9c000000 0x03b4f1ff9e000000

def z1000 : W := mkw 0x104010000247fe15 0xe00000000003fc00

def z1001 : W := mkw 0x204010000243a370 0xd80000000003e3f0

def z1002 : W := mkw 0x0d9767fffc000000 0x03b7f1fffe000000

def z1003 : W := mkw 0x0dbfeffffc000000 0x0fbffffffe00023f

def z1004 : W := mkw 0x429745d1e49c5c8f 0x240701c1e01c1c0f

def z1005 : W := mkw 0x4040100003f396cc 0xf040000001f3ffcc

def z1006 : W := mkw 0x0fbfefcabdb80000 0x037fffc01ffc0000

def z1007 : W := mkw 0x304010000367fb70 0xf840000001e3fff0

def z1008 : W := mkw 0x0d80eb4abc000000 0x0000f0001e000000

def z1009 : W := mkw 0x0128aa2e18000000 0xc3f8fe3e1e23e000

def z1010 : W := mkw 0x0fbfeffffdb801aa 0x1fbfffffffec01f3

def z1011 : W := mkw 0x1fffeffffdbcc9aa 0x5ffffffffffce3ff

def z1012 : W := mkw 0x5040100002d7decc 0xf040000001d3ffcc

def z1013 : W := mkw 0x1641dd8001fed800 0xe34fffc001fffc00

def z1014 : W := mkw 0x304010000247fa50 0xe00000000003fc00

def z1015 : W := mkw 0x4000100002d316cc 0x1000000001c003cc

def z1016 : W := mkw 0x504010000247de44 0xe00000000003fc00

def z1017 : W := mkw 0x4c967159d6d316cc 0xb3f4f1f99fd31fcc

def z1018 : W := mkw 0x167fddb541fed9aa 0xff7ffffe61fffdf3

def z1019 : W := mkw 0x0dbfeffffc000000 0x13ffffffffc003c0

def z1020 : W := mkw 0x226a1024436ba372 0xdc4b000661efe3f3

def z1021 : W := mkw 0x216898240363a370 0xd840000001e3e3f0

def z1022 : W := mkw 0x4094715996d316cc 0xbff4f1ffffd31fff

def z1023 : W := mkw 0x227e103543ffefff 0xfeff003fe1ffffff

def z1024 : W := mkw 0x0980224abe012615 0x0c800007fe00023f

def z1025 : W := mkw 0x2240100003fba370 0xd840000001ffe3f0

def z1026 : W := mkw 0x0094615994900088 0x03b4f1f99e10000c

def z1027 : W := mkw 0x0100aa0a18000000 0x0388fe061e000000

def z1028 : W := mkw 0x147fdd8000d6d800 0xe37fffc001d3fc00

def z1029 : W := mkw 0x5240100003fb96cc 0xb040000001d31fcc

def z1030 : W := mkw 0x012aaa2e58000000 0x03bbfe3e7e000000

def z1031 : W := mkw 0x2140ba2e1a43a370 0xdbf0fe3e1fc3e3f0

def z1032 : W := mkw 0x61bc227f9fb127fc 0x1afc003f9ff003fc

def z1033 : W := mkw 0x4200100002db16ce 0xb440000001df1fcf

def z1034 : W := mkw 0x6180226e9e012774 0x1880003e1e0003f0

def z1035 : W := mkw 0x2168ba2e19628160 0xd3f8fe3e1fe3e1c0

def z1036 : W := mkw 0x0c9565d9b4000000 0x03b4f1f99e000000

def z1037 : W := mkw 0x422a102443fb17ee 0xbc4b000661ff1fff

def z1038 : W := mkw 0x204010000363a250 0xc040000001e3e000

def z1039 : W := mkw 0x052baeae18000000 0x03bbfe3e1e000000

def z1040 : W := mkw 0x027f9c8001fec800 0xe37fffc001fffc00

def z1041 : W := mkw 0x00699c800166c800 0xe378ffc001e3fc00

def z1042 : W := mkw 0x0d01ae8a38000000 0x0100fe001e000000

def z1043 : W := mkw 0x023e203d51b801aa 0x1ffff03ffffc03ff

def z1044 : W := mkw 0x0dbee93d52056e15 0xec70f038003ffe3f

def z1045 : W := mkw 0x1e9745d1e49c588a 0x240701c1e01c1c0f

def z1046 : W := mkw 0x4000100002431644 0xa040000000131e0c

def z1047 : W := mkw 0x206810240367ef75 0xfeff003fe1ffffff

def z1048 : W := mkw 0x204010000363a775 0xdc40000001e3e3ff

def z1049 : W := mkw 0x0980227ffc000000 0x03b0f03ffe000000

def z1050 : W := mkw 0x0dbfeffffc000000 0xa3fffffffe131c00

def z1051 : W := mkw 0x0129aeae38000000 0x03bbfe3e7e000000

def z1052 : W := mkw 0x00be615994000000 0x03bff1f99e000000

def z1053 : W := mkw 0x1fbfeffffc9c588a 0x27bffffffe1c1c0f

def z1054 : W := mkw 0x4014710812d316cc 0xb3f4f1f81fd31fcc

def z1055 : W := mkw 0x0100aa0a18000000 0x03b0fe381e000000

def z1056 : W := mkw 0x0094611910000000 0x03b0f0381e000000

def z1057 : W := mkw 0x0094715994d21088 0xb3f4f1f99fd31fcc

def z1058 : W := mkw 0x5240100003ffdfee 0xfc40000001ffffff

def z1059 : W := mkw 0x4094714896d31644 0xb3f4f1f81fd31fc0

def z1060 : W := mkw 0x0980227ffe012615 0x0080003ffe000000

def z1061 : W := mkw 0x003e203d50000000 0x03bff03ffe000000

def z1062 : W := mkw 0x0fbfeffffdb801aa 0x0fbffffffe3c003f

def z1063 : W := mkw 0x0094615994000000 0x0ffff1fffe3c023f

def z1064 : W := mkw 0x4080224abe012655 0x000000001e000000

def z1065 : W := mkw 0x0d81efcabc044c05 0x2100ffc01e001c00

def z1066 : W := mkw 0x0080615994000000 0x0180f1f99e000000

def z1067 : W := mkw 0x0dbfeffffc000000 0x03fffffffe10020c

def z1068 : W := mkw 0x0dbfedfdf4000000 0x03b7f1f9fe000000

def z1069 : W := mkw 0x0dbeeb7fdc000000 0x03bcffff9e000000

def z1070 : W := mkw 0x167fdd8001fed800 0xf3fffff801ffffc0

def z1071 : W := mkw 0x0d81efdbfc000000 0x0100ffc1fe000000

def z1072 : W := mkw 0x6040100003f397ec 0xb040000001d31fcc

def z1073 : W := mkw 0x237e883541b881aa 0x1eff003fe1fc03ff

def z1074 : W := mkw 0x2040320a1b63a370 0xdbf8fe3e1fe3e3f0

def z1075 : W := mkw 0x0fbfeffffdb801aa 0x13fffffffffc01c0

def z1076 : W := mkw 0x167fdd8001fed88a 0xe77fffc001fffc0f

def z1077 : W := mkw 0x63fef93d51fa91ea 0x1030f03801c001c0

def z1078 : W := mkw 0x0015458000044800 0xe37fffc0003ffc00

def z1079 : W := mkw 0x0d81efcabc000000 0x010bffc67e000000

def z1080 : W := mkw 0x167fdd8001fed800 0xe170ffc001fffc00

def z1081 : W := mkw 0x0214001101b801aa 0x1eff003fe1fc03ff

def z1082 : W := mkw 0x053fefbf58000000 0x03bffffffe000000

def z1083 : W := mkw 0x0dbfeffffc000404 0x23bffffffe101c0c

def z1084 : W := mkw 0x167fdd8001fed800 0xe137ffc001dffc00

def z1085 : W := mkw 0x00288a0208000000 0x03b8fe061e000000

def z1086 : W := mkw 0x167fdd8041fed802 0xe77fffc061fffc03

def z1087 : W := mkw 0x2dffeffffc00a010 0x43bffffffe00e000

def z1088 : W := mkw 0x01bdefffbc000000 0x03bffffffe000000

def z1089 : W := mkw 0x204010354363a3fa 0xdcc0003fe1e3e3ff

def z1090 : W := mkw 0x167fdd8001fed800 0xebffffc601fffe30

def z1091 : W := mkw 0x40947159b6d316cd 0xb7f4f1f9ffd31fcf

def z1092 : W := mkw 0x423e103543ff7fff 0xfeff003fe1ffffff

def z1093 : W := mkw 0x023e003541b801aa 0x1cbb003fe1ec03ff

def z1094 : W := mkw 0x0094617dd40001aa 0x1fb4f1fffe0003ff

def z1095 : W := mkw 0x0094615994000000 0x13f4f1f99fc003c0

def z1096 : W := mkw 0x0014201910000000 0x03b4f0399e000000

def z1097 : W := mkw 0x6040100002d3b6dc 0xf040000001d3ffcc

def z1098 : W := mkw 0x022a0035412801aa 0x1efb003fe1ec03ff

def z1099 : W := mkw 0x1441dd800046d800 0xe370ffc001c3fc00

def z1100 : W := mkw 0x0dbfeffffc000000 0x07bffffffe1c000f

def z1101 : W := mkw 0x0129aeeebc044c05 0x27bffffffe1c1c0f

def z1102 : W := mkw 0x604010000243b654 0xe00000000003fc00

def z1103 : W := mkw 0x0401cd8000044800 0xe34fffc0003ffc00

def z1104 : W := mkw 0x4094715996d316cc 0xb3fff1f99fff1fcc

def z1105 : W := mkw 0x0294615995b801aa 0x1ff4f1f99ffc03ff

def z1106 : W := mkw 0x3f6b8ea6692ce930 0x480b0e06602ce030

def z1107 : W := mkw 0x0100222e18000000 0x03b0f03e1e000000

def z1108 : W := mkw 0x4094715996d316cc 0xb170f1f81fd31fcc

def z1109 : W := mkw 0x0014201910900088 0x13f4f0399fd003cc

def z1110 : W := mkw 0x043fcff7ec000000 0x03bffffffe000000

def z1111 : W := mkw 0x4c9745d1e4945c8d 0x240701c1e01c1c0f

def z1112 : W := mkw 0x2968ba2e7b63a370 0xdbf8fe3e7fe3e3f0

def z1113 : W := mkw 0x0015558000d65800 0xe374ffc001d3fc00

def z1114 : W := mkw 0x1f7fdda441fed800 0xe37fffc001fffc00

def z1115 : W := mkw 0x0040b80812438240 0xd3f0fe381fc3e3c0

def z1116 : W := mkw 0x0080614894000000 0x03b0f1f81e000000

def z1117 : W := mkw 0x167fdd8001fed800 0xef7fffc001fffe3f

def z1118 : W := mkw 0x0f2baeae79280122 0x1ffbfe3e7fec03f3

def z1119 : W := mkw 0x04bfedc894000000 0x033fffc01e000000

def z1120 : W := mkw 0x147fdd800046d800 0xe37fffc0003ffc00

def z1121 : W := mkw 0x009461599691068c 0xb3f4f1f99fd31fcc

def z1122 : W := mkw 0x02be617dd5280122 0x0fbff1fffe2c0033

def z1123 : W := mkw 0x06bfedfdd5b801aa 0x1ffffffffffc03ff

def z1124 : W := mkw 0x167fddb541fed800 0xe37ffff801fffc00

def z1125 : W := mkw 0x1469dd800166d800 0xe130ffc001c3fc00

def z1126 : W := mkw 0x000104c086054e04 0xefcf0fc7fe3ffe3f

def z1127 : W := mkw 0x2100224abe012655 0x0c800007fe00023f

def z1128 : W := mkw 0x2168ba2e1b63a370 0xd970fe381fe3e3f0

def z1129 : W := mkw 0x0128aa3f58000000 0x03b8fe3ffe000000

def z1130 : W := mkw 0x1441dd800166d800 0xe140ffc001e3fc00

def z1131 : W := mkw 0x4080714896431644 0xb130f1f81fc31dc0

def z1132 : W := mkw 0x5240100003fffedd 0xfc40000001ffffff

def z1133 : W := mkw 0x0000300812430240 0xd3f8fe381fe3e3c0

def z1134 : W := mkw 0x1f6b8ea6692cc922 0x4c0b0e06602ce033

def z1135 : W := mkw 0x0d95effffc000000 0x03b4fffffe000000

def z1136 : W := mkw 0x4d81ffcabe477e55 0xe100ffc01e03fc00

def z1137 : W := mkw 0x4000100002477e55 0xe00000000003fc00

def z1138 : W := mkw 0x2040100003f3b370 0xf840000001f3fff0

def z1139 : W := mkw 0x6180224a9e012654 0x000000001e000000

def z1140 : W := mkw 0x2168ba2e5b63a372 0xdff8fe3e7fe3e3f3

def z1141 : W := mkw 0x6240100003fbb7fe 0xfc40000001ffffff

def z1142 : W := mkw 0x236b8ea6692ce933 0x4c0b0e06602ce033

def z1143 : W := mkw 0x216aba2e5b63a370 0xdbfbfe3e7fe3e3f0

def z1144 : W := mkw 0x1240100003ffda40 0xf040000001ffffc0

def z1145 : W := mkw 0x166bdda4416ed922 0xed0bffc6602ffc33

def z1146 : W := mkw 0x0d81efdbbc000000 0x0180fff99e000000

def z1147 : W := mkw 0x4094715996d316cc 0xb7f7f1f9ffdf1fcf

def z1148 : W := mkw 0x204012020b63a370 0xd8480e0601e3e3f0

def z1149 : W := mkw 0x4216101142db16ce 0xb4470001e1df1fcf

def z1150 : W := mkw 0x0dbfefbf58000000 0x03bffffe1e000000

def z1151 : W := mkw 0x204010000247ee55 0xe00000000003fc00

def z1152 : W := mkw 0x1fffeffffdbcc800 0x43fffffffffce000

def z1153 : W := mkw 0x167fdd8001fed800 0xef7fffc661fffc33

def z1154 : W := mkw 0x0dbfeffffc900088 0x1ffffffffffc03ff

def z1155 : W := mkw 0x0fbfeffffd2801aa 0x1fbffffffe2c03ff

def z1156 : W := mkw 0x4000100002d336dc 0xf840000001f3fffc

def z1157 : W := mkw 0x043fcdc084000000 0x03bfffc19e000000

def z1158 : W := mkw 0x003e003540900088 0x1eff003fe1fc03ff

def z1159 : W := mkw 0x0dbeeb3f58000000 0x0130fe381e000000

def z1160 : W := mkw 0x0000300812430240 0xb3f4f1f81fd31fc0

def z1161 : W := mkw 0x0fbfeffffc98008a 0x0ffffffffe3c023f

def z1162 : W := mkw 0x1641dd8001fed9aa 0xfd40ffc001ffffff

def z1163 : W := mkw 0x0cbf65fdf4000000 0x03bff1fffe000000

def z1164 : W := mkw 0x0d97efcabc000000 0x0107ffc01e000000

def z1165 : W := mkw 0x167fdda401fed920 0xf37ffff801fffdc0

def z1166 : W := mkw 0x4000100002d336dd 0xbc40000001d31fff

def z1167 : W := mkw 0x377fefae192ce930 0x4bbffffe1e2ce030

def z1168 : W := mkw 0x4000100002d316cc 0xbc40000001ff1fff

def z1169 : W := mkw 0x0d2baeae78000000 0x010bfe067e000000

def z1170 : W := mkw 0x2040100003f3a3f8 0xd840000001f3e3fc

def z1171 : W := mkw 0x7240100003fffffc 0xf840000001fffffc

def z1172 : W := mkw 0x0dbfefbf78000000 0x03bbfe3e7e000000

def z1173 : W := mkw 0x0fbfeffffdb8008a 0x07fffffffffc000f

def z1174 : W := mkw 0x167fdd9141fed88a 0xe37fffc001fffc00

def z1175 : W := mkw 0x00419c800046c800 0xe34fffc0003ffc00

def z1176 : W := mkw 0x0fbfeffffdb801aa 0x1130fff81fc001c0

def z1177 : W := mkw 0x099567fffc000000 0x03bffffffe000000

def z1178 : W := mkw 0x207e10354363a370 0xdaff003fe1e3e3f0

def z1179 : W := mkw 0x013eaa3f58000000 0x03b8fe3e1e000000

def z1180 : W := mkw 0x00419c800046c800 0xe100ffc00003fc00

def z1181 : W := mkw 0x167fdda401fed920 0xeb7fffc601fffc30

def z1182 : W := mkw 0x0d81efcabc044800 0xe34fffc01e3ffc00

def z1183 : W := mkw 0x166bdd8001fed800 0xe14bffc001fffc00

def z1184 : W := mkw 0x1617558000de5800 0xe37fffc001fffc00

def z1185 : W := mkw 0x2168ba2e1b63a370 0xd3f0fe381fc3e3c0

def z1186 : W := mkw 0x09a8aa3f58000000 0x03b8fe3e1e000000

def z1187 : W := mkw 0x6180227fbe0127fd 0x1c80003ffe0003ff

def z1188 : W := mkw 0x0d81efcabc044c05 0x2507ffc1fe1c1c0f

def z1189 : W := mkw 0x0000100003630360 0x9840000001e303f0

def z1190 : W := mkw 0x00699ca40166c920 0xffffffffe1ffffff

def z1191 : W := mkw 0x400116822ad77edd 0xfc4b0e0661ffffff

def z1192 : W := mkw 0x1dbfeffffc045800 0x23bffffffe001c00

def z1193 : W := mkw 0x1fffeffffd288000 0x03bffffffe000000

def z1194 : W := mkw 0x1657dd8000ded800 0xe377ffc001dffc00

def z1195 : W := mkw 0x0129aeae18000000 0x03bffffe1e000000

def z1196 : W := mkw 0x0d81efcabc046811 0x4100ffc01e00e000

def z1197 : W := mkw 0x206810000363a370 0xda78000001e3e3f0

def z1198 : W := mkw 0x127e103543ffffbf 0xfeff003fe1ffffff

def z1199 : W := mkw 0x0980634abc000000 0x0100f1c01e000000

def z1200 : W := mkw 0x032aaa2e59280122 0x0fbbfe3e7e2c0033

def z1201 : W := mkw 0x00be617dd4000000 0x03b4f1f99e000000

def z1202 : W := mkw 0x0fbeeb7ffdb801aa 0x1efff03ffffc03ff

def z1203 : W := mkw 0x1455dd8000d6d800 0xe37fffc001fffc00

def z1204 : W := mkw 0x023e883541b801aa 0x1ffffe3fe1fc03ff

def z1205 : W := mkw 0x043fcd8000044800 0xe33fffc00003fc00

def z1206 : W := mkw 0x167fdd8001fed800 0xe10fffc0003ffc00

def z1207 : W := mkw 0x063fcdb541bc49aa 0xffffffffe1ffffff

def z1208 : W := mkw 0x033faefffdb801aa 0x1ffffffffffc03ff

def z1209 : W := mkw 0x1469dd800046d800 0xe338ffc00003fc00

def z1210 : W := mkw 0x527e101103ffdecc 0xf2ff003981ffffcc

def z1211 : W := mkw 0x2000100002432370 0x9840000001c303f0

def z1212 : W := mkw 0x167fdd8001fed800 0xe13bffc001effc00

def z1213 : W := mkw 0x4080225b9e0126dc 0x1880003f9e0003fc

def z1214 : W := mkw 0x1441dd800046d800 0xe344ffc00013fc00

def z1215 : W := mkw 0x0dbeeb7ffc000000 0x03b8fe3ffe000000

def z1216 : W := mkw 0x0014714896d31644 0xb3f4f1f99fd31fcc

def z1217 : W := mkw 0x169765d9949c5800 0x23b7f1f99e1c1c00

def z1218 : W := mkw 0x1657dd8001fed800 0xe147ffc001fffc00

def z1219 : W := mkw 0x0094615994900000 0x03f4f1f99fd00000

def z1220 : W := mkw 0x21699ea62b67ef75 0xfc4b0e0661ffffff

def z1221 : W := mkw 0x42be5175c7fb17ee 0xbeff01ffe1ff1fff

def z1222 : W := mkw 0x0dbfeffffc044800 0x43bffffffe2ce000

def z1223 : W := mkw 0x0094635b9c000000 0x03bcffff9e000000

def z1224 : W := mkw 0x0d97efdbfc000000 0x03b7fff9fe000000

def z1225 : W := mkw 0x0dbee97dd4000000 0x0130f1f81e000000

def z1226 : W := mkw 0x161745d1e49c5c8f 0x240701c1e01c1c0f

def z1227 : W := mkw 0x04bee95994000000 0x03b4f1f99e000000

def z1228 : W := mkw 0x0f3faebf79b801aa 0x1ffffe3ffffc03ff

def z1229 : W := mkw 0x02be617dd5b801aa 0x13b4f1f99fc001c0

def z1230 : W := mkw 0x0dbfefcabc000000 0x03bfffc7fe000000

def z1231 : W := mkw 0x2d6b8ea66924e931 0x4c0b0e06602ce033

def z1232 : W := mkw 0x236aba2e5b6ba372 0xdffffe3fffffe3ff

def z1233 : W := mkw 0x569745d1c49c5c8e 0x240701c1e01c1c0f

def z1234 : W := mkw 0x0dbfeffffc000000 0x00bbfe3ffe000000

def z1235 : W := mkw 0x0fbfeffffdb80088 0x13fffffffffc03cc

def z1236 : W := mkw 0x1469dd800166d800 0xe108ffc00023fc00

def z1237 : W := mkw 0x2168aa2e19208120 0x03b8fe3e1e000000

def z1238 : W := mkw 0x0dbdefffbc000000 0x03bcffff9e000000

def z1239 : W := mkw 0x0e9745d1e49c4c8f 0x240701c1e01c1c0f

def z1240 : W := mkw 0x4094715996d336dd 0xbff4f1f99fd31fff

def z1241 : W := mkw 0x0000710812431240 0xb3f0f1f81fc31fc0

def z1242 : W := mkw 0x4014101102d316cc 0xb070003801d31fcc

def z1243 : W := mkw 0x1657dd8000ded800 0xe100ffc00003fc00

def z1244 : W := mkw 0x4000100002d317ee 0xbc40000001d31fff

def z1245 : W := mkw 0x376b9ea60bfffb70 0xf84b0e0601fffff0

def z1246 : W := mkw 0x4094715996d316cc 0xb1b0f1f99fc31fcc

def z1247 : W := mkw 0x0000100002432250 0xd840000001e3e3f0

def z1248 : W := mkw 0x0dbfeffffc000405 0x07bffffffe00000f

def z1249 : W := mkw 0x2169aeeebd24e931 0x4fbffffffe2ce033

def z1250 : W := mkw 0x60d4715996d3b6dc 0xf3f4f1f99fd3ffcc

def z1251 : W := mkw 0x0fbfeffffd280000 0x03bffffffe2c0000

def z1252 : W := mkw 0x0dbeeb3f58000000 0x03bffe3ffe000000

def z1253 : W := mkw 0x09be227ffe012615 0x0eff003ffe3c023f

def z1254 : W := mkw 0x0fbfeffffdbc4daf 0x3ffffffffffc1fff

def z1255 : W := mkw 0x0dbfefdbfc000000 0x033fffc1fe000000

def z1256 : W := mkw 0x167fdd8001fed888 0xf37fffc001ffffcc

def z1257 : W := mkw 0x204010000367ef75 0xf840000001e3fff0

def z1258 : W := mkw 0x204010000363a370 0x1800000001c003f0

def z1259 : W := mkw 0x167fdda441fed800 0xe37fffc661fffc00

def z1260 : W := mkw 0x0994637ffc9001aa 0x1ff4f1ffffd003ff

def z1261 : W := mkw 0x4094715994d210c8 0xb3f4f1f99fd31dc0

def z1262 : W := mkw 0x40967159d6d316cc 0xb3f7f1f9ffd31fcc

def z1263 : W := mkw 0x0dabeffffc000000 0x018bfffffe000000

def z1264 : W := mkw 0x007cd93501f291a8 0xfbfcffff81f3fffc

def z1265 : W := mkw 0x0fbfeffffdbc4800 0xe3fffffffffffc00

def z1266 : W := mkw 0x0101aecabc000000 0x038fffc7fe000000

def z1267 : W := mkw 0x0dbfeffffd2001aa 0x1fffffffffe003ff

def z1268 : W := mkw 0x0dbfeffffd200120 0x0bbffffffe200030

def z1269 : W := mkw 0x0fbfeffffd2c6933 0x4fbffffffe2ce033

def z1270 : W := mkw 0x16ffedd9952cc800 0x43bffff99e2ce000

def z1271 : W := mkw 0x0fbfeffffc98008a 0x03bffffffe000000

def z1272 : W := mkw 0x0094715996430644 0xb3f4f1f99fd31fcc

def z1273 : W := mkw 0x003c003501b001a8 0x1eff003fe1fc03ff

def z1274 : W := mkw 0x4080225bbe0126dd 0x108000399e0003cc

def z1275 : W := mkw 0x4000100002d75ecc 0xf040000001ffffcc

def z1276 : W := mkw 0x206810240363a370 0xd848000601e3e3f0

def z1277 : W := mkw 0x0028102403630360 0x9af8003e01e303f0

def z1278 : W := mkw 0x0000000000000000 0x1eff003fe1fc03ff

def z1279 : W := mkw 0x0ebe413541b801aa 0x1eff003fe1fc03ff

def z1280 : W := mkw 0x0094615994000404 0x23b4f1f99e101c0c

def z1281 : W := mkw 0x0080225bbe012615 0x0c80003ffe00023f

def z1282 : W := mkw 0x204010000363a370 0xd000000001c3e1c0

def z1283 : W := mkw 0x4000100002d75ecd 0xb440000001df1fcf

def z1284 : W := mkw 0x167fdda441fed922 0xefffffc7e1fffe3f

def z1285 : W := mkw 0x167fddb541fed800 0xefffffffe1fffe3f

def z1286 : W := mkw 0x204010000363a370 0xdac8000601e3e3f0

def z1287 : W := mkw 0x2168ba2e1b63a774 0xfbf8fe3e1ff3fffc

def z1288 : W := mkw 0x0fbfeffffdbc49aa 0xffffffffffffffff

def z1289 : W := mkw 0x00140035409001aa 0x1eff003fe1fc03ff

def z1290 : W := mkw 0x204010000363a370 0xdecf0007e1ffe3ff

def z1291 : W := mkw 0x6040100003f7fffd 0xfc40000001ffffff

def z1292 : W := mkw 0x167fdd9101fed888 0xffffffffe1ffffff

def z1293 : W := mkw 0x4014101102d316cc 0xb044000181d31fcc

def z1294 : W := mkw 0x4080514086431644 0xa00001c000031c00

def z1295 : W := mkw 0x007ddd8001f6d800 0xe37fffc001fffc00

def z1296 : W := mkw 0x0d81efcabc000000 0x03b0fff81e000000

def z1297 : W := mkw 0x0014515186d3168c 0xb3f4f1f99fd31fcc

def z1298 : W := mkw 0x204010000367eb71 0xdc40000001efe3f3

def z1299 : W := mkw 0x027f9cb541fec9aa 0xffffffffe1ffffff

def z1300 : W := mkw 0x008167cabc000000 0x0100ffc01e000000

def z1301 : W := mkw 0x0014510000d21000 0xe37cffc001f3fc00

def z1302 : W := mkw 0x0000204894000000 0x03b4f1f99e000000

def z1303 : W := mkw 0x0c9767dbfc000000 0x03bffffffe000000

def z1304 : W := mkw 0x0000100002430240 0x92f0003801c303c0

def z1305 : W := mkw 0x0128aa3f580001aa 0x1fb8fe3ffe0003ff

def z1306 : W := mkw 0x0d3fefae78000000 0x03bffffe7e000000

def z1307 : W := mkw 0x09a8aa7ffd2001aa 0x1ff8fe3fffe003ff

def z1308 : W := mkw 0x0094615994000000 0x03f4f1f99e10020c

def z1309 : W := mkw 0x1657dd8000ded800 0xe34fffc0003ffc00

def z1310 : W := mkw 0x0101aecabc000000 0x0100ffc01e000000

def z1311 : W := mkw 0x1641dd8001fed800 0xe100ffc001c3fc00

def z1312 : W := mkw 0x3240100003fbb370 0xd840000001e3e3f0

def z1313 : W := mkw 0x147fddb54046d800 0xe3bfffffe003fc00

def z1314 : W := mkw 0x21fceb7f9d20a130 0x4bbcffff9e20e030

def z1315 : W := mkw 0x0dbee97dd4000000 0x03bff1fffe000000

def z1316 : W := mkw 0x0129aeeebd200120 0x1ffffffffffc03ff

def z1317 : W := mkw 0x0d94e95994000000 0x03b4f1f99e000000

def z1318 : W := mkw 0x0980aa4abc000000 0x0100fe001e000000

def z1319 : W := mkw 0x0d81efcabc000000 0x0fcfffc7fe3c023f

def z1320 : W := mkw 0x167fdd9101fed800 0xe3fffff981fffc00

def z1321 : W := mkw 0x0495edd994000000 0x03b4fff99e000000

def z1322 : W := mkw 0x0000100002476e55 0xfc40000001ffffff

def z1323 : W := mkw 0x4000304896d316cc 0xb3f4f1f99fd31fcc

def z1324 : W := mkw 0x1255558001fed800 0xe37fffc001fffc00

def z1325 : W := mkw 0x0d81efcabc000000 0x0384ffc19e000000

def z1326 : W := mkw 0x000106c2ae056e15 0xffff0fffffffffff

def z1327 : W := mkw 0x0da8eb2e18000000 0x03b8fe3e1e000000

def z1328 : W := mkw 0x0da9efcabc000000 0x0338ffc01e000000

def z1329 : W := mkw 0x167fdd8001fed9aa 0xf37fffc001fffdc0

def z1330 : W := mkw 0x327e102403fffb70 0xfaff003e01fffff0

def z1331 : W := mkw 0x167fdd9101fed888 0xf37ffff801fffdc0

def z1332 : W := mkw 0x1441dd800046d800 0xe348ffc00023fc00

def z1333 : W := mkw 0x54c1ffcabe47fe55 0xe100ffc01e03fc00

def z1334 : W := mkw 0x1240100003fffa10 0xe840000001fffe30

def z1335 : W := mkw 0x4094715996431644 0xb3f4f1f99fc31fc0

def z1336 : W := mkw 0x0dbeeb7ffc000000 0x0030f0381e000000

def z1337 : W := mkw 0x001547c2ac000000 0x03bfffc7fe000000

def z1338 : W := mkw 0x56ffdd9101fed888 0xe37fffc001fffc00

def z1339 : W := mkw 0x1441dd800046d800 0xe30fffc00003fc00

def z1340 : W := mkw 0x4000100002d316cc 0xb000000001c31dc0

def z1341 : W := mkw 0x0fbee97dd5b801aa 0x13f4f1f99fd003cc

def z1342 : W := mkw 0x2dffeffffd208120 0x03bffffffe000000

def z1343 : W := mkw 0x237eaa3f5928a132 0x4fbffe3ffe2ce033

def z1344 : W := mkw 0x009565d994044800 0xe3fffff99e3ffc00

def z1345 : W := mkw 0x377fdda401fed920 0xe37fffc001fffc00

def z1346 : W := mkw 0x376b8ea6492ce932 0x4c0b0e06602ce033

def z1347 : W := mkw 0x40803059964306cc 0xb3f4f1f99fd31fcc

def z1348 : W := mkw 0x0501ef8a18000000 0x0100ffc01e000000

def z1349 : W := mkw 0x5240100003ffde44 0xe040000001fffc00

def z1350 : W := mkw 0x049765d994000000 0x03b7f1f99e000000

def z1351 : W := mkw 0x0dbfeffffc000000 0x0bfffffffe200230

def z1352 : W := mkw 0x003e003541200120 0x1eff003fe1fc03ff

def z1353 : W := mkw 0x0129aeeebc000000 0x03b8fffe1e000000

def z1354 : W := mkw 0x167fdd9101fed9aa 0xfffffff981ffffff

def z1355 : W := mkw 0x2dbfeffffc002130 0x0bbffffffe000030

def z1356 : W := mkw 0x0cbfedd9f4000000 0x03bffff9fe000000

def z1357 : W := mkw 0x214012260b63a370 0xd840000601e3e3f0

def z1358 : W := mkw 0x167fcd80012cc800 0xe37fffc0003ffc00

def z1359 : W := mkw 0x167fdd8001fed920 0xfb7fffc001fffff0

def z1360 : W := mkw 0x0dbfeffffd200000 0x03ffffffffe00000

def z1361 : W := mkw 0x0dbfeffffc000000 0x01b0fffffe000000

def z1362 : W := mkw 0x0dbfeffffc000000 0x0137fff9fe000000

def z1363 : W := mkw 0x0094615994000000 0x00b0f0399e000000

def z1364 : W := mkw 0x02160035409801aa 0x1ef7003fe1dc03ff

def z1365 : W := mkw 0x4d81efcabc001404 0x2100ffc01e001c00

def z1366 : W := mkw 0x48947159f6d316cc 0xb3f4f1f9ffd31fcc

def z1367 : W := mkw 0x0dbfeffffdb001a8 0x1bfffffffff003fc

def z1368 : W := mkw 0x0fbfeffffdbc69bb 0x5ffffffffffce3ff

def z1369 : W := mkw 0x0128aa2e19200000 0x03f8fe3e1fe00000

def z1370 : W := mkw 0x2128aa2e18002130 0x0bb8fe3e1e000030

def z1371 : W := mkw 0x167fddb541fed88a 0xe7ffffffe1fffc0f

def z1372 : W := mkw 0x0d80eb7ffc000000 0x0080f03ffe000000

def z1373 : W := mkw 0x0000200810000000 0x13f0f0381fc003c0

def z1374 : W := mkw 0x0bbe637ffdb801aa 0x1ffff1fffffc03ff

def z1375 : W := mkw 0x42965151c7fb17ee 0xbc4701c1e1ff1fff

def z1376 : W := mkw 0x0100226ebe012615 0x0c80003ffe00023f

def z1377 : W := mkw 0x0dbfeffffc000000 0x0fbffffffe2c0033

def z1378 : W := mkw 0x409545d1a4945c8d 0x200401c180101c0c

def z1379 : W := mkw 0x4200100003fb17ee 0xb040000001d31fcc

def z1380 : W := mkw 0x2d6aba2e5b63a370 0xdbf8fe3e1fe3e3f0

def z1381 : W := mkw 0x167fdd8021fed801 0xe77fffc061fffc03

def z1382 : W := mkw 0x023f55b541fe59aa 0xffffffffe1ffffff

def z1383 : W := mkw 0x4094511102d316cc 0xb040000001d31fcc

def z1384 : W := mkw 0x4080224abe012655 0x0c800007fe00023f

def z1385 : W := mkw 0x1641dd80016ed800 0xe100ffc0002ffc00

def z1386 : W := mkw 0x0dbfedfdd4000000 0x03bffff99e000000

def z1387 : W := mkw 0x009567dbbc046811 0x4fbffffffe2ce033

def z1388 : W := mkw 0x4296715996db16cc 0xb3f7f1f99fdf1fcc

def z1389 : W := mkw 0x2980227ffe012775 0x1c80003ffe0003ff

def z1390 : W := mkw 0x00bc617d95200120 0x1bfcf1ff9fe003f0

def z1391 : W := mkw 0x147fdd800046d800 0xe130ffc00003fc00

def z1392 : W := mkw 0x0000304896430644 0xb3f0f1f81fc31fc0

def z1393 : W := mkw 0x0d97efdbfc000000 0x038fffc7fe000000

def z1394 : W := mkw 0x165755c0a7fffe15 0xec4701c1e1fffe3f

def z1395 : W := mkw 0x167e883541b881aa 0x1eff003fe1fc03ff

def z1396 : W := mkw 0x4094715996d336dc 0xfbf4f1f99ff3fffc

def z1397 : W := mkw 0x4fbfeffffc98148e 0x27bffffffe1c1c0f

def z1398 : W := mkw 0x004010000363a210 0xc840000001e3e230

def z1399 : W := mkw 0x0dbeeb7ffc000000 0x02bff03ffe000000

def z1400 : W := mkw 0x0fbfeffffc9c4c8f 0x27bffffffe1c1c0f

def z1401 : W := mkw 0x2168ba2e1b63a775 0xdff8fe3e1fe3e3ff

def z1402 : W := mkw 0x4094715996d316cc 0xb3fff1ffffd31fcc

def z1403 : W := mkw 0x01bceb7f9db001a8 0x1bfcffff9ff003fc

def z1404 : W := mkw 0x4000100003f317ec 0xb840000001f31ffc

def z1405 : W := mkw 0x204010000243a250 0xd040000001c3e3c0

def z1406 : W := mkw 0x0000220a18000000 0x03b8fe3e1e000000

def z1407 : W := mkw 0x0dabefeefc000000 0x03bbfffe7e000000

def z1408 : W := mkw 0x0168ba2e1b638240 0xd3f8fe3e1fe3e3c0

def z1409 : W := mkw 0x0dbfeffffc901000 0x23bffffffe101c00

def z1410 : W := mkw 0x6040100003f3b3f8 0xd840000001e3e3f0

def z1411 : W := mkw 0x423e100003fb16cc 0xb27f000001ff1fcc

def z1412 : W := mkw 0x4094615994901088 0x03b4f1f99e000000

def z1413 : W := mkw 0x009565d9b4000000 0x03b7f1f9fe000000

def z1414 : W := mkw 0x0000100002d77e15 0xec40000001fffe3f

def z1415 : W := mkw 0x0dbfeffffc00008a 0x07bffffffe00000f

def z1416 : W := mkw 0x2d6b9ea66b63a370 0xd84b0e0661e3e3f0

def z1417 : W := mkw 0x2054101103f3a3f8 0xdaf4003981f3e3fc

def z1418 : W := mkw 0x047fdd8001f29000 0xe37fffc001f3fc00

def z1419 : W := mkw 0x56bfedd9949c5c8c 0x23bffff99e1c1c0c

def z1420 : W := mkw 0x42967159d6db16ce 0xbffff1ffffff1fff

def z1421 : W := mkw 0x0128aa2e18000000 0x03bffe3ffe000000

def z1422 : W := mkw 0x0128aa2e18000000 0x0bf8fe3e1e200230

def z1423 : W := mkw 0x1fffeffffd2cc922 0x4fbffffffe2ce033

def z1424 : W := mkw 0x0028a80810000000 0x03b8fe381e000000

def z1425 : W := mkw 0x206810240363a370 0xd870003801e3e3f0

def z1426 : W := mkw 0x409545d184945c8c 0x200701c1801c1c0c

def z1427 : W := mkw 0x6180225b9e0126dc 0x108000399e0003cc

def z1428 : W := mkw 0x0dbfeffffc000000 0x03fffffffe3c0000

def z1429 : W := mkw 0x00298ec2ac000000 0x03bfffc7fe000000

def z1430 : W := mkw 0x2240100003fba3fa 0xd840000001e3e3f0

def z1431 : W := mkw 0x0dbfefdbbc000000 0x03bffff99e000000

def z1432 : W := mkw 0x0dabefeefc000000 0x038fffc7fe000000

def z1433 : W := mkw 0x0da9efeebc000000 0x0130fff81e000000

def z1434 : W := mkw 0x0128aa2e18000000 0x0108fe061e000000

def z1435 : W := mkw 0x204010000363a370 0xdaf0003801e3e3f0

def z1436 : W := mkw 0x2168ba2e3b63a371 0xdff8fe3e7fe3e3f3

def z1437 : W := mkw 0x1455dd9100d6d888 0xf3f4fff981d3ffcc

def z1438 : W := mkw 0x0dbfeffffc0001aa 0x13bffffffe0001c0

def z1439 : W := mkw 0x023e003541b801aa 0xbfff01ffe1ff1fff

def z1440 : W := mkw 0x0dbfeffffc044800 0x23bffffffe1c1c00

def z1441 : W := mkw 0x063fcfc2adb80000 0x0fffffc7fffc023f

def z1442 : W := mkw 0x0000100002430644 0xb040000001d31fcc

def z1443 : W := mkw 0x166b9c80016ec800 0xe37fffc001fffc00

def z1444 : W := mkw 0x167fdd9141fed88a 0xefffffc7e1fffe3f

def z1445 : W := mkw 0x4000101102d316cc 0xb0c0003981d31fcc

def z1446 : W := mkw 0x008167cabc000000 0x038fffc7fe000000

def z1447 : W := mkw 0x1469dda40166d920 0xfbf8fffe01e3fff0

def z1448 : W := mkw 0x566b9c8003ffdecc 0xf04b0e0001ffffcc

def z1449 : W := mkw 0x00689a260b63a330 0xdbf8fe3e1fe3e3f0

def z1450 : W := mkw 0x0dbfeffffc0001aa 0x1ffffffffe3c03ff

def z1451 : W := mkw 0x1dffeffffc04c800 0x43bffffffe00e000

def z1452 : W := mkw 0x6980227ffe0127fc 0x1880003ffe0003fc

def z1453 : W := mkw 0x4094615994001404 0x23b4f1f99e001c00

def z1454 : W := mkw 0x1240100003ffffbf 0xfc40000001ffffff

def z1455 : W := mkw 0x167fddb541fed9aa 0xf3fffff981ffffcc

def z1456 : W := mkw 0x04bfedfdd4000000 0x03bffffffe000000

def z1457 : W := mkw 0x047fdd800166c800 0xe37fffc001fffc00

def z1458 : W := mkw 0x4080614894001404 0x2100f1c01e001c00

def z1459 : W := mkw 0x4080105186d316cc 0xb040000181d31fcc

def z1460 : W := mkw 0x0128aa2e18000000 0x0130fe381e000000

def z1461 : W := mkw 0x0d81effffc0001aa 0x1d80fffffe0003ff

def z1462 : W := mkw 0x4200100003ff7fff 0xfc40000001ffffff

def z1463 : W := mkw 0x12699c8001fed800 0xe37fffc001fffc00

def z1464 : W := mkw 0x0c9765d9f4000000 0x0107f1c1fe000000

def z1465 : W := mkw 0x0dbfeffffc900088 0x13bfffffffc001c0

def z1466 : W := mkw 0x0d81efcabc000000 0x030fffc01e000000

def z1467 : W := mkw 0x0d81efcabc000000 0x0388ffc61e000000

def z1468 : W := mkw 0x1d81efcabc045800 0x2100ffc01e001c00

def z1469 : W := mkw 0x1455dd8000d6d800 0xe104ffc00013fc00

def z1470 : W := mkw 0x4080714896d316cc 0xb3f0f1f81fd31fcc

def z1471 : W := mkw 0x4028102403f317ec 0xbaf8003e01f31ffc

def z1472 : W := mkw 0x4000100002d316cc 0xbecf0007e1ff1fff

def z1473 : W := mkw 0x163e413541b811aa 0x1eff003fe1fc03ff

def z1474 : W := mkw 0x0028202c11200120 0x1bf8f03e1fe003f0

def z1475 : W := mkw 0x1455dd8000d6d800 0xe130ffc001c3fc00

def z1476 : W := mkw 0x013eaa2e18000000 0x03bffe3e1e000000

def z1477 : W := mkw 0x0128aa2e19200120 0x0bb8fe3e1e200030

def z1478 : W := mkw 0x0dbfeffffc002010 0x4bbffffffe20e030

def z1479 : W := mkw 0x3541ffcabe47fe55 0xe100ffc01e03fc00

def z1480 : W := mkw 0x527e103543ffdfee 0xfeff003fe1ffffff

def z1481 : W := mkw 0x0dbfeffffc044800 0xe3bffffffe03fc00

def z1482 : W := mkw 0x053eeb2e18000000 0x03b8fe3e1e000000

def z1483 : W := mkw 0x023e103543fb03ea 0x9eff003fe1ff03ff

def z1484 : W := mkw 0x0d2aaa2e58000000 0x03b8fe3e1e000000

def z1485 : W := mkw 0x0068d90001629000 0xe378ffc001e3fc00

def z1486 : W := mkw 0x01bce97d94000000 0x03b4f1f99e000000

def z1487 : W := mkw 0x0bbeaa7ffdb801aa 0x1ffffe3ffffc03ff

def z1488 : W := mkw 0x0dbeeb3f58000000 0x00b0f03e1e000000

def z1489 : W := mkw 0x0168aa2e19208000 0x43b8fe3e1e20e000

def z1490 : W := mkw 0x01a8aa7f9c000000 0x03b8fe3f9e000000

def z1491 : W := mkw 0x0fbfeffffd280122 0x1fffffffffec03f3

def z1492 : W := mkw 0x423e103543fb17ee 0xb070003801d31fcc

def z1493 : W := mkw 0x0401cfc2ac000000 0x0100ffc01e000000

def z1494 : W := mkw 0x21689a260b63a370 0xdaf80e3e01e3e3f0

def z1495 : W := mkw 0x2128aa2e18000160 0x13b8fe3e1e0001c0

def z1496 : W := mkw 0x2168ba2e1b63a370 0xd938fe3e1fe3e1f0

def z1497 : W := mkw 0x21698ea62924e931 0x48080e060020e030

def z1498 : W := mkw 0x569745d1a49c5c8d 0x240701c1e01c1c0f

def z1499 : W := mkw 0x0100aa2e18000000 0x0180fe3e1e000000

def z1500 : W := mkw 0x167fddb541fed9aa 0xf3ffffffe1fffdc0

def z1501 : W := mkw 0x3657558003fffb70 0xf84701c001fffff0

def z1502 : W := mkw 0x2fffeffffdb8a1ba 0x5ffffffffffce3ff

def z1503 : W := mkw 0x4014510002d316cc 0xb04401c001d31fcc

def z1504 : W := mkw 0x5200100002df5ecc 0xb040000001df1fcc

def z1505 : W := mkw 0x604010000363a7fc 0xd840000001e3e3fc

def z1506 : W := mkw 0x0129aeae38046811 0x4fbbfe3e7e2ce033

def z1507 : W := mkw 0x409461599400048c 0x03b4f1f99e00000c

def z1508 : W := mkw 0x0d97effffc000000 0x0187fffffe000000

def z1509 : W := mkw 0x32401000036feb70 0xd840000001efe3f0

def z1510 : W := mkw 0x0dbfeffffc000000 0x013bfffe7e000000

def z1511 : W := mkw 0x09a9aefffc000000 0x03bffffffe000000

def z1512 : W := mkw 0x167fdd8001fed800 0xe374ffc001d3fc00

def z1513 : W := mkw 0x0d95efdbbc000000 0x0130fff81e000000

def z1514 : W := mkw 0x04bfefdbbc000000 0x03bffffffe000000

def z1515 : W := mkw 0x400114c0a6d75ecd 0xb44701c1e1df1fcf

def z1516 : W := mkw 0x009567dbbc900088 0x1ffffffffffc03ff

def z1517 : W := mkw 0x0994637ffc000000 0x00b0f03ffe000000

def z1518 : W := mkw 0x4000100002d31644 0xa040000001d31c00

def z1519 : W := mkw 0x0d81efeefc000000 0x0100ffc67e000000

def z1520 : W := mkw 0x0dbfeffffc900088 0x03bffffffe10000c

def z1521 : W := mkw 0x167fddb541fed9aa 0xf77ffff9e1fffdcf

def z1522 : W := mkw 0x5617558002df5ecc 0xb04701c001df1fcc

def z1523 : W := mkw 0x013faefffc000000 0x03bffffffe000000

def z1524 : W := mkw 0x604010000363b774 0xf840000001e3fff0

def z1525 : W := mkw 0x1457dd800046d800 0xe107ffc00003fc00

def z1526 : W := mkw 0x167fddb501fed9a8 0xfbffffff81fffffc

def z1527 : W := mkw 0x4094715996d316cc 0xbff4f1f99fff1fff

def z1528 : W := mkw 0x02bf67fffdb801aa 0x1ffffffffffc03ff

def z1529 : W := mkw 0x147ddd8001f6d800 0xe37cffc001f3fc00

def z1530 : W := mkw 0x073fefbf59b801aa 0x1ffffffffffc03ff

def z1531 : W := mkw 0x000126cabc000000 0x03bffffffe000000

def z1532 : W := mkw 0x1fffeffffd2ce811 0x4fbffffffe2ce033

def z1533 : W := mkw 0x4000100002d316cc 0xa000000000131c0c

def z1534 : W := mkw 0x0fbfeffffdb80122 0x0ffffffffffc0033

def z1535 : W := mkw 0x167fddb541fed920 0xfbffffffe1fffff0

def z1536 : W := mkw 0x00280035412001aa 0x1eff003fe1fc03ff

def z1537 : W := mkw 0x56d755d187ffdecc 0xf04701c181ffffcc

def z1538 : W := mkw 0x167fddb541fed9aa 0xef7fffc7e1fffc3f

def z1539 : W := mkw 0x5696715996db16cc 0xb3f4f1f99fd31fcc

def z1540 : W := mkw 0x0dbfeffffc000000 0x010fffc7fe000000

def z1541 : W := mkw 0x0128aa2e18000000 0x00b0f03e1e000000

def z1542 : W := mkw 0x05bfefff9c000000 0x03bfffff9e000000

def z1543 : W := mkw 0x0000100002d31604 0xa040000001d31e0c

def z1544 : W := mkw 0x0da9efeebd200120 0x1bf8fffe1fe003f0

def z1545 : W := mkw 0x0d95efdbbc000000 0x0104ffc19e000000

def z1546 : W := mkw 0x4080227ffe0127ff 0x1c80003ffe0003ff

def z1547 : W := mkw 0x4980227ffe0126dd 0x1c80003ffe0003ff

def z1548 : W := mkw 0x0c8165c8b4000000 0x0100f1c01e000000

def z1549 : W := mkw 0x0980637ffc000000 0x0180f1fffe000000

def z1550 : W := mkw 0x2100226ebe012775 0x1880003e1e0003f0

def z1551 : W := mkw 0x21698ea60924e930 0x480b0e06002ce030

def z1552 : W := mkw 0x0cbfcfd3ec000000 0x03bfffc7fe000000

def z1553 : W := mkw 0x627e103543fbb7fe 0xfeff003fe1ffffff

def z1554 : W := mkw 0x167fdd9141fed88a 0xf7fffff9e1ffffcf

def z1555 : W := mkw 0x1effdd9141fed800 0xe37fffc001fffc00

def z1556 : W := mkw 0x2dbfeffffc000160 0x13bffffffe0001c0

def z1557 : W := mkw 0x0000224abe012655 0x1c80003ffe0003ff

def z1558 : W := mkw 0x043fcdb540044800 0xefffffffe03ffe3f

def z1559 : W := mkw 0x376aba2e1b6ba370 0xdbf8fe3e1fe3e3f0

def z1560 : W := mkw 0x549545d184945c8c 0x200401c180101c0c

def z1561 : W := mkw 0x1240100003fffe15 0xe040000001fffc00

def z1562 : W := mkw 0x236a9a264bfba3fa 0xdc4b0e0661ffe3ff

def z1563 : W := mkw 0x6000100002d337fc 0xb840000001d31ffc

def z1564 : W := mkw 0x1f97efcabc9c5800 0x2107ffc01e1c1c00

def z1565 : W := mkw 0x4014100002d316cc 0xb274000001d31fcc

def z1566 : W := mkw 0x4c9755d1e6d316cc 0xb04701c1e1d31fcc

def z1567 : W := mkw 0x2168ba2e1b63a370 0xd3b8fe3e1fc3e1c0

def z1568 : W := mkw 0x2168aa2e1800a010 0x43b8fe3e1e00e000

def z1569 : W := mkw 0x204010000363a370 0xc80000000023e030

def z1570 : W := mkw 0x4094715996d316cc 0xb374f1f81fd31dc0

def z1571 : W := mkw 0x409555d1a6d77edd 0xfc4701c1e1ffffff

def z1572 : W := mkw 0x0d3faebf78000000 0x03bffe3ffe000000

def z1573 : W := mkw 0x1441dd800046d800 0xe140ffc0003ffc00

def z1574 : W := mkw 0x233e227fffb927ff 0x1eff003ffffc03ff

def z1575 : W := mkw 0x204010000247ee55 0xec400000003ffe3f

def z1576 : W := mkw 0x0028322e1b632370 0xdbf8fe3e1fe3e3f0

def z1577 : W := mkw 0x204010000243a250 0xc84000000023e230

def z1578 : W := mkw 0x0200100003fb03ea 0x9c40000001ff03ff

def z1579 : W := mkw 0x4094715996d316cc 0xf3fcfff99ff3ffcc

def z1580 : W := mkw 0x0fbfeffffdb801aa 0x1fbfffffffc003ff

def z1581 : W := mkw 0x0128a82c10000000 0x03b0f0381e000000

def z1582 : W := mkw 0x42be617dd498148e 0x27bff1fffe1c1c0f

def z1583 : W := mkw 0x147fdd800166d800 0xe37fffc001e3fc00

def z1584 : W := mkw 0x167fdd8001fed800 0xe3ffffc181fffe0c

def z1585 : W := mkw 0x4dbfeffffc0000c8 0x13bffffffe0001c0

def z1586 : W := mkw 0x0d81efeebc000000 0x0180fffe1e000000

def z1587 : W := mkw 0x0dbfeffffc046811 0xeffffffffe3ffc33

def z1588 : W := mkw 0x4000104086d316cc 0xb04401c181d31fcc

def z1589 : W := mkw 0x204116822b67eb71 0xdc4b0e0661efe3f3

def z1590 : W := mkw 0x2de9efeebd20a130 0x4908ffc61e20e030

def z1591 : W := mkw 0x60d4515187f3b7fc 0xf84401c181f3fffc

def z1592 : W := mkw 0x0128aa6ebc000000 0x03b8fe3ffe000000

def z1593 : W := mkw 0x1febefcabd2cc800 0x410bffc01e2ce000

def z1594 : W := mkw 0x63be227fdfb927fe 0x1eff003ffffc03ff

def z1595 : W := mkw 0x0fbfeffffdb80120 0x1bfffffffffc03f0

def z1596 : W := mkw 0x0dbfeffffc044c05 0x23bffffffe001c00

def z1597 : W := mkw 0x0094615994000000 0xa3f4f1f99e131c00

def z1598 : W := mkw 0x000136cabe476e55 0xe100ffc01e03fc00

def z1599 : W := mkw 0x1441dd800046d800 0xefcfffc7e03ffe3f

def z1600 : W := mkw 0x204010000363a370 0xdb480e0001e3e3f0

def z1601 : W := mkw 0x167fcfc2ad2ce811 0x4fbfffc7fe2ce033

def z1602 : W := mkw 0x023e002401b80120 0x1eff003fe1fc03ff

def z1603 : W := mkw 0x4094515186d316cc 0xa00401c180131c0c

def z1604 : W := mkw 0x0dbfeffffc000088 0x13bffffffe0003cc

def z1605 : W := mkw 0x2168ba2e1b63a370 0xfbfcfffe1ff3fff0

def z1606 : W := mkw 0x0d83efcafc000000 0x0103ffc07e000000

def z1607 : W := mkw 0x167fddb541fed888 0xf3ffffffe1ffffcc

def z1608 : W := mkw 0x0dbfeffffc044c05 0x2ffffffffe3c1e3f

def z1609 : W := mkw 0x173fefae189c5800 0x23bffffe1e1c1c00

def z1610 : W := mkw 0x0128aa6e9c000000 0x03bcffff9e000000

def z1611 : W := mkw 0x4000103542d317ee 0xbcc0003fe1d31fff

def z1612 : W := mkw 0x0d95efdbbc000000 0x03bffffffe000000

def z1613 : W := mkw 0x163fcfc2ac9c5c05 0x27bfffc7fe1c1c0f

def z1614 : W := mkw 0x2128226ebf212775 0x1eff003ffffc03ff

def z1615 : W := mkw 0x2256101143fba3fa 0xdc470001e1ffe3ff

def z1616 : W := mkw 0x0000100002d302c8 0x9040000001d303cc

def z1617 : W := mkw 0x0dbfeffffc044801 0x07bffffffe0c0003

def z1618 : W := mkw 0x023e003541b801aa 0x1cb7003fe1dc03ff

def z1619 : W := mkw 0x167fdd8001fed9aa 0xffffffc7e1ffffff

def z1620 : W := mkw 0x0dbfeffffc000000 0xc3fffffffe23e000

def z1621 : W := mkw 0x1240100003ffde04 0xe040000001fffe0c

def z1622 : W := mkw 0x0014305996d306cc 0xb3f4f1f99fd31fcc

def z1623 : W := mkw 0x0da9efeebc000000 0x0108ffc61e000000

def z1624 : W := mkw 0x376b8ea6292ce931 0x4c0b0e06602ce033

def z1625 : W := mkw 0x0094635bbc000000 0x03b4f1fffe000000

def z1626 : W := mkw 0x0040d90000429000 0xe100ffc00003fc00

def z1627 : W := mkw 0x4000100002477e55 0xec400000003ffe3f

def z1628 : W := mkw 0x204010000363a774 0xf840000001f3fffc

def z1629 : W := mkw 0x21689a260b63a370 0xc8080e060023e030

def z1630 : W := mkw 0x0200003541b801aa 0x1ecf003fe1fc03ff

def z1631 : W := mkw 0x2140ba0a1a43a250 0xdbf8fe3e1fe3e3f0

def z1632 : W := mkw 0x0980224abe012615 0x000000001e000000

def z1633 : W := mkw 0x367fdd8001fed960 0xf37fffc001fffdc0

def z1634 : W := mkw 0x0fbfeffffdb801aa 0x13ffffffffd003cc

def z1635 : W := mkw 0x21409a020a43a250 0xc0000e000003e000

def z1636 : W := mkw 0x043fed8810000000 0x03bffff81e000000

def z1637 : W := mkw 0x167fdd8001fed800 0xe378ffc001e3fc00

def z1638 : W := mkw 0x0068ba0a1b63a250 0xdbf8fe3e1fe3e3f0

def z1639 : W := mkw 0x0000100002430240 0x8000000000030000

def z1640 : W := mkw 0x204114800367eb70 0xfb4f0fc001fffff0

def z1641 : W := mkw 0x167fdd8001fed800 0xe77fffc1e1fffc0f

def z1642 : W := mkw 0x0d80eb0a18000000 0x0100fe001e000000

def z1643 : W := mkw 0x0dbfeffffc044800 0xeffffffffe3ffe3f

def z1644 : W := mkw 0x2168ba2e1b63a370 0xd9b0fe3e1fc3e3f0

def z1645 : W := mkw 0x204010240363a370 0xd8c0003e01e3e3f0

def z1646 : W := mkw 0x41bceb7f9c90148c 0x23bcffff9e101c0c

def z1647 : W := mkw 0x0129aeae18044800 0xe3fffffe1e3ffc00

def z1648 : W := mkw 0x0180eb4a9c000000 0x0100ffc01e000000

def z1649 : W := mkw 0x053fef8a18000000 0x033fffc01e000000

def z1650 : W := mkw 0x0d29aeae38000000 0x03b8fe3e1e000000

def z1651 : W := mkw 0x0128aa2e18000000 0x13f8fe3e1fc003c0

def z1652 : W := mkw 0x0fbfeffffd280122 0x03bffffffe000000

def z1653 : W := mkw 0x0da9efeebc000000 0x03bffffffe000000

def z1654 : W := mkw 0x146bdd800046d800 0xe10bffc00003fc00

def z1655 : W := mkw 0x3240100003ffff75 0xfc40000001ffffff

def z1656 : W := mkw 0x4000100002d316cc 0xb2c4000181d31fcc

def z1657 : W := mkw 0x0fbfeffffdb801aa 0x17bfffffffdc01cf

def z1658 : W := mkw 0x01bceb3f18000000 0x03b8fe3e1e000000

def z1659 : W := mkw 0x4094225bbe9126dd 0x1eff003ffffc03ff

def z1660 : W := mkw 0x0fbfeffffd280122 0x0ffffffffe3c023f

def z1661 : W := mkw 0x000106c2ae056e15 0xed0f0fc7fe3ffc3f

def z1662 : W := mkw 0x176baeae192cc800 0x43bbfe3e1e2ce000

def z1663 : W := mkw 0x0dbee93d50000000 0x03b0f0381e000000

def z1664 : W := mkw 0x1fbfeffffdbc59aa 0x3ffffffffffc1fff

def z1665 : W := mkw 0x027ed90001fa9000 0xe37fffc001fffc00

def z1666 : W := mkw 0x0980aa7ffc000000 0x0180fe3ffe000000

def z1667 : W := mkw 0x043fcfc2ac000000 0x033fffc01e000000

def z1668 : W := mkw 0x1fbfeffffc9c5800 0xe3fffffffe3ffc00

def z1669 : W := mkw 0x063fcff7edb801aa 0x1ffffffffffc03ff

def z1670 : W := mkw 0x0994617dd4000000 0x03b4f1f99e000000

def z1671 : W := mkw 0x403e103542d316cc 0xb2ff003fe1d31fcc

def z1672 : W := mkw 0x0000320a1a432250 0xd3f0fe381fc3e3c0

def z1673 : W := mkw 0x0fbfeffffdb80000 0x03bfffffffc00000

def z1674 : W := mkw 0x4080301912d316cc 0xb040003801d31fcc

def z1675 : W := mkw 0x0fabefeefd280122 0x0d0bffc67e2c0033

def z1676 : W := mkw 0x0e9765d9f498008a 0x17f7f1f9ffdc03cf

def z1677 : W := mkw 0x0da9effffc000000 0x03b8fffffe000000

def z1678 : W := mkw 0x0094615994000000 0x0104f1c19e000000

def z1679 : W := mkw 0x127cd90001fed800 0xe37cffc001fffc00

def z1680 : W := mkw 0x237e9a374bfba3fa 0xdeff0e3fe1ffe3ff

def z1681 : W := mkw 0x1655dd8001fed800 0xe374ffc001fffc00

def z1682 : W := mkw 0x4080514086d316cc 0xb04001c001d31fcc

def z1683 : W := mkw 0x167fdda401fed9aa 0xfffffffe01ffffff

def z1684 : W := mkw 0x0dbeeb7ffc000000 0x03b4f1fffe000000

def z1685 : W := mkw 0x0dabaefffc000000 0x03bbfe3ffe000000

def z1686 : W := mkw 0x0fbfeffffdb80000 0x0ffffffffffc023f

def z1687 : W := mkw 0x013caa3f18000000 0x03bcfe3f9e000000

def z1688 : W := mkw 0x0dffeffffd208000 0x43bffffffe20e000

def z1689 : W := mkw 0x06bfedd995b80088 0x13fffff99ffc03cc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z7,z2,z8,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z10,z6]),(0,[z1,z11,z12,z2,z9,z5,z6])],[(0,[z1,z13,z2,z3,z9,z5,z6]),(0,[z14,z1,z2,z3,z15,z9,z6])],[(0,[z1,z2,z16,z9,z5,z17,z6]),(0,[z1,z2,z3,z9,z18,z5,z6]),(0,[z1,z2,z16,z19,z9,z5,z6])],[(0,[z20,z1,z2,z3,z9,z5,z6]),(0,[z21,z22,z2,z3,z9,z5,z6]),(0,[z1,z2,z23,z24,z9,z5,z6]),(0,[z1,z25,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z26,z6])],[(0,[z27,z1,z2,z3,z9,z5,z6])],[(1,[z1,z2,z3,z9,z5,z28]),(0,[z1,z29,z2,z3,z9,z5,z6])],[(0,[z1,z30,z2,z31,z9,z5,z6]),(0,[z1,z2,z3,z9,z32,z5,z6]),(0,[z1,z2,z24,z9,z33,z5,z6])],[(0,[z1,z34,z2,z16,z9,z5,z6]),(0,[z1,z35,z2,z3,z9,z5,z6]),(0,[z1,z36,z2,z3,z9,z5,z6])],[(1,[z37,z1,z2,z3,z9,z6]),(0,[z1,z2,z16,z3,z4,z5,z6]),(0,[z1,z2,z38,z3,z9,z5,z6])],[(0,[z1,z2,z39,z9,z33,z5,z6]),(0,[z1,z2,z3,z9,z5,z40,z6]),(0,[z1,z41,z2,z3,z9,z5,z6]),(0,[z1,z2,z42,z8,z9,z5,z6]),(0,[z1,z2,z43,z3,z9,z5,z6]),(0,[z1,z11,z2,z9,z44,z5,z6]),(0,[z1,z2,z3,z9,z45,z5,z46])],[(0,[z1,z2,z47,z3,z9,z5,z6]),(0,[z1,z2,z8,z9,z5,z48,z6])],[(0,[z1,z49,z2,z9,z33,z5,z6]),(0,[z1,z2,z3,z50,z4,z5,z6]),(0,[z1,z2,z3,z9,z51,z5,z6])],[(0,[z52,z1,z3,z9,z53,z5,z6]),(0,[z1,z54,z2,z55,z9,z5,z6]),(0,[z1,z56,z2,z3,z9,z5,z6])],[(0,[z1,z11,z2,z9,z45,z5,z6])],[(0,[z1,z2,z3,z9,z57,z5,z6]),(0,[z1,z11,z49,z2,z9,z5,z6]),(0,[z1,z2,z9,z33,z5,z58,z6]),(0,[z1,z2,z3,z9,z59,z5,z6])],[(0,[z1,z2,z23,z9,z33,z5,z6]),(0,[z1,z2,z3,z9,z5,z60,z6])]],
   [[(0,[z1,z2,z3,z9,z61,z5,z6]),(0,[z1,z2,z62,z3,z9,z5,z6]),(0,[z1,z2,z3,z4,z53,z5,z6]),(0,[z1,z63,z2,z3,z15,z5,z6])],[(0,[z1,z2,z39,z3,z64,z5,z6]),(1,[z1,z65,z2,z9,z5,z6]),(0,[z1,z66,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z67]),(1,[z1,z2,z68,z9,z5,z6]),(0,[z14,z1,z2,z9,z5,z69,z6])],[(0,[z1,z2,z3,z9,z5,z70,z6]),(0,[z1,z2,z3,z4,z5,z71,z6]),(0,[z1,z2,z3,z64,z5,z46,z6]),(0,[z1,z72,z2,z3,z9,z5,z6]),(0,[z73,z1,z2,z3,z9,z5,z6])],[(0,[z74,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z48,z75]),(0,[z1,z2,z3,z9,z76,z5,z6]),(0,[z1,z2,z3,z9,z6,z77,z78]),(0,[z1,z2,z3,z9,z5,z79,z6])],[(1,[z22,z2,z3,z9,z57,z6]),(0,[z1,z80,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z45,z46,z6])],[(0,[z81,z1,z2,z3,z9,z5,z6]),(1,[z1,z82,z2,z9,z5,z6])],[(0,[z1,z2,z83,z3,z9,z5,z6]),(0,[z1,z11,z2,z23,z9,z5,z6]),(0,[z1,z2,z9,z5,z84,z69,z6])],[(0,[z1,z2,z8,z9,z33,z5,z6]),(0,[z1,z2,z85,z3,z9,z5,z6]),(0,[z1,z2,z9,z86,z33,z5,z6]),(0,[z1,z2,z9,z5,z69,z6,z6])],[(0,[z1,z2,z87,z9,z5,z46,z6])],[(0,[z1,z2,z3,z88,z9,z5,z6]),(0,[z1,z89,z2,z3,z90,z5,z6]),(0,[z1,z2,z3,z9,z5,z91,z6]),(0,[z1,z2,z3,z9,z5,z6,z77])],[(0,[z1,z2,z3,z92,z9,z5,z6]),(0,[z93,z1,z2,z3,z9,z5,z6]),(0,[z1,z11,z2,z9,z94,z5,z6])],[(0,[z95,z1,z2,z3,z9,z5,z6]),(0,[z96,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z97,z3,z9,z5,z6]),(0,[z98,z1,z2,z3,z99,z5,z6]),(0,[z1,z2,z3,z100,z9,z5,z6]),(0,[z1,z2,z3,z9,z101,z5,z6]),(0,[z1,z54,z2,z3,z64,z5,z6]),(0,[z1,z102,z82,z2,z9,z5,z6])],[(0,[z103,z1,z2,z3,z9,z5,z6]),(0,[z1,z104,z82,z2,z9,z5,z6]),(0,[z1,z2,z16,z9,z5,z105,z6]),(0,[z1,z2,z3,z106,z9,z5,z6]),(0,[z1,z2,z3,z107,z9,z5,z6]),(1,[z1,z2,z3,z9,z6,z77])],[(0,[z1,z2,z3,z9,z108,z5,z6]),(0,[z109,z1,z2,z9,z33,z5,z6])],[(0,[z0,z1,z3,z9,z53,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z110]),(0,[z22,z1,z2,z3,z64,z5,z6]),(0,[z1,z2,z8,z9,z5,z111,z6]),(0,[z1,z49,z2,z3,z112,z5,z6]),(0,[z1,z2,z9,z33,z5,z6,z113]),(0,[z1,z114,z2,z3,z9,z5,z6])]],
   [[(0,[z1,z115,z2,z9,z5,z69,z6])],[(0,[z1,z115,z2,z8,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z116,z6]),(1,[z1,z2,z87,z9,z5,z6])],[(0,[z1,z2,z3,z117,z9,z5,z6]),(0,[z1,z65,z11,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z118])],[(0,[z119,z1,z2,z3,z9,z5,z6]),(0,[z120,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z121,z64,z5,z6]),(0,[z1,z2,z3,z122,z9,z5,z6]),(0,[z98,z1,z2,z16,z9,z5,z6]),(0,[z21,z1,z82,z2,z9,z5,z6]),(0,[z14,z1,z2,z3,z9,z5,z113]),(0,[z1,z2,z3,z9,z123,z5,z6])],[(0,[z1,z2,z9,z99,z33,z5,z6])],[(0,[z124,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z125,z6]),(0,[z1,z126,z2,z16,z9,z5,z6]),(0,[z14,z119,z1,z2,z3,z9,z5]),(0,[z1,z2,z127,z3,z9,z5,z6]),(0,[z128,z1,z2,z3,z9,z5,z6])],[(0,[z0,z1,z2,z3,z9,z129,z6]),(0,[z1,z130,z2,z3,z9,z5,z6]),(0,[z1,z2,z131,z3,z9,z5,z6])],[(0,[z1,z2,z132,z3,z9,z5,z6]),(0,[z1,z2,z9,z4,z5,z69,z6]),(0,[z1,z2,z3,z9,z5,z6,z133])],[(0,[z1,z2,z3,z134,z9,z5,z6]),(0,[z1,z2,z135,z3,z9,z5,z6]),(1,[z1,z2,z9,z136,z5,z6])],[(0,[z137,z1,z2,z8,z9,z5,z6]),(0,[z1,z2,z16,z64,z9,z5,z6])],[(0,[z0,z52,z2,z3,z9,z5,z6]),(0,[z138,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z139,z9,z5,z69,z6]),(0,[z140,z1,z2,z3,z9,z5,z6]),(0,[z140,z1,z2,z23,z3,z5,z6]),(0,[z1,z141,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z142,z6]),(0,[z1,z2,z143,z9,z5,z58,z6]),(0,[z1,z2,z9,z45,z5,z144,z6])],[(1,[z1,z2,z145,z3,z5,z6]),(0,[z146,z1,z2,z16,z9,z5,z6]),(0,[z1,z82,z2,z9,z5,z6,z75]),(1,[z1,z2,z3,z9,z5,z67])],[(0,[z22,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z147,z5,z6])],[(1,[z1,z2,z148,z9,z5,z6]),(1,[z1,z82,z2,z4,z5,z6]),(0,[z1,z11,z2,z9,z53,z5,z6]),(1,[z14,z1,z2,z3,z9,z149])]],
   [[(0,[z1,z2,z9,z33,z5,z17,z6]),(0,[z1,z2,z55,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z150,z6])],[(0,[z1,z2,z3,z9,z151,z5,z6]),(0,[z1,z30,z2,z16,z9,z5,z6]),(0,[z1,z2,z9,z5,z152,z69,z6]),(0,[z1,z11,z2,z9,z5,z71,z6])],[(0,[z1,z2,z3,z4,z5,z69,z6]),(0,[z1,z2,z3,z153,z9,z5,z6]),(1,[z1,z2,z154,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z155])],[(1,[z1,z2,z8,z9,z5,z6]),(0,[z1,z2,z8,z9,z5,z46,z6]),(0,[z1,z30,z82,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z156])],[(0,[z119,z1,z2,z3,z9,z5,z75]),(0,[z1,z82,z2,z9,z5,z5,z6]),(0,[z1,z2,z157,z3,z9,z5,z6]),(0,[z1,z158,z2,z3,z9,z5,z6])],[(0,[z1,z159,z3,z9,z5,z6,z75]),(0,[z1,z2,z3,z64,z51,z5,z6])],[(1,[z1,z160,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z112,z5,z6]),(0,[z1,z2,z3,z4,z5,z161,z6]),(0,[z1,z2,z3,z9,z53,z46,z6]),(0,[z14,z1,z11,z2,z9,z5,z6])],[(0,[z1,z2,z3,z9,z162,z5,z6]),(0,[z1,z82,z54,z2,z9,z5,z6]),(0,[z103,z1,z2,z3,z4,z5,z6])],[(0,[z1,z163,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z64,z57,z5,z6]),(0,[z164,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z165,z5,z6]),(0,[z14,z1,z2,z9,z33,z5,z6])],[(0,[z1,z2,z3,z9,z166,z5,z6]),(1,[z1,z2,z3,z92,z5,z6])],[(0,[z1,z2,z3,z167,z9,z5,z6])],[(0,[z1,z104,z2,z8,z9,z5,z6]),(0,[z168,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z169,z3,z9,z5,z6])],[(0,[z1,z2,z170,z3,z9,z5,z6]),(0,[z98,z1,z2,z3,z94,z5,z6])],[(0,[z171,z1,z2,z3,z9,z5,z6]),(0,[z119,z1,z2,z3,z4,z5,z6]),(0,[z120,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z122,z4,z5,z6]),(0,[z1,z2,z88,z8,z9,z5,z6]),(0,[z1,z2,z16,z9,z5,z6,z172]),(0,[z1,z2,z9,z53,z5,z69,z6]),(0,[z1,z115,z2,z3,z173,z5,z6])],[(0,[z174,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z175,z3,z9,z5,z6]),(0,[z1,z2,z3,z176,z9,z5,z6])]],
   [[],[(0,[z1,z2,z3,z177,z9,z5,z6]),(0,[z1,z104,z2,z3,z92,z5,z6]),(0,[z1,z2,z127,z3,z4,z5,z6]),(0,[z1,z72,z2,z9,z5,z105,z6]),(0,[z1,z89,z2,z9,z5,z69,z6]),(0,[z1,z178,z82,z2,z9,z5,z6]),(0,[z1,z2,z179,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z149])],[(0,[z1,z180,z2,z3,z9,z5,z6]),(0,[z21,z1,z2,z8,z9,z5,z6]),(0,[z1,z82,z2,z16,z9,z5,z6])],[(0,[z1,z82,z2,z9,z5,z6,z181])],[(0,[z1,z182,z2,z3,z9,z5,z6]),(0,[z1,z2,z2,z8,z9,z5,z6]),(0,[z1,z82,z82,z2,z9,z5,z6])],[(0,[z1,z115,z11,z2,z9,z5,z6])],[(0,[z140,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z183,z5,z17,z6]),(0,[z184,z1,z2,z3,z64,z5,z6])],[(0,[z1,z2,z3,z9,z185,z5,z6]),(0,[z1,z2,z3,z186,z9,z5,z6]),(0,[z1,z115,z2,z9,z33,z5,z6]),(0,[z1,z187,z2,z3,z9,z5,z6])],[(0,[z52,z1,z3,z9,z5,z48,z6]),(1,[z1,z2,z188,z9,z5,z6]),(1,[z1,z11,z2,z64,z5,z6])],[(0,[z1,z115,z3,z9,z5,z6,z113]),(0,[z1,z2,z3,z9,z46,z6,z149])],[(0,[z1,z189,z2,z3,z9,z5,z6])],[(1,[z1,z2,z3,z190,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z191]),(0,[z1,z2,z31,z3,z9,z5,z6]),(0,[z1,z2,z9,z33,z5,z105,z6]),(0,[z1,z11,z2,z9,z5,z192,z6]),(0,[z1,z193,z2,z3,z9,z5,z78])],[(0,[z1,z2,z3,z194,z9,z5,z6]),(0,[z1,z2,z3,z195,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z48,z6]),(0,[z1,z34,z82,z2,z9,z5,z6])],[(0,[z1,z82,z2,z9,z99,z5,z6]),(0,[z1,z2,z196,z16,z9,z5,z6]),(1,[z1,z2,z3,z90,z5,z6]),(0,[z1,z82,z89,z2,z9,z5,z6])],[(0,[z98,z1,z2,z197,z9,z5,z6]),(0,[z1,z198,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z199])],[(0,[z200,z1,z2,z3,z9,z5,z6]),(0,[z1,z201,z2,z3,z9,z5,z6])]],
   [[(0,[z1,z2,z9,z4,z33,z5,z6]),(0,[z1,z2,z202,z3,z64,z5,z6]),(1,[z1,z2,z3,z173,z5,z6]),(0,[z1,z63,z2,z3,z9,z94,z6])],[(0,[z2,z3,z122,z9,z99,z5,z6]),(0,[z1,z159,z2,z3,z9,z5,z6]),(1,[z1,z2,z203,z9,z5,z6]),(0,[z204,z1,z2,z3,z9,z5,z6]),(1,[z1,z115,z3,z9,z5,z113]),(0,[z1,z11,z2,z9,z5,z69,z6])],[(1,[z1,z2,z205,z9,z5,z6]),(0,[z1,z11,z2,z8,z9,z5,z6]),(0,[z1,z206,z2,z3,z9,z5,z6])],[(0,[z1,z2,z139,z9,z33,z5,z6]),(0,[z98,z1,z2,z3,z5,z71,z6]),(0,[z1,z2,z207,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z208])],[(0,[z1,z2,z3,z209,z9,z5,z6]),(0,[z1,z2,z3,z64,z64,z5,z6]),(0,[z1,z2,z3,z210,z9,z5,z6]),(0,[z1,z89,z2,z3,z9,z5,z113])],[(0,[z1,z2,z169,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z211,z6]),(0,[z1,z115,z89,z3,z9,z5,z6])],[(1,[z74,z1,z2,z3,z9,z5]),(0,[z1,z49,z2,z3,z64,z5,z6]),(0,[z1,z2,z9,z5,z212,z58,z6]),(0,[z1,z2,z87,z3,z9,z5,z6])],[(0,[z1,z11,z2,z9,z213,z5,z6])],[(1,[z1,z2,z9,z214,z5,z6])],[(0,[z1,z215,z2,z3,z9,z5,z6]),(0,[z98,z1,z2,z216,z3,z5,z6]),(0,[z1,z2,z8,z9,z57,z5,z6]),(0,[z1,z2,z3,z9,z5,z217,z6]),(0,[z1,z2,z3,z4,z33,z5,z6]),(0,[z1,z218,z2,z3,z9,z5,z6])],[(0,[z1,z2,z23,z3,z64,z5,z6])],[(0,[z0,z1,z3,z9,z5,z48,z6]),(0,[z1,z2,z139,z3,z64,z5,z6]),(0,[z1,z2,z219,z16,z9,z5,z6]),(0,[z1,z2,z216,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z58,z6]),(0,[z1,z2,z3,z220,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z6,z221]),(0,[z1,z82,z2,z9,z44,z5,z6])],[(0,[z1,z2,z222,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z223]),(1,[z1,z2,z9,z224,z5,z6])],[(0,[z1,z2,z3,z9,z225,z5,z6]),(0,[z1,z2,z16,z9,z4,z5,z6])],[(0,[z98,z1,z63,z2,z3,z5,z6]),(0,[z226,z1,z2,z3,z9,z5,z6]),(0,[z1,z201,z2,z3,z210,z5,z6]),(0,[z1,z2,z3,z227,z9,z5,z6]),(0,[z228,z1,z82,z2,z9,z5,z6]),(0,[z1,z2,z15,z9,z224,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z229])]],
   [[(0,[z14,z22,z1,z2,z3,z9,z6]),(0,[z1,z82,z2,z9,z45,z5,z6])],[(0,[z1,z2,z230,z3,z9,z5,z6]),(1,[z1,z2,z231,z9,z5,z6]),(0,[z1,z82,z49,z2,z9,z5,z6]),(0,[z232,z1,z2,z9,z33,z5,z6]),(1,[z1,z2,z3,z9,z5,z91]),(0,[z14,z1,z2,z3,z19,z9,z5])],[],[(0,[z1,z2,z39,z3,z9,z5,z6]),(1,[z233,z2,z121,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z234,z6])],[(0,[z1,z2,z3,z235,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z236,z6]),(0,[z1,z49,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z237,z6])],[(0,[z238,z1,z2,z3,z9,z5,z6]),(0,[z1,z239,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z240,z64,z5,z6]),(0,[z1,z82,z2,z241,z9,z5,z6])],[(0,[z1,z11,z2,z139,z9,z5,z6]),(0,[z1,z2,z242,z3,z9,z5,z6]),(0,[z1,z2,z243,z3,z9,z5,z6]),(0,[z1,z89,z2,z9,z33,z5,z6]),(0,[z244,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z3,z9,z5,z6]),(0,[z98,z1,z82,z2,z9,z5,z6]),(0,[z1,z193,z2,z16,z9,z5,z6]),(0,[z1,z201,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z245,z5,z6])],[(0,[z52,z1,z2,z16,z9,z5,z6]),(1,[z1,z246,z2,z3,z5,z6]),(1,[z1,z2,z247,z9,z5,z6]),(0,[z248,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z9,z5,z69,z6,z75]),(1,[z1,z54,z3,z4,z5,z6]),(0,[z1,z11,z2,z9,z5,z48,z6])],[(0,[z21,z2,z3,z9,z5,z17,z6]),(0,[z1,z2,z3,z9,z5,z249,z6]),(0,[z1,z2,z3,z9,z5,z6,z113]),(0,[z1,z11,z2,z24,z9,z5,z6])],[(0,[z52,z1,z30,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z250,z6]),(0,[z1,z2,z3,z9,z5,z251,z6]),(0,[z1,z11,z2,z3,z9,z5,z155])],[(0,[z1,z63,z2,z16,z9,z5,z6]),(0,[z1,z2,z16,z9,z5,z152,z6]),(0,[z1,z54,z2,z3,z9,z5,z6])],[(0,[z0,z1,z2,z3,z9,z5,z125]),(0,[z1,z2,z252,z3,z9,z5,z6]),(0,[z1,z2,z8,z122,z9,z5,z6]),(0,[z1,z201,z2,z3,z9,z53,z6]),(0,[z1,z2,z3,z15,z9,z5,z6])]],
   [[(0,[z1,z2,z253,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z254])],[(0,[z1,z2,z3,z255,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z256,z6]),(0,[z1,z2,z3,z9,z257,z5,z6])],[(0,[z1,z2,z3,z258,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z259,z6]),(1,[z260,z2,z139,z9,z5,z6]),(0,[z1,z2,z3,z9,z261,z5,z6]),(0,[z146,z1,z82,z2,z9,z5,z6]),(1,[z1,z72,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z262])],[(0,[z233,z1,z2,z16,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z263,z113])],[(0,[z260,z1,z2,z16,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z264,z6])],[(0,[z0,z1,z2,z3,z9,z265,z6]),(0,[z233,z1,z82,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z266]),(0,[z1,z267,z2,z3,z9,z5,z6]),(0,[z1,z2,z268,z16,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z46,z6]),(1,[z1,z2,z9,z5,z69,z6]),(0,[z1,z2,z269,z3,z9,z5,z6])],[(0,[z1,z2,z3,z240,z9,z5,z6]),(0,[z1,z2,z3,z121,z9,z5,z6]),(0,[z1,z115,z2,z3,z9,z5,z113]),(0,[z1,z2,z3,z9,z5,z270,z6]),(0,[z1,z11,z11,z2,z9,z5,z6])],[(0,[z1,z2,z271,z3,z9,z5,z6]),(0,[z1,z2,z15,z9,z5,z69,z6])],[(0,[z1,z2,z3,z9,z5,z272,z6]),(1,[z1,z2,z9,z86,z5,z6]),(1,[z1,z2,z9,z5,z273,z6]),(0,[z1,z2,z3,z9,z5,z6,z274]),(0,[z1,z275,z2,z3,z9,z5,z6]),(1,[z1,z2,z23,z24,z5,z6]),(0,[z109,z1,z2,z3,z9,z5,z6]),(0,[z1,z11,z2,z9,z33,z5,z6])],[],[(0,[z1,z201,z2,z276,z9,z5,z6]),(0,[z277,z1,z2,z3,z9,z5,z6])],[(0,[z278,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z9,z5,z6]),(0,[z1,z279,z2,z3,z9,z5,z6]),(0,[z1,z3,z64,z9,z4,z5,z6])],[(0,[z0,z1,z2,z16,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z17,z6]),(0,[z1,z2,z9,z5,z69,z280,z6]),(0,[z1,z104,z2,z9,z5,z69,z6]),(0,[z1,z2,z8,z9,z5,z6,z155]),(0,[z1,z2,z3,z19,z9,z5,z6])],[(0,[z1,z65,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z281,z6]),(0,[z1,z282,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z283,z9,z5,z6])],[(0,[z1,z2,z216,z3,z24,z5,z6]),(0,[z1,z284,z11,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z285,z6]),(0,[z1,z2,z9,z5,z69,z71,z6])]],
   [[(0,[z0,z1,z30,z3,z9,z5,z6]),(0,[z1,z2,z286,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z287,z6]),(0,[z288,z1,z2,z3,z9,z5,z6])],[(1,[z1,z159,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z289])],[(0,[z0,z1,z2,z3,z209,z5,z6]),(1,[z1,z2,z290,z9,z5,z6]),(0,[z1,z82,z2,z9,z5,z280,z6]),(0,[z1,z2,z16,z9,z291,z5,z6]),(0,[z1,z193,z2,z3,z19,z5,z6])],[(0,[z1,z2,z292,z3,z9,z5,z6]),(0,[z14,z1,z2,z3,z64,z5,z6])],[(0,[z21,z1,z2,z9,z5,z69,z6]),(0,[z1,z2,z3,z293,z9,z5,z6]),(0,[z1,z82,z2,z9,z5,z71,z6])],[(0,[z1,z2,z8,z19,z9,z5,z6]),(0,[z1,z2,z16,z16,z9,z5,z6]),(0,[z1,z2,z3,z64,z5,z58,z6]),(0,[z1,z2,z3,z9,z5,z294,z6]),(0,[z1,z2,z3,z9,z5,z295,z6]),(0,[z1,z2,z3,z9,z45,z5,z149])],[(0,[z0,z1,z2,z3,z296,z5,z6]),(0,[z1,z126,z2,z148,z9,z5,z6]),(1,[z21,z2,z3,z9,z17,z6]),(0,[z1,z2,z9,z297,z33,z5,z6]),(0,[z1,z11,z2,z196,z9,z5,z6]),(0,[z1,z2,z9,z245,z5,z69,z6]),(0,[z298,z14,z1,z2,z9,z5,z6]),(0,[z299,z1,z2,z3,z9,z5,z6])],[(0,[z98,z1,z2,z8,z9,z5,z6])],[(0,[z300,z1,z2,z3,z9,z5,z6]),(0,[z1,z54,z2,z3,z4,z5,z6])],[(0,[z301,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z15,z4,z5,z6]),(1,[z1,z2,z3,z302,z5,z6])],[(0,[z1,z126,z2,z8,z9,z5,z6]),(0,[z1,z2,z3,z64,z303,z5,z6]),(0,[z1,z34,z2,z9,z53,z5,z6]),(0,[z304,z1,z2,z3,z9,z5,z6]),(0,[z1,z63,z2,z3,z9,z46,z6])],[(0,[z22,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z19,z9,z5,z71])],[(0,[z1,z2,z8,z9,z5,z6,z149]),(0,[z305,z1,z2,z3,z64,z5,z6]),(1,[z1,z306,z2,z9,z5,z6])],[(0,[z146,z1,z2,z3,z9,z45,z5])],[(0,[z1,z82,z126,z2,z9,z5,z6]),(0,[z1,z307,z2,z3,z9,z5,z6]),(0,[z1,z16,z3,z8,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z308,z6]),(0,[z309,z1,z2,z3,z9,z5,z6]),(1,[z1,z310,z2,z3,z9,z5])]],
   [[(0,[z1,z2,z3,z121,z4,z5,z6]),(0,[z21,z1,z2,z3,z9,z17,z6]),(0,[z146,z1,z2,z8,z9,z5,z6]),(1,[z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z9,z5,z69,z6,z78]),(0,[z1,z2,z3,z9,z5,z6,z311])],[(0,[z312,z1,z2,z3,z9,z5,z6]),(0,[z22,z1,z2,z3,z9,z57,z6]),(0,[z1,z2,z3,z9,z5,z313,z6]),(0,[z314,z1,z2,z3,z9,z5,z6])],[(0,[z1,z115,z2,z3,z64,z5,z6]),(0,[z315,z1,z2,z3,z9,z5,z6]),(0,[z316,z1,z2,z3,z9,z5,z6]),(0,[z14,z1,z2,z3,z9,z5,z6])],[],[(1,[z1,z317,z2,z9,z5,z6]),(0,[z1,z30,z2,z8,z9,z5,z6]),(1,[z1,z2,z55,z9,z5,z6]),(0,[z1,z11,z2,z9,z5,z46,z6]),(0,[z1,z318,z2,z9,z5,z6,z149])],[(0,[z1,z82,z2,z9,z5,z6,z78]),(0,[z1,z2,z3,z9,z319,z5,z6])],[(0,[z1,z2,z3,z9,z5,z6,z320]),(0,[z1,z2,z8,z9,z5,z6,z191]),(0,[z1,z2,z3,z9,z4,z5,z6]),(0,[z1,z2,z3,z64,z5,z6,z113])],[(0,[z1,z2,z321,z3,z9,z5,z6]),(0,[z1,z322,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z323]),(0,[z1,z2,z324,z3,z9,z5,z6]),(1,[z1,z2,z3,z183,z5,z6]),(0,[z1,z325,z2,z3,z9,z5,z6]),(0,[z1,z2,z8,z195,z9,z5,z6]),(0,[z1,z2,z3,z19,z4,z5,z6]),(0,[z1,z326,z11,z2,z9,z5,z6]),(0,[z1,z2,z9,z5,z237,z69,z6])],[(0,[z1,z327,z2,z3,z9,z5,z6]),(0,[z184,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z105,z6]),(0,[z1,z2,z3,z9,z5,z328,z6])],[],[(0,[z329,z1,z2,z3,z9,z5,z6]),(1,[z1,z11,z2,z9,z5,z6])],[(0,[z1,z2,z3,z4,z57,z5,z6])],[(1,[z1,z2,z9,z33,z5,z6]),(1,[z1,z2,z9,z5,z60,z6]),(0,[z1,z2,z9,z33,z5,z152,z6]),(0,[z1,z2,z330,z3,z9,z5,z6])],[(0,[z1,z63,z2,z3,z5,z71,z6])],[(0,[z1,z2,z15,z9,z33,z5,z6])],[(0,[z1,z331,z2,z3,z9,z5,z6]),(0,[z1,z126,z2,z188,z9,z5,z6]),(0,[z332,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z64,z5,z6,z155]),(1,[z1,z2,z64,z5,z69,z6])]],
   [[(1,[z1,z7,z2,z9,z5,z6]),(0,[z1,z2,z3,z333,z9,z5,z6]),(0,[z1,z334,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z335,z6])],[(1,[z1,z2,z336,z9,z5,z6])],[(0,[z1,z126,z2,z3,z190,z5,z6]),(0,[z1,z104,z11,z2,z9,z5,z6]),(0,[z1,z2,z202,z3,z9,z5,z6])],[(0,[z1,z2,z16,z9,z45,z5,z6]),(0,[z1,z2,z3,z337,z9,z5,z6])],[(0,[z1,z104,z2,z9,z33,z5,z6]),(0,[z1,z193,z63,z2,z3,z5,z6])],[(0,[z1,z82,z2,z8,z9,z5,z6]),(0,[z1,z338,z2,z3,z9,z5,z6])],[(0,[z98,z1,z2,z205,z9,z5,z6]),(0,[z1,z2,z8,z9,z5,z58,z6]),(0,[z1,z2,z3,z64,z9,z5,z6])],[(0,[z339,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z64,z5,z17,z6]),(0,[z1,z340,z2,z3,z9,z5,z6]),(0,[z341,z1,z2,z3,z9,z5,z6]),(0,[z1,z30,z2,z3,z302,z5,z6])],[(0,[z1,z2,z3,z9,z5,z6,z342]),(0,[z1,z340,z2,z3,z5,z17,z6])],[(0,[z21,z1,z11,z2,z9,z5,z6]),(0,[z1,z2,z9,z33,z5,z343,z6]),(0,[z1,z193,z2,z3,z5,z6,z78])],[(0,[z1,z2,z3,z344,z9,z5,z6]),(0,[z1,z345,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z346,z9,z5,z6]),(0,[z1,z347,z2,z3,z9,z5,z6])],[(0,[z21,z1,z2,z9,z33,z5,z6]),(0,[z1,z2,z3,z4,z108,z5,z6]),(0,[z1,z2,z3,z9,z348,z5,z6]),(0,[z298,z1,z2,z9,z5,z69,z6])],[(0,[z349,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z23,z3,z9,z5,z6]),(0,[z1,z82,z2,z23,z9,z5,z6])],[(0,[z1,z2,z139,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z350,z5,z6]),(0,[z1,z2,z3,z64,z5,z6,z149]),(0,[z1,z193,z82,z2,z9,z5,z6])],[(0,[z52,z1,z82,z2,z9,z5,z6]),(0,[z1,z351,z2,z3,z9,z5,z6]),(1,[z1,z3,z64,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z352]),(0,[z1,z2,z3,z353,z9,z5,z6])]],
   [[(0,[z1,z2,z196,z8,z9,z5,z6]),(1,[z1,z2,z3,z112,z5,z6]),(0,[z1,z2,z3,z9,z45,z5,z113]),(0,[z1,z82,z2,z9,z94,z5,z6]),(0,[z354,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z355,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z356])],[(0,[z1,z357,z2,z3,z9,z5,z6]),(0,[z1,z2,z358,z3,z9,z5,z6])],[(0,[z14,z1,z2,z3,z9,z53,z6])],[(1,[z1,z2,z3,z166,z5,z6]),(0,[z1,z2,z3,z359,z9,z5,z6]),(0,[z1,z2,z16,z9,z5,z6,z75]),(0,[z1,z89,z2,z3,z64,z5,z6]),(0,[z1,z2,z360,z3,z9,z5,z6]),(0,[z1,z63,z82,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z361,z6]),(0,[z1,z12,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z19,z9,z5,z78])],[(0,[z140,z2,z3,z122,z9,z5,z6]),(0,[z103,z1,z2,z16,z9,z5,z6]),(1,[z1,z11,z2,z4,z5,z6]),(0,[z1,z2,z107,z9,z5,z69,z6])],[(0,[z1,z2,z362,z9,z5,z6,z78])],[(0,[z233,z2,z3,z121,z9,z5,z6]),(1,[z1,z2,z9,z5,z363,z6]),(0,[z364,z1,z2,z3,z9,z5,z6])],[(0,[z98,z1,z2,z3,z122,z5,z6]),(1,[z1,z2,z286,z9,z5,z6]),(0,[z1,z2,z8,z9,z5,z6,z113]),(0,[z1,z365,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z6,z366])],[(0,[z1,z2,z23,z121,z9,z5,z6]),(0,[z260,z1,z82,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z367,z6]),(0,[z1,z2,z3,z9,z5,z6,z172])],[(0,[z1,z11,z2,z9,z57,z5,z6]),(0,[z119,z1,z2,z16,z9,z5,z6]),(0,[z1,z2,z8,z15,z9,z5,z6]),(0,[z120,z1,z2,z16,z9,z5,z6]),(0,[z1,z2,z3,z333,z4,z5,z6]),(0,[z368,z1,z2,z3,z9,z5,z6]),(0,[z1,z30,z2,z3,z9,z105,z6]),(1,[z1,z2,z9,z369,z5,z6])],[(0,[z1,z82,z2,z139,z9,z5,z6]),(0,[z140,z1,z2,z3,z99,z5,z6]),(0,[z22,z1,z2,z359,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z370])],[(0,[z1,z2,z3,z371,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z372]),(0,[z1,z318,z2,z3,z9,z5,z6])],[(0,[z1,z2,z9,z214,z5,z17,z6])],[(0,[z1,z2,z3,z4,z5,z6,z373]),(0,[z1,z82,z2,z9,z5,z48,z6])],[(0,[z1,z338,z2,z3,z4,z5,z6]),(1,[z1,z2,z153,z9,z5,z6]),(0,[z1,z82,z2,z24,z9,z5,z6]),(0,[z1,z2,z9,z5,z46,z6,z374])]],
   [[(0,[z1,z2,z39,z3,z4,z5,z6])],[(1,[z1,z2,z170,z9,z5,z6]),(0,[z341,z1,z2,z3,z4,z5,z6])],[(0,[z0,z1,z82,z2,z9,z5,z6]),(0,[z1,z49,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z64,z5,z105,z6]),(0,[z1,z89,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z144,z6])],[(0,[z140,z1,z2,z16,z9,z5,z6]),(0,[z1,z7,z2,z3,z9,z5,z6]),(0,[z1,z11,z2,z3,z64,z5,z6])],[(0,[z1,z2,z3,z9,z5,z375,z6]),(0,[z1,z2,z3,z9,z5,z376,z6]),(0,[z1,z89,z2,z271,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z377,z6]),(0,[z1,z2,z3,z378,z9,z5,z6]),(0,[z1,z193,z2,z3,z94,z5,z6])],[(0,[z1,z2,z16,z9,z5,z280,z6]),(0,[z1,z82,z2,z9,z53,z5,z6])],[(0,[z379,z1,z2,z3,z9,z5,z6]),(0,[z380,z1,z2,z3,z9,z5,z6]),(0,[z1,z104,z49,z3,z9,z5,z6]),(0,[z1,z2,z23,z3,z4,z5,z6]),(1,[z1,z2,z64,z33,z5,z6])],[(0,[z1,z2,z3,z9,z5,z6,z381]),(0,[z1,z2,z3,z9,z5,z6,z382]),(0,[z1,z383,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z384])],[(0,[z1,z2,z8,z9,z5,z17,z6]),(0,[z1,z2,z3,z385,z9,z5,z6])],[(0,[z98,z1,z2,z9,z5,z69,z6]),(0,[z1,z2,z3,z9,z386,z5,z6]),(0,[z1,z2,z3,z64,z5,z6,z221]),(0,[z1,z193,z2,z3,z9,z45,z5])],[(0,[z387,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z388,z6])],[(0,[z1,z2,z3,z9,z53,z17,z6]),(0,[z1,z2,z3,z9,z5,z389,z6]),(1,[z1,z2,z390,z9,z5,z6]),(0,[z1,z201,z3,z9,z53,z5,z6])],[(0,[z1,z126,z2,z9,z5,z69,z6]),(0,[z1,z2,z42,z3,z9,z5,z6])],[(0,[z52,z1,z2,z8,z9,z5,z6]),(1,[z1,z11,z2,z9,z5,z69])],[(0,[z1,z2,z3,z391,z9,z5,z6]),(0,[z1,z2,z392,z3,z9,z5,z6]),(1,[z1,z2,z393,z9,z5,z6])],[(0,[z394,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z395,z5,z6]),(0,[z396,z1,z2,z3,z9,z5,z6])]],
   [[(0,[z1,z11,z2,z122,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z397,z6])],[(0,[z1,z2,z145,z3,z121,z5,z6]),(0,[z1,z63,z2,z8,z9,z5,z6]),(0,[z1,z2,z9,z33,z45,z5,z6])],[(0,[z146,z1,z2,z9,z5,z69,z6]),(0,[z1,z2,z3,z9,z5,z280,z113]),(0,[z1,z2,z169,z16,z9,z5,z6]),(0,[z298,z1,z2,z9,z33,z5,z6])],[(0,[z1,z2,z16,z9,z99,z5,z6]),(0,[z1,z2,z8,z9,z5,z389,z6]),(0,[z1,z2,z3,z9,z398,z5,z6]),(1,[z1,z2,z9,z5,z26,z6]),(0,[z1,z2,z399,z9,z33,z5,z6]),(0,[z1,z2,z3,z94,z5,z71,z6])],[(0,[z1,z2,z400,z3,z9,z5,z6]),(0,[z1,z2,z3,z401,z9,z5,z6]),(0,[z1,z2,z9,z5,z58,z69,z6])],[(0,[z402,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z403,z6])],[(0,[z233,z1,z2,z8,z9,z5,z6]),(0,[z1,z30,z2,z9,z5,z69,z6]),(0,[z1,z201,z2,z3,z9,z5,z142])],[(0,[z21,z14,z1,z2,z3,z9,z6]),(1,[z1,z16,z8,z9,z5,z6]),(1,[z1,z2,z3,z391,z5,z6]),(0,[z1,z2,z3,z9,z404,z5,z6]),(0,[z405,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z406,z6]),(0,[z1,z2,z16,z9,z5,z6,z78]),(0,[z1,z2,z216,z16,z9,z5,z6]),(0,[z407,z1,z2,z9,z33,z5,z6]),(0,[z1,z408,z2,z9,z5,z69,z6]),(0,[z1,z2,z3,z9,z5,z6,z409])],[(0,[z1,z2,z410,z3,z9,z5,z6]),(0,[z1,z2,z3,z411,z9,z5,z6]),(0,[z1,z82,z2,z196,z9,z5,z6]),(0,[z1,z11,z2,z9,z369,z5,z6])],[(0,[z1,z2,z3,z9,z412,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z6]),(0,[z1,z115,z2,z227,z9,z5,z6]),(0,[z1,z2,z3,z413,z9,z5,z6])],[(0,[z1,z284,z2,z3,z9,z5,z6]),(0,[z1,z2,z393,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z414,z5,z6]),(0,[z1,z2,z3,z9,z5,z415,z6]),(0,[z1,z2,z3,z416,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z417])],[(0,[z1,z2,z3,z418,z9,z5,z6]),(1,[z1,z2,z196,z9,z5,z69]),(0,[z14,z1,z63,z2,z3,z9,z6]),(0,[z228,z14,z1,z2,z9,z5,z6])],[(0,[z305,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z419,z9,z5,z6]),(0,[z1,z2,z3,z9,z420,z5,z6])],[(0,[z1,z2,z16,z9,z136,z5,z6]),(0,[z1,z2,z3,z64,z15,z5,z6]),(0,[z1,z2,z216,z3,z44,z5,z6]),(0,[z1,z2,z421,z3,z9,z5,z6]),(1,[z1,z2,z169,z9,z33,z6])]],
   [[(0,[z0,z1,z2,z8,z9,z5,z6]),(0,[z1,z2,z292,z3,z4,z5,z6]),(0,[z1,z422,z2,z3,z9,z5,z6]),(1,[z1,z2,z9,z5,z6,z208])],[(0,[z1,z2,z9,z33,z5,z6,z75]),(0,[z1,z2,z8,z9,z4,z5,z6]),(0,[z1,z2,z423,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z424,z5,z6]),(0,[z1,z2,z38,z16,z9,z5,z6]),(0,[z1,z2,z16,z9,z44,z5,z6]),(0,[z1,z2,z9,z5,z69,z69,z6])],[(0,[z22,z2,z3,z9,z57,z5,z6]),(0,[z1,z2,z3,z9,z5,z425,z6]),(0,[z1,z2,z8,z9,z5,z105,z6])],[(0,[z426,z1,z2,z3,z9,z5,z6]),(0,[z427,z1,z2,z3,z9,z5,z6]),(0,[z1,z115,z2,z3,z9,z5,z6]),(0,[z228,z1,z11,z2,z9,z5,z6])],[(0,[z428,z1,z2,z3,z9,z5,z6]),(0,[z429,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z105,z46,z6])],[(0,[z1,z430,z2,z3,z9,z5,z6])],[(0,[z1,z431,z2,z3,z9,z5,z6]),(1,[z1,z2,z3,z64,z5,z6]),(0,[z1,z82,z2,z9,z5,z69,z6]),(0,[z1,z2,z423,z15,z9,z5,z6])],[(0,[z1,z2,z3,z9,z432,z5,z6]),(0,[z1,z2,z3,z9,z5,z433,z6]),(0,[z1,z2,z9,z5,z425,z6,z75]),(0,[z1,z2,z16,z8,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z58,z6]),(0,[z1,z30,z3,z9,z5,z105,z6]),(0,[z1,z2,z3,z173,z9,z5,z6]),(0,[z1,z2,z9,z33,z5,z5,z6]),(0,[z1,z2,z3,z15,z9,z94,z6])],[(0,[z1,z2,z3,z9,z434,z5,z6]),(0,[z394,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z152,z6])],[(0,[z1,z2,z3,z435,z9,z5,z6]),(0,[z1,z2,z9,z94,z5,z69,z6])],[(0,[z1,z436,z2,z3,z9,z5,z6])],[(0,[z52,z1,z39,z3,z9,z5,z6]),(0,[z233,z1,z2,z139,z9,z5,z6]),(0,[z437,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z438]),(0,[z1,z2,z3,z9,z5,z439,z6])],[(0,[z440,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z441,z3,z9,z5,z6])],[(1,[z52,z126,z3,z9,z5,z6]),(0,[z98,z1,z11,z2,z9,z5,z6]),(0,[z137,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z64,z5,z376,z6]),(0,[z1,z2,z442,z3,z9,z5,z6]),(0,[z1,z2,z9,z33,z443,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z444])],[(0,[z1,z104,z2,z3,z64,z5,z6]),(0,[z14,z1,z2,z3,z4,z5,z6]),(0,[z1,z445,z2,z3,z9,z5,z6]),(1,[z1,z2,z3,z9,z45,z46])]],
   [[(0,[z0,z2,z39,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z446,z5,z6]),(0,[z233,z1,z2,z24,z9,z5,z6]),(0,[z98,z1,z2,z9,z33,z5,z6]),(0,[z447,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z448,z6]),(0,[z1,z82,z2,z3,z9,z33,z6])],[(0,[z1,z3,z9,z5,z449,z6,z75]),(0,[z1,z2,z8,z64,z9,z5,z6])],[(0,[z140,z1,z2,z3,z5,z71,z6]),(0,[z1,z450,z2,z3,z9,z5,z6]),(0,[z1,z2,z196,z9,z5,z69,z6])],[(0,[z1,z126,z2,z9,z33,z5,z6]),(0,[z1,z2,z3,z9,z5,z451,z6]),(0,[z1,z2,z9,z33,z5,z280,z6]),(0,[z1,z326,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z452]),(0,[z1,z2,z16,z9,z94,z5,z6])],[(0,[z1,z2,z3,z9,z5,z453,z6])],[(0,[z0,z1,z2,z3,z9,z5,z28]),(0,[z1,z2,z3,z9,z454,z5,z6]),(0,[z1,z455,z2,z3,z9,z5,z6]),(0,[z1,z2,z419,z8,z9,z5,z6]),(0,[z1,z2,z3,z456,z9,z5,z6]),(0,[z1,z2,z9,z33,z5,z71,z6])],[(1,[z1,z2,z3,z9,z5,z6]),(0,[z457,z1,z2,z3,z9,z5,z6]),(0,[z21,z1,z2,z3,z64,z5,z6]),(0,[z1,z2,z97,z16,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z343,z6]),(0,[z1,z2,z3,z9,z5,z6,z458])],[(0,[z1,z2,z3,z459,z9,z5,z6]),(0,[z146,z1,z11,z2,z9,z5,z6]),(0,[z460,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z212,z6])],[(0,[z140,z1,z2,z216,z3,z5,z6]),(0,[z1,z2,z2,z3,z64,z5,z6]),(0,[z1,z2,z3,z9,z5,z461,z6]),(1,[z1,z2,z271,z9,z5,z6]),(0,[z1,z2,z19,z9,z462,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z463])],[(0,[z146,z1,z2,z9,z33,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z113]),(1,[z1,z89,z3,z9,z5,z48]),(0,[z103,z1,z82,z2,z9,z5,z6])],[(1,[z1,z2,z134,z9,z5,z6]),(0,[z260,z233,z2,z3,z9,z5,z6]),(0,[z1,z422,z2,z3,z4,z5,z6])],[(0,[z1,z30,z11,z2,z9,z5,z6]),(0,[z464,z1,z2,z3,z9,z5,z6]),(1,[z1,z2,z465,z9,z5,z6])],[(0,[z466,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z467,z5,z6]),(0,[z1,z2,z255,z9,z99,z5,z6]),(0,[z1,z468,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z469]),(0,[z1,z2,z9,z5,z69,z48,z6]),(0,[z1,z470,z2,z3,z9,z5,z6]),(0,[z471,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z472,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z473]),(0,[z1,z474,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z291,z5,z6]),(0,[z1,z30,z2,z9,z33,z5,z6]),(0,[z1,z63,z2,z3,z9,z58,z6]),(1,[z1,z2,z9,z5,z6,z254])],[(0,[z1,z2,z475,z3,z9,z5,z6]),(0,[z232,z1,z2,z3,z9,z5,z6]),(0,[z140,z1,z63,z2,z3,z5,z6]),(0,[z1,z115,z2,z3,z4,z5,z6]),(0,[z1,z3,z9,z53,z5,z105,z6]),(0,[z476,z1,z2,z9,z5,z69,z6]),(0,[z1,z477,z2,z3,z9,z5,z6])],[(0,[z0,z1,z39,z3,z9,z5,z6]),(0,[z52,z1,z126,z3,z9,z5,z6]),(0,[z119,z1,z82,z2,z9,z5,z6]),(0,[z120,z1,z82,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z478])]],
   [[(0,[z1,z2,z3,z9,z479,z5,z6])],[(0,[z1,z2,z127,z16,z9,z5,z6]),(0,[z1,z82,z480,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z181])],[(0,[z1,z246,z2,z3,z9,z5,z6]),(0,[z1,z2,z16,z24,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z155]),(1,[z1,z2,z4,z5,z69,z6]),(0,[z1,z30,z2,z336,z9,z5,z6])],[(0,[z1,z2,z3,z64,z4,z5,z6])],[],[(0,[z1,z54,z2,z16,z9,z5,z6]),(0,[z1,z30,z2,z3,z64,z5,z6])],[(0,[z1,z481,z2,z3,z9,z5,z6]),(1,[z1,z2,z3,z210,z5,z6]),(0,[z1,z2,z9,z33,z5,z6,z78]),(0,[z1,z2,z3,z482,z9,z5,z6])],[(0,[z1,z2,z2,z3,z9,z5,z6]),(0,[z1,z483,z2,z3,z9,z5,z6]),(0,[z1,z2,z484,z3,z9,z5,z6]),(0,[z1,z11,z2,z9,z5,z58,z6])],[(0,[z140,z1,z82,z2,z9,z5,z6]),(0,[z22,z1,z2,z16,z9,z5,z6]),(0,[z1,z2,z3,z485,z9,z5,z6]),(0,[z1,z2,z16,z9,z53,z5,z6])],[(0,[z1,z2,z486,z3,z9,z5,z6]),(0,[z1,z49,z16,z3,z9,z5,z6])],[(0,[z1,z11,z2,z39,z9,z5,z6]),(0,[z1,z126,z2,z3,z166,z5,z6]),(0,[z1,z2,z139,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z487,z6]),(0,[z1,z2,z3,z4,z5,z17,z6]),(0,[z1,z2,z3,z5,z448,z6,z75]),(0,[z1,z2,z16,z43,z9,z5,z6]),(0,[z1,z2,z16,z9,z5,z71,z6])],[(0,[z1,z2,z3,z9,z488,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z489]),(0,[z1,z2,z3,z9,z5,z490,z6])],[(0,[z491,z1,z2,z3,z9,z5,z6])],[(0,[z492,z1,z2,z3,z9,z5,z6]),(0,[z1,z82,z2,z9,z57,z5,z6]),(0,[z1,z2,z493,z3,z9,z5,z6])],[(0,[z494,z1,z2,z3,z9,z5,z6]),(0,[z146,z14,z1,z2,z3,z9,z5]),(0,[z1,z82,z2,z9,z33,z5,z6]),(0,[z1,z82,z2,z9,z5,z60,z6]),(0,[z1,z2,z9,z479,z33,z5,z6]),(0,[z1,z2,z196,z3,z9,z5,z155]),(0,[z1,z193,z2,z9,z5,z69,z6])],[(1,[z0,z39,z3,z9,z5,z6]),(0,[z52,z1,z2,z9,z5,z69,z6]),(0,[z1,z495,z2,z3,z9,z5,z6]),(0,[z1,z193,z2,z8,z9,z5,z6]),(0,[z496,z1,z2,z3,z9,z5,z6]),(0,[z1,z480,z2,z3,z9,z5,z6]),(0,[z1,z2,z9,z45,z5,z69,z6])]],
   [[(0,[z1,z2,z3,z9,z5,z497,z6]),(0,[z1,z2,z498,z3,z9,z5,z6])],[(0,[z1,z2,z3,z190,z9,z5,z6]),(0,[z74,z1,z2,z3,z9,z5,z17]),(0,[z1,z2,z3,z9,z499,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z149])],[(0,[z1,z2,z3,z9,z5,z500,z6]),(0,[z1,z501,z2,z9,z33,z5,z6]),(0,[z1,z2,z3,z9,z462,z5,z6])],[(0,[z1,z49,z2,z3,z485,z5,z6]),(0,[z1,z2,z3,z64,z5,z152,z6]),(0,[z1,z63,z2,z9,z5,z69,z6])],[(0,[z1,z2,z3,z502,z9,z5,z6])],[(0,[z1,z2,z3,z503,z9,z5,z6]),(0,[z1,z11,z2,z3,z9,z5,z6])],[(0,[z1,z82,z2,z3,z64,z5,z6]),(0,[z1,z89,z2,z3,z167,z5,z6]),(0,[z1,z504,z11,z2,z9,z5,z6])],[(0,[z1,z2,z3,z9,z505,z5,z6]),(0,[z1,z2,z3,z9,z506,z5,z6])],[(0,[z233,z1,z2,z9,z5,z69,z6]),(0,[z1,z11,z2,z9,z5,z6,z113]),(0,[z1,z2,z507,z3,z9,z5,z6])],[(0,[z260,z1,z2,z9,z5,z69,z6]),(0,[z2,z3,z9,z57,z5,z17,z6]),(0,[z1,z2,z3,z9,z17,z105,z6]),(0,[z1,z2,z3,z9,z5,z508,z17]),(0,[z1,z201,z2,z3,z509,z5,z6]),(0,[z1,z2,z196,z9,z33,z5,z6])],[(0,[z260,z1,z2,z8,z9,z5,z6]),(0,[z1,z2,z3,z510,z9,z5,z6]),(0,[z119,z1,z2,z3,z9,z45,z5])],[(0,[z1,z11,z2,z15,z9,z5,z6])],[(0,[z1,z2,z3,z9,z296,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z511]),(0,[z1,z82,z2,z3,z9,z152,z6]),(0,[z1,z2,z9,z5,z69,z6,z118])],[(0,[z1,z2,z3,z9,z5,z6,z512]),(0,[z119,z1,z2,z8,z9,z5,z6]),(0,[z513,z1,z11,z2,z9,z5,z6])],[(0,[z140,z1,z2,z3,z94,z5,z6]),(0,[z1,z2,z3,z514,z9,z5,z6]),(0,[z1,z2,z3,z515,z9,z5,z6]),(0,[z1,z2,z3,z9,z45,z5,z6])],[(0,[z1,z89,z2,z3,z4,z5,z6]),(0,[z516,z1,z2,z9,z5,z69,z6])]],
   [[(0,[z1,z2,z3,z517,z9,z5,z6]),(0,[z1,z306,z2,z3,z9,z5,z6])],[(0,[z518,z1,z2,z3,z9,z5,z6]),(1,[z1,z2,z3,z9,z6,z512]),(1,[z1,z2,z276,z9,z5,z6]),(0,[z1,z2,z9,z33,z94,z5,z6]),(0,[z1,z11,z2,z9,z5,z6,z155])],[(0,[z0,z1,z2,z9,z5,z69,z6]),(0,[z1,z11,z2,z121,z9,z5,z6]),(0,[z1,z25,z82,z2,z9,z5,z6]),(0,[z1,z2,z3,z15,z9,z46,z6])],[(0,[z1,z2,z3,z9,z5,z519,z6]),(0,[z1,z82,z2,z122,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z520,z6])],[(0,[z22,z1,z2,z3,z9,z46,z6]),(0,[z14,z1,z2,z3,z9,z5,z48])],[(0,[z521,z1,z2,z3,z9,z5,z6]),(0,[z1,z160,z3,z9,z5,z17,z6]),(0,[z1,z2,z3,z4,z5,z105,z6]),(0,[z1,z2,z3,z9,z522,z5,z6]),(0,[z1,z11,z2,z216,z9,z5,z6]),(0,[z1,z2,z9,z5,z69,z46,z6])],[(0,[z140,z1,z2,z8,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z263])],[(0,[z523,z1,z2,z3,z9,z5,z6])],[(0,[z146,z2,z3,z9,z5,z6,z75])],[(0,[z1,z2,z3,z9,z5,z524,z6]),(0,[z1,z11,z2,z9,z5,z17,z6]),(0,[z1,z201,z2,z16,z9,z5,z6]),(1,[z1,z2,z4,z33,z5,z6]),(0,[z1,z11,z201,z2,z9,z5,z6]),(0,[z1,z11,z2,z19,z9,z5,z6]),(0,[z1,z2,z525,z3,z9,z5,z6])],[(0,[z1,z2,z16,z9,z5,z69,z6]),(0,[z1,z82,z2,z9,z5,z46,z6]),(0,[z1,z2,z3,z9,z5,z6,z526]),(0,[z1,z527,z2,z3,z9,z5,z6]),(1,[z1,z2,z3,z5,z6,z356])],[(0,[z204,z1,z2,z16,z9,z5,z6])],[(0,[z298,z1,z2,z3,z9,z5,z6])],[(0,[z1,z528,z2,z3,z9,z5,z6]),(0,[z1,z2,z23,z3,z24,z5,z6])],[(0,[z1,z2,z3,z529,z9,z5,z6]),(0,[z1,z530,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z75]),(1,[z298,z1,z2,z9,z5,z6])],[(0,[z1,z2,z197,z3,z9,z5,z6]),(0,[z1,z11,z2,z3,z4,z5,z6]),(1,[z1,z2,z227,z9,z5,z6])]],
   [[(0,[z260,z1,z2,z139,z9,z5,z6]),(0,[z1,z82,z2,z9,z531,z5,z6]),(0,[z1,z11,z2,z9,z5,z6,z149])],[(0,[z260,z2,z139,z3,z9,z5,z6]),(0,[z1,z532,z2,z3,z9,z5,z6]),(1,[z1,z63,z2,z3,z58,z6])],[(0,[z1,z533,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z129,z5,z6]),(0,[z1,z11,z2,z169,z9,z5,z6]),(0,[z1,z193,z11,z2,z9,z5,z6]),(0,[z534,z1,z2,z9,z5,z69,z6])],[(0,[z52,z1,z11,z2,z9,z5,z6]),(0,[z260,z1,z2,z24,z9,z5,z6]),(0,[z1,z2,z8,z9,z5,z152,z6])],[(0,[z1,z2,z3,z9,z5,z5,z6]),(0,[z1,z2,z535,z3,z9,z5,z6]),(0,[z1,z2,z169,z8,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z536]),(0,[z1,z2,z216,z9,z44,z5,z6]),(0,[z1,z193,z2,z9,z33,z5,z6])],[(0,[z52,z1,z2,z9,z33,z5,z6]),(0,[z1,z2,z537,z3,z9,z5,z6]),(1,[z1,z30,z3,z9,z105,z6]),(0,[z1,z2,z9,z33,z53,z5,z6])],[(0,[z538,z1,z2,z3,z9,z5,z6]),(0,[z1,z82,z114,z2,z9,z5,z6])],[(1,[z1,z2,z3,z9,z129,z6]),(0,[z1,z30,z2,z3,z391,z5,z6]),(0,[z1,z63,z11,z2,z9,z5,z6]),(0,[z1,z310,z2,z3,z9,z5,z58])],[(0,[z539,z1,z2,z3,z9,z5,z6]),(1,[z1,z2,z9,z245,z5,z6])],[(0,[z1,z540,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z541,z6]),(0,[z1,z542,z2,z3,z9,z5,z6]),(0,[z1,z63,z2,z9,z33,z5,z6])],[(0,[z543,z1,z2,z3,z9,z5,z6]),(0,[z98,z1,z2,z3,z64,z5,z6]),(0,[z119,z1,z2,z203,z9,z5,z6]),(0,[z1,z2,z216,z8,z9,z5,z6]),(0,[z120,z1,z54,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z443,z5,z6])],[(0,[z1,z317,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z544,z5,z6])],[(0,[z1,z2,z39,z16,z9,z5,z6]),(0,[z1,z2,z3,z545,z9,z5,z6]),(0,[z233,z1,z11,z2,z9,z5,z6]),(0,[z1,z2,z3,z546,z9,z5,z6])],[(0,[z1,z126,z2,z3,z64,z5,z6]),(0,[z260,z1,z11,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z547,z5,z6])],[(0,[z233,z1,z2,z9,z33,z5,z6]),(0,[z98,z2,z3,z9,z99,z5,z6]),(0,[z1,z49,z2,z16,z9,z5,z6]),(0,[z1,z548,z2,z3,z9,z5,z6])]],
   [[(0,[z260,z1,z2,z9,z33,z5,z6]),(0,[z1,z2,z3,z9,z5,z280,z6]),(0,[z1,z102,z2,z3,z9,z5,z6]),(0,[z1,z2,z549,z3,z9,z5,z6])],[(0,[z1,z550,z2,z3,z9,z5,z6]),(0,[z1,z2,z16,z139,z9,z5,z6]),(1,[z1,z2,z255,z9,z5,z6]),(0,[z1,z104,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z551,z6]),(0,[z1,z552,z2,z3,z9,z5,z6])],[(0,[z1,z2,z216,z23,z9,z5,z6])],[(0,[z1,z2,z23,z16,z9,z5,z6]),(0,[z553,z1,z2,z3,z9,z5,z6]),(0,[z238,z1,z82,z2,z9,z5,z6]),(0,[z1,z2,z3,z19,z5,z71,z6])],[(0,[z146,z1,z2,z3,z64,z5,z6]),(0,[z1,z2,z16,z9,z5,z48,z6]),(0,[z1,z11,z2,z9,z5,z105,z6])],[(0,[z1,z2,z554,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z509,z5,z6])],[(0,[z0,z1,z11,z2,z9,z5,z6]),(0,[z233,z1,z2,z3,z64,z5,z6]),(0,[z1,z548,z2,z3,z5,z6,z149])],[(0,[z21,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z64,z45,z5,z6]),(0,[z1,z11,z2,z3,z9,z5,z69])],[(0,[z0,z1,z2,z9,z33,z5,z6])],[(0,[z98,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z203,z3,z9,z5,z6]),(0,[z555,z1,z2,z3,z9,z5,z6])],[(0,[z98,z1,z193,z2,z3,z5,z6]),(0,[z1,z2,z3,z9,z556,z5,z6]),(0,[z119,z1,z2,z231,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z557]),(0,[z1,z2,z3,z9,z5,z91,z58])],[(0,[z1,z2,z3,z9,z5,z558,z6])],[(0,[z1,z126,z2,z3,z9,z5,z6]),(0,[z1,z559,z2,z3,z9,z5,z6]),(0,[z22,z1,z82,z2,z9,z5,z6]),(0,[z1,z560,z2,z3,z9,z5,z6]),(0,[z1,z2,z9,z5,z69,z6,z208])],[(0,[z1,z2,z3,z9,z99,z5,z6]),(0,[z1,z2,z3,z561,z9,z5,z6]),(1,[z1,z2,z423,z9,z5,z6])],[(0,[z562,z1,z2,z3,z9,z5,z6]),(0,[z1,z89,z2,z3,z9,z544,z6])]],
   [[(0,[z1,z2,z3,z9,z5,z6,z563])],[(0,[z1,z2,z3,z9,z5,z564,z6]),(0,[z1,z2,z16,z9,z33,z5,z6]),(0,[z1,z565,z2,z3,z9,z5,z6]),(0,[z1,z566,z2,z3,z9,z5,z6])],[(0,[z1,z11,z2,z64,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z567])],[(0,[z146,z1,z2,z3,z9,z5,z6]),(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z78]),(0,[z1,z568,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z8,z64,z5,z6]),(0,[z1,z89,z2,z3,z9,z5,z48]),(0,[z1,z569,z11,z2,z9,z5,z6])],[(0,[z0,z1,z126,z3,z9,z5,z6]),(0,[z1,z570,z2,z3,z9,z5,z6]),(1,[z1,z49,z16,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z311,z149])],[(0,[z1,z571,z2,z3,z9,z5,z6]),(0,[z140,z1,z2,z3,z122,z5,z6]),(0,[z1,z2,z3,z64,z19,z5,z6])],[(1,[z1,z130,z2,z9,z5,z6]),(0,[z1,z2,z3,z546,z4,z5,z6]),(0,[z1,z30,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z572,z6])],[(0,[z1,z2,z3,z64,z5,z6,z75]),(1,[z1,z2,z9,z5,z389,z6]),(0,[z1,z65,z2,z16,z9,z5,z6]),(0,[z1,z2,z9,z33,z5,z69,z6]),(0,[z1,z573,z2,z3,z9,z5,z6])],[(0,[z1,z1,z2,z3,z9,z5,z6]),(0,[z52,z1,z115,z3,z9,z5,z6]),(0,[z103,z1,z2,z9,z5,z69,z6]),(0,[z1,z408,z2,z3,z9,z5,z6])],[(0,[z103,z1,z2,z8,z9,z5,z6]),(0,[z1,z2,z3,z9,z136,z5,z6]),(1,[z1,z82,z2,z9,z33,z6]),(0,[z1,z82,z2,z9,z5,z58,z6]),(0,[z1,z2,z465,z3,z9,z5,z6])],[(0,[z574,z1,z2,z3,z9,z5,z6]),(0,[z575,z1,z2,z3,z9,z5,z6]),(0,[z1,z104,z2,z3,z4,z5,z6])],[(0,[z576,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z192,z6])],[(0,[z1,z82,z2,z39,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z577]),(0,[z1,z578,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z44,z5,z6])],[(0,[z2,z3,z9,z5,z280,z6,z75]),(0,[z579,z1,z11,z2,z9,z5,z6])],[(0,[z2,z139,z3,z121,z9,z5,z6]),(1,[z1,z3,z9,z5,z449,z6]),(0,[z119,z1,z2,z9,z5,z69,z6]),(0,[z120,z1,z2,z154,z9,z5,z6]),(0,[z120,z1,z2,z9,z5,z69,z6])]],
   [[(0,[z1,z2,z580,z3,z9,z5,z6]),(0,[z120,z1,z2,z8,z9,z5,z6]),(0,[z1,z581,z11,z2,z9,z5,z6]),(0,[z1,z2,z3,z582,z9,z5,z6]),(1,[z1,z2,z9,z5,z6,z311])],[(1,[z1,z2,z475,z3,z5,z6]),(0,[z1,z2,z3,z15,z94,z5,z6]),(0,[z583,z1,z2,z3,z9,z5,z6])],[(0,[z21,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z9,z505,z5,z6]),(0,[z1,z2,z3,z584,z9,z5,z6])],[(0,[z1,z2,z3,z8,z9,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z196,z3,z64,z5,z6])],[(0,[z1,z178,z2,z3,z9,z5,z6]),(0,[z1,z2,z286,z9,z99,z5,z6]),(1,[z1,z2,z3,z9,z5,z508]),(0,[z1,z130,z2,z8,z9,z5,z6]),(0,[z1,z2,z3,z9,z585,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z374])],[(0,[z1,z2,z132,z8,z9,z5,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z306,z2,z9,z5,z6,z113]),(0,[z1,z2,z586,z3,z9,z5,z6])],[(0,[z1,z587,z2,z3,z9,z5,z6])],[(0,[z140,z1,z2,z9,z5,z69,z6]),(0,[z21,z1,z2,z3,z9,z57,z6]),(0,[z1,z82,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z241,z9,z5,z6]),(0,[z1,z2,z3,z9,z213,z5,z6])],[(1,[z1,z340,z2,z3,z5,z6]),(0,[z1,z2,z8,z9,z45,z5,z6]),(0,[z1,z2,z3,z5,z6,z356,z149])],[(0,[z1,z2,z3,z9,z5,z588,z6]),(1,[z1,z2,z3,z5,z448,z6]),(0,[z1,z2,z3,z64,z5,z280,z6]),(0,[z1,z2,z3,z9,z5,z589,z6])],[(0,[z22,z1,z2,z8,z9,z5,z6]),(0,[z1,z2,z16,z9,z5,z363,z6])],[(0,[z1,z590,z2,z3,z9,z5,z6]),(0,[z14,z1,z2,z16,z9,z5,z6]),(0,[z1,z501,z2,z3,z9,z5,z6]),(0,[z1,z591,z2,z3,z9,z5,z6])],[(0,[z1,z2,z16,z9,z5,z46,z6]),(0,[z1,z2,z3,z592,z9,z5,z6]),(0,[z1,z82,z2,z465,z9,z5,z6])],[(0,[z0,z1,z2,z170,z9,z5,z6]),(0,[z1,z593,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z24,z64,z5,z6]),(0,[z1,z82,z2,z15,z9,z5,z6]),(0,[z1,z2,z3,z9,z94,z5,z6])],[(0,[z1,z2,z594,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z595,z6]),(0,[z1,z2,z9,z5,z69,z6,z155])]],
   [[(1,[z1,z2,z9,z5,z425,z6]),(0,[z1,z34,z2,z3,z9,z5,z6]),(1,[z1,z193,z2,z3,z5,z78])],[(0,[z1,z2,z3,z9,z57,z105,z6]),(0,[z146,z1,z2,z3,z9,z5,z280]),(0,[z1,z246,z2,z3,z5,z6,z75]),(0,[z1,z2,z3,z9,z5,z6,z596])],[(0,[z597,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z9,z33,z5,z48,z6])],[(0,[z1,z2,z3,z303,z9,z5,z6]),(0,[z1,z325,z82,z2,z9,z5,z6]),(0,[z598,z1,z2,z3,z9,z5,z6]),(0,[z1,z63,z2,z3,z5,z58,z6])],[(0,[z1,z82,z2,z9,z5,z6,z155]),(0,[z1,z2,z599,z3,z9,z5,z6]),(0,[z1,z2,z3,z19,z9,z45,z5])],[(0,[z1,z82,z2,z121,z9,z5,z6]),(0,[z407,z1,z2,z3,z9,z5,z6])],[(0,[z22,z1,z2,z3,z9,z17,z6]),(1,[z1,z455,z2,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z152,z6]),(0,[z1,z115,z2,z3,z9,z5,z48])],[(0,[z1,z30,z2,z3,z9,z53,z6]),(0,[z1,z89,z2,z3,z9,z600,z6]),(0,[z1,z2,z169,z9,z5,z69,z6]),(0,[z1,z601,z2,z3,z9,z5,z6]),(1,[z1,z602,z2,z3,z9,z6])],[(0,[z1,z2,z603,z3,z9,z5,z6]),(0,[z1,z2,z3,z64,z99,z5,z6]),(0,[z1,z2,z3,z9,z5,z604,z6]),(0,[z1,z2,z9,z5,z17,z69,z6]),(0,[z1,z82,z2,z216,z9,z5,z6])],[(0,[z513,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z605,z3,z9,z5,z6]),(0,[z1,z2,z8,z9,z5,z6,z75]),(0,[z1,z606,z2,z3,z9,z5,z6]),(0,[z607,z1,z2,z3,z64,z5,z6])],[(0,[z1,z89,z3,z9,z5,z48,z6])],[(0,[z1,z115,z2,z16,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z608]),(0,[z1,z2,z9,z33,z5,z609,z6])],[(0,[z1,z82,z201,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z610,z5,z6]),(0,[z1,z82,z2,z19,z9,z5,z6])],[(0,[z1,z2,z3,z64,z5,z6,z78]),(0,[z1,z2,z3,z24,z9,z5,z6]),(0,[z1,z2,z216,z9,z5,z69,z6]),(0,[z1,z2,z3,z5,z71,z6,z78]),(0,[z14,z1,z2,z3,z9,z5,z46])],[(1,[z1,z2,z16,z64,z5,z6]),(0,[z103,z1,z11,z2,z9,z5,z6]),(0,[z1,z2,z9,z5,z69,z6,z149])],[(0,[z1,z2,z9,z33,z33,z5,z6]),(0,[z476,z1,z2,z3,z9,z5,z6])]],
   [[(0,[z1,z193,z2,z3,z64,z5,z6]),(0,[z1,z2,z169,z3,z9,z33,z6]),(0,[z103,z1,z2,z9,z33,z5,z6])],[(0,[z611,z1,z2,z3,z9,z5,z6]),(0,[z52,z1,z2,z3,z64,z5,z6]),(0,[z1,z2,z3,z612,z9,z5,z6]),(0,[z1,z2,z9,z57,z5,z69,z6]),(0,[z1,z2,z3,z4,z5,z453,z6])],[(0,[z1,z613,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z205,z9,z5,z6]),(0,[z1,z2,z3,z9,z614,z5,z6])],[(1,[z1,z2,z359,z9,z5,z6]),(0,[z1,z2,z3,z9,z53,z5,z6]),(1,[z1,z2,z3,z9,z544,z6]),(0,[z1,z82,z2,z9,z5,z6,z149]),(0,[z228,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z399,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z6,z615]),(0,[z119,z1,z11,z2,z9,z5,z6]),(0,[z120,z1,z11,z2,z9,z5,z6]),(1,[z1,z2,z9,z5,z212,z6])],[(1,[z1,z2,z3,z9,z265,z6]),(0,[z1,z2,z3,z9,z616,z5,z6]),(0,[z1,z11,z2,z9,z4,z5,z6]),(0,[z1,z63,z2,z3,z64,z5,z6]),(0,[z1,z2,z3,z9,z5,z71,z6])],[(0,[z119,z1,z2,z9,z33,z5,z6]),(0,[z120,z1,z2,z9,z33,z5,z6]),(0,[z1,z201,z2,z3,z9,z5,z67]),(1,[z1,z82,z2,z9,z152,z6]),(0,[z1,z2,z617,z3,z9,z5,z6])],[(0,[z1,z2,z3,z64,z44,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z618])],[(0,[z1,z2,z3,z9,z214,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z619]),(0,[z607,z1,z2,z3,z9,z5,z6]),(0,[z1,z11,z2,z416,z9,z5,z6])],[(1,[z98,z2,z3,z99,z5,z6]),(0,[z1,z2,z3,z620,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z6,z621]),(0,[z622,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z623,z6]),(0,[z1,z2,z3,z9,z5,z624,z6])],[(0,[z260,z1,z2,z3,z64,z5,z6]),(0,[z1,z2,z8,z9,z5,z280,z6]),(0,[z1,z201,z2,z9,z5,z69,z6]),(0,[z1,z2,z19,z9,z5,z69,z6])],[(0,[z1,z201,z2,z8,z9,z5,z6])],[(0,[z98,z1,z2,z23,z3,z5,z6]),(0,[z140,z1,z11,z2,z9,z5,z6]),(0,[z1,z2,z8,z9,z5,z71,z6]),(1,[z1,z2,z3,z167,z5,z6]),(0,[z1,z2,z23,z3,z44,z5,z6]),(0,[z1,z2,z3,z9,z5,z625,z6]),(0,[z1,z2,z3,z9,z224,z5,z6])],[(0,[z1,z2,z121,z9,z44,z5,z6]),(0,[z1,z2,z456,z8,z9,z5,z6])],[(0,[z140,z1,z2,z9,z33,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z626]),(0,[z1,z2,z3,z9,z5,z6,z627])]],
   [[(0,[z52,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z628,z9,z5,z6]),(0,[z1,z2,z3,z231,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z629,z6]),(1,[z1,z2,z143,z9,z5,z6])],[(1,[z1,z2,z3,z209,z5,z6]),(0,[z1,z2,z630,z3,z9,z5,z6]),(0,[z1,z631,z2,z3,z9,z5,z6]),(1,[z1,z2,z9,z5,z144,z6])],[(0,[z1,z2,z3,z9,z5,z6,z632]),(0,[z1,z317,z2,z9,z5,z17,z6]),(0,[z1,z2,z16,z9,z57,z5,z6]),(0,[z1,z633,z2,z3,z64,z5,z6])],[(0,[z0,z1,z2,z3,z64,z5,z6]),(0,[z1,z2,z121,z8,z9,z5,z6])],[(0,[z1,z11,z2,z9,z5,z152,z6]),(0,[z1,z2,z3,z15,z9,z58,z6]),(0,[z1,z634,z2,z3,z9,z5,z6])],[(1,[z1,z2,z3,z296,z5,z6])],[(0,[z1,z82,z2,z9,z5,z105,z6]),(0,[z1,z2,z24,z9,z44,z5,z6])],[(0,[z1,z2,z3,z4,z488,z5,z6]),(0,[z1,z2,z3,z64,z94,z5,z6])],[(0,[z233,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z635,z6]),(0,[z1,z2,z8,z9,z99,z5,z6]),(1,[z1,z2,z3,z414,z5,z6])],[(0,[z1,z636,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z48,z280]),(0,[z1,z2,z3,z247,z9,z5,z6])],[(0,[z1,z2,z268,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z637,z6]),(0,[z1,z2,z3,z9,z5,z638,z6]),(0,[z1,z2,z9,z33,z5,z46,z6])],[(0,[z1,z2,z3,z9,z639,z5,z6]),(0,[z1,z640,z2,z3,z9,z5,z6]),(0,[z1,z89,z2,z16,z9,z5,z6]),(0,[z1,z2,z16,z3,z64,z5,z6])],[(0,[z1,z104,z3,z8,z9,z5,z6]),(0,[z1,z2,z9,z5,z389,z48,z6])],[(0,[z1,z2,z8,z9,z5,z6,z78]),(0,[z1,z2,z169,z9,z33,z5,z6])],[(0,[z1,z54,z2,z247,z9,z5,z6])]],
   [[(0,[z1,z2,z39,z8,z9,z5,z6]),(0,[z516,z1,z2,z3,z9,z5,z6]),(0,[z14,z1,z2,z3,z9,z45,z6])],[(0,[z1,z2,z139,z9,z44,z5,z6]),(0,[z1,z104,z2,z3,z414,z5,z6]),(0,[z1,z641,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z148,z9,z5,z6]),(0,[z1,z49,z2,z8,z9,z5,z6])],[(0,[z1,z2,z3,z620,z4,z5,z6]),(0,[z1,z383,z82,z2,z9,z5,z6])],[(1,[z1,z2,z3,z485,z5,z6]),(0,[z1,z2,z3,z4,z505,z5,z6]),(0,[z1,z2,z216,z9,z33,z5,z6])],[(1,[z140,z2,z3,z122,z5,z6]),(0,[z1,z2,z122,z9,z5,z69,z6]),(0,[z1,z642,z2,z3,z9,z5,z6]),(1,[z1,z2,z31,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z69,z6])],[(0,[z233,z1,z2,z121,z9,z5,z6]),(0,[z1,z2,z3,z643,z9,z5,z6]),(0,[z1,z3,z9,z18,z5,z17,z6]),(0,[z1,z2,z630,z19,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z644])],[(0,[z0,z1,z2,z134,z9,z5,z6]),(0,[z98,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z290,z3,z9,z5,z6]),(0,[z146,z1,z2,z3,z9,z5,z75]),(0,[z1,z2,z3,z9,z645,z5,z6]),(0,[z1,z2,z16,z117,z9,z5,z6]),(0,[z1,z115,z2,z3,z614,z5,z6])],[(0,[z1,z2,z8,z9,z44,z5,z6]),(0,[z1,z2,z3,z9,z86,z5,z6]),(0,[z1,z2,z3,z9,z5,z273,z6])],[(0,[z233,z1,z2,z216,z9,z5,z6]),(0,[z1,z2,z16,z122,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z161,z6]),(0,[z1,z2,z9,z5,z69,z6,z113]),(0,[z1,z2,z3,z94,z5,z58,z6])],[(0,[z1,z126,z2,z3,z4,z5,z6]),(0,[z646,z1,z2,z3,z9,z5,z6]),(0,[z1,z54,z2,z9,z5,z69,z6]),(1,[z120,z1,z3,z64,z5,z6])],[(0,[z1,z647,z2,z3,z9,z5,z6]),(0,[z1,z54,z2,z8,z9,z5,z6]),(0,[z1,z2,z3,z4,z45,z5,z6]),(1,[z1,z2,z3,z9,z600,z6])],[(0,[z1,z11,z2,z16,z9,z5,z6]),(0,[z1,z2,z9,z5,z273,z105,z6]),(0,[z1,z2,z169,z3,z9,z152,z6])],[(0,[z1,z2,z3,z9,z5,z648,z6]),(0,[z22,z1,z2,z9,z5,z69,z6]),(1,[z119,z2,z3,z9,z5,z280]),(0,[z1,z2,z3,z64,z53,z5,z6]),(0,[z1,z2,z9,z5,z558,z69,z6])],[(0,[z1,z2,z8,z8,z9,z5,z6]),(0,[z1,z2,z3,z50,z9,z5,z6]),(0,[z1,z82,z2,z9,z5,z6,z113])],[(0,[z0,z1,z115,z3,z9,z5,z6]),(0,[z1,z2,z3,z649,z9,z5,z6]),(0,[z1,z2,z3,z64,z5,z71,z6])]],
   [[(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z45,z5,z48]),(0,[z1,z569,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z6,z650]),(0,[z14,z1,z82,z2,z9,z5,z6]),(0,[z1,z2,z9,z5,z69,z264,z6]),(0,[z1,z2,z3,z9,z5,z651,z6]),(0,[z1,z2,z3,z9,z5,z652,z6])],[(0,[z1,z201,z2,z3,z9,z105,z6]),(0,[z1,z201,z2,z9,z33,z5,z6]),(0,[z1,z2,z19,z9,z33,z5,z6])],[(0,[z1,z2,z3,z9,z5,z449,z6]),(0,[z1,z2,z9,z44,z33,z5,z6]),(0,[z653,z1,z2,z3,z9,z5,z6])],[(0,[z1,z654,z2,z3,z9,z5,z6]),(1,[z146,z2,z3,z9,z5,z75]),(0,[z1,z30,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z9,z5,z655,z6]),(0,[z1,z504,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z656]),(0,[z1,z2,z3,z9,z5,z657,z6])],[(1,[z1,z201,z3,z9,z53,z6]),(0,[z1,z2,z9,z33,z5,z26,z6]),(0,[z1,z2,z196,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z75,z113])],[(0,[z1,z2,z3,z9,z5,z6,z658]),(0,[z659,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z660,z6]),(0,[z1,z2,z8,z9,z94,z5,z6])],[(0,[z22,z1,z2,z290,z9,z5,z6]),(0,[z1,z455,z2,z9,z5,z6,z75])],[(0,[z1,z2,z3,z9,z661,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z75]),(0,[z1,z2,z3,z64,z5,z629,z6]),(0,[z1,z2,z3,z9,z5,z6,z662])],[(0,[z1,z115,z2,z68,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z663,z6])],[(0,[z37,z1,z2,z3,z9,z6,z75]),(0,[z1,z2,z3,z9,z5,z6,z664]),(0,[z1,z2,z64,z9,z5,z69,z6]),(0,[z1,z2,z3,z9,z665,z5,z6])],[(0,[z1,z82,z2,z9,z5,z17,z6]),(0,[z1,z2,z3,z9,z5,z48,z6]),(0,[z1,z666,z2,z3,z9,z5,z6])]],
   [[(0,[z1,z2,z3,z9,z5,z6,z667]),(0,[z1,z2,z3,z8,z4,z5,z6]),(1,[z1,z2,z3,z509,z5,z6]),(1,[z1,z2,z3,z9,z5,z142]),(0,[z1,z115,z82,z2,z9,z5,z6])],[(0,[z1,z2,z9,z33,z57,z5,z6]),(0,[z1,z2,z3,z9,z5,z84,z6])],[(1,[z1,z2,z3,z9,z5,z125]),(0,[z120,z1,z3,z64,z9,z5,z6])],[(0,[z1,z2,z3,z668,z9,z5,z6]),(1,[z1,z82,z2,z64,z5,z6]),(0,[z1,z2,z3,z9,z669,z5,z6]),(0,[z1,z310,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z265,z6]),(0,[z1,z2,z219,z3,z9,z5,z6])],[(0,[z37,z1,z2,z3,z9,z5,z6]),(0,[z670,z1,z2,z3,z9,z5,z6]),(0,[z300,z1,z2,z8,z9,z5,z6]),(0,[z1,z82,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z9,z671,z5,z6]),(0,[z1,z2,z16,z9,z5,z6,z149]),(0,[z1,z89,z2,z592,z9,z5,z6]),(1,[z1,z2,z9,z5,z343,z6]),(0,[z1,z11,z672,z2,z9,z5,z6]),(0,[z1,z2,z9,z5,z389,z69,z6])],[(0,[z52,z126,z2,z3,z9,z5,z6]),(0,[z119,z2,z3,z9,z5,z280,z6])],[(0,[z1,z2,z8,z24,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z609,z6]),(0,[z1,z602,z2,z3,z9,z5,z6])],[(0,[z1,z2,z276,z3,z9,z5,z6]),(0,[z1,z2,z673,z3,z9,z5,z6]),(0,[z1,z82,z2,z169,z9,z5,z6]),(0,[z1,z11,z2,z9,z5,z6,z6])],[],[(0,[z103,z1,z2,z3,z64,z5,z6]),(0,[z1,z2,z362,z3,z9,z5,z6])],[(0,[z1,z2,z122,z9,z33,z5,z6]),(0,[z1,z2,z674,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z302,z5,z6]),(0,[z1,z2,z3,z9,z33,z5,z6]),(0,[z675,z1,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z4,z5,z280,z6]),(0,[z1,z2,z9,z33,z5,z6,z223])],[(0,[z1,z2,z8,z9,z53,z5,z6]),(0,[z1,z2,z3,z9,z5,z676,z6]),(0,[z1,z2,z9,z86,z53,z5,z6]),(0,[z1,z2,z3,z677,z9,z5,z6])],[(0,[z14,z1,z2,z8,z9,z5,z6]),(0,[z1,z2,z3,z64,z5,z69,z6]),(0,[z1,z2,z9,z44,z5,z69,z6])]],
   [[(0,[z126,z2,z39,z3,z9,z5,z6]),(0,[z1,z2,z3,z64,z122,z5,z6]),(1,[z1,z2,z16,z9,z5,z6]),(0,[z1,z2,z196,z3,z4,z5,z6]),(0,[z1,z2,z3,z9,z678,z5,z6]),(0,[z1,z2,z679,z3,z9,z5,z6]),(0,[z1,z680,z2,z3,z9,z5,z6])],[(0,[z119,z1,z2,z3,z64,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z681]),(0,[z1,z54,z2,z9,z33,z5,z6]),(0,[z120,z1,z2,z3,z64,z5,z6]),(0,[z1,z2,z3,z336,z9,z5,z6]),(1,[z1,z2,z599,z9,z5,z6])],[(0,[z22,z1,z11,z2,z9,z5,z6]),(0,[z1,z193,z2,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z90,z5,z6]),(1,[z1,z548,z2,z3,z5,z6]),(0,[z1,z2,z393,z9,z45,z5,z6])],[(0,[z22,z1,z2,z9,z33,z5,z6]),(0,[z1,z2,z3,z9,z5,z111,z6]),(0,[z1,z65,z2,z9,z5,z48,z6])],[],[(0,[z1,z2,z121,z9,z5,z69,z6]),(0,[z1,z2,z3,z9,z682,z5,z6])],[(0,[z1,z63,z2,z3,z9,z5,z6])],[(0,[z1,z2,z188,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z508,z6]),(0,[z1,z104,z2,z16,z9,z5,z6]),(0,[z1,z82,z2,z9,z4,z5,z6]),(0,[z1,z672,z2,z3,z9,z5,z6])],[],[(0,[z140,z1,z2,z3,z64,z5,z6]),(0,[z1,z2,z3,z9,z183,z5,z6]),(0,[z1,z11,z2,z9,z5,z6,z75]),(0,[z1,z2,z3,z24,z4,z5,z6]),(1,[z1,z2,z630,z9,z5,z6])],[(0,[z1,z2,z3,z4,z99,z5,z6])],[(0,[z1,z2,z3,z9,z5,z6,z683]),(0,[z1,z2,z3,z9,z5,z684,z6])],[(0,[z260,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z145,z3,z9,z5,z6])],[(0,[z226,z1,z2,z9,z5,z69,z6])],[(0,[z21,z1,z2,z16,z9,z5,z6]),(0,[z1,z2,z24,z9,z5,z69,z6])]],
   [[(0,[z1,z2,z16,z9,z5,z58,z6]),(0,[z1,z2,z3,z4,z5,z6,z78]),(0,[z1,z2,z68,z3,z9,z5,z6]),(0,[z1,z193,z2,z3,z9,z5,z71])],[(1,[z1,z2,z8,z64,z5,z6]),(0,[z1,z2,z2,z16,z9,z5,z6]),(0,[z1,z201,z2,z390,z9,z5,z6]),(0,[z14,z1,z2,z3,z9,z6,z149])],[(0,[z1,z2,z39,z9,z5,z69,z6]),(1,[z1,z2,z9,z462,z5,z6])],[(0,[z1,z2,z3,z9,z5,z685,z6])],[(0,[z1,z49,z2,z9,z5,z69,z6]),(0,[z1,z11,z54,z2,z9,z5,z6]),(0,[z1,z2,z154,z3,z9,z5,z6])],[(0,[z1,z2,z3,z9,z686,z5,z6]),(0,[z1,z2,z64,z9,z33,z5,z6]),(0,[z1,z633,z2,z3,z9,z5,z6]),(0,[z1,z2,z9,z33,z5,z6,z155]),(0,[z1,z2,z3,z687,z9,z5,z6]),(1,[z1,z318,z2,z9,z5,z6])],[(0,[z0,z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z688,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z53,z57,z6]),(0,[z1,z2,z3,z9,z5,z363,z6]),(0,[z1,z602,z2,z3,z9,z6,z78])],[(0,[z1,z2,z689,z3,z9,z5,z6]),(1,[z1,z2,z216,z44,z5,z6])],[(0,[z1,z690,z2,z3,z9,z5,z6]),(1,[z1,z104,z8,z9,z5,z6]),(0,[z1,z82,z2,z64,z9,z5,z6]),(0,[z1,z2,z23,z9,z5,z69,z6]),(0,[z1,z82,z2,z9,z5,z152,z6]),(0,[z1,z2,z3,z9,z5,z46,z6])],[(0,[z1,z2,z3,z9,z5,z6,z28]),(0,[z1,z2,z3,z691,z9,z5,z6]),(0,[z1,z2,z23,z8,z9,z5,z6]),(0,[z1,z2,z3,z64,z5,z48,z6]),(0,[z1,z2,z169,z3,z64,z5,z6]),(0,[z1,z2,z3,z692,z64,z5,z6]),(0,[z1,z2,z196,z3,z9,z5,z69]),(0,[z1,z2,z9,z5,z6,z254,z78])],[(0,[z260,z1,z2,z121,z9,z5,z6]),(0,[z1,z2,z139,z8,z9,z5,z6]),(0,[z140,z1,z193,z2,z3,z5,z6]),(1,[z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z44,z5,z6]),(0,[z1,z2,z3,z9,z5,z600,z6]),(0,[z1,z2,z3,z9,z369,z5,z6])],[(0,[z496,z1,z82,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z693,z5,z6]),(1,[z1,z2,z3,z15,z94,z6])],[(0,[z146,z119,z2,z3,z9,z5,z6]),(0,[z1,z11,z2,z9,z5,z280,z6]),(0,[z1,z193,z2,z3,z4,z5,z6]),(0,[z120,z1,z2,z153,z9,z5,z6])],[(0,[z52,z1,z2,z3,z4,z5,z6]),(0,[z260,z1,z2,z216,z9,z5,z6]),(0,[z140,z98,z2,z3,z9,z5,z6]),(0,[z1,z187,z2,z9,z33,z5,z6])],[(0,[z1,z2,z3,z9,z5,z694,z6]),(0,[z1,z2,z16,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z373]),(0,[z1,z2,z3,z9,z531,z5,z6])],[(0,[z1,z2,z216,z3,z64,z5,z6])]],
   [[(0,[z1,z2,z3,z9,z6,z512,z75]),(0,[z1,z2,z8,z9,z5,z69,z6]),(0,[z1,z11,z2,z599,z9,z5,z6])],[(1,[z1,z3,z9,z18,z5,z6]),(0,[z1,z2,z16,z9,z5,z6,z113]),(0,[z1,z63,z2,z3,z4,z5,z6]),(0,[z1,z11,z82,z2,z9,z5,z6])],[(0,[z1,z2,z475,z3,z121,z5,z6]),(0,[z1,z160,z2,z3,z9,z5,z6]),(1,[z1,z11,z2,z9,z5,z155]),(1,[z1,z2,z9,z5,z6,z374])],[(0,[z1,z2,z3,z9,z5,z695,z6]),(0,[z1,z2,z8,z9,z86,z5,z6]),(0,[z1,z2,z3,z9,z696,z5,z6])],[(0,[z1,z2,z16,z15,z9,z5,z6]),(0,[z1,z2,z9,z5,z105,z69,z6]),(0,[z1,z2,z9,z33,z5,z6,z149])],[(0,[z1,z2,z3,z186,z64,z5,z6]),(0,[z697,z1,z2,z3,z9,z5,z6]),(0,[z14,z1,z2,z3,z9,z105,z6]),(0,[z14,z1,z193,z2,z3,z9,z5]),(1,[z1,z2,z362,z9,z5,z6])],[(0,[z233,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z698,z9,z5,z6]),(0,[z1,z2,z16,z9,z5,z256,z6]),(0,[z1,z2,z3,z64,z33,z5,z6]),(1,[z1,z2,z9,z5,z6,z263])],[(0,[z534,z1,z2,z3,z9,z5,z6]),(0,[z260,z1,z2,z3,z4,z5,z6]),(1,[z1,z34,z2,z9,z5,z6]),(0,[z1,z30,z201,z3,z9,z5,z6]),(0,[z1,z2,z143,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z699,z5,z6]),(1,[z1,z2,z3,z19,z5,z71])],[(0,[z1,z11,z126,z2,z9,z5,z6]),(0,[z1,z2,z3,z692,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z700,z6]),(0,[z1,z2,z38,z3,z64,z5,z6]),(1,[z228,z1,z2,z9,z5,z6]),(0,[z1,z2,z9,z5,z69,z6,z372]),(0,[z14,z1,z2,z3,z9,z5,z149])],[(1,[z1,z2,z197,z9,z5,z6]),(0,[z1,z11,z2,z9,z99,z5,z6]),(0,[z1,z2,z8,z649,z9,z5,z6]),(0,[z1,z2,z16,z9,z5,z6,z155]),(0,[z1,z2,z3,z195,z64,z5,z6]),(0,[z1,z2,z3,z64,z678,z5,z6]),(1,[z1,z2,z592,z9,z5,z6]),(0,[z1,z11,z89,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z6,z701])],[(0,[z1,z2,z16,z121,z9,z5,z6]),(0,[z21,z1,z2,z3,z9,z46,z6]),(0,[z1,z2,z3,z4,z94,z5,z6]),(0,[z1,z2,z3,z390,z9,z5,z6])],[(1,[z1,z2,z3,z614,z5,z6]),(0,[z1,z2,z3,z9,z297,z5,z6])],[(0,[z1,z2,z121,z9,z33,z5,z6]),(0,[z1,z54,z3,z9,z4,z5,z6]),(0,[z1,z201,z2,z3,z64,z5,z6]),(0,[z1,z2,z3,z9,z5,z702,z6]),(0,[z579,z1,z2,z3,z9,z5,z6])],[(0,[z1,z703,z2,z3,z9,z5,z6]),(0,[z1,z2,z9,z99,z5,z69,z6]),(0,[z119,z1,z2,z3,z9,z5,z280]),(0,[z1,z3,z9,z5,z48,z6,z113]),(0,[z1,z2,z216,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z704,z6]),(0,[z1,z705,z2,z3,z9,z5,z6])],[(0,[z1,z2,z23,z139,z9,z5,z6]),(0,[z1,z89,z2,z8,z9,z5,z6]),(0,[z521,z1,z2,z16,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z706,z6]),(0,[z1,z581,z2,z3,z9,z5,z6]),(0,[z1,z2,z9,z682,z33,z5,z6]),(0,[z1,z11,z2,z9,z5,z6,z78])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z9,z707,z6]),(0,[z1,z160,z340,z3,z5,z6]),(0,[z1,z2,z153,z4,z5,z6]),(0,[z1,z2,z9,z5,z91,z69]),(0,[z1,z193,z2,z3,z5,z478]),(0,[z1,z2,z362,z9,z6,z77]),(0,[z1,z2,z3,z708,z5,z6])],[(0,[z1,z2,z9,z709,z5,z6]),(0,[z1,z2,z9,z5,z710,z6]),(0,[z1,z422,z2,z3,z58,z6]),(0,[z1,z2,z202,z24,z5,z6]),(0,[z1,z2,z3,z90,z544,z6])],[(0,[z1,z2,z170,z4,z5,z6]),(0,[z1,z2,z9,z5,z508,z69]),(0,[z1,z2,z4,z5,z711,z6]),(0,[z1,z2,z712,z9,z5,z6]),(0,[z1,z2,z9,z5,z343,z155])],[(0,[z1,z2,z713,z64,z5,z6]),(0,[z14,z1,z2,z3,z64,z149]),(0,[z1,z2,z9,z5,z69,z638]),(0,[z1,z714,z2,z9,z5,z6])],[(0,[z98,z430,z2,z3,z5,z6]),(0,[z1,z2,z9,z5,z715,z6]),(0,[z1,z2,z716,z9,z5,z6]),(0,[z1,z2,z227,z64,z5,z6]),(0,[z1,z2,z717,z64,z5,z6]),(0,[z1,z718,z2,z9,z5,z6]),(0,[z1,z719,z2,z9,z5,z6]),(0,[z1,z2,z720,z9,z5,z6])],[(0,[z1,z2,z3,z9,z6,z512]),(0,[z1,z2,z3,z721,z5,z6]),(0,[z1,z722,z2,z9,z5,z6]),(0,[z1,z2,z9,z45,z5,z343])],[(0,[z1,z2,z3,z9,z723,z6]),(0,[z1,z2,z16,z9,z5,z28]),(0,[z21,z2,z3,z9,z508,z17]),(0,[z1,z548,z2,z8,z5,z6]),(0,[z1,z130,z2,z9,z33,z6]),(0,[z1,z193,z602,z2,z3,z5])],[(0,[z1,z2,z724,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z208]),(0,[z1,z2,z3,z9,z105,z142]),(0,[z1,z725,z2,z9,z5,z6])],[(0,[z1,z82,z2,z9,z5,z28]),(0,[z1,z726,z2,z9,z5,z6]),(0,[z1,z2,z8,z485,z5,z6]),(0,[z1,z2,z173,z5,z69,z6]),(0,[z1,z2,z3,z727,z5,z6])],[(0,[z1,z2,z16,z190,z5,z6]),(0,[z1,z130,z2,z9,z86,z6]),(0,[z1,z2,z38,z291,z5,z6])],[(0,[z1,z2,z3,z9,z5,z728]),(0,[z1,z2,z729,z9,z5,z6]),(0,[z1,z2,z730,z9,z5,z6]),(0,[z1,z201,z2,z9,z245,z6]),(0,[z1,z115,z3,z9,z5,z731]),(0,[z1,z11,z2,z732,z5,z6]),(0,[z1,z2,z733,z5,z69,z6])],[(0,[z1,z16,z9,z5,z449,z6]),(0,[z1,z2,z16,z90,z5,z6]),(0,[z1,z3,z4,z348,z5,z6]),(0,[z1,z30,z3,z64,z105,z6]),(0,[z1,z2,z64,z369,z5,z6]),(0,[z1,z2,z3,z9,z5,z734]),(0,[z1,z11,z2,z9,z544,z6]),(0,[z513,z672,z2,z9,z5,z6])],[(0,[z98,z2,z205,z99,z5,z6]),(0,[z1,z2,z3,z9,z735,z6]),(0,[z1,z2,z4,z214,z5,z6]),(0,[z1,z2,z8,z15,z94,z6]),(0,[z736,z1,z2,z9,z5,z6]),(0,[z1,z2,z390,z4,z5,z6]),(0,[z1,z737,z2,z9,z5,z6]),(0,[z1,z2,z738,z9,z5,z6])],[(0,[z1,z11,z2,z9,z265,z6]),(0,[z1,z2,z3,z64,z129,z6]),(0,[z1,z739,z2,z9,z5,z6]),(0,[z1,z160,z82,z9,z5,z6]),(0,[z1,z11,z2,z9,z5,z415]),(0,[z740,z2,z8,z9,z5,z6]),(0,[z120,z1,z154,z64,z5,z6]),(0,[z1,z2,z9,z33,z544,z6])],[(0,[z1,z11,z2,z9,z5,z635]),(0,[z1,z11,z2,z4,z5,z69]),(0,[z1,z741,z2,z9,z5,z6]),(0,[z1,z2,z5,z69,z6,z742]),(0,[z1,z2,z3,z5,z6,z356])],[(0,[z1,z2,z9,z33,z265,z6]),(0,[z1,z2,z9,z5,z743,z6]),(0,[z1,z744,z2,z9,z5,z6]),(0,[z1,z104,z8,z92,z5,z6]),(0,[z1,z115,z16,z9,z5,z113]),(0,[z1,z2,z393,z4,z5,z6]),(0,[z1,z548,z2,z5,z6,z311])]],
   [[(0,[z1,z2,z745,z9,z5,z6]),(0,[z119,z2,z9,z5,z69,z280]),(0,[z1,z65,z12,z9,z5,z6]),(0,[z1,z2,z9,z45,z46,z374])],[(0,[z98,z11,z2,z99,z5,z6]),(0,[z74,z1,z160,z3,z9,z5]),(0,[z1,z2,z9,z5,z746,z6]),(0,[z1,z25,z2,z9,z5,z60]),(0,[z1,z11,z747,z9,z5,z6]),(0,[z1,z2,z9,z748,z5,z6])],[(0,[z1,z246,z3,z5,z449,z6]),(0,[z298,z1,z2,z9,z5,z6]),(0,[z228,z1,z2,z9,z369,z6])],[(0,[z1,z2,z227,z9,z5,z6]),(0,[z1,z310,z2,z16,z9,z5]),(0,[z1,z2,z3,z749,z5,z6]),(0,[z1,z2,z9,z5,z750,z6])],[(0,[z21,z568,z2,z3,z9,z6]),(0,[z1,z201,z8,z4,z5,z6]),(0,[z1,z2,z3,z9,z751,z6]),(0,[z1,z2,z268,z9,z136,z6]),(0,[z1,z573,z3,z64,z5,z6]),(0,[z1,z2,z752,z9,z5,z6]),(0,[z1,z2,z3,z9,z6,z753]),(0,[z1,z2,z754,z9,z5,z6])],[(0,[z1,z755,z2,z9,z5,z6]),(0,[z1,z2,z190,z33,z5,z6]),(0,[z22,z2,z16,z9,z57,z6]),(0,[z1,z2,z756,z9,z5,z6]),(0,[z1,z2,z757,z9,z5,z6]),(0,[z1,z2,z9,z5,z758,z6]),(0,[z1,z2,z391,z33,z5,z6]),(0,[z1,z2,z276,z210,z5,z6]),(0,[z1,z11,z2,z167,z5,z6]),(0,[z1,z63,z2,z3,z58,z6])],[(0,[z1,z759,z2,z9,z5,z6]),(0,[z1,z2,z255,z64,z5,z6]),(0,[z1,z2,z760,z9,z5,z6]),(0,[z1,z7,z2,z9,z5,z48]),(0,[z1,z2,z42,z195,z5,z6])],[(0,[z22,z82,z2,z9,z57,z6]),(0,[z146,z2,z9,z5,z69,z75]),(0,[z1,z2,z761,z9,z5,z6]),(0,[z1,z542,z3,z4,z5,z6]),(0,[z1,z2,z762,z9,z5,z6])],[(0,[z1,z2,z166,z5,z69,z6]),(0,[z1,z2,z763,z9,z5,z6]),(0,[z146,z2,z8,z9,z5,z75]),(0,[z1,z16,z8,z4,z5,z6]),(0,[z1,z2,z8,z19,z5,z71]),(0,[z1,z764,z2,z9,z5,z6]),(0,[z1,z2,z399,z44,z5,z6])],[(0,[z1,z2,z3,z9,z765,z6]),(0,[z1,z2,z3,z766,z9,z5]),(0,[z1,z2,z3,z767,z5,z6]),(0,[z1,z2,z216,z348,z5,z6]),(0,[z1,z2,z3,z15,z6,z463])],[(0,[z1,z11,z2,z209,z5,z6]),(0,[z1,z768,z2,z9,z5,z6]),(0,[z74,z1,z2,z3,z183,z5]),(0,[z1,z2,z3,z9,z5,z769]),(0,[z1,z30,z3,z9,z105,z6]),(0,[z1,z187,z9,z86,z5,z6]),(0,[z1,z2,z9,z770,z5,z6]),(0,[z1,z2,z771,z9,z5,z6])],[(0,[z1,z772,z2,z9,z5,z6]),(0,[z1,z2,z9,z773,z5,z6])],[(0,[z2,z3,z767,z99,z5,z6]),(0,[z774,z2,z3,z9,z5,z6]),(0,[z1,z2,z31,z302,z5,z6]),(0,[z1,z201,z9,z86,z53,z6])],[(0,[z1,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z775,z5,z6]),(0,[z1,z776,z2,z9,z5,z6]),(0,[z1,z2,z145,z8,z5,z6]),(0,[z1,z2,z8,z614,z5,z6]),(0,[z1,z2,z3,z9,z5,z777]),(0,[z1,z441,z3,z4,z5,z6]),(0,[z1,z82,z201,z9,z53,z6]),(0,[z1,z2,z9,z245,z5,z6]),(0,[z1,z666,z2,z9,z33,z6]),(0,[z1,z193,z602,z2,z3,z6])],[(0,[z1,z11,z2,z296,z5,z6]),(0,[z1,z2,z9,z5,z778,z6]),(0,[z1,z2,z196,z4,z5,z69]),(0,[z1,z2,z3,z509,z5,z67])],[(0,[z1,z2,z3,z9,z5,z779]),(0,[z37,z1,z2,z3,z64,z6]),(0,[z14,z1,z2,z8,z9,z149]),(0,[z1,z2,z16,z9,z5,z91]),(0,[z1,z82,z64,z4,z5,z6]),(0,[z1,z2,z9,z780,z5,z6])]],
   [[(0,[z1,z2,z3,z781,z5,z6]),(0,[z1,z89,z3,z9,z5,z48]),(0,[z1,z82,z2,z9,z6,z77]),(0,[z1,z2,z33,z5,z6,z356])],[(0,[z1,z2,z134,z9,z5,z6]),(0,[z1,z2,z782,z3,z5,z6]),(0,[z1,z2,z783,z9,z5,z6]),(0,[z1,z11,z2,z414,z5,z6]),(0,[z1,z8,z64,z4,z5,z6]),(0,[z1,z2,z9,z33,z585,z6]),(0,[z14,z1,z548,z2,z3,z9])],[(0,[z1,z3,z784,z9,z5,z6]),(0,[z21,z2,z9,z17,z69,z6]),(0,[z1,z2,z3,z9,z785,z6]),(0,[z1,z2,z786,z9,z5,z6])],[(0,[z233,z2,z145,z121,z5,z6]),(0,[z1,z787,z2,z3,z9,z6]),(0,[z146,z159,z3,z9,z5,z75]),(0,[z1,z2,z3,z9,z788,z6]),(0,[z1,z2,z3,z9,z789,z6]),(0,[z1,z790,z2,z3,z9,z5]),(0,[z1,z2,z423,z64,z5,z6]),(0,[z1,z2,z9,z5,z69,z142])],[(0,[z1,z2,z3,z791,z5,z6]),(0,[z22,z2,z3,z9,z6,z289]),(0,[z1,z2,z8,z509,z5,z6]),(0,[z1,z2,z64,z5,z26,z6]),(0,[z1,z2,z9,z5,z6,z254])],[(0,[z1,z2,z792,z9,z5,z6]),(0,[z1,z2,z9,z5,z69,z125]),(0,[z1,z2,z255,z9,z5,z6]),(0,[z1,z793,z2,z3,z5,z6]),(1,[z1,z2,z794,z5,z6]),(0,[z1,z2,z9,z5,z795,z6]),(0,[z1,z2,z3,z796,z5,z6])],[(0,[z1,z2,z3,z9,z5,z797]),(0,[z14,z1,z2,z9,z311,z149])],[(0,[z1,z2,z475,z44,z5,z6]),(0,[z1,z431,z3,z4,z5,z6]),(0,[z1,z3,z459,z4,z5,z6]),(0,[z1,z2,z4,z5,z363,z6]),(0,[z2,z3,z4,z5,z798,z6]),(0,[z1,z799,z3,z9,z5,z6])],[(0,[z1,z2,z485,z5,z69,z6]),(0,[z1,z2,z3,z800,z5,z6]),(0,[z1,z2,z801,z9,z5,z6]),(0,[z1,z802,z2,z3,z5,z6]),(0,[z1,z115,z82,z9,z5,z113])],[(0,[z1,z2,z3,z803,z5,z6]),(0,[z1,z82,z2,z9,z236,z6]),(0,[z1,z2,z4,z5,z69,z6]),(0,[z1,z11,z2,z804,z5,z6])],[(0,[z1,z49,z16,z64,z5,z6]),(0,[z1,z805,z2,z9,z5,z6])],[(0,[z1,z12,z16,z9,z5,z6]),(0,[z1,z2,z806,z9,z5,z6]),(0,[z1,z2,z807,z9,z5,z6])],[(0,[z1,z130,z2,z64,z5,z6]),(0,[z1,z11,z2,z485,z5,z6]),(0,[z1,z2,z9,z5,z363,z48]),(0,[z1,z2,z4,z5,z273,z6])],[(0,[z140,z11,z2,z122,z5,z6]),(0,[z1,z2,z3,z210,z5,z6]),(0,[z1,z747,z3,z9,z5,z6]),(0,[z1,z2,z9,z45,z69,z46])],[(0,[z98,z2,z286,z99,z5,z6]),(0,[z1,z2,z16,z9,z5,z67]),(0,[z1,z82,z2,z9,z369,z6]),(0,[z298,z1,z2,z9,z245,z6]),(0,[z1,z2,z808,z9,z5,z6])],[(0,[z1,z2,z757,z4,z5,z6]),(0,[z1,z82,z2,z64,z33,z6]),(0,[z1,z2,z173,z33,z5,z6]),(0,[z1,z809,z2,z9,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z45,z46]),(0,[z1,z82,z2,z9,z5,z67])],[(0,[z1,z246,z2,z16,z5,z6]),(0,[z1,z2,z9,z5,z810,z6]),(0,[z1,z2,z64,z5,z6,z208])],[(0,[z1,z130,z2,z9,z152,z6]),(0,[z1,z2,z3,z546,z5,z71]),(0,[z1,z2,z3,z9,z811,z6]),(0,[z1,z2,z9,z5,z6,z812]),(0,[z1,z2,z423,z9,z5,z6])],[(0,[z1,z2,z3,z813,z5,z6]),(0,[z1,z3,z9,z5,z6,z814]),(0,[z146,z37,z1,z2,z3,z9]),(0,[z2,z3,z9,z5,z280,z815]),(0,[z1,z11,z2,z9,z600,z6])],[(0,[z1,z2,z170,z9,z265,z6]),(0,[z1,z2,z816,z9,z5,z6]),(0,[z1,z310,z63,z2,z3,z58]),(0,[z1,z2,z9,z5,z91,z817])],[(0,[z1,z818,z3,z9,z5,z6]),(0,[z119,z11,z2,z9,z5,z280]),(0,[z1,z2,z9,z5,z6,z819]),(0,[z1,z2,z9,z33,z600,z6]),(0,[z1,z82,z2,z9,z795,z6])],[(0,[z0,z39,z3,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z820]),(0,[z1,z49,z16,z112,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z9,z5,z821,z6]),(0,[z1,z11,z2,z9,z5,z632]),(0,[z119,z2,z9,z33,z5,z280]),(0,[z1,z822,z82,z2,z5,z6])],[(0,[z1,z2,z9,z5,z6,z823]),(0,[z1,z2,z9,z5,z824,z6])],[(0,[z1,z486,z3,z4,z5,z6]),(0,[z1,z2,z9,z5,z825,z6]),(0,[z1,z9,z33,z5,z449,z6]),(0,[z1,z2,z271,z4,z5,z6]),(0,[z1,z2,z9,z826,z5,z6]),(0,[z1,z2,z9,z827,z5,z6])],[(0,[z0,z39,z134,z9,z5,z6]),(0,[z1,z2,z828,z9,z5,z6]),(0,[z1,z8,z411,z9,z5,z6]),(0,[z1,z2,z3,z64,z5,z508]),(0,[z1,z2,z9,z5,z508,z825]),(0,[z1,z2,z9,z5,z6,z829]),(0,[z2,z3,z9,z57,z830,z6]),(0,[z1,z89,z3,z4,z5,z48]),(0,[z1,z2,z831,z64,z5,z6]),(0,[z1,z30,z3,z9,z832,z6])],[(0,[z1,z2,z134,z4,z5,z6]),(0,[z37,z1,z2,z8,z9,z6]),(0,[z1,z347,z3,z64,z5,z6]),(0,[z1,z115,z3,z614,z5,z113])],[(0,[z1,z2,z3,z9,z5,z833]),(0,[z146,z11,z2,z9,z5,z75]),(0,[z1,z834,z2,z8,z9,z6]),(0,[z2,z8,z9,z835,z5,z6]),(0,[z1,z2,z9,z5,z836,z6]),(0,[z1,z2,z465,z4,z5,z6]),(0,[z1,z2,z3,z692,z5,z376]),(0,[z1,z2,z3,z9,z544,z113])],[(0,[z1,z2,z3,z9,z837,z6]),(0,[z1,z3,z9,z5,z6,z838])],[(0,[z1,z2,z3,z9,z5,z839]),(0,[z1,z2,z9,z5,z840,z6]),(0,[z146,z2,z9,z33,z5,z75]),(0,[z1,z2,z8,z9,z6,z77]),(0,[z2,z3,z4,z5,z6,z841]),(0,[z1,z842,z2,z9,z5,z6]),(0,[z1,z843,z310,z2,z9,z5]),(0,[z1,z2,z844,z9,z5,z6])],[(0,[z1,z2,z9,z845,z265,z6]),(0,[z1,z2,z166,z33,z5,z6]),(0,[z1,z3,z9,z5,z846,z6]),(0,[z1,z159,z16,z9,z5,z6]),(0,[z37,z1,z2,z9,z33,z6]),(0,[z119,z2,z3,z64,z5,z280]),(0,[z1,z2,z132,z44,z5,z6]),(0,[z1,z63,z2,z3,z295,z6])]],
   [[(0,[z1,z2,z3,z847,z9,z5]),(0,[z1,z9,z5,z425,z449,z6]),(0,[z1,z201,z9,z33,z53,z6])],[(0,[z1,z2,z170,z209,z5,z6]),(0,[z1,z159,z3,z848,z5,z6]),(0,[z1,z2,z3,z849,z5,z6]),(0,[z1,z2,z3,z9,z5,z731])],[(0,[z1,z34,z201,z9,z53,z6]),(0,[z1,z548,z82,z2,z5,z6]),(0,[z1,z2,z3,z850,z5,z6])],[(0,[z1,z851,z2,z9,z5,z6]),(0,[z140,z2,z122,z5,z69,z6]),(0,[z1,z8,z4,z5,z105,z6]),(0,[z1,z82,z2,z9,z285,z6])],[(0,[z1,z2,z852,z3,z5,z6]),(0,[z1,z2,z9,z33,z700,z6]),(0,[z21,z2,z16,z9,z17,z6]),(0,[z1,z2,z3,z853,z5,z6]),(0,[z1,z2,z9,z5,z6,z311])],[(0,[z1,z2,z170,z296,z5,z6]),(0,[z1,z2,z475,z3,z5,z6]),(0,[z1,z159,z854,z9,z5,z6]),(0,[z1,z2,z794,z44,z5,z6])],[(0,[z140,z2,z3,z333,z5,z6]),(0,[z74,z1,z2,z8,z9,z5]),(0,[z1,z2,z3,z855,z5,z6]),(0,[z137,z2,z649,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z856]),(0,[z1,z2,z16,z302,z5,z6]),(0,[z1,z2,z64,z245,z5,z6]),(0,[z1,z30,z2,z9,z245,z6]),(0,[z1,z201,z9,z53,z69,z6]),(0,[z1,z310,z2,z143,z9,z5])],[(0,[z697,z2,z3,z9,z17,z6]),(0,[z1,z2,z857,z9,z5,z6]),(0,[z1,z2,z858,z9,z5,z6]),(0,[z315,z2,z3,z9,z5,z75]),(0,[z1,z2,z276,z9,z5,z6]),(0,[z1,z11,z2,z509,z5,z6]),(0,[z1,z11,z2,z9,z5,z142]),(0,[z1,z859,z2,z9,z5,z6])],[(0,[z1,z2,z3,z9,z860,z6]),(0,[z1,z2,z861,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z508]),(0,[z1,z2,z3,z862,z5,z6]),(0,[z1,z863,z8,z9,z5,z6]),(0,[z1,z3,z800,z9,z5,z6]),(0,[z1,z2,z831,z9,z5,z6]),(0,[z1,z82,z2,z302,z5,z6]),(0,[z1,z2,z9,z864,z5,z6]),(0,[z1,z2,z9,z5,z865,z6])],[(0,[z1,z11,z2,z9,z5,z125]),(0,[z14,z1,z2,z3,z9,z662]),(0,[z1,z2,z9,z33,z5,z142]),(0,[z1,z115,z2,z9,z5,z343])],[(0,[z1,z2,z866,z9,z5,z6]),(0,[z1,z2,z867,z3,z5,z6]),(0,[z1,z2,z868,z9,z5,z6]),(0,[z1,z455,z2,z64,z5,z6]),(0,[z1,z2,z9,z5,z6,z869])],[(0,[z1,z2,z9,z33,z5,z125]),(0,[z1,z690,z3,z4,z5,z6]),(0,[z1,z340,z317,z2,z5,z6]),(0,[z1,z2,z3,z9,z5,z815]),(0,[z1,z3,z9,z5,z731,z113]),(0,[z1,z2,z870,z9,z5,z6])],[(0,[z1,z340,z2,z3,z5,z6]),(0,[z1,z2,z23,z195,z5,z6]),(0,[z1,z11,z2,z9,z5,z704]),(0,[z1,z63,z11,z2,z58,z6])],[(0,[z1,z82,z2,z190,z5,z6]),(0,[z1,z2,z3,z5,z448,z6]),(0,[z1,z2,z64,z5,z6,z254]),(0,[z1,z2,z3,z5,z6,z871])],[(0,[z1,z2,z872,z9,z5,z6]),(0,[z146,z246,z2,z3,z5,z75]),(0,[z1,z2,z485,z33,z5,z6]),(0,[z1,z2,z68,z173,z5,z6])]],
   [[(0,[z0,z39,z3,z4,z5,z6]),(0,[z1,z2,z537,z9,z33,z6]),(0,[z168,z2,z139,z9,z5,z6]),(0,[z1,z2,z4,z33,z5,z6]),(0,[z1,z2,z4,z5,z60,z6]),(0,[z1,z873,z2,z9,z5,z6]),(0,[z1,z874,z2,z9,z5,z67]),(0,[z1,z115,z68,z9,z5,z113]),(0,[z1,z82,z2,z90,z5,z6]),(0,[z1,z875,z2,z3,z9,z5])],[(0,[z260,z2,z9,z5,z264,z6]),(0,[z1,z13,z8,z9,z5,z6]),(0,[z1,z2,z16,z173,z5,z6]),(0,[z1,z2,z9,z876,z5,z6])],[(0,[z1,z310,z2,z9,z5,z212])],[(0,[z1,z2,z3,z9,z877,z6]),(0,[z260,z1,z2,z475,z5,z6]),(0,[z1,z2,z9,z878,z5,z6]),(0,[z1,z82,z2,z9,z308,z6]),(0,[z1,z82,z2,z173,z5,z6]),(0,[z1,z879,z2,z9,z5,z6]),(0,[z1,z2,z880,z9,z5,z6]),(0,[z1,z193,z602,z2,z3,z78])],[(0,[z1,z2,z3,z881,z5,z6]),(0,[z1,z2,z882,z33,z5,z6])],[(0,[z1,z2,z16,z183,z5,z6]),(0,[z1,z2,z3,z883,z5,z6]),(0,[z1,z2,z713,z9,z5,z6]),(0,[z1,z2,z9,z5,z884,z6])],[(0,[z233,z2,z43,z9,z5,z6]),(0,[z1,z790,z2,z3,z4,z5]),(0,[z1,z2,z717,z9,z5,z6]),(0,[z1,z2,z9,z5,z885,z6])],[(0,[z1,z160,z8,z9,z5,z6]),(0,[z1,z334,z16,z9,z5,z6])],[(0,[z2,z3,z9,z830,z17,z6]),(0,[z1,z2,z359,z64,z5,z6]),(0,[z1,z2,z9,z5,z886,z6]),(0,[z1,z159,z82,z9,z5,z6]),(0,[z1,z2,z3,z64,z544,z6])],[(0,[z1,z2,z887,z9,z5,z6]),(0,[z1,z2,z888,z9,z5,z6]),(0,[z1,z2,z3,z889,z5,z6]),(0,[z204,z2,z97,z9,z5,z6]),(0,[z1,z2,z890,z9,z5,z6])],[(0,[z1,z2,z3,z64,z265,z6]),(0,[z1,z16,z9,z18,z5,z6]),(0,[z1,z340,z2,z214,z5,z6]),(0,[z1,z2,z3,z891,z5,z6]),(0,[z555,z2,z3,z9,z57,z6]),(0,[z1,z2,z8,z92,z5,z6]),(0,[z1,z8,z4,z5,z6,z113]),(0,[z1,z34,z2,z9,z256,z6]),(0,[z1,z2,z9,z5,z6,z892]),(0,[z1,z893,z2,z9,z5,z6])],[(0,[z1,z894,z2,z8,z9,z6]),(0,[z1,z2,z9,z389,z6,z895]),(0,[z1,z82,z2,z64,z152,z6])],[(0,[z1,z65,z599,z9,z5,z6]),(0,[z1,z2,z896,z9,z5,z6]),(0,[z1,z480,z3,z4,z5,z6]),(0,[z1,z2,z90,z5,z69,z6]),(0,[z1,z2,z9,z5,z6,z897]),(0,[z1,z2,z9,z5,z898,z6])],[(0,[z1,z899,z2,z9,z5,z6]),(0,[z1,z2,z900,z9,z5,z6]),(0,[z1,z2,z3,z901,z5,z6]),(0,[z1,z2,z3,z5,z6,z902])],[(0,[z1,z2,z3,z9,z5,z903]),(0,[z1,z2,z216,z446,z5,z6]),(0,[z1,z3,z529,z4,z5,z6]),(0,[z1,z2,z9,z5,z904,z6]),(0,[z1,z2,z905,z9,z5,z6]),(0,[z1,z2,z906,z9,z5,z6])],[(0,[z1,z2,z3,z9,z129,z6]),(0,[z1,z2,z9,z907,z5,z6])]],
   [[(0,[z1,z2,z33,z5,z448,z6]),(0,[z1,z2,z414,z5,z69,z6])],[(0,[z1,z2,z908,z9,z5,z6]),(0,[z1,z909,z2,z9,z5,z6]),(0,[z1,z2,z910,z9,z5,z6]),(0,[z1,z599,z3,z4,z5,z6]),(0,[z1,z29,z3,z4,z5,z6]),(0,[z1,z2,z3,z911,z5,z6])],[(0,[z1,z912,z3,z9,z5,z6]),(0,[z1,z2,z9,z913,z5,z6]),(0,[z146,z568,z2,z3,z9,z5]),(0,[z1,z2,z3,z4,z6,z512]),(0,[z1,z3,z5,z448,z449,z6]),(0,[z1,z2,z3,z9,z5,z914]),(0,[z1,z2,z276,z4,z5,z6]),(0,[z1,z2,z915,z9,z6,z77])],[(0,[z1,z2,z134,z9,z129,z6]),(0,[z1,z916,z3,z9,z5,z6]),(0,[z1,z3,z800,z4,z5,z6]),(0,[z1,z2,z9,z600,z69,z6])],[(0,[z1,z3,z64,z411,z5,z6]),(0,[z1,z917,z3,z9,z5,z6]),(0,[z1,z2,z9,z918,z5,z6]),(0,[z1,z2,z919,z9,z5,z6]),(0,[z1,z920,z2,z9,z5,z6]),(0,[z1,z82,z2,z9,z5,z91]),(0,[z1,z2,z921,z9,z5,z6])],[(0,[z14,z1,z2,z3,z9,z632]),(0,[z21,z3,z9,z18,z17,z6]),(0,[z37,z1,z2,z9,z425,z6]),(0,[z1,z2,z922,z9,z5,z6])],[(0,[z1,z2,z923,z3,z5,z6]),(0,[z1,z215,z16,z9,z5,z6]),(0,[z1,z2,z143,z64,z5,z6]),(0,[z1,z82,z2,z9,z669,z6]),(0,[z1,z63,z2,z33,z58,z6]),(0,[z14,z1,z2,z9,z33,z149])],[(1,[z2,z3,z767,z5,z6]),(0,[z1,z160,z924,z9,z5,z6]),(0,[z1,z2,z5,z425,z448,z6]),(0,[z14,z1,z2,z9,z5,z343])],[(0,[z1,z2,z148,z190,z5,z6]),(0,[z1,z2,z925,z9,z5,z6]),(0,[z1,z2,z3,z5,z71,z229])],[(0,[z1,z2,z8,z9,z5,z28]),(0,[z1,z2,z9,z5,z926,z6]),(0,[z1,z2,z3,z94,z308,z6]),(0,[z1,z8,z9,z5,z6,z557]),(0,[z1,z2,z38,z44,z5,z6]),(0,[z1,z2,z271,z9,z544,z6]),(0,[z1,z65,z89,z9,z5,z48]),(0,[z14,z1,z2,z9,z369,z6])],[(0,[z1,z2,z927,z9,z5,z6]),(0,[z140,z2,z122,z33,z5,z6]),(0,[z74,z1,z3,z9,z18,z5]),(0,[z1,z2,z928,z9,z5,z6]),(0,[z1,z2,z9,z929,z5,z6]),(0,[z1,z2,z31,z391,z5,z6]),(0,[z1,z930,z2,z3,z5,z6]),(0,[z1,z2,z9,z931,z48,z6]),(0,[z1,z2,z9,z5,z932,z6]),(0,[z14,z1,z2,z3,z378,z9])],[(0,[z1,z2,z3,z9,z46,z266]),(0,[z1,z2,z216,z291,z5,z6]),(0,[z1,z2,z933,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z934])],[(0,[z1,z2,z8,z190,z5,z6]),(0,[z1,z935,z3,z9,z5,z6]),(0,[z1,z54,z16,z4,z5,z6]),(0,[z1,z2,z9,z5,z6,z936])],[(0,[z1,z2,z134,z9,z265,z6]),(0,[z1,z2,z3,z9,z937,z6]),(0,[z938,z39,z3,z9,z5,z6]),(0,[z74,z1,z2,z3,z64,z5]),(0,[z1,z82,z89,z9,z5,z48]),(0,[z1,z2,z939,z9,z5,z6])],[(0,[z1,z2,z940,z3,z5,z6]),(0,[z1,z941,z2,z3,z5,z6]),(0,[z1,z246,z455,z2,z5,z6]),(0,[z1,z2,z8,z90,z5,z6]),(0,[z1,z2,z4,z369,z5,z6]),(0,[z1,z2,z64,z5,z6,z311]),(0,[z1,z2,z9,z795,z152,z6]),(0,[z1,z2,z9,z5,z6,z942]),(0,[z1,z2,z9,z6,z77,z943])],[(0,[z1,z2,z3,z9,z944,z6]),(0,[z1,z2,z475,z5,z69,z6]),(0,[z1,z945,z3,z9,z5,z6]),(0,[z1,z2,z946,z9,z5,z6]),(0,[z1,z2,z3,z947,z5,z6]),(0,[z1,z7,z2,z9,z5,z46]),(0,[z298,z1,z2,z4,z5,z6]),(0,[z1,z201,z390,z9,z53,z6]),(0,[z1,z2,z3,z9,z5,z753])]],
   [[(0,[z1,z159,z246,z3,z5,z6]),(0,[z1,z2,z3,z9,z948,z6]),(0,[z1,z2,z227,z4,z5,z6])],[(0,[z1,z2,z170,z9,z5,z125]),(0,[z1,z2,z16,z166,z5,z6]),(0,[z1,z2,z9,z136,z105,z6]),(0,[z1,z2,z3,z167,z5,z6]),(0,[z120,z1,z11,z64,z5,z6]),(0,[z1,z3,z64,z346,z5,z6]),(0,[z1,z2,z9,z949,z5,z6]),(0,[z1,z11,z950,z9,z5,z6]),(0,[z1,z2,z3,z5,z951,z78])],[(0,[z1,z282,z16,z9,z5,z6]),(0,[z1,z952,z2,z9,z5,z6]),(0,[z1,z383,z2,z531,z5,z6])],[(0,[z1,z455,z9,z5,z449,z6]),(0,[z1,z2,z3,z847,z4,z5]),(0,[z1,z953,z2,z3,z9,z6]),(0,[z1,z2,z9,z5,z954,z6]),(0,[z1,z2,z271,z167,z5,z6]),(0,[z1,z2,z3,z9,z6,z955]),(0,[z1,z11,z2,z15,z94,z6])],[(0,[z1,z159,z3,z9,z5,z28]),(0,[z1,z2,z9,z6,z512,z956]),(0,[z1,z89,z3,z167,z5,z48]),(0,[z1,z82,z2,z9,z404,z6])],[(0,[z1,z160,z3,z957,z5,z6]),(0,[z1,z2,z3,z5,z958,z6]),(0,[z14,z1,z548,z2,z3,z5])],[(0,[z1,z2,z9,z5,z959,z6]),(0,[z1,z2,z9,z5,z144,z6])],[(0,[z1,z340,z2,z5,z69,z6]),(0,[z37,z1,z82,z2,z9,z6]),(0,[z1,z30,z3,z4,z105,z6]),(0,[z1,z2,z960,z9,z5,z6]),(0,[z1,z82,z961,z9,z5,z6]),(0,[z1,z2,z962,z5,z69,z6])],[(0,[z1,z2,z963,z9,z5,z6]),(0,[z1,z2,z964,z9,z5,z6]),(0,[z0,z39,z3,z9,z129,z6]),(0,[z1,z2,z965,z9,z5,z6]),(0,[z22,z2,z8,z9,z57,z6]),(0,[z1,z82,z2,z9,z256,z6]),(0,[z1,z2,z592,z90,z5,z6]),(0,[z1,z63,z2,z212,z58,z6])],[(0,[z1,z2,z3,z4,z129,z6]),(0,[z1,z2,z966,z9,z5,z6]),(0,[z774,z2,z3,z4,z5,z6]),(0,[z1,z2,z390,z509,z5,z6]),(0,[z1,z2,z390,z9,z5,z142]),(0,[z1,z2,z9,z5,z69,z701]),(0,[z1,z408,z9,z5,z389,z6]),(0,[z1,z967,z2,z3,z5,z6])],[(0,[z1,z2,z134,z209,z5,z6]),(0,[z0,z82,z39,z9,z5,z6]),(0,[z1,z2,z3,z968,z5,z6]),(0,[z1,z2,z31,z64,z5,z6])],[(0,[z1,z2,z3,z9,z5,z969]),(0,[z1,z392,z16,z9,z5,z6]),(0,[z1,z2,z9,z5,z970,z6])],[(0,[z1,z2,z3,z971,z5,z6]),(0,[z1,z160,z9,z214,z5,z6]),(0,[z1,z972,z2,z3,z5,z6]),(0,[z1,z49,z16,z9,z5,z6]),(0,[z1,z973,z3,z9,z5,z6])],[(0,[z1,z2,z3,z974,z5,z6]),(0,[z1,z2,z3,z414,z5,z6])],[(0,[z1,z2,z134,z296,z5,z6]),(0,[z1,z2,z975,z9,z5,z6]),(0,[z37,z1,z2,z3,z9,z113]),(0,[z1,z130,z2,z9,z5,z6]),(0,[z2,z3,z4,z835,z5,z6])],[(0,[z1,z2,z9,z976,z5,z6]),(0,[z1,z2,z9,z5,z389,z6]),(0,[z1,z2,z9,z5,z6,z977]),(0,[z1,z2,z3,z9,z978,z6]),(0,[z1,z11,z2,z19,z5,z71]),(0,[z1,z2,z9,z979,z69,z6])]],
   [[(0,[z1,z2,z3,z9,z980,z6]),(0,[z1,z2,z216,z205,z5,z6]),(0,[z1,z2,z9,z245,z57,z6]),(0,[z1,z2,z981,z9,z5,z6]),(0,[z1,z2,z3,z64,z600,z6]),(0,[z1,z2,z23,z794,z5,z6]),(0,[z1,z982,z602,z2,z9,z6]),(0,[z1,z2,z983,z3,z5,z6])],[(0,[z1,z2,z188,z190,z5,z6]),(0,[z1,z2,z984,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z985]),(0,[z1,z82,z2,z9,z33,z6]),(0,[z986,z1,z310,z2,z9,z5])],[(0,[z1,z2,z255,z4,z5,z6]),(0,[z1,z2,z8,z9,z5,z91]),(0,[z1,z89,z9,z5,z389,z48])],[(0,[z1,z2,z987,z3,z5,z6]),(0,[z1,z2,z988,z9,z5,z6]),(0,[z1,z2,z3,z9,z989,z6]),(0,[z22,z2,z3,z9,z830,z6]),(0,[z1,z2,z3,z990,z5,z6]),(0,[z1,z2,z90,z33,z5,z6])],[(0,[z1,z991,z2,z9,z5,z6]),(0,[z22,z2,z290,z9,z57,z6]),(0,[z992,z2,z3,z9,z5,z6]),(0,[z1,z11,z2,z614,z5,z6])],[(0,[z1,z2,z3,z9,z5,z993]),(0,[z1,z193,z2,z3,z5,z615]),(0,[z1,z340,z11,z2,z5,z6]),(0,[z1,z455,z2,z9,z6,z512]),(0,[z1,z2,z9,z5,z343,z280]),(0,[z1,z269,z8,z9,z5,z6]),(0,[z1,z2,z216,z505,z5,z6]),(0,[z1,z2,z3,z994,z5,z6]),(0,[z1,z2,z995,z33,z5,z6])],[(0,[z1,z3,z9,z5,z449,z6]),(0,[z1,z410,z16,z9,z5,z6]),(0,[z1,z2,z996,z9,z5,z6]),(0,[z1,z82,z54,z4,z5,z6]),(0,[z1,z2,z997,z9,z5,z6]),(0,[z1,z2,z998,z64,z5,z6])],[(0,[z1,z2,z414,z33,z5,z6]),(0,[z1,z2,z4,z5,z26,z6]),(1,[z1,z599,z4,z5,z6]),(0,[z1,z2,z362,z64,z5,z6]),(0,[z1,z999,z2,z9,z5,z6])],[(0,[z1,z2,z1000,z9,z5,z6]),(0,[z1,z9,z33,z18,z5,z6]),(0,[z1,z2,z9,z1001,z5,z6]),(0,[z1,z2,z3,z9,z461,z46]),(0,[z1,z2,z1002,z9,z5,z6])],[(0,[z1,z2,z1003,z9,z5,z6]),(0,[z1,z2,z3,z9,z6,z1004]),(0,[z140,z2,z3,z122,z5,z6]),(0,[z21,z82,z2,z9,z17,z6]),(0,[z146,z2,z3,z64,z5,z75]),(0,[z1,z34,z2,z9,z136,z6]),(0,[z120,z1,z64,z5,z69,z6]),(0,[z1,z2,z9,z5,z1005,z6])],[(0,[z1,z2,z1006,z9,z5,z6]),(0,[z1,z465,z3,z4,z5,z6]),(0,[z1,z2,z9,z5,z1007,z6]),(0,[z14,z1,z2,z3,z9,z295])],[(0,[z1,z2,z1008,z9,z5,z6]),(0,[z1,z1009,z2,z9,z5,z6]),(0,[z1,z2,z1010,z9,z5,z6]),(0,[z1,z2,z9,z1011,z5,z6]),(0,[z1,z201,z3,z64,z53,z6]),(0,[z1,z2,z9,z5,z6,z1012]),(0,[z109,z2,z9,z682,z5,z6])],[(0,[z140,z1,z2,z286,z5,z6]),(0,[z1,z2,z9,z5,z69,z343]),(0,[z1,z193,z11,z2,z5,z78]),(1,[z1,z2,z3,z5,z951]),(0,[z14,z1,z548,z2,z3,z6])],[(0,[z1,z11,z2,z9,z5,z28]),(0,[z1,z2,z3,z1013,z5,z6]),(0,[z74,z1,z2,z9,z33,z5]),(0,[z1,z2,z9,z5,z1014,z6])],[(0,[z1,z2,z9,z5,z1015,z6]),(0,[z1,z2,z9,z5,z6,z1016]),(0,[z1,z705,z3,z4,z5,z6])],[(0,[z260,z2,z456,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z1017]),(0,[z1,z2,z3,z1018,z5,z6]),(0,[z1,z2,z423,z4,z5,z6]),(0,[z1,z2,z1019,z9,z5,z6]),(0,[z1,z2,z3,z9,z600,z6])]],
   [[(0,[z1,z2,z9,z5,z1020,z6])],[(0,[z119,z2,z3,z9,z5,z280]),(0,[z1,z2,z9,z1021,z5,z6]),(0,[z1,z2,z8,z9,z5,z67]),(0,[z1,z3,z4,z5,z6,z444]),(0,[z1,z2,z271,z9,z600,z6]),(1,[z1,z2,z9,z5,z897])],[(0,[z1,z2,z3,z9,z5,z1022]),(0,[z1,z2,z9,z5,z1023,z6]),(0,[z1,z2,z1024,z16,z5,z6]),(0,[z1,z2,z9,z5,z1025,z6]),(0,[z1,z1026,z2,z9,z5,z6]),(0,[z1,z89,z3,z9,z600,z48])],[(0,[z1,z1027,z2,z9,z5,z6]),(0,[z1,z2,z3,z1028,z5,z6]),(0,[z1,z2,z24,z794,z5,z6]),(0,[z1,z602,z11,z2,z9,z6]),(0,[z1,z2,z9,z931,z69,z6])],[(0,[z1,z2,z9,z5,z6,z1029]),(0,[z1,z3,z9,z449,z6,z512]),(0,[z1,z2,z4,z5,z6,z208]),(0,[z1,z30,z9,z5,z26,z6]),(0,[z1,z1030,z2,z9,z5,z6]),(0,[z1,z2,z9,z369,z46,z6])],[(0,[z1,z16,z863,z9,z5,z6]),(0,[z1,z2,z16,z391,z5,z6]),(0,[z1,z2,z3,z9,z1031,z6]),(0,[z1,z2,z127,z620,z5,z6]),(0,[z1,z338,z2,z3,z5,z78]),(0,[z1,z2,z3,z64,z5,z142]),(0,[z1,z2,z3,z5,z6,z1032]),(0,[z1,z2,z998,z9,z5,z6]),(0,[z1,z2,z9,z5,z1033,z67]),(0,[z1,z2,z3,z5,z6,z1034]),(0,[z1,z63,z2,z3,z328,z6])],[(0,[z2,z938,z3,z9,z5,z6]),(0,[z1,z2,z475,z33,z5,z6]),(0,[z1,z2,z3,z9,z1035,z6]),(0,[z1,z49,z16,z4,z5,z6]),(0,[z1,z2,z1036,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z1037])],[(0,[z1,z2,z3,z64,z5,z125]),(0,[z1,z2,z9,z5,z425,z6]),(0,[z1,z16,z176,z9,z5,z6]),(0,[z1,z2,z9,z1038,z5,z6]),(0,[z1,z310,z63,z2,z3,z9]),(0,[z1,z193,z2,z3,z5,z78]),(0,[z1,z2,z1039,z9,z5,z6])],[(0,[z1,z2,z1040,z3,z5,z6]),(0,[z1,z1041,z2,z3,z5,z6]),(0,[z1,z130,z2,z4,z5,z6]),(0,[z1,z2,z1042,z9,z5,z6])],[(0,[z1,z160,z9,z5,z69,z6]),(0,[z1,z2,z1043,z9,z5,z6])],[(0,[z233,z2,z1044,z9,z5,z6]),(0,[z1,z82,z2,z183,z5,z6]),(1,[z2,z3,z9,z5,z815]),(0,[z1,z441,z16,z9,z5,z6]),(0,[z1,z422,z2,z3,z453,z6]),(0,[z1,z2,z981,z4,z5,z6]),(0,[z120,z1,z153,z64,z5,z6]),(0,[z1,z201,z3,z9,z53,z6]),(1,[z1,z193,z602,z2,z3])],[(0,[z22,z1,z130,z2,z9,z6]),(0,[z1,z2,z8,z9,z1045,z6]),(0,[z1,z82,z2,z4,z33,z6]),(0,[z534,z2,z9,z5,z264,z6]),(0,[z1,z602,z2,z3,z19,z9])],[(0,[z1,z2,z9,z5,z1046,z6]),(0,[z1,z2,z9,z1047,z5,z6]),(0,[z22,z11,z2,z9,z57,z6])],[(0,[z1,z455,z2,z9,z5,z6]),(0,[z1,z2,z9,z1048,z5,z6]),(0,[z1,z246,z2,z8,z5,z6]),(0,[z1,z465,z9,z4,z5,z6]),(0,[z1,z2,z1049,z9,z5,z6])],[(0,[z1,z2,z1050,z9,z5,z6]),(0,[z1,z3,z183,z18,z5,z6]),(0,[z1,z340,z2,z33,z5,z6]),(0,[z1,z1051,z2,z9,z5,z6]),(0,[z1,z130,z2,z9,z53,z6]),(0,[z1,z2,z9,z5,z797,z6]),(0,[z1,z1052,z2,z9,z5,z6]),(0,[z14,z1,z82,z2,z9,z149]),(0,[z1,z602,z2,z3,z9,z6])],[(0,[z1,z2,z23,z117,z5,z6]),(0,[z1,z2,z4,z1053,z5,z6]),(0,[z1,z2,z3,z9,z5,z1054])]],
   [[],[(0,[z1,z11,z2,z9,z5,z211])],[(0,[z1,z159,z8,z9,z5,z6]),(0,[z1,z1055,z2,z9,z5,z6]),(0,[z1,z193,z2,z362,z5,z78])],[(0,[z1,z2,z68,z64,z5,z6])],[(0,[z1,z1056,z2,z9,z5,z6]),(0,[z1,z1057,z2,z8,z9,z5]),(0,[z1,z11,z64,z4,z5,z6]),(0,[z1,z11,z2,z546,z9,z5]),(0,[z1,z2,z9,z5,z6,z1058]),(0,[z1,z2,z3,z9,z5,z1059]),(0,[z1,z2,z3,z9,z5,z142]),(0,[z1,z2,z3,z9,z5,z951])],[(0,[z1,z2,z1060,z3,z5,z6]),(0,[z1,z2,z16,z64,z5,z6]),(0,[z521,z2,z43,z9,z5,z6]),(0,[z1,z11,z2,z9,z6,z77]),(0,[z1,z193,z2,z3,z5,z951]),(0,[z1,z1061,z2,z9,z5,z6]),(0,[z1,z2,z1062,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z125]),(0,[z1,z2,z3,z4,z5,z508]),(0,[z1,z2,z599,z64,z5,z6]),(0,[z1,z310,z2,z3,z64,z5]),(0,[z1,z63,z2,z143,z58,z6])],[(0,[z1,z1063,z2,z9,z5,z6]),(0,[z1,z3,z5,z1064,z449,z6]),(0,[z1,z82,z2,z9,z136,z6]),(0,[z1,z82,z2,z64,z5,z6]),(0,[z1,z2,z302,z5,z69,z6]),(0,[z1,z2,z9,z33,z6,z77])],[(0,[z1,z2,z1065,z9,z5,z6]),(0,[z1,z1066,z2,z9,z5,z6]),(0,[z1,z30,z9,z273,z105,z6])],[(0,[z1,z2,z1067,z9,z5,z6]),(0,[z1,z2,z1068,z9,z5,z6]),(0,[z1,z2,z1069,z9,z5,z6]),(0,[z1,z2,z64,z5,z389,z6]),(0,[z1,z2,z3,z1070,z5,z6]),(0,[z1,z2,z3,z732,z5,z6]),(0,[z1,z2,z9,z245,z84,z6]),(0,[z1,z2,z1071,z9,z5,z6]),(0,[z1,z602,z2,z362,z9,z6])],[(0,[z1,z2,z134,z9,z5,z125]),(0,[z1,z2,z359,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z1072]),(0,[z1,z3,z9,z5,z1073,z6]),(0,[z1,z2,z8,z302,z5,z6]),(0,[z1,z2,z4,z245,z5,z6]),(0,[z1,z2,z3,z9,z544,z6]),(0,[z1,z201,z3,z210,z53,z6]),(0,[z1,z2,z9,z5,z343,z6])],[(0,[z1,z2,z9,z5,z69,z28]),(0,[z1,z2,z3,z9,z1074,z6]),(0,[z98,z2,z358,z3,z5,z6]),(0,[z1,z2,z1075,z9,z5,z6]),(0,[z140,z2,z85,z3,z5,z6]),(0,[z1,z2,z3,z1076,z5,z6]),(0,[z2,z3,z9,z5,z6,z1077]),(0,[z1,z2,z9,z5,z212,z6]),(0,[z1,z1078,z11,z2,z5,z6])],[(0,[z1,z2,z3,z9,z265,z6]),(0,[z52,z126,z16,z9,z5,z6]),(0,[z1,z82,z2,z9,z433,z6]),(0,[z1,z2,z1079,z9,z5,z6])],[(0,[z1,z2,z3,z1080,z5,z6]),(0,[z1,z1081,z3,z9,z5,z6]),(0,[z1,z2,z984,z9,z5,z508]),(0,[z1,z104,z599,z9,z5,z6]),(0,[z1,z2,z16,z9,z45,z46]),(0,[z1,z2,z1082,z9,z5,z6]),(0,[z1,z89,z3,z9,z544,z48]),(0,[z1,z82,z2,z9,z152,z6])],[(0,[z1,z82,z2,z475,z5,z6]),(0,[z1,z2,z9,z33,z234,z6]),(0,[z1,z2,z3,z94,z958,z6])],[(0,[z1,z2,z1083,z9,z5,z6]),(0,[z1,z2,z3,z9,z45,z388]),(0,[z1,z2,z202,z195,z5,z6]),(0,[z1,z2,z3,z64,z6,z77]),(0,[z1,z2,z630,z64,z5,z6])]],
   [[(0,[z1,z2,z3,z1084,z5,z6]),(0,[z98,z2,z3,z99,z5,z6]),(0,[z1,z1085,z2,z9,z5,z6]),(0,[z1,z3,z64,z5,z449,z6]),(0,[z120,z1,z64,z33,z5,z6]),(0,[z1,z2,z3,z1086,z5,z6]),(0,[z1,z2,z9,z5,z1087,z6])],[(0,[z1,z1088,z2,z9,z5,z6]),(0,[z1,z2,z16,z112,z5,z6]),(0,[z1,z2,z4,z5,z6,z254]),(0,[z1,z2,z9,z1089,z5,z6])],[(0,[z1,z2,z3,z1090,z5,z6]),(0,[z1,z2,z3,z9,z5,z1091]),(0,[z1,z2,z9,z5,z6,z1092]),(0,[z1,z2,z107,z44,z5,z6])],[(0,[z1,z703,z11,z2,z9,z5]),(0,[z1,z550,z8,z9,z5,z6]),(0,[z1,z1093,z3,z9,z5,z6]),(0,[z1,z82,z2,z112,z5,z6]),(0,[z1,z11,z12,z4,z5,z6]),(0,[z1,z1094,z2,z9,z5,z6]),(0,[z1,z2,z87,z64,z5,z6]),(0,[z1,z1095,z2,z9,z5,z6]),(0,[z1,z1096,z2,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z1097])],[(0,[z1,z2,z16,z9,z5,z6]),(0,[z1,z2,z170,z9,z5,z28]),(0,[z1,z2,z8,z173,z5,z6]),(0,[z1,z2,z64,z5,z1007,z6]),(0,[z1,z2,z3,z210,z5,z142]),(0,[z1,z115,z9,z5,z69,z113]),(0,[z1,z1098,z3,z9,z5,z6])],[(0,[z1,z2,z3,z5,z6,z742]),(0,[z1,z115,z8,z9,z5,z113]),(0,[z1,z63,z2,z16,z58,z6]),(0,[z1,z2,z64,z5,z6,z1012]),(0,[z1,z11,z2,z9,z5,z67]),(0,[z1,z2,z3,z1099,z5,z6])],[(0,[z1,z2,z1100,z9,z5,z6]),(0,[z1,z82,z2,z166,z5,z6]),(0,[z1,z1101,z2,z9,z5,z6]),(0,[z146,z2,z3,z9,z5,z815]),(0,[z1,z246,z2,z5,z425,z6]),(0,[z1,z2,z9,z5,z6,z1102]),(0,[z1,z2,z1103,z3,z5,z6]),(0,[z1,z3,z9,z832,z105,z6]),(0,[z1,z3,z9,z5,z48,z731]),(0,[z1,z1078,z2,z3,z5,z6])],[(0,[z1,z2,z3,z9,z5,z1104]),(0,[z1,z455,z2,z4,z5,z6]),(0,[z1,z2,z1105,z9,z5,z6]),(0,[z1,z3,z4,z5,z572,z6]),(0,[z1,z599,z9,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z1106]),(0,[z1,z1107,z2,z9,z5,z6]),(0,[z1,z2,z399,z297,z5,z6]),(1,[z1,z310,z63,z2,z3])],[(0,[z98,z2,z255,z99,z5,z6]),(0,[z1,z2,z8,z183,z5,z6]),(0,[z14,z1,z2,z3,z9,z133]),(0,[z1,z2,z143,z9,z5,z6])],[(0,[z1,z2,z3,z209,z5,z6]),(0,[z1,z2,z3,z9,z5,z1108]),(0,[z1,z2,z23,z353,z5,z6]),(0,[z1,z1109,z2,z9,z5,z6])],[(0,[z1,z2,z1110,z9,z5,z6]),(0,[z1,z2,z3,z9,z6,z1111]),(0,[z1,z160,z11,z9,z5,z6]),(0,[z1,z318,z2,z64,z5,z6]),(0,[z1,z961,z3,z9,z5,z6])],[(0,[z1,z160,z3,z183,z5,z6]),(0,[z1,z2,z3,z9,z1112,z6]),(0,[z1,z326,z599,z9,z5,z6])],[(0,[z1,z1113,z2,z3,z5,z6]),(0,[z1,z2,z3,z1114,z5,z6]),(0,[z1,z340,z2,z3,z5,z508]),(0,[z1,z2,z9,z69,z6,z512]),(0,[z1,z1115,z2,z3,z64,z6]),(0,[z1,z30,z465,z9,z5,z6]),(0,[z1,z1116,z2,z9,z5,z6]),(0,[z1,z2,z9,z33,z795,z6]),(0,[z1,z2,z3,z9,z753,z149])],[(0,[z1,z2,z3,z296,z5,z6]),(0,[z1,z2,z3,z1117,z5,z6]),(0,[z1,z104,z8,z64,z5,z6])],[(0,[z1,z2,z23,z510,z5,z6]),(0,[z1,z2,z1118,z9,z5,z6]),(0,[z1,z532,z16,z9,z5,z6]),(0,[z1,z2,z1119,z9,z5,z6]),(0,[z1,z2,z630,z9,z5,z6])],[(0,[z0,z39,z3,z9,z5,z125]),(0,[z1,z2,z3,z1120,z5,z6]),(0,[z1,z2,z3,z995,z5,z6]),(0,[z1,z1121,z2,z8,z9,z5]),(0,[z1,z2,z1122,z9,z5,z6]),(0,[z1,z2,z1123,z9,z5,z6])]],
   [[(0,[z1,z2,z3,z1124,z5,z6]),(0,[z1,z160,z3,z9,z105,z6]),(0,[z1,z160,z9,z33,z5,z6]),(0,[z1,z2,z3,z1125,z5,z6]),(0,[z1126,z2,z3,z9,z5,z6]),(0,[z1,z2,z3,z1127,z5,z6]),(0,[z1,z2,z24,z5,z609,z6])],[(0,[z1,z2,z3,z9,z1128,z6]),(0,[z1,z2,z64,z5,z425,z6]),(0,[z1,z11,z2,z92,z5,z6]),(0,[z1,z115,z599,z9,z5,z6]),(0,[z1,z193,z2,z5,z69,z78])],[(0,[z1,z310,z2,z8,z9,z5]),(0,[z1,z115,z9,z5,z263,z113])],[(0,[z1,z1129,z2,z9,z5,z6]),(0,[z1,z2,z3,z1130,z5,z6])],[(0,[z1,z160,z317,z9,z5,z6]),(0,[z1,z2,z359,z4,z5,z6]),(0,[z1,z2,z16,z210,z5,z6]),(0,[z1,z2,z3,z4,z544,z6]),(0,[z305,z2,z3,z303,z5,z6]),(0,[z1,z2,z3,z9,z53,z142])],[(0,[z0,z39,z3,z9,z265,z6]),(0,[z233,z2,z358,z9,z5,z6]),(0,[z74,z1,z82,z2,z9,z5]),(0,[z1,z2,z3,z9,z5,z1131]),(0,[z1,z201,z276,z9,z53,z6]),(0,[z1,z631,z3,z9,z5,z113])],[(0,[z1,z2,z3,z4,z265,z6]),(0,[z1,z2,z475,z23,z5,z6]),(0,[z1,z310,z2,z9,z33,z5])],[(0,[z1,z2,z9,z5,z6,z1132]),(0,[z1,z82,z2,z4,z152,z6]),(0,[z1,z2,z1082,z4,z5,z6]),(0,[z1,z11,z2,z64,z5,z155])],[(0,[z1133,z1,z2,z3,z9,z6]),(0,[z1,z593,z3,z9,z53,z6]),(0,[z1,z2,z8,z9,z1134,z5]),(0,[z1,z2,z1135,z9,z5,z6]),(0,[z1,z2,z3,z804,z5,z6])],[(0,[z1,z3,z9,z5,z6,z1136]),(0,[z1,z9,z5,z1137,z449,z6]),(0,[z300,z2,z456,z9,z5,z6]),(0,[z1,z30,z31,z9,z105,z6])],[(0,[z1,z571,z16,z9,z5,z6])],[(0,[z1,z2,z3,z485,z5,z6]),(0,[z1,z2,z216,z44,z5,z6]),(0,[z1,z2,z9,z1138,z5,z6])],[(0,[z21,z2,z9,z214,z17,z6]),(0,[z1,z2,z31,z9,z5,z6]),(0,[z1,z34,z2,z64,z5,z6]),(0,[z1,z2,z3,z5,z6,z1139]),(0,[z1,z2,z3,z9,z1140,z6]),(0,[z1,z2,z9,z5,z6,z1141]),(0,[z1,z2,z392,z44,z5,z6])],[(0,[z1,z2,z3,z9,z5,z1142]),(0,[z146,z37,z2,z3,z9,z75]),(0,[z1,z2,z3,z9,z1143,z6]),(0,[z1,z11,z2,z9,z5,z133]),(0,[z1,z102,z2,z241,z5,z6]),(0,[z1,z2,z9,z45,z5,z60]),(0,[z1,z2,z1144,z9,z5,z6])],[(0,[z1,z455,z2,z5,z448,z6]),(0,[z1,z2,z3,z1145,z5,z6]),(0,[z228,z1,z2,z64,z5,z6]),(0,[z1,z2,z302,z33,z5,z6])],[(0,[z1,z2,z197,z64,z5,z6]),(0,[z1,z82,z2,z9,z162,z6]),(0,[z1,z82,z9,z5,z449,z6]),(0,[z1,z54,z8,z4,z5,z6]),(0,[z1,z2,z592,z64,z5,z6]),(0,[z1,z2,z276,z9,z5,z142]),(0,[z1,z82,z2,z9,z6,z489]),(0,[z1,z2,z3,z15,z94,z6]),(0,[z1,z2,z1146,z9,z5,z6])]],
   [[(0,[z1,z2,z3,z9,z5,z1147]),(0,[z1,z2,z148,z166,z5,z6]),(0,[z1,z2,z3,z5,z71,z381]),(0,[z1,z2,z9,z1148,z5,z6]),(0,[z740,z2,z3,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z1149]),(0,[z1,z2,z9,z245,z46,z6])],[(0,[z2,z139,z1044,z9,z5,z6]),(0,[z1,z2,z1150,z9,z5,z6]),(0,[z1,z9,z1151,z18,z5,z6]),(0,[z1,z8,z9,z5,z449,z6]),(0,[z120,z1,z3,z64,z5,z6]),(0,[z1,z2,z4,z5,z6,z311]),(0,[z1,z602,z2,z3,z4,z6]),(0,[z1,z2,z9,z1152,z5,z6]),(0,[z1,z63,z2,z3,z958,z6])],[(0,[z0,z39,z3,z209,z5,z6]),(0,[z1,z2,z9,z33,z5,z28]),(0,[z1,z2,z3,z1153,z5,z6]),(0,[z1,z2,z143,z4,z5,z6]),(1,[z1,z3,z9,z832,z6]),(0,[z1,z115,z3,z173,z5,z113])],[(0,[z1,z11,z2,z190,z5,z6]),(0,[z1,z159,z1154,z9,z5,z6]),(0,[z1,z82,z2,z9,z645,z6]),(1,[z1,z2,z9,z931,z6]),(0,[z1,z2,z9,z5,z69,z67]),(0,[z1,z2,z1155,z9,z5,z6])],[(0,[z1,z2,z8,z166,z5,z6]),(0,[z1,z2,z9,z5,z1156,z6]),(0,[z1,z2,z1157,z9,z5,z6]),(0,[z37,z119,z1,z2,z3,z9]),(0,[z1,z65,z2,z9,z5,z172]),(0,[z1,z2,z64,z5,z343,z6])],[(0,[z1,z3,z9,z18,z5,z6]),(0,[z1,z1158,z3,z9,z5,z6]),(0,[z1,z2,z64,z5,z212,z6]),(0,[z1,z11,z2,z90,z5,z6])],[(0,[z0,z39,z3,z296,z5,z6]),(0,[z1,z2,z1159,z9,z5,z6]),(0,[z1,z11,z2,z9,z5,z155])],[(0,[z1,z82,z2,z145,z5,z6]),(0,[z1160,z1,z2,z3,z9,z5]),(0,[z1,z2,z1161,z9,z5,z6]),(0,[z1,z2,z3,z1162,z5,z6]),(0,[z1,z2,z1163,z9,z5,z6]),(0,[z1,z11,z2,z9,z5,z156]),(0,[z1,z2,z24,z5,z6,z118]),(0,[z1,z2,z1164,z9,z5,z6])],[(0,[z1,z2,z3,z1165,z5,z6]),(0,[z1,z2,z9,z5,z1166,z6]),(0,[z1,z11,z2,z173,z5,z6]),(0,[z228,z1,z2,z9,z5,z60]),(0,[z1,z2,z9,z5,z1167,z6]),(0,[z1,z193,z2,z5,z254,z78])],[(0,[z1,z2,z9,z5,z1168,z28]),(0,[z1,z246,z82,z2,z5,z6]),(0,[z1,z480,z16,z9,z5,z6]),(0,[z1,z2,z1169,z9,z5,z6]),(0,[z1,z2,z9,z1170,z5,z6]),(0,[z1,z2,z362,z9,z5,z6]),(0,[z1,z602,z2,z9,z69,z6]),(0,[z1,z2,z9,z5,z6,z1171])],[(0,[z1,z2,z3,z64,z5,z28]),(0,[z1,z2,z188,z64,z5,z6]),(0,[z1,z2,z1172,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z263]),(0,[z1126,z2,z3,z4,z5,z6]),(0,[z1,z82,z2,z391,z5,z6])],[(0,[z146,z2,z3,z9,z5,z75]),(0,[z1,z2,z127,z24,z5,z6]),(0,[z1,z2,z509,z5,z69,z6]),(0,[z1,z115,z9,z33,z5,z113]),(0,[z1,z2,z1173,z9,z5,z6]),(0,[z1,z2,z3,z19,z5,z71])],[(0,[z126,z938,z3,z9,z5,z6]),(0,[z1,z2,z3,z1174,z5,z6]),(0,[z1,z7,z2,z9,z5,z155]),(0,[z1,z65,z2,z9,z5,z363]),(0,[z184,z2,z3,z240,z5,z6]),(0,[z1,z533,z2,z9,z5,z69]),(0,[z1,z2,z9,z5,z69,z223])],[(0,[z1,z63,z2,z3,z519,z6]),(0,[z1,z1175,z2,z3,z5,z6])],[(0,[z1,z2,z1176,z9,z5,z6]),(0,[z1,z2,z197,z9,z5,z6]),(0,[z1,z2,z23,z371,z5,z6]),(0,[z248,z2,z3,z9,z5,z280])],[(0,[z1,z2,z1177,z9,z5,z6]),(0,[z1,z2,z16,z9,z6,z512])]],
   [[(0,[z1,z2,z9,z1178,z5,z6]),(0,[z1,z2,z3,z614,z5,z6]),(0,[z1,z504,z2,z213,z5,z6])],[(0,[z52,z126,z188,z9,z5,z6]),(0,[z52,z1,z8,z4,z5,z6]),(0,[z1,z1179,z2,z9,z5,z6]),(0,[z1,z1180,z2,z3,z5,z6]),(0,[z22,z2,z9,z33,z57,z6]),(0,[z1,z2,z3,z1181,z5,z6])],[(0,[z1,z759,z2,z9,z5,z125]),(0,[z1,z2,z3,z882,z5,z6]),(0,[z1,z30,z72,z9,z105,z6])],[(0,[z1,z2,z1182,z9,z5,z6]),(0,[z1,z2,z64,z5,z144,z6]),(0,[z1,z11,z2,z1183,z5,z6]),(0,[z1,z2,z3,z962,z5,z6])],[(0,[z52,z126,z3,z190,z5,z6]),(0,[z1,z400,z8,z9,z5,z6]),(0,[z2,z3,z122,z767,z5,z6]),(0,[z1,z159,z9,z5,z69,z6]),(0,[z407,z1,z9,z5,z26,z6]),(0,[z1,z843,z2,z9,z5,z6])],[(0,[z1,z3,z9,z53,z265,z6]),(0,[z1,z2,z475,z16,z5,z6]),(0,[z1,z2,z3,z1184,z5,z6]),(0,[z119,z2,z3,z9,z5,z815]),(0,[z1,z89,z8,z4,z5,z6]),(0,[z120,z1,z465,z9,z5,z6]),(0,[z1,z11,z201,z9,z53,z6])],[(0,[z1,z2,z3,z9,z1185,z6]),(0,[z1,z2,z1186,z9,z5,z6]),(0,[z1,z2,z3,z5,z6,z1187]),(0,[z1,z2,z1188,z9,z5,z6]),(0,[z1,z65,z2,z64,z5,z6]),(0,[z341,z2,z3,z488,z5,z6]),(0,[z1,z2,z31,z4,z5,z6]),(0,[z1,z2,z390,z9,z5,z67]),(0,[z1189,z1,z2,z9,z5,z6])],[(0,[z1,z2,z9,z5,z69,z375]),(0,[z1,z1190,z2,z3,z5,z6]),(0,[z1,z2,z9,z5,z1191,z6]),(0,[z1,z49,z16,z485,z5,z6]),(0,[z1,z2,z3,z509,z5,z6]),(0,[z1,z2,z9,z1192,z5,z6])],[(0,[z1,z2,z3,z9,z129,z125]),(0,[z1,z938,z3,z9,z5,z6]),(0,[z1,z2,z9,z1193,z5,z6]),(0,[z1,z2,z9,z1151,z5,z6]),(0,[z1,z2,z16,z5,z6,z356]),(0,[z1,z2,z3,z1194,z5,z6]),(0,[z1,z193,z2,z33,z5,z78])],[(0,[z1,z2,z188,z166,z5,z6]),(0,[z1,z1195,z2,z9,z5,z6]),(0,[z22,z2,z3,z64,z57,z6]),(0,[z1,z953,z2,z3,z4,z6]),(0,[z1,z11,z2,z9,z5,z91])],[(0,[z21,z2,z8,z9,z17,z6]),(0,[z74,z1,z2,z3,z9,z53]),(0,[z1,z2,z1196,z9,z5,z6]),(0,[z1,z2,z9,z1197,z5,z6]),(0,[z579,z284,z2,z9,z5,z6])],[(0,[z1,z2,z1198,z9,z5,z6]),(0,[z1,z7,z2,z9,z5,z149]),(0,[z120,z1,z3,z800,z5,z6]),(0,[z1,z9,z5,z48,z6,z208]),(0,[z1,z2,z9,z33,z5,z91]),(0,[z1,z310,z63,z2,z3,z5])],[(0,[z1,z2,z3,z4,z600,z6])],[(0,[z21,z160,z3,z9,z17,z6]),(0,[z1,z340,z2,z16,z5,z6]),(0,[z1,z2,z1199,z9,z5,z6]),(0,[z1,z2,z1200,z9,z5,z6])],[(0,[z1,z1201,z2,z9,z5,z6]),(0,[z1,z2,z1202,z9,z5,z6]),(0,[z119,z2,z3,z4,z5,z280])],[(0,[z1,z2,z3,z1203,z5,z6]),(0,[z1,z941,z3,z5,z449,z6]),(0,[z1,z495,z3,z9,z5,z48]),(0,[z1,z3,z4,z5,z6,z627]),(0,[z1,z1204,z3,z9,z5,z6]),(0,[z1,z82,z2,z749,z5,z6]),(0,[z1,z822,z2,z3,z5,z6]),(0,[z1,z548,z11,z2,z5,z6])]],
   [[(0,[z1,z2,z1205,z3,z5,z6]),(0,[z1,z2,z9,z33,z467,z6]),(0,[z1,z2,z3,z1206,z5,z6]),(0,[z1,z30,z9,z105,z69,z6])],[(0,[z1,z2,z1207,z3,z5,z6]),(0,[z1,z2,z1208,z9,z5,z6])],[(0,[z1,z11,z89,z9,z5,z48]),(0,[z238,z114,z2,z9,z5,z6]),(0,[z1,z82,z2,z9,z45,z46]),(0,[z1,z2,z3,z1209,z5,z6]),(0,[z1,z11,z2,z9,z5,z199])],[(1,[z938,z3,z9,z5,z6]),(0,[z1,z2,z231,z64,z5,z6]),(0,[z1,z2,z9,z5,z6,z1210]),(0,[z1,z2,z9,z1211,z5,z6])],[(0,[z1,z2,z3,z1212,z5,z6]),(0,[z1,z2,z3,z5,z1213,z6]),(0,[z1,z2,z3,z1214,z5,z6]),(0,[z1,z30,z16,z9,z105,z6]),(0,[z1,z193,z2,z16,z5,z78])],[(0,[z1,z115,z3,z9,z5,z28]),(0,[z233,z2,z121,z64,z5,z6]),(0,[z1,z2,z1215,z9,z5,z6]),(0,[z1,z1216,z2,z3,z9,z5]),(0,[z146,z2,z3,z4,z5,z75]),(0,[z1,z65,z2,z9,z5,z6]),(0,[z1,z2,z68,z9,z5,z6]),(0,[z1,z7,z2,z9,z5,z191]),(0,[z1,z2,z9,z1217,z5,z6])],[(0,[z1,z2,z16,z9,z129,z6]),(0,[z1,z2,z3,z1218,z5,z6]),(0,[z1,z1219,z2,z9,z5,z6]),(0,[z1,z63,z2,z58,z69,z6])],[(0,[z1,z2,z9,z5,z1220,z6]),(0,[z1,z159,z3,z9,z5,z113]),(0,[z1,z2,z92,z5,z69,z6]),(0,[z1,z542,z8,z9,z5,z6]),(0,[z1,z201,z3,z4,z53,z6]),(0,[z1,z2,z9,z5,z6,z1221])],[(0,[z1,z2,z1222,z9,z5,z6]),(0,[z1,z1223,z2,z9,z5,z6]),(0,[z1,z2,z8,z391,z5,z6]),(0,[z1,z2,z599,z9,z5,z6]),(0,[z1,z2,z1224,z9,z5,z6]),(0,[z1,z2,z1225,z9,z5,z6])],[(0,[z1,z82,z2,z9,z5,z6]),(0,[z1,z2,z3,z848,z5,z6]),(0,[z1,z310,z2,z3,z94,z5])],[(0,[z1,z2,z3,z1226,z9,z6]),(0,[z1,z89,z16,z9,z5,z48]),(0,[z1,z2,z9,z33,z5,z67]),(0,[z1,z2,z9,z5,z954,z142]),(0,[z1,z548,z2,z3,z5,z6])],[(0,[z1,z2,z3,z209,z129,z6]),(0,[z260,z2,z514,z9,z5,z6]),(0,[z1,z2,z1227,z9,z5,z6]),(0,[z1,z2,z1228,z9,z5,z6])],[(0,[z1,z2,z1229,z9,z5,z6]),(0,[z1,z2,z3,z448,z6,z512])],[(0,[z476,z2,z121,z9,z5,z6]),(0,[z1,z2,z854,z9,z5,z6]),(0,[z1,z318,z2,z5,z6,z356])],[(0,[z1,z2,z1230,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z1231]),(0,[z1,z2,z9,z5,z343,z75]),(0,[z1,z2,z3,z9,z1232,z6]),(0,[z1,z2,z3,z9,z6,z1233]),(0,[z1,z2,z3,z167,z544,z6]),(0,[z1,z310,z82,z2,z9,z5]),(0,[z1,z2,z87,z9,z45,z46])],[(0,[z1,z2,z3,z296,z129,z6]),(0,[z0,z11,z39,z9,z5,z6]),(0,[z1,z2,z1234,z9,z5,z6]),(0,[z1,z3,z64,z18,z5,z6])]],
   [[(0,[z1,z2,z1235,z9,z5,z6]),(0,[z1,z2,z3,z1236,z5,z6])],[(0,[z1,z2,z9,z1237,z5,z6]),(0,[z1,z2,z3,z4,z5,z142]),(0,[z1,z2,z1238,z9,z5,z6]),(0,[z1,z982,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z6,z77])],[(0,[z1,z2,z1239,z8,z9,z6]),(0,[z1,z2,z3,z64,z5,z67]),(0,[z1,z2,z509,z33,z5,z6]),(0,[z298,z1,z2,z9,z5,z343]),(0,[z1,z310,z63,z2,z3,z6]),(0,[z1,z2,z3,z5,z6,z951])],[(0,[z1,z2,z3,z4,z5,z125]),(0,[z1,z2,z3,z9,z5,z1240]),(0,[z1,z2,z3,z9,z6,z895]),(0,[z1241,z1,z2,z3,z9,z5])],[(0,[z1,z2,z148,z64,z5,z6]),(0,[z1,z2,z9,z5,z1242,z6]),(0,[z260,z2,z139,z64,z5,z6]),(0,[z1,z160,z3,z1243,z5,z6]),(0,[z14,z447,z1,z2,z3,z9]),(0,[z1,z2,z9,z5,z1244,z6]),(0,[z1,z2,z64,z5,z6,z263]),(0,[z1,z2,z9,z5,z1245,z6])],[(0,[z1,z2,z3,z9,z5,z1246]),(0,[z98,z477,z2,z3,z5,z6]),(0,[z1,z159,z11,z9,z5,z6]),(0,[z1,z470,z16,z9,z5,z6]),(0,[z1,z2,z87,z9,z5,z6])],[(0,[z52,z82,z126,z9,z5,z6]),(0,[z1,z54,z247,z4,z5,z6]),(0,[z1,z1030,z2,z9,z600,z6])],[(0,[z119,z2,z3,z9,z5,z657]),(0,[z1,z465,z16,z9,z5,z6]),(0,[z1,z2,z154,z64,z5,z6]),(0,[z1,z501,z2,z5,z609,z6])],[(0,[z1,z2,z3,z9,z979,z6]),(0,[z1247,z37,z1,z2,z9,z6]),(0,[z1,z2,z8,z64,z5,z6]),(0,[z1,z2,z419,z9,z5,z69]),(0,[z1,z2,z9,z420,z5,z69])],[(0,[z233,z114,z2,z9,z5,z6]),(0,[z1,z2,z1248,z9,z5,z6]),(0,[z1,z2,z9,z5,z1249,z6]),(0,[z1,z2,z8,z9,z5,z1250]),(0,[z1,z82,z2,z210,z5,z6]),(0,[z1,z2,z9,z462,z5,z6])],[(0,[z1,z2,z1251,z9,z5,z6]),(0,[z1,z2,z3,z9,z45,z469])],[(0,[z1,z2,z1252,z9,z5,z6]),(0,[z52,z126,z148,z9,z5,z6]),(0,[z1,z2,z1253,z3,z5,z6]),(0,[z244,z2,z121,z9,z5,z6]),(0,[z98,z1,z2,z286,z5,z6]),(0,[z21,z2,z3,z183,z17,z6]),(0,[z1,z160,z3,z64,z5,z6]),(0,[z1,z2,z1254,z9,z5,z6]),(0,[z1,z159,z9,z33,z5,z6]),(0,[z1,z2,z419,z9,z5,z389]),(0,[z1,z2,z1255,z9,z5,z6]),(0,[z1,z2,z1256,z5,z69,z6])],[(0,[z1,z2,z9,z1257,z5,z6]),(0,[z146,z2,z3,z5,z448,z75]),(0,[z1,z2,z4,z5,z389,z6]),(0,[z1,z634,z8,z9,z5,z6]),(0,[z1,z318,z2,z9,z5,z6])],[(0,[z137,z2,z121,z9,z5,z6]),(0,[z1,z30,z82,z9,z105,z6])],[(0,[z1,z2,z9,z1258,z5,z6]),(0,[z21,z11,z2,z9,z17,z6]),(0,[z1,z2,z9,z136,z5,z6]),(0,[z1,z2,z3,z1259,z5,z6]),(0,[z1,z2,z1260,z9,z5,z6])],[(0,[z52,z126,z8,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z1261]),(0,[z37,z1,z246,z2,z3,z6]),(0,[z1,z104,z8,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z1262]),(1,[z1,z2,z9,z5,z797]),(0,[z1,z2,z68,z4,z5,z6])]],
   [[(0,[z0,z39,z16,z9,z5,z6]),(0,[z21,z2,z9,z33,z17,z6]),(0,[z1,z3,z863,z9,z5,z6]),(0,[z1,z2,z8,z9,z45,z46]),(0,[z1,z2,z1263,z9,z5,z6]),(0,[z1,z1264,z2,z3,z5,z6])],[(0,[z1,z2,z145,z3,z5,z6]),(0,[z1,z2,z16,z4,z5,z6]),(0,[z1,z3,z4,z5,z651,z6]),(0,[z1,z2,z64,z1192,z5,z6]),(0,[z1,z11,z2,z302,z5,z6]),(0,[z1,z2,z9,z6,z254,z77])],[(0,[z1,z2,z1265,z9,z5,z6]),(0,[z1,z2,z599,z4,z5,z6]),(0,[z1,z2,z276,z509,z5,z6]),(0,[z1,z1266,z2,z9,z5,z6]),(0,[z1,z63,z2,z3,z696,z6]),(0,[z1,z2,z1267,z9,z5,z6])],[(0,[z1,z3,z4,z5,z449,z6]),(0,[z1,z159,z3,z64,z5,z6]),(0,[z1,z2,z1268,z9,z5,z6]),(0,[z14,z1,z2,z3,z9,z149])],[(0,[z1,z2,z1269,z9,z5,z6]),(0,[z1,z2,z8,z112,z5,z6]),(0,[z1,z82,z2,z9,z547,z6]),(0,[z1,z2,z9,z1270,z5,z6])],[(0,[z1,z9,z214,z18,z5,z6]),(0,[z1,z445,z8,z9,z5,z6]),(0,[z1,z2,z3,z15,z678,z6]),(0,[z1,z2,z883,z5,z69,z6])],[(0,[z1,z2,z1271,z9,z5,z6]),(0,[z1,z1272,z2,z3,z9,z5]),(0,[z1,z11,z2,z9,z5,z451]),(0,[z1,z1273,z3,z9,z5,z6]),(0,[z1,z7,z2,z9,z5,z113]),(0,[z1,z115,z306,z9,z5,z113]),(0,[z1,z2,z3,z9,z795,z6])],[(0,[z1,z2,z3,z5,z1274,z6]),(0,[z37,z1,z159,z3,z9,z6]),(0,[z1,z2,z1110,z4,z5,z6]),(0,[z1,z2,z38,z51,z5,z6]),(0,[z1,z2,z167,z5,z69,z6])],[(0,[z260,z2,z9,z443,z5,z6]),(0,[z1,z2,z9,z5,z1275,z6]),(0,[z1,z63,z130,z2,z9,z6]),(0,[z1,z2,z336,z302,z5,z6]),(0,[z1,z115,z11,z9,z5,z113]),(0,[z1,z2,z9,z1276,z5,z6]),(0,[z1,z1277,z2,z9,z5,z6]),(0,[z1,z2,z19,z462,z5,z71]),(0,[z1278,z1,z3,z9,z5,z6])],[(0,[z52,z3,z9,z5,z663,z6]),(0,[z1,z3,z1279,z9,z5,z6]),(0,[z1,z317,z2,z183,z5,z6]),(0,[z1,z1280,z2,z9,z5,z6]),(0,[z1,z874,z2,z9,z5,z6]),(0,[z1,z2,z227,z614,z5,z6]),(0,[z1,z2,z216,z213,z5,z6]),(0,[z1,z2,z9,z5,z6,z374]),(0,[z1,z2,z1130,z33,z5,z6]),(0,[z1,z1281,z11,z2,z5,z6])],[(0,[z1,z11,z2,z546,z4,z5])],[(0,[z1,z2,z630,z4,z5,z6])],[(0,[z1,z2,z9,z1282,z5,z6]),(0,[z1,z2,z9,z5,z1283,z6]),(0,[z1,z2,z3,z1284,z5,z6])],[(0,[z1,z2,z3,z1285,z5,z6]),(0,[z1,z2,z3,z92,z5,z6]),(0,[z1,z130,z2,z9,z111,z6]),(0,[z1,z493,z8,z9,z5,z6])],[(0,[z1,z2,z9,z1286,z5,z6]),(0,[z1,z2,z3,z9,z1287,z6]),(0,[z1,z2,z1288,z9,z5,z6]),(0,[z1,z82,z2,z9,z395,z6]),(0,[z74,z22,z1,z2,z3,z9]),(0,[z1,z82,z9,z18,z5,z6]),(0,[z1,z34,z2,z9,z5,z6]),(0,[z1,z2,z92,z33,z5,z6]),(0,[z1,z64,z4,z5,z69,z6])],[(0,[z52,z3,z9,z32,z5,z6]),(0,[z1,z1289,z3,z9,z5,z6]),(0,[z1,z11,z2,z183,z5,z6])]],
   [[(0,[z1,z2,z9,z1290,z5,z6]),(0,[z1,z8,z9,z18,z5,z6]),(0,[z1,z2,z9,z5,z6,z1291]),(0,[z1,z159,z3,z1292,z5,z6]),(0,[z228,z1,z2,z9,z5,z6]),(0,[z1,z193,z2,z3,z77,z78])],[(0,[z1,z9,z86,z5,z26,z6]),(0,[z1,z63,z2,z8,z58,z6]),(0,[z1,z2,z592,z9,z5,z6]),(0,[z1,z599,z16,z9,z5,z6]),(0,[z1,z2,z9,z5,z1293,z6]),(0,[z1,z2,z9,z5,z1294,z6])],[(0,[z1,z1295,z2,z3,z5,z6]),(0,[z1,z2,z3,z9,z46,z753])],[(0,[z1,z2,z16,z9,z5,z508]),(0,[z1,z2,z1296,z9,z5,z6])],[(0,[z1,z1297,z2,z3,z9,z5]),(0,[z1,z2,z4,z5,z425,z6]),(0,[z1,z82,z2,z9,z6,z512]),(0,[z37,z1,z11,z2,z9,z6]),(0,[z1,z2,z9,z1298,z5,z6]),(0,[z1,z89,z592,z9,z5,z48]),(0,[z1,z1281,z2,z3,z5,z6]),(0,[z1,z548,z2,z5,z69,z6])],[(0,[z1,z2,z1299,z3,z5,z6]),(0,[z1,z1300,z9,z5,z449,z6]),(0,[z1,z2,z3,z186,z678,z6]),(0,[z1,z11,z2,z9,z5,z377])],[(0,[z1,z1301,z2,z3,z5,z6]),(0,[z1302,z74,z1,z2,z9,z5]),(0,[z1,z2,z1303,z9,z5,z6]),(0,[z1,z2,z203,z64,z5,z6]),(0,[z1304,z1,z2,z9,z5,z6]),(0,[z1,z318,z2,z4,z5,z6]),(0,[z1,z1305,z2,z9,z5,z6]),(0,[z1,z115,z3,z64,z5,z113]),(0,[z1,z2,z614,z5,z69,z6]),(0,[z1,z2,z3,z167,z600,z6]),(0,[z1,z2,z1306,z9,z5,z6]),(0,[z299,z14,z1,z2,z3,z9])],[(0,[z1,z2,z205,z64,z5,z6]),(0,[z1,z2,z924,z9,z5,z6]),(0,[z1,z2,z8,z210,z5,z6]),(0,[z1,z2,z8,z9,z931,z6]),(0,[z1,z2,z1307,z9,z5,z6]),(0,[z1,z2,z23,z241,z5,z6]),(0,[z1,z2,z9,z5,z69,z897]),(0,[z986,z1,z2,z9,z5,z6]),(0,[z1,z2,z423,z15,z94,z6])],[(0,[z1,z1308,z2,z9,z5,z6]),(0,[z1,z2,z3,z1309,z5,z6]),(0,[z1,z1310,z2,z9,z5,z6]),(0,[z1,z2,z16,z5,z448,z6])],[(0,[z1,z2,z3,z1311,z5,z6]),(0,[z1,z180,z2,z9,z5,z69]),(0,[z341,z2,z3,z99,z5,z6]),(0,[z1,z104,z8,z4,z5,z6]),(0,[z298,z14,z1,z2,z9,z149])],[(0,[z496,z2,z139,z9,z5,z6]),(0,[z1,z2,z9,z5,z1312,z6]),(0,[z1,z3,z4,z5,z6,z618])],[(0,[z109,z2,z121,z9,z5,z6]),(0,[z1,z2,z3,z1313,z5,z6])],[(0,[z1,z2,z3,z9,z5,z28]),(0,[z1,z2,z188,z9,z5,z6]),(0,[z1,z2,z252,z9,z5,z69]),(0,[z1,z2,z9,z5,z363,z113]),(0,[z1,z3,z64,z220,z5,z6]),(0,[z1,z2,z9,z5,z1314,z6])],[(0,[z1,z2,z1315,z9,z5,z6]),(0,[z1,z2,z782,z8,z5,z6]),(0,[z1,z2,z3,z1226,z4,z6]),(0,[z740,z2,z3,z4,z5,z6]),(0,[z1,z82,z2,z5,z6,z356])],[(0,[z52,z938,z3,z9,z5,z6]),(0,[z1,z1316,z2,z9,z5,z6]),(0,[z1,z2,z9,z136,z53,z6])],[(0,[z1,z2,z3,z190,z5,z6]),(0,[z1,z2,z1317,z9,z5,z6]),(0,[z37,z1,z2,z3,z9,z6]),(0,[z1,z566,z8,z9,z5,z6]),(0,[z1,z2,z1318,z9,z5,z6]),(0,[z1,z1055,z2,z9,z544,z6]),(0,[z14,z1,z2,z9,z5,z60])]],
   [[(0,[z1,z2,z134,z9,z5,z28]),(0,[z1,z2,z1319,z9,z5,z6]),(0,[z1,z834,z2,z3,z9,z6]),(0,[z22,z2,z9,z57,z69,z6]),(0,[z1,z54,z55,z4,z5,z6]),(0,[z1,z11,z2,z1320,z5,z6]),(0,[z14,z1,z2,z3,z356,z149])],[(0,[z1,z2,z209,z5,z69,z6]),(0,[z1,z2,z4,z5,z6,z1058]),(0,[z1,z2,z210,z5,z69,z6])],[(0,[z1,z7,z2,z64,z5,z6]),(0,[z1,z82,z2,z50,z9,z6]),(0,[z1,z2,z1321,z64,z5,z6]),(0,[z1322,z1,z2,z9,z5,z6])],[(0,[z1,z11,z2,z475,z5,z6]),(0,[z1,z2,z3,z9,z5,z1323]),(0,[z1,z11,z2,z4,z5,z155]),(0,[z1,z2,z64,z462,z5,z6]),(0,[z1,z2,z271,z90,z5,z6])],[(0,[z1,z2,z3,z1324,z5,z6]),(0,[z1,z2,z1325,z9,z5,z6]),(0,[z1,z2,z219,z9,z5,z363]),(0,[z1326,z2,z3,z9,z5,z6]),(0,[z232,z2,z9,z443,z5,z6])],[(0,[z1,z2,z3,z9,z265,z125]),(0,[z1,z2,z203,z9,z5,z6])],[(0,[z1,z2,z1327,z9,z5,z6]),(0,[z1,z2,z205,z9,z5,z6]),(0,[z579,z2,z139,z9,z5,z6]),(0,[z1,z2,z362,z4,z5,z6]),(0,[z1,z2,z3,z64,z5,z91]),(0,[z1,z2,z1328,z9,z5,z6])],[(0,[z1,z2,z3,z1329,z5,z6]),(0,[z1,z2,z9,z5,z1330,z6]),(0,[z1,z2,z4,z5,z343,z6]),(0,[z1,z325,z465,z9,z5,z6])],[(0,[z1,z2,z3,z1331,z5,z6]),(0,[z1,z2,z3,z1332,z5,z6]),(0,[z74,z1,z340,z2,z3,z5]),(0,[z1,z11,z2,z112,z5,z6]),(0,[z1,z34,z2,z4,z5,z6]),(0,[z1,z2,z64,z136,z5,z6]),(0,[z1,z2,z4,z5,z212,z6])],[(0,[z1,z3,z9,z5,z6,z1333]),(0,[z1,z2,z1334,z9,z5,z6]),(0,[z74,z1,z317,z2,z9,z5]),(0,[z1,z2,z3,z9,z5,z1335]),(0,[z1,z2,z1336,z9,z5,z6]),(0,[z1,z269,z3,z64,z5,z6]),(0,[z1,z1337,z2,z9,z5,z6])],[(0,[z74,z1,z2,z3,z9,z5]),(0,[z1,z160,z3,z9,z53,z6]),(0,[z1,z2,z3,z5,z6,z1338]),(0,[z1,z47,z3,z4,z5,z6]),(0,[z1,z11,z2,z9,z5,z320]),(0,[z228,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z9,z45,z753])],[(0,[z1,z82,z2,z9,z129,z6]),(0,[z1,z11,z2,z166,z5,z6]),(0,[z1,z2,z3,z1339,z5,z6]),(0,[z1,z2,z145,z5,z69,z6]),(0,[z494,z1,z2,z216,z5,z6]),(0,[z1,z11,z2,z9,z5,z323]),(0,[z1,z2,z197,z4,z5,z6]),(0,[z22,z2,z3,z9,z57,z6]),(0,[z1,z2,z592,z4,z5,z6]),(0,[z1,z601,z3,z4,z5,z6]),(0,[z1,z2,z915,z9,z5,z6])],[(0,[z1,z2,z9,z5,z1340,z6]),(0,[z1,z2,z3,z9,z544,z48]),(0,[z1,z2,z3,z794,z5,z6])],[(0,[z1,z2,z1341,z9,z5,z6])],[(0,[z1,z2,z9,z5,z1342,z6]),(0,[z1,z602,z2,z16,z9,z6]),(0,[z1,z2,z167,z33,z5,z6]),(0,[z1,z2,z441,z24,z5,z6]),(0,[z1,z2,z5,z6,z311,z356])],[(0,[z1,z2,z3,z1183,z5,z6]),(0,[z1,z2,z247,z64,z5,z6]),(0,[z1,z2,z9,z5,z1343,z6])]],
   [[(0,[z1,z54,z3,z800,z5,z6])],[(0,[z1,z1344,z2,z9,z5,z6]),(0,[z1,z2,z3,z5,z1345,z6]),(0,[z1,z2,z16,z9,z544,z6]),(0,[z1,z54,z4,z5,z69,z6]),(0,[z1,z2,z9,z224,z5,z6])],[(0,[z1,z2,z3,z209,z5,z125]),(0,[z1,z2,z8,z9,z6,z512]),(0,[z1,z11,z599,z4,z5,z6]),(0,[z1,z2,z3,z9,z5,z1346])],[(0,[z1,z2,z16,z9,z265,z6]),(0,[z1,z2,z3,z9,z5,z1347]),(0,[z1,z2,z64,z5,z6,z374]),(0,[z1,z1116,z2,z9,z5,z142])],[(0,[z1,z82,z590,z2,z9,z6]),(0,[z1,z3,z9,z18,z5,z508]),(0,[z146,z3,z9,z5,z449,z75]),(0,[z1,z2,z1348,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z1349]),(0,[z1,z2,z1350,z9,z5,z6])],[(0,[z1,z2,z1351,z9,z5,z6]),(0,[z0,z39,z3,z9,z5,z28]),(0,[z1,z2,z231,z9,z5,z6]),(0,[z1,z1352,z3,z9,z5,z6]),(0,[z1,z64,z4,z33,z5,z6]),(0,[z1,z2,z3,z9,z5,z91])],[(0,[z1,z2,z3,z296,z5,z125]),(0,[z1,z30,z3,z9,z265,z6]),(0,[z1,z2,z3,z4,z5,z28]),(0,[z1,z1353,z2,z9,z5,z6]),(0,[z1,z2,z4,z5,z144,z6]),(0,[z1,z2,z3,z1354,z5,z6]),(0,[z1,z2,z9,z5,z1355,z6])],[(0,[z233,z2,z121,z9,z5,z6]),(0,[z233,z1,z2,z475,z5,z6]),(0,[z1,z9,z5,z389,z6,z208]),(0,[z1,z72,z2,z64,z5,z6]),(0,[z1,z950,z3,z9,z5,z6]),(0,[z228,z1,z2,z9,z5,z181]),(0,[z228,z1,z2,z9,z192,z6]),(0,[z1,z2,z1356,z9,z5,z6]),(0,[z1,z2,z9,z1357,z5,z6])],[(0,[z1,z2,z3,z209,z265,z6]),(0,[z1,z2,z3,z1358,z5,z6]),(0,[z1,z63,z2,z3,z91,z58])],[(0,[z1,z2,z286,z64,z5,z6]),(0,[z1,z2,z3,z1359,z5,z6]),(0,[z1,z2,z1360,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z1033])],[(0,[z1,z2,z1361,z9,z5,z6]),(0,[z1,z2,z1362,z9,z5,z6]),(0,[z204,z2,z139,z9,z5,z6]),(0,[z1,z1363,z2,z9,z5,z6]),(0,[z2,z3,z767,z9,z5,z6]),(0,[z1,z2,z9,z33,z6,z372]),(1,[z1,z2,z3,z9,z753]),(0,[z14,z1,z2,z3,z9,z370]),(0,[z1,z2,z9,z45,z144,z46])],[(0,[z21,z317,z2,z9,z17,z6]),(0,[z1,z2,z8,z5,z6,z356]),(0,[z1,z2,z16,z167,z5,z6]),(0,[z1,z63,z2,z3,z629,z6]),(0,[z1,z548,z2,z33,z5,z6]),(0,[z14,z1,z11,z2,z9,z149]),(0,[z1,z1364,z3,z9,z5,z6]),(0,[z1,z2,z9,z5,z6,z1365])],[(0,[z1,z2,z3,z296,z265,z6]),(0,[z1,z2,z9,z5,z1137,z6]),(0,[z1,z2,z216,z794,z5,z6]),(0,[z1,z2,z3,z9,z5,z1366]),(0,[z1,z82,z2,z9,z506,z6]),(0,[z1,z11,z2,z9,z5,z897]),(0,[z1,z2,z1367,z9,z5,z6])],[(0,[z1,z1310,z9,z18,z5,z6]),(0,[z1,z159,z3,z9,z6,z512]),(0,[z1,z2,z1368,z9,z5,z6]),(0,[z1,z1369,z2,z9,z5,z6]),(0,[z1,z2,z614,z33,z5,z6]),(0,[z1,z82,z2,z167,z5,z6]),(0,[z1,z2,z9,z1370,z5,z6])],[(0,[z1247,z1,z2,z9,z5,z6]),(0,[z1,z2,z9,z86,z5,z1250]),(0,[z1,z2,z247,z9,z5,z6]),(0,[z1,z11,z54,z4,z5,z6]),(0,[z1,z2,z3,z1371,z5,z6]),(0,[z14,z1,z2,z9,z69,z149])],[(0,[z1,z2,z1372,z9,z5,z6]),(0,[z74,z1,z2,z9,z5,z69]),(0,[z1373,z1,z2,z9,z5,z6]),(0,[z1,z894,z2,z3,z9,z6])]],
   [[(0,[z1,z2,z16,z209,z5,z6]),(0,[z1,z581,z2,z416,z5,z6]),(0,[z14,z1,z2,z9,z245,z6]),(0,[z1,z2,z1374,z9,z5,z6])],[(0,[z52,z126,z9,z5,z69,z6]),(0,[z1,z2,z475,z8,z5,z6]),(0,[z74,z1,z2,z9,z214,z5]),(0,[z1,z2,z9,z5,z6,z1375]),(0,[z1,z1376,z82,z2,z5,z6])],[(0,[z1,z851,z2,z9,z5,z28]),(0,[z1,z2,z1377,z9,z5,z6]),(0,[z1,z3,z9,z53,z694,z6]),(0,[z1,z2,z3,z9,z6,z1378]),(0,[z1,z2,z9,z5,z6,z1379]),(0,[z1,z2,z3,z9,z1380,z6]),(0,[z1,z2,z3,z1381,z5,z6]),(0,[z14,z1,z2,z3,z9,z433]),(0,[z1,z65,z2,z4,z5,z6]),(0,[z298,z1,z2,z9,z5,z223])],[(0,[z1,z2,z170,z64,z5,z6]),(0,[z1,z2,z1382,z3,z5,z6]),(0,[z1,z7,z2,z19,z9,z5]),(0,[z1,z2,z807,z9,z5,z91])],[(0,[z1,z2,z16,z296,z5,z6]),(0,[z1,z2,z9,z5,z1383,z6]),(0,[z1,z11,z9,z5,z449,z6]),(0,[z1,z408,z8,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z67]),(0,[z1,z2,z3,z19,z5,z951])],[(0,[z22,z2,z3,z4,z57,z6]),(0,[z146,z2,z9,z5,z425,z75]),(0,[z1,z2,z88,z9,z33,z6]),(0,[z1,z2,z3,z5,z1384,z6]),(0,[z1,z2,z3,z1385,z5,z6])],[(0,[z1,z2,z148,z9,z5,z6]),(0,[z260,z2,z139,z9,z5,z6]),(0,[z1,z2,z1386,z9,z5,z6]),(0,[z1,z1387,z2,z9,z5,z6]),(0,[z1,z2,z1103,z16,z5,z6]),(0,[z1,z82,z2,z4,z5,z6])],[(0,[z1,z2,z9,z129,z69,z6]),(0,[z233,z2,z475,z121,z5,z6]),(0,[z1,z2,z290,z64,z5,z6]),(0,[z1,z2,z16,z414,z5,z6]),(0,[z1,z30,z8,z9,z105,z6]),(0,[z1,z2,z3,z9,z5,z1388])],[(0,[z1,z2,z209,z33,z5,z6]),(0,[z0,z1,z8,z4,z5,z6]),(0,[z1,z2,z210,z33,z5,z6])],[(0,[z1,z2,z9,z5,z69,z6]),(0,[z1,z340,z2,z8,z5,z6]),(0,[z1,z2,z154,z9,z5,z6]),(0,[z1,z2,z23,z620,z5,z6]),(0,[z1,z422,z82,z2,z9,z6])],[(0,[z1,z2,z8,z9,z5,z6]),(0,[z1,z2,z3,z5,z1389,z6]),(1,[z1,z3,z800,z5,z6]),(0,[z1,z1390,z2,z9,z5,z6]),(0,[z1,z548,z318,z2,z5,z6])],[(0,[z1,z2,z9,z265,z69,z6]),(0,[z1,z2,z3,z1391,z5,z6]),(0,[z140,z2,z3,z767,z5,z6]),(0,[z21,z2,z3,z64,z17,z6]),(0,[z1302,z1,z2,z9,z5,z6]),(0,[z146,z455,z2,z9,z5,z75]),(0,[z1,z16,z64,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z1233])],[(0,[z1392,z1,z2,z3,z9,z5]),(0,[z1,z2,z1393,z9,z5,z6]),(0,[z1,z11,z2,z9,z5,z366]),(0,[z1,z11,z2,z145,z5,z6]),(0,[z1,z2,z1394,z9,z5,z6]),(0,[z1,z3,z1395,z9,z5,z6]),(0,[z1,z2,z9,z86,z5,z6]),(0,[z1,z2,z9,z5,z273,z6]),(0,[z1,z89,z9,z5,z69,z48]),(0,[z1,z2,z196,z9,z5,z897])],[(0,[z1,z160,z3,z9,z5,z6]),(0,[z1,z2,z3,z1239,z9,z6]),(0,[z1,z89,z8,z9,z5,z48]),(0,[z1,z11,z2,z9,z5,z172]),(0,[z1,z2,z390,z64,z5,z6]),(0,[z1,z2,z9,z33,z5,z1396])],[(0,[z1,z2,z9,z1282,z129,z6]),(0,[z309,z1,z8,z9,z5,z6]),(0,[z1,z2,z3,z9,z1045,z6]),(0,[z1,z2,z3,z4,z6,z77]),(0,[z1,z2,z9,z5,z6,z1397])],[(0,[z1,z1398,z2,z9,z5,z6]),(0,[z1,z2,z1399,z64,z5,z6]),(0,[z1,z11,z2,z391,z5,z6])]],
   [[(0,[z1,z2,z1400,z9,z5,z6]),(0,[z1,z2,z3,z9,z1401,z6]),(0,[z1,z340,z3,z18,z5,z6]),(0,[z1,z573,z8,z9,z5,z6]),(0,[z1,z2,z9,z123,z33,z6]),(0,[z1,z82,z2,z849,z5,z6])],[(0,[z1,z2,z3,z9,z5,z1402]),(0,[z2,z3,z9,z5,z830,z6]),(0,[z1,z306,z2,z64,z5,z6]),(0,[z1,z602,z2,z9,z6,z254])],[(0,[z1,z2,z145,z33,z5,z6]),(0,[z1,z3,z4,z18,z5,z6]),(0,[z37,z1,z2,z3,z4,z6]),(0,[z1,z1403,z2,z9,z5,z6]),(0,[z1,z2,z16,z485,z5,z6]),(0,[z1,z2,z87,z4,z5,z6]),(0,[z1,z2,z9,z5,z1404,z6]),(0,[z1,z2,z9,z1405,z5,z6])],[(0,[z140,z2,z16,z122,z5,z6]),(0,[z1,z2,z8,z9,z5,z797]),(0,[z1,z82,z2,z9,z192,z6])],[(0,[z1,z11,z2,z9,z5,z524]),(0,[z1406,z37,z1,z2,z9,z6]),(0,[z1,z8,z9,z5,z26,z6]),(0,[z1,z201,z3,z509,z53,z6]),(0,[z1,z2,z3,z210,z5,z67]),(0,[z1,z2,z1407,z9,z5,z6]),(0,[z1,z201,z3,z9,z53,z142]),(0,[z1,z1408,z2,z3,z9,z6]),(0,[z1,z2,z1409,z9,z5,z6])],[(0,[z1,z159,z3,z9,z5,z6]),(0,[z1,z2,z183,z5,z69,z6]),(0,[z1,z2,z9,z245,z17,z6]),(0,[z1,z2,z9,z5,z6,z1410]),(0,[z1,z2,z112,z5,z69,z6]),(0,[z1,z11,z2,z9,z5,z363]),(0,[z1,z2,z9,z5,z6,z1411])],[(0,[z1,z2,z290,z9,z5,z6]),(0,[z1,z2,z9,z5,z1412,z6]),(0,[z1,z1413,z2,z9,z5,z6]),(0,[z146,z2,z3,z9,z512,z75]),(1,[z1,z863,z9,z5,z6]),(0,[z1,z2,z336,z391,z5,z6]),(0,[z1414,z1,z2,z9,z5,z6])],[(0,[z1406,z1,z2,z9,z5,z6]),(0,[z1,z2,z4,z5,z6,z263]),(0,[z1,z2,z1415,z9,z5,z6]),(0,[z1,z2,z3,z9,z46,z596])],[(0,[z1,z82,z2,z9,z5,z508]),(0,[z1,z474,z3,z4,z5,z6]),(0,[z1,z2,z42,z24,z5,z6]),(0,[z120,z1,z16,z64,z5,z6]),(0,[z1,z54,z4,z33,z5,z6]),(0,[z1,z2,z9,z5,z1416,z6])],[(0,[z1,z317,z2,z64,z5,z6]),(0,[z1,z2,z16,z9,z600,z6]),(0,[z1,z2,z55,z64,z5,z6]),(0,[z1,z2,z9,z1417,z5,z6]),(0,[z1,z2,z3,z94,z6,z626])],[(0,[z37,z1,z2,z9,z69,z6])],[(0,[z1,z11,z2,z9,z5,z381]),(0,[z119,z2,z16,z9,z5,z280]),(0,[z1,z193,z7,z2,z9,z5]),(0,[z1,z2,z64,z224,z5,z6]),(0,[z1,z2,z9,z5,z6,z943])],[(0,[z1,z34,z465,z9,z5,z6]),(0,[z1,z2,z1418,z3,z5,z6]),(0,[z1,z2,z9,z5,z6,z1419])],[(0,[z1,z11,z436,z2,z9,z5]),(0,[z1,z2,z3,z9,z5,z1420]),(0,[z1,z82,z2,z5,z448,z6]),(0,[z1,z16,z503,z9,z5,z6]),(0,[z1,z2,z3,z302,z5,z6])],[(0,[z1,z1421,z2,z9,z5,z6]),(0,[z1,z2,z3,z9,z129,z28]),(0,[z1,z2,z3,z4,z5,z67]),(1,[z1,z465,z4,z5,z6]),(0,[z1,z115,z227,z9,z5,z113])],[(0,[z1,z1422,z2,z9,z5,z6]),(0,[z1,z104,z8,z414,z5,z6]),(0,[z1,z11,z2,z64,z5,z6]),(0,[z1,z2,z9,z1423,z5,z6]),(0,[z1,z1424,z602,z2,z9,z6])]],
   [[(0,[z1,z2,z148,z4,z5,z6]),(0,[z1,z2,z9,z1425,z5,z6]),(0,[z1,z2,z3,z9,z6,z1426]),(0,[z1,z306,z2,z9,z5,z6]),(0,[z1,z2,z3,z5,z6,z1427]),(0,[z1,z2,z169,z9,z369,z6])],[(0,[z98,z2,z197,z99,z5,z6]),(0,[z37,z1,z2,z3,z448,z6]),(0,[z1,z82,z2,z9,z589,z6]),(0,[z1,z8,z9,z5,z6,z208]),(0,[z1,z2,z3,z1256,z5,z6]),(0,[z1,z2,z169,z64,z33,z6]),(0,[z1,z275,z2,z9,z33,z6])],[(0,[z1,z2,z1428,z9,z5,z6]),(0,[z74,z1,z11,z2,z9,z5]),(0,[z1,z2,z9,z5,z69,z452]),(0,[z1,z2,z9,z33,z5,z1250]),(0,[z1,z1429,z2,z9,z5,z6])],[(0,[z0,z39,z8,z9,z5,z6]),(0,[z1,z2,z9,z5,z1430,z6]),(0,[z1,z483,z8,z9,z5,z6]),(0,[z1,z338,z2,z3,z5,z373]),(0,[z1,z3,z4,z5,z79,z6]),(0,[z1,z2,z154,z4,z5,z6]),(0,[z1,z3,z353,z64,z5,z6]),(1,[z1,z3,z9,z5,z731]),(0,[z14,z1,z318,z2,z9,z149])],[(0,[z1,z239,z2,z9,z33,z6]),(0,[z1,z2,z8,z4,z5,z6]),(0,[z1,z201,z16,z9,z53,z6]),(0,[z1,z2,z3,z90,z5,z6]),(0,[z1,z2,z1431,z9,z5,z6]),(0,[z244,z1,z2,z216,z5,z6])],[(0,[z1,z2,z1432,z9,z5,z6]),(0,[z1,z2,z1433,z9,z5,z6]),(0,[z1,z2,z196,z9,z5,z363]),(0,[z1,z2,z9,z5,z711,z6]),(0,[z1,z1434,z2,z9,z5,z6]),(0,[z1,z2,z592,z167,z5,z6]),(0,[z1,z602,z2,z3,z71,z6])],[(0,[z0,z450,z3,z9,z5,z6]),(0,[z1,z2,z9,z931,z389,z6]),(0,[z1,z49,z863,z9,z5,z6]),(0,[z1,z2,z336,z64,z5,z6]),(0,[z1,z2,z9,z1435,z5,z6])],[(0,[z1,z2,z3,z9,z1436,z6]),(0,[z1,z160,z3,z4,z5,z6]),(0,[z1,z2,z3,z173,z5,z6]),(0,[z1,z2,z3,z1437,z5,z6]),(0,[z1,z89,z3,z90,z5,z48]),(0,[z1,z2,z169,z9,z795,z6]),(0,[z1,z11,z2,z9,z45,z46]),(0,[z1,z2,z9,z69,z6,z895])],[(0,[z52,z126,z9,z33,z5,z6]),(0,[z1,z2,z3,z957,z5,z6]),(0,[z1,z115,z3,z9,z5,z113])],[(0,[z1,z246,z2,z3,z6,z512]),(0,[z1,z2,z216,z51,z5,z6]),(0,[z1,z11,z2,z9,z5,z60]),(0,[z1,z2,z9,z33,z45,z46])],[(0,[z1,z2,z1438,z9,z5,z6]),(0,[z1,z1439,z3,z9,z5,z6]),(0,[z1,z2,z940,z8,z5,z6])],[(0,[z1,z2,z1440,z9,z5,z6]),(0,[z1,z2,z1441,z9,z5,z6]),(0,[z1,z2,z3,z183,z5,z6]),(0,[z1,z2,z1358,z5,z69,z6])],[(0,[z1442,z1,z2,z9,z5,z6]),(0,[z1,z2,z3,z1443,z5,z6]),(0,[z1,z2,z3,z1444,z5,z6]),(0,[z1,z2,z9,z425,z6,z512]),(0,[z1,z2,z9,z5,z1445,z6]),(0,[z1,z1446,z2,z9,z5,z6])],[(0,[z1,z82,z2,z9,z660,z6]),(0,[z1,z2,z1044,z9,z5,z6]),(0,[z21,z74,z2,z3,z9,z17]),(0,[z1,z2,z3,z1447,z5,z6]),(0,[z1,z634,z3,z64,z5,z6]),(0,[z1,z2,z9,z5,z6,z1448])],[(0,[z1,z11,z2,z9,z5,z6]),(0,[z0,z565,z3,z9,z5,z6]),(0,[z1,z1449,z2,z3,z9,z6]),(0,[z1,z2,z1450,z9,z5,z6]),(0,[z1,z2,z3,z5,z1064,z6]),(0,[z37,z1,z2,z3,z9,z48]),(0,[z1,z2,z16,z9,z5,z142]),(0,[z516,z1,z2,z5,z6,z118])],[(0,[z1,z2,z9,z214,z5,z6]),(0,[z1,z159,z3,z4,z5,z6]),(0,[z1,z49,z9,z5,z26,z6]),(0,[z1,z2,z9,z1451,z5,z6]),(0,[z1,z2,z276,z9,z5,z67])]],
   [[(0,[z1,z2,z9,z33,z5,z6]),(0,[z1,z2,z16,z9,z5,z125]),(0,[z52,z126,z3,z64,z5,z6]),(0,[z1,z2,z3,z5,z6,z1452])],[(0,[z120,z1,z82,z64,z5,z6]),(0,[z1,z2,z9,z5,z1453,z6])],[(0,[z1,z2,z1454,z9,z5,z6]),(0,[z1,z2,z3,z1455,z5,z6]),(0,[z1,z894,z2,z3,z4,z6]),(0,[z1,z2,z1456,z9,z5,z6])],[(0,[z1,z2,z1457,z3,z5,z6]),(0,[z140,z2,z3,z5,z335,z6]),(0,[z1,z2,z9,z53,z5,z797]),(0,[z1,z89,z9,z33,z5,z48]),(0,[z1,z2,z9,z5,z1458,z6]),(0,[z1,z2,z9,z5,z1459,z6])],[(0,[z1,z1460,z2,z9,z5,z6]),(0,[z1,z7,z2,z9,z5,z6]),(0,[z1,z2,z1461,z9,z5,z6]),(0,[z1,z3,z64,z800,z5,z6]),(0,[z1,z2,z1321,z9,z5,z6]),(0,[z1,z36,z3,z9,z53,z6]),(0,[z1,z2,z9,z33,z6,z458])],[(0,[z1,z2,z9,z5,z6,z1462]),(0,[z1,z2,z3,z1463,z5,z6]),(0,[z1,z2,z336,z9,z5,z6]),(0,[z1,z2,z15,z94,z69,z6])],[(0,[z1,z16,z529,z9,z5,z6]),(0,[z1,z2,z8,z9,z5,z508]),(0,[z1,z246,z11,z2,z5,z6]),(0,[z1,z2,z64,z86,z5,z6]),(0,[z1,z2,z64,z5,z273,z6]),(0,[z1,z82,z2,z9,z544,z6]),(0,[z1,z2,z1464,z9,z5,z6])],[(0,[z1,z2,z1465,z9,z5,z6]),(0,[z1,z2,z1466,z9,z5,z6]),(0,[z1,z2,z1467,z9,z5,z6]),(0,[z1,z2,z9,z1468,z5,z6]),(0,[z1,z2,z3,z1469,z5,z6])],[(0,[z1,z82,z2,z9,z265,z6]),(0,[z1,z603,z8,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z1470]),(0,[z1,z2,z9,z5,z1471,z6]),(0,[z1,z310,z2,z9,z5,z69])],[(0,[z1,z2,z9,z5,z1472,z6]),(0,[z1,z2,z188,z4,z5,z6]),(0,[z1,z160,z3,z9,z5,z508]),(0,[z14,z1,z2,z3,z4,z149]),(0,[z1,z2,z196,z9,z5,z60])],[(0,[z98,z2,z16,z99,z5,z6]),(0,[z1,z3,z1473,z9,z5,z6]),(0,[z1442,z74,z1,z2,z9,z5]),(0,[z1,z130,z2,z9,z6,z149]),(0,[z394,z2,z3,z333,z5,z6]),(0,[z1,z465,z9,z53,z5,z6]),(0,[z1,z34,z480,z9,z5,z6]),(0,[z1,z1474,z2,z9,z5,z6])],[(0,[z52,z11,z126,z9,z5,z6]),(0,[z1,z2,z8,z5,z448,z6]),(0,[z1,z2,z1154,z9,z5,z6]),(0,[z1,z2,z3,z1475,z5,z6]),(0,[z1,z2,z3,z9,z1134,z5]),(0,[z1,z3,z9,z5,z832,z6])],[(0,[z98,z82,z2,z99,z5,z6]),(0,[z37,z1,z2,z16,z9,z6]),(0,[z1,z2,z3,z1320,z5,z6]),(0,[z1,z130,z2,z9,z45,z6]),(0,[z1,z2,z112,z33,z5,z6]),(0,[z1,z49,z9,z5,z6,z208]),(0,[z1,z1476,z2,z9,z5,z6]),(0,[z1,z2,z292,z505,z5,z6]),(0,[z1,z422,z82,z2,z4,z6]),(0,[z1,z1477,z2,z9,z5,z6])],[(0,[z1,z2,z1478,z9,z5,z6]),(0,[z1,z2,z33,z183,z5,z6])],[(0,[z1,z82,z2,z9,z472,z6]),(0,[z1,z3,z9,z5,z1479,z6]),(0,[z1,z2,z3,z546,z5,z161]),(0,[z1,z493,z3,z64,z5,z6]),(0,[z1,z602,z2,z3,z64,z6]),(0,[z1,z11,z2,z210,z5,z6]),(0,[z14,z1,z2,z3,z9,z478]),(0,[z1,z2,z9,z5,z6,z1480])],[(0,[z52,z126,z3,z166,z5,z6]),(0,[z1,z2,z1481,z64,z5,z6]),(0,[z1,z2,z19,z33,z5,z71])]],
   [[(0,[z1,z2,z1482,z9,z5,z6]),(0,[z1,z631,z3,z4,z5,z6]),(0,[z1,z591,z2,z9,z5,z69]),(0,[z1,z2,z1483,z9,z5,z6])],[(0,[z1,z2,z296,z33,z5,z6]),(0,[z1,z246,z2,z3,z5,z6]),(0,[z1,z2,z1484,z9,z5,z6]),(0,[z1,z1485,z2,z3,z5,z6])],[(0,[z1,z1486,z2,z9,z5,z6]),(0,[z1,z1300,z2,z9,z5,z6]),(0,[z1,z2,z203,z4,z5,z6]),(0,[z1,z54,z3,z4,z5,z6]),(0,[z1,z115,z3,z4,z5,z113]),(0,[z1,z392,z3,z64,z5,z6]),(0,[z1,z2,z9,z794,z5,z6]),(0,[z1,z2,z1487,z9,z5,z6]),(0,[z1,z2,z1488,z9,z5,z6])],[(0,[z1,z2,z205,z4,z5,z6]),(0,[z140,z2,z3,z355,z5,z6]),(0,[z1,z2,z3,z733,z5,z6]),(0,[z1,z1489,z2,z9,z5,z6]),(0,[z1,z1490,z2,z9,z5,z6]),(0,[z1,z2,z1491,z9,z5,z6])],[(0,[z1,z2,z9,z5,z6,z1492]),(0,[z1,z2,z1493,z9,z5,z6]),(0,[z1,z2,z9,z1494,z5,z6]),(0,[z1,z2,z153,z64,z5,z6]),(0,[z1,z633,z2,z3,z629,z6])],[(0,[z1,z82,z2,z209,z5,z6]),(0,[z1,z2,z9,z1495,z5,z6])],[(0,[z1,z2,z3,z9,z1496,z6]),(0,[z1,z2,z3,z9,z5,z1497]),(0,[z1,z2,z3,z9,z6,z1498]),(0,[z1,z159,z3,z5,z448,z6]),(0,[z1,z1499,z2,z9,z5,z6]),(0,[z1,z2,z1336,z4,z5,z6]),(0,[z1,z2,z4,z462,z5,z6])],[(0,[z1,z2,z3,z166,z5,z6]),(0,[z1,z2,z3,z1500,z5,z6]),(0,[z1,z2,z9,z5,z1501,z6])],[(0,[z1,z242,z3,z4,z5,z6]),(0,[z1,z2,z9,z5,z1502,z6]),(0,[z1,z1057,z2,z3,z9,z5]),(0,[z1,z310,z2,z3,z15,z9])],[(0,[z1,z82,z2,z296,z5,z6]),(0,[z0,z39,z9,z33,z5,z6]),(0,[z1,z72,z2,z9,z5,z6]),(0,[z1,z2,z3,z50,z94,z6]),(0,[z298,z1,z2,z9,z6,z372]),(0,[z1,z2,z9,z5,z1503,z6]),(0,[z1,z2,z9,z5,z6,z1504]),(0,[z1,z2,z9,z5,z6,z1505])],[(0,[z1,z1506,z2,z9,z5,z6]),(0,[z1,z2,z9,z5,z363,z6]),(0,[z1,z548,z2,z16,z5,z6]),(0,[z1,z1297,z2,z3,z4,z5]),(0,[z2,z3,z9,z5,z798,z6]),(0,[z1,z2,z9,z5,z1507,z6])],[(0,[z1,z2,z286,z9,z5,z6]),(0,[z1,z2,z88,z9,z86,z6]),(0,[z1,z2,z4,z136,z5,z6]),(0,[z1,z2,z1508,z9,z5,z6]),(0,[z1,z2,z9,z5,z1509,z6])],[(0,[z1,z2,z8,z9,z129,z6]),(0,[z1,z82,z2,z414,z5,z6]),(0,[z1,z2,z9,z33,z245,z6])],[(0,[z1,z2,z1510,z9,z5,z6]),(0,[z1,z2,z1511,z9,z5,z6]),(0,[z119,z1,z7,z2,z9,z5]),(0,[z1,z599,z9,z5,z48,z6])],[],[(0,[z1,z2,z3,z1512,z5,z6]),(0,[z1,z2,z1513,z9,z5,z6]),(0,[z1,z2,z9,z5,z69,z10]),(0,[z1,z2,z3,z4,z5,z1346]),(0,[z1,z2,z23,z24,z5,z6]),(0,[z1,z2,z216,z531,z5,z6])]],
   [[(0,[z1,z2,z1514,z9,z5,z6]),(0,[z1,z2,z9,z5,z1515,z6]),(0,[z1,z1516,z2,z9,z5,z6]),(0,[z1,z2,z1517,z9,z5,z6]),(0,[z1,z2,z9,z5,z1518,z6]),(0,[z1,z193,z2,z3,z5,z221]),(0,[z1,z2,z3,z9,z832,z6]),(0,[z1,z63,z82,z2,z58,z6]),(0,[z1,z2,z9,z5,z817,z6]),(0,[z1,z2,z1519,z9,z5,z6])],[(0,[z1,z3,z9,z5,z48,z28]),(0,[z1,z160,z908,z9,z5,z6]),(0,[z1,z2,z1520,z9,z5,z6])],[(0,[z2,z1044,z3,z9,z5,z6]),(0,[z1,z307,z3,z4,z5,z6]),(0,[z1,z2,z3,z1521,z5,z6]),(0,[z1,z2,z231,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z91]),(0,[z1,z11,z2,z64,z5,z69]),(0,[z1,z2,z9,z5,z6,z1522])],[(0,[z1,z1523,z2,z9,z5,z6]),(0,[z1,z11,z9,z18,z5,z6]),(0,[z2,z3,z9,z5,z815,z75]),(0,[z1,z193,z2,z8,z5,z78]),(0,[z1,z2,z393,z64,z5,z6]),(0,[z1,z2,z9,z544,z69,z6]),(0,[z1,z2,z9,z5,z6,z1524])],[(0,[z233,z2,z121,z4,z5,z6]),(0,[z1,z2,z8,z9,z544,z6]),(0,[z1,z82,z465,z4,z5,z6]),(0,[z1,z527,z3,z64,z5,z6]),(0,[z1,z2,z3,z1525,z5,z6]),(1,[z1,z2,z3,z958,z6]),(0,[z1,z2,z3,z19,z5,z652]),(0,[z1,z2,z3,z1526,z5,z6])],[(0,[z1,z2,z170,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z1527]),(0,[z0,z938,z3,z9,z5,z6]),(0,[z1,z3,z781,z18,z5,z6]),(0,[z1,z2,z1528,z9,z5,z6]),(0,[z1,z2,z3,z19,z5,z376]),(0,[z1,z11,z2,z9,z5,z181])],[(0,[z1,z2,z8,z9,z265,z6]),(0,[z260,z2,z1044,z9,z5,z6]),(0,[z1,z104,z863,z9,z5,z6]),(0,[z1,z2,z4,z5,z6,z374]),(0,[z1,z2,z3,z1529,z5,z6]),(1,[z14,z1,z548,z2,z3])],[(0,[z1,z2,z5,z69,z448,z6]),(0,[z1,z82,z2,z485,z5,z6]),(0,[z1,z2,z1530,z9,z5,z6]),(0,[z1,z1531,z2,z9,z5,z6])],[(0,[z1,z2,z9,z1532,z5,z6]),(0,[z140,z82,z2,z122,z5,z6]),(0,[z1,z2,z9,z86,z5,z797]),(0,[z1,z82,z2,z50,z4,z6]),(0,[z1,z2,z9,z5,z1533,z6]),(0,[z1,z2,z3,z9,z5,z897]),(0,[z1,z2,z1534,z9,z5,z6])],[(0,[z1,z160,z3,z9,z265,z6]),(0,[z1,z2,z64,z214,z5,z6]),(0,[z1,z11,z2,z9,z6,z512]),(0,[z1,z2,z16,z15,z94,z6]),(0,[z1,z2,z64,z1451,z5,z6]),(0,[z1,z2,z3,z1535,z5,z6])],[(0,[z1,z159,z455,z9,z5,z6]),(0,[z1,z602,z2,z8,z9,z6]),(0,[z1,z29,z3,z9,z105,z6]),(0,[z1,z2,z5,z69,z6,z356])],[(0,[z1,z1536,z3,z9,z5,z6]),(0,[z1,z2,z9,z214,z5,z508]),(0,[z1,z2,z9,z33,z6,z512]),(0,[z1,z2,z247,z4,z5,z6]),(0,[z1,z82,z2,z15,z94,z6]),(0,[z1,z2,z9,z5,z6,z1537]),(0,[z1,z310,z11,z2,z9,z5]),(0,[z1,z2,z19,z5,z69,z71]),(0,[z1,z2,z3,z9,z45,z490]),(0,[z1,z2,z3,z1538,z5,z6]),(0,[z1,z2,z393,z9,z45,z46])],[(0,[z1,z16,z8,z64,z5,z6]),(0,[z1,z2,z9,z1405,z544,z6])],[(0,[z1,z2,z296,z5,z69,z6]),(0,[z21,z2,z3,z9,z17,z6]),(0,[z1,z30,z3,z302,z105,z6]),(0,[z1,z2,z15,z224,z94,z6]),(0,[z1,z2,z3,z5,z71,z951]),(0,[z1,z548,z2,z3,z46,z6])],[(0,[z1,z2,z3,z9,z5,z1539]),(0,[z1,z2,z8,z167,z5,z6]),(0,[z1,z12,z3,z4,z5,z6]),(0,[z1,z2,z1540,z9,z5,z6]),(0,[z1,z2,z592,z9,z544,z6]),(0,[z1,z82,z2,z9,z600,z6]),(0,[z1,z602,z2,z9,z33,z6])],[(0,[z2,z1044,z121,z9,z5,z6]),(0,[z1,z1541,z2,z9,z5,z6]),(0,[z1,z8,z9,z5,z313,z6]),(0,[z1,z2,z390,z9,z5,z6]),(0,[z1,z2,z1542,z9,z5,z6])]],
   [[(0,[z1543,z1,z2,z9,z5,z6]),(0,[z74,z1,z2,z3,z4,z5]),(0,[z119,z82,z2,z9,z5,z280]),(0,[z1,z2,z1544,z9,z5,z6]),(0,[z1,z2,z227,z173,z5,z6]),(0,[z1,z2,z1545,z9,z5,z6])],[(0,[z1,z2,z3,z5,z1546,z6]),(0,[z1,z2,z1399,z9,z5,z6]),(0,[z1,z2,z145,z16,z5,z6]),(0,[z1,z2,z3,z5,z6,z1547]),(0,[z1,z1180,z3,z18,z5,z6]),(0,[z146,z1,z7,z2,z9,z5]),(0,[z1,z2,z1548,z9,z5,z6]),(0,[z1,z1449,z2,z3,z4,z6]),(0,[z2,z3,z9,z5,z6,z841]),(0,[z1,z2,z3,z509,z5,z142]),(0,[z1,z2,z1549,z9,z5,z6])],[(0,[z1,z2,z9,z5,z6,z956]),(0,[z1,z282,z3,z4,z5,z6]),(0,[z1,z2,z196,z64,z5,z69]),(0,[z1,z9,z53,z5,z26,z6]),(0,[z1,z89,z3,z9,z5,z731]),(0,[z1,z2,z393,z9,z5,z6]),(0,[z1,z11,z2,z5,z6,z356]),(0,[z1,z193,z602,z2,z3,z9])],[(0,[z1,z2,z8,z209,z5,z6]),(0,[z1,z1121,z2,z3,z9,z5]),(0,[z1,z2,z3,z1550,z5,z6]),(0,[z260,z2,z139,z4,z5,z6]),(0,[z14,z1,z2,z16,z9,z149]),(0,[z1,z72,z2,z4,z5,z6])],[(0,[z1,z2,z23,z205,z5,z6]),(0,[z1,z2,z3,z9,z5,z1551]),(0,[z1,z2,z1552,z9,z5,z6]),(0,[z1,z2,z9,z1287,z69,z6])],[(0,[z0,z39,z9,z5,z69,z6]),(0,[z1,z11,z2,z9,z5,z497]),(0,[z146,z2,z16,z9,z5,z75]),(0,[z1,z2,z16,z19,z5,z71])],[(0,[z1,z338,z11,z2,z9,z5]),(0,[z1,z310,z2,z3,z9,z5]),(0,[z1,z2,z9,z5,z6,z1553]),(0,[z1,z2,z3,z1554,z5,z6])],[(0,[z1,z2,z8,z296,z5,z6]),(0,[z1,z2,z3,z9,z5,z1396]),(0,[z1,z2,z3,z1555,z5,z6]),(0,[z1,z2,z9,z5,z1556,z6]),(0,[z146,z82,z2,z9,z5,z75]),(0,[z1,z2,z9,z5,z625,z69]),(0,[z1557,z1,z2,z3,z5,z6])],[(0,[z1,z2,z1558,z3,z5,z6]),(0,[z1,z2,z3,z9,z1559,z6]),(0,[z1,z2,z3,z64,z6,z1560]),(0,[z1,z2,z9,z69,z6,z77])],[(0,[z1,z2,z1561,z9,z5,z6]),(0,[z1,z2,z9,z5,z1562,z6]),(0,[z1,z2,z9,z5,z6,z1563])],[(0,[z1,z2,z8,z414,z5,z6]),(0,[z1,z2,z16,z614,z5,z6]),(0,[z1,z2,z9,z1564,z5,z6]),(0,[z1,z2,z9,z5,z1565,z6]),(0,[z1,z2,z738,z64,z5,z6]),(0,[z1,z30,z11,z9,z105,z6]),(0,[z1,z2,z9,z5,z6,z1566])],[(0,[z1,z2,z3,z9,z1567,z6]),(0,[z1,z2,z3,z9,z265,z28]),(0,[z1,z317,z2,z9,z5,z6]),(0,[z1,z246,z2,z5,z69,z6]),(0,[z1,z2,z55,z9,z5,z6]),(0,[z1,z2,z3,z391,z5,z6]),(0,[z1,z2,z3,z4,z1045,z6]),(0,[z1,z2,z107,z5,z237,z6])],[(0,[z1,z2,z1484,z9,z6,z512]),(0,[z1,z2,z9,z1568,z5,z6]),(0,[z1,z2,z3,z9,z958,z6])],[(0,[z1,z2,z9,z1569,z5,z6])],[(0,[z0,z39,z170,z9,z5,z6]),(0,[z1,z2,z3,z9,z5,z1570]),(0,[z1,z2,z9,z5,z6,z1571]),(0,[z1,z2,z1572,z9,z5,z6])],[(0,[z1,z2,z3,z1573,z5,z6]),(0,[z98,z2,z99,z5,z69,z6]),(0,[z1,z2,z3,z5,z1574,z6]),(0,[z1,z2,z390,z210,z5,z6]),(0,[z1,z2,z9,z1575,z5,z6]),(0,[z1,z2,z630,z19,z5,z71])]],
   [[(0,[z1,z11,z2,z9,z129,z6]),(0,[z1,z1576,z2,z3,z9,z6]),(0,[z1,z2,z9,z1577,z5,z6]),(0,[z298,z1,z2,z64,z5,z6]),(0,[z1,z30,z9,z33,z105,z6]),(0,[z1,z11,z2,z9,z5,z511]),(0,[z1,z1578,z2,z9,z5,z6])],[(0,[z1,z2,z3,z9,z5,z1579]),(0,[z37,z1,z3,z9,z449,z6]),(0,[z1,z2,z16,z509,z5,z6]),(0,[z1,z82,z2,z9,z702,z6]),(0,[z1,z2,z196,z9,z5,z69])],[(0,[z1,z2,z9,z33,z129,z6]),(0,[z1,z2,z1580,z9,z5,z6]),(0,[z98,z2,z3,z303,z5,z6]),(0,[z1,z1581,z2,z9,z5,z6]),(0,[z1,z82,z480,z4,z5,z6]),(0,[z1,z2,z9,z5,z6,z1582])],[(0,[z1,z2,z290,z4,z5,z6]),(0,[z1,z9,z5,z69,z449,z6]),(0,[z1,z2,z3,z1583,z5,z6]),(0,[z1,z82,z2,z509,z5,z6]),(0,[z1,z82,z2,z9,z5,z142]),(0,[z1,z2,z9,z5,z60,z6]),(0,[z1,z2,z169,z9,z33,z6])],[(0,[z1,z2,z3,z1243,z5,z6]),(0,[z1,z2,z64,z5,z363,z6]),(0,[z1,z2,z3,z64,z45,z46]),(0,[z1,z2,z9,z959,z600,z6])],[(0,[z1,z2,z3,z1584,z5,z6]),(0,[z1,z82,z2,z9,z5,z125]),(0,[z1,z2,z9,z5,z1340,z125]),(0,[z1,z2,z9,z5,z6,z1585]),(0,[z1,z30,z336,z9,z105,z6])],[(0,[z1,z1460,z2,z9,z129,z6]),(0,[z1,z554,z3,z64,z5,z6]),(0,[z140,z2,z8,z122,z5,z6]),(0,[z1,z2,z9,z33,z499,z6]),(0,[z1,z2,z64,z5,z69,z6]),(0,[z1,z1376,z2,z3,z5,z6]),(0,[z1,z2,z1586,z9,z5,z6]),(0,[z1,z2,z1587,z9,z5,z6])],[(0,[z21,z2,z3,z4,z17,z6]),(0,[z1,z2,z3,z9,z6,z1560])],[(0,[z1,z2,z3,z209,z5,z28]),(0,[z1,z2,z3,z9,z830,z6]),(0,[z22,z2,z359,z9,z57,z6]),(0,[z1,z2,z9,z5,z1588,z6]),(0,[z1,z2,z9,z1589,z5,z6]),(0,[z1,z2,z9,z5,z1590,z6])],[(0,[z37,z1,z455,z2,z9,z6]),(0,[z1,z8,z9,z348,z5,z6]),(0,[z1,z2,z9,z5,z6,z1591])],[(0,[z1,z2,z9,z5,z1168,z6]),(0,[z184,z2,z3,z122,z5,z6])],[(0,[z1,z2,z3,z64,z5,z6]),(1,[z2,z1044,z9,z5,z6]),(0,[z1,z1592,z2,z9,z5,z6]),(0,[z120,z1,z8,z64,z5,z6]),(0,[z1,z2,z9,z1593,z5,z6]),(0,[z1,z1057,z2,z3,z4,z5])],[(0,[z1,z2,z3,z296,z5,z28]),(0,[z1,z2,z8,z9,z600,z6]),(0,[z1,z2,z3,z9,z5,z1250]),(0,[z1,z1115,z2,z3,z9,z6]),(0,[z1,z2,z9,z33,z5,z797]),(0,[z1,z2,z3,z5,z6,z1594])],[(0,[z21,z2,z3,z9,z830,z6]),(0,[z2,z3,z9,z5,z6,z815]),(0,[z1,z8,z353,z9,z5,z6]),(0,[z1,z306,z2,z4,z5,z6]),(0,[z1,z2,z271,z64,z5,z6]),(0,[z1,z2,z1595,z9,z5,z6])],[(0,[z1,z2,z1596,z9,z5,z6]),(0,[z1,z1597,z2,z9,z5,z6]),(0,[z119,z2,z8,z9,z5,z280]),(0,[z1,z2,z4,z224,z5,z6]),(0,[z1,z89,z3,z64,z5,z48]),(0,[z1,z82,z2,z1209,z5,z6]),(0,[z1,z82,z1204,z9,z5,z6]),(0,[z1,z1598,z3,z9,z5,z6])],[(0,[z1,z2,z134,z64,z5,z6]),(0,[z1,z2,z3,z1599,z5,z6]),(0,[z1,z2,z9,z5,z69,z563]),(0,[z1,z41,z3,z64,z5,z6]),(0,[z1,z2,z9,z1600,z5,z6]),(0,[z1,z2,z1601,z9,z5,z6]),(0,[z1,z1602,z3,z9,z5,z6]),(0,[z309,z1,z3,z64,z5,z6]),(0,[z1,z2,z9,z5,z1603,z6]),(0,[z1,z2,z9,z1053,z5,z6]),(0,[z1,z2,z1604,z9,z5,z6]),(0,[z1,z2,z3,z958,z58,z6])]],
   [[(0,[z1,z2,z3,z9,z1605,z6]),(0,[z1,z2,z465,z64,z5,z6]),(0,[z1,z115,z9,z5,z6,z208]),(0,[z1,z569,z2,z9,z369,z6]),(0,[z1,z2,z1606,z9,z5,z6])],[(0,[z1,z201,z3,z9,z53,z67]),(0,[z1,z3,z9,z5,z6,z731]),(0,[z1,z2,z9,z245,z152,z6]),(0,[z1,z2,z1371,z33,z5,z6]),(0,[z1,z2,z3,z1607,z5,z6])],[(0,[z52,z126,z3,z9,z5,z6]),(0,[z1,z2,z24,z412,z5,z6]),(0,[z1,z2,z292,z44,z5,z6]),(0,[z1,z2,z1608,z9,z5,z6]),(0,[z1,z82,z2,z1218,z5,z6]),(0,[z1,z2,z9,z1609,z5,z6])],[(1,[z2,z3,z9,z830,z6]),(0,[z1,z1610,z2,z9,z5,z6]),(0,[z1,z552,z3,z4,z5,z6]),(0,[z1,z2,z9,z5,z1611,z6]),(0,[z476,z2,z9,z5,z558,z6]),(0,[z1,z2,z9,z5,z212,z91]),(0,[z1,z2,z3,z9,z45,z46])],[(0,[z1,z2,z1612,z9,z5,z6]),(0,[z1,z2,z1613,z9,z5,z6]),(0,[z1,z2,z3,z1614,z5,z6]),(0,[z1,z9,z18,z5,z69,z6]),(0,[z1,z2,z9,z5,z1615,z6]),(0,[z1616,z1,z2,z9,z5,z6])],[(0,[z1,z317,z2,z4,z5,z6]),(0,[z1,z2,z1617,z9,z5,z6]),(0,[z1,z187,z8,z9,z5,z6]),(0,[z1,z2,z55,z4,z5,z6]),(0,[z1,z532,z3,z64,z5,z6])],[(0,[z1,z1618,z3,z9,z5,z6]),(0,[z1,z3,z64,z4,z5,z6]),(0,[z1,z2,z592,z9,z600,z6]),(0,[z1,z2,z23,z416,z5,z6]),(0,[z1,z193,z2,z3,z699,z5])],[(0,[z1,z3,z9,z5,z48,z110]),(0,[z1,z2,z3,z1619,z5,z6]),(0,[z1,z2,z214,z183,z5,z6]),(0,[z1,z2,z3,z112,z5,z6]),(0,[z1,z104,z465,z9,z5,z6]),(0,[z1,z201,z8,z9,z53,z6]),(0,[z14,z1,z193,z63,z2,z3])],[(0,[z1,z2,z1620,z9,z5,z6]),(0,[z1,z340,z82,z2,z5,z6]),(0,[z1,z2,z1621,z9,z5,z6]),(0,[z1,z2,z3,z1292,z5,z6])],[(0,[z1,z1622,z2,z3,z9,z5]),(0,[z1,z3,z9,z53,z832,z6]),(0,[z1,z2,z1623,z9,z5,z6])],[(0,[z98,z2,z3,z767,z5,z6]),(0,[z1,z2,z3,z9,z5,z1624]),(0,[z1,z1625,z2,z9,z5,z6]),(0,[z74,z1,z2,z16,z9,z5]),(0,[z1,z1626,z2,z3,z5,z6]),(0,[z1,z2,z9,z5,z1627,z6])],[(0,[z1,z2,z9,z1628,z5,z6]),(0,[z1,z2,z9,z1629,z5,z6]),(0,[z1,z2,z127,z117,z5,z6]),(0,[z1,z2,z16,z9,z6,z77]),(0,[z1,z11,z2,z4,z5,z6])],[(0,[z1,z2,z475,z205,z5,z6]),(0,[z1,z2,z271,z9,z5,z6])],[(0,[z21,z340,z2,z3,z17,z6]),(0,[z1,z2,z169,z4,z33,z6]),(0,[z14,z1,z2,z3,z9,z489])],[],[(0,[z1,z1630,z3,z9,z5,z6]),(0,[z1,z159,z9,z5,z425,z6]),(0,[z1,z2,z465,z9,z5,z6]),(0,[z1,z2,z1454,z4,z5,z6]),(0,[z1,z2,z1456,z4,z5,z6]),(0,[z1,z89,z271,z9,z5,z48]),(0,[z1,z193,z82,z2,z5,z78]),(0,[z226,z1,z9,z5,z6,z208])]],
   [[(0,[z1,z317,z9,z18,z5,z6]),(0,[z1,z2,z9,z931,z5,z6]),(0,[z1,z2,z143,z9,z5,z91])],[(0,[z1,z2,z1481,z9,z5,z6]),(0,[z1,z2,z3,z9,z1631,z6]),(0,[z1,z2,z1632,z3,z5,z6]),(0,[z1,z7,z2,z4,z5,z6]),(0,[z1,z130,z2,z9,z105,z6]),(0,[z1,z2,z8,z9,z5,z142]),(0,[z1,z2,z9,z369,z5,z6])],[(0,[z1,z2,z3,z5,z1633,z6]),(0,[z1,z246,z2,z33,z5,z6]),(0,[z1,z2,z1634,z9,z5,z6]),(0,[z1,z2,z336,z4,z5,z6]),(0,[z1,z2,z9,z1635,z5,z6]),(0,[z1,z2,z1636,z9,z5,z6])],[(0,[z1,z2,z3,z1637,z5,z6]),(0,[z1,z2,z8,z9,z5,z125]),(0,[z1,z1638,z2,z3,z9,z6]),(0,[z1639,z1,z2,z9,z5,z6]),(0,[z1,z566,z3,z64,z5,z6])],[(0,[z0,z39,z3,z64,z5,z6]),(0,[z1,z2,z9,z1640,z5,z6])],[(0,[z1,z2,z3,z1641,z5,z6]),(0,[z21,z1,z130,z2,z9,z6]),(0,[z1,z2,z1642,z9,z5,z6]),(0,[z1,z2,z1643,z9,z5,z6]),(0,[z1,z82,z2,z9,z116,z6])],[(0,[z1,z2,z3,z9,z1644,z6]),(0,[z98,z2,z99,z33,z5,z6]),(0,[z1,z2,z153,z9,z5,z6]),(0,[z1,z2,z3,z90,z600,z6]),(0,[z1,z602,z82,z2,z9,z6])],[(0,[z1,z2,z170,z9,z129,z6]),(0,[z1,z317,z2,z9,z5,z508]),(0,[z1,z2,z9,z1645,z5,z6]),(0,[z1,z2,z9,z479,z5,z343]),(0,[z1,z193,z2,z3,z696,z5])],[(0,[z1,z2,z3,z4,z1134,z5]),(0,[z1,z2,z9,z5,z6,z1646])],[(0,[z1,z215,z3,z4,z5,z6]),(0,[z1,z1647,z2,z9,z5,z6]),(0,[z1,z2,z4,z86,z5,z6]),(0,[z1,z1648,z2,z9,z5,z6]),(0,[z1,z2,z169,z9,z136,z6]),(0,[z1,z338,z11,z2,z4,z5]),(0,[z1,z310,z2,z3,z4,z5]),(0,[z1,z2,z1649,z9,z5,z6]),(0,[z1,z2,z1650,z9,z5,z6])],[(0,[z74,z1,z2,z3,z9,z105]),(0,[z1,z2,z3,z183,z5,z508]),(0,[z1,z2,z3,z9,z931,z6])],[(0,[z233,z672,z2,z9,z5,z6]),(0,[z1,z1651,z2,z9,z5,z6]),(0,[z1,z2,z9,z5,z897,z155])],[(0,[z52,z126,z3,z4,z5,z6]),(0,[z1,z2,z1652,z9,z5,z6]),(0,[z1,z82,z2,z9,z185,z6]),(0,[z119,z2,z203,z9,z5,z280]),(0,[z1,z2,z15,z33,z94,z6])],[(0,[z1,z540,z82,z2,z9,z6]),(0,[z1,z2,z1653,z9,z5,z6]),(0,[z98,z2,z8,z99,z5,z6]),(0,[z1,z11,z2,z9,z5,z508]),(0,[z1,z130,z2,z15,z9,z6]),(0,[z1,z2,z64,z33,z5,z6]),(0,[z1,z2,z64,z5,z60,z6]),(0,[z1,z2,z9,z33,z5,z856]),(0,[z1,z2,z3,z1654,z5,z6])],[(0,[z1,z2,z190,z5,z69,z6]),(0,[z1,z2,z9,z5,z1655,z6]),(0,[z1,z2,z391,z5,z69,z6])],[(0,[z1,z2,z9,z5,z1656,z6]),(0,[z1,z2,z1657,z9,z5,z6]),(0,[z1,z2,z9,z33,z5,z508]),(0,[z1,z1658,z2,z9,z5,z6])]],
   [[(0,[z1,z2,z3,z5,z1659,z6]),(0,[z1,z2,z1660,z9,z5,z6]),(0,[z1,z1424,z2,z9,z5,z6])],[(0,[z1,z2,z863,z9,z5,z6]),(0,[z2,z3,z9,z835,z5,z6]),(0,[z1661,z2,z3,z9,z5,z6]),(0,[z1,z548,z2,z3,z45,z5])],[(0,[z1,z11,z2,z5,z448,z6]),(0,[z1,z2,z766,z8,z9,z5]),(0,[z1,z2,z1024,z3,z5,z6]),(0,[z1,z89,z2,z9,z5,z343]),(0,[z1,z2,z9,z1662,z5,z6]),(0,[z1,z2,z1663,z9,z5,z6])],[(0,[z1,z2,z9,z845,z5,z6]),(0,[z1,z2,z9,z1664,z5,z6]),(0,[z1241,z1,z2,z3,z64,z5]),(0,[z1,z2,z1665,z3,z5,z6]),(0,[z1,z2,z1666,z9,z5,z6]),(0,[z14,z1,z548,z2,z3,z149])],[(0,[z1,z160,z16,z9,z5,z6]),(0,[z1,z2,z33,z5,z1633,z6]),(0,[z1,z11,z2,z9,z5,z69]),(0,[z228,z14,z1,z2,z9,z149])],[(0,[z1,z2,z3,z15,z958,z6])],[(0,[z1,z2,z1667,z9,z5,z6]),(0,[z21,z74,z1,z2,z3,z9]),(0,[z1,z2,z9,z1668,z5,z6]),(0,[z1,z2,z3,z64,z6,z512]),(0,[z1,z158,z3,z4,z5,z6]),(0,[z1,z2,z276,z64,z5,z6]),(0,[z1,z36,z3,z9,z5,z48])],[(0,[z1,z2,z1669,z9,z5,z6]),(0,[z1,z2,z1670,z9,z5,z6]),(0,[z1,z159,z3,z9,z5,z48]),(0,[z1,z2,z16,z92,z5,z6]),(0,[z1,z2,z9,z5,z1671,z6])],[(0,[z1,z2,z286,z4,z5,z6])],[(0,[z1672,z1,z2,z3,z9,z6]),(0,[z1,z2,z1673,z9,z5,z6]),(0,[z1,z2,z9,z5,z1674,z6]),(0,[z1,z82,z2,z92,z5,z6]),(0,[z1,z2,z1675,z9,z5,z6]),(0,[z1,z2,z132,z505,z5,z6]),(0,[z1,z2,z1676,z9,z5,z6]),(0,[z1,z11,z2,z9,z5,z361])],[(0,[z1,z2,z9,z5,z26,z6]),(0,[z1,z7,z2,z9,z5,z69]),(0,[z1,z2,z1677,z9,z5,z6]),(0,[z1,z1678,z2,z9,z5,z6]),(0,[z1,z82,z2,z19,z5,z71]),(0,[z1,z2,z3,z1679,z5,z6]),(0,[z1,z2,z9,z5,z1680,z6])],[(0,[z1,z2,z3,z1681,z5,z6]),(0,[z1,z30,z3,z391,z105,z6]),(0,[z1,z2,z9,z5,z1682,z6]),(0,[z1,z2,z68,z614,z5,z6]),(0,[z1,z2,z3,z1683,z5,z6])],[(0,[z1,z2,z1684,z9,z5,z6]),(0,[z119,z2,z231,z9,z5,z280]),(0,[z1,z2,z4,z1423,z5,z6]),(0,[z1,z2,z3,z64,z5,z734]),(0,[z496,z178,z2,z9,z5,z6]),(0,[z1,z2,z1685,z9,z5,z6])],[(0,[z1,z1421,z2,z9,z265,z6]),(0,[z1,z2,z1686,z9,z5,z6]),(0,[z1,z7,z2,z9,z5,z389]),(0,[z1,z2,z8,z9,z6,z895]),(0,[z607,z1,z2,z3,z5,z221]),(0,[z1,z201,z3,z9,z832,z6]),(0,[z1,z2,z9,z33,z595,z6])],[(0,[z1,z16,z8,z9,z5,z6]),(0,[z120,z1,z599,z9,z5,z6]),(0,[z1,z1687,z2,z9,z5,z6]),(0,[z1,z2,z1688,z9,z5,z6]),(0,[z14,z1,z2,z3,z9,z753])],[(0,[z1,z2,z1689,z9,z5,z6]),(0,[z1,z2,z1643,z4,z5,z6]),(0,[z1,z2,z3,z50,z108,z6]),(0,[z1,z82,z2,z614,z5,z6]),(1,[z1,z2,z9,z795,z6]),(0,[z1,z2,z1359,z33,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 479) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 479).take 472) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 951).take 473) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1424).take 318) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1742)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [479, 472, 473, 318] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 92).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 92).take 90).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 182).take 96).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 278).take 96).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 374).take 89).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 463).take 49).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [92, 90, 96, 96, 89, 49] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_nil pcend))))))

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

end PEqualNP.Outside.L_meta_123100

theorem PEqualNP.Outside.L_meta_123100 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132928 * 2 ^ 32 + 3936938496) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132928 * 2 ^ 32 + 3936938496) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_123100.solve