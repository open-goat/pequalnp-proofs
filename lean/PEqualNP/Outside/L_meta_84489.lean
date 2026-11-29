import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84489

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
  Nat.testBit (3936922280 * 2 ^ 32 + 3936921736) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x540004a19a0334d5#64 ++ 0xfffc3ffffe1fffff#64 : BitVec 128),
   (0xa801d25444e88a2a#64 ++ 0xffbfd27447e88e3f#64 : BitVec 128),
   (0x310ae3186970d34c#64 ++ 0x32cfe39879f0f3cc#64 : BitVec 128),
   (0xc087781e81bd03b0#64 ++ 0xc0effc1f81ff03f0#64 : BitVec 128),
   (0x0057bfe001deec00#64 ++ 0x030fffe001fffc00#64 : BitVec 128),
   (0x003bffff76000000#64 ++ 0x000bfffffe000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 9]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0002601801300300 0x00cfe01801f003c0

def z1 : W := mkw 0x003bffff77300300 0x00cffffffff003c0

def z2 : W := mkw 0x0057bfe001deec00 0x030fffe001fffc00

def z3 : W := mkw 0x310ae3186970d34c 0x32cfe39879f0f3cc

def z4 : W := mkw 0x540004a19a0334d5 0xfffc3ffffe1fffff

def z5 : W := mkw 0xa801d25444e88a2a 0xffbfd27447e88e3f

def z6 : W := mkw 0xc087781e81bd03b0 0xc0effc1f81ff03f0

def z7 : W := mkw 0x00073ca0019e2400 0x030fffe001fffc00

def z8 : W := mkw 0x003bffff76000000 0x000bfffffe000000

def z9 : W := mkw 0x1400000008023445 0x3f1000000000fc0f

def z10 : W := mkw 0x003bfb5e64000000 0x0003c00000000000

def z11 : W := mkw 0x8801104404880822 0xcd30106406080c33

def z12 : W := mkw 0xa83bffff76e88a2a 0xffbfffffffe88e3f

def z13 : W := mkw 0x0028401f76000000 0x0000001ffe000000

def z14 : W := mkw 0xb90bf35c6df8db6e 0xfffff3fc7ff8ffff

def z15 : W := mkw 0x4086280a81150190 0x00402c0b801701c0

def z16 : W := mkw 0x54000000880334d5 0xfff40000001fffff

def z17 : W := mkw 0x8087781e01bc0320 0x0003c00001e00000

def z18 : W := mkw 0x0003781e00000000 0x000bfc1f80000000

def z19 : W := mkw 0x000004a112000000 0x00083ffffe000000

def z20 : W := mkw 0x000bf35c64000000 0x000bf3fc7e000000

def z21 : W := mkw 0x003887e176000000 0x000003e07e000000

def z22 : W := mkw 0x113bffff7f105144 0x004bfffffe1071c0

def z23 : W := mkw 0x000ae31860000000 0x000be39878000000

def z24 : W := mkw 0x313bffff7f70d34c 0x32cffffffff0f3cc

def z25 : W := mkw 0xc087781e81bd03b0 0xc0e7c00001ff03f0

def z26 : W := mkw 0x40d62daa81176590 0x00402d8b801771c0

def z27 : W := mkw 0x311bfff86970d34c 0x32cffff879f0f3cc

def z28 : W := mkw 0x4087781e81150190 0x004bfc1f801701c0

def z29 : W := mkw 0x54562da19b1774d5 0x00402d8bb81771c0

def z30 : W := mkw 0x5457bfe19bdffcd5 0xffffffffffffffff

def z31 : W := mkw 0x00073800019c0000 0x000ffc0001ff0000

def z32 : W := mkw 0xc0d7fffe81ffefb0 0xc3efffff81fffff0

def z33 : W := mkw 0x550a25a9bb1375d5 0x00402d8bb81771c0

def z34 : W := mkw 0x750ae7b9fb73f7dd 0xffffffffffffffff

def z35 : W := mkw 0x0000000000000000 0xffbc127446088e3f

def z36 : W := mkw 0xa801d25444e88a2a 0x0003c00001e00000

def z37 : W := mkw 0x310883006840d04c 0x320003807800f00c

def z38 : W := mkw 0x110aa3082950d144 0x024fe38839f0f1c0

def z39 : W := mkw 0xe887fa5ec5fd8bba 0xfffffe7fc7ff8fff

def z40 : W := mkw 0x750887a1fa43f4dd 0xfffc3ffffe1fffff

def z41 : W := mkw 0xcc0114e5968b2cb3 0xcd301c67860f0c33

def z42 : W := mkw 0x00311ce716000000 0x00001c6786000000

def z43 : W := mkw 0x310a21082970d34c 0x32c4218839f0f3cc

def z44 : W := mkw 0x0044000001deec00 0x0304000001fffc00

def z45 : W := mkw 0x003a2dab32000000 0x00002d8bb8000000

def z46 : W := mkw 0x000004a000022400 0x030c3fe0001ffc00

def z47 : W := mkw 0x000196e000caac00 0x030fffe001fffc00

def z48 : W := mkw 0xfc01d6f5deebbeff 0xffffffffffffffff

def z49 : W := mkw 0x140004a11a023445 0x3f1003e07e00fc0f

def z50 : W := mkw 0x8001501400a80220 0xc0afd01401e80230

def z51 : W := mkw 0x280082404440880a 0x3f10026046008c0f

def z52 : W := mkw 0x0000000112000000 0x0000001ffe000000

def z53 : W := mkw 0x750ae318e973f7dd 0xffffe39879ffffff

def z54 : W := mkw 0x007fffff77deec00 0x030ffffffffffc00

def z55 : W := mkw 0x547fffffffdffcd5 0xffffffffffffffff

def z56 : W := mkw 0x2000000000608208 0x3284000001e0820c

def z57 : W := mkw 0x0001924000c88800 0x030fd26001e88c00

def z58 : W := mkw 0xc0d7bfe681dfecb0 0xc32fffe781fffc30

def z59 : W := mkw 0x544404a19bdffcd5 0xfffc3fffffffffff

def z60 : W := mkw 0x003887e176000000 0x00083ffffe000000

def z61 : W := mkw 0x00551ce001deec00 0x03041c6001fffc00

def z62 : W := mkw 0x310000000970d34c 0x32c4000001f0f3cc

def z63 : W := mkw 0x0000000000000000 0x0000000000000000

def z64 : W := mkw 0xa801d25444e88a2a 0x3f13c26047e08c0f

def z65 : W := mkw 0x540004a19a0334d5 0x3f502febfe17fdcf

def z66 : W := mkw 0xa857fff445feee2a 0xffbffff447fffe3f

def z67 : W := mkw 0x54000000880334d5 0xfffc3c1f801fffff

def z68 : W := mkw 0x00559ee000ceac00 0x030fde6001ef8c00

def z69 : W := mkw 0xc0bffffff68d00b0 0xc02bfffffe0f0030

def z70 : W := mkw 0x210ae3186170c308 0x0003c00001e00000

def z71 : W := mkw 0x540000019a0110d5 0xfcf0001ffe0003ff

def z72 : W := mkw 0x010a210821104100 0x0000000000000000

def z73 : W := mkw 0x110a210829105144 0x00402188381071c0

def z74 : W := mkw 0xc080401e802103b0 0xc0e0001f800003f0

def z75 : W := mkw 0x002844bf76000000 0x00083ffffe000000

def z76 : W := mkw 0xa829d25f76e88a2a 0xffbfd27fffe88e3f

def z77 : W := mkw 0x007fffff77166400 0x000bfffffe177000

def z78 : W := mkw 0x8087781e01bc0320 0x000ffc0001ff0000

def z79 : W := mkw 0x1000000008001044 0x00402188381071c0

def z80 : W := mkw 0x4000000080010090 0xc0ec3c1f801f03f0

def z81 : W := mkw 0x80bffb5e65bc0320 0x0003c00001e00000

def z82 : W := mkw 0x005087e00042ec00 0x030003e00000fc00

def z83 : W := mkw 0x4086681a81350390 0x00cfec1b81f703c0

def z84 : W := mkw 0x750000008973f7dd 0xfff4000001ffffff

def z85 : W := mkw 0xfc87feffdfffbfff 0xffffffffffffffff

def z86 : W := mkw 0x0013fffe00000000 0x000bffff80000000

def z87 : W := mkw 0x540004a0880334d5 0xfffc3fe0001fffff

def z88 : W := mkw 0x283bffff7640880a 0x3f1bfffffe008c0f

def z89 : W := mkw 0xa800401444e88a2a 0xffb4001447e88e3f

def z90 : W := mkw 0xa83bfb5e64e88a2a 0x0003c00001e00000

def z91 : W := mkw 0xa87fffff77feee2a 0xffbffffffffffe3f

def z92 : W := mkw 0x0057fffe01deec00 0x030fffff81fffc00

def z93 : W := mkw 0x440004a192032491 0xcd301c67860f0c33

def z94 : W := mkw 0x0044000001166400 0x0000000000177000

def z95 : W := mkw 0xc0bf7dbfb3bd03b0 0xc0effd9fb9ff03f0

def z96 : W := mkw 0x0057bb4001dcc800 0x0003c00001e00000

def z97 : W := mkw 0x1000000008001044 0xfffc33fc7e18ffff

def z98 : W := mkw 0x54000000880334d5 0x00400000001771c0

def z99 : W := mkw 0x0002280a00000000 0x00002c0b80000000

def z100 : W := mkw 0x1002a3000950d044 0x32cfe39879f0f3cc

def z101 : W := mkw 0x2800c25044608a0a 0x3f9fc27047e08e0f

def z102 : W := mkw 0xc084000081bd03b0 0xc0e4000001ff03f0

def z103 : W := mkw 0xa801104404e88a2a 0xffb4106407e88e3f

def z104 : W := mkw 0xa800c25444608a2a 0xffb0027446008e3f

def z105 : W := mkw 0x0001924000c88800 0xffbfd27447e88e3f

def z106 : W := mkw 0x00311ce716000000 0x00083ffffe000000

def z107 : W := mkw 0x310a61186930534c 0x30c02198781073cc

def z108 : W := mkw 0x310ae3186970d34c 0x3203c38079e0f00c

def z109 : W := mkw 0xf18ffb1ee9fdd3fc 0xf2efff9ff9fff3fc

def z110 : W := mkw 0x000004a112000000 0xffbc3ffffe088e3f

def z111 : W := mkw 0x003a6dbf76000000 0x00002d9ffe000000

def z112 : W := mkw 0x0057bfe001dcc800 0x000bffe001e00000

def z113 : W := mkw 0x0001d25444000000 0x000bd27446000000

def z114 : W := mkw 0x2000401040200208 0x308000104000020c

def z115 : W := mkw 0x000ae3186150c000 0x020fe39879f0f000

def z116 : W := mkw 0x4400000192010091 0xcc30000786000033

def z117 : W := mkw 0xa80040144420022a 0xfcb000144600023f

def z118 : W := mkw 0xb90ae31c6d70d36e 0xfeffe39c7ff0f3ff

def z119 : W := mkw 0x2857bfe045deec0a 0x3f1fffe047fffc0f

def z120 : W := mkw 0x0013bfe000000000 0x000bffe000000000

def z121 : W := mkw 0x2002e3104170c208 0x328fe39041f0f20c

def z122 : W := mkw 0x103bffff7e001044 0x32cffffffe10f3cc

def z123 : W := mkw 0x3102a3000970d34c 0x32cfe38001f0f3cc

def z124 : W := mkw 0x0029d25f76000000 0x000bd27ffe000000

def z125 : W := mkw 0x00562da001166400 0x00002d8000177000

def z126 : W := mkw 0x2000c21040608208 0xffbfd27447e88e3f

def z127 : W := mkw 0x4000000080010090 0xc0e40000001f03f0

def z128 : W := mkw 0x54000000880334d5 0xfffc1274461fffff

def z129 : W := mkw 0xf184000089fdd3fc 0xf2e4000001fff3fc

def z130 : W := mkw 0x000004a112000000 0x00001c6786000000

def z131 : W := mkw 0xa001d21440e88228 0xf2afd21441e8823c

def z132 : W := mkw 0x0002a3000150c000 0x020fe38001f0f000

def z133 : W := mkw 0x0000000000000000 0x00083c1f80000000

def z134 : W := mkw 0x0057bfe0008e2c00 0x010bffe0000f0c00

def z135 : W := mkw 0x390ae3586d70db4e 0x3fdfe3f87ff0ffcf

def z136 : W := mkw 0x0000401e00000000 0x0000001f80000000

def z137 : W := mkw 0xd480401f9a2113f5 0xfcf0001ffe0003ff

def z138 : W := mkw 0x00573da0019e6400 0x000ffd8001ff7000

def z139 : W := mkw 0x003bbfeb32000000 0x000bffebb8000000

def z140 : W := mkw 0x540004a19a0334d5 0xff301fe7fe0ffc3f

def z141 : W := mkw 0x8003781e00a80220 0xc0affc1f81e80230

def z142 : W := mkw 0x0008830060000000 0x0000038078000000

def z143 : W := mkw 0xc0877cbe81bf27b0 0xc3efffff81fffff0

def z144 : W := mkw 0xc087fa5ec5bd03b0 0xc0effe7fc7ff03f0

def z145 : W := mkw 0xc083781e802103b0 0xc0ebfc1f800003f0

def z146 : W := mkw 0xa851d7f444eaee2a 0xffbfd3f447e8fe3f

def z147 : W := mkw 0x8001501400a80220 0xffbfd27447e88e3f

def z148 : W := mkw 0xd4877cbf9bbf37f5 0xffffffffffffffff

def z149 : W := mkw 0x00551ce0008e2c00 0x01001c60000f0c00

def z150 : W := mkw 0x310840186820134c 0x30c00018780003cc

def z151 : W := mkw 0xe887781ec5bd03ba 0xfcfffc1fc7ff03ff

def z152 : W := mkw 0x80851806008c0020 0x0000000000000000

def z153 : W := mkw 0xb95ffffc6dfeff6e 0xfffffffc7fffffff

def z154 : W := mkw 0x315ffff869feff4c 0x33cffff879ffffcc

def z155 : W := mkw 0x7400c6b1da63b6dd 0xffffffffffffffff

def z156 : W := mkw 0x007e2dab33166400 0x00002d8bb8177000

def z157 : W := mkw 0xc085501481bd03b0 0xc0efd01401ff03f0

def z158 : W := mkw 0xc0851806808d00b0 0xc0201c07800f0030

def z159 : W := mkw 0x8800000000880822 0xcd30000000080c33

def z160 : W := mkw 0x8800000404000022 0xcc30000406000033

def z161 : W := mkw 0x00540ca000062400 0x00000c0000070000

def z162 : W := mkw 0x317fffff7ffeff4c 0x33cfffffffffffcc

def z163 : W := mkw 0xfc3bfffffeebbeff 0xffffffffffffffff

def z164 : W := mkw 0x310ae3186840d04c 0x320be3987800f00c

def z165 : W := mkw 0x883bffff76880822 0xcd3bfffffe080c33

def z166 : W := mkw 0x110a611829305344 0x00cfe19839f073c0

def z167 : W := mkw 0x0000000000000000 0x0008127446000000

def z168 : W := mkw 0xc0bffffff7bd03b0 0xc0efffffffff03f0

def z169 : W := mkw 0x145087e11a42fc45 0x3f1003e07e00fc0f

def z170 : W := mkw 0x0057bfe001166400 0x000bffe000177000

def z171 : W := mkw 0x2000c21040608208 0x328fc21041e0820c

def z172 : W := mkw 0xd487781e89bf37f5 0xfffffc1f81ffffff

def z173 : W := mkw 0xa803f35445f8ca2a 0xffbff3f447f8fe3f

def z174 : W := mkw 0x002b781f76000000 0x000bfc1ffe000000

def z175 : W := mkw 0xa887fa5e45fc8b2a 0xffbfd27447e88e3f

def z176 : W := mkw 0x540004a19a0334d5 0x00402d8bb81771c0

def z177 : W := mkw 0x0000000000000000 0x00cc2018001003c0

def z178 : W := mkw 0x0000000000022400 0x03040000001ffc00

def z179 : W := mkw 0x003b3def36000000 0x00003defbe000000

def z180 : W := mkw 0x003bfb5e64000000 0x000bfc1f80000000

def z181 : W := mkw 0xa801d25444e88a2a 0x328fc21041e0820c

def z182 : W := mkw 0x213bfb5e6570c308 0x0003c00001e00000

def z183 : W := mkw 0xc086601881bd03b0 0xc0efe01801ff03f0

def z184 : W := mkw 0x007fffff77dcc800 0x000bffffffe00000

def z185 : W := mkw 0x0046a30001deec00 0x030fe38001fffc00

def z186 : W := mkw 0x007ffffe65deec00 0x030fffe001fffc00

def z187 : W := mkw 0x310ae3186970d34c 0xfffff3fc7ff8ffff

def z188 : W := mkw 0xa845d25445feee2a 0xffbfd27447fffe3f

def z189 : W := mkw 0x1000000008001044 0x32cc23987810f3cc

def z190 : W := mkw 0x4000000080010090 0xfffc3e7fc61f8fff

def z191 : W := mkw 0x000004a000000000 0x00083fe000000000

def z192 : W := mkw 0x540004a19a0334d5 0xcd703defbe1f7df3

def z193 : W := mkw 0x8001501400a80220 0x0003c00001e00000

def z194 : W := mkw 0x0001d25444c88800 0x030fd27447e88c00

def z195 : W := mkw 0x313887e17e40d04c 0x320003e07e00f00c

def z196 : W := mkw 0x000ae7b972000000 0x000bfffffe000000

def z197 : W := mkw 0xa857fff445feee2a 0x030fffe001fffc00

def z198 : W := mkw 0xa80000000020022a 0xfcb000000000023f

def z199 : W := mkw 0x0057bb4001dcc800 0x030fd26001e88c00

def z200 : W := mkw 0xfc01d254ccebbeff 0xffffd27447ffffff

def z201 : W := mkw 0x540004a19a0334d5 0x00483ffffe1771c0

def z202 : W := mkw 0x0003fa5e44000000 0x000bfe7fc6000000

def z203 : W := mkw 0x0057bfe113deec00 0x030ffffffffffc00

def z204 : W := mkw 0x5413bfe19a0334d5 0xfffffffffe1fffff

def z205 : W := mkw 0x550a25a9bb1375d5 0xfffc3ffffe1fffff

def z206 : W := mkw 0x0057bfe001deec00 0xffbffff447fffe3f

def z207 : W := mkw 0x0028000176000000 0x000000007e000000

def z208 : W := mkw 0x540004a19a0334d5 0xfff41c67861fffff

def z209 : W := mkw 0xa800000000e88a2a 0xffb4000001e88e3f

def z210 : W := mkw 0x002ae31f76000000 0x000be39ffe000000

def z211 : W := mkw 0x0001100000880000 0x000fd00001e80000

def z212 : W := mkw 0x0002a7a00152e400 0x030fffe001fffc00

def z213 : W := mkw 0xc0c7781e81ffefb0 0xc3effc1f81fffff0

def z214 : W := mkw 0xc081501e80a903b0 0xc0efd01f81e803f0

def z215 : W := mkw 0x310a60186930134c 0x30cfe01879f003cc

def z216 : W := mkw 0x0013bb4000000000 0x0003c00000000000

def z217 : W := mkw 0x003bffff76000000 0x0003ed8bb8000000

def z218 : W := mkw 0x0002200001100000 0x000fe00001f00000

def z219 : W := mkw 0x00751ce7168e2c00 0x01001c67860f0c00

def z220 : W := mkw 0x143887e17e023445 0x3f1003e07e00fc0f

def z221 : W := mkw 0x0028000b32000000 0x0000000bb8000000

def z222 : W := mkw 0xc0d7fb5e81fdcbb0 0xc0effc1f81ff03f0

def z223 : W := mkw 0xe880401ec42103ba 0xfcf0001fc60003ff

def z224 : W := mkw 0x44551ce1928f2c91 0xcd301c67860f0c33

def z225 : W := mkw 0x00037cbf12000000 0x000bfffffe000000

def z226 : W := mkw 0x00395cff76000000 0x00001c7ffe000000

def z227 : W := mkw 0xc086681e813503b0 0xc0e02c1f801703f0

def z228 : W := mkw 0xd484000089bf37f5 0xfff4000001ffffff

def z229 : W := mkw 0x003aafeb76000000 0x00002febfe000000

def z230 : W := mkw 0x4400000080032491 0xcd300000000f0c33

def z231 : W := mkw 0x0045924001deec00 0x030fd26001fffc00

def z232 : W := mkw 0x310ae7b97b70d34c 0x32cffffffff0f3cc

def z233 : W := mkw 0x0002a3000150c000 0x0003c00001e00000

def z234 : W := mkw 0x003bfffe64000000 0x000bffe000000000

def z235 : W := mkw 0x4087380a819d0190 0x004ffc0b81ff01c0

def z236 : W := mkw 0x3108c3186860d34c 0x32c003987800f3cc

def z237 : W := mkw 0x110a210829105144 0x32cc23987810f3cc

def z238 : W := mkw 0x215ffb5861fccb08 0x0003c00001e00000

def z239 : W := mkw 0xa801501400e88a2a 0xffbfd01401e88e3f

def z240 : W := mkw 0x005487e001deec00 0x030403e001fffc00

def z241 : W := mkw 0xbc01d6f55eeabe6f 0xffbfd3f47fe8fe3f

def z242 : W := mkw 0x283887e17640880a 0x3f1003e07e008c0f

def z243 : W := mkw 0x00300ca312000000 0x00000c0380000000

def z244 : W := mkw 0x3157bfe009feff4c 0x33cfffe001ffffcc

def z245 : W := mkw 0xc086280a81bd03b0 0xc0e42c0b81ff03f0

def z246 : W := mkw 0x0038c7ff76000000 0x000003fffe000000

def z247 : W := mkw 0xd48044bf9a2337f5 0xfffc3ffffe1fffff

def z248 : W := mkw 0x0052a7e00152ec00 0x030fe3e001f0fc00

def z249 : W := mkw 0x3000c2104860924c 0x32cfe39879f0f3cc

def z250 : W := mkw 0xe8bffffff7fd8bba 0xffffffffffff8fff

def z251 : W := mkw 0x40bffffff7150190 0x004bfffffe1701c0

def z252 : W := mkw 0x5444000089dffcd5 0xfff4000001ffffff

def z253 : W := mkw 0x003fffff779c0000 0x000fffffffff0000

def z254 : W := mkw 0x0007bb0001dcc000 0x020fff8001fff000

def z255 : W := mkw 0x0003781e01300300 0x00cffc1f81f003c0

def z256 : W := mkw 0x003aefbb72000000 0x000bef9bf8000000

def z257 : W := mkw 0xb18ffb1e69fcd36c 0x32cfe39879f0f3cc

def z258 : W := mkw 0xa801924000e88a2a 0xffbfd26001e88e3f

def z259 : W := mkw 0xc0af781ff7bd03b0 0xc0effc1fffff03f0

def z260 : W := mkw 0xdc0114e59e8b3cf7 0xfffc3ffffe1fffff

def z261 : W := mkw 0x54862cab9b1735d5 0x00402d8bb81771c0

def z262 : W := mkw 0x007fbfeb33deec00 0x030fffebb9fffc00

def z263 : W := mkw 0x000004a112000000 0x00002d8bb8000000

def z264 : W := mkw 0x540004a19a0334d5 0xfff42d8bb81fffff

def z265 : W := mkw 0x310bf35869f8db4c 0x33cff3f879f8ffcc

def z266 : W := mkw 0xfd0bf7fdfffbffff 0xffffffffffffffff

def z267 : W := mkw 0x0000401000200200 0x008fc01001e00200

def z268 : W := mkw 0x0002200801100100 0x00402008001001c0

def z269 : W := mkw 0x50000000880110d4 0xf2ec3f9ff81ff3fc

def z270 : W := mkw 0x0039d7f576000000 0x000bd3f47e000000

def z271 : W := mkw 0x000004a112022400 0x030c3ffffe1ffc00

def z272 : W := mkw 0x4084000081150190 0x00400000001701c0

def z273 : W := mkw 0x00573de0019e6c00 0x01003de0001f7c00

def z274 : W := mkw 0x0057bfe001deec00 0x0303c3e001e0fc00

def z275 : W := mkw 0x313aefbb7b70d34c 0x32cfef9bf9f0f3cc

def z276 : W := mkw 0xc0800006800100b0 0xc020000780000030

def z277 : W := mkw 0x0000c21040000000 0x000bc21040000000

def z278 : W := mkw 0x007fffff768e2c00 0x010bfffffe0f0c00

def z279 : W := mkw 0x00040000019c0000 0x0004000001ff0000

def z280 : W := mkw 0xe884000081fd8bba 0xfff4000001ff8fff

def z281 : W := mkw 0x005083400040c800 0x0000000000000000

def z282 : W := mkw 0x315ae7f86972ff4c 0x33cfe3f879f0ffcc

def z283 : W := mkw 0x54073ca19b9f34d5 0xffffffffffffffff

def z284 : W := mkw 0xc4851ca7928f24b1 0xcd301c67860f0c33

def z285 : W := mkw 0xb93bffff7ff8db6e 0xfffffffffff8ffff

def z286 : W := mkw 0x0013bfe112000000 0x000bfffffe000000

def z287 : W := mkw 0xa801d6f556e88a2a 0xffbfffffffe88e3f

def z288 : W := mkw 0x540004a19a0334d5 0xfff003fffe00ffff

def z289 : W := mkw 0xc097fffe81bd03b0 0xc0efffff81ff03f0

def z290 : W := mkw 0xc087380081bd03b0 0xc0effc0001ff03f0

def z291 : W := mkw 0x5457bfe089dffcd5 0xffffffe001ffffff

def z292 : W := mkw 0x310ffb1869fcd34c 0x32cfff9879fff3cc

def z293 : W := mkw 0x00399fe776000000 0x00001fe7fe000000

def z294 : W := mkw 0x80bfffff77bc0320 0x000bffffffe00000

def z295 : W := mkw 0xc084401e81bd03b0 0xc0e4001f81ff03f0

def z296 : W := mkw 0x8084000001bc0320 0x0000000001e00000

def z297 : W := mkw 0x0057fff445deec00 0x030ffff447fffc00

def z298 : W := mkw 0x0013bfe000c88800 0x030fffe001e88c00

def z299 : W := mkw 0x4080000a80010190 0x0040000b800001c0

def z300 : W := mkw 0xec01d6f5d6ebaebb 0xffbfde77c7ef8e3f

def z301 : W := mkw 0x005087e00042ec00 0x030c3fe0001ffc00

def z302 : W := mkw 0x8801d25444880822 0xcd3bd27446080c33

def z303 : W := mkw 0x280000000040880a 0x3f10000000008c0f

def z304 : W := mkw 0x54037cbf9a0334d5 0xfffffffffe1fffff

def z305 : W := mkw 0x310ae7b86972f74c 0x33cffff879ffffcc

def z306 : W := mkw 0x315eefb86976f74c 0x32cfef9879f7f3cc

def z307 : W := mkw 0xa83bffff76e88a2a 0x000bffffffe00000

def z308 : W := mkw 0x0047380001deec00 0x030ffc0001fffc00

def z309 : W := mkw 0x3144000009feff4c 0x33c4000001ffffcc

def z310 : W := mkw 0x0008401860000000 0x0000001878000000

def z311 : W := mkw 0x8080401e00200320 0x0000000000000000

def z312 : W := mkw 0x0000000000000000 0x3f10026046008c0f

def z313 : W := mkw 0x310800006800104c 0x300000007800000c

def z314 : W := mkw 0x4057bfe081dfec90 0xc3efffff81fffff0

def z315 : W := mkw 0x5401d6f5de0334d5 0xfffffffffe1fffff

def z316 : W := mkw 0x2057fff041feee08 0x338ffff041fffe0c

def z317 : W := mkw 0x00559fe000ceec00 0x03001fe0000ffc00

def z318 : W := mkw 0xf188401ee82113fc 0xf0e0001ff80003fc

def z319 : W := mkw 0xc087781e81bd03b0 0xfffffe7fc7ff8fff

def z320 : W := mkw 0x54000000880110d5 0xfcf00000000003ff

def z321 : W := mkw 0x0000401800200300 0x00c00018000003c0

def z322 : W := mkw 0x0053bfe00042ec00 0x030bffe00000fc00

def z323 : W := mkw 0xa801501444a8022a 0xfcbfd01447e8023f

def z324 : W := mkw 0x310aa3006950d04c 0x320fe38079f0f00c

def z325 : W := mkw 0x0001d25444000000 0x0003c00000000000

def z326 : W := mkw 0x40073800819d0090 0xc0effc1f81ff03f0

def z327 : W := mkw 0x0057bfe001deec00 0x0003ed8001f77000

def z328 : W := mkw 0x007fbfe177deec00 0x030fffe07ffffc00

def z329 : W := mkw 0xa801d2544420022a 0xfcbbd2744600023f

def z330 : W := mkw 0x210ae3186170c308 0x00cfe01801f003c0

def z331 : W := mkw 0x0000000000000000 0xfcb000144600023f

def z332 : W := mkw 0x0031184604000000 0x0000000000000000

def z333 : W := mkw 0x210ae3186170c308 0x000be39879e00000

def z334 : W := mkw 0xc0fffffff7ffefb0 0xc3effffffffffff0

def z335 : W := mkw 0x000bfb1e60000000 0x000bff9ff8000000

def z336 : W := mkw 0xfc004015de2112ff 0xfcf0001ffe0003ff

def z337 : W := mkw 0x3108c2186860934c 0x32cfc21879e083cc

def z338 : W := mkw 0xfc00000088ebbeff 0xfff4000001ffffff

def z339 : W := mkw 0x8003701c01b80320 0xc0eff01c01f803f0

def z340 : W := mkw 0x5428401ffe0110d5 0xfcf0001ffe0003ff

def z341 : W := mkw 0x0057bb4001deec00 0x0307c00001fffc00

def z342 : W := mkw 0x007bffff7642ec00 0x030bfffffe00fc00

def z343 : W := mkw 0xc087380e819d01b0 0xc0603c0f801f01f0

def z344 : W := mkw 0x1108010028005044 0x0000018038007000

def z345 : W := mkw 0x44311ce796032491 0xcd301c67860f0c33

def z346 : W := mkw 0x8087781e01bc0320 0xc0afd01401e80230

def z347 : W := mkw 0x8000401400200220 0xc0a0001400000230

def z348 : W := mkw 0x0002601801300300 0x0003c00001e00000

def z349 : W := mkw 0xc0851806808d00b0 0xc0ec3c1f801f03f0

def z350 : W := mkw 0x1000000008001044 0x32c400000010f3cc

def z351 : W := mkw 0x310bf35c6d70d34c 0x32cff3fc7ff0f3cc

def z352 : W := mkw 0x8857bfe405deec22 0xcf3fffe407fffc33

def z353 : W := mkw 0x0013bfe00150c000 0x020fffe001f0f000

def z354 : W := mkw 0xa80040144420022a 0x0000000000000000

def z355 : W := mkw 0x007887e17642ec00 0x030003e07e00fc00

def z356 : W := mkw 0xb901d2544df8db6e 0xffffd27447f8ffff

def z357 : W := mkw 0xb908401c6c20136e 0xfcf0001c7e0003ff

def z358 : W := mkw 0x543bfffffe0334d5 0xfffffffffe1fffff

def z359 : W := mkw 0x310000000820134c 0x30c00000000003cc

def z360 : W := mkw 0x0000000000000000 0xcd30106406080c33

def z361 : W := mkw 0x0000000000000000 0xffb4000000088e3f

def z362 : W := mkw 0xc0bbfffff62103b0 0xc0ebfffffe0003f0

def z363 : W := mkw 0x543a2dabba0334d5 0xfffc3ffffe1fffff

def z364 : W := mkw 0x54311ce79e0334d5 0xfffc3ffffe1fffff

def z365 : W := mkw 0x2001d25040e88a08 0x338fd27041e88e0c

def z366 : W := mkw 0x4084080280050090 0x00000c0380070000

def z367 : W := mkw 0xe887fa5ec5fd8bba 0xc0effc1f81ff03f0

def z368 : W := mkw 0x310883006970d34c 0x32c4038079f0f3cc

def z369 : W := mkw 0x2801d2544440880a 0x3f1bd27446008c0f

def z370 : W := mkw 0x0057bfe001deec00 0x0103dc6001ef0c00

def z371 : W := mkw 0xe885da56c4ed8aba 0xffbfde77c7ef8e3f

def z372 : W := mkw 0x2108401860200308 0x0000000000000000

def z373 : W := mkw 0x54862cab9b1735d5 0xfffc3ffffe1fffff

def z374 : W := mkw 0x140004a11a023445 0x3f183ffffe00fc0f

def z375 : W := mkw 0x440004a192032491 0xffbc1e77c60f8e3f

def z376 : W := mkw 0x718eeb1ae975d3dc 0x32cfef9bf9f7f3cc

def z377 : W := mkw 0xc085180681bd03b0 0xc0e41c0781ff03f0

def z378 : W := mkw 0x1100000009105144 0x00400000001071c0

def z379 : W := mkw 0x80d7fb5e01fccb20 0x0003c00001e00000

def z380 : W := mkw 0x310ae3186970d34c 0x0043e18839f071c0

def z381 : W := mkw 0x1002601809301344 0x32cfe39879f0f3cc

def z382 : W := mkw 0x542844bffe0334d5 0xfffc3ffffe1fffff

def z383 : W := mkw 0x315ffb5869fcdb4c 0x32cfe39879f0f3cc

def z384 : W := mkw 0x210ae3186170c308 0x020fe38001f0f000

def z385 : W := mkw 0x003bffff76c88800 0x030fffffffe88c00

def z386 : W := mkw 0xf187781e89fdd3fc 0xf2effc1f81fff3fc

def z387 : W := mkw 0x540004a19a0334d5 0x32cc2f9bf817f3cc

def z388 : W := mkw 0xc887785e85bd0bb2 0xcdfffc7f87ff0ff3

def z389 : W := mkw 0xb801d2544ce89a6e 0xfffff3fc7ff8ffff

def z390 : W := mkw 0xa801924444c8882a 0xff30126446088c3f

def z391 : W := mkw 0x0028401e64000000 0x0000000000000000

def z392 : W := mkw 0x313bffff7e20134c 0x30cbfffffe0003cc

def z393 : W := mkw 0x88551ce4048e2c22 0xcd301c64060f0c33

def z394 : W := mkw 0xd087781e89bd13f4 0xf2efff9ff9fff3fc

def z395 : W := mkw 0x0056290001144000 0x0000000000000000

def z396 : W := mkw 0xa80040144420022a 0xffbc127446088e3f

def z397 : W := mkw 0x0031def756000000 0x000bde77c6000000

def z398 : W := mkw 0x003004e116000000 0x0000006006000000

def z399 : W := mkw 0x0057bb4001dcc800 0x000ffc0001ff0000

def z400 : W := mkw 0x0000401444000000 0x0000001446000000

def z401 : W := mkw 0x1000000008001044 0x30c00018780003cc

def z402 : W := mkw 0x200ae31860608208 0x328fe39879e0820c

def z403 : W := mkw 0x210883006040c008 0x0000000000000000

def z404 : W := mkw 0xe087fa1ec1fd83b8 0xf2effe1fc1ff83fc

def z405 : W := mkw 0x0057bb4001dcc800 0x020fe38001f0f000

def z406 : W := mkw 0x803bffff76a80220 0xc0afffffffe80230

def z407 : W := mkw 0x00562da001166400 0x030c3fe0001ffc00

def z408 : W := mkw 0x000004a112000000 0x000003e07e000000

def z409 : W := mkw 0x540264b99b3337d5 0xffffffffffffffff

def z410 : W := mkw 0x390883406c40d84e 0x3f1003e07e00fc0f

def z411 : W := mkw 0x0000000000000000 0x0008239878000000

def z412 : W := mkw 0x003bffff7750c000 0x020ffffffff0f000

def z413 : W := mkw 0x0013bfe000022400 0x030fffe0001ffc00

def z414 : W := mkw 0x440004a192032491 0xcdfc3c7f861f0ff3

def z415 : W := mkw 0xfc0044b5de2336ff 0xfffc3ffffe1fffff

def z416 : W := mkw 0x310883006840d04c 0x32cc23987810f3cc

def z417 : W := mkw 0xa828401f7620022a 0xfcb0001ffe00023f

def z418 : W := mkw 0xc8851846848d08b2 0xcd301c67860f0c33

def z419 : W := mkw 0xf18ae31ee971d3fc 0xf2efe39ff9f0f3fc

def z420 : W := mkw 0xa18ffb1e61fcc328 0x0003c00001e00000

def z421 : W := mkw 0x000004a000022400 0x00002d8000177000

def z422 : W := mkw 0xc4877cbf93bf27b1 0xcdfffc7f87ff0ff3

def z423 : W := mkw 0x0800004004000802 0x0d10006006000c03

def z424 : W := mkw 0x003bffff76022400 0x030ffffffe1ffc00

def z425 : W := mkw 0x003bbfe176000000 0x000bffe07e000000

def z426 : W := mkw 0x0020000716000000 0x0000000786000000

def z427 : W := mkw 0xc0d77dbe81bf67b0 0xc0effd9f81ff73f0

def z428 : W := mkw 0x4002601881310390 0xc0effc1f81ff03f0

def z429 : W := mkw 0x312ae31f7f70d34c 0x32cfe39ffff0f3cc

def z430 : W := mkw 0x8087781e01bc0320 0x000bfc1f81e00000

def z431 : W := mkw 0x003bfb5e64000000 0x000be39878000000

def z432 : W := mkw 0xc084000081bd03b0 0xc0ec3c1f81ff03f0

def z433 : W := mkw 0x000083000040c000 0x020003800000f000

def z434 : W := mkw 0x75084019fa2113dd 0xfcf0001ffe0003ff

def z435 : W := mkw 0x003b7dbf32000000 0x000bfd9fb8000000

def z436 : W := mkw 0x543bfffffe0110d5 0xfcfbfffffe0003ff

def z437 : W := mkw 0x3c0086e15e42bc4f 0x3f1003e07e00fc0f

def z438 : W := mkw 0xb10bf31c69f8d36c 0xf2eff39c79f8f3fc

def z439 : W := mkw 0x001087e000000000 0x000003e000000000

def z440 : W := mkw 0x54000000880334d5 0xfffc2398781fffff

def z441 : W := mkw 0xd4bfffffffbf37f5 0xffffffffffffffff

def z442 : W := mkw 0x0003781e00000000 0x0003c00000000000

def z443 : W := mkw 0xc087fb1e81fdc3b0 0xc2efff9f81fff3f0

def z444 : W := mkw 0x1000000008001044 0x320003807800f00c

def z445 : W := mkw 0x0007781801bc0300 0x00cffc1801ff03c0

def z446 : W := mkw 0x4457bfe193dfec91 0xcf3fffe787fffc33

def z447 : W := mkw 0xf98ffb5eedfddbfe 0xffffffffffffffff

def z448 : W := mkw 0x350ae7b97b72f74d 0x3fdfe3f87ff0ffcf

def z449 : W := mkw 0xc087781e808d00b0 0xc02bfc1f800f0030

def z450 : W := mkw 0xfc0004a19aebbeff 0xfffc3fffffffffff

def z451 : W := mkw 0x0000000000000000 0x000c3c00001f0000

def z452 : W := mkw 0xc0d7bfe081ffefb0 0xc3efffe001fffff0

def z453 : W := mkw 0x285087e04442ec0a 0x3f1003e04600fc0f

def z454 : W := mkw 0x00122da000000000 0x00002d8000000000

def z455 : W := mkw 0x440004a192032491 0xcd383ffffe0f0c33

def z456 : W := mkw 0xa800824044e88a2a 0xffb4026047e88e3f

def z457 : W := mkw 0x003bfb5f76000000 0x0003c01ffe000000

def z458 : W := mkw 0x0001d6f556000000 0x000bfffffe000000

def z459 : W := mkw 0x003a2dab32000000 0x00083ffffe000000

def z460 : W := mkw 0x540004a19a0334d5 0xc0ec3d9fb81f73f0

def z461 : W := mkw 0xa801d25444e88a2a 0xcd33d06407e80c33

def z462 : W := mkw 0x213bffff7770c308 0x000bffffffe00000

def z463 : W := mkw 0xc087781e81bd03b0 0xc023dc0781ef0030

def z464 : W := mkw 0x140000011a001045 0x3c1000007e00000f

def z465 : W := mkw 0xa803f25c45f88b2a 0xfffff27c47f88fff

def z466 : W := mkw 0xd4851ca79a8f34f5 0xfffc3ffffe1fffff

def z467 : W := mkw 0x310840186820134c 0x32cc23987810f3cc

def z468 : W := mkw 0xc085581680ad02b0 0xc0afdc1781ef0230

def z469 : W := mkw 0x0001d25444000000 0xffbfd27446088e3f

def z470 : W := mkw 0xf58fffbffbfff7fd 0xffffffffffffffff

def z471 : W := mkw 0x040004a112022401 0x0d10006006000c03

def z472 : W := mkw 0xe887781e81fd8bba 0xfffffc1f81ff8fff

def z473 : W := mkw 0x0044000001dcc800 0x0000000001e00000

def z474 : W := mkw 0x540000019a0110d5 0xfffc127ffe088fff

def z475 : W := mkw 0x003ae7f976000000 0x000be3f87e000000

def z476 : W := mkw 0xc0800000802103b0 0xc0e00000000003f0

def z477 : W := mkw 0xe885d254c5fd8bba 0xffffd27447ff8fff

def z478 : W := mkw 0x007ffb5e65dcc800 0x0003c00001e00000

def z479 : W := mkw 0x004404a001deec00 0x030c3fe001fffc00

def z480 : W := mkw 0x5402a7a19b53f4d5 0xffffffffffffffff

def z481 : W := mkw 0x0038834064000000 0x0000000000000000

def z482 : W := mkw 0x315887e06842fc4c 0x330003e07800fc0c

def z483 : W := mkw 0xc0b77cff97bd03b0 0xc0effc7f87ff03f0

def z484 : W := mkw 0x00440000008e2c00 0x01000000000f0c00

def z485 : W := mkw 0x143bffff7e023445 0x3f1bfffffe00fc0f

def z486 : W := mkw 0x2000c21040608208 0x0003c00001e00000

def z487 : W := mkw 0xc001501480a902b0 0xc0effc1f81ff03f0

def z488 : W := mkw 0xc080401e802103b0 0xc0ec3c1f801f03f0

def z489 : W := mkw 0x310840186970d34c 0x32c4001879f0f3cc

def z490 : W := mkw 0xf18ee318e9fdd3fc 0xf2efe39879fff3fc

def z491 : W := mkw 0x0000824000408800 0x0300026000008c00

def z492 : W := mkw 0x0000824044000000 0x0000026046000000

def z493 : W := mkw 0x540000019a0110d5 0xfefc239ffe10f3ff

def z494 : W := mkw 0x0000000000000000 0x020c23800010f000

def z495 : W := mkw 0xc0877cbf93bd03b0 0xc0efffffffff03f0

def z496 : W := mkw 0x4000000080010090 0x00402c0b801701c0

def z497 : W := mkw 0x3128401f7e20134c 0x30c0001ffe0003cc

def z498 : W := mkw 0x203bffff76608208 0x328fffffffe0820c

def z499 : W := mkw 0xb90bf35c6df8db6e 0x32cfe39879f0f3cc

def z500 : W := mkw 0x2002e21841708308 0x32cfe21841f083cc

def z501 : W := mkw 0x4003781e80010090 0xc0effc1f801f03f0

def z502 : W := mkw 0x540ae7b9fa0334d5 0xfffffffffe1fffff

def z503 : W := mkw 0x540004a19a0334d5 0xfff403e07e1fffff

def z504 : W := mkw 0x1057bfe009defc44 0x33cffff879ffffcc

def z505 : W := mkw 0x8801924404c88822 0xcf3fd26407e88c33

def z506 : W := mkw 0xc0b51ce7968d00b0 0xc0201c67860f0030

def z507 : W := mkw 0x540196e19acbbcd5 0xffffffffffffffff

def z508 : W := mkw 0x005ffff861deec00 0x030ffff879fffc00

def z509 : W := mkw 0x8000000000a80220 0xc0a4000001e80230

def z510 : W := mkw 0x400004a192010090 0xc0ec3ffffe1f03f0

def z511 : W := mkw 0x314ee31869feff4c 0x33cfe39879ffffcc

def z512 : W := mkw 0x543a2dabba0334d5 0x00402d8bb81771c0

def z513 : W := mkw 0x750ae7b9fb73f7dd 0x32cfef9bf9f7f3cc

def z514 : W := mkw 0x003bffff76000000 0xffbffffffe088e3f

def z515 : W := mkw 0xa800c21040e88a2a 0xffbfc21041e88e3f

def z516 : W := mkw 0xa800c2144460822a 0xfebfc21447e0823f

def z517 : W := mkw 0x280000004400000a 0x3c1000004600000f

def z518 : W := mkw 0x0056afa00156e400 0x020fef8001f7f000

def z519 : W := mkw 0xa83bffff7620022a 0xfcbbfffffe00023f

def z520 : W := mkw 0x0000000001300300 0x00c4000001f003c0

def z521 : W := mkw 0x8001100400880020 0xc020100400080030

def z522 : W := mkw 0x313bfb5e6d70d34c 0x32cfe39879f0f3cc

def z523 : W := mkw 0x54562da19b1774d5 0xfffc3ffffe1fffff

def z524 : W := mkw 0xf1bffffffffdd3fc 0xf2effffffffff3fc

def z525 : W := mkw 0x0077bfe717deec00 0x030fffe787fffc00

def z526 : W := mkw 0x000ae31861300300 0x00cfe39879f003c0

def z527 : W := mkw 0x0017bfe0019c0000 0x000fffe001ff0000

def z528 : W := mkw 0x0003b34001d8c800 0x030ff3e001f8fc00

def z529 : W := mkw 0x40d7bfea81dfed90 0x034fffeb81fffdc0

def z530 : W := mkw 0x7c0086e1de43bcdf 0xfffc3ffffe1fffff

def z531 : W := mkw 0x313bffff7e40d04c 0x320bfffffe00f00c

def z532 : W := mkw 0xc082601e813103b0 0xc0efe01f81f003f0

def z533 : W := mkw 0xc087781e81bd03b0 0x0043ec0b81f701c0

def z534 : W := mkw 0x8001d25400e88a20 0xc3afd27401e88e30

def z535 : W := mkw 0x0013fff444000000 0x000bfff446000000

def z536 : W := mkw 0xa800000000e88a2a 0x0000000001e00000

def z537 : W := mkw 0xc0a8401ff62103b0 0xc0e0001ffe0003f0

def z538 : W := mkw 0x443bfffff6032491 0xcd3bfffffe0f0c33

def z539 : W := mkw 0x540004a19a0110d5 0xfcf83ffffe0003ff

def z540 : W := mkw 0x000004a000022400 0xffbc3ff4461ffe3f

def z541 : W := mkw 0x00111ce000000000 0x00001c6000000000

def z542 : W := mkw 0xd4877cbf9bbf37f5 0xc0effd9fb9ff73f0

def z543 : W := mkw 0x753bffffff73f7dd 0xffffffffffffffff

def z544 : W := mkw 0x310aa3086950d14c 0x324023887810f1cc

def z545 : W := mkw 0x1108000828001144 0x00400008380001c0

def z546 : W := mkw 0x00073800019c0000 0x0003c00001e00000

def z547 : W := mkw 0xa801d25444e88a2a 0x030fd26001e88c00

def z548 : W := mkw 0x0057fff801feef00 0x03cffff801ffffc0

def z549 : W := mkw 0x543887e1fe0334d5 0xfffc3ffffe1fffff

def z550 : W := mkw 0x2000820040408008 0x320002004000800c

def z551 : W := mkw 0x001bfff860000000 0x000bfff878000000

def z552 : W := mkw 0x140004a11a023445 0x3fdc23f87e10ffcf

def z553 : W := mkw 0xa813fff444e88a2a 0xffbffff447e88e3f

def z554 : W := mkw 0x8801104404880822 0x0000000000000000

def z555 : W := mkw 0x54551ce19a8f3cd5 0xfffc3ffffe1fffff

def z556 : W := mkw 0x400004a080032490 0xc3ec3fff801ffff0

def z557 : W := mkw 0x310260180970d34c 0x32cfe01801f0f3cc

def z558 : W := mkw 0xa855def444eeae2a 0xffbfde7447ef8e3f

def z559 : W := mkw 0x215ffff861feef08 0x030fffe001fffc00

def z560 : W := mkw 0x0002a30000000000 0x000be38000000000

def z561 : W := mkw 0x0001501400000000 0x000bd01400000000

def z562 : W := mkw 0xd487781f9bbd13f5 0xfcfffc1fffff03ff

def z563 : W := mkw 0x000ae31860000000 0x0003c00000000000

def z564 : W := mkw 0xa800000000e88a2a 0xffbc127447e88e3f

def z565 : W := mkw 0x540000019a0334d5 0xfff4001ffe1fffff

def z566 : W := mkw 0x0007781e019c0000 0x000ffc1f81ff0000

def z567 : W := mkw 0x210ae3186170c308 0x328fc21041e0820c

def z568 : W := mkw 0xa90bf35c65f8cb2a 0x0003c00001e00000

def z569 : W := mkw 0x003a290a20000000 0x0000000000000000

def z570 : W := mkw 0xe881d25ec4e98bba 0xffffd27fc7e88fff

def z571 : W := mkw 0x00562da001deec00 0x03042d8001fffc00

def z572 : W := mkw 0xa807fa5445fc8a2a 0xffbffe7447ff8e3f

def z573 : W := mkw 0x0001180600000000 0x00001c0780000000

def z574 : W := mkw 0x3100c2104970d34c 0x32cfc21041f0f3cc

def z575 : W := mkw 0x540004a19a0334d5 0x034c3febb81ffdc0

def z576 : W := mkw 0x8801104404880822 0xffbc127446088e3f

def z577 : W := mkw 0x0056afe00156ec00 0x03002fe00017fc00

def z578 : W := mkw 0x115e2da829167544 0x00402d88381771c0

def z579 : W := mkw 0xa801d25444e88a2a 0x000bd27447e00000

def z580 : W := mkw 0x8057fff401feee20 0xc3affff401fffe30

def z581 : W := mkw 0x8001d25444a80220 0xc0afd27447e80230

def z582 : W := mkw 0x004000000042ec00 0x030000000000fc00

def z583 : W := mkw 0x000a210820000000 0x0000218838000000

def z584 : W := mkw 0x88311ce716880822 0xcd301c6786080c33

def z585 : W := mkw 0xa803fa5e44e88a2a 0xffbffe7fc7e88e3f

def z586 : W := mkw 0xa801d25444e88a2a 0xc0afd01401e80230

def z587 : W := mkw 0xa844000001feee2a 0xffb4000001fffe3f

def z588 : W := mkw 0x100004a008023444 0x33cc3ff8781fffcc

def z589 : W := mkw 0x750ae319fb71d3dd 0xfeffe39ffff0f3ff

def z590 : W := mkw 0x543bfffffe0334d5 0x004bfffffe1771c0

def z591 : W := mkw 0x005004e000022c00 0x0100006000000c00

def z592 : W := mkw 0xe801d254c4e98aba 0xfffffe7fc7ff8fff

def z593 : W := mkw 0x0007ba4001dc8800 0x030ffe6001ff8c00

def z594 : W := mkw 0xa83bfb5e64e88a2a 0xffbfd27447e88e3f

def z595 : W := mkw 0xb909d3546ce8da6e 0xffbfd3f47fe8fe3f

def z596 : W := mkw 0x000004a000022400 0x01001c60000f0c00

def z597 : W := mkw 0x280082404440880a 0xffbc127446088e3f

def z598 : W := mkw 0xc0bffb5ee5bd03b0 0xc0effc1f81ff03f0

def z599 : W := mkw 0x40be2dabb3150190 0x00402d8bb81701c0

def z600 : W := mkw 0xa801505444a80a2a 0xfdb0107446080e3f

def z601 : W := mkw 0xa857fb5445fcca2a 0x0003c00001e00000

def z602 : W := mkw 0x350887a17a42f44d 0x3f1003e07e00fc0f

def z603 : W := mkw 0x4000000080010090 0xc0201c07800f0030

def z604 : W := mkw 0x140004a11a023445 0xffbc13f47e08fe3f

def z605 : W := mkw 0x403bfffff6010090 0xc0effffffe1f03f0

def z606 : W := mkw 0x440004a192032491 0x00000c0380070000

def z607 : W := mkw 0x518e290aa91551d4 0x00402d8bb81771c0

def z608 : W := mkw 0xc0c4000081ffefb0 0xc3e4000001fffff0

def z609 : W := mkw 0x0000820000408000 0x020fc20001e08000

def z610 : W := mkw 0x310000000840d04c 0x320000000000f00c

def z611 : W := mkw 0x00551840008c0800 0x0000000000000000

def z612 : W := mkw 0x005197e000caec00 0x030fd3e001e8fc00

def z613 : W := mkw 0x540004a19a0334d5 0xfdf01c7ffe0f0fff

def z614 : W := mkw 0xd48404a19bbf37f5 0xfffc3fffffffffff

def z615 : W := mkw 0x00551ce0008e2c00 0x030c3fe0001ffc00

def z616 : W := mkw 0xe18ffb1ee1fdc3b8 0xc0effc1f81ff03f0

def z617 : W := mkw 0x80d7fffe01feef20 0x030fffe001fffc00

def z618 : W := mkw 0x8087781e01bc0320 0x00cfe01801f003c0

def z619 : W := mkw 0xa831def756e88a2a 0xffbfde77c7e88e3f

def z620 : W := mkw 0xfc01d255dee99aff 0xffffd27fffe88fff

def z621 : W := mkw 0x540004a19a0334d5 0xfcf02d9ffe1773ff

def z622 : W := mkw 0xc087781e81bd03b0 0xc0e3c01f81e003f0

def z623 : W := mkw 0x310ae3186820134c 0x30cbe398780003cc

def z624 : W := mkw 0x0033bfe716000000 0x000bffe786000000

def z625 : W := mkw 0x8801505404a80a22 0xcdbfd07407e80e33

def z626 : W := mkw 0x003bffff76000000 0x0003dc6786000000

def z627 : W := mkw 0x0000000000000000 0x328c02104000820c

def z628 : W := mkw 0x1457bfe11bdefc45 0x3f1fffe07ffffc0f

def z629 : W := mkw 0x3108c3106860d24c 0x328fc39079e0f20c

def z630 : W := mkw 0x000004a000022400 0x030003e00000fc00

def z631 : W := mkw 0x110ae31869105144 0x004be398781071c0

def z632 : W := mkw 0x0002601800000000 0x000be01800000000

def z633 : W := mkw 0x0001924000c88800 0x0003c00001e00000

def z634 : W := mkw 0x0002210001104000 0x0000218000107000

def z635 : W := mkw 0x750004a19b73f7dd 0xfffc3fffffffffff

def z636 : W := mkw 0x140004a11a023445 0x3f1c3fe07e1ffc0f

def z637 : W := mkw 0xf18f781ee9bd13fc 0xf0effc1ff9ff03fc

def z638 : W := mkw 0x0086280a01140100 0x0000000000000000

def z639 : W := mkw 0x280082404440880a 0x0000000000000000

def z640 : W := mkw 0x710ae318e971d3dc 0xf2efff9ff9fff3fc

def z641 : W := mkw 0x310bfb1e6970d34c 0x32cfff9ff9f0f3cc

def z642 : W := mkw 0x0001924000000000 0x000bd26000000000

def z643 : W := mkw 0xc087fa5e81fd8bb0 0xc3effe7f81ff8ff0

def z644 : W := mkw 0x0000000000c88800 0x0304000001e88c00

def z645 : W := mkw 0xc085581e80ad03b0 0xc0e01c1f800f03f0

def z646 : W := mkw 0x440004a192032491 0xcf3c3fe7861ffc33

def z647 : W := mkw 0x005005a000026400 0x0000018000007000

def z648 : W := mkw 0x003bfb5e64000000 0x000bd27446000000

def z649 : W := mkw 0x310ae3186970d34c 0x30c3c01879e003cc

def z650 : W := mkw 0x00573ce0019e2c00 0x010ffc6001ff0c00

def z651 : W := mkw 0xa90bf35c65f8cb2a 0xffbfd27447e88e3f

def z652 : W := mkw 0x140004a11a023445 0x0000018038007000

def z653 : W := mkw 0xc0840000808d00b0 0xc0200000000f0030

def z654 : W := mkw 0x0001104404000000 0x0000106406000000

def z655 : W := mkw 0x310ae3186970d34c 0x32c7c00001f0f3cc

def z656 : W := mkw 0x0000000000000000 0x030c126000088c00

def z657 : W := mkw 0x2801924044c8880a 0x3f1fd26047e88c0f

def z658 : W := mkw 0x0003380000000000 0x000bfc0000000000

def z659 : W := mkw 0x750844b9fa2337dd 0xfffc3ffffe1fffff

def z660 : W := mkw 0xd4d7ffff9bfffff5 0xffffffffffffffff

def z661 : W := mkw 0xc0d51ce6808f2cb0 0xc1201c67800f0c30

def z662 : W := mkw 0x4000000080010090 0xc0e0001f800003f0

def z663 : W := mkw 0x0000000000000000 0xc0ac101400080230

def z664 : W := mkw 0xa801d6f444eaae2a 0xffbffff447fffe3f

def z665 : W := mkw 0x5457bfe19bdffcd5 0x034fffebb9fffdc0

def z666 : W := mkw 0xd40154b59aab36f5 0xffffffffffffffff

def z667 : W := mkw 0x100004a11a001044 0x32cc3ffffe10f3cc

def z668 : W := mkw 0xa80bf35c64e88a2a 0xffbff3fc7fe88e3f

def z669 : W := mkw 0xb900000009f8db6e 0xfff4000001f8ffff

def z670 : W := mkw 0x100ae31868001044 0x32cfe3987810f3cc

def z671 : W := mkw 0xa857fb5445fcca2a 0xffbfd27447e88e3f

def z672 : W := mkw 0xd18f791ea9bd53f4 0xc0effd9fb9ff73f0

def z673 : W := mkw 0xb90ae31869f8db6e 0xffffe39879f8ffff

def z674 : W := mkw 0x315fbfe069defc4c 0x330fffe079fffc0c

def z675 : W := mkw 0xa857bfe001feee2a 0xffbfffe001fffe3f

def z676 : W := mkw 0x113a2dab3b105144 0x00402d8bb81071c0

def z677 : W := mkw 0x540000019a0110d5 0x0040000bb80001c0

def z678 : W := mkw 0x4086280a81150190 0xc0ec3c1f801f03f0

def z679 : W := mkw 0xf1dffffee9fffffc 0xf3effffff9fffffc

def z680 : W := mkw 0x003805a132000000 0x0000018038000000

def z681 : W := mkw 0x000000000150c000 0x0204000001f0f000

def z682 : W := mkw 0xc08ffb1ee1bd03b0 0xc0efff9ff9ff03f0

def z683 : W := mkw 0x00051800008c0000 0x00001c00000f0000

def z684 : W := mkw 0xa801d25444e88a2a 0xffb7c00001e88e3f

def z685 : W := mkw 0x0001104000880800 0x0100106000080c00

def z686 : W := mkw 0x0006280001140000 0x00002c0000170000

def z687 : W := mkw 0xc0873806819d00b0 0xc02ffc0781ff0030

def z688 : W := mkw 0xfc57fff5dffffeff 0xffffffffffffffff

def z689 : W := mkw 0x540000019a0110d5 0xfcfc3c1ffe1f03ff

def z690 : W := mkw 0x0002e3180170c300 0x02cfe39801f0f3c0

def z691 : W := mkw 0x210000000170c308 0x0000000001e00000

def z692 : W := mkw 0x545087e19a43fcd5 0xfffc3ffffe1fffff

def z693 : W := mkw 0xa887fa5e45fc8b2a 0x0003c00001e00000

def z694 : W := mkw 0x8007781401bc0220 0xc0affc1401ff0230

def z695 : W := mkw 0xe8d7fffec5ffefba 0xffffffffc7ffffff

def z696 : W := mkw 0xc0d77cfe81bf2fb0 0xc1effc7f81ff0ff0

def z697 : W := mkw 0xb909d25c6ce89b6e 0xffffd27c7fe88fff

def z698 : W := mkw 0x755ffff9fbffffdd 0xffffffffffffffff

def z699 : W := mkw 0xa801d25444e88a2a 0xfcb3c01447e0023f

def z700 : W := mkw 0x115fbfe829defd44 0x034fffe839fffdc0

def z701 : W := mkw 0x310000000970d34c 0x32cc239879f0f3cc

def z702 : W := mkw 0x00337cff16000000 0x000bfc7f86000000

def z703 : W := mkw 0x2001d25444608208 0x328fd27447e0820c

def z704 : W := mkw 0x313ae7f97f70d34c 0x32cfe3f87ff0f3cc

def z705 : W := mkw 0xa839d7f576e88a2a 0xffbfd3f47fe88e3f

def z706 : W := mkw 0x003bffff76000000 0x0003c3e07e000000

def z707 : W := mkw 0x390ae3186d70d34e 0x3edfe3987ff0f3cf

def z708 : W := mkw 0x007d5cff768e2c00 0x01001c7ffe0f0c00

def z709 : W := mkw 0x003aafab32000000 0x000bef8bb8000000

def z710 : W := mkw 0x80037cbf12a80220 0xffbfffffffe88e3f

def z711 : W := mkw 0x390ae3186970db4e 0x3fdfe39879f0ffcf

def z712 : W := mkw 0x003a2daf36000000 0x00002d8fbe000000

def z713 : W := mkw 0x007fbfef37deec00 0x030fffefbffffc00

def z714 : W := mkw 0x006c401f77deec00 0x0304001ffffffc00

def z715 : W := mkw 0x543bfb5eec0334d5 0xfff7c000001fffff

def z716 : W := mkw 0x310ae3186970d34c 0x30c3e19879f073cc

def z717 : W := mkw 0x0057bfe001deec00 0x03cffff801ffffc0

def z718 : W := mkw 0xa801da5644e88a2a 0xffbfde77c7e88e3f

def z719 : W := mkw 0x5445924089dffcd5 0xffffd27447ffffff

def z720 : W := mkw 0x75084019fa2113dd 0x30c0001bf80003cc

def z721 : W := mkw 0xfc01d6f4ccebbeff 0xfffffff447ffffff

def z722 : W := mkw 0x0044820001deec00 0x030fc20001fffc00

def z723 : W := mkw 0x6886aa4ac555899a 0x3f502e6bc6178dcf

def z724 : W := mkw 0x0057bb4001deec00 0x030fd26001fffc00

def z725 : W := mkw 0x00562da113166400 0x00083ffffe177000

def z726 : W := mkw 0xfc000000882112ff 0xfcf00000000003ff

def z727 : W := mkw 0xa8399fe776c8882a 0xff301fe7fe088c3f

def z728 : W := mkw 0xa909d25c64e88b2a 0xffbfd27447e88e3f

def z729 : W := mkw 0x315ae3586970db4c 0x32cfe39879f0f3cc

def z730 : W := mkw 0x003bffff76000000 0xcd3bfffffe080c33

def z731 : W := mkw 0x003bffff76200200 0x008fffffffe00200

def z732 : W := mkw 0x00388fe376000000 0x00000fe3fe000000

def z733 : W := mkw 0x300ae3186860924c 0x32cfe39879f0f3cc

def z734 : W := mkw 0x4000401080210290 0xc0effc1f81ff03f0

def z735 : W := mkw 0xc085581681bd03b0 0xc0efdc1781ff03f0

def z736 : W := mkw 0x0057bfe113deec00 0x030fffebb9fffc00

def z737 : W := mkw 0x110a210829105144 0x004fe18839f071c0

def z738 : W := mkw 0x0046a30001deec00 0x0307c00001fffc00

def z739 : W := mkw 0x2857bfe045deec0a 0xffbffff447fffe3f

def z740 : W := mkw 0x207fffff77feee08 0x338ffffffffffe0c

def z741 : W := mkw 0x540004a0880334d5 0xfffc3ff4461fffff

def z742 : W := mkw 0x003b7cff76000000 0x000bfc7ffe000000

def z743 : W := mkw 0xa801d25444e88a2a 0xffbff3fc7fe88e3f

def z744 : W := mkw 0x007fbfeb33deec00 0x030ffffffffffc00

def z745 : W := mkw 0x003bffff76880800 0x010bfffffe080c00

def z746 : W := mkw 0xb90ae3186970d36e 0xfeffe39879f0f3ff

def z747 : W := mkw 0xa83a2dab32e88a2a 0xffb42d8bb9e88e3f

def z748 : W := mkw 0x013a2dab33104100 0x00002d8bb8000000

def z749 : W := mkw 0x003a2dab32000000 0x00003defbe000000

def z750 : W := mkw 0xa8566db44536662a 0xfcb02d944617723f

def z751 : W := mkw 0x007fbfe777deec00 0x030fffe7fffffc00

def z752 : W := mkw 0x007fffff77deec00 0x000bfffffff77000

def z753 : W := mkw 0x283bffff76c8880a 0x3f1fffffffe88c0f

def z754 : W := mkw 0x002a681f76000000 0x00002c1ffe000000

def z755 : W := mkw 0x547e2dabbb1774d5 0x00402d8bb81771c0

def z756 : W := mkw 0x8877bfe717deec22 0xcf3fffe787fffc33

def z757 : W := mkw 0xa800c21040e88a2a 0xffbfd27447e88e3f

def z758 : W := mkw 0x355887e17a42fc4d 0x3f1003e07e00fc0f

def z759 : W := mkw 0x8001d25400e88a20 0xffbfd27447e88e3f

def z760 : W := mkw 0x0028401f76000000 0xfcb0001ffe00023f

def z761 : W := mkw 0x007e6dbf77166400 0x00002d9ffe177000

def z762 : W := mkw 0xc0bc87e1f7bd03b0 0xc0e403e07fff03f0

def z763 : W := mkw 0x002804ab32000000 0x00083ffffe000000

def z764 : W := mkw 0xa83bffff76608a2a 0xffbbfffffe008e3f

def z765 : W := mkw 0xc0d0c7fe8063efb0 0xc3e003ff8000fff0

def z766 : W := mkw 0x2828401f7600000a 0x3c10001ffe00000f

def z767 : W := mkw 0xf18d9b06e8cdd0fc 0xf2201f87f80ff03c

def z768 : W := mkw 0x2857bfe045deec0a 0x030fffe001fffc00

def z769 : W := mkw 0x00384cbf76000000 0x00000c1ffe000000

def z770 : W := mkw 0x44551ce1928f2c91 0x01001c63800f0c00

def z771 : W := mkw 0x54840000891735d5 0x00400000001771c0

def z772 : W := mkw 0x00473800019e6400 0x000ffc0001ff7000

def z773 : W := mkw 0x002004a716000000 0x00083ffffe000000

def z774 : W := mkw 0x003ae7ff76000000 0x000be3fffe000000

def z775 : W := mkw 0x003a2dab32000000 0x00082f9bf8000000

def z776 : W := mkw 0x5457bfe089dffcd5 0x034fffe001fffdc0

def z777 : W := mkw 0x4087380a819d0190 0x0043ec0b81f701c0

def z778 : W := mkw 0x007fbfeb77deec00 0x030fffebfffffc00

def z779 : W := mkw 0x003bffff77104000 0x000bfffffe107000

def z780 : W := mkw 0xa855da5444ec8a2a 0xffbfd27447e88e3f

def z781 : W := mkw 0x0007bfa001dee400 0x030fffe001fffc00

def z782 : W := mkw 0x990b314c2d985966 0xcd7031ec3e187df3

def z783 : W := mkw 0x00073800019e2400 0x030ffc0001fffc00

def z784 : W := mkw 0x003a6dbb32000000 0x000bed9bb8000000

def z785 : W := mkw 0x0013bfe112000000 0x000bffebb8000000

def z786 : W := mkw 0x7544000089ffffdd 0xfff4000001ffffff

def z787 : W := mkw 0x003bbfef76000000 0x00003feffe000000

def z788 : W := mkw 0x002844bf76022400 0x030c3ffffe1ffc00

def z789 : W := mkw 0xc08f781ee1bd03b0 0xc0effc1ff9ff03f0

def z790 : W := mkw 0xc08ee318e1bd03b0 0xc0efe39879ff03f0

def z791 : W := mkw 0x4003781e81310390 0xc0effc1f81ff03f0

def z792 : W := mkw 0x0000000112000000 0xfcb0001ffe00023f

def z793 : W := mkw 0x310aeb1a6970d34c 0x32cfef9bf9f0f3cc

def z794 : W := mkw 0x544000008843fcd5 0xfff40000001fffff

def z795 : W := mkw 0x94877cbf1bbe3765 0x3f13c3e07fe0fc0f

def z796 : W := mkw 0x0029501f76000000 0x000bd01ffe000000

def z797 : W := mkw 0xc0873806819d00b0 0xc0effc1f81ff03f0

def z798 : W := mkw 0x003bffff76408800 0x030bfffffe008c00

def z799 : W := mkw 0xcc311ce7968b2cb3 0xcd301c67860f0c33

def z800 : W := mkw 0x005197e000caec00 0x030fffe001fffc00

def z801 : W := mkw 0x100ae31869301344 0x32cfe39879f0f3cc

def z802 : W := mkw 0x310ae3186970d34c 0xf2eff39c79f8f3fc

def z803 : W := mkw 0x340086a15a42b44d 0x3f1003e07e00fc0f

def z804 : W := mkw 0x007fffff77dcc800 0x000fffffffff0000

def z805 : W := mkw 0x7188401ae82113dc 0x30c0001bf80003cc

def z806 : W := mkw 0xc081501e80a903b0 0xc0effc1f81ff03f0

def z807 : W := mkw 0x043bffff76022401 0x0d1bfffffe000c03

def z808 : W := mkw 0x000004a112022400 0xffbc3ffffe1ffe3f

def z809 : W := mkw 0x0028401f76200300 0x00c0001ffe0003c0

def z810 : W := mkw 0x00022cab12000000 0x00002d8bb8000000

def z811 : W := mkw 0xa801d6f556e88a2a 0x000bffffffe00000

def z812 : W := mkw 0x00037cbf12000000 0x000bfd9fb8000000

def z813 : W := mkw 0xa8395cff76a80a2a 0xfdb01c7ffe080e3f

def z814 : W := mkw 0x003a2dab32000000 0x00002d9ffe000000

def z815 : W := mkw 0x2801924044c8880a 0xffbfd27447e88e3f

def z816 : W := mkw 0x650ae7b9f373e799 0xcd33dc6787ef0c33

def z817 : W := mkw 0x310ae3186970d34c 0x00cfe19839f073c0

def z818 : W := mkw 0xa8bfffff77fc8b2a 0x000bffffffe00000

def z819 : W := mkw 0x000196e112c88800 0x030fffffffe88c00

def z820 : W := mkw 0x54026018893337d5 0xffffe01801ffffff

def z821 : W := mkw 0x88311ce716880822 0xffbc3ffffe088e3f

def z822 : W := mkw 0xa801d25444e88a2a 0xff33d26447e88c3f

def z823 : W := mkw 0x203bffff77708308 0x32cffffffff083cc

def z824 : W := mkw 0x00391de736000000 0x00001de7be000000

def z825 : W := mkw 0xc087781e81bd03b0 0xfffffc1f81ff8fff

def z826 : W := mkw 0x007eefbb7356e400 0x020fef9bf9f7f000

def z827 : W := mkw 0x005ffffe61deec00 0x030ffffff9fffc00

def z828 : W := mkw 0xa83bffff76e88a2a 0xc0afffffffe80230

def z829 : W := mkw 0x31311ce71f70d34c 0x32c41c6787f0f3cc

def z830 : W := mkw 0x315d5cf868ae3f4c 0x31c01c78780f0fcc

def z831 : W := mkw 0xc085581680ad02b0 0xc0effc1f81ff03f0

def z832 : W := mkw 0xd188401ea82113f4 0xc0e0001fb80003f0

def z833 : W := mkw 0xd400000088ab36f5 0xfff4000001ffffff

def z834 : W := mkw 0x0017bfe001dcc000 0x020fffe001fff000

def z835 : W := mkw 0x54000000880334d5 0xfdf00000000f0fff

def z836 : W := mkw 0x000bfb5e64000000 0x000bfffffe000000

def z837 : W := mkw 0x0029505f76000000 0x0000107ffe000000

def z838 : W := mkw 0x000004a112000000 0x3f183ffffe008c0f

def z839 : W := mkw 0x807fffff77feee20 0xc3affffffffffe30

def z840 : W := mkw 0x000004a112000000 0x030c3ffffe088c00

def z841 : W := mkw 0x0007bee001deac00 0x030fffe001fffc00

def z842 : W := mkw 0xc087781ec5bd03b0 0xc0effc1fc7ff03f0

def z843 : W := mkw 0xa800c25044e88a2a 0xffbfc27047e88e3f

def z844 : W := mkw 0x007887e13242ec00 0x030003e03800fc00

def z845 : W := mkw 0xa839d7ff76e88a2a 0xffbfd3ffffe88e3f

def z846 : W := mkw 0x007fffff779e2c00 0x010fffffffff0c00

def z847 : W := mkw 0x0045924001deec00 0x0307c00001fffc00

def z848 : W := mkw 0x0029d25f76000000 0x0003c01ffe000000

def z849 : W := mkw 0x0007781e01bc0300 0x00cffc1f81ff03c0

def z850 : W := mkw 0x4087781e819d0190 0x004ffc1f81ff01c0

def z851 : W := mkw 0xc08f791ea1bd03b0 0xc0effd9fb9ff03f0

def z852 : W := mkw 0xa98ffb5e65fccb2a 0x0003c00001e00000

def z853 : W := mkw 0x0028c25f76000000 0x0000027ffe000000

def z854 : W := mkw 0x002b781f32000000 0x000bfc1fb8000000

def z855 : W := mkw 0x0028401f76000000 0x00083c1ffe000000

def z856 : W := mkw 0x004404a113deec00 0x030c3ffffffffc00

def z857 : W := mkw 0x0057bfe001deec00 0x0307c3e001fffc00

def z858 : W := mkw 0x54840000891735d5 0xfff40000001fffff

def z859 : W := mkw 0x013bffff77104100 0x000bfffffe000000

def z860 : W := mkw 0x003887e176000000 0x00001fe7fe000000

def z861 : W := mkw 0x310ae3186970d34c 0x32c7e18839f0f3cc

def z862 : W := mkw 0x003887eb76000000 0x000003ebfe000000

def z863 : W := mkw 0x0057ffff13deec00 0x030ffffffffffc00

def z864 : W := mkw 0x0000401f12000000 0x0000001ffe000000

def z865 : W := mkw 0x3002e3104970d24c 0x32cfe39879f0f3cc

def z866 : W := mkw 0x003a2dab32000000 0x00083febb8000000

def z867 : W := mkw 0xe887781ec5bd03ba 0xc0effc1f81ff03f0

def z868 : W := mkw 0x0457bfe113deec01 0x0f1fffe007fffc03

def z869 : W := mkw 0x555e2da9bb1775d5 0x00402d8bb81771c0

def z870 : W := mkw 0x003e2dab33140000 0x00002d8bb8170000

def z871 : W := mkw 0x003a2dab33104000 0x00002d8bb8107000

def z872 : W := mkw 0xd080401e882113f4 0xf0e0001ff80003fc

def z873 : W := mkw 0x003887e176000000 0x00002febfe000000

def z874 : W := mkw 0xa801d25444e88a2a 0xffb7d06407e88e3f

def z875 : W := mkw 0xa87fffff77fcca2a 0x000bffffffe00000

def z876 : W := mkw 0x750000008973f7dd 0x32c4000001f7f3cc

def z877 : W := mkw 0x71084018e82113dc 0xf0e0001ff80003fc

def z878 : W := mkw 0x003a6dbf76000000 0x00002d8bb8000000

def z879 : W := mkw 0x0057bfe001deec00 0x0307ed8001fffc00

def z880 : W := mkw 0x0057bfe001deec00 0x0307dc6001fffc00

def z881 : W := mkw 0xc080401e802103b0 0xc0e00000000003f0

def z882 : W := mkw 0xd480401e882113f5 0xfcf0001f800003ff

def z883 : W := mkw 0x0000000112000000 0x00083c1ffe000000

def z884 : W := mkw 0x003bffff76408000 0x020fffffffe08000

def z885 : W := mkw 0x000004a112022400 0x03083ffffe00fc00

def z886 : W := mkw 0x4087781e81350390 0x00cffc1f81f703c0

def z887 : W := mkw 0x003aafeb76000000 0x00002d8bb8000000

def z888 : W := mkw 0x0013bfe000caac00 0x030fffe001fffc00

def z889 : W := mkw 0x310ae31c6d70d34c 0x32cfe39c7ff0f3cc

def z890 : W := mkw 0x00573ce001deec00 0x030ffc6001fffc00

def z891 : W := mkw 0x75000000882337dd 0xfff40000001fffff

def z892 : W := mkw 0x3108c2186860934c 0x32cfe39879f0f3cc

def z893 : W := mkw 0x003fffff77dcc000 0x020ffffffffff000

def z894 : W := mkw 0x2057bfe041deec08 0x330fffe041fffc0c

def z895 : W := mkw 0x0028000776000000 0x00000007fe000000

def z896 : W := mkw 0x0057bfe405deec00 0x030fffe407fffc00

def z897 : W := mkw 0x002844bf76000000 0x00002d9ffe000000

def z898 : W := mkw 0xc087781e81bd03b0 0xc0efff9ff9ff03f0

def z899 : W := mkw 0x0002a7a00152e400 0x020fef8001f7f000

def z900 : W := mkw 0x310ae3186970d34c 0x32c3c39879e0f3cc

def z901 : W := mkw 0x750000008843f4dd 0xfff40000001fffff

def z902 : W := mkw 0x007fffff779e6400 0x000fffffffff7000

def z903 : W := mkw 0x003aafeb32000000 0x00002febb8000000

def z904 : W := mkw 0x310aa3006950d04c 0x32cfe39879f0f3cc

def z905 : W := mkw 0x110ae3182970d344 0x02cfe39839f0f3c0

def z906 : W := mkw 0x003fffff77dc8800 0x030fffffffff8c00

def z907 : W := mkw 0x003bffff77d8c800 0x030ffffffff8fc00

def z908 : W := mkw 0xa805da5444ec8a2a 0xffbfde7447ef8e3f

def z909 : W := mkw 0x002844bf76000000 0x00001c7ffe000000

def z910 : W := mkw 0x54000000880334d5 0xfffc0210401fffff

def z911 : W := mkw 0x007fffff779e6c00 0x010bfffffe1f7c00

def z912 : W := mkw 0xa83bffff77f8ca2a 0xffbffffffff8fe3f

def z913 : W := mkw 0x000a290a20000000 0x00002d8bb8000000

def z914 : W := mkw 0xa001d21440e88228 0xffbfd27447e88e3f

def z915 : W := mkw 0x000004a112000000 0x00002d9ffe000000

def z916 : W := mkw 0x003bffff76022400 0x010bfffffe0f0c00

def z917 : W := mkw 0xa851d35444e8ca2a 0xffbfd27447e88e3f

def z918 : W := mkw 0x8828401f76000022 0xcc30001ffe000033

def z919 : W := mkw 0x50000000880110d4 0xf2e40000001ff3fc

def z920 : W := mkw 0x0000820000408000 0xffbfd27447e88e3f

def z921 : W := mkw 0xc087380681bd03b0 0xc0effc0781ff03f0

def z922 : W := mkw 0xfc01d254ccebbeff 0xfff7c00001ffffff

def z923 : W := mkw 0x313aeb1a6970d34c 0x32cfe39879f0f3cc

def z924 : W := mkw 0xa87fffff76eeae2a 0xffbfffffffef8e3f

def z925 : W := mkw 0x007bffff7752ec00 0x030ffffffff0fc00

def z926 : W := mkw 0x000114a0008a2400 0x030fffe001fffc00

def z927 : W := mkw 0x0057bfe001deec00 0x000bffe001f77000

def z928 : W := mkw 0x00573da001deec00 0x030ffd8001fffc00

def z929 : W := mkw 0x883bffff76000022 0xcc3bfffffe000033

def z930 : W := mkw 0x001bfffe60000000 0x000bfffff8000000

def z931 : W := mkw 0x002a601f77300300 0x00cfe01ffff003c0

def z932 : W := mkw 0x0013fff556000000 0x000bfffffe000000

def z933 : W := mkw 0x003bfb5f76000000 0x000be39ffe000000

def z934 : W := mkw 0xc087785e81bd0bb0 0xc1effc7f81ff0ff0

def z935 : W := mkw 0x003bfb5f76000000 0x0003c00bb8000000

def z936 : W := mkw 0x3d0887e17e42fc4f 0x3f1003e07e00fc0f

def z937 : W := mkw 0x0013bfe00152e400 0x030fffe001fffc00

def z938 : W := mkw 0xf180401e882113fc 0xf0e0001f800003fc

def z939 : W := mkw 0xa809d35464e88a2a 0xffbfd3f47fe88e3f

def z940 : W := mkw 0x310ae3186970d34c 0x32cff3fc7ff0f3cc

def z941 : W := mkw 0x007887e17642ec00 0x030c3ffffe1ffc00

def z942 : W := mkw 0x000004a112000000 0x00001c7ffe000000

def z943 : W := mkw 0x0028000b32000000 0x0000001ffe000000

def z944 : W := mkw 0xd184000089bd53f4 0xc0e4000001ff73f0

def z945 : W := mkw 0x7557bfe089ffffdd 0xffffffe001ffffff

def z946 : W := mkw 0xa801924000e88a2a 0xffbfd27447e88e3f

def z947 : W := mkw 0xc087781e81bd03b0 0xc0e7dc0781ff03f0

def z948 : W := mkw 0x0002a3000150c000 0x020fff8001fff000

def z949 : W := mkw 0x007fffff77feef00 0x03cfffffffffffc0

def z950 : W := mkw 0x0020000716000000 0x0000001ffe000000

def z951 : W := mkw 0x003bfb5f76000000 0x000bd27ffe000000

def z952 : W := mkw 0x80a8401f76200320 0x0000001ffe000000

def z953 : W := mkw 0x007eafeb7756ec00 0x03002febfe17fc00

def z954 : W := mkw 0xc087781e81bd03b0 0xc2efff9f81fff3f0

def z955 : W := mkw 0x0057bfe001deec00 0x0103fde001ff7c00

def z956 : W := mkw 0x0057bfe113dcc800 0x000bffffffe00000

def z957 : W := mkw 0x0000000000000000 0x00083f9ff8000000

def z958 : W := mkw 0x51840000891551d4 0x00400000001771c0

def z959 : W := mkw 0x887fffff77deec22 0xcf3ffffffffffc33

def z960 : W := mkw 0xc087380081bd03b0 0xc0effc1f81ff03f0

def z961 : W := mkw 0x54000000880110d5 0xfef400000010f3ff

def z962 : W := mkw 0x547fbfebbbdffcd5 0xffffffffffffffff

def z963 : W := mkw 0x000ae7b97352e400 0x030ffffffffffc00

def z964 : W := mkw 0x3102a3000970d34c 0x32cfe39879f0f3cc

def z965 : W := mkw 0x000004a112000000 0x00083febb8000000

def z966 : W := mkw 0x007f3deb328e2c00 0x01003debb80f0c00

def z967 : W := mkw 0xb90ae35c6d70db6e 0xffffe3fc7ff0ffff

def z968 : W := mkw 0x44751ce7968f2c91 0xcd301c67860f0c33

def z969 : W := mkw 0x80bf7dbf33bc0320 0x0003ed8bb9e00000

def z970 : W := mkw 0x003fffff768c0000 0x000bfffffe0f0000

def z971 : W := mkw 0x0057bfe001deec00 0x030ffff879fffc00

def z972 : W := mkw 0x8857bfe405deec22 0x030fffe001fffc00

def z973 : W := mkw 0x0006ab000154c000 0x020fef8001f7f000

def z974 : W := mkw 0xc0804014802103b0 0xc0e00014000003f0

def z975 : W := mkw 0x000004a112000000 0x020c3ffffe10f000

def z976 : W := mkw 0x100ae3186950d044 0x32cfe39879f0f3cc

def z977 : W := mkw 0x0057bfe113deec00 0xffbffffffffffe3f

def z978 : W := mkw 0x000004a112000000 0x00cc3ffffe1003c0

def z979 : W := mkw 0x00751ce7168e2c00 0x030c3ffffe1ffc00

def z980 : W := mkw 0x2001d25444608208 0xffbfd27447e88e3f

def z981 : W := mkw 0xfc004014cc2112ff 0xfcf00014460003ff

def z982 : W := mkw 0xa82bfa5f76e88a2a 0xffbffe7fffe88e3f

def z983 : W := mkw 0xf18000008971d3fc 0xf2e4000001f0f3fc

def z984 : W := mkw 0x980110440c881866 0xfffc33fc7e18ffff

def z985 : W := mkw 0xa801d25e44e88a2a 0xffbfd27fc7e88e3f

def z986 : W := mkw 0xc087781e81bd03b0 0xc0effe7fc7ff03f0

def z987 : W := mkw 0x003bffff76c88800 0x000bffffffe00000

def z988 : W := mkw 0x5457bfe089dffcd5 0xfffffff447ffffff

def z989 : W := mkw 0x007fbfe177deec00 0x030ffffffffffc00

def z990 : W := mkw 0x54000000880110d5 0xfcf00014460003ff

def z991 : W := mkw 0x803bffff77b80320 0xc0effffffff803f0

def z992 : W := mkw 0x003bffff76caac00 0x030ffffffffffc00

def z993 : W := mkw 0x007bffff7642ec00 0x030ffffffe1ffc00

def z994 : W := mkw 0x0028000f36000000 0x0000000fbe000000

def z995 : W := mkw 0x003bffff76000000 0x0003c3fffe000000

def z996 : W := mkw 0x00573da0019e6400 0x030fffe001fffc00

def z997 : W := mkw 0xa87fffff77feee2a 0x030ffffffffffc00

def z998 : W := mkw 0x000004a112000000 0x00003defbe000000

def z999 : W := mkw 0x003bbfe176000000 0x000bfffffe000000

def z1000 : W := mkw 0xfc85d254cdffbfff 0xffffd27447ffffff

def z1001 : W := mkw 0xd4873ca089bf37f5 0xffffffe001ffffff

def z1002 : W := mkw 0xa838c7ff76608a2a 0xffb003fffe008e3f

def z1003 : W := mkw 0x3108c3106860d24c 0x32cfe39879f0f3cc

def z1004 : W := mkw 0x0001924000caac00 0x030fd26001fffc00

def z1005 : W := mkw 0x003aefbf76000000 0x000bef9ffe000000

def z1006 : W := mkw 0x5457bb419bddd8d5 0xfcf3c01fffe003ff

def z1007 : W := mkw 0xc18f791ea1bd43b0 0xc0effc1f81ff03f0

def z1008 : W := mkw 0x54000000880334d5 0xfff41064061fffff

def z1009 : W := mkw 0x0057bfe001deec00 0x000ffd8001ff7000

def z1010 : W := mkw 0xc4851ca7928f24b1 0xc0201c07800f0030

def z1011 : W := mkw 0xa801d25444e88a2a 0xfdb3d07447e80e3f

def z1012 : W := mkw 0x8801924404c88822 0xffbfd27447e88e3f

def z1013 : W := mkw 0x540004a0880334d5 0xfff42d80001fffff

def z1014 : W := mkw 0x0057bb4001deec00 0x030fe38001fffc00

def z1015 : W := mkw 0x54000000880334d5 0xfffc3c00001fffff

def z1016 : W := mkw 0x80ffffff77fccb20 0x000bffffffe00000

def z1017 : W := mkw 0xa83bffff76e88a2a 0xcd3bffffffe80c33

def z1018 : W := mkw 0x4002601881310390 0x00cfec1b81f703c0

def z1019 : W := mkw 0x0045100001deec00 0x030fd00001fffc00

def z1020 : W := mkw 0xfc45d254cdfffeff 0xffffd27447ffffff

def z1021 : W := mkw 0xd480401f9a2113f5 0xc0e0001fb80003f0

def z1022 : W := mkw 0x0078c7ff7642ec00 0x030003fffe00fc00

def z1023 : W := mkw 0x6400c6b1d263a699 0xffbfde77c7ef8e3f

def z1024 : W := mkw 0x003aefbb72000000 0x0003ed8bb8000000

def z1025 : W := mkw 0xa03bffff76e88228 0xf2afffffffe8823c

def z1026 : W := mkw 0x710000008971d3dc 0xf2e4000001fff3fc

def z1027 : W := mkw 0xd4d7bfe089fffff5 0xffffffe001ffffff

def z1028 : W := mkw 0x000ffb1e61dcc000 0x020fff9ff9fff000

def z1029 : W := mkw 0x0057bfe113deec00 0x030fffe787fffc00

def z1030 : W := mkw 0x3c5087e15e42fc4f 0x3f1003e07e00fc0f

def z1031 : W := mkw 0xa909d35464e8ca2a 0xffbfd27447e88e3f

def z1032 : W := mkw 0x000004a112000000 0x00082f9bf8000000

def z1033 : W := mkw 0x7c008240cc43bcdf 0xfff40260461fffff

def z1034 : W := mkw 0x003aafab3350c000 0x020fef8bb9f0f000

def z1035 : W := mkw 0x003b3def36000000 0x00002d8bb8000000

def z1036 : W := mkw 0x54000000880334d5 0xc0e40000001f73f0

def z1037 : W := mkw 0x003a290b32000000 0x0000000bb8000000

def z1038 : W := mkw 0x005087e11242ec00 0x03083ffffe00fc00

def z1039 : W := mkw 0x0057bb4001deec00 0x030ffc0001fffc00

def z1040 : W := mkw 0x003aefbb72000000 0x000bfffffe000000

def z1041 : W := mkw 0x0077bfe313deec00 0x030fffe381fffc00

def z1042 : W := mkw 0x003bffff7750c000 0x000bffffffe00000

def z1043 : W := mkw 0x0057bfe001deec00 0x030ffff447fffc00

def z1044 : W := mkw 0x007bffff7640c800 0x000bfffffe000000

def z1045 : W := mkw 0x005fbfe061deec00 0x030fffe079fffc00

def z1046 : W := mkw 0x003aafeb76000000 0x00083ffffe000000

def z1047 : W := mkw 0x003aefff76000000 0x00002ffffe000000

def z1048 : W := mkw 0x310ae3186970d34c 0xffffe39879f8ffff

def z1049 : W := mkw 0x0046a3000156e400 0x020fe38001f7f000

def z1050 : W := mkw 0x003a2dab32022400 0x030c3febb81ffc00

def z1051 : W := mkw 0x003bffff76022400 0x000bfffffe177000

def z1052 : W := mkw 0x003bbfeb76000000 0x000bffebfe000000

def z1053 : W := mkw 0x0077bfe717deec00 0x030ffffffffffc00

def z1054 : W := mkw 0xfd08401dfe2113ff 0xfcf0001ffe0003ff

def z1055 : W := mkw 0x003844ff76000000 0x0000007ffe000000

def z1056 : W := mkw 0x007d9fe776ceec00 0x03001fe7fe0ffc00

def z1057 : W := mkw 0x54000000880334d5 0x03440000001ffdc0

def z1058 : W := mkw 0xa93bffff77f8cb2a 0xffbfffffffe88e3f

def z1059 : W := mkw 0x283aafeb7640880a 0x3f102febfe008c0f

def z1060 : W := mkw 0xa801501444a8022a 0xffbfd27447e88e3f

def z1061 : W := mkw 0x8801505404a80a22 0xffbfd27447e88e3f

def z1062 : W := mkw 0xc003781e80a902b0 0xc0effc1f81ff03f0

def z1063 : W := mkw 0xd4800000882337f5 0xfff40000001fffff

def z1064 : W := mkw 0x003004e116000000 0x00083ffffe000000

def z1065 : W := mkw 0x0029581f76000000 0x00001c1ffe000000

def z1066 : W := mkw 0x001bfff972000000 0x000bfffffe000000

def z1067 : W := mkw 0x002bf35f76000000 0x000bf3fffe000000

def z1068 : W := mkw 0xa83bffff76e88a2a 0x328fffffffe0820c

def z1069 : W := mkw 0x0057bfe113deec00 0x030fffe07ffffc00

def z1070 : W := mkw 0x310ae3186970d34c 0x33cff3f879f8ffcc

def z1071 : W := mkw 0x0029d25f76c88800 0x030fd27fffe88c00

def z1072 : W := mkw 0x007bffff76022c00 0x010bfffffe000c00

def z1073 : W := mkw 0x0056afe00156ec00 0x030fefe001f7fc00

def z1074 : W := mkw 0x0028401f76000000 0x0000000bb8000000

def z1075 : W := mkw 0x310840186820134c 0x30c00000000003cc

def z1076 : W := mkw 0xd4a8401ffe2113f5 0xfcf0001ffe0003ff

def z1077 : W := mkw 0x0057bfe0019e6400 0x000fffe001ff7000

def z1078 : W := mkw 0x003a6dbb72000000 0x00002d9bf8000000

def z1079 : W := mkw 0x80bfffff77bc0320 0x00cffffffff003c0

def z1080 : W := mkw 0xd4840000888f34f5 0xfff40000001fffff

def z1081 : W := mkw 0x350887a17a42f44d 0x320003807800f00c

def z1082 : W := mkw 0xf1d7bfe089fffffc 0xf3efffe001fffffc

def z1083 : W := mkw 0x000ae3186170c300 0x02cfe39879f0f3c0

def z1084 : W := mkw 0xa809d25c64e88a2a 0xffbfd27c7fe88e3f

def z1085 : W := mkw 0x000004a112000000 0xcd383ffffe080c33

def z1086 : W := mkw 0x540040199a2113d5 0xfcf0001ffe0003ff

def z1087 : W := mkw 0x4007781e819d0090 0xc0effc1f81ff03f0

def z1088 : W := mkw 0xd401501488ab36f5 0xffffd01401ffffff

def z1089 : W := mkw 0xa83bffff76a80a2a 0xfdbbfffffe080e3f

def z1090 : W := mkw 0x0039d7ff76000000 0x000bd3fffe000000

def z1091 : W := mkw 0x0857bfe005deec02 0x0f1fffe007fffc03

def z1092 : W := mkw 0x213bffff7770c308 0x020ffffffff0f000

def z1093 : W := mkw 0x310ae3586d70d34c 0x32cfe3f87ff0f3cc

def z1094 : W := mkw 0x310040104820134c 0x30c00010400003cc

def z1095 : W := mkw 0x007fffff77deec00 0xffbffffffffffe3f

def z1096 : W := mkw 0x00573da0019e6400 0x0003ed8001f77000

def z1097 : W := mkw 0x310ae3186970d34c 0x32cfff9ff9f0f3cc

def z1098 : W := mkw 0x54000000880334d5 0xcd700000001f7df3

def z1099 : W := mkw 0x310ae3586970db4c 0x33cfe3f879f0ffcc

def z1100 : W := mkw 0x0039d7f576000000 0x000bfffffe000000

def z1101 : W := mkw 0x310ae31e6970d34c 0x32cfe39ff9f0f3cc

def z1102 : W := mkw 0x54440000888f3cd5 0xfff40000001fffff

def z1103 : W := mkw 0x003b3daf32000000 0x00003d8fb8000000

def z1104 : W := mkw 0xa83bfb5f76e88a2a 0xfcb3c01fffe0023f

def z1105 : W := mkw 0xb90ae31c6d70d36e 0xfffff3fc7ff8ffff

def z1106 : W := mkw 0x50000000880110d4 0xfffc3ffffe1fffff

def z1107 : W := mkw 0x718400008975d3dc 0x32c4000001f7f3cc

def z1108 : W := mkw 0x0077bfe605deec00 0x030fffe001fffc00

def z1109 : W := mkw 0x75084018e82113dd 0xfcf00018780003ff

def z1110 : W := mkw 0x80bbffff76200320 0x000bfffffe000000

def z1111 : W := mkw 0x310aa3006970d34c 0x32cfe38079f0f3cc

def z1112 : W := mkw 0x0039dff776000000 0x000bdff7fe000000

def z1113 : W := mkw 0x000aa3082150c000 0x020fe38839f0f000

def z1114 : W := mkw 0x0052a7e00152ec00 0x030fffe001fffc00

def z1115 : W := mkw 0x287fbfe177deec0a 0x3f1fffe07ffffc0f

def z1116 : W := mkw 0x54440000891774d5 0x00400000001771c0

def z1117 : W := mkw 0x310eeb186974d34c 0x32cfef9879f7f3cc

def z1118 : W := mkw 0xa857bfe445deec2a 0xff3fffe447fffc3f

def z1119 : W := mkw 0xe887781ec5bd03ba 0xfffffe7fc7ff8fff

def z1120 : W := mkw 0x203bffff76608208 0xffbfffffffe88e3f

def z1121 : W := mkw 0x74004011da2112dd 0xfcf0001ffe0003ff

def z1122 : W := mkw 0x0057bfe001deec00 0x338ffff041fffe0c

def z1123 : W := mkw 0x283bffff76608a0a 0x3f9fffffffe08e0f

def z1124 : W := mkw 0xa829d25e64e88a2a 0xffbfd27447e88e3f

def z1125 : W := mkw 0x000004a112022400 0x030c3febb81ffc00

def z1126 : W := mkw 0x003a2dab32022400 0x00002d8bb8177000

def z1127 : W := mkw 0x0028401f32000000 0x0000001fb8000000

def z1128 : W := mkw 0x310ae3186970d34c 0xfeffe39c7ff0f3ff

def z1129 : W := mkw 0x000264b912000000 0x000bfffffe000000

def z1130 : W := mkw 0xfc01d6f5deebbeff 0x0043ed8bb9f771c0

def z1131 : W := mkw 0x287fffff77deec0a 0x3f1ffffffffffc0f

def z1132 : W := mkw 0xf1a8401ffe2113fc 0xf0e0001ffe0003fc

def z1133 : W := mkw 0x00122da112000000 0x00002d8bb8000000

def z1134 : W := mkw 0x003bffff32000000 0x000bffffb8000000

def z1135 : W := mkw 0x003bffff76c88800 0xffbfffffffe88e3f

def z1136 : W := mkw 0x54040000899f34d5 0xfff4000001ffffff

def z1137 : W := mkw 0x002ae7bf76000000 0x000bfffffe000000

def z1138 : W := mkw 0x750000008971d3dd 0xfef4000001f0f3ff

def z1139 : W := mkw 0x00473ca001deec00 0x030fffe001fffc00

def z1140 : W := mkw 0xa87bffff76eaee2a 0xffbfffffffe8fe3f

def z1141 : W := mkw 0x54d62dab9b1775d5 0x00402d8bb81771c0

def z1142 : W := mkw 0x00391ce776000000 0x00001c67fe000000

def z1143 : W := mkw 0x0003781e00000000 0x000bff9ff8000000

def z1144 : W := mkw 0x4086681a81350390 0xc0effc1f81ff03f0

def z1145 : W := mkw 0x000086e156000000 0x00083ffffe000000

def z1146 : W := mkw 0x003a6dbf76000000 0x00083ffffe000000

def z1147 : W := mkw 0x310aa3086950d14c 0x324fe38879f0f1cc

def z1148 : W := mkw 0xa828401f76e88a2a 0xffb4001fffe88e3f

def z1149 : W := mkw 0xc087781e81bd03b0 0x004bfc1f81f701c0

def z1150 : W := mkw 0x0057bfe001deec00 0x0303dfe001effc00

def z1151 : W := mkw 0xc0d7ffff93ffefb0 0xc3effffffffffff0

def z1152 : W := mkw 0xc087781e81bd03b0 0xfcfffc1fc7ff03ff

def z1153 : W := mkw 0x003aafab72000000 0x00002f8bf8000000

def z1154 : W := mkw 0xb10ae31c6970d36c 0xf2efe39c79f0f3fc

def z1155 : W := mkw 0xa839d7f576e88a2a 0xffbfffffffe88e3f

def z1156 : W := mkw 0x003bffff76000000 0x000ffffffe1f0000

def z1157 : W := mkw 0x310a61186930534c 0x30cfe19879f073cc

def z1158 : W := mkw 0x803bffff76e88a20 0xc3afffffffe88e30

def z1159 : W := mkw 0x003bffff76000000 0x328ffffffe00820c

def z1160 : W := mkw 0xa83bffff7620022a 0xffbffffffe088e3f

def z1161 : W := mkw 0x007f7dbf339e6400 0x000ffd9fb9ff7000

def z1162 : W := mkw 0xa881d25e44e88b2a 0xffbfd27447e88e3f

def z1163 : W := mkw 0x003bffff7640c000 0x020bfffffe00f000

def z1164 : W := mkw 0xa831def756e88a2a 0xffbfffffffe88e3f

def z1165 : W := mkw 0x140086e11a42bc45 0x3f1003e07e00fc0f

def z1166 : W := mkw 0x003a2deb36000000 0x00002debbe000000

def z1167 : W := mkw 0x007fffff7756ec00 0x030bfffffe17fc00

def z1168 : W := mkw 0x00077cbf139e2400 0x030ffffffffffc00

def z1169 : W := mkw 0x3103781e0970d34c 0x32cffc1f81f0f3cc

def z1170 : W := mkw 0x8857bfe405deec22 0xffbffff447fffe3f

def z1171 : W := mkw 0x00122da112000000 0x00083ffffe000000

def z1172 : W := mkw 0x44051ca1928f2491 0xcd301c67860f0c33

def z1173 : W := mkw 0x002804a176000000 0x00083ffffe000000

def z1174 : W := mkw 0x000bf7fd76000000 0x000bfffffe000000

def z1175 : W := mkw 0x8829505f76880822 0xcd30107ffe080c33

def z1176 : W := mkw 0x7528401ffe2113dd 0xfcf0001ffe0003ff

def z1177 : W := mkw 0x7400c210c863b6dd 0xffffc21041ffffff

def z1178 : W := mkw 0xa885da5644ec8a2a 0xffbfd27447e88e3f

def z1179 : W := mkw 0xa801d25444e88a2a 0xffbff3f447f8fe3f

def z1180 : W := mkw 0x213bffff7770c308 0x00cffffffff003c0

def z1181 : W := mkw 0x310aa3082970d34c 0x32cfe38839f0f3cc

def z1182 : W := mkw 0x310260180970d34c 0x32cfe39879f0f3cc

def z1183 : W := mkw 0xa83bffff76e88a2a 0x0003ed8bb9e00000

def z1184 : W := mkw 0x003887e776000000 0x000003e7fe000000

def z1185 : W := mkw 0x007a2dab32026400 0x00002d8bb8007000

def z1186 : W := mkw 0x000a25a932000000 0x00002d8bb8000000

def z1187 : W := mkw 0xa83bffff77f88b2a 0xfffffffffff88fff

def z1188 : W := mkw 0xc087785e85bd03b0 0xc0effc7f87ff03f0

def z1189 : W := mkw 0xf588401ffa2113fd 0xfcf0001ffe0003ff

def z1190 : W := mkw 0x00380da332000000 0x00000d83b8000000

def z1191 : W := mkw 0x003bffff76000000 0x0003dfe7fe000000

def z1192 : W := mkw 0x80877cbf13bc0320 0x000bffffffe00000

def z1193 : W := mkw 0xf1884018e82113fc 0xf0e00018780003fc

def z1194 : W := mkw 0x110ae3186950d144 0x024fe39879f0f1c0

def z1195 : W := mkw 0x00551ce1128e2c00 0x01083ffffe0f0c00

def z1196 : W := mkw 0x1002e3180970d344 0x32cfe39879f0f3cc

def z1197 : W := mkw 0x005ffff973deec00 0x030ffffffffffc00

def z1198 : W := mkw 0x2800c25044608a0a 0xffbfd27447e88e3f

def z1199 : W := mkw 0x540004a0880334d5 0x00402d80001771c0

def z1200 : W := mkw 0x0028401b72000000 0x0000001bf8000000

def z1201 : W := mkw 0x0001d25556000000 0x000bd27ffe000000

def z1202 : W := mkw 0x003bffff76000000 0x0003efebfe000000

def z1203 : W := mkw 0x0057bfe001deec00 0x3f1fffe047fffc0f

def z1204 : W := mkw 0x000aeb1a60000000 0x000bef9bf8000000

def z1205 : W := mkw 0x353887e17e42f44d 0x3f1003e07e00fc0f

def z1206 : W := mkw 0x003bffff7752e400 0x030ffffffffffc00

def z1207 : W := mkw 0x00311ce716000000 0x00001c7ffe000000

def z1208 : W := mkw 0x003bffff77100100 0x004bfffffe1001c0

def z1209 : W := mkw 0x54440000891774d5 0xfff40000001fffff

def z1210 : W := mkw 0x0003781f12000000 0x000bfc1ffe000000

def z1211 : W := mkw 0x883bffff76a80a22 0xcdbfffffffe80e33

def z1212 : W := mkw 0x68008240c441889a 0xfffc3e7fc61f8fff

def z1213 : W := mkw 0x312ae31e6d70d34c 0x32cfe39879f0f3cc

def z1214 : W := mkw 0xa801924044e88a2a 0xffbfd26047e88e3f

def z1215 : W := mkw 0x315eeb186974d34c 0x32cfe39879f0f3cc

def z1216 : W := mkw 0xc087781e81bd03b0 0xcdfffc7f87ff0ff3

def z1217 : W := mkw 0x2028c21f76608208 0x328fc21fffe0820c

def z1218 : W := mkw 0xa82b781f76a8022a 0xfcbffc1fffe8023f

def z1219 : W := mkw 0x0057bb4001deec00 0x0003c00001f77000

def z1220 : W := mkw 0x54000000880334d5 0xfffc2380001fffff

def z1221 : W := mkw 0xfd00000089fbffff 0xfff4000001ffffff

def z1222 : W := mkw 0xc087380a81bd03b0 0xc0effc0b81ff03f0

def z1223 : W := mkw 0x003a6dbb33300300 0x00cfed9bb9f003c0

def z1224 : W := mkw 0x4086681a81350390 0x0043ec0b81f701c0

def z1225 : W := mkw 0x80af781f77bc0320 0x0003c01fffe00000

def z1226 : W := mkw 0xfc00000088e99aff 0xfff4000001e88fff

def z1227 : W := mkw 0x54000000893337d5 0xfff4000001ffffff

def z1228 : W := mkw 0x007ffb5f77dcc800 0x0003c01fffe00000

def z1229 : W := mkw 0xc0af781ee5bd03b0 0xc0effc1f81ff03f0

def z1230 : W := mkw 0x80d7bfe601deec20 0x030fffe001fffc00

def z1231 : W := mkw 0x213bffff76200308 0x000bfffffe000000

def z1232 : W := mkw 0x000844b972000000 0x00083ffffe000000

def z1233 : W := mkw 0xa828401f7620022a 0x0000001ffe000000

def z1234 : W := mkw 0x0057bfe001deec00 0xc3affff401fffe30

def z1235 : W := mkw 0x2828c25f7640880a 0x3f10027ffe008c0f

def z1236 : W := mkw 0xf18ffb1ee9fdd3fc 0xf2e7c00001fff3fc

def z1237 : W := mkw 0xa82bf35f76e88a2a 0xffbff3ffffe88e3f

def z1238 : W := mkw 0x0028c31f76000000 0x0000039ffe000000

def z1239 : W := mkw 0x00011ca712000000 0x00083ffffe000000

def z1240 : W := mkw 0x110a611829305344 0x32cfe39879f0f3cc

def z1241 : W := mkw 0x110aa3082950d144 0x32cfe39879f0f3cc

def z1242 : W := mkw 0x00391cef36000000 0x00001c6fbe000000

def z1243 : W := mkw 0x000044b556000000 0x00083ffffe000000

def z1244 : W := mkw 0xa83bffff76e88a2a 0x3f1bffffffe08c0f

def z1245 : W := mkw 0x8029501f76a80220 0xc0afd01fffe80230

def z1246 : W := mkw 0xc087781e81bd03b0 0x004ffc0b81ff01c0

def z1247 : W := mkw 0x0028401f76000000 0x0008239ffe000000

def z1248 : W := mkw 0x883bffff76880822 0x000bfffffe000000

def z1249 : W := mkw 0x803bffff76a80220 0x000bffffffe00000

def z1250 : W := mkw 0x0047ba4001deec00 0x030ffe6001fffc00

def z1251 : W := mkw 0xa801d35444e8ca2a 0xffbfd3f447e8fe3f

def z1252 : W := mkw 0x558e2dabbb1775d5 0x00402d8bb81771c0

def z1253 : W := mkw 0x315ffff97bfeff4c 0x33cfffffffffffcc

def z1254 : W := mkw 0x310ae3186970d34c 0x32c7c38079f0f3cc

def z1255 : W := mkw 0x003bffff76000000 0x000bfd9fb8000000

def z1256 : W := mkw 0x0000401000200200 0xffbfd27447e88e3f

def z1257 : W := mkw 0x0046200001deec00 0x030fe00001fffc00

def z1258 : W := mkw 0x00311ce716000000 0x00003defbe000000

def z1259 : W := mkw 0xa1bfffff77fcc328 0x000bffffffe00000

def z1260 : W := mkw 0x390ae3586d70db4e 0xfffff3fc7ff8ffff

def z1261 : W := mkw 0x005fbfe821deec00 0x030fffe839fffc00

def z1262 : W := mkw 0x55000000891375d5 0x00400000001771c0

def z1263 : W := mkw 0xc086681a81bd03b0 0xc0efec1b81ff03f0

def z1264 : W := mkw 0x4001100080890090 0xc0effc1f81ff03f0

def z1265 : W := mkw 0xd484000089bf37f5 0xc0e4000001ff73f0

def z1266 : W := mkw 0xa82844bf7620022a 0xffbc3ffffe088e3f

def z1267 : W := mkw 0x000a25a932000000 0x00083ffffe000000

def z1268 : W := mkw 0x0028401f76000000 0x0008127ffe000000

def z1269 : W := mkw 0x0000000112000000 0x0000000bb8000000

def z1270 : W := mkw 0x0028c21f76000000 0x000bc21ffe000000

def z1271 : W := mkw 0x2000c6b152608208 0x328fffffffe0820c

def z1272 : W := mkw 0x007bffff76026400 0x000bfffffe007000

def z1273 : W := mkw 0x0000c6b152000000 0x000bfffffe000000

def z1274 : W := mkw 0x003a2dab33100100 0x00402d8bb81001c0

def z1275 : W := mkw 0x0038c7ff76000000 0x00083ffffe000000

def z1276 : W := mkw 0x007f3def379e6c00 0x01003defbe1f7c00

def z1277 : W := mkw 0x740000008863b6dd 0xfff4000001ffffff

def z1278 : W := mkw 0x7c0000008843bcdf 0xfff40000001fffff

def z1279 : W := mkw 0xc087781e81bd03b0 0xc0e7ec0b81ff03f0

def z1280 : W := mkw 0x002a210b32000000 0x0000218bb8000000

def z1281 : W := mkw 0x000b791e20000000 0x000bfd9fb8000000

def z1282 : W := mkw 0x0047bb0001deec00 0x030fff8001fffc00

def z1283 : W := mkw 0x8057bfe401deec20 0xc32fffe401fffc30

def z1284 : W := mkw 0x083bffff76000802 0x0d1bfffffe000c03

def z1285 : W := mkw 0xd4800000882113f5 0xfcf00000000003ff

def z1286 : W := mkw 0x0000000112000000 0x0008127ffe000000

def z1287 : W := mkw 0x54000000880334d5 0xfff000000000ffff

def z1288 : W := mkw 0x003a2dab32000000 0x00002febfe000000

def z1289 : W := mkw 0x0008401e60000000 0x0000001ff8000000

def z1290 : W := mkw 0xf187bb0089fdd3fc 0xf2efff8001fff3fc

def z1291 : W := mkw 0xc0f51ce7968f2cb0 0xc1201c67860f0c30

def z1292 : W := mkw 0x213aefbb7370c308 0x0003ed8bb9e00000

def z1293 : W := mkw 0x2857bfe001deec0a 0x3f1fffe001fffc0f

def z1294 : W := mkw 0x003bffff77300300 0x000bffffffe00000

def z1295 : W := mkw 0x007fffff7756e400 0x020ffffffff7f000

def z1296 : W := mkw 0x1002601809301344 0x00cfe19839f073c0

def z1297 : W := mkw 0x2128401f76200308 0x0000001ffe000000

def z1298 : W := mkw 0x803b7dbf32a80220 0xc0affd9fb9e80230

def z1299 : W := mkw 0x003805ab32000000 0x0000018bb8000000

def z1300 : W := mkw 0x001087e112000000 0x00083ffffe000000

def z1301 : W := mkw 0x003a2dab32000000 0xffbc3ffffe088e3f

def z1302 : W := mkw 0x002844bf76000000 0x000003fffe000000

def z1303 : W := mkw 0x0002a7a112000000 0x000bfffffe000000

def z1304 : W := mkw 0x0057bfe001deec00 0xcf3fffe407fffc33

def z1305 : W := mkw 0x203bffff76408008 0x320bfffffe00800c

def z1306 : W := mkw 0x0047b34001deec00 0x030ff3e001fffc00

def z1307 : W := mkw 0x0057bfe801deed00 0x034fffe801fffdc0

def z1308 : W := mkw 0x003a691f76000000 0x0000001ffe000000

def z1309 : W := mkw 0x007fffff77166400 0x030ffffffe1ffc00

def z1310 : W := mkw 0x0017bfe0019e2400 0x030fffe001fffc00

def z1311 : W := mkw 0x003805a132000000 0x00002d8bb8000000

def z1312 : W := mkw 0x883bffff76880822 0xffbffffffe088e3f

def z1313 : W := mkw 0xf984000089fddbfe 0xfff4000001ffffff

def z1314 : W := mkw 0xa80044b44422262a 0xffbc3ff4461ffe3f

def z1315 : W := mkw 0x00573de0019e6c00 0x010ffde001ff7c00

def z1316 : W := mkw 0x0057bfe00156e400 0x020fffe001f7f000

def z1317 : W := mkw 0x0002a3000150c000 0x020fe39879f0f000

def z1318 : W := mkw 0xa801924404e88a2a 0xffbfd26407e88e3f

def z1319 : W := mkw 0xa80040144420022a 0xfcb000000000023f

def z1320 : W := mkw 0x54000000880110d5 0xfffc127446088fff

def z1321 : W := mkw 0xa857fff557feee2a 0xffbffffffffffe3f

def z1322 : W := mkw 0x000004a112000000 0x000003fffe000000

def z1323 : W := mkw 0x803bffff76880020 0xc02bfffffe080030

def z1324 : W := mkw 0x003805a132000000 0x00083ffffe000000

def z1325 : W := mkw 0x007bffff76caec00 0x030fffffffe8fc00

def z1326 : W := mkw 0xc0bf791ea1bd03b0 0xc0effc1f81ff03f0

def z1327 : W := mkw 0x80bfffff77bc0320 0x000fffffffff0000

def z1328 : W := mkw 0x0057bfe001deec00 0x030fffff81fffc00

def z1329 : W := mkw 0x00573ce0019e2c00 0x030fffe001fffc00

def z1330 : W := mkw 0x007e2dab32062400 0x00002d8bb8070000

def z1331 : W := mkw 0xd4c4000089fffff5 0xfff4000001ffffff

def z1332 : W := mkw 0xd484000089bd13f5 0xfcf4000001ff03ff

def z1333 : W := mkw 0x003a2dab32000000 0x00083d9fb8000000

def z1334 : W := mkw 0x3108c3106970d34c 0x32cfc39079f0f3cc

def z1335 : W := mkw 0x00751ce3128e2c00 0x01001c63800f0c00

def z1336 : W := mkw 0xa83bffff7660822a 0xfebfffffffe0823f

def z1337 : W := mkw 0x287bffff7642ec0a 0x3f1bfffffe00fc0f

def z1338 : W := mkw 0x007fffff76ceac00 0x030fffffffef8c00

def z1339 : W := mkw 0xc087781e81bd03b0 0xc0e3dc1f81ef03f0

def z1340 : W := mkw 0xcc851ce7968f2cb3 0xcd301c67860f0c33

def z1341 : W := mkw 0x000004a112022400 0x00002d8bb8177000

def z1342 : W := mkw 0x003bbfe776000000 0x000bffe7fe000000

def z1343 : W := mkw 0x54000000880334d5 0xfff40014461fffff

def z1344 : W := mkw 0xfc28401ffe2112ff 0xfcf0001ffe0003ff

def z1345 : W := mkw 0x003bffbf72000000 0x000bff9ff8000000

def z1346 : W := mkw 0x8857bfe001deec22 0xcf3fffe001fffc33

def z1347 : W := mkw 0x0001924000c88800 0x030fd27447e88c00

def z1348 : W := mkw 0xcc551ce5968f2cb3 0xcd301c67860f0c33

def z1349 : W := mkw 0x000004a112022400 0x00083ffffe177000

def z1350 : W := mkw 0x1002200009101044 0x32cfe39879f0f3cc

def z1351 : W := mkw 0x0056afa00156e400 0x030fffe001fffc00

def z1352 : W := mkw 0x310ae3186970d34c 0x3fdfe3f87ff0ffcf

def z1353 : W := mkw 0x54562da0891774d5 0x00402d80001771c0

def z1354 : W := mkw 0x003bffff76000000 0xfcbbfffffe00023f

def z1355 : W := mkw 0x00337cff16000000 0x000bfffffe000000

def z1356 : W := mkw 0x003b7dff36000000 0x000bfdffbe000000

def z1357 : W := mkw 0x003bffff76000000 0xc0affffffe080230

def z1358 : W := mkw 0xa80004a112e88a2a 0xffbc3fffffe88e3f

def z1359 : W := mkw 0x003bbfeb32000000 0x0003ed8bb8000000

def z1360 : W := mkw 0x553a2dabbb1375d5 0x00402d8bb81771c0

def z1361 : W := mkw 0xa82ae31f7660822a 0xfebfe39fffe0823f

def z1362 : W := mkw 0x000004a112022400 0x01083ffffe0f0c00

def z1363 : W := mkw 0x55000000891375d5 0xfff40000001fffff

def z1364 : W := mkw 0x007e2dab33144000 0x00002d8bb8000000

def z1365 : W := mkw 0xc40114a5928b24b1 0xcd301c67860f0c33

def z1366 : W := mkw 0xf1c4000089fffffc 0xf3e4000001fffffc

def z1367 : W := mkw 0xf184000089bd13fc 0xf0e4000001ff03fc

def z1368 : W := mkw 0xa813fff556e88a2a 0xffbfffffffe88e3f

def z1369 : W := mkw 0x003a2dab76000000 0x00002d8bfe000000

def z1370 : W := mkw 0x1002a3000950d044 0x024fe38839f0f1c0

def z1371 : W := mkw 0xa83bffff76eaae2a 0xffbffffffffffe3f

def z1372 : W := mkw 0x0057bfe001deec00 0x0303efe001f7fc00

def z1373 : W := mkw 0x0001d6f556caac00 0x030ffffffffffc00

def z1374 : W := mkw 0x000887a172000000 0x00083ffffe000000

def z1375 : W := mkw 0x0000000112000000 0x0008239ffe000000

def z1376 : W := mkw 0x003fffff779c0000 0x000bffffffe00000

def z1377 : W := mkw 0xb90ae31c6d70d36e 0x32cfe39879f0f3cc

def z1378 : W := mkw 0x203bffff7770c208 0x328ffffffff0f20c

def z1379 : W := mkw 0x80bfffff768c0020 0x000bfffffe000000

def z1380 : W := mkw 0x54000000880334d5 0x32c400000017f3cc

def z1381 : W := mkw 0xb18ae31e6970d36c 0x32cfe39879f0f3cc

def z1382 : W := mkw 0x007fffff77dcc800 0x030fffffffe88c00

def z1383 : W := mkw 0x110a611829305344 0x0043e18839f071c0

def z1384 : W := mkw 0x004596e001deec00 0x030fffe001fffc00

def z1385 : W := mkw 0xa800c25444608a2a 0xffbfc27447e08e3f

def z1386 : W := mkw 0x110aa3082950d144 0x0043e18839f071c0

def z1387 : W := mkw 0xc085501481bd03b0 0xc0effc1f81ff03f0

def z1388 : W := mkw 0xc087781e81bd03b0 0x00cfec1b81f703c0

def z1389 : W := mkw 0x002a611f76000000 0x0000219ffe000000

def z1390 : W := mkw 0x545087e08843fcd5 0xfff403e0001fffff

def z1391 : W := mkw 0xf185d214c9fdd3fc 0xf2efd21441fff3fc

def z1392 : W := mkw 0xc087781e81bd03b0 0xc3effe7f81ff8ff0

def z1393 : W := mkw 0x015fbfe821deed00 0x030fffe001fffc00

def z1394 : W := mkw 0xa83bffff76e88a2a 0xfcbbffffffe0023f

def z1395 : W := mkw 0x54000000880334d5 0xfffc1014001fffff

def z1396 : W := mkw 0x002bfb1f76000000 0x000bff9ffe000000

def z1397 : W := mkw 0x00559ee000ceac00 0x030fffe001fffc00

def z1398 : W := mkw 0xa801501400e88a2a 0xffbfd27447e88e3f

def z1399 : W := mkw 0x003bffff76200300 0x00cbfffffe0003c0

def z1400 : W := mkw 0xa801d25444e88a2a 0xffbffe7fc7e88e3f

def z1401 : W := mkw 0x007fbfe065deec00 0x030fffe001fffc00

def z1402 : W := mkw 0xa829d6ff76e88a2a 0xffbfffffffe88e3f

def z1403 : W := mkw 0x7502a7a08973f7dd 0xffffffe001ffffff

def z1404 : W := mkw 0x003845bf76000000 0x0000019ffe000000

def z1405 : W := mkw 0x317887e17e42fc4c 0x330003e07e00fc0c

def z1406 : W := mkw 0x313ae3586d70d34c 0x32cfe39879f0f3cc

def z1407 : W := mkw 0x283887e17640880a 0xffbc3ffffe088e3f

def z1408 : W := mkw 0x110ae31869305344 0x00cfe39879f073c0

def z1409 : W := mkw 0x003aeffb76000000 0x000beffbfe000000

def z1410 : W := mkw 0x007fffff76062400 0x000bfffffe070000

def z1411 : W := mkw 0x0038c35f76000000 0x0000001ffe000000

def z1412 : W := mkw 0xa80bfb5e64e88a2a 0xffbfffffffe88e3f

def z1413 : W := mkw 0x147887e17e42fc45 0x3f1003e07e00fc0f

def z1414 : W := mkw 0x002ae31f76000000 0x0003c01ffe000000

def z1415 : W := mkw 0xf1800000882113fc 0xf0e00000000003fc

def z1416 : W := mkw 0x54000000880334d5 0xfcf00000001773ff

def z1417 : W := mkw 0x005087e11242ec00 0x030003e07e00fc00

def z1418 : W := mkw 0x002a601f76000000 0x000be01ffe000000

def z1419 : W := mkw 0xa801d25444e88a2a 0xffb7c26047e88e3f

def z1420 : W := mkw 0xa839d35464e88a2a 0xffbfd27447e88e3f

def z1421 : W := mkw 0x003f3dab339c0000 0x000ffd8bb9ff0000

def z1422 : W := mkw 0x0057bb4001dcc800 0x020fff8001fff000

def z1423 : W := mkw 0x000ae31860000000 0x000bff9ff8000000

def z1424 : W := mkw 0x002f781f779c0000 0x000ffc1fffff0000

def z1425 : W := mkw 0x0001100000880000 0xffbfd27447e88e3f

def z1426 : W := mkw 0x00559fe000ceec00 0x030fdfe001effc00

def z1427 : W := mkw 0xfc57bfe089fffeff 0xffffffe001ffffff

def z1428 : W := mkw 0x803bffff76a80220 0xffbfffffffe88e3f

def z1429 : W := mkw 0x75000000882113dd 0xfcf00000000003ff

def z1430 : W := mkw 0x00559ee001deec00 0x030fde6001fffc00

def z1431 : W := mkw 0x0057bfe001deec00 0x020fef8001f7f000

def z1432 : W := mkw 0x318eeb1a6974d34c 0x32cfe39879f0f3cc

def z1433 : W := mkw 0x0077bfe117deec00 0x030fffe007fffc00

def z1434 : W := mkw 0xa831da5644e88a2a 0xffbfd27447e88e3f

def z1435 : W := mkw 0x0002a7a11350c000 0x020ffffffff0f000

def z1436 : W := mkw 0x003bbfef36000000 0x000bffefbe000000

def z1437 : W := mkw 0x0000401556000000 0x0000001ffe000000

def z1438 : W := mkw 0x0003feff56000000 0x000bfffffe000000

def z1439 : W := mkw 0x5402a3008953f4d5 0xffffe38001ffffff

def z1440 : W := mkw 0x203bffff76e88a08 0x338fffffffe88e0c

def z1441 : W := mkw 0x0047380001deec00 0x0307c00001fffc00

def z1442 : W := mkw 0x0028000176000000 0x0000001ffe000000

def z1443 : W := mkw 0x54000000880334d5 0x3f5000000017fdcf

def z1444 : W := mkw 0xa8bfffff77fc8b2a 0xffbfffffffe88e3f

def z1445 : W := mkw 0xe18f781ee1bd03b8 0xc0effc1f81ff03f0

def z1446 : W := mkw 0x0056afa00156e400 0x0003ed8001f77000

def z1447 : W := mkw 0x310ae3186970d34c 0x004be39879f071c0

def z1448 : W := mkw 0xa83bfb5f76e88a2a 0xffbfd27fffe88e3f

def z1449 : W := mkw 0x007fbb4a21dcc800 0x0003c00001e00000

def z1450 : W := mkw 0x0039dfff76000000 0x00001ffffe000000

def z1451 : W := mkw 0x000224a001122400 0x030fffe001fffc00

def z1452 : W := mkw 0x0001d25444c88800 0xffbfd27447e88e3f

def z1453 : W := mkw 0x280086e15640880a 0x3f183ffffe008c0f

def z1454 : W := mkw 0x003a6dbf32000000 0x00002d9fb8000000

def z1455 : W := mkw 0xc887781e81bd0bb2 0xcdfffc1f81ff0ff3

def z1456 : W := mkw 0x00395cff76000000 0x00083ffffe000000

def z1457 : W := mkw 0xa801505444a80a2a 0xfdbfd07447e80e3f

def z1458 : W := mkw 0x003bffff76022400 0x030bfffffe00fc00

def z1459 : W := mkw 0x000004a112000000 0x000c3ffffe1f0000

def z1460 : W := mkw 0x000004a112000000 0x328c3ffffe00820c

def z1461 : W := mkw 0x283bffff7640880a 0xffbffffffe088e3f

def z1462 : W := mkw 0x8001d25444a80220 0xffbfd27447e88e3f

def z1463 : W := mkw 0x003b3dab32000000 0x000bfd8bb8000000

def z1464 : W := mkw 0x002b7cbf76000000 0x000bfffffe000000

def z1465 : W := mkw 0x003b7dbf32000000 0x0003ed8bb8000000

def z1466 : W := mkw 0x8028401f76200220 0xc0a0001ffe000230

def z1467 : W := mkw 0x002bfa5f76000000 0x000bfe7ffe000000

def z1468 : W := mkw 0x007fffff77144000 0x000bfffffe000000

def z1469 : W := mkw 0x212ae31f7770c308 0x0003c01fffe00000

def z1470 : W := mkw 0x2001d25040e88a08 0xffbfd27447e88e3f

def z1471 : W := mkw 0xfc000000882336ff 0xfff40000001fffff

def z1472 : W := mkw 0xc087781e81bd03b0 0xf2effe1fc1ff83fc

def z1473 : W := mkw 0x803bffff76200220 0xc0abfffffe000230

def z1474 : W := mkw 0x0007380001dcc000 0x020ffc0001fff000

def z1475 : W := mkw 0x007fffff77deec00 0x030bffffffe0fc00

def z1476 : W := mkw 0x007e2dab33deec00 0x03042d8bb9fffc00

def z1477 : W := mkw 0x4086280a81150190 0x004fec0b81f701c0

def z1478 : W := mkw 0xe087781ec1bd03b8 0xf0effc1fc1ff03fc

def z1479 : W := mkw 0x540192419ac998d5 0xffffd27fffe88fff

def z1480 : W := mkw 0x3100c2104970d34c 0x32cfe39879f0f3cc

def z1481 : W := mkw 0xc4d51ce7928f2cb1 0xcd301c67860f0c33

def z1482 : W := mkw 0x540224a99b1335d5 0x00402d8bb81771c0

def z1483 : W := mkw 0xd40040159a2112f5 0xfcf0001ffe0003ff

def z1484 : W := mkw 0x5457bb4089dffcd5 0xfff7c00001ffffff

def z1485 : W := mkw 0x007e2dab33166400 0x030c3ffffe1ffc00

def z1486 : W := mkw 0x7500c210c973f7dd 0xffffd27447ffffff

def z1487 : W := mkw 0x4087781a81bd0390 0x00cffc1b81ff03c0

def z1488 : W := mkw 0xd487781e89bf37f5 0xfff7c00001ffffff

def z1489 : W := mkw 0x0039deff76000000 0x000bde7ffe000000

def z1490 : W := mkw 0x0056afa001deec00 0x030fef8001fffc00

def z1491 : W := mkw 0x000004a112000000 0x00001fe7fe000000

def z1492 : W := mkw 0x00033ca112000000 0x000bfffffe000000

def z1493 : W := mkw 0x005597e001deec00 0x030fd3e001fffc00

def z1494 : W := mkw 0x003b3def36000000 0x00083ffffe000000

def z1495 : W := mkw 0x000ae7b972000000 0x000bef9bf8000000

def z1496 : W := mkw 0xa87fffff77fcca2a 0xffbfffffffe88e3f

def z1497 : W := mkw 0x390ae3586d70db4e 0x32cfe39879f0f3cc

def z1498 : W := mkw 0x0028000b76000000 0x0000000bfe000000

def z1499 : W := mkw 0x000004a112000000 0x00002febfe000000

def z1500 : W := mkw 0x540004a0880334d5 0x034c3fe0001ffdc0

def z1501 : W := mkw 0x003b3deb32000000 0x00003debb8000000

def z1502 : W := mkw 0xa801d25444e88a2a 0xffb3c27447e08e3f

def z1503 : W := mkw 0x80ffffff77feef20 0x030ffffffffffc00

def z1504 : W := mkw 0xc4b51ce7968f24b1 0xcd301c67860f0c33

def z1505 : W := mkw 0x0031def756000000 0x000bfffffe000000

def z1506 : W := mkw 0x0013bfe112c88800 0xffbfffffffe88e3f

def z1507 : W := mkw 0x003fffff77bc0300 0x00cfffffffff03c0

def z1508 : W := mkw 0xd084000089bd13f4 0xf2e4000001fff3fc

def z1509 : W := mkw 0xfd01d254cdfbffff 0xffffd27447ffffff

def z1510 : W := mkw 0x00073900019c4000 0x000ffd8001ff7000

def z1511 : W := mkw 0x0008401972000000 0x0000001ffe000000

def z1512 : W := mkw 0xa839dff776e88a2a 0xffbfdff7ffe88e3f

def z1513 : W := mkw 0xfc01d254cce99aff 0xffffd27447e88fff

def z1514 : W := mkw 0x0056a7e001deec00 0x030fe3e001fffc00

def z1515 : W := mkw 0x007ffffb73deec00 0x030ffffbf9fffc00

def z1516 : W := mkw 0xa829d25f76e88a2a 0x0003c01fffe00000

def z1517 : W := mkw 0xa801924444c8882a 0xff3fd26447e88c3f

def z1518 : W := mkw 0xa00bfb1e60e88228 0xf2afff9ff9e8823c

def z1519 : W := mkw 0xc085581e80ad03b0 0xc0efdc1f81ef03f0

def z1520 : W := mkw 0xa800c2144460822a 0xffbfd27447e88e3f

def z1521 : W := mkw 0xc087781e81bd03b0 0xc063fc0f81ff01f0

def z1522 : W := mkw 0x203bffff76608208 0x000bffffffe00000

def z1523 : W := mkw 0x540000008953f4d5 0xfff4000001ffffff

def z1524 : W := mkw 0x003bbfeb32000000 0x000bfffffe000000

def z1525 : W := mkw 0x5401d254cc0334d5 0xffffd274461fffff

def z1526 : W := mkw 0x203bffff76200208 0x308bfffffe00020c

def z1527 : W := mkw 0x003ae7f976000000 0x000bfffffe000000

def z1528 : W := mkw 0x0057bfe601deec00 0x030fffe781fffc00

def z1529 : W := mkw 0x002ae31b72000000 0x000be39bf8000000

def z1530 : W := mkw 0x3108c3186860d34c 0x32cfc39879e0f3cc

def z1531 : W := mkw 0x0039585f76000000 0x0000001ffe000000

def z1532 : W := mkw 0x54551ce0888f3cd5 0xfff41c60001fffff

def z1533 : W := mkw 0x0033bfe716000000 0x000bfffffe000000

def z1534 : W := mkw 0x00be2dab33140100 0x00002d8bb8000000

def z1535 : W := mkw 0x5413bfe0880334d5 0xffffffe0001fffff

def z1536 : W := mkw 0x003bffff76022400 0xffbffffffe1ffe3f

def z1537 : W := mkw 0xa801d25444e88a2a 0xfffff27c47f88fff

def z1538 : W := mkw 0x007fffff76ceec00 0x030bfffffe0ffc00

def z1539 : W := mkw 0x3c3887e17e42bc4f 0x3f1003e07e00fc0f

def z1540 : W := mkw 0x4007781881bd0390 0xc0effc1f81ff03f0

def z1541 : W := mkw 0x002a280b32000000 0x00002c0bb8000000

def z1542 : W := mkw 0xc082601e813103b0 0xc0effc1f81ff03f0

def z1543 : W := mkw 0x80bfffff77bc0320 0xc0afffffffe80230

def z1544 : W := mkw 0x5401924088cbbcd5 0xffffd26001ffffff

def z1545 : W := mkw 0xc087791e81bd43b0 0xc0effd9f81ff73f0

def z1546 : W := mkw 0x540004a0880334d5 0xfff41c60001fffff

def z1547 : W := mkw 0x000004a112000000 0x00083d9fb8000000

def z1548 : W := mkw 0x54000000880110d5 0xfff4000000088fff

def z1549 : W := mkw 0x0057bfe001deec00 0xffbfffe001fffe3f

def z1550 : W := mkw 0x54000000880334d5 0xfff40260461fffff

def z1551 : W := mkw 0xa801d25556e88a2a 0xffbfd27fffe88e3f

def z1552 : W := mkw 0xa83bffff7620022a 0x000bfffffe000000

def z1553 : W := mkw 0x007fffff77deec00 0x030fffebb9fffc00

def z1554 : W := mkw 0x00380cab32000000 0x00000c0bb8000000

def z1555 : W := mkw 0x000b781e60000000 0x000bfc1ff8000000

def z1556 : W := mkw 0x0003b7e001daec00 0x030fffe001fffc00

def z1557 : W := mkw 0x003bffff76000000 0x3f1bfffffe008c0f

def z1558 : W := mkw 0x003fffff779e2400 0x030ffffffffffc00

def z1559 : W := mkw 0x003bffff76000000 0x030ffffffe088c00

def z1560 : W := mkw 0xc086601881bd03b0 0xc0effc1f81ff03f0

def z1561 : W := mkw 0x54562da0891774d5 0xfff42d80001fffff

def z1562 : W := mkw 0x003bffff77100000 0x000ffffffff00000

def z1563 : W := mkw 0x54000000880110d5 0xfcf40000001f03ff

def z1564 : W := mkw 0xc887785e85bd0bb2 0xc0effc1f81ff03f0

def z1565 : W := mkw 0x40073800819d0090 0x004ffc0b81ff01c0

def z1566 : W := mkw 0x00300ca312000000 0x00002d8bb8000000

def z1567 : W := mkw 0x007fffff77deec00 0x010bffffffef0c00

def z1568 : W := mkw 0x54073800899f34d5 0xfffffc0001ffffff

def z1569 : W := mkw 0xf584000089fff7fd 0xfff4000001ffffff

def z1570 : W := mkw 0x003bbfeb32c88800 0x030fffebb9e88c00

def z1571 : W := mkw 0x54000000880334d5 0xfffc2018001fffff

def z1572 : W := mkw 0x007fffff33deec00 0x030fffffb9fffc00

def z1573 : W := mkw 0x0007380a019c0000 0x000ffc0b81ff0000

def z1574 : W := mkw 0x1000401008201244 0x32cfe39879f0f3cc

def z1575 : W := mkw 0xe887781e81bd03ba 0xfcfffc1f81ff03ff

def z1576 : W := mkw 0x1000820008409044 0x32cfe39879f0f3cc

def z1577 : W := mkw 0x00073ca1139c0000 0x000fffffffff0000

def z1578 : W := mkw 0x000086a00042a400 0x030fffe001fffc00

def z1579 : W := mkw 0xf988401eec2113fe 0xfcf0001ffe0003ff

def z1580 : W := mkw 0x0013ffff12000000 0x000bfffffe000000

def z1581 : W := mkw 0x0029d6ff76000000 0x000bfffffe000000

def z1582 : W := mkw 0x2028401f76200208 0x3080001ffe00020c

def z1583 : W := mkw 0x00300ca312000000 0x00083ffffe000000

def z1584 : W := mkw 0xa83bffff76c8882a 0xff3bfffffe088c3f

def z1585 : W := mkw 0x003bfb5f76000000 0x000bfc1ffe000000

def z1586 : W := mkw 0xf985d254cdfddbfe 0xffffd27447ffffff

def z1587 : W := mkw 0x007aafeb3242ec00 0x03002febb800fc00

def z1588 : W := mkw 0x0002a3000152e400 0x030fe38001fffc00

def z1589 : W := mkw 0xa93bffff77f8cb2a 0x000bffffffe00000

def z1590 : W := mkw 0x540004a0880334d5 0xfff403e0001fffff

def z1591 : W := mkw 0x54000000880334d5 0xfffc1260001fffff

def z1592 : W := mkw 0xc003701c81b903b0 0xc0effc1f81ff03f0

def z1593 : W := mkw 0xa801d25c44e88b2a 0xffffd27c47e88fff

def z1594 : W := mkw 0x007fbfeb33dcc800 0x0003ed8bb9e00000

def z1595 : W := mkw 0x213bffff7640c008 0x000bfffffe000000

def z1596 : W := mkw 0x540225a19b1374d5 0x00402d8bb81771c0

def z1597 : W := mkw 0x000196e112000000 0x000bfffffe000000

def z1598 : W := mkw 0x217fffff77feef08 0x030ffffffffffc00

def z1599 : W := mkw 0x4087380a819d0190 0xc0effc1f81ff03f0

def z1600 : W := mkw 0x003b7dbf32000000 0x000bfffffe000000

def z1601 : W := mkw 0xa801d6f556eaae2a 0xffbffffffffffe3f

def z1602 : W := mkw 0x210ae7b97370c308 0x000bffffffe00000

def z1603 : W := mkw 0x00111ce112000000 0x00083ffffe000000

def z1604 : W := mkw 0x007fffff77dcc800 0x020ffffffff0f000

def z1605 : W := mkw 0x00073ca0019e2400 0x000ffd8001ff7000

def z1606 : W := mkw 0x883bffff76c88822 0xcf3fffffffe88c33

def z1607 : W := mkw 0xc007781481bd02b0 0xc0effc1f81ff03f0

def z1608 : W := mkw 0x54062ca19b1734d5 0x00402d8bb81771c0

def z1609 : W := mkw 0x00399fe776000000 0x00083ffffe000000

def z1610 : W := mkw 0x00bfffff77140100 0x000bfffffe000000

def z1611 : W := mkw 0xa80044b55620022a 0xfcb83ffffe00023f

def z1612 : W := mkw 0x003bffff76000000 0x0003ed9ffe000000

def z1613 : W := mkw 0x0046a7a001deec00 0x030fffe001fffc00

def z1614 : W := mkw 0x54be2dabbb1735d5 0x00402d8bb81771c0

def z1615 : W := mkw 0x887fffff768e2c22 0xcd3bfffffe0f0c33

def z1616 : W := mkw 0xa80bf7fd76e88a2a 0xffbfffffffe88e3f

def z1617 : W := mkw 0xa839deff76e88a2a 0xffbfde7fffe88e3f

def z1618 : W := mkw 0x00073800019c0000 0x020fff8001fff000

def z1619 : W := mkw 0x00073800019c0000 0x000ffc1f81ff0000

def z1620 : W := mkw 0x007fbfea21deec00 0x030fffe001fffc00

def z1621 : W := mkw 0xdc0110448c8b3cf7 0xfff41064061fffff

def z1622 : W := mkw 0x007fbfe133deec00 0x030fffe039fffc00

def z1623 : W := mkw 0x0006a30001dcc000 0x020fe38001fff000

def z1624 : W := mkw 0x00d7bfea01deed00 0x030fffe001fffc00

def z1625 : W := mkw 0x002ae31f7750c000 0x020fe39ffff0f000

def z1626 : W := mkw 0xa803feff56e88a2a 0xffbfffffffe88e3f

def z1627 : W := mkw 0x007fffff77deec00 0x0003ed8bb9f77000

def z1628 : W := mkw 0x800154b512a80220 0xc0afffffffe80230

def z1629 : W := mkw 0x200ae7b972608208 0xffbfffffffe88e3f

def z1630 : W := mkw 0x003bffff76000000 0x0003dc7ffe000000

def z1631 : W := mkw 0x3002e2184970934c 0x32cfe39879f0f3cc

def z1632 : W := mkw 0xfc57fff4cdfffeff 0xfffffff447ffffff

def z1633 : W := mkw 0x000264b913300300 0x00cffffffff003c0

def z1634 : W := mkw 0x00562da001166400 0x000fed8001f77000

def z1635 : W := mkw 0x0057bfea01deec00 0x030fffeb81fffc00

def z1636 : W := mkw 0x0057fff557deec00 0x030ffffffffffc00

def z1637 : W := mkw 0xc0ffffffb3ffefb0 0xc3efffffb9fffff0

def z1638 : W := mkw 0x002804ab32000000 0x00002d8bb8000000

def z1639 : W := mkw 0x217fffff77fccb08 0x000bffffffe00000

def z1640 : W := mkw 0x215fbfe061deec08 0x030fffe001fffc00

def z1641 : W := mkw 0x040004a112022401 0x0d183ffffe000c03

def z1642 : W := mkw 0x00022cab12000000 0x00083ffffe000000

def z1643 : W := mkw 0xa80040155620022a 0xfcb0001ffe00023f

def z1644 : W := mkw 0xc087380e819d01b0 0xc06ffc0f81ff01f0

def z1645 : W := mkw 0x310ae3186970d34c 0x32cfff9879fff3cc

def z1646 : W := mkw 0x003bfb5e64000000 0x000bff9ff8000000

def z1647 : W := mkw 0x310a61182970d34c 0x32cfe19839f0f3cc

def z1648 : W := mkw 0xc887785e85bd0bb2 0xfffffe7fc7ff8fff

def z1649 : W := mkw 0x140087a11a42f445 0x3f1003e07e00fc0f

def z1650 : W := mkw 0x003bffff76000000 0x000bffebb8000000

def z1651 : W := mkw 0xe887785ec5bd0bba 0xfdfffc7fc7ff0fff

def z1652 : W := mkw 0x003bffff76000000 0x020ffffffe10f000

def z1653 : W := mkw 0x000004a112000000 0xfcb83ffffe00023f

def z1654 : W := mkw 0x000004a112000000 0xc0ac3ffffe080230

def z1655 : W := mkw 0xfc0196e088ebbeff 0xffffffe001ffffff

def z1656 : W := mkw 0x5444000089dffcd5 0x0344000001fffdc0

def z1657 : W := mkw 0xc087781e81bd03b0 0xc0e3ec1f81f703f0

def z1658 : W := mkw 0x003bffff7770c300 0x02cffffffff0f3c0

def z1659 : W := mkw 0x003bffff76000000 0x00cffffffe1003c0

def z1660 : W := mkw 0xc086681e813503b0 0xc0efec1f81f703f0

def z1661 : W := mkw 0x000bffbf72000000 0x000bfffffe000000

def z1662 : W := mkw 0x317ffffb7bfeff4c 0x33cffffbf9ffffcc

def z1663 : W := mkw 0xc887781e85bd03b2 0xccfffc1f87ff03f3

def z1664 : W := mkw 0x803fffff77bc0220 0xc0afffffffff0230

def z1665 : W := mkw 0x003fffff77140000 0x000bfffffe170000

def z1666 : W := mkw 0x880114e516880822 0xcd383ffffe080c33

def z1667 : W := mkw 0x54000000880334d5 0xff300000000ffc3f

def z1668 : W := mkw 0x310a60186930134c 0x32cfe39879f0f3cc

def z1669 : W := mkw 0xa83bffff76e88a2a 0x030fffffffe88c00

def z1670 : W := mkw 0xfc004014cc2336ff 0xfff40014461fffff

def z1671 : W := mkw 0x883b3def36880822 0xcd303defbe080c33

def z1672 : W := mkw 0x750ae318e973f7dd 0xfff7c00001ffffff

def z1673 : W := mkw 0x003bffff76000000 0x0003fdefbe000000

def z1674 : W := mkw 0xc0d7785e81bd0bb0 0xc0effc1f81ff03f0

def z1675 : W := mkw 0x007fffff768e2c00 0x030ffffffe1ffc00

def z1676 : W := mkw 0x540004a19a0334d5 0xfff40060061fffff

def z1677 : W := mkw 0x000154b512000000 0x000bfffffe000000

def z1678 : W := mkw 0x00562da113166400 0x00002d8bb8177000

def z1679 : W := mkw 0xa83a6dbf7620022a 0xfcb02d9ffe00023f

def z1680 : W := mkw 0x003887e176000000 0x000003fffe000000

def z1681 : W := mkw 0xd485501489bf37f5 0xffffd27447ffffff

def z1682 : W := mkw 0x4002200081110090 0xc0effc1f81ff03f0

def z1683 : W := mkw 0x940154b51aaa3665 0xffbfd3f47fe8fe3f

def z1684 : W := mkw 0x310ae3186970d34c 0x024fe38839f0f1c0

def z1685 : W := mkw 0x000114e516000000 0x00083ffffe000000

def z1686 : W := mkw 0xdc000000888b3cf7 0xfff40000001fffff

def z1687 : W := mkw 0x000ae31972000000 0x000be39ffe000000

def z1688 : W := mkw 0x0057bfe045deec00 0x030fffe047fffc00

def z1689 : W := mkw 0x54000000880110d5 0x00400000000001c0

def z1690 : W := mkw 0x003b7dbf76000000 0x000bfd9ffe000000

def z1691 : W := mkw 0x000ae31e60000000 0x000be39ff8000000

def z1692 : W := mkw 0x0057bfa001dee400 0x020fff8001fff000

def z1693 : W := mkw 0xfc84000089ffbfff 0xfff4000001ffffff

def z1694 : W := mkw 0xc0b7785e85bd03b0 0xc0effc1f81ff03f0

def z1695 : W := mkw 0xa801d25444e88a2a 0xffbffe7447ff8e3f

def z1696 : W := mkw 0xc0d7791e81bd43b0 0xc0effc1f81ff03f0

def z1697 : W := mkw 0x003bffff76880000 0x000fffffffe80000

def z1698 : W := mkw 0x00311ce716000000 0x00001fe7fe000000

def z1699 : W := mkw 0x003bffff76000000 0x000bef9bf8000000

def z1700 : W := mkw 0x283bffff7640880a 0x000bfffffe000000

def z1701 : W := mkw 0xfc44000089fffeff 0xfff4000001ffffff

def z1702 : W := mkw 0x213bffff7770c308 0x328fffffffe0820c

def z1703 : W := mkw 0x5400000088cbbcd5 0xfff4000001ffffff

def z1704 : W := mkw 0x0028401f76000000 0xffbc127ffe088e3f

def z1705 : W := mkw 0x203aefbb72608208 0x328fef9bf9e0820c

def z1706 : W := mkw 0x440114e1928b2c91 0xcd301c67860f0c33

def z1707 : W := mkw 0xa83fffff77fc8a2a 0xffbfffffffff8e3f

def z1708 : W := mkw 0xa18ffb1e61fcc328 0x000bff9ff9e00000

def z1709 : W := mkw 0x283bffff7600000a 0x3c1bfffffe00000f

def z1710 : W := mkw 0x000044bf12000000 0x00083ffffe000000

def z1711 : W := mkw 0xfc80401fde2113ff 0xfcf0001ffe0003ff

def z1712 : W := mkw 0x007fffff768c0800 0x000bfffffe000000

def z1713 : W := mkw 0xa83bffff76a8022a 0xfcbfffffffe8023f

def z1714 : W := mkw 0x002b781f76000000 0x0003c01ffe000000

def z1715 : W := mkw 0x003bfffb72000000 0x000bfffbf8000000

def z1716 : W := mkw 0x0007bb4001dcc800 0x030fffe001fffc00

def z1717 : W := mkw 0x003b7dff76000000 0x00003dfffe000000

def z1718 : W := mkw 0x00551ce1128e2c00 0x01001c67860f0c00

def z1719 : W := mkw 0x310ae3186970d34c 0x3243e38879f0f1cc

def z1720 : W := mkw 0x145087e11a42fc45 0x030003e03800fc00

def z1721 : W := mkw 0x0000000112000000 0xffbc127ffe088e3f

def z1722 : W := mkw 0xa801505404e88a2a 0xffbfd07407e88e3f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z9,z3,z4,z5,z6])],[(0,[z10,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z11,z5,z12,z6])],[(0,[z13,z2,z3,z4,z5,z14,z6]),(0,[z2,z3,z15,z16,z4,z5,z6]),(0,[z2,z3,z4,z17,z5,z12,z6])],[(0,[z18,z13,z2,z3,z4,z5,z6]),(0,[z19,z8,z2,z3,z16,z5,z6]),(0,[z20,z8,z2,z3,z4,z5,z6])],[(0,[z21,z2,z3,z16,z4,z5,z6]),(0,[z8,z2,z22,z3,z4,z5,z6])],[(0,[z23,z2,z3,z24,z4,z5,z6]),(0,[z19,z2,z3,z4,z5,z25,z6]),(0,[z8,z2,z3,z26,z4,z5,z6])],[(0,[z8,z2,z3,z27,z4,z5,z6]),(0,[z8,z2,z3,z28,z4,z5,z6]),(0,[z8,z2,z3,z4,z29,z30,z6]),(0,[z31,z8,z3,z4,z5,z6,z32]),(0,[z8,z2,z3,z4,z33,z34,z6]),(0,[z35,z8,z2,z3,z4,z36,z6])],[(0,[z2,z3,z16,z4,z30,z5,z6]),(0,[z2,z37,z3,z4,z5,z12,z6]),(1,[z8,z2,z38,z4,z5,z6]),(0,[z0,z8,z2,z3,z4,z5,z39]),(0,[z8,z2,z3,z4,z40,z5,z6]),(1,[z8,z2,z4,z5,z6,z41])],[(0,[z13,z42,z2,z3,z4,z5,z6]),(0,[z8,z2,z43,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z12,z6,z39])],[(1,[z13,z44,z3,z4,z5,z6]),(0,[z45,z45,z2,z3,z4,z5,z6]),(0,[z46,z8,z3,z4,z30,z5,z6]),(0,[z47,z8,z3,z4,z5,z6,z48]),(0,[z8,z2,z49,z3,z4,z50,z5]),(0,[z8,z2,z51,z3,z4,z5,z6])],[(0,[z52,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z53,z5,z6])],[(0,[z2,z54,z3,z4,z55,z5,z6]),(0,[z8,z2,z56,z3,z4,z5,z6]),(0,[z35,z57,z8,z2,z3,z4,z6])],[],[(0,[z13,z2,z3,z4,z34,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z58])],[(0,[z2,z54,z3,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z59,z5,z6])]],
   [[(0,[z19,z2,z3,z4,z30,z5,z6]),(0,[z60,z2,z3,z4,z17,z5,z6])],[(0,[z8,z61,z2,z3,z4,z5,z6]),(0,[z45,z2,z62,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z50,z5,z6]),(0,[z63,z45,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z64,z5,z6]),(0,[z8,z2,z3,z65,z4,z5,z6])],[(0,[z2,z54,z3,z4,z5,z66,z6]),(0,[z35,z2,z54,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z6]),(0,[z8,z2,z3,z67,z4,z5,z6]),(0,[z8,z68,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z69])],[(0,[z2,z70,z3,z16,z4,z5,z6]),(0,[z45,z2,z3,z71,z4,z5,z6]),(0,[z8,z2,z72,z3,z4,z5,z6]),(0,[z0,z8,z2,z73,z4,z5,z6])],[(0,[z8,z54,z3,z4,z5,z74,z6]),(0,[z75,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z76,z6]),(0,[z8,z2,z77,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z78,z5,z6]),(0,[z8,z2,z79,z3,z4,z5,z6])],[(0,[z2,z3,z80,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z81,z5,z6]),(0,[z8,z82,z3,z4,z5,z74,z6]),(0,[z8,z2,z3,z83,z4,z5,z6])],[(1,[z2,z3,z4,z84,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z85]),(0,[z8,z2,z3,z4,z17,z5,z39])],[(0,[z2,z9,z3,z16,z4,z5,z6]),(0,[z86,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z87,z4,z5,z6]),(1,[z2,z88,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z89,z5,z6]),(0,[z19,z2,z54,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z25,z6]),(0,[z2,z3,z4,z5,z90,z12,z6])],[(0,[z8,z2,z3,z4,z5,z91,z6]),(0,[z8,z2,z92,z3,z4,z5,z6]),(0,[z8,z2,z70,z3,z93,z5,z6])],[(0,[z94,z2,z3,z4,z5,z12,z6]),(0,[z45,z2,z3,z4,z5,z6,z95]),(0,[z45,z96,z2,z3,z4,z5,z6]),(0,[z8,z2,z97,z3,z4,z5,z6])],[(0,[z19,z82,z2,z3,z4,z5,z6]),(1,[z2,z3,z98,z4,z5,z6]),(0,[z99,z45,z2,z3,z4,z5,z6]),(1,[z8,z2,z100,z4,z5,z6]),(0,[z8,z2,z101,z3,z4,z5,z6])],[(0,[z13,z2,z3,z4,z5,z102,z6]),(0,[z8,z2,z3,z4,z103,z5,z6]),(0,[z8,z2,z3,z4,z104,z5,z6]),(0,[z0,z8,z2,z4,z5,z14,z6]),(1,[z8,z2,z3,z83,z4,z5])]],
   [[(0,[z105,z8,z2,z3,z4,z5,z6]),(1,[z106,z2,z3,z4,z5,z6])],[(0,[z8,z2,z107,z3,z4,z5,z6]),(0,[z8,z2,z108,z3,z4,z5,z6])],[(0,[z2,z3,z16,z4,z5,z6,z109])],[(1,[z54,z3,z4,z30,z5,z6]),(0,[z110,z2,z3,z4,z5,z12,z6]),(0,[z57,z111,z2,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z15,z4,z6])],[(0,[z8,z112,z2,z3,z4,z5,z6]),(1,[z113,z2,z3,z4,z12,z6]),(0,[z8,z2,z114,z3,z4,z5,z6])],[(0,[z115,z8,z2,z3,z4,z5,z6]),(0,[z18,z2,z3,z16,z4,z5,z6]),(0,[z8,z2,z3,z116,z4,z5,z6]),(0,[z8,z2,z3,z4,z30,z5,z6]),(0,[z8,z2,z4,z117,z5,z118,z6]),(1,[z8,z119,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z50,z5,z6])],[],[(0,[z120,z8,z54,z3,z4,z5,z6]),(0,[z8,z96,z54,z3,z4,z5,z6])],[(0,[z2,z3,z98,z4,z5,z12,z6]),(0,[z8,z2,z121,z3,z4,z5,z6]),(0,[z8,z2,z122,z3,z4,z5,z6])],[(0,[z2,z54,z51,z3,z4,z5,z6]),(0,[z13,z2,z123,z3,z4,z5,z6]),(0,[z19,z0,z2,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z5,z6,z109]),(0,[z124,z125,z2,z3,z4,z5,z6]),(1,[z8,z2,z126,z3,z4,z6])],[(0,[z8,z2,z3,z127,z4,z5,z6]),(0,[z45,z2,z3,z128,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z129])],[(0,[z130,z19,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z131,z5,z6]),(0,[z8,z51,z119,z3,z4,z5,z6])],[],[(0,[z13,z2,z3,z4,z11,z5,z6]),(0,[z2,z62,z3,z16,z4,z5,z6]),(0,[z132,z31,z8,z3,z4,z5,z6]),(0,[z8,z2,z4,z11,z5,z14,z6])],[(0,[z133,z8,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z54,z3,z4,z5,z6]),(0,[z8,z134,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z135,z4,z5,z6])],[(0,[z136,z13,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z137]),(1,[z8,z138,z3,z4,z5,z6]),(0,[z8,z2,z51,z3,z15,z4,z5])],[(0,[z2,z54,z49,z3,z4,z5,z6]),(0,[z139,z2,z3,z4,z117,z5,z6]),(0,[z8,z2,z3,z140,z4,z5,z6]),(1,[z35,z8,z2,z3,z6,z48])],[(0,[z8,z54,z3,z4,z117,z5,z6]),(0,[z2,z3,z4,z141,z5,z12,z6]),(0,[z45,z2,z3,z4,z5,z14,z6]),(0,[z8,z82,z2,z3,z4,z5,z6])],[(0,[z142,z8,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z12,z6]),(0,[z8,z2,z3,z4,z5,z6,z143])],[(0,[z42,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z24,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z144]),(0,[z8,z125,z96,z3,z4,z5,z6]),(0,[z57,z8,z2,z3,z4,z117,z6])],[(0,[z8,z2,z3,z4,z5,z145,z6]),(0,[z31,z8,z3,z71,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z146,z6]),(0,[z8,z2,z3,z4,z147,z6,z148])],[(0,[z113,z2,z54,z3,z4,z5,z6]),(1,[z8,z149,z150,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z151]),(0,[z8,z2,z3,z4,z152,z5,z6])],[(0,[z8,z2,z3,z4,z5,z153,z6])],[(0,[z8,z44,z150,z3,z4,z5,z6]),(0,[z19,z2,z3,z24,z4,z5,z6])],[(0,[z2,z3,z154,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z155,z5,z6])],[(0,[z2,z156,z54,z3,z4,z5,z6]),(0,[z13,z2,z3,z4,z117,z5,z6]),(0,[z8,z2,z3,z4,z33,z5,z6])],[(0,[z45,z2,z3,z4,z5,z157,z6]),(1,[z8,z2,z4,z5,z118,z6]),(0,[z8,z2,z73,z4,z5,z158,z6])],[(0,[z13,z2,z3,z93,z4,z5,z6]),(0,[z13,z2,z3,z4,z17,z5,z6]),(0,[z8,z2,z3,z4,z159,z5,z6]),(0,[z8,z2,z3,z4,z160,z5,z6]),(0,[z8,z161,z2,z3,z4,z5,z6]),(0,[z0,z8,z2,z3,z80,z4,z5])],[(0,[z2,z54,z3,z162,z4,z5,z6]),(0,[z18,z23,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z163]),(0,[z45,z2,z3,z4,z34,z5,z6]),(0,[z8,z2,z164,z3,z4,z5,z6]),(0,[z2,z3,z4,z11,z165,z5,z6]),(0,[z8,z2,z3,z83,z4,z11,z5]),(0,[z8,z2,z166,z51,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z109]),(0,[z8,z138,z2,z3,z4,z5,z6])]],
   [[(0,[z167,z19,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z6,z168]),(0,[z8,z2,z169,z3,z4,z30,z5])],[(0,[z19,z2,z73,z3,z4,z5,z6]),(0,[z8,z170,z2,z3,z4,z5,z6]),(0,[z8,z2,z171,z3,z4,z14,z6]),(0,[z35,z8,z2,z171,z3,z4,z6])],[(0,[z2,z3,z16,z4,z5,z6,z172]),(0,[z8,z2,z3,z4,z5,z173,z6]),(1,[z174,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z175,z6])],[(0,[z13,z2,z3,z176,z4,z5,z6]),(0,[z21,z2,z3,z4,z5,z12,z6]),(0,[z177,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z15,z176,z4,z6])],[(0,[z178,z8,z2,z3,z4,z5,z6]),(1,[z179,z2,z3,z4,z5,z6]),(0,[z180,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z181,z5,z6])],[(0,[z2,z54,z3,z4,z50,z5,z6]),(0,[z8,z2,z182,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z183,z6]),(0,[z2,z3,z93,z4,z5,z12,z6]),(0,[z2,z171,z3,z4,z5,z12,z6])],[(0,[z8,z2,z184,z3,z4,z5,z6])],[(0,[z2,z3,z16,z4,z5,z6,z48]),(1,[z2,z3,z4,z5,z12,z6]),(0,[z31,z8,z2,z3,z4,z5,z6])],[(0,[z8,z185,z2,z3,z4,z5,z6]),(0,[z8,z2,z186,z3,z4,z5,z6]),(1,[z8,z2,z187,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z188,z6]),(0,[z132,z2,z3,z16,z4,z5,z6]),(0,[z8,z82,z2,z49,z3,z4,z5]),(0,[z8,z2,z189,z4,z5,z158,z6]),(0,[z35,z8,z2,z3,z176,z5,z6]),(0,[z8,z2,z3,z190,z4,z5,z6])],[(0,[z191,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z16,z71,z4,z5,z6]),(0,[z75,z96,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z192,z4,z5,z6])],[(0,[z45,z2,z3,z4,z5,z74,z6]),(0,[z8,z2,z3,z4,z193,z5,z6])],[(0,[z194,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z195,z4,z5,z6]),(0,[z8,z150,z3,z154,z4,z5,z6]),(1,[z196,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z197,z6])],[(0,[z8,z2,z3,z4,z198,z5,z6]),(0,[z8,z2,z3,z24,z4,z5,z6]),(0,[z8,z199,z2,z3,z4,z5,z6])],[(0,[z19,z2,z189,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z200]),(0,[z45,z2,z3,z4,z5,z102,z6]),(0,[z8,z2,z3,z201,z4,z5,z6]),(0,[z202,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z166,z4,z5,z6])]],
   [[(0,[z2,z54,z54,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z5,z6,z48]),(0,[z19,z8,z203,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z204,z5,z6]),(0,[z2,z70,z3,z4,z5,z12,z6]),(0,[z8,z2,z3,z4,z205,z5,z6]),(0,[z35,z8,z206,z3,z4,z5,z6])],[(0,[z207,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z208,z4,z5,z6]),(0,[z82,z2,z3,z4,z5,z12,z6]),(1,[z45,z2,z3,z4,z209,z6]),(1,[z210,z2,z3,z4,z5,z6]),(0,[z211,z8,z2,z3,z4,z5,z6])],[(0,[z19,z2,z3,z71,z4,z5,z6])],[(0,[z46,z2,z54,z3,z4,z5,z6]),(1,[z212,z8,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z213])],[(0,[z8,z2,z3,z4,z5,z214,z6]),(0,[z8,z2,z215,z3,z4,z5,z6]),(0,[z8,z2,z73,z3,z4,z5,z6])],[(0,[z216,z8,z2,z3,z4,z5,z6]),(0,[z113,z8,z2,z3,z4,z12,z6]),(0,[z35,z217,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z176,z36,z6])],[(0,[z44,z2,z54,z3,z4,z5,z6]),(0,[z218,z8,z2,z3,z4,z5,z6])],[(0,[z2,z219,z54,z3,z4,z5,z6]),(0,[z42,z45,z2,z3,z4,z5,z6]),(0,[z8,z2,z220,z3,z4,z5,z6]),(0,[z221,z2,z3,z4,z5,z66,z6])],[(0,[z23,z45,z2,z3,z4,z5,z6]),(1,[z110,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z222]),(0,[z8,z82,z2,z3,z4,z5,z32]),(0,[z8,z82,z2,z3,z15,z4,z5]),(0,[z8,z2,z3,z4,z5,z6,z223])],[(0,[z8,z2,z3,z224,z4,z5,z6])],[(0,[z57,z13,z2,z3,z4,z5,z6]),(0,[z225,z2,z3,z4,z5,z6,z148])],[(0,[z13,z2,z3,z4,z5,z6,z39]),(1,[z226,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z227,z6]),(0,[z8,z2,z3,z4,z5,z6,z41]),(1,[z2,z3,z4,z5,z6,z228]),(1,[z229,z2,z3,z4,z5,z6])],[(0,[z2,z3,z230,z16,z4,z5,z6]),(0,[z2,z3,z4,z5,z12,z12,z6]),(0,[z45,z231,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z11,z5,z6])],[(0,[z19,z2,z3,z232,z4,z5,z6]),(0,[z2,z3,z16,z4,z5,z6,z32]),(0,[z8,z2,z3,z4,z5,z6,z172]),(0,[z31,z8,z2,z49,z3,z4,z5])]],
   [[(0,[z42,z2,z62,z3,z4,z5,z6]),(0,[z19,z31,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z12,z6,z148]),(0,[z233,z8,z2,z3,z4,z5,z6]),(0,[z8,z96,z3,z71,z4,z5,z6]),(0,[z234,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z235,z4,z117,z5]),(0,[z35,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z236,z3,z4,z5,z6]),(0,[z8,z2,z237,z3,z4,z5,z6])],[(0,[z8,z2,z238,z3,z4,z5,z6]),(0,[z47,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z176,z36,z5,z6]),(0,[z8,z2,z3,z4,z147,z5,z6])],[(0,[z13,z125,z2,z3,z4,z5,z6]),(0,[z18,z2,z3,z4,z5,z12,z6]),(0,[z8,z2,z3,z4,z239,z5,z6]),(0,[z132,z8,z3,z154,z4,z5,z6]),(0,[z8,z149,z150,z3,z4,z5,z6])],[(0,[z8,z240,z2,z3,z4,z5,z6]),(0,[z8,z2,z189,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z241,z6])],[(0,[z2,z242,z3,z4,z5,z12,z6]),(0,[z8,z2,z3,z4,z5,z6,z48])],[(0,[z8,z2,z62,z3,z4,z5,z6]),(0,[z2,z49,z3,z4,z5,z12,z6])],[(0,[z120,z2,z54,z3,z4,z5,z6]),(0,[z243,z8,z2,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z5,z6,z32]),(0,[z132,z8,z2,z73,z4,z5,z6])],[(0,[z8,z2,z3,z244,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z245,z6]),(0,[z8,z150,z3,z4,z5,z66,z6]),(0,[z8,z2,z3,z71,z4,z5,z6]),(0,[z246,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z247]),(0,[z8,z248,z2,z3,z4,z5,z6]),(0,[z8,z2,z249,z4,z5,z6,z48])],[(0,[z31,z8,z44,z3,z4,z5,z6]),(0,[z19,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z12,z6,z250])],[(0,[z8,z2,z166,z3,z4,z5,z6]),(0,[z8,z2,z3,z251,z4,z5,z6])],[(0,[z96,z2,z54,z3,z4,z5,z6]),(0,[z19,z21,z2,z3,z4,z5,z6]),(0,[z2,z3,z16,z4,z5,z14,z6]),(0,[z2,z3,z4,z5,z12,z158,z6]),(0,[z45,z2,z3,z4,z117,z5,z6]),(0,[z2,z3,z4,z252,z30,z5,z6])],[(0,[z132,z13,z2,z3,z4,z5,z6]),(0,[z31,z45,z2,z3,z4,z5,z6]),(0,[z210,z149,z2,z3,z4,z5,z6]),(0,[z8,z253,z2,z3,z4,z5,z6]),(1,[z254,z8,z3,z4,z5,z6])],[(0,[z255,z8,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z93,z4,z5,z6]),(0,[z45,z2,z3,z4,z17,z5,z6]),(1,[z246,z2,z3,z4,z5,z6]),(0,[z256,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z257,z6])],[(0,[z2,z54,z3,z24,z4,z5,z6]),(0,[z13,z2,z3,z4,z258,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z259])],[(0,[z31,z8,z2,z3,z4,z5,z32]),(0,[z31,z8,z2,z3,z15,z4,z5]),(0,[z8,z2,z3,z4,z5,z6,z260]),(0,[z8,z2,z3,z176,z4,z36,z6]),(0,[z8,z2,z3,z4,z261,z6,z148])]],
   [[(0,[z8,z2,z262,z3,z4,z5,z6]),(0,[z2,z3,z4,z84,z34,z5,z6]),(1,[z60,z2,z3,z4,z5,z6])],[(1,[z2,z156,z3,z4,z5,z6]),(0,[z263,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z264,z4,z5,z6]),(0,[z8,z2,z3,z265,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z266]),(0,[z267,z8,z2,z3,z4,z5,z6]),(0,[z268,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z269,z4,z5,z6]),(0,[z270,z8,z2,z3,z4,z5,z6])],[(0,[z271,z2,z54,z3,z4,z5,z6]),(0,[z2,z3,z272,z4,z5,z12,z6]),(0,[z8,z2,z3,z4,z5,z6,z95]),(0,[z8,z273,z2,z3,z4,z5,z6]),(0,[z8,z274,z2,z3,z4,z5,z6])],[(1,[z31,z54,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z5,z14,z6]),(0,[z45,z2,z3,z275,z4,z5,z6]),(0,[z45,z2,z3,z176,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z276,z6]),(0,[z0,z8,z2,z189,z4,z5,z6])],[(0,[z13,z2,z3,z16,z4,z5,z6]),(0,[z277,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z232,z4,z5,z6]),(0,[z8,z2,z278,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z117,z5,z151])],[(0,[z279,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z280])],[(0,[z2,z54,z73,z3,z4,z5,z6]),(0,[z2,z3,z16,z4,z34,z5,z6]),(0,[z45,z8,z231,z3,z4,z5,z6]),(0,[z8,z281,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z282,z4,z5,z6])],[(0,[z21,z8,z2,z3,z4,z5,z102]),(0,[z8,z2,z3,z4,z283,z5,z6]),(0,[z8,z2,z4,z5,z6,z284,z148])],[(0,[z2,z3,z16,z4,z5,z6,z168]),(1,[z2,z3,z4,z252,z5,z6])],[(0,[z8,z2,z3,z4,z5,z285,z6]),(0,[z31,z253,z2,z3,z4,z5,z6])],[(0,[z42,z21,z2,z3,z4,z5,z6]),(0,[z286,z2,z3,z4,z30,z5,z6])],[(1,[z2,z3,z4,z5,z287,z6]),(0,[z8,z2,z3,z288,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z289]),(0,[z13,z2,z3,z80,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z290,z6]),(1,[z2,z3,z4,z291,z5,z6]),(0,[z8,z2,z3,z292,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z32]),(0,[z293,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z294,z5,z6])],[(0,[z8,z2,z3,z4,z5,z295,z6]),(0,[z271,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z296,z5,z6]),(0,[z57,z2,z3,z16,z4,z5,z6]),(0,[z8,z2,z297,z3,z4,z5,z6]),(0,[z298,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z299,z4,z5,z6]),(0,[z8,z2,z93,z4,z34,z5,z6]),(0,[z8,z2,z70,z4,z5,z14,z6]),(1,[z8,z3,z4,z5,z6,z137])],[(0,[z8,z8,z2,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z34,z5,z6]),(1,[z21,z2,z3,z4,z5,z102]),(0,[z132,z8,z3,z4,z5,z66,z6]),(0,[z8,z2,z3,z4,z5,z6,z300]),(0,[z8,z301,z2,z3,z4,z5,z6])],[(0,[z2,z54,z3,z4,z5,z91,z6]),(0,[z8,z2,z3,z4,z302,z5,z6]),(0,[z2,z51,z3,z16,z4,z5,z6]),(0,[z8,z3,z4,z5,z74,z6,z32])]],
   [[(0,[z19,z2,z3,z4,z5,z6,z168]),(0,[z8,z2,z303,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z304,z5,z6])],[(0,[z8,z2,z3,z305,z4,z5,z6]),(0,[z8,z2,z3,z306,z4,z5,z6]),(0,[z2,z3,z4,z36,z5,z307,z6])],[(1,[z8,z308,z3,z4,z5,z6]),(0,[z96,z2,z184,z3,z4,z5,z6])],[],[(0,[z2,z54,z189,z3,z4,z5,z6]),(0,[z2,z3,z16,z4,z5,z74,z6]),(0,[z2,z3,z15,z4,z5,z12,z6]),(0,[z35,z45,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z165,z5,z6])],[(0,[z2,z54,z3,z4,z5,z6,z48]),(0,[z13,z10,z2,z3,z4,z5,z6]),(0,[z113,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z309,z4,z5,z6])],[(0,[z310,z8,z2,z3,z4,z5,z6]),(0,[z46,z8,z3,z4,z5,z74,z6]),(0,[z8,z2,z3,z4,z311,z5,z6]),(1,[z139,z2,z3,z4,z5,z6]),(0,[z217,z8,z2,z3,z4,z5,z6]),(0,[z312,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z313,z3,z4,z5,z6]),(0,[z8,z2,z3,z314,z4,z5,z6])],[(0,[z2,z54,z3,z4,z30,z5,z6]),(0,[z8,z2,z3,z4,z315,z5,z6]),(0,[z132,z2,z3,z4,z5,z12,z6]),(0,[z8,z2,z316,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z14,z6]),(0,[z8,z317,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z318])],[(0,[z8,z54,z150,z3,z4,z5,z6]),(0,[z23,z42,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z319])],[(0,[z8,z2,z3,z320,z4,z5,z6]),(0,[z321,z8,z2,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z5,z6,z48]),(0,[z8,z2,z3,z4,z5,z307,z6])],[(0,[z13,z2,z70,z3,z4,z5,z6]),(0,[z63,z19,z2,z3,z4,z5,z6]),(0,[z243,z45,z2,z3,z4,z5,z6]),(0,[z8,z2,z171,z4,z5,z14,z6])],[(0,[z19,z2,z3,z4,z5,z74,z6]),(0,[z8,z322,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z323,z5,z6]),(0,[z8,z2,z324,z3,z4,z5,z6]),(0,[z8,z2,z49,z3,z80,z5,z6])],[(0,[z19,z45,z2,z3,z4,z5,z6]),(0,[z325,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z176,z4,z5,z12,z6]),(1,[z8,z2,z3,z326,z4,z5]),(0,[z8,z2,z3,z326,z4,z5,z6]),(0,[z35,z8,z327,z3,z4,z5,z6])],[(0,[z8,z2,z328,z3,z4,z5,z6])],[(0,[z42,z2,z3,z4,z5,z6,z168]),(0,[z19,z2,z203,z3,z4,z5,z6]),(0,[z46,z57,z8,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z329,z5,z6]),(1,[z132,z8,z154,z4,z5,z6]),(0,[z286,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z330,z3,z4,z5,z6])],[(0,[z13,z2,z150,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z157,z6]),(0,[z331,z8,z2,z3,z4,z5,z6])],[],[(0,[z45,z125,z2,z3,z4,z5,z6]),(0,[z8,z125,z3,z4,z30,z5,z6]),(0,[z8,z2,z3,z4,z34,z5,z6])],[(0,[z332,z8,z2,z3,z4,z5,z6]),(0,[z19,z2,z62,z3,z4,z5,z6]),(0,[z2,z333,z3,z16,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z334]),(0,[z263,z45,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z168]),(1,[z335,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z336])],[(0,[z13,z13,z2,z3,z4,z5,z6]),(0,[z2,z3,z16,z4,z11,z5,z6]),(0,[z8,z2,z337,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z338,z48])],[(0,[z18,z8,z2,z3,z4,z5,z102]),(0,[z8,z2,z3,z4,z339,z5,z6]),(1,[z8,z2,z4,z5,z6,z284])],[(0,[z2,z3,z80,z4,z5,z12,z6])],[(0,[z13,z2,z171,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z340,z5,z6])],[(1,[z19,z341,z3,z4,z5,z6]),(0,[z8,z2,z342,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z343,z6])],[(0,[z8,z2,z344,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z261,z5,z6])],[(0,[z8,z2,z3,z345,z4,z5,z6]),(0,[z0,z8,z2,z93,z4,z5,z6]),(0,[z8,z2,z3,z4,z346,z5,z6])],[(0,[z125,z2,z3,z16,z4,z5,z6]),(0,[z8,z2,z333,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z347,z5,z6]),(0,[z8,z2,z93,z4,z11,z5,z6])],[],[(1,[z54,z3,z4,z5,z74,z6]),(0,[z23,z2,z3,z4,z5,z102,z6]),(0,[z348,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z176,z4,z50,z6])]],
   [[(1,[z2,z3,z4,z5,z76,z6]),(0,[z19,z96,z2,z3,z4,z5,z6]),(1,[z2,z77,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z349,z6])],[(0,[z2,z350,z3,z16,z4,z5,z6]),(0,[z8,z2,z3,z351,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z74,z6])],[(0,[z2,z54,z3,z4,z5,z6,z109]),(0,[z8,z149,z2,z73,z4,z5,z6]),(0,[z46,z8,z2,z3,z4,z5,z6]),(0,[z8,z3,z4,z11,z352,z5,z6]),(0,[z8,z2,z37,z3,z4,z5,z39])],[(0,[z8,z2,z126,z3,z4,z34,z6])],[(0,[z353,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z203,z3,z4,z5,z6]),(0,[z45,z2,z3,z16,z4,z5,z6])],[(1,[z2,z3,z87,z4,z5,z6]),(0,[z2,z3,z320,z71,z4,z5,z6])],[(0,[z8,z2,z3,z4,z354,z5,z6])],[(1,[z2,z3,z4,z5,z91,z6]),(0,[z2,z355,z54,z3,z4,z5,z6]),(0,[z0,z2,z54,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z356,z6]),(0,[z8,z2,z3,z4,z5,z357,z6])],[(0,[z2,z3,z4,z358,z5,z12,z6])],[(0,[z52,z19,z2,z3,z4,z5,z6]),(0,[z113,z45,z2,z3,z4,z5,z6])],[(0,[z2,z54,z3,z320,z4,z5,z6]),(0,[z8,z2,z359,z3,z4,z5,z6]),(0,[z360,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z73,z3,z176,z4,z6]),(1,[z0,z8,z2,z4,z5,z109]),(1,[z8,z2,z3,z80,z5,z148])],[(0,[z63,z2,z3,z16,z4,z5,z6]),(0,[z2,z3,z16,z176,z4,z5,z6]),(0,[z361,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z362])],[(0,[z45,z2,z3,z80,z4,z5,z6])],[(0,[z45,z2,z3,z4,z363,z5,z6])],[(0,[z8,z2,z3,z4,z364,z5,z6]),(0,[z8,z2,z365,z3,z4,z5,z6]),(0,[z8,z2,z3,z366,z4,z5,z6]),(0,[z8,z2,z206,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z367]),(0,[z8,z2,z3,z80,z4,z5,z148])],[(0,[z2,z62,z3,z4,z5,z12,z6]),(0,[z8,z2,z368,z3,z4,z5,z6]),(0,[z8,z2,z369,z3,z4,z5,z6]),(0,[z8,z370,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z371])]],
   [[],[(0,[z2,z54,z3,z4,z198,z5,z6]),(0,[z8,z2,z372,z3,z4,z5,z6]),(0,[z57,z8,z3,z4,z5,z66,z6]),(0,[z8,z2,z3,z4,z373,z5,z6])],[(0,[z8,z2,z374,z3,z4,z5,z6]),(0,[z8,z2,z3,z375,z4,z5,z6]),(0,[z8,z2,z3,z4,z376,z5,z6])],[(1,[z96,z54,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z377,z6]),(0,[z8,z2,z378,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z379,z5,z6]),(0,[z8,z2,z3,z4,z11,z5,z6]),(0,[z35,z8,z2,z380,z4,z5,z6]),(0,[z8,z2,z381,z3,z4,z5,z6])],[(0,[z13,z2,z3,z4,z382,z5,z6]),(1,[z18,z2,z3,z4,z5,z168]),(0,[z8,z2,z3,z383,z4,z5,z6])],[(0,[z120,z8,z2,z3,z4,z5,z6]),(0,[z8,z96,z2,z3,z4,z5,z6]),(0,[z8,z2,z169,z3,z4,z5,z6])],[(0,[z2,z3,z24,z4,z5,z12,z6]),(0,[z132,z8,z2,z4,z5,z14,z6]),(0,[z8,z2,z384,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z129])],[(0,[z8,z385,z2,z3,z4,z5,z6]),(0,[z111,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z70,z93,z4,z5,z6]),(1,[z8,z206,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z386]),(0,[z8,z2,z3,z387,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z388])],[(1,[z8,z2,z3,z235,z4,z5]),(0,[z8,z2,z3,z4,z5,z389,z6]),(0,[z8,z2,z3,z4,z390,z5,z6]),(0,[z229,z2,z3,z4,z50,z5,z6])],[],[(1,[z2,z54,z3,z4,z5,z6]),(0,[z391,z13,z2,z3,z4,z5,z6]),(0,[z2,z3,z154,z4,z5,z12,z6]),(0,[z57,z2,z3,z4,z5,z12,z6]),(0,[z45,z2,z70,z3,z4,z5,z6]),(0,[z8,z2,z3,z392,z4,z5,z6]),(0,[z8,z2,z3,z4,z393,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z394]),(0,[z254,z8,z3,z4,z5,z6,z109])],[(0,[z132,z8,z54,z3,z4,z5,z6]),(0,[z19,z42,z2,z3,z4,z5,z6]),(1,[z8,z262,z3,z4,z5,z6]),(0,[z8,z395,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z396,z5,z6]),(0,[z397,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z2,z3,z4,z5,z6]),(0,[z398,z8,z2,z3,z4,z5,z6]),(1,[z217,z2,z3,z4,z5,z6]),(0,[z8,z399,z2,z3,z4,z5,z6])],[(1,[z54,z3,z4,z117,z5,z6]),(0,[z400,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z401,z3,z4,z5,z6]),(0,[z8,z2,z49,z51,z3,z4,z5])],[(0,[z13,z2,z3,z4,z5,z158,z6]),(0,[z132,z8,z2,z150,z4,z5,z6]),(0,[z7,z8,z3,z4,z5,z6,z148])]],
   [[(0,[z10,z2,z3,z16,z4,z5,z6]),(0,[z21,z8,z308,z3,z4,z5,z6])],[(0,[z8,z2,z402,z3,z4,z5,z6]),(0,[z45,z2,z150,z3,z4,z5,z6]),(0,[z8,z2,z403,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z404]),(0,[z8,z2,z3,z80,z4,z17,z5]),(0,[z2,z3,z4,z17,z294,z5,z6])],[(0,[z8,z2,z3,z128,z4,z5,z6]),(0,[z8,z2,z100,z3,z4,z5,z6]),(0,[z8,z405,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z158,z6,z109]),(0,[z2,z3,z4,z50,z406,z5,z6])],[(0,[z8,z407,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z294,z5,z6])],[(0,[z82,z2,z54,z3,z4,z5,z6]),(0,[z408,z19,z2,z3,z4,z5,z6]),(0,[z8,z2,z171,z93,z4,z5,z6])],[(1,[z8,z2,z3,z4,z5,z6]),(0,[z46,z45,z2,z3,z4,z5,z6]),(0,[z8,z3,z4,z30,z5,z66,z6]),(0,[z8,z2,z3,z4,z409,z5,z6])],[(0,[z13,z2,z37,z3,z4,z5,z6]),(0,[z132,z8,z2,z189,z4,z5,z6]),(0,[z8,z2,z3,z410,z4,z5,z6])],[(0,[z411,z8,z2,z3,z4,z5,z6]),(0,[z8,z412,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z176,z4,z5,z6]),(0,[z8,z2,z3,z80,z5,z6,z148])],[(0,[z2,z54,z62,z3,z4,z5,z6]),(0,[z413,z8,z2,z3,z4,z5,z6]),(0,[z45,z2,z171,z3,z4,z5,z6])],[(0,[z2,z3,z16,z4,z5,z102,z6])],[(0,[z2,z54,z3,z71,z4,z5,z6]),(0,[z8,z2,z3,z414,z4,z5,z6])],[(0,[z19,z132,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z415]),(0,[z8,z2,z416,z3,z4,z5,z6])],[(0,[z63,z13,z2,z3,z4,z5,z6]),(0,[z133,z19,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z417,z6]),(0,[z226,z8,z2,z3,z4,z5,z6])],[(0,[z46,z8,z2,z3,z30,z5,z6])]],
   [[(1,[z23,z2,z24,z4,z5,z6]),(0,[z149,z2,z3,z16,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z6,z39])],[(0,[z8,z2,z381,z4,z5,z6,z148]),(0,[z8,z2,z3,z4,z5,z6,z418])],[(0,[z19,z2,z3,z4,z5,z102,z6]),(1,[z2,z184,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z419]),(0,[z8,z2,z3,z4,z420,z5,z6])],[(0,[z19,z125,z2,z3,z4,z5,z6]),(0,[z421,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z422]),(0,[z8,z2,z423,z3,z4,z5,z6])],[(0,[z21,z2,z3,z24,z4,z5,z6]),(0,[z8,z424,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z118,z6]),(1,[z8,z3,z4,z5,z6,z318])],[(0,[z13,z44,z2,z3,z4,z5,z6])],[(0,[z120,z8,z44,z3,z4,z5,z6]),(0,[z18,z2,z54,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z12,z66,z6])],[(0,[z8,z2,z350,z3,z4,z5,z6]),(0,[z425,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z126,z3,z4,z5,z6]),(0,[z8,z2,z37,z3,z80,z4,z5]),(0,[z35,z8,z2,z3,z4,z5,z319])],[(0,[z8,z2,z242,z3,z4,z5,z6])],[(0,[z120,z45,z2,z3,z4,z5,z6])],[(0,[z426,z8,z2,z3,z4,z5,z6]),(1,[z8,z328,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z427]),(0,[z179,z2,z171,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z4,z6,z48]),(0,[z8,z2,z51,z3,z4,z5,z39])],[(0,[z125,z2,z3,z4,z5,z12,z6])],[(1,[z8,z2,z3,z428,z4,z5]),(0,[z8,z2,z49,z3,z17,z5,z6]),(0,[z8,z2,z51,z135,z4,z5,z6])],[(0,[z13,z2,z3,z429,z4,z5,z6]),(0,[z2,z3,z16,z4,z430,z5,z6]),(0,[z431,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z432,z6]),(0,[z2,z3,z4,z5,z102,z6,z168]),(0,[z433,z8,z2,z3,z4,z5,z6])],[(1,[z132,z54,z3,z4,z5,z6]),(0,[z2,z54,z3,z4,z5,z6,z32]),(1,[z8,z2,z189,z34,z5,z6]),(0,[z8,z2,z3,z4,z434,z5,z6]),(1,[z8,z2,z70,z93,z5,z6]),(0,[z435,z2,z51,z3,z4,z5,z6])]],
   [[(1,[z45,z262,z3,z4,z5,z6]),(0,[z132,z226,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z436,z5,z6]),(0,[z8,z2,z3,z437,z4,z5,z6])],[(0,[z13,z2,z3,z4,z209,z5,z6]),(0,[z19,z2,z3,z4,z11,z5,z6]),(0,[z8,z2,z171,z3,z4,z11,z6]),(0,[z8,z327,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z187,z4,z5,z6]),(1,[z8,z3,z4,z5,z6,z336]),(0,[z8,z2,z3,z4,z5,z438,z6])],[(0,[z439,z8,z2,z3,z4,z5,z6]),(0,[z42,z8,z2,z24,z4,z5,z6]),(0,[z42,z8,z185,z3,z4,z5,z6]),(0,[z8,z2,z3,z440,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z441]),(0,[z442,z8,z2,z3,z4,z5,z6]),(0,[z8,z96,z2,z3,z30,z5,z6])],[(0,[z23,z8,z2,z24,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z443])],[(0,[z2,z3,z4,z5,z5,z12,z6]),(0,[z110,z8,z2,z3,z4,z5,z6]),(0,[z31,z8,z150,z3,z4,z5,z6]),(0,[z8,z2,z444,z3,z4,z5,z6])],[(0,[z221,z8,z2,z3,z4,z5,z6]),(0,[z2,z150,z3,z16,z4,z5,z6]),(0,[z445,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z446,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z447]),(0,[z256,z2,z3,z4,z11,z5,z6]),(0,[z8,z2,z3,z448,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z449,z6]),(0,[z2,z3,z16,z4,z117,z5,z6])],[(0,[z8,z2,z3,z4,z5,z102,z6]),(0,[z8,z2,z3,z428,z4,z5,z6])],[(0,[z2,z3,z16,z4,z17,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z450]),(0,[z46,z8,z3,z4,z117,z5,z6]),(0,[z8,z125,z2,z3,z4,z5,z6])],[(0,[z191,z19,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z33,z6])],[(0,[z8,z44,z96,z3,z4,z5,z6]),(0,[z451,z8,z2,z3,z4,z5,z6])],[(0,[z2,z54,z3,z4,z5,z14,z6]),(0,[z52,z13,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z452]),(0,[z8,z2,z453,z3,z4,z5,z6]),(0,[z212,z8,z3,z4,z34,z5,z6])],[(0,[z8,z2,z4,z5,z14,z158,z6]),(0,[z8,z2,z3,z4,z5,z6,z284])],[],[(0,[z454,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z455,z4,z5,z6]),(0,[z19,z2,z3,z4,z117,z5,z6]),(0,[z8,z2,z3,z4,z456,z5,z6])],[(0,[z57,z8,z54,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z158,z6]),(0,[z8,z125,z2,z3,z4,z66,z6])]],
   [[(0,[z19,z2,z3,z93,z4,z5,z6]),(0,[z19,z2,z3,z4,z17,z5,z6]),(1,[z8,z203,z3,z4,z5,z6]),(0,[z132,z8,z2,z93,z4,z5,z6]),(0,[z46,z457,z2,z3,z4,z5,z6]),(0,[z458,z2,z3,z4,z5,z6,z48])],[(0,[z8,z149,z2,z4,z5,z14,z6])],[(0,[z8,z2,z123,z3,z4,z5,z6]),(0,[z8,z3,z4,z117,z5,z66,z6]),(1,[z8,z82,z3,z4,z5,z74]),(0,[z459,z2,z3,z4,z36,z5,z6]),(0,[z8,z2,z3,z460,z4,z5,z6])],[(0,[z42,z2,z3,z16,z4,z5,z6]),(1,[z8,z327,z3,z4,z5,z6])],[(0,[z23,z2,z3,z16,z4,z5,z6])],[(0,[z13,z2,z3,z4,z5,z12,z6]),(0,[z8,z2,z38,z4,z117,z5,z6]),(0,[z8,z2,z3,z4,z461,z5,z6]),(0,[z0,z8,z2,z3,z4,z5,z6])],[(0,[z19,z120,z2,z3,z4,z5,z6]),(0,[z2,z54,z3,z4,z34,z5,z6]),(1,[z42,z2,z62,z4,z5,z6]),(0,[z19,z341,z2,z3,z4,z5,z6]),(0,[z19,z2,z3,z176,z4,z5,z6]),(0,[z8,z231,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z50,z5,z39])],[(0,[z13,z2,z3,z4,z5,z6,z148]),(1,[z253,z2,z3,z4,z5,z6]),(0,[z8,z2,z462,z3,z4,z5,z6])],[(0,[z2,z54,z3,z4,z5,z6,z334]),(0,[z2,z54,z3,z4,z5,z6,z168]),(0,[z45,z10,z2,z3,z4,z5,z6]),(0,[z46,z424,z2,z3,z4,z5,z6])],[(0,[z21,z2,z54,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z463,z6])],[(0,[z8,z2,z3,z4,z430,z5,z6]),(0,[z8,z149,z2,z150,z4,z5,z6])],[(1,[z2,z262,z3,z4,z5,z6])],[(0,[z8,z2,z464,z3,z4,z5,z6])],[(1,[z57,z8,z3,z4,z66,z6])],[(0,[z35,z19,z2,z3,z4,z5,z6]),(1,[z19,z2,z3,z358,z5,z6]),(0,[z8,z2,z3,z4,z5,z465,z6]),(0,[z8,z2,z3,z4,z5,z6,z466]),(0,[z263,z2,z3,z176,z4,z5,z6])],[(0,[z13,z149,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z417,z12,z6]),(1,[z45,z2,z3,z4,z12,z6]),(1,[z2,z278,z3,z4,z5,z6]),(0,[z8,z2,z467,z3,z4,z5,z6]),(0,[z8,z2,z189,z3,z34,z5,z6]),(0,[z8,z2,z3,z4,z5,z468,z6])]],
   [[(0,[z469,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z12,z91,z6]),(0,[z2,z51,z3,z4,z5,z12,z6]),(0,[z8,z2,z3,z4,z5,z6,z470])],[(1,[z8,z2,z3,z4,z29,z6]),(0,[z8,z2,z471,z3,z4,z5,z6])],[(0,[z178,z2,z3,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z472]),(0,[z132,z8,z125,z3,z4,z5,z6]),(0,[z8,z149,z2,z189,z4,z5,z6])],[(0,[z8,z2,z3,z4,z117,z5,z6])],[(0,[z2,z54,z3,z4,z5,z74,z6]),(0,[z8,z473,z2,z3,z4,z5,z6]),(0,[z21,z8,z2,z3,z4,z5,z6]),(0,[z105,z8,z2,z3,z4,z30,z6])],[(0,[z45,z44,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z93,z4,z5,z6]),(0,[z8,z2,z3,z4,z17,z5,z6])],[(0,[z31,z2,z3,z16,z4,z5,z6]),(0,[z8,z2,z3,z474,z4,z5,z6]),(0,[z475,z8,z2,z3,z4,z5,z6])],[(0,[z2,z54,z3,z4,z5,z102,z6]),(0,[z19,z19,z2,z3,z4,z5,z6]),(1,[z8,z2,z169,z3,z4,z5])],[(0,[z2,z3,z16,z4,z5,z6,z39])],[(1,[z120,z54,z3,z4,z5,z6]),(0,[z2,z378,z3,z4,z5,z12,z6]),(0,[z221,z45,z2,z3,z4,z5,z6]),(0,[z458,z8,z2,z3,z4,z5,z6])],[(0,[z8,z82,z2,z3,z4,z5,z74])],[(0,[z8,z2,z3,z4,z5,z476,z6]),(0,[z8,z341,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z275,z4,z5,z6]),(0,[z45,z8,z2,z3,z4,z209,z6]),(0,[z8,z2,z3,z4,z5,z6,z477])],[(0,[z2,z478,z54,z3,z4,z5,z6]),(0,[z8,z479,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z480,z5,z6]),(0,[z0,z8,z2,z49,z3,z4,z5])],[(0,[z2,z54,z359,z3,z4,z5,z6]),(0,[z13,z2,z3,z4,z36,z5,z6]),(0,[z13,z2,z3,z4,z358,z5,z6]),(0,[z481,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z482,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z483]),(0,[z149,z2,z3,z4,z5,z12,z6]),(0,[z0,z8,z2,z3,z4,z5,z158])],[(0,[z13,z2,z3,z154,z4,z5,z6]),(0,[z263,z19,z2,z3,z4,z5,z6]),(0,[z8,z125,z3,z4,z5,z74,z6])]],
   [[(0,[z8,z484,z2,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z5,z6,z39]),(0,[z106,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z485,z3,z4,z5,z6])],[(0,[z45,z2,z3,z4,z209,z5,z6]),(0,[z229,z8,z2,z3,z4,z5,z6])],[(0,[z454,z45,z2,z3,z4,z5,z6])],[(0,[z8,z2,z486,z3,z4,z5,z6]),(1,[z8,z2,z171,z4,z14,z6]),(1,[z8,z2,z3,z4,z5,z487])],[(1,[z54,z150,z3,z4,z5,z6]),(0,[z8,z2,z3,z272,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z488,z6])],[(0,[z8,z2,z489,z3,z4,z5,z6]),(1,[z2,z3,z320,z4,z5,z6]),(1,[z286,z2,z3,z4,z5,z6]),(0,[z212,z8,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z307,z6]),(0,[z2,z51,z88,z3,z4,z5,z6])],[(0,[z2,z54,z3,z4,z11,z5,z6]),(0,[z23,z13,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z34,z5,z12,z6]),(0,[z8,z2,z3,z4,z5,z6,z490])],[(0,[z491,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z428,z4,z34,z5])],[(0,[z492,z8,z2,z3,z4,z5,z6]),(0,[z21,z8,z328,z3,z4,z5,z6]),(0,[z8,z2,z3,z493,z4,z5,z6])],[(0,[z0,z45,z2,z3,z4,z5,z6]),(0,[z494,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z380,z4,z5,z6])],[(0,[z19,z2,z3,z4,z5,z6,z495]),(0,[z8,z2,z3,z496,z4,z5,z6])],[(0,[z8,z2,z3,z497,z4,z5,z6]),(0,[z8,z2,z498,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z90,z6]),(0,[z8,z2,z3,z4,z5,z499,z6]),(0,[z8,z2,z500,z3,z4,z5,z6])],[],[(0,[z8,z2,z3,z501,z4,z5,z6]),(0,[z35,z2,z3,z16,z4,z5,z6]),(1,[z8,z2,z3,z437,z4,z5])],[(0,[z8,z2,z3,z4,z502,z5,z6]),(0,[z2,z3,z16,z16,z4,z5,z6]),(0,[z31,z8,z2,z3,z4,z5,z74])]],
   [[(0,[z2,z2,z54,z3,z4,z5,z6]),(0,[z8,z2,z73,z70,z4,z5,z6])],[(0,[z8,z150,z3,z71,z4,z5,z6])],[(0,[z2,z3,z4,z5,z12,z6,z163]),(0,[z8,z2,z3,z503,z4,z5,z6]),(0,[z8,z2,z504,z3,z4,z5,z6]),(0,[z0,z8,z2,z3,z4,z5,z109]),(1,[z47,z8,z3,z4,z5,z6])],[(0,[z2,z54,z3,z4,z117,z5,z6]),(0,[z2,z150,z3,z4,z5,z12,z6]),(0,[z2,z3,z4,z5,z12,z6,z109]),(0,[z210,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z29,z5,z6]),(0,[z8,z3,z4,z5,z6,z318,z109])],[(0,[z18,z8,z2,z3,z4,z5,z6])],[(0,[z45,z2,z3,z4,z5,z12,z6]),(0,[z8,z2,z3,z4,z505,z5,z6]),(1,[z2,z342,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z39])],[],[(0,[z13,z2,z3,z15,z4,z5,z6]),(0,[z19,z2,z3,z16,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z6,z148]),(0,[z8,z2,z3,z4,z5,z6,z506]),(0,[z8,z2,z3,z4,z507,z5,z6])],[(0,[z31,z13,z2,z3,z4,z5,z6]),(0,[z21,z45,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z406,z5,z6])],[(0,[z13,z8,z54,z3,z4,z5,z6]),(0,[z8,z2,z508,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z509,z5,z6]),(0,[z8,z2,z3,z15,z4,z6,z39])],[(0,[z13,z2,z3,z4,z5,z66,z6]),(0,[z8,z2,z3,z510,z4,z5,z6])],[(0,[z2,z54,z3,z4,z5,z476,z6]),(0,[z2,z54,z3,z176,z4,z5,z6]),(0,[z8,z149,z2,z93,z4,z5,z6]),(1,[z8,z3,z4,z434,z5,z6])],[(0,[z63,z2,z3,z4,z5,z12,z6])],[(1,[z45,z2,z3,z4,z5,z6]),(0,[z8,z2,z189,z3,z93,z5,z6])],[(0,[z57,z2,z54,z3,z4,z5,z6]),(0,[z8,z2,z3,z511,z4,z5,z6]),(0,[z2,z402,z3,z4,z5,z12,z6]),(0,[z8,z125,z3,z4,z117,z5,z6]),(0,[z8,z2,z189,z70,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z338]),(0,[z8,z2,z3,z17,z5,z6,z148])],[(1,[z2,z203,z3,z4,z5,z6]),(0,[z19,z2,z3,z80,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z495]),(0,[z8,z2,z3,z4,z512,z5,z6]),(0,[z45,z149,z2,z3,z4,z5,z6]),(0,[z82,z2,z342,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z513,z5,z6])],[(0,[z8,z514,z2,z3,z4,z5,z6])],[(0,[z207,z13,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z515,z5,z6]),(0,[z8,z2,z3,z4,z516,z5,z6]),(0,[z8,z2,z517,z3,z4,z5,z6])],[(0,[z8,z518,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z437,z4,z5,z48])],[(0,[z2,z3,z127,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z519,z6])],[(0,[z57,z8,z125,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z258,z5,z6]),(0,[z520,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z320,z16,z4,z5,z6]),(0,[z8,z2,z73,z3,z4,z14,z6]),(1,[z459,z2,z3,z4,z5,z6]),(1,[z8,z2,z51,z3,z15,z4])],[(0,[z132,z8,z3,z71,z4,z5,z6]),(0,[z8,z2,z3,z4,z521,z5,z6]),(1,[z458,z2,z3,z4,z5,z6])],[(0,[z19,z10,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z522,z4,z5,z6]),(1,[z8,z125,z3,z4,z117,z6])],[(0,[z8,z2,z3,z4,z523,z5,z6]),(0,[z254,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z49,z3,z4,z5,z148])],[(0,[z45,z2,z37,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z524])],[(0,[z42,z8,z525,z3,z4,z5,z6]),(0,[z8,z2,z3,z16,z4,z5,z6]),(0,[z526,z8,z2,z3,z4,z5,z6]),(0,[z8,z125,z2,z3,z176,z4,z6]),(0,[z8,z2,z3,z80,z4,z50,z5])],[(0,[z45,z2,z3,z4,z358,z5,z6]),(0,[z45,z2,z3,z4,z36,z5,z6]),(0,[z527,z8,z2,z3,z4,z5,z6]),(0,[z528,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z319]),(0,[z8,z2,z3,z529,z4,z5,z6])],[(0,[z132,z2,z54,z3,z4,z5,z6]),(0,[z19,z2,z70,z3,z4,z5,z6]),(0,[z46,z8,z150,z3,z4,z5,z6]),(0,[z174,z82,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z530,z5,z6])],[(0,[z45,z2,z3,z154,z4,z5,z6])]],
   [[(0,[z35,z13,z2,z3,z4,z5,z6]),(0,[z2,z62,z3,z24,z4,z5,z6]),(0,[z46,z19,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z531,z4,z5,z6])],[(0,[z10,z2,z3,z4,z5,z12,z6]),(0,[z8,z2,z3,z4,z5,z532,z6]),(0,[z8,z2,z3,z4,z5,z533,z6])],[(0,[z13,z2,z51,z3,z4,z5,z6]),(1,[z19,z2,z3,z16,z5,z6]),(1,[z385,z2,z3,z4,z5,z6]),(1,[z124,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z534,z5,z6]),(0,[z8,z2,z4,z34,z5,z14,z6])],[(0,[z113,z2,z3,z16,z4,z5,z6]),(0,[z535,z8,z2,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z66,z74,z6]),(0,[z8,z2,z3,z235,z4,z5,z6])],[(0,[z19,z2,z150,z3,z4,z5,z6]),(0,[z132,z8,z149,z3,z4,z5,z6]),(0,[z46,z31,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z80,z4,z5,z6])],[(0,[z8,z2,z3,z4,z536,z5,z6]),(0,[z8,z2,z3,z4,z363,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z537]),(0,[z8,z2,z3,z538,z4,z5,z6])],[(0,[z8,z2,z3,z539,z4,z5,z6]),(0,[z540,z8,z2,z3,z4,z5,z6]),(0,[z8,z82,z2,z3,z4,z5,z39]),(0,[z8,z1,z2,z3,z4,z5,z6]),(0,[z60,z8,z2,z3,z4,z5,z6])],[],[(0,[z541,z8,z2,z3,z4,z5,z6]),(0,[z8,z44,z3,z4,z30,z5,z6]),(0,[z18,z45,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z542])],[(0,[z19,z13,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z543,z5,z6]),(0,[z2,z3,z16,z4,z209,z5,z6]),(0,[z2,z3,z4,z5,z12,z6,z48]),(0,[z132,z8,z2,z3,z4,z5,z6])],[(0,[z13,z2,z49,z3,z4,z5,z6]),(0,[z8,z2,z544,z3,z4,z5,z6])],[(0,[z8,z2,z545,z3,z4,z5,z6]),(0,[z546,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z547,z5,z6])],[(0,[z19,z2,z171,z3,z4,z5,z6]),(0,[z8,z2,z548,z3,z4,z5,z6])],[(0,[z13,z2,z3,z4,z5,z76,z6]),(0,[z8,z2,z3,z4,z549,z5,z6]),(0,[z8,z2,z550,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z352,z5,z6]),(0,[z8,z2,z49,z3,z4,z17,z5])],[(1,[z2,z3,z128,z4,z5,z6]),(0,[z551,z8,z2,z3,z4,z5,z6])],[(0,[z18,z2,z62,z3,z4,z5,z6]),(0,[z8,z2,z552,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z553,z6]),(0,[z8,z2,z38,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z554,z5,z6])],[(0,[z136,z8,z2,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z4,z5,z533])],[(0,[z13,z2,z3,z87,z4,z5,z6]),(0,[z8,z2,z51,z3,z80,z4,z5])],[(0,[z8,z2,z478,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z5,z6]),(1,[z412,z2,z3,z4,z5,z6]),(0,[z8,z2,z70,z3,z4,z5,z6]),(0,[z8,z2,z380,z3,z4,z5,z6]),(0,[z435,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z555,z5,z6])],[],[(1,[z46,z8,z3,z30,z5,z6]),(0,[z35,z514,z2,z3,z4,z5,z6])],[(0,[z45,z2,z3,z15,z4,z5,z6]),(1,[z457,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z556,z4,z5,z6])],[(0,[z2,z3,z4,z50,z5,z12,z6]),(0,[z8,z2,z557,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z558,z6]),(1,[z75,z2,z3,z4,z5,z6]),(0,[z8,z2,z559,z3,z4,z5,z6])],[(1,[z2,z3,z4,z5,z417,z6]),(0,[z8,z2,z150,z3,z4,z5,z6]),(0,[z8,z3,z71,z4,z30,z5,z6]),(0,[z8,z2,z3,z4,z11,z5,z388]),(0,[z8,z2,z3,z15,z4,z5,z148])],[(0,[z560,z8,z2,z3,z4,z5,z6]),(0,[z561,z8,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z66,z6]),(0,[z8,z150,z3,z4,z5,z74,z6]),(0,[z8,z2,z3,z4,z5,z6,z562])],[(0,[z563,z8,z2,z3,z4,z5,z6]),(1,[z263,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z564,z5,z6]),(0,[z31,z8,z2,z3,z4,z5,z39])],[(1,[z13,z54,z3,z4,z5,z6]),(0,[z19,z8,z341,z3,z4,z5,z6])],[(0,[z8,z2,z3,z565,z4,z5,z6]),(0,[z2,z3,z16,z4,z5,z12,z6]),(0,[z2,z3,z4,z5,z12,z285,z6])],[(0,[z566,z2,z54,z3,z4,z5,z6]),(0,[z13,z2,z3,z4,z50,z5,z6]),(0,[z8,z2,z3,z3,z4,z5,z6]),(0,[z8,z2,z567,z3,z4,z5,z6]),(0,[z225,z8,z2,z3,z4,z5,z6])],[(0,[z2,z3,z16,z4,z5,z6,z148]),(1,[z424,z2,z3,z4,z5,z6]),(0,[z0,z8,z2,z3,z15,z4,z5])]],
   [[(0,[z46,z2,z3,z16,z4,z5,z6]),(0,[z2,z3,z4,z5,z12,z6,z32]),(2,[z262,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z50,z6,z39])],[(0,[z8,z2,z224,z4,z30,z5,z6]),(0,[z8,z2,z171,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z568,z6]),(0,[z8,z2,z249,z3,z4,z5,z6])],[(0,[z569,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z570]),(0,[z8,z3,z4,z5,z6,z336,z48])],[],[(0,[z44,z2,z3,z16,z4,z5,z6]),(0,[z8,z94,z2,z3,z4,z5,z6]),(0,[z8,z571,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z572,z6])],[(0,[z113,z13,z2,z3,z4,z5,z6]),(0,[z573,z8,z2,z3,z4,z5,z6]),(0,[z2,z189,z3,z16,z4,z5,z6])],[(1,[z221,z2,z3,z4,z5,z6]),(0,[z411,z19,z2,z3,z4,z5,z6]),(0,[z45,z2,z574,z3,z4,z5,z6]),(0,[z8,z2,z3,z575,z4,z5,z6]),(0,[z8,z2,z3,z4,z576,z5,z6]),(0,[z8,z577,z2,z3,z4,z5,z6])],[(0,[z19,z2,z3,z4,z5,z6,z148]),(0,[z2,z3,z4,z117,z5,z519,z6])],[(0,[z13,z2,z54,z3,z4,z5,z6]),(0,[z2,z54,z3,z93,z4,z5,z6]),(0,[z2,z54,z3,z4,z17,z5,z6]),(0,[z8,z2,z578,z3,z4,z5,z6]),(1,[z7,z8,z3,z4,z5,z6])],[(0,[z361,z2,z3,z16,z4,z5,z6]),(0,[z18,z21,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z148,z39])],[(0,[z2,z3,z16,z4,z5,z158,z6]),(0,[z2,z3,z16,z4,z579,z5,z6]),(0,[z57,z8,z3,z71,z4,z5,z6]),(0,[z8,z2,z3,z4,z580,z5,z6])],[(0,[z13,z82,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z581,z5,z6]),(0,[z335,z8,z2,z3,z4,z5,z6])],[(0,[z8,z582,z2,z3,z4,z5,z6]),(0,[z583,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z12,z14,z6]),(0,[z2,z3,z4,z584,z5,z12,z6]),(0,[z8,z2,z3,z4,z5,z585,z6]),(0,[z8,z518,z3,z4,z11,z5,z6]),(1,[z8,z2,z3,z4,z5,z388]),(0,[z8,z2,z3,z4,z586,z5,z6])],[(0,[z132,z45,z2,z3,z4,z5,z6]),(0,[z21,z2,z3,z4,z5,z102,z6]),(1,[z111,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z15,z4,z17,z5]),(1,[z8,z2,z3,z4,z50,z39])],[],[(0,[z8,z2,z3,z4,z5,z587,z6]),(0,[z335,z2,z3,z4,z5,z6,z109])]],
   [[(0,[z2,z73,z3,z16,z4,z5,z6]),(0,[z132,z8,z3,z4,z5,z74,z6])],[(0,[z8,z2,z588,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z589,z5,z6]),(0,[z8,z2,z93,z4,z5,z158,z6]),(0,[z8,z2,z3,z4,z590,z5,z6]),(1,[z8,z2,z3,z4,z261,z6])],[(0,[z19,z2,z3,z4,z5,z158,z6]),(0,[z45,z2,z51,z3,z4,z5,z6]),(0,[z8,z591,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z592]),(0,[z593,z8,z2,z3,z4,z5,z6])],[(0,[z120,z2,z3,z16,z4,z5,z6]),(0,[z2,z54,z70,z3,z4,z5,z6]),(1,[z8,z185,z3,z4,z5,z6]),(1,[z8,z96,z3,z71,z5,z6])],[(0,[z42,z2,z3,z4,z5,z12,z6])],[(0,[z23,z2,z3,z4,z5,z12,z6]),(0,[z2,z3,z16,z4,z358,z5,z6]),(0,[z8,z2,z3,z4,z5,z594,z6]),(0,[z2,z3,z16,z4,z36,z5,z6]),(0,[z8,z2,z3,z4,z5,z595,z6])],[(0,[z596,z8,z2,z3,z4,z5,z6]),(0,[z125,z2,z77,z3,z4,z5,z6]),(1,[z8,z2,z37,z4,z5,z158]),(0,[z8,z2,z597,z3,z4,z5,z6])],[(0,[z13,z2,z3,z4,z5,z6,z109]),(0,[z96,z2,z3,z16,z4,z5,z6]),(0,[z2,z3,z98,z176,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z598]),(0,[z8,z2,z3,z599,z4,z5,z6])],[(0,[z2,z3,z4,z5,z12,z6,z168]),(0,[z8,z2,z3,z4,z600,z5,z6]),(0,[z8,z2,z3,z4,z5,z601,z6]),(1,[z8,z2,z249,z4,z5,z6])],[(0,[z19,z2,z37,z3,z4,z5,z6]),(0,[z45,z2,z49,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z584,z5,z6]),(0,[z8,z82,z2,z3,z80,z4,z5])],[(0,[z8,z2,z219,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z382,z5,z6]),(0,[z57,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z602,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z148])],[(0,[z19,z2,z3,z4,z36,z5,z6]),(0,[z19,z2,z3,z4,z358,z5,z6]),(0,[z31,z8,z3,z4,z5,z66,z6]),(0,[z124,z8,z2,z3,z4,z5,z6])],[(0,[z18,z2,z3,z4,z5,z6,z168]),(0,[z8,z2,z3,z603,z4,z5,z6]),(0,[z8,z2,z604,z3,z4,z5,z6])],[(0,[z19,z2,z3,z154,z4,z5,z6])]],
   [[(0,[z8,z2,z73,z171,z4,z5,z6])],[(0,[z149,z2,z54,z3,z4,z5,z6]),(0,[z2,z54,z171,z3,z4,z5,z6]),(0,[z8,z44,z3,z4,z5,z74,z6]),(0,[z8,z2,z525,z3,z4,z5,z6]),(0,[z2,z3,z4,z30,z5,z12,z6]),(0,[z2,z3,z4,z5,z6,z129,z109]),(0,[z8,z2,z49,z37,z3,z4,z5]),(0,[z8,z2,z3,z605,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z137,z148])],[(0,[z46,z13,z2,z3,z4,z5,z6]),(1,[z2,z462,z3,z4,z5,z6]),(0,[z8,z2,z3,z606,z4,z5,z6])],[(0,[z19,z23,z2,z3,z4,z5,z6]),(0,[z57,z8,z2,z3,z4,z66,z6]),(0,[z8,z2,z3,z4,z5,z6,z151])],[(0,[z8,z149,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z607,z4,z5,z6])],[(0,[z2,z3,z4,z5,z12,z74,z6]),(0,[z8,z2,z3,z4,z5,z6,z250]),(0,[z8,z2,z3,z4,z5,z6,z608]),(0,[z8,z2,z3,z176,z4,z6,z48])],[(0,[z13,z2,z3,z24,z4,z5,z6]),(0,[z569,z45,z2,z3,z4,z5,z6])],[(0,[z2,z37,z3,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z579,z5,z6]),(0,[z31,z2,z3,z4,z5,z12,z6]),(0,[z21,z8,z2,z3,z4,z5,z168]),(0,[z8,z2,z3,z4,z5,z158,z6])],[(0,[z2,z54,z3,z4,z5,z6,z39]),(0,[z19,z44,z2,z3,z4,z5,z6]),(0,[z609,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z610,z3,z4,z5,z6]),(0,[z174,z8,z2,z3,z4,z5,z6])],[(0,[z8,z611,z2,z3,z4,z5,z6]),(0,[z8,z2,z100,z4,z30,z5,z6]),(0,[z8,z612,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z613,z4,z5,z6]),(0,[z8,z2,z73,z4,z34,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z614]),(0,[z0,z8,z2,z37,z4,z5,z6]),(0,[z8,z138,z51,z3,z4,z5,z6])],[(0,[z23,z8,z2,z62,z4,z5,z6]),(0,[z8,z2,z3,z4,z84,z5,z6]),(1,[z8,z2,z49,z3,z17,z5])],[(0,[z13,z2,z73,z3,z4,z5,z6]),(0,[z2,z3,z24,z4,z5,z6,z168]),(0,[z130,z8,z2,z3,z4,z5,z6]),(1,[z19,z203,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z50,z5,z6]),(0,[z8,z2,z189,z171,z4,z5,z6])],[(0,[z8,z2,z37,z3,z4,z5,z6]),(0,[z8,z2,z88,z3,z4,z5,z6])]],
   [[(0,[z31,z8,z2,z3,z80,z4,z5])],[(0,[z125,z2,z54,z3,z4,z5,z6]),(0,[z19,z18,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z358,z5,z6]),(0,[z2,z3,z16,z4,z5,z66,z6]),(0,[z8,z3,z71,z4,z5,z74,z6]),(0,[z8,z3,z4,z434,z34,z5,z6]),(0,[z8,z615,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z36,z5,z6])],[(0,[z8,z2,z3,z98,z4,z5,z6])],[(2,[z203,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z209,z5,z6]),(0,[z8,z2,z3,z154,z4,z5,z6]),(0,[z196,z8,z2,z3,z4,z5,z6])],[(0,[z120,z13,z2,z3,z4,z5,z6]),(0,[z35,z8,z125,z2,z3,z4,z6])],[(0,[z8,z2,z3,z4,z5,z6,z616]),(0,[z8,z2,z3,z4,z617,z5,z6]),(1,[z435,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z618,z5,z6])],[(0,[z45,z2,z54,z3,z4,z5,z6]),(0,[z8,z54,z3,z4,z30,z5,z6]),(0,[z391,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z619,z6]),(0,[z45,z8,z262,z3,z4,z5,z6]),(1,[z8,z231,z3,z4,z5,z6]),(0,[z8,z2,z189,z4,z34,z5,z6]),(1,[z8,z3,z4,z352,z5,z6])],[],[(0,[z45,z82,z2,z3,z4,z5,z6]),(0,[z459,z8,z2,z3,z4,z5,z6])],[(0,[z13,z2,z189,z3,z4,z5,z6]),(0,[z10,z8,z2,z3,z358,z5,z6])],[(0,[z8,z44,z2,z3,z4,z5,z6]),(0,[z13,z2,z3,z4,z5,z6,z48]),(0,[z8,z2,z3,z4,z5,z6,z620]),(0,[z8,z2,z3,z621,z4,z5,z6]),(0,[z31,z8,z82,z3,z4,z5,z6])],[(0,[z400,z13,z2,z3,z4,z5,z6]),(0,[z2,z3,z71,z4,z5,z12,z6]),(0,[z8,z2,z51,z3,z4,z50,z6])],[(0,[z63,z2,z54,z3,z4,z5,z6]),(0,[z2,z54,z3,z16,z4,z5,z6]),(0,[z35,z2,z3,z4,z5,z12,z6]),(0,[z8,z2,z3,z4,z5,z622,z6])]],
   [[(0,[z13,z2,z3,z4,z30,z5,z6]),(0,[z57,z45,z2,z3,z4,z5,z6])],[(0,[z8,z125,z2,z3,z4,z117,z6]),(0,[z2,z3,z4,z5,z6,z228,z148])],[(0,[z8,z2,z623,z3,z4,z5,z6]),(0,[z167,z8,z2,z3,z4,z5,z6]),(0,[z624,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z625,z5,z6])],[(0,[z626,z8,z2,z3,z4,z5,z6]),(0,[z627,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z628,z3,z4,z5,z6]),(0,[z8,z2,z629,z3,z4,z5,z6])],[(0,[z2,z171,z498,z3,z4,z5,z6])],[(0,[z8,z2,z3,z429,z4,z5,z6]),(0,[z630,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z602,z4,z5])],[(0,[z13,z2,z3,z4,z5,z6,z259]),(0,[z8,z2,z3,z4,z141,z5,z6]),(1,[z2,z498,z3,z4,z5,z6])],[(0,[z2,z54,z3,z4,z5,z158,z6]),(0,[z2,z54,z3,z80,z4,z5,z6]),(1,[z19,z2,z3,z4,z5,z6]),(0,[z2,z3,z16,z4,z5,z6,z200]),(0,[z18,z8,z2,z3,z4,z5,z168]),(1,[z8,z2,z73,z4,z11,z6])],[(0,[z19,z2,z3,z4,z5,z12,z6]),(0,[z2,z3,z98,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z5,z6]),(0,[z8,z2,z37,z3,z4,z5,z158])],[(0,[z8,z2,z3,z4,z55,z5,z6]),(0,[z310,z13,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z209,z5,z6])],[(0,[z113,z8,z2,z3,z4,z209,z6])],[(0,[z19,z57,z2,z3,z4,z5,z6]),(0,[z8,z2,z631,z3,z4,z5,z6]),(0,[z8,z2,z73,z4,z11,z5,z6])],[(0,[z566,z8,z2,z3,z4,z5,z6]),(0,[z632,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z602,z4,z34,z5]),(0,[z0,z293,z2,z3,z4,z5,z6])],[(0,[z132,z8,z44,z3,z4,z5,z6]),(0,[z2,z3,z4,z117,z5,z12,z6]),(0,[z633,z8,z2,z3,z4,z5,z6]),(0,[z139,z8,z2,z3,z4,z5,z6])],[(0,[z634,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z66,z91,z6])],[(0,[z8,z2,z3,z4,z635,z5,z6]),(0,[z8,z2,z636,z3,z4,z5,z6]),(1,[z256,z2,z3,z4,z5,z6])]],
   [[],[(0,[z8,z2,z3,z4,z5,z6,z637]),(0,[z8,z2,z638,z3,z4,z5,z6])],[(0,[z19,z149,z2,z3,z4,z5,z6]),(0,[z19,z113,z2,z3,z4,z5,z6]),(0,[z8,z2,z639,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z640,z5,z6])],[(0,[z8,z2,z3,z641,z4,z5,z6]),(1,[z2,z3,z4,z406,z5,z6])],[(0,[z642,z8,z2,z3,z4,z5,z6]),(0,[z10,z2,z54,z3,z4,z5,z6]),(0,[z13,z2,z3,z4,z5,z290,z6]),(0,[z13,z2,z3,z4,z5,z6,z32]),(0,[z2,z3,z4,z36,z5,z12,z6]),(0,[z8,z2,z3,z4,z5,z6,z643]),(0,[z179,z8,z2,z3,z4,z5,z6])],[(0,[z644,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z645,z6]),(0,[z8,z2,z3,z646,z4,z5,z6]),(0,[z8,z647,z2,z3,z4,z5,z6]),(0,[z8,z2,z171,z3,z176,z4,z6])],[(0,[z13,z8,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z24,z4,z5,z6]),(1,[z10,z2,z3,z16,z5,z6])],[(1,[z8,z2,z3,z4,z5,z533]),(0,[z648,z8,z2,z3,z4,z5,z6])],[(0,[z45,z8,z2,z3,z4,z12,z6]),(0,[z8,z2,z649,z3,z4,z5,z6]),(0,[z8,z2,z37,z4,z5,z158,z6])],[(0,[z8,z2,z189,z4,z11,z5,z6]),(0,[z8,z650,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z338])],[(0,[z8,z2,z3,z4,z5,z651,z6]),(0,[z8,z2,z652,z3,z4,z5,z6])],[(0,[z31,z8,z54,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z653,z6]),(0,[z654,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z574,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z487,z6])],[(0,[z2,z54,z150,z3,z4,z5,z6]),(0,[z19,z2,z655,z3,z4,z5,z6]),(0,[z298,z2,z3,z4,z5,z12,z6]),(0,[z656,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z657,z3,z4,z5,z6]),(1,[z8,z518,z3,z4,z5,z6]),(0,[z8,z2,z37,z3,z4,z5,z109]),(1,[z514,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z12,z6]),(1,[z45,z231,z3,z4,z5,z6])],[(1,[z57,z54,z3,z4,z5,z6]),(0,[z45,z2,z73,z3,z4,z5,z6]),(0,[z31,z8,z125,z3,z4,z5,z6])],[(0,[z46,z8,z2,z3,z71,z5,z6]),(1,[z2,z3,z4,z5,z519,z6])]],
   [[(0,[z658,z8,z2,z3,z4,z5,z6]),(0,[z19,z8,z2,z3,z358,z5,z6]),(1,[z293,z2,z3,z4,z5,z6])],[],[(0,[z132,z8,z2,z154,z4,z5,z6]),(0,[z8,z2,z3,z4,z659,z5,z6])],[(1,[z8,z2,z224,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z200]),(0,[z113,z2,z3,z4,z5,z12,z6]),(0,[z8,z2,z3,z4,z5,z6,z660]),(0,[z8,z2,z3,z4,z5,z6,z661])],[(0,[z221,z13,z2,z3,z4,z5,z6]),(0,[z2,z3,z93,z16,z4,z5,z6]),(0,[z2,z171,z3,z16,z4,z5,z6]),(0,[z149,z2,z278,z3,z4,z5,z6])],[(0,[z2,z3,z16,z4,z50,z5,z6])],[(1,[z2,z3,z16,z4,z5,z6]),(0,[z8,z125,z150,z3,z4,z5,z6]),(0,[z8,z2,z3,z662,z4,z5,z6]),(0,[z663,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z664,z6]),(0,[z8,z2,z3,z36,z5,z6,z48]),(0,[z8,z2,z3,z4,z665,z5,z6])],[(0,[z2,z54,z3,z4,z209,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z666])],[],[(0,[z8,z2,z667,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z12,z102,z6]),(0,[z8,z2,z3,z4,z5,z487,z48])],[(0,[z8,z2,z3,z4,z5,z668,z6]),(0,[z45,z2,z189,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z669,z6]),(0,[z8,z2,z4,z5,z6,z41,z48])],[(0,[z13,z2,z3,z4,z5,z6,z168]),(1,[z8,z525,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z6,z48]),(0,[z8,z2,z51,z3,z15,z4,z6])],[(0,[z2,z70,z462,z3,z4,z5,z6])],[(0,[z42,z8,z2,z62,z4,z5,z6]),(0,[z8,z2,z670,z3,z4,z5,z6]),(0,[z8,z2,z49,z3,z4,z5,z6])]],
   [[(0,[z45,z2,z3,z4,z30,z5,z6]),(0,[z57,z8,z2,z3,z176,z4,z6])],[(0,[z8,z2,z655,z3,z4,z5,z6]),(0,[z82,z2,z3,z16,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z671,z6]),(0,[z8,z96,z2,z3,z71,z5,z6]),(1,[z31,z8,z3,z4,z5,z32]),(0,[z8,z2,z3,z4,z5,z6,z672]),(0,[z8,z2,z3,z4,z5,z6,z228])],[(0,[z583,z45,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z673,z6]),(0,[z8,z2,z3,z674,z4,z5,z6])],[(0,[z2,z3,z16,z4,z291,z5,z6])],[(0,[z0,z13,z2,z3,z4,z5,z6]),(0,[z112,z2,z3,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z675,z6]),(0,[z8,z2,z3,z326,z4,z30,z5])],[(0,[z8,z2,z676,z3,z4,z5,z6]),(0,[z132,z412,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z677,z4,z5,z6]),(0,[z8,z2,z73,z3,z4,z11,z6]),(0,[z0,z8,z2,z4,z5,z6,z109]),(0,[z8,z2,z3,z678,z4,z5,z6])],[(0,[z115,z2,z54,z3,z4,z5,z6]),(0,[z13,z8,z44,z3,z4,z5,z6])],[(0,[z45,z2,z262,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z679]),(1,[z105,z8,z2,z3,z4,z6])],[(0,[z13,z2,z3,z4,z5,z74,z6]),(0,[z2,z62,z3,z4,z5,z102,z6]),(0,[z680,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z119,z3,z4,z5,z6])],[(0,[z13,z45,z2,z3,z4,z5,z6]),(0,[z19,z2,z3,z15,z4,z5,z6])],[(0,[z8,z2,z3,z162,z4,z5,z6]),(0,[z19,z2,z3,z4,z5,z287,z6]),(0,[z2,z3,z16,z4,z4,z5,z6]),(1,[z8,z2,z135,z4,z5,z6])],[(0,[z681,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z682])],[(0,[z2,z54,z3,z4,z5,z12,z6]),(0,[z19,z2,z3,z4,z5,z66,z6]),(0,[z683,z8,z2,z3,z4,z5,z6]),(0,[z457,z8,z2,z3,z4,z5,z6])],[],[(0,[z2,z54,z3,z4,z5,z6,z148])]],
   [[(0,[z57,z8,z44,z3,z4,z5,z6]),(0,[z10,z8,z2,z3,z16,z5,z6])],[(0,[z13,z2,z62,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z684,z5,z6]),(0,[z46,z2,z3,z4,z5,z12,z6]),(0,[z685,z8,z2,z3,z4,z5,z6])],[(1,[z8,z2,z3,z4,z147,z6])],[(0,[z8,z2,z355,z3,z4,z5,z6]),(0,[z13,z2,z3,z71,z4,z5,z6]),(0,[z8,z44,z3,z4,z117,z5,z6]),(0,[z19,z2,z3,z4,z4,z5,z6]),(0,[z686,z8,z2,z3,z4,z5,z6]),(0,[z35,z8,z2,z187,z4,z5,z6])],[(0,[z408,z8,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z6,z32]),(0,[z8,z2,z3,z4,z5,z687,z6])],[(0,[z44,z2,z3,z4,z5,z12,z6]),(0,[z2,z49,z3,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z688]),(0,[z8,z2,z3,z689,z4,z5,z6]),(0,[z106,z2,z70,z3,z4,z5,z6])],[(0,[z8,z2,z156,z3,z4,z5,z6]),(0,[z45,z8,z2,z3,z4,z5,z6]),(0,[z2,z189,z3,z4,z5,z12,z6]),(0,[z690,z8,z2,z3,z4,z5,z6])],[(0,[z42,z2,z54,z3,z4,z5,z6]),(1,[z8,z2,z381,z4,z5,z6]),(0,[z8,z2,z3,z15,z4,z50,z5])],[(0,[z23,z2,z54,z3,z4,z5,z6]),(0,[z8,z2,z691,z3,z4,z5,z6])],[(1,[z13,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z692,z5,z6]),(0,[z8,z2,z3,z4,z5,z693,z6])],[(0,[z45,z2,z3,z4,z5,z6,z109]),(0,[z8,z96,z3,z4,z5,z66,z6]),(0,[z8,z2,z3,z4,z694,z5,z6])],[],[(0,[z196,z2,z3,z4,z34,z5,z6])],[(0,[z63,z8,z2,z3,z4,z5,z6]),(0,[z13,z96,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z252,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z695])],[(0,[z2,z3,z16,z4,z53,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z696]),(0,[z8,z2,z3,z4,z5,z697,z6]),(0,[z8,z2,z70,z3,z34,z5,z6])],[(0,[z8,z2,z3,z230,z4,z5,z6]),(0,[z8,z2,z3,z4,z698,z5,z6]),(0,[z46,z8,z96,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z699,z5,z6]),(0,[z31,z246,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z15,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z287,z6])],[(0,[z8,z2,z3,z4,z291,z5,z6]),(0,[z2,z73,z3,z4,z5,z12,z6])],[(0,[z2,z54,z37,z3,z4,z5,z6]),(0,[z2,z3,z4,z209,z5,z12,z6]),(0,[z8,z2,z3,z4,z5,z66,z6]),(0,[z8,z2,z700,z3,z4,z5,z6]),(0,[z35,z8,z2,z73,z3,z4,z6])],[(0,[z23,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z701,z3,z4,z5,z6]),(0,[z46,z132,z8,z3,z4,z5,z6])],[(0,[z120,z2,z3,z4,z5,z12,z6]),(0,[z8,z3,z71,z4,z117,z5,z6]),(0,[z702,z8,z2,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z4,z50,z6])],[(0,[z2,z54,z3,z4,z36,z5,z6]),(0,[z2,z54,z3,z4,z358,z5,z6]),(0,[z13,z2,z2,z3,z4,z5,z6]),(1,[z52,z2,z3,z4,z5,z6]),(0,[z19,z2,z51,z3,z4,z5,z6]),(0,[z52,z2,z3,z71,z4,z5,z6])],[(0,[z8,z2,z3,z4,z684,z5,z6]),(0,[z0,z2,z3,z16,z4,z5,z6]),(0,[z8,z308,z2,z3,z4,z5,z6])],[(0,[z2,z54,z3,z154,z4,z5,z6])],[(0,[z8,z2,z703,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z4,z5,z6]),(0,[z96,z2,z3,z4,z5,z12,z6]),(0,[z57,z385,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z704,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z705,z6]),(0,[z8,z2,z3,z4,z165,z5,z6]),(0,[z8,z2,z37,z3,z15,z4,z5]),(0,[z706,z8,z2,z3,z4,z5,z6])],[(0,[z31,z2,z54,z3,z4,z5,z6]),(0,[z99,z8,z2,z3,z4,z5,z6])],[(0,[z13,z21,z2,z3,z4,z5,z6])],[(1,[z8,z341,z3,z4,z5,z6])],[(1,[z271,z2,z3,z4,z5,z6]),(0,[z426,z13,z2,z3,z4,z5,z6]),(0,[z19,z2,z49,z3,z4,z5,z6]),(0,[z680,z45,z2,z3,z4,z5,z6]),(0,[z8,z149,z2,z154,z4,z5,z6]),(1,[z225,z2,z3,z4,z5,z6])],[],[(0,[z194,z2,z54,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z212,z54,z3,z4,z5,z6]),(0,[z46,z8,z3,z235,z4,z5]),(0,[z8,z2,z707,z4,z5,z6])],[(0,[z132,z708,z3,z4,z5,z6]),(0,[z8,z328,z3,z4,z5,z6]),(0,[z8,z44,z3,z235,z4,z5]),(0,[z19,z2,z4,z5,z118,z6]),(0,[z709,z2,z3,z4,z5,z6])],[(0,[z45,z2,z3,z4,z619,z6]),(0,[z2,z3,z4,z710,z5,z6]),(0,[z45,z206,z3,z4,z5,z6]),(0,[z8,z2,z711,z4,z5,z6]),(0,[z712,z2,z3,z4,z5,z6]),(0,[z77,z150,z3,z4,z5,z6]),(0,[z31,z8,z3,z529,z4,z5]),(0,[z8,z713,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z533,z48]),(0,[z8,z2,z3,z437,z4,z5]),(0,[z225,z2,z381,z4,z5,z6]),(0,[z8,z2,z166,z49,z4,z5])],[(0,[z2,z714,z3,z4,z5,z6]),(0,[z13,z341,z3,z4,z5,z6]),(0,[z19,z2,z3,z440,z5,z6]),(0,[z19,z2,z3,z715,z5,z6]),(0,[z96,z3,z16,z71,z5,z6]),(0,[z8,z2,z716,z4,z5,z6]),(0,[z8,z717,z3,z4,z5,z6]),(0,[z8,z2,z3,z428,z4,z5]),(0,[z435,z2,z166,z4,z5,z6])],[(0,[z54,z504,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z718,z6]),(0,[z19,z308,z3,z4,z5,z6]),(0,[z2,z3,z4,z719,z5,z6]),(0,[z31,z342,z3,z4,z5,z6]),(0,[z2,z4,z5,z6,z41,z338]),(0,[z8,z3,z4,z720,z5,z6])],[(0,[z2,z3,z4,z5,z6,z721]),(0,[z411,z203,z3,z4,z5,z6]),(0,[z46,z105,z8,z3,z30,z6]),(0,[z8,z722,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z723,z6])],[(0,[z132,z54,z3,z4,z5,z6]),(0,[z19,z724,z3,z4,z5,z6]),(0,[z725,z2,z3,z4,z5,z6]),(0,[z47,z8,z3,z4,z5,z6]),(0,[z8,z2,z169,z224,z4,z5]),(0,[z8,z82,z628,z3,z4,z5])],[(0,[z54,z3,z4,z505,z5,z6]),(0,[z2,z3,z4,z5,z6,z726]),(0,[z2,z54,z3,z4,z261,z6]),(0,[z111,z54,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z727,z6]),(0,[z8,z2,z3,z4,z728,z6]),(0,[z8,z2,z729,z4,z5,z6]),(0,[z730,z2,z3,z4,z5,z6]),(0,[z731,z2,z3,z4,z5,z6]),(0,[z732,z2,z3,z4,z5,z6])],[(0,[z2,z733,z4,z5,z12,z6]),(0,[z262,z3,z4,z209,z5,z6]),(0,[z8,z3,z71,z5,z6,z247])],[(0,[z54,z3,z4,z507,z5,z6])],[(0,[z8,z2,z3,z734,z4,z5])],[(0,[z8,z2,z3,z4,z5,z735]),(0,[z96,z203,z3,z4,z5,z6]),(0,[z2,z736,z3,z4,z5,z6]),(0,[z8,z2,z737,z4,z5,z6]),(0,[z106,z738,z3,z4,z5,z6]),(0,[z8,z739,z3,z4,z5,z6])],[(0,[z2,z740,z3,z4,z5,z6]),(0,[z2,z3,z741,z4,z5,z6]),(0,[z19,z203,z3,z358,z5,z6]),(0,[z2,z3,z602,z4,z5,z12]),(0,[z742,z2,z3,z4,z5,z6])],[(0,[z271,z2,z3,z320,z5,z6]),(0,[z19,z2,z3,z4,z743,z6]),(0,[z744,z3,z4,z36,z5,z6])],[(0,[z2,z156,z3,z4,z117,z6]),(0,[z23,z525,z3,z4,z5,z6]),(0,[z19,z2,z187,z4,z5,z6]),(0,[z745,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z165,z5,z388])],[(0,[z2,z54,z4,z5,z746,z6]),(0,[z2,z54,z51,z3,z15,z4]),(0,[z13,z2,z38,z4,z5,z6]),(0,[z19,z2,z3,z382,z5,z6]),(0,[z52,z341,z3,z4,z5,z6]),(0,[z45,z2,z169,z3,z4,z5]),(0,[z2,z3,z4,z209,z747,z6]),(0,[z8,z3,z4,z434,z5,z6]),(0,[z2,z748,z3,z4,z5,z6]),(0,[z749,z2,z3,z4,z5,z6])]],
   [[(0,[z54,z3,z4,z5,z6,z452]),(0,[z2,z100,z16,z4,z5,z6]),(0,[z8,z96,z3,z474,z5,z6]),(1,[z8,z3,z4,z750,z6]),(0,[z196,z2,z3,z602,z4,z5]),(0,[z8,z2,z126,z93,z4,z6]),(0,[z8,z2,z3,z4,z33,z6])],[(0,[z45,z2,z3,z4,z5,z6]),(0,[z310,z54,z3,z4,z5,z6]),(0,[z525,z54,z3,z4,z5,z6]),(0,[z115,z2,z162,z4,z5,z6]),(0,[z206,z3,z16,z4,z5,z6]),(0,[z0,z8,z2,z471,z4,z5]),(1,[z751,z3,z4,z5,z6]),(0,[z2,z752,z3,z4,z5,z6])],[(0,[z263,z2,z3,z128,z5,z6]),(0,[z2,z753,z3,z4,z5,z6]),(0,[z8,z206,z3,z4,z5,z319]),(0,[z754,z2,z3,z4,z5,z6])],[(0,[z2,z203,z3,z4,z5,z6]),(0,[z13,z2,z166,z4,z5,z6]),(0,[z8,z125,z3,z4,z600,z6]),(0,[z263,z2,z3,z176,z36,z6]),(0,[z8,z2,z381,z80,z4,z5]),(0,[z2,z88,z135,z4,z5,z6])],[(0,[z2,z3,z4,z5,z519,z151])],[],[(0,[z2,z54,z3,z4,z5,z319]),(0,[z8,z2,z3,z4,z755,z6]),(0,[z45,z2,z3,z4,z287,z6]),(0,[z3,z4,z756,z5,z12,z6])],[(0,[z8,z2,z3,z4,z757,z6]),(0,[z8,z2,z3,z758,z4,z5]),(0,[z8,z2,z3,z4,z759,z6]),(0,[z760,z2,z3,z4,z5,z6])],[(0,[z54,z3,z4,z258,z5,z6]),(0,[z57,z761,z3,z4,z5,z6]),(0,[z231,z262,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z762,z168]),(0,[z763,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z764,z6]),(0,[z8,z3,z4,z5,z765,z32]),(0,[z217,z2,z3,z4,z5,z319]),(0,[z459,z744,z3,z4,z5,z6]),(0,[z2,z766,z3,z4,z5,z6])],[(0,[z19,z2,z4,z5,z6,z284]),(0,[z21,z203,z3,z4,z5,z6]),(0,[z8,z82,z3,z4,z5,z74]),(0,[z8,z2,z4,z5,z158,z767])],[(0,[z459,z2,z3,z4,z5,z6]),(0,[z47,z45,z3,z4,z5,z6]),(0,[z8,z327,z3,z4,z5,z6]),(0,[z8,z768,z3,z4,z5,z6])],[(0,[z19,z2,z3,z128,z5,z6]),(0,[z769,z2,z3,z4,z5,z6]),(0,[z47,z8,z3,z437,z4,z5]),(0,[z8,z2,z770,z4,z5,z6]),(0,[z8,z3,z4,z147,z6,z137]),(0,[z60,z2,z49,z3,z17,z5])],[(0,[z708,z54,z3,z4,z5,z6]),(0,[z19,z2,z3,z176,z36,z6]),(0,[z2,z3,z16,z4,z5,z151]),(0,[z2,z3,z4,z771,z5,z6]),(0,[z262,z3,z4,z5,z12,z6]),(0,[z8,z772,z3,z4,z5,z6]),(0,[z2,z3,z128,z176,z5,z6]),(0,[z773,z2,z3,z4,z5,z6]),(0,[z774,z2,z3,z4,z5,z6]),(0,[z46,z8,z3,z29,z30,z6]),(0,[z8,z125,z3,z4,z117,z6]),(0,[z775,z2,z3,z4,z5,z6]),(0,[z8,z2,z51,z135,z15,z4])],[(0,[z207,z2,z3,z4,z5,z290]),(0,[z23,z2,z232,z4,z5,z6]),(1,[z2,z3,z715,z5,z6]),(0,[z2,z3,z4,z5,z12,z533]),(0,[z7,z8,z4,z5,z6,z284])],[(0,[z527,z54,z3,z4,z5,z6]),(0,[z253,z2,z3,z4,z5,z6]),(0,[z263,z736,z3,z4,z5,z6]),(0,[z19,z105,z2,z3,z4,z6]),(0,[z2,z3,z4,z776,z5,z6]),(0,[z132,z8,z305,z4,z5,z6]),(0,[z8,z2,z3,z777,z4,z5]),(0,[z2,z778,z3,z4,z5,z6])],[(0,[z149,z54,z150,z4,z5,z6]),(0,[z54,z3,z529,z4,z5,z6]),(0,[z46,z19,z3,z30,z5,z6]),(0,[z2,z3,z4,z261,z12,z6]),(0,[z779,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z780,z6]),(0,[z781,z8,z3,z4,z5,z6]),(0,[z8,z2,z4,z782,z5,z6])]],
   [[(0,[z3,z4,z5,z417,z91,z6]),(0,[z783,z3,z16,z4,z5,z6]),(0,[z784,z2,z3,z4,z5,z6]),(0,[z785,z2,z3,z4,z5,z6])],[(0,[z130,z2,z655,z4,z5,z6]),(0,[z2,z3,z4,z786,z5,z6]),(0,[z787,z2,z3,z4,z5,z6]),(0,[z8,z2,z73,z83,z4,z5]),(0,[z518,z3,z4,z165,z5,z6])],[(0,[z788,z96,z3,z4,z5,z6]),(0,[z8,z219,z150,z4,z5,z6]),(0,[z13,z2,z3,z4,z5,z789]),(0,[z2,z3,z4,z5,z6,z790]),(0,[z8,z2,z3,z791,z4,z5]),(0,[z2,z51,z88,z3,z15,z4])],[(0,[z2,z3,z16,z715,z5,z6]),(0,[z792,z2,z3,z4,z5,z6]),(0,[z45,z2,z793,z4,z5,z6]),(0,[z46,z424,z3,z30,z5,z6]),(0,[z8,z125,z3,z4,z750,z6]),(0,[z2,z3,z4,z794,z5,z6]),(0,[z514,z2,z187,z4,z5,z6])],[(0,[z211,z54,z3,z4,z5,z6]),(0,[z3,z4,z165,z352,z5,z6]),(1,[z8,z2,z3,z795,z5]),(0,[z796,z2,z3,z4,z5,z6])],[(0,[z54,z3,z235,z4,z5,z6]),(0,[z13,z2,z100,z4,z5,z6]),(0,[z19,z2,z3,z358,z5,z6]),(0,[z45,z328,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z797])],[(0,[z124,z2,z3,z4,z5,z6]),(0,[z156,z150,z3,z4,z5,z6]),(0,[z194,z2,z3,z4,z91,z6]),(0,[z385,z2,z3,z4,z5,z6]),(0,[z13,z2,z3,z83,z4,z5]),(0,[z2,z3,z98,z5,z90,z6]),(0,[z45,z2,z3,z437,z4,z5]),(0,[z798,z2,z3,z4,z5,z6])],[(0,[z54,z3,z4,z5,z6,z537]),(0,[z308,z3,z16,z4,z5,z6]),(0,[z2,z4,z5,z12,z6,z799]),(0,[z45,z2,z3,z428,z4,z5]),(0,[z8,z2,z3,z15,z4,z319]),(0,[z8,z800,z3,z4,z5,z6])],[(0,[z8,z2,z801,z4,z5,z6]),(0,[z8,z2,z3,z4,z29,z6]),(0,[z8,z3,z4,z117,z6,z620]),(0,[z8,z2,z171,z4,z389,z6]),(0,[z8,z2,z802,z4,z5,z6]),(0,[z8,z138,z3,z4,z5,z39])],[(0,[z8,z2,z3,z803,z4,z5]),(0,[z2,z804,z3,z4,z5,z6]),(0,[z8,z3,z4,z805,z5,z6])],[(0,[z203,z3,z16,z4,z5,z6]),(0,[z2,z3,z127,z4,z5,z172]),(0,[z8,z2,z3,z4,z5,z806]),(0,[z2,z807,z3,z4,z5,z6]),(0,[z2,z744,z3,z4,z5,z6]),(0,[z8,z138,z135,z4,z5,z6])],[(0,[z808,z2,z3,z4,z5,z6]),(0,[z57,z8,z206,z3,z4,z6]),(0,[z809,z2,z3,z4,z5,z6]),(0,[z8,z2,z80,z5,z284,z148]),(0,[z810,z2,z3,z4,z261,z6])],[(0,[z2,z3,z4,z5,z811,z6]),(0,[z772,z3,z4,z5,z12,z6]),(0,[z812,z2,z3,z4,z5,z6])],[(0,[z120,z262,z3,z4,z5,z6]),(0,[z8,z355,z3,z4,z5,z74]),(0,[z2,z3,z4,z5,z813,z6]),(0,[z814,z2,z3,z4,z5,z6])],[(0,[z271,z96,z3,z4,z5,z6]),(0,[z31,z54,z3,z4,z5,z74]),(0,[z45,z2,z3,z4,z103,z6]),(0,[z8,z2,z815,z3,z4,z6]),(0,[z8,z2,z4,z816,z5,z6])],[(0,[z82,z54,z3,z4,z5,z74]),(0,[z54,z3,z4,z352,z5,z6]),(0,[z105,z8,z54,z3,z4,z6]),(0,[z45,z2,z3,z4,z5,z735]),(0,[z8,z2,z817,z4,z5,z6]),(0,[z2,z3,z4,z5,z818,z6])]],
   [[(0,[z341,z54,z3,z4,z5,z6]),(0,[z819,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z820,z5,z6]),(0,[z2,z3,z4,z821,z5,z6]),(0,[z8,z2,z3,z326,z4,z29])],[(0,[z13,z2,z126,z3,z4,z6]),(0,[z149,z150,z4,z5,z12,z6]),(0,[z8,z2,z3,z4,z822,z6]),(0,[z8,z206,z380,z4,z5,z6]),(0,[z2,z823,z3,z4,z5,z6]),(0,[z824,z2,z3,z4,z5,z6])],[(0,[z54,z38,z3,z4,z5,z6]),(0,[z203,z3,z80,z4,z5,z6]),(0,[z2,z3,z128,z4,z5,z6]),(0,[z2,z3,z83,z16,z4,z5]),(0,[z8,z2,z3,z4,z5,z825]),(0,[z583,z2,z275,z4,z5,z6]),(0,[z0,z8,z2,z4,z640,z5])],[(0,[z2,z826,z3,z4,z5,z6]),(0,[z45,z3,z4,z434,z5,z6]),(0,[z8,z2,z3,z80,z283,z5]),(0,[z2,z827,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z828,z6])],[(0,[z2,z156,z3,z4,z198,z6]),(0,[z8,z2,z829,z4,z5,z6]),(0,[z10,z2,z3,z715,z5,z6]),(0,[z262,z3,z4,z36,z5,z6]),(0,[z45,z2,z3,z4,z33,z6]),(0,[z286,z2,z3,z4,z29,z6]),(0,[z0,z8,z2,z4,z5,z447]),(0,[z2,z3,z4,z261,z6,z228])],[(0,[z45,z2,z3,z4,z668,z6]),(0,[z263,z262,z3,z4,z5,z6]),(0,[z8,z150,z830,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z831]),(0,[z8,z3,z4,z5,z6,z832]),(0,[z327,z752,z3,z4,z5,z6]),(0,[z8,z2,z4,z147,z6,z284]),(0,[z2,z3,z4,z5,z6,z833])],[(0,[z834,z8,z3,z4,z5,z6]),(0,[z2,z3,z835,z4,z5,z6]),(0,[z262,z3,z154,z4,z5,z6]),(0,[z836,z2,z3,z4,z5,z6]),(0,[z837,z2,z3,z4,z5,z6]),(0,[z458,z3,z4,z5,z6,z336]),(0,[z838,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z839,z5,z6]),(0,[z45,z2,z3,z4,z258,z6]),(0,[z185,z3,z16,z4,z5,z6]),(0,[z2,z3,z4,z12,z6,z477]),(0,[z840,z2,z3,z4,z5,z6]),(0,[z35,z8,z3,z6,z336,z48]),(0,[z841,z8,z3,z4,z5,z6])],[(0,[z13,z2,z3,z4,z5,z842]),(0,[z13,z138,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z843,z6]),(0,[z844,z262,z3,z4,z5,z6]),(0,[z583,z262,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z845,z6]),(0,[z8,z73,z4,z11,z352,z6]),(0,[z2,z846,z3,z4,z5,z6]),(0,[z8,z847,z3,z4,z5,z6])],[(1,[z714,z3,z4,z5,z6]),(0,[z54,z3,z4,z5,z488,z6]),(0,[z848,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z80,z261,z148])],[(0,[z849,z2,z54,z3,z4,z5]),(0,[z8,z2,z3,z850,z4,z5]),(0,[z8,z2,z3,z4,z5,z851]),(0,[z286,z2,z169,z3,z4,z5]),(0,[z8,z2,z3,z5,z852,z6]),(0,[z8,z2,z3,z4,z5,z487]),(0,[z853,z138,z3,z4,z5,z6])],[(0,[z457,z2,z3,z4,z5,z6]),(0,[z54,z150,z3,z4,z5,z6]),(0,[z2,z54,z3,z602,z4,z5]),(0,[z2,z3,z455,z16,z5,z6]),(0,[z19,z2,z3,z235,z4,z5]),(0,[z854,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z625,z39])],[(0,[z132,z54,z154,z4,z5,z6]),(0,[z2,z3,z16,z176,z36,z6]),(0,[z8,z2,z189,z480,z5,z6]),(0,[z855,z2,z3,z4,z5,z6]),(0,[z2,z4,z5,z6,z284,z228])],[(0,[z2,z3,z4,z5,z417,z6]),(0,[z856,z2,z3,z4,z5,z6]),(0,[z8,z857,z3,z4,z5,z6]),(0,[z45,z82,z3,z4,z5,z74]),(0,[z2,z3,z4,z858,z5,z6])],[(0,[z13,z149,z150,z4,z5,z6]),(0,[z13,z2,z3,z4,z5,z151]),(0,[z19,z262,z3,z4,z5,z6]),(0,[z45,z327,z3,z4,z5,z6]),(0,[z105,z2,z3,z4,z252,z6]),(0,[z2,z859,z3,z4,z5,z6]),(0,[z860,z2,z3,z4,z5,z6]),(0,[z225,z7,z3,z4,z5,z6])],[(0,[z8,z2,z861,z4,z5,z6]),(0,[z2,z3,z16,z5,z6,z614]),(0,[z2,z378,z4,z584,z5,z6]),(0,[z862,z2,z3,z4,z5,z6]),(0,[z2,z863,z3,z4,z5,z6]),(0,[z864,z3,z4,z5,z6,z137])]],
   [[(0,[z13,z54,z3,z4,z5,z6]),(0,[z45,z125,z3,z4,z117,z6]),(0,[z8,z2,z865,z4,z5,z6]),(0,[z8,z82,z3,z4,z5,z765]),(0,[z8,z2,z380,z4,z5,z6])],[(0,[z271,z2,z3,z71,z5,z6]),(0,[z115,z2,z24,z4,z5,z6]),(0,[z203,z70,z3,z4,z5,z6]),(0,[z866,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z867]),(0,[z8,z868,z3,z4,z5,z6]),(0,[z2,z713,z3,z4,z5,z6])],[(0,[z19,z3,z4,z5,z6,z137]),(0,[z8,z2,z3,z4,z869,z6]),(0,[z870,z2,z3,z4,z5,z6])],[(0,[z54,z224,z4,z30,z5,z6]),(0,[z424,z2,z3,z4,z5,z6]),(0,[z13,z2,z4,z5,z118,z6]),(0,[z2,z381,z16,z4,z5,z6]),(0,[z871,z2,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z872]),(0,[z8,z2,z73,z83,z4,z11]),(0,[z873,z2,z3,z4,z5,z6])],[(0,[z150,z3,z4,z5,z91,z6]),(0,[z19,z2,z3,z4,z874,z6]),(0,[z2,z3,z4,z5,z875,z6]),(0,[z2,z3,z4,z876,z5,z6]),(0,[z8,z3,z4,z877,z5,z6]),(0,[z8,z2,z597,z3,z15,z4])],[(0,[z2,z54,z3,z4,z5,z388]),(0,[z57,z13,z3,z4,z66,z6]),(0,[z8,z96,z3,z539,z5,z6]),(0,[z105,z878,z2,z3,z4,z6]),(0,[z212,z196,z3,z4,z5,z6])],[(0,[z2,z54,z3,z4,z50,z39]),(0,[z13,z308,z3,z4,z5,z6]),(0,[z19,z879,z3,z4,z5,z6]),(0,[z132,z262,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z487,z338]),(0,[z8,z2,z166,z4,z5,z39])],[(0,[z8,z880,z3,z4,z5,z6]),(0,[z203,z3,z4,z5,z881,z6]),(0,[z203,z150,z3,z4,z5,z6]),(0,[z2,z70,z93,z16,z5,z6]),(0,[z8,z3,z4,z5,z6,z882]),(0,[z8,z518,z93,z4,z5,z6])],[(0,[z788,z54,z3,z4,z5,z6]),(0,[z883,z2,z3,z4,z5,z6]),(0,[z884,z2,z3,z4,z5,z6]),(0,[z885,z2,z3,z4,z5,z6]),(0,[z8,z2,z73,z126,z4,z6])],[(0,[z8,z2,z3,z886,z4,z5]),(0,[z3,z4,z5,z6,z129,z318]),(0,[z887,z2,z3,z4,z5,z6])],[(0,[z221,z2,z3,z4,z5,z6]),(0,[z400,z2,z3,z4,z76,z6]),(0,[z262,z3,z4,z5,z5,z6]),(0,[z132,z278,z3,z4,z5,z6])],[(0,[z888,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z176,z4,z487]),(0,[z8,z166,z119,z4,z5,z6])],[(0,[z2,z342,z3,z4,z5,z6]),(0,[z8,z2,z889,z4,z5,z6]),(0,[z8,z890,z3,z4,z5,z6]),(0,[z2,z189,z16,z34,z5,z6]),(0,[z783,z8,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z29,z6]),(0,[z2,z3,z4,z5,z102,z762]),(0,[z2,z3,z326,z4,z252,z5]),(0,[z31,z253,z3,z4,z5,z32])],[(0,[z125,z262,z3,z4,z5,z6]),(0,[z2,z3,z4,z891,z5,z6]),(0,[z8,z2,z892,z4,z5,z6]),(0,[z0,z8,z2,z4,z5,z394]),(0,[z254,z893,z3,z4,z5,z6])],[(0,[z219,z54,z150,z4,z5,z6]),(0,[z262,z3,z15,z4,z5,z6]),(0,[z46,z45,z3,z30,z5,z6]),(0,[z8,z125,z3,z235,z4,z117]),(0,[z8,z894,z3,z4,z5,z6]),(0,[z8,z327,z3,z4,z5,z319])],[(0,[z2,z54,z37,z4,z5,z158]),(0,[z895,z2,z3,z4,z5,z6]),(0,[z8,z896,z3,z4,z5,z6]),(0,[z203,z171,z3,z4,z5,z6]),(0,[z206,z3,z4,z5,z12,z6]),(0,[z35,z262,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z767,z109]),(0,[z897,z2,z3,z4,z5,z6])]],
   [[(0,[z13,z2,z187,z4,z5,z6]),(0,[z19,z203,z3,z16,z5,z6]),(0,[z2,z3,z4,z33,z84,z6]),(0,[z8,z2,z3,z4,z5,z388]),(0,[z8,z2,z3,z190,z5,z148])],[(0,[z120,z714,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z898]),(0,[z46,z3,z16,z30,z5,z6]),(0,[z2,z3,z4,z5,z747,z6]),(0,[z262,z3,z4,z5,z66,z6]),(0,[z2,z189,z84,z34,z5,z6]),(0,[z8,z2,z126,z3,z602,z4]),(0,[z899,z8,z3,z4,z5,z6])],[(0,[z2,z54,z249,z4,z5,z6]),(0,[z19,z2,z3,z326,z4,z5]),(0,[z8,z2,z900,z4,z5,z6])],[(0,[z2,z3,z176,z4,z6,z200]),(0,[z8,z2,z3,z176,z205,z6]),(0,[z293,z751,z3,z4,z5,z6]),(0,[z47,z8,z3,z4,z5,z487])],[(0,[z42,z328,z3,z4,z5,z6]),(0,[z2,z4,z5,z12,z6,z41]),(0,[z2,z3,z4,z901,z5,z6]),(0,[z8,z3,z4,z261,z6,z137]),(1,[z778,z3,z4,z5,z6])],[(0,[z298,z3,z4,z5,z91,z6]),(0,[z124,z125,z3,z4,z117,z6]),(0,[z8,z2,z3,z4,z261,z6]),(0,[z2,z902,z3,z4,z5,z6])],[(0,[z0,z2,z54,z4,z5,z109]),(0,[z203,z3,z4,z5,z6,z39]),(0,[z19,z3,z4,z5,z6,z318]),(0,[z903,z2,z3,z4,z5,z6]),(0,[z212,z8,z73,z4,z5,z6]),(0,[z35,z8,z2,z3,z155,z6]),(0,[z254,z3,z4,z5,z6,z129])],[(0,[z19,z2,z3,z87,z5,z6]),(0,[z3,z4,z291,z5,z66,z6]),(0,[z8,z96,z3,z71,z5,z6]),(0,[z8,z2,z904,z4,z5,z6]),(0,[z8,z2,z905,z4,z5,z6]),(0,[z8,z2,z93,z5,z6,z466]),(0,[z35,z458,z2,z3,z6,z48]),(0,[z906,z2,z3,z4,z5,z6])],[(0,[z57,z156,z3,z4,z5,z6]),(1,[z262,z3,z4,z5,z6]),(0,[z518,z54,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z762]),(0,[z907,z2,z3,z4,z5,z6])],[(0,[z13,z186,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z908,z6]),(0,[z909,z2,z3,z4,z5,z6]),(0,[z2,z3,z910,z4,z5,z6]),(0,[z2,z911,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z912,z6]),(0,[z913,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z914,z6]),(0,[z47,z8,z3,z176,z4,z6])],[(0,[z54,z3,z4,z600,z5,z6]),(0,[z254,z54,z3,z4,z5,z6]),(0,[z13,z2,z4,z5,z6,z284]),(0,[z915,z2,z3,z4,z5,z6]),(0,[z2,z126,z3,z4,z12,z6]),(0,[z47,z3,z4,z5,z12,z6]),(0,[z2,z3,z4,z12,z6,z592]),(0,[z916,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z917,z6]),(0,[z2,z3,z4,z918,z5,z6])],[(0,[z45,z2,z3,z4,z564,z6]),(0,[z2,z3,z919,z4,z5,z6]),(0,[z920,z8,z2,z3,z4,z6]),(0,[z132,z8,z292,z4,z5,z6]),(0,[z105,z8,z2,z3,z326,z4]),(0,[z8,z4,z5,z6,z284,z137])],[(0,[z8,z2,z4,z5,z746,z6]),(0,[z13,z2,z3,z4,z5,z921]),(0,[z52,z2,z3,z382,z5,z6]),(0,[z286,z44,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z922]),(0,[z8,z2,z923,z4,z5,z6]),(0,[z2,z3,z4,z5,z924,z6]),(0,[z2,z51,z3,z15,z4,z12]),(0,[z262,z574,z3,z4,z5,z6]),(0,[z8,z138,z3,z80,z4,z5]),(0,[z8,z2,z51,z3,z15,z4])],[(0,[z54,z3,z4,z382,z5,z6]),(0,[z13,z2,z3,z176,z36,z6]),(0,[z19,z2,z3,z67,z5,z6]),(0,[z458,z2,z3,z4,z5,z6]),(0,[z45,z2,z171,z4,z14,z6]),(0,[z45,z2,z3,z4,z5,z487]),(0,[z412,z3,z4,z5,z74,z6]),(0,[z8,z2,z70,z816,z5,z6]),(0,[z2,z925,z3,z4,z5,z6]),(0,[z926,z8,z3,z4,z5,z6])],[(0,[z624,z54,z3,z4,z5,z6]),(0,[z2,z62,z829,z4,z5,z6]),(0,[z8,z927,z3,z4,z5,z6]),(0,[z8,z928,z3,z4,z5,z6]),(0,[z99,z262,z3,z4,z5,z6]),(0,[z2,z3,z4,z929,z5,z6]),(0,[z930,z2,z3,z4,z5,z6])]],
   [[(0,[z132,z3,z320,z4,z5,z6]),(0,[z931,z2,z3,z4,z5,z6]),(0,[z203,z3,z4,z5,z6,z495]),(0,[z7,z45,z3,z4,z5,z6]),(0,[z932,z2,z3,z4,z5,z6]),(1,[z744,z3,z4,z5,z6])],[(0,[z120,z203,z3,z4,z5,z6]),(0,[z19,z2,z189,z34,z5,z6]),(0,[z19,z2,z70,z93,z5,z6]),(0,[z132,z8,z306,z4,z5,z6]),(0,[z933,z2,z3,z4,z5,z6]),(0,[z8,z2,z187,z4,z5,z533])],[(0,[z2,z3,z16,z635,z5,z6]),(0,[z19,z132,z154,z4,z5,z6]),(0,[z45,z2,z3,z4,z705,z6]),(0,[z8,z2,z3,z4,z5,z934]),(0,[z8,z3,z4,z750,z66,z6]),(0,[z935,z2,z3,z4,z5,z6]),(0,[z212,z8,z4,z5,z14,z6]),(0,[z8,z2,z3,z936,z4,z5])],[(0,[z937,z8,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z938]),(0,[z19,z3,z4,z5,z6,z336]),(0,[z7,z3,z16,z4,z5,z6]),(0,[z149,z278,z150,z4,z5,z6]),(0,[z35,z8,z2,z380,z6,z48])],[(0,[z2,z3,z4,z76,z66,z6]),(0,[z8,z2,z3,z4,z939,z6]),(0,[z19,z2,z940,z4,z5,z6]),(0,[z2,z187,z16,z4,z5,z6]),(0,[z2,z3,z4,z747,z12,z6]),(0,[z2,z3,z4,z29,z12,z6]),(0,[z45,z2,z380,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z319])],[(0,[z2,z941,z3,z4,z5,z6]),(0,[z942,z2,z3,z4,z5,z6]),(0,[z308,z3,z4,z5,z12,z6]),(0,[z8,z2,z189,z126,z4,z6]),(0,[z459,z847,z3,z4,z5,z6])],[(0,[z2,z54,z49,z3,z17,z5]),(0,[z943,z2,z3,z4,z5,z6])],[(0,[z105,z2,z3,z4,z12,z6]),(0,[z45,z2,z3,z4,z456,z6]),(0,[z328,z3,z4,z5,z102,z6]),(0,[z8,z2,z169,z3,z4,z29]),(0,[z2,z3,z4,z5,z6,z944])],[(0,[z2,z224,z4,z5,z12,z6]),(0,[z2,z3,z4,z945,z5,z6]),(0,[z458,z2,z3,z4,z5,z487])],[(0,[z642,z54,z3,z4,z5,z6]),(0,[z298,z54,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z946,z6]),(0,[z8,z2,z3,z4,z5,z947]),(0,[z263,z203,z3,z4,z5,z6]),(0,[z19,z2,z3,z16,z5,z6]),(0,[z262,z51,z3,z4,z5,z6]),(0,[z8,z3,z326,z4,z5,z66]),(0,[z948,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z723,z5])],[(0,[z31,z54,z3,z4,z5,z39]),(0,[z2,z949,z3,z4,z5,z6]),(0,[z950,z2,z3,z4,z5,z6]),(0,[z47,z13,z3,z4,z5,z6]),(0,[z42,z203,z3,z4,z5,z6]),(0,[z2,z3,z4,z11,z287,z6]),(0,[z19,z736,z3,z4,z5,z6]),(0,[z424,z3,z4,z5,z74,z6]),(0,[z31,z8,z3,z4,z5,z695]),(0,[z8,z3,z80,z5,z137,z148])],[(0,[z231,z3,z128,z4,z5,z6]),(0,[z951,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z176,z523,z6]),(0,[z8,z3,z602,z4,z434,z5]),(0,[z2,z3,z4,z952,z5,z6])],[(0,[z54,z100,z4,z30,z5,z6]),(0,[z2,z953,z3,z4,z5,z6]),(0,[z612,z54,z3,z4,z5,z6]),(0,[z361,z2,z3,z4,z6,z200]),(0,[z8,z2,z3,z4,z5,z954]),(0,[z8,z3,z71,z5,z6,z415]),(0,[z125,z3,z4,z117,z519,z6]),(0,[z8,z955,z3,z4,z5,z6])],[(0,[z2,z956,z3,z4,z5,z6]),(0,[z957,z2,z3,z4,z5,z6]),(0,[z2,z3,z958,z4,z5,z6]),(0,[z3,z4,z352,z959,z5,z6]),(0,[z8,z327,z380,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z960]),(0,[z2,z3,z961,z4,z5,z6]),(0,[z262,z3,z4,z962,z5,z6]),(0,[z8,z2,z4,z261,z6,z284])],[(0,[z963,z2,z3,z4,z5,z6]),(0,[z13,z92,z3,z4,z5,z6]),(0,[z8,z2,z964,z4,z5,z6]),(0,[z965,z2,z3,z4,z5,z6]),(0,[z19,z2,z3,z80,z5,z148]),(0,[z2,z966,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z967,z6])]],
   [[(0,[z2,z54,z968,z4,z5,z6]),(0,[z221,z2,z3,z4,z258,z6]),(0,[z2,z3,z4,z512,z12,z6]),(0,[z138,z3,z16,z4,z5,z6]),(0,[z113,z2,z3,z4,z747,z6]),(0,[z2,z3,z4,z969,z5,z6])],[(0,[z2,z54,z135,z4,z5,z6]),(0,[z3,z4,z352,z5,z12,z6]),(0,[z262,z49,z3,z4,z5,z6]),(0,[z970,z2,z3,z4,z5,z6])],[(0,[z136,z54,z3,z4,z5,z6]),(0,[z19,z203,z3,z4,z5,z6]),(0,[z19,z971,z3,z4,z5,z6]),(0,[z243,z2,z574,z4,z5,z6]),(0,[z8,z3,z4,z972,z5,z6]),(0,[z973,z8,z3,z4,z5,z6])],[(0,[z45,z231,z3,z4,z12,z6]),(0,[z262,z3,z4,z5,z974,z6]),(0,[z975,z2,z3,z4,z5,z6]),(0,[z212,z8,z189,z4,z5,z6]),(0,[z458,z2,z3,z437,z4,z5]),(0,[z7,z8,z3,z80,z5,z148])],[(0,[z8,z2,z380,z4,z5,z319])],[(0,[z2,z54,z976,z4,z5,z6]),(0,[z203,z3,z4,z5,z158,z6]),(0,[z19,z57,z3,z4,z66,z6]),(0,[z18,z2,z3,z4,z5,z495]),(0,[z35,z2,z3,z4,z6,z200]),(1,[z977,z3,z4,z5,z6])],[(0,[z525,z3,z4,z5,z6,z168]),(0,[z8,z2,z70,z375,z5,z6]),(0,[z978,z2,z3,z4,z5,z6])],[(0,[z2,z3,z510,z16,z5,z6])],[(0,[z2,z979,z3,z4,z5,z6]),(0,[z8,z2,z980,z3,z4,z6]),(0,[z42,z2,z557,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z981]),(0,[z31,z424,z3,z4,z5,z6]),(0,[z878,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z982,z6]),(0,[z2,z3,z4,z5,z6,z983]),(0,[z35,z8,z327,z3,z6,z48])],[(0,[z2,z3,z4,z461,z12,z6]),(0,[z45,z2,z3,z4,z261,z6]),(0,[z8,z2,z4,z984,z5,z6]),(0,[z35,z8,z2,z187,z6,z48]),(0,[z8,z2,z3,z17,z795,z5])],[(0,[z353,z54,z3,z4,z5,z6]),(0,[z412,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z985,z6]),(0,[z132,z203,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z5,z986]),(0,[z2,z3,z4,z50,z12,z39]),(0,[z987,z2,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z6,z666])],[(0,[z271,z2,z3,z358,z5,z6]),(0,[z262,z3,z4,z5,z91,z6]),(0,[z2,z3,z4,z988,z5,z6]),(0,[z45,z96,z3,z71,z5,z6]),(0,[z8,z2,z166,z80,z4,z5]),(0,[z989,z3,z4,z17,z5,z6])],[(0,[z57,z8,z3,z4,z188,z6]),(0,[z19,z206,z3,z4,z5,z6]),(0,[z2,z3,z990,z4,z5,z6]),(0,[z46,z3,z252,z30,z5,z6]),(0,[z2,z3,z4,z991,z5,z6]),(0,[z47,z992,z3,z4,z5,z6]),(0,[z2,z993,z3,z4,z5,z6])],[(0,[z8,z231,z3,z4,z5,z6]),(0,[z115,z54,z150,z4,z5,z6]),(0,[z8,z3,z830,z4,z5,z6]),(0,[z8,z3,z4,z352,z5,z6]),(0,[z46,z8,z3,z30,z5,z6])],[(0,[z216,z54,z3,z4,z5,z6]),(0,[z994,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z76,z6]),(0,[z995,z2,z3,z4,z5,z6]),(0,[z8,z996,z3,z4,z5,z6])],[(0,[z75,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z997,z6]),(0,[z2,z3,z176,z4,z287,z6])]],
   [[(0,[z2,z54,z73,z4,z11,z6]),(0,[z13,z262,z3,z4,z5,z6]),(0,[z998,z2,z3,z4,z5,z6]),(0,[z8,z2,z83,z93,z4,z5]),(0,[z8,z2,z37,z448,z4,z5]),(0,[z8,z2,z3,z795,z5,z6])],[(0,[z125,z203,z3,z4,z5,z6]),(0,[z2,z381,z4,z5,z12,z6]),(0,[z45,z2,z923,z4,z5,z6]),(0,[z45,z2,z51,z3,z15,z4]),(0,[z999,z2,z3,z4,z5,z6]),(0,[z8,z2,z189,z83,z4,z5]),(0,[z2,z171,z498,z4,z14,z6])],[(0,[z271,z132,z3,z4,z5,z6]),(0,[z263,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1000])],[(0,[z2,z3,z4,z5,z6,z1001]),(0,[z44,z3,z4,z291,z5,z6]),(0,[z35,z203,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1002,z6]),(0,[z35,z2,z3,z12,z6,z48]),(0,[z8,z3,z4,z5,z6,z765]),(0,[z8,z2,z1003,z4,z5,z6])],[(0,[z13,z3,z4,z5,z6,z137]),(0,[z13,z61,z3,z4,z5,z6]),(1,[z736,z3,z4,z5,z6]),(0,[z1004,z8,z3,z4,z5,z6]),(0,[z1005,z2,z3,z4,z5,z6]),(0,[z8,z96,z3,z1006,z5,z6]),(0,[z8,z2,z3,z4,z5,z1007]),(0,[z2,z3,z1008,z4,z5,z6]),(0,[z8,z1009,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z6,z1010]),(0,[z2,z3,z4,z771,z261,z6])],[(0,[z54,z628,z3,z4,z5,z6]),(0,[z2,z219,z62,z4,z5,z6]),(0,[z262,z3,z4,z50,z5,z6]),(0,[z8,z2,z3,z4,z1011,z6]),(0,[z8,z2,z3,z4,z1012,z6]),(0,[z57,z221,z3,z4,z66,z6]),(0,[z2,z3,z1013,z4,z5,z6]),(0,[z8,z2,z97,z171,z4,z6]),(0,[z0,z254,z8,z4,z5,z109])],[(0,[z413,z54,z3,z4,z5,z6]),(0,[z8,z1014,z3,z4,z5,z6]),(0,[z2,z3,z1015,z4,z5,z6]),(0,[z2,z3,z4,z1016,z5,z6]),(0,[z2,z3,z4,z5,z1017,z6]),(0,[z8,z2,z3,z1018,z4,z5]),(0,[z229,z1019,z3,z4,z5,z6])],[(1,[z156,z3,z4,z117,z6]),(0,[z42,z185,z62,z4,z5,z6]),(0,[z263,z2,z3,z4,z287,z6]),(0,[z2,z3,z4,z5,z6,z1020]),(0,[z8,z100,z4,z5,z66,z6]),(0,[z57,z77,z3,z4,z5,z6]),(0,[z8,z2,z37,z4,z5,z767]),(0,[z8,z3,z4,z5,z6,z1021]),(0,[z8,z51,z119,z3,z15,z4])],[(0,[z1022,z54,z3,z4,z5,z6]),(0,[z864,z2,z3,z4,z5,z6]),(0,[z10,z2,z3,z87,z5,z6]),(0,[z2,z4,z5,z12,z118,z6]),(0,[z2,z3,z4,z141,z5,z250]),(0,[z45,z2,z3,z4,z5,z319]),(0,[z8,z2,z4,z1023,z5,z6]),(0,[z1024,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z1025,z5,z6]),(0,[z2,z3,z4,z1026,z5,z6]),(0,[z2,z3,z4,z5,z6,z1027])],[(0,[z19,z2,z169,z3,z4,z5]),(0,[z8,z2,z3,z602,z4,z5])],[(0,[z1028,z2,z3,z4,z5,z6]),(0,[z525,z62,z3,z4,z5,z6]),(0,[z2,z3,z16,z201,z5,z6])],[(0,[z19,z2,z3,z4,z5,z6]),(0,[z19,z1029,z3,z4,z5,z6]),(0,[z8,z2,z3,z1030,z4,z5]),(0,[z8,z2,z73,z4,z11,z6]),(0,[z0,z8,z4,z5,z318,z109])],[(0,[z271,z3,z4,z30,z5,z6]),(1,[z203,z3,z4,z5,z6]),(0,[z46,z8,z3,z283,z5,z6]),(0,[z8,z2,z3,z4,z1031,z6])],[(0,[z13,z297,z3,z4,z5,z6]),(0,[z1032,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z1033,z5,z6]),(0,[z35,z514,z2,z3,z6,z48])],[(0,[z57,z3,z4,z5,z91,z6]),(0,[z2,z3,z4,z12,z6,z570]),(0,[z1034,z2,z3,z4,z5,z6]),(0,[z31,z412,z3,z4,z5,z6]),(0,[z1035,z2,z126,z3,z4,z6])],[(0,[z262,z54,z3,z4,z5,z6]),(0,[z2,z3,z4,z11,z76,z6]),(0,[z10,z2,z3,z128,z5,z6]),(0,[z2,z3,z1036,z4,z5,z6]),(0,[z1037,z2,z3,z4,z5,z6]),(0,[z7,z8,z3,z4,z5,z6])]],
   [[(0,[z2,z54,z3,z4,z5,z533]),(0,[z1038,z2,z3,z4,z5,z6]),(0,[z8,z1039,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z782,z6])],[(0,[z2,z100,z4,z5,z12,z6]),(0,[z132,z253,z3,z4,z5,z6]),(0,[z46,z8,z3,z326,z30,z5]),(0,[z8,z2,z4,z5,z118,z151]),(1,[z8,z3,z4,z5,z765]),(0,[z1040,z2,z3,z4,z5,z6])],[(0,[z271,z2,z3,z55,z5,z6]),(0,[z8,z1041,z3,z4,z5,z6]),(0,[z1042,z2,z3,z4,z5,z6])],[(0,[z256,z2,z3,z4,z5,z6]),(0,[z19,z1043,z3,z4,z5,z6]),(0,[z2,z1044,z3,z4,z5,z6]),(0,[z31,z8,z464,z3,z4,z5]),(0,[z8,z3,z437,z4,z5,z336]),(0,[z2,z3,z98,z176,z36,z6])],[(0,[z111,z2,z3,z4,z5,z6]),(0,[z13,z2,z3,z326,z4,z5]),(0,[z3,z71,z4,z291,z5,z6]),(0,[z8,z2,z4,z5,z158,z422]),(0,[z8,z2,z3,z4,z50,z39])],[(0,[z8,z1045,z3,z4,z5,z6]),(0,[z19,z2,z171,z4,z14,z6]),(0,[z196,z2,z126,z3,z4,z6]),(0,[z8,z2,z4,z5,z487,z41]),(0,[z1046,z2,z3,z4,z5,z6])],[(0,[z19,z2,z3,z264,z5,z6]),(0,[z19,z2,z3,z503,z5,z6]),(0,[z1047,z2,z3,z4,z5,z6])],[(0,[z54,z3,z4,z5,z645,z6]),(0,[z203,z3,z4,z209,z5,z6]),(0,[z2,z1048,z16,z4,z5,z6]),(0,[z1049,z3,z4,z5,z12,z6]),(0,[z2,z3,z4,z406,z5,z6]),(0,[z1050,z2,z3,z4,z5,z6]),(0,[z1051,z2,z3,z4,z5,z6])],[(0,[z13,z3,z4,z5,z6,z318]),(0,[z2,z224,z4,z252,z5,z6]),(0,[z1052,z2,z3,z4,z5,z6]),(0,[z8,z1053,z3,z4,z5,z6]),(0,[z8,z2,z3,z176,z373,z6]),(0,[z225,z3,z4,z5,z6,z137])],[(0,[z82,z342,z3,z4,z5,z74]),(0,[z8,z3,z4,z5,z6,z1054]),(0,[z8,z2,z3,z80,z4,z147])],[(0,[z8,z185,z3,z4,z5,z6]),(0,[z42,z2,z655,z4,z5,z6]),(0,[z10,z2,z3,z16,z5,z6]),(0,[z105,z2,z3,z16,z4,z6]),(0,[z2,z49,z3,z16,z17,z5]),(0,[z57,z8,z3,z4,z750,z6]),(0,[z254,z1055,z3,z4,z5,z6])],[(0,[z2,z1056,z3,z4,z5,z6]),(0,[z1004,z3,z16,z4,z5,z6]),(0,[z60,z989,z3,z4,z5,z6]),(0,[z8,z2,z604,z3,z17,z5])],[(0,[z2,z54,z224,z4,z5,z6]),(0,[z2,z3,z715,z358,z5,z6]),(0,[z2,z3,z1057,z4,z5,z6]),(0,[z2,z3,z4,z5,z1058,z6]),(0,[z2,z1059,z3,z4,z5,z6]),(0,[z8,z150,z4,z589,z5,z6]),(0,[z8,z2,z3,z4,z1060,z6]),(0,[z212,z8,z126,z3,z4,z6]),(0,[z8,z2,z3,z4,z1061,z6])],[(0,[z19,z2,z3,z565,z5,z6]),(0,[z2,z3,z4,z5,z6,z338]),(0,[z2,z3,z4,z5,z12,z151]),(0,[z8,z2,z37,z4,z5,z158])],[(0,[z54,z657,z3,z4,z5,z6]),(0,[z2,z54,z4,z5,z6,z41]),(0,[z46,z13,z3,z30,z5,z6]),(0,[z8,z2,z3,z4,z5,z1062]),(0,[z262,z3,z4,z5,z6,z109]),(0,[z2,z3,z4,z5,z6,z1063]),(1,[z8,z2,z4,z5,z767]),(0,[z1064,z2,z3,z4,z5,z6]),(0,[z1065,z2,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z319,z48]),(0,[z8,z2,z3,z4,z50,z592]),(0,[z8,z138,z166,z4,z5,z6])],[(0,[z31,z54,z3,z80,z4,z5]),(0,[z19,z328,z3,z4,z5,z6]),(0,[z2,z3,z128,z5,z6,z48]),(0,[z1066,z2,z3,z4,z5,z6]),(0,[z1067,z2,z3,z4,z5,z6]),(0,[z8,z3,z4,z505,z66,z6]),(0,[z2,z3,z4,z5,z1068,z6])]],
   [[(0,[z426,z2,z123,z4,z5,z6]),(0,[z75,z44,z3,z4,z5,z6]),(0,[z19,z2,z3,z437,z4,z5]),(0,[z2,z380,z16,z4,z5,z6]),(0,[z888,z3,z4,z5,z12,z6]),(0,[z8,z518,z3,z4,z5,z6]),(0,[z8,z2,z38,z4,z5,z151]),(0,[z8,z2,z249,z4,z5,z6]),(0,[z8,z2,z189,z428,z34,z5]),(0,[z2,z249,z4,z5,z6,z338])],[(0,[z19,z2,z3,z204,z5,z6]),(0,[z21,z2,z3,z4,z5,z290]),(0,[z13,z571,z3,z4,z5,z6]),(0,[z35,z2,z3,z4,z287,z6]),(0,[z19,z2,z3,z428,z4,z5]),(0,[z8,z1069,z3,z4,z5,z6]),(0,[z45,z231,z3,z4,z5,z6]),(0,[z2,z3,z4,z12,z595,z6]),(0,[z7,z3,z4,z5,z12,z6]),(0,[z45,z2,z3,z4,z5,z851]),(0,[z45,z3,z4,z352,z5,z6]),(0,[z8,z2,z4,z516,z14,z6]),(0,[z8,z2,z1070,z4,z5,z6]),(0,[z8,z3,z235,z71,z4,z5]),(0,[z8,z2,z3,z190,z4,z50])],[(0,[z57,z54,z3,z4,z5,z6]),(0,[z3,z4,z30,z5,z91,z6]),(0,[z1071,z2,z3,z4,z5,z6]),(0,[z8,z54,z38,z4,z5,z6]),(0,[z310,z2,z429,z4,z5,z6]),(0,[z2,z1072,z3,z4,z5,z6]),(0,[z8,z1073,z3,z4,z5,z6]),(0,[z1074,z206,z3,z4,z5,z6])],[(0,[z13,z2,z70,z93,z5,z6]),(0,[z255,z2,z3,z4,z5,z168]),(0,[z203,z1075,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z1076]),(0,[z2,z3,z4,z5,z102,z172]),(0,[z8,z1077,z3,z4,z5,z6]),(0,[z1078,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z1079,z5,z6]),(0,[z8,z2,z3,z15,z4,z390]),(0,[z2,z3,z4,z5,z6,z1080]),(0,[z8,z2,z3,z1081,z4,z5])],[(0,[z54,z3,z4,z659,z5,z6]),(0,[z2,z3,z176,z4,z76,z6]),(0,[z13,z714,z3,z4,z5,z6]),(0,[z293,z2,z3,z4,z5,z6]),(0,[z341,z203,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1082])],[(0,[z1083,z8,z2,z4,z5,z6]),(0,[z52,z2,z3,z87,z5,z6]),(0,[z13,z3,z4,z5,z6,z336]),(0,[z8,z2,z3,z4,z1084,z6]),(0,[z680,z2,z3,z4,z5,z157]),(0,[z8,z125,z38,z4,z5,z6]),(0,[z1085,z2,z3,z4,z5,z6]),(0,[z8,z3,z4,z1086,z5,z6])],[(0,[z133,z203,z3,z4,z5,z6]),(0,[z7,z8,z49,z3,z4,z5])],[(0,[z2,z3,z83,z4,z5,z12]),(0,[z210,z149,z150,z4,z5,z6]),(0,[z8,z2,z3,z80,z409,z5])],[(0,[z2,z54,z3,z1087,z4,z5]),(0,[z2,z3,z326,z16,z4,z5]),(0,[z2,z3,z4,z5,z6,z1088]),(0,[z2,z3,z4,z5,z1089,z6]),(0,[z1090,z2,z3,z4,z5,z6]),(0,[z8,z1091,z3,z4,z5,z6])],[(0,[z57,z54,z3,z4,z66,z6]),(0,[z2,z462,z3,z4,z5,z6]),(0,[z2,z3,z4,z505,z12,z6]),(0,[z2,z1092,z3,z4,z5,z6])],[(0,[z54,z3,z4,z665,z5,z6]),(0,[z2,z3,z4,z287,z14,z6]),(0,[z8,z2,z1093,z4,z5,z6]),(0,[z262,z1094,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z437,z48]),(0,[z8,z2,z249,z4,z5,z487]),(0,[z8,z2,z3,z80,z147,z148])],[(0,[z2,z3,z16,z4,z5,z6]),(0,[z203,z3,z4,z5,z12,z6]),(0,[z125,z3,z4,z5,z417,z6]),(0,[z125,z77,z3,z4,z117,z6]),(0,[z206,z1095,z3,z4,z5,z6]),(0,[z8,z1096,z3,z4,z5,z6])],[(0,[z31,z1022,z3,z4,z5,z6]),(0,[z19,z2,z1097,z4,z5,z6]),(0,[z2,z3,z1098,z4,z5,z6]),(0,[z8,z2,z1099,z4,z5,z6]),(0,[z139,z2,z38,z4,z5,z6]),(0,[z1100,z2,z3,z4,z5,z6])],[(0,[z3,z320,z4,z291,z5,z6]),(0,[z8,z2,z1101,z4,z5,z6]),(0,[z262,z3,z24,z4,z5,z6]),(0,[z203,z3,z4,z5,z6,z148]),(0,[z19,z3,z4,z434,z5,z6]),(0,[z2,z3,z4,z12,z6,z200]),(0,[z45,z2,z3,z602,z4,z5]),(0,[z2,z3,z4,z1102,z5,z6]),(0,[z8,z2,z93,z555,z5,z6]),(0,[z8,z2,z3,z4,z750,z6]),(0,[z2,z3,z235,z4,z5,z519]),(0,[z35,z8,z2,z249,z4,z6])],[(0,[z19,z2,z3,z4,z33,z6]),(1,[z3,z4,z5,z6,z981]),(0,[z2,z249,z16,z4,z5,z6]),(0,[z138,z3,z4,z5,z12,z6]),(0,[z8,z2,z3,z15,z4,z104]),(0,[z0,z1,z2,z4,z5,z109]),(0,[z1103,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z1104,z6]),(0,[z45,z2,z73,z4,z11,z6]),(0,[z8,z2,z4,z5,z1105,z6]),(0,[z8,z2,z3,z1106,z5,z6]),(0,[z8,z2,z381,z80,z5,z148]),(0,[z2,z3,z4,z1107,z5,z6])]],
   [[(0,[z7,z13,z3,z4,z5,z6])],[(0,[z13,z2,z3,z80,z5,z148]),(0,[z8,z1108,z3,z4,z5,z6]),(0,[z31,z8,z3,z4,z5,z143]),(0,[z8,z2,z816,z34,z5,z6]),(0,[z8,z738,z3,z4,z5,z6]),(0,[z8,z2,z249,z176,z4,z6])],[(0,[z150,z3,z320,z4,z5,z6]),(0,[z10,z262,z3,z4,z5,z6]),(0,[z8,z3,z4,z1109,z5,z6]),(0,[z125,z3,z4,z117,z12,z6]),(0,[z2,z3,z4,z1110,z5,z6]),(0,[z225,z2,z4,z5,z6,z284])],[(0,[z13,z2,z1111,z4,z5,z6]),(0,[z1112,z2,z3,z4,z5,z6]),(0,[z2,z3,z176,z36,z307,z6])],[(0,[z226,z54,z3,z4,z5,z6]),(0,[z13,z203,z3,z4,z5,z6]),(0,[z23,z2,z275,z4,z5,z6]),(0,[z2,z51,z3,z15,z16,z4]),(0,[z2,z189,z34,z5,z12,z6]),(0,[z8,z2,z126,z187,z4,z6]),(0,[z8,z2,z49,z3,z17,z5])],[(0,[z2,z54,z3,z83,z4,z5]),(0,[z54,z3,z674,z4,z5,z6]),(0,[z111,z44,z3,z4,z5,z6]),(0,[z1113,z262,z3,z4,z5,z6]),(0,[z262,z73,z3,z4,z5,z6]),(0,[z680,z262,z3,z4,z5,z6]),(0,[z8,z3,z4,z1006,z5,z6]),(0,[z8,z1114,z3,z4,z5,z6]),(0,[z8,z2,z249,z437,z4,z5]),(0,[z8,z2,z49,z3,z795,z5])],[(0,[z1115,z3,z4,z5,z12,z6]),(0,[z45,z1041,z3,z4,z5,z6]),(0,[z132,z8,z700,z4,z5,z6]),(0,[z57,z3,z4,z66,z91,z6]),(0,[z7,z8,z3,z15,z4,z5])],[(0,[z54,z3,z326,z4,z30,z5]),(0,[z54,z3,z4,z5,z675,z6]),(0,[z221,z2,z3,z4,z76,z6]),(0,[z19,z82,z3,z4,z5,z74]),(0,[z45,z2,z3,z4,z5,z388]),(0,[z2,z169,z3,z4,z252,z5]),(0,[z2,z3,z4,z1116,z29,z6]),(0,[z8,z2,z1117,z4,z5,z6]),(0,[z8,z3,z4,z5,z1118,z6])],[(0,[z8,z54,z100,z4,z5,z6]),(0,[z185,z3,z4,z5,z12,z6]),(0,[z19,z327,z3,z4,z5,z6]),(0,[z35,z19,z2,z3,z6,z48]),(0,[z45,z2,z3,z4,z50,z39]),(0,[z8,z2,z3,z4,z5,z1119])],[(0,[z2,z3,z599,z4,z12,z6]),(0,[z2,z1120,z3,z4,z5,z6]),(0,[z8,z3,z4,z1121,z5,z6]),(0,[z47,z8,z249,z4,z5,z6])],[(0,[z23,z262,z3,z4,z5,z6]),(0,[z19,z125,z3,z4,z117,z6]),(0,[z253,z150,z3,z4,z5,z6]),(0,[z8,z1122,z3,z4,z5,z6]),(1,[z713,z3,z4,z5,z6]),(0,[z2,z1123,z3,z4,z5,z6])],[(0,[z2,z54,z3,z4,z147,z6]),(0,[z54,z119,z3,z4,z5,z6]),(0,[z13,z2,z3,z4,z1124,z6]),(0,[z1125,z262,z3,z4,z5,z6]),(0,[z1126,z2,z3,z4,z5,z6]),(0,[z8,z125,z100,z4,z5,z6]),(0,[z893,z2,z3,z4,z5,z6]),(0,[z1127,z119,z3,z4,z5,z6])],[(0,[z328,z3,z16,z4,z5,z6]),(0,[z569,z2,z3,z128,z5,z6]),(0,[z105,z8,z2,z3,z4,z6]),(0,[z8,z2,z1128,z4,z5,z6])],[(0,[z2,z156,z3,z4,z209,z6]),(0,[z435,z2,z3,z4,z5,z6]),(0,[z540,z57,z8,z3,z4,z6]),(0,[z35,z8,z2,z249,z6,z48])],[(0,[z8,z2,z968,z4,z5,z6]),(0,[z13,z206,z3,z4,z5,z6]),(0,[z45,z185,z3,z4,z5,z6]),(0,[z1129,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z36,z6,z1130])],[(0,[z2,z1131,z3,z4,z5,z6]),(0,[z271,z2,z3,z16,z5,z6]),(0,[z44,z262,z3,z4,z5,z6]),(0,[z526,z2,z24,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z1132]),(0,[z8,z2,z4,z5,z6,z799]),(0,[z2,z3,z4,z1116,z5,z6]),(0,[z1133,z2,z3,z4,z29,z6]),(0,[z1134,z2,z3,z4,z5,z6]),(0,[z8,z2,z135,z4,z5,z6]),(0,[z35,z8,z2,z3,z487,z48])]],
   [[(0,[z2,z54,z381,z4,z5,z6]),(0,[z13,z2,z3,z235,z4,z5]),(0,[z203,z37,z3,z4,z5,z6]),(0,[z105,z1135,z2,z3,z4,z6])],[(0,[z391,z54,z3,z4,z5,z6]),(0,[z45,z2,z37,z4,z5,z158]),(0,[z2,z100,z4,z252,z5,z6]),(0,[z2,z3,z4,z1136,z5,z6])],[(0,[z2,z3,z16,z59,z5,z6]),(0,[z1137,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z1138,z5,z6])],[(0,[z8,z2,z976,z4,z5,z6]),(0,[z203,z3,z4,z36,z5,z6]),(0,[z203,z3,z4,z358,z5,z6]),(0,[z8,z1139,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1140,z6]),(0,[z262,z189,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1141,z6]),(0,[z1142,z2,z3,z4,z5,z6]),(0,[z1143,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z1144,z4,z5]),(0,[z138,z88,z3,z4,z5,z6]),(0,[z1145,z2,z3,z4,z5,z6])],[(0,[z271,z54,z3,z30,z5,z6]),(0,[z262,z3,z4,z5,z6,z48]),(0,[z45,z518,z3,z4,z5,z6]),(0,[z45,z2,z249,z4,z5,z6]),(0,[z1146,z2,z3,z4,z5,z6])],[(0,[z2,z355,z3,z4,z5,z102]),(0,[z2,z62,z4,z53,z5,z6]),(0,[z203,z3,z154,z4,z5,z6]),(0,[z8,z2,z1147,z4,z5,z6])],[(0,[z2,z3,z4,z5,z1148,z6]),(0,[z54,z3,z4,z5,z687,z6]),(0,[z633,z54,z3,z4,z5,z6]),(0,[z125,z54,z3,z4,z117,z6]),(0,[z35,z2,z3,z4,z76,z6]),(0,[z19,z2,z3,z4,z29,z6]),(0,[z2,z3,z16,z4,z5,z1149]),(0,[z8,z1150,z3,z4,z5,z6]),(0,[z8,z3,z4,z33,z434,z6])],[(0,[z203,z3,z4,z5,z6,z1151]),(0,[z262,z3,z4,z30,z5,z6]),(0,[z1133,z2,z3,z4,z5,z6]),(0,[z105,z8,z3,z71,z4,z6]),(0,[z8,z2,z3,z4,z5,z1152]),(0,[z1153,z2,z3,z4,z5,z6])],[(0,[z46,z8,z169,z3,z30,z5]),(0,[z8,z2,z4,z5,z1154,z6]),(0,[z2,z3,z4,z5,z1155,z6])],[(0,[z1156,z2,z3,z4,z5,z6]),(0,[z8,z2,z1157,z4,z5,z6]),(0,[z2,z3,z4,z1158,z5,z6]),(0,[z1159,z2,z3,z4,z5,z6]),(0,[z35,z217,z2,z3,z6,z48])],[(0,[z42,z2,z829,z4,z5,z6]),(0,[z2,z3,z16,z81,z5,z6]),(0,[z31,z45,z3,z4,z5,z32]),(0,[z2,z3,z4,z5,z1160,z6])],[(0,[z2,z1161,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1162,z6])],[(0,[z408,z2,z3,z4,z5,z25]),(0,[z132,z8,z504,z4,z5,z6]),(0,[z424,z3,z4,z117,z5,z6])],[(0,[z13,z2,z3,z4,z5,z6]),(0,[z2,z498,z3,z4,z5,z6]),(0,[z31,z3,z16,z4,z5,z32]),(0,[z1163,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1164,z6])],[(0,[z3,z4,z117,z5,z91,z6]),(0,[z47,z54,z3,z4,z5,z6]),(0,[z2,z3,z16,z4,z33,z6]),(0,[z77,z3,z4,z30,z5,z6]),(0,[z8,z2,z1165,z3,z4,z5]),(0,[z1166,z2,z3,z4,z5,z6]),(0,[z458,z2,z249,z4,z5,z6]),(0,[z2,z1167,z3,z4,z5,z6])],[(0,[z1168,z2,z3,z4,z5,z6]),(0,[z2,z1169,z3,z4,z5,z6]),(0,[z262,z262,z3,z4,z5,z6]),(0,[z8,z2,z189,z816,z5,z6]),(0,[z8,z3,z4,z1170,z5,z6]),(0,[z8,z206,z3,z4,z5,z533])]],
   [[(0,[z2,z169,z3,z16,z4,z5]),(0,[z105,z45,z2,z3,z4,z6]),(0,[z136,z328,z3,z4,z5,z6]),(0,[z105,z8,z2,z169,z3,z4]),(0,[z1171,z2,z3,z4,z5,z6]),(0,[z8,z2,z1172,z4,z5,z6]),(0,[z1173,z2,z3,z4,z5,z6]),(0,[z1174,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z1175,z5,z6]),(0,[z8,z3,z4,z1176,z5,z6]),(0,[z2,z126,z3,z16,z4,z6]),(0,[z2,z3,z4,z1177,z5,z6]),(0,[z8,z2,z3,z4,z1178,z6])],[(0,[z31,z8,z3,z4,z5,z213]),(0,[z8,z2,z3,z4,z1179,z6]),(0,[z2,z1180,z3,z4,z5,z6])],[(0,[z54,z3,z4,z291,z5,z6]),(0,[z13,z2,z1181,z4,z5,z6]),(0,[z8,z2,z1182,z4,z5,z6]),(0,[z2,z3,z4,z5,z1183,z6]),(0,[z1184,z2,z3,z4,z5,z6]),(0,[z2,z1185,z3,z4,z5,z6])],[(0,[z54,z700,z3,z4,z5,z6]),(0,[z454,z262,z3,z4,z5,z6]),(0,[z1186,z2,z3,z4,z33,z6]),(0,[z514,z206,z3,z4,z5,z6]),(0,[z8,z2,z3,z5,z6,z1130])],[(0,[z788,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1187,z6]),(0,[z2,z73,z4,z11,z165,z6]),(0,[z217,z2,z3,z4,z5,z533])],[(0,[z8,z2,z3,z4,z5,z1188]),(0,[z3,z16,z4,z5,z6,z137]),(0,[z8,z3,z4,z5,z6,z1189])],[(0,[z1190,z2,z3,z4,z5,z6]),(0,[z105,z8,z2,z224,z4,z6]),(0,[z1191,z2,z3,z4,z5,z6]),(0,[z2,z1053,z3,z4,z5,z6])],[(0,[z19,z2,z3,z4,z5,z487]),(0,[z19,z2,z3,z315,z5,z6]),(0,[z45,z2,z49,z3,z17,z5]),(0,[z2,z38,z4,z5,z519,z6])],[(0,[z2,z3,z4,z1192,z5,z6]),(0,[z46,z3,z4,z291,z5,z6]),(0,[z2,z381,z4,z5,z6,z228])],[(0,[z2,z3,z326,z4,z5,z12]),(0,[z221,z231,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z1193]),(0,[z106,z2,z70,z93,z5,z6])],[(0,[z2,z54,z1194,z4,z5,z6]),(0,[z2,z355,z3,z4,z5,z476]),(0,[z19,z857,z3,z4,z5,z6]),(0,[z1195,z2,z3,z4,z5,z6]),(0,[z262,z3,z4,z5,z6,z32]),(0,[z8,z2,z1196,z4,z5,z6]),(0,[z139,z2,z3,z4,z5,z151]),(0,[z2,z1197,z3,z4,z5,z6]),(0,[z8,z2,z1198,z3,z4,z6])],[(0,[z2,z3,z1199,z4,z5,z6]),(0,[z1200,z2,z3,z4,z5,z6]),(0,[z243,z262,z3,z4,z5,z6]),(0,[z1201,z2,z3,z4,z5,z6]),(0,[z1202,z2,z3,z4,z5,z6]),(0,[z8,z1203,z3,z4,z5,z6]),(0,[z1204,z2,z3,z4,z5,z6])],[(0,[z139,z54,z3,z4,z5,z6]),(0,[z8,z2,z3,z1205,z4,z5]),(0,[z203,z3,z15,z4,z5,z6]),(0,[z19,z2,z861,z4,z5,z6]),(1,[z8,z3,z1006,z5,z6]),(0,[z212,z1206,z3,z4,z5,z6])],[(0,[z650,z54,z3,z4,z5,z6]),(0,[z203,z3,z4,z5,z287,z6]),(0,[z19,z2,z380,z4,z5,z6]),(0,[z8,z1115,z3,z4,z5,z6]),(0,[z1207,z2,z3,z4,z5,z6]),(0,[z8,z2,z73,z428,z4,z5]),(0,[z1208,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z533])],[(0,[z2,z3,z4,z117,z76,z6]),(0,[z18,z2,z3,z4,z5,z682]),(0,[z2,z3,z4,z715,z5,z6]),(0,[z569,z262,z3,z4,z5,z6]),(0,[z8,z2,z38,z235,z4,z5]),(0,[z212,z8,z93,z4,z5,z6]),(0,[z0,z293,z2,z4,z5,z109])]],
   [[(0,[z8,z341,z3,z4,z5,z6]),(0,[z203,z3,z4,z5,z66,z6]),(0,[z2,z38,z16,z4,z5,z6]),(0,[z2,z333,z230,z4,z5,z6]),(0,[z1004,z3,z4,z5,z6,z200]),(0,[z2,z3,z4,z1209,z5,z6]),(0,[z139,z2,z4,z5,z118,z6])],[(0,[z132,z54,z73,z4,z5,z6]),(0,[z3,z320,z4,z30,z5,z6]),(0,[z2,z54,z38,z4,z5,z6]),(0,[z13,z328,z3,z4,z5,z6]),(0,[z42,z525,z62,z4,z5,z6]),(0,[z1210,z2,z3,z4,z5,z6])],[(0,[z13,z2,z3,z437,z4,z5]),(0,[z57,z262,z3,z4,z5,z6]),(0,[z8,z2,z224,z4,z29,z6]),(0,[z8,z2,z73,z187,z4,z6])],[(0,[z2,z478,z3,z16,z5,z6]),(0,[z13,z2,z3,z428,z4,z5]),(0,[z44,z714,z3,z4,z5,z6]),(0,[z514,z2,z3,z4,z5,z6]),(0,[z2,z4,z5,z12,z6,z284]),(0,[z45,z2,z135,z4,z5,z6]),(0,[z2,z3,z4,z1211,z5,z6]),(0,[z8,z2,z3,z4,z1212,z5]),(0,[z8,z2,z3,z15,z4,z723])],[(0,[z13,z2,z1213,z4,z5,z6]),(0,[z8,z2,z3,z4,z1214,z6]),(0,[z203,z3,z4,z684,z5,z6]),(0,[z8,z2,z3,z4,z747,z6]),(0,[z94,z3,z4,z5,z417,z6]),(0,[z8,z2,z1215,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1216])],[(0,[z2,z54,z166,z4,z5,z6]),(0,[z2,z1217,z3,z4,z5,z6]),(0,[z19,z880,z3,z4,z5,z6]),(0,[z2,z9,z3,z4,z430,z5]),(0,[z2,z187,z4,z5,z12,z6]),(0,[z8,z125,z3,z4,z665,z6])],[(0,[z2,z3,z4,z5,z519,z6]),(0,[z13,z2,z189,z34,z5,z6]),(0,[z10,z203,z3,z4,z5,z6]),(0,[z2,z3,z16,z4,z29,z6]),(0,[z2,z3,z4,z5,z1218,z6]),(0,[z110,z1219,z3,z4,z5,z6]),(0,[z2,z3,z1220,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1221]),(0,[z8,z2,z3,z15,z4,z542])],[(0,[z8,z2,z3,z4,z5,z1222]),(0,[z35,z45,z2,z3,z6,z48]),(0,[z8,z2,z4,z5,z6,z767])],[(0,[z1223,z2,z3,z4,z5,z6]),(0,[z1206,z2,z3,z4,z5,z6]),(0,[z8,z2,z49,z3,z530,z5])],[(0,[z54,z3,z4,z29,z30,z6]),(0,[z149,z262,z3,z4,z5,z6]),(0,[z45,z262,z3,z4,z209,z6]),(0,[z75,z96,z3,z71,z5,z6]),(0,[z8,z2,z3,z1224,z4,z5]),(0,[z837,z518,z3,z4,z5,z6])],[(0,[z2,z3,z4,z1225,z5,z6]),(0,[z3,z16,z4,z5,z6,z318]),(0,[z132,z8,z830,z4,z5,z6]),(0,[z8,z2,z224,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1226]),(0,[z435,z2,z51,z3,z15,z4])],[(0,[z45,z2,z3,z4,z684,z6]),(0,[z8,z2,z3,z4,z5,z765]),(0,[z2,z3,z1227,z4,z5,z6]),(0,[z3,z4,z5,z6,z726,z336])],[(0,[z321,z54,z3,z4,z5,z6]),(0,[z2,z1228,z3,z4,z5,z6]),(0,[z105,z54,z3,z4,z30,z6]),(0,[z8,z2,z3,z4,z5,z1229]),(1,[z2,z829,z4,z5,z6]),(0,[z2,z3,z4,z430,z5,z168]),(0,[z2,z126,z3,z4,z84,z6]),(0,[z8,z2,z4,z5,z6,z41]),(0,[z8,z3,z4,z1230,z5,z6])],[(0,[z2,z1231,z3,z4,z5,z6])],[(0,[z23,z203,z3,z4,z5,z6]),(0,[z1232,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1233,z6])],[(0,[z19,z2,z3,z4,z5,z898]),(0,[z2,z3,z4,z581,z12,z6]),(0,[z8,z1234,z3,z4,z5,z6])]],
   [[(0,[z54,z3,z4,z5,z6,z58]),(0,[z13,z2,z3,z4,z33,z6]),(0,[z2,z1235,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1236]),(0,[z262,z3,z4,z5,z157,z6]),(0,[z2,z3,z4,z5,z1237,z6])],[(0,[z19,z2,z3,z208,z5,z6]),(0,[z2,z3,z4,z209,z6,z200]),(0,[z46,z286,z3,z30,z5,z6]),(0,[z1238,z2,z3,z4,z5,z6]),(0,[z1239,z2,z3,z4,z5,z6]),(0,[z8,z2,z1240,z4,z5,z6])],[(0,[z156,z3,z4,z30,z5,z6]),(0,[z8,z2,z1241,z4,z5,z6]),(0,[z1242,z2,z3,z4,z5,z6]),(0,[z1243,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1244,z6])],[(0,[z2,z3,z4,z1245,z5,z6]),(0,[z44,z203,z3,z4,z5,z6]),(0,[z191,z203,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z261,z6]),(0,[z2,z350,z4,z53,z5,z6]),(0,[z8,z2,z3,z4,z5,z1246]),(0,[z8,z657,z3,z4,z66,z6]),(0,[z8,z3,z4,z117,z750,z6]),(0,[z1247,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z1248,z5,z6]),(0,[z2,z3,z4,z1249,z5,z6])],[(0,[z2,z1022,z3,z4,z5,z6]),(0,[z68,z54,z3,z4,z5,z6]),(0,[z8,z525,z3,z4,z5,z6]),(0,[z1074,z2,z3,z4,z5,z6]),(0,[z35,z2,z3,z16,z6,z48]),(0,[z1186,z2,z3,z4,z5,z6]),(0,[z262,z3,z4,z5,z6,z168]),(0,[z8,z1250,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1251,z6]),(0,[z8,z2,z3,z4,z1252,z6])],[(0,[z203,z3,z1253,z4,z5,z6]),(0,[z19,z96,z3,z71,z5,z6]),(0,[z8,z2,z1254,z4,z5,z6]),(0,[z2,z37,z16,z4,z5,z158]),(0,[z1255,z2,z3,z4,z5,z6])],[(0,[z57,z54,z3,z176,z4,z6]),(0,[z8,z2,z3,z1087,z4,z5]),(0,[z21,z525,z3,z4,z5,z6]),(0,[z286,z2,z224,z4,z5,z6]),(0,[z1256,z8,z2,z3,z4,z6])],[(0,[z2,z54,z100,z4,z5,z6]),(0,[z96,z54,z3,z71,z5,z6]),(0,[z3,z16,z4,z5,z6,z336]),(0,[z7,z8,z3,z4,z261,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z203,z51,z3,z4,z5,z6]),(0,[z2,z3,z16,z4,z5,z487]),(0,[z8,z2,z93,z816,z5,z6])],[(0,[z13,z82,z3,z4,z5,z74]),(0,[z19,z31,z3,z4,z5,z32]),(0,[z31,z8,z3,z4,z5,z32]),(0,[z8,z1257,z3,z4,z5,z6]),(0,[z1258,z2,z3,z4,z5,z6]),(0,[z7,z3,z4,z5,z6,z228]),(0,[z8,z381,z4,z5,z6,z137])],[(0,[z13,z327,z3,z4,z5,z6]),(0,[z2,z3,z4,z1259,z5,z6]),(0,[z8,z2,z1260,z4,z5,z6])],[(0,[z8,z1261,z3,z4,z5,z6]),(0,[z19,z2,z51,z3,z15,z4]),(0,[z110,z2,z3,z98,z5,z6]),(0,[z2,z3,z437,z16,z4,z5]),(0,[z2,z3,z4,z1262,z33,z6]),(1,[z8,z2,z4,z782,z6])],[(0,[z57,z3,z320,z4,z5,z6]),(0,[z13,z125,z3,z4,z117,z6]),(0,[z2,z333,z24,z4,z5,z6]),(0,[z2,z3,z4,z84,z5,z6]),(0,[z8,z2,z3,z4,z5,z1263]),(0,[z2,z3,z4,z5,z102,z386]),(1,[z8,z830,z4,z5,z6]),(0,[z8,z2,z3,z1264,z4,z5]),(0,[z2,z3,z4,z5,z6,z1265])],[(0,[z54,z3,z4,z89,z5,z6]),(0,[z2,z3,z4,z5,z1266,z6]),(0,[z2,z657,z3,z4,z12,z6]),(0,[z1267,z2,z3,z4,z5,z6]),(0,[z1268,z2,z3,z4,z5,z6])],[(0,[z88,z119,z3,z4,z5,z6])],[(0,[z927,z3,z16,z4,z5,z6]),(0,[z8,z2,z4,z782,z14,z6])]],
   [[(0,[z1269,z2,z3,z4,z5,z6]),(0,[z203,z49,z3,z4,z5,z6]),(0,[z262,z3,z4,z5,z74,z6]),(0,[z1270,z2,z3,z4,z5,z6]),(0,[z8,z2,z37,z4,z5,z418])],[(0,[z2,z1271,z3,z4,z5,z6])],[(0,[z203,z655,z3,z4,z5,z6]),(0,[z2,z3,z98,z4,z5,z6]),(0,[z19,z2,z3,z4,z5,z319]),(0,[z2,z3,z428,z16,z4,z5]),(0,[z45,z2,z3,z4,z5,z533]),(0,[z2,z1272,z3,z4,z5,z6]),(0,[z1273,z2,z3,z4,z5,z6]),(0,[z1274,z2,z3,z4,z5,z6])],[(0,[z2,z54,z126,z3,z4,z6]),(0,[z52,z203,z3,z4,z5,z6]),(0,[z1275,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z83,z4,z5])],[(0,[z2,z1276,z3,z4,z5,z6]),(0,[z106,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z287,z6,z39]),(0,[z45,z341,z3,z4,z5,z6]),(0,[z57,z8,z3,z677,z4,z6])],[(0,[z206,z54,z3,z4,z5,z6]),(0,[z2,z3,z4,z1277,z5,z6]),(0,[z47,z8,z4,z5,z6,z41]),(0,[z2,z3,z4,z1278,z5,z6])],[(0,[z54,z114,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1279]),(0,[z1280,z2,z3,z4,z5,z6]),(0,[z1281,z2,z3,z4,z5,z6])],[(0,[z54,z3,z4,z30,z5,z6]),(0,[z271,z57,z3,z4,z5,z6]),(0,[z54,z4,z117,z5,z118,z6]),(0,[z246,z54,z3,z4,z5,z6]),(0,[z8,z1282,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z5,z947]),(0,[z8,z3,z4,z1283,z5,z6]),(0,[z2,z1284,z3,z4,z5,z6])],[(1,[z271,z3,z30,z5,z6]),(0,[z271,z3,z4,z5,z74,z6]),(0,[z13,z2,z3,z4,z29,z6]),(0,[z262,z62,z3,z4,z5,z6]),(0,[z1125,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z747,z6]),(0,[z8,z3,z83,z4,z352,z5]),(0,[z225,z2,z3,z80,z5,z148]),(0,[z3,z4,z5,z6,z1285,z137])],[(0,[z21,z2,z3,z4,z5,z183]),(0,[z1286,z2,z3,z4,z5,z6]),(0,[z2,z3,z1287,z4,z5,z6]),(0,[z212,z45,z3,z4,z5,z6]),(0,[z8,z119,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z147,z6]),(0,[z1288,z2,z3,z4,z5,z6])],[(0,[z262,z3,z71,z4,z5,z6]),(0,[z1289,z3,z4,z5,z6,z318])],[(0,[z271,z203,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1290]),(0,[z2,z3,z4,z579,z12,z6]),(0,[z18,z262,z3,z4,z5,z6]),(0,[z18,z2,z3,z4,z5,z762]),(0,[z8,z2,z3,z428,z4,z33]),(0,[z8,z327,z3,z4,z5,z533])],[(0,[z2,z54,z4,z5,z6,z1291]),(0,[z212,z3,z16,z4,z5,z6]),(0,[z99,z2,z3,z4,z5,z95]),(0,[z2,z1292,z3,z4,z5,z6]),(0,[z8,z2,z100,z326,z4,z5]),(0,[z8,z2,z101,z4,z14,z6])],[(0,[z8,z1293,z3,z4,z5,z6]),(0,[z246,z308,z3,z4,z5,z6]),(0,[z8,z2,z428,z93,z4,z5]),(0,[z1294,z2,z3,z4,z5,z6]),(0,[z2,z1295,z3,z4,z5,z6]),(0,[z8,z2,z1296,z4,z5,z6])],[(0,[z13,z2,z169,z3,z4,z5]),(0,[z132,z8,z511,z4,z5,z6]),(0,[z45,z2,z224,z4,z5,z6]),(0,[z96,z184,z3,z71,z5,z6]),(0,[z8,z2,z381,z4,z5,z6]),(0,[z212,z8,z189,z34,z5,z6]),(0,[z2,z1297,z3,z4,z5,z6]),(0,[z8,z2,z3,z176,z6,z1130])],[(0,[z2,z3,z4,z1298,z5,z6]),(0,[z1299,z2,z3,z4,z5,z6]),(0,[z1300,z2,z3,z4,z5,z6])]],
   [[(0,[z45,z2,z3,z4,z89,z6]),(0,[z2,z54,z3,z4,z5,z151]),(0,[z8,z54,z3,z235,z4,z5]),(0,[z2,z16,z4,z5,z6,z41]),(0,[z1301,z2,z3,z4,z5,z6]),(0,[z45,z2,z4,z5,z6,z41]),(0,[z514,z327,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z4,z487]),(0,[z1302,z2,z3,z4,z5,z6])],[(0,[z1303,z2,z3,z4,z5,z6]),(0,[z8,z1304,z3,z4,z5,z6]),(0,[z2,z1305,z3,z4,z5,z6])],[(0,[z8,z1306,z3,z4,z5,z6]),(0,[z327,z3,z16,z4,z5,z6]),(0,[z263,z231,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z74,z765]),(0,[z8,z1307,z3,z4,z5,z6]),(0,[z47,z1308,z3,z4,z5,z6]),(0,[z1308,z2,z3,z4,z5,z6]),(0,[z2,z1309,z3,z4,z5,z6]),(0,[z853,z2,z3,z4,z5,z6])],[(0,[z54,z3,z4,z5,z6,z137]),(0,[z19,z2,z3,z304,z5,z6]),(0,[z1310,z8,z3,z4,z5,z6]),(0,[z1311,z2,z3,z4,z5,z6]),(0,[z8,z125,z3,z4,z396,z6]),(0,[z992,z2,z3,z4,z5,z6])],[(0,[z42,z2,z123,z4,z5,z6]),(0,[z203,z3,z4,z50,z5,z6]),(0,[z262,z3,z4,z5,z6,z95]),(0,[z8,z38,z4,z5,z66,z6]),(0,[z2,z3,z4,z1312,z5,z6]),(0,[z2,z3,z4,z5,z6,z1313])],[(0,[z2,z54,z4,z5,z118,z6]),(0,[z8,z138,z3,z4,z5,z6])],[(0,[z57,z203,z3,z4,z5,z6]),(0,[z8,z3,z4,z1314,z5,z6]),(0,[z35,z8,z2,z3,z6,z48])],[(0,[z2,z676,z3,z4,z12,z6]),(0,[z8,z1315,z3,z4,z5,z6]),(0,[z514,z2,z3,z4,z5,z319])],[(0,[z136,z2,z3,z4,z5,z259]),(0,[z2,z667,z3,z16,z5,z6]),(0,[z8,z1316,z3,z4,z5,z6]),(0,[z45,z525,z3,z4,z5,z6]),(0,[z1317,z203,z3,z4,z5,z6]),(0,[z19,z341,z3,z358,z5,z6]),(0,[z45,z1250,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z723,z39])],[(0,[z8,z2,z3,z4,z1318,z6]),(0,[z45,z2,z3,z4,z515,z6]),(0,[z203,z3,z4,z1319,z5,z6]),(0,[z263,z2,z3,z4,z684,z6]),(0,[z8,z3,z4,z5,z74,z562])],[(0,[z2,z3,z1320,z4,z5,z6]),(0,[z391,z2,z3,z87,z5,z6]),(0,[z31,z13,z3,z4,z5,z32]),(0,[z13,z2,z171,z4,z14,z6]),(0,[z13,z2,z3,z4,z5,z487]),(0,[z2,z3,z4,z12,z697,z6]),(0,[z139,z2,z3,z235,z4,z5]),(0,[z31,z8,z3,z26,z4,z5])],[(0,[z308,z54,z3,z4,z5,z6]),(0,[z19,z3,z4,z352,z5,z6]),(0,[z19,z231,z3,z4,z5,z6]),(0,[z110,z2,z3,z358,z5,z6]),(0,[z2,z3,z4,z1262,z5,z6])],[(0,[z52,z2,z3,z4,z5,z6]),(0,[z105,z8,z44,z3,z4,z6]),(0,[z203,z3,z4,z5,z1321,z6]),(0,[z1322,z2,z3,z4,z5,z6]),(0,[z8,z2,z733,z4,z5,z6]),(0,[z2,z3,z4,z1323,z5,z6]),(0,[z1324,z2,z3,z4,z5,z6])],[(0,[z44,z3,z4,z5,z417,z6]),(0,[z525,z3,z16,z4,z5,z6]),(0,[z149,z203,z3,z4,z5,z6]),(0,[z139,z262,z3,z4,z5,z6]),(0,[z2,z3,z428,z4,z84,z5]),(0,[z2,z1325,z3,z4,z5,z6])],[(0,[z203,z54,z3,z4,z5,z6]),(0,[z2,z3,z98,z4,z6,z200]),(0,[z2,z38,z4,z5,z12,z6]),(0,[z21,z308,z3,z4,z5,z102]),(0,[z8,z206,z187,z4,z5,z6])],[(0,[z2,z829,z24,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1326]),(0,[z45,z1261,z3,z4,z5,z6]),(0,[z2,z3,z4,z1327,z5,z6]),(0,[z8,z3,z235,z4,z5,z66])]],
   [[(0,[z105,z13,z2,z3,z4,z6]),(0,[z13,z2,z380,z4,z5,z6]),(0,[z2,z402,z24,z4,z5,z6]),(0,[z8,z1328,z3,z4,z5,z6])],[(0,[z138,z54,z3,z4,z5,z6]),(0,[z2,z380,z4,z5,z12,z6]),(0,[z8,z1329,z3,z4,z5,z6]),(0,[z0,z8,z2,z4,z5,z672])],[(0,[z54,z169,z3,z4,z30,z5]),(0,[z2,z54,z187,z4,z5,z6]),(0,[z8,z2,z3,z715,z5,z6]),(0,[z2,z3,z16,z4,z5,z319]),(0,[z262,z3,z128,z4,z5,z6]),(0,[z2,z1330,z3,z4,z5,z6]),(0,[z424,z150,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1331]),(0,[z2,z3,z4,z5,z6,z1332]),(0,[z8,z2,z126,z3,z428,z4]),(0,[z1333,z2,z3,z4,z5,z6])],[(0,[z45,z2,z3,z4,z239,z6]),(0,[z256,z3,z4,z352,z5,z6]),(0,[z8,z3,z4,z352,z5,z388])],[(0,[z271,z2,z3,z4,z5,z6]),(0,[z225,z2,z3,z4,z5,z6]),(0,[z111,z231,z3,z4,z5,z6]),(0,[z8,z2,z1334,z4,z5,z6]),(0,[z217,z2,z187,z4,z5,z6]),(0,[z8,z2,z3,z4,z6,z1130])],[(0,[z8,z3,z71,z1006,z5,z6])],[(0,[z174,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z625,z12,z6]),(0,[z8,z2,z189,z602,z34,z5])],[(0,[z8,z54,z3,z326,z4,z5]),(0,[z19,z2,z3,z602,z4,z5]),(0,[z231,z3,z16,z4,z5,z6]),(0,[z1335,z262,z3,z4,z5,z6]),(0,[z45,z2,z3,z83,z4,z5]),(0,[z132,z424,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1336,z6])],[(0,[z271,z31,z3,z4,z5,z6]),(0,[z2,z3,z4,z959,z5,z6]),(0,[z3,z16,z4,z5,z6,z981]),(0,[z8,z2,z73,z4,z513,z6])],[(0,[z8,z2,z1194,z4,z5,z6]),(0,[z203,z3,z4,z4,z5,z6]),(0,[z19,z2,z73,z4,z11,z6]),(0,[z2,z1337,z3,z4,z5,z6]),(0,[z2,z1338,z3,z4,z5,z6])],[(0,[z262,z3,z4,z5,z14,z6]),(0,[z8,z2,z3,z4,z5,z1339]),(0,[z8,z125,z3,z326,z4,z5]),(0,[z8,z2,z171,z606,z4,z6]),(0,[z1268,z327,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z6,z1340])],[(0,[z185,z54,z3,z4,z5,z6]),(0,[z19,z0,z2,z4,z5,z109]),(0,[z132,z226,z154,z4,z5,z6])],[(0,[z2,z3,z4,z5,z12,z6]),(0,[z1341,z2,z3,z4,z5,z6]),(0,[z113,z262,z3,z4,z5,z6]),(0,[z8,z149,z446,z4,z5,z6]),(0,[z1342,z2,z3,z4,z5,z6]),(0,[z8,z4,z5,z6,z41,z336]),(0,[z8,z138,z49,z3,z4,z5])],[(0,[z2,z54,z4,z5,z6,z284]),(0,[z45,z2,z3,z4,z147,z6]),(0,[z45,z119,z3,z4,z5,z6])],[(0,[z19,z1039,z3,z4,z5,z6]),(0,[z3,z71,z4,z5,z417,z6]),(0,[z2,z3,z1343,z4,z5,z6]),(0,[z2,z70,z462,z93,z5,z6])],[(0,[z8,z3,z4,z5,z6,z1344]),(0,[z2,z73,z4,z11,z12,z6]),(0,[z2,z249,z4,z5,z12,z6]),(0,[z8,z2,z38,z4,z5,z6])]],
   [[(0,[z132,z54,z4,z5,z14,z6]),(0,[z2,z54,z3,z176,z36,z6]),(0,[z132,z412,z154,z4,z5,z6]),(0,[z105,z286,z2,z3,z4,z6]),(0,[z1345,z2,z3,z4,z5,z6])],[(0,[z13,z44,z3,z4,z5,z6]),(0,[z8,z3,z4,z1346,z5,z6]),(0,[z19,z2,z3,z4,z5,z388]),(0,[z2,z242,z3,z272,z4,z5]),(0,[z8,z149,z4,z5,z357,z6]),(0,[z8,z2,z171,z187,z4,z6]),(0,[z8,z2,z73,z4,z11,z388]),(0,[z8,z2,z380,z4,z5,z533])],[(0,[z13,z3,z4,z434,z5,z6]),(0,[z1347,z203,z3,z4,z5,z6]),(0,[z19,z2,z3,z4,z50,z39]),(0,[z45,z2,z381,z4,z5,z6]),(0,[z8,z1019,z3,z4,z5,z6])],[(0,[z54,z3,z4,z204,z5,z6]),(0,[z2,z3,z4,z5,z6,z200]),(0,[z2,z3,z16,z4,z5,z825]),(0,[z8,z2,z166,z4,z5,z6]),(0,[z229,z778,z3,z4,z5,z6])],[(0,[z411,z2,z232,z4,z5,z6]),(0,[z8,z2,z4,z5,z6,z1348]),(0,[z8,z989,z3,z4,z5,z6])],[(0,[z2,z219,z359,z4,z5,z6]),(0,[z391,z203,z3,z4,z5,z6]),(0,[z262,z3,z4,z34,z5,z6]),(0,[z105,z8,z2,z100,z4,z6]),(0,[z8,z453,z3,z4,z5,z74]),(0,[z1349,z2,z3,z4,z5,z6]),(0,[z8,z2,z1350,z4,z5,z6]),(0,[z8,z1351,z3,z4,z5,z6]),(0,[z8,z2,z1352,z4,z5,z6]),(0,[z8,z2,z381,z15,z4,z5])],[(0,[z2,z3,z4,z1353,z5,z6]),(0,[z45,z2,z3,z4,z209,z6]),(0,[z45,z1306,z3,z4,z5,z6]),(0,[z514,z2,z380,z4,z5,z6])],[(0,[z13,z96,z3,z71,z5,z6]),(0,[z46,z8,z224,z30,z5,z6]),(0,[z8,z2,z3,z1006,z5,z6]),(0,[z1354,z2,z3,z4,z5,z6]),(0,[z8,z2,z189,z33,z34,z6]),(0,[z1355,z2,z3,z4,z5,z6]),(0,[z1356,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1285]),(0,[z19,z185,z3,z4,z5,z6]),(0,[z212,z8,z3,z4,z5,z6]),(0,[z8,z3,z1006,z30,z5,z6]),(0,[z1357,z2,z3,z4,z5,z6])],[(0,[z19,z212,z3,z4,z5,z6]),(0,[z256,z2,z3,z4,z5,z388])],[(0,[z2,z3,z4,z1358,z5,z6]),(0,[z1359,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1360,z6]),(0,[z19,z2,z37,z4,z5,z158]),(0,[z82,z3,z16,z4,z5,z74]),(0,[z3,z4,z84,z434,z5,z6])],[(0,[z54,z3,z4,z5,z6,z223]),(0,[z203,z3,z24,z4,z5,z6]),(0,[z341,z3,z16,z4,z5,z6]),(0,[z2,z3,z4,z5,z1361,z6]),(0,[z1362,z2,z3,z4,z5,z6]),(0,[z46,z8,z3,z507,z5,z6]),(0,[z2,z3,z4,z1363,z5,z6]),(0,[z0,z335,z2,z4,z5,z109])],[(0,[z761,z54,z3,z4,z5,z6]),(0,[z156,z262,z3,z4,z5,z6]),(0,[z2,z3,z4,z76,z14,z6]),(0,[z13,z2,z51,z3,z15,z4]),(0,[z328,z3,z4,z5,z12,z6]),(0,[z8,z2,z100,z4,z29,z6]),(0,[z2,z1364,z3,z4,z5,z6]),(0,[z179,z713,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z147,z319]),(0,[z8,z2,z4,z5,z6,z1365])],[(0,[z19,z518,z3,z4,z5,z6]),(0,[z19,z2,z249,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1366]),(0,[z2,z3,z4,z5,z6,z1367]),(0,[z2,z3,z4,z5,z1368,z6]),(0,[z8,z2,z189,z428,z4,z5]),(0,[z8,z518,z73,z4,z11,z6])],[(0,[z54,z3,z4,z5,z227,z6]),(0,[z1289,z2,z3,z4,z5,z6]),(0,[z19,z1069,z3,z4,z5,z6]),(0,[z18,z203,z3,z4,z5,z6]),(0,[z1369,z2,z3,z4,z5,z6]),(0,[z8,z2,z1370,z4,z5,z6]),(0,[z2,z3,z4,z50,z406,z39])]],
   [[(0,[z2,z3,z4,z5,z1371,z6]),(0,[z8,z100,z71,z4,z5,z6]),(0,[z8,z2,z83,z4,z5,z14]),(0,[z8,z1372,z3,z4,z5,z6])],[(0,[z226,z2,z3,z4,z5,z6]),(0,[z132,z54,z189,z4,z5,z6]),(0,[z1373,z2,z3,z4,z5,z6]),(0,[z19,z2,z3,z364,z5,z6]),(0,[z3,z16,z4,z434,z5,z6]),(0,[z229,z2,z3,z4,z5,z6]),(0,[z2,z88,z3,z4,z5,z6]),(0,[z254,z335,z3,z4,z5,z6]),(0,[z1374,z2,z3,z4,z5,z6])],[(0,[z54,z3,z235,z4,z117,z5]),(0,[z8,z2,z3,z4,z5,z789]),(0,[z1375,z2,z3,z4,z5,z6]),(0,[z1376,z2,z3,z4,z5,z6]),(0,[z2,z49,z3,z17,z294,z5])],[(0,[z54,z236,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z1326]),(0,[z8,z2,z4,z5,z1377,z6]),(0,[z2,z1378,z3,z4,z5,z6]),(0,[z2,z3,z4,z1379,z5,z6])],[(0,[z54,z3,z4,z104,z5,z6]),(0,[z13,z2,z3,z4,z5,z319]),(0,[z203,z73,z3,z4,z5,z6]),(0,[z2,z3,z1380,z4,z5,z6]),(0,[z8,z2,z4,z5,z1381,z6]),(0,[z2,z1382,z3,z4,z5,z6]),(0,[z8,z2,z1383,z4,z5,z6])],[(0,[z218,z54,z3,z4,z5,z6]),(0,[z46,z54,z3,z30,z5,z6]),(0,[z8,z1384,z3,z4,z5,z6]),(0,[z2,z169,z3,z4,z5,z12]),(0,[z132,z45,z154,z4,z5,z6]),(0,[z8,z2,z100,z4,z5,z6]),(0,[z8,z2,z3,z4,z1385,z6]),(0,[z8,z2,z1386,z4,z5,z6])],[(0,[z54,z107,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1387]),(0,[z262,z3,z4,z5,z102,z6]),(0,[z8,z2,z97,z34,z5,z6]),(0,[z8,z2,z3,z4,z5,z1388]),(0,[z1389,z2,z3,z4,z5,z6]),(0,[z256,z518,z3,z4,z5,z6]),(0,[z8,z518,z3,z4,z5,z388]),(0,[z3,z4,z5,z6,z137,z228])],[(0,[z2,z3,z4,z1390,z5,z6]),(0,[z2,z3,z4,z5,z6,z1391]),(0,[z8,z2,z3,z4,z5,z1392]),(0,[z105,z8,z3,z4,z66,z6]),(0,[z8,z1393,z3,z4,z5,z6]),(0,[z47,z458,z3,z4,z5,z6])],[(0,[z45,z2,z1334,z4,z5,z6]),(0,[z2,z3,z4,z5,z1394,z6]),(0,[z2,z3,z1395,z4,z5,z6])],[(0,[z112,z54,z3,z4,z5,z6]),(0,[z13,z2,z3,z4,z946,z6])],[(0,[z54,z3,z4,z5,z6,z247]),(0,[z54,z3,z244,z4,z5,z6]),(0,[z248,z54,z3,z4,z5,z6]),(0,[z1396,z2,z3,z4,z5,z6]),(0,[z77,z3,z4,z5,z74,z6]),(0,[z196,z2,z189,z34,z5,z6]),(0,[z8,z1397,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1398,z6]),(0,[z113,z2,z3,z4,z12,z6]),(0,[z1399,z2,z3,z4,z5,z6])],[(0,[z203,z3,z4,z5,z25,z6])],[(0,[z528,z54,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1400,z6]),(0,[z8,z1401,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1402,z6])],[(0,[z13,z2,z3,z4,z5,z960]),(0,[z23,z2,z429,z4,z5,z6]),(0,[z23,z2,z829,z4,z5,z6]),(0,[z19,z47,z3,z4,z5,z6]),(0,[z31,z3,z4,z5,z12,z32]),(0,[z105,z8,z206,z3,z4,z6]),(0,[z212,z8,z3,z428,z4,z5]),(0,[z0,z2,z4,z5,z129,z109]),(0,[z0,z8,z2,z269,z4,z5])],[(0,[z546,z54,z3,z4,z5,z6]),(0,[z13,z2,z964,z4,z5,z6]),(0,[z2,z3,z4,z1403,z5,z6]),(0,[z1404,z2,z3,z4,z5,z6])]],
   [[(0,[z31,z156,z3,z4,z5,z6]),(0,[z2,z54,z3,z1405,z4,z5]),(0,[z8,z44,z38,z4,z5,z6]),(0,[z408,z203,z3,z4,z5,z6]),(0,[z8,z2,z1406,z4,z5,z6]),(0,[z327,z3,z4,z5,z12,z6]),(0,[z2,z1407,z3,z4,z5,z6]),(0,[z8,z3,z4,z756,z5,z6]),(0,[z63,z262,z3,z4,z5,z6]),(0,[z8,z2,z1408,z4,z5,z6]),(1,[z1053,z3,z4,z5,z6]),(0,[z8,z2,z73,z4,z390,z6]),(0,[z1409,z2,z3,z4,z5,z6])],[(0,[z271,z2,z3,z30,z5,z6]),(0,[z2,z3,z16,z4,z5,z388]),(0,[z110,z977,z3,z4,z5,z6]),(0,[z2,z1410,z3,z4,z5,z6]),(0,[z286,z2,z100,z4,z5,z6]),(0,[z96,z3,z320,z71,z5,z6]),(0,[z8,z2,z126,z3,z4,z6]),(0,[z1411,z2,z3,z4,z5,z6])],[(0,[z203,z189,z3,z4,z5,z6]),(0,[z19,z2,z49,z3,z17,z5]),(0,[z2,z3,z16,z4,z50,z39]),(0,[z119,z3,z16,z4,z5,z6]),(0,[z8,z1219,z3,z4,z5,z6]),(0,[z174,z82,z3,z4,z5,z74]),(0,[z2,z3,z4,z5,z1412,z6])],[(0,[z2,z54,z1413,z3,z4,z5]),(0,[z203,z3,z4,z5,z6,z48]),(0,[z45,z2,z38,z4,z5,z6]),(0,[z1414,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1415]),(0,[z274,z54,z3,z4,z5,z6]),(0,[z60,z2,z3,z4,z5,z6]),(0,[z2,z3,z1416,z4,z5,z6])],[(0,[z134,z54,z3,z4,z5,z6]),(0,[z1417,z203,z3,z4,z5,z6]),(0,[z262,z3,z4,z11,z5,z6]),(0,[z82,z262,z3,z4,z5,z6]),(0,[z1418,z2,z3,z4,z5,z6])],[(0,[z203,z3,z4,z30,z5,z6]),(0,[z54,z3,z4,z117,z5,z151]),(0,[z8,z2,z3,z4,z1419,z6]),(0,[z8,z2,z3,z4,z1420,z6]),(0,[z2,z3,z16,z4,z261,z6]),(0,[z1421,z2,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z507,z6]),(0,[z8,z125,z3,z235,z4,z5]),(0,[z8,z1422,z3,z4,z5,z6]),(0,[z1423,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z723,z50])],[(0,[z31,z54,z3,z4,z5,z6]),(0,[z1424,z2,z3,z4,z5,z6]),(0,[z7,z54,z3,z4,z5,z6]),(0,[z2,z3,z829,z4,z5,z6]),(0,[z45,z2,z166,z4,z5,z6]),(0,[z31,z8,z3,z4,z5,z427]),(0,[z1425,z8,z2,z3,z4,z6]),(0,[z8,z1426,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1427]),(0,[z2,z3,z4,z1428,z5,z6])],[(0,[z2,z761,z3,z4,z5,z6]),(0,[z2,z3,z4,z1429,z5,z6]),(0,[z8,z2,z3,z4,z5,z842]),(0,[z8,z1430,z3,z4,z5,z6]),(0,[z46,z262,z3,z4,z5,z6]),(0,[z8,z1431,z3,z4,z5,z6]),(0,[z35,z8,z2,z6,z41,z48]),(0,[z8,z2,z1432,z4,z5,z6])],[(0,[z54,z3,z4,z283,z5,z6]),(0,[z212,z13,z3,z4,z5,z6]),(0,[z8,z1433,z3,z4,z5,z6]),(0,[z8,z751,z3,z4,z5,z6])],[(1,[z54,z38,z4,z5,z6]),(0,[z8,z2,z4,z5,z6,z1291]),(0,[z8,z327,z187,z4,z5,z6])],[(0,[z609,z54,z3,z4,z5,z6]),(0,[z57,z54,z3,z4,z117,z6]),(0,[z8,z2,z3,z1405,z4,z5]),(0,[z8,z2,z3,z4,z1434,z6]),(0,[z1435,z2,z3,z4,z5,z6]),(0,[z1436,z2,z3,z4,z5,z6]),(0,[z212,z8,z3,z4,z33,z6]),(0,[z1437,z3,z4,z5,z6,z336])],[(0,[z2,z3,z4,z252,z5,z6]),(0,[z23,z2,z641,z4,z5,z6]),(0,[z19,z341,z3,z16,z5,z6]),(0,[z1438,z2,z3,z4,z5,z6])],[(0,[z3,z320,z4,z5,z74,z6]),(0,[z13,z3,z4,z352,z5,z6]),(0,[z13,z231,z3,z4,z5,z6]),(0,[z19,z2,z135,z4,z5,z6]),(0,[z212,z3,z4,z84,z5,z6]),(0,[z0,z751,z3,z4,z5,z6]),(0,[z458,z2,z4,z5,z6,z41])],[(0,[z54,z3,z4,z5,z290,z6]),(0,[z2,z3,z235,z16,z4,z5]),(0,[z8,z149,z150,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z151]),(0,[z8,z125,z38,z4,z117,z6]),(0,[z8,z2,z235,z4,z5,z118])],[(0,[z54,z3,z4,z5,z295,z6]),(0,[z2,z3,z4,z5,z287,z6]),(0,[z2,z3,z4,z1439,z5,z6]),(0,[z110,z2,z3,z16,z5,z6]),(0,[z2,z101,z3,z4,z12,z6]),(0,[z2,z1440,z3,z4,z5,z6]),(0,[z7,z8,z3,z4,z5,z39])]],
   [[(0,[z113,z203,z3,z4,z5,z6]),(0,[z31,z8,z3,z4,z5,z443]),(0,[z60,z1441,z3,z4,z5,z6])],[(0,[z1442,z2,z3,z4,z5,z6]),(0,[z2,z3,z1443,z4,z5,z6]),(0,[z0,z262,z3,z4,z5,z6]),(0,[z8,z830,z154,z4,z5,z6]),(0,[z2,z3,z4,z147,z1428,z6])],[(0,[z262,z3,z4,z117,z5,z6]),(0,[z310,z525,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1444,z6]),(0,[z21,z2,z3,z4,z5,z102]),(0,[z8,z3,z71,z659,z5,z6]),(0,[z8,z2,z3,z4,z5,z1445]),(0,[z8,z126,z3,z4,z434,z6]),(0,[z8,z1446,z3,z4,z5,z6])],[(0,[z2,z1447,z16,z4,z5,z6]),(0,[z8,z2,z4,z5,z118,z6]),(0,[z2,z3,z4,z5,z1448,z6])],[(0,[z518,z3,z16,z4,z5,z6]),(0,[z1449,z262,z3,z4,z5,z6]),(0,[z262,z3,z93,z4,z5,z6]),(0,[z262,z3,z4,z17,z5,z6]),(0,[z254,z45,z3,z4,z5,z6]),(0,[z46,z8,z3,z480,z5,z6])],[(0,[z231,z3,z4,z5,z12,z6]),(0,[z1450,z2,z3,z4,z5,z6]),(0,[z1451,z8,z3,z4,z5,z6]),(0,[z887,z2,z3,z4,z147,z6])],[(0,[z8,z308,z3,z4,z5,z6]),(0,[z2,z54,z3,z326,z4,z5]),(0,[z170,z54,z3,z4,z5,z6]),(0,[z1452,z8,z2,z3,z4,z6]),(0,[z8,z44,z100,z4,z5,z6]),(0,[z2,z1453,z3,z4,z5,z6]),(0,[z2,z73,z16,z4,z11,z6]),(0,[z1454,z2,z3,z4,z5,z6]),(0,[z119,z1131,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z1455]),(0,[z19,z1014,z3,z4,z5,z6]),(0,[z254,z3,z16,z4,z5,z6]),(0,[z1456,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1457,z6]),(0,[z1458,z2,z3,z4,z5,z6]),(0,[z1459,z2,z3,z4,z5,z6]),(0,[z1460,z2,z3,z4,z5,z6]),(0,[z2,z1461,z3,z4,z5,z6])],[(0,[z54,z3,z4,z311,z5,z6]),(0,[z8,z724,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1462,z6]),(0,[z2,z135,z16,z4,z5,z6]),(0,[z1463,z2,z3,z4,z5,z6]),(0,[z7,z8,z3,z4,z147,z6]),(0,[z8,z2,z49,z3,z4,z147]),(0,[z8,z2,z51,z3,z4,z723])],[(0,[z658,z54,z3,z4,z5,z6]),(0,[z54,z3,z314,z4,z5,z6]),(0,[z13,z2,z3,z602,z4,z5]),(0,[z45,z1384,z3,z4,z5,z6]),(0,[z45,z2,z100,z4,z5,z6]),(0,[z1464,z2,z3,z4,z5,z6]),(0,[z77,z3,z4,z117,z5,z6]),(0,[z1465,z2,z3,z4,z5,z6])],[(0,[z139,z2,z3,z4,z5,z6]),(0,[z271,z3,z4,z117,z5,z6]),(0,[z54,z3,z4,z5,z6,z318]),(0,[z2,z156,z3,z4,z12,z6]),(0,[z203,z3,z4,z5,z6,z32]),(0,[z178,z3,z4,z291,z5,z6]),(0,[z262,z3,z176,z4,z5,z6]),(0,[z262,z3,z275,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z1387]),(0,[z8,z2,z189,z155,z5,z6]),(0,[z2,z3,z4,z1466,z5,z6])],[(0,[z179,z2,z3,z4,z5,z6]),(0,[z110,z2,z3,z176,z5,z6]),(0,[z1467,z2,z3,z4,z5,z6]),(0,[z8,z2,z73,z4,z782,z6]),(0,[z2,z3,z437,z4,z5,z338])],[(0,[z286,z54,z3,z4,z5,z6]),(0,[z2,z49,z3,z17,z5,z12]),(0,[z262,z3,z990,z4,z5,z6]),(0,[z18,z328,z3,z4,z5,z6]),(0,[z2,z1468,z3,z4,z5,z6]),(0,[z1200,z3,z4,z352,z5,z6]),(0,[z8,z2,z3,z4,z795,z5])],[(0,[z1083,z2,z54,z4,z5,z6]),(0,[z2,z1469,z3,z4,z5,z6]),(0,[z8,z2,z1470,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z1471]),(0,[z8,z2,z3,z4,z5,z1472]),(0,[z1035,z2,z3,z4,z5,z6]),(0,[z7,z8,z381,z4,z5,z6])],[(0,[z31,z54,z49,z3,z4,z5]),(0,[z156,z3,z4,z5,z74,z6]),(0,[z54,z324,z3,z4,z5,z6]),(0,[z2,z3,z4,z1473,z5,z6]),(0,[z8,z2,z3,z4,z323,z39]),(0,[z8,z3,z4,z5,z487,z336])],[(0,[z54,z3,z326,z4,z5,z6]),(0,[z13,z2,z889,z4,z5,z6]),(0,[z8,z2,z3,z4,z743,z6]),(0,[z19,z2,z3,z502,z5,z6]),(0,[z1474,z8,z3,z4,z5,z6]),(0,[z8,z2,z410,z4,z5,z158]),(0,[z2,z1475,z3,z4,z5,z6])]],
   [[(1,[z54,z100,z4,z5,z6]),(0,[z2,z1476,z3,z4,z5,z6]),(0,[z203,z3,z4,z5,z6,z109]),(0,[z2,z3,z437,z4,z5,z12]),(0,[z8,z2,z3,z1477,z4,z5]),(0,[z8,z3,z4,z5,z74,z637]),(0,[z8,z2,z3,z4,z5,z1478]),(0,[z46,z457,z3,z30,z5,z6]),(0,[z8,z3,z4,z1479,z5,z6]),(0,[z1135,z2,z3,z4,z5,z6]),(0,[z2,z4,z5,z519,z118,z6]),(0,[z8,z2,z187,z4,z5,z6]),(0,[z1055,z2,z3,z4,z5,z6])],[(0,[z18,z2,z3,z4,z5,z259]),(0,[z8,z2,z1480,z4,z5,z6]),(0,[z132,z154,z16,z4,z5,z6]),(0,[z8,z2,z4,z5,z6,z1481]),(0,[z8,z2,z3,z4,z1482,z6]),(0,[z35,z47,z8,z3,z4,z6]),(0,[z8,z3,z4,z5,z6,z1483])],[(0,[z849,z8,z2,z3,z4,z5]),(0,[z2,z3,z4,z1484,z5,z6]),(0,[z75,z341,z3,z4,z5,z6])],[(0,[z156,z54,z3,z4,z117,z6]),(0,[z199,z54,z3,z4,z5,z6]),(0,[z2,z1485,z3,z4,z5,z6]),(0,[z13,z2,z3,z4,z5,z388]),(0,[z2,z3,z4,z1486,z5,z6]),(0,[z8,z2,z3,z1487,z4,z5]),(0,[z2,z989,z3,z4,z5,z6])],[(0,[z13,z2,z3,z4,z50,z39]),(0,[z196,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1488]),(0,[z132,z8,z154,z4,z5,z6]),(0,[z1489,z2,z3,z4,z5,z6]),(0,[z256,z2,z73,z4,z11,z6])],[(0,[z2,z54,z70,z93,z5,z6]),(0,[z13,z240,z3,z4,z5,z6]),(0,[z8,z1490,z3,z4,z5,z6]),(0,[z263,z341,z3,z4,z5,z6]),(0,[z1491,z2,z3,z4,z5,z6]),(0,[z45,z2,z126,z3,z4,z6]),(0,[z1492,z2,z3,z4,z5,z6]),(0,[z179,z2,z171,z4,z14,z6])],[(0,[z2,z3,z4,z12,z188,z6]),(0,[z2,z37,z4,z5,z12,z158]),(0,[z8,z1493,z3,z4,z5,z6]),(0,[z21,z328,z3,z4,z5,z102]),(0,[z1494,z2,z3,z4,z5,z6]),(0,[z1495,z2,z3,z4,z5,z6]),(0,[z8,z2,z381,z4,z261,z6])],[(0,[z54,z3,z4,z5,z6,z336]),(0,[z2,z3,z4,z5,z1496,z6]),(0,[z2,z3,z428,z4,z5,z12]),(0,[z2,z3,z4,z5,z6,z762]),(0,[z8,z2,z1497,z4,z5,z6])],[(0,[z13,z2,z3,z4,z261,z6]),(0,[z1498,z2,z3,z4,z5,z6]),(0,[z203,z3,z320,z4,z5,z6]),(0,[z8,z2,z73,z4,z600,z6]),(0,[z2,z126,z1120,z3,z4,z6]),(0,[z8,z2,z73,z4,z576,z6]),(0,[z8,z2,z3,z15,z4,z147])],[(0,[z560,z54,z3,z4,z5,z6]),(0,[z210,z2,z3,z4,z5,z6]),(0,[z3,z16,z4,z5,z6,z882]),(0,[z82,z3,z4,z5,z12,z74]),(0,[z2,z3,z4,z5,z12,z487])],[(0,[z35,z13,z2,z3,z6,z48]),(0,[z13,z185,z3,z4,z5,z6]),(0,[z1499,z2,z3,z4,z5,z6]),(0,[z2,z3,z1500,z4,z5,z6]),(0,[z1501,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1502,z6]),(0,[z8,z2,z126,z4,z14,z6])],[(0,[z54,z3,z4,z340,z5,z6]),(0,[z2,z3,z4,z1503,z5,z6]),(0,[z8,z2,z4,z5,z6,z1504]),(0,[z8,z2,z4,z5,z6,z284]),(0,[z1505,z2,z3,z4,z5,z6])],[(0,[z132,z54,z150,z4,z5,z6]),(0,[z3,z320,z4,z117,z5,z6]),(0,[z13,z508,z3,z4,z5,z6]),(0,[z2,z703,z3,z4,z12,z6]),(0,[z19,z2,z3,z4,z5,z533]),(0,[z1506,z2,z3,z4,z5,z6]),(0,[z45,z1430,z3,z4,z5,z6]),(0,[z45,z138,z3,z4,z5,z6]),(0,[z1507,z2,z3,z4,z5,z6]),(0,[z96,z77,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1508]),(0,[z2,z3,z4,z5,z6,z1509])],[(0,[z13,z2,z37,z4,z5,z158]),(0,[z8,z2,z3,z4,z5,z921])],[(0,[z19,z341,z3,z4,z5,z6]),(0,[z2,z51,z3,z4,z287,z6]),(0,[z113,z2,z3,z4,z287,z6]),(0,[z1510,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z176,z36,z6])],[(0,[z54,z3,z4,z347,z5,z6]),(0,[z1511,z2,z3,z4,z5,z6]),(0,[z132,z8,z578,z4,z5,z6]),(0,[z31,z77,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1512,z6]),(0,[z8,z138,z3,z15,z4,z5])]],
   [[(0,[z2,z3,z4,z5,z6,z1513]),(0,[z13,z518,z3,z4,z5,z6]),(0,[z13,z2,z249,z4,z5,z6]),(0,[z8,z1514,z3,z4,z5,z6]),(0,[z810,z2,z3,z4,z5,z6]),(0,[z8,z2,z49,z3,z692,z5]),(0,[z2,z1515,z3,z4,z5,z6])],[(0,[z8,z714,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1516,z6]),(0,[z110,z2,z3,z4,z5,z6])],[(0,[z45,z149,z150,z4,z5,z6]),(0,[z45,z2,z3,z4,z5,z151]),(0,[z8,z2,z3,z4,z1517,z6])],[(0,[z54,z3,z4,z5,z74,z6]),(0,[z2,z54,z3,z80,z5,z148]),(0,[z1437,z2,z3,z4,z5,z6]),(0,[z179,z722,z3,z4,z5,z6]),(0,[z518,z1295,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z76,z6]),(0,[z105,z2,z54,z3,z4,z6]),(0,[z194,z2,z3,z4,z12,z6]),(0,[z2,z77,z3,z4,z5,z6]),(0,[z63,z203,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z228]),(0,[z2,z3,z4,z1518,z5,z6]),(0,[z110,z2,z3,z5,z6,z163]),(0,[z262,z3,z4,z5,z6,z39]),(0,[z8,z2,z3,z4,z5,z1519])],[(0,[z13,z2,z3,z4,z1084,z6]),(0,[z8,z2,z3,z4,z1520,z6]),(0,[z105,z8,z125,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z1521]),(0,[z2,z1522,z3,z4,z5,z6]),(0,[z8,z138,z51,z3,z15,z4])],[(0,[z31,z3,z4,z5,z91,z6]),(0,[z2,z3,z1523,z4,z5,z6]),(0,[z1524,z2,z3,z4,z5,z6]),(0,[z52,z96,z3,z71,z5,z6])],[(0,[z2,z3,z4,z1525,z5,z6]),(0,[z2,z16,z4,z5,z118,z6]),(0,[z45,z2,z4,z5,z118,z6]),(0,[z2,z1526,z3,z4,z5,z6]),(0,[z1527,z2,z3,z4,z5,z6]),(0,[z335,z3,z4,z5,z6,z318])],[(0,[z54,z3,z4,z354,z5,z6]),(0,[z2,z1095,z3,z4,z5,z6]),(0,[z8,z1528,z3,z4,z5,z6]),(0,[z19,z2,z224,z4,z5,z6]),(0,[z1529,z2,z3,z4,z5,z6]),(0,[z8,z2,z1530,z4,z5,z6]),(0,[z212,z1531,z3,z4,z5,z6]),(0,[z3,z4,z5,z6,z338,z336])],[(0,[z2,z3,z87,z4,z5,z6]),(0,[z54,z3,z4,z5,z357,z6]),(0,[z2,z3,z4,z1532,z5,z6])],[(0,[z19,z2,z4,z5,z6,z41]),(0,[z45,z308,z3,z4,z5,z6]),(0,[z1533,z2,z3,z4,z5,z6]),(0,[z8,z82,z3,z4,z5,z223]),(0,[z196,z2,z3,z428,z4,z5])],[(0,[z139,z44,z3,z4,z5,z6]),(0,[z46,z105,z8,z3,z4,z6]),(0,[z2,z1534,z3,z4,z5,z6])],[(0,[z2,z3,z4,z1535,z5,z6]),(0,[z46,z203,z3,z4,z5,z6]),(0,[z45,z724,z3,z4,z5,z6]),(0,[z263,z2,z3,z363,z5,z6]),(0,[z3,z4,z5,z6,z1415,z318]),(0,[z225,z2,z3,z4,z261,z6])],[(0,[z167,z203,z3,z4,z5,z6]),(0,[z212,z3,z4,z5,z12,z6]),(0,[z1536,z2,z3,z4,z5,z6]),(0,[z8,z125,z3,z4,z117,z151]),(0,[z8,z2,z3,z4,z1537,z6]),(0,[z2,z1538,z3,z4,z5,z6])],[(0,[z8,z2,z3,z1539,z4,z5]),(0,[z2,z171,z16,z4,z14,z6]),(0,[z2,z402,z4,z5,z285,z6]),(0,[z8,z2,z3,z1540,z4,z5]),(0,[z0,z8,z2,z4,z5,z109])],[(0,[z2,z3,z4,z5,z12,z388]),(0,[z1541,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1542]),(0,[z1053,z70,z3,z4,z5,z6]),(0,[z2,z3,z4,z1543,z5,z6]),(0,[z435,z2,z135,z4,z5,z6])]],
   [[(0,[z96,z156,z3,z4,z5,z6]),(0,[z2,z3,z235,z4,z5,z12]),(0,[z424,z96,z3,z4,z5,z6])],[(0,[z370,z54,z3,z4,z5,z6]),(0,[z2,z3,z4,z1544,z5,z6]),(0,[z8,z2,z3,z4,z5,z1545]),(0,[z2,z3,z1546,z4,z5,z6]),(0,[z8,z2,z3,z602,z4,z33])],[(0,[z2,z54,z3,z235,z4,z5]),(0,[z19,z525,z3,z4,z5,z6]),(0,[z203,z203,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z585,z6]),(0,[z46,z8,z38,z4,z5,z6])],[(0,[z400,z54,z3,z4,z5,z6]),(0,[z54,z372,z3,z4,z5,z6]),(0,[z2,z182,z3,z16,z5,z6]),(0,[z19,z2,z1254,z4,z5,z6]),(0,[z1547,z2,z3,z4,z5,z6]),(0,[z2,z3,z1548,z4,z5,z6]),(0,[z8,z1549,z3,z4,z5,z6]),(0,[z254,z8,z3,z4,z5,z6]),(0,[z8,z3,z428,z4,z434,z5])],[(0,[z246,z2,z3,z4,z5,z6]),(0,[z13,z2,z49,z3,z17,z5]),(0,[z96,z3,z71,z5,z12,z6]),(0,[z45,z2,z187,z4,z5,z6]),(0,[z8,z149,z830,z4,z5,z6]),(0,[z8,z2,z3,z816,z5,z6])],[(0,[z0,z203,z3,z4,z5,z6]),(0,[z21,z2,z3,z4,z5,z25]),(0,[z2,z3,z4,z64,z12,z6]),(0,[z45,z2,z1480,z4,z5,z6]),(0,[z342,z3,z4,z5,z74,z6]),(0,[z2,z3,z1550,z4,z5,z6])],[(0,[z2,z3,z4,z5,z1551,z6]),(0,[z45,z262,z3,z4,z12,z6]),(0,[z196,z3,z4,z434,z5,z6])],[(0,[z96,z54,z3,z4,z5,z6]),(0,[z203,z62,z3,z4,z5,z6]),(0,[z2,z3,z602,z16,z4,z5]),(0,[z8,z2,z1048,z4,z5,z6]),(0,[z31,z262,z3,z4,z5,z6]),(0,[z2,z3,z4,z252,z29,z6]),(0,[z2,z3,z4,z5,z1552,z6]),(0,[z196,z2,z3,z4,z33,z6]),(0,[z2,z1553,z3,z4,z5,z6])],[(0,[z2,z156,z3,z4,z5,z6]),(0,[z2,z3,z4,z141,z5,z168]),(0,[z1554,z2,z3,z4,z5,z6]),(0,[z1555,z2,z3,z4,z5,z6]),(0,[z1556,z8,z3,z4,z5,z6]),(0,[z2,z751,z3,z4,z5,z6]),(0,[z1557,z2,z3,z4,z5,z6]),(0,[z1558,z2,z3,z4,z5,z6])],[(0,[z203,z3,z71,z4,z5,z6]),(0,[z8,z2,z830,z4,z5,z6]),(0,[z1559,z2,z3,z4,z5,z6]),(0,[z139,z125,z3,z4,z117,z6])],[(0,[z2,z708,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z129]),(0,[z8,z2,z3,z4,z5,z1560]),(0,[z2,z3,z4,z1561,z5,z6]),(0,[z1562,z2,z3,z4,z5,z6]),(0,[z46,z8,z3,z1006,z5,z6]),(0,[z8,z2,z381,z49,z4,z5])],[(0,[z2,z3,z1563,z4,z5,z6]),(0,[z262,z3,z16,z4,z5,z6]),(0,[z2,z3,z16,z5,z6,z450]),(0,[z7,z1558,z3,z4,z5,z6])],[(0,[z2,z3,z16,z4,z5,z533]),(1,[z2,z3,z4,z747,z6]),(0,[z132,z8,z588,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1564]),(0,[z8,z2,z3,z1565,z4,z5]),(0,[z8,z778,z3,z4,z5,z6])],[(0,[z13,z2,z3,z4,z985,z6]),(0,[z2,z3,z4,z5,z1321,z6]),(0,[z19,z2,z3,z549,z5,z6]),(0,[z8,z2,z3,z235,z4,z5]),(0,[z8,z2,z166,z15,z4,z5])],[(0,[z54,z3,z4,z396,z5,z6]),(0,[z525,z3,z4,z5,z12,z6])],[(0,[z2,z54,z3,z4,z5,z6]),(0,[z2,z156,z3,z4,z66,z6]),(0,[z1127,z2,z3,z4,z5,z6]),(0,[z13,z2,z135,z4,z5,z6]),(0,[z2,z3,z80,z5,z12,z148]),(0,[z1566,z2,z3,z4,z5,z6]),(0,[z45,z2,z4,z5,z6,z284]),(0,[z2,z1567,z3,z4,z5,z6])]],
   [[(0,[z8,z262,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z762]),(0,[z540,z8,z3,z30,z5,z6])],[(0,[z8,z2,z1413,z3,z4,z5]),(0,[z19,z2,z3,z83,z4,z5]),(0,[z2,z3,z4,z1568,z5,z6]),(0,[z31,z246,z3,z4,z5,z32]),(0,[z1511,z3,z4,z434,z5,z6])],[(0,[z2,z3,z4,z12,z389,z6]),(0,[z0,z45,z2,z4,z5,z109]),(0,[z45,z2,z3,z176,z36,z6]),(0,[z2,z3,z4,z5,z6,z1569])],[(0,[z2,z3,z4,z291,z5,z6]),(0,[z113,z2,z3,z4,z76,z6]),(0,[z112,z3,z320,z4,z5,z6]),(0,[z1570,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z12,z319]),(0,[z262,z3,z80,z4,z5,z6]),(0,[z2,z3,z1571,z4,z5,z6]),(0,[z2,z1572,z3,z4,z5,z6])],[(0,[z19,z2,z3,z4,z5,z1279]),(0,[z1573,z262,z3,z4,z5,z6]),(0,[z262,z3,z4,z363,z5,z6]),(0,[z8,z3,z4,z5,z6,z137]),(0,[z8,z2,z187,z4,z5,z319]),(0,[z8,z2,z1574,z4,z5,z6])],[(0,[z54,z100,z3,z4,z5,z6]),(0,[z2,z54,z3,z4,z5,z1575]),(0,[z405,z54,z3,z4,z5,z6]),(0,[z226,z44,z3,z4,z5,z6]),(0,[z203,z3,z232,z4,z5,z6]),(0,[z19,z7,z3,z4,z5,z6]),(0,[z254,z3,z4,z5,z12,z6]),(0,[z3,z4,z5,z12,z6,z1344]),(0,[z8,z2,z1576,z4,z5,z6]),(0,[z2,z3,z83,z4,z165,z5])],[(0,[z8,z2,z3,z4,z874,z6]),(0,[z1577,z2,z3,z4,z5,z6]),(0,[z1578,z8,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z1579])],[(0,[z19,z2,z3,z4,z147,z6]),(0,[z19,z119,z3,z4,z5,z6]),(0,[z0,z8,z2,z4,z5,z767]),(0,[z8,z2,z3,z795,z5,z148])],[(0,[z8,z879,z3,z4,z5,z6]),(0,[z46,z8,z100,z4,z5,z6]),(0,[z8,z3,z326,z71,z4,z5]),(0,[z1580,z2,z3,z4,z5,z6]),(0,[z1581,z2,z3,z4,z5,z6]),(0,[z2,z1582,z3,z4,z5,z6]),(0,[z1583,z2,z3,z4,z5,z6]),(0,[z35,z8,z206,z3,z6,z48]),(0,[z8,z2,z3,z6,z1130,z48]),(0,[z8,z744,z3,z4,z5,z6])],[(0,[z2,z156,z3,z176,z4,z6]),(0,[z31,z8,z3,z556,z4,z5]),(0,[z2,z3,z4,z5,z1584,z6])],[(0,[z1585,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1586])],[(1,[z105,z54,z3,z4,z6]),(0,[z2,z3,z4,z165,z5,z6]),(0,[z167,z2,z3,z4,z287,z6]),(0,[z110,z2,z3,z5,z6,z48]),(0,[z2,z1587,z3,z4,z5,z6]),(0,[z459,z2,z3,z176,z36,z6])],[(0,[z19,z2,z381,z4,z5,z6]),(0,[z1588,z8,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1589,z6])],[(0,[z132,z54,z93,z4,z5,z6])],[(0,[z54,z3,z4,z5,z6,z415]),(0,[z13,z2,z73,z4,z11,z6]),(0,[z278,z150,z3,z4,z5,z6]),(0,[z8,z125,z3,z4,z104,z6]),(0,[z2,z3,z1590,z4,z5,z6]),(0,[z3,z4,z1429,z434,z5,z6])],[(0,[z3,z16,z4,z352,z5,z6]),(0,[z2,z3,z1591,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1592]),(0,[z106,z1053,z3,z4,z5,z6])]],
   [[(0,[z328,z54,z3,z4,z5,z6]),(0,[z54,z3,z4,z5,z417,z6]),(0,[z149,z150,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z1593,z6]),(0,[z293,z1257,z3,z4,z5,z6])],[(0,[z35,z57,z54,z3,z4,z6]),(0,[z31,z3,z320,z4,z5,z6]),(0,[z322,z54,z3,z4,z5,z6]),(0,[z2,z1594,z3,z4,z5,z6]),(0,[z713,z171,z3,z4,z5,z6])],[(0,[z262,z70,z3,z4,z5,z6]),(0,[z2,z3,z602,z4,z84,z5]),(0,[z2,z1595,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1596,z6]),(0,[z778,z3,z4,z50,z5,z6])],[(0,[z2,z54,z3,z437,z4,z5]),(0,[z254,z13,z3,z4,z5,z6]),(0,[z8,z2,z3,z326,z4,z5]),(0,[z1597,z2,z3,z4,z5,z6]),(0,[z8,z125,z206,z3,z4,z6])],[(0,[z3,z4,z5,z91,z74,z6]),(0,[z2,z54,z3,z428,z4,z5]),(0,[z2,z1598,z3,z4,z5,z6]),(0,[z246,z44,z3,z4,z5,z6]),(0,[z57,z3,z16,z4,z66,z6]),(0,[z8,z2,z3,z1599,z4,z5]),(0,[z57,z111,z3,z4,z66,z6]),(0,[z1600,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z1601,z6]),(0,[z2,z3,z87,z30,z5,z6]),(0,[z2,z1602,z3,z4,z5,z6]),(0,[z46,z3,z4,z5,z417,z6]),(0,[z1603,z2,z3,z4,z5,z6]),(0,[z2,z1604,z3,z4,z5,z6]),(0,[z8,z518,z3,z83,z4,z5])],[(0,[z2,z166,z16,z4,z5,z6]),(0,[z2,z171,z4,z12,z14,z6])],[(0,[z478,z54,z3,z30,z5,z6]),(0,[z2,z54,z189,z34,z5,z6]),(0,[z262,z150,z3,z4,z5,z6]),(0,[z18,z2,z3,z4,z5,z95]),(0,[z8,z3,z4,z5,z6,z318])],[(0,[z45,z2,z3,z4,z553,z6]),(0,[z203,z3,z4,z5,z14,z6]),(0,[z0,z2,z16,z4,z5,z109]),(0,[z1605,z8,z3,z4,z5,z6])],[(0,[z263,z724,z3,z4,z5,z6]),(0,[z2,z242,z3,z4,z5,z102]),(0,[z2,z3,z4,z1606,z5,z6]),(0,[z8,z2,z3,z4,z5,z1607]),(0,[z8,z2,z3,z4,z1608,z6]),(0,[z1609,z2,z3,z4,z5,z6]),(0,[z8,z2,z171,z4,z782,z6]),(0,[z8,z2,z437,z4,z5,z41]),(0,[z2,z1610,z3,z4,z5,z6])],[],[(0,[z132,z156,z3,z4,z5,z6]),(0,[z335,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z1611,z5,z6]),(0,[z8,z2,z793,z4,z5,z6])],[(0,[z341,z3,z4,z5,z12,z6]),(0,[z8,z977,z3,z4,z5,z6]),(0,[z1612,z2,z3,z4,z5,z6])],[(0,[z13,z2,z3,z4,z5,z533]),(0,[z8,z1613,z3,z4,z5,z6]),(0,[z19,z1328,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1614,z6]),(0,[z2,z3,z4,z1615,z5,z6]),(0,[z2,z3,z4,z5,z1616,z6]),(0,[z8,z518,z73,z4,z5,z6]),(0,[z0,z8,z2,z4,z376,z5])],[(0,[z2,z3,z4,z33,z12,z6])]],
   [[(0,[z271,z150,z3,z4,z5,z6]),(0,[z2,z3,z4,z302,z12,z6]),(0,[z262,z171,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1617,z6]),(0,[z286,z2,z3,z326,z4,z5]),(0,[z1618,z8,z3,z4,z5,z6])],[(0,[z31,z54,z3,z15,z4,z5]),(0,[z31,z54,z3,z4,z5,z32]),(0,[z54,z3,z4,z434,z5,z6]),(0,[z8,z2,z1213,z4,z5,z6]),(0,[z1619,z203,z3,z4,z5,z6]),(0,[z8,z1620,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1621]),(0,[z45,z2,z3,z235,z4,z5])],[(0,[z2,z54,z3,z4,z33,z6]),(0,[z8,z1622,z3,z4,z5,z6]),(0,[z1623,z8,z3,z4,z5,z6]),(0,[z132,z8,z116,z4,z5,z6]),(0,[z8,z2,z100,z169,z4,z5]),(0,[z8,z1624,z3,z4,z5,z6]),(0,[z8,z2,z166,z51,z15,z4])],[(0,[z1625,z2,z3,z4,z5,z6]),(0,[z327,z54,z3,z4,z5,z6]),(0,[z1588,z3,z16,z4,z5,z6]),(0,[z57,z424,z3,z4,z5,z6]),(0,[z8,z2,z189,z34,z5,z6]),(0,[z8,z2,z70,z93,z5,z6]),(0,[z2,z3,z4,z5,z1626,z6])],[(0,[z96,z54,z3,z30,z5,z6]),(0,[z2,z1627,z3,z4,z5,z6]),(0,[z13,z2,z3,z4,z1214,z6]),(0,[z203,z3,z4,z34,z5,z6]),(0,[z2,z3,z4,z1628,z5,z6]),(0,[z45,z262,z3,z4,z5,z6]),(0,[z35,z47,z8,z3,z6,z48])],[(0,[z105,z54,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1149]),(0,[z8,z1049,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z336])],[(0,[z96,z3,z4,z5,z91,z6]),(0,[z203,z3,z4,z5,z6,z168]),(0,[z8,z2,z940,z4,z5,z6]),(0,[z2,z1629,z3,z4,z5,z6]),(0,[z45,z231,z3,z4,z209,z6])],[(0,[z54,z3,z446,z4,z5,z6]),(0,[z13,z2,z3,z4,z5,z1222]),(0,[z2,z3,z16,z4,z147,z6]),(0,[z1630,z2,z3,z4,z5,z6]),(0,[z8,z2,z189,z126,z34,z6]),(0,[z8,z2,z1631,z4,z5,z6])],[(1,[z54,z3,z235,z4,z5]),(0,[z2,z54,z3,z4,z755,z6]),(0,[z2,z3,z4,z5,z6,z1632]),(0,[z45,z3,z4,z5,z6,z137]),(0,[z8,z2,z93,z5,z6,z260]),(0,[z8,z249,z4,z5,z6,z336])],[(0,[z2,z156,z3,z4,z91,z6]),(0,[z566,z2,z3,z4,z5,z334]),(0,[z566,z2,z3,z4,z5,z168]),(0,[z1633,z2,z3,z4,z5,z6])],[(0,[z13,z2,z224,z4,z5,z6]),(0,[z8,z518,z4,z5,z14,z6]),(0,[z8,z1634,z3,z4,z5,z6])],[(0,[z31,z203,z3,z4,z5,z6]),(0,[z8,z2,z1097,z4,z5,z6]),(0,[z8,z1635,z3,z4,z5,z6]),(0,[z2,z1636,z3,z4,z5,z6])],[(0,[z13,z2,z3,z4,z5,z1229]),(0,[z13,z2,z4,z5,z6,z41]),(0,[z42,z2,z574,z4,z5,z6]),(0,[z82,z203,z3,z4,z5,z6]),(0,[z8,z736,z3,z4,z5,z6]),(0,[z262,z3,z4,z5,z6,z1637]),(0,[z1638,z2,z3,z4,z5,z6]),(0,[z2,z1639,z3,z4,z5,z6]),(0,[z8,z2,z326,z224,z4,z5]),(0,[z8,z1640,z3,z4,z5,z6]),(0,[z2,z1641,z3,z4,z5,z6]),(0,[z47,z3,z4,z5,z6,z338]),(0,[z1642,z2,z3,z4,z5,z6])],[(0,[z19,z2,z38,z4,z5,z6]),(0,[z8,z38,z71,z4,z5,z6]),(0,[z8,z2,z428,z4,z5,z14])],[(0,[z2,z3,z4,z5,z91,z6]),(0,[z328,z3,z24,z4,z5,z6]),(0,[z2,z3,z4,z1643,z5,z6]),(0,[z125,z3,z4,z291,z5,z6]),(0,[z1219,z3,z4,z5,z12,z6]),(0,[z217,z327,z3,z4,z5,z6])],[(0,[z8,z156,z3,z4,z117,z6]),(0,[z2,z3,z98,z4,z579,z6]),(0,[z2,z3,z16,z5,z90,z6]),(0,[z8,z2,z3,z4,z5,z1644]),(0,[z8,z2,z1645,z4,z5,z6]),(0,[z1646,z2,z3,z4,z5,z6]),(0,[z8,z2,z51,z3,z4,z241])]],
   [[(0,[z156,z3,z4,z117,z5,z6]),(0,[z13,z2,z1101,z4,z5,z6]),(0,[z2,z62,z4,z5,z6,z490]),(0,[z8,z2,z1647,z4,z5,z6]),(0,[z31,z8,z3,z4,z5,z765]),(0,[z8,z2,z3,z4,z5,z1648]),(0,[z35,z2,z3,z6,z338,z48])],[(0,[z2,z3,z4,z329,z12,z6]),(0,[z19,z2,z166,z4,z5,z6]),(0,[z8,z2,z1649,z3,z4,z5]),(0,[z1650,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z80,z5,z148])],[(0,[z203,z3,z4,z5,z74,z6]),(0,[z125,z3,z16,z4,z117,z6])],[(0,[z566,z54,z3,z4,z5,z74]),(0,[z8,z2,z1111,z4,z5,z6]),(0,[z2,z3,z4,z12,z356,z6]),(0,[z119,z3,z4,z5,z12,z6]),(0,[z400,z262,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1651]),(0,[z35,z8,z2,z3,z6,z1130])],[(0,[z54,z123,z3,z4,z5,z6]),(0,[z8,z203,z3,z4,z5,z6]),(0,[z13,z525,z3,z4,z5,z6]),(0,[z8,z971,z3,z4,z5,z6]),(0,[z46,z8,z3,z326,z4,z5]),(0,[z212,z8,z3,z602,z4,z5]),(0,[z514,z2,z3,z4,z5,z533])],[(0,[z593,z54,z3,z4,z5,z6]),(0,[z8,z44,z3,z326,z4,z5]),(0,[z203,z3,z4,z5,z102,z6]),(0,[z46,z3,z30,z5,z12,z6]),(0,[z21,z2,z3,z4,z5,z157]),(0,[z1652,z2,z3,z4,z5,z6]),(0,[z132,z8,z4,z5,z153,z6]),(0,[z46,z8,z100,z30,z5,z6]),(0,[z1653,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z11,z6,z300]),(0,[z217,z206,z3,z4,z5,z6])],[(0,[z31,z8,z3,z314,z4,z5]),(0,[z1654,z2,z3,z4,z5,z6])],[(0,[z54,z38,z4,z117,z5,z6]),(0,[z2,z3,z4,z5,z6,z1655]),(0,[z3,z4,z5,z12,z6,z137]),(0,[z96,z262,z3,z4,z5,z6]),(0,[z2,z3,z4,z1656,z5,z6]),(0,[z7,z8,z3,z80,z4,z5]),(0,[z138,z902,z3,z4,z5,z6])],[(0,[z231,z54,z3,z4,z5,z6]),(0,[z132,z13,z154,z4,z5,z6]),(0,[z19,z2,z3,z363,z5,z6]),(0,[z45,z2,z3,z326,z4,z5]),(0,[z8,z2,z3,z4,z5,z1657]),(0,[z1658,z2,z3,z4,z5,z6]),(0,[z1659,z2,z3,z4,z5,z6])],[(0,[z2,z3,z80,z5,z228,z148]),(0,[z8,z2,z3,z4,z147,z39]),(0,[z435,z119,z3,z4,z5,z6])],[(0,[z2,z54,z3,z4,z29,z6]),(0,[z2,z3,z4,z76,z6,z39]),(0,[z42,z2,z62,z4,z5,z6]),(0,[z19,z254,z3,z4,z5,z6]),(0,[z47,z3,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1660]),(0,[z1661,z2,z3,z4,z5,z6]),(0,[z7,z1411,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1124,z6]),(0,[z2,z3,z4,z12,z6,z371]),(0,[z262,z3,z1662,z4,z5,z6]),(0,[z262,z3,z4,z5,z6,z148]),(0,[z18,z2,z3,z4,z5,z168]),(0,[z8,z2,z3,z4,z5,z1663]),(0,[z8,z3,z4,z5,z750,z6]),(0,[z2,z3,z4,z1664,z5,z6]),(0,[z1665,z2,z3,z4,z5,z6]),(0,[z8,z518,z189,z4,z5,z6]),(0,[z8,z2,z3,z80,z5,z666]),(0,[z8,z119,z135,z4,z5,z6])],[(0,[z133,z2,z3,z4,z5,z495]),(0,[z2,z3,z4,z1666,z5,z6]),(0,[z8,z2,z3,z4,z5,z986]),(0,[z45,z3,z4,z5,z6,z318]),(1,[z8,z2,z3,z6,z1130])],[(0,[z2,z3,z1667,z4,z5,z6]),(0,[z2,z3,z4,z5,z12,z1062]),(0,[z45,z1493,z3,z4,z5,z6]),(0,[z8,z2,z1668,z4,z5,z6]),(0,[z2,z3,z4,z5,z1669,z6]),(0,[z736,z3,z176,z4,z5,z6])],[(0,[z194,z54,z3,z4,z117,z6]),(0,[z35,z2,z54,z3,z6,z48]),(0,[z45,z2,z3,z4,z594,z6]),(0,[z2,z3,z4,z5,z6,z1670]),(0,[z57,z3,z4,z12,z66,z6]),(0,[z8,z206,z3,z4,z5,z6]),(0,[z8,z2,z381,z4,z5,z39])],[(1,[z54,z3,z326,z4,z5]),(0,[z2,z262,z3,z4,z5,z6]),(0,[z2,z3,z4,z1671,z5,z6])]],
   [[(0,[z2,z54,z169,z3,z4,z5]),(0,[z2,z3,z4,z1672,z5,z6]),(0,[z286,z203,z3,z4,z5,z6])],[(0,[z54,z467,z3,z4,z5,z6]),(0,[z57,z8,z3,z4,z66,z6]),(0,[z8,z189,z434,z34,z5,z6])],[(0,[z399,z54,z3,z4,z5,z6]),(0,[z2,z16,z4,z5,z6,z284]),(0,[z1673,z2,z3,z4,z5,z6])],[(0,[z2,z278,z3,z4,z5,z6]),(0,[z19,z2,z100,z4,z5,z6]),(0,[z45,z2,z3,z4,z12,z6]),(0,[z8,z2,z3,z4,z5,z1674]),(0,[z2,z1675,z3,z4,z5,z6]),(0,[z2,z3,z1676,z4,z5,z6]),(0,[z1677,z2,z3,z4,z5,z6])],[(0,[z1678,z203,z3,z4,z5,z6]),(0,[z203,z3,z4,z11,z5,z6]),(0,[z217,z2,z3,z4,z5,z6]),(0,[z3,z16,z4,z1109,z5,z6])],[(0,[z54,z3,z4,z117,z5,z6]),(0,[z2,z3,z4,z5,z1679,z6]),(0,[z518,z3,z4,z5,z12,z6]),(0,[z45,z1620,z3,z4,z5,z6]),(0,[z21,z262,z3,z4,z5,z6]),(0,[z21,z2,z3,z4,z5,z762]),(0,[z1680,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z11,z782,z6]),(0,[z435,z138,z3,z4,z5,z6])],[(0,[z2,z3,z71,z87,z5,z6]),(0,[z2,z51,z3,z4,z76,z6]),(0,[z2,z3,z176,z36,z12,z6]),(0,[z2,z3,z4,z147,z12,z6]),(0,[z262,z3,z4,z5,z158,z6]),(0,[z45,z1622,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1681]),(0,[z8,z2,z3,z1682,z4,z5]),(0,[z8,z150,z4,z393,z5,z6]),(0,[z8,z2,z3,z80,z795,z5]),(0,[z8,z2,z3,z4,z1683,z5]),(0,[z2,z166,z88,z4,z5,z6])],[(0,[z2,z224,z16,z4,z5,z6]),(0,[z45,z2,z189,z34,z5,z6]),(0,[z45,z2,z70,z93,z5,z6]),(0,[z8,z2,z1684,z4,z5,z6]),(0,[z1685,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1686]),(0,[z8,z2,z381,z4,z147,z6])],[(0,[z3,z4,z434,z5,z12,z6]),(0,[z1687,z2,z3,z4,z5,z6]),(0,[z229,z2,z3,z4,z50,z39])],[(0,[z13,z2,z3,z4,z147,z6]),(0,[z13,z119,z3,z4,z5,z6]),(0,[z8,z1688,z3,z4,z5,z6]),(0,[z2,z135,z4,z5,z12,z6]),(0,[z45,z3,z4,z5,z6,z336])],[(0,[z2,z3,z1689,z4,z5,z6])],[(0,[z1452,z2,z54,z3,z4,z6]),(0,[z19,z2,z3,z4,z1400,z6]),(0,[z2,z3,z4,z294,z5,z6]),(0,[z2,z70,z93,z5,z12,z6]),(0,[z3,z4,z5,z12,z6,z318]),(0,[z132,z77,z3,z4,z5,z6]),(0,[z8,z2,z169,z3,z4,z5]),(0,[z1690,z2,z3,z4,z5,z6]),(0,[z1691,z2,z3,z4,z5,z6]),(0,[z8,z1692,z3,z4,z5,z6]),(0,[z8,z2,z652,z3,z4,z50])],[(0,[z2,z54,z3,z850,z4,z5]),(0,[z2,z54,z171,z4,z14,z6]),(0,[z2,z54,z3,z4,z5,z487]),(0,[z256,z2,z3,z83,z4,z5]),(0,[z2,z3,z4,z5,z6,z1693]),(1,[z989,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6]),(0,[z120,z54,z3,z4,z5,z6]),(0,[z8,z1029,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1694]),(0,[z8,z2,z3,z4,z1695,z6]),(0,[z8,z2,z3,z4,z5,z1696]),(0,[z1697,z2,z3,z4,z5,z6])],[(0,[z54,z3,z4,z480,z5,z6]),(0,[z2,z478,z3,z320,z5,z6]),(0,[z13,z2,z381,z4,z5,z6]),(0,[z226,z185,z3,z4,z5,z6]),(0,[z8,z2,z1447,z4,z5,z6]),(0,[z262,z37,z3,z4,z5,z6]),(0,[z424,z3,z4,z30,z5,z6]),(0,[z1698,z2,z3,z4,z5,z6])],[(0,[z19,z2,z126,z3,z4,z6]),(0,[z45,z1635,z3,z4,z5,z6]),(0,[z1699,z2,z3,z4,z5,z6])]],
   [[(0,[z341,z3,z4,z5,z287,z6]),(0,[z2,z369,z3,z4,z12,z6]),(0,[z45,z736,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z767]),(0,[z2,z1700,z3,z4,z5,z6])],[(0,[z96,z3,z320,z4,z5,z6]),(0,[z130,z203,z3,z4,z5,z6]),(0,[z203,z3,z4,z117,z5,z6]),(0,[z262,z3,z4,z358,z5,z6]),(0,[z2,z3,z4,z5,z6,z1701]),(0,[z8,z125,z4,z117,z118,z6]),(0,[z2,z1702,z3,z4,z5,z6])],[(0,[z714,z54,z3,z4,z5,z6]),(0,[z132,z3,z4,z5,z91,z6]),(0,[z2,z54,z380,z4,z5,z6]),(0,[z75,z54,z3,z4,z5,z6]),(0,[z0,z13,z2,z4,z5,z109]),(0,[z2,z62,z4,z584,z5,z6]),(0,[z132,z154,z4,z5,z12,z6]),(0,[z2,z3,z1703,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z1575]),(0,[z1704,z2,z3,z4,z5,z6]),(0,[z8,z2,z1181,z4,z5,z6]),(0,[z42,z262,z3,z4,z5,z6]),(0,[z203,z3,z93,z4,z5,z6]),(0,[z203,z3,z4,z17,z5,z6]),(0,[z2,z1705,z3,z4,z5,z6]),(0,[z8,z2,z1706,z4,z5,z6])],[(0,[z19,z2,z3,z4,z1419,z6]),(0,[z3,z4,z5,z6,z981,z200]),(0,[z2,z3,z4,z5,z1707,z6]),(0,[z0,z8,z2,z607,z4,z5]),(0,[z8,z2,z49,z3,z40,z5]),(0,[z217,z2,z380,z4,z5,z6])],[(0,[z8,z1043,z3,z4,z5,z6]),(0,[z1549,z3,z16,z4,z5,z6]),(0,[z977,z3,z4,z5,z12,z6]),(0,[z2,z166,z4,z5,z12,z6]),(0,[z57,z45,z3,z4,z66,z6]),(0,[z45,z2,z3,z80,z5,z148])],[(0,[z19,z138,z3,z4,z5,z6]),(0,[z2,z3,z4,z1708,z5,z6]),(0,[z8,z3,z4,z5,z6,z981]),(0,[z3,z4,z5,z417,z66,z6]),(0,[z8,z2,z189,z409,z5,z6])],[(0,[z54,z489,z3,z4,z5,z6]),(0,[z23,z2,z24,z4,z5,z6]),(0,[z0,z2,z4,z5,z12,z109]),(0,[z2,z1709,z3,z4,z5,z6]),(0,[z1710,z2,z3,z4,z5,z6]),(0,[z8,z2,z171,z4,z14,z6])],[(0,[z233,z54,z3,z4,z5,z6]),(0,[z45,z203,z3,z4,z5,z6]),(0,[z3,z4,z5,z12,z6,z336]),(0,[z1531,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z50,z319]),(0,[z8,z3,z4,z5,z6,z1711])],[(0,[z286,z2,z3,z4,z5,z6]),(0,[z2,z3,z320,z4,z5,z6]),(0,[z2,z184,z3,z4,z5,z6]),(0,[z13,z2,z3,z4,z1318,z6]),(0,[z2,z3,z16,z539,z5,z6]),(0,[z203,z3,z176,z4,z5,z6]),(0,[z2,z3,z4,z5,z307,z6]),(0,[z8,z1441,z3,z4,z5,z6])],[(0,[z2,z1712,z3,z4,z5,z6]),(0,[z57,z8,z3,z4,z664,z6]),(0,[z2,z3,z4,z5,z1713,z6]),(0,[z1714,z2,z3,z4,z5,z6])],[(0,[z35,z2,z156,z3,z4,z6]),(0,[z13,z479,z3,z4,z5,z6]),(0,[z2,z3,z80,z16,z5,z148]),(0,[z2,z3,z4,z147,z6,z228])],[(0,[z271,z8,z3,z30,z5,z6]),(0,[z19,z149,z150,z4,z5,z6]),(0,[z19,z2,z3,z4,z5,z151]),(0,[z2,z977,z3,z4,z5,z6]),(0,[z1715,z2,z3,z4,z5,z6]),(0,[z57,z385,z3,z4,z66,z6]),(0,[z1716,z8,z3,z4,z5,z6])],[(0,[z355,z54,z3,z4,z5,z74]),(0,[z54,z3,z497,z4,z5,z6]),(0,[z221,z262,z3,z4,z5,z6]),(0,[z1678,z2,z3,z4,z5,z6]),(0,[z2,z3,z1539,z4,z5,z12]),(0,[z1717,z2,z3,z4,z5,z6]),(0,[z8,z150,z4,z5,z6,z419]),(0,[z225,z2,z3,z4,z147,z6])],[(0,[z425,z54,z3,z4,z5,z6]),(0,[z1718,z203,z3,z4,z5,z6]),(0,[z469,z2,z3,z4,z12,z6]),(0,[z8,z2,z1719,z4,z5,z6]),(0,[z8,z2,z1720,z3,z4,z5])],[(0,[z1721,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1722,z6]),(0,[z2,z374,z3,z16,z5,z6]),(1,[z8,z2,z816,z5,z6]),(1,[z8,z2,z3,z4,z723])]]]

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
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 925).take 463) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1388).take 266) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1654)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [466, 459, 463, 266] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 73).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 73).take 65).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 138).take 61).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 199).take 68).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 267).take 71).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 338).take 63).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 401).take 73).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc7 : chunkOK 5 ((bkB.flatten.drop 474).take 38).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [73, 65, 61, 68, 71, 63, 73, 38] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_cons pc7 (windowsF_nil pcend))))))))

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

end PEqualNP.Outside.L_meta_84489

theorem PEqualNP.Outside.L_meta_84489 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936922280 * 2 ^ 32 + 3936921736) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936922280 * 2 ^ 32 + 3936921736) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84489.solve