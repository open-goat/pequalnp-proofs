import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88585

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
  Nat.testBit (3937069224 * 2 ^ 32 + 3936878592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x400021c1b5b82b5b#64 ++ 0xdff1ffc3fff87fff#64 : BitVec 128),
   (0x2a06945c5c5b98c5#64 ++ 0x6dde947c7c7f98c7#64 : BitVec 128),
   (0x190b186e8e8de0e8#64 ++ 0x76bf187f8f8fe0f8#64 : BitVec 128),
   (0x073de077f00efd00#64 ++ 0x78dfe07ff00fff00#64 : BitVec 128),
   (0x009fde80000756b6#64 ++ 0x80ffff80000fffff#64 : BitVec 128),
   (0x007fff3b6b600000#64 ++ 0xff1ffffffff00000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [14, 11]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x007fff3b6b600000 0xff1ffffffff00000

def z1 : W := mkw 0x009fde80000756b6 0x80ffff80000fffff

def z2 : W := mkw 0x073de077f00efd00 0x78dfe07ff00fff00

def z3 : W := mkw 0x11994aa28284663a 0x92216b8383806738

def z4 : W := mkw 0x190b186e8e8de0e8 0x76bf187f8f8fe0f8

def z5 : W := mkw 0x2a06945c5c5b98c5 0x6dde947c7c7f98c7

def z6 : W := mkw 0x400021c1b5b82b5b 0xdff1ffc3fff87fff

def z7 : W := mkw 0x007b7f2b2b600000 0x97017f838ff00000

def z8 : W := mkw 0x0000000000000000 0x0000000000000000

def z9 : W := mkw 0x40fffffbffff7fff 0xffffffffffffffff

def z10 : W := mkw 0x280694184c5100c5 0x6d1e947c7c7000c7

def z11 : W := mkw 0x00994a0000044420 0x0000000000000000

def z12 : W := mkw 0x4094e78131321f17 0x8940e78070701f07

def z13 : W := mkw 0x05396023a0046500 0x1001600380006700

def z14 : W := mkw 0x40002181a1a0231a 0x92216b8383806738

def z15 : W := mkw 0x000b1800000540a0 0x00bf1800000fe0f8

def z16 : W := mkw 0x000b182a0a000000 0x761f187f8f800000

def z17 : W := mkw 0x07bffef7f00fffb6 0xf8fffffff00fffff

def z18 : W := mkw 0x1802184c0e8980e8 0x66be187c0f8f80f8

def z19 : W := mkw 0x453961e3b5bc6f5b 0xdff1ffc3fff87fff

def z20 : W := mkw 0x0802104c0c0980c0 0x649e107c0c0f80c0

def z21 : W := mkw 0x3b0f9c7ededff8ed 0x7fff9c7ffffff8ff

def z22 : W := mkw 0x400021c1a5a8235a 0xd6b17bc38f8867f8

def z23 : W := mkw 0x0000004014180841 0x4dd094407c7818c7

def z24 : W := mkw 0x6a06b5ddfdfbbbdf 0xffffffffffffffff

def z25 : W := mkw 0x408021c1b5bf7fff 0xdff1ffc3ffffffff

def z26 : W := mkw 0x194b1f6e8fede0e8 0xf7bf1fff8fffe0f8

def z27 : W := mkw 0x0094c68000021616 0x8040e78000001f07

def z28 : W := mkw 0x18821e880e8102fe 0x86201f800f8000ff

def z29 : W := mkw 0x00bffeb3600756b6 0xf8fffffff00fffff

def z30 : W := mkw 0x0000200120000000 0x5811e043f0000000

def z31 : W := mkw 0x199b5aee8e8de6fa 0xf6bf7bff8f8fe7f8

def z32 : W := mkw 0x007fff3b6b600000 0xb20f6bbf83800000

def z33 : W := mkw 0x190b182e8a85e0a8 0x322f083f8387e038

def z34 : W := mkw 0x00400b0003200000 0x82000b8003800000

def z35 : W := mkw 0x0009000000044000 0x009f0000000fe000

def z36 : W := mkw 0x0634e01170021d00 0x0840e00070001f00

def z37 : W := mkw 0x180218080e8100e8 0x062018000f8000f8

def z38 : W := mkw 0x00ffffbb6b6756b6 0xffffffffffffffff

def z39 : W := mkw 0x0000210121200000 0xdf11ffc3fff00000

def z40 : W := mkw 0x407ffffbfff82b5b 0xfffffffffff87fff

def z41 : W := mkw 0x1902186e8e89a0e8 0x7620187f8f8000f8

def z42 : W := mkw 0x2a8000c4141fdef7 0x00e00000000fffff

def z43 : W := mkw 0x473de177f5befd49 0x7fdfe07fffffff00

def z44 : W := mkw 0x063de03370021d00 0x785fe07ff0001f00

def z45 : W := mkw 0x073de0f7f00eff12 0xf8fffffff00fffff

def z46 : W := mkw 0x0096de80000316b6 0x8060ff8000001fff

def z47 : W := mkw 0x1f000044948ffde8 0x00e00000000ffff8

def z48 : W := mkw 0x4000018001300213 0x8100078000700007

def z49 : W := mkw 0x073dc0364006d400 0x200e003c00078000

def z50 : W := mkw 0x4000018005b0025b 0x87201f800ff000ff

def z51 : W := mkw 0x030d8076d00ef800 0x78df807ff00ff800

def z52 : W := mkw 0x0080008000021616 0x0040000000001f07

def z53 : W := mkw 0x073ffe77f00efd00 0xf8dffffff00fff00

def z54 : W := mkw 0x007fde3a4a400000 0x200e003c00000000

def z55 : W := mkw 0x6a9fffddfdffffff 0xffffffffffffffff

def z56 : W := mkw 0x2b0f947edc5ff8c5 0x7ddf947ffc7ff8c7

def z57 : W := mkw 0x190b182e0a05c0a0 0x200e003c00078000

def z58 : W := mkw 0x4000218121200312 0x8000638000000700

def z59 : W := mkw 0x009fde00000754a4 0x00bf1800000fe0f8

def z60 : W := mkw 0x0002140808400000 0x050014000c700000

def z61 : W := mkw 0x0000004014180841 0x4d0000407c700000

def z62 : W := mkw 0x000f9c00000750a4 0x00ff9c00000ff8ff

def z63 : W := mkw 0x2a3ff47f7c5b98c5 0x7ddff47ffc7f98c7

def z64 : W := mkw 0x400000c094982b5b 0x00e0000000087fff

def z65 : W := mkw 0x007fff1161600000 0x891fff8070700000

def z66 : W := mkw 0x010900260004c000 0x200e003c00078000

def z67 : W := mkw 0x180218488e8920e8 0x56b118438f8860f8

def z68 : W := mkw 0x3b00007eded8a849 0x7f00007ffff00000

def z69 : W := mkw 0x409fff8131375fb7 0x89ffff80707fffff

def z70 : W := mkw 0x3b06945cdcdff8ed 0x6dfe947c7c7ff8ff

def z71 : W := mkw 0x199fdeee8e8ff6fe 0xf6ffffff8f8fffff

def z72 : W := mkw 0x4000018001a0021a 0x82200b8003800038

def z73 : W := mkw 0x0060213b6b600000 0x7f00007ffff00000

def z74 : W := mkw 0x007fff3b6b6540a0 0xffbfffffffffe0f8

def z75 : W := mkw 0x280214080c5100c5 0x050014000c7000c7

def z76 : W := mkw 0x390b1c6e8edde0ed 0x77bf1c7f8fffe0ff

def z77 : W := mkw 0x190b186e8a0de0a0 0x709f007f800fe000

def z78 : W := mkw 0x00421f080b600000 0x87001f800ff00000

def z79 : W := mkw 0x190f9c7ececde0e8 0x7fbf9c7fffffe0f8

def z80 : W := mkw 0x3f3ffc7ffedffded 0x7ffffc7fffffffff

def z81 : W := mkw 0x007ffe3b6a400000 0x781fe07ff0000000

def z82 : W := mkw 0x680215880df102df 0x87201f800ff000ff

def z83 : W := mkw 0x00800080000756b6 0x00e00000000fffff

def z84 : W := mkw 0x0074e71161600000 0x8900e78070700000

def z85 : W := mkw 0x19000044848de0e8 0x00a00000000fe0f8

def z86 : W := mkw 0x5f3ff9ffffbffffb 0xffffffffffffffff

def z87 : W := mkw 0x00821e80000102b6 0x80201f80000000ff

def z88 : W := mkw 0x0000008000000212 0x80216b8000006738

def z89 : W := mkw 0x0000008000000212 0x80f1ff8000087fff

def z90 : W := mkw 0x2a00005c5c588841 0x6d00007c7c700000

def z91 : W := mkw 0x0000210121200000 0x8900e78070700000

def z92 : W := mkw 0x00423f092b600000 0xdf11ffc3fff00000

def z93 : W := mkw 0x2a06b55d7d7b98c5 0xffdfffffffff98c7

def z94 : W := mkw 0x47bffff7f5bfffff 0xffffffffffffffff

def z95 : W := mkw 0x1109082282846028 0x1221080383806038

def z96 : W := mkw 0x073de0376006d400 0x781fe07ff0078000

def z97 : W := mkw 0x001dc08000065612 0x80ffff80000fffff

def z98 : W := mkw 0x197fff7fefede0e8 0xffbfffffffffe0f8

def z99 : W := mkw 0x0006940000031084 0x00de9400000f98c7

def z100 : W := mkw 0x0000004080082000 0x5091004380086000

def z101 : W := mkw 0x02048054541a9841 0x6dde947c7c7f98c7

def z102 : W := mkw 0x473de1f7f5beff5b 0xffffffffffffffff

def z103 : W := mkw 0x073de077f008a900 0x781fe07ff0000000

def z104 : W := mkw 0x003de03360000000 0x781fe07ff0000000

def z105 : W := mkw 0x0006941848400000 0x6d1e947c7c700000

def z106 : W := mkw 0x009fff81212756b6 0xdfffffc3ffffffff

def z107 : W := mkw 0x001dc00000065400 0x00dfe000000fff00

def z108 : W := mkw 0x02048054500a9800 0x68de807c700f9800

def z109 : W := mkw 0x009fde00000754a4 0x000e000000078000

def z110 : W := mkw 0x00ffff3b6b6754a4 0xff1ffffffff78000

def z111 : W := mkw 0x173de877f28efd28 0x7affe87ff38fff38

def z112 : W := mkw 0x190b186e9e9de8e9 0x7fff9c7ffffff8ff

def z113 : W := mkw 0x07002045b00efd00 0x58d1e043f00fff00

def z114 : W := mkw 0x01090066800ce000 0x709f007f800fe000

def z115 : W := mkw 0x0000004010080800 0x48d0804070081800

def z116 : W := mkw 0x073de033f0067d00 0x1841e003f0007f00

def z117 : W := mkw 0x07fffffffb6fffb6 0xffffffffffffffff

def z118 : W := mkw 0x400021c1b5b82b5b 0x92e16b8383887fff

def z119 : W := mkw 0x00796b2323200000 0x92016b8383800000

def z120 : W := mkw 0x00002041b0082900 0x58d1e043f0087f00

def z121 : W := mkw 0x2a06941c48439084 0x200e003c00078000

def z122 : W := mkw 0x00800080000756b6 0x80f1ff80000fffff

def z123 : W := mkw 0x2a02145c5c5988c5 0x6d00147c7c7000c7

def z124 : W := mkw 0x00021800000100a0 0x00201800000000f8

def z125 : W := mkw 0x00f96ba323244632 0x92216b8383806738

def z126 : W := mkw 0x0000000080802008 0x1221080383806038

def z127 : W := mkw 0x4000218131300b13 0x8940e78070701f07

def z128 : W := mkw 0x6a7ffffffffbbbdf 0xffffffffffffffff

def z129 : W := mkw 0x07bde6f7f00eff16 0xf8dfe7fff00fff07

def z130 : W := mkw 0x590021efbfb8ab5b 0xfff1fffffff87fff

def z131 : W := mkw 0x007fff3b6b600000 0xa90ee7bc70700000

def z132 : W := mkw 0x0066b53b6b600000 0x7f1e947ffff00000

def z133 : W := mkw 0x0006948000031296 0x80ffff80000fffff

def z134 : W := mkw 0x077de777f16efd00 0xf9dfe7fff07fff00

def z135 : W := mkw 0x6a0021c5b5bbbbdf 0xdff1ffc3ffffffff

def z136 : W := mkw 0x1909086e8e8ce068 0x7621087f8f806038

def z137 : W := mkw 0x190b186e8e8de0e8 0x760e007f8f878000

def z138 : W := mkw 0x4000218135b00b5b 0x8f60ff807ff01fff

def z139 : W := mkw 0x1f3ff87ffe8ffde8 0x7efff87fff8ffff8

def z140 : W := mkw 0x007de73361600000 0xf91fe7fff0700000

def z141 : W := mkw 0x077fff7ffb6efd00 0xffdfffffffffff00

def z142 : W := mkw 0x07bfde364007d4a4 0x200e003c00078000

def z143 : W := mkw 0x590b39efbfbdebfb 0xffffffffffffffff

def z144 : W := mkw 0x400000c094982b5b 0x56f118438f887fff

def z145 : W := mkw 0x4634e19171321f13 0x8940e78070701f07

def z146 : W := mkw 0x0802104c8c89a0c8 0x76bf187f8f8fe0f8

def z147 : W := mkw 0x001fde0000000000 0x801fff8000000000

def z148 : W := mkw 0x00800080000102b6 0x00200000000000ff

def z149 : W := mkw 0x2a000044141b98c5 0x00c00000000f98c7

def z150 : W := mkw 0x2a7fff7f7f7b98c5 0xffdfffffffff98c7

def z151 : W := mkw 0x0094c68000021616 0x80f1ff8000087fff

def z152 : W := mkw 0x0060003a4a400000 0x2000003c00000000

def z153 : W := mkw 0x0634e055700a9d00 0x68dee07c700f9f00

def z154 : W := mkw 0x00194a0000000000 0x80016b8000000000

def z155 : W := mkw 0x07000044900efd00 0x00c00000000fff00

def z156 : W := mkw 0x2a9fde1c4847d4a4 0x200e003c00078000

def z157 : W := mkw 0x2a06945c4c4b90c4 0x649e107c0c0f80c0

def z158 : W := mkw 0x18421f080fe100e8 0x87201f800ff000f8

def z159 : W := mkw 0x07090066900efd00 0x70df007f800fff00

def z160 : W := mkw 0x007fff3b6b631084 0xffdfffffffff98c7

def z161 : W := mkw 0x19090866868de0e8 0x12a10803838fe0f8

def z162 : W := mkw 0x00ffffbb6b644632 0xff3ffffffff06738

def z163 : W := mkw 0x0802100c08018080 0x200e003c00078000

def z164 : W := mkw 0x053de033e0046500 0x781fe07ff0006700

def z165 : W := mkw 0x00ffde3a4a4754a4 0x200e003c00078000

def z166 : W := mkw 0x280000080c500041 0x050000000c700000

def z167 : W := mkw 0x2294c69050521e17 0x8940e78070701f07

def z168 : W := mkw 0x4000008010100b13 0x0040000000001f07

def z169 : W := mkw 0x2a06941c48439084 0x6d1e947c7c778000

def z170 : W := mkw 0x0000004400088000 0x609e007c000f8000

def z171 : W := mkw 0x2f3ff47ffc5ffdc5 0x7ddff47ffc7fffc7

def z172 : W := mkw 0x2802140808410084 0x0000000000000000

def z173 : W := mkw 0x5900216fbfb8a949 0x7f00007ffff00000

def z174 : W := mkw 0x00800000000754a4 0x0000000000078000

def z175 : W := mkw 0x2a06945c5c5b98c5 0x20ce003c000f98c7

def z176 : W := mkw 0x2a469f5c5f7b98c5 0xefde9ffc7fff98c7

def z177 : W := mkw 0x0734e077f00abd00 0x7840e07ff0001f00

def z178 : W := mkw 0x000000c08488225a 0xd6f1ffc38f887fff

def z179 : W := mkw 0x00002001a0002100 0x1001600380006700

def z180 : W := mkw 0x000b1880000542b2 0x80ffff80000fffff

def z181 : W := mkw 0x1f3ff87ffa0ffda0 0x78dfe07ff00fff00

def z182 : W := mkw 0x0000000000000000 0x00d09400000818c7

def z183 : W := mkw 0x0204801050021800 0x0840800070001800

def z184 : W := mkw 0x406021fbfff82b5b 0xfff1fffffff87fff

def z185 : W := mkw 0x0000214135380841 0xdfd1ffc3fff818c7

def z186 : W := mkw 0x0806945c4c4980c0 0x6d9e947c7c7f80c0

def z187 : W := mkw 0x00002041b4882948 0x5ef1f843ff887ff8

def z188 : W := mkw 0x01090066848ce048 0x76bf187f8f8fe0f8

def z189 : W := mkw 0x6a0695dc5dfb9adf 0xeffe9ffc7fff98ff

def z190 : W := mkw 0x2a06941c58539885 0x294e843c70779807

def z191 : W := mkw 0x2a048454545b98c5 0x09c08400707f98c7

def z192 : W := mkw 0x4000218131300b13 0xdf51ffc3fff01f07

def z193 : W := mkw 0x077deb77f32efd00 0xfadfebfff38fff00

def z194 : W := mkw 0x010b1866800de0a0 0x70bf187f800fe0f8

def z195 : W := mkw 0x00796b3b6b600000 0xff016bfffff00000

def z196 : W := mkw 0x40002141b5b82949 0x5f000043fff00000

def z197 : W := mkw 0x273de477f05efd05 0x79dfe47ff07fff07

def z198 : W := mkw 0x009fde80000756b6 0x804ee78000079f07

def z199 : W := mkw 0x6a0000c4949bbbdf 0x00e00000000fffff

def z200 : W := mkw 0x2f06945cdc5ffdc5 0x6dde947c7c7fffc7

def z201 : W := mkw 0x0204a055f00ab900 0x78dfe07ff00fff00

def z202 : W := mkw 0x40002141b5b82949 0xdf11ffc3fff00000

def z203 : W := mkw 0x00ffffa3232756b6 0x92ffff83838fffff

def z204 : W := mkw 0x2f3fd43e4847d484 0x200e003c00078000

def z205 : W := mkw 0x007b7b2b2b200000 0xf61f7bff8f800000

def z206 : W := mkw 0x021dc054500edc00 0x68dfe07c700fff00

def z207 : W := mkw 0x2a9fdedc5c5fdef7 0xedfffffc7c7fffff

def z208 : W := mkw 0x2e36f45d7c5b9dc5 0x6ddef47c7c7f9fc7

def z209 : W := mkw 0x010b186e8a0ce000 0x769f187f8f8fe000

def z210 : W := mkw 0x0734e055f00efd00 0x08c0e000700fff00

def z211 : W := mkw 0x280694080c5310c5 0x05de94000c7f98c7

def z212 : W := mkw 0x003de13361200000 0xff1ffffffff00000

def z213 : W := mkw 0x6a06b5dd7d7b9bd7 0xeddef7fc7c7f9fc7

def z214 : W := mkw 0x073de037e006f500 0x300f603f8007e700

def z215 : W := mkw 0x0000002a0a000000 0x7600007f8f800000

def z216 : W := mkw 0x011dc066800ef400 0x70dfe07f800fff00

def z217 : W := mkw 0x6204a59171721b17 0x8940e78070701f07

def z218 : W := mkw 0x001dc00000000000 0x001fe00000000000

def z219 : W := mkw 0x400021c1b5b82b5b 0xdf216bc3fff06738

def z220 : W := mkw 0x0000218121200212 0xdff1ffc3fff87fff

def z221 : W := mkw 0x6a0021ddfdf8ab5b 0xfff1fffffff87fff

def z222 : W := mkw 0x001de041b00e7d00 0x58dfe043f00fff00

def z223 : W := mkw 0x580239c9bfb92bfb 0xdff1ffc3fff87fff

def z224 : W := mkw 0x07202077f008a900 0x7800007ff0000000

def z225 : W := mkw 0x453961a3a1a4671a 0x92216b8383806738

def z226 : W := mkw 0x197fde3e4a45c0a0 0x200e003c00078000

def z227 : W := mkw 0x00994a8000044632 0x80216b8000006738

def z228 : W := mkw 0x40421f880ff0025b 0x87201f800ff000ff

def z229 : W := mkw 0x00002041b0082900 0x58000043f0000000

def z230 : W := mkw 0x191fde6e8e8de0e8 0xf6bfffff8f8fe0f8

def z231 : W := mkw 0x198b1eee8e8de2fe 0xf6bf1fff8f8fe0ff

def z232 : W := mkw 0x1900006e8e88a048 0x7600007f8f800000

def z233 : W := mkw 0x3b7fff7ffffff8ed 0xfffffffffffff8ff

def z234 : W := mkw 0x287fff3b6f7100c5 0xff1ffffffff000c7

def z235 : W := mkw 0x0020203360000000 0x7800007ff0000000

def z236 : W := mkw 0x0000001848400000 0x6d00007c7c700000

def z237 : W := mkw 0x0074c61040400000 0x0000000000000000

def z238 : W := mkw 0x00021e0000000000 0x80001f8000000000

def z239 : W := mkw 0x4094e7c1b5ba3f5f 0xdff1ffc3fff87fff

def z240 : W := mkw 0x000b392b2b200000 0xff1ffffffff00000

def z241 : W := mkw 0x0000000000031084 0x00c00000000f98c7

def z242 : W := mkw 0x19090066848de0e8 0x70bf007f800fe0f8

def z243 : W := mkw 0x0002100808000000 0x641e107c0c000000

def z244 : W := mkw 0x0724a077f00ab900 0x78de807ff00f9800

def z245 : W := mkw 0x0070630121200000 0x8000638000000000

def z246 : W := mkw 0x0002140000010084 0x00001400000000c7

def z247 : W := mkw 0x40996bc1b5bc6f7b 0xdff1ffc3fff87fff

def z248 : W := mkw 0x073dc076d00efd00 0x20ce003c000fff00

def z249 : W := mkw 0x0000004090082900 0x00c0000000087f00

def z250 : W := mkw 0x0800004c0c088040 0x6400007c0c000000

def z251 : W := mkw 0x000f9c3a4a400000 0x7f1f9c7ffff00000

def z252 : W := mkw 0x023de077700a9800 0x78dfe07ff00f9800

def z253 : W := mkw 0x2a04845c5c5a9845 0x6d40847c7c701807

def z254 : W := mkw 0x0a06905c5c0b98c0 0x6cde907c7c0f98c0

def z255 : W := mkw 0x007def3363600000 0x9b01ef83f3f00000

def z256 : W := mkw 0x00869480000756b6 0x00fe9400000fffff

def z257 : W := mkw 0x007de13b6b600000 0x7f1fe07ffff00000

def z258 : W := mkw 0x0006b51969600000 0xff1ffffffff00000

def z259 : W := mkw 0x000694585c580841 0x6dde947c7c7818c7

def z260 : W := mkw 0x005fdf080b600000 0x871fff800ff00000

def z261 : W := mkw 0x007fff2323200000 0x921fff8383800000

def z262 : W := mkw 0x090b106e8c0de0c0 0x749f107f8c0fe0c0

def z263 : W := mkw 0x190b186e8e88a048 0x761f187f8f800000

def z264 : W := mkw 0x403de1f3f5b82b5b 0xfffffffffff87fff

def z265 : W := mkw 0x2200001050500801 0x0900000070700000

def z266 : W := mkw 0x19ffffffefeff6fe 0xffffffffffffffff

def z267 : W := mkw 0x0090428000000612 0x8000638000000700

def z268 : W := mkw 0x000000c014180a53 0xcdf1ffc07c787fff

def z269 : W := mkw 0x008b1e80000542b6 0x80bf1f80000fe0ff

def z270 : W := mkw 0x1900006e8e8de0e8 0x76a0007f8f8fe0f8

def z271 : W := mkw 0x597ffffffffdebfb 0xffffffffffffffff

def z272 : W := mkw 0x08000044040980c0 0x00800000000f80c0

def z273 : W := mkw 0x400021c1b5b82b5b 0xdf40e7c3fff01f07

def z274 : W := mkw 0x0600000010021d00 0x0040000000001f00

def z275 : W := mkw 0x590021c5b5bdebfb 0xdff1ffc3ffffffff

def z276 : W := mkw 0x073de077f41efd41 0x7ddff47ffc7fffc7

def z277 : W := mkw 0x00623f3b6b600000 0xff001ffffff00000

def z278 : W := mkw 0x0000000000000000 0x00d1e00000087f00

def z279 : W := mkw 0x2a0694dc5c5b9ad7 0xedfffffc7c7fffff

def z280 : W := mkw 0x01092067b00ce900 0x78dfe07ff00fff00

def z281 : W := mkw 0x009dc68000065616 0x80dfe780000fff07

def z282 : W := mkw 0x190b186e0e0dc0e0 0x649e107c0c0f80c0

def z283 : W := mkw 0x400021c135380b53 0xcdd0f7c07c781fc7

def z284 : W := mkw 0x1f2b387ffe8de9e8 0x7ebf187fff8fe0f8

def z285 : W := mkw 0x000b1800000540a0 0x000e000000078000

def z286 : W := mkw 0x000b1840848d60e8 0x56bf18438f8fe0f8

def z287 : W := mkw 0x2a00005c5c588841 0x6dd0947c7c7818c7

def z288 : W := mkw 0x400000c094982b5b 0x80f1ff8000087fff

def z289 : W := mkw 0x0004841040400000 0x0900840070700000

def z290 : W := mkw 0x2204841050521805 0x0940840070701807

def z291 : W := mkw 0x2a02144c1c5b98c5 0x05c014000c7f98c7

def z292 : W := mkw 0x0004800000021000 0x00de8000000f9800

def z293 : W := mkw 0x400001c015b80a5b 0xcff09fc07ff818ff

def z294 : W := mkw 0x073de077f48efd48 0x7efff87fff8ffff8

def z295 : W := mkw 0x0006940000000000 0x001e940000000000

def z296 : W := mkw 0x0000004084882048 0x00a00000000860f8

def z297 : W := mkw 0x063de01170065d00 0x08dfe000700fff00

def z298 : W := mkw 0x400021c1b1382b13 0xd9d1e7c3f0787f07

def z299 : W := mkw 0x009fdeaa0a0756b6 0xf6ffffff8f8fffff

def z300 : W := mkw 0x2a0f9c5c5c5fd8e5 0x6dff9c7c7c7ff8ff

def z301 : W := mkw 0x007fff7befe82048 0xffbffffffff860f8

def z302 : W := mkw 0x2206941050531885 0x09de9400707f98c7

def z303 : W := mkw 0x580219880fb102fb 0x87201f800ff000ff

def z304 : W := mkw 0x009fde00000754a4 0x00de9400000f98c7

def z305 : W := mkw 0x000b182a0a0540a0 0x76bf187f8f8fe0f8

def z306 : W := mkw 0x400001c095b82b5b 0x87e01f800ff87fff

def z307 : W := mkw 0x05796b23a3246500 0x92016b8383806700

def z308 : W := mkw 0x473de0f7f49eff5b 0x78ffe07ff00fffff

def z309 : W := mkw 0x1b0f987ede8ff8e8 0x7eff987fff8ff8f8

def z310 : W := mkw 0x077fde3e4a46d400 0x200e003c00078000

def z311 : W := mkw 0x00994a80000756b6 0x80e16b80000fffff

def z312 : W := mkw 0x0094c60000021404 0x0000000000000000

def z313 : W := mkw 0x070000040006d400 0x0000000000078000

def z314 : W := mkw 0x409fdec0949f7fff 0x80ffff80000fffff

def z315 : W := mkw 0x400021c1b1a82b1a 0xdaf1ebc3f3887f38

def z316 : W := mkw 0x009fde8000021616 0x805fff8000001f07

def z317 : W := mkw 0x2a7fff7f7f788841 0xff1ffffffff00000

def z318 : W := mkw 0x119fdea2828776be 0x92ffff83838fffff

def z319 : W := mkw 0x2a60217f7f788841 0x7f00007ffff00000

def z320 : W := mkw 0x2a1fde5c5c5b98c5 0xeddffffc7c7f98c7

def z321 : W := mkw 0x070000449008a900 0x0000000000000000

def z322 : W := mkw 0x110b182a8a846028 0x763f187f8f806038

def z323 : W := mkw 0x4074e79171700b13 0x8940e78070701f07

def z324 : W := mkw 0x0806944c0c0b90c4 0x64de947c0c0f98c7

def z325 : W := mkw 0x001fd800000754a0 0x00fff800000ffff8

def z326 : W := mkw 0x0096d68000031696 0x80def780000f9fc7

def z327 : W := mkw 0x510929e3b7bc6b7b 0xdff1ffc3fff87fff

def z328 : W := mkw 0x180b182a0e8100e8 0x763f187f8f8000f8

def z329 : W := mkw 0x2802144c0c5980c5 0x659e147c0c7f80c7

def z330 : W := mkw 0x1000080002800028 0x0220080003800038

def z331 : W := mkw 0x590000c4949debfb 0x00e00000000fffff

def z332 : W := mkw 0x2a869edc5c5b9af7 0xedfe9ffc7c7f98ff

def z333 : W := mkw 0x010000668008a000 0x7000007f80000000

def z334 : W := mkw 0x4634e1d1f5ba3f5b 0xdff1ffc3fff87fff

def z335 : W := mkw 0x057fff3beb646500 0xff1ffffffff06700

def z336 : W := mkw 0x0000000004100041 0x050014000c7000c7

def z337 : W := mkw 0x009fde98484756b6 0xedfffffc7c7fffff

def z338 : W := mkw 0x001fff0121200000 0xdf1fffc3fff00000

def z339 : W := mkw 0x0000004084882048 0x56b118438f8860f8

def z340 : W := mkw 0x110b1822828560a8 0x12bf1803838fe0f8

def z341 : W := mkw 0x00000000000540a0 0x00a00000000fe0f8

def z342 : W := mkw 0x2f7fff7fff7ffdc5 0xffdfffffffffffc7

def z343 : W := mkw 0x2a76f75d7d7b98c5 0xeddef7fc7c7f98c7

def z344 : W := mkw 0x00800a8000000232 0x80200b8000000038

def z345 : W := mkw 0x0006941848431084 0x6dde947c7c7f98c7

def z346 : W := mkw 0x2a02104c1c1b98c5 0x64de107c0c0f98c7

def z347 : W := mkw 0x000218080a000000 0x060018000f800000

def z348 : W := mkw 0x0006940000031084 0x000e000000078000

def z349 : W := mkw 0x2a06945c5c5b98c5 0x6d0e007c7c778000

def z350 : W := mkw 0x013de077e00ce000 0x789fe07ff00fe000

def z351 : W := mkw 0x2f20207ffc58a941 0x7d00007ffc700000

def z352 : W := mkw 0x0000000000000000 0x561118438f800000

def z353 : W := mkw 0x2206941858521805 0x6d5e947c7c701807

def z354 : W := mkw 0x190b182e0a05c0a0 0x761f187f8f878000

def z355 : W := mkw 0x0430600120000500 0x0000600000000700

def z356 : W := mkw 0x190b386fbe8de9e8 0x7efff87fff8ffff8

def z357 : W := mkw 0x22048450545a1845 0x4dd094407c7818c7

def z358 : W := mkw 0x0000008000000212 0x00e0000000087fff

def z359 : W := mkw 0x2a9fde5c5c5fdce5 0x6dde947c7c7f98c7

def z360 : W := mkw 0x05396067a00ce500 0x709f607f800fe700

def z361 : W := mkw 0x190b1844848de0e8 0x00bf1800000fe0f8

def z362 : W := mkw 0x199fdec4848ff6fe 0x80ffff80000fffff

def z363 : W := mkw 0x2a000044141b98c5 0x4dd094407c7f98c7

def z364 : W := mkw 0x1f3fd87ece8ff4e8 0x76bf187f8f8fe0f8

def z365 : W := mkw 0x0720003640008000 0x2000003c00000000

def z366 : W := mkw 0x510929a3a3a4633a 0x92216b8383806738

def z367 : W := mkw 0x0500000080046500 0x0000000000006700

def z368 : W := mkw 0x00ffffbb6b6102b6 0xff3ffffffff000ff

def z369 : W := mkw 0x28821e880c5102f7 0x85201f800c7000ff

def z370 : W := mkw 0x409fdf8005b756ff 0x87ffff800fffffff

def z371 : W := mkw 0x0f3ff07ffc0ffdc0 0x7cdff07ffc0fffc0

def z372 : W := mkw 0x0000008000000212 0x8040e78000001f07

def z373 : W := mkw 0x1f7fff7fffeffde8 0xfffffffffffffff8

def z374 : W := mkw 0x07202077f008a900 0x78d1e07ff0087f00

def z375 : W := mkw 0x473de1f7f1aeff1a 0xfaffebfff38fff38

def z376 : W := mkw 0x00c21f880b6102b6 0x87201f800ff000ff

def z377 : W := mkw 0x187fff3b6fe100e8 0xff3ffffffff000f8

def z378 : W := mkw 0x2f3de077f41ffdc5 0x78dfe07ff00fffc7

def z379 : W := mkw 0x0060213b6b600000 0xff11fffffff00000

def z380 : W := mkw 0x00f4e79161621616 0x8940e78070701f07

def z381 : W := mkw 0x1902106e8e89a0c8 0x769e107f8f8f80c0

def z382 : W := mkw 0x2f3de07ffc5efd41 0x7ddfe07ffc7fff00

def z383 : W := mkw 0x1900006e8e88a048 0x76b1187f8f8860f8

def z384 : W := mkw 0x407fff7bfff82949 0xff1ffffffff00000

def z385 : W := mkw 0x0000200130000900 0x0840e00070001f00

def z386 : W := mkw 0x3b000044949ff8ed 0x00e00000000ff8ff

def z387 : W := mkw 0x003dc03240000000 0x200e003c00000000

def z388 : W := mkw 0x009fde80000102b6 0x803fff80000000ff

def z389 : W := mkw 0x197fff7fefe8a048 0xff1ffffffff00000

def z390 : W := mkw 0x190b182e0a05c0a0 0x20bf183c000fe0f8

def z391 : W := mkw 0x007fde3a4a400000 0x761f187f8f800000

def z392 : W := mkw 0x1902184c8e8de0e8 0x06a018000f8fe0f8

def z393 : W := mkw 0x0009080000044020 0x0021080000006038

def z394 : W := mkw 0x470000c4949eff5b 0x00e00000000fffff

def z395 : W := mkw 0x38021c080ed100ed 0x07201c000ff000ff

def z396 : W := mkw 0x008b1880000756b6 0x00ff1800000fffff

def z397 : W := mkw 0x07396067b00efd00 0x10c16003800fff00

def z398 : W := mkw 0x073de077f00efd00 0x780e007ff0078000

def z399 : W := mkw 0x009fdec0848f76fe 0xd6ffffc38f8fffff

def z400 : W := mkw 0x0000010001200000 0x87001f800ff00000

def z401 : W := mkw 0x401de1c1b5be7f5b 0xdfffffc3ffffffff

def z402 : W := mkw 0x00869e80000312b6 0x80fe9f80000f98ff

def z403 : W := mkw 0x480231cdbdb9abdb 0xffffffffffffffff

def z404 : W := mkw 0x6204a5d1f5fa3b5f 0xdff1ffc3fff87fff

def z405 : W := mkw 0x00796b2323200000 0xdf11ffc3fff00000

def z406 : W := mkw 0x0200005450088800 0x6800007c70000000

def z407 : W := mkw 0x000020c1b0082b12 0xd8f1ffc3f0087fff

def z408 : W := mkw 0x2f3fd47e5c5fdcc5 0x6dde947c7c7f98c7

def z409 : W := mkw 0x180218080a0100a0 0x0000000000000000

def z410 : W := mkw 0x007deb3363200000 0xfa1febfff3800000

def z411 : W := mkw 0x28421f080f7100c5 0x87001f800ff000c7

def z412 : W := mkw 0x073de177f12efd00 0xffdfffffffffff00

def z413 : W := mkw 0x009fde00000754a4 0x801fff8000078000

def z414 : W := mkw 0x019fdee6800ff6b6 0xf0ffffff800fffff

def z415 : W := mkw 0x009fde00000754a4 0x00dfe000000fff00

def z416 : W := mkw 0x1d3b786fae8de5e8 0x76bf787f8f8fe7f8

def z417 : W := mkw 0x003de03360065400 0x78dfe07ff00fff00

def z418 : W := mkw 0x40823fc1b5b92bff 0xdff1ffc3fff87fff

def z419 : W := mkw 0x3b9fdefededffeff 0xffffffffffffffff

def z420 : W := mkw 0x408000c0949f7fff 0x00e00000000fffff

def z421 : W := mkw 0x001fde0000065400 0x80dfff80000fff00

def z422 : W := mkw 0x11090862868c6068 0x56b118438f8860f8

def z423 : W := mkw 0x409fff81a1a777be 0x92ffff83838fffff

def z424 : W := mkw 0x2f3ff47ff84ffd84 0x78dfe07ff00fff00

def z425 : W := mkw 0x00ffffbb6b621616 0xff5ffffffff01f07

def z426 : W := mkw 0x067fff3b7b621d00 0xff5ffffffff01f00

def z427 : W := mkw 0x003ff43b68400000 0x7d1ff47ffc700000

def z428 : W := mkw 0x001fd40000075484 0x00dff400000fffc7

def z429 : W := mkw 0x077de17ffb6efd00 0x7fdfe07fffffff00

def z430 : W := mkw 0x0000000000000000 0x4d1094407c700000

def z431 : W := mkw 0x40002101a1a02108 0x1200000383800000

def z432 : W := mkw 0x189fde880e8756fe 0x86ffff800f8fffff

def z433 : W := mkw 0x007fdf3a4b600000 0xa70e1fbc0ff00000

def z434 : W := mkw 0x198b18ee8e8ff6fe 0x76ff187f8f8fffff

def z435 : W := mkw 0x009fde8000044632 0x803fff8000006738

def z436 : W := mkw 0x6a0694dcdcdbbbdf 0x6dfe947c7c7fffff

def z437 : W := mkw 0x191fd86e8e8ff4e8 0x76fff87f8f8ffff8

def z438 : W := mkw 0x472021f7f5b8ab5b 0xfff1fffffff87fff

def z439 : W := mkw 0x6f3ff5fffdffffdf 0xffffffffffffffff

def z440 : W := mkw 0x407fffbb7b700b13 0xff5ffffffff01f07

def z441 : W := mkw 0x190b182e0e85c0e8 0x262e183c0f8780f8

def z442 : W := mkw 0x0004801040000000 0x681e807c70000000

def z443 : W := mkw 0x2a048054541b98c5 0x68de807c700f98c7

def z444 : W := mkw 0x400b39ebbfb82b5b 0xfffffffffff87fff

def z445 : W := mkw 0x11796b23a3a46028 0x92216b8383806038

def z446 : W := mkw 0x00ffff91616756b6 0x89ffff80707fffff

def z447 : W := mkw 0x007fff3b6b665400 0xffdfffffffffff00

def z448 : W := mkw 0x15396823a2846528 0x1221680383806738

def z449 : W := mkw 0x089fdecc0c0fd6f6 0xe4fffffc0c0fffff

def z450 : W := mkw 0x000b186a8e882048 0x76bf187f8f8860f8

def z451 : W := mkw 0x407fffbbebe0231a 0xff3ffffffff06738

def z452 : W := mkw 0x073dc076500edc00 0x68de807c700f9800

def z453 : W := mkw 0x071dc044900efd00 0x00dfe000000fff00

def z454 : W := mkw 0x0009002200000000 0x701f007f80000000

def z455 : W := mkw 0x02000044100a9800 0x00c00000000f9800

def z456 : W := mkw 0x05b96aa3a0046732 0x90216b8380006738

def z457 : W := mkw 0x3b06947ededbb8cd 0x7fde947fffff98c7

def z458 : W := mkw 0x289fde880c5756f7 0x85ffff800c7fffff

def z459 : W := mkw 0x1f20207ffe88a948 0x7e00007fff800000

def z460 : W := mkw 0x11090866828ce028 0x72bf087f838fe038

def z461 : W := mkw 0x2a9fde9c4847d6b6 0xa0ffffbc000fffff

def z462 : W := mkw 0x1909006e8e8ce048 0x769f007f8f8fe000

def z463 : W := mkw 0x1902104c8c8de0e8 0x64be107c0c0fe0f8

def z464 : W := mkw 0x073ff877f00ffda0 0x78fff87ff00ffff8

def z465 : W := mkw 0x3b0f9c3e4a47d0a4 0x200e003c00078000

def z466 : W := mkw 0x073de0377006dd00 0x284ee03c70079f00

def z467 : W := mkw 0x007fde3a4a400000 0x6d1e947c7c700000

def z468 : W := mkw 0x2a00004414188841 0x0000000000000000

def z469 : W := mkw 0x2a0f9c7e5e5b98c5 0x7fdf9c7fffff98c7

def z470 : W := mkw 0x02069454500b9884 0x68de947c700f98c7

def z471 : W := mkw 0x0109002280046000 0x1001000380006000

def z472 : W := mkw 0x190b182a8e8560e8 0x162118038f8060f8

def z473 : W := mkw 0x0076f71969600000 0xed1ef7fc7c700000

def z474 : W := mkw 0x473de1f7f13eff13 0xf9dfe7fff07fff07

def z475 : W := mkw 0x0060211161600000 0x0900000070700000

def z476 : W := mkw 0x0760217ffb68a900 0x7f00007ffff00000

def z477 : W := mkw 0x1f3de07ffe8efd48 0x7edfe07fff8fff00

def z478 : W := mkw 0x409fffc1b5bf7fff 0xdfffffc3ffffffff

def z479 : W := mkw 0x3a069c5c5edb98ed 0x6ffe9c7c7fff98ff

def z480 : W := mkw 0x007fff7bfb682900 0xffdffffffff87f00

def z481 : W := mkw 0x0206945c584a9800 0x6dde947c7c7f9800

def z482 : W := mkw 0x009dc080000756b6 0x00ffe000000fffff

def z483 : W := mkw 0x6a06b55dfdfbb9cd 0x7fde947fffff98c7

def z484 : W := mkw 0x029fded4500fdeb6 0xe8fffffc700fffff

def z485 : W := mkw 0x6a00215dfdf8a949 0x7f00007ffff00000

def z486 : W := mkw 0x00421e080a400000 0x0000000000000000

def z487 : W := mkw 0x197b7b6fafade0e8 0xf6bf7bff8f8fe0f8

def z488 : W := mkw 0x00469f184b600000 0xef1e9ffc7ff00000

def z489 : W := mkw 0x3b0b187ededde8e9 0x7fbf187fffffe0f8

def z490 : W := mkw 0x077fff3f6b66d400 0xff1ffffffff78000

def z491 : W := mkw 0x40796be3b7b82b5b 0xdff1ffc3fff87fff

def z492 : W := mkw 0x2fbffefffc5ffff7 0xfdfffffffc7fffff

def z493 : W := mkw 0x280214481c5908c5 0x4dd094407c7818c7

def z494 : W := mkw 0x0000004094982849 0x5ff19c43fff878ff

def z495 : W := mkw 0x2a1fd45c5c5fdcc5 0x6ddff47c7c7fffc7

def z496 : W := mkw 0x078000c4900fffb6 0x00e00000000fffff

def z497 : W := mkw 0x004b1f2a0b600000 0xf71f1fff8ff00000

def z498 : W := mkw 0x2f000044941ffdc5 0x00c00000000fffc7

def z499 : W := mkw 0x2a04805c5c5a9841 0x6dde807c7c7f9800

def z500 : W := mkw 0x40821f8005b102ff 0x87201f800ff000ff

def z501 : W := mkw 0x410921e7b5bceb5b 0xffffffffffffffff

def z502 : W := mkw 0x4074e7d1f5f82b5b 0xdff1ffc3fff87fff

def z503 : W := mkw 0x2a7fde3e4a439084 0x200e003c00078000

def z504 : W := mkw 0x198000c4848ff6fe 0x00e00000000fffff

def z505 : W := mkw 0x2a06945c584b9884 0x68de807c700f9800

def z506 : W := mkw 0x2a069444141b98c5 0x00de9400000f98c7

def z507 : W := mkw 0x073ff47ff84efd00 0x7ddff47ffc7fff00

def z508 : W := mkw 0x0802104c1c1988c1 0x6dde947c7c7f98c7

def z509 : W := mkw 0x2a8694dc5c5fdef7 0x6dfe947c7c7fffff

def z510 : W := mkw 0x00069440141b18c5 0x4dde94407c7f98c7

def z511 : W := mkw 0x0000004004080040 0x449010400c0800c0

def z512 : W := mkw 0x017fff7feb6ce000 0xff9fffffffffe000

def z513 : W := mkw 0x05bffea3a00777b6 0x90ffff83800fffff

def z514 : W := mkw 0x1960217fefe8a048 0x7f00007ffff00000

def z515 : W := mkw 0x2f26b47ffc5bb9c5 0x7dde947ffc7f98c7

def z516 : W := mkw 0x2634e41170521d05 0x0940e40070701f07

def z517 : W := mkw 0x0000210121200000 0x5f000043fff00000

def z518 : W := mkw 0x2a96d6dc5c5b9ed7 0xeddef7fc7c7f9fc7

def z519 : W := mkw 0x07396077f00ced00 0x7801607ff0006700

def z520 : W := mkw 0x0000000004800048 0x062018000f8000f8

def z521 : W := mkw 0x227fff3b7b721805 0xff5ffffffff01807

def z522 : W := mkw 0x197fff3f6b65c0a0 0xff1ffffffff78000

def z523 : W := mkw 0x0040070001600000 0x8100078000700000

def z524 : W := mkw 0x22048454505a9805 0x69de847c707f9807

def z525 : W := mkw 0x00002041b4182941 0x5dd1f443fc787fc7

def z526 : W := mkw 0x0634e051f00a3d00 0x58d1e043f0087f00

def z527 : W := mkw 0x0002100000010080 0x009e1000000f80c0

def z528 : W := mkw 0x590b39efafade3fa 0xf6bf7bff8f8fe7f8

def z529 : W := mkw 0x197fde7ececde0e8 0x76bf187f8f8fe0f8

def z530 : W := mkw 0x196b397fefede0e8 0x7fbf187fffffe0f8

def z531 : W := mkw 0x01000044800ce000 0x00800000000fe000

def z532 : W := mkw 0x1109082202044020 0x0000000000000000

def z533 : W := mkw 0x0009082202000000 0x1201080383800000

def z534 : W := mkw 0x117fff3bebe46028 0xff3ffffffff06038

def z535 : W := mkw 0x477ffffffffeff5b 0xffffffffffffffff

def z536 : W := mkw 0x199fde2e0a07d4a4 0x200e003c00078000

def z537 : W := mkw 0x007fff3b6b600000 0x7f0e007ffff00000

def z538 : W := mkw 0x470021c5b5beff5b 0xdff1ffc3ffffffff

def z539 : W := mkw 0x0000004014180841 0x00c00000000818c7

def z540 : W := mkw 0x2a02105c5c5988c1 0x6d9e107c7c7f80c0

def z541 : W := mkw 0x00ffdeba4a4756b6 0xa0ffffbc000fffff

def z542 : W := mkw 0x4006b5c1b5bb3bdf 0xdfffffc3ffffffff

def z543 : W := mkw 0x080210080c0100c0 0x040010000c0000c0

def z544 : W := mkw 0x0674e71171621d00 0x8940e78070701f00

def z545 : W := mkw 0x40002141b5b82949 0x5fb11843fff860f8

def z546 : W := mkw 0x003ffe3360000000 0xf81ffffff0000000

def z547 : W := mkw 0x400b39c1b5bd6bfb 0xdfffffc3ffffffff

def z548 : W := mkw 0x001fde1848400000 0xed1ffffc7c700000

def z549 : W := mkw 0x009b5a80000546b2 0x80bf7b80000fe7f8

def z550 : W := mkw 0x080b186e0e0980c0 0x769f187f8f8f80c0

def z551 : W := mkw 0x199fdeae0a07d6b6 0xa0ffffbc000fffff

def z552 : W := mkw 0x009fdec0141f5ef7 0xcdffffc07c7fffff

def z553 : W := mkw 0x001fde0000031084 0x80dfff80000f98c7

def z554 : W := mkw 0x073ff477f00ffd84 0x78dff47ff00fffc7

def z555 : W := mkw 0x2a06941c4c5390c5 0x250e143c0c7780c7

def z556 : W := mkw 0x0074e71161600000 0xdf11ffc3fff00000

def z557 : W := mkw 0x000b180000000000 0x001f180000000000

def z558 : W := mkw 0x07292077f00ce900 0x789f007ff00fe000

def z559 : W := mkw 0x2a00000400039084 0x0000000000078000

def z560 : W := mkw 0x003de073f0082900 0x78dfe07ff0087f00

def z561 : W := mkw 0x06bffe9170075fb6 0x88ffff80700fffff

def z562 : W := mkw 0x2a06945c5c588841 0x6d1e947c7c700000

def z563 : W := mkw 0x4000010005b00049 0x070000000ff00000

def z564 : W := mkw 0x0014c60000000000 0x8000e78000000000

def z565 : W := mkw 0x400000800490025b 0x00200000000000ff

def z566 : W := mkw 0x2274e71171721805 0x8940e78070701807

def z567 : W := mkw 0x00002141b1282900 0xdfd1ffc3fff87f00

def z568 : W := mkw 0x400000808080231a 0x0020000000006738

def z569 : W := mkw 0x009fde80000756b6 0x00ee0000000fffff

def z570 : W := mkw 0x009fde80000756b6 0x802e1f80000780ff

def z571 : W := mkw 0x4000210131300901 0x0900000070700000

def z572 : W := mkw 0x190f9c6e8e8ff0ec 0x76ff9c7f8f8ff8ff

def z573 : W := mkw 0x400000c094982b5b 0x4df094407c787fff

def z574 : W := mkw 0x2a9fdec4141fdef7 0x80ffff80000fffff

def z575 : W := mkw 0x027fff7f7b6a9800 0xffdfffffffff9800

def z576 : W := mkw 0x073dc076c00ef400 0x709f007f800fe000

def z577 : W := mkw 0x077fff7ffb68a900 0xff1ffffffff00000

def z578 : W := mkw 0x2a06945cdcdbb8cd 0x7fff9c7ffffff8ff

def z579 : W := mkw 0x0000000000065400 0x00c00000000fff00

def z580 : W := mkw 0x07048054d00efd00 0x68de807c700fff00

def z581 : W := mkw 0x2a06b45dfc5bb9c5 0x7ddff47ffc7fffc7

def z582 : W := mkw 0x4000218125b0025b 0xdf31ffc3fff000ff

def z583 : W := mkw 0x590b19ee8fbde2fb 0xf7bf1fff8fffe0ff

def z584 : W := mkw 0x40002181a1a0231a 0xdf31ffc3fff06738

def z585 : W := mkw 0x40002141b5b82949 0x5fd1e043fff87f00

def z586 : W := mkw 0x47202177f5b8a949 0x7f00007ffff00000

def z587 : W := mkw 0x400020c1b4982b5b 0x58f1e043f0087fff

def z588 : W := mkw 0x1f3de077f48ffde8 0x78ffe07ff00ffff8

def z589 : W := mkw 0x00821e00000100a4 0x0000000000000000

def z590 : W := mkw 0x006b393b6b600000 0x7f1f187ffff00000

def z591 : W := mkw 0x05202023a0002100 0x1000000380000000

def z592 : W := mkw 0x40002141b5b82949 0x5fd09443fff818c7

def z593 : W := mkw 0x00994a8000044632 0x80f1ff8000087fff

def z594 : W := mkw 0x3b0f9c7ececff0ec 0x76bf187f8f8fe0f8

def z595 : W := mkw 0x079fdec4900fffb6 0x80ffff80000fffff

def z596 : W := mkw 0x40002181a5b0235b 0x97217f838ff067ff

def z597 : W := mkw 0x087fff7f6f6980c0 0xff9fffffffff80c0

def z598 : W := mkw 0x0094c680000756b6 0x80e0e780000fffff

def z599 : W := mkw 0x0006941848400000 0x200e003c00000000

def z600 : W := mkw 0x0074e73b6b600000 0xff00e7fffff00000

def z601 : W := mkw 0x000b182a0a000000 0x200e003c00000000

def z602 : W := mkw 0x400021c1b5b82b5b 0x5fe00043fff87fff

def z603 : W := mkw 0x004001080b600000 0x070000000ff00000

def z604 : W := mkw 0x0060212323200000 0x1200000383800000

def z605 : W := mkw 0x00002141a5a82048 0xdfb1ffc3fff860f8

def z606 : W := mkw 0x19000044848de0e8 0x56b118438f8fe0f8

def z607 : W := mkw 0x0000000000000000 0x00b11800000860f8

def z608 : W := mkw 0x2affffff7f7fdef7 0xffffffffffffffff

def z609 : W := mkw 0x4006b5d9fdf82b5b 0xfffffffffff87fff

def z610 : W := mkw 0x180b18080e8540e8 0x06bf18000f8fe0f8

def z611 : W := mkw 0x073dc0364006d400 0x20dfe03c000fff00

def z612 : W := mkw 0x07202077f00efd00 0x78c0007ff00fff00

def z613 : W := mkw 0x0539402200044400 0x0000000000000000

def z614 : W := mkw 0x40996b81a1a4673a 0x92216b8383806738

def z615 : W := mkw 0x1100002282802008 0x1200000383800000

def z616 : W := mkw 0x0000000000000000 0x8011ff8000000000

def z617 : W := mkw 0x28000000041100c5 0x00000000000000c7

def z618 : W := mkw 0x05396063b00c6d00 0x58d1e043f0087f00

def z619 : W := mkw 0x080b184c0c0dc0e0 0x64bf187c0c0fe0f8

def z620 : W := mkw 0x00821e80000102b6 0x80f1ff8000087fff

def z621 : W := mkw 0x3b0f9c7e5e5fd8e5 0x6dde947c7c7f98c7

def z622 : W := mkw 0x590b396fbfbde9e9 0x7fbf187fffffe0f8

def z623 : W := mkw 0x009dca8000065632 0x80ffeb80000fff38

def z624 : W := mkw 0x009b5e80000546b6 0x80217f80000067ff

def z625 : W := mkw 0x190000448488a048 0x0000000000000000

def z626 : W := mkw 0x407fffbb6ff0025b 0xff3ffffffff000ff

def z627 : W := mkw 0x2a66b57f7f7b98c5 0x7fde947fffff98c7

def z628 : W := mkw 0x00821e80000756b6 0x80e01f80000fffff

def z629 : W := mkw 0x0080068000000216 0x8000078000000007

def z630 : W := mkw 0x0000000010100801 0x0940840070701807

def z631 : W := mkw 0x40423fc9bff82b5b 0xdff1ffc3fff87fff

def z632 : W := mkw 0x073ff87ffa0efd00 0x7edff87fff8fff00

def z633 : W := mkw 0x4060217bfff82949 0x7f00007ffff00000

def z634 : W := mkw 0x001fde00000540a0 0x80bfff80000fe0f8

def z635 : W := mkw 0x077ffe7ffa4efd00 0x78dfe07ff00fff00

def z636 : W := mkw 0x199fde6e8e8ff4ec 0x76bf187f8f8fe0f8

def z637 : W := mkw 0x003ff83b6a000000 0x7e1ff87fff800000

def z638 : W := mkw 0x3b0b186e9e9ff8ed 0x76ff187f8f8ff8ff

def z639 : W := mkw 0x007fde3a4a400000 0xa01fffbc00000000

def z640 : W := mkw 0x0204801440029000 0x200e003c00078000

def z641 : W := mkw 0x40002181b1b02b1b 0x9b61ef83f3f07f3f

def z642 : W := mkw 0x0620201170000900 0x0800000070000000

def z643 : W := mkw 0x4000018005b0025b 0x87f1ff800ff87fff

def z644 : W := mkw 0x2a7fde7e5e5b98c5 0x6dde947c7c7f98c7

def z645 : W := mkw 0x2a00001c48408000 0x2000003c00000000

def z646 : W := mkw 0x7b0fbdfffffffbff 0xffffffffffffffff

def z647 : W := mkw 0x00dfdf880b6756b6 0x87ffff800fffffff

def z648 : W := mkw 0x001fde8000000212 0x80ffff8000087fff

def z649 : W := mkw 0x1900002e0a008000 0x2000003c00000000

def z650 : W := mkw 0x190b18ee8e8de2fa 0xf6ffffff8f8fffff

def z651 : W := mkw 0x4000218131300b13 0x89f1ff8070787fff

def z652 : W := mkw 0x40796ba3a3a0231a 0x92216b8383806738

def z653 : W := mkw 0x07bde0f7f00fffb6 0x78ffe07ff00fffff

def z654 : W := mkw 0x193ff87fee8de0e8 0x7ebff87fff8fe0f8

def z655 : W := mkw 0x009fde80000756b6 0x802f6b800007e738

def z656 : W := mkw 0x001fde0000000000 0x000e000000000000

def z657 : W := mkw 0x190b186e8e8de0e8 0x20ae003c000fe0f8

def z658 : W := mkw 0x2a7fff3f6b639084 0xff1ffffffff78000

def z659 : W := mkw 0x0634c01040021400 0x0000000000000000

def z660 : W := mkw 0x4000004094982949 0x0000000000000000

def z661 : W := mkw 0x06b4e69170021f16 0x8840e78070001f07

def z662 : W := mkw 0x07bffe77f00ffda4 0x78dfe07ff00fff00

def z663 : W := mkw 0x0004840000021004 0x0040840000001807

def z664 : W := mkw 0x007fffbb6b600212 0xfffffffffff87fff

def z665 : W := mkw 0x0034e01160000000 0x0800e00070000000

def z666 : W := mkw 0x40002181a1a0231a 0x92f1ff8383887fff

def z667 : W := mkw 0x007fff7b7f780841 0xffdffffffff818c7

def z668 : W := mkw 0x0019400000044400 0x0001600000006700

def z669 : W := mkw 0x599fffefbfbfffff 0xffffffffffffffff

def z670 : W := mkw 0x0000004084882048 0x560000438f800000

def z671 : W := mkw 0x229fde9050575eb7 0x89ffff80707fffff

def z672 : W := mkw 0x1100000080846028 0x0020000000006038

def z673 : W := mkw 0x1fbffefffe8ffffe 0xfeffffffff8fffff

def z674 : W := mkw 0x0039602320000000 0x1001600380000000

def z675 : W := mkw 0x1f0b186e9e8ffde8 0x76ff187f8f8ffff8

def z676 : W := mkw 0x2a06941c48439084 0x20de943c000f98c7

def z677 : W := mkw 0x0080008000044632 0x0020000000006738

def z678 : W := mkw 0x0000008000000212 0x80201f80000000ff

def z679 : W := mkw 0x18000000048100e8 0x00200000000000f8

def z680 : W := mkw 0x009ffec1b00f7fb6 0xd8ffffc3f00fffff

def z681 : W := mkw 0x001dc00000065400 0x000e000000078000

def z682 : W := mkw 0x2a0694185c5318c5 0x0d4094007c7018c7

def z683 : W := mkw 0x680235c9bdf92bdf 0xdff1ffc3fff87fff

def z684 : W := mkw 0x590b18ee9e9debfb 0x76ff187f8f8fffff

def z685 : W := mkw 0x001fde2a0a000000 0xf61fffff8f800000

def z686 : W := mkw 0x07bdeaf7f00eff32 0xf8ffebfff00fff38

def z687 : W := mkw 0x2000040000500005 0x0100040000700007

def z688 : W := mkw 0x401fffc1b5b82b5b 0xdfffffc3fff87fff

def z689 : W := mkw 0x0000210121200000 0x92016b8383800000

def z690 : W := mkw 0x07bfdeb64007d6b6 0xa0ffffbc000fffff

def z691 : W := mkw 0x400021c1b5b82b5b 0xdf201fc3fff000ff

def z692 : W := mkw 0x053de023a0067500 0x10dfe003800fff00

def z693 : W := mkw 0x009dce8000065636 0x8061ef8000007f3f

def z694 : W := mkw 0x2200000010121805 0x0040000000001807

def z695 : W := mkw 0x0014c00000021400 0x0040e00000001f00

def z696 : W := mkw 0x2a00005c5c5b98c5 0x6dc0007c7c7f98c7

def z697 : W := mkw 0x190b396fafade0e8 0xffbfffffffffe0f8

def z698 : W := mkw 0x0076ff196b600000 0x8f00ff807ff00000

def z699 : W := mkw 0x190000040005c0a0 0x0000000000078000

def z700 : W := mkw 0x180000080e800048 0x060000000f800000

def z701 : W := mkw 0x2204841040421004 0x0000000000000000

def z702 : W := mkw 0x00794a2202000000 0x0000000000000000

def z703 : W := mkw 0x4204a1d5f5babb5b 0xffffffffffffffff

def z704 : W := mkw 0x400021c1b5b82b5b 0x89e0e78070787fff

def z705 : W := mkw 0x1f3fd83e4a07d4a0 0x200e003c00078000

def z706 : W := mkw 0x400001c085b8225b 0xd7b11fc38ff860ff

def z707 : W := mkw 0x190b186e8e8de0e8 0x7fbf9c7fffffe0f8

def z708 : W := mkw 0x5f20217fffb8a949 0x7f00007ffff00000

def z709 : W := mkw 0x2d3b742bac5565c5 0x150174038c7067c7

def z710 : W := mkw 0x590b39af3b35cbb3 0xa94ee7bc70779f07

def z711 : W := mkw 0x010b186e8a0de0a0 0x76bf187f8f8fe0f8

def z712 : W := mkw 0x070d8076d00efd00 0x78df807ff00fff00

def z713 : W := mkw 0x003fff3361200000 0xff1ffffffff00000

def z714 : W := mkw 0x407fdefaded82b5b 0x20ee003c00087fff

def z715 : W := mkw 0x007fff3b6b600000 0xff0e1ffffff00000

def z716 : W := mkw 0x180218880e8102fa 0x86201f800f8000ff

def z717 : W := mkw 0x2204841450529805 0x294e843c70779807

def z718 : W := mkw 0x1f0b186e9e8de9e8 0x76bf187f8f8fe0f8

def z719 : W := mkw 0x1994c6ee8e8ab65e 0xf640e7ff8f801f07

def z720 : W := mkw 0x009b5e80000756b6 0x80e17f80000fffff

def z721 : W := mkw 0x409fff41b5bf7ded 0x5f0e0043fff78000

def z722 : W := mkw 0x1d3b782bae8565e8 0x162178038f8067f8

def z723 : W := mkw 0x013de077e00ef400 0x78dfe07ff00fff00

def z724 : W := mkw 0x2a76d65c5c5b98c5 0x6dde947c7c7f98c7

def z725 : W := mkw 0x00c21e880a4102b6 0x80201f80000000ff

def z726 : W := mkw 0x007fff3b6b665400 0xff1ffffffff78000

def z727 : W := mkw 0x073de037f006fd00 0x384fe03ff007ff00

def z728 : W := mkw 0x0206945c584b9884 0x6dde947c7c7f98c7

def z729 : W := mkw 0x2a06945c5c5b98c5 0x6d0e147c7c7780c7

def z730 : W := mkw 0x07090066900efd00 0x20ce003c000fff00

def z731 : W := mkw 0x077dea77f20efd00 0x78dfe07ff00fff00

def z732 : W := mkw 0x173de077f28efd08 0x7adfe07ff38fff00

def z733 : W := mkw 0x1e36f8197e831de8 0x0e60f8007f801ff8

def z734 : W := mkw 0x0060273b6b600000 0xff0007fffff00000

def z735 : W := mkw 0x6274e79171721b17 0x8940e78070701f07

def z736 : W := mkw 0x073de077f00efd00 0x78dff47ff00fffc7

def z737 : W := mkw 0x18821e880a0102b6 0x80201f80000000ff

def z738 : W := mkw 0x077deb77f32efd00 0xffdfffffffffff00

def z739 : W := mkw 0x22f4e79171721e17 0x8940e78070701f07

def z740 : W := mkw 0x07421f4c9b6efd00 0x87c01f800fffff00

def z741 : W := mkw 0x2a06945cdcdbb8cd 0x7fde947fffff98c7

def z742 : W := mkw 0x073de077f00efd00 0xf8dffffff00fff00

def z743 : W := mkw 0x009fde80000756b6 0x80eee780000fffff

def z744 : W := mkw 0x2a96d65c5c5b9cc5 0x6dde947c7c7f98c7

def z745 : W := mkw 0x590b186e9e9de9e9 0x76bf187f8f8fe0f8

def z746 : W := mkw 0x4674e79171721f13 0x8940e78070701f07

def z747 : W := mkw 0x2a469e5c5e5b98c5 0x6dde947c7c7f98c7

def z748 : W := mkw 0x273de477f04efd04 0x78dfe07ff00fff00

def z749 : W := mkw 0x2a06945cdcdbb8cd 0x6dfe947c7c7ff8ff

def z750 : W := mkw 0x78021d880ff102ff 0x87201f800ff000ff

def z751 : W := mkw 0x2a796b67373b98c5 0x92c16b83838f98c7

def z752 : W := mkw 0x6a06b59de9e3b39e 0xb22f6bbf8387e738

def z753 : W := mkw 0x0806944c1c1b98c5 0x6dde947c7c7f98c7

def z754 : W := mkw 0x00ffde90404756b6 0x80ffff80000fffff

def z755 : W := mkw 0x073de077f00efd00 0x28cee03c700fff00

def z756 : W := mkw 0x007fff3b6b600000 0xffbffffffff860f8

def z757 : W := mkw 0x007b7f3b6b600000 0xff017ffffff00000

def z758 : W := mkw 0x0076f73b6b600000 0xff1ef7fffff00000

def z759 : W := mkw 0x073dc076c00ef400 0x70dfe07f800fff00

def z760 : W := mkw 0x007de13b6b600000 0xff1ffffffff00000

def z761 : W := mkw 0x2a994adc5c5cce73 0xed216bfc7c706738

def z762 : W := mkw 0x000b186a8e8d60e8 0x76bf187f8f8fe0f8

def z763 : W := mkw 0x073de177f12efd00 0xf9dfe7fff07fff00

def z764 : W := mkw 0x073de877f00efd20 0x78ffe87ff00fff38

def z765 : W := mkw 0x007fff3b6b600000 0xffdffffffff818c7

def z766 : W := mkw 0x2e06945c5c5b9dc5 0x6dde947c7c7f9fc7

def z767 : W := mkw 0x190b186e9e8de9e8 0x76ff187f8f8ffff8

def z768 : W := mkw 0x1909086e8e8ce068 0x76bf087f8f8fe038

def z769 : W := mkw 0x073de037e006f500 0x30dfe03f800fff00

def z770 : W := mkw 0x480231cd3d398bd3 0xeddef7fc7c7f9fc7

def z771 : W := mkw 0x00800080000756b6 0x80e0e780000fffff

def z772 : W := mkw 0x2a04805c5c5b98c5 0x6dde807c7c7f98c7

def z773 : W := mkw 0x001fde8000065612 0x80ffff80000fffff

def z774 : W := mkw 0x01090066900ce900 0x70df007f800fff00

def z775 : W := mkw 0x001fff1969600000 0xff1ffffffff00000

def z776 : W := mkw 0x4000218125b0025b 0xdff1ffc3fff87fff

def z777 : W := mkw 0x0734e077f00abd00 0x78dee07ff00f9f00

def z778 : W := mkw 0x3b8000c4949ffeff 0x00e00000000fffff

def z779 : W := mkw 0x2a06945cdc5bb8c5 0x7ddf947ffc7ff8c7

def z780 : W := mkw 0x180b186e0e8980e8 0x76bf187f8f8f80f8

def z781 : W := mkw 0x007fff3b6b600000 0xff0f6bfffff00000

def z782 : W := mkw 0x009fde880a0756b6 0x86ffff800f8fffff

def z783 : W := mkw 0x00796b3b6b600000 0xff11fffffff00000

def z784 : W := mkw 0x6a8000c4949fffff 0x00e00000000fffff

def z785 : W := mkw 0x190b186e9e8de8e8 0x7eff987fff8ff8f8

def z786 : W := mkw 0x021de055f00efd00 0x78dfe07ff00fff00

def z787 : W := mkw 0x00e021bb6b6756b6 0x7fe0007fffffffff

def z788 : W := mkw 0x0009008000044212 0x80ffff80000fffff

def z789 : W := mkw 0x19090066848de0e8 0x76bf187f8f8fe0f8

def z790 : W := mkw 0x187fff3b6b6100a0 0xff1ffffffff00000

def z791 : W := mkw 0x00602b3b6b600000 0xff000bfffff00000

def z792 : W := mkw 0x288216880c5102d7 0x850017800c7000c7

def z793 : W := mkw 0x330d8c32d2d6782d 0x1b618c03f3f0783f

def z794 : W := mkw 0x01092067a00ce100 0x709f607f800fe700

def z795 : W := mkw 0x009fdea2020756b6 0x92ffff83838fffff

def z796 : W := mkw 0x063de055700edd00 0x68dfe07c700fff00

def z797 : W := mkw 0x0000212b2b200000 0xff11fffffff00000

def z798 : W := mkw 0x4634e19171221f12 0x8840e38070001f00

def z799 : W := mkw 0x6a0021c5b5b8ab5b 0xdff1ffc3fff87fff

def z800 : W := mkw 0x013de077f00ce900 0x78dfe07ff00fff00

def z801 : W := mkw 0x07a23ef7f009abb6 0xf8201ffff00000ff

def z802 : W := mkw 0x007deb3b6b600000 0xff1febfffff00000

def z803 : W := mkw 0x2e36f4197c531dc5 0x0d40f4007c701fc7

def z804 : W := mkw 0x273de077f01efd05 0x78dfe07ff00fff07

def z805 : W := mkw 0x51796ba3a3a4633a 0x92216b8383806738

def z806 : W := mkw 0x2a06941c58539885 0x6d5e947c7c779807

def z807 : W := mkw 0x07292077f00ce900 0x78dfe07ff00fff00

def z808 : W := mkw 0x1909006e8e8de0e8 0x76bf007f8f8fe0f8

def z809 : W := mkw 0x478000c4949fffff 0x00e00000000fffff

def z810 : W := mkw 0x073de077f08efd08 0x7affe87ff38fff38

def z811 : W := mkw 0x073de077f00efd00 0x78ce007ff00fff00

def z812 : W := mkw 0x598000c4949fffff 0x00e00000000fffff

def z813 : W := mkw 0x00bfdeb2400756b6 0xa0ffffbc000fffff

def z814 : W := mkw 0x273de477f45efd45 0x7ddff47ffc7fffc7

def z815 : W := mkw 0x006b3f3b6b600000 0xff1f1ffffff00000

def z816 : W := mkw 0x00ffff3b6b621404 0xff1ffffffff00000

def z817 : W := mkw 0x22048454545a9845 0x6dde947c7c7f98c7

def z818 : W := mkw 0x00821e88084102b6 0x85201f800c7000ff

def z819 : W := mkw 0x2a06945c5c5b98c5 0xeddffffc7c7f98c7

def z820 : W := mkw 0x470021c5b5b8ab5b 0xdff1ffc3fff87fff

def z821 : W := mkw 0x007fff3b6b610084 0xff1ffffffff000c7

def z822 : W := mkw 0x073de077f00efd00 0x784ee07ff0079f00

def z823 : W := mkw 0x480000c49499abdb 0x00e00000000fffff

def z824 : W := mkw 0x590021c5b5b8ab5b 0xdff1ffc3fff87fff

def z825 : W := mkw 0x009fde90400756b6 0xe8fffffc700fffff

def z826 : W := mkw 0x2a06941c4c5390c5 0x6d1e947c7c7780c7

def z827 : W := mkw 0x173de877f20efd20 0x78dfe07ff00fff00

def z828 : W := mkw 0x2a069e5c5c5b98c5 0xedde9ffc7c7f98c7

def z829 : W := mkw 0x410921a3a1a4631a 0x92216b8383806738

def z830 : W := mkw 0x1d3b586e8e8de4e8 0x76bf187f8f8fe0f8

def z831 : W := mkw 0x0060213b6b600000 0xff00e7fffff00000

def z832 : W := mkw 0x473dc1b645b6d65b 0xa72e1fbc0ff780ff

def z833 : W := mkw 0x11f96ba3a3a4663a 0x92216b8383806738

def z834 : W := mkw 0x0724a077f00efd00 0x78de807ff00fff00

def z835 : W := mkw 0x007fff3b6b6750a4 0xfffffffffffff8ff

def z836 : W := mkw 0x227fff3b6b621004 0xff1ffffffff00000

def z837 : W := mkw 0x077de177f32efd00 0x7adfe07ff38fff00

def z838 : W := mkw 0x273de077f05efd01 0x79dfe07ff07fff00

def z839 : W := mkw 0x073dea77f00efd00 0xf8dfebfff00fff00

def z840 : W := mkw 0x190b1c6e8e8de0ec 0x76bf1c7f8f8fe0ff

def z841 : W := mkw 0x001fde80000542b2 0x80ffff80000fffff

def z842 : W := mkw 0x011de067b00efd00 0x78dfe07ff00fff00

def z843 : W := mkw 0x6a06945cdcdbb9cd 0x6dde947c7c7f98c7

def z844 : W := mkw 0x003ff53b69600000 0xff1ffffffff00000

def z845 : W := mkw 0x05f96ba3a3246732 0x92216b8383806738

def z846 : W := mkw 0x07092067b00efd00 0x78dfe07ff00fff00

def z847 : W := mkw 0x003dc03240065400 0x20dfe03c000fff00

def z848 : W := mkw 0x190b186e8e8de0e8 0x76ae007f8f8fe0f8

def z849 : W := mkw 0x00994a80000756b6 0x80f1ff80000fffff

def z850 : W := mkw 0x0009212321200000 0xff1ffffffff00000

def z851 : W := mkw 0x007fff3b6b644400 0xff1ffffffff06700

def z852 : W := mkw 0x00ffff3b6b6754a4 0xffdfffffffffff00

def z853 : W := mkw 0x58421f880ff102fb 0x87201f800ff000ff

def z854 : W := mkw 0x6f20217ffdf8a949 0x7f00007ffff00000

def z855 : W := mkw 0x000000448488a048 0x76bf187f8f8fe0f8

def z856 : W := mkw 0x0002108000010292 0x80ffff80000fffff

def z857 : W := mkw 0x06048054500a9d00 0x68de807c700f9f00

def z858 : W := mkw 0x031dc076d00efc00 0x78dfe07ff00fff00

def z859 : W := mkw 0x0002310929200000 0xff1ffffffff00000

def z860 : W := mkw 0x0096d68000031696 0x80ffff80000fffff

def z861 : W := mkw 0x190b186e8e8de0e8 0x76ff9c7f8f8ff8ff

def z862 : W := mkw 0x073dc0364006d400 0x200f603c0007e700

def z863 : W := mkw 0x023de077700edc00 0x78dfe07ff00fff00

def z864 : W := mkw 0x45796ba3a3a4671a 0x92216b8383806738

def z865 : W := mkw 0x009fde88080756b6 0xe4fffffc0c0fffff

def z866 : W := mkw 0x190b186e8a8de0a8 0x72bf087f838fe038

def z867 : W := mkw 0x11090866868ce068 0x76bf187f8f8fe0f8

def z868 : W := mkw 0x22048450d4da384d 0x5ff19c43fff878ff

def z869 : W := mkw 0x023de077f00ab900 0x78dfe07ff00fff00

def z870 : W := mkw 0x007de73b6b600000 0xff1fe7fffff00000

def z871 : W := mkw 0x007fff3b6b6754a0 0xfffffffffffffff8

def z872 : W := mkw 0x009fdea2000756b6 0xf0ffffff800fffff

def z873 : W := mkw 0x190b1c6e8ecde0e8 0x77bf1c7f8fffe0f8

def z874 : W := mkw 0x1974e755e5ede0e8 0x89a0e780707fe0f8

def z875 : W := mkw 0x45b96ba3a1a4673a 0x92216b8383806738

def z876 : W := mkw 0x110b182a8a8560a8 0x76bf187f8f8fe0f8

def z877 : W := mkw 0x001fde8000031296 0x80ffff80000fffff

def z878 : W := mkw 0x00000080000542b2 0x80f1ff80000fffff

def z879 : W := mkw 0x40002181b5b02b5b 0x9f61ff83fff07fff

def z880 : W := mkw 0x1f3de077f48efd48 0x78dfe07ff00fff00

def z881 : W := mkw 0x071dc066900efd00 0x70dfe07f800fff00

def z882 : W := mkw 0x194b1e6e8ecde0e8 0x76bf187f8f8fe0f8

def z883 : W := mkw 0x001fff2b2b200000 0xff1ffffffff00000

def z884 : W := mkw 0x173de077f08efd28 0x78ffe07ff00fff38

def z885 : W := mkw 0x473de177f5befd49 0x7fdff47fffffffc7

def z886 : W := mkw 0x073de677f00efd00 0xf8dfe7fff00fff00

def z887 : W := mkw 0x3b06945cdcdbb8cd 0x6dde947c7c7f98c7

def z888 : W := mkw 0x4204a19171321b13 0x8940e78070701f07

def z889 : W := mkw 0x001dc044000ed400 0x60dfe07c000fff00

def z890 : W := mkw 0x190b186e8e8de0e8 0xf6bfffff8f8fe0f8

def z891 : W := mkw 0x280694184c5310c5 0x6dde947c7c7f98c7

def z892 : W := mkw 0x190b186e8e8de0e8 0x762e187f8f8780f8

def z893 : W := mkw 0x580218880e9102fb 0x062018000f8000ff

def z894 : W := mkw 0x2206941858531885 0x6dde947c7c7f98c7

def z895 : W := mkw 0x0070633b6b600000 0xff0063fffff00000

def z896 : W := mkw 0x073de077f49efd49 0x7ffffc7fffffffff

def z897 : W := mkw 0x004f9f3a4b600000 0xff1f9ffffff00000

def z898 : W := mkw 0x28821e88084102b6 0x80201f80000000ff

def z899 : W := mkw 0x000021c135380a53 0xdff1ffc3fff87fff

def z900 : W := mkw 0x473de077f49efd49 0x78dfe07ff00fff00

def z901 : W := mkw 0x006b393b6b600000 0xff1ffffffff00000

def z902 : W := mkw 0x080b186e8e89a0c8 0x76bf187f8f8fe0f8

def z903 : W := mkw 0x007fff3b6b621000 0xffdfffffffff9800

def z904 : W := mkw 0x473de177f13efd01 0x79dfe07ff07fff00

def z905 : W := mkw 0x007fff3b6b600000 0xffdffffffff87f00

def z906 : W := mkw 0x073de077f41efd41 0x7ddfe07ffc7fff00

def z907 : W := mkw 0x580219880fa102fa 0x86201b800f8000f8

def z908 : W := mkw 0x001dc01040065400 0x68dfe07c700fff00

def z909 : W := mkw 0x009b5a80000546b2 0x80ffff80000fffff

def z910 : W := mkw 0x68421f880ff102df 0x87201f800ff000ff

def z911 : W := mkw 0x009dca8000065632 0x80ffff80000fffff

def z912 : W := mkw 0x2206945c585a9805 0x6dde947c7c7f9807

def z913 : W := mkw 0x2a048054541b98c5 0x6dde947c7c7f98c7

def z914 : W := mkw 0x190b186e8e8de0e8 0x32af083f838fe0f8

def z915 : W := mkw 0x2a02145c5c5988c5 0x6d9e147c7c7f80c7

def z916 : W := mkw 0x007fff3b6b600000 0xff0ee7fffff00000

def z917 : W := mkw 0x071dc054d00efd00 0x68dfe07c700fff00

def z918 : W := mkw 0x0000008000031296 0x80f1ff80000fffff

def z919 : W := mkw 0x0074e73b6b600000 0xff11fffffff00000

def z920 : W := mkw 0x198b1e6e8e8de0ec 0x76bf187f8f8fe0f8

def z921 : W := mkw 0x007fff3b6b6540a0 0xff1ffffffff78000

def z922 : W := mkw 0x06bfde90400756b6 0x80ffff80000fffff

def z923 : W := mkw 0x009dc080000756b6 0x80ffff80000fffff

def z924 : W := mkw 0x008b1880000756b6 0x80ffff80000fffff

def z925 : W := mkw 0x68821f880df102ff 0x87201f800ff000ff

def z926 : W := mkw 0x199b5a6e8e8de4e8 0x76bf187f8f8fe0f8

def z927 : W := mkw 0x0806945c5c5988c1 0x6dde947c7c7f98c7

def z928 : W := mkw 0x22069454505b9885 0x69de947c707f98c7

def z929 : W := mkw 0x073de077f40efd40 0x7cdff07ffc0fffc0

def z930 : W := mkw 0x001fd48000075696 0x80ffff80000fffff

def z931 : W := mkw 0x073de177f12efd00 0xfadfebfff38fff00

def z932 : W := mkw 0x190b182e8a85e0a8 0x32bf183f838fe0f8

def z933 : W := mkw 0x6a0000c49498ab5b 0x00e0000000087fff

def z934 : W := mkw 0x009fde80000756b6 0x80ef6b80000fffff

def z935 : W := mkw 0x229fde90404756b6 0x80ffff80000fffff

def z936 : W := mkw 0x073dc0365006dd00 0x204e003c00079f00

def z937 : W := mkw 0x277de777f17efd05 0xf9dfe7fff07fff07

def z938 : W := mkw 0x009fde90404756b6 0x89ffff80707fffff

def z939 : W := mkw 0x2a06941c48439084 0x6dde947c7c7f98c7

def z940 : W := mkw 0x2806945c4c5980c5 0x6d9e947c7c7f80c7

def z941 : W := mkw 0x420000c4949abb5b 0x00e00000000fffff

def z942 : W := mkw 0x0634e055f00abd00 0x78dfe07ff00fff00

def z943 : W := mkw 0x007fff3b6b631084 0xff1ffffffff78000

def z944 : W := mkw 0x110908268284e028 0x322f083f8387e038

def z945 : W := mkw 0x0076ff3b6b600000 0xff00fffffff00000

def z946 : W := mkw 0x007b7b2b2b200000 0xff1ffffffff00000

def z947 : W := mkw 0x1902106e8e89a0c8 0x76bf187f8f8fe0f8

def z948 : W := mkw 0x1902106e8e8de0e8 0x76be107f8f8fe0f8

def z949 : W := mkw 0x680214880cd102df 0x052014000c7000ff

def z950 : W := mkw 0x42002155f5b8a949 0x7f00007ffff00000

def z951 : W := mkw 0x0046bf196b600000 0xff1ffffffff00000

def z952 : W := mkw 0x110b1866828de0a8 0x72bf187f838fe0f8

def z953 : W := mkw 0x470000c49498ab5b 0x00e0000000087fff

def z954 : W := mkw 0x38821e880ed102ff 0x87201f800ff000ff

def z955 : W := mkw 0x189fde880a0756b6 0x80ffff80000fffff

def z956 : W := mkw 0x00ffff3b6b6754a4 0xffdfffffffff98c7

def z957 : W := mkw 0x188218880e8102fe 0x062018000f8000ff

def z958 : W := mkw 0x073de077f00efd00 0x7ddff47ffc7fff00

def z959 : W := mkw 0x117fff3b6b644020 0xff1ffffffff00000

def z960 : W := mkw 0x2a06945cdc5bb9c5 0x6dde947c7c7fffc7

def z961 : W := mkw 0x590000c49498ab5b 0x00e0000000087fff

def z962 : W := mkw 0x073de0376006d500 0x200e603c00078700

def z963 : W := mkw 0x007de73361600000 0xff1ffffffff00000

def z964 : W := mkw 0x287fff3b6b610084 0xff1ffffffff00000

def z965 : W := mkw 0x00869e80000312b6 0x80ffff80000fffff

def z966 : W := mkw 0x2a02105c5c5b98c5 0x6dde107c7c7f98c7

def z967 : W := mkw 0x073de477f00efd04 0x78dfe47ff00fff07

def z968 : W := mkw 0x007b7b3b6b600000 0xff1f7bfffff00000

def z969 : W := mkw 0x00800080000756b6 0x80e16b80000fffff

def z970 : W := mkw 0x191b5a6e8e8de0e8 0xf6bf7bff8f8fe0f8

def z971 : W := mkw 0x073de477f04efd00 0x79dfe47ff07fff00

def z972 : W := mkw 0x190b186e9e9de8e9 0x7fbf187fffffe0f8

def z973 : W := mkw 0x01090066800ce000 0x70dfe07f800fff00

def z974 : W := mkw 0x080b184c8c8de0e8 0x76bf187f8f8fe0f8

def z975 : W := mkw 0x190b182e0a05c0a0 0x76bf187f8f8fe0f8

def z976 : W := mkw 0x05090066800ce500 0x709f007f800fe700

def z977 : W := mkw 0x003ff93b6b200000 0xff1ffffffff00000

def z978 : W := mkw 0x00ffdeba4a4756b6 0xedfffffc7c7fffff

def z979 : W := mkw 0x009fdeaa0a0756b6 0xa0ffffbc000fffff

def z980 : W := mkw 0x6294e79171721f17 0x8940e78070701f07

def z981 : W := mkw 0x067fff3b6b621400 0xff1ffffffff00000

def z982 : W := mkw 0x2e36d45c5c5b9cc5 0x6dde947c7c7f98c7

def z983 : W := mkw 0x00ffdeba4a4756b6 0xf6ffffff8f8fffff

def z984 : W := mkw 0x009dc68000065616 0x80ffff80000fffff

def z985 : W := mkw 0x073dc076500edc00 0x68dfe07c700fff00

def z986 : W := mkw 0x0a06905c5c1b98c1 0x6dde947c7c7f98c7

def z987 : W := mkw 0x06f4e79171621f16 0x8940e78070701f07

def z988 : W := mkw 0x009fde88084756b6 0x85ffff800c7fffff

def z989 : W := mkw 0x05bfdea2000756b6 0x80ffff80000fffff

def z990 : W := mkw 0x1802184c8e89a0e8 0x76bf187f8f8fe0f8

def z991 : W := mkw 0x0634e01570029d00 0x284ee03c70079f00

def z992 : W := mkw 0x07292077f00efd00 0x78df007ff00fff00

def z993 : W := mkw 0x40002181a1a0231a 0xdff1ffc3fff87fff

def z994 : W := mkw 0x40f4e79171721f17 0x8940e78070701f07

def z995 : W := mkw 0x030da077f00ef900 0x78dfe07ff00fff00

def z996 : W := mkw 0x119fdea2020756b6 0x80ffff80000fffff

def z997 : W := mkw 0x05396027a004e500 0x300f603f8007e700

def z998 : W := mkw 0x00002045b008a900 0x78dfe07ff00fff00

def z999 : W := mkw 0x00904280000756b6 0x80e06380000fffff

def z1000 : W := mkw 0x2f3de077f41efd41 0x78dfe07ff00fff00

def z1001 : W := mkw 0x197b5a6e8e8de0e8 0x76bf187f8f8fe0f8

def z1002 : W := mkw 0x288214880c5102f7 0x052014000c7000ff

def z1003 : W := mkw 0x073de077f00efd00 0x780f607ff007e700

def z1004 : W := mkw 0x2a06945c5c5b98c5 0x29ce843c707f98c7

def z1005 : W := mkw 0x190b186e9e9de8e9 0x76ff187f8f8ff8ff

def z1006 : W := mkw 0x0066bf3b6b600000 0xff1e9ffffff00000

def z1007 : W := mkw 0x080b186e0e0dc0e0 0x76bf187f8f8fe0f8

def z1008 : W := mkw 0x18821a880e8102fa 0x86201b800f8000f8

def z1009 : W := mkw 0x4000218131300b13 0xdff1ffc3fff87fff

def z1010 : W := mkw 0x3b0b186e9e9de8e9 0x76bf187f8f8fe0f8

def z1011 : W := mkw 0x007fff3b6b644020 0xff3ffffffff06038

def z1012 : W := mkw 0x480231cdada9a3da 0xf6bf7bff8f8fe7f8

def z1013 : W := mkw 0x053de077e00ce500 0x789fe07ff00fe700

def z1014 : W := mkw 0x073dc036c006f500 0x200e003c0007e700

def z1015 : W := mkw 0x007fff3b6b644000 0xff9fffffffffe000

def z1016 : W := mkw 0x2a069c5c5c5b98e5 0x6dfe9c7c7c7f98ff

def z1017 : W := mkw 0x0004a11161200000 0xff1ffffffff00000

def z1018 : W := mkw 0x003de073f00e7d00 0x78dfe07ff00fff00

def z1019 : W := mkw 0x00821e80000756b6 0x80f1ff80000fffff

def z1020 : W := mkw 0x0094c680000756b6 0x80f1ff80000fffff

def z1021 : W := mkw 0x2a06945c5cdb98cd 0x6ffe9c7c7fff98ff

def z1022 : W := mkw 0x053de033e0067500 0x78dfe07ff00fff00

def z1023 : W := mkw 0x063de077700a9d00 0x78dfe07ff00f9f00

def z1024 : W := mkw 0x2a04845c5c5a9845 0x6dde847c7c7f9807

def z1025 : W := mkw 0x000f9c80000752b6 0x80ffff80000fffff

def z1026 : W := mkw 0x077de177f16efd00 0x79dfe07ff07fff00

def z1027 : W := mkw 0x46b4e79171321f17 0x8940e78070701f07

def z1028 : W := mkw 0x009fde80000756b6 0xd6ffffc38f8fffff

def z1029 : W := mkw 0x010b1866848de0e8 0x76bf187f8f8fe0f8

def z1030 : W := mkw 0x1909006e8e8ce048 0x76bf187f8f8fe0f8

def z1031 : W := mkw 0x001fde3a4a400000 0xff1ffffffff00000

def z1032 : W := mkw 0x00ffff3b6b644420 0xff1ffffffff00000

def z1033 : W := mkw 0x7b0000c4949ffbff 0x00e00000000fffff

def z1034 : W := mkw 0x1902186e8e89a0e8 0x76be187f8f8f80f8

def z1035 : W := mkw 0x073de077f41efd41 0x78dfe07ff00fffc7

def z1036 : W := mkw 0x7b00217ffff8a949 0x7f00007ffff00000

def z1037 : W := mkw 0x073dc076d00efd00 0x70df007f800fff00

def z1038 : W := mkw 0x0066b53b6b600000 0xff1ffffffff00000

def z1039 : W := mkw 0x5f0000c4949ffffb 0x00e00000000fffff

def z1040 : W := mkw 0x073de177f53efd41 0xffdfffffffffffc7

def z1041 : W := mkw 0x2a048454545b98c5 0x69de847c707f98c7

def z1042 : W := mkw 0x1902104c8c8de0e8 0x76bf187f8f8fe0f8

def z1043 : W := mkw 0x02048054500a9800 0x68dfe07c700fff00

def z1044 : W := mkw 0x40f96ba3a3a4673a 0x92216b8383806738

def z1045 : W := mkw 0x2a16d65c5c5b98c5 0xeddef7fc7c7f98c7

def z1046 : W := mkw 0x3a069c5cdedbb8ed 0x7fff9c7ffffff8ff

def z1047 : W := mkw 0x2a06945c5c5b98c5 0x7fdf9c7fffff98c7

def z1048 : W := mkw 0x190b186e8e8de0e8 0x762f087f8f87e038

def z1049 : W := mkw 0x2802144c1c5988c5 0x6dde947c7c7f98c7

def z1050 : W := mkw 0x01090066800ef400 0x70df007f800fff00

def z1051 : W := mkw 0x00ffff3b6b6100a4 0xff1ffffffff00000

def z1052 : W := mkw 0x3a06945c5cdb98ed 0x6dfe947c7c7f98ff

def z1053 : W := mkw 0x41002167b5b8a949 0x7f00007ffff00000

def z1054 : W := mkw 0x073de077e00ef500 0x709f607f800fe700

def z1055 : W := mkw 0x00623f3b6b600000 0xff11fffffff00000

def z1056 : W := mkw 0x51996ba3a3a4673a 0x92216b8383806738

def z1057 : W := mkw 0x2f06945cdc5bb9c5 0x6dde947c7c7f98c7

def z1058 : W := mkw 0x007fff3b6b621004 0xff5ffffffff01807

def z1059 : W := mkw 0x3b9fde3e4a47d4a4 0x200e003c00078000

def z1060 : W := mkw 0x00dfde880a4756b6 0x80ffff80000fffff

def z1061 : W := mkw 0x077de377f12efd00 0xf8dfe3fff00fff00

def z1062 : W := mkw 0x190b186e8e9de0e9 0x77bf1c7f8fffe0ff

def z1063 : W := mkw 0x19ffde3e4a47d4a4 0x200e003c00078000

def z1064 : W := mkw 0x073de0377006dd00 0x785fe07ff0079f00

def z1065 : W := mkw 0x007def3b6b600000 0xff01effffff00000

def z1066 : W := mkw 0x180b182a0e8540e8 0x76bf187f8f8fe0f8

def z1067 : W := mkw 0x001fd880000756b2 0x80ffff80000fffff

def z1068 : W := mkw 0x073de077f01efd01 0x79dfe47ff07fff07

def z1069 : W := mkw 0x473de177f5befd49 0x7ffff87ffffffff8

def z1070 : W := mkw 0x4800214dbdb8a949 0x7f00007ffff00000

def z1071 : W := mkw 0x0206945c5c5a9841 0x6dde947c7c7f98c7

def z1072 : W := mkw 0x090b106e8c8de0c8 0x76bf187f8f8fe0f8

def z1073 : W := mkw 0x07ffde3e4a47d4a4 0x200e003c00078000

def z1074 : W := mkw 0x009dca80000756b6 0x80ffeb80000fffff

def z1075 : W := mkw 0x073de077f48efd48 0x78ffe07ff00ffff8

def z1076 : W := mkw 0x00ffdea2020756b6 0x80ffff80000fffff

def z1077 : W := mkw 0x07396077f00ced00 0x789f607ff00fe700

def z1078 : W := mkw 0x000021c1b1282b12 0xdff1ffc3fff87fff

def z1079 : W := mkw 0x073de177f5aefd48 0xfffffffffffffff8

def z1080 : W := mkw 0x0704a055f00efd00 0x78dfe07ff00fff00

def z1081 : W := mkw 0x190b182e8a85e0a8 0x763f187f8f87e038

def z1082 : W := mkw 0x11090862969c6869 0x5ff19c43fff878ff

def z1083 : W := mkw 0x00821e880a0102b6 0x86201f800f8000ff

def z1084 : W := mkw 0x0004808000021212 0x80ffff80000fffff

def z1085 : W := mkw 0x00869480000756b6 0x80ffff80000fffff

def z1086 : W := mkw 0x191b586e8e8de4e8 0x76bf787f8f8fe7f8

def z1087 : W := mkw 0x2a02105c5c5988c1 0x6dde947c7c7f98c7

def z1088 : W := mkw 0x6a002145b5b8a949 0x5f000043fff00000

def z1089 : W := mkw 0x6f0000c4949fffdf 0x00e00000000fffff

def z1090 : W := mkw 0x390b1c6e8ecde0ec 0x76bf187f8f8fe0f8

def z1091 : W := mkw 0x28c21f880f7102f7 0x87201f800ff000ff

def z1092 : W := mkw 0x110b186e8a8ce028 0x76bf187f8f8fe038

def z1093 : W := mkw 0x07048054d00efd00 0x20ce003c000fff00

def z1094 : W := mkw 0x410000c4949ceb5b 0x00e00000000fffff

def z1095 : W := mkw 0x280214880c5102d7 0x85201f800c7000ff

def z1096 : W := mkw 0x073de877f20efd00 0x7adfe87ff38fff00

def z1097 : W := mkw 0x007fff3b6b621400 0xff5ffffffff01f00

def z1098 : W := mkw 0x073de077f00efd00 0x78fff87ff00ffff8

def z1099 : W := mkw 0x073de077700edd00 0x68dee07c700f9f00

def z1100 : W := mkw 0x18c21f880fe102fe 0x87201f800ff000ff

def z1101 : W := mkw 0x053de067a00ef500 0x70dfe07f800fff00

def z1102 : W := mkw 0x009dc680000756b6 0x80ffe780000fffff

def z1103 : W := mkw 0x008b1e80000542b6 0x80ffff80000fffff

def z1104 : W := mkw 0x0076f71969600000 0xff1ffffffff00000

def z1105 : W := mkw 0x40c21f880ff102ff 0x87201f800ff000ff

def z1106 : W := mkw 0x190b186e8e8de0e8 0x76fff87f8f8ffff8

def z1107 : W := mkw 0x0020213361200000 0xff11fffffff00000

def z1108 : W := mkw 0x28023449bc5929c5 0x5dd1f443fc787fc7

def z1109 : W := mkw 0x077def77f36efd00 0xfbdfeffff3ffff00

def z1110 : W := mkw 0x0060213b6b600000 0xff001ffffff00000

def z1111 : W := mkw 0x000021c1a5a8225a 0xdff1ffc3fff87fff

def z1112 : W := mkw 0x073dc076d00efd00 0x20dfe03c000fff00

def z1113 : W := mkw 0x000694585c5b18c5 0x6dde947c7c7f98c7

def z1114 : W := mkw 0x47002145b5b8a949 0x5f000043fff00000

def z1115 : W := mkw 0x0096d680000756b6 0x80fef780000fffff

def z1116 : W := mkw 0x007deb3363200000 0xff1ffffffff00000

def z1117 : W := mkw 0x59002145b5b8a949 0x5f000043fff00000

def z1118 : W := mkw 0x047fff3b6b600500 0xff1ffffffff00700

def z1119 : W := mkw 0x6634e59171721f17 0x8940e78070701f07

def z1120 : W := mkw 0x073de077f48efd48 0x7edfe07fff8fff00

def z1121 : W := mkw 0x2a04805c5c5a9841 0x6dde947c7c7f98c7

def z1122 : W := mkw 0x01090066808ce008 0x72bf087f838fe038

def z1123 : W := mkw 0x2a069c5c5e5b98c5 0x6fde9c7c7fff98c7

def z1124 : W := mkw 0x19090866868de0e8 0x72bf087f838fe0f8

def z1125 : W := mkw 0x08821e880c0102f6 0x84201f800c0000ff

def z1126 : W := mkw 0x021dc0144006d400 0x20dfe03c000fff00

def z1127 : W := mkw 0x009dce80000756b6 0x80e1ef80000fffff

def z1128 : W := mkw 0x2a02104c1c1b98c5 0x6dde947c7c7f98c7

def z1129 : W := mkw 0x02069454541b98c5 0x6dde947c7c7f98c7

def z1130 : W := mkw 0x190b182e8e85e0e8 0x362f183f8f87e0f8

def z1131 : W := mkw 0x390b1c6e9edde8ed 0x7fff9c7ffffff8ff

def z1132 : W := mkw 0x010b186e8e8ce048 0x76bf187f8f8fe0f8

def z1133 : W := mkw 0x073de037e006f500 0x781fe07ff007e700

def z1134 : W := mkw 0x0214c054500a9c00 0x68dee07c700f9f00

def z1135 : W := mkw 0x073de0377006dd00 0x28dfe03c700fff00

def z1136 : W := mkw 0x05396067b00ced00 0x78dfe07ff00fff00

def z1137 : W := mkw 0x073de077f00efd00 0x30cf603f800fff00

def z1138 : W := mkw 0x07000044900efd00 0x60de007c000fff00

def z1139 : W := mkw 0x2a06941c58539885 0x29de943c707f98c7

def z1140 : W := mkw 0x01194066800ce400 0x709f607f800fe700

def z1141 : W := mkw 0x0096de80000756b6 0x80e0ff80000fffff

def z1142 : W := mkw 0x1d0b186e8e8de5e8 0x76bf187f8f8fe7f8

def z1143 : W := mkw 0x58821f880fb102ff 0x87201f800ff000ff

def z1144 : W := mkw 0x173de877f68efd68 0x7efff87fff8ffff8

def z1145 : W := mkw 0x073de0376006d400 0x78dfe07ff00fff00

def z1146 : W := mkw 0x177deb77f3aefd28 0xfaffebfff38fff38

def z1147 : W := mkw 0x2a06945c5c5b98c5 0x6ddff47c7c7fffc7

def z1148 : W := mkw 0x2a06945c585b9885 0x69de847c707f9807

def z1149 : W := mkw 0x02048054501a9801 0x69de847c707f9807

def z1150 : W := mkw 0x190b182e0e85c0e8 0x763f187f8f8780f8

def z1151 : W := mkw 0x073de077f00efd00 0x7edff87fff8fff00

def z1152 : W := mkw 0x07bde677f00efd04 0x78dfe07ff00fff00

def z1153 : W := mkw 0x6a60217ffff8a949 0x7f00007ffff00000

def z1154 : W := mkw 0x073dc076d00efd00 0x68de807c700fff00

def z1155 : W := mkw 0x473de177f1aefd08 0x7adfe07ff38fff00

def z1156 : W := mkw 0x0000004414188841 0x6dde947c7c7f98c7

def z1157 : W := mkw 0x0204a055700a9900 0x68dee07c700f9f00

def z1158 : W := mkw 0x077de677f04efd00 0x78dfe07ff00fff00

def z1159 : W := mkw 0x2a16d45c5c5b9cc5 0x6ddef47c7c7f9fc7

def z1160 : W := mkw 0x057fff3b6b644400 0xff1ffffffff00000

def z1161 : W := mkw 0x453961a3a1246712 0x9001638380006700

def z1162 : W := mkw 0x0806945c4c4b90c4 0x6dde947c7c7f98c7

def z1163 : W := mkw 0x073dc0364006d400 0x20ce003c000fff00

def z1164 : W := mkw 0x007fff3b6b6100a0 0xff3ffffffff000f8

def z1165 : W := mkw 0x009fde80000756b6 0xcdffffc07c7fffff

def z1166 : W := mkw 0x009fde98484756b6 0xa0ffffbc000fffff

def z1167 : W := mkw 0x007fff3b6b610080 0xff9fffffffff80c0

def z1168 : W := mkw 0x077de777f16efd00 0xffdfffffffffff00

def z1169 : W := mkw 0x420481d455ba9a5b 0xeffe9ffc7fff98ff

def z1170 : W := mkw 0x007fff3b6b675484 0xffdfffffffffffc7

def z1171 : W := mkw 0x009b5a80000756b6 0x80ff7b80000fffff

def z1172 : W := mkw 0x2a06941c5c5398c5 0x2d4e943c7c7798c7

def z1173 : W := mkw 0x004b3f2b2b600000 0xff1ffffffff00000

def z1174 : W := mkw 0x001dc02200065400 0x70dfe07f800fff00

def z1175 : W := mkw 0x0734e055f00efd00 0x68dee07c700fff00

def z1176 : W := mkw 0x073dc0364006d400 0x204ee03c00079f00

def z1177 : W := mkw 0x400021c5b5b8ab5b 0xffffffffffffffff

def z1178 : W := mkw 0x2a06945c5c5b98c5 0x6d4e847c7c779807

def z1179 : W := mkw 0x3a069c5c5e5b98e5 0x6dde947c7c7f98c7

def z1180 : W := mkw 0x063de03370065d00 0x78dfe07ff00fff00

def z1181 : W := mkw 0x390b186e8e9de0ed 0x76bf187f8f8fe0ff

def z1182 : W := mkw 0x190b1e6e8e8de0e8 0xf6bf1fff8f8fe0f8

def z1183 : W := mkw 0x4760217ffff8a949 0x7f00007ffff00000

def z1184 : W := mkw 0x3a06945c5edb98cd 0x6fde947c7fff98c7

def z1185 : W := mkw 0x0000008000065612 0x80f1ff80000fffff

def z1186 : W := mkw 0x0724a077f00ab900 0x78dfe07ff00fff00

def z1187 : W := mkw 0x0000211969600000 0xff11fffffff00000

def z1188 : W := mkw 0x2a06945c5c5b98c5 0x6dce007c7c7f98c7

def z1189 : W := mkw 0x5960217ffff8a949 0x7f00007ffff00000

def z1190 : W := mkw 0x07396067b00efd00 0x70df607f800fff00

def z1191 : W := mkw 0x289fde88084756b6 0x80ffff80000fffff

def z1192 : W := mkw 0x2affde3e4a47d4a4 0x200e003c00078000

def z1193 : W := mkw 0x073de177f12efd00 0x7fdfe07fffffff00

def z1194 : W := mkw 0x410901e685bce25b 0xf7bf1fff8fffe0ff

def z1195 : W := mkw 0x0060213b6b600000 0xff016bfffff00000

def z1196 : W := mkw 0x2a869e5c5c5b98e5 0x6dde947c7c7f98c7

def z1197 : W := mkw 0x473de177f5befd49 0xffdfffffffffff00

def z1198 : W := mkw 0x000000c094982a5b 0xdff1ffc3fff87fff

def z1199 : W := mkw 0x390b186e8edde0e9 0x77bf187f8fffe0f8

def z1200 : W := mkw 0x2a06945c5c5b98c5 0x6dff9c7c7c7ff8ff

def z1201 : W := mkw 0x553969a3a3a4673a 0x92216b8383806738

def z1202 : W := mkw 0x011dc0260006d400 0x20dfe03c000fff00

def z1203 : W := mkw 0x02048054500edc00 0x68de807c700fff00

def z1204 : W := mkw 0x07bdea77f00efd20 0x78dfe07ff00fff00

def z1205 : W := mkw 0x480211880db102db 0x87201f800ff000ff

def z1206 : W := mkw 0x00ffff3b6b6754a4 0xffbfffffffffe0f8

def z1207 : W := mkw 0x18023849be8929e8 0x5ef1f843ff887ff8

def z1208 : W := mkw 0x009fdeba4a4756b6 0xffffffffffffffff

def z1209 : W := mkw 0x000fbd3b6b600000 0xff1ffffffff00000

def z1210 : W := mkw 0x02048054d00ab900 0x68de807c700fff00

def z1211 : W := mkw 0x680215880d7102d7 0x850017800c7000c7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z6])],[(0,[z8,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z9]),(0,[z0,z1,z2,z4,z10,z5,z6]),(0,[z0,z11,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z12]),(0,[z0,z1,z13,z2,z4,z14,z6])],[(0,[z15,z16,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z17,z4,z5,z6]),(0,[z0,z1,z2,z18,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z19]),(0,[z0,z1,z2,z20,z5,z21,z6]),(0,[z0,z1,z2,z4,z5,z22,z6]),(0,[z23,z0,z1,z2,z4,z5,z24])],[(0,[z0,z1,z2,z4,z5,z6,z25]),(0,[z0,z1,z2,z4,z26,z5,z6]),(0,[z16,z0,z27,z1,z2,z5,z6]),(1,[z0,z1,z28,z4,z5,z6])],[(0,[z0,z1,z29,z2,z4,z5,z6]),(0,[z30,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z5,z6]),(0,[z32,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z33,z4,z5,z6])],[(0,[z34,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z5,z6]),(0,[z35,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z36,z2,z37,z5,z6])],[(0,[z0,z1,z38,z2,z4,z5,z6])],[(0,[z39,z1,z2,z4,z5,z6,z40]),(0,[z0,z1,z2,z41,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z42,z6]),(0,[z0,z1,z2,z4,z5,z6,z43]),(0,[z0,z1,z36,z37,z4,z5,z6])]],
   [[(0,[z0,z1,z44,z2,z4,z5,z6]),(0,[z0,z1,z2,z45,z4,z5,z6]),(0,[z0,z46,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z47,z5,z6]),(0,[z0,z1,z2,z4,z5,z48,z6]),(0,[z0,z1,z49,z4,z5,z50,z6]),(1,[z0,z1,z2,z33,z5,z6])],[(0,[z0,z1,z51,z2,z4,z5,z6])],[(0,[z0,z52,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z53,z4,z5,z6]),(0,[z54,z0,z1,z2,z4,z5,z40]),(0,[z0,z1,z2,z4,z5,z6,z55]),(0,[z0,z1,z2,z4,z5,z56,z6]),(0,[z0,z1,z2,z4,z5,z50,z6]),(0,[z0,z1,z2,z57,z5,z21,z6]),(0,[z0,z1,z2,z4,z5,z58,z6]),(0,[z0,z59,z1,z2,z4,z5,z6])],[(0,[z60,z0,z1,z2,z4,z5,z6]),(0,[z61,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z36,z49,z4,z5,z6]),(0,[z62,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z63,z6]),(0,[z54,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z64,z6]),(0,[z65,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z66,z2,z4,z5,z6]),(0,[z0,z1,z2,z67,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z68,z6]),(0,[z0,z1,z2,z4,z5,z6,z69])],[(0,[z0,z1,z2,z4,z5,z70,z6]),(0,[z0,z1,z28,z4,z71,z5,z6]),(0,[z0,z1,z2,z4,z5,z72,z6])],[(0,[z73,z0,z1,z2,z4,z5,z6]),(0,[z0,z74,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z75,z5,z76,z6]),(0,[z0,z1,z2,z77,z4,z5,z6])]],
   [[(0,[z78,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z79,z5,z6]),(0,[z0,z1,z2,z4,z5,z80,z6]),(0,[z81,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z82])],[(0,[z83,z1,z38,z2,z4,z5,z6]),(0,[z84,z1,z2,z85,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z86])],[(0,[z39,z54,z1,z2,z4,z5,z6]),(0,[z0,z87,z1,z4,z75,z5,z6]),(0,[z88,z0,z1,z2,z4,z5,z6]),(0,[z89,z0,z2,z4,z90,z5,z6])],[(0,[z91,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z40]),(0,[z0,z27,z1,z2,z71,z5,z6]),(0,[z92,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z93,z6]),(0,[z0,z1,z2,z4,z5,z6,z94]),(0,[z0,z1,z2,z95,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z0,z1,z96,z2,z4,z5,z6]),(1,[z97,z0,z2,z4,z5,z6])],[(0,[z84,z0,z1,z2,z98,z5,z6]),(0,[z99,z0,z1,z2,z4,z90,z6])],[(0,[z100,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z101,z2,z4,z6,z102])]],
   [[(0,[z0,z1,z103,z2,z4,z5,z6])],[(0,[z104,z0,z87,z1,z4,z5,z6]),(0,[z105,z1,z2,z4,z5,z64,z6]),(0,[z0,z1,z106,z2,z4,z5,z6]),(0,[z107,z0,z1,z108,z4,z5,z6]),(0,[z0,z109,z1,z2,z4,z5,z6]),(0,[z0,z1,z110,z2,z4,z5,z6]),(0,[z0,z1,z13,z2,z4,z75,z6]),(0,[z0,z1,z95,z111,z4,z5,z6]),(0,[z23,z0,z1,z2,z112,z5,z6])],[(0,[z0,z1,z2,z4,z5,z76,z6])],[(0,[z0,z1,z113,z2,z4,z5,z6]),(0,[z107,z0,z1,z114,z4,z5,z6]),(0,[z115,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z116,z2,z4,z5,z6])],[(0,[z0,z1,z2,z117,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z118,z6]),(0,[z99,z119,z0,z1,z2,z4,z6]),(1,[z120,z0,z1,z4,z5,z102]),(0,[z0,z1,z2,z4,z121,z5,z24])],[(0,[z54,z0,z122,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z123,z5,z6]),(0,[z124,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z125,z2,z4,z5,z6]),(0,[z120,z0,z1,z2,z4,z5,z102]),(0,[z126,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z127,z6])],[(0,[z0,z1,z2,z4,z5,z6,z128]),(0,[z0,z1,z2,z129,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z130]),(0,[z120,z0,z1,z108,z4,z5,z6]),(0,[z131,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z89,z0,z38,z2,z4,z5,z6]),(0,[z132,z0,z1,z2,z4,z5,z6]),(1,[z133,z0,z2,z4,z5,z6])],[(1,[z0,z1,z134,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z135]),(0,[z15,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z136,z4,z5,z6]),(0,[z0,z1,z2,z137,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z138,z6]),(0,[z0,z1,z49,z4,z139,z5,z6]),(0,[z140,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z49,z141,z4,z5,z6]),(0,[z0,z1,z2,z142,z4,z5,z6]),(0,[z0,z1,z2,z95,z5,z6,z143])],[(0,[z0,z1,z2,z4,z5,z144,z6]),(0,[z0,z1,z2,z37,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z145]),(0,[z0,z1,z2,z146,z5,z6,z24])],[(0,[z147,z0,z83,z2,z4,z5,z6]),(0,[z0,z148,z1,z2,z4,z5,z6]),(0,[z0,z1,z141,z4,z5,z6,z102]),(0,[z1,z2,z4,z149,z5,z150,z6]),(0,[z0,z1,z2,z4,z139,z5,z6]),(0,[z0,z1,z2,z4,z21,z6,z24]),(0,[z0,z151,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z121,z14])],[(0,[z152,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z153,z2,z4,z5,z6])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z154,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z155,z37,z4,z5,z6]),(0,[z119,z0,z1,z2,z4,z150,z6]),(0,[z0,z1,z2,z4,z5,z156,z6]),(0,[z0,z1,z2,z4,z157,z5,z6])],[(0,[z0,z1,z2,z158,z4,z5,z6]),(0,[z0,z1,z159,z2,z4,z5,z6]),(0,[z0,z160,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z161,z4,z5,z6]),(0,[z0,z1,z162,z2,z4,z5,z6]),(0,[z0,z1,z2,z163,z4,z5,z6])],[],[(0,[z0,z1,z164,z2,z4,z5,z6]),(0,[z0,z1,z37,z4,z5,z50,z6])],[(1,[z0,z1,z165,z2,z4,z5]),(0,[z0,z1,z155,z49,z4,z5,z6]),(0,[z0,z1,z2,z4,z166,z5,z6]),(0,[z0,z1,z2,z4,z167,z5,z6])],[(0,[z0,z1,z2,z4,z5,z168,z6]),(0,[z54,z0,z109,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z169,z5,z6]),(0,[z170,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z108,z4,z171,z6]),(0,[z0,z1,z2,z4,z172,z5,z6]),(0,[z0,z2,z4,z5,z6,z173,z143])],[(0,[z0,z174,z1,z2,z4,z5,z6]),(0,[z104,z0,z1,z155,z4,z5,z6]),(0,[z0,z1,z2,z4,z175,z5,z6]),(1,[z0,z122,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z121,z21,z6])],[(0,[z0,z1,z2,z4,z5,z176,z6]),(0,[z0,z1,z177,z2,z4,z5,z6]),(0,[z178,z0,z1,z2,z4,z5,z6]),(0,[z179,z0,z1,z2,z4,z5,z6]),(0,[z180,z0,z2,z4,z5,z6,z143]),(0,[z0,z1,z2,z4,z181,z5,z6])],[(0,[z182,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z183,z2,z4,z5,z6]),(1,[z0,z1,z2,z146,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z184]),(0,[z0,z1,z155,z4,z5,z6,z102]),(0,[z185,z0,z1,z2,z4,z5,z6]),(1,[z54,z1,z2,z4,z5,z64]),(0,[z0,z1,z108,z36,z4,z5,z6]),(0,[z0,z1,z13,z4,z5,z6,z102]),(0,[z0,z1,z101,z2,z4,z5,z6])],[(1,[z73,z83,z2,z4,z5,z6]),(0,[z0,z1,z2,z186,z4,z5,z6]),(0,[z187,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z188,z2,z5,z6,z102])],[(1,[z78,z1,z155,z4,z5,z6]),(0,[z0,z1,z108,z13,z4,z5,z6]),(0,[z97,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z189]),(0,[z0,z1,z2,z4,z190,z5,z6])],[(0,[z0,z1,z2,z4,z191,z5,z6]),(0,[z0,z1,z2,z4,z5,z192,z6]),(0,[z0,z1,z2,z193,z4,z5,z6]),(0,[z0,z1,z194,z2,z4,z5,z6]),(0,[z195,z0,z1,z2,z4,z5,z6]),(1,[z0,z109,z2,z4,z5,z196]),(0,[z0,z1,z2,z4,z197,z5,z6]),(0,[z0,z198,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z199])],[(0,[z0,z1,z2,z4,z5,z200,z6]),(0,[z99,z160,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z171,z6,z102]),(1,[z0,z1,z201,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z202,z6]),(0,[z0,z1,z2,z4,z98,z5,z6]),(0,[z0,z1,z2,z4,z5,z150,z6]),(0,[z0,z1,z203,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z204,z6]),(0,[z205,z0,z1,z2,z4,z5,z6])],[(0,[z1,z38,z2,z4,z5,z64,z6]),(0,[z0,z1,z206,z4,z5,z207,z6]),(0,[z0,z1,z2,z4,z5,z208,z6]),(0,[z23,z0,z1,z2,z4,z121,z6])]],
   [[(0,[z0,z1,z209,z2,z4,z5,z6]),(0,[z0,z1,z210,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z211,z5,z6]),(1,[z212,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z213]),(0,[z23,z0,z1,z214,z4,z5,z6])],[(0,[z215,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z216,z4,z5,z6]),(0,[z0,z1,z108,z4,z139,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z217])],[(0,[z218,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z219,z6])],[(1,[z220,z0,z1,z2,z4,z5]),(0,[z39,z1,z2,z85,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z221]),(0,[z222,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z223]),(0,[z23,z0,z1,z13,z2,z4,z6]),(0,[z0,z1,z4,z75,z5,z50,z6])],[(0,[z0,z1,z224,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z225,z102]),(1,[z0,z1,z4,z5,z6,z82])],[(0,[z0,z1,z2,z4,z226,z5,z6]),(0,[z119,z0,z227,z1,z2,z4,z6]),(0,[z39,z0,z1,z2,z4,z5,z64]),(0,[z0,z1,z2,z4,z5,z6,z228]),(0,[z229,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z171,z6]),(0,[z1,z2,z4,z5,z6,z199,z24])],[(0,[z0,z1,z2,z4,z230,z5,z6]),(0,[z0,z1,z2,z4,z231,z5,z6]),(0,[z89,z0,z2,z232,z4,z5,z6]),(0,[z0,z1,z36,z2,z5,z127,z6])],[(0,[z0,z1,z165,z38,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z233,z6]),(0,[z0,z1,z114,z4,z5,z50,z6]),(0,[z0,z1,z2,z4,z234,z5,z6])]],
   [[(0,[z235,z0,z1,z2,z4,z5,z6]),(0,[z236,z0,z1,z2,z4,z5,z6]),(0,[z237,z0,z1,z2,z4,z5,z6]),(0,[z89,z0,z1,z2,z4,z5,z6])],[(0,[z238,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z239]),(0,[z240,z1,z2,z4,z5,z6,z143])],[(0,[z241,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z242,z4,z5,z6]),(0,[z243,z0,z1,z2,z4,z5,z6]),(0,[z105,z1,z2,z4,z5,z150,z6]),(0,[z107,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z244,z2,z4,z5,z6]),(0,[z0,z1,z2,z20,z5,z127,z6])],[(0,[z245,z0,z1,z2,z4,z5,z6]),(0,[z246,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z247])],[(0,[z78,z0,z1,z141,z4,z5,z6]),(0,[z84,z0,z1,z159,z4,z5,z6]),(0,[z0,z1,z248,z2,z4,z5,z6]),(1,[z0,z27,z2,z232,z5,z6]),(0,[z0,z1,z36,z2,z139,z5,z6])],[(0,[z249,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z250,z4,z5,z6]),(1,[z99,z0,z2,z4,z207,z6])],[(0,[z119,z1,z2,z4,z149,z5,z6]),(0,[z251,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z111,z4,z5,z6])],[(0,[z0,z1,z2,z85,z4,z5,z6]),(0,[z0,z1,z252,z2,z4,z5,z6]),(0,[z0,z87,z1,z108,z4,z5,z6]),(0,[z0,z1,z2,z4,z253,z5,z6]),(0,[z0,z1,z2,z254,z4,z5,z6]),(0,[z255,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z256,z1,z2,z4,z5,z6]),(1,[z107,z0,z17,z4,z5,z6]),(0,[z257,z0,z1,z2,z4,z5,z6]),(0,[z120,z0,z1,z2,z4,z5,z6]),(0,[z258,z0,z1,z2,z4,z5,z6])],[(0,[z259,z0,z1,z2,z4,z5,z6]),(0,[z0,z87,z1,z114,z4,z5,z6]),(0,[z260,z0,z1,z2,z4,z5,z6]),(0,[z261,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z262,z4,z5,z6]),(0,[z240,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z263,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z264]),(1,[z39,z1,z2,z4,z5,z40]),(1,[z15,z0,z2,z71,z5,z6]),(0,[z0,z1,z2,z4,z265,z5,z6])],[(0,[z0,z1,z2,z4,z266,z5,z6]),(0,[z0,z267,z1,z2,z4,z5,z6]),(0,[z268,z0,z1,z2,z4,z5,z6]),(0,[z0,z269,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z57,z5,z127,z6])],[(0,[z0,z1,z2,z270,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z271]),(0,[z0,z1,z2,z272,z4,z5,z6]),(0,[z0,z2,z232,z4,z71,z5,z6]),(0,[z0,z1,z2,z5,z21,z6,z143]),(0,[z0,z1,z2,z5,z6,z217,z24]),(0,[z0,z1,z2,z4,z14,z6,z24])],[(0,[z0,z1,z2,z4,z5,z273,z6]),(0,[z0,z1,z4,z139,z5,z6,z102]),(0,[z0,z1,z2,z57,z4,z5,z143])],[(0,[z0,z1,z274,z2,z4,z5,z6]),(0,[z16,z0,z1,z2,z85,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z275]),(0,[z15,z0,z2,z4,z71,z5,z6]),(0,[z0,z1,z114,z2,z5,z21,z6]),(1,[z0,z1,z276,z4,z5,z6])],[(0,[z1,z38,z2,z141,z4,z5,z6]),(0,[z277,z0,z1,z2,z4,z5,z6]),(0,[z278,z0,z1,z2,z4,z5,z6]),(0,[z15,z0,z27,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z279,z6]),(0,[z0,z1,z2,z4,z5,z6,z225]),(1,[z0,z1,z280,z4,z5,z6])]],
   [[(0,[z0,z227,z1,z2,z4,z90,z6]),(0,[z0,z281,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z75,z5,z6]),(0,[z0,z1,z2,z282,z4,z5,z6])],[(0,[z73,z1,z2,z4,z5,z64,z6]),(0,[z107,z0,z1,z224,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z283,z6]),(0,[z0,z1,z2,z4,z112,z5,z6])],[(0,[z84,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z284,z5,z6]),(0,[z285,z0,z1,z2,z4,z5,z6]),(0,[z286,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z287,z5,z6]),(0,[z0,z1,z108,z4,z5,z171,z6])],[(0,[z0,z38,z2,z4,z5,z196,z6]),(0,[z0,z1,z2,z4,z5,z288,z6]),(0,[z289,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z71,z5,z6]),(0,[z0,z1,z2,z20,z4,z290,z6]),(0,[z0,z1,z4,z290,z197,z5,z6]),(0,[z0,z1,z2,z4,z290,z121,z6])],[(0,[z0,z1,z2,z4,z291,z5,z6]),(0,[z292,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z293,z6]),(0,[z212,z1,z2,z4,z5,z6,z102]),(0,[z0,z1,z2,z294,z4,z5,z6]),(0,[z0,z1,z2,z4,z121,z5,z6])],[(0,[z295,z0,z1,z2,z4,z5,z6]),(0,[z0,z27,z38,z2,z4,z5,z6]),(0,[z296,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z297,z2,z4,z5,z6]),(0,[z0,z1,z114,z2,z37,z5,z6]),(0,[z0,z1,z2,z4,z5,z298,z6]),(0,[z23,z0,z1,z2,z4,z6,z24])],[(1,[z0,z299,z2,z4,z5,z6]),(0,[z89,z0,z224,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z300,z6]),(0,[z0,z301,z1,z2,z4,z5,z6])],[(1,[z147,z38,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z302,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z303]),(0,[z0,z304,z1,z2,z4,z5,z6])]],
   [[],[(0,[z305,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z306,z6]),(0,[z0,z1,z114,z141,z4,z5,z6]),(0,[z0,z1,z307,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z308]),(0,[z0,z1,z2,z4,z309,z5,z6]),(0,[z0,z1,z4,z5,z50,z6,z102]),(1,[z23,z0,z1,z2,z4,z24])],[(0,[z147,z0,z38,z2,z4,z5,z6]),(0,[z0,z1,z2,z310,z4,z5,z6]),(0,[z105,z0,z311,z2,z4,z5,z6]),(0,[z0,z312,z1,z2,z4,z5,z6])],[(0,[z0,z83,z2,z4,z5,z196,z6]),(0,[z0,z1,z313,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z314]),(0,[z0,z1,z4,z5,z196,z6,z43]),(0,[z0,z1,z2,z4,z5,z315,z6])],[(0,[z0,z1,z141,z37,z4,z5,z6]),(0,[z0,z316,z1,z2,z4,z5,z6]),(0,[z119,z0,z1,z2,z4,z149,z6]),(0,[z0,z1,z2,z4,z5,z317,z6]),(0,[z0,z1,z2,z318,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z319,z6]),(0,[z15,z0,z1,z2,z232,z5,z6])],[(0,[z0,z1,z2,z4,z5,z320,z6]),(0,[z0,z1,z321,z2,z4,z5,z6]),(0,[z0,z1,z2,z322,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z323]),(0,[z0,z1,z2,z324,z4,z5,z6]),(0,[z325,z0,z1,z2,z4,z5,z6]),(0,[z0,z326,z1,z2,z4,z5,z6]),(0,[z133,z0,z2,z4,z5,z6,z24])],[(0,[z73,z119,z1,z2,z4,z5,z6]),(0,[z0,z1,z299,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z327])]],
   [[(0,[z1,z38,z2,z4,z5,z150,z6]),(1,[z0,z1,z193,z4,z5,z6]),(0,[z99,z0,z2,z4,z5,z196,z6])],[(0,[z0,z1,z2,z328,z4,z5,z6]),(0,[z84,z0,z27,z1,z2,z5,z6]),(0,[z89,z54,z0,z1,z2,z4,z5]),(0,[z107,z0,z2,z17,z4,z5,z6]),(0,[z0,z1,z2,z4,z329,z5,z6]),(0,[z0,z1,z2,z330,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z331]),(0,[z0,z1,z2,z4,z121,z14,z6])],[(0,[z0,z1,z2,z4,z5,z332,z6]),(0,[z0,z1,z333,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z334]),(0,[z0,z1,z335,z2,z4,z5,z6]),(0,[z336,z0,z1,z2,z4,z5,z6])],[(0,[z0,z83,z2,z4,z5,z207,z6]),(0,[z105,z0,z337,z2,z4,z5,z6]),(0,[z338,z0,z1,z2,z4,z5,z6]),(0,[z120,z0,z1,z114,z4,z5,z6]),(0,[z120,z0,z1,z2,z4,z5,z50]),(0,[z339,z0,z1,z294,z4,z5,z6]),(0,[z133,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z340,z4,z5,z6])],[(0,[z341,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z342,z6]),(0,[z0,z1,z2,z4,z5,z343,z6]),(0,[z0,z344,z1,z2,z4,z5,z6]),(1,[z195,z1,z2,z4,z5,z6]),(0,[z339,z0,z1,z114,z2,z5,z6])],[(1,[z345,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z346,z5,z6]),(1,[z0,z1,z2,z4,z6,z225])]],
   [[(0,[z347,z0,z1,z2,z4,z5,z6]),(0,[z348,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z349,z5,z6])],[(0,[z73,z1,z2,z141,z4,z5,z6]),(0,[z0,z1,z350,z2,z4,z5,z6]),(0,[z99,z0,z2,z4,z5,z207,z6]),(0,[z0,z1,z36,z2,z95,z5,z6]),(0,[z0,z1,z13,z37,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z351,z6])],[(0,[z352,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z353,z5,z6]),(1,[z0,z1,z153,z4,z5,z6])],[(0,[z0,z1,z2,z354,z4,z5,z6]),(1,[z1,z110,z2,z4,z5,z6]),(0,[z0,z1,z355,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z356,z5,z6]),(1,[z0,z1,z188,z2,z5,z6]),(0,[z0,z1,z2,z4,z357,z5,z6])],[(0,[z358,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z359,z6]),(1,[z0,z1,z2,z20,z21,z6]),(1,[z0,z1,z360,z4,z5,z6]),(0,[z339,z0,z1,z2,z4,z5,z143])],[(0,[z0,z1,z2,z361,z4,z5,z6]),(0,[z0,z1,z2,z20,z95,z5,z6])],[(0,[z0,z1,z2,z4,z362,z5,z6]),(0,[z0,z1,z2,z4,z363,z5,z6]),(0,[z0,z27,z1,z2,z232,z5,z6]),(0,[z0,z1,z13,z49,z4,z5,z6]),(0,[z0,z1,z2,z4,z364,z5,z6]),(1,[z0,z1,z2,z95,z290,z6]),(1,[z0,z1,z2,z57,z5,z127])],[(0,[z0,z311,z1,z2,z4,z5,z6]),(0,[z0,z1,z365,z2,z4,z5,z6]),(0,[z0,z1,z13,z2,z4,z171,z6]),(0,[z0,z1,z2,z20,z4,z21,z6]),(0,[z0,z1,z2,z4,z6,z366,z143])]],
   [[(0,[z0,z1,z367,z2,z4,z5,z6]),(0,[z16,z0,z299,z2,z4,z5,z6]),(0,[z0,z87,z1,z2,z4,z5,z6]),(0,[z0,z1,z368,z2,z4,z5,z6]),(0,[z0,z1,z4,z369,z5,z207,z6]),(0,[z0,z1,z2,z4,z5,z6,z370]),(0,[z0,z1,z2,z371,z4,z5,z6])],[(0,[z372,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z290,z6,z24])],[(1,[z0,z1,z125,z2,z4,z6]),(0,[z0,z1,z2,z4,z373,z5,z6]),(0,[z0,z1,z374,z2,z4,z5,z6]),(0,[z0,z1,z360,z4,z290,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z375])],[(0,[z119,z1,z38,z2,z4,z5,z6]),(0,[z0,z1,z376,z2,z4,z5,z6]),(0,[z0,z27,z2,z232,z4,z5,z6]),(0,[z0,z1,z2,z377,z4,z5,z6]),(1,[z0,z1,z101,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z378,z6]),(0,[z89,z99,z0,z2,z4,z5,z6]),(0,[z379,z109,z1,z2,z4,z5,z6])],[(1,[z0,z1,z380,z2,z5,z6]),(0,[z0,z27,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z381,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z382,z6]),(0,[z0,z1,z2,z383,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z384]),(0,[z385,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z386,z6])],[(0,[z387,z0,z1,z2,z4,z5,z6]),(0,[z0,z388,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z389,z5,z6]),(1,[z0,z1,z4,z5,z6,z43]),(0,[z0,z1,z2,z390,z4,z5,z6]),(0,[z391,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z392,z4,z5,z6]),(0,[z0,z1,z108,z155,z4,z5,z6]),(0,[z393,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z36,z4,z75,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z394]),(0,[z339,z0,z1,z2,z20,z5,z6]),(0,[z0,z1,z2,z4,z5,z395,z6])]],
   [[(0,[z0,z396,z1,z2,z4,z5,z6]),(0,[z0,z1,z397,z2,z4,z5,z6]),(0,[z0,z1,z398,z2,z4,z5,z6]),(0,[z0,z1,z399,z2,z4,z5,z6])],[(0,[z0,z83,z227,z2,z4,z5,z6]),(0,[z104,z0,z1,z2,z4,z5,z6]),(0,[z400,z0,z1,z2,z4,z5,z6]),(0,[z16,z1,z2,z4,z5,z64,z6]),(0,[z0,z1,z2,z4,z5,z6,z401]),(0,[z0,z1,z216,z4,z71,z5,z6]),(1,[z160,z1,z2,z4,z5,z6]),(0,[z0,z402,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z403]),(0,[z0,z1,z2,z4,z5,z6,z404]),(0,[z405,z0,z1,z2,z4,z5,z6])],[(0,[z147,z0,z1,z2,z4,z5,z6]),(0,[z39,z0,z1,z2,z4,z5,z40]),(0,[z0,z1,z406,z2,z4,z5,z6])],[(0,[z78,z73,z1,z2,z4,z5,z6]),(0,[z119,z0,z1,z193,z4,z5,z6])],[(0,[z78,z1,z155,z2,z4,z5,z6]),(0,[z39,z0,z1,z2,z4,z5,z6]),(0,[z407,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z408,z6])],[(0,[z0,z1,z165,z2,z4,z5,z6]),(0,[z0,z1,z2,z409,z4,z5,z6]),(0,[z0,z1,z49,z4,z5,z171,z6]),(0,[z410,z0,z1,z2,z4,z5,z6]),(0,[z23,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z411,z5,z6]),(0,[z39,z0,z1,z412,z4,z5,z6]),(0,[z99,z0,z227,z2,z4,z5,z6]),(0,[z339,z0,z1,z2,z4,z5,z127])],[(0,[z0,z413,z1,z2,z4,z5,z6]),(0,[z107,z0,z1,z4,z5,z6,z102]),(0,[z0,z87,z1,z224,z4,z5,z6]),(0,[z0,z1,z414,z2,z4,z5,z6]),(0,[z0,z415,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z290,z5,z21,z6])]],
   [[(0,[z0,z1,z108,z2,z4,z290,z6]),(0,[z0,z1,z2,z4,z416,z5,z6]),(1,[z0,z1,z294,z4,z5,z6])],[(0,[z417,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z418]),(0,[z0,z1,z2,z4,z5,z419,z6]),(0,[z0,z1,z2,z4,z5,z6,z420]),(0,[z0,z1,z49,z2,z4,z5,z102])],[(0,[z421,z0,z1,z2,z4,z5,z6]),(0,[z39,z0,z1,z248,z4,z5,z6]),(1,[z0,z1,z2,z5,z76,z6]),(0,[z0,z1,z2,z422,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z423])],[(0,[z0,z1,z2,z4,z5,z424,z6])],[(0,[z99,z105,z0,z1,z2,z4,z6]),(0,[z0,z1,z425,z2,z4,z5,z6]),(0,[z0,z1,z426,z2,z4,z5,z6]),(0,[z427,z0,z1,z2,z4,z5,z6]),(0,[z428,z0,z1,z2,z4,z5,z6])],[(1,[z305,z0,z1,z2,z5,z6]),(0,[z345,z0,z1,z38,z2,z4,z6]),(0,[z0,z1,z2,z429,z4,z5,z6]),(0,[z430,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z431,z6]),(1,[z0,z227,z2,z4,z90,z6]),(0,[z0,z1,z2,z432,z4,z5,z6]),(0,[z433,z0,z1,z2,z4,z5,z6]),(0,[z120,z0,z1,z4,z5,z6,z102])],[(0,[z0,z87,z224,z2,z4,z5,z6]),(0,[z0,z1,z37,z4,z139,z5,z6])],[(0,[z0,z1,z2,z4,z434,z5,z6]),(0,[z0,z435,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z436]),(0,[z0,z1,z2,z4,z437,z5,z6]),(0,[z0,z224,z2,z4,z5,z196,z6]),(0,[z0,z1,z2,z4,z5,z6,z438]),(0,[z0,z1,z2,z4,z369,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z439]),(0,[z0,z1,z360,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z440])]],
   [[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z441,z4,z5,z6])],[(0,[z442,z0,z1,z2,z4,z5,z6])],[(0,[z305,z0,z1,z38,z2,z5,z6]),(0,[z0,z1,z2,z4,z443,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z444]),(0,[z0,z1,z2,z445,z4,z5,z6]),(0,[z0,z1,z446,z2,z4,z5,z6]),(1,[z447,z1,z2,z4,z5,z6]),(0,[z99,z0,z1,z2,z4,z207,z6]),(0,[z0,z1,z2,z448,z4,z5,z6]),(0,[z0,z1,z2,z449,z4,z5,z6])],[(0,[z450,z0,z1,z2,z4,z5,z6]),(0,[z54,z0,z1,z2,z4,z5,z64]),(1,[z0,z1,z2,z5,z6,z145]),(0,[z0,z1,z153,z95,z4,z5,z6]),(0,[z339,z0,z1,z2,z4,z190,z6])],[(0,[z0,z1,z2,z4,z5,z6,z451]),(0,[z0,z1,z452,z2,z4,z5,z6])],[(0,[z0,z1,z453,z2,z4,z5,z6]),(0,[z454,z0,z1,z2,z4,z5,z6]),(0,[z107,z104,z0,z1,z4,z5,z6]),(0,[z0,z1,z455,z2,z4,z5,z6]),(0,[z0,z1,z456,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z457,z6]),(0,[z0,z1,z108,z2,z4,z14,z6]),(0,[z0,z1,z2,z4,z458,z5,z6])],[(0,[z78,z1,z38,z2,z4,z5,z6]),(0,[z0,z1,z114,z2,z5,z127,z6]),(0,[z0,z1,z2,z4,z459,z5,z6]),(0,[z0,z1,z2,z460,z75,z5,z6]),(0,[z0,z1,z2,z95,z4,z290,z6]),(0,[z0,z1,z2,z4,z5,z461,z6])],[(0,[z0,z1,z2,z462,z4,z5,z6])]],
   [[(0,[z23,z0,z1,z2,z95,z4,z6])],[(0,[z0,z83,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z463,z4,z5,z6]),(0,[z0,z1,z2,z464,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z465,z6]),(0,[z339,z0,z1,z466,z4,z5,z6]),(0,[z180,z0,z1,z2,z4,z5,z6]),(0,[z467,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z468,z5,z6]),(0,[z0,z1,z2,z4,z5,z469,z6]),(0,[z54,z1,z2,z4,z5,z64,z6]),(0,[z0,z1,z470,z2,z4,z5,z6]),(0,[z0,z1,z36,z2,z4,z5,z6]),(0,[z0,z1,z471,z2,z4,z5,z6]),(0,[z339,z0,z1,z2,z57,z5,z6])],[(0,[z0,z1,z114,z36,z4,z5,z6]),(0,[z0,z1,z2,z472,z4,z5,z6]),(0,[z473,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z474])],[(0,[z475,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z476,z4,z5,z6]),(0,[z105,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z28,z4,z5,z6]),(0,[z0,z1,z2,z4,z477,z5,z6]),(0,[z0,z1,z114,z2,z139,z5,z6])],[(1,[z89,z0,z2,z4,z5,z478]),(0,[z0,z1,z114,z13,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z479,z6]),(0,[z0,z480,z1,z2,z4,z5,z6]),(1,[z0,z1,z214,z4,z5,z6])],[(0,[z0,z1,z114,z155,z4,z5,z6]),(0,[z0,z1,z155,z4,z75,z5,z6]),(0,[z0,z1,z2,z4,z149,z5,z6]),(0,[z107,z0,z1,z17,z4,z5,z6]),(0,[z99,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z206,z4,z5,z6]),(0,[z0,z1,z13,z4,z75,z5,z6]),(0,[z0,z1,z2,z20,z4,z5,z6]),(0,[z0,z1,z466,z2,z4,z5,z6])],[(0,[z0,z1,z481,z2,z4,z5,z6]),(0,[z0,z482,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z483]),(0,[z0,z1,z484,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z485,z24])]],
   [[(0,[z486,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z487,z5,z6]),(0,[z488,z0,z1,z2,z4,z5,z6])],[(0,[z84,z0,z1,z134,z4,z5,z6]),(0,[z105,z0,z227,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z489,z6]),(0,[z0,z1,z2,z490,z4,z5,z6]),(0,[z0,z1,z2,z4,z290,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z491]),(0,[z0,z1,z2,z4,z5,z492,z6]),(0,[z0,z1,z2,z4,z493,z5,z6]),(0,[z494,z0,z1,z2,z4,z5,z6]),(1,[z240,z1,z2,z4,z5,z6])],[(0,[z1,z155,z2,z141,z4,z5,z6]),(0,[z39,z0,z109,z1,z2,z4,z5]),(0,[z0,z1,z114,z4,z139,z5,z6])],[(0,[z1,z2,z4,z5,z64,z6,z40]),(0,[z0,z1,z2,z4,z5,z495,z6]),(0,[z0,z1,z2,z496,z4,z5,z6]),(0,[z497,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z108,z2,z4,z21,z6]),(0,[z0,z1,z2,z4,z5,z498,z6])],[(0,[z0,z1,z2,z4,z499,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z500]),(0,[z0,z1,z2,z4,z5,z6,z501]),(0,[z258,z1,z2,z4,z5,z6,z24])],[(0,[z0,z1,z2,z4,z5,z6,z502]),(0,[z0,z1,z2,z4,z5,z503,z6]),(0,[z0,z1,z2,z4,z504,z5,z6]),(0,[z0,z1,z2,z4,z505,z5,z6])],[(0,[z0,z38,z2,z4,z5,z207,z6]),(0,[z0,z1,z2,z4,z506,z5,z6]),(0,[z0,z1,z2,z507,z4,z5,z6]),(0,[z0,z1,z37,z4,z5,z171,z6]),(0,[z0,z1,z2,z508,z4,z6,z143])]],
   [[(0,[z417,z0,z1,z38,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z509,z6]),(0,[z379,z0,z1,z2,z4,z5,z6])],[(0,[z0,z2,z4,z90,z5,z196,z6]),(0,[z510,z0,z1,z2,z4,z5,z6]),(0,[z109,z1,z110,z2,z4,z5,z6]),(0,[z511,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z5,z6,z217])],[(0,[z0,z227,z2,z4,z90,z5,z6]),(0,[z0,z1,z512,z2,z4,z5,z6]),(0,[z23,z0,z1,z108,z2,z4,z6]),(0,[z0,z1,z2,z57,z4,z5,z127]),(0,[z0,z1,z201,z2,z4,z5,z6])],[(0,[z1,z38,z2,z4,z98,z5,z6]),(0,[z0,z1,z2,z20,z4,z14,z6]),(1,[z0,z1,z4,z197,z5,z6])],[(1,[z74,z1,z2,z4,z5,z6])],[(0,[z0,z1,z108,z2,z4,z75,z6]),(0,[z0,z1,z513,z2,z4,z5,z6]),(0,[z0,z1,z2,z95,z57,z5,z6]),(1,[z258,z1,z2,z4,z5,z6])],[(0,[z0,z1,z380,z38,z2,z5,z6]),(0,[z39,z16,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z514,z5,z6]),(0,[z0,z1,z2,z4,z5,z515,z6]),(1,[z339,z0,z1,z2,z5,z143])],[(0,[z0,z1,z2,z4,z516,z5,z6])]],
   [[(0,[z517,z0,z1,z2,z4,z5,z6]),(0,[z15,z74,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z518,z6]),(0,[z0,z1,z519,z2,z4,z5,z6]),(1,[z0,z1,z114,z139,z5,z6]),(0,[z520,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z521,z5,z6]),(0,[z0,z1,z2,z4,z522,z5,z6])],[(0,[z523,z0,z1,z2,z4,z5,z6])],[(0,[z73,z84,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z90,z5,z207,z6]),(0,[z0,z1,z2,z4,z524,z5,z6]),(0,[z525,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z526,z2,z4,z5,z6])],[(0,[z527,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z49,z2,z4,z5,z6]),(0,[z23,z0,z1,z2,z33,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z528])],[(0,[z84,z0,z1,z2,z85,z5,z6]),(0,[z0,z1,z2,z4,z529,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z366])],[(0,[z0,z1,z2,z4,z530,z5,z6]),(0,[z0,z87,z1,z4,z5,z6,z102]),(0,[z0,z1,z2,z4,z5,z196,z6]),(1,[z0,z1,z2,z4,z479,z6])],[(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z23,z0,z1,z276,z4,z5,z6])],[(0,[z0,z1,z531,z2,z4,z5,z6]),(0,[z107,z447,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z532,z4,z5,z6])]],
   [[(0,[z0,z227,z38,z2,z4,z5,z6]),(0,[z78,z0,z87,z1,z4,z5,z6]),(0,[z0,z1,z2,z412,z4,z5,z6]),(0,[z0,z1,z4,z75,z5,z171,z6])],[(0,[z0,z1,z13,z2,z4,z290,z6])],[(0,[z0,z1,z2,z134,z4,z5,z6]),(0,[z0,z1,z4,z139,z75,z5,z6]),(1,[z0,z1,z13,z4,z75,z6])],[(0,[z533,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z37,z4,z479,z6]),(1,[z0,z1,z49,z4,z5,z50]),(0,[z0,z1,z2,z534,z4,z5,z6])],[(1,[z104,z1,z141,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z535]),(0,[z0,z1,z2,z4,z536,z5,z6]),(0,[z537,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z114,z4,z5,z171,z6])],[(0,[z0,z1,z2,z4,z4,z5,z6]),(0,[z23,z0,z1,z2,z20,z4,z6])],[(0,[z0,z1,z2,z4,z5,z6,z538]),(0,[z15,z84,z0,z1,z2,z5,z6]),(0,[z539,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z540,z5,z6]),(0,[z0,z1,z2,z5,z127,z6,z143])],[(0,[z54,z0,z541,z2,z4,z5,z6]),(0,[z107,z0,z1,z37,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z542]),(0,[z0,z1,z2,z543,z4,z5,z6])]],
   [[(0,[z0,z1,z380,z2,z4,z5,z6]),(0,[z0,z1,z544,z2,z4,z5,z6]),(0,[z16,z0,z1,z2,z98,z5,z6]),(0,[z1,z2,z4,z149,z5,z64,z6]),(0,[z0,z1,z2,z4,z5,z545,z6])],[(0,[z73,z0,z83,z2,z4,z5,z6]),(0,[z546,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z547]),(0,[z548,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z114,z2,z95,z5,z6]),(0,[z0,z549,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z112,z5,z6])],[(0,[z0,z1,z2,z550,z4,z5,z6]),(1,[z0,z87,z224,z4,z5,z6]),(0,[z0,z1,z2,z4,z551,z5,z6]),(0,[z0,z1,z552,z2,z4,z5,z6])],[(0,[z553,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z554,z4,z5,z6]),(1,[z0,z1,z36,z37,z5,z6]),(0,[z0,z1,z2,z4,z555,z5,z6]),(0,[z556,z0,z1,z2,z4,z5,z6])],[(0,[z557,z0,z1,z2,z4,z5,z6]),(0,[z107,z0,z1,z49,z4,z5,z6]),(0,[z0,z1,z558,z2,z4,z5,z6])],[(0,[z73,z1,z2,z4,z98,z5,z6]),(0,[z73,z1,z2,z4,z5,z150,z6]),(0,[z0,z1,z2,z4,z559,z5,z6]),(0,[z560,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z561,z2,z4,z5,z6]),(0,[z120,z0,z1,z37,z4,z5,z6])],[(0,[z0,z1,z2,z4,z562,z5,z6]),(0,[z0,z83,z2,z4,z71,z5,z6]),(0,[z0,z1,z2,z4,z5,z563,z6]),(0,[z339,z0,z1,z2,z4,z5,z6])],[(0,[z564,z0,z1,z2,z4,z5,z6]),(0,[z0,z83,z27,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z565,z6]),(0,[z0,z1,z2,z4,z566,z5,z6]),(0,[z15,z0,z1,z2,z71,z5,z6]),(0,[z0,z1,z2,z290,z5,z127,z6])]],
   [[(0,[z567,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z568,z6]),(0,[z0,z569,z1,z2,z4,z5,z6]),(0,[z0,z570,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z571,z6]),(0,[z0,z1,z2,z4,z572,z5,z6])],[(1,[z0,z1,z2,z460,z5,z6]),(0,[z120,z0,z1,z49,z4,z5,z6])],[(1,[z105,z1,z2,z4,z150,z6]),(0,[z0,z1,z2,z4,z5,z573,z6]),(0,[z0,z1,z2,z4,z5,z574,z6]),(0,[z0,z1,z575,z2,z4,z5,z6]),(0,[z0,z1,z108,z2,z4,z5,z6]),(1,[z0,z2,z4,z5,z6,z173]),(0,[z0,z1,z2,z4,z5,z6,z143]),(0,[z0,z1,z576,z2,z4,z5,z6])],[(0,[z78,z0,z1,z155,z4,z5,z6]),(0,[z0,z87,z1,z17,z4,z5,z6]),(0,[z0,z1,z2,z577,z4,z5,z6]),(0,[z0,z227,z1,z2,z4,z207,z6]),(0,[z1,z2,z4,z5,z6,z394,z102]),(1,[z0,z1,z2,z4,z6,z366])],[(0,[z105,z0,z1,z2,z4,z150,z6]),(0,[z339,z0,z1,z2,z4,z578,z6])],[(0,[z579,z0,z1,z2,z4,z5,z6]),(0,[z1,z155,z2,z4,z5,z64,z6]),(1,[z0,z1,z580,z4,z5,z6]),(0,[z0,z109,z1,z2,z4,z5,z196]),(0,[z0,z1,z2,z4,z5,z581,z6]),(1,[z0,z1,z4,z5,z6,z303])],[(0,[z0,z1,z2,z4,z5,z582,z6]),(1,[z0,z541,z2,z4,z5,z6]),(0,[z0,z1,z49,z2,z4,z5,z50]),(0,[z0,z1,z2,z4,z5,z6,z583]),(1,[z180,z0,z2,z4,z5,z6])]],
   [[(1,[z16,z1,z2,z98,z5,z6]),(0,[z0,z1,z2,z4,z5,z584,z6]),(0,[z0,z1,z2,z4,z5,z585,z6]),(0,[z0,z2,z4,z5,z6,z586,z102])],[(0,[z0,z1,z2,z4,z5,z587,z6]),(0,[z0,z1,z2,z4,z588,z5,z6]),(0,[z107,z0,z2,z4,z5,z196,z6]),(0,[z0,z589,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z196,z6,z478]),(1,[z1,z2,z4,z5,z6,z394]),(0,[z0,z1,z2,z4,z5,z578,z6])],[(0,[z590,z0,z1,z2,z4,z5,z6]),(0,[z23,z0,z1,z2,z4,z5,z14])],[(0,[z0,z1,z591,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z592,z6]),(0,[z0,z593,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z594,z6])],[(0,[z0,z1,z141,z4,z75,z5,z6]),(0,[z0,z1,z2,z595,z4,z5,z6]),(1,[z0,z1,z159,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z596,z6]),(0,[z0,z1,z2,z597,z4,z5,z6]),(0,[z339,z0,z1,z2,z5,z6,z143]),(0,[z0,z1,z2,z4,z5,z6,z331]),(0,[z0,z1,z2,z4,z5,z6,z173]),(0,[z0,z1,z4,z5,z6,z303,z143])],[(1,[z0,z598,z2,z4,z5,z6]),(0,[z599,z0,z1,z2,z4,z5,z6]),(0,[z39,z1,z2,z4,z149,z5,z6]),(0,[z600,z0,z1,z2,z4,z5,z6]),(0,[z89,z0,z1,z2,z4,z5,z478]),(0,[z0,z1,z13,z2,z4,z21,z6]),(0,[z0,z1,z280,z2,z4,z5,z6]),(0,[z0,z1,z214,z2,z4,z5,z6])],[(0,[z0,z1,z125,z38,z2,z4,z6]),(0,[z601,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z602,z6]),(0,[z107,z78,z0,z1,z4,z5,z6]),(1,[z84,z1,z2,z85,z5,z6]),(0,[z89,z15,z0,z2,z4,z5,z6]),(0,[z0,z1,z36,z4,z5,z6,z102]),(0,[z0,z1,z2,z4,z5,z14,z6])]],
   [[(0,[z84,z1,z38,z2,z4,z5,z6]),(0,[z603,z0,z1,z2,z4,z5,z6]),(0,[z604,z0,z1,z2,z4,z5,z6]),(0,[z605,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z541,z2,z4,z5,z6]),(0,[z0,z1,z2,z606,z4,z5,z6]),(0,[z107,z0,z87,z2,z4,z5,z6]),(0,[z607,z0,z1,z2,z4,z5,z6]),(0,[z0,z227,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z608,z6]),(0,[z0,z1,z2,z4,z5,z6,z609]),(0,[z0,z1,z2,z610,z4,z5,z6]),(1,[z0,z1,z611,z4,z5,z6]),(0,[z0,z1,z201,z4,z5,z6,z24])],[(0,[z0,z1,z612,z2,z4,z5,z6]),(1,[z0,z1,z376,z4,z5,z6]),(0,[z16,z84,z1,z2,z4,z5,z6]),(0,[z0,z1,z613,z2,z4,z5,z6])],[(0,[z104,z1,z2,z141,z4,z5,z6]),(0,[z1,z2,z85,z4,z5,z64,z6]),(0,[z0,z1,z2,z4,z5,z6,z614])],[(1,[z119,z1,z2,z4,z149,z6]),(1,[z277,z1,z2,z4,z5,z6]),(0,[z89,z107,z0,z2,z4,z5,z6]),(0,[z0,z1,z216,z2,z4,z5,z6]),(0,[z0,z1,z2,z615,z4,z5,z6])],[(0,[z616,z0,z1,z2,z4,z5,z6]),(1,[z417,z0,z1,z4,z5,z6]),(0,[z0,z1,z376,z38,z4,z5,z6]),(0,[z345,z0,z1,z2,z4,z5,z6]),(0,[z73,z83,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z617,z5,z6]),(0,[z0,z1,z618,z2,z4,z5,z6])],[(0,[z0,z1,z2,z619,z4,z5,z6]),(0,[z0,z620,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z111,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z621,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z622])],[(0,[z0,z623,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z0,z624,z1,z2,z4,z5,z6])],[(0,[z104,z78,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z625,z4,z5,z6]),(1,[z0,z1,z412,z4,z5,z6]),(0,[z0,z224,z2,z17,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z626])],[(0,[z0,z1,z2,z4,z5,z627,z6]),(0,[z0,z628,z1,z2,z4,z5,z6]),(0,[z0,z629,z1,z2,z4,z5,z6]),(0,[z0,z1,z108,z4,z5,z50,z6]),(0,[z630,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z24])],[(0,[z0,z1,z2,z4,z5,z6,z631]),(0,[z0,z1,z2,z632,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z633]),(0,[z0,z1,z2,z4,z5,z21,z6]),(0,[z0,z1,z2,z95,z4,z14,z6])],[(0,[z39,z104,z1,z2,z4,z5,z6]),(0,[z634,z0,z1,z2,z4,z5,z6]),(0,[z99,z195,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z276,z4,z5,z6]),(1,[z0,z2,z4,z5,z6,z485])]],
   [[(1,[z0,z1,z248,z4,z5,z6]),(0,[z0,z1,z2,z635,z4,z5,z6]),(0,[z0,z1,z2,z4,z636,z5,z6]),(0,[z0,z1,z611,z4,z5,z196,z6]),(0,[z637,z0,z1,z2,z4,z5,z6])],[(0,[z119,z0,z1,z580,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z638,z6]),(0,[z0,z1,z2,z232,z4,z5,z6]),(0,[z639,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z611,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z578,z6]),(0,[z0,z1,z2,z508,z4,z5,z6])],[(0,[z0,z1,z2,z141,z4,z5,z6]),(0,[z0,z1,z114,z2,z4,z5,z6]),(0,[z0,z1,z640,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z641,z6]),(0,[z0,z1,z2,z57,z4,z5,z6]),(0,[z0,z1,z280,z4,z5,z6,z143]),(0,[z0,z1,z2,z4,z5,z6,z199])],[(1,[z0,z311,z2,z4,z5,z6]),(0,[z0,z1,z642,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z643,z6]),(0,[z0,z109,z2,z4,z5,z196,z6])],[(0,[z105,z119,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z644,z6]),(0,[z107,z0,z1,z4,z75,z5,z6]),(0,[z0,z1,z2,z4,z645,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z646]),(0,[z0,z1,z2,z4,z121,z5,z14])],[(0,[z147,z73,z1,z2,z4,z5,z6]),(0,[z0,z1,z647,z2,z4,z5,z6]),(0,[z16,z1,z2,z4,z98,z5,z6]),(0,[z648,z0,z1,z2,z4,z5,z6]),(0,[z0,z87,z1,z37,z4,z5,z6]),(0,[z0,z1,z2,z649,z4,z5,z6]),(0,[z0,z1,z2,z4,z650,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z478]),(0,[z339,z0,z1,z2,z290,z5,z6])],[(0,[z0,z1,z2,z4,z5,z651,z6])],[(0,[z220,z0,z1,z2,z4,z5,z6]),(0,[z39,z73,z1,z2,z4,z5,z6]),(0,[z16,z0,z598,z2,z4,z5,z6]),(0,[z0,z1,z580,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z652])]],
   [[(0,[z0,z1,z2,z653,z4,z5,z6]),(0,[z0,z1,z2,z4,z654,z5,z6]),(0,[z39,z1,z155,z2,z4,z5,z6]),(1,[z0,z2,z4,z5,z6,z586]),(0,[z0,z655,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z485])],[(0,[z656,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z657,z4,z5,z6]),(0,[z0,z2,z232,z4,z5,z196,z6]),(0,[z0,z109,z1,z2,z4,z5,z478]),(0,[z0,z1,z2,z4,z5,z658,z6])],[(0,[z89,z0,z83,z2,z4,z5,z6]),(0,[z0,z87,z1,z49,z4,z5,z6]),(0,[z0,z1,z659,z2,z4,z5,z6]),(0,[z120,z0,z1,z4,z75,z5,z6]),(1,[z0,z1,z2,z4,z190,z6])],[(0,[z0,z1,z2,z4,z5,z660,z6]),(0,[z0,z1,z661,z2,z4,z5,z6]),(0,[z15,z0,z2,z4,z5,z196,z6]),(0,[z0,z1,z2,z662,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z102])],[(0,[z220,z0,z1,z38,z2,z4,z5]),(0,[z663,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z206,z2,z4,z5,z6]),(0,[z0,z664,z1,z2,z4,z5,z6])],[(0,[z665,z0,z1,z2,z4,z5,z6]),(1,[z0,z337,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z666,z6]),(0,[z89,z0,z109,z2,z4,z5,z6]),(0,[z89,z0,z1,z2,z4,z5,z196]),(0,[z0,z1,z2,z95,z4,z21,z6]),(0,[z0,z667,z1,z2,z4,z5,z6])],[(1,[z379,z1,z2,z4,z5,z6])],[(0,[z73,z0,z38,z2,z4,z5,z6]),(0,[z668,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z669]),(0,[z670,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z671,z5,z6])]],
   [[(0,[z104,z0,z1,z141,z4,z5,z6]),(0,[z0,z1,z2,z672,z4,z5,z6]),(0,[z0,z1,z2,z4,z673,z5,z6]),(1,[z0,z1,z466,z4,z5,z6])],[(0,[z674,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z675,z5,z6]),(0,[z39,z105,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z676,z5,z6]),(1,[z0,z1,z2,z4,z524,z6]),(0,[z212,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z586]),(1,[z0,z1,z2,z508,z4,z6])],[(0,[z0,z677,z1,z2,z4,z5,z6]),(0,[z678,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z82,z24])],[(0,[z0,z1,z2,z679,z4,z5,z6]),(1,[z600,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z460,z4,z5,z6]),(0,[z0,z1,z680,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z145,z102])],[(0,[z0,z1,z155,z2,z4,z5,z6]),(0,[z16,z0,z1,z2,z4,z5,z6]),(0,[z681,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z682,z5,z6]),(0,[z0,z1,z13,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z683])],[(0,[z119,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z684]),(0,[z0,z447,z1,z2,z4,z5,z6]),(0,[z685,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z686,z4,z5,z6]),(0,[z0,z1,z2,z4,z687,z5,z6])],[(0,[z0,z1,z337,z2,z4,z5,z6]),(1,[z0,z1,z4,z369,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z688]),(0,[z0,z1,z108,z141,z4,z5,z6]),(0,[z0,z122,z1,z2,z4,z5,z6]),(0,[z15,z600,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z37,z4,z524,z6])]],
   [[(0,[z147,z1,z38,z2,z4,z5,z6]),(0,[z689,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z90,z5,z6]),(0,[z97,z0,z2,z4,z5,z6,z102]),(0,[z0,z1,z2,z95,z290,z5,z6]),(0,[z1,z2,z4,z5,z6,z331,z143])],[(0,[z0,z38,z2,z4,z71,z5,z6]),(0,[z107,z277,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z207,z6]),(0,[z0,z1,z2,z690,z4,z5,z6])],[(0,[z39,z1,z38,z2,z4,z5,z6]),(0,[z89,z39,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z691,z6]),(0,[z0,z1,z692,z2,z4,z5,z6]),(0,[z0,z693,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z694,z5,z6]),(0,[z105,z0,z1,z2,z4,z149,z6]),(0,[z695,z0,z1,z2,z4,z5,z6]),(0,[z339,z0,z1,z36,z2,z5,z6]),(0,[z0,z1,z108,z2,z4,z171,z6]),(0,[z0,z1,z2,z146,z4,z5,z6])],[(0,[z0,z1,z2,z4,z696,z5,z6]),(0,[z0,z598,z1,z2,z4,z5,z6]),(0,[z1,z2,z85,z4,z98,z5,z6]),(0,[z0,z1,z2,z4,z697,z5,z6]),(0,[z698,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z188,z2,z4,z5,z6])],[(0,[z0,z1,z2,z699,z4,z5,z6]),(0,[z0,z1,z2,z700,z4,z5,z6]),(0,[z0,z1,z2,z4,z701,z5,z6])],[(0,[z104,z1,z2,z4,z5,z64,z6]),(0,[z702,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z36,z2,z5,z21,z6]),(0,[z0,z1,z2,z4,z5,z6,z703])],[(0,[z0,z1,z2,z4,z5,z704,z6]),(0,[z89,z0,z2,z4,z5,z6,z478]),(0,[z0,z1,z2,z4,z705,z5,z6]),(0,[z0,z1,z2,z4,z5,z706,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z376,z165,z4,z5]),(0,[z1,z2,z85,z5,z6,z684]),(0,[z39,z337,z2,z4,z5,z6]),(0,[z0,z1,z2,z707,z5,z6]),(0,[z0,z1,z4,z75,z332,z6]),(0,[z0,z2,z4,z5,z6,z708]),(0,[z0,z1,z4,z75,z709,z6]),(0,[z0,z1,z2,z57,z5,z710]),(0,[z23,z0,z2,z4,z485,z24])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z711,z2,z5,z6]),(0,[z0,z1,z712,z4,z5,z6]),(0,[z713,z1,z2,z4,z5,z6])],[(0,[z54,z541,z2,z4,z5,z64]),(0,[z1,z2,z4,z5,z64,z714]),(0,[z715,z1,z2,z4,z5,z6]),(0,[z0,z1,z36,z2,z578,z6])],[(0,[z147,z125,z38,z2,z4,z6]),(0,[z417,z0,z1,z165,z4,z5]),(0,[z0,z1,z412,z4,z5,z6]),(0,[z1,z2,z4,z5,z714,z40]),(0,[z15,z0,z2,z650,z5,z6]),(0,[z0,z1,z716,z4,z5,z6]),(0,[z0,z1,z4,z524,z50,z6]),(0,[z0,z1,z13,z4,z197,z6]),(0,[z0,z1,z2,z6,z225,z145]),(0,[z0,z1,z2,z4,z717,z6]),(0,[z180,z240,z2,z4,z5,z6])],[(0,[z0,z1,z2,z718,z5,z6]),(1,[z0,z2,z719,z5,z6]),(0,[z133,z0,z2,z4,z5,z6])],[(0,[z1,z38,z193,z4,z5,z6]),(0,[z0,z165,z2,z4,z5,z196]),(0,[z0,z720,z2,z4,z5,z6]),(0,[z0,z1,z134,z4,z5,z6]),(0,[z0,z227,z337,z2,z4,z6]),(0,[z0,z2,z4,z5,z196,z721]),(0,[z0,z1,z4,z722,z5,z6])],[(0,[z305,z0,z2,z5,z196,z6]),(0,[z0,z1,z723,z4,z5,z6]),(0,[z73,z569,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z724,z6]),(0,[z0,z1,z725,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z485])],[(0,[z0,z1,z248,z4,z5,z6]),(0,[z726,z1,z2,z4,z5,z6]),(0,[z99,z160,z2,z4,z207,z6]),(0,[z0,z1,z727,z4,z5,z6])]],
   [[],[(0,[z0,z27,z2,z719,z5,z6]),(0,[z0,z280,z4,z5,z6,z173])],[(0,[z305,z1,z2,z5,z64,z6]),(0,[z0,z1,z108,z4,z208,z6]),(0,[z0,z1,z280,z95,z5,z6])],[(0,[z0,z1,z728,z2,z4,z6]),(0,[z0,z1,z2,z4,z729,z6]),(0,[z0,z1,z153,z4,z290,z6]),(0,[z0,z1,z730,z4,z5,z6])],[(0,[z616,z38,z2,z4,z5,z6]),(0,[z0,z1,z731,z4,z5,z6]),(0,[z0,z1,z732,z4,z5,z6]),(0,[z0,z1,z733,z139,z5,z6]),(0,[z734,z1,z2,z4,z5,z6])],[(0,[z339,z0,z1,z5,z303,z143])],[(0,[z0,z1,z2,z5,z6,z735]),(0,[z0,z1,z736,z4,z5,z6]),(0,[z339,z0,z2,z5,z173,z143]),(0,[z0,z1,z737,z4,z5,z6]),(0,[z0,z1,z738,z4,z5,z6])],[(0,[z0,z1,z2,z739,z5,z6]),(0,[z0,z227,z2,z4,z562,z6]),(0,[z1,z2,z740,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z586]),(0,[z0,z1,z2,z4,z741,z6]),(0,[z0,z109,z611,z4,z5,z196])]],
   [[(0,[z0,z1,z742,z4,z5,z6]),(0,[z89,z417,z0,z4,z5,z6]),(0,[z0,z743,z2,z4,z5,z6]),(0,[z447,z1,z4,z75,z5,z6]),(0,[z0,z1,z2,z4,z744,z6]),(0,[z0,z1,z114,z13,z21,z6])],[(0,[z564,z38,z2,z4,z5,z6]),(0,[z0,z122,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z745]),(0,[z0,z1,z2,z5,z6,z746]),(0,[z0,z1,z2,z4,z747,z6]),(0,[z0,z1,z460,z5,z171,z6]),(0,[z0,z1,z13,z4,z709,z6]),(0,[z0,z1,z4,z748,z5,z6]),(0,[z0,z1,z276,z112,z5,z6])],[(0,[z220,z305,z0,z1,z2,z5]),(0,[z0,z1,z2,z4,z749,z6]),(0,[z120,z0,z1,z460,z5,z6]),(0,[z0,z1,z4,z5,z6,z750])],[(0,[z23,z0,z1,z201,z4,z6])],[(0,[z89,z39,z38,z2,z4,z5]),(0,[z0,z1,z36,z460,z5,z6]),(0,[z0,z1,z4,z75,z6,z189]),(0,[z339,z0,z1,z280,z5,z143])],[(0,[z0,z87,z4,z5,z6,z586]),(0,[z0,z1,z13,z2,z112,z6]),(0,[z0,z1,z2,z4,z14,z327])],[(0,[z73,z83,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z751,z6]),(0,[z0,z1,z2,z4,z5,z752])],[(0,[z78,z1,z155,z4,z5,z6]),(0,[z0,z1,z2,z753,z4,z6]),(0,[z0,z2,z5,z6,z145,z586])]],
   [[(0,[z0,z27,z446,z2,z5,z6]),(0,[z0,z754,z2,z4,z5,z6]),(0,[z84,z74,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z524,z6]),(0,[z0,z1,z2,z508,z4,z6])],[(0,[z345,z0,z2,z4,z196,z6]),(0,[z0,z1,z755,z4,z5,z6]),(0,[z187,z0,z1,z114,z5,z6]),(0,[z0,z1,z201,z4,z5,z6]),(0,[z0,z1,z188,z5,z50,z6])],[(0,[z756,z1,z2,z4,z5,z6])],[(0,[z413,z38,z2,z4,z5,z6]),(0,[z119,z1,z2,z4,z506,z6]),(0,[z757,z1,z2,z4,z5,z6]),(0,[z107,z0,z4,z5,z6,z586]),(0,[z758,z1,z2,z4,z5,z6]),(0,[z0,z1,z759,z4,z5,z6]),(0,[z0,z1,z2,z18,z21,z6]),(0,[z0,z1,z2,z146,z578,z6]),(0,[z339,z0,z1,z2,z508,z6]),(0,[z0,z4,z5,z6,z82,z485])],[(0,[z305,z147,z38,z2,z5,z6]),(0,[z212,z1,z2,z4,z5,z6]),(0,[z0,z1,z307,z4,z75,z6]),(0,[z760,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z761,z207,z6]),(0,[z1,z101,z2,z4,z6,z394]),(0,[z23,z0,z1,z2,z4,z403])],[(0,[z345,z1,z2,z4,z64,z6]),(0,[z1,z740,z141,z4,z5,z6]),(0,[z0,z1,z141,z460,z5,z6]),(0,[z0,z1,z4,z369,z5,z6]),(0,[z0,z1,z280,z4,z6,z366])],[(0,[z147,z380,z38,z2,z5,z6]),(0,[z762,z0,z1,z2,z5,z6]),(0,[z212,z1,z412,z4,z5,z6])],[(0,[z0,z1,z376,z380,z5,z6]),(0,[z345,z0,z1,z380,z2,z6]),(0,[z220,z345,z0,z1,z2,z4]),(0,[z0,z1,z763,z4,z5,z6]),(0,[z0,z1,z764,z4,z5,z6]),(0,[z765,z1,z2,z4,z5,z6])]],
   [[(0,[z107,z0,z29,z4,z5,z6]),(0,[z0,z1,z2,z4,z766,z6]),(0,[z0,z1,z2,z767,z5,z6]),(0,[z0,z1,z2,z768,z5,z6]),(0,[z0,z1,z769,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z770]),(0,[z180,z0,z280,z4,z5,z6]),(0,[z0,z771,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z772,z6]),(0,[z773,z0,z2,z4,z5,z6]),(0,[z119,z337,z2,z4,z5,z6]),(0,[z0,z1,z774,z4,z5,z6]),(0,[z15,z600,z2,z71,z5,z6]),(0,[z775,z1,z2,z4,z5,z6]),(0,[z0,z1,z13,z4,z6,z375]),(0,[z0,z1,z2,z146,z14,z6])],[(0,[z417,z0,z1,z380,z5,z6]),(0,[z0,z1,z2,z4,z5,z776]),(0,[z0,z1,z777,z4,z5,z6]),(0,[z1,z2,z4,z5,z778,z6]),(0,[z0,z2,z232,z5,z6,z622]),(0,[z0,z1,z13,z4,z493,z6]),(0,[z0,z1,z280,z5,z127,z6])],[(0,[z107,z0,z690,z4,z5,z6]),(0,[z0,z1,z2,z4,z779,z6]),(0,[z0,z1,z2,z4,z14,z752])],[(0,[z305,z417,z0,z1,z5,z6]),(0,[z78,z447,z1,z4,z5,z6]),(0,[z0,z1,z2,z780,z5,z6]),(0,[z781,z1,z2,z4,z5,z6]),(0,[z0,z1,z108,z4,z72,z6]),(0,[z0,z1,z2,z422,z290,z6]),(0,[z240,z2,z4,z5,z6,z173])],[(0,[z104,z447,z1,z4,z5,z6]),(0,[z339,z240,z1,z2,z5,z143])],[(0,[z220,z0,z1,z376,z4,z5]),(0,[z89,z0,z2,z4,z5,z721]),(0,[z0,z1,z13,z4,z395,z6]),(0,[z0,z1,z13,z276,z4,z6]),(0,[z0,z1,z201,z4,z14,z6])],[(0,[z0,z782,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z64,z538]),(0,[z783,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z784]),(0,[z0,z1,z2,z785,z5,z6]),(0,[z0,z1,z108,z4,z197,z6]),(0,[z0,z1,z153,z4,z21,z6]),(0,[z0,z1,z360,z95,z5,z6])]],
   [[(0,[z16,z299,z2,z98,z5,z6]),(0,[z541,z2,z4,z5,z64,z6]),(0,[z0,z1,z786,z4,z5,z6])],[(0,[z1,z787,z2,z4,z5,z6]),(0,[z99,z0,z2,z4,z207,z6]),(0,[z788,z0,z2,z4,z5,z6])],[(0,[z0,z1,z2,z789,z5,z6]),(0,[z0,z1,z111,z4,z5,z6]),(0,[z1,z2,z790,z4,z5,z6]),(0,[z791,z1,z2,z4,z5,z6]),(0,[z212,z2,z4,z5,z6,z586])],[(0,[z0,z1,z4,z792,z5,z6]),(0,[z494,z0,z1,z2,z5,z143]),(0,[z0,z1,z2,z95,z793,z6]),(0,[z0,z1,z2,z508,z112,z6]),(0,[z0,z1,z794,z4,z5,z6])],[(0,[z417,z0,z4,z5,z196,z6]),(0,[z0,z795,z2,z4,z5,z6]),(0,[z107,z0,z17,z4,z5,z6]),(0,[z379,z109,z2,z4,z5,z196])],[(0,[z78,z1,z453,z4,z5,z6]),(0,[z0,z1,z796,z4,z5,z6]),(0,[z797,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z798])],[(0,[z0,z1,z2,z4,z5,z799]),(0,[z39,z1,z2,z4,z5,z40]),(0,[z258,z1,z4,z5,z6,z82])],[(0,[z0,z1,z800,z4,z5,z6]),(0,[z0,z2,z801,z4,z5,z6]),(0,[z0,z1,z2,z33,z5,z6]),(0,[z0,z1,z2,z508,z21,z6])]],
   [[(0,[z417,z1,z4,z5,z64,z6]),(0,[z39,z1,z412,z4,z5,z40]),(0,[z802,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z803,z6]),(0,[z0,z1,z2,z146,z21,z6])],[(0,[z0,z1,z4,z804,z5,z6]),(0,[z0,z1,z2,z4,z6,z805]),(0,[z0,z1,z2,z4,z806,z6]),(0,[z107,z0,z4,z5,z6,z43]),(0,[z0,z1,z807,z4,z5,z6]),(0,[z0,z1,z114,z111,z5,z6])],[(0,[z0,z1,z2,z808,z5,z6]),(0,[z345,z0,z227,z2,z4,z6]),(0,[z1,z2,z4,z5,z6,z809]),(0,[z99,z195,z2,z4,z207,z6]),(0,[z0,z1,z188,z139,z5,z6])],[(0,[z147,z417,z38,z4,z5,z6]),(0,[z305,z1,z2,z98,z5,z6]),(0,[z0,z1,z810,z4,z5,z6])],[(0,[z0,z1,z811,z4,z5,z6]),(0,[z548,z38,z2,z4,z5,z6]),(0,[z39,z1,z248,z4,z5,z40]),(0,[z1,z2,z4,z5,z6,z812]),(0,[z0,z1,z36,z294,z5,z6]),(0,[z525,z0,z1,z108,z4,z6]),(0,[z1,z2,z4,z6,z366,z331])],[(0,[z0,z813,z2,z4,z5,z6]),(0,[z0,z87,z801,z4,z5,z6]),(0,[z0,z1,z108,z4,z709,z6]),(0,[z97,z212,z2,z4,z5,z6]),(0,[z0,z1,z4,z814,z5,z6]),(0,[z23,z133,z0,z2,z4,z24])],[(0,[z815,z1,z2,z4,z5,z6]),(0,[z1,z816,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z817,z6]),(1,[z0,z1,z2,z5,z710]),(0,[z23,z0,z1,z214,z4,z24])],[(0,[z0,z818,z1,z4,z5,z6]),(0,[z1,z188,z2,z5,z6,z394])]],
   [[(0,[z447,z2,z4,z5,z196,z6]),(0,[z0,z1,z95,z111,z290,z6])],[(0,[z0,z1,z2,z4,z819,z6]),(0,[z0,z1,z2,z4,z5,z820]),(0,[z0,z1,z114,z2,z479,z6]),(0,[z0,z1,z108,z2,z112,z6]),(0,[z0,z1,z101,z2,z6,z145])],[(0,[z821,z1,z2,z4,z5,z6]),(0,[z0,z1,z822,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z823])],[(0,[z147,z38,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z824]),(0,[z0,z825,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z826,z6]),(0,[z89,z0,z106,z2,z4,z5]),(0,[z107,z0,z801,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z721]),(0,[z0,z1,z13,z460,z75,z6]),(0,[z0,z101,z2,z4,z6,z586]),(0,[z0,z1,z827,z4,z5,z6])],[(0,[z0,z1,z2,z4,z828,z6]),(0,[z97,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z829]),(0,[z0,z1,z2,z830,z5,z6]),(0,[z120,z212,z1,z4,z5,z102]),(0,[z831,z1,z2,z4,z5,z6])],[(0,[z0,z165,z541,z2,z4,z5]),(0,[z0,z1,z4,z5,z832,z102]),(0,[z0,z1,z2,z5,z710,z143]),(0,[z2,z4,z5,z6,z199,z485])],[(0,[z345,z305,z0,z1,z2,z6]),(0,[z0,z1,z2,z833,z4,z6]),(0,[z119,z1,z193,z4,z149,z6])],[(0,[z0,z1,z834,z4,z5,z6]),(0,[z835,z1,z2,z4,z5,z6])]],
   [[(0,[z590,z83,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z50,z223]),(0,[z1,z2,z4,z6,z225,z394]),(0,[z1,z2,z4,z836,z5,z6])],[(0,[z417,z78,z1,z4,z5,z6]),(0,[z39,z305,z1,z2,z5,z6]),(0,[z0,z1,z37,z231,z5,z6])],[(0,[z1,z165,z110,z2,z4,z5]),(0,[z0,z1,z837,z4,z5,z6]),(0,[z0,z1,z101,z141,z4,z6]),(0,[z0,z1,z4,z838,z5,z6]),(0,[z120,z0,z1,z4,z5,z102])],[(0,[z0,z1,z49,z4,z5,z582])],[(0,[z0,z1,z839,z4,z5,z6]),(0,[z537,z83,z2,z4,z5,z6]),(0,[z447,z1,z108,z4,z5,z6]),(0,[z0,z1,z2,z840,z5,z6]),(0,[z99,z0,z4,z369,z207,z6]),(0,[z0,z1,z188,z294,z5,z6])],[(0,[z841,z0,z2,z4,z5,z6]),(0,[z0,z87,z1,z460,z5,z6]),(0,[z0,z87,z1,z101,z4,z6]),(0,[z0,z1,z842,z4,z5,z6]),(0,[z525,z0,z1,z4,z5,z102])],[(0,[z0,z1,z2,z4,z6,z843]),(0,[z844,z1,z2,z4,z5,z6])]],
   [[(0,[z417,z1,z141,z4,z5,z6]),(0,[z0,z1,z845,z2,z4,z6]),(0,[z0,z1,z846,z4,z5,z6]),(0,[z0,z1,z2,z793,z21,z6])],[(0,[z345,z417,z0,z1,z4,z6]),(0,[z847,z0,z1,z4,z5,z6])],[(0,[z195,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z848,z5,z6]),(0,[z345,z0,z337,z2,z4,z6]),(0,[z0,z849,z2,z4,z5,z6]),(0,[z850,z1,z2,z4,z5,z6]),(0,[z0,z1,z108,z276,z4,z6]),(0,[z0,z1,z280,z508,z4,z6])],[(0,[z0,z1,z108,z4,z200,z6]),(0,[z851,z1,z2,z4,z5,z6]),(0,[z89,z0,z2,z4,z5,z542]),(0,[z0,z1,z188,z5,z171,z6]),(0,[z0,z1,z2,z4,z6,z225]),(0,[z1,z852,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z121,z14])],[(0,[z39,z1,z2,z4,z5,z184]),(0,[z104,z1,z740,z4,z5,z6]),(0,[z0,z1,z141,z4,z524,z6]),(0,[z0,z1,z4,z5,z6,z853]),(0,[z107,z0,z1,z460,z5,z6]),(0,[z0,z1,z4,z524,z197,z6]),(0,[z0,z2,z4,z5,z6,z854]),(0,[z0,z1,z2,z20,z112,z6]),(0,[z133,z258,z2,z4,z5,z6]),(0,[z0,z2,z146,z5,z6,z485])],[(0,[z147,z376,z38,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z714]),(0,[z89,z0,z2,z4,z5,z547]),(0,[z0,z1,z36,z5,z6,z474]),(0,[z855,z0,z1,z2,z5,z6]),(0,[z856,z0,z2,z4,z5,z6]),(0,[z23,z0,z1,z2,z33,z24])],[(0,[z0,z1,z857,z4,z5,z6]),(0,[z0,z1,z858,z4,z5,z6]),(0,[z0,z1,z153,z4,z5,z6]),(0,[z859,z1,z2,z4,z5,z6]),(0,[z0,z860,z2,z4,z5,z6])],[(0,[z0,z1,z188,z2,z5,z6]),(0,[z0,z1,z2,z21,z6,z403])]],
   [[(0,[z73,z256,z2,z4,z5,z6]),(0,[z107,z277,z17,z4,z5,z6]),(0,[z89,z0,z2,z4,z5,z401]),(0,[z0,z1,z4,z5,z50,z832]),(0,[z0,z1,z2,z20,z793,z6]),(0,[z258,z1,z2,z5,z6,z217])],[(0,[z99,z0,z337,z2,z4,z6]),(0,[z105,z1,z2,z4,z751,z6]),(0,[z0,z1,z2,z861,z5,z6]),(0,[z0,z1,z862,z4,z5,z6]),(0,[z0,z1,z36,z733,z5,z6])],[(0,[z0,z1,z165,z2,z4,z5]),(0,[z0,z1,z863,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z864]),(0,[z0,z865,z2,z4,z5,z6]),(0,[z74,z2,z4,z5,z196,z6]),(0,[z0,z1,z101,z4,z50,z6]),(0,[z0,z1,z2,z95,z290,z6]),(0,[z0,z1,z2,z57,z5,z127])],[(0,[z0,z1,z108,z4,z171,z6]),(0,[z0,z1,z2,z866,z5,z6]),(0,[z0,z2,z4,z6,z366,z173])],[(0,[z0,z1,z2,z867,z5,z6]),(0,[z0,z1,z2,z868,z5,z6]),(0,[z339,z0,z1,z466,z5,z143]),(0,[z180,z0,z4,z5,z6,z303])],[(0,[z1,z155,z740,z4,z5,z6]),(0,[z0,z1,z869,z4,z5,z6]),(0,[z870,z1,z2,z4,z5,z6]),(0,[z871,z1,z2,z4,z5,z6]),(0,[z120,z0,z1,z101,z4,z6])],[(0,[z54,z1,z2,z4,z5,z714]),(0,[z120,z0,z1,z4,z5,z703]),(0,[z120,z0,z1,z188,z5,z102]),(0,[z0,z188,z2,z5,z6,z586]),(0,[z0,z1,z4,z6,z366,z303])],[(0,[z0,z872,z2,z4,z5,z6]),(0,[z0,z1,z2,z873,z5,z6]),(0,[z15,z0,z28,z71,z5,z6]),(0,[z0,z1,z2,z146,z5,z6])]],
   [[(0,[z1,z2,z85,z874,z5,z6]),(0,[z54,z1,z2,z4,z5,z64]),(0,[z0,z1,z2,z4,z6,z875]),(0,[z0,z1,z37,z733,z5,z6]),(0,[z0,z1,z214,z112,z5,z6])],[(0,[z0,z1,z380,z2,z5,z6]),(0,[z0,z1,z2,z876,z5,z6]),(0,[z0,z1,z114,z675,z5,z6]),(0,[z877,z0,z2,z4,z5,z6]),(0,[z0,z801,z17,z4,z5,z6]),(0,[z0,z1,z13,z460,z5,z6])],[(0,[z0,z1,z155,z460,z5,z6]),(0,[z878,z0,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z43]),(0,[z0,z1,z2,z4,z5,z879]),(0,[z0,z1,z13,z4,z682,z6]),(0,[z0,z1,z4,z5,z6,z832]),(0,[z133,z0,z2,z146,z5,z6])],[(0,[z39,z345,z1,z2,z4,z6]),(0,[z0,z1,z4,z880,z5,z6]),(0,[z0,z1,z881,z4,z5,z6]),(0,[z84,z299,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z199]),(0,[z0,z109,z2,z4,z5,z196]),(0,[z0,z1,z36,z67,z5,z6]),(0,[z0,z1,z153,z4,z14,z6]),(0,[z0,z1,z2,z290,z6,z213])],[(0,[z0,z1,z2,z882,z5,z6]),(0,[z16,z598,z2,z98,z5,z6]),(0,[z883,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z752])],[(0,[z38,z2,z4,z230,z5,z6]),(0,[z0,z1,z884,z4,z5,z6])],[(0,[z0,z1,z2,z4,z709,z6]),(1,[z0,z1,z2,z793,z6])],[(0,[z0,z1,z4,z5,z6,z885]),(0,[z120,z0,z1,z4,z5,z832]),(0,[z133,z0,z201,z4,z5,z6])]],
   [[(0,[z0,z1,z886,z4,z5,z6]),(0,[z0,z1,z2,z4,z887,z6]),(0,[z0,z1,z216,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z888]),(0,[z0,z2,z4,z6,z225,z586]),(0,[z889,z0,z1,z4,z5,z6])],[(0,[z23,z0,z1,z2,z217,z24])],[(0,[z0,z1,z2,z890,z5,z6]),(0,[z220,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z891,z6]),(0,[z0,z1,z2,z892,z5,z6])],[(0,[z0,z1,z4,z5,z6,z893]),(0,[z0,z1,z4,z5,z6,z82])],[(0,[z0,z1,z2,z4,z894,z6]),(0,[z16,z74,z1,z2,z5,z6]),(1,[z0,z2,z4,z5,z721]),(0,[z0,z2,z4,z5,z721,z478]),(0,[z0,z1,z13,z75,z76,z6]),(0,[z895,z1,z2,z4,z5,z6]),(0,[z0,z1,z896,z4,z5,z6]),(0,[z1,z2,z508,z4,z6,z331])],[(0,[z345,z0,z2,z4,z207,z6]),(0,[z39,z1,z2,z4,z5,z264]),(0,[z897,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z898,z5,z6])],[(0,[z899,z0,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z6,z900]),(0,[z73,z396,z2,z4,z5,z6]),(0,[z104,z1,z412,z4,z5,z6]),(0,[z901,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z76,z6]),(0,[z494,z0,z1,z2,z20,z6]),(0,[z339,z0,z1,z280,z5,z6]),(0,[z133,z0,z4,z5,z6,z82])],[(0,[z0,z1,z2,z902,z5,z6]),(0,[z903,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z904])]],
   [[(0,[z54,z122,z2,z4,z5,z64]),(0,[z905,z1,z2,z4,z5,z6]),(0,[z0,z1,z906,z4,z5,z6]),(0,[z110,z2,z4,z5,z196,z6]),(0,[z0,z1,z37,z516,z5,z6]),(0,[z240,z1,z2,z4,z6,z366]),(0,[z0,z1,z4,z5,z6,z907])],[(0,[z305,z0,z1,z2,z5,z6]),(0,[z305,z0,z2,z71,z5,z6]),(0,[z908,z0,z337,z4,z5,z6]),(0,[z0,z909,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z752])],[(0,[z0,z1,z4,z5,z6,z910]),(0,[z15,z0,z2,z719,z5,z6]),(0,[z0,z2,z4,z719,z5,z6]),(0,[z160,z2,z4,z5,z196,z6]),(0,[z0,z911,z2,z4,z5,z6]),(0,[z0,z1,z2,z95,z112,z6]),(0,[z240,z1,z4,z5,z6,z303])],[(0,[z0,z1,z2,z4,z912,z6]),(0,[z0,z1,z2,z4,z913,z6]),(0,[z0,z1,z2,z914,z5,z6]),(0,[z0,z1,z2,z4,z915,z6]),(0,[z0,z27,z2,z232,z5,z6]),(0,[z916,z1,z2,z4,z5,z6]),(0,[z0,z1,z294,z4,z578,z6]),(0,[z23,z0,z1,z2,z146,z24])],[(0,[z345,z160,z1,z2,z4,z6]),(0,[z0,z1,z917,z4,z5,z6])],[(0,[z918,z0,z2,z4,z5,z6]),(0,[z919,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z721]),(0,[z0,z1,z49,z4,z5,z832])],[(0,[z447,z1,z2,z4,z5,z6]),(0,[z73,z1,z412,z4,z5,z6]),(0,[z0,z1,z2,z920,z5,z6]),(0,[z89,z74,z2,z4,z5,z6])],[(0,[z0,z27,z2,z263,z5,z6]),(0,[z1,z155,z412,z4,z5,z6]),(0,[z0,z1,z108,z4,z495,z6]),(0,[z921,z1,z2,z4,z5,z6]),(0,[z0,z922,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z710]),(0,[z0,z1,z201,z146,z5,z6])]],
   [[(0,[z305,z0,z1,z376,z5,z6]),(0,[z0,z923,z2,z4,z5,z6]),(0,[z0,z924,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z925]),(0,[z0,z1,z2,z926,z5,z6]),(0,[z0,z1,z114,z5,z48,z6]),(0,[z1,z4,z5,z6,z82,z199])],[(0,[z410,z1,z141,z4,z5,z6]),(0,[z0,z87,z1,z188,z5,z6]),(0,[z15,z0,z2,z71,z5,z6])],[(0,[z0,z4,z5,z6,z586,z43]),(0,[z0,z1,z36,z37,z479,z6])],[(0,[z160,z2,z4,z5,z207,z6])],[(0,[z1,z165,z2,z4,z5,z64]),(0,[z0,z1,z2,z927,z4,z6]),(0,[z0,z1,z2,z4,z928,z6]),(0,[z0,z1,z36,z5,z395,z6]),(0,[z97,z2,z4,z5,z6,z394]),(0,[z0,z1,z294,z4,z190,z6])],[(0,[z39,z417,z1,z4,z5,z6]),(0,[z0,z87,z1,z4,z524,z6]),(0,[z109,z110,z2,z4,z5,z196]),(0,[z0,z1,z276,z4,z5,z6]),(0,[z0,z1,z929,z4,z5,z6]),(0,[z0,z2,z5,z6,z217,z485])],[(0,[z685,z38,z2,z4,z5,z6]),(0,[z15,z0,z299,z2,z5,z6]),(0,[z0,z1,z280,z4,z5,z6])],[(0,[z84,z1,z2,z874,z5,z6])]],
   [[(0,[z0,z87,z647,z4,z5,z6]),(0,[z0,z1,z114,z5,z80,z6]),(0,[z0,z1,z4,z524,z171,z6])],[(0,[z89,z0,z2,z4,z5,z478]),(0,[z930,z0,z2,z4,z5,z6])],[],[(0,[z339,z0,z1,z360,z5,z6]),(0,[z180,z2,z4,z5,z6,z331])],[(0,[z0,z1,z931,z4,z5,z6]),(0,[z0,z1,z2,z932,z5,z6]),(0,[z1,z2,z4,z5,z6,z933]),(0,[z0,z1,z114,z448,z5,z6])],[(0,[z38,z2,z4,z5,z320,z6]),(0,[z0,z299,z2,z4,z5,z6]),(0,[z39,z1,z110,z2,z4,z5])],[(0,[z299,z2,z4,z5,z64,z6]),(0,[z240,z1,z2,z4,z5,z6]),(0,[z0,z934,z2,z4,z5,z6]),(0,[z0,z1,z2,z95,z682,z6]),(0,[z0,z1,z2,z20,z578,z6]),(0,[z0,z1,z2,z95,z6,z528]),(0,[z0,z2,z4,z935,z5,z6])],[(0,[z0,z1,z936,z4,z5,z6]),(0,[z337,z2,z4,z5,z64,z6]),(0,[z0,z1,z4,z937,z5,z6]),(0,[z0,z1,z49,z4,z5,z706])]],
   [[(0,[z0,z938,z2,z4,z5,z6]),(0,[z120,z0,z1,z188,z5,z6]),(0,[z23,z0,z1,z2,z4,z24])],[(0,[z1,z38,z412,z4,z5,z6]),(0,[z39,z1,z165,z2,z4,z5]),(0,[z0,z1,z2,z4,z939,z6]),(0,[z0,z1,z2,z4,z940,z6]),(0,[z1,z2,z4,z5,z6,z941]),(0,[z0,z1,z942,z4,z5,z6])],[(0,[z89,z447,z2,z4,z5,z6]),(0,[z943,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z944,z5,z6])],[(0,[z1,z38,z134,z4,z5,z6]),(0,[z945,z1,z2,z4,z5,z6]),(0,[z339,z0,z1,z2,z5,z403]),(0,[z946,z1,z2,z4,z5,z6]),(0,[z0,z2,z508,z4,z6,z173])],[(0,[z154,z38,z2,z4,z5,z6]),(0,[z345,z119,z1,z2,z4,z6]),(0,[z0,z1,z2,z947,z5,z6]),(0,[z120,z0,z1,z4,z524,z6])],[(0,[z0,z1,z2,z948,z5,z6]),(0,[z0,z1,z2,z95,z357,z6]),(0,[z23,z258,z1,z2,z4,z24])],[(0,[z0,z1,z4,z5,z6,z949]),(0,[z0,z1,z2,z329,z21,z6]),(0,[z0,z1,z36,z4,z524,z6]),(0,[z0,z2,z4,z5,z6,z950]),(0,[z951,z1,z2,z4,z5,z6]),(0,[z97,z0,z2,z4,z6,z225]),(0,[z339,z0,z1,z2,z508,z143]),(0,[z0,z1,z508,z4,z6,z303])],[(0,[z0,z1,z193,z4,z5,z6]),(0,[z0,z1,z2,z952,z5,z6]),(0,[z1,z2,z4,z5,z6,z953]),(0,[z0,z1,z4,z5,z954,z6]),(0,[z0,z1,z4,z197,z5,z6]),(0,[z0,z2,z955,z4,z5,z6]),(0,[z1,z956,z2,z4,z5,z6])]],
   [[(0,[z74,z1,z2,z4,z5,z6]),(0,[z0,z1,z957,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z331]),(0,[z0,z1,z958,z4,z5,z6]),(0,[z160,z227,z2,z4,z5,z6]),(0,[z0,z1,z13,z4,z524,z6]),(0,[z0,z1,z37,z5,z6,z583]),(0,[z1,z2,z959,z4,z5,z6])],[(0,[z345,z1,z2,z4,z150,z6]),(0,[z0,z1,z2,z4,z960,z6]),(0,[z1,z2,z4,z5,z6,z961]),(0,[z0,z1,z962,z4,z5,z6])],[(0,[z0,z725,z541,z4,z5,z6]),(0,[z447,z1,z114,z4,z5,z6]),(0,[z0,z2,z4,z90,z761,z6]),(0,[z963,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z964,z5,z6]),(0,[z97,z0,z188,z2,z5,z6])],[(0,[z0,z787,z2,z4,z5,z6]),(0,[z107,z0,z414,z4,z5,z6]),(0,[z0,z965,z2,z4,z5,z6]),(0,[z120,z0,z4,z5,z586,z102])],[(0,[z0,z1,z2,z4,z966,z6]),(0,[z0,z1,z967,z4,z5,z6]),(0,[z0,z1,z114,z139,z5,z6]),(0,[z120,z0,z1,z5,z145,z102])],[(1,[z1,z2,z4,z5,z714]),(0,[z15,z0,z216,z71,z5,z6]),(0,[z339,z0,z1,z2,z5,z710])],[(0,[z345,z0,z1,z2,z4,z6]),(0,[z78,z1,z740,z4,z5,z6]),(0,[z0,z1,z188,z155,z5,z6]),(0,[z968,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z139,z524,z6]),(0,[z258,z2,z4,z5,z6,z485]),(0,[z0,z969,z2,z4,z5,z6])],[(0,[z0,z1,z2,z970,z5,z6]),(0,[z0,z1,z971,z4,z5,z6]),(0,[z107,z0,z1,z101,z4,z6]),(0,[z187,z0,z1,z4,z5,z102])]],
   [[(0,[z787,z38,z2,z4,z5,z6]),(0,[z0,z1,z2,z972,z5,z6]),(0,[z0,z1,z973,z4,z5,z6])],[(0,[z0,z1,z2,z974,z5,z6]),(0,[z0,z1,z2,z4,z479,z6]),(0,[z339,z0,z1,z2,z578,z143]),(0,[z1,z4,z5,z6,z303,z331])],[(0,[z1,z110,z2,z4,z5,z6]),(0,[z417,z447,z1,z4,z5,z6]),(0,[z0,z1,z2,z975,z5,z6]),(0,[z1,z2,z4,z5,z64,z135]),(0,[z97,z0,z101,z2,z4,z6]),(0,[z0,z1,z2,z508,z95,z6]),(0,[z1,z201,z4,z5,z6,z199])],[(0,[z212,z1,z141,z4,z5,z6]),(0,[z0,z1,z976,z4,z5,z6]),(0,[z0,z109,z541,z2,z4,z5]),(0,[z0,z1,z360,z4,z5,z6]),(0,[z977,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z20,z21,z6]),(0,[z23,z0,z1,z2,z112,z24]),(0,[z0,z978,z2,z4,z5,z6])],[(0,[z83,z787,z2,z4,z5,z6]),(0,[z0,z979,z2,z4,z5,z6]),(0,[z0,z2,z719,z71,z5,z6]),(0,[z0,z1,z2,z5,z6,z980]),(0,[z1,z981,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z982,z6]),(0,[z0,z983,z2,z4,z5,z6])],[(0,[z345,z0,z1,z376,z4,z6]),(0,[z0,z984,z2,z4,z5,z6]),(0,[z240,z1,z2,z508,z4,z6]),(0,[z180,z0,z2,z4,z6,z366])],[(0,[z0,z1,z101,z155,z4,z6]),(0,[z1,z2,z874,z98,z5,z6]),(0,[z0,z1,z985,z4,z5,z6]),(0,[z0,z1,z2,z986,z4,z6]),(0,[z0,z1,z13,z4,z75,z6])],[(0,[z0,z1,z987,z2,z5,z6]),(0,[z89,z0,z2,z4,z5,z25]),(0,[z0,z988,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z761,z6]),(0,[z0,z989,z2,z4,z5,z6]),(0,[z0,z1,z2,z990,z5,z6]),(0,[z0,z1,z49,z4,z5,z50]),(0,[z0,z1,z2,z4,z793,z6]),(0,[z0,z1,z991,z4,z5,z6])]],
   [[(0,[z104,z1,z141,z4,z5,z6]),(0,[z0,z1,z13,z2,z76,z6]),(0,[z23,z0,z1,z201,z4,z24])],[(0,[z0,z1,z992,z4,z5,z6]),(0,[z0,z1,z125,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z993]),(0,[z0,z1,z2,z5,z6,z994]),(0,[z0,z1,z2,z4,z751,z6]),(1,[z0,z1,z4,z709,z6]),(0,[z0,z1,z108,z4,z581,z6]),(0,[z0,z1,z995,z4,z5,z6]),(0,[z0,z2,z996,z4,z5,z6]),(0,[z0,z1,z2,z57,z578,z6]),(0,[z0,z1,z997,z4,z5,z6])],[(0,[z0,z1,z101,z2,z4,z6]),(0,[z339,z0,z1,z2,z190,z143]),(0,[z0,z1,z2,z112,z121,z6])],[(1,[z787,z2,z4,z5,z6]),(0,[z998,z0,z1,z4,z5,z6]),(0,[z0,z999,z2,z4,z5,z6])],[(0,[z220,z0,z1,z125,z2,z4]),(0,[z0,z1,z4,z5,z1000,z6]),(0,[z0,z1,z2,z1001,z5,z6]),(0,[z0,z1,z460,z5,z50,z6])],[(0,[z305,z84,z1,z2,z5,z6]),(0,[z0,z1,z4,z1002,z5,z6]),(0,[z0,z1,z1003,z4,z5,z6]),(0,[z0,z1,z460,z111,z5,z6]),(0,[z0,z1,z2,z112,z5,z6]),(0,[z339,z180,z0,z2,z5,z143])],[(0,[z0,z1,z2,z4,z1004,z6]),(0,[z0,z1,z2,z1005,z5,z6]),(0,[z0,z87,z224,z4,z5,z6]),(0,[z1006,z1,z2,z4,z5,z6])],[(0,[z0,z1,z380,z125,z2,z6]),(0,[z0,z1,z2,z1007,z5,z6]),(0,[z0,z1,z1008,z4,z5,z6]),(0,[z0,z109,z4,z5,z196,z43]),(0,[z0,z1,z114,z294,z5,z6]),(0,[z0,z1,z280,z5,z21,z6])]],
   [[(0,[z160,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1009]),(0,[z0,z1,z2,z5,z1010,z6]),(0,[z107,z212,z1,z4,z5,z6]),(0,[z1011,z1,z2,z4,z5,z6]),(0,[z0,z227,z2,z4,z761,z6]),(0,[z0,z1,z2,z4,z6,z1012])],[(0,[z0,z1,z1013,z4,z5,z6]),(0,[z0,z1,z1014,z4,z5,z6]),(0,[z1015,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1016,z6]),(0,[z0,z1,z36,z472,z5,z6]),(0,[z1017,z1,z2,z4,z5,z6]),(0,[z23,z0,z1,z2,z4,z703]),(0,[z1,z2,z146,z5,z6,z199])],[(0,[z1018,z0,z1,z4,z5,z6]),(0,[z0,z1019,z2,z4,z5,z6]),(0,[z0,z1020,z2,z4,z5,z6]),(0,[z0,z1,z188,z101,z2,z6])],[(0,[z0,z1,z2,z4,z1021,z6]),(0,[z0,z1,z2,z4,z121,z22]),(0,[z0,z1,z276,z33,z5,z6]),(0,[z23,z0,z1,z2,z146,z6])],[(0,[z0,z1,z1022,z4,z5,z6]),(0,[z119,z1,z580,z4,z149,z6]),(0,[z23,z0,z1,z276,z4,z24])],[(0,[z39,z1,z2,z4,z5,z444]),(0,[z84,z1,z425,z2,z5,z6]),(0,[z0,z1,z1023,z4,z5,z6]),(0,[z0,z1,z2,z4,z1024,z6]),(0,[z1025,z0,z2,z4,z5,z6])],[(0,[z0,z1,z1026,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z1027]),(0,[z0,z1,z2,z460,z5,z6])],[(0,[z78,z1,z368,z4,z5,z6]),(0,[z0,z1028,z2,z4,z5,z6]),(0,[z0,z1,z801,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z173]),(0,[z339,z0,z1,z2,z5,z501]),(0,[z0,z1,z294,z4,z5,z6]),(0,[z120,z1,z4,z5,z394,z102]),(0,[z1,z280,z4,z5,z6,z331]),(0,[z133,z2,z4,z5,z6,z199])]],
   [[(0,[z421,z38,z2,z4,z5,z6]),(0,[z337,z2,z4,z5,z150,z6]),(0,[z119,z160,z1,z2,z4,z6]),(0,[z39,z664,z1,z2,z4,z5]),(0,[z0,z1,z1029,z2,z5,z6]),(0,[z0,z1,z2,z1030,z5,z6]),(0,[z1031,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z90,z6,z483]),(0,[z0,z1,z4,z709,z171,z6])],[(1,[z1,z2,z874,z5,z6]),(1,[z1,z2,z4,z751,z6]),(0,[z0,z87,z432,z4,z5,z6]),(0,[z1,z1032,z2,z4,z5,z6]),(0,[z212,z1,z2,z4,z6,z225]),(0,[z1,z2,z4,z5,z6,z1033]),(0,[z0,z1,z146,z5,z6,z82])],[(0,[z0,z1,z2,z1034,z5,z6]),(0,[z0,z1,z4,z5,z6,z303]),(0,[z97,z0,z2,z5,z6,z145])],[(0,[z0,z541,z2,z4,z5,z6]),(0,[z0,z1,z1035,z4,z5,z6]),(0,[z447,z1,z4,z5,z6,z102]),(0,[z180,z0,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1036])],[(0,[z16,z1,z2,z98,z5,z6]),(0,[z39,z299,z2,z4,z5,z6]),(0,[z0,z1,z1037,z4,z5,z6]),(0,[z0,z227,z2,z4,z90,z6]),(0,[z1038,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1039]),(0,[z0,z1,z2,z578,z6,z143]),(0,[z339,z0,z1,z2,z366,z143])],[(0,[z908,z0,z1,z4,z5,z6]),(0,[z0,z1,z1040,z4,z5,z6]),(0,[z0,z1,z2,z472,z290,z6]),(0,[z212,z1,z188,z2,z5,z6])],[(0,[z0,z1,z2,z4,z1041,z6]),(0,[z0,z1,z2,z1042,z5,z6]),(0,[z0,z1,z1043,z4,z5,z6])],[(0,[z305,z0,z1,z125,z2,z6]),(0,[z0,z1,z2,z4,z6,z1044])]],
   [[(0,[z105,z311,z2,z4,z150,z6]),(0,[z0,z1,z114,z2,z578,z6]),(0,[z0,z1,z108,z36,z21,z6])],[(0,[z0,z598,z2,z4,z5,z6]),(0,[z305,z0,z299,z2,z5,z6]),(0,[z0,z87,z4,z458,z5,z6])],[(0,[z0,z1,z2,z5,z6,z145]),(0,[z0,z1,z2,z508,z127,z6])],[(0,[z0,z1,z2,z4,z1045,z6]),(0,[z73,z1,z134,z4,z5,z6]),(0,[z0,z224,z4,z5,z6,z43]),(0,[z0,z1,z2,z4,z1046,z6])],[(0,[z0,z1,z2,z4,z1047,z6]),(0,[z0,z1,z2,z1048,z5,z6]),(0,[z0,z1,z2,z4,z1049,z6])],[(0,[z0,z1,z1050,z4,z5,z6]),(0,[z16,z1,z2,z697,z5,z6]),(0,[z0,z1,z611,z4,z5,z6]),(0,[z1,z1051,z2,z4,z5,z6]),(0,[z74,z2,z4,z71,z5,z6]),(0,[z0,z1,z460,z139,z5,z6]),(0,[z0,z1,z4,z5,z709,z6]),(0,[z212,z1,z101,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1052,z6]),(0,[z74,z27,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1053]),(0,[z0,z1,z36,z37,z524,z6]),(0,[z0,z1,z1054,z4,z5,z6])],[(0,[z147,z165,z38,z2,z4,z5]),(0,[z1055,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z1056])]],
   [[(0,[z277,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1057,z6]),(0,[z119,z1,z2,z4,z149,z6]),(0,[z1058,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z761,z6]),(0,[z0,z1,z2,z5,z127,z334]),(0,[z0,z1,z2,z4,z14,z19]),(0,[z0,z1,z2,z112,z6,z24])],[(0,[z0,z1,z2,z4,z5,z1059])],[(0,[z0,z1060,z2,z4,z5,z6]),(0,[z0,z1,z1061,z4,z5,z6]),(0,[z105,z337,z2,z4,z150,z6]),(0,[z107,z0,z1,z188,z5,z6]),(0,[z0,z1,z2,z1062,z5,z6])],[],[(0,[z0,z1,z2,z4,z1063,z5]),(0,[z0,z1,z1064,z4,z5,z6]),(0,[z847,z0,z541,z4,z5,z6]),(0,[z212,z87,z1,z4,z5,z6]),(0,[z0,z1,z114,z733,z5,z6]),(0,[z0,z1,z108,z2,z76,z6]),(0,[z0,z1,z214,z4,z5,z6]),(0,[z0,z1,z360,z5,z21,z6])],[(0,[z0,z1,z206,z4,z5,z6]),(0,[z0,z224,z801,z4,z5,z6]),(0,[z1065,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1066,z5,z6]),(0,[z107,z0,z1,z4,z524,z6]),(0,[z1067,z0,z2,z4,z5,z6]),(0,[z0,z1,z101,z276,z4,z6]),(0,[z0,z1,z2,z290,z793,z6]),(0,[z0,z1,z1068,z4,z5,z6])],[(0,[z1,z2,z4,z5,z64,z275]),(0,[z0,z1,z4,z5,z6,z1069]),(0,[z0,z1,z448,z4,z75,z6]),(0,[z2,z4,z5,z6,z394,z586]),(0,[z0,z2,z4,z5,z6,z1070])]],
   [[(0,[z0,z1,z2,z4,z5,z714]),(0,[z0,z1,z2,z20,z58,z6])],[(0,[z0,z1,z1071,z2,z4,z6]),(0,[z1,z2,z4,z751,z150,z6]),(0,[z0,z1,z101,z4,z139,z6]),(0,[z0,z1,z2,z1072,z5,z6]),(0,[z0,z1,z2,z163,z21,z6])],[(0,[z634,z38,z2,z4,z5,z6]),(0,[z0,z1,z2,z1073,z4,z5]),(0,[z107,z447,z17,z4,z5,z6]),(0,[z99,z0,z2,z4,z279,z6]),(0,[z0,z1,z188,z36,z5,z6]),(0,[z180,z0,z2,z508,z4,z6])],[(0,[z0,z1074,z2,z4,z5,z6]),(0,[z16,z1,z2,z874,z5,z6]),(0,[z0,z1,z1075,z4,z5,z6]),(0,[z0,z1076,z2,z4,z5,z6]),(0,[z339,z0,z1,z294,z5,z143])],[(0,[z0,z1,z1077,z4,z5,z6]),(0,[z494,z0,z1,z2,z4,z24])],[(0,[z1078,z0,z1,z2,z4,z5]),(0,[z0,z1,z1079,z4,z5,z6]),(0,[z0,z1,z1080,z4,z5,z6]),(0,[z0,z1,z2,z1081,z5,z6]),(0,[z0,z1,z2,z4,z578,z6]),(0,[z0,z1,z2,z1082,z4,z6])],[(0,[z1,z2,z4,z874,z5,z6]),(0,[z89,z110,z2,z4,z5,z6]),(0,[z0,z1,z36,z111,z5,z6]),(0,[z23,z1,z2,z4,z199,z24])],[(0,[z0,z311,z2,z4,z5,z6]),(0,[z0,z1083,z1,z4,z5,z6]),(0,[z1084,z0,z2,z4,z5,z6]),(0,[z0,z1,z108,z4,z516,z6]),(0,[z0,z1,z101,z4,z171,z6]),(0,[z120,z0,z1,z4,z225,z102])]],
   [[(0,[z105,z1,z2,z4,z93,z6]),(0,[z0,z1085,z2,z4,z5,z6]),(0,[z0,z1,z2,z1086,z5,z6]),(0,[z0,z1,z2,z4,z1087,z6]),(0,[z170,z0,z1,z2,z21,z6]),(0,[z0,z1,z2,z5,z6,z217])],[(0,[z7,z1,z155,z4,z5,z6]),(0,[z92,z1,z155,z4,z5,z6]),(0,[z0,z1,z49,z4,z5,z691])],[(0,[z0,z2,z4,z5,z6,z1088]),(0,[z89,z160,z2,z4,z5,z6]),(0,[z0,z1,z101,z36,z4,z6]),(0,[z1,z2,z4,z5,z6,z1089]),(0,[z0,z1,z2,z5,z1090,z6]),(0,[z0,z1,z116,z2,z21,z6]),(0,[z1,z2,z5,z6,z217,z199])],[(0,[z0,z1,z380,z165,z2,z5]),(0,[z0,z1,z4,z1091,z5,z6]),(0,[z0,z1,z2,z1092,z5,z6]),(0,[z133,z0,z2,z5,z6,z217]),(0,[z0,z1,z1093,z4,z5,z6])],[(0,[z0,z1,z155,z4,z524,z6]),(0,[z0,z1083,z299,z4,z5,z6]),(0,[z258,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1094])],[(0,[z132,z83,z2,z4,z5,z6]),(0,[z105,z160,z1,z2,z4,z6]),(0,[z0,z1,z4,z1095,z5,z6]),(0,[z212,z1,z2,z5,z6,z145]),(0,[z339,z0,z1,z2,z5,z143]),(0,[z23,z0,z1,z2,z4,z752])],[(0,[z0,z1,z1096,z4,z5,z6]),(0,[z1097,z1,z2,z4,z5,z6]),(0,[z0,z1,z1098,z4,z5,z6]),(0,[z0,z1,z36,z2,z479,z6]),(0,[z0,z1,z2,z4,z190,z6]),(0,[z0,z1,z1099,z4,z5,z6]),(0,[z0,z1,z2,z5,z127,z404])],[(0,[z0,z1,z1100,z4,z5,z6]),(0,[z119,z1,z162,z2,z4,z6]),(0,[z0,z1,z2,z5,z6,z710])]],
   [[(0,[z212,z1,z155,z4,z5,z6]),(1,[z0,z801,z4,z5,z6]),(0,[z0,z1,z1101,z4,z5,z6]),(0,[z0,z1,z2,z4,z121,z752])],[(0,[z0,z337,z2,z4,z5,z6]),(0,[z0,z1102,z2,z4,z5,z6]),(0,[z89,z0,z541,z2,z4,z5]),(0,[z0,z1103,z2,z4,z5,z6]),(0,[z0,z1,z49,z4,z5,z293]),(0,[z1104,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z146,z290,z6])],[(0,[z379,z1,z2,z4,z5,z6]),(0,[z220,z147,z38,z2,z4,z5]),(0,[z0,z1,z4,z5,z6,z1105]),(0,[z0,z27,z299,z2,z5,z6]),(0,[z0,z1,z2,z1106,z5,z6]),(0,[z1107,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z1108,z5,z6]),(0,[z0,z1,z1109,z4,z5,z6]),(0,[z0,z1,z5,z6,z217,z82])],[(0,[z0,z1,z114,z356,z5,z6]),(0,[z1110,z1,z2,z4,z5,z6])],[(0,[z0,z1,z376,z125,z4,z6]),(0,[z1111,z0,z1,z2,z4,z5]),(0,[z0,z1,z1112,z4,z5,z6]),(0,[z1,z2,z4,z149,z6,z436]),(0,[z0,z1,z466,z4,z5,z6])],[(0,[z1113,z0,z1,z2,z4,z6]),(0,[z1,z155,z4,z5,z6,z308]),(0,[z0,z2,z4,z5,z6,z1114]),(0,[z0,z1115,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z196,z130])],[(0,[z1116,z1,z2,z4,z5,z6]),(0,[z0,z1,z201,z4,z290,z6])],[(0,[z600,z1,z2,z4,z5,z6]),(0,[z417,z0,z1,z125,z4,z6]),(0,[z140,z1,z141,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1117]),(0,[z1,z1118,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z1119]),(0,[z120,z97,z0,z4,z5,z102])]],
   [[(0,[z305,z0,z27,z2,z5,z6]),(0,[z0,z1,z2,z5,z127,z710])],[(0,[z0,z2,z232,z719,z5,z6])],[(0,[z553,z38,z2,z4,z5,z6]),(0,[z220,z417,z0,z1,z4,z5]),(0,[z39,z541,z2,z4,z5,z6]),(0,[z0,z1,z1120,z4,z5,z6])],[(0,[z305,z0,z1,z165,z2,z5]),(0,[z0,z1,z2,z4,z1121,z6]),(0,[z0,z1,z2,z719,z5,z6]),(1,[z0,z1,z733,z5,z6]),(0,[z0,z1,z466,z4,z578,z6]),(0,[z0,z1,z1122,z2,z5,z6])],[(0,[z0,z1,z2,z4,z1123,z6]),(0,[z0,z1,z2,z1124,z5,z6]),(0,[z0,z1,z2,z874,z5,z6]),(0,[z0,z1,z188,z2,z6,z225]),(0,[z0,z1,z1125,z4,z5,z6]),(0,[z0,z1,z1126,z4,z5,z6])],[(0,[z89,z305,z0,z2,z5,z6]),(0,[z639,z38,z2,z4,z5,z6]),(0,[z0,z1127,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1128,z6]),(0,[z0,z227,z203,z2,z4,z6]),(0,[z0,z1,z1129,z2,z4,z6]),(0,[z0,z1,z2,z1130,z5,z6]),(0,[z0,z1,z188,z13,z5,z6]),(0,[z0,z1,z2,z5,z1131,z6]),(0,[z0,z1,z95,z290,z197,z6])],[(0,[z0,z1,z1132,z2,z5,z6]),(0,[z0,z1,z1133,z4,z5,z6]),(0,[z0,z1,z1134,z4,z5,z6]),(0,[z0,z1,z1135,z4,z5,z6]),(0,[z0,z1,z1136,z4,z5,z6])],[(0,[z0,z1,z1137,z4,z5,z6]),(0,[z0,z1,z1138,z4,z5,z6]),(0,[z258,z1,z2,z146,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z1139,z6]),(0,[z0,z1,z1140,z4,z5,z6]),(0,[z0,z1,z201,z5,z6,z217])],[(0,[z0,z1141,z2,z4,z5,z6]),(0,[z0,z1,z2,z1142,z5,z6]),(0,[z0,z1,z4,z5,z6,z1143]),(1,[z0,z2,z4,z761,z6]),(0,[z0,z1,z1144,z4,z5,z6])],[(0,[z0,z1,z1145,z4,z5,z6]),(0,[z0,z1,z36,z37,z5,z6]),(0,[z0,z1,z153,z95,z290,z6])],[(0,[z0,z1,z1146,z4,z5,z6]),(0,[z447,z1,z37,z4,z5,z6]),(0,[z0,z1,z2,z4,z1147,z6]),(0,[z0,z1,z2,z733,z5,z6]),(0,[z0,z1,z108,z4,z80,z6]),(0,[z0,z1,z2,z4,z1148,z6]),(0,[z0,z1,z1149,z2,z4,z6])],[(0,[z54,z1,z110,z2,z4,z5]),(0,[z0,z1,z360,z95,z290,z6]),(0,[z0,z1,z466,z4,z190,z6]),(0,[z258,z1,z201,z4,z5,z6])],[(0,[z147,z787,z2,z4,z5,z6]),(0,[z0,z1,z2,z1150,z5,z6]),(0,[z0,z1,z1151,z4,z5,z6]),(0,[z0,z1,z1152,z4,z5,z6]),(0,[z99,z0,z206,z4,z207,z6]),(0,[z0,z1,z101,z13,z4,z6])],[(0,[z0,z1,z544,z37,z5,z6]),(0,[z0,z2,z4,z5,z6,z1153]),(0,[z0,z1,z1154,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1155]),(0,[z1156,z0,z1,z2,z4,z6]),(0,[z0,z1,z1157,z4,z5,z6])],[(0,[z0,z1,z1158,z4,z5,z6]),(0,[z0,z1,z2,z4,z1159,z6]),(0,[z0,z1,z28,z4,z5,z6]),(0,[z1,z1160,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z793,z6]),(0,[z0,z1,z2,z4,z6,z1161])]],
   [[(0,[z0,z1,z2,z1162,z4,z6]),(0,[z0,z1,z1163,z4,z5,z6]),(0,[z84,z1,z159,z85,z5,z6]),(0,[z447,z1,z49,z4,z5,z6]),(0,[z107,z0,z484,z4,z5,z6]),(0,[z1164,z1,z2,z4,z5,z6]),(0,[z0,z109,z2,z4,z5,z721]),(0,[z0,z1,z114,z416,z5,z6]),(0,[z120,z0,z1,z101,z4,z102])],[(0,[z119,z227,z38,z2,z4,z6]),(0,[z0,z1,z740,z4,z5,z6]),(0,[z0,z1165,z2,z4,z5,z6]),(0,[z0,z1166,z2,z4,z5,z6]),(0,[z119,z1,z2,z4,z751,z6]),(0,[z1167,z1,z2,z4,z5,z6]),(0,[z0,z1,z1168,z4,z5,z6])],[(0,[z299,z2,z4,z98,z5,z6]),(0,[z105,z1,z2,z4,z150,z6]),(0,[z1,z2,z4,z149,z751,z6]),(0,[z0,z1,z4,z733,z5,z6]),(0,[z0,z1,z4,z5,z6,z1169]),(0,[z1170,z1,z2,z4,z5,z6]),(0,[z0,z1,z214,z33,z5,z6]),(0,[z0,z1,z2,z4,z752,z24])],[(0,[z305,z74,z1,z2,z5,z6]),(0,[z0,z1171,z2,z4,z5,z6]),(1,[z0,z1,z4,z5,z832]),(0,[z0,z1,z2,z4,z6,z366])],[(0,[z39,z1,z2,z4,z5,z609]),(0,[z99,z0,z2,z4,z761,z6]),(0,[z0,z1,z2,z4,z1172,z6]),(0,[z1173,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z290,z578,z6])],[(0,[z0,z1,z580,z4,z5,z6]),(0,[z1174,z0,z1,z4,z5,z6]),(0,[z0,z1,z1175,z4,z5,z6]),(0,[z0,z1,z2,z57,z5,z283])],[(0,[z38,z2,z4,z5,z602,z6]),(0,[z0,z1,z1176,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1177])],[(0,[z39,z1,z2,z4,z5,z714]),(0,[z0,z1,z114,z437,z5,z6]),(0,[z107,z0,z45,z4,z5,z6]),(0,[z0,z1,z2,z4,z1178,z6]),(0,[z0,z1,z2,z4,z1179,z6])]],
   [[(0,[z0,z1,z1180,z4,z5,z6]),(0,[z0,z1,z2,z5,z1181,z6]),(0,[z1,z2,z4,z5,z6,z394])],[(0,[z0,z1,z2,z1182,z5,z6]),(0,[z0,z2,z4,z5,z6,z1183]),(0,[z698,z1,z155,z4,z5,z6]),(0,[z0,z1,z2,z4,z1184,z6]),(0,[z0,z1,z4,z5,z585,z102]),(0,[z0,z2,z4,z5,z196,z221])],[(0,[z73,z482,z2,z4,z5,z6]),(0,[z73,z1,z193,z4,z5,z6]),(0,[z1185,z0,z2,z4,z5,z6]),(0,[z1174,z0,z299,z4,z5,z6]),(0,[z0,z1,z1186,z4,z5,z6]),(0,[z1187,z1,z2,z4,z5,z6]),(0,[z0,z1,z201,z4,z21,z6])],[(0,[z0,z1,z2,z4,z1188,z6]),(0,[z220,z0,z1,z380,z2,z5]),(0,[z0,z1,z159,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1189]),(0,[z0,z1,z1190,z4,z5,z6]),(0,[z0,z818,z337,z4,z5,z6]),(0,[z15,z74,z2,z71,z5,z6]),(0,[z0,z2,z4,z1191,z5,z6]),(0,[z0,z1,z2,z4,z5,z832]),(0,[z240,z1,z280,z4,z5,z6]),(0,[z0,z4,z5,z6,z303,z173])],[(0,[z345,z0,z1,z165,z2,z4]),(0,[z0,z1,z2,z4,z5,z1192]),(0,[z0,z1,z1193,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1194])],[(0,[z120,z0,z1,z4,z5,z501]),(0,[z1195,z1,z2,z4,z5,z6])],[(0,[z89,z345,z0,z2,z4,z6]),(0,[z73,z787,z2,z4,z5,z6]),(0,[z84,z1,z2,z85,z5,z6]),(0,[z0,z1,z2,z4,z1196,z6]),(0,[z2,z4,z5,z6,z331,z173])],[]],
   [[(0,[z0,z1,z4,z5,z6,z1197]),(0,[z0,z1,z188,z141,z5,z6]),(0,[z1,z2,z5,z6,z145,z394])],[(0,[z0,z1,z376,z4,z5,z6]),(1,[z1,z740,z4,z5,z6]),(0,[z1198,z0,z1,z2,z4,z5]),(0,[z23,z0,z1,z153,z4,z6])],[(0,[z89,z0,z165,z2,z4,z5]),(0,[z84,z1,z2,z361,z5,z6]),(0,[z84,z1,z134,z85,z5,z6]),(0,[z0,z1,z2,z5,z1199,z6]),(0,[z0,z2,z4,z5,z196,z438]),(0,[z0,z1,z2,z4,z1200,z6]),(0,[z0,z1,z2,z4,z6,z1201]),(0,[z0,z1,z4,z5,z50,z683]),(0,[z339,z1,z2,z5,z331,z143]),(0,[z0,z1,z1202,z4,z5,z6]),(0,[z0,z201,z4,z5,z6,z485])],[(0,[z84,z27,z38,z2,z5,z6]),(0,[z0,z1,z1203,z4,z5,z6]),(0,[z567,z0,z1,z4,z5,z102]),(0,[z0,z1,z1204,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1205]),(0,[z1,z1206,z2,z4,z5,z6])],[(0,[z417,z0,z1,z4,z5,z6]),(0,[z0,z1,z1207,z4,z5,z6]),(0,[z0,z1208,z2,z4,z5,z6]),(0,[z1209,z1,z2,z4,z5,z6]),(0,[z0,z1,z360,z5,z127,z6])],[(0,[z23,z0,z1,z4,z82,z24])],[(0,[z345,z147,z38,z2,z4,z6]),(0,[z0,z1,z1210,z4,z5,z6])],[(0,[z0,z1,z125,z165,z2,z4]),(0,[z0,z1,z4,z5,z6,z1211])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 534) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 534).take 535) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1069).take 85) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1154)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [534, 535, 85] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 111).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 111).take 118).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 229).take 27).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [111, 118, 27] = true :=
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

end PEqualNP.Outside.L_meta_88585

theorem PEqualNP.Outside.L_meta_88585 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3937069224 * 2 ^ 32 + 3936878592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3937069224 * 2 ^ 32 + 3936878592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88585.solve