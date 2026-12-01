import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123197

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
  Nat.testBit (3941264040 * 2 ^ 32 + 3937058816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00000215ad855578#64 ++ 0x7bce1e3fff8ffff8#64 : BitVec 128),
   (0xa054e8cc62b3331b#64 ++ 0xd7f5e9cc63f3333f#64 : BitVec 128),
   (0x91a97170745c3c2d#64 ++ 0xe7f9f1f07c7c3c3f#64 : BitVec 128),
   (0x08fe01be806fc036#64 ++ 0x86fe01ff807fc03f#64 : BitVec 128),
   (0x023fbc00007aaa80#64 ++ 0x7b7ffe00007fffc0#64 : BitVec 128),
   (0x073fdfeb5b000000#64 ++ 0x03bfffffff800000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 12]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x00000215ad855578 0x7bce1e3fff8ffff8

def z1 : W := mkw 0x023fbc00007aaa80 0x7b7ffe00007fffc0

def z2 : W := mkw 0x073fdfeb5b000000 0x03bfffffff800000

def z3 : W := mkw 0x08fe01be806fc036 0x84b001ff8070003f

def z4 : W := mkw 0x08fe01be806fc036 0x86fe01ff807fc03f

def z5 : W := mkw 0x91a97170745c3c2d 0xe7f9f1f07c7c3c3f

def z6 : W := mkw 0xa054e8cc62b3331b 0xd7f5e9cc63f3333f

def z7 : W := mkw 0x0000001480054030 0x02ce003f800fc038

def z8 : W := mkw 0x08fe01aa006a8006 0x843001c000700007

def z9 : W := mkw 0x2054888802220202 0x0000000000000000

def z10 : W := mkw 0x022b140000000000 0x000a160000000000

def z11 : W := mkw 0x003e0000006a8000 0x027e0000007fc000

def z12 : W := mkw 0xa040200420fbbb9b 0xfc400000007fffff

def z13 : W := mkw 0x0701de415b000000 0x038ffe3fff800000

def z14 : W := mkw 0xa755fecd7bb3331b 0xd7f5ffcc7ff3333f

def z15 : W := mkw 0x073f9fab1b000000 0x000e1e3f9f800000

def z16 : W := mkw 0x023fbc10247ebea8 0x7bfffe307c7ffff8

def z17 : W := mkw 0xb1fdf9ec72fb3b1f 0xd7f5e9cc63f3333f

def z18 : W := mkw 0x073ffdea527aaa80 0x0031e1c000700000

def z19 : W := mkw 0x97a9ff717f5c3c2d 0xe7f9fff07ffc3c3f

def z20 : W := mkw 0x0856008e8023c012 0x0006000f8003c000

def z21 : W := mkw 0xa856e8cee2b3f31b 0xd7f7e9cfe3f3f33f

def z22 : W := mkw 0x0014cac94b000000 0x03bfffffff800000

def z23 : W := mkw 0x90a93010245c3c2d 0xe779f000007c3c3f

def z24 : W := mkw 0x0efe8fbf8b6fc036 0x86fe0fff83ffc03f

def z25 : W := mkw 0xb9fff9fef6ffff3f 0xf7fff9ffffffff3f

def z26 : W := mkw 0x08fe01be806fc036 0xfffe1fff807fffff

def z27 : W := mkw 0x0029300000582800 0x0031e00000700000

def z28 : W := mkw 0x08fe01aa006a8006 0x86be01ff80700007

def z29 : W := mkw 0x91a97170505c2825 0x86f9e1f0007c003f

def z30 : W := mkw 0x99ff71fed07fe837 0x86ffe1ff807fc03f

def z31 : W := mkw 0xa054eaddefb7777b 0xffffffffffffffff

def z32 : W := mkw 0x073fffeb5b7aaa80 0x7bffffffffffffc0

def z33 : W := mkw 0xa040200420b3331b 0xd44000000073333f

def z34 : W := mkw 0x0aab1532804cc8a4 0x280a1633800cccc0

def z35 : W := mkw 0x2040008c02810112 0x0000000c03800000

def z36 : W := mkw 0x0000021589054030 0x03ce1e3fff8fc038

def z37 : W := mkw 0x087e01ae8023c012 0x02be01ff8003c000

def z38 : W := mkw 0x0000000000000000 0x7b4e1e00000fffc0

def z39 : W := mkw 0x00000215ad855578 0x0080003fff800038

def z40 : W := mkw 0xa054e8c842322203 0xd775e9c000733307

def z41 : W := mkw 0xa000e84062903309 0x5101e80063803300

def z42 : W := mkw 0x000002012d801548 0x79001e007f803fc0

def z43 : W := mkw 0x0014c8c842000000 0x03b5e9cc63800000

def z44 : W := mkw 0x050043eb5b000000 0x008001ffff800000

def z45 : W := mkw 0x073fdfeb5b228280 0x1bbfffffff83c3c0

def z46 : W := mkw 0xa8d4e8dce2fff33f 0xd7f5e9cc63fff33f

def z47 : W := mkw 0x00000014a4855578 0x78400000000ffff8

def z48 : W := mkw 0x06168e8b0b000000 0x038e1e3fff800000

def z49 : W := mkw 0x08fe01be806fc036 0x000e003f800fc000

def z50 : W := mkw 0x050043ffff855578 0x008001ffff800038

def z51 : W := mkw 0x073fdfef7b811118 0x53ffffffff833338

def z52 : W := mkw 0x99ff71fef47ffc3f 0xe7fff1fffc7ffc3f

def z53 : W := mkw 0x063e8fab0b000000 0x02be0fff83800000

def z54 : W := mkw 0x91a97375fddd7d7d 0xffffffffffffffff

def z55 : W := mkw 0x93bffd70747ebead 0xfffffff07c7fffff

def z56 : W := mkw 0x00a80134804d4034 0x86fe01ff807fc03f

def z57 : W := mkw 0x99e971fef45d7c3f 0xe7f9f1fffc7c3c3f

def z58 : W := mkw 0x0014a80000322200 0x5375e80000733300

def z59 : W := mkw 0xa27ffccc62fbbb9b 0xffffffcc63ffffff

def z60 : W := mkw 0x0000020109000000 0x038e1e3fff800000

def z61 : W := mkw 0x073fdfffff855578 0x7bffffffff8ffff8

def z62 : W := mkw 0x003e0215adefd578 0x7bfe1e3ffffffff8

def z63 : W := mkw 0x0514cbeb5b000000 0x03b5e9ffff800000

def z64 : W := mkw 0x0014a80420b33318 0x53f5e80c63f33338

def z65 : W := mkw 0x0000001024041428 0x008000307c000038

def z66 : W := mkw 0x007e01ae00230012 0x86fe01ff8073003f

def z67 : W := mkw 0xa77fffef7bb3331b 0xd7fffffffff3333f

def z68 : W := mkw 0x0201bc0000102a80 0x7b4ffe00000fffc0

def z69 : W := mkw 0x90802010245c3c2d 0xe4400000007c3c3f

def z70 : W := mkw 0x073fdfffdb054030 0x03ffffffff8fc038

def z71 : W := mkw 0x0aff9dbe806fc036 0x87ffffff807fc03f

def z72 : W := mkw 0x00a80130004c0024 0x86f801f0007c003f

def z73 : W := mkw 0x08c001be80054036 0x848001ff8000003f

def z74 : W := mkw 0x0029300000582800 0x6379f000007c3c00

def z75 : W := mkw 0x07bfdffb5b4c0024 0x87fffffffffc003f

def z76 : W := mkw 0x0054008c00230012 0x86f401cc0073003f

def z77 : W := mkw 0xa8fee9fee2fff33f 0xd7ffe9ffe3fff33f

def z78 : W := mkw 0x000002118d044460 0x000000339c000000

def z79 : W := mkw 0x0000000000000000 0x038810307c000000

def z80 : W := mkw 0x0201bc0000102a80 0x7901fe0000003fc0

def z81 : W := mkw 0x0129516050000000 0x03b9f1f07c000000

def z82 : W := mkw 0xa17df9ec72b3331b 0xd7fdf9fc7ff3333f

def z83 : W := mkw 0x0014a800007aaa80 0x7b75e800007fffc0

def z84 : W := mkw 0xa04042ddef85557b 0x848001ffff80003f

def z85 : W := mkw 0x08fe21be807feab6 0xfefe01ff807fffff

def z86 : W := mkw 0x11a91130144c0c24 0x200810301c0c0c00

def z87 : W := mkw 0xb1fdf9fc76ff3f3f 0xf7fdf9fc7fff3f3f

def z88 : W := mkw 0x9180416050000005 0x840001c000000007

def z89 : W := mkw 0x023fbc00007aaa80 0x033ffe0000700000

def z90 : W := mkw 0x0affbdbe807feab6 0xffffffff807fffff

def z91 : W := mkw 0xa77fffffffb7777b 0xffffffffffffffff

def z92 : W := mkw 0x0029300000582800 0x7b7ffe00007fffc0

def z93 : W := mkw 0x11a91130344c1c2c 0x63c810307c0c3c38

def z94 : W := mkw 0x02168c0000228280 0x18060e000003c3c0

def z95 : W := mkw 0x918041707404142d 0x848001f07c00003f

def z96 : W := mkw 0x02008c0000000280 0x18000e00000003c0

def z97 : W := mkw 0xb1e971fc76dd3d3f 0xe7f9f1fc7ffc3c3f

def z98 : W := mkw 0x8000604060103009 0xc7f1e1c06070303f

def z99 : W := mkw 0xa04040cc6281111b 0x848001cc6380003f

def z100 : W := mkw 0x003e03bfad855578 0x7bfe1fffff8ffff8

def z101 : W := mkw 0x08c00014806fc036 0x84400000007fc03f

def z102 : W := mkw 0x805460cc6033301b 0xc7f5e1cc6073303f

def z103 : W := mkw 0x08fe03bfadefd57e 0x86fe01ffffffc03f

def z104 : W := mkw 0x91a9716050582805 0x8431e1c000700007

def z105 : W := mkw 0x0129112010000000 0x000810301c000000

def z106 : W := mkw 0x0216ac000032a280 0x5b77ee000073f3c0

def z107 : W := mkw 0x0000000420811118 0x0080000c63800038

def z108 : W := mkw 0x073fddea52000000 0x0031e1c000000000

def z109 : W := mkw 0x000002118d044460 0x280a16339c0cccc0

def z110 : W := mkw 0x0014880000000000 0x0335e80000000000

def z111 : W := mkw 0x0dfe43ffdb6fc036 0x86fe01ffffffc03f

def z112 : W := mkw 0xaafffdfee2fffbbf 0xffffffffe3ffffff

def z113 : W := mkw 0xb3fffdfc76ffbfbf 0xfffffffc7fffffff

def z114 : W := mkw 0xa000e84062903309 0xd7f1e9c063f0333f

def z115 : W := mkw 0xa8fee9ee62fbb31f 0xd7f5e9cc63f3333f

def z116 : W := mkw 0x0000020589814150 0x18060e0f8383c3c0

def z117 : W := mkw 0x023fbc14807feab0 0x7bfffe3f807ffff8

def z118 : W := mkw 0xa000e84042102201 0x0001e00000000000

def z119 : W := mkw 0x0054008c00230012 0x0004000c00030000

def z120 : W := mkw 0x0000020589814150 0x0000000f83800000

def z121 : W := mkw 0x023f9e15ad855578 0x7bfffe3fff8ffff8

def z122 : W := mkw 0xa77fffef7bfbbb9b 0xffffffffffffffff

def z123 : W := mkw 0x08ff31be807fe836 0xe7fff1ff807ffc3f

def z124 : W := mkw 0x08be01ba804cc024 0x02be01ff800cc000

def z125 : W := mkw 0xa0402014a4b7777b 0xfc400000007fffff

def z126 : W := mkw 0xa8fee9fec27fe237 0x86ffe1ff807fc03f

def z127 : W := mkw 0x072b57eb5b000000 0x008a17ffff800000

def z128 : W := mkw 0xb101f84076903f09 0x7101f8007f803f00

def z129 : W := mkw 0xa054eacd6fb3375b 0xfff5ffcc7ff33fff

def z130 : W := mkw 0x073fdfefdb814150 0x1bbfffffff83c3c0

def z131 : W := mkw 0xa054e8c842322203 0x8431e1c000700007

def z132 : W := mkw 0x023fdcc842000000 0x03bfffcc63800000

def z133 : W := mkw 0x022b140000488880 0x280a1600000cccc0

def z134 : W := mkw 0x0aff15be806fc8b6 0xaefe17ff807fccff

def z135 : W := mkw 0x97bffffb7f5c3c2d 0xe7fffffffffc3c3f

def z136 : W := mkw 0x073fdfeb5b000000 0x00b1e1ffff800000

def z137 : W := mkw 0x072bdf635b000000 0x010bfe33ff800000

def z138 : W := mkw 0x023f9e0109000000 0x03bffe3fff800000

def z139 : W := mkw 0x0000020109000000 0x7bce1e3fff8fffc0

def z140 : W := mkw 0x0080013000040024 0x848001f00000003f

def z141 : W := mkw 0xb155f8cc76b33f1b 0xf7f5f9cc7ff33f3f

def z142 : W := mkw 0x0000000000000000 0x024e0000000fc000

def z143 : W := mkw 0x00293010245c3c28 0x63f9f0307c7c3c38

def z144 : W := mkw 0x08c00000006a8006 0x8400000000700007

def z145 : W := mkw 0x0701dfeb5b000000 0x0181ffffff800000

def z146 : W := mkw 0x084000048023c012 0x000000000003c000

def z147 : W := mkw 0x0129516050000000 0x0031e1c000000000

def z148 : W := mkw 0x023fbc00007aaa80 0x0031e00000700000

def z149 : W := mkw 0x08fe01be806fc036 0x847001c0007fc03f

def z150 : W := mkw 0x0701de415b000000 0x0101fe007f800000

def z151 : W := mkw 0x08fe03bfadefd57e 0xfffe1fffffffffff

def z152 : W := mkw 0x20548a8d8ba34352 0x18060e0f8383c3c0

def z153 : W := mkw 0x0054c8cc42230012 0x87f5e9cc63f3003f

def z154 : W := mkw 0x0fffdfffdb6fc036 0x87ffffffffffc03f

def z155 : W := mkw 0x0701de55ff855578 0x7bcffe3fff8ffff8

def z156 : W := mkw 0x09ff51fed06fc036 0x87fff1fffc7fc03f

def z157 : W := mkw 0x08fe01bea4efd57e 0xfefe01ff807fffff

def z158 : W := mkw 0x99ff73fffdfffd7f 0xffffffffffffffff

def z159 : W := mkw 0x08e80134806fc036 0x86f801f0007fc03f

def z160 : W := mkw 0x973fffeb7f103c09 0x63bfffffff803c00

def z161 : W := mkw 0x022b140000488880 0x0000000000000000

def z162 : W := mkw 0x0000020109000000 0x00060e0f83800000

def z163 : W := mkw 0x93bfff75fdfffffd 0xffffffffffffffff

def z164 : W := mkw 0xa054eacdebb3735b 0xdff7efcfe3f3f3ff

def z165 : W := mkw 0x073fdfeb5b488880 0x2bbfffffff8cccc0

def z166 : W := mkw 0x90a82130245c3c2d 0xe6f801f0007c3c3f

def z167 : W := mkw 0x00000215ad855578 0x18860e3fff83c3f8

def z168 : W := mkw 0x0856029fada7d57a 0x7bce1e3fff8ffff8

def z169 : W := mkw 0x2054888c02a30312 0x1004080c03830300

def z170 : W := mkw 0x050041ea52000000 0x000001c000000000

def z171 : W := mkw 0x08fe01aa006a8006 0x867e01c0007fc007

def z172 : W := mkw 0x073fddea52000000 0x02bfe1ff80000000

def z173 : W := mkw 0x01a95170504c0024 0x87f9f1f07c7c003f

def z174 : W := mkw 0x06168e9faf855578 0x7bce1e3fff8ffff8

def z175 : W := mkw 0xb1e9717474ff3f3f 0xf7f9f1f07c7f3f3f

def z176 : W := mkw 0x023f9c00006a8a80 0x380e1e00000fcfc0

def z177 : W := mkw 0x0000000020801108 0x5100080063803300

def z178 : W := mkw 0x023fbdaa007aaa80 0x7bffffff807fffc0

def z179 : W := mkw 0xa77ffdee72b3331b 0xd7f5e9cc63f3333f

def z180 : W := mkw 0x0000000400010010 0x02c4000c00030038

def z181 : W := mkw 0xa054e8dc66b7373b 0xf7fdf9fc7fff3f3f

def z182 : W := mkw 0x0000200000322200 0x5040000000733300

def z183 : W := mkw 0x00000205a9815158 0x5bc60e0fe383f3f8

def z184 : W := mkw 0x00000211ad045468 0x6bca1633fc0cfcf8

def z185 : W := mkw 0x08aa012200488004 0x0000000000000000

def z186 : W := mkw 0x11a913319d4c4c64 0x280a16339c0cccc0

def z187 : W := mkw 0xaffffffffbfff33f 0xd7fffffffffff33f

def z188 : W := mkw 0x91a97170745c3c2d 0x6109f0307c0c3c00

def z189 : W := mkw 0xa8fee9ea427aa207 0x8431e1c000700007

def z190 : W := mkw 0x00000215ad855578 0x78c0003fff8ffff8

def z191 : W := mkw 0x00002000007aaa80 0x78400000007fffc0

def z192 : W := mkw 0x28fe89be82efc336 0x96fe09ff83ffc33f

def z193 : W := mkw 0xa201fc4062903b89 0x7901fe0063803fc0

def z194 : W := mkw 0x8000604060103009 0x4101e00060003000

def z195 : W := mkw 0x91a84170744c142d 0x86f801f07c7c003f

def z196 : W := mkw 0x08c001be806fc036 0x84c001ff807fc03f

def z197 : W := mkw 0x91a951707404142d 0x87b9f1f07c00003f

def z198 : W := mkw 0x08d601be8027c036 0x848601ff8003c03f

def z199 : W := mkw 0x023f9c0000000000 0x7b7ffe00000fffc0

def z200 : W := mkw 0xb1fdfbfdffff7f7f 0xffffffffffffffff

def z201 : W := mkw 0x00000215ad855578 0x288a163fff8cccf8

def z202 : W := mkw 0xa054e8cc62b3331b 0xffffffcc63ffffff

def z203 : W := mkw 0x0100416050000000 0x008001f07c000000

def z204 : W := mkw 0xa255fccc62b33b9b 0xfff5ffcc63f33fff

def z205 : W := mkw 0x022b140000488880 0x7b4e1e00000fffc0

def z206 : W := mkw 0x08d401be80274036 0x86f401ff8073003f

def z207 : W := mkw 0x0856009e8027c032 0x02ce003f800fc038

def z208 : W := mkw 0xb1fdf9f8767e3e2f 0xe7f9f1f07c7c3c3f

def z209 : W := mkw 0x918061707414342d 0xc7f1e1f07c70303f

def z210 : W := mkw 0x0fab1733994cc024 0x000a16339c0cc000

def z211 : W := mkw 0xa040604460b3331b 0xd7f1e1c06073333f

def z212 : W := mkw 0x0014caddef855578 0x7bffffffff8ffff8

def z213 : W := mkw 0xa040200420b3331b 0xd7c4080c63f3333f

def z214 : W := mkw 0xa054e8dce2b7733b 0xd7ffe9ffe3fff33f

def z215 : W := mkw 0xa77fdfef7b81111b 0x87bfffffff80003f

def z216 : W := mkw 0x08800010804cc024 0x00000000000cc000

def z217 : W := mkw 0x0129536159000000 0x03bfffffff800000

def z218 : W := mkw 0xa000ea416f903749 0x7901fe007f803fc0

def z219 : W := mkw 0x99ab7172f45cfc2d 0xe7fbf1f3fc7cfc3f

def z220 : W := mkw 0x073fddea52000000 0x033fffc000000000

def z221 : W := mkw 0x91804375fd85557d 0x848001ffff80003f

def z222 : W := mkw 0x91bf7170747ebc2d 0xe7fff1f07c7ffc3f

def z223 : W := mkw 0xa054c8cc62a3131b 0x948409cc6383033f

def z224 : W := mkw 0x023f9c00006a8000 0x037ffe00007fc000

def z225 : W := mkw 0x8129716070103009 0xc7f9f1f07c70303f

def z226 : W := mkw 0x023f9c0000000000 0x033ffe0000000000

def z227 : W := mkw 0xa040e8cc6291331b 0xd581e9cc6380333f

def z228 : W := mkw 0x91bdf970747e3e2d 0xf7fdf9f07c7f3f3f

def z229 : W := mkw 0x00be01ba004c0024 0x86fe01ff807c003f

def z230 : W := mkw 0x11a91335bdcd5d7c 0x7bce1e3fff8ffff8

def z231 : W := mkw 0x910172417d903d49 0x7901fe007f803fc0

def z232 : W := mkw 0x0029100000000000 0x0339f00000000000

def z233 : W := mkw 0x9101704074103c09 0x6101f0007c003c00

def z234 : W := mkw 0xa07df8cc62fb3b1b 0xf7fdf9cc63ff3f3f

def z235 : W := mkw 0x003e01aa00000000 0x02be01ff80000000

def z236 : W := mkw 0x0500032319000000 0x000000339c000000

def z237 : W := mkw 0x2000880002800300 0x1000080003800300

def z238 : W := mkw 0x0856008e8023c012 0x86f601cf8073c03f

def z239 : W := mkw 0x08aa0132804cc024 0x000a0033800cc000

def z240 : W := mkw 0x00000014a0855138 0x53ce083fe38ff338

def z241 : W := mkw 0x97bffdfa765c3c2d 0xe7f9f1f07c7c3c3f

def z242 : W := mkw 0x072b172319488880 0x280a16339c0cccc0

def z243 : W := mkw 0x0054a88c00332212 0xd7f5e9cc0073333f

def z244 : W := mkw 0x8014e8c862103009 0xc7f5e9cc63f0303f

def z245 : W := mkw 0x022b3400007aaa80 0x784a1600007fffc0

def z246 : W := mkw 0x0701fe415b102a80 0x7901fe007f803fc0

def z247 : W := mkw 0x0029100000480800 0x20081000000c0c00

def z248 : W := mkw 0x93bffd70747ebead 0xe7f9f1f07c7c3c3f

def z249 : W := mkw 0x0a568c8e8023c292 0x18060e0f8003c3c0

def z250 : W := mkw 0x003f3000007aa800 0x637ff000007ffc00

def z251 : W := mkw 0x0a7fbc8e807bea92 0x7b7ffe0f807fffc0

def z252 : W := mkw 0x08fe01bea0efd13e 0xd7fe09ffe3fff33f

def z253 : W := mkw 0x9080200000582805 0x8400000000700007

def z254 : W := mkw 0xa701fe417b903309 0x5101fe007f803300

def z255 : W := mkw 0x0affbfbfadfffffe 0xffffffffffffffff

def z256 : W := mkw 0x0000000000000000 0x028e003f80000000

def z257 : W := mkw 0x0000001024041428 0x60400000000c3c38

def z258 : W := mkw 0x08fe01bea46fd43e 0xe7fe11fffc7ffc3f

def z259 : W := mkw 0x9301fc4074103e89 0x7901fe007c003fc0

def z260 : W := mkw 0x98fe21bea47ffc3f 0xe6fe01ff807ffc3f

def z261 : W := mkw 0x0729df615b000000 0x03b9fff07f800000

def z262 : W := mkw 0xa054e8cc62b3331b 0x84b1e1cc63f0003f

def z263 : W := mkw 0x0fffffffdb7feab6 0xffffffffffffffff

def z264 : W := mkw 0x033ffd60507aaa80 0x7bfffff07c7fffc0

def z265 : W := mkw 0x19ff11be946fcc36 0xa6fe11ff9c7fcc3f

def z266 : W := mkw 0x003e0000006a8000 0x0030000000700000

def z267 : W := mkw 0x00a80130244c142c 0xe7f811f07c7c3c3f

def z268 : W := mkw 0xa8feebffeffff77f 0xffffffffffffffff

def z269 : W := mkw 0x90802014a4dd7d7d 0xfc400000007fffff

def z270 : W := mkw 0xa07ee9ee62b3331b 0xd7ffe9ffe3f3333f

def z271 : W := mkw 0x0202040000008080 0x080206000000c0c0

def z272 : W := mkw 0x073fffeb5b322200 0x53fffffffff33300

def z273 : W := mkw 0x003e0014806fc030 0x02fe003f807fc038

def z274 : W := mkw 0x0856028f89a3c152 0x18060e0f8383c3c0

def z275 : W := mkw 0xa05440cc62a3111b 0x86f401cc63f3003f

def z276 : W := mkw 0x073f17ab19000000 0x02be17ff9c000000

def z277 : W := mkw 0x91a97170745c3c2d 0x84b1e1f07c70003f

def z278 : W := mkw 0x0000001080044020 0x000a0033800cc000

def z279 : W := mkw 0x908000102404142d 0x840000000000003f

def z280 : W := mkw 0xa04060cc6291311b 0xc7f1e1cc63f0303f

def z281 : W := mkw 0x00000215ad855578 0x53c4083fff833338

def z282 : W := mkw 0x9701fe417f103c09 0x6101fe007f803c00

def z283 : W := mkw 0x918041707404142d 0xe7c811f07c0c3c3f

def z284 : W := mkw 0x08fe03bf896fc036 0x87fe1fffffffc03f

def z285 : W := mkw 0x0000001024041428 0x63c810307c0c3c38

def z286 : W := mkw 0x8014e84060323209 0xd7f5e9c06073333f

def z287 : W := mkw 0x073f9f2319000000 0x033ffe339c000000

def z288 : W := mkw 0x91817050745c3c2d 0xe541f0007c7c3c3f

def z289 : W := mkw 0x072b172319000000 0x000a16339c000000

def z290 : W := mkw 0x06168e8b0b000000 0x00060e0f83800000

def z291 : W := mkw 0x97bfffeb5b582805 0x87bffffffff00007

def z292 : W := mkw 0x00000215ad855578 0x038e1e3fff800038

def z293 : W := mkw 0x00002014a4fffff8 0x78400000007ffff8

def z294 : W := mkw 0x023fbe15adfffff8 0x7bfffe3ffffffff8

def z295 : W := mkw 0x003e01aa00000000 0x003001c000000000

def z296 : W := mkw 0x02168c0000228280 0x7b4e1e00000fffc0

def z297 : W := mkw 0x02019c0000000000 0x0101fe0000000000

def z298 : W := mkw 0x073fdfeb5b6a8000 0x03ffffffffffc000

def z299 : W := mkw 0x003e01be80054030 0x02fe01ff800fc038

def z300 : W := mkw 0x8000604460913119 0xd7f5e9cc63f3333f

def z301 : W := mkw 0xa256eccc62b3b39b 0xdff7efcc63f3f3ff

def z302 : W := mkw 0x0040000400230012 0x844000000073003f

def z303 : W := mkw 0x023fbc0000582800 0x637ffe00007c3c00

def z304 : W := mkw 0x91a97170745c3c2d 0xfffffff07c7fffff

def z305 : W := mkw 0x00000215ad855578 0x63c8103fff8c3c38

def z306 : W := mkw 0x0afe8dbe806fc2b6 0x9efe0fff807fc3ff

def z307 : W := mkw 0x99fe41fef46fd43f 0x86fe01fffc7fc03f

def z308 : W := mkw 0x08ea0136806fc036 0x844a0033807fc03f

def z309 : W := mkw 0x26568e8f0ba30312 0x10060e0f83830300

def z310 : W := mkw 0xa0fce9fc62ff333f 0xd7fde9fc63ff333f

def z311 : W := mkw 0x13bfbd30147eaea4 0x7b7ffe301c7fffc0

def z312 : W := mkw 0x0000001480054030 0x0080003f80000038

def z313 : W := mkw 0x023f9c0000000000 0x0031e00000000000

def z314 : W := mkw 0x003e0000006a8000 0x7b7e1e00007fffc0

def z315 : W := mkw 0x0014a80000322200 0x7b7ffe00007fffc0

def z316 : W := mkw 0x0fffdfffffefd57e 0xffffffffffffffff

def z317 : W := mkw 0x0000000480814150 0x180000000003c3c0

def z318 : W := mkw 0x0000404040000000 0x03b1e1c060000000

def z319 : W := mkw 0x0abfbd32807eeaa4 0x7b7ffe33807fffc0

def z320 : W := mkw 0xa23ffc4062fabb89 0x7b7ffe0063ffffc0

def z321 : W := mkw 0x00fc01bc006f0036 0x86fc01fc007f003f

def z322 : W := mkw 0x0001300000102800 0x6101f00000003c00

def z323 : W := mkw 0x007e008c006b8012 0x86fe01cc007fc03f

def z324 : W := mkw 0x003ea800007aa200 0x537fe800007ff300

def z325 : W := mkw 0xa054e8cc62b3331b 0xd471e1c00073333f

def z326 : W := mkw 0x08fe01be80054036 0x86be01ff8000003f

def z327 : W := mkw 0x0000000420811118 0x53c4080c63833338

def z328 : W := mkw 0x0014880000220200 0x1004080000030300

def z329 : W := mkw 0x93ab7570745cbcad 0xeffbf7f07c7cfcff

def z330 : W := mkw 0x17ab17331d4c0c24 0x200a16339c0c0c00

def z331 : W := mkw 0x0616cecb4b000000 0x03b7efcfe3800000

def z332 : W := mkw 0xa07ee8cc62fbb31b 0xd7ffe9cc63fff33f

def z333 : W := mkw 0x97ab77737d5c3c2d 0xe7fbf7f3fc7c3c3f

def z334 : W := mkw 0x0000000000228280 0x180000000003c3c0

def z335 : W := mkw 0x052953eb5b000000 0x03b9f1ffff800000

def z336 : W := mkw 0x000002112d041428 0x63ce1e3fff8c3c38

def z337 : W := mkw 0x20548a9dafa7577a 0x7bce1e3fff8ffff8

def z338 : W := mkw 0xa014e84062b23309 0x5375e80063f33300

def z339 : W := mkw 0x91a9716074583c0d 0xe531f1c07c703c07

def z340 : W := mkw 0x000002012d801548 0x7b4e1e007f8fffc0

def z341 : W := mkw 0x0000000000000000 0x18060e000003c3c0

def z342 : W := mkw 0xb0d4e8dc66ff3f3f 0xf7f5e9cc63ff3f3f

def z343 : W := mkw 0xa054eacd6bb3331b 0xd7fffffffff3333f

def z344 : W := mkw 0x080200028000c000 0x000200038000c000

def z345 : W := mkw 0x073fddea52000000 0x03b5e9cc63800000

def z346 : W := mkw 0x9bfffdfef47ffebf 0xfffffffffc7fffff

def z347 : W := mkw 0x050043eb5b000000 0x038e1fffff800000

def z348 : W := mkw 0xa054e8cc42b32313 0x9435e9cc03f30307

def z349 : W := mkw 0x0000000000000000 0x78400000000fffc0

def z350 : W := mkw 0xa04040c842000003 0x840001c000000007

def z351 : W := mkw 0x2040000400a30312 0x1000000000030300

def z352 : W := mkw 0x0fff17bf996fc036 0x86fe17ff9c7fc03f

def z353 : W := mkw 0x072b576359000000 0x03bbf7f3fc000000

def z354 : W := mkw 0x08aa0132804cc024 0x86fa01f3807cc03f

def z355 : W := mkw 0x06008e010b000000 0x00000e0003800000

def z356 : W := mkw 0x0f7fdfefdb23c012 0x03bfffffff83c000

def z357 : W := mkw 0x2054888c02a30312 0x96f409cc03f3033f

def z358 : W := mkw 0x0000000000000000 0x280a1600000cccc0

def z359 : W := mkw 0x023f9c0000228280 0x1b3ffe000003c3c0

def z360 : W := mkw 0x000002052d811558 0x7bc41e0c7f833ff8

def z361 : W := mkw 0x98c02014a47ffc3f 0xe4400000007ffc3f

def z362 : W := mkw 0x91fd71fc747f3c3f 0xe7fdf1fc7c7f3c3f

def z363 : W := mkw 0x06168e8f8b814150 0x18060e0f8383c3c0

def z364 : W := mkw 0x90802010247ebead 0xfc400000007fffff

def z365 : W := mkw 0x823ffc40607aba89 0xffffffc0607fffff

def z366 : W := mkw 0x91a9716050582805 0x87b9f1f07c700007

def z367 : W := mkw 0x91806170745c3c2d 0xe4c001f07c7c3c3f

def z368 : W := mkw 0x97bffdea52582805 0x8431e1c000700007

def z369 : W := mkw 0xa0402215adb7777b 0xffce1e3fffffffff

def z370 : W := mkw 0x0014c8c842000000 0x0031e1c000000000

def z371 : W := mkw 0x0054029dada7557a 0xfffe1fffffffffff

def z372 : W := mkw 0x9101704074103c09 0xe7f1f1c07c703c3f

def z373 : W := mkw 0x073fdfeb5b000000 0x7bffffffff8fffc0

def z374 : W := mkw 0x08c003bfad85557e 0x848001ffff80003f

def z375 : W := mkw 0x0000a80000102200 0x5101e80000003300

def z376 : W := mkw 0x0040008c00010012 0x848001cc0000003f

def z377 : W := mkw 0x93bffd60507aaa85 0x8431e1c000700007

def z378 : W := mkw 0x00000215ad855578 0x79401e007f8ffff8

def z379 : W := mkw 0x0000020589814150 0x1b8e1e3fff83c3c0

def z380 : W := mkw 0x11a91130144c0c24 0xa6f811f01c7c0c3f

def z381 : W := mkw 0x08fe03bf89efc176 0x9efe0fff83ffc3ff

def z382 : W := mkw 0x91804375fd85557d 0xffce1fffff8fffff

def z383 : W := mkw 0x08fe03bf8d6fc476 0xaefe17ff9c7fccff

def z384 : W := mkw 0x08c0001480054036 0x840000000000003f

def z385 : W := mkw 0x08fe01ba806ec026 0x843a01f3807cc007

def z386 : W := mkw 0x000040c842000000 0x008001cc63800000

def z387 : W := mkw 0x000002010d000440 0x280016001c000cc0

def z388 : W := mkw 0xa000404062801109 0x0000000063800000

def z389 : W := mkw 0x0715dec95b000000 0x03b5ffcc7f800000

def z390 : W := mkw 0x00000014a4855578 0x0000000000000038

def z391 : W := mkw 0x93bffd60507aaa85 0xff7fffc0007fffc7

def z392 : W := mkw 0x00002215adfffff8 0x7bce1e3ffffffff8

def z393 : W := mkw 0x00293000007aaa80 0x7b79f000007fffc0

def z394 : W := mkw 0x90802010245c3c2d 0xe7c810307c7c3c3f

def z395 : W := mkw 0x0affbc14807feab6 0xff7ffe00007fffff

def z396 : W := mkw 0x023fbe012dfabfc8 0x7b7ffe007fffffc0

def z397 : W := mkw 0xa656eecf6bb3331b 0xd7f7efcfe3f3333f

def z398 : W := mkw 0x277fdfef5ba30312 0x13bfffffff830300

def z399 : W := mkw 0xa054e8cc62b3331b 0x5105e80c63833300

def z400 : W := mkw 0x0129517074041428 0x63f9f1f07c0c3c38

def z401 : W := mkw 0x0affbdaa007aaa86 0xff7fffc0007fffc7

def z402 : W := mkw 0x0000000000000000 0x5344080000033300

def z403 : W := mkw 0x00000000006a8000 0x00400000007fc000

def z404 : W := mkw 0x0e568e8f8b23c012 0x00060e0f8383c000

def z405 : W := mkw 0x063fbe8b0b7aaa80 0x7b7ffe0f83ffffc0

def z406 : W := mkw 0x9101704050102801 0x0001e00000000000

def z407 : W := mkw 0x99ff71fa747ebc2f 0xe7f9f1f07c7c3c3f

def z408 : W := mkw 0x023fbc0000102a80 0x7b3ffe0000003fc0

def z409 : W := mkw 0x022bbc000058aa80 0x790bfe00000cffc0

def z410 : W := mkw 0x000001aa00000000 0x008001ff80000000

def z411 : W := mkw 0x08fec9fec26fc036 0x87ffe9ffe3ffc03f

def z412 : W := mkw 0x050043ffff855578 0x7bce1fffff8ffff8

def z413 : W := mkw 0x0000000000000000 0x030e1e0000000000

def z414 : W := mkw 0x0201be012d903fc8 0x7901fe007f803fc0

def z415 : W := mkw 0xa054e8c86232320b 0xc7f1e1c06070303f

def z416 : W := mkw 0x91a97371fd5c7c6d 0xeffbf7f3fc7cfcff

def z417 : W := mkw 0x91a97170747ebead 0xfff9f1f07c7fffff

def z418 : W := mkw 0xb7ffffff7fff3f3f 0xf7ffffffffff3f3f

def z419 : W := mkw 0x0217bc000032aa80 0x7907fe000003ffc0

def z420 : W := mkw 0x91a97170545c2c25 0xa439f1f01c7c0c07

def z421 : W := mkw 0x072b17339d044460 0x280a16339c0cccc0

def z422 : W := mkw 0x0701dc4052000000 0x0001e00000000000

def z423 : W := mkw 0x073fdffb7f041428 0x63ffffffff8c3c38

def z424 : W := mkw 0x0000001004040420 0x200810301c0c0c00

def z425 : W := mkw 0x0000000400810110 0x1004080c03830300

def z426 : W := mkw 0x0201be15ad957ff8 0x7bcffe3fff8ffff8

def z427 : W := mkw 0x00a80130004c0024 0x00080030000c0000

def z428 : W := mkw 0x00000211ad845568 0x790a1e33ff8cffc0

def z429 : W := mkw 0x073ffdea527aaa80 0x7b7fffc0007fffc0

def z430 : W := mkw 0x8000604040102001 0x8431e1c000700007

def z431 : W := mkw 0x003e000000000000 0x023e000000000000

def z432 : W := mkw 0x002a000000488000 0x000a0000000cc000

def z433 : W := mkw 0x0201bc00007aaa80 0x7941fe00007fffc0

def z434 : W := mkw 0x000002158d054470 0x2ace163f9c0fccf8

def z435 : W := mkw 0x0602060309000000 0x0002060380000000

def z436 : W := mkw 0xa8c02014a0fff33f 0xd4400000007ff33f

def z437 : W := mkw 0x0000000000000000 0x63481000000c3c00

def z438 : W := mkw 0x0affbdbe807feab6 0x86ffe1ff807fc03f

def z439 : W := mkw 0x0229bc0000582a80 0x7b79fe00007c3fc0

def z440 : W := mkw 0x0016000000228000 0x000600000003c000

def z441 : W := mkw 0x0fffdfeb5b6a8006 0x87bffffffff00007

def z442 : W := mkw 0x00293215addd7d78 0x7bfffe3ffffffff8

def z443 : W := mkw 0x92bfbc10247ebead 0xff7ffe00007fffff

def z444 : W := mkw 0x08c00014a4efd57e 0xfc400000007fffff

def z445 : W := mkw 0x00000014a4855578 0x7bc810307c0ffff8

def z446 : W := mkw 0x0215bc0000322a80 0x7b75fe0000733fc0

def z447 : W := mkw 0x91a97375fddd7d7d 0xe7f9f1fffffc3c3f

def z448 : W := mkw 0x0000000000488880 0x28000000000cccc0

def z449 : W := mkw 0x8000605064143429 0xe7f9f1f07c7c3c3f

def z450 : W := mkw 0x050042415b000000 0x000000007f800000

def z451 : W := mkw 0x0000000000000000 0x0000000000000000

def z452 : W := mkw 0x073fffeb5b7aaa80 0x03bffffffff00000

def z453 : W := mkw 0xa054e8c842322203 0x87b5e9cc63f00007

def z454 : W := mkw 0xa27ffcc8427aaa83 0xff7fffc0007fffc7

def z455 : W := mkw 0x0028000000480000 0x02780000007c0000

def z456 : W := mkw 0x023fbe0589fbebd0 0x7b7ffe0f83ffffc0

def z457 : W := mkw 0x97bffffb7f7ebead 0xffffffffffffffff

def z458 : W := mkw 0x00000215ad855578 0x79801e3fff803ff8

def z459 : W := mkw 0x023fbc00007aaa80 0x7871e000007fffc0

def z460 : W := mkw 0x072b152210000000 0x0000000000000000

def z461 : W := mkw 0x91bdf9f8765c3c2d 0xe7fdf9fc7ffc3c3f

def z462 : W := mkw 0x073fdfeb7f801548 0x7bbfffffff803fc0

def z463 : W := mkw 0x0dc043ffdb054036 0x848001ffff80003f

def z464 : W := mkw 0xa054208c20b3331b 0xd6f401cc0073333f

def z465 : W := mkw 0x00a93130005c2824 0xe7f9f1f0007c3c3f

def z466 : W := mkw 0xa27ffccc62b3331b 0xd7ffffcc63f3333f

def z467 : W := mkw 0x0101504050000000 0x0101f0007c000000

def z468 : W := mkw 0x0717decb5b000000 0x0107fe0fff800000

def z469 : W := mkw 0x073fdfeb5b000000 0x0037efcf83800000

def z470 : W := mkw 0x0000001024041428 0x7bce1e307c0ffff8

def z471 : W := mkw 0x10800010044c0c24 0x20000000000c0c00

def z472 : W := mkw 0xa054eaddefb7777b 0xd7f5e9fffff3333f

def z473 : W := mkw 0x0840008e80014012 0x0000000f80000000

def z474 : W := mkw 0x033fdd6050000000 0x03bffff07c000000

def z475 : W := mkw 0x08ea01be804dc036 0x848a01ff800cc03f

def z476 : W := mkw 0x073fdffbdf044460 0x2bbfffffff8cccc0

def z477 : W := mkw 0x2054a88c02b32312 0x5375e80c03f33300

def z478 : W := mkw 0x000002118d044460 0x7b4e1e339c0fffc0

def z479 : W := mkw 0x0000c84042000000 0x0101e80063800000

def z480 : W := mkw 0x99c041fef405543f 0x848001fffc00003f

def z481 : W := mkw 0x08e801be804d4036 0x86f801ff807c003f

def z482 : W := mkw 0x0fffddfed26fc036 0x86ffe1ff807fc03f

def z483 : W := mkw 0xa000e84462913319 0x53c5e80c63833338

def z484 : W := mkw 0x02168c0000000000 0x00060e0000000000

def z485 : W := mkw 0xa014e8c862903309 0x53b5e9cc63803300

def z486 : W := mkw 0x0014c8cc62811118 0x53f5e9cc63833338

def z487 : W := mkw 0x073fdfeb5b000000 0x003bf7f39c000000

def z488 : W := mkw 0xa054a88c22b3331b 0xd444080c03f3333f

def z489 : W := mkw 0x073fde415b000000 0x033ffe007f800000

def z490 : W := mkw 0x90802215addd7d7d 0xffce1e3fffffffff

def z491 : W := mkw 0xb0c0201424ff3f3f 0xf4400000007f3f3f

def z492 : W := mkw 0x023fbe118d7eeee0 0x7b7ffe339c7fffc0

def z493 : W := mkw 0x0000000420811118 0x7bce1e0c638ffff8

def z494 : W := mkw 0x00000215ad855578 0x78460e0f838ffff8

def z495 : W := mkw 0x08fe0014806fc036 0x867e0000007fc03f

def z496 : W := mkw 0x1180013014040424 0x000000301c000000

def z497 : W := mkw 0x11a93130145c2c24 0x6379f0301c7c3c00

def z498 : W := mkw 0x99e97174f47ffc3f 0xe7f9f1f07c7ffc3f

def z499 : W := mkw 0xa27ffcc8427aaa83 0x8431e1c000700007

def z500 : W := mkw 0x9000200024103c09 0x6000000000003c00

def z501 : W := mkw 0x0000020589814150 0x7b4e1e0f838fffc0

def z502 : W := mkw 0x91bf71fa745c3c2d 0xe7fff1fffc7c3c3f

def z503 : W := mkw 0x0129716050582800 0x63f9f1f07c7c3c00

def z504 : W := mkw 0x0701160119000000 0x000016001c000000

def z505 : W := mkw 0x023f1400006a8880 0x2a7e1600007fccc0

def z506 : W := mkw 0x0054008800220002 0x843001c000700007

def z507 : W := mkw 0x0014aa15adb77778 0x7bfffe3ffffffff8

def z508 : W := mkw 0x2856888e82a3c312 0x1006080f8383c300

def z509 : W := mkw 0x023fbc00007aaa80 0x027fe000007fc000

def z510 : W := mkw 0x0054009c80274032 0x86fe01ff807fc03f

def z511 : W := mkw 0x08c02014807feab6 0xfc400000007fffff

def z512 : W := mkw 0x0880013280044024 0x0000003380000000

def z513 : W := mkw 0x0856008a00228002 0x0000000000000000

def z514 : W := mkw 0x9100404074001409 0x000000007c000000

def z515 : W := mkw 0x9129704074583c09 0x6379f0007c7c3c00

def z516 : W := mkw 0x0000000024801548 0x7800000000003fc0

def z517 : W := mkw 0x02168e0589a3c3d0 0x18060e0f8383c3c0

def z518 : W := mkw 0x073fddea52000000 0x03b9f1f07c000000

def z519 : W := mkw 0x0000200000582800 0x60400000007c3c00

def z520 : W := mkw 0x08fe01ba006e8026 0x86f801f0007c003f

def z521 : W := mkw 0x9fffffffff7ffc3f 0xe7fffffffffffc3f

def z522 : W := mkw 0x91a973717d5c3c2d 0xe7fffffffffc3c3f

def z523 : W := mkw 0x073fffeb5b102a80 0x7bbfffffff803fc0

def z524 : W := mkw 0x19ab1132944ccc24 0x200a10339c0ccc00

def z525 : W := mkw 0xb1a9f97076dc3f2d 0xf7f9f9f07ffc3f3f

def z526 : W := mkw 0x17bfdffb5f4c0c24 0x23bfffffff8c0c00

def z527 : W := mkw 0x08aa03338d4cc464 0x280a16339c0cccc0

def z528 : W := mkw 0x99ff71ea507aa807 0x8431e1c000700007

def z529 : W := mkw 0x023fbc00007aaa80 0x283bf600007cccc0

def z530 : W := mkw 0x9181717074143c2d 0xe581f1f07c003c3f

def z531 : W := mkw 0x00a80335adcd557c 0xfffe1fffffffffff

def z532 : W := mkw 0x00002000007aaa80 0x0000000000700000

def z533 : W := mkw 0x93bffd70745c3c2d 0xe7fffff07c7c3c3f

def z534 : W := mkw 0x023f9daa00000000 0x03bfffff80000000

def z535 : W := mkw 0x0000020109000000 0x0080003fff800000

def z536 : W := mkw 0xa73fffeb7b903309 0x53bfffffff803300

def z537 : W := mkw 0xa040200000322203 0x8400000000700007

def z538 : W := mkw 0x0000001000040020 0x02c80030000c0038

def z539 : W := mkw 0x023fbc00007aaa80 0x6379f000007c3c00

def z540 : W := mkw 0x80a86170605c302d 0xc7f9e1f0607c303f

def z541 : W := mkw 0x023fbc14a4fffff8 0x7b7ffe00007ffff8

def z542 : W := mkw 0xa04060cc62b3331b 0xd4c001cc63f3333f

def z543 : W := mkw 0x0000020529811118 0x53ce1e3fff833338

def z544 : W := mkw 0xa8fe21bea0fff33f 0xd6fe01ff807ff33f

def z545 : W := mkw 0x08fe01ae006b8016 0x86f401cc0073003f

def z546 : W := mkw 0x9101705074143c29 0x63c9f0307c0c3c38

def z547 : W := mkw 0x003ec9ea42000000 0x03bfe9ffe3800000

def z548 : W := mkw 0x0000000000000000 0x0384080c63800000

def z549 : W := mkw 0x8029704060583809 0xe7f9f1c0607c3c3f

def z550 : W := mkw 0x22568c8c02a38392 0x18060e0c0383c3c0

def z551 : W := mkw 0x2054c8cc42a30312 0x13b5e9cc63830300

def z552 : W := mkw 0x933ffc40747abe89 0x7b7ffe007c7fffc0

def z553 : W := mkw 0x027fbc8c007baa92 0xffffffcc007fffff

def z554 : W := mkw 0x227fbc8c02fbab92 0x7b7ffe0c03ffffc0

def z555 : W := mkw 0x0000020109800140 0x18000e00038003c0

def z556 : W := mkw 0xa8c041fee285513f 0x848001ffe380003f

def z557 : W := mkw 0xb1c041fc7685153f 0x848001fc7f80003f

def z558 : W := mkw 0x022b34000058a880 0x6b7bf600007cfcc0

def z559 : W := mkw 0xa27ffeddeffffffb 0xffffffffffffffff

def z560 : W := mkw 0x023e8c00006a8280 0x1a7e0e00007fc3c0

def z561 : W := mkw 0x022b16118d4ccce0 0x280a16339c0cccc0

def z562 : W := mkw 0x08c003bfad85557e 0xffce1fffff8fffff

def z563 : W := mkw 0x00000014a4855578 0x7ace003f800ffff8

def z564 : W := mkw 0xa54043ef7b81111b 0x848001ffff80003f

def z565 : W := mkw 0x0000001424851538 0x73cc183c7f8f3f38

def z566 : W := mkw 0x0201bc0000102a80 0x0001e00000000000

def z567 : W := mkw 0x00002000007aaa80 0x7b4e1e00007fffc0

def z568 : W := mkw 0x91a973717ddc3d6d 0xfff9fff07ffc3fff

def z569 : W := mkw 0x0000000480014010 0x0006000f8003c000

def z570 : W := mkw 0x13ab1530144c8ca4 0x280a16301c0cccc0

def z571 : W := mkw 0xa000200020903309 0x5000000000003300

def z572 : W := mkw 0x08d4009c806fc036 0x86f401cc007fc03f

def z573 : W := mkw 0x11a95170544c0c24 0x23b9f1f07c0c0c00

def z574 : W := mkw 0x0000020109000000 0x000a16339c000000

def z575 : W := mkw 0x08fe01ae806bc016 0x843601cf8073c007

def z576 : W := mkw 0x97bfdffb7f04142d 0x87bfffffff80003f

def z577 : W := mkw 0x0701de417f801548 0x7901fe007f803fc0

def z578 : W := mkw 0x91a97174f45d7c3d 0xe7fff1fffc7ffc3f

def z579 : W := mkw 0x0400028b0b000000 0x0000000f83800000

def z580 : W := mkw 0x000002012d801548 0x7b8e1e3fff803fc0

def z581 : W := mkw 0x073fdfffff855578 0x03bfffffff800038

def z582 : W := mkw 0x003e2000007aaa80 0x7a7e0000007fffc0

def z583 : W := mkw 0x02168e15ada7d7f8 0x7bce1e3fff8ffff8

def z584 : W := mkw 0x087e008e806bc012 0x027e000f807fc000

def z585 : W := mkw 0x00be0130006e8024 0x86fe01f0007fc03f

def z586 : W := mkw 0x0000000000000000 0x79001e0000003fc0

def z587 : W := mkw 0x958043fb7f04142d 0x848001ffff80003f

def z588 : W := mkw 0x08c001be80054036 0x86ce01ff800fc03f

def z589 : W := mkw 0x2054888c22a3131a 0x53c4080c63833338

def z590 : W := mkw 0x072b172319000000 0x038e1e3fff800000

def z591 : W := mkw 0x9129716074103c09 0x63b9f1f07c003c00

def z592 : W := mkw 0xa054c8cc6281111b 0x87b5e9cc6380003f

def z593 : W := mkw 0x023ffcc8427aaa80 0x7bffffcc63ffffc0

def z594 : W := mkw 0x003db800007a2a00 0x737df800007f3f00

def z595 : W := mkw 0x0716cfeb5b000000 0x00860fffff800000

def z596 : W := mkw 0x0000021589854170 0x1ace0e3f838fc3f8

def z597 : W := mkw 0x06168c8a02000000 0x0000000000000000

def z598 : W := mkw 0x0000000020001008 0x43c0000060003038

def z599 : W := mkw 0x0000000000000000 0x86f001c00070003f

def z600 : W := mkw 0x91a9716050582805 0xe779f1c0007c3c07

def z601 : W := mkw 0xa27ffccc62fbbb9b 0xd7f5e9cc63f3333f

def z602 : W := mkw 0x023fbc0000322200 0x537ffe0000733300

def z603 : W := mkw 0x0fbfdffbdb4cc024 0x03bfffffff8cc000

def z604 : W := mkw 0x063f9e8b0b000000 0x033ffe0f83800000

def z605 : W := mkw 0x000002118d044460 0x2b8e1e3fff8cccc0

def z606 : W := mkw 0xa000ea55ef957779 0x7bcffe3fff8ffff8

def z607 : W := mkw 0xb1fdf9e8527a2a07 0x8431e1c000700007

def z608 : W := mkw 0x91a97174f4dd7d7d 0xfff9f1f07c7fffff

def z609 : W := mkw 0x073fdfeb5b000000 0x0131ffc07f800000

def z610 : W := mkw 0x0054008c20a3111a 0xd7f409cc63f3333f

def z611 : W := mkw 0x0014000000220000 0x0274000000730000

def z612 : W := mkw 0x08be0132806ec024 0x027e0033807fc000

def z613 : W := mkw 0x000002012d801548 0x000000007f800000

def z614 : W := mkw 0x00800010004c0024 0x84400000007c003f

def z615 : W := mkw 0xa054a80420b3331b 0xd775e8000073333f

def z616 : W := mkw 0x0028012000000000 0x02b801f000000000

def z617 : W := mkw 0x0216ac00007aaa80 0x78460e00007fffc0

def z618 : W := mkw 0xa04042ddef85557b 0xffce1fffff8fffff

def z619 : W := mkw 0x0000001480054030 0x7bce1e3f800ffff8

def z620 : W := mkw 0x91a93130345c3c2d 0xe44810301c7c3c3f

def z621 : W := mkw 0x0000200000102a80 0x7800000000003fc0

def z622 : W := mkw 0x90806050645c3c2d 0xe7f1e1c0607c3c3f

def z623 : W := mkw 0x8000200020103009 0xc44000000070303f

def z624 : W := mkw 0x91017255fd957d79 0x7bcffe3fff8ffff8

def z625 : W := mkw 0x88fe61fee07ff03f 0xc7ffe1ffe07ff03f

def z626 : W := mkw 0x11a9112010480804 0x0000000000000000

def z627 : W := mkw 0x023fbe01097aaa80 0x7bfffe3fffffffc0

def z628 : W := mkw 0x0000000420811118 0x5040000000033338

def z629 : W := mkw 0x0fffdfffdb054036 0x87bfffffff80003f

def z630 : W := mkw 0x0014a80000322200 0x0031e00000700000

def z631 : W := mkw 0x91a971607058380d 0xc7f1e1c06070303f

def z632 : W := mkw 0x97bfffffffdd7d7d 0xffffffffffffffff

def z633 : W := mkw 0xa8fe41fee2efd13f 0x86fe01ffe3ffc03f

def z634 : W := mkw 0x80006255ed957579 0xffffffffffffffff

def z635 : W := mkw 0x000002158d854570 0x380e1e3f9f8fcfc0

def z636 : W := mkw 0x002a012200000000 0x000a003380000000

def z637 : W := mkw 0x08c00215adefd57e 0xffce1e3fffffffff

def z638 : W := mkw 0x0000000024001408 0x610010007c003c00

def z639 : W := mkw 0xa04040cc6281111b 0xd7c409cc6383333f

def z640 : W := mkw 0x003e03ab09000000 0x03be1fffff800000

def z641 : W := mkw 0x0affbdaa007aaa86 0x8431e1c000700007

def z642 : W := mkw 0x023f9c0000488880 0x2b3ffe00000cccc0

def z643 : W := mkw 0x1101100014000c00 0x200010001c000c00

def z644 : W := mkw 0x00a8012000480004 0x843001c000700007

def z645 : W := mkw 0x01295375fd855578 0x7bffffffff8ffff8

def z646 : W := mkw 0x00000215ad855578 0x02ce003fff8fc038

def z647 : W := mkw 0x0000200000102000 0x4371e00000703000

def z648 : W := mkw 0x072b1737bd855578 0x7bce1e3fff8ffff8

def z649 : W := mkw 0xa054e8cc42332213 0x86f5e1cc0073003f

def z650 : W := mkw 0x022b1615adcdddf8 0x7bce1e3fff8ffff8

def z651 : W := mkw 0x013dd9e852000000 0x03bdf9fc7f800000

def z652 : W := mkw 0x0000001480054030 0x00400000000fc038

def z653 : W := mkw 0x053e43eb5b000000 0x02be01ffff800000

def z654 : W := mkw 0x08d6009e806fc036 0x8446000f807fc03f

def z655 : W := mkw 0x08aa0337adcdd57c 0x7bce1e3fff8ffff8

def z656 : W := mkw 0x08c00014806fc036 0x86ce003f807fc03f

def z657 : W := mkw 0xa27fbc0420fbbb9b 0xff7ffe00007fffff

def z658 : W := mkw 0x00000014a4855578 0x7bc4080c638ffff8

def z659 : W := mkw 0xa054e8dce6b7777b 0xfff5e9cc63ffffff

def z660 : W := mkw 0x023fbc00007aaa80 0x1837ee000073c3c0

def z661 : W := mkw 0xa04000042081111b 0x840000000000003f

def z662 : W := mkw 0x000002112d841568 0x7bc81e307f8c3ff8

def z663 : W := mkw 0x08fea9be807fe236 0xd7ffe9ff807ff33f

def z664 : W := mkw 0x0014008800000000 0x02b401cc00000000

def z665 : W := mkw 0x0014888802000000 0x0004080c03800000

def z666 : W := mkw 0x02bfbd30007eaaa4 0xfffffff0007fffff

def z667 : W := mkw 0x0000020109000000 0x01001e007f800000

def z668 : W := mkw 0x0000020189004040 0x080206038000c0c0

def z669 : W := mkw 0x003e01aa006a8000 0x02fe01ff807fc000

def z670 : W := mkw 0xa8d4e9fee2b7733f 0xd7f5e9ffe3f3333f

def z671 : W := mkw 0xb1d4e9fc76b7373f 0xd7f5e9fc7ff3333f

def z672 : W := mkw 0x873fffeb7b103009 0xc7fffffffff0303f

def z673 : W := mkw 0x023fbc00007aaa80 0x5375e80000733300

def z674 : W := mkw 0x073fffeb5b582800 0x63fffffffffc3c00

def z675 : W := mkw 0x023fbc0420fbbb98 0x7bfffe0c63fffff8

def z676 : W := mkw 0x06168e8b0b228280 0x18060e0f8383c3c0

def z677 : W := mkw 0x073ffe415b7aaa80 0x7b7ffe007fffffc0

def z678 : W := mkw 0xa054e8cc62fbbb9b 0xfff5e9cc63ffffff

def z679 : W := mkw 0x95a973fb7f5c3c2d 0xe7f9f1fffffc3c3f

def z680 : W := mkw 0xa554ebef7bb3331b 0xd7f5e9fffff3333f

def z681 : W := mkw 0x00000014a4055438 0x63ce103ffc0ffc38

def z682 : W := mkw 0x013f51ea50000000 0x03bff1fffc000000

def z683 : W := mkw 0x00000215ad855578 0x784a16339c0ffff8

def z684 : W := mkw 0x91a97170745c3c2d 0xe471e1c0007c3c3f

def z685 : W := mkw 0x073fbf23197aaa80 0x7b7ffe339c7fffc0

def z686 : W := mkw 0x073ffffffffffff8 0x7bfffffffffffff8

def z687 : W := mkw 0x08aa0136804dc034 0x02ce003f800fc038

def z688 : W := mkw 0x91a95170744c1c2d 0xa48811f07c0c0c3f

def z689 : W := mkw 0x0fffddea526a8006 0x8431e1c000700007

def z690 : W := mkw 0x08c001aa00000006 0x840001c000000007

def z691 : W := mkw 0xa054e8c862b2330b 0xd531e9c063f03307

def z692 : W := mkw 0xa77fffeb5b322203 0x87bffffffff00007

def z693 : W := mkw 0xa040e84462b3331b 0xd541e80063f3333f

def z694 : W := mkw 0xa77ffdea52322203 0x8431e1c000700007

def z695 : W := mkw 0x0000001084044460 0x28000000000cccc0

def z696 : W := mkw 0x8000404060001009 0x848001c06000003f

def z697 : W := mkw 0x023fbc00007aaa80 0x7931fe0000703fc0

def z698 : W := mkw 0x93a9fd70745c3ead 0xfff9fff07c7c3fff

def z699 : W := mkw 0x0016008a00000000 0x0006000f80000000

def z700 : W := mkw 0x00000205ad815558 0x79061e0fff83ffc0

def z701 : W := mkw 0x077fdfef5b230012 0x87fffffffff3003f

def z702 : W := mkw 0x02168c0000228280 0x0000000000000000

def z703 : W := mkw 0x91a9717474dd3d3d 0xf7fdf9fc7fff3f3f

def z704 : W := mkw 0x00000014a4855578 0x7b4e1e00000ffff8

def z705 : W := mkw 0x0201140000000880 0x2800160000000cc0

def z706 : W := mkw 0x0014e8c842322200 0x53f5e9cc63f33300

def z707 : W := mkw 0x050063eb5b7aaa80 0x78c001ffffffffc0

def z708 : W := mkw 0x0ac1bdbe80156ab6 0xfd81ffff80003fff

def z709 : W := mkw 0xb054e8cc66b33f1b 0xf7f5e9cc63f33f3f

def z710 : W := mkw 0x023fbc0000102a80 0x7b7ffe00000fffc0

def z711 : W := mkw 0x950172417f103c09 0x6101f0007f803c00

def z712 : W := mkw 0x01a95170744c142c 0xe7f9f1f07c7c3c3f

def z713 : W := mkw 0x805460cc60b3311b 0xd7f5e9cc63f3333f

def z714 : W := mkw 0xa054c8cc62a3111b 0x87f5e9cc63f3003f

def z715 : W := mkw 0x0716cfeb5b000000 0x03b7efffff800000

def z716 : W := mkw 0xa0400215ad85557b 0xffce1e3fff8fffff

def z717 : W := mkw 0x073fdfeb5b6a8a80 0x3bbfffffff8fcfc0

def z718 : W := mkw 0x97ab7572745c3c2d 0xe7f9f1f07c7c3c3f

def z719 : W := mkw 0x13bfbd20107aaa84 0x7b7ffe00007fffc0

def z720 : W := mkw 0x08be01ba804cc024 0x86fe01ff807cc03f

def z721 : W := mkw 0x800060c862103009 0xc7f1e1cc63f0303f

def z722 : W := mkw 0x02019e0109000000 0x038ffe3fff800000

def z723 : W := mkw 0x19ab13339d4ccc64 0x280a16339c0cccc0

def z724 : W := mkw 0x0aff9dbe806fc036 0xffffffff807fffff

def z725 : W := mkw 0x063fbc8a027aaa80 0x7b7ffe00007fffc0

def z726 : W := mkw 0x227fbc88027aaa82 0x7b7ffe00007fffc0

def z727 : W := mkw 0x97bffdea527aaa85 0x8431e1c000700007

def z728 : W := mkw 0xb154e8cc76b3371b 0xd7f5e9cc7ff3333f

def z729 : W := mkw 0xa854e8cee2b3731b 0xd7f5e9cfe3f3333f

def z730 : W := mkw 0xa76b372739b3331b 0xd44a16339c73333f

def z731 : W := mkw 0x0fab1733994cc8a4 0x280a16339c0cccc0

def z732 : W := mkw 0xa26b54cc62c9999b 0xac8a17cc638cccff

def z733 : W := mkw 0xa8c043ffef85557f 0x848001ffff80003f

def z734 : W := mkw 0x08c02014a4fffffe 0xfc400000007fffff

def z735 : W := mkw 0xa500ea417b903309 0x5101e8007f803300

def z736 : W := mkw 0x0229bc00007aaa80 0x7b79fe00007fffc0

def z737 : W := mkw 0x0ffffdea527aaa86 0x8431e1c000700007

def z738 : W := mkw 0x052953eb5b000000 0x03bfffffff800000

def z739 : W := mkw 0x0aff15be806fc8b6 0x86fe01ff807fc03f

def z740 : W := mkw 0x918061707414342d 0xe7f9f1f07c7c3c3f

def z741 : W := mkw 0x000002012d801548 0x7bce1e3fff8fffc0

def z742 : W := mkw 0x0affbc00007aaa86 0xff7ffe00007fffc7

def z743 : W := mkw 0x073fdfeb5b228280 0x7bffffffff8fffc0

def z744 : W := mkw 0x08a80132804c4024 0x86f801f3807c003f

def z745 : W := mkw 0x31fd99bc16ef0f36 0x300c183c1f8f0f00

def z746 : W := mkw 0x00be0134806fc034 0x86fe01ff807fc03f

def z747 : W := mkw 0xb1c043fdff85557f 0x848001ffff80003f

def z748 : W := mkw 0x013ddbe95b000000 0x03bfffffff800000

def z749 : W := mkw 0x0014c8c842000000 0x87f5e9cc63f0003f

def z750 : W := mkw 0xa000ea416f903749 0x5101e8007f803300

def z751 : W := mkw 0x007e009c806fc032 0x86fe01ff807fc03f

def z752 : W := mkw 0x0014cac94b000000 0x03b5e9ffff800000

def z753 : W := mkw 0x9396cd70742696ad 0x9c860ff07c03c3ff

def z754 : W := mkw 0x91a97170f45c7c2d 0xe7fbf1f3fc7cfc3f

def z755 : W := mkw 0x0abfbd22007aaa84 0x7b7ffe00007fffc0

def z756 : W := mkw 0x91806170745c3c2d 0xe7f1e1f07c7c3c3f

def z757 : W := mkw 0xa8aae972e2dcf32d 0x510be833e38cf300

def z758 : W := mkw 0x0000020589814150 0x7bce1e3fff8fffc0

def z759 : W := mkw 0x073fdfeb5b480000 0x03fffffffffc0000

def z760 : W := mkw 0x08d6009e806fc036 0x86f601cf807fc03f

def z761 : W := mkw 0x073fdfeb5b000000 0x00bbf7ffff800000

def z762 : W := mkw 0x073fddfef6855578 0x7871e1c0000ffff8

def z763 : W := mkw 0xa054ead9cf366663 0xac3bf7f39c7cccc7

def z764 : W := mkw 0x08d4009c806fc036 0x86fe01ff807fc03f

def z765 : W := mkw 0x8129716070583809 0xe7f9f1f07c7c3c3f

def z766 : W := mkw 0x073fdfeb5b488000 0x03bfffffff8cc000

def z767 : W := mkw 0xa254eccc62b3339b 0xdff5efcc63f333ff

def z768 : W := mkw 0x9129704074583c09 0xe7f9f1c07c7c3c3f

def z769 : W := mkw 0x08fc01be806f4036 0x86fc01ff807f003f

def z770 : W := mkw 0x91a97170745c3c2d 0x86f9e1f07c7c003f

def z771 : W := mkw 0xa0402014a4b7777b 0xd44000000073333f

def z772 : W := mkw 0x0efe8dbe826fc036 0x86fe01ff807fc03f

def z773 : W := mkw 0x11a95170544c0c24 0xa7f9f1f07c7c0c3f

def z774 : W := mkw 0x0201bc0000102a80 0x7941fe00000fffc0

def z775 : W := mkw 0x08fe01ba806ec026 0x86fa01f3807cc03f

def z776 : W := mkw 0x26548e8d0ba30312 0x10040e0c03830300

def z777 : W := mkw 0x00aa0132004c0024 0x86fa01f3807c003f

def z778 : W := mkw 0x023f9fab09000000 0x03bfffffff800000

def z779 : W := mkw 0x08fe01be80efc136 0x96fe09ff83ffc33f

def z780 : W := mkw 0x01004375fd855578 0x008001ffff800038

def z781 : W := mkw 0x08fe01be846fc436 0xa6fe11ff9c7fcc3f

def z782 : W := mkw 0x80002014a4957579 0xfc400000007fffff

def z783 : W := mkw 0xa054e8cc62b3331b 0xd571e9c063f3333f

def z784 : W := mkw 0xa54043ffff85557b 0x848001ffff80003f

def z785 : W := mkw 0x023fbd22007aaa80 0x7b7ffe33807fffc0

def z786 : W := mkw 0x013f53eb59000000 0x03bfffffff800000

def z787 : W := mkw 0x995770cef433fc1b 0x6107f00ffc03fc00

def z788 : W := mkw 0x08fe03ab2dea954e 0xfd301fc07ff03fc7

def z789 : W := mkw 0x0054008c80234012 0x86f601cf8073c03f

def z790 : W := mkw 0x1bff15be946fccb6 0xaefe17ff9c7fccff

def z791 : W := mkw 0x8000604064103409 0xe7f1f1c07c703c3f

def z792 : W := mkw 0x0000001480054030 0x86fe01ff807fc03f

def z793 : W := mkw 0x9701fe417f903d49 0x7901fe007f803fc0

def z794 : W := mkw 0xa054e8cc62b3331b 0xd7ffffcc63f3333f

def z795 : W := mkw 0x08fe89be826fc036 0x86fe09ff83ffc03f

def z796 : W := mkw 0x08fe01be806fc036 0x86be01ff8070003f

def z797 : W := mkw 0x8000604060103009 0xc7f9f1f07c70303f

def z798 : W := mkw 0x91a97170f45c7c6d 0xeff9f1f07c7cfcff

def z799 : W := mkw 0x0054e8cc42332212 0xd7f5e9cc63f3333f

def z800 : W := mkw 0x0029100000000000 0x7b7ffe00000fffc0

def z801 : W := mkw 0x91a97170745c3c2d 0xe7fffff07c7c3c3f

def z802 : W := mkw 0x073fdfeb5b6a8000 0x03bffffffff00000

def z803 : W := mkw 0x023fbc00007aaa80 0x7bfffe3f807fffc0

def z804 : W := mkw 0xa054e8cc62b3b39b 0xdff5e9cc63f3f3ff

def z805 : W := mkw 0x91a97170745cbcad 0xeff9f1f07c7cfcff

def z806 : W := mkw 0x0fc1de55db6fc036 0x8541fe007fffc03f

def z807 : W := mkw 0x8014e8c862323209 0xd7f5e9cc63f3333f

def z808 : W := mkw 0x023fbe15adfffff8 0x00b1e03ffff00038

def z809 : W := mkw 0x0f7fdfeb5b228002 0x03bfffffff800000

def z810 : W := mkw 0x91a97365d9d96955 0x9c37efcf83f3c3c7

def z811 : W := mkw 0x022b34000058a880 0x7b7ffe00007fffc0

def z812 : W := mkw 0x19fe01be946fc436 0x86fe01ff9c7fc03f

def z813 : W := mkw 0x80297050645c3c29 0xe7f9f1f07c7c3c3f

def z814 : W := mkw 0xb1a9717076dc3d2d 0xe7f9f1f07ffc3c3f

def z815 : W := mkw 0x08fe01be804d4036 0x86fe01ff807c003f

def z816 : W := mkw 0x22568e8d8ba3c3d2 0x18060e0f8383c3c0

def z817 : W := mkw 0xa256eccc62b3b39b 0xd7f5e9cc63f3333f

def z818 : W := mkw 0x17ab17339d4c4c64 0x280a16339c0cccc0

def z819 : W := mkw 0x9181717074143c2d 0xe7f1f1f07c703c3f

def z820 : W := mkw 0x023f9c14a4855578 0x7b7ffe00000ffff8

def z821 : W := mkw 0x022b3400007aaa80 0x7b7bf600007fffc0

def z822 : W := mkw 0x08fe01be806fc036 0xaefe17ff807fccff

def z823 : W := mkw 0x08c001be806fc036 0x86ce01ff807fc03f

def z824 : W := mkw 0x08fe01be806fc2b6 0x9efe01ff807fc3ff

def z825 : W := mkw 0x08fe01be80274036 0x86fe01ff8073003f

def z826 : W := mkw 0x91a971607058380d 0xc7f9f1f07c70303f

def z827 : W := mkw 0x17ab17331d4c8ca4 0x280a16339c0cccc0

def z828 : W := mkw 0x08e801be804d4036 0x86fe01ff807fc03f

def z829 : W := mkw 0x033fdf6159000000 0x03bfffffff800000

def z830 : W := mkw 0x073fdfeb5b000000 0x53ffffffff833300

def z831 : W := mkw 0x0014a800007aaa80 0x7b7ffe00007fffc0

def z832 : W := mkw 0xa77ffdea527aaa83 0x8431e1c000700007

def z833 : W := mkw 0x0856009e8027c032 0x86fe01ff807fc03f

def z834 : W := mkw 0xb701fe417f903f09 0x7101fe007f803f00

def z835 : W := mkw 0x91a97170745c3c2d 0xeffbf7f07c7cfcff

def z836 : W := mkw 0x000002118d044460 0x7bce1e3fff8fffc0

def z837 : W := mkw 0xa256eccc62b3331b 0xd7f7efcc63f3333f

def z838 : W := mkw 0x022bbc000058aa80 0x7b4ffe00000fffc0

def z839 : W := mkw 0x08ff11be806fc036 0x87fff1ff807fc03f

def z840 : W := mkw 0x28568a8f8ba3c352 0x18060e0f8383c3c0

def z841 : W := mkw 0x023fdec94b000000 0x03bfffffff800000

def z842 : W := mkw 0x0215bc0000322a80 0x7b7ffe00007fffc0

def z843 : W := mkw 0x02019c0000000000 0x7b4ffe00000fffc0

def z844 : W := mkw 0x9301fe417d903fc9 0x7901fe007f803fc0

def z845 : W := mkw 0x0e568e8f8b23c292 0x18060e0f8383c3c0

def z846 : W := mkw 0x073fdfeb5b000880 0x2bbfffffff800cc0

def z847 : W := mkw 0x08fe01be806fc036 0x84ba01ff807cc03f

def z848 : W := mkw 0x11a913319d4c4c64 0x200810339c0c0c00

def z849 : W := mkw 0x91a97170545c2c25 0xa6f9f1f01c7c0c3f

def z850 : W := mkw 0x0717dfeb5b000000 0x0187ffffff800000

def z851 : W := mkw 0x08ea0136806fc036 0x86fa01f3807fc03f

def z852 : W := mkw 0x073fdfeb5b000000 0x7bbfffffff803fc0

def z853 : W := mkw 0x073fdfeb5b228280 0x03bfffffff800000

def z854 : W := mkw 0x00fe01be006f0036 0x86fe01ff807f003f

def z855 : W := mkw 0x073fde415b000000 0x03bffe3fff800000

def z856 : W := mkw 0x0514cbeb5b000000 0x00b1e1ffff800000

def z857 : W := mkw 0x00be01ba006e8024 0x86fe01ff807fc03f

def z858 : W := mkw 0x97bfdfeb5b000005 0x87bfffffff800007

def z859 : W := mkw 0x91a9717074dc3d2d 0xf7f9f9f07ffc3f3f

def z860 : W := mkw 0x0715dfeb5b000000 0x03b5ffffff800000

def z861 : W := mkw 0x00002014a4b77778 0x78400000007ffff8

def z862 : W := mkw 0x003e01aa00000000 0x86fe01ff8070003f

def z863 : W := mkw 0x0aff9dbe806fc2b6 0x9fffffff807fc3ff

def z864 : W := mkw 0x0000ca414b000000 0x038ffe3fff800000

def z865 : W := mkw 0x0729df615b000000 0x03bfffffff800000

def z866 : W := mkw 0x0fffdfeb5b000006 0x87bfffffff800007

def z867 : W := mkw 0x08d601be8027c036 0x86f601ff8073c03f

def z868 : W := mkw 0x08fe01be806fc036 0xe7fe11ff807ffc3f

def z869 : W := mkw 0x91a97170745c3c2d 0xe7fdf9fc7ffc3c3f

def z870 : W := mkw 0xa054e8cc66b3375b 0xfff5e9cc63f33fff

def z871 : W := mkw 0x9bab7572f45cfcad 0xeffbf7f3fc7cfcff

def z872 : W := mkw 0xa600ee416b903309 0x5101ee0063803300

def z873 : W := mkw 0xa054e8cc62b3331b 0xd7ffe9ffe3f3333f

def z874 : W := mkw 0xa040e8cc6291331b 0xd7f1e9cc63f0333f

def z875 : W := mkw 0x08fe01ae006b8016 0x86fe01ff8073003f

def z876 : W := mkw 0xa000e84462913319 0xd7f5e9cc63f3333f

def z877 : W := mkw 0x023f9c0000228280 0x7b7ffe00000fffc0

def z878 : W := mkw 0xa701fe417f903749 0x7901fe007f803fc0

def z879 : W := mkw 0xa856e8cee2b3f31b 0x5107e80fe383f300

def z880 : W := mkw 0x99a97170f45cfc2d 0xe7f9f1f07c7cfc3f

def z881 : W := mkw 0xa056e8cc62b3b31b 0xd7f7e9cc63f3f33f

def z882 : W := mkw 0x28fe01be80efc336 0x96fe01ff807fc33f

def z883 : W := mkw 0x91a97170745c3c2d 0x87b9f1f07c70003f

def z884 : W := mkw 0x08fe01be806fc036 0x9efe0fff807fc3ff

def z885 : W := mkw 0x9101705074143c29 0xe7f9f1f07c7c3c3f

def z886 : W := mkw 0x00002014a4dd7d78 0x78400000007ffff8

def z887 : W := mkw 0x91a97170745c3ead 0xfff9f1f07c7c3fff

def z888 : W := mkw 0x0fffdfeb5b6a8006 0x87ffffffffffc007

def z889 : W := mkw 0x003ea800007aa200 0x7b7ffe00007fffc0

def z890 : W := mkw 0x050043eb5b000000 0x03b1e1ffff800000

def z891 : W := mkw 0x11a913311d4c0c24 0x200a16339c0c0c00

def z892 : W := mkw 0x08d401be80274036 0x84b001ff8070003f

def z893 : W := mkw 0x0054009c80274032 0x86f401ff8073003f

def z894 : W := mkw 0x0afe8dbe806fc2b6 0xfffe1fff807fffff

def z895 : W := mkw 0x08d601be806fc036 0x84c601ff807fc03f

def z896 : W := mkw 0x91a86170745c342d 0xc7f9e1f07c7c303f

def z897 : W := mkw 0x2054c8cc42a30312 0x97f5e9cc63f3033f

def z898 : W := mkw 0x073fdfeb5b000000 0x00b7efffff800000

def z899 : W := mkw 0x91a97170745c3c2d 0xa4b9f1f07c7c0c3f

def z900 : W := mkw 0x023fbc0000322200 0x7b7ffe00007fffc0

def z901 : W := mkw 0x023f9c0000488880 0x7b7ffe00000fffc0

def z902 : W := mkw 0xa0004255ef855579 0x0080003fff800038

def z903 : W := mkw 0x073fdfeb5b000000 0x1bbfffffff83c3c0

def z904 : W := mkw 0xa856e8ce62b3b31b 0xd7f5e9cc63f3333f

def z905 : W := mkw 0x1fab17339d4ccc24 0x200a16339c0ccc00

def z906 : W := mkw 0x18fe01be846fcc36 0xa6fe01ff807fcc3f

def z907 : W := mkw 0xb8c02014a4ffff3f 0xf4400000007fff3f

def z908 : W := mkw 0x17bfdfeb5b480804 0x03bfffffff800000

def z909 : W := mkw 0x93ab7570745cbcad 0xfffffff07c7fffff

def z910 : W := mkw 0x050153eb5b000000 0x0181f1ffff800000

def z911 : W := mkw 0x08c001be806fc036 0x848001ff8070003f

def z912 : W := mkw 0x0217bc00007aaa80 0x7947fe00007fffc0

def z913 : W := mkw 0x98c02014a4fffd7f 0xfc400000007fffff

def z914 : W := mkw 0x28fe89be826fc236 0x86fe01ff807fc03f

def z915 : W := mkw 0x9129716074103c09 0xe7f9f1f07c703c3f

def z916 : W := mkw 0x08fe01be806fc036 0x847a01f3807fc03f

def z917 : W := mkw 0x00a80130804c4024 0x86fa01f3807cc03f

def z918 : W := mkw 0x08c001be80054036 0x86f001ff8070003f

def z919 : W := mkw 0xa054e8cce2b3735b 0xdff5e9cc63f3f3ff

def z920 : W := mkw 0x0701dfeb5b000000 0x0081e1ffff800000

def z921 : W := mkw 0xb101fa417f903f49 0x7901fe007f803fc0

def z922 : W := mkw 0xa054e8cc62b3331b 0xd5b1e9cc63f0333f

def z923 : W := mkw 0x08e80134806fc036 0x86fe01ff807fc03f

def z924 : W := mkw 0x970176417d103c09 0x6101f6007c003c00

def z925 : W := mkw 0xa054e8cc62b3331b 0x94b5e9cc63f3033f

def z926 : W := mkw 0x08fe01be806fc036 0x86f801ff807c003f

def z927 : W := mkw 0x0fab17339d4cc464 0x280a16339c0cccc0

def z928 : W := mkw 0x00148a0109000000 0x03bffe3fff800000

def z929 : W := mkw 0x91004255fd855579 0x0080003fff800038

def z930 : W := mkw 0x073fdfeb5b6a8280 0x1bffffffffffc3c0

def z931 : W := mkw 0x00293000007aaa80 0x7b7ffe00007fffc0

def z932 : W := mkw 0x08aa0136804dc034 0x86fe01ff807fc03f

def z933 : W := mkw 0x8101704070103009 0xc7f1f1c07c70303f

def z934 : W := mkw 0x0054a88c20b3331a 0xd7f5e9cc63f3333f

def z935 : W := mkw 0x90802014a4dd7d7d 0xe4400000007c3c3f

def z936 : W := mkw 0x0054c8cc62a3111a 0xd7f5e9cc63f3333f

def z937 : W := mkw 0x08fe01be806fc036 0xd7fe09ff807ff33f

def z938 : W := mkw 0x0a7fbc8a007aaa82 0x7b7ffe00007fffc0

def z939 : W := mkw 0x0129516050000000 0x87f9f1f07c70003f

def z940 : W := mkw 0x11a913311d4c0c64 0x280816301c0c0cc0

def z941 : W := mkw 0x910172417d103c49 0x6901f6007c003cc0

def z942 : W := mkw 0x08e801be806fc036 0x86f801ff807fc03f

def z943 : W := mkw 0x81a97170705c302d 0xc7f9f1f07c7c303f

def z944 : W := mkw 0x08fe01be806fc036 0x87fe1fff807fc03f

def z945 : W := mkw 0x90802014a4fffffd 0xfc400000007fffff

def z946 : W := mkw 0x023fbc00007aaa80 0x7bfffe0c63ffffc0

def z947 : W := mkw 0x91a97170745c3c2d 0xe479f1f01c7c3c3f

def z948 : W := mkw 0x91a97170745c3c2d 0xe7fff1f07c7ffc3f

def z949 : W := mkw 0x26568e8f8ba34352 0x18060e0f8383c3c0

def z950 : W := mkw 0xa056e8ce62b3331b 0xd7f7e9cfe3f3333f

def z951 : W := mkw 0x05004255ff855578 0x0080003fff800038

def z952 : W := mkw 0x08fe01be806fc036 0xfefe01ff807fffff

def z953 : W := mkw 0x07bfdfeb5b480004 0x87bffffffff00007

def z954 : W := mkw 0xa054e8cc62b3331b 0xc7f1e1cc63f0303f

def z955 : W := mkw 0xa201fe416f903fc9 0x7901fe007f803fc0

def z956 : W := mkw 0x92bfbc00007aaa85 0xff7ffe00007fffc7

def z957 : W := mkw 0x072bdfeb5b000000 0x018bffffff800000

def z958 : W := mkw 0xa054e8cc62b3331b 0x86f5e1cc63f3003f

def z959 : W := mkw 0xa27fbc00007aaa83 0xff7ffe00007fffc7

def z960 : W := mkw 0xa8c02014a4fff77f 0xfc400000007fffff

def z961 : W := mkw 0x26568e8f0ba38392 0x18060e0f8383c3c0

def z962 : W := mkw 0x0215bc00007aaa80 0x7b75fe00007fffc0

def z963 : W := mkw 0xa054e8cc62b3331b 0xd4f1e1cc63f3333f

def z964 : W := mkw 0xa0402014a4fffffb 0xfc400000007fffff

def z965 : W := mkw 0x0715dec95b000000 0x03bfffffff800000

def z966 : W := mkw 0x02bfbd20007aaa84 0xff7fffc0007fffc7

def z967 : W := mkw 0x053ecbeb5b000000 0x03bfe9ffff800000

def z968 : W := mkw 0x800062416d903549 0x7901fe007f803fc0

def z969 : W := mkw 0x052953eb5b000000 0x00b1e1ffff800000

def z970 : W := mkw 0x0729dfeb5b000000 0x03b9ffffff800000

def z971 : W := mkw 0x91a97170745c3c2d 0xfff9fff07c7c3fff

def z972 : W := mkw 0x027fbc88007aaa82 0xff7fffc0007fffc7

def z973 : W := mkw 0x0000200000102000 0x7b7ffe00007fffc0

def z974 : W := mkw 0x003f3000007aa800 0x7b7ffe00007fffc0

def z975 : W := mkw 0x8014e8cc62913119 0xd7f5e9cc63f3333f

def z976 : W := mkw 0x0aff9dbe806fcab6 0xbefe1fff807fcfff

def z977 : W := mkw 0x91a971707414342d 0xc7f9f1f07c70303f

def z978 : W := mkw 0x073fdfeb5b488880 0x03bfffffff800000

def z979 : W := mkw 0x91ab7172745c3c2d 0xe7fbf1f3fc7c3c3f

def z980 : W := mkw 0x91a97170745c3c2d 0xe571f1c07c7c3c3f

def z981 : W := mkw 0x99ab7172745cbc2d 0xe7f9f1f07c7c3c3f

def z982 : W := mkw 0xa000604062903109 0xc7f1e1c063f0303f

def z983 : W := mkw 0x20548a8d8ba34352 0x1004080f83830300

def z984 : W := mkw 0x0afe05be806fc0b6 0x8efe07ff807fc0ff

def z985 : W := mkw 0x0aff9dbe806fc8b6 0xafffffff807fccff

def z986 : W := mkw 0xa04060cc6291311b 0x84b1e1cc63f0003f

def z987 : W := mkw 0x0201bc00007aaa80 0x7b4ffe00007fffc0

def z988 : W := mkw 0x073fdfeb5b488880 0x7bffffffff8fffc0

def z989 : W := mkw 0x0aff15be806fc036 0x86fe17ff807fc03f

def z990 : W := mkw 0x053ddbeb5b000000 0x03bdf9ffff800000

def z991 : W := mkw 0x15a913331d4c0c24 0x200810339c0c0c00

def z992 : W := mkw 0x08fe01be806fc036 0x847601cf807fc03f

def z993 : W := mkw 0x0616cecb4b000000 0x03bfffffff800000

def z994 : W := mkw 0x073fbd22107aaa80 0x7b7ffe00007fffc0

def z995 : W := mkw 0x08fe89be806fc236 0x96fe09ff807fc33f

def z996 : W := mkw 0x0056008e00230012 0x86f601cf8073003f

def z997 : W := mkw 0x0000a80000102200 0x7b4ffe00000fffc0

def z998 : W := mkw 0x91a97170745c3c2d 0xe4f1e1f07c7c3c3f

def z999 : W := mkw 0x08fe01be846fc476 0xaefe01ff807fccff

def z1000 : W := mkw 0x277fdfeb5b220202 0x03bfffffff800000

def z1001 : W := mkw 0x007e01ae006b8012 0x86fe01ff807fc03f

def z1002 : W := mkw 0x08ea01be804dc036 0x86fa01ff807cc03f

def z1003 : W := mkw 0x08fe89be806fc036 0x87ffe9ff807fc03f

def z1004 : W := mkw 0xa054e8cc6291311b 0xc7f5e9cc63f0303f

def z1005 : W := mkw 0xa000ea416b903349 0x5901ee00638033c0

def z1006 : W := mkw 0x91a95170744c142d 0x87f9f1f07c7c003f

def z1007 : W := mkw 0x08fe01be806fc036 0x84b601ff8073c03f

def z1008 : W := mkw 0x00fc01bc806f4036 0x86fe01ff807fc03f

def z1009 : W := mkw 0x023fbc00007aaa80 0x790ffe00000fffc0

def z1010 : W := mkw 0x08fe01be806fc036 0x84f001ff807fc03f

def z1011 : W := mkw 0x11a93130145c2c24 0xe7f9f1f01c7c3c3f

def z1012 : W := mkw 0x087e008e806bc012 0x86fe01cf807fc03f

def z1013 : W := mkw 0x073f9f2319000000 0x03bffe3fff800000

def z1014 : W := mkw 0x20548a8d0ba30312 0x10060e0f83830300

def z1015 : W := mkw 0x8100616070103009 0xc7f1e1f07c70303f

def z1016 : W := mkw 0x9100604074103409 0xc7f1e1c07c70303f

def z1017 : W := mkw 0x9696ae9b2f5c3c2d 0xe4460e0f83fc3c3f

def z1018 : W := mkw 0x90002014a4957d79 0x78400000000ffff8

def z1019 : W := mkw 0xa77fdfeb5b000003 0x87bfffffff800007

def z1020 : W := mkw 0x08fe01be806fc036 0x87fe11fffc7fc03f

def z1021 : W := mkw 0x005401ae00230012 0x86f401ff8073003f

def z1022 : W := mkw 0x073fdfeb5b480800 0x23bfffffff8c0c00

def z1023 : W := mkw 0x023fbc00007aaa80 0x7971fe00007fffc0

def z1024 : W := mkw 0x91a97170505c2825 0x87f9f1f07c7c003f

def z1025 : W := mkw 0x0229bc0000582a80 0x7b7ffe00007fffc0

def z1026 : W := mkw 0x8129717074143429 0xe7f9f1f07c7c3c3f

def z1027 : W := mkw 0x063f9e8b0b000000 0x03bffe3fff800000

def z1028 : W := mkw 0x023fbc00007aaa80 0x7bfffe307c7fffc0

def z1029 : W := mkw 0xa000ea416b903309 0x5101fe007f803300

def z1030 : W := mkw 0x023fbdaa007aaa80 0x7b7fffc0007fffc0

def z1031 : W := mkw 0x2e568e8f8ba3c312 0x10060e0f8383c300

def z1032 : W := mkw 0x08d401be80274036 0x86fe01ff807fc03f

def z1033 : W := mkw 0xa054e8cc62b3331b 0xd7fdf9fc7ff3333f

def z1034 : W := mkw 0x073fdfeb5b000000 0x03b9f1ffff800000

def z1035 : W := mkw 0x9701fe417f103e89 0x7901fe007f803fc0

def z1036 : W := mkw 0x0aff15be806fc8b6 0xfffe1fff807fffff

def z1037 : W := mkw 0x0129536159000000 0x03b9f1ffff800000

def z1038 : W := mkw 0x003ecbeb4b000000 0x03bfffffff800000

def z1039 : W := mkw 0x033fbd20107aaa80 0x7b7ffe301c7fffc0

def z1040 : W := mkw 0xa054e8cc62b3331b 0xd475e9cc03f3333f

def z1041 : W := mkw 0x08fe01ae806bc016 0x86f601cf8073c03f

def z1042 : W := mkw 0x28fe01be82efc136 0x86fe01ff83ffc03f

def z1043 : W := mkw 0x023fbc88007aaa80 0x7bffffcc007fffc0

def z1044 : W := mkw 0xa054e8cc62b3331b 0xfff5e9cc63ffffff

def z1045 : W := mkw 0xa04060cc6291311b 0xd7f5e9cc63f3333f

def z1046 : W := mkw 0xa040604460b3331b 0xd7f5e9cc63f3333f

def z1047 : W := mkw 0xa054e8c862b2330b 0xd7f1e9c063f0333f

def z1048 : W := mkw 0x99ab7172f45cfc2d 0x610bf033fc0cfc00

def z1049 : W := mkw 0xa054e8cc62b3331b 0x87b5e9cc63f0003f

def z1050 : W := mkw 0x073fdfeb5b000000 0x63ffffffff8c3c00

def z1051 : W := mkw 0x073fdfeb5b000000 0x03b5e9ffff800000

def z1052 : W := mkw 0xa014e84062b23309 0xd7f5e9c063f3333f

def z1053 : W := mkw 0x003db800007a2a00 0x7b7ffe00007fffc0

def z1054 : W := mkw 0x022bbc00007aaa80 0x794bfe00007fffc0

def z1055 : W := mkw 0x08fe01be806fc036 0x87fe09ffe3ffc03f

def z1056 : W := mkw 0x0854008e80234012 0x86f401cf8073003f

def z1057 : W := mkw 0x023fbc0000582800 0x7b7ffe00007fffc0

def z1058 : W := mkw 0x0014880000000000 0x7b7ffe00000fffc0

def z1059 : W := mkw 0x00be01be804d4034 0x86fe01ff807fc03f

def z1060 : W := mkw 0x073fdfeb5b000000 0x87fffffffff0003f

def z1061 : W := mkw 0x20548a8d0ba30352 0x18040e0c038303c0

def z1062 : W := mkw 0x91a97170745c3c2d 0xf7fdf9f07c7f3f3f

def z1063 : W := mkw 0x08fe01be806fc8b6 0xaefe01ff807fccff

def z1064 : W := mkw 0x0001300000102800 0x7b4ffe00000fffc0

def z1065 : W := mkw 0xa054e8c86232320b 0xc7f5e9cc63f0303f

def z1066 : W := mkw 0x08ff11be806fc836 0xa6fe11ff807fcc3f

def z1067 : W := mkw 0x0affbdaa007aaa86 0xffffffff807fffc7

def z1068 : W := mkw 0xa054e8cc42b32313 0x96f5e9cc03f3033f

def z1069 : W := mkw 0x0000021589054030 0x7bce1e3fff8ffff8

def z1070 : W := mkw 0x2afe8dbe82efc3b6 0x9efe0fff83ffc3ff

def z1071 : W := mkw 0x08c001be804d4036 0x84c001ff807c003f

def z1072 : W := mkw 0x072b576359000000 0x03bfffffff800000

def z1073 : W := mkw 0x073fdfeb5b008080 0x0bbfffffff80c0c0

def z1074 : W := mkw 0x8000605064143429 0xc7f1e1f07c70303f

def z1075 : W := mkw 0xa256eccc62b3b39b 0xffffffcc63ffffff

def z1076 : W := mkw 0x93ab7570745cbcad 0xe7f9f1f07c7c3c3f

def z1077 : W := mkw 0xa656ecce62b3331b 0xd7f5e9cc63f3333f

def z1078 : W := mkw 0x08c001be80274036 0x84c001ff8073003f

def z1079 : W := mkw 0x08fe01be806fc036 0x86f401ff8073003f

def z1080 : W := mkw 0x0afe8dbe806fc2b6 0x86fe01ff807fc03f

def z1081 : W := mkw 0xa054e8cc62b33b9b 0xfff5e9cc63f33fff

def z1082 : W := mkw 0x073fdfeb5b000000 0x010ffe3fff800000

def z1083 : W := mkw 0x0701de415b000000 0x0181fe3fff800000

def z1084 : W := mkw 0x0e568e8f8ba3c152 0x18060e0f8383c3c0

def z1085 : W := mkw 0x8000e84062103009 0xc7f1e9c063f0303f

def z1086 : W := mkw 0x8701fe417b103009 0x4101fe007f803000

def z1087 : W := mkw 0x08fe01be80efc176 0x9efe01ff807fc3ff

def z1088 : W := mkw 0xa701fe417b903b89 0x7901fe007f803fc0

def z1089 : W := mkw 0x023fbc00007aaa80 0xffffffc0007fffff

def z1090 : W := mkw 0x91a97170745c3c2d 0xe7fff1fffc7c3c3f

def z1091 : W := mkw 0x8014e84460b33319 0xd7f5e9cc63f3333f

def z1092 : W := mkw 0x072bdf635b000000 0x038ffe3fff800000

def z1093 : W := mkw 0x0fbfdfeb5b488004 0x03bfffffff800000

def z1094 : W := mkw 0x01a97170505c2824 0xe7f9f1f07c7c3c3f

def z1095 : W := mkw 0x93a97570745c3cad 0xeff9f7f07c7c3cff

def z1096 : W := mkw 0xb1a9717074dc3f2d 0xf7f9f1f07c7c3f3f

def z1097 : W := mkw 0x0101524159000000 0x038ffe3fff800000

def z1098 : W := mkw 0x077fdfeb5b220002 0x87bffffffff00007

def z1099 : W := mkw 0x0000020529811118 0x7bce1e3fff8ffff8

def z1100 : W := mkw 0x073fdfeb5b000000 0x03ffffffff8fc000

def z1101 : W := mkw 0x09ff11be906fc036 0x86fe11ff9c7fc03f

def z1102 : W := mkw 0x0fff15be906fc036 0x86fe01ff807fc03f

def z1103 : W := mkw 0x910172417d103c09 0x6101fe007f803c00

def z1104 : W := mkw 0x023f9c00006a8000 0x7b7ffe00007fffc0

def z1105 : W := mkw 0x91a97170745c3c2d 0xfff9f1f07c7fffff

def z1106 : W := mkw 0x073fdfeb5b000280 0x1bbfffffff8003c0

def z1107 : W := mkw 0x24548a8f0ba30312 0x1004080f83830300

def z1108 : W := mkw 0x073fdfeb5b000000 0x01b1ffffff800000

def z1109 : W := mkw 0x91a97170745c3c2d 0xc7f1e1f07c70303f

def z1110 : W := mkw 0x19ff11be906fc836 0x86fe01ff807fc03f

def z1111 : W := mkw 0x000042ddef855578 0x008001ffff800038

def z1112 : W := mkw 0x93ab7570745c3c2d 0xe7fbf7f07c7c3c3f

def z1113 : W := mkw 0x0aab17338d4ccce4 0x280a16339c0cccc0

def z1114 : W := mkw 0xa04060cc62b3331b 0xd7f1e1cc63f3333f

def z1115 : W := mkw 0xa05460cc62b3311b 0xc7f5e1cc63f3303f

def z1116 : W := mkw 0xa040e84462b3331b 0xd7f1e9c063f3333f

def z1117 : W := mkw 0x073fdfeb5b000000 0x2bbfffffff8cccc0

def z1118 : W := mkw 0x00000215ad855578 0x790e1e3fff8fffc0

def z1119 : W := mkw 0x0054008c00230012 0x86fe01ff8073003f

def z1120 : W := mkw 0x958043ffff85557d 0x848001ffff80003f

def z1121 : W := mkw 0x91a97170745c3c2d 0xe5b1f1f07c703c3f

def z1122 : W := mkw 0x0514cbeb5b000000 0x03bfffffff800000

def z1123 : W := mkw 0x91a9717074dc3d6d 0xfff9f1f07c7c3fff

def z1124 : W := mkw 0x17a917311d4c0c24 0x200816301c0c0c00

def z1125 : W := mkw 0x087e01ae8023c012 0x86fe01ff8073c03f

def z1126 : W := mkw 0x06568e8f0b230012 0x00060e0f83830000

def z1127 : W := mkw 0x0dc043ffff85557e 0x848001ffff80003f

def z1128 : W := mkw 0x0000424149000000 0x03bfffffff800000

def z1129 : W := mkw 0x8000604460913119 0xc7f1e1cc63f0303f

def z1130 : W := mkw 0x023fbc00007aaa80 0x7877ee00007fffc0

def z1131 : W := mkw 0x00a80130004c0024 0x86fe01ff807c003f

def z1132 : W := mkw 0xaa56eccee2b3f39b 0xdff7efcfe3f3f3ff

def z1133 : W := mkw 0x07ab1733194c0024 0x000a16339c0c0000

def z1134 : W := mkw 0x073fdfeb5b220000 0x03fffffffff30000

def z1135 : W := mkw 0x8054e8cc6233301b 0xc7f5e9cc63f3303f

def z1136 : W := mkw 0x90806050645c3c2d 0xe7f9f1f07c7c3c3f

def z1137 : W := mkw 0x99c043fffd85557f 0x848001ffff80003f

def z1138 : W := mkw 0x8000604060903109 0xd7f1e9c063f0333f

def z1139 : W := mkw 0x0afe8dbe806fc036 0x86fe0fff807fc03f

def z1140 : W := mkw 0x073fdfeb5b228000 0x03bfffffff83c000

def z1141 : W := mkw 0x023fbc8a007aaa80 0x7b7ffe0f807fffc0

def z1142 : W := mkw 0x0a568e8f89a3c3d2 0x18060e0f8383c3c0

def z1143 : W := mkw 0x072b57eb5b000000 0x03bbf7ffff800000

def z1144 : W := mkw 0x80004255ed855579 0x848001ffff80003f

def z1145 : W := mkw 0xa054e8cc62b3331b 0xf7fdf9cc63ff3f3f

def z1146 : W := mkw 0x0217bc000032aa80 0x7b4ffe00000fffc0

def z1147 : W := mkw 0x2054a88c02b32312 0xd7f5e9cc03f3333f

def z1148 : W := mkw 0x00002014a4957ff8 0x78400000000ffff8

def z1149 : W := mkw 0xa854e8cce2b3f31b 0xd7f5e9cc63f3f33f

def z1150 : W := mkw 0x007e01be80274032 0x86fe01ff807fc03f

def z1151 : W := mkw 0x08fe01ba006e8026 0x86fe01ff807c003f

def z1152 : W := mkw 0x91817050745c3c2d 0xe7f1f1c07c7c3c3f

def z1153 : W := mkw 0xa054e8cc62b3331b 0xd7ffe9cc63fff33f

def z1154 : W := mkw 0x8000604060103009 0xc7f5e9cc63f0303f

def z1155 : W := mkw 0x80a86170645c342d 0xe7f9f1f07c7c3c3f

def z1156 : W := mkw 0x013fd9ea52000000 0x03bff9ffff800000

def z1157 : W := mkw 0x08c00215ad85557e 0xffce1e3fff8fffff

def z1158 : W := mkw 0x0029120109000000 0x03bffe3fff800000

def z1159 : W := mkw 0x00000215ad855578 0xfffe1fffffffffff

def z1160 : W := mkw 0x00a801ba004c0024 0x86f801ff807c003f

def z1161 : W := mkw 0x99a97172f45c7c2d 0xe7f9f1f3fc7c3c3f

def z1162 : W := mkw 0xa0002014a4957779 0x78400000000ffff8

def z1163 : W := mkw 0x0216ac00007aaa80 0x7b77ee00007fffc0

def z1164 : W := mkw 0x08d401be806fc036 0x86f401ff807fc03f

def z1165 : W := mkw 0x073fdfeb5b6a8880 0x2bffffffffffccc0

def z1166 : W := mkw 0x00a93130245c3c2c 0xe7f9f1f07c7c3c3f

def z1167 : W := mkw 0x918061707414342d 0x84b1e1f07c70003f

def z1168 : W := mkw 0x08ea01be806fc036 0x84ca01ff807fc03f

def z1169 : W := mkw 0xa014e8c862903309 0xd7f5e9cc63f0333f

def z1170 : W := mkw 0xb0c02014a4ff7f7f 0xfc400000007fffff

def z1171 : W := mkw 0x00a80134804d4034 0x86f801ff807c003f

def z1172 : W := mkw 0x073fdfeb5b6a8000 0x7bffffffffffffc0

def z1173 : W := mkw 0xa054e8cc66b3371b 0xf7f5f9cc7ff33f3f

def z1174 : W := mkw 0x023fbd20007aaa80 0x7bfffff0007fffc0

def z1175 : W := mkw 0x0aff9dbe806fc036 0x86ffe1ff807fc03f

def z1176 : W := mkw 0x0216ac000032a280 0x7b7ffe00007fffc0

def z1177 : W := mkw 0x053f53eb5b000000 0x03bff1ffff800000

def z1178 : W := mkw 0x023fbc88027aaa80 0x7b7ffe0c03ffffc0

def z1179 : W := mkw 0x00002201097aaa80 0x7bce1e3fffffffc0

def z1180 : W := mkw 0xa054e8cc62b3331b 0xfff5ffcc63f33fff

def z1181 : W := mkw 0x073fdfeb5b220200 0x13bfffffff830300

def z1182 : W := mkw 0x910172417d903d49 0x6101f0007f803c00

def z1183 : W := mkw 0x91a9716074583c0d 0xe7f1f1c07c703c3f

def z1184 : W := mkw 0xa054e8cc62b3331b 0xdff7efcc63f3f3ff

def z1185 : W := mkw 0x0717decb5b000000 0x038ffe3fff800000

def z1186 : W := mkw 0x08e801be804d4036 0x84b001ff8070003f

def z1187 : W := mkw 0x0500cbeb5b000000 0x0181e9ffff800000

def z1188 : W := mkw 0x000002112d041428 0x7bce1e3fff8ffff8

def z1189 : W := mkw 0x90800215ad85557d 0xffce1e3fff8fffff

def z1190 : W := mkw 0x91ab7170745cbc2d 0xe7fbf1f07c7cfc3f

def z1191 : W := mkw 0x08be0132806ec024 0x86fe01f3807fc03f

def z1192 : W := mkw 0x073fdfeb5b000000 0x02bfe1ffff800000

def z1193 : W := mkw 0x13ab17319d4ccce4 0x280a16339c0cccc0

def z1194 : W := mkw 0xa054e8cc42332213 0x87f5e9cc63f3003f

def z1195 : W := mkw 0x023fbc00007aaa80 0x787bf600007fffc0

def z1196 : W := mkw 0x0701dfeb5b000000 0x038fffffff800000

def z1197 : W := mkw 0xa054e8cce2b3731b 0xd7f7e9cfe3f3f33f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z4,z9,z5,z6]),(0,[z0,z10,z1,z2,z4,z5,z6]),(0,[z0,z11,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z12,z6])],[(0,[z0,z1,z13,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z14]),(0,[z0,z1,z15,z2,z4,z5,z6])],[(0,[z0,z1,z16,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z17]),(1,[z1,z2,z18,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z19,z6]),(0,[z0,z1,z2,z20,z4,z5,z21])],[(0,[z0,z22,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z23,z5,z6]),(0,[z0,z1,z2,z4,z24,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z25])],[(1,[z0,z1,z2,z26,z5,z6]),(0,[z0,z27,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z28,z4,z5,z6]),(0,[z0,z1,z2,z4,z29,z5,z6]),(0,[z0,z1,z2,z4,z5,z30,z6]),(0,[z0,z22,z1,z4,z5,z6,z31]),(0,[z0,z1,z32,z4,z5,z33,z6]),(0,[z0,z1,z2,z4,z34,z5,z6]),(0,[z0,z1,z2,z4,z35,z5,z6]),(0,[z36,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z37,z4,z5,z6])],[(0,[z38,z39,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z40,z6]),(0,[z7,z0,z1,z2,z5,z41,z6]),(1,[z42,z1,z2,z8,z5,z6]),(0,[z0,z43,z1,z44,z4,z5,z6]),(1,[z0,z1,z45,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z46])]],
   [[(0,[z47,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z48,z2,z4,z5,z6]),(0,[z0,z1,z2,z49,z4,z5,z6])],[(0,[z0,z1,z50,z2,z4,z5,z6]),(0,[z0,z1,z2,z51,z4,z5,z6]),(0,[z0,z1,z2,z5,z52,z41,z6]),(0,[z0,z1,z53,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z54,z55,z6]),(1,[z0,z56,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z5,z57,z6]),(0,[z0,z58,z1,z2,z4,z5,z59])],[(0,[z60,z1,z2,z61,z4,z5,z6]),(0,[z0,z1,z44,z2,z4,z5,z6]),(0,[z0,z62,z1,z2,z4,z5,z6]),(0,[z0,z1,z63,z2,z4,z5,z6])],[],[(0,[z0,z64,z1,z2,z4,z5,z6]),(0,[z65,z0,z1,z2,z4,z5,z6]),(0,[z42,z0,z1,z2,z4,z5,z6]),(0,[z0,z66,z1,z2,z5,z6,z67])],[(0,[z0,z68,z1,z2,z4,z5,z6])]],
   [[(0,[z47,z0,z1,z4,z69,z5,z6]),(0,[z0,z1,z2,z70,z4,z5,z6]),(0,[z0,z1,z2,z4,z71,z5,z6]),(0,[z0,z72,z1,z2,z73,z5,z6]),(1,[z0,z74,z2,z4,z55,z6]),(0,[z0,z1,z2,z75,z4,z5,z6]),(0,[z0,z76,z1,z2,z4,z5,z77])],[(0,[z78,z0,z1,z2,z4,z5,z6]),(0,[z79,z0,z1,z2,z4,z5,z6]),(0,[z0,z80,z1,z2,z4,z5,z6]),(0,[z0,z81,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z82]),(0,[z0,z83,z1,z2,z4,z5,z6])],[(0,[z60,z0,z1,z61,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z84,z6]),(0,[z0,z1,z2,z4,z85,z5,z6]),(0,[z0,z1,z2,z4,z86,z5,z87])],[(0,[z38,z0,z58,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z88,z5,z6]),(0,[z0,z89,z1,z2,z4,z5,z6]),(0,[z0,z76,z1,z2,z90,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z91]),(0,[z42,z0,z72,z1,z2,z5,z6]),(0,[z0,z1,z13,z8,z4,z5,z6]),(0,[z0,z92,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z93,z5,z6]),(0,[z0,z1,z44,z4,z69,z5,z6]),(0,[z0,z94,z1,z2,z4,z95,z6])],[(0,[z38,z0,z1,z2,z4,z5,z6]),(0,[z0,z96,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z97]),(0,[z0,z1,z2,z4,z98,z5,z99]),(0,[z0,z100,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z101,z4,z5,z6]),(0,[z0,z1,z4,z5,z33,z6,z67]),(0,[z0,z1,z2,z4,z102,z5,z6])],[(0,[z0,z1,z2,z4,z103,z5,z6]),(0,[z0,z1,z2,z4,z104,z5,z6]),(0,[z0,z105,z1,z2,z4,z5,z6]),(0,[z0,z106,z1,z2,z4,z5,z6])],[(0,[z107,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z108,z32,z4,z5,z6]),(0,[z109,z0,z1,z2,z4,z5,z31]),(0,[z0,z110,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z111,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z112]),(0,[z0,z1,z2,z4,z5,z6,z113]),(0,[z0,z1,z2,z4,z5,z114,z6])]],
   [[(0,[z38,z1,z108,z2,z4,z5,z6]),(0,[z47,z0,z43,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z115]),(0,[z116,z0,z1,z2,z4,z104,z6])],[(0,[z0,z1,z117,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z118,z6]),(0,[z0,z119,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z77])],[(0,[z120,z0,z1,z2,z4,z5,z6]),(0,[z42,z1,z2,z8,z4,z5,z6]),(0,[z0,z121,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z122]),(0,[z0,z1,z2,z4,z123,z5,z6]),(0,[z0,z1,z2,z124,z4,z5,z6])],[(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z125,z6,z31]),(0,[z0,z1,z2,z4,z5,z6,z126]),(0,[z0,z1,z127,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z128])],[(0,[z0,z1,z2,z4,z5,z6,z129]),(0,[z0,z1,z2,z130,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z99,z131])],[(0,[z0,z1,z2,z4,z5,z6,z31]),(0,[z0,z44,z2,z32,z4,z5,z6]),(0,[z0,z1,z132,z2,z4,z5,z6]),(0,[z0,z133,z1,z2,z134,z5,z6]),(0,[z0,z81,z1,z2,z4,z69,z6]),(0,[z0,z81,z1,z2,z4,z135,z6])],[(1,[z0,z1,z136,z4,z5,z6]),(0,[z0,z1,z137,z2,z4,z5,z6])],[(1,[z0,z138,z1,z4,z5,z6]),(1,[z139,z1,z2,z4,z5,z6]),(0,[z0,z140,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z141])]],
   [[(0,[z142,z0,z1,z2,z4,z5,z6]),(0,[z0,z143,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z144,z4,z5,z6]),(1,[z0,z1,z145,z4,z5,z6]),(0,[z0,z1,z2,z146,z4,z5,z6])],[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z0,z147,z1,z2,z4,z5,z6])],[(0,[z39,z148,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z149,z4,z5,z6]),(0,[z47,z0,z1,z150,z4,z5,z6]),(0,[z1,z2,z8,z4,z151,z5,z6]),(0,[z0,z56,z1,z2,z5,z54,z6]),(1,[z0,z1,z2,z4,z152,z6]),(0,[z0,z153,z1,z2,z4,z154,z5]),(0,[z0,z1,z155,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z156,z5,z6])],[(0,[z0,z1,z2,z4,z157,z5,z6]),(0,[z47,z0,z81,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z158,z6]),(0,[z0,z1,z2,z159,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z160,z6])],[(0,[z0,z161,z1,z2,z4,z5,z6]),(0,[z162,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z152,z5,z6]),(1,[z0,z1,z63,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z163,z6]),(0,[z0,z153,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z164]),(0,[z0,z1,z44,z150,z4,z5,z6]),(0,[z0,z1,z2,z165,z4,z5,z6]),(0,[z0,z1,z2,z4,z166,z5,z6]),(0,[z0,z76,z1,z2,z4,z5,z41])],[(0,[z0,z1,z2,z4,z90,z5,z6]),(0,[z0,z80,z2,z73,z4,z5,z6]),(0,[z167,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z168,z4,z5,z6]),(1,[z0,z1,z2,z4,z86,z169])]],
   [[(0,[z0,z1,z170,z2,z4,z5,z6]),(0,[z0,z1,z2,z171,z4,z5,z6]),(0,[z0,z1,z172,z2,z4,z5,z6]),(0,[z0,z173,z1,z2,z4,z154,z6]),(0,[z0,z1,z174,z2,z4,z5,z6]),(0,[z0,z43,z1,z4,z5,z6,z67]),(0,[z0,z1,z2,z4,z5,z6,z175]),(0,[z0,z176,z1,z2,z4,z5,z6])],[(0,[z177,z0,z1,z2,z4,z5,z6]),(1,[z0,z178,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z179]),(0,[z180,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z181]),(0,[z0,z182,z1,z2,z4,z5,z6]),(0,[z0,z133,z1,z2,z4,z5,z6]),(0,[z183,z0,z1,z2,z4,z5,z6]),(0,[z184,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z185,z4,z5,z6]),(0,[z0,z1,z2,z4,z186,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z187]),(0,[z0,z1,z2,z4,z188,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z189])],[(0,[z0,z1,z2,z73,z8,z5,z6]),(0,[z116,z0,z1,z2,z4,z169,z6]),(0,[z190,z0,z1,z2,z4,z5,z6]),(0,[z0,z191,z1,z44,z4,z5,z6]),(0,[z0,z11,z1,z2,z90,z5,z6]),(0,[z0,z1,z2,z4,z192,z5,z6])],[(0,[z0,z1,z2,z8,z4,z5,z6]),(0,[z0,z11,z2,z4,z90,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z193]),(0,[z0,z1,z2,z4,z194,z5,z6])],[(0,[z109,z0,z1,z2,z4,z86,z5]),(0,[z0,z1,z2,z4,z195,z5,z6])],[(1,[z0,z1,z2,z196,z5,z6]),(0,[z0,z1,z2,z4,z197,z5,z6]),(0,[z0,z1,z2,z198,z4,z5,z6]),(0,[z0,z43,z1,z2,z4,z5,z6])]],
   [[(0,[z39,z0,z2,z4,z95,z5,z6]),(0,[z0,z199,z2,z61,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z200]),(0,[z201,z0,z1,z2,z4,z5,z6]),(0,[z0,z43,z1,z2,z4,z86,z5])],[(1,[z0,z1,z2,z4,z5,z202]),(0,[z0,z203,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z204]),(0,[z0,z1,z2,z4,z86,z5,z77])],[(0,[z0,z205,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z206,z4,z5,z6]),(0,[z0,z1,z2,z4,z86,z169,z5])],[(0,[z0,z1,z2,z4,z5,z54,z6]),(0,[z0,z1,z2,z4,z95,z54,z6]),(0,[z0,z1,z2,z207,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z0,z1,z2,z4,z5,z6,z208]),(0,[z0,z1,z2,z73,z5,z41,z6]),(1,[z0,z1,z2,z4,z209,z6]),(1,[z0,z1,z2,z4,z210,z5]),(0,[z0,z1,z2,z4,z5,z211,z6]),(0,[z0,z212,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z213,z6]),(0,[z0,z1,z2,z4,z5,z6,z214]),(0,[z0,z1,z2,z4,z5,z6,z215]),(0,[z0,z1,z2,z216,z4,z5,z6])],[(0,[z7,z1,z2,z4,z151,z5,z6]),(0,[z0,z133,z1,z165,z4,z5,z6]),(0,[z0,z1,z2,z4,z210,z154,z5])],[(1,[z0,z217,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z218,z6]),(1,[z0,z1,z2,z4,z219,z6])],[(0,[z0,z1,z220,z2,z4,z5,z6]),(1,[z0,z2,z4,z221,z5,z6]),(0,[z0,z11,z80,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z222,z6]),(0,[z0,z1,z2,z4,z5,z223,z6]),(0,[z0,z224,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z225,z6])]],
   [[(0,[z60,z0,z226,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z227,z6]),(0,[z0,z1,z2,z4,z5,z228,z6]),(0,[z0,z229,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z230,z5,z6])],[(0,[z139,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z86,z98,z6])],[(0,[z0,z1,z2,z4,z231,z5,z6]),(0,[z0,z232,z1,z2,z4,z5,z6]),(0,[z0,z1,z145,z2,z4,z5,z6]),(0,[z0,z1,z2,z90,z233,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z234]),(0,[z0,z235,z76,z1,z2,z5,z6])],[(0,[z0,z1,z236,z2,z4,z5,z6]),(0,[z0,z235,z178,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z237,z5,z6]),(0,[z0,z1,z2,z238,z86,z5,z6])],[(0,[z0,z1,z2,z239,z233,z5,z6]),(0,[z240,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z241,z6]),(0,[z0,z1,z242,z2,z4,z5,z6]),(0,[z0,z80,z1,z2,z90,z5,z6]),(0,[z0,z243,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z244,z5]),(0,[z0,z245,z1,z2,z4,z5,z6])],[(0,[z0,z1,z246,z2,z4,z5,z6]),(0,[z0,z247,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z21]),(0,[z0,z1,z2,z20,z4,z233,z6])],[(0,[z0,z1,z2,z4,z5,z248,z6]),(0,[z0,z1,z2,z4,z249,z5,z6]),(0,[z0,z250,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z251,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z252,z5,z6])],[(0,[z0,z1,z2,z4,z253,z5,z6]),(0,[z0,z1,z2,z101,z90,z5,z6]),(0,[z0,z43,z76,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z254])],[(0,[z38,z0,z2,z4,z90,z5,z6]),(0,[z0,z1,z2,z4,z255,z5,z6]),(0,[z256,z0,z1,z2,z4,z5,z6]),(0,[z257,z0,z1,z2,z4,z5,z6]),(0,[z0,z68,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z4,z258,z5,z6]),(0,[z0,z226,z1,z2,z196,z5,z6]),(0,[z0,z1,z2,z4,z5,z259,z6]),(0,[z0,z81,z1,z2,z4,z98,z6]),(0,[z0,z1,z2,z4,z5,z260,z6]),(0,[z0,z1,z261,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z5,z262]),(0,[z0,z1,z2,z4,z263,z5,z6]),(0,[z0,z74,z94,z2,z4,z5,z6])],[(0,[z0,z94,z1,z2,z4,z5,z6]),(0,[z0,z1,z264,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z169,z5,z6]),(1,[z0,z1,z2,z265,z5,z6])],[(0,[z0,z266,z1,z2,z4,z5,z6]),(0,[z47,z0,z1,z4,z5,z33,z6]),(0,[z0,z267,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z268]),(0,[z0,z1,z2,z4,z269,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z270]),(0,[z0,z235,z1,z2,z233,z5,z6])],[(0,[z0,z271,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z272,z4,z5,z6]),(1,[z0,z1,z2,z238,z5,z6])],[(0,[z0,z273,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z274,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z275,z6]),(0,[z0,z1,z276,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z86,z5,z41])]],
   [[(1,[z0,z1,z2,z4,z277,z6]),(0,[z278,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z279,z5,z6]),(0,[z0,z1,z2,z4,z5,z280,z6]),(0,[z281,z0,z1,z2,z4,z5,z6]),(0,[z0,z76,z1,z2,z5,z6,z77])],[(0,[z0,z1,z44,z4,z5,z33,z6]),(0,[z0,z1,z2,z4,z5,z282,z6])],[(0,[z0,z1,z2,z4,z283,z5,z6]),(0,[z0,z1,z2,z4,z284,z5,z6]),(0,[z285,z0,z1,z2,z4,z169,z6]),(0,[z0,z1,z2,z4,z286,z5,z6]),(0,[z0,z1,z287,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z288,z5,z6]),(0,[z0,z1,z289,z2,z4,z5,z6])],[(1,[z109,z1,z2,z4,z5,z131]),(0,[z0,z1,z290,z2,z4,z69,z6]),(0,[z0,z1,z2,z4,z98,z5,z41]),(0,[z0,z1,z2,z4,z86,z5,z6])],[(0,[z38,z0,z80,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z291,z6]),(0,[z292,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z99,z6])],[(0,[z0,z1,z2,z4,z5,z5,z6]),(0,[z0,z92,z2,z4,z5,z54,z6]),(0,[z0,z72,z1,z2,z5,z52,z6])],[(0,[z0,z293,z1,z294,z4,z5,z6]),(0,[z0,z295,z1,z2,z4,z5,z6]),(0,[z0,z296,z1,z2,z4,z5,z6]),(0,[z0,z297,z1,z2,z4,z5,z6]),(1,[z0,z1,z298,z4,z5,z6]),(0,[z0,z133,z1,z2,z4,z5,z59])],[(0,[z0,z81,z1,z4,z5,z135,z6]),(0,[z0,z1,z2,z4,z98,z5,z6])]],
   [[(0,[z60,z0,z1,z108,z4,z5,z6]),(0,[z0,z299,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z269,z5,z54,z6]),(0,[z0,z1,z2,z4,z300,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z301]),(0,[z0,z302,z1,z2,z4,z5,z6]),(0,[z0,z303,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z304,z6]),(0,[z0,z1,z2,z32,z4,z5,z6]),(0,[z305,z0,z1,z2,z4,z5,z6]),(0,[z0,z94,z1,z2,z306,z5,z6]),(0,[z0,z1,z2,z4,z5,z307,z6]),(0,[z0,z1,z2,z308,z4,z5,z6]),(0,[z0,z1,z2,z4,z309,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z310]),(1,[z0,z76,z1,z2,z5,z77]),(0,[z0,z1,z2,z4,z311,z5,z6])],[(0,[z312,z0,z1,z2,z4,z5,z6])],[(0,[z0,z313,z1,z2,z4,z5,z6]),(0,[z0,z314,z1,z2,z4,z5,z6]),(0,[z0,z315,z2,z4,z5,z6,z31]),(0,[z0,z43,z1,z2,z4,z5,z67]),(0,[z0,z72,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z316,z5,z6]),(0,[z317,z0,z1,z2,z4,z5,z6]),(0,[z0,z191,z1,z2,z4,z5,z6])],[(0,[z39,z0,z58,z2,z4,z5,z6]),(0,[z0,z318,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z319,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z320]),(0,[z0,z321,z1,z2,z4,z5,z6])],[(0,[z47,z0,z226,z1,z4,z5,z6]),(0,[z0,z322,z1,z2,z4,z5,z6]),(0,[z0,z323,z1,z2,z4,z5,z6]),(0,[z0,z81,z1,z290,z4,z5,z6]),(0,[z0,z324,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z325,z6]),(0,[z0,z226,z2,z32,z4,z5,z6]),(0,[z0,z1,z2,z326,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z59]),(0,[z0,z1,z2,z4,z5,z6,z67])]],
   [[(0,[z148,z1,z294,z2,z4,z5,z6]),(0,[z327,z0,z1,z2,z4,z98,z5]),(0,[z0,z328,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z329,z6]),(0,[z0,z1,z2,z4,z330,z5,z135]),(0,[z0,z1,z2,z4,z5,z33,z6]),(1,[z0,z72,z1,z2,z52,z6]),(0,[z0,z1,z331,z2,z4,z5,z6])],[(0,[z0,z1,z2,z8,z90,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z332]),(0,[z0,z1,z2,z4,z5,z135,z6]),(0,[z0,z1,z2,z4,z5,z333,z6]),(0,[z0,z1,z2,z4,z98,z5,z87])],[(0,[z0,z138,z1,z294,z4,z5,z6]),(0,[z0,z74,z1,z2,z4,z95,z6])],[(0,[z7,z0,z1,z2,z151,z5,z6]),(0,[z334,z0,z1,z2,z4,z5,z6]),(1,[z0,z80,z2,z73,z5,z6]),(0,[z0,z1,z335,z2,z4,z5,z6]),(0,[z336,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z309,z6,z67]),(0,[z0,z1,z2,z4,z337,z5,z6])],[(0,[z0,z1,z2,z90,z154,z5,z6]),(0,[z0,z1,z2,z4,z5,z338,z6])],[(0,[z0,z1,z2,z4,z339,z5,z6]),(0,[z1,z2,z4,z104,z5,z54,z6]),(0,[z340,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z282,z135,z6]),(0,[z0,z1,z2,z20,z4,z52,z6]),(1,[z0,z1,z2,z4,z5,z114])],[(0,[z341,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z20,z5,z41,z6])],[(0,[z0,z94,z1,z2,z4,z5,z280]),(0,[z0,z1,z2,z4,z5,z6,z342])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z343]),(0,[z0,z1,z2,z344,z4,z5,z6])],[(0,[z0,z1,z345,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z346,z6]),(0,[z0,z76,z1,z2,z73,z5,z6]),(0,[z0,z94,z1,z2,z4,z5,z301]),(0,[z0,z76,z1,z2,z20,z5,z6]),(0,[z0,z1,z2,z4,z5,z41,z6])],[(1,[z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z347,z2,z4,z5,z6]),(1,[z0,z199,z2,z4,z5,z6]),(0,[z7,z0,z76,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z348,z6])],[(0,[z349,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z350,z6]),(0,[z0,z1,z2,z4,z351,z5,z6]),(0,[z0,z1,z2,z4,z352,z5,z6]),(0,[z0,z1,z353,z2,z4,z5,z6]),(0,[z0,z1,z2,z354,z4,z5,z6])],[(0,[z1,z108,z2,z61,z4,z5,z6])],[(0,[z0,z43,z1,z32,z4,z5,z6])],[(0,[z0,z74,z1,z2,z4,z55,z6]),(0,[z0,z1,z355,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z69,z5,z6]),(0,[z0,z1,z2,z4,z356,z5,z6]),(0,[z0,z1,z2,z4,z357,z5,z6])],[(0,[z358,z0,z1,z2,z4,z5,z6]),(0,[z39,z0,z74,z2,z4,z5,z6]),(0,[z0,z359,z1,z2,z4,z5,z6]),(0,[z360,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z285,z116,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z361,z6])],[(0,[z0,z1,z2,z4,z5,z362,z6])],[(0,[z38,z0,z44,z2,z4,z5,z6]),(0,[z0,z1,z363,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z364,z5,z6]),(1,[z0,z1,z2,z20,z233,z6]),(0,[z0,z1,z2,z4,z365,z5,z6])],[(0,[z0,z1,z2,z4,z366,z5,z6]),(0,[z0,z1,z2,z4,z367,z5,z6]),(0,[z0,z76,z1,z150,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z368,z6]),(0,[z0,z1,z2,z4,z5,z369,z6]),(0,[z0,z72,z1,z2,z239,z5,z6])],[(0,[z0,z370,z1,z2,z4,z5,z6]),(0,[z0,z43,z1,z2,z4,z5,z33]),(0,[z0,z371,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z239,z4,z372,z6]),(0,[z0,z1,z2,z239,z4,z5,z41])],[(1,[z0,z1,z373,z4,z5,z6]),(0,[z7,z0,z1,z2,z233,z5,z6]),(0,[z0,z1,z2,z374,z4,z5,z6]),(0,[z42,z0,z1,z2,z8,z5,z6]),(0,[z0,z375,z1,z2,z4,z5,z6]),(0,[z0,z376,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z377,z6]),(0,[z378,z0,z1,z2,z4,z5,z6]),(0,[z379,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z380,z5,z6])],[(0,[z0,z1,z2,z4,z381,z5,z6]),(0,[z0,z1,z2,z4,z382,z5,z6]),(0,[z0,z1,z289,z2,z4,z5,z67])],[(0,[z0,z58,z133,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z86,z5,z59])]],
   [[(0,[z0,z1,z2,z4,z383,z5,z6]),(0,[z0,z1,z290,z2,z4,z98,z6]),(0,[z0,z1,z2,z239,z4,z5,z6]),(0,[z0,z1,z2,z86,z265,z5,z6])],[(0,[z0,z1,z2,z196,z4,z5,z6]),(0,[z0,z1,z2,z384,z4,z5,z6])],[(0,[z60,z148,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z385,z4,z5,z6]),(0,[z0,z386,z1,z2,z4,z5,z6]),(0,[z0,z1,z150,z101,z4,z5,z6]),(0,[z0,z1,z2,z233,z5,z52,z6])],[(0,[z47,z0,z1,z61,z4,z5,z6]),(0,[z387,z0,z1,z2,z4,z5,z6]),(1,[z0,z191,z44,z4,z5,z6]),(0,[z0,z1,z2,z4,z98,z5,z59])],[(0,[z42,z0,z1,z2,z5,z41,z6]),(1,[z0,z22,z1,z4,z5,z6]),(1,[z0,z1,z2,z306,z5,z6])],[(1,[z0,z226,z32,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z388,z6]),(0,[z0,z1,z389,z2,z4,z5,z6])],[(0,[z390,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z391,z6]),(0,[z0,z11,z1,z145,z4,z5,z6])],[(0,[z0,z1,z44,z61,z4,z5,z6]),(0,[z0,z392,z1,z2,z4,z5,z6]),(0,[z0,z393,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z394,z5,z6]),(0,[z0,z1,z150,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z395,z5,z6]),(0,[z0,z1,z2,z4,z98,z5,z77])],[(0,[z0,z1,z396,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z99,z31]),(0,[z0,z1,z178,z2,z4,z5,z6]),(0,[z0,z235,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z397])],[(0,[z0,z1,z2,z18,z4,z5,z6]),(0,[z0,z11,z1,z2,z73,z5,z6]),(1,[z0,z235,z1,z154,z5,z6]),(0,[z0,z81,z1,z2,z20,z4,z6])],[(0,[z39,z0,z294,z2,z4,z5,z6]),(1,[z116,z1,z2,z4,z104,z6]),(0,[z0,z1,z2,z4,z95,z104,z6]),(0,[z0,z1,z2,z4,z210,z5,z6]),(0,[z0,z76,z1,z289,z2,z4,z5]),(0,[z0,z1,z2,z4,z398,z5,z6])],[(1,[z0,z1,z2,z71,z5,z6])],[(0,[z109,z0,z1,z2,z4,z98,z5]),(1,[z0,z1,z2,z206,z5,z6]),(0,[z0,z1,z2,z4,z5,z399,z6])],[(0,[z0,z400,z1,z2,z4,z5,z6]),(1,[z0,z2,z4,z401,z5,z6]),(1,[z0,z92,z2,z4,z5,z6])],[(0,[z402,z0,z1,z2,z4,z5,z6]),(0,[z403,z0,z1,z2,z4,z5,z6]),(0,[z0,z72,z1,z2,z90,z5,z6]),(0,[z0,z1,z2,z4,z404,z5,z6]),(0,[z0,z1,z405,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z406,z5,z6]),(0,[z0,z1,z2,z4,z5,z407,z6]),(0,[z0,z408,z1,z2,z4,z5,z6]),(0,[z0,z409,z1,z2,z4,z5,z6])],[(0,[z0,z191,z2,z4,z90,z5,z6]),(0,[z410,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z411,z5,z6])],[(0,[z0,z1,z412,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z280]),(0,[z0,z1,z290,z2,z4,z5,z6])],[(0,[z413,z0,z1,z2,z4,z5,z6]),(0,[z0,z414,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z415,z6]),(0,[z0,z1,z2,z4,z5,z416,z6]),(0,[z0,z1,z2,z4,z5,z417,z6]),(0,[z0,z1,z2,z4,z5,z6,z418]),(0,[z0,z419,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z420,z5,z6])],[(0,[z0,z1,z421,z2,z4,z5,z6]),(0,[z0,z1,z422,z2,z4,z5,z6]),(0,[z0,z1,z2,z423,z4,z5,z6]),(0,[z424,z0,z1,z2,z4,z5,z6]),(0,[z425,z0,z1,z2,z4,z5,z6]),(0,[z0,z426,z1,z2,z4,z5,z6]),(0,[z0,z427,z1,z2,z4,z5,z6]),(0,[z428,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z61,z4,z5,z6]),(0,[z0,z1,z2,z429,z4,z5,z6]),(0,[z0,z1,z2,z4,z430,z5,z6]),(0,[z0,z431,z1,z2,z4,z5,z6]),(0,[z0,z432,z1,z2,z4,z5,z6]),(1,[z0,z433,z2,z4,z5,z6]),(0,[z434,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z73,z151,z5,z6]),(0,[z0,z1,z2,z4,z221,z5,z6]),(0,[z0,z58,z2,z4,z5,z6,z59]),(0,[z0,z1,z150,z2,z233,z5,z6]),(0,[z0,z1,z435,z2,z4,z5,z6]),(0,[z0,z1,z289,z4,z5,z33,z6]),(0,[z0,z1,z2,z4,z5,z6,z436])]],
   [[(0,[z437,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z438,z5,z6]),(0,[z0,z439,z1,z2,z4,z5,z6])],[(0,[z0,z440,z1,z2,z4,z5,z6])],[(0,[z0,z1,z8,z4,z441,z5,z6]),(0,[z0,z1,z2,z4,z5,z125,z6]),(0,[z0,z81,z1,z32,z4,z5,z6]),(0,[z0,z442,z1,z2,z4,z5,z6]),(0,[z0,z235,z1,z4,z154,z5,z6]),(0,[z0,z1,z290,z4,z69,z5,z6]),(0,[z0,z1,z2,z4,z5,z443,z6]),(0,[z0,z1,z2,z4,z169,z233,z6])],[(0,[z0,z1,z2,z444,z4,z5,z6]),(0,[z0,z191,z80,z2,z4,z5,z6]),(0,[z0,z80,z1,z2,z73,z5,z6]),(0,[z0,z433,z1,z2,z4,z5,z6]),(0,[z445,z0,z1,z2,z4,z5,z6]),(0,[z0,z446,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z447,z6]),(0,[z42,z0,z76,z1,z2,z5,z6]),(0,[z448,z0,z1,z2,z4,z5,z6])],[(0,[z116,z0,z1,z2,z4,z54,z6]),(0,[z0,z1,z2,z4,z449,z6,z31]),(0,[z0,z1,z450,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z86,z169,z6])],[(0,[z451,z0,z1,z2,z4,z5,z6]),(0,[z39,z0,z80,z2,z4,z5,z6]),(0,[z0,z1,z2,z452,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z453,z6]),(0,[z0,z217,z1,z4,z5,z54,z6]),(0,[z0,z1,z2,z4,z5,z31,z59]),(0,[z0,z1,z2,z4,z5,z6,z454]),(0,[z0,z455,z1,z2,z4,z5,z6]),(0,[z0,z1,z290,z2,z4,z135,z6]),(0,[z0,z1,z289,z2,z4,z86,z5])],[(0,[z0,z1,z456,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z457,z6]),(0,[z458,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z101,z73,z5,z6])]],
   [[(0,[z0,z459,z1,z2,z4,z5,z6]),(0,[z0,z1,z460,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z95,z5,z6]),(1,[z0,z153,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z461,z6])],[(0,[z0,z1,z2,z462,z4,z5,z6]),(1,[z0,z1,z4,z269,z5,z6]),(0,[z0,z1,z2,z90,z5,z41,z6]),(0,[z0,z1,z2,z4,z463,z5,z6]),(0,[z0,z1,z2,z4,z5,z464,z6]),(0,[z0,z1,z150,z2,z101,z5,z6])],[(0,[z0,z465,z1,z2,z4,z5,z6]),(0,[z0,z235,z1,z2,z101,z5,z6])],[(0,[z0,z1,z2,z4,z277,z5,z6]),(0,[z0,z1,z2,z4,z441,z5,z6]),(0,[z0,z235,z1,z150,z4,z5,z6])],[(1,[z0,z293,z1,z4,z5,z6]),(0,[z60,z0,z191,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z466]),(0,[z0,z1,z2,z4,z404,z154,z6]),(0,[z0,z467,z1,z2,z4,z5,z6]),(0,[z0,z1,z468,z2,z4,z5,z6])],[(0,[z0,z1,z469,z2,z4,z5,z6]),(0,[z327,z0,z1,z2,z4,z5,z131]),(0,[z0,z226,z1,z44,z4,z5,z6]),(0,[z470,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z404,z6]),(0,[z0,z1,z2,z4,z471,z5,z6]),(0,[z0,z1,z2,z4,z98,z233,z6]),(0,[z0,z1,z2,z4,z265,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z472]),(0,[z327,z109,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z473,z4,z5,z6]),(0,[z0,z1,z474,z2,z4,z5,z6]),(0,[z0,z1,z2,z475,z4,z5,z6]),(0,[z0,z81,z1,z2,z4,z169,z6]),(0,[z0,z229,z1,z2,z5,z135,z6])],[(0,[z0,z1,z32,z4,z154,z5,z6])]],
   [[(0,[z0,z1,z2,z476,z4,z5,z6]),(0,[z0,z1,z2,z4,z477,z5,z6]),(0,[z478,z0,z1,z2,z4,z5,z6]),(0,[z0,z235,z433,z2,z4,z5,z6]),(0,[z0,z479,z1,z2,z4,z5,z6]),(0,[z0,z43,z1,z2,z239,z4,z5]),(0,[z0,z1,z2,z4,z5,z480,z6])],[(0,[z1,z2,z4,z5,z131,z6,z31]),(0,[z0,z1,z2,z73,z233,z5,z6]),(0,[z0,z1,z2,z481,z4,z5,z6]),(0,[z0,z72,z1,z2,z4,z233,z6]),(0,[z0,z1,z2,z239,z4,z5,z77])],[(0,[z39,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z26,z5,z6]),(0,[z0,z50,z2,z61,z4,z5,z6]),(0,[z0,z1,z2,z4,z482,z5,z6]),(0,[z0,z1,z2,z4,z5,z483,z6]),(0,[z0,z484,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z169,z55,z6]),(1,[z0,z1,z150,z101,z5,z6]),(0,[z0,z1,z2,z4,z5,z485,z6])],[(0,[z0,z1,z2,z4,z5,z262,z6]),(0,[z0,z486,z1,z2,z4,z5,z6]),(0,[z0,z1,z487,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z488,z6]),(0,[z0,z1,z2,z4,z330,z5,z6])],[(0,[z38,z0,z148,z2,z4,z5,z6]),(0,[z0,z1,z489,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z490,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z491]),(0,[z0,z1,z2,z169,z192,z5,z6])],[(1,[z0,z1,z13,z4,z5,z6]),(0,[z0,z1,z492,z2,z4,z5,z6]),(1,[z0,z1,z2,z134,z5,z6])],[(0,[z493,z0,z1,z2,z4,z5,z6]),(0,[z494,z0,z1,z2,z4,z5,z6])],[(0,[z7,z42,z1,z2,z4,z5,z6]),(1,[z7,z1,z2,z151,z5,z6]),(0,[z0,z1,z2,z495,z4,z5,z6]),(0,[z0,z94,z1,z2,z481,z5,z6]),(0,[z0,z1,z2,z4,z496,z5,z6]),(0,[z0,z1,z2,z4,z497,z5,z6]),(0,[z0,z1,z2,z4,z5,z498,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z499]),(0,[z0,z1,z2,z4,z500,z5,z6])],[(0,[z148,z1,z108,z2,z4,z5,z6]),(0,[z7,z0,z1,z2,z4,z5,z6]),(0,[z501,z0,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z98,z87])],[(0,[z0,z2,z4,z5,z84,z6,z31]),(0,[z0,z1,z2,z4,z5,z502,z6])],[(0,[z0,z199,z1,z2,z4,z5,z6]),(0,[z0,z503,z1,z2,z4,z5,z6]),(0,[z0,z11,z1,z298,z4,z5,z6]),(0,[z0,z133,z1,z63,z4,z5,z6]),(0,[z0,z1,z504,z2,z4,z5,z6]),(0,[z0,z505,z1,z2,z4,z5,z6])],[(0,[z0,z506,z1,z2,z4,z5,z6]),(0,[z0,z94,z1,z335,z4,z5,z6])],[(0,[z0,z191,z226,z2,z4,z5,z6]),(0,[z0,z507,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z508,z5,z6]),(1,[z0,z1,z2,z4,z372,z6])],[(0,[z60,z0,z1,z2,z4,z5,z6]),(0,[z0,z509,z1,z2,z4,z5,z6]),(0,[z0,z510,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z511,z4,z5,z6]),(0,[z0,z1,z2,z512,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z513,z4,z5,z6]),(0,[z0,z1,z2,z4,z514,z5,z6]),(0,[z0,z1,z2,z4,z515,z5,z6]),(0,[z0,z1,z290,z2,z20,z4,z6])],[(0,[z0,z148,z1,z2,z4,z5,z6]),(0,[z516,z0,z1,z2,z4,z5,z6]),(0,[z0,z191,z44,z2,z4,z5,z6]),(0,[z0,z1,z150,z2,z154,z5,z6]),(0,[z0,z1,z2,z4,z169,z52,z6])],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z38,z0,z226,z2,z4,z5,z6]),(0,[z38,z0,z2,z4,z5,z99,z6]),(0,[z0,z517,z1,z2,z4,z5,z6]),(0,[z0,z1,z518,z2,z4,z5,z6]),(0,[z0,z519,z1,z2,z4,z5,z6]),(0,[z0,z235,z1,z2,z154,z5,z6]),(0,[z0,z1,z2,z4,z244,z5,z135]),(0,[z0,z1,z2,z5,z41,z6,z77])],[(0,[z38,z0,z2,z4,z95,z5,z6]),(0,[z285,z0,z1,z2,z4,z54,z6]),(0,[z0,z1,z2,z520,z4,z5,z6]),(0,[z0,z80,z2,z32,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z521,z6]),(0,[z0,z1,z2,z20,z4,z5,z114])],[(0,[z39,z0,z44,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z522,z6]),(0,[z139,z1,z2,z32,z4,z5,z6]),(0,[z0,z1,z2,z354,z169,z5,z6])],[(0,[z0,z1,z2,z523,z4,z5,z6]),(1,[z0,z94,z2,z4,z95,z6]),(0,[z0,z58,z1,z2,z4,z5,z99]),(0,[z0,z1,z2,z4,z524,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z525]),(0,[z0,z1,z2,z4,z526,z5,z6])],[(0,[z0,z1,z2,z527,z4,z5,z6]),(1,[z0,z510,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z528,z6])],[(0,[z0,z1,z2,z4,z104,z55,z6]),(0,[z0,z529,z1,z2,z4,z5,z6]),(0,[z327,z0,z1,z2,z4,z5,z31]),(0,[z0,z1,z2,z4,z530,z5,z6]),(0,[z0,z531,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z532,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z533,z6]),(0,[z0,z534,z1,z2,z4,z5,z6])],[(0,[z47,z0,z1,z108,z4,z5,z6]),(1,[z0,z173,z1,z2,z4,z6])],[(0,[z535,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z131,z6]),(0,[z0,z66,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z536])],[(0,[z0,z1,z2,z4,z5,z537,z6]),(0,[z538,z0,z1,z2,z4,z5,z6]),(0,[z0,z539,z1,z2,z4,z5,z6]),(0,[z0,z133,z1,z2,z4,z209,z6]),(0,[z0,z1,z289,z2,z239,z4,z5]),(0,[z0,z1,z2,z4,z540,z5,z6])],[(0,[z38,z0,z1,z2,z26,z5,z6]),(0,[z0,z1,z61,z32,z4,z5,z6]),(0,[z0,z1,z541,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z542,z6]),(0,[z543,z0,z1,z2,z4,z5,z6]),(0,[z0,z72,z1,z2,z5,z6,z77]),(0,[z0,z1,z2,z4,z98,z52,z6])],[(0,[z0,z1,z44,z108,z4,z5,z6]),(0,[z0,z1,z2,z4,z151,z5,z6]),(1,[z0,z1,z165,z4,z5,z6]),(1,[z0,z133,z2,z4,z5,z99]),(0,[z0,z1,z2,z4,z5,z6,z544]),(1,[z0,z1,z2,z4,z5,z21])],[(0,[z0,z1,z2,z545,z4,z5,z6])],[(0,[z0,z1,z2,z4,z546,z5,z6]),(1,[z0,z1,z2,z4,z330,z5]),(0,[z0,z547,z1,z2,z4,z5,z6])]],
   [[(0,[z548,z0,z1,z2,z4,z5,z6]),(0,[z60,z0,z1,z4,z154,z5,z6]),(0,[z0,z1,z2,z4,z549,z5,z6]),(0,[z0,z1,z2,z4,z550,z5,z6]),(0,[z0,z1,z4,z69,z5,z135,z6]),(0,[z0,z1,z2,z4,z551,z5,z6]),(0,[z0,z1,z2,z4,z5,z552,z6]),(0,[z0,z1,z553,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z554,z5,z6])],[(1,[z0,z50,z2,z4,z5,z6]),(0,[z555,z0,z1,z2,z4,z5,z6]),(0,[z0,z217,z1,z2,z4,z5,z6]),(0,[z0,z74,z2,z4,z5,z55,z6]),(0,[z0,z1,z2,z4,z5,z6,z556]),(0,[z0,z1,z2,z4,z5,z6,z557]),(0,[z0,z558,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z202]),(0,[z0,z1,z2,z4,z5,z6,z559]),(0,[z109,z0,z1,z2,z4,z5,z131])],[(1,[z47,z1,z108,z4,z5,z6]),(0,[z0,z1,z2,z45,z4,z5,z6]),(0,[z0,z560,z1,z2,z4,z5,z6])],[(0,[z38,z0,z1,z2,z4,z304,z6]),(0,[z0,z561,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z562,z4,z5,z6]),(0,[z563,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z564]),(0,[z565,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z449,z5,z6]),(0,[z0,z226,z1,z2,z4,z5,z6])],[(0,[z0,z566,z1,z2,z4,z5,z6]),(0,[z0,z567,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z568,z6]),(0,[z109,z1,z2,z4,z5,z131,z6]),(1,[z0,z1,z2,z239,z5,z41])],[(0,[z569,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z298,z4,z5,z6]),(0,[z0,z1,z2,z4,z570,z5,z6]),(0,[z0,z133,z2,z4,z5,z99,z6]),(0,[z0,z1,z2,z4,z5,z571,z6]),(0,[z0,z1,z2,z572,z4,z5,z6]),(0,[z0,z1,z2,z4,z573,z5,z6])]],
   [[(0,[z574,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z575,z4,z5,z6]),(1,[z0,z1,z289,z4,z5,z33])],[(0,[z60,z0,z1,z150,z4,z5,z6]),(0,[z327,z1,z2,z4,z5,z6,z31]),(0,[z0,z2,z32,z4,z90,z5,z6]),(0,[z0,z1,z2,z4,z5,z576,z6])],[(0,[z60,z0,z81,z1,z4,z5,z6]),(0,[z0,z1,z577,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z578,z6]),(1,[z0,z2,z4,z5,z84,z6]),(0,[z0,z1,z579,z2,z4,z5,z6]),(1,[z0,z1,z2,z481,z5,z6]),(0,[z0,z235,z72,z1,z2,z5,z6]),(0,[z580,z0,z1,z2,z4,z5,z6]),(0,[z0,z43,z1,z2,z4,z98,z5]),(0,[z0,z1,z2,z4,z225,z5,z6])],[(0,[z0,z1,z2,z581,z4,z5,z6]),(0,[z0,z582,z1,z2,z4,z5,z6])],[(0,[z0,z583,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z584,z4,z5,z6]),(0,[z0,z2,z4,z5,z99,z6,z59]),(0,[z0,z1,z290,z2,z4,z169,z6]),(0,[z0,z1,z2,z20,z233,z5,z6])],[(0,[z0,z1,z136,z2,z4,z5,z6]),(0,[z285,z0,z1,z2,z4,z5,z6]),(0,[z327,z0,z1,z2,z4,z5,z6]),(0,[z0,z585,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z306,z5,z6]),(0,[z0,z43,z1,z289,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z254,z67])],[(0,[z586,z0,z1,z2,z4,z5,z6]),(0,[z327,z0,z1,z2,z4,z86,z5]),(0,[z0,z1,z2,z4,z5,z587,z6])],[(0,[z39,z0,z2,z4,z90,z5,z6]),(1,[z0,z1,z2,z4,z5,z301]),(0,[z0,z72,z81,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z233,z5,z6])]],
   [[(0,[z0,z1,z2,z588,z4,z5,z6]),(0,[z47,z1,z108,z2,z4,z5,z6]),(0,[z42,z0,z1,z2,z151,z5,z6]),(1,[z0,z1,z335,z4,z5,z6])],[(0,[z0,z510,z1,z2,z5,z6,z31])],[(0,[z0,z1,z2,z4,z589,z5,z6]),(0,[z0,z1,z590,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z591,z5,z6]),(0,[z0,z1,z289,z2,z4,z5,z33])],[(0,[z0,z1,z2,z4,z5,z592,z6]),(0,[z0,z1,z593,z2,z4,z5,z6]),(0,[z0,z594,z1,z2,z4,z5,z6])],[(0,[z38,z0,z1,z136,z4,z5,z6]),(0,[z0,z1,z595,z2,z4,z5,z6]),(1,[z0,z58,z2,z4,z5,z59]),(1,[z0,z229,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z225,z6,z67]),(0,[z596,z0,z1,z2,z4,z5,z6])],[(0,[z38,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z4,z186,z5,z54]),(0,[z0,z191,z1,z32,z4,z5,z6]),(0,[z0,z1,z2,z73,z4,z5,z6]),(0,[z0,z74,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z95,z5,z55,z6]),(0,[z0,z72,z1,z2,z20,z5,z6])],[(0,[z0,z1,z597,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z401,z5,z6]),(0,[z598,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z86,z5,z99]),(1,[z0,z66,z1,z2,z5,z6])],[(0,[z38,z1,z294,z2,z4,z5,z6]),(0,[z599,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z600,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z601]),(0,[z0,z173,z1,z2,z4,z5,z6]),(0,[z0,z602,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z603,z5,z6])],[(0,[z0,z1,z32,z4,z69,z5,z6]),(0,[z0,z1,z604,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z169,z95,z6]),(1,[z0,z81,z1,z4,z135,z6]),(0,[z605,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z606,z6])],[(1,[z38,z294,z2,z4,z5,z6]),(0,[z0,z226,z1,z2,z71,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z607])],[(0,[z0,z1,z2,z4,z5,z608,z6]),(0,[z0,z1,z609,z2,z4,z5,z6]),(0,[z0,z610,z1,z2,z4,z5,z6]),(0,[z0,z611,z1,z2,z4,z5,z6])],[(0,[z1,z2,z18,z32,z4,z5,z6]),(0,[z0,z1,z2,z612,z4,z5,z6])],[(0,[z613,z0,z1,z2,z4,z5,z6]),(0,[z47,z0,z1,z4,z154,z5,z6]),(1,[z0,z1,z4,z5,z125,z6]),(0,[z0,z1,z2,z4,z5,z131,z59]),(0,[z0,z614,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z239,z5,z41,z6])],[(0,[z285,z1,z2,z4,z5,z54,z6]),(0,[z0,z1,z2,z4,z5,z615,z6]),(0,[z0,z616,z1,z2,z4,z5,z6]),(0,[z0,z72,z1,z150,z2,z5,z6]),(0,[z0,z617,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z169,z98,z5])]],
   [[(0,[z38,z0,z1,z373,z4,z5,z6]),(0,[z0,z1,z2,z151,z90,z5,z6]),(0,[z116,z0,z1,z2,z4,z98,z6]),(0,[z0,z133,z1,z2,z4,z329,z6]),(0,[z0,z1,z2,z4,z5,z618,z6])],[(0,[z47,z60,z1,z2,z4,z5,z6]),(0,[z619,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z620,z5,z6]),(0,[z0,z1,z2,z233,z5,z6,z77]),(0,[z0,z1,z2,z4,z5,z219,z6])],[(0,[z42,z0,z1,z2,z233,z5,z6]),(0,[z0,z621,z1,z2,z4,z5,z6]),(0,[z0,z1,z44,z4,z154,z5,z6]),(0,[z0,z94,z2,z4,z95,z5,z6]),(0,[z0,z1,z2,z4,z622,z5,z6])],[(0,[z0,z1,z294,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z623,z5,z6]),(0,[z0,z1,z2,z4,z624,z5,z6]),(0,[z0,z1,z2,z4,z625,z5,z6]),(1,[z0,z1,z2,z192,z5,z6])],[(1,[z0,z1,z2,z4,z449,z6]),(0,[z0,z1,z2,z4,z98,z95,z6])],[(0,[z0,z1,z2,z4,z626,z5,z6]),(0,[z0,z94,z1,z2,z4,z55,z6]),(0,[z0,z1,z289,z2,z4,z98,z5])],[(0,[z0,z1,z2,z373,z4,z5,z6]),(0,[z39,z0,z148,z2,z4,z5,z6]),(0,[z0,z1,z627,z2,z4,z5,z6]),(0,[z628,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z629,z5,z6]),(0,[z0,z1,z150,z2,z5,z41,z6]),(1,[z0,z43,z1,z4,z5,z67])],[(0,[z38,z0,z1,z2,z4,z5,z202]),(0,[z0,z293,z1,z2,z4,z5,z6]),(0,[z0,z630,z1,z2,z4,z5,z6]),(1,[z0,z68,z2,z4,z5,z6]),(1,[z0,z1,z4,z441,z5,z6]),(0,[z116,z1,z2,z4,z104,z5,z6]),(0,[z0,z1,z2,z4,z631,z5,z6]),(0,[z0,z235,z1,z2,z5,z41,z6])]],
   [[(1,[z39,z148,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z632,z6]),(0,[z0,z1,z2,z5,z218,z6,z31]),(0,[z0,z1,z101,z4,z154,z5,z6])],[(0,[z0,z1,z108,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z186,z5]),(0,[z0,z1,z2,z4,z5,z6,z633]),(0,[z0,z76,z1,z2,z5,z52,z6]),(0,[z0,z1,z2,z4,z634,z5,z6]),(0,[z635,z0,z1,z2,z4,z5,z6])],[(0,[z38,z0,z74,z2,z4,z5,z6]),(1,[z0,z11,z2,z90,z5,z6]),(0,[z0,z636,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z637,z4,z5,z6])],[(0,[z638,z0,z1,z2,z4,z5,z6]),(1,[z285,z1,z2,z4,z54,z6])],[(0,[z0,z1,z2,z4,z5,z639,z6]),(0,[z60,z0,z1,z4,z5,z33,z6]),(0,[z0,z2,z73,z4,z90,z5,z6]),(0,[z0,z94,z1,z45,z4,z5,z6]),(0,[z0,z1,z2,z4,z209,z5,z6]),(1,[z0,z1,z2,z354,z5,z6])],[(1,[z0,z1,z2,z5,z218,z6])],[(0,[z38,z60,z1,z2,z4,z5,z6]),(1,[z60,z1,z61,z4,z5,z6]),(0,[z0,z640,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z55,z6])],[(0,[z0,z1,z2,z4,z641,z5,z6]),(0,[z0,z58,z1,z2,z4,z5,z6]),(0,[z0,z642,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z643,z5,z6]),(0,[z0,z76,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z644,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z98,z55,z6]),(0,[z0,z645,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z231,z5,z6]),(0,[z0,z81,z1,z44,z4,z5,z6]),(0,[z646,z0,z1,z2,z4,z5,z6]),(0,[z0,z647,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z154,z5,z6]),(0,[z0,z1,z2,z4,z372,z5,z6])],[(0,[z7,z0,z72,z1,z2,z5,z6]),(0,[z116,z0,z1,z2,z4,z5,z6]),(0,[z0,z56,z1,z2,z4,z5,z6]),(0,[z109,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z648,z2,z4,z5,z6])],[(0,[z0,z138,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z649,z6]),(0,[z0,z650,z1,z2,z4,z5,z6]),(0,[z0,z651,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z238,z4,z5,z6])],[(0,[z39,z0,z226,z2,z4,z5,z6]),(0,[z39,z0,z2,z4,z5,z99,z6])],[(0,[z652,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z300,z5]),(0,[z0,z315,z1,z2,z4,z5,z6]),(0,[z0,z1,z653,z2,z4,z5,z6]),(0,[z0,z1,z2,z654,z4,z5,z6]),(0,[z0,z1,z2,z4,z244,z5,z6]),(0,[z0,z1,z2,z655,z4,z5,z6])],[(0,[z0,z1,z2,z656,z4,z5,z6]),(0,[z0,z1,z2,z4,z134,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z657])],[(0,[z658,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z659]),(0,[z0,z660,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z661,z6]),(0,[z0,z133,z1,z2,z4,z5,z99]),(1,[z0,z1,z2,z5,z6,z254]),(0,[z662,z0,z1,z2,z4,z5,z6])],[(0,[z38,z0,z1,z2,z4,z5,z262]),(0,[z0,z1,z150,z32,z4,z5,z6]),(0,[z0,z1,z2,z4,z663,z5,z6]),(0,[z0,z664,z1,z2,z4,z5,z6]),(0,[z0,z665,z1,z2,z4,z5,z6]),(0,[z0,z72,z1,z290,z2,z4,z6]),(0,[z0,z1,z2,z4,z169,z6,z87])],[(0,[z60,z0,z1,z4,z69,z5,z6]),(0,[z0,z1,z2,z4,z300,z5,z54]),(0,[z0,z1,z666,z2,z4,z5,z6])],[(0,[z667,z0,z1,z2,z4,z5,z6]),(0,[z285,z0,z1,z2,z4,z104,z6]),(0,[z668,z0,z1,z2,z4,z5,z6]),(0,[z0,z226,z1,z32,z4,z5,z6]),(0,[z0,z669,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z670]),(0,[z0,z1,z2,z4,z5,z6,z671]),(0,[z0,z1,z2,z4,z672,z5,z6])],[(0,[z0,z1,z2,z4,z5,z304,z6]),(0,[z0,z2,z8,z4,z401,z5,z6]),(0,[z0,z1,z2,z4,z152,z6,z31]),(0,[z0,z673,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z674,z4,z5,z6])],[(0,[z47,z0,z191,z1,z4,z5,z6]),(0,[z0,z1,z675,z2,z4,z5,z6]),(0,[z0,z1,z676,z2,z4,z5,z6]),(0,[z0,z1,z2,z677,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z52,z6])],[(0,[z38,z0,z1,z2,z4,z277,z6]),(0,[z38,z0,z294,z2,z4,z5,z6]),(0,[z285,z0,z1,z2,z4,z98,z6]),(0,[z0,z1,z2,z4,z5,z6,z678]),(0,[z0,z1,z2,z4,z5,z679,z6]),(0,[z0,z1,z2,z4,z5,z6,z680]),(0,[z681,z0,z1,z2,z4,z5,z6]),(0,[z0,z682,z1,z2,z4,z5,z6])],[(0,[z683,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z684,z5,z6]),(1,[z0,z1,z2,z5,z282,z6]),(1,[z0,z1,z2,z4,z309,z6]),(0,[z0,z1,z685,z2,z4,z5,z6]),(0,[z0,z1,z2,z20,z4,z5,z6])],[(0,[z0,z1,z2,z686,z4,z5,z6]),(0,[z0,z1,z2,z687,z4,z5,z6]),(0,[z0,z1,z2,z4,z688,z5,z6]),(0,[z0,z1,z2,z4,z689,z5,z6])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z690,z4,z5,z6]),(0,[z60,z0,z43,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z691,z6]),(1,[z0,z315,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z692]),(0,[z0,z1,z2,z4,z5,z693,z6]),(0,[z0,z1,z2,z4,z5,z6,z694]),(0,[z0,z1,z2,z4,z5,z6,z87])],[(0,[z695,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z4,z5,z6]),(0,[z0,z1,z2,z4,z696,z5,z6]),(0,[z0,z1,z2,z4,z5,z329,z6]),(1,[z0,z1,z290,z4,z69,z6]),(0,[z0,z72,z1,z2,z4,z52,z6])],[(0,[z0,z697,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z221,z5,z54,z6]),(1,[z327,z1,z2,z4,z5,z31]),(0,[z0,z1,z2,z4,z5,z698,z6]),(0,[z0,z699,z1,z2,z4,z5,z6]),(0,[z700,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z701,z4,z5,z6]),(0,[z0,z1,z2,z239,z4,z219,z6]),(0,[z0,z1,z2,z4,z98,z6,z87])],[(0,[z0,z702,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z703,z6]),(0,[z704,z0,z1,z2,z4,z5,z6]),(0,[z0,z133,z1,z2,z206,z5,z6])],[(0,[z0,z705,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z73,z154,z5,z6])],[(0,[z0,z1,z2,z231,z5,z54,z6]),(0,[z0,z706,z1,z2,z4,z5,z6]),(0,[z0,z76,z1,z2,z239,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(1,[z0,z707,z4,z5,z6]),(0,[z0,z2,z708,z90,z5,z6]),(0,[z0,z1,z2,z4,z5,z709])],[(0,[z0,z710,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z711,z6]),(0,[z0,z1,z2,z239,z352,z5]),(0,[z0,z1,z2,z20,z233,z114])],[(0,[z0,z74,z2,z4,z304,z6]),(0,[z0,z712,z1,z2,z4,z6])],[(0,[z0,z2,z3,z90,z5,z6]),(0,[z0,z138,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z713,z5]),(0,[z0,z1,z2,z4,z5,z714]),(0,[z0,z1,z715,z4,z5,z6])],[(0,[z1,z108,z452,z4,z5,z6]),(0,[z1,z2,z4,z5,z716,z6]),(0,[z0,z1,z717,z4,z5,z6])],[(0,[z0,z43,z1,z4,z5,z67])],[(0,[z0,z68,z2,z4,z5,z6]),(0,[z0,z1,z4,z441,z5,z6]),(0,[z0,z1,z2,z4,z169,z164]),(0,[z0,z1,z45,z4,z5,z280]),(0,[z0,z1,z2,z481,z5,z301]),(0,[z0,z1,z2,z5,z41,z14])],[(0,[z39,z148,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z718,z6]),(0,[z0,z2,z4,z719,z5,z6]),(0,[z0,z510,z1,z2,z449,z6]),(0,[z0,z1,z335,z481,z5,z6]),(0,[z0,z1,z2,z720,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z277,z262]),(0,[z0,z81,z1,z4,z522,z6]),(0,[z0,z1,z2,z4,z186,z5]),(0,[z0,z1,z63,z4,z5,z6]),(0,[z0,z1,z2,z4,z721,z5]),(0,[z0,z722,z1,z4,z5,z6])],[(0,[z139,z1,z373,z4,z5,z6]),(0,[z0,z199,z373,z4,z5,z6]),(0,[z0,z1,z373,z3,z5,z6]),(0,[z0,z92,z2,z4,z304,z6]),(0,[z704,z1,z108,z4,z5,z6]),(0,[z0,z1,z2,z4,z723,z5])],[(0,[z0,z199,z2,z724,z5,z6]),(0,[z0,z725,z2,z4,z5,z6]),(0,[z285,z1,z2,z4,z54,z6]),(0,[z0,z2,z4,z726,z5,z6]),(0,[z403,z0,z2,z90,z5,z6])],[(0,[z116,z0,z1,z2,z4,z300]),(0,[z1,z2,z4,z5,z727,z6]),(0,[z0,z1,z2,z4,z5,z728]),(0,[z0,z1,z2,z4,z5,z729]),(0,[z0,z1,z289,z4,z5,z730]),(0,[z0,z1,z2,z4,z86,z169]),(0,[z0,z1,z2,z86,z192,z5])],[(0,[z0,z1,z2,z5,z218,z6]),(0,[z0,z1,z2,z4,z731,z5]),(0,[z0,z1,z335,z4,z5,z301])],[(0,[z0,z2,z4,z5,z99,z732]),(0,[z0,z235,z153,z1,z2,z5])],[(0,[z0,z43,z1,z4,z5,z343]),(0,[z0,z2,z4,z5,z6,z733]),(0,[z0,z1,z2,z354,z233,z6])],[(0,[z0,z76,z1,z2,z5,z670])]],
   [[(0,[z0,z1,z2,z3,z5,z202]),(0,[z0,z1,z734,z4,z5,z6]),(0,[z0,z315,z2,z4,z449,z6]),(0,[z0,z1,z2,z5,z6,z735]),(0,[z0,z736,z2,z4,z5,z6]),(0,[z0,z1,z290,z2,z354,z6])],[(0,[z0,z1,z2,z4,z304,z262]),(0,[z0,z56,z1,z269,z5,z6]),(0,[z139,z226,z32,z4,z5,z6]),(0,[z1,z2,z4,z737,z5,z6]),(0,[z0,z81,z1,z4,z330,z135])],[(0,[z0,z1,z738,z4,z5,z6]),(0,[z0,z1,z2,z739,z5,z6]),(0,[z0,z1,z2,z4,z740,z6]),(0,[z741,z1,z2,z4,z5,z6])],[(0,[z0,z58,z2,z4,z5,z202]),(0,[z60,z199,z1,z4,z5,z6]),(0,[z0,z2,z4,z742,z5,z6]),(0,[z0,z22,z1,z4,z152,z6]),(0,[z0,z558,z2,z4,z55,z6]),(0,[z0,z133,z63,z4,z5,z99])],[(0,[z0,z1,z743,z4,z5,z6]),(0,[z139,z1,z4,z154,z5,z6]),(0,[z0,z1,z2,z744,z5,z6]),(0,[z0,z76,z1,z504,z2,z5])],[(0,[z226,z18,z32,z4,z5,z6]),(0,[z0,z1,z2,z4,z86,z745])],[(0,[z0,z746,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z300,z55]),(0,[z0,z2,z4,z5,z6,z747]),(0,[z0,z748,z1,z4,z5,z6]),(0,[z0,z505,z2,z90,z5,z6]),(0,[z0,z749,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z86,z508])],[(0,[z0,z1,z2,z5,z750,z6]),(0,[z60,z199,z2,z4,z5,z6]),(0,[z109,z1,z2,z4,z230,z5]),(0,[z0,z617,z44,z4,z5,z6]),(0,[z0,z1,z2,z4,z209,z6]),(0,[z0,z1,z178,z154,z5,z6]),(0,[z0,z235,z433,z154,z5,z6]),(0,[z0,z1,z2,z4,z210,z5])]],
   [[(0,[z0,z751,z1,z2,z5,z6]),(0,[z0,z752,z1,z4,z5,z6]),(1,[z60,z199,z4,z5,z6]),(1,[z0,z2,z4,z753,z6]),(0,[z0,z1,z2,z4,z86,z333])],[(0,[z0,z1,z2,z4,z754,z6]),(0,[z0,z2,z4,z755,z5,z6]),(0,[z0,z1,z2,z4,z756,z6]),(0,[z0,z1,z2,z5,z41,z757])],[(0,[z0,z1,z2,z186,z231,z5]),(0,[z0,z1,z2,z4,z219,z6])],[(0,[z0,z1,z373,z4,z5,z202]),(0,[z758,z1,z2,z4,z5,z6]),(0,[z0,z1,z759,z4,z5,z6]),(0,[z0,z1,z2,z4,z225,z6]),(0,[z0,z1,z2,z760,z5,z6]),(0,[z0,z1,z2,z309,z6,z254])],[(0,[z0,z1,z761,z4,z5,z6]),(0,[z1,z762,z61,z4,z5,z6]),(0,[z1,z2,z4,z5,z131,z763]),(0,[z0,z178,z2,z233,z5,z6])],[(0,[z0,z1,z2,z764,z5,z6]),(0,[z0,z1,z2,z4,z765,z6]),(0,[z0,z1,z766,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z767]),(0,[z0,z1,z2,z4,z768,z6]),(0,[z0,z1,z2,z769,z5,z6])],[(0,[z0,z1,z2,z4,z770,z6]),(0,[z138,z148,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z771,z6]),(0,[z0,z199,z44,z4,z5,z6]),(0,[z0,z4,z401,z441,z5,z6]),(0,[z0,z1,z63,z206,z5,z6]),(0,[z0,z178,z4,z154,z5,z6]),(0,[z0,z1,z289,z2,z238,z5])],[(0,[z0,z1,z2,z772,z5,z6]),(0,[z0,z173,z1,z2,z73,z6]),(0,[z0,z1,z2,z5,z282,z6]),(0,[z0,z1,z2,z4,z773,z6]),(0,[z0,z1,z2,z4,z309,z6]),(0,[z565,z0,z1,z2,z4,z98])]],
   [[(0,[z0,z774,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z41,z129]),(0,[z42,z68,z2,z8,z5,z6]),(0,[z0,z1,z2,z775,z5,z6]),(0,[z0,z1,z2,z4,z776,z6]),(0,[z0,z777,z1,z2,z5,z6])],[(0,[z0,z373,z4,z90,z5,z6]),(0,[z0,z778,z1,z4,z5,z6]),(0,[z0,z1,z2,z779,z5,z6]),(0,[z0,z780,z2,z4,z5,z6])],[(0,[z60,z1,z373,z4,z5,z6]),(0,[z0,z1,z2,z3,z5,z262]),(0,[z0,z133,z2,z4,z209,z99]),(0,[z0,z1,z2,z357,z5,z77])],[(0,[z0,z191,z541,z4,z5,z6]),(0,[z0,z1,z2,z781,z5,z6]),(0,[z327,z1,z2,z4,z5,z31]),(0,[z0,z1,z4,z782,z5,z6])],[],[(0,[z0,z1,z2,z4,z745,z6])],[(1,[z1,z762,z4,z5,z6]),(0,[z109,z0,z1,z2,z4,z449]),(0,[z0,z178,z2,z101,z5,z6])],[(0,[z0,z1,z2,z3,z277,z6]),(0,[z327,z510,z1,z2,z5,z31]),(0,[z0,z153,z1,z44,z4,z5])]],
   [[(0,[z148,z2,z429,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z783]),(0,[z0,z2,z4,z5,z6,z784]),(0,[z0,z1,z2,z4,z86,z550])],[(0,[z60,z532,z1,z4,z5,z6]),(0,[z493,z1,z2,z4,z5,z31]),(0,[z0,z785,z2,z4,z5,z6])],[(0,[z0,z786,z1,z4,z5,z6]),(0,[z0,z2,z231,z221,z5,z6]),(0,[z0,z1,z2,z787,z52,z6])],[(1,[z1,z2,z788,z5,z6]),(0,[z0,z789,z1,z2,z5,z6]),(0,[z0,z1,z2,z790,z5,z6])],[(0,[z0,z1,z2,z4,z791,z6]),(0,[z792,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z26,z5,z6]),(0,[z0,z1,z373,z4,z5,z262]),(0,[z0,z1,z2,z5,z793,z6]),(0,[z0,z1,z2,z206,z209,z6]),(0,[z0,z72,z1,z2,z502,z6]),(0,[z0,z1,z2,z4,z404,z210])],[(0,[z38,z426,z2,z4,z5,z6]),(0,[z0,z1,z45,z4,z5,z6]),(0,[z0,z1,z2,z239,z219,z41])],[(0,[z0,z94,z2,z481,z95,z6]),(0,[z0,z1,z2,z134,z329,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z794]),(0,[z0,z1,z2,z795,z5,z6])],[(0,[z0,z1,z2,z796,z5,z6]),(0,[z0,z1,z2,z4,z797,z6]),(0,[z0,z1,z2,z4,z798,z6]),(0,[z0,z56,z1,z2,z5,z6]),(0,[z0,z226,z707,z4,z5,z6]),(0,[z0,z799,z1,z2,z4,z5]),(0,[z0,z94,z45,z4,z95,z6]),(0,[z0,z800,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z801,z6]),(0,[z0,z1,z373,z4,z277,z6]),(0,[z38,z293,z294,z4,z5,z6]),(0,[z39,z0,z2,z71,z5,z6]),(0,[z0,z1,z802,z4,z5,z6]),(0,[z0,z803,z2,z4,z5,z6]),(0,[z0,z92,z2,z4,z95,z6]),(0,[z0,z43,z1,z5,z254,z67]),(0,[z0,z1,z2,z4,z5,z730])],[(0,[z139,z191,z1,z4,z5,z6]),(0,[z0,z72,z178,z2,z5,z6])],[(0,[z0,z1,z2,z4,z5,z804]),(0,[z0,z1,z2,z708,z5,z6]),(0,[z0,z409,z2,z73,z5,z6]),(0,[z0,z229,z81,z1,z2,z6])],[(0,[z0,z1,z2,z4,z304,z6]),(0,[z0,z1,z2,z4,z805,z6]),(0,[z0,z1,z806,z154,z5,z6]),(0,[z0,z1,z2,z238,z5,z21]),(0,[z0,z76,z1,z2,z5,z77])],[(0,[z42,z1,z8,z441,z5,z6]),(0,[z0,z1,z90,z441,z5,z6]),(0,[z0,z1,z2,z4,z807,z5]),(0,[z0,z1,z2,z4,z95,z280]),(0,[z0,z235,z1,z701,z5,z6]),(0,[z0,z1,z2,z4,z98,z461])],[(1,[z808,z2,z4,z5,z6]),(0,[z0,z1,z4,z809,z5,z6])]],
   [[(0,[z285,z1,z2,z4,z810,z6]),(0,[z0,z811,z2,z4,z5,z6]),(0,[z0,z1,z2,z812,z5,z6]),(1,[z0,z178,z154,z5,z6]),(0,[z0,z1,z2,z52,z399,z6])],[(0,[z0,z1,z289,z2,z4,z225]),(0,[z0,z1,z2,z4,z98,z525])],[(1,[z0,z1,z2,z5,z757])],[(0,[z199,z108,z2,z4,z5,z6]),(0,[z0,z68,z4,z441,z5,z6]),(0,[z327,z2,z4,z5,z84,z31]),(0,[z0,z1,z2,z4,z209,z59])],[(0,[z0,z1,z2,z4,z813,z6]),(0,[z0,z1,z150,z495,z5,z6]),(0,[z0,z11,z145,z90,z5,z6]),(0,[z0,z1,z2,z4,z6,z814]),(0,[z0,z1,z2,z4,z329,z6]),(0,[z0,z72,z1,z2,z52,z6])],[(0,[z38,z808,z2,z4,z5,z6]),(0,[z0,z2,z32,z71,z5,z6]),(0,[z0,z1,z2,z815,z5,z6]),(0,[z0,z43,z66,z1,z2,z5])],[(0,[z0,z1,z2,z4,z816,z6]),(0,[z0,z1,z2,z4,z5,z817]),(0,[z0,z1,z2,z4,z818,z5]),(0,[z0,z1,z2,z4,z819,z6]),(0,[z0,z178,z2,z154,z5,z6])],[(0,[z0,z820,z1,z4,z5,z6]),(0,[z0,z1,z2,z300,z231,z5]),(0,[z0,z80,z2,z73,z5,z6]),(0,[z0,z821,z2,z4,z5,z6]),(0,[z0,z66,z1,z2,z225,z6])]],
   [[(0,[z0,z1,z2,z822,z5,z6]),(0,[z0,z11,z2,z708,z5,z6]),(0,[z599,z0,z1,z2,z52,z6])],[(0,[z0,z1,z2,z823,z5,z6]),(0,[z0,z314,z2,z90,z5,z6]),(0,[z0,z224,z32,z4,z5,z6]),(0,[z0,z1,z2,z824,z5,z6]),(0,[z0,z1,z2,z825,z5,z6]),(0,[z0,z1,z2,z4,z5,z114])],[(0,[z0,z1,z2,z4,z826,z6]),(0,[z0,z1,z2,z4,z827,z5]),(0,[z0,z1,z2,z4,z55,z280]),(0,[z0,z81,z1,z4,z672,z6]),(0,[z0,z76,z1,z2,z411,z5])],[(0,[z0,z1,z2,z828,z5,z6]),(0,[z0,z66,z1,z2,z309,z6])],[(0,[z0,z1,z829,z4,z5,z6])],[(0,[z0,z1,z136,z4,z5,z6]),(0,[z0,z1,z830,z4,z5,z6]),(0,[z0,z831,z2,z4,z5,z6]),(0,[z116,z1,z2,z4,z810,z6]),(0,[z0,z315,z2,z4,z5,z59]),(0,[z0,z669,z2,z90,z5,z6]),(0,[z1,z2,z4,z5,z6,z832]),(0,[z0,z1,z2,z4,z98,z557]),(0,[z0,z1,z2,z354,z86,z169])],[(0,[z0,z1,z2,z3,z5,z6]),(0,[z139,z1,z2,z4,z5,z6]),(0,[z0,z199,z2,z4,z5,z6]),(0,[z38,z170,z2,z4,z5,z6]),(0,[z38,z0,z138,z4,z5,z6]),(0,[z47,z1,z4,z5,z369,z6]),(0,[z0,z1,z2,z833,z5,z6]),(0,[z0,z1,z2,z5,z6,z834])],[(0,[z0,z1,z2,z4,z835,z6]),(0,[z0,z1,z145,z4,z5,z6]),(0,[z836,z1,z2,z4,z5,z6]),(0,[z0,z1,z165,z4,z329,z6]),(0,[z0,z133,z2,z4,z329,z99]),(0,[z0,z1,z289,z2,z4,z372])]],
   [[(0,[z0,z44,z581,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z837]),(0,[z0,z1,z2,z233,z787,z6])],[(0,[z38,z507,z2,z4,z5,z6]),(0,[z0,z13,z4,z401,z5,z6]),(0,[z0,z838,z2,z4,z5,z6]),(0,[z285,z1,z2,z231,z54,z6]),(0,[z0,z1,z2,z4,z152,z6]),(0,[z0,z1,z2,z839,z5,z6]),(0,[z0,z173,z1,z2,z4,z210]),(0,[z0,z1,z2,z225,z6,z254])],[(0,[z38,z138,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z840,z6]),(0,[z0,z2,z73,z708,z5,z6]),(0,[z0,z2,z4,z5,z753,z6]),(0,[z0,z1,z4,z5,z6,z730])],[(0,[z0,z1,z841,z4,z5,z6]),(0,[z39,z412,z2,z4,z5,z6]),(0,[z0,z842,z2,z4,z5,z6]),(0,[z0,z1,z489,z101,z5,z6]),(0,[z0,z1,z45,z4,z5,z301]),(0,[z0,z843,z2,z4,z5,z6]),(0,[z0,z1,z2,z244,z5,z282])],[(0,[z0,z72,z1,z2,z578,z6]),(0,[z0,z642,z32,z4,z5,z6]),(0,[z0,z235,z1,z404,z154,z6])],[(0,[z0,z1,z2,z5,z844,z6]),(0,[z47,z1,z762,z4,z5,z6]),(0,[z7,z371,z1,z2,z5,z6]),(0,[z0,z315,z4,z5,z125,z6]),(0,[z0,z510,z1,z2,z152,z6]),(0,[z0,z1,z2,z4,z845,z6]),(0,[z0,z1,z846,z4,z5,z6]),(0,[z0,z1,z2,z134,z209,z6])],[(0,[z38,z138,z2,z4,z5,z6]),(0,[z60,z645,z1,z4,z5,z6]),(0,[z0,z707,z2,z4,z5,z6]),(0,[z139,z1,z4,z69,z5,z6]),(0,[z0,z1,z2,z20,z233,z6])],[(0,[z0,z1,z2,z847,z5,z6]),(0,[z0,z1,z2,z4,z848,z5]),(0,[z0,z1,z2,z4,z849,z6]),(0,[z327,z1,z4,z5,z125,z31]),(0,[z0,z1,z850,z4,z5,z6]),(0,[z0,z1,z2,z851,z5,z6]),(1,[z0,z1,z4,z5,z730]),(0,[z0,z1,z289,z4,z526,z5])]],
   [[(0,[z60,z0,z1,z71,z5,z6]),(0,[z0,z76,z1,z2,z5,z214]),(0,[z0,z178,z2,z4,z5,z6])],[(0,[z0,z1,z373,z4,z5,z6]),(0,[z0,z1,z852,z4,z5,z6]),(0,[z0,z1,z853,z4,z5,z6]),(0,[z470,z1,z2,z4,z54,z6]),(0,[z0,z854,z1,z2,z5,z6]),(0,[z0,z1,z2,z98,z233,z77])],[(0,[z0,z1,z2,z724,z5,z6]),(0,[z0,z32,z4,z71,z5,z6]),(0,[z0,z81,z1,z4,z679,z6]),(0,[z0,z72,z1,z2,z57,z6]),(0,[z0,z1,z2,z206,z329,z6]),(0,[z0,z1,z2,z20,z188,z6]),(0,[z0,z1,z2,z192,z98,z5])],[(0,[z0,z1,z855,z4,z5,z6]),(0,[z0,z1,z856,z4,z5,z6]),(0,[z0,z857,z1,z2,z5,z6]),(0,[z0,z235,z173,z1,z2,z6]),(0,[z0,z1,z2,z233,z19,z6]),(0,[z0,z43,z1,z4,z309,z67]),(0,[z0,z1,z2,z238,z5,z77])],[(0,[z1,z108,z373,z4,z5,z6]),(0,[z0,z1,z4,z5,z858,z6]),(0,[z0,z1,z2,z4,z859,z6]),(0,[z0,z1,z860,z4,z5,z6]),(0,[z0,z861,z1,z4,z5,z6]),(0,[z0,z1,z2,z354,z219,z6]),(0,[z0,z862,z1,z2,z5,z6])],[(0,[z38,z294,z2,z26,z5,z6]),(0,[z327,z1,z2,z4,z449,z31]),(1,[z0,z2,z708,z5,z6]),(0,[z0,z651,z1,z2,z4,z98])],[(0,[z0,z1,z2,z196,z5,z6]),(0,[z139,z43,z1,z4,z5,z6]),(0,[z0,z72,z1,z355,z2,z6]),(0,[z0,z229,z1,z290,z2,z6]),(0,[z0,z1,z2,z863,z5,z6]),(0,[z0,z1,z2,z219,z41,z6]),(0,[z0,z864,z1,z4,z5,z6])],[(0,[z0,z1,z865,z4,z5,z6]),(0,[z0,z56,z2,z221,z5,z6]),(0,[z0,z191,z44,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z202]),(0,[z0,z1,z4,z866,z5,z6]),(0,[z139,z44,z2,z4,z5,z6]),(0,[z0,z1,z2,z867,z5,z6]),(0,[z0,z1,z290,z4,z398,z6])],[(0,[z0,z92,z217,z4,z5,z6]),(0,[z0,z2,z4,z449,z84,z6]),(0,[z0,z226,z32,z4,z5,z6]),(0,[z0,z1,z2,z4,z169,z397]),(0,[z0,z1,z2,z20,z233,z21]),(0,[z0,z1,z2,z265,z98,z6])],[(0,[z0,z1,z2,z868,z5,z6]),(0,[z0,z1,z2,z4,z869,z6]),(0,[z0,z1,z2,z4,z5,z870]),(0,[z0,z1,z2,z4,z871,z6]),(0,[z0,z1,z2,z5,z6,z872]),(0,[z0,z76,z1,z2,z5,z21])],[(0,[z38,z60,z226,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z873]),(0,[z0,z1,z2,z4,z5,z874]),(0,[z0,z1,z2,z249,z233,z6])],[(0,[z0,z1,z2,z875,z5,z6]),(0,[z0,z1,z2,z4,z5,z876]),(0,[z0,z315,z2,z5,z218,z6]),(0,[z109,z1,z2,z4,z5,z763])],[(0,[z0,z217,z1,z4,z5,z6]),(0,[z0,z877,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z878]),(0,[z47,z392,z1,z4,z5,z6]),(0,[z0,z235,z1,z75,z5,z6]),(0,[z0,z1,z2,z5,z6,z879])],[(0,[z0,z2,z4,z221,z5,z6]),(0,[z327,z1,z2,z5,z218,z31]),(0,[z0,z1,z298,z90,z5,z6]),(0,[z0,z1,z2,z4,z880,z6])],[(1,[z38,z138,z4,z5,z6]),(0,[z47,z0,z199,z4,z5,z6]),(0,[z116,z1,z2,z4,z104,z6]),(0,[z0,z1,z2,z4,z5,z881]),(0,[z0,z1,z150,z5,z6,z536])]],
   [[(0,[z0,z1,z4,z69,z608,z6]),(0,[z139,z1,z150,z4,z5,z6]),(0,[z0,z1,z2,z882,z5,z6])],[(0,[z0,z1,z2,z4,z883,z6]),(0,[z0,z1,z2,z884,z5,z6]),(0,[z0,z1,z2,z4,z885,z6]),(0,[z139,z81,z1,z4,z5,z6]),(0,[z0,z886,z1,z4,z5,z6]),(0,[z0,z76,z1,z2,z5,z270])],[(0,[z0,z92,z2,z4,z5,z6]),(0,[z0,z2,z4,z401,z5,z6]),(0,[z42,z1,z2,z5,z606,z6]),(0,[z0,z1,z2,z4,z887,z6])],[(0,[z0,z1,z4,z888,z5,z6]),(0,[z0,z2,z4,z95,z447,z6]),(0,[z0,z408,z2,z73,z5,z6]),(0,[z0,z72,z1,z2,z219,z6])],[(0,[z0,z889,z2,z4,z5,z6]),(0,[z285,z1,z2,z4,z300,z54]),(0,[z0,z1,z2,z4,z244,z5]),(0,[z0,z1,z890,z4,z5,z6])],[(0,[z0,z1,z2,z4,z891,z5]),(0,[z0,z1,z2,z892,z5,z6]),(0,[z0,z1,z165,z4,z209,z6]),(0,[z0,z1,z2,z233,z5,z21])],[(0,[z0,z893,z1,z2,z5,z6])],[(0,[z0,z1,z2,z894,z5,z6]),(0,[z0,z1,z2,z895,z5,z6]),(0,[z0,z1,z2,z4,z896,z6]),(0,[z0,z1,z2,z4,z897,z5])]],
   [[(0,[z0,z1,z898,z4,z5,z6]),(0,[z0,z56,z1,z2,z186,z5])],[(0,[z501,z1,z2,z4,z104,z6]),(0,[z0,z80,z298,z4,z5,z6]),(0,[z0,z1,z2,z238,z5,z41])],[(0,[z0,z1,z2,z4,z5,z262]),(0,[z0,z1,z2,z4,z899,z6]),(0,[z0,z900,z2,z4,z5,z6]),(0,[z0,z901,z2,z4,z5,z6]),(0,[z285,z56,z1,z2,z54,z6]),(0,[z0,z11,z298,z90,z5,z6]),(0,[z0,z178,z150,z4,z5,z6]),(0,[z0,z1,z2,z5,z757,z77]),(0,[z0,z2,z4,z5,z902,z6])],[(0,[z0,z1,z903,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z904]),(0,[z0,z80,z2,z708,z5,z6]),(0,[z0,z1,z2,z4,z905,z5]),(0,[z0,z1,z2,z906,z5,z6]),(0,[z0,z1,z2,z265,z5,z6])],[(0,[z42,z1,z2,z624,z5,z6]),(0,[z0,z2,z4,z5,z732,z59]),(0,[z0,z1,z4,z5,z6,z907])],[(0,[z38,z294,z136,z4,z5,z6]),(0,[z0,z1,z4,z908,z5,z6]),(0,[z0,z1,z4,z449,z125,z6]),(0,[z0,z1,z2,z4,z909,z6]),(0,[z0,z94,z2,z4,z753,z6]),(0,[z0,z1,z2,z238,z5,z6]),(0,[z0,z1,z910,z4,z5,z6])],[(0,[z38,z121,z2,z4,z5,z6]),(0,[z0,z199,z2,z911,z5,z6]),(0,[z0,z1,z2,z4,z98,z703]),(0,[z0,z226,z32,z71,z5,z6]),(0,[z0,z912,z2,z4,z5,z6]),(0,[z0,z153,z1,z150,z2,z5])],[(0,[z0,z1,z2,z4,z277,z6]),(0,[z0,z1,z4,z5,z913,z6]),(0,[z0,z1,z2,z914,z5,z6]),(0,[z0,z2,z4,z753,z55,z6]),(0,[z0,z1,z2,z4,z915,z6]),(0,[z0,z81,z1,z2,z4,z244])]],
   [[(0,[z0,z1,z2,z916,z5,z6]),(0,[z327,z1,z2,z4,z634,z5]),(0,[z0,z917,z1,z2,z5,z6]),(0,[z0,z229,z81,z1,z135,z6]),(0,[z0,z43,z1,z2,z4,z225]),(0,[z0,z1,z2,z354,z52,z6]),(0,[z0,z1,z2,z918,z5,z6])],[],[(0,[z109,z1,z2,z4,z5,z131])],[(0,[z60,z1,z762,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z919]),(0,[z0,z1,z920,z4,z5,z6]),(0,[z0,z2,z4,z186,z221,z5]),(0,[z0,z1,z269,z231,z5,z6]),(0,[z0,z1,z2,z5,z6,z921]),(0,[z327,z315,z2,z4,z5,z31]),(0,[z139,z2,z4,z90,z5,z6]),(0,[z0,z1,z2,z306,z5,z280]),(0,[z0,z178,z2,z5,z41,z6])],[(0,[z0,z56,z1,z2,z300,z5]),(0,[z0,z76,z1,z2,z5,z757])],[(0,[z0,z1,z2,z4,z300,z95]),(0,[z0,z1,z298,z4,z5,z6]),(0,[z0,z1,z4,z806,z5,z6])],[(0,[z0,z1,z2,z4,z5,z922]),(0,[z0,z1,z2,z923,z5,z6]),(0,[z0,z58,z2,z4,z5,z732]),(0,[z0,z1,z2,z5,z924,z6])],[(0,[z0,z1,z2,z4,z5,z925]),(0,[z0,z1,z2,z926,z5,z6]),(0,[z0,z1,z2,z4,z927,z5]),(0,[z0,z928,z1,z4,z5,z6]),(0,[z0,z235,z1,z806,z5,z6])]],
   [[(0,[z0,z293,z1,z4,z5,z6]),(0,[z0,z297,z32,z4,z5,z6]),(1,[z139,z226,z4,z5,z6]),(0,[z0,z2,z4,z708,z5,z6]),(0,[z0,z1,z2,z4,z5,z732]),(0,[z0,z2,z4,z929,z5,z6]),(0,[z0,z1,z930,z4,z5,z6])],[(0,[z0,z931,z2,z4,z5,z6]),(0,[z0,z1,z2,z932,z5,z6]),(0,[z0,z1,z2,z4,z404,z6]),(0,[z0,z1,z2,z4,z933,z6]),(0,[z0,z72,z1,z2,z156,z6])],[(0,[z0,z934,z1,z2,z4,z5]),(0,[z0,z1,z4,z935,z5,z6]),(0,[z0,z936,z1,z2,z4,z5]),(0,[z478,z1,z2,z4,z5,z131])],[(0,[z0,z1,z2,z937,z5,z6]),(0,[z0,z1,z44,z71,z5,z6]),(0,[z0,z582,z44,z4,z5,z6])],[(0,[z0,z199,z32,z4,z5,z6]),(0,[z0,z2,z4,z938,z5,z6]),(0,[z0,z1,z2,z449,z218,z6]),(0,[z0,z1,z2,z4,z787,z6]),(0,[z0,z939,z1,z2,z4,z6])],[(0,[z0,z80,z2,z3,z5,z6]),(0,[z0,z1,z2,z4,z940,z5]),(0,[z0,z1,z2,z941,z5,z6]),(0,[z0,z1,z2,z942,z5,z6]),(0,[z139,z80,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z943,z6])],[(0,[z0,z1,z2,z944,z5,z6]),(0,[z0,z1,z4,z945,z5,z6]),(0,[z0,z946,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z947,z6]),(0,[z0,z43,z1,z2,z4,z372])],[(0,[z0,z1,z2,z4,z948,z6]),(0,[z0,z1,z2,z4,z949,z6]),(0,[z0,z1,z676,z4,z69,z6]),(1,[z0,z298,z90,z5,z6]),(0,[z0,z1,z2,z4,z98,z671]),(0,[z0,z1,z2,z4,z5,z950]),(0,[z0,z951,z2,z4,z5,z6]),(0,[z0,z1,z2,z524,z5,z41]),(0,[z0,z1,z2,z508,z233,z6])]],
   [[(0,[z0,z1,z2,z952,z5,z6]),(0,[z38,z294,z2,z4,z5,z202]),(0,[z0,z68,z2,z73,z5,z6]),(0,[z0,z1,z953,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z954]),(0,[z0,z1,z2,z5,z6,z955]),(0,[z0,z1,z13,z4,z5,z6]),(0,[z0,z2,z4,z5,z956,z6]),(0,[z1,z2,z4,z788,z5,z6]),(0,[z0,z1,z957,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z958]),(0,[z60,z199,z61,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z959]),(0,[z0,z72,z1,z2,z787,z6])],[(0,[z0,z1,z4,z5,z6,z960]),(0,[z0,z56,z217,z1,z5,z6]),(0,[z1,z2,z4,z5,z763,z31]),(0,[z139,z1,z4,z5,z33,z6]),(0,[z0,z1,z2,z4,z961,z6]),(0,[z0,z962,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z963]),(0,[z0,z1,z4,z5,z964,z6]),(0,[z0,z1,z965,z4,z5,z6])],[(0,[z0,z966,z2,z4,z5,z6]),(0,[z0,z1,z967,z4,z5,z6]),(0,[z0,z81,z1,z75,z4,z6]),(0,[z0,z43,z1,z4,z5,z730]),(0,[z0,z1,z2,z968,z5,z6])],[(0,[z0,z2,z4,z5,z99,z472]),(0,[z0,z1,z969,z4,z5,z6]),(0,[z0,z1,z2,z4,z449,z99]),(0,[z0,z510,z2,z5,z84,z6]),(0,[z0,z1,z970,z4,z5,z6]),(0,[z0,z229,z1,z2,z244,z5]),(0,[z0,z1,z2,z98,z52,z41])],[(0,[z0,z1,z2,z4,z971,z6]),(0,[z0,z972,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z233,z114]),(0,[z0,z1,z2,z4,z745,z5])]],
   [[(0,[z0,z80,z373,z4,z5,z6]),(0,[z0,z1,z289,z4,z603,z5]),(0,[z0,z973,z2,z4,z5,z6])],[(0,[z0,z296,z2,z4,z95,z6]),(0,[z0,z669,z1,z154,z5,z6]),(0,[z0,z1,z45,z481,z5,z6])],[(0,[z38,z442,z2,z4,z5,z6]),(0,[z0,z974,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z975,z5]),(0,[z1,z2,z788,z151,z5,z6]),(0,[z0,z1,z2,z4,z5,z763]),(0,[z0,z22,z510,z1,z5,z6]),(0,[z0,z173,z1,z44,z4,z6]),(0,[z0,z81,z1,z282,z135,z6]),(0,[z0,z1,z2,z976,z5,z6])],[(0,[z60,z212,z1,z4,z5,z6]),(0,[z0,z92,z4,z269,z5,z6]),(0,[z0,z1,z2,z4,z977,z6])],[(0,[z0,z1,z978,z4,z5,z6]),(0,[z0,z2,z4,z95,z753,z6]),(0,[z0,z1,z2,z4,z979,z6])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z47,z0,z153,z1,z4,z5])],[(0,[z0,z1,z2,z4,z980,z6]),(0,[z0,z1,z2,z4,z981,z6]),(0,[z0,z1,z2,z4,z5,z982]),(0,[z0,z173,z1,z150,z2,z6]),(0,[z0,z1,z101,z806,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z983,z6])],[(0,[z0,z1,z2,z984,z5,z6]),(0,[z0,z1,z63,z4,z209,z6]),(0,[z0,z1,z2,z985,z5,z6]),(0,[z0,z1,z2,z4,z98,z25])],[(0,[z38,z294,z2,z4,z5,z262]),(0,[z42,z2,z8,z401,z5,z6]),(0,[z0,z1,z2,z4,z5,z986]),(0,[z0,z43,z1,z4,z225,z67])],[(0,[z0,z987,z2,z4,z5,z6]),(0,[z668,z0,z1,z2,z4,z98]),(0,[z0,z1,z988,z4,z5,z6]),(0,[z0,z1,z2,z989,z5,z6]),(0,[z0,z1,z990,z4,z5,z6])],[(0,[z0,z217,z1,z4,z186,z5]),(0,[z0,z191,z2,z71,z5,z6]),(0,[z139,z226,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z991,z5])],[(0,[z0,z1,z2,z992,z5,z6]),(0,[z0,z1,z2,z806,z5,z6])],[(0,[z285,z217,z1,z4,z54,z6]),(0,[z0,z22,z4,z5,z84,z6])],[(0,[z38,z294,z2,z4,z277,z6]),(0,[z285,z2,z4,z221,z54,z6]),(0,[z1,z2,z4,z104,z810,z6]),(0,[z0,z1,z993,z4,z5,z6]),(0,[z0,z81,z1,z4,z244,z135]),(0,[z0,z1,z2,z4,z524,z169])]],
   [[(0,[z0,z994,z2,z4,z5,z6]),(0,[z0,z2,z4,z300,z221,z5]),(0,[z139,z226,z2,z4,z5,z6]),(0,[z0,z1,z2,z995,z5,z6]),(0,[z0,z996,z1,z2,z5,z6]),(0,[z0,z43,z1,z2,z238,z5])],[(0,[z0,z92,z2,z4,z186,z5]),(0,[z0,z315,z2,z4,z152,z6]),(0,[z0,z133,z2,z4,z5,z99]),(1,[z0,z2,z4,z5,z732]),(0,[z0,z1,z290,z2,z4,z244]),(0,[z0,z1,z2,z4,z5,z21]),(0,[z0,z997,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z730,z67])],[(0,[z0,z22,z1,z4,z5,z6]),(0,[z285,z1,z2,z4,z186,z54]),(0,[z327,z1,z2,z4,z152,z31]),(0,[z0,z1,z2,z306,z5,z6]),(0,[z0,z153,z1,z2,z4,z404])],[(0,[z0,z1,z2,z4,z998,z6]),(0,[z0,z1,z2,z999,z5,z6]),(0,[z0,z217,z1,z231,z5,z6]),(0,[z0,z1,z4,z1000,z5,z6]),(0,[z0,z1001,z1,z2,z5,z6])],[(0,[z0,z50,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z763]),(0,[z0,z1,z2,z1002,z5,z6]),(0,[z0,z1,z2,z4,z98,z82])],[(0,[z0,z1,z2,z1003,z5,z6]),(0,[z0,z32,z90,z154,z5,z6]),(0,[z0,z1,z2,z4,z5,z1004]),(0,[z0,z94,z2,z306,z95,z6])],[(0,[z0,z1,z2,z5,z1005,z6]),(0,[z0,z1,z2,z4,z1006,z6])]],
   [[(0,[z0,z1,z2,z1007,z5,z6]),(0,[z38,z294,z2,z4,z304,z6]),(0,[z0,z1,z150,z149,z5,z6]),(0,[z0,z217,z1,z4,z300,z5])],[(0,[z0,z1,z136,z26,z5,z6]),(0,[z39,z2,z4,z5,z618,z6]),(0,[z0,z92,z2,z231,z5,z6]),(0,[z0,z1008,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z98,z97]),(0,[z0,z235,z1,z154,z5,z6]),(0,[z0,z1009,z2,z4,z5,z6])],[(0,[z0,z1,z762,z4,z5,z6]),(0,[z0,z1,z2,z4,z810,z6]),(0,[z0,z1,z2,z239,z5,z41])],[(0,[z0,z1,z2,z1010,z5,z6]),(0,[z0,z1,z2,z71,z5,z6]),(0,[z0,z298,z4,z90,z5,z6]),(0,[z0,z1,z2,z4,z1011,z6]),(0,[z0,z419,z2,z73,z5,z6]),(0,[z0,z1,z2,z4,z98,z113]),(0,[z0,z1,z2,z1012,z5,z6])],[(0,[z0,z315,z2,z4,z5,z99]),(0,[z0,z4,z5,z125,z84,z6]),(0,[z0,z43,z1,z4,z5,z680]),(0,[z0,z1,z2,z206,z5,z6])],[(0,[z0,z1,z1013,z4,z5,z6]),(0,[z1,z108,z762,z4,z5,z6]),(0,[z42,z1,z2,z788,z5,z6]),(0,[z0,z92,z2,z4,z300,z5])],[(0,[z0,z44,z373,z4,z5,z6]),(0,[z0,z1,z2,z4,z1014,z6]),(0,[z0,z1,z2,z4,z1015,z6]),(0,[z0,z1,z2,z4,z1016,z6]),(0,[z0,z1,z2,z4,z1017,z6]),(0,[z0,z1,z4,z1018,z5,z6])],[(0,[z0,z1,z4,z5,z6,z1019]),(0,[z0,z1,z2,z1020,z5,z6]),(0,[z0,z1,z2,z788,z5,z6]),(0,[z0,z1021,z1,z2,z5,z6]),(0,[z0,z1,z1022,z4,z5,z6]),(0,[z0,z547,z76,z1,z2,z5]),(0,[z0,z1,z2,z4,z98,z128]),(0,[z0,z1,z2,z238,z86,z169])]],
   [[(0,[z0,z315,z2,z4,z5,z202]),(0,[z0,z1023,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1024,z6]),(0,[z0,z1,z2,z380,z52,z6])],[(0,[z7,z531,z1,z2,z5,z6]),(0,[z0,z1025,z2,z4,z5,z6]),(0,[z139,z0,z226,z4,z5,z6]),(0,[z0,z245,z44,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z280]),(1,[z0,z1,z2,z4,z745])],[(0,[z0,z2,z4,z5,z99,z202]),(0,[z0,z1,z2,z4,z1026,z6]),(0,[z0,z1,z28,z154,z5,z6])],[(0,[z0,z1,z2,z4,z5,z301]),(0,[z0,z76,z178,z2,z5,z6]),(0,[z0,z1,z2,z4,z98,z141]),(0,[z0,z1,z2,z49,z5,z41])],[(0,[z0,z1,z1027,z4,z5,z6]),(0,[z0,z1028,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z1029,z6]),(0,[z0,z1030,z2,z4,z5,z6]),(0,[z0,z2,z5,z218,z84,z6]),(0,[z0,z94,z2,z4,z95,z280]),(0,[z0,z1,z2,z4,z1031,z6])],[(0,[z0,z1,z2,z1032,z5,z6]),(0,[z0,z1,z2,z4,z5,z1033]),(0,[z0,z567,z44,z4,z5,z6]),(0,[z0,z433,z2,z4,z5,z6]),(0,[z0,z1,z2,z20,z24,z6]),(0,[z0,z1,z2,z265,z169,z6])],[(0,[z0,z1,z1034,z4,z5,z6]),(0,[z0,z1,z4,z69,z1017,z6])],[(0,[z0,z1,z165,z206,z5,z6]),(0,[z0,z133,z2,z206,z5,z99]),(0,[z0,z1,z150,z806,z5,z6])]],
   [[(0,[z39,z2,z4,z641,z5,z6]),(0,[z0,z1,z2,z5,z1035,z6]),(0,[z0,z58,z2,z4,z5,z59]),(0,[z0,z229,z1,z2,z5,z6])],[(0,[z38,z294,z2,z3,z5,z6]),(0,[z1,z762,z2,z4,z5,z6]),(0,[z139,z1,z61,z4,z5,z6]),(0,[z0,z1,z2,z1036,z5,z6]),(0,[z0,z2,z4,z5,z6,z732])],[(0,[z0,z1037,z1,z4,z5,z6]),(0,[z0,z1038,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z33,z730]),(0,[z0,z1,z2,z49,z233,z6])],[(0,[z0,z1039,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z757]),(0,[z0,z1,z2,z4,z372,z77])],[(0,[z0,z1,z2,z26,z5,z202])],[(0,[z390,z0,z226,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1040]),(0,[z0,z1,z2,z1041,z5,z6]),(0,[z0,z1,z2,z1042,z5,z6]),(0,[z0,z1043,z2,z4,z5,z6]),(0,[z0,z81,z1,z4,z135,z6]),(0,[z0,z81,z1,z2,z4,z114])],[(0,[z0,z1,z2,z4,z5,z1044]),(0,[z0,z1,z2,z4,z5,z1045]),(0,[z0,z1,z2,z4,z5,z1046]),(0,[z0,z1,z2,z4,z5,z1047]),(0,[z0,z1,z2,z4,z98,z181]),(0,[z0,z315,z510,z2,z5,z6]),(0,[z0,z1,z63,z4,z329,z6]),(0,[z0,z1,z2,z330,z5,z282]),(0,[z0,z1,z2,z5,z1048,z6])],[(0,[z0,z1,z2,z4,z5,z1049]),(0,[z0,z1,z1050,z4,z5,z6]),(0,[z0,z1,z1051,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1052]),(0,[z0,z176,z2,z4,z95,z6]),(0,[z0,z153,z1,z2,z4,z5])]],
   [[(0,[z0,z1,z4,z269,z5,z6]),(0,[z0,z1053,z2,z4,z5,z6]),(0,[z0,z1,z2,z306,z5,z301]),(0,[z0,z1054,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1055,z5,z6]),(0,[z0,z1,z2,z4,z570,z169]),(0,[z0,z1,z2,z1056,z5,z6]),(0,[z0,z1,z335,z306,z5,z6]),(0,[z0,z1,z2,z86,z265,z169])],[(0,[z0,z1057,z2,z4,z5,z6]),(0,[z47,z1,z4,z490,z5,z6]),(0,[z0,z80,z2,z326,z5,z6]),(0,[z0,z1058,z2,z4,z5,z6])],[(0,[z0,z1059,z1,z2,z5,z6]),(0,[z285,z0,z1,z2,z4,z300]),(0,[z0,z1,z1060,z4,z5,z6])],[(0,[z38,z294,z373,z4,z5,z6])],[(0,[z38,z138,z294,z4,z5,z6]),(0,[z60,z1,z155,z4,z5,z6]),(0,[z0,z92,z56,z2,z5,z6]),(0,[z327,z0,z1,z2,z4,z449]),(0,[z0,z133,z2,z4,z5,z732]),(0,[z0,z229,z1,z2,z330,z5])],[(0,[z0,z68,z2,z3,z5,z6]),(0,[z0,z1,z2,z4,z1061,z6]),(0,[z0,z4,z269,z221,z5,z6]),(0,[z116,z1,z2,z4,z337,z6])],[(0,[z0,z1,z2,z4,z1062,z6]),(0,[z0,z1,z2,z1063,z5,z6]),(0,[z0,z1,z2,z192,z5,z6]),(0,[z0,z1064,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z449,z6]),(0,[z0,z2,z4,z152,z84,z6]),(0,[z0,z1,z5,z218,z125,z6]),(0,[z0,z205,z2,z4,z5,z99]),(1,[z0,z1,z2,z787,z6]),(0,[z0,z1,z2,z4,z745,z98])],[(0,[z148,z808,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1065]),(0,[z0,z1,z2,z1066,z5,z6]),(0,[z0,z1,z2,z481,z5,z280]),(0,[z0,z1,z150,z101,z5,z6]),(0,[z0,z81,z1,z4,z1017,z6]),(0,[z599,z0,z1,z2,z5,z77])],[(0,[z0,z2,z4,z1067,z5,z6]),(0,[z0,z1,z2,z4,z5,z1068]),(0,[z1069,z1,z2,z4,z5,z6]),(0,[z0,z2,z298,z90,z5,z6]),(0,[z0,z1,z2,z1070,z5,z6]),(0,[z0,z1,z2,z1071,z5,z6])],[(0,[z0,z1,z1072,z4,z5,z6]),(0,[z0,z1,z1073,z4,z5,z6]),(1,[z0,z1,z4,z1017,z6])],[(0,[z0,z1,z2,z134,z5,z6]),(0,[z0,z74,z2,z4,z753,z6]),(0,[z0,z1,z435,z2,z4,z98])],[(0,[z0,z1,z2,z4,z1074,z6]),(0,[z0,z1,z2,z4,z5,z1075]),(0,[z0,z1,z2,z4,z86,z416])],[(0,[z0,z1,z2,z26,z5,z262]),(0,[z0,z1,z2,z4,z1076,z6]),(0,[z0,z1,z2,z4,z5,z1077]),(0,[z7,z1,z2,z151,z5,z6]),(0,[z0,z11,z2,z90,z5,z6]),(0,[z0,z1,z2,z1078,z5,z6])],[(0,[z0,z707,z32,z4,z5,z6]),(0,[z410,z0,z1,z154,z5,z6]),(0,[z0,z153,z1,z2,z90,z5]),(0,[z0,z1,z335,z4,z5,z280])]],
   [[(0,[z0,z1,z2,z1079,z5,z6]),(0,[z0,z1,z2,z1080,z5,z6]),(0,[z60,z0,z199,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1081]),(0,[z0,z1,z1082,z4,z5,z6]),(0,[z0,z1,z2,z354,z5,z6])],[(0,[z0,z1,z1083,z4,z5,z6]),(0,[z0,z1,z2,z4,z372,z41]),(0,[z0,z1,z2,z4,z98,z87])],[(0,[z38,z0,z2,z71,z5,z6]),(0,[z60,z1,z61,z4,z5,z6]),(0,[z0,z1,z2,z4,z1084,z6]),(0,[z0,z1,z2,z4,z1085,z5]),(0,[z0,z1,z2,z1086,z5,z6])],[(0,[z0,z1,z2,z26,z277,z6]),(0,[z0,z2,z4,z95,z304,z6]),(0,[z0,z1,z2,z1087,z5,z6]),(0,[z0,z1,z4,z5,z33,z659]),(0,[z0,z1,z2,z233,z568,z6]),(0,[z0,z1,z2,z5,z6,z1088]),(0,[z0,z1089,z2,z4,z5,z6]),(0,[z0,z1,z2,z239,z5,z757])],[(0,[z0,z1,z136,z4,z5,z202]),(1,[z1,z2,z4,z5,z763]),(0,[z0,z359,z32,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1090,z6]),(0,[z0,z1,z2,z231,z5,z6]),(0,[z0,z217,z4,z221,z5,z6]),(0,[z0,z22,z1,z4,z449,z6]),(0,[z0,z1,z2,z4,z372,z6])],[(0,[z0,z1,z2,z4,z1091,z5]),(0,[z0,z1,z1092,z4,z5,z6]),(0,[z0,z1,z4,z1093,z5,z6]),(0,[z1,z2,z4,z5,z810,z6]),(0,[z0,z1094,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1095,z6]),(0,[z0,z1,z2,z4,z6,z1096]),(0,[z0,z1,z2,z5,z787,z6]),(0,[z0,z1097,z1,z4,z5,z6])],[(0,[z1,z808,z2,z4,z5,z6]),(0,[z0,z534,z1,z154,z5,z6]),(0,[z0,z106,z2,z4,z5,z59]),(0,[z0,z1,z165,z134,z5,z6]),(0,[z0,z133,z2,z134,z5,z99])]],
   [[(0,[z0,z1,z1098,z4,z5,z6]),(0,[z1,z2,z4,z810,z54,z6]),(0,[z1099,z1,z2,z4,z5,z6]),(0,[z0,z191,z707,z4,z5,z6]),(0,[z0,z1,z150,z5,z160,z6])],[(0,[z0,z1,z1100,z4,z5,z6]),(0,[z0,z1,z2,z4,z300,z5]),(0,[z0,z1,z2,z1101,z5,z6])],[(0,[z0,z1,z2,z1102,z5,z6]),(0,[z0,z66,z1,z289,z2,z5])],[(0,[z38,z44,z108,z4,z5,z6]),(0,[z0,z1,z2,z1103,z5,z6]),(0,[z0,z1104,z2,z4,z5,z6]),(0,[z0,z1,z4,z1017,z135,z6])],[(0,[z0,z1,z2,z4,z1105,z6]),(0,[z0,z1,z2,z26,z304,z6]),(0,[z47,z1,z4,z689,z5,z6]),(0,[z47,z0,z173,z1,z4,z6]),(0,[z0,z1,z4,z152,z125,z6]),(0,[z0,z1,z1106,z4,z5,z6]),(0,[z0,z94,z2,z4,z95,z6]),(0,[z0,z1,z2,z5,z6,z254])],[(0,[z0,z510,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z1107,z6])],[(0,[z0,z1,z1108,z4,z5,z6]),(0,[z0,z1,z2,z4,z1109,z6]),(0,[z619,z1,z2,z151,z5,z6]),(0,[z0,z1,z4,z186,z269,z5]),(0,[z0,z1,z2,z1110,z5,z6]),(0,[z0,z22,z1,z5,z218,z6]),(0,[z0,z1111,z2,z4,z5,z6])],[]],
   [[(0,[z0,z1,z73,z441,z5,z6]),(0,[z0,z1,z2,z4,z1112,z6]),(0,[z0,z534,z32,z4,z5,z6]),(0,[z0,z560,z2,z90,z5,z6]),(0,[z0,z1,z2,z34,z5,z41]),(0,[z0,z235,z153,z1,z154,z5]),(0,[z0,z173,z1,z2,z4,z6]),(0,[z0,z1,z4,z5,z1017,z6])],[(0,[z60,z50,z61,z4,z5,z6]),(0,[z0,z1,z32,z71,z5,z6]),(0,[z0,z153,z1,z32,z4,z5])],[(0,[z0,z1,z2,z4,z1113,z5])],[(0,[z0,z235,z173,z1,z154,z6]),(0,[z0,z76,z1,z2,z219,z6])],[(0,[z0,z1,z2,z4,z5,z1114]),(0,[z0,z1,z165,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1115]),(0,[z0,z1,z2,z4,z5,z1116]),(0,[z0,z43,z1,z4,z672,z5])],[(0,[z0,z1,z1117,z4,z5,z6]),(0,[z0,z1,z2,z4,z209,z99]),(0,[z1118,z1,z2,z4,z5,z6])],[(0,[z0,z1,z136,z4,z5,z262]),(0,[z0,z315,z2,z4,z5,z6]),(0,[z0,z1119,z1,z2,z5,z6]),(0,[z0,z2,z4,z5,z1120,z6]),(0,[z42,z1,z13,z8,z5,z6]),(0,[z285,z92,z2,z4,z54,z6]),(0,[z0,z226,z32,z196,z5,z6]),(0,[z0,z1,z2,z4,z330,z5]),(0,[z0,z1,z2,z86,z169,z192])],[(0,[z0,z1,z2,z4,z1121,z6]),(0,[z0,z1,z1122,z4,z5,z6]),(0,[z0,z1,z2,z4,z1123,z6]),(0,[z0,z1,z707,z4,z5,z6]),(0,[z0,z1,z2,z4,z1124,z5]),(0,[z0,z1,z290,z4,z69,z6]),(0,[z0,z1,z290,z2,z4,z114])]],
   [[(0,[z0,z1,z2,z1125,z5,z6]),(0,[z0,z1,z1126,z2,z4,z6])],[(0,[z0,z2,z4,z1127,z5,z6]),(0,[z0,z191,z653,z4,z5,z6]),(0,[z0,z1,z2,z239,z372,z41])],[(0,[z47,z1,z108,z4,z5,z6]),(0,[z7,z1,z2,z788,z5,z6]),(0,[z0,z72,z1,z2,z5,z21]),(0,[z0,z1128,z1,z4,z5,z6])],[(0,[z0,z1,z136,z4,z277,z6]),(0,[z0,z1,z2,z4,z1129,z5]),(0,[z0,z1130,z2,z4,z5,z6]),(0,[z0,z1131,z1,z2,z5,z6]),(1,[z1,z2,z4,z810,z6]),(0,[z0,z1,z2,z152,z218,z6])],[(0,[z0,z1,z2,z4,z449,z59])],[(0,[z0,z1,z2,z4,z5,z1132]),(0,[z0,z1,z2,z1133,z4,z5])],[(0,[z0,z226,z373,z4,z5,z6]),(0,[z0,z1,z1134,z4,z5,z6]),(0,[z0,z1,z2,z4,z1135,z5]),(0,[z0,z81,z1,z2,z354,z6]),(0,[z0,z1,z2,z233,z219,z6])],[(0,[z1,z2,z18,z4,z5,z6]),(0,[z47,z0,z1,z71,z5,z6]),(0,[z0,z1,z2,z4,z1136,z6]),(0,[z0,z2,z4,z5,z1137,z6]),(0,[z0,z1,z2,z4,z1138,z5]),(0,[z0,z133,z165,z4,z5,z99]),(0,[z0,z1,z289,z4,z5,z33]),(0,[z0,z1,z2,z188,z5,z77])]],
   [[(0,[z0,z2,z171,z90,z5,z6]),(0,[z39,z808,z2,z4,z5,z6]),(0,[z0,z1,z2,z1139,z5,z6]),(0,[z0,z1,z1140,z4,z5,z6]),(0,[z0,z173,z1,z2,z90,z6])],[(0,[z0,z2,z4,z5,z84,z6]),(0,[z340,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z481,z5,z6]),(0,[z0,z1141,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z52,z114])],[(0,[z0,z1,z2,z4,z1142,z6]),(0,[z0,z226,z627,z4,z5,z6]),(0,[z0,z1,z1143,z4,z5,z6]),(0,[z0,z2,z4,z1144,z5,z6])],[(0,[z0,z1,z2,z4,z5,z1145]),(0,[z42,z1,z2,z8,z5,z6]),(0,[z0,z1146,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1147,z5]),(0,[z0,z1148,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1149]),(0,[z0,z1,z290,z4,z1017,z6]),(0,[z0,z1,z2,z5,z6,z757])],[(0,[z0,z1,z136,z4,z304,z6]),(0,[z0,z1150,z1,z2,z5,z6]),(0,[z0,z1,z2,z1151,z5,z6]),(0,[z0,z315,z22,z4,z5,z6]),(0,[z0,z1,z2,z4,z1152,z6]),(0,[z0,z43,z66,z1,z5,z67]),(0,[z0,z1,z2,z4,z745,z87])],[(0,[z0,z1,z2,z4,z5,z1153]),(0,[z0,z1,z2,z3,z304,z6]),(0,[z0,z1,z2,z4,z1154,z5]),(0,[z0,z1,z2,z4,z1155,z6]),(0,[z327,z22,z1,z4,z5,z31]),(0,[z0,z235,z1,z210,z154,z5]),(0,[z0,z1156,z1,z4,z5,z6])],[(0,[z1,z2,z1157,z4,z5,z6]),(0,[z0,z1158,z1,z4,z5,z6]),(0,[z1159,z1,z2,z4,z5,z6])],[(0,[z139,z1,z108,z4,z5,z6]),(0,[z0,z68,z2,z90,z5,z6]),(0,[z0,z1,z335,z4,z5,z6]),(0,[z0,z1160,z1,z2,z5,z6]),(0,[z0,z1,z298,z73,z5,z6]),(0,[z0,z1,z2,z4,z1161,z6]),(0,[z0,z1,z2,z239,z5,z399]),(0,[z0,z1,z4,z5,z1162,z6])]],
   [[(0,[z0,z1,z373,z26,z5,z6]),(0,[z0,z176,z2,z4,z5,z99]),(0,[z0,z1163,z2,z4,z5,z6]),(0,[z0,z72,z682,z1,z2,z6])],[(0,[z39,z0,z138,z4,z5,z6]),(0,[z285,z1,z4,z269,z54,z6]),(0,[z0,z1,z2,z1164,z5,z6]),(0,[z0,z44,z707,z4,z5,z6]),(0,[z0,z94,z2,z4,z95,z301]),(0,[z0,z1,z1165,z4,z5,z6])],[(0,[z0,z1,z242,z4,z5,z33]),(0,[z0,z94,z335,z4,z95,z6])],[(0,[z808,z294,z2,z4,z5,z6]),(0,[z0,z1166,z1,z2,z4,z6]),(0,[z327,z1,z2,z4,z5,z763]),(0,[z0,z1,z2,z4,z1167,z6]),(0,[z0,z1,z2,z1168,z5,z6]),(0,[z0,z1,z2,z4,z5,z1169])],[(0,[z39,z2,z4,z382,z5,z6]),(0,[z60,z121,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1170]),(0,[z0,z224,z2,z90,z5,z6]),(0,[z0,z74,z2,z4,z55,z6])],[(0,[z0,z1171,z1,z2,z5,z6]),(0,[z0,z1,z1172,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1173]),(0,[z0,z1174,z2,z4,z5,z6]),(0,[z0,z66,z1,z2,z5,z6]),(1,[z0,z1,z806,z5,z6]),(0,[z0,z1,z290,z4,z356,z6])],[(0,[z0,z1,z2,z4,z277,z202]),(0,[z0,z808,z2,z4,z5,z6]),(0,[z0,z1,z2,z1175,z5,z6]),(0,[z1,z2,z8,z788,z5,z6]),(0,[z0,z1,z2,z20,z787,z6])],[(0,[z60,z0,z153,z1,z4,z5]),(0,[z0,z1176,z2,z4,z5,z6]),(0,[z0,z1,z1177,z4,z5,z6]),(0,[z0,z1,z2,z4,z753,z6]),(0,[z0,z1178,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z373,z4,z304,z6]),(0,[z0,z1179,z1,z4,z5,z6]),(0,[z0,z1,z45,z306,z5,z6]),(0,[z0,z43,z1,z701,z4,z5])],[(0,[z38,z294,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1180]),(0,[z0,z1,z2,z911,z5,z6]),(0,[z0,z68,z13,z4,z5,z6]),(0,[z285,z1,z2,z4,z634,z6]),(0,[z0,z1,z1181,z4,z5,z6])],[(0,[z0,z1,z2,z1182,z5,z6]),(0,[z60,z0,z173,z1,z4,z6]),(0,[z0,z1,z2,z4,z1183,z6]),(0,[z0,z510,z1,z5,z125,z6]),(1,[z0,z32,z71,z5,z6]),(0,[z0,z173,z1,z32,z4,z6])],[(0,[z0,z1,z2,z4,z5,z1184]),(0,[z0,z1,z1185,z4,z5,z6]),(0,[z0,z92,z2,z4,z55,z6]),(0,[z0,z1,z4,z300,z269,z5]),(0,[z0,z1,z2,z1186,z5,z6]),(0,[z0,z1,z63,z134,z5,z6]),(0,[z0,z1,z1187,z4,z5,z6]),(0,[z0,z1,z2,z4,z169,z745])],[(0,[z38,z627,z2,z4,z5,z6]),(0,[z1188,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z1189,z5,z6]),(0,[z0,z1,z2,z4,z1190,z6]),(0,[z0,z1,z2,z1191,z5,z6])],[(0,[z0,z1,z136,z3,z5,z6]),(0,[z0,z1,z1192,z4,z5,z6]),(0,[z0,z1,z2,z4,z1193,z5]),(0,[z0,z1,z4,z5,z125,z6]),(0,[z0,z1,z2,z4,z5,z1194]),(0,[z0,z235,z178,z154,z5,z6])],[(0,[z0,z1195,z2,z4,z5,z6]),(0,[z0,z153,z1,z2,z73,z5])],[(0,[z0,z1,z2,z4,z304,z202]),(0,[z0,z1,z1196,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1197]),(0,[z0,z153,z173,z1,z2,z4]),(0,[z0,z1,z2,z5,z41,z21])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 536) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 536).take 535) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1071).take 75) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1146)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [536, 535, 75] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 104).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 104).take 102).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 206).take 50).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [104, 102, 50] = true :=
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

end PEqualNP.Outside.L_meta_123197

theorem PEqualNP.Outside.L_meta_123197 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3937058816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3937058816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_123197.solve