import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123232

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
  Nat.testBit (4007717024 * 2 ^ 32 + 3940589728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x000838417506e155#64 ++ 0xefd878c3ff1fe3ff#64 : BitVec 128),
   (0x40cb8b1cbc6e2ccc#64 ++ 0x7def8f3cfcee3ccc#64 : BitVec 128),
   (0x013005ae0ab016aa#64 ++ 0xbff00fff0ff03fff#64 : BitVec 128),
   (0x2475d037d0fb40f0#64 ++ 0xc9fff03ff0ffc0f0#64 : BitVec 128),
   (0x133eeec000ddbb00#64 ++ 0xf17fffc000ffff00#64 : BitVec 128),
   (0x0ebf7ffbef000000#64 ++ 0x01bfffffff000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [11, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x000000001006e155 0xee400000001fe3ff

def z1 : W := mkw 0x0008384165000000 0x019878c3ff000000

def z2 : W := mkw 0x013005ae0ab016aa 0xbff00fff0ff03fff

def z3 : W := mkw 0x0ebf7ffbef000000 0x01bfffffff000000

def z4 : W := mkw 0x133eeec000ddbb00 0xf17fffc000ffff00

def z5 : W := mkw 0x2475d037d0fb40f0 0xc9fff03ff0ffc0f0

def z6 : W := mkw 0x40cb8b1cbc6e2ccc 0x7def8f3cfcee3ccc

def z7 : W := mkw 0x000838417506e155 0xefd878c3ff1fe3ff

def z8 : W := mkw 0x24493877f526e1f5 0xefd878ffff1fe3ff

def z9 : W := mkw 0x000838416504e115 0xa61078c30f11e33f

def z10 : W := mkw 0x000828402504a105 0x260008c00f00230f

def z11 : W := mkw 0x2040800410fb40f0 0xc840000000ffc0f0

def z12 : W := mkw 0x0034c00000d90000 0xc17ff00000ffc000

def z13 : W := mkw 0x04355033c0000000 0x01bff03ff0000000

def z14 : W := mkw 0x0100000400b016aa 0xbe40000000f03fff

def z15 : W := mkw 0x0a8a2a4025000000 0x0000000000000000

def z16 : W := mkw 0x0000100140000000 0x01987003f0000000

def z17 : W := mkw 0x000a8a00004c2800 0x716f8f0000ee3c00

def z18 : W := mkw 0x00418014906a00c0 0x49ef803cf0ee00c0

def z19 : W := mkw 0x2434502340914030 0x801070030011c030

def z20 : W := mkw 0x2ebf7ffbef914030 0x81bfffffff11c030

def z21 : W := mkw 0x247df877f5fb40f0 0xc9fff8ffffffc0f0

def z22 : W := mkw 0x1302068000001a00 0x1000070000001c00

def z23 : W := mkw 0x40c3831c88680c88 0x1027873c00e01c00

def z24 : W := mkw 0x41fb8fbebefe3eee 0xffff8ffffffe3fff

def z25 : W := mkw 0x003004a202000000 0x001000c303000000

def z26 : W := mkw 0x0000100150024050 0xefd878c3ff1fe3ff

def z27 : W := mkw 0x244df851f54fe155 0xefdff8c3ff1fe3ff

def z28 : W := mkw 0x00000026002000a0 0x0880003f000000f0

def z29 : W := mkw 0x40cbba51f54ee955 0xefdff8c3ff1fe3ff

def z30 : W := mkw 0x24355033c0914030 0x81bff03ff011c030

def z31 : W := mkw 0x130a2ec00004bb00 0x30000fc000003f00

def z32 : W := mkw 0x53ffefdcbcffbfcc 0xfdfffffcfcffffcc

def z33 : W := mkw 0x247df877d0ffe1f0 0xe9fff8fff0ffe3f0

def z34 : W := mkw 0x53ffcf9cbcff3ecc 0x7def8f3cfcee3ccc

def z35 : W := mkw 0x133ece8000dd3a00 0x716f8f0000ee3c00

def z36 : W := mkw 0x0134c48000d91200 0xf17fffc000ffff00

def z37 : W := mkw 0x00418010904a0040 0x400f8000f00e0000

def z38 : W := mkw 0x013004a602b016aa 0xbe5000c303f03fff

def z39 : W := mkw 0x110a8a0000ddbb00 0xf16f8f0000ffff00

def z40 : W := mkw 0x0000000000000000 0xafd008c30f1023ff

def z41 : W := mkw 0x008b0b18ac000000 0x01af8f3cfc000000

def z42 : W := mkw 0x408a2b482d04ad0d 0x36000fc00f003f0f

def z43 : W := mkw 0x2000000000914030 0x800000000011c030

def z44 : W := mkw 0x0e3474e343000000 0x001070c303000000

def z45 : W := mkw 0x133464c000919300 0x801070c00011c300

def z46 : W := mkw 0x0ebe7feb6f000000 0x00107fc30f000000

def z47 : W := mkw 0x40408004106e2ccc 0x7c40000000ee3ccc

def z48 : W := mkw 0x0eb777fbcb000000 0x0037f7ff03000000

def z49 : W := mkw 0x267ffef7d0fb40f0 0xc9fffffff0ffc0f0

def z50 : W := mkw 0x4ecffa51f54e2844 0x400ff000f00e0000

def z51 : W := mkw 0x000838416500c111 0x839878c3ff11c333

def z52 : W := mkw 0x40408000104e2844 0x40000000000e0000

def z53 : W := mkw 0x000838415006e150 0xe9d878c3f01fe3f0

def z54 : W := mkw 0x01383def7fb6f7ff 0xfff87fffffffffff

def z55 : W := mkw 0x40cbbb5dfd6eeddd 0xffffffffffffffff

def z56 : W := mkw 0x043555bbca000000 0x01bfffffff000000

def z57 : W := mkw 0x40cb8b1cbc6e2ccc 0x4c8f803cfc0e00cc

def z58 : W := mkw 0x133eefcc08fdbf88 0xfdfffffc0cffffcc

def z59 : W := mkw 0x4effffffff6e2ccc 0x7dffffffffee3ccc

def z60 : W := mkw 0x64ffdb3ffcff6cfc 0xfdffff3ffcfffcfc

def z61 : W := mkw 0x1108a84000ddbb00 0xf15878c000ffff00

def z62 : W := mkw 0x0000012e0a2004aa 0x0e80003f0f0000ff

def z63 : W := mkw 0x0130048000901200 0xb1700fc000f03f00

def z64 : W := mkw 0x1336c7ae0af91eaa 0x1027873c00e01c00

def z65 : W := mkw 0x053555bfcab016aa 0xbffffffffff03fff

def z66 : W := mkw 0x377ffef7d0fffbf0 0xf9fffffff0fffff0

def z67 : W := mkw 0x64cb9b3ffc6e6cfc 0x7def8f3ffcee3cfc

def z68 : W := mkw 0x4082030808000c08 0x1000070000001c00

def z69 : W := mkw 0x40408004106eeddd 0xfe40000000ffffff

def z70 : W := mkw 0x24411037d02240f0 0x0880003ff00000f0

def z71 : W := mkw 0x2445d011d04b4050 0x400ff000f00fc000

def z72 : W := mkw 0x00bb0fbaae000000 0x01bf8fffff000000

def z73 : W := mkw 0x0c81113bef000000 0x0080003fff000000

def z74 : W := mkw 0x40cb8b1cbc6e2ccc 0xffff8ffffffe3fff

def z75 : W := mkw 0x0000100150024050 0xc9d87003f01fc0f0

def z76 : W := mkw 0x41f387be8af81eaa 0xbff78fff0ff03fff

def z77 : W := mkw 0x2cc1113fff2240f0 0x0880003fff0000f0

def z78 : W := mkw 0x000838417506e155 0x40087000f00fc000

def z79 : W := mkw 0x0e8f7a51e5000000 0x000ff000f0000000

def z80 : W := mkw 0x063f7ef3c0000000 0x01bffffff0000000

def z81 : W := mkw 0x0e8f7b7bef000000 0x008ff03fff000000

def z82 : W := mkw 0x0aba2fea2f000000 0x01b00fff0f000000

def z83 : W := mkw 0x000030414100c111 0xafd078c30f11e3ff

def z84 : W := mkw 0x6040800410ff6cfc 0xfc40000000fffcfc

def z85 : W := mkw 0x0000000000000000 0xc1587000001fc000

def z86 : W := mkw 0x000030414100c111 0x821070c30311c333

def z87 : W := mkw 0x0008080034062044 0x6dc80800fc0e20cc

def z88 : W := mkw 0x133eefee0afdbfaa 0xf17ffffc00ffff00

def z89 : W := mkw 0x013004a202901222 0x0000000000000000

def z90 : W := mkw 0x0000010808000000 0x01a00f3c0c000000

def z91 : W := mkw 0x2575d5bfdafb56fa 0xffffffffffffffff

def z92 : W := mkw 0x418a0f882e043e0e 0x36000fc00f003f0f

def z93 : W := mkw 0x130aaec000ddbb00 0xf0400fc000ffff00

def z94 : W := mkw 0x0a0024c003000000 0x000000c003000000

def z95 : W := mkw 0x0000100175024055 0x0e800003ff0000ff

def z96 : W := mkw 0x000828400004a100 0xe15878c0001fe300

def z97 : W := mkw 0x1134c00000ddbb00 0xf17ff00000ffff00

def z98 : W := mkw 0x008a0b082c000000 0x00000f000c000000

def z99 : W := mkw 0x247fda37d0ff68f0 0xf9ffff3ff0fffcf0

def z100 : W := mkw 0x02bf6fd8ac000000 0x01bffffcfc000000

def z101 : W := mkw 0x01bb0fbeaeb016aa 0xbfff8ffffff03fff

def z102 : W := mkw 0x01383def6fb016aa 0xbff87ffffff03fff

def z103 : W := mkw 0x043d7873f506e155 0xeffff8ffff1fe3ff

def z104 : W := mkw 0x6475d037d0ff6cfc 0xfdfff03ff0fffcfc

def z105 : W := mkw 0x0c81113bff024055 0x0e80003fff0000ff

def z106 : W := mkw 0x123eea4000dda900 0xc17ff00000ffc000

def z107 : W := mkw 0x1fbffffbefddbb00 0xf1ffffffffffff00

def z108 : W := mkw 0x3ffffffffffffbf0 0xf9fffffffffffff0

def z109 : W := mkw 0x0e8b3ffbef000000 0x00800fffff000000

def z110 : W := mkw 0x013004a600b012a0 0xb9f00fff00f03ff0

def z111 : W := mkw 0x000a8a00004c2800 0x400f8000000e0000

def z112 : W := mkw 0x0000010c08200488 0x3de00f3c0ce03ccc

def z113 : W := mkw 0x0fbf7ffbef901222 0x83bfffffff100333

def z114 : W := mkw 0x023e6ec000000000 0x013fffc000000000

def z115 : W := mkw 0x0a8a2fc82f04a105 0x26000fc00f00230f

def z116 : W := mkw 0x0ebf7ffbff06e155 0xefffffffff1fe3ff

def z117 : W := mkw 0x2575c5be8af916aa 0x1027873c00e01c00

def z118 : W := mkw 0x0008180175066055 0x6fc80803ff0e20ff

def z119 : W := mkw 0x0000100150024050 0x40087000f00fc000

def z120 : W := mkw 0x2effffffffffe1f5 0xefffffffffffe3ff

def z121 : W := mkw 0x010005880a00160a 0x36000fc00f003f0f

def z122 : W := mkw 0x2ecffa51f54b4050 0x400ff000f00fc000

def z123 : W := mkw 0x0e3c7ce37706e155 0xefd878c3ff1fe3ff

def z124 : W := mkw 0x2400102340004030 0x0000000300000030

def z125 : W := mkw 0x0eb747ba8a000000 0x0027873c00000000

def z126 : W := mkw 0x1336c68000d91a00 0x1027870000e01c00

def z127 : W := mkw 0x40c3831c986a0cc8 0x59ef873cf0ee1cc0

def z128 : W := mkw 0x2475c03690fb00e0 0x49ef803cf0ee00c0

def z129 : W := mkw 0x2cf5d13ffffb40f0 0xc9fff03fffffc0f0

def z130 : W := mkw 0x000808003406e155 0xefc80800fc1fe3ff

def z131 : W := mkw 0x013005aa0a901200 0xb1f00fff0ff03f00

def z132 : W := mkw 0x0000000000000000 0x0000000000000000

def z133 : W := mkw 0x1336c68000d91a00 0xb1778fc000f03f00

def z134 : W := mkw 0x40c1011cbc2204cc 0x0c80003cfc0000cc

def z135 : W := mkw 0x0000000000000000 0x89d00003001000f0

def z136 : W := mkw 0x013005ae0ab016aa 0x11b00fff0fe01c00

def z137 : W := mkw 0x1334e4c000ddbb00 0xf05070c000ffff00

def z138 : W := mkw 0x0100010c08b016aa 0xbfe00f3c0cf03fff

def z139 : W := mkw 0x40cb8b1cac680c88 0x11af8f3cfce01c00

def z140 : W := mkw 0x2ef7d7bfdafb40f0 0xc9fff73ff0ffc0f0

def z141 : W := mkw 0x1f3474e343919300 0x801070c30311c300

def z142 : W := mkw 0x0a8a2fc82f000000 0x00000fc00f000000

def z143 : W := mkw 0x133efec175dffb55 0xffffffc3ffffffff

def z144 : W := mkw 0x013005ae0ab016aa 0x36200ffc0fe03f0f

def z145 : W := mkw 0x2ffffffffffb56fa 0xffffffffffffffff

def z146 : W := mkw 0x0ebf7ef3e7000000 0x001ff0c3f3000000

def z147 : W := mkw 0x3140800410fffbf0 0xf840000000fffff0

def z148 : W := mkw 0x1fbffffbffdffb55 0xffffffffffffffff

def z149 : W := mkw 0x0fbf7ffbef00160a 0x37bfffffff003f0f

def z150 : W := mkw 0x013a8e8000dc3a00 0xf17f8fc000fe3f00

def z151 : W := mkw 0x013004a202901222 0x821000c303100333

def z152 : W := mkw 0x120eea40004da900 0x716fff0000effc00

def z153 : W := mkw 0x008b0b18bc062044 0x6def8f3cfc0e20cc

def z154 : W := mkw 0x0000000400200488 0x3c40000000e03ccc

def z155 : W := mkw 0x40ca8b0c3c6e2ccc 0x7c400f000cee3ccc

def z156 : W := mkw 0x003005aa0a000000 0x01b00fff0f000000

def z157 : W := mkw 0x000030414100c111 0x000070000001c000

def z158 : W := mkw 0x247df877f5ffe1f5 0xeffff8ffffffe3ff

def z159 : W := mkw 0x000838417506e155 0xe15878c0f01fe300

def z160 : W := mkw 0x120eea40004da900 0x400ff000000fc000

def z161 : W := mkw 0x0e87421080000000 0x0007800000000000

def z162 : W := mkw 0x00419015d06a40d0 0xc9fff03ff0ffc0f0

def z163 : W := mkw 0x000838417506e155 0xee487000f01fe3ff

def z164 : W := mkw 0x000010017506e155 0xeec00003ff1fe3ff

def z165 : W := mkw 0x013005ae1ab6f7ff 0xfff00fff0fffffff

def z166 : W := mkw 0x0000100150024050 0x08800003f00000f0

def z167 : W := mkw 0x2575c5be8af916aa 0xbff78fff0ff03fff

def z168 : W := mkw 0x0fbf7fffefb016aa 0xbffffffffff03fff

def z169 : W := mkw 0x2140800410fb56fa 0xfe40000000ffffff

def z170 : W := mkw 0x0041811c986a04c8 0x7def8f3cfcee3ccc

def z171 : W := mkw 0x010005ae0a2016aa 0x3e800fff0f003fff

def z172 : W := mkw 0x2eff7fffff2240f0 0x09bfffffff0000f0

def z173 : W := mkw 0x408a0b082c042c0c 0x34000f000c003c0c

def z174 : W := mkw 0x01382cc00094b300 0xf1787fc000ffff00

def z175 : W := mkw 0x133eefee0afdbfaa 0xffffffff0fffffff

def z176 : W := mkw 0x01083dc97f06f75f 0xffd87fc3ff1fffff

def z177 : W := mkw 0x133464c000919300 0xb1707fc000f1ff00

def z178 : W := mkw 0x133e6ec00004bb00 0x313fffc000003f00

def z179 : W := mkw 0x0ebf4fbaae000000 0x01af8f3cfc000000

def z180 : W := mkw 0x133efec141ddfb11 0xf37fffc303ffff33

def z181 : W := mkw 0x41cb8f9cbe6e3ece 0x7fef8ffcffee3fcf

def z182 : W := mkw 0x373474e34091d330 0x801070c30011c330

def z183 : W := mkw 0x133c7cc17597f355 0xefd878c3ff1fe3ff

def z184 : W := mkw 0x41fbbffffffeffff 0xffffffffffffffff

def z185 : W := mkw 0x0c81113fef2004aa 0x0e80003fff0000ff

def z186 : W := mkw 0x0ebf7ed1e5000000 0x013fffc0f0000000

def z187 : W := mkw 0x0030002600b000a0 0x89f0003f00f000f0

def z188 : W := mkw 0x40cb8a10b44e2844 0x400f8000f00e0000

def z189 : W := mkw 0x2070802610fb40f0 0xc9f0003f00ffc0f0

def z190 : W := mkw 0x40c1811cbc6e2ccc 0x7cc0003cfcee3ccc

def z191 : W := mkw 0x408a8b082c4c2c0c 0x756f8f000cee3c0c

def z192 : W := mkw 0x1100800000ddbb00 0xf040000000ffff00

def z193 : W := mkw 0x0435403280000000 0x0027803c00000000

def z194 : W := mkw 0x00408004106a00c0 0x4840000000ee00c0

def z195 : W := mkw 0x004b8a14906e28c0 0x79ef8f3cf0ee3cc0

def z196 : W := mkw 0x2effffffeff900a0 0x01bfffffffe00000

def z197 : W := mkw 0x023e6ec00004a100 0xe17fffc0001fe300

def z198 : W := mkw 0x013005ae0ab016aa 0x1020073c00e01c00

def z199 : W := mkw 0x0a8207880a000000 0x0000070000000000

def z200 : W := mkw 0x0034400000000000 0x013ff00000000000

def z201 : W := mkw 0x0eb575fbef000000 0x009070ffff000000

def z202 : W := mkw 0x64c1113ffc2244fc 0x0c80003ffc0000fc

def z203 : W := mkw 0x0100000400b016aa 0xbfd008c30ff03fff

def z204 : W := mkw 0x000828400004a100 0xefd878c30f1fe3ff

def z205 : W := mkw 0x133a2fee0ab4bfaa 0xbff00fff0ff03fff

def z206 : W := mkw 0x0eb747ba8a000000 0x01b78fff0f000000

def z207 : W := mkw 0x2475c03680f900a0 0x89f7803f00f000f0

def z208 : W := mkw 0x2475f077d1fbc1f1 0xcbfff0fff3ffc3f3

def z209 : W := mkw 0x133eefea0addbb00 0xf1ffffff0fffff00

def z210 : W := mkw 0x1130848000ddbb00 0xf1700fc000ffff00

def z211 : W := mkw 0x1336c68000d91a00 0xd17ff70000ffdc00

def z212 : W := mkw 0x0004c00000490000 0x400ff000000fc000

def z213 : W := mkw 0x13bfefd8acddbb00 0xf1fffffcfcffff00

def z214 : W := mkw 0x04bf5b3bec000000 0x01bfff3ffc000000

def z215 : W := mkw 0x0130048000901200 0xbff00fc30ff03fff

def z216 : W := mkw 0x0ebf7ffbef00c111 0x83bfffffff11c333

def z217 : W := mkw 0x408a3b497d06ed5d 0xffd87fc3ff1fffff

def z218 : W := mkw 0x008b0b1cac200488 0x3def8f3cfce03ccc

def z219 : W := mkw 0x0eb757bbef000000 0x00a7873fff000000

def z220 : W := mkw 0x40c9091cbc2624cc 0x6dc8083cfc0e20cc

def z221 : W := mkw 0x64f7d33fd8fb4cf8 0xd9fff73ff0ffdcf0

def z222 : W := mkw 0x0075c01490fb00c0 0xc9fff03cf0ffc0c0

def z223 : W := mkw 0x40cbba51f54ee955 0x400ff000f00fc000

def z224 : W := mkw 0x2475c03680f900a0 0x0027803c00e00000

def z225 : W := mkw 0x0000000000000000 0x31600f0000e03c00

def z226 : W := mkw 0x44ffdb3ffc6e2ccc 0x7dffff3ffcee3ccc

def z227 : W := mkw 0x003eca0000dd2800 0xf17fff0000fffc00

def z228 : W := mkw 0x008b3b59ed000000 0x01bfffffff000000

def z229 : W := mkw 0x408b0b18ac042c0c 0x35af8f3cfc003c0c

def z230 : W := mkw 0x0e3474e34300c111 0x821070c30311c333

def z231 : W := mkw 0x40cb8a14b46e2ccc 0x7c4f8000f0ee3ccc

def z232 : W := mkw 0x0038386775b6e1f5 0xeff878ffffffe3ff

def z233 : W := mkw 0x53f7c79c88f91e88 0x1027873c00e01c00

def z234 : W := mkw 0x0ebf7ffbef000000 0xafffffffff1023ff

def z235 : W := mkw 0x123eeec0004da900 0x413fffc0000fc000

def z236 : W := mkw 0x04355037c0b000a0 0x89fff03ff0f000f0

def z237 : W := mkw 0x0435d033c0d90000 0xc1fff03ff0ffc000

def z238 : W := mkw 0x2041801490fb40f0 0xc9ef803cf0ffc0f0

def z239 : W := mkw 0x1fbf7ffbef04bb00 0x31bfffffff003f00

def z240 : W := mkw 0x00498814b46e20c4 0x6def883cfcee20cc

def z241 : W := mkw 0x000001080a00040a 0x060000000f00000f

def z242 : W := mkw 0x417085ae1afe3eee 0xfff00fff0ffe3fff

def z243 : W := mkw 0x0c89397bef000000 0x019878ffff000000

def z244 : W := mkw 0x01383cc17596f355 0xfff87fc3ffffffff

def z245 : W := mkw 0x2475d011d0db4050 0xc17ff000f0ffc000

def z246 : W := mkw 0x6effffffffff6cfc 0xfdfffffffffffcfc

def z247 : W := mkw 0x40cb8b1cac6c2c8c 0x34278f3c0ce03c0c

def z248 : W := mkw 0x0100012e0ab016aa 0xbec0003f0ff03fff

def z249 : W := mkw 0x4040800400680c88 0x1000000000e01c00

def z250 : W := mkw 0x00810118ac000000 0x0080003cfc000000

def z251 : W := mkw 0x20408000104b4050 0x40000000000fc000

def z252 : W := mkw 0x53ffefdc88fdbf88 0xf17ffffc00ffff00

def z253 : W := mkw 0x113085ae0afdbfaa 0xfff00fff0fffffff

def z254 : W := mkw 0x537eeec410ffbfcc 0xfd7fffc000ffffcc

def z255 : W := mkw 0x0000100175024055 0x00000000f0000000

def z256 : W := mkw 0x0e8f7a51f506e155 0x400ff000f00fc000

def z257 : W := mkw 0x0e8f7b59ed000000 0x01afff3cfc000000

def z258 : W := mkw 0x0434502340000000 0x0010700300000000

def z259 : W := mkw 0x337eeec410fffbf0 0xf97fffc000fffff0

def z260 : W := mkw 0x000aba41754ee955 0xffffffc3ffffffff

def z261 : W := mkw 0x0ebf7ffbef000000 0x002ff73cf0000000

def z262 : W := mkw 0x003005aa0a000000 0xaff00fff0f1023ff

def z263 : W := mkw 0x1fbfffffeffdbfaa 0xffffffffffffffff

def z264 : W := mkw 0x0b8a2fc82f00160a 0x36000fc00f003f0f

def z265 : W := mkw 0x2475d033d04b4050 0x41bff03ff00fc000

def z266 : W := mkw 0x24755037d02240f0 0x09bff03ff00000f0

def z267 : W := mkw 0x013005ae0ab016aa 0x1ea0073f0fe01cff

def z268 : W := mkw 0x023e7ec17506e155 0xefffffc3ff1fe3ff

def z269 : W := mkw 0x013005aa0a901222 0x83b00fff0f100333

def z270 : W := mkw 0x253454a342915232 0x821070c30311c333

def z271 : W := mkw 0x408a0b0c2c242c8c 0x3de00f3c0ce03ccc

def z272 : W := mkw 0x003005ae0a2004aa 0x0fb00fff0f0000ff

def z273 : W := mkw 0x000a8b0c086c2c88 0x7def8f3c0cee3ccc

def z274 : W := mkw 0x2445d015d06b40d0 0x49eff03cf0efc0c0

def z275 : W := mkw 0x0cb5513bef000000 0x01bff03fff000000

def z276 : W := mkw 0x0000010c08200488 0x1020073c00e01c00

def z277 : W := mkw 0x40cb8b18bc4e2844 0x41af8f3cfc0e0000

def z278 : W := mkw 0x367ffa77d0ffe9f0 0xc9fff03ff0ffc0f0

def z279 : W := mkw 0x2040800400f900a0 0x0000000000e00000

def z280 : W := mkw 0x243c78637597e175 0xefd878c3ff1fe3ff

def z281 : W := mkw 0x40cb8b1cbc6eeddd 0xffef8f3cfcffffff

def z282 : W := mkw 0x133eeec400fdbfaa 0xff7fffc000ffffff

def z283 : W := mkw 0x0000000400200080 0x09e0003c00e000c0

def z284 : W := mkw 0x01380dae3eb636ee 0xfff80ffffffe3fff

def z285 : W := mkw 0x2475d5bfdafb40f0 0xc9ffffffffffc0f0

def z286 : W := mkw 0x2575d4b7d2fb52f2 0xcbfff0fff3ffc3f3

def z287 : W := mkw 0x1108b84175dffb55 0xffd878c3ffffffff

def z288 : W := mkw 0x000828402504a105 0xe75878c00f1fe30f

def z289 : W := mkw 0x0000000000000000 0x019008c30f000000

def z290 : W := mkw 0x0008284000000000 0x011878c000000000

def z291 : W := mkw 0x24711037d0b240f0 0x89f0003ff0f000f0

def z292 : W := mkw 0x0000000000000000 0x0e8000030f0000ff

def z293 : W := mkw 0x013005ae0ab016aa 0x923007ff03f01f33

def z294 : W := mkw 0x0008080034062044 0xefd808c3ff1e23ff

def z295 : W := mkw 0x1fbf7ffbef919300 0x81bfffffff11c300

def z296 : W := mkw 0x24419037d06a40f0 0x49ef803ff0ee00f0

def z297 : W := mkw 0x40c3831cbc6a0ccc 0x1ca7873cfce01ccc

def z298 : W := mkw 0x01383ce37796f377 0xefd878c3ff1fe3ff

def z299 : W := mkw 0x04011033c0000000 0x0080003ff0000000

def z300 : W := mkw 0x538a2fc82c04bf0c 0x34000fc00c003f0c

def z301 : W := mkw 0x0fbf7ffbef901200 0xb1fffffffff03f00

def z302 : W := mkw 0x42ffefdcbc6e2ccc 0x7dfffffcfcee3ccc

def z303 : W := mkw 0x010000000000160a 0x3600000000003f0f

def z304 : W := mkw 0x023eeec0004c2800 0x717fffc000ee3c00

def z305 : W := mkw 0x000838417506e155 0x660878c0ff0fe30f

def z306 : W := mkw 0x4048b845756eeddd 0xffd878c3ffffffff

def z307 : W := mkw 0x0000112f7f2244ff 0x0e80003fff0000ff

def z308 : W := mkw 0x013015af7fb256ff 0xbff00ffffff03fff

def z309 : W := mkw 0x033e6ec000901200 0xb17fffc000f03f00

def z310 : W := mkw 0x003cf84175dfe155 0xeffff8c3ffffe3ff

def z311 : W := mkw 0x013004a202901222 0xb3700fc303f03f33

def z312 : W := mkw 0x0000304141000000 0x001070c303000000

def z313 : W := mkw 0x40c1011c88200488 0x0000003c00000000

def z314 : W := mkw 0x133eefc80addbf0a 0xf77fffc00fffff0f

def z315 : W := mkw 0x40cb8a14b46e28c4 0x49ef803cf0ee00c0

def z316 : W := mkw 0x2efffffffffb40f0 0xc9ffffffffffc0f0

def z317 : W := mkw 0x40cbab5cbc6eadcc 0xfdfffffcfcffffcc

def z318 : W := mkw 0x0ebf7ffbff062044 0x6dffffffff0e20cc

def z319 : W := mkw 0x120efa41754fe955 0xefdff8c3ff1fe3ff

def z320 : W := mkw 0x000828402504a105 0xafd008c30f1023ff

def z321 : W := mkw 0x0000204000008100 0x801070c00011c300

def z322 : W := mkw 0x40fb8fbebe6e2ccc 0x7dff8fffffee3ccc

def z323 : W := mkw 0x020a2ec000000000 0x00000fc000000000

def z324 : W := mkw 0x40cb0b1cbc2204cc 0x0daf8f3cfc0000cc

def z325 : W := mkw 0x2e3474e343914030 0x801070c30311c030

def z326 : W := mkw 0x64cfda11f44f6854 0x400ff000f00fc000

def z327 : W := mkw 0x0bba2fee2fb016aa 0xbff00fff0ff03fff

def z328 : W := mkw 0x013005ae0ab016aa 0x8e9000ff0f1003ff

def z329 : W := mkw 0x5140800410ffbfcc 0xfc40000000ffffcc

def z330 : W := mkw 0x1fbffffbefd91a00 0x11bfffffffe01c00

def z331 : W := mkw 0x120eea40004da900 0xe15ff8c0001fe300

def z332 : W := mkw 0x4040810c186e2ccc 0x7de00f3c0cee3ccc

def z333 : W := mkw 0x0030012e0ab004aa 0x8ff0003f0ff000ff

def z334 : W := mkw 0x64f5d13ffcfb44fc 0xcdfff03ffcffc0fc

def z335 : W := mkw 0x53ffeed0b4dfbb44 0xf17fffc0f0ffff00

def z336 : W := mkw 0x0e3e7ee343000000 0x013fffc303000000

def z337 : W := mkw 0x2575d037d0fb56fa 0xfffff03ff0ffffff

def z338 : W := mkw 0x0effffffff6a00c0 0x49ffffffffee00c0

def z339 : W := mkw 0x2445d037d06b40f0 0x488ff03ff00fc0f0

def z340 : W := mkw 0x000838417506e155 0x2e8008c3ff0023ff

def z341 : W := mkw 0x0008080034062044 0x40080000f00e0000

def z342 : W := mkw 0x010005880a00160a 0x1000070000001c00

def z343 : W := mkw 0x24410036802000a0 0x0000003c00000000

def z344 : W := mkw 0x0ebf7ffbef04a105 0x27bfffffff00230f

def z345 : W := mkw 0x4ebf7ffbef042c0c 0x35bfffffff003c0c

def z346 : W := mkw 0x40cb8b1cbc6e2ccc 0x502f873cf0ee1c00

def z347 : W := mkw 0x0e8f7a51e5000000 0x019ff8c3ff000000

def z348 : W := mkw 0x0ebf7fffef2004aa 0x0fbfffffff0000ff

def z349 : W := mkw 0x247df877f5ffe1f5 0xc9fff03ff0ffc0f0

def z350 : W := mkw 0x0002820000480800 0x1027870000e01c00

def z351 : W := mkw 0x2445c01080490000 0x0007800000000000

def z352 : W := mkw 0x2441113fda2244fa 0x0e80003fff0000ff

def z353 : W := mkw 0x133a2ec00094bb00 0xb1700fc000f03f00

def z354 : W := mkw 0x0ebffffbefd90000 0xc1ffffffffffc000

def z355 : W := mkw 0x247dd837f4ff60f4 0xedfff83ffcffe0fc

def z356 : W := mkw 0x133eeee600fdbba0 0xf9ffffff00fffff0

def z357 : W := mkw 0x2efffffbff4b4050 0x41bfffffff0fc000

def z358 : W := mkw 0x4ccb9b3fff6e2ccc 0x7def8f3fffee3ccc

def z359 : W := mkw 0x133eeec000ddbb00 0xffffffc30fffffff

def z360 : W := mkw 0x0008090c3c2624cc 0x7de80f3cfcee3ccc

def z361 : W := mkw 0x2040800410ffe1f5 0xee40000000ffe3ff

def z362 : W := mkw 0x53cbafdcbc6ebfcc 0x7def8ffcfcee3fcc

def z363 : W := mkw 0x0c8b1b3bef000000 0x01af8f3fff000000

def z364 : W := mkw 0x133eeec025ddbb05 0xf77fffc00fffff0f

def z365 : W := mkw 0x0100058c0a20168a 0x3fe00ffc0fe03fcf

def z366 : W := mkw 0x0000000025000005 0x060000000f00000f

def z367 : W := mkw 0x2475d037d0fb40f0 0xeffff8ffffffe3ff

def z368 : W := mkw 0x2575d5bfdafb56fa 0xd9fff73ff0ffdcf0

def z369 : W := mkw 0x133eeec010dffb55 0xff7fffc000ffffff

def z370 : W := mkw 0x0c811011e5000000 0x00000000f0000000

def z371 : W := mkw 0x40418014906e2ccc 0x7def803cf0ee3ccc

def z372 : W := mkw 0x013005aa0a90162a 0xb6100fc30f103f3f

def z373 : W := mkw 0x0a8a3fc96f000000 0x01987fc3ff000000

def z374 : W := mkw 0x404a8a04106e2ccc 0x7d6f8f0000ee3ccc

def z375 : W := mkw 0x000828402504a105 0x0000000000000000

def z376 : W := mkw 0x40cbbb5dfd6eeddd 0x7defff3cfceffccc

def z377 : W := mkw 0x0130058c08b01688 0xbdf00ffc0cf03fcc

def z378 : W := mkw 0x013034e34390d333 0x821070c30311c333

def z379 : W := mkw 0x133eeee202ddbb22 0xf37fffc303ffff33

def z380 : W := mkw 0x373efee340ddfb30 0xf17fffc300ffff30

def z381 : W := mkw 0x133eeec000ddbb00 0x502ff70000efdc00

def z382 : W := mkw 0x0000000010020040 0x49c80000f00e00c0

def z383 : W := mkw 0x000a0a0000000000 0x012f8f0000000000

def z384 : W := mkw 0x1100800010dffb55 0xfe40000000ffffff

def z385 : W := mkw 0x0000100175024055 0xcfd87003ff1fc0ff

def z386 : W := mkw 0x1334448000911200 0x0000000000000000

def z387 : W := mkw 0x023464c000000000 0x001070c000000000

def z388 : W := mkw 0x1100000000919300 0x800000000011c300

def z389 : W := mkw 0x2048b84575ffe1f5 0xefd878c3ffffe3ff

def z390 : W := mkw 0x0030002600b000a0 0x0020003c00e00000

def z391 : W := mkw 0x4140800410fe3eee 0xfe40000000fe3fff

def z392 : W := mkw 0x01382dee2fb4b7af 0xbff00fff0ff03fff

def z393 : W := mkw 0x40cb8a10b44e2844 0x716f8f00f0ee3c00

def z394 : W := mkw 0x000838417506e155 0xc9d87003f01fc0f0

def z395 : W := mkw 0x40cb8b3ebe6e2cee 0x7fef8f3fffee3cff

def z396 : W := mkw 0x0cb115bbef000000 0x01b00fffff000000

def z397 : W := mkw 0x408a0a0024042804 0x0000000000000000

def z398 : W := mkw 0x000828403506e155 0xee4008c00f1fe3ff

def z399 : W := mkw 0x0008384175062044 0x6dd878c3ff0e20cc

def z400 : W := mkw 0x003005ae0a200488 0x3df00fff0fe03ccc

def z401 : W := mkw 0x0000800000480000 0x416f800000ee0000

def z402 : W := mkw 0x40c1011cbc2204cc 0x3de00f3cfce03ccc

def z403 : W := mkw 0x4cc1113fff2204cc 0x0c80003fff0000cc

def z404 : W := mkw 0x0fbf7fffefb016aa 0x11bfffffffe01c00

def z405 : W := mkw 0x1ebffffbef4da900 0x41bfffffff0fc000

def z406 : W := mkw 0x133eeec000ddbb00 0x30278fc000e03f00

def z407 : W := mkw 0x120efa41754fe955 0x400ff000f00fc000

def z408 : W := mkw 0x020e6a4000000000 0x000ff00000000000

def z409 : W := mkw 0x000838416504a100 0xe1d878c3ff1fe300

def z410 : W := mkw 0x0a8a3fc97f06e155 0xefd87fc3ff1fe3ff

def z411 : W := mkw 0x0000800000d90000 0xc040000000ffc000

def z412 : W := mkw 0x40c9395dfd26e5dd 0xefd878ffff1fe3ff

def z413 : W := mkw 0x2475d037d0fb40f0 0x402ff03cf0efc000

def z414 : W := mkw 0x130a2ec02504bb05 0x36000fc00f003f0f

def z415 : W := mkw 0x0000000400b000a0 0x8840000000f000f0

def z416 : W := mkw 0x0ebf7a73e5000000 0x01bff03ff0000000

def z417 : W := mkw 0x0000000010062044 0x6c400000000e20cc

def z418 : W := mkw 0x20400004102240f0 0x08000000000000f0

def z419 : W := mkw 0x0034400000910000 0x801070000011c000

def z420 : W := mkw 0x000aaa40004ca900 0xf17fffc000ffff00

def z421 : W := mkw 0x24411011d0024050 0x00000000f0000000

def z422 : W := mkw 0x1fb7c7ba8ad91a00 0x1027873c00e01c00

def z423 : W := mkw 0x133efec165ddbb00 0xf1ffffc3ffffff00

def z424 : W := mkw 0x133efec150dffb50 0xf9ffffc3f0fffff0

def z425 : W := mkw 0x013005ae0ab016aa 0x3de00f3c0ce03ccc

def z426 : W := mkw 0x000838417506e155 0xc21870c3f31fc333

def z427 : W := mkw 0x40c1811cbc6a04cc 0x4def803cfcee00cc

def z428 : W := mkw 0x133efec175dffb55 0xf17fffc0f0ffff00

def z429 : W := mkw 0x0008384165000000 0xafd878c3ff1023ff

def z430 : W := mkw 0x364ffa51d04fe950 0x400ff000f00fc000

def z431 : W := mkw 0x0008284025000000 0x000008c00f000000

def z432 : W := mkw 0x008b8b18ac4c2800 0x71ef8f3cfcee3c00

def z433 : W := mkw 0x04055011c0000000 0x000ff000f0000000

def z434 : W := mkw 0x000828400004a100 0x40087000000fc000

def z435 : W := mkw 0x4effffffff6eeddd 0xffffffffffffffff

def z436 : W := mkw 0x023e6fea0a000000 0x01bfffff0f000000

def z437 : W := mkw 0x000838417506e155 0x6dc87800fc0fe0cc

def z438 : W := mkw 0x5fffffffffffbfcc 0xfdffffffffffffcc

def z439 : W := mkw 0x0000002202000022 0x0200000303000033

def z440 : W := mkw 0x0008394d7d26e5dd 0xfff87fffffffffff

def z441 : W := mkw 0x0030002200000000 0x01b0003f00000000

def z442 : W := mkw 0x4000000000042c0c 0x3400000000003c0c

def z443 : W := mkw 0x013004a602b012a2 0x8bf000ff03f003f3

def z444 : W := mkw 0x0000204001008101 0x020000c003000303

def z445 : W := mkw 0x0e3444a202000000 0x0000000000000000

def z446 : W := mkw 0x377fffffdafffffa 0xffffffffffffffff

def z447 : W := mkw 0x0000000000000000 0xa15008c000102300

def z448 : W := mkw 0x24ffdb3ffcfb40f0 0xc9ffff3ffcffc0f0

def z449 : W := mkw 0x013005ae0ab016aa 0xb1700ffc00f03f00

def z450 : W := mkw 0x008b0a10a4000000 0x000f8000f0000000

def z451 : W := mkw 0x130a2fc80a04bf0a 0x36000fc00f003f0f

def z452 : W := mkw 0x0000012e0a2004aa 0x3fe00f3f0fe03cff

def z453 : W := mkw 0x0034c00000d90000 0x0027800000e00000

def z454 : W := mkw 0x0008384175024050 0xc9d878c3ff1fc0f0

def z455 : W := mkw 0x003005ae0ab000a0 0x89f00fff0ff000f0

def z456 : W := mkw 0x1f3efee343ddbb00 0xf17fffc303ffff00

def z457 : W := mkw 0x2475d037d0fb40f0 0x08a7803ff0e000f0

def z458 : W := mkw 0x0ebf6ffaaf000000 0x00278ffc0f000000

def z459 : W := mkw 0x2475d13fdafb44fa 0xcffff03fffffc0ff

def z460 : W := mkw 0x40cb9b1dfc6e6cdc 0xfdffff3ffcfffcfc

def z461 : W := mkw 0x0c89397bff06e155 0xefd878ffff1fe3ff

def z462 : W := mkw 0x24755037d0b340f0 0x8890703ff011c0f0

def z463 : W := mkw 0x24411037d02240f0 0xc9d8703ff01fc0f0

def z464 : W := mkw 0x0134c5ae0af916aa 0xffffffff0fffffff

def z465 : W := mkw 0x000030415102c151 0xcbd870c3f31fc3f3

def z466 : W := mkw 0x003ce84000dda100 0xe17ff8c000ffe300

def z467 : W := mkw 0x60cb8b1cbcff6cfc 0xfdef8f3cfcfffcfc

def z468 : W := mkw 0x2475d037c0f940b0 0x8037f03f00f1c030

def z469 : W := mkw 0x2575d4b7d0fb52f0 0xf9fffffff0fffff0

def z470 : W := mkw 0x00008000004c2800 0x7040000000ee3c00

def z471 : W := mkw 0x0008080024000000 0x01880800fc000000

def z472 : W := mkw 0x0a8b2fd8af000000 0x01af8ffcff000000

def z473 : W := mkw 0x0ebf7ffbff06e155 0x41bfffffff0fc000

def z474 : W := mkw 0x2445d011d04b4050 0xc9dff003f01fc0f0

def z475 : W := mkw 0x1100800000d91a00 0x1000000000e01c00

def z476 : W := mkw 0x2475d037c0f900a0 0x01bff03ff0e00000

def z477 : W := mkw 0x257115bfdab256fa 0xbff00ffffff03fff

def z478 : W := mkw 0x017185be9afa16ea 0xffff8ffffffe3fff

def z479 : W := mkw 0x133effef7fffffff 0xffffffffffffffff

def z480 : W := mkw 0x0000000010024050 0xc8400000001fc0f0

def z481 : W := mkw 0x0000000034020044 0x0c800000fc0000cc

def z482 : W := mkw 0x000000001006e155 0xefd008c30f1fe3ff

def z483 : W := mkw 0x41fb8f9cbcfe3ecc 0xfdff8ffcfcfe3fcc

def z484 : W := mkw 0x0fbf7fffffb6f7ff 0xffffffffffffffff

def z485 : W := mkw 0x40c1111dfd2244dd 0x0e80003fff0000ff

def z486 : W := mkw 0x53ffeffebeffbfee 0xffffffffffffffff

def z487 : W := mkw 0x52cfeb5cbc6fadcc 0x7defff3cfceffccc

def z488 : W := mkw 0x0000100165000000 0x00800003ff000000

def z489 : W := mkw 0x0071803690fa00e0 0xc9ff803ff0fe00f0

def z490 : W := mkw 0x51cb8b1cbcffbfcc 0xfdef8f3cfcffffcc

def z491 : W := mkw 0x41f387be8af81eaa 0x1027873c00e01c00

def z492 : W := mkw 0x0030102750b240f0 0xc9f8703ff0ffc0f0

def z493 : W := mkw 0x04355033d0024050 0xc9fff03ff01fc0f0

def z494 : W := mkw 0x2434502740b140b0 0x89f0703f00f1c0f0

def z495 : W := mkw 0x2474d02750fb40f0 0xc850700300ffc0f0

def z496 : W := mkw 0x1fbfeffa8addbb00 0xf17ffffc00ffff00

def z497 : W := mkw 0x0100000400b016aa 0x1000000000e01c00

def z498 : W := mkw 0x0c00102343000000 0x0000000303000000

def z499 : W := mkw 0x0100000410b6f7ff 0xfe40000000ffffff

def z500 : W := mkw 0x0000010c08200488 0xbff00fff0ff03fff

def z501 : W := mkw 0x173ffef3c0ddbb00 0xf1fffffff0ffff00

def z502 : W := mkw 0x0083031888000000 0x0027873c00000000

def z503 : W := mkw 0x4ffffffffffe3eee 0xfffffffffffe3fff

def z504 : W := mkw 0x4ecffb5dfd6e2ccc 0x7defff3cfcee3ccc

def z505 : W := mkw 0x40fb8b3ebcfe2cec 0xfdff8f3ffcfe3cfc

def z506 : W := mkw 0x000030415106e155 0xee5070c3031fe3ff

def z507 : W := mkw 0x130aaec0004cbb00 0x716f8fc000ee3f00

def z508 : W := mkw 0x0130048000901200 0x1020070000e01c00

def z509 : W := mkw 0x0abe6fc82f000000 0x013fffc00f000000

def z510 : W := mkw 0x1206c20000490800 0x0007800000000000

def z511 : W := mkw 0x000838417506e155 0x419878c3ff0fc000

def z512 : W := mkw 0x0001001080000000 0x01af803cf0000000

def z513 : W := mkw 0x4a8a2fc82f042c0c 0x34000fc00f003c0c

def z514 : W := mkw 0x408001082c00040c 0x040000000c00000c

def z515 : W := mkw 0x013004a202901222 0xafd008c30f1023ff

def z516 : W := mkw 0x0e04704141000000 0x0000700000000000

def z517 : W := mkw 0x0130048400b016aa 0xbf700fc000f03fff

def z518 : W := mkw 0x0100058c0ab016aa 0xbe400fc00ff03fff

def z519 : W := mkw 0x40cb9b1dfd6e6cdd 0x7fef8f3fffee3cff

def z520 : W := mkw 0x257dfdfffffff7ff 0xffffffffffffffff

def z521 : W := mkw 0x40cbab5cbd6eadcd 0x7fef8ffcffee3fcf

def z522 : W := mkw 0x0108384575b6f7ff 0xffd878c3ffffffff

def z523 : W := mkw 0x0e8f7fd9ef000000 0x000fffc0ff000000

def z524 : W := mkw 0x217085ae1afb56fa 0xfff00fff0fffffff

def z525 : W := mkw 0x008b3b59fd06e155 0xefffffffff1fe3ff

def z526 : W := mkw 0x000828403506a145 0x6fc808c0ff0e23cf

def z527 : W := mkw 0x013005880a90160a 0xb7700fc00ff03f0f

def z528 : W := mkw 0x41fb8fbebefe3eee 0x7def8f3cfcee3ccc

def z529 : W := mkw 0x0008384175024055 0x0f9878c3ff0000ff

def z530 : W := mkw 0x1204604000018100 0x000070000001c000

def z531 : W := mkw 0x2445d015d0fb40f0 0xc84ff000f0ffc0f0

def z532 : W := mkw 0x0100000000901222 0x8200000000100333

def z533 : W := mkw 0x0e3574f3c3000000 0x01bff0fff3000000

def z534 : W := mkw 0x013005ae0ab016aa 0x99f0073f00f01cf0

def z535 : W := mkw 0x010005880a00160a 0xbfd00fc30f103fff

def z536 : W := mkw 0x0e3475eb4b000000 0x01b07fff0f000000

def z537 : W := mkw 0x130eea4000ddbb00 0xf04ff00000ffff00

def z538 : W := mkw 0x013005ae0ab016aa 0xbe60073c00f03fff

def z539 : W := mkw 0x41cb8b1cbcfe3eee 0xffef8f3cfcfe3fff

def z540 : W := mkw 0x133e6ec000919300 0x813fffc00011c300

def z541 : W := mkw 0x0ebf7ffbef04a100 0xe1ffffffff1fe300

def z542 : W := mkw 0x0000100141004011 0x0200000303000033

def z543 : W := mkw 0x0e8f7a51f506e155 0xefdff8c3ff1fe3ff

def z544 : W := mkw 0x0034d00150db4050 0xc9fff003f0ffc0f0

def z545 : W := mkw 0x1bbeefc82fddbb00 0xf17fffc00fffff00

def z546 : W := mkw 0x4acbafdcbf6e2ccc 0x7def8ffcffee3ccc

def z547 : W := mkw 0x000030417502c155 0x8e9070c3ff11c3ff

def z548 : W := mkw 0x0008080000042000 0x61480800000e2000

def z549 : W := mkw 0x0f3474e343901222 0x821070c303100333

def z550 : W := mkw 0x000a8a00344e2844 0x7def8f00fcee3ccc

def z551 : W := mkw 0x0041801480680080 0x0027803c00e00000

def z552 : W := mkw 0x0030000000900000 0x8170000000f00000

def z553 : W := mkw 0x130a3ec17506fb55 0xffd87fc3ff1fffff

def z554 : W := mkw 0x0030002200900020 0x8010000300100030

def z555 : W := mkw 0x0f3475ef4bb016aa 0xbff07fff0ff03fff

def z556 : W := mkw 0x000828403406a144 0xedd878c0fc1fe3cc

def z557 : W := mkw 0x0fb747be8ab016aa 0xbff78fff0ff03fff

def z558 : W := mkw 0x00000004002004aa 0x0e000000000000ff

def z559 : W := mkw 0x243470634191c131 0x821070c30311c333

def z560 : W := mkw 0x130a2ec00004bb00 0xf1587fc0001fff00

def z561 : W := mkw 0x0db115bfefb016aa 0xbff00ffffff03fff

def z562 : W := mkw 0x0ebf6ffa8a000000 0x013ffffc00000000

def z563 : W := mkw 0x64fffb7ffdffedfd 0xffffffffffffffff

def z564 : W := mkw 0x0030002600b000a0 0xaff008ff0ff023ff

def z565 : W := mkw 0x043d7873e5000000 0x01bff8ffff000000

def z566 : W := mkw 0x133eeec034dfbb44 0xfdffffc0fcffffcc

def z567 : W := mkw 0x000a0a0000042800 0x30000f0000003c00

def z568 : W := mkw 0x0049b855f56ee1d5 0xeffff8ffffffe3ff

def z569 : W := mkw 0x40488804346e2ccc 0x7dc80800fcee3ccc

def z570 : W := mkw 0x0ebf7ffbff024050 0xc9ffffffff1fc0f0

def z571 : W := mkw 0x0475d037d06a00c0 0x49fff03ff0ee00c0

def z572 : W := mkw 0x000000000004a100 0xe0400000001fe300

def z573 : W := mkw 0x4effcfbebe6e2ccc 0x7def8f3cfcee3ccc

def z574 : W := mkw 0x3775f4f7d0fbd3f0 0xc9fff0fff0ffc3f0

def z575 : W := mkw 0x013015af5ab256fa 0xfff87fffffffffff

def z576 : W := mkw 0x0e3c7ce367000000 0x019878c3ff000000

def z577 : W := mkw 0x0000012a0a000000 0x0080003f0f000000

def z578 : W := mkw 0x0100048000001200 0x30000fc000003f00

def z579 : W := mkw 0x40ffcb1cbcff2ccc 0xfdffff3cfcfffccc

def z580 : W := mkw 0x53ffffddfdffffdd 0xffffffffffffffff

def z581 : W := mkw 0x0000100140004010 0x801070030011c030

def z582 : W := mkw 0x130024c000009300 0x000000c000000300

def z583 : W := mkw 0x40c3831c88680c88 0x3de78f3c0ce03ccc

def z584 : W := mkw 0x137feed490ffbbc0 0xf9fffffcf0ffffc0

def z585 : W := mkw 0x0eb757bbca000000 0x01bff73ff0000000

def z586 : W := mkw 0x0ebf7fffefb000a0 0x89fffffffff000f0

def z587 : W := mkw 0x2475d033d0db4070 0xc01ff003f01fc030

def z588 : W := mkw 0x377ffef7f5fffbf5 0xffffffffffffffff

def z589 : W := mkw 0x0000000000000000 0xae400000001023ff

def z590 : W := mkw 0x377feef680fdbba0 0xf17ffffc00ffff00

def z591 : W := mkw 0x2404500140014010 0x000070000001c000

def z592 : W := mkw 0x1b8a2fc82f04bb00 0x30000fc00f003f00

def z593 : W := mkw 0x3575d037d0fffbf0 0xf9fff03ff0fffff0

def z594 : W := mkw 0x253455af4ab156ba 0xbff07fff0ff1ffff

def z595 : W := mkw 0x53beefc82cddbf0c 0xf57fffc00cffff0c

def z596 : W := mkw 0x40c3831c986e2ccc 0x7c67873c00ee3ccc

def z597 : W := mkw 0x033e6fee0ab016aa 0xbfffffff0ff03fff

def z598 : W := mkw 0x2475d037f5fb40f5 0xcffff03fffffc0ff

def z599 : W := mkw 0x3777d6b7d0fb5af0 0xd9fff73ff0ffdcf0

def z600 : W := mkw 0x4efffffbff4e2844 0x41bfffffff0e0000

def z601 : W := mkw 0x013005aa0a00160a 0x37b00fff0f003f0f

def z602 : W := mkw 0x4eff7fffff2204cc 0x0dbfffffff0000cc

def z603 : W := mkw 0x2475d037d0ffe1f5 0xeffff03ff0ffe3ff

def z604 : W := mkw 0x2434502350934070 0xc9d87003f01fc0f0

def z605 : W := mkw 0x130eeec0004dbb00 0x700fffc0000fff00

def z606 : W := mkw 0x40400004102204cc 0x0c000000000000cc

def z607 : W := mkw 0x1336c68000ddbb00 0xf067870000ffff00

def z608 : W := mkw 0x2475c03690fb40f0 0xc867803c00ffc0f0

def z609 : W := mkw 0x133eeec000d91a00 0x113fffc000e01c00

def z610 : W := mkw 0x0ebf7ffbff024055 0x0fbfffffff0000ff

def z611 : W := mkw 0x0ebf7fffef200488 0x3dffffffffe03ccc

def z612 : W := mkw 0x023eeec000d90000 0xc17fffc000ffc000

def z613 : W := mkw 0x0ebffffbef4c2800 0x71ffffffffee3c00

def z614 : W := mkw 0x2434d02340d94030 0xc17ff00300ffc030

def z615 : W := mkw 0x000828401006e155 0xef5878c0001fe3ff

def z616 : W := mkw 0x40cb8a10b44e2844 0x6dcf8800fc0e20cc

def z617 : W := mkw 0x377ffed1d0dffb50 0xf17fffc0f0ffff00

def z618 : W := mkw 0x0008384165000000 0x00087000f0000000

def z619 : W := mkw 0x000838416504a105 0x279878c3ff00230f

def z620 : W := mkw 0x000838414104e111 0xe35878c3031fe333

def z621 : W := mkw 0x2475c03680f900a0 0xc17ff03c00ffc000

def z622 : W := mkw 0x2efffa77f5fb40f0 0xc9fff03ff0ffc0f0

def z623 : W := mkw 0x133e6ec00095bb00 0xb0107fc00011ff00

def z624 : W := mkw 0x40cb8b1c886c2c88 0x716f8f3c00ee3c00

def z625 : W := mkw 0x24419037d0fb40f0 0xc8c0003ff0ffc0f0

def z626 : W := mkw 0x244df851f54fe155 0x400ff000f00fc000

def z627 : W := mkw 0x0100000000901200 0xb040000000f03f00

def z628 : W := mkw 0x40c1013ebe2204ee 0x0e80003fff0000ff

def z629 : W := mkw 0x0008080024042004 0x240008000c00200c

def z630 : W := mkw 0x0000012e0a2004aa 0xafd008ff0f1023ff

def z631 : W := mkw 0x0fb747be8ab016aa 0x1027873c00e01c00

def z632 : W := mkw 0x088001082f000000 0x000000000f000000

def z633 : W := mkw 0x013a8fae0afc3eaa 0xffff8fff0ffe3fff

def z634 : W := mkw 0x000000000004a105 0x260000000000230f

def z635 : W := mkw 0x0130002600b016aa 0xbff0003f00f03fff

def z636 : W := mkw 0x24411037f52240f5 0x0e80003fff0000ff

def z637 : W := mkw 0x0030048000000000 0x01300fc000000000

def z638 : W := mkw 0x000838417506e155 0x4e887003ff0fc0ff

def z639 : W := mkw 0x40cb8b18bc4e2c4c 0x740f8f00fc0e3c0c

def z640 : W := mkw 0x110000000004bb00 0x3000000000003f00

def z641 : W := mkw 0x41f105bebeb216ee 0xbff00ffffff03fff

def z642 : W := mkw 0x01382dee0ab4b7aa 0xfff87fff0fffffff

def z643 : W := mkw 0x00410014902200c0 0x0880003cf00000c0

def z644 : W := mkw 0x2434402200910020 0x0000000000000000

def z645 : W := mkw 0x1336e6c000d99b00 0x9037f7c000f1df00

def z646 : W := mkw 0x0008180174066054 0xedd87803fc1fe0fc

def z647 : W := mkw 0x1336c7ae0af91eaa 0xbff78fff0ff03fff

def z648 : W := mkw 0x133c6cc00095b300 0xe15878c0001fe300

def z649 : W := mkw 0x120a2a400004a900 0x0000000000000000

def z650 : W := mkw 0x0000000000000000 0x821000c303100333

def z651 : W := mkw 0x0000100175024055 0xafd008c3ff1023ff

def z652 : W := mkw 0x3777c6b680f91aa0 0x1027873c00e01c00

def z653 : W := mkw 0x0030012e08b004a8 0xbdf00f3f0cf03cfc

def z654 : W := mkw 0x000010015006e155 0xefd87003f01fe3ff

def z655 : W := mkw 0x77fffffffcfffffc 0xfdfffffffcfffffc

def z656 : W := mkw 0x408a0b083c062c4c 0x7dc80f00fc0e3ccc

def z657 : W := mkw 0x40c10010b4020044 0x00000000f0000000

def z658 : W := mkw 0x000000001006e155 0x40000000000fc000

def z659 : W := mkw 0x1fbffed1e5ddbb00 0xf17fffc0f0ffff00

def z660 : W := mkw 0x0034c02600f900a0 0xc9fff03f00ffc0f0

def z661 : W := mkw 0x0000010808000408 0x34000f000c003c0c

def z662 : W := mkw 0x133eeec000ddbb00 0xc01ff0c0001fc300

def z663 : W := mkw 0x0000000000000000 0x2dc008000c0020cc

def z664 : W := mkw 0x4effffffef680c88 0x11bfffffffe01c00

def z665 : W := mkw 0x64f7c33e88f90ca8 0x1027873c00e01c00

def z666 : W := mkw 0x40cbbb5dfd6e2ccc 0x7dffffffffee3ccc

def z667 : W := mkw 0x023e7ec165000000 0x01bfffc3ff000000

def z668 : W := mkw 0x65ffdfbffeff7efe 0xffffffffffffffff

def z669 : W := mkw 0x64cfdb1dfc6f6cdc 0x7defff3cfceffccc

def z670 : W := mkw 0x00cb8b1cbc6a00c0 0x49ef8f3cfcee00c0

def z671 : W := mkw 0x003005aa0a000000 0x0020073c00000000

def z672 : W := mkw 0x013035ef4bb0d7bb 0xbff07fff0ff1ffff

def z673 : W := mkw 0x133464e202919322 0x821070c30311c333

def z674 : W := mkw 0x133465ee0ab197aa 0xbff07fff0ff1ffff

def z675 : W := mkw 0x2ef7c7be8af900a0 0x0027873c00e00000

def z676 : W := mkw 0x0000012e0a2004aa 0x0000003c00000000

def z677 : W := mkw 0x1334e4c000d99300 0xc17ff0c000ffc300

def z678 : W := mkw 0x0000000010024055 0x0e000000000000ff

def z679 : W := mkw 0x0236468000000000 0x0027870000000000

def z680 : W := mkw 0x0100048002001202 0x020000c003000303

def z681 : W := mkw 0x1e8ffa51e54da900 0x400ff000f00fc000

def z682 : W := mkw 0x2e75f4f7d3fb40f0 0xc9fff0fff3ffc0f0

def z683 : W := mkw 0x41ba0fae2eb43eae 0xbff00fff0ff03fff

def z684 : W := mkw 0x4ef7c7be8a680c88 0x1027873c00e01c00

def z685 : W := mkw 0x10008000004da900 0x40000000000fc000

def z686 : W := mkw 0x0008396f7f26e5ff 0xefd878ffff1fe3ff

def z687 : W := mkw 0x2074c00410fb40f0 0xc97ff00000ffc0f0

def z688 : W := mkw 0x133474c14191d311 0x821070c30311c333

def z689 : W := mkw 0x00383deb6f000000 0x01b87fffff000000

def z690 : W := mkw 0x40c3821080480800 0x0007800000000000

def z691 : W := mkw 0x000000000000c111 0x820000000011c333

def z692 : W := mkw 0x0130048000901200 0x801000c000100300

def z693 : W := mkw 0x64ffda37f4ff68f4 0xc9fff03ff0ffc0f0

def z694 : W := mkw 0x00383deb7f06e155 0xeff87fffff1fe3ff

def z695 : W := mkw 0x1100800400fdbfaa 0xfe40000000ffffff

def z696 : W := mkw 0x0000000000000000 0x260008c00f00230f

def z697 : W := mkw 0x0000010c08200488 0x0c80003c0c0000cc

def z698 : W := mkw 0x2475d13fd8fb44f8 0xfdffff3ffcfffcfc

def z699 : W := mkw 0x01082dc82f04b70f 0x36000fc00f003f0f

def z700 : W := mkw 0x0c81013a8a000000 0x0000003c00000000

def z701 : W := mkw 0x64ffcb3ebcff2cec 0x7def8f3cfcee3ccc

def z702 : W := mkw 0x000005880a000000 0x00000fc00f000000

def z703 : W := mkw 0x40cb0b1cbc262ccc 0x3c800f3cfc003ccc

def z704 : W := mkw 0x52cfea50b44fa944 0x400ff000f00fc000

def z705 : W := mkw 0x2040900550fb40f0 0xc9d87003f0ffc0f0

def z706 : W := mkw 0x000828400004a100 0x200008c000002300

def z707 : W := mkw 0x133eeec025ddbb05 0xf17fffc000ffff00

def z708 : W := mkw 0x6475d037d0fb44fc 0xcdfff03ff0ffc0fc

def z709 : W := mkw 0x008b2b58ac000000 0x01bffffcfc000000

def z710 : W := mkw 0x063f7ef3e5000000 0x01bfffffff000000

def z711 : W := mkw 0x253454a340915230 0x801070c30011c330

def z712 : W := mkw 0x408a3a417506e955 0xefd878c3ff1fe3ff

def z713 : W := mkw 0x417084a612fe3eee 0xfe5000c303fe3fff

def z714 : W := mkw 0x40408004106e2ccc 0xfe40000000fe3fff

def z715 : W := mkw 0x4170848410fe3ecc 0xfd700fc000fe3fcc

def z716 : W := mkw 0x043555bbca000000 0x01bff73ff0000000

def z717 : W := mkw 0x04055033c0000000 0x008ff03ff0000000

def z718 : W := mkw 0x06bf7ffbec000000 0x01bffffffc000000

def z719 : W := mkw 0x008b0b1cbc2624cc 0x7def8f3cfcee3ccc

def z720 : W := mkw 0x64c1113fd82244f8 0x0880003ff00000f0

def z721 : W := mkw 0x120eeb6e0a6dadaa 0x4e8ff03f0f0fc0ff

def z722 : W := mkw 0x0abb2ffaaf000000 0x01bf8fffff000000

def z723 : W := mkw 0x40408004106a0ccc 0x1c00000000e01ccc

def z724 : W := mkw 0x1fbf7ffbef001a00 0x11bfffffff001c00

def z725 : W := mkw 0x2040800410fbc1f1 0xca40000000ffc3f3

def z726 : W := mkw 0x3774f4e750fffbf0 0xf85070c300fffff0

def z727 : W := mkw 0x3575d037d0fb5af0 0xd9fff03ff0ffdcf0

def z728 : W := mkw 0x008b2b58ad000000 0x01af8ffcff000000

def z729 : W := mkw 0x00418014906a00c0 0x79ef8f3cf0ee3cc0

def z730 : W := mkw 0x0040800410fb00c0 0xc840000000ffc0c0

def z731 : W := mkw 0x2475d037d0fb40f0 0xeffff03ff0ffe3ff

def z732 : W := mkw 0x40cb8b1cbc6e2ccc 0x59ef873cf0ee1cc0

def z733 : W := mkw 0x40cb8b1cbe6e2cce 0x7fef8f3cffee3ccf

def z734 : W := mkw 0x40cbab5cbd6eeddd 0xffef8ffcffffffff

def z735 : W := mkw 0x00bb0b3aac000000 0x01bf8f3ffc000000

def z736 : W := mkw 0x51408004106ebfcc 0x7c40000000ee3fcc

def z737 : W := mkw 0x0ebf7ffbef000000 0xc1ffffffff1fc000

def z738 : W := mkw 0x04055011c0000000 0x01aff03cf0000000

def z739 : W := mkw 0x2445d015d06b40d0 0x402ff03cf0efc000

def z740 : W := mkw 0x0ebf7ffbef000000 0x0fbfffffff0000ff

def z741 : W := mkw 0x4048a844356eadcd 0x7e4008c00fee3fcf

def z742 : W := mkw 0x00408004106a04c8 0x7c40000000ee3ccc

def z743 : W := mkw 0x48cb8b1cbf6e2ccc 0x7def8f3cffee3ccc

def z744 : W := mkw 0x404b8a14906e2ccc 0x7def8f3cf0ee3ccc

def z745 : W := mkw 0x0e3554b3c2000000 0x01bff03ff0000000

def z746 : W := mkw 0x40c3831c986a0cc8 0x18a7873cf0e01cc0

def z747 : W := mkw 0x00011011d0024050 0xc9fff03ff01fc0f0

def z748 : W := mkw 0x00cb8b1cbc6e28c0 0x79ef8f3cfcee3cc0

def z749 : W := mkw 0x1336d68175db5a55 0x1ea78703ffe01cff

def z750 : W := mkw 0x6475d037d0fb4cf8 0xd9fff03ff0ffdcf0

def z751 : W := mkw 0x0eb747ba9a06e155 0xee67873c001fe3ff

def z752 : W := mkw 0x2070802610fb40f0 0xc850000300ffc0f0

def z753 : W := mkw 0x1f3474e343919322 0x821070c30311c333

def z754 : W := mkw 0x053554b3c2901222 0x83bff0fff3100333

def z755 : W := mkw 0x0f8f7a55e5b016aa 0xbe4ff000f0f03fff

def z756 : W := mkw 0x13bf6fd8ac919300 0x81bffffcfc11c300

def z757 : W := mkw 0x0075d015d0fb40d0 0xc9fff03ff0ffc0f0

def z758 : W := mkw 0x130a2fc82f04bf0f 0x36000fc00f003f0f

def z759 : W := mkw 0x2048a84410ffe1f0 0xe95878c000ffe3f0

def z760 : W := mkw 0x043d5833e4000000 0x01bff83ffc000000

def z761 : W := mkw 0x2acaafcc3ffb40f0 0xc8400fc00fffc0f0

def z762 : W := mkw 0x374b3ef7d026fbf0 0x38800ffff0003ff0

def z763 : W := mkw 0x138a2fc82c04bb00 0x30000fc00c003f00

def z764 : W := mkw 0x008b0b18ac000000 0x31ef8f3cfce03c00

def z765 : W := mkw 0x063574f3c0000000 0x01bff0fff0000000

def z766 : W := mkw 0x64be5b2b6c956c3c 0xb4107f030c11fc3c

def z767 : W := mkw 0x64c1111dfc2244dc 0x0c80003cfc0000cc

def z768 : W := mkw 0x40c1111dfd2244dd 0x0c80003cfc0000cc

def z769 : W := mkw 0x00418014906a00c0 0xc9fff03cf0ffc0c0

def z770 : W := mkw 0x4acbab5cbd6e2ccc 0x7def8f3cfcee3ccc

def z771 : W := mkw 0x2445d037d06b40f0 0x400ff03cf00fc000

def z772 : W := mkw 0x0ebf7ffbef910000 0x81bfffffff11c000

def z773 : W := mkw 0x133eeec000ddbb00 0xf06ff70000ffff00

def z774 : W := mkw 0x0f3474e343901200 0x801070c303100300

def z775 : W := mkw 0x53beeec024ddbb04 0xf17fffc000ffff00

def z776 : W := mkw 0x4acaafcc3f6e2ccc 0x7c400fc00fee3ccc

def z777 : W := mkw 0x053454a342901222 0x821070c303100333

def z778 : W := mkw 0x0100010c08b016aa 0xbff00fff0ff03fff

def z779 : W := mkw 0x2e75d4b7d2fb40f0 0xc9fff03ff0ffc0f0

def z780 : W := mkw 0x0fbf7ffbef901222 0xafffffffff1023ff

def z781 : W := mkw 0x1a8a2fc82f04a900 0x00000fc00f000000

def z782 : W := mkw 0x0040800410fa00e0 0xc840000000fe00f0

def z783 : W := mkw 0x043f5a33c0000000 0x01bfff3ff0000000

def z784 : W := mkw 0x1fbf7ffbef94bb00 0xb1fffffffff03f00

def z785 : W := mkw 0x008b0b18ac042004 0x25af8f3cfc00200c

def z786 : W := mkw 0x0e8f7fd9ef000000 0x01affffcff000000

def z787 : W := mkw 0x013004a600b012a0 0xbff00fff0ff03fff

def z788 : W := mkw 0x133eeec025ddbb05 0xffffffc30fffffff

def z789 : W := mkw 0x0fbf7ffbef04b70f 0x37bfffffff003f0f

def z790 : W := mkw 0x1bbeeec025ddbb00 0xf17fffc000ffff00

def z791 : W := mkw 0x373474e34291d332 0x821070c30311c333

def z792 : W := mkw 0x0c81113bef000000 0x01af803fff000000

def z793 : W := mkw 0x4ebf7ffbef04ad0d 0x37bfffffff003f0f

def z794 : W := mkw 0x60cb8b1cbc6f6cdc 0x7def8f3cfceffccc

def z795 : W := mkw 0x0ebf7ffbef042004 0x25bfffffff00200c

def z796 : W := mkw 0x1fbf7ffbef04bf0a 0x37bfffffff003f0f

def z797 : W := mkw 0x04bf5fbbee000000 0x01bfffffff000000

def z798 : W := mkw 0x0ebf7b7bed000000 0x01bfff3ffc000000

def z799 : W := mkw 0x40cbab5cbd6eadcd 0xffff8ffffffe3fff

def z800 : W := mkw 0x4e74f4e7536e2ccc 0x7c5070c303ee3ccc

def z801 : W := mkw 0x2575d4b7d2fb52f2 0xfbfffffff3fffff3

def z802 : W := mkw 0x40408004106e6cdd 0x7e40000000ee3cff

def z803 : W := mkw 0x3f3474e34391d330 0x801070c30311c330

def z804 : W := mkw 0x41fb8eb2b6de3a66 0xc21f80c3f31e0333

def z805 : W := mkw 0x2475d037d0fb44fa 0xcffff03ff0ffc0ff

def z806 : W := mkw 0x0c8b1b3bef000000 0x008f803fff000000

def z807 : W := mkw 0x2040800410fb40f0 0x4000000000efc000

def z808 : W := mkw 0x0000012e0a2004aa 0xbff00fff0ff03fff

def z809 : W := mkw 0x2475d037d0fb40f0 0xcffff03fffffc0ff

def z810 : W := mkw 0x40cb8b1cbc6e2ccc 0x7fef8ffcffee3fcf

def z811 : W := mkw 0x133eeee200ddbb20 0xf17fffc300ffff30

def z812 : W := mkw 0x373eeee200ddbb20 0xf17fffc000ffff00

def z813 : W := mkw 0x01bb0fbaae901222 0x83bf8fffff100333

def z814 : W := mkw 0x133eeec000ddbb00 0xf9ffffc300fffff0

def z815 : W := mkw 0x40c3831c88680c88 0x11af873cf0e01c00

def z816 : W := mkw 0x0c85513bef000000 0x008ff03fff000000

def z817 : W := mkw 0x0c83133bef000000 0x00a7873fff000000

def z818 : W := mkw 0x0435d037c0f900a0 0xc9fff03ff0ffc0f0

def z819 : W := mkw 0x04355033c0000000 0x002ff03cf0000000

def z820 : W := mkw 0x0049891cbc6e24cc 0x7def8f3cfcee3ccc

def z821 : W := mkw 0x0100058c0a20168a 0xbff00fff0ff03fff

def z822 : W := mkw 0x6040800410fb4cf8 0xd840000000ffdcf0

def z823 : W := mkw 0x41ca8f8c3efe3eee 0xfe400fc00ffe3fff

def z824 : W := mkw 0x1d81913befddbb00 0xf0c0003fffffff00

def z825 : W := mkw 0x0475d037d06a40d0 0xc9fff03ff0ffc0f0

def z826 : W := mkw 0x000eca00004d2800 0x716fff0000effc00

def z827 : W := mkw 0x3fbf7ffbef91d330 0x81bfffffff11c330

def z828 : W := mkw 0x2ebf7ffbef004030 0x01bfffffff000030

def z829 : W := mkw 0x04355033c0000000 0xc1fff03ff01fc000

def z830 : W := mkw 0x40cb8b1cbc6a0cc8 0x59ef8f3cfcee1cc0

def z831 : W := mkw 0x04355033c0004010 0x81bff03ff011c030

def z832 : W := mkw 0x2445d037d0fb40f0 0xc8cff03ff0ffc0f0

def z833 : W := mkw 0x1fb7c7be8af91eaa 0x1027873c00e01c00

def z834 : W := mkw 0x2140800410fb52f0 0xf840000000fffff0

def z835 : W := mkw 0x0fbf7ffbef901222 0x01bfffffff000000

def z836 : W := mkw 0x0001011888000000 0x01af8f3cfc000000

def z837 : W := mkw 0x013445ae0ab016aa 0xbfffffff0ff03fff

def z838 : W := mkw 0x40cb8b1cbc6e6cdc 0xfdef8f3cfcfffcfc

def z839 : W := mkw 0x013445ae0ab116aa 0xbff07fff0ff1ffff

def z840 : W := mkw 0x404a8a04106e2ccc 0x7c400f0000ee3ccc

def z841 : W := mkw 0x010005ae0ab016aa 0xbec00fff0ff03fff

def z842 : W := mkw 0x133eeec024ddbb00 0xf1ffffc0fcffff00

def z843 : W := mkw 0x2475d037c0f900a0 0xc1fff03ff0ffc000

def z844 : W := mkw 0x008b0b18ac000000 0x008f803cfc000000

def z845 : W := mkw 0x2070800410fb40f0 0xc970000000ffc0f0

def z846 : W := mkw 0x6140800410ff7efe 0xfe40000000ffffff

def z847 : W := mkw 0x0034c00000d90000 0xf17fff0000fffc00

def z848 : W := mkw 0x173474e340919300 0x801070c30011c300

def z849 : W := mkw 0x01383def7fb6f7ff 0x5028773cf0efdc00

def z850 : W := mkw 0x133eeee200ddbb00 0xf1ffffff00ffff00

def z851 : W := mkw 0x0e8f7b7bef000000 0x019ff8ffff000000

def z852 : W := mkw 0x043554b3c2000000 0x01bff0fff3000000

def z853 : W := mkw 0x20419015d0fb40f0 0xc9fff03ff0ffc0f0

def z854 : W := mkw 0x000a3a417506e955 0xffd87fc3ff1fffff

def z855 : W := mkw 0x00830318ac000000 0x00a7873cfc000000

def z856 : W := mkw 0x0ebf7ffbef00040a 0x07bfffffff00000f

def z857 : W := mkw 0x008b0b3aae000000 0x01af8f3fff000000

def z858 : W := mkw 0x013ece8000dd3a00 0xf17fffc000ffff00

def z859 : W := mkw 0x000a3a417506e155 0xefffffc3ff1fe3ff

def z860 : W := mkw 0x1fbf7ffbef009300 0x01bfffffff000300

def z861 : W := mkw 0x0ebf7ffbef000000 0x003ff7fff3000000

def z862 : W := mkw 0x2475d037d0fb40f0 0xedfff83ffcffe0fc

def z863 : W := mkw 0x40cbab5cbd6eadcd 0xfffffffcffffffcf

def z864 : W := mkw 0x1fbf7ffbef911200 0x01bfffffff000000

def z865 : W := mkw 0x0f3474e343901222 0x001070c303000000

def z866 : W := mkw 0x0ebf5fbbef000000 0x01af8f3fff000000

def z867 : W := mkw 0x2445d015d0fb40f0 0xc9eff03cf0ffc0f0

def z868 : W := mkw 0x247de876a5fda1a5 0x262788fc0fe0230f

def z869 : W := mkw 0x4040810c186e2ccc 0x7c400f000cee3ccc

def z870 : W := mkw 0x6040800410ff68f4 0xc840000000ffc0f0

def z871 : W := mkw 0x0eb575fbef000000 0x01bff0ffff000000

def z872 : W := mkw 0x40cb8b1c986e2cc8 0x79ef8f3cf0ee3cc0

def z873 : W := mkw 0x408b0b18ac042804 0x01af8f3cfc000000

def z874 : W := mkw 0x133eeec000d91a00 0xd17fffc000ffdc00

def z875 : W := mkw 0x00419015d06a40d0 0x49eff03cf0efc0c0

def z876 : W := mkw 0x0e8f7ffbef000000 0x008fffffff000000

def z877 : W := mkw 0x0fbf7ffbef001200 0x31bfffffff003f00

def z878 : W := mkw 0x2444d00550fb40f0 0xc840700000ffc0f0

def z879 : W := mkw 0x0ebf7ffbef000000 0x2dffffffff0020cc

def z880 : W := mkw 0x40c3b35dc968cd99 0x9237f7ff03f1df33

def z881 : W := mkw 0x2475d037d0fb40f0 0xc89ff03ff01fc0f0

def z882 : W := mkw 0x2c75d037d3fb40f0 0xc9fff03ff3ffc0f0

def z883 : W := mkw 0x0cbf5b3bef000000 0x01bfff3fff000000

def z884 : W := mkw 0x40c3831c986e2ccc 0x7def873cf0ee3ccc

def z885 : W := mkw 0x0ebf7ffbef000000 0x009ff0ffff000000

def z886 : W := mkw 0x373454a340915230 0x801070030011c030

def z887 : W := mkw 0x0eb777fbcb000000 0x01bff7fff3000000

def z888 : W := mkw 0x008b8b1cac6c2c88 0x7def8f3cfcee3ccc

def z889 : W := mkw 0x1b8a2fc82f04bb05 0x36000fc00f003f0f

def z890 : W := mkw 0x40cb8b1cbc6a0ccc 0x1daf8f3cfce01ccc

def z891 : W := mkw 0x008a2b482d04a105 0x26000fc00f00230f

def z892 : W := mkw 0x2445d015d06b40d0 0xc9fff03ff0ffc0f0

def z893 : W := mkw 0x1f3474e34391d311 0x821070c30311c333

def z894 : W := mkw 0x00bb0f98ac000000 0x01bf8ffcfc000000

def z895 : W := mkw 0x0eb777fbef000000 0x00b7f7ffff000000

def z896 : W := mkw 0x2475d037d0fb44f8 0xfdfff03ff0fffcfc

def z897 : W := mkw 0x0a8b3fd9ef000000 0x01bfffffff000000

def z898 : W := mkw 0x0a8b2b58ad000000 0x01af8f3cfc000000

def z899 : W := mkw 0x40c3831cbc6e2ccc 0x7ce7873cfcee3ccc

def z900 : W := mkw 0x008b0f98ae000000 0x01af8ffcff000000

def z901 : W := mkw 0x00093851e5000000 0x01bff8ffff000000

def z902 : W := mkw 0x110aaa4000ddbb00 0xf17fffc000ffff00

def z903 : W := mkw 0x0ebf7ffbef04a100 0x21bfffffff002300

def z904 : W := mkw 0x0fbf7ffbef901222 0xb3fffffffff03f33

def z905 : W := mkw 0x008b0b18ac000000 0x2def8f3cfc0020cc

def z906 : W := mkw 0x008b0b1cac200488 0x11af8f3cfce01c00

def z907 : W := mkw 0x60cb8b1cbc6e6cfc 0x7def8f3cfcee3cfc

def z908 : W := mkw 0x2ebf7ffbef910020 0x01bfffffff000000

def z909 : W := mkw 0x00438214906a08c0 0x59ef873cf0ee1cc0

def z910 : W := mkw 0x1100800410ffffff 0xfe40000000ffffff

def z911 : W := mkw 0x013005ae0ab016aa 0xfff87fff0fffffff

def z912 : W := mkw 0x0eb757bbef000000 0x0027873cf0000000

def z913 : W := mkw 0x2ff7c7be8af916aa 0x1027873c00e01c00

def z914 : W := mkw 0x2ebf7ffbef014010 0x01bfffffff01c000

def z915 : W := mkw 0x53f565dcbcb397cc 0x8c9070fcfc11c3cc

def z916 : W := mkw 0x133eeee202ddbb00 0xf17fffc303ffff00

def z917 : W := mkw 0x40408004106eadcc 0xfc40000000ffffcc

def z918 : W := mkw 0x2040800410fb44f8 0xfc40000000fffcfc

def z919 : W := mkw 0x1336e6c000ddbb00 0xf077f7c000ffff00

def z920 : W := mkw 0x02bf6ffaae000000 0x01bfffffff000000

def z921 : W := mkw 0x408b8b18ac4c2c0c 0x75ef8f3cfcee3c0c

def z922 : W := mkw 0x2445d037d06b40f0 0xc9dff03ff01fc0f0

def z923 : W := mkw 0x053554b3c0901200 0xb1fffffff0f03f00

def z924 : W := mkw 0x40c0810c3c6e2ccc 0x7c4000000cee3ccc

def z925 : W := mkw 0x000030417502c155 0xcfd870c3ff1fc3ff

def z926 : W := mkw 0x133eeec000ddbb00 0xf37fffc303ffff33

def z927 : W := mkw 0x0ebf7a73e5000000 0x01bff8ffff000000

def z928 : W := mkw 0x00011011c0000000 0x01bff03ff0000000

def z929 : W := mkw 0x0ebf7ffbef04a105 0xafffffffff1023ff

def z930 : W := mkw 0x2140800410fb52f2 0xca40000000ffc3f3

def z931 : W := mkw 0x010005ae0a2016aa 0x3fe00fff0fe03fff

def z932 : W := mkw 0x0fbf7ffbef94b300 0xf1ffffffffffff00

def z933 : W := mkw 0x00408004106e28c0 0x7840000000ee3cc0

def z934 : W := mkw 0x00408004106ee1d5 0xee40000000ffe3ff

def z935 : W := mkw 0x0ebf7ffbef008100 0x81bfffffff11c300

def z936 : W := mkw 0x2140858c1afb56fa 0xfe400fc00fffffff

def z937 : W := mkw 0x02bf7fd9ed000000 0x01bfffffff000000

def z938 : W := mkw 0x4140800410fe3eee 0x7c40000000ee3ccc

def z939 : W := mkw 0x013005aa0a901200 0xbff00fff0ff03fff

def z940 : W := mkw 0x40cb8b1cbc6e2ccc 0x3ca78f3cfce03ccc

def z941 : W := mkw 0x408b0b1cac242c8c 0x3def8f3cfce03ccc

def z942 : W := mkw 0x2475d033d0db4070 0xc1bff03ff01fc030

def z943 : W := mkw 0x40c3831cac680c88 0x10a7873cfce01c00

def z944 : W := mkw 0x008b1b19ec000000 0x01bfff3ffc000000

def z945 : W := mkw 0x53bf6fd8ac04bf0c 0x35bffffcfc003f0c

def z946 : W := mkw 0x0eb757bbca000000 0x00a7873ff0000000

def z947 : W := mkw 0x40408004106eadcd 0x7e40000000ee3fcf

def z948 : W := mkw 0x3775d4b7d0fb52f0 0xc9fff03ff0ffc0f0

def z949 : W := mkw 0x0000100175024055 0xefd878c3ff1fe3ff

def z950 : W := mkw 0x133eeec000ddbb00 0xfdffffc00cffffcc

def z951 : W := mkw 0x40cb8b1cbc6e6cdd 0x7fef8f3cfcee3cff

def z952 : W := mkw 0x40c3831cbc6a0ccc 0x5def873cfcee1ccc

def z953 : W := mkw 0x008b2b58ac04a100 0xe1fffffcfc1fe300

def z954 : W := mkw 0x40cb8b1cac6c2c88 0x71ef8f3cfcee3c00

def z955 : W := mkw 0x0e8b3ffbef000000 0x01af8fffff000000

def z956 : W := mkw 0x0c81113fff2244ff 0x0e80003fff0000ff

def z957 : W := mkw 0x1b8a2fc82f04bf0a 0x36000fc00f003f0f

def z958 : W := mkw 0x0e357073c1000000 0x01bff03ff0000000

def z959 : W := mkw 0x1fbf7ffbef04bb00 0xf1ffffffff1fff00

def z960 : W := mkw 0x133eeee202ddbb22 0xf17fffc000ffff00

def z961 : W := mkw 0x013005ae0ab016aa 0x3ea00fff0fe03fff

def z962 : W := mkw 0x2fbf7ffbef915232 0x83bfffffff11c333

def z963 : W := mkw 0x6040800410ffedfd 0xfe40000000ffffff

def z964 : W := mkw 0x4140800410fe3ecc 0xfc40000000fe3fcc

def z965 : W := mkw 0x0ebf7ffbef042800 0x31bfffffff003c00

def z966 : W := mkw 0x0ebf7ffbef000000 0x002ffffcff000000

def z967 : W := mkw 0x364ffa51f54fe955 0x400ff000f00fc000

def z968 : W := mkw 0x2040800410fb40f5 0xce40000000ffc0ff

def z969 : W := mkw 0x0c8b3b7bef000000 0x01bfffffff000000

def z970 : W := mkw 0x000030417506e155 0xeed070c3ff1fe3ff

def z971 : W := mkw 0x418a2fc82f04bf0f 0x36000fc00f003f0f

def z972 : W := mkw 0x40cb8b1cbc6eadcd 0x7fef8f3cfcee3fcf

def z973 : W := mkw 0x40cbab5cbc6eadcc 0x7def8ffcfcee3fcc

def z974 : W := mkw 0x2445d015d06b40d0 0x488ff03cf00fc0c0

def z975 : W := mkw 0x008b0b18ac042000 0x61ef8f3cfc0e2000

def z976 : W := mkw 0x0ebf7ffbef04a105 0x01bfffffff000000

def z977 : W := mkw 0x40c3831c986a0cc8 0x7def8f3cfcee3ccc

def z978 : W := mkw 0x0ebf7ffbef004010 0x81bfffffff11c030

def z979 : W := mkw 0x24355033d0934070 0xc9fff03ff01fc0f0

def z980 : W := mkw 0x0ebf7ffbef000000 0x83bfffffff100333

def z981 : W := mkw 0x40cb8b1cbc6e2cee 0x7fef8f3cfcee3cff

def z982 : W := mkw 0x120a3a417506e955 0xefd878c3ff1fe3ff

def z983 : W := mkw 0x0c355033c3000000 0x01bff03ff3000000

def z984 : W := mkw 0x40cb8b1cbc6e2ccc 0x7dff8fffffee3ccc

def z985 : W := mkw 0x4ebf7ffbef00040c 0x05bfffffff00000c

def z986 : W := mkw 0x2140800410fff7ff 0xfe40000000ffffff

def z987 : W := mkw 0x528a2b482c04ad0c 0x34000f000c003c0c

def z988 : W := mkw 0x40c3831c986a0cc8 0x502f873cf0ee1c00

def z989 : W := mkw 0x043554b3c0000000 0x01bffffff0000000

def z990 : W := mkw 0x0cb55033e5000000 0x01bff03ff0000000

def z991 : W := mkw 0x000b8a10804c2800 0x71ef8f3cf0ee3c00

def z992 : W := mkw 0x243d7873e591c131 0x83bff8ffff11c333

def z993 : W := mkw 0x0435513bc8000000 0x01bfff3ffc000000

def z994 : W := mkw 0x0035401080000000 0x01bff03cf0000000

def z995 : W := mkw 0x2040800410ff60f4 0xec40000000ffe0fc

def z996 : W := mkw 0x40ca8a04346e2ccc 0x7c40000000ee3ccc

def z997 : W := mkw 0x043d7873c004a100 0xe1fff8fff01fe300

def z998 : W := mkw 0x4040b045516eeddd 0xfe5070c303ffffff

def z999 : W := mkw 0x2545d599da4b565a 0x760fffc0ff0fff0f

def z1000 : W := mkw 0x40cb8b1cbc6e2ccc 0xffef8f3cfcfe3fff

def z1001 : W := mkw 0x0b8a2fc82f04b70f 0x36000fc00f003f0f

def z1002 : W := mkw 0x40cb8b1cac6c2c8c 0x35af8f3cfce03c0c

def z1003 : W := mkw 0x04bf7b7bed000000 0x01bfffffff000000

def z1004 : W := mkw 0x2475d4b7d2fb40f0 0xc9fff0fff3ffc0f0

def z1005 : W := mkw 0x2040800410fb00e0 0x4840000000ee00c0

def z1006 : W := mkw 0x0036c20000d90800 0xd17ff70000ffdc00

def z1007 : W := mkw 0x1ebf7ffbef04a900 0x01bfffffff000000

def z1008 : W := mkw 0x053555bbca00160a 0x37bfffffff003f0f

def z1009 : W := mkw 0x000838417506e155 0xfff87fc3ffffffff

def z1010 : W := mkw 0x4041811c986e2ccc 0x7def8f3cfcee3ccc

def z1011 : W := mkw 0x0ebf7ffbef04a105 0xe7ffffffff1fe30f

def z1012 : W := mkw 0x60ca8b0c3cff6cfc 0xfc400f000cfffcfc

def z1013 : W := mkw 0x2575d4b7d2fb52f2 0xc9fff03ff0ffc0f0

def z1014 : W := mkw 0x408a2b482c04ad0c 0x34000fc00c003f0c

def z1015 : W := mkw 0x0a8b0f98ae000000 0x01af8f3cfc000000

def z1016 : W := mkw 0x60408004106f6cdc 0x7c40000000effccc

def z1017 : W := mkw 0x008b2b58ad04a105 0x27af8ffcff00230f

def z1018 : W := mkw 0x20408004106b40f0 0x48000000000fc0f0

def z1019 : W := mkw 0x60408004106e6cfc 0x7c40000000ee3cfc

def z1020 : W := mkw 0x00408004106e20c4 0x6c40000000ee20cc

def z1021 : W := mkw 0x00090810a4000000 0x01af883cfc000000

def z1022 : W := mkw 0x000010015006e155 0xefd878c3ff1fe3ff

def z1023 : W := mkw 0x00810118ac000000 0x01af803cfc000000

def z1024 : W := mkw 0x2575d4b7d0fb52f0 0xc9fff0fff0ffc3f0

def z1025 : W := mkw 0x40cb8b1cbc6e2ccc 0xfdff8ffcfcfe3fcc

def z1026 : W := mkw 0x0cb5513bca000000 0x01bff03ff0000000

def z1027 : W := mkw 0x043d7dfbef000000 0x01bfffffff000000

def z1028 : W := mkw 0x000838416504a100 0xefd878c3ff1fe3ff

def z1029 : W := mkw 0x40cb8b18bc4e2844 0x71ef8f3cfcee3c00

def z1030 : W := mkw 0x0435d033c0490000 0x41bff03ff00fc000

def z1031 : W := mkw 0x04355037d0b240f0 0xc9fff03ff0ffc0f0

def z1032 : W := mkw 0x0eb757bbca000000 0x01bfffffff000000

def z1033 : W := mkw 0x0e8f7b59ed000000 0x01bfffffff000000

def z1034 : W := mkw 0x018b0f98ae00160a 0x37af8ffcff003f0f

def z1035 : W := mkw 0x043d7873e504a105 0x27bff8ffff00230f

def z1036 : W := mkw 0x2040b04551fbc1f1 0xca5070c303ffc3f3

def z1037 : W := mkw 0x0034d02750fb40f0 0xc9fff03ff0ffc0f0

def z1038 : W := mkw 0x04357073c1000000 0x01bff0fff3000000

def z1039 : W := mkw 0x40cb8b1cbc6e2ccc 0x7fef8f3fffee3cff

def z1040 : W := mkw 0x2475d037d0fb40f0 0xcbfff0fff3ffc3f3

def z1041 : W := mkw 0x0ebf7ffbef04e111 0xe3ffffffff1fe333

def z1042 : W := mkw 0x0ebf7ffbef000000 0x013ffffcf0000000

def z1043 : W := mkw 0x173f7ef3c004bb00 0x31bffffff0003f00

def z1044 : W := mkw 0x0134c48000d91200 0xd17ff70000ffdc00

def z1045 : W := mkw 0x0e3d7cf3e7000000 0x01bff8ffff000000

def z1046 : W := mkw 0x40cbab5cbc6e2ccc 0x7dfffffcfcee3ccc

def z1047 : W := mkw 0x02bf4f98ac000000 0x01af8f3cfc000000

def z1048 : W := mkw 0x133eeec002ddbb02 0xf37fffc003ffff03

def z1049 : W := mkw 0x5374e4c410ffbfcc 0xfc5070c000ffffcc

def z1050 : W := mkw 0x133eeec000ddbb22 0xf37fffc000ffff33

def z1051 : W := mkw 0x40408004106a0cc8 0x5840000000ee1cc0

def z1052 : W := mkw 0x008b3b59ed00c111 0x83bfffffff11c333

def z1053 : W := mkw 0x41408004106e3ece 0x7e40000000ee3fcf

def z1054 : W := mkw 0x0035c01080d90000 0xc1fff03cf0ffc000

def z1055 : W := mkw 0x2040800410fb40f0 0xc958700000ffc0f0

def z1056 : W := mkw 0x253474e34391d333 0x821070c30311c333

def z1057 : W := mkw 0x0e3f7ef3c3000000 0x01bffffff3000000

def z1058 : W := mkw 0x1fbf7ffbef95b300 0xe1ffffffff1fe300

def z1059 : W := mkw 0x4140858c1a6e3ece 0x7e400fc00fee3fcf

def z1060 : W := mkw 0x408a2b482d04ad0d 0x34000f000c003c0c

def z1061 : W := mkw 0x1fbf7ffbef95bb00 0xb1bfffffff11ff00

def z1062 : W := mkw 0x40408004106a04cc 0x4c40000000ee00cc

def z1063 : W := mkw 0x253555bbca915232 0x83bfffffff11c333

def z1064 : W := mkw 0x2475d037d0fb40f0 0xc86ff03cf0ffc0f0

def z1065 : W := mkw 0x0ebf7ffbca000000 0x01bffffff0000000

def z1066 : W := mkw 0x40c1811cbc6a04cc 0x7def8f3cfcee3ccc

def z1067 : W := mkw 0x0ebf4fbaae000000 0x002f873cf0000000

def z1068 : W := mkw 0x20408004106b40d0 0x4840000000efc0c0

def z1069 : W := mkw 0x2475d037d0fb40f0 0xe9fff8fff0ffe3f0

def z1070 : W := mkw 0x0ebf7ffbef000000 0x31ffffffffe03c00

def z1071 : W := mkw 0x0c8b0b3aae000000 0x01af8f3cfc000000

def z1072 : W := mkw 0x0001011c88200488 0x3def8f3cfce03ccc

def z1073 : W := mkw 0x2475d4b7d0fb40f0 0xc9fffffff0ffc0f0

def z1074 : W := mkw 0x4048a844106eadcc 0xfd5878c000ffffcc

def z1075 : W := mkw 0x0ebf7ffbef000000 0xa1ffffffff102300

def z1076 : W := mkw 0x2475d037d0fb40f0 0x49eff03cf0efc0c0

def z1077 : W := mkw 0x20408004106a40f0 0x4840000000ee00f0

def z1078 : W := mkw 0x3777c7be8af91eaa 0x1027873c00e01c00

def z1079 : W := mkw 0x2445d033d04b4050 0x408ff03ff00fc000

def z1080 : W := mkw 0x5fbf7ffbef04bf0c 0x35bfffffff003f0c

def z1081 : W := mkw 0x0a8a2fc82f04a100 0x20000fc00f002300

def z1082 : W := mkw 0x40408004106e2ccc 0x7d600f0000ee3ccc

def z1083 : W := mkw 0x0c8b1b19ed000000 0x01af8f3cfc000000

def z1084 : W := mkw 0x04355033c0000000 0x00a7803ff0000000

def z1085 : W := mkw 0x4ecffa51f54ee955 0x400ff000f00fc000

def z1086 : W := mkw 0x2475d037d1fb40f1 0xcbfff03ff3ffc0f3

def z1087 : W := mkw 0x0eb747ba8a000000 0x01af873cf0000000

def z1088 : W := mkw 0x373f7ef3c091d330 0x81bffffff011c330

def z1089 : W := mkw 0x2040800410fb40f0 0xefd008c30fffe3ff

def z1090 : W := mkw 0x64c1113ffd2244fd 0x0e80003fff0000ff

def z1091 : W := mkw 0x2040800410fb40f0 0x0800000000e000f0

def z1092 : W := mkw 0x0eb747baae000000 0x00a7873cfc000000

def z1093 : W := mkw 0x008b0b18ac000000 0x01bf8fffff000000

def z1094 : W := mkw 0x2475c03690fb00e0 0xc9fff03cf0ffc0c0

def z1095 : W := mkw 0x40cb8b1cbc6eadcc 0xfdef8f3cfcffffcc

def z1096 : W := mkw 0x2475d037d06b40d0 0x49fff03ff0efc0c0

def z1097 : W := mkw 0x063f7a73c0000000 0x01bff03ff0000000

def z1098 : W := mkw 0x2075c01490fb40f0 0xc9fff03cf0ffc0f0

def z1099 : W := mkw 0x133eeec000ddbb00 0x513fffc000efdc00

def z1100 : W := mkw 0x0fbf7ffbef901200 0xbffffffffff03fff

def z1101 : W := mkw 0x04bf4b3aac000000 0x01af8f3cfc000000

def z1102 : W := mkw 0x2445d011d04b4050 0x41aff03cf00fc000

def z1103 : W := mkw 0x40488804346e2ccc 0x7c4008000cee3ccc

def z1104 : W := mkw 0x2575d4b7d2fb52f2 0xeffff8ffffffe3ff

def z1105 : W := mkw 0x2f3474e343915232 0x821070c30311c333

def z1106 : W := mkw 0x000a8b0c3c6e2ccc 0x7def8f3cfcee3ccc

def z1107 : W := mkw 0x2040900550fb40f0 0xc850700300ffc0f0

def z1108 : W := mkw 0x133eeee202ddbb22 0xffffffc30fffffff

def z1109 : W := mkw 0x003eea4000dda900 0xf17fffc000ffff00

def z1110 : W := mkw 0x0ebf7ef3e5000000 0x01bffffff0000000

def z1111 : W := mkw 0x0ebf7ffbef04e115 0xa7bfffffff11e33f

def z1112 : W := mkw 0x6040800410fb44fc 0xcc40000000ffc0fc

def z1113 : W := mkw 0x2475d037d2fb40f2 0xcbfff03ff3ffc0f3

def z1114 : W := mkw 0x130eeec0004dbb00 0x716fffc000efff00

def z1115 : W := mkw 0x2475d037d0fb40f0 0xc17ff03cf0ffc000

def z1116 : W := mkw 0x008b0a10a4000000 0x01af803cf0000000

def z1117 : W := mkw 0x028b2fd8ac000000 0x01af8ffcfc000000

def z1118 : W := mkw 0x4a8a2fc82f04ad0d 0x36000fc00f003f0f

def z1119 : W := mkw 0x40408004106e2ccc 0x5000000000ee1c00

def z1120 : W := mkw 0x0fbf7ffbef001202 0x03bfffffff000303

def z1121 : W := mkw 0x2074c00410fb40f0 0xc850700000ffc0f0

def z1122 : W := mkw 0x133eeec000ddbb00 0xf77fffc00fffff0f

def z1123 : W := mkw 0x033eeec000d91200 0xf17fffc000ffff00

def z1124 : W := mkw 0x003105ba8a000000 0x01bf8fffff000000

def z1125 : W := mkw 0x120eea40004da900 0xf17fffc000ffff00

def z1126 : W := mkw 0x0ebf6ffaae000000 0x01bffffcfc000000

def z1127 : W := mkw 0x133474e34391d333 0x821070c30311c333

def z1128 : W := mkw 0x53f7c7be8af91eaa 0x1027873c00e01c00

def z1129 : W := mkw 0x008b0b18ac000000 0xafff8fffff1023ff

def z1130 : W := mkw 0x2475d037d0fb40f0 0xc9fff8ffffffc0f0

def z1131 : W := mkw 0x04355033c0000000 0xaffff8ffff1023ff

def z1132 : W := mkw 0x65f7c7be8af91eaa 0x1027873c00e01c00

def z1133 : W := mkw 0x04bf5a33e4000000 0x01bff03ff0000000

def z1134 : W := mkw 0x40cb8b1cbc6e2ccc 0xfdff8f3ffcfe3cfc

def z1135 : W := mkw 0x40cb8b1cbc6e2ccc 0x742f8f3cfcee3c0c

def z1136 : W := mkw 0x0fbf7ffbef90162a 0xb7bfffffff103f3f

def z1137 : W := mkw 0x5140800410ff3ecc 0x7c40000000ee3ccc

def z1138 : W := mkw 0x2575d037d0fb52f2 0xcbfff03ff0ffc3f3

def z1139 : W := mkw 0x2575d4b7d2fb56fa 0xfffff0fff3ffffff

def z1140 : W := mkw 0x0fbf7ffbef90d333 0x83bfffffff11c333

def z1141 : W := mkw 0x40cb8b1cbc6eeddd 0x7def8f3cfceffccc

def z1142 : W := mkw 0x0e8f4b18ac000000 0x01af8f3cfc000000

def z1143 : W := mkw 0x0075c03690fb00e0 0xc9fff03ff0ffc0f0

def z1144 : W := mkw 0x0ebf7fd9ed000000 0x01bffffcfc000000

def z1145 : W := mkw 0x0a8a2fc82f04a105 0x00000fc00f000000

def z1146 : W := mkw 0x0fbf7ffbef901200 0x11bfffffffe01c00

def z1147 : W := mkw 0x120eea40004da900 0x502ff70000efdc00

def z1148 : W := mkw 0x000838417506e155 0xce9870c3ff1fc3ff

def z1149 : W := mkw 0x0a8a3a417506e155 0xefd878c3ff1fe3ff

def z1150 : W := mkw 0x1fbf7ffbef919300 0xb1fffffffff1ff00

def z1151 : W := mkw 0x0435d033d0db4050 0xc9fff03ff0ffc0f0

def z1152 : W := mkw 0x2040800410ffe1f5 0xc840000000ffc0f0

def z1153 : W := mkw 0x40408004106eeddd 0x7c40000000effccc

def z1154 : W := mkw 0x0fbf7ffbef901200 0x81bfffffff100300

def z1155 : W := mkw 0x44bf5b3bec042c0c 0x35bfff3ffc003c0c

def z1156 : W := mkw 0x0130058c08b01688 0xbff00fff0ff03fff

def z1157 : W := mkw 0x0ebf7ffbef000000 0x27bfffffff00230f

def z1158 : W := mkw 0x033e6ec00094b300 0xf17fffc000ffff00

def z1159 : W := mkw 0x130aaec0004cbb00 0xf17fffc000ffff00

def z1160 : W := mkw 0x000838415006e150 0xefd878c3ff1fe3ff

def z1161 : W := mkw 0x2048a84435ffe1f5 0xee4008c00fffe3ff

def z1162 : W := mkw 0x0cb5513bef000000 0x00a7803fff000000

def z1163 : W := mkw 0x4040800410fe2cec 0xfc40000000fe3cfc

def z1164 : W := mkw 0x2435d033c0d94030 0xc1fff03ff0ffc030

def z1165 : W := mkw 0x01bb0f98ac901200 0xb1ff8ffcfcf03f00

def z1166 : W := mkw 0x1fbf7ffbef04bb05 0x37bfffffff003f0f

def z1167 : W := mkw 0x3140800410fb5af0 0xd840000000ffdcf0

def z1168 : W := mkw 0x04355033c0900020 0x81bff03ff0100030

def z1169 : W := mkw 0x063756b3c0000000 0x01bff73ff0000000

def z1170 : W := mkw 0x40408004106e6cdc 0xfc40000000fffcfc

def z1171 : W := mkw 0x130eea4000ddbb00 0xf16fff0000ffff00

def z1172 : W := mkw 0x0e8f7b7bef000000 0x01afff3fff000000

def z1173 : W := mkw 0x53caafcc3cffbfcc 0xfc400fc00cffffcc

def z1174 : W := mkw 0x04355033c0000000 0x01bff8ffff000000

def z1175 : W := mkw 0x00bf4b18ac000000 0x01bfff3cfc000000

def z1176 : W := mkw 0x4140800410feffff 0xfe40000000ffffff

def z1177 : W := mkw 0x2574d4a752fb56fa 0xfe5070c303ffffff

def z1178 : W := mkw 0x2575d037d0fb56fa 0xd9fff03ff0ffdcf0

def z1179 : W := mkw 0x40cb8b1cbc6e2ccc 0xfdffff3cfcfffccc

def z1180 : W := mkw 0x0008384175024050 0xefd878c3ff1fe3ff

def z1181 : W := mkw 0x1334e4c000d99300 0xf17fffc000ffff00

def z1182 : W := mkw 0x0ebf7b7bef000000 0x01bff03fff000000

def z1183 : W := mkw 0x008b8b18bc4e2844 0x7def8f3cfcee3ccc

def z1184 : W := mkw 0x2040800410fb40f0 0xee40000000ffe3ff

def z1185 : W := mkw 0x1336c68000ddbb00 0xf17ff70000ffff00

def z1186 : W := mkw 0x24755037d02240f0 0xc9fff03ff01fc0f0

def z1187 : W := mkw 0x1f3474e343911200 0x001070c303000000

def z1188 : W := mkw 0x023e7feb6f000000 0x01bfffffff000000

def z1189 : W := mkw 0x40c1111dfc2244dc 0x0c80003ffc0000fc

def z1190 : W := mkw 0x52cbab5cbc6eadcc 0x7def8f3cfcee3ccc

def z1191 : W := mkw 0x123eeec0004da900 0x717fffc000effc00

def z1192 : W := mkw 0x133eeec000ddbb00 0x702fffc000efff00

def z1193 : W := mkw 0x1fbf7ffbef919322 0x83bfffffff11c333

def z1194 : W := mkw 0x0ebf7ffbef000000 0x00aff73fff000000

def z1195 : W := mkw 0x004b8a14b46e28c4 0x7def8f3cfcee3ccc

def z1196 : W := mkw 0x24355033c0014010 0x01bff03ff001c000

def z1197 : W := mkw 0x000b0a1080000000 0x01af8f3cf0000000

def z1198 : W := mkw 0x0ebf7ffbef000000 0x00a78fffff000000

def z1199 : W := mkw 0x0e8f7b7bef000000 0x000ff03cf0000000

def z1200 : W := mkw 0x2575d037d0fb52f0 0xf9fff03ff0fffff0

def z1201 : W := mkw 0x023eeec000dd2800 0xf17fffc000fffc00

def z1202 : W := mkw 0x40cbab5cbd6e2ccc 0x7def8ffcffee3ccc

def z1203 : W := mkw 0x40cb8b1cbd6e2ccd 0x7fef8f3cffee3ccf

def z1204 : W := mkw 0x2475d033d04b4050 0x402ff03cf00fc000

def z1205 : W := mkw 0x043d7873c0000000 0x01bff8fff0000000

def z1206 : W := mkw 0x2e74f4e753fb40f0 0xc85070c303ffc0f0

def z1207 : W := mkw 0x40cbab5cbc6eadcc 0x7defff3cfceffccc

def z1208 : W := mkw 0x1f3eeee202ddbb00 0xf17fffc000ffff00

def z1209 : W := mkw 0x2575d4b7d0fb52f0 0xd9fff73ff0ffdcf0

def z1210 : W := mkw 0x24355033c0004030 0x01bff03ff0000030

def z1211 : W := mkw 0x2441113fff2244ff 0x0e80003fff0000ff

def z1212 : W := mkw 0x0e8f7a51e5000000 0x01aff03cf0000000

def z1213 : W := mkw 0x40cb8b1cbc6e2ccc 0x5caf873cfcee1ccc

def z1214 : W := mkw 0x04355033d0024050 0x41bff03ff00fc000

def z1215 : W := mkw 0x0140800410fa16ea 0xfe40000000fe3fff

def z1216 : W := mkw 0x40cb8b1cbc6eeddd 0xffff8fffffffffff

def z1217 : W := mkw 0x3040800410ffe9f0 0xc840000000ffc0f0

def z1218 : W := mkw 0x2575d4b7d0fb56fa 0xfffffffff0ffffff

def z1219 : W := mkw 0x24bf5b3bec914030 0x81bfff3ffc11c030

def z1220 : W := mkw 0x2575d4b7d0fb52f0 0xffffffffffffffff

def z1221 : W := mkw 0x24355033c0910020 0x01bff03ff0000000

def z1222 : W := mkw 0x2441113fd82244f8 0x0c80003ffc0000fc

def z1223 : W := mkw 0x3140800410fbd3f0 0xc840000000ffc3f0

def z1224 : W := mkw 0x1fbf7ffbef91d311 0x83bfffffff11c333

def z1225 : W := mkw 0x0ebf7ffbef000005 0x07bfffffff00000f

def z1226 : W := mkw 0x133eeec024ddbb04 0xf57fffc00cffff0c

def z1227 : W := mkw 0x0083031888000000 0x01af873cf0000000

def z1228 : W := mkw 0x0fbf7ffbef00160a 0xbfffffffff103fff

def z1229 : W := mkw 0x04355033c0900000 0x81fff03ff0f00000

def z1230 : W := mkw 0x0f3474e34390d333 0x821070c30311c333

def z1231 : W := mkw 0x40c1113fff2244ff 0x0e80003fff0000ff

def z1232 : W := mkw 0x2474f06751ffe1f5 0xee5070c303ffe3ff

def z1233 : W := mkw 0x023f6ed080000000 0x01bffffcf0000000

def z1234 : W := mkw 0x1e8ffa51f54fe955 0x400ff000f00fc000

def z1235 : W := mkw 0x0e3575fbcb000000 0x01bfffffff000000

def z1236 : W := mkw 0x0041811c986a04c8 0x59ef873cf0ee1cc0

def z1237 : W := mkw 0x133eeec000ddbb00 0x716fff0000effc00

def z1238 : W := mkw 0x2441113fda2244fa 0x0880003ff00000f0

def z1239 : W := mkw 0x40cb8b1cbc6e2ccc 0x51af8f3cfcee1c00

def z1240 : W := mkw 0x2474c02610fb40f0 0xc840000000ffc0f0

def z1241 : W := mkw 0x0435403280000000 0x01af803cf0000000

def z1242 : W := mkw 0x41bb0fbaae043e0e 0x37bf8fffff003f0f

def z1243 : W := mkw 0x138b2fd8ac04bb00 0x31af8ffcfc003f00

def z1244 : W := mkw 0x4040800410ff2ccc 0xfc40000000fffccc

def z1245 : W := mkw 0x0ebf7ffbef04a100 0xefffffffff1fe3ff

def z1246 : W := mkw 0x113eca0000ddbb00 0xf17fff0000ffff00

def z1247 : W := mkw 0x2475d037d0fb40f0 0x48aff03ff0efc0f0

def z1248 : W := mkw 0x0f3445ae0ab016aa 0xbff00fff0ff03fff

def z1249 : W := mkw 0x0eb757bbef000000 0x01bff73fff000000

def z1250 : W := mkw 0x123eea4000dda900 0xf17fff0000fffc00

def z1251 : W := mkw 0x048f5b19ec000000 0x01afff3cfc000000

def z1252 : W := mkw 0x088b0b18af000000 0x01af8f3cff000000

def z1253 : W := mkw 0x0eb757bbef000000 0x01b78fffff000000

def z1254 : W := mkw 0x534aaec4106ebfcc 0x7c400fc000ee3fcc

def z1255 : W := mkw 0x7140800410fffffc 0xfc40000000fffffc

def z1256 : W := mkw 0x04355033c0000000 0x89fff03ff01000f0

def z1257 : W := mkw 0x0ebf7ffbef004011 0x03bfffffff000033

def z1258 : W := mkw 0x408b0b18ac00040c 0x05af8f3cfc00000c

def z1259 : W := mkw 0x2140800410fb56fa 0xd840000000ffdcf0

def z1260 : W := mkw 0x538a2fc82d04bf0d 0x36000fc00f003f0f

def z1261 : W := mkw 0x0ebf7ffbef000022 0x03bfffffff000033

def z1262 : W := mkw 0x008b0b18ac000408 0x35af8f3cfc003c0c

def z1263 : W := mkw 0x373474e34191d331 0x821070c30311c333

def z1264 : W := mkw 0x3374e4c410fbd3f0 0xc85070c000ffc3f0

def z1265 : W := mkw 0x0fbf7ffbef00160a 0x11bfffffff001c00

def z1266 : W := mkw 0x2475d037d0fb40f0 0xf9ffff3ff0fffcf0

def z1267 : W := mkw 0x0ebf7ffbef00c111 0xafffffffff11e3ff

def z1268 : W := mkw 0x000a8a00004c2800 0xf17fff0000fffc00

def z1269 : W := mkw 0x133eeec000ddbb00 0xd03ff7c000ffdf00

def z1270 : W := mkw 0x6474d02750ff6cfc 0xfc50700300fffcfc

def z1271 : W := mkw 0x133eeec025ddbb00 0xf17fffc00fffff00

def z1272 : W := mkw 0x2040800410fb40f0 0xc9d0000300ffc0f0

def z1273 : W := mkw 0x2040800410ff68f0 0xf840000000fffcf0

def z1274 : W := mkw 0x2575d037d0fb56fa 0xfffff8ffffffffff

def z1275 : W := mkw 0x0ebf7ffbef04a100 0x41bfffffff0fc000

def z1276 : W := mkw 0x50cb8b1cbc6fadcc 0x7def8f3cfceffccc

def z1277 : W := mkw 0x0ebf7ffbef000000 0x01bff73ff0000000

def z1278 : W := mkw 0x133eeec000ddbb05 0xf77fffc000ffff0f

def z1279 : W := mkw 0x130eeec000ddbb00 0xf04fffc000ffff00

def z1280 : W := mkw 0x0e8f7a73e5000000 0x008ff03ff0000000

def z1281 : W := mkw 0x2445d037d06b40f0 0x49eff03ff0efc0f0

def z1282 : W := mkw 0x0fbf7ffbef90160a 0xb7fffffffff03f0f

def z1283 : W := mkw 0x40cbab5cbc6eeddd 0xfffffffcfcffffff

def z1284 : W := mkw 0x0cbd797bef000000 0x01bff8ffff000000

def z1285 : W := mkw 0x40cbab5cbc6eadcc 0xffffffffffffffff

def z1286 : W := mkw 0x0ebf7ffbef900020 0x81bfffffff100030

def z1287 : W := mkw 0x40cb8b1cac680c88 0x3def8f3cfce03ccc

def z1288 : W := mkw 0x5140800410ffffdd 0xfe40000000ffffff

def z1289 : W := mkw 0x008b1b19ed000000 0x01af8f3fff000000

def z1290 : W := mkw 0x00719037d0fa40f0 0xc9fff03ff0ffc0f0

def z1291 : W := mkw 0x3140800410fffbf5 0xfe40000000ffffff

def z1292 : W := mkw 0x004b8b1c986e2cc8 0x7def8f3cfcee3ccc

def z1293 : W := mkw 0x0ebf7ffbef000408 0x35bfffffff003c0c

def z1294 : W := mkw 0x000aaa40004ca900 0x716fff0000effc00

def z1295 : W := mkw 0x133eeec000ddbb00 0xf1ffffc30fffff00

def z1296 : W := mkw 0x0ebf7ffbef00c111 0x01bfffffff01c000

def z1297 : W := mkw 0x0abf6fd8af000000 0x01bffffcff000000

def z1298 : W := mkw 0x0ebf7ffbef008101 0x03bfffffff000303

def z1299 : W := mkw 0x00cb8b1cbc6a04c8 0x7def8f3cfcee3ccc

def z1300 : W := mkw 0x1134c48000ddbb00 0xf17fffc000ffff00

def z1301 : W := mkw 0x2440902750fb40f0 0xc840000300ffc0f0

def z1302 : W := mkw 0x408b0b18ac000c08 0x11af8f3cfc001c00

def z1303 : W := mkw 0x5140800410ffbfee 0xfe40000000ffffff

def z1304 : W := mkw 0x2170848410fb52f0 0xf9700fc000fffff0

def z1305 : W := mkw 0x00bb3ffbef000000 0x01bfffffff000000

def z1306 : W := mkw 0x008b0b18ac000000 0x002f873cf0000000

def z1307 : W := mkw 0x2475d037d06b40f0 0x49bff03ff00fc0f0

def z1308 : W := mkw 0x04b7533bc8000000 0x01bff73ff0000000

def z1309 : W := mkw 0x008b8b18ac480800 0x11af8f3cfce01c00

def z1310 : W := mkw 0x0ebf5fbbee000000 0x01bfff3ffc000000

def z1311 : W := mkw 0x133eeec001ddbb01 0xf37fffc003ffff03

def z1312 : W := mkw 0x64c1113ffe2244fe 0x0e80003fff0000ff

def z1313 : W := mkw 0x023eeec0004ca900 0xf17fffc000ffff00

def z1314 : W := mkw 0x1336e6c000d99b00 0xd17ff7c000ffdf00

def z1315 : W := mkw 0x133eeec000ddbb00 0xff7fffc000ffffff

def z1316 : W := mkw 0x40cbab5cbd6eadcd 0x7def8f3cfcee3ccc

def z1317 : W := mkw 0x1ebf7ffbef018100 0x01bfffffff01c000

def z1318 : W := mkw 0x40caab4c3d6eeddd 0xfe400fc00fffffff

def z1319 : W := mkw 0x0435513bca000000 0x01bff03fff000000

def z1320 : W := mkw 0x6cc1113fff2244fc 0x0c80003fff0000fc

def z1321 : W := mkw 0x40408004106e2ccc 0xffd008c30ffe3fff

def z1322 : W := mkw 0x0eb75233c0000000 0x01bff03ff0000000

def z1323 : W := mkw 0x00bb0fbaae000000 0x01af8f3cfc000000

def z1324 : W := mkw 0x0030012e08b004a8 0xbff00fff0ff03fff

def z1325 : W := mkw 0x0cbb1fbbef000000 0x01bf8fffff000000

def z1326 : W := mkw 0x1140800410ffbbc0 0xf840000000ffffc0

def z1327 : W := mkw 0x0ebf7ffbef900000 0x81fffffffff00000

def z1328 : W := mkw 0x028f6b58ac000000 0x01afff3cfc000000

def z1329 : W := mkw 0x1336c68000d91a00 0xf17fffc000ffff00

def z1330 : W := mkw 0x40c2830c186e2ccc 0x7c40070000ee3ccc

def z1331 : W := mkw 0x0031003280000000 0x01bf803ff0000000

def z1332 : W := mkw 0x40c3831cbc6a0ccc 0x3de78f3cfce03ccc

def z1333 : W := mkw 0x40cb8b1cbc6e2ccc 0x7c6f873cf0ee3ccc

def z1334 : W := mkw 0x0cb555bbef000000 0x01bfffffff000000

def z1335 : W := mkw 0x0ebf6ffaaf000000 0x01af8ffcff000000

def z1336 : W := mkw 0x000828403406a144 0xefd878c3ff1fe3ff

def z1337 : W := mkw 0x217084a612fb52f2 0xca5000c303ffc3f3

def z1338 : W := mkw 0x3140800410fffffa 0xfe40000000ffffff

def z1339 : W := mkw 0x40c3831cbc6a0ccc 0x1027873cf0e01c00

def z1340 : W := mkw 0x2475d037d0fb40f5 0xcffff03ff0ffc0ff

def z1341 : W := mkw 0x0ebf7a73e5000000 0x002ff03cf0000000

def z1342 : W := mkw 0x0475d037d0fb00c0 0xc9fff03ff0ffc0c0

def z1343 : W := mkw 0x00408004106a40d0 0xc840000000ffc0f0

def z1344 : W := mkw 0x40cb0b1cbc2204cc 0x3def8f3cfce03ccc

def z1345 : W := mkw 0x1336c68000d91a00 0x502ff70000efdc00

def z1346 : W := mkw 0x04355033c0910000 0x81bff03ff011c000

def z1347 : W := mkw 0x40cb8a14b46e28c4 0x79ef8f3cf0ee3cc0

def z1348 : W := mkw 0x40408004106e28c4 0x4840000000ee00c0

def z1349 : W := mkw 0x253454a342915232 0x801070030011c030

def z1350 : W := mkw 0x253445ae0ab116aa 0xbff00fff0ff03fff

def z1351 : W := mkw 0x40cb8b1cbc6e2ccc 0x716f8f3cf0ee3c00

def z1352 : W := mkw 0x2cc1113fff2244fa 0x0e80003fff0000ff

def z1353 : W := mkw 0x2475d015d0fb40d0 0xc9fff03cf0ffc0c0

def z1354 : W := mkw 0x0ebf7ffbef000000 0x89ffffffff1000f0

def z1355 : W := mkw 0x2475d037d0fb40f0 0xc03ff03ff0ffc030

def z1356 : W := mkw 0x0ebf7ffbef000000 0x01afff3cfc000000

def z1357 : W := mkw 0x003005ae0a200488 0xbff00fff0ff03fff

def z1358 : W := mkw 0x008b3b59ed000000 0x01afff3cfc000000

def z1359 : W := mkw 0x2040800410ffe1f0 0xe840000000ffe3f0

def z1360 : W := mkw 0x0eb757bbca000000 0x002ff73cf0000000

def z1361 : W := mkw 0x173574f3c0919300 0x81bff0fff011c300

def z1362 : W := mkw 0x4cc1113fff2244dd 0x0e80003fff0000ff

def z1363 : W := mkw 0x0e8f7b59ed000000 0x002ff73cf0000000

def z1364 : W := mkw 0x50408004106fadcc 0x7c40000000effccc

def z1365 : W := mkw 0x24419037d06a40f0 0xc9fff03ff0ffc0f0

def z1366 : W := mkw 0x4ebf7ffbef000c08 0x11bfffffff001c00

def z1367 : W := mkw 0x0ebf7ef3e7000000 0x01bff0fff3000000

def z1368 : W := mkw 0x048b1b3bec000000 0x01af8f3ffc000000

def z1369 : W := mkw 0x013cecc000ddb300 0xf17fffc000ffff00

def z1370 : W := mkw 0x063f7ffbca000000 0x01bfffffff000000

def z1371 : W := mkw 0x40408004106e2ccc 0x7dc008000cee3ccc

def z1372 : W := mkw 0x2ebf7ffbef91c131 0x83bfffffff11c333

def z1373 : W := mkw 0x334aaec410fffbf0 0xf8400fc000fffff0

def z1374 : W := mkw 0x40408004106e2ccc 0x4c000000000e00cc

def z1375 : W := mkw 0x40cb8b1cac680c88 0x102f873cf0e01c00

def z1376 : W := mkw 0x2475d037d0fb40f0 0x41bff03ff0efc000

def z1377 : W := mkw 0x2040800410fb44fa 0xce40000000ffc0ff

def z1378 : W := mkw 0x000030415102c151 0xefd878c3ff1fe3ff

def z1379 : W := mkw 0x52cffa51f54fe955 0x400ff000f00fc000

def z1380 : W := mkw 0x04355033e5000000 0x01bff03fff000000

def z1381 : W := mkw 0x133445ae0ab116aa 0xbff00fff0ff03fff

def z1382 : W := mkw 0x64cffa51f54fe955 0x400ff000f00fc000

def z1383 : W := mkw 0x4fbf7ffbef043e0e 0x37bfffffff003f0f

def z1384 : W := mkw 0x133eeec000ddbb00 0xd17ff70000ffdc00

def z1385 : W := mkw 0x6040800410ff2cec 0x7c40000000ee3ccc

def z1386 : W := mkw 0x40408004106e2cee 0x7e40000000ee3cff

def z1387 : W := mkw 0x0008180174066054 0xefd878c3ff1fe3ff

def z1388 : W := mkw 0x04b5513bec000000 0x01bff03ffc000000

def z1389 : W := mkw 0x0ebf4fbaae000000 0x01bf8fffff000000

def z1390 : W := mkw 0x2475d033d0db4050 0xc1fff03ff0ffc000

def z1391 : W := mkw 0x0e8f7b59ed000000 0x008ff03cfc000000

def z1392 : W := mkw 0x40488804106e2ccc 0x7d48080000ee3ccc

def z1393 : W := mkw 0x0045c014906b00c0 0x49eff03cf0efc0c0

def z1394 : W := mkw 0x1b3eeec003ddbb00 0xf17fffc003ffff00

def z1395 : W := mkw 0x408b3b59ed04ad0d 0x37bfffffff003f0f

def z1396 : W := mkw 0x538a2fc82e04bf0e 0x36000fc00f003f0f

def z1397 : W := mkw 0x133ece8000dd3a00 0xf17fff0000fffc00

def z1398 : W := mkw 0x008b0b18ac042800 0x31af8f3cfc003c00

def z1399 : W := mkw 0x04357073c100c111 0x83bff0fff311c333

def z1400 : W := mkw 0x5b8a2fc82f04bf0c 0x34000fc00f003f0c

def z1401 : W := mkw 0x0e87533bef000000 0x0087803fff000000

def z1402 : W := mkw 0x4ebf7ffbef042804 0x01bfffffff000000

def z1403 : W := mkw 0x2475d033d04b4050 0xc9fff03ff01fc0f0

def z1404 : W := mkw 0x04011033c0000000 0x01af803ff0000000

def z1405 : W := mkw 0x043d7873e5000000 0x01bff03ff0000000

def z1406 : W := mkw 0x0ebf7ffbef042000 0x61ffffffff0e2000

def z1407 : W := mkw 0x013aaec000dcbb00 0xf17fffc000ffff00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z8,z5,z6]),(0,[z9,z7,z2,z3,z4,z5,z6])],[(0,[z0,z7,z2,z3,z4,z5,z6]),(0,[z10,z7,z2,z4,z11,z5,z6]),(0,[z7,z12,z2,z13,z3,z4,z6])],[(0,[z7,z14,z2,z4,z11,z5,z6]),(0,[z7,z2,z15,z3,z4,z5,z6]),(0,[z16,z7,z2,z13,z4,z5,z6]),(0,[z7,z17,z18,z2,z3,z4,z5]),(0,[z7,z2,z4,z19,z5,z20,z6])],[(0,[z7,z2,z3,z4,z5,z21,z6]),(0,[z7,z2,z3,z22,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z23,z6]),(0,[z7,z2,z3,z4,z5,z23,z24]),(0,[z7,z25,z2,z3,z4,z5,z6]),(0,[z26,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z27,z5,z6])],[(0,[z28,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z29]),(1,[z7,z2,z4,z30,z5,z6]),(0,[z7,z2,z3,z31,z4,z5,z6]),(0,[z7,z12,z18,z2,z3,z4,z6]),(0,[z7,z2,z3,z4,z5,z6,z32])],[(0,[z7,z2,z3,z4,z5,z33,z6]),(0,[z7,z2,z3,z4,z5,z6,z34]),(0,[z7,z2,z3,z35,z4,z5,z6]),(1,[z7,z2,z36,z3,z5,z6]),(0,[z7,z37,z2,z3,z4,z5,z6]),(0,[z7,z38,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z39,z4,z5,z6])],[(0,[z40,z7,z2,z13,z4,z5,z6]),(0,[z0,z7,z41,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z42,z6]),(0,[z7,z2,z3,z4,z43,z5,z6]),(0,[z7,z2,z44,z3,z45,z4,z5]),(0,[z7,z2,z46,z3,z4,z5,z6])],[(0,[z10,z7,z2,z4,z5,z47,z6]),(0,[z7,z2,z48,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z49,z6]),(0,[z7,z2,z3,z4,z5,z6,z50]),(0,[z51,z7,z2,z4,z5,z47,z6]),(0,[z7,z2,z4,z5,z52,z47,z6]),(0,[z53,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z4,z5,z20,z6])]],
   [[(0,[z7,z2,z54,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z55,z32]),(0,[z7,z14,z2,z4,z5,z47,z6]),(1,[z7,z2,z56,z4,z5,z6]),(0,[z7,z41,z2,z4,z11,z5,z6])],[(0,[z7,z41,z2,z54,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z57,z6]),(0,[z7,z2,z3,z4,z58,z5,z6]),(0,[z7,z2,z13,z4,z5,z6,z59]),(0,[z7,z41,z2,z4,z5,z6,z60])],[(0,[z7,z2,z3,z61,z4,z5,z6]),(0,[z62,z7,z63,z3,z4,z5,z6]),(0,[z7,z2,z3,z64,z4,z5,z6]),(0,[z7,z2,z13,z65,z4,z5,z6]),(0,[z7,z12,z2,z13,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z66,z6]),(0,[z7,z2,z3,z4,z5,z6,z67]),(0,[z7,z18,z2,z3,z4,z6,z60])],[(0,[z7,z2,z3,z4,z5,z68,z6]),(1,[z7,z2,z4,z5,z69,z6]),(0,[z7,z63,z2,z3,z70,z5,z6]),(0,[z7,z18,z2,z3,z4,z71,z6]),(0,[z7,z72,z2,z3,z4,z5,z6]),(0,[z7,z2,z13,z73,z4,z5,z6])],[(1,[z7,z2,z3,z4,z5,z74]),(1,[z75,z7,z2,z13,z4,z6]),(0,[z7,z2,z3,z4,z5,z6,z76]),(0,[z7,z2,z3,z4,z5,z77,z6])],[(0,[z78,z7,z2,z3,z4,z5,z6]),(0,[z7,z14,z79,z3,z4,z5,z6]),(0,[z7,z2,z80,z3,z4,z5,z6])],[(1,[z7,z2,z81,z4,z5,z6]),(0,[z7,z2,z82,z3,z4,z5,z6]),(0,[z83,z7,z2,z3,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z47,z6]),(0,[z7,z2,z3,z4,z5,z6,z84])],[(0,[z85,z7,z2,z3,z4,z5,z6]),(0,[z86,z87,z2,z3,z4,z5,z6]),(0,[z7,z18,z2,z3,z31,z4,z6])]],
   [[(0,[z7,z2,z3,z4,z88,z5,z6]),(0,[z7,z89,z2,z3,z4,z5,z6]),(0,[z90,z7,z2,z3,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z91,z6]),(0,[z7,z2,z3,z4,z5,z6,z92]),(0,[z7,z2,z3,z93,z4,z5,z6]),(0,[z7,z2,z94,z3,z4,z5,z6])],[(0,[z40,z78,z2,z3,z4,z5,z6]),(0,[z0,z7,z2,z4,z11,z5,z6]),(0,[z95,z96,z2,z3,z4,z5,z6]),(0,[z7,z18,z2,z3,z4,z91,z6]),(0,[z7,z2,z3,z97,z4,z5,z6]),(0,[z7,z98,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z99,z6]),(1,[z7,z2,z100,z4,z5,z6])],[(0,[z78,z7,z41,z2,z4,z5,z6]),(0,[z7,z41,z2,z101,z4,z5,z6])],[(0,[z7,z2,z102,z3,z4,z5,z6]),(1,[z7,z41,z2,z4,z5,z55]),(0,[z7,z2,z103,z3,z4,z5,z6]),(1,[z7,z41,z2,z4,z5,z47]),(0,[z7,z2,z3,z4,z5,z6,z104])],[(0,[z7,z2,z105,z3,z4,z5,z6]),(0,[z7,z2,z3,z106,z4,z5,z6]),(0,[z7,z2,z4,z107,z11,z5,z6]),(0,[z7,z2,z3,z4,z5,z108,z6]),(0,[z7,z2,z109,z3,z4,z5,z6]),(0,[z7,z110,z2,z3,z4,z5,z6])],[(0,[z7,z111,z2,z3,z4,z5,z6]),(0,[z112,z7,z18,z2,z3,z4,z5]),(1,[z7,z2,z113,z4,z5,z6]),(0,[z7,z2,z114,z73,z4,z5,z6]),(1,[z7,z17,z41,z2,z4,z5])],[(0,[z7,z2,z115,z3,z116,z4,z6]),(1,[z2,z3,z4,z5,z117,z6]),(0,[z118,z7,z2,z3,z4,z5,z6])],[(0,[z119,z7,z2,z3,z4,z5,z6])]],
   [[(0,[z7,z2,z54,z4,z11,z5,z6]),(0,[z7,z2,z3,z4,z5,z120,z6]),(0,[z7,z41,z121,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z122,z6]),(0,[z7,z2,z123,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z124,z5,z6])],[(0,[z7,z2,z125,z3,z4,z5,z6]),(0,[z7,z41,z2,z126,z4,z5,z6]),(0,[z75,z7,z2,z13,z3,z4,z6]),(1,[z7,z2,z3,z4,z5,z127]),(0,[z7,z2,z3,z4,z128,z5,z6]),(0,[z7,z2,z3,z4,z5,z129,z6]),(0,[z130,z7,z2,z3,z4,z5,z6])],[(0,[z7,z131,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z107,z5,z47,z6]),(0,[z132,z7,z2,z13,z4,z5,z6]),(0,[z7,z18,z2,z3,z45,z4,z5])],[(0,[z7,z2,z3,z133,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z134,z55]),(0,[z7,z2,z13,z4,z5,z6,z24]),(0,[z7,z2,z4,z11,z5,z6,z59])],[(0,[z135,z7,z2,z3,z4,z5,z6]),(0,[z7,z136,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z137,z4,z5,z6]),(0,[z7,z138,z2,z3,z4,z5,z6])],[(0,[z78,z7,z2,z4,z11,z5,z6]),(0,[z0,z7,z2,z3,z4,z5,z139]),(0,[z7,z2,z3,z4,z5,z140,z6]),(0,[z7,z41,z2,z125,z4,z5,z6]),(1,[z7,z2,z3,z4,z141,z5]),(0,[z7,z2,z13,z142,z4,z5,z6])],[(0,[z96,z7,z2,z3,z143,z5,z6]),(0,[z7,z144,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z145,z6]),(0,[z7,z2,z146,z3,z4,z5,z6]),(1,[z7,z2,z4,z5,z147,z6])],[(0,[z0,z7,z2,z116,z4,z5,z6]),(0,[z7,z2,z3,z4,z148,z5,z6]),(1,[z7,z2,z149,z4,z5,z6]),(0,[z112,z7,z2,z13,z4,z5,z6]),(0,[z7,z2,z150,z3,z4,z5,z6]),(0,[z7,z151,z2,z3,z152,z5,z6])]],
   [[(0,[z7,z153,z2,z3,z4,z5,z6]),(0,[z154,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z13,z4,z5,z155,z6])],[(0,[z7,z156,z14,z3,z4,z5,z6])],[(0,[z40,z7,z41,z2,z4,z5,z6]),(0,[z157,z7,z2,z3,z4,z5,z6]),(0,[z75,z7,z2,z13,z4,z5,z6]),(0,[z7,z2,z3,z4,z158,z91,z6]),(0,[z159,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z160,z5,z134,z6]),(0,[z7,z2,z13,z4,z107,z5,z6]),(0,[z7,z2,z4,z30,z5,z47,z6])],[(0,[z7,z2,z161,z3,z4,z5,z6]),(0,[z78,z7,z2,z4,z5,z47,z6]),(0,[z7,z162,z2,z3,z4,z5,z6]),(0,[z163,z7,z2,z3,z4,z5,z6]),(0,[z164,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z165,z3,z4,z5,z6]),(0,[z166,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z167,z6]),(0,[z7,z79,z3,z168,z4,z5,z6]),(0,[z7,z41,z14,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z169,z5,z6]),(0,[z7,z170,z2,z3,z4,z5,z91]),(0,[z7,z171,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z172,z6]),(0,[z7,z2,z3,z4,z19,z5,z173])],[(0,[z7,z2,z174,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z23,z32]),(1,[z7,z63,z3,z175,z5,z6]),(0,[z7,z176,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z177,z4,z5,z6]),(0,[z7,z2,z3,z178,z4,z5,z6])],[(0,[z95,z7,z2,z4,z11,z5,z6]),(1,[z7,z2,z179,z4,z5,z6]),(0,[z7,z2,z3,z4,z180,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z181]),(0,[z7,z12,z41,z2,z4,z5,z6]),(1,[z7,z12,z2,z3,z66,z6]),(0,[z7,z2,z3,z4,z5,z182,z6]),(0,[z7,z2,z3,z183,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z184]),(0,[z7,z2,z185,z3,z4,z5,z6]),(0,[z7,z2,z186,z3,z4,z5,z6]),(0,[z7,z187,z121,z3,z4,z5,z6]),(0,[z7,z151,z2,z3,z4,z5,z188]),(0,[z7,z17,z2,z3,z70,z5,z6])]],
   [[(0,[z7,z2,z3,z4,z189,z5,z6]),(0,[z7,z2,z3,z4,z5,z190,z6]),(0,[z7,z2,z3,z4,z5,z191,z6])],[(0,[z78,z7,z54,z3,z4,z5,z6]),(0,[z7,z2,z125,z4,z11,z5,z6]),(0,[z7,z2,z3,z4,z5,z55,z24]),(0,[z7,z2,z3,z4,z19,z5,z23]),(0,[z7,z2,z13,z192,z4,z5,z6]),(0,[z7,z2,z193,z13,z4,z5,z6]),(0,[z7,z194,z2,z3,z4,z5,z6]),(0,[z7,z195,z2,z3,z4,z5,z66])],[(0,[z7,z2,z3,z4,z5,z196,z6]),(0,[z7,z2,z3,z4,z5,z155,z6])],[(0,[z7,z2,z197,z3,z4,z5,z6]),(0,[z7,z2,z13,z44,z4,z5,z6])],[(0,[z198,z2,z54,z3,z4,z5,z6]),(0,[z7,z2,z199,z3,z4,z5,z6]),(0,[z95,z7,z2,z4,z5,z47,z6]),(0,[z86,z7,z2,z179,z4,z5,z6]),(0,[z7,z156,z2,z79,z4,z5,z6]),(0,[z7,z121,z2,z149,z4,z5,z6]),(0,[z7,z2,z114,z4,z107,z5,z6])],[(0,[z7,z156,z2,z3,z4,z5,z6]),(0,[z7,z200,z2,z13,z4,z5,z6]),(0,[z7,z2,z201,z3,z4,z5,z6]),(0,[z7,z2,z3,z5,z6,z202,z60])],[(0,[z1,z7,z41,z2,z4,z5,z6]),(0,[z7,z203,z2,z3,z4,z5,z6]),(0,[z75,z2,z3,z4,z5,z158,z6]),(0,[z7,z2,z4,z5,z47,z6,z55]),(0,[z204,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z11,z71,z5,z6]),(0,[z112,z7,z41,z2,z3,z4,z5]),(0,[z7,z2,z3,z205,z4,z5,z6])],[(0,[z7,z2,z2,z3,z4,z5,z6]),(0,[z7,z2,z206,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z207,z5,z6]),(0,[z7,z2,z125,z4,z5,z47,z6]),(0,[z7,z2,z3,z4,z5,z208,z6]),(0,[z7,z2,z3,z4,z209,z5,z6]),(0,[z7,z2,z3,z210,z4,z5,z6])]],
   [[(0,[z7,z2,z3,z211,z4,z5,z6]),(0,[z7,z156,z2,z168,z4,z5,z6]),(0,[z212,z7,z2,z3,z4,z5,z6]),(1,[z26,z2,z3,z4,z5,z6]),(0,[z7,z2,z73,z192,z4,z5,z6]),(0,[z7,z2,z13,z4,z19,z5,z6]),(0,[z7,z41,z2,z4,z213,z5,z6]),(0,[z7,z2,z214,z4,z5,z6,z60])],[(0,[z7,z2,z3,z4,z4,z5,z6]),(0,[z7,z215,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z216,z4,z5,z6]),(1,[z7,z2,z13,z4,z71,z6]),(0,[z7,z2,z3,z4,z5,z217,z6])],[(0,[z7,z218,z2,z3,z168,z4,z5])],[(1,[z7,z2,z219,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z220,z6]),(0,[z7,z2,z3,z4,z5,z6,z221]),(0,[z7,z2,z168,z4,z107,z5,z6]),(0,[z7,z63,z2,z13,z4,z5,z6]),(0,[z7,z222,z2,z3,z4,z6,z32])],[(0,[z78,z7,z3,z4,z5,z188,z6]),(1,[z7,z3,z4,z5,z6,z223]),(0,[z7,z2,z65,z3,z4,z5,z6]),(1,[z7,z2,z142,z4,z11,z6])],[(0,[z10,z2,z3,z4,z224,z5,z6]),(0,[z225,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z13,z4,z5,z6,z226]),(1,[z7,z2,z13,z31,z4,z6]),(0,[z7,z227,z2,z3,z4,z5,z6])],[(0,[z7,z228,z2,z4,z5,z6,z55]),(0,[z7,z2,z81,z3,z4,z5,z6]),(0,[z112,z7,z151,z3,z4,z5,z6]),(1,[z7,z2,z13,z4,z5,z6]),(1,[z7,z2,z4,z5,z229,z6])],[(0,[z7,z2,z230,z3,z4,z5,z6]),(0,[z7,z2,z44,z3,z4,z5,z55]),(0,[z7,z2,z3,z4,z5,z231,z6]),(0,[z7,z232,z2,z3,z4,z5,z6]),(0,[z7,z2,z44,z3,z4,z5,z47]),(0,[z7,z2,z3,z4,z5,z6,z233]),(1,[z7,z2,z3,z45,z5,z134])]],
   [[(0,[z7,z2,z3,z234,z4,z5,z6]),(0,[z7,z2,z3,z235,z4,z5,z6]),(0,[z7,z17,z2,z44,z3,z4,z5])],[(0,[z40,z7,z54,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z69,z6,z55]),(0,[z7,z2,z236,z3,z4,z5,z6]),(1,[z7,z2,z237,z3,z4,z6]),(0,[z7,z194,z2,z4,z11,z5,z6]),(0,[z7,z2,z3,z4,z238,z5,z6]),(1,[z7,z2,z4,z239,z5,z6]),(1,[z7,z2,z3,z5,z6,z202])],[(0,[z7,z2,z3,z160,z143,z5,z6]),(0,[z7,z240,z2,z3,z4,z5,z6]),(0,[z87,z7,z2,z13,z4,z5,z6]),(0,[z241,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z13,z4,z5,z173,z6]),(0,[z7,z2,z3,z4,z5,z6,z242])],[(0,[z7,z2,z243,z3,z4,z5,z6]),(0,[z7,z2,z244,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z245,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z246]),(0,[z7,z41,z38,z2,z4,z5,z6]),(0,[z7,z12,z2,z3,z4,z173,z6])],[(0,[z7,z2,z116,z4,z107,z5,z6]),(0,[z7,z2,z3,z4,z5,z247,z6]),(0,[z86,z7,z2,z13,z4,z5,z6]),(0,[z7,z2,z13,z4,z5,z23,z6]),(0,[z7,z248,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z249,z47,z6])],[(0,[z96,z7,z2,z219,z4,z5,z6]),(0,[z7,z2,z3,z4,z224,z5,z6]),(1,[z10,z2,z3,z4,z224,z6]),(0,[z7,z156,z2,z4,z11,z5,z6]),(0,[z7,z250,z2,z3,z4,z5,z6]),(0,[z7,z2,z13,z31,z4,z5,z6]),(0,[z7,z2,z13,z4,z5,z6,z32]),(0,[z7,z2,z4,z251,z11,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z252]),(0,[z7,z2,z3,z253,z4,z5,z6]),(0,[z7,z41,z2,z45,z4,z5,z6]),(0,[z7,z2,z4,z5,z47,z6,z254])],[(0,[z255,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z256,z3,z4,z5,z6]),(0,[z95,z7,z2,z3,z5,z134,z6]),(1,[z10,z7,z2,z13,z4,z6]),(0,[z7,z187,z2,z3,z4,z5,z6]),(0,[z7,z151,z2,z257,z4,z5,z6]),(0,[z7,z2,z257,z3,z4,z5,z6]),(0,[z7,z2,z3,z152,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z226]),(0,[z7,z2,z258,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z259,z6]),(0,[z7,z194,z2,z4,z5,z47,z6]),(0,[z7,z260,z2,z3,z4,z5,z6])]],
   [[(0,[z7,z2,z261,z3,z4,z5,z6]),(0,[z7,z262,z2,z3,z4,z5,z6]),(1,[z7,z228,z2,z4,z5,z6]),(1,[z86,z2,z3,z4,z5,z23]),(0,[z7,z2,z3,z4,z263,z5,z6]),(0,[z7,z2,z264,z3,z4,z5,z6]),(1,[z7,z2,z3,z4,z265,z6]),(1,[z7,z14,z79,z4,z5,z6]),(0,[z7,z2,z3,z4,z266,z5,z6]),(1,[z7,z41,z2,z4,z5,z59])],[(0,[z2,z125,z3,z116,z4,z5,z6]),(0,[z7,z267,z2,z3,z4,z5,z6]),(0,[z7,z2,z268,z3,z4,z5,z6]),(0,[z7,z269,z2,z4,z5,z47,z6])],[(0,[z40,z7,z2,z234,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z270,z6]),(0,[z7,z41,z2,z4,z71,z5,z6]),(0,[z7,z2,z3,z4,z5,z271,z6]),(0,[z7,z272,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z31,z4,z66,z6])],[(0,[z7,z198,z2,z13,z4,z5,z6]),(0,[z7,z156,z2,z4,z5,z47,z6]),(0,[z7,z2,z3,z4,z175,z5,z6]),(0,[z7,z273,z2,z3,z4,z5,z6]),(0,[z7,z121,z2,z13,z4,z5,z6]),(0,[z7,z151,z2,z113,z4,z5,z6]),(0,[z7,z2,z3,z4,z274,z5,z6]),(0,[z7,z2,z275,z31,z4,z5,z6])],[(0,[z276,z7,z2,z3,z4,z5,z6]),(0,[z75,z7,z2,z142,z3,z4,z6]),(0,[z7,z2,z3,z4,z5,z277,z6]),(0,[z7,z2,z3,z4,z5,z278,z6]),(0,[z7,z187,z41,z2,z4,z5,z6]),(0,[z7,z2,z4,z279,z11,z5,z6]),(0,[z7,z17,z12,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z173,z6]),(0,[z7,z2,z3,z4,z280,z5,z6])],[(1,[z7,z2,z3,z4,z5,z281]),(0,[z7,z41,z2,z4,z5,z6,z55]),(0,[z7,z2,z3,z4,z282,z5,z6]),(0,[z283,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z56,z4,z5,z91,z6]),(0,[z7,z41,z2,z3,z45,z4,z5])],[(0,[z7,z2,z284,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z285,z6]),(1,[z7,z2,z3,z4,z286,z6])],[(0,[z7,z12,z2,z3,z126,z5,z6])]],
   [[(0,[z62,z7,z2,z3,z70,z5,z6]),(1,[z7,z2,z4,z5,z6,z84])],[(1,[z7,z162,z2,z3,z4,z6]),(1,[z7,z156,z168,z4,z5,z6]),(0,[z7,z2,z3,z287,z4,z5,z6]),(0,[z7,z2,z13,z93,z4,z5,z6]),(0,[z288,z7,z2,z3,z4,z5,z6])],[(0,[z289,z7,z2,z3,z4,z5,z6]),(0,[z290,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z79,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z291,z5,z6])],[(0,[z292,z7,z2,z3,z4,z5,z6]),(0,[z10,z7,z2,z13,z3,z4,z6]),(0,[z7,z293,z2,z3,z4,z5,z6]),(0,[z7,z2,z13,z79,z4,z5,z6]),(0,[z112,z7,z2,z44,z3,z4,z5]),(0,[z294,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z45,z4,z295,z5,z6]),(0,[z7,z2,z3,z4,z296,z5,z6])],[(0,[z7,z2,z3,z4,z5,z297,z6]),(0,[z7,z2,z298,z3,z4,z5,z6]),(0,[z7,z2,z192,z4,z107,z5,z6]),(1,[z7,z2,z13,z4,z11,z6])],[(0,[z7,z151,z2,z44,z3,z4,z5]),(0,[z7,z2,z299,z3,z4,z5,z6]),(0,[z7,z2,z31,z4,z11,z5,z6])],[(0,[z10,z7,z18,z2,z3,z4,z6]),(0,[z7,z63,z2,z81,z4,z5,z6]),(0,[z7,z2,z73,z3,z107,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z300])],[(0,[z96,z7,z2,z3,z4,z5,z297]),(0,[z7,z2,z3,z301,z4,z5,z6]),(0,[z7,z187,z2,z4,z11,z5,z6]),(0,[z7,z2,z36,z3,z5,z91,z6]),(1,[z7,z170,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z6,z302]),(0,[z7,z41,z2,z192,z4,z5,z6]),(0,[z7,z17,z2,z13,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z6,z32])]],
   [[(0,[z7,z303,z2,z3,z4,z5,z6]),(0,[z7,z2,z304,z3,z4,z5,z6]),(0,[z7,z2,z100,z3,z4,z5,z6])],[(0,[z305,z7,z2,z3,z4,z5,z6]),(0,[z7,z121,z3,z4,z71,z5,z6]),(0,[z7,z2,z114,z3,z107,z5,z6]),(0,[z7,z41,z2,z4,z70,z5,z6]),(0,[z7,z2,z4,z5,z47,z306,z6])],[(0,[z307,z7,z2,z3,z4,z5,z6]),(1,[z96,z2,z3,z143,z5,z6]),(0,[z7,z2,z308,z3,z4,z5,z6]),(0,[z7,z2,z126,z4,z11,z5,z6]),(0,[z7,z2,z309,z3,z4,z5,z6]),(0,[z7,z2,z73,z79,z4,z5,z6]),(1,[z7,z41,z2,z4,z5,z6]),(0,[z7,z310,z2,z3,z4,z5,z6]),(0,[z7,z311,z2,z3,z4,z5,z6]),(0,[z7,z18,z2,z3,z4,z5,z60]),(1,[z7,z227,z2,z3,z5,z6])],[(0,[z96,z7,z17,z2,z3,z5,z6]),(0,[z75,z7,z2,z3,z4,z173,z6]),(1,[z7,z2,z3,z211,z5,z6]),(0,[z7,z2,z31,z4,z5,z47,z6]),(1,[z7,z195,z2,z3,z4,z5])],[(0,[z312,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z313,z6]),(0,[z75,z10,z2,z3,z4,z5,z6]),(0,[z10,z7,z2,z13,z4,z5,z6]),(0,[z7,z2,z3,z4,z314,z5,z6]),(0,[z7,z2,z3,z4,z5,z315,z6])],[(0,[z87,z7,z2,z3,z4,z5,z55]),(0,[z7,z14,z2,z13,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z316,z6])],[(0,[z7,z2,z3,z3,z4,z5,z6]),(0,[z96,z7,z2,z3,z4,z5,z317]),(0,[z96,z2,z3,z4,z143,z5,z6]),(0,[z7,z2,z3,z318,z4,z5,z6]),(0,[z7,z2,z3,z319,z4,z5,z6]),(0,[z320,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z188,z6]),(1,[z7,z2,z80,z4,z5,z6])],[(0,[z321,z7,z2,z3,z4,z5,z6]),(0,[z95,z7,z2,z3,z143,z5,z6]),(0,[z7,z41,z2,z4,z143,z5,z6]),(0,[z86,z7,z2,z3,z4,z5,z55]),(0,[z7,z2,z3,z4,z5,z6,z322]),(0,[z7,z2,z323,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z324,z6]),(0,[z7,z2,z3,z4,z5,z325,z6]),(0,[z7,z12,z2,z3,z4,z70,z6]),(0,[z7,z2,z3,z4,z5,z6,z326])]],
   [[(0,[z7,z2,z126,z4,z5,z47,z6]),(0,[z7,z41,z2,z160,z4,z5,z6]),(0,[z7,z2,z327,z3,z4,z5,z6]),(0,[z7,z328,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z329])],[(0,[z7,z2,z115,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z139,z6]),(0,[z7,z2,z3,z4,z330,z5,z6]),(0,[z7,z162,z2,z3,z4,z6,z55]),(0,[z7,z2,z3,z168,z4,z5,z6]),(0,[z7,z12,z63,z2,z3,z5,z6]),(0,[z7,z222,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z84,z60])],[(0,[z7,z2,z3,z331,z4,z5,z6]),(0,[z0,z7,z2,z4,z5,z47,z6]),(0,[z7,z2,z3,z4,z5,z332,z6]),(0,[z7,z2,z79,z4,z11,z5,z6]),(0,[z7,z333,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z334])],[(0,[z7,z2,z3,z4,z251,z5,z6]),(0,[z7,z41,z2,z13,z4,z5,z6]),(0,[z7,z2,z4,z5,z47,z6,z59])],[(0,[z96,z7,z41,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z335]),(0,[z7,z2,z336,z3,z4,z5,z6])],[(0,[z7,z14,z2,z3,z4,z337,z6]),(0,[z7,z2,z3,z338,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z74]),(1,[z7,z2,z3,z4,z339,z6]),(0,[z2,z3,z4,z5,z117,z91,z6]),(1,[z7,z2,z4,z169,z5,z6]),(0,[z7,z2,z237,z3,z4,z107,z6]),(0,[z7,z17,z41,z2,z3,z4,z5]),(0,[z340,z7,z2,z3,z4,z5,z6])],[(0,[z341,z7,z2,z3,z4,z5,z6]),(0,[z7,z342,z2,z3,z4,z5,z6]),(0,[z7,z2,z125,z168,z4,z5,z6]),(0,[z7,z2,z3,z4,z343,z5,z6]),(0,[z75,z7,z18,z2,z3,z4,z6]),(0,[z10,z7,z2,z344,z4,z5,z6]),(0,[z7,z14,z2,z3,z4,z265,z6]),(0,[z7,z2,z4,z5,z173,z6,z345])]],
   [[(0,[z40,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z346,z6]),(0,[z7,z2,z347,z3,z4,z5,z6]),(0,[z7,z2,z79,z4,z5,z47,z6]),(0,[z7,z2,z3,z348,z4,z5,z6])],[(0,[z7,z2,z54,z4,z5,z47,z6]),(0,[z7,z2,z3,z4,z5,z349,z6]),(0,[z198,z2,z3,z4,z224,z5,z6]),(0,[z350,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z351,z5,z6]),(0,[z7,z2,z3,z4,z265,z5,z6]),(0,[z7,z2,z3,z352,z5,z91,z6]),(0,[z7,z2,z3,z353,z4,z5,z6]),(0,[z7,z2,z3,z354,z4,z5,z6]),(0,[z7,z2,z80,z4,z5,z66,z6]),(0,[z7,z2,z3,z5,z134,z6,z32])],[(0,[z75,z198,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z355,z6]),(0,[z7,z2,z3,z4,z356,z5,z6]),(0,[z7,z2,z3,z4,z5,z357,z6]),(0,[z7,z2,z3,z4,z141,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z358]),(0,[z7,z2,z13,z4,z5,z5,z6])],[(0,[z7,z2,z3,z4,z359,z5,z6]),(0,[z360,z7,z2,z3,z4,z5,z6]),(0,[z112,z78,z7,z3,z4,z5,z6]),(0,[z0,z2,z125,z3,z4,z5,z6]),(0,[z7,z2,z4,z361,z5,z158,z6]),(0,[z7,z151,z2,z13,z4,z5,z6]),(1,[z7,z2,z4,z5,z155,z6]),(0,[z7,z2,z44,z3,z4,z5,z59]),(0,[z7,z12,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z362]),(1,[z7,z2,z363,z4,z5,z6]),(0,[z7,z2,z3,z4,z173,z6,z60])],[(0,[z40,z7,z2,z261,z4,z5,z6]),(0,[z7,z2,z3,z4,z364,z5,z6]),(0,[z62,z7,z12,z2,z3,z5,z6]),(0,[z7,z365,z2,z3,z4,z5,z6])],[(0,[z366,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z42,z6,z55]),(0,[z7,z2,z3,z4,z11,z5,z6])],[(0,[z40,z7,z2,z3,z4,z367,z6]),(0,[z7,z2,z3,z4,z5,z368,z6]),(0,[z7,z2,z3,z4,z369,z5,z6]),(0,[z7,z2,z370,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z371,z6]),(0,[z7,z372,z2,z3,z4,z5,z6])]],
   [[(0,[z40,z7,z2,z3,z4,z5,z346]),(0,[z7,z2,z79,z116,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z158,z6]),(0,[z7,z2,z179,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z66,z6])],[(1,[z7,z2,z3,z4,z5,z139]),(0,[z0,z7,z2,z125,z4,z5,z6]),(0,[z7,z2,z373,z3,z4,z5,z6]),(0,[z7,z2,z3,z175,z5,z134,z6]),(1,[z7,z72,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z374,z6])],[(0,[z375,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z376]),(0,[z7,z2,z13,z116,z4,z5,z6]),(0,[z7,z377,z2,z3,z4,z5,z6])],[(0,[z7,z2,z378,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z379,z5,z6]),(0,[z7,z17,z41,z2,z4,z5,z6]),(1,[z7,z17,z2,z3,z5,z32]),(0,[z7,z2,z3,z4,z5,z380,z6])],[(0,[z1,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z4,z42,z6]),(0,[z7,z2,z3,z4,z5,z23,z188]),(0,[z7,z2,z3,z4,z5,z47,z6])],[(0,[z40,z7,z2,z3,z381,z5,z6]),(0,[z7,z2,z3,z4,z5,z5,z6]),(0,[z382,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z47,z6,z24]),(0,[z7,z41,z2,z114,z4,z5,z6]),(0,[z7,z383,z41,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z47,z6,z6])],[(0,[z7,z2,z3,z384,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z182,z66]),(0,[z385,z7,z2,z3,z4,z5,z6])],[(0,[z40,z2,z54,z3,z4,z5,z6]),(1,[z95,z2,z3,z126,z5,z6]),(0,[z112,z7,z3,z4,z5,z6,z24])]],
   [[(0,[z40,z7,z2,z4,z11,z5,z6]),(0,[z7,z2,z3,z386,z4,z5,z6]),(0,[z62,z7,z2,z13,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z6,z24]),(0,[z7,z2,z387,z3,z4,z5,z6]),(0,[z7,z2,z3,z388,z4,z5,z6]),(0,[z7,z2,z3,z4,z389,z5,z6]),(1,[z7,z2,z275,z4,z5,z6])],[(0,[z7,z390,z2,z3,z4,z5,z6]),(0,[z7,z2,z73,z116,z4,z5,z6]),(0,[z10,z7,z2,z3,z211,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z391]),(1,[z7,z2,z3,z4,z6,z300])],[(1,[z7,z2,z234,z4,z5,z6]),(0,[z7,z2,z392,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z393,z6]),(0,[z394,z7,z2,z3,z4,z5,z6]),(0,[z7,z18,z151,z2,z3,z4,z5]),(0,[z7,z41,z2,z4,z5,z6,z59])],[(0,[z7,z2,z3,z4,z5,z6,z395]),(0,[z7,z2,z396,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z397,z6]),(1,[z7,z121,z3,z4,z71,z6]),(0,[z7,z18,z2,z13,z4,z5,z6])],[(0,[z132,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z367,z6]),(0,[z7,z2,z3,z116,z4,z5,z6]),(0,[z7,z151,z2,z3,z4,z286,z6]),(0,[z7,z41,z2,z73,z4,z5,z6]),(0,[z398,z7,z2,z13,z4,z5,z6]),(0,[z7,z12,z2,z4,z11,z5,z6]),(0,[z399,z7,z2,z3,z4,z5,z6]),(0,[z7,z400,z2,z3,z4,z5,z6]),(0,[z401,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z45,z4,z19,z5])],[],[(0,[z40,z7,z2,z4,z5,z47,z6]),(0,[z10,z7,z2,z142,z3,z4,z6]),(0,[z7,z2,z13,z4,z224,z5,z6]),(0,[z7,z41,z2,z3,z4,z5,z55]),(0,[z7,z2,z3,z4,z5,z402,z6]),(0,[z7,z170,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z391,z24]),(0,[z7,z2,z44,z3,z4,z5,z6]),(0,[z7,z41,z2,z3,z4,z5,z47]),(0,[z7,z2,z3,z4,z5,z6,z403])],[(0,[z7,z2,z3,z404,z4,z5,z6]),(0,[z7,z2,z3,z126,z4,z5,z6]),(0,[z7,z2,z3,z4,z405,z5,z6]),(1,[z7,z2,z3,z4,z5,z270]),(0,[z7,z2,z3,z4,z71,z173,z6])]],
   [[(0,[z7,z2,z3,z406,z4,z5,z6]),(0,[z7,z2,z4,z5,z316,z47,z6])],[(0,[z7,z2,z3,z407,z4,z5,z6]),(0,[z95,z7,z2,z13,z4,z5,z6]),(0,[z7,z2,z408,z3,z4,z5,z6]),(0,[z112,z7,z2,z3,z4,z5,z6]),(0,[z112,z7,z2,z3,z4,z5,z24]),(0,[z409,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z410,z3,z4,z5,z6]),(0,[z132,z7,z41,z2,z4,z5,z6]),(0,[z154,z7,z2,z4,z5,z47,z6])],[(0,[z10,z7,z2,z3,z4,z5,z127]),(1,[z7,z2,z13,z4,z91,z6]),(0,[z411,z7,z2,z3,z4,z5,z6]),(0,[z7,z12,z2,z4,z5,z47,z6]),(0,[z7,z2,z3,z4,z5,z412,z6])],[(0,[z7,z2,z3,z4,z413,z5,z6]),(0,[z7,z2,z3,z414,z4,z5,z6]),(0,[z415,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z416,z4,z5,z6]),(0,[z7,z41,z2,z137,z4,z5,z6])],[(0,[z1,z7,z2,z4,z11,z5,z6]),(0,[z417,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z13,z4,z175,z5,z6]),(0,[z7,z2,z3,z4,z418,z5,z6]),(1,[z7,z2,z13,z4,z316,z6]),(0,[z7,z419,z2,z3,z4,z5,z6]),(0,[z7,z17,z2,z3,z5,z6,z32]),(0,[z7,z2,z363,z3,z4,z5,z6])],[(0,[z96,z7,z2,z3,z126,z5,z6]),(0,[z7,z420,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z421,z5,z6]),(0,[z7,z187,z2,z3,z4,z71,z6])],[(1,[z7,z420,z2,z3,z5,z6]),(0,[z112,z7,z41,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z422,z5,z6])],[(0,[z7,z2,z3,z4,z423,z5,z6]),(0,[z7,z2,z3,z4,z5,z117,z6])]],
   [[(0,[z7,z17,z2,z3,z45,z5,z6])],[(0,[z7,z2,z3,z175,z143,z5,z6]),(0,[z7,z2,z3,z4,z424,z5,z6]),(0,[z75,z7,z41,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z224,z91,z6]),(0,[z87,z2,z3,z4,z5,z6,z55]),(0,[z7,z425,z2,z3,z4,z5,z6]),(0,[z426,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z427,z6]),(0,[z7,z17,z2,z3,z4,z19,z5])],[(0,[z7,z2,z3,z4,z428,z5,z6]),(0,[z1,z7,z2,z4,z5,z47,z6]),(0,[z429,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z430,z6]),(0,[z7,z2,z3,z31,z70,z5,z6])],[(0,[z7,z187,z2,z3,z4,z91,z6])],[(0,[z431,z7,z2,z3,z4,z5,z6]),(1,[z7,z41,z2,z4,z5,z23]),(0,[z7,z41,z2,z4,z5,z6,z24]),(0,[z7,z432,z2,z3,z4,z107,z5]),(0,[z7,z2,z433,z13,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z6,z6])],[(0,[z434,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z435]),(0,[z10,z7,z2,z3,z4,z173,z6]),(0,[z7,z2,z436,z3,z4,z5,z6]),(0,[z437,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z438]),(0,[z7,z2,z4,z11,z19,z5,z6])],[(0,[z439,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z71,z5,z47,z6]),(0,[z7,z440,z2,z3,z4,z5,z6]),(0,[z7,z441,z2,z13,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z442,z6]),(0,[z7,z41,z2,z142,z4,z5,z6]),(0,[z7,z2,z44,z4,z11,z5,z6]),(0,[z7,z443,z2,z3,z4,z5,z6])],[(0,[z40,z7,z3,z4,z5,z188,z6]),(0,[z444,z7,z2,z3,z4,z5,z6]),(1,[z87,z2,z3,z4,z5,z55]),(0,[z7,z200,z2,z3,z4,z5,z6])]],
   [[(0,[z7,z2,z445,z3,z4,z5,z6]),(1,[z7,z2,z3,z4,z5,z297]),(0,[z7,z2,z4,z11,z224,z5,z6]),(0,[z7,z2,z3,z4,z5,z446,z6])],[(0,[z447,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z301,z4,z5,z6])],[(0,[z1,z7,z2,z116,z4,z5,z6]),(0,[z7,z2,z13,z3,z4,z71,z6]),(0,[z411,z7,z2,z4,z11,z5,z6]),(0,[z7,z2,z4,z11,z5,z259,z6]),(0,[z7,z2,z4,z11,z5,z229,z6]),(0,[z7,z41,z2,z4,z5,z448,z6])],[(0,[z7,z449,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z52,z6]),(0,[z7,z450,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z451,z4,z5,z6]),(0,[z7,z2,z4,z169,z5,z91,z6]),(0,[z7,z41,z2,z4,z107,z5,z6]),(0,[z452,z7,z2,z3,z4,z5,z6])],[(0,[z7,z453,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z134,z23]),(0,[z62,z7,z41,z2,z4,z5,z6]),(0,[z454,z7,z2,z3,z4,z5,z6]),(0,[z7,z455,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z456,z5,z6]),(0,[z7,z2,z44,z4,z5,z47,z6]),(0,[z7,z2,z4,z5,z47,z173,z6])],[(0,[z7,z2,z3,z381,z4,z5,z6]),(0,[z7,z2,z3,z4,z457,z5,z6]),(0,[z7,z2,z458,z3,z4,z5,z6]),(0,[z7,z63,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z459,z6]),(0,[z7,z12,z2,z3,z5,z134,z6])],[(0,[z7,z2,z3,z4,z5,z6,z460]),(0,[z7,z18,z2,z3,z4,z5,z55]),(0,[z7,z2,z4,z5,z47,z23,z6]),(0,[z7,z2,z461,z3,z4,z5,z6]),(0,[z7,z2,z13,z3,z31,z4,z6]),(0,[z7,z2,z3,z4,z213,z5,z6]),(0,[z7,z2,z3,z4,z462,z5,z6])],[(1,[z7,z2,z3,z4,z5,z317]),(0,[z7,z2,z3,z4,z463,z5,z6]),(0,[z7,z2,z3,z4,z352,z5,z6]),(0,[z7,z2,z13,z4,z5,z188,z6]),(0,[z7,z2,z13,z3,z4,z5,z6]),(0,[z7,z2,z178,z4,z11,z5,z6]),(0,[z7,z2,z4,z11,z5,z173,z6]),(0,[z7,z18,z41,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z47,z6,z32]),(0,[z7,z2,z464,z3,z4,z5,z6]),(0,[z465,z7,z2,z3,z4,z5,z6])]],
   [[(1,[z7,z2,z3,z4,z5,z6]),(0,[z7,z466,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z223]),(0,[z7,z2,z3,z4,z5,z6,z467]),(0,[z7,z450,z41,z2,z4,z5,z6])],[(0,[z7,z2,z3,z4,z468,z5,z6]),(0,[z7,z2,z4,z11,z5,z23,z6]),(0,[z7,z2,z3,z4,z5,z469,z6]),(0,[z470,z7,z2,z3,z4,z5,z6]),(0,[z471,z7,z41,z2,z4,z5,z6]),(0,[z7,z2,z472,z4,z19,z5,z6])],[(0,[z7,z2,z3,z473,z4,z5,z6]),(0,[z7,z2,z3,z4,z474,z5,z6]),(0,[z7,z2,z13,z168,z4,z5,z6]),(1,[z7,z2,z4,z5,z6,z329])],[(0,[z40,z7,z2,z3,z359,z5,z6]),(0,[z7,z2,z3,z475,z4,z5,z6]),(0,[z7,z2,z3,z4,z476,z5,z6]),(1,[z7,z218,z2,z3,z4,z5]),(0,[z7,z2,z13,z4,z5,z134,z6]),(0,[z7,z2,z3,z4,z5,z477,z6]),(0,[z7,z2,z478,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z479,z5,z6]),(0,[z480,z7,z2,z3,z4,z5,z6]),(0,[z481,z7,z2,z3,z4,z5,z6]),(0,[z95,z2,z3,z126,z4,z5,z6]),(0,[z75,z7,z2,z3,z4,z224,z6]),(0,[z482,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z483]),(0,[z62,z7,z3,z160,z4,z5,z6]),(0,[z112,z7,z2,z3,z4,z19,z5]),(0,[z7,z41,z2,z44,z4,z5,z6])],[(1,[z7,z2,z261,z4,z5,z6]),(0,[z7,z2,z3,z484,z4,z5,z6]),(0,[z7,z2,z3,z4,z361,z5,z6]),(0,[z7,z2,z3,z4,z5,z485,z6]),(0,[z7,z2,z3,z4,z5,z6,z486]),(0,[z7,z2,z3,z4,z5,z6,z487]),(0,[z7,z2,z275,z3,z4,z5,z6])],[(0,[z488,z7,z2,z3,z4,z5,z6]),(0,[z86,z7,z2,z3,z4,z5,z6]),(0,[z7,z63,z2,z3,z160,z5,z6]),(1,[z7,z187,z3,z4,z91,z6]),(0,[z7,z2,z73,z3,z4,z5,z6])],[(1,[z7,z2,z3,z4,z367,z6]),(0,[z7,z2,z3,z4,z5,z6,z281]),(0,[z7,z72,z2,z4,z5,z6,z24]),(0,[z7,z489,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z490]),(0,[z7,z2,z4,z5,z442,z47,z6])]],
   [[(1,[z7,z2,z3,z4,z5,z346]),(0,[z7,z2,z4,z175,z11,z5,z6]),(0,[z7,z187,z2,z4,z5,z47,z6]),(0,[z7,z2,z3,z4,z5,z6,z491])],[(0,[z7,z492,z2,z3,z4,z5,z6]),(0,[z78,z7,z198,z3,z4,z5,z6]),(0,[z7,z2,z3,z160,z126,z5,z6]),(0,[z87,z7,z41,z2,z4,z5,z6]),(0,[z7,z2,z73,z168,z4,z5,z6]),(0,[z7,z2,z114,z3,z4,z5,z6]),(1,[z7,z12,z2,z13,z4,z6]),(0,[z7,z41,z2,z4,z19,z5,z6]),(1,[z7,z2,z3,z4,z19,z173])],[(1,[z7,z2,z493,z3,z4,z6]),(0,[z96,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z158,z47,z6]),(0,[z7,z156,z3,z168,z4,z5,z6]),(0,[z7,z2,z3,z4,z494,z5,z6]),(0,[z7,z2,z3,z4,z495,z5,z6])],[(0,[z7,z2,z3,z4,z496,z5,z6]),(0,[z7,z2,z3,z4,z71,z158,z6]),(0,[z86,z7,z41,z2,z4,z5,z6]),(0,[z7,z12,z2,z3,z5,z66,z6])],[(0,[z7,z497,z2,z3,z4,z5,z6]),(0,[z7,z41,z2,z4,z224,z5,z6]),(0,[z7,z2,z498,z3,z4,z5,z6]),(0,[z7,z2,z3,z45,z4,z5,z6])],[(0,[z7,z198,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z381,z5,z6]),(0,[z7,z499,z2,z3,z4,z5,z6]),(1,[z500,z7,z3,z4,z5,z6]),(0,[z7,z121,z2,z3,z4,z5,z6]),(0,[z7,z41,z151,z2,z3,z4,z5]),(0,[z7,z2,z13,z4,z501,z5,z6]),(0,[z7,z2,z3,z4,z5,z134,z6]),(0,[z7,z2,z4,z5,z6,z329,z32])],[(0,[z7,z502,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z503]),(0,[z7,z2,z3,z4,z5,z6,z504]),(0,[z7,z63,z2,z3,z4,z339,z6]),(0,[z7,z2,z4,z175,z5,z47,z6]),(0,[z7,z2,z3,z4,z5,z6,z505]),(0,[z506,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z47,z6,z104]),(0,[z7,z195,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z507,z4,z5,z6])],[(0,[z7,z508,z2,z3,z4,z5,z6]),(0,[z16,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z13,z4,z11,z5,z6]),(0,[z7,z2,z142,z3,z31,z4,z6]),(0,[z7,z2,z509,z3,z4,z5,z6]),(1,[z7,z2,z472,z4,z5,z6])]],
   [[(0,[z7,z2,z3,z510,z4,z5,z6]),(0,[z511,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z71,z5,z6]),(1,[z7,z2,z4,z11,z5,z6]),(0,[z512,z7,z2,z13,z4,z5,z6]),(0,[z7,z2,z13,z4,z5,z6,z60]),(0,[z7,z2,z142,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z513]),(0,[z7,z2,z3,z4,z5,z514,z6])],[(0,[z7,z2,z13,z4,z5,z158,z6]),(0,[z7,z2,z4,z11,z5,z188,z6]),(0,[z7,z2,z13,z4,z5,z66,z6]),(0,[z7,z2,z4,z19,z5,z47,z6])],[(0,[z7,z515,z2,z3,z4,z5,z6]),(0,[z7,z2,z516,z3,z4,z5,z6]),(0,[z7,z517,z2,z3,z4,z5,z6]),(0,[z7,z518,z2,z13,z4,z5,z6]),(0,[z7,z2,z258,z13,z4,z5,z6]),(0,[z7,z12,z2,z3,z4,z66,z6])],[(0,[z7,z2,z3,z4,z5,z6,z55]),(0,[z506,z7,z41,z2,z4,z5,z6]),(0,[z7,z502,z41,z2,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z173,z6]),(0,[z7,z41,z2,z3,z4,z5,z59]),(0,[z7,z2,z31,z4,z239,z5,z6]),(0,[z512,z7,z18,z2,z4,z5,z6])],[(0,[z40,z2,z3,z4,z224,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z519]),(0,[z500,z7,z3,z4,z5,z6,z55])],[(0,[z7,z2,z3,z4,z5,z520,z6]),(1,[z7,z2,z3,z4,z5,z521]),(0,[z7,z41,z2,z4,z5,z23,z6]),(0,[z7,z522,z2,z3,z4,z5,z6]),(0,[z7,z2,z523,z3,z4,z5,z6]),(0,[z7,z2,z13,z3,z4,z11,z6]),(0,[z7,z2,z13,z4,z5,z47,z6]),(0,[z7,z2,z4,z418,z11,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z345])],[(0,[z7,z228,z2,z3,z4,z5,z6]),(0,[z7,z2,z73,z4,z11,z5,z6]),(1,[z7,z2,z4,z5,z47,z6]),(0,[z7,z41,z2,z31,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z6,z32]),(0,[z7,z12,z2,z3,z31,z5,z6])],[(0,[z0,z7,z2,z13,z4,z5,z6]),(0,[z7,z2,z13,z4,z5,z91,z6]),(0,[z7,z3,z4,z5,z188,z6,z24]),(0,[z7,z2,z3,z4,z501,z5,z6]),(0,[z7,z2,z3,z4,z524,z5,z6]),(0,[z7,z525,z2,z3,z4,z5,z6]),(0,[z470,z7,z2,z4,z5,z47,z6]),(0,[z526,z7,z2,z3,z4,z5,z6])]],
   [[(0,[z7,z2,z44,z3,z4,z5,z23]),(0,[z7,z2,z4,z5,z91,z47,z6]),(0,[z7,z527,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z528]),(0,[z7,z2,z114,z4,z11,z5,z6]),(0,[z529,z7,z2,z3,z4,z5,z6]),(0,[z7,z17,z2,z3,z4,z5,z6])],[(0,[z96,z7,z2,z4,z11,z5,z6]),(0,[z7,z2,z3,z530,z4,z5,z6]),(0,[z7,z41,z151,z2,z4,z5,z6]),(0,[z7,z2,z4,z43,z11,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z60])],[(0,[z7,z2,z3,z143,z70,z5,z6]),(0,[z7,z2,z3,z4,z531,z5,z6]),(0,[z7,z532,z2,z3,z4,z5,z6]),(1,[z7,z2,z4,z5,z6,z391]),(0,[z7,z383,z2,z3,z4,z5,z6])],[(0,[z7,z2,z116,z168,z4,z5,z6]),(0,[z7,z2,z125,z4,z107,z5,z6]),(0,[z7,z2,z73,z4,z5,z47,z6])],[(1,[z1,z2,z116,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z270,z91]),(1,[z7,z2,z533,z4,z5,z6])],[(0,[z7,z2,z54,z13,z4,z5,z6]),(0,[z10,z7,z2,z3,z4,z5,z6]),(0,[z7,z534,z2,z3,z4,z5,z6]),(0,[z7,z535,z2,z3,z4,z5,z6]),(1,[z7,z2,z216,z4,z5,z6]),(0,[z7,z14,z2,z79,z4,z5,z6]),(0,[z7,z2,z536,z3,z4,z5,z6]),(0,[z7,z227,z2,z3,z5,z6,z60])],[(0,[z7,z14,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z537,z4,z5,z6]),(0,[z7,z2,z114,z4,z5,z47,z6]),(0,[z7,z2,z3,z4,z70,z5,z6]),(0,[z7,z2,z3,z45,z4,z5,z134])]],
   [[(0,[z7,z538,z2,z3,z4,z5,z6]),(0,[z96,z7,z2,z4,z5,z47,z6]),(0,[z7,z2,z13,z126,z4,z5,z6]),(0,[z7,z2,z168,z4,z11,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z539]),(0,[z7,z2,z142,z4,z11,z5,z6])],[(0,[z7,z2,z219,z3,z4,z5,z6]),(0,[z7,z63,z2,z3,z4,z469,z6]),(0,[z7,z2,z3,z4,z5,z91,z6]),(1,[z7,z2,z73,z192,z5,z6]),(0,[z7,z2,z4,z11,z11,z5,z6]),(0,[z7,z2,z3,z540,z4,z5,z6])],[(0,[z7,z2,z79,z125,z4,z5,z6]),(0,[z7,z17,z2,z3,z160,z5,z6])],[(0,[z78,z7,z2,z13,z4,z5,z6]),(0,[z7,z2,z3,z541,z4,z5,z6]),(0,[z542,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z158,z6]),(0,[z10,z7,z41,z2,z4,z5,z6]),(0,[z7,z2,z543,z3,z4,z5,z6]),(0,[z7,z41,z63,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z316,z6]),(0,[z7,z2,z3,z4,z5,z6,z254])],[(0,[z7,z2,z13,z125,z4,z5,z6]),(0,[z7,z544,z2,z3,z4,z5,z6]),(0,[z86,z7,z2,z216,z4,z5,z6]),(0,[z7,z41,z2,z79,z4,z5,z6]),(1,[z7,z2,z3,z4,z469,z6]),(0,[z7,z2,z533,z4,z5,z173,z6])],[(0,[z7,z2,z3,z4,z143,z5,z6]),(0,[z7,z41,z2,z4,z5,z188,z6]),(0,[z7,z41,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z4,z5,z182]),(1,[z7,z18,z2,z3,z4,z60])],[(0,[z0,z7,z2,z3,z4,z5,z281]),(0,[z7,z2,z168,z4,z5,z47,z6]),(0,[z7,z2,z3,z160,z4,z5,z6]),(0,[z7,z2,z3,z4,z545,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z546]),(0,[z7,z2,z142,z3,z4,z11,z6]),(0,[z7,z2,z142,z4,z5,z47,z6]),(0,[z547,z7,z2,z3,z4,z5,z6])],[(0,[z548,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z549,z4,z5]),(0,[z7,z2,z4,z11,z5,z47,z6]),(0,[z7,z18,z2,z3,z4,z5,z173])]],
   [[(0,[z7,z550,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z71,z224,z6]),(0,[z7,z551,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z19,z5,z55]),(0,[z7,z552,z2,z3,z4,z5,z6]),(0,[z7,z2,z416,z3,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z5,z6]),(0,[z7,z41,z525,z2,z4,z5,z6])],[(0,[z7,z2,z116,z4,z11,z5,z6]),(0,[z2,z3,z126,z4,z143,z5,z6]),(0,[z7,z17,z2,z4,z11,z5,z6]),(0,[z7,z2,z3,z553,z4,z5,z6])],[(0,[z75,z7,z2,z3,z4,z158,z6]),(0,[z7,z2,z3,z549,z4,z5,z6]),(0,[z7,z554,z2,z3,z4,z5,z6]),(0,[z7,z41,z41,z2,z4,z5,z6]),(0,[z7,z2,z3,z555,z4,z5,z6]),(0,[z556,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z73,z125,z4,z5,z6]),(0,[z7,z17,z2,z3,z175,z5,z6]),(0,[z26,z2,z3,z4,z5,z91,z6]),(0,[z7,z2,z4,z11,z389,z5,z6])],[(0,[z7,z41,z198,z2,z4,z5,z6]),(0,[z7,z2,z3,z557,z4,z5,z6]),(0,[z2,z3,z4,z224,z5,z158,z6]),(0,[z558,z7,z2,z3,z4,z5,z6]),(0,[z512,z7,z41,z2,z4,z5,z6]),(0,[z7,z17,z2,z3,z4,z5,z134])],[(0,[z7,z2,z3,z4,z559,z5,z6]),(0,[z7,z2,z3,z560,z4,z5,z6]),(1,[z7,z2,z114,z107,z5,z6]),(0,[z7,z2,z561,z3,z4,z5,z6])],[(0,[z7,z2,z562,z3,z4,z5,z6]),(0,[z7,z151,z2,z3,z4,z5,z6]),(0,[z7,z151,z2,z3,z4,z5,z24]),(0,[z7,z2,z3,z45,z4,z5,z32])],[(0,[z40,z112,z7,z3,z4,z5,z6]),(0,[z7,z2,z116,z4,z5,z47,z6]),(0,[z75,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z563]),(0,[z7,z17,z2,z4,z5,z47,z6]),(0,[z7,z2,z3,z4,z19,z5,z60])]],
   [[(0,[z7,z564,z2,z3,z4,z5,z6]),(0,[z7,z2,z565,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z566,z5,z6])],[(0,[z7,z187,z3,z4,z5,z91,z6]),(0,[z7,z567,z2,z3,z4,z5,z6]),(0,[z7,z568,z2,z3,z4,z5,z6])],[(0,[z40,z7,z2,z3,z4,z413,z6]),(0,[z40,z75,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z569,z6]),(0,[z7,z2,z363,z45,z4,z5,z6])],[(1,[z7,z2,z3,z359,z5,z6]),(0,[z96,z7,z2,z3,z5,z134,z6]),(0,[z7,z2,z3,z570,z4,z5,z6]),(0,[z10,z7,z2,z3,z4,z5,z521]),(0,[z7,z2,z3,z4,z91,z173,z6]),(0,[z7,z2,z571,z3,z4,z5,z6])],[(0,[z572,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z573]),(0,[z7,z2,z3,z344,z4,z5,z6]),(1,[z7,z2,z3,z364,z5,z6]),(0,[z7,z2,z3,z4,z5,z574,z6])],[(0,[z7,z2,z575,z3,z4,z5,z6]),(0,[z7,z2,z576,z3,z4,z5,z6]),(0,[z577,z7,z2,z3,z4,z5,z6]),(0,[z7,z578,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z47,z6,z242]),(0,[z7,z2,z3,z4,z5,z6,z579]),(1,[z7,z2,z3,z31,z70,z6]),(0,[z7,z2,z3,z4,z295,z5,z6]),(0,[z7,z2,z3,z45,z5,z134,z6])],[(1,[z7,z2,z115,z3,z4,z6]),(0,[z7,z2,z193,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z580]),(0,[z581,z7,z2,z3,z4,z5,z6]),(0,[z10,z7,z2,z3,z4,z224,z6]),(0,[z87,z7,z2,z3,z4,z5,z23]),(0,[z7,z2,z3,z4,z5,z306,z6]),(0,[z7,z2,z3,z582,z4,z5,z6]),(0,[z7,z2,z533,z3,z4,z5,z6])],[(0,[z7,z41,z2,z4,z5,z158,z6]),(0,[z132,z7,z2,z4,z11,z5,z6]),(0,[z7,z2,z3,z70,z5,z134,z6])]],
   [[(0,[z7,z2,z3,z4,z5,z583,z6]),(0,[z7,z2,z4,z143,z11,z5,z6]),(0,[z86,z7,z2,z3,z4,z5,z23]),(0,[z7,z2,z3,z4,z584,z5,z6])],[(1,[z7,z2,z585,z4,z5,z6]),(0,[z7,z63,z2,z301,z4,z5,z6]),(0,[z7,z2,z192,z4,z11,z5,z6])],[(0,[z62,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z586,z4,z5,z6]),(0,[z7,z2,z3,z4,z587,z5,z6]),(1,[z7,z2,z3,z379,z5,z6]),(0,[z7,z2,z4,z5,z66,z47,z6]),(0,[z7,z2,z3,z4,z30,z5,z6])],[(0,[z7,z2,z3,z4,z5,z588,z6]),(0,[z7,z121,z2,z416,z4,z5,z6]),(0,[z7,z17,z2,z3,z4,z5,z32])],[(0,[z7,z2,z3,z126,z175,z5,z6]),(0,[z112,z7,z2,z4,z11,z5,z6]),(1,[z7,z2,z3,z4,z274,z6]),(0,[z7,z2,z237,z3,z4,z5,z6])],[(0,[z589,z7,z2,z3,z4,z5,z6]),(1,[z78,z198,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z590,z6]),(0,[z7,z2,z3,z4,z591,z5,z6]),(0,[z7,z2,z3,z4,z592,z107,z6]),(0,[z132,z7,z2,z4,z5,z47,z6]),(0,[z7,z18,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z20,z6])],[(0,[z7,z2,z4,z143,z5,z47,z6]),(1,[z7,z2,z257,z4,z5,z6]),(0,[z7,z151,z2,z4,z11,z5,z6]),(0,[z7,z2,z3,z4,z5,z593,z6]),(0,[z398,z7,z2,z3,z4,z5,z6]),(0,[z415,z7,z2,z4,z11,z5,z6]),(0,[z7,z2,z3,z4,z5,z594,z6]),(0,[z7,z2,z3,z4,z19,z173,z6]),(0,[z7,z2,z3,z4,z5,z6,z595])],[(0,[z471,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z596,z6]),(0,[z1,z7,z2,z13,z4,z5,z6]),(0,[z7,z2,z3,z4,z279,z5,z6]),(0,[z95,z7,z17,z2,z3,z5,z6]),(0,[z75,z7,z2,z4,z11,z5,z6]),(1,[z7,z2,z4,z361,z5,z6]),(0,[z7,z2,z36,z3,z4,z5,z6]),(0,[z7,z2,z597,z3,z4,z5,z6]),(0,[z7,z2,z192,z4,z5,z47,z6])]],
   [[(0,[z7,z2,z3,z4,z5,z598,z6]),(0,[z7,z2,z3,z4,z5,z599,z6]),(0,[z7,z2,z3,z4,z5,z6,z600]),(0,[z7,z601,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z59])],[(0,[z7,z2,z3,z4,z5,z69,z6]),(0,[z7,z2,z3,z4,z5,z6,z602])],[(0,[z7,z2,z3,z4,z5,z603,z6]),(0,[z7,z2,z565,z4,z5,z158,z6]),(0,[z7,z2,z3,z4,z339,z5,z6]),(0,[z112,z7,z2,z4,z5,z47,z6]),(0,[z90,z7,z41,z2,z4,z5,z6]),(0,[z7,z194,z18,z2,z4,z5,z6])],[(0,[z7,z41,z2,z116,z4,z5,z6]),(0,[z95,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z604,z5,z6]),(0,[z7,z156,z2,z13,z4,z5,z6]),(0,[z62,z7,z2,z3,z160,z5,z6]),(0,[z7,z2,z3,z605,z4,z5,z6]),(0,[z7,z3,z4,z71,z5,z91,z6]),(0,[z7,z2,z13,z3,z4,z91,z6]),(0,[z7,z98,z41,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z606,z47,z6])],[(0,[z1,z7,z2,z125,z4,z5,z6]),(0,[z7,z2,z3,z607,z4,z5,z6]),(0,[z7,z2,z3,z4,z608,z5,z6]),(0,[z7,z2,z3,z609,z4,z5,z6]),(0,[z7,z2,z3,z610,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z188,z55]),(0,[z7,z2,z3,z611,z4,z5,z6]),(0,[z7,z151,z2,z4,z5,z47,z6]),(1,[z7,z2,z4,z495,z5,z6])],[(0,[z75,z7,z2,z4,z5,z47,z6]),(0,[z7,z2,z13,z45,z4,z5,z6]),(0,[z7,z2,z13,z3,z4,z316,z6]),(0,[z417,z7,z2,z4,z5,z47,z6]),(0,[z7,z2,z3,z70,z5,z66,z6])],[(0,[z7,z2,z612,z3,z4,z5,z6]),(0,[z7,z2,z3,z613,z4,z5,z6]),(0,[z7,z2,z3,z4,z614,z5,z6]),(1,[z7,z2,z214,z4,z5,z6])],[(0,[z87,z7,z2,z3,z4,z5,z6]),(0,[z615,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z13,z103,z4,z5,z6]),(0,[z7,z2,z101,z3,z4,z5,z6])]],
   [[(0,[z7,z2,z3,z4,z5,z616,z6]),(0,[z95,z7,z41,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z337,z6]),(0,[z7,z3,z160,z4,z175,z5,z6]),(0,[z7,z2,z3,z4,z5,z617,z6]),(0,[z7,z2,z540,z4,z5,z47,z6])],[(0,[z618,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z13,z4,z71,z5,z6]),(0,[z7,z151,z2,z3,z4,z19,z5]),(0,[z619,z7,z2,z3,z4,z5,z6]),(0,[z620,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z621,z5,z6]),(0,[z7,z2,z3,z4,z5,z622,z6]),(0,[z62,z7,z2,z4,z11,z5,z6]),(0,[z7,z2,z3,z623,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z202])],[(0,[z7,z121,z2,z3,z4,z71,z6]),(0,[z7,z2,z3,z113,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z6,z467]),(0,[z7,z2,z3,z31,z4,z173,z6])],[(0,[z40,z7,z2,z3,z4,z5,z74]),(0,[z7,z2,z3,z4,z5,z624,z6]),(0,[z7,z2,z13,z4,z5,z6,z55]),(0,[z62,z7,z2,z3,z175,z5,z6]),(0,[z7,z2,z3,z4,z625,z5,z6]),(0,[z7,z2,z214,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z626,z5,z6]),(0,[z7,z627,z2,z3,z4,z5,z6]),(0,[z7,z2,z79,z4,z107,z5,z6]),(0,[z7,z2,z3,z4,z5,z628,z6]),(0,[z7,z18,z2,z4,z11,z5,z6])],[(0,[z629,z7,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z23,z6,z55]),(0,[z7,z2,z433,z3,z4,z5,z6]),(0,[z7,z2,z142,z3,z4,z71,z6]),(0,[z7,z2,z3,z4,z71,z66,z6])],[(0,[z630,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z631,z4,z5,z6]),(0,[z7,z2,z632,z3,z4,z5,z6]),(0,[z7,z2,z633,z3,z4,z5,z6]),(1,[z7,z2,z4,z5,z6,z345])]],
   [[(0,[z7,z441,z2,z3,z4,z5,z6]),(0,[z7,z63,z2,z4,z11,z5,z6]),(0,[z62,z7,z2,z4,z5,z47,z6]),(0,[z7,z2,z3,z4,z5,z286,z6]),(1,[z512,z7,z2,z4,z5,z6]),(0,[z7,z601,z2,z4,z11,z5,z6])],[(0,[z634,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z317]),(0,[z7,z121,z2,z3,z4,z91,z6]),(0,[z7,z2,z4,z5,z47,z188,z6]),(0,[z7,z2,z3,z4,z5,z606,z6])],[(0,[z7,z2,z585,z3,z4,z5,z6]),(0,[z10,z7,z2,z3,z364,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z6]),(0,[z7,z63,z2,z3,z175,z5,z6]),(0,[z112,z7,z2,z3,z4,z5,z188]),(0,[z7,z2,z3,z4,z5,z6,z24]),(0,[z7,z635,z2,z3,z4,z5,z6]),(1,[z7,z41,z2,z45,z4,z5])],[(0,[z7,z2,z3,z4,z5,z249,z6]),(0,[z7,z2,z3,z4,z636,z5,z6]),(0,[z86,z2,z3,z4,z5,z23,z6]),(0,[z7,z637,z2,z3,z4,z5,z6]),(0,[z7,z18,z2,z4,z5,z47,z6])],[(0,[z638,z7,z2,z3,z4,z5,z6]),(0,[z7,z63,z3,z4,z175,z5,z6]),(0,[z7,z2,z3,z4,z5,z639,z6]),(0,[z7,z2,z142,z3,z4,z91,z6]),(0,[z7,z2,z3,z640,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z147,z6]),(0,[z7,z2,z3,z4,z5,z6,z641])],[(0,[z7,z2,z642,z3,z4,z5,z6]),(0,[z7,z41,z2,z4,z175,z5,z6]),(0,[z7,z187,z2,z13,z4,z5,z6]),(0,[z7,z2,z3,z149,z4,z5,z6]),(0,[z7,z151,z3,z4,z5,z188,z6]),(0,[z7,z2,z4,z5,z47,z134,z6]),(0,[z7,z643,z2,z3,z4,z5,z6])],[(0,[z7,z2,z493,z3,z116,z4,z6]),(0,[z7,z2,z493,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z644,z5,z6]),(0,[z7,z2,z3,z645,z4,z5,z6]),(0,[z7,z63,z2,z4,z5,z47,z6]),(1,[z62,z7,z3,z160,z5,z6]),(0,[z7,z2,z142,z3,z4,z316,z6]),(0,[z646,z7,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z116,z4,z5,z6]),(0,[z7,z2,z3,z647,z4,z5,z6]),(0,[z10,z7,z2,z585,z4,z5,z6]),(0,[z87,z7,z2,z4,z11,z5,z6]),(0,[z7,z41,z2,z3,z4,z5,z23]),(0,[z7,z2,z3,z648,z4,z5,z6]),(0,[z7,z2,z3,z649,z4,z5,z6]),(0,[z7,z2,z3,z4,z91,z66,z6]),(0,[z480,z7,z2,z4,z11,z5,z6])]],
   [[(0,[z650,z7,z2,z3,z4,z5,z6]),(0,[z7,z12,z2,z3,z143,z5,z6]),(0,[z651,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z13,z4,z70,z5,z6]),(0,[z7,z2,z4,z11,z5,z134,z6]),(0,[z7,z2,z3,z4,z5,z448,z6]),(0,[z7,z269,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z652,z6]),(0,[z7,z653,z2,z3,z4,z5,z6])],[(0,[z86,z7,z2,z4,z11,z5,z6]),(0,[z7,z2,z3,z4,z107,z5,z6]),(0,[z654,z7,z2,z3,z4,z5,z6]),(0,[z7,z12,z2,z142,z3,z4,z6]),(0,[z619,z7,z2,z4,z11,z5,z6]),(1,[z7,z194,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z655])],[(0,[z7,z2,z3,z4,z5,z656,z6]),(0,[z7,z2,z3,z4,z5,z657,z6]),(0,[z7,z2,z56,z3,z4,z5,z6]),(1,[z112,z7,z41,z2,z4,z5])],[(0,[z658,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z224,z5,z47,z6]),(0,[z7,z2,z3,z4,z659,z5,z6]),(0,[z7,z660,z2,z3,z4,z5,z6]),(0,[z661,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z662,z4,z5,z6])],[(0,[z40,z7,z198,z3,z4,z5,z6]),(0,[z663,z7,z2,z3,z4,z5,z6]),(0,[z10,z7,z2,z3,z4,z158,z6]),(0,[z7,z2,z3,z4,z5,z127,z6]),(0,[z7,z2,z3,z4,z5,z6,z664]),(1,[z7,z2,z3,z4,z592,z6]),(0,[z7,z2,z13,z4,z5,z316,z6]),(0,[z7,z2,z45,z4,z11,z5,z6]),(0,[z7,z18,z2,z3,z4,z19,z6])],[(1,[z7,z2,z541,z4,z5,z6]),(1,[z75,z2,z3,z4,z158,z6]),(0,[z87,z7,z2,z4,z5,z47,z6]),(0,[z500,z7,z2,z3,z4,z5,z6]),(0,[z7,z3,z4,z5,z6,z223,z55]),(0,[z7,z2,z3,z4,z70,z71,z6]),(1,[z7,z2,z44,z4,z5,z47]),(0,[z7,z2,z3,z4,z6,z300,z32]),(0,[z7,z2,z3,z4,z5,z6,z665])],[(0,[z7,z2,z3,z4,z5,z6,z666]),(0,[z7,z2,z667,z3,z4,z5,z6]),(0,[z7,z2,z13,z4,z143,z5,z6]),(0,[z7,z2,z4,z11,z5,z6,z55]),(1,[z7,z2,z3,z352,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z668]),(0,[z7,z2,z3,z4,z5,z6,z669]),(0,[z7,z670,z2,z3,z4,z5,z6])],[(0,[z7,z420,z2,z3,z5,z6,z55]),(0,[z86,z7,z2,z4,z5,z47,z6]),(0,[z7,z156,z41,z2,z4,z5,z6]),(0,[z7,z2,z13,z160,z4,z5,z6]),(1,[z112,z7,z3,z4,z5,z24])]],
   [[(0,[z7,z198,z2,z4,z11,z5,z6]),(1,[z0,z2,z125,z4,z5,z6]),(0,[z7,z2,z3,z549,z168,z4,z5]),(0,[z7,z121,z2,z4,z11,z5,z6]),(0,[z7,z2,z3,z192,z4,z5,z6]),(0,[z7,z2,z472,z3,z4,z5,z6])],[(0,[z7,z671,z2,z3,z4,z5,z6]),(0,[z7,z2,z672,z3,z4,z5,z6]),(0,[z7,z2,z3,z673,z4,z5,z6]),(1,[z7,z2,z3,z152,z5,z6]),(0,[z7,z2,z3,z4,z141,z107,z5]),(0,[z51,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z674,z4,z5,z6])],[(1,[z7,z2,z3,z4,z413,z6]),(1,[z40,z54,z3,z4,z5,z6]),(0,[z7,z2,z13,z13,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z675,z6]),(0,[z7,z2,z4,z11,z524,z5,z6]),(0,[z7,z2,z45,z4,z5,z47,z6]),(0,[z7,z2,z4,z5,z47,z6,z60])],[(0,[z676,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z160,z4,z11,z5,z6]),(0,[z7,z2,z3,z4,z70,z91,z6]),(0,[z7,z2,z299,z13,z4,z5,z6]),(0,[z7,z2,z3,z677,z4,z5,z6])],[(0,[z78,z198,z2,z3,z4,z5,z6]),(0,[z678,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z679,z3,z4,z5,z6]),(1,[z7,z2,z3,z5,z485,z6]),(0,[z7,z680,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z681,z5,z6])],[(0,[z7,z2,z3,z126,z70,z5,z6]),(0,[z7,z14,z2,z168,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z6,z60]),(0,[z7,z2,z3,z4,z5,z682,z6]),(0,[z7,z2,z4,z5,z147,z66,z6]),(0,[z7,z2,z3,z4,z5,z6,z683])],[(0,[z7,z198,z2,z4,z5,z47,z6]),(0,[z7,z2,z3,z5,z485,z6,z55]),(0,[z7,z121,z2,z4,z5,z47,z6]),(0,[z7,z432,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z66,z6]),(0,[z7,z2,z3,z4,z5,z6,z684]),(1,[z7,z222,z2,z3,z4,z6])],[(0,[z96,z7,z2,z541,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z521]),(0,[z7,z2,z3,z685,z4,z5,z6]),(0,[z7,z686,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z687,z5,z6]),(0,[z7,z2,z4,z5,z47,z47,z6]),(0,[z7,z2,z3,z31,z4,z70,z6]),(0,[z7,z2,z3,z4,z19,z5,z6])]],
   [[(0,[z7,z2,z3,z688,z4,z5,z6]),(0,[z7,z151,z2,z3,z379,z5,z6]),(1,[z7,z41,z151,z2,z4,z5]),(0,[z7,z2,z3,z4,z592,z5,z6]),(0,[z7,z2,z73,z3,z192,z5,z6])],[(0,[z7,z7,z2,z3,z4,z5,z6]),(0,[z7,z689,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z690,z6]),(0,[z691,z7,z2,z3,z4,z5,z6]),(0,[z95,z7,z2,z3,z126,z5,z6]),(0,[z7,z692,z2,z3,z4,z5,z6]),(0,[z7,z2,z160,z4,z5,z47,z6]),(0,[z7,z2,z3,z4,z5,z6,z693]),(0,[z7,z41,z2,z4,z495,z5,z6])],[(0,[z7,z694,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z695,z4,z5,z6]),(0,[z7,z151,z2,z3,z4,z274,z6]),(0,[z512,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z11,z70,z5,z6])],[(0,[z696,z7,z2,z3,z4,z5,z6]),(0,[z7,z41,z2,z168,z4,z5,z6]),(1,[z7,z2,z3,z4,z337,z6]),(0,[z697,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z698,z6]),(0,[z7,z2,z114,z3,z192,z5,z6])],[(0,[z7,z218,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z91,z6]),(0,[z7,z2,z114,z13,z4,z5,z6]),(1,[z7,z432,z2,z3,z4,z5]),(0,[z7,z518,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z229,z6]),(0,[z7,z41,z2,z4,z5,z134,z6]),(0,[z7,z2,z4,z70,z5,z47,z6])],[(0,[z7,z699,z2,z3,z4,z5,z6]),(0,[z96,z7,z2,z13,z4,z5,z6]),(1,[z7,z2,z565,z4,z5,z6])],[(0,[z7,z2,z700,z3,z4,z5,z6]),(1,[z7,z2,z344,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z701]),(0,[z702,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z316,z6]),(0,[z7,z2,z3,z4,z5,z703,z6]),(0,[z7,z2,z3,z4,z5,z6,z704]),(0,[z7,z2,z100,z4,z5,z6,z32])],[(0,[z7,z2,z3,z4,z705,z5,z6]),(0,[z706,z7,z2,z3,z4,z5,z6]),(0,[z7,z18,z2,z3,z4,z5,z23]),(0,[z7,z250,z41,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z239,z5,z6]),(1,[z7,z2,z4,z295,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z7,z2,z4,z11,z5,z74]),(0,[z7,z2,z3,z707,z5,z6]),(0,[z7,z228,z2,z4,z42,z6]),(0,[z7,z170,z2,z4,z169,z5]),(0,[z7,z41,z2,z4,z5,z191])],[(0,[z96,z2,z143,z11,z5,z6]),(0,[z7,z2,z3,z4,z141,z5])],[(0,[z7,z63,z301,z175,z5,z6]),(0,[z2,z4,z5,z117,z47,z6]),(0,[z512,z7,z2,z4,z71,z6]),(0,[z7,z2,z3,z4,z6,z708]),(0,[z7,z2,z45,z11,z5,z134]),(0,[z7,z2,z4,z30,z173,z6])],[(0,[z7,z709,z2,z4,z5,z317]),(0,[z7,z2,z710,z4,z5,z6]),(0,[z7,z2,z81,z4,z339,z6]),(0,[z7,z2,z3,z4,z5,z711]),(0,[z7,z2,z36,z3,z173,z6]),(0,[z2,z3,z4,z5,z712,z6]),(0,[z7,z2,z4,z11,z274,z6])],[(0,[z7,z2,z4,z5,z6,z713])],[(0,[z7,z518,z79,z4,z5,z6]),(0,[z7,z195,z2,z4,z5,z47]),(0,[z7,z2,z4,z5,z182,z47])],[(0,[z7,z2,z4,z5,z714,z74]),(0,[z7,z2,z4,z5,z47,z74]),(0,[z112,z7,z4,z5,z391,z24]),(0,[z512,z7,z2,z31,z4,z6]),(0,[z7,z2,z4,z5,z6,z345])],[(0,[z96,z2,z143,z5,z47,z6]),(0,[z7,z156,z549,z168,z4,z5]),(0,[z7,z2,z4,z5,z6,z715]),(0,[z7,z2,z13,z4,z6,z334])],[(0,[z7,z2,z716,z4,z5,z6]),(0,[z83,z2,z3,z4,z5,z23]),(0,[z7,z2,z45,z5,z47,z134])],[(0,[z7,z2,z717,z4,z5,z6]),(0,[z7,z2,z13,z205,z4,z6]),(0,[z7,z2,z718,z4,z5,z6])],[(0,[z7,z719,z2,z3,z4,z5]),(0,[z7,z2,z3,z5,z6,z720]),(0,[z7,z3,z721,z4,z5,z6]),(0,[z7,z2,z36,z142,z3,z6]),(0,[z7,z2,z722,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z546])],[(0,[z7,z2,z4,z5,z723,z297]),(0,[z7,z2,z4,z724,z5,z6]),(0,[z7,z2,z4,z725,z5,z6]),(0,[z7,z2,z4,z5,z726,z6])],[(0,[z7,z2,z44,z3,z152,z5])],[(0,[z7,z2,z3,z4,z727,z6]),(0,[z7,z728,z2,z4,z5,z6]),(0,[z112,z7,z2,z472,z4,z5]),(0,[z7,z227,z2,z3,z173,z6])],[(0,[z7,z72,z2,z4,z5,z55]),(0,[z7,z729,z2,z3,z4,z5]),(0,[z7,z187,z4,z91,z47,z6]),(0,[z7,z730,z2,z4,z5,z6])],[(0,[z7,z2,z3,z4,z731,z6]),(0,[z7,z2,z3,z4,z5,z732]),(0,[z7,z2,z219,z4,z5,z297]),(0,[z7,z2,z3,z4,z5,z733]),(0,[z7,z2,z3,z4,z5,z734])]],
   [[(0,[z482,z2,z125,z4,z5,z6]),(0,[z10,z2,z3,z4,z217,z6]),(0,[z7,z601,z168,z4,z5,z6]),(0,[z7,z735,z2,z4,z5,z6]),(0,[z7,z17,z2,z3,z5,z579]),(0,[z7,z2,z4,z5,z6,z736])],[(0,[z7,z2,z737,z4,z5,z6]),(0,[z500,z7,z162,z3,z4,z6]),(0,[z112,z7,z41,z2,z4,z5]),(0,[z7,z222,z2,z4,z6,z329])],[(0,[z7,z2,z13,z4,z5,z297]),(0,[z87,z2,z3,z5,z485,z55]),(0,[z7,z41,z2,z4,z42,z6]),(0,[z7,z2,z3,z70,z459,z6]),(0,[z7,z2,z738,z4,z274,z6])],[(0,[z7,z41,z2,z4,z5,z249]),(0,[z7,z2,z4,z5,z723,z6]),(0,[z7,z420,z2,z13,z5,z6]),(0,[z7,z420,z41,z2,z3,z5]),(0,[z7,z18,z2,z3,z4,z42]),(0,[z7,z2,z3,z4,z739,z6])],[(0,[z7,z2,z740,z4,z5,z6]),(0,[z7,z2,z541,z4,z5,z6]),(0,[z7,z2,z4,z5,z741,z6])],[(0,[z7,z2,z3,z352,z5,z6]),(0,[z7,z742,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z743]),(0,[z7,z2,z3,z4,z5,z744])],[(0,[z7,z2,z745,z4,z5,z6]),(0,[z26,z170,z2,z3,z4,z5]),(0,[z7,z2,z56,z4,z5,z270]),(0,[z7,z2,z3,z4,z5,z746])],[(0,[z7,z3,z4,z5,z188,z74]),(0,[z2,z4,z169,z5,z117,z6]),(0,[z7,z432,z2,z237,z3,z4]),(0,[z747,z7,z2,z3,z4,z6]),(0,[z7,z2,z3,z31,z6,z595])],[(0,[z7,z3,z4,z5,z6,z223]),(0,[z7,z2,z3,z152,z5,z6]),(0,[z7,z2,z533,z4,z91,z6]),(0,[z7,z748,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z413,z6]),(0,[z96,z2,z3,z749,z5,z6]),(0,[z26,z41,z2,z4,z5,z6]),(0,[z7,z17,z12,z41,z2,z5]),(0,[z7,z2,z4,z47,z6,z750])],[(0,[z7,z2,z13,z4,z5,z6]),(0,[z2,z125,z751,z4,z5,z6]),(0,[z7,z63,z3,z175,z339,z6]),(0,[z7,z227,z18,z2,z3,z60])],[(0,[z7,z2,z5,z47,z485,z6]),(0,[z7,z187,z3,z352,z91,z6]),(0,[z7,z2,z4,z752,z5,z6]),(0,[z7,z17,z222,z2,z3,z5])],[(0,[z7,z2,z13,z4,z587,z6]),(0,[z7,z18,z2,z214,z4,z60]),(0,[z7,z227,z2,z5,z6,z84])],[(1,[z2,z3,z749,z5,z6]),(0,[z7,z2,z3,z4,z753,z5]),(0,[z7,z2,z754,z4,z5,z6]),(0,[z7,z2,z237,z3,z4,z6]),(0,[z7,z2,z4,z239,z5,z6]),(0,[z7,z2,z13,z4,z614,z6]),(0,[z7,z12,z41,z2,z66,z6]),(0,[z7,z222,z2,z3,z4,z6])],[(0,[z40,z54,z261,z4,z5,z6])],[(0,[z0,z2,z4,z5,z306,z6]),(0,[z7,z755,z168,z4,z5,z6]),(0,[z62,z7,z3,z721,z5,z6]),(0,[z7,z2,z36,z3,z70,z6]),(0,[z480,z2,z4,z389,z5,z6])]],
   [[(0,[z7,z187,z13,z4,z91,z6]),(0,[z7,z41,z2,z4,z756,z5])],[(0,[z7,z2,z13,z4,z367,z6]),(0,[z7,z2,z3,z4,z413,z346]),(0,[z7,z757,z2,z3,z4,z6]),(0,[z7,z2,z4,z5,z270,z47])],[(0,[z7,z2,z13,z4,z5,z346]),(0,[z7,z2,z3,z758,z4,z6]),(0,[z7,z2,z73,z61,z5,z6]),(0,[z7,z2,z13,z4,z604,z6]),(0,[z7,z2,z31,z4,z155,z6])],[(0,[z7,z2,z381,z11,z5,z6]),(0,[z7,z3,z4,z5,z188,z376]),(0,[z7,z2,z493,z73,z4,z6]),(0,[z7,z2,z4,z759,z5,z6]),(0,[z7,z2,z760,z4,z5,z6]),(0,[z7,z2,z79,z4,z265,z6]),(0,[z7,z2,z13,z4,z19,z173]),(0,[z7,z2,z4,z11,z761,z6]),(0,[z7,z2,z3,z70,z762,z6])],[(0,[z75,z2,z4,z11,z158,z6]),(0,[z7,z41,z2,z4,z763,z6])],[(0,[z7,z2,z565,z4,z91,z6]),(0,[z26,z2,z4,z169,z5,z6]),(0,[z7,z222,z2,z4,z47,z6])],[(0,[z7,z2,z3,z381,z413,z6]),(0,[z10,z41,z2,z4,z224,z6]),(0,[z10,z7,z2,z533,z4,z6]),(0,[z7,z228,z4,z5,z6,z223]),(1,[z7,z764,z2,z4,z5]),(0,[z112,z7,z4,z11,z5,z24]),(0,[z7,z2,z765,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z766])],[(0,[z7,z2,z13,z381,z5,z6]),(0,[z500,z7,z13,z4,z5,z6]),(0,[z7,z2,z100,z4,z5,z23]),(0,[z7,z2,z3,z5,z6,z767])],[(0,[z7,z2,z3,z5,z768,z6]),(0,[z7,z769,z2,z3,z4,z317]),(0,[z7,z2,z3,z4,z5,z770]),(0,[z7,z151,z2,z472,z4,z5]),(0,[z7,z2,z4,z11,z593,z6])],[(0,[z7,z2,z381,z5,z47,z6]),(0,[z40,z54,z4,z11,z5,z6]),(0,[z7,z2,z3,z4,z771,z6]),(0,[z86,z41,z2,z4,z5,z23]),(0,[z7,z131,z168,z4,z5,z6])],[(0,[z7,z2,z4,z5,z761,z6]),(0,[z7,z2,z772,z4,z5,z6])],[(0,[z7,z2,z3,z773,z5,z6]),(0,[z7,z2,z3,z774,z4,z5]),(0,[z7,z2,z3,z5,z6,z775]),(0,[z7,z2,z4,z30,z5,z6])],[(0,[z7,z2,z4,z11,z603,z6]),(0,[z75,z2,z13,z103,z4,z6]),(0,[z7,z2,z36,z3,z5,z6]),(0,[z7,z195,z2,z3,z4,z91]),(0,[z112,z7,z4,z5,z47,z24]),(0,[z7,z2,z4,z5,z6,z776])],[(0,[z7,z63,z3,z175,z469,z6]),(0,[z7,z41,z2,z388,z4,z5]),(0,[z7,z2,z13,z777,z4,z5])],[(0,[z7,z41,z2,z4,z5,z281]),(0,[z7,z778,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z779,z6]),(0,[z7,z2,z780,z4,z5,z6]),(0,[z7,z2,z3,z4,z781,z6]),(0,[z7,z782,z2,z4,z5,z6]),(0,[z7,z2,z73,z137,z5,z6]),(0,[z7,z98,z2,z4,z495,z6]),(0,[z7,z2,z783,z4,z5,z6])],[(0,[z40,z54,z4,z5,z47,z6]),(0,[z7,z764,z2,z3,z4,z5]),(0,[z7,z2,z4,z784,z5,z6]),(0,[z7,z2,z257,z379,z5,z6]),(0,[z7,z17,z41,z2,z70,z5])]],
   [[(0,[z7,z785,z2,z4,z5,z6]),(0,[z500,z7,z18,z3,z4,z5]),(0,[z7,z311,z3,z175,z5,z6]),(0,[z7,z2,z786,z4,z5,z6]),(0,[z7,z2,z13,z4,z11,z6])],[(0,[z2,z3,z749,z4,z5,z6]),(0,[z7,z787,z3,z4,z5,z6]),(0,[z7,z2,z257,z4,z274,z6])],[(0,[z7,z492,z2,z13,z4,z6]),(0,[z7,z2,z4,z11,z337,z6]),(0,[z7,z187,z36,z3,z91,z6]),(0,[z7,z2,z363,z45,z5,z134])],[(0,[z7,z12,z2,z3,z469,z6]),(0,[z7,z2,z3,z788,z5,z6])],[(0,[z7,z2,z789,z4,z5,z6]),(0,[z7,z2,z4,z11,z265,z6]),(0,[z7,z2,z3,z790,z5,z6]),(0,[z7,z2,z3,z4,z5,z791]),(0,[z7,z2,z792,z4,z5,z6])],[(0,[z96,z2,z3,z143,z5,z317]),(0,[z7,z2,z4,z47,z42,z6]),(0,[z7,z2,z4,z5,z6,z793]),(0,[z7,z2,z3,z4,z5,z794]),(0,[z7,z18,z2,z4,z5,z229])],[(0,[z7,z2,z13,z4,z5,z139]),(0,[z7,z2,z4,z5,z325,z47]),(0,[z7,z227,z2,z3,z5,z6])],[(0,[z619,z7,z2,z13,z4,z6]),(0,[z7,z2,z571,z4,z11,z6]),(0,[z7,z17,z2,z4,z495,z5]),(0,[z7,z18,z2,z4,z30,z6]),(0,[z7,z195,z2,z3,z4,z5])],[(1,[z7,z2,z13,z211,z6]),(0,[z7,z2,z795,z4,z5,z6]),(0,[z7,z2,z4,z796,z5,z6]),(0,[z7,z2,z797,z4,z5,z6])],[(0,[z7,z2,z798,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z799]),(0,[z7,z2,z4,z5,z47,z800]),(0,[z7,z2,z3,z4,z801,z6])],[(0,[z7,z2,z4,z5,z802,z6]),(0,[z7,z2,z13,z406,z4,z6]),(0,[z7,z2,z344,z4,z5,z521]),(0,[z7,z2,z13,z4,z459,z6]),(0,[z7,z2,z4,z11,z286,z6]),(0,[z7,z2,z80,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z803]),(0,[z7,z41,z2,z4,z5,z47])],[(0,[z7,z38,z79,z4,z5,z6])],[(0,[z7,z2,z13,z4,z621,z6]),(0,[z7,z2,z179,z4,z5,z23]),(0,[z7,z2,z113,z4,z5,z6]),(0,[z7,z2,z13,z451,z4,z6]),(0,[z112,z7,z3,z4,z5,z804]),(0,[z7,z2,z237,z4,z11,z6]),(0,[z7,z222,z2,z4,z11,z6])],[(0,[z7,z2,z3,z4,z805,z6]),(0,[z7,z2,z806,z4,z5,z6])],[(0,[z7,z2,z4,z11,z476,z6]),(0,[z26,z2,z3,z4,z5,z270]),(0,[z7,z2,z178,z107,z5,z6]),(0,[z7,z2,z13,z354,z4,z6])],[(0,[z7,z2,z4,z807,z413,z6]),(0,[z808,z7,z3,z4,z5,z6]),(0,[z7,z2,z13,z4,z5,z182])]],
   [[(0,[z7,z2,z3,z4,z809,z6]),(0,[z7,z2,z3,z4,z5,z810]),(0,[z7,z2,z3,z4,z5,z127]),(0,[z7,z162,z41,z2,z4,z6]),(0,[z7,z2,z3,z811,z5,z6]),(0,[z7,z432,z2,z114,z107,z5])],[(0,[z7,z2,z197,z107,z5,z6]),(0,[z7,z2,z3,z5,z812,z6]),(0,[z7,z2,z13,z549,z4,z5]),(0,[z26,z2,z13,z4,z91,z6]),(0,[z7,z151,z2,z813,z4,z5])],[(0,[z7,z2,z3,z814,z5,z6]),(0,[z86,z2,z216,z4,z5,z23]),(0,[z7,z41,z2,z4,z5,z669]),(0,[z7,z2,z3,z4,z5,z815])],[(0,[z7,z2,z816,z4,z5,z6]),(0,[z7,z17,z2,z13,z5,z32])],[(0,[z7,z2,z364,z5,z47,z6]),(0,[z130,z2,z3,z4,z5,z55]),(0,[z7,z2,z472,z4,z5,z55]),(0,[z7,z2,z817,z4,z5,z6]),(0,[z7,z2,z818,z3,z4,z6]),(0,[z7,z517,z79,z4,z5,z6]),(0,[z7,z2,z4,z30,z442,z6])],[(0,[z7,z2,z4,z5,z147,z6])],[(0,[z7,z2,z819,z4,z5,z6]),(0,[z7,z820,z2,z3,z4,z5]),(0,[z7,z821,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z822]),(0,[z7,z2,z149,z4,z5,z6]),(0,[z7,z170,z41,z2,z4,z5]),(0,[z7,z2,z3,z4,z270,z286]),(0,[z7,z2,z4,z5,z6,z823]),(0,[z7,z2,z114,z824,z5,z6]),(0,[z417,z2,z4,z5,z306,z6])],[(0,[z7,z41,z2,z4,z339,z6])],[(0,[z2,z751,z116,z4,z5,z6]),(0,[z7,z432,z2,z125,z4,z5]),(0,[z7,z2,z363,z4,z5,z6]),(0,[z7,z12,z2,z11,z66,z6])],[(0,[z7,z2,z825,z3,z4,z6]),(0,[z7,z41,z2,z4,z5,z271]),(0,[z7,z826,z2,z3,z5,z6]),(0,[z7,z2,z4,z5,z182,z827]),(0,[z7,z2,z4,z5,z828,z6])],[(0,[z96,z7,z2,z829,z4,z6]),(0,[z7,z18,z2,z13,z4,z60]),(0,[z7,z2,z142,z4,z495,z6]),(0,[z7,z41,z2,z4,z5,z684])],[(0,[z7,z2,z3,z4,z5,z830]),(0,[z7,z2,z831,z4,z5,z6]),(0,[z7,z2,z3,z4,z832,z6]),(0,[z2,z3,z4,z833,z5,z6]),(0,[z7,z2,z4,z834,z469,z6]),(0,[z7,z432,z2,z192,z4,z5]),(0,[z7,z2,z4,z5,z229,z59]),(0,[z7,z250,z2,z137,z5,z6])],[(0,[z7,z2,z3,z359,z413,z6]),(0,[z7,z2,z835,z4,z5,z6]),(0,[z7,z2,z3,z211,z5,z521]),(0,[z7,z14,z4,z5,z6,z242]),(0,[z836,z7,z2,z4,z5,z6]),(0,[z7,z2,z777,z3,z4,z5])],[(0,[z7,z2,z13,z359,z5,z6]),(0,[z7,z2,z13,z414,z4,z6]),(0,[z7,z837,z13,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z838]),(0,[z7,z839,z3,z4,z5,z6]),(0,[z7,z2,z4,z5,z840,z6]),(0,[z7,z222,z2,z3,z134,z6])],[(1,[z7,z2,z829,z4,z6]),(0,[z7,z2,z13,z364,z5,z6]),(0,[z7,z841,z13,z4,z5,z6]),(0,[z7,z17,z2,z4,z5,z229]),(0,[z7,z227,z18,z2,z3,z5])],[(0,[z112,z7,z3,z4,z5,z74]),(0,[z7,z41,z89,z2,z4,z5]),(0,[z7,z2,z3,z842,z5,z6]),(0,[z7,z2,z3,z4,z843,z6]),(0,[z7,z844,z2,z4,z5,z6]),(0,[z112,z7,z2,z4,z495,z5]),(0,[z7,z2,z13,z31,z70,z6])]],
   [[(0,[z198,z3,z4,z5,z167,z6]),(0,[z7,z2,z4,z845,z5,z6]),(0,[z7,z2,z4,z5,z6,z846]),(0,[z7,z847,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z848,z5])],[(0,[z7,z13,z4,z5,z6,z223]),(0,[z506,z41,z2,z4,z5,z23]),(0,[z7,z227,z2,z3,z19,z5])],[(0,[z2,z849,z3,z4,z5,z6]),(0,[z26,z2,z3,z4,z158,z6])],[(0,[z95,z2,z3,z126,z5,z6]),(0,[z7,z2,z13,z850,z5,z6]),(0,[z619,z2,z4,z279,z5,z6])],[(0,[z7,z2,z851,z4,z5,z6]),(0,[z87,z2,z13,z4,z5,z55]),(0,[z7,z2,z13,z379,z5,z6]),(0,[z7,z2,z3,z152,z274,z6]),(0,[z7,z18,z2,z3,z4,z286]),(0,[z7,z2,z275,z4,z5,z6])],[(0,[z7,z218,z2,z4,z107,z5]),(0,[z7,z2,z852,z4,z5,z6]),(0,[z415,z7,z4,z524,z5,z6])],[(0,[z7,z2,z234,z4,z5,z6]),(0,[z7,z2,z3,z4,z853,z6]),(0,[z7,z2,z3,z648,z5,z134]),(0,[z7,z2,z13,z4,z274,z6]),(0,[z7,z195,z2,z4,z11,z5]),(0,[z7,z2,z44,z4,z295,z5]),(0,[z854,z2,z3,z4,z5,z6])],[(0,[z409,z2,z116,z4,z5,z6]),(0,[z7,z855,z2,z4,z5,z297]),(0,[z7,z2,z856,z4,z5,z6]),(0,[z7,z857,z2,z4,z5,z6]),(0,[z7,z2,z858,z3,z5,z6])],[(0,[z7,z2,z13,z4,z71,z6]),(0,[z859,z2,z3,z4,z5,z6]),(0,[z7,z2,z4,z592,z47,z6]),(0,[z7,z2,z4,z860,z5,z6])],[(0,[z7,z2,z861,z4,z5,z6]),(0,[z7,z2,z3,z4,z862,z6]),(0,[z7,z2,z81,z4,z469,z6]),(0,[z7,z187,z170,z3,z4,z91]),(0,[z7,z2,z3,z4,z5,z863])],[(0,[z7,z2,z219,z4,z5,z6]),(0,[z7,z2,z4,z864,z5,z6]),(0,[z10,z2,z585,z4,z224,z6])],[(0,[z7,z420,z162,z2,z3,z6]),(0,[z7,z2,z3,z4,z711,z469])],[(0,[z7,z2,z13,z31,z4,z6]),(0,[z7,z2,z4,z761,z316,z6])],[(0,[z7,z2,z3,z865,z4,z5]),(0,[z7,z41,z532,z2,z4,z5]),(0,[z7,z2,z73,z210,z5,z6]),(0,[z7,z432,z2,z79,z4,z5]),(0,[z7,z635,z3,z4,z91,z6]),(0,[z7,z2,z4,z5,z229,z6]),(0,[z7,z2,z3,z45,z5,z380])],[(0,[z7,z2,z234,z4,z5,z346]),(0,[z7,z2,z866,z4,z5,z6]),(0,[z7,z2,z3,z4,z867,z6]),(0,[z7,z41,z2,z4,z5,z67]),(0,[z7,z2,z3,z45,z5,z134])],[(0,[z7,z855,z2,z4,z5,z6]),(0,[z10,z2,z3,z4,z868,z6]),(0,[z7,z2,z4,z5,z869,z6]),(0,[z7,z41,z151,z2,z379,z5]),(0,[z7,z2,z80,z4,z5,z182])]],
   [[(0,[z7,z41,z2,z4,z5,z583]),(0,[z0,z7,z2,z493,z4,z6]),(0,[z7,z2,z4,z11,z42,z6]),(0,[z7,z41,z2,z4,z5,z270]),(0,[z7,z2,z4,z5,z6,z870]),(0,[z7,z2,z13,z4,z316,z6]),(0,[z7,z2,z13,z4,z239,z6]),(0,[z7,z2,z5,z47,z6,z202]),(0,[z7,z2,z3,z5,z6,z202]),(0,[z7,z2,z871,z4,z5,z6]),(0,[z7,z18,z2,z3,z4,z99])],[(0,[z7,z2,z3,z4,z5,z872]),(0,[z7,z2,z549,z113,z4,z5]),(0,[z7,z2,z4,z5,z873,z6])],[(0,[z480,z7,z2,z13,z4,z6]),(0,[z7,z2,z3,z874,z5,z6]),(0,[z7,z420,z2,z3,z5,z6]),(0,[z7,z170,z2,z36,z3,z5])],[(0,[z7,z2,z234,z381,z5,z6]),(0,[z7,z875,z2,z3,z4,z6]),(0,[z7,z2,z876,z4,z5,z6]),(0,[z7,z2,z877,z4,z5,z6]),(0,[z7,z41,z151,z2,z4,z286])],[(0,[z7,z564,z3,z4,z91,z6]),(0,[z7,z2,z4,z878,z5,z6])],[(0,[z7,z2,z3,z4,z42,z521]),(0,[z7,z18,z2,z3,z4,z221]),(0,[z154,z7,z218,z2,z4,z5])],[(0,[z7,z2,z879,z4,z5,z6]),(1,[z2,z3,z4,z5,z880]),(0,[z62,z7,z3,z5,z477,z6]),(0,[z112,z512,z7,z2,z4,z5]),(0,[z112,z7,z2,z4,z5,z229])],[(0,[z7,z2,z3,z4,z5,z880]),(0,[z7,z14,z79,z4,z5,z6]),(0,[z7,z2,z3,z4,z881,z6]),(0,[z26,z2,z4,z11,z5,z6])],[(0,[z7,z2,z392,z13,z4,z6]),(0,[z7,z41,z2,z4,z5,z23]),(0,[z7,z2,z237,z4,z47,z6]),(0,[z7,z2,z3,z4,z882,z6]),(0,[z7,z2,z299,z93,z5,z6]),(0,[z7,z2,z883,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z884]),(0,[z7,z2,z885,z4,z5,z6]),(0,[z7,z2,z4,z30,z71,z6]),(0,[z7,z12,z195,z2,z3,z6])],[(0,[z7,z2,z3,z4,z5,z886]),(0,[z7,z2,z168,z4,z265,z6]),(0,[z7,z2,z36,z3,z66,z6]),(0,[z7,z151,z2,z4,z495,z5]),(0,[z7,z2,z4,z5,z147,z182])],[(0,[z7,z2,z142,z344,z4,z6]),(0,[z7,z2,z887,z4,z5,z6]),(0,[z7,z3,z5,z485,z6,z223]),(0,[z7,z888,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z297]),(0,[z7,z269,z168,z4,z5,z6]),(0,[z7,z2,z4,z169,z5,z270])],[(0,[z7,z2,z3,z4,z889,z6]),(0,[z7,z2,z3,z4,z5,z890]),(0,[z26,z2,z4,z5,z47,z6]),(0,[z7,z2,z4,z19,z5,z155]),(0,[z7,z2,z4,z11,z6,z104]),(0,[z7,z891,z2,z3,z4,z6]),(0,[z7,z195,z2,z3,z70,z5])],[(0,[z7,z2,z3,z4,z892,z6]),(0,[z7,z2,z3,z4,z893,z5])],[(0,[z96,z7,z17,z41,z2,z5]),(0,[z26,z2,z3,z4,z224,z6]),(0,[z7,z894,z2,z4,z5,z6]),(0,[z7,z2,z4,z592,z11,z6]),(0,[z7,z2,z4,z5,z6,z84])]],
   [[(0,[z7,z2,z895,z4,z5,z6]),(0,[z7,z2,z585,z211,z5,z6]),(0,[z7,z156,z168,z4,z5,z6]),(0,[z7,z2,z3,z4,z896,z6])],[(0,[z2,z3,z4,z5,z23,z880]),(0,[z26,z7,z2,z13,z4,z6]),(0,[z7,z2,z4,z30,z316,z6])],[(0,[z7,z2,z897,z4,z5,z6]),(0,[z7,z2,z898,z4,z5,z270])],[(0,[z7,z2,z3,z4,z5,z899]),(0,[z7,z900,z2,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z364,z5,z127]),(0,[z10,z2,z4,z11,z224,z6]),(0,[z7,z901,z2,z4,z5,z6])],[],[(0,[z1,z525,z2,z4,z5,z6]),(0,[z7,z156,z218,z168,z4,z5]),(0,[z7,z2,z755,z4,z5,z6]),(0,[z7,z2,z113,z379,z5,z6]),(0,[z7,z2,z13,z4,z592,z6]),(0,[z7,z2,z13,z4,z761,z6])],[(0,[z7,z2,z3,z902,z5,z6]),(0,[z7,z2,z903,z4,z5,z6]),(0,[z75,z2,z13,z4,z158,z6]),(0,[z86,z2,z4,z11,z5,z23]),(0,[z7,z41,z218,z2,z4,z5]),(0,[z225,z7,z41,z2,z4,z5]),(0,[z7,z41,z2,z36,z5,z6]),(0,[z7,z110,z3,z4,z91,z6]),(0,[z7,z2,z904,z4,z5,z6])],[(0,[z7,z905,z2,z4,z5,z6]),(0,[z7,z906,z2,z3,z4,z5]),(0,[z7,z41,z2,z4,z5,z317]),(0,[z7,z2,z80,z4,z71,z6]),(0,[z7,z2,z113,z4,z274,z6])],[(0,[z7,z2,z13,z3,z211,z6]),(0,[z10,z2,z3,z4,z224,z521]),(1,[z500,z7,z41,z4,z5]),(0,[z112,z7,z13,z4,z5,z24]),(0,[z7,z2,z3,z4,z5,z907])],[(0,[z7,z2,z4,z5,z908,z6]),(0,[z7,z420,z18,z2,z3,z5])],[(0,[z40,z54,z3,z4,z413,z6]),(0,[z7,z909,z2,z3,z4,z5]),(0,[z10,z7,z2,z13,z4,z521]),(0,[z7,z41,z4,z5,z6,z223])],[(0,[z7,z2,z3,z4,z5,z346]),(0,[z40,z54,z13,z4,z5,z6]),(0,[z7,z2,z910,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z281]),(0,[z7,z18,z2,z3,z211,z6]),(0,[z7,z2,z80,z31,z4,z6])],[(0,[z7,z911,z3,z4,z5,z6]),(0,[z7,z2,z13,z4,z599,z6]),(0,[z7,z420,z2,z3,z19,z5]),(0,[z86,z2,z4,z5,z47,z23]),(0,[z7,z518,z433,z4,z5,z6]),(0,[z7,z12,z2,z13,z4,z6]),(0,[z7,z2,z3,z4,z766,z60])],[(0,[z7,z2,z493,z3,z4,z6]),(0,[z7,z2,z301,z4,z339,z6]),(0,[z7,z2,z912,z4,z5,z6])],[(0,[z340,z2,z3,z126,z5,z6]),(0,[z7,z72,z2,z4,z5,z23]),(0,[z7,z2,z31,z4,z30,z6])]],
   [[(0,[z7,z218,z2,z116,z4,z5]),(0,[z2,z3,z4,z5,z913,z6]),(0,[z2,z13,z4,z117,z91,z6]),(0,[z7,z2,z4,z5,z914,z6]),(0,[z7,z2,z3,z45,z5,z915])],[(0,[z7,z2,z3,z381,z5,z6]),(0,[z500,z7,z3,z4,z5,z6]),(0,[z7,z2,z829,z541,z4,z6]),(0,[z7,z2,z3,z916,z5,z6]),(0,[z7,z151,z2,z4,z5,z229])],[(0,[z7,z2,z4,z5,z47,z281]),(0,[z7,z2,z4,z5,z917,z6]),(0,[z7,z2,z4,z918,z5,z6]),(0,[z7,z2,z4,z5,z47,z490])],[(0,[z7,z2,z3,z919,z5,z6]),(0,[z7,z2,z4,z11,z5,z317]),(0,[z500,z7,z228,z4,z5,z6]),(0,[z7,z2,z920,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z921])],[(0,[z7,z2,z3,z4,z922,z6]),(0,[z7,z420,z2,z3,z5,z32]),(0,[z7,z2,z923,z4,z5,z6]),(0,[z7,z2,z4,z141,z295,z5]),(0,[z7,z2,z4,z19,z47,z173])],[(0,[z75,z198,z2,z13,z4,z6]),(0,[z512,z7,z2,z4,z5,z55]),(0,[z7,z2,z13,z4,z337,z6]),(0,[z7,z121,z416,z4,z71,z6]),(0,[z7,z2,z4,z5,z924,z6]),(0,[z925,z2,z3,z4,z5,z6]),(0,[z7,z2,z100,z45,z4,z5])],[(0,[z7,z2,z3,z926,z5,z6]),(0,[z7,z2,z927,z4,z5,z6]),(0,[z0,z2,z4,z389,z5,z6]),(0,[z2,z3,z4,z5,z880,z55]),(0,[z928,z7,z2,z4,z5,z6])],[(0,[z7,z2,z3,z4,z868,z6]),(0,[z7,z2,z929,z4,z5,z6]),(0,[z7,z2,z4,z930,z5,z6]),(0,[z7,z931,z3,z4,z5,z6])],[(0,[z7,z2,z932,z4,z5,z6]),(0,[z7,z228,z2,z5,z485,z6]),(0,[z2,z4,z11,z5,z117,z6]),(0,[z7,z151,z3,z555,z4,z5]),(0,[z7,z2,z4,z896,z47,z6]),(0,[z7,z933,z2,z4,z5,z6]),(0,[z7,z934,z2,z4,z5,z6])],[(0,[z7,z2,z4,z5,z47,z317]),(0,[z7,z2,z275,z31,z70,z6])],[(0,[z7,z2,z935,z4,z5,z6]),(0,[z7,z2,z4,z5,z47,z277]),(0,[z7,z2,z4,z936,z91,z6])],[(0,[z7,z2,z3,z152,z286,z6]),(0,[z7,z41,z2,z4,z5,z190]),(0,[z7,z2,z4,z6,z329,z300])],[(0,[z7,z2,z937,z4,z5,z6])],[(0,[z7,z2,z4,z5,z6,z938]),(0,[z7,z939,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z940]),(0,[z75,z10,z2,z13,z4,z6]),(1,[z26,z2,z13,z4,z6]),(0,[z7,z2,z56,z352,z5,z6]),(0,[z7,z2,z4,z11,z5,z941])],[(0,[z7,z41,z2,z4,z5,z521]),(0,[z112,z7,z41,z38,z4,z5]),(0,[z7,z41,z2,z4,z5,z155]),(0,[z7,z2,z3,z762,z66,z6])],[(0,[z7,z41,z2,z4,z5,z596]),(0,[z7,z2,z3,z4,z942,z6]),(0,[z7,z2,z3,z4,z5,z943]),(0,[z7,z2,z4,z495,z173,z6])]],
   [[(0,[z7,z2,z3,z4,z5,z139]),(0,[z7,z944,z2,z4,z5,z6])],[(0,[z928,z7,z162,z2,z4,z6]),(0,[z9,z2,z3,z4,z5,z23]),(0,[z7,z432,z2,z13,z4,z5]),(0,[z7,z2,z4,z5,z6,z945]),(0,[z7,z2,z946,z4,z5,z6])],[(0,[z7,z12,z2,z4,z155,z6]),(0,[z7,z17,z2,z3,z5,z32])],[(0,[z96,z2,z541,z143,z5,z6]),(0,[z7,z2,z4,z5,z947,z521]),(0,[z7,z41,z2,z4,z5,z226]),(1,[z7,z2,z3,z762,z6])],[(0,[z7,z2,z3,z4,z948,z6]),(0,[z949,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z413,z74]),(0,[z7,z2,z3,z950,z5,z6]),(0,[z7,z2,z3,z4,z5,z951]),(0,[z7,z2,z4,z11,z339,z6]),(0,[z7,z195,z2,z3,z4,z71])],[(0,[z7,z2,z13,z4,z5,z74]),(0,[z7,z2,z3,z4,z5,z952]),(0,[z7,z953,z2,z4,z5,z6]),(0,[z7,z41,z328,z2,z4,z5]),(0,[z7,z12,z195,z2,z3,z4])],[(0,[z7,z2,z3,z4,z5,z954]),(0,[z7,z41,z2,z662,z4,z5]),(0,[z512,z7,z12,z2,z4,z6]),(0,[z7,z2,z955,z4,z5,z6])],[(0,[z40,z41,z54,z4,z5,z6]),(0,[z7,z2,z956,z3,z5,z6]),(0,[z7,z41,z2,z115,z4,z6]),(0,[z7,z2,z3,z673,z5,z134]),(0,[z7,z2,z3,z4,z6,z300])],[(0,[z7,z2,z549,z4,z5,z47]),(0,[z7,z2,z3,z4,z957,z6]),(0,[z7,z2,z958,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z182])],[(0,[z7,z2,z13,z211,z4,z6])],[(0,[z7,z2,z4,z959,z5,z6]),(0,[z7,z222,z2,z3,z4,z55]),(0,[z7,z2,z3,z549,z4,z5]),(0,[z7,z2,z13,z4,z169,z6]),(0,[z7,z2,z3,z4,z6,z766])],[(0,[z7,z2,z3,z960,z5,z6]),(0,[z7,z961,z3,z4,z5,z6]),(0,[z87,z420,z2,z3,z5,z55]),(0,[z500,z7,z3,z4,z19,z5]),(0,[z7,z2,z13,z4,z625,z6])],[(0,[z7,z41,z2,z4,z469,z6]),(0,[z7,z2,z13,z4,z270,z91]),(0,[z7,z2,z4,z5,z962,z6])],[(0,[z7,z2,z4,z5,z6,z963]),(0,[z7,z2,z4,z5,z6,z964]),(0,[z7,z269,z4,z5,z52,z6]),(0,[z7,z2,z965,z4,z5,z6])],[(1,[z7,z420,z41,z2,z5]),(0,[z7,z2,z4,z592,z239,z6])]],
   [[(0,[z7,z2,z234,z4,z367,z6]),(0,[z7,z2,z966,z4,z5,z6]),(0,[z75,z2,z4,z158,z47,z6]),(0,[z470,z7,z2,z5,z6,z254])],[(0,[z7,z3,z4,z5,z967,z6]),(0,[z7,z2,z4,z968,z5,z6]),(0,[z7,z2,z969,z4,z5,z6])],[(0,[z7,z2,z13,z4,z189,z6]),(0,[z7,z2,z73,z93,z5,z6]),(0,[z970,z41,z2,z4,z5,z6]),(0,[z7,z195,z2,z4,z5,z147]),(0,[z7,z2,z4,z19,z20,z173])],[(0,[z7,z2,z3,z4,z6,z971]),(0,[z7,z2,z3,z4,z5,z972]),(0,[z7,z2,z3,z4,z5,z973]),(0,[z7,z4,z5,z47,z6,z223]),(0,[z7,z2,z237,z168,z4,z6]),(0,[z7,z2,z4,z274,z47,z6]),(0,[z7,z2,z3,z4,z974,z6])],[(0,[z7,z975,z2,z4,z5,z6]),(0,[z7,z2,z45,z4,z756,z5])],[(0,[z7,z2,z976,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z977]),(0,[z7,z2,z978,z4,z5,z6]),(0,[z7,z2,z3,z4,z762,z6])],[(0,[z7,z2,z3,z4,z979,z6])],[(0,[z7,z2,z980,z4,z5,z6]),(0,[z75,z512,z7,z2,z4,z6]),(0,[z7,z2,z169,z352,z5,z6])],[(0,[z7,z2,z3,z364,z5,z6]),(0,[z7,z2,z3,z4,z5,z981]),(0,[z7,z2,z13,z4,z698,z6]),(0,[z7,z841,z3,z4,z5,z6])],[(0,[z2,z3,z982,z4,z5,z6]),(0,[z7,z2,z114,z141,z107,z5]),(0,[z7,z2,z983,z4,z6,z300])],[(0,[z7,z121,z4,z11,z71,z6])],[(0,[z7,z2,z3,z4,z5,z984]),(0,[z7,z41,z2,z4,z5,z322]),(0,[z7,z2,z257,z4,z286,z6]),(0,[z7,z2,z4,z5,z6,z985])],[(0,[z7,z2,z4,z986,z5,z6]),(0,[z7,z41,z2,z4,z5,z69]),(0,[z7,z2,z3,z4,z6,z987])],[(0,[z7,z2,z3,z850,z5,z6]),(0,[z7,z2,z3,z4,z5,z988]),(0,[z7,z933,z195,z2,z4,z5])],[(0,[z7,z2,z344,z4,z5,z127]),(0,[z87,z2,z3,z4,z5,z55]),(0,[z7,z2,z4,z11,z5,z270]),(0,[z7,z2,z258,z4,z5,z155])],[(0,[z7,z2,z745,z4,z42,z6]),(0,[z7,z2,z989,z4,z469,z6]),(0,[z7,z63,z13,z175,z5,z6]),(0,[z7,z2,z113,z4,z286,z6]),(0,[z7,z2,z4,z5,z6,z800])]],
   [[(0,[z7,z2,z13,z4,z21,z6]),(0,[z7,z2,z990,z4,z5,z6]),(0,[z7,z151,z4,z5,z47,z188]),(0,[z7,z991,z2,z13,z4,z5])],[(0,[z7,z2,z4,z992,z5,z6]),(0,[z26,z2,z13,z3,z4,z6]),(0,[z7,z2,z993,z4,z5,z6]),(1,[z7,z41,z2,z152,z5]),(0,[z7,z994,z2,z4,z5,z6]),(0,[z7,z12,z2,z66,z47,z6])],[(0,[z1,z2,z115,z116,z4,z6]),(0,[z7,z2,z4,z995,z5,z6]),(0,[z7,z195,z2,z80,z4,z5])],[(0,[z7,z2,z13,z4,z474,z6]),(0,[z7,z41,z2,z4,z5,z624]),(0,[z62,z7,z13,z160,z5,z6]),(0,[z7,z12,z2,z13,z31,z6]),(0,[z7,z12,z2,z3,z99,z6])],[(0,[z7,z2,z13,z353,z4,z6])],[(0,[z2,z3,z749,z143,z5,z6]),(0,[z7,z2,z472,z4,z5,z23]),(0,[z26,z2,z3,z352,z5,z6])],[(0,[z7,z2,z4,z5,z996,z6]),(0,[z340,z7,z2,z13,z4,z6]),(0,[z7,z400,z41,z2,z4,z5]),(0,[z7,z194,z2,z4,z6,z104])],[],[(0,[z40,z54,z234,z4,z5,z6]),(0,[z7,z41,z2,z493,z4,z6]),(0,[z7,z2,z997,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z998]),(0,[z7,z187,z3,z4,z999,z6]),(0,[z7,z2,z4,z495,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1000]),(0,[z7,z2,z1001,z3,z4,z6]),(0,[z7,z2,z3,z4,z5,z1002]),(0,[z7,z14,z4,z524,z5,z6])],[(0,[z26,z2,z13,z4,z5,z6])],[(0,[z7,z2,z13,z4,z608,z6]),(0,[z7,z2,z1003,z4,z5,z6]),(0,[z7,z2,z3,z4,z1004,z6])],[(0,[z7,z2,z13,z352,z91,z6])],[(0,[z7,z2,z4,z1005,z5,z6]),(0,[z7,z1006,z2,z3,z5,z6]),(0,[z7,z2,z13,z649,z4,z6]),(0,[z7,z2,z4,z1007,z5,z6]),(0,[z7,z187,z3,z4,z91,z6])],[(0,[z7,z2,z3,z4,z367,z6]),(0,[z7,z162,z41,z2,z4,z55]),(0,[z7,z41,z2,z648,z4,z5]),(0,[z7,z2,z1008,z4,z5,z6]),(0,[z7,z2,z114,z237,z4,z6])],[(0,[z500,z7,z41,z2,z4,z5]),(0,[z7,z41,z63,z175,z5,z6])]],
   [[(0,[z7,z2,z3,z4,z19,z173])],[(0,[z78,z198,z4,z11,z5,z6]),(0,[z1009,z2,z3,z4,z5,z6])],[(0,[z7,z699,z2,z13,z4,z6]),(0,[z7,z2,z585,z4,z5,z521]),(0,[z7,z2,z4,z265,z47,z6]),(0,[z7,z2,z3,z4,z5,z1010]),(0,[z7,z2,z1011,z4,z5,z6]),(0,[z7,z222,z2,z100,z4,z6])],[(0,[z7,z2,z4,z5,z6,z1012])],[],[(0,[z7,z2,z3,z4,z1013,z6]),(0,[z7,z2,z3,z4,z1014,z6]),(0,[z7,z2,z1015,z4,z5,z6]),(1,[z7,z2,z36,z13,z6]),(0,[z7,z2,z4,z5,z6,z1016]),(0,[z7,z2,z3,z5,z134,z67])],[(0,[z7,z2,z3,z4,z367,z346]),(0,[z95,z2,z126,z11,z5,z6]),(0,[z7,z2,z211,z11,z5,z6]),(0,[z7,z1017,z2,z4,z5,z6]),(0,[z7,z2,z4,z1018,z339,z6]),(0,[z7,z2,z13,z4,z129,z6]),(0,[z7,z41,z2,z45,z4,z5]),(0,[z7,z2,z4,z5,z6,z1019])],[(0,[z78,z198,z4,z5,z47,z6]),(0,[z7,z1020,z2,z4,z5,z6]),(0,[z10,z2,z13,z4,z224,z6]),(0,[z7,z2,z4,z91,z155,z6]),(1,[z7,z2,z4,z761,z6]),(0,[z7,z2,z5,z6,z84,z202])],[(0,[z7,z420,z2,z5,z69,z6]),(1,[z7,z3,z721,z5,z6]),(0,[z411,z7,z2,z5,z259,z6]),(0,[z7,z2,z983,z4,z5,z6])],[(0,[z7,z2,z493,z4,z47,z6]),(1,[z2,z3,z4,z868,z6]),(0,[z7,z1021,z2,z4,z5,z6]),(0,[z10,z7,z2,z13,z364,z6]),(0,[z1022,z2,z3,z4,z5,z6]),(0,[z512,z7,z2,z4,z495,z6]),(0,[z7,z12,z2,z3,z584,z6])],[(0,[z86,z2,z13,z4,z5,z23]),(0,[z7,z2,z13,z4,z265,z6]),(0,[z7,z41,z692,z2,z4,z5]),(0,[z7,z1023,z2,z4,z5,z6])],[(0,[z7,z2,z3,z381,z367,z6]),(0,[z7,z2,z13,z4,z145,z6]),(0,[z7,z41,z2,z540,z4,z5])],[(0,[z7,z2,z234,z359,z5,z6]),(0,[z7,z2,z3,z381,z5,z346]),(0,[z95,z2,z126,z5,z47,z6]),(0,[z7,z2,z211,z5,z47,z6]),(0,[z7,z2,z3,z4,z1024,z6]),(0,[z26,z2,z36,z3,z5,z6])],[(0,[z7,z2,z3,z4,z173,z362])],[(0,[z7,z2,z3,z4,z5,z1025]),(0,[z7,z262,z168,z4,z5,z6]),(0,[z7,z2,z1026,z4,z5,z6]),(0,[z7,z2,z3,z4,z19,z574])],[(0,[z7,z2,z1027,z4,z5,z6]),(0,[z7,z2,z13,z4,z5,z281]),(0,[z1028,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1029])]],
   [[(0,[z7,z2,z541,z4,z5,z317]),(0,[z7,z2,z1030,z3,z4,z6]),(0,[z7,z13,z65,z4,z71,z6]),(0,[z7,z2,z13,z4,z286,z6])],[(0,[z75,z2,z3,z4,z158,z6]),(0,[z7,z2,z4,z5,z998,z6]),(0,[z2,z56,z4,z5,z117,z6])],[(0,[z7,z2,z234,z4,z5,z74]),(0,[z7,z2,z4,z5,z6,z391]),(0,[z7,z14,z79,z4,z337,z6]),(0,[z7,z2,z3,z5,z134,z915])],[(0,[z7,z2,z1031,z3,z4,z6]),(0,[z7,z41,z2,z4,z42,z55]),(0,[z7,z63,z175,z11,z5,z6]),(0,[z112,z7,z3,z4,z5,z24]),(0,[z112,z7,z72,z2,z4,z5]),(0,[z7,z3,z4,z5,z6,z804]),(0,[z7,z18,z2,z3,z582,z4]),(0,[z7,z2,z533,z31,z4,z6])],[(0,[z7,z2,z1032,z4,z5,z6]),(0,[z0,z2,z125,z4,z5,z6]),(0,[z7,z2,z301,z4,z469,z6]),(0,[z7,z432,z2,z3,z4,z592]),(0,[z7,z2,z3,z4,z592,z141]),(0,[z7,z2,z533,z4,z5,z6])],[(0,[z7,z2,z1033,z4,z5,z6]),(0,[z7,z372,z3,z4,z71,z6])],[(0,[z40,z54,z3,z4,z5,z6]),(0,[z500,z7,z41,z4,z5,z6]),(0,[z7,z2,z1034,z4,z5,z6]),(0,[z452,z7,z41,z2,z4,z5])],[(0,[z95,z2,z3,z749,z5,z6]),(0,[z10,z7,z2,z1035,z4,z6]),(0,[z7,z2,z4,z1036,z5,z6]),(0,[z7,z41,z2,z352,z5,z6]),(1,[z7,z2,z4,z5,z800])],[(0,[z7,z1037,z2,z3,z4,z6]),(0,[z7,z2,z1038,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1039]),(0,[z7,z2,z3,z4,z1040,z6]),(0,[z7,z2,z115,z344,z4,z6]),(0,[z96,z2,z219,z143,z5,z6]),(0,[z7,z63,z175,z5,z47,z6]),(0,[z7,z170,z2,z13,z4,z91]),(0,[z512,z7,z2,z4,z5,z155]),(0,[z51,z2,z4,z5,z249,z6]),(0,[z7,z2,z1041,z4,z5,z6])],[(0,[z7,z41,z2,z152,z5,z6])],[(0,[z7,z2,z1042,z4,z5,z6]),(0,[z7,z41,z2,z4,z413,z6]),(0,[z7,z2,z4,z413,z47,z6]),(0,[z2,z36,z3,z5,z117,z6]),(0,[z7,z2,z4,z1043,z5,z6])],[(0,[z96,z2,z13,z143,z5,z6]),(0,[z7,z2,z4,z11,z5,z521]),(0,[z7,z2,z44,z113,z4,z5]),(0,[z7,z18,z2,z3,z4,z60])],[(0,[z7,z2,z4,z807,z5,z6]),(0,[z7,z2,z1044,z3,z5,z6]),(0,[z7,z2,z1045,z4,z5,z6]),(0,[z7,z2,z13,z211,z5,z6]),(0,[z7,z41,z2,z5,z485,z6]),(0,[z7,z162,z2,z4,z69,z6]),(0,[z7,z2,z3,z4,z5,z804]),(0,[z7,z2,z533,z4,z19,z173])],[(0,[z40,z54,z3,z4,z5,z346]),(0,[z7,z162,z2,z13,z4,z6]),(0,[z7,z121,z3,z4,z999,z6]),(0,[z512,z7,z2,z4,z5,z226])],[(0,[z7,z2,z3,z4,z5,z1046]),(0,[z7,z218,z2,z125,z4,z5]),(0,[z7,z2,z3,z5,z134,z317]),(0,[z7,z2,z1047,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z247]),(0,[z7,z420,z228,z2,z5,z6]),(0,[z7,z2,z3,z4,z337,z6])]],
   [[(0,[z7,z2,z493,z4,z11,z6]),(0,[z7,z2,z13,z4,z6,z221]),(0,[z7,z3,z755,z4,z5,z6]),(0,[z7,z2,z13,z4,z251,z6]),(0,[z112,z7,z101,z3,z4,z5]),(0,[z7,z432,z2,z3,z4,z5]),(0,[z7,z2,z612,z13,z4,z6])],[(0,[z7,z2,z565,z4,z5,z6]),(0,[z7,z420,z2,z44,z3,z5]),(0,[z470,z7,z41,z2,z4,z5])],[(0,[z7,z2,z4,z5,z47,z521]),(0,[z7,z2,z3,z1048,z5,z6])],[(0,[z7,z2,z237,z116,z4,z6]),(0,[z7,z2,z4,z295,z5,z6]),(0,[z7,z2,z4,z5,z6,z1049])],[(0,[z7,z2,z3,z1050,z5,z6]),(0,[z7,z2,z114,z107,z5,z6]),(0,[z7,z18,z2,z4,z47,z60])],[(0,[z7,z2,z4,z5,z1051,z127]),(0,[z7,z1052,z2,z4,z5,z6]),(0,[z7,z2,z36,z169,z5,z6]),(0,[z7,z2,z4,z5,z6,z1053]),(0,[z7,z41,z2,z4,z5,z374]),(0,[z7,z2,z13,z4,z682,z6]),(0,[z7,z17,z2,z3,z213,z5]),(0,[z7,z1054,z2,z3,z4,z6])],[(0,[z7,z2,z4,z1055,z5,z6]),(0,[z7,z156,z218,z2,z4,z5]),(0,[z7,z2,z416,z4,z91,z6]),(0,[z7,z41,z2,z4,z5,z302])],[(0,[z7,z2,z3,z4,z5,z1056]),(0,[z154,z7,z41,z2,z4,z5]),(0,[z747,z7,z41,z2,z4,z6]),(0,[z7,z2,z4,z47,z6,z708]),(0,[z7,z2,z3,z31,z762,z6])],[(0,[z7,z156,z65,z4,z5,z6]),(0,[z7,z170,z2,z56,z4,z5]),(0,[z7,z121,z4,z71,z47,z6]),(0,[z7,z2,z1057,z4,z5,z6])],[(0,[z7,z12,z2,z13,z501,z6])],[(0,[z7,z2,z3,z359,z5,z6]),(0,[z40,z75,z2,z13,z4,z6]),(0,[z7,z2,z4,z1058,z5,z6]),(0,[z7,z2,z264,z4,z11,z6]),(0,[z7,z2,z549,z4,z11,z5]),(0,[z7,z2,z4,z5,z6,z1059]),(0,[z7,z518,z13,z4,z71,z6]),(0,[z7,z837,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z1060,z6]),(0,[z7,z2,z4,z11,z469,z6]),(0,[z7,z3,z4,z999,z91,z6]),(0,[z7,z17,z12,z2,z13,z6]),(0,[z7,z2,z4,z1061,z5,z6])],[(0,[z7,z17,z41,z2,z175,z5]),(0,[z7,z2,z4,z5,z1062,z6]),(0,[z7,z2,z3,z31,z70,z6])],[(0,[z10,z2,z3,z4,z224,z127]),(0,[z7,z2,z4,z5,z1063,z6]),(0,[z7,z222,z41,z2,z4,z6])],[(0,[z7,z2,z3,z4,z1064,z6]),(0,[z7,z2,z1065,z4,z5,z6]),(0,[z2,z3,z352,z5,z117,z6])],[(0,[z7,z2,z4,z5,z69,z6]),(0,[z7,z2,z3,z4,z5,z1066]),(0,[z7,z2,z1067,z4,z5,z6]),(0,[z7,z12,z2,z4,z30,z6])]],
   [[(0,[z7,z2,z3,z4,z5,z74]),(0,[z0,z2,z125,z4,z5,z139]),(0,[z75,z7,z2,z13,z4,z6]),(0,[z112,z7,z41,z101,z4,z5]),(0,[z7,z12,z2,z13,z134,z6])],[(0,[z7,z2,z3,z359,z367,z6]),(0,[z7,z2,z3,z379,z5,z6]),(0,[z7,z2,z4,z1068,z5,z6]),(0,[z7,z432,z2,z4,z5,z47])],[(0,[z7,z2,z3,z4,z1069,z6]),(0,[z7,z2,z3,z359,z5,z346]),(0,[z7,z2,z1070,z4,z5,z6]),(0,[z7,z2,z4,z19,z173,z345])],[(0,[z7,z2,z13,z4,z285,z6]),(0,[z7,z2,z3,z4,z274,z6]),(0,[z7,z72,z151,z2,z4,z5])],[(0,[z706,z7,z2,z13,z4,z6]),(0,[z7,z2,z1071,z4,z5,z6]),(0,[z2,z3,z4,z5,z270,z117]),(0,[z1072,z7,z2,z13,z4,z5]),(0,[z7,z12,z195,z2,z3,z66])],[],[(0,[z7,z2,z4,z361,z5,z6]),(0,[z7,z2,z13,z4,z42,z6]),(0,[z512,z7,z2,z4,z5,z23]),(0,[z7,z2,z3,z4,z1073,z6])],[(0,[z7,z2,z3,z4,z367,z74]),(0,[z26,z18,z2,z3,z4,z6])],[(0,[z7,z2,z4,z5,z1074,z6]),(0,[z7,z17,z2,z5,z329,z32])],[(0,[z7,z2,z1075,z4,z5,z6]),(0,[z7,z2,z3,z4,z1076,z6]),(0,[z1,z2,z751,z4,z5,z6]),(0,[z87,z3,z4,z5,z223,z55]),(0,[z7,z2,z4,z1077,z5,z6])],[(0,[z78,z3,z4,z5,z6,z29]),(0,[z7,z2,z751,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z838]),(0,[z2,z3,z4,z5,z1078,z6]),(0,[z7,z2,z4,z979,z47,z6])],[(0,[z2,z3,z4,z5,z868,z6]),(0,[z7,z2,z3,z4,z1079,z6]),(0,[z7,z18,z2,z4,z11,z60]),(1,[z7,z12,z195,z2,z3]),(0,[z7,z2,z4,z6,z300,z1080])],[(0,[z7,z2,z1081,z3,z4,z6]),(0,[z500,z7,z4,z5,z69,z6]),(0,[z7,z2,z4,z5,z1082,z6]),(0,[z7,z2,z3,z352,z5,z270])],[(0,[z7,z2,z3,z381,z5,z74]),(0,[z500,z7,z3,z4,z5,z74]),(0,[z7,z2,z1083,z4,z5,z6]),(0,[z7,z121,z13,z4,z71,z6])],[(0,[z7,z2,z1084,z4,z5,z6]),(0,[z7,z12,z2,z13,z66,z6])],[(0,[z7,z3,z4,z5,z6,z1085]),(0,[z7,z2,z3,z4,z1086,z6]),(0,[z7,z12,z2,z13,z93,z6]),(0,[z7,z991,z2,z3,z4,z5])]],
   [[(0,[z7,z2,z359,z11,z5,z6]),(0,[z7,z41,z2,z673,z4,z5])],[(0,[z7,z2,z4,z367,z47,z6]),(0,[z7,z2,z13,z4,z5,z270]),(0,[z7,z2,z1087,z4,z5,z6])],[(0,[z2,z3,z4,z224,z367,z6]),(0,[z7,z41,z2,z4,z5,z127]),(0,[z7,z2,z44,z4,z5,z800]),(0,[z7,z2,z4,z5,z1088,z6])],[(0,[z7,z2,z4,z1089,z5,z6]),(0,[z198,z849,z3,z4,z5,z6]),(0,[z7,z2,z3,z5,z6,z1090]),(0,[z7,z2,z3,z211,z5,z127]),(0,[z7,z17,z2,z3,z300,z32])],[(0,[z7,z709,z2,z4,z5,z6])],[(0,[z75,z7,z2,z4,z155,z6])],[(0,[z7,z2,z359,z5,z47,z6]),(0,[z7,z2,z4,z1091,z5,z6]),(0,[z7,z41,z2,z4,z141,z5]),(0,[z7,z2,z1092,z4,z5,z6])],[(0,[z7,z1093,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z1094,z6]),(0,[z7,z195,z41,z2,z4,z5])],[(0,[z7,z2,z3,z4,z5,z1095]),(0,[z512,z7,z2,z4,z91,z6])],[(0,[z7,z2,z3,z4,z1096,z6]),(0,[z7,z63,z3,z175,z5,z6])],[(0,[z7,z2,z179,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z395])],[(0,[z7,z2,z852,z4,z286,z6]),(0,[z7,z41,z2,z237,z4,z6])],[(0,[z7,z222,z2,z3,z4,z23]),(0,[z7,z2,z1097,z4,z5,z6]),(0,[z7,z2,z3,z4,z1098,z6])],[(0,[z7,z2,z3,z1099,z5,z6]),(0,[z7,z2,z1100,z4,z5,z6]),(0,[z62,z7,z3,z160,z5,z6])],[(0,[z7,z2,z3,z211,z173,z6]),(0,[z2,z3,z4,z224,z868,z6]),(0,[z7,z2,z1101,z4,z5,z6]),(0,[z7,z41,z2,z813,z4,z5]),(0,[z7,z200,z2,z501,z5,z6]),(0,[z7,z2,z3,z4,z1102,z6])],[(0,[z7,z2,z4,z5,z1103,z6]),(0,[z7,z2,z3,z4,z1104,z6]),(0,[z7,z2,z3,z4,z5,z1105])]],
   [[(0,[z500,z7,z44,z3,z4,z5]),(0,[z7,z2,z13,z4,z357,z6])],[(0,[z7,z1106,z2,z3,z4,z5]),(0,[z7,z2,z4,z1107,z5,z6]),(0,[z7,z41,z2,z842,z5,z6])],[(0,[z7,z2,z3,z1108,z5,z6]),(0,[z7,z63,z3,z721,z5,z6]),(0,[z7,z187,z41,z4,z91,z6]),(0,[z7,z2,z533,z4,z71,z6]),(0,[z7,z601,z4,z251,z5,z6]),(0,[z7,z730,z222,z2,z4,z6]),(0,[z7,z2,z4,z5,z6,z1080])],[(0,[z7,z1109,z2,z3,z5,z6]),(0,[z7,z2,z1110,z4,z5,z6]),(0,[z7,z2,z36,z3,z5,z270]),(0,[z7,z2,z3,z4,z592,z6]),(0,[z7,z2,z3,z4,z761,z6]),(0,[z506,z502,z2,z4,z5,z6]),(0,[z7,z2,z472,z45,z4,z5]),(0,[z7,z2,z1111,z4,z5,z6])],[(0,[z7,z2,z44,z4,z5,z47]),(0,[z7,z2,z4,z5,z6,z1112])],[(0,[z95,z41,z2,z126,z5,z6]),(0,[z7,z2,z3,z4,z1113,z6]),(0,[z7,z3,z4,z5,z804,z24])],[(0,[z7,z2,z219,z4,z5,z317]),(0,[z7,z2,z3,z70,z469,z6]),(0,[z7,z2,z3,z1114,z5,z6])],[(0,[z7,z14,z79,z4,z265,z6])],[(0,[z7,z2,z3,z4,z1115,z6]),(0,[z7,z2,z11,z352,z5,z6]),(0,[z7,z1116,z2,z4,z5,z6]),(0,[z7,z2,z1117,z4,z5,z6])],[(0,[z7,z2,z3,z4,z6,z1118]),(0,[z7,z2,z13,z4,z5,z317]),(0,[z7,z2,z4,z5,z1051,z6]),(0,[z7,z41,z2,z611,z4,z5]),(0,[z7,z2,z100,z4,z6,z300])],[(0,[z7,z2,z4,z5,z1119,z6]),(0,[z7,z2,z717,z4,z339,z6]),(0,[z859,z41,z2,z4,z5,z6])],[(1,[z849,z3,z4,z5,z6]),(0,[z7,z2,z1120,z4,z5,z6]),(0,[z7,z2,z4,z1121,z5,z6])],[(0,[z7,z2,z3,z1122,z5,z6]),(0,[z7,z849,z3,z4,z5,z6]),(0,[z7,z218,z2,z73,z4,z5]),(0,[z7,z3,z721,z175,z5,z6]),(0,[z7,z2,z192,z5,z259,z6])],[(0,[z7,z2,z4,z5,z249,z139])],[(0,[z7,z2,z261,z4,z413,z6]),(0,[z7,z2,z11,z5,z485,z6]),(0,[z7,z2,z4,z5,z229,z55]),(0,[z7,z2,z1123,z3,z5,z6]),(0,[z7,z1124,z2,z4,z5,z6])],[(0,[z7,z2,z3,z1125,z5,z6]),(0,[z7,z2,z565,z4,z71,z6]),(0,[z7,z41,z151,z2,z4,z5]),(0,[z7,z2,z13,z4,z495,z6])]],
   [[(0,[z40,z54,z3,z4,z367,z6]),(0,[z7,z2,z3,z414,z70,z6]),(0,[z7,z2,z1126,z4,z5,z6]),(0,[z7,z18,z2,z3,z4,z669]),(0,[z7,z41,z2,z45,z5,z134])],[(0,[z7,z2,z3,z1127,z4,z5]),(0,[z7,z162,z3,z4,z6,z223]),(0,[z2,z3,z4,z5,z6,z1128]),(0,[z7,z2,z36,z13,z91,z6])],[(0,[z7,z2,z4,z5,z1119,z346]),(0,[z7,z1129,z2,z4,z5,z6]),(0,[z119,z7,z2,z13,z4,z6]),(0,[z7,z728,z2,z4,z5,z521]),(0,[z7,z41,z2,z5,z6,z202]),(0,[z7,z12,z195,z2,z3,z5])],[(0,[z7,z2,z3,z4,z1130,z6]),(0,[z7,z2,z3,z359,z5,z74]),(0,[z7,z2,z1131,z4,z5,z6]),(0,[z7,z17,z2,z3,z5,z487]),(0,[z2,z3,z4,z5,z6,z1132]),(0,[z7,z2,z1133,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z800])],[(0,[z7,z2,z3,z4,z5,z1134]),(0,[z7,z2,z3,z4,z5,z1135]),(0,[z7,z228,z2,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z569]),(0,[z7,z535,z3,z4,z71,z6]),(0,[z86,z2,z3,z4,z5,z23]),(0,[z7,z2,z3,z4,z265,z6]),(0,[z7,z41,z2,z4,z5,z59]),(0,[z7,z2,z1136,z4,z5,z6])],[(0,[z7,z2,z344,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z1137]),(0,[z7,z41,z2,z4,z5,z460]),(0,[z7,z41,z2,z4,z5,z371])],[(0,[z40,z54,z3,z381,z5,z6]),(0,[z7,z2,z5,z69,z485,z6]),(0,[z7,z2,z3,z4,z1138,z6]),(0,[z7,z2,z3,z4,z1139,z6]),(0,[z7,z17,z2,z3,z584,z5])],[(0,[z7,z2,z1140,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1141]),(0,[z75,z398,z2,z13,z4,z6]),(0,[z7,z2,z4,z834,z5,z6]),(0,[z7,z170,z2,z13,z4,z5]),(0,[z7,z2,z36,z11,z5,z6])],[(0,[z7,z2,z1142,z4,z5,z6]),(0,[z7,z218,z2,z13,z4,z5]),(0,[z7,z1143,z2,z3,z4,z6]),(0,[z7,z432,z2,z114,z4,z5])],[(0,[z7,z2,z4,z11,z413,z6]),(0,[z7,z2,z3,z4,z5,z281]),(0,[z350,z7,z41,z2,z4,z5]),(0,[z7,z18,z2,z3,z4,z521]),(0,[z87,z2,z4,z5,z69,z55]),(0,[z7,z2,z4,z469,z47,z6]),(0,[z7,z2,z1144,z4,z5,z6]),(0,[z7,z121,z149,z4,z71,z6])],[(0,[z7,z2,z1145,z3,z4,z6]),(0,[z2,z751,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z286,z6])],[(0,[z7,z2,z1146,z4,z5,z6]),(0,[z7,z2,z13,z4,z339,z6]),(0,[z7,z2,z13,z4,z238,z6])],[(0,[z7,z2,z3,z1147,z5,z6]),(0,[z7,z41,z515,z2,z4,z5]),(0,[z7,z156,z755,z4,z5,z6])],[(0,[z276,z7,z41,z2,z4,z5]),(0,[z95,z7,z17,z41,z2,z5]),(0,[z1148,z2,z3,z4,z5,z6]),(0,[z7,z2,z36,z5,z47,z6]),(0,[z7,z2,z3,z379,z274,z6]),(0,[z7,z2,z4,z1068,z274,z6]),(0,[z7,z2,z4,z19,z5,z229])],[(0,[z96,z2,z3,z143,z5,z297]),(0,[z7,z41,z2,z4,z5,z297]),(0,[z2,z1149,z3,z4,z5,z6]),(0,[z26,z2,z3,z4,z173,z6])],[(0,[z634,z7,z2,z13,z4,z6]),(0,[z7,z2,z13,z4,z5,z521]),(0,[z7,z2,z56,z4,z5,z6]),(1,[z7,z3,z4,z999,z6]),(0,[z7,z2,z4,z1150,z5,z6])]],
   [[(0,[z7,z2,z1151,z3,z4,z6]),(0,[z7,z2,z3,z4,z5,z921])],[(0,[z7,z2,z4,z1152,z5,z6]),(0,[z212,z7,z2,z13,z4,z6])],[(0,[z7,z2,z4,z5,z1153,z6]),(0,[z75,z7,z2,z565,z4,z6]),(0,[z10,z7,z2,z13,z4,z127]),(0,[z10,z2,z4,z224,z47,z6]),(0,[z320,z2,z3,z4,z224,z6]),(0,[z7,z2,z4,z339,z47,z6]),(0,[z7,z2,z1154,z4,z5,z6]),(0,[z7,z41,z2,z3,z152,z5]),(0,[z7,z18,z2,z4,z5,z155]),(0,[z7,z2,z4,z5,z6,z1155]),(0,[z7,z2,z4,z5,z800,z59])],[(0,[z7,z2,z13,z1035,z4,z6]),(0,[z7,z2,z774,z301,z4,z5]),(0,[z7,z2,z3,z4,z270,z173])],[(0,[z7,z2,z3,z4,z6,z750]),(0,[z7,z3,z4,z5,z999,z6]),(0,[z7,z41,z2,z298,z4,z5])],[(0,[z7,z2,z81,z4,z5,z6]),(0,[z7,z187,z56,z4,z91,z6])],[(0,[z96,z2,z3,z143,z5,z6]),(0,[z7,z1156,z3,z4,z5,z6])],[(0,[z7,z2,z1157,z4,z5,z6]),(0,[z7,z2,z1158,z3,z5,z6]),(0,[z7,z2,z3,z211,z5,z6]),(0,[z7,z2,z3,z1159,z5,z6]),(0,[z1160,z2,z3,z4,z5,z6]),(0,[z7,z17,z2,z100,z5,z32])],[(0,[z7,z2,z4,z1161,z5,z6]),(0,[z7,z2,z1162,z4,z5,z6]),(0,[z7,z63,z464,z3,z5,z6]),(0,[z7,z41,z2,z4,z5,z402]),(0,[z7,z2,z4,z5,z1163,z6]),(0,[z7,z2,z100,z4,z5,z6]),(0,[z7,z2,z3,z4,z1164,z6]),(0,[z7,z2,z4,z11,z266,z6]),(0,[z7,z12,z2,z3,z501,z6]),(0,[z7,z2,z4,z5,z47,z467])],[(0,[z7,z2,z13,z115,z4,z6]),(0,[z7,z2,z1165,z4,z5,z6])],[(0,[z7,z2,z4,z1166,z5,z6]),(0,[z7,z2,z4,z5,z1167,z6]),(0,[z7,z2,z4,z5,z270,z962]),(0,[z7,z2,z4,z47,z6,z300])],[(0,[z7,z41,z2,z4,z5,z519]),(0,[z7,z2,z1168,z4,z5,z6])],[(1,[z2,z751,z4,z5,z6]),(0,[z7,z2,z1169,z4,z5,z6])],[(0,[z2,z3,z4,z5,z117,z6]),(0,[z7,z2,z4,z930,z286,z6]),(0,[z7,z891,z41,z2,z4,z6]),(0,[z7,z12,z2,z533,z4,z6])],[(0,[z7,z2,z4,z5,z1170,z6]),(0,[z75,z2,z565,z4,z158,z6]),(0,[z7,z420,z2,z3,z42,z6]),(0,[z7,z2,z3,z1171,z5,z6]),(0,[z7,z2,z13,z4,z469,z6]),(0,[z7,z18,z2,z3,z4,z270])],[(0,[z7,z17,z41,z2,z137,z5])]],
   [[(0,[z7,z1093,z2,z4,z5,z74]),(0,[z7,z2,z13,z344,z4,z6]),(0,[z7,z2,z4,z69,z42,z6]),(0,[z7,z41,z2,z4,z5,z664]),(0,[z7,z2,z1172,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z1173]),(0,[z7,z12,z2,z3,z762,z6])],[(0,[z7,z2,z1174,z4,z5,z6]),(0,[z651,z2,z3,z126,z5,z6]),(0,[z7,z1175,z2,z4,z5,z6])],[(0,[z7,z2,z4,z5,z6,z1176]),(0,[z7,z544,z2,z13,z4,z6]),(0,[z7,z2,z4,z169,z5,z6]),(0,[z7,z2,z4,z5,z1177,z6]),(0,[z7,z432,z2,z4,z11,z5]),(0,[z7,z2,z4,z141,z5,z47]),(0,[z7,z41,z2,z183,z4,z5]),(0,[z7,z12,z2,z3,z514,z6])],[(0,[z7,z18,z2,z36,z3,z6]),(0,[z1072,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z1178,z6]),(0,[z7,z2,z3,z4,z5,z1179]),(0,[z7,z170,z2,z4,z5,z47]),(0,[z7,z518,z3,z4,z71,z6]),(0,[z7,z2,z3,z353,z70,z6]),(0,[z7,z260,z41,z2,z4,z5])],[(0,[z1180,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z1181,z5,z6]),(0,[z7,z2,z3,z4,z19,z766])],[(0,[z7,z2,z1182,z4,z5,z6]),(0,[z7,z2,z4,z936,z5,z6])],[(0,[z7,z2,z493,z168,z4,z6]),(0,[z7,z1183,z2,z3,z4,z5]),(0,[z7,z2,z13,z4,z245,z6])],[(0,[z7,z2,z1174,z4,z367,z6]),(0,[z112,z78,z7,z41,z4,z5]),(0,[z7,z2,z4,z337,z47,z6]),(0,[z7,z187,z4,z169,z91,z6]),(0,[z7,z2,z898,z4,z5,z6]),(0,[z7,z2,z4,z5,z155,z6])],[(0,[z7,z2,z4,z1184,z5,z6]),(0,[z7,z2,z3,z1185,z5,z6]),(0,[z7,z2,z3,z4,z1186,z6]),(0,[z7,z227,z41,z2,z5,z6])],[(0,[z7,z441,z65,z4,z5,z6])],[],[(0,[z40,z54,z3,z359,z5,z6]),(0,[z7,z2,z3,z4,z1187,z5]),(0,[z7,z2,z4,z5,z229,z23])],[(0,[z7,z2,z1188,z4,z5,z6]),(0,[z78,z41,z198,z4,z5,z6]),(0,[z7,z2,z3,z5,z1189,z6]),(0,[z7,z72,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1190]),(0,[z7,z2,z73,z824,z5,z6]),(0,[z7,z12,z2,z3,z66,z6]),(0,[z7,z18,z2,z3,z202,z60])],[(0,[z398,z2,z125,z4,z5,z6]),(0,[z7,z2,z3,z1191,z5,z6])],[(0,[z7,z420,z3,z5,z6,z223]),(0,[z7,z2,z13,z640,z4,z6])]],
   [[(0,[z7,z2,z3,z1192,z5,z6]),(0,[z7,z2,z3,z4,z42,z6]),(0,[z7,z2,z4,z11,z5,z127]),(0,[z7,z2,z36,z3,z469,z6])],[(0,[z7,z2,z824,z107,z5,z6])],[(0,[z40,z54,z3,z4,z5,z74]),(0,[z7,z41,z2,z4,z5,z139]),(0,[z7,z443,z3,z4,z91,z6]),(0,[z7,z227,z18,z2,z3,z6])],[(0,[z75,z2,z4,z361,z158,z6]),(0,[z7,z2,z4,z1193,z5,z6]),(0,[z7,z2,z813,z4,z5,z6]),(0,[z7,z12,z2,z3,z182,z66])],[(0,[z512,z7,z2,z45,z4,z5]),(1,[z7,z2,z3,z5,z915])],[(0,[z7,z2,z1194,z4,z5,z6]),(0,[z615,z2,z125,z4,z5,z6]),(0,[z7,z1195,z2,z3,z4,z5]),(0,[z10,z2,z3,z364,z224,z6]),(0,[z7,z2,z4,z1196,z5,z6]),(0,[z7,z1197,z2,z4,z5,z6])],[(0,[z7,z2,z4,z5,z47,z127]),(0,[z7,z2,z257,z152,z5,z6])],[(0,[z26,z2,z3,z4,z5,z6]),(0,[z78,z198,z13,z4,z5,z6]),(0,[z7,z2,z13,z4,z368,z6])],[(0,[z7,z2,z1198,z4,z5,z6]),(0,[z75,z2,z103,z3,z4,z6]),(0,[z7,z2,z4,z5,z47,z539])],[(0,[z7,z2,z13,z493,z4,z6]),(0,[z7,z2,z1199,z4,z5,z6]),(0,[z7,z2,z344,z364,z5,z6]),(0,[z7,z2,z3,z4,z1200,z6]),(0,[z7,z764,z63,z2,z4,z5]),(0,[z7,z3,z160,z721,z5,z6]),(0,[z7,z2,z1201,z3,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1202]),(0,[z7,z2,z3,z4,z5,z1203]),(0,[z7,z2,z13,z4,z463,z6]),(0,[z7,z41,z2,z4,z6,z300]),(0,[z7,z2,z3,z5,z6,z915])],[(0,[z7,z2,z3,z4,z1204,z6]),(0,[z7,z41,z2,z4,z5,z573]),(0,[z7,z2,z1205,z4,z5,z6]),(0,[z7,z41,z2,z5,z485,z55]),(0,[z7,z2,z142,z4,z11,z6]),(0,[z7,z2,z4,z5,z1206,z6])],[(0,[z7,z2,z3,z4,z5,z1207]),(0,[z7,z2,z493,z4,z107,z6]),(0,[z7,z2,z3,z1208,z5,z6]),(0,[z294,z2,z3,z4,z5,z55])],[(0,[z7,z2,z3,z4,z1209,z6]),(0,[z500,z7,z3,z4,z42,z6]),(0,[z7,z41,z2,z549,z4,z5]),(0,[z26,z187,z3,z4,z91,z6]),(0,[z7,z2,z4,z1210,z5,z6])],[(0,[z26,z2,z3,z4,z367,z6]),(0,[z7,z2,z3,z1211,z5,z6]),(0,[z87,z228,z2,z4,z5,z55]),(0,[z7,z2,z13,z4,z91,z6]),(0,[z7,z2,z1212,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1213]),(0,[z7,z2,z1214,z3,z4,z6]),(0,[z7,z2,z114,z501,z5,z6]),(0,[z7,z2,z1215,z4,z5,z6]),(0,[z7,z18,z2,z4,z84,z60])]],
   [[(0,[z7,z2,z3,z4,z173,z521]),(0,[z7,z2,z3,z4,z5,z1216]),(0,[z7,z2,z4,z5,z1217,z6]),(0,[z7,z2,z3,z45,z456,z5])],[(0,[z7,z420,z2,z3,z5,z317]),(0,[z7,z2,z142,z3,z211,z6]),(0,[z470,z7,z432,z2,z4,z5]),(0,[z7,z2,z3,z4,z1218,z6]),(0,[z7,z2,z45,z295,z5,z134])],[(0,[z40,z849,z3,z4,z5,z6]),(0,[z75,z7,z2,z4,z30,z6]),(0,[z62,z7,z41,z160,z5,z6]),(0,[z7,z2,z3,z31,z545,z6]),(0,[z7,z17,z41,z2,z5,z32]),(0,[z7,z2,z3,z4,z763,z6]),(0,[z7,z17,z2,z3,z124,z5]),(0,[z7,z17,z222,z2,z3,z6])],[(0,[z7,z4,z11,z5,z6,z223]),(0,[z7,z41,z151,z2,z4,z274]),(0,[z7,z2,z11,z5,z6,z202]),(0,[z7,z2,z4,z5,z1219,z6])],[(0,[z7,z2,z3,z4,z1220,z6]),(0,[z10,z2,z3,z4,z224,z6]),(0,[z7,z2,z4,z1221,z5,z6]),(0,[z7,z2,z3,z1222,z5,z6]),(0,[z7,z2,z3,z379,z286,z6]),(0,[z7,z2,z4,z5,z1223,z6])],[(0,[z7,z2,z4,z1224,z5,z6]),(0,[z7,z2,z1225,z4,z5,z6]),(0,[z7,z2,z3,z1226,z5,z6]),(0,[z7,z1227,z2,z4,z5,z127]),(0,[z7,z2,z1228,z4,z5,z6]),(0,[z7,z440,z41,z2,z4,z5]),(0,[z7,z18,z2,z4,z495,z6])],[(0,[z10,z7,z2,z13,z4,z6]),(0,[z7,z432,z2,z168,z4,z5]),(0,[z7,z2,z464,z13,z4,z6])],[(0,[z1,z7,z2,z493,z4,z6]),(0,[z2,z3,z4,z868,z158,z6]),(0,[z87,z162,z2,z3,z4,z55]),(0,[z7,z2,z1229,z4,z5,z6])],[(0,[z7,z2,z3,z1230,z4,z5]),(0,[z7,z2,z3,z5,z1231,z6]),(0,[z7,z2,z44,z4,z5,z155])],[(0,[z7,z2,z4,z1232,z5,z6]),(0,[z7,z2,z1233,z4,z5,z6])],[(0,[z51,z2,z116,z4,z5,z6]),(0,[z7,z3,z4,z1234,z5,z6]),(0,[z7,z14,z755,z4,z5,z6]),(0,[z512,z7,z151,z2,z4,z5]),(0,[z454,z7,z2,z13,z4,z6])],[(0,[z170,z2,z3,z4,z5,z117]),(0,[z7,z2,z1235,z4,z5,z6]),(0,[z112,z7,z41,z4,z5,z24]),(0,[z7,z2,z192,z824,z5,z6])],[(0,[z7,z1236,z2,z3,z4,z5]),(0,[z7,z769,z2,z3,z4,z6]),(0,[z7,z218,z14,z2,z4,z5]),(0,[z7,z2,z4,z251,z265,z6])],[(0,[z7,z2,z3,z1237,z5,z6]),(0,[z7,z2,z3,z1238,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1239]),(0,[z7,z2,z4,z1240,z5,z6]),(0,[z7,z2,z1241,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z1242]),(0,[z7,z670,z2,z4,z5,z47]),(0,[z7,z2,z4,z1243,z5,z6])],[(0,[z7,z17,z2,z3,z5,z317]),(0,[z7,z2,z4,z30,z91,z6]),(0,[z7,z2,z4,z5,z1244,z6])]],
   [[(0,[z7,z162,z2,z3,z4,z6]),(0,[z87,z41,z2,z4,z5,z55])],[(0,[z7,z2,z1245,z4,z5,z6]),(0,[z7,z17,z41,z2,z45,z5])],[(0,[z7,z2,z3,z1246,z5,z6]),(0,[z7,z994,z222,z2,z4,z6])],[(0,[z7,z2,z3,z4,z5,z317])],[(0,[z7,z2,z13,z4,z936,z6]),(0,[z7,z227,z2,z11,z5,z6])],[(0,[z7,z2,z3,z4,z1247,z6]),(0,[z7,z3,z1248,z4,z5,z6]),(0,[z7,z420,z41,z2,z5,z6]),(0,[z7,z420,z2,z3,z5,z134])],[(0,[z7,z2,z1249,z4,z5,z6]),(0,[z2,z13,z4,z5,z117,z6]),(0,[z7,z170,z2,z3,z4,z5]),(0,[z7,z2,z3,z1250,z5,z6]),(0,[z7,z527,z3,z4,z71,z6]),(0,[z7,z2,z1251,z4,z5,z6])],[(0,[z7,z218,z2,z3,z4,z5]),(0,[z320,z7,z2,z13,z4,z6]),(0,[z7,z2,z1252,z4,z5,z6]),(0,[z512,z7,z18,z2,z4,z60])],[(0,[z7,z162,z2,z4,z47,z6]),(0,[z7,z2,z13,z352,z5,z6]),(0,[z398,z2,z193,z4,z5,z6])],[(0,[z7,z41,z2,z4,z5,z6]),(0,[z7,z2,z1253,z4,z5,z6]),(0,[z7,z2,z585,z4,z5,z127]),(0,[z7,z2,z4,z495,z5,z55]),(0,[z7,z41,z432,z2,z4,z5])],[(0,[z7,z227,z2,z5,z47,z6])],[(0,[z10,z7,z2,z4,z155,z6]),(0,[z7,z2,z13,z152,z5,z6]),(0,[z7,z194,z2,z4,z5,z467]),(0,[z7,z2,z4,z5,z6,z1254]),(0,[z7,z2,z4,z5,z6,z1255])],[(0,[z7,z2,z1256,z4,z5,z6]),(0,[z7,z2,z4,z11,z5,z297]),(0,[z7,z2,z1257,z4,z5,z6]),(0,[z7,z2,z4,z286,z47,z6]),(0,[z7,z41,z2,z4,z295,z5]),(0,[z7,z17,z12,z18,z2,z3]),(0,[z7,z2,z4,z5,z1258,z6])],[(0,[z7,z2,z4,z1259,z5,z6]),(0,[z7,z203,z79,z4,z5,z6]),(0,[z7,z2,z13,z4,z598,z6]),(0,[z7,z2,z3,z4,z5,z941])],[(0,[z7,z2,z3,z4,z6,z1260]),(0,[z7,z2,z4,z5,z947,z6]),(0,[z7,z2,z13,z5,z485,z6]),(0,[z7,z2,z1261,z4,z5,z6]),(0,[z7,z2,z352,z5,z47,z6]),(0,[z7,z2,z80,z4,z91,z6]),(0,[z7,z1262,z2,z4,z5,z6]),(0,[z7,z18,z2,z3,z4,z698])],[(0,[z7,z2,z3,z4,z5,z1263]),(0,[z7,z764,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z1264,z6])]],
   [[(0,[z7,z41,z2,z4,z367,z6])],[(0,[z7,z41,z2,z4,z5,z346]),(0,[z7,z2,z4,z5,z917,z317]),(0,[z500,z7,z3,z4,z5,z24])],[(0,[z7,z2,z4,z5,z47,z297]),(0,[z556,z2,z3,z4,z5,z55]),(0,[z512,z7,z2,z4,z448,z6]),(0,[z7,z41,z2,z4,z19,z173]),(0,[z7,z2,z3,z5,z915,z32])],[(0,[z7,z2,z1265,z4,z5,z6]),(0,[z7,z2,z3,z4,z1266,z6]),(0,[z7,z2,z472,z4,z5,z6])],[(0,[z7,z2,z1267,z4,z5,z6]),(0,[z7,z17,z222,z2,z3,z32])],[(0,[z7,z41,z2,z4,z5,z666]),(0,[z7,z2,z237,z125,z4,z6]),(0,[z7,z1268,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z339,z6]),(1,[z7,z2,z824,z5,z6]),(0,[z7,z2,z114,z592,z107,z6])],[(0,[z7,z41,z2,z381,z5,z6]),(0,[z1,z2,z493,z116,z4,z6])],[(0,[z7,z156,z101,z4,z5,z6]),(0,[z7,z2,z13,z4,z622,z6]),(0,[z7,z63,z81,z175,z5,z6])],[(0,[z7,z2,z3,z1269,z5,z6]),(0,[z7,z218,z2,z4,z5,z47]),(0,[z7,z2,z237,z192,z4,z6]),(0,[z7,z2,z4,z11,z5,z794]),(0,[z7,z41,z2,z919,z5,z6]),(0,[z7,z2,z4,z756,z5,z6])],[(0,[z7,z153,z2,z4,z5,z47]),(0,[z0,z2,z125,z4,z5,z281]),(0,[z7,z2,z3,z4,z5,z521]),(0,[z7,z2,z114,z213,z5,z6]),(0,[z7,z2,z4,z11,z5,z907]),(0,[z7,z2,z4,z5,z6,z1270])],[(0,[z7,z2,z4,z5,z714,z6]),(0,[z87,z2,z3,z4,z42,z55]),(0,[z7,z12,z2,z80,z4,z6])],[(0,[z7,z2,z3,z1271,z5,z6]),(0,[z7,z2,z989,z4,z5,z6]),(0,[z112,z7,z478,z3,z4,z5]),(0,[z7,z2,z4,z5,z47,z324]),(0,[z7,z222,z2,z13,z4,z6]),(0,[z7,z2,z142,z4,z239,z6])],[(0,[z7,z2,z4,z1272,z5,z6]),(0,[z7,z2,z1081,z541,z4,z6]),(0,[z7,z2,z4,z1273,z5,z6])],[(0,[z7,z2,z31,z11,z70,z6]),(0,[z7,z17,z2,z11,z5,z32]),(0,[z154,z7,z4,z5,z6,z242])],[(0,[z7,z2,z3,z4,z1274,z6]),(0,[z7,z41,z2,z4,z5,z332]),(0,[z7,z41,z2,z4,z5,z393]),(0,[z7,z2,z178,z418,z5,z6]),(1,[z7,z2,z3,z4,z766])],[(0,[z7,z2,z1275,z4,z5,z6]),(0,[z7,z2,z13,z4,z705,z6]),(0,[z7,z162,z2,z4,z11,z6]),(0,[z506,z2,z3,z4,z5,z23]),(0,[z7,z2,z3,z4,z5,z1276]),(0,[z411,z7,z2,z237,z4,z6]),(0,[z7,z17,z222,z2,z3,z4])]],
   [[(0,[z7,z2,z1277,z4,z5,z6]),(0,[z7,z328,z3,z160,z5,z6]),(0,[z7,z2,z192,z5,z6,z254]),(0,[z7,z41,z2,z613,z4,z5])],[(0,[z1,z2,z116,z4,z5,z6]),(0,[z7,z2,z3,z1278,z5,z6]),(0,[z500,z7,z4,z11,z5,z6]),(0,[z7,z79,z755,z4,z5,z6]),(0,[z7,z2,z13,z1279,z5,z6]),(0,[z7,z2,z1280,z4,z5,z6])],[(0,[z7,z2,z216,z4,z5,z6]),(0,[z7,z2,z1035,z4,z5,z6]),(0,[z7,z2,z4,z5,z998,z55]),(0,[z7,z2,z3,z4,z1281,z6]),(0,[z7,z273,z41,z2,z4,z5]),(0,[z7,z2,z152,z11,z5,z6])],[(0,[z7,z2,z4,z1184,z367,z6]),(0,[z40,z575,z3,z4,z5,z6]),(0,[z500,z87,z3,z4,z5,z55]),(0,[z7,z41,z2,z152,z4,z5]),(0,[z7,z2,z4,z141,z11,z5]),(0,[z7,z17,z2,z5,z47,z32]),(0,[z7,z2,z1282,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1283])],[(0,[z7,z550,z41,z2,z4,z5]),(0,[z7,z2,z1284,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1285]),(0,[z7,z2,z1286,z4,z5,z6]),(0,[z7,z170,z2,z4,z11,z5]),(0,[z7,z2,z73,z192,z5,z6]),(0,[z7,z2,z13,z4,z448,z6]),(0,[z7,z41,z2,z304,z4,z5])],[(0,[z7,z2,z3,z4,z5,z1287])],[(0,[z204,z2,z3,z143,z5,z6]),(0,[z7,z2,z4,z5,z6,z1288]),(0,[z500,z7,z41,z4,z5,z55]),(0,[z620,z2,z3,z4,z5,z23])],[(0,[z7,z2,z3,z4,z469,z6]),(0,[z7,z2,z152,z5,z47,z6]),(0,[z7,z2,z4,z942,z47,z6])],[(0,[z7,z1289,z2,z4,z5,z6]),(0,[z7,z1227,z2,z4,z5,z6])],[(0,[z7,z2,z237,z79,z4,z6]),(0,[z7,z121,z3,z4,z71,z6]),(0,[z187,z3,z4,z117,z91,z6]),(0,[z7,z2,z36,z13,z4,z6])],[(0,[z7,z2,z3,z42,z485,z6])],[(0,[z2,z3,z126,z749,z5,z6]),(0,[z7,z2,z1252,z4,z5,z182])],[(0,[z7,z2,z113,z152,z5,z6]),(0,[z970,z2,z3,z4,z5,z6])],[(0,[z7,z1290,z2,z3,z4,z6]),(0,[z7,z2,z3,z4,z5,z270]),(0,[z7,z2,z36,z56,z5,z6]),(0,[z112,z7,z41,z151,z4,z5]),(0,[z7,z41,z2,z4,z5,z182]),(0,[z7,z195,z2,z3,z31,z4])],[(0,[z7,z2,z4,z5,z1291,z6]),(0,[z7,z2,z575,z13,z4,z6]),(0,[z7,z1292,z2,z3,z4,z5]),(0,[z7,z2,z1293,z4,z5,z6])]],
   [[(0,[z7,z2,z4,z11,z5,z139]),(0,[z85,z7,z2,z13,z4,z6]),(0,[z7,z41,z4,z5,z223,z55]),(0,[z7,z420,z2,z11,z5,z6])],[(0,[z7,z1294,z2,z3,z5,z6]),(0,[z7,z41,z2,z386,z4,z5]),(0,[z7,z764,z2,z301,z4,z5]),(0,[z7,z2,z142,z4,z761,z6]),(0,[z7,z41,z269,z2,z4,z5])],[(0,[z7,z2,z3,z1295,z5,z6]),(0,[z7,z2,z1296,z4,z5,z6]),(0,[z7,z2,z3,z5,z134,z519]),(0,[z7,z2,z416,z4,z5,z6]),(0,[z7,z2,z4,z5,z47,z229]),(0,[z7,z41,z2,z4,z5,z306])],[(0,[z7,z2,z1297,z4,z5,z6])],[(0,[z7,z2,z4,z5,z69,z281]),(0,[z7,z2,z1298,z4,z5,z6])],[(0,[z7,z2,z344,z211,z5,z6]),(0,[z7,z1299,z2,z3,z4,z5]),(0,[z7,z13,z4,z71,z91,z6]),(0,[z411,z7,z2,z13,z4,z6]),(0,[z385,z7,z2,z13,z4,z6]),(0,[z7,z17,z2,z3,z5,z915])],[(0,[z7,z2,z4,z5,z47,z139]),(0,[z7,z420,z2,z5,z47,z6]),(0,[z7,z2,z3,z1300,z5,z6]),(0,[z7,z2,z214,z5,z6,z202])],[(0,[z7,z2,z13,z4,z141,z5]),(0,[z7,z2,z4,z1301,z5,z6])],[(0,[z7,z2,z819,z4,z413,z6]),(0,[z288,z2,z3,z143,z5,z6]),(0,[z7,z2,z13,z570,z4,z6]),(0,[z10,z7,z2,z565,z4,z6]),(0,[z41,z525,z2,z4,z5,z23]),(0,[z7,z2,z13,z4,z531,z6]),(0,[z7,z2,z4,z11,z6,z300])],[(0,[z7,z2,z4,z5,z1302,z6]),(0,[z7,z2,z3,z4,z5,z915])],[(0,[z7,z2,z115,z3,z4,z6]),(0,[z7,z162,z228,z2,z4,z6]),(0,[z7,z2,z4,z5,z6,z1303]),(0,[z7,z3,z4,z71,z999,z6])],[],[(0,[z7,z41,z2,z359,z5,z6]),(0,[z7,z2,z4,z1304,z5,z6]),(0,[z7,z2,z4,z824,z5,z6]),(0,[z7,z2,z13,z237,z4,z6]),(0,[z7,z18,z41,z2,z4,z60]),(1,[z7,z227,z18,z2,z3])],[(0,[z7,z1305,z2,z4,z5,z6]),(0,[z7,z41,z2,z378,z4,z5]),(0,[z7,z2,z585,z4,z5,z6]),(0,[z7,z41,z2,z364,z5,z6]),(0,[z7,z2,z4,z169,z337,z6])],[(0,[z7,z1306,z2,z4,z5,z6]),(0,[z7,z2,z116,z4,z5,z139]),(0,[z7,z2,z829,z3,z4,z6]),(0,[z7,z4,z5,z69,z6,z223]),(0,[z7,z2,z3,z4,z1307,z6]),(0,[z7,z2,z13,z4,z687,z6]),(0,[z7,z41,z2,z31,z70,z6]),(0,[z7,z2,z4,z5,z827,z6])],[(0,[z360,z7,z41,z2,z4,z5]),(1,[z7,z755,z4,z5,z6]),(0,[z7,z151,z3,z4,z5,z594])]],
   [[(0,[z40,z440,z3,z4,z5,z6]),(0,[z75,z7,z2,z533,z4,z6]),(0,[z500,z7,z420,z3,z5,z6]),(0,[z7,z2,z301,z4,z5,z6])],[(0,[z78,z198,z3,z4,z5,z6]),(0,[z7,z2,z1308,z4,z5,z6])],[(0,[z7,z41,z2,z4,z5,z74])],[(0,[z7,z41,z2,z379,z5,z6])],[(0,[z7,z2,z13,z4,z49,z6]),(0,[z7,z2,z13,z4,z1043,z6]),(0,[z7,z18,z2,z3,z4,z579])],[(0,[z7,z1309,z2,z3,z4,z5]),(0,[z7,z12,z2,z3,z599,z6]),(0,[z7,z2,z4,z42,z6,z793]),(0,[z7,z2,z4,z1018,z5,z6]),(0,[z7,z41,z2,z4,z274,z6]),(0,[z7,z2,z13,z4,z5,z734]),(0,[z7,z17,z41,z2,z213,z5]),(0,[z7,z1054,z41,z2,z4,z6]),(1,[z7,z17,z222,z2,z3])],[(0,[z7,z1306,z2,z4,z5,z346]),(0,[z96,z260,z2,z3,z5,z6]),(0,[z7,z2,z1310,z4,z5,z6]),(0,[z7,z2,z100,z4,z5,z55])],[(0,[z7,z2,z829,z4,z5,z6]),(0,[z7,z2,z3,z1311,z5,z6])],[(0,[z7,z2,z3,z5,z6,z1312])],[(0,[z7,z2,z1313,z3,z5,z6]),(0,[z95,z2,z3,z5,z412,z6]),(0,[z7,z660,z2,z13,z4,z6]),(0,[z7,z187,z3,z4,z270,z91]),(0,[z7,z2,z4,z5,z6,z329]),(0,[z7,z227,z2,z214,z5,z6])],[(0,[z7,z2,z3,z1314,z5,z6]),(0,[z86,z2,z179,z4,z5,z23])],[(0,[z7,z41,z2,z688,z4,z5]),(0,[z7,z2,z45,z4,z495,z5])],[(0,[z7,z2,z261,z4,z5,z6]),(0,[z7,z2,z3,z1315,z5,z6]),(0,[z75,z568,z2,z3,z4,z6])],[(0,[z7,z2,z3,z4,z5,z1316]),(0,[z7,z2,z3,z364,z5,z521]),(0,[z512,z10,z7,z2,z4,z6]),(0,[z7,z2,z4,z1317,z5,z6]),(0,[z7,z1197,z195,z2,z4,z5])],[(0,[z7,z41,z2,z4,z5,z376]),(0,[z7,z12,z2,z13,z143,z6]),(0,[z87,z2,z4,z11,z5,z55]),(0,[z7,z2,z4,z5,z1318,z6]),(0,[z7,z2,z1319,z4,z5,z6]),(0,[z7,z742,z170,z2,z4,z5]),(0,[z7,z2,z4,z71,z155,z6]),(0,[z7,z2,z3,z5,z6,z1320])],[(0,[z7,z2,z13,z4,z413,z6]),(0,[z7,z2,z4,z5,z1321,z6]),(0,[z7,z2,z1322,z4,z5,z6]),(0,[z7,z1323,z2,z4,z5,z6]),(0,[z7,z1324,z3,z4,z5,z6]),(0,[z7,z2,z1325,z4,z5,z6]),(0,[z7,z41,z2,z113,z4,z5]),(0,[z7,z450,z38,z4,z5,z6]),(0,[z7,z2,z1326,z4,z5,z6])]],
   [[(0,[z7,z18,z2,z3,z4,z460]),(0,[z10,z2,z410,z3,z4,z6])],[(0,[z7,z2,z1327,z4,z5,z6]),(0,[z7,z2,z1328,z4,z5,z6]),(0,[z7,z2,z13,z45,z5,z134])],[(0,[z7,z2,z36,z13,z3,z6]),(0,[z7,z2,z540,z5,z606,z6]),(0,[z7,z222,z2,z3,z45,z4]),(0,[z7,z227,z18,z2,z3,z4])],[(0,[z7,z2,z261,z4,z367,z6]),(0,[z7,z2,z3,z1329,z5,z6]),(0,[z7,z2,z4,z5,z1330,z6]),(0,[z7,z1331,z2,z4,z5,z6]),(0,[z7,z2,z13,z5,z6,z202]),(0,[z7,z194,z18,z2,z4,z60])],[(0,[z7,z2,z261,z4,z5,z346]),(0,[z7,z2,z3,z4,z5,z1332]),(0,[z7,z2,z3,z4,z1014,z317]),(0,[z87,z2,z4,z5,z47,z55]),(0,[z512,z7,z2,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1333]),(0,[z506,z2,z125,z4,z5,z6]),(0,[z2,z3,z4,z5,z880,z6]),(0,[z7,z729,z2,z3,z4,z469]),(0,[z7,z2,z1334,z4,z5,z6]),(0,[z7,z2,z13,z4,z122,z6])],[(0,[z7,z2,z142,z4,z169,z6]),(0,[z7,z18,z2,z3,z4,z766])],[(0,[z7,z2,z4,z11,z5,z6]),(0,[z16,z2,z103,z4,z5,z6])],[(0,[z7,z2,z1335,z4,z5,z6]),(0,[z1336,z2,z3,z4,z5,z6]),(0,[z471,z525,z2,z4,z5,z6]),(0,[z7,z12,z2,z80,z66,z6])],[(0,[z7,z2,z261,z381,z5,z6]),(0,[z7,z2,z115,z4,z11,z6]),(0,[z7,z2,z541,z4,z5,z297]),(0,[z500,z7,z41,z3,z4,z5]),(0,[z7,z2,z44,z4,z5,z69]),(0,[z7,z2,z4,z11,z5,z1002])],[(0,[z7,z2,z13,z4,z140,z6]),(0,[z7,z2,z4,z1337,z5,z6]),(0,[z7,z2,z540,z107,z5,z6])],[(0,[z7,z2,z179,z4,z5,z55]),(0,[z7,z2,z4,z5,z1338,z6])],[(0,[z7,z2,z3,z4,z5,z1339]),(0,[z7,z170,z2,z3,z352,z5]),(0,[z7,z2,z4,z1164,z47,z6])],[(0,[z7,z2,z4,z5,z47,z6]),(0,[z78,z849,z3,z4,z5,z6]),(0,[z7,z187,z4,z11,z91,z6]),(0,[z7,z194,z2,z4,z5,z6])],[(0,[z7,z2,z4,z11,z367,z6]),(0,[z7,z2,z3,z4,z1340,z6]),(0,[z10,z7,z2,z13,z211,z6]),(0,[z7,z2,z1341,z4,z5,z6]),(0,[z7,z2,z1342,z3,z4,z6]),(0,[z7,z17,z2,z100,z4,z5])],[(0,[z7,z2,z4,z11,z5,z346]),(0,[z7,z1343,z2,z4,z5,z6]),(0,[z26,z2,z56,z4,z5,z6]),(0,[z7,z2,z472,z4,z19,z173])]],
   [[(0,[z7,z2,z3,z4,z5,z1344]),(0,[z7,z2,z3,z1345,z5,z6]),(0,[z7,z2,z4,z11,z19,z173]),(0,[z7,z41,z2,z4,z1102,z6]),(0,[z7,z2,z1346,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1347]),(0,[z7,z2,z4,z5,z1348,z6]),(0,[z7,z41,z121,z4,z71,z6]),(0,[z7,z2,z3,z824,z5,z6])],[(0,[z7,z2,z3,z4,z5,z1349]),(0,[z10,z2,z344,z4,z224,z6]),(0,[z7,z3,z4,z5,z1350,z6]),(0,[z7,z2,z3,z721,z5,z6]),(0,[z7,z2,z45,z4,z5,z229])],[(0,[z40,z112,z7,z41,z4,z5]),(0,[z7,z2,z3,z4,z19,z286])],[(0,[z7,z2,z3,z4,z5,z1351])],[(0,[z7,z2,z4,z5,z47,z346]),(0,[z7,z2,z3,z4,z19,z42]),(0,[z7,z2,z3,z5,z1352,z6]),(0,[z7,z2,z3,z4,z1353,z6]),(0,[z7,z41,z2,z4,z592,z6])],[(0,[z7,z2,z1354,z4,z5,z6]),(0,[z75,z41,z2,z4,z158,z6]),(0,[z7,z2,z738,z4,z5,z6]),(0,[z7,z18,z2,z3,z152,z5]),(0,[z7,z2,z114,z237,z107,z6])],[(0,[z7,z2,z3,z4,z1355,z6]),(0,[z7,z2,z1356,z4,z5,z6]),(0,[z7,z1357,z3,z4,z5,z6])],[(0,[z7,z2,z3,z5,z485,z6]),(0,[z10,z7,z2,z4,z30,z6]),(0,[z7,z12,z63,z2,z13,z6])],[(0,[z7,z1358,z2,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z435]),(0,[z7,z2,z4,z1359,z5,z6]),(0,[z7,z218,z2,z4,z11,z5]),(0,[z7,z2,z1360,z4,z5,z6]),(0,[z7,z2,z379,z11,z5,z6]),(0,[z7,z2,z4,z1361,z5,z6])],[(0,[z7,z2,z3,z5,z6,z1362]),(0,[z500,z7,z4,z5,z47,z6]),(0,[z7,z1343,z162,z2,z4,z6]),(0,[z7,z2,z1363,z4,z5,z6])],[(0,[z7,z2,z3,z749,z5,z6]),(0,[z7,z12,z2,z13,z126,z6]),(0,[z7,z3,z4,z42,z6,z223]),(0,[z7,z162,z2,z3,z485,z6])],[(0,[z62,z7,z160,z11,z5,z6]),(0,[z7,z2,z4,z5,z6,z1364]),(0,[z26,z2,z142,z3,z4,z6]),(0,[z7,z383,z2,z213,z5,z6]),(0,[z7,z12,z2,z147,z66,z6])],[(0,[z75,z2,z3,z4,z367,z6]),(0,[z7,z2,z3,z4,z1365,z6]),(0,[z7,z2,z4,z5,z6,z1366]),(0,[z7,z2,z309,z107,z5,z6]),(0,[z7,z2,z36,z13,z5,z6]),(0,[z7,z2,z1367,z4,z5,z6]),(0,[z7,z2,z1368,z4,z5,z6])],[(0,[z7,z2,z1369,z3,z5,z6]),(0,[z7,z2,z1370,z4,z5,z6]),(0,[z7,z2,z237,z3,z4,z141])],[(0,[z7,z2,z4,z5,z1371,z6]),(0,[z7,z2,z4,z5,z1372,z6]),(0,[z526,z2,z3,z4,z5,z55]),(0,[z41,z2,z4,z5,z117,z6]),(0,[z7,z2,z379,z5,z47,z6]),(0,[z7,z2,z4,z5,z1373,z6]),(0,[z7,z2,z3,z70,z6,z334])]],
   [[(0,[z87,z2,z3,z4,z5,z880]),(0,[z7,z2,z4,z5,z1374,z6]),(0,[z7,z2,z416,z4,z71,z6])],[(0,[z7,z2,z585,z364,z5,z6]),(0,[z41,z2,z4,z5,z23,z55]),(0,[z7,z2,z3,z4,z5,z1375]),(0,[z7,z2,z4,z11,z30,z6]),(0,[z7,z2,z3,z5,z762,z6])],[(0,[z7,z2,z3,z4,z1376,z6]),(0,[z7,z41,z2,z4,z5,z231]),(0,[z7,z2,z4,z1377,z5,z6]),(0,[z62,z7,z160,z5,z47,z6]),(0,[z1378,z2,z3,z4,z5,z6]),(0,[z7,z2,z31,z70,z47,z6])],[(0,[z7,z3,z4,z5,z6,z1379]),(0,[z7,z2,z1380,z4,z5,z6]),(0,[z7,z3,z1381,z4,z5,z6]),(0,[z7,z2,z31,z239,z70,z6])],[(0,[z10,z2,z3,z211,z224,z6]),(0,[z7,z41,z2,z4,z337,z6])],[(0,[z375,z7,z2,z13,z4,z6]),(0,[z7,z3,z4,z5,z6,z1382]),(0,[z500,z7,z3,z5,z485,z6]),(0,[z86,z2,z3,z4,z5,z880]),(0,[z7,z41,z151,z2,z152,z5]),(0,[z7,z194,z2,z4,z5,z229]),(0,[z7,z41,z2,z4,z5,z800])],[(0,[z7,z2,z13,z4,z5,z127]),(0,[z7,z41,z2,z4,z265,z6]),(0,[z7,z17,z41,z2,z160,z5]),(0,[z7,z2,z13,z4,z524,z6])],[(0,[z429,z2,z116,z4,z5,z6]),(0,[z7,z2,z236,z4,z11,z6]),(0,[z7,z2,z4,z5,z6,z1383]),(0,[z7,z227,z2,z13,z5,z6]),(0,[z7,z194,z2,z4,z30,z6])],[(0,[z7,z2,z3,z1384,z5,z6]),(0,[z7,z2,z13,z4,z5,z815]),(0,[z7,z195,z2,z13,z4,z5]),(0,[z7,z41,z2,z4,z1139,z6])],[(0,[z7,z432,z2,z116,z4,z5]),(0,[z75,z2,z3,z4,z868,z6]),(0,[z7,z2,z4,z5,z6,z1385]),(0,[z7,z2,z4,z5,z1386,z6]),(0,[z7,z41,z2,z4,z5,z487]),(0,[z1387,z2,z3,z4,z5,z6]),(0,[z90,z7,z101,z4,z5,z6]),(0,[z7,z2,z1388,z4,z5,z6])],[(0,[z7,z2,z1389,z4,z5,z6]),(0,[z500,z7,z3,z4,z5,z188]),(0,[z7,z2,z4,z495,z5,z23]),(0,[z7,z2,z3,z4,z1390,z6]),(0,[z112,z7,z72,z4,z5,z24]),(0,[z7,z2,z1391,z4,z5,z6])],[(0,[z7,z420,z41,z2,z4,z5]),(0,[z7,z2,z3,z1279,z5,z6]),(0,[z7,z2,z4,z5,z20,z6])],[(0,[z7,z2,z4,z5,z1392,z6]),(0,[z7,z41,z2,z4,z286,z6]),(0,[z7,z2,z4,z11,z5,z182])],[(0,[z7,z1393,z2,z3,z4,z6]),(0,[z7,z2,z13,z178,z4,z6])],[(0,[z849,z54,z3,z4,z5,z6])],[(0,[z7,z2,z261,z359,z5,z6]),(0,[z7,z2,z230,z4,z5,z47]),(0,[z7,z2,z3,z1394,z5,z6])]],
   [[(0,[z7,z2,z4,z5,z1395,z6]),(0,[z7,z2,z3,z4,z6,z1396]),(0,[z7,z2,z3,z152,z19,z5])],[(0,[z7,z2,z3,z1397,z5,z6]),(0,[z62,z7,z12,z2,z13,z6]),(0,[z7,z1398,z2,z4,z5,z6])],[(0,[z0,z2,z751,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z504])],[(0,[z7,z420,z41,z2,z5,z55])],[],[(0,[z7,z2,z261,z4,z5,z74]),(0,[z2,z3,z4,z224,z368,z6]),(0,[z7,z2,z115,z4,z47,z6]),(0,[z7,z2,z257,z4,z5,z6]),(0,[z836,z7,z170,z2,z4,z5]),(0,[z7,z17,z2,z472,z4,z5])],[(0,[z7,z2,z1399,z4,z5,z6]),(0,[z7,z2,z3,z4,z999,z6]),(0,[z7,z2,z3,z4,z6,z1400]),(0,[z7,z2,z13,z4,z848,z5])],[(0,[z7,z2,z1401,z4,z5,z6]),(0,[z7,z41,z2,z4,z5,z55]),(0,[z7,z2,z4,z5,z6,z1402])],[(0,[z619,z2,z116,z4,z5,z6]),(0,[z7,z2,z125,z4,z5,z139]),(0,[z96,z41,z2,z143,z5,z6])],[(0,[z7,z2,z3,z4,z1403,z6]),(0,[z480,z7,z2,z493,z4,z6]),(0,[z95,z2,z13,z126,z5,z6]),(0,[z7,z41,z2,z211,z5,z6]),(0,[z7,z2,z4,z43,z5,z229]),(0,[z7,z17,z41,z2,z4,z5])],[(0,[z7,z41,z2,z4,z5,z358]),(0,[z7,z2,z1404,z4,z5,z6]),(0,[z7,z2,z4,z11,z6,z513])],[(0,[z7,z2,z234,z4,z413,z6]),(0,[z7,z2,z493,z79,z4,z6]),(0,[z630,z7,z3,z160,z5,z6]),(0,[z7,z2,z364,z11,z5,z6]),(0,[z512,z7,z17,z2,z4,z5]),(0,[z7,z2,z13,z4,z6,z300])],[(0,[z7,z215,z3,z175,z5,z6])],[(0,[z7,z2,z1405,z4,z5,z6]),(0,[z7,z2,z214,z4,z5,z6]),(0,[z7,z2,z3,z4,z173,z766])],[(0,[z1,z2,z103,z4,z5,z6]),(0,[z7,z2,z1406,z4,z5,z6])],[(0,[z7,z2,z1407,z3,z5,z6]),(0,[z7,z2,z31,z4,z1043,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 492) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 492).take 484) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 976).take 481) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1457)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [492, 484, 481] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 106).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 106).take 112).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 218).take 121).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 339).take 113).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 452).take 60).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [106, 112, 121, 113, 60] = true :=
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

end PEqualNP.Outside.L_meta_123232

theorem PEqualNP.Outside.L_meta_123232 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3940589728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3940589728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_123232.solve