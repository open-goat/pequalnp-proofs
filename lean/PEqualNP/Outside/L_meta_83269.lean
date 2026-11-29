import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83269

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
  Nat.testBit (3901270152 * 2 ^ 32 + 2827526272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0xd00000d536b36b5b#64 ++ 0xff7fc1ffffffffff#64 : BitVec 128),
   (0x49001e2a8b58b5c5#64 ++ 0xddeefe3f8ff8ffc7#64 : BitVec 128),
   (0x84496f4cd18d18ae#64 ++ 0xebb5ffccf18f18ff#64 : BitVec 128),
   (0x0324f7b0ee0ee0f0#64 ++ 0x32d57ff0fe0fe0f8#64 : BitVec 128),
   (0x00e3fbff000fde00#64 ++ 0x3ce67fff000fff00#64 : BitVec 128),
   (0x001ffdfffde00000#64 ++ 0x00f87ffffff00000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [14, 7]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x001ffdfffde00000 0x00f87ffffff00000

def z1 : W := mkw 0x00e3fbff000fde00 0x3ce67fff000fff00

def z2 : W := mkw 0x0324f7b0ee0ee0f0 0x32d57ff0fe0fe0f8

def z3 : W := mkw 0x49001e2a8b58b5c5 0xddeefe3f8ff8ffc7

def z4 : W := mkw 0x844000000001180e 0xc900800000001807

def z5 : W := mkw 0x84496f4cd18d18ae 0xebb5ffccf18f18ff

def z6 : W := mkw 0xd00000d536b36b5b 0xff7fc1ffffffffff

def z7 : W := mkw 0x84496744d08d08aa 0x22957fc0f00f00f8

def z8 : W := mkw 0xcd400200021dbdef 0xff078000000fffff

def z9 : W := mkw 0x0224e790e40e40b0 0x22957fc0f00f00f8

def z10 : W := mkw 0x0018000011e00000 0x0008000001f00000

def z11 : W := mkw 0x023fe1d574a64030 0x221101c070070038

def z12 : W := mkw 0x04496f08c10c10a4 0x00803e0000000000

def z13 : W := mkw 0x490004008b5021c5 0xc10880008ff000c7

def z14 : W := mkw 0x5000009126326351 0x144a00330e70e700

def z15 : W := mkw 0x00416b4c000d1800 0x28a47fcc000f1800

def z16 : W := mkw 0x800000441081080a 0xeb35c1ccf18f18ff

def z17 : W := mkw 0x0000009100024200 0x144200330000e700

def z18 : W := mkw 0x00e002d5000fde00 0x3c6641ff000fff00

def z19 : W := mkw 0x00006700c00c00a0 0x22957fc0f00f00f8

def z20 : W := mkw 0x49007f2acb5cb5e5 0xffffffffffffffff

def z21 : W := mkw 0x0003f9ff00000000 0x00e07fff00000000

def z22 : W := mkw 0x00a290b30002c600 0x144200330000e700

def z23 : W := mkw 0x03e7ffffee0ffef0 0x3ef77ffffe0ffff8

def z24 : W := mkw 0x4000000002102141 0xdd6ec03f8ff8ffc7

def z25 : W := mkw 0xd9001effbffbffdf 0xffffffffffffffff

def z26 : W := mkw 0x84496344508d18ae 0xeb1581c0700f18ff

def z27 : W := mkw 0x003ffffffdeec000 0x30fc7fffffffe000

def z28 : W := mkw 0xd224e1d576b76b7b 0xff7fc1ffffffffff

def z29 : W := mkw 0x0000060080080080 0x00847e00800800c0

def z30 : W := mkw 0x09001e2a89489484 0x00803e0000000000

def z31 : W := mkw 0xd0096dddf7b36b5b 0xffffffffffffffff

def z32 : W := mkw 0x0324f720ca0ee0f0 0x32853e00000fe0f8

def z33 : W := mkw 0x84080e08d18810ae 0xcbb5fe0cf18818ff

def z34 : W := mkw 0x800000441081080a 0xc920800c01801807

def z35 : W := mkw 0x8449084c1181180e 0xc920800c01801807

def z36 : W := mkw 0x00000e0881081084 0xc9a4fe0c818818c7

def z37 : W := mkw 0xcd080400dbd021ef 0xc3198000fff000ff

def z38 : W := mkw 0xcd497f6edbddbdef 0xffffffffffffffff

def z39 : W := mkw 0x000000d534a00000 0x007841fffff00000

def z40 : W := mkw 0x00096d4cd1800000 0x00b07fccf1800000

def z41 : W := mkw 0x00e00200000fde00 0x3c060000000fff00

def z42 : W := mkw 0x03040400ee0020f0 0x02110000fe0000f8

def z43 : W := mkw 0x0000102208400000 0x004800330e700000

def z44 : W := mkw 0x490002000218b5c5 0xdd0680000008ffc7

def z45 : W := mkw 0x84ebffffd18fdeae 0xfff7fffff18fffff

def z46 : W := mkw 0x0324f720c80c80a0 0x00803e0000000000

def z47 : W := mkw 0x00001cffbde00000 0x00f87ffffff00000

def z48 : W := mkw 0x00001c2a89400000 0x00e87e3f8ff00000

def z49 : W := mkw 0x0020f3b0000ec000 0x30c47ff0000fe000

def z50 : W := mkw 0xd90002d536bbffdf 0xff7fc1ffffffffff

def z51 : W := mkw 0x00001a2a00089400 0x1ce67e3f0008ff00

def z52 : W := mkw 0x00e3e1d500074a00 0x200001c000070000

def z53 : W := mkw 0x49e3ffff8b5fffc5 0xfdeeffff8fffffc7

def z54 : W := mkw 0x010016208a08a0c0 0x10c47e308e08e0c0

def z55 : W := mkw 0x0224e19064064030 0x221101c070070038

def z56 : W := mkw 0x49001e2a8b58b5c5 0x14ca3e330e70e700

def z57 : W := mkw 0x0324f720c80c80a0 0x22957fc0f00f00f8

def z58 : W := mkw 0x0000182a00000000 0x00e07e3f00000000

def z59 : W := mkw 0x491ffffffff8b5c5 0xddfefffffff8ffc7

def z60 : W := mkw 0x4b24ffbaef5ef5f5 0xffffffffffffffff

def z61 : W := mkw 0x0336f7b3ee6ee0f0 0x32dd7ff3fe7fe0f8

def z62 : W := mkw 0xd01ffdfffff36b5b 0xffffffffffffffff

def z63 : W := mkw 0x84cb6f4fd18d1eae 0xefb7ffcff18f1fff

def z64 : W := mkw 0x9224e1d574a74a3a 0x221101c070070038

def z65 : W := mkw 0xd324f7f5febfebfb 0xffffffffffffffff

def z66 : W := mkw 0x00e01a2a000fde00 0x3ce67e3f000fff00

def z67 : W := mkw 0x501690b32e726351 0x144a00330e70e700

def z68 : W := mkw 0xd01ffdfffdf10b0b 0xcdfafffffff01f07

def z69 : W := mkw 0x001fe1d574a00000 0x001001c070000000

def z70 : W := mkw 0x900000d534a34a1a 0x221101c070070038

def z71 : W := mkw 0x001690b32c600000 0x004800330e700000

def z72 : W := mkw 0x03206700c20ee0f0 0x32957fc0f00fe0f8

def z73 : W := mkw 0x490010220a50a541 0x144a00330e70e700

def z74 : W := mkw 0xd0c3084f10b11f0b 0xcd2a800f01f01f07

def z75 : W := mkw 0xd0e3fbff36bfff5b 0xffffffffffffffff

def z76 : W := mkw 0x001c0400fde00000 0x00180000fff00000

def z77 : W := mkw 0xd01690f73ef36b5b 0xff7fc1ffffffffff

def z78 : W := mkw 0xd324f7b0febee1fb 0xf3ddfff0ffffe0ff

def z79 : W := mkw 0x00000c0881000000 0x00a07e0c81800000

def z80 : W := mkw 0x4b24f7b0ee1ef5f5 0xffd7fff0fe0fffff

def z81 : W := mkw 0x00dffdfffde11e00 0x0cfa7ffffff01f00

def z82 : W := mkw 0x84080400d18000ae 0xc3118000f18000ff

def z83 : W := mkw 0x0020fbba000ed400 0x3ce67fff000fff00

def z84 : W := mkw 0x4d497f2acb5cb5e5 0xddeefe3f8ff8ffc7

def z85 : W := mkw 0x0020f7b0c00ec0a0 0x32d57ff0f00fe0f8

def z86 : W := mkw 0x49001e2a8b58b5c5 0xc188be008ff000c7

def z87 : W := mkw 0xd9000200021bffdf 0xff078000000fffff

def z88 : W := mkw 0x031ffdffffe020f0 0x02f97ffffff000f8

def z89 : W := mkw 0x0324f7b0ec0ec0b0 0x22913fc070070038

def z90 : W := mkw 0x0324ffbaef4ee0f0 0x32fd7fffffffe0f8

def z91 : W := mkw 0x0004f5b0ec000000 0x00d07ff0fe000000

def z92 : W := mkw 0x845ffffffded18ae 0xebfdffffffff18ff

def z93 : W := mkw 0x00e3fb2a000c9400 0x00803e0000000000

def z94 : W := mkw 0x0d497f2ac94c94a4 0x00803e0000000000

def z95 : W := mkw 0x801ffdfffde1080a 0xebfdffffffff18ff

def z96 : W := mkw 0x0800080a01401404 0x0000000000000000

def z97 : W := mkw 0x8324f7f4fe8fe8fa 0xfbf5fffcff8ff8ff

def z98 : W := mkw 0xd01c04d5fff36b5b 0xff7fc1ffffffffff

def z99 : W := mkw 0x490016208a18b5c5 0xddc6fe308e08ffc7

def z100 : W := mkw 0x900000d534a34a1a 0x227941fffff70038

def z101 : W := mkw 0x49ffffffffffffc5 0xfdfeffffffffffc7

def z102 : W := mkw 0x0004f5b0ee026050 0x32d57ff0fe0fe0f8

def z103 : W := mkw 0x0016f5b3ec600000 0x00d87ff3fe700000

def z104 : W := mkw 0x00e3f9ff00074a00 0x20e07fff00070000

def z105 : W := mkw 0x00c3084f00011e00 0x0c22000f00001f00

def z106 : W := mkw 0x03e7ffbaee0ef4f0 0x32d57ff0fe0fe0f8

def z107 : W := mkw 0x0004fdbaed400000 0x00f87ffffff00000

def z108 : W := mkw 0x4900182a0b50b545 0xdd6a803f0ff0ff07

def z109 : W := mkw 0x49001effbff8b5c5 0xddfefffffff8ffc7

def z110 : W := mkw 0x001c1c2afde00000 0x00f87e3ffff00000

def z111 : W := mkw 0x032490b02e02e050 0x104000300e00e000

def z112 : W := mkw 0x0000009124200000 0x004800330e700000

def z113 : W := mkw 0x84496d4cd181180e 0xc9b0ffccf1801807

def z114 : W := mkw 0x001ffd2ac9400000 0x00803e0000000000

def z115 : W := mkw 0x0000000000000000 0x0000000000000000

def z116 : W := mkw 0x00c31a6f00099e00 0x1ce67e3f0008ff00

def z117 : W := mkw 0xd80008df37f37f5f 0xff7fc1ffffffffff

def z118 : W := mkw 0x010010200a00a040 0x104000300e00e000

def z119 : W := mkw 0x00b690b32c62c600 0x144a00330e70e700

def z120 : W := mkw 0xd00000d502136b5b 0xff67c1ff000fffff

def z121 : W := mkw 0x84496b4c118d180e 0xe9a4ffcc018f1807

def z122 : W := mkw 0x0004f5f5fca00000 0x00f87ffffff00000

def z123 : W := mkw 0x00e3fbff34afde00 0x3cfe7fffffffff00

def z124 : W := mkw 0x00001aff000bde00 0x3ce67fff000fff00

def z125 : W := mkw 0x0224f5b0ec064030 0x22d17ff0fe070038

def z126 : W := mkw 0x901fe1d574a34a1a 0x221101c070070038

def z127 : W := mkw 0x00a2f3b3000ec600 0x34c67ff3000fe700

def z128 : W := mkw 0x876df7f4fe8fe8fa 0x32d57ff0fe0fe0f8

def z129 : W := mkw 0x000000d534a34a00 0x3c7e41ffffffff00

def z130 : W := mkw 0xd90004d5bff36bdf 0xff7fc1ffffffffff

def z131 : W := mkw 0x8449084c1181180e 0xeb35c1ccf18f18ff

def z132 : W := mkw 0x49000000021021c5 0xc1008000000000c7

def z133 : W := mkw 0x001fe5d5fde00000 0x001801c0fff00000

def z134 : W := mkw 0x033fffffffeee0f0 0x32fd7fffffffe0f8

def z135 : W := mkw 0x00a000000002c600 0x140200000000e700

def z136 : W := mkw 0x010004008a0020c0 0x000000008e0000c0

def z137 : W := mkw 0xd000004510b10b0b 0xcd2a800f01f01f07

def z138 : W := mkw 0x4b24f7b0ef5ee1f5 0xf3ddfff0ffffe0ff

def z139 : W := mkw 0x0224f3b0640ec030 0x32d57ff0700fe038

def z140 : W := mkw 0x033fffbaef4ee0f0 0x32d57ff0fe0fe0f8

def z141 : W := mkw 0x490002000218b5c5 0xdd6ec03f8ff8ffc7

def z142 : W := mkw 0x501ffdfffff26351 0x14fa7ffffff0e700

def z143 : W := mkw 0x00fffffffdefde00 0x3cfe7fffffffff00

def z144 : W := mkw 0x4800080a01501505 0xcd2a800f01f01f07

def z145 : W := mkw 0x0000009026026050 0x325541f0fe0fe0f8

def z146 : W := mkw 0x001ffdfffde34a00 0x3cfe7fffffffff00

def z147 : W := mkw 0x001400002c600000 0x000800000e700000

def z148 : W := mkw 0x0009084c11800000 0x0020000c01800000

def z149 : W := mkw 0x00a2902200008400 0x0000000000000000

def z150 : W := mkw 0x80006744d08d08aa 0xebb5ffccf18f18ff

def z151 : W := mkw 0xd0c308df36b37f5b 0xff7fc1ffffffffff

def z152 : W := mkw 0x4324f7b0ee1ee1f1 0xffffffffffffffff

def z153 : W := mkw 0x00416bdd000f5a00 0x3ce67fff000fff00

def z154 : W := mkw 0xd4496fddf7bf7bff 0xffffffffffffffff

def z155 : W := mkw 0x00e3e3d5000fde00 0x3c0601c0000fff00

def z156 : W := mkw 0x00e16b4c000fde00 0x3ca67fcc000fff00

def z157 : W := mkw 0x00006f08c10c10a4 0xebb5ffccf18f18ff

def z158 : W := mkw 0x841c0400fde000ae 0xc3198000fff000ff

def z159 : W := mkw 0x84086700d18c00ae 0xe395ffc0f18f00ff

def z160 : W := mkw 0x0000004500010a00 0x0c22000f00001f00

def z161 : W := mkw 0xcd491e6e9bd9bdcf 0xddeefe3f8ff8ffc7

def z162 : W := mkw 0xd000000036b0215b 0xc3198000fff000ff

def z163 : W := mkw 0x84496b4c508d182a 0x2ab57fcc700f1838

def z164 : W := mkw 0x0004e19064000000 0x001001c070000000

def z165 : W := mkw 0xd01b084f11f10b0b 0xcd2a800f01f01f07

def z166 : W := mkw 0x01001e2a8a08b4c0 0x1ce67e3f8e08ffc0

def z167 : W := mkw 0x90e3e1d534a74a1a 0x221101c070070038

def z168 : W := mkw 0xcc496f4ed1dd1daf 0xefbfffcff1ff1fff

def z169 : W := mkw 0x00096dddf5a00000 0x00f87ffffff00000

def z170 : W := mkw 0x00e30a4f000fde00 0x3c26000f000fff00

def z171 : W := mkw 0x03046700ee0c20f0 0x22957fc0fe0f00f8

def z172 : W := mkw 0x02e7fbff640fde30 0x3ef77fff700fff38

def z173 : W := mkw 0x03e7ff2ac80c94a0 0x00803e0000000000

def z174 : W := mkw 0xd9e3ffffbfffffdf 0xffffffffffffffff

def z175 : W := mkw 0x091ffffffde89484 0x00f87ffffff00000

def z176 : W := mkw 0xd000000002136b5b 0xff078000000fffff

def z177 : W := mkw 0x00e3ffff894fde00 0x3cee7fff8fffff00

def z178 : W := mkw 0xd4496f4cf7bd39ff 0xebbdffccffff18ff

def z179 : W := mkw 0x001b084f11e00000 0x0028000f01f00000

def z180 : W := mkw 0x03200200020ee0f0 0x32050000000fe0f8

def z181 : W := mkw 0x0020f320000c8000 0x00803e0000000000

def z182 : W := mkw 0xd0001aff36bbff5b 0xffffffffffffffff

def z183 : W := mkw 0x000000d500034a00 0x3c6641ff000fff00

def z184 : W := mkw 0x4000000002102141 0xc10880008ff000c7

def z185 : W := mkw 0xd000000002136b5b 0xff6fc03f8fffffff

def z186 : W := mkw 0x00080400d1800000 0x00100000f1800000

def z187 : W := mkw 0xd44002d536bf7bff 0xff7fc1ffffffffff

def z188 : W := mkw 0x5324f7b1ee3ee3f1 0x36df7ff3fe7fe7f8

def z189 : W := mkw 0xcc49084e11d11d0f 0xcd2a800f01f01f07

def z190 : W := mkw 0xd10016f5bebbebdb 0xffffffffffffffff

def z191 : W := mkw 0x00001c2a89400000 0x00803e0000000000

def z192 : W := mkw 0x9324f7f5feafeafa 0x32d57ff0fe0fe0f8

def z193 : W := mkw 0x001ff5f5fca00000 0x00d07ff0fe000000

def z194 : W := mkw 0x00169cbbad600000 0x00e87e3f8ff00000

def z195 : W := mkw 0xd449084d11b11b0f 0xcd2a800f01f01f07

def z196 : W := mkw 0x490012220a58b5c5 0xdd4e80330e78ffc7

def z197 : W := mkw 0x84ebe1d550874a2a 0x221101c070070038

def z198 : W := mkw 0x023ffdfffde64030 0x22f97ffffff70038

def z199 : W := mkw 0x00e3fb6e000d9c00 0x28a47fcc000f1800

def z200 : W := mkw 0x490006008b58b5c5 0xdd0e80008ff8ffc7

def z201 : W := mkw 0x0900040089400084 0x0000000000000000

def z202 : W := mkw 0x04496f4cc10d18a4 0x28a47fcc000f1800

def z203 : W := mkw 0x001cf5b0fde00000 0x00d87ff0fff00000

def z204 : W := mkw 0x001d6d4cfde00000 0x00b87fccfff00000

def z205 : W := mkw 0x491c1e2afff8b5c5 0xddfefe3ffff8ffc7

def z206 : W := mkw 0x033fff2ac94c80a0 0x00803e0000000000

def z207 : W := mkw 0x0120f7b08a0ee0c0 0x30c47ff08e0fe0c0

def z208 : W := mkw 0x001b08df35e00000 0x007841fffff00000

def z209 : W := mkw 0x844961445085082a 0x221101c070070038

def z210 : W := mkw 0x84497f6ed9cd18ae 0xebfdffffffff18ff

def z211 : W := mkw 0x84496f08c10d18ae 0xeb85be00000f18ff

def z212 : W := mkw 0xd4400200021f7bff 0xff078000000fffff

def z213 : W := mkw 0x84400200000d18ae 0xeb058000000f18ff

def z214 : W := mkw 0xd000000036b0215b 0xdf7fc03ffff8ffff

def z215 : W := mkw 0x0000040081000084 0xc1008000818000c7

def z216 : W := mkw 0x40001a2a0218b541 0xddeefe3f8ff8ffc7

def z217 : W := mkw 0x001fe10040000000 0x0000000000000000

def z218 : W := mkw 0x00bffdfffde2c600 0x14fa7ffffff0e700

def z219 : W := mkw 0x00006500c0000000 0x00907fc0f0000000

def z220 : W := mkw 0x00c3080a00001400 0x0000000000000000

def z221 : W := mkw 0x845ffdfffde5082a 0x22f97ffffff70038

def z222 : W := mkw 0x00fffdfffde74a00 0x20f87ffffff70000

def z223 : W := mkw 0x00e3fbbb000ed600 0x14c23e330000e700

def z224 : W := mkw 0x0000f1b000000000 0x00c07ff000000000

def z225 : W := mkw 0xd000009026136b5b 0xff57c1f0fe0fffff

def z226 : W := mkw 0x0001694c00000000 0x00a07fcc00000000

def z227 : W := mkw 0xd01c0400fff0215b 0xc3198000fff000ff

def z228 : W := mkw 0xd91ffffffffbffdf 0xffffffffffffffff

def z229 : W := mkw 0x076dffb8ef0ef0f4 0x32d57ff0fe0fe0f8

def z230 : W := mkw 0x84fffffffdefdeae 0xffffffffffffffff

def z231 : W := mkw 0x0003f9ff34a00000 0x00f87ffffff00000

def z232 : W := mkw 0x09001e2a89489484 0x1ce67e3f0008ff00

def z233 : W := mkw 0xd0001cffbff36b5b 0xffffffffffffffff

def z234 : W := mkw 0x845b084f11e1180e 0xc928800f01f01807

def z235 : W := mkw 0x84496fddf5ad18ae 0xebfdffffffff18ff

def z236 : W := mkw 0x84400244108d18ae 0xeb35c1ccf18f18ff

def z237 : W := mkw 0x84ebfbff118fde0e 0xfde6ffff018fff07

def z238 : W := mkw 0xd3200200021febfb 0xff078000000fffff

def z239 : W := mkw 0x00fffbff74afde00 0x3cf67fff700fff00

def z240 : W := mkw 0x00416b08000c1000 0x00803e0000000000

def z241 : W := mkw 0x0017f9ff2c600000 0x00e87fff0e700000

def z242 : W := mkw 0x00e3fb2a000fde00 0x3c863e00000fff00

def z243 : W := mkw 0x00e0f3b0000fde00 0x3cc67ff0000fff00

def z244 : W := mkw 0x0004f7b0ec0c00a0 0x22d57ff0fe0f00f8

def z245 : W := mkw 0x8449694c5185182e 0xeb3181cc7187183f

def z246 : W := mkw 0x845ffdfffde1180e 0xc9f8fffffff01807

def z247 : W := mkw 0x49001ebaaf5af5d5 0xffffffffffffffff

def z248 : W := mkw 0x001ffffffdec00a0 0x22fd7fffffff00f8

def z249 : W := mkw 0x0b24ff2ac94c94a4 0x00803e0000000000

def z250 : W := mkw 0x876dfffcff8ff8fe 0xfbf5fffcff8ff8ff

def z251 : W := mkw 0x490016228a58a5c1 0x14ce7e338e78e7c0

def z252 : W := mkw 0x09001e2a89489484 0xc9a4fe0c818818c7

def z253 : W := mkw 0xd9001e2a8b5bffdf 0xffeffe3f8fffffff

def z254 : W := mkw 0x490014228b50a5c5 0xd54a80338ff0e7c7

def z255 : W := mkw 0x00fbfbff11efde00 0x3cee7fff01ffff00

def z256 : W := mkw 0x40001c2a8b502141 0xddeefe3f8ff8ffc7

def z257 : W := mkw 0x03200290260ee0f0 0x325541f0fe0fe0f8

def z258 : W := mkw 0xd3040400feb021fb 0xc3198000fff000ff

def z259 : W := mkw 0x49e3ff2a8b5cb5c5 0xddeefe3f8ff8ffc7

def z260 : W := mkw 0x48001c2a89501505 0xcdeafe3f8ff01f07

def z261 : W := mkw 0x030400002e002050 0x000000000e000000

def z262 : W := mkw 0x0449080801001004 0x0000000000000000

def z263 : W := mkw 0xd44961d576b76b7b 0xff7fc1ffffffffff

def z264 : W := mkw 0x50e3fbff263fff51 0x3cee7fff0e7fff00

def z265 : W := mkw 0x0900020000089484 0x0000000000000000

def z266 : W := mkw 0xd0ffffffffffff5b 0xffffffffffffffff

def z267 : W := mkw 0xcd496f4cd39dbdef 0xffb7ffccf18fffff

def z268 : W := mkw 0x590010b32e72e751 0x144a00330e70e700

def z269 : W := mkw 0x00040400ec000000 0x00100000fe000000

def z270 : W := mkw 0x4b24f7b2ee5ee5f1 0x36df7ff3fe7fe7f8

def z271 : W := mkw 0x4920ffba8b5ef5c5 0xfdeeffff8fffffc7

def z272 : W := mkw 0x0000000026002050 0x02110000fe0000f8

def z273 : W := mkw 0x0003fdff89400000 0x00e87fff8ff00000

def z274 : W := mkw 0x491ffdfffff021c5 0xc1f8fffffff000c7

def z275 : W := mkw 0x001ffdbbed600000 0x00c83e330e700000

def z276 : W := mkw 0xd00000d510b34b0b 0xfd6ec1ff01ffff07

def z277 : W := mkw 0xd9000400bff021df 0xc3198000fff000ff

def z278 : W := mkw 0x491c0400fff021c5 0xc1188000fff000c7

def z279 : W := mkw 0x00000e0881081084 0x00803e0000000000

def z280 : W := mkw 0x076dff28c90c90a4 0x00803e0000000000

def z281 : W := mkw 0x5000009126326351 0xdd6ec03f8ff8ffc7

def z282 : W := mkw 0x00001e2a89481084 0xc9ecfe3f8ff818c7

def z283 : W := mkw 0x0324f3b02e0ee050 0x30c47ff00e0fe000

def z284 : W := mkw 0x0000000000000000 0x221541c0f00f00f8

def z285 : W := mkw 0x000dfdfcfd800000 0x00f07ffcff800000

def z286 : W := mkw 0x80e3fbff108fde0a 0xfff7fffff18fffff

def z287 : W := mkw 0x0003e1d500000000 0x000001c000000000

def z288 : W := mkw 0x0003f9ff00034a00 0x3ce67fff000fff00

def z289 : W := mkw 0xc00000441291294b 0xff7fc1ffffffffff

def z290 : W := mkw 0x0000000000000000 0x0068403f8ff00000

def z291 : W := mkw 0x84ebff6ed18d9cae 0xebb5ffccf18f18ff

def z292 : W := mkw 0x00e398ff0003de00 0x1c62003f0000ff00

def z293 : W := mkw 0x010016b0ae0ae0d0 0x32d57ff0fe0fe0f8

def z294 : W := mkw 0x4000000002102141 0x144a00330e70e700

def z295 : W := mkw 0x09e3ffff894fde84 0x3ce67fff000fff00

def z296 : W := mkw 0x844bffffd18d18ae 0xebf5fffff18f18ff

def z297 : W := mkw 0x844000000005082a 0x2201000000070038

def z298 : W := mkw 0x4903ffff8b58b5c5 0xddeeffff8ff8ffc7

def z299 : W := mkw 0x0003fbff00089400 0x1ce67fff0008ff00

def z300 : W := mkw 0x872cf7b0ff8ee0fe 0xf3d5fff0ff8fe0ff

def z301 : W := mkw 0x00e0000000074a00 0x2000000000070000

def z302 : W := mkw 0x03200200000c80a0 0x0000000000000000

def z303 : W := mkw 0x0009614450800000 0x001001c070000000

def z304 : W := mkw 0x900000d534a34a1a 0x3e7741ff700fff38

def z305 : W := mkw 0x84e00200000fdeae 0xff078000000fffff

def z306 : W := mkw 0x0324f720ee0ca0f0 0x02913e00fe0000f8

def z307 : W := mkw 0x85497f6cdb8db8ee 0xfbf5fffcff8ff8ff

def z308 : W := mkw 0x84496f08d18c10ae 0xc391be00f18000ff

def z309 : W := mkw 0x033690b32e62e050 0x104800330e70e000

def z310 : W := mkw 0xd000009036b2615b 0xf35dc1f0ffffe0ff

def z311 : W := mkw 0x84cb084f11811e0e 0xcd22800f01801f07

def z312 : W := mkw 0xd00000d536b36b5b 0x365b01f37e77e738

def z313 : W := mkw 0x900000d534a34a1a 0xeb35c1ccf18f18ff

def z314 : W := mkw 0x00a29abb000ad600 0x1ce67e3f0008ff00

def z315 : W := mkw 0x0000000000034a00 0x3c060000000fff00

def z316 : W := mkw 0x091fff2ac9489484 0x00803e0000000000

def z317 : W := mkw 0x0324e390660ee0f0 0x321501c0700fe0f8

def z318 : W := mkw 0xd90010f73ef3ef5b 0xff7fc1ffffffffff

def z319 : W := mkw 0xd00000d536b36b5b 0xe31981c0fff700ff

def z320 : W := mkw 0x0000102200008400 0x144200330000e700

def z321 : W := mkw 0x03041620ee08a0f0 0x12d57e30fe08e0f8

def z322 : W := mkw 0x49001a2a0a58b541 0x1cee7e3f0e78ff00

def z323 : W := mkw 0x033ffdffffe2e050 0x10f87ffffff0e000

def z324 : W := mkw 0x0000004510a00000 0x0028000f01f00000

def z325 : W := mkw 0x0000142088000000 0x00c07e308e000000

def z326 : W := mkw 0x0020e19000064000 0x200001c000070000

def z327 : W := mkw 0x03e7fbff2e0ffe50 0x3ce67fff0e0fff00

def z328 : W := mkw 0x00417b6e000d9c00 0x3ce67fff000fff00

def z329 : W := mkw 0x49e3fbff021fffc5 0xfde6ffff000fffc7

def z330 : W := mkw 0x00416f4c810d1884 0xe9a4ffcc818f18c7

def z331 : W := mkw 0x490000000210a541 0x140200000000e700

def z332 : W := mkw 0x4000000002102141 0xdd0680000008ffc7

def z333 : W := mkw 0x0324ffbaee0ef4f0 0x3ef77ffffe0ffff8

def z334 : W := mkw 0x0020f3b0260ee050 0x32d57ff0fe0fe0f8

def z335 : W := mkw 0x00006790e60e60f0 0x32d57ff0fe0fe0f8

def z336 : W := mkw 0x001c04d5fde00000 0x007841fffff00000

def z337 : W := mkw 0x84497f6ed18d9cae 0xfff7fffff18fffff

def z338 : W := mkw 0xd000004536b12b5b 0xcf3b800ffff01fff

def z339 : W := mkw 0x59001ebbaf7af7d5 0xddeefe3f8ff8ffc7

def z340 : W := mkw 0x0000080a00001400 0x0c22000f00001f00

def z341 : W := mkw 0x0204000064000030 0x0211000070000038

def z342 : W := mkw 0x00096d08c1000000 0x00803e0000000000

def z343 : W := mkw 0x90e3fbff34afde1a 0x3ef77fff700fff38

def z344 : W := mkw 0x00e292b3000fde00 0x3c460033000fff00

def z345 : W := mkw 0x04080400c10000a4 0x0000000000000000

def z346 : W := mkw 0x84496d4cd185082a 0x22b17fccf1870038

def z347 : W := mkw 0x0365fffcee0ff8f0 0x3af57ffcfe0ff8f8

def z348 : W := mkw 0xd4080400f7b021ff 0xc3198000fff000ff

def z349 : W := mkw 0x000000d500000000 0x006041ff00000000

def z350 : W := mkw 0x000490b02c000000 0x004000300e000000

def z351 : W := mkw 0x844900441081080a 0x0000000000000000

def z352 : W := mkw 0x00006300000c0000 0x20847fc0000f0000

def z353 : W := mkw 0x00c3004500010a00 0x0000000000000000

def z354 : W := mkw 0x874d6f4cff8d38fe 0xebb5ffccff8f18ff

def z355 : W := mkw 0xd30404d5feb36bfb 0xff7fc1ffffffffff

def z356 : W := mkw 0x49a290b30a52e741 0x144a00330e70e700

def z357 : W := mkw 0xcdebffffdbdfffef 0xffffffffffffffff

def z358 : W := mkw 0x5000009126326351 0x365f41f3fe7fe7f8

def z359 : W := mkw 0x844961445085082a 0xeb35c1ccf18f18ff

def z360 : W := mkw 0x84400e08810d18ae 0xeba5fe0c818f18ff

def z361 : W := mkw 0x4800000001500105 0xc108800001f00007

def z362 : W := mkw 0x0324f7b0ee0ee0f0 0x10c03e300e00e000

def z363 : W := mkw 0x84000000000000ae 0xc3018000000000ff

def z364 : W := mkw 0x03a6f7b3ee0ee6f0 0x36d77ff3fe0fe7f8

def z365 : W := mkw 0x491fff2acb58b5c5 0xddeefe3f8ff8ffc7

def z366 : W := mkw 0x870c0400ff8020fe 0xc3118000ff8000ff

def z367 : W := mkw 0x03000000020020f0 0x02010000000000f8

def z368 : W := mkw 0x001b080a01400000 0x0000000000000000

def z369 : W := mkw 0x00f7fbff2c6fde00 0x3cee7fff0e7fff00

def z370 : W := mkw 0x84480600d18d18ae 0xeb158000f18f18ff

def z371 : W := mkw 0xd800084f11f11f0f 0xcd2a800f01f01f07

def z372 : W := mkw 0x84ebefddd18f5aae 0xebb5ffccf18f18ff

def z373 : W := mkw 0x001ffd2ac9400000 0x00e87e3f8ff00000

def z374 : W := mkw 0x0000040089400000 0x000800008ff00000

def z375 : W := mkw 0x00a290f70003ce00 0x3c6641ff000fff00

def z376 : W := mkw 0x0320f3b0020ee0f0 0x32c57ff0000fe0f8

def z377 : W := mkw 0x00e3fbff000fde00 0x20803fc000070000

def z378 : W := mkw 0x49000e088b5831c5 0xc9acfe0c8ff818c7

def z379 : W := mkw 0x48000e0a81581585 0xcdaefe0f81f81fc7

def z380 : W := mkw 0x00001e2a89489400 0x1cee7e3f8ff8ff00

def z381 : W := mkw 0x0000000000000000 0xc924c00c818818c7

def z382 : W := mkw 0x800000d43683685a 0xfb75c1fcff8ff8ff

def z383 : W := mkw 0xc9001e6e9bd9bdcf 0xffffffffffffffff

def z384 : W := mkw 0x841ffdfffde000ae 0xc3f9fffffff000ff

def z385 : W := mkw 0x0020f3f5000fca00 0x3ce67fff000fff00

def z386 : W := mkw 0xd32490f53eb3eb5b 0xff7fc1ffffffffff

def z387 : W := mkw 0x80000e4c9189188e 0xebb5ffccf18f18ff

def z388 : W := mkw 0xd324f7b0ee1febfb 0xffd7fff0fe0fffff

def z389 : W := mkw 0x490000000a502141 0x000800000e700000

def z390 : W := mkw 0x80416b4c108d180a 0xebb5ffccf18f18ff

def z391 : W := mkw 0x00a3f9ff0002c600 0x14e27fff0000e700

def z392 : W := mkw 0x00fffffffdec9400 0x00f87ffffff00000

def z393 : W := mkw 0x84490e4c9189188e 0xc9a4fe0c818818c7

def z394 : W := mkw 0xd00067d5f6bf6bfb 0xffffffffffffffff

def z395 : W := mkw 0x84ebfbff508fde2a 0x3ef77fff700fff38

def z396 : W := mkw 0x49a29ebb8b5af7c5 0xddeefe3f8ff8ffc7

def z397 : W := mkw 0x410016208a18a1c1 0xddeefe3f8ff8ffc7

def z398 : W := mkw 0x944961d574a74a3a 0x221101c070070038

def z399 : W := mkw 0xd0416bdd36bf7b5b 0xffffffffffffffff

def z400 : W := mkw 0x84496fddd18f5aae 0xfff7fffff18fffff

def z401 : W := mkw 0x84096d4cd18000ae 0xc3b1ffccf18000ff

def z402 : W := mkw 0x001ff9ff74a00000 0x00f07fff70000000

def z403 : W := mkw 0x4904ffbaef58b5c5 0xddfefffffff8ffc7

def z404 : W := mkw 0x50a290b32632e751 0x144a00330e70e700

def z405 : W := mkw 0x844dfffcfd8d18ae 0xebf5fffcff8f18ff

def z406 : W := mkw 0x48c3084f01511f05 0xcd2a800f01f01f07

def z407 : W := mkw 0x001f98ff3de00000 0x0068003f0ff00000

def z408 : W := mkw 0xd004f5f5feb36b5b 0xffffffffffffffff

def z409 : W := mkw 0xd45fffffffff7bff 0xffffffffffffffff

def z410 : W := mkw 0x0324f1b06e06e070 0x325101f07e07e038

def z411 : W := mkw 0x49097f6edbd8b5c5 0xddfefffffff8ffc7

def z412 : W := mkw 0x00e3f1f70007ce00 0x344201f30007e700

def z413 : W := mkw 0x00c308df00035e00 0x3c6641ff000fff00

def z414 : W := mkw 0x0449610040040020 0x0000000000000000

def z415 : W := mkw 0x877fffffffeff8fe 0xfbfdfffffffff8ff

def z416 : W := mkw 0x00000400c00000a0 0x02110000f00000f8

def z417 : W := mkw 0x00e3fbff260ffe50 0x3ef77ffffe0ffff8

def z418 : W := mkw 0x032dfffcff8ee0f0 0x32f57ffcff8fe0f8

def z419 : W := mkw 0x00e3fb6f000d9e00 0x0ca23e0f00001f00

def z420 : W := mkw 0x4b201e2a8b5ef5f5 0xffeffe3f8fffffff

def z421 : W := mkw 0x845b6f4fd1ed18ae 0xebbdffcff1ff18ff

def z422 : W := mkw 0x04ebff2ac10c94a4 0x00803e0000000000

def z423 : W := mkw 0x84e3fbff000fdeae 0xffe7ffff000fffff

def z424 : W := mkw 0x001ffd2afde00000 0x00983e00fff00000

def z425 : W := mkw 0x001b6d4fd1e00000 0x00b87fcff1f00000

def z426 : W := mkw 0x40000e08831831c5 0xddeefe3f8ff8ffc7

def z427 : W := mkw 0x01001e2a8b48a0c0 0x10ec7e3f8ff8e0c0

def z428 : W := mkw 0x532490b12e32e351 0x144a00330e70e700

def z429 : W := mkw 0xdb24ffffffffffff 0xffffffffffffffff

def z430 : W := mkw 0x001690f73ce00000 0x007841fffff00000

def z431 : W := mkw 0x0043fbff000d1800 0x28e47fff000f1800

def z432 : W := mkw 0x4b040400ef5021f5 0xc3198000fff000ff

def z433 : W := mkw 0xd9001e6f9bf9bfcf 0xddeefe3f8ff8ffc7

def z434 : W := mkw 0x032496b0ae0ae0d0 0x10c47e308e08e0c0

def z435 : W := mkw 0x00e3ffffc00fdea0 0x3ef77ffff00ffff8

def z436 : W := mkw 0x490010220a50a541 0xdd6ec03f8ff8ffc7

def z437 : W := mkw 0x0324f5b0ee02e050 0x10d07ff0fe00e000

def z438 : W := mkw 0x00006700c00c00a0 0x00803e0000000000

def z439 : W := mkw 0x0003f92a00000000 0x00803e0000000000

def z440 : W := mkw 0x481b084f11f01505 0xcd2a800f01f01f07

def z441 : W := mkw 0x49001c2a8b50a541 0x14ea7e3f8ff0e700

def z442 : W := mkw 0x49001a2a0218b5c5 0xdde6fe3f0008ffc7

def z443 : W := mkw 0x0324e590ee0660f0 0x221101c0fe0700f8

def z444 : W := mkw 0x001fe9df75e00000 0x003801cf71f00000

def z445 : W := mkw 0x001ffdbaed400000 0x00d07ff0fe000000

def z446 : W := mkw 0x001c0400c9400000 0x0000000000000000

def z447 : W := mkw 0xd01b08df37f36b5b 0xff7fc1ffffffffff

def z448 : W := mkw 0x0000009000024000 0x304441f0000fe000

def z449 : W := mkw 0x0224809024024010 0x0000000000000000

def z450 : W := mkw 0xd00000d536b36b5b 0xff1781c0700fffff

def z451 : W := mkw 0xd3e7fffffebffffb 0xffffffffffffffff

def z452 : W := mkw 0x84080444d18108ae 0xeb35c1ccf18f18ff

def z453 : W := mkw 0x03040490ee0260f0 0x325541f0fe0fe0f8

def z454 : W := mkw 0x5000000100300301 0x040a000300700700

def z455 : W := mkw 0x09001e2a8b48b4c4 0x10c47e308e08e0c0

def z456 : W := mkw 0xd0a290f736b3ef5b 0xff7fc1ffffffffff

def z457 : W := mkw 0x481ffdfffdf01505 0xcdfafffffff01f07

def z458 : W := mkw 0x87600200020ff8fe 0xfb058000000ff8ff

def z459 : W := mkw 0xd44908dd37b37b5f 0xff7fc1ffffffffff

def z460 : W := mkw 0x00ffff2ac94c9400 0x00803e0000000000

def z461 : W := mkw 0x00e3fb2a000c9400 0x1ce67e3f0008ff00

def z462 : W := mkw 0x00001a2a00089400 0x00803e0000000000

def z463 : W := mkw 0x001ffdfffde00000 0x00903fc070000000

def z464 : W := mkw 0x84e96f4cd18fdeae 0xffb7ffccf18fffff

def z465 : W := mkw 0x00416f4cc00d18a0 0x2ab57fccf00f18f8

def z466 : W := mkw 0x84496fdcf78f78fe 0xfbf5fffcff8ff8ff

def z467 : W := mkw 0x0012000300600000 0x0008000300700000

def z468 : W := mkw 0x49001e2a8b58b5c5 0xdd86be000008ffc7

def z469 : W := mkw 0x00e3fbba000ed400 0x30c47ff0000fe000

def z470 : W := mkw 0x876dff6cd98d98ae 0xebb5ffccf18f18ff

def z471 : W := mkw 0x490004008b5021c5 0xdd6ec03f8ff8ffc7

def z472 : W := mkw 0xd000004436b1295b 0xeb3dc1ccffff18ff

def z473 : W := mkw 0x000bfdffd1800000 0x00f07ffff1800000

def z474 : W := mkw 0xd000000036b36b5b 0xff1f8000ffffffff

def z475 : W := mkw 0x032492b02e0ee0f0 0x324500300e0fe0f8

def z476 : W := mkw 0x001bf9ff11e00000 0x00e87fff01f00000

def z477 : W := mkw 0x4b2490b22e52e551 0x144a00330e70e700

def z478 : W := mkw 0xd000004510b10b0b 0xef3fc1cff1ff1fff

def z479 : W := mkw 0x0b24ffbaef4ef4f4 0x32d57ff0fe0fe0f8

def z480 : W := mkw 0x401ffdfffff02141 0xddfefffffff8ffc7

def z481 : W := mkw 0x010002000208a0c0 0x100400000008e0c0

def z482 : W := mkw 0x03040400c80000a0 0x0000000000000000

def z483 : W := mkw 0x845fe1d574a5082a 0x221101c070070038

def z484 : W := mkw 0x032490b02e02e050 0x325541f0fe0fe0f8

def z485 : W := mkw 0x03e3fbff020ffef0 0x3ee77fff000ffff8

def z486 : W := mkw 0x00097d6ed9c00000 0x00f87ffffff00000

def z487 : W := mkw 0x840800001180000e 0xc100800001800007

def z488 : W := mkw 0x000000d526036a50 0x3e7741fffe0ffff8

def z489 : W := mkw 0x0000009026026050 0x104000300e00e000

def z490 : W := mkw 0x49001c2a8b5021c5 0xc1e8fe3f8ff000c7

def z491 : W := mkw 0x49000a0a0358b5c5 0xdd2e800f01f8ffc7

def z492 : W := mkw 0x001ffffffde89400 0x1cfe7ffffff8ff00

def z493 : W := mkw 0x0000020000081084 0xc9048000000818c7

def z494 : W := mkw 0x9000004510a10a0a 0x0000000000000000

def z495 : W := mkw 0x8d497f6ed9cd9cae 0xebb5ffccf18f18ff

def z496 : W := mkw 0x0324f7b0c80ec0a0 0x30c47ff0000fe000

def z497 : W := mkw 0xd000004512b36b5b 0xff2f800f01ffffff

def z498 : W := mkw 0x031c0400ffe020f0 0x02190000fff000f8

def z499 : W := mkw 0x0324f7f5feaee0f0 0x32fd7fffffffe0f8

def z500 : W := mkw 0x0082000300000600 0x0402000300000700

def z501 : W := mkw 0x866de1d47487483a 0x221101c070070038

def z502 : W := mkw 0xd32002d536bfebfb 0xff7fc1ffffffffff

def z503 : W := mkw 0x03e7ffffc80fdea0 0x3ce67fff000fff00

def z504 : W := mkw 0x03a690b32e02e650 0x144200330e00e700

def z505 : W := mkw 0x0000004400010800 0x282441cc000f1800

def z506 : W := mkw 0x4b200200021ef5f5 0xff078000000fffff

def z507 : W := mkw 0x4800000000101505 0xcd02800000001f07

def z508 : W := mkw 0x001e94b3fde00000 0x00580033fff00000

def z509 : W := mkw 0x001ffffffde81084 0xc9fcfffffff818c7

def z510 : W := mkw 0x001f0c4ffde00000 0x0038000ffff00000

def z511 : W := mkw 0x00e3e9df00075e00 0x2c2201cf00071f00

def z512 : W := mkw 0x400000d536b02141 0xdd7ec1fffff8ffc7

def z513 : W := mkw 0x0041084c00011800 0x0820000c00001800

def z514 : W := mkw 0x0324902008008000 0x0000000000000000

def z515 : W := mkw 0x49000e088318b5c5 0xdda6fe0c8188ffc7

def z516 : W := mkw 0xcd496f4cdbdd39ef 0xebbdffccffff18ff

def z517 : W := mkw 0x49417f6e8b5dbdc5 0xfdeeffff8fffffc7

def z518 : W := mkw 0x011fffffffe8a0c0 0x10fc7ffffff8e0c0

def z519 : W := mkw 0xd00000d534b34b1b 0xef3b81cf71f71f3f

def z520 : W := mkw 0x0104f7b0ee08a0c0 0x10d47ff0fe08e0c0

def z521 : W := mkw 0x00c36b4f000d1e00 0x2ca67fcf000f1f00

def z522 : W := mkw 0x0004f520c8000000 0x00803e0000000000

def z523 : W := mkw 0x00096f4cd1881084 0xc9b4ffccf18818c7

def z524 : W := mkw 0x0000000000000000 0x1c66403f0008ff00

def z525 : W := mkw 0xd00000d536b36b5b 0xdd6a803f0ff0ff07

def z526 : W := mkw 0x4b249ebaaf5af5d5 0xddeefe3f8ff8ffc7

def z527 : W := mkw 0x000290b300000000 0x0040003300000000

def z528 : W := mkw 0x901ffdfffde34a1a 0x22f97ffffff70038

def z529 : W := mkw 0x0003084f00000000 0x0020000f00000000

def z530 : W := mkw 0x00001e2a81089484 0xdde6fe3f8188ffc7

def z531 : W := mkw 0x0000080a01400000 0x0028000f01f00000

def z532 : W := mkw 0x4000009026126151 0xff7fc1ffffffffff

def z533 : W := mkw 0x00096f4cd18c00a0 0x22b57fccf18f00f8

def z534 : W := mkw 0x00ffe1d574a74a00 0x201001c070070000

def z535 : W := mkw 0x00e7ffffec0fde00 0x3cf67ffffe0fff00

def z536 : W := mkw 0x800000441081080a 0x221101c070070038

def z537 : W := mkw 0x87696f4cd38ff8fe 0xfbb5ffccf18ff8ff

def z538 : W := mkw 0x84496f4cd18d18ae 0xc9a0be0c01801807

def z539 : W := mkw 0x032494b0ee02e0f0 0x12510030fe00e0f8

def z540 : W := mkw 0x84490c4cd18118ae 0xcb31800cf18018ff

def z541 : W := mkw 0x00e3e10000040000 0x0000000000000000

def z542 : W := mkw 0x84490a4c118d18ae 0xeb25800c018f18ff

def z543 : W := mkw 0x0016902208400000 0x0000000000000000

def z544 : W := mkw 0x001b1c6f99e00000 0x00e87e3f8ff00000

def z545 : W := mkw 0x00e3fbff000c9400 0x00e07fff00000000

def z546 : W := mkw 0x4be7ffffef5ffff5 0xffffffffffffffff

def z547 : W := mkw 0xd0e3e1d536b76b5b 0xff7fc1ffffffffff

def z548 : W := mkw 0xdd497fffffffffff 0xffffffffffffffff

def z549 : W := mkw 0x00400200000d1800 0x28040000000f1800

def z550 : W := mkw 0x84406700c00d18ae 0xeb95ffc0f00f18ff

def z551 : W := mkw 0x00000200000c00a0 0x22050000000f00f8

def z552 : W := mkw 0x94496fddf5af5abe 0xebb5ffccf18f18ff

def z553 : W := mkw 0x033cf7b0ffeee0f0 0x32dd7ff0ffffe0f8

def z554 : W := mkw 0x01e3ffff8a0ffec0 0x3ce67fff8e0fffc0

def z555 : W := mkw 0xd020f3f536bfeb5b 0xffffffffffffffff

def z556 : W := mkw 0xd01ffdfffff0215b 0xc3f9fffffff000ff

def z557 : W := mkw 0x0100162088088080 0x00803e0000000000

def z558 : W := mkw 0x045ffffffdec10a4 0x00f87ffffff00000

def z559 : W := mkw 0x00e3f3f5000fca00 0x30c47ff0000fe000

def z560 : W := mkw 0x0000080801001004 0xc920800c01801807

def z561 : W := mkw 0x87efffffff8ffefe 0xfff7ffffff8fffff

def z562 : W := mkw 0x001ffd6ed9c00000 0x00b07fccf1800000

def z563 : W := mkw 0x8764f7b0ee0ff8fe 0xfbd5fff0fe0ff8ff

def z564 : W := mkw 0x0000020000089400 0x1c0600000008ff00

def z565 : W := mkw 0x03e7f7f5ee0feaf0 0x32d57ff0fe0fe0f8

def z566 : W := mkw 0x0900102208408400 0x0000000000000000

def z567 : W := mkw 0x045fff2ac94c10a4 0x00803e0000000000

def z568 : W := mkw 0x49001e2a89589585 0xcdaabe0f01f01f07

def z569 : W := mkw 0x0023fbff000ec000 0x30e47fff000fe000

def z570 : W := mkw 0x00ebffffd18fde00 0x3cf67ffff18fff00

def z571 : W := mkw 0xcd401e2a8b5dbdef 0xffeffe3f8fffffff

def z572 : W := mkw 0xd000009126336b5b 0xff4f80330e7fffff

def z573 : W := mkw 0xd01fe1d576b36b5b 0xff7fc1ffffffffff

def z574 : W := mkw 0x01001e288b08b0c4 0xd9e4fe3c8f88f8c7

def z575 : W := mkw 0x4b3ffffffffef5f5 0xffffffffffffffff

def z576 : W := mkw 0x48001a2a01589505 0xddeefe3f01f8ff07

def z577 : W := mkw 0xd40804d5f7b36bff 0xff7fc1ffffffffff

def z578 : W := mkw 0x001ff1f77ce00000 0x005801f37e700000

def z579 : W := mkw 0x0000000034a00000 0x00180000fff00000

def z580 : W := mkw 0x00e00200000c9400 0x0000000000000000

def z581 : W := mkw 0x8469fffcd18fd8ae 0xfbf5fffcf18ff8ff

def z582 : W := mkw 0x000000d536a26050 0x327d41ffffffe0f8

def z583 : W := mkw 0x400000d502136b41 0xfd6ec1ff8fffffc7

def z584 : W := mkw 0x0324ffb8ef0ef0f4 0xfbf5fffcff8ff8ff

def z585 : W := mkw 0x01007720ca0ca0e0 0x32d57ff0fe0fe0f8

def z586 : W := mkw 0x005ffffffded1800 0x28fc7fffffff1800

def z587 : W := mkw 0x4800000200500501 0x040a000300700700

def z588 : W := mkw 0x00c3f9ff00011e00 0x0ce27fff00001f00

def z589 : W := mkw 0x84496544d18508ae 0xe31181c0f18700ff

def z590 : W := mkw 0x4b041e2aef58b5f5 0xdffffe3ffff8ffff

def z591 : W := mkw 0x80096d4cd181080a 0xebb5ffccf18f18ff

def z592 : W := mkw 0x001fedddf5a00000 0x00b07fccf1800000

def z593 : W := mkw 0xd00000000210215b 0xc3018000000000ff

def z594 : W := mkw 0x49e01e2a8b5fffc5 0xfdeefe3f8fffffc7

def z595 : W := mkw 0x00496f4cd18d1800 0x28b47fccf18f1800

def z596 : W := mkw 0x0224e19066066070 0x325541f0fe0fe0f8

def z597 : W := mkw 0x03ffffffffeffef0 0x3eff7ffffffffff8

def z598 : W := mkw 0x0007fdffec000000 0x00f07ffffe000000

def z599 : W := mkw 0x033ff7f5feaee0f0 0x32d57ff0fe0fe0f8

def z600 : W := mkw 0x04400200000c10a4 0x0000000000000000

def z601 : W := mkw 0xcf6dfffeffdffdff 0xffffffffffffffff

def z602 : W := mkw 0xd4ebfffff7bfffff 0xffffffffffffffff

def z603 : W := mkw 0x0000009024000000 0x005041f0fe000000

def z604 : W := mkw 0x032000000202e050 0x100000000000e000

def z605 : W := mkw 0xd76dfffdffbffbff 0xffffffffffffffff

def z606 : W := mkw 0x04496f08c10c10a4 0x22957fc0f00f00f8

def z607 : W := mkw 0x09e3ff2a894c9484 0x00803e0000000000

def z608 : W := mkw 0x04496f4cd18c10a4 0x00b07fccf1800000

def z609 : W := mkw 0x4b24ff2acb5cb5e5 0xddeefe3f8ff8ffc7

def z610 : W := mkw 0x0041614400050800 0x200001c000070000

def z611 : W := mkw 0x490016208b58a1c5 0xd1ccfe308ff8e0c7

def z612 : W := mkw 0xcd081e2adbd8b5ef 0xdffffe3ffff8ffff

def z613 : W := mkw 0x00200200000ec000 0x30040000000fe000

def z614 : W := mkw 0x800000000001080a 0xeb058000000f18ff

def z615 : W := mkw 0x866defdcf58f58be 0xebb5ffccf18f18ff

def z616 : W := mkw 0x0324f720ca0ca0e0 0x10c47e308e08e0c0

def z617 : W := mkw 0x001ffdffffe26050 0x32fd7fffffffe0f8

def z618 : W := mkw 0xc4496f4cd39d39ef 0xffffffffffffffff

def z619 : W := mkw 0x845d6f4cfded18ae 0xebbdffccffff18ff

def z620 : W := mkw 0x48e3fbff015fdf05 0xfdeeffff01ffff07

def z621 : W := mkw 0x49001eff8b5bffc5 0xfdeeffff8fffffc7

def z622 : W := mkw 0x032016208a0ee0f0 0x32c57e308e0fe0f8

def z623 : W := mkw 0x0324f7f5ee0feaf0 0x3ef77ffffe0ffff8

def z624 : W := mkw 0xd000000000110b0b 0xcd02800000001f07

def z625 : W := mkw 0x09001e2a89489484 0x00e87e3f8ff00000

def z626 : W := mkw 0x00a2809100024200 0x0000000000000000

def z627 : W := mkw 0x0224e10040040020 0x0000000000000000

def z628 : W := mkw 0x00c0000000011e00 0x0c02000000001f00

def z629 : W := mkw 0x0220000000064030 0x2201000000070038

def z630 : W := mkw 0x500000d526336b51 0x3c6e41ff0e7fff00

def z631 : W := mkw 0x0000610040040020 0x221101c070070038

def z632 : W := mkw 0x49e3fbff0a5fff41 0x3cee7fff0e7fff00

def z633 : W := mkw 0x0016809124200000 0x0000000000000000

def z634 : W := mkw 0xd0e00200021fff5b 0xff078000000fffff

def z635 : W := mkw 0x0000122000088000 0x10c47e300008e000

def z636 : W := mkw 0xd0e3fbff10bfdf0b 0xfdeeffff01ffff07

def z637 : W := mkw 0x03240600ee0ee0f0 0x32150000fe0fe0f8

def z638 : W := mkw 0x03e00200020ffef0 0x3e070000000ffff8

def z639 : W := mkw 0xd003f9ff36b36b5b 0xffffffffffffffff

def z640 : W := mkw 0x0000009024024010 0x221101c070070038

def z641 : W := mkw 0x00db084f11e11e00 0x0c2a000f01f01f00

def z642 : W := mkw 0x00e3ebdd000f5a00 0x28a47fcc000f1800

def z643 : W := mkw 0x001c000074a00000 0x0010000070000000

def z644 : W := mkw 0x001ffd6fd9e00000 0x00a83e0f01f00000

def z645 : W := mkw 0x00000a0800081000 0x08a47e0c00081800

def z646 : W := mkw 0xd0e3fbff021fff5b 0xffe7ffff000fffff

def z647 : W := mkw 0x84496f4cd18d18ae 0x22913fc070070038

def z648 : W := mkw 0x40e3fbff021fff41 0xfdeeffff8fffffc7

def z649 : W := mkw 0x845fff6ed9cd18ae 0xebb5ffccf18f18ff

def z650 : W := mkw 0xcd5ffffffffdbdef 0xffffffffffffffff

def z651 : W := mkw 0x02e7e1d564074a30 0x221101c070070038

def z652 : W := mkw 0xd4496f4dd1bd1baf 0xefbfffcff1ff1fff

def z653 : W := mkw 0xd33fffffffffebfb 0xffffffffffffffff

def z654 : W := mkw 0x49e00200021fffc5 0xfd068000000fffc7

def z655 : W := mkw 0x03e4f7b0ee0ffef0 0x3ed77ff0fe0ffff8

def z656 : W := mkw 0xd00000d536b0215b 0xc379c1fffff000ff

def z657 : W := mkw 0x5000000026302151 0x000800000e700000

def z658 : W := mkw 0xd000004412936b5b 0xff37c1ccf18fffff

def z659 : W := mkw 0xd000009136b2635b 0xd75b8033fff0e7ff

def z660 : W := mkw 0x491690b32e70a541 0x144a00330e70e700

def z661 : W := mkw 0x845fefddf5ad18ae 0xebb5ffccf18f18ff

def z662 : W := mkw 0x001ffdffc9400000 0x00e07fff00000000

def z663 : W := mkw 0xd000004512b12b4b 0xdd6ec03f8ff8ffc7

def z664 : W := mkw 0x00e3ffff810fde84 0xfde6ffff818fffc7

def z665 : W := mkw 0x800000001080000a 0xc3118000f18000ff

def z666 : W := mkw 0x0304f5b0ee0020f0 0x02d17ff0fe0000f8

def z667 : W := mkw 0xd000000010b0010b 0xc108800001f00007

def z668 : W := mkw 0x04ebffffc10fdea4 0x3ce67fff000fff00

def z669 : W := mkw 0x00e3e1d500074a00 0x3c6641ff000fff00

def z670 : W := mkw 0x49000c0a8b5035c5 0xcd2a800f8ff01fc7

def z671 : W := mkw 0xd9001e2abff8b5df 0xdffffe3ffff8ffff

def z672 : W := mkw 0xd0000eddb7bb7bdf 0xffffffffffffffff

def z673 : W := mkw 0x04496f08c10c10a4 0xc9a4fe0c818818c7

def z674 : W := mkw 0x9000000000034a1a 0x2201000000070038

def z675 : W := mkw 0x49c31e6f8b59bfc5 0xddeefe3f8ff8ffc7

def z676 : W := mkw 0x800000d534a1080a 0xeb7dc1ffffff18ff

def z677 : W := mkw 0xd0e002d536bfff5b 0xff7fc1ffffffffff

def z678 : W := mkw 0x900000d536a36a5a 0x325541f0fe0fe0f8

def z679 : W := mkw 0x002090b00002c000 0x104000300000e000

def z680 : W := mkw 0x840800005080002a 0x0211000070000038

def z681 : W := mkw 0x4800080a03503545 0xdd6ec03f8ff8ffc7

def z682 : W := mkw 0x0000000002026050 0x32050000000fe0f8

def z683 : W := mkw 0x000000d534a00000 0x001001c070000000

def z684 : W := mkw 0xd00000d534b10b0b 0xcd7ac1fffff01f07

def z685 : W := mkw 0x4000000000100101 0xcd2a800f01f01f07

def z686 : W := mkw 0x500000d536b26351 0x147a41fffff0e700

def z687 : W := mkw 0x9000000034a0001a 0x0211000070000038

def z688 : W := mkw 0x5000000002126351 0x140200000000e700

def z689 : W := mkw 0x00ffffffc94fde00 0x3ce67fff000fff00

def z690 : W := mkw 0x0324f7b0ec0c80a0 0x00d07ff0fe000000

def z691 : W := mkw 0x491ffdfffff0a541 0x14fa7ffffff0e700

def z692 : W := mkw 0x001fe1d574a00000 0x007841fffff00000

def z693 : W := mkw 0xd4496f4cd39f7bff 0xffb7ffccf18fffff

def z694 : W := mkw 0x0061fbfc000fd800 0x38e47ffc000ff800

def z695 : W := mkw 0x0024f7b0ec0ec000 0x30d47ff0fe0fe000

def z696 : W := mkw 0x49169ebbaf78b5c5 0xddeefe3f8ff8ffc7

def z697 : W := mkw 0x000000d500034a00 0x200001c000070000

def z698 : W := mkw 0x1000009124224210 0x0000000000000000

def z699 : W := mkw 0x0327ffffee0ee0f0 0x32f57ffffe0fe0f8

def z700 : W := mkw 0x84416b4c000d18ae 0xeba5ffcc000f18ff

def z701 : W := mkw 0x0000000002002040 0x104440308e08e0c0

def z702 : W := mkw 0x033ffffffdec80a0 0x00f87ffffff00000

def z703 : W := mkw 0x491b1e6f9bf8b5c5 0xddeefe3f8ff8ffc7

def z704 : W := mkw 0x800000d510834a0a 0xff77c1fff18fffff

def z705 : W := mkw 0x0000004410800000 0x003041ccf1800000

def z706 : W := mkw 0x001b004510a00000 0x0000000000000000

def z707 : W := mkw 0x94ebe1d574a74a3a 0x221101c070070038

def z708 : W := mkw 0x901b084f11e10a0a 0x0028000f01f00000

def z709 : W := mkw 0x00046700ec0c00a0 0x22957fc0fe0f00f8

def z710 : W := mkw 0x9224f3f574afca3a 0x3ef77fff700fff38

def z711 : W := mkw 0x033b0a4f13eee0f0 0x322d000f01ffe0f8

def z712 : W := mkw 0x491fe5d5fff021c5 0xc11881c0fff000c7

def z713 : W := mkw 0x00e00a08000fde00 0x3ca67e0c000fff00

def z714 : W := mkw 0x09001a2a08489400 0x1ce67e3f0008ff00

def z715 : W := mkw 0x491c0400cb5021c5 0xc10880008ff000c7

def z716 : W := mkw 0x00fffdfffde40000 0x00f87ffffff00000

def z717 : W := mkw 0x4b24f7b0ee1ef5f5 0xffffffffffffffff

def z718 : W := mkw 0x00e3f9ff0003de00 0x1ce27fff0000ff00

def z719 : W := mkw 0x0224f5b0ec064030 0x22913fc070070038

def z720 : W := mkw 0x0016f1b32c600000 0x00c87ff30e700000

def z721 : W := mkw 0x00031c6f89400000 0x00e87e3f8ff00000

def z722 : W := mkw 0xd0e3fb2a36bcb55b 0xc399be00fff000ff

def z723 : W := mkw 0x00001e2a89489484 0xddeefe3f8ff8ffc7

def z724 : W := mkw 0x00e3fbff000fde84 0xfde6ffff000fffc7

def z725 : W := mkw 0x866def4cd18d18ae 0xebb5ffccf18f18ff

def z726 : W := mkw 0x401c0400fff02141 0xc1188000fff000c7

def z727 : W := mkw 0x432490b02e12e151 0x144a00330e70e700

def z728 : W := mkw 0x00001abb000ad600 0x1ce67e3f0008ff00

def z729 : W := mkw 0x0061fbfe000fdc00 0x3ce67fff000fff00

def z730 : W := mkw 0x00e7fbff640fde00 0x3cf67fff700fff00

def z731 : W := mkw 0x00e3fbba000ed400 0x3ce67fff000fff00

def z732 : W := mkw 0x00a2f3f7000fce00 0x3ce67fff000fff00

def z733 : W := mkw 0x0004f5b0ec000000 0x00f87ffffff00000

def z734 : W := mkw 0x02e3fbff000fde30 0x3ee77fff000fff38

def z735 : W := mkw 0x4b040400cb5021e5 0xc10880008ff000c7

def z736 : W := mkw 0x101ffdfffde24210 0x00f87ffffff00000

def z737 : W := mkw 0xd81b084f11f11f0f 0xcd2a800f01f01f07

def z738 : W := mkw 0x845f98ff3de1180e 0xc968803f0ff01807

def z739 : W := mkw 0x400004008b502141 0xc10880008ff000c7

def z740 : W := mkw 0x84aa94b3d182c6ae 0xd7538033f180e7ff

def z741 : W := mkw 0x41001e288b18b1c5 0xddeefe3f8ff8ffc7

def z742 : W := mkw 0xd324e5d5feb76bfb 0xe31981c0fff700ff

def z743 : W := mkw 0x001ff5f5fca00000 0x00f87ffffff00000

def z744 : W := mkw 0x49080400dbd021c5 0xc1188000fff000c7

def z745 : W := mkw 0x490002000218b5c5 0xdd26c00c8188ffc7

def z746 : W := mkw 0xcd400200021d39ef 0xeb058000000f18ff

def z747 : W := mkw 0x0003fd2a89400000 0x00e87e3f8ff00000

def z748 : W := mkw 0x00e3fbff242fde00 0x3cee7fff0e7fff00

def z749 : W := mkw 0x00e3fbff34afde00 0x3cf67fff700fff00

def z750 : W := mkw 0x491fe3d576b8b5c5 0xdd1681c07008ffc7

def z751 : W := mkw 0x50006791e63e63f1 0x36df7ff3fe7fe7f8

def z752 : W := mkw 0x00006700c00c10a4 0xeb95ffc0f00f18ff

def z753 : W := mkw 0x000063d5000f4a00 0x3ce67fff000fff00

def z754 : W := mkw 0x4b24f7b2ee5ee5f1 0xffffffffffffffff

def z755 : W := mkw 0x001694b3ac600000 0x00c87e338e700000

def z756 : W := mkw 0x00a298bb0002c600 0x14e27e3f0000e700

def z757 : W := mkw 0x001ffdfffde08400 0x14fa7ffffff0e700

def z758 : W := mkw 0x90001aff34abde1a 0x3ef77fff700fff38

def z759 : W := mkw 0x00e3fbff000fdea0 0x3ee77fff000ffff8

def z760 : W := mkw 0x40001e2a8b58b541 0xddeefe3f8ff8ffc7

def z761 : W := mkw 0xd324f765d8bd8bab 0xcdaabe0f01f01f07

def z762 : W := mkw 0x09e3fbff084fde00 0x3ce67fff000fff00

def z763 : W := mkw 0x00e3fdff89474a00 0x20e87fff8ff70000

def z764 : W := mkw 0x4b2490b02e12e551 0x144200300e00e700

def z765 : W := mkw 0x0020f3b0400ec020 0x32d57ff0700fe038

def z766 : W := mkw 0x4b3690b32e72e551 0x144a00330e70e700

def z767 : W := mkw 0x00fc0600fdefde00 0x3c1e0000ffffff00

def z768 : W := mkw 0x0324f5b0ee02e050 0x32d57ff0fe0fe0f8

def z769 : W := mkw 0xcd490c4c9bd139cf 0xc928800c8ff018c7

def z770 : W := mkw 0x001ffdfffde00000 0x00983fc0fff00000

def z771 : W := mkw 0x904161d534a74a1a 0x221101c070070038

def z772 : W := mkw 0x00169cbbad600000 0x00c83e330e700000

def z773 : W := mkw 0x0017fdffec600000 0x00f87ffffe700000

def z774 : W := mkw 0xdb040400fff021ff 0xc3198000fff000ff

def z775 : W := mkw 0x00001c2a89400000 0x00883e008ff00000

def z776 : W := mkw 0x0020f3b0000ed400 0x3cc67ff0000fff00

def z777 : W := mkw 0x8c49084e11c11c0e 0xc920800c01801807

def z778 : W := mkw 0x490004d5bff021c5 0xc178c1fffff000c7

def z779 : W := mkw 0x00c01a2a00099e00 0x1ce67e3f0008ff00

def z780 : W := mkw 0xd0040400feb0215b 0xc3198000fff000ff

def z781 : W := mkw 0x0020e790c00e40a0 0x22957fc0f00f00f8

def z782 : W := mkw 0x8459084c11e1180e 0xc928800c01f01807

def z783 : W := mkw 0x000014b0ae026050 0x32d57ff0fe0fe0f8

def z784 : W := mkw 0x410004008a1021c1 0xc10880008ff000c7

def z785 : W := mkw 0x091ffdfffde00084 0x00f87ffffff00000

def z786 : W := mkw 0x84081c2ad9c000ae 0xc3f9fe3ffff000ff

def z787 : W := mkw 0x0004f7b0ee0e60f0 0x32d57ff0fe0fe0f8

def z788 : W := mkw 0x43040400ee1021f1 0xc3198000fff000ff

def z789 : W := mkw 0x54496f99e73e73f5 0x14ca3e330e70e700

def z790 : W := mkw 0x400000d526136b51 0xff7fc1ffffffffff

def z791 : W := mkw 0x0324f7b2ee4ee0f0 0x32dd7ff3fe7fe0f8

def z792 : W := mkw 0x0324f7b0ec0ec0b0 0x22957fc0f00f00f8

def z793 : W := mkw 0x53040400ee3021f1 0x02190000fe7000f8

def z794 : W := mkw 0x84496d4cd181180e 0xebb5ffccf18f18ff

def z795 : W := mkw 0xcd0804009bd021cf 0xc10880008ff000c7

def z796 : W := mkw 0x0017f9ff3ce00000 0x00f87ffffff00000

def z797 : W := mkw 0x00e17b6e000fde00 0x3ce67fff000fff00

def z798 : W := mkw 0x00e06300000fde00 0x3c867fc0000fff00

def z799 : W := mkw 0x03046790ee0e60f0 0x32d57ff0fe0fe0f8

def z800 : W := mkw 0xcd490a4c1399bdcf 0xdd26800c0188ffc7

def z801 : W := mkw 0x49000e088318b5c5 0xddeefe3f8ff8ffc7

def z802 : W := mkw 0x5000009126326351 0xff7fc1ffffffffff

def z803 : W := mkw 0x410002000218a1c1 0xdd0680000008ffc7

def z804 : W := mkw 0x94496bdd74af5a3a 0x3ef77fff700fff38

def z805 : W := mkw 0x03e4f7b0ee0ef4f0 0x32d57ff0fe0fe0f8

def z806 : W := mkw 0x0000142089400000 0x00c87e308ff00000

def z807 : W := mkw 0x490016228a58a5c1 0xddeefe3f8ff8ffc7

def z808 : W := mkw 0xd0000400bff0215b 0xc3198000fff000ff

def z809 : W := mkw 0x845fef4cd18d18ae 0xebb5ffccf18f18ff

def z810 : W := mkw 0x09001a2a00089484 0x1ce67e3f0008ff00

def z811 : W := mkw 0x00ebfbff508fde00 0x3cf67fff700fff00

def z812 : W := mkw 0x84491a6e11899c0e 0xdde6fe3f0188ff07

def z813 : W := mkw 0x876d98fc3f83f85e 0xd960803c0f80f807

def z814 : W := mkw 0x844b6f4fd18d18ae 0xebb5ffcff18f18ff

def z815 : W := mkw 0xd01b00d536b36b5b 0xff7fc1ffffffffff

def z816 : W := mkw 0x0003fbff000bde00 0x3ce67fff000fff00

def z817 : W := mkw 0x80000a4c1089180a 0xebb5ffccf18f18ff

def z818 : W := mkw 0x03e7f7b0ee0ee0f0 0x32d57ff0fe0fe0f8

def z819 : W := mkw 0x00e3fbff000fde00 0xfde6ffff818fffc7

def z820 : W := mkw 0x001d6d08fde00000 0x00983e00fff00000

def z821 : W := mkw 0x4b040400ee1021f5 0xc3118000fe0000ff

def z822 : W := mkw 0x001ffdfffde01400 0x0cfa7ffffff01f00

def z823 : W := mkw 0x84496b4c508d18ae 0xebb5ffcc700f18ff

def z824 : W := mkw 0x001ffdfffde00000 0x22fd7fffffff00f8

def z825 : W := mkw 0x033cf7b0ef4ee0f0 0x32d57ff0fe0fe0f8

def z826 : W := mkw 0xd44908dd37b37b5f 0xdd6a803f0ff0ff07

def z827 : W := mkw 0xcd080600d398b5ef 0xdf178000f188ffff

def z828 : W := mkw 0x490004008a5021c1 0x000800008e7000c0

def z829 : W := mkw 0x4b200200021ee1f5 0xf3058000000fe0ff

def z830 : W := mkw 0x4ba690b32e52e751 0x144a00330e70e700

def z831 : W := mkw 0xd0000200021f6bfb 0xff078000000fffff

def z832 : W := mkw 0x80000c4c9181080a 0xebb5ffccf18f18ff

def z833 : W := mkw 0x00001a2a000bde00 0x3ce67e3f000fff00

def z834 : W := mkw 0x0020fbff000fde00 0x3ce67fff000fff00

def z835 : W := mkw 0x40006700c21c21e1 0xffffffffffffffff

def z836 : W := mkw 0x4b24f7b0ef5ef5f5 0xffdffff0ffffffff

def z837 : W := mkw 0x00000c0889400000 0x00a87e0c8ff00000

def z838 : W := mkw 0x4b24f7b0ee1ee1f5 0xf3d5fff0fe0fe0ff

def z839 : W := mkw 0x4b200200021ee5f1 0x36070000000fe7f8

def z840 : W := mkw 0x845b084f11e1080a 0x0028000f01f00000

def z841 : W := mkw 0x845b6f4ed1cd18ae 0xebb5ffccf18f18ff

def z842 : W := mkw 0x5b2490b32e72e751 0x144a00330e70e700

def z843 : W := mkw 0x84486700d18d18ae 0xeb95ffc0f18f18ff

def z844 : W := mkw 0x00001cff89434a00 0x3cee7fff8fffff00

def z845 : W := mkw 0x0324f7b0ee0ef0f4 0xfbd5fff0fe0ff8ff

def z846 : W := mkw 0x490002000218b5c5 0xdd66c03f0008ffc7

def z847 : W := mkw 0x00209aba000ad400 0x1ce67e3f0008ff00

def z848 : W := mkw 0x09e3fbff000fde84 0x3ce67fff000fff00

def z849 : W := mkw 0x0023fbff000fca00 0x3ce67fff000fff00

def z850 : W := mkw 0x00e3fb2a000c9400 0x1c863e000008ff00

def z851 : W := mkw 0x0224f7b0ec0ec030 0x32d57ff0fe0fe038

def z852 : W := mkw 0x0014f5b0ec600000 0x00d87ff0fe700000

def z853 : W := mkw 0x009ffdfffde00600 0x04fa7ffffff00700

def z854 : W := mkw 0x0324f7b0ee0ee0f0 0x32953fc0700fe0f8

def z855 : W := mkw 0x005ffdfffde50800 0x20f87ffffff70000

def z856 : W := mkw 0x04496f08c10c10a4 0xebb5ffccf18f18ff

def z857 : W := mkw 0x490006008318b5c5 0xdd0680008188ffc7

def z858 : W := mkw 0x00e3f3f5000fde00 0x3cc67ff0000fff00

def z859 : W := mkw 0x00006700e60c20f0 0x22957fc0fe0f00f8

def z860 : W := mkw 0x0020f3b0000ec000 0x32d57ff0f00fe0f8

def z861 : W := mkw 0x03e3fbff000fdea0 0x3ce67fff000fff00

def z862 : W := mkw 0x001ff5f5fde00000 0x00d87ff0fff00000

def z863 : W := mkw 0x00121c2b89600000 0x00e87e3f8ff00000

def z864 : W := mkw 0x490004008b5021c5 0xc1008000000000c7

def z865 : W := mkw 0x84497b6e508d9c2a 0x3ef77fff700fff38

def z866 : W := mkw 0x80096f4cd18d08aa 0xebb5ffccf18f18ff

def z867 : W := mkw 0x00a3f9ff0003ce00 0x3ce67fff000fff00

def z868 : W := mkw 0x5b24f7b3ee7ee7f1 0x36df7ff3fe7fe7f8

def z869 : W := mkw 0x49e3e5d58b576bc5 0xe10881c08ff700c7

def z870 : W := mkw 0x0004f5b0ec000000 0x22d57ff0fe0f00f8

def z871 : W := mkw 0x0224e590e4064030 0x22917fc0f0070038

def z872 : W := mkw 0x0224f7b0e40ec0b0 0x32d57ff0f00fe0f8

def z873 : W := mkw 0x091ffdfffde08400 0x00f87ffffff00000

def z874 : W := mkw 0x0224f5b0ee066070 0x32d57ff0fe0fe0f8

def z875 : W := mkw 0x00001c2abde00000 0x00f87e3ffff00000

def z876 : W := mkw 0xcc49084c11911d0f 0xcd22800c01801f07

def z877 : W := mkw 0x001ffd6efde00000 0x00b87fccfff00000

def z878 : W := mkw 0x845ffdfffde5082a 0xebfdffffffff18ff

def z879 : W := mkw 0x00a29a2a00089400 0x1ce67e3f0008ff00

def z880 : W := mkw 0xd44965d5f7b76bff 0xe31981c0fff700ff

def z881 : W := mkw 0x40000600821821c1 0xddeefe3f8ff8ffc7

def z882 : W := mkw 0xcc5b084f11f11d0f 0xcd2a800f01f01f07

def z883 : W := mkw 0x490002000218b5c5 0xc1008000000000c7

def z884 : W := mkw 0x90fffbff74afde1a 0x3ef77fff700fff38

def z885 : W := mkw 0x0324f5b0ee06e070 0x32d17ff0fe07e038

def z886 : W := mkw 0x000018ff34a00000 0x00f87ffffff00000

def z887 : W := mkw 0x00e3fb6f000fde00 0x3ca63e0f000fff00

def z888 : W := mkw 0x84cb084f10811e0a 0x0c22000f00001f00

def z889 : W := mkw 0x03206700c00c80a0 0x22957fc0f00f00f8

def z890 : W := mkw 0x84096d4cd18108ae 0xebb5ffccf18f18ff

def z891 : W := mkw 0x00097dfffde00000 0x00f87ffffff00000

def z892 : W := mkw 0x0003f9ff00000000 0x1ce67fff0008ff00

def z893 : W := mkw 0x0326f7b3ee0ee0f0 0x32d57ff3fe0fe0f8

def z894 : W := mkw 0x0004f5b0ec024010 0x22d17ff0fe070038

def z895 : W := mkw 0x0000f1f500034a00 0x3ce67fff000fff00

def z896 : W := mkw 0x84416f4cc00d18ae 0xebb5ffccf00f18ff

def z897 : W := mkw 0x900961d574a34a1a 0x221101c070070038

def z898 : W := mkw 0x90e3fbff10afde0a 0x3ce67fff000fff00

def z899 : W := mkw 0x0020f3b1000ec200 0x34c67ff3000fe700

def z900 : W := mkw 0x844002d534ad18ae 0xeb7dc1ffffff18ff

def z901 : W := mkw 0x001f9cffbde00000 0x00e87e3f8ff00000

def z902 : W := mkw 0x90e3f9ff34a74a1a 0x22f97ffffff70038

def z903 : W := mkw 0x490006008b58b5c5 0xc10880008ff000c7

def z904 : W := mkw 0x03e7fbff080fde00 0x3ce67fff000fff00

def z905 : W := mkw 0x0000142088000000 0x00e87e3f8ff00000

def z906 : W := mkw 0x001ffdfffde24200 0x14fa7ffffff0e700

def z907 : W := mkw 0xcd080400d39021ef 0xc3118000f18000ff

def z908 : W := mkw 0x49000c088b5031c5 0xc928800c8ff018c7

def z909 : W := mkw 0xc4080400d39021ef 0xc3198000fff000ff

def z910 : W := mkw 0x0000182a00000000 0x1ce67e3f0008ff00

def z911 : W := mkw 0x8001694c1081080a 0xebb5ffccf18f18ff

def z912 : W := mkw 0x4b2490b02e52e151 0x104800300e70e000

def z913 : W := mkw 0x4b0002000218b5f5 0xdf0780000008ffff

def z914 : W := mkw 0x00a2fbbb000ed600 0x3ce67fff000fff00

def z915 : W := mkw 0x001ffdbafde00000 0x00d87ff0fff00000

def z916 : W := mkw 0x4b24f7b0ee5ee1f1 0x32dd7ff0fe7fe0f8

def z917 : W := mkw 0x00006700c00c00a0 0x22913fc070070038

def z918 : W := mkw 0x03246700ee0ee0f0 0x32957fc0fe0fe0f8

def z919 : W := mkw 0x00001a2a00089400 0x14c23e330000e700

def z920 : W := mkw 0xdc49084f11f11f0f 0xcd2a800f01f01f07

def z921 : W := mkw 0x03c70c4fee013ef0 0x0e33000ffe001ff8

def z922 : W := mkw 0x0324f7b1ee0ee2f0 0x36d77ff3fe0fe7f8

def z923 : W := mkw 0x00a01a2a000ad600 0x1ce67e3f0008ff00

def z924 : W := mkw 0x0000182a00000000 0x00e87e3f8ff00000

def z925 : W := mkw 0x0224f3b0660ee070 0x32d57ff0fe0fe0f8

def z926 : W := mkw 0x01007720c80c80a0 0x22957fc0f00f00f8

def z927 : W := mkw 0x84490a4c1189188e 0xc924800c018818c7

def z928 : W := mkw 0x40001e2a8b5831c5 0xddeefe3f8ff8ffc7

def z929 : W := mkw 0x000012b0260ae050 0x32d57ff0fe0fe0f8

def z930 : W := mkw 0x0004f5b0ed400000 0x00d87ff0fff00000

def z931 : W := mkw 0xd000084f11f10b0b 0xcd2a800f01f01f07

def z932 : W := mkw 0x0104f7b0ee0ae0d0 0x32d57ff0fe0fe0f8

def z933 : W := mkw 0x001bf9ff35e00000 0x00f87ffffff00000

def z934 : W := mkw 0x966de1d574a74a3a 0x221101c070070038

def z935 : W := mkw 0x03006700c20c20f0 0x22957fc0f00f00f8

def z936 : W := mkw 0x59000400af7021d5 0xc10880008ff000c7

def z937 : W := mkw 0x00e2f3b3000fde00 0x3cc67ff3000fff00

def z938 : W := mkw 0x001ef5b3fde00000 0x00d87ff3fff00000

def z939 : W := mkw 0x0004f5b1ec200000 0x00d87ff3fe700000

def z940 : W := mkw 0x00fffdfffde7ce00 0x34fa7ffffff7e700

def z941 : W := mkw 0x00e3f9ff00074a00 0x3ce67fff000fff00

def z942 : W := mkw 0x49001a2a0b58b545 0xddeefe3f0ff8ff07

def z943 : W := mkw 0xcd4006008b5d39ef 0xeb0d80008fff18ff

def z944 : W := mkw 0x03047720ee0ca0f0 0x32d57ff0fe0fe0f8

def z945 : W := mkw 0x00dffdfffde35e00 0x3cfe7fffffffff00

def z946 : W := mkw 0x0120f7b0ae0ee0d0 0x32d57ff0fe0fe0f8

def z947 : W := mkw 0x00006700c10c00a4 0xe395ffc0f18f00ff

def z948 : W := mkw 0xcccb084f11d11f0f 0xcd2a800f01f01f07

def z949 : W := mkw 0x076df7b0ee0ee0f0 0x32d57ff0fe0fe0f8

def z950 : W := mkw 0xd000004512b12b4b 0xff7fc1ffffffffff

def z951 : W := mkw 0x0003f9ff08400000 0x00e87fff0e700000

def z952 : W := mkw 0x1324f7b1ee2ee2f0 0x32d57ff0fe0fe0f8

def z953 : W := mkw 0x00e3f3f5000fca00 0x3ce67fff000fff00

def z954 : W := mkw 0x99001effbdebde9e 0x22913fc070070038

def z955 : W := mkw 0x0764f7b0ee0ef0f4 0x32d57ff0fe0fe0f8

def z956 : W := mkw 0x4b24f7b0ef5ee1f5 0xffffffffffffffff

def z957 : W := mkw 0x510010b12e32e351 0x144a00330e70e700

def z958 : W := mkw 0x84086744d18d08ae 0xebb5ffccf18f18ff

def z959 : W := mkw 0x0000122000088000 0x1ce67e3f0008ff00

def z960 : W := mkw 0x0000182a08400000 0x00e87e3f0e700000

def z961 : W := mkw 0x0324f7b0ee0ee0f0 0x3ef77ffffe0ffff8

def z962 : W := mkw 0x80006f4cd18d18ae 0xebb5ffccf18f18ff

def z963 : W := mkw 0x001ffdfffde40020 0x22f97ffffff70038

def z964 : W := mkw 0x4b201e2a8b5cb5e5 0xddeefe3f8ff8ffc7

def z965 : W := mkw 0x032496b0ae0ae0d0 0x32d57ff0fe0fe0f8

def z966 : W := mkw 0xd90002000219bfcf 0xdd0680000008ffc7

def z967 : W := mkw 0x90e3fbff34afde1a 0x3eff7fffffffff38

def z968 : W := mkw 0x00001c2a89400084 0xc1e8fe3f8ff000c7

def z969 : W := mkw 0x001ffdbbed600000 0x00e87e3f8ff00000

def z970 : W := mkw 0x4324f7b0ee1ee1f1 0xf3ddfff0ffffe0ff

def z971 : W := mkw 0x49001a2a0a58b541 0xddeefe3f8ff8ffc7

def z972 : W := mkw 0x50b690b32e72e751 0x144a00330e70e700

def z973 : W := mkw 0x00000690a60a60d0 0x32d57ff0fe0fe0f8

def z974 : W := mkw 0x80006344108d080a 0xebb5ffccf18f18ff

def z975 : W := mkw 0x001ffdfffde00000 0x1cfe7ffffff8ff00

def z976 : W := mkw 0x49000400cb5021e5 0xc3198000fff000ff

def z977 : W := mkw 0x001b1c2a89400000 0x00e87e3f8ff00000

def z978 : W := mkw 0x00096d4cd1800000 0x00f87ffffff00000

def z979 : W := mkw 0x000014f5bca00000 0x00f87ffffff00000

def z980 : W := mkw 0x00006700c00c00a0 0xebb5ffccf18f18ff

def z981 : W := mkw 0x00001a2a00089400 0xdde6fe3f8188ffc7

def z982 : W := mkw 0x00007720c00c80a0 0x32d57ff0f00fe0f8

def z983 : W := mkw 0x0324f7b2ee0ee4f0 0x36d77ff3fe0fe7f8

def z984 : W := mkw 0xd0a280d536b36b5b 0xff7fc1ffffffffff

def z985 : W := mkw 0x80006700d08c00aa 0xe395ffc0f18f00ff

def z986 : W := mkw 0x02e7fbff240fde10 0x3ce67fff000fff00

def z987 : W := mkw 0x001d7d6efde00000 0x00f87ffffff00000

def z988 : W := mkw 0x001ffdfffde000a0 0x02f97ffffff000f8

def z989 : W := mkw 0x0016f5b3ec600000 0x00c83e330e700000

def z990 : W := mkw 0xd0e3e3d536bfff5b 0xff1781c0700fffff

def z991 : W := mkw 0x00a2f7b3c00ec6a0 0x36d77ff3f00fe7f8

def z992 : W := mkw 0xcd4971665ad5ad6b 0x365b01f37e77e738

def z993 : W := mkw 0x90e3fbff000fde1a 0x3ee77fff000fff38

def z994 : W := mkw 0x491b0c4f9bf021c5 0xc128800f8ff000c7

def z995 : W := mkw 0x0224f7b0ec0e40b0 0x22d57ff0fe0f00f8

def z996 : W := mkw 0x005ffdfffde11800 0x08f87ffffff01800

def z997 : W := mkw 0x8041084c1081180a 0xc920800c01801807

def z998 : W := mkw 0x0324f7b0ee0ef4f0 0x3ed77ff0fe0ffff8

def z999 : W := mkw 0x00f7fbff3cefde00 0x3cfe7fffffffff00

def z1000 : W := mkw 0x0004e790e40c00a0 0x22957fc0f00f00f8

def z1001 : W := mkw 0x500010b32632e751 0x144a00330e70e700

def z1002 : W := mkw 0xd44900d536b36b5b 0xff7fc1ffffffffff

def z1003 : W := mkw 0x00411a6e00099c00 0x1ce67e3f0008ff00

def z1004 : W := mkw 0x08001a2a01489404 0x1ce67e3f0008ff00

def z1005 : W := mkw 0x84c96f4cd18d1eae 0xefb7ffccf18f1fff

def z1006 : W := mkw 0x84496d4cd185082a 0xebb5ffccf18f18ff

def z1007 : W := mkw 0x84db6f4fd1ed1eae 0xefbfffcff1ff1fff

def z1008 : W := mkw 0x4b040400ee5021f1 0x02190000fe7000f8

def z1009 : W := mkw 0x49001c2a8b50a541 0xddeefe3f8ff8ffc7

def z1010 : W := mkw 0x023ffdfffde24010 0x00f87ffffff00000

def z1011 : W := mkw 0x001fedddf5a00000 0x00f87ffffff00000

def z1012 : W := mkw 0x00e3fbff000fde00 0x3ef77ffff00ffff8

def z1013 : W := mkw 0x49000200021cb5e5 0xff078000000fffff

def z1014 : W := mkw 0x84ebfbff508fde2a 0xfff7fffff18fffff

def z1015 : W := mkw 0x901ffdfffde0001a 0x02f97ffffff00038

def z1016 : W := mkw 0x01006700ca0c20e0 0x22957fc0fe0f00f8

def z1017 : W := mkw 0x00a29aff000bde00 0x3ce67fff000fff00

def z1018 : W := mkw 0xd0db084f11f11f0b 0xcd2a800f01f01f07

def z1019 : W := mkw 0x490016208b58a1c5 0xddeefe3f8ff8ffc7

def z1020 : W := mkw 0x90ffe1d574a74a1a 0x221101c070070038

def z1021 : W := mkw 0x945fe1d574a74a3a 0x221101c070070038

def z1022 : W := mkw 0x001ffd2ac9400000 0x00c83e330e700000

def z1023 : W := mkw 0x8009084c1181080a 0xc920800c01801807

def z1024 : W := mkw 0x00006790e40e40b0 0x22957fc0f00f00f8

def z1025 : W := mkw 0x0003f9ff24200000 0x00e87fff0e700000

def z1026 : W := mkw 0xd90004d5bff36bdf 0xe31981c0fff700ff

def z1027 : W := mkw 0x0b24f7b0ef4ee0f4 0x32d57ff0fe0fe0f8

def z1028 : W := mkw 0x00e29abb000fde00 0x3ce67e3f000fff00

def z1029 : W := mkw 0x00006500c0000000 0x22957fc0f00f00f8

def z1030 : W := mkw 0x00fffbff3defde00 0x3cee7fff0fffff00

def z1031 : W := mkw 0x00dffdfffde10a00 0x00f87ffffff00000

def z1032 : W := mkw 0x84ebef4cd18d18ae 0xebb5ffccf18f18ff

def z1033 : W := mkw 0x08001c2a89401404 0x00e87e3f8ff00000

def z1034 : W := mkw 0x84490c4c9181188e 0xc920800c818018c7

def z1035 : W := mkw 0x03a6f7b1ee0ee2f0 0x32d57ff0fe0fe0f8

def z1036 : W := mkw 0x001c1cfffde00000 0x00f87ffffff00000

def z1037 : W := mkw 0xc449084c1391394f 0xdd6ec03f8ff8ffc7

def z1038 : W := mkw 0x00e3fbba000fde00 0x3cc67ff0000fff00

def z1039 : W := mkw 0x0324f7b0ec0ec0b0 0x22d17ff0fe070038

def z1040 : W := mkw 0x00e3f9ff0007ce00 0x34e27fff0007e700

def z1041 : W := mkw 0x0d5fff2ac94c94a4 0x00803e0000000000

def z1042 : W := mkw 0x49140400af7021c5 0xc10880008ff000c7

def z1043 : W := mkw 0x500490b12e326351 0x144a00330e70e700

def z1044 : W := mkw 0x03206790e60ee0f0 0x32d57ff0fe0fe0f8

def z1045 : W := mkw 0x001ffdfffde00000 0xc9fcfffffff818c7

def z1046 : W := mkw 0x00e3fbff000fde00 0x3c863fc0000fff00

def z1047 : W := mkw 0x10e3fbff242fde10 0x3ce67fff000fff00

def z1048 : W := mkw 0x4324f7b0ee1ee1f1 0xffd7fff0fe0fffff

def z1049 : W := mkw 0x08e3fbff014fde04 0x3ce67fff000fff00

def z1050 : W := mkw 0x00006390260e6050 0x32d57ff0fe0fe0f8

def z1051 : W := mkw 0x84490c4cd18118ae 0xc920800c01801807

def z1052 : W := mkw 0xd449084c11911b0f 0xcd22800c01801f07

def z1053 : W := mkw 0x00e3fbff014fde00 0x3cee7fff01ffff00

def z1054 : W := mkw 0xd000009036b2615b 0xff7fc1ffffffffff

def z1055 : W := mkw 0x0061fbfd000fda00 0x3ce67fff000fff00

def z1056 : W := mkw 0x400014208a102141 0xddeefe3f8ff8ffc7

def z1057 : W := mkw 0x00007720c80c00a0 0x22d57ff0fe0f00f8

def z1058 : W := mkw 0x0324f5b0ee0660f0 0x22d17ff0fe0700f8

def z1059 : W := mkw 0x001cfdbafde00000 0x00f87ffffff00000

def z1060 : W := mkw 0x49000a080318b5c5 0xdd26800c0188ffc7

def z1061 : W := mkw 0x0324f3b0660ee0f0 0x32d57ff0700fe0f8

def z1062 : W := mkw 0xd3200200021ee1fb 0xf3058000000fe0ff

def z1063 : W := mkw 0x901ffdfffde34a1a 0x3eff7fffffffff38

def z1064 : W := mkw 0x84e3fbff000fde0e 0xfde6ffff000fff07

def z1065 : W := mkw 0x00a2f3b3000ec600 0x14c23e330000e700

def z1066 : W := mkw 0x00a2f1b30002c600 0x14c27ff30000e700

def z1067 : W := mkw 0x00a3fbff000ec600 0x34e67fff000fe700

def z1068 : W := mkw 0x84496f4cd18d9cae 0xffb7ffccf18fffff

def z1069 : W := mkw 0xd0e398ff36b3ff5b 0xdd6a803f0ff0ff07

def z1070 : W := mkw 0xd31c0400fff021fb 0xc3198000fff000ff

def z1071 : W := mkw 0x010077b0ee0ee0f0 0x32d57ff0fe0fe0f8

def z1072 : W := mkw 0x8449084e11c1180e 0xc928800f01f01807

def z1073 : W := mkw 0x00e3ebdd000fde00 0x3ca67fcc000fff00

def z1074 : W := mkw 0x001c1c2ac9400000 0x00e87e3f8ff00000

def z1075 : W := mkw 0x500010b32e726351 0x144a00330e70e700

def z1076 : W := mkw 0x845692b32c6d18ae 0xeb4d80330e7f18ff

def z1077 : W := mkw 0x40000400831021c5 0xc10880008ff000c7

def z1078 : W := mkw 0x001fedddfde00000 0x00b87fccfff00000

def z1079 : W := mkw 0x8449694c5185182e 0xc920800c01801807

def z1080 : W := mkw 0x02fffbff74afde30 0x3ef77fff700fff38

def z1081 : W := mkw 0xd41c0400fff021ff 0xc3198000fff000ff

def z1082 : W := mkw 0x000018ff00034a00 0x3ce67fff000fff00

def z1083 : W := mkw 0x001ffd6fd9e00000 0x00e87e3f8ff00000

def z1084 : W := mkw 0x84490e4c9189188e 0xebb5ffccf18f18ff

def z1085 : W := mkw 0x4b24f7b2ee5ef5f5 0xffdffff3fe7fffff

def z1086 : W := mkw 0xc00000d43693695b 0xff7fc1ffffffffff

def z1087 : W := mkw 0x90c3084f10a11e0a 0x0c22000f00001f00

def z1088 : W := mkw 0x003ffdfffde64000 0x20f87ffffff70000

def z1089 : W := mkw 0x001ff9ff7ce00000 0x00f87fff7e700000

def z1090 : W := mkw 0xd91c0400fff021df 0xc3198000fff000ff

def z1091 : W := mkw 0x491694b3af7021c5 0xc14880338ff000c7

def z1092 : W := mkw 0x9020e1d534a74a1a 0x221101c070070038

def z1093 : W := mkw 0x801ffdfffde34a0a 0xffffffffffffffff

def z1094 : W := mkw 0xd4cb084f11b11f0f 0xcd2a800f01f01f07

def z1095 : W := mkw 0x00e3fb2a000c9400 0x14c23e330000e700

def z1096 : W := mkw 0x02fffdfffde74a30 0x22f97ffffff70038

def z1097 : W := mkw 0x84ebfbff118fde0e 0xfff7fffff18fffff

def z1098 : W := mkw 0x010016208a08a0c0 0x32d57ff0fe0fe0f8

def z1099 : W := mkw 0x030416b0ee0ae0f0 0x32d57ff0fe0fe0f8

def z1100 : W := mkw 0x901ff9ff74a34a1a 0x3ef77fff700fff38

def z1101 : W := mkw 0x0007fdfffca00000 0x00f87ffffff00000

def z1102 : W := mkw 0x00e0fbba000fde00 0x3ce67fff000fff00

def z1103 : W := mkw 0x00001c2a89401400 0x0cea7e3f8ff01f00

def z1104 : W := mkw 0x0324f7b0ec0ec0b0 0x32d57ff0700fe038

def z1105 : W := mkw 0x49000200021bffc5 0xfd068000000fffc7

def z1106 : W := mkw 0x49000c0a8b5021c5 0xc128800f8ff000c7

def z1107 : W := mkw 0x5336f7b3ee7ee3f1 0x36df7ff3fe7fe7f8

def z1108 : W := mkw 0x032016b0ae0ee0f0 0x32d57ff0fe0fe0f8

def z1109 : W := mkw 0x0debff2ac94c94a4 0x00803e0000000000

def z1110 : W := mkw 0x00e3fbff000fde00 0x3cee7fff8fffff00

def z1111 : W := mkw 0x84496f4ed18d1cae 0xefb7ffcff18f1fff

def z1112 : W := mkw 0x49c002000219bfc5 0xdd0680000008ffc7

def z1113 : W := mkw 0x845ffdfffde1080a 0x00f87ffffff00000

def z1114 : W := mkw 0x00e3fbff108fde00 0x3cf67ffff18fff00

def z1115 : W := mkw 0x43200200021ee1f1 0xff078000000fffff

def z1116 : W := mkw 0xc90004009bd021cf 0xc3198000fff000ff

def z1117 : W := mkw 0x0007fdffed400000 0x00f87ffffff00000

def z1118 : W := mkw 0x84cb6f4ed18d1cae 0xebb5ffccf18f18ff

def z1119 : W := mkw 0x90fffdfffde74a1a 0x22f97ffffff70038

def z1120 : W := mkw 0x80c3084f10811e0a 0xcd22800f01801f07

def z1121 : W := mkw 0x945ffdfffde74a3a 0x22f97ffffff70038

def z1122 : W := mkw 0x00031a6f00089400 0x1ce67e3f0008ff00

def z1123 : W := mkw 0x00c3fbff00099e00 0x1ce67fff0008ff00

def z1124 : W := mkw 0x033ff7b0ee0ee0f0 0x32d57ff0fe0fe0f8

def z1125 : W := mkw 0x49169e2a8b58b5c5 0xddeefe3f8ff8ffc7

def z1126 : W := mkw 0xcd4002000219bdcf 0xdd0680000008ffc7

def z1127 : W := mkw 0xd041084d10b11b0b 0xcd2a800f01f01f07

def z1128 : W := mkw 0x801b084f11e1080a 0xc928800f01f01807

def z1129 : W := mkw 0x84496f4cd18d18ae 0xfff7fffff18fffff

def z1130 : W := mkw 0x045ffdfffde40020 0x00f87ffffff00000

def z1131 : W := mkw 0x80e3fbff000fde0a 0xffe7ffff000fffff

def z1132 : W := mkw 0x00007b2a000c9400 0x3ce67fff000fff00

def z1133 : W := mkw 0x49000c0a8b5035c5 0xc10880008ff000c7

def z1134 : W := mkw 0x00fffdfffde3de00 0x1cfa7ffffff0ff00

def z1135 : W := mkw 0xd70c0400ffb021ff 0xc3198000fff000ff

def z1136 : W := mkw 0x0003fb2a00089400 0x1ce67e3f0008ff00

def z1137 : W := mkw 0x00001a2a01489400 0x1cee7e3f01f8ff00

def z1138 : W := mkw 0x84496d4cd18508ae 0xe3b1ffccf18700ff

def z1139 : W := mkw 0x4a24e99a65565535 0xef3b81cf71f71f3f

def z1140 : W := mkw 0x003ffdfffde2c000 0x10f87ffffff0e000

def z1141 : W := mkw 0x84496744d08d18ae 0xeb95ffc0f00f18ff

def z1142 : W := mkw 0x001b1a6f11e89400 0x1cee7e3f01f8ff00

def z1143 : W := mkw 0x49001e2a8b5cb5e5 0xffeffe3f8fffffff

def z1144 : W := mkw 0x59a290b32e72e751 0x144a00330e70e700

def z1145 : W := mkw 0x001ff9ff3de00000 0x00e87fff0ff00000

def z1146 : W := mkw 0x001ffbff74a89400 0x1cf67fff7008ff00

def z1147 : W := mkw 0x00169abb2c689400 0x1cee7e3f0e78ff00

def z1148 : W := mkw 0xd90018ff3ff3ff5f 0xdd6a803f0ff0ff07

def z1149 : W := mkw 0x00e3fbff084fde00 0x3cee7fff0e7fff00

def z1150 : W := mkw 0x00e3fb2a000fde00 0x3ce67e3f000fff00

def z1151 : W := mkw 0x001ffdbbed600000 0x00d87ff3fe700000

def z1152 : W := mkw 0x49000a0a0358b5c5 0xdd0680000008ffc7

def z1153 : W := mkw 0x00401a2a000d9c00 0x3ce67e3f000fff00

def z1154 : W := mkw 0x000bfdffd9c00000 0x00f87ffffff00000

def z1155 : W := mkw 0x8449084e11811c0e 0xcd22800f01801f07

def z1156 : W := mkw 0x490002d5021bffc5 0xfd66c1ff000fffc7

def z1157 : W := mkw 0x00006500c0040020 0x22917fc0f0070038

def z1158 : W := mkw 0xd000084f10b11f0b 0xcd2a800f01f01f07

def z1159 : W := mkw 0x48001c2a8b503545 0xddeefe3f8ff8ffc7

def z1160 : W := mkw 0x900061d574a74a3a 0x221101c070070038

def z1161 : W := mkw 0x02046700e40c00b0 0x22957fc0f00f00f8

def z1162 : W := mkw 0x84eb98ff1183de0e 0xdd62803f0180ff07

def z1163 : W := mkw 0x001ffdffed600000 0x00e87fff0e700000

def z1164 : W := mkw 0x0304f5b0ee0260f0 0x32d57ff0fe0fe0f8

def z1165 : W := mkw 0x4b001e2a8b58b5f5 0xdfeffe3f8ff8ffff

def z1166 : W := mkw 0xcd1c0400fff021ef 0xc3198000fff000ff

def z1167 : W := mkw 0x94ebfbff74afde3a 0x3ef77fff700fff38

def z1168 : W := mkw 0x0324f7b0ef4ee0f0 0x32dd7ff0ffffe0f8

def z1169 : W := mkw 0x00006790c00e40a0 0x32d57ff0f00fe0f8

def z1170 : W := mkw 0x00081c2ad9c00000 0x00f87e3ffff00000

def z1171 : W := mkw 0x84496f08c10d18ae 0xeb95ffc0f00f18ff

def z1172 : W := mkw 0x84496f4cd18d18ae 0xebfdffffffff18ff

def z1173 : W := mkw 0x923ffdfffde74a3a 0x22f97ffffff70038

def z1174 : W := mkw 0x00001c2a89400000 0x1cee7e3f8ff8ff00

def z1175 : W := mkw 0x0324f3b02e0ee050 0x32d57ff0fe0fe0f8

def z1176 : W := mkw 0x03046700c80c00a0 0x22957fc0f00f00f8

def z1177 : W := mkw 0x00e3fbff400fde20 0x3ef77fff700fff38

def z1178 : W := mkw 0x84496f4cd9cd18ae 0xebbdffccffff18ff

def z1179 : W := mkw 0x8449084c1081180a 0x0820000c00001800

def z1180 : W := mkw 0x4000000002102141 0xff7fc1ffffffffff

def z1181 : W := mkw 0x001c1c2afde00000 0x00983e00fff00000

def z1182 : W := mkw 0x0004f5b0fca00000 0x00d87ff0fff00000

def z1183 : W := mkw 0x901ffdfffde34a1a 0xebfdffffffff18ff

def z1184 : W := mkw 0x0324f7b0ec0c80a0 0x22d57ff0fe0f00f8

def z1185 : W := mkw 0x49e00200021cb5c5 0xdd0680000008ffc7

def z1186 : W := mkw 0x49e00200021fff41 0x3c060000000fff00

def z1187 : W := mkw 0xc800084e11d11d0f 0xcd2a800f01f01f07

def z1188 : W := mkw 0x0000f1b026026050 0x32d57ff0fe0fe0f8

def z1189 : W := mkw 0xd003084f10b10b0b 0xcd2a800f01f01f07

def z1190 : W := mkw 0x001b6ddff5e00000 0x00f87ffffff00000

def z1191 : W := mkw 0x801ffdfffde1080a 0x22f97ffffff70038

def z1192 : W := mkw 0x491804009bf021c5 0xc10880008ff000c7

def z1193 : W := mkw 0x00029abb00089400 0x1ce67e3f0008ff00

def z1194 : W := mkw 0xcde00200021fffef 0xff078000000fffff

def z1195 : W := mkw 0x5324f7b0ee3ee1f1 0x32dd7ff0fe7fe0f8

def z1196 : W := mkw 0x00a3f9bb0002c600 0x14c23e330000e700

def z1197 : W := mkw 0xd0400200021f7b5b 0xff078000000fffff

def z1198 : W := mkw 0x001c6500fde00000 0x00987fc0fff00000

def z1199 : W := mkw 0x0000f1f534a00000 0x00f87ffffff00000

def z1200 : W := mkw 0x49a29e2a8b58b5c5 0xddeefe3f8ff8ffc7

def z1201 : W := mkw 0xd01ffd2acb536b5b 0xff87be00000fffff

def z1202 : W := mkw 0x00001cbbad600000 0x00e87e3f8ff00000

def z1203 : W := mkw 0x00be94b3fde2c600 0x145a0033fff0e700

def z1204 : W := mkw 0x00e01a2a000c9400 0x1ce67e3f0008ff00

def z1205 : W := mkw 0x84496f4cd18d18ae 0xeb95bfc0700f18ff

def z1206 : W := mkw 0x00416b4c000d9c00 0x3ca67fcc000fff00

def z1207 : W := mkw 0x49007722ca5ca5e1 0x36df7ff3fe7fe7f8

def z1208 : W := mkw 0x845ffdfffde118ae 0xcbf9fffffff018ff

def z1209 : W := mkw 0xcd0004008b5021ef 0xc30980008ff000ff

def z1210 : W := mkw 0x0324f7b0ee0ee0f0 0x32fd7fffffffe0f8

def z1211 : W := mkw 0x490002000218a1c5 0xd10480000008e0c7

def z1212 : W := mkw 0x80096f4cd189188e 0xebb5ffccf18f18ff

def z1213 : W := mkw 0x49006700cb5c21e5 0xe39dffc0ffff00ff

def z1214 : W := mkw 0x00001aba000ad400 0x3ce67fff000fff00

def z1215 : W := mkw 0x02206700c00e40b0 0x22957fc0f00f00f8

def z1216 : W := mkw 0x84dffdfffde11e0e 0xcdfafffffff01f07

def z1217 : W := mkw 0x84e80600d18fdeae 0xff178000f18fffff

def z1218 : W := mkw 0x490004008b5021c5 0xc168c03f8ff000c7

def z1219 : W := mkw 0x84496f4dd18d1aae 0xefb7ffcff18f1fff

def z1220 : W := mkw 0x0016f5f7fce00000 0x00f87ffffff00000

def z1221 : W := mkw 0x001c1420fde00000 0x00d87e30fff00000

def z1222 : W := mkw 0x00049cbaad400000 0x00e87e3f8ff00000

def z1223 : W := mkw 0x00e3fbff000fde00 0x34c23ff30007e700

def z1224 : W := mkw 0x490014228b50a5c5 0xc10880008ff000c7

def z1225 : W := mkw 0x00007d2ac9400000 0x00f87ffffff00000

def z1226 : W := mkw 0x8d496f4cd18d9cae 0xebb5ffccf18f18ff

def z1227 : W := mkw 0x00dffdfffde01400 0x00f87ffffff00000

def z1228 : W := mkw 0x4000182a02102141 0xddeefe3f8ff8ffc7

def z1229 : W := mkw 0xd003f9ff02136b5b 0xffe7ffff000fffff

def z1230 : W := mkw 0x0304f7b0ee0c20f0 0x22d57ff0fe0f00f8

def z1231 : W := mkw 0x000bfdfff5a00000 0x00f87ffffff00000

def z1232 : W := mkw 0x84cb6f4dd18d1aae 0xebb5ffccf18f18ff

def z1233 : W := mkw 0x4b24f7b2ef5ee5f5 0xf7dffff3ffffe7ff

def z1234 : W := mkw 0x0324f720ca0ca0e0 0x32d57ff0fe0fe0f8

def z1235 : W := mkw 0x0000142288400000 0x00c87e338e700000

def z1236 : W := mkw 0x00e3fbff000fde00 0x1ce23e3f0000ff00

def z1237 : W := mkw 0xd01f98ff3ff36b5b 0xdd6a803f0ff0ff07

def z1238 : W := mkw 0x0017f9bb2c600000 0x00c83e330e700000

def z1239 : W := mkw 0x00e31a6f000fde00 0x3ce67e3f000fff00

def z1240 : W := mkw 0x00e3ebdd000f5a00 0x3ce67fff000fff00

def z1241 : W := mkw 0x48001e2a89589505 0xddeefe3f8ff8ff07

def z1242 : W := mkw 0x00000cddb5a00000 0x00f87ffffff00000

def z1243 : W := mkw 0x490004008b502141 0x000800008ff00000

def z1244 : W := mkw 0x001ffd6ed9c00000 0x00f87ffffff00000

def z1245 : W := mkw 0x49006700c21cb5e5 0xff97ffc0f00fffff

def z1246 : W := mkw 0x94496f4dd1ad1aae 0xebb5ffccf18f18ff

def z1247 : W := mkw 0x00001c2a89400000 0x00c83e330e700000

def z1248 : W := mkw 0x02e7fbff400fde20 0x3ce67fff000fff00

def z1249 : W := mkw 0x001c0c08fde00000 0x00b87e0cfff00000

def z1250 : W := mkw 0x80006544d081080a 0xebb5ffccf18f18ff

def z1251 : W := mkw 0x84496744d18d08ae 0xe395ffc0f18f00ff

def z1252 : W := mkw 0xc4400200021d39ef 0xff078000000fffff

def z1253 : W := mkw 0x0016fdbbed600000 0x00f87ffffff00000

def z1254 : W := mkw 0x80e3fbff108fde0a 0xfde6ffff018fff07

def z1255 : W := mkw 0x001ffdfffde24000 0x30fc7fffffffe000

def z1256 : W := mkw 0x40001e2a8318b5c5 0xddeefe3f8ff8ffc7

def z1257 : W := mkw 0x84e96f4cd18d9cae 0xebb5ffccf18f18ff

def z1258 : W := mkw 0x0003f9ff00008400 0x14e27fff0000e700

def z1259 : W := mkw 0xcd496544dbd529ef 0xe31981c0fff700ff

def z1260 : W := mkw 0x845b084d11a1180e 0xc920800c01801807

def z1261 : W := mkw 0x0004f5b2ec400000 0x00d87ff3fe700000

def z1262 : W := mkw 0x00a3fbff000ad600 0x1ce67fff0008ff00

def z1263 : W := mkw 0x84ebfbff508fdeae 0xfff7ffff700fffff

def z1264 : W := mkw 0x490002000218b5c5 0x140200000000e700

def z1265 : W := mkw 0xd0000200021bff5b 0xff078000000fffff

def z1266 : W := mkw 0x00c3f9ff00035e00 0x3ce67fff000fff00

def z1267 : W := mkw 0xd10016659ab9abcb 0xddeefe3f8ff8ffc7

def z1268 : W := mkw 0x0000182a00008400 0x14e27e3f0000e700

def z1269 : W := mkw 0x00e16b08000fde00 0x3c863e00000fff00

def z1270 : W := mkw 0x03b6f7b3ee6ee6f0 0x36df7ff3fe7fe7f8

def z1271 : W := mkw 0xd003f9ff36b0215b 0xc3f9fffffff000ff

def z1272 : W := mkw 0xd000084d11b11b0f 0xcd2a800f01f01f07

def z1273 : W := mkw 0x4ba6f7b3ee5ee7f1 0x36df7ff3fe7fe7f8

def z1274 : W := mkw 0x00e3fbbb000ed600 0x1ce67e3f0008ff00

def z1275 : W := mkw 0xd01fe5d5fff36b5b 0xe31981c0fff700ff

def z1276 : W := mkw 0x40000200021831c5 0xdd0680000008ffc7

def z1277 : W := mkw 0x400002000218b541 0xdd0680000008ffc7

def z1278 : W := mkw 0xd1000200021bebdb 0xff078000000fffff

def z1279 : W := mkw 0x4d400200021cb5e5 0xdd0680000008ffc7

def z1280 : W := mkw 0x5324f7b1ee3ee3f1 0xffffffffffffffff

def z1281 : W := mkw 0x874d6f4cd98d18ae 0xebb5ffccf18f18ff

def z1282 : W := mkw 0x00141c2aad600000 0x00e87e3f8ff00000

def z1283 : W := mkw 0x490016208a18b5c5 0xddeefe3f8ff8ffc7

def z1284 : W := mkw 0x0224fbba640ed430 0x3ef77fff700fff38

def z1285 : W := mkw 0x0020f720c00c80a0 0x22957fc0f00f00f8

def z1286 : W := mkw 0x0020f3b0240ec010 0x32d57ff0700fe038

def z1287 : W := mkw 0x49001e2acb58b5e5 0xdffffe3ffff8ffff

def z1288 : W := mkw 0xcc49084c11d1190f 0xc928800c01f01807

def z1289 : W := mkw 0x0020f3b0000ec000 0x3ce67fff000fff00

def z1290 : W := mkw 0x00201a2a000ed400 0x3ce67e3f000fff00

def z1291 : W := mkw 0x5016f5b3ee726351 0x36df7ff3fe7fe7f8

def z1292 : W := mkw 0x84ffe1d574a74a2a 0x221101c070070038

def z1293 : W := mkw 0x0224fdbaed464030 0x22f97ffffff70038

def z1294 : W := mkw 0x4b24f7b0ee1ee5f1 0x36d77ff0fe0fe7f8

def z1295 : W := mkw 0x00e3fb6f000d9e00 0x1ce67e3f0008ff00

def z1296 : W := mkw 0x00c31a2a00089400 0x1ce67e3f0008ff00

def z1297 : W := mkw 0x00001c2a89400000 0xc9ecfe3f8ff818c7

def z1298 : W := mkw 0x00001c6f99e00000 0x00e87e3f8ff00000

def z1299 : W := mkw 0x00001c2a89401004 0xc9e8fe3f8ff01807

def z1300 : W := mkw 0x001ffd2aed600000 0x00883e000e700000

def z1301 : W := mkw 0x00fbfbff35efde00 0x3cfe7fffffffff00

def z1302 : W := mkw 0x84e3fbff108fdeae 0xfff7fffff18fffff

def z1303 : W := mkw 0x49001e2a8b58b5c5 0xffffffffffffffff

def z1304 : W := mkw 0x00f7fbff084fde00 0x3ce67fff000fff00

def z1305 : W := mkw 0x00fffdfffde74a00 0x3cfe7fffffffff00

def z1306 : W := mkw 0x49001e2a8b58b5c5 0xddeabe3f0ff0ff07

def z1307 : W := mkw 0x49001c2a8b50b545 0xddeafe3f8ff0ff07

def z1308 : W := mkw 0x001dfdfcfde00000 0x00f87ffcfff00000

def z1309 : W := mkw 0x8449084c1181080a 0x0020000c01800000

def z1310 : W := mkw 0x84496f4dd1ad18ae 0xebbdffcff1ff18ff

def z1311 : W := mkw 0x84ebfbff518fde2e 0xfff7ffff718fff3f

def z1312 : W := mkw 0x00bffdfffde3ce00 0x3cfe7fffffffff00

def z1313 : W := mkw 0x0000f7b0c00c00a0 0x22d57ff0f00f00f8

def z1314 : W := mkw 0x00a29abb000ad600 0x14c23e330000e700

def z1315 : W := mkw 0x8c496f4ed1cd1cae 0xebb5ffccf18f18ff

def z1316 : W := mkw 0x0324f3b06e0ee070 0x32d57ff07e0fe038

def z1317 : W := mkw 0x84400e4c918d18ae 0xebb5ffccf18f18ff

def z1318 : W := mkw 0x0324f720ee0ca0f0 0x22957fc0fe0f00f8

def z1319 : W := mkw 0x001cf5f5fde00000 0x00f87ffffff00000

def z1320 : W := mkw 0x84491c6e99c1180e 0xc9e8fe3f8ff01807

def z1321 : W := mkw 0x045ffdfffde01004 0x00f87ffffff00000

def z1322 : W := mkw 0x00e0f320000fde00 0x3c863e00000fff00

def z1323 : W := mkw 0x00000c0881000000 0x00e87e3f8ff00000

def z1324 : W := mkw 0x84496b4c508d182a 0xebb5ffccf18f18ff

def z1325 : W := mkw 0x0224f3b0640ec030 0x22913fc070070038

def z1326 : W := mkw 0x00000a0800081000 0x1ce67e3f0008ff00

def z1327 : W := mkw 0x00e36b4f000fde00 0x3ca67fcf000fff00

def z1328 : W := mkw 0x0324f7b0c80ec0a0 0x32d57ff0f00fe0f8

def z1329 : W := mkw 0x84596f4cd1ed18ae 0xebbdffccf1ff18ff

def z1330 : W := mkw 0x0b24f7b0ee0ef4f4 0x32d57ff0fe0fe0f8

def z1331 : W := mkw 0x840804d5d1834aae 0xff77c1fff18fffff

def z1332 : W := mkw 0x0120f7b0ca0ee0e0 0x32d57ff0fe0fe0f8

def z1333 : W := mkw 0x86effbff748fde3a 0x3ef77fff700fff38

def z1334 : W := mkw 0x0224e790e40e40b0 0x22913fc070070038

def z1335 : W := mkw 0x4be00200021ffff5 0xff078000000fffff

def z1336 : W := mkw 0x0020fb2a000c9400 0x1ce67e3f0008ff00

def z1337 : W := mkw 0x00416b4c000d1800 0x3ce67fff000fff00

def z1338 : W := mkw 0x490012220218b5c5 0xdd4680330008ffc7

def z1339 : W := mkw 0x0003fdffbde00000 0x00f87ffffff00000

def z1340 : W := mkw 0x50a2f3b3263ee751 0x36df7ff3fe7fe7f8

def z1341 : W := mkw 0xd8c3084f11f11f0f 0xcd2a800f01f01f07

def z1342 : W := mkw 0xd7600200021ffbff 0xff078000000fffff

def z1343 : W := mkw 0x491c0400fff02141 0x00180000fff00000

def z1344 : W := mkw 0x0016f7b3ec6c00a0 0x22dd7ff3fe7f00f8

def z1345 : W := mkw 0x84006700c00c00ae 0xe395ffc0f00f00ff

def z1346 : W := mkw 0x90001cffbde34a1a 0x22f97ffffff70038

def z1347 : W := mkw 0x84490a4c118d18ae 0xc920800c01801807

def z1348 : W := mkw 0x923fe1d574a74a3a 0x221101c070070038

def z1349 : W := mkw 0x00e3fbff240fde10 0x3ef77fff700fff38

def z1350 : W := mkw 0x4d080400cb5021e5 0xc10880008ff000c7

def z1351 : W := mkw 0xd000004436b1295b 0xff7fc1ffffffffff

def z1352 : W := mkw 0x400000d536b26151 0xff7fc1ffffffffff

def z1353 : W := mkw 0x49000a0a0218b5c5 0xdd26800f0008ffc7

def z1354 : W := mkw 0xd44963d576bf7bff 0xff1781c0700fffff

def z1355 : W := mkw 0x001f6d4ffde00000 0x00b87fcffff00000

def z1356 : W := mkw 0x84fffdfffde74a2a 0x22f97ffffff70038

def z1357 : W := mkw 0x0324e790e60ee0f0 0x32957fc0f00fe0f8

def z1358 : W := mkw 0x000169dd00034a00 0x3ce67fff000fff00

def z1359 : W := mkw 0xcf600200021ffdff 0xff078000000fffff

def z1360 : W := mkw 0x0003f9ff00024200 0x14e27fff0000e700

def z1361 : W := mkw 0x001ffd6ffde00000 0x00b83e0ffff00000

def z1362 : W := mkw 0x84086f08d18c10ae 0xebb5ffccf18f18ff

def z1363 : W := mkw 0x041ffdfffde000a4 0x00f87ffffff00000

def z1364 : W := mkw 0x490004008b5021c5 0xc92cc00c8ff818c7

def z1365 : W := mkw 0x00417b2a000c9400 0x1ce67e3f0008ff00

def z1366 : W := mkw 0x84416b4c108d18ae 0xebb5ffccf18f18ff

def z1367 : W := mkw 0x0003f9ff00000000 0x00e87fff8ff00000

def z1368 : W := mkw 0x00e3fb6e000d9c00 0x3ce67fff000fff00

def z1369 : W := mkw 0xcd49186e1bd1bd4f 0xdd6a803f0ff0ff07

def z1370 : W := mkw 0xd90002d536bbffdf 0xff1781c0700fffff

def z1371 : W := mkw 0x500290b326326351 0x144a00330e70e700

def z1372 : W := mkw 0x84ebfbff118fdeae 0xffe7ffff018fffff

def z1373 : W := mkw 0x490004008b5021c5 0x000800000e700000

def z1374 : W := mkw 0x53200200021ee3f1 0x36070000000fe7f8

def z1375 : W := mkw 0x844b084f1181180e 0xc920800f01801807

def z1376 : W := mkw 0xc90004449bd129cf 0xeb3dc1ccffff18ff

def z1377 : W := mkw 0xd324e3d576bfebfb 0xff1781c0700fffff

def z1378 : W := mkw 0x84fbfbff11efde0e 0xfdeeffff01ffff07

def z1379 : W := mkw 0x00e3fbff000ed600 0x14e27fff0000e700

def z1380 : W := mkw 0x001ffdfffde24010 0x22f97ffffff70038

def z1381 : W := mkw 0x41001e2a8b58a1c1 0xddeefe3f8ff8ffc7

def z1382 : W := mkw 0x49000400831021c5 0xc1008000818000c7

def z1383 : W := mkw 0x80496f4cd18d180a 0xebb5ffccf18f18ff

def z1384 : W := mkw 0x0334f7b0ee6ee0f0 0x32dd7ff0fe7fe0f8

def z1385 : W := mkw 0x49e01e2a8b5cb5c5 0xddeefe3f8ff8ffc7

def z1386 : W := mkw 0xc00000d536b1294b 0xff7fc1ffffffffff

def z1387 : W := mkw 0x04086700c10c00a4 0x22957fc0f00f00f8

def z1388 : W := mkw 0x00096d4cd9c00000 0x00b87fccfff00000

def z1389 : W := mkw 0x00fffbff74afde00 0x3cfe7fffffffff00

def z1390 : W := mkw 0x53a6f7b3ee3ee7f1 0x36df7ff3fe7fe7f8

def z1391 : W := mkw 0x00097d2ac9400000 0x00e87e3f8ff00000

def z1392 : W := mkw 0x001ffdbbfde00000 0x00d83e33fff00000

def z1393 : W := mkw 0xcf0c0400ffd021ff 0xc3198000fff000ff

def z1394 : W := mkw 0x591690b32e72e751 0x144a00330e70e700

def z1395 : W := mkw 0x00006590e6026050 0x32d57ff0fe0fe0f8

def z1396 : W := mkw 0x001ffd2ac9400000 0x00883e008ff00000

def z1397 : W := mkw 0xd4080400d39021ff 0xc3118000f18000ff

def z1398 : W := mkw 0x00206700c00ec0a0 0x32957fc0f00fe0f8

def z1399 : W := mkw 0x8449084d11a1180e 0xc928800f01f01807

def z1400 : W := mkw 0x00e3fbff240fde00 0x3cf67ffffe0fff00

def z1401 : W := mkw 0x001ffdfffde00000 0x00e83e3f0ff00000

def z1402 : W := mkw 0x00e39aff000bde00 0x1ce67e3f0008ff00

def z1403 : W := mkw 0x000065d5f4a00000 0x00f87ffffff00000

def z1404 : W := mkw 0x0224e700c00c00a0 0x22957fc0f00f00f8

def z1405 : W := mkw 0x845b084e11c1180e 0xc920800c01801807

def z1406 : W := mkw 0x04e3fbff000fdea4 0x3ce67fff000fff00

def z1407 : W := mkw 0x00029cbb89400000 0x00e87e3f8ff00000

def z1408 : W := mkw 0xd0c300d536b36b5b 0xff7fc1ffffffffff

def z1409 : W := mkw 0x84ebfbff108fde0a 0x3ce67fff000fff00

def z1410 : W := mkw 0x49001a2a0218b5c5 0xddeefe3f8ff8ffc7

def z1411 : W := mkw 0x01006700c20ca0e0 0x32957fc0f00fe0f8

def z1412 : W := mkw 0x00416b4c000f5a00 0x3ca67fcc000fff00

def z1413 : W := mkw 0x00a0f3b0000ec600 0x34c67ff0000fe700

def z1414 : W := mkw 0x84080e4cd18918ae 0xebb5ffccf18f18ff

def z1415 : W := mkw 0x490006008b58b5c5 0xdd0680000008ffc7

def z1416 : W := mkw 0x49400200021dbdc5 0xfd068000000fffc7

def z1417 : W := mkw 0x0f6dff2ac94c94a4 0x00803e0000000000

def z1418 : W := mkw 0x00000add000b5a00 0x3ce67fff000fff00

def z1419 : W := mkw 0x0324f7b0ef0ee0f4 0xf3d5fff0ff8fe0ff

def z1420 : W := mkw 0x84401a2a000d9cae 0xffe7fe3f000fffff

def z1421 : W := mkw 0x00001c6e99c00000 0x00f87ffffff00000

def z1422 : W := mkw 0x0020f7b0e60ee0f0 0x32d57ff0fe0fe0f8

def z1423 : W := mkw 0x00096f4cd18c10a4 0xebb5ffccf18f18ff

def z1424 : W := mkw 0x00017b6e00089400 0x1ce67fff0008ff00

def z1425 : W := mkw 0x40e00200021fff41 0xfd068000000fffc7

def z1426 : W := mkw 0x0336f7b2ee4ee0f0 0x32d57ff0fe0fe0f8

def z1427 : W := mkw 0x5324f7b0ee1ee3f1 0x36d77ff0fe0fe7f8

def z1428 : W := mkw 0x00ebfbff118fde00 0x3ce67fff018fff00

def z1429 : W := mkw 0x001cf520fde00000 0x00983e00fff00000

def z1430 : W := mkw 0x50e00200021fff51 0x3c060000000fff00

def z1431 : W := mkw 0x031ffdfffde000a0 0x00f87ffffff00000

def z1432 : W := mkw 0x001ffdfffde10800 0x28fc7fffffff1800

def z1433 : W := mkw 0x001ffdfffde34a00 0x20f87ffffff70000

def z1434 : W := mkw 0x9003e1d534a34a1a 0x221101c070070038

def z1435 : W := mkw 0x48000e0a835835c5 0xddeefe3f8ff8ffc7

def z1436 : W := mkw 0x0324f7b0ee0ee0f0 0x22913fc0fe0700f8

def z1437 : W := mkw 0xd009084d11b10b0b 0xcd2a800f01f01f07

def z1438 : W := mkw 0x0043fbff000d9c00 0x3ce67fff000fff00

def z1439 : W := mkw 0x0324f720ca0ee0f0 0x32957fc0f00fe0f8

def z1440 : W := mkw 0xc90002000219bdcf 0xff078000000fffff

def z1441 : W := mkw 0x0324f7b1ee2ee0f0 0x32dd7ff3fe7fe0f8

def z1442 : W := mkw 0x00169cffbde00000 0x00f87ffffff00000

def z1443 : W := mkw 0x841ffdfffde0002a 0x02f97ffffff00038

def z1444 : W := mkw 0x04ffff2ac94c94a4 0x00803e0000000000

def z1445 : W := mkw 0x491c1e2acb58b5c5 0xddeefe3f8ff8ffc7

def z1446 : W := mkw 0x00416f4cc10d18a4 0xebb5ffccf18f18ff

def z1447 : W := mkw 0x00e7fbff2c0fde00 0x3ce67fff0e0fff00

def z1448 : W := mkw 0x84496f4ed1cd18ae 0xebbdffcff1ff18ff

def z1449 : W := mkw 0x00e3fb6e000fde00 0x3ca67fcc000fff00

def z1450 : W := mkw 0x00e16bdd000fde00 0x3ce67fff000fff00

def z1451 : W := mkw 0x80001a6e10899c0a 0xfff7fffff18fffff

def z1452 : W := mkw 0xd45b084f11f11b0f 0xcd2a800f01f01f07

def z1453 : W := mkw 0x00006700c20c20e0 0x32d57ff0fe0fe0f8

def z1454 : W := mkw 0x00006700c20e60f0 0x32957fc0f00fe0f8

def z1455 : W := mkw 0x800006449089088a 0xebb5ffccf18f18ff

def z1456 : W := mkw 0x00001aff00089400 0x1ce67fff0008ff00

def z1457 : W := mkw 0x532490b02e12e351 0x144200300e00e700

def z1458 : W := mkw 0xd3e00200021ffffb 0xff078000000fffff

def z1459 : W := mkw 0x4b041e2acb58b5e5 0xddeefe3f8ff8ffc7

def z1460 : W := mkw 0x4d491e2a8b58b5c5 0xddeefe3f8ff8ffc7

def z1461 : W := mkw 0x533690b32e72e351 0x144a00330e70e700

def z1462 : W := mkw 0x80e3fbff34afde0a 0xffffffffffffffff

def z1463 : W := mkw 0x4d401e2a8b5cb5e5 0xddeefe3f8ff8ffc7

def z1464 : W := mkw 0x8d496f4cd9cd18ae 0xebb5ffccf18f18ff

def z1465 : W := mkw 0xd4e00200021fffff 0xff078000000fffff

def z1466 : W := mkw 0x09007f2ac94c94a4 0x00803e0000000000

def z1467 : W := mkw 0x00001c2a89408400 0x14ea7e3f8ff0e700

def z1468 : W := mkw 0xd22480d536b36b5b 0xff7fc1ffffffffff

def z1469 : W := mkw 0xd90002000218b5df 0xdf0780000008ffff

def z1470 : W := mkw 0x490002000218b541 0x1c0600000008ff00

def z1471 : W := mkw 0x92e7fbff74afde3a 0x3ef77fff700fff38

def z1472 : W := mkw 0x00417bff000fde00 0x3ce67fff000fff00

def z1473 : W := mkw 0xd0200200021feb5b 0xff078000000fffff

def z1474 : W := mkw 0xd9e00200021fffdf 0xff078000000fffff

def z1475 : W := mkw 0x4b0004008b5021f5 0xc30980008ff000ff

def z1476 : W := mkw 0x0004f720c80c00a0 0x22957fc0f00f00f8

def z1477 : W := mkw 0x00e3fbff000c9400 0x1ce67fff0008ff00

def z1478 : W := mkw 0x00169c2a89400000 0x00e87e3f8ff00000

def z1479 : W := mkw 0x0000fbba00089400 0x1ce67fff0008ff00

def z1480 : W := mkw 0x00001aff34a89400 0x1cfe7ffffff8ff00

def z1481 : W := mkw 0x0024f7b0ee0ee050 0x32d57ff0fe0fe0f8

def z1482 : W := mkw 0x001ff9ff74a00000 0x00f87ffffff00000

def z1483 : W := mkw 0x4b1c0400fff021f5 0xc3198000fff000ff

def z1484 : W := mkw 0x845ffdfffde508ae 0xe3f9fffffff700ff

def z1485 : W := mkw 0x0224e390640e4030 0x22957fc0700f0038

def z1486 : W := mkw 0x94496dddf5a74a3a 0x22f97ffffff70038

def z1487 : W := mkw 0x001ffdffc9400000 0x00e87fff8ff00000

def z1488 : W := mkw 0x4b249e2a8b58b5c5 0xddeefe3f8ff8ffc7

def z1489 : W := mkw 0x49c30a4f0219bfc5 0xdd26800f0008ffc7

def z1490 : W := mkw 0x502090b12632e351 0x144a00330e70e700

def z1491 : W := mkw 0x00c37b6f000d9e00 0x3ce67fff000fff00

def z1492 : W := mkw 0xd90004009bf021cf 0xc10880008ff000c7

def z1493 : W := mkw 0xdd400200021fffff 0xff078000000fffff

def z1494 : W := mkw 0x00e3fbbb000fde00 0x3cc63e33000fff00

def z1495 : W := mkw 0x8000084c1181180e 0xc920800c01801807

def z1496 : W := mkw 0x000dfdfefdc00000 0x00f87ffffff00000

def z1497 : W := mkw 0x400012200218a141 0xddeefe3f8ff8ffc7

def z1498 : W := mkw 0x00e3fbff10afde00 0x3cee7fff01ffff00

def z1499 : W := mkw 0x00006300400c0020 0x22957fc0700f0038

def z1500 : W := mkw 0x00c31c6f89411e00 0x0cea7e3f8ff01f00

def z1501 : W := mkw 0xdd080400fff021ff 0xc3198000fff000ff

def z1502 : W := mkw 0x00fffdfffde75e00 0x2cfa7ffffff71f00

def z1503 : W := mkw 0x00001a2a00089400 0x1cee7e3f8ff8ff00

def z1504 : W := mkw 0x8449084c1181180e 0xc924c00c818818c7

def z1505 : W := mkw 0x0000060080080080 0x22957fc0f00f00f8

def z1506 : W := mkw 0x00e0f3f5000fde00 0x3ce67fff000fff00

def z1507 : W := mkw 0x00e01a2a000fde00 0x3c863e00000fff00

def z1508 : W := mkw 0xcd0002000218b5ef 0xdf0780000008ffff

def z1509 : W := mkw 0x49000200021831c5 0xc9048000000818c7

def z1510 : W := mkw 0x0004f5b0ec040020 0x22d17ff0fe070038

def z1511 : W := mkw 0x033ffdfffde08000 0x00f87ffffff00000

def z1512 : W := mkw 0x001ffdfffde00084 0xc1f8fffffff000c7

def z1513 : W := mkw 0x0224e790e60e60f0 0x32d57ff0fe0fe0f8

def z1514 : W := mkw 0xd0080400f7b0215b 0xc3198000fff000ff

def z1515 : W := mkw 0x03a6f7b2ee0ee4f0 0x32d57ff0fe0fe0f8

def z1516 : W := mkw 0x92e7e1d574a74a3a 0x221101c070070038

def z1517 : W := mkw 0x49000400af5021d5 0xc3198000fff000ff

def z1518 : W := mkw 0x841ffdfffde108ae 0xebfdffffffff18ff

def z1519 : W := mkw 0x84c9084c11811e0e 0xcd22800c01801f07

def z1520 : W := mkw 0x00bffdfffde08400 0x00f87ffffff00000

def z1521 : W := mkw 0x0024f7b0ec0ec0a0 0x32d57ff0fe0fe0f8

def z1522 : W := mkw 0x84db084f11e11e0e 0xcd2a800f01f01f07

def z1523 : W := mkw 0x0be7ff2ac94c94a4 0x00803e0000000000

def z1524 : W := mkw 0x867ffdfffde7483a 0x22f97ffffff70038

def z1525 : W := mkw 0x00f692b32c6fde00 0x3c4e00330e7fff00

def z1526 : W := mkw 0x490006008b5831c5 0xc90c80008ff818c7

def z1527 : W := mkw 0x80006700c00d08aa 0xeb95ffc0f00f18ff

def z1528 : W := mkw 0x001c04d5fde34a00 0x3c7e41ffffffff00

def z1529 : W := mkw 0x001ff5f7fce00000 0x00d87ff3fe700000

def z1530 : W := mkw 0x0320f7b0c20ee0f0 0x32d57ff0f00fe0f8

def z1531 : W := mkw 0x03a4f7b0ee0ee6f0 0x36d77ff0fe0fe7f8

def z1532 : W := mkw 0x84496f4cd18d18ae 0xe391bfc0f18700ff

def z1533 : W := mkw 0x00001a2a08489400 0x1cee7e3f0e78ff00

def z1534 : W := mkw 0x845d6f4cd9cd18ae 0xebb5ffccf18f18ff

def z1535 : W := mkw 0x00fbfbff014fde00 0x3ce67fff000fff00

def z1536 : W := mkw 0x4b040400af5021d5 0xc10880008ff000c7

def z1537 : W := mkw 0x00001a6e00099c00 0x3ce67fff000fff00

def z1538 : W := mkw 0x0b3fff2ac94c94a4 0x00803e0000000000

def z1539 : W := mkw 0x001ffdfffde00000 0x00d83ff37e700000

def z1540 : W := mkw 0x532490b02e32e151 0x104800300e70e000

def z1541 : W := mkw 0x901ffdfffde10a0a 0x00f87ffffff00000

def z1542 : W := mkw 0x001ffdbaed400000 0x00f87ffffff00000

def z1543 : W := mkw 0x841ffdfffde0000e 0xc1f8fffffff00007

def z1544 : W := mkw 0x0023fbff000ed400 0x3ce67fff000fff00

def z1545 : W := mkw 0x49000e088b5831c5 0xddeefe3f8ff8ffc7

def z1546 : W := mkw 0x4b24e590ef5661f5 0xe31981c0fff700ff

def z1547 : W := mkw 0x03207720ca0ee0f0 0x32d57ff0fe0fe0f8

def z1548 : W := mkw 0x8449084c1181180e 0x0000000000000000

def z1549 : W := mkw 0xcd496344529dbdef 0xff1781c0700fffff

def z1550 : W := mkw 0x59000200021af7d5 0xdd0680000008ffc7

def z1551 : W := mkw 0x0324f720c80c80a0 0x22913fc070070038

def z1552 : W := mkw 0x0000122200088400 0x14c67e330008e700

def z1553 : W := mkw 0x001698bb2c600000 0x00e87e3f0e700000

def z1554 : W := mkw 0xd449084c11b1190f 0xc928800c01f01807

def z1555 : W := mkw 0x04ebfbff400fde20 0x3ce67fff000fff00

def z1556 : W := mkw 0x84496744d08d08aa 0xebb5ffccf18f18ff

def z1557 : W := mkw 0x80416f4cd08d18aa 0xebb5ffccf18f18ff

def z1558 : W := mkw 0x00e3f3f7000fce00 0x34c67ff3000fe700

def z1559 : W := mkw 0x4b24e390661ef5f5 0xff1781c0700fffff

def z1560 : W := mkw 0xd1000400beb021db 0xc3198000fff000ff

def z1561 : W := mkw 0xd01680d536b36b5b 0xff7fc1ffffffffff

def z1562 : W := mkw 0x00006790e40c00a0 0x22d57ff0fe0f00f8

def z1563 : W := mkw 0x00001a2a00089400 0x1c863e000008ff00

def z1564 : W := mkw 0x49200200021ef5c5 0xfd068000000fffc7

def z1565 : W := mkw 0x4d081e2acb58b5e5 0xddeefe3f8ff8ffc7

def z1566 : W := mkw 0x04ebfbff010fde04 0x3ce67fff000fff00

def z1567 : W := mkw 0x021ffdfffde00030 0x02f97ffffff00038

def z1568 : W := mkw 0x48001a2a0358b545 0xddeefe3f8ff8ffc7

def z1569 : W := mkw 0x00e002d534afde00 0x3c7e41ffffffff00

def z1570 : W := mkw 0x490002000218a5c1 0x140600000008e7c0

def z1571 : W := mkw 0x00e01220000fde00 0x3cc67e30000fff00

def z1572 : W := mkw 0x00821a2b00089600 0x1ce67e3f0008ff00

def z1573 : W := mkw 0x501c0400fff02151 0x00180000fff00000

def z1574 : W := mkw 0xd0000400b7b021df 0xc3198000fff000ff

def z1575 : W := mkw 0x00e1fbfc000fde00 0x3ce67ffc000fff00

def z1576 : W := mkw 0x00f7fbff242fde00 0x3ce67fff000fff00

def z1577 : W := mkw 0x84496b4c118d180e 0xebb5ffccf18f18ff

def z1578 : W := mkw 0xd0000400f6b021fb 0xc3198000fff000ff

def z1579 : W := mkw 0x84497d6ed9c5082a 0x22f97ffffff70038

def z1580 : W := mkw 0x0224f1b064064030 0x22d17ff070070038

def z1581 : W := mkw 0x0004fdfffde00000 0x00f87ffffff00000

def z1582 : W := mkw 0x4b200200021af5d5 0xdd0680000008ffc7

def z1583 : W := mkw 0x00091c6e99c00000 0x00e87e3f8ff00000

def z1584 : W := mkw 0x49e3e3d5021fffc5 0xfd0681c0000fffc7

def z1585 : W := mkw 0x40000a0802183141 0xddeefe3f8ff8ffc7

def z1586 : W := mkw 0x84496f08d18c10ae 0xe395ffc0f18f00ff

def z1587 : W := mkw 0x000169dd34a00000 0x00f87ffffff00000

def z1588 : W := mkw 0x001ffdfffde01004 0xc9f8fffffff01807

def z1589 : W := mkw 0x41001e2a8a18b5c1 0xddeefe3f8ff8ffc7

def z1590 : W := mkw 0xd4400200021d39ff 0xeb058000000f18ff

def z1591 : W := mkw 0x0324e790ee0e60f0 0x22957fc0fe0f00f8

def z1592 : W := mkw 0x0000122000089400 0x1cc67e300008ff00

def z1593 : W := mkw 0x00f3fbff006fde00 0x3cee7fff007fff00

def z1594 : W := mkw 0x00c31aff000bde00 0x3ce67fff000fff00

def z1595 : W := mkw 0x490004008a1021c5 0xc10080008e0000c7

def z1596 : W := mkw 0xc449084c1191190f 0xcd2a800f01f01f07

def z1597 : W := mkw 0x9004e1d574a34a1a 0x221101c070070038

def z1598 : W := mkw 0x00000e0881081084 0xebb5ffccf18f18ff

def z1599 : W := mkw 0x4b36f7b3ee7ee5f1 0x36df7ff3fe7fe7f8

def z1600 : W := mkw 0x84cb084e11811c0e 0xc920800c01801807

def z1601 : W := mkw 0x09001c2a89400084 0x00e87e3f8ff00000

def z1602 : W := mkw 0x590016b3ae7ae7d1 0x36df7ff3fe7fe7f8

def z1603 : W := mkw 0x845c0600fded18ae 0xeb1d8000ffff18ff

def z1604 : W := mkw 0x800000d534a34a0a 0xff7fc1ffffffffff

def z1605 : W := mkw 0x00c36bdf000f5e00 0x3ce67fff000fff00

def z1606 : W := mkw 0x490014228b5021c5 0xc14880338ff000c7

def z1607 : W := mkw 0x023ffdfffde40020 0x00f87ffffff00000

def z1608 : W := mkw 0x0020f3b2000ec400 0x34c67ff3000fe700

def z1609 : W := mkw 0x001b7d6fd9e00000 0x00f87ffffff00000

def z1610 : W := mkw 0x0004fd2ac9400000 0x00e87e3f8ff00000

def z1611 : W := mkw 0x40000c0883102141 0xddeefe3f8ff8ffc7

def z1612 : W := mkw 0x00001a2a01089404 0xdde6fe3f0188ff07

def z1613 : W := mkw 0x490010b22e52e551 0x144a00330e70e700

def z1614 : W := mkw 0x80416f4c918d188e 0xebb5ffccf18f18ff

def z1615 : W := mkw 0x8449084d11811a0e 0xcd22800f01801f07

def z1616 : W := mkw 0x00e3fbff010fde04 0xfde6ffff018fff07

def z1617 : W := mkw 0x0b24f7b2ee4ee4f0 0x32d57ff0fe0fe0f8

def z1618 : W := mkw 0x00000a0800089400 0x1ca67e0c0008ff00

def z1619 : W := mkw 0x84fffbff74afde2a 0x3ef77fff700fff38

def z1620 : W := mkw 0x00017d6e89400000 0x00e87fff8ff00000

def z1621 : W := mkw 0x072cf7b0ef0ee0f4 0x32d57ff0fe0fe0f8

def z1622 : W := mkw 0xd3040400ee1021fb 0xc3118000fe0000ff

def z1623 : W := mkw 0xd0096d4cd3936b5b 0xffb7ffccf18fffff

def z1624 : W := mkw 0x84406744d08d18ae 0xebb5ffccf18f18ff

def z1625 : W := mkw 0x00fffbff400fde00 0x3ce67fff000fff00

def z1626 : W := mkw 0x00bffdfffde24200 0x00f87ffffff00000

def z1627 : W := mkw 0x49040400ef5021c5 0xc1188000fff000c7

def z1628 : W := mkw 0xd000004412936b5b 0xff7fc1ffffffffff

def z1629 : W := mkw 0xdb200200021fffff 0xff078000000fffff

def z1630 : W := mkw 0x0043fbff000f5a00 0x3ce67fff000fff00

def z1631 : W := mkw 0x801ffdfffde1080a 0xc9f8fffffff01807

def z1632 : W := mkw 0x00fbfbff10afde00 0x3ce67fff000fff00

def z1633 : W := mkw 0x00e3fbbb000ed600 0x34c67ff3000fe700

def z1634 : W := mkw 0x00fffbff75efde00 0x3cfe7fff71ffff00

def z1635 : W := mkw 0x84406f08c10d18ae 0xebb5ffccf18f18ff

def z1636 : W := mkw 0x00096d4cf5a00000 0x00b87fccfff00000

def z1637 : W := mkw 0x0017fdffad600000 0x00e87fff8ff00000

def z1638 : W := mkw 0x0324f7b0ee0ee0f0 0xfbf5fffcff8ff8ff

def z1639 : W := mkw 0x84e3fbff000fde2a 0x3ee77fff000fff38

def z1640 : W := mkw 0x081ffdfffde01404 0x00f87ffffff00000

def z1641 : W := mkw 0x80e3fbff108fde0a 0x3ef77fff700fff38

def z1642 : W := mkw 0x845ffdfffde5182e 0xebf9fffffff7183f

def z1643 : W := mkw 0x00a292b3000ac600 0x14c67e330008e700

def z1644 : W := mkw 0x00041c2aed400000 0x00f87e3ffff00000

def z1645 : W := mkw 0xd0416b4c36bd395b 0xebbdffccffff18ff

def z1646 : W := mkw 0x001f1c6ffde00000 0x00f87e3ffff00000

def z1647 : W := mkw 0xd0000200021b7bdf 0xff078000000fffff

def z1648 : W := mkw 0x00006300000c0000 0x22957fc0f00f00f8

def z1649 : W := mkw 0x09001c2a89408400 0x00e87e3f8ff00000

def z1650 : W := mkw 0xd90004008b5021df 0xc30980008ff000ff

def z1651 : W := mkw 0x00001cff89400000 0x00e87fff8ff00000

def z1652 : W := mkw 0x49000200021af5d5 0xff078000000fffff

def z1653 : W := mkw 0x90e3fbff34afde1a 0xfff7fffff18fffff

def z1654 : W := mkw 0xc00000d512936b4b 0xff7fc1ffffffffff

def z1655 : W := mkw 0x4800089a27527555 0xff7fc1ffffffffff

def z1656 : W := mkw 0x0324f7b0ee0ee0f0 0x32d13ff07e07e038

def z1657 : W := mkw 0x0320f3b0260ee0f0 0x32d57ff0fe0fe0f8

def z1658 : W := mkw 0x80001c6e99c1080a 0xebfdffffffff18ff

def z1659 : W := mkw 0x53a690b32e32e751 0x144a00330e70e700

def z1660 : W := mkw 0x00a29cbb8942c600 0x14ea7e3f8ff0e700

def z1661 : W := mkw 0x04496700c00c00a0 0x22957fc0f00f00f8

def z1662 : W := mkw 0x0336f7b1ee2ee0f0 0x32d57ff0fe0fe0f8

def z1663 : W := mkw 0x001ffdfffde10a00 0x0cfa7ffffff01f00

def z1664 : W := mkw 0x84096f4cd18c00ae 0xe3b5ffccf18f00ff

def z1665 : W := mkw 0x000012f5000bca00 0x3ce67fff000fff00

def z1666 : W := mkw 0x04406700c00c10a4 0x22957fc0f00f00f8

def z1667 : W := mkw 0x001ffd2afde00000 0x00f87e3ffff00000

def z1668 : W := mkw 0x0020f3b0000fca00 0x3cc67ff0000fff00

def z1669 : W := mkw 0x0000fdba89400000 0x00e87fff8ff00000

def z1670 : W := mkw 0x87696f4cd18d98ae 0xebb5ffccf18f18ff

def z1671 : W := mkw 0x00001a6f00099e00 0x1ce67e3f0008ff00

def z1672 : W := mkw 0x0104f7b0ee0ca0e0 0x32d57ff0fe0fe0f8

def z1673 : W := mkw 0x49a00200021af7c5 0xdd0680000008ffc7

def z1674 : W := mkw 0x001bfdff99e00000 0x00e87fff8ff00000

def z1675 : W := mkw 0x845b6f4dd1ad18ae 0xebb5ffccf18f18ff

def z1676 : W := mkw 0x49001c2a8b5021c5 0xddeefe3f8ff8ffc7

def z1677 : W := mkw 0x00181c2a99e00000 0x00e87e3f8ff00000

def z1678 : W := mkw 0x84cb084d11811a0e 0xc920800c01801807

def z1679 : W := mkw 0x00e01aff000fde00 0x3ce67fff000fff00

def z1680 : W := mkw 0x4324f7b0ee1ee1f1 0x36df7ff3fe7fe7f8

def z1681 : W := mkw 0x00e3fb2a000ed600 0x14823e000000e700

def z1682 : W := mkw 0x001d6dddfde00000 0x00f87ffffff00000

def z1683 : W := mkw 0xc90002441299bdcf 0xff37c1ccf18fffff

def z1684 : W := mkw 0x9449084d11a11a0e 0xc920800c01801807

def z1685 : W := mkw 0x49c31e2a8b58b5c5 0xddeefe3f8ff8ffc7

def z1686 : W := mkw 0xd000009026136b5b 0xff7fc1ffffffffff

def z1687 : W := mkw 0x001e9cbbfde00000 0x00f87e3ffff00000

def z1688 : W := mkw 0x490012220a58b5c5 0xdd0680000008ffc7

def z1689 : W := mkw 0x00001a2a00089484 0xdde6fe3f0008ffc7

def z1690 : W := mkw 0x49a292b3021af7c5 0xdd4680330008ffc7

def z1691 : W := mkw 0x00001cbaad400000 0x00f87ffffff00000

def z1692 : W := mkw 0x491b1e2a8b58b5c5 0xddeefe3f8ff8ffc7

def z1693 : W := mkw 0x001b1cffbde00000 0x00f87ffffff00000

def z1694 : W := mkw 0x845ffdfffde1180e 0xebfdffffffff18ff

def z1695 : W := mkw 0x00fffbff7cefde00 0x3cfe7fff7e7fff00

def z1696 : W := mkw 0x4b200200021cb5e5 0xdd0680000008ffc7

def z1697 : W := mkw 0x801ffdfffde0000a 0xc3f9fffffff000ff

def z1698 : W := mkw 0x49000400bff021c5 0xc1188000fff000c7

def z1699 : W := mkw 0x000dfdfdfda00000 0x00f87ffffff00000

def z1700 : W := mkw 0x9224f5f5fca74a3a 0x22f97ffffff70038

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z7,z5,z6]),(1,[z1,z2,z3,z5,z8,z6]),(1,[z0,z1,z9,z3,z5,z6])],[(0,[z10,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z11,z2,z3,z5,z6]),(0,[z0,z2,z12,z13,z3,z5,z6]),(0,[z0,z2,z13,z3,z14,z5,z6]),(0,[z0,z15,z1,z2,z3,z16,z6]),(0,[z17,z0,z1,z2,z3,z5,z6])],[(0,[z0,z18,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z20,z5,z6])],[(0,[z21,z0,z22,z2,z3,z5,z6]),(0,[z0,z2,z23,z13,z3,z5,z6]),(1,[z0,z1,z2,z24,z5,z25])],[(0,[z0,z1,z2,z3,z26,z5,z6]),(0,[z0,z27,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z28]),(0,[z29,z19,z0,z1,z3,z5,z6]),(0,[z19,z0,z1,z30,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z31]),(0,[z0,z1,z32,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z33,z5,z6]),(0,[z0,z1,z3,z34,z35,z5,z6]),(0,[z36,z0,z1,z2,z3,z16,z6]),(0,[z0,z2,z3,z5,z37,z38,z6])],[(0,[z39,z40,z1,z2,z3,z5,z6])],[(0,[z0,z41,z42,z2,z3,z5,z6]),(0,[z43,z0,z1,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z16,z5,z6]),(0,[z0,z1,z2,z3,z5,z45,z6]),(0,[z0,z1,z46,z2,z3,z5,z6]),(1,[z47,z1,z2,z3,z5,z6])],[(0,[z48,z49,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z50]),(0,[z51,z0,z1,z2,z24,z5,z6])],[(0,[z0,z52,z1,z2,z53,z5,z6]),(0,[z0,z1,z54,z55,z3,z5,z6]),(0,[z0,z1,z2,z56,z3,z5,z6]),(0,[z0,z1,z57,z3,z14,z5,z6])],[(0,[z58,z48,z1,z2,z3,z5,z6]),(0,[z48,z0,z1,z2,z59,z5,z6]),(0,[z51,z0,z2,z3,z60,z5,z6])],[(1,[z0,z1,z61,z3,z5,z6]),(0,[z39,z1,z2,z3,z5,z6,z62]),(1,[z0,z1,z2,z3,z63,z6]),(0,[z0,z1,z2,z5,z64,z6,z65])],[(1,[z0,z66,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z67,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z68])],[],[(0,[z69,z0,z1,z2,z5,z70,z6]),(0,[z0,z1,z2,z3,z53,z5,z6])]],
   [[(0,[z71,z0,z1,z72,z3,z5,z6]),(0,[z0,z2,z13,z73,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z74,z75]),(0,[z0,z1,z3,z35,z5,z6,z25])],[(0,[z76,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z77])],[(0,[z0,z1,z2,z3,z5,z6,z78])],[(0,[z79,z0,z1,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z80,z5,z6]),(0,[z0,z81,z1,z2,z3,z5,z6]),(1,[z0,z22,z2,z3,z82,z6]),(0,[z0,z83,z2,z3,z60,z5,z6]),(0,[z36,z0,z1,z2,z5,z38,z6]),(0,[z0,z1,z2,z3,z84,z5,z6])],[(0,[z48,z1,z2,z3,z5,z6,z25]),(0,[z0,z85,z1,z3,z5,z45,z6])],[(0,[z0,z1,z2,z3,z5,z63,z6]),(0,[z51,z0,z46,z2,z3,z5,z6]),(1,[z0,z15,z2,z3,z45,z6]),(0,[z0,z1,z2,z86,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z87])],[(0,[z0,z1,z88,z2,z3,z5,z6]),(0,[z0,z1,z89,z2,z3,z5,z6])],[(0,[z48,z1,z2,z90,z3,z5,z6]),(0,[z69,z0,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z23,z3,z5,z6])],[(0,[z91,z1,z2,z3,z5,z92,z6]),(0,[z0,z52,z1,z2,z24,z5,z6])],[(0,[z0,z93,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z94,z3,z5,z38]),(0,[z1,z2,z3,z16,z95,z5,z6])],[(0,[z0,z1,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z96,z3,z5,z6]),(0,[z0,z1,z2,z3,z97,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z98]),(0,[z0,z1,z2,z99,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z100,z6])],[(0,[z0,z1,z2,z3,z101,z5,z6]),(1,[z102,z0,z1,z3,z5,z6]),(0,[z103,z1,z2,z3,z35,z5,z6])],[(0,[z0,z104,z1,z2,z3,z5,z6]),(0,[z51,z0,z105,z2,z3,z5,z6]),(0,[z51,z0,z2,z3,z53,z5,z6])],[(0,[z76,z1,z2,z3,z5,z6,z62]),(0,[z19,z0,z1,z3,z59,z5,z6]),(0,[z0,z1,z2,z106,z3,z5,z6]),(0,[z107,z1,z2,z3,z60,z5,z6]),(0,[z19,z0,z1,z108,z3,z5,z6])],[(0,[z0,z1,z2,z3,z109,z5,z6]),(0,[z110,z52,z1,z2,z3,z5,z6])]],
   [[(1,[z48,z1,z2,z5,z70,z6]),(0,[z51,z19,z0,z2,z3,z5,z6]),(0,[z0,z1,z111,z2,z3,z5,z6]),(0,[z0,z1,z111,z3,z35,z5,z6])],[(0,[z112,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z113,z5,z6]),(0,[z48,z93,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z5,z92,z6]),(0,[z19,z114,z0,z1,z3,z5,z6]),(0,[z115,z51,z0,z2,z3,z5,z6]),(0,[z0,z116,z55,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z117])],[(0,[z0,z1,z118,z2,z3,z5,z6])],[(0,[z0,z119,z1,z2,z3,z5,z6]),(0,[z71,z0,z2,z13,z3,z5,z6]),(1,[z0,z116,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z120,z6]),(0,[z69,z0,z1,z2,z44,z5,z6]),(0,[z51,z0,z2,z23,z3,z5,z6]),(0,[z0,z1,z2,z3,z121,z5,z6]),(1,[z122,z1,z2,z3,z5,z6])],[(0,[z1,z2,z44,z3,z5,z6,z62]),(1,[z0,z123,z2,z3,z5,z6]),(1,[z124,z0,z2,z3,z5,z6])],[(0,[z0,z15,z41,z2,z3,z5,z6]),(0,[z0,z1,z125,z44,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z126,z6]),(1,[z81,z1,z2,z3,z5,z6]),(0,[z0,z2,z13,z3,z16,z5,z6]),(0,[z0,z127,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z3,z5,z128,z6])],[(0,[z129,z0,z1,z2,z3,z5,z6]),(1,[z48,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z130])],[(0,[z1,z2,z44,z3,z5,z6,z75]),(1,[z0,z105,z42,z3,z5,z6]),(0,[z0,z1,z2,z3,z131,z5,z6]),(1,[z1,z2,z3,z5,z6,z87])],[(0,[z0,z1,z2,z132,z3,z5,z6]),(0,[z102,z0,z1,z2,z3,z5,z6]),(0,[z51,z51,z0,z2,z3,z5,z6]),(0,[z133,z0,z1,z2,z3,z5,z6])],[(0,[z91,z0,z1,z134,z3,z5,z6]),(0,[z0,z22,z2,z3,z82,z5,z6])],[(0,[z0,z135,z1,z2,z3,z5,z6]),(0,[z48,z1,z42,z2,z3,z5,z6]),(0,[z0,z136,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z137,z6])],[(0,[z76,z1,z2,z44,z3,z5,z6]),(0,[z0,z1,z134,z3,z35,z5,z6]),(0,[z0,z105,z1,z2,z3,z63,z6]),(0,[z0,z1,z2,z3,z138,z5,z6]),(0,[z0,z1,z139,z13,z3,z5,z6])],[(0,[z0,z1,z2,z140,z3,z5,z6]),(0,[z0,z1,z2,z141,z3,z5,z6]),(0,[z51,z0,z111,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z142,z5,z6])],[(0,[z0,z143,z42,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z55,z2,z144,z5,z6])],[(0,[z145,z0,z49,z1,z3,z5,z6]),(0,[z51,z0,z52,z2,z3,z5,z6]),(0,[z0,z146,z1,z2,z3,z5,z6])],[(0,[z0,z49,z143,z2,z3,z5,z6]),(0,[z147,z0,z1,z2,z3,z5,z6]),(0,[z148,z0,z1,z2,z3,z5,z6]),(0,[z0,z149,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z150,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z151]),(1,[z0,z1,z152,z3,z5,z6]),(0,[z0,z153,z2,z3,z5,z6,z154])],[(0,[z0,z155,z1,z2,z3,z5,z6]),(0,[z1,z2,z44,z44,z3,z5,z6]),(1,[z0,z156,z2,z3,z5,z6]),(0,[z157,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z24,z3,z5,z70])],[(1,[z48,z1,z2,z44,z5,z6]),(0,[z0,z42,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z70,z6])],[(0,[z0,z1,z2,z3,z158,z5,z6]),(0,[z0,z1,z2,z3,z159,z5,z6]),(0,[z160,z0,z1,z2,z3,z5,z6]),(0,[z51,z0,z2,z12,z3,z5,z6]),(0,[z19,z0,z22,z1,z3,z5,z6]),(0,[z0,z1,z3,z35,z5,z161,z6])],[(0,[z76,z0,z2,z3,z5,z162,z6]),(0,[z91,z71,z1,z2,z3,z5,z6]),(0,[z1,z55,z2,z44,z3,z5,z6]),(0,[z40,z0,z1,z2,z3,z5,z6]),(0,[z0,z52,z1,z2,z3,z5,z6]),(0,[z0,z2,z13,z3,z163,z5,z6])],[(0,[z164,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z165]),(0,[z0,z1,z166,z2,z3,z5,z6]),(1,[z51,z19,z0,z3,z5,z6]),(1,[z0,z1,z2,z5,z167,z6]),(0,[z0,z1,z2,z3,z5,z168,z6]),(0,[z169,z0,z1,z2,z3,z5,z6])],[(0,[z0,z170,z1,z2,z3,z5,z6]),(0,[z51,z0,z2,z3,z5,z137,z6]),(0,[z0,z1,z171,z2,z3,z5,z6]),(0,[z0,z55,z172,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z14,z5,z6])],[(1,[z1,z125,z44,z3,z5,z6]),(0,[z0,z1,z2,z173,z3,z5,z6]),(0,[z0,z1,z2,z30,z3,z5,z70])],[(0,[z115,z1,z2,z44,z3,z5,z6]),(1,[z0,z1,z72,z3,z5,z6]),(0,[z51,z0,z2,z3,z35,z5,z6]),(0,[z51,z0,z1,z2,z53,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z174]),(0,[z0,z1,z2,z175,z3,z5,z6])],[(0,[z41,z1,z2,z3,z5,z176,z6]),(0,[z48,z1,z177,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z178])],[(0,[z179,z1,z180,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z3,z5,z6]),(0,[z0,z181,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z182]),(0,[z183,z0,z1,z2,z3,z5,z162])],[(0,[z71,z0,z1,z2,z3,z16,z6]),(0,[z0,z2,z184,z13,z3,z5,z6])]],
   [[(0,[z51,z71,z0,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z67,z6]),(0,[z51,z0,z15,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z82,z5,z6])],[(0,[z0,z1,z2,z3,z5,z185,z6]),(0,[z0,z156,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z162,z6])],[(0,[z186,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z187]),(0,[z0,z1,z136,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z188,z5,z6])],[(0,[z48,z1,z55,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z8,z38,z6]),(1,[z0,z1,z3,z5,z189,z6])],[(0,[z51,z1,z2,z44,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z190])],[(0,[z191,z48,z1,z2,z3,z5,z6]),(1,[z19,z1,z44,z3,z5,z6]),(1,[z146,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z192,z6])],[(0,[z193,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z5,z64,z6]),(1,[z194,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z195])],[(0,[z0,z1,z2,z196,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z197,z6]),(0,[z1,z55,z198,z2,z3,z5,z6]),(0,[z0,z199,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z200,z3,z5,z6]),(0,[z48,z1,z2,z3,z60,z5,z6]),(0,[z0,z2,z201,z13,z3,z5,z6]),(0,[z0,z22,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z202,z3,z5,z6]),(0,[z0,z1,z46,z3,z5,z137,z6])],[(0,[z203,z0,z1,z2,z3,z5,z6]),(0,[z19,z0,z2,z13,z3,z5,z6]),(0,[z0,z2,z13,z3,z5,z6,z75])],[(0,[z204,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z46,z3,z35,z5,z6])],[(0,[z21,z0,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z205,z5,z6]),(0,[z0,z1,z2,z206,z3,z5,z6])],[(0,[z71,z0,z156,z2,z3,z5,z6]),(0,[z51,z0,z2,z3,z3,z5,z6]),(0,[z19,z0,z1,z55,z3,z5,z6])],[(0,[z0,z1,z3,z59,z35,z5,z6]),(0,[z0,z1,z207,z2,z3,z5,z6]),(0,[z208,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z73,z3,z209,z6])],[(0,[z51,z0,z2,z3,z82,z5,z6]),(0,[z115,z19,z0,z1,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z210,z6]),(0,[z0,z1,z2,z3,z211,z5,z6]),(0,[z51,z0,z2,z3,z5,z162,z6]),(0,[z0,z1,z2,z3,z5,z6,z212])]],
   [[(0,[z76,z1,z2,z3,z213,z5,z6]),(0,[z48,z1,z2,z3,z26,z5,z6]),(1,[z0,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z214,z6]),(0,[z215,z0,z2,z13,z3,z5,z6]),(1,[z169,z1,z2,z3,z5,z6])],[(0,[z91,z179,z1,z2,z3,z5,z6])],[(0,[z39,z0,z1,z2,z3,z5,z62]),(0,[z183,z0,z42,z2,z3,z5,z6]),(0,[z0,z1,z2,z216,z5,z6,z75])],[(0,[z48,z1,z46,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z209,z5,z6]),(0,[z0,z22,z1,z2,z3,z82,z6])],[(0,[z76,z0,z1,z3,z35,z5,z6]),(0,[z217,z0,z1,z2,z3,z5,z6]),(0,[z40,z1,z2,z44,z3,z5,z6]),(0,[z0,z218,z1,z2,z3,z5,z6]),(0,[z219,z19,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z150,z6,z65])],[(0,[z0,z220,z1,z2,z3,z5,z6])],[(0,[z91,z1,z143,z2,z3,z5,z6]),(0,[z51,z19,z0,z1,z3,z5,z6]),(1,[z19,z0,z1,z3,z16,z6]),(0,[z1,z2,z3,z209,z5,z221,z6])],[(1,[z0,z49,z23,z3,z5,z6]),(0,[z0,z1,z222,z2,z3,z5,z6]),(0,[z0,z1,z2,z30,z24,z5,z6]),(1,[z0,z223,z2,z3,z5,z6])],[(0,[z224,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z225,z6]),(0,[z1,z2,z44,z3,z213,z5,z6]),(0,[z51,z0,z2,z3,z5,z45,z6])],[(0,[z226,z0,z1,z2,z3,z5,z6]),(0,[z51,z179,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z227,z62])],[(0,[z19,z0,z49,z1,z3,z5,z6])],[(0,[z48,z1,z2,z3,z53,z5,z6]),(0,[z1,z2,z30,z44,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z228]),(0,[z0,z1,z2,z229,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z230,z6]),(0,[z231,z1,z2,z3,z5,z6,z75]),(0,[z0,z1,z2,z232,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z233]),(0,[z0,z1,z3,z5,z234,z92,z6]),(0,[z0,z1,z2,z3,z5,z235,z6]),(0,[z0,z1,z2,z3,z236,z5,z6]),(0,[z0,z1,z2,z3,z5,z237,z6]),(0,[z1,z2,z3,z5,z6,z238,z65])],[]],
   [[(0,[z48,z48,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z16,z5,z6])],[(1,[z0,z239,z2,z3,z5,z6]),(0,[z0,z240,z1,z2,z3,z5,z6]),(0,[z241,z1,z2,z3,z82,z5,z6])],[(0,[z1,z2,z44,z13,z3,z5,z6]),(0,[z0,z223,z2,z3,z16,z5,z6])],[(0,[z115,z0,z1,z2,z3,z5,z6]),(0,[z48,z1,z2,z23,z3,z5,z6]),(1,[z0,z242,z2,z3,z5,z6]),(0,[z145,z0,z2,z13,z3,z5,z6]),(0,[z0,z1,z73,z3,z35,z5,z6]),(0,[z115,z0,z1,z3,z35,z5,z6]),(1,[z1,z2,z3,z5,z6,z212])],[(0,[z0,z243,z1,z2,z3,z5,z6]),(0,[z244,z0,z1,z3,z5,z92,z6]),(0,[z19,z0,z1,z2,z3,z16,z6])],[(0,[z0,z1,z2,z3,z245,z5,z6]),(0,[z0,z1,z2,z3,z5,z246,z6]),(0,[z0,z1,z2,z3,z247,z5,z6])],[(0,[z0,z1,z2,z94,z3,z5,z6])],[(0,[z0,z41,z2,z3,z82,z5,z6]),(1,[z51,z0,z2,z13,z5,z6]),(0,[z0,z248,z1,z2,z3,z5,z6]),(0,[z0,z1,z111,z2,z3,z14,z6]),(0,[z36,z0,z1,z2,z3,z209,z6])],[(0,[z91,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z249,z3,z5]),(0,[z19,z0,z1,z3,z5,z250,z6])],[(0,[z219,z0,z1,z2,z3,z5,z6]),(0,[z0,z66,z1,z2,z3,z5,z6]),(1,[z0,z2,z3,z5,z6,z227]),(0,[z0,z1,z3,z5,z6,z165,z62]),(0,[z0,z1,z2,z251,z3,z5,z6]),(0,[z0,z1,z2,z252,z3,z5,z6])],[(0,[z69,z0,z1,z2,z59,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z253]),(0,[z0,z1,z2,z254,z3,z5,z6])],[(0,[z179,z0,z255,z2,z3,z5,z6]),(1,[z0,z1,z2,z256,z5,z6]),(0,[z51,z0,z1,z2,z3,z5,z6]),(1,[z1,z222,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z195,z154])],[(0,[z179,z0,z243,z2,z3,z5,z6]),(0,[z48,z1,z111,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z5,z38,z6]),(0,[z0,z1,z257,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z258,z65])],[(0,[z39,z114,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z259,z5,z6])],[(1,[z0,z52,z2,z13,z5,z6])],[(0,[z0,z1,z2,z260,z3,z5,z6]),(0,[z0,z1,z261,z2,z3,z5,z6]),(0,[z0,z1,z262,z3,z35,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z263]),(0,[z0,z1,z2,z3,z264,z5,z6])]],
   [[(0,[z1,z46,z2,z44,z3,z5,z6]),(0,[z1,z2,z265,z44,z3,z5,z6]),(0,[z19,z0,z1,z42,z3,z5,z6]),(0,[z0,z1,z2,z12,z3,z14,z6])],[(0,[z0,z1,z2,z24,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z266]),(0,[z0,z1,z2,z3,z5,z267,z6]),(0,[z0,z105,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z268,z5,z6])],[(0,[z269,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z3,z80,z5,z6]),(0,[z0,z52,z1,z2,z5,z70,z6]),(0,[z0,z2,z13,z3,z209,z5,z6]),(0,[z0,z1,z2,z3,z270,z5,z6])],[(0,[z0,z1,z2,z3,z271,z5,z6]),(0,[z272,z0,z1,z2,z3,z5,z6]),(0,[z273,z1,z2,z3,z53,z5,z6]),(0,[z0,z1,z2,z3,z274,z5,z6]),(0,[z0,z83,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z35,z5,z137,z6]),(1,[z275,z1,z2,z3,z5,z6])],[(0,[z48,z1,z2,z12,z3,z5,z6]),(0,[z0,z105,z1,z55,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z276,z6]),(0,[z148,z0,z1,z3,z35,z5,z6])],[(0,[z41,z1,z2,z3,z5,z92,z6]),(0,[z0,z1,z3,z35,z35,z5,z6]),(1,[z0,z2,z3,z5,z6,z277])],[(0,[z0,z2,z3,z278,z59,z5,z6]),(0,[z0,z1,z2,z61,z3,z5,z6]),(1,[z19,z0,z13,z3,z5,z6]),(0,[z279,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z30,z3,z5,z6]),(0,[z169,z1,z2,z3,z5,z6,z154])],[(0,[z48,z1,z2,z3,z5,z137,z6]),(0,[z0,z2,z13,z3,z213,z5,z6]),(1,[z36,z19,z0,z1,z3,z6]),(0,[z0,z1,z111,z2,z73,z3,z6])],[(0,[z91,z0,z1,z3,z60,z5,z6]),(1,[z69,z1,z2,z44,z5,z6]),(0,[z0,z1,z2,z280,z3,z5,z6]),(1,[z1,z2,z3,z5,z246,z6]),(0,[z0,z1,z2,z3,z281,z5,z6])],[(0,[z48,z1,z2,z3,z35,z5,z6]),(0,[z282,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z283,z2,z3,z5,z6]),(0,[z284,z19,z0,z1,z3,z5,z6]),(0,[z285,z0,z1,z2,z3,z5,z6])],[(1,[z48,z1,z2,z59,z5,z6]),(0,[z40,z0,z1,z3,z35,z5,z6]),(0,[z0,z52,z1,z3,z35,z5,z6]),(0,[z36,z19,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z286,z5,z6])],[(0,[z287,z0,z1,z2,z3,z5,z6]),(0,[z1,z143,z2,z3,z5,z6,z62]),(0,[z288,z0,z2,z3,z5,z6,z62])],[(0,[z0,z1,z2,z3,z5,z289,z38])],[(0,[z290,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z291,z6]),(0,[z0,z292,z1,z2,z3,z5,z6]),(1,[z0,z1,z293,z3,z5,z6])],[(0,[z203,z105,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z294,z3,z5,z6])]],
   [[(0,[z76,z114,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z256,z3,z5,z6]),(0,[z0,z1,z2,z295,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z296,z6]),(0,[z0,z1,z2,z3,z297,z5,z6]),(0,[z0,z2,z13,z13,z3,z5,z6]),(0,[z19,z0,z1,z3,z5,z6,z75])],[],[(0,[z0,z41,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z298,z5,z6]),(0,[z91,z1,z2,z44,z3,z5,z6]),(0,[z48,z52,z1,z2,z3,z5,z6]),(0,[z299,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z300,z6])],[(0,[z183,z21,z0,z2,z3,z5,z6]),(0,[z0,z2,z144,z13,z3,z5,z6])],[(0,[z0,z1,z180,z2,z3,z5,z6]),(1,[z71,z1,z2,z3,z213,z6]),(1,[z241,z1,z2,z3,z5,z6])],[(0,[z0,z301,z1,z2,z3,z5,z6]),(0,[z51,z0,z2,z3,z5,z70,z6]),(0,[z0,z1,z2,z3,z5,z289,z6])],[(0,[z0,z1,z302,z2,z3,z5,z6]),(0,[z48,z0,z2,z13,z3,z5,z6]),(0,[z303,z0,z1,z2,z3,z5,z6]),(0,[z0,z49,z22,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z304,z6]),(0,[z0,z1,z2,z3,z5,z305,z6]),(0,[z0,z1,z306,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z307,z6]),(0,[z0,z116,z1,z2,z3,z5,z6])],[(0,[z1,z2,z12,z44,z3,z5,z6]),(0,[z0,z2,z13,z3,z5,z6,z62]),(0,[z0,z1,z2,z3,z308,z5,z6]),(0,[z0,z1,z3,z35,z5,z162,z6])],[(0,[z0,z1,z2,z309,z3,z5,z6]),(0,[z48,z1,z2,z3,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z310,z6])],[(0,[z1,z143,z2,z44,z3,z5,z6]),(0,[z51,z133,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z184,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z311,z6]),(0,[z0,z22,z1,z3,z35,z5,z6]),(0,[z19,z0,z93,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z312,z6])],[(0,[z21,z0,z41,z2,z3,z5,z6]),(0,[z48,z1,z2,z3,z82,z5,z6]),(0,[z1,z2,z3,z5,z92,z6,z62]),(0,[z0,z2,z13,z3,z5,z38,z6]),(0,[z19,z0,z1,z73,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z313,z6]),(0,[z0,z314,z2,z3,z209,z5,z6])],[(0,[z315,z0,z1,z2,z3,z5,z6]),(0,[z48,z1,z2,z3,z5,z162,z6]),(0,[z0,z1,z2,z316,z3,z5,z6]),(0,[z0,z49,z2,z13,z3,z5,z6]),(0,[z145,z0,z1,z2,z3,z5,z137]),(0,[z0,z1,z46,z2,z3,z5,z65])],[(0,[z0,z1,z317,z2,z3,z5,z6]),(0,[z19,z0,z1,z44,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z318])],[(0,[z0,z93,z143,z2,z3,z5,z6]),(0,[z51,z0,z2,z3,z5,z6,z182]),(0,[z0,z1,z2,z3,z5,z319,z6]),(0,[z284,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z320,z51,z0,z2,z3,z5,z6]),(0,[z0,z1,z321,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z45,z6,z75]),(0,[z0,z1,z2,z322,z3,z5,z6]),(0,[z231,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z323,z3,z5,z6])],[(0,[z324,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z59,z5,z6]),(0,[z0,z1,z2,z108,z3,z5,z6])],[(0,[z325,z0,z1,z2,z3,z5,z6]),(0,[z22,z1,z2,z44,z3,z5,z6]),(0,[z0,z326,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z35,z5,z45,z6]),(0,[z0,z1,z2,z327,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z277,z25])],[(0,[z0,z328,z2,z3,z5,z38,z6])],[(0,[z51,z0,z180,z2,z3,z5,z6]),(0,[z48,z22,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z329,z5,z6]),(0,[z0,z330,z1,z2,z3,z5,z6])],[(0,[z1,z2,z331,z44,z3,z5,z6]),(0,[z1,z2,z332,z44,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z92,z6]),(0,[z0,z1,z2,z333,z3,z5,z6]),(0,[z0,z334,z1,z3,z5,z6,z75]),(1,[z335,z0,z1,z3,z5,z6])],[(0,[z48,z1,z2,z3,z5,z45,z6]),(1,[z0,z2,z3,z278,z5,z6]),(0,[z336,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z111,z2,z3,z35,z6])],[(0,[z0,z1,z2,z3,z5,z337,z6]),(1,[z0,z1,z46,z3,z5,z137])],[(0,[z0,z180,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z338,z6])],[(0,[z91,z0,z1,z180,z3,z5,z6]),(0,[z0,z105,z1,z42,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z212,z154]),(0,[z0,z1,z2,z3,z339,z5,z6])],[(0,[z1,z2,z44,z3,z5,z6,z154]),(0,[z340,z51,z0,z2,z3,z5,z6])],[(0,[z48,z1,z2,z3,z5,z210,z6]),(0,[z1,z2,z44,z3,z5,z6,z65])],[(0,[z0,z242,z1,z2,z3,z5,z6]),(0,[z0,z1,z341,z2,z3,z5,z6]),(1,[z0,z13,z3,z138,z5,z6])],[(0,[z51,z0,z2,z3,z5,z319,z6]),(1,[z0,z13,z3,z35,z5,z6])],[(0,[z342,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z343,z6])],[(0,[z19,z69,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z176,z6]),(0,[z19,z0,z1,z144,z3,z5,z6])]],
   [[(0,[z0,z344,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z213,z35,z5,z6])],[(0,[z114,z0,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z345,z3,z5,z6])],[(0,[z40,z76,z1,z2,z3,z5,z6]),(0,[z51,z91,z0,z2,z3,z5,z6]),(0,[z71,z0,z1,z2,z3,z92,z6])],[(0,[z179,z0,z1,z134,z3,z5,z6]),(0,[z48,z69,z1,z2,z3,z5,z6]),(0,[z51,z0,z2,z333,z3,z5,z6]),(0,[z36,z0,z1,z111,z2,z3,z6]),(0,[z0,z1,z2,z30,z3,z16,z5])],[(0,[z69,z0,z66,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z346,z5,z6]),(0,[z0,z1,z2,z347,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z221,z6]),(0,[z0,z1,z2,z3,z5,z6,z348])],[(0,[z349,z0,z1,z2,z3,z5,z6]),(0,[z350,z0,z1,z2,z3,z5,z6]),(1,[z244,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z351,z5,z6]),(0,[z352,z19,z0,z1,z3,z5,z6]),(1,[z0,z127,z3,z35,z5,z6]),(1,[z0,z127,z2,z3,z5,z6])],[(0,[z0,z1,z44,z3,z35,z5,z6]),(0,[z0,z353,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z354,z6]),(0,[z0,z1,z2,z3,z5,z6,z355]),(0,[z51,z0,z1,z2,z5,z70,z6]),(1,[z0,z1,z2,z73,z209,z6])],[(0,[z39,z48,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z356,z5,z6]),(0,[z0,z1,z139,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z357,z6]),(0,[z0,z1,z3,z358,z35,z5,z6]),(0,[z0,z1,z2,z3,z359,z5,z6])],[(0,[z91,z0,z1,z3,z5,z137,z6]),(0,[z0,z1,z2,z3,z360,z5,z6])],[(0,[z0,z1,z2,z265,z3,z5,z6])],[(0,[z91,z0,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z361,z3,z5,z6]),(1,[z218,z1,z2,z3,z5,z6]),(0,[z19,z0,z248,z1,z3,z5,z6]),(0,[z0,z1,z362,z2,z3,z5,z6])],[(0,[z104,z1,z2,z44,z3,z5,z6]),(0,[z19,z0,z1,z3,z209,z5,z6])],[(0,[z51,z0,z2,z3,z5,z176,z6]),(0,[z0,z1,z3,z35,z5,z246,z6]),(0,[z0,z2,z3,z35,z5,z237,z6])],[(0,[z21,z1,z2,z3,z5,z176,z6]),(0,[z1,z143,z2,z3,z213,z5,z6]),(0,[z51,z0,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z12,z3,z5,z154])],[(0,[z0,z1,z2,z3,z363,z5,z6]),(0,[z71,z41,z1,z2,z3,z5,z6]),(0,[z105,z1,z2,z44,z3,z5,z6]),(1,[z0,z1,z364,z3,z5,z6]),(0,[z36,z0,z1,z2,z73,z5,z6]),(0,[z0,z1,z2,z3,z5,z189,z6])]],
   [[(0,[z43,z48,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z365,z5,z6]),(0,[z0,z1,z54,z2,z60,z5,z6]),(1,[z0,z1,z89,z3,z5,z6])],[(0,[z71,z1,z180,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z213,z5,z6]),(0,[z1,z2,z3,z5,z176,z6,z62]),(0,[z0,z1,z2,z3,z5,z366,z6])],[(0,[z0,z1,z367,z2,z3,z5,z6]),(0,[z368,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z30,z5,z70,z6])],[(0,[z71,z0,z369,z2,z3,z5,z6])],[(0,[z41,z1,z143,z2,z3,z5,z6]),(0,[z0,z49,z1,z42,z3,z5,z6])],[(0,[z0,z1,z2,z3,z370,z5,z6]),(0,[z0,z1,z3,z5,z6,z371,z25])],[(0,[z0,z1,z2,z3,z5,z372,z6]),(0,[z0,z15,z2,z3,z5,z162,z6]),(0,[z36,z0,z1,z2,z24,z5,z6]),(0,[z373,z1,z2,z3,z5,z70,z6])],[(0,[z0,z1,z2,z5,z167,z6,z75])],[(1,[z76,z41,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z20,z5,z6]),(1,[z1,z2,z3,z5,z221,z6])],[(0,[z374,z0,z1,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z5,z6,z25]),(1,[z19,z0,z1,z3,z92,z6]),(1,[z0,z1,z139,z3,z5,z6]),(0,[z145,z0,z1,z144,z3,z5,z6]),(0,[z0,z375,z1,z2,z3,z5,z6])],[(1,[z1,z44,z3,z35,z5,z6]),(0,[z352,z0,z1,z2,z3,z5,z6]),(0,[z0,z2,z13,z3,z5,z6,z154])],[(0,[z51,z40,z0,z2,z3,z5,z6]),(0,[z0,z2,z13,z3,z5,z6,z65]),(0,[z19,z0,z1,z13,z3,z5,z6])],[(0,[z79,z48,z1,z2,z3,z5,z6]),(1,[z19,z0,z1,z3,z250,z6])],[(0,[z0,z1,z376,z2,z3,z5,z6]),(1,[z231,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z289])],[(0,[z1,z180,z2,z3,z5,z176,z6]),(0,[z0,z377,z1,z2,z3,z5,z6]),(1,[z0,z1,z57,z3,z5,z6])],[(0,[z0,z15,z2,z3,z5,z45,z6]),(0,[z0,z1,z2,z378,z3,z5,z6]),(0,[z0,z1,z2,z379,z3,z5,z6])]],
   [[(0,[z19,z0,z41,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z137,z6,z65])],[(0,[z380,z0,z1,z2,z3,z5,z6]),(1,[z1,z3,z35,z5,z246,z6]),(0,[z0,z1,z3,z35,z5,z70,z6])],[(0,[z40,z0,z1,z2,z3,z14,z6]),(0,[z19,z0,z1,z3,z5,z6,z62]),(0,[z51,z0,z2,z24,z3,z5,z6]),(0,[z381,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z382,z5,z6]),(0,[z0,z1,z2,z3,z5,z383,z6])],[(0,[z21,z71,z1,z2,z3,z5,z6]),(0,[z48,z155,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z82,z384,z5,z6])],[(0,[z48,z1,z2,z3,z5,z70,z6]),(0,[z19,z0,z1,z3,z5,z38,z6]),(0,[z0,z385,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z386]),(1,[z0,z1,z2,z3,z150,z6]),(0,[z0,z1,z9,z2,z3,z5,z6])],[(0,[z0,z41,z1,z3,z35,z5,z6]),(1,[z0,z255,z2,z3,z5,z6]),(0,[z19,z0,z1,z2,z3,z92,z6]),(1,[z0,z1,z2,z3,z387,z6])],[(1,[z0,z243,z2,z3,z5,z6]),(0,[z51,z0,z2,z30,z3,z5,z6])],[(0,[z0,z1,z180,z3,z35,z5,z6])],[(0,[z76,z0,z143,z2,z3,z5,z6]),(1,[z48,z19,z1,z3,z5,z6]),(0,[z19,z0,z1,z2,z3,z250,z6])],[(0,[z0,z1,z2,z3,z5,z6,z388]),(0,[z0,z2,z389,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z390,z6,z75]),(0,[z145,z0,z1,z3,z5,z6,z65])],[(0,[z0,z391,z2,z3,z213,z5,z6]),(0,[z0,z1,z392,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z393,z5,z6]),(0,[z19,z0,z1,z3,z5,z6,z394]),(0,[z0,z1,z30,z3,z35,z5,z6]),(1,[z0,z2,z3,z5,z395,z6])],[(0,[z71,z0,z1,z2,z3,z213,z6])],[(0,[z0,z49,z41,z2,z3,z5,z6]),(0,[z179,z0,z1,z180,z3,z5,z6]),(0,[z1,z2,z23,z44,z3,z5,z6]),(0,[z0,z1,z125,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z396,z5,z6]),(0,[z0,z1,z2,z397,z3,z5,z6]),(0,[z0,z1,z2,z5,z398,z6,z154])],[(0,[z39,z0,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z399]),(0,[z0,z1,z2,z3,z5,z400,z6]),(1,[z0,z1,z55,z144,z5,z6])]],
   [[(0,[z48,z41,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z401,z5,z6]),(0,[z320,z0,z1,z2,z3,z5,z6]),(0,[z183,z51,z0,z2,z3,z5,z6])],[(0,[z0,z143,z2,z3,z82,z5,z6]),(0,[z91,z76,z1,z2,z3,z5,z6]),(0,[z402,z0,z1,z2,z3,z5,z6]),(0,[z0,z15,z1,z2,z3,z5,z6]),(0,[z0,z22,z1,z2,z3,z14,z6]),(0,[z0,z1,z54,z2,z24,z5,z6])],[(0,[z0,z1,z143,z2,z3,z5,z6]),(0,[z0,z49,z1,z55,z3,z5,z6]),(0,[z0,z1,z2,z249,z3,z60,z5]),(0,[z19,z0,z1,z3,z5,z5,z6]),(0,[z0,z1,z2,z3,z16,z5,z6])],[(0,[z0,z1,z2,z3,z403,z5,z6])],[(0,[z0,z1,z2,z3,z404,z6,z75])],[(0,[z0,z1,z2,z3,z5,z405,z6]),(1,[z40,z1,z2,z3,z92,z6]),(0,[z0,z2,z3,z82,z5,z162,z6]),(0,[z157,z0,z1,z2,z3,z60,z6]),(0,[z36,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z406,z3,z5,z6]),(0,[z19,z407,z0,z1,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z408]),(0,[z36,z51,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z34,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z409]),(0,[z0,z2,z13,z3,z5,z6,z25]),(0,[z122,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z410,z2,z3,z5,z6])],[(0,[z51,z76,z0,z2,z3,z5,z6]),(0,[z0,z139,z2,z13,z3,z5,z6]),(1,[z0,z172,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z411,z5,z6]),(0,[z340,z0,z1,z2,z3,z5,z6]),(1,[z51,z0,z2,z24,z5,z6]),(0,[z0,z1,z2,z3,z5,z250,z6]),(0,[z0,z412,z1,z2,z3,z5,z6])],[(0,[z0,z413,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z414,z3,z5,z6])],[(0,[z76,z0,z22,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z415,z6]),(0,[z0,z15,z1,z2,z3,z82,z6])],[(0,[z416,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z417,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z80,z5,z6]),(0,[z0,z1,z2,z418,z3,z5,z6]),(1,[z0,z369,z2,z3,z5,z6]),(0,[z51,z114,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z82,z5,z45,z6]),(1,[z0,z1,z171,z3,z5,z6]),(0,[z0,z419,z1,z2,z3,z5,z6]),(0,[z0,z1,z24,z152,z3,z5,z6]),(0,[z0,z1,z89,z24,z3,z5,z6])]],
   [[(0,[z179,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z420,z5,z6]),(0,[z0,z22,z2,z3,z5,z6,z75]),(0,[z0,z1,z2,z24,z3,z16,z5])],[(0,[z0,z1,z2,z3,z5,z6,z6]),(0,[z0,z105,z42,z2,z3,z5,z6]),(0,[z0,z1,z111,z2,z3,z45,z6])],[(0,[z21,z1,z143,z2,z3,z5,z6]),(0,[z48,z21,z1,z2,z3,z5,z6]),(0,[z41,z1,z2,z44,z3,z5,z6]),(0,[z179,z0,z1,z2,z3,z421,z6]),(0,[z51,z0,z2,z3,z59,z5,z6]),(1,[z0,z334,z1,z3,z5,z6])],[(0,[z0,z1,z2,z422,z3,z5,z6]),(0,[z0,z1,z2,z152,z3,z5,z6])],[(1,[z19,z0,z1,z3,z213,z6]),(0,[z0,z1,z3,z351,z35,z5,z6])],[(0,[z0,z1,z2,z3,z5,z423,z6]),(1,[z0,z1,z2,z3,z159,z6]),(1,[z0,z1,z54,z60,z5,z6])],[(0,[z51,z0,z2,z3,z5,z92,z6]),(0,[z424,z0,z1,z2,z3,z5,z6]),(0,[z425,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z426,z5,z6,z154])],[(0,[z21,z1,z2,z3,z5,z92,z6]),(0,[z0,z1,z427,z2,z3,z5,z6]),(0,[z0,z1,z3,z35,z5,z176,z6]),(0,[z183,z0,z15,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z428,z5,z6])],[(0,[z69,z0,z2,z13,z3,z5,z6]),(0,[z39,z0,z123,z2,z3,z5,z6]),(0,[z51,z0,z2,z3,z5,z337,z6]),(0,[z0,z153,z1,z2,z3,z5,z6])],[(1,[z51,z48,z2,z3,z5,z6]),(0,[z51,z0,z2,z3,z5,z250,z6]),(0,[z0,z1,z3,z35,z5,z237,z6]),(1,[z0,z1,z2,z94,z3,z5])],[(0,[z0,z93,z2,z13,z3,z5,z6]),(0,[z0,z2,z3,z209,z5,z395,z6])],[(0,[z48,z1,z2,z3,z5,z176,z6]),(0,[z183,z1,z2,z44,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z429]),(0,[z0,z1,z2,z3,z358,z5,z6]),(0,[z0,z1,z73,z3,z270,z5,z6])],[],[(0,[z48,z1,z2,z3,z5,z6,z233]),(0,[z1,z2,z44,z3,z60,z5,z6]),(0,[z430,z0,z1,z2,z3,z5,z6])],[(1,[z91,z1,z134,z3,z5,z6]),(0,[z91,z1,z2,z134,z3,z5,z6]),(0,[z0,z431,z1,z2,z3,z5,z6]),(0,[z0,z2,z132,z13,z3,z5,z6]),(0,[z0,z2,z24,z13,z3,z5,z6]),(0,[z145,z0,z1,z2,z24,z3,z5]),(0,[z0,z1,z2,z3,z5,z398,z6])],[(1,[z299,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z432,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z433]),(0,[z0,z1,z434,z2,z3,z5,z6])]],
   [[(0,[z19,z0,z1,z435,z3,z5,z6]),(0,[z0,z1,z2,z3,z14,z5,z6]),(1,[z0,z1,z2,z3,z16,z154])],[(0,[z179,z0,z1,z3,z60,z5,z6]),(0,[z0,z1,z2,z73,z3,z38,z6]),(0,[z0,z1,z2,z436,z3,z5,z6])],[(0,[z36,z1,z2,z44,z3,z5,z6]),(0,[z19,z0,z1,z2,z3,z213,z6]),(0,[z0,z1,z54,z2,z3,z5,z6])],[(0,[z0,z1,z437,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z5,z6,z154]),(0,[z0,z1,z2,z3,z16,z6,z154])],[(0,[z0,z1,z2,z3,z384,z5,z6]),(0,[z438,z19,z0,z1,z3,z5,z6]),(0,[z19,z0,z1,z3,z5,z6,z65]),(1,[z0,z2,z3,z5,z6,z258]),(1,[z0,z1,z3,z5,z6,z371]),(0,[z0,z1,z2,z3,z268,z6,z25])],[(0,[z439,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z440,z3,z5,z6]),(0,[z183,z0,z2,z3,z82,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z75])],[(0,[z0,z1,z2,z441,z3,z5,z6])],[(0,[z0,z1,z2,z442,z3,z5,z6]),(0,[z1,z180,z2,z3,z5,z92,z6])],[(0,[z19,z0,z1,z134,z3,z5,z6]),(0,[z0,z1,z443,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z167,z6])],[(1,[z48,z2,z13,z3,z5,z6]),(0,[z69,z0,z239,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z5,z6,z50]),(1,[z39,z1,z2,z3,z5,z62]),(0,[z444,z0,z1,z2,z3,z5,z6])],[(0,[z114,z1,z2,z3,z5,z92,z6]),(0,[z0,z1,z12,z3,z35,z5,z6]),(0,[z445,z0,z1,z2,z3,z5,z6]),(0,[z194,z1,z2,z3,z209,z5,z6])],[(0,[z446,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z447]),(0,[z299,z0,z2,z3,z59,z5,z6]),(0,[z448,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z449,z2,z3,z5,z6])],[(0,[z179,z1,z2,z44,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z450,z6])],[(0,[z0,z1,z2,z3,z5,z6,z451]),(0,[z183,z19,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z452,z5,z6])],[(0,[z51,z0,z2,z3,z14,z5,z6]),(1,[z0,z1,z2,z3,z404,z6])],[(0,[z0,z1,z3,z82,z35,z5,z6]),(0,[z0,z1,z2,z73,z3,z5,z6])]],
   [[(0,[z48,z1,z2,z24,z3,z5,z6]),(0,[z1,z2,z44,z3,z53,z5,z6]),(0,[z0,z1,z453,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z454,z5,z6]),(0,[z0,z1,z3,z14,z35,z5,z6])],[(0,[z1,z42,z2,z44,z3,z5,z6])],[(0,[z0,z93,z1,z2,z3,z5,z162])],[(0,[z51,z0,z2,z3,z5,z6,z75]),(0,[z0,z1,z54,z3,z60,z5,z6]),(0,[z0,z1,z3,z60,z5,z6,z65]),(0,[z0,z1,z2,z455,z3,z5,z6]),(0,[z194,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z123,z2,z3,z5,z6]),(0,[z114,z1,z2,z3,z5,z176,z6]),(0,[z52,z1,z222,z2,z3,z5,z6]),(0,[z36,z19,z0,z1,z3,z5,z6]),(0,[z0,z1,z57,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z64,z6])],[(0,[z48,z1,z2,z30,z3,z5,z6]),(0,[z0,z42,z2,z3,z5,z162,z6]),(0,[z51,z0,z443,z2,z3,z5,z6]),(1,[z0,z1,z3,z5,z6,z74])],[(0,[z0,z105,z1,z2,z3,z159,z6]),(0,[z0,z1,z2,z3,z5,z6,z456]),(0,[z0,z1,z2,z457,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z458,z6]),(0,[z0,z1,z2,z3,z5,z6,z459]),(0,[z0,z1,z2,z3,z428,z6,z65])],[(0,[z0,z1,z460,z2,z3,z5,z6]),(0,[z0,z22,z1,z2,z3,z45,z6]),(0,[z438,z0,z1,z2,z3,z5,z6])],[],[(0,[z36,z0,z1,z2,z3,z38,z6]),(1,[z0,z461,z2,z3,z5,z6])],[(0,[z115,z48,z1,z2,z3,z5,z6]),(1,[z0,z139,z13,z3,z5,z6]),(0,[z416,z19,z0,z1,z3,z5,z6]),(0,[z0,z1,z111,z2,z3,z16,z6]),(1,[z0,z153,z2,z3,z5,z6])],[(0,[z1,z2,z144,z44,z3,z5,z6]),(0,[z462,z51,z0,z2,z3,z5,z6]),(0,[z51,z0,z2,z73,z3,z5,z6]),(0,[z0,z2,z13,z3,z60,z5,z6]),(0,[z463,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z464,z6]),(0,[z0,z465,z1,z2,z3,z5,z6]),(0,[z145,z51,z0,z2,z3,z5,z6])],[(0,[z0,z42,z2,z3,z5,z45,z6]),(1,[z51,z0,z2,z53,z5,z6]),(0,[z110,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z466,z6])]],
   [[(0,[z0,z1,z198,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z14,z6,z154])],[(0,[z467,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z468,z3,z5,z6]),(0,[z19,z0,z292,z1,z3,z5,z6]),(0,[z0,z469,z1,z2,z3,z5,z6]),(0,[z36,z0,z1,z2,z5,z70,z6])],[(0,[z183,z0,z1,z2,z3,z5,z6]),(0,[z183,z0,z1,z3,z35,z5,z6]),(0,[z19,z0,z1,z3,z5,z6,z25]),(0,[z0,z1,z2,z3,z5,z470,z6])],[(1,[z179,z1,z180,z3,z5,z6])],[(0,[z51,z48,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z471,z3,z5,z6]),(1,[z0,z2,z3,z5,z37,z6]),(0,[z0,z1,z3,z14,z188,z5,z6])],[(0,[z48,z1,z180,z2,z3,z5,z6]),(0,[z0,z15,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z3,z5,z472,z6]),(0,[z0,z1,z2,z12,z3,z16,z6])],[(0,[z0,z1,z143,z3,z35,z5,z6]),(0,[z473,z0,z1,z2,z3,z5,z6])],[],[(0,[z0,z1,z2,z3,z5,z474,z6]),(0,[z0,z1,z475,z2,z3,z5,z6]),(0,[z476,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z477,z5,z6]),(0,[z0,z1,z2,z3,z5,z478,z6]),(0,[z122,z1,z2,z3,z5,z6,z65]),(0,[z0,z1,z2,z5,z70,z6,z25]),(0,[z0,z1,z2,z479,z3,z5,z6])],[(0,[z36,z0,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z480,z3,z5,z6])],[(0,[z1,z481,z2,z44,z3,z5,z6]),(0,[z0,z111,z2,z13,z3,z5,z6]),(1,[z373,z1,z2,z3,z5,z6])],[(0,[z21,z0,z2,z3,z5,z162,z6]),(0,[z0,z2,z3,z213,z5,z423,z6]),(0,[z0,z1,z2,z364,z3,z5,z6])],[(0,[z0,z1,z482,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z390,z5,z6]),(0,[z0,z1,z2,z3,z14,z16,z5])],[(0,[z48,z1,z317,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z5,z137,z6]),(0,[z0,z1,z2,z3,z5,z483,z6]),(0,[z0,z1,z484,z2,z3,z5,z6])],[(0,[z58,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z485,z3,z5,z6]),(0,[z0,z1,z55,z144,z3,z5,z6]),(1,[z486,z1,z2,z3,z5,z6])],[(0,[z1,z2,z44,z3,z35,z5,z6]),(0,[z0,z42,z2,z23,z3,z5,z6]),(0,[z0,z1,z2,z3,z487,z5,z6]),(1,[z0,z1,z2,z397,z5,z6]),(0,[z0,z1,z2,z3,z209,z5,z6])]],
   [[(0,[z48,z1,z2,z3,z59,z5,z6]),(0,[z0,z1,z3,z35,z5,z92,z6]),(0,[z58,z51,z0,z2,z3,z5,z6]),(0,[z0,z2,z13,z3,z53,z5,z6]),(1,[z204,z1,z2,z3,z5,z6])],[(0,[z19,z21,z0,z1,z3,z5,z6]),(0,[z179,z0,z1,z3,z5,z137,z6]),(0,[z0,z1,z293,z3,z5,z6,z25])],[(0,[z407,z0,z1,z2,z3,z5,z6]),(1,[z145,z0,z1,z3,z5,z65])],[(0,[z179,z0,z1,z3,z35,z5,z6]),(0,[z488,z0,z1,z2,z3,z5,z6]),(0,[z489,z0,z1,z2,z3,z5,z6])],[(0,[z21,z0,z2,z3,z5,z45,z6]),(0,[z51,z0,z143,z2,z3,z5,z6]),(0,[z0,z1,z2,z490,z3,z5,z6]),(0,[z0,z1,z2,z491,z3,z5,z6]),(0,[z48,z1,z2,z3,z5,z92,z6]),(0,[z0,z1,z2,z3,z213,z5,z6]),(0,[z51,z0,z2,z3,z16,z5,z6]),(1,[z1,z198,z2,z3,z5,z6])],[(0,[z76,z0,z2,z13,z3,z5,z6]),(0,[z39,z0,z242,z2,z3,z5,z6]),(0,[z0,z492,z1,z2,z3,z5,z6]),(0,[z0,z22,z93,z2,z3,z5,z6])],[(0,[z493,z0,z1,z2,z3,z5,z6]),(0,[z183,z0,z1,z2,z3,z5,z75]),(0,[z0,z1,z2,z3,z404,z5,z6]),(0,[z0,z1,z2,z3,z5,z494,z6]),(0,[z0,z1,z2,z3,z5,z495,z6])],[(0,[z290,z48,z1,z2,z3,z5,z6]),(0,[z48,z1,z2,z3,z5,z250,z6]),(0,[z0,z1,z2,z3,z163,z5,z6]),(0,[z0,z1,z496,z2,z3,z5,z6]),(1,[z157,z0,z1,z2,z3,z6]),(1,[z19,z0,z1,z3,z5,z6]),(0,[z145,z0,z1,z2,z30,z3,z5])],[(0,[z0,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z497,z6]),(0,[z0,z1,z498,z2,z3,z5,z6]),(0,[z145,z1,z2,z44,z3,z5,z6]),(0,[z0,z1,z2,z499,z3,z5,z6]),(0,[z0,z500,z1,z2,z3,z5,z6])],[(0,[z145,z0,z1,z46,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z501,z6])],[],[(0,[z71,z1,z2,z44,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z502]),(0,[z0,z1,z54,z2,z5,z70,z6]),(0,[z0,z1,z2,z503,z3,z5,z6]),(0,[z0,z1,z2,z209,z5,z38,z6])],[(0,[z0,z1,z2,z504,z3,z5,z6]),(0,[z0,z1,z2,z13,z3,z5,z6])],[(0,[z1,z2,z44,z3,z3,z5,z6]),(0,[z51,z0,z492,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z55,z3,z5,z6,z65])],[(0,[z1,z2,z44,z3,z82,z5,z6]),(0,[z505,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z506,z5,z6])],[(0,[z0,z1,z2,z507,z3,z5,z6]),(0,[z1,z2,z44,z3,z5,z162,z6]),(0,[z508,z0,z1,z2,z3,z5,z6]),(1,[z19,z0,z1,z3,z82,z6]),(0,[z0,z509,z1,z2,z3,z5,z6])],[(0,[z510,z0,z1,z2,z3,z5,z6]),(0,[z0,z511,z1,z2,z3,z5,z6]),(0,[z0,z1,z54,z3,z5,z137,z6])],[(0,[z0,z2,z134,z13,z3,z5,z6]),(0,[z115,z0,z2,z13,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z62]),(0,[z0,z1,z54,z3,z35,z5,z6]),(0,[z0,z1,z2,z249,z3,z5,z6]),(0,[z19,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z512,z3,z5,z6]),(0,[z0,z513,z1,z2,z3,z5,z6]),(1,[z51,z0,z2,z5,z70,z6]),(0,[z0,z513,z1,z3,z35,z5,z6])],[(0,[z21,z0,z1,z2,z3,z5,z6]),(0,[z145,z0,z105,z1,z3,z5,z6]),(0,[z51,z0,z22,z2,z3,z5,z6]),(0,[z47,z0,z1,z2,z3,z5,z6])],[(0,[z114,z1,z143,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z38,z6])],[(0,[z0,z2,z13,z3,z5,z6,z130]),(0,[z0,z1,z514,z2,z3,z5,z6]),(0,[z275,z1,z2,z3,z16,z5,z6])],[(0,[z0,z1,z2,z5,z126,z6,z62]),(0,[z145,z0,z1,z54,z3,z5,z6]),(0,[z145,z19,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z238])],[(0,[z325,z48,z1,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z5,z45,z6]),(0,[z0,z1,z2,z515,z3,z5,z6]),(0,[z0,z2,z13,z3,z5,z516,z6])],[(1,[z0,z1,z2,z3,z5,z6]),(0,[z48,z1,z2,z3,z14,z5,z6]),(0,[z215,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z517,z5,z6]),(0,[z0,z1,z518,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z519,z6])],[(0,[z0,z1,z520,z2,z3,z5,z6]),(0,[z0,z2,z13,z3,z5,z137,z6]),(0,[z0,z521,z1,z2,z3,z5,z6]),(1,[z0,z2,z3,z5,z237,z6])],[(0,[z522,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z421,z6]),(0,[z523,z0,z1,z2,z3,z5,z6]),(1,[z51,z0,z2,z3,z5,z6]),(1,[z51,z0,z3,z35,z5,z6]),(0,[z0,z2,z13,z3,z138,z5,z6]),(0,[z0,z2,z361,z13,z3,z5,z6])],[(0,[z0,z1,z239,z2,z3,z5,z6]),(0,[z1,z125,z2,z44,z3,z5,z6]),(0,[z0,z1,z23,z3,z35,z5,z6]),(0,[z524,z51,z0,z2,z3,z5,z6]),(0,[z0,z2,z13,z3,z35,z5,z6]),(0,[z19,z0,z1,z3,z5,z525,z6]),(0,[z0,z1,z2,z3,z5,z6,z394]),(0,[z0,z1,z2,z3,z526,z5,z6])]],
   [[(0,[z19,z71,z0,z1,z3,z5,z6]),(0,[z19,z0,z1,z2,z3,z82,z6])],[(0,[z527,z0,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z70,z528,z6])],[(0,[z529,z0,z1,z2,z3,z5,z6]),(0,[z493,z1,z2,z44,z3,z5,z6])],[(0,[z51,z0,z2,z3,z5,z6,z62]),(0,[z51,z0,z54,z2,z3,z5,z6])],[(0,[z0,z1,z2,z44,z3,z5,z6]),(0,[z48,z71,z1,z2,z3,z5,z6]),(0,[z530,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z293,z2,z3,z5,z6])],[(0,[z531,z0,z1,z2,z3,z5,z6]),(1,[z1,z2,z3,z506,z5,z6]),(1,[z0,z1,z2,z532,z3,z5]),(0,[z0,z1,z46,z2,z3,z5,z137])],[(0,[z0,z1,z2,z3,z5,z5,z6]),(0,[z19,z0,z1,z3,z60,z5,z6])],[(0,[z533,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z227])],[(0,[z0,z1,z534,z2,z3,z5,z6]),(0,[z0,z1,z535,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z421,z6]),(0,[z48,z1,z2,z3,z5,z450,z6]),(0,[z51,z0,z93,z2,z3,z5,z6]),(0,[z19,z0,z1,z111,z3,z5,z6])],[(0,[z241,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z390,z6])],[(0,[z93,z1,z2,z44,z3,z5,z6]),(0,[z0,z1,z2,z3,z536,z5,z6])],[(0,[z0,z1,z2,z3,z5,z537,z6]),(0,[z48,z1,z2,z73,z3,z5,z6]),(1,[z1,z2,z3,z384,z5,z6]),(0,[z0,z1,z2,z3,z538,z5,z6]),(0,[z275,z0,z1,z2,z3,z5,z6])],[(0,[z40,z0,z2,z13,z3,z5,z6]),(0,[z0,z52,z2,z13,z3,z5,z6]),(0,[z0,z1,z144,z3,z60,z5,z6])],[],[(0,[z462,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z539,z2,z3,z5,z6]),(1,[z1,z2,z3,z5,z6,z238]),(0,[z0,z461,z2,z3,z5,z70,z6])],[(0,[z1,z2,z44,z3,z5,z100,z6]),(0,[z71,z1,z2,z3,z213,z5,z6]),(0,[z0,z1,z2,z3,z540,z5,z6]),(0,[z0,z2,z13,z3,z3,z5,z6]),(0,[z145,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z541,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z35,z5,z6,z459])],[(0,[z19,z1,z2,z44,z3,z5,z6]),(0,[z0,z2,z13,z3,z82,z5,z6])],[(0,[z0,z1,z2,z3,z542,z5,z6]),(0,[z51,z0,z2,z44,z3,z5,z6]),(1,[z0,z1,z3,z5,z234,z6]),(0,[z543,z0,z1,z2,z3,z5,z6]),(0,[z0,z2,z13,z3,z5,z162,z6]),(0,[z544,z0,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z46,z3,z5,z6])],[(0,[z21,z1,z2,z44,z3,z5,z6]),(0,[z71,z0,z1,z2,z3,z5,z6]),(0,[z71,z0,z1,z3,z35,z5,z6])],[(0,[z48,z0,z1,z2,z24,z5,z6]),(0,[z0,z545,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z546,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z277])],[(0,[z0,z1,z2,z3,z5,z6,z547]),(0,[z0,z1,z2,z144,z3,z5,z6])],[(0,[z0,z54,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z548])],[(0,[z0,z1,z44,z3,z80,z5,z6])],[(0,[z0,z549,z1,z2,z3,z5,z6]),(1,[z1,z2,z44,z3,z5,z6]),(0,[z0,z1,z2,z24,z3,z5,z25])],[(0,[z19,z179,z0,z1,z3,z5,z6]),(0,[z0,z1,z72,z2,z3,z5,z6]),(0,[z103,z0,z1,z3,z35,z5,z6]),(0,[z103,z0,z1,z2,z3,z5,z6])],[(0,[z39,z41,z1,z2,z3,z5,z6]),(0,[z51,z0,z49,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z550,z5,z6]),(0,[z1,z2,z507,z44,z3,z5,z6]),(0,[z0,z2,z13,z3,z5,z45,z6])],[(0,[z39,z1,z180,z2,z3,z5,z6]),(0,[z51,z48,z0,z2,z3,z5,z6]),(0,[z0,z22,z2,z13,z3,z5,z6]),(0,[z0,z15,z1,z2,z3,z14,z6])],[(0,[z48,z179,z1,z2,z3,z5,z6]),(0,[z551,z19,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z552,z6])],[(0,[z0,z1,z2,z553,z3,z5,z6]),(0,[z0,z105,z1,z2,z3,z5,z6]),(0,[z0,z1,z554,z2,z3,z5,z6]),(0,[z0,z1,z2,z30,z3,z5,z25])],[(0,[z0,z41,z2,z3,z5,z6,z75]),(0,[z0,z1,z2,z3,z5,z6,z555]),(0,[z0,z1,z2,z3,z5,z6,z556])]],
   [[(0,[z71,z1,z2,z3,z5,z6,z62]),(0,[z19,z0,z105,z1,z3,z5,z6]),(0,[z0,z1,z557,z2,z3,z5,z6]),(0,[z36,z0,z1,z2,z3,z14,z6]),(0,[z0,z1,z2,z3,z5,z6,z371]),(0,[z0,z1,z2,z558,z3,z5,z6])],[(0,[z48,z15,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z23,z3,z5,z6])],[(0,[z48,z1,z143,z2,z3,z5,z6]),(0,[z374,z48,z1,z2,z3,z5,z6]),(0,[z48,z1,z2,z3,z16,z5,z6]),(0,[z0,z559,z1,z2,z3,z5,z6])],[(1,[z21,z143,z2,z3,z5,z6]),(0,[z1,z180,z2,z44,z3,z5,z6]),(0,[z1,z2,z44,z3,z5,z267,z6]),(0,[z51,z0,z2,z144,z3,z5,z6]),(0,[z19,z0,z1,z54,z3,z5,z6]),(0,[z560,z0,z1,z2,z3,z5,z6]),(0,[z19,z19,z0,z1,z3,z5,z6]),(0,[z560,z0,z1,z3,z35,z5,z6])],[],[],[(0,[z76,z0,z41,z2,z3,z5,z6]),(0,[z19,z0,z1,z180,z3,z5,z6]),(0,[z0,z49,z2,z3,z5,z45,z6]),(0,[z0,z1,z3,z35,z5,z250,z6]),(0,[z0,z1,z2,z3,z5,z6,z154])],[(0,[z48,z19,z1,z2,z3,z5,z6]),(0,[z40,z0,z1,z2,z3,z16,z6]),(0,[z0,z1,z2,z3,z5,z561,z6]),(0,[z0,z1,z2,z3,z5,z6,z65])],[(1,[z0,z1,z2,z5,z126,z6]),(0,[z124,z0,z2,z3,z5,z6,z25])],[(0,[z1,z2,z3,z35,z5,z246,z6])],[(0,[z1,z2,z44,z3,z5,z70,z6]),(0,[z0,z2,z44,z13,z3,z5,z6]),(0,[z204,z22,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z16,z35,z5,z6]),(0,[z562,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z134,z3,z5,z6])],[(0,[z39,z21,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z563,z6]),(1,[z0,z1,z2,z216,z5,z6])],[(0,[z76,z41,z1,z2,z3,z5,z6]),(0,[z564,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z125,z3,z5,z6]),(0,[z0,z1,z2,z565,z3,z5,z6]),(0,[z0,z1,z2,z566,z3,z5,z6])],[(0,[z0,z1,z2,z567,z3,z5,z6]),(0,[z0,z49,z105,z2,z3,z5,z6]),(0,[z0,z1,z54,z2,z144,z5,z6])],[(0,[z76,z1,z180,z2,z3,z5,z6]),(0,[z0,z1,z111,z2,z3,z92,z6]),(0,[z0,z105,z1,z3,z60,z5,z6]),(0,[z564,z51,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z568,z3,z5,z6])]],
   [[(0,[z51,z0,z2,z3,z209,z5,z6])],[(0,[z179,z0,z1,z2,z3,z550,z6]),(0,[z0,z1,z2,z3,z387,z5,z6])],[(0,[z0,z569,z1,z2,z3,z5,z6]),(0,[z551,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z74]),(1,[z0,z83,z2,z3,z5,z6]),(0,[z0,z1,z55,z2,z60,z5,z6]),(0,[z0,z1,z111,z2,z3,z250,z6])],[(0,[z145,z179,z0,z1,z3,z5,z6]),(0,[z0,z1,z570,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z571,z6]),(0,[z19,z0,z1,z12,z3,z5,z6])],[(0,[z0,z1,z2,z3,z278,z5,z6]),(0,[z0,z1,z2,z3,z5,z572,z6]),(0,[z102,z0,z1,z3,z5,z6,z62]),(0,[z19,z0,z52,z1,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z573]),(0,[z51,z0,z2,z3,z213,z5,z6]),(0,[z51,z0,z2,z3,z5,z6,z65]),(0,[z0,z1,z574,z2,z3,z5,z6]),(0,[z0,z1,z251,z3,z35,z5,z6]),(0,[z0,z328,z1,z2,z3,z5,z6]),(0,[z0,z461,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z575,z5,z6]),(0,[z1,z2,z132,z44,z3,z5,z6]),(0,[z0,z49,z2,z23,z3,z5,z6]),(0,[z19,z0,z1,z3,z5,z137,z6])],[(0,[z244,z0,z1,z2,z3,z5,z6]),(0,[z0,z22,z1,z2,z3,z16,z6]),(1,[z0,z1,z2,z426,z5,z6])],[(0,[z0,z1,z2,z256,z5,z6,z62]),(0,[z0,z1,z2,z576,z3,z5,z6]),(0,[z0,z22,z1,z364,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z577]),(0,[z19,z0,z1,z3,z35,z5,z6]),(0,[z578,z0,z1,z2,z3,z5,z6])],[(0,[z579,z0,z1,z2,z3,z5,z6]),(0,[z145,z91,z0,z1,z3,z5,z6])],[(0,[z21,z0,z1,z3,z35,z5,z6]),(0,[z0,z1,z13,z3,z138,z5,z6])],[(0,[z0,z580,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z581,z6]),(0,[z0,z1,z13,z3,z35,z5,z6]),(1,[z107,z1,z2,z3,z5,z6])],[(0,[z91,z0,z2,z13,z3,z5,z6]),(0,[z0,z1,z144,z3,z5,z137,z6]),(0,[z0,z2,z3,z5,z70,z343,z6])],[(0,[z582,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z583,z3,z5,z6]),(0,[z0,z1,z2,z584,z3,z5,z6]),(1,[z36,z0,z1,z2,z38,z6])],[(1,[z2,z44,z13,z3,z5,z6]),(0,[z105,z81,z1,z2,z3,z5,z6]),(1,[z0,z1,z3,z138,z5,z6]),(0,[z0,z1,z144,z3,z35,z5,z6]),(0,[z0,z1,z585,z3,z5,z38,z6]),(0,[z0,z2,z3,z5,z6,z348,z154])],[(0,[z51,z0,z2,z13,z3,z5,z6]),(0,[z0,z1,z3,z5,z311,z45,z6]),(1,[z0,z1,z3,z35,z5,z6])]],
   [[(0,[z524,z0,z1,z2,z3,z5,z6]),(0,[z0,z586,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z35,z5,z6,z75]),(0,[z0,z1,z2,z587,z3,z5,z6])],[(0,[z183,z76,z0,z2,z3,z5,z6]),(0,[z0,z588,z1,z2,z3,z5,z6]),(0,[z48,z1,z54,z2,z3,z5,z6]),(0,[z48,z1,z2,z3,z5,z6,z62]),(0,[z0,z1,z2,z3,z589,z5,z6])],[(0,[z0,z1,z3,z4,z35,z5,z6])],[(0,[z0,z1,z2,z3,z590,z5,z6]),(0,[z19,z0,z15,z1,z3,z5,z6])],[(0,[z48,z1,z2,z3,z5,z6,z75]),(1,[z0,z1,z2,z3,z591,z6]),(0,[z592,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z593,z6]),(0,[z0,z2,z13,z3,z274,z5,z6]),(0,[z0,z1,z2,z12,z24,z3,z5])],[(0,[z0,z1,z2,z3,z594,z5,z6]),(0,[z49,z1,z2,z44,z3,z5,z6]),(1,[z203,z1,z2,z3,z5,z6])],[(0,[z0,z143,z2,z3,z5,z6,z75]),(0,[z0,z1,z2,z332,z3,z5,z6]),(0,[z40,z0,z1,z2,z3,z92,z6])],[(0,[z0,z595,z1,z2,z3,z5,z6]),(1,[z0,z93,z2,z3,z5,z162])],[(0,[z564,z1,z2,z44,z3,z5,z6]),(0,[z51,z0,z2,z3,z5,z38,z6]),(0,[z0,z1,z2,z73,z3,z14,z6]),(0,[z0,z1,z596,z2,z3,z5,z6])],[(0,[z0,z1,z2,z597,z3,z5,z6]),(0,[z1,z2,z3,z213,z5,z176,z6]),(0,[z0,z49,z1,z3,z60,z5,z6]),(0,[z598,z0,z1,z2,z3,z5,z6]),(0,[z0,z105,z1,z23,z3,z5,z6]),(0,[z0,z2,z13,z3,z5,z70,z6])],[(0,[z0,z15,z143,z2,z3,z5,z6]),(0,[z0,z1,z2,z599,z3,z5,z6]),(0,[z0,z1,z2,z600,z3,z5,z6]),(1,[z110,z1,z2,z3,z5,z6]),(0,[z0,z334,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z5,z162,z6]),(0,[z0,z1,z2,z3,z5,z601,z6]),(0,[z0,z1,z435,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z602])],[(0,[z603,z0,z1,z2,z3,z5,z6]),(0,[z114,z0,z1,z2,z3,z5,z6]),(0,[z273,z0,z1,z2,z3,z5,z6]),(0,[z107,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z604,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z605]),(0,[z0,z1,z2,z606,z3,z5,z6])],[(0,[z51,z0,z2,z3,z589,z5,z6]),(0,[z0,z1,z2,z607,z3,z5,z6]),(1,[z0,z85,z1,z3,z5,z6])]],
   [[(0,[z48,z1,z2,z44,z3,z5,z6]),(0,[z1,z2,z44,z3,z5,z176,z6]),(0,[z0,z1,z2,z201,z3,z5,z6])],[(0,[z0,z1,z2,z608,z3,z5,z6])],[(0,[z145,z0,z1,z3,z35,z5,z6]),(1,[z0,z1,z2,z3,z428,z6]),(0,[z0,z1,z2,z3,z609,z5,z6])],[(0,[z0,z610,z1,z2,z3,z5,z6]),(0,[z0,z15,z1,z2,z3,z45,z6]),(1,[z0,z1,z3,z188,z5,z6])],[(0,[z0,z1,z2,z611,z3,z5,z6]),(0,[z19,z0,z1,z3,z5,z45,z6]),(0,[z183,z424,z1,z2,z3,z5,z6]),(0,[z0,z1,z55,z2,z24,z5,z6]),(0,[z47,z1,z2,z3,z5,z6,z25])],[(0,[z1,z2,z44,z3,z346,z5,z6]),(0,[z0,z1,z2,z24,z209,z5,z6])],[],[(1,[z0,z1,z3,z5,z6,z195])],[(0,[z0,z41,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z612,z6])],[(0,[z0,z613,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z614,z5,z6]),(0,[z0,z1,z2,z3,z5,z615,z6]),(0,[z0,z1,z616,z2,z3,z5,z6])],[(0,[z71,z0,z1,z2,z3,z14,z6]),(0,[z0,z1,z111,z2,z3,z213,z6]),(0,[z114,z0,z1,z2,z3,z5,z176]),(0,[z1,z2,z3,z5,z6,z87,z25])],[(0,[z0,z1,z2,z216,z3,z5,z6]),(0,[z0,z617,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z618,z6]),(0,[z0,z1,z2,z3,z16,z5,z154])],[(0,[z0,z1,z2,z3,z5,z619,z6]),(0,[z191,z0,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z53,z5,z6]),(0,[z0,z1,z2,z620,z3,z5,z6])],[(0,[z0,z1,z42,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z621,z5,z6]),(1,[z0,z2,z3,z286,z5,z6])],[(0,[z0,z15,z22,z2,z3,z5,z6])],[(0,[z51,z69,z0,z2,z3,z5,z6]),(0,[z0,z105,z1,z3,z5,z137,z6]),(1,[z0,z1,z2,z3,z477,z6])]],
   [[(0,[z0,z1,z622,z2,z3,z5,z6]),(0,[z0,z49,z2,z3,z5,z162,z6])],[(0,[z21,z76,z1,z2,z3,z5,z6]),(0,[z48,z1,z2,z144,z3,z5,z6]),(0,[z0,z105,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z623,z3,z5,z6]),(0,[z0,z1,z2,z262,z3,z5,z6])],[(0,[z19,z91,z0,z1,z3,z5,z6]),(0,[z48,z19,z0,z1,z3,z5,z6]),(0,[z1,z111,z2,z44,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z624,z6]),(0,[z15,z1,z2,z44,z3,z5,z6]),(1,[z0,z314,z2,z3,z5,z6])],[(0,[z0,z41,z93,z2,z3,z5,z6]),(0,[z288,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z625,z3,z5,z6]),(0,[z0,z52,z1,z2,z13,z5,z6])],[(0,[z40,z1,z2,z3,z5,z92,z6]),(0,[z0,z626,z1,z2,z3,z5,z6]),(0,[z0,z1,z627,z2,z3,z5,z6]),(1,[z103,z1,z2,z3,z5,z6])],[(0,[z48,z91,z1,z2,z3,z5,z6]),(0,[z0,z1,z46,z2,z24,z3,z5]),(1,[z0,z1,z2,z3,z268,z6])],[],[(0,[z0,z628,z1,z2,z3,z5,z6]),(0,[z373,z0,z1,z2,z3,z5,z6])],[(0,[z114,z1,z2,z44,z3,z5,z6]),(0,[z0,z1,z2,z532,z3,z60,z5])],[(0,[z0,z1,z2,z3,z591,z6,z62]),(0,[z183,z0,z2,z3,z5,z6,z75]),(0,[z0,z2,z3,z432,z60,z5,z6]),(0,[z0,z1,z3,z35,z209,z5,z6]),(1,[z0,z1,z585,z3,z5,z6])],[],[(0,[z0,z1,z629,z2,z3,z5,z6]),(1,[z0,z391,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z161,z6])],[(0,[z0,z1,z2,z3,z630,z5,z6]),(0,[z631,z19,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z632,z5,z6])],[(0,[z48,z1,z2,z3,z209,z5,z6]),(1,[z1,z44,z3,z80,z5,z6]),(0,[z0,z1,z2,z3,z5,z528,z6])],[(0,[z48,z0,z1,z2,z5,z70,z6]),(0,[z633,z0,z1,z2,z3,z5,z6]),(0,[z40,z1,z2,z3,z5,z176,z6]),(0,[z1,z2,z3,z5,z6,z634,z75])]],
   [[(0,[z0,z2,z13,z3,z5,z176,z6]),(0,[z0,z55,z2,z13,z3,z5,z6]),(1,[z0,z328,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z387,z6,z25]),(0,[z0,z1,z2,z12,z3,z14,z5])],[(1,[z19,z0,z1,z3,z14,z6])],[(0,[z40,z0,z1,z2,z3,z213,z6]),(0,[z635,z51,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z525,z6]),(0,[z0,z1,z2,z3,z5,z6,z636])],[(0,[z48,z1,z2,z3,z213,z5,z6]),(0,[z335,z0,z1,z3,z5,z6,z154])],[(0,[z0,z1,z637,z2,z3,z5,z6]),(0,[z69,z0,z1,z2,z24,z5,z6]),(1,[z183,z0,z2,z3,z5,z75]),(0,[z0,z1,z55,z2,z3,z5,z6])],[(0,[z0,z1,z2,z638,z3,z5,z6]),(0,[z0,z127,z2,z3,z35,z5,z6])],[],[(0,[z48,z0,z1,z2,z3,z5,z6]),(0,[z48,z0,z1,z3,z35,z5,z6]),(0,[z51,z0,z2,z3,z5,z6,z154])],[(0,[z0,z1,z2,z3,z5,z6,z639]),(1,[z288,z0,z2,z3,z5,z6]),(1,[z114,z1,z2,z3,z5,z176]),(0,[z0,z1,z172,z2,z3,z5,z6]),(0,[z640,z0,z1,z2,z3,z5,z6])],[(0,[z0,z641,z1,z2,z3,z5,z6]),(0,[z1,z2,z24,z44,z3,z5,z6]),(0,[z0,z1,z2,z3,z60,z5,z6]),(0,[z0,z1,z2,z3,z477,z60,z6])],[(0,[z0,z93,z2,z3,z5,z162,z6]),(0,[z0,z642,z1,z2,z3,z5,z6])],[(0,[z643,z0,z1,z2,z3,z5,z6]),(0,[z183,z48,z1,z2,z3,z5,z6]),(0,[z19,z40,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z591,z5,z6]),(0,[z644,z0,z1,z2,z3,z5,z6])],[(0,[z1,z2,z134,z44,z3,z5,z6]),(0,[z51,z0,z2,z134,z3,z5,z6]),(0,[z0,z49,z1,z2,z3,z5,z6]),(0,[z0,z49,z1,z3,z35,z5,z6]),(0,[z645,z51,z0,z2,z3,z5,z6])],[(0,[z48,z1,z2,z13,z3,z5,z6]),(0,[z0,z1,z369,z2,z3,z5,z6]),(0,[z39,z51,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z646]),(0,[z0,z1,z3,z487,z35,z5,z6]),(0,[z0,z1,z2,z3,z647,z5,z6])],[(0,[z0,z1,z2,z3,z5,z234,z6]),(0,[z183,z0,z49,z2,z3,z5,z6]),(1,[z424,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z12,z30,z3,z5]),(0,[z0,z2,z3,z16,z286,z5,z6]),(0,[z0,z1,z2,z426,z3,z5,z6])],[(0,[z48,z40,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z2,z3,z14,z6]),(0,[z0,z1,z2,z648,z3,z5,z6])]],
   [[(0,[z0,z143,z2,z13,z3,z5,z6]),(0,[z51,z0,z41,z2,z3,z5,z6]),(0,[z0,z1,z3,z35,z5,z6,z62]),(0,[z0,z1,z2,z3,z5,z649,z6]),(1,[z0,z2,z3,z5,z343,z6])],[(0,[z0,z1,z2,z3,z5,z650,z6]),(0,[z0,z1,z651,z2,z3,z5,z6])],[(0,[z91,z0,z1,z55,z3,z5,z6]),(0,[z36,z48,z1,z2,z3,z5,z6]),(0,[z71,z114,z1,z2,z3,z5,z6]),(0,[z0,z391,z1,z2,z3,z5,z6]),(0,[z51,z0,z55,z2,z3,z5,z6]),(0,[z631,z0,z1,z2,z3,z5,z6]),(1,[z19,z0,z1,z73,z3,z6]),(1,[z1,z2,z3,z5,z528,z6])],[(0,[z1,z2,z3,z213,z5,z92,z6]),(0,[z0,z1,z2,z389,z3,z5,z6]),(0,[z0,z93,z2,z3,z5,z45,z6]),(0,[z19,z0,z1,z3,z5,z70,z6]),(0,[z0,z1,z3,z35,z5,z38,z6]),(0,[z0,z1,z2,z3,z5,z6,z652])],[(0,[z0,z1,z2,z3,z5,z6,z653]),(1,[z0,z2,z3,z5,z423,z6]),(1,[z0,z1,z3,z270,z5,z6])],[(1,[z48,z1,z2,z24,z5,z6]),(0,[z48,z0,z1,z2,z44,z5,z6]),(0,[z1,z2,z44,z3,z59,z5,z6]),(0,[z40,z71,z1,z2,z3,z5,z6]),(1,[z0,z1,z111,z3,z35,z6])],[(0,[z1,z2,z3,z654,z53,z5,z6]),(1,[z0,z2,z3,z5,z6,z348])],[(0,[z0,z1,z2,z655,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z656,z6]),(0,[z48,z1,z2,z3,z5,z38,z6]),(0,[z0,z1,z2,z3,z657,z5,z6])],[(0,[z1,z2,z44,z3,z329,z5,z6]),(0,[z39,z0,z1,z2,z3,z5,z176]),(0,[z0,z1,z2,z532,z3,z5,z6]),(1,[z0,z3,z35,z5,z237,z6]),(0,[z0,z1,z2,z3,z5,z6,z25])],[(0,[z1,z2,z44,z3,z5,z92,z6]),(0,[z0,z1,z2,z3,z5,z658,z6])],[(0,[z0,z1,z2,z3,z5,z659,z6]),(0,[z0,z1,z3,z60,z35,z5,z6]),(0,[z0,z314,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z90,z3,z5,z6]),(0,[z0,z22,z42,z2,z3,z5,z6])],[(0,[z1,z2,z44,z3,z5,z250,z6])],[(0,[z1,z143,z180,z2,z3,z5,z6]),(0,[z1,z180,z2,z134,z3,z5,z6]),(1,[z0,z1,z2,z3,z550,z6]),(0,[z0,z1,z2,z3,z660,z5,z6]),(1,[z0,z1,z3,z5,z6,z165]),(0,[z374,z0,z2,z13,z3,z5,z6]),(0,[z19,z0,z1,z3,z82,z5,z6])],[(1,[z0,z2,z3,z432,z5,z6])],[(0,[z0,z1,z2,z3,z5,z661,z6]),(0,[z662,z0,z1,z2,z3,z5,z6]),(0,[z0,z385,z2,z3,z5,z6,z65])]],
   [[(0,[z114,z0,z1,z3,z35,z5,z6]),(0,[z19,z0,z1,z2,z73,z3,z6])],[(0,[z0,z1,z2,z3,z5,z663,z6]),(0,[z0,z1,z55,z46,z3,z5,z6]),(0,[z0,z1,z3,z35,z5,z5,z6]),(0,[z0,z1,z664,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z258])],[(0,[z0,z2,z30,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z665,z5,z6])],[(0,[z0,z1,z666,z2,z3,z5,z6]),(0,[z69,z0,z1,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z162,z6,z75])],[(0,[z0,z1,z2,z3,z5,z667,z6]),(0,[z0,z1,z46,z3,z60,z5,z6]),(0,[z145,z0,z1,z2,z3,z5,z65]),(0,[z0,z1,z3,z5,z189,z38,z6]),(0,[z0,z1,z2,z668,z3,z5,z6])],[(0,[z51,z0,z2,z3,z5,z6,z25]),(0,[z0,z93,z1,z2,z3,z5,z6]),(0,[z29,z0,z1,z2,z3,z5,z6])],[(0,[z19,z0,z1,z143,z3,z5,z6]),(0,[z39,z1,z2,z44,z3,z5,z6]),(0,[z51,z0,z1,z2,z13,z5,z6]),(0,[z0,z1,z2,z3,z654,z5,z6]),(0,[z0,z669,z1,z2,z3,z5,z6])],[(0,[z0,z1,z481,z2,z3,z5,z6]),(0,[z0,z1,z2,z670,z3,z5,z6]),(0,[z183,z146,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z671]),(0,[z0,z1,z2,z3,z5,z6,z672]),(0,[z0,z1,z2,z673,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z674,z6]),(0,[z0,z1,z2,z3,z675,z5,z6]),(1,[z273,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z53,z35,z5,z6])],[(0,[z19,z76,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z676,z5,z6]),(0,[z0,z1,z9,z73,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z677]),(0,[z0,z1,z2,z3,z5,z678,z6])],[(0,[z0,z2,z13,z3,z5,z304,z6]),(1,[z0,z1,z3,z5,z311,z6]),(0,[z1,z2,z3,z506,z60,z5,z6]),(0,[z486,z0,z1,z2,z3,z5,z6])],[(1,[z51,z2,z44,z3,z5,z6]),(0,[z0,z679,z1,z2,z3,z5,z6])],[(0,[z51,z21,z0,z2,z3,z5,z6]),(0,[z48,z76,z1,z2,z3,z5,z6]),(0,[z1,z54,z2,z44,z3,z5,z6]),(0,[z0,z1,z2,z3,z680,z5,z6]),(0,[z544,z1,z55,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z95,z5,z6])],[(0,[z91,z1,z2,z3,z5,z176,z6]),(0,[z71,z0,z1,z61,z3,z5,z6]),(0,[z0,z1,z46,z2,z30,z3,z5])]],
   [[(0,[z0,z1,z42,z3,z35,z5,z6]),(1,[z19,z0,z1,z3,z35,z6]),(0,[z0,z1,z2,z73,z209,z5,z6])],[(0,[z1,z2,z44,z3,z14,z5,z6]),(0,[z114,z0,z1,z2,z3,z5,z62]),(0,[z0,z1,z2,z681,z3,z5,z6])],[(0,[z682,z0,z1,z2,z3,z5,z6])],[(0,[z40,z1,z143,z2,z3,z5,z6]),(0,[z48,z114,z1,z2,z3,z5,z6]),(0,[z683,z0,z1,z2,z3,z5,z6]),(0,[z183,z0,z2,z13,z3,z5,z6])],[(0,[z0,z127,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z684,z6]),(1,[z48,z1,z2,z3,z5,z6]),(0,[z0,z2,z13,z3,z59,z5,z6]),(0,[z22,z218,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z685,z3,z5,z6])],[(0,[z402,z0,z2,z13,z3,z5,z6]),(0,[z0,z15,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z12,z3,z5,z6])],[(0,[z0,z1,z2,z3,z686,z5,z6]),(0,[z0,z1,z2,z3,z5,z516,z6]),(0,[z0,z1,z24,z3,z35,z5,z6])],[(0,[z0,z1,z255,z2,z3,z5,z6]),(0,[z0,z49,z1,z23,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z687,z6]),(0,[z0,z46,z2,z13,z3,z5,z6]),(1,[z19,z0,z1,z3,z45,z6]),(0,[z0,z1,z111,z2,z3,z82,z6]),(0,[z0,z1,z2,z3,z5,z6,z634]),(1,[z103,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z209,z5,z70,z6])],[(0,[z0,z2,z13,z3,z5,z92,z6]),(0,[z0,z1,z2,z3,z688,z5,z6]),(0,[z39,z19,z0,z1,z3,z5,z6]),(0,[z0,z1,z689,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z5,z176,z6]),(1,[z544,z1,z2,z3,z5,z6])],[(0,[z36,z0,z2,z13,z3,z5,z6]),(0,[z0,z93,z1,z2,z3,z5,z75])],[(0,[z0,z1,z2,z2,z3,z5,z6]),(1,[z1,z2,z3,z654,z5,z6]),(0,[z0,z22,z1,z171,z3,z5,z6]),(0,[z0,z1,z2,z3,z35,z5,z6]),(1,[z0,z385,z2,z3,z5,z6]),(0,[z0,z1,z2,z73,z3,z16,z6])],[(0,[z0,z2,z13,z3,z5,z250,z6]),(0,[z486,z1,z2,z3,z5,z38,z6]),(0,[z0,z1,z2,z3,z5,z8,z6]),(0,[z0,z223,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z5,z398,z6])],[(0,[z39,z91,z1,z2,z3,z5,z6]),(0,[z48,z105,z1,z2,z3,z5,z6]),(0,[z0,z1,z690,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z395,z6])],[(0,[z531,z48,z1,z2,z3,z5,z6]),(0,[z51,z0,z42,z2,z3,z5,z6]),(0,[z19,z0,z1,z2,z3,z35,z6]),(0,[z0,z1,z585,z2,z3,z5,z6])],[(0,[z183,z0,z93,z2,z3,z5,z6]),(0,[z0,z1,z55,z2,z5,z70,z6]),(0,[z0,z1,z2,z3,z691,z5,z6]),(0,[z692,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z21,z0,z143,z2,z3,z5,z6]),(0,[z69,z1,z2,z44,z3,z5,z6]),(0,[z1,z2,z44,z73,z3,z5,z6])],[(0,[z0,z1,z177,z2,z3,z5,z6]),(0,[z52,z1,z2,z44,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z693]),(0,[z0,z1,z3,z35,z5,z6,z154])],[(0,[z0,z694,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z35,z5,z6,z65]),(0,[z0,z1,z2,z3,z5,z37,z6]),(1,[z1,z2,z3,z95,z5,z6])],[(0,[z0,z695,z1,z2,z3,z5,z6]),(0,[z635,z0,z1,z2,z3,z5,z6])],[(0,[z179,z0,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z696,z5,z6])],[(0,[z48,z1,z2,z3,z5,z6,z154]),(0,[z697,z0,z1,z2,z3,z5,z6]),(0,[z335,z0,z1,z2,z3,z5,z6])],[(0,[z48,z1,z2,z3,z5,z6,z65]),(0,[z19,z0,z1,z2,z3,z45,z6])],[(0,[z179,z0,z1,z55,z3,z5,z6]),(0,[z0,z1,z55,z3,z35,z5,z6]),(0,[z0,z1,z2,z397,z5,z6,z65]),(0,[z0,z1,z2,z698,z3,z5,z6])],[(0,[z0,z1,z2,z699,z3,z5,z6]),(0,[z0,z1,z2,z3,z700,z5,z6]),(0,[z145,z48,z1,z2,z3,z5,z6]),(0,[z0,z85,z1,z2,z3,z5,z6])],[],[(0,[z48,z1,z2,z134,z3,z5,z6]),(0,[z39,z1,z2,z3,z213,z5,z6]),(0,[z701,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z702,z3,z5,z6])],[(0,[z0,z1,z2,z3,z703,z5,z6]),(0,[z0,z1,z2,z3,z67,z6,z62]),(0,[z0,z1,z2,z24,z5,z6,z25])],[(0,[z0,z1,z2,z331,z3,z5,z6]),(0,[z0,z1,z2,z3,z704,z5,z6]),(1,[z1,z2,z3,z5,z6,z634])],[(0,[z705,z0,z1,z2,z3,z5,z6]),(0,[z0,z49,z1,z3,z5,z137,z6]),(0,[z645,z0,z1,z2,z3,z5,z6]),(0,[z124,z0,z1,z2,z3,z5,z6])],[(0,[z76,z0,z2,z3,z5,z45,z6]),(0,[z706,z0,z1,z2,z3,z5,z6]),(0,[z39,z0,z1,z2,z3,z5,z6]),(0,[z39,z0,z1,z3,z35,z5,z6]),(0,[z19,z0,z1,z24,z3,z5,z6])],[]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z48,z1,z3,z80,z5,z6]),(0,[z51,z122,z2,z3,z5,z6])],[(0,[z19,z21,z143,z3,z5,z6]),(0,[z0,z1,z2,z5,z707,z6]),(0,[z0,z1,z3,z5,z708,z6]),(0,[z461,z2,z3,z5,z528,z6])],[(0,[z709,z0,z1,z3,z5,z6]),(0,[z486,z1,z2,z3,z5,z6]),(0,[z44,z3,z35,z5,z237,z6]),(0,[z40,z1,z2,z3,z95,z6]),(0,[z0,z2,z3,z5,z710,z6]),(0,[z19,z0,z1,z3,z16,z154])],[(0,[z91,z1,z711,z3,z5,z6]),(0,[z91,z1,z198,z3,z5,z6]),(0,[z0,z2,z3,z712,z5,z6]),(0,[z19,z0,z1,z587,z3,z6]),(0,[z0,z713,z2,z3,z5,z6]),(0,[z0,z2,z714,z3,z5,z6])],[(0,[z102,z0,z1,z3,z67,z6]),(0,[z0,z2,z3,z715,z5,z6]),(0,[z1,z716,z2,z3,z5,z6]),(0,[z1,z3,z5,z708,z528,z6])],[(0,[z48,z156,z2,z3,z5,z6]),(0,[z0,z1,z3,z717,z5,z6])],[(0,[z0,z718,z2,z3,z5,z6]),(0,[z127,z2,z44,z3,z5,z6]),(0,[z0,z369,z3,z35,z5,z6]),(0,[z0,z1,z719,z3,z5,z6]),(0,[z0,z1,z171,z3,z5,z6]),(0,[z720,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z632,z6]),(0,[z19,z1,z3,z95,z5,z6])],[(0,[z721,z1,z2,z3,z5,z6]),(0,[z183,z0,z2,z3,z5,z722]),(0,[z416,z0,z292,z3,z5,z6])],[(0,[z107,z1,z54,z60,z5,z6])],[(0,[z723,z0,z1,z2,z5,z6]),(0,[z724,z2,z44,z3,z5,z6]),(0,[z0,z13,z3,z270,z5,z6]),(0,[z0,z1,z2,z3,z725,z6]),(0,[z148,z1,z3,z5,z246,z6]),(0,[z0,z2,z726,z3,z5,z6])],[(0,[z91,z1,z3,z5,z624,z6])],[(0,[z19,z0,z127,z3,z35,z6]),(0,[z0,z1,z727,z152,z3,z6])],[(0,[z36,z48,z1,z2,z38,z6]),(0,[z48,z1,z72,z3,z5,z6]),(0,[z1,z2,z3,z591,z176,z6]),(0,[z0,z1,z2,z3,z159,z6])],[(0,[z728,z0,z2,z3,z5,z6])],[(0,[z40,z369,z2,z3,z5,z6]),(0,[z288,z0,z2,z256,z5,z6]),(0,[z0,z22,z2,z3,z452,z6]),(0,[z0,z729,z2,z3,z5,z6])],[(0,[z0,z730,z2,z3,z5,z6]),(0,[z51,z2,z3,z5,z6,z212]),(0,[z0,z731,z2,z3,z5,z6]),(0,[z0,z1,z585,z3,z5,z289]),(0,[z0,z1,z293,z3,z268,z6])],[(0,[z19,z1,z3,z5,z6,z634]),(0,[z0,z732,z2,z3,z5,z6])],[(0,[z51,z0,z2,z12,z24,z5]),(0,[z0,z1,z171,z3,z82,z6]),(0,[z19,z0,z3,z16,z286,z6]),(0,[z733,z1,z2,z3,z5,z6])],[(0,[z0,z734,z2,z3,z5,z6]),(0,[z0,z127,z111,z3,z35,z6]),(0,[z0,z2,z3,z735,z5,z6]),(0,[z1,z2,z736,z3,z5,z6]),(0,[z0,z2,z5,z398,z6,z348])],[(0,[z0,z1,z3,z5,z6,z737]),(0,[z1,z2,z256,z5,z92,z6]),(0,[z19,z0,z1,z3,z738,z6]),(0,[z0,z2,z739,z256,z5,z6]),(0,[z122,z1,z2,z5,z64,z6])],[(0,[z19,z0,z42,z3,z45,z6]),(1,[z0,z2,z3,z740,z6]),(0,[z19,z0,z1,z532,z3,z5]),(0,[z19,z1,z3,z5,z8,z6]),(0,[z0,z1,z2,z741,z5,z6])],[(0,[z91,z1,z134,z3,z5,z6]),(0,[z2,z44,z3,z5,z343,z6]),(0,[z0,z2,z3,z5,z6,z742]),(0,[z0,z539,z2,z3,z45,z6]),(0,[z743,z1,z2,z3,z5,z6]),(0,[z0,z328,z2,z3,z5,z289]),(0,[z153,z2,z3,z5,z6,z212])],[(0,[z299,z0,z2,z3,z5,z6]),(0,[z48,z1,z2,z5,z64,z6]),(0,[z0,z2,z3,z744,z5,z6]),(0,[z0,z2,z3,z704,z5,z75])],[(0,[z0,z93,z2,z3,z5,z472]),(0,[z0,z1,z2,z150,z64,z6]),(0,[z1,z2,z745,z3,z5,z6])],[(0,[z369,z2,z44,z3,z5,z6])],[(0,[z19,z0,z242,z3,z5,z6]),(0,[z1,z2,z3,z5,z746,z6])],[(0,[z1,z125,z331,z3,z5,z6]),(0,[z51,z544,z2,z3,z5,z6]),(0,[z19,z0,z1,z389,z3,z6]),(0,[z747,z1,z2,z3,z5,z6])],[(0,[z0,z748,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z258]),(0,[z19,z0,z385,z3,z5,z6])],[(0,[z0,z749,z2,z3,z5,z6]),(0,[z0,z1,z504,z3,z35,z6])],[(0,[z1,z2,z3,z750,z5,z6]),(0,[z122,z2,z13,z3,z5,z6]),(0,[z0,z3,z432,z138,z5,z6]),(0,[z215,z19,z0,z1,z3,z6])],[(0,[z51,z48,z2,z44,z5,z6]),(0,[z19,z0,z389,z13,z3,z6])],[(0,[z51,z0,z2,z681,z5,z6]),(0,[z19,z0,z1,z3,z751,z6])]],
   [[(0,[z48,z2,z13,z3,z5,z6]),(0,[z752,z1,z2,z44,z3,z6]),(0,[z753,z0,z2,z3,z5,z6]),(0,[z0,z1,z111,z3,z270,z6]),(0,[z0,z1,z3,z754,z5,z6])],[(0,[z71,z1,z125,z3,z5,z6]),(0,[z51,z19,z0,z3,z45,z6]),(0,[z755,z1,z2,z3,z5,z6]),(0,[z145,z0,z1,z3,z5,z394])],[(0,[z51,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z421,z6])],[(0,[z219,z1,z2,z3,z92,z6]),(0,[z48,z756,z2,z3,z5,z6]),(0,[z2,z44,z3,z432,z5,z6]),(0,[z757,z1,z2,z3,z5,z6])],[(0,[z51,z0,z2,z3,z421,z6]),(0,[z48,z19,z1,z3,z35,z6])],[(0,[z91,z1,z3,z5,z234,z6]),(0,[z0,z2,z3,z5,z758,z6]),(0,[z19,z0,z759,z3,z5,z6]),(0,[z47,z2,z3,z5,z6,z277])],[(0,[z1,z44,z3,z270,z5,z6])],[(0,[z0,z1,z2,z760,z5,z6]),(0,[z0,z2,z3,z5,z6,z722]),(0,[z0,z1,z2,z3,z5,z761]),(0,[z0,z2,z762,z3,z5,z6])],[(0,[z19,z0,z13,z3,z14,z6])],[],[(0,[z1,z763,z2,z3,z5,z6]),(0,[z2,z13,z3,z95,z5,z6]),(0,[z560,z0,z1,z5,z161,z6])],[(0,[z226,z143,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z764,z6]),(0,[z19,z0,z1,z441,z3,z6]),(0,[z0,z2,z3,z5,z289,z37])],[(0,[z0,z765,z3,z5,z395,z6])],[(0,[z0,z1,z2,z3,z766,z6]),(0,[z69,z66,z2,z44,z5,z6]),(0,[z51,z2,z44,z13,z5,z6])],[(0,[z0,z767,z2,z3,z5,z6]),(0,[z0,z1,z768,z3,z5,z6]),(0,[z0,z13,z3,z5,z769,z6]),(0,[z19,z0,z1,z3,z495,z6]),(0,[z19,z0,z1,z3,z188,z6])],[(0,[z1,z2,z3,z384,z5,z6]),(0,[z0,z49,z417,z3,z5,z6]),(0,[z51,z770,z2,z3,z5,z6]),(0,[z51,z0,z2,z3,z390,z6]),(0,[z0,z1,z2,z5,z771,z6]),(0,[z19,z0,z223,z3,z5,z6]),(0,[z772,z1,z2,z3,z5,z6])],[(0,[z773,z1,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z774])],[(0,[z775,z1,z2,z3,z5,z6]),(0,[z776,z44,z3,z80,z5,z6]),(0,[z0,z2,z13,z5,z167,z6]),(0,[z0,z1,z3,z5,z777,z6])],[(0,[z48,z1,z2,z99,z5,z6]),(0,[z22,z2,z44,z3,z82,z6]),(0,[z114,z369,z2,z3,z5,z6]),(0,[z0,z2,z778,z3,z5,z6]),(0,[z0,z334,z3,z5,z45,z6])],[(0,[z48,z1,z2,z73,z209,z6]),(0,[z48,z242,z2,z3,z5,z6]),(0,[z0,z139,z13,z3,z5,z6])],[(0,[z0,z779,z2,z3,z5,z6]),(0,[z2,z13,z3,z5,z6,z634])],[],[(0,[z0,z2,z3,z5,z6,z780])],[(0,[z48,z1,z2,z491,z5,z6]),(0,[z0,z1,z2,z532,z3,z477]),(0,[z1,z111,z3,z35,z246,z6])],[(0,[z48,z1,z2,z249,z3,z5]),(0,[z71,z1,z2,z3,z591,z6]),(0,[z2,z13,z3,z5,z8,z6]),(0,[z416,z19,z0,z3,z45,z6])],[(0,[z71,z1,z61,z3,z213,z6])],[(0,[z19,z76,z41,z3,z5,z6]),(0,[z179,z1,z125,z3,z5,z6]),(0,[z51,z0,z2,z84,z5,z6])],[(0,[z79,z1,z2,z3,z210,z6]),(0,[z48,z1,z2,z256,z5,z6]),(0,[z369,z2,z3,z213,z5,z6]),(0,[z0,z1,z2,z12,z3,z495])],[(0,[z1,z2,z44,z3,z5,z6]),(0,[z0,z781,z1,z3,z5,z6])],[(0,[z0,z243,z2,z3,z550,z6])],[(0,[z1,z2,z44,z3,z421,z6]),(0,[z48,z52,z2,z13,z5,z6]),(0,[z1,z2,z265,z3,z5,z100]),(0,[z194,z2,z13,z3,z5,z6])],[(0,[z1,z143,z125,z3,z5,z6]),(0,[z0,z1,z3,z5,z782,z6]),(0,[z783,z48,z1,z3,z5,z6]),(0,[z328,z2,z3,z5,z8,z6]),(0,[z335,z0,z3,z5,z6,z348])]],
   [[(0,[z0,z2,z784,z3,z5,z6]),(0,[z0,z2,z397,z13,z5,z6])],[(0,[z19,z0,z243,z3,z5,z6]),(0,[z373,z1,z2,z3,z5,z6]),(0,[z145,z0,z1,z3,z5,z555]),(0,[z2,z785,z13,z3,z5,z6])],[(0,[z1,z2,z3,z786,z5,z6]),(0,[z787,z0,z1,z3,z5,z6])],[(0,[z0,z788,z152,z3,z5,z6]),(0,[z0,z1,z2,z3,z789,z154])],[(0,[z48,z19,z1,z59,z5,z6]),(0,[z0,z1,z2,z790,z3,z5]),(0,[z0,z1,z46,z3,z5,z761])],[(0,[z1,z44,z3,z764,z80,z6]),(0,[z1,z2,z3,z591,z92,z6]),(0,[z0,z13,z3,z5,z189,z6]),(0,[z486,z1,z3,z35,z5,z6])],[(0,[z48,z1,z791,z3,z5,z6]),(0,[z172,z2,z44,z3,z5,z6]),(0,[z102,z71,z1,z3,z5,z6]),(0,[z19,z544,z1,z3,z5,z6]),(0,[z0,z1,z792,z3,z5,z6]),(0,[z0,z3,z793,z188,z5,z6])],[(0,[z204,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z794,z6]),(0,[z1,z2,z44,z3,z764,z6]),(0,[z0,z2,z3,z5,z795,z6])],[(0,[z1,z125,z132,z3,z5,z6]),(0,[z0,z156,z2,z3,z16,z6]),(0,[z796,z1,z2,z3,z5,z6]),(0,[z124,z19,z0,z3,z5,z6])],[(0,[z48,z19,z1,z73,z3,z6]),(0,[z0,z797,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z390,z6]),(0,[z51,z0,z24,z152,z5,z6]),(0,[z146,z93,z2,z3,z5,z6]),(0,[z19,z0,z798,z3,z5,z6])],[(0,[z0,z1,z799,z3,z5,z6]),(0,[z198,z172,z2,z3,z5,z6]),(0,[z19,z1,z3,z5,z246,z6])],[(0,[z1,z198,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z800,z6]),(0,[z0,z1,z2,z801,z5,z6])],[(0,[z0,z1,z2,z5,z126,z6]),(0,[z51,z19,z0,z3,z16,z6]),(0,[z381,z19,z0,z1,z3,z6]),(0,[z124,z0,z293,z3,z5,z6])],[(0,[z179,z0,z1,z532,z3,z5]),(0,[z48,z1,z2,z576,z5,z6]),(0,[z1,z2,z785,z3,z5,z6])],[(0,[z19,z0,z1,z3,z5,z6]),(0,[z51,z0,z2,z5,z126,z6]),(0,[z157,z0,z1,z2,z3,z6]),(0,[z19,z0,z1,z3,z34,z6]),(0,[z0,z1,z3,z802,z35,z5])],[(0,[z123,z2,z44,z3,z5,z6]),(0,[z0,z1,z72,z3,z16,z6]),(0,[z110,z1,z2,z24,z5,z6])],[(0,[z19,z0,z1,z3,z421,z6]),(0,[z1,z2,z803,z3,z5,z6]),(0,[z102,z0,z13,z3,z5,z6]),(0,[z0,z1,z2,z216,z5,z6]),(0,[z0,z2,z3,z5,z804,z6]),(0,[z19,z0,z1,z3,z245,z6])],[(0,[z0,z1,z805,z3,z5,z6]),(0,[z0,z1,z99,z60,z5,z6]),(0,[z806,z1,z2,z3,z5,z6])],[(0,[z19,z0,z1,z3,z676,z6]),(0,[z51,z0,z2,z216,z5,z6]),(0,[z107,z83,z2,z3,z5,z6]),(0,[z0,z1,z2,z807,z5,z6])],[(0,[z76,z170,z2,z3,z5,z6]),(0,[z48,z2,z3,z5,z6,z808]),(0,[z0,z1,z2,z3,z809,z6]),(0,[z0,z2,z810,z3,z5,z6]),(0,[z51,z231,z2,z3,z5,z6]),(0,[z0,z732,z3,z35,z5,z6])],[(0,[z91,z1,z2,z3,z421,z6]),(0,[z1,z61,z44,z3,z5,z6]),(0,[z0,z1,z807,z35,z5,z6])],[(0,[z48,z243,z2,z3,z5,z6]),(0,[z0,z811,z2,z3,z5,z6]),(0,[z0,z465,z1,z3,z35,z6])],[(0,[z1,z143,z2,z3,z591,z6]),(0,[z71,z2,z3,z213,z423,z6]),(0,[z0,z83,z2,z3,z5,z6]),(0,[z0,z2,z3,z812,z5,z6])],[(0,[z183,z2,z3,z5,z634,z75])],[(0,[z19,z1,z44,z3,z16,z6])],[(0,[z41,z2,z442,z3,z5,z6]),(0,[z19,z0,z1,z3,z82,z6]),(0,[z19,z0,z1,z3,z813,z6]),(0,[z0,z385,z2,z3,z150,z6]),(0,[z0,z1,z2,z397,z428,z6])],[(0,[z0,z1,z2,z3,z814,z6]),(0,[z1,z2,z397,z44,z5,z6]),(0,[z0,z125,z13,z3,z5,z6]),(0,[z3,z35,z5,z246,z237,z6])],[(0,[z533,z0,z1,z3,z35,z6]),(0,[z0,z1,z2,z3,z5,z815]),(0,[z48,z1,z35,z5,z70,z6]),(0,[z816,z0,z2,z3,z5,z6]),(0,[z752,z0,z1,z44,z3,z6]),(0,[z51,z0,z2,z3,z817,z6]),(0,[z19,z0,z1,z3,z390,z6]),(0,[z0,z1,z89,z24,z5,z25])],[(0,[z48,z1,z55,z144,z5,z6])],[(0,[z488,z0,z49,z3,z5,z6]),(0,[z51,z0,z2,z5,z70,z6]),(0,[z51,z0,z2,z254,z5,z6]),(0,[z51,z0,z2,z426,z5,z6]),(0,[z0,z1,z818,z3,z5,z6]),(0,[z0,z1,z2,z216,z390,z6]),(0,[z0,z819,z2,z3,z5,z6]),(0,[z820,z1,z2,z3,z5,z6])],[(0,[z44,z3,z821,z80,z5,z6]),(0,[z19,z0,z1,z3,z16,z525])],[(0,[z0,z1,z3,z387,z35,z6])]],
   [[(0,[z822,z1,z2,z3,z5,z6]),(0,[z0,z2,z13,z3,z823,z6]),(0,[z544,z1,z55,z144,z5,z6]),(0,[z824,z1,z2,z3,z5,z6])],[(0,[z19,z0,z1,z3,z619,z6]),(0,[z0,z1,z825,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z826])],[(0,[z1,z44,z3,z5,z189,z6]),(0,[z19,z0,z1,z3,z121,z6])],[(0,[z0,z1,z3,z35,z5,z6]),(0,[z51,z48,z2,z59,z5,z6]),(0,[z1,z2,z3,z5,z827,z6]),(0,[z71,z156,z2,z3,z213,z6]),(0,[z0,z828,z3,z35,z5,z6]),(0,[z1,z2,z3,z829,z5,z6]),(0,[z157,z0,z1,z46,z3,z6]),(0,[z122,z1,z55,z3,z5,z6]),(0,[z0,z3,z35,z5,z6,z258]),(0,[z169,z1,z2,z3,z16,z6])],[(0,[z0,z1,z2,z3,z830,z6]),(0,[z0,z2,z3,z5,z237,z6]),(0,[z51,z2,z3,z5,z221,z6])],[(0,[z0,z1,z3,z35,z421,z6]),(0,[z51,z0,z3,z35,z5,z6]),(0,[z19,z0,z1,z3,z552,z6])],[(0,[z0,z2,z249,z13,z3,z5]),(0,[z0,z2,z3,z740,z45,z6]),(0,[z19,z0,z1,z3,z665,z6]),(0,[z0,z2,z5,z167,z343,z6]),(0,[z19,z1,z3,z5,z6,z831])],[(0,[z0,z1,z2,z3,z832,z6]),(0,[z833,z0,z2,z3,z5,z6]),(0,[z1,z2,z249,z3,z506,z5]),(0,[z0,z834,z2,z3,z5,z6]),(0,[z0,z1,z835,z3,z5,z6])],[(1,[z1,z3,z5,z800,z6]),(0,[z1,z2,z44,z5,z126,z6]),(0,[z39,z1,z2,z3,z591,z62]),(0,[z107,z1,z2,z532,z3,z5]),(0,[z0,z1,z3,z5,z137,z761])],[(0,[z1,z2,z3,z113,z92,z6]),(0,[z157,z0,z1,z2,z249,z3])],[(0,[z203,z1,z2,z3,z5,z6]),(0,[z71,z1,z72,z3,z213,z6])],[(0,[z0,z1,z3,z836,z5,z6]),(0,[z544,z172,z2,z3,z5,z6])],[(0,[z48,z13,z3,z138,z5,z6]),(0,[z837,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z158,z6]),(0,[z51,z114,z2,z3,z5,z176]),(0,[z51,z47,z2,z3,z5,z6]),(0,[z51,z146,z2,z3,z5,z6]),(0,[z0,z13,z3,z838,z5,z6]),(0,[z1,z3,z839,z270,z5,z6])],[(0,[z48,z1,z2,z24,z5,z70]),(0,[z19,z0,z1,z3,z487,z6]),(0,[z0,z1,z3,z5,z840,z6])],[(0,[z48,z1,z2,z436,z5,z6]),(0,[z0,z1,z3,z35,z813,z6])],[(0,[z48,z19,z1,z3,z45,z6]),(0,[z40,z1,z2,z3,z676,z6]),(0,[z631,z0,z1,z108,z5,z6]),(0,[z0,z2,z3,z16,z286,z154])],[(0,[z486,z1,z585,z3,z5,z6]),(0,[z47,z1,z293,z3,z5,z6])],[(0,[z0,z1,z2,z3,z841,z6]),(0,[z0,z2,z3,z5,z722,z75])],[(0,[z123,z2,z3,z213,z5,z6]),(0,[z0,z42,z2,z3,z63,z6])],[(0,[z1,z427,z2,z44,z5,z6]),(0,[z48,z2,z13,z59,z5,z6]),(0,[z19,z157,z0,z1,z3,z6]),(0,[z0,z1,z2,z3,z842,z6]),(0,[z773,z1,z3,z35,z5,z6]),(0,[z275,z223,z2,z3,z5,z6])],[(0,[z19,z0,z1,z3,z563,z6]),(0,[z0,z1,z2,z24,z3,z387])],[(0,[z0,z1,z2,z3,z843,z6]),(0,[z1,z2,z3,z5,z6,z238]),(0,[z844,z1,z2,z3,z5,z6]),(0,[z1,z845,z44,z3,z5,z6]),(0,[z1,z2,z846,z3,z5,z6]),(0,[z0,z1,z54,z247,z5,z6]),(0,[z0,z847,z2,z3,z5,z6])],[(0,[z0,z1,z3,z550,z137,z6]),(0,[z116,z198,z2,z3,z5,z6]),(0,[z486,z328,z2,z3,z5,z6]),(0,[z47,z1,z2,z3,z387,z6])],[(0,[z0,z534,z2,z13,z5,z6]),(0,[z0,z2,z848,z3,z5,z6]),(0,[z19,z1,z3,z5,z6,z212])],[],[(0,[z0,z849,z2,z3,z5,z6]),(0,[z850,z2,z44,z3,z5,z6]),(0,[z1,z2,z73,z209,z221,z6])],[(0,[z1,z851,z44,z3,z5,z6]),(0,[z19,z0,z1,z5,z126,z6]),(0,[z852,z1,z2,z3,z5,z6])],[(0,[z19,z0,z314,z3,z5,z6])],[(0,[z374,z41,z2,z3,z5,z6]),(0,[z853,z1,z2,z3,z5,z6]),(0,[z0,z1,z606,z3,z35,z6])],[(0,[z51,z0,z3,z5,z6,z195])],[(0,[z40,z1,z2,z3,z619,z6]),(0,[z48,z1,z854,z3,z5,z6]),(0,[z71,z2,z13,z3,z213,z6]),(0,[z855,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z856,z3,z6])],[(0,[z0,z255,z2,z3,z550,z6]),(0,[z1,z2,z857,z3,z5,z6]),(0,[z19,z231,z1,z3,z5,z6])]],
   [[(0,[z0,z858,z2,z3,z5,z6]),(0,[z1,z2,z249,z44,z3,z5]),(0,[z1,z2,z216,z5,z6,z634]),(0,[z145,z0,z1,z54,z24,z5]),(0,[z0,z1,z3,z751,z5,z6]),(0,[z0,z1,z57,z73,z3,z6])],[(0,[z0,z3,z5,z6,z165,z227]),(0,[z0,z2,z3,z286,z5,z6]),(0,[z859,z0,z1,z3,z5,z6]),(0,[z0,z1,z35,z5,z64,z6]),(0,[z0,z860,z3,z286,z5,z6])],[(0,[z19,z0,z143,z3,z82,z6]),(0,[z0,z2,z861,z3,z5,z6]),(0,[z191,z1,z2,z3,z5,z450]),(0,[z51,z862,z2,z3,z5,z6]),(0,[z863,z1,z2,z3,z5,z6])],[(0,[z179,z1,z3,z5,z246,z6]),(0,[z123,z2,z3,z5,z6,z62]),(0,[z0,z2,z864,z3,z5,z6]),(0,[z0,z2,z3,z5,z865,z6]),(0,[z0,z3,z35,z5,z37,z6])],[(0,[z0,z1,z2,z3,z866,z6]),(0,[z0,z867,z2,z3,z5,z6]),(0,[z373,z1,z3,z35,z5,z6]),(0,[z0,z1,z3,z268,z868,z6])],[(0,[z19,z0,z1,z3,z649,z6]),(0,[z51,z0,z2,z3,z477,z6]),(1,[z0,z2,z869,z5,z6]),(0,[z870,z1,z3,z95,z5,z6])],[(0,[z243,z2,z44,z3,z5,z6]),(0,[z183,z48,z2,z3,z5,z75]),(0,[z0,z127,z3,z351,z5,z6]),(0,[z0,z2,z3,z268,z6,z277])],[],[(0,[z179,z1,z180,z3,z550,z6]),(0,[z0,z1,z871,z3,z5,z6]),(0,[z0,z105,z3,z5,z237,z6]),(0,[z19,z0,z93,z3,z5,z162]),(0,[z0,z1,z2,z24,z387,z5])],[(0,[z1,z44,z3,z838,z5,z6]),(0,[z51,z0,z53,z35,z5,z6]),(0,[z0,z872,z13,z3,z5,z6]),(0,[z157,z0,z83,z2,z3,z6]),(0,[z19,z0,z1,z426,z5,z6]),(0,[z0,z127,z3,z358,z5,z6]),(0,[z0,z1,z3,z16,z35,z154]),(0,[z1,z2,z873,z3,z5,z6])],[(0,[z48,z1,z2,z512,z5,z6]),(0,[z0,z136,z3,z138,z5,z6]),(0,[z204,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z3,z268,z6]),(0,[z0,z3,z5,z6,z371,z277])],[(0,[z91,z617,z1,z3,z5,z6]),(0,[z1,z171,z44,z3,z5,z6]),(0,[z1,z874,z44,z3,z5,z6]),(0,[z0,z152,z13,z3,z5,z6]),(0,[z875,z1,z2,z3,z5,z6])],[(0,[z0,z1,z3,z5,z876,z6]),(0,[z51,z0,z2,z3,z268,z6]),(0,[z877,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z878,z6]),(0,[z0,z879,z2,z3,z5,z6])],[(0,[z0,z2,z3,z5,z6,z880]),(0,[z0,z1,z2,z881,z5,z6])],[(0,[z48,z1,z57,z3,z5,z6]),(0,[z0,z1,z3,z5,z882,z6]),(0,[z81,z42,z2,z3,z5,z6]),(0,[z320,z0,z2,z3,z589,z6]),(0,[z19,z1,z2,z3,z384,z6])],[(0,[z1,z2,z883,z3,z5,z6]),(0,[z0,z2,z5,z126,z884,z6])],[(0,[z1,z125,z3,z5,z267,z6]),(0,[z51,z0,z585,z3,z5,z6]),(0,[z0,z1,z171,z3,z14,z6])],[(0,[z1,z534,z2,z44,z5,z6])],[(0,[z1,z885,z44,z3,z5,z6])],[(0,[z886,z1,z2,z3,z5,z6])],[(0,[z0,z1,z125,z3,z5,z6]),(0,[z0,z1,z94,z3,z35,z5])],[],[(0,[z58,z143,z2,z3,z5,z6])],[(0,[z0,z887,z2,z3,z5,z6]),(0,[z48,z255,z2,z3,z5,z6]),(0,[z335,z1,z44,z3,z5,z6]),(0,[z0,z3,z5,z888,z395,z6])],[(0,[z380,z21,z2,z3,z5,z6]),(0,[z76,z767,z2,z3,z5,z6]),(0,[z48,z461,z2,z3,z5,z6]),(0,[z0,z1,z889,z3,z5,z6]),(0,[z19,z114,z1,z3,z5,z176])],[(0,[z0,z83,z3,z35,z5,z6]),(0,[z0,z1,z55,z108,z5,z6])],[(0,[z0,z1,z2,z3,z890,z6]),(0,[z0,z22,z171,z3,z82,z6]),(0,[z103,z1,z3,z60,z5,z6]),(0,[z891,z1,z2,z3,z5,z6]),(0,[z892,z0,z2,z3,z5,z6])],[(0,[z0,z1,z893,z3,z5,z6]),(0,[z2,z13,z3,z5,z6,z212]),(0,[z0,z116,z55,z144,z5,z6]),(0,[z894,z0,z1,z3,z5,z6])],[(0,[z114,z1,z2,z3,z5,z176]),(0,[z51,z0,z2,z20,z5,z6])],[(0,[z231,z143,z2,z3,z5,z6]),(0,[z895,z0,z2,z3,z5,z6])],[(0,[z0,z2,z13,z73,z209,z6]),(0,[z231,z1,z2,z5,z167,z6]),(0,[z0,z1,z3,z5,z888,z6])],[(0,[z0,z1,z2,z3,z896,z6]),(0,[z48,z1,z2,z515,z5,z6]),(0,[z1,z2,z44,z3,z477,z6]),(0,[z0,z1,z2,z5,z897,z6]),(0,[z36,z0,z2,z13,z38,z6]),(0,[z0,z2,z3,z5,z898,z6]),(0,[z0,z899,z3,z188,z5,z6])]],
   [[(0,[z0,z334,z41,z3,z5,z6]),(0,[z1,z2,z3,z900,z5,z6]),(0,[z0,z127,z55,z3,z5,z6]),(0,[z19,z901,z1,z3,z5,z6]),(0,[z0,z3,z5,z6,z348,z195])],[(0,[z76,z2,z3,z274,z5,z6]),(0,[z1,z2,z3,z5,z902,z6]),(0,[z0,z2,z903,z3,z5,z6]),(0,[z0,z2,z904,z3,z5,z6]),(0,[z905,z1,z2,z397,z5,z6])],[(0,[z476,z143,z2,z3,z5,z6]),(0,[z906,z1,z2,z3,z5,z6]),(0,[z1,z2,z5,z167,z6,z634]),(0,[z2,z3,z5,z221,z395,z6])],[(0,[z39,z1,z2,z3,z5,z639]),(0,[z2,z44,z3,z5,z907,z6]),(0,[z0,z908,z3,z35,z5,z6]),(0,[z47,z1,z3,z5,z6,z371])],[(0,[z385,z2,z44,z3,z5,z6]),(0,[z0,z1,z397,z152,z5,z6]),(0,[z36,z0,z1,z2,z698,z6])],[(0,[z2,z44,z13,z3,z5,z6]),(0,[z0,z1,z3,z138,z5,z6]),(0,[z0,z2,z3,z5,z909,z6]),(1,[z0,z1,z293,z24,z5])],[(0,[z1,z2,z44,z3,z268,z6]),(0,[z752,z0,z1,z3,z80,z6]),(0,[z910,z0,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z911,z6]),(0,[z48,z1,z2,z5,z674,z6]),(0,[z244,z1,z44,z3,z5,z6])],[(0,[z335,z0,z1,z3,z16,z6])],[(0,[z48,z1,z2,z24,z5,z6]),(0,[z0,z2,z13,z3,z912,z6])],[(0,[z19,z41,z1,z3,z92,z6]),(0,[z51,z0,z3,z270,z5,z6]),(0,[z0,z2,z3,z5,z6,z348])],[(0,[z1,z2,z44,z5,z6,z253]),(0,[z0,z1,z2,z3,z591,z6]),(0,[z0,z1,z111,z3,z234,z6]),(0,[z203,z1,z3,z5,z137,z6]),(0,[z1,z2,z3,z913,z5,z6]),(0,[z51,z0,z111,z3,z35,z6]),(0,[z0,z914,z3,z35,z5,z6]),(0,[z0,z2,z397,z5,z6,z258])],[(0,[z48,z1,z2,z468,z5,z6]),(0,[z48,z1,z2,z397,z5,z6]),(0,[z915,z1,z2,z3,z5,z6]),(0,[z157,z0,z105,z1,z3,z6]),(0,[z146,z42,z2,z3,z5,z6]),(0,[z0,z13,z3,z916,z5,z6])],[(0,[z39,z1,z2,z3,z5,z31]),(0,[z203,z1,z3,z35,z5,z6]),(0,[z36,z19,z0,z13,z3,z6]),(0,[z544,z1,z2,z24,z5,z6]),(0,[z917,z0,z1,z3,z5,z6])],[(0,[z0,z1,z918,z3,z5,z6]),(0,[z919,z0,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z920])],[(0,[z48,z369,z2,z3,z5,z6]),(1,[z0,z921,z3,z5,z6]),(0,[z275,z2,z13,z3,z5,z6]),(0,[z218,z93,z2,z3,z5,z6]),(0,[z0,z1,z922,z3,z5,z6]),(0,[z1,z111,z2,z3,z95,z6])],[(0,[z0,z923,z2,z3,z5,z6]),(0,[z51,z3,z35,z5,z246,z6]),(0,[z231,z22,z2,z3,z5,z6])],[(0,[z51,z19,z0,z3,z337,z6]),(0,[z19,z0,z1,z3,z477,z6])],[(0,[z48,z334,z1,z3,z5,z6]),(0,[z51,z19,z0,z3,z250,z6]),(0,[z19,z0,z22,z3,z82,z6]),(0,[z0,z385,z2,z397,z5,z6])],[],[(0,[z924,z1,z2,z3,z5,z6]),(0,[z81,z1,z2,z3,z159,z6]),(0,[z0,z1,z925,z3,z5,z6]),(0,[z0,z1,z926,z3,z5,z6])],[(0,[z76,z2,z3,z5,z305,z6]),(0,[z1,z180,z3,z80,z5,z6]),(0,[z124,z48,z2,z3,z5,z6]),(0,[z0,z1,z3,z927,z5,z6]),(0,[z51,z102,z0,z3,z5,z6]),(0,[z0,z1,z73,z35,z209,z6])],[(0,[z1,z364,z44,z3,z5,z6]),(0,[z0,z776,z2,z3,z5,z6]),(0,[z0,z1,z2,z928,z5,z6]),(0,[z0,z1,z5,z126,z6,z165]),(0,[z929,z0,z1,z3,z5,z6])],[],[(0,[z0,z49,z172,z3,z5,z6]),(0,[z930,z2,z13,z3,z5,z6])],[(0,[z48,z1,z2,z94,z3,z5]),(0,[z0,z1,z3,z5,z6,z931]),(0,[z0,z1,z932,z3,z5,z6]),(0,[z933,z1,z2,z3,z5,z6]),(0,[z0,z83,z2,z3,z477,z6]),(0,[z0,z1,z2,z5,z934,z6]),(0,[z0,z1,z2,z3,z428,z6]),(0,[z0,z127,z3,z34,z5,z6])],[(0,[z103,z1,z180,z3,z5,z6]),(0,[z51,z0,z46,z2,z24,z5]),(0,[z0,z1,z3,z188,z5,z6])],[(0,[z21,z123,z2,z3,z5,z6]),(0,[z0,z1,z935,z3,z5,z6]),(0,[z222,z2,z13,z3,z5,z6]),(0,[z0,z2,z3,z936,z5,z6])],[(0,[z0,z937,z2,z3,z5,z6]),(0,[z938,z1,z2,z3,z5,z6])],[(0,[z380,z0,z2,z13,z5,z6]),(0,[z1,z125,z3,z5,z176,z6]),(0,[z124,z2,z3,z5,z6,z87]),(0,[z939,z1,z3,z188,z5,z6])],[(0,[z19,z1,z44,z3,z250,z6]),(0,[z242,z2,z44,z3,z5,z6]),(0,[z51,z2,z5,z70,z528,z6]),(0,[z0,z2,z13,z3,z150,z6]),(0,[z1,z940,z2,z3,z5,z6])],[(0,[z0,z2,z3,z700,z45,z6]),(0,[z241,z41,z2,z3,z5,z6]),(0,[z218,z1,z364,z3,z5,z6]),(0,[z0,z2,z5,z64,z6,z258]),(0,[z335,z0,z153,z3,z5,z6])]],
   [[(0,[z48,z1,z2,z3,z16,z154]),(0,[z941,z2,z44,z3,z5,z6]),(0,[z19,z0,z1,z942,z5,z6])],[(0,[z0,z2,z3,z5,z943,z6]),(0,[z0,z1,z2,z591,z126,z6]),(0,[z0,z1,z944,z3,z5,z6]),(1,[z19,z1,z3,z246,z6])],[(0,[z0,z1,z3,z60,z550,z6]),(0,[z564,z133,z2,z3,z5,z6]),(0,[z945,z1,z2,z3,z5,z6]),(0,[z0,z314,z2,z5,z70,z6])],[(0,[z0,z1,z946,z3,z5,z6]),(0,[z0,z334,z1,z5,z167,z6]),(0,[z1,z2,z94,z3,z5,z8])],[(0,[z48,z1,z3,z5,z6,z371]),(0,[z0,z127,z42,z3,z5,z6]),(1,[z947,z0,z1,z3,z6]),(0,[z19,z0,z3,z45,z6,z75]),(0,[z36,z0,z1,z2,z618,z6])],[(0,[z69,z239,z2,z44,z5,z6]),(0,[z219,z19,z1,z3,z92,z6]),(0,[z0,z1,z3,z5,z948,z6]),(0,[z0,z925,z13,z3,z5,z6]),(0,[z0,z1,z2,z209,z5,z289]),(0,[z0,z1,z949,z3,z5,z6])],[(0,[z0,z1,z3,z868,z5,z6])],[(0,[z767,z143,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z950])],[(0,[z183,z0,z2,z216,z5,z75]),(0,[z951,z1,z2,z3,z5,z6])],[(0,[z19,z0,z1,z3,z384,z6]),(0,[z0,z1,z952,z3,z5,z6])],[(0,[z0,z49,z435,z3,z5,z6]),(0,[z0,z2,z216,z13,z5,z6]),(0,[z0,z2,z24,z13,z5,z25]),(0,[z0,z314,z3,z35,z5,z6])],[(0,[z2,z44,z3,z5,z6,z277]),(0,[z0,z953,z2,z3,z5,z6]),(0,[z0,z1,z2,z428,z64,z6]),(0,[z0,z1,z2,z3,z5,z954])],[(0,[z103,z1,z2,z3,z5,z6]),(0,[z0,z1,z955,z3,z5,z6]),(0,[z19,z1,z3,z5,z221,z6]),(0,[z36,z0,z2,z37,z38,z6])],[],[(0,[z0,z1,z3,z234,z421,z6]),(0,[z40,z2,z13,z3,z92,z6]),(0,[z231,z123,z2,z3,z5,z6])],[(0,[z36,z19,z0,z1,z38,z6]),(0,[z0,z1,z262,z3,z358,z5])],[(0,[z0,z66,z2,z24,z5,z6]),(0,[z0,z293,z13,z3,z5,z6]),(0,[z0,z1,z3,z956,z5,z6]),(0,[z0,z1,z2,z3,z957,z6])],[(0,[z0,z1,z2,z3,z958,z6]),(0,[z0,z46,z13,z3,z5,z137]),(0,[z204,z1,z2,z3,z14,z6])],[(0,[z48,z1,z2,z532,z3,z5]),(0,[z959,z0,z2,z3,z5,z6]),(0,[z51,z0,z2,z5,z398,z6]),(0,[z19,z0,z1,z24,z5,z25])],[(0,[z48,z461,z2,z5,z70,z6])],[(0,[z960,z1,z2,z3,z5,z6]),(0,[z0,z1,z961,z3,z5,z6]),(0,[z0,z1,z2,z3,z962,z6])],[(0,[z340,z0,z443,z3,z5,z6]),(0,[z963,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z964,z5,z6]),(0,[z48,z1,z3,z5,z6,z74]),(0,[z0,z1,z965,z3,z5,z6])],[(0,[z783,z0,z1,z3,z5,z6]),(0,[z44,z13,z3,z35,z5,z6]),(0,[z71,z1,z2,z3,z236,z6]),(0,[z51,z194,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z966])],[(0,[z0,z1,z55,z152,z5,z6]),(0,[z19,z0,z1,z3,z14,z6])],[(0,[z119,z1,z2,z3,z213,z6]),(0,[z76,z146,z2,z3,z5,z6]),(0,[z2,z44,z3,z5,z967,z6]),(0,[z968,z1,z2,z3,z5,z6]),(0,[z969,z1,z2,z3,z5,z6])],[(0,[z0,z1,z851,z3,z5,z6]),(0,[z51,z19,z0,z3,z213,z6]),(0,[z19,z0,z1,z3,z63,z6])],[(0,[z19,z0,z66,z3,z5,z6]),(0,[z51,z0,z2,z24,z5,z319]),(0,[z204,z22,z2,z3,z82,z6])],[(0,[z48,z153,z2,z3,z5,z6]),(0,[z0,z970,z13,z3,z5,z6]),(0,[z0,z1,z2,z971,z5,z6])],[(0,[z0,z1,z2,z3,z972,z6]),(0,[z0,z1,z72,z3,z213,z6]),(0,[z0,z2,z13,z3,z159,z6]),(0,[z19,z103,z1,z3,z35,z6]),(0,[z385,z2,z3,z5,z6,z238]),(0,[z973,z0,z1,z3,z5,z6])],[(0,[z91,z1,z61,z3,z5,z6]),(0,[z0,z1,z2,z3,z974,z6]),(0,[z51,z975,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z162,z577]),(0,[z19,z0,z976,z3,z5,z6])],[(0,[z288,z0,z2,z3,z5,z6]),(0,[z325,z1,z90,z3,z5,z6]),(0,[z114,z1,z3,z35,z5,z176]),(0,[z977,z1,z2,z5,z64,z6]),(0,[z978,z1,z2,z3,z5,z6])]],
   [[(0,[z979,z1,z2,z3,z5,z6]),(0,[z0,z385,z3,z60,z5,z6]),(0,[z2,z3,z95,z286,z5,z6])],[(0,[z980,z0,z1,z3,z5,z6])],[(0,[z641,z1,z180,z3,z5,z6]),(0,[z0,z1,z180,z3,z550,z6]),(0,[z183,z146,z2,z3,z5,z75]),(0,[z981,z0,z2,z3,z5,z6])],[(0,[z19,z0,z49,z3,z45,z6]),(0,[z145,z0,z1,z3,z5,z190])],[(0,[z1,z2,z216,z44,z5,z6]),(0,[z1,z2,z24,z44,z5,z25]),(0,[z0,z2,z739,z3,z5,z6]),(0,[z982,z0,z1,z3,z5,z6]),(0,[z0,z1,z983,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z984]),(0,[z0,z1,z9,z3,z5,z6])],[(0,[z0,z72,z13,z3,z5,z6]),(0,[z424,z1,z3,z35,z5,z6]),(0,[z0,z1,z2,z3,z985,z6])],[(0,[z19,z1,z44,z3,z213,z6]),(0,[z51,z0,z9,z3,z5,z6]),(0,[z0,z986,z2,z3,z5,z6])],[(0,[z19,z0,z1,z3,z660,z6]),(0,[z1,z111,z44,z3,z35,z6]),(0,[z987,z1,z2,z3,z5,z6])],[(0,[z0,z116,z2,z24,z5,z6])],[(0,[z19,z988,z1,z3,z5,z6])],[(0,[z0,z2,z576,z13,z5,z6]),(0,[z0,z1,z970,z3,z5,z6]),(0,[z989,z1,z2,z3,z5,z6]),(0,[z124,z0,z2,z24,z5,z6])],[(0,[z531,z1,z317,z3,z5,z6]),(0,[z19,z0,z3,z286,z5,z6])],[(0,[z1,z2,z3,z5,z6,z990]),(0,[z1,z2,z44,z5,z398,z6]),(0,[z0,z139,z132,z3,z5,z6])],[(0,[z48,z1,z2,z109,z5,z6]),(0,[z1,z2,z625,z44,z5,z6]),(0,[z19,z0,z13,z3,z92,z6]),(0,[z0,z991,z1,z3,z5,z6]),(0,[z36,z19,z0,z1,z73,z6]),(0,[z0,z1,z293,z3,z387,z6])],[(0,[z1,z2,z5,z126,z528,z6]),(0,[z0,z1,z2,z5,z992,z6])],[(0,[z179,z1,z317,z3,z5,z6]),(0,[z0,z2,z3,z5,z993,z6]),(0,[z0,z223,z2,z3,z16,z154])],[(0,[z0,z2,z3,z994,z5,z6]),(0,[z0,z1,z995,z3,z5,z6]),(0,[z0,z651,z2,z13,z5,z6]),(0,[z2,z13,z3,z5,z221,z6]),(0,[z0,z15,z2,z3,z704,z6])],[(0,[z36,z19,z1,z44,z3,z6]),(0,[z51,z2,z3,z506,z5,z6]),(0,[z107,z2,z3,z432,z5,z6])],[(0,[z0,z41,z139,z3,z5,z6]),(0,[z996,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z997,z5,z6])],[(0,[z19,z40,z1,z3,z92,z6]),(0,[z0,z1,z2,z390,z167,z6])],[(0,[z0,z1,z998,z3,z5,z6]),(0,[z0,z1,z2,z3,z550,z6])],[(0,[z19,z407,z1,z3,z213,z6]),(0,[z0,z2,z3,z432,z5,z6]),(0,[z51,z0,z2,z396,z5,z6]),(0,[z0,z999,z2,z3,z5,z6])],[(0,[z231,z41,z2,z3,z5,z6]),(0,[z1000,z0,z1,z3,z5,z6]),(0,[z1,z125,z3,z5,z92,z6]),(0,[z0,z724,z2,z3,z5,z6]),(0,[z51,z0,z2,z3,z1001,z6]),(0,[z0,z13,z3,z5,z6,z371]),(0,[z0,z2,z13,z3,z404,z6]),(0,[z0,z1,z2,z3,z5,z1002]),(0,[z0,z1003,z3,z35,z5,z6])],[(0,[z19,z21,z0,z3,z45,z6]),(0,[z51,z2,z3,z384,z5,z6]),(0,[z0,z2,z1004,z3,z5,z6])],[(0,[z0,z1,z2,z3,z1005,z6]),(0,[z1,z2,z44,z3,z1006,z6]),(0,[z13,z3,z35,z5,z246,z6])],[(0,[z21,z2,z3,z5,z593,z6]),(0,[z0,z49,z3,z5,z667,z6]),(0,[z0,z105,z42,z3,z159,z6]),(0,[z0,z15,z2,z3,z45,z6])],[(0,[z21,z218,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z1007,z6]),(0,[z76,z391,z2,z3,z5,z6]),(0,[z0,z3,z1008,z270,z5,z6]),(0,[z0,z1,z73,z270,z209,z6])],[(0,[z48,z1,z2,z12,z24,z5])],[(0,[z0,z1,z2,z1009,z5,z6])],[(0,[z51,z19,z0,z24,z5,z6]),(0,[z0,z1,z2,z404,z167,z6]),(0,[z1,z1010,z2,z3,z5,z6]),(0,[z1011,z1,z2,z3,z5,z6])],[(0,[z48,z19,z13,z3,z5,z6]),(0,[z19,z0,z1012,z3,z5,z6]),(0,[z19,z0,z1,z5,z398,z6]),(0,[z1,z2,z1013,z3,z5,z6]),(0,[z0,z2,z3,z5,z1014,z6])],[(0,[z0,z1,z3,z997,z390,z6]),(0,[z0,z937,z3,z35,z5,z6]),(0,[z938,z1,z3,z35,z5,z6])]],
   [[(0,[z102,z0,z1,z3,z5,z6]),(0,[z1,z2,z3,z5,z1015,z6]),(0,[z0,z1016,z13,z3,z5,z6]),(0,[z0,z1017,z2,z3,z5,z6])],[(0,[z0,z1,z3,z5,z6,z1018]),(0,[z1,z54,z44,z60,z5,z6]),(0,[z1,z2,z3,z5,z176,z50]),(0,[z19,z169,z1,z3,z5,z6])],[(0,[z752,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z1019,z5,z6])],[(0,[z0,z1,z2,z5,z1020,z6]),(0,[z1,z2,z331,z3,z346,z6]),(0,[z0,z1,z2,z5,z1021,z6]),(0,[z0,z1,z3,z5,z311,z6]),(0,[z0,z139,z3,z5,z162,z6]),(0,[z19,z194,z1,z3,z5,z6]),(0,[z103,z1,z3,z5,z246,z6]),(0,[z1022,z1,z2,z3,z5,z6])],[(0,[z51,z2,z44,z3,z5,z6]),(0,[z930,z13,z3,z138,z5,z6]),(0,[z0,z15,z2,z3,z740,z6]),(0,[z0,z1,z397,z60,z5,z6]),(0,[z0,z1,z55,z3,z150,z6]),(0,[z122,z2,z3,z5,z6,z258]),(0,[z0,z1,z3,z268,z6,z371])],[(0,[z19,z76,z0,z3,z45,z6]),(0,[z48,z1,z2,z696,z5,z6]),(0,[z0,z1,z3,z1023,z591,z6]),(0,[z0,z1,z55,z2,z532,z5]),(0,[z1,z2,z397,z5,z6,z238]),(0,[z1024,z0,z1,z3,z5,z6])],[(0,[z48,z1,z44,z80,z5,z6]),(0,[z39,z1,z3,z5,z165,z62]),(0,[z0,z15,z2,z3,z286,z6]),(0,[z145,z0,z3,z5,z258,z65]),(0,[z1025,z1,z2,z3,z5,z6])],[(0,[z51,z0,z2,z420,z5,z6]),(0,[z0,z1,z2,z750,z5,z6]),(0,[z1,z2,z426,z44,z5,z6]),(0,[z0,z2,z3,z5,z6,z1026])],[(0,[z0,z3,z821,z80,z5,z6]),(0,[z0,z49,z623,z3,z5,z6]),(0,[z0,z1027,z13,z3,z5,z6]),(0,[z0,z13,z3,z5,z6,z74])],[(0,[z48,z1,z2,z681,z5,z6]),(0,[z733,z1,z152,z3,z5,z6])],[(0,[z0,z1028,z2,z3,z5,z6]),(0,[z153,z2,z44,z3,z5,z6]),(0,[z1,z2,z3,z213,z6,z693]),(0,[z39,z123,z2,z3,z5,z62]),(0,[z0,z42,z921,z3,z5,z6]),(0,[z145,z0,z1,z3,z150,z6]),(0,[z1,z2,z426,z5,z6,z212])],[(0,[z36,z51,z48,z2,z5,z6]),(0,[z288,z0,z2,z5,z126,z6])],[(0,[z48,z1,z2,z3,z5,z6]),(0,[z1,z995,z44,z3,z5,z6]),(0,[z0,z1,z845,z3,z5,z6]),(0,[z1029,z0,z1,z3,z5,z6]),(0,[z145,z203,z1,z3,z5,z6]),(0,[z51,z241,z2,z3,z5,z6]),(0,[z335,z0,z13,z3,z5,z6]),(0,[z146,z2,z3,z82,z5,z6]),(0,[z19,z0,z1030,z3,z5,z6])],[(0,[z1,z2,z3,z5,z6,z87]),(0,[z71,z369,z2,z3,z213,z6])],[(0,[z48,z1,z2,z3,z421,z6]),(0,[z1031,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z1032,z6]),(0,[z0,z1,z2,z73,z526,z6]),(0,[z1,z2,z1033,z3,z5,z6])],[(0,[z2,z44,z3,z821,z5,z6]),(0,[z19,z0,z1,z3,z67,z6]),(0,[z0,z13,z3,z1034,z5,z6]),(0,[z19,z0,z1,z3,z454,z6])],[(0,[z544,z1,z2,z3,z5,z6]),(0,[z157,z1,z2,z3,z506,z6])],[(0,[z43,z1,z2,z3,z26,z6]),(0,[z0,z2,z13,z5,z6,z671])],[(0,[z19,z0,z3,z5,z423,z6]),(0,[z0,z1,z2,z67,z126,z6]),(0,[z0,z385,z2,z3,z5,z6]),(0,[z218,z42,z2,z3,z5,z6]),(0,[z0,z1,z1035,z3,z5,z6]),(0,[z1036,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z1037,z6]),(0,[z0,z1,z2,z24,z247,z5])],[(0,[z0,z1038,z2,z3,z5,z6]),(0,[z1,z1039,z44,z3,z5,z6]),(0,[z1,z44,z3,z5,z6,z371]),(0,[z0,z1040,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z14,z456])],[(0,[z0,z1,z2,z1041,z3,z5]),(0,[z0,z2,z3,z1042,z5,z6]),(0,[z19,z0,z509,z1,z3,z6]),(0,[z19,z0,z3,z5,z6,z348])],[(0,[z48,z1,z2,z5,z197,z6]),(0,[z0,z1,z2,z73,z339,z6])],[(0,[z0,z1,z2,z3,z1043,z6]),(0,[z0,z1,z1044,z3,z5,z6]),(0,[z0,z42,z364,z3,z5,z6]),(0,[z1045,z1,z2,z3,z5,z6])],[],[(0,[z51,z486,z2,z3,z5,z6]),(0,[z204,z2,z13,z3,z5,z6])],[(0,[z48,z1,z2,z205,z5,z6]),(0,[z48,z1046,z2,z3,z5,z6]),(0,[z48,z1,z2,z3,z390,z6]),(0,[z1,z2,z3,z95,z5,z6]),(0,[z0,z105,z3,z432,z5,z6]),(0,[z1,z2,z5,z64,z6,z238])],[(0,[z114,z1,z2,z3,z5,z658]),(0,[z51,z0,z152,z3,z5,z6]),(0,[z0,z2,z1047,z3,z5,z6])],[(0,[z1,z1048,z44,z3,z5,z6]),(0,[z0,z2,z1049,z3,z5,z6]),(0,[z145,z122,z1,z3,z5,z6])],[(0,[z244,z0,z13,z3,z5,z6]),(0,[z1050,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z1051,z5,z6])],[(0,[z19,z76,z1,z3,z213,z6]),(0,[z0,z1,z3,z5,z6,z1052]),(0,[z0,z1,z2,z5,z167,z6]),(0,[z947,z0,z1,z2,z3,z6])],[(0,[z48,z1053,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1054])],[(0,[z41,z369,z2,z3,z5,z6]),(0,[z71,z1,z2,z256,z5,z6]),(0,[z51,z0,z2,z5,z167,z6])]],
   [[(0,[z1,z767,z2,z3,z5,z6])],[(0,[z1,z2,z44,z420,z5,z6])],[(0,[z288,z0,z3,z35,z5,z6]),(0,[z0,z1055,z2,z3,z5,z6]),(0,[z145,z0,z1,z397,z3,z5])],[(0,[z1,z2,z3,z5,z6,z634]),(0,[z0,z1,z2,z1056,z5,z6]),(0,[z1,z2,z44,z750,z5,z6]),(0,[z0,z1,z55,z3,z159,z6])],[(0,[z102,z1,z143,z3,z5,z6]),(0,[z1057,z0,z1,z3,z5,z6]),(0,[z1,z1058,z44,z3,z5,z6]),(0,[z93,z2,z44,z3,z5,z162]),(0,[z145,z1,z44,z3,z5,z65])],[(0,[z1,z44,z3,z5,z6,z74]),(0,[z1059,z1,z2,z3,z5,z6]),(0,[z1,z2,z1060,z3,z5,z6]),(0,[z0,z385,z2,z3,z428,z6])],[(0,[z0,z1,z1061,z3,z5,z6]),(0,[z1,z3,z5,z234,z246,z6]),(0,[z47,z1,z2,z5,z70,z6])],[(0,[z1,z2,z3,z5,z8,z6]),(0,[z1,z2,z3,z5,z6,z1062]),(0,[z127,z2,z3,z5,z246,z6])],[(0,[z48,z19,z1,z3,z213,z6])],[(0,[z145,z0,z1,z3,z159,z6]),(0,[z0,z3,z35,z5,z769,z6])],[(0,[z194,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z97,z6])],[(0,[z215,z19,z0,z13,z3,z6]),(0,[z2,z13,z3,z5,z1063,z6]),(0,[z0,z2,z13,z3,z16,z154]),(0,[z36,z19,z0,z1,z20,z6]),(0,[z0,z3,z35,z5,z1064,z6]),(0,[z0,z1065,z2,z3,z5,z6]),(0,[z169,z1,z2,z3,z16,z154])],[(0,[z0,z1066,z2,z3,z5,z6]),(0,[z102,z0,z1,z5,z126,z6]),(0,[z0,z1,z3,z16,z195,z154])],[(0,[z19,z0,z1,z3,z370,z6]),(0,[z288,z0,z3,z5,z6,z165])],[(0,[z0,z49,z655,z3,z5,z6]),(0,[z1,z2,z3,z346,z92,z6]),(0,[z19,z0,z3,z82,z45,z6]),(0,[z47,z1,z3,z35,z5,z6]),(0,[z0,z1,z24,z152,z5,z25])],[(0,[z19,z218,z1,z3,z5,z6]),(0,[z0,z3,z35,z5,z343,z6])],[(0,[z0,z1067,z2,z3,z5,z6]),(0,[z51,z0,z2,z3,z1068,z6]),(0,[z19,z0,z2,z3,z237,z6])],[(0,[z0,z1,z3,z5,z6,z1069])],[(0,[z588,z143,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1070]),(0,[z218,z1,z171,z3,z5,z6]),(0,[z0,z1,z1071,z3,z5,z6])],[(0,[z48,z1,z3,z1072,z5,z6]),(0,[z48,z1,z24,z152,z5,z6]),(0,[z0,z1073,z2,z3,z5,z6]),(0,[z51,z0,z89,z24,z5,z6]),(0,[z1074,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z1075,z6]),(0,[z40,z1,z2,z3,z1076,z6]),(0,[z0,z2,z1077,z3,z5,z6])],[(0,[z51,z1078,z2,z3,z5,z6]),(0,[z996,z1,z3,z35,z5,z6])],[(0,[z0,z139,z3,z274,z5,z6]),(0,[z0,z1,z3,z1079,z5,z6])],[(0,[z19,z0,z1,z3,z542,z6]),(0,[z0,z1080,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1081]),(0,[z2,z3,z5,z6,z258,z238])],[(0,[z48,z1,z2,z5,z126,z6]),(0,[z19,z241,z1,z3,z5,z6])],[(0,[z1082,z48,z2,z3,z5,z6]),(0,[z1,z2,z44,z5,z167,z6]),(0,[z0,z15,z2,z3,z657,z6]),(0,[z1083,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z35,z5,z1002])],[(0,[z0,z1,z2,z3,z1084,z6])],[(0,[z48,z1,z2,z259,z5,z6]),(0,[z0,z1,z3,z1085,z5,z6]),(0,[z0,z49,z23,z3,z5,z6]),(0,[z0,z223,z2,z3,z5,z6]),(0,[z0,z1,z144,z5,z161,z6])],[(0,[z0,z15,z3,z35,z45,z6]),(0,[z0,z22,z2,z3,z390,z6])],[(0,[z1,z143,z2,z256,z5,z6]),(0,[z0,z1,z2,z3,z16,z399]),(0,[z0,z1,z2,z3,z5,z1086])],[(0,[z0,z1,z3,z5,z1087,z6])],[(0,[z1088,z1,z2,z3,z5,z6]),(0,[z1089,z2,z13,z3,z5,z6]),(0,[z0,z1,z3,z428,z188,z6])]],
   [[(0,[z0,z2,z3,z5,z6,z1090]),(0,[z1,z125,z3,z80,z5,z6]),(0,[z0,z2,z3,z1091,z5,z6]),(0,[z0,z1,z2,z5,z1092,z6]),(0,[z1,z2,z3,z1093,z5,z6]),(0,[z0,z1,z3,z5,z6,z1094]),(0,[z0,z1095,z2,z3,z5,z6]),(0,[z980,z0,z1,z24,z3,z6])],[(0,[z1,z1096,z2,z3,z5,z6]),(0,[z51,z0,z2,z108,z5,z6]),(0,[z146,z15,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z1097,z6]),(0,[z36,z0,z1,z57,z3,z6])],[(0,[z1,z3,z384,z35,z5,z6])],[],[(0,[z19,z486,z1,z3,z5,z6]),(0,[z0,z1,z293,z24,z3,z5]),(0,[z0,z1,z1098,z3,z5,z6])],[(0,[z0,z239,z2,z3,z5,z6]),(0,[z157,z0,z49,z1,z3,z6]),(0,[z0,z1,z1099,z3,z5,z6])],[],[(0,[z48,z1,z2,z5,z70,z6]),(0,[z48,z1,z2,z426,z5,z6]),(0,[z39,z242,z2,z3,z5,z62]),(0,[z169,z153,z2,z3,z5,z6])],[(0,[z752,z0,z1,z3,z5,z6])],[(0,[z39,z1,z2,z3,z5,z233]),(0,[z69,z1,z44,z80,z5,z6]),(0,[z19,z0,z1,z3,z300,z6])],[(0,[z1,z11,z2,z44,z5,z6]),(0,[z1,z2,z44,z3,z1068,z6]),(0,[z19,z0,z718,z3,z5,z6])],[(0,[z0,z2,z3,z5,z1100,z6]),(0,[z1101,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z5,z167,z6])],[(0,[z0,z1,z2,z3,z823,z6]),(0,[z0,z1102,z2,z3,z5,z6]),(0,[z1103,z1,z2,z3,z5,z6]),(0,[z19,z0,z330,z1,z3,z6]),(0,[z0,z1,z1104,z3,z5,z6]),(0,[z1,z2,z1105,z3,z5,z6]),(0,[z122,z1,z3,z35,z5,z6]),(0,[z314,z2,z3,z5,z221,z6])],[(0,[z0,z123,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z227]),(0,[z0,z2,z1106,z3,z5,z6]),(0,[z0,z1,z3,z1107,z5,z6]),(0,[z19,z0,z1,z3,z305,z6])],[(0,[z0,z22,z2,z3,z540,z6]),(0,[z0,z49,z1,z532,z3,z5]),(0,[z0,z1,z3,z150,z137,z6])],[(0,[z1,z222,z2,z3,z5,z6]),(0,[z48,z1,z3,z35,z5,z6]),(0,[z0,z1,z1108,z3,z5,z6]),(0,[z39,z1,z2,z256,z5,z62]),(0,[z275,z1,z2,z3,z16,z154])],[(0,[z288,z143,z2,z3,z5,z6]),(0,[z19,z1,z180,z3,z92,z6]),(0,[z0,z1,z2,z1109,z3,z5]),(0,[z438,z0,z1,z3,z5,z525]),(0,[z19,z0,z1,z3,z14,z16]),(0,[z0,z1,z94,z3,z5,z189])],[(0,[z0,z1110,z2,z3,z5,z6]),(0,[z0,z49,z3,z138,z5,z6]),(0,[z0,z1,z2,z3,z1111,z6]),(0,[z1,z2,z3,z1112,z5,z6]),(0,[z1,z2,z3,z5,z1113,z6]),(0,[z0,z1,z3,z5,z761,z65])],[(0,[z0,z1114,z2,z3,z5,z6])],[(0,[z48,z1,z2,z3,z832,z6]),(0,[z51,z0,z2,z3,z1111,z6]),(0,[z51,z0,z2,z378,z5,z6])],[(0,[z461,z2,z44,z3,z5,z6]),(1,[z19,z0,z3,z286,z6])],[(0,[z19,z0,z1,z3,z4,z6]),(0,[z145,z0,z1,z96,z3,z5]),(0,[z103,z1,z111,z3,z35,z6]),(0,[z1,z1115,z152,z3,z5,z6]),(0,[z47,z1,z2,z3,z268,z6])],[(0,[z0,z1,z3,z35,z168,z6])],[(0,[z0,z1,z3,z80,z5,z6]),(0,[z203,z105,z42,z3,z5,z6]),(0,[z0,z1,z1027,z3,z5,z6]),(0,[z241,z2,z3,z5,z45,z6]),(0,[z0,z2,z3,z5,z1116,z6])],[(0,[z103,z1,z61,z3,z5,z6]),(0,[z0,z2,z3,z432,z477,z6]),(0,[z103,z3,z35,z5,z237,z6])],[(0,[z51,z0,z3,z80,z5,z6]),(0,[z0,z1,z889,z3,z67,z6]),(0,[z0,z334,z13,z3,z5,z6]),(0,[z0,z1,z54,z249,z60,z5]),(0,[z19,z1,z3,z506,z5,z6])],[(0,[z1117,z1,z2,z3,z5,z6]),(0,[z51,z157,z0,z2,z3,z6])],[(1,[z19,z0,z3,z237,z6]),(0,[z0,z1,z2,z209,z552,z6])],[(0,[z0,z156,z2,z3,z5,z6])],[(0,[z336,z41,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z246,z6]),(0,[z0,z1,z2,z3,z1118,z6]),(0,[z1,z2,z3,z5,z1119,z6]),(0,[z0,z2,z908,z3,z5,z6]),(0,[z0,z3,z1120,z286,z5,z6]),(0,[z1,z2,z3,z5,z1121,z6])],[(0,[z753,z19,z0,z3,z5,z6]),(0,[z19,z0,z1,z30,z3,z16])],[(0,[z48,z85,z1,z3,z5,z6]),(0,[z1,z475,z2,z3,z92,z6])]],
   [[(0,[z1122,z0,z2,z3,z5,z6]),(0,[z51,z19,z0,z3,z5,z6])],[],[(0,[z1,z125,z44,z3,z5,z6])],[(0,[z231,z1,z2,z3,z404,z6]),(0,[z36,z19,z0,z1,z24,z6]),(0,[z145,z0,z1,z397,z5,z6])],[(0,[z0,z1123,z2,z3,z5,z6]),(0,[z51,z0,z293,z3,z5,z6])],[(0,[z91,z134,z13,z3,z5,z6]),(0,[z0,z1,z1124,z3,z5,z6]),(0,[z194,z1,z2,z5,z70,z6])],[(0,[z19,z0,z1,z3,z235,z6]),(0,[z19,z0,z13,z3,z82,z6])],[(0,[z48,z1,z3,z5,z6,z195]),(0,[z0,z1,z2,z1125,z5,z6]),(0,[z1,z3,z35,z5,z1126,z6])],[(0,[z127,z44,z3,z35,z5,z6]),(0,[z0,z1,z3,z5,z6,z1127]),(0,[z19,z0,z3,z82,z162,z6])],[(0,[z1,z2,z3,z676,z5,z62]),(0,[z2,z3,z5,z6,z87,z277]),(0,[z0,z1,z3,z1128,z5,z6])],[(0,[z1,z2,z750,z59,z5,z6]),(0,[z71,z1,z2,z3,z213,z6]),(0,[z0,z1,z2,z3,z1129,z6]),(0,[z0,z2,z216,z5,z45,z6]),(0,[z1,z2,z1130,z3,z5,z6])],[(0,[z51,z19,z0,z3,z82,z6]),(0,[z1,z3,z35,z5,z6,z634])],[(0,[z48,z858,z2,z3,z5,z6]),(0,[z0,z2,z3,z1131,z5,z6])],[(0,[z0,z139,z361,z3,z5,z6]),(0,[z19,z0,z1,z3,z691,z6]),(0,[z1132,z0,z2,z3,z5,z6]),(0,[z194,z1,z3,z35,z5,z6]),(0,[z0,z2,z1133,z3,z5,z6]),(0,[z1,z2,z1115,z3,z5,z6])],[(0,[z886,z51,z2,z3,z5,z6]),(0,[z51,z2,z3,z5,z528,z6]),(0,[z51,z0,z85,z3,z5,z6]),(0,[z19,z1,z1134,z3,z5,z6]),(0,[z0,z1,z9,z3,z14,z6])],[(0,[z48,z1,z2,z3,z477,z6])],[(0,[z335,z0,z1,z3,z16,z154])],[(0,[z0,z2,z3,z5,z6,z1135])],[(0,[z288,z102,z0,z3,z5,z6]),(0,[z145,z51,z0,z2,z24,z5]),(0,[z218,z2,z3,z82,z5,z6])],[(0,[z51,z0,z2,z260,z5,z6]),(0,[z48,z314,z2,z3,z5,z6]),(0,[z1136,z0,z2,z3,z5,z6]),(0,[z107,z2,z13,z3,z5,z6]),(0,[z0,z521,z2,z3,z45,z6]),(0,[z19,z0,z3,z35,z237,z6]),(0,[z0,z1067,z3,z35,z5,z6])],[(0,[z1137,z0,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z1138,z6]),(0,[z105,z42,z44,z3,z5,z6]),(0,[z0,z2,z3,z5,z907,z6]),(1,[z0,z1,z1139,z5,z6])],[(0,[z0,z3,z35,z5,z423,z6]),(0,[z1140,z1,z2,z3,z5,z6]),(0,[z51,z0,z2,z609,z5,z6])],[(0,[z51,z0,z2,z3,z1138,z6]),(0,[z204,z1,z364,z3,z5,z6]),(0,[z0,z1,z3,z34,z5,z459])],[(0,[z0,z1,z2,z3,z1141,z6]),(0,[z1142,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z1143,z5,z6]),(0,[z0,z1,z2,z3,z1144,z6]),(0,[z183,z0,z334,z3,z5,z6]),(0,[z19,z1145,z1,z3,z5,z6])],[(0,[z1146,z0,z2,z3,z5,z6]),(0,[z102,z1,z3,z5,z176,z6]),(0,[z0,z1,z54,z5,z494,z6]),(0,[z1,z2,z3,z5,z6,z831])],[(0,[z48,z1,z2,z141,z5,z6]),(0,[z48,z1,z585,z3,z5,z6]),(0,[z0,z756,z2,z3,z5,z6]),(0,[z183,z2,z44,z3,z5,z75]),(0,[z1147,z0,z2,z3,z5,z6])],[(0,[z0,z1,z3,z5,z6,z1148]),(0,[z0,z1,z46,z3,z5,z137])],[(0,[z48,z1149,z2,z3,z5,z6]),(0,[z48,z391,z2,z3,z5,z6]),(0,[z0,z2,z13,z3,z591,z6]),(0,[z0,z105,z921,z3,z5,z6]),(1,[z19,z1,z3,z95,z6])],[(0,[z0,z1150,z2,z3,z5,z6]),(0,[z145,z51,z0,z3,z5,z65]),(0,[z51,z0,z46,z3,z5,z137]),(0,[z2,z13,z3,z506,z5,z6]),(0,[z0,z1,z3,z477,z270,z6]),(0,[z19,z0,z1,z3,z16,z6]),(0,[z1151,z1,z2,z3,z5,z6]),(0,[z1,z2,z1152,z3,z5,z6]),(0,[z0,z1,z293,z30,z3,z5])],[(0,[z0,z1153,z2,z3,z5,z6]),(0,[z1154,z1,z2,z3,z5,z6]),(0,[z0,z223,z3,z35,z5,z6])],[(0,[z36,z1,z2,z44,z38,z6]),(0,[z51,z0,z3,z1155,z5,z6])]],
   [[(0,[z48,z328,z2,z3,z5,z6]),(0,[z19,z1,z3,z92,z6,z62])],[(0,[z0,z2,z3,z5,z162,z98]),(0,[z1,z2,z1156,z3,z5,z6]),(0,[z1157,z0,z1,z3,z5,z6]),(0,[z203,z1,z55,z3,z5,z6]),(0,[z0,z13,z3,z35,z5,z6]),(0,[z0,z2,z3,z869,z5,z6]),(0,[z19,z0,z3,z5,z6,z277])],[(0,[z0,z41,z2,z3,z390,z6]),(0,[z179,z255,z180,z3,z5,z6]),(0,[z48,z1,z24,z35,z5,z6]),(0,[z0,z111,z2,z3,z423,z6]),(0,[z51,z0,z3,z5,z6,z1158])],[(0,[z0,z1,z2,z1159,z5,z6]),(0,[z52,z2,z44,z13,z5,z6]),(0,[z40,z1,z2,z3,z235,z6]),(0,[z51,z373,z2,z3,z5,z6]),(0,[z110,z2,z13,z3,z5,z6]),(0,[z2,z13,z3,z384,z5,z6])],[(0,[z0,z2,z13,z205,z5,z6]),(0,[z0,z1,z2,z5,z1160,z6])],[(0,[z0,z1,z1161,z3,z5,z6]),(0,[z19,z0,z1,z3,z1162,z6]),(0,[z1163,z1,z2,z3,z5,z6]),(0,[z0,z2,z3,z387,z6,z277])],[(0,[z0,z1,z1164,z3,z5,z6]),(0,[z48,z1,z2,z20,z5,z6]),(0,[z19,z0,z1,z3,z291,z6])],[(0,[z0,z1,z2,z1165,z5,z6]),(0,[z48,z1,z2,z196,z5,z6]),(0,[z71,z1,z2,z3,z95,z6]),(0,[z0,z1,z611,z60,z5,z6]),(0,[z0,z2,z3,z5,z162,z722])],[(0,[z0,z2,z3,z5,z1166,z6]),(0,[z0,z239,z3,z35,z5,z6]),(0,[z0,z1,z3,z5,z800,z6]),(0,[z770,z1,z2,z3,z5,z6]),(0,[z0,z334,z1,z3,z404,z6]),(0,[z0,z2,z3,z5,z1167,z6])],[(0,[z0,z15,z2,z3,z337,z6]),(0,[z0,z1168,z13,z3,z5,z6]),(0,[z1169,z0,z1,z3,z5,z6]),(1,[z0,z1,z3,z813,z6])],[(0,[z19,z0,z1,z3,z296,z6]),(0,[z0,z242,z2,z3,z5,z6]),(0,[z41,z767,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z212]),(0,[z0,z2,z13,z3,z428,z6]),(0,[z1170,z1,z2,z3,z5,z6]),(0,[z231,z334,z1,z3,z5,z6]),(0,[z0,z1,z2,z73,z209,z6])],[(0,[z0,z1,z2,z3,z1171,z6]),(0,[z48,z1,z2,z3,z1172,z6]),(0,[z107,z1,z2,z249,z3,z5]),(0,[z0,z1,z251,z351,z5,z6]),(0,[z1,z2,z5,z64,z1173,z6]),(0,[z0,z1,z2,z24,z387,z6])],[(0,[z76,z2,z3,z5,z6,z556]),(0,[z51,z0,z2,z73,z209,z6]),(0,[z19,z0,z1,z3,z5,z289])],[(0,[z0,z1,z3,z311,z63,z6]),(0,[z1174,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z664,z3,z6])],[(0,[z48,z1,z125,z44,z5,z6]),(0,[z51,z0,z2,z13,z5,z6]),(0,[z0,z1,z1175,z3,z5,z6]),(0,[z0,z1,z1176,z3,z404,z6]),(0,[z19,z0,z1177,z3,z5,z6]),(0,[z1,z2,z24,z5,z87,z25])],[(0,[z91,z1,z499,z3,z5,z6]),(0,[z48,z1,z2,z3,z1178,z6]),(0,[z0,z61,z13,z3,z5,z6]),(0,[z0,z1,z3,z1179,z5,z6]),(0,[z0,z1,z2,z249,z3,z5])],[(0,[z48,z1,z2,z24,z5,z25]),(0,[z19,z0,z1,z574,z3,z6]),(0,[z145,z0,z1,z3,z150,z65])],[(0,[z1,z2,z44,z3,z1138,z6]),(0,[z194,z314,z2,z3,z5,z6])],[(0,[z179,z1,z3,z506,z5,z6]),(0,[z0,z1,z2,z256,z5,z6]),(0,[z0,z105,z139,z3,z5,z6]),(0,[z1,z222,z3,z35,z5,z6])],[(0,[z19,z0,z1,z3,z311,z6]),(0,[z1,z111,z2,z3,z384,z6]),(0,[z19,z0,z1,z3,z312,z6])],[(0,[z76,z2,z490,z3,z5,z6]),(0,[z1,z180,z3,z5,z234,z6]),(0,[z48,z1,z3,z270,z5,z6]),(0,[z48,z2,z3,z5,z423,z6]),(0,[z0,z1,z89,z3,z5,z6]),(0,[z19,z0,z1,z1180,z3,z5]),(0,[z19,z0,z1,z3,z313,z6]),(0,[z1181,z1,z2,z3,z5,z6])],[(0,[z510,z41,z2,z3,z5,z6]),(0,[z48,z1,z111,z3,z35,z6]),(0,[z0,z1,z3,z159,z137,z6]),(0,[z0,z52,z2,z13,z5,z6]),(0,[z0,z1,z2,z3,z912,z6]),(0,[z183,z0,z2,z5,z167,z75]),(0,[z1182,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z142,z6])],[(0,[z48,z2,z3,z5,z6,z348]),(0,[z51,z0,z89,z3,z5,z6]),(0,[z19,z0,z1,z3,z387,z6]),(0,[z145,z0,z1,z2,z397,z5]),(0,[z1,z2,z3,z5,z1183,z6])],[(0,[z328,z2,z44,z3,z5,z6]),(0,[z51,z0,z13,z138,z5,z6]),(0,[z51,z982,z0,z3,z5,z6]),(0,[z51,z2,z3,z654,z5,z6]),(0,[z0,z2,z94,z13,z3,z5]),(0,[z352,z0,z435,z3,z5,z6])],[(0,[z91,z1,z3,z506,z5,z6]),(0,[z48,z1,z2,z3,z63,z6]),(0,[z48,z3,z35,z5,z237,z6]),(0,[z48,z1,z61,z3,z5,z6]),(0,[z0,z1,z1184,z3,z5,z6]),(0,[z1,z2,z3,z1185,z5,z6]),(0,[z1,z2,z3,z1186,z5,z6]),(0,[z0,z1,z3,z5,z1187,z6])],[(0,[z1188,z0,z1,z3,z5,z6]),(0,[z0,z13,z3,z5,z6,z195]),(0,[z145,z103,z1,z3,z5,z6])],[(0,[z0,z1,z3,z5,z6,z1189]),(0,[z114,z1,z2,z3,z5,z120]),(0,[z1,z2,z44,z441,z5,z6]),(0,[z0,z127,z3,z60,z5,z6]),(0,[z1190,z1,z2,z3,z5,z6]),(0,[z36,z486,z1,z2,z38,z6])],[(0,[z19,z0,z1,z3,z405,z6]),(0,[z275,z1,z2,z3,z5,z6]),(0,[z51,z19,z0,z5,z70,z6]),(0,[z19,z1,z222,z3,z5,z6]),(0,[z1,z2,z3,z1191,z5,z6])],[(0,[z0,z2,z3,z1192,z5,z6]),(1,[z752,z0,z1,z3,z6]),(0,[z0,z1,z2,z992,z38,z6])],[(0,[z19,z0,z1,z3,z92,z6]),(0,[z19,z0,z391,z3,z213,z6]),(0,[z1145,z1,z2,z3,z5,z6]),(0,[z103,z2,z13,z3,z5,z6])],[(0,[z21,z2,z132,z3,z5,z6]),(0,[z1,z44,z3,z35,z5,z6]),(0,[z1193,z0,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z1194,z6]),(0,[z0,z52,z13,z138,z5,z6]),(0,[z947,z0,z2,z13,z3,z6]),(0,[z0,z1,z3,z1195,z5,z6])],[(0,[z239,z2,z44,z3,z5,z6]),(0,[z19,z44,z13,z3,z5,z6]),(0,[z0,z1196,z2,z3,z5,z6]),(0,[z462,z0,z2,z3,z5,z319])]],
   [[(0,[z288,z0,z2,z3,z67,z6]),(0,[z0,z1,z2,z24,z5,z182]),(0,[z0,z1,z2,z869,z5,z6]),(0,[z1,z2,z3,z5,z6,z1197]),(0,[z19,z1198,z1,z3,z5,z6])],[(0,[z110,z52,z2,z13,z5,z6])],[(0,[z1199,z1,z2,z3,z5,z6]),(0,[z51,z0,z2,z24,z5,z182]),(0,[z0,z89,z13,z3,z5,z6])],[(0,[z0,z1,z35,z5,z126,z6]),(0,[z0,z1,z2,z1200,z5,z6]),(0,[z0,z1,z2,z3,z5,z722]),(0,[z0,z1,z3,z268,z35,z6]),(0,[z0,z1,z2,z3,z992,z6])],[(0,[z48,z1,z46,z2,z24,z5]),(1,[z1,z2,z3,z5,z1201]),(0,[z930,z1,z2,z3,z5,z6]),(0,[z0,z2,z216,z5,z162,z6]),(0,[z1202,z1,z2,z3,z5,z6])],[(0,[z0,z1203,z2,z3,z5,z6]),(0,[z0,z41,z2,z216,z5,z6]),(0,[z1,z125,z332,z3,z5,z6]),(0,[z0,z1204,z2,z3,z5,z6])],[(0,[z48,z1,z2,z3,z1205,z6]),(0,[z0,z1,z2,z24,z5,z190]),(0,[z19,z1132,z0,z3,z5,z6])],[(0,[z0,z1206,z2,z3,z5,z6]),(0,[z0,z1,z3,z1207,z5,z6])],[(0,[z48,z157,z1,z2,z3,z6]),(0,[z1,z2,z3,z5,z1208,z6]),(0,[z862,z1,z2,z3,z5,z6])],[],[(0,[z19,z0,z1,z3,z423,z6]),(0,[z0,z2,z3,z5,z1209,z6])],[(0,[z48,z1,z1210,z3,z5,z6]),(0,[z1,z2,z1211,z3,z5,z6]),(0,[z29,z0,z1,z20,z5,z6])],[(0,[z0,z243,z2,z3,z5,z6]),(0,[z374,z155,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z1212,z6]),(0,[z51,z0,z2,z3,z150,z6]),(0,[z0,z1,z3,z1213,z5,z6]),(0,[z0,z1,z5,z167,z6,z74]),(0,[z157,z0,z2,z3,z432,z6]),(0,[z19,z0,z116,z3,z5,z6]),(0,[z1214,z0,z2,z3,z5,z6])],[(0,[z51,z0,z2,z594,z5,z6]),(0,[z48,z299,z2,z59,z5,z6]),(0,[z0,z1,z1215,z3,z5,z6]),(0,[z1,z3,z5,z311,z1216,z6]),(0,[z36,z0,z1,z2,z5,z289])],[(0,[z0,z243,z2,z3,z421,z6]),(0,[z48,z19,z1,z3,z5,z6]),(0,[z51,z203,z2,z3,z5,z6]),(0,[z19,z0,z292,z3,z82,z6])],[(0,[z19,z373,z1,z3,z5,z6])],[(0,[z0,z2,z3,z5,z1217,z6]),(0,[z0,z2,z1218,z3,z5,z6]),(0,[z0,z2,z256,z13,z5,z6])],[(0,[z48,z116,z2,z3,z5,z6]),(0,[z145,z48,z1,z3,z5,z65]),(0,[z1,z2,z94,z44,z3,z5])],[(0,[z91,z369,z2,z3,z5,z6]),(0,[z102,z1,z3,z5,z92,z6]),(0,[z0,z1,z2,z3,z1219,z6]),(0,[z1220,z1,z2,z3,z5,z6]),(0,[z169,z1,z2,z426,z5,z6])],[(0,[z0,z1,z55,z144,z5,z6])],[(0,[z51,z0,z35,z5,z70,z6]),(0,[z1221,z1,z2,z3,z5,z6]),(0,[z1222,z1,z2,z3,z5,z6]),(0,[z0,z1223,z2,z3,z5,z6]),(0,[z0,z1,z2,z414,z24,z5]),(0,[z0,z2,z1224,z3,z5,z6])],[(0,[z0,z127,z23,z3,z5,z6]),(0,[z51,z0,z55,z144,z5,z6]),(0,[z544,z116,z2,z3,z5,z6])],[(0,[z391,z143,z2,z3,z5,z6]),(0,[z1,z44,z3,z5,z6,z195])],[(0,[z493,z19,z1,z44,z3,z6]),(0,[z19,z0,z3,z5,z6,z227]),(0,[z1225,z1,z2,z3,z5,z6])],[(0,[z179,z180,z13,z3,z5,z6]),(0,[z0,z22,z2,z3,z740,z6]),(0,[z901,z1,z2,z3,z5,z6])],[(0,[z48,z19,z1,z3,z82,z6]),(0,[z0,z1,z2,z3,z1226,z6]),(0,[z1227,z1,z2,z3,z5,z6])],[(0,[z179,z1,z711,z3,z5,z6]),(0,[z39,z1,z125,z3,z5,z6]),(0,[z40,z1,z2,z3,z92,z6])],[(0,[z0,z1,z2,z1228,z5,z6]),(0,[z1,z2,z3,z5,z6,z1229]),(0,[z0,z1,z1230,z3,z5,z6])],[(0,[z48,z1,z2,z5,z398,z6]),(0,[z114,z123,z2,z3,z5,z6]),(0,[z51,z275,z2,z3,z5,z6]),(0,[z1231,z1,z2,z3,z5,z6]),(0,[z335,z0,z1,z3,z5,z6])],[],[(0,[z0,z172,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z1232,z6]),(0,[z51,z373,z2,z5,z70,z6]),(0,[z0,z1,z2,z3,z789,z6])],[(0,[z0,z1,z3,z1233,z5,z6]),(0,[z0,z1,z1234,z3,z5,z6])]],
   [[(0,[z1235,z1,z2,z3,z5,z6]),(0,[z198,z2,z13,z3,z5,z6])],[(0,[z19,z0,z255,z3,z5,z6]),(0,[z1,z2,z3,z5,z1201,z62]),(0,[z19,z0,z172,z3,z5,z6])],[(0,[z51,z0,z2,z490,z5,z6]),(0,[z0,z2,z3,z591,z6,z227]),(0,[z0,z1236,z2,z3,z5,z6])],[(0,[z39,z102,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z1237]),(0,[z1238,z1,z2,z3,z5,z6])],[(0,[z0,z1239,z2,z3,z5,z6]),(0,[z752,z1,z44,z3,z80,z6]),(0,[z19,z1,z44,z73,z3,z6]),(0,[z51,z0,z2,z621,z5,z6]),(0,[z1,z3,z5,z189,z8,z6]),(0,[z0,z1240,z2,z3,z5,z6])],[(0,[z91,z1,z553,z3,z5,z6]),(0,[z0,z2,z13,z3,z550,z6]),(0,[z51,z0,z171,z3,z5,z6])],[(0,[z1,z2,z44,z3,z150,z6]),(0,[z0,z1,z3,z5,z738,z6]),(0,[z0,z171,z13,z3,z5,z6])],[(0,[z1,z2,z44,z594,z5,z6]),(0,[z1,z44,z3,z5,z876,z6]),(0,[z1,z3,z1128,z95,z5,z6])],[(0,[z0,z1,z2,z1241,z5,z6]),(0,[z231,z2,z3,z5,z162,z6]),(0,[z1242,z1,z2,z3,z5,z6])],[(0,[z0,z2,z1243,z3,z5,z6]),(0,[z51,z822,z2,z3,z5,z6]),(0,[z0,z1,z54,z60,z5,z6]),(0,[z0,z2,z249,z3,z432,z5])],[(0,[z1,z2,z256,z44,z5,z6]),(0,[z19,z0,z1,z251,z3,z6])],[(0,[z223,z2,z44,z3,z5,z6]),(0,[z51,z0,z2,z3,z159,z6]),(0,[z51,z0,z54,z60,z5,z6]),(0,[z0,z2,z828,z3,z5,z6]),(0,[z1244,z1,z2,z3,z5,z6])],[(0,[z244,z0,z1,z3,z5,z6]),(0,[z51,z0,z2,z5,z687,z6]),(0,[z103,z1,z3,z358,z5,z6])],[(0,[z51,z48,z2,z3,z5,z6]),(0,[z48,z1,z2,z3,z67,z6]),(0,[z0,z1,z3,z1245,z5,z6]),(0,[z0,z242,z3,z35,z5,z6]),(0,[z0,z1,z2,z3,z1246,z6]),(0,[z19,z0,z1,z3,z458,z6])],[(0,[z1247,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z356,z6])],[(0,[z0,z2,z232,z13,z5,z6]),(0,[z0,z1248,z2,z3,z5,z6]),(0,[z1249,z1,z2,z3,z5,z6])],[(0,[z48,z1,z3,z5,z189,z6]),(0,[z48,z1,z9,z3,z5,z6]),(0,[z19,z0,z1,z3,z26,z6]),(1,[z0,z1,z2,z426,z16])],[(0,[z0,z1,z2,z3,z1250,z6]),(0,[z69,z1,z125,z44,z5,z6]),(0,[z39,z1,z2,z3,z591,z6]),(0,[z0,z1204,z2,z5,z126,z6]),(0,[z0,z1,z2,z3,z1251,z6]),(0,[z273,z2,z13,z3,z5,z6]),(0,[z0,z1,z3,z916,z5,z6]),(0,[z0,z292,z2,z3,z82,z6]),(0,[z1,z2,z3,z5,z1252,z6]),(0,[z124,z0,z2,z24,z5,z25])],[(0,[z143,z2,z200,z3,z5,z6]),(0,[z51,z0,z2,z471,z5,z6]),(1,[z947,z0,z13,z3,z6]),(0,[z1,z3,z35,z5,z6,z212])],[(0,[z19,z0,z1,z3,z464,z6]),(0,[z51,z0,z2,z3,z1251,z6])],[(0,[z123,z180,z2,z3,z5,z6]),(0,[z947,z0,z13,z3,z138,z6]),(0,[z19,z0,z1,z3,z466,z6])],[(0,[z0,z1,z854,z3,z5,z6]),(0,[z2,z44,z3,z5,z237,z6]),(0,[z51,z107,z2,z3,z5,z6]),(0,[z51,z2,z3,z5,z6,z87]),(0,[z1253,z1,z2,z3,z5,z6]),(0,[z0,z3,z1254,z35,z5,z6]),(0,[z977,z1,z2,z3,z5,z6])],[(0,[z183,z19,z0,z3,z5,z75]),(0,[z19,z1,z3,z5,z528,z6])],[(0,[z1255,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z1256,z5,z6]),(0,[z19,z0,z1,z3,z400,z6])],[(0,[z0,z13,z3,z188,z5,z6]),(0,[z19,z0,z1,z3,z150,z6])],[(0,[z0,z1,z2,z3,z1257,z6]),(0,[z255,z180,z2,z3,z5,z6]),(0,[z988,z1,z2,z3,z5,z6]),(0,[z0,z385,z2,z5,z64,z6]),(0,[z1258,z0,z2,z3,z5,z6]),(0,[z1,z2,z3,z839,z5,z6])],[(0,[z19,z114,z1,z3,z92,z6]),(0,[z71,z391,z2,z3,z213,z6]),(0,[z81,z1,z2,z3,z63,z6]),(0,[z51,z19,z0,z20,z5,z6]),(0,[z0,z2,z13,z3,z477,z6]),(0,[z486,z2,z3,z5,z37,z6])],[(0,[z19,z0,z1,z3,z113,z6]),(0,[z48,z2,z278,z59,z5,z6]),(0,[z776,z2,z44,z3,z5,z6]),(0,[z0,z2,z3,z5,z1259,z6])],[(0,[z1,z2,z44,z490,z5,z6]),(0,[z334,z1,z44,z3,z5,z6]),(0,[z0,z105,z3,z5,z6,z636])],[],[(0,[z0,z1,z3,z5,z1260,z6]),(0,[z0,z49,z2,z3,z63,z6]),(0,[z275,z1,z3,z35,z5,z6]),(0,[z1261,z1,z3,z270,z5,z6])],[(0,[z76,z41,z2,z3,z5,z6])]],
   [[(0,[z0,z1262,z2,z3,z5,z6])],[(0,[z544,z2,z13,z3,z5,z6])],[(0,[z48,z2,z3,z5,z1263,z6]),(0,[z51,z19,z44,z3,z5,z6]),(0,[z1,z2,z1264,z3,z5,z6]),(0,[z71,z1,z3,z213,z35,z6]),(0,[z288,z71,z2,z3,z5,z6]),(0,[z51,z2,z3,z5,z6,z1265]),(0,[z0,z1,z2,z3,z404,z6])],[(0,[z0,z1266,z2,z3,z5,z6]),(0,[z1,z998,z44,z3,z5,z6]),(0,[z0,z2,z3,z390,z45,z6]),(0,[z0,z1,z3,z5,z6,z1267]),(0,[z103,z1,z55,z3,z5,z6]),(0,[z19,z0,z1,z3,z250,z6])],[(0,[z231,z1,z2,z3,z5,z6]),(0,[z19,z0,z3,z278,z5,z6]),(0,[z51,z0,z2,z3,z404,z6])],[(0,[z48,z1,z2,z403,z5,z6]),(0,[z1,z2,z44,z3,z159,z6]),(0,[z1268,z0,z2,z3,z5,z6]),(0,[z0,z1,z57,z3,z5,z6]),(0,[z0,z3,z35,z5,z6,z277]),(0,[z335,z1,z3,z5,z6,z212]),(0,[z0,z1269,z2,z3,z5,z6])],[],[(0,[z0,z1,z1270,z3,z5,z6]),(0,[z0,z153,z2,z3,z16,z154])],[(0,[z0,z2,z3,z5,z6,z1271]),(0,[z0,z156,z61,z3,z5,z6]),(0,[z39,z19,z1,z3,z213,z6]),(0,[z19,z275,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z1272])],[(0,[z48,z19,z1,z5,z70,z6]),(0,[z1,z2,z332,z3,z5,z50]),(0,[z0,z1,z3,z1273,z5,z6]),(0,[z19,z122,z1,z3,z5,z6]),(0,[z145,z0,z1,z397,z5,z65])],[(0,[z19,z1,z44,z3,z45,z6]),(0,[z51,z19,z0,z3,z14,z6]),(0,[z204,z1,z171,z3,z5,z6]),(0,[z0,z1274,z2,z3,z5,z6])],[(0,[z0,z2,z3,z5,z6,z1275]),(0,[z1,z2,z1276,z426,z5,z6])],[(0,[z1,z2,z1277,z3,z5,z6]),(0,[z36,z0,z1,z2,z383,z6])],[(0,[z402,z143,z2,z3,z5,z6]),(0,[z0,z243,z3,z5,z137,z6]),(0,[z1,z72,z44,z3,z5,z6]),(0,[z19,z0,z369,z3,z5,z6])],[(0,[z0,z255,z2,z3,z5,z6]),(0,[z0,z2,z3,z163,z45,z6]),(0,[z1,z2,z3,z5,z6,z1278]),(0,[z1,z2,z3,z1279,z5,z6]),(0,[z0,z2,z3,z793,z5,z6])],[(0,[z0,z243,z3,z35,z5,z6]),(0,[z0,z461,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z630,z6]),(0,[z0,z1,z3,z1280,z5,z6])],[(0,[z1,z44,z3,z927,z5,z6]),(0,[z0,z2,z3,z390,z286,z6]),(0,[z0,z1,z2,z3,z16,z394])],[(0,[z0,z1,z2,z3,z1281,z6]),(0,[z1282,z1,z2,z3,z5,z6]),(0,[z231,z1,z2,z3,z390,z6]),(0,[z0,z314,z2,z73,z209,z6])],[(0,[z2,z44,z3,z286,z5,z6]),(0,[z0,z105,z443,z3,z5,z6]),(0,[z19,z0,z1,z3,z359,z6]),(0,[z103,z127,z2,z3,z5,z6]),(0,[z36,z0,z1,z2,z992,z6])],[(0,[z48,z1,z2,z750,z5,z6]),(0,[z51,z0,z2,z53,z5,z6]),(0,[z0,z1,z54,z532,z60,z5])],[(0,[z0,z1,z2,z1283,z5,z6]),(0,[z0,z1284,z2,z3,z5,z6]),(0,[z0,z1285,z1,z3,z5,z6]),(0,[z0,z1286,z3,z5,z343,z6])],[(0,[z1,z44,z3,z188,z5,z6]),(1,[z0,z3,z5,z769,z6])],[(0,[z0,z1,z2,z1287,z5,z6]),(0,[z0,z1,z3,z5,z1288,z6])],[(0,[z179,z1,z180,z3,z5,z6]),(0,[z19,z0,z1,z3,z159,z6]),(0,[z335,z0,z1,z426,z5,z6])],[(0,[z0,z2,z3,z5,z37,z6]),(0,[z1,z3,z5,z6,z212,z195])],[(0,[z179,z1,z180,z3,z421,z6]),(0,[z48,z105,z42,z3,z5,z6]),(0,[z19,z0,z1,z3,z589,z6]),(0,[z0,z1289,z152,z3,z5,z6])],[(0,[z0,z1290,z2,z3,z5,z6]),(0,[z114,z1,z2,z3,z5,z450]),(0,[z0,z1,z3,z1291,z5,z6]),(0,[z0,z2,z13,z3,z1178,z6]),(0,[z2,z13,z3,z5,z528,z6]),(0,[z0,z22,z3,z82,z35,z6])],[],[(0,[z0,z1,z2,z5,z1292,z6]),(0,[z0,z850,z2,z3,z5,z6]),(0,[z0,z127,z3,z5,z237,z6]),(0,[z275,z2,z3,z286,z5,z6])],[(0,[z21,z119,z2,z3,z5,z6]),(0,[z1,z125,z198,z3,z5,z6]),(0,[z40,z1,z3,z35,z92,z6])],[(0,[z1,z1293,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z404,z6])],[(0,[z1040,z2,z44,z3,z5,z6]),(0,[z1,z44,z3,z1294,z5,z6]),(0,[z19,z1,z3,z654,z5,z6]),(0,[z530,z19,z0,z1,z3,z6]),(0,[z0,z83,z54,z60,z5,z6])]],
   [[(0,[z0,z1295,z2,z3,z5,z6])],[(0,[z183,z0,z139,z3,z5,z6]),(0,[z19,z107,z1,z3,z5,z6]),(0,[z157,z107,z1,z2,z3,z6]),(0,[z0,z172,z3,z35,z5,z6]),(0,[z0,z1296,z2,z5,z64,z6])],[(0,[z19,z0,z1,z3,z686,z6]),(0,[z51,z0,z2,z24,z5,z6]),(0,[z183,z424,z2,z3,z5,z75]),(0,[z1297,z1,z2,z3,z5,z6])],[(0,[z1235,z1,z3,z35,z5,z6]),(0,[z48,z2,z3,z5,z6,z277]),(0,[z0,z2,z13,z3,z63,z6]),(0,[z51,z0,z2,z5,z758,z6]),(0,[z0,z1,z2,z397,z5,z6]),(0,[z0,z1,z3,z387,z6,z371])],[(0,[z48,z1,z152,z3,z5,z6]),(0,[z51,z335,z0,z3,z5,z6]),(0,[z146,z2,z3,z5,z6,z75]),(0,[z1298,z1,z2,z3,z5,z6])],[(0,[z51,z0,z2,z397,z5,z6]),(0,[z19,z0,z1,z3,z264,z6])],[(0,[z0,z1,z3,z477,z35,z6]),(0,[z1299,z1,z2,z3,z5,z6])],[(0,[z1,z481,z3,z80,z5,z6]),(0,[z0,z1,z885,z3,z5,z6]),(0,[z1300,z1,z2,z3,z5,z6]),(0,[z219,z248,z1,z3,z5,z6])],[(0,[z51,z48,z2,z5,z70,z6]),(0,[z0,z1301,z2,z3,z5,z6])],[(0,[z48,z1,z2,z5,z167,z6]),(0,[z369,z2,z3,z5,z6,z62]),(0,[z0,z2,z3,z5,z1302,z6]),(0,[z0,z334,z1,z3,z5,z6])],[(0,[z0,z1,z3,z390,z35,z6]),(0,[z0,z1,z2,z1303,z5,z6])],[(0,[z0,z1,z55,z3,z550,z6]),(0,[z0,z1304,z2,z3,z5,z6]),(0,[z1,z1305,z2,z3,z5,z6])],[(1,[z1,z2,z3,z1076,z6]),(0,[z0,z2,z3,z5,z162,z355])],[(0,[z0,z42,z3,z5,z6,z78])],[],[(0,[z2,z848,z44,z3,z5,z6]),(0,[z0,z9,z13,z3,z5,z6]),(0,[z0,z1,z2,z1306,z5,z6])],[(0,[z51,z48,z3,z35,z5,z6]),(0,[z19,z0,z1,z3,z614,z6]),(0,[z19,z0,z1,z3,z404,z6]),(0,[z36,z0,z328,z2,z38,z6]),(0,[z0,z1,z2,z94,z3,z5])],[(0,[z145,z0,z1,z3,z550,z6]),(0,[z0,z1,z2,z1307,z5,z6]),(0,[z1308,z1,z2,z3,z5,z6]),(0,[z0,z105,z1,z532,z3,z5])],[(0,[z0,z1,z2,z216,z404,z6])],[(0,[z157,z91,z0,z1,z3,z6]),(0,[z0,z3,z278,z35,z5,z6]),(0,[z0,z1,z3,z1309,z5,z6]),(0,[z0,z2,z3,z67,z6,z227]),(0,[z0,z49,z3,z432,z5,z6]),(0,[z203,z1,z2,z3,z159,z6]),(0,[z0,z1,z111,z3,z188,z6]),(0,[z0,z1,z9,z3,z16,z6])],[(0,[z0,z1,z2,z3,z1310,z6]),(0,[z19,z0,z13,z3,z35,z6]),(0,[z0,z1,z3,z404,z35,z6]),(0,[z0,z1,z54,z532,z3,z5])],[(0,[z0,z2,z3,z5,z1311,z6])],[(0,[z299,z0,z3,z35,z5,z6]),(0,[z0,z334,z1,z3,z390,z6]),(0,[z1,z2,z3,z428,z6,z238]),(0,[z1312,z1,z2,z3,z5,z6])],[(0,[z39,z102,z1,z3,z5,z62]),(0,[z51,z222,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z16,z154])],[(0,[z1313,z0,z1,z3,z5,z6]),(0,[z48,z2,z13,z5,z70,z6]),(0,[z0,z1,z3,z738,z92,z6]),(0,[z146,z49,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z740,z6]),(0,[z1253,z1,z3,z35,z5,z6])],[(0,[z2,z44,z3,z5,z423,z6]),(0,[z0,z156,z72,z3,z5,z6]),(0,[z0,z2,z3,z1254,z5,z6])],[(0,[z2,z3,z432,z506,z5,z6]),(0,[z19,z0,z3,z5,z395,z6]),(0,[z19,z0,z1,z3,z470,z6])],[(0,[z2,z44,z3,z5,z6,z348]),(0,[z0,z1314,z2,z3,z5,z6])],[(0,[z0,z1,z54,z2,z532,z5])],[(0,[z48,z1,z89,z24,z5,z6]),(0,[z0,z1,z2,z3,z14,z77]),(0,[z19,z0,z93,z3,z45,z6]),(0,[z0,z1,z2,z3,z1315,z6])],[(0,[z102,z1,z44,z3,z5,z6]),(0,[z19,z0,z156,z3,z5,z6]),(0,[z0,z1,z1316,z3,z5,z6]),(0,[z1,z54,z506,z60,z5,z6]),(0,[z0,z3,z432,z35,z5,z6])],[(0,[z0,z1,z2,z3,z1317,z6]),(0,[z81,z2,z13,z3,z5,z6]),(0,[z0,z1,z1318,z3,z5,z6])]],
   [[(0,[z21,z146,z2,z3,z5,z6]),(0,[z156,z2,z44,z3,z5,z6]),(0,[z39,z1,z2,z3,z5,z62])],[(0,[z129,z21,z2,z3,z5,z6]),(0,[z1319,z1,z2,z3,z5,z6]),(0,[z0,z13,z3,z5,z311,z6]),(0,[z0,z2,z3,z1008,z5,z6])],[(0,[z76,z41,z3,z35,z5,z6]),(0,[z1,z2,z3,z1320,z5,z6]),(0,[z493,z19,z0,z1,z3,z6]),(0,[z0,z1,z1039,z3,z5,z6]),(0,[z0,z111,z13,z3,z35,z6])],[(0,[z241,z143,z2,z3,z5,z6]),(0,[z19,z0,z391,z3,z5,z6]),(0,[z51,z0,z2,z648,z5,z6]),(0,[z2,z13,z3,z654,z5,z6]),(0,[z1,z2,z1321,z3,z5,z6]),(0,[z0,z1322,z2,z3,z5,z6]),(0,[z894,z1,z3,z5,z528,z6])],[(0,[z183,z0,z2,z3,z5,z182]),(0,[z1323,z1,z2,z426,z5,z6])],[(0,[z51,z2,z3,z5,z246,z6]),(0,[z0,z2,z13,z3,z1324,z6])],[(0,[z1,z2,z3,z5,z176,z502]),(0,[z391,z218,z2,z3,z5,z6]),(0,[z0,z1,z426,z35,z5,z6])],[(0,[z48,z49,z23,z3,z5,z6]),(0,[z125,z44,z13,z3,z5,z6]),(0,[z0,z2,z13,z5,z398,z6]),(0,[z231,z1,z3,z35,z5,z6]),(0,[z1,z3,z35,z5,z221,z6]),(0,[z0,z1,z35,z5,z398,z6]),(0,[z0,z860,z1,z3,z5,z6]),(0,[z169,z1,z2,z5,z398,z6])],[(0,[z48,z19,z1,z20,z5,z6]),(0,[z0,z1,z1325,z3,z5,z6]),(0,[z1326,z0,z2,z426,z5,z6])],[(0,[z0,z1327,z2,z3,z5,z6]),(0,[z0,z1,z1328,z3,z5,z6]),(0,[z0,z334,z3,z5,z162,z6]),(0,[z0,z1,z2,z532,z3,z5]),(0,[z0,z385,z55,z3,z5,z6])],[(0,[z0,z1,z1168,z3,z5,z6]),(0,[z1,z2,z3,z16,z95,z154])],[(0,[z0,z1,z2,z3,z1329,z6]),(0,[z179,z1,z3,z5,z6,z68]),(0,[z48,z1,z2,z108,z5,z6]),(0,[z1,z1330,z44,z3,z5,z6]),(0,[z51,z0,z2,z532,z3,z5]),(0,[z1089,z1,z2,z3,z5,z6])],[(0,[z0,z2,z3,z1331,z5,z6])],[],[(0,[z51,z0,z2,z24,z16,z5])],[],[(0,[z0,z1,z1332,z3,z5,z6])],[(0,[z0,z255,z3,z35,z5,z6]),(0,[z48,z239,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z1333,z6])],[(0,[z0,z334,z143,z3,z5,z6]),(0,[z91,z1,z90,z3,z5,z6]),(0,[z48,z127,z2,z3,z5,z6]),(0,[z0,z461,z3,z35,z5,z6]),(0,[z0,z1,z1334,z3,z5,z6])],[(0,[z0,z153,z2,z3,z5,z6])],[(0,[z425,z1,z2,z3,z92,z6])],[(0,[z103,z127,z3,z35,z5,z6])],[(0,[z0,z1,z3,z5,z234,z6]),(0,[z69,z1,z2,z750,z5,z6]),(0,[z1,z2,z3,z1335,z5,z6]),(0,[z241,z22,z2,z3,z5,z6]),(0,[z0,z1336,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z789,z16])],[(0,[z1,z111,z2,z3,z246,z6])],[(0,[z582,z91,z1,z3,z5,z6]),(0,[z48,z19,z1,z3,z14,z6]),(0,[z51,z0,z3,z5,z234,z6]),(0,[z0,z2,z13,z3,z67,z6]),(0,[z0,z1,z23,z3,z159,z6]),(0,[z0,z1337,z2,z3,z5,z6])],[(0,[z48,z2,z3,z5,z6,z227]),(0,[z1,z125,z3,z5,z100,z6]),(0,[z19,z0,z13,z73,z3,z6]),(0,[z1,z2,z3,z268,z6,z87])],[(0,[z1,z2,z3,z5,z6,z1201])],[(0,[z51,z103,z2,z3,z5,z6]),(0,[z1,z2,z1338,z3,z5,z6]),(0,[z19,z0,z1,z216,z5,z6]),(0,[z19,z0,z1,z3,z270,z6])],[(0,[z48,z1,z364,z3,z5,z6]),(0,[z39,z391,z2,z3,z5,z6]),(0,[z1339,z1,z2,z3,z5,z6]),(0,[z0,z54,z13,z60,z5,z6]),(0,[z0,z1,z2,z73,z3,z289])],[(0,[z48,z1110,z2,z3,z5,z6]),(0,[z146,z2,z13,z3,z5,z6]),(0,[z19,z1,z3,z5,z6,z87]),(0,[z1,z3,z5,z6,z371,z87])],[(0,[z1,z44,z3,z5,z311,z6]),(0,[z0,z2,z13,z5,z64,z6]),(0,[z0,z2,z201,z3,z5,z304]),(0,[z1,z3,z829,z138,z5,z6]),(0,[z0,z1,z111,z3,z813,z6]),(0,[z0,z585,z3,z5,z37,z6]),(0,[z0,z1,z426,z5,z6,z195])],[(0,[z143,z2,z3,z370,z5,z6]),(0,[z1,z585,z44,z3,z5,z6])]],
   [[(0,[z48,z244,z1,z3,z5,z6]),(0,[z0,z1,z3,z1340,z5,z6])],[(0,[z241,z22,z2,z3,z82,z6])],[(0,[z0,z1,z3,z5,z6,z1341]),(0,[z19,z0,z3,z5,z6,z258])],[(0,[z1,z2,z3,z5,z6,z1342]),(0,[z0,z2,z3,z1343,z5,z6])],[],[(0,[z0,z1,z54,z1139,z5,z6])],[(0,[z48,z1,z139,z3,z5,z6]),(0,[z19,z0,z1,z3,z360,z6]),(0,[z1344,z0,z1,z3,z5,z6]),(0,[z0,z1,z46,z532,z3,z5]),(0,[z0,z1030,z2,z3,z5,z6]),(0,[z335,z0,z1,z3,z14,z6])],[(0,[z21,z143,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z1345,z6]),(0,[z1,z2,z5,z70,z1346,z6]),(0,[z0,z1,z3,z1347,z5,z6]),(0,[z169,z2,z13,z3,z5,z6]),(0,[z0,z899,z2,z3,z5,z6])],[(0,[z0,z1,z3,z550,z35,z6]),(0,[z51,z48,z2,z144,z5,z6]),(0,[z85,z1,z44,z3,z5,z6]),(0,[z1299,z1,z3,z35,z5,z6]),(0,[z145,z0,z1,z3,z5,z65]),(0,[z0,z2,z24,z5,z277,z25])],[(0,[z0,z1,z2,z5,z1348,z6]),(0,[z48,z1,z2,z3,z5,z289]),(0,[z139,z44,z13,z3,z5,z6])],[(0,[z1,z198,z3,z35,z5,z6])],[(0,[z103,z1,z134,z3,z5,z6]),(0,[z39,z1,z2,z5,z126,z62]),(0,[z0,z2,z3,z16,z348,z154])],[(0,[z1,z180,z61,z3,z5,z6]),(0,[z0,z1,z55,z46,z24,z5])],[(0,[z48,z1,z293,z3,z5,z6]),(0,[z0,z1,z9,z73,z209,z6])],[(0,[z0,z1,z1330,z3,z5,z6])],[(0,[z36,z1,z2,z8,z38,z6])],[(0,[z48,z1,z2,z590,z5,z6]),(0,[z0,z513,z3,z5,z237,z6])],[(0,[z48,z335,z1,z3,z5,z6]),(0,[z0,z1349,z2,z3,z5,z6]),(0,[z0,z1,z2,z426,z16,z154])],[(0,[z19,z0,z1,z3,z537,z6]),(0,[z51,z0,z125,z3,z5,z6]),(0,[z0,z1,z2,z256,z67,z6]),(0,[z0,z1,z46,z2,z397,z5]),(0,[z0,z2,z3,z1350,z5,z6])],[(0,[z48,z1,z2,z3,z387,z6]),(0,[z0,z1,z2,z3,z5,z1351]),(0,[z1,z1321,z3,z35,z5,z6])],[(0,[z102,z76,z1,z3,z5,z6]),(0,[z0,z1,z2,z1352,z3,z5]),(0,[z48,z1,z44,z35,z5,z6]),(0,[z1,z2,z1353,z3,z5,z6]),(0,[z19,z146,z1,z3,z5,z6]),(0,[z0,z1,z54,z532,z5,z6]),(0,[z19,z824,z1,z3,z5,z6])],[(0,[z0,z143,z139,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1354]),(0,[z1355,z1,z2,z3,z5,z6]),(0,[z0,z139,z172,z3,z5,z6]),(0,[z1,z2,z3,z5,z1356,z6])],[(0,[z0,z1,z1357,z3,z5,z6]),(0,[z1358,z0,z2,z3,z5,z6])],[(0,[z51,z0,z2,z271,z5,z6]),(0,[z1,z2,z3,z5,z1359,z6]),(0,[z980,z0,z1,z2,z3,z6]),(0,[z1360,z0,z2,z3,z5,z6])],[(0,[z1361,z1,z2,z3,z5,z6])],[(0,[z183,z0,z2,z3,z404,z75]),(0,[z0,z1,z2,z1139,z5,z6])],[(0,[z0,z1,z2,z3,z1362,z6])],[(0,[z0,z93,z2,z3,z5,z319]),(0,[z1,z2,z1363,z3,z5,z6]),(0,[z0,z2,z532,z3,z432,z5]),(0,[z145,z0,z1,z3,z428,z65])],[],[(0,[z0,z2,z1364,z3,z5,z6]),(0,[z0,z1365,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z1366,z6]),(0,[z107,z1,z2,z3,z5,z6]),(0,[z19,z0,z13,z3,z45,z6]),(0,[z0,z83,z2,z532,z3,z5])]],
   [[(0,[z48,z1,z2,z609,z5,z6]),(0,[z0,z941,z2,z3,z5,z6]),(0,[z71,z391,z2,z3,z5,z6]),(1,[z19,z1,z3,z384,z6]),(1,[z36,z0,z1,z2,z289]),(0,[z0,z765,z1,z3,z5,z6])],[(0,[z2,z13,z3,z5,z6,z87]),(0,[z36,z0,z1,z2,z38,z6])],[(0,[z0,z334,z22,z3,z5,z6]),(0,[z19,z0,z3,z5,z37,z6])],[(0,[z0,z1,z2,z3,z5,z6]),(0,[z39,z1,z3,z35,z5,z62]),(0,[z0,z1,z293,z2,z24,z5])],[(0,[z48,z1,z2,z3,z1141,z6]),(0,[z51,z0,z3,z138,z5,z6]),(0,[z1,z3,z654,z35,z5,z6])],[(0,[z1367,z1,z2,z3,z5,z6])],[(0,[z48,z2,z3,z278,z5,z6]),(0,[z51,z44,z3,z35,z5,z6]),(0,[z752,z1,z44,z3,z5,z6]),(0,[z40,z1,z3,z234,z92,z6]),(0,[z939,z1,z2,z3,z5,z6])],[(0,[z48,z1,z46,z3,z5,z137]),(0,[z19,z103,z1,z3,z5,z6]),(0,[z0,z314,z2,z24,z5,z6])],[(0,[z0,z1368,z2,z3,z5,z6]),(0,[z0,z1,z2,z24,z5,z383])],[(0,[z48,z1,z2,z24,z5,z233]),(0,[z102,z0,z3,z5,z6,z227]),(0,[z0,z22,z139,z3,z5,z6]),(0,[z0,z1,z3,z5,z1369,z6])],[(0,[z1,z3,z35,z1320,z5,z6]),(0,[z51,z0,z2,z3,z591,z6]),(0,[z218,z2,z3,z5,z6,z75]),(0,[z0,z22,z364,z3,z82,z6]),(0,[z0,z1,z2,z30,z3,z387])],[(0,[z1,z2,z3,z5,z6,z1370]),(1,[z0,z1,z2,z24,z387]),(0,[z0,z1,z2,z12,z426,z5])],[(0,[z0,z1,z2,z3,z1371,z6]),(0,[z0,z2,z3,z5,z1372,z6]),(0,[z1,z2,z3,z506,z5,z6]),(0,[z0,z2,z1373,z3,z5,z6]),(0,[z0,z93,z2,z3,z5,z162]),(0,[z0,z1,z293,z24,z5,z25]),(0,[z335,z0,z1,z5,z398,z6]),(0,[z1,z3,z1374,z188,z5,z6])],[(0,[z48,z13,z3,z35,z5,z6]),(0,[z0,z2,z426,z5,z6,z348])],[(0,[z0,z1,z3,z5,z1375,z6]),(0,[z0,z2,z3,z5,z1376,z6]),(0,[z0,z1,z2,z3,z813,z6]),(0,[z0,z153,z2,z426,z5,z6])],[(0,[z110,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1377]),(0,[z564,z2,z3,z329,z5,z6]),(0,[z0,z2,z3,z5,z1378,z6]),(0,[z0,z1379,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z561,z6]),(0,[z157,z0,z1,z54,z60,z6]),(0,[z19,z0,z1,z252,z3,z6]),(0,[z36,z0,z1,z2,z3,z289]),(0,[z335,z169,z1,z3,z5,z6])],[(0,[z0,z1046,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z390,z6])],[(0,[z244,z40,z1,z3,z92,z6]),(0,[z0,z2,z13,z869,z5,z6]),(0,[z1380,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z1381,z5,z6]),(0,[z102,z0,z1,z256,z5,z6]),(0,[z0,z1,z3,z67,z1107,z6]),(0,[z0,z1,z55,z670,z5,z6]),(0,[z0,z13,z3,z912,z138,z6]),(0,[z183,z0,z2,z3,z5,z399]),(0,[z0,z1,z2,z24,z387,z25])],[(0,[z0,z1,z2,z3,z16,z31]),(0,[z0,z2,z1382,z3,z5,z6])],[(0,[z0,z1,z2,z3,z1383,z6]),(0,[z0,z1,z1384,z3,z5,z6]),(0,[z0,z1,z2,z1385,z5,z6]),(0,[z0,z1,z134,z3,z550,z6]),(0,[z0,z1,z2,z3,z5,z1386]),(0,[z22,z218,z2,z3,z82,z6]),(0,[z0,z1,z35,z5,z167,z6]),(0,[z0,z1,z1387,z3,z5,z6])],[(0,[z0,z1053,z2,z3,z5,z6]),(0,[z48,z127,z3,z35,z5,z6]),(0,[z0,z13,z3,z80,z5,z6]),(0,[z19,z0,z1,z3,z268,z6])],[(0,[z0,z49,z921,z3,z5,z6]),(0,[z105,z81,z42,z3,z5,z6]),(0,[z1388,z2,z13,z3,z5,z6]),(0,[z0,z153,z3,z35,z5,z6]),(0,[z0,z1389,z2,z3,z5,z6])],[],[(0,[z51,z0,z2,z3,z428,z6]),(0,[z0,z1,z3,z404,z1390,z6]),(0,[z19,z0,z1,z881,z5,z6]),(0,[z1391,z1,z2,z3,z5,z6])],[(0,[z51,z0,z3,z188,z5,z6]),(0,[z1392,z1,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z1393,z6])],[(0,[z0,z1,z2,z3,z1394,z6]),(0,[z1395,z0,z1,z3,z5,z6]),(0,[z1396,z2,z13,z3,z5,z6])],[(0,[z0,z2,z3,z5,z6,z1397]),(0,[z203,z1,z3,z60,z5,z6])],[(0,[z0,z1398,z1,z3,z5,z6]),(0,[z48,z1,z2,z5,z528,z6]),(0,[z19,z0,z1,z331,z3,z6]),(0,[z0,z1,z3,z1399,z5,z6])],[(0,[z0,z1400,z2,z3,z5,z6])],[(0,[z51,z103,z3,z35,z5,z6]),(0,[z241,z2,z13,z3,z5,z6]),(0,[z0,z1,z144,z5,z6,z433]),(0,[z0,z3,z35,z5,z395,z6]),(0,[z0,z1,z585,z94,z3,z5])],[(0,[z51,z19,z0,z108,z5,z6])]],
   [[(0,[z48,z1,z89,z3,z5,z6]),(0,[z19,z288,z0,z3,z5,z6])],[(0,[z1401,z1,z2,z3,z5,z6])],[(0,[z51,z2,z24,z44,z5,z6]),(0,[z0,z49,z364,z3,z5,z6]),(0,[z0,z1402,z2,z3,z5,z6]),(0,[z1,z2,z5,z398,z1121,z6])],[(0,[z19,z0,z1,z3,z581,z6]),(0,[z83,z2,z3,z506,z5,z6]),(0,[z1403,z1,z2,z3,z5,z6]),(0,[z0,z1,z1404,z3,z5,z6])],[(0,[z1,z2,z44,z3,z591,z6]),(0,[z947,z0,z1,z3,z138,z6]),(0,[z145,z0,z127,z3,z5,z6]),(0,[z0,z328,z2,z94,z3,z5])],[(0,[z0,z1,z3,z5,z1405,z6]),(0,[z0,z139,z389,z3,z5,z6]),(0,[z0,z3,z286,z35,z5,z6])],[(0,[z0,z2,z1406,z3,z5,z6]),(0,[z0,z42,z3,z5,z311,z6]),(0,[z0,z1,z2,z387,z70,z6])],[],[(0,[z1407,z1,z2,z3,z5,z6])],[(0,[z48,z530,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z16,z672])],[(0,[z21,z143,z3,z35,z5,z6]),(0,[z0,z1,z3,z1072,z5,z6]),(0,[z0,z2,z3,z5,z884,z6]),(0,[z0,z1,z2,z3,z5,z1408]),(0,[z19,z0,z13,z3,z16,z6]),(0,[z0,z3,z35,z5,z1409,z6]),(0,[z870,z0,z1,z3,z5,z6])],[(0,[z48,z1,z2,z5,z1346,z6]),(0,[z66,z2,z44,z3,z5,z6]),(0,[z19,z0,z3,z5,z237,z6])],[(0,[z0,z1,z2,z1410,z5,z6]),(0,[z48,z1,z2,z332,z5,z6]),(0,[z48,z2,z24,z13,z5,z6]),(0,[z157,z0,z2,z13,z3,z6])],[(0,[z1,z1411,z44,z3,z5,z6]),(0,[z1,z2,z3,z591,z95,z6]),(0,[z103,z1,z3,z5,z161,z6]),(0,[z0,z2,z73,z209,z395,z6])],[(0,[z0,z1412,z2,z3,z5,z6]),(0,[z0,z153,z3,z5,z6,z195])],[(0,[z0,z1413,z3,z5,z234,z6]),(0,[z0,z1,z2,z3,z1414,z6]),(0,[z1,z2,z1415,z3,z5,z6])],[(0,[z0,z57,z13,z3,z5,z6]),(0,[z157,z0,z1,z54,z3,z6])],[(0,[z224,z143,z2,z3,z5,z6]),(0,[z1,z2,z3,z1416,z5,z6]),(0,[z183,z0,z2,z3,z390,z6]),(0,[z0,z1,z2,z1417,z3,z5]),(0,[z2,z3,z5,z246,z237,z6])],[(0,[z1,z44,z3,z80,z5,z6]),(0,[z1,z2,z44,z3,z428,z6]),(0,[z0,z1,z874,z3,z5,z6]),(0,[z0,z369,z61,z3,z5,z6]),(0,[z19,z1,z3,z16,z95,z6]),(0,[z1418,z0,z2,z3,z5,z6])],[(0,[z51,z0,z961,z3,z5,z6]),(0,[z122,z1,z2,z3,z150,z6])],[(0,[z1,z2,z711,z3,z5,z6]),(0,[z51,z0,z2,z259,z5,z6]),(0,[z194,z1,z2,z73,z209,z6])],[(0,[z48,z1,z2,z200,z5,z6]),(0,[z21,z492,z2,z3,z5,z6]),(0,[z0,z1419,z13,z3,z5,z6]),(0,[z0,z3,z5,z189,z37,z6]),(0,[z124,z0,z2,z3,z387,z6])],[(0,[z91,z0,z1,z532,z3,z5]),(0,[z48,z1,z2,z3,z150,z6]),(0,[z83,z2,z44,z3,z5,z6]),(0,[z0,z2,z3,z1420,z5,z6]),(0,[z19,z0,z1,z3,z591,z6]),(0,[z51,z0,z2,z611,z5,z6]),(0,[z52,z222,z2,z13,z5,z6]),(0,[z1421,z1,z2,z3,z5,z6])],[(0,[z255,z2,z44,z3,z5,z6]),(0,[z0,z1,z2,z5,z954,z6])],[(0,[z69,z1,z44,z35,z5,z6]),(0,[z0,z1422,z1,z3,z5,z6])],[(0,[z1423,z0,z1,z2,z3,z6])],[(0,[z0,z119,z2,z3,z82,z6]),(0,[z1424,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z14,z318])],[],[(0,[z48,z2,z3,z5,z395,z6]),(0,[z0,z1,z2,z3,z817,z6])],[(0,[z352,z0,z2,z3,z45,z6]),(0,[z1,z2,z1425,z3,z5,z6])],[(0,[z0,z1,z1426,z3,z5,z6]),(0,[z0,z2,z3,z5,z769,z6]),(0,[z0,z1,z627,z2,z24,z5]),(0,[z0,z1,z2,z426,z5,z6])],[(0,[z1157,z1,z44,z3,z5,z6]),(0,[z0,z1,z251,z60,z5,z6]),(0,[z551,z407,z1,z3,z5,z6])]],
   [[(0,[z0,z2,z3,z5,z1064,z6]),(0,[z1198,z1,z2,z3,z5,z6])],[(0,[z1,z180,z3,z5,z6,z388]),(0,[z0,z1,z3,z1427,z5,z6]),(0,[z58,z492,z2,z3,z5,z6]),(0,[z924,z1,z2,z216,z5,z6]),(0,[z19,z0,z1,z3,z615,z6]),(0,[z560,z19,z0,z1,z3,z6])],[(0,[z48,z288,z2,z3,z5,z6]),(0,[z0,z1104,z13,z3,z5,z6]),(0,[z107,z1,z3,z35,z5,z6]),(0,[z0,z1,z24,z5,z371,z25])],[(0,[z0,z1428,z2,z3,z5,z6]),(0,[z51,z0,z983,z3,z5,z6]),(0,[z215,z0,z2,z3,z516,z6]),(0,[z218,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z802,z5]),(0,[z1429,z1,z2,z3,z5,z6]),(0,[z0,z3,z5,z1087,z343,z6])],[(0,[z0,z2,z3,z5,z343,z6]),(0,[z19,z0,z1,z3,z428,z6]),(0,[z1,z2,z3,z5,z1173,z6])],[(0,[z0,z1,z55,z491,z5,z6]),(0,[z19,z1,z3,z213,z176,z6]),(0,[z1,z2,z3,z1430,z5,z6])],[],[(0,[z1,z1431,z2,z3,z5,z6]),(0,[z1432,z1,z2,z3,z5,z6])],[(0,[z1433,z1,z2,z3,z5,z6]),(0,[z223,z2,z3,z95,z5,z6])],[(0,[z0,z1,z2,z5,z1434,z6]),(0,[z41,z123,z2,z3,z5,z6]),(0,[z0,z1,z3,z591,z35,z6]),(0,[z1,z293,z3,z5,z6,z87])],[(0,[z48,z172,z2,z3,z5,z6]),(0,[z116,z2,z44,z3,z5,z6]),(0,[z1,z55,z144,z44,z5,z6]),(0,[z1,z89,z44,z3,z5,z6]),(0,[z110,z1,z2,z5,z70,z6]),(0,[z0,z1,z2,z1435,z5,z6])],[(0,[z51,z0,z2,z298,z5,z6]),(0,[z0,z1,z1436,z3,z5,z6]),(0,[z0,z914,z2,z3,z5,z6]),(0,[z0,z1,z2,z24,z5,z954])],[(0,[z49,z23,z44,z3,z5,z6])],[(0,[z0,z1,z3,z5,z6,z1437]),(0,[z51,z0,z1436,z3,z5,z6]),(0,[z0,z13,z3,z1179,z5,z6]),(0,[z0,z1,z3,z1139,z5,z6]),(0,[z0,z2,z5,z398,z1167,z6])],[(0,[z0,z1438,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z33,z6]),(0,[z19,z0,z1,z322,z3,z6])],[(0,[z48,z1,z171,z3,z5,z6]),(0,[z51,z19,z0,z3,z92,z6]),(0,[z51,z0,z2,z5,z304,z6]),(0,[z0,z93,z3,z35,z5,z162]),(0,[z1,z2,z5,z398,z6,z212])],[(0,[z0,z1,z1439,z3,z5,z6]),(0,[z19,z0,z1,z3,z540,z6])],[(1,[z1,z711,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z165]),(0,[z2,z13,z3,z5,z246,z6])],[(0,[z0,z1,z72,z3,z92,z6]),(0,[z110,z1,z3,z35,z5,z6])],[(0,[z51,z0,z2,z3,z550,z6]),(0,[z51,z0,z3,z5,z6,z165]),(0,[z51,z0,z998,z3,z5,z6]),(0,[z284,z0,z1,z3,z5,z394]),(0,[z0,z293,z3,z5,z6,z277]),(0,[z1,z2,z3,z5,z1440,z6])],[(0,[z1206,z2,z44,z3,z5,z6]),(0,[z0,z1,z1441,z3,z5,z6]),(0,[z183,z0,z2,z216,z5,z6]),(0,[z1442,z1,z2,z3,z5,z6])],[(0,[z48,z1,z2,z3,z159,z6]),(0,[z48,z1,z54,z60,z5,z6]),(0,[z299,z2,z44,z3,z5,z6]),(0,[z1,z2,z3,z1443,z5,z6]),(0,[z0,z2,z13,z3,z5,z289]),(0,[z231,z2,z13,z3,z5,z6]),(0,[z183,z231,z2,z3,z5,z6]),(0,[z157,z0,z1,z3,z6,z65]),(0,[z959,z0,z2,z397,z5,z6])],[(0,[z0,z1,z2,z1444,z3,z5]),(0,[z0,z85,z1,z3,z5,z6]),(0,[z1,z2,z3,z390,z6,z634])],[(0,[z0,z1,z2,z1445,z5,z6]),(0,[z48,z19,z1,z3,z210,z6]),(0,[z0,z1446,z1,z2,z3,z6]),(0,[z0,z2,z976,z3,z5,z6])],[(0,[z76,z18,z2,z3,z5,z6]),(0,[z39,z1,z2,z256,z5,z6])],[(0,[z71,z1,z2,z3,z1076,z6])],[(0,[z194,z2,z3,z5,z395,z6])],[(0,[z76,z1,z125,z3,z5,z6]),(0,[z0,z1447,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z1448,z6]),(0,[z19,z1,z44,z3,z92,z6])],[(0,[z48,z1,z2,z471,z5,z6]),(0,[z0,z1,z1048,z3,z5,z6]),(0,[z0,z1413,z2,z3,z5,z6]),(0,[z0,z2,z13,z590,z5,z6])],[(0,[z273,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z1023,z5,z6]),(0,[z36,z0,z1,z2,z20,z6]),(0,[z0,z127,z3,z487,z5,z6]),(0,[z0,z153,z2,z3,z14,z6])],[(0,[z0,z1,z3,z5,z137,z447]),(0,[z905,z1,z2,z3,z5,z6]),(0,[z2,z44,z3,z5,z6,z227]),(0,[z0,z1449,z2,z3,z5,z6]),(0,[z0,z1450,z2,z3,z5,z6]),(0,[z0,z1,z532,z144,z3,z5]),(0,[z0,z1,z3,z5,z6,z195]),(0,[z0,z1289,z2,z3,z5,z6])],[(0,[z69,z1,z2,z5,z528,z6]),(0,[z51,z81,z2,z3,z5,z6]),(0,[z0,z2,z3,z1451,z5,z6]),(0,[z0,z2,z13,z3,z387,z6])]],
   [[(0,[z19,z248,z1,z3,z213,z6]),(0,[z39,z2,z3,z5,z227,z62]),(0,[z1,z2,z3,z404,z6,z634])],[(0,[z0,z2,z184,z216,z5,z6])],[(0,[z0,z1,z3,z5,z6,z1452]),(0,[z39,z19,z1,z3,z5,z62]),(0,[z51,z0,z3,z5,z311,z6]),(0,[z107,z1,z2,z3,z477,z6]),(0,[z19,z0,z1,z3,z393,z6]),(0,[z19,z0,z1,z673,z3,z6]),(0,[z1453,z0,z1,z3,z5,z6]),(0,[z124,z0,z3,z5,z6,z371])],[(0,[z0,z243,z55,z3,z5,z6]),(0,[z1,z44,z3,z5,z800,z6]),(0,[z0,z369,z72,z3,z5,z6]),(0,[z334,z1,z3,z5,z6,z634]),(0,[z0,z93,z2,z3,z5,z722])],[(0,[z48,z2,z3,z5,z6,z258]),(0,[z0,z1,z2,z3,z5,z1201]),(0,[z1454,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z1455,z6]),(0,[z19,z0,z1,z3,z35,z6])],[(0,[z0,z1,z1411,z3,z5,z6]),(0,[z1456,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z1457,z6]),(0,[z1,z2,z3,z5,z6,z1458]),(0,[z0,z1,z2,z1459,z5,z6]),(0,[z51,z0,z2,z5,z343,z6]),(0,[z0,z1,z1460,z35,z5,z6]),(0,[z0,z2,z3,z150,z6,z258]),(0,[z373,z2,z3,z5,z343,z6])],[(0,[z19,z0,z1,z3,z234,z6]),(0,[z0,z1,z3,z1162,z45,z6]),(0,[z0,z1,z2,z3,z477,z6])],[(0,[z0,z1,z2,z3,z1461,z6]),(0,[z0,z1,z171,z3,z45,z6]),(0,[z0,z1,z2,z209,z992,z6])],[(0,[z51,z0,z139,z13,z5,z6]),(0,[z0,z1,z54,z20,z5,z6])],[(0,[z439,z143,z2,z3,z5,z6]),(0,[z48,z1,z2,z703,z5,z6]),(0,[z0,z2,z3,z1462,z5,z6])],[(0,[z0,z1,z2,z1463,z5,z6]),(0,[z0,z314,z2,z3,z5,z6]),(0,[z0,z13,z3,z1213,z5,z6]),(0,[z0,z2,z13,z3,z1464,z6]),(0,[z1,z2,z3,z5,z6,z1465]),(0,[z103,z1,z3,z5,z137,z6]),(0,[z0,z1,z2,z426,z16,z5])],[(1,[z0,z2,z3,z5,z722]),(0,[z0,z1,z2,z1466,z3,z5]),(0,[z0,z1,z3,z5,z137,z459]),(0,[z47,z1,z2,z24,z5,z6])],[(0,[z91,z1,z3,z5,z246,z6]),(0,[z51,z19,z0,z13,z5,z6]),(0,[z0,z52,z2,z5,z343,z6]),(0,[z1467,z1,z2,z3,z5,z6]),(0,[z19,z0,z83,z3,z5,z6]),(0,[z103,z1,z3,z35,z5,z6])],[(0,[z1,z2,z44,z3,z550,z6]),(0,[z48,z19,z1,z108,z5,z6]),(0,[z103,z2,z3,z5,z237,z6])],[(0,[z48,z1,z2,z3,z404,z6]),(0,[z0,z1,z2,z3,z5,z1468])],[(0,[z71,z1,z2,z3,z370,z6]),(0,[z0,z52,z139,z13,z5,z6]),(0,[z1,z2,z3,z506,z477,z6]),(0,[z1,z3,z95,z35,z5,z6])],[(0,[z645,z0,z2,z3,z337,z6]),(0,[z51,z198,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z1469]),(0,[z1,z3,z506,z35,z5,z6])],[(0,[z48,z1,z2,z480,z5,z6]),(0,[z1,z2,z1470,z3,z5,z6]),(0,[z0,z2,z13,z5,z612,z6]),(0,[z0,z1,z585,z3,z5,z6]),(0,[z0,z2,z3,z5,z1471,z6])],[(0,[z76,z1,z2,z3,z591,z6]),(0,[z0,z3,z35,z5,z795,z6]),(0,[z0,z1472,z2,z3,z5,z6]),(0,[z1,z3,z5,z840,z221,z6])],[(0,[z0,z391,z2,z3,z5,z6]),(0,[z0,z1149,z2,z3,z5,z6]),(0,[z51,z0,z2,z141,z5,z6]),(0,[z1,z2,z3,z5,z6,z1473]),(0,[z1,z2,z3,z5,z6,z1474])],[(0,[z1,z2,z3,z5,z176,z677]),(0,[z0,z2,z3,z1475,z5,z6]),(0,[z1476,z0,z1,z3,z5,z6])],[(0,[z0,z1477,z2,z3,z5,z6]),(0,[z51,z2,z44,z53,z5,z6]),(0,[z0,z1,z2,z942,z5,z6]),(0,[z0,z1,z2,z566,z3,z16]),(0,[z1478,z1,z2,z3,z5,z6])],[(0,[z44,z13,z3,z138,z5,z6]),(0,[z1,z3,z35,z5,z800,z6]),(0,[z157,z0,z1,z2,z532,z3])],[(0,[z19,z0,z1,z3,z661,z6]),(0,[z51,z0,z2,z365,z5,z6]),(0,[z0,z328,z2,z3,z5,z6])],[(0,[z1479,z0,z2,z3,z5,z6]),(0,[z1480,z0,z2,z3,z5,z6]),(0,[z2,z3,z5,z528,z343,z6])],[(0,[z71,z1,z2,z3,z542,z6]),(0,[z288,z2,z3,z5,z176,z6]),(0,[z0,z139,z23,z3,z5,z6]),(0,[z36,z0,z1,z189,z38,z6])],[(0,[z0,z1481,z1,z3,z5,z6]),(0,[z0,z22,z2,z3,z589,z6]),(0,[z0,z1,z3,z34,z150,z6])],[(0,[z0,z641,z42,z3,z5,z6]),(0,[z51,z0,z24,z35,z5,z6]),(0,[z183,z0,z2,z3,z5,z75])],[(0,[z48,z139,z13,z3,z5,z6]),(0,[z1482,z2,z13,z3,z5,z6]),(0,[z1,z2,z3,z5,z1126,z6])],[(0,[z48,z19,z1,z3,z16,z6])],[(0,[z19,z1,z3,z213,z92,z6]),(0,[z0,z1316,z13,z3,z5,z6])],[(0,[z19,z0,z1,z3,z550,z6])]],
   [[(0,[z48,z2,z5,z70,z343,z6]),(0,[z0,z1,z3,z35,z6,z652]),(0,[z145,z0,z1,z152,z3,z5])],[(0,[z0,z2,z3,z1483,z5,z6]),(0,[z48,z1,z2,z84,z5,z6]),(0,[z39,z1,z2,z3,z67,z62]),(0,[z0,z3,z35,z812,z5,z6]),(0,[z560,z157,z0,z1,z3,z6]),(0,[z103,z1,z3,z4,z5,z6])],[(0,[z0,z1,z2,z3,z1172,z6]),(0,[z51,z71,z2,z3,z213,z6]),(0,[z1,z2,z3,z5,z1484,z6]),(0,[z0,z1,z1485,z3,z5,z6])],[(0,[z1,z2,z3,z5,z1486,z6]),(0,[z19,z1,z3,z82,z384,z6]),(0,[z0,z153,z2,z5,z398,z6])],[(0,[z19,z21,z1,z3,z92,z6]),(0,[z48,z2,z3,z5,z37,z6]),(0,[z975,z1,z2,z3,z5,z6]),(0,[z1487,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z1488,z5,z6]),(0,[z1,z2,z3,z5,z289,z8])],[(0,[z424,z1,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z304,z75])],[(0,[z129,z1,z2,z3,z5,z62]),(0,[z0,z143,z2,z3,z390,z6]),(0,[z0,z1,z2,z3,z1178,z6]),(0,[z76,z344,z2,z3,z5,z6]),(0,[z288,z146,z2,z3,z5,z6]),(0,[z0,z22,z2,z3,z264,z6]),(0,[z19,z0,z2,z3,z286,z6]),(0,[z0,z1428,z3,z35,z5,z6])],[(0,[z0,z2,z3,z82,z516,z6]),(0,[z0,z1,z2,z24,z5,z25])],[(0,[z1,z2,z3,z1489,z5,z6]),(0,[z0,z1,z2,z3,z1490,z6]),(0,[z183,z0,z2,z3,z390,z75])],[(0,[z19,z0,z1,z3,z700,z6]),(0,[z48,z1,z2,z5,z100,z6]),(0,[z1,z2,z3,z5,z528,z6]),(0,[z0,z1,z256,z35,z5,z6]),(0,[z51,z0,z2,z24,z5,z25]),(0,[z0,z1491,z2,z3,z5,z6]),(0,[z19,z0,z1,z73,z3,z6]),(0,[z0,z2,z3,z5,z6,z1492])],[(0,[z1,z2,z3,z5,z6,z1493])],[(0,[z0,z2,z3,z5,z423,z6]),(0,[z2,z44,z3,z278,z5,z6]),(0,[z493,z1,z2,z3,z267,z6]),(0,[z19,z81,z1,z3,z5,z6]),(0,[z0,z1,z3,z270,z5,z6])],[(0,[z0,z1494,z2,z3,z5,z6]),(0,[z0,z2,z3,z121,z45,z6]),(0,[z0,z139,z3,z5,z516,z6]),(0,[z0,z1,z2,z3,z740,z6]),(0,[z0,z1,z111,z3,z35,z6]),(0,[z122,z1,z2,z397,z5,z6]),(0,[z0,z1,z3,z1495,z387,z6])],[(0,[z1496,z1,z2,z3,z5,z6]),(0,[z0,z1,z1404,z3,z268,z6])],[(0,[z129,z0,z2,z3,z5,z75]),(0,[z51,z179,z180,z3,z5,z6]),(1,[z752,z1,z44,z3,z6])],[(0,[z0,z1,z61,z3,z5,z6]),(0,[z0,z1,z2,z3,z63,z6]),(0,[z0,z1,z2,z1497,z5,z6]),(0,[z0,z139,z3,z138,z5,z6]),(0,[z0,z3,z35,z5,z237,z6]),(0,[z19,z1,z2,z3,z246,z6])],[(0,[z0,z66,z2,z3,z5,z6]),(0,[z19,z0,z41,z3,z82,z6]),(0,[z0,z1498,z2,z3,z5,z6]),(0,[z157,z179,z0,z1,z3,z6]),(0,[z19,z0,z3,z213,z423,z6]),(0,[z19,z0,z13,z3,z250,z6])],[(0,[z51,z48,z2,z209,z5,z6]),(0,[z51,z0,z61,z3,z5,z6]),(0,[z39,z2,z13,z3,z5,z62]),(0,[z51,z0,z2,z3,z63,z6]),(0,[z1499,z0,z13,z3,z5,z6])],[(0,[z1500,z1,z2,z3,z5,z6]),(0,[z51,z110,z2,z3,z5,z6]),(0,[z0,z1,z171,z3,z16,z6])],[],[(0,[z19,z0,z1,z3,z363,z6]),(0,[z0,z1,z256,z5,z6,z165]),(0,[z0,z111,z2,z3,z286,z6])],[(0,[z19,z299,z0,z3,z5,z6]),(0,[z1,z125,z3,z329,z5,z6]),(0,[z0,z2,z3,z5,z6,z1501])],[(0,[z947,z0,z13,z3,z5,z6]),(0,[z1,z1502,z2,z3,z5,z6]),(0,[z0,z1003,z2,z3,z5,z6])],[(0,[z0,z22,z2,z3,z82,z6]),(0,[z0,z1296,z2,z3,z5,z6])],[(0,[z1,z2,z3,z5,z1346,z6]),(0,[z1,z139,z44,z3,z5,z6])],[(0,[z48,z1,z2,z216,z5,z6]),(0,[z1503,z0,z2,z3,z5,z6]),(0,[z19,z0,z1,z1466,z3,z5])],[(0,[z0,z1,z3,z67,z35,z6]),(0,[z51,z2,z3,z5,z6,z238]),(0,[z0,z1,z3,z1504,z5,z6]),(0,[z1505,z0,z1,z3,z387,z6])],[(0,[z36,z48,z19,z1,z3,z6]),(0,[z39,z51,z2,z3,z5,z62]),(0,[z0,z111,z2,z3,z237,z6])],[(0,[z0,z1506,z2,z3,z5,z6]),(0,[z51,z2,z44,z5,z70,z6]),(0,[z0,z127,z364,z3,z5,z6])],[(0,[z0,z1,z2,z3,z1205,z6]),(0,[z48,z19,z1,z3,z92,z6]),(0,[z51,z273,z2,z3,z5,z6]),(0,[z0,z1507,z2,z3,z5,z6])],[(0,[z0,z759,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z1508,z6]),(0,[z0,z1,z2,z3,z789,z5])],[(0,[z51,z48,z19,z3,z5,z6]),(0,[z48,z83,z2,z3,z5,z6]),(0,[z1,z2,z1509,z3,z5,z6]),(0,[z1510,z0,z1,z3,z5,z6])]],
   [[(0,[z273,z1,z3,z35,z5,z6]),(0,[z19,z241,z1,z3,z82,z6]),(0,[z1,z2,z1511,z3,z5,z6]),(0,[z1,z3,z35,z5,z6,z238])],[(0,[z407,z1,z2,z3,z213,z6]),(0,[z0,z292,z42,z3,z5,z6]),(0,[z402,z2,z132,z3,z5,z6]),(0,[z1512,z2,z13,z3,z5,z6]),(0,[z0,z1,z1513,z3,z5,z6]),(0,[z980,z0,z1,z152,z3,z6])],[(0,[z0,z1,z1210,z3,z5,z6]),(0,[z0,z1012,z2,z3,z5,z6])],[(0,[z0,z2,z3,z5,z6,z1514]),(0,[z19,z0,z1,z3,z382,z6])],[(0,[z0,z1,z42,z3,z159,z6]),(0,[z0,z1,z1515,z3,z5,z6])],[(0,[z19,z523,z0,z1,z3,z6])],[(0,[z19,z0,z1,z3,z704,z6])],[(0,[z0,z1,z3,z1294,z5,z6]),(0,[z0,z1,z2,z5,z1516,z6]),(0,[z0,z2,z1517,z3,z5,z6])],[(0,[z1,z44,z3,z1245,z5,z6]),(0,[z0,z116,z2,z3,z5,z6]),(0,[z544,z1,z2,z5,z70,z6])],[(0,[z0,z143,z2,z216,z5,z6]),(0,[z0,z1,z3,z4,z550,z6]),(0,[z0,z1,z532,z3,z5,z65]),(0,[z486,z1,z3,z5,z189,z6])],[(0,[z0,z1,z3,z764,z80,z6]),(0,[z51,z40,z2,z3,z92,z6]),(0,[z124,z0,z2,z3,z5,z6]),(0,[z1,z2,z3,z1518,z5,z6]),(0,[z157,z0,z1,z3,z35,z6]),(0,[z194,z1,z2,z24,z5,z6])],[(0,[z81,z1,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z63,z6]),(0,[z51,z19,z0,z3,z589,z6])],[(0,[z0,z1,z3,z5,z1519,z6]),(0,[z0,z139,z3,z5,z45,z6]),(0,[z183,z231,z2,z3,z5,z75])],[(0,[z48,z2,z3,z5,z237,z6]),(0,[z241,z369,z2,z3,z5,z6]),(0,[z1520,z1,z2,z3,z5,z6])],[(1,[z767,z2,z3,z5,z6]),(0,[z0,z1521,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z1522,z6]),(0,[z19,z71,z1,z3,z213,z6]),(0,[z19,z0,z3,z5,z343,z6])],[(0,[z76,z155,z2,z3,z5,z6]),(0,[z0,z1,z2,z1523,z3,z5]),(0,[z19,z0,z1,z3,z45,z6])],[(0,[z0,z1,z3,z5,z769,z6]),(0,[z544,z1,z3,z35,z5,z6]),(0,[z1,z2,z3,z5,z1524,z6]),(0,[z145,z0,z1,z5,z64,z65]),(0,[z0,z385,z3,z5,z137,z6])],[(0,[z1,z1525,z2,z3,z5,z6]),(0,[z0,z2,z1526,z3,z5,z6]),(0,[z51,z273,z2,z53,z5,z6]),(0,[z0,z1,z2,z3,z1324,z6]),(0,[z0,z1,z73,z3,z1207,z6])],[(0,[z1,z2,z3,z654,z5,z6]),(0,[z288,z2,z3,z5,z92,z6]),(0,[z0,z2,z3,z82,z740,z6]),(0,[z0,z385,z3,z35,z5,z6])],[(0,[z0,z1,z2,z5,z398,z6]),(0,[z1261,z1,z2,z3,z5,z6])],[(0,[z19,z0,z1,z3,z210,z6]),(0,[z0,z13,z3,z5,z1288,z6])],[(0,[z0,z1,z2,z3,z1527,z6]),(0,[z0,z2,z921,z3,z5,z6]),(0,[z0,z2,z13,z322,z5,z6])],[(0,[z1528,z0,z2,z3,z5,z6]),(0,[z48,z1,z1168,z3,z5,z6]),(0,[z0,z391,z3,z35,z5,z6]),(0,[z51,z0,z334,z3,z5,z6]),(0,[z486,z2,z13,z3,z5,z6])],[(0,[z48,z299,z2,z3,z5,z6]),(0,[z1,z9,z44,z3,z5,z6]),(0,[z1529,z1,z2,z3,z5,z6]),(0,[z19,z275,z1,z3,z16,z6])],[(0,[z0,z1,z1530,z3,z5,z6]),(0,[z0,z1,z1531,z3,z5,z6]),(0,[z48,z1,z2,z24,z16,z5]),(0,[z19,z0,z13,z3,z213,z6]),(0,[z51,z169,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z1532,z6])],[(0,[z1533,z0,z2,z3,z5,z6])],[(0,[z51,z0,z2,z670,z5,z6]),(0,[z51,z0,z2,z3,z1532,z6]),(0,[z852,z1,z3,z5,z311,z6]),(0,[z122,z1,z3,z60,z5,z6]),(0,[z0,z1,z55,z397,z5,z6]),(0,[z0,z328,z3,z35,z5,z6])],[(0,[z0,z1,z2,z3,z1534,z6]),(0,[z51,z204,z2,z3,z5,z6]),(0,[z19,z0,z223,z3,z16,z6])],[(0,[z0,z22,z2,z216,z5,z6]),(0,[z19,z1,z3,z384,z5,z6]),(0,[z19,z0,z3,z432,z5,z6]),(0,[z1,z55,z198,z144,z5,z6]),(0,[z19,z0,z1,z3,z286,z6])],[(0,[z0,z1,z3,z5,z6,z761])],[(0,[z0,z1535,z2,z3,z5,z6]),(0,[z19,z110,z1,z3,z5,z6]),(0,[z183,z0,z3,z35,z5,z75]),(0,[z0,z1,z46,z3,z5,z525])],[(0,[z41,z2,z3,z5,z6,z646]),(0,[z0,z1,z2,z3,z1006,z6]),(0,[z1,z2,z5,z167,z1119,z6]),(0,[z19,z0,z1,z3,z538,z6]),(0,[z0,z2,z3,z1536,z5,z6]),(0,[z1,z2,z3,z150,z6,z238]),(0,[z1537,z0,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z72,z3,z5,z6]),(0,[z0,z1,z2,z1538,z3,z5])],[(0,[z2,z44,z3,z5,z395,z6]),(0,[z0,z1,z3,z150,z35,z6])],[(0,[z19,z0,z1,z3,z230,z6]),(0,[z48,z1,z3,z5,z234,z6]),(0,[z51,z0,z72,z3,z5,z6])],[(0,[z0,z921,z23,z3,z5,z6]),(0,[z19,z0,z1,z3,z237,z6])],[(0,[z282,z1,z2,z44,z5,z6]),(0,[z0,z1,z2,z3,z67,z6]),(0,[z19,z0,z1,z3,z211,z6]),(0,[z19,z0,z1,z294,z3,z6])],[(0,[z104,z2,z132,z3,z5,z6]),(0,[z1403,z19,z1,z3,z5,z6]),(0,[z1539,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z16,z398,z154])],[(0,[z51,z0,z2,z3,z67,z6]),(0,[z0,z1,z3,z591,z6,z165])],[(0,[z290,z1,z2,z3,z5,z233]),(0,[z288,z0,z2,z3,z591,z6]),(0,[z0,z1,z2,z3,z1540,z6]),(0,[z0,z1,z3,z5,z189,z6])],[(0,[z551,z19,z1,z3,z92,z6]),(0,[z1,z2,z3,z5,z1541,z6]),(0,[z1542,z1,z2,z3,z5,z6]),(0,[z1,z3,z1543,z35,z5,z6]),(0,[z0,z1,z2,z426,z14,z6])],[(0,[z146,z1,z2,z3,z5,z6]),(0,[z19,z1,z44,z3,z5,z6]),(0,[z51,z0,z2,z3,z1129,z6]),(0,[z51,z0,z3,z5,z189,z6]),(0,[z19,z273,z1,z3,z5,z6]),(0,[z0,z1,z585,z73,z3,z6])],[(0,[z0,z1544,z2,z3,z5,z6]),(0,[z48,z2,z3,z286,z5,z6]),(0,[z2,z13,z3,z5,z746,z6]),(0,[z0,z1,z2,z1545,z5,z6]),(0,[z0,z1,z2,z5,z64,z6]),(0,[z19,z0,z1,z3,z246,z6]),(0,[z1,z585,z3,z5,z8,z6])],[(0,[z0,z66,z2,z5,z70,z6]),(0,[z0,z2,z3,z1546,z5,z6])],[(0,[z0,z1,z1547,z3,z5,z6]),(0,[z0,z1,z2,z3,z1076,z6]),(0,[z51,z0,z2,z5,z64,z6])],[(0,[z19,z0,z1,z3,z452,z6])],[(0,[z47,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z1548,z5,z6])],[(0,[z1,z180,z711,z3,z5,z6]),(0,[z1,z2,z3,z5,z1549,z6])],[(0,[z48,z19,z1,z3,z26,z6]),(0,[z0,z2,z426,z13,z5,z6]),(0,[z1,z2,z3,z1550,z5,z6])],[(0,[z21,z369,z2,z3,z5,z6]),(0,[z40,z1,z2,z3,z210,z6]),(0,[z51,z19,z0,z53,z5,z6]),(0,[z1,z3,z35,z5,z528,z6])],[(0,[z0,z1,z3,z35,z63,z6]),(0,[z19,z1,z3,z35,z246,z6])],[(0,[z48,z1,z2,z3,z268,z6]),(0,[z0,z66,z3,z35,z5,z6]),(0,[z114,z1,z2,z3,z5,z1201]),(0,[z204,z1,z2,z3,z16,z6]),(0,[z0,z1,z1551,z3,z5,z6])],[(0,[z0,z2,z13,z3,z5,z6]),(0,[z19,z1,z44,z3,z82,z6]),(0,[z169,z1,z2,z3,z5,z6]),(0,[z1552,z0,z2,z3,z5,z6]),(0,[z0,z1,z397,z5,z137,z6]),(0,[z36,z0,z1,z2,z94,z38]),(0,[z0,z1286,z1,z3,z5,z6])],[(0,[z19,z0,z1,z3,z236,z6]),(0,[z1553,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z1554]),(0,[z0,z3,z35,z5,z6,z348])],[(0,[z0,z2,z13,z3,z421,z6]),(0,[z282,z19,z0,z1,z3,z6]),(0,[z15,z218,z2,z3,z5,z6]),(0,[z0,z1,z397,z35,z5,z6])],[(0,[z19,z1,z331,z44,z3,z6]),(0,[z71,z1,z2,z3,z142,z6]),(0,[z0,z1,z2,z3,z1001,z6]),(0,[z19,z0,z1,z3,z308,z6])],[(0,[z0,z1,z3,z5,z1162,z6]),(0,[z0,z2,z1555,z3,z5,z6]),(0,[z1,z2,z3,z387,z6,z87])],[(0,[z51,z48,z2,z13,z5,z6]),(0,[z0,z2,z3,z5,z1263,z6]),(0,[z203,z1,z2,z3,z63,z6]),(0,[z0,z1,z2,z3,z1556,z6]),(0,[z0,z1,z3,z14,z751,z6])],[(0,[z0,z1,z2,z24,z5,z672])],[(0,[z1,z2,z3,z5,z176,z187]),(0,[z0,z1177,z2,z3,z5,z6])],[(0,[z91,z123,z2,z3,z5,z6]),(0,[z51,z282,z0,z2,z5,z6]),(0,[z0,z1,z2,z3,z1557,z6]),(0,[z524,z0,z2,z3,z5,z182]),(0,[z0,z2,z532,z13,z3,z5])],[(0,[z48,z1,z125,z3,z5,z6]),(0,[z0,z2,z13,z5,z197,z6]),(0,[z0,z2,z3,z82,z6,z178]),(0,[z1,z2,z532,z3,z506,z5])],[(0,[z143,z637,z2,z3,z5,z6]),(0,[z374,z2,z3,z274,z5,z6]),(0,[z0,z111,z3,z35,z237,z6])],[(0,[z391,z2,z3,z5,z176,z6])]],
   [[(0,[z1,z2,z44,z3,z67,z6]),(0,[z0,z1,z3,z487,z159,z6])],[(0,[z0,z2,z13,z3,z390,z6]),(0,[z0,z1558,z2,z3,z5,z6])],[(0,[z19,z0,z461,z3,z5,z6]),(1,[z0,z1,z3,z5,z761]),(0,[z0,z1,z293,z24,z5,z6])],[(0,[z48,z1,z1357,z3,z5,z6]),(0,[z48,z19,z1,z3,z250,z6]),(0,[z0,z116,z2,z5,z70,z6])],[(0,[z51,z0,z2,z5,z483,z6])],[(0,[z1,z2,z3,z1559,z5,z6]),(0,[z183,z0,z2,z3,z5,z555]),(0,[z0,z2,z3,z5,z6,z1560]),(0,[z0,z328,z585,z3,z5,z6]),(0,[z124,z0,z2,z5,z70,z6])],[(0,[z91,z1,z3,z80,z5,z6]),(0,[z48,z102,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1561]),(0,[z1,z2,z44,z5,z64,z6]),(0,[z1562,z0,z1,z3,z5,z6]),(0,[z51,z218,z2,z3,z5,z6])],[(0,[z1563,z0,z2,z3,z5,z6]),(0,[z19,z204,z1,z3,z5,z6]),(0,[z0,z1,z216,z5,z6,z74])],[(0,[z102,z0,z1,z3,z591,z6]),(0,[z1,z2,z3,z1564,z5,z6])],[(0,[z2,z44,z3,z5,z6,z258]),(0,[z51,z424,z2,z3,z5,z6]),(0,[z0,z1,z2,z1565,z5,z6]),(0,[z0,z2,z1566,z3,z5,z6])],[(0,[z1,z2,z3,z5,z1076,z6])],[(0,[z0,z116,z3,z35,z5,z6])],[(0,[z122,z1,z2,z3,z5,z6]),(0,[z1,z1567,z2,z3,z5,z6])],[(0,[z0,z123,z3,z35,z5,z6]),(0,[z124,z0,z3,z35,z5,z6]),(0,[z145,z0,z385,z3,z5,z6]),(0,[z0,z1,z3,z1120,z5,z6])],[(0,[z0,z1,z3,z838,z5,z6]),(0,[z48,z1,z3,z138,z5,z6]),(0,[z1,z44,z3,z1309,z5,z6]),(0,[z81,z1,z3,z35,z5,z6]),(0,[z51,z0,z2,z249,z3,z5]),(0,[z13,z3,z829,z138,z5,z6]),(0,[z241,z2,z3,z5,z162,z6]),(0,[z19,z0,z1402,z3,z5,z6]),(0,[z19,z0,z1,z584,z3,z6])],[(0,[z0,z1,z2,z1568,z5,z6]),(0,[z19,z0,z1,z3,z657,z6])],[(0,[z1569,z1,z2,z3,z5,z6]),(0,[z1,z2,z1570,z3,z5,z6]),(0,[z1,z152,z44,z3,z5,z6]),(0,[z0,z105,z42,z3,z5,z6]),(0,[z530,z0,z2,z13,z5,z6]),(0,[z0,z1571,z2,z3,z5,z6]),(0,[z0,z1572,z2,z3,z5,z6]),(0,[z0,z2,z3,z1573,z5,z6])],[(0,[z51,z0,z2,z256,z5,z6]),(0,[z19,z0,z153,z3,z5,z6]),(0,[z0,z1,z2,z24,z268,z25])],[(0,[z0,z2,z5,z126,z6,z227]),(0,[z19,z0,z127,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1574])],[(0,[z0,z1575,z2,z3,z5,z6]),(0,[z0,z1576,z2,z3,z5,z6])],[(0,[z48,z1,z2,z3,z591,z6]),(0,[z0,z13,z3,z5,z234,z6]),(0,[z1029,z0,z1,z3,z591,z6]),(0,[z0,z1,z2,z3,z1577,z6]),(0,[z0,z2,z3,z5,z6,z1578]),(0,[z0,z1,z46,z479,z3,z5]),(0,[z124,z47,z2,z3,z5,z6])],[(0,[z40,z123,z2,z3,z5,z6]),(0,[z373,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z16,z618])],[(0,[z1,z2,z3,z5,z1579,z6]),(0,[z1,z2,z532,z44,z3,z5]),(0,[z49,z81,z2,z3,z5,z6]),(0,[z145,z0,z13,z3,z5,z65]),(0,[z19,z0,z1236,z3,z5,z6])],[(0,[z0,z1,z1580,z3,z5,z6]),(0,[z1581,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1582,z5,z6]),(0,[z1583,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1584,z5,z6]),(0,[z48,z93,z2,z3,z5,z162]),(0,[z19,z1401,z1,z3,z5,z6]),(0,[z19,z0,z1,z5,z64,z6])],[(0,[z36,z0,z1,z35,z38,z6])],[(0,[z380,z1,z2,z44,z5,z6]),(0,[z369,z180,z2,z3,z5,z6]),(0,[z0,z1,z791,z3,z5,z6]),(0,[z51,z44,z3,z80,z5,z6]),(0,[z0,z2,z3,z5,z6,z277]),(0,[z0,z1,z2,z1585,z5,z6]),(0,[z1529,z1,z3,z35,z5,z6])],[(0,[z1,z2,z3,z401,z92,z6]),(0,[z0,z1,z2,z3,z1586,z6]),(0,[z0,z1,z152,z3,z5,z6])],[(0,[z0,z156,z3,z35,z5,z6]),(0,[z1587,z1,z2,z3,z5,z6])],[(0,[z48,z1,z2,z44,z5,z6]),(0,[z1,z2,z3,z5,z6,z1265]),(0,[z0,z1,z1139,z60,z5,z6]),(0,[z1588,z1,z2,z3,z5,z6])],[(0,[z1,z2,z44,z5,z483,z6])],[(0,[z48,z2,z44,z13,z5,z6]),(0,[z51,z0,z2,z869,z5,z6]),(0,[z122,z1,z2,z3,z428,z6])]],
   [[(0,[z0,z2,z13,z5,z126,z6]),(0,[z36,z0,z1,z585,z38,z6])],[(0,[z0,z1,z3,z1495,z5,z6])],[(0,[z48,z1,z3,z5,z6,z931]),(0,[z48,z1,z2,z3,z428,z6]),(0,[z39,z288,z2,z3,z5,z6]),(0,[z1388,z1,z2,z3,z5,z6]),(0,[z19,z1,z3,z5,z6,z238]),(0,[z0,z153,z2,z3,z16,z6])],[(0,[z48,z1,z3,z188,z5,z6]),(0,[z1,z2,z44,z73,z209,z6]),(0,[z51,z0,z2,z517,z5,z6]),(0,[z0,z1,z249,z3,z35,z5]),(0,[z19,z0,z1,z1143,z5,z6])],[(0,[z51,z69,z2,z44,z5,z6]),(0,[z0,z1,z2,z1589,z5,z6]),(0,[z1,z2,z3,z5,z6,z1590]),(0,[z0,z1,z46,z3,z5,z663]),(0,[z19,z1225,z1,z3,z5,z6])],[(0,[z21,z177,z2,z3,z5,z6]),(0,[z0,z1,z1591,z3,z5,z6]),(0,[z0,z1,z2,z1460,z5,z6])],[(0,[z0,z52,z2,z869,z5,z6]),(0,[z1396,z1,z2,z3,z5,z6])],[(0,[z1592,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z808]),(0,[z51,z0,z1591,z3,z5,z6])],[(0,[z0,z2,z3,z5,z967,z6]),(0,[z0,z1,z3,z159,z35,z6]),(0,[z19,z0,z1,z24,z3,z16])],[(0,[z2,z44,z3,z5,z37,z6])],[(0,[z241,z1,z2,z3,z5,z6]),(0,[z0,z93,z2,z3,z5,z656])],[(0,[z0,z1593,z2,z3,z5,z6]),(0,[z1,z2,z3,z213,z1076,z6]),(0,[z231,z1,z3,z5,z6,z74]),(0,[z0,z1594,z2,z3,z5,z6])],[(0,[z157,z1,z2,z44,z3,z6]),(0,[z0,z2,z869,z53,z5,z6]),(0,[z0,z2,z389,z3,z163,z6]),(0,[z146,z1,z3,z35,z5,z6])],[(0,[z0,z2,z1595,z3,z5,z6]),(0,[z1,z2,z1276,z3,z5,z6]),(0,[z36,z0,z1,z2,z24,z16]),(0,[z0,z1,z3,z5,z1596,z6])],[(0,[z183,z241,z2,z3,z5,z6])],[(0,[z0,z1,z2,z5,z1597,z6]),(0,[z19,z0,z1,z5,z1160,z6]),(0,[z1505,z0,z1,z3,z5,z6]),(0,[z1598,z0,z1,z2,z3,z6])],[(0,[z0,z1,z3,z1599,z5,z6]),(0,[z0,z2,z788,z3,z5,z6])],[(0,[z0,z1,z2,z3,z1068,z6]),(0,[z58,z177,z2,z3,z5,z6]),(0,[z1,z44,z3,z5,z234,z6]),(0,[z1,z2,z44,z5,z571,z6]),(0,[z0,z1,z3,z5,z1600,z6]),(0,[z0,z1,z55,z1139,z5,z6]),(0,[z0,z1,z3,z5,z289,z189])],[(0,[z71,z1,z2,z3,z26,z6]),(0,[z0,z851,z13,z3,z5,z6]),(0,[z1,z2,z1601,z3,z5,z6]),(0,[z0,z1,z3,z1602,z5,z6])],[(0,[z1,z2,z3,z5,z1603,z6]),(0,[z0,z1,z2,z3,z1604,z5]),(0,[z145,z0,z243,z3,z5,z6]),(0,[z19,z0,z239,z3,z5,z6])],[(0,[z2,z13,z3,z829,z5,z6]),(0,[z0,z1605,z2,z3,z5,z6]),(0,[z124,z0,z2,z3,z268,z6])],[(0,[z407,z1,z180,z3,z5,z6]),(0,[z0,z2,z5,z70,z758,z6]),(0,[z19,z424,z1,z3,z5,z6]),(0,[z19,z0,z1,z73,z209,z6]),(0,[z0,z2,z5,z64,z1471,z6])],[(0,[z0,z2,z1606,z3,z5,z6]),(0,[z1,z1607,z2,z3,z5,z6])],[(0,[z0,z1,z3,z67,z6,z165]),(0,[z1552,z0,z3,z35,z5,z6]),(0,[z0,z1,z55,z681,z5,z6]),(0,[z169,z1,z3,z35,z5,z6]),(0,[z0,z1608,z2,z3,z5,z6])],[(0,[z0,z1,z309,z3,z35,z6]),(0,[z391,z2,z3,z5,z92,z6]),(0,[z0,z1,z111,z3,z311,z6]),(0,[z1609,z1,z2,z3,z5,z6]),(0,[z1610,z1,z2,z3,z5,z6])],[(0,[z0,z2,z3,z428,z6,z258])],[(0,[z19,z0,z1,z3,z401,z6]),(0,[z0,z1,z2,z1611,z5,z6]),(0,[z0,z585,z13,z3,z5,z6]),(0,[z19,z0,z1,z249,z3,z5]),(0,[z1612,z0,z2,z3,z5,z6])],[(0,[z51,z0,z2,z184,z5,z6])],[(0,[z0,z1,z2,z73,z992,z6])],[(0,[z19,z0,z1,z256,z5,z6]),(0,[z1151,z1,z3,z35,z5,z6]),(0,[z1510,z1,z3,z5,z221,z6])],[(0,[z288,z2,z44,z3,z5,z6]),(0,[z203,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z1613,z3,z6]),(0,[z0,z1,z2,z5,z954,z25])],[(0,[z0,z1,z2,z3,z1614,z6]),(0,[z0,z1,z3,z1615,z5,z6]),(0,[z0,z879,z2,z5,z398,z6])]],
   [[(0,[z1,z180,z2,z3,z421,z6]),(0,[z0,z13,z3,z138,z5,z6]),(0,[z1078,z1,z2,z3,z5,z6])],[(0,[z0,z1,z55,z5,z192,z6]),(0,[z0,z1616,z2,z3,z5,z6]),(0,[z0,z1566,z3,z35,z5,z6]),(0,[z0,z1,z1617,z3,z5,z6])],[(0,[z1618,z0,z2,z3,z5,z6]),(0,[z19,z0,z15,z3,z45,z6]),(0,[z0,z83,z2,z249,z3,z5])],[(0,[z1,z711,z134,z3,z5,z6]),(0,[z179,z243,z180,z3,z5,z6]),(0,[z0,z2,z3,z5,z1619,z6]),(0,[z51,z0,z2,z24,z5,z70]),(0,[z486,z1,z2,z3,z5,z289])],[(0,[z51,z0,z2,z436,z5,z6]),(0,[z1620,z1,z2,z3,z5,z6]),(0,[z0,z1558,z3,z35,z5,z6])],[(0,[z143,z2,z3,z5,z6,z639]),(0,[z91,z248,z1,z3,z5,z6]),(0,[z0,z1,z1621,z3,z5,z6]),(0,[z1478,z1,z2,z5,z398,z6])],[(0,[z0,z2,z3,z5,z6,z1622]),(0,[z51,z2,z654,z53,z5,z6]),(0,[z2,z13,z3,z5,z6,z238]),(0,[z103,z1,z3,z351,z5,z6])],[(0,[z0,z1,z921,z3,z5,z6]),(0,[z19,z0,z1,z56,z3,z6]),(0,[z145,z0,z1,z3,z5,z761])],[(0,[z44,z13,z3,z80,z5,z6]),(0,[z1,z2,z3,z5,z6,z1623])],[(0,[z0,z1,z2,z3,z1624,z6]),(0,[z0,z127,z2,z3,z5,z6])],[],[(0,[z51,z48,z2,z60,z5,z6]),(0,[z1,z2,z3,z213,z267,z6])],[(0,[z0,z1625,z2,z3,z5,z6]),(0,[z1626,z1,z2,z3,z5,z6]),(0,[z183,z0,z334,z3,z5,z75])],[(0,[z0,z139,z3,z5,z304,z6]),(0,[z0,z127,z3,z5,z161,z6]),(0,[z122,z1,z3,z5,z137,z6]),(0,[z0,z1,z2,z397,z150,z6])],[(0,[z0,z2,z3,z1627,z5,z6]),(0,[z48,z19,z1,z24,z5,z6]),(0,[z1082,z0,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z162,z130]),(1,[z0,z1,z54,z532,z5])],[(0,[z218,z1,z2,z3,z5,z6]),(0,[z157,z0,z1,z144,z3,z6]),(0,[z169,z1,z3,z5,z6,z195])],[(0,[z133,z41,z2,z3,z5,z6]),(0,[z48,z2,z3,z5,z343,z6]),(0,[z0,z1,z2,z3,z5,z1628]),(0,[z19,z69,z1,z44,z5,z6]),(0,[z0,z139,z184,z3,z5,z6]),(0,[z19,z0,z1,z3,z307,z6])],[(0,[z48,z1,z2,z442,z5,z6]),(0,[z51,z757,z2,z3,z5,z6]),(0,[z947,z0,z1,z13,z3,z6])],[(0,[z564,z76,z2,z3,z5,z6]),(0,[z1,z2,z44,z3,z1226,z6])],[(0,[z1,z125,z507,z3,z5,z6]),(0,[z0,z1,z364,z3,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1629])],[(0,[z48,z1,z2,z298,z5,z6]),(0,[z1,z293,z44,z3,z5,z6]),(0,[z0,z1630,z2,z3,z5,z6]),(0,[z51,z0,z364,z3,z5,z6])],[(0,[z1,z46,z44,z3,z5,z137])],[(0,[z19,z203,z1,z3,z5,z6]),(0,[z0,z1,z3,z912,z138,z6]),(0,[z0,z15,z3,z311,z45,z6]),(0,[z1,z2,z3,z1631,z5,z6])],[(0,[z1,z57,z44,z3,z5,z6]),(0,[z51,z0,z13,z35,z5,z6]),(0,[z1,z3,z35,z5,z6,z87])],[(0,[z41,z2,z3,z158,z5,z6]),(0,[z0,z1632,z2,z3,z5,z6]),(0,[z0,z1633,z2,z3,z5,z6])],[(0,[z0,z1634,z2,z3,z5,z6]),(0,[z1583,z1,z3,z35,z5,z6])],[(0,[z19,z0,z435,z3,z82,z6]),(0,[z0,z328,z3,z5,z189,z6])],[(0,[z21,z767,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z1635,z6]),(0,[z1,z2,z3,z5,z221,z6]),(0,[z0,z55,z172,z144,z5,z6]),(0,[z19,z963,z1,z3,z5,z6])],[(0,[z48,z1,z2,z3,z550,z6]),(0,[z48,z1,z3,z5,z6,z165]),(0,[z1,z44,z3,z138,z5,z6]),(0,[z0,z1,z139,z3,z5,z6]),(0,[z0,z1,z2,z249,z3,z477]),(0,[z0,z1,z46,z152,z3,z5])],[(0,[z183,z0,z2,z3,z5,z639]),(0,[z19,z91,z1,z3,z92,z6]),(0,[z51,z48,z2,z53,z5,z6]),(0,[z48,z2,z3,z432,z5,z6]),(0,[z0,z2,z3,z821,z5,z6]),(0,[z19,z0,z13,z3,z5,z6]),(0,[z51,z2,z3,z95,z5,z6]),(0,[z0,z2,z13,z3,z268,z6])],[(0,[z51,z0,z139,z3,z5,z6]),(0,[z19,z0,z1,z3,z337,z6]),(0,[z36,z19,z0,z1,z3,z6])]],
   [[(0,[z69,z1,z2,z44,z5,z6]),(0,[z1636,z1,z2,z3,z5,z6]),(0,[z0,z1,z532,z152,z3,z5]),(0,[z1588,z1,z3,z35,z5,z6])],[(0,[z1499,z0,z1,z3,z5,z6]),(0,[z36,z19,z0,z1,z108,z6]),(0,[z0,z1,z2,z3,z5,z289])],[(0,[z19,z0,z1,z3,z415,z6]),(0,[z48,z15,z2,z3,z45,z6]),(0,[z48,z1,z2,z59,z5,z6]),(0,[z69,z2,z44,z13,z5,z6]),(0,[z1637,z1,z2,z3,z5,z6]),(0,[z2,z3,z5,z6,z348,z212])],[(0,[z51,z91,z134,z3,z5,z6]),(0,[z48,z1057,z1,z3,z5,z6]),(0,[z0,z156,z2,z3,z14,z6]),(0,[z51,z0,z2,z3,z5,z289]),(0,[z0,z1,z1638,z3,z5,z6])],[(0,[z51,z0,z57,z3,z5,z6]),(0,[z51,z0,z2,z583,z5,z6]),(0,[z1,z2,z3,z16,z212,z154])],[(0,[z0,z2,z3,z5,z1639,z6]),(0,[z0,z1,z293,z3,z5,z6])],[(0,[z1323,z1,z2,z3,z5,z6]),(0,[z947,z0,z1,z3,z5,z6]),(0,[z1,z2,z1640,z3,z5,z6]),(0,[z36,z0,z1,z2,z289,z38]),(0,[z0,z2,z3,z1641,z5,z6])],[(0,[z48,z1,z2,z3,z1448,z6]),(0,[z0,z85,z15,z3,z45,z6])],[(0,[z1,z1570,z3,z35,z5,z6]),(0,[z51,z2,z3,z5,z6,z634]),(0,[z183,z0,z3,z5,z74,z75]),(0,[z1,z2,z3,z5,z1642,z6]),(0,[z0,z1643,z2,z3,z5,z6])],[(0,[z48,z1,z2,z411,z5,z6]),(0,[z314,z2,z44,z3,z5,z6]),(0,[z1644,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z1180,z3,z5])],[(0,[z1,z2,z3,z5,z100,z62]),(0,[z0,z776,z3,z80,z5,z6]),(0,[z0,z1,z72,z3,z14,z6]),(0,[z51,z2,z3,z5,z1484,z6]),(0,[z1326,z0,z2,z3,z5,z6]),(0,[z19,z1,z2,z3,z95,z6])],[(0,[z0,z166,z2,z13,z5,z6]),(0,[z0,z1,z2,z3,z387,z6])],[(0,[z48,z1,z3,z5,z311,z6]),(0,[z51,z2,z3,z5,z8,z6]),(0,[z0,z2,z3,z5,z6,z1645]),(0,[z0,z1,z54,z152,z5,z6])],[(0,[z0,z255,z2,z3,z421,z6]),(0,[z51,z48,z2,z24,z5,z6]),(0,[z1646,z1,z2,z3,z5,z6]),(0,[z51,z0,z2,z3,z387,z6]),(0,[z241,z1,z3,z35,z5,z6]),(0,[z1,z2,z3,z5,z6,z1647])],[(0,[z1,z2,z332,z256,z5,z6]),(0,[z19,z0,z1,z3,z354,z6]),(0,[z0,z364,z13,z3,z5,z6]),(0,[z1648,z0,z1,z3,z5,z6]),(0,[z1,z2,z1649,z3,z5,z6])],[(0,[z51,z244,z0,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1650]),(0,[z1651,z1,z2,z3,z5,z6]),(0,[z0,z54,z432,z60,z5,z6]),(0,[z1,z2,z1652,z3,z5,z6]),(0,[z486,z1,z2,z94,z3,z5]),(0,[z0,z2,z3,z5,z1653,z6])],[(0,[z114,z2,z13,z3,z5,z176]),(0,[z0,z1,z2,z3,z5,z1654]),(0,[z0,z1,z1655,z3,z5,z6]),(0,[z36,z0,z1,z2,z289,z6])],[(0,[z1,z1134,z2,z3,z5,z6]),(0,[z0,z1,z1656,z3,z5,z6]),(0,[z2,z3,z5,z37,z8,z6])],[(0,[z0,z1,z1657,z3,z5,z6]),(0,[z1,z2,z3,z1658,z5,z6]),(0,[z127,z3,z35,z5,z246,z6]),(0,[z1,z3,z35,z5,z8,z6]),(0,[z1220,z1,z3,z35,z5,z6]),(0,[z47,z1,z2,z24,z5,z25]),(0,[z0,z2,z1077,z426,z5,z6])],[(0,[z76,z218,z2,z3,z5,z6]),(0,[z19,z1,z44,z3,z14,z6]),(0,[z0,z1,z2,z3,z1659,z6]),(0,[z51,z1553,z2,z3,z5,z6])],[(0,[z1660,z1,z2,z3,z5,z6]),(0,[z0,z1,z1661,z3,z5,z6])],[(0,[z0,z1,z1662,z3,z5,z6]),(0,[z15,z2,z44,z3,z45,z6]),(0,[z1663,z1,z2,z3,z5,z6]),(0,[z0,z798,z2,z3,z5,z6])],[(0,[z39,z288,z2,z3,z5,z62]),(0,[z424,z2,z13,z3,z5,z6]),(0,[z0,z1,z2,z3,z1464,z6]),(1,[z0,z1,z2,z992,z6]),(0,[z1,z2,z3,z1374,z5,z6])],[(0,[z0,z1,z2,z3,z1664,z6]),(0,[z19,z0,z2,z3,z423,z6])],[(0,[z1,z2,z260,z44,z5,z6]),(0,[z122,z385,z2,z3,z5,z6])],[(0,[z76,z1,z2,z256,z5,z6]),(0,[z0,z49,z333,z3,z5,z6]),(0,[z19,z0,z1,z3,z366,z6]),(0,[z103,z1,z3,z34,z5,z6])],[(0,[z145,z0,z1,z3,z5,z408]),(0,[z1665,z0,z2,z3,z5,z6])],[(0,[z48,z385,z2,z3,z5,z6]),(0,[z0,z1,z1666,z3,z5,z6]),(0,[z1648,z0,z1,z3,z390,z6]),(0,[z0,z1,z3,z60,z150,z6])],[(0,[z51,z0,z2,z30,z5,z70])],[(0,[z0,z2,z3,z278,z5,z6]),(0,[z0,z15,z2,z3,z464,z6]),(0,[z0,z243,z3,z60,z5,z6]),(0,[z1,z2,z44,z3,z5,z289]),(0,[z51,z0,z2,z675,z5,z6]),(0,[z1612,z0,z3,z35,z5,z6])],[(0,[z0,z105,z172,z3,z5,z6]),(0,[z19,z0,z1,z3,z372,z6]),(0,[z19,z0,z3,z5,z6,z1578]),(0,[z169,z1,z2,z3,z14,z6]),(0,[z169,z2,z3,z5,z6,z348])],[]],
   [[(0,[z0,z1,z2,z24,z5,z233]),(0,[z19,z0,z1,z3,z688,z6]),(0,[z0,z1,z3,z1155,z5,z6]),(0,[z1667,z1,z2,z3,z5,z6]),(0,[z0,z1,z216,z35,z5,z6]),(0,[z0,z1,z3,z390,z6,z74]),(0,[z0,z1,z24,z35,z5,z25])],[(0,[z48,z1,z2,z365,z5,z6]),(0,[z0,z15,z2,z3,z400,z6])],[(0,[z0,z1668,z2,z3,z5,z6]),(0,[z1669,z1,z2,z3,z5,z6])],[(0,[z0,z369,z2,z3,z5,z6]),(0,[z39,z1,z2,z3,z5,z408]),(0,[z0,z1,z2,z3,z1670,z6]),(0,[z36,z51,z19,z0,z3,z6]),(0,[z0,z1,z3,z5,z6,z1158]),(0,[z0,z85,z13,z3,z5,z6]),(0,[z1671,z0,z2,z3,z5,z6])],[(0,[z1,z3,z506,z80,z5,z6]),(0,[z19,z1,z198,z3,z5,z6]),(0,[z0,z1,z144,z1139,z5,z6]),(0,[z19,z0,z1,z3,z358,z6]),(0,[z0,z1616,z3,z35,z5,z6])],[(0,[z0,z1,z1672,z3,z5,z6]),(0,[z0,z49,z3,z5,z237,z6]),(0,[z1,z2,z3,z1673,z5,z6])],[(0,[z1674,z1,z2,z3,z5,z6])],[(0,[z1,z2,z44,z3,z387,z6]),(0,[z0,z2,z94,z3,z5,z37])],[(0,[z19,z0,z1,z3,z213,z6]),(0,[z19,z0,z123,z3,z5,z6]),(0,[z1482,z1,z2,z3,z5,z6])],[(0,[z0,z1,z54,z477,z60,z6]),(0,[z0,z1,z3,z5,z813,z6])],[(0,[z0,z1,z2,z3,z1675,z6]),(0,[z0,z1,z3,z404,z6,z74]),(0,[z0,z127,z3,z5,z137,z6])],[(0,[z0,z22,z2,z3,z370,z6])],[(0,[z1,z125,z134,z3,z5,z6]),(0,[z0,z1,z1419,z3,z5,z6]),(0,[z0,z1,z1176,z3,z5,z6]),(0,[z0,z127,z3,z35,z5,z6])],[(0,[z183,z19,z0,z3,z82,z6]),(0,[z36,z19,z0,z1,z70,z6]),(1,[z980,z0,z1,z3,z6]),(0,[z373,z461,z2,z3,z5,z6]),(0,[z0,z1,z2,z426,z16,z6])],[(0,[z104,z143,z2,z3,z5,z6]),(0,[z0,z1,z2,z1676,z5,z6])],[(0,[z48,z1,z1061,z3,z5,z6]),(0,[z0,z13,z3,z5,z6,z165]),(0,[z51,z0,z2,z94,z3,z5])],[(0,[z1,z2,z3,z1543,z5,z6]),(0,[z47,z19,z1,z3,z5,z6])],[(0,[z21,z2,z3,z5,z230,z6]),(0,[z0,z1,z711,z3,z5,z6]),(0,[z48,z1,z2,z24,z5,z450]),(0,[z1,z2,z3,z1076,z92,z6]),(0,[z635,z0,z333,z3,z5,z6]),(0,[z231,z2,z3,z5,z45,z6]),(0,[z231,z1,z2,z216,z5,z6])],[(0,[z1677,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z1678,z6]),(0,[z218,z1,z3,z35,z5,z6])],[(0,[z0,z2,z256,z5,z6,z227]),(0,[z0,z1,z1016,z3,z5,z6]),(0,[z145,z0,z385,z3,z5,z65])],[],[(0,[z910,z0,z2,z256,z5,z6]),(0,[z0,z1,z3,z428,z35,z6])],[(0,[z0,z1679,z2,z3,z5,z6]),(0,[z51,z19,z0,z3,z35,z6]),(0,[z51,z0,z2,z3,z16,z154])],[(0,[z1,z2,z3,z5,z1063,z6])],[(0,[z0,z3,z35,z5,z6,z227]),(0,[z36,z51,z0,z2,z38,z6]),(0,[z0,z2,z184,z3,z5,z130]),(0,[z0,z1,z3,z5,z6,z371]),(1,[z145,z0,z1,z397,z5]),(0,[z0,z1,z1680,z3,z5,z6]),(0,[z0,z1,z2,z426,z3,z16])],[(0,[z0,z1681,z2,z3,z5,z6]),(0,[z1,z2,z1277,z216,z5,z6])],[(0,[z0,z1,z1058,z3,z5,z6]),(0,[z1,z2,z256,z5,z176,z6]),(0,[z0,z1,z2,z256,z591,z6]),(0,[z0,z1,z3,z60,z159,z6]),(0,[z51,z0,z3,z5,z6,z371]),(0,[z0,z2,z3,z390,z162,z6])],[(0,[z352,z19,z0,z3,z45,z6]),(0,[z1682,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z3,z16,z394])],[(0,[z48,z1073,z2,z3,z5,z6]),(0,[z48,z66,z2,z3,z5,z6]),(0,[z0,z105,z42,z3,z63,z6]),(0,[z51,z0,z1058,z3,z5,z6]),(0,[z0,z3,z5,z311,z237,z6]),(0,[z1,z3,z35,z5,z1113,z6]),(0,[z0,z1633,z3,z35,z5,z6])],[(0,[z91,z255,z2,z3,z5,z6]),(0,[z48,z1,z2,z3,z1075,z6]),(0,[z1,z2,z3,z5,z1683,z6]),(0,[z40,z1,z2,z3,z688,z6]),(0,[z49,z218,z2,z3,z5,z6])],[(0,[z51,z0,z2,z86,z5,z6])],[(0,[z0,z1,z3,z813,z250,z6])]],
   [[(0,[z0,z2,z784,z397,z5,z6]),(0,[z0,z1,z293,z5,z70,z6])],[(0,[z22,z2,z3,z82,z384,z6]),(0,[z19,z0,z1,z1287,z5,z6]),(0,[z0,z1,z3,z5,z1684,z6])],[(0,[z19,z1,z44,z3,z35,z6]),(1,[z19,z0,z3,z423,z6]),(0,[z0,z1,z872,z3,z5,z6])],[(0,[z48,z22,z2,z3,z82,z6]),(0,[z0,z1,z2,z1685,z5,z6]),(0,[z0,z1,z5,z398,z6,z195])],[(0,[z48,z223,z2,z3,z5,z6]),(0,[z391,z2,z44,z3,z5,z6]),(0,[z0,z1,z3,z35,z5,z289]),(0,[z145,z122,z1,z3,z5,z65])],[(0,[z0,z42,z3,z138,z5,z6]),(0,[z0,z1,z3,z5,z137,z117]),(0,[z19,z0,z1,z3,z95,z6])],[(0,[z930,z1,z3,z138,z5,z6]),(0,[z1,z3,z1631,z35,z5,z6])],[(1,[z1,z2,z750,z5,z6]),(0,[z48,z1,z59,z35,z5,z6]),(0,[z51,z125,z44,z3,z5,z6])],[(0,[z1,z3,z35,z5,z246,z6]),(0,[z19,z0,z1,z3,z1207,z6]),(0,[z1,z1060,z3,z35,z5,z6])],[(0,[z145,z48,z1,z2,z24,z5]),(0,[z0,z1,z3,z358,z5,z65])],[(0,[z39,z1,z2,z3,z5,z1201]),(0,[z0,z1,z3,z5,z6,z74]),(0,[z929,z51,z0,z3,z5,z6]),(0,[z103,z13,z3,z35,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1686]),(0,[z1687,z1,z2,z3,z5,z6]),(0,[z19,z1,z1013,z3,z5,z6])],[(0,[z19,z1,z143,z3,z213,z6]),(0,[z124,z2,z44,z3,z5,z6]),(0,[z1,z44,z3,z5,z6,z165]),(0,[z51,z0,z3,z5,z6,z74])],[(0,[z1512,z1,z2,z3,z5,z6]),(0,[z1074,z1,z2,z5,z167,z6]),(0,[z0,z1,z2,z3,z150,z6]),(0,[z36,z0,z1,z585,z3,z6]),(0,[z1,z2,z1688,z3,z5,z6])],[(0,[z51,z0,z2,z200,z5,z6]),(0,[z19,z0,z1,z397,z5,z6])],[(0,[z1689,z0,z2,z3,z5,z6])],[(0,[z1,z2,z44,z3,z16,z154]),(0,[z1,z2,z803,z397,z5,z6])],[(0,[z288,z76,z2,z3,z5,z6]),(0,[z1,z2,z3,z1690,z5,z6]),(0,[z0,z1,z3,z1034,z5,z6])],[(0,[z0,z49,z3,z5,z311,z6]),(0,[z1,z2,z3,z5,z1216,z6]),(0,[z0,z1,z3,z35,z7,z6])],[(0,[z0,z2,z3,z5,z395,z6]),(0,[z19,z0,z1,z3,z131,z6]),(0,[z1691,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z727,z3,z6])],[(0,[z0,z1,z2,z1692,z5,z6])],[(0,[z48,z1,z2,z3,z823,z6]),(0,[z0,z3,z5,z234,z1378,z6]),(0,[z0,z1061,z13,z3,z5,z6]),(0,[z19,z0,z1,z1303,z5,z6])],[(0,[z41,z2,z3,z329,z5,z6]),(0,[z48,z123,z2,z3,z5,z6]),(0,[z0,z334,z1,z216,z5,z6]),(0,[z0,z1,z532,z3,z35,z5])],[(0,[z0,z1,z3,z5,z137,z151]),(0,[z1693,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z1694,z6])],[(0,[z1,z2,z3,z5,z176,z1201]),(0,[z0,z1695,z2,z3,z5,z6])],[(0,[z0,z1,z3,z1390,z5,z6])],[(0,[z19,z0,z1,z1306,z5,z6]),(0,[z1,z2,z3,z1696,z5,z6])],[(0,[z508,z41,z2,z3,z5,z6]),(0,[z51,z19,z0,z73,z3,z6]),(0,[z1,z2,z3,z1697,z5,z6]),(0,[z1,z3,z5,z6,z74,z634]),(0,[z19,z0,z1,z94,z3,z5]),(0,[z145,z1,z3,z5,z238,z65])],[(0,[z0,z2,z13,z442,z5,z6]),(0,[z19,z0,z1,z1307,z5,z6])],[(0,[z179,z1,z198,z3,z5,z6]),(0,[z0,z2,z1698,z3,z5,z6]),(0,[z0,z22,z2,z3,z286,z6]),(0,[z19,z0,z328,z3,z5,z6]),(0,[z1699,z1,z2,z3,z5,z6])],[],[(0,[z48,z19,z1,z44,z5,z6]),(0,[z1,z2,z3,z5,z1700,z6]),(0,[z47,z2,z13,z3,z5,z6]),(0,[z0,z2,z3,z5,z1409,z6]),(0,[z0,z1608,z3,z270,z5,z6])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 16 512 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 32 1024 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 448) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 448).take 447) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 895).take 461) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1356).take 386) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1742)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [448, 447, 461, 386] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 118).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 118).take 132).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 250).take 130).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 380).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 487).take 133).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 620).take 122).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 742).take 124).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc7 : chunkOK 5 ((bkB.flatten.drop 866).take 122).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc8 : chunkOK 5 ((bkB.flatten.drop 988).take 36).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 1024)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [118, 132, 130, 107, 133, 122, 124, 122, 36] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_cons pc7 (windowsF_cons pc8 (windowsF_nil pcend)))))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 32) (nb2 := 1024) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_83269

theorem PEqualNP.Outside.L_meta_83269 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901270152 * 2 ^ 32 + 2827526272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901270152 * 2 ^ 32 + 2827526272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83269.solve