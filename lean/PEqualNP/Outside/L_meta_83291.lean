import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83291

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
  Nat.testBit (3903367168 * 2 ^ 32 + 2827528192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x402000abb5b35b5b#64 ++ 0xfeffc1ffffffffff#64 : BitVec 128),
   (0x28141e585c58adc5#64 ++ 0x6db7fe787c78ffc7#64 : BitVec 128),
   (0x190c6f1d8e8d38e8#64 ++ 0xb75b7f9f8f8f38f8#64 : BitVec 128),
   (0x0482f7e00b6ec0b6#64 ++ 0xfb9effe00fffc0ff#64 : BitVec 128),
   (0x0381fbf6e00ff600#64 ++ 0x3de37ffff00fff00#64 : BitVec 128),
   (0x007ffdff7ff00000#64 ++ 0xc1fc7ffffff00000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x007ffdff7ff00000 0xc1fc7ffffff00000

def z1 : W := mkw 0x0080f3e0000ec000 0x39827fe0000fc000

def z2 : W := mkw 0x0381fbf6e00ff600 0x3de37ffff00fff00

def z3 : W := mkw 0x190c6f1d8e8d38e8 0xb75b7f9f8f8f38f8

def z4 : W := mkw 0x28141e585c58adc5 0x6db7fe787c78ffc7

def z5 : W := mkw 0x4020000bb4911b49 0x0461001ff0003f00

def z6 : W := mkw 0x402000abb5b35b5b 0xfeffc1ffffffffff

def z7 : W := mkw 0x007f98ff75f00000 0x40e4007ff0700000

def z8 : W := mkw 0x0482f7e00b6ec0b6 0xfb9effe00fffc0ff

def z9 : W := mkw 0x44a290e23172c317 0x48a480607070c707

def z10 : W := mkw 0x2c82f7e00b6eedf7 0xff9fffe00fffffff

def z11 : W := mkw 0x0001f9f660000000 0x01e07ffff0000000

def z12 : W := mkw 0x4020000915b0095b 0xc21c80000ff000ff

def z13 : W := mkw 0x002000ab35b00000 0xc0fc41fffff00000

def z14 : W := mkw 0x280002000008adc5 0x2c0380000008ffc7

def z15 : W := mkw 0x180c67090e8c08e8 0xb31a7f800f8f00f8

def z16 : W := mkw 0x682002abb5bbffdf 0xfeffc1ffffffffff

def z17 : W := mkw 0x4020000bb4911b49 0x6cf7c07ffc78ffc7

def z18 : W := mkw 0x000077400a4c80a4 0xfb9effe00fffc0ff

def z19 : W := mkw 0x0383fff6eb6ff600 0xfdff7fffffffff00

def z20 : W := mkw 0x000c6d1d0e800000 0x81587f9f8f800000

def z21 : W := mkw 0x048290e00162c016 0x488480600070c007

def z22 : W := mkw 0x391c7f5ddeddbded 0xffffffffffffffff

def z23 : W := mkw 0x007d08bf75b00000 0xc0fc41fffff00000

def z24 : W := mkw 0x01006b14800d3000 0x35437f9f800f3800

def z25 : W := mkw 0x028190e26002c600 0x08a000607000c700

def z26 : W := mkw 0x180c04090e8008e8 0x821800000f8000f8

def z27 : W := mkw 0x20101a505058a505 0x6da7fe787078ff07

def z28 : W := mkw 0x0080f3e0012ec012 0xfb9effe00fffc0ff

def z29 : W := mkw 0x03800200800ff600 0x3c030000000fff00

def z30 : W := mkw 0x19000209848d38e8 0xb65b419f8f8f38f8

def z31 : W := mkw 0x0000164008488084 0x6996fe600c78c0c7

def z32 : W := mkw 0x2c96fff85f7eedf7 0xffbffff87fffffff

def z33 : W := mkw 0x0002f5e00b600000 0xc19c7fe00ff00000

def z34 : W := mkw 0x4000000080035b5b 0x3e038000000fffff

def z35 : W := mkw 0x683404091df009df 0xc21c80000ff000ff

def z36 : W := mkw 0x68341efbfdfbffdf 0xffffffffffffffff

def z37 : W := mkw 0x068390e26162c616 0x48a480607070c707

def z38 : W := mkw 0x28141a585418ad41 0x2da37e787008ff00

def z39 : W := mkw 0x0000000814100941 0x6cb7c0787c78ffc7

def z40 : W := mkw 0x007ffdf76be00000 0x81483f8783800000

def z41 : W := mkw 0x0b85fffeec0ffec0 0x3df37ffffc0fffc0

def z42 : W := mkw 0x0000000000000000 0x0000000000000000

def z43 : W := mkw 0x442204091ff009ff 0xc21c80000ff000ff

def z44 : W := mkw 0x007ffdff7ff00941 0xedfffffffff8ffc7

def z45 : W := mkw 0x28141c585c5009c5 0x41b4fe787c7000c7

def z46 : W := mkw 0x006be1a723a00000 0x8048018783800000

def z47 : W := mkw 0x402000a3a1a3521a 0x9248018783870038

def z48 : W := mkw 0x03010816e0013600 0x0461001ff0003f00

def z49 : W := mkw 0x000000a2a0035200 0x3ce341fff00fff00

def z50 : W := mkw 0x0000000080035200 0x3c030000000fff00

def z51 : W := mkw 0x0281f9f66002c600 0x09e07ffff000c700

def z52 : W := mkw 0x000067000a0c00a0 0xb31a7f800f8f00f8

def z53 : W := mkw 0x1d8efffd8feff8fe 0xffdfffff8ffff8ff

def z54 : W := mkw 0x000067098e8d18e8 0xb75b7f9f8f8f38f8

def z55 : W := mkw 0x2010104050508505 0x48a480607070c707

def z56 : W := mkw 0x207ffdff7ff08505 0xc9fcfffffff0c707

def z57 : W := mkw 0x000016481c5889c5 0x6db7fe787c78ffc7

def z58 : W := mkw 0x00141c585c500000 0x41b47e787c700000

def z59 : W := mkw 0x406be1afb7b35b5b 0xfeffc1ffffffffff

def z60 : W := mkw 0x04a2f7eb3ffec0b6 0xfbfeffffffffc0ff

def z61 : W := mkw 0x0482e1a003264032 0x9208018003870038

def z62 : W := mkw 0x287d1e5f7cd8adc5 0x6df7fe7ffc78ffc7

def z63 : W := mkw 0x04801640084ec0b6 0x7b96fe600c7fc0ff

def z64 : W := mkw 0x190c6f1d0e8c20a0 0x81587f9f8f800000

def z65 : W := mkw 0x000204000b600000 0xc01c00000ff00000

def z66 : W := mkw 0x000190e260000000 0x00a0006070000000

def z67 : W := mkw 0x4020000230100301 0x0020000070000700

def z68 : W := mkw 0x1b800200800ffee8 0x3e030000000ffff8

def z69 : W := mkw 0x0008610502800000 0x8048018783800000

def z70 : W := mkw 0x190c7f5dce8dbce8 0xbffb7fffff8ffff8

def z71 : W := mkw 0x2800000000002d41 0x0401000000003f00

def z72 : W := mkw 0x280002000008a484 0x0000000000000000

def z73 : W := mkw 0x0783fff6eb6ff6b6 0xffffffffffffffff

def z74 : W := mkw 0x000000a220000000 0x00e041fff0000000

def z75 : W := mkw 0x19000200800d38e8 0x36030000000f38f8

def z76 : W := mkw 0x43a1fbfff5bfff5b 0xffffffffffffffff

def z77 : W := mkw 0x03fffffffffff600 0xfdff7fffffffff00

def z78 : W := mkw 0x0402f5e00b6000b6 0xc39cffe00ff000ff

def z79 : W := mkw 0x04ffffff7ffec0b6 0xfbfeffffffffc0ff

def z80 : W := mkw 0x000c6f1d0e8c00a0 0xb35a7f9f8f8f00f8

def z81 : W := mkw 0x1b81fbf6e00ffee8 0x3fe37ffff00ffff8

def z82 : W := mkw 0x1b8dffffee8ffee8 0xbffb7fffff8ffff8

def z83 : W := mkw 0x190c6f1d9e9d39e9 0xffffffffffffffff

def z84 : W := mkw 0x28141c585c502d41 0x45b57e787c703f00

def z85 : W := mkw 0x040204000a4000a4 0x0000000000000000

def z86 : W := mkw 0x000000a001224012 0xfa9ec1e00fffc0ff

def z87 : W := mkw 0x0381fb54400ca400 0x01003e0000000000

def z88 : W := mkw 0x1d8eff540a4ca0a4 0x01003e0000000000

def z89 : W := mkw 0x1b0d081fe4813e48 0x0461001ff0003f00

def z90 : W := mkw 0x402000ab35b0095b 0xc2fcc1fffff000ff

def z91 : W := mkw 0x1108610582851028 0x9248018783870038

def z92 : W := mkw 0x68000200800bffdf 0x3e038000000fffff

def z93 : W := mkw 0x006bf9f763a00000 0x81e87ffff3800000

def z94 : W := mkw 0x281404081c5009c5 0x401480000c7000c7

def z95 : W := mkw 0x0482f7e00a4ec0a4 0x39827fe0000fc000

def z96 : W := mkw 0x2814081854102d41 0x0421001870003f00

def z97 : W := mkw 0x0080e1a000064000 0x1000018000070000

def z98 : W := mkw 0x0020000b34900000 0x0060001ff0000000

def z99 : W := mkw 0x000067000a0c00a0 0x01003e0000000000

def z100 : W := mkw 0x190c6f140a0c20a0 0x01003e0000000000

def z101 : W := mkw 0x007390e271700000 0x40a4006070700000

def z102 : W := mkw 0x391c6f1d9edd39ed 0xf75fff9f8fff38ff

def z103 : W := mkw 0x44a2f7ebbfffdbff 0xffffffffffffffff

def z104 : W := mkw 0x280016400848adc5 0x6d97fe600c78ffc7

def z105 : W := mkw 0x407ffdfffff35b5b 0xffffffffffffffff

def z106 : W := mkw 0x007df9ff74900000 0x01e07ffff0000000

def z107 : W := mkw 0x007e04091ff00000 0xc01c00000ff00000

def z108 : W := mkw 0x00001a585418ad41 0x6db7fe787c78ffc7

def z109 : W := mkw 0x0002f7e00b6c00a0 0xf39e7fe00fff00f8

def z110 : W := mkw 0x04800200000ec0b6 0x3a028000000fc0ff

def z111 : W := mkw 0x00001a504008a400 0x01003e0000000000

def z112 : W := mkw 0x19040e188c0d38e8 0x37137e180c0f38f8

def z113 : W := mkw 0x0402000001600016 0x4004800000700007

def z114 : W := mkw 0x59000200800f7bfb 0x3e038000000fffff

def z115 : W := mkw 0x582c04abbfb35bfb 0xfeffc1ffffffffff

def z116 : W := mkw 0x03011a56e009b600 0x2de37e7ff008ff00

def z117 : W := mkw 0x190c6f1c0e0c28e0 0x25137e180c0838c0

def z118 : W := mkw 0x01000200800d3000 0x34030000000f3800

def z119 : W := mkw 0x03ffffff7ffca400 0xc1fc7ffffff00000

def z120 : W := mkw 0x038192e2e00ff600 0x3ca30060700fff00

def z121 : W := mkw 0x1108000580811008 0x0040000780000000

def z122 : W := mkw 0x603010ebf5f3df5f 0xfeffc1ffffffffff

def z123 : W := mkw 0x391c6f1dde9d3de9 0xb77b7f9fff8f3ff8

def z124 : W := mkw 0x1d8c6f1d8e8ff8fe 0xbf5bff9f8f8ff8ff

def z125 : W := mkw 0x42a190e27132c713 0x48a480607070c707

def z126 : W := mkw 0x6834081bf4913f49 0x0461001ff0003f00

def z127 : W := mkw 0x0482f5e00b62c016 0xc99cffe00ff0c007

def z128 : W := mkw 0x00800200000ec000 0x38020000000fc000

def z129 : W := mkw 0x1d0e6f1d8fed38fe 0xf75fff9f8fff38ff

def z130 : W := mkw 0x391c081dd4913d49 0x0461001ff0003f00

def z131 : W := mkw 0x002c6dbf3fb00000 0xc1fc7ffffff00000

def z132 : W := mkw 0x180c000904800848 0x0000000000000000

def z133 : W := mkw 0x28147f585e5cade5 0xffbffff87fffffff

def z134 : W := mkw 0x0000104040008400 0x08a000607000c700

def z135 : W := mkw 0x402000abb5b35b5b 0x9669019ff3873f38

def z136 : W := mkw 0x28141e59dcd9bdcd 0xffffffffffffffff

def z137 : W := mkw 0x592c6fbfafaf7afa 0xb75b7f9f8f8f38f8

def z138 : W := mkw 0x281406081c58adc5 0x6c1780000c78ffc7

def z139 : W := mkw 0x0381fff6e84ff684 0x7df7fffffc7fffc7

def z140 : W := mkw 0x43a1fbfff49fff49 0x3de37ffff00fff00

def z141 : W := mkw 0x0000000984811848 0xb65b419f8f8f38f8

def z142 : W := mkw 0x08000200000828c0 0x24030000000838c0

def z143 : W := mkw 0x0482f7400a4c80a4 0x01003e0000000000

def z144 : W := mkw 0x0003fdf66b600000 0xc1fc7ffffff00000

def z145 : W := mkw 0x000000aab4135b41 0x7cf7c1fffc7fffc7

def z146 : W := mkw 0x1900000080013848 0x0401000000003800

def z147 : W := mkw 0x000000a2a0035200 0x1040018780070000

def z148 : W := mkw 0x08040e180c0828c0 0x25137e180c0838c0

def z149 : W := mkw 0x0015fdfe7c500000 0x41f47ffffc700000

def z150 : W := mkw 0x683404abbdf35bdf 0xfeffc1ffffffffff

def z151 : W := mkw 0x402000a3a1a3521a 0xfadec1e78fffc0ff

def z152 : W := mkw 0x0783e1a6a3275232 0x9248018783870038

def z153 : W := mkw 0x00001a504008a400 0x2da37e787008ff00

def z154 : W := mkw 0x2814081854102d41 0x6cb7c0787c78ffc7

def z155 : W := mkw 0x00000200000c00a0 0x32020000000f00f8

def z156 : W := mkw 0x281c7f5d5ed8adc5 0xedfffffffff8ffc7

def z157 : W := mkw 0x0381e1a6a0075200 0x1040018780070000

def z158 : W := mkw 0x0021f9ff75b00000 0xc1fc7ffffff00000

def z159 : W := mkw 0x512861a7a3a7523a 0x9248018783870038

def z160 : W := mkw 0x005ffd544a400000 0x01003e0000000000

def z161 : W := mkw 0x0000000994911949 0xfeffc1ffffffffff

def z162 : W := mkw 0x040204000b6000b6 0xc21c80000ff000ff

def z163 : W := mkw 0x190c081d84813848 0x0441001f80003800

def z164 : W := mkw 0x005ffdf66a400000 0x01e07ffff0000000

def z165 : W := mkw 0x0381fbf6e12ff612 0xffffffffffffffff

def z166 : W := mkw 0x44a2e1abb7b75b7b 0xfeffc1ffffffffff

def z167 : W := mkw 0x0002f7e00b688084 0xe99effe00ff8c0c7

def z168 : W := mkw 0x08040e181c1829c1 0x6db7fe787c78ffc7

def z169 : W := mkw 0x592c6fbfbfbf7bfb 0xffffffffffffffff

def z170 : W := mkw 0x007d081f74900000 0x0060001ff0000000

def z171 : W := mkw 0x197d081ff4913848 0x0461001ff0003800

def z172 : W := mkw 0x191c7f5ddedd38e8 0xf7ff7fffffff38f8

def z173 : W := mkw 0x03dffff6ea4ff600 0x3de37ffff00fff00

def z174 : W := mkw 0x4020000101a0001a 0x8208000003800038

def z175 : W := mkw 0x402000aba5a35a5a 0xb65b419f8f8f38f8

def z176 : W := mkw 0x0001f95440000000 0x01003e0000000000

def z177 : W := mkw 0x0002f5e00b624012 0xfb9effe00fffc0ff

def z178 : W := mkw 0x0000691400000000 0x01407f9f80000000

def z179 : W := mkw 0x190c06098e8d38e8 0xb61b00000f8f38f8

def z180 : W := mkw 0x0381f9f6e0075200 0x11e07ffff0070000

def z181 : W := mkw 0x407390e271724313 0x48a480607070c707

def z182 : W := mkw 0x007f0c1f7ff00000 0xc07c001ffff00000

def z183 : W := mkw 0x03010006a0011200 0x0040000780000000

def z184 : W := mkw 0x080404080c0008c0 0x001000000c0000c0

def z185 : W := mkw 0x381c1e595ed8aded 0xefbffe787ff8ffff

def z186 : W := mkw 0x0482f7400b6c80b6 0xc31cbe000ff000ff

def z187 : W := mkw 0x028000000002c600 0x080000000000c700

def z188 : W := mkw 0x037ffdfffff13600 0xc5fd7ffffff03f00

def z189 : W := mkw 0x2816fff85f78adc5 0xedbffff87ff8ffc7

def z190 : W := mkw 0x0000164008488084 0x01003e0000000000

def z191 : W := mkw 0x39000200800dbded 0x3e038000000fffff

def z192 : W := mkw 0x28141e504848a484 0x01003e0000000000

def z193 : W := mkw 0x04fffdff7ff64032 0xd3fc7ffffff70038

def z194 : W := mkw 0x005ffdf44b600000 0xc19c7fe00ff00000

def z195 : W := mkw 0x381c04091ed009ed 0xc21c80000ff000ff

def z196 : W := mkw 0x402000aa35324b53 0x6cb7c0787c78ffc7

def z197 : W := mkw 0x407ffdfffff3521a 0xd3fc7ffffff70038

def z198 : W := mkw 0x1bfffffffffffee8 0xffff7ffffffffff8

def z199 : W := mkw 0x0020000915b00000 0xc01c00000ff00000

def z200 : W := mkw 0x04fffdff7ff2c016 0xc9fcfffffff0c007

def z201 : W := mkw 0x0482e1a003264032 0xfa9ec1e00fffc0ff

def z202 : W := mkw 0x44800200800fdbff 0x3e038000000fffff

def z203 : W := mkw 0x402000a231324313 0x48a480607070c707

def z204 : W := mkw 0x28141e585c58a484 0x41b47e787c700000

def z205 : W := mkw 0x40a0f3ebb5bfdb5b 0xffffffffffffffff

def z206 : W := mkw 0x287fffff7ff8adc5 0xedfffffffff8ffc7

def z207 : W := mkw 0x03016b16e00d3600 0x35637f9ff00f3f00

def z208 : W := mkw 0x0180fbf4800ff000 0x3dc37fff800ff800

def z209 : W := mkw 0x28141e585c58adc5 0x4114be000c7000c7

def z210 : W := mkw 0x006fedbf2fa00000 0x81587f9f8f800000

def z211 : W := mkw 0x0380f3e0800ff600 0x3d837fe0000fff00

def z212 : W := mkw 0x000000aba4835a48 0xbefb41ffff8ffff8

def z213 : W := mkw 0x43ffffffffffff5b 0xffffffffffffffff

def z214 : W := mkw 0x00001af2e00bf600 0x3de37ffff00fff00

def z215 : W := mkw 0x08040e198c8938c8 0xb75b7f9f8f8f38f8

def z216 : W := mkw 0x4020000995b35b5b 0xfe1f80000fffffff

def z217 : W := mkw 0x0000000904800000 0x8058419f8f800000

def z218 : W := mkw 0x390c6f1d8e8dbded 0xbf5bff9f8f8fffff

def z219 : W := mkw 0x01006f148a0d30a0 0xb75b7f9f8f8f38f8

def z220 : W := mkw 0x0482e5a00b6640b6 0xd21c81800ff700ff

def z221 : W := mkw 0x00341cfb7df00000 0xc1fc7ffffff00000

def z222 : W := mkw 0x000002000008a400 0x2c0300000008ff00

def z223 : W := mkw 0x287ffdff7ff009c5 0xc1fcfffffff000c7

def z224 : W := mkw 0x0000000000024012 0x3a028000000fc0ff

def z225 : W := mkw 0x03801a50c00ff600 0x3da37e78700fff00

def z226 : W := mkw 0x407ffdff7ff0095b 0xc3fcfffffff000ff

def z227 : W := mkw 0x110867058a8d10a8 0xb35a7f878f8f00f8

def z228 : W := mkw 0x1d8efff40b6ee0b6 0xfb9effe00fffc0ff

def z229 : W := mkw 0x000000a000024000 0x388241e0000fc000

def z230 : W := mkw 0x0000040008400084 0x401480000c7000c7

def z231 : W := mkw 0x402000a3b1b3531b 0xdaec81e7f3f7c73f

def z232 : W := mkw 0x2c96ff504a4ca4a4 0x01003e0000000000

def z233 : W := mkw 0x28141e505858a585 0x49a4be607070c707

def z234 : W := mkw 0x007ffd5f7ed00000 0x01603e1ff0000000

def z235 : W := mkw 0x00141e585c58a400 0x6db77e787c78ff00

def z236 : W := mkw 0x01007b54c00db400 0x3de37ffff00fff00

def z237 : W := mkw 0x407e04abbff35b5b 0xfeffc1ffffffffff

def z238 : W := mkw 0x0002f5400a400000 0x01003e0000000000

def z239 : W := mkw 0x190c6f148a0d30a0 0x35437f9f800f3800

def z240 : W := mkw 0x190c7f5d8ecdb8ec 0xffdfffff8ffff8ff

def z241 : W := mkw 0x19086305828d38e8 0xb64b0187838f38f8

def z242 : W := mkw 0x0783ff544a4ca4a4 0x01003e0000000000

def z243 : W := mkw 0x0381fb54c00db400 0x35437f9f800f3800

def z244 : W := mkw 0x005d081440000000 0x0000000000000000

def z245 : W := mkw 0x44a002abb5bfdbff 0xfeffc1ffffffffff

def z246 : W := mkw 0x190c6f1d0e8c28e8 0x83183e000f8000f8

def z247 : W := mkw 0x000000a220024200 0x08a000607000c700

def z248 : W := mkw 0x43800200800fff5b 0x3e038000000fffff

def z249 : W := mkw 0x000efdfd0fe00000 0xc1dc7fff8ff00000

def z250 : W := mkw 0x006bf5e72be00000 0xc1dc7fe78ff00000

def z251 : W := mkw 0x000065000a000000 0x81187f800f800000

def z252 : W := mkw 0x2814040008400084 0x0000000000000000

def z253 : W := mkw 0x197ffffffffd38e8 0xf7ff7fffffff38f8

def z254 : W := mkw 0x2b95fffefc5fffc5 0x7df7fffffc7fffc7

def z255 : W := mkw 0x4022f5ebbff35b5b 0xffffffffffffffff

def z256 : W := mkw 0x0001f9f6e0035200 0x3de37ffff00fff00

def z257 : W := mkw 0x0683f7e26b6ec6b6 0xfbbeffe07fffc7ff

def z258 : W := mkw 0x281012405058adc5 0x6ca780607078ffc7

def z259 : W := mkw 0x19000200000c20a0 0x0000000000000000

def z260 : W := mkw 0x402c6dbfbfb35b5b 0xffffffffffffffff

def z261 : W := mkw 0x00141c585c500941 0x6db7fe787c78ffc7

def z262 : W := mkw 0x0482f7e00b6ec0b6 0x4984be600070c007

def z263 : W := mkw 0x190c6f158a8d30a8 0x93483f8783870038

def z264 : W := mkw 0x0380000080075200 0x1000000000070000

def z265 : W := mkw 0x28140e185c182dc1 0x25337e187c083fc0

def z266 : W := mkw 0x0001e1a620000000 0x0040018780000000

def z267 : W := mkw 0x1d800200800ff8fe 0x3e038000000ff8ff

def z268 : W := mkw 0x1d82f7e08b6ff8fe 0xff9fffe00ffff8ff

def z269 : W := mkw 0x007d6d1f7e900000 0x81787f9fff800000

def z270 : W := mkw 0x0381fb56e00db600 0x05613e1ff0003f00

def z271 : W := mkw 0x592002abb5bf7bfb 0xfeffc1ffffffffff

def z272 : W := mkw 0x0000104000408004 0x488480600070c007

def z273 : W := mkw 0x6cb6fffbffffffff 0xffffffffffffffff

def z274 : W := mkw 0x47a3ffffffffffff 0xffffffffffffffff

def z275 : W := mkw 0x007e6d1d1ff00000 0xc15c7f9f8ff00000

def z276 : W := mkw 0x407ffdfffff11b49 0xc5fd7ffffff03f00

def z277 : W := mkw 0x048296e0096ac096 0x6996fe600c78c0c7

def z278 : W := mkw 0x0301f9f6e0013600 0x05e17ffff0003f00

def z279 : W := mkw 0x592c6f1fbe9d3be9 0xb77b7f9fff8f3ff8

def z280 : W := mkw 0x0000144008400000 0x41947e600c700000

def z281 : W := mkw 0x0480000000064032 0x1200000000070038

def z282 : W := mkw 0x2cffffff7ffeedf7 0xffffffffffffffff

def z283 : W := mkw 0x39141e58dc5dbded 0x7fb7fe787c7fffff

def z284 : W := mkw 0x11086b15828d3028 0xb74b7f9f838f3838

def z285 : W := mkw 0x2c1604081f7009f7 0xc21c80000ff000ff

def z286 : W := mkw 0x0000000180811008 0x9248018783870038

def z287 : W := mkw 0x43a1fbf6f13ff713 0x7de7fffff07fff07

def z288 : W := mkw 0x110c6d1d8e851028 0x93587f9f8f870038

def z289 : W := mkw 0x180c6d1d0e8008e8 0x83587f9f8f8000f8

def z290 : W := mkw 0x28141ef85d7aedd7 0xffbffff87fffffff

def z291 : W := mkw 0x687ffffffffbffdf 0xffffffffffffffff

def z292 : W := mkw 0x048294e00b62c0b6 0xca9c80600ff0c0ff

def z293 : W := mkw 0x000c6d140a000000 0x01003e0000000000

def z294 : W := mkw 0x030108b6e0037600 0x3ce341fff00fff00

def z295 : W := mkw 0x2b941e58dc5fffc5 0x7db7fe787c7fffc7

def z296 : W := mkw 0x04f390e27172c016 0x48a480607070c007

def z297 : W := mkw 0x2000000000008505 0x080080000000c707

def z298 : W := mkw 0x0381f1e6e007d600 0x18e001e7f007c700

def z299 : W := mkw 0x190c6f148a0d38e8 0x37033e00000f38f8

def z300 : W := mkw 0x0582fff48b6ff0b6 0xffdfffff8ffff8ff

def z301 : W := mkw 0x0001fbf66008a400 0x2de37ffff008ff00

def z302 : W := mkw 0x187ffdff7ff008e8 0xc3fc7ffffff000f8

def z303 : W := mkw 0x0783fbf6e16ff616 0x7de7fffff07fff07

def z304 : W := mkw 0x190c6fbd8faf78fa 0xffdfffff8ffff8ff

def z305 : W := mkw 0x0100610480051000 0x1040018780070000

def z306 : W := mkw 0x0000000000000000 0xb21a41800f8f00f8

def z307 : W := mkw 0x03800200000ca400 0x0000000000000000

def z308 : W := mkw 0x04dfff544a4c80a4 0x01003e0000000000

def z309 : W := mkw 0x0482e3a0032ec0b6 0xba0a8180038fc0ff

def z310 : W := mkw 0x0000000010100101 0x48a480607070c707

def z311 : W := mkw 0x0381fbffe48ffe48 0xbffb7fffff8ffff8

def z312 : W := mkw 0x028190e2e003d600 0x3ce341fff00fff00

def z313 : W := mkw 0x0001081660000000 0x0060001ff0000000

def z314 : W := mkw 0x0081fbf6600ec000 0x39e27ffff00fc000

def z315 : W := mkw 0x080c6f1d0e8828c0 0xa55b7f9f8f8838c0

def z316 : W := mkw 0x0c86fff80f6ee8f6 0xff9ffff80ffff8ff

def z317 : W := mkw 0x047ffdff7ff000b6 0xc3fcfffffff000ff

def z318 : W := mkw 0x1c0e04090fe008fe 0xc21c80000ff000ff

def z319 : W := mkw 0x007fffff7ff8a400 0xedff7ffffff8ff00

def z320 : W := mkw 0x002000ab35b00941 0xecffc1fffff8ffc7

def z321 : W := mkw 0x002000a321a00000 0x8048018783800000

def z322 : W := mkw 0x158ae1a583a7503a 0x9248018783870038

def z323 : W := mkw 0x04800200000c80a4 0x0000000000000000

def z324 : W := mkw 0x048292e0016ec0b6 0x7a868060007fc0ff

def z325 : W := mkw 0x44a2f7e3abefd2be 0xfbdeffe78fffc0ff

def z326 : W := mkw 0x287d081f74902d41 0x0461001ff0003f00

def z327 : W := mkw 0x3b9dfffffedfffed 0xffffffffffffffff

def z328 : W := mkw 0x2b800200800fffc5 0x3c038000000fffc7

def z329 : W := mkw 0x2b95fff6e84ff684 0x3de37ffff00fff00

def z330 : W := mkw 0x28040e180c08adc5 0x2d13fe180c08ffc7

def z331 : W := mkw 0x0000020000088084 0x280280000008c0c7

def z332 : W := mkw 0x007ffdff7ff24012 0xfbfeffffffffc0ff

def z333 : W := mkw 0x000c04090e800000 0x801800000f800000

def z334 : W := mkw 0x1389fbf7e28ff628 0xbfeb7ffff38fff38

def z335 : W := mkw 0x400000000000095b 0x02008000000000ff

def z336 : W := mkw 0x287e04091ff009c5 0xc01c80000ff000c7

def z337 : W := mkw 0x2c96f7e81f7ec9f7 0xfb9effe00fffc0ff

def z338 : W := mkw 0x2010000050100501 0x0020000070000700

def z339 : W := mkw 0x00141e585c588084 0x69b6fe787c78c0c7

def z340 : W := mkw 0x038002a2a00ff600 0x3ce341fff00fff00

def z341 : W := mkw 0x040267000b6c00b6 0xf31eff800fff00ff

def z342 : W := mkw 0x592c081fb4913b49 0x0461001ff0003f00

def z343 : W := mkw 0x285fff5c5e58adc5 0x6db7fe787c78ffc7

def z344 : W := mkw 0x4000000984835b5b 0xbe5bc19f8f8fffff

def z345 : W := mkw 0x07800200800ff6b6 0x3e038000000fffff

def z346 : W := mkw 0x196fefbfafad38e8 0xb75b7f9f8f8f38f8

def z347 : W := mkw 0x007390eb75f00000 0xc0fc41fffff00000

def z348 : W := mkw 0x1b8defbfae8f7ae8 0xb75b7f9f8f8f38f8

def z349 : W := mkw 0x2b95ff5c5c5cadc5 0x6db7fe787c78ffc7

def z350 : W := mkw 0x001c7d5d5ed00000 0xc1fc7ffffff00000

def z351 : W := mkw 0x2894fff85c5eedc5 0x7db7fff87c7fffc7

def z352 : W := mkw 0x4020000995b1195b 0xf65fc19f8fff38ff

def z353 : W := mkw 0x4321081ff4913f49 0x0461001ff0003f00

def z354 : W := mkw 0x0781fbf6e00ff6b6 0x3fe3fffff00fffff

def z355 : W := mkw 0x0000081040002400 0x0421001870003f00

def z356 : W := mkw 0x2010164058588585 0x69b6fe607c78c7c7

def z357 : W := mkw 0x43a1e1a7a1a7521a 0x9248018783870038

def z358 : W := mkw 0x5daeffffbffffbff 0xffffffffffffffff

def z359 : W := mkw 0x006a000103a00000 0x8008000003800000

def z360 : W := mkw 0x000000a2a1235212 0xfeffc1ffffffffff

def z361 : W := mkw 0x0000124000088000 0x29827e600008c000

def z362 : W := mkw 0x42a190ebf5b3df5b 0xfeffc1ffffffffff

def z363 : W := mkw 0x0073f5e27b700000 0xc1bc7fe07ff00000

def z364 : W := mkw 0x195fff544a4c20a0 0x01003e0000000000

def z365 : W := mkw 0x190c081d84813848 0xb65b419f8f8f38f8

def z366 : W := mkw 0x603010e27172c717 0x48a480607070c707

def z367 : W := mkw 0x1108610d86851868 0xb65b419f8f8f38f8

def z368 : W := mkw 0x000c081d04800000 0x0040001f80000000

def z369 : W := mkw 0x190c6b1d848d3848 0x35437f9f800f3800

def z370 : W := mkw 0x007e1c595ff00000 0xc1bc7e787ff00000

def z371 : W := mkw 0x0381fbf6e00ff600 0x11403f8780070000

def z372 : W := mkw 0x29147f5cdc5dbdc5 0x7df7fffffc7fffc7

def z373 : W := mkw 0x2815fffe7c58adc5 0x6df7fffffc78ffc7

def z374 : W := mkw 0x000067a00b2e40b2 0xfb9effe00fffc0ff

def z375 : W := mkw 0x44a2f7e23b7ec3b7 0xfbbeffe07fffc7ff

def z376 : W := mkw 0x02fffdff7ff2c600 0xc9fc7ffffff0c700

def z377 : W := mkw 0x000000a815324953 0xfebfc1f87fffffff

def z378 : W := mkw 0x597fffffffff7bfb 0xffffffffffffffff

def z379 : W := mkw 0x2814000814100941 0x0000000000000000

def z380 : W := mkw 0x1d8eff5d8ecdb8ec 0xb75b7f9f8f8f38f8

def z381 : W := mkw 0x40200003a0811208 0x0040000780000000

def z382 : W := mkw 0x0782f7e08b6ff6b6 0xff9fffe00fffffff

def z383 : W := mkw 0x1f8fffffefeffefe 0xffffffffffffffff

def z384 : W := mkw 0x407ffdff7ff24313 0xc9fcfffffff0c707

def z385 : W := mkw 0x0022f5eb3ff00000 0xc1fc7ffffff00000

def z386 : W := mkw 0x040216400b6880b6 0xeb9efe600ff8c0ff

def z387 : W := mkw 0x391c7f5dcecdbcec 0xb75b7f9f8f8f38f8

def z388 : W := mkw 0x4020000bb4935b5b 0x3e63801ff00fffff

def z389 : W := mkw 0x03a1fbfff5bff600 0xfdff7fffffffff00

def z390 : W := mkw 0x008090e00002c000 0x088000600000c000

def z391 : W := mkw 0x442204abbff35bff 0xfeffc1ffffffffff

def z392 : W := mkw 0x000dfdff6e800000 0x81f87fffff800000

def z393 : W := mkw 0x287ffdff7ff02d41 0xc5fd7ffffff03f00

def z394 : W := mkw 0x41206bbfb5bf7b5b 0xffffffffffffffff

def z395 : W := mkw 0x281416481c5889c5 0x6996fe600c78c0c7

def z396 : W := mkw 0x20141c585c508505 0x49b4fe787c70c707

def z397 : W := mkw 0x0482f5e00b664032 0xd39c7fe00ff70038

def z398 : W := mkw 0x190c6d1d8e813848 0x85597f9f8f803800

def z399 : W := mkw 0x0000000080011000 0x3443419f800f3800

def z400 : W := mkw 0x28140e181c5829c5 0x6517fe180c7838c7

def z401 : W := mkw 0x0080f3e2a00fd200 0x3de37ffff00fff00

def z402 : W := mkw 0x0071000270100000 0x0020000070000000

def z403 : W := mkw 0x002000abb5b11848 0xf6ff41ffffff38f8

def z404 : W := mkw 0x09046f1c8c0d38c0 0x35537f9f8c0f38c0

def z405 : W := mkw 0x2814081040002400 0x0000000000000000

def z406 : W := mkw 0x391c7f5c5e5cade5 0x6db7fe787c78ffc7

def z407 : W := mkw 0x402000abb4935b49 0x3ce341fff00fff00

def z408 : W := mkw 0x017ffffffffd3000 0xf5ff7fffffff3800

def z409 : W := mkw 0x0281f3e2600ec600 0x39a27fe0700fc700

def z410 : W := mkw 0x0783fff44b6ee4b6 0xfb9effe00fffc0ff

def z411 : W := mkw 0x391c1e5ddcd9bdcd 0x6df7fe7ffc78ffc7

def z412 : W := mkw 0x00040c180c000000 0x01107e180c000000

def z413 : W := mkw 0x00000002a0011200 0x0461001ff0003f00

def z414 : W := mkw 0x005ffd5d4ec00000 0x81587f9f8f800000

def z415 : W := mkw 0x281418585450ad45 0x4ca580787070ff07

def z416 : W := mkw 0x007fffff7ff88084 0xe9fefffffff8c0c7

def z417 : W := mkw 0x0783fff6ea4ff6a4 0x3de37ffff00fff00

def z418 : W := mkw 0x0381e9b6e0077600 0x1461019ff0073f00

def z419 : W := mkw 0x402016ebbdfbdbdf 0xffffffffffffffff

def z420 : W := mkw 0x402000a915b2495b 0xfa9ec1e00fffc0ff

def z421 : W := mkw 0x007ffd5d5ff00000 0xc11c3e000ff00000

def z422 : W := mkw 0x040204a00b6240b6 0xfa9ec1e00fffc0ff

def z423 : W := mkw 0x158af7e58befd0be 0xfbdeffe78fffc0ff

def z424 : W := mkw 0x18000000000008e8 0x02000000000000f8

def z425 : W := mkw 0x00006300000c0000 0x31027f80000f0000

def z426 : W := mkw 0x048efffd0feec0b6 0xfbdeffff8fffc0ff

def z427 : W := mkw 0x0000060008080080 0x21127e000c0800c0

def z428 : W := mkw 0x407d081ff4911b49 0x0461001ff0003f00

def z429 : W := mkw 0x68141e58dc5bffdf 0x7fb7fe787c7fffff

def z430 : W := mkw 0x1d8eefbd8faf78fa 0xb75b7f9f8f8f38f8

def z431 : W := mkw 0x000016e0096ac096 0xfb9effe00fffc0ff

def z432 : W := mkw 0x0000f1e000000000 0x01807fe000000000

def z433 : W := mkw 0x000c6d1d8e811848 0xb75b7f9f8f8f38f8

def z434 : W := mkw 0x1008000102800028 0x8208000003800038

def z435 : W := mkw 0x4020000bb4911b49 0xb67b419fff8f3ff8

def z436 : W := mkw 0x03ebe1a7a3a75200 0x9048018783870000

def z437 : W := mkw 0x1100000080051028 0x1200000000070038

def z438 : W := mkw 0x007f94eb7ff00000 0xc0bc00607ff00000

def z439 : W := mkw 0x582c04091fb009fb 0xc21c80000ff000ff

def z440 : W := mkw 0x0482f7e00b6c80a4 0xc19c7fe00ff00000

def z441 : W := mkw 0x0496fff85f7ec0b6 0xfbbefff87fffc0ff

def z442 : W := mkw 0x402000a2b1335313 0x7ce7c1fff07fff07

def z443 : W := mkw 0x007e04ab3ff00000 0xc0fc41fffff00000

def z444 : W := mkw 0x2391fbf6f05ff705 0x7de7fffff07fff07

def z445 : W := mkw 0x0000000814100941 0x401480000c7000c7

def z446 : W := mkw 0x0000000814100000 0x40b440787c700000

def z447 : W := mkw 0x1dfffffffffff8fe 0xfffffffffffff8ff

def z448 : W := mkw 0x048280a001224012 0x0000000000000000

def z449 : W := mkw 0x08041e584c08acc0 0x2db37e787c08ffc0

def z450 : W := mkw 0x44ffffffffffdbff 0xffffffffffffffff

def z451 : W := mkw 0x2a959efa7c5aefc5 0x6db7fe787c78ffc7

def z452 : W := mkw 0x00001e504848a484 0x6db7fe787c78ffc7

def z453 : W := mkw 0x391c7f544a4ca4a4 0x01003e0000000000

def z454 : W := mkw 0x0069000720800000 0x0040000780000000

def z455 : W := mkw 0x512861afb7b75b7b 0xfeffc1ffffffffff

def z456 : W := mkw 0x190c691d86853868 0x9649019f83873838

def z457 : W := mkw 0x04dffff44b6ec0b6 0xfb9effe00fffc0ff

def z458 : W := mkw 0x28140a185418adc5 0x2c2380187008ffc7

def z459 : W := mkw 0x007d1c5f7cd00000 0x41f47e7ffc700000

def z460 : W := mkw 0x0381f3e6a00fd200 0x39c27fe7800fc000

def z461 : W := mkw 0x0482f3e0032ec032 0xbb8a7fe0038fc038

def z462 : W := mkw 0x2010000010500105 0x4004800000700007

def z463 : W := mkw 0x1b8dff544a0ca4a0 0x01003e0000000000

def z464 : W := mkw 0x000000a001224012 0x9208018003870038

def z465 : W := mkw 0x0000185040000000 0x01a07e7870000000

def z466 : W := mkw 0x08040e1008082080 0x01003e0000000000

def z467 : W := mkw 0x0000000000000941 0x2c0380000008ffc7

def z468 : W := mkw 0x0482fff04b6ee4b6 0xffbffff87fffffff

def z469 : W := mkw 0x047e04091ff000b6 0xc21c80000ff000ff

def z470 : W := mkw 0x0000000000000000 0x2ca340787008ff00

def z471 : W := mkw 0x006be1af37b00000 0xc0fc41fffff00000

def z472 : W := mkw 0x190c0e1d8c8938c8 0x25537e1f8c0838c0

def z473 : W := mkw 0x116be1a7a3a51028 0x9248018783870038

def z474 : W := mkw 0x00141c5048400000 0x01003e0000000000

def z475 : W := mkw 0x01006bb6a00f7200 0x3de37ffff00fff00

def z476 : W := mkw 0x03fdfbfff49ff600 0x3de37ffff00fff00

def z477 : W := mkw 0x28140c185c502dc5 0x443580187c703fc7

def z478 : W := mkw 0x1b8dfff6ea0ff6a0 0x3de37ffff00fff00

def z479 : W := mkw 0x0482f7e00b6ec0b6 0x93083f8003870038

def z480 : W := mkw 0x1b8c6f1d8e8ffee8 0xbf5b7f9f8f8ffff8

def z481 : W := mkw 0x402000a3a1a35b5b 0xbe4b8187838fffff

def z482 : W := mkw 0x4000000894135b5b 0x7eb7c0787c7fffff

def z483 : W := mkw 0x0381fb54c00ff600 0x3d033e00000fff00

def z484 : W := mkw 0x0301081440002400 0x0000000000000000

def z485 : W := mkw 0x0000000000000000 0x6896c0600c78c0c7

def z486 : W := mkw 0x0000000904800848 0x821800000f8000f8

def z487 : W := mkw 0x400000a081235b5b 0xfe9fc1e00fffffff

def z488 : W := mkw 0x048206000b6ec0b6 0xfa1e80000fffc0ff

def z489 : W := mkw 0x28141e585c58adc5 0x05213e1870003f00

def z490 : W := mkw 0x0073f9f671700000 0x41e47ffff0700000

def z491 : W := mkw 0x180c04098e8118e8 0xb65b419f8f8f38f8

def z492 : W := mkw 0x006380a221200000 0x0000000000000000

def z493 : W := mkw 0x0281904040008400 0x0000000000000000

def z494 : W := mkw 0x0483fff66b6ec0b6 0xfbfeffffffffc0ff

def z495 : W := mkw 0x287fffff7ff8a484 0xc1fc7ffffff00000

def z496 : W := mkw 0x0016fdf85f700000 0xc1bc7ff87ff00000

def z497 : W := mkw 0x0381e1a6a0075200 0x3ce341fff00fff00

def z498 : W := mkw 0x048000000002c016 0x080080000000c007

def z499 : W := mkw 0x28141e504848a484 0x6996fe600c78c0c7

def z500 : W := mkw 0x00779cfa7d700000 0x41b47e787c700000

def z501 : W := mkw 0x198cfffd8e8ff8e8 0xbfdb7fff8f8ff8f8

def z502 : W := mkw 0x0000000814100941 0x0421001870003f00

def z503 : W := mkw 0x2010104854508d45 0x6cb7c0787c78ffc7

def z504 : W := mkw 0x048002a0012ec0b6 0xfa9ec1e00fffc0ff

def z505 : W := mkw 0x2c161e585f78adf7 0xefbffe787ff8ffff

def z506 : W := mkw 0x592c08bfb5b37b5b 0xfeffc1ffffffffff

def z507 : W := mkw 0x190efffd8fed38e8 0xf7df7fff8fff38f8

def z508 : W := mkw 0x397ffffffffdbded 0xffffffffffffffff

def z509 : W := mkw 0x002000a231300000 0x40a4006070700000

def z510 : W := mkw 0x03f3fbf6f17ff600 0x7de77ffff07fff00

def z511 : W := mkw 0x4020000915b0095b 0xeebfc0787ff8ffff

def z512 : W := mkw 0x190c081400002000 0x0000000000000000

def z513 : W := mkw 0x1108610402040020 0x0000000000000000

def z514 : W := mkw 0x402000ab35b24313 0xc8fcc1fffff0c707

def z515 : W := mkw 0x0381fbf6600ca400 0x01e07ffff0000000

def z516 : W := mkw 0x683408bbf5b37f5b 0xfeffc1ffffffffff

def z517 : W := mkw 0x402000a2b1335b5b 0x7ea78060707fffff

def z518 : W := mkw 0x432108bff5b37f5b 0xfeffc1ffffffffff

def z519 : W := mkw 0x190dffffee8d38e8 0xb7fb7fffff8f38f8

def z520 : W := mkw 0x02f390e27172c600 0x48a400607070c700

def z521 : W := mkw 0x44a2e1a3a3a7523a 0x9248018783870038

def z522 : W := mkw 0x190c0a1d848d38e8 0x3643001f800f38f8

def z523 : W := mkw 0x28001a504008adc5 0x2da3fe787008ffc7

def z524 : W := mkw 0x402000abb5b35b5b 0x4ce5807ff070ff07

def z525 : W := mkw 0x037d081ff4913600 0x0461001ff0003f00

def z526 : W := mkw 0x00000a1000082000 0x25037e1800083800

def z527 : W := mkw 0x001404081c500000 0x401400000c700000

def z528 : W := mkw 0x402000abb5b35b5b 0xd25c81878ff700ff

def z529 : W := mkw 0x190c6fbfae8f7ae8 0xbffb7fffff8ffff8

def z530 : W := mkw 0x0402000003200032 0x8208000003800038

def z531 : W := mkw 0x03fffdfffff75200 0xd1fc7ffffff70000

def z532 : W := mkw 0x190c6f140a0c20a0 0xb31a7f800f8f00f8

def z533 : W := mkw 0x0482f7e98fefd8fe 0xffdfffff8ffff8ff

def z534 : W := mkw 0x406be1a7a3a3521a 0x9248018783870038

def z535 : W := mkw 0x01006b1d848d3848 0xb75b7f9f8f8f38f8

def z536 : W := mkw 0x007bf1e773f00000 0xc0ec01e7f3f00000

def z537 : W := mkw 0x2b151e5efc59bfc5 0x6df7fe7ffc78ffc7

def z538 : W := mkw 0x0482f7400a4c80a4 0x6996fe600c78c0c7

def z539 : W := mkw 0x28141efafc5bffc5 0x7df7fffffc7fffc7

def z540 : W := mkw 0x038dffffee8ff600 0xbdfb7fffff8fff00

def z541 : W := mkw 0x07fffffffffff6b6 0xffffffffffffffff

def z542 : W := mkw 0x0783f7e6ab6fd2b6 0xfbdeffe78fffc0ff

def z543 : W := mkw 0x287e1e595ff8adc5 0xedbffe787ff8ffc7

def z544 : W := mkw 0x190067008a0d38e8 0xb71b7f800f8f38f8

def z545 : W := mkw 0x281414485c508dc5 0x48b480607c70c7c7

def z546 : W := mkw 0x190c6f1d8e8d38e8 0x05413e1f80003800

def z547 : W := mkw 0x3d9efffddffffdff 0xffffffffffffffff

def z548 : W := mkw 0x0381fff6ea0ff6a0 0xbffb7fffff8ffff8

def z549 : W := mkw 0x0072000011700000 0x4004000000700000

def z550 : W := mkw 0x0395fffefc5ff600 0x7df77ffffc7fff00

def z551 : W := mkw 0x197ffdfffff13848 0xc5fd7ffffff03800

def z552 : W := mkw 0x2c96ff585e5cade5 0x6db7fe787c78ffc7

def z553 : W := mkw 0x0381ebb6a00f7200 0x35437f9f800f3800

def z554 : W := mkw 0x2492f7e05b7ec5b7 0xfbbeffe07fffc7ff

def z555 : W := mkw 0x402000abb5b11b49 0xc4fd41fffff03f00

def z556 : W := mkw 0x0100081480013000 0x0441001f80003800

def z557 : W := mkw 0x007fe5af3ff00000 0xc05c01878ff00000

def z558 : W := mkw 0x44a290ebb5f3db5f 0xfeffc1ffffffffff

def z559 : W := mkw 0x402000a221224212 0x0000000000000000

def z560 : W := mkw 0x0482904000408004 0x0000000000000000

def z561 : W := mkw 0x0053904040400000 0x0000000000000000

def z562 : W := mkw 0x43a002abb5bfff5b 0xfeffc1ffffffffff

def z563 : W := mkw 0x005e04000a400000 0x0000000000000000

def z564 : W := mkw 0x0002e1a003200000 0x8008018003800000

def z565 : W := mkw 0x0381fbfef41fff41 0x7df7fffffc7fffc7

def z566 : W := mkw 0x44a2f7e91ffec9ff 0xfb9effe00fffc0ff

def z567 : W := mkw 0x402000a3a1a3521a 0xbeeb41fff38fff38

def z568 : W := mkw 0x28341efb7df8adc5 0xedfffffffff8ffc7

def z569 : W := mkw 0x1b8dfbffe48ffe48 0x3de37ffff00fff00

def z570 : W := mkw 0x280002081418adc5 0x6cb7c0787c78ffc7

def z571 : W := mkw 0x0010104050500000 0x40a4006070700000

def z572 : W := mkw 0x0482f7400a4ec0b6 0x3b02be00000fc0ff

def z573 : W := mkw 0x407d08bff5b35b5b 0xfeffc1ffffffffff

def z574 : W := mkw 0x195fff5dcecd38e8 0xb75b7f9f8f8f38f8

def z575 : W := mkw 0x592c6f1d9fbd39fb 0xf75fff9f8fff38ff

def z576 : W := mkw 0x000290e001600000 0x4084006000700000

def z577 : W := mkw 0x4021f9fff5b35b5b 0xffffffffffffffff

def z578 : W := mkw 0x1b8dff5dce8dbce8 0xb75b7f9f8f8f38f8

def z579 : W := mkw 0x000000a001200000 0xc09c41e00ff00000

def z580 : W := mkw 0x2b95ff54484ca484 0x01003e0000000000

def z581 : W := mkw 0x402000a231324313 0xfabec1e07fffc7ff

def z582 : W := mkw 0x793c7fffffffffff 0xffffffffffffffff

def z583 : W := mkw 0x0480f3e0000ec0b6 0x3b82ffe0000fc0ff

def z584 : W := mkw 0x000000a985a3585a 0xfedfc1ff8ffff8ff

def z585 : W := mkw 0x192c6fbfbfbd38e8 0xf7ff7fffffff38f8

def z586 : W := mkw 0x0482f7e2ab6fd2b6 0xffffffffffffffff

def z587 : W := mkw 0x0482e7a00b2e40b2 0xb31a7f800f8f00f8

def z588 : W := mkw 0x402067abbfbf5bfb 0xffffffffffffffff

def z589 : W := mkw 0x19006b14800d38e8 0x37437f9f800f38f8

def z590 : W := mkw 0x43a1fbf7e1aff61a 0xbfeb7ffff38fff38

def z591 : W := mkw 0x407e04091ff0095b 0xc21c80000ff000ff

def z592 : W := mkw 0x2b81fbf6e00fffc5 0x3de3fffff00fffc7

def z593 : W := mkw 0x400000a2a0035b5b 0x3ee3c1fff00fffff

def z594 : W := mkw 0x0014081854100000 0x0020001870000000

def z595 : W := mkw 0x005ffd5c5e500000 0x41b47e787c700000

def z596 : W := mkw 0x28779efa7d78adc5 0x6db7fe787c78ffc7

def z597 : W := mkw 0x04ebe1a723a64032 0x9248018783870038

def z598 : W := mkw 0x187e04091ff008e8 0xc21c00000ff000f8

def z599 : W := mkw 0x0300000080013600 0x0401000000003f00

def z600 : W := mkw 0x0000000080011848 0x36030000000f38f8

def z601 : W := mkw 0x007ef5e91ff00000 0xc19c7fe00ff00000

def z602 : W := mkw 0x000000a001224012 0x488480600070c007

def z603 : W := mkw 0x0381fb54400ca400 0x2da37e787008ff00

def z604 : W := mkw 0x4020000bb5b11b5b 0xc67d801ffff03fff

def z605 : W := mkw 0x002000abb5b35200 0xfcff41ffffffff00

def z606 : W := mkw 0x0804081804002840 0x0401001800003800

def z607 : W := mkw 0x03806b14800ff600 0x3d437f9f800fff00

def z608 : W := mkw 0x402000abb5b3521a 0xd2fc41fffff70038

def z609 : W := mkw 0x0783fbf6e32ff632 0xbfeb7ffff38fff38

def z610 : W := mkw 0x190c0c1d8e8138e8 0x8659001f8f8038f8

def z611 : W := mkw 0x2c96fff04b6ee4b6 0xfb9effe00fffc0ff

def z612 : W := mkw 0x038198f6e003f600 0x0ce1007ff000ff00

def z613 : W := mkw 0x249290e05172c517 0x48a480607070c707

def z614 : W := mkw 0x2b15081ef4113f41 0x0461001ff0003f00

def z615 : W := mkw 0x04ffffff7ffc80a4 0xc1fc7ffffff00000

def z616 : W := mkw 0x0381e3a6a00ff600 0x3c430187800fff00

def z617 : W := mkw 0x207390e271708505 0x48a480607070c707

def z618 : W := mkw 0x4381fbf6e00fff5b 0x3fe3fffff00fffff

def z619 : W := mkw 0x2c800200000eedf7 0x3e038000000fffff

def z620 : W := mkw 0x0482f7e81f7ec9f7 0xffbffff87fffffff

def z621 : W := mkw 0x229190e27052c705 0x48a480607070c707

def z622 : W := mkw 0x0000000984811848 0x0441001f80003800

def z623 : W := mkw 0x68341efa7d7aefd7 0x6db7fe787c78ffc7

def z624 : W := mkw 0x08046f180e0c28e0 0xb71b7f980f8f38f8

def z625 : W := mkw 0x4482f7e08b6fdbff 0xff9fffe00fffffff

def z626 : W := mkw 0x01006b14000c2000 0x01003e0000000000

def z627 : W := mkw 0x007fe9bf77b00000 0x8068019ff3800000

def z628 : W := mkw 0x2bffffffffffffc5 0xfdffffffffffffc7

def z629 : W := mkw 0x02819af2600ae600 0x2da37e787008ff00

def z630 : W := mkw 0x03810a16e00ff600 0x3c63001ff00fff00

def z631 : W := mkw 0x43a1e1afb5b75b5b 0xfeffc1ffffffffff

def z632 : W := mkw 0x197fffff7ffc20a0 0xc1fc7ffffff00000

def z633 : W := mkw 0x0080f340000c8000 0x01003e0000000000

def z634 : W := mkw 0x007ffdfffff11848 0xf7ff7fffffff38f8

def z635 : W := mkw 0x407390ebf5f35b5b 0xfeffc1ffffffffff

def z636 : W := mkw 0x2c969ef85d7aedd7 0x6db7fe787c78ffc7

def z637 : W := mkw 0x0000000804000840 0x241340180c0838c0

def z638 : W := mkw 0x48240ebbbdbb7bdb 0xffffffffffffffff

def z639 : W := mkw 0x048067000a0ec0b6 0xbb1aff800f8fc0ff

def z640 : W := mkw 0x190c650d8e8518e8 0x925801878f8700f8

def z641 : W := mkw 0x197e6f1d9ffd38e8 0xf75f7f9f8fff38f8

def z642 : W := mkw 0x4020000914900949 0x0000000000000000

def z643 : W := mkw 0x285fff544a48a484 0x01003e0000000000

def z644 : W := mkw 0x03ebfbf7e3aff600 0xbdeb7ffff38fff00

def z645 : W := mkw 0x0381e10400040000 0x0000000000000000

def z646 : W := mkw 0x0000000001200012 0xc21c80000ff000ff

def z647 : W := mkw 0x04000000000000b6 0x02008000000000ff

def z648 : W := mkw 0x28000000000009c5 0x00008000000000c7

def z649 : W := mkw 0x197d6f1ffe9d38e8 0xb77b7f9fff8f38f8

def z650 : W := mkw 0x0000610002040020 0x9208018003870038

def z651 : W := mkw 0x000004000a0000a0 0x821800000f8000f8

def z652 : W := mkw 0x2b95fbfef41fff41 0x3de37ffff00fff00

def z653 : W := mkw 0x0482e10002040020 0x0000000000000000

def z654 : W := mkw 0x007ffdf67b700000 0x41a43e6070700000

def z655 : W := mkw 0x2f97fffeff7ffff7 0xffffffffffffffff

def z656 : W := mkw 0x08141e585c5828c0 0x65b77e787c7838c0

def z657 : W := mkw 0x004be10402000000 0x0000000000000000

def z658 : W := mkw 0x402000ab35b24b5b 0xcabc80607ff0c7ff

def z659 : W := mkw 0x4000000000024313 0x080080000000c707

def z660 : W := mkw 0x00ffffff7ffec000 0xf9fe7fffffffc000

def z661 : W := mkw 0x007fffff7ffc00a0 0xf3fe7fffffff00f8

def z662 : W := mkw 0x2010104040408404 0x0000000000000000

def z663 : W := mkw 0x4020000011300113 0x4004800000700007

def z664 : W := mkw 0x028180a220024200 0x0000000000000000

def z665 : W := mkw 0x68341e5bfcd9bfcd 0x6df7fe7ffc78ffc7

def z666 : W := mkw 0x281404081c5009c5 0x6cb7c0787c78ffc7

def z667 : W := mkw 0x590c6f1d8e8f7bfb 0xbf5bff9f8f8fffff

def z668 : W := mkw 0x5badffffffbffffb 0xffffffffffffffff

def z669 : W := mkw 0x0080f7e0084ec084 0x7996ffe00c7fc0c7

def z670 : W := mkw 0x0080f7e00a0ec0a0 0xbb9a7fe00f8fc0f8

def z671 : W := mkw 0x04f3f7e27b7ec0b6 0xfbbeffe07fffc0ff

def z672 : W := mkw 0x1b0d6f1fee8d3ee8 0xb77b7f9fff8f3ff8

def z673 : W := mkw 0x0381fbf4400ee400 0x39827fe0000fc000

def z674 : W := mkw 0x2c941e585c5eedf7 0x7fb7fe787c7fffff

def z675 : W := mkw 0x04ebf7e72beec0b6 0xfbdeffe78fffc0ff

def z676 : W := mkw 0x117ffdfffff51028 0xd3fc7ffffff70038

def z677 : W := mkw 0x180c04000a0000a0 0x0000000000000000

def z678 : W := mkw 0x180c0e190e8828e8 0xa71b7e180f8838f8

def z679 : W := mkw 0x40341cfbfdf35b5b 0xffffffffffffffff

def z680 : W := mkw 0x08041e580c48a8c4 0x6d97fe780c78f8c7

def z681 : W := mkw 0x0201000260000600 0x0020000070000700

def z682 : W := mkw 0x0482f3e0016ec016 0x7986ffe0007fc007

def z683 : W := mkw 0x03dfff544a4ca400 0x01003e0000000000

def z684 : W := mkw 0x28141e584c48acc4 0x25137e180c0838c0

def z685 : W := mkw 0x40201afbf5bbff5b 0xffffffffffffffff

def z686 : W := mkw 0x0381fbf6600ee600 0x09a03e607000c700

def z687 : W := mkw 0x400000008003521a 0x1200000000070038

def z688 : W := mkw 0x04fef7e91ffec0b6 0xfb9effe00fffc0ff

def z689 : W := mkw 0x6bb5fffffdffffdf 0xffffffffffffffff

def z690 : W := mkw 0x0082f7e00b6ec000 0xf99e7fe00fffc000

def z691 : W := mkw 0x68341e595df8addf 0xefbffe787ff8ffff

def z692 : W := mkw 0x0482f1e00366c036 0xda8c81e003f7c03f

def z693 : W := mkw 0x087fffff7ff828c0 0xe5ff7ffffff838c0

def z694 : W := mkw 0x0482f7400a4c80a4 0xb31a7f800f8f00f8

def z695 : W := mkw 0x010c6f1d8e8d3000 0xb55b7f9f8f8f3800

def z696 : W := mkw 0x0101fbf6e00d3000 0x35e37ffff00f3800

def z697 : W := mkw 0x007ffdfffff35200 0xfdff7fffffffff00

def z698 : W := mkw 0x28141e504848a484 0x2da37e787008ff00

def z699 : W := mkw 0x4000000080011b49 0x0401000000003f00

def z700 : W := mkw 0x1c8ef7e90feec8fe 0xfb9effe00fffc0ff

def z701 : W := mkw 0x0080fbf0400ee400 0x3da37ff8700fff00

def z702 : W := mkw 0x007c000914900000 0x0000000000000000

def z703 : W := mkw 0x048290e00162c016 0xfa9ec1e00fffc0ff

def z704 : W := mkw 0x002000ab35b24012 0xfafec1ffffffc0ff

def z705 : W := mkw 0x28141e504848adc5 0x2d03be000008ffc7

def z706 : W := mkw 0x1389e1a7a2875228 0x9248018783870038

def z707 : W := mkw 0x191c6f1dde9d38e8 0xb77b7f9fff8f38f8

def z708 : W := mkw 0x0281fbf6600ae600 0x2de37ffff008ff00

def z709 : W := mkw 0x007c6d1d1e900000 0x81587f9f8f800000

def z710 : W := mkw 0x04fffdff7ff6c036 0xdbfcfffffff7c03f

def z711 : W := mkw 0x03800200800ff600 0x1000000000070000

def z712 : W := mkw 0x0781fbf6e00ff616 0x3de3fffff00fff07

def z713 : W := mkw 0x2c941e585c5cade5 0x6db7fe787c78ffc7

def z714 : W := mkw 0x000018f2e0035200 0x3de37ffff00fff00

def z715 : W := mkw 0x4381fbf6e00ff61a 0x3fe37ffff00fff38

def z716 : W := mkw 0x390c6f1d8e8dbcec 0xb75b7f9f8f8f38f8

def z717 : W := mkw 0x005ffd566a400000 0x01603e1ff0000000

def z718 : W := mkw 0x07800200800ff632 0x3e030000000fff38

def z719 : W := mkw 0x03800200800ff600 0x3ca34078700fff00

def z720 : W := mkw 0x402c6d1d1fb0095b 0xc35cff9f8ff000ff

def z721 : W := mkw 0x43a1fb5d55bcad5b 0xc31cbe000ff000ff

def z722 : W := mkw 0x44fffdff7ff2c317 0xc9fcfffffff0c707

def z723 : W := mkw 0x080c6d1d0e802840 0x85597f9f8f803800

def z724 : W := mkw 0x0483f7e26b6ec0b6 0xfbbeffe07fffc0ff

def z725 : W := mkw 0x197392e2f17d38e8 0x76a70060707f38f8

def z726 : W := mkw 0x4021081ff4911b49 0x0461001ff0003f00

def z727 : W := mkw 0x39140a18d41d3de9 0x36230018700f3ff8

def z728 : W := mkw 0x002065ab3fb00000 0xc1fc7ffffff00000

def z729 : W := mkw 0x0001fdf668400000 0x41f47ffffc700000

def z730 : W := mkw 0x006d6d1f2e800000 0x81587f9f8f800000

def z731 : W := mkw 0x038002a0812ff612 0xfe9fc1e00fffffff

def z732 : W := mkw 0x39141e585c5cade5 0x6db7fe787c78ffc7

def z733 : W := mkw 0x391c081d94913949 0x0441001f80003800

def z734 : W := mkw 0x287ffdff7ff02400 0xc1fc7ffffff00000

def z735 : W := mkw 0x000dfdf66a000000 0x01e07ffff0000000

def z736 : W := mkw 0x44a290e22162c216 0x488480600070c007

def z737 : W := mkw 0x000065090e800000 0x81587f9f8f800000

def z738 : W := mkw 0x283404091df009c5 0xc01c80000ff000c7

def z739 : W := mkw 0x08041e581c58a9c5 0x6db7fe787c78ffc7

def z740 : W := mkw 0x44a2f74bbedd9bed 0x05613e1ff0003f00

def z741 : W := mkw 0x407ffdff7ff24b53 0xedfffffffff8ffc7

def z742 : W := mkw 0x004bf9f662000000 0x01e07ffff0000000

def z743 : W := mkw 0x0000164008488084 0xfb9effe00fffc0ff

def z744 : W := mkw 0x587ffdff7ff009fb 0xc3fcfffffff000ff

def z745 : W := mkw 0x190002a0812f78fa 0xfe9fc1e00ffff8ff

def z746 : W := mkw 0x000000aba5a35a5a 0xfeffc1ffffffffff

def z747 : W := mkw 0x000c6d1d0e840020 0x93587f9f8f870038

def z748 : W := mkw 0x078206008b6ff6b6 0xfe1f80000fffffff

def z749 : W := mkw 0x390c6f1d8e8d39ed 0xb75bff9f8f8f38ff

def z750 : W := mkw 0x107ffdff7ff00028 0xc3fc7ffffff00038

def z751 : W := mkw 0x390c6f1d8e8d3de9 0xb75b7f9f8f8f3ff8

def z752 : W := mkw 0x381c7d5d5ed009ed 0xc3fcfffffff000ff

def z753 : W := mkw 0x08000200800938c8 0x36030000000f38f8

def z754 : W := mkw 0x405ffd54ca435b5b 0x3f03be00000fffff

def z755 : W := mkw 0x0005fdfe6c000000 0x01f07ffffc000000

def z756 : W := mkw 0x391c06099eddbded 0xfe1f80000fffffff

def z757 : W := mkw 0x20141c585c508d45 0x6db7fe787c78ffc7

def z758 : W := mkw 0x004fed1d0e800000 0x81587f9f8f800000

def z759 : W := mkw 0x03fe06099ffff600 0xfc1f00000fffff00

def z760 : W := mkw 0x0001185660000000 0x01e07e7ff0000000

def z761 : W := mkw 0x048067a00b2ec0b6 0xfb9effe00fffc0ff

def z762 : W := mkw 0x582c00abb5b35b5b 0xfeffc1ffffffffff

def z763 : W := mkw 0x407ffdff7ff00301 0xc1fc7ffffff00700

def z764 : W := mkw 0x117ffdff7ff40020 0xc1fc7ffffff00000

def z765 : W := mkw 0x281016405858adc5 0x6db7fe607c78ffc7

def z766 : W := mkw 0x0381e1a6a1275212 0x9248018783870038

def z767 : W := mkw 0x28101a505058adc5 0x6da7fe787078ffc7

def z768 : W := mkw 0x60341cfb7df2c717 0xc9fcfffffff0c707

def z769 : W := mkw 0x2f800200800ffff7 0x3e038000000fffff

def z770 : W := mkw 0x287e04091ff00941 0xc01c00000ff00000

def z771 : W := mkw 0x03016916e0013600 0x05617f9ff0003f00

def z772 : W := mkw 0x000c6dbd0fa24012 0xfbdeffff8fffc0ff

def z773 : W := mkw 0x11086305828d1028 0xb34a7f87838f0038

def z774 : W := mkw 0x0081fbf6e00fd200 0x3de37ffff00fff00

def z775 : W := mkw 0x0781fbf6e12ff6b6 0xffffffffffffffff

def z776 : W := mkw 0x287ffdff7ff02dc5 0xc5fdfffffff03fc7

def z777 : W := mkw 0x00141e585c58a484 0x6db7fe787c78ffc7

def z778 : W := mkw 0x180c6f1d0e8c08e8 0xb35a7f9f8f8f00f8

def z779 : W := mkw 0x28141e504848a484 0x6db7fe787c78ffc7

def z780 : W := mkw 0x00151c5e7c500000 0x41f47e7ffc700000

def z781 : W := mkw 0x0381fbf6e00ff600 0x7df7fffffc7fffc7

def z782 : W := mkw 0x000c6d1d0e800000 0xb35a7f9f8f8f00f8

def z783 : W := mkw 0x191c6f1d9edd38e8 0xf75f7f9f8fff38f8

def z784 : W := mkw 0x007ef5eb3ff00000 0xc1fc7ffffff00000

def z785 : W := mkw 0x1c8ef7e00b6ec0b6 0xfb9effe00fffc0ff

def z786 : W := mkw 0x3c1e04091ff009ff 0xc21c80000ff000ff

def z787 : W := mkw 0x287ffdff7ff02d41 0xedfffffffff8ffc7

def z788 : W := mkw 0x158af7e40b6ec0b6 0xfb9effe00fffc0ff

def z789 : W := mkw 0x0008691502800000 0x81487f9f83800000

def z790 : W := mkw 0x04e390e22162c016 0x488480600070c007

def z791 : W := mkw 0x05800200800ff0b6 0x3e038000000ff8ff

def z792 : W := mkw 0x3b800200800fffed 0x3e038000000fffff

def z793 : W := mkw 0x00001a504008a400 0x6db7fe787c78ffc7

def z794 : W := mkw 0x4022e1a3a3a3521a 0x9248018783870038

def z795 : W := mkw 0x190c6d1d8e813848 0xb75b7f9f8f8f38f8

def z796 : W := mkw 0x000c6d1d0e800000 0x01403e1f80000000

def z797 : W := mkw 0x4034081bf4911b49 0x0461001ff0003f00

def z798 : W := mkw 0x04800200800fd2b6 0x3e038000000fffff

def z799 : W := mkw 0x007390e271724012 0x48a480607070c007

def z800 : W := mkw 0x48000200800b7bdb 0x3e038000000fffff

def z801 : W := mkw 0x048efdfd0fe2c016 0xc9dcffff8ff0c007

def z802 : W := mkw 0x20141e585c58a505 0x6db7fe787c78ff07

def z803 : W := mkw 0x407ffdff7ff24212 0xc1fc7ffffff00000

def z804 : W := mkw 0x195d6f1dce8d38e8 0xb75b7f9f8f8f38f8

def z805 : W := mkw 0x0003f9f663200000 0x81e87ffff3800000

def z806 : W := mkw 0x68341cfb7df009df 0xc3fcfffffff000ff

def z807 : W := mkw 0x19000200800938c8 0x24030000000838c0

def z808 : W := mkw 0x180c04091e9009e9 0xc21c80000ff000ff

def z809 : W := mkw 0x0001f9f661224012 0xfbfeffffffffc0ff

def z810 : W := mkw 0x0180fbf6a00ff200 0x3de37ffff00fff00

def z811 : W := mkw 0x190c6f1d9e9d38e8 0xf7ff7fffffff38f8

def z812 : W := mkw 0x000c6d1d0e8000a0 0x83587f9f8f8000f8

def z813 : W := mkw 0x19000200800db8ec 0x3e038000000ff8ff

def z814 : W := mkw 0x0063f9f661200000 0x01e07ffff0000000

def z815 : W := mkw 0x048216400b6ec0b6 0xfb9efe600fffc0ff

def z816 : W := mkw 0x5b800200800ffffb 0x3e038000000fffff

def z817 : W := mkw 0x0381fbf6e12ff612 0x7de7fffff07fff07

def z818 : W := mkw 0x0000691d04800000 0x81587f9f8f800000

def z819 : W := mkw 0x1f800200800ffefe 0x3e038000000fffff

def z820 : W := mkw 0x080c6f1d8e8938c8 0xb75b7f9f8f8f38f8

def z821 : W := mkw 0x000067018a8d10a8 0xb35a7f878f8f00f8

def z822 : W := mkw 0x00000200800d18e8 0x36030000000f38f8

def z823 : W := mkw 0x03811a56e00ff600 0x3de37e7ff00fff00

def z824 : W := mkw 0x0482f7e00b6ec0b6 0xd31cbf800ff700ff

def z825 : W := mkw 0x0380e3a0800ff600 0x3c030180000fff00

def z826 : W := mkw 0x1b800200800ff6a0 0x3c030000000fff00

def z827 : W := mkw 0x407ffdff7ff00949 0xc1fc7ffffff00000

def z828 : W := mkw 0x180c67098e8d18e8 0xb75b7f9f8f8f38f8

def z829 : W := mkw 0x0383fbf6e16ff600 0x7de77ffff07fff00

def z830 : W := mkw 0x0380f3e2a00ff600 0x3de37ffff00fff00

def z831 : W := mkw 0x402c6dbf3fb24313 0xc9fcfffffff0c707

def z832 : W := mkw 0x282002ab35b8adc5 0xecffc1fffff8ffc7

def z833 : W := mkw 0x0301fbf6e009b600 0x2de37ffff008ff00

def z834 : W := mkw 0x0381fbf6e00db600 0x05e17ffff0003f00

def z835 : W := mkw 0x08041e584c48acc4 0x6db7fe787c78ffc7

def z836 : W := mkw 0x00000200800bf600 0x3c030000000fff00

def z837 : W := mkw 0x2815f9fe74102d41 0x05e17ffff0003f00

def z838 : W := mkw 0x39101240d05dbded 0x7ea78060707fffff

def z839 : W := mkw 0x47a3e1a7a3a7523a 0x9248018783870038

def z840 : W := mkw 0x0783e1a6a1275212 0x1040018780070000

def z841 : W := mkw 0x42a1f9ff75b2c713 0xc9fcfffffff0c707

def z842 : W := mkw 0x000012e0012ac012 0xfb9effe00fffc0ff

def z843 : W := mkw 0x03800a10c00ff600 0x3c230018700fff00

def z844 : W := mkw 0x31187145d2d5952d 0xdaec81e7f3f7c73f

def z845 : W := mkw 0x0015fdf668400000 0x01e07ffff0000000

def z846 : W := mkw 0x0483f7e62b6ec0b6 0xfbdeffe78fffc0ff

def z847 : W := mkw 0x190006008a0d38e8 0xb61b00000f8f38f8

def z848 : W := mkw 0x00141c595cd00000 0xc1fc7ffffff00000

def z849 : W := mkw 0x280002008009bdcd 0x3e038000000fffff

def z850 : W := mkw 0x0053f9f660400000 0x01e07ffff0000000

def z851 : W := mkw 0x44a2f5eb3ff2c317 0xc9fcfffffff0c707

def z852 : W := mkw 0x03cbfbf6e20ff600 0x3de37ffff00fff00

def z853 : W := mkw 0x43800200800fff49 0x3c030000000fff00

def z854 : W := mkw 0x28141e585c5cade5 0x7fb7fe787c7fffff

def z855 : W := mkw 0x07800200800ff616 0x3c038000000fff07

def z856 : W := mkw 0x190c6d1d8e8518e8 0x93587f9f8f8700f8

def z857 : W := mkw 0x0683fdf66b62c616 0xc9fcfffffff0c707

def z858 : W := mkw 0x000e6d1d0fe00000 0xc15c7f9f8ff00000

def z859 : W := mkw 0x53a9e1a7a3a7523a 0x9248018783870038

def z860 : W := mkw 0x03801af2e00ff600 0x3de37ffff00fff00

def z861 : W := mkw 0x1d0e6f1d8ecd38ec 0xb75b7f9f8f8f38f8

def z862 : W := mkw 0x007ffdff7ff08400 0xc9fc7ffffff0c700

def z863 : W := mkw 0x40000200800f5bfb 0x3e038000000fffff

def z864 : W := mkw 0x0783fbf6e04ff604 0x3de37ffff00fff00

def z865 : W := mkw 0x793c081ff4913f49 0x0461001ff0003f00

def z866 : W := mkw 0x190c6f1d9e9d39e9 0xb77b7f9fff8f3ff8

def z867 : W := mkw 0x04fffdff7ff2c016 0xfbfeffffffffc0ff

def z868 : W := mkw 0x00040c181c100941 0x6db7fe787c78ffc7

def z869 : W := mkw 0x19000200800d30a8 0x1200000000070038

def z870 : W := mkw 0x09046f1c8e0d38e0 0xb75b7f9f8f8f38f8

def z871 : W := mkw 0x0080f7e0096ec096 0xfb9effe00fffc0ff

def z872 : W := mkw 0x2b9192e2f05fffc5 0x7ca78060707fffc7

def z873 : W := mkw 0x397d081ff4913d49 0x0461001ff0003f00

def z874 : W := mkw 0x1381fbf6e00ff628 0x3fe37ffff00fff38

def z875 : W := mkw 0x11086b15828d3028 0x93483f8783870038

def z876 : W := mkw 0x1c7ffdff7ff008fe 0xc3fcfffffff000ff

def z877 : W := mkw 0x000c6d150a800000 0x81483f8783800000

def z878 : W := mkw 0x00000ab2a00b7200 0x3de37ffff00fff00

def z879 : W := mkw 0x000c6d1d1e900000 0xc1fc7ffffff00000

def z880 : W := mkw 0x0001f9f660000000 0x01403f8780000000

def z881 : W := mkw 0x281c1e595ed8adc5 0xedbffe787ff8ffc7

def z882 : W := mkw 0x04fd0a1f749ec0b6 0x3a62801ff00fc0ff

def z883 : W := mkw 0x000c691d04800000 0x01407f9f80000000

def z884 : W := mkw 0x403010e271724313 0x48a480607070c707

def z885 : W := mkw 0x000069b620000000 0x01e07ffff0000000

def z886 : W := mkw 0x0001f9f660000000 0x2de37ffff008ff00

def z887 : W := mkw 0x0001f9fe74100000 0x41f47ffffc700000

def z888 : W := mkw 0x0402f5e00b6240b6 0xfb9effe00fffc0ff

def z889 : W := mkw 0x1a8d94eb6e82cee8 0x8ab800607f80c7f8

def z890 : W := mkw 0x2b9406089c5fffc5 0x7c1780000c7fffc7

def z891 : W := mkw 0x0001691660000000 0x01607f9ff0000000

def z892 : W := mkw 0x19000200800dbce8 0x3e030000000ffff8

def z893 : W := mkw 0x407ffdff7ff0095b 0xeffffffffff8ffff

def z894 : W := mkw 0x2c96f7e00b6ec0b6 0xfb9effe00fffc0ff

def z895 : W := mkw 0x048290e22162c216 0x48a480607070c707

def z896 : W := mkw 0x007e7d5d5ff00000 0xc1fc7ffffff00000

def z897 : W := mkw 0x5b2d081ff4913f49 0x0461001ff0003f00

def z898 : W := mkw 0x43a002a2b13ff713 0x7ca78060707fff07

def z899 : W := mkw 0x402c081fb4911b49 0x0461001ff0003f00

def z900 : W := mkw 0x19080201828d38e8 0xb60b0000038f38f8

def z901 : W := mkw 0x068390e26122c612 0x08a000607000c700

def z902 : W := mkw 0x19000200800f78fa 0x3e038000000ff8ff

def z903 : W := mkw 0x1c0efdfd0fe008fe 0xc3dcffff8ff000ff

def z904 : W := mkw 0x1b800200800f7ae8 0x36030000000f38f8

def z905 : W := mkw 0x007ffdf76be00000 0xc1dc7fe78ff00000

def z906 : W := mkw 0x048390e26162c016 0x48a480607070c007

def z907 : W := mkw 0x287ffdff7ff00941 0xc1fc7ffffff00000

def z908 : W := mkw 0x287ffdff7ff00084 0xc1fc7ffffff00000

def z909 : W := mkw 0x391406089c5d39ed 0x761780000c7f38ff

def z910 : W := mkw 0x027ffdff7ff00600 0xc1fc7ffffff00700

def z911 : W := mkw 0x1b000200800d3ee8 0x36030000000f3ff8

def z912 : W := mkw 0x005ffdfe7e500000 0x41f47ffffc700000

def z913 : W := mkw 0x005ffdf66a400000 0x01403f8780000000

def z914 : W := mkw 0x6c800200800fffff 0x3e038000000fffff

def z915 : W := mkw 0x038002a0800ff600 0x3c8341e0000fff00

def z916 : W := mkw 0x687ffdff7ff009df 0xc3fcfffffff000ff

def z917 : W := mkw 0x281c6d1d1ed009c5 0xc15cff9f8ff000c7

def z918 : W := mkw 0x400000a2a1235b5b 0xfeffc1ffffffffff

def z919 : W := mkw 0x01006b16a00d3200 0x35637f9ff00f3f00

def z920 : W := mkw 0x1b800200800ffe48 0x3c030000000fff00

def z921 : W := mkw 0x402190e271324313 0x48a480607070c707

def z922 : W := mkw 0x28141e505858adc5 0x6da7be607078ffc7

def z923 : W := mkw 0x287ffdff7ff0ad45 0xcdfdfffffff0ff07

def z924 : W := mkw 0x19000200800d38e8 0xb61b41800f8f38f8

def z925 : W := mkw 0x381c1e595cd8adcd 0x6db7fe787c78ffc7

def z926 : W := mkw 0x195e6f1d8ecd38e8 0xb75b7f9f8f8f38f8

def z927 : W := mkw 0x582c6dbf3fb009fb 0xc3fcfffffff000ff

def z928 : W := mkw 0x201c7d5d5ed08505 0xc9fcfffffff0c707

def z929 : W := mkw 0x0482f3e0016ec016 0xfb9effe00fffc0ff

def z930 : W := mkw 0x391c6f1dde9d3de9 0xffffffffffffffff

def z931 : W := mkw 0x190c06008a0d38e8 0x36030000000f38f8

def z932 : W := mkw 0x0001f9f661200000 0xc1fc7ffffff00000

def z933 : W := mkw 0x44f390e27172c317 0x48a480607070c707

def z934 : W := mkw 0x20101e505858a585 0x6db7fe787c78ffc7

def z935 : W := mkw 0x048296e0096ac096 0xfb9effe00fffc0ff

def z936 : W := mkw 0x03000200800d3600 0x34030000000f3f00

def z937 : W := mkw 0x0482f7e00b6ee4b6 0xff9fffe00fffffff

def z938 : W := mkw 0x040204a2ab6352b6 0xfeffc1ffffffffff

def z939 : W := mkw 0x0783f7e40b6ec0b6 0xfb9effe00fffc0ff

def z940 : W := mkw 0x482404091db009db 0xc21c80000ff000ff

def z941 : W := mkw 0x0782f7e00b6ee4b6 0xfb9effe00fffc0ff

def z942 : W := mkw 0x0482f5e00b664032 0xfb9effe00fffc0ff

def z943 : W := mkw 0x007d1cff7df00000 0xc1fc7ffffff00000

def z944 : W := mkw 0x0002f7e00b6c80a4 0xfb9effe00fffc0ff

def z945 : W := mkw 0x007ffdff7ff00941 0xc5fd7ffffff03f00

def z946 : W := mkw 0x0023fdff7ff00000 0xc1fc7ffffff00000

def z947 : W := mkw 0x02fffdff7ff08400 0xc1fc7ffffff00000

def z948 : W := mkw 0x01000200800db400 0x3c030000000fff00

def z949 : W := mkw 0x07030c16eb6136b6 0xc67d801ffff03fff

def z950 : W := mkw 0x2c969e585c58adc5 0x6db7fe787c78ffc7

def z951 : W := mkw 0x0001f9f660002400 0x05e17ffff0003f00

def z952 : W := mkw 0x000c6d1d0e800840 0xa55b7f9f8f8838c0

def z953 : W := mkw 0x0403fdf66b6000b6 0xc3fcfffffff000ff

def z954 : W := mkw 0x190c670d8e8d18e8 0xb35a7f878f8f00f8

def z955 : W := mkw 0x40a090e23132c313 0x48a480607070c707

def z956 : W := mkw 0x002069bf35b00000 0xc1fc7ffffff00000

def z957 : W := mkw 0x4021e1a7a1a3521a 0x9248018783870038

def z958 : W := mkw 0x180c6d1d0e800848 0x81587f9f8f800000

def z959 : W := mkw 0x190c6f1dce8d3ce8 0xb77b7f9fff8f3ff8

def z960 : W := mkw 0x4120081fb4913b49 0x0461001ff0003f00

def z961 : W := mkw 0x007ffd5d5ff00000 0xc15c7f9f8ff00000

def z962 : W := mkw 0x001c6d1d1ed00000 0xc15c7f9f8ff00000

def z963 : W := mkw 0x0001f9f6e0011200 0x05e17ffff0003f00

def z964 : W := mkw 0x0011f9f670500000 0x41e47ffff0700000

def z965 : W := mkw 0x19000200800d39e9 0x3e038000000fffff

def z966 : W := mkw 0x04f390e271724012 0x40a4006070700000

def z967 : W := mkw 0x28141a585458ad45 0x6da7fe787078ff07

def z968 : W := mkw 0x0017fdfe7f700000 0xc1fc7ffffff00000

def z969 : W := mkw 0x6c3604091ff009ff 0xc21c80000ff000ff

def z970 : W := mkw 0x002c6dbf2fa00000 0x81587f9f8f800000

def z971 : W := mkw 0x3b9dff544a4ca4a4 0x01003e0000000000

def z972 : W := mkw 0x006fedbf3fb00000 0xc1fc7ffffff00000

def z973 : W := mkw 0x006fedb72ba00000 0x81483f8783800000

def z974 : W := mkw 0x002018fb75b00000 0xc1fc7ffffff00000

def z975 : W := mkw 0x28141c585c5009c5 0x6db7fe787c78ffc7

def z976 : W := mkw 0x0002fdf40b600000 0xc1dc7fff8ff00000

def z977 : W := mkw 0x447e04091ff009ff 0xc21c80000ff000ff

def z978 : W := mkw 0x000069b6a0035200 0x3de37ffff00fff00

def z979 : W := mkw 0x007ffdff7ff00012 0xc3fcfffffff000ff

def z980 : W := mkw 0x607ffdff7ff2c717 0xc9fcfffffff0c707

def z981 : W := mkw 0x03800200800db400 0x34030000000f3800

def z982 : W := mkw 0x0682f7e00b6ec6b6 0xfb9effe00fffc7ff

def z983 : W := mkw 0x62b190e27172c717 0x48a480607070c707

def z984 : W := mkw 0x402004091fb009fb 0xc21c80000ff000ff

def z985 : W := mkw 0x0001f9f660024000 0x39e27ffff00fc000

def z986 : W := mkw 0x00007b544008a400 0x2de37ffff008ff00

def z987 : W := mkw 0x00006d140a000000 0x81587f9f8f800000

def z988 : W := mkw 0x190c6f1d0e8c20a0 0xb35a7f9f8f8f00f8

def z989 : W := mkw 0x07800200800fd2b6 0x3a028000000fc0ff

def z990 : W := mkw 0x000006081c1809c1 0x6db7fe787c78ffc7

def z991 : W := mkw 0x783c04091ff009ff 0xc21c80000ff000ff

def z992 : W := mkw 0x00040c198c811848 0xb75b7f9f8f8f38f8

def z993 : W := mkw 0x592c6fb63b3e63b3 0x49a4be607070c707

def z994 : W := mkw 0x007e6dbf3ff00000 0xc1fc7ffffff00000

def z995 : W := mkw 0x0015f9fe74100000 0x01e07ffff0000000

def z996 : W := mkw 0x0081fbf6600ee400 0x3de37ffff00fff00

def z997 : W := mkw 0x01006b14800d3000 0x3de37ffff00fff00

def z998 : W := mkw 0x4824081bb4913b49 0x0461001ff0003f00

def z999 : W := mkw 0x03800200800fd200 0x38020000000fc000

def z1000 : W := mkw 0x005e6d1d0ec00000 0x81587f9f8f800000

def z1001 : W := mkw 0x0483f9f66162c016 0x49e4fffff070c007

def z1002 : W := mkw 0x007ffdff7ff08004 0xc9fcfffffff0c007

def z1003 : W := mkw 0x07ebe1a7a3a75232 0x9248018783870038

def z1004 : W := mkw 0x281c04091ed009c5 0xc01c80000ff000c7

def z1005 : W := mkw 0x002000abb5b11949 0xfeffc1ffffffffff

def z1006 : W := mkw 0x0482f7e22b6ec2b6 0xfbbeffe07fffc7ff

def z1007 : W := mkw 0x007e1cfb7ff00000 0xc1fc7ffffff00000

def z1008 : W := mkw 0x2815fdfe7c5009c5 0x41f4fffffc7000c7

def z1009 : W := mkw 0x0782e3a0832ff632 0xbe0b0180038fff38

def z1010 : W := mkw 0x287c04091cd009c5 0x401480000c7000c7

def z1011 : W := mkw 0x00001a504048a404 0x6da7fe787078ff07

def z1012 : W := mkw 0x190c081d94913949 0x0461001ff0003f00

def z1013 : W := mkw 0x1d82e3a0832f78fa 0xb60b0180038f38f8

def z1014 : W := mkw 0x407390e271724212 0x40a4006070700000

def z1015 : W := mkw 0x19086b15828d38e8 0xb74b7f9f838f38f8

def z1016 : W := mkw 0x1d0206008b6d38fe 0xf61f80000fff38ff

def z1017 : W := mkw 0x190c6f1d8ecd38ec 0xf75fff9f8fff38ff

def z1018 : W := mkw 0x078292e0816ff616 0x7c878060007fff07

def z1019 : W := mkw 0x5920020995bd39fb 0xf61f80000fff38ff

def z1020 : W := mkw 0x0381fbf6e00ff600 0x0de13e7ff000ff00

def z1021 : W := mkw 0x01006b14c00d3400 0x35637f9ff00f3f00

def z1022 : W := mkw 0x000067000a0c00a0 0xfb9effe00fffc0ff

def z1023 : W := mkw 0x04def7e00b6ec0b6 0xfb9effe00fffc0ff

def z1024 : W := mkw 0x000c7d5d4e800000 0x81f87fffff800000

def z1025 : W := mkw 0x59000200800d39fb 0x36038000000f38ff

def z1026 : W := mkw 0x000c0c1d0c800000 0x01507e1f8c000000

def z1027 : W := mkw 0x6b800200800fffdf 0x3e038000000fffff

def z1028 : W := mkw 0x0381fbf6e00ff600 0xbffb7fffff8ffff8

def z1029 : W := mkw 0x22fffdff7ff2c705 0xc9fcfffffff0c707

def z1030 : W := mkw 0x592c081d94913949 0x0441001f80003800

def z1031 : W := mkw 0x15800200800fd0be 0x3a028000000fc0ff

def z1032 : W := mkw 0x00006f140a0c00a0 0xb35a7f9f8f8f00f8

def z1033 : W := mkw 0x2011f9f670508505 0x49e4fffff070c707

def z1034 : W := mkw 0x040267a00b6e40b6 0xfb9effe00fffc0ff

def z1035 : W := mkw 0x19086304820d38e8 0x36030000000f38f8

def z1036 : W := mkw 0x006be9b723a00000 0x81487f9f83800000

def z1037 : W := mkw 0x40800200800fdb5b 0x3e038000000fffff

def z1038 : W := mkw 0x2391fbf6e04ff604 0x3de37ffff00fff00

def z1039 : W := mkw 0x42a180abb5b35b5b 0xfeffc1ffffffffff

def z1040 : W := mkw 0x0482f7e00b6ec0b6 0xffbffff87fffffff

def z1041 : W := mkw 0x000c6dbd0fa00000 0xc1dc7fff8ff00000

def z1042 : W := mkw 0x0381fbf6e12ff612 0xbfeb7ffff38fff38

def z1043 : W := mkw 0x190c6f158a8d30a8 0xb35a7f878f8f00f8

def z1044 : W := mkw 0x002014eb3df00000 0xc1fc7ffffff00000

def z1045 : W := mkw 0x390002008009bdcd 0x2c0380000008ffc7

def z1046 : W := mkw 0x0482f5e00b6640b6 0xd39cffe00ff700ff

def z1047 : W := mkw 0x000eedbd0fa00000 0x81587f9f8f800000

def z1048 : W := mkw 0x03801240c00ff600 0x3ca30060700fff00

def z1049 : W := mkw 0x40141c58dc535b5b 0x7fb7fe787c7fffff

def z1050 : W := mkw 0x0180fbf4c00ff400 0x3de37ffff00fff00

def z1051 : W := mkw 0x080c6d1d0e8008c0 0x81587f9f8f8000c0

def z1052 : W := mkw 0x190c6f1d8e8d30a8 0x93587f9f8f870038

def z1053 : W := mkw 0x68341ef3e9ebf69e 0x93483f8783870038

def z1054 : W := mkw 0x516be1a7a3a7523a 0x9248018783870038

def z1055 : W := mkw 0x19800200800ff8e8 0x3e030000000ff8f8

def z1056 : W := mkw 0x387ffdff7ff009ed 0xc3fcfffffff000ff

def z1057 : W := mkw 0x39000200800dbcec 0x36030000000f38f8

def z1058 : W := mkw 0x402861a7a3a3521a 0x9248018783870038

def z1059 : W := mkw 0x28140e181c5829c5 0x6db7fe787c78ffc7

def z1060 : W := mkw 0x03016bb6e00f7600 0x3de37ffff00fff00

def z1061 : W := mkw 0x19000200800d3848 0x34030000000f3800

def z1062 : W := mkw 0x11000200800d3028 0x36030000000f3838

def z1063 : W := mkw 0x407ffdff7ff0001a 0xc3fc7ffffff00038

def z1064 : W := mkw 0x01006b14800d3000 0xb75b7f9f8f8f38f8

def z1065 : W := mkw 0x00779cfb7df00000 0xc1fc7ffffff00000

def z1066 : W := mkw 0x207ffdff7ff08d45 0xedfffffffff8ffc7

def z1067 : W := mkw 0x0783fbf6e16ff6b6 0x7fe7fffff07fffff

def z1068 : W := mkw 0x006bfdf76be00000 0xc1fc7ffffff00000

def z1069 : W := mkw 0x190c6f148a0d30a0 0xb75b7f9f8f8f38f8

def z1070 : W := mkw 0x07dfff544a4ca4a4 0x01003e0000000000

def z1071 : W := mkw 0x1b8c6f1d8e8dbce8 0xb75b7f9f8f8f38f8

def z1072 : W := mkw 0x0482f7400b6ec0b6 0xfb1ebe000fffc0ff

def z1073 : W := mkw 0x2f97ff544a4ca4a4 0x01003e0000000000

def z1074 : W := mkw 0x0482f7e22b6ec0b6 0xfbfeffffffffc0ff

def z1075 : W := mkw 0x287ffdff7ff009c5 0xedfffffffff8ffc7

def z1076 : W := mkw 0x000af5e50be00000 0xc1dc7fe78ff00000

def z1077 : W := mkw 0x006bf1e723a00000 0x81c87fe783800000

def z1078 : W := mkw 0x39000200800d39ed 0x36038000000f38ff

def z1079 : W := mkw 0x11086b1d868d3868 0xb75b7f9f8f8f38f8

def z1080 : W := mkw 0x007ffdff7ff00000 0xf3fe7fffffff00f8

def z1081 : W := mkw 0x005d6d1d4e800000 0x81587f9f8f800000

def z1082 : W := mkw 0x43800200800ff61a 0x3e030000000fff38

def z1083 : W := mkw 0x55aae1a7a3a7523a 0x9248018783870038

def z1084 : W := mkw 0x39000200800d3de9 0x36030000000f3ff8

def z1085 : W := mkw 0x0021f9ff74900000 0x01e07ffff0000000

def z1086 : W := mkw 0x0381e304800ff600 0x3c030000000fff00

def z1087 : W := mkw 0x0101fbf6e00db400 0x3de37ffff00fff00

def z1088 : W := mkw 0x005ffdf66b600000 0xc1fc7ffffff00000

def z1089 : W := mkw 0x0081f9f660064000 0x11e07ffff0070000

def z1090 : W := mkw 0x391c6f1dce8d3ce8 0xb75b7f9f8f8f38f8

def z1091 : W := mkw 0x2492f7e04b6ec4b6 0xfb9effe00fffc0ff

def z1092 : W := mkw 0x0381ebb6e00f7600 0x35637f9ff00f3f00

def z1093 : W := mkw 0x2c82f7e00b6ee4b6 0xfb9effe00fffc0ff

def z1094 : W := mkw 0x007ffdff7ff02400 0xc5fd7ffffff03f00

def z1095 : W := mkw 0x1d000200800d38fe 0x36038000000f38ff

def z1096 : W := mkw 0x0b800200800ffec0 0x3c030000000fffc0

def z1097 : W := mkw 0x03016b16e00d3600 0x05613e1ff0003f00

def z1098 : W := mkw 0x000012e2a00bd200 0x3de37ffff00fff00

def z1099 : W := mkw 0x02819af2e00bf600 0x3de37ffff00fff00

def z1100 : W := mkw 0x03819240c00ff600 0x3c030000000fff00

def z1101 : W := mkw 0x000865050a800000 0x81587f878f800000

def z1102 : W := mkw 0x100c6d1d0e800028 0x83587f9f8f800038

def z1103 : W := mkw 0x1d800200800f78fa 0x36030000000f38f8

def z1104 : W := mkw 0x048267000b6ec0b6 0xfb1eff800fffc0ff

def z1105 : W := mkw 0x0000185854100941 0x6db7fe787c78ffc7

def z1106 : W := mkw 0x1b8def1d8e8d38e8 0xb75b7f9f8f8f38f8

def z1107 : W := mkw 0x0381fbf6e00ff600 0x15613f9ff0073f00

def z1108 : W := mkw 0x381c04091e9009e9 0x821800000f8000f8

def z1109 : W := mkw 0x005df9f660000000 0x01e07ffff0000000

def z1110 : W := mkw 0x06fffdff7ff2c616 0xc9fcfffffff0c707

def z1111 : W := mkw 0x08141e585c5829c1 0x6db7fe787c78ffc7

def z1112 : W := mkw 0x0281f9f6e003d600 0x3de37ffff00fff00

def z1113 : W := mkw 0x007ffdff7ff24200 0xc9fc7ffffff0c700

def z1114 : W := mkw 0x2c7ffdff7ff009f7 0xc3fcfffffff000ff

def z1115 : W := mkw 0x0000f9f400000000 0x01c07fff80000000

def z1116 : W := mkw 0x1b0c6f1d8e8d3ee8 0xb75b7f9f8f8f3ff8

def z1117 : W := mkw 0x180c6d1d8e8118e8 0xb75b7f9f8f8f38f8

def z1118 : W := mkw 0x4002f5e08b635b5b 0xff9fffe00fffffff

def z1119 : W := mkw 0x01006b15808d3008 0xb74b7f9f838f3838

def z1120 : W := mkw 0x007ffdff7ed00000 0x01e07ffff0000000

def z1121 : W := mkw 0x0080f7e00a4ec0a4 0xfb9effe00fffc0ff

def z1122 : W := mkw 0x286be3a723a8adc5 0xac4b81878388ffc7

def z1123 : W := mkw 0x110c6d1d0e840020 0x81587f9f8f800000

def z1124 : W := mkw 0x28141c585c502d41 0x6db7fe787c78ffc7

def z1125 : W := mkw 0x007ffdff7ff00848 0xc3fc7ffffff000f8

def z1126 : W := mkw 0x0783fbf6e32ff632 0xffffffffffffffff

def z1127 : W := mkw 0x402c04091fb0095b 0xc21c80000ff000ff

def z1128 : W := mkw 0x038002a2a00ff600 0x3ca30060700fff00

def z1129 : W := mkw 0x000065098e811848 0xb75b7f9f8f8f38f8

def z1130 : W := mkw 0x28141e595cd8adc5 0xedfffffffff8ffc7

def z1131 : W := mkw 0x0022f5e32be00000 0xc1dc7fe78ff00000

def z1132 : W := mkw 0x00006309848d1848 0xb75b7f9f8f8f38f8

def z1133 : W := mkw 0x1108691582851028 0x93487f9f83870038

def z1134 : W := mkw 0x190c6f1d8e8dbce8 0xbf5b7f9f8f8ffff8

def z1135 : W := mkw 0x0002f7e00b6e40b2 0xfb9effe00fffc0ff

def z1136 : W := mkw 0x28000200800bffc5 0x3c038000000fffc7

def z1137 : W := mkw 0x007d7d5f7ed00000 0xc1fc7ffffff00000

def z1138 : W := mkw 0x592c6f1d9e9d39e9 0xb75b7f9f8f8f38f8

def z1139 : W := mkw 0x28141e585c58adc5 0x4da5be787070ff07

def z1140 : W := mkw 0x0381fb54c00db400 0x3de37ffff00fff00

def z1141 : W := mkw 0x0021f9f761a00000 0x81e87ffff3800000

def z1142 : W := mkw 0x2c96e9b857366d73 0x9629019873873f38

def z1143 : W := mkw 0x000c6d1d8e811008 0x93587f9f8f870038

def z1144 : W := mkw 0x287ffdff7ff08dc5 0xc9fcfffffff0c7c7

def z1145 : W := mkw 0x0482e1a2a3275232 0x9248018783870038

def z1146 : W := mkw 0x1b8c06098e8ffee8 0xbe1b00000f8ffff8

def z1147 : W := mkw 0x28001e504848adc5 0x6db7fe787c78ffc7

def z1148 : W := mkw 0x00fffdff7ff2c000 0xc9fc7ffffff0c000

def z1149 : W := mkw 0x007ffd5f7ed00000 0x81787f9fff800000

def z1150 : W := mkw 0x0482f7400a4c80a4 0xfb9effe00fffc0ff

def z1151 : W := mkw 0x28141e505858a585 0x6da7fe787078ff07

def z1152 : W := mkw 0x0381fbf6e20ff620 0xbfeb7ffff38fff38

def z1153 : W := mkw 0x01000200800d3848 0x36030000000f38f8

def z1154 : W := mkw 0x005ffd5d4ec00000 0x01403e1f80000000

def z1155 : W := mkw 0x0301f9f660002400 0x01e07ffff0000000

def z1156 : W := mkw 0x007ffdff7ff00000 0xe9fefffffff8c0c7

def z1157 : W := mkw 0x04fffdff7ff64032 0xfbfeffffffffc0ff

def z1158 : W := mkw 0x4021f9ff75b0095b 0xc3fcfffffff000ff

def z1159 : W := mkw 0x040277400b6c80b6 0xfb9effe00fffc0ff

def z1160 : W := mkw 0x2b941e585c5cadc5 0x6db7fe787c78ffc7

def z1161 : W := mkw 0x607390e27172c717 0x48a480607070c707

def z1162 : W := mkw 0x047ffdff7ff240b6 0xfbfeffffffffc0ff

def z1163 : W := mkw 0x13800200800ff628 0x3e030000000fff38

def z1164 : W := mkw 0x0402f7e00b6c00b6 0xf39effe00fff00ff

def z1165 : W := mkw 0x0381f9f6e003f600 0x0de17ffff000ff00

def z1166 : W := mkw 0x09000200800d38c0 0x34030000000f38c0

def z1167 : W := mkw 0x190c6f1d8e8d38e8 0x93583f878f8700f8

def z1168 : W := mkw 0x03819af6e00bf600 0x2de37e7ff008ff00

def z1169 : W := mkw 0x0080fbf2e00ff600 0x3de37ffff00fff00

def z1170 : W := mkw 0x0381fbf6600ca400 0x2de37ffff008ff00

def z1171 : W := mkw 0x01000200800d30a0 0x36030000000f38f8

def z1172 : W := mkw 0x687d081ff4913f49 0x0461001ff0003f00

def z1173 : W := mkw 0x007fedbf3ff00000 0xc15c7f9f8ff00000

def z1174 : W := mkw 0x007ffdf76be00000 0x81e87ffff3800000

def z1175 : W := mkw 0x04a002ab35bec0b6 0xfafec1ffffffc0ff

def z1176 : W := mkw 0x007ffd5f7ff00000 0xc17c3e1ffff00000

def z1177 : W := mkw 0x40a0e1a3a1a7521a 0x9248018783870038

def z1178 : W := mkw 0x03f392e2f17ff600 0x7ca70060707fff00

def z1179 : W := mkw 0x01800200800ff000 0x3c030000000ff800

def z1180 : W := mkw 0x000c6d140a000000 0x01407f9f80000000

def z1181 : W := mkw 0x2b95fbf6e00ff600 0x3de37ffff00fff00

def z1182 : W := mkw 0x0383fbf6e32ff600 0xbdeb7ffff38fff00

def z1183 : W := mkw 0x000014481c500941 0x6db7fe787c78ffc7

def z1184 : W := mkw 0x000000aab5335b53 0xfeffc1ffffffffff

def z1185 : W := mkw 0x19006300820d38e8 0xb60b0180038f38f8

def z1186 : W := mkw 0x03800208941fff41 0x7cb7c0787c7fffc7

def z1187 : W := mkw 0x000067090e8c00a0 0xb35a7f9f8f8f00f8

def z1188 : W := mkw 0x03800200800fff41 0x3c038000000fffc7

def z1189 : W := mkw 0x02fffdff7ff24200 0xc1fc7ffffff00000

def z1190 : W := mkw 0x038182a2a00ff600 0x3c030000000fff00

def z1191 : W := mkw 0x1f8fff544a4ca4a4 0x01003e0000000000

def z1192 : W := mkw 0x0002f5e22b600000 0xc1fc7ffffff00000

def z1193 : W := mkw 0x1b81fbf6e00ff6a0 0x3de37ffff00fff00

def z1194 : W := mkw 0x00046d1c0c000000 0x01507f9f8c000000

def z1195 : W := mkw 0x002dfdff7fb00000 0xc1fc7ffffff00000

def z1196 : W := mkw 0x683404091cd009cd 0x401480000c7000c7

def z1197 : W := mkw 0x007e04091ff00941 0xc01c80000ff000c7

def z1198 : W := mkw 0x64b290e27172c717 0x48a480607070c707

def z1199 : W := mkw 0x006bf9ff77b00000 0xc1fc7ffffff00000

def z1200 : W := mkw 0x0000f1e220000000 0x01e07ffff0000000

def z1201 : W := mkw 0x00001af26008a400 0x2de37ffff008ff00

def z1202 : W := mkw 0x281416481c5889c5 0x6db7fe787c78ffc7

def z1203 : W := mkw 0x187ffdff7ff000a0 0xc1fc7ffffff00000

def z1204 : W := mkw 0x000dfd5d4e800000 0x81587f9f8f800000

def z1205 : W := mkw 0x4020000995b1195b 0xfeffc1ffffffffff

def z1206 : W := mkw 0x110c6f1d8e8d10a8 0xb35a7f9f8f8f00f8

def z1207 : W := mkw 0x000006098c8918c8 0xb75b7f9f8f8f38f8

def z1208 : W := mkw 0x01001a54c009b400 0x2de37e7ff008ff00

def z1209 : W := mkw 0x003c7dff7ff00000 0xc1fc7ffffff00000

def z1210 : W := mkw 0x0082f7e00b6ec012 0xfb9effe00fffc0ff

def z1211 : W := mkw 0x000077e00b6ec0b6 0xfb9effe00fffc0ff

def z1212 : W := mkw 0x1b0d6f1dce8d3ce8 0xb75b7f9f8f8f38f8

def z1213 : W := mkw 0x03800200800f7200 0x34030000000f3800

def z1214 : W := mkw 0x001c7d5d4ec00000 0x81587f9f8f800000

def z1215 : W := mkw 0x0069f9f760800000 0x01e07ffff0000000

def z1216 : W := mkw 0x24fffdff7ff2c517 0xc9fcfffffff0c707

def z1217 : W := mkw 0x005ffd5d5ed00000 0xc1fc7ffffff00000

def z1218 : W := mkw 0x005ffd554ac00000 0x81483f8783800000

def z1219 : W := mkw 0x42fffdff7ff2c713 0xc9fcfffffff0c707

def z1220 : W := mkw 0x028190e26122c612 0x48a480607070c707

def z1221 : W := mkw 0x006ffdff6fa00000 0x81f87fffff800000

def z1222 : W := mkw 0x000c6dbf2e800000 0x81f87fffff800000

def z1223 : W := mkw 0x0073f5eb7ff00000 0xc1fc7ffffff00000

def z1224 : W := mkw 0x46a390e27172c717 0x48a480607070c707

def z1225 : W := mkw 0x29000200800dbdc5 0x3c038000000fffc7

def z1226 : W := mkw 0x007ff5ef3ff00000 0xc1dc7fe78ff00000

def z1227 : W := mkw 0x5c2e04091ff009ff 0xc21c80000ff000ff

def z1228 : W := mkw 0x00040c190c800000 0x81587f9f8f800000

def z1229 : W := mkw 0x4000000994935b5b 0xfeffc1ffffffffff

def z1230 : W := mkw 0x007ffdff7ff00084 0xc1fcfffffff000c7

def z1231 : W := mkw 0x007dfdff7cd00000 0x41f47ffffc700000

def z1232 : W := mkw 0x010067048a0d10a0 0xb35a7f878f8f00f8

def z1233 : W := mkw 0x391c6f1d9eddbded 0xff5fff9f8fffffff

def z1234 : W := mkw 0x190c6b1d848d3848 0xb75b7f9f8f8f38f8

def z1235 : W := mkw 0x4020081bf4913f49 0x0461001ff0003f00

def z1236 : W := mkw 0x0783fbf6e12ff612 0x3de37ffff00fff00

def z1237 : W := mkw 0x201016485c588dc5 0x6db7fe787c78ffc7

def z1238 : W := mkw 0x43a1e1a6a1275212 0x1040018780070000

def z1239 : W := mkw 0x2b940a18d41fff41 0x3c230018700fff00

def z1240 : W := mkw 0x680002008009bfcd 0x2c0380000008ffc7

def z1241 : W := mkw 0x197e06099ffd38e8 0xf61f00000fff38f8

def z1242 : W := mkw 0x007f1c5f7ff00000 0xc1fc7e7ffff00000

def z1243 : W := mkw 0x00000a1814182941 0x6db7fe787c78ffc7

def z1244 : W := mkw 0x007ffdff7ff24012 0xd3fc7ffffff70038

def z1245 : W := mkw 0x190c6f1d8e8d38e8 0xffdfffff8ffff8ff

def z1246 : W := mkw 0x03010a16e0093600 0x25637e1ff0083f00

def z1247 : W := mkw 0x04fffdff7ff640b6 0xd3fcfffffff700ff

def z1248 : W := mkw 0x391c6f1d9edd39ed 0xffffffffffffffff

def z1249 : W := mkw 0x001c1c5d5cd00000 0x41f47e7ffc700000

def z1250 : W := mkw 0x287d0a1f7498adc5 0x2c63801ff008ffc7

def z1251 : W := mkw 0x281c1e5d5cd8adc5 0x6df7fe7ffc78ffc7

def z1252 : W := mkw 0x590c6f1d8e8d3be9 0xb75b7f9f8f8f3ff8

def z1253 : W := mkw 0x01006f1d8e8d38e8 0xb75b7f9f8f8f38f8

def z1254 : W := mkw 0x007d185f74900000 0x01e07e7ff0000000

def z1255 : W := mkw 0x000067000b2c00b2 0xf31eff800fff00ff

def z1256 : W := mkw 0x01000200800f7200 0x3c030000000fff00

def z1257 : W := mkw 0x007bf9f773f00000 0xc1ec7ffff3f00000

def z1258 : W := mkw 0x190c6f158a8d30a8 0xb74b7f9f838f3838

def z1259 : W := mkw 0x03011a56e009b600 0x05613e1ff0003f00

def z1260 : W := mkw 0x0001fbf6e00bf600 0x3de37ffff00fff00

def z1261 : W := mkw 0x007ffdff7ff00000 0x41e43e7ff0700000

def z1262 : W := mkw 0x0301fbf6e00d3600 0x35e37ffff00f3f00

def z1263 : W := mkw 0x407ffdff7ff00113 0xc1fcfffffff00007

def z1264 : W := mkw 0x395fff544a4ca4a4 0x01003e0000000000

def z1265 : W := mkw 0x19006f148a0d38e8 0xb75b7f9f8f8f38f8

def z1266 : W := mkw 0x0381fbf6e00ff684 0x3de3fffff00fffc7

def z1267 : W := mkw 0x2b0002008009bfc5 0x2c0380000008ffc7

def z1268 : W := mkw 0x007ffdff7ff000a0 0xc3fc7ffffff000f8

def z1269 : W := mkw 0x0035fdff7df00000 0xc1fc7ffffff00000

def z1270 : W := mkw 0x000dedbf2e800000 0x81587f9f8f800000

def z1271 : W := mkw 0x1d8e98fd85e3f85e 0x4cc5807f8070f807

def z1272 : W := mkw 0x402004091df009df 0xc21c80000ff000ff

def z1273 : W := mkw 0x0781fbf6e00ff6a4 0x3de37ffff00fff00

def z1274 : W := mkw 0x207ffdff7ff00105 0xc1fcfffffff00007

def z1275 : W := mkw 0x0073f9ff75f00000 0xc1fc7ffffff00000

def z1276 : W := mkw 0x000c6f1d8e8d18e8 0xb75b7f9f8f8f38f8

def z1277 : W := mkw 0x001efdfd5ff00000 0xc1fc7ffffff00000

def z1278 : W := mkw 0x0000f1e001224012 0xfb9effe00fffc0ff

def z1279 : W := mkw 0x0000795440000000 0x01e07ffff0000000

def z1280 : W := mkw 0x190c6f1d8e8d39e9 0xbf5bff9f8f8fffff

def z1281 : W := mkw 0x43800200800ff713 0x3c038000000fff07

def z1282 : W := mkw 0x2c7e04091ff009f7 0xc21c80000ff000ff

def z1283 : W := mkw 0x40000200800bff5b 0x3e038000000fffff

def z1284 : W := mkw 0x007d6d1f7e900000 0x01603e1ff0000000

def z1285 : W := mkw 0x007ffdff6fe00000 0x81587f9f8f800000

def z1286 : W := mkw 0x1b800200800dbce8 0x36030000000f38f8

def z1287 : W := mkw 0x207ffdff7ff00501 0xc1fc7ffffff00700

def z1288 : W := mkw 0x00141e585c58ad41 0x6db7fe787c78ffc7

def z1289 : W := mkw 0x00341c5b7cd00000 0x41f47e7ffc700000

def z1290 : W := mkw 0x391c6f1d9e9d39e9 0xb75b7f9f8f8f38f8

def z1291 : W := mkw 0x007ffdff7ff24012 0xc9fcfffffff0c007

def z1292 : W := mkw 0x040e6d1d0fe000b6 0xc35cff9f8ff000ff

def z1293 : W := mkw 0x007dfdff7e900000 0x81f87fffff800000

def z1294 : W := mkw 0x0683f7e04b6ec4b6 0xfb9effe00fffc0ff

def z1295 : W := mkw 0x387e04091ff009ed 0xc21c80000ff000ff

def z1296 : W := mkw 0x040216e00b6ac0b6 0xfb9effe00fffc0ff

def z1297 : W := mkw 0x3d9eff544a4ca4a4 0x01003e0000000000

def z1298 : W := mkw 0x0781fbf6e00ff632 0x3fe37ffff00fff38

def z1299 : W := mkw 0x007df95f74900000 0x01603e1ff0000000

def z1300 : W := mkw 0x006be5a72ba00000 0x81587f878f800000

def z1301 : W := mkw 0x010c6f1d8e8d3848 0xb75b7f9f8f8f38f8

def z1302 : W := mkw 0x000c6d1d1e900941 0xedfffffffff8ffc7

def z1303 : W := mkw 0x178be1a7a3a7523a 0x9248018783870038

def z1304 : W := mkw 0x0001f9fe74100941 0x6df7fffffc78ffc7

def z1305 : W := mkw 0x0000691d84811848 0xb75b7f9f8f8f38f8

def z1306 : W := mkw 0x00800200800fd200 0x3c030000000fff00

def z1307 : W := mkw 0x006bf9f763a00000 0x81483f8783800000

def z1308 : W := mkw 0x110867058a8d10a8 0x93483f8783870038

def z1309 : W := mkw 0x0036fdfb7ff00000 0xc1fc7ffffff00000

def z1310 : W := mkw 0x0381f3e6a00fd200 0x3de37ffff00fff00

def z1311 : W := mkw 0x007ffdf77bf00000 0xc1ec3fe7f3f00000

def z1312 : W := mkw 0x1d82f7e00b6ee0b6 0xfb9effe00fffc0ff

def z1313 : W := mkw 0x0000124814188941 0x6db7fe787c78ffc7

def z1314 : W := mkw 0x007ff9ff75f00000 0x41e47ffff0700000

def z1315 : W := mkw 0x007ffdff7ff00000 0xedff7ffffff8ff00

def z1316 : W := mkw 0x007ffdff7ff00000 0xc15c3f878ff00000

def z1317 : W := mkw 0x0281f9f660008400 0x01e07ffff0000000

def z1318 : W := mkw 0x406380abb5b35b5b 0xfeffc1ffffffffff

def z1319 : W := mkw 0x269390e27172c717 0x48a480607070c707

def z1320 : W := mkw 0x110c6f1d8e8d3028 0xb75b7f9f8f8f3838

def z1321 : W := mkw 0x0480f3e0012ec0b6 0xfb9effe00fffc0ff

def z1322 : W := mkw 0x007f6d1f7ff00000 0xc17c7f9ffff00000

def z1323 : W := mkw 0x047ffdff7ff00016 0xc1fcfffffff00007

def z1324 : W := mkw 0x447ffdff7ff009ff 0xc3fcfffffff000ff

def z1325 : W := mkw 0x0381fbf6e12ff600 0xfdff7fffffffff00

def z1326 : W := mkw 0x04fffdff7ff2c0b6 0xcbfcfffffff0c0ff

def z1327 : W := mkw 0x28141e585c58adc5 0xffbffff87fffffff

def z1328 : W := mkw 0x00001a505018a501 0x6da7fe787078ff07

def z1329 : W := mkw 0x002000ab35b24953 0xfeffc1ffffffffff

def z1330 : W := mkw 0x03011af6e00bf600 0x3de37ffff00fff00

def z1331 : W := mkw 0x0080f7e00b2ec0b2 0xfb9effe00fffc0ff

def z1332 : W := mkw 0x281404091cd009cd 0xc21c80000ff000ff

def z1333 : W := mkw 0x43ebe1a7a3a7521a 0x9248018783870038

def z1334 : W := mkw 0x28141a585418ad41 0x6db7fe787c78ffc7

def z1335 : W := mkw 0x28140819d4913d49 0x0461001ff0003f00

def z1336 : W := mkw 0x28141c585c50ad45 0x4db5fe787c70ff07

def z1337 : W := mkw 0x19006b1d848d38e8 0xb75b7f9f8f8f38f8

def z1338 : W := mkw 0x28040e181c18adc5 0x6db7fe787c78ffc7

def z1339 : W := mkw 0x2b151e5c5c58adc5 0x6db7fe787c78ffc7

def z1340 : W := mkw 0x23800200800ff705 0x3c038000000fff07

def z1341 : W := mkw 0x190867058a8d38e8 0xb75b7f878f8f38f8

def z1342 : W := mkw 0x402204091ff0095b 0xc21c80000ff000ff

def z1343 : W := mkw 0x080c6f1d0e8c28e0 0xb75b7f9f8f8f38f8

def z1344 : W := mkw 0x03e3fbf6e12ff600 0x3de37ffff00fff00

def z1345 : W := mkw 0x44800200800fd2be 0x3a028000000fc0ff

def z1346 : W := mkw 0x190c6f158a8d38e8 0xb74b3f87838f38f8

def z1347 : W := mkw 0x59000200800d3be9 0x36030000000f3ff8

def z1348 : W := mkw 0x19000208941d39e9 0x7eb7c0787c7fffff

def z1349 : W := mkw 0x44a280abb5b35b5b 0xfeffc1ffffffffff

def z1350 : W := mkw 0x0482e7a00b2e40b2 0xfb9effe00fffc0ff

def z1351 : W := mkw 0x44ebe1a7a3a7523a 0x9248018783870038

def z1352 : W := mkw 0x285d1e5c5c58adc5 0x6db7fe787c78ffc7

def z1353 : W := mkw 0x047ffdff7ff000a4 0xc1fc7ffffff00000

def z1354 : W := mkw 0x407ffdff7ff24b5b 0xcbfcfffffff0c7ff

def z1355 : W := mkw 0x190c6f1d8e8d38e8 0xbffb7fffff8ffff8

def z1356 : W := mkw 0x002000abb5b35212 0xfeffc1ffffffffff

def z1357 : W := mkw 0x190c6f1d8e8d38e8 0x97493f9f83873838

def z1358 : W := mkw 0x0001f9f660008400 0x09e07ffff000c700

def z1359 : W := mkw 0x006bf5ef3ff00000 0xc1fc7ffffff00000

def z1360 : W := mkw 0x006bf5e72be00000 0x81483f8783800000

def z1361 : W := mkw 0x281c6d1d5e902d41 0x85797f9fff803f00

def z1362 : W := mkw 0x000065a00b224012 0xfb9effe00fffc0ff

def z1363 : W := mkw 0x280016481c58adc5 0x6db7fe787c78ffc7

def z1364 : W := mkw 0x000063a0012e4012 0xfb9effe00fffc0ff

def z1365 : W := mkw 0x087ffdff7ff02840 0xc5fd7ffffff03800

def z1366 : W := mkw 0x1b8dfbf6e00ff600 0x3de37ffff00fff00

def z1367 : W := mkw 0x03810a14c00ff600 0x3c030000000fff00

def z1368 : W := mkw 0x007ffdff7ff00840 0xe5ff7ffffff838c0

def z1369 : W := mkw 0x000018f260000000 0x01e07ffff0000000

def z1370 : W := mkw 0x1d8e06098feff8fe 0xfe1f80000ffff8ff

def z1371 : W := mkw 0x194fef1d8e8d38e8 0xb75b7f9f8f8f38f8

def z1372 : W := mkw 0x59000200800f7afa 0x36030000000f38f8

def z1373 : W := mkw 0x028dfdff6e82c600 0x89f87fffff80c700

def z1374 : W := mkw 0x42f390e27172c713 0x48a480607070c707

def z1375 : W := mkw 0x287c1e595cd8adc5 0x6db7fe787c78ffc7

def z1376 : W := mkw 0x587e04091ff009fb 0xc21c80000ff000ff

def z1377 : W := mkw 0x03d3fbf6e04ff600 0x3de37ffff00fff00

def z1378 : W := mkw 0x000000abb4935b49 0xfeffc1ffffffffff

def z1379 : W := mkw 0x01007bf6e00ff600 0x3de37ffff00fff00

def z1380 : W := mkw 0x1b8192e2e00ffee8 0x3ea30060700ffff8

def z1381 : W := mkw 0x000067000a4c00a4 0xf31eff800fff00ff

def z1382 : W := mkw 0x007ff9ff77b00000 0x81e87ffff3800000

def z1383 : W := mkw 0x391c6f1d8ecd38ec 0xb75b7f9f8f8f38f8

def z1384 : W := mkw 0x04800200800fd8fe 0x3e038000000ff8ff

def z1385 : W := mkw 0x1d8eef1d8e8d38e8 0xb75b7f9f8f8f38f8

def z1386 : W := mkw 0x08041e585c18adc1 0x6db7fe787c78ffc7

def z1387 : W := mkw 0x683406099dfbffdf 0xfe1f80000fffffff

def z1388 : W := mkw 0x007ffdff7ff24000 0xf9fe7fffffffc000

def z1389 : W := mkw 0x190c6d1d8e853868 0x97597f9f8f873838

def z1390 : W := mkw 0x48240eba3d3a6bd3 0x6db7fe787c78ffc7

def z1391 : W := mkw 0x0201f9f660000600 0x01e07ffff0000700

def z1392 : W := mkw 0x390c6f1d9e9dbded 0xffffffffffffffff

def z1393 : W := mkw 0x19040e198c8d38e8 0xb75b7f9f8f8f38f8

def z1394 : W := mkw 0x000ffdff6fe00000 0xc1fc7ffffff00000

def z1395 : W := mkw 0x00147d5c5c500000 0x41f47ffffc700000

def z1396 : W := mkw 0x06f390e27172c616 0x48a480607070c707

def z1397 : W := mkw 0x0381fb56e00db600 0x2de37e7ff008ff00

def z1398 : W := mkw 0x048eedbd0fa64032 0x93587f9f8f870038

def z1399 : W := mkw 0x68341e595cd8adcd 0x6db7fe787c78ffc7

def z1400 : W := mkw 0x001c6d1d5e900000 0x81787f9fff800000

def z1401 : W := mkw 0x43a1fbf6e12ff612 0x3de37ffff00fff00

def z1402 : W := mkw 0x28141e585e58ade5 0xefbffe787ff8ffff

def z1403 : W := mkw 0x407e04091ff00949 0xc01c00000ff00000

def z1404 : W := mkw 0x03816b16e00ff600 0x3d637f9ff00fff00

def z1405 : W := mkw 0x00011a566008a400 0x2de37e7ff008ff00

def z1406 : W := mkw 0x078392e2e16ff6b6 0x7ea78060707fffff

def z1407 : W := mkw 0x0483f9f663264032 0x93e87ffff3870038

def z1408 : W := mkw 0x44a206099fffdbff 0xfe1f80000fffffff

def z1409 : W := mkw 0x0381fbf6e00ff6a0 0x3fe37ffff00ffff8

def z1410 : W := mkw 0x04cbf7e40b6ec0b6 0xfb9effe00fffc0ff

def z1411 : W := mkw 0x0381f9f6e0077600 0x15e17ffff0073f00

def z1412 : W := mkw 0x23901240d05ff705 0x7ca78060707fff07

def z1413 : W := mkw 0x03807b54c00ff600 0x3de37ffff00fff00

def z1414 : W := mkw 0x03806bb6a00ff600 0x3de37ffff00fff00

def z1415 : W := mkw 0x41000200800f7b5b 0x3e038000000fffff

def z1416 : W := mkw 0x19000209848d38e8 0xb61b00000f8f38f8

def z1417 : W := mkw 0x5d800200800ffbff 0x3e038000000fffff

def z1418 : W := mkw 0x0381fbf6e00ff612 0x3fe3fffff00fffff

def z1419 : W := mkw 0x687e04091ff009df 0xc21c80000ff000ff

def z1420 : W := mkw 0x007f9cff7df00000 0x41f47e7ffc700000

def z1421 : W := mkw 0x44a2f7e22b6ec2b6 0xfb9effe00fffc0ff

def z1422 : W := mkw 0x1d8c6f1d8e8db8ec 0xb75b7f9f8f8f38f8

def z1423 : W := mkw 0x592002a2b13f7bfb 0x7ea78060707fffff

def z1424 : W := mkw 0x000000a995b3595b 0xfeffc1ffffffffff

def z1425 : W := mkw 0x000006a0092a4092 0xfb9effe00fffc0ff

def z1426 : W := mkw 0x0021f9f671300000 0x41e47ffff0700000

def z1427 : W := mkw 0x00000a1984893848 0xb75b7f9f8f8f38f8

def z1428 : W := mkw 0x0783fbf6e20ff620 0x3de37ffff00fff00

def z1429 : W := mkw 0x0001f95440000000 0x01407f9f80000000

def z1430 : W := mkw 0x01006b14820d3020 0xb74b7f9f838f3838

def z1431 : W := mkw 0x4020000bb4911b49 0xfeffc1ffffffffff

def z1432 : W := mkw 0x38141e585c58aded 0x6fb7fe787c78ffff

def z1433 : W := mkw 0x03ddfbf6e00ff600 0x3de37ffff00fff00

def z1434 : W := mkw 0x0783fbf6e16ff616 0xffffffffffffffff

def z1435 : W := mkw 0x010c6f1d8e8d30a0 0xb75b7f9f8f8f38f8

def z1436 : W := mkw 0x007d691f74900000 0x01607f9ff0000000

def z1437 : W := mkw 0x381c04091cd009cd 0x401480000c7000c7

def z1438 : W := mkw 0x47800200800fffff 0x3e038000000fffff

def z1439 : W := mkw 0x03810202e00ff600 0x3c230000700fff00

def z1440 : W := mkw 0x007d0c1f7c900000 0x01707e1ffc000000

def z1441 : W := mkw 0x110865058a851028 0x93587f878f870038

def z1442 : W := mkw 0x005ffdfd4fe00000 0xc1dc7fff8ff00000

def z1443 : W := mkw 0x0003fdf66a400000 0x01e07ffff0000000

def z1444 : W := mkw 0x0301f956e0013600 0x05613e1ff0003f00

def z1445 : W := mkw 0x007ffdf67b700000 0x41e47ffff0700000

def z1446 : W := mkw 0x683400abb5b35b5b 0xfeffc1ffffffffff

def z1447 : W := mkw 0x006e6d1d0fa00000 0x81587f9f8f800000

def z1448 : W := mkw 0x0003f9f661600000 0x41e47ffff0700000

def z1449 : W := mkw 0x110c6d158a851028 0x93483f8783870038

def z1450 : W := mkw 0x03017b56e00db600 0x3de37ffff00fff00

def z1451 : W := mkw 0x000c7d5d0ec00000 0xc1dc7fff8ff00000

def z1452 : W := mkw 0x40a0f3e915bec95b 0xfb9effe00fffc0ff

def z1453 : W := mkw 0x005ffd544a400000 0x01407f9f80000000

def z1454 : W := mkw 0x2a959e585c58adc5 0x6db7fe787c78ffc7

def z1455 : W := mkw 0x407c00abb5b35b5b 0xfeffc1ffffffffff

def z1456 : W := mkw 0x0009f9f762800000 0x81e87ffff3800000

def z1457 : W := mkw 0x24f390e27172c517 0x48a480607070c707

def z1458 : W := mkw 0x11000200800d10a8 0x32020000000f00f8

def z1459 : W := mkw 0x04fffdff7ff08004 0xc1fc7ffffff00000

def z1460 : W := mkw 0x030002008009b600 0x2c0300000008ff00

def z1461 : W := mkw 0x000efd5d0ec00000 0x81587f9f8f800000

def z1462 : W := mkw 0x412061a7a1a7521a 0x9248018783870038

def z1463 : W := mkw 0x007fedbf7fb00000 0x81787f9fff800000

def z1464 : W := mkw 0x001dfdff7ed00000 0xc1fc7ffffff00000

def z1465 : W := mkw 0x03800200800ff612 0x3e038000000fffff

def z1466 : W := mkw 0x180c6d1d0e8000a0 0x81587f9f8f800000

def z1467 : W := mkw 0x190c0a14800d38e8 0x36030000000f38f8

def z1468 : W := mkw 0x0001f9ff64800000 0x81f87fffff800000

def z1469 : W := mkw 0x0101fbf6e00f7200 0x3de37ffff00fff00

def z1470 : W := mkw 0x3d800200800ffdff 0x3e038000000fffff

def z1471 : W := mkw 0x43a0020995bfff5b 0xfe1f80000fffffff

def z1472 : W := mkw 0x007df9ff75b00000 0xc1fc7ffffff00000

def z1473 : W := mkw 0x00141cfa7c500000 0x41f47ffffc700000

def z1474 : W := mkw 0x190c0e1d8c8938c8 0xb75b7f9f8f8f38f8

def z1475 : W := mkw 0x0381fb56e00db600 0x35637f9ff00f3f00

def z1476 : W := mkw 0x00001a50c009b400 0x3de37ffff00fff00

def z1477 : W := mkw 0x391c6f1dde9dbded 0xbf7bff9fff8fffff

def z1478 : W := mkw 0x0000f1e2a0035200 0x3de37ffff00fff00

def z1479 : W := mkw 0x19000200800f7ae8 0x3e030000000ffff8

def z1480 : W := mkw 0x1108670d8e8d18e8 0xb75b7f9f8f8f38f8

def z1481 : W := mkw 0x04d3f7e04b6ec0b6 0xfb9effe00fffc0ff

def z1482 : W := mkw 0x0482f3e0032ec032 0xfb9effe00fffc0ff

def z1483 : W := mkw 0x19000200800d38e8 0x0401000000003800

def z1484 : W := mkw 0x582c04091e9009e9 0x821800000f8000f8

def z1485 : W := mkw 0x2295fdfe7c52c705 0x49f4fffffc70c707

def z1486 : W := mkw 0x00fffdff7ff64000 0xd1fc7ffffff70000

def z1487 : W := mkw 0x03800200800db600 0x0401000000003f00

def z1488 : W := mkw 0x00001e585c58adc5 0x6db7fe787c78ffc7

def z1489 : W := mkw 0x03800200800ffe48 0x3e030000000ffff8

def z1490 : W := mkw 0x2b95e5aebc575bc5 0x505481878c7700c7

def z1491 : W := mkw 0x005ffdff6ec00000 0x81f87fffff800000

def z1492 : W := mkw 0x391c6f1ddedd3ded 0xf77fff9fffff3fff

def z1493 : W := mkw 0x0683f7e22b6ec2b6 0xfb9effe00fffc0ff

def z1494 : W := mkw 0x007bf5e77bf00000 0xc1fc7fe7fff00000

def z1495 : W := mkw 0x0001e9b620000000 0x01407f9f80000000

def z1496 : W := mkw 0x403404091df0095b 0xc21c80000ff000ff

def z1497 : W := mkw 0x40000200800bdbdf 0x3e038000000fffff

def z1498 : W := mkw 0x07800200800ff6a4 0x3c030000000fff00

def z1499 : W := mkw 0x0482e7a00b6e40b6 0xf31eff800fff00ff

def z1500 : W := mkw 0x007ffdff7ff40020 0xd3fc7ffffff70038

def z1501 : W := mkw 0x0381fbf6e04ff604 0x7de7fffff07fff07

def z1502 : W := mkw 0x007efdfd1ff00000 0xc1dc7fff8ff00000

def z1503 : W := mkw 0x197ffdff7ff02000 0xc1fc7ffffff00000

def z1504 : W := mkw 0x2b800200800fff41 0x3c030000000fff00

def z1505 : W := mkw 0x2b800200800ff684 0x3c030000000fff00

def z1506 : W := mkw 0x19040a18840d38e8 0x36030018000f38f8

def z1507 : W := mkw 0x20101049d4d19d4d 0xfeffc1ffffffffff

def z1508 : W := mkw 0x007d1c5f7cd00000 0x01603e1ff0000000

def z1509 : W := mkw 0x180dfdff6e8008e8 0x83f87fffff8000f8

def z1510 : W := mkw 0x0073fdf67b700000 0xc1fc7ffffff00000

def z1511 : W := mkw 0x047ffdff7ff00032 0xc3fc7ffffff00038

def z1512 : W := mkw 0x0482f5e00b62c016 0xfb9effe00fffc0ff

def z1513 : W := mkw 0x09046f1d8c8d38c8 0xb75b7f9f8f8f38f8

def z1514 : W := mkw 0x0381ebb6a00f7200 0x3de37ffff00fff00

def z1515 : W := mkw 0x402061a3a3a7523a 0x9248018783870038

def z1516 : W := mkw 0x000df9ff64800000 0x01e07ffff0000000

def z1517 : W := mkw 0x0281f9f660024200 0x01e07ffff0000000

def z1518 : W := mkw 0x1d8292e0816ff8fe 0x7e878060007ff8ff

def z1519 : W := mkw 0x000067008a0d10a0 0xb75b7f9f8f8f38f8

def z1520 : W := mkw 0x0301f9f6e0037600 0x3de37ffff00fff00

def z1521 : W := mkw 0x00240cbb3db00000 0xc1fc7ffffff00000

def z1522 : W := mkw 0x0381f9f6e0075200 0x3de37ffff00fff00

def z1523 : W := mkw 0x4021f9f671324313 0x49e4fffff070c707

def z1524 : W := mkw 0x4422f5eb3ff009ff 0xc3fcfffffff000ff

def z1525 : W := mkw 0x597d081ff4913b49 0x0461001ff0003f00

def z1526 : W := mkw 0x000d6d1f6e800000 0x81787f9fff800000

def z1527 : W := mkw 0x04fffdff7ff24012 0xc1fc7ffffff00000

def z1528 : W := mkw 0x43a192e2f13fff5b 0x7ea78060707fffff

def z1529 : W := mkw 0x190c6d1d0e802000 0x81587f9f8f800000

def z1530 : W := mkw 0x0071f9f670100000 0x01e07ffff0000000

def z1531 : W := mkw 0x0002f5e90fe00000 0xc1dc7fff8ff00000

def z1532 : W := mkw 0x1389fbf6e20ff620 0x3de37ffff00fff00

def z1533 : W := mkw 0x0002f7e00b6ac096 0xfb9effe00fffc0ff

def z1534 : W := mkw 0x0482f7e04b6ec4b6 0xfbbeffe07fffc7ff

def z1535 : W := mkw 0x20101a585458ad45 0x6db7fe787c78ffc7

def z1536 : W := mkw 0x048016e0096ec0b6 0xfb9effe00fffc0ff

def z1537 : W := mkw 0x002c6d1d1fb00000 0xc15c7f9f8ff00000

def z1538 : W := mkw 0x007ffdff7ff00000 0x81683f9ff3800000

def z1539 : W := mkw 0x187ffdff7ff00848 0xc1fc7ffffff00000

def z1540 : W := mkw 0x037ffdff7ff02400 0xc1fc7ffffff00000

def z1541 : W := mkw 0x007ffdff7ff00941 0xc1fcfffffff000c7

def z1542 : W := mkw 0x0003f5e62b600000 0xc1dc7fe78ff00000

def z1543 : W := mkw 0x0001f95660000000 0x01603e1ff0000000

def z1544 : W := mkw 0x048077400a4ec0b6 0xfb9effe00fffc0ff

def z1545 : W := mkw 0x2cdfff544a4ca4a4 0x01003e0000000000

def z1546 : W := mkw 0x6b35081ff4913f49 0x0461001ff0003f00

def z1547 : W := mkw 0x3b1d081ff4913f49 0x0461001ff0003f00

def z1548 : W := mkw 0x03011856e0013600 0x05e17e7ff0003f00

def z1549 : W := mkw 0x437d081ff4913f49 0x0461001ff0003f00

def z1550 : W := mkw 0x068390e22162c216 0x488480600070c007

def z1551 : W := mkw 0x190406088c0d38e8 0x361300000c0f38f8

def z1552 : W := mkw 0x0001f1e620000000 0x01c07fe780000000

def z1553 : W := mkw 0x11086f158a8d30a8 0xb75b7f9f8f8f38f8

def z1554 : W := mkw 0x197c6f1d9e9d38e8 0xb75b7f9f8f8f38f8

def z1555 : W := mkw 0x00141e585c5889c5 0x6db7fe787c78ffc7

def z1556 : W := mkw 0x0020f1eb35b00000 0xc1fc7ffffff00000

def z1557 : W := mkw 0x28141e595cd8adcd 0xefbffe787ff8ffff

def z1558 : W := mkw 0x683012e2f17bffdf 0x7ea78060707fffff

def z1559 : W := mkw 0x407ffdff7ff24313 0xfbfeffffffffc7ff

def z1560 : W := mkw 0x0001f9f660024200 0x09e07ffff000c700

def z1561 : W := mkw 0x002efdff3ff00000 0xc1fc7ffffff00000

def z1562 : W := mkw 0x19000200800d30a0 0x34030000000f3800

def z1563 : W := mkw 0x0381f9f660040000 0x01e07ffff0000000

def z1564 : W := mkw 0x007d6dbf7fb00000 0xc1fc7ffffff00000

def z1565 : W := mkw 0x0783fbf6e32ff6b6 0xbfebfffff38fffff

def z1566 : W := mkw 0x2b81fbf6e00ff684 0x3de37ffff00fff00

def z1567 : W := mkw 0x000c6d1d0e800848 0x83587f9f8f8000f8

def z1568 : W := mkw 0x0077fdfe7d700000 0x41f47ffffc700000

def z1569 : W := mkw 0x000063a2a00f5200 0x3de37ffff00fff00

def z1570 : W := mkw 0x00001a52e009b600 0x2de37e7ff008ff00

def z1571 : W := mkw 0x000867050a8c00a0 0xb35a7f878f8f00f8

def z1572 : W := mkw 0x190067098e8d38e8 0xb75b7f9f8f8f38f8

def z1573 : W := mkw 0x28579e585c58adc5 0x6db7fe787c78ffc7

def z1574 : W := mkw 0x0783fbf6e36ff636 0xffeffffff3ffff3f

def z1575 : W := mkw 0x03800200800ff684 0x3c038000000fffc7

def z1576 : W := mkw 0x19000208840d38e8 0x361340180c0f38f8

def z1577 : W := mkw 0x42a190e26122c612 0x08a000607000c700

def z1578 : W := mkw 0x002c6d1f3e900000 0x81787f9fff800000

def z1579 : W := mkw 0x190c0209848d38e8 0x36030000000f38f8

def z1580 : W := mkw 0x04fffdff7ff40020 0xc1fc7ffffff00000

def z1581 : W := mkw 0x007ffd576ac00000 0x01403e0780000000

def z1582 : W := mkw 0x007ffd5f7ed00000 0x41f47e7ffc700000

def z1583 : W := mkw 0x180c0e198e8938e8 0xb75b7f9f8f8f38f8

def z1584 : W := mkw 0x0081f9f66002c000 0x09e07ffff000c000

def z1585 : W := mkw 0x007ffdff7ff00101 0xc9fcfffffff0c707

def z1586 : W := mkw 0x190c6f1d8e8db8ec 0xbf5bff9f8f8ff8ff

def z1587 : W := mkw 0x402010e23172c317 0x48a480607070c707

def z1588 : W := mkw 0x000014e009624012 0xfb9effe00fffc0ff

def z1589 : W := mkw 0x0281f3e2e00fd600 0x3de37ffff00fff00

def z1590 : W := mkw 0x207ffdff7ff08404 0xc1fc7ffffff00000

def z1591 : W := mkw 0x000cfdfd0e800000 0x81d87fff8f800000

def z1592 : W := mkw 0x391c1e5c5c58adc5 0x6db7fe787c78ffc7

def z1593 : W := mkw 0x007ffdff7ff24953 0xffffffffffffffff

def z1594 : W := mkw 0x592c06099fbf7bfb 0xfe1f80000fffffff

def z1595 : W := mkw 0x402000a3a1a3521a 0xfeffc1ffffffffff

def z1596 : W := mkw 0x79000200800fffff 0x3e038000000fffff

def z1597 : W := mkw 0x2c161e585e58ade5 0x6db7fe787c78ffc7

def z1598 : W := mkw 0x407ffdff7ff2495b 0xfbfeffffffffc0ff

def z1599 : W := mkw 0x0001fdf66a000000 0x81f87fffff800000

def z1600 : W := mkw 0x0000164008488084 0x6db7fe787c78ffc7

def z1601 : W := mkw 0x285e1e585e58adc5 0x6db7fe787c78ffc7

def z1602 : W := mkw 0x0381fb56e00ff600 0x3d633e1ff00fff00

def z1603 : W := mkw 0x1d800200800db8ec 0x36030000000f38f8

def z1604 : W := mkw 0x44a292e2b17fdbff 0x7ea78060707fffff

def z1605 : W := mkw 0x087ffdff7ff008c0 0xc1fc7ffffff000c0

def z1606 : W := mkw 0x28001a585418adc5 0x6db7fe787c78ffc7

def z1607 : W := mkw 0x0482f7400b6c80b6 0xf31eff800fff00ff

def z1608 : W := mkw 0x04e3f7e22b6ec0b6 0xfb9effe00fffc0ff

def z1609 : W := mkw 0x402290e231724313 0x48a480607070c707

def z1610 : W := mkw 0x04ebe3a723aec0b6 0xba4a8187838fc0ff

def z1611 : W := mkw 0x190c6b1d868d3868 0xb74b7f9f838f3838

def z1612 : W := mkw 0x402010e27132c713 0x48a480607070c707

def z1613 : W := mkw 0x190c6f1d9e9d39e9 0xf75fff9f8fff38ff

def z1614 : W := mkw 0x03800200800ff6a0 0x3e030000000ffff8

def z1615 : W := mkw 0x28140e185c182dc1 0x6db7fe787c78ffc7

def z1616 : W := mkw 0x110c6d1d8e851868 0xb75b7f9f8f8f38f8

def z1617 : W := mkw 0x08046f198e8d38e8 0xb75b7f9f8f8f38f8

def z1618 : W := mkw 0x04a290e23172c016 0x48a480607070c007

def z1619 : W := mkw 0x03fffdff7ff40000 0xc1fc7ffffff00000

def z1620 : W := mkw 0x038092e0800ff600 0x3c830060000fff00

def z1621 : W := mkw 0x402000a2b1335313 0xfeffc1ffffffffff

def z1622 : W := mkw 0x381c1e585e58ade5 0x6db7fe787c78ffc7

def z1623 : W := mkw 0x006ffdff2fe00000 0xc1dc7fff8ff00000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6])],[(0,[z7,z0,z2,z8,z3,z4,z6]),(1,[z0,z2,z8,z4,z6,z9])],[(0,[z0,z2,z8,z3,z4,z10,z6])],[(1,[z11,z8,z3,z4,z12,z6]),(0,[z13,z2,z8,z3,z14,z4,z6]),(0,[z0,z2,z8,z15,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z16]),(0,[z0,z2,z8,z3,z4,z17,z6]),(1,[z18,z0,z2,z3,z4,z6])],[(0,[z0,z2,z19,z8,z3,z4,z6]),(1,[z20,z2,z21,z8,z4,z6]),(0,[z20,z0,z2,z8,z4,z22,z6]),(0,[z23,z0,z2,z8,z3,z4,z6])],[(0,[z0,z24,z25,z8,z3,z4,z6]),(0,[z0,z2,z8,z26,z3,z27,z6]),(1,[z0,z28,z2,z3,z4,z6])],[(1,[z29,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z30,z3,z4,z6]),(0,[z0,z1,z8,z3,z4,z12,z6]),(1,[z31,z0,z2,z3,z32,z6])],[(0,[z33,z2,z8,z3,z4,z34,z6]),(0,[z0,z8,z3,z4,z6,z35,z36])],[(0,[z0,z2,z8,z37,z3,z4,z6]),(0,[z0,z2,z8,z3,z38,z4,z6]),(0,[z39,z40,z2,z8,z3,z4,z6]),(0,[z39,z0,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z41,z3,z4,z6])],[(0,[z42,z0,z2,z8,z3,z4,z6])],[(1,[z0,z8,z3,z4,z6,z43]),(1,[z44,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z45,z4,z6]),(0,[z46,z0,z2,z8,z3,z47,z6]),(0,[z0,z48,z2,z8,z3,z4,z6]),(0,[z49,z0,z8,z26,z3,z4,z6])],[(0,[z50,z0,z2,z8,z3,z4,z6])],[(0,[z1,z29,z2,z8,z3,z4,z6]),(0,[z0,z51,z2,z8,z3,z4,z6]),(1,[z52,z0,z2,z53,z4,z6]),(0,[z54,z0,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z55,z56,z4,z6])]],
   [[(0,[z57,z0,z2,z8,z3,z4,z6])],[(0,[z58,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z59]),(0,[z0,z2,z8,z60,z3,z4,z6]),(0,[z39,z0,z2,z61,z8,z3,z6])],[(0,[z0,z2,z8,z3,z4,z62,z6]),(0,[z0,z2,z63,z8,z3,z4,z6]),(0,[z0,z2,z8,z64,z3,z4,z6])],[(0,[z65,z0,z2,z8,z3,z4,z6]),(0,[z0,z48,z2,z3,z4,z5,z6])],[(0,[z66,z11,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z67,z6])],[(0,[z0,z2,z8,z3,z68,z4,z6])],[(0,[z69,z20,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z70,z4,z6])],[(0,[z0,z2,z8,z3,z71,z4,z6]),(0,[z0,z2,z8,z3,z72,z4,z6]),(1,[z0,z1,z73,z3,z4,z6])],[(0,[z74,z11,z2,z8,z3,z4,z6]),(0,[z29,z2,z8,z75,z3,z4,z6]),(0,[z2,z8,z75,z3,z4,z6,z76])],[(0,[z0,z2,z77,z8,z3,z4,z6]),(0,[z0,z2,z78,z8,z3,z4,z6]),(0,[z33,z2,z8,z79,z3,z4,z6]),(0,[z80,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z3,z4,z6]),(0,[z0,z2,z8,z3,z81,z4,z6])],[(0,[z29,z2,z8,z3,z4,z5,z6]),(0,[z0,z25,z2,z8,z82,z4,z6]),(1,[z0,z2,z8,z83,z4,z6])],[(0,[z49,z11,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z84,z4,z6]),(0,[z0,z2,z85,z8,z3,z4,z6]),(0,[z0,z8,z26,z3,z4,z12,z6]),(0,[z86,z0,z87,z2,z8,z3,z4]),(0,[z0,z2,z8,z3,z88,z4,z6])],[],[(0,[z52,z0,z2,z73,z3,z4,z6]),(0,[z0,z2,z8,z3,z89,z4,z6])],[(0,[z0,z2,z8,z3,z4,z90,z6]),(0,[z2,z8,z91,z75,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z92,z36])],[(0,[z93,z2,z8,z3,z94,z4,z6]),(0,[z0,z2,z95,z8,z3,z4,z6])]],
   [[(0,[z29,z2,z8,z3,z96,z4,z6]),(0,[z0,z97,z2,z8,z3,z4,z6])],[(0,[z98,z0,z2,z8,z3,z4,z6])],[(0,[z99,z0,z2,z8,z3,z4,z6])],[(0,[z29,z2,z8,z100,z3,z4,z6]),(0,[z101,z0,z2,z21,z8,z4,z6]),(0,[z0,z2,z8,z94,z4,z102,z6]),(0,[z0,z2,z3,z4,z5,z6,z103])],[(0,[z29,z2,z8,z3,z4,z12,z6]),(0,[z0,z2,z8,z3,z104,z4,z6]),(0,[z2,z8,z3,z4,z34,z6,z105]),(0,[z106,z0,z2,z8,z3,z4,z6])],[(0,[z20,z107,z2,z8,z3,z4,z6]),(0,[z108,z0,z2,z8,z3,z4,z6])],[(0,[z109,z0,z2,z8,z3,z4,z6]),(0,[z46,z0,z2,z8,z3,z4,z6])],[(0,[z46,z2,z110,z8,z3,z4,z6]),(0,[z111,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z21,z8,z91,z4,z6])],[(0,[z52,z101,z0,z2,z8,z4,z6]),(0,[z0,z2,z8,z112,z3,z4,z6]),(0,[z0,z2,z113,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z114])],[(0,[z29,z2,z8,z3,z14,z4,z6]),(0,[z0,z8,z3,z4,z12,z6,z76])],[(0,[z0,z2,z8,z3,z4,z6,z115]),(0,[z0,z116,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z117,z3,z4,z6])],[],[(0,[z0,z0,z2,z8,z3,z4,z6]),(0,[z118,z29,z2,z8,z3,z4,z6]),(0,[z48,z29,z2,z8,z3,z4,z6]),(0,[z49,z29,z2,z8,z3,z4,z6]),(0,[z58,z2,z8,z3,z4,z34,z6]),(0,[z0,z2,z119,z8,z3,z4,z6])],[(0,[z0,z2,z110,z8,z3,z4,z6]),(0,[z20,z120,z2,z8,z3,z4,z6])],[(0,[z29,z2,z8,z79,z3,z4,z6]),(0,[z0,z2,z8,z121,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z122])],[(0,[z0,z2,z8,z3,z4,z123,z6])]],
   [[],[(0,[z49,z107,z0,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z124,z4,z6]),(0,[z0,z2,z8,z4,z6,z125,z76])],[],[(0,[z20,z46,z2,z8,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z126,z36])],[(0,[z107,z0,z29,z8,z3,z4,z6]),(0,[z2,z127,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z36])],[(1,[z11,z48,z8,z3,z4,z6]),(0,[z128,z29,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z129,z4,z6]),(0,[z0,z2,z3,z4,z130,z22,z6]),(0,[z0,z2,z8,z91,z100,z4,z6]),(1,[z131,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z132,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z133,z6])],[],[(0,[z134,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z135,z6]),(0,[z0,z2,z8,z3,z4,z136,z6]),(0,[z0,z2,z8,z3,z4,z6,z137])],[(0,[z11,z2,z8,z3,z138,z4,z6]),(0,[z11,z2,z8,z73,z3,z4,z6]),(1,[z20,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z75,z3,z4,z6]),(0,[z0,z1,z48,z8,z3,z4,z6])],[(0,[z52,z0,z25,z2,z8,z4,z6]),(0,[z0,z2,z139,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z140])],[(0,[z0,z118,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z3,z4,z5,z6]),(0,[z141,z20,z0,z2,z8,z4,z6]),(0,[z46,z2,z8,z3,z4,z6,z105])],[(0,[z31,z11,z2,z8,z3,z4,z6]),(0,[z31,z20,z2,z8,z3,z4,z6]),(0,[z2,z8,z142,z75,z3,z4,z6])],[(0,[z0,z1,z2,z8,z3,z4,z6]),(1,[z49,z0,z8,z3,z4,z76])],[(0,[z11,z2,z143,z8,z3,z4,z6]),(0,[z144,z0,z2,z8,z3,z4,z6]),(0,[z145,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z22,z6])],[(0,[z2,z8,z146,z75,z3,z4,z6]),(0,[z0,z25,z8,z26,z3,z4,z6])]],
   [[(0,[z33,z46,z2,z8,z3,z4,z6]),(0,[z147,z0,z2,z8,z3,z4,z6])],[(0,[z29,z2,z8,z148,z3,z4,z6]),(0,[z20,z2,z8,z3,z96,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z105]),(1,[z149,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z150]),(0,[z0,z2,z8,z3,z4,z151,z6]),(0,[z0,z2,z8,z148,z3,z55,z6])],[(1,[z0,z2,z8,z152,z3,z6]),(0,[z31,z153,z0,z2,z8,z3,z6]),(0,[z0,z2,z8,z3,z154,z4,z6])],[(0,[z11,z0,z8,z3,z4,z12,z6]),(0,[z0,z8,z3,z94,z4,z12,z6])],[(0,[z155,z0,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z3,z4,z156,z6]),(0,[z20,z2,z8,z100,z3,z4,z6]),(0,[z0,z157,z2,z8,z3,z94,z6]),(0,[z158,z2,z8,z3,z4,z6,z76])],[(0,[z153,z11,z2,z8,z3,z4,z6]),(0,[z11,z2,z21,z8,z3,z4,z6]),(0,[z153,z20,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z3,z4,z12,z6]),(0,[z0,z2,z8,z3,z4,z6,z159]),(0,[z39,z0,z2,z8,z3,z4,z36])],[(0,[z33,z2,z8,z75,z3,z4,z6]),(1,[z160,z2,z8,z3,z4,z34]),(0,[z161,z0,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z34,z6])],[(0,[z29,z2,z8,z3,z82,z4,z6]),(0,[z0,z2,z162,z163,z3,z4,z6]),(1,[z164,z2,z8,z3,z4,z6]),(0,[z86,z0,z165,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z166])],[(0,[z20,z2,z8,z3,z14,z4,z6]),(0,[z167,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z27,z4,z6]),(0,[z0,z2,z8,z168,z3,z6,z169])],[(0,[z170,z2,z110,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z171,z4,z6]),(0,[z0,z2,z8,z3,z172,z4,z6]),(0,[z0,z2,z173,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z174,z6]),(0,[z0,z2,z8,z163,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z175,z6])],[(0,[z176,z11,z2,z8,z3,z4,z6]),(0,[z31,z29,z2,z8,z3,z4,z6]),(1,[z0,z24,z8,z82,z4,z6])],[],[(0,[z20,z2,z8,z79,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z125])]],
   [[(0,[z170,z0,z2,z3,z4,z5,z6]),(0,[z177,z0,z2,z8,z3,z4,z6])],[(0,[z178,z11,z2,z8,z3,z4,z6]),(1,[z2,z8,z179,z3,z4,z6]),(0,[z178,z20,z2,z8,z3,z4,z6]),(0,[z141,z2,z8,z75,z3,z4,z6]),(0,[z0,z180,z2,z8,z3,z4,z6])],[(1,[z0,z2,z8,z4,z6,z181]),(0,[z182,z0,z2,z8,z3,z4,z6]),(0,[z0,z183,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z184,z3,z4,z6]),(0,[z0,z2,z8,z148,z3,z22,z6])],[(0,[z29,z2,z162,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z185,z6]),(0,[z0,z2,z186,z8,z3,z4,z6])],[(0,[z11,z13,z2,z8,z3,z4,z6]),(0,[z0,z187,z2,z8,z3,z4,z6]),(0,[z25,z2,z8,z75,z3,z4,z6]),(0,[z0,z188,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z189,z6]),(0,[z0,z24,z2,z21,z8,z4,z6]),(0,[z190,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z191,z6]),(0,[z141,z0,z2,z8,z3,z192,z4])],[(0,[z107,z0,z8,z3,z94,z4,z6]),(0,[z153,z29,z2,z8,z3,z4,z6])],[(0,[z29,z2,z8,z3,z4,z47,z6]),(0,[z101,z0,z2,z8,z3,z4,z6]),(0,[z2,z8,z73,z75,z3,z4,z6])],[(0,[z153,z0,z8,z73,z3,z4,z6])],[(0,[z0,z2,z8,z193,z3,z4,z6]),(0,[z194,z0,z2,z8,z3,z4,z6]),(0,[z0,z8,z3,z4,z195,z22,z6])],[(0,[z11,z48,z2,z8,z3,z4,z6]),(0,[z107,z2,z8,z75,z3,z4,z6]),(0,[z29,z2,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z196,z6]),(0,[z0,z2,z8,z3,z4,z6,z197])],[(0,[z0,z2,z8,z3,z198,z4,z6]),(0,[z199,z0,z2,z8,z3,z4,z6]),(0,[z153,z107,z0,z8,z3,z4,z6])],[(0,[z29,z2,z8,z3,z55,z4,z6]),(1,[z2,z8,z200,z3,z4,z6]),(0,[z0,z116,z61,z8,z3,z4,z6]),(0,[z0,z2,z201,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z202]),(0,[z0,z2,z8,z100,z3,z4,z203])],[(0,[z49,z20,z2,z8,z3,z4,z6]),(1,[z20,z2,z8,z4,z22,z6]),(0,[z0,z2,z8,z3,z204,z4,z6])],[(0,[z170,z2,z8,z3,z4,z6,z105]),(0,[z0,z2,z8,z3,z4,z6,z205])]],
   [[(0,[z2,z8,z3,z4,z206,z6,z105]),(0,[z0,z2,z21,z8,z4,z22,z6])],[(0,[z0,z207,z21,z8,z3,z4,z6])],[(0,[z20,z2,z8,z148,z3,z4,z6]),(0,[z39,z2,z8,z75,z3,z4,z6])],[(0,[z2,z8,z79,z3,z4,z6,z105]),(0,[z86,z0,z1,z2,z3,z4,z6]),(0,[z0,z208,z2,z8,z3,z4,z6])],[(0,[z170,z0,z2,z79,z3,z4,z6]),(0,[z2,z61,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z209,z4,z6]),(0,[z49,z0,z2,z8,z3,z4,z12]),(1,[z210,z2,z8,z3,z4,z6])],[(0,[z29,z2,z8,z3,z4,z203,z6]),(0,[z0,z211,z2,z8,z3,z4,z6]),(0,[z52,z0,z2,z162,z3,z4,z6]),(0,[z212,z0,z2,z8,z3,z4,z6])],[(0,[z11,z2,z77,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z213]),(1,[z214,z0,z8,z3,z4,z6])],[],[(1,[z20,z2,z8,z91,z4,z6]),(0,[z0,z2,z8,z4,z22,z6,z169]),(1,[z0,z2,z8,z215,z4,z6])],[(0,[z20,z2,z8,z3,z82,z4,z6]),(0,[z20,z0,z2,z8,z75,z4,z6]),(0,[z153,z0,z157,z8,z3,z4,z6])],[(0,[z58,z2,z8,z75,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z216,z6]),(0,[z217,z0,z2,z8,z3,z4,z6]),(1,[z0,z2,z8,z4,z218,z6]),(0,[z0,z219,z2,z8,z3,z4,z6])],[(1,[z11,z29,z8,z3,z4,z6]),(0,[z0,z2,z220,z8,z3,z4,z6]),(1,[z221,z2,z8,z3,z4,z6])],[(0,[z222,z0,z2,z8,z3,z4,z6]),(1,[z2,z8,z3,z4,z223,z6])],[(0,[z224,z0,z2,z8,z3,z4,z6]),(0,[z0,z225,z2,z8,z3,z4,z6])],[(1,[z2,z8,z3,z4,z6,z226]),(0,[z0,z2,z8,z227,z96,z4,z6]),(0,[z0,z2,z8,z3,z228,z4,z6])]],
   [[(0,[z229,z0,z2,z8,z3,z4,z6]),(0,[z230,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z231,z6])],[(0,[z86,z170,z0,z2,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z232,z6]),(0,[z0,z2,z8,z3,z233,z4,z6])],[(0,[z0,z2,z163,z3,z4,z5,z6]),(1,[z234,z2,z8,z3,z4,z6])],[(0,[z235,z0,z2,z8,z3,z4,z6]),(0,[z0,z236,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z237]),(0,[z20,z2,z162,z8,z3,z4,z6])],[(0,[z238,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z239,z3,z4,z6]),(0,[z52,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z8,z3,z240,z4,z6])],[(0,[z0,z2,z8,z241,z3,z4,z6]),(0,[z0,z2,z8,z4,z6,z181,z105]),(0,[z0,z2,z8,z242,z3,z4,z6]),(0,[z0,z243,z2,z8,z3,z4,z6])],[(0,[z244,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z245]),(0,[z0,z24,z8,z3,z82,z4,z6]),(0,[z0,z2,z8,z246,z3,z4,z6])],[(0,[z20,z2,z8,z3,z4,z47,z6]),(0,[z247,z0,z2,z8,z3,z4,z6]),(1,[z2,z8,z3,z4,z6,z248]),(0,[z249,z2,z8,z3,z53,z4,z6]),(1,[z250,z2,z8,z3,z4,z6])],[(0,[z11,z0,z2,z8,z3,z4,z6]),(0,[z13,z29,z2,z8,z3,z4,z6]),(0,[z251,z0,z2,z8,z3,z4,z6]),(0,[z0,z120,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z252,z4,z6])],[(0,[z11,z2,z110,z8,z3,z4,z6]),(0,[z0,z25,z2,z8,z4,z203,z6]),(0,[z0,z2,z8,z3,z192,z4,z47])],[(0,[z11,z101,z2,z8,z3,z4,z6]),(0,[z29,z2,z8,z3,z253,z4,z6]),(0,[z0,z2,z8,z37,z73,z4,z6]),(0,[z149,z2,z8,z3,z4,z254,z6]),(0,[z0,z2,z21,z8,z163,z4,z6])],[(0,[z29,z2,z8,z91,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z255]),(0,[z256,z0,z2,z8,z3,z4,z6]),(0,[z0,z87,z8,z73,z3,z4,z6]),(0,[z0,z2,z8,z152,z73,z3,z6]),(1,[z0,z2,z257,z3,z4,z6]),(0,[z0,z2,z8,z91,z3,z55,z6])],[(0,[z20,z2,z8,z3,z258,z4,z6]),(0,[z20,z2,z8,z3,z55,z4,z6]),(0,[z2,z8,z3,z4,z6,z114,z169])],[(0,[z0,z2,z8,z259,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z260]),(0,[z261,z0,z2,z8,z3,z6,z105]),(0,[z0,z2,z262,z8,z3,z4,z6]),(0,[z0,z2,z8,z263,z3,z4,z6])]],
   [[(0,[z264,z29,z2,z8,z3,z4,z6]),(0,[z58,z2,z8,z79,z3,z4,z6]),(0,[z20,z24,z2,z8,z3,z4,z6])],[(0,[z11,z2,z8,z3,z4,z6,z36]),(0,[z0,z2,z8,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z265,z4,z6])],[(0,[z266,z11,z2,z8,z3,z4,z6]),(0,[z29,z157,z2,z8,z3,z4,z6]),(0,[z86,z2,z8,z75,z3,z4,z6]),(0,[z0,z157,z2,z8,z3,z55,z6]),(0,[z2,z8,z3,z267,z53,z4,z6])],[],[(0,[z2,z8,z75,z3,z268,z4,z6]),(0,[z160,z0,z2,z8,z3,z4,z34]),(0,[z0,z2,z73,z163,z3,z4,z6]),(0,[z164,z2,z8,z3,z4,z12,z6]),(0,[z269,z2,z21,z8,z3,z4,z6]),(0,[z0,z270,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z271]),(0,[z272,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z273])],[(0,[z20,z2,z8,z3,z4,z203,z6]),(0,[z101,z0,z2,z8,z91,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z274])],[(0,[z275,z25,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z5,z6]),(0,[z0,z2,z8,z3,z4,z6,z276])],[(0,[z39,z46,z0,z2,z8,z3,z6]),(0,[z153,z0,z2,z8,z3,z94,z6]),(0,[z39,z0,z157,z2,z8,z3,z6]),(0,[z0,z2,z277,z8,z3,z4,z6])],[(0,[z0,z278,z110,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z279])],[(0,[z11,z1,z2,z8,z3,z4,z6]),(0,[z280,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z281,z8,z3,z4,z6]),(0,[z2,z8,z75,z3,z81,z4,z6])],[(0,[z11,z2,z8,z3,z4,z22,z6]),(0,[z0,z2,z8,z3,z4,z282,z6]),(0,[z0,z2,z8,z3,z4,z283,z6]),(0,[z0,z2,z8,z284,z94,z4,z6]),(0,[z0,z2,z8,z3,z4,z285,z6]),(0,[z286,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z287])],[(0,[z29,z2,z61,z8,z3,z4,z6]),(0,[z0,z2,z8,z288,z3,z4,z6])],[(0,[z170,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z96,z4,z6]),(0,[z0,z2,z8,z91,z3,z22,z6]),(1,[z161,z0,z2,z8,z3,z4])],[(1,[z11,z8,z3,z94,z4,z6]),(0,[z11,z2,z8,z3,z4,z6,z105]),(0,[z0,z2,z8,z289,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z290,z6])],[(1,[z0,z2,z8,z3,z6,z159])]],
   [[(0,[z0,z2,z8,z3,z4,z156,z6]),(0,[z0,z2,z8,z3,z4,z6,z291]),(0,[z46,z2,z8,z3,z14,z4,z6]),(0,[z0,z2,z292,z8,z3,z4,z6]),(0,[z86,z31,z0,z2,z3,z4,z6]),(0,[z0,z2,z8,z100,z3,z4,z6])],[(0,[z2,z110,z8,z3,z4,z34,z6]),(0,[z0,z2,z8,z3,z6,z159,z169])],[(0,[z293,z20,z2,z8,z3,z4,z6]),(0,[z214,z0,z8,z3,z4,z6,z36])],[(0,[z0,z157,z2,z8,z3,z22,z6]),(0,[z0,z294,z2,z8,z3,z4,z6])],[(0,[z11,z2,z8,z3,z4,z34,z6]),(1,[z0,z2,z8,z284,z4,z6])],[(0,[z29,z2,z8,z3,z4,z295,z6]),(1,[z58,z2,z8,z3,z206,z6]),(0,[z0,z2,z8,z148,z3,z47,z6])],[(0,[z0,z264,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z296,z79,z4,z6]),(0,[z0,z2,z8,z3,z297,z4,z6]),(0,[z24,z2,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z14,z4,z6]),(0,[z0,z24,z8,z3,z4,z12,z6]),(0,[z0,z298,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z299,z3,z4,z6]),(0,[z0,z2,z8,z300,z3,z4,z6])],[(0,[z301,z0,z2,z8,z3,z4,z6])],[(0,[z11,z2,z8,z163,z3,z4,z6]),(0,[z20,z0,z2,z8,z4,z203,z6])],[(1,[z2,z8,z302,z3,z4,z6]),(0,[z0,z2,z8,z303,z3,z4,z6]),(0,[z0,z2,z8,z3,z304,z4,z6])],[(0,[z0,z2,z8,z79,z3,z4,z6]),(0,[z0,z305,z2,z8,z3,z4,z6]),(0,[z306,z0,z2,z8,z3,z4,z6])],[(0,[z307,z29,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z308,z3,z4,z6]),(0,[z20,z2,z8,z3,z253,z4,z6]),(0,[z0,z2,z309,z8,z3,z4,z6]),(0,[z310,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z311,z8,z3,z4,z6])],[(0,[z20,z2,z8,z91,z3,z4,z6]),(1,[z0,z2,z8,z3,z185,z6]),(0,[z0,z312,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z215,z3,z4,z6])],[(0,[z2,z8,z148,z75,z3,z4,z6]),(0,[z52,z0,z2,z8,z91,z4,z6])],[(0,[z313,z0,z2,z8,z3,z4,z6]),(0,[z29,z29,z2,z8,z3,z4,z6]),(0,[z29,z2,z8,z3,z4,z6,z169]),(0,[z0,z314,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z315,z3,z4,z6]),(0,[z0,z2,z8,z316,z3,z4,z6])]],
   [[(0,[z29,z2,z8,z3,z53,z4,z6])],[(0,[z20,z58,z2,z8,z3,z4,z6]),(0,[z0,z2,z317,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z318,z4,z6])],[(0,[z0,z319,z2,z8,z3,z4,z6]),(0,[z52,z0,z2,z21,z3,z4,z6])],[(0,[z20,z157,z2,z8,z3,z4,z6]),(0,[z320,z0,z2,z8,z3,z4,z6]),(0,[z86,z0,z2,z3,z4,z6,z103])],[(1,[z256,z0,z8,z3,z4,z6])],[(0,[z2,z8,z75,z3,z4,z6,z36]),(0,[z321,z0,z2,z8,z3,z4,z6]),(0,[z0,z48,z8,z3,z94,z4,z6]),(0,[z0,z2,z8,z322,z3,z4,z6]),(0,[z250,z0,z2,z8,z3,z4,z6])],[(0,[z0,z2,z323,z8,z3,z4,z6]),(0,[z20,z2,z324,z8,z3,z4,z6]),(0,[z0,z8,z26,z3,z94,z4,z6]),(0,[z18,z0,z2,z3,z4,z22,z6]),(1,[z0,z2,z8,z91,z55,z6]),(0,[z0,z2,z8,z3,z4,z6,z325])],[(0,[z2,z8,z79,z75,z3,z4,z6]),(0,[z42,z2,z8,z75,z3,z4,z6]),(0,[z58,z46,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z326,z6]),(1,[z177,z0,z2,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z327,z6])],[(0,[z141,z0,z2,z8,z55,z4,z6])],[(0,[z2,z8,z3,z4,z328,z254,z6]),(0,[z0,z2,z8,z3,z4,z329,z6])],[(0,[z0,z2,z8,z3,z330,z4,z6])],[(0,[z331,z0,z2,z8,z3,z4,z6]),(1,[z332,z2,z8,z3,z4,z6]),(0,[z221,z0,z2,z8,z3,z4,z6])],[(0,[z11,z0,z29,z8,z3,z4,z6]),(0,[z333,z0,z2,z8,z3,z4,z6]),(0,[z39,z141,z0,z2,z8,z3,z4])],[(0,[z20,z2,z61,z8,z3,z4,z6])],[(0,[z0,z2,z8,z148,z3,z4,z6])],[(0,[z20,z0,z2,z8,z253,z4,z6]),(0,[z0,z2,z8,z334,z3,z4,z6])]],
   [[(0,[z0,z2,z8,z3,z4,z335,z6]),(0,[z0,z2,z8,z3,z4,z336,z6]),(0,[z0,z2,z8,z3,z4,z337,z6]),(0,[z0,z2,z8,z3,z338,z4,z6])],[(0,[z339,z0,z2,z8,z3,z4,z6]),(0,[z0,z340,z2,z8,z3,z4,z6]),(0,[z0,z2,z341,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z342])],[(0,[z2,z8,z75,z3,z4,z6,z105]),(0,[z0,z2,z8,z3,z4,z343,z6]),(0,[z0,z87,z2,z8,z3,z4,z12]),(0,[z52,z0,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z344,z6]),(0,[z39,z58,z0,z2,z8,z3,z6]),(0,[z0,z2,z8,z345,z3,z4,z6]),(0,[z221,z2,z8,z3,z4,z6,z36])],[(0,[z234,z0,z2,z8,z3,z4,z6]),(0,[z57,z0,z2,z8,z3,z6,z103])],[(0,[z0,z2,z8,z3,z346,z4,z6]),(0,[z0,z2,z8,z3,z82,z4,z6])],[(1,[z261,z0,z2,z8,z3,z6])],[(1,[z0,z8,z303,z3,z4,z6]),(0,[z347,z0,z2,z8,z3,z4,z6])],[(0,[z11,z2,z8,z3,z4,z216,z6]),(0,[z11,z0,z48,z8,z3,z4,z6]),(0,[z2,z8,z79,z3,z14,z4,z6]),(0,[z106,z2,z162,z8,z3,z4,z6]),(0,[z0,z24,z2,z8,z91,z4,z6]),(0,[z0,z2,z8,z3,z348,z4,z6]),(0,[z269,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z215,z4,z6,z36])],[(0,[z0,z2,z8,z3,z4,z349,z6]),(1,[z350,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z126])],[(0,[z0,z2,z8,z3,z4,z351,z6]),(0,[z0,z2,z8,z3,z4,z352,z6]),(0,[z0,z2,z8,z3,z4,z6,z353]),(0,[z0,z2,z8,z3,z267,z4,z6])],[(0,[z0,z2,z163,z3,z96,z4,z6]),(1,[z0,z2,z8,z263,z4,z6])],[(0,[z0,z2,z8,z354,z3,z4,z6]),(0,[z355,z0,z2,z8,z3,z4,z6])],[(0,[z2,z8,z75,z163,z3,z4,z6]),(0,[z0,z2,z8,z3,z356,z4,z6])],[(0,[z11,z107,z2,z8,z3,z4,z6]),(0,[z58,z0,z2,z8,z3,z206,z6]),(0,[z52,z0,z2,z3,z96,z4,z6])],[(1,[z0,z278,z8,z3,z4,z6]),(0,[z101,z0,z2,z8,z4,z22,z6]),(0,[z49,z0,z2,z143,z8,z3,z4]),(0,[z0,z2,z8,z3,z6,z357,z76])]],
   [[(0,[z20,z29,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z3,z4,z6,z169]),(0,[z0,z2,z162,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z358])],[(0,[z359,z0,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z3,z53,z4,z6]),(0,[z0,z2,z8,z3,z4,z102,z6])],[(1,[z20,z2,z8,z75,z4,z6]),(0,[z46,z2,z8,z75,z3,z4,z6]),(0,[z360,z0,z2,z8,z3,z4,z6])],[],[(0,[z29,z2,z8,z3,z4,z254,z6]),(1,[z0,z2,z8,z37,z4,z6]),(0,[z0,z2,z8,z3,z4,z47,z6])],[(0,[z361,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z362]),(0,[z363,z0,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z364,z4,z6]),(0,[z153,z0,z2,z8,z3,z55,z6]),(0,[z0,z2,z8,z365,z3,z4,z6]),(1,[z0,z2,z8,z4,z6,z366]),(0,[z0,z2,z8,z367,z3,z4,z6])],[(0,[z0,z2,z2,z8,z3,z4,z6]),(0,[z368,z20,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z369,z3,z4,z6]),(0,[z370,z0,z2,z8,z3,z4,z6]),(0,[z0,z371,z2,z8,z3,z4,z6])],[(0,[z0,z24,z48,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z372,z6])],[(0,[z0,z2,z8,z3,z4,z373,z6]),(0,[z0,z2,z8,z3,z258,z4,z6]),(0,[z158,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z55,z4,z6])],[],[(0,[z0,z162,z8,z73,z3,z4,z6]),(0,[z131,z0,z2,z8,z3,z4,z6]),(0,[z374,z0,z2,z3,z4,z6,z169]),(0,[z0,z2,z8,z3,z4,z6,z375])],[(1,[z178,z2,z8,z3,z4,z6]),(0,[z11,z46,z2,z8,z3,z4,z6]),(0,[z0,z24,z2,z8,z3,z4,z6]),(0,[z25,z376,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z328,z6]),(0,[z377,z0,z2,z8,z3,z4,z6])],[(0,[z33,z29,z2,z8,z3,z4,z6]),(0,[z2,z8,z75,z3,z3,z4,z6]),(1,[z0,z8,z3,z4,z336,z6]),(1,[z0,z25,z8,z26,z4,z6])],[(0,[z11,z0,z8,z3,z94,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z378]),(0,[z0,z2,z8,z3,z379,z4,z6]),(0,[z0,z48,z8,z26,z3,z4,z6])],[(0,[z0,z2,z8,z3,z380,z4,z6])]],
   [[(0,[z0,z2,z8,z3,z4,z381,z6])],[(0,[z29,z2,z8,z382,z3,z4,z6]),(0,[z29,z2,z8,z3,z4,z6,z103]),(0,[z49,z0,z1,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z383,z4,z6]),(0,[z2,z8,z3,z4,z203,z6,z384])],[(0,[z11,z2,z8,z75,z3,z4,z6]),(0,[z385,z2,z8,z3,z4,z6,z103])],[(0,[z20,z170,z2,z8,z3,z4,z6]),(0,[z46,z0,z2,z8,z3,z206,z6]),(0,[z0,z25,z2,z257,z3,z4,z6]),(0,[z0,z2,z8,z148,z4,z22,z6])],[(0,[z11,z2,z8,z3,z4,z5,z6]),(0,[z0,z2,z8,z3,z4,z12,z6])],[(0,[z0,z2,z386,z8,z3,z4,z6]),(0,[z39,z0,z2,z8,z3,z192,z6]),(0,[z0,z2,z8,z3,z4,z387,z6])],[(0,[z0,z2,z8,z3,z4,z388,z6])],[(0,[z0,z2,z389,z8,z3,z4,z6]),(0,[z0,z390,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z391]),(0,[z392,z0,z2,z8,z3,z4,z6]),(0,[z153,z0,z2,z8,z3,z22,z6]),(0,[z52,z0,z2,z8,z4,z22,z6])],[(1,[z360,z0,z2,z8,z3,z4]),(0,[z2,z8,z3,z96,z4,z393,z6]),(1,[z141,z0,z2,z8,z4,z169])],[],[(0,[z11,z2,z8,z3,z96,z4,z6]),(1,[z0,z219,z2,z8,z4,z6]),(0,[z86,z0,z48,z2,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z394])],[(0,[z25,z29,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z395,z4,z6])],[(1,[z93,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z56,z4,z6])],[(0,[z11,z2,z8,z100,z3,z4,z6]),(0,[z11,z33,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z396,z4,z6]),(0,[z0,z2,z8,z3,z4,z4,z6]),(0,[z0,z2,z8,z148,z91,z4,z6])],[(0,[z0,z2,z397,z8,z3,z4,z6])],[(0,[z0,z2,z8,z398,z3,z4,z6]),(0,[z399,z0,z2,z8,z3,z4,z6])]],
   [[(0,[z33,z170,z2,z8,z3,z4,z6]),(0,[z155,z2,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z400,z4,z6]),(0,[z0,z2,z61,z8,z3,z47,z6]),(1,[z0,z401,z8,z3,z4,z6])],[(0,[z107,z29,z2,z8,z3,z4,z6]),(0,[z160,z0,z2,z8,z3,z4,z6]),(0,[z31,z0,z2,z61,z3,z4,z6])],[(0,[z80,z0,z2,z8,z79,z4,z6]),(0,[z2,z8,z3,z94,z4,z223,z6])],[(0,[z11,z2,z8,z3,z14,z4,z6]),(0,[z107,z0,z8,z73,z3,z4,z6]),(0,[z402,z0,z2,z8,z3,z4,z6]),(0,[z403,z0,z2,z8,z3,z4,z6]),(0,[z0,z8,z3,z94,z4,z254,z6]),(0,[z0,z2,z8,z404,z3,z4,z6]),(0,[z0,z2,z8,z3,z405,z4,z6]),(0,[z0,z2,z8,z3,z4,z406,z6])],[(0,[z0,z128,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z407,z6]),(0,[z0,z408,z2,z8,z3,z4,z6]),(0,[z0,z409,z2,z8,z3,z4,z6])],[(0,[z2,z110,z8,z79,z3,z4,z6]),(0,[z20,z2,z8,z3,z4,z254,z6]),(0,[z0,z2,z8,z410,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z411,z6]),(1,[z2,z8,z3,z4,z6,z92])],[(0,[z170,z2,z8,z75,z3,z4,z6]),(0,[z2,z8,z3,z14,z4,z206,z6]),(1,[z54,z0,z2,z8,z4,z6])],[(0,[z412,z0,z2,z8,z3,z4,z6]),(0,[z413,z0,z2,z8,z3,z4,z6]),(0,[z2,z8,z26,z302,z3,z4,z6])],[(0,[z11,z2,z8,z79,z3,z4,z6]),(0,[z0,z2,z8,z3,z253,z4,z6]),(1,[z414,z2,z8,z3,z4,z6])],[(0,[z29,z2,z8,z3,z4,z32,z6]),(0,[z0,z2,z8,z3,z415,z4,z6]),(0,[z0,z416,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z91,z3,z4,z6]),(0,[z18,z0,z2,z8,z3,z4,z6])],[(0,[z49,z0,z87,z8,z3,z4,z6]),(0,[z0,z2,z8,z417,z3,z4,z6])],[(0,[z0,z21,z8,z303,z3,z4,z6]),(0,[z141,z0,z2,z8,z4,z6,z169])],[(0,[z93,z0,z2,z8,z3,z4,z6])],[(0,[z0,z48,z8,z3,z4,z6,z76]),(0,[z0,z418,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z419]),(0,[z0,z2,z8,z100,z3,z192,z4])],[(0,[z0,z2,z8,z14,z4,z218,z6]),(0,[z0,z2,z8,z3,z4,z420,z6]),(0,[z421,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z422,z8,z3,z4,z6]),(0,[z0,z2,z8,z423,z3,z4,z6]),(0,[z39,z44,z2,z8,z3,z4,z6])],[(1,[z52,z20,z2,z8,z4,z6]),(0,[z0,z157,z2,z8,z3,z4,z6]),(0,[z108,z0,z2,z8,z3,z6,z76])]],
   [[(0,[z39,z0,z2,z8,z91,z3,z6])],[(0,[z2,z8,z424,z75,z3,z4,z6]),(0,[z0,z24,z2,z8,z4,z22,z6]),(0,[z141,z0,z2,z8,z148,z4,z6])],[(0,[z29,z2,z8,z3,z94,z4,z6]),(0,[z20,z20,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z3,z4,z6,z103]),(1,[z20,z2,z8,z4,z203,z6]),(0,[z0,z2,z324,z8,z3,z4,z6]),(0,[z2,z8,z75,z3,z4,z22,z6]),(0,[z425,z0,z2,z8,z3,z4,z6]),(0,[z275,z0,z2,z8,z3,z4,z6]),(0,[z52,z0,z2,z8,z163,z4,z6])],[(1,[z0,z2,z8,z296,z4,z6]),(0,[z20,z2,z8,z426,z3,z4,z6]),(0,[z101,z2,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z357]),(0,[z427,z0,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z428]),(0,[z0,z2,z8,z3,z4,z6,z429]),(0,[z0,z2,z21,z8,z4,z203,z6]),(0,[z0,z2,z8,z3,z430,z4,z6])],[(0,[z52,z20,z0,z2,z8,z4,z6]),(0,[z31,z0,z2,z163,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z384]),(1,[z431,z0,z2,z3,z4,z6])],[(0,[z2,z8,z345,z73,z3,z4,z6])],[(0,[z432,z11,z2,z8,z3,z4,z6]),(0,[z170,z2,z8,z3,z14,z4,z6]),(1,[z433,z0,z2,z8,z4,z6]),(0,[z0,z2,z8,z434,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z435,z6])],[(0,[z86,z11,z2,z8,z3,z4,z6]),(0,[z0,z2,z436,z8,z3,z4,z6]),(0,[z86,z20,z2,z8,z3,z4,z6]),(0,[z2,z8,z75,z3,z4,z5,z6]),(0,[z0,z2,z8,z437,z3,z4,z6]),(0,[z438,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z100,z4,z22,z6]),(0,[z0,z8,z3,z4,z6,z439,z169])],[(0,[z0,z2,z61,z8,z3,z4,z6]),(1,[z0,z270,z8,z3,z4,z6])],[(0,[z0,z2,z8,z424,z3,z4,z6]),(0,[z0,z2,z440,z8,z3,z4,z6]),(1,[z0,z2,z8,z4,z123,z6])],[(0,[z11,z2,z8,z148,z3,z4,z6]),(0,[z2,z8,z75,z3,z4,z34,z6]),(0,[z0,z2,z8,z441,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z442,z6]),(0,[z49,z0,z2,z8,z3,z4,z76])],[(0,[z2,z8,z75,z3,z4,z283,z6]),(0,[z160,z2,z8,z3,z4,z34,z6]),(0,[z443,z0,z2,z8,z3,z4,z6]),(1,[z0,z236,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z444,z4,z6]),(0,[z39,z0,z2,z8,z83,z4,z6])],[(0,[z0,z376,z2,z8,z3,z4,z6]),(0,[z153,z0,z8,z3,z4,z12,z6]),(0,[z445,z0,z2,z8,z3,z4,z6])],[(0,[z49,z11,z0,z8,z3,z4,z6]),(0,[z414,z0,z2,z8,z3,z4,z6])],[(0,[z33,z20,z2,z8,z3,z4,z6]),(0,[z446,z0,z2,z8,z3,z4,z6])]],
   [[(0,[z0,z2,z8,z3,z447,z4,z6]),(0,[z0,z2,z448,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z393,z6])],[(0,[z11,z2,z8,z3,z82,z4,z6]),(0,[z0,z2,z8,z3,z4,z295,z6]),(0,[z49,z0,z162,z8,z3,z4,z6]),(0,[z0,z2,z8,z449,z3,z4,z6]),(0,[z210,z0,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z450]),(0,[z0,z2,z8,z3,z4,z451,z6])],[(0,[z58,z170,z2,z8,z3,z4,z6]),(0,[z69,z0,z2,z8,z3,z4,z6]),(0,[z39,z31,z0,z2,z8,z3,z6])],[(0,[z452,z0,z2,z8,z73,z3,z6]),(0,[z0,z2,z61,z3,z96,z4,z6]),(1,[z0,z2,z8,z3,z4,z453])],[(0,[z454,z0,z2,z8,z3,z4,z6]),(0,[z250,z2,z8,z3,z96,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z455])],[(0,[z2,z8,z75,z3,z14,z4,z6]),(0,[z0,z2,z8,z456,z3,z4,z6]),(0,[z0,z2,z3,z96,z4,z5,z6])],[(1,[z20,z2,z8,z253,z4,z6])],[(0,[z86,z29,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z288,z14,z4,z6])],[(0,[z141,z11,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z3,z4,z32,z6]),(0,[z141,z20,z2,z8,z3,z4,z6]),(1,[z51,z2,z8,z3,z4,z6]),(0,[z350,z0,z2,z8,z3,z4,z6])],[(0,[z52,z2,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z142,z3,z4,z6]),(0,[z0,z2,z8,z457,z3,z4,z6])],[(0,[z0,z29,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z458,z4,z6]),(0,[z459,z0,z2,z8,z3,z4,z6]),(0,[z0,z460,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z169]),(0,[z0,z2,z8,z3,z83,z4,z6])],[(0,[z11,z2,z162,z8,z3,z4,z6]),(0,[z160,z2,z8,z79,z3,z4,z6]),(0,[z0,z87,z2,z143,z8,z3,z4])],[(0,[z0,z2,z461,z8,z3,z4,z6])],[(0,[z0,z2,z8,z152,z3,z4,z6]),(0,[z0,z2,z8,z3,z462,z4,z6])]],
   [[(0,[z107,z0,z77,z8,z3,z4,z6]),(1,[z2,z8,z3,z68,z4,z6]),(0,[z2,z8,z3,z68,z82,z4,z6])],[(0,[z11,z2,z8,z3,z4,z47,z6]),(0,[z29,z2,z8,z3,z192,z4,z6]),(0,[z0,z2,z8,z3,z463,z4,z6]),(0,[z31,z0,z2,z8,z3,z47,z6]),(0,[z464,z0,z2,z8,z3,z4,z6]),(0,[z0,z44,z2,z8,z3,z4,z6])],[(0,[z2,z110,z8,z75,z3,z4,z6])],[(0,[z20,z2,z8,z3,z94,z4,z6]),(0,[z141,z0,z24,z2,z8,z4,z6]),(0,[z0,z2,z8,z91,z3,z47,z6])],[(0,[z11,z2,z2,z8,z3,z4,z6]),(0,[z465,z0,z2,z8,z3,z4,z6]),(1,[z0,z207,z8,z3,z4,z6]),(0,[z0,z2,z8,z466,z3,z4,z6])],[(0,[z467,z0,z2,z8,z3,z4,z6]),(0,[z13,z160,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z468,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z203,z6])],[(0,[z11,z2,z8,z3,z4,z373,z6]),(0,[z11,z2,z8,z3,z55,z4,z6]),(0,[z0,z28,z2,z3,z4,z6,z76])],[(0,[z0,z2,z469,z8,z3,z4,z6]),(0,[z470,z0,z2,z8,z3,z4,z6])],[(1,[z158,z2,z8,z3,z4,z6]),(1,[z459,z2,z8,z3,z4,z6])],[(0,[z11,z24,z2,z8,z3,z4,z6]),(1,[z0,z48,z162,z3,z4,z6]),(0,[z0,z157,z2,z8,z3,z47,z6])],[(0,[z2,z21,z8,z75,z3,z4,z6]),(0,[z153,z0,z2,z8,z3,z47,z6]),(0,[z0,z2,z8,z3,z4,z453,z22]),(0,[z471,z0,z2,z8,z3,z4,z6])],[(1,[z11,z8,z73,z3,z4,z6]),(0,[z39,z11,z2,z8,z3,z4,z6]),(0,[z29,z2,z8,z26,z3,z4,z6]),(0,[z141,z29,z2,z8,z3,z4,z6]),(0,[z39,z20,z2,z8,z3,z4,z6]),(0,[z261,z0,z2,z8,z3,z4,z6]),(0,[z49,z153,z0,z8,z3,z4,z6]),(0,[z0,z2,z8,z472,z3,z4,z6])],[(1,[z0,z8,z354,z3,z4,z6]),(0,[z0,z2,z8,z473,z3,z4,z6])],[(0,[z42,z11,z2,z8,z3,z4,z6]),(0,[z29,z2,z8,z3,z4,z206,z6]),(0,[z42,z20,z2,z8,z3,z4,z6]),(0,[z474,z0,z2,z8,z3,z4,z6]),(0,[z0,z475,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z4,z203,z6,z169])],[(0,[z0,z2,z476,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z477,z4,z6]),(0,[z31,z52,z0,z2,z3,z4,z6]),(0,[z0,z2,z8,z3,z478,z4,z6]),(0,[z0,z2,z479,z8,z3,z4,z6])],[(0,[z29,z2,z8,z3,z480,z4,z6]),(0,[z33,z0,z2,z110,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z481,z6]),(0,[z0,z1,z8,z73,z3,z4,z6])]],
   [[(0,[z0,z2,z8,z3,z4,z482,z6]),(0,[z0,z219,z2,z8,z73,z4,z6])],[(0,[z11,z2,z8,z3,z4,z12,z6]),(0,[z0,z24,z8,z3,z94,z4,z6]),(0,[z39,z153,z0,z2,z8,z3,z6])],[(0,[z2,z162,z8,z75,z3,z4,z6]),(0,[z0,z483,z2,z8,z3,z4,z6])],[(0,[z101,z0,z2,z8,z75,z4,z6]),(0,[z0,z484,z2,z8,z3,z4,z6]),(0,[z485,z0,z2,z8,z3,z4,z6]),(1,[z2,z8,z3,z4,z6,z114])],[(0,[z486,z0,z2,z8,z3,z4,z6]),(1,[z108,z0,z2,z8,z3,z6])],[],[(0,[z0,z2,z8,z3,z4,z487,z6]),(0,[z101,z0,z2,z8,z253,z4,z6]),(0,[z2,z8,z437,z75,z3,z4,z6])],[(1,[z0,z2,z8,z3,z4,z6]),(1,[z0,z2,z8,z288,z4,z6]),(0,[z0,z401,z2,z8,z3,z4,z6]),(1,[z40,z2,z8,z3,z4,z6])],[(0,[z0,z2,z488,z8,z3,z4,z6]),(0,[z153,z11,z0,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z489,z4,z6])],[],[(0,[z160,z0,z2,z8,z3,z4,z105]),(0,[z433,z0,z2,z8,z3,z4,z6]),(0,[z490,z2,z8,z26,z3,z4,z6]),(0,[z0,z2,z8,z491,z3,z4,z6]),(0,[z31,z0,z2,z8,z3,z4,z6])],[],[(0,[z39,z29,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z248,z76])],[(0,[z29,z87,z2,z8,z3,z4,z6]),(0,[z492,z0,z2,z8,z3,z4,z6]),(0,[z0,z493,z2,z8,z3,z4,z6])],[(0,[z42,z29,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z494,z3,z4,z6]),(0,[z0,z2,z21,z8,z53,z4,z6]),(0,[z0,z2,z8,z3,z4,z495,z6])]],
   [[(1,[z106,z2,z8,z3,z4,z6]),(0,[z31,z0,z2,z3,z4,z5,z6])],[(0,[z50,z29,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z242,z73,z3,z4]),(0,[z0,z2,z8,z3,z4,z254,z6]),(0,[z496,z0,z2,z8,z3,z4,z6])],[(0,[z20,z25,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z3,z192,z4,z6]),(0,[z0,z497,z2,z8,z3,z4,z6])],[(0,[z0,z2,z498,z8,z3,z4,z6]),(0,[z153,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z499,z4,z6]),(0,[z500,z0,z2,z8,z3,z4,z6])],[(0,[z58,z29,z2,z8,z3,z4,z6]),(0,[z160,z46,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z501,z4,z6]),(1,[z269,z2,z8,z3,z4,z6]),(0,[z502,z0,z2,z8,z3,z4,z6]),(0,[z54,z0,z2,z8,z4,z6,z103])],[(0,[z11,z2,z8,z3,z253,z4,z6]),(0,[z2,z8,z75,z3,z4,z47,z6]),(0,[z0,z2,z8,z3,z503,z4,z6])],[(0,[z11,z2,z8,z91,z3,z4,z6]),(1,[z118,z2,z8,z3,z4,z6]),(0,[z0,z2,z504,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z505,z6]),(0,[z0,z2,z8,z3,z4,z6,z9])],[(0,[z0,z2,z8,z3,z4,z6,z506]),(0,[z0,z2,z8,z3,z4,z130,z6])],[(0,[z0,z2,z8,z3,z507,z4,z6]),(0,[z0,z2,z8,z3,z4,z508,z6]),(0,[z0,z24,z2,z8,z26,z4,z6]),(0,[z40,z0,z2,z8,z3,z4,z6])],[(0,[z509,z0,z2,z8,z3,z4,z6]),(0,[z2,z8,z75,z75,z3,z4,z6]),(0,[z2,z8,z75,z3,z4,z6,z271])],[(0,[z11,z58,z2,z8,z3,z4,z6]),(0,[z29,z2,z8,z3,z4,z6,z76]),(0,[z160,z2,z8,z75,z3,z4,z6]),(0,[z0,z157,z2,z61,z8,z3,z6])],[(0,[z176,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z163,z3,z53,z4,z6])],[(0,[z11,z157,z2,z8,z3,z4,z6]),(1,[z49,z11,z8,z3,z4,z6]),(0,[z20,z2,z8,z26,z3,z4,z6]),(0,[z13,z0,z2,z8,z3,z4,z34])],[(0,[z0,z2,z510,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z511,z6]),(1,[z0,z2,z8,z3,z6,z357]),(0,[z0,z2,z8,z512,z3,z4,z6]),(0,[z0,z2,z8,z513,z3,z4,z6])],[(0,[z0,z2,z8,z382,z3,z4,z6]),(0,[z20,z2,z8,z3,z4,z206,z6]),(0,[z0,z2,z8,z3,z4,z514,z6]),(0,[z2,z162,z317,z8,z3,z4,z6]),(0,[z52,z0,z2,z3,z53,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z103])],[(0,[z178,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z426,z3,z4,z6]),(0,[z0,z515,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z516])]],
   [[(0,[z20,z2,z8,z3,z4,z517,z6]),(0,[z0,z2,z8,z3,z4,z6,z518])],[(0,[z2,z8,z75,z3,z96,z4,z6]),(0,[z0,z2,z8,z26,z3,z185,z6])],[(0,[z0,z2,z8,z3,z519,z4,z6]),(0,[z0,z520,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z6,z521,z103]),(0,[z0,z2,z8,z3,z4,z6,z439])],[(0,[z0,z2,z8,z522,z3,z4,z6])],[(0,[z0,z2,z8,z3,z523,z4,z6]),(0,[z2,z8,z75,z100,z3,z4,z6]),(1,[z46,z2,z8,z3,z14,z6]),(0,[z0,z2,z8,z3,z4,z6,z181]),(0,[z141,z0,z2,z8,z100,z4,z6])],[(0,[z66,z0,z2,z8,z3,z4,z6]),(0,[z87,z2,z8,z75,z3,z4,z6]),(0,[z2,z8,z75,z3,z4,z12,z6]),(0,[z0,z2,z8,z3,z4,z524,z6]),(0,[z0,z2,z8,z3,z47,z6,z36])],[(0,[z11,z2,z61,z8,z3,z4,z6])],[(0,[z0,z525,z2,z8,z3,z4,z6])],[(1,[z11,z77,z8,z3,z4,z6]),(0,[z0,z110,z8,z354,z3,z4,z6]),(0,[z39,z0,z2,z8,z3,z4,z47])],[(0,[z74,z0,z2,z8,z3,z4,z6]),(0,[z46,z29,z2,z8,z3,z4,z6]),(0,[z526,z0,z2,z8,z3,z4,z6]),(0,[z0,z87,z2,z8,z3,z4,z76])],[(0,[z0,z25,z2,z21,z8,z4,z6]),(1,[z153,z0,z8,z3,z254,z6]),(1,[z0,z2,z8,z227,z4,z6])],[(0,[z527,z0,z2,z8,z3,z4,z6]),(0,[z33,z2,z8,z3,z4,z206,z6]),(0,[z0,z2,z8,z146,z3,z4,z6]),(1,[z13,z2,z8,z3,z4,z105])],[(1,[z170,z2,z110,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z528,z6]),(0,[z49,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z529,z4,z6])],[(0,[z0,z2,z530,z8,z3,z4,z6]),(0,[z0,z2,z531,z8,z3,z4,z6]),(0,[z0,z2,z8,z532,z3,z4,z6]),(0,[z0,z2,z8,z533,z3,z4,z6])],[(0,[z20,z87,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z4,z6,z9,z103])],[(1,[z301,z0,z8,z3,z4,z6]),(0,[z141,z0,z2,z8,z3,z4,z169])]],
   [[(0,[z0,z2,z8,z3,z4,z6,z534]),(0,[z0,z535,z2,z8,z4,z6,z76]),(0,[z0,z2,z8,z3,z53,z4,z6]),(0,[z536,z0,z2,z8,z3,z4,z6]),(1,[z2,z8,z3,z4,z191,z6])],[],[(0,[z433,z0,z2,z8,z4,z6,z105])],[(0,[z101,z0,z2,z8,z4,z203,z6])],[(0,[z0,z2,z8,z3,z4,z537,z6]),(0,[z249,z0,z2,z8,z3,z4,z6]),(1,[z2,z8,z193,z3,z4,z6]),(0,[z0,z2,z538,z8,z3,z4,z6])],[(1,[z80,z0,z2,z8,z4,z6]),(1,[z0,z2,z341,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z539,z6])],[(0,[z0,z2,z8,z179,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z32,z6]),(0,[z0,z2,z8,z4,z6,z366,z36])],[(0,[z13,z2,z110,z8,z3,z4,z6]),(0,[z20,z2,z540,z8,z3,z4,z6]),(1,[z0,z2,z3,z4,z6,z342])],[(0,[z0,z2,z8,z541,z3,z4,z6]),(0,[z0,z2,z8,z542,z3,z4,z6]),(1,[z2,z8,z3,z4,z6,z202]),(0,[z2,z8,z3,z4,z6,z202,z103])],[(0,[z11,z29,z2,z8,z3,z4,z6]),(0,[z11,z2,z8,z3,z4,z6,z169]),(0,[z0,z2,z8,z3,z4,z6,z35])],[(0,[z0,z8,z3,z4,z336,z206,z6]),(0,[z153,z0,z8,z3,z4,z254,z6]),(1,[z385,z2,z8,z3,z4,z6])],[(0,[z11,z0,z8,z73,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z543,z6]),(0,[z0,z2,z8,z544,z3,z4,z6]),(0,[z20,z2,z8,z3,z4,z6,z76]),(0,[z301,z0,z8,z3,z4,z206,z6]),(0,[z0,z401,z8,z3,z4,z6,z103]),(0,[z39,z0,z2,z8,z100,z3,z4])],[(0,[z20,z160,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z545,z4,z6]),(0,[z0,z2,z8,z546,z3,z4,z6])],[(1,[z0,z2,z8,z4,z6,z125])],[(0,[z157,z2,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z547,z6])],[(0,[z0,z2,z8,z3,z94,z4,z6]),(0,[z0,z2,z548,z8,z3,z4,z6]),(0,[z350,z2,z8,z3,z4,z22,z6]),(1,[z0,z8,z3,z4,z6,z439]),(1,[z0,z2,z3,z4,z6,z126])]],
   [[(0,[z549,z0,z2,z8,z3,z4,z6]),(0,[z24,z29,z2,z8,z3,z4,z6]),(1,[z0,z2,z3,z4,z6,z353]),(0,[z86,z0,z2,z8,z3,z4,z5]),(0,[z39,z0,z2,z8,z3,z6,z36])],[(0,[z0,z2,z550,z8,z3,z4,z6]),(0,[z0,z2,z8,z200,z3,z4,z6])],[(0,[z11,z2,z8,z3,z4,z203,z6]),(1,[z33,z2,z79,z3,z4,z6]),(0,[z118,z2,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z551,z4,z6]),(0,[z0,z2,z8,z3,z4,z552,z6]),(0,[z0,z475,z8,z3,z4,z6,z169])],[(1,[z392,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z55,z4,z22,z6]),(0,[z0,z553,z2,z8,z3,z4,z6])],[(0,[z0,z87,z8,z3,z4,z12,z6]),(0,[z0,z2,z8,z3,z554,z4,z6])],[(0,[z0,z2,z8,z3,z192,z47,z6])],[(0,[z0,z278,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z555,z6]),(0,[z0,z556,z2,z8,z3,z4,z6]),(0,[z557,z0,z2,z8,z3,z4,z6])],[],[(0,[z0,z24,z2,z8,z82,z4,z6]),(0,[z214,z0,z2,z8,z3,z4,z6])],[(0,[z2,z8,z75,z3,z82,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z558]),(0,[z0,z2,z8,z3,z4,z559,z6])],[(0,[z0,z2,z560,z8,z3,z4,z6])],[(0,[z52,z0,z2,z8,z4,z203,z6]),(0,[z0,z2,z143,z8,z3,z4,z5])],[(0,[z11,z170,z2,z8,z3,z4,z6]),(0,[z561,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z165,z8,z3,z4,z6])],[(0,[z29,z2,z8,z3,z4,z6,z562]),(0,[z170,z29,z2,z8,z3,z4,z6])],[(0,[z563,z0,z2,z8,z3,z4,z6]),(0,[z564,z0,z2,z8,z3,z4,z6]),(0,[z141,z101,z0,z2,z8,z4,z6]),(0,[z161,z0,z2,z8,z3,z4,z22]),(0,[z0,z2,z565,z8,z3,z4,z6])],[(0,[z58,z2,z8,z3,z4,z206,z6]),(0,[z0,z2,z8,z3,z4,z6,z566]),(0,[z86,z0,z2,z8,z3,z4,z103])]],
   [[(0,[z0,z162,z8,z3,z4,z12,z6]),(0,[z0,z2,z8,z3,z4,z567,z6])],[(1,[z374,z0,z2,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z568,z6]),(0,[z153,z0,z48,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z223,z6]),(0,[z0,z2,z61,z8,z3,z32,z6])],[(0,[z0,z8,z73,z3,z94,z4,z6]),(0,[z0,z207,z2,z8,z3,z4,z6]),(1,[z0,z2,z61,z3,z96,z6])],[(0,[z2,z77,z8,z75,z3,z4,z6]),(1,[z120,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z226]),(0,[z0,z2,z8,z3,z569,z4,z6]),(0,[z86,z234,z2,z8,z3,z4,z6])],[(0,[z11,z2,z488,z8,z3,z4,z6]),(1,[z0,z2,z8,z242,z3,z4])],[(0,[z0,z2,z8,z3,z570,z4,z6]),(0,[z149,z0,z2,z8,z3,z4,z6]),(1,[z0,z8,z3,z4,z6,z35])],[],[(0,[z20,z13,z2,z8,z3,z4,z6]),(0,[z571,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z572,z8,z3,z4,z6]),(0,[z0,z48,z2,z73,z3,z4,z6])],[],[(0,[z101,z29,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z573]),(0,[z0,z2,z8,z3,z574,z4,z6]),(0,[z0,z2,z143,z8,z3,z4,z103])],[(1,[z0,z116,z8,z3,z4,z6])],[(0,[z11,z2,z8,z494,z3,z4,z6])],[(0,[z29,z2,z110,z8,z3,z4,z6]),(0,[z217,z20,z2,z8,z3,z4,z6]),(0,[z2,z8,z75,z3,z55,z4,z6]),(0,[z360,z0,z2,z8,z73,z3,z4]),(0,[z0,z2,z8,z3,z4,z6,z248])],[(0,[z11,z2,z8,z3,z4,z254,z6]),(0,[z0,z25,z2,z8,z3,z4,z6]),(0,[z153,z0,z2,z61,z8,z3,z6]),(0,[z0,z2,z8,z3,z4,z6,z575]),(0,[z0,z2,z8,z3,z192,z4,z6])],[(0,[z29,z2,z8,z73,z3,z4,z6]),(0,[z576,z0,z2,z8,z3,z4,z6])]],
   [[(1,[z2,z8,z75,z3,z4,z6]),(0,[z293,z0,z2,z8,z3,z4,z6]),(0,[z141,z0,z25,z2,z8,z4,z6])],[(0,[z52,z11,z2,z8,z3,z4,z6]),(1,[z0,z2,z8,z148,z22,z6])],[(0,[z0,z2,z8,z3,z4,z6,z577]),(0,[z0,z2,z8,z3,z578,z4,z6]),(0,[z141,z0,z2,z8,z3,z4,z203])],[(0,[z579,z0,z2,z8,z3,z4,z6]),(0,[z31,z2,z8,z75,z3,z4,z6])],[(0,[z29,z2,z143,z8,z3,z4,z6]),(0,[z0,z307,z2,z8,z3,z4,z6])],[(0,[z33,z13,z2,z8,z3,z4,z6]),(0,[z0,z24,z2,z8,z4,z203,z6]),(0,[z0,z2,z8,z3,z4,z580,z6]),(0,[z141,z52,z0,z2,z8,z4,z6]),(0,[z0,z2,z8,z3,z4,z581,z6]),(0,[z0,z2,z8,z3,z4,z6,z582])],[(0,[z0,z2,z583,z8,z3,z4,z6]),(0,[z2,z8,z75,z3,z4,z203,z6]),(0,[z0,z157,z2,z8,z3,z254,z6]),(0,[z584,z0,z2,z8,z3,z4,z6])],[(0,[z0,z2,z127,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z585,z4,z6]),(0,[z153,z0,z2,z8,z3,z254,z6]),(0,[z0,z157,z8,z3,z94,z4,z6])],[(0,[z107,z0,z8,z3,z4,z12,z6]),(0,[z1,z2,z8,z75,z3,z4,z6]),(0,[z51,z2,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z26,z3,z4,z6]),(0,[z0,z2,z8,z284,z3,z4,z6]),(0,[z0,z2,z8,z586,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z521]),(1,[z0,z2,z8,z168,z3,z6]),(1,[z39,z0,z2,z8,z3,z36])],[(1,[z2,z8,z289,z3,z4,z6]),(1,[z0,z165,z8,z3,z4,z6]),(0,[z0,z2,z587,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z206,z6]),(0,[z52,z0,z24,z2,z8,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z588])],[(0,[z11,z11,z2,z8,z3,z4,z6]),(0,[z11,z2,z8,z3,z4,z6,z103]),(0,[z11,z20,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z589,z3,z4,z6]),(0,[z29,z2,z21,z8,z3,z4,z6]),(0,[z251,z20,z2,z8,z3,z4,z6]),(0,[z490,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z590])],[(0,[z0,z2,z8,z3,z480,z4,z6]),(0,[z0,z2,z8,z3,z4,z517,z6]),(0,[z0,z2,z8,z3,z4,z6,z591]),(1,[z0,z2,z8,z4,z102,z6]),(0,[z0,z2,z8,z100,z4,z203,z6])],[],[(0,[z0,z2,z8,z3,z4,z592,z6]),(0,[z0,z2,z61,z8,z3,z96,z6])],[(0,[z11,z2,z8,z3,z519,z4,z6])]],
   [[(0,[z222,z29,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z593,z6]),(0,[z160,z170,z2,z8,z3,z4,z6]),(0,[z2,z8,z75,z3,z396,z4,z6])],[(0,[z52,z29,z2,z8,z3,z4,z6]),(0,[z594,z0,z2,z8,z3,z4,z6]),(0,[z595,z0,z2,z8,z3,z4,z6])],[],[(0,[z0,z2,z8,z3,z4,z596,z6])],[(0,[z0,z2,z8,z597,z3,z4,z6]),(0,[z0,z2,z8,z3,z6,z534,z105]),(1,[z86,z0,z2,z3,z4,z103])],[(0,[z0,z2,z8,z598,z3,z4,z6])],[],[(0,[z599,z29,z2,z8,z3,z4,z6]),(0,[z600,z0,z2,z8,z3,z4,z6]),(0,[z452,z0,z2,z8,z3,z4,z6]),(0,[z601,z0,z2,z8,z3,z4,z6])],[(0,[z13,z0,z2,z8,z3,z4,z6]),(0,[z602,z0,z2,z8,z3,z4,z6])],[(1,[z0,z2,z3,z4,z6,z428]),(1,[z0,z2,z8,z3,z6,z534]),(0,[z0,z87,z2,z8,z3,z4,z6]),(1,[z0,z2,z21,z163,z4,z6]),(0,[z0,z603,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z604,z6])],[(0,[z605,z0,z2,z8,z3,z4,z6]),(0,[z29,z2,z8,z163,z3,z4,z6]),(0,[z2,z8,z75,z3,z253,z4,z6]),(0,[z0,z8,z73,z26,z3,z4,z6]),(1,[z2,z317,z8,z3,z4,z6]),(0,[z0,z2,z8,z606,z3,z4,z6])],[(0,[z11,z2,z8,z3,z53,z4,z6]),(0,[z0,z607,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z608,z6]),(0,[z0,z61,z8,z609,z3,z4,z6]),(0,[z39,z0,z2,z8,z263,z4,z6])],[(0,[z0,z2,z8,z610,z3,z4,z6])],[(1,[z107,z29,z8,z3,z4,z6]),(0,[z0,z2,z8,z302,z3,z4,z6]),(0,[z210,z2,z8,z3,z55,z4,z6]),(0,[z0,z2,z8,z3,z4,z611,z6])]],
   [[(0,[z29,z2,z8,z3,z45,z4,z6]),(0,[z20,z2,z8,z73,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z218,z6]),(0,[z431,z0,z2,z3,z4,z6,z36])],[(0,[z49,z0,z8,z3,z94,z4,z6])],[(0,[z2,z8,z75,z3,z4,z254,z6])],[(0,[z11,z2,z8,z179,z3,z4,z6]),(0,[z11,z2,z8,z3,z4,z32,z6]),(0,[z392,z2,z8,z3,z82,z4,z6]),(0,[z31,z0,z2,z8,z3,z32,z6])],[(1,[z153,z11,z8,z3,z4,z6]),(0,[z0,z612,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z613,z4,z6])],[(0,[z20,z2,z143,z8,z3,z4,z6]),(0,[z48,z2,z8,z75,z3,z4,z6]),(0,[z49,z2,z8,z75,z3,z4,z6]),(1,[z0,z2,z8,z3,z27,z6])],[(0,[z0,z2,z8,z3,z4,z614,z6]),(0,[z52,z0,z2,z8,z53,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z76]),(0,[z0,z2,z8,z615,z3,z4,z6])],[(0,[z0,z616,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z617,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z618]),(0,[z0,z1,z2,z73,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z619,z6]),(0,[z0,z2,z8,z3,z4,z195,z6])],[(1,[z0,z8,z3,z4,z6,z591]),(0,[z118,z24,z2,z8,z3,z4,z6]),(0,[z31,z0,z157,z2,z8,z3,z6]),(0,[z0,z2,z8,z620,z3,z4,z6])],[(0,[z0,z2,z8,z148,z4,z203,z6])],[(0,[z0,z599,z2,z8,z3,z4,z6]),(0,[z0,z48,z87,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z621,z4,z6]),(0,[z622,z0,z2,z8,z3,z4,z6]),(0,[z131,z2,z8,z3,z4,z6,z169]),(0,[z0,z2,z8,z3,z4,z6,z623])],[(0,[z11,z2,z8,z3,z94,z4,z6]),(0,[z29,z2,z77,z8,z3,z4,z6]),(0,[z29,z2,z78,z8,z3,z4,z6]),(0,[z20,z2,z21,z8,z3,z4,z6]),(0,[z20,z0,z2,z21,z8,z4,z6]),(0,[z0,z2,z8,z624,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z625]),(0,[z0,z626,z2,z8,z3,z4,z6]),(0,[z0,z25,z2,z8,z91,z4,z6]),(0,[z627,z0,z2,z8,z3,z4,z6]),(0,[z86,z332,z2,z8,z3,z4,z6])],[(0,[z13,z2,z8,z3,z4,z6,z105]),(1,[z2,z8,z345,z3,z4,z6]),(0,[z0,z24,z8,z73,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z628,z6]),(0,[z0,z629,z2,z8,z3,z4,z6])]],
   [[(0,[z33,z0,z2,z3,z4,z5,z6]),(0,[z0,z332,z2,z8,z3,z4,z6])],[(0,[z313,z11,z2,z8,z3,z4,z6]),(0,[z29,z2,z8,z3,z4,z90,z6]),(0,[z0,z630,z2,z8,z3,z4,z6]),(0,[z86,z0,z2,z163,z3,z4,z6])],[],[(0,[z266,z0,z2,z8,z3,z4,z6]),(0,[z256,z0,z8,z3,z4,z6,z105]),(0,[z2,z21,z8,z200,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z631])],[(0,[z368,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z6]),(1,[z2,z8,z3,z267,z4,z6])],[(0,[z0,z2,z8,z3,z632,z4,z6])],[(0,[z0,z633,z2,z8,z3,z4,z6])],[(0,[z86,z0,z270,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z366])],[(0,[z0,z634,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z635]),(1,[z275,z2,z8,z3,z4,z6]),(1,[z490,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z636,z6]),(0,[z86,z0,z2,z143,z3,z4,z6]),(0,[z39,z0,z2,z8,z148,z3,z6]),(0,[z0,z2,z8,z3,z192,z4,z36])],[(0,[z0,z8,z73,z3,z4,z6,z76]),(0,[z637,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z638])],[(0,[z0,z2,z639,z8,z3,z4,z6])],[(0,[z20,z2,z8,z163,z3,z4,z6]),(0,[z153,z0,z24,z8,z3,z4,z6]),(0,[z0,z2,z8,z640,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z342,z169])],[(0,[z107,z0,z2,z8,z3,z4,z6]),(0,[z333,z20,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z641,z4,z6]),(0,[z170,z0,z2,z110,z3,z4,z6]),(0,[z31,z0,z2,z8,z3,z96,z6]),(0,[z0,z2,z8,z609,z3,z4,z6])]],
   [[(0,[z2,z8,z75,z3,z4,z6,z169]),(0,[z0,z2,z3,z4,z6,z428,z105]),(0,[z0,z2,z8,z3,z4,z642,z6]),(0,[z0,z48,z2,z162,z3,z4,z6]),(0,[z385,z0,z2,z8,z3,z4,z6])],[(0,[z160,z29,z2,z8,z3,z4,z6]),(0,[z20,z48,z2,z8,z3,z4,z6]),(0,[z2,z8,z75,z3,z53,z4,z6]),(0,[z0,z2,z8,z3,z4,z643,z6])],[(0,[z0,z2,z644,z8,z3,z4,z6]),(0,[z0,z645,z2,z8,z3,z4,z6]),(0,[z0,z535,z2,z8,z3,z4,z6])],[(0,[z0,z48,z162,z8,z3,z4,z6]),(0,[z0,z2,z21,z163,z3,z4,z6])],[(0,[z33,z0,z2,z79,z3,z4,z6]),(0,[z52,z20,z2,z8,z3,z4,z6]),(0,[z646,z0,z2,z8,z3,z4,z6]),(0,[z141,z0,z2,z21,z8,z4,z6])],[(0,[z0,z2,z647,z8,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z353,z76]),(1,[z0,z8,z3,z4,z195,z6])],[(0,[z0,z2,z8,z3,z648,z4,z6])],[(0,[z29,z2,z8,z3,z4,z6,z36]),(0,[z2,z8,z75,z3,z4,z32,z6]),(1,[z2,z8,z3,z4,z328,z6])],[],[(0,[z0,z2,z8,z3,z649,z4,z6])],[(0,[z650,z0,z2,z8,z3,z4,z6])],[(0,[z11,z25,z2,z8,z3,z4,z6]),(0,[z11,z2,z8,z3,z192,z4,z6]),(0,[z11,z0,z77,z8,z3,z4,z6]),(0,[z651,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z652,z6])],[(0,[z20,z0,z2,z8,z91,z4,z6]),(0,[z0,z2,z653,z8,z3,z4,z6]),(0,[z654,z0,z2,z8,z3,z4,z6])],[(0,[z20,z2,z77,z8,z3,z4,z6]),(0,[z0,z2,z8,z296,z3,z4,z6]),(0,[z20,z2,z8,z3,z3,z4,z6]),(0,[z2,z8,z26,z75,z3,z4,z6]),(0,[z177,z0,z2,z3,z4,z6,z105]),(0,[z0,z2,z8,z3,z4,z655,z6])],[],[(0,[z11,z2,z8,z3,z4,z6,z577]),(0,[z0,z2,z8,z656,z3,z4,z6]),(0,[z153,z2,z8,z75,z3,z4,z6]),(0,[z657,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z658,z6])]],
   [[(0,[z0,z2,z8,z3,z4,z659,z6]),(0,[z2,z8,z75,z3,z94,z4,z6]),(0,[z0,z2,z8,z3,z268,z4,z6]),(0,[z0,z660,z2,z8,z3,z4,z6])],[(0,[z29,z2,z8,z3,z4,z22,z6])],[(1,[z0,z2,z8,z3,z6,z521])],[],[(0,[z29,z2,z8,z3,z4,z6,z105]),(0,[z2,z110,z8,z3,z4,z206,z6]),(1,[z0,z535,z2,z8,z4,z6]),(0,[z0,z661,z2,z8,z3,z4,z6])],[(0,[z11,z2,z8,z26,z3,z4,z6])],[(0,[z49,z0,z24,z8,z3,z4,z6]),(0,[z0,z2,z8,z257,z3,z4,z6]),(0,[z0,z2,z3,z96,z4,z32,z6]),(0,[z0,z2,z8,z3,z662,z4,z6])],[(0,[z11,z2,z8,z3,z4,z206,z6]),(0,[z0,z2,z8,z3,z4,z663,z6]),(0,[z0,z664,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z665]),(1,[z2,z8,z3,z56,z4,z6])],[(0,[z0,z2,z8,z3,z666,z4,z6]),(0,[z0,z2,z8,z168,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6,z667]),(0,[z0,z2,z8,z3,z4,z6,z668]),(0,[z459,z2,z61,z8,z3,z4,z6])],[(0,[z29,z2,z8,z3,z4,z34,z6]),(0,[z0,z2,z8,z3,z4,z6,z562]),(0,[z2,z8,z259,z75,z3,z4,z6]),(0,[z86,z52,z0,z2,z3,z4,z6]),(0,[z0,z8,z3,z4,z6,z43,z103])],[(0,[z58,z0,z2,z8,z3,z14,z6]),(0,[z0,z669,z2,z8,z3,z4,z6])],[(0,[z0,z670,z2,z8,z3,z4,z6]),(0,[z164,z0,z2,z8,z3,z4,z6]),(1,[z0,z8,z609,z3,z4,z6]),(0,[z0,z2,z8,z91,z55,z4,z6]),(0,[z0,z2,z8,z91,z4,z6,z169])],[(0,[z0,z2,z8,z671,z3,z4,z6]),(1,[z452,z0,z2,z8,z3,z6]),(0,[z0,z2,z8,z3,z672,z4,z6]),(1,[z0,z87,z8,z3,z4,z12]),(0,[z0,z673,z2,z8,z3,z4,z6]),(1,[z0,z2,z3,z4,z130,z6])],[(0,[z29,z2,z8,z289,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z674,z6]),(0,[z0,z2,z8,z675,z3,z4,z6])],[(0,[z178,z24,z2,z8,z3,z4,z6])]],
   [[(0,[z20,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z676,z3,z4,z6])],[(0,[z20,z2,z110,z8,z3,z4,z6])],[(0,[z86,z33,z0,z2,z3,z4,z6]),(0,[z20,z101,z2,z8,z3,z4,z6]),(0,[z13,z0,z2,z8,z3,z4,z105])],[(0,[z465,z11,z2,z8,z3,z4,z6]),(1,[z0,z475,z8,z3,z4,z6])],[(0,[z187,z29,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z677,z3,z4,z6]),(0,[z0,z2,z8,z678,z3,z4,z6]),(0,[z86,z49,z0,z2,z8,z3,z4])],[(0,[z432,z0,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z679]),(0,[z0,z2,z8,z680,z3,z4,z6])],[(0,[z0,z2,z540,z8,z3,z4,z6]),(0,[z2,z143,z8,z75,z3,z4,z6]),(0,[z2,z8,z3,z14,z4,z34,z6]),(0,[z0,z25,z2,z8,z4,z22,z6]),(0,[z86,z0,z2,z8,z3,z4,z6])],[(0,[z11,z87,z2,z8,z3,z4,z6]),(0,[z0,z681,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z100,z3,z4,z169]),(0,[z414,z2,z8,z3,z4,z203,z6])],[(0,[z20,z2,z8,z3,z4,z6,z36])],[(0,[z0,z2,z682,z8,z3,z4,z6]),(0,[z49,z0,z8,z3,z4,z6,z76]),(1,[z249,z2,z8,z3,z4,z6])],[(0,[z0,z2,z683,z8,z3,z4,z6]),(0,[z0,z25,z2,z8,z26,z4,z6]),(0,[z0,z236,z8,z3,z4,z22,z6]),(0,[z0,z2,z8,z3,z684,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z92])],[(0,[z0,z2,z8,z3,z4,z6,z685]),(0,[z0,z686,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z138,z4,z6]),(0,[z58,z13,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z687,z6]),(0,[z0,z8,z3,z4,z6,z591,z105]),(0,[z0,z2,z8,z73,z3,z4,z6])],[(0,[z0,z2,z8,z688,z3,z4,z6]),(0,[z33,z0,z2,z8,z3,z4,z6]),(1,[z144,z2,z8,z3,z4,z6]),(0,[z431,z0,z2,z8,z3,z4,z6])],[],[(0,[z2,z8,z75,z3,z192,z4,z6]),(0,[z0,z25,z2,z341,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z43])]],
   [[(0,[z20,z2,z8,z3,z4,z6,z260]),(0,[z46,z0,z2,z8,z3,z14,z6]),(0,[z0,z1,z2,z162,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z689]),(0,[z0,z28,z2,z8,z3,z4,z6]),(1,[z2,z8,z3,z4,z6,z384])],[(0,[z0,z690,z2,z8,z3,z4,z6]),(0,[z20,z1,z2,z8,z3,z4,z6]),(0,[z600,z2,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z6,z691]),(0,[z0,z2,z143,z8,z3,z4,z6]),(0,[z0,z2,z692,z8,z3,z4,z6])],[(0,[z20,z2,z8,z3,z4,z22,z6]),(0,[z2,z8,z75,z3,z4,z6,z103]),(0,[z2,z8,z75,z3,z4,z514,z6]),(0,[z13,z2,z8,z75,z3,z4,z6]),(0,[z86,z0,z2,z3,z96,z4,z6]),(1,[z57,z0,z2,z8,z3,z6]),(0,[z0,z2,z8,z3,z4,z453,z6])],[(0,[z0,z2,z8,z693,z3,z4,z6]),(0,[z0,z2,z694,z8,z3,z4,z6])],[(0,[z11,z2,z8,z3,z4,z6,z76]),(0,[z153,z0,z8,z26,z3,z4,z6])],[(0,[z11,z160,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z3,z4,z6,z105]),(1,[z101,z2,z8,z75,z4,z6]),(0,[z2,z61,z8,z193,z3,z4,z6])],[(1,[z11,z2,z8,z3,z4,z6]),(0,[z0,z695,z2,z8,z3,z4,z6]),(0,[z0,z696,z2,z8,z3,z4,z6])],[(0,[z0,z697,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z12,z6,z226]),(0,[z0,z2,z8,z3,z698,z4,z6]),(0,[z0,z2,z143,z3,z4,z5,z6]),(0,[z0,z2,z8,z55,z4,z203,z6])],[(0,[z0,z2,z8,z3,z4,z699,z6]),(0,[z58,z0,z2,z8,z3,z47,z6]),(1,[z376,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z700,z4,z6]),(0,[z0,z2,z21,z8,z3,z4,z6]),(0,[z0,z701,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z96,z4,z123,z6]),(0,[z141,z0,z2,z8,z3,z4,z6])],[(0,[z702,z0,z2,z8,z3,z4,z6]),(0,[z412,z20,z2,z8,z3,z4,z6])],[(0,[z0,z2,z703,z8,z3,z4,z6])],[(0,[z20,z2,z8,z3,z4,z34,z6]),(0,[z2,z8,z75,z3,z4,z206,z6]),(0,[z0,z2,z8,z227,z3,z4,z6])],[(0,[z704,z0,z2,z8,z3,z4,z6]),(0,[z160,z2,z8,z3,z4,z206,z6]),(0,[z0,z8,z26,z3,z82,z4,z6]),(1,[z2,z8,z3,z4,z393,z6])],[(0,[z107,z0,z48,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z705,z4,z6]),(0,[z374,z0,z2,z8,z3,z4,z6]),(1,[z0,z2,z8,z100,z4,z203])],[(0,[z144,z2,z8,z73,z3,z4,z6]),(0,[z2,z8,z3,z4,z191,z22,z6])],[(1,[z141,z20,z2,z8,z4,z6]),(0,[z0,z2,z8,z706,z3,z4,z6]),(0,[z31,z0,z2,z3,z4,z32,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z8,z354,z3,z4,z6]),(0,[z0,z2,z8,z707,z4,z6]),(0,[z0,z708,z8,z3,z4,z6]),(0,[z709,z2,z8,z3,z4,z6]),(0,[z86,z332,z2,z3,z4,z103]),(0,[z2,z8,z710,z3,z4,z6]),(0,[z374,z0,z475,z3,z4,z6]),(0,[z374,z0,z2,z3,z6,z159])],[(0,[z711,z2,z8,z3,z4,z6]),(0,[z0,z8,z712,z3,z4,z6]),(0,[z0,z2,z8,z3,z713,z6]),(0,[z714,z0,z8,z3,z4,z6]),(0,[z0,z8,z3,z4,z6,z715]),(0,[z0,z2,z8,z4,z716,z6]),(0,[z717,z2,z8,z3,z4,z6]),(0,[z49,z0,z28,z3,z4,z6]),(0,[z2,z8,z718,z3,z4,z6]),(0,[z0,z236,z8,z3,z4,z453]),(0,[z719,z2,z8,z3,z4,z6])],[(0,[z11,z8,z3,z4,z6,z43]),(0,[z11,z235,z8,z3,z4,z6]),(0,[z2,z8,z437,z3,z396,z6])],[(0,[z93,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z720]),(0,[z0,z48,z3,z4,z6,z140]),(0,[z0,z8,z3,z4,z6,z721]),(0,[z2,z8,z3,z4,z6,z722]),(0,[z0,z2,z3,z6,z159,z342]),(0,[z431,z0,z2,z3,z47,z6])],[(0,[z29,z2,z8,z100,z4,z203]),(0,[z144,z1,z73,z3,z4,z6]),(0,[z2,z8,z723,z3,z4,z6])],[(0,[z11,z2,z724,z3,z4,z6]),(0,[z49,z11,z8,z3,z4,z216]),(1,[z452,z11,z8,z3,z6]),(0,[z33,z80,z2,z79,z4,z6]),(1,[z2,z8,z725,z4,z6]),(0,[z49,z0,z85,z8,z3,z4]),(0,[z18,z0,z157,z2,z3,z6]),(0,[z39,z0,z2,z8,z215,z3])],[(0,[z256,z20,z8,z3,z4,z6])],[(0,[z141,z178,z2,z8,z4,z6]),(0,[z11,z188,z8,z3,z4,z6]),(0,[z0,z401,z8,z3,z4,z6]),(0,[z39,z0,z2,z8,z3,z136])],[(0,[z29,z2,z8,z4,z6,z9]),(0,[z278,z8,z3,z4,z206,z6]),(0,[z20,z2,z8,z15,z4,z6]),(0,[z153,z0,z8,z3,z372,z6]),(0,[z108,z0,z2,z8,z3,z6])],[(0,[z11,z2,z3,z4,z6,z726]),(0,[z153,z0,z8,z3,z373,z6]),(0,[z177,z20,z2,z3,z4,z6]),(0,[z2,z8,z3,z4,z727,z6]),(0,[z0,z24,z8,z303,z4,z6]),(0,[z728,z2,z8,z3,z4,z6]),(0,[z729,z2,z8,z3,z4,z6])],[(0,[z11,z8,z3,z698,z4,z6]),(0,[z2,z257,z75,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z3,z6,z521]),(0,[z40,z2,z8,z3,z4,z6]),(0,[z360,z0,z8,z3,z94,z4]),(0,[z730,z2,z8,z3,z4,z6]),(0,[z0,z8,z3,z6,z159,z439])],[(0,[z731,z2,z8,z3,z4,z6]),(0,[z86,z29,z2,z3,z4,z103]),(0,[z0,z2,z8,z3,z732,z6]),(0,[z0,z2,z3,z4,z733,z6]),(0,[z2,z8,z3,z4,z734,z6]),(0,[z735,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z4,z6,z736])],[(0,[z11,z1,z73,z3,z4,z6]),(0,[z11,z535,z2,z8,z4,z6]),(0,[z177,z2,z79,z3,z4,z6]),(0,[z20,z535,z2,z8,z4,z6]),(0,[z737,z2,z8,z3,z4,z6]),(0,[z0,z8,z3,z4,z738,z6]),(0,[z153,z164,z8,z3,z4,z6]),(0,[z54,z0,z2,z8,z4,z6]),(0,[z0,z2,z8,z739,z3,z6]),(0,[z0,z2,z3,z4,z740,z103]),(0,[z86,z57,z0,z2,z3,z103]),(0,[z0,z401,z3,z4,z5,z6])],[(0,[z2,z8,z3,z4,z6,z741]),(0,[z742,z2,z8,z3,z4,z6])],[(0,[z414,z2,z8,z3,z4,z6]),(0,[z2,z8,z75,z3,z6,z159])]],
   [[(0,[z11,z2,z8,z83,z4,z6]),(0,[z20,z2,z8,z83,z4,z6]),(0,[z236,z8,z75,z3,z4,z6]),(0,[z0,z612,z162,z3,z4,z6]),(0,[z0,z61,z609,z3,z96,z6]),(0,[z743,z0,z2,z3,z4,z6]),(0,[z141,z0,z475,z8,z4,z6]),(0,[z8,z3,z4,z6,z439,z744])],[(0,[z2,z8,z745,z3,z4,z6]),(0,[z746,z0,z2,z8,z3,z4]),(0,[z747,z2,z61,z8,z4,z6])],[(0,[z8,z748,z73,z3,z4,z6]),(0,[z49,z11,z8,z3,z4,z76]),(0,[z0,z2,z8,z4,z749,z6]),(0,[z2,z78,z79,z3,z4,z6]),(0,[z2,z8,z750,z3,z4,z6]),(0,[z158,z2,z8,z3,z6,z357])],[(0,[z24,z2,z8,z179,z4,z6]),(0,[z29,z8,z3,z4,z6,z43]),(0,[z0,z2,z8,z4,z751,z6]),(0,[z2,z8,z4,z6,z9,z722])],[(0,[z2,z8,z3,z4,z752,z6]),(1,[z0,z8,z3,z4,z721]),(0,[z2,z8,z753,z215,z4,z6])],[(0,[z11,z8,z609,z3,z4,z6]),(0,[z48,z29,z162,z3,z4,z6]),(0,[z20,z8,z609,z3,z4,z6]),(0,[z13,z2,z8,z3,z4,z754]),(0,[z52,z0,z2,z4,z123,z6]),(0,[z755,z2,z8,z3,z4,z6]),(0,[z18,z0,z236,z3,z4,z6]),(0,[z131,z2,z8,z4,z203,z6])],[(0,[z360,z11,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z756,z6]),(0,[z52,z20,z2,z8,z4,z6]),(0,[z20,z2,z3,z4,z130,z6]),(0,[z28,z2,z75,z3,z4,z6]),(0,[z2,z8,z75,z3,z757,z6]),(0,[z13,z2,z8,z3,z4,z679]),(0,[z0,z2,z37,z163,z4,z6])],[(0,[z108,z0,z535,z2,z8,z6]),(0,[z0,z2,z8,z265,z22,z6]),(0,[z758,z2,z8,z4,z6,z366])],[(0,[z178,z2,z8,z4,z22,z6]),(0,[z11,z19,z8,z3,z4,z6]),(0,[z107,z759,z8,z3,z4,z6]),(0,[z131,z475,z8,z3,z4,z6]),(0,[z39,z0,z2,z8,z83,z36])],[(0,[z760,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z4,z203,z6]),(0,[z0,z2,z761,z3,z4,z6]),(0,[z452,z2,z8,z75,z3,z6]),(0,[z0,z2,z8,z3,z4,z762]),(0,[z0,z8,z3,z94,z185,z6]),(0,[z2,z8,z3,z4,z6,z763]),(0,[z2,z8,z764,z3,z4,z6])],[(0,[z118,z2,z8,z3,z4,z6]),(0,[z2,z8,z75,z480,z4,z6]),(0,[z20,z2,z8,z3,z765,z6]),(0,[z0,z766,z165,z8,z3,z6])],[(0,[z153,z11,z8,z3,z55,z6]),(0,[z20,z2,z8,z3,z767,z6]),(0,[z2,z8,z3,z4,z6,z768]),(0,[z433,z2,z8,z4,z206,z6]),(0,[z2,z8,z3,z4,z769,z6]),(0,[z52,z0,z2,z129,z4,z6]),(0,[z8,z3,z4,z770,z393,z6])],[(0,[z11,z8,z3,z648,z4,z6]),(0,[z20,z771,z8,z3,z4,z6]),(0,[z772,z2,z8,z3,z4,z6]),(0,[z20,z475,z8,z3,z4,z6]),(0,[z0,z2,z8,z773,z4,z6]),(0,[z49,z0,z8,z3,z4,z205])],[(1,[z360,z11,z8,z3,z4]),(0,[z170,z332,z2,z3,z4,z6]),(0,[z2,z8,z75,z3,z185,z6]),(0,[z0,z2,z8,z640,z55,z6]),(0,[z0,z157,z8,z609,z3,z6])],[(0,[z0,z774,z8,z3,z4,z6]),(0,[z20,z2,z8,z4,z453,z22]),(0,[z433,z0,z2,z8,z4,z6]),(0,[z8,z75,z3,z4,z6,z591]),(0,[z58,z2,z8,z3,z687,z6]),(0,[z46,z2,z8,z3,z6,z197]),(0,[z0,z8,z775,z3,z4,z6]),(0,[z2,z8,z3,z4,z776,z6])],[(0,[z161,z11,z2,z8,z3,z4]),(0,[z29,z180,z8,z3,z4,z6])]],
   [[(0,[z49,z11,z8,z3,z4,z6]),(0,[z153,z11,z8,z3,z94,z6]),(0,[z777,z0,z2,z8,z3,z6]),(0,[z141,z0,z2,z8,z662,z4])],[(0,[z29,z2,z8,z778,z4,z6]),(0,[z29,z2,z8,z83,z4,z6]),(0,[z51,z8,z424,z3,z4,z6]),(0,[z270,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z779,z6]),(0,[z780,z2,z8,z3,z4,z6]),(0,[z106,z8,z3,z4,z12,z6]),(0,[z0,z2,z8,z3,z6,z357]),(0,[z0,z2,z8,z4,z123,z6])],[(0,[z0,z25,z341,z26,z4,z6]),(0,[z0,z781,z8,z3,z4,z6]),(1,[z782,z2,z8,z4,z6])],[(0,[z0,z2,z8,z783,z4,z6]),(0,[z8,z303,z75,z3,z4,z6]),(0,[z784,z2,z8,z3,z4,z6]),(0,[z0,z236,z8,z3,z4,z6]),(0,[z0,z2,z3,z785,z4,z6]),(0,[z39,z0,z2,z8,z3,z685])],[(0,[z452,z107,z0,z8,z3,z6]),(0,[z120,z2,z21,z8,z4,z6]),(0,[z0,z8,z3,z6,z534,z591]),(0,[z0,z24,z8,z4,z195,z6]),(0,[z2,z8,z4,z223,z102,z6]),(0,[z0,z8,z3,z4,z786,z6]),(0,[z2,z8,z3,z4,z787,z6]),(0,[z0,z2,z788,z3,z4,z6]),(0,[z141,z0,z8,z4,z439,z169]),(0,[z2,z8,z3,z4,z6,z744])],[(0,[z789,z2,z8,z3,z4,z6]),(0,[z214,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z790,z4,z6]),(0,[z256,z8,z3,z4,z34,z6]),(0,[z2,z8,z791,z3,z4,z6]),(0,[z2,z8,z3,z4,z792,z6]),(0,[z793,z0,z165,z8,z3,z6])],[(0,[z0,z2,z8,z3,z6,z794]),(0,[z0,z2,z8,z795,z4,z6]),(0,[z796,z2,z8,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z797]),(0,[z2,z798,z8,z3,z4,z6]),(0,[z799,z332,z2,z8,z4,z6]),(0,[z2,z8,z3,z4,z6,z800])],[(0,[z2,z8,z801,z3,z4,z6]),(0,[z2,z8,z75,z3,z802,z6]),(0,[z2,z8,z3,z4,z754,z105]),(0,[z2,z8,z3,z4,z6,z803])],[(0,[z0,z2,z8,z804,z4,z6]),(0,[z170,z2,z324,z3,z4,z6]),(0,[z86,z0,z2,z3,z4,z419]),(0,[z805,z2,z8,z3,z4,z6])],[(0,[z2,z8,z3,z4,z6,z806]),(0,[z13,z2,z8,z288,z4,z6]),(0,[z2,z8,z4,z6,z125,z248])],[(0,[z8,z345,z354,z3,z4,z6]),(0,[z2,z8,z807,z3,z4,z6]),(0,[z0,z8,z808,z83,z4,z6])],[(0,[z809,z2,z8,z3,z4,z6]),(0,[z11,z433,z2,z8,z4,z6]),(0,[z20,z433,z2,z8,z4,z6]),(0,[z161,z20,z0,z2,z8,z4]),(0,[z0,z810,z8,z3,z4,z6]),(0,[z86,z54,z0,z2,z4,z103])],[(0,[z153,z11,z8,z3,z22,z6]),(0,[z0,z2,z8,z811,z4,z6]),(0,[z108,z0,z8,z73,z3,z6]),(0,[z812,z2,z8,z3,z4,z6]),(0,[z2,z8,z813,z3,z4,z6]),(0,[z814,z8,z3,z4,z195,z6]),(0,[z0,z2,z8,z3,z4,z453])],[(0,[z11,z2,z815,z3,z4,z6]),(0,[z24,z120,z8,z3,z4,z6]),(0,[z51,z48,z8,z3,z4,z6]),(0,[z0,z24,z257,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z816]),(0,[z0,z817,z8,z3,z4,z6]),(0,[z86,z0,z401,z2,z3,z4])],[(0,[z818,z2,z8,z3,z4,z6]),(0,[z13,z2,z8,z3,z534,z105]),(0,[z2,z8,z3,z819,z4,z6]),(0,[z0,z48,z220,z3,z4,z6]),(0,[z0,z2,z8,z227,z4,z6])],[(0,[z20,z2,z8,z676,z4,z6]),(0,[z0,z2,z8,z820,z4,z6]),(0,[z13,z2,z8,z3,z4,z105]),(0,[z13,z2,z3,z4,z428,z105]),(0,[z144,z2,z8,z152,z3,z6]),(0,[z0,z25,z8,z26,z27,z6]),(0,[z161,z0,z25,z2,z8,z4]),(0,[z0,z28,z165,z3,z4,z6]),(0,[z141,z0,z2,z8,z159,z169]),(0,[z0,z2,z8,z168,z203,z6])]],
   [[(0,[z2,z75,z3,z4,z6,z428]),(0,[z49,z158,z8,z3,z4,z6]),(0,[z821,z0,z2,z8,z4,z6])],[(0,[z11,z8,z3,z4,z90,z6]),(0,[z822,z2,z8,z3,z4,z6]),(0,[z0,z8,z26,z4,z6,z575]),(0,[z153,z18,z0,z2,z3,z6])],[(1,[z759,z8,z3,z4,z6]),(0,[z0,z823,z8,z3,z4,z6]),(0,[z2,z110,z3,z4,z326,z6]),(0,[z0,z2,z824,z3,z4,z6]),(0,[z158,z2,z8,z4,z6,z125]),(0,[z825,z2,z8,z3,z4,z6])],[(0,[z2,z8,z3,z826,z4,z6])],[(0,[z2,z8,z3,z4,z191,z6]),(0,[z301,z160,z8,z3,z4,z6]),(0,[z25,z8,z26,z302,z4,z6]),(0,[z332,z165,z8,z3,z4,z6]),(0,[z39,z221,z2,z8,z3,z6])],[(0,[z0,z583,z73,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z827]),(0,[z0,z2,z8,z828,z4,z6]),(0,[z158,z2,z3,z4,z6,z353])],[(0,[z11,z8,z94,z4,z102,z6]),(0,[z20,z2,z8,z100,z4,z203]),(0,[z275,z2,z257,z3,z4,z6]),(0,[z0,z157,z2,z8,z83,z6]),(0,[z52,z249,z2,z53,z4,z6]),(0,[z86,z0,z2,z3,z4,z740]),(0,[z39,z0,z2,z8,z3,z638])],[(0,[z2,z8,z3,z68,z4,z6]),(0,[z0,z829,z8,z3,z4,z6]),(0,[z0,z830,z8,z3,z4,z6]),(0,[z20,z2,z8,z4,z6,z831]),(0,[z2,z8,z3,z4,z832,z6]),(0,[z2,z8,z3,z6,z248,z357])],[(0,[z11,z2,z8,z152,z3,z6]),(0,[z2,z8,z193,z3,z4,z6]),(0,[z0,z833,z8,z3,z4,z6]),(0,[z0,z834,z8,z3,z4,z6]),(0,[z58,z320,z2,z8,z3,z6]),(0,[z0,z2,z8,z835,z3,z6]),(0,[z145,z153,z0,z8,z3,z6]),(0,[z0,z165,z163,z3,z4,z6]),(0,[z0,z3,z4,z6,z35,z126])],[(0,[z80,z0,z2,z8,z4,z6]),(0,[z46,z278,z8,z3,z4,z6]),(0,[z836,z214,z8,z3,z4,z6])],[(0,[z2,z8,z3,z4,z837,z6]),(0,[z360,z20,z2,z8,z3,z4]),(0,[z20,z2,z8,z4,z6,z9]),(0,[z20,z2,z8,z4,z838,z6]),(0,[z141,z20,z2,z8,z4,z169]),(0,[z177,z2,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z754]),(0,[z0,z2,z8,z3,z6,z839]),(0,[z0,z2,z8,z840,z3,z6]),(0,[z385,z401,z8,z3,z4,z6]),(0,[z350,z2,z8,z148,z22,z6])],[(0,[z2,z8,z3,z4,z6,z841]),(0,[z2,z8,z75,z263,z4,z6]),(0,[z0,z207,z8,z3,z4,z6]),(0,[z158,z48,z8,z3,z4,z6]),(0,[z842,z0,z2,z3,z4,z6]),(0,[z843,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z148,z844,z6]),(0,[z845,z2,z8,z3,z4,z6])],[(0,[z20,z2,z8,z507,z4,z6]),(0,[z2,z8,z3,z4,z6,z202]),(0,[z20,z2,z262,z8,z4,z6]),(0,[z20,z2,z8,z4,z508,z6]),(0,[z0,z8,z840,z303,z3,z6])],[(0,[z0,z2,z846,z3,z4,z6]),(0,[z29,z8,z3,z81,z4,z6]),(0,[z2,z8,z847,z3,z4,z6]),(0,[z848,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z849,z4,z6]),(0,[z850,z2,z8,z3,z4,z6])],[(0,[z2,z8,z3,z4,z6,z851]),(0,[z0,z852,z8,z3,z4,z6]),(0,[z256,z0,z3,z4,z6,z428]),(0,[z256,z0,z8,z3,z6,z534]),(0,[z2,z8,z3,z4,z6,z853])],[(0,[z25,z29,z8,z26,z4,z6]),(0,[z49,z8,z75,z3,z4,z76]),(0,[z2,z8,z75,z3,z854,z6]),(0,[z8,z855,z303,z3,z4,z6]),(0,[z39,z0,z2,z3,z126,z36])]],
   [[(0,[z29,z2,z8,z856,z4,z6]),(0,[z222,z2,z8,z3,z295,z6]),(0,[z0,z2,z8,z330,z22,z6]),(0,[z39,z214,z0,z8,z3,z6])],[(0,[z2,z8,z857,z3,z4,z6]),(0,[z177,z0,z2,z3,z6,z534]),(0,[z858,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z4,z6,z125]),(0,[z0,z2,z8,z3,z6,z859])],[(0,[z11,z8,z73,z3,z4,z6]),(0,[z8,z179,z3,z4,z12,z6]),(0,[z412,z2,z8,z3,z156,z6]),(0,[z0,z860,z8,z3,z4,z6]),(0,[z0,z2,z8,z861,z4,z6]),(0,[z862,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z863,z6]),(0,[z0,z8,z864,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z865]),(0,[z0,z2,z8,z168,z91,z6])],[(0,[z11,z24,z8,z82,z4,z6]),(0,[z0,z2,z3,z4,z6,z126]),(0,[z0,z2,z8,z866,z4,z6]),(0,[z39,z0,z2,z8,z513,z3])],[(0,[z58,z2,z8,z3,z62,z6]),(0,[z0,z2,z3,z4,z6,z353]),(0,[z0,z48,z165,z3,z4,z6]),(0,[z210,z2,z8,z4,z203,z6])],[(0,[z20,z8,z3,z4,z6,z43]),(0,[z2,z8,z4,z838,z22,z6]),(0,[z0,z28,z3,z4,z12,z6]),(0,[z2,z8,z867,z3,z4,z6])],[(0,[z868,z0,z2,z8,z3,z6]),(0,[z2,z8,z869,z3,z4,z6]),(0,[z2,z8,z75,z4,z6,z366]),(0,[z0,z2,z8,z870,z4,z6]),(0,[z0,z871,z2,z3,z4,z6]),(0,[z0,z2,z163,z4,z6,z279]),(0,[z0,z116,z8,z3,z47,z6])],[(0,[z2,z8,z3,z4,z872,z6]),(0,[z0,z2,z3,z4,z873,z6]),(0,[z0,z8,z874,z3,z4,z6]),(0,[z160,z2,z8,z3,z4,z482]),(0,[z0,z2,z8,z875,z4,z6]),(0,[z0,z87,z8,z417,z3,z4])],[(0,[z178,z8,z3,z94,z4,z6]),(0,[z11,z2,z8,z4,z6,z181]),(0,[z54,z20,z2,z8,z4,z6]),(0,[z20,z2,z8,z4,z6,z181]),(0,[z2,z8,z3,z876,z4,z6]),(0,[z459,z2,z61,z3,z96,z6]),(0,[z0,z3,z4,z6,z439,z342])],[(0,[z29,z2,z8,z152,z3,z6]),(0,[z877,z2,z8,z3,z4,z6]),(0,[z106,z48,z162,z3,z4,z6]),(0,[z878,z0,z8,z3,z4,z6]),(0,[z879,z2,z8,z3,z4,z6])],[(0,[z880,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z881,z6]),(0,[z170,z2,z882,z3,z4,z6]),(0,[z883,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z114]),(0,[z0,z2,z8,z4,z6,z884]),(0,[z0,z8,z3,z4,z12,z115]),(0,[z885,z475,z8,z3,z4,z6]),(0,[z886,z2,z8,z3,z4,z6]),(0,[z887,z2,z8,z3,z4,z6])],[(0,[z696,z29,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z34,z562])],[(0,[z29,z2,z888,z3,z4,z6]),(0,[z161,z0,z2,z8,z55,z4])],[(0,[z0,z25,z8,z889,z4,z6]),(0,[z2,z8,z215,z4,z6,z92])],[(0,[z2,z8,z3,z4,z890,z6]),(0,[z891,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z288,z4,z6])],[(0,[z87,z8,z75,z3,z4,z12]),(0,[z0,z3,z4,z6,z428,z591]),(0,[z2,z8,z892,z3,z4,z6]),(0,[z153,z0,z2,z8,z102,z6]),(0,[z2,z8,z3,z4,z6,z893]),(0,[z8,z3,z4,z195,z191,z6])]],
   [[(0,[z20,z1,z73,z3,z4,z6]),(0,[z0,z2,z3,z4,z894,z6]),(0,[z0,z2,z895,z8,z4,z6]),(0,[z459,z116,z8,z3,z4,z6])],[(0,[z333,z120,z8,z3,z4,z6]),(0,[z153,z0,z8,z3,z537,z6]),(0,[z896,z2,z8,z3,z4,z6]),(0,[z31,z0,z2,z3,z133,z6])],[(0,[z2,z8,z91,z289,z4,z6]),(0,[z0,z2,z3,z4,z6,z897])],[(0,[z2,z8,z3,z4,z6,z898]),(0,[z20,z2,z3,z4,z6,z899]),(0,[z161,z101,z0,z2,z8,z4]),(0,[z106,z48,z8,z3,z4,z6]),(0,[z0,z24,z8,z4,z663,z6]),(0,[z2,z8,z900,z3,z4,z6]),(0,[z0,z8,z901,z609,z4,z6]),(0,[z2,z8,z902,z3,z4,z6]),(0,[z39,z886,z8,z3,z4,z6])],[(0,[z452,z29,z2,z8,z3,z6])],[(0,[z2,z8,z3,z903,z4,z6]),(0,[z1,z73,z75,z3,z4,z6]),(0,[z2,z8,z3,z4,z34,z754]),(1,[z0,z8,z889,z4,z6]),(0,[z2,z8,z3,z904,z4,z6]),(0,[z374,z0,z2,z3,z4,z6]),(0,[z905,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z191,z453])],[(0,[z0,z2,z8,z906,z4,z6]),(0,[z52,z20,z2,z21,z4,z6]),(0,[z2,z8,z3,z4,z907,z6]),(0,[z2,z8,z3,z4,z908,z6])],[(0,[z106,z2,z8,z3,z4,z6]),(0,[z431,z20,z2,z3,z4,z6]),(0,[z2,z8,z3,z4,z909,z6]),(0,[z910,z2,z8,z3,z4,z6]),(0,[z490,z2,z8,z3,z185,z6]),(0,[z0,z2,z61,z3,z96,z6])],[(0,[z120,z2,z8,z3,z4,z6]),(0,[z86,z0,z401,z3,z4,z103])],[(0,[z11,z261,z2,z8,z3,z6]),(0,[z29,z2,z8,z4,z6,z181]),(0,[z20,z261,z2,z8,z3,z6]),(0,[z301,z58,z8,z3,z206,z6]),(0,[z0,z2,z8,z242,z3,z4]),(0,[z2,z8,z3,z911,z4,z6]),(0,[z0,z24,z8,z672,z4,z6]),(0,[z912,z2,z8,z3,z4,z6]),(0,[z913,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z914]),(0,[z915,z2,z8,z3,z4,z6]),(0,[z401,z8,z3,z4,z6,z202]),(0,[z8,z3,z4,z6,z35,z916])],[(0,[z2,z8,z3,z4,z917,z6]),(0,[z165,z8,z75,z3,z4,z6]),(0,[z0,z8,z3,z4,z6,z35]),(0,[z161,z0,z2,z8,z148,z3]),(0,[z141,z0,z2,z8,z83,z4])],[(0,[z0,z2,z8,z3,z4,z918]),(0,[z269,z2,z8,z3,z4,z6]),(0,[z52,z0,z2,z240,z4,z6]),(0,[z0,z919,z8,z3,z4,z6]),(0,[z0,z2,z8,z168,z83,z6])],[],[(0,[z20,z2,z4,z130,z22,z6]),(0,[z2,z8,z3,z920,z4,z6]),(0,[z475,z8,z3,z4,z6,z114]),(0,[z742,z8,z3,z4,z6,z35])],[(0,[z11,z2,z8,z215,z4,z6]),(0,[z0,z2,z8,z4,z6,z921]),(0,[z20,z2,z8,z215,z4,z6])],[(0,[z20,z2,z8,z3,z922,z6]),(0,[z20,z8,z4,z195,z22,z6]),(0,[z0,z116,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z923,z6]),(0,[z8,z193,z609,z3,z4,z6]),(0,[z2,z8,z924,z3,z4,z6]),(0,[z0,z2,z8,z148,z136,z6])]],
   [[(0,[z20,z2,z8,z200,z4,z6]),(0,[z39,z0,z2,z8,z3,z679]),(0,[z0,z2,z8,z3,z925,z6]),(0,[z0,z207,z8,z4,z22,z6]),(0,[z141,z374,z0,z2,z4,z169])],[(0,[z11,z2,z8,z4,z218,z6]),(0,[z0,z8,z3,z4,z12,z150]),(0,[z374,z0,z3,z4,z6,z439])],[(0,[z0,z2,z8,z926,z4,z6]),(0,[z2,z8,z3,z4,z6,z927]),(0,[z2,z8,z3,z928,z4,z6]),(0,[z0,z2,z929,z3,z4,z6]),(0,[z0,z2,z3,z96,z411,z6]),(0,[z0,z2,z8,z4,z930,z6])],[(0,[z11,z8,z3,z45,z4,z6]),(0,[z24,z51,z8,z3,z4,z6]),(0,[z2,z8,z931,z3,z4,z6])],[(0,[z51,z29,z8,z3,z4,z6]),(0,[z49,z8,z3,z4,z248,z76]),(0,[z932,z2,z8,z3,z4,z6])],[(0,[z535,z29,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z6,z933]),(0,[z433,z261,z0,z2,z8,z6]),(0,[z0,z2,z8,z3,z934,z6]),(0,[z0,z8,z3,z889,z4,z6]),(0,[z0,z2,z935,z3,z4,z6])],[(0,[z936,z2,z8,z3,z4,z6]),(0,[z0,z2,z937,z3,z4,z6]),(0,[z2,z8,z3,z14,z283,z6]),(0,[z0,z938,z8,z3,z4,z6]),(0,[z0,z2,z939,z3,z4,z6]),(0,[z31,z0,z2,z3,z290,z6]),(0,[z0,z8,z3,z4,z6,z940]),(0,[z39,z0,z2,z8,z215,z36])],[(0,[z0,z2,z941,z3,z4,z6]),(0,[z2,z8,z75,z4,z6,z667]),(0,[z0,z2,z942,z3,z4,z6]),(0,[z943,z2,z8,z3,z4,z6])],[(0,[z944,z0,z2,z3,z4,z6]),(0,[z526,z0,z2,z8,z22,z6]),(0,[z0,z2,z341,z91,z4,z6]),(0,[z93,z2,z8,z4,z102,z6]),(0,[z945,z2,z8,z3,z4,z6])],[(0,[z313,z2,z488,z3,z4,z6]),(0,[z452,z11,z8,z3,z4,z6]),(0,[z57,z29,z2,z8,z3,z6]),(0,[z946,z2,z8,z3,z4,z6]),(0,[z947,z2,z8,z3,z4,z6]),(0,[z377,z31,z0,z2,z3,z6]),(0,[z948,z236,z8,z3,z4,z6])],[(0,[z452,z144,z2,z8,z3,z6]),(0,[z0,z207,z8,z91,z4,z6])],[(0,[z46,z2,z8,z3,z14,z6]),(0,[z46,z2,z8,z288,z14,z6]),(1,[z0,z949,z3,z4,z6]),(0,[z0,z2,z8,z3,z950,z6]),(0,[z951,z0,z8,z3,z4,z6]),(0,[z952,z2,z8,z3,z4,z6])],[(0,[z2,z953,z8,z3,z4,z6]),(0,[z256,z177,z0,z3,z4,z6]),(0,[z0,z2,z8,z954,z4,z6])],[(0,[z2,z8,z289,z3,z4,z6]),(0,[z20,z2,z8,z4,z559,z6]),(0,[z13,z2,z8,z3,z4,z260]),(0,[z535,z2,z8,z75,z4,z6]),(0,[z0,z2,z8,z4,z6,z955]),(0,[z956,z2,z8,z3,z4,z6]),(0,[z760,z116,z8,z3,z4,z6]),(0,[z57,z2,z8,z3,z6,z202])],[(0,[z11,z2,z8,z3,z6,z957]),(0,[z2,z759,z8,z3,z4,z6]),(0,[z2,z8,z958,z3,z4,z6]),(0,[z0,z2,z8,z959,z4,z6])],[(0,[z39,z153,z11,z8,z3,z6]),(0,[z11,z77,z8,z3,z4,z6]),(0,[z29,z2,z8,z215,z4,z6]),(0,[z374,z131,z2,z3,z4,z6])]],
   [[(0,[z0,z2,z3,z4,z6,z960]),(0,[z961,z2,z8,z3,z4,z6]),(0,[z962,z2,z8,z3,z4,z6]),(0,[z0,z87,z8,z3,z4,z721]),(0,[z963,z0,z8,z3,z4,z6]),(0,[z964,z2,z8,z3,z4,z6]),(0,[z2,z8,z965,z3,z4,z6])],[(0,[z217,z2,z8,z3,z4,z260]),(0,[z2,z8,z37,z75,z4,z6]),(0,[z57,z2,z8,z75,z3,z6]),(0,[z153,z0,z8,z3,z254,z6]),(0,[z2,z8,z966,z193,z4,z6])],[(0,[z11,z2,z257,z3,z4,z6]),(0,[z29,z2,z8,z4,z218,z6]),(0,[z2,z8,z152,z75,z3,z6]),(0,[z452,z0,z1,z73,z3,z6]),(0,[z452,z2,z8,z345,z3,z6]),(0,[z0,z2,z8,z3,z967,z6]),(0,[z0,z257,z26,z3,z4,z6]),(0,[z49,z0,z535,z8,z4,z76]),(0,[z57,z0,z2,z3,z5,z6]),(0,[z0,z475,z8,z3,z6,z159]),(0,[z39,z431,z0,z2,z3,z6])],[(0,[z170,z2,z110,z3,z4,z6]),(0,[z2,z127,z146,z3,z4,z6]),(0,[z2,z75,z3,z4,z130,z6]),(0,[z0,z219,z8,z94,z4,z6]),(0,[z968,z2,z8,z3,z4,z6]),(0,[z0,z8,z3,z4,z6,z969]),(0,[z970,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z4,z971]),(0,[z376,z2,z257,z3,z4,z6]),(0,[z972,z2,z8,z3,z4,z6]),(0,[z973,z2,z8,z3,z4,z6])],[(0,[z0,z24,z8,z37,z4,z6]),(0,[z974,z2,z8,z3,z4,z6]),(1,[z951,z8,z3,z4,z6])],[(0,[z301,z0,z8,z3,z4,z6]),(0,[z29,z2,z8,z3,z975,z6]),(0,[z836,z2,z8,z3,z4,z6]),(0,[z976,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z400,z22,z6]),(0,[z0,z25,z8,z303,z4,z6])],[(0,[z11,z8,z3,z209,z4,z6]),(0,[z0,z8,z3,z4,z6,z977]),(0,[z978,z20,z8,z3,z4,z6]),(0,[z49,z106,z8,z3,z4,z6]),(0,[z979,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z980])],[(0,[z981,z2,z8,z3,z4,z6]),(0,[z0,z2,z982,z3,z4,z6]),(0,[z2,z8,z296,z75,z4,z6]),(0,[z222,z301,z8,z3,z4,z6]),(0,[z0,z2,z8,z4,z6,z983]),(0,[z0,z8,z3,z4,z6,z984]),(0,[z0,z2,z8,z4,z203,z558]),(0,[z985,z2,z8,z3,z4,z6]),(0,[z758,z2,z8,z3,z4,z6])],[(0,[z256,z8,z79,z3,z4,z6]),(0,[z986,z0,z8,z3,z4,z6]),(0,[z987,z219,z2,z8,z4,z6]),(0,[z52,z0,z2,z533,z4,z6]),(0,[z86,z0,z2,z3,z4,z103])],[(0,[z0,z2,z8,z988,z4,z6]),(0,[z52,z120,z2,z8,z4,z6]),(0,[z2,z8,z75,z4,z123,z6]),(0,[z2,z8,z989,z3,z4,z6]),(0,[z990,z0,z2,z8,z3,z6]),(0,[z0,z2,z61,z227,z96,z6]),(0,[z0,z8,z3,z4,z6,z991])],[(0,[z50,z11,z8,z3,z4,z6]),(0,[z48,z8,z179,z3,z4,z6]),(0,[z141,z2,z8,z289,z4,z6]),(0,[z18,z29,z2,z3,z4,z6]),(0,[z20,z2,z8,z152,z3,z6]),(0,[z992,z0,z2,z8,z4,z6]),(0,[z54,z385,z2,z8,z4,z6]),(0,[z0,z2,z8,z100,z4,z993])],[(0,[z2,z8,z75,z124,z4,z6]),(0,[z0,z2,z341,z3,z4,z6]),(0,[z0,z219,z2,z8,z242,z4]),(0,[z994,z2,z8,z3,z4,z6]),(0,[z49,z0,z8,z3,z4,z721]),(0,[z995,z2,z8,z3,z4,z6]),(0,[z141,z0,z2,z8,z168,z169])],[(0,[z8,z75,z3,z4,z195,z6]),(0,[z141,z0,z2,z8,z4,z588]),(0,[z0,z236,z8,z148,z22,z6])],[(0,[z31,z29,z2,z3,z32,z6]),(0,[z0,z996,z8,z3,z4,z6]),(0,[z20,z2,z8,z574,z4,z6]),(0,[z452,z0,z219,z2,z8,z6]),(0,[z0,z8,z37,z303,z4,z6]),(0,[z0,z2,z21,z163,z4,z6]),(0,[z0,z2,z3,z4,z6,z342]),(0,[z891,z207,z8,z3,z4,z6]),(0,[z782,z332,z2,z8,z4,z6]),(0,[z350,z8,z3,z4,z195,z6]),(0,[z0,z997,z8,z83,z4,z6])],[(0,[z116,z29,z8,z3,z4,z6]),(0,[z20,z2,z8,z532,z4,z6]),(0,[z0,z2,z3,z4,z6,z998]),(0,[z161,z0,z2,z8,z148,z6]),(0,[z161,z18,z0,z2,z3,z4])]],
   [[(0,[z999,z2,z8,z3,z4,z6]),(0,[z1000,z2,z8,z3,z4,z6]),(0,[z52,z0,z2,z304,z4,z6]),(0,[z269,z2,z8,z4,z22,z6])],[(0,[z2,z8,z1001,z3,z4,z6]),(0,[z20,z2,z8,z589,z4,z6]),(0,[z385,z2,z8,z3,z4,z6]),(0,[z868,z20,z2,z8,z3,z6]),(0,[z8,z75,z3,z4,z6,z43]),(0,[z0,z2,z143,z410,z3,z4]),(0,[z1002,z2,z8,z3,z4,z6])],[(0,[z0,z2,z8,z1003,z3,z6])],[(0,[z29,z2,z257,z3,z4,z6]),(0,[z0,z1,z242,z73,z3,z4]),(0,[z108,z158,z2,z8,z3,z6])],[(0,[z33,z2,z296,z79,z4,z6]),(0,[z20,z8,z3,z4,z1004,z6]),(0,[z1005,z0,z2,z8,z3,z4]),(0,[z144,z219,z2,z8,z4,z6]),(0,[z0,z2,z1006,z3,z4,z6]),(0,[z1007,z2,z8,z3,z4,z6]),(0,[z86,z57,z0,z2,z3,z6]),(0,[z374,z0,z2,z91,z4,z6]),(0,[z44,z2,z8,z263,z4,z6])],[(0,[z8,z3,z94,z4,z1008,z6]),(0,[z11,z2,z8,z3,z6,z159]),(0,[z20,z2,z8,z179,z4,z6]),(0,[z2,z8,z1009,z3,z4,z6]),(0,[z236,z29,z8,z3,z4,z6]),(0,[z0,z8,z3,z4,z1010,z6]),(0,[z20,z2,z8,z4,z514,z6]),(0,[z2,z8,z75,z3,z4,z453]),(0,[z1011,z0,z2,z8,z3,z6]),(0,[z0,z2,z3,z4,z6,z740]),(0,[z2,z8,z3,z4,z6,z916])],[(0,[z52,z29,z2,z53,z4,z6]),(0,[z20,z24,z8,z82,z4,z6]),(0,[z108,z20,z2,z8,z3,z6]),(0,[z51,z8,z3,z94,z4,z6]),(0,[z0,z8,z3,z4,z6,z439]),(0,[z0,z2,z1012,z3,z4,z6])],[(0,[z11,z312,z8,z3,z4,z6]),(0,[z431,z11,z2,z3,z4,z6]),(0,[z120,z2,z8,z91,z4,z6]),(0,[z2,z8,z725,z253,z4,z6]),(0,[z275,z25,z8,z26,z4,z6]),(0,[z490,z25,z8,z26,z4,z6]),(0,[z385,z2,z3,z4,z5,z6])],[(0,[z20,z157,z2,z8,z22,z6]),(0,[z431,z2,z75,z3,z4,z6])],[(0,[z20,z2,z8,z519,z4,z6]),(0,[z2,z8,z3,z4,z90,z105]),(0,[z33,z2,z79,z3,z4,z6]),(0,[z2,z8,z3,z1013,z4,z6]),(0,[z0,z2,z8,z3,z27,z6]),(0,[z39,z44,z2,z8,z3,z36]),(0,[z0,z2,z8,z4,z6,z1014])],[(0,[z392,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z1015,z4,z6]),(0,[z2,z8,z3,z1016,z4,z6]),(0,[z49,z51,z8,z3,z4,z6]),(0,[z0,z2,z8,z6,z534,z181]),(0,[z0,z2,z8,z1017,z4,z6]),(0,[z269,z2,z8,z91,z4,z6])],[(0,[z2,z8,z1018,z3,z4,z6]),(0,[z20,z2,z8,z585,z4,z6]),(0,[z269,z207,z8,z3,z4,z6]),(0,[z214,z0,z8,z215,z4,z6])],[(0,[z20,z2,z8,z4,z524,z6]),(0,[z101,z2,z8,z4,z191,z6]),(0,[z2,z8,z3,z4,z6,z1019]),(0,[z2,z8,z3,z14,z6,z429]),(0,[z52,z275,z2,z8,z4,z6]),(0,[z0,z1020,z8,z3,z4,z6]),(0,[z0,z1021,z8,z3,z4,z6]),(0,[z1022,z0,z2,z3,z4,z6])],[(0,[z0,z2,z1023,z3,z4,z6]),(0,[z153,z20,z2,z8,z22,z6]),(0,[z1024,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z1025])],[(0,[z1026,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z1027]),(0,[z0,z1028,z8,z3,z4,z6]),(0,[z161,z0,z2,z8,z100,z4])],[(0,[z11,z8,z152,z73,z3,z6]),(0,[z0,z8,z889,z82,z4,z6]),(0,[z2,z8,z3,z1029,z4,z6]),(0,[z0,z2,z3,z4,z6,z1030]),(0,[z2,z8,z1031,z3,z4,z6])]],
   [[(0,[z1032,z11,z2,z8,z4,z6]),(0,[z11,z139,z8,z3,z4,z6])],[(0,[z2,z8,z3,z1033,z4,z6]),(0,[z433,z0,z2,z8,z6,z534]),(0,[z221,z2,z8,z215,z4,z6])],[(0,[z2,z8,z345,z3,z4,z6]),(0,[z2,z8,z289,z4,z22,z6]),(0,[z0,z24,z8,z70,z4,z6]),(0,[z0,z2,z1034,z3,z4,z6]),(0,[z2,z8,z1035,z3,z4,z6])],[(0,[z11,z2,z8,z3,z185,z6]),(0,[z1036,z2,z8,z3,z4,z6]),(0,[z2,z8,z855,z3,z4,z6])],[(0,[z0,z8,z3,z4,z12,z237]),(0,[z948,z2,z8,z3,z4,z6]),(0,[z2,z341,z75,z3,z4,z6]),(0,[z360,z0,z1,z8,z3,z4])],[(0,[z2,z8,z3,z4,z6,z1037]),(0,[z153,z0,z8,z3,z539,z6]),(0,[z2,z8,z148,z191,z22,z6]),(0,[z0,z8,z3,z1038,z4,z6])],[(0,[z29,z2,z8,z3,z6,z159]),(0,[z170,z278,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z1039]),(0,[z49,z490,z8,z3,z4,z6]),(0,[z0,z2,z1040,z3,z4,z6]),(0,[z936,z207,z8,z3,z4,z6]),(0,[z350,z2,z3,z4,z130,z6])],[(0,[z360,z153,z0,z8,z3,z4]),(0,[z49,z0,z8,z3,z4,z394])],[(0,[z0,z682,z73,z3,z4,z6]),(0,[z1041,z2,z8,z3,z4,z6])],[(0,[z2,z8,z3,z267,z4,z6]),(1,[z2,z8,z3,z4,z754]),(0,[z0,z1042,z8,z3,z4,z6]),(0,[z0,z2,z8,z1043,z4,z6])],[(0,[z1044,z2,z8,z3,z4,z6])],[(0,[z11,z256,z8,z3,z4,z6])],[(0,[z11,z2,z8,z91,z55,z6]),(0,[z155,z2,z3,z268,z4,z6]),(0,[z2,z8,z3,z4,z1045,z6])],[(0,[z0,z2,z1046,z3,z4,z6]),(0,[z0,z28,z48,z3,z4,z6]),(0,[z161,z0,z157,z2,z8,z3]),(0,[z52,z2,z267,z53,z4,z6]),(0,[z1047,z2,z8,z3,z4,z6])],[(0,[z600,z20,z2,z8,z4,z6]),(0,[z161,z0,z236,z8,z3,z4]),(0,[z0,z2,z8,z91,z83,z6]),(0,[z1048,z2,z8,z3,z4,z6])],[(0,[z11,z120,z8,z3,z4,z6]),(0,[z452,z11,z0,z8,z3,z6]),(0,[z170,z110,z354,z3,z4,z6]),(0,[z2,z8,z3,z4,z1049,z6]),(0,[z0,z1050,z8,z3,z4,z6]),(0,[z799,z0,z2,z8,z4,z6]),(0,[z54,z0,z2,z4,z5,z6])]],
   [[(0,[z264,z2,z8,z3,z45,z6]),(0,[z160,z2,z8,z3,z4,z517]),(0,[z2,z8,z1051,z3,z4,z6])],[(0,[z695,z2,z8,z75,z4,z6]),(0,[z2,z21,z75,z163,z4,z6]),(0,[z261,z2,z8,z3,z206,z6]),(0,[z46,z2,z8,z288,z4,z6]),(0,[z0,z2,z8,z1052,z4,z6]),(0,[z0,z409,z73,z3,z4,z6]),(0,[z0,z2,z341,z4,z22,z6]),(0,[z0,z2,z8,z3,z6,z1053])],[(0,[z11,z759,z8,z3,z4,z6]),(0,[z11,z173,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z6,z1054]),(0,[z2,z8,z3,z1055,z4,z6]),(0,[z0,z1021,z8,z4,z123,z6])],[(0,[z8,z3,z4,z195,z1056,z6]),(0,[z2,z8,z3,z4,z1057,z6])],[(0,[z25,z2,z8,z289,z4,z6]),(0,[z29,z2,z8,z3,z185,z6]),(0,[z20,z2,z8,z3,z6,z1058]),(0,[z20,z2,z8,z4,z218,z6])],[],[(0,[z20,z2,z8,z491,z4,z6]),(0,[z2,z8,z227,z75,z4,z6]),(0,[z256,z8,z75,z3,z4,z6]),(0,[z360,z0,z2,z163,z3,z4]),(0,[z0,z2,z8,z3,z1059,z6])],[(0,[z2,z8,z75,z3,z4,z6]),(0,[z46,z44,z2,z8,z3,z6]),(0,[z0,z1060,z8,z3,z4,z6]),(0,[z374,z2,z3,z4,z6,z114])],[(0,[z11,z483,z8,z3,z4,z6]),(0,[z52,z20,z2,z4,z5,z6]),(0,[z2,z8,z1061,z3,z4,z6]),(0,[z2,z8,z75,z3,z732,z6]),(0,[z2,z8,z1062,z284,z4,z6]),(0,[z0,z2,z8,z148,z22,z6])],[(0,[z11,z211,z8,z3,z4,z6]),(0,[z0,z2,z8,z37,z242,z4])],[],[(0,[z50,z256,z8,z3,z4,z6]),(0,[z490,z8,z3,z4,z12,z6]),(0,[z2,z8,z3,z4,z6,z1063]),(0,[z0,z116,z61,z3,z96,z6]),(0,[z0,z1064,z165,z8,z4,z6]),(0,[z737,z54,z2,z8,z4,z6]),(0,[z1065,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z1066,z4,z6]),(0,[z2,z8,z100,z4,z203,z384])],[(0,[z178,z2,z8,z4,z203,z6]),(0,[z0,z48,z488,z3,z4,z6]),(0,[z20,z8,z1067,z3,z4,z6]),(0,[z153,z20,z8,z3,z254,z6]),(0,[z1068,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z1069,z4,z6]),(0,[z153,z0,z8,z3,z444,z6])],[(0,[z360,z11,z2,z8,z3,z4]),(0,[z11,z8,z303,z3,z4,z6]),(0,[z141,z11,z2,z8,z4,z169]),(0,[z0,z2,z8,z1070,z3,z4]),(0,[z29,z2,z8,z91,z55,z6]),(0,[z0,z2,z8,z1071,z4,z6]),(0,[z13,z2,z8,z3,z4,z255]),(0,[z275,z2,z21,z8,z4,z6])],[(0,[z355,z11,z8,z3,z4,z6]),(0,[z0,z2,z1072,z3,z4,z6]),(0,[z2,z882,z79,z3,z4,z6]),(0,[z0,z535,z48,z8,z4,z6]),(0,[z0,z207,z21,z163,z4,z6]),(0,[z141,z0,z2,z8,z4,z638]),(0,[z39,z431,z0,z2,z3,z36])],[(0,[z51,z8,z26,z3,z4,z6]),(0,[z0,z162,z3,z4,z6,z566]),(0,[z0,z2,z8,z168,z3,z6]),(0,[z39,z0,z2,z8,z3,z36])]],
   [[(0,[z465,z2,z8,z3,z373,z6]),(0,[z20,z2,z8,z801,z4,z6]),(0,[z141,z20,z2,z8,z4,z203]),(0,[z0,z165,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z1073]),(0,[z31,z0,z2,z620,z3,z6])],[(0,[z11,z2,z8,z263,z4,z6]),(0,[z0,z2,z1074,z3,z4,z6]),(0,[z33,z704,z2,z3,z4,z6]),(0,[z306,z20,z2,z8,z4,z6]),(0,[z20,z2,z8,z263,z4,z6]),(0,[z301,z20,z8,z3,z4,z6]),(0,[z144,z2,z8,z37,z4,z6]),(0,[z2,z8,z3,z4,z1075,z6]),(0,[z86,z0,z401,z8,z3,z4]),(0,[z1076,z2,z8,z3,z4,z6])],[(0,[z153,z11,z8,z3,z47,z6]),(0,[z360,z0,z1,z3,z4,z6]),(0,[z0,z401,z8,z3,z6,z521])],[(0,[z29,z759,z8,z3,z4,z6]),(0,[z1077,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z4,z102,z6]),(0,[z2,z8,z4,z1078,z102,z6]),(0,[z0,z2,z8,z1079,z4,z6]),(0,[z39,z221,z2,z8,z3,z36])],[(0,[z49,z29,z8,z3,z4,z76]),(0,[z1080,z2,z8,z3,z4,z6]),(0,[z1081,z2,z8,z4,z6,z9]),(0,[z161,z2,z8,z3,z4,z191]),(0,[z2,z8,z3,z4,z6,z1082])],[(0,[z11,z278,z8,z3,z4,z6]),(0,[z20,z278,z8,z3,z4,z6]),(0,[z20,z2,z257,z3,z4,z6]),(0,[z0,z2,z8,z3,z6,z1083]),(0,[z2,z8,z3,z4,z1084,z6]),(0,[z57,z0,z401,z8,z3,z6]),(0,[z1085,z2,z8,z3,z4,z6]),(0,[z161,z0,z2,z3,z4,z130]),(0,[z141,z210,z2,z8,z4,z6]),(0,[z1086,z2,z8,z3,z4,z6])],[(0,[z108,z11,z2,z8,z3,z6]),(0,[z301,z110,z8,z3,z4,z6]),(0,[z0,z1087,z8,z3,z4,z6]),(0,[z177,z0,z2,z4,z6,z181]),(0,[z1088,z2,z8,z3,z4,z6]),(0,[z153,z0,z8,z609,z3,z6]),(0,[z108,z0,z8,z3,z12,z6]),(0,[z1000,z2,z8,z4,z6,z125]),(0,[z0,z2,z8,z3,z6,z521]),(0,[z1089,z2,z8,z3,z4,z6]),(0,[z0,z8,z3,z4,z770,z6]),(0,[z0,z2,z8,z4,z1090,z6]),(0,[z0,z2,z3,z1091,z4,z6]),(0,[z141,z0,z2,z8,z168,z4])],[(0,[z153,z11,z8,z3,z373,z6]),(0,[z0,z1092,z8,z3,z4,z6])],[(0,[z20,z2,z8,z725,z4,z6]),(0,[z2,z8,z3,z4,z34,z16]),(0,[z0,z2,z3,z4,z1093,z6]),(0,[z54,z0,z2,z8,z6,z521]),(0,[z850,z8,z3,z4,z6,z439])],[(0,[z155,z20,z2,z8,z4,z6]),(0,[z1094,z2,z8,z3,z4,z6]),(0,[z153,z8,z3,z328,z254,z6]),(1,[z886,z8,z3,z4,z6])],[(0,[z11,z2,z8,z37,z4,z6]),(0,[z475,z8,z75,z3,z4,z6]),(0,[z57,z0,z2,z8,z6,z9])],[(0,[z54,z11,z2,z8,z4,z6]),(0,[z2,z8,z3,z1095,z4,z6]),(0,[z0,z24,z548,z8,z4,z6]),(0,[z2,z8,z1096,z3,z4,z6])],[(0,[z11,z2,z8,z4,z6,z366]),(0,[z11,z8,z3,z4,z329,z6]),(0,[z0,z1097,z8,z3,z4,z6])],[(0,[z2,z8,z79,z288,z4,z6]),(0,[z2,z8,z75,z3,z6,z357]),(0,[z1098,z0,z8,z3,z4,z6]),(0,[z374,z0,z2,z4,z22,z6]),(0,[z0,z1099,z8,z3,z4,z6]),(0,[z1100,z2,z8,z3,z4,z6])],[(0,[z29,z8,z303,z3,z4,z6]),(0,[z20,z2,z8,z4,z636,z6]),(0,[z1101,z2,z8,z3,z4,z6]),(0,[z2,z8,z1102,z3,z4,z6]),(0,[z2,z8,z3,z1103,z4,z6])],[(0,[z11,z2,z1104,z3,z4,z6]),(0,[z1105,z0,z2,z8,z3,z6]),(0,[z0,z2,z8,z1106,z4,z6]),(0,[z0,z28,z535,z2,z4,z6]),(0,[z0,z1107,z8,z3,z4,z6]),(0,[z0,z8,z4,z1108,z123,z6]),(0,[z1109,z2,z8,z3,z4,z6]),(1,[z0,z2,z8,z4,z993]),(0,[z39,z214,z0,z8,z3,z36])]],
   [[(0,[z120,z2,z8,z4,z22,z6]),(0,[z2,z8,z37,z1110,z4,z6]),(0,[z2,z8,z284,z4,z223,z6])],[(0,[z0,z2,z3,z4,z6,z428]),(0,[z286,z20,z2,z8,z4,z6]),(0,[z0,z2,z8,z1111,z3,z6]),(0,[z1112,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z3,z6,z534]),(0,[z452,z0,z2,z8,z3,z6]),(0,[z1113,z2,z8,z3,z4,z6]),(0,[z0,z87,z8,z3,z4,z12]),(0,[z2,z8,z3,z4,z1114,z6]),(0,[z747,z2,z8,z3,z4,z6]),(0,[z0,z298,z2,z8,z22,z6])],[(0,[z1115,z2,z8,z3,z4,z6]),(0,[z11,z8,z334,z3,z4,z6]),(0,[z29,z2,z8,z263,z4,z6]),(0,[z58,z2,z8,z3,z156,z6]),(0,[z57,z54,z0,z2,z8,z6]),(0,[z161,z0,z2,z8,z4,z169]),(0,[z141,z131,z2,z8,z4,z6])],[(0,[z11,z25,z8,z26,z4,z6]),(0,[z11,z8,z3,z4,z337,z6]),(0,[z11,z8,z3,z4,z335,z6]),(0,[z2,z317,z8,z3,z4,z6]),(0,[z20,z2,z8,z641,z4,z6]),(0,[z29,z2,z8,z1116,z4,z6]),(0,[z0,z2,z8,z1117,z4,z6]),(0,[z2,z8,z3,z4,z1118,z6]),(0,[z49,z0,z535,z8,z4,z6]),(0,[z86,z250,z2,z3,z4,z6]),(0,[z0,z1119,z2,z8,z4,z6])],[(0,[z401,z8,z75,z3,z4,z6]),(0,[z1120,z2,z8,z3,z4,z6]),(0,[z0,z1121,z2,z3,z4,z6]),(0,[z131,z2,z8,z3,z6,z159])],[(0,[z25,z2,z8,z179,z4,z6]),(0,[z278,z8,z3,z4,z34,z6]),(0,[z0,z2,z8,z3,z1122,z6]),(0,[z52,z0,z236,z8,z4,z6]),(0,[z2,z8,z1123,z3,z4,z6])],[(0,[z107,z29,z8,z3,z4,z6]),(0,[z11,z8,z345,z3,z4,z6]),(0,[z0,z2,z8,z3,z1124,z6]),(0,[z987,z2,z8,z3,z4,z6]),(0,[z1125,z2,z8,z3,z4,z6]),(0,[z0,z8,z4,z6,z43,z9]),(0,[z18,z0,z2,z3,z4,z453]),(0,[z0,z8,z1126,z3,z4,z6])],[(0,[z11,z48,z73,z3,z4,z6]),(0,[z20,z8,z3,z4,z6,z1127]),(0,[z0,z771,z8,z3,z4,z6]),(0,[z0,z2,z215,z4,z6,z126])],[(0,[z20,z2,z8,z3,z6,z159]),(0,[z0,z48,z8,z3,z27,z6]),(0,[z747,z2,z8,z193,z4,z6])],[(0,[z20,z2,z8,z578,z4,z6]),(0,[z0,z2,z8,z4,z203,z635]),(0,[z161,z2,z8,z75,z3,z4]),(0,[z1128,z2,z8,z3,z4,z6])],[(0,[z0,z8,z3,z4,z195,z453])],[(0,[z153,z11,z8,z3,z4,z6]),(0,[z29,z2,z8,z37,z4,z6]),(0,[z1129,z0,z2,z8,z4,z6]),(0,[z20,z2,z8,z3,z1130,z6]),(0,[z2,z8,z3,z4,z1056,z6]),(0,[z0,z2,z8,z4,z6,z993]),(0,[z1131,z2,z8,z3,z4,z6])],[(0,[z11,z319,z8,z3,z4,z6]),(0,[z1132,z0,z2,z8,z4,z6])],[(0,[z11,z2,z8,z284,z4,z6]),(0,[z0,z2,z8,z1133,z4,z6]),(0,[z29,z2,z8,z1134,z4,z6]),(0,[z29,z2,z8,z4,z6,z366]),(0,[z20,z2,z8,z284,z4,z6]),(0,[z1135,z0,z2,z3,z4,z6]),(0,[z2,z8,z3,z1136,z4,z6])],[(0,[z161,z20,z2,z8,z4,z22]),(0,[z269,z2,z21,z163,z4,z6]),(0,[z1137,z2,z8,z3,z4,z6])],[(0,[z178,z540,z8,z3,z4,z6]),(0,[z0,z1,z3,z4,z642,z6]),(0,[z0,z2,z8,z4,z6,z1138]),(0,[z153,z0,z2,z8,z83,z6]),(0,[z0,z2,z8,z3,z1139,z6]),(0,[z86,z0,z401,z3,z4,z6]),(0,[z822,z54,z2,z8,z4,z6]),(0,[z0,z1140,z8,z3,z4,z6]),(0,[z1141,z2,z8,z3,z4,z6])]],
   [[(0,[z11,z219,z2,z8,z4,z6]),(0,[z0,z8,z3,z4,z6,z591]),(0,[z20,z219,z2,z8,z4,z6]),(0,[z0,z2,z61,z3,z1142,z6]),(1,[z141,z0,z2,z8,z168]),(0,[z1143,z0,z2,z8,z4,z6])],[(0,[z11,z8,z37,z73,z4,z6]),(0,[z360,z11,z8,z73,z3,z4]),(0,[z2,z8,z3,z4,z1144,z6])],[(0,[z58,z44,z2,z8,z3,z6]),(0,[z0,z2,z1145,z8,z3,z6]),(1,[z0,z2,z8,z844,z6])],[(0,[z2,z8,z3,z1146,z4,z6]),(0,[z153,z11,z61,z8,z3,z6]),(0,[z2,z8,z3,z4,z1008,z6]),(0,[z0,z2,z8,z3,z1147,z6]),(0,[z374,z20,z2,z3,z4,z6]),(0,[z425,z0,z73,z3,z4,z6]),(0,[z1148,z2,z8,z3,z4,z6]),(0,[z1149,z2,z8,z3,z4,z6]),(0,[z0,z2,z1150,z3,z4,z6])],[(0,[z74,z2,z8,z3,z4,z577]),(0,[z29,z8,z3,z4,z336,z6]),(0,[z20,z2,z8,z4,z659,z6]),(0,[z2,z8,z3,z4,z6,z384]),(0,[z0,z25,z8,z4,z195,z6]),(0,[z0,z2,z8,z3,z1151,z6]),(0,[z0,z1152,z8,z3,z4,z6])],[(0,[z178,z8,z73,z3,z4,z6]),(0,[z1153,z2,z8,z3,z4,z6]),(0,[z962,z2,z8,z4,z102,z6]),(0,[z1154,z2,z8,z3,z4,z6]),(0,[z1155,z2,z8,z3,z4,z6])],[(0,[z278,z8,z79,z3,z4,z6]),(0,[z20,z2,z8,z3,z185,z6]),(0,[z18,z0,z24,z2,z4,z6]),(0,[z141,z0,z207,z8,z4,z6]),(0,[z1156,z2,z8,z3,z4,z6]),(0,[z2,z8,z1157,z3,z4,z6])],[(0,[z2,z8,z3,z4,z6,z1158]),(0,[z2,z397,z79,z3,z4,z6]),(0,[z452,z52,z0,z2,z3,z6])],[(0,[z433,z2,z8,z4,z34,z6]),(0,[z360,z0,z24,z8,z3,z4]),(0,[z0,z2,z1159,z3,z4,z6]),(0,[z8,z3,z4,z6,z43,z202])],[(0,[z29,z2,z8,z3,z1160,z6]),(0,[z307,z2,z8,z3,z4,z90]),(0,[z101,z2,z8,z75,z4,z6]),(0,[z0,z2,z8,z4,z6,z1161]),(0,[z153,z0,z219,z8,z4,z6]),(0,[z360,z0,z2,z8,z37,z4]),(0,[z2,z1162,z8,z3,z4,z6]),(0,[z0,z236,z3,z4,z130,z6]),(0,[z2,z8,z1163,z3,z4,z6]),(0,[z0,z2,z8,z3,z1053,z36])],[(0,[z11,z73,z163,z3,z4,z6]),(0,[z0,z2,z1164,z3,z4,z6]),(0,[z0,z1165,z8,z3,z4,z6]),(0,[z2,z8,z1166,z3,z4,z6]),(0,[z0,z1,z586,z3,z4,z6]),(0,[z0,z2,z8,z1167,z4,z6])],[(0,[z599,z2,z78,z3,z4,z6]),(0,[z2,z8,z142,z3,z283,z6]),(0,[z158,z28,z2,z3,z4,z6]),(0,[z0,z1168,z8,z3,z4,z6]),(0,[z52,z249,z2,z8,z4,z6]),(0,[z0,z1169,z8,z3,z4,z6])],[(0,[z2,z8,z3,z45,z206,z6]),(0,[z0,z1170,z8,z3,z4,z6]),(0,[z2,z8,z288,z4,z34,z6]),(0,[z1171,z219,z2,z8,z4,z6]),(0,[z249,z2,z21,z8,z4,z6])],[(0,[z214,z29,z8,z3,z4,z6]),(0,[z2,z8,z3,z14,z295,z6]),(0,[z2,z8,z75,z4,z6,z125]),(0,[z490,z48,z8,z3,z4,z6]),(0,[z805,z8,z609,z3,z4,z6]),(0,[z54,z2,z8,z4,z6,z202])],[(0,[z29,z2,z8,z284,z4,z6]),(0,[z69,z2,z8,z3,z258,z6]),(0,[z0,z2,z3,z4,z6,z1172]),(0,[z1173,z2,z8,z3,z4,z6]),(0,[z1174,z2,z8,z3,z4,z6]),(0,[z0,z8,z215,z4,z6,z35])],[(0,[z20,z2,z8,z91,z55,z6]),(0,[z452,z0,z8,z26,z3,z6]),(0,[z0,z24,z2,z8,z185,z6]),(0,[z0,z8,z3,z4,z12,z721])]],
   [[(0,[z2,z8,z1175,z3,z4,z6]),(0,[z2,z8,z4,z203,z6,z831]),(0,[z1176,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z6,z1177]),(0,[z2,z8,z345,z242,z3,z4]),(0,[z0,z8,z73,z284,z4,z6])],[(0,[z11,z8,z3,z379,z4,z6]),(0,[z11,z8,z284,z94,z4,z6]),(0,[z11,z8,z3,z4,z285,z6]),(0,[z275,z2,z8,z3,z4,z6]),(0,[z490,z2,z8,z3,z4,z6]),(0,[z2,z1178,z8,z3,z4,z6]),(0,[z20,z2,z8,z672,z4,z6]),(1,[z2,z8,z3,z1122,z6]),(0,[z0,z24,z8,z334,z4,z6]),(0,[z1101,z2,z8,z227,z4,z6]),(0,[z0,z401,z8,z4,z6,z9])],[(0,[z1179,z2,z8,z3,z4,z6]),(0,[z1180,z2,z8,z3,z4,z6]),(0,[z0,z8,z3,z4,z1181,z6]),(0,[z57,z0,z8,z3,z6,z43]),(0,[z0,z2,z3,z4,z130,z453])],[(0,[z141,z20,z2,z8,z4,z6]),(0,[z256,z433,z0,z8,z4,z6]),(0,[z0,z8,z949,z3,z4,z6])],[(0,[z0,z1182,z8,z3,z4,z6]),(0,[z1183,z0,z2,z8,z3,z6]),(0,[z1184,z0,z2,z8,z3,z4])],[(0,[z0,z2,z8,z91,z258,z6]),(0,[z93,z8,z73,z3,z4,z6]),(0,[z2,z8,z1185,z3,z4,z6]),(0,[z86,z54,z0,z2,z4,z6]),(0,[z414,z2,z8,z100,z4,z203])],[(0,[z1186,z2,z8,z3,z4,z6]),(0,[z1187,z0,z2,z8,z4,z6]),(0,[z24,z8,z68,z82,z4,z6]),(0,[z1188,z2,z8,z3,z4,z6])],[(0,[z11,z8,z3,z4,z12,z6])],[(0,[z11,z599,z8,z3,z4,z6]),(0,[z153,z0,z24,z8,z22,z6]),(0,[z1189,z2,z8,z3,z4,z6]),(0,[z153,z0,z8,z3,z195,z6]),(0,[z18,z0,z2,z3,z4,z6]),(0,[z1190,z2,z8,z3,z4,z6])],[(0,[z11,z2,z8,z296,z4,z6]),(0,[z20,z2,z8,z296,z4,z6]),(0,[z20,z2,z21,z8,z4,z6]),(0,[z101,z2,z8,z4,z6,z384]),(0,[z0,z2,z8,z3,z1191,z4]),(0,[z1192,z2,z8,z3,z4,z6])],[(0,[z11,z389,z8,z3,z4,z6]),(0,[z2,z8,z3,z84,z206,z6]),(0,[z39,z20,z2,z8,z3,z36]),(0,[z25,z8,z26,z75,z4,z6]),(0,[z8,z75,z3,z1193,z4,z6]),(0,[z0,z28,z2,z3,z4,z6])],[(0,[z1194,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z613,z4,z6]),(0,[z1195,z2,z8,z3,z4,z6]),(0,[z31,z0,z2,z3,z381,z6]),(0,[z0,z8,z3,z4,z6,z1196]),(0,[z1197,z0,z8,z3,z4,z6]),(0,[z2,z8,z4,z6,z366,z92])],[(0,[z86,z49,z11,z8,z3,z4]),(0,[z0,z8,z152,z609,z3,z6]),(0,[z0,z8,z3,z4,z195,z6]),(0,[z158,z535,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z6,z1198]),(0,[z0,z2,z8,z3,z4,z993])],[(0,[z80,z2,z8,z4,z6,z105]),(0,[z1199,z2,z8,z3,z4,z6]),(0,[z2,z3,z4,z6,z114,z342])],[(0,[z2,z8,z3,z4,z328,z6]),(0,[z256,z13,z8,z3,z4,z6]),(0,[z1200,z401,z8,z3,z4,z6])],[(0,[z11,z270,z8,z3,z4,z6]),(0,[z2,z8,z296,z200,z4,z6]),(0,[z52,z20,z2,z73,z4,z6]),(0,[z1201,z0,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z1202,z6]),(0,[z2,z8,z1203,z3,z4,z6]),(0,[z1204,z2,z8,z3,z4,z6])]],
   [[(0,[z20,z8,z303,z3,z4,z6]),(0,[z20,z2,z8,z91,z22,z6]),(0,[z44,z2,z8,z3,z4,z6]),(0,[z0,z2,z37,z257,z4,z6]),(0,[z52,z0,z2,z300,z4,z6]),(0,[z0,z2,z8,z3,z4,z1205]),(0,[z0,z2,z21,z4,z6,z375])],[(0,[z20,z2,z498,z8,z4,z6]),(0,[z52,z20,z2,z96,z4,z6]),(0,[z177,z13,z2,z3,z4,z6]),(0,[z0,z1,z949,z3,z4,z6])],[(0,[z1200,z2,z8,z3,z4,z6]),(0,[z11,z236,z8,z3,z4,z6]),(0,[z0,z2,z8,z1206,z4,z6]),(0,[z20,z2,z8,z4,z6,z623]),(0,[z153,z51,z8,z3,z4,z6]),(0,[z1207,z0,z2,z8,z4,z6])],[(0,[z470,z11,z8,z3,z4,z6]),(0,[z52,z0,z2,z53,z4,z6]),(0,[z0,z1208,z8,z3,z4,z6]),(0,[z1209,z2,z8,z3,z4,z6])],[(0,[z11,z219,z8,z73,z4,z6]),(0,[z0,z1210,z2,z3,z4,z6]),(0,[z314,z29,z8,z3,z4,z6]),(0,[z1,z345,z73,z3,z4,z6]),(0,[z0,z207,z8,z4,z203,z6]),(0,[z459,z8,z609,z3,z4,z6]),(0,[z1211,z0,z2,z3,z4,z6])],[(0,[z0,z2,z8,z1212,z4,z6])],[(0,[z2,z8,z289,z75,z4,z6]),(0,[z2,z8,z3,z4,z34,z271]),(0,[z256,z0,z8,z4,z6,z181]),(0,[z0,z2,z4,z6,z181,z428]),(0,[z0,z475,z8,z91,z4,z6])],[(0,[z1213,z2,z8,z3,z4,z6]),(0,[z170,z2,z309,z3,z4,z6]),(0,[z986,z20,z8,z3,z4,z6]),(0,[z86,z20,z2,z3,z4,z103]),(0,[z0,z8,z3,z4,z12,z391]),(0,[z2,z8,z3,z4,z1078,z6]),(0,[z782,z0,z2,z8,z4,z6]),(0,[z1214,z2,z8,z3,z4,z6])],[(0,[z2,z8,z1062,z3,z4,z6]),(0,[z1215,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z1216,z4,z6]),(0,[z1217,z2,z8,z3,z4,z6]),(0,[z1218,z2,z8,z3,z4,z6]),(0,[z39,z2,z8,z3,z92,z36])],[(0,[z374,z0,z2,z168,z3,z6])],[(0,[z28,z29,z2,z3,z4,z6]),(0,[z29,z2,z8,z296,z4,z6]),(0,[z86,z0,z484,z2,z3,z4]),(0,[z2,z8,z3,z4,z6,z1219]),(0,[z0,z1220,z165,z8,z4,z6])],[(0,[z11,z2,z8,z3,z4,z453]),(0,[z58,z2,z8,z3,z373,z6]),(0,[z107,z8,z3,z4,z223,z6]),(0,[z0,z535,z2,z8,z4,z6]),(0,[z1221,z2,z8,z3,z4,z6]),(0,[z1222,z2,z8,z3,z4,z6]),(0,[z1223,z2,z8,z3,z4,z6])],[(0,[z177,z2,z3,z4,z206,z6]),(0,[z0,z2,z8,z4,z6,z1224])],[(0,[z11,z8,z417,z3,z4,z6]),(0,[z107,z8,z3,z4,z6,z226]),(0,[z20,z2,z8,z37,z4,z6]),(0,[z2,z8,z148,z75,z22,z6]),(0,[z58,z8,z3,z336,z206,z6]),(0,[z360,z0,z162,z8,z3,z4]),(0,[z2,z8,z3,z4,z1225,z6]),(0,[z0,z3,z4,z195,z130,z6])],[(0,[z0,z2,z8,z778,z4,z6]),(0,[z2,z8,z3,z56,z4,z6]),(0,[z1226,z2,z8,z3,z4,z6]),(0,[z0,z8,z3,z4,z6,z1227]),(1,[z86,z0,z401,z3,z4]),(0,[z0,z2,z8,z83,z4,z6]),(0,[z40,z2,z8,z83,z4,z6]),(0,[z1228,z2,z8,z215,z4,z6])],[(0,[z18,z20,z2,z8,z4,z6]),(0,[z20,z2,z8,z4,z6,z366]),(0,[z0,z2,z8,z3,z4,z1229])]],
   [[(0,[z29,z270,z8,z3,z4,z6]),(0,[z261,z13,z2,z8,z3,z6]),(0,[z433,z0,z8,z4,z6,z591]),(0,[z1230,z2,z8,z3,z4,z6]),(0,[z1231,z2,z8,z3,z4,z6]),(0,[z0,z1232,z2,z8,z4,z6]),(0,[z0,z28,z2,z3,z6,z357])],[(0,[z29,z2,z8,z4,z123,z6]),(0,[z46,z2,z8,z3,z570,z6]),(0,[z360,z0,z165,z8,z3,z4]),(0,[z52,z0,z165,z3,z4,z6])],[(0,[z11,z2,z8,z4,z1233,z6]),(0,[z52,z20,z2,z162,z4,z6]),(0,[z0,z2,z8,z1234,z4,z6]),(0,[z108,z2,z8,z3,z6,z248]),(0,[z87,z8,z3,z4,z12,z226])],[(0,[z374,z11,z2,z3,z4,z6]),(0,[z278,z8,z75,z3,z4,z6]),(0,[z0,z8,z609,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1235]),(0,[z0,z8,z1236,z3,z4,z6]),(0,[z0,z2,z8,z3,z1237,z6]),(0,[z0,z2,z8,z3,z6,z1238])],[(0,[z2,z8,z3,z4,z1239,z6]),(0,[z161,z29,z2,z8,z3,z4]),(0,[z170,z2,z3,z4,z6,z276]),(0,[z374,z2,z75,z3,z4,z6]),(0,[z0,z2,z3,z4,z130,z6])],[(0,[z24,z8,z75,z82,z4,z6]),(0,[z0,z8,z4,z6,z181,z591]),(0,[z108,z0,z2,z8,z6,z125]),(0,[z2,z8,z227,z4,z393,z6]),(0,[z86,z0,z3,z4,z43,z103]),(0,[z2,z8,z3,z4,z6,z1240])],[(0,[z2,z8,z3,z1241,z4,z6]),(0,[z11,z8,z3,z4,z336,z6]),(0,[z20,z25,z8,z26,z4,z6]),(0,[z20,z8,z3,z4,z336,z6]),(0,[z275,z2,z8,z4,z22,z6]),(0,[z0,z8,z3,z6,z43,z521])],[(0,[z11,z8,z3,z4,z1008,z6]),(0,[z1242,z2,z8,z3,z4,z6]),(0,[z1243,z0,z2,z8,z3,z6]),(0,[z1244,z2,z8,z3,z4,z6])],[(0,[z11,z418,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z765,z6]),(0,[z31,z0,z2,z468,z3,z6]),(0,[z49,z0,z8,z4,z125,z76]),(0,[z86,z0,z2,z3,z4,z588]),(0,[z1197,z44,z8,z3,z4,z6])],[(0,[z0,z2,z8,z3,z767,z6]),(0,[z0,z2,z8,z1245,z4,z6]),(0,[z932,z165,z8,z3,z4,z6]),(0,[z0,z2,z8,z100,z83,z4])],[(0,[z0,z475,z8,z3,z4,z6]),(0,[z210,z2,z8,z91,z55,z6])],[(0,[z11,z225,z8,z3,z4,z6]),(0,[z11,z8,z3,z4,z6,z1158]),(0,[z0,z1246,z8,z3,z4,z6])],[(0,[z29,z2,z8,z3,z4,z453]),(0,[z2,z110,z382,z3,z4,z6]),(0,[z2,z8,z75,z4,z102,z6]),(0,[z2,z8,z1247,z3,z4,z6])],[(0,[z301,z8,z3,z4,z6,z105]),(0,[z2,z8,z37,z345,z4,z6]),(0,[z0,z24,z311,z8,z4,z6])],[(0,[z28,z2,z3,z4,z6,z248]),(0,[z0,z2,z8,z4,z1248,z6]),(0,[z1249,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z740])],[(0,[z11,z48,z162,z3,z4,z6]),(0,[z50,z2,z8,z3,z4,z562]),(0,[z2,z8,z3,z4,z1250,z6]),(0,[z20,z2,z8,z3,z1251,z6]),(0,[z20,z48,z162,z3,z4,z6]),(0,[z275,z2,z341,z3,z4,z6])]],
   [[(0,[z8,z179,z3,z94,z4,z6]),(0,[z11,z605,z8,z3,z4,z6]),(0,[z249,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z4,z6,z1252]),(0,[z20,z2,z8,z649,z4,z6]),(0,[z31,z52,z20,z2,z4,z6]),(0,[z207,z8,z75,z3,z4,z6]),(0,[z0,z1253,z2,z8,z4,z6]),(0,[z275,z2,z8,z91,z4,z6]),(0,[z1254,z2,z8,z3,z4,z6]),(1,[z0,z2,z3,z1142,z6])],[(0,[z256,z261,z0,z8,z3,z6]),(0,[z0,z2,z4,z6,z125,z353]),(0,[z0,z535,z2,z8,z6,z357]),(0,[z1255,z0,z2,z3,z4,z6]),(0,[z161,z0,z8,z3,z4,z195]),(0,[z0,z2,z8,z100,z4,z196])],[(0,[z11,z8,z354,z3,z4,z6]),(0,[z20,z8,z354,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z831]),(0,[z177,z332,z2,z3,z4,z6])],[(0,[z1256,z2,z8,z3,z4,z6]),(0,[z20,z403,z2,z8,z4,z6]),(0,[z51,z8,z73,z3,z4,z6]),(0,[z1257,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z1258,z4,z6]),(0,[z0,z1259,z8,z3,z4,z6])],[(0,[z49,z178,z8,z3,z4,z6]),(0,[z144,z2,z8,z3,z4,z6]),(0,[z1260,z0,z8,z3,z4,z6]),(0,[z1261,z2,z8,z3,z4,z6]),(0,[z584,z52,z0,z2,z4,z6]),(0,[z269,z2,z8,z4,z203,z6])],[(0,[z2,z8,z3,z4,z838,z6]),(0,[z0,z2,z8,z3,z4,z721])],[(0,[z219,z2,z8,z75,z4,z6]),(0,[z2,z8,z753,z3,z4,z6]),(0,[z25,z376,z8,z26,z4,z6]),(0,[z52,z0,z2,z423,z4,z6]),(0,[z18,z350,z2,z3,z4,z6])],[(0,[z0,z1262,z8,z3,z4,z6]),(1,[z161,z20,z2,z8,z4]),(0,[z360,z0,z8,z3,z4,z76]),(0,[z2,z8,z3,z4,z6,z1263]),(1,[z49,z0,z28,z3,z4])],[(0,[z178,z2,z8,z179,z4,z6]),(0,[z33,z80,z2,z8,z4,z6]),(0,[z52,z0,z2,z426,z4,z6]),(0,[z0,z2,z8,z3,z4,z1264]),(0,[z46,z2,z8,z3,z1122,z6]),(0,[z0,z766,z2,z8,z3,z6])],[(0,[z11,z401,z8,z3,z4,z6]),(0,[z0,z2,z8,z1265,z4,z6]),(0,[z0,z1266,z8,z3,z4,z6]),(0,[z120,z8,z26,z3,z4,z6]),(0,[z20,z207,z21,z8,z4,z6]),(0,[z20,z401,z8,z3,z4,z6]),(0,[z178,z24,z8,z82,z4,z6]),(0,[z57,z0,z2,z8,z3,z6]),(0,[z0,z2,z8,z3,z1142,z6])],[(0,[z176,z2,z8,z3,z4,z216]),(0,[z20,z2,z8,z70,z4,z6]),(0,[z2,z8,z75,z3,z6,z534]),(0,[z2,z8,z437,z288,z4,z6]),(0,[z2,z8,z3,z4,z1267,z6]),(0,[z1268,z2,z8,z3,z4,z6]),(0,[z1269,z2,z8,z3,z4,z6]),(0,[z1270,z2,z8,z3,z4,z6]),(0,[z0,z2,z3,z1271,z4,z6]),(0,[z0,z8,z3,z4,z6,z1272]),(0,[z431,z0,z2,z215,z4,z6])],[(0,[z0,z2,z815,z3,z4,z6]),(0,[z256,z29,z8,z3,z4,z6]),(0,[z49,z93,z8,z3,z4,z6]),(0,[z108,z0,z28,z2,z3,z6])],[(0,[z178,z2,z8,z519,z4,z6]),(0,[z0,z8,z1273,z3,z4,z6]),(0,[z2,z8,z3,z1274,z4,z6]),(0,[z490,z2,z8,z3,z27,z6]),(0,[z1275,z2,z8,z3,z4,z6])],[(0,[z11,z2,z8,z3,z4,z6]),(0,[z20,z2,z8,z3,z4,z6]),(0,[z33,z2,z494,z3,z4,z6]),(0,[z0,z2,z8,z856,z4,z6]),(0,[z1276,z0,z2,z8,z4,z6]),(0,[z433,z0,z2,z4,z6,z428]),(0,[z52,z0,z2,z4,z130,z6]),(0,[z1277,z2,z8,z3,z4,z6]),(0,[z161,z0,z2,z8,z83,z4])],[(0,[z49,z8,z179,z3,z4,z6]),(0,[z1278,z0,z2,z3,z4,z6]),(0,[z2,z21,z8,z289,z4,z6]),(0,[z177,z29,z2,z3,z4,z6]),(0,[z818,z535,z2,z8,z4,z6]),(1,[z161,z0,z2,z8,z148])],[(0,[z11,z48,z3,z4,z5,z6]),(0,[z153,z11,z8,z3,z254,z6]),(0,[z376,z2,z8,z3,z4,z6]),(0,[z360,z107,z0,z8,z3,z4]),(0,[z0,z535,z8,z73,z4,z6])]],
   [[(0,[z1279,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z1280,z4,z6]),(0,[z0,z28,z2,z4,z6,z125]),(0,[z52,z0,z303,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z1281])],[(0,[z0,z8,z3,z4,z1282,z6]),(0,[z2,z8,z75,z398,z4,z6]),(0,[z8,z3,z4,z336,z223,z6]),(0,[z158,z8,z73,z3,z4,z6]),(0,[z2,z8,z3,z4,z1283,z6]),(0,[z0,z2,z8,z91,z415,z6]),(0,[z2,z8,z4,z6,z202,z9]),(0,[z1284,z2,z8,z3,z4,z6])],[(0,[z599,z278,z8,z3,z4,z6]),(0,[z54,z2,z8,z75,z4,z6]),(0,[z0,z162,z949,z3,z4,z6]),(0,[z153,z149,z8,z3,z4,z6]),(0,[z49,z0,z8,z284,z4,z6]),(0,[z1285,z2,z8,z3,z4,z6])],[(0,[z29,z8,z354,z3,z4,z6]),(0,[z2,z8,z3,z4,z393,z6]),(0,[z2,z8,z3,z1286,z4,z6]),(0,[z2,z8,z3,z1287,z4,z6]),(0,[z793,z0,z2,z8,z3,z6])],[(0,[z18,z2,z3,z4,z191,z6]),(0,[z0,z2,z8,z100,z4,z203])],[(0,[z2,z8,z75,z3,z27,z6]),(0,[z0,z535,z8,z4,z12,z6]),(0,[z1011,z0,z8,z303,z3,z6]),(0,[z39,z0,z2,z8,z3,z419]),(0,[z0,z2,z3,z96,z1142,z6])],[(0,[z432,z2,z494,z3,z4,z6]),(0,[z1288,z0,z2,z8,z3,z6]),(0,[z20,z2,z8,z522,z4,z6])],[(0,[z86,z11,z2,z3,z4,z103]),(0,[z2,z8,z242,z75,z3,z4]),(0,[z2,z8,z91,z75,z55,z6]),(0,[z0,z48,z422,z3,z4,z6]),(0,[z49,z0,z8,z3,z357,z76]),(0,[z39,z0,z2,z8,z263,z36])],[(0,[z266,z2,z8,z3,z138,z6]),(0,[z20,z2,z8,z30,z4,z6]),(0,[z86,z2,z75,z3,z4,z103]),(0,[z360,z0,z2,z8,z152,z3]),(0,[z0,z2,z8,z4,z6,z9]),(0,[z86,z0,z2,z3,z521,z103]),(0,[z1289,z2,z8,z3,z4,z6])],[(0,[z160,z2,z8,z3,z4,z216]),(0,[z0,z2,z888,z3,z4,z6]),(0,[z20,z2,z8,z456,z4,z6]),(0,[z1171,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z4,z1290,z6]),(0,[z1291,z2,z8,z3,z4,z6])],[(0,[z2,z1292,z8,z3,z4,z6]),(0,[z160,z2,z8,z3,z4,z34]),(0,[z1293,z2,z8,z3,z4,z6]),(0,[z0,z2,z1294,z3,z4,z6]),(0,[z86,z385,z2,z3,z4,z103])],[(0,[z2,z8,z3,z4,z34,z245]),(0,[z0,z8,z3,z4,z1295,z6]),(0,[z0,z2,z1296,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z1297]),(0,[z2,z3,z4,z6,z92,z126])],[(0,[z11,z612,z8,z3,z4,z6]),(0,[z164,z2,z8,z3,z4,z6]),(0,[z0,z8,z1298,z3,z4,z6]),(0,[z1299,z2,z8,z3,z4,z6]),(0,[z1300,z2,z8,z3,z4,z6]),(0,[z385,z2,z8,z3,z6,z521]),(0,[z214,z0,z8,z4,z6,z366])],[(0,[z11,z2,z8,z4,z6,z921]),(0,[z0,z1301,z2,z8,z4,z6]),(0,[z261,z29,z2,z8,z3,z6]),(0,[z33,z2,z426,z3,z4,z6]),(0,[z368,z2,z324,z3,z4,z6]),(0,[z886,z0,z8,z3,z4,z6])],[(0,[z29,z2,z8,z3,z4,z6]),(0,[z29,z2,z8,z288,z4,z6]),(0,[z1302,z2,z8,z3,z4,z6]),(0,[z360,z0,z48,z2,z3,z4]),(0,[z0,z2,z8,z1303,z3,z6]),(0,[z86,z0,z2,z586,z3,z4]),(0,[z31,z0,z2,z3,z32,z6]),(0,[z0,z2,z8,z91,z844,z6])],[(0,[z1304,z2,z8,z3,z4,z6]),(0,[z1305,z0,z2,z8,z4,z6]),(0,[z141,z0,z2,z8,z4,z260]),(0,[z2,z8,z3,z14,z1122,z6]),(0,[z1306,z401,z8,z3,z4,z6]),(0,[z0,z475,z8,z4,z22,z6])]],
   [[(0,[z1307,z2,z8,z3,z4,z6]),(0,[z0,z303,z163,z3,z4,z6])],[(0,[z11,z8,z3,z395,z4,z6]),(0,[z11,z8,z3,z478,z4,z6]),(0,[z2,z8,z4,z191,z218,z6]),(0,[z0,z8,z26,z4,z102,z6])],[(0,[z178,z120,z8,z3,z4,z6]),(0,[z261,z2,z8,z79,z3,z6]),(0,[z20,z270,z8,z3,z4,z6]),(0,[z2,z8,z75,z64,z4,z6]),(0,[z221,z2,z8,z4,z6,z366])],[(0,[z11,z2,z8,z3,z6,z357]),(0,[z11,z2,z8,z4,z123,z6]),(0,[z20,z2,z8,z3,z6,z357]),(0,[z20,z2,z8,z4,z123,z6]),(0,[z20,z2,z8,z91,z47,z6]),(0,[z2,z8,z3,z4,z1122,z6]),(0,[z0,z8,z3,z4,z6,z43]),(0,[z0,z2,z8,z215,z47,z6])],[(0,[z256,z170,z8,z3,z4,z6]),(0,[z0,z2,z8,z1308,z4,z6])],[(0,[z2,z8,z179,z3,z4,z6]),(0,[z20,z236,z8,z3,z4,z6]),(0,[z261,z2,z8,z75,z3,z6]),(0,[z0,z2,z341,z4,z203,z6])],[(0,[z0,z2,z724,z3,z4,z6]),(0,[z0,z2,z8,z4,z6,z181]),(0,[z490,z8,z3,z94,z4,z6])],[(0,[z177,z170,z2,z3,z4,z6]),(0,[z2,z8,z288,z75,z4,z6]),(0,[z256,z13,z8,z3,z4,z105]),(0,[z2,z8,z302,z3,z185,z6]),(0,[z0,z2,z3,z1142,z32,z6]),(0,[z1309,z2,z8,z3,z4,z6]),(0,[z0,z1310,z8,z3,z4,z6]),(0,[z1311,z2,z8,z3,z4,z6]),(0,[z0,z8,z808,z3,z4,z6])],[(0,[z49,z11,z8,z3,z4,z12]),(0,[z2,z110,z3,z4,z6,z625]),(0,[z2,z75,z3,z1312,z4,z6]),(0,[z1313,z0,z2,z8,z3,z6]),(0,[z153,z0,z8,z152,z3,z6]),(0,[z1314,z2,z8,z3,z4,z6]),(0,[z1315,z2,z8,z3,z4,z6]),(0,[z1316,z2,z8,z3,z4,z6]),(0,[z1279,z236,z8,z3,z4,z6]),(0,[z1317,z2,z8,z3,z4,z6])],[(0,[z106,z8,z73,z3,z4,z6])],[(0,[z52,z178,z2,z8,z4,z6]),(0,[z0,z2,z3,z4,z6,z726]),(0,[z0,z2,z8,z3,z4,z1318]),(0,[z177,z13,z2,z3,z4,z105]),(0,[z0,z2,z8,z1319,z4,z6]),(0,[z2,z21,z200,z163,z4,z6]),(0,[z0,z475,z3,z4,z6,z342])],[(0,[z29,z469,z8,z3,z4,z6]),(0,[z2,z8,z168,z75,z3,z6]),(0,[z39,z40,z2,z8,z3,z36])],[(0,[z0,z2,z8,z1320,z4,z6]),(0,[z0,z2,z1321,z3,z4,z6]),(0,[z2,z8,z289,z253,z4,z6]),(0,[z20,z2,z8,z4,z136,z6]),(0,[z1322,z2,z8,z3,z4,z6]),(0,[z0,z2,z4,z130,z123,z6]),(0,[z879,z2,z8,z83,z4,z6])],[(0,[z2,z1323,z8,z3,z4,z6]),(0,[z0,z24,z8,z4,z102,z6]),(0,[z2,z8,z3,z4,z6,z1324]),(0,[z0,z2,z8,z4,z203,z122])],[(0,[z20,z2,z8,z3,z4,z453]),(0,[z0,z1,z73,z3,z4,z6])],[(0,[z49,z0,z8,z3,z4,z577]),(0,[z0,z1325,z8,z3,z4,z6]),(0,[z452,z20,z2,z8,z3,z6]),(0,[z0,z2,z8,z37,z152,z6]),(0,[z2,z8,z1326,z3,z4,z6]),(0,[z0,z2,z8,z3,z1327,z6])]],
   [[(0,[z11,z2,z8,z227,z4,z6]),(0,[z51,z77,z8,z3,z4,z6]),(0,[z2,z8,z200,z3,z4,z6]),(0,[z20,z2,z8,z227,z4,z6]),(0,[z141,z20,z2,z8,z192,z4]),(0,[z1328,z0,z2,z8,z3,z6])],[(0,[z29,z515,z8,z3,z4,z6]),(0,[z1329,z0,z2,z8,z3,z4]),(0,[z170,z2,z8,z288,z4,z6]),(0,[z0,z2,z3,z4,z6,z899]),(0,[z433,z13,z2,z8,z4,z6]),(0,[z8,z3,z4,z6,z591,z226]),(0,[z153,z490,z8,z3,z4,z6]),(0,[z0,z1330,z8,z3,z4,z6]),(0,[z0,z2,z8,z148,z453,z22])],[(0,[z20,z2,z8,z91,z156,z6]),(0,[z0,z1331,z2,z3,z4,z6]),(0,[z0,z2,z8,z3,z844,z6]),(0,[z0,z8,z3,z1332,z4,z6])],[(0,[z0,z2,z8,z3,z6,z1333]),(0,[z0,z2,z8,z3,z1334,z6]),(0,[z0,z2,z3,z1335,z4,z6]),(0,[z141,z0,z2,z8,z168,z3])],[(0,[z11,z8,z3,z4,z420,z6]),(0,[z29,z2,z8,z3,z6,z357]),(0,[z0,z2,z8,z3,z1336,z6]),(0,[z650,z20,z2,z8,z4,z6]),(0,[z0,z8,z284,z4,z12,z6])],[(0,[z31,z153,z11,z8,z3,z6]),(0,[z0,z2,z8,z1337,z4,z6]),(0,[z0,z2,z8,z3,z1338,z6]),(0,[z0,z2,z8,z3,z1339,z6]),(0,[z2,z61,z193,z3,z96,z6]),(0,[z2,z8,z3,z1340,z4,z6]),(0,[z2,z8,z168,z3,z6,z114])],[(0,[z29,z2,z937,z3,z4,z6]),(0,[z261,z170,z2,z8,z3,z6])],[(0,[z0,z2,z8,z1341,z4,z6]),(0,[z141,z120,z2,z8,z4,z6]),(0,[z20,z2,z694,z8,z4,z6])],[(0,[z20,z661,z2,z8,z4,z6]),(0,[z8,z609,z75,z3,z4,z6]),(0,[z2,z8,z215,z75,z4,z6]),(0,[z535,z2,z8,z4,z6,z248]),(0,[z131,z2,z8,z91,z4,z6])],[(0,[z8,z73,z179,z3,z4,z6]),(0,[z0,z8,z3,z4,z6,z1342]),(0,[z0,z2,z8,z1343,z4,z6]),(0,[z261,z13,z2,z8,z3,z105]),(0,[z0,z25,z257,z26,z4,z6])],[(0,[z0,z1344,z8,z3,z4,z6]),(0,[z2,z8,z315,z75,z4,z6]),(0,[z214,z0,z8,z3,z4,z6]),(0,[z886,z44,z8,z3,z4,z6])],[(0,[z11,z2,z341,z3,z4,z6]),(0,[z2,z61,z3,z96,z393,z6]),(0,[z141,z2,z8,z4,z114,z169]),(0,[z2,z8,z3,z4,z6,z1345])],[(0,[z20,z2,z8,z91,z4,z6]),(0,[z20,z2,z8,z241,z4,z6]),(0,[z46,z2,z8,z3,z258,z6]),(0,[z153,z8,z75,z3,z254,z6]),(0,[z0,z2,z8,z1346,z4,z6]),(0,[z2,z8,z4,z6,z181,z384]),(0,[z0,z25,z2,z8,z185,z6]),(0,[z2,z8,z3,z4,z6,z1347]),(0,[z0,z2,z8,z215,z4,z6]),(0,[z141,z374,z0,z2,z4,z6])],[(0,[z11,z207,z8,z3,z4,z6]),(0,[z11,z2,z3,z4,z6,z342]),(0,[z20,z207,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z922,z6]),(0,[z2,z8,z1348,z3,z4,z6]),(0,[z376,z2,z341,z3,z4,z6]),(0,[z0,z2,z8,z3,z4,z1349]),(0,[z0,z2,z163,z1271,z4,z6])],[(0,[z49,z0,z165,z8,z3,z4]),(0,[z951,z8,z3,z96,z4,z6]),(0,[z0,z2,z1350,z3,z4,z6]),(0,[z214,z221,z8,z3,z4,z6])],[(0,[z11,z2,z846,z3,z4,z6]),(0,[z360,z29,z2,z8,z3,z4]),(0,[z141,z29,z2,z8,z4,z169]),(0,[z0,z2,z8,z91,z545,z6]),(0,[z86,z0,z270,z3,z4,z103])]],
   [[(0,[z11,z29,z8,z3,z4,z6]),(0,[z20,z2,z8,z172,z4,z6]),(0,[z48,z162,z317,z3,z4,z6]),(0,[z0,z8,z3,z195,z185,z6]),(0,[z153,z0,z139,z8,z3,z6]),(0,[z2,z8,z91,z55,z56,z6])],[(0,[z219,z29,z2,z8,z4,z6]),(0,[z29,z2,z8,z227,z4,z6]),(0,[z0,z2,z8,z3,z6,z1351]),(0,[z0,z2,z8,z3,z1352,z6]),(0,[z301,z8,z75,z3,z4,z6]),(0,[z374,z0,z2,z4,z203,z6])],[(0,[z2,z8,z75,z3,z6,z521]),(0,[z2,z1353,z8,z3,z4,z6]),(0,[z54,z0,z8,z4,z6,z43])],[(0,[z11,z2,z8,z4,z6,z125]),(0,[z0,z2,z8,z3,z975,z6]),(0,[z52,z20,z2,z426,z4,z6]),(0,[z20,z2,z8,z4,z6,z125]),(0,[z2,z8,z3,z4,z6,z1354]),(0,[z0,z2,z8,z1355,z4,z6]),(0,[z86,z782,z2,z8,z4,z6])],[(0,[z1356,z0,z2,z8,z3,z4]),(0,[z120,z2,z8,z4,z203,z6]),(0,[z57,z20,z2,z8,z3,z6]),(0,[z2,z8,z259,z3,z4,z514]),(0,[z18,z2,z75,z3,z4,z6]),(0,[z452,z0,z2,z8,z242,z3]),(0,[z0,z2,z8,z1357,z4,z6]),(0,[z0,z2,z3,z96,z6,z665]),(0,[z1358,z2,z8,z3,z4,z6])],[(0,[z11,z8,z3,z4,z6,z439]),(0,[z11,z2,z3,z4,z6,z126]),(0,[z20,z2,z3,z4,z6,z126]),(0,[z0,z219,z2,z8,z152,z6]),(0,[z1359,z2,z8,z3,z4,z6]),(0,[z1360,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z91,z503,z6])],[(0,[z11,z2,z3,z4,z6,z353]),(0,[z20,z2,z3,z4,z6,z353]),(0,[z2,z8,z3,z4,z1361,z6]),(0,[z1362,z0,z2,z3,z4,z6]),(0,[z0,z2,z8,z889,z4,z6]),(0,[z86,z0,z2,z227,z4,z6])],[(0,[z11,z701,z8,z3,z4,z6]),(0,[z0,z2,z882,z3,z4,z6]),(0,[z0,z2,z8,z3,z1363,z6]),(0,[z360,z2,z8,z75,z3,z4]),(0,[z141,z2,z8,z75,z4,z169]),(0,[z320,z2,z8,z3,z4,z105]),(0,[z1364,z0,z2,z3,z4,z6])],[(0,[z2,z110,z882,z3,z4,z6]),(0,[z2,z8,z1365,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z516])],[(0,[z20,z2,z8,z4,z191,z6]),(0,[z0,z8,z3,z1193,z4,z6]),(0,[z0,z2,z3,z4,z5,z518]),(0,[z141,z275,z2,z8,z4,z6]),(0,[z0,z8,z3,z1366,z4,z6]),(0,[z1367,z2,z8,z3,z4,z6]),(0,[z1368,z2,z8,z3,z4,z6]),(0,[z1369,z214,z8,z3,z4,z6])],[(0,[z2,z8,z3,z1370,z4,z6]),(0,[z20,z236,z8,z4,z22,z6]),(0,[z0,z2,z8,z1371,z4,z6]),(0,[z161,z52,z0,z2,z8,z4]),(0,[z18,z0,z3,z4,z195,z6]),(0,[z2,z8,z3,z4,z6,z1372])],[(0,[z2,z110,z3,z268,z4,z6]),(0,[z1373,z2,z8,z3,z4,z6]),(0,[z385,z2,z8,z4,z6,z9])],[(0,[z11,z48,z8,z3,z4,z6]),(0,[z0,z2,z8,z4,z6,z1374]),(0,[z29,z2,z341,z3,z4,z6]),(0,[z20,z2,z8,z3,z881,z6]),(0,[z131,z2,z8,z3,z4,z6]),(1,[z360,z0,z1,z3,z4]),(0,[z52,z0,z2,z257,z4,z6]),(0,[z0,z2,z21,z4,z130,z6])],[(0,[z39,z11,z2,z8,z3,z36]),(0,[z0,z2,z8,z3,z1375,z6]),(0,[z54,z29,z2,z8,z4,z6]),(0,[z0,z73,z610,z3,z4,z6]),(0,[z0,z2,z8,z6,z125,z357])],[(0,[z29,z2,z3,z4,z6,z342]),(0,[z0,z8,z3,z4,z6,z1376]),(0,[z0,z1377,z8,z3,z4,z6]),(0,[z261,z2,z8,z3,z34,z6])],[(0,[z11,z8,z3,z4,z528,z6]),(0,[z1378,z0,z2,z8,z3,z4]),(0,[z49,z0,z28,z2,z3,z4]),(0,[z0,z1379,z8,z3,z4,z6])]],
   [[(0,[z170,z2,z488,z3,z4,z6]),(0,[z11,z2,z8,z288,z4,z6]),(0,[z20,z2,z8,z288,z4,z6]),(0,[z2,z8,z3,z1380,z4,z6]),(0,[z108,z2,z8,z75,z3,z6])],[(0,[z118,z2,z8,z289,z4,z6]),(0,[z1381,z0,z2,z3,z4,z6]),(0,[z2,z8,z3,z6,z202,z521])],[(0,[z11,z616,z8,z3,z4,z6]),(0,[z301,z8,z3,z14,z4,z6]),(0,[z144,z2,z8,z242,z3,z4]),(0,[z1382,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z4,z1383,z6]),(0,[z0,z8,z3,z4,z1108,z6]),(0,[z2,z1384,z8,z3,z4,z6])],[(0,[z52,z11,z73,z3,z4,z6]),(0,[z0,z2,z8,z1385,z4,z6]),(0,[z2,z8,z965,z83,z4,z6])],[(0,[z29,z2,z8,z4,z6,z125]),(0,[z2,z8,z3,z1122,z206,z6]),(0,[z0,z2,z8,z1386,z3,z6]),(0,[z49,z0,z8,z3,z4,z76]),(0,[z8,z3,z4,z6,z92,z35])],[(0,[z2,z8,z3,z4,z6,z1387]),(0,[z0,z2,z4,z6,z366,z126])],[(0,[z29,z8,z3,z4,z6,z439]),(0,[z29,z2,z3,z4,z6,z126]),(0,[z18,z20,z2,z3,z4,z6]),(0,[z1388,z2,z8,z3,z4,z6]),(0,[z0,z1064,z2,z8,z4,z6]),(0,[z385,z8,z3,z4,z6,z43])],[(0,[z29,z2,z3,z4,z6,z353]),(0,[z0,z2,z8,z1389,z4,z6]),(0,[z602,z20,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z6,z1390]),(0,[z141,z0,z475,z8,z4,z169])],[(0,[z11,z2,z8,z906,z4,z6]),(0,[z149,z2,z8,z3,z4,z6]),(0,[z18,z20,z0,z2,z4,z6]),(0,[z256,z8,z3,z4,z206,z6]),(0,[z0,z1,z219,z73,z4,z6]),(0,[z452,z0,z2,z163,z3,z6]),(0,[z0,z48,z949,z3,z4,z6]),(0,[z0,z2,z8,z148,z83,z6]),(0,[z141,z0,z2,z8,z168,z6])],[(0,[z222,z11,z8,z3,z4,z6]),(0,[z2,z8,z289,z4,z203,z6]),(0,[z31,z20,z2,z3,z32,z6]),(0,[z144,z8,z3,z94,z4,z6]),(0,[z0,z2,z8,z152,z3,z6]),(0,[z1391,z2,z8,z3,z4,z6])],[(0,[z141,z20,z2,z8,z4,z260]),(0,[z2,z21,z8,z801,z4,z6]),(0,[z0,z2,z8,z4,z1392,z6]),(0,[z0,z25,z8,z26,z185,z6])],[(0,[z11,z2,z8,z242,z3,z4]),(0,[z11,z8,z468,z3,z4,z6]),(0,[z0,z2,z8,z1393,z4,z6]),(0,[z1394,z2,z8,z3,z4,z6]),(0,[z1395,z2,z8,z3,z4,z6]),(0,[z0,z2,z4,z733,z102,z6]),(0,[z234,z270,z8,z3,z4,z6]),(0,[z39,z0,z2,z8,z91,z100]),(0,[z0,z475,z8,z168,z3,z6])],[(0,[z11,z8,z3,z4,z6,z35]),(0,[z0,z2,z8,z1396,z4,z6]),(0,[z431,z29,z2,z3,z4,z6]),(0,[z20,z8,z3,z4,z6,z35]),(0,[z118,z8,z3,z81,z4,z6]),(0,[z0,z2,z949,z3,z4,z6]),(0,[z18,z0,z25,z2,z4,z6]),(0,[z0,z2,z8,z901,z4,z6]),(0,[z0,z1397,z8,z3,z4,z6])],[(0,[z1105,z11,z2,z8,z3,z6]),(0,[z2,z8,z1398,z3,z4,z6]),(0,[z360,z0,z1,z73,z3,z4]),(0,[z0,z2,z8,z3,z6,z1399]),(0,[z1400,z2,z8,z3,z4,z6])],[(0,[z759,z77,z8,z3,z4,z6]),(0,[z433,z29,z2,z8,z4,z6]),(0,[z0,z8,z3,z4,z6,z1401])],[(0,[z452,z11,z2,z8,z3,z6]),(0,[z80,z58,z2,z8,z4,z6]),(0,[z219,z2,z8,z345,z4,z6]),(0,[z0,z2,z8,z3,z1402,z6]),(0,[z0,z8,z3,z4,z6,z1403]),(0,[z39,z0,z2,z8,z366,z36])]],
   [[(0,[z0,z2,z61,z542,z3,z6]),(0,[z93,z2,z8,z284,z4,z6]),(0,[z86,z234,z2,z3,z4,z103])],[(0,[z11,z116,z8,z3,z4,z6]),(0,[z11,z177,z2,z3,z4,z6]),(0,[z52,z20,z2,z53,z4,z6]),(0,[z20,z116,z8,z3,z4,z6]),(0,[z161,z0,z2,z8,z3,z4])],[(0,[z11,z8,z3,z94,z4,z6]),(0,[z475,z29,z8,z3,z4,z6]),(0,[z0,z1404,z8,z3,z4,z6]),(0,[z1405,z0,z8,z3,z4,z6]),(0,[z2,z8,z1406,z3,z4,z6]),(0,[z0,z8,z3,z4,z1004,z6]),(0,[z250,z2,z8,z4,z123,z6])],[(0,[z2,z8,z1407,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z1408]),(0,[z433,z2,z8,z79,z4,z6]),(0,[z20,z2,z8,z365,z4,z6]),(0,[z1409,z8,z75,z3,z4,z6])],[(0,[z11,z476,z8,z3,z4,z6]),(0,[z0,z2,z1410,z3,z4,z6]),(0,[z0,z24,z8,z82,z4,z6]),(0,[z214,z0,z8,z3,z47,z6])],[(0,[z0,z2,z3,z4,z1142,z6])],[(0,[z1306,z2,z8,z3,z4,z6]),(0,[z0,z1411,z8,z3,z4,z6]),(0,[z433,z2,z8,z75,z4,z6]),(0,[z256,z46,z8,z3,z4,z6]),(0,[z153,z149,z8,z3,z254,z6]),(0,[z52,z0,z2,z1271,z4,z6])],[],[(0,[z278,z29,z8,z3,z4,z6]),(0,[z2,z8,z3,z1412,z4,z6]),(0,[z0,z1413,z8,z3,z4,z6]),(0,[z0,z1414,z8,z3,z4,z6]),(0,[z8,z874,z75,z3,z4,z6]),(0,[z0,z2,z8,z6,z9,z521]),(0,[z39,z0,z2,z8,z215,z4])],[(0,[z20,z2,z8,z240,z4,z6]),(0,[z177,z46,z2,z3,z4,z6]),(0,[z360,z0,z219,z2,z8,z4]),(0,[z2,z8,z3,z4,z6,z1415]),(0,[z2,z8,z1416,z3,z4,z6]),(1,[z0,z2,z1271,z4,z6]),(0,[z2,z8,z3,z4,z6,z1417]),(0,[z0,z2,z168,z3,z6,z342]),(0,[z0,z2,z1012,z83,z4,z6])],[(0,[z11,z301,z8,z3,z4,z6]),(0,[z187,z2,z8,z289,z4,z6]),(0,[z24,z29,z8,z82,z4,z6]),(0,[z2,z3,z4,z6,z353,z248]),(0,[z0,z401,z143,z8,z3,z4]),(0,[z141,z0,z2,z4,z342,z169]),(0,[z221,z2,z8,z3,z47,z6])],[],[(0,[z153,z178,z8,z3,z4,z6]),(0,[z178,z2,z21,z8,z4,z6]),(0,[z29,z2,z8,z242,z3,z4]),(0,[z401,z29,z8,z3,z4,z6]),(0,[z46,z2,z8,z3,z458,z6]),(0,[z0,z1418,z8,z3,z4,z6]),(0,[z600,z2,z8,z3,z4,z271]),(0,[z0,z8,z3,z4,z6,z1419]),(0,[z1420,z2,z8,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1421]),(0,[z0,z8,z4,z6,z366,z35])],[(0,[z29,z8,z3,z4,z6,z35]),(0,[z8,z354,z75,z3,z4,z6]),(0,[z0,z2,z8,z1422,z4,z6]),(0,[z251,z2,z426,z3,z4,z6]),(0,[z20,z2,z8,z4,z133,z6]),(0,[z2,z8,z3,z4,z6,z1423]),(0,[z2,z8,z75,z100,z4,z203]),(0,[z49,z0,z3,z4,z353,z76]),(0,[z1424,z0,z2,z8,z3,z4]),(0,[z1425,z0,z2,z3,z4,z6])],[(0,[z13,z278,z8,z3,z4,z6]),(0,[z1426,z2,z8,z3,z4,z6])],[(0,[z11,z165,z8,z3,z4,z6]),(0,[z20,z21,z8,z303,z4,z6]),(0,[z1427,z0,z2,z8,z4,z6]),(0,[z2,z3,z4,z191,z130,z6]),(0,[z1022,z0,z2,z83,z4,z6])]],
   [[(0,[z11,z497,z8,z3,z4,z6]),(0,[z2,z127,z79,z3,z4,z6])],[(0,[z2,z8,z597,z3,z14,z6]),(0,[z2,z8,z75,z4,z6,z9]),(0,[z0,z8,z1428,z3,z4,z6]),(0,[z131,z2,z8,z4,z22,z6]),(0,[z0,z8,z168,z3,z6,z439])],[(0,[z11,z2,z8,z4,z102,z6]),(0,[z11,z8,z3,z4,z6,z566]),(0,[z1429,z2,z8,z3,z4,z6]),(0,[z1153,z535,z2,z8,z4,z6]),(0,[z0,z2,z8,z1271,z4,z6]),(0,[z0,z1430,z8,z609,z4,z6]),(0,[z214,z0,z3,z4,z6,z126])],[(0,[z11,z8,z3,z4,z567,z6]),(0,[z118,z24,z8,z82,z4,z6]),(0,[z153,z0,z565,z8,z3,z6]),(0,[z0,z2,z8,z3,z4,z1431]),(0,[z1400,z2,z8,z4,z123,z6]),(0,[z39,z0,z8,z3,z35,z36])],[(0,[z2,z8,z4,z6,z125,z1219])],[(0,[z0,z2,z8,z3,z1432,z6]),(0,[z207,z29,z8,z3,z4,z6]),(0,[z80,z2,z8,z14,z4,z6]),(0,[z20,z2,z8,z4,z22,z6]),(0,[z8,z75,z3,z4,z336,z6]),(0,[z0,z8,z3,z27,z12,z6]),(0,[z0,z87,z165,z8,z3,z4]),(0,[z18,z0,z2,z148,z22,z6])],[(0,[z153,z8,z179,z3,z4,z6]),(0,[z0,z1433,z8,z3,z4,z6]),(0,[z58,z2,z8,z3,z1122,z6]),(0,[z261,z0,z8,z3,z6,z591])],[(0,[z11,z8,z242,z73,z3,z4]),(0,[z433,z170,z2,z8,z4,z6]),(0,[z0,z2,z21,z671,z4,z6]),(0,[z57,z385,z2,z8,z3,z6]),(0,[z0,z8,z1434,z3,z4,z6])],[(0,[z0,z1435,z2,z8,z4,z6]),(0,[z29,z2,z8,z148,z22,z6]),(0,[z261,z46,z2,z8,z3,z6]),(0,[z1436,z2,z8,z3,z4,z6]),(0,[z0,z8,z3,z4,z1437,z6]),(0,[z0,z2,z61,z96,z123,z6])],[(0,[z2,z8,z3,z4,z6,z1438]),(0,[z1439,z2,z8,z3,z4,z6]),(0,[z1440,z2,z8,z3,z4,z6]),(0,[z141,z0,z2,z8,z4,z993])],[(0,[z11,z294,z8,z3,z4,z6]),(0,[z29,z2,z941,z3,z4,z6]),(0,[z0,z2,z8,z1441,z4,z6]),(0,[z433,z13,z2,z8,z4,z105]),(0,[z0,z1,z165,z3,z4,z6]),(0,[z141,z0,z2,z8,z4,z394]),(0,[z1442,z2,z8,z3,z4,z6]),(0,[z1443,z2,z8,z3,z4,z6]),(0,[z214,z8,z3,z4,z6,z92])],[(0,[z0,z2,z8,z3,z802,z6]),(0,[z177,z0,z2,z3,z4,z6]),(0,[z18,z20,z2,z4,z22,z6]),(0,[z210,z2,z8,z3,z4,z6]),(0,[z0,z1444,z8,z3,z4,z6]),(0,[z0,z1,z152,z73,z3,z6]),(0,[z360,z0,z87,z8,z3,z4]),(0,[z0,z997,z8,z3,z4,z6])],[(0,[z261,z0,z2,z8,z6,z181]),(0,[z153,z0,z8,z3,z174,z6]),(0,[z0,z2,z8,z4,z993,z169]),(0,[z131,z2,z3,z4,z6,z342])],[(0,[z118,z2,z8,z480,z4,z6]),(0,[z29,z2,z8,z1071,z4,z6]),(0,[z20,z2,z8,z4,z6,z279]),(0,[z52,z0,z24,z73,z4,z6]),(0,[z1445,z2,z8,z3,z4,z6]),(0,[z0,z8,z4,z195,z102,z6])],[(0,[z885,z2,z8,z3,z4,z6]),(0,[z33,z332,z2,z3,z4,z6]),(0,[z20,z2,z341,z3,z4,z6]),(0,[z86,z52,z20,z2,z4,z6]),(0,[z0,z2,z8,z3,z4,z1446]),(0,[z1447,z2,z8,z3,z4,z6]),(0,[z1448,z8,z303,z3,z4,z6]),(0,[z814,z2,z8,z3,z4,z6])],[(0,[z20,z2,z8,z4,z283,z6]),(0,[z0,z2,z8,z1449,z4,z6]),(0,[z0,z1450,z8,z3,z4,z6])]],
   [[(0,[z11,z2,z21,z163,z4,z6]),(0,[z11,z2,z3,z4,z6,z428]),(0,[z11,z2,z8,z3,z6,z534]),(0,[z29,z165,z8,z3,z4,z6]),(0,[z20,z2,z21,z163,z4,z6]),(0,[z20,z2,z3,z4,z6,z342]),(0,[z1451,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z148,z559,z6])],[(0,[z80,z2,z8,z75,z4,z6]),(0,[z1362,z20,z2,z3,z4,z6]),(0,[z0,z8,z3,z4,z6,z1452]),(0,[z1453,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z1454,z6]),(0,[z161,z0,z2,z8,z91,z3])],[(0,[z0,z2,z8,z3,z4,z1455]),(0,[z0,z2,z8,z3,z6,z1058]),(0,[z0,z2,z8,z4,z218,z6]),(0,[z1456,z2,z8,z3,z4,z6])],[(0,[z452,z11,z8,z73,z3,z6]),(0,[z11,z629,z8,z3,z4,z6]),(0,[z11,z510,z8,z3,z4,z6]),(0,[z29,z2,z8,z4,z102,z6]),(0,[z2,z8,z3,z725,z4,z6]),(0,[z101,z2,z8,z200,z4,z6]),(0,[z221,z2,z8,z3,z4,z6]),(0,[z153,z0,z8,z3,z185,z6])],[(0,[z11,z8,z382,z3,z4,z6]),(0,[z86,z11,z48,z3,z4,z6]),(0,[z2,z8,z3,z4,z223,z6]),(0,[z0,z2,z8,z1457,z4,z6]),(0,[z2,z8,z1458,z3,z4,z6]),(0,[z108,z0,z2,z3,z6,z353]),(0,[z2,z8,z1459,z3,z4,z6]),(0,[z131,z8,z3,z4,z6,z439])],[(0,[z1460,z2,z8,z3,z4,z6]),(0,[z0,z21,z303,z163,z4,z6]),(0,[z1461,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z91,z6,z137])],[(0,[z18,z11,z2,z3,z4,z6]),(0,[z1369,z2,z8,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z226]),(0,[z0,z2,z8,z3,z6,z1462])],[(1,[z747,z2,z8,z4,z6]),(0,[z1081,z2,z8,z3,z4,z6])],[(1,[z18,z20,z2,z4,z6]),(0,[z20,z8,z3,z4,z6,z439]),(0,[z1463,z2,z8,z3,z4,z6])],[(0,[z234,z2,z8,z3,z4,z6]),(0,[z161,z0,z24,z2,z8,z4]),(0,[z2,z8,z4,z6,z366,z980])],[(0,[z360,z11,z0,z8,z3,z4]),(0,[z0,z8,z1067,z3,z4,z6]),(0,[z31,z2,z75,z3,z32,z6]),(0,[z2,z8,z75,z83,z4,z6]),(0,[z86,z0,z2,z3,z4,z205]),(0,[z452,z0,z24,z8,z3,z6]),(0,[z1464,z2,z8,z3,z4,z6]),(0,[z275,z2,z8,z4,z203,z6]),(0,[z1465,z2,z8,z3,z4,z6])],[(0,[z11,z2,z8,z3,z27,z6]),(0,[z29,z2,z982,z3,z4,z6]),(0,[z108,z29,z2,z8,z3,z6]),(0,[z20,z2,z8,z3,z27,z6]),(0,[z0,z8,z303,z3,z4,z6]),(0,[z452,z0,z2,z8,z37,z6]),(0,[z0,z2,z21,z257,z4,z6]),(0,[z2,z8,z1466,z3,z4,z6]),(0,[z116,z8,z193,z3,z4,z6]),(0,[z2,z8,z1467,z3,z4,z6]),(0,[z0,z2,z8,z168,z22,z6]),(0,[z1468,z2,z8,z3,z4,z6])],[(0,[z11,z2,z8,z1133,z4,z6]),(0,[z8,z3,z4,z12,z6,z1158]),(0,[z20,z2,z8,z640,z4,z6]),(0,[z0,z2,z8,z678,z22,z6])],[(0,[z0,z1469,z8,z3,z4,z6]),(0,[z2,z8,z75,z3,z1336,z6]),(0,[z709,z2,z8,z37,z4,z6]),(0,[z2,z8,z3,z4,z1470,z6]),(0,[z236,z8,z3,z4,z191,z6])],[(0,[z2,z8,z3,z4,z6,z1471]),(0,[z11,z8,z3,z4,z6,z590]),(0,[z1472,z2,z8,z3,z4,z6]),(0,[z1473,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z1474,z4,z6])],[(0,[z0,z2,z8,z3,z6,z957]),(0,[z11,z8,z3,z4,z6,z591]),(0,[z2,z8,z3,z4,z6,z248]),(0,[z250,z2,z8,z3,z4,z6]),(0,[z49,z20,z8,z3,z4,z76]),(0,[z0,z1475,z8,z3,z4,z6]),(0,[z0,z2,z8,z263,z4,z6]),(0,[z161,z350,z2,z8,z3,z4]),(0,[z1476,z0,z8,z3,z4,z6]),(0,[z40,z2,z8,z263,z4,z6])]],
   [[(0,[z0,z2,z8,z1116,z4,z6]),(0,[z0,z2,z8,z4,z1477,z6]),(0,[z1478,z0,z8,z3,z4,z6]),(0,[z0,z28,z73,z3,z4,z6]),(0,[z2,z8,z1479,z3,z4,z6]),(0,[z2,z8,z4,z393,z123,z6]),(0,[z0,z2,z8,z1480,z4,z6])],[(0,[z52,z11,z2,z53,z4,z6]),(0,[z29,z2,z21,z163,z4,z6]),(0,[z29,z2,z3,z4,z6,z428]),(0,[z29,z2,z8,z3,z6,z534]),(0,[z20,z2,z8,z4,z196,z6]),(0,[z0,z2,z1481,z3,z4,z6]),(0,[z0,z2,z1482,z3,z4,z6]),(0,[z86,z385,z2,z3,z4,z6])],[(0,[z52,z2,z75,z53,z4,z6]),(0,[z2,z8,z1483,z3,z4,z6]),(0,[z0,z8,z3,z4,z721,z76]),(0,[z0,z8,z3,z4,z6,z1484])],[(0,[z0,z278,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z854,z6]),(0,[z2,z8,z3,z1485,z4,z6]),(0,[z261,z0,z2,z3,z6,z428]),(0,[z0,z2,z257,z3,z4,z6]),(0,[z86,z0,z2,z4,z9,z103])],[(0,[z58,z2,z8,z3,z568,z6]),(0,[z1486,z2,z8,z3,z4,z6]),(0,[z332,z270,z8,z3,z4,z6]),(0,[z1109,z8,z3,z4,z6,z43])],[(0,[z11,z603,z8,z3,z4,z6]),(0,[z250,z2,z3,z4,z5,z6]),(0,[z1487,z270,z8,z3,z4,z6])],[(0,[z161,z20,z2,z8,z4,z6]),(0,[z0,z2,z8,z725,z4,z6]),(0,[z1488,z0,z2,z8,z3,z6]),(0,[z1489,z2,z8,z3,z4,z6])],[(0,[z0,z949,z73,z3,z4,z6]),(0,[z161,z0,z2,z8,z148,z22]),(0,[z0,z2,z8,z168,z100,z3])],[(0,[z11,z157,z8,z3,z94,z6]),(0,[z101,z2,z8,z725,z4,z6]),(0,[z360,z144,z2,z8,z3,z4]),(0,[z49,z0,z8,z3,z4,z685])],[(0,[z2,z8,z3,z4,z514,z105]),(0,[z0,z8,z3,z1490,z254,z6]),(0,[z49,z108,z0,z8,z3,z76]),(0,[z207,z8,z200,z3,z4,z6]),(0,[z0,z2,z163,z4,z123,z6]),(0,[z54,z0,z401,z8,z4,z6]),(0,[z0,z2,z8,z844,z22,z6]),(0,[z0,z2,z8,z215,z192,z4])],[(0,[z520,z2,z8,z75,z4,z6]),(0,[z1491,z2,z8,z3,z4,z6]),(0,[z431,z2,z3,z4,z6,z92])],[(0,[z0,z2,z8,z4,z1492,z6]),(0,[z0,z2,z1493,z3,z4,z6]),(0,[z0,z2,z8,z100,z4,z387]),(0,[z39,z0,z2,z8,z3,z1053])],[(0,[z29,z2,z8,z3,z27,z6]),(0,[z2,z8,z882,z3,z4,z6]),(0,[z2,z8,z3,z396,z206,z6]),(0,[z301,z58,z8,z3,z4,z6]),(0,[z350,z2,z21,z8,z4,z6]),(0,[z0,z236,z21,z8,z4,z6]),(0,[z1494,z2,z8,z3,z4,z6])],[(0,[z1495,z2,z8,z3,z4,z6]),(0,[z0,z2,z1104,z3,z4,z6]),(0,[z177,z433,z0,z2,z4,z6]),(0,[z2,z8,z1110,z3,z4,z6])],[(0,[z11,z8,z541,z3,z4,z6]),(0,[z52,z2,z8,z289,z4,z6]),(0,[z293,z2,z8,z3,z4,z517]),(0,[z20,z2,z8,z242,z3,z4]),(0,[z0,z8,z3,z4,z6,z1496]),(0,[z0,z8,z73,z3,z27,z6]),(0,[z2,z8,z3,z4,z1497,z6]),(0,[z2,z8,z1498,z3,z4,z6])],[(0,[z0,z2,z1499,z3,z4,z6]),(0,[z1500,z2,z8,z3,z4,z6]),(0,[z0,z1501,z8,z3,z4,z6])]],
   [[(0,[z29,z8,z3,z4,z6,z591]),(0,[z360,z2,z8,z345,z3,z4]),(0,[z1502,z2,z8,z3,z4,z6]),(0,[z392,z24,z8,z82,z4,z6]),(0,[z2,z8,z3,z1503,z4,z6]),(0,[z2,z8,z3,z4,z1504,z6]),(0,[z210,z2,z8,z4,z22,z6]),(0,[z2,z8,z3,z4,z1505,z6])],[(0,[z0,z25,z8,z26,z4,z6])],[(0,[z20,z2,z448,z8,z4,z6]),(0,[z2,z8,z1506,z3,z4,z6]),(0,[z0,z2,z8,z1507,z4,z6]),(0,[z1508,z2,z8,z3,z4,z6])],[(0,[z2,z8,z1509,z3,z4,z6]),(0,[z13,z2,z8,z3,z4,z577]),(0,[z11,z525,z8,z3,z4,z6]),(0,[z155,z80,z2,z8,z4,z6]),(0,[z2,z75,z3,z4,z6,z353])],[(0,[z1510,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z1490,z6])],[(0,[z11,z548,z8,z3,z4,z6]),(0,[z0,z8,z3,z4,z6,z1127]),(0,[z2,z1511,z8,z3,z4,z6]),(0,[z0,z2,z21,z1271,z4,z6]),(0,[z350,z236,z8,z3,z4,z6])],[(1,[z2,z882,z3,z4,z6]),(0,[z2,z1512,z75,z3,z4,z6]),(0,[z160,z2,z8,z3,z4,z754]),(0,[z0,z2,z8,z1513,z4,z6]),(0,[z0,z157,z2,z8,z102,z6]),(0,[z0,z2,z8,z3,z6,z159]),(0,[z0,z1514,z8,z3,z4,z6])],[(0,[z11,z550,z8,z3,z4,z6]),(0,[z86,z0,z2,z3,z4,z255]),(0,[z0,z25,z8,z4,z6,z287]),(0,[z0,z2,z8,z3,z6,z1515]),(0,[z1516,z2,z8,z3,z4,z6]),(0,[z2,z8,z1458,z227,z4,z6]),(0,[z1517,z2,z8,z3,z4,z6])],[(0,[z101,z2,z8,z179,z4,z6]),(0,[z2,z8,z3,z1518,z4,z6]),(0,[z20,z2,z8,z367,z4,z6]),(0,[z1519,z0,z2,z8,z4,z6])],[(0,[z0,z1520,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z1130,z6]),(0,[z0,z8,z37,z26,z4,z6]),(0,[z1521,z2,z8,z3,z4,z6])],[(0,[z11,z2,z8,z148,z22,z6]),(0,[z29,z2,z1164,z3,z4,z6]),(0,[z1,z29,z73,z3,z4,z6]),(0,[z29,z8,z598,z3,z4,z6]),(0,[z20,z2,z8,z148,z22,z6]),(0,[z0,z1522,z8,z3,z4,z6]),(0,[z210,z2,z8,z91,z4,z6])],[(0,[z2,z8,z3,z4,z6,z1523]),(0,[z2,z8,z3,z4,z6,z1524]),(0,[z33,z2,z882,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1525]),(0,[z1526,z2,z8,z3,z4,z6]),(0,[z108,z0,z48,z8,z3,z6]),(0,[z0,z2,z8,z284,z4,z6]),(0,[z2,z8,z1527,z3,z4,z6]),(0,[z431,z0,z2,z4,z6,z366])],[(0,[z2,z8,z3,z4,z6,z1528]),(0,[z58,z2,z8,z3,z206,z6]),(0,[z2,z8,z1529,z3,z4,z6])],[(0,[z178,z8,z3,z4,z12,z6]),(0,[z1228,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z757,z6]),(0,[z0,z461,z73,z3,z4,z6]),(0,[z149,z8,z3,z94,z4,z6]),(0,[z0,z2,z1271,z53,z4,z6]),(0,[z1530,z2,z8,z3,z4,z6]),(0,[z1531,z2,z8,z3,z4,z6]),(0,[z131,z2,z8,z168,z3,z6])],[(0,[z11,z48,z488,z3,z4,z6]),(0,[z0,z219,z2,z8,z4,z6]),(0,[z86,z0,z165,z3,z4,z103]),(0,[z350,z2,z8,z3,z4,z453]),(0,[z0,z8,z1532,z3,z4,z6])],[(0,[z20,z2,z127,z8,z4,z6])]],
   [[(0,[z11,z2,z1072,z3,z4,z6]),(0,[z29,z2,z1046,z3,z4,z6]),(0,[z1533,z0,z2,z3,z4,z6]),(0,[z0,z2,z1534,z3,z4,z6]),(0,[z0,z2,z8,z3,z1535,z6]),(0,[z0,z535,z2,z4,z6,z353])],[(0,[z11,z2,z8,z168,z3,z6]),(0,[z2,z8,z302,z3,z4,z6]),(0,[z153,z29,z8,z3,z254,z6]),(0,[z20,z2,z8,z168,z3,z6]),(0,[z0,z2,z1536,z3,z4,z6]),(0,[z13,z2,z8,z4,z181,z105]),(0,[z1537,z2,z8,z3,z4,z6]),(0,[z1538,z2,z8,z3,z4,z6]),(0,[z39,z459,z2,z8,z3,z6])],[(0,[z2,z8,z748,z3,z4,z6]),(0,[z20,z165,z8,z3,z4,z6]),(0,[z2,z8,z1539,z3,z4,z6]),(0,[z951,z8,z3,z4,z393,z6]),(0,[z250,z2,z8,z227,z4,z6])],[(0,[z11,z2,z1074,z3,z4,z6]),(0,[z128,z2,z382,z3,z4,z6]),(0,[z2,z8,z3,z4,z6,z754]),(0,[z490,z8,z73,z3,z4,z6]),(0,[z1540,z2,z8,z3,z4,z6]),(0,[z1541,z2,z8,z3,z4,z6]),(0,[z31,z0,z2,z3,z1142,z6]),(0,[z0,z2,z8,z4,z844,z6]),(0,[z0,z475,z8,z4,z203,z6])],[(0,[z11,z630,z8,z3,z4,z6]),(0,[z39,z2,z8,z75,z3,z36]),(0,[z0,z2,z8,z3,z185,z6]),(0,[z1542,z2,z8,z3,z4,z6]),(0,[z164,z8,z3,z94,z4,z6]),(0,[z1543,z270,z8,z3,z4,z6])],[(0,[z11,z340,z8,z3,z4,z6]),(0,[z20,z2,z8,z4,z102,z6]),(0,[z0,z2,z1544,z3,z4,z6])],[(0,[z11,z80,z2,z8,z4,z6]),(0,[z301,z29,z8,z3,z4,z6]),(0,[z20,z80,z2,z8,z4,z6]),(0,[z109,z20,z2,z8,z4,z6]),(0,[z153,z144,z8,z3,z4,z6]),(0,[z153,z0,z8,z3,z1490,z6]),(0,[z1381,z0,z2,z4,z102,z6]),(0,[z158,z8,z3,z4,z12,z6]),(0,[z52,z350,z2,z8,z4,z6]),(0,[z782,z2,z8,z3,z4,z6])],[(0,[z11,z48,z494,z3,z4,z6]),(0,[z57,z11,z2,z8,z3,z6]),(0,[z0,z2,z8,z3,z4,z1545]),(0,[z116,z8,z75,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1546]),(0,[z161,z0,z2,z21,z8,z4])],[(0,[z11,z2,z8,z3,z6,z521]),(0,[z11,z8,z3,z4,z223,z6]),(0,[z170,z278,z110,z3,z4,z6]),(0,[z214,z20,z8,z3,z4,z6]),(0,[z0,z24,z8,z529,z4,z6]),(0,[z0,z2,z3,z4,z1547,z6])],[(0,[z0,z2,z3,z1312,z4,z6]),(0,[z2,z8,z3,z4,z6,z92]),(0,[z433,z46,z2,z8,z4,z6]),(0,[z0,z2,z8,z3,z4,z1053])],[(0,[z11,z8,z3,z4,z6,z226]),(0,[z0,z1548,z8,z3,z4,z6]),(0,[z0,z8,z3,z4,z1490,z6])],[(0,[z46,z2,z8,z3,z138,z6]),(0,[z256,z0,z8,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z1549]),(0,[z1165,z8,z75,z3,z4,z6]),(0,[z0,z2,z8,z1550,z4,z6]),(0,[z951,z2,z8,z3,z4,z6]),(0,[z221,z2,z3,z4,z6,z126])],[(0,[z1278,z11,z2,z3,z4,z6]),(0,[z29,z8,z3,z4,z195,z6]),(0,[z80,z29,z2,z8,z4,z6]),(0,[z29,z8,z3,z4,z6,z618]),(0,[z33,z2,z675,z3,z4,z6]),(0,[z2,z8,z1551,z3,z4,z6]),(0,[z0,z2,z8,z55,z6,z623])],[(0,[z1552,z2,z8,z3,z4,z6]),(0,[z0,z1,z37,z73,z4,z6]),(0,[z360,z0,z1,z2,z3,z4]),(0,[z0,z2,z8,z1553,z4,z6]),(0,[z93,z8,z3,z4,z12,z6]),(0,[z0,z2,z8,z91,z55,z6]),(0,[z161,z0,z2,z8,z148,z4])],[(0,[z11,z607,z8,z3,z4,z6]),(0,[z0,z2,z61,z3,z6,z325]),(0,[z0,z2,z148,z130,z22,z6]),(1,[z39,z0,z2,z8,z215])],[(0,[z0,z2,z8,z1554,z4,z6]),(0,[z1555,z0,z2,z8,z3,z6]),(0,[z0,z48,z292,z3,z4,z6]),(0,[z2,z8,z3,z6,z159,z114]),(0,[z1256,z475,z8,z3,z4,z6])]],
   [[(0,[z141,z0,z2,z341,z4,z6]),(0,[z0,z8,z148,z195,z22,z6])],[(0,[z1556,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z1557,z6])],[(0,[z107,z120,z8,z3,z4,z6]),(0,[z118,z51,z8,z3,z4,z6]),(0,[z29,z2,z8,z168,z3,z6]),(0,[z332,z2,z8,z3,z4,z6]),(0,[z39,z141,z20,z2,z8,z4]),(0,[z2,z8,z3,z4,z6,z1558]),(0,[z2,z8,z75,z4,z6,z181]),(0,[z0,z2,z3,z6,z534,z428]),(0,[z360,z52,z0,z2,z3,z4]),(0,[z212,z0,z24,z8,z4,z6]),(0,[z0,z2,z3,z6,z353,z357])],[(0,[z11,z8,z3,z4,z642,z6]),(0,[z11,z87,z8,z3,z4,z12]),(0,[z11,z2,z3,z4,z130,z6]),(0,[z0,z759,z8,z3,z4,z6]),(0,[z1487,z2,z8,z3,z4,z6]),(0,[z80,z2,z110,z8,z4,z6]),(0,[z20,z87,z8,z3,z4,z12]),(0,[z20,z2,z8,z380,z4,z6]),(0,[z20,z2,z3,z4,z6,z428]),(0,[z20,z2,z8,z3,z6,z534]),(0,[z18,z101,z0,z2,z4,z6]),(0,[z2,z8,z3,z4,z6,z1559]),(0,[z1560,z2,z8,z3,z4,z6])],[(0,[z0,z1409,z8,z3,z4,z6]),(0,[z8,z75,z3,z4,z6,z439]),(0,[z0,z2,z8,z4,z203,z362]),(0,[z0,z8,z26,z889,z4,z6]),(0,[z0,z28,z87,z2,z3,z4]),(0,[z1561,z2,z8,z3,z4,z6])],[(0,[z11,z644,z8,z3,z4,z6]),(0,[z2,z8,z1562,z3,z4,z6]),(0,[z789,z2,z8,z284,z4,z6]),(0,[z1563,z2,z8,z3,z4,z6])],[(0,[z49,z11,z143,z8,z3,z4]),(0,[z0,z2,z1512,z3,z4,z6]),(0,[z1564,z2,z8,z3,z4,z6]),(0,[z141,z131,z2,z8,z4,z169])],[(0,[z0,z2,z8,z296,z4,z6]),(0,[z0,z8,z1565,z3,z4,z6]),(0,[z0,z8,z3,z4,z1566,z6])],[(0,[z445,z11,z8,z3,z4,z6]),(0,[z1567,z2,z8,z3,z4,z6])],[(0,[z11,z475,z8,z3,z4,z6]),(0,[z29,z2,z8,z3,z6,z521]),(0,[z20,z2,z8,z4,z387,z6]),(0,[z1568,z2,z8,z3,z4,z6]),(0,[z1569,z0,z8,z3,z4,z6]),(0,[z431,z0,z2,z3,z4,z6]),(0,[z8,z3,z4,z6,z43,z1324]),(0,[z1570,z0,z8,z3,z4,z6]),(0,[z39,z141,z0,z2,z8,z148])],[(0,[z1571,z0,z2,z8,z4,z6]),(0,[z360,z0,z8,z26,z3,z4]),(0,[z0,z87,z8,z3,z4,z420]),(0,[z2,z8,z869,z263,z4,z6])],[(0,[z0,z2,z8,z1572,z4,z6]),(0,[z0,z2,z8,z3,z1573,z6]),(0,[z177,z261,z0,z2,z3,z6]),(0,[z414,z2,z21,z8,z4,z6])],[(0,[z31,z11,z2,z3,z32,z6]),(0,[z52,z20,z2,z324,z4,z6]),(0,[z2,z8,z288,z4,z206,z6]),(0,[z8,z718,z609,z3,z4,z6])],[(0,[z1305,z11,z2,z8,z4,z6]),(0,[z413,z11,z8,z3,z4,z6]),(0,[z261,z0,z2,z8,z3,z6]),(0,[z0,z270,z8,z3,z4,z6]),(0,[z877,z2,z8,z263,z4,z6]),(0,[z431,z221,z2,z3,z4,z6])],[(0,[z11,z8,z586,z3,z4,z6]),(0,[z20,z2,z8,z299,z4,z6]),(0,[z2,z8,z75,z3,z1432,z6]),(0,[z0,z8,z1574,z3,z4,z6])],[(0,[z178,z2,z8,z91,z4,z6]),(0,[z52,z0,z2,z37,z4,z6]),(0,[z49,z158,z8,z3,z4,z76])]],
   [[(0,[z20,z2,z8,z544,z4,z6]),(0,[z350,z2,z8,z3,z4,z6]),(0,[z0,z24,z8,z889,z4,z6]),(0,[z1575,z2,z8,z3,z4,z6]),(0,[z2,z8,z1576,z3,z4,z6]),(0,[z0,z2,z8,z4,z6,z1577])],[(0,[z46,z2,z8,z14,z218,z6]),(0,[z177,z0,z3,z4,z6,z591]),(0,[z1578,z2,z8,z3,z4,z6])],[(0,[z1032,z0,z2,z8,z4,z6]),(0,[z20,z2,z8,z624,z4,z6]),(0,[z20,z8,z3,z4,z6,z591]),(0,[z2,z8,z1579,z3,z4,z6]),(0,[z164,z87,z8,z3,z4,z12]),(0,[z2,z8,z1580,z3,z4,z6]),(0,[z86,z2,z3,z4,z202,z103]),(0,[z221,z8,z3,z4,z6,z35])],[(0,[z29,z8,z609,z3,z4,z6]),(0,[z49,z0,z28,z8,z3,z4]),(0,[z8,z200,z303,z3,z4,z6]),(0,[z141,z269,z2,z8,z4,z6]),(0,[z1581,z2,z8,z3,z4,z6]),(0,[z459,z2,z8,z3,z47,z6]),(0,[z1582,z2,z8,z3,z4,z6]),(0,[z44,z2,z8,z83,z4,z6])],[(0,[z29,z87,z8,z3,z4,z12]),(0,[z29,z2,z3,z4,z130,z6]),(0,[z0,z2,z8,z1583,z4,z6])],[(0,[z161,z153,z0,z2,z8,z3]),(0,[z1584,z2,z8,z3,z4,z6]),(0,[z2,z8,z4,z1084,z123,z6]),(0,[z1585,z2,z8,z3,z4,z6])],[(0,[z29,z2,z8,z1117,z4,z6]),(0,[z33,z2,z3,z4,z699,z6]),(0,[z0,z2,z8,z1586,z4,z6]),(0,[z360,z452,z0,z2,z8,z3]),(0,[z0,z2,z8,z4,z6,z1587])],[(0,[z1588,z0,z2,z3,z4,z6]),(0,[z0,z1589,z8,z3,z4,z6]),(0,[z39,z0,z2,z8,z215,z6])],[(0,[z374,z29,z2,z3,z4,z6]),(0,[z20,z2,z8,z473,z4,z6]),(0,[z86,z49,z0,z1,z3,z4]),(0,[z0,z2,z8,z4,z203,z993])],[(0,[z20,z2,z8,z75,z4,z6]),(0,[z20,z2,z8,z437,z4,z6]),(0,[z48,z162,z75,z3,z4,z6]),(0,[z1460,z116,z8,z3,z4,z6]),(0,[z2,z8,z3,z1590,z4,z6]),(0,[z431,z214,z0,z3,z4,z6])],[],[(0,[z708,z8,z75,z3,z4,z6]),(0,[z8,z75,z3,z4,z6,z35]),(0,[z2,z8,z75,z4,z218,z6]),(0,[z0,z2,z8,z37,z4,z6]),(0,[z269,z8,z303,z3,z4,z6]),(0,[z250,z2,z61,z3,z96,z6])],[(0,[z20,z2,z8,z253,z4,z6]),(0,[z1591,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z1592,z6]),(0,[z1593,z2,z8,z3,z4,z6])],[(0,[z49,z11,z8,z3,z4,z577]),(0,[z2,z8,z3,z4,z6,z1594]),(0,[z11,z697,z8,z3,z4,z6]),(0,[z0,z2,z8,z1134,z4,z6]),(0,[z2,z75,z3,z4,z6,z342]),(0,[z0,z2,z8,z3,z4,z1595]),(0,[z2,z8,z3,z4,z6,z1596]),(0,[z0,z2,z8,z4,z6,z366])],[(0,[z51,z2,z8,z3,z4,z6]),(0,[z301,z33,z8,z3,z4,z6]),(0,[z170,z2,z504,z3,z4,z6]),(0,[z0,z2,z8,z3,z1597,z6])],[(0,[z178,z48,z8,z3,z4,z6]),(0,[z161,z20,z2,z8,z3,z4]),(0,[z2,z8,z3,z4,z6,z1598]),(0,[z0,z1430,z2,z8,z4,z6])]],
   [[(0,[z0,z2,z8,z4,z1233,z6]),(0,[z20,z634,z2,z8,z4,z6]),(0,[z2,z8,z284,z75,z4,z6]),(0,[z2,z8,z345,z152,z3,z6]),(0,[z49,z0,z8,z3,z27,z6]),(0,[z1599,z2,z8,z3,z4,z6])],[(0,[z1600,z0,z2,z8,z3,z6])],[(0,[z1543,z2,z8,z3,z4,z6]),(0,[z0,z2,z8,z3,z1601,z6]),(0,[z24,z2,z8,z289,z4,z6]),(0,[z747,z0,z2,z8,z4,z6]),(0,[z0,z2,z8,z55,z844,z6])],[(0,[z178,z2,z8,z3,z4,z6]),(0,[z11,z2,z8,z100,z4,z203]),(0,[z0,z1602,z8,z3,z4,z6]),(0,[z2,z8,z75,z617,z4,z6]),(0,[z49,z0,z28,z3,z4,z76]),(0,[z0,z2,z227,z4,z5,z6]),(0,[z2,z8,z3,z1603,z4,z6]),(0,[z8,z3,z4,z6,z439,z114])],[(0,[z66,z2,z8,z179,z4,z6]),(0,[z0,z8,z3,z4,z336,z6]),(0,[z2,z8,z3,z4,z6,z1604]),(0,[z86,z0,z48,z87,z3,z4]),(0,[z2,z8,z1605,z3,z4,z6])],[(0,[z153,z11,z8,z3,z138,z6]),(0,[z0,z2,z8,z3,z1606,z6]),(0,[z29,z8,z3,z4,z592,z6]),(0,[z2,z75,z3,z4,z6,z126]),(0,[z0,z2,z1607,z3,z4,z6])],[(0,[z11,z8,z748,z3,z4,z6]),(0,[z704,z2,z8,z3,z4,z105]),(0,[z160,z2,z8,z3,z4,z487]),(0,[z13,z8,z3,z4,z591,z105])],[(0,[z11,z2,z8,z4,z6,z9]),(0,[z80,z160,z2,z8,z4,z6]),(0,[z20,z2,z8,z91,z258,z6]),(0,[z0,z1112,z8,z3,z4,z6])],[(0,[z214,z11,z8,z3,z4,z6]),(0,[z0,z2,z1608,z3,z4,z6]),(0,[z0,z1220,z2,z8,z4,z6])],[(0,[z11,z540,z8,z3,z4,z6]),(0,[z107,z8,z345,z3,z4,z6]),(0,[z0,z2,z8,z3,z1160,z6]),(0,[z0,z2,z8,z4,z6,z1609]),(0,[z2,z8,z1610,z3,z4,z6]),(0,[z978,z0,z8,z3,z4,z6]),(0,[z20,z2,z8,z4,z6,z384]),(0,[z0,z2,z8,z1611,z4,z6]),(0,[z0,z2,z8,z4,z6,z1612]),(0,[z0,z2,z8,z1613,z4,z6])],[(0,[z261,z44,z2,z8,z3,z6]),(0,[z0,z48,z8,z284,z4,z6]),(0,[z49,z108,z0,z8,z3,z6]),(0,[z1614,z2,z8,z3,z4,z6]),(0,[z52,z0,z2,z4,z67,z6]),(0,[z0,z2,z8,z3,z1615,z6])],[(0,[z20,z2,z8,z4,z435,z6]),(0,[z20,z2,z277,z8,z4,z6]),(0,[z51,z8,z3,z4,z12,z6]),(0,[z0,z2,z8,z1616,z4,z6]),(0,[z234,z165,z8,z3,z4,z6])],[(0,[z11,z28,z2,z3,z4,z6]),(0,[z158,z2,z8,z3,z4,z6]),(0,[z459,z2,z8,z3,z4,z6]),(0,[z141,z20,z2,z8,z4,z517]),(0,[z20,z28,z2,z3,z4,z6]),(0,[z20,z2,z8,z346,z4,z6]),(0,[z177,z2,z3,z4,z34,z6]),(0,[z0,z2,z8,z152,z242,z3]),(0,[z2,z8,z302,z3,z27,z6]),(0,[z52,z414,z2,z8,z4,z6]),(0,[z0,z2,z8,z1617,z4,z6]),(0,[z0,z2,z8,z966,z4,z6]),(0,[z1465,z165,z8,z3,z4,z6]),(0,[z431,z0,z3,z4,z6,z35])],[(0,[z0,z2,z8,z3,z1251,z6]),(0,[z20,z2,z8,z112,z4,z6]),(0,[z0,z2,z8,z1618,z4,z6]),(0,[z600,z433,z2,z8,z4,z6]),(0,[z0,z48,z162,z3,z4,z6]),(0,[z2,z1619,z8,z3,z4,z6]),(0,[z1620,z2,z8,z3,z4,z6])],[(0,[z11,z8,z3,z4,z195,z6]),(0,[z20,z8,z3,z4,z195,z6]),(0,[z39,z20,z2,z8,z91,z6]),(0,[z0,z2,z8,z3,z4,z1621]),(0,[z0,z2,z8,z3,z1622,z6]),(0,[z1623,z2,z8,z3,z4,z6]),(0,[z1448,z2,z8,z3,z4,z6])],[(0,[z39,z29,z2,z8,z3,z36]),(0,[z33,z2,z60,z3,z4,z6]),(0,[z2,z8,z75,z725,z4,z6]),(0,[z360,z0,z2,z8,z3,z4]),(0,[z93,z48,z8,z3,z4,z6]),(0,[z39,z0,z116,z8,z3,z6]),(0,[z141,z0,z2,z8,z4,z169])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 473) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 473).take 475) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 948).take 470) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1418).take 141) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1559)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [473, 475, 470, 141] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 83).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 83).take 91).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 174).take 82).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 256).take 84).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 340).take 80).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 420).take 88).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 508).take 4).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [83, 91, 82, 84, 80, 88, 4] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_nil pcend)))))))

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

end PEqualNP.Outside.L_meta_83291

theorem PEqualNP.Outside.L_meta_83291 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903367168 * 2 ^ 32 + 2827528192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903367168 * 2 ^ 32 + 2827528192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83291.solve