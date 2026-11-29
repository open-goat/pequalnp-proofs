import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83719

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

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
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

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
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
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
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
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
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

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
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
  Nat.testBit (3941132936 * 2 ^ 32 + 3936414336) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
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
  [(0x00020d84ac156156#64 ++ 0x000106c2560ab0ab#64 ++ 0xf79e1f8ffc7fe3ff#64 ++ 0x7bcf0fc7fe3ff1ff#64 : BitVec 256),
   (0x03a8e2b255b30cca#64 ++ 0x01d471592ad98665#64 ++ 0xbfe9e3f27fb31ccf#64 ++ 0xdff4f1f93fd98e67#64 : BitVec 256),
   (0x0c51745c62c2b70c#64 ++ 0x8628ba2e31615b86#64 ++ 0x3ff1fc7c63c3ff0f#64 ++ 0x9ff8fe3e31e1ff87#64 : BitVec 256),
   (0x107c006b03681aa0#64 ++ 0x083e003581b40d50#64 ++ 0xdbfe007f83fc1ff1#64 ++ 0xedff003fc1fe0ff8#64 : BitVec 256),
   (0xa57fbb8003ffc000#64 ++ 0x52bfddc001ffe000#64 ++ 0x1d7fff8003ffe000#64 ++ 0x0ebfffc001fff000#64 : BitVec 256),
   (0x7a7fdf7ff8000000#64 ++ 0x3d3fefbffc000000#64 ++ 0x1e7ffffffc000000#64 ++ 0x0f3ffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [10, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z1 : W := mkw 0x0028002201200880 0x0014001100900440 0x9be8007203b01cc1 0xcdf4003901d80e60

def z2 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z3 : W := mkw 0x0800445c6000370c 0x8400222e30001b86 0x2280007c60001f0f 0x9140003e30000f87

def z4 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z5 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z6 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z7 : W := mkw 0x5a00447ff800370c 0xad00223ffc001b86 0x2280007ffc001f0f 0x9140003ffe000f87

def z8 : W := mkw 0x7e7fff7ffac2b70c 0xbf3fffbffd615b86 0x3fffffffffc3ff0f 0x9fffffffffe1ff87

def z9 : W := mkw 0x0451300002c28000 0x0228980001614000 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z10 : W := mkw 0xff7ffffffbffc000 0x7fbffffffdffe000 0x1f7fffffffffe000 0x0fbffffffffff000

def z11 : W := mkw 0x0453398002d7c000 0x02299cc0016be000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z12 : W := mkw 0x00020d04a8046114 0x000106825402308a 0x40161c0d804ce330 0x200b0e06c0267198

def z13 : W := mkw 0x0180208005b30cca 0x00c0104002d98665 0xa180000003b31ccf 0xd0c0000001d98e67

def z14 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z15 : W := mkw 0x00020d04a8000000 0x0001068254000000 0x161e1f8ffc000000 0x0b0f0fc7fe000000

def z16 : W := mkw 0xa503bb800097c000 0x5281ddc0004be000 0x0401ff800003e000 0x0200ffc00001f000

def z17 : W := mkw 0x028040b254110cca 0x014020592a088665 0xb78803f27c331ccf 0xdbc401f93e198e67

def z18 : W := mkw 0xa557bb8002dfc000 0x52abddc0016fe000 0x0417ff80004fe000 0x020bffc00027f000

def z19 : W := mkw 0x0050000002400000 0x0028000001200000 0x1970000003c00000 0x0cb8000001e00000

def z20 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0xe40e1f83fc3fe0fe 0x72070fc1fe1ff07f

def z21 : W := mkw 0x10000023000008a0 0x0800001180000450 0xc0000003800000f0 0x60000001c0000078

def z22 : W := mkw 0x5a00447ff8001aa0 0x2d00223ffc000d50 0xc280007ffc001ff1 0xe140003ffe000ff8

def z23 : W := mkw 0x7a7fdf7ffb681aa0 0x3d3fefbffdb40d50 0xdffffffffffc1ff1 0xeffffffffffe0ff8

def z24 : W := mkw 0x6a03df14f8000000 0x3501ef8a7c000000 0x0401ff807c000000 0x0200ffc03e000000

def z25 : W := mkw 0x307f9b6b03681aa0 0x183fcdb581b40d50 0xdfffffff83fc1ff1 0xefffffffc1fe0ff8

def z26 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0x24001f807c03e00e 0x12000fc03e01f007

def z27 : W := mkw 0x007c000003680000 0x003e000001b40000 0x197e000003fc0000 0x0cbf000001fe0000

def z28 : W := mkw 0x00000404ac002156 0x00000202560010ab 0xe280000ffc0003ff 0x71400007fe0001ff

def z29 : W := mkw 0xa57db20003ea8000 0x52bed90001f54000 0x0861e00003800000 0x0430f00001c00000

def z30 : W := mkw 0xb57fbbeb03ffdaa0 0x5abfddf581ffed50 0xdfffffff83fffff1 0xefffffffc1fffff8

def z31 : W := mkw 0x107c006b03680000 0x083e003581b40000 0x1b7e007f83fc0000 0x0dbf003fc1fe0000

def z32 : W := mkw 0x0c51705842c29608 0x8628b82c21614b04 0x3fe1e07063831c0f 0x9ff0f03831c18e07

def z33 : W := mkw 0x0000008004156156 0x00000040020ab0ab 0xe1800000007fe3ff 0x70c00000003ff1ff

def z34 : W := mkw 0x7a7dd27b50000000 0x3d3ee93da8000000 0x0861e07000000000 0x0430f03800000000

def z35 : W := mkw 0x0000601040820408 0x0000300820410204 0x3fe1e07063831c0f 0x9ff0f03831c18e07

def z36 : W := mkw 0x1c7d747f63eabfac 0x8e3eba3fb1f55fd6 0xfffffc7fe3ffffff 0xfffffe3ff1ffffff

def z37 : W := mkw 0x000209808c156156 0x000104c0460ab0ab 0xe18e03839c7fe3ff 0x70c701c1ce3ff1ff

def z38 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0x0860007003801c00 0x8430003801c00e00

def z39 : W := mkw 0x7bfffffffc93044a 0x3dfffffffe498225 0x3e7ffffffc03000e 0x1f3ffffffe018007

def z40 : W := mkw 0x0228c23250000000 0x0114611928000000 0x1e69e3f27c000000 0x0f34f1f93e000000

def z41 : W := mkw 0x7bfffffffdb30cca 0x3dfffffffed98665 0xbfffffffffb31ccf 0xdfffffffffd98e67

def z42 : W := mkw 0x04533d84aed7e156 0x02299ec2576bf0ab 0xffffff8fffffe3ff 0x7fffffc7fffff1ff

def z43 : W := mkw 0x1000006b00001aa0 0x0800003580000d50 0xc280007f80001ff1 0xe140003fc0000ff8

def z44 : W := mkw 0x0c51144c2240b304 0x86288a2611205982 0x00101c0c0040e300 0x00080e0600207180

def z45 : W := mkw 0x13fce2fb57fb1eea 0x09fe717dabfd8f75 0xffffe3ffffff1fff 0xfffff1ffffff8fff

def z46 : W := mkw 0xb57fbfefaffffbf6 0x5abfdff7d7fffdfb 0xffffffffffffffff 0xffffffffffffffff

def z47 : W := mkw 0xa12e8b80013d4000 0x509745c0009ea000 0x151e1f80007fe000 0x0a8f0fc0003ff000

def z48 : W := mkw 0x107e0defaf7d7bf6 0x083f06f7d7bebdfb 0xfffe1fffffffffff 0xffff0fffffffffff

def z49 : W := mkw 0x0000008004110042 0x0000004002088021 0xb78803827c3300cf 0x5bc401c13e198067

def z50 : W := mkw 0x0000040420002104 0x0000020210001082 0x37901c0c6043e30f 0x1bc80e063021f187

def z51 : W := mkw 0x0c51705842c29608 0x8628b82c21614b04 0x0861e07003801c00 0x8430f03801c00e00

def z52 : W := mkw 0x0851545c60000000 0x0428aa2e30000000 0x1e71fc7c60000000 0x0f38fe3e30000000

def z53 : W := mkw 0x0c51705842c29608 0x8628b82c21614b04 0x1d71fc7003c3fc00 0x8eb8fe3801e1fe00

def z54 : W := mkw 0x84000000024cc000 0x4200000001266000 0x00000000004ce000 0x0000000000267000

def z55 : W := mkw 0x0000000003681aa0 0x0000000001b40d50 0xc180000003fc1ff1 0xe0c0000001fe0ff8

def z56 : W := mkw 0x03aa8ba29d3548d2 0x01d545d14e9aa469 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z57 : W := mkw 0x0401300000828000 0x0200980000414000 0x0401fc000003e000 0x0200fe000001f000

def z58 : W := mkw 0x81000080013d4000 0x40800040009ea000 0x00000000003c0000 0x00000000001e0000

def z59 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0x361e1f8ffc03e00e 0x1b0f0fc7fe01f007

def z60 : W := mkw 0x0280403254000cca 0x014020192a000665 0xa28000727c001ccf 0xd14000393e000e67

def z61 : W := mkw 0x7a7fdf7ffb680000 0x3d3fefbffdb40000 0x1f7ffffffffc0000 0x0fbffffffffe0000

def z62 : W := mkw 0x7a7fdf7ff9200880 0x3d3fefbffc900440 0x9fffffffffb01cc1 0xcfffffffffd80e60

def z63 : W := mkw 0x8500208003ffc000 0x4280104001ffe000 0x0100000003ffe000 0x0080000001fff000

def z64 : W := mkw 0xa457390002cec000 0x522b9c8001676000 0x1d77fc0003cfe000 0x0ebbfe0001e7f000

def z65 : W := mkw 0x00020d04a8002104 0x0001068254001082 0x379e1f8ffc43e30f 0x1bcf0fc7fe21f187

def z66 : W := mkw 0xa7fffbb257ffccca 0x53fffdd92bffe665 0xbffffff27ffffccf 0xdffffff93ffffe67

def z67 : W := mkw 0x147d306b03ea9aa0 0x0a3e983581f54d50 0xdffffc7f83fffff1 0xeffffe3fc1fffff8

def z68 : W := mkw 0x0380e21050820408 0x01c0710828410204 0x0001e00000000000 0x0000f00000000000

def z69 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0xdfffff8f83ffe3f1 0x6fffffc7c1fff1f8

def z70 : W := mkw 0x207f9f04a8000000 0x103fcf8254000000 0x1e7fff8ffc000000 0x0f3fffc7fe000000

def z71 : W := mkw 0x5a7c447ff8000000 0x2d3e223ffc000000 0x1a7e007ffc000000 0x0d3f003ffe000000

def z72 : W := mkw 0x0c531d4caa44f314 0x86298ea65522798a 0x40161c0d804ce330 0x200b0e06c0267198

def z73 : W := mkw 0xa57fbf84afffe156 0x52bfdfc257fff0ab 0xffffff8fffffe3ff 0x7fffffc7fffff1ff

def z74 : W := mkw 0x0400200002c2b70c 0x8200100001615b86 0x2180000003c3ff0f 0x90c0000001e1ff87

def z75 : W := mkw 0x107c006b00000000 0x083e003580000000 0x1a7e007f80000000 0x0d3f003fc0000000

def z76 : W := mkw 0xa503bb8003ffc000 0x5281ddc001ffe000 0x0501ff8003ffe000 0x0280ffc001fff000

def z77 : W := mkw 0x0450204802c2b70c 0x8228102401615b86 0x3bf0007c03c3ff0f 0x9df8003e01e1ff87

def z78 : W := mkw 0x01800080053108c2 0x00c0004002988461 0x80000000003000c0 0x4000000000180060

def z79 : W := mkw 0x0200c21050000000 0x0100610828000000 0x0401e3807c000000 0x0200f1c03e000000

def z80 : W := mkw 0x0380e2905493044a 0x01c071482a498225 0x2401e3807c03000e 0x1200f1c03e018007

def z81 : W := mkw 0x0451304802c29200 0x0228982401614900 0x1ff1fc7c03c3ff01 0x8ff8fe3e01e1ff80

def z82 : W := mkw 0x0ff9f6fe77f3bfce 0x87fcfb7f3bf9dfe7 0xbff9fffe7ff3ffcf 0xdffcffff3ff9ffe7

def z83 : W := mkw 0x0180208005b30cca 0x00c0104002d98665 0xb78803827fb31ccf 0xdbc401c13fd98e67

def z84 : W := mkw 0x7a7dd67ff8000000 0x3d3eeb3ffc000000 0x0a61e07ffc000000 0x0530f03ffe000000

def z85 : W := mkw 0x0002098000154000 0x000104c0000aa000 0x04001f800003e000 0x02000fc00001f000

def z86 : W := mkw 0x03a882a2153108c2 0x01d441510a988461 0x800803821c3000c0 0x400401c10e180060

def z87 : W := mkw 0x78571d4da8000000 0x3c2b8ea6d4000000 0x00161c0d80000000 0x000b0e06c0000000

def z88 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0xc86e007383bc1cf0 0xe4370039c1de0e78

def z89 : W := mkw 0x1800447f60003fac 0x8c00223fb0001fd6 0xe280007fe0001fff 0xf140003ff0000fff

def z90 : W := mkw 0x727f9b2398000000 0x393fcd91cc000000 0x1c7fff839c000000 0x0e3fffc1ce000000

def z91 : W := mkw 0x0080000004000cca 0x0040000002000665 0xa080000000001ccf 0xd040000000000e67

def z92 : W := mkw 0xa4571900024cc000 0x522b8c8001266000 0x00161c00004ce000 0x000b0e0000267000

def z93 : W := mkw 0x7a2fdf37f8000000 0x3d17ef9bfc000000 0x040fff83fc000000 0x0207ffc1fe000000

def z94 : W := mkw 0x5a00447ff8000000 0x2d00223ffc000000 0x0200007ffc000000 0x0100003ffe000000

def z95 : W := mkw 0x0382ef94fc97655e 0x01c177ca7e4bb2af 0xf79fff8ffc7fe3ff 0x7bcfffc7fe3ff1ff

def z96 : W := mkw 0x11fc20eb07fb1eea 0x08fe107583fd8f75 0xfbfe007f83ff1fff 0xfdff003fc1ff8fff

def z97 : W := mkw 0xad7fffdc63ffc000 0x56bfffee31ffe000 0x1f7ffffc63ffe000 0x0fbffffe31fff000

def z98 : W := mkw 0x000209808c154052 0x000104c0460aa029 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z99 : W := mkw 0x0c0174146082a50c 0x8600ba0a30415286 0x2401fc006003e00e 0x1200fe003001f007

def z100 : W := mkw 0xb57db26b03ea9aa0 0x5abed93581f54d50 0x0861e07003801c00 0x8430f03801c00e00

def z101 : W := mkw 0x0002098000154000 0x000104c0000aa000 0x151e1f80007fe000 0x0a8f0fc0003ff000

def z102 : W := mkw 0xa12e8f84ad3d6156 0x509747c2569eb0ab 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z103 : W := mkw 0x038060b255b30cca 0x01c030592ad98665 0xa38000727fb31ccf 0xd1c000393fd98e67

def z104 : W := mkw 0x1000046fac003bf6 0x08000237d6001dfb 0xe280007ffc001fff 0xf140003ffe000fff

def z105 : W := mkw 0x03aaefb6fdb76dde 0x01d577db7edbb6ef 0xffffffffffffffff 0xffffffffffffffff

def z106 : W := mkw 0xa7fffb9057ffc44a 0x53fffdc82bffe225 0x3d7fff807fffe00e 0x1ebfffc03ffff007

def z107 : W := mkw 0x102c0023012808a0 0x0816001180940450 0xc00e0003803c00f0 0x60070001c01e0078

def z108 : W := mkw 0x0000008004156156 0x00000040020ab0ab 0x200000000003e00e 0x100000000001f007

def z109 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x2c61fc706383fc0e 0x9630fe3831c1fe07

def z110 : W := mkw 0x207f9b0000000000 0x103fcd8000000000 0x1c7fff8000000000 0x0e3fffc000000000

def z111 : W := mkw 0x02a8403255200cca 0x015420192a900665 0xbbe800727fb01ccf 0xddf400393fd80e67

def z112 : W := mkw 0x6a03df94fc156156 0x3501efca7e0ab0ab 0x2401ff807c03e00e 0x1200ffc03e01f007

def z113 : W := mkw 0xfe7fdf7ffa4cc000 0x7f3fefbffd266000 0x1e7ffffffc4ce000 0x0f3ffffffe267000

def z114 : W := mkw 0x850020800097c000 0x42801040004be000 0x000000000003e000 0x000000000001f000

def z115 : W := mkw 0x0128a28001b30000 0x0094514000d98000 0x1d69e38003b30000 0x0eb4f1c001d98000

def z116 : W := mkw 0x0100a28000930000 0x0080514000498000 0x0401e38000030000 0x0200f1c000018000

def z117 : W := mkw 0xef03ff94f897c000 0x7781ffca7c4be000 0x0401ff807c03e000 0x0200ffc03e01f000

def z118 : W := mkw 0x0382ef94fc97655e 0x01c177ca7e4bb2af 0x2401ff807c03e00e 0x1200ffc03e01f007

def z119 : W := mkw 0x0000200000820408 0x0000100000410204 0x2180000003831c0f 0x90c0000001c18e07

def z120 : W := mkw 0x1280407b54001eea 0x0940203daa000f75 0xe280007ffc001fff 0xf140003ffe000fff

def z121 : W := mkw 0x6a7fdf14f8000000 0x353fef8a7c000000 0x1c7fff807c000000 0x0e3fffc03e000000

def z122 : W := mkw 0xa503bb800097c000 0x5281ddc0004be000 0x151fff80007fe000 0x0a8fffc0003ff000

def z123 : W := mkw 0xb57fbbc903ffd220 0x5abfdde481ffe910 0x5d7fff8d83ffe330 0x2ebfffc6c1fff198

def z124 : W := mkw 0x68031d04a8000000 0x34018e8254000000 0x00001c0000000000 0x00000e0000000000

def z125 : W := mkw 0xad7fffdc63fff70c 0xd6bfffee31fffb86 0x3ffffffc63ffff0f 0x9ffffffe31ffff87

def z126 : W := mkw 0x0c537ddceed7f75e 0x8629beee776bfbaf 0xffffffffffffffff 0xffffffffffffffff

def z127 : W := mkw 0x5a00447ffc002156 0x2d00223ffe0010ab 0xe280007ffc0003ff 0x7140003ffe0001ff

def z128 : W := mkw 0x7a7fdffffc156156 0x3d3feffffe0ab0ab 0xfffffffffc7fe3ff 0x7ffffffffe3ff1ff

def z129 : W := mkw 0x0180200001a20c88 0x00c0100000d10644 0x0000000003801c00 0x8000000001c00e00

def z130 : W := mkw 0x0851545c62401200 0x0428aa2e31200900 0x1ff1fc7c63c01f01 0x8ff8fe3e31e00f80

def z131 : W := mkw 0x0000000000000000 0x0000000000000000 0xd39e000f807c03f1 0x69cf0007c03e01f8

def z132 : W := mkw 0xa57fbba203ffc880 0x52bfddd101ffe440 0x9ffffff203fffcc1 0xcffffff901fffe60

def z133 : W := mkw 0xad03ff946097e50c 0xd681ffca304bf286 0x2401ff806003e00e 0x1200ffc03001f007

def z134 : W := mkw 0x0050004802401200 0x0028002401200900 0x1bf0007c03c01f01 0x8df8003e01e00f80

def z135 : W := mkw 0x102c006b01281aa0 0x0816003580940d50 0xc28e007f803c1ff1 0xe147003fc01e0ff8

def z136 : W := mkw 0x1000004900001220 0x0800002480000910 0x4000000d80000330 0x20000006c0000198

def z137 : W := mkw 0x722e8b2398000000 0x39174591cc000000 0x000e03839c000000 0x000701c1ce000000

def z138 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0xe1961c0d807fe3ff 0x70cb0e06c03ff1ff

def z139 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xa409e3827c3300ce 0x5204f1c13e198067

def z140 : W := mkw 0x018020800493044a 0x00c0104002498225 0x200000000003000e 0x1000000000018007

def z141 : W := mkw 0xa7fffbb253ffcc88 0x53fffdd929ffe644 0x1d7ffff003fffc00 0x8ebffff801fffe00

def z142 : W := mkw 0x0a79d67e70000000 0x053ceb3f38000000 0x1e79fffe7c000000 0x0f3cffff3e000000

def z143 : W := mkw 0x0000000000001aa0 0x0000000000000d50 0xc080000000001ff1 0xe040000000000ff8

def z144 : W := mkw 0x0850445c6240370c 0x8428222e31201b86 0x3bf0007c63c01f0f 0x9df8003e31e00f87

def z145 : W := mkw 0x78571d4da8046114 0x3c2b8ea6d402308a 0x40161c0d804ce330 0x200b0e06c0267198

def z146 : W := mkw 0x8500208007ffe156 0x4280104003fff0ab 0xe180000003ffe3ff 0x70c0000001fff1ff

def z147 : W := mkw 0x000209808c154052 0x000104c0460aa029 0x000003801c000000 0x000001c00e000000

def z148 : W := mkw 0x107c006b012808a0 0x083e003580940450 0xda7e007f803c00f0 0x6d3f003fc01e0078

def z149 : W := mkw 0xa12e8b80013d4000 0x509745c0009ea000 0x000e0380003c0000 0x000701c0001e0000

def z150 : W := mkw 0x207f9b8000154000 0x103fcdc0000aa000 0x1d7fff80007fe000 0x0ebfffc0003ff000

def z151 : W := mkw 0x00000484ac156156 0x00000242560ab0ab 0xe380000ffc7fe3ff 0x71c00007fe3ff1ff

def z152 : W := mkw 0x00020d84ac110042 0x000106c256088021 0xb79e1f8ffc3300cf 0x5bcf0fc7fe198067

def z153 : W := mkw 0x207d920000000000 0x103ec90000000000 0x0861e00000000000 0x0430f00000000000

def z154 : W := mkw 0x007c000003680000 0x003e000001b40000 0xdbfe000f83fc03f1 0x6dff0007c1fe01f8

def z155 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0xc01e1f8f9c7ce3f0 0x600f0fc7ce3e71f8

def z156 : W := mkw 0x0451701042c28408 0x0228b80821614204 0x3ff1fc7063c3fc0f 0x9ff8fe3831e1fe07

def z157 : W := mkw 0x022acf36f8000000 0x0115679b7c000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z158 : W := mkw 0x102c0023012808a0 0x0816001180940450 0x0000000000000000 0x0000000000000000

def z159 : W := mkw 0x0078006a03601a80 0x003c003501b00d40 0x9bf8007e03f01fc1 0xcdfc003f01f80fe0

def z160 : W := mkw 0x03a8a2a215b308c2 0x01d451510ad98461 0x9d69e3821fb300c0 0x4eb4f1c10fd98060

def z161 : W := mkw 0xb7fffbfb57ffdeea 0x5bfffdfdabffef75 0xffffffffffffffff 0xffffffffffffffff

def z162 : W := mkw 0x0851745c60820408 0x0428ba2e30410204 0x3ff1fc7c63831c0f 0x9ff8fe3e31c18e07

def z163 : W := mkw 0x8551308003ffc000 0x42a8984001ffe000 0x1d71fc0003ffe000 0x0eb8fe0001fff000

def z164 : W := mkw 0x03a8e23251a20c88 0x01d4711928d10644 0x0861e07003801c00 0x8430f03801c00e00

def z165 : W := mkw 0x107c00eb077d7bf6 0x083e007583bebdfb 0xfbfe007f83ffffff 0xfdff003fc1ffffff

def z166 : W := mkw 0xa47f9b00024cc000 0x523fcd8001266000 0x1c7fff80004ce000 0x0e3fffc000267000

def z167 : W := mkw 0x0c0174146082a50c 0x8600ba0a30415286 0x3fe1fc706383fc0f 0x9ff0fe3831c1fe07

def z168 : W := mkw 0x1054004902481220 0x082a002481240910 0x4016000d804c0330 0x200b0006c0260198

def z169 : W := mkw 0x07f9f2b257f38cca 0x03fcf9592bf9c665 0xbff9fff27ff3fccf 0xdffcfff93ff9fe67

def z170 : W := mkw 0xa503bf84ac97e156 0x5281dfc2564bf0ab 0xf79fff8ffc7fe3ff 0x7bcfffc7fe3ff1ff

def z171 : W := mkw 0x000064146082250c 0x0000320a30411286 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z172 : W := mkw 0x0100208001b30000 0x0080104000d98000 0x0100000003b30000 0x0080000001d98000

def z173 : W := mkw 0xa52fbb8001bfc000 0x5297ddc000dfe000 0x040fff80003fe000 0x0207ffc0001ff000

def z174 : W := mkw 0x7a7fdf7ff92808a0 0x3d3fefbffc940450 0xde7ffffffc3c00f0 0x6f3ffffffe1e0078

def z175 : W := mkw 0x0050605842c21608 0x0028302c21610b04 0x3ff1e07c63c31f0f 0x9ff8f03e31e18f87

def z176 : W := mkw 0x78571dcdac156156 0x3c2b8ee6d60ab0ab 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z177 : W := mkw 0x0bf9f6fe75b30cca 0x05fcfb7f3ad98665 0xbff9fffe7fb31ccf 0xdffcffff3fd98e67

def z178 : W := mkw 0x187c447f63683fac 0x8c3e223fb1b41fd6 0xfbfe007fe3fc1fff 0xfdff003ff1fe0fff

def z179 : W := mkw 0x4a004414f8000000 0x2500220a7c000000 0x000000007c000000 0x000000003e000000

def z180 : W := mkw 0x1c55144d2248b324 0x8e2a8a2691245992 0x40161c0d804ce330 0x200b0e06c0267198

def z181 : W := mkw 0xff7ffffff897c000 0x7fbffffffc4be000 0x1e7ffffffc03e000 0x0f3ffffffe01f000

def z182 : W := mkw 0x7a7fdf7ffa401200 0x3d3fefbffd200900 0x1fffffffffc01f01 0x8fffffffffe00f80

def z183 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0xe5801f807c7fe3ff 0x72c00fc03e3ff1ff

def z184 : W := mkw 0xa57db28003ffc000 0x52bed94001ffe000 0x0961e00003ffe000 0x04b0f00001fff000

def z185 : W := mkw 0x0c79747e63e2bf8c 0x863cba3f31f15fc6 0xbff9fc7e63f3ffcf 0xdffcfe3f31f9ffe7

def z186 : W := mkw 0x03a8c2b2553108c2 0x01d461592a988461 0x9e69e3f27c3000c0 0x4f34f1f93e180060

def z187 : W := mkw 0x00020d84a8154000 0x000106c2540aa000 0x171e1f8ffc7fe000 0x0b8f0fc7fe3ff000

def z188 : W := mkw 0x13ace2b355bb0cea 0x09d67159aadd8675 0xffefe3f3ffbf1cff 0xfff7f1f9ffdf8e7f

def z189 : W := mkw 0x7a7fdffffc154052 0x3d3feffffe0aa029 0xde7ffffffc3c00f0 0x6f3ffffffe1e0078

def z190 : W := mkw 0x1c55745d62cab72c 0x8e2aba2eb1655b96 0x7ff7fc7de3cfff3f 0xbffbfe3ef1e7ff9f

def z191 : W := mkw 0x0400200003eabfac 0x8200100001f55fd6 0xe180000003ffffff 0xf0c0000001ffffff

def z192 : W := mkw 0xa1028b8000154000 0x508145c0000aa000 0x0000038000000000 0x000001c000000000

def z193 : W := mkw 0x0028000001200000 0x0014000000900000 0x1968000003b00000 0x0cb4000001d80000

def z194 : W := mkw 0x8500208003fff70c 0xc280104001fffb86 0x2180000003ffff0f 0x90c0000001ffff87

def z195 : W := mkw 0xb57fbbeb03ffdaa0 0x5abfddf581ffed50 0x1d7ffff003fffc00 0x8ebffff801fffe00

def z196 : W := mkw 0x7a7f9f6fb8000000 0x3d3fcfb7dc000000 0x001e1f8f9c000000 0x000f0fc7ce000000

def z197 : W := mkw 0x0000200000820000 0x0000100000410000 0x1d61e00003830000 0x0eb0f00001c18000

def z198 : W := mkw 0x0ff9f27a53e29e88 0x87fcf93d29f14f44 0x0861e07003801c00 0x8430f03801c00e00

def z199 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0xe28e038ffc3c03ff 0x714701c7fe1e01ff

def z200 : W := mkw 0x03fce2b257fb0cca 0x01fe71592bfd8665 0xbfffe3f27fff1ccf 0xdffff1f93fff8e67

def z201 : W := mkw 0xff7ffffffbffdaa0 0x7fbffffffdffed50 0xdffffffffffffff1 0xeffffffffffffff8

def z202 : W := mkw 0x7006090188000000 0x38030480c4000000 0x0006000180000000 0x00030000c0000000

def z203 : W := mkw 0x7e7fdf7ffa40b304 0xbf3fefbffd205982 0x1e7ffffffc40e300 0x0f3ffffffe207180

def z204 : W := mkw 0x7a7fdf7ff8002104 0x3d3fefbffc001082 0x3ffffffffc43e30f 0x1ffffffffe21f187

def z205 : W := mkw 0x20039b0000000000 0x1001cd8000000000 0x0401ff8000000000 0x0200ffc000000000

def z206 : W := mkw 0x07a8e2b257f3bfce 0x83d471592bf9dfe7 0xbfe9e3f27ff3ffcf 0xdff4f1f93ff9ffe7

def z207 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xffffe3ffffff1fff 0xfffff1ffffff8fff

def z208 : W := mkw 0x0451100002408000 0x0228880001204000 0x00101c000040e000 0x00080e0000207000

def z209 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0x64161f8dfc4fe33e 0x320b0fc6fe27f19f

def z210 : W := mkw 0x6a2bdf36f8000000 0x3515ef9b7c000000 0x1e69fff27c000000 0x0f34fff93e000000

def z211 : W := mkw 0x0800405840001608 0x8400202c20000b04 0x0000007000001c00 0x8000003800000e00

def z212 : W := mkw 0x13feefffffff7ffe 0x09ff77ffffffbfff 0xffffffffffffffff 0xffffffffffffffff

def z213 : W := mkw 0xaffffffe77ffffce 0xd7ffffff3bffffe7 0xbffffffe7fffffcf 0xdfffffff3fffffe7

def z214 : W := mkw 0x7a7dd27b50000000 0x3d3ee93da8000000 0x1e69e3f27c000000 0x0f34f1f93e000000

def z215 : W := mkw 0x028040105400044a 0x014020082a000225 0x200000007c00000e 0x100000003e000007

def z216 : W := mkw 0x0c037d94ec97e55e 0x8601beca764bf2af 0x2401ff807c03e00e 0x1200ffc03e01f007

def z217 : W := mkw 0x127cc27b53681aa0 0x093e613da9b40d50 0xdfffe3fffffc1ff1 0xeffff1fffffe0ff8

def z218 : W := mkw 0xa57fbb8003ffdaa0 0x52bfddc001ffed50 0xddffff8003fffff1 0xeeffffc001fffff8

def z219 : W := mkw 0x0000008000110000 0x0000004000088000 0x1508038000330000 0x0a8401c000198000

def z220 : W := mkw 0xad7ffbd843ffd608 0xd6bffdec21ffeb04 0x1d7ffff003fffc00 0x8ebffff801fffe00

def z221 : W := mkw 0x7a7dd27b53681aa0 0x3d3ee93da9b40d50 0xdbffe07f83fc1ff1 0xedfff03fc1fe0ff8

def z222 : W := mkw 0x7c571d4daa40b304 0xbe2b8ea6d5205982 0x00161c0d8040e300 0x000b0e06c0207180

def z223 : W := mkw 0xa7ffffb6ffffedde 0x53ffffdb7ffff6ef 0xffffffffffffffff 0xffffffffffffffff

def z224 : W := mkw 0x107c607b43ea1ea8 0x083e303da1f50f54 0xffffe07fe3ff1fff 0xfffff03ff1ff8fff

def z225 : W := mkw 0x0050004803681aa0 0x0028002401b40d50 0xdbf0007c03fc1ff1 0xedf8003e01fe0ff8

def z226 : W := mkw 0x1c7d707b43ea9ea8 0x8e3eb83da1f54f54 0xdbffe07f83fc1ff1 0xedfff03fc1fe0ff8

def z227 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x0c61ff800383e000 0x0630ffc001c1f000

def z228 : W := mkw 0x0000000001200880 0x0000000000900440 0x8180000003b01cc1 0xc0c0000001d80e60

def z229 : W := mkw 0xa57fbf84abffc000 0x52bfdfc255ffe000 0x1f7fff8fffffe000 0x0fbfffc7fffff000

def z230 : W := mkw 0x0800445c6000370c 0x8400222e30001b86 0x37901c7c6043ff0f 0x9bc80e3e3021ff87

def z231 : W := mkw 0x127cc27b50000000 0x093e613da8000000 0x1e7fe3fffc000000 0x0f3ff1fffe000000

def z232 : W := mkw 0xa3ae8ba2153d48c2 0x51d745d10a9ea461 0x800e03821c3c00c0 0x400701c10e1e0060

def z233 : W := mkw 0xa57fbb800097c000 0x52bfddc0004be000 0x1c7fff800003e000 0x0e3fffc00001f000

def z234 : W := mkw 0x0400200002c29608 0x8200100001614b04 0x0000000003801c00 0x8000000001c00e00

def z235 : W := mkw 0x102e0da7ad3d69f6 0x081706d3d69eb4fb 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z236 : W := mkw 0x78571d4daa481220 0x3c2b8ea6d5240910 0x40161c0d804c0330 0x200b0e06c0260198

def z237 : W := mkw 0x722e8b23992808a0 0x39174591cc940450 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z238 : W := mkw 0x0050044c22403304 0x0028022611201982 0x3ff01c7c63c3ff0f 0x9ff80e3e31e1ff87

def z239 : W := mkw 0xa553bb8002d7c000 0x52a9ddc0016be000 0x1d71ff8003c3e000 0x0eb8ffc001e1f000

def z240 : W := mkw 0x307f9b6b00000000 0x183fcdb580000000 0x1e7fffff80000000 0x0f3fffffc0000000

def z241 : W := mkw 0x0c51745c6082a50c 0x8628ba2e30415286 0x3e71fc7c6003e00e 0x1f38fe3e3001f007

def z242 : W := mkw 0x0c5174dc66d3b74e 0x8628ba6e3369dba7 0xbff9fffe7ff3ffcf 0xdffcffff3ff9ffe7

def z243 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0x2c61e3f07f831c0e 0x9630f1f83fc18e07

def z244 : W := mkw 0x7e7fff7ffac29608 0xbf3fffbffd614b04 0x1e7fffffff801c00 0x8f3fffffffc00e00

def z245 : W := mkw 0x03aa8fa6bd3569d6 0x01d547d35e9ab4eb 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z246 : W := mkw 0x0050004802401200 0x0028002401200900 0x0010000c00400300 0x0008000600200180

def z247 : W := mkw 0x1054004900000000 0x082a002480000000 0x0016000d80000000 0x000b0006c0000000

def z248 : W := mkw 0x00020d04ac046156 0x00010682560230ab 0xe2961c0ffc4ce3ff 0x714b0e07fe2671ff

def z249 : W := mkw 0x0000401040000408 0x0000200820000204 0x2280007060001c0f 0x9140003830000e07

def z250 : W := mkw 0xa7ffbba217ffc8c2 0x53ffddd10bffe461 0x9d7fff821fffe0c0 0x4ebfffc10ffff060

def z251 : W := mkw 0x0400240422c2b70c 0x8200120211615b86 0x37901c0c63c3ff0f 0x9bc80e0631e1ff87

def z252 : W := mkw 0x107c046faf683bf6 0x083e0237d7b41dfb 0xfbfe007ffffc1fff 0xfdff003ffffe0fff

def z253 : W := mkw 0x0280403250000c88 0x0140201928000644 0x0000007000001c00 0x8000003800000e00

def z254 : W := mkw 0x7bfffffffffb1eea 0x3dfffffffffd8f75 0xffffffffffff1fff 0xffffffffffff8fff

def z255 : W := mkw 0xb4571949024cd220 0x5a2b8ca481266910 0x40161c0d804ce330 0x200b0e06c0267198

def z256 : W := mkw 0x0328e2b251b30000 0x0194715928d98000 0x1f69e3f27fb30000 0x0fb4f1f93fd98000

def z257 : W := mkw 0x0ffbfffefff7ffde 0x87fdffff7ffbffef 0xffffffffffffffff 0xffffffffffffffff

def z258 : W := mkw 0x0c51745ceec2b75e 0x8628ba2e77615baf 0xfff1fc7fffc3ffff 0xfff8fe3fffe1ffff

def z259 : W := mkw 0x000060904493044a 0x0000304822498225 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z260 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0x1a7e007f83801c00 0x8d3f003fc1c00e00

def z261 : W := mkw 0x217fbb8001b30000 0x10bfddc000d98000 0x1d7fff8003b30000 0x0ebfffc001d98000

def z262 : W := mkw 0x0000000000000000 0x0000000000000000 0x93880002003000c1 0x49c4000100180060

def z263 : W := mkw 0xa57fbb0003eec000 0x52bfdd8001f76000 0x0877fc0003cce000 0x043bfe0001e67000

def z264 : W := mkw 0xbd7fffff63ffffac 0xdebfffffb1ffffd6 0xffffffffe3ffffff 0xfffffffff1ffffff

def z265 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0xfffffc7fe3ffffff 0xfffffe3ff1ffffff

def z266 : W := mkw 0xa12eab8001bf4000 0x509755c000dfa000 0x1d6fe38003bf0000 0x0eb7f1c001df8000

def z267 : W := mkw 0x7a7fdf7ffa481220 0x3d3fefbffd240910 0x5e7ffffffc4c0330 0x2f3ffffffe260198

def z268 : W := mkw 0x7e7fff7ff882a50c 0xbf3fffbffc415286 0x3e7ffffffc03e00e 0x1f3ffffffe01f007

def z269 : W := mkw 0x722e8fa7bc156156 0x391747d3de0ab0ab 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z270 : W := mkw 0x0000040420002104 0x0000020210001082 0x2280000c6000030f 0x1140000630000187

def z271 : W := mkw 0x107c0023036808a0 0x083e001181b40450 0xd97e000383fc00f0 0x6cbf0001c1fe0078

def z272 : W := mkw 0x00020d04a8000000 0x0001068254000000 0xd79e1f8ffc7c03f1 0x6bcf0fc7fe3e01f8

def z273 : W := mkw 0x107c00eb07791ae2 0x083e007583bc8d71 0xfffe03ffffff1fff 0xffff01ffffff8fff

def z274 : W := mkw 0x08535d5ce8000000 0x0429aeae74000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z275 : W := mkw 0x7a7fdf7ff8001aa0 0x3d3fefbffc000d50 0xdefffffffc001ff1 0xef7ffffffe000ff8

def z276 : W := mkw 0x0c00645c62c2b70c 0x8600322e31615b86 0x2380007c63c3ff0f 0x91c0003e31e1ff87

def z277 : W := mkw 0x0000000000000000 0x0000000000000000 0xc00e0003803c00f0 0x60070001c01e0078

def z278 : W := mkw 0x02824db6fc156dde 0x014126db7e0ab6ef 0xf79e1ffffc7fffff 0xfbcf0ffffe3fffff

def z279 : W := mkw 0x0028002201200880 0x0014001100900440 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z280 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x0c61fff07c000000 0x0630fff83e000000

def z281 : W := mkw 0x7a7dd27b50000000 0x3d3ee93da8000000 0x1a7fe07f80000000 0x0d3ff03fc0000000

def z282 : W := mkw 0x0ff9f67e73e2bf8c 0x87fcfb3f39f15fc6 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z283 : W := mkw 0x02804436fc002dde 0x0140221b7e0016ef 0xe280007ffc001fff 0xf140003ffe000fff

def z284 : W := mkw 0x0128a2a201b30880 0x0094515100d98440 0x9fe9e3f203b31cc1 0xcff4f1f901d98e60

def z285 : W := mkw 0x7e7ffffffed7f75e 0xbf3fffffff6bfbaf 0xffffffffffffffff 0xffffffffffffffff

def z286 : W := mkw 0xad7fffdceffff75e 0xd6bfffee77fffbaf 0xffffffffffffffff 0xffffffffffffffff

def z287 : W := mkw 0x0028002200000000 0x0014001100000000 0x1a68007200000000 0x0d34003900000000

def z288 : W := mkw 0x0000000000000000 0x0000000000000000 0x121e000f80000000 0x090f0007c0000000

def z289 : W := mkw 0xa17f9b80013d4000 0x50bfcdc0009ea000 0x1c7fff80003c0000 0x0e3fffc0001e0000

def z290 : W := mkw 0xa12c820001280000 0x5096410000940000 0x0000000000000000 0x0000000000000000

def z291 : W := mkw 0x0451300002c28000 0x0228980001614000 0x0861e00003800000 0x0430f00001c00000

def z292 : W := mkw 0x0c51745c62c29608 0x8628ba2e31614b04 0x1e71fc7c63801c00 0x8f38fe3e31c00e00

def z293 : W := mkw 0x5800044da8000000 0x2c000226d4000000 0x0000000d80000000 0x00000006c0000000

def z294 : W := mkw 0x040020000082a50c 0x8200100000415286 0x200000000003e00e 0x100000000001f007

def z295 : W := mkw 0x03a8e6b675b32dce 0x01d4735b3ad996e7 0xbff9fffe7ff3ffcf 0xdffcffff3ff9ffe7

def z296 : W := mkw 0x007e0980037d4000 0x003f04c001bea000 0x1d7e1f8003ffe000 0x0ebf0fc001fff000

def z297 : W := mkw 0x0579b28003f38000 0x02bcd94001f9c000 0x1d79ff8003f3e000 0x0ebcffc001f9f000

def z298 : W := mkw 0x227fdb3250000000 0x113fed9928000000 0x1e7ffff27c000000 0x0f3ffff93e000000

def z299 : W := mkw 0x727e8b6b9b681aa0 0x393f45b5cdb40d50 0xdbfe03ff9ffc1ff1 0xedff01ffcffe0ff8

def z300 : W := mkw 0x0400200002c28000 0x0200100001614000 0x0100000003c3e000 0x0080000001e1f000

def z301 : W := mkw 0x0000000000046114 0x000000000002308a 0x40000000004ce330 0x2000000000267198

def z302 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0xdffffffffc7c03f1 0x6ffffffffe3e01f8

def z303 : W := mkw 0x007c000003680000 0x003e000001b40000 0x0860000003800000 0x0430000001c00000

def z304 : W := mkw 0x0000401040000000 0x0000200820000000 0x1e61e07060000000 0x0f30f03830000000

def z305 : W := mkw 0x0a80447e74003fce 0x8540223f3a001fe7 0xa280007e7c001fcf 0xd140003f3e000fe7

def z306 : W := mkw 0x0fa9f6b675b3adce 0x87d4fb5b3ad9d6e7 0xbfe9fff27fb3fccf 0xdff4fff93fd9fe67

def z307 : W := mkw 0xb57fbba303ffc8a0 0x5abfddd181ffe450 0xdd7fff8383ffe0f0 0x6ebfffc1c1fff078

def z308 : W := mkw 0x0002090000000000 0x0001048000000000 0x141e1f8000000000 0x0a0f0fc000000000

def z309 : W := mkw 0x1000006b00000000 0x0800003580000000 0x0200007f80000000 0x0100003fc0000000

def z310 : W := mkw 0x0ff9f2fa57f39eca 0x87fcf97d2bf9cf65 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z311 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x0877fc7d80000000 0x043bfe3ec0000000

def z312 : W := mkw 0x01822d84adb76dde 0x00c116c256dbb6ef 0xf79e1f8fffffffff 0xfbcf0fc7ffffffff

def z313 : W := mkw 0xb57fbbeb03ffc000 0x5abfddf581ffe000 0x1f7fffff83ffe000 0x0fbfffffc1fff000

def z314 : W := mkw 0x0580208007f3bfce 0x82c0104003f9dfe7 0xa180000003f3ffcf 0xd0c0000001f9ffe7

def z315 : W := mkw 0x0400601042c2b70c 0x8200300821615b86 0x3fe1e07063c3ff0f 0x9ff0f03831e1ff87

def z316 : W := mkw 0x7a7fdf7ff800370c 0xbd3fefbffc001b86 0x3efffffffc001f0f 0x9f7ffffffe000f87

def z317 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0x37901f8c7c43e30f 0x1bc80fc63e21f187

def z318 : W := mkw 0x107e0defac156156 0x083f06f7d60ab0ab 0xfffe1ffffc7fe3ff 0x7fff0ffffe3ff1ff

def z319 : W := mkw 0xa5ffbb8007ffccca 0x52ffddc003ffe665 0xbdffff8003fffccf 0xdeffffc001fffe67

def z320 : W := mkw 0x0800645c6082370c 0x8400322e30411b86 0x3fe1e07c63831f0f 0x9ff0f03e31c18f87

def z321 : W := mkw 0xb17e8beb037d5aa0 0x58bf45f581bead50 0xdbfe03ff83fc1ff1 0xedff01ffc1fe0ff8

def z322 : W := mkw 0xb47f196b036cdaa0 0x5a3f8cb581b66d50 0xdbfe1c7f83fcfff1 0xedff0e3fc1fe7ff8

def z323 : W := mkw 0x007e0d84af7d6156 0x003f06c257beb0ab 0xfffe1f8fffffe3ff 0x7fff0fc7fffff1ff

def z324 : W := mkw 0xa557398003ffc000 0x52ab9cc001ffe000 0x01161c0003ffe000 0x008b0e0001fff000

def z325 : W := mkw 0x0ba8e6fe75b33fce 0x85d4737f3ad99fe7 0xbfe9e3fe7fb31fcf 0xdff4f1ff3fd98fe7

def z326 : W := mkw 0x23fffbb255b30cca 0x11fffdd92ad98665 0xbffffff27fb31ccf 0xdffffff93fd98e67

def z327 : W := mkw 0x7a7fdf7ff8046114 0x3d3fefbffc02308a 0x5e7ffffffc4ce330 0x2f3ffffffe267198

def z328 : W := mkw 0xa57fbb808fffc052 0x52bfddc047ffe029 0xdd7fff839fffe0f0 0x6ebfffc1cffff078

def z329 : W := mkw 0x0000008004156156 0x00000040020ab0ab 0xf39e000f807fe3ff 0x79cf0007c03ff1ff

def z330 : W := mkw 0xa40319000004c000 0x52018c8000026000 0x00001c000000e000 0x00000e0000007000

def z331 : W := mkw 0x0fd1f6dc76d3b74e 0x87e8fb6e3b69dba7 0x3ff1fffc7fc3ff0f 0x9ff8fffe3fe1ff87

def z332 : W := mkw 0x7a7dd27b53681aa0 0x3d3ee93da9b40d50 0x0861e07003801c00 0x8430f03801c00e00

def z333 : W := mkw 0x0e79f67e72c2b70c 0x873cfb3f39615b86 0x3ff9fffe7fc3ff0f 0x9ffcffff3fe1ff87

def z334 : W := mkw 0x0228c2b254110042 0x011461592a088021 0xbfe9e3f27c3300cf 0x5ff4f1f93e198067

def z335 : W := mkw 0x1c7d707b43ea9ea8 0x8e3eb83da1f54f54 0x0861e07003801c00 0x8430f03801c00e00

def z336 : W := mkw 0x8528a28003ffc000 0x4294514001ffe000 0x1d69e38003ffe000 0x0eb4f1c001fff000

def z337 : W := mkw 0x8500208003ffdaa0 0x4280104001ffed50 0xc180000003fffff1 0xe0c0000001fffff8

def z338 : W := mkw 0xff7ffbfb53ffc000 0x7fbffdfda9ffe000 0x1d7ffff003ffe000 0x0ebffff801fff000

def z339 : W := mkw 0xa7fdf2b257fb8cca 0x53fef9592bfdc665 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z340 : W := mkw 0xa52bbb8001b7c000 0x5295ddc000dbe000 0x1d69ff8003b3e000 0x0eb4ffc001d9f000

def z341 : W := mkw 0x8580208007ffccca 0x42c0104003ffe665 0xa180000003fffccf 0xd0c0000001fffe67

def z342 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0xc01e000f807c03f0 0x600f0007c03e01f8

def z343 : W := mkw 0x0380e29055b30cca 0x01c071482ad98665 0xa581e3807fb31ccf 0xd2c0f1c03fd98e67

def z344 : W := mkw 0xa501b20000828000 0x5280d90000414000 0x0001e00000000000 0x0000f00000000000

def z345 : W := mkw 0xa7abfbb255b7ccca 0x53d5fdd92adbe665 0xbfe9fff27fb3fccf 0xdff4fff93fd9fe67

def z346 : W := mkw 0xffffffffffffccca 0x7fffffffffffe665 0xbffffffffffffccf 0xdffffffffffffe67

def z347 : W := mkw 0x080044146000250c 0x8400220a30001286 0x200000006000000e 0x1000000030000007

def z348 : W := mkw 0x207f9b0003680000 0x103fcd8001b40000 0x1d7fff8003fc0000 0x0ebfffc001fe0000

def z349 : W := mkw 0x6a03df94fc156156 0x3501efca7e0ab0ab 0xf79fff8ffc7fe3ff 0x7bcfffc7fe3ff1ff

def z350 : W := mkw 0x00000404ac002156 0x00000202560010ab 0x200000007c00000e 0x100000003e000007

def z351 : W := mkw 0xad53ffdc62d7f70c 0xd6a9ffee316bfb86 0x3ff1fffc63c3ff0f 0x9ff8fffe31e1ff87

def z352 : W := mkw 0x5a80447ffc000cca 0x2d40223ffe000665 0xa280007ffc001ccf 0xd140003ffe000e67

def z353 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z354 : W := mkw 0x00000404ac002156 0x00000202560010ab 0xf39e000ffc7c03ff 0x79cf0007fe3e01ff

def z355 : W := mkw 0x0c51745c62c28000 0x0628ba2e31614000 0x1f71fc7c63c3e000 0x0fb8fe3e31e1f000

def z356 : W := mkw 0xad7fbfcc23fff304 0xd6bfdfe611fff982 0x1d7fff8c03ffe300 0x0ebfffc601fff180

def z357 : W := mkw 0x000000000000370c 0x8000000000001b86 0x2080000000001f0f 0x9040000000000f87

def z358 : W := mkw 0x007c000000000000 0x003e000000000000 0x187e000000000000 0x0c3f000000000000

def z359 : W := mkw 0x0800445c60000000 0x0400222e30000000 0x0200007c60000000 0x0100003e30000000

def z360 : W := mkw 0xff7fff7ffbea8000 0x7fbfffbffdf54000 0x1e7fffffff800000 0x0f3fffffffc00000

def z361 : W := mkw 0xa57db20003ea8000 0x52bed90001f54000 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z362 : W := mkw 0x0000008004154052 0x00000040020aa029 0xc0000000003c00f0 0x60000000001e0078

def z363 : W := mkw 0x0128a28005b30042 0x0094514002d98021 0xbfe9e3827fb300cf 0x5ff4f1c13fd98067

def z364 : W := mkw 0xad7df65c63eab70c 0xd6befb2e31f55b86 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z365 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0x4876007d83cc1f30 0xa43b003ec1e60f98

def z366 : W := mkw 0x0000000000000000 0x0000000000000000 0xc1800000007c03f1 0x60c00000003e01f8

def z367 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0xcae0007f83801ff1 0xe570003fc1c00ff8

def z368 : W := mkw 0x5a024d7ff8000000 0x2d0126bffc000000 0x161e1ffffc000000 0x0b0f0ffffe000000

def z369 : W := mkw 0x1000006b00001aa0 0x0800003580000d50 0xd39e007f807c1ff1 0xe9cf003fc03e0ff8

def z370 : W := mkw 0x017ca28003fb0000 0x00be514001fd8000 0x1d7fe38003ff0000 0x0ebff1c001ff8000

def z371 : W := mkw 0x000209808c154052 0x000104c0460aa029 0xd51e1f839c7fe0f0 0x6a8f0fc1ce3ff078

def z372 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0x8869e3f21fb01cc0 0xc434f1f90fd80e60

def z373 : W := mkw 0x0000000000000000 0x0000000000000000 0x15101c000043e000 0x0a880e000021f000

def z374 : W := mkw 0x0000040420000000 0x0000020210000000 0x16101c0c60000000 0x0b080e0630000000

def z375 : W := mkw 0x0c0114042000a104 0x86008a0210005082 0x00001c000000e000 0x00000e0000007000

def z376 : W := mkw 0x7a03df7ff8000000 0x3d01efbffc000000 0x0601fffffc000000 0x0300fffffe000000

def z377 : W := mkw 0xa57fbbc803ffd200 0x52bfdde401ffe900 0x1ffffffc03ffff01 0x8ffffffe01ffff80

def z378 : W := mkw 0x722ecb33d8000000 0x39176599ec000000 0x1e6fe3f3fc000000 0x0f37f1f9fe000000

def z379 : W := mkw 0x0228c23251200880 0x0114611928900440 0x9fe9e3f27fb01cc1 0xcff4f1f93fd80e60

def z380 : W := mkw 0x0000000004002156 0x00000000020010ab 0xe0800000000003ff 0x70400000000001ff

def z381 : W := mkw 0x0800044c20003304 0x8400022610001982 0x0000000c00000300 0x0000000600000180

def z382 : W := mkw 0x01a820a205b30cca 0x00d4105102d98665 0xbbe8007203b31ccf 0xddf4003901d98e67

def z383 : W := mkw 0x03aaefb6fdb30cca 0x01d577db7ed98665 0xbfffffffffb31ccf 0xdfffffffffd98e67

def z384 : W := mkw 0x0c51144c2240b304 0x86288a2611205982 0x1bf01c7c03c0ff01 0x8df80e3e01e07f80

def z385 : W := mkw 0x0000000000000000 0x0000000000000000 0x160803827c000000 0x0b0401c13e000000

def z386 : W := mkw 0x0000000000000000 0x0000000000000000 0x4016000d804c0330 0x200b0006c0260198

def z387 : W := mkw 0xff7fffffffffe156 0x7fbffffffffff0ab 0xffffffffffffe3ff 0x7ffffffffffff1ff

def z388 : W := mkw 0x047d300003ea8000 0x023e980001f54000 0x1d7ffc0003ffe000 0x0ebffe0001fff000

def z389 : W := mkw 0x6a03df14f8000000 0x3501ef8a7c000000 0x161fff8ffc000000 0x0b0fffc7fe000000

def z390 : W := mkw 0xff7ffffffbfff70c 0xffbffffffdfffb86 0x3fffffffffffff0f 0x9fffffffffffff87

def z391 : W := mkw 0x0000000000000000 0x0000000000000000 0x378000006003000f 0x1bc0000030018007

def z392 : W := mkw 0xf77fbba39bffc000 0x7bbfddd1cdffe000 0x1d7fff839fffe000 0x0ebfffc1cffff000

def z393 : W := mkw 0xb12e8ba3013d48a0 0x589745d1809ea450 0xc00e0383803c00f0 0x600701c1c01e0078

def z394 : W := mkw 0x08024ddcec15775e 0x840126ee760abbaf 0xf79e1ffffc7fffff 0xfbcf0ffffe3fffff

def z395 : W := mkw 0x0000040420002104 0x0000020210001082 0xf79e1c0fe07fe3ff 0x7bcf0e07f03ff1ff

def z396 : W := mkw 0x7a57df5df8000000 0x3d2befaefc000000 0x0417ff8dfc000000 0x020bffc6fe000000

def z397 : W := mkw 0x022acfb6fc156156 0x011567db7e0ab0ab 0xfffffffffc7fe3ff 0x7ffffffffe3ff1ff

def z398 : W := mkw 0x7bfdf2fb55b30cca 0x3dfef97daad98665 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z399 : W := mkw 0x007c004803681200 0x003e002401b40900 0x1bfe007c03fc1f01 0x8dff003e01fe0f80

def z400 : W := mkw 0xa57ffb9043ffc408 0x52bffdc821ffe204 0x3ffffff063fffc0f 0x9ffffff831fffe07

def z401 : W := mkw 0x0c537ddc62d7f70c 0x8629beee316bfb86 0x3ffffffc63ffff0f 0x9ffffffe31ffff87

def z402 : W := mkw 0xa4571980025dc000 0x522b8cc0012ee000 0x151e1f80007fe000 0x0a8f0fc0003ff000

def z403 : W := mkw 0x7a7fdf7ffb681aa0 0x3d3fefbffdb40d50 0x1e7fffffff801c00 0x8f3fffffffc00e00

def z404 : W := mkw 0x0380e2905493044a 0x01c071482a498225 0x3fe1e3f07f831c0f 0x9ff0f1f83fc18e07

def z405 : W := mkw 0x1054004902481220 0x082a002481240910 0x5bf6007d83cc1f31 0xadfb003ec1e60f98

def z406 : W := mkw 0x0002098004156156 0x000104c0020ab0ab 0xf59e1f80007fe3ff 0x7acf0fc0003ff1ff

def z407 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0x197e007003fc1c00 0x8cbf003801fe0e00

def z408 : W := mkw 0x0380e2b254930cca 0x01c071592a498665 0xa681e3f27c031ccf 0xd340f1f93e018e67

def z409 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0x9be8007203b01cc1 0xcdf4003901d80e60

def z410 : W := mkw 0x8502298003ffc000 0x428114c001ffe000 0x151e1f8003ffe000 0x0a8f0fc001fff000

def z411 : W := mkw 0x0c51344c22c2b70c 0x86289a2611615b86 0x21901c0c03c3ff0f 0x90c80e0601e1ff87

def z412 : W := mkw 0x5a00407b50000000 0x2d00203da8000000 0x0000007000000000 0x0000003800000000

def z413 : W := mkw 0x0c01741462c2b70c 0x8600ba0a31615b86 0x2581fc0063c3ff0f 0x92c0fe0031e1ff87

def z414 : W := mkw 0x02a8c23254000cca 0x015461192a000665 0xbee9e3f27c001ccf 0xdf74f1f93e000e67

def z415 : W := mkw 0x12fc407b57681eea 0x097e203dabb40f75 0xfbfe007ffffc1fff 0xfdff003ffffe0fff

def z416 : W := mkw 0x7e7df27b52c29608 0xbf3ef93da9614b04 0x0861e07003801c00 0x8430f03801c00e00

def z417 : W := mkw 0x7a2ecf7ff8000000 0x3d1767bffc000000 0x020e03fffc000000 0x010701fffe000000

def z418 : W := mkw 0x00020d04a8046114 0x000106825402308a 0x561e1f8ffc4ce330 0x2b0f0fc7fe267198

def z419 : W := mkw 0x0000004800001200 0x0000002400000900 0x0280007c00001f01 0x8140003e00000f80

def z420 : W := mkw 0x7a7fdffffc156156 0x3d3feffffe0ab0ab 0x3e7ffffffc03e00e 0x1f3ffffffe01f007

def z421 : W := mkw 0xfb7fdffff93d4000 0x7dbfeffffc9ea000 0x1e7ffffffc3c0000 0x0f3ffffffe1e0000

def z422 : W := mkw 0x207f9f84ac156156 0x103fcfc2560ab0ab 0xffffff8ffc7fe3ff 0x7fffffc7fe3ff1ff

def z423 : W := mkw 0x727e8b6b98000000 0x393f45b5cc000000 0x1a7e03ff9c000000 0x0d3f01ffce000000

def z424 : W := mkw 0xa4571d84ae5de156 0x522b8ec2572ef0ab 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z425 : W := mkw 0x13a8e2fb55b31eea 0x09d4717daad98f75 0xffe9e3ffffb31fff 0xfff4f1ffffd98fff

def z426 : W := mkw 0x03f8e2fa57f31eca 0x01fc717d2bf98f65 0xbff9e3fe7ff31fcf 0xdffcf1ff3ff98fe7

def z427 : W := mkw 0x13fce2fb55b30cca 0x09fe717daad98665 0xbfffe3ffffb31ccf 0xdffff1ffffd98e67

def z428 : W := mkw 0x0000008004110042 0x0000004002088021 0xa1800000003300cf 0x50c0000000198067

def z429 : W := mkw 0x787f9f4da8000000 0x3c3fcfa6d4000000 0x1c7fff8d80000000 0x0e3fffc6c0000000

def z430 : W := mkw 0x03a8c2b255310cca 0x01d461592a988665 0xa28803f27c301ccf 0xd14401f93e180e67

def z431 : W := mkw 0x85022d84afffe156 0x428116c257fff0ab 0xf79e1f8fffffe3ff 0x7bcf0fc7fffff1ff

def z432 : W := mkw 0x0400208006d7f75e 0x82001040036bfbaf 0xe180000003ffffff 0xf0c0000001ffffff

def z433 : W := mkw 0x03a8e23251a20c88 0x01d4711928d10644 0x1e69e3f27f801c00 0x8f34f1f93fc00e00

def z434 : W := mkw 0x0000000003681aa0 0x0000000001b40d50 0xd39e000f83fc1ff1 0xe9cf0007c1fe0ff8

def z435 : W := mkw 0xa57fbf84abffe114 0x52bfdfc255fff08a 0x5d7fff8d83ffe330 0x2ebfffc6c1fff198

def z436 : W := mkw 0x00020d84af7d7bf6 0x000106c257bebdfb 0xf79e1f8fffffffff 0xfbcf0fc7ffffffff

def z437 : W := mkw 0x0451300002c2b70c 0x8228980001615b86 0x3df1fc0003c3ff0f 0x9ef8fe0001e1ff87

def z438 : W := mkw 0x00000404a8002114 0x000002025400108a 0x4000000d80000330 0x20000006c0000198

def z439 : W := mkw 0x7bffff7ff9a20c88 0x3dffffbffcd10644 0x1e7fffffff801c00 0x8f3fffffffc00e00

def z440 : W := mkw 0x0228c23250000000 0x0114611928000000 0x0861e07000000000 0x0430f03800000000

def z441 : W := mkw 0xef7fff94fbffc000 0x77bfffca7dffe000 0x1d7fff807fffe000 0x0ebfffc03ffff000

def z442 : W := mkw 0x0051100000000000 0x0028880000000000 0x1c71fc0000000000 0x0e38fe0000000000

def z443 : W := mkw 0x857c208003ffc000 0x42be104001ffe000 0x197e000003ffe000 0x0cbf000001fff000

def z444 : W := mkw 0x03a8e6b6fdb32dde 0x01d4735b7ed996ef 0xffe9e3ffffb31fff 0xfff4f1ffffd98fff

def z445 : W := mkw 0x03a8e23255a20cca 0x01d471192ad10665 0xaae1e0727f801ccf 0xd570f0393fc00e67

def z446 : W := mkw 0x0c51705842c2b70c 0x8628b82c21615b86 0x29e1e07003c3ff0f 0x94f0f03801e1ff87

def z447 : W := mkw 0x0228e23250820408 0x0114711928410204 0x3fe9e3f27f831c0f 0x9ff4f1f93fc18e07

def z448 : W := mkw 0x6a01d21050000000 0x3500e90828000000 0x0001e00000000000 0x0000f00000000000

def z449 : W := mkw 0x0028820000000000 0x0014410000000000 0x1c69e38000000000 0x0e34f1c000000000

def z450 : W := mkw 0x0000000000000000 0x0000000000000000 0x1390000c00400301 0x09c8000600200180

def z451 : W := mkw 0x0c51545c6240b70c 0x8628aa2e31205b86 0x22901c7c6040ff0f 0x91480e3e30207f87

def z452 : W := mkw 0xad7fff9463ffe50c 0xd6bfffca31fff286 0x3d7fff8063ffe00e 0x1ebfffc031fff007

def z453 : W := mkw 0x03aaebb255b74cca 0x01d575d92adba665 0xbffffff27ffffccf 0xdffffff93ffffe67

def z454 : W := mkw 0x1054004902481220 0x082a002481240910 0xd39e000f807c03f1 0x69cf0007c03e01f8

def z455 : W := mkw 0x0000002200000880 0x0000001100000440 0x8280007200001cc1 0xc140003900000e60

def z456 : W := mkw 0xa57fbb8007ffc042 0x52bfddc003ffe021 0xbfffff827fffe0cf 0x5fffffc13ffff067

def z457 : W := mkw 0xa503bf84ac97e156 0x5281dfc2564bf0ab 0x2401ff807c03e00e 0x1200ffc03e01f007

def z458 : W := mkw 0x787f1d6fab681aa0 0x3c3f8eb7d5b40d50 0xdbfe1c7f83fc1ff1 0xedff0e3fc1fe0ff8

def z459 : W := mkw 0x0050004802401200 0x0028002401200900 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z460 : W := mkw 0x102c0023012808a0 0x0816001180940450 0xdbee007383bc1cf1 0xedf70039c1de0e78

def z461 : W := mkw 0x7c577d5deac2b70c 0xbe2bbeaef5615b86 0x3ff7fc7de3c3ff0f 0x9ffbfe3ef1e1ff87

def z462 : W := mkw 0x0000048424156156 0x00000242120ab0ab 0xf7901c0c607fe3ff 0x7bc80e06303ff1ff

def z463 : W := mkw 0x6e03ff14f882a50c 0xb701ff8a7c415286 0x2401ff807c03e00e 0x1200ffc03e01f007

def z464 : W := mkw 0x002800a2053108c2 0x0014005102988461 0xbfe803f27fb31ccf 0xdff401f93fd98e67

def z465 : W := mkw 0x0028002203681aa0 0x0014001101b40d50 0xdbe8007203fc1ff1 0xedf4003901fe0ff8

def z466 : W := mkw 0x6babffb6fdb30cca 0x35d5ffdb7ed98665 0xbfe9fff27fb31ccf 0xdff4fff93fd98e67

def z467 : W := mkw 0x7bfffffffdb76dde 0x3dfffffffedbb6ef 0xffffffffffffffff 0xffffffffffffffff

def z468 : W := mkw 0x0000008004156156 0x00000040020ab0ab 0xf78803827c7fe3ff 0x7bc401c13e3ff1ff

def z469 : W := mkw 0x00000000012808a0 0x0000000000940450 0xc0000000003c00f0 0x60000000001e0078

def z470 : W := mkw 0x0c01701040828408 0x8600b80820414204 0x0001e00000000000 0x0000f00000000000

def z471 : W := mkw 0x107c006b00000000 0x083e003580000000 0xdbfe007f807c03f1 0x6dff003fc03e01f8

def z472 : W := mkw 0x0000040420002104 0x0000020210001082 0x24001c006003e00e 0x12000e003001f007

def z473 : W := mkw 0x0180208005b76dde 0x00c0104002dbb6ef 0xe180000003ffffff 0xf0c0000001ffffff

def z474 : W := mkw 0x0f81f6947493a54e 0x87c0fb4a3a49d2a7 0x2401ff807c03e00e 0x1200ffc03e01f007

def z475 : W := mkw 0x012aab8001b74000 0x009555c000dba000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z476 : W := mkw 0xa17e8b80037d4000 0x50bf45c001bea000 0x197e038003fc0000 0x0cbf01c001fe0000

def z477 : W := mkw 0x0c51705842c29608 0x8628b82c21614b04 0x1bf1e07c03c01f01 0x8df8f03e01e00f80

def z478 : W := mkw 0x7e7fff7ffbeabfac 0xbf3fffbffdf55fd6 0xffffffffffffffff 0xffffffffffffffff

def z479 : W := mkw 0x0002098000154000 0x000104c0000aa000 0x000e0380003c0000 0x000701c0001e0000

def z480 : W := mkw 0x04022d84aed7f75e 0x820116c2576bfbaf 0xf79e1f8fffffffff 0xfbcf0fc7ffffffff

def z481 : W := mkw 0x5a28c67ff8000000 0x2d14633ffc000000 0x1e69e3fffc000000 0x0f34f1fffe000000

def z482 : W := mkw 0x0851545c6000370c 0x8428aa2e30001b86 0x3ef1fc7c60001f0f 0x9f78fe3e30000f87

def z483 : W := mkw 0x0128a20001a20000 0x0094510000d10000 0x0861e00003800000 0x0430f00001c00000

def z484 : W := mkw 0x0c537d5ceac6f71c 0x8629beae75637b8e 0x7ff7fc7de3cfff3f 0xbffbfe3ef1e7ff9f

def z485 : W := mkw 0x0c0174146082a50c 0x8600ba0a30415286 0x3791fc0c6043e30f 0x1bc8fe063021f187

def z486 : W := mkw 0x00520dccae557356 0x002906e6572ab9ab 0xfffe1fffffffffff 0xffff0fffffffffff

def z487 : W := mkw 0x87a8e2b257ffccca 0x43d471592bffe665 0xbfe9e3f27ffffccf 0xdff4f1f93ffffe67

def z488 : W := mkw 0x107e0d6fab6c7bb4 0x083f06b7d5b63dda 0xdbfe1c7f83fcfff1 0xedff0e3fc1fe7ff8

def z489 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0xc9e0007003fc1ff1 0xe4f0003801fe0ff8

def z490 : W := mkw 0x0dd174dc67f3bfce 0x86e8ba6e33f9dfe7 0xbff1fc7c63f3ffcf 0xdff8fe3e31f9ffe7

def z491 : W := mkw 0x0000000002401200 0x0000000001200900 0x0180000003c01f01 0x80c0000001e00f80

def z492 : W := mkw 0x147c206b03eabfac 0x8a3e103581f55fd6 0xfbfe007f83ffffff 0xfdff003fc1ffffff

def z493 : W := mkw 0x03a8e2b257fb1eea 0x01d471592bfd8f75 0xffe9e3f27fff1fff 0xfff4f1f93fff8fff

def z494 : W := mkw 0x6e53ff5cfac2b70c 0xb729ffae7d615b86 0x3ff1fffc7fc3ff0f 0x9ff8fffe3fe1ff87

def z495 : W := mkw 0x0c51104802409200 0x8628882401204900 0x0000000000000000 0x0000000000000000

def z496 : W := mkw 0x7a7fdb7bd8000000 0x3d3fedbdec000000 0x086fe3f39c000000 0x0437f1f9ce000000

def z497 : W := mkw 0x6a53df5cf8000000 0x3529efae7c000000 0x1e71fffc7c000000 0x0f38fffe3e000000

def z498 : W := mkw 0x1ffdf6ff77fbbfee 0x8ffefb7fbbfddff7 0xffffffffffffffff 0xffffffffffffffff

def z499 : W := mkw 0x0801541460000000 0x0400aa0a30000000 0x0401fc0060000000 0x0200fe0030000000

def z500 : W := mkw 0x0800445cec00375e 0x8400222e76001baf 0xe280007ffc001fff 0xf140003ffe000fff

def z501 : W := mkw 0x0228822210000000 0x0114411108000000 0x000803821c000000 0x000401c10e000000

def z502 : W := mkw 0x012aaf84adb76156 0x009557c256dbb0ab 0xffffff8fffffe3ff 0x7fffffc7fffff1ff

def z503 : W := mkw 0xa52eab8003ffc000 0x529755c001ffe000 0x010e038003ffe000 0x008701c001fff000

def z504 : W := mkw 0x7a7fff7ff8820408 0x3d3fffbffc410204 0x3fffffffff831c0f 0x9fffffffffc18e07

def z505 : W := mkw 0xac571d4c224cf304 0xd62b8ea611267982 0x00161c0c004ce300 0x000b0e0600267180

def z506 : W := mkw 0x1c51747f62c2bfac 0x8e28ba3fb1615fd6 0xfff1fc7fe3c3ffff 0xfff8fe3ff1e1ffff

def z507 : W := mkw 0x0002090088044010 0x0001048044022008 0x40060001800c0030 0x20030000c0060018

def z508 : W := mkw 0x187d547f63681aa0 0x0c3eaa3fb1b40d50 0xdffffc7fe3fc1ff1 0xeffffe3ff1fe0ff8

def z509 : W := mkw 0x7e7fff7ffac28000 0x3f3fffbffd614000 0x1f7fffffffc3e000 0x0fbfffffffe1f000

def z510 : W := mkw 0x7b7ffffff9b30000 0x3dbffffffcd98000 0x1f7fffffffb30000 0x0fbfffffffd98000

def z511 : W := mkw 0x02800022140008c2 0x014000110a000461 0x800000021c0000c0 0x400000010e000060

def z512 : W := mkw 0x62028b0098000000 0x310145804c000000 0x000003801c000000 0x000001c00e000000

def z513 : W := mkw 0x1c7d747f63eabfac 0x8e3eba3fb1f55fd6 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z514 : W := mkw 0x0028603241a20c88 0x0014301920d10644 0xbfe9e07263b31ccf 0xdff4f03931d98e67

def z515 : W := mkw 0x0c51144c2240b304 0x86288a2611205982 0x37901c0c6043e30f 0x1bc80e063021f187

def z516 : W := mkw 0x102c002303681aa0 0x0816001181b40d50 0xc18e000383fc1ff1 0xe0c70001c1fe0ff8

def z517 : W := mkw 0x73aeebb3ddb30cca 0x39d775d9eed98665 0xbfefe3f3ffb31ccf 0xdff7f1f9ffd98e67

def z518 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x2ae1e07c63801f0f 0x9570f03e31c00f87

def z519 : W := mkw 0x03a882a2153108c2 0x01d441510a988461 0xb78803827c3300cf 0x5bc401c13e198067

def z520 : W := mkw 0xa57f9b80037dc000 0x52bfcdc001bee000 0x001e1f80007ce000 0x000f0fc0003e7000

def z521 : W := mkw 0x5e51747ffac2b70c 0xaf28ba3ffd615b86 0x3ff1fc7fffc3ff0f 0x9ff8fe3fffe1ff87

def z522 : W := mkw 0x117ca2eb03fb1aa0 0x08be517581fd8d50 0xdfffe3ff83ff1ff1 0xeffff1ffc1ff8ff8

def z523 : W := mkw 0xa3aeebb255bf4cca 0x51d775d92adfa665 0xbfefe3f27fbf1ccf 0xdff7f1f93fdf8e67

def z524 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x0871fc7c03c0ff00 0x8438fe3e01e07f80

def z525 : W := mkw 0x03aaebb2ddb74cda 0x01d575d96edba66d 0xffefe3f3ffbf1cff 0xfff7f1f9ffdf8e7f

def z526 : W := mkw 0x0851505840000000 0x0428a82c20000000 0x0861e07000000000 0x0430f03800000000

def z527 : W := mkw 0x0002098000154000 0x000104c0000aa000 0xd79e1f8f807fe3f1 0x6bcf0fc7c03ff1f8

def z528 : W := mkw 0x007c000003681aa0 0x003e000001b40d50 0xd9fe000003fc1ff1 0xecff000001fe0ff8

def z529 : W := mkw 0x0002090000044000 0x0001048000022000 0x00161c00004ce000 0x000b0e0000267000

def z530 : W := mkw 0x03a8e2b255b76dde 0x01d471592adbb6ef 0xffe9e3f27fffffff 0xfff4f1f93fffffff

def z531 : W := mkw 0x0000008004110042 0x0000004002088021 0x800803821c3000c0 0x400401c10e180060

def z532 : W := mkw 0x0000000003681aa0 0x0000000001b40d50 0x0000000003801c00 0x8000000001c00e00

def z533 : W := mkw 0xfd7fbfcdabffc000 0x7ebfdfe6d5ffe000 0x1d7fff8d83ffe000 0x0ebfffc6c1fff000

def z534 : W := mkw 0x0180208007fb1eea 0x00c0104003fd8f75 0xe180000003ff1fff 0xf0c0000001ff8fff

def z535 : W := mkw 0x0ed1747e76c2bfce 0x8768ba3f3b615fe7 0xbff1fc7e7fc3ffcf 0xdff8fe3f3fe1ffe7

def z536 : W := mkw 0x247fbb0002c28000 0x123fdd8001614000 0x1d7fff8003c3e000 0x0ebfffc001e1f000

def z537 : W := mkw 0x1050006b02401aa0 0x0828003581200d50 0xdbf0007f83c01ff1 0xedf8003fc1e00ff8

def z538 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0xe6801f8ffc03e3ff 0x73400fc7fe01f1ff

def z539 : W := mkw 0x0851545c60002104 0x0428aa2e30001082 0x3ff1fc7c6043e30f 0x1ff8fe3e3021f187

def z540 : W := mkw 0xa7fdf23253ea8c88 0x53fef91929f54644 0x0861e07003801c00 0x8430f03801c00e00

def z541 : W := mkw 0x0280603254820cca 0x014030192a410665 0xbfe1e0727f831ccf 0xdff0f0393fc18e67

def z542 : W := mkw 0x0000601040820408 0x0000300820410204 0x2401e0006003000e 0x1200f00030018007

def z543 : W := mkw 0xa77ffbb253ffc000 0x53bffdd929ffe000 0x1f7ffff27fffe000 0x0fbffff93ffff000

def z544 : W := mkw 0x1c7f7dffeffffffe 0x8e3fbefff7ffffff 0xffffffffffffffff 0xffffffffffffffff

def z545 : W := mkw 0x7a575d7ff8000000 0x3d2baebffc000000 0x02161c7ffc000000 0x010b0e3ffe000000

def z546 : W := mkw 0xa783fb905497c44a 0x53c1fdc82a4be225 0x2401ff807c03e00e 0x1200ffc03e01f007

def z547 : W := mkw 0xa455100002488000 0x522a880001244000 0x0000000000000000 0x0000000000000000

def z548 : W := mkw 0x000000008c000052 0x0000000046000029 0xc00000039c0000f0 0x60000001ce000078

def z549 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0x351e1f807c7fe00e 0x1a8f0fc03e3ff007

def z550 : W := mkw 0x10560d4daa4c7334 0x082b06a6d526399a 0x40161c0d804ce330 0x200b0e06c0267198

def z551 : W := mkw 0x0000008000154000 0x00000040000aa000 0x01000000007fe000 0x00800000003ff000

def z552 : W := mkw 0x107c006b02401200 0x083e003581200900 0x1bfe007f83c01f01 0x8dff003fc1e00f80

def z553 : W := mkw 0x0000040420002104 0x0000020210001082 0x00101c0c0040e300 0x00080e0600207180

def z554 : W := mkw 0x0000008004110042 0x0000004002088021 0xf79e038ffc7f03ff 0x7bcf01c7fe3f81ff

def z555 : W := mkw 0x5a51547ff8000000 0x2d28aa3ffc000000 0x1e71fc7ffc000000 0x0f38fe3ffe000000

def z556 : W := mkw 0x00020d84a8156114 0x000106c2540ab08a 0x551e1f8d807fe330 0x2a8f0fc6c03ff198

def z557 : W := mkw 0x8d5174dc63fff70c 0xc6a8ba6e31fffb86 0x3ff1fc7c63ffff0f 0x9ff8fe3e31ffff87

def z558 : W := mkw 0x8500200003ea8000 0x4280100001f54000 0x0000000003800000 0x0000000001c00000

def z559 : W := mkw 0x13ac82a3153908e2 0x09d641518a9c8471 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z560 : W := mkw 0xf32e8ba3993d4000 0x799745d1cc9ea000 0x000e03839c3c0000 0x000701c1ce1e0000

def z561 : W := mkw 0x0d79f6dc63f3b70c 0x86bcfb6e31f9db86 0x3ff9fffc63f3ff0f 0x9ffcfffe31f9ff87

def z562 : W := mkw 0x0050004802401200 0x0028002401200900 0x0860007003801c00 0x8430003801c00e00

def z563 : W := mkw 0x0028002201200880 0x0014001100900440 0x80080002003000c0 0x4004000100180060

def z564 : W := mkw 0x0851144c20000000 0x04288a2610000000 0x00101c0c00000000 0x00080e0600000000

def z565 : W := mkw 0x6b83ff94fc93044a 0x35c1ffca7e498225 0x2401ff807c03000e 0x1200ffc03e018007

def z566 : W := mkw 0x0c537d5ceac2b70c 0x8629beae75615b86 0x3fffffffffc3ff0f 0x9fffffffffe1ff87

def z567 : W := mkw 0x0000000000002104 0x0000000000001082 0x218000000043e30f 0x10c000000021f187

def z568 : W := mkw 0x0c51545c6240b304 0x8628aa2e31205982 0x1e71fc7c6040e300 0x0f38fe3e30207180

def z569 : W := mkw 0x03a8e29055b3044a 0x01d471482ad98225 0x3d69e3807fb3000e 0x1eb4f1c03fd98007

def z570 : W := mkw 0x1000006b00001aa0 0x0800003580000d50 0x0000007000001c00 0x8000003800000e00

def z571 : W := mkw 0x0200403250000000 0x0100201928000000 0x020000727c000000 0x010000393e000000

def z572 : W := mkw 0x957c20eb03ffdaa0 0x4abe107581ffed50 0xdbfe007f83fffff1 0xedff003fc1fffff8

def z573 : W := mkw 0xa57fbf8423ffe104 0x52bfdfc211fff082 0x3fffff8c63ffe30f 0x1fffffc631fff187

def z574 : W := mkw 0x0c51344c22c2b304 0x86289a2611615982 0x1d71fc0c03c3e300 0x0eb8fe0601e1f180

def z575 : W := mkw 0x5ba8e6fffdb30cca 0x2dd4737ffed98665 0xbfe9e3ffffb31ccf 0xdff4f1ffffd98e67

def z576 : W := mkw 0x0000000000000000 0x0000000000000000 0x1be0007003801c01 0x8df0003801c00e00

def z577 : W := mkw 0x7bffdffffd3108c2 0x3dffeffffe988461 0x9e7ffffffc3000c0 0x4f3ffffffe180060

def z578 : W := mkw 0x0054000002480000 0x002a000001240000 0x00160000004c0000 0x000b000000260000

def z579 : W := mkw 0x040000000240b304 0x8200000001205982 0x000000000040e300 0x0000000000207180

def z580 : W := mkw 0x787f1d6fa8000000 0x3c3f8eb7d4000000 0x1a7e1c7f80000000 0x0d3f0e3fc0000000

def z581 : W := mkw 0xad7df25843ea9608 0xd6bef92c21f54b04 0x0861e07003801c00 0x8430f03801c00e00

def z582 : W := mkw 0x107e09eb037d5aa0 0x083f04f581bead50 0xdffe1fff83fffff1 0xefff0fffc1fffff8

def z583 : W := mkw 0x00020d04a8046114 0x000106825402308a 0xd39e1c0f807ce3f1 0x69cf0e07c03e71f8

def z584 : W := mkw 0xff7df27b53ea8000 0x7fbef93da9f54000 0x0861e07003800000 0x0430f03801c00000

def z585 : W := mkw 0x2c7fff5c62c2b70c 0x963fffae31615b86 0x3ffffffc63c3ff0f 0x9ffffffe31e1ff87

def z586 : W := mkw 0xa47f1900036cc000 0x523f8c8001b66000 0x197e1c0003fce000 0x0cbf0e0001fe7000

def z587 : W := mkw 0x1c7d747f62c2b70c 0x8e3eba3fb1615b86 0x3ffffc7fe3c3ff0f 0x9ffffe3ff1e1ff87

def z588 : W := mkw 0x00020d8420156104 0x000106c2100ab082 0x379e1f8c607fe30f 0x1bcf0fc6303ff187

def z589 : W := mkw 0xa12e8b808d3d4052 0x509745c0469ea029 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z590 : W := mkw 0x7bfdf27b51a20c88 0x3dfef93da8d10644 0x0861e07003801c00 0x8430f03801c00e00

def z591 : W := mkw 0xa57db20003ea8000 0x52bed90001f54000 0x197fe00003fc0000 0x0cbff00001fe0000

def z592 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0x1bf0007c03c01f01 0x8df8003e01e00f80

def z593 : W := mkw 0x03a8e2b251b30c88 0x01d4715928d98644 0x1d69e3f003b31c00 0x8eb4f1f801d98e00

def z594 : W := mkw 0x00020d04a8000000 0x0001068254000000 0x04001f807c000000 0x02000fc03e000000

def z595 : W := mkw 0x0028002201200880 0x0014001100900440 0x0860007003801c00 0x8430003801c00e00

def z596 : W := mkw 0x007c002203680880 0x003e001101b40440 0x9bfe007203fc1cc1 0xcdff003901fe0e60

def z597 : W := mkw 0x107c006b00001aa0 0x083e003580000d50 0xdafe007f80001ff1 0xed7f003fc0000ff8

def z598 : W := mkw 0x00020d04a8046114 0x000106825402308a 0x77961c0de04fe33f 0x3bcb0e06f027f19f

def z599 : W := mkw 0x002a0da6ad3569d6 0x001506d3569ab4eb 0xfffe1fffffffffff 0xffff0fffffffffff

def z600 : W := mkw 0x00000484ac112156 0x00000242560890ab 0xf788038ffc3303ff 0x7bc401c7fe1981ff

def z601 : W := mkw 0x10020defac157bf6 0x080106f7d60abdfb 0xf79e1ffffc7fffff 0xfbcf0ffffe3fffff

def z602 : W := mkw 0x287fdf5c60000000 0x143fefae30000000 0x1e7ffffc60000000 0x0f3ffffe30000000

def z603 : W := mkw 0x00000080077d7bf6 0x0000004003bebdfb 0xe180000003ffffff 0xf0c0000001ffffff

def z604 : W := mkw 0x187d547f60000000 0x0c3eaa3fb0000000 0x1e7ffc7fe0000000 0x0f3ffe3ff0000000

def z605 : W := mkw 0x5a024dfffc156156 0x2d0126fffe0ab0ab 0xf79e1ffffc7fe3ff 0x7bcf0ffffe3ff1ff

def z606 : W := mkw 0x0c51741462c2a50c 0x8628ba0a31615286 0x3d71fc0063c3e00e 0x1eb8fe0031e1f007

def z607 : W := mkw 0xa4571d04aa4ce114 0x522b8e825526708a 0x40161c0d804ce330 0x200b0e06c0267198

def z608 : W := mkw 0x7a7fdb7b50000000 0x3d3fedbda8000000 0x1c7ffff000000000 0x0e3ffff800000000

def z609 : W := mkw 0x7a7fdfffff7d7bf6 0x3d3fefffffbebdfb 0xffffffffffffffff 0xffffffffffffffff

def z610 : W := mkw 0x102c0023012808a0 0x0816001180940450 0xd39e000f807c03f1 0x69cf0007c03e01f8

def z611 : W := mkw 0x0451340422c2a104 0x02289a0211615082 0x3ff1fc0c63c3e30f 0x1ff8fe0631e1f187

def z612 : W := mkw 0x107c006b01200880 0x083e003580900440 0x9bfe007f83b01cc1 0xcdff003fc1d80e60

def z613 : W := mkw 0x0000008004110042 0x0000004002088021 0x240003807c03000e 0x120001c03e018007

def z614 : W := mkw 0x1004000100080020 0x0802000080040010 0x40060001800c0030 0x20030000c0060018

def z615 : W := mkw 0x03a8e2b25493044a 0x01d471592a498225 0x3e69e3f27c03000e 0x1f34f1f93e018007

def z616 : W := mkw 0x107e0d6fab681aa0 0x083f06b7d5b40d50 0xdffe1ffffffc1ff1 0xefff0ffffffe0ff8

def z617 : W := mkw 0x722e8ba39c154052 0x391745d1ce0aa029 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z618 : W := mkw 0xa57db28003fb8000 0x52bed94001fdc000 0x1d69e38003b30000 0x0eb4f1c001d98000

def z619 : W := mkw 0x73ae8ba39d3108c2 0x39d745d1ce988461 0x800e03839c3000c0 0x400701c1ce180060

def z620 : W := mkw 0x722e8f27b8000000 0x39174793dc000000 0x161e1f8ffc000000 0x0b0f0fc7fe000000

def z621 : W := mkw 0x7a7fdffff8154000 0x3d3feffffc0aa000 0x1f7ffffffc7fe000 0x0fbffffffe3ff000

def z622 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x086fe38003bc0000 0x0437f1c001de0000

def z623 : W := mkw 0x0c531dccae55f356 0x86298ee6572af9ab 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z624 : W := mkw 0x0c537ddceed7f75e 0x8629beee776bfbaf 0x3ff1fffc7fc3ff0f 0x9ff8fffe3fe1ff87

def z625 : W := mkw 0xa57fbb8007ffe156 0x52bfddc003fff0ab 0xfdffff8003ffe3ff 0x7effffc001fff1ff

def z626 : W := mkw 0x1028006b01201aa0 0x0814003580900d50 0xdbe8007f83b01ff1 0xedf4003fc1d80ff8

def z627 : W := mkw 0x03a8822211200880 0x01d4411108900440 0x0000000000000000 0x0000000000000000

def z628 : W := mkw 0x7ffffffffff3bfce 0xbffffffffff9dfe7 0xbffffffffff3ffcf 0xdffffffffff9ffe7

def z629 : W := mkw 0x0380e2905493044a 0x01c071482a498225 0xb789e3827c3300cf 0x5bc4f1c13e198067

def z630 : W := mkw 0x00000404ac002156 0x00000202560010ab 0xf7901c0ffc43e3ff 0x7bc80e07fe21f1ff

def z631 : W := mkw 0xa57fbb8003fff70c 0xd2bfddc001fffb86 0x3dffff8003ffff0f 0x9effffc001ffff87

def z632 : W := mkw 0x00020d84ac154052 0x000106c2560aa029 0xd61e1f8ffc3c00f0 0x6b0f0fc7fe1e0078

def z633 : W := mkw 0x13fce27b53ea1ea8 0x09fe713da9f50f54 0xdbffe07f83fc1ff1 0xedfff03fc1fe0ff8

def z634 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x2411fc0c6043e30e 0x1208fe063021f187

def z635 : W := mkw 0xb57db26b03ea9aa0 0x5abed93581f54d50 0xdbffe07f83fc1ff1 0xedfff03fc1fe0ff8

def z636 : W := mkw 0x7affdf7ffc000cca 0x3d7fefbffe000665 0xbefffffffc001ccf 0xdf7ffffffe000e67

def z637 : W := mkw 0x107c004903681220 0x083e002481b40910 0x597e000d83fc0330 0x2cbf0006c1fe0198

def z638 : W := mkw 0x000209808c154052 0x000104c0460aa029 0xd39e038f9c7c03f1 0x69cf01c7ce3e01f8

def z639 : W := mkw 0x5200002398000000 0x29000011cc000000 0x000000039c000000 0x00000001ce000000

def z640 : W := mkw 0x78571d4da8000000 0x3c2b8ea6d4000000 0x161e1f8ffc000000 0x0b0f0fc7fe000000

def z641 : W := mkw 0x1054004902481220 0x082a002481240910 0x0000000000000000 0x0000000000000000

def z642 : W := mkw 0x00020d04a8000000 0x0001068254000000 0x00161c0d80000000 0x000b0e06c0000000

def z643 : W := mkw 0x7a7dd67f70000000 0x3d3eeb3fb8000000 0x1e71fc7c60000000 0x0f38fe3e30000000

def z644 : W := mkw 0x002c000001280000 0x0016000000940000 0x000e0000003c0000 0x00070000001e0000

def z645 : W := mkw 0x2057190000000000 0x102b8c8000000000 0x00161c0000000000 0x000b0e0000000000

def z646 : W := mkw 0x5a7c447ffb681aa0 0x2d3e223ffdb40d50 0xdbfe007ffffc1ff1 0xedff003ffffe0ff8

def z647 : W := mkw 0x0000000004000042 0x0000000002000021 0xa28000027c0000cf 0x514000013e000067

def z648 : W := mkw 0x03aaefb6fdb76dde 0x01d577db7edbb6ef 0xbfe9fff27fb3fccf 0xdff4fff93fd9fe67

def z649 : W := mkw 0x00020d04a8046114 0x000106825402308a 0x00001c000000e000 0x00000e0000007000

def z650 : W := mkw 0x000209808c154052 0x000104c0460aa029 0xf78e0383fc3f00ff 0x7bc701c1fe1f807f

def z651 : W := mkw 0x0c01745c6082b70c 0x8600ba2e30415b86 0x2681fc7c6003ff0f 0x9340fe3e3001ff87

def z652 : W := mkw 0x1054004903681aa0 0x082a002481b40d50 0xc196000d83fc1ff1 0xe0cb0006c1fe0ff8

def z653 : W := mkw 0x00020d04ac002156 0x00010682560010ab 0xf69e1f8ffc0003ff 0x7b4f0fc7fe0001ff

def z654 : W := mkw 0x0002090088000000 0x0001048044000000 0x000e03839c000000 0x000701c1ce000000

def z655 : W := mkw 0x0000000000000000 0x0000000000000000 0xc280000f800003f1 0x61400007c00001f8

def z656 : W := mkw 0x107e0d6fa8000000 0x083f06b7d4000000 0x1e7e1ffffc000000 0x0f3f0ffffe000000

def z657 : W := mkw 0x03a8e23251a20c88 0x01d4711928d10644 0x3fe1e07063831c0f 0x9ff0f03831c18e07

def z658 : W := mkw 0x107c006b00000000 0x083e003580000000 0x0860007000000000 0x0430003800000000

def z659 : W := mkw 0xfc571d4daa4cc000 0x7e2b8ea6d5266000 0x00161c0d804ce000 0x000b0e06c0267000

def z660 : W := mkw 0x01a8a28005b30cca 0x00d4514002d98665 0xbde9e38003b31ccf 0xdef4f1c001d98e67

def z661 : W := mkw 0x13fc82eb17791ae2 0x09fe41758bbc8d71 0xdbfe03ff9ffc1ff1 0xedff01ffcffe0ff8

def z662 : W := mkw 0x03a882a2153108c2 0x01d441510a988461 0x9be803f21fb01cc1 0xcdf401f90fd80e60

def z663 : W := mkw 0x0000000003680000 0x0000000001b40000 0x0100000003fc0000 0x0080000001fe0000

def z664 : W := mkw 0x0000000000000000 0x0000000000000000 0x111e0000007c0000 0x088f0000003e0000

def z665 : W := mkw 0x722c822310000000 0x3916411188000000 0x0000000000000000 0x0000000000000000

def z666 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xa9e1e07003b31ccf 0xd4f0f03801d98e67

def z667 : W := mkw 0xac577d5c62cef70c 0xd62bbeae31677b86 0x3ff7fc7c63cfff0f 0x9ffbfe3e31e7ff87

def z668 : W := mkw 0x0002098004154042 0x000104c0020aa021 0xb79e1f827c7fe0cf 0x5bcf0fc13e3ff067

def z669 : W := mkw 0xa57fbb0003ea8000 0x52bfdd8001f54000 0x1c7fff8003800000 0x0e3fffc001c00000

def z670 : W := mkw 0x0050004800000000 0x0028002400000000 0x1a70007c00000000 0x0d38003e00000000

def z671 : W := mkw 0x7e7df67f72c2b70c 0xbf3efb3fb9615b86 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z672 : W := mkw 0x102c002300000000 0x0816001180000000 0x000e000380000000 0x00070001c0000000

def z673 : W := mkw 0x0c51745c63eabfac 0x8628ba2e31f55fd6 0xfff1fc7c63ffffff 0xfff8fe3e31ffffff

def z674 : W := mkw 0x1054006b02481aa0 0x082a003581240d50 0xc296007f804c1ff1 0xe14b003fc0260ff8

def z675 : W := mkw 0x0c037d94ec97e55e 0x8601beca764bf2af 0xf79fff8ffc7fe3ff 0x7bcfffc7fe3ff1ff

def z676 : W := mkw 0x10560dcdae5d7376 0x082b06e6d72eb9bb 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z677 : W := mkw 0x7855104900000000 0x3c2a882480000000 0x0000000000000000 0x0000000000000000

def z678 : W := mkw 0x0128828001310000 0x0094414000988000 0x0008038000300000 0x000401c000180000

def z679 : W := mkw 0x0000048424112146 0x00000242120890a3 0xb7981f8e7c73e3cf 0x5bcc0fc73e39f1e7

def z680 : W := mkw 0x7a7fdffffc110042 0x3d3feffffe088021 0xbffffffffc3300cf 0x5ffffffffe198067

def z681 : W := mkw 0x0c7d745c63eab70c 0x863eba2e31f55b86 0x3ffffc7c63ffff0f 0x9ffffe3e31ffff87

def z682 : W := mkw 0x0000000002481220 0x0000000001240910 0x40000000004c0330 0x2000000000260198

def z683 : W := mkw 0xa0060900000c4000 0x5003048000062000 0x00060000000c0000 0x0003000000060000

def z684 : W := mkw 0x03a8e23251a20c88 0x01d4711928d10644 0x9be9e07203b01cc1 0xcdf4f03901d80e60

def z685 : W := mkw 0x107e09eb8f7d5af2 0x083f04f5c7bead79 0xdbfe03ff9ffc1ff1 0xedff01ffcffe0ff8

def z686 : W := mkw 0x202e8b0000000000 0x1017458000000000 0x000e038000000000 0x000701c000000000

def z687 : W := mkw 0x0c5174dc66d7f75e 0x8628ba6e336bfbaf 0xfff1fc7c63ffffff 0xfff8fe3e31ffffff

def z688 : W := mkw 0x0000601040820408 0x0000300820410204 0x0861e07003801c00 0x8430f03801c00e00

def z689 : W := mkw 0x13fce27b53ea1ea8 0x09fe713da9f50f54 0x0861e07003801c00 0x8430f03801c00e00

def z690 : W := mkw 0x107c006b02481220 0x083e003581240910 0x5a7e007f804c0330 0x2d3f003fc0260198

def z691 : W := mkw 0x00000404a8000000 0x0000020254000000 0x0200000ffc000000 0x01000007fe000000

def z692 : W := mkw 0x0180609045b30cca 0x00c0304822d98665 0xbfe1e07063b31ccf 0xdff0f03831d98e67

def z693 : W := mkw 0x102e09a38d3d48f2 0x081704d1c69ea479 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z694 : W := mkw 0xa57fbf84afffe156 0x52bfdfc257fff0ab 0x3d7fff807fffe00e 0x1ebfffc03ffff007

def z695 : W := mkw 0x0380828014110042 0x01c041400a088021 0x000003801c000000 0x000001c00e000000

def z696 : W := mkw 0x1000006b03681aa0 0x0800003581b40d50 0xc380007f83fc1ff1 0xe1c0003fc1fe0ff8

def z697 : W := mkw 0x0128e29041b30408 0x0094714820d98204 0x3fe9e3f063b31c0f 0x9ff4f1f831d98e07

def z698 : W := mkw 0x13fce2fb57fb1eea 0x09fe717dabfd8f75 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z699 : W := mkw 0x00026d94ec97655e 0x000136ca764bb2af 0xffffffffffffffff 0xffffffffffffffff

def z700 : W := mkw 0x78575d5de8000000 0x3c2baeaef4000000 0x1e77fc7de0000000 0x0f3bfe3ef0000000

def z701 : W := mkw 0x03a8a2a215b30cca 0x01d451510ad98665 0xa18803821fb31ccf 0xd0c401c10fd98e67

def z702 : W := mkw 0x107c046f23683ba4 0x083e023791b41dd2 0xfffe1c7fe3ffffff 0xffff0e3ff1ffffff

def z703 : W := mkw 0x1c7d146f2368bba4 0x8e3e8a3791b45dd2 0xdbfe1c7f83fcfff1 0xedff0e3fc1fe7ff8

def z704 : W := mkw 0x08535ddcec156156 0x0429aeee760ab0ab 0xfffffffffc7fe3ff 0x7ffffffffe3ff1ff

def z705 : W := mkw 0x7a7fdf7ffc002156 0x3d3fefbffe0010ab 0xfefffffffc0003ff 0x7f7ffffffe0001ff

def z706 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0xb7881f827c33e0cf 0x5bc40fc13e19f067

def z707 : W := mkw 0x147d306b02c28000 0x0a3e983581614000 0x1f7ffc7f83c3e000 0x0fbffe3fc1e1f000

def z708 : W := mkw 0x7a7dd27b50000000 0x3d3ee93da8000000 0x1e7fe3fffc000000 0x0f3ff1fffe000000

def z709 : W := mkw 0x6a2fdf14f8000000 0x3517ef8a7c000000 0x040fff807c000000 0x0207ffc03e000000

def z710 : W := mkw 0x0579b20003e28000 0x02bcd90001f14000 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z711 : W := mkw 0x4a28c636f8000000 0x2514631b7c000000 0x1e69e3f27c000000 0x0f34f1f93e000000

def z712 : W := mkw 0x722e8ba39d3d48f2 0x391745d1ce9ea479 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z713 : W := mkw 0xb52fbba301bfc8a0 0x5a97ddd180dfe450 0xc40fff83803fe0f0 0x6207ffc1c01ff078

def z714 : W := mkw 0x018020800493044a 0x00c0104002498225 0x2180000003831c0f 0x90c0000001c18e07

def z715 : W := mkw 0xa47f9b00036cc000 0x523fcd8001b66000 0x1d7fff8003fce000 0x0ebfffc001fe7000

def z716 : W := mkw 0x5a00447ff8002114 0x2d00223ffc00108a 0x4200007ffc000330 0x2100003ffe000198

def z717 : W := mkw 0xa52fbb8001bfc000 0x5297ddc000dfe000 0x151fff80007fe000 0x0a8fffc0003ff000

def z718 : W := mkw 0x0800445c60003304 0x8400222e30001982 0x0200007c60000300 0x0100003e30000180

def z719 : W := mkw 0x0a28c67e70000000 0x0514633f38000000 0x1e69e3fe7c000000 0x0f34f1ff3e000000

def z720 : W := mkw 0x147c20eb07fffffe 0x8a3e107583ffffff 0xfbfe007f83ffffff 0xfdff003fc1ffffff

def z721 : W := mkw 0x0451300002c29608 0x8228980001614b04 0x1d71fc0003c3fc00 0x8eb8fe0001e1fe00

def z722 : W := mkw 0x7a7fdf7ff9201aa0 0x3d3fefbffc900d50 0xdfffffffffb01ff1 0xefffffffffd80ff8

def z723 : W := mkw 0xdf0064fffbffc000 0x6f80327ffdffe000 0x0300007fffffe000 0x0180003ffffff000

def z724 : W := mkw 0xa7ffbba29fffc8d2 0x53ffddd14fffe469 0xdd7fff839fffe0f0 0x6ebfffc1cffff078

def z725 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x5d7fff8d83ffe330 0x2ebfffc6c1fff198

def z726 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x2c71fc7c63c3ff0e 0x9638fe3e31e1ff87

def z727 : W := mkw 0x7a7fdf7ffb681200 0x3d3fefbffdb40900 0x1ffffffffffc1f01 0x8ffffffffffe0f80

def z728 : W := mkw 0xa4579b00024cc000 0x522bcd8001266000 0x0417ff80004ce000 0x020bffc000267000

def z729 : W := mkw 0x8500208007ffc042 0x4280104003ffe021 0xa180000003ffe0cf 0x50c0000001fff067

def z730 : W := mkw 0xfe7fdf7ffa4cd220 0x7f3fefbffd266910 0x5e7ffffffc4ce330 0x2f3ffffffe267198

def z731 : W := mkw 0xa503bb800097c000 0x5281ddc0004be000 0x1509ff800033e000 0x0a84ffc00019f000

def z732 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xaee1e3f27f831ccf 0xd770f1f93fc18e67

def z733 : W := mkw 0xa57fbb8002dfc000 0x52bfddc0016fe000 0x1c7fff80004fe000 0x0e3fffc00027f000

def z734 : W := mkw 0x7a7fdf7ffa401aa0 0x3d3fefbffd200d50 0xdfffffffffc01ff1 0xefffffffffe00ff8

def z735 : W := mkw 0x8580208005b7ccca 0x42c0104002dbe665 0xa180000003b3fccf 0xd0c0000001d9fe67

def z736 : W := mkw 0x6a03df14f8046114 0x3501ef8a7c02308a 0x4417ff8dfc4ce330 0x220bffc6fe267198

def z737 : W := mkw 0x1c55745d62cab72c 0x8e2aba2eb1655b96 0xfffffc7fe3ffffff 0xfffffe3ff1ffffff

def z738 : W := mkw 0xb57fbbeb03ffdaa0 0x5abfddf581ffed50 0x1ffffffc03ffff01 0x8ffffffe01ffff80

def z739 : W := mkw 0x227f9b2210000000 0x113fcd9108000000 0x1c7fff821c000000 0x0e3fffc10e000000

def z740 : W := mkw 0x057bbb8003f7c000 0x02bdddc001fbe000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z741 : W := mkw 0x7a57df5df8000000 0x3d2befaefc000000 0x0401ff807c000000 0x0200ffc03e000000

def z742 : W := mkw 0x0451300002c28000 0x0228980001614000 0x1d7ffc0003ffe000 0x0ebffe0001fff000

def z743 : W := mkw 0xb47f396b03eedaa0 0x5a3f9cb581f76d50 0xdffffc7f83fffff1 0xeffffe3fc1fffff8

def z744 : W := mkw 0x6a03df36f8000000 0x3501ef9b7c000000 0x0601fff27c000000 0x0300fff93e000000

def z745 : W := mkw 0x7a7fdf7ff8003304 0xbd3fefbffc001982 0x1e7ffffffc000300 0x0f3ffffffe000180

def z746 : W := mkw 0x03aacfb6fd356dde 0x01d567db7e9ab6ef 0xe28e03fffc3c1fff 0xf14701fffe1e0fff

def z747 : W := mkw 0x0451344c22c2b304 0x02289a2611615982 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z748 : W := mkw 0x0451300002c28000 0x0228980001614000 0x0871fc0003c0e000 0x0438fe0001e07000

def z749 : W := mkw 0x187f5d7feb681aa0 0x0c3faebff5b40d50 0xdffffffffffc1ff1 0xeffffffffffe0ff8

def z750 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0xde7ffffffc3c00f0 0x6f3ffffffe1e0078

def z751 : W := mkw 0x107e0defaf7d7bf6 0x083f06f7d7bebdfb 0x2c601ff07f83fc0e 0x96300ff83fc1fe07

def z752 : W := mkw 0xb47f9b6b036cdaa0 0x5a3fcdb581b66d50 0xdfffffff83fcfff1 0xefffffffc1fe7ff8

def z753 : W := mkw 0x03aaef36f9a66d9c 0x01d5779b7cd336ce 0x4877fc7d83ccff30 0xa43bfe3ec1e67f98

def z754 : W := mkw 0xa57bbb8003f7c000 0x52bdddc001fbe000 0x1d79ff8003f3e000 0x0ebcffc001f9f000

def z755 : W := mkw 0xb57fbb8103ffc020 0x5abfddc081ffe010 0x5d7fff8183ffe030 0x2ebfffc0c1fff018

def z756 : W := mkw 0x7a7fdf7ff8044000 0x3d3fefbffc022000 0x1e7ffffffc4ce000 0x0f3ffffffe267000

def z757 : W := mkw 0xa7abbba215b7c8c2 0x53d5ddd10adbe461 0x8409ff821c33e0c0 0x4204ffc10e19f060

def z758 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x0a6fe3fffc000000 0x0537f1fffe000000

def z759 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0x3fe1e3f07f831c0f 0x9ff0f1f83fc18e07

def z760 : W := mkw 0x002a8b8000154000 0x001545c0000aa000 0x1d7fff80007fe000 0x0ebfffc0003ff000

def z761 : W := mkw 0x0180609045b30cca 0x00c0304822d98665 0xa380007063b31ccf 0xd1c0003831d98e67

def z762 : W := mkw 0xa557398003ffc000 0x52ab9cc001ffe000 0x1d77fc0003ffe000 0x0ebbfe0001fff000

def z763 : W := mkw 0x000060904493044a 0x0000304822498225 0x3fe1e3f07f831c0f 0x9ff0f1f83fc18e07

def z764 : W := mkw 0xb57fbbeb03ffdaa0 0x5abfddf581ffed50 0xddfffff003fffff1 0xeefffff801fffff8

def z765 : W := mkw 0x03a8e2b25493044a 0x01d471592a498225 0x3fe9e3f27f831c0f 0x9ff4f1f93fc18e07

def z766 : W := mkw 0xa57fbba203ffc880 0x52bfddd101ffe440 0xdfffffff83fffff1 0xefffffffc1fffff8

def z767 : W := mkw 0xa57db604afeaa156 0x52bedb0257f550ab 0xeae1e00fff8003ff 0x7570f007ffc001ff

def z768 : W := mkw 0x102c006b01281aa0 0x0816003580940d50 0xdbee007f83bc1ff1 0xedf7003fc1de0ff8

def z769 : W := mkw 0x1455304902ca9220 0x0a2a982481654910 0x5d77fc0d83cfe330 0x2ebbfe06c1e7f198

def z770 : W := mkw 0x62039b0098000000 0x3101cd804c000000 0x0401ff801c000000 0x0200ffc00e000000

def z771 : W := mkw 0x850020800497e156 0x42801040024bf0ab 0xe1800000007fe3ff 0x70c00000003ff1ff

def z772 : W := mkw 0x6b83ff94fc97655e 0x35c1ffca7e4bb2af 0x2401ff807c03e00e 0x1200ffc03e01f007

def z773 : W := mkw 0x7a7fdf7ff8080020 0x3d3fefbffc040010 0x5e7ffffffc0c0030 0x2f3ffffffe060018

def z774 : W := mkw 0x13fc826b13681aa0 0x09fe413589b40d50 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z775 : W := mkw 0x040020800497e55e 0x82001040024bf2af 0x200000000003e00e 0x100000000001f007

def z776 : W := mkw 0x03a8e29055b3044a 0x01d471482ad98225 0x3fe9e3f07fb31c0f 0x9ff4f1f83fd98e07

def z777 : W := mkw 0xa6d75932564cccca 0x536bac992b266665 0xa2961c727c4cfccf 0xd14b0e393e267e67

def z778 : W := mkw 0x78575d5de8000000 0x3c2baeaef4000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z779 : W := mkw 0x327fdb7b53681aa0 0x193fedbda9b40d50 0xdffffffffffc1ff1 0xeffffffffffe0ff8

def z780 : W := mkw 0x7a7dd2fb54156156 0x3d3ee97daa0ab0ab 0xe9e1e070007fe3ff 0x74f0f038003ff1ff

def z781 : W := mkw 0x0002098004154042 0x000104c0020aa021 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z782 : W := mkw 0x227fdb1050000000 0x113fed8828000000 0x1c7fff807c000000 0x0e3fffc03e000000

def z783 : W := mkw 0xa52bbb800097c000 0x5295ddc0004be000 0x1c69ff800003e000 0x0e34ffc00001f000

def z784 : W := mkw 0xa557bb8002dfc000 0x52abddc0016fe000 0x151fff80007fe000 0x0a8fffc0003ff000

def z785 : W := mkw 0x07f9b2a217f388c2 0x03fcd9510bf9c461 0x9d79ff821ff3e0c0 0x4ebcffc10ff9f060

def z786 : W := mkw 0x5a00447ffc003bf6 0x2d00223ffe001dfb 0xe280007ffc001fff 0xf140003ffe000fff

def z787 : W := mkw 0x4a004414fc002156 0x2500220a7e0010ab 0x200000007c00000e 0x100000003e000007

def z788 : W := mkw 0x0451300003ea9aa0 0x0228980001f54d50 0xddf1fc0003fffff1 0xeef8fe0001fffff8

def z789 : W := mkw 0xa5ffbba207ffccca 0x52ffddd103ffe665 0xbffffff203fffccf 0xdffffff901fffe67

def z790 : W := mkw 0x5a28c27b50000000 0x2d14613da8000000 0x1e69e3f27c000000 0x0f34f1f93e000000

def z791 : W := mkw 0xfe7fdf7ffb6cdaa0 0x7f3fefbffdb66d50 0xdffffffffffcfff1 0xeffffffffffe7ff8

def z792 : W := mkw 0x7a7fdf7ffb681aa0 0x3d3fefbffdb40d50 0xde7fffffffbc1cf0 0xef3fffffffde0e78

def z793 : W := mkw 0xa57fbb8003ffc880 0x52bfddc001ffe440 0x9dffff8003fffcc1 0xceffffc001fffe60

def z794 : W := mkw 0x727f9f27b8000000 0x393fcf93dc000000 0x1e7fff8ffc000000 0x0f3fffc7fe000000

def z795 : W := mkw 0x127c826b13681aa0 0x093e413589b40d50 0xdbfe03ff9ffc1ff1 0xedff01ffcffe0ff8

def z796 : W := mkw 0x5a00447ff8002104 0x2d00223ffc001082 0x2280007ffc00030f 0x1140003ffe000187

def z797 : W := mkw 0xa503bb800097c000 0x5281ddc0004be000 0xd79fff8f807fe3f1 0x6bcfffc7c03ff1f8

def z798 : W := mkw 0xa57fbb8003ffc408 0x52bfddc001ffe204 0x3dffff8003fffc0f 0x9effffc001fffe07

def z799 : W := mkw 0xb57fbba303ffdaa0 0x5abfddd181ffed50 0xddffff8383fffff1 0xeeffffc1c1fffff8

def z800 : W := mkw 0x6a03df5cf800370c 0xb501efae7c001b86 0x2681fffc7c001f0f 0x9340fffe3e000f87

def z801 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0xe41e1f8ffc7fe3fe 0x720f0fc7fe3ff1ff

def z802 : W := mkw 0x7a57df5df8000000 0x3d2befaefc000000 0x1e77fffdfc000000 0x0f3bfffefe000000

def z803 : W := mkw 0xb3ae8ba3153d48e2 0x59d745d18a9ea471 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z804 : W := mkw 0x5a00447ffc00375e 0xad00223ffe001baf 0xe280007ffc001fff 0xf140003ffe000fff

def z805 : W := mkw 0x727ecb7bd8000000 0x393f65bdec000000 0x1e7fe3fffc000000 0x0f3ff1fffe000000

def z806 : W := mkw 0x0ff996ee3771bbc6 0x87fccb771bb8dde3 0x80181f8e1c70e3c0 0x400c0fc70e3871e0

def z807 : W := mkw 0x0180208005b30cca 0x00c0104002d98665 0xa0000000003300ce 0x5000000000198067

def z808 : W := mkw 0x2403bb0000828000 0x1201dd8000414000 0x0401ff800003e000 0x0200ffc00001f000

def z809 : W := mkw 0x347fbb6b02c29200 0x1a3fddb581614900 0x1fffffff83c3ff01 0x8fffffffc1e1ff80

def z810 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xbff9fff27ff3fccf 0xdffcfff93ff9fe67

def z811 : W := mkw 0x8500208007fffbf6 0x4280104003fffdfb 0xe180000003ffffff 0xf0c0000001ffffff

def z812 : W := mkw 0x057db28003fb8000 0x02bed94001fdc000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z813 : W := mkw 0x4a00c614f8000000 0x2500630a7c000000 0x0401e3807c000000 0x0200f1c03e000000

def z814 : W := mkw 0x0228c23250000000 0x0114611928000000 0x0869e3f21c000000 0x0434f1f90e000000

def z815 : W := mkw 0xa503bb8003ffc000 0x5281ddc001ffe000 0x0401ff800383e000 0x0200ffc001c1f000

def z816 : W := mkw 0x01d020c807f31eca 0x00e8106403f98f65 0xbbf0007c03f31fcf 0xddf8003e01f98fe7

def z817 : W := mkw 0xb57fbbeb03ffc000 0x5abfddf581ffe000 0x1d7ffff003ffe000 0x0ebffff801fff000

def z818 : W := mkw 0x0451308002d7c000 0x02289840016be000 0x1d71fc0003ffe000 0x0eb8fe0001fff000

def z819 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xac69e3f27fb31cce 0xd634f1f93fd98e67

def z820 : W := mkw 0x0850445cee40375e 0x8428222e77201baf 0xfbfe007ffffc1fff 0xfdff003ffffe0fff

def z821 : W := mkw 0x7a7fdf7ffa403304 0x3d3fefbffd201982 0x3fffffffffc3ff0f 0x9fffffffffe1ff87

def z822 : W := mkw 0x7a7fdf7ff9281aa0 0x3d3fefbffc940d50 0xdefffffffc3c1ff1 0xef7ffffffe1e0ff8

def z823 : W := mkw 0x0228c23250000408 0x0114611928000204 0x3ee9e3f27c001c0f 0x9f74f1f93e000e07

def z824 : W := mkw 0x79d73dcdadb30cca 0x3ceb9ee6d6d98665 0xa1961c0d83b31ccf 0xd0cb0e06c1d98e67

def z825 : W := mkw 0xa5ffbb8007ffc8c2 0x52ffddc003ffe461 0x9d7fff8003ffe0c0 0x4ebfffc001fff060

def z826 : W := mkw 0x0400208006d7e156 0x02001040036bf0ab 0xe180000003ffe3ff 0x70c0000001fff1ff

def z827 : W := mkw 0x87a8e2b255b7ccca 0x43d471592adbe665 0xbfe9e3f27fb3fccf 0xdff4f1f93fd9fe67

def z828 : W := mkw 0x00024d14e8000000 0x0001268a74000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z829 : W := mkw 0x0000200000820000 0x0000100000410000 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z830 : W := mkw 0x147f39eb03ffdaa0 0x0a3f9cf581ffed50 0xdfffffff83fffff1 0xefffffffc1fffff8

def z831 : W := mkw 0x5a7c447ffb683fac 0xad3e223ffdb41fd6 0xfbfe007ffffc1fff 0xfdff003ffffe0fff

def z832 : W := mkw 0x957d30eb03ffdaa0 0x4abe987581ffed50 0xdffffc7f83fffff1 0xeffffe3fc1fffff8

def z833 : W := mkw 0x6a7fdf14fb680000 0x353fef8a7db40000 0x1d7fff807ffc0000 0x0ebfffc03ffe0000

def z834 : W := mkw 0x7a2fdf37f8000000 0x3d17ef9bfc000000 0x161fff8ffc000000 0x0b0fffc7fe000000

def z835 : W := mkw 0xa92ecfdc613d770c 0xd49767ee309ebb86 0x228e03fc603c1f0f 0x914701fe301e0f87

def z836 : W := mkw 0x0228c63670002104 0x0114631b38001082 0x3ff9fffe7c43e30f 0x1ffcffff3e21f187

def z837 : W := mkw 0x08535d5ce8000000 0x0429aeae74000000 0x1e71fffc7c000000 0x0f38fffe3e000000

def z838 : W := mkw 0x8579b28003ffc000 0x42bcd94001ffe000 0x1d79ff8003ffe000 0x0ebcffc001fff000

def z839 : W := mkw 0x7a7fdf7ff8001aa0 0x3d3fefbffc000d50 0x1e7ffffffc001c00 0x8f3ffffffe000e00

def z840 : W := mkw 0x0ba8c6fe75313fce 0x85d4637f3a989fe7 0xa28803fe7c301fcf 0xd14401ff3e180fe7

def z841 : W := mkw 0x02a8e23254820cca 0x015471192a410665 0xbfe9e3f27f831ccf 0xdff4f1f93fc18e67

def z842 : W := mkw 0x7c571d4daa48b324 0xbe2b8ea6d5245992 0x40161c0d804ce330 0x200b0e06c0267198

def z843 : W := mkw 0xb4571d4daa4cf334 0x5a2b8ea6d526799a 0x40161c0d804ce330 0x200b0e06c0267198

def z844 : W := mkw 0x7a7fdf7ff8000880 0x3d3fefbffc000440 0x9efffffffc001cc1 0xcf7ffffffe000e60

def z845 : W := mkw 0xb5ffbbeb07ffdeea 0x5affddf583ffef75 0xffffffff83ffffff 0xffffffffc1ffffff

def z846 : W := mkw 0x0800645c6082370c 0x8400322e30411b86 0x2380007c63831f0f 0x91c0003e31c18f87

def z847 : W := mkw 0xb7fdf27b53ea9ea8 0x5bfef93da9f54f54 0x0861e07003801c00 0x8430f03801c00e00

def z848 : W := mkw 0x0a28c67e7000370c 0x8514633f38001b86 0x3ee9e3fe7c001f0f 0x9f74f1ff3e000f87

def z849 : W := mkw 0x03a8c23251200880 0x01d4611928900440 0x1e69e3f27c000000 0x0f34f1f93e000000

def z850 : W := mkw 0xa47f9f04aa4ce114 0x523fcf825526708a 0x5e7fff8ffc4ce330 0x2f3fffc7fe267198

def z851 : W := mkw 0xa453390002c6c000 0x52299c8001636000 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z852 : W := mkw 0x7a7fdf7ffb681220 0x3d3fefbffdb40910 0x5f7ffffffffc0330 0x2fbffffffffe0198

def z853 : W := mkw 0xa501b20000828000 0x5280d90000414000 0x0401fc000003e000 0x0200fe000001f000

def z854 : W := mkw 0x7a7fdf7ffb680000 0x3d3fefbffdb40000 0xdffffffffffc03f1 0x6ffffffffffe01f8

def z855 : W := mkw 0x02004436fc002156 0x0100221b7e0010ab 0xe280007ffc0003ff 0x7140003ffe0001ff

def z856 : W := mkw 0x8580208007ffdeea 0x42c0104003ffef75 0xe180000003ffffff 0xf0c0000001ffffff

def z857 : W := mkw 0x7a2fdf7ff8000000 0x3d17efbffc000000 0x060ffffffc000000 0x0307fffffe000000

def z858 : W := mkw 0xa503bb8001b7c000 0x5281ddc000dbe000 0x0501ff8003b3e000 0x0280ffc001d9f000

def z859 : W := mkw 0x00531d04a8000000 0x00298e8254000000 0x1e7fff8ffc000000 0x0f3fffc7fe000000

def z860 : W := mkw 0x7a7fdf7ffa40370c 0xbd3fefbffd201b86 0x3fffffffffc01f0f 0x9fffffffffe00f87

def z861 : W := mkw 0x0202cf14f8000000 0x0101678a7c000000 0x0401ff807c000000 0x0200ffc03e000000

def z862 : W := mkw 0x08035d14e8000000 0x0401ae8a74000000 0x0401ff807c000000 0x0200ffc03e000000

def z863 : W := mkw 0xa57fbba203ffc880 0x52bfddd101ffe440 0x9d7fff8203ffe0c0 0x4ebfffc101fff060

def z864 : W := mkw 0x8553398003ffc000 0x42a99cc001ffe000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z865 : W := mkw 0x0479302203e28880 0x023c981101f14440 0x9ff9fc7203f3fcc1 0xcffcfe3901f9fe60

def z866 : W := mkw 0x0a80443674002dce 0x8540221b3a0016e7 0xa28000727c001ccf 0xd14000393e000e67

def z867 : W := mkw 0x207f9b80037d4000 0x103fcdc001bea000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z868 : W := mkw 0xf72fbba39897c000 0x7b97ddd1cc4be000 0x040fff839c03e000 0x0207ffc1ce01f000

def z869 : W := mkw 0x1000006b03681aa0 0x0800003581b40d50 0xd39e007f83fc1ff1 0xe9cf003fc1fe0ff8

def z870 : W := mkw 0x0451308006d38042 0x022898400369c021 0xbff9ff827ff3e0cf 0x5ffcffc13ff9f067

def z871 : W := mkw 0x15fc20eb07fbbfee 0x8afe107583fddff7 0xfbfe007f83ffffff 0xfdff003fc1ffffff

def z872 : W := mkw 0x7a7fdf7ffa400000 0x3d3fefbffd200000 0x1f7fffffffc00000 0x0fbfffffffe00000

def z873 : W := mkw 0x08035d14e8000000 0x0401ae8a74000000 0x161fff8ffc000000 0x0b0fffc7fe000000

def z874 : W := mkw 0x6a03df14f800250c 0xb501ef8a7c001286 0x2401ff807c00000e 0x1200ffc03e000007

def z875 : W := mkw 0x0800445c63683fac 0x8400222e31b41fd6 0xe380007c63fc1fff 0xf1c0003e31fe0fff

def z876 : W := mkw 0xb57fbb6b03eedaa0 0x5abfddb581f76d50 0xdbfffc7f83fcfff1 0xedfffe3fc1fe7ff8

def z877 : W := mkw 0x727fdb33d8000000 0x393fed99ec000000 0x1e7ffff3fc000000 0x0f3ffff9fe000000

def z878 : W := mkw 0x727f9b6b9b681aa0 0x393fcdb5cdb40d50 0xdfffffff9ffc1ff1 0xefffffffcffe0ff8

def z879 : W := mkw 0xfe7fdf7ffa488000 0x7f3fefbffd244000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z880 : W := mkw 0xa503bb808c97c052 0x5281ddc0464be029 0xc40fff839c3fe0f0 0x6207ffc1ce1ff078

def z881 : W := mkw 0x2a7fdf7e70000000 0x153fefbf38000000 0x1e7ffffe7c000000 0x0f3fffff3e000000

def z882 : W := mkw 0x627f9b0098000000 0x313fcd804c000000 0x1c7fff801c000000 0x0e3fffc00e000000

def z883 : W := mkw 0x0400208007fffffe 0x8200104003ffffff 0xe180000003ffffff 0xf0c0000001ffffff

def z884 : W := mkw 0xa583bb800497c44a 0x52c1ddc0024be225 0x2401ff800003e00e 0x1200ffc00001f007

def z885 : W := mkw 0x217fbb8001b74000 0x10bfddc000dba000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z886 : W := mkw 0x7a7fdb7bd8000000 0x3d3fedbdec000000 0x1c7ffff39c000000 0x0e3ffff9ce000000

def z887 : W := mkw 0x6a53df14f8000000 0x3529ef8a7c000000 0x1c71ff807c000000 0x0e38ffc03e000000

def z888 : W := mkw 0x857d308003ffc000 0x42be984001ffe000 0x1d7ffc0003ffe000 0x0ebffe0001fff000

def z889 : W := mkw 0xa553bbc802d7d200 0x52a9dde4016be900 0x1ff1fffc03c3ff01 0x8ff8fffe01e1ff80

def z890 : W := mkw 0x03ace2b255bb0cca 0x01d671592add8665 0xbfefe3f27fbf1ccf 0xdff7f1f93fdf8e67

def z891 : W := mkw 0x222ecb3250000000 0x1117659928000000 0x1e6fe3f27c000000 0x0f37f1f93e000000

def z892 : W := mkw 0x207f9b0000000000 0x103fcd8000000000 0x1d7fff800043e000 0x0ebfffc00021f000

def z893 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x1e71fffc7c000000 0x0f38fffe3e000000

def z894 : W := mkw 0xb57fbbeb03ffc000 0x5abfddf581ffe000 0xdfffffff83ffe3f1 0x6fffffffc1fff1f8

def z895 : W := mkw 0xa47f390003eec000 0x523f9c8001f76000 0x1d7ffc0003ffe000 0x0ebffe0001fff000

def z896 : W := mkw 0x6a03df14fb681aa0 0x3501ef8a7db40d50 0xc581ff807ffc1ff1 0xe2c0ffc03ffe0ff8

def z897 : W := mkw 0x1054004903681aa0 0x082a002481b40d50 0xdbf6007d83fc1ff1 0xedfb003ec1fe0ff8

def z898 : W := mkw 0x0c5379d8ced7d65a 0x8629bcec676beb2d 0xc86fe3f39fbc1cf0 0xe437f1f9cfde0e78

def z899 : W := mkw 0x0180208005b30cca 0x00c0104002d98665 0xe180000003ff1fff 0xf0c0000001ff8fff

def z900 : W := mkw 0x1a7dd67f73681aa0 0x0d3eeb3fb9b40d50 0xdffffffffffc1ff1 0xeffffffffffe0ff8

def z901 : W := mkw 0x762eab239ac2b70c 0xbb175591cd615b86 0x218e03839fc3ff0f 0x90c701c1cfe1ff87

def z902 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x1ffffffffc400301 0x0ffffffffe200180

def z903 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x1f7ffffffc43e000 0x0fbffffffe21f000

def z904 : W := mkw 0x058020800493a54e 0x82c010400249d2a7 0x200000000003e00e 0x100000000001f007

def z905 : W := mkw 0x7a7fdf7ffa481220 0x3d3fefbffd240910 0xdffffffffc7c03f1 0x6ffffffffe3e01f8

def z906 : W := mkw 0x0180208005b30cca 0x00c0104002d98665 0x2000000003831c0e 0x9000000001c18e07

def z907 : W := mkw 0x857c208007ffe156 0x42be104003fff0ab 0xfbfe000f83ffe3ff 0x7dff0007c1fff1ff

def z908 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x1ffffff003fffc01 0x8ffffff801fffe00

def z909 : W := mkw 0xa4039b000004c000 0x5201cd8000026000 0x0401ff800000e000 0x0200ffc000007000

def z910 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x0e61fffffc000000 0x0730fffffe000000

def z911 : W := mkw 0xb57fbbc903ffdaa0 0x5abfdde481ffed50 0xddffff8d83fffff1 0xeeffffc6c1fffff8

def z912 : W := mkw 0xa57fbba203ffdaa0 0x52bfddd101ffed50 0xdffffff203fffff1 0xeffffff901fffff8

def z913 : W := mkw 0x6a03df14f8000000 0x3501ef8a7c000000 0x1611ff8c7c000000 0x0b08ffc63e000000

def z914 : W := mkw 0x01a8208005b30cca 0x00d4104002d98665 0xb9e8000003b31ccf 0xdcf4000001d98e67

def z915 : W := mkw 0x01a820a205b30cca 0x00d4105102d98665 0xa9e0007003b31ccf 0xd4f0003801d98e67

def z916 : W := mkw 0x0828447e61203f8c 0x8414223f30901fc6 0xbbe8007e63b01fcf 0xddf4003f31d80fe7

def z917 : W := mkw 0x0c55745c62cab70c 0x862aba2e31655b86 0x3ff7fc7c63cfff0f 0x9ffbfe3e31e7ff87

def z918 : W := mkw 0x0580208007f39eca 0x82c0104003f9cf65 0xa180000003b31ccf 0xd0c0000001d98e67

def z919 : W := mkw 0x957c20eb07fffbf6 0x4abe107583fffdfb 0xfbfe007f83ffffff 0xfdff003fc1ffffff

def z920 : W := mkw 0x5a7cc67ff8000000 0x2d3e633ffc000000 0x1e7fe3fffc000000 0x0f3ff1fffe000000

def z921 : W := mkw 0xa503bb800497c042 0x5281ddc0024be021 0x2401ff807c03e00e 0x1200ffc03e01f007

def z922 : W := mkw 0x0078006a03601a80 0x003c003501b00d40 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z923 : W := mkw 0x0180208005bb0cea 0x00c0104002dd8675 0xe180000003bf1cff 0xf0c0000001df8e7f

def z924 : W := mkw 0x0328e2b251b30408 0x0194715928d98204 0x3fe9e3f27fb31c0f 0x9ff4f1f93fd98e07

def z925 : W := mkw 0x5a2acf7ff8000000 0x2d1567bffc000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z926 : W := mkw 0xb57fbbeb03ffd220 0x5abfddf581ffe910 0x5f7fffff83ffe330 0x2fbfffffc1fff198

def z927 : W := mkw 0x098064dc65b33fce 0x84c0326e32d99fe7 0xa380007c63b31fcf 0xd1c0003e31d98fe7

def z928 : W := mkw 0x0380e2b254930cca 0x01c071592a498665 0xbfe1e3f27f831ccf 0xdff0f1f93fc18e67

def z929 : W := mkw 0xfc571d4daa4cf304 0xfe2b8ea6d5267982 0x00161c0d804ce300 0x000b0e06c0267180

def z930 : W := mkw 0x087c445c6368370c 0x843e222e31b41b86 0x3bfe007c63fc1f0f 0x9dff003e31fe0f87

def z931 : W := mkw 0x0128a2a205b308c2 0x0094515102d98461 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z932 : W := mkw 0x7a7fdf7ffb601a80 0x3d3fefbffdb00d40 0x9ffffffffff01fc1 0xcffffffffff80fe0

def z933 : W := mkw 0x7bffdf7ff9200880 0x3dffefbffc900440 0x1e7ffffffc000000 0x0f3ffffffe000000

def z934 : W := mkw 0x0280443674002dce 0x0140221b3a0016e7 0xa280007e7c001fcf 0xd140003f3e000fe7

def z935 : W := mkw 0x028060b254930cca 0x014030592a498665 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z936 : W := mkw 0x207f9f04ab680000 0x103fcf8255b40000 0xdfffff8ffffc03f1 0x6fffffc7fffe01f8

def z937 : W := mkw 0x0451300002c28000 0x0228980001614000 0x0c61fc000383e000 0x0630fe0001c1f000

def z938 : W := mkw 0xa57fbba207ffc8c2 0x52bfddd103ffe461 0xbffffff27ffffccf 0xdffffff93ffffe67

def z939 : W := mkw 0x1c2d743761aaadac 0x8e16ba1bb0d556d6 0xe40ffc03e03fe0fe 0x7207fe01f01ff07f

def z940 : W := mkw 0xa503bb808c97c052 0x5281ddc0464be029 0x0401ff801c03e000 0x0200ffc00e01f000

def z941 : W := mkw 0xf77fbba39fffc052 0x7bbfddd1cfffe029 0xdd7fff839fffe0f0 0x6ebfffc1cffff078

def z942 : W := mkw 0x5a00447f7000370c 0xad00223fb8001b86 0x2280007c60001f0f 0x9140003e30000f87

def z943 : W := mkw 0xfe7fdf7ffa4ce114 0x7f3fefbffd26708a 0x5e7ffffffc4ce330 0x2f3ffffffe267198

def z944 : W := mkw 0x6a03df14f8000000 0x3501ef8a7c000000 0x0601ff8ffc000000 0x0300ffc7fe000000

def z945 : W := mkw 0x147d106b03689aa0 0x0a3e883581b44d50 0xdbfe1c7f83fcfff1 0xedff0e3fc1fe7ff8

def z946 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x3ff9fffe7fc3ff0f 0x9ffcffff3fe1ff87

def z947 : W := mkw 0x7a7fdf7ff8002104 0x3d3fefbffc001082 0x1e7ffffffc40e300 0x0f3ffffffe207180

def z948 : W := mkw 0x1a80447f74003fee 0x8d40223fba001ff7 0xe280007ffc001fff 0xf140003ffe000fff

def z949 : W := mkw 0x182c447f61283fac 0x8c16223fb0941fd6 0xe28e007fe03c1fff 0xf147003ff01e0fff

def z950 : W := mkw 0xa457390002cec000 0x522b9c8001676000 0x0877fc0003cce000 0x043bfe0001e67000

def z951 : W := mkw 0xa57fbb800097c000 0x52bfddc0004be000 0x1d7fff80007fe000 0x0ebfffc0003ff000

def z952 : W := mkw 0xa583bb8005b7ccca 0x52c1ddc002dbe665 0xa581ff8003b3fccf 0xd2c0ffc001d9fe67

def z953 : W := mkw 0x8451300002cec000 0x4228980001676000 0x1d71fc0003cfe000 0x0eb8fe0001e7f000

def z954 : W := mkw 0x0800445c6000370c 0x8400222e30001b86 0xf39e007fe07c1fff 0xf9cf003ff03e0fff

def z955 : W := mkw 0x7a57df7ff8000000 0x3d2befbffc000000 0x0617fffffc000000 0x030bfffffe000000

def z956 : W := mkw 0x7e7fdf7ffa40b304 0xbf3fefbffd205982 0x1fffffffffc0ff01 0x8fffffffffe07f80

def z957 : W := mkw 0x1854445d6248372c 0x8c2a222eb1241b96 0x6296007de04c1f3f 0xb14b003ef0260f9f

def z958 : W := mkw 0x8180208005bf4cca 0x40c0104002dfa665 0xa180000003bf1ccf 0xd0c0000001df8e67

def z959 : W := mkw 0xa7ffbba217ffc8c2 0x53ffddd10bffe461 0xbfffff827fffe0cf 0x5fffffc13ffff067

def z960 : W := mkw 0x0380e29055b30cca 0x01c071482ad98665 0xbfe1e3f07fb31ccf 0xdff0f1f83fd98e67

def z961 : W := mkw 0x8551308002d7c000 0x42a89840016be000 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z962 : W := mkw 0x03a8e23255a20cca 0x01d471192ad10665 0xbee9e3f27f801ccf 0xdf74f1f93fc00e67

def z963 : W := mkw 0x8580208007ffc8c2 0x42c0104003ffe461 0x8100000003ffe0c0 0x4080000001fff060

def z964 : W := mkw 0x027cc23250000000 0x013e611928000000 0x1e7fe3f27c000000 0x0f3ff1f93e000000

def z965 : W := mkw 0xb503bbeb0097daa0 0x5a81ddf5804bed50 0xc681ffff8003fff1 0xe340ffffc001fff8

def z966 : W := mkw 0x0380e2905493044a 0x01c071482a498225 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z967 : W := mkw 0x0c0174146082a50c 0x8600ba0a30415286 0x2c61fc706383fc0e 0x9630fe3831c1fe07

def z968 : W := mkw 0x6a03df14f8002104 0x3501ef8a7c001082 0x2401ff807c03e00e 0x1200ffc03e01f007

def z969 : W := mkw 0x1c571d4daa4cf334 0x8e2b8ea6d526799a 0x40161c0d804ce330 0x200b0e06c0267198

def z970 : W := mkw 0x7a7fdf7ffb681aa0 0x3d3fefbffdb40d50 0x1fffffffffc01f01 0x8fffffffffe00f80

def z971 : W := mkw 0x0000048424112146 0x00000242120890a3 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z972 : W := mkw 0x0228c23250000000 0x0114611928000000 0x1e7fe3fffc000000 0x0f3ff1fffe000000

def z973 : W := mkw 0x5c51745deac2b70c 0xae28ba2ef5615b86 0x3ff1fc7de3c3ff0f 0x9ff8fe3ef1e1ff87

def z974 : W := mkw 0x002860b245b30cca 0x0014305922d98665 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z975 : W := mkw 0xa12eab8001bf4000 0x509755c000dfa000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z976 : W := mkw 0x7a7dd27b53681aa0 0x3d3ee93da9b40d50 0x9fe9e3f27fb01cc1 0xcff4f1f93fd80e60

def z977 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x1fffff8c03ffe301 0x0fffffc601fff180

def z978 : W := mkw 0x207f9b0088000000 0x103fcd8044000000 0x1c7fff839c000000 0x0e3fffc1ce000000

def z979 : W := mkw 0x6e53df5cfa40b304 0xb729efae7d205982 0x0411ff8c7c40e300 0x0208ffc63e207180

def z980 : W := mkw 0x0580208006d3b74e 0x82c010400369dba7 0x2180000003c3ff0f 0x90c0000001e1ff87

def z981 : W := mkw 0x0c51741462c2a50c 0x8628ba0a31615286 0x3ff1fc7063c3fc0f 0x9ff8fe3831e1fe07

def z982 : W := mkw 0x03a8e2b255b74cda 0x01d471592adba66d 0xffe9e3f27fbf1cff 0xfff4f1f93fdf8e7f

def z983 : W := mkw 0x018020800497655e 0x00c01040024bb2af 0xe1800000007fe3ff 0x70c00000003ff1ff

def z984 : W := mkw 0x7a7fdf7ff9280000 0x3d3fefbffc940000 0x1e7ffffffc3c0000 0x0f3ffffffe1e0000

def z985 : W := mkw 0x0a00447e7000370c 0x8500223f38001b86 0x2280007e7c001f0f 0x9140003f3e000f87

def z986 : W := mkw 0x7a2fdf37f92808a0 0x3d17ef9bfc940450 0xc40fff83fc3c00f0 0x6207ffc1fe1e0078

def z987 : W := mkw 0x0128a684adb32156 0x0094534256d990ab 0xffe9e38fffb303ff 0x7ff4f1c7ffd981ff

def z988 : W := mkw 0x102c006b03681aa0 0x0816003581b40d50 0xc38e007f83fc1ff1 0xe1c7003fc1fe0ff8

def z989 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x087fff8003fce000 0x043fffc001fe7000

def z990 : W := mkw 0x0451308002d38000 0x022898400169c000 0x1d79ff8003f3e000 0x0ebcffc001f9f000

def z991 : W := mkw 0x7a7fdf7ff80008a0 0x3d3fefbffc000450 0xde7ffffffc0000f0 0x6f3ffffffe000078

def z992 : W := mkw 0x018020800497655e 0x00c01040024bb2af 0x200000000003e00e 0x100000000001f007

def z993 : W := mkw 0xa52bbb8001b7c000 0x5295ddc000dbe000 0x0c61ff800383e000 0x0630ffc001c1f000

def z994 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x3e71fc7c6383fc0e 0x9f38fe3e31c1fe07

def z995 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0x3d69e3f07fb31c0e 0x9eb4f1f83fd98e07

def z996 : W := mkw 0x7a7fdf7ffa480000 0x3d3fefbffd240000 0x1e7ffffffc4c0000 0x0f3ffffffe260000

def z997 : W := mkw 0x0028002203681aa0 0x0014001101b40d50 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z998 : W := mkw 0x02a8c23250000c88 0x0154611928000644 0x1e69e3f27c001c00 0x8f34f1f93e000e00

def z999 : W := mkw 0x6a2bdf36f9200880 0x3515ef9b7c900440 0x9fe9fff27fb01cc1 0xcff4fff93fd80e60

def z1000 : W := mkw 0x0180208007ff7ffe 0x00c0104003ffbfff 0xe180000003ffffff 0xf0c0000001ffffff

def z1001 : W := mkw 0x0128e29045b3044a 0x0094714822d98225 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z1002 : W := mkw 0xb47f9b6b024cd220 0x5a3fcdb581266910 0x5e7fffff804ce330 0x2f3fffffc0267198

def z1003 : W := mkw 0x4a004414fc002156 0x2500220a7e0010ab 0xe280000ffc0003ff 0x71400007fe0001ff

def z1004 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0xddffff8003ffe3f1 0x6effffc001fff1f8

def z1005 : W := mkw 0x247db20002c28000 0x123ed90001614000 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z1006 : W := mkw 0xb57fbbeb03ffdaa0 0x5abfddf581ffed50 0xdd7fff8f83ffe3f0 0x6ebfffc7c1fff1f8

def z1007 : W := mkw 0x13d4e2d956db166a 0x09ea716cab6d8b35 0x6417e38dfc4f033e 0x320bf1c6fe27819f

def z1008 : W := mkw 0xb57db26b03ea9aa0 0x5abed93581f54d50 0xdffffc7f83fffff1 0xeffffe3fc1fffff8

def z1009 : W := mkw 0x5a00447ff8003304 0xad00223ffc001982 0x0200007ffc000300 0x0100003ffe000180

def z1010 : W := mkw 0xfe7fdf7ffb6cc000 0x7f3fefbffdb66000 0x1f7ffffffffce000 0x0fbffffffffe7000

def z1011 : W := mkw 0xa57fbb0003ea8000 0x52bfdd8001f54000 0x1d7fff8003c3e000 0x0ebfffc001e1f000

def z1012 : W := mkw 0x122cc23350000000 0x09166119a8000000 0x1e6fe3f3fc000000 0x0f37f1f9fe000000

def z1013 : W := mkw 0x00020d04a8002104 0x0001068254001082 0xf79e1f8ffc7fe3ff 0x7bcf0fc7fe3ff1ff

def z1014 : W := mkw 0x127ecf7ffb681aa0 0x093f67bffdb40d50 0xdffffffffffc1ff1 0xeffffffffffe0ff8

def z1015 : W := mkw 0x022acf36f9200880 0x0115679b7c900440 0xdffffffffffc1ff1 0xeffffffffffe0ff8

def z1016 : W := mkw 0x0000401040000000 0x0000200820000000 0x1e69e3f27c000000 0x0f34f1f93e000000

def z1017 : W := mkw 0x000044146000250c 0x0000220a30001286 0x2280007c60001f0f 0x9140003e30000f87

def z1018 : W := mkw 0x7a7fdf7ff9200000 0x3d3fefbffc900000 0x1f7fffffffb00000 0x0fbfffffffd80000

def z1019 : W := mkw 0xb57fbba303ffc000 0x5abfddd181ffe000 0x1d7fff8383ffe000 0x0ebfffc1c1fff000

def z1020 : W := mkw 0x0580208007f7ffde 0x82c0104003fbffef 0xe180000003ffffff 0xf0c0000001ffffff

def z1021 : W := mkw 0xb7ffbba317ffc8e2 0x5bffddd18bffe471 0xdd7fff839fffe0f0 0x6ebfffc1cffff078

def z1022 : W := mkw 0x7e7fdf7ffa408000 0x3f3fefbffd204000 0x1e7ffffffc40e000 0x0f3ffffffe207000

def z1023 : W := mkw 0x0451304802c2b70c 0x8228982401615b86 0x3ff1fc7c03c3ff0f 0x9ff8fe3e01e1ff87

def z1024 : W := mkw 0xfe7fdf7ff804c000 0x7f3fefbffc026000 0x1e7ffffffc00e000 0x0f3ffffffe007000

def z1025 : W := mkw 0xa5ffbb8007ffc44a 0x52ffddc003ffe225 0x3d7fff8003ffe00e 0x1ebfffc001fff007

def z1026 : W := mkw 0x05d1308007f38cca 0x02e8984003f9c665 0xbdf1fc0003f3fccf 0xdef8fe0001f9fe67

def z1027 : W := mkw 0x0180208007f31eca 0x00c0104003f98f65 0xa180000003f31fcf 0xd0c0000001f98fe7

def z1028 : W := mkw 0x107c006b02401200 0x083e003581200900 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1029 : W := mkw 0x7a7fdb7bdb681aa0 0x3d3fedbdedb40d50 0xdbffe3ff9ffc1ff1 0xedfff1ffcffe0ff8

def z1030 : W := mkw 0x0100208005b30042 0x0080104002d98021 0xa180000003b300cf 0x50c0000001d98067

def z1031 : W := mkw 0x7a7fdf7ffb683fac 0xbd3fefbffdb41fd6 0xfffffffffffc1fff 0xfffffffffffe0fff

def z1032 : W := mkw 0x7e7df27b53ea9ea8 0xbf3ef93da9f54f54 0x0861e07003801c00 0x8430f03801c00e00

def z1033 : W := mkw 0x247f9b0002408000 0x123fcd8001204000 0x1c7fff800040e000 0x0e3fffc000207000

def z1034 : W := mkw 0x000020800493044a 0x0000104002498225 0xa180000003b31ccf 0xd0c0000001d98e67

def z1035 : W := mkw 0x0800445c6000370c 0x8400222e30001b86 0xe280007fe0001fff 0xf140003ff0000fff

def z1036 : W := mkw 0x0228e23251a20c88 0x0114711928d10644 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z1037 : W := mkw 0x1800447fec003ffe 0x8c00223ff6001fff 0xe280007ffc001fff 0xf140003ffe000fff

def z1038 : W := mkw 0xa507bb80009fc000 0x5283ddc0004fe000 0x0407ff80000fe000 0x0203ffc00007f000

def z1039 : W := mkw 0x247fbb0003ea8000 0x123fdd8001f54000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1040 : W := mkw 0xa5d7398007ffccca 0x52eb9cc003ffe665 0xa1961c0003fffccf 0xd0cb0e0001fffe67

def z1041 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0xc9f6007d83fc1ff1 0xe4fb003ec1fe0ff8

def z1042 : W := mkw 0x1800447f6000370c 0x8c00223fb0001b86 0x2280007fe0001f0f 0x9140003ff0000f87

def z1043 : W := mkw 0x147d306b03ea9aa0 0x0a3e983581f54d50 0x1d71fc7003c3fc00 0x8eb8fe3801e1fe00

def z1044 : W := mkw 0x722f9b2398000000 0x3917cd91cc000000 0x040fff839c000000 0x0207ffc1ce000000

def z1045 : W := mkw 0x6a7fdf5cf8000000 0x353fefae7c000000 0x1e7ffffc7c000000 0x0f3ffffe3e000000

def z1046 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xaae9e3f27fb01ccf 0xd574f1f93fd80e67

def z1047 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x0c77ff8003cfe000 0x063bffc001e7f000

def z1048 : W := mkw 0x7a7fdf7ffb681aa0 0x3d3fefbffdb40d50 0xde7ffffffc7c03f0 0x6f3ffffffe3e01f8

def z1049 : W := mkw 0x7a7dd67f70000000 0x3d3eeb3fb8000000 0x1e79fffe7c000000 0x0f3cffff3e000000

def z1050 : W := mkw 0xa57fbbc803ffdaa0 0x52bfdde401ffed50 0xdffffffc03fffff1 0xeffffffe01fffff8

def z1051 : W := mkw 0x7a7fdf7ff8001200 0x3d3fefbffc000900 0x1efffffffc001f01 0x8f7ffffffe000f80

def z1052 : W := mkw 0xa503bb8003ffdaa0 0x5281ddc001ffed50 0xc581ff8003fffff1 0xe2c0ffc001fffff8

def z1053 : W := mkw 0xa57fbb0003eec000 0x52bfdd8001f76000 0x197ffc0003fce000 0x0cbffe0001fe7000

def z1054 : W := mkw 0x187c447f63683fac 0x8c3e223fb1b41fd6 0x2ae0007c63801f0f 0x9570003e31c00f87

def z1055 : W := mkw 0x0af8447e77603fce 0x857c223f3bb01fe7 0xbbf8007e7ff01fcf 0xddfc003f3ff80fe7

def z1056 : W := mkw 0xa57fbb808fffc052 0x52bfddc047ffe029 0xffffff83ffffe0ff 0x7fffffc1fffff07f

def z1057 : W := mkw 0x7a7fdf7ffa401200 0x3d3fefbffd200900 0x1e7fffffff801c00 0x8f3fffffffc00e00

def z1058 : W := mkw 0x78571d4daa4c7334 0x3c2b8ea6d526399a 0x40161c0d804ce330 0x200b0e06c0267198

def z1059 : W := mkw 0x722cc23350000000 0x39166119a8000000 0x1e69e3f27c000000 0x0f34f1f93e000000

def z1060 : W := mkw 0xb57fbbeb03ffdaa0 0x5abfddf581ffed50 0x1f7fffff83fffc00 0x8fbfffffc1fffe00

def z1061 : W := mkw 0x0180208005b32dde 0x00c0104002d996ef 0xe180000003b31fff 0xf0c0000001d98fff

def z1062 : W := mkw 0x0c51705842c29608 0x8628b82c21614b04 0x3ff1fc7063c3fc0f 0x9ff8fe3831e1fe07

def z1063 : W := mkw 0x0000000000000000 0x0000000000000000 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1064 : W := mkw 0x1280447ffc003ffe 0x0940223ffe001fff 0xe280007ffc001fff 0xf140003ffe000fff

def z1065 : W := mkw 0xb57db26b03ea9aa0 0x5abed93581f54d50 0x1ff1fc7c03c3ff01 0x8ff8fe3e01e1ff80

def z1066 : W := mkw 0x0a01d61470000000 0x0500eb0a38000000 0x0401ff807c000000 0x0200ffc03e000000

def z1067 : W := mkw 0x0800445ce800371c 0x8400222e74001b8e 0x6280007de0001f3f 0xb140003ef0000f9f

def z1068 : W := mkw 0x7a03df37f8000000 0x3d01ef9bfc000000 0x0401ff83fc000000 0x0200ffc1fe000000

def z1069 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x9ffffffffc3000c1 0x4ffffffffe180060

def z1070 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0xfff1fc7c63ffffff 0xfff8fe3e31ffffff

def z1071 : W := mkw 0x0851545c62403304 0x0428aa2e31201982 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z1072 : W := mkw 0xac571d4caa4cf314 0xd62b8ea65526798a 0x40161c0d804ce330 0x200b0e06c0267198

def z1073 : W := mkw 0x022acb32d8000000 0x011565996c000000 0x1e6fe3f3fc000000 0x0f37f1f9fe000000

def z1074 : W := mkw 0x028249b254154cca 0x014124d92a0aa665 0xb79e1ff27c7ffccf 0xdbcf0ff93e3ffe67

def z1075 : W := mkw 0x1054006b03681aa0 0x082a003581b40d50 0xc396007f83fc1ff1 0xe1cb003fc1fe0ff8

def z1076 : W := mkw 0x01fc208007fb0cca 0x00fe104003fd8665 0xb9fe000003ff1ccf 0xdcff000001ff8e67

def z1077 : W := mkw 0x107d106b03681aa0 0x083e883581b40d50 0xdffffc7f83fc1ff1 0xeffffe3fc1fe0ff8

def z1078 : W := mkw 0x0401300000828000 0x0200980000414000 0x1d61fc000383e000 0x0eb0fe0001c1f000

def z1079 : W := mkw 0x0200c21050000000 0x0100610828000000 0x1e61e3f07c000000 0x0f30f1f83e000000

def z1080 : W := mkw 0x0228822210000000 0x0114411108000000 0x1c69e3821c000000 0x0e34f1c10e000000

def z1081 : W := mkw 0x727f9b239b6808a0 0x393fcd91cdb40450 0xdd7fff839ffc00f0 0x6ebfffc1cffe0078

def z1082 : W := mkw 0x222bdb3250000000 0x1115ed9928000000 0x1e69fff27c000000 0x0f34fff93e000000

def z1083 : W := mkw 0xb57fbbeb07ffdae2 0x5abfddf583ffed71 0xffffffffffffffff 0xffffffffffffffff

def z1084 : W := mkw 0x7a7f9f6fb8000000 0x3d3fcfb7dc000000 0x1c7fff8f9c000000 0x0e3fffc7ce000000

def z1085 : W := mkw 0x7a7fdf7ff8002104 0x3d3fefbffc001082 0x3e7ffffffc03e00e 0x1f3ffffffe01f007

def z1086 : W := mkw 0xb57fbbeb03ffdaa0 0x5abfddf581ffed50 0xdd7ffff383fffcf0 0xeebffff9c1fffe78

def z1087 : W := mkw 0x01a820a205b30cca 0x00d4105102d98665 0xa188000203b31ccf 0xd0c4000101d98e67

def z1088 : W := mkw 0x0850445c6240370c 0x8428222e31201b86 0x2ae0007c63801f0f 0x9570003e31c00f87

def z1089 : W := mkw 0x0451300002c28000 0x0228980001614000 0x3ff1fc0063c3e00f 0x1ff8fe0031e1f007

def z1090 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x7ff7fc7de3cfff3f 0xbffbfe3ef1e7ff9f

def z1091 : W := mkw 0x047d300003ea8000 0x023e980001f54000 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z1092 : W := mkw 0x0e79d67e7240b304 0x873ceb3f39205982 0x1e79fffe7c40e300 0x0f3cffff3e207180

def z1093 : W := mkw 0xb57fbbeb8fffdaf2 0x5abfddf5c7ffed79 0xdfffffff9ffffff1 0xefffffffcffffff8

def z1094 : W := mkw 0x0180208005b308c2 0x00c0104002d98461 0x8100000003b300c0 0x4080000001d98060

def z1095 : W := mkw 0x0551308003f38000 0x02a8984001f9c000 0x1d71fc0003f3e000 0x0eb8fe0001f9f000

def z1096 : W := mkw 0x040339800097c000 0x02019cc0004be000 0x0401ff800003e000 0x0200ffc00001f000

def z1097 : W := mkw 0xa57fbb8003ffdaa0 0x52bfddc001ffed50 0xdfffff8f83fffff1 0xefffffc7c1fffff8

def z1098 : W := mkw 0x5a28c67ff9201aa0 0x2d14633ffc900d50 0xdfe9e3ffffb01ff1 0xeff4f1ffffd80ff8

def z1099 : W := mkw 0x787f9f4da8000000 0x3c3fcfa6d4000000 0x1e7fff8ffc000000 0x0f3fffc7fe000000

def z1100 : W := mkw 0x7a2ecf7ff800370c 0xbd1767bffc001b86 0x228e03fffc001f0f 0x914701fffe000f87

def z1101 : W := mkw 0x7a7fdf7ffa401200 0x3d3fefbffd200900 0xdffffffffffc1ff1 0xeffffffffffe0ff8

def z1102 : W := mkw 0x207f9b0000000000 0x103fcd8000000000 0x1e7fff827c000000 0x0f3fffc13e000000

def z1103 : W := mkw 0x307f9f6fab681aa0 0x183fcfb7d5b40d50 0xdffffffffffc1ff1 0xeffffffffffe0ff8

def z1104 : W := mkw 0x0501b28000938000 0x0280d9400049c000 0x0401ff800003e000 0x0200ffc00001f000

def z1105 : W := mkw 0x6e03df14f800a104 0xb701ef8a7c005082 0x0401ff807c00e000 0x0200ffc03e007000

def z1106 : W := mkw 0xa557bb8003ffc000 0x52abddc001ffe000 0x0517ff8003ffe000 0x028bffc001fff000

def z1107 : W := mkw 0xa57fbba203ffc000 0x52bfddd101ffe000 0x1f7ffff203ffe000 0x0fbffff901fff000

def z1108 : W := mkw 0x852aab8003ffc000 0x429555c001ffe000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1109 : W := mkw 0xa3aa8ba2153548c2 0x51d545d10a9aa461 0x800803821c3000c0 0x400401c10e180060

def z1110 : W := mkw 0x8500208007ffe156 0x4280104003fff0ab 0x2100000003ffe00e 0x1080000001fff007

def z1111 : W := mkw 0x7a2ecf7ff8000000 0x3d1767bffc000000 0x1e6fe3fffc000000 0x0f37f1fffe000000

def z1112 : W := mkw 0xa57fbb0003eec000 0x52bfdd8001f76000 0x1d77fc0003cfe000 0x0ebbfe0001e7f000

def z1113 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x2de1fc7063c3ff0f 0x96f0fe3831e1ff87

def z1114 : W := mkw 0x227fdb3253680880 0x113fed9929b40440 0x9ffffff27ffc1cc1 0xcffffff93ffe0e60

def z1115 : W := mkw 0x0102ab8000974000 0x008155c0004ba000 0x0401ff800003e000 0x0200ffc00001f000

def z1116 : W := mkw 0x8500208007ffc052 0x4280104003ffe029 0xc100000003ffe0f0 0x6080000001fff078

def z1117 : W := mkw 0x0a80445c7400374e 0x8540222e3a001ba7 0x2280007c7c001f0f 0x9140003e3e000f87

def z1118 : W := mkw 0x0451300000828000 0x0228980000414000 0x1c71fc000003e000 0x0e38fe000001f000

def z1119 : W := mkw 0x7a7fdf7ffb6c7bb4 0x3d3fefbffdb63dda 0xdffffffffffcfff1 0xeffffffffffe7ff8

def z1120 : W := mkw 0x0128a28001b30000 0x0094514000d98000 0x1d79ff8003f3e000 0x0ebcffc001f9f000

def z1121 : W := mkw 0xa17f9b80013d4000 0x50bfcdc0009ea000 0x1d7fff80007fe000 0x0ebfffc0003ff000

def z1122 : W := mkw 0xa57fbbc803ffc000 0x52bfdde401ffe000 0x1f7ffffc03ffe000 0x0fbffffe01fff000

def z1123 : W := mkw 0xa551b20002c28000 0x52a8d90001614000 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z1124 : W := mkw 0x02a8c23255200cca 0x015461192a900665 0xbfe9e3f27fb01ccf 0xdff4f1f93fd80e67

def z1125 : W := mkw 0x7a7fdf7ffb681aa0 0x3d3fefbffdb40d50 0x9fffffffffb01cc1 0xcfffffffffd80e60

def z1126 : W := mkw 0xf77fbba39bffc8a0 0x7bbfddd1cdffe450 0xdd7fff839fffe0f0 0x6ebfffc1cffff078

def z1127 : W := mkw 0xa52fbb8001bfc000 0x5297ddc000dfe000 0x0401ff800003e000 0x0200ffc00001f000

def z1128 : W := mkw 0x0279d23250000000 0x013ce91928000000 0x1e79fff27c000000 0x0f3cfff93e000000

def z1129 : W := mkw 0xa5ffbb8007ffdeea 0x52ffddc003ffef75 0xfdffff8003ffffff 0xfeffffc001ffffff

def z1130 : W := mkw 0x0c00645c62c2b70c 0x8600322e31615b86 0x2280007c63801f0f 0x9140003e31c00f87

def z1131 : W := mkw 0x0580208005b3adce 0x82c0104002d9d6e7 0xa180000003b3fccf 0xd0c0000001d9fe67

def z1132 : W := mkw 0x327fdb7b50000000 0x193fedbda8000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1133 : W := mkw 0x287fdf5ce8000000 0x143fefae74000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1134 : W := mkw 0x0401300002c28000 0x0200980001614000 0x0501fc0003c3e000 0x0280fe0001e1f000

def z1135 : W := mkw 0x0180208005b31eea 0x00c0104002d98f75 0xe180000003b31fff 0xf0c0000001d98fff

def z1136 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x29f1fc7c03c3ff0f 0x94f8fe3e01e1ff87

def z1137 : W := mkw 0xb57fbbc903ffc000 0x5abfdde481ffe000 0x1d7fff8d83ffe000 0x0ebfffc6c1fff000

def z1138 : W := mkw 0xa47f9b80025dc000 0x523fcdc0012ee000 0x1d7fff80007fe000 0x0ebfffc0003ff000

def z1139 : W := mkw 0x045339808ed7c052 0x02299cc0476be029 0xdd7fff839fffe0f0 0x6ebfffc1cffff078

def z1140 : W := mkw 0x727f9b6b98000000 0x393fcdb5cc000000 0x1e7fffff9c000000 0x0f3fffffce000000

def z1141 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xbfffe3f27fff1ccf 0xdffff1f93fff8e67

def z1142 : W := mkw 0x20039b8000154000 0x1001cdc0000aa000 0x151fff80007fe000 0x0a8fffc0003ff000

def z1143 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xbfffe3ffffb31ccf 0xdffff1ffffd98e67

def z1144 : W := mkw 0x000064146082250c 0x0000320a30411286 0x3fe1fc706383fc0f 0x9ff0fe3831c1fe07

def z1145 : W := mkw 0x7a7fdb7bdb681aa0 0x3d3fedbdedb40d50 0xc86fe3f39fbc1cf0 0xe437f1f9cfde0e78

def z1146 : W := mkw 0x6a2bdf14f8000000 0x3515ef8a7c000000 0x1c69ff807c000000 0x0e34ffc03e000000

def z1147 : W := mkw 0x0180208005b33fce 0x80c0104002d99fe7 0xa180000003b31fcf 0xd0c0000001d98fe7

def z1148 : W := mkw 0x0451300002c28000 0x0228980001614000 0x1ff1fc7003c3fc01 0x8ff8fe3801e1fe00

def z1149 : W := mkw 0xa57fbb8003ffdaa0 0x52bfddc001ffed50 0x1d7fff8003fffc00 0x8ebfffc001fffe00

def z1150 : W := mkw 0xa503bb8001bfc000 0x5281ddc000dfe000 0x0401ff80003fe000 0x0200ffc0001ff000

def z1151 : W := mkw 0x7a7fdf7ff9200880 0x3d3fefbffc900440 0xdffffffffffc1ff1 0xeffffffffffe0ff8

def z1152 : W := mkw 0xb457394902ced220 0x5a2b9ca481676910 0x5ff7fc7d83cfff31 0xaffbfe3ec1e7ff98

def z1153 : W := mkw 0x1054004902481220 0x082a002481240910 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1154 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x1c7ffff07c000000 0x0e3ffff83e000000

def z1155 : W := mkw 0x04022d04aac2b70c 0x8201168255615b86 0x379e1f8fffc3ff0f 0x9bcf0fc7ffe1ff87

def z1156 : W := mkw 0xa57f9b80037dc000 0x52bfcdc001bee000 0x1c7fff80007ce000 0x0e3fffc0003e7000

def z1157 : W := mkw 0x11fc20eb07fb1eea 0x08fe107583fd8f75 0xa9e0007003b31ccf 0xd4f0003801d98e67

def z1158 : W := mkw 0x1c51745d62c2b72c 0x8e28ba2eb1615b96 0x7ff1fc7de3c3ff3f 0xbff8fe3ef1e1ff9f

def z1159 : W := mkw 0x7a7fdf7ff8001608 0xbd3fefbffc000b04 0x1e7ffffffc001c00 0x8f3ffffffe000e00

def z1160 : W := mkw 0x7a7fdb7bd8000000 0x3d3fedbdec000000 0x1e6fe3f3fc000000 0x0f37f1f9fe000000

def z1161 : W := mkw 0xa783bb801497c042 0x53c1ddc00a4be021 0x0401ff801c03e000 0x0200ffc00e01f000

def z1162 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xbff9e3fe7ff31fcf 0xdffcf1ff3ff98fe7

def z1163 : W := mkw 0x0800445c6000370c 0x8400222e30001b86 0x2000007060001c0e 0x9000003830000e07

def z1164 : W := mkw 0xa5ffbb8007ffccca 0x52ffddc003ffe665 0xbfffff827ffffccf 0xdfffffc13ffffe67

def z1165 : W := mkw 0x7a7fdf7ffb6808a0 0x3d3fefbffdb40450 0xdf7ffffffffc00f0 0x6fbffffffffe0078

def z1166 : W := mkw 0x7a2fdf37f8000000 0x3d17ef9bfc000000 0x0401ff807c000000 0x0200ffc03e000000

def z1167 : W := mkw 0x0800445ce800370c 0x8400222e74001b86 0x2280007ffc001f0f 0x9140003ffe000f87

def z1168 : W := mkw 0x0451300002c28000 0x0228980001614000 0x0411fc000043e000 0x0208fe000021f000

def z1169 : W := mkw 0x122cc233512808a0 0x09166119a8940450 0xde6fe3f3fc3c00f0 0x6f37f1f9fe1e0078

def z1170 : W := mkw 0x7a7fdf7ff8046114 0x3d3fefbffc02308a 0x7ffffffffc4fe33f 0x3ffffffffe27f19f

def z1171 : W := mkw 0x0551b28002d38000 0x02a8d9400169c000 0x1d71ff8003c3e000 0x0eb8ffc001e1f000

def z1172 : W := mkw 0xad03ff94ec97e55e 0xd681ffca764bf2af 0x2401ff807c03e00e 0x1200ffc03e01f007

def z1173 : W := mkw 0x6a03df14f8000000 0x3501ef8a7c000000 0xd79fff8ffc7c03f1 0x6bcfffc7fe3e01f8

def z1174 : W := mkw 0x1800447f60003fac 0x8c00223fb0001fd6 0x2280007c60001f0f 0x9140003e30000f87

def z1175 : W := mkw 0x2453bb0002c28000 0x1229dd8001614000 0x1d71ff8003c3e000 0x0eb8ffc001e1f000

def z1176 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x3ffffffffc03000f 0x1ffffffffe018007

def z1177 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x0c6ffff3fc000000 0x0637fff9fe000000

def z1178 : W := mkw 0x6e03ff94fc97e55e 0xb701ffca7e4bf2af 0x2401ff807c03e00e 0x1200ffc03e01f007

def z1179 : W := mkw 0x2203db1050000000 0x1101ed8828000000 0x0401ff807c000000 0x0200ffc03e000000

def z1180 : W := mkw 0xa7ffbba217ffc8c2 0x53ffddd10bffe461 0x9ffffff21ffffcc1 0xcffffff90ffffe60

def z1181 : W := mkw 0x13ace2b355b30cca 0x09d67159aad98665 0xbfefe3f3ffb31ccf 0xdff7f1f9ffd98e67

def z1182 : W := mkw 0xac55745c62cab70c 0xd62aba2e31655b86 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z1183 : W := mkw 0x307f9beb00154000 0x183fcdf5800aa000 0xdfffffff807fe3f1 0x6fffffffc03ff1f8

def z1184 : W := mkw 0xa455300002ca8000 0x522a980001654000 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z1185 : W := mkw 0x6a03df14f8000000 0x3501ef8a7c000000 0x141fff807c000000 0x0a0fffc03e000000

def z1186 : W := mkw 0xb57fbbc903ffd220 0x5abfdde481ffe910 0x5ffffffd83ffff31 0xaffffffec1ffff98

def z1187 : W := mkw 0xa57fbb8007ffc042 0x52bfddc003ffe021 0x9d7fff821fffe0c0 0x4ebfffc10ffff060

def z1188 : W := mkw 0xa47f9b00024cc000 0x523fcd8001266000 0x0877fc00004ce000 0x043bfe0000267000

def z1189 : W := mkw 0x0800445c6400374e 0x8400222e32001ba7 0xa280007e7c001fcf 0xd140003f3e000fe7

def z1190 : W := mkw 0x0400641462c2b70c 0x8200320a31615b86 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z1191 : W := mkw 0x722e8b2398000000 0x39174591cc000000 0x1c6fe3839c000000 0x0e37f1c1ce000000

def z1192 : W := mkw 0x0180208007fb0cca 0x00c0104003fd8665 0xa180000003ff1ccf 0xd0c0000001ff8e67

def z1193 : W := mkw 0xb57fbbeb03ffdaa0 0x5abfddf581ffed50 0x9ffffff203fffcc1 0xcffffff901fffe60

def z1194 : W := mkw 0x5800445de800370c 0xac00222ef4001b86 0x2280007de0001f0f 0x9140003ef0000f87

def z1195 : W := mkw 0x7a7fdf7ff8003fac 0xbd3fefbffc001fd6 0xfefffffffc001fff 0xff7ffffffe000fff

def z1196 : W := mkw 0x20039f04a8000000 0x1001cf8254000000 0x161fff8ffc000000 0x0b0fffc7fe000000

def z1197 : W := mkw 0xa557bb8002dfc000 0x52abddc0016fe000 0x0401ff800003e000 0x0200ffc00001f000

def z1198 : W := mkw 0x7a7fdf7ff9200880 0x3d3fefbffc900440 0x9e7ffffffc3000c0 0x4f3ffffffe180060

def z1199 : W := mkw 0x7a2fdb33d8000000 0x3d17ed99ec000000 0x000fe3839c000000 0x0007f1c1ce000000

def z1200 : W := mkw 0x207f9b0000044000 0x103fcd8000022000 0x1c7fff80004ce000 0x0e3fffc000267000

def z1201 : W := mkw 0x08024ddcec15775e 0x840126ee760abbaf 0xe28e03fffc3c1fff 0xf14701fffe1e0fff

def z1202 : W := mkw 0xa553bb8002d7c000 0x52a9ddc0016be000 0x0c61ff800383e000 0x0630ffc001c1f000

def z1203 : W := mkw 0x0451705842c29608 0x0228b82c21614b04 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z1204 : W := mkw 0x7a7fdf7ff8000408 0x3d3fefbffc000204 0x3efffffffc001c0f 0x9f7ffffffe000e07

def z1205 : W := mkw 0x7a7fdf7ff8046114 0x3d3fefbffc02308a 0xdffffffffc7ce3f1 0x6ffffffffe3e71f8

def z1206 : W := mkw 0x7e7fdf7ffa48b324 0xbf3fefbffd245992 0x5e7ffffffc4ce330 0x2f3ffffffe267198

def z1207 : W := mkw 0x0228c2b2553108c2 0x011461592a988461 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z1208 : W := mkw 0x722ecf37f8000000 0x3917679bfc000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1209 : W := mkw 0x13ace2b355bb0cea 0x09d67159aadd8675 0xffffe3ffffff1fff 0xfffff1ffffff8fff

def z1210 : W := mkw 0x0580208007f38cca 0x02c0104003f9c665 0xa180000003f3fccf 0xd0c0000001f9fe67

def z1211 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xffefe3f3ffbf1cff 0xfff7f1f9ffdf8e7f

def z1212 : W := mkw 0x227dd23250000000 0x113ee91928000000 0x1e69e3f27c000000 0x0f34f1f93e000000

def z1213 : W := mkw 0x0228c23250000000 0x0114611928000000 0x1fe9e3f27f801c01 0x8ff4f1f93fc00e00

def z1214 : W := mkw 0x0800445c6000250c 0x8400222e30001286 0x2200007c6000000e 0x1100003e30000007

def z1215 : W := mkw 0x6a03df14f8000000 0x3501ef8a7c000000 0x040fff83fc000000 0x0207ffc1fe000000

def z1216 : W := mkw 0xa57fbb808bffc000 0x52bfddc045ffe000 0x1d7fff839fffe000 0x0ebfffc1cffff000

def z1217 : W := mkw 0x0800445c6000370c 0x8400222e30001b86 0x3be0007c63801f0f 0x9df0003e31c00f87

def z1218 : W := mkw 0x0451300002c28000 0x0228980001614000 0x1ff1fc0c03c3e301 0x0ff8fe0601e1f180

def z1219 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0xcaee007f83bc1ff1 0xe577003fc1de0ff8

def z1220 : W := mkw 0x7e7fdf7ff800a104 0xbf3fefbffc005082 0x1e7ffffffc00e000 0x0f3ffffffe007000

def z1221 : W := mkw 0x13a8e2b355b30cea 0x09d47159aad98675 0xffe9e3f3ffb31cff 0xfff4f1f9ffd98e7f

def z1222 : W := mkw 0x7a7fdf7ff8002104 0x3d3fefbffc001082 0x3efffffffc00030f 0x1f7ffffffe000187

def z1223 : W := mkw 0x7a7fdf7ff92808a0 0x3d3fefbffc940450 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1224 : W := mkw 0xa457398002dfc000 0x522b9cc0016fe000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1225 : W := mkw 0x0200c21050000000 0x0100610828000000 0x1609e3827c000000 0x0b04f1c13e000000

def z1226 : W := mkw 0x0800445c6400375e 0x8400222e32001baf 0xe280007c60001fff 0xf140003e30000fff

def z1227 : W := mkw 0x727ecb7bdb681aa0 0x393f65bdedb40d50 0xdfffe3fffffc1ff1 0xeffff1fffffe0ff8

def z1228 : W := mkw 0x7a7fdf7ff8001220 0x3d3fefbffc000910 0x5e7ffffffc000330 0x2f3ffffffe000198

def z1229 : W := mkw 0x0451701042c2b70c 0x8228b80821615b86 0x3ff1fc7063c3ff0f 0x9ff8fe3831e1ff87

def z1230 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0xdefffffffc0003f1 0x6f7ffffffe0001f8

def z1231 : W := mkw 0x0002298000974000 0x000114c0004ba000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1232 : W := mkw 0x0200c23250000000 0x0100611928000000 0x0601e3f27c000000 0x0300f1f93e000000

def z1233 : W := mkw 0x0050004803681aa0 0x0028002401b40d50 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1234 : W := mkw 0x0800445cec00375e 0x8400222e76001baf 0x2280007c7c001f0f 0x9140003e3e000f87

def z1235 : W := mkw 0xa52bbba201b7c880 0x5295ddd100dbe440 0x9fe9fff203b3fcc1 0xcff4fff901d9fe60

def z1236 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xffe9e3f27fff1fff 0xfff4f1f93fff8fff

def z1237 : W := mkw 0x022acb3250000000 0x0115659928000000 0x1e7ffff27c000000 0x0f3ffff93e000000

def z1238 : W := mkw 0x0800445c6000370c 0x8400222e30001b86 0x2000000c6000030e 0x1000000630000187

def z1239 : W := mkw 0x0c0174146082a50c 0x8600ba0a30415286 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z1240 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xffe9e3ffffb31fff 0xfff4f1ffffd98fff

def z1241 : W := mkw 0x080044146000250c 0x8400220a30001286 0x2280007060001c0f 0x9140003830000e07

def z1242 : W := mkw 0xa503bb8002d7c000 0x5281ddc0016be000 0x0501ff8003c3e000 0x0280ffc001e1f000

def z1243 : W := mkw 0x5a00447ff8003fac 0xad00223ffc001fd6 0xe280007ffc001fff 0xf140003ffe000fff

def z1244 : W := mkw 0x787d106b03681aa0 0x3c3e883581b40d50 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1245 : W := mkw 0xa3ae8ba29d3d48d2 0x51d745d14e9ea469 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z1246 : W := mkw 0x0228c23250000000 0x0114611928000000 0x9fe9e3f27c3000c1 0x4ff4f1f93e180060

def z1247 : W := mkw 0xfa7fdf7ff80c4000 0x7d3fefbffc062000 0x1e7ffffffc0c0000 0x0f3ffffffe060000

def z1248 : W := mkw 0x4a004414f800250c 0xa500220a7c001286 0x200000007c00000e 0x100000003e000007

def z1249 : W := mkw 0x5a7c447ffa40370c 0xad3e223ffd201b86 0x3bfe007fffc01f0f 0x9dff003fffe00f87

def z1250 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0x3e69e3f27f831c0e 0x9f34f1f93fc18e07

def z1251 : W := mkw 0x307f9beb037d5aa0 0x183fcdf581bead50 0xdfffffff83fffff1 0xefffffffc1fffff8

def z1252 : W := mkw 0x207f9b8000154000 0x103fcdc0000aa000 0x1c7fff800003e000 0x0e3fffc00001f000

def z1253 : W := mkw 0x157db2eb03fb9aa0 0x0abed97581fdcd50 0xdfffffff83fffff1 0xefffffffc1fffff8

def z1254 : W := mkw 0x207f9f04a8000000 0x103fcf8254000000 0x1c7fff807c000000 0x0e3fffc03e000000

def z1255 : W := mkw 0xa7ffbba217ffccca 0x53ffddd10bffe665 0xbdffff821ffffccf 0xdeffffc10ffffe67

def z1256 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x0c6fff8003bfe000 0x0637ffc001dff000

def z1257 : W := mkw 0x5a79d67ff8000000 0x2d3ceb3ffc000000 0x1e79fffffc000000 0x0f3cfffffe000000

def z1258 : W := mkw 0x855130c803ffdaa0 0x42a8986401ffed50 0xdff1fc7c03fffff1 0xeff8fe3e01fffff8

def z1259 : W := mkw 0x7a7fdf7ff800250c 0xbd3fefbffc001286 0x3e7ffffffc00000e 0x1f3ffffffe000007

def z1260 : W := mkw 0x0228c23250000000 0x0114611928000000 0xdfffe3fffc7c03f1 0x6ffff1fffe3e01f8

def z1261 : W := mkw 0x047f398003ffc000 0x023f9cc001ffe000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1262 : W := mkw 0x0851545c60000000 0x0428aa2e30000000 0x1e79fffe7c000000 0x0f3cffff3e000000

def z1263 : W := mkw 0x0050645c62c2370c 0x0028322e31611b86 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z1264 : W := mkw 0xa557bb800097c000 0x52abddc0004be000 0x0417ff800003e000 0x020bffc00001f000

def z1265 : W := mkw 0x5228c233d8000000 0x29146119ec000000 0x1e69e3f3fc000000 0x0f34f1f9fe000000

def z1266 : W := mkw 0x6c531d4caa40b304 0xb6298ea655205982 0x00101c0c0040e300 0x00080e0600207180

def z1267 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x1f7fff827fffe000 0x0fbfffc13ffff000

def z1268 : W := mkw 0xa503bb800097c000 0x5281ddc0004be000 0x0417ff80004fe000 0x020bffc00027f000

def z1269 : W := mkw 0x0451100002408000 0x0228880001204000 0x1c71fc000040e000 0x0e38fe0000207000

def z1270 : W := mkw 0x7a7dd27b53681aa0 0x3d3ee93da9b40d50 0xdfffe3fffffc1ff1 0xeffff1fffffe0ff8

def z1271 : W := mkw 0x08004414ec00255e 0x8400220a760012af 0x200000007c00000e 0x100000003e000007

def z1272 : W := mkw 0x6a53df5cf8000000 0x3529efae7c000000 0x0c61fff07c000000 0x0630fff83e000000

def z1273 : W := mkw 0x1c55745d62c2b70c 0x8e2aba2eb1615b86 0x3ff7fc7de3c3ff0f 0x9ffbfe3ef1e1ff87

def z1274 : W := mkw 0x0800445c6240370c 0x8400222e31201b86 0x2380007c63c01f0f 0x91c0003e31e00f87

def z1275 : W := mkw 0x727c826b13681aa0 0x393e413589b40d50 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1276 : W := mkw 0x0400208006d3b74e 0x820010400369dba7 0xa180000003f3ffcf 0xd0c0000001f9ffe7

def z1277 : W := mkw 0x7a7fdf7ffb681aa0 0x3d3fefbffdb40d50 0xdeffffffff801ff1 0xef7fffffffc00ff8

def z1278 : W := mkw 0x95fc20eb07ffdeea 0x4afe107583ffef75 0xfbfe007f83ffffff 0xfdff003fc1ffffff

def z1279 : W := mkw 0xe703bb809897c000 0x7381ddc04c4be000 0x0401ff801c03e000 0x0200ffc00e01f000

def z1280 : W := mkw 0x0c01741462c2b70c 0x8600ba0a31615b86 0x3fe1fc7063c3ff0f 0x9ff0fe3831e1ff87

def z1281 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0xc87e007f83fc1ff0 0xe43f003fc1fe0ff8

def z1282 : W := mkw 0x13ae8ba39d3d48f2 0x09d745d1ce9ea479 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z1283 : W := mkw 0x73ae8ba39d3548d2 0x39d745d1ce9aa469 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z1284 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0xfffe007fe3ff1fff 0xffff003ff1ff8fff

def z1285 : W := mkw 0x1c7d106b03689aa0 0x8e3e883581b44d50 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1286 : W := mkw 0x307d926b03681aa0 0x183ec93581b40d50 0xdbffe07f83fc1ff1 0xedfff03fc1fe0ff8

def z1287 : W := mkw 0xa557bb8002dfc000 0x52abddc0016fe000 0x1d77ff8003cfe000 0x0ebbffc001e7f000

def z1288 : W := mkw 0x4a00445cf800370c 0xa500222e7c001b86 0x2280007c7c001f0f 0x9140003e3e000f87

def z1289 : W := mkw 0x0800445c6000370c 0x8400222e30001b86 0x0000007c00001f00 0x8000003e00000f80

def z1290 : W := mkw 0xb17c826b03681aa0 0x58be413581b40d50 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1291 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x3ffffc7c63ffff0f 0x9ffffe3e31ffff87

def z1292 : W := mkw 0x040020800497e55e 0x82001040024bf2af 0xe1800000007fe3ff 0x70c00000003ff1ff

def z1293 : W := mkw 0x11fc20eb07ff7ffe 0x08fe107583ffbfff 0xfbfe007f83ffffff 0xfdff003fc1ffffff

def z1294 : W := mkw 0xa57fbbc803ffd200 0x52bfdde401ffe900 0xdfffffff83fffff1 0xefffffffc1fffff8

def z1295 : W := mkw 0x0401300000828000 0x0200980000414000 0x1511fc000043e000 0x0a88fe000021f000

def z1296 : W := mkw 0x0479b20002c28000 0x023cd90001614000 0x1d79ff8003c3e000 0x0ebcffc001e1f000

def z1297 : W := mkw 0x118020eb05b31eea 0x08c0107582d98f75 0xe380007f83b31fff 0xf1c0003fc1d98fff

def z1298 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x1f7fff8f83ffe000 0x0fbfffc7c1fff000

def z1299 : W := mkw 0x5a00447ffc002156 0x2d00223ffe0010ab 0x2200007ffc00000e 0x1100003ffe000007

def z1300 : W := mkw 0x012aaba201b74880 0x009555d100dba440 0xdfffffff83fffff1 0xefffffffc1fffff8

def z1301 : W := mkw 0x0401701040828408 0x0200b80820414204 0x3fe1fc706383fc0f 0x9ff0fe3831c1fe07

def z1302 : W := mkw 0xb57fbba303ffc8a0 0x5abfddd181ffe450 0xdfffff8f83ffe3f1 0x6fffffc7c1fff1f8

def z1303 : W := mkw 0x05f820ea07f3bfce 0x82fc107503f9dfe7 0xbbf8007e03f3ffcf 0xddfc003f01f9ffe7

def z1304 : W := mkw 0xa57db20003ea8000 0x52bed90001f54000 0x1d7ffc0003ffe000 0x0ebffe0001fff000

def z1305 : W := mkw 0x6a2bdf36f8000000 0x3515ef9b7c000000 0x0409ff827c000000 0x0204ffc13e000000

def z1306 : W := mkw 0xa57fbbea03ffda80 0x52bfddf501ffed40 0x9ffffffe03ffffc1 0xcfffffff01ffffe0

def z1307 : W := mkw 0xb7ffbbeb17ffdae2 0x5bffddf58bffed71 0xdfffffff9ffffff1 0xefffffffcffffff8

def z1308 : W := mkw 0x107c826b03681aa0 0x083e413581b40d50 0xdfffe3ff83fc1ff1 0xeffff1ffc1fe0ff8

def z1309 : W := mkw 0x1451306b02c29aa0 0x0a28983581614d50 0xdff1fc7f83c3fff1 0xeff8fe3fc1e1fff8

def z1310 : W := mkw 0x00004414ec00255e 0x0000220a760012af 0xe280007ffc001fff 0xf140003ffe000fff

def z1311 : W := mkw 0x8580208007ffc44a 0x42c0104003ffe225 0x2100000003ffe00e 0x1080000001fff007

def z1312 : W := mkw 0x0451300002c29200 0x0228980001614900 0x1df1fc0003c3ff01 0x8ef8fe0001e1ff80

def z1313 : W := mkw 0x0800645c6082370c 0x8400322e30411b86 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z1314 : W := mkw 0x01a820a205b76dde 0x00d4105102dbb6ef 0xfbfe007f83ffffff 0xfdff003fc1ffffff

def z1315 : W := mkw 0x0180208005b74cca 0x00c0104002dba665 0xa180000003fffccf 0xd0c0000001fffe67

def z1316 : W := mkw 0xa57fbb8007ffc042 0x52bfddc003ffe021 0xffffff8fffffe3ff 0x7fffffc7fffff1ff

def z1317 : W := mkw 0x11ac20a305bb0cea 0x08d6105182dd8675 0xe18e000383bf1cff 0xf0c70001c1df8e7f

def z1318 : W := mkw 0x1028006b01201aa0 0x0814003580900d50 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1319 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0xdd7fff8383ffe0f0 0x6ebfffc1c1fff078

def z1320 : W := mkw 0x0c51705842c2b70c 0x8628b82c21615b86 0x3df1fc7003c3ff0f 0x9ef8fe3801e1ff87

def z1321 : W := mkw 0x0c51745c6082a50c 0x8628ba2e30415286 0x3ff1fc7c6383fc0f 0x9ff8fe3e31c1fe07

def z1322 : W := mkw 0x040339800097c000 0x02019cc0004be000 0x151fff80007fe000 0x0a8fffc0003ff000

def z1323 : W := mkw 0xa503bb800497c042 0x5281ddc0024be021 0xb789ff827c33e0cf 0x5bc4ffc13e19f067

def z1324 : W := mkw 0x0451300002c28408 0x0228980001614204 0x3df1fc0003c3fc0f 0x9ef8fe0001e1fe07

def z1325 : W := mkw 0x7c55745d62c2b70c 0xbe2aba2eb1615b86 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z1326 : W := mkw 0xa5ffbb8003ffcc88 0x52ffddc001ffe644 0x1d7fff8003fffc00 0x8ebfffc001fffe00

def z1327 : W := mkw 0x6a03df5cf8000000 0x3501efae7c000000 0x0601fffc7c000000 0x0300fffe3e000000

def z1328 : W := mkw 0xb47d106b03689aa0 0x5a3e883581b44d50 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1329 : W := mkw 0x5a00c67ff8000000 0x2d00633ffc000000 0x0601e3fffc000000 0x0300f1fffe000000

def z1330 : W := mkw 0x0180208005b30cca 0x00c0104002d98665 0xb780000063b31ccf 0xdbc0000031d98e67

def z1331 : W := mkw 0x850020800497e156 0x42801040024bf0ab 0x200000000003e00e 0x100000000001f007

def z1332 : W := mkw 0xa57fbb808fffc052 0x52bfddc047ffe029 0xdfffff8f9fffe3f1 0x6fffffc7cffff1f8

def z1333 : W := mkw 0x02804436fc002dde 0x0140221b7e0016ef 0xa28000727c001ccf 0xd14000393e000e67

def z1334 : W := mkw 0x7a7fdf7ff92808a0 0x3d3fefbffc940450 0xdfffffffffbc1cf1 0xefffffffffde0e78

def z1335 : W := mkw 0x047d300002c28000 0x023e980001614000 0x1d7ffc0003c3e000 0x0ebffe0001e1f000

def z1336 : W := mkw 0x8551300003ea8000 0x42a8980001f54000 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z1337 : W := mkw 0xa503bb8002dfc000 0x5281ddc0016fe000 0x0401ff80004fe000 0x0200ffc00027f000

def z1338 : W := mkw 0x0200e21050820408 0x0100710828410204 0x3fe1e3f07f831c0f 0x9ff0f1f83fc18e07

def z1339 : W := mkw 0x7a7fdf7ff800370c 0xbd3fefbffc001b86 0x3ffffffffc43ff0f 0x9ffffffffe21ff87

def z1340 : W := mkw 0x7e7fdf7ffa44f314 0xbf3fefbffd22798a 0x5e7ffffffc4ce330 0x2f3ffffffe267198

def z1341 : W := mkw 0x722ecb33d92808a0 0x39176599ec940450 0xdfefe3f3ffbc1cf1 0xeff7f1f9ffde0e78

def z1342 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x0d61ff8003ffe000 0x06b0ffc001fff000

def z1343 : W := mkw 0x257fbb8003f38000 0x12bfddc001f9c000 0x1d7fff8003f3e000 0x0ebfffc001f9f000

def z1344 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0xdffe03fffffc1ff1 0xefff01fffffe0ff8

def z1345 : W := mkw 0x227fdf36f8000000 0x113fef9b7c000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1346 : W := mkw 0x7a7fdf7ff8001aa0 0x3d3fefbffc000d50 0xdffffffffc7c1ff1 0xeffffffffe3e0ff8

def z1347 : W := mkw 0x11d420c907fb1eea 0x08ea106483fd8f75 0xe196000d83ff1fff 0xf0cb0006c1ff8fff

def z1348 : W := mkw 0x4e51745cfac2b70c 0xa728ba2e7d615b86 0x3ff1fc7c7fc3ff0f 0x9ff8fe3e3fe1ff87

def z1349 : W := mkw 0xa57fbb8003ffd220 0x52bfddc001ffe910 0x5d7fff8003ffe330 0x2ebfffc001fff198

def z1350 : W := mkw 0x012aab8001b74000 0x009555c000dba000 0x1d69ff8003b3e000 0x0eb4ffc001d9f000

def z1351 : W := mkw 0x08535d5cea401200 0x0429aeae75200900 0xdffffffffffc1ff1 0xeffffffffffe0ff8

def z1352 : W := mkw 0xa57fbb800097c000 0x52bfddc0004be000 0x0c61ff800003e000 0x0630ffc00001f000

def z1353 : W := mkw 0x03aa8ba2153548c2 0x01d545d10a9aa461 0x800e03821c3c00c0 0x400701c10e1e0060

def z1354 : W := mkw 0xb57fbba303ffc8a0 0x5abfddd181ffe450 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1355 : W := mkw 0xa47fbb0002cec000 0x523fdd8001676000 0x1d7fff8003cfe000 0x0ebfffc001e7f000

def z1356 : W := mkw 0x7a7fdf5df8000000 0x3d3fefaefc000000 0x1c7fff8dfc000000 0x0e3fffc6fe000000

def z1357 : W := mkw 0x0800445c60003fac 0x8400222e30001fd6 0xe280007c60001fff 0xf140003e30000fff

def z1358 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x3fe1fc706383fc0f 0x9ff0fe3831c1fe07

def z1359 : W := mkw 0xa503bb800097c000 0x5281ddc0004be000 0x1d61ff800383e000 0x0eb0ffc001c1f000

def z1360 : W := mkw 0x1228c27b50001aa0 0x0914613da8000d50 0xdee9e3fffc001ff1 0xef74f1fffe000ff8

def z1361 : W := mkw 0xa57fbb8007ffc042 0x52bfddc003ffe021 0xbdffff8003ffe0cf 0x5effffc001fff067

def z1362 : W := mkw 0x01822d84adb76dde 0x00c116c256dbb6ef 0xe1961c0d83ffffff 0xf0cb0e06c1ffffff

def z1363 : W := mkw 0x0529b28001b38000 0x0294d94000d9c000 0x1d69ff8003b3e000 0x0eb4ffc001d9f000

def z1364 : W := mkw 0xa57fbb8007ffc042 0x52bfddc003ffe021 0x3d7fff807fffe00e 0x1ebfffc03ffff007

def z1365 : W := mkw 0x03a8e23251a20c88 0x01d4711928d10644 0x3fe9e3f27f831c0f 0x9ff4f1f93fc18e07

def z1366 : W := mkw 0x00026d94ec97655e 0x000136ca764bb2af 0x2401ff807c03e00e 0x1200ffc03e01f007

def z1367 : W := mkw 0xa47f9b000004c000 0x523fcd8000026000 0x1c7fff800000e000 0x0e3fffc000007000

def z1368 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x1d71ff8003c3e000 0x0eb8ffc001e1f000

def z1369 : W := mkw 0xb57fbba303ffc8a0 0x5abfddd181ffe450 0xdffffff383fffcf1 0xeffffff9c1fffe78

def z1370 : W := mkw 0x0850445c6000370c 0x8428222e30001b86 0x3af0007c60001f0f 0x9d78003e30000f87

def z1371 : W := mkw 0x187f5d7fe8000000 0x0c3faebff4000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1372 : W := mkw 0x1050006b02401aa0 0x0828003581200d50 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1373 : W := mkw 0xa57fbb808fffc052 0x52bfddc047ffe029 0x1d7fff801fffe000 0x0ebfffc00ffff000

def z1374 : W := mkw 0x0380e2905493044a 0x01c071482a498225 0x2c61e3f07f831c0e 0x9630f1f83fc18e07

def z1375 : W := mkw 0x8580208007ffffce 0xc2c0104003ffffe7 0xa180000003ffffcf 0xd0c0000001ffffe7

def z1376 : W := mkw 0x11fc20eb05b30cca 0x08fe107582d98665 0xbbfe007f83b31ccf 0xddff003fc1d98e67

def z1377 : W := mkw 0x7a7fdb7bd8000000 0x3d3fedbdec000000 0x0861e3f01c000000 0x0430f1f80e000000

def z1378 : W := mkw 0x018020800493044a 0x00c0104002498225 0xa1800000003300cf 0x50c0000000198067

def z1379 : W := mkw 0x0c51745c62c28408 0x0628ba2e31614204 0x3ff1fc7c63c3fc0f 0x9ff8fe3e31e1fe07

def z1380 : W := mkw 0xf57fbb818bffc000 0x7abfddc0c5ffe000 0x1d7fff8183ffe000 0x0ebfffc0c1fff000

def z1381 : W := mkw 0x7a7fdf7ff8044010 0x3d3fefbffc022008 0x5e7ffffffc0c0030 0x2f3ffffffe060018

def z1382 : W := mkw 0x1afc447f77683fee 0x8d7e223fbbb41ff7 0xfbfe007ffffc1fff 0xfdff003ffffe0fff

def z1383 : W := mkw 0x7a53df7ff8000000 0x3d29efbffc000000 0x1e71fffffc000000 0x0f38fffffe000000

def z1384 : W := mkw 0x02804414fc00255e 0x0140220a7e0012af 0x200000007c00000e 0x100000003e000007

def z1385 : W := mkw 0x107c006b01200880 0x083e003580900440 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1386 : W := mkw 0x007c004803681200 0x003e002401b40900 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1387 : W := mkw 0x045020c806d7f75e 0x82281064036bfbaf 0xfbfe007f83ffffff 0xfdff003fc1ffffff

def z1388 : W := mkw 0x8580208007ffedde 0x42c0104003fff6ef 0xe180000003ffffff 0xf0c0000001ffffff

def z1389 : W := mkw 0x0180208005b30cca 0x00c0104002d98665 0xbbe0007003b31ccf 0xddf0003801d98e67

def z1390 : W := mkw 0x0180208007fb1eea 0x00c0104003fd8f75 0xa180000003b31ccf 0xd0c0000001d98e67

def z1391 : W := mkw 0xa553bb8003ffc000 0x52a9ddc001ffe000 0x1d71ff8003ffe000 0x0eb8ffc001fff000

def z1392 : W := mkw 0x0400208006d7f75e 0x82001040036bfbaf 0x2180000003c3ff0f 0x90c0000001e1ff87

def z1393 : W := mkw 0x7a03df7ff8000000 0x3d01efbffc000000 0x0401fff07c000000 0x0200fff83e000000

def z1394 : W := mkw 0x8580208007fb8cca 0x42c0104003fdc665 0xa180000003b31ccf 0xd0c0000001d98e67

def z1395 : W := mkw 0xa52fbb8001bfc000 0x5297ddc000dfe000 0x1d6fff8003bfe000 0x0eb7ffc001dff000

def z1396 : W := mkw 0xa52fbb8003ffc000 0x5297ddc001ffe000 0x050fff8003ffe000 0x0287ffc001fff000

def z1397 : W := mkw 0x0451741462c2a50c 0x0228ba0a31615286 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z1398 : W := mkw 0x6a2bdf36f8000000 0x3515ef9b7c000000 0x0c61fff07c000000 0x0630fff83e000000

def z1399 : W := mkw 0x6a03db10d8000000 0x3501ed886c000000 0x0001e3801c000000 0x0000f1c00e000000

def z1400 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x1c7fff800383e000 0x0e3fffc001c1f000

def z1401 : W := mkw 0x2457390002c28000 0x122b9c8001614000 0x1d77fc0003c3e000 0x0ebbfe0001e1f000

def z1402 : W := mkw 0xb57fbb6b03eedaa0 0x5abfddb581f76d50 0x4877fc7d83ccff30 0xa43bfe3ec1e67f98

def z1403 : W := mkw 0xa57fbba203ffc880 0x52bfddd101ffe440 0x1d7ffff003fffc00 0x8ebffff801fffe00

def z1404 : W := mkw 0x127cc27b53681aa0 0x093e613da9b40d50 0x1e69e3f27f801c00 0x8f34f1f93fc00e00

def z1405 : W := mkw 0x7a7fdf7ffb680000 0x3d3fefbffdb40000 0x1e7fffffff800000 0x0f3fffffffc00000

def z1406 : W := mkw 0xa553bb8002d7c000 0x52a9ddc0016be000 0x0411ff800043e000 0x0208ffc00021f000

def z1407 : W := mkw 0x0455300002ca8000 0x022a980001654000 0x1d77fc0003cfe000 0x0ebbfe0001e7f000

def z1408 : W := mkw 0x080044dc6411374e 0x8400226e32089ba7 0xb78803fe7c331fcf 0xdbc401ff3e198fe7

def z1409 : W := mkw 0x13ace2b355bb0cea 0x09d67159aadd8675 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z1410 : W := mkw 0x73ace2b355b30cca 0x39d67159aad98665 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z1411 : W := mkw 0x0800445c6000370c 0x8400222e30001b86 0x3390007c60401f0f 0x99c8003e30200f87

def z1412 : W := mkw 0xa52fbb800097c000 0x5297ddc0004be000 0x040fff800003e000 0x0207ffc00001f000

def z1413 : W := mkw 0xa7ffbba213ffc880 0x53ffddd109ffe440 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1414 : W := mkw 0x7affdf7ff8000c88 0x3d7fefbffc000644 0x1e7ffffffc001c00 0x8f3ffffffe000e00

def z1415 : W := mkw 0x022acf36f8000000 0x0115679b7c000000 0x1e69fff27c000000 0x0f34fff93e000000

def z1416 : W := mkw 0x7a7fdf7ffa401200 0x3d3fefbffd200900 0x1e7ffffffc400300 0x0f3ffffffe200180

def z1417 : W := mkw 0xa77fbba213ffc000 0x53bfddd109ffe000 0x1d7fff821fffe000 0x0ebfffc10ffff000

def z1418 : W := mkw 0xb57fbbeb03ffd200 0x5abfddf581ffe900 0x1fffffff83ffff01 0x8fffffffc1ffff80

def z1419 : W := mkw 0x307f9f6fa8000000 0x183fcfb7d4000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1420 : W := mkw 0x0850445c6240370c 0x8428222e31201b86 0x2290007c60401f0f 0x9148003e30200f87

def z1421 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x0977fc0003ffe000 0x04bbfe0001fff000

def z1422 : W := mkw 0x0a79d67e73601a80 0x053ceb3f39b00d40 0x9ff9fffe7ff01fc1 0xcffcffff3ff80fe0

def z1423 : W := mkw 0x0479300003e28000 0x023c980001f14000 0x1d79fc0003f3e000 0x0ebcfe0001f9f000

def z1424 : W := mkw 0xa67fdb32524cc000 0x533fed9929266000 0x1e7ffff27c4ce000 0x0f3ffff93e267000

def z1425 : W := mkw 0xa4571900024cc000 0x522b8c8001266000 0x1c77fc00004ce000 0x0e3bfe0000267000

def z1426 : W := mkw 0x0228c23250000880 0x0114611928000440 0x9ee9e3f27c001cc1 0xcf74f1f93e000e60

def z1427 : W := mkw 0xa57db20003ea8000 0x52bed90001f54000 0x0871fc0003c0e000 0x0438fe0001e07000

def z1428 : W := mkw 0x0c51304802c29200 0x8628982401614900 0x1d71fc0003c3e000 0x0eb8fe0001e1f000

def z1429 : W := mkw 0xb557bbc902dfd220 0x5aabdde4816fe910 0x4417ff8d804fe330 0x220bffc6c027f198

def z1430 : W := mkw 0x107c006b03681aa0 0x083e003581b40d50 0xdffe1c7f83fffff1 0xefff0e3fc1fffff8

def z1431 : W := mkw 0xa57fbb0003eec000 0x52bfdd8001f76000 0x0861fc000380e000 0x0430fe0001c07000

def z1432 : W := mkw 0x0a80447efc003fde 0x8540223f7e001fef 0xe280007ffc001fff 0xf140003ffe000fff

def z1433 : W := mkw 0x0028820000000000 0x0014410000000000 0x1e69e3827c000000 0x0f34f1c13e000000

def z1434 : W := mkw 0x0c533dccaed7f75e 0x86299ee6576bfbaf 0xe1961c0d83ffffff 0xf0cb0e06c1ffffff

def z1435 : W := mkw 0x5a7c447fff683bf6 0x2d3e223fffb41dfb 0xfbfe007ffffc1fff 0xfdff003ffffe0fff

def z1436 : W := mkw 0xa503bb800097c000 0x5281ddc0004be000 0x040fff80003fe000 0x0207ffc0001ff000

def z1437 : W := mkw 0x727f9ba39c154052 0x393fcdd1ce0aa029 0xdd7fff839c7fe0f0 0x6ebfffc1ce3ff078

def z1438 : W := mkw 0x0180208005b76dde 0x00c0104002dbb6ef 0xa180000003b3fccf 0xd0c0000001d9fe67

def z1439 : W := mkw 0x000020800497655e 0x00001040024bb2af 0xe180000003ffffff 0xf0c0000001ffffff

def z1440 : W := mkw 0x0228c23251200000 0x0114611928900000 0x1f69e3f27fb00000 0x0fb4f1f93fd80000

def z1441 : W := mkw 0x102c0023012808a0 0x0816001180940450 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1442 : W := mkw 0x027cc23253680000 0x013e611929b40000 0x1f7fe3f27ffc0000 0x0fbff1f93ffe0000

def z1443 : W := mkw 0x0800445cec002156 0x0400222e760010ab 0xe280007ffc0003ff 0x7140003ffe0001ff

def z1444 : W := mkw 0x7e7fdf7ffa40b304 0xbf3fefbffd205982 0x3ffffffffc43e30f 0x1ffffffffe21f187

def z1445 : W := mkw 0x0228e2b25493044a 0x011471592a498225 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z1446 : W := mkw 0x187c447fef683ffe 0x8c3e223ff7b41fff 0xfbfe007ffffc1fff 0xfdff003ffffe0fff

def z1447 : W := mkw 0x0a29d63670000000 0x0514eb1b38000000 0x1e69fff27c000000 0x0f34fff93e000000

def z1448 : W := mkw 0x347fbb6b03ea9aa0 0x1a3fddb581f54d50 0xdfffffff83fffff1 0xefffffffc1fffff8

def z1449 : W := mkw 0x0202cf14f8000000 0x0101678a7c000000 0x161fff8ffc000000 0x0b0fffc7fe000000

def z1450 : W := mkw 0xa503bb8003ffc000 0x5281ddc001ffe000 0x151fff8003ffe000 0x0a8fffc001fff000

def z1451 : W := mkw 0x6a7fdf14f8000000 0x353fef8a7c000000 0x0c61ff807c000000 0x0630ffc03e000000

def z1452 : W := mkw 0x0579b2ea03f39a80 0x02bcd97501f9cd40 0x9ff9fffe03f3ffc1 0xcffcffff01f9ffe0

def z1453 : W := mkw 0x0c01745c6082b70c 0x8600ba2e30415b86 0x3fe1fc7c6383ff0f 0x9ff0fe3e31c1ff87

def z1454 : W := mkw 0x7a7fdf7ffb681aa0 0x3d3fefbffdb40d50 0x0c61fff07f801c00 0x8630fff83fc00e00

def z1455 : W := mkw 0x5a7cc67ffb681aa0 0x2d3e633ffdb40d50 0xdfffe3fffffc1ff1 0xeffff1fffffe0ff8

def z1456 : W := mkw 0xa503bb800097c000 0x5281ddc0004be000 0x141fff800003e000 0x0a0fffc00001f000

def z1457 : W := mkw 0x20039f04a8000000 0x1001cf8254000000 0x0401ff807c000000 0x0200ffc03e000000

def z1458 : W := mkw 0x017eab8003ff4000 0x00bf55c001ffa000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1459 : W := mkw 0xa783ff94fc97e55e 0x53c1ffca7e4bf2af 0x2401ff807c03e00e 0x1200ffc03e01f007

def z1460 : W := mkw 0x0453390002c6c000 0x02299c8001636000 0x1d77fc0003cfe000 0x0ebbfe0001e7f000

def z1461 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x1f7ffffffc7c0000 0x0fbffffffe3e0000

def z1462 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x2ee1fc7c6383ff0f 0x9770fe3e31c1ff87

def z1463 : W := mkw 0x0a80447e70003f8c 0x8540223f38001fc6 0x2280007c60001f0f 0x9140003e30000f87

def z1464 : W := mkw 0x1800445d6000372c 0x8c00222eb0001b96 0x6280007de0001f3f 0xb140003ef0000f9f

def z1465 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x1e69fff27c000000 0x0f34fff93e000000

def z1466 : W := mkw 0xa57fbb8007ffc052 0x52bfddc003ffe029 0xdd7fff8003ffe0f0 0x6ebfffc001fff078

def z1467 : W := mkw 0x12fc447fff683ffe 0x097e223fffb41fff 0xfbfe007ffffc1fff 0xfdff003ffffe0fff

def z1468 : W := mkw 0xad7fbbc803ffd200 0xd6bfdde401ffe900 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1469 : W := mkw 0x127cc27b50000000 0x093e613da8000000 0x1e69e3f27c000000 0x0f34f1f93e000000

def z1470 : W := mkw 0x6a03df14f8046114 0x3501ef8a7c02308a 0x0401ff807c00e000 0x0200ffc03e007000

def z1471 : W := mkw 0x7a2ecffffc156156 0x3d1767fffe0ab0ab 0xe28e03fffc3c03ff 0x714701fffe1e01ff

def z1472 : W := mkw 0x1c55745d62cab72c 0x8e2aba2eb1655b96 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z1473 : W := mkw 0xa57fbb8003ffd608 0xd2bfddc001ffeb04 0x1d7fff8003fffc00 0x8ebfffc001fffe00

def z1474 : W := mkw 0xb12e8ba38d3d48f2 0x589745d1c69ea479 0xc00e03839c3c00f0 0x600701c1ce1e0078

def z1475 : W := mkw 0x6a57df14f8000000 0x352bef8a7c000000 0x0417ff807c000000 0x020bffc03e000000

def z1476 : W := mkw 0x0228c21050000000 0x0114610828000000 0x1c69e3807c000000 0x0e34f1c03e000000

def z1477 : W := mkw 0x0228c23250000000 0x0114611928000000 0x0c61e3f07c000000 0x0630f1f83e000000

def z1478 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0xfff1fc7fe3c3ffff 0xfff8fe3ff1e1ffff

def z1479 : W := mkw 0x0102ab8000974000 0x008155c0004ba000 0x151fff80007fe000 0x0a8fffc0003ff000

def z1480 : W := mkw 0x0c51745ceac2b70c 0x8628ba2e75615b86 0x3ff1fc7fffc3ff0f 0x9ff8fe3fffe1ff87

def z1481 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x041fff8ffc000000 0x020fffc7fe000000

def z1482 : W := mkw 0xa40339000086c000 0x52019c8000436000 0x0401fc000003e000 0x0200fe000001f000

def z1483 : W := mkw 0xa57fbb808bffc010 0x52bfddc045ffe008 0x5d7fff8183ffe030 0x2ebfffc0c1fff018

def z1484 : W := mkw 0x0180609045b30cca 0x00c0304822d98665 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z1485 : W := mkw 0x7a57df5dfa481220 0x3d2befaefd240910 0x4417ff8dfc4c0330 0x220bffc6fe260198

def z1486 : W := mkw 0xa57fbb0003eec000 0x52bfdd8001f76000 0x1c7fff8003cce000 0x0e3fffc001e67000

def z1487 : W := mkw 0x6a03df14f8000000 0x3501ef8a7c000000 0x1609ff827c000000 0x0b04ffc13e000000

def z1488 : W := mkw 0x7a07df15f8000000 0x3d03ef8afc000000 0x0407ff81fc000000 0x0203ffc0fe000000

def z1489 : W := mkw 0x722ecb33d8000000 0x39176599ec000000 0x040fe383fc000000 0x0207f1c1fe000000

def z1490 : W := mkw 0x147d302303ea88a0 0x0a3e981181f54450 0xdd7ffc0383ffe0f0 0x6ebffe01c1fff078

def z1491 : W := mkw 0x0a7bdf7ef8000000 0x053defbf7c000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1492 : W := mkw 0xa5573d84afffe156 0x52ab9ec257fff0ab 0xe1961c0d83ffe3ff 0x70cb0e06c1fff1ff

def z1493 : W := mkw 0x7a7dd27b50000000 0x3d3ee93da8000000 0x0869e3f21c000000 0x0434f1f90e000000

def z1494 : W := mkw 0x8500208007fff75e 0xc280104003fffbaf 0xe180000003ffffff 0xf0c0000001ffffff

def z1495 : W := mkw 0xa57fbb8003ffd200 0x52bfddc001ffe900 0x1dffff8003ffff01 0x8effffc001ffff80

def z1496 : W := mkw 0x6a53df5cf8000000 0x3529efae7c000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1497 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x087fffff9c000000 0x043fffffce000000

def z1498 : W := mkw 0xa3ace2b255bb0cca 0x51d671592add8665 0xbfe9e3f27fb31ccf 0xdff4f1f93fd98e67

def z1499 : W := mkw 0x5a7c447ffc002156 0x2d3e223ffe0010ab 0xfbfe007ffc7c03ff 0x7dff003ffe3e01ff

def z1500 : W := mkw 0x6a53df5cfa401200 0x3529efae7d200900 0x1ff1fffc7fc01f01 0x8ff8fffe3fe00f80

def z1501 : W := mkw 0x0851745c6082250c 0x0428ba2e30411286 0x3ff1fc7c63c3ff0f 0x9ff8fe3e31e1ff87

def z1502 : W := mkw 0x007c002203680880 0x003e001101b40440 0xdbfe007f83fc1ff1 0xedff003fc1fe0ff8

def z1503 : W := mkw 0xb57fbbeb03ffdaa0 0x5abfddf581ffed50 0x5d7ffffd83ffff30 0xaebffffec1ffff98

def z1504 : W := mkw 0x6a7fdf36f8000000 0x353fef9b7c000000 0x1e7ffff27c000000 0x0f3ffff93e000000

def z1505 : W := mkw 0x03a8e2b255b30cca 0x01d471592ad98665 0xade1e3f07fb31ccf 0xd6f0f1f83fd98e67

def z1506 : W := mkw 0x6a29d23250000000 0x3514e91928000000 0x1e69e3f27c000000 0x0f34f1f93e000000

def z1507 : W := mkw 0x7a03df7ff8000000 0x3d01efbffc000000 0x161ffffffc000000 0x0b0ffffffe000000

def z1508 : W := mkw 0x7a7fdf7ffb681aa0 0x3d3fefbffdb40d50 0x1f7ffffffffc1c00 0x8fbffffffffe0e00

def z1509 : W := mkw 0x722ecb33d8000000 0x39176599ec000000 0x086fe3f39c000000 0x0437f1f9ce000000

def z1510 : W := mkw 0xa52bbb8001b7c000 0x5295ddc000dbe000 0x0409ff800033e000 0x0204ffc00019f000

def z1511 : W := mkw 0x7a7fdf7ffb680880 0x3d3fefbffdb40440 0x9ffffffffffc1cc1 0xcffffffffffe0e60

def z1512 : W := mkw 0x0180208005b30cca 0x00c0104002d98665 0xb388000203b31ccf 0xd9c4000101d98e67

def z1513 : W := mkw 0xf77fbbeb9bffdaa0 0x7bbfddf5cdffed50 0xdfffffff9ffffff1 0xefffffffcffffff8

def z1514 : W := mkw 0x0c51745ceac2b71c 0x8628ba2e75615b8e 0x7ff1fc7de3c3ff3f 0xbff8fe3ef1e1ff9f

def z1515 : W := mkw 0x1a7dd67f70000000 0x0d3eeb3fb8000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1516 : W := mkw 0x018020a205b30cca 0x00c0105102d98665 0xa380007203b31ccf 0xd1c0003901d98e67

def z1517 : W := mkw 0x08004414ec00255e 0x8400220a760012af 0xe280000ffc0003ff 0x71400007fe0001ff

def z1518 : W := mkw 0xa503bb800097c000 0x5281ddc0004be000 0x0501ff80007fe000 0x0280ffc0003ff000

def z1519 : W := mkw 0x7a2fdf37f8000000 0x3d17ef9bfc000000 0x1e6ffff3fc000000 0x0f37fff9fe000000

def z1520 : W := mkw 0xa553bb800097c000 0x52a9ddc0004be000 0x1c71ff800003e000 0x0e38ffc00001f000

def z1521 : W := mkw 0x127cc27b52481220 0x093e613da9240910 0x5e7fe3fffc4c0330 0x2f3ff1fffe260198

def z1522 : W := mkw 0x0180208005b30cca 0x00c0104002d98665 0x8000000003b01cc0 0xc000000001d80e60

def z1523 : W := mkw 0x0180208005b30cca 0x00c0104002d98665 0xf39e000f83ff1fff 0xf9cf0007c1ff8fff

def z1524 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x9fffff8203ffe0c1 0x4fffffc101fff060

def z1525 : W := mkw 0x0228c23251200880 0x0114611928900440 0x9e69e3f27c3000c0 0x4f34f1f93e180060

def z1526 : W := mkw 0x03a8a2a215b30cca 0x01d451510ad98665 0xa180000003b31ccf 0xd0c0000001d98e67

def z1527 : W := mkw 0xa57db28003fb8000 0x52bed94001fdc000 0x1d79ff8003f3e000 0x0ebcffc001f9f000

def z1528 : W := mkw 0x0000601040820408 0x0000300820410204 0x3fe9e3f27f831c0f 0x9ff4f1f93fc18e07

def z1529 : W := mkw 0xee03df14f804c000 0x7701ef8a7c026000 0x0401ff807c00e000 0x0200ffc03e007000

def z1530 : W := mkw 0x7a7fdf7ffa481220 0x3d3fefbffd240910 0x5fffffffffcc1f31 0xafffffffffe60f98

def z1531 : W := mkw 0x7a7fdf7ff8002104 0x3d3fefbffc001082 0xfffffffffc7fe3ff 0x7ffffffffe3ff1ff

def z1532 : W := mkw 0xa457390002cec000 0x522b9c8001676000 0x0417fc00004fe000 0x020bfe000027f000

def z1533 : W := mkw 0xb57fbbeb03ffc8a0 0x5abfddf581ffe450 0xdf7fffff83ffe0f0 0x6fbfffffc1fff078

def z1534 : W := mkw 0x5a80447ffc003fce 0xad40223ffe001fe7 0xa280007ffc001fcf 0xd140003ffe000fe7

def z1535 : W := mkw 0x0a8044147400254e 0x8540220a3a0012a7 0x200000007c00000e 0x100000003e000007

def z1536 : W := mkw 0x02a84436fd202dde 0x0154221b7e9016ef 0xfbfe007ffffc1fff 0xfdff003ffffe0fff

def z1537 : W := mkw 0xf3ae8ba39d3d48c2 0x79d745d1ce9ea461 0x800e03839c3c00c0 0x400701c1ce1e0060

def z1538 : W := mkw 0x0180248425b32dce 0x00c0124212d996e7 0xb7901c0c63f3ffcf 0xdbc80e0631f9ffe7

def z1539 : W := mkw 0xa503bb800097c000 0x5281ddc0004be000 0x1511ff800043e000 0x0a88ffc00021f000

def z1540 : W := mkw 0x7a7fdf7ff8002114 0x3d3fefbffc00108a 0x5e7ffffffc000330 0x2f3ffffffe000198

def z1541 : W := mkw 0x0453398002d7c000 0x02299cc0016be000 0x1d71ff8003c3e000 0x0eb8ffc001e1f000

def z1542 : W := mkw 0x85fc20a207ffccca 0x42fe105103ffe665 0xbbfe007203fffccf 0xddff003901fffe67

def z1543 : W := mkw 0x6a53df5cf8000000 0x3529efae7c000000 0x0411ff8c7c000000 0x0208ffc63e000000

def z1544 : W := mkw 0xe77fbb809bffc000 0x73bfddc04dffe000 0x1d7fff801fffe000 0x0ebfffc00ffff000

def z1545 : W := mkw 0x0228c636f8000000 0x0114631b7c000000 0x1e69e3fffc000000 0x0f34f1fffe000000

def z1546 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x041fff80007fe000 0x020fffc0003ff000

def z1547 : W := mkw 0xa7ffbb8017ffc042 0x53ffddc00bffe021 0x1d7fff801fffe000 0x0ebfffc00ffff000

def z1548 : W := mkw 0xa57fbb8001bfc000 0x52bfddc000dfe000 0x1c7fff80003fe000 0x0e3fffc0001ff000

def z1549 : W := mkw 0x7a7fdf7ffa4c7334 0x3d3fefbffd26399a 0x5e7ffffffc4ce330 0x2f3ffffffe267198

def z1550 : W := mkw 0x0c51545c6240b70c 0x8628aa2e31205b86 0x2280007c60001f0f 0x9140003e30000f87

def z1551 : W := mkw 0x0dd134cc27f3bfce 0x86e89a6613f9dfe7 0xa1901c0c03f3ffcf 0xd0c80e0601f9ffe7

def z1552 : W := mkw 0x6202cb10d8000000 0x310165886c000000 0x0401e3807c000000 0x0200f1c03e000000

def z1553 : W := mkw 0x0278c27a50000000 0x013c613d28000000 0x1e79e3fe7c000000 0x0f3cf1ff3e000000

def z1554 : W := mkw 0x247fbb0000828000 0x123fdd8000414000 0x1c7fff800003e000 0x0e3fffc00001f000

def z1555 : W := mkw 0x7a7fdf7ffa481220 0x3d3fefbffd240910 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1556 : W := mkw 0x0c535d5cea44f314 0x8629aeae7522798a 0x5e7ffffffc4ce330 0x2f3ffffffe267198

def z1557 : W := mkw 0xb57fbbc903ffd220 0x5abfdde481ffe910 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1558 : W := mkw 0x0000601040820408 0x0000300820410204 0x3ff1fc7063c3fc0f 0x9ff8fe3831e1fe07

def z1559 : W := mkw 0x03a8e2b255bb0cea 0x01d471592add8675 0xffe9e3f27fbf1cff 0xfff4f1f93fdf8e7f

def z1560 : W := mkw 0x7a03df5df8000000 0x3d01efaefc000000 0x0401ff8dfc000000 0x0200ffc6fe000000

def z1561 : W := mkw 0xf77fbbeb9bffc000 0x7bbfddf5cdffe000 0x1f7fffff9fffe000 0x0fbfffffcffff000

def z1562 : W := mkw 0x7a7fdb7b50000000 0x3d3fedbda8000000 0x1e7ffff27c000000 0x0f3ffff93e000000

def z1563 : W := mkw 0xb57fbbeb0097c000 0x5abfddf5804be000 0x1e7fffff8003e000 0x0f3fffffc001f000

def z1564 : W := mkw 0x20039b8000154000 0x1001cdc0000aa000 0x0401ff800003e000 0x0200ffc00001f000

def z1565 : W := mkw 0x03a8e2b255b74cca 0x01d471592adba665 0xbfe9e3f27ffffccf 0xdff4f1f93ffffe67

def z1566 : W := mkw 0x7a7dd27b50000000 0x3d3ee93da8000000 0x0c61e3f07c000000 0x0630f1f83e000000

def z1567 : W := mkw 0x7e7fdf7ffa40b70c 0xbf3fefbffd205b86 0x3efffffffc40ff0f 0x9f7ffffffe207f87

def z1568 : W := mkw 0x0800445c6000370c 0x8400222e30001b86 0x3780007c60031f0f 0x9bc0003e30018f87

def z1569 : W := mkw 0x7a7fdf7ffb683ba4 0x3d3fefbffdb41dd2 0xffffffffffffffff 0xffffffffffffffff

def z1570 : W := mkw 0xee57df14fa4cc000 0x772bef8a7d266000 0x0417ff807c4ce000 0x020bffc03e267000

def z1571 : W := mkw 0x00020d84ac156156 0x000106c2560ab0ab 0xfffe1fffffffffff 0xffff0fffffffffff

def z1572 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x0c77fffdfc000000 0x063bfffefe000000

def z1573 : W := mkw 0x6a7bdf7ef8000000 0x353defbf7c000000 0x1e79fffe7c000000 0x0f3cffff3e000000

def z1574 : W := mkw 0x117eabeb03ff5aa0 0x08bf55f581ffad50 0xdfffffff83fffff1 0xefffffffc1fffff8

def z1575 : W := mkw 0x03aaaba29db748d2 0x01d555d14edba469 0xdd7fff839fffe0f0 0x6ebfffc1cffff078

def z1576 : W := mkw 0xa57fbb8001b7c000 0x52bfddc000dbe000 0x1d7fff8003b3e000 0x0ebfffc001d9f000

def z1577 : W := mkw 0x02804414fc00255e 0x0140220a7e0012af 0xe280000ffc0003ff 0x71400007fe0001ff

def z1578 : W := mkw 0xa52bbb8001b7c000 0x5295ddc000dbe000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1579 : W := mkw 0x0228c23250000000 0x0114611928000000 0x3fe9e3f27c03000f 0x1ff4f1f93e018007

def z1580 : W := mkw 0x6a03df14f8000000 0x3501ef8a7c000000 0x1e61fff07c000000 0x0f30fff83e000000

def z1581 : W := mkw 0x7a7dd67ff8000000 0x3d3eeb3ffc000000 0x1e69e3fffc000000 0x0f34f1fffe000000

def z1582 : W := mkw 0x622acb32d8000000 0x311565996c000000 0x1e69e3f27c000000 0x0f34f1f93e000000

def z1583 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x5e7ffffffc4c0330 0x2f3ffffffe260198

def z1584 : W := mkw 0x247fbb8002d7c000 0x123fddc0016be000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1585 : W := mkw 0x085154dc64156156 0x0428aa6e320ab0ab 0xfff1fc7c607fe3ff 0x7ff8fe3e303ff1ff

def z1586 : W := mkw 0x127ecf7ff8000000 0x093f67bffc000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1587 : W := mkw 0x0453390002c28000 0x02299c8001614000 0x1d7fff8003c3e000 0x0ebfffc001e1f000

def z1588 : W := mkw 0x0800445c60002104 0x0400222e30001082 0x2280007c6000030f 0x1140003e30000187

def z1589 : W := mkw 0x7a2bdf7ff8000000 0x3d15efbffc000000 0x1e69fffffc000000 0x0f34fffffe000000

def z1590 : W := mkw 0x0580208007fbbfee 0x82c0104003fddff7 0xe180000003ffffff 0xf0c0000001ffffff

def z1591 : W := mkw 0x6a01d21050000000 0x3500e90828000000 0x0401e3807c000000 0x0200f1c03e000000

def z1592 : W := mkw 0xf7ffbba39fffc8c2 0x7bffddd1cfffe461 0x9d7fff839fffe0c0 0x4ebfffc1cffff060

def z1593 : W := mkw 0x1228c27b50000000 0x0914613da8000000 0x1e69e3fffc000000 0x0f34f1fffe000000

def z1594 : W := mkw 0xf77fbba313ffc000 0x7bbfddd189ffe000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1595 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x3d71fc7063c3fc0e 0x9eb8fe3831e1fe07

def z1596 : W := mkw 0x0451300002c28000 0x0228980001614000 0xdffffc0f83ffe3f1 0x6ffffe07c1fff1f8

def z1597 : W := mkw 0x022acf36f8046114 0x0115679b7c02308a 0x5e7ffffffc4ce330 0x2f3ffffffe267198

def z1598 : W := mkw 0x5a535d7ff8000000 0x2d29aebffc000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1599 : W := mkw 0x727f9b2398000000 0x393fcd91cc000000 0x086fe3839c000000 0x0437f1c1ce000000

def z1600 : W := mkw 0x0a51d65c70000000 0x0528eb2e38000000 0x1e71fffc7c000000 0x0f38fffe3e000000

def z1601 : W := mkw 0x6a03df14f8000000 0x3501ef8a7c000000 0x0417ff8dfc000000 0x020bffc6fe000000

def z1602 : W := mkw 0xa503bb000086c000 0x5281dd8000436000 0x0001fc000000e000 0x0000fe0000007000

def z1603 : W := mkw 0x7a7fdb7bd8000000 0x3d3fedbdec000000 0x1a7fe3ff9c000000 0x0d3ff1ffce000000

def z1604 : W := mkw 0x0228c23250000000 0x0114611928000000 0x0409e3827c000000 0x0204f1c13e000000

def z1605 : W := mkw 0x0100208005b76156 0x0080104002dbb0ab 0xe180000003ffe3ff 0x70c0000001fff1ff

def z1606 : W := mkw 0xfe7fdf7ffa4cf304 0xff3fefbffd267982 0x1e7ffffffc4ce300 0x0f3ffffffe267180

def z1607 : W := mkw 0x858020800497c44a 0x42c01040024be225 0x200000000003e00e 0x100000000001f007

def z1608 : W := mkw 0x767fbb239ac28000 0x3b3fdd91cd614000 0x1d7fff839fc3e000 0x0ebfffc1cfe1f000

def z1609 : W := mkw 0x0a79d27a50000000 0x053ce93d28000000 0x1e69e3f27c000000 0x0f34f1f93e000000

def z1610 : W := mkw 0xa57fbb8003ffc8a0 0x52bfddc001ffe450 0xdd7fff8003ffe0f0 0x6ebfffc001fff078

def z1611 : W := mkw 0x7a7fdf37f8000000 0x3d3fef9bfc000000 0x1c7fff83fc000000 0x0e3fffc1fe000000

def z1612 : W := mkw 0xa57fbbc803ffd200 0x52bfdde401ffe900 0x1d7ffff003fffc00 0x8ebffff801fffe00

def z1613 : W := mkw 0x7a03df7ff8001aa0 0x3d01efbffc000d50 0xc681fffffc001ff1 0xe340fffffe000ff8

def z1614 : W := mkw 0x7c571d4daa44f314 0xbe2b8ea6d522798a 0x40161c0d804ce330 0x200b0e06c0267198

def z1615 : W := mkw 0xa57db28003ffc000 0x52bed94001ffe000 0x1d71fc0003ffe000 0x0eb8fe0001fff000

def z1616 : W := mkw 0x0228c23251200880 0x0114611928900440 0x1e69e3f27f801c00 0x8f34f1f93fc00e00

def z1617 : W := mkw 0x0278c27a52401200 0x013c613d29200900 0x1ff9e3fe7fc01f01 0x8ffcf1ff3fe00f80

def z1618 : W := mkw 0xa57fbb8002d7c000 0x52bfddc0016be000 0x1d7fff8003c3e000 0x0ebfffc001e1f000

def z1619 : W := mkw 0x0228c23253681aa0 0x0114611929b40d50 0xdfe9e3f27ffc1ff1 0xeff4f1f93ffe0ff8

def z1620 : W := mkw 0x0451300003ea8000 0x0228980001f54000 0x1d71fc0003ffe000 0x0eb8fe0001fff000

def z1621 : W := mkw 0x03aa8ba29d3548d2 0x01d545d14e9aa469 0x800803821c3000c0 0x400401c10e180060

def z1622 : W := mkw 0x1ffdf27b53ea9ea8 0x8ffef93da9f54f54 0x0861e07003801c00 0x8430f03801c00e00

def z1623 : W := mkw 0x6a2bdf36f8000000 0x3515ef9b7c000000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1624 : W := mkw 0x0451304802c29200 0x0228982401614900 0x1d71fc7003c3fc00 0x8eb8fe3801e1fe00

def z1625 : W := mkw 0x7e7fdf7ffa409200 0xbf3fefbffd204900 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1626 : W := mkw 0xb57fbbc903ffd220 0x5abfdde481ffe910 0xdfffff8f83ffe3f1 0x6fffffc7c1fff1f8

def z1627 : W := mkw 0x7a7fdf7ffb681aa0 0x3d3fefbffdb40d50 0x5e7fffffffcc1f30 0xaf3fffffffe60f98

def z1628 : W := mkw 0x0051100000000000 0x0028880000000000 0x1d71fc000043e000 0x0eb8fe000021f000

def z1629 : W := mkw 0x187c447f6000370c 0x8c3e223fb0001b86 0x3afe007fe0001f0f 0x9d7f003ff0000f87

def z1630 : W := mkw 0x0c531d4caa44f314 0x86298ea65522798a 0x00101c0c0040e300 0x00080e0600207180

def z1631 : W := mkw 0x0880445c64003fce 0x8440222e32001fe7 0xa280007c60001fcf 0xd140003e30000fe7

def z1632 : W := mkw 0xa57db20003ea8000 0x52bed90001f54000 0x0c61fc000383e000 0x0630fe0001c1f000

def z1633 : W := mkw 0x080044146000370c 0x8400220a30001b86 0x2080000060001f0f 0x9040000030000f87

def z1634 : W := mkw 0x0180208005b32dce 0x00c0104002d996e7 0xa180000003f3ffcf 0xd0c0000001f9ffe7

def z1635 : W := mkw 0x0c51745c62cab72c 0x8628ba2e31655b96 0x7ff1fc7c63cfff3f 0xbff8fe3e31e7ff9f

def z1636 : W := mkw 0x002a8f04a8000000 0x0015478254000000 0x1e7fff8ffc000000 0x0f3fffc7fe000000

def z1637 : W := mkw 0x7a7fdf7ff9200880 0x3d3fefbffc900440 0x1e7fffffff801c00 0x8f3fffffffc00e00

def z1638 : W := mkw 0xa553bb8002d7c000 0x52a9ddc0016be000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1639 : W := mkw 0xb57fbba38fffc8f2 0x5abfddd1c7ffe479 0xdd7fff839fffe0f0 0x6ebfffc1cffff078

def z1640 : W := mkw 0x0800447e60003f8c 0x8400223f30001fc6 0xa280007e60001fcf 0xd140003f30000fe7

def z1641 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x1d69ff8003b3e000 0x0eb4ffc001d9f000

def z1642 : W := mkw 0x045339c802d7d200 0x02299ce4016be900 0xdfffffff83fffff1 0xefffffffc1fffff8

def z1643 : W := mkw 0x7a7fdf7ff92808a0 0x3d3fefbffc940450 0xdffffffffc7c03f1 0x6ffffffffe3e01f8

def z1644 : W := mkw 0x0180208005b74cda 0x00c0104002dba66d 0xe180000003bf1cff 0xf0c0000001df8e7f

def z1645 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0xbff9fc7e63f3ffcf 0xdffcfe3f31f9ffe7

def z1646 : W := mkw 0xfd7fbbc903ffc000 0x7ebfdde481ffe000 0x1d7fff8003ffe000 0x0ebfffc001fff000

def z1647 : W := mkw 0xa557bb0002cec000 0x52abdd8001676000 0x0017fc00004ce000 0x000bfe0000267000

def z1648 : W := mkw 0xa52bbb8003ffc000 0x5295ddc001ffe000 0x1d69ff8003ffe000 0x0eb4ffc001fff000

def z1649 : W := mkw 0x0c531d4caa40b304 0x86298ea655205982 0x00161c0d8040e300 0x000b0e06c0207180

def z1650 : W := mkw 0x7a7fdf7ff8000000 0x3d3fefbffc000000 0x1fffffffff801c01 0x8fffffffffc00e00

def z1651 : W := mkw 0x0451304802c28000 0x0228982401614000 0x1f71fc7c03c3e000 0x0fb8fe3e01e1f000

def z1652 : W := mkw 0x5a80447ffc002dde 0x2d40223ffe0016ef 0xe280007ffc001fff 0xf140003ffe000fff

def z1653 : W := mkw 0xb57fbbeb03ffdaa0 0x5abfddf581ffed50 0x0c61fff00383fc00 0x8630fff801c1fe00

def z1654 : W := mkw 0xa57fbbc803ffd200 0x52bfdde401ffe900 0x1d7fff8c03ffe300 0x0ebfffc601fff180

def z1655 : W := mkw 0x5a00447ff800250c 0xad00223ffc001286 0x2200007ffc00000e 0x1100003ffe000007

def z1656 : W := mkw 0x83a8e2b255bf4cca 0x41d471592adfa665 0xbfe9e3f27fbf1ccf 0xdff4f1f93fdf8e67

def z1657 : W := mkw 0x0f83ff94fc97e55e 0x87c1ffca7e4bf2af 0x2401ff807c03e00e 0x1200ffc03e01f007

def z1658 : W := mkw 0x0c51745c62c2b70c 0x8628ba2e31615b86 0x3ffffc7fe3c3ff0f 0x9ffffe3ff1e1ff87

def z1659 : W := mkw 0x080044146000250c 0x8400220a30001286 0x2280000c6000030f 0x1140000630000187

def z1660 : W := mkw 0x0053198000154000 0x00298cc0000aa000 0x1d7fff80007fe000 0x0ebfffc0003ff000

def z1661 : W := mkw 0x0180208004930cca 0x00c0104002498665 0xa080000000031ccf 0xd040000000018e67

def z1662 : W := mkw 0x7a57df5df8000000 0x3d2befaefc000000 0x161fff8ffc000000 0x0b0fffc7fe000000

def z1663 : W := mkw 0x8501308003ffc000 0x4280984001ffe000 0x0501fc0003ffe000 0x0280fe0001fff000

def z1664 : W := mkw 0xfb7fdf7ff9280000 0x7dbfefbffc940000 0x1e7ffffffc000000 0x0f3ffffffe000000

def z1665 : W := mkw 0x0451304802c29200 0x0228982401614900 0x1d71fc0c03c3e300 0x0eb8fe0601e1f180

def z1666 : W := mkw 0x6a7fdf14f8000000 0x353fef8a7c000000 0x1e7fff8ffc000000 0x0f3fffc7fe000000

def z1667 : W := mkw 0x038060b255b30cca 0x01c030592ad98665 0xa180007003b31ccf 0xd0c0003801d98e67

def z1668 : W := mkw 0xa57fbb8003ffc000 0x52bfddc001ffe000 0x3fffff8063ffe00f 0x1fffffc031fff007

def z1669 : W := mkw 0x7a7fdf7ff8046114 0x3d3fefbffc02308a 0x1e7ffffffc00e000 0x0f3ffffffe007000

def z1670 : W := mkw 0x6a03df14f8002104 0x3501ef8a7c001082 0x3791ff8c7c43e30f 0x1bc8ffc63e21f187

def z1671 : W := mkw 0x7e7fdf7ffb68bba4 0xbf3fefbffdb45dd2 0xdffffffffffcfff1 0xeffffffffffe7ff8

def z1672 : W := mkw 0xb57fbbeb03ffc880 0x5abfddf581ffe440 0x9fffffff83fffcc1 0xcfffffffc1fffe60

def z1673 : W := mkw 0x7a7fdf7ffa481aa0 0x3d3fefbffd240d50 0xdefffffffc4c1ff1 0xef7ffffffe260ff8

def z1674 : W := mkw 0x0228c63670000000 0x0114631b38000000 0x1e79fffe7c000000 0x0f3cffff3e000000

def z1675 : W := mkw 0x0180208005b3044a 0x00c0104002d98225 0x2100000003b3000e 0x1080000001d98007

def z1676 : W := mkw 0x850130800097c000 0x42809840004be000 0x0401fc000003e000 0x0200fe000001f000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[],[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z7,z6,z8]),(0,[z0,z2,z9,z4,z5,z6,z10])],[(1,[z0,z2,z11,z4,z5,z6])],[(0,[z12,z0,z13,z2,z4,z5,z14]),(0,[z15,z0,z2,z4,z5,z6,z16]),(0,[z0,z17,z2,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z6,z18]),(0,[z0,z19,z2,z4,z5,z6,z14])],[(0,[z20,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z21,z5,z6,z14]),(0,[z0,z2,z4,z5,z22,z23,z14]),(0,[z0,z2,z4,z24,z6,z23,z14]),(0,[z0,z2,z4,z5,z25,z6,z14])],[(0,[z26,z0,z1,z2,z4,z6,z14]),(0,[z0,z27,z2,z4,z5,z6,z16])],[(0,[z28,z0,z2,z9,z4,z5,z6]),(0,[z0,z2,z4,z5,z23,z29,z14])],[(0,[z0,z2,z4,z5,z5,z6,z30]),(0,[z0,z2,z4,z31,z5,z6,z14])],[(0,[z0,z2,z2,z4,z5,z6,z14]),(0,[z0,z2,z32,z4,z5,z6,z14]),(1,[z33,z2,z4,z5,z34,z14]),(0,[z35,z0,z2,z5,z36,z6,z14]),(0,[z37,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z6,z16])],[(0,[z0,z2,z4,z38,z5,z23,z14]),(0,[z0,z2,z4,z5,z6,z39,z14]),(1,[z0,z40,z4,z5,z41,z14]),(0,[z0,z2,z42,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z43,z5,z6]),(0,[z0,z2,z4,z5,z24,z24,z14])],[(0,[z12,z0,z2,z4,z5,z6,z30])],[(0,[z0,z44,z4,z5,z45,z6,z14]),(0,[z0,z2,z4,z5,z6,z30,z46])],[(0,[z0,z2,z4,z5,z6,z47,z14]),(0,[z0,z2,z4,z5,z48,z23,z14]),(0,[z35,z0,z2,z9,z4,z5,z6])],[(0,[z49,z0,z44,z4,z5,z6,z14]),(0,[z50,z0,z2,z51,z5,z6,z14]),(0,[z33,z0,z2,z52,z4,z5,z14]),(0,[z0,z2,z53,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z54,z14]),(1,[z55,z0,z2,z4,z24,z14])],[(1,[z0,z2,z56,z5,z6,z14]),(0,[z0,z13,z40,z2,z4,z5,z14]),(0,[z0,z2,z57,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z58,z14]),(0,[z59,z0,z2,z4,z5,z6,z14])],[(0,[z0,z60,z2,z3,z4,z5,z6]),(0,[z0,z2,z52,z4,z5,z23,z14]),(1,[z0,z2,z4,z5,z61,z14])]],
   [[(1,[z0,z2,z4,z5,z62,z14])],[(0,[z0,z2,z3,z4,z5,z6,z63])],[(0,[z0,z2,z4,z5,z6,z64,z14]),(0,[z65,z0,z2,z4,z5,z6,z14])],[(0,[z0,z13,z2,z4,z5,z36,z14]),(0,[z0,z13,z2,z4,z5,z8,z14]),(0,[z0,z2,z4,z5,z24,z14,z66]),(0,[z0,z2,z4,z5,z67,z6,z14])],[(0,[z0,z68,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z69]),(0,[z0,z2,z4,z5,z70,z6,z14]),(0,[z0,z2,z4,z5,z71,z6,z14])],[(0,[z49,z35,z0,z4,z5,z6,z14]),(1,[z0,z4,z72,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z73]),(0,[z0,z2,z74,z4,z5,z6,z30]),(0,[z0,z2,z4,z75,z5,z6,z76]),(0,[z0,z2,z77,z4,z5,z24,z14])],[(0,[z0,z2,z3,z4,z5,z34,z6]),(0,[z0,z78,z2,z4,z5,z6,z14]),(0,[z0,z79,z80,z2,z4,z5,z14]),(0,[z0,z2,z9,z9,z4,z5,z6]),(0,[z0,z2,z81,z4,z5,z6,z14])],[],[(0,[z0,z2,z4,z82,z5,z6,z14])],[(0,[z0,z83,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z84,z6,z14]),(0,[z0,z1,z2,z4,z5,z6,z16]),(0,[z0,z13,z2,z2,z4,z5,z14])],[(0,[z26,z0,z2,z4,z48,z6,z14]),(0,[z85,z0,z2,z4,z5,z6,z14]),(1,[z0,z86,z44,z5,z6,z14]),(0,[z0,z13,z2,z4,z5,z87,z14])],[(0,[z0,z2,z4,z88,z5,z6,z14]),(1,[z0,z2,z4,z5,z89,z6]),(0,[z0,z2,z4,z5,z90,z6,z14])],[(0,[z0,z79,z40,z2,z4,z5,z14]),(0,[z0,z91,z13,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z24,z92,z14]),(1,[z0,z2,z4,z5,z93,z14]),(0,[z0,z2,z4,z75,z5,z6,z16]),(0,[z0,z2,z4,z5,z94,z23,z14])],[(0,[z0,z95,z2,z4,z5,z6,z14]),(1,[z0,z40,z2,z4,z5,z16]),(0,[z0,z2,z4,z5,z24,z14,z30])],[(1,[z0,z2,z4,z5,z96,z14]),(0,[z0,z2,z4,z5,z6,z14,z97])],[(0,[z35,z98,z0,z2,z5,z6,z14]),(0,[z0,z1,z2,z4,z45,z6,z14]),(0,[z0,z13,z2,z99,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z100,z30])]],
   [[(0,[z101,z0,z2,z4,z5,z6,z73]),(0,[z0,z2,z9,z4,z5,z6,z63]),(0,[z0,z2,z4,z5,z6,z102,z14]),(0,[z0,z2,z4,z5,z5,z24,z14]),(0,[z0,z27,z2,z4,z43,z6,z14]),(0,[z0,z103,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z104,z5,z6,z14]),(0,[z35,z0,z2,z82,z5,z6,z14])],[(0,[z49,z0,z105,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z106]),(0,[z0,z2,z4,z107,z5,z23,z14])],[(0,[z12,z0,z2,z4,z5,z24,z14]),(0,[z98,z2,z51,z4,z5,z6,z14]),(0,[z98,z0,z86,z2,z5,z6,z14]),(0,[z28,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z66,z30])],[(0,[z0,z2,z4,z5,z34,z8,z14]),(0,[z0,z86,z2,z4,z5,z6,z64])],[(0,[z0,z40,z2,z74,z4,z5,z14]),(1,[z0,z13,z4,z5,z87,z14]),(0,[z108,z0,z2,z4,z5,z23,z14])],[(0,[z0,z2,z109,z4,z5,z6,z14])],[(0,[z0,z1,z2,z9,z4,z5,z6]),(0,[z0,z13,z2,z4,z5,z110,z14]),(0,[z0,z60,z2,z4,z5,z6,z16]),(0,[z0,z111,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z112,z6,z14]),(0,[z0,z2,z4,z5,z92,z14,z113]),(0,[z0,z2,z99,z4,z36,z6,z14]),(0,[z0,z2,z4,z5,z6,z114,z14])],[(0,[z0,z2,z4,z38,z5,z6,z16]),(0,[z0,z115,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z23,z23,z14]),(0,[z0,z116,z2,z4,z5,z6,z16]),(0,[z0,z2,z4,z5,z6,z14,z117])],[(0,[z0,z118,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z16,z29])],[(0,[z119,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z120,z6,z14]),(0,[z0,z2,z4,z43,z5,z121,z14])],[(0,[z0,z2,z51,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z6,z122,z14]),(0,[z0,z13,z2,z4,z5,z14,z73]),(0,[z0,z86,z2,z44,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z123]),(0,[z0,z27,z2,z4,z5,z61,z14])],[(0,[z0,z2,z4,z5,z124,z6,z14]),(0,[z0,z2,z9,z5,z6,z14,z125])],[(0,[z0,z2,z4,z126,z5,z6,z30]),(0,[z0,z2,z4,z5,z87,z6,z30])],[(0,[z0,z2,z4,z5,z127,z6,z128]),(0,[z101,z0,z40,z2,z4,z5,z14]),(0,[z0,z2,z52,z4,z5,z6,z16]),(1,[z0,z2,z4,z5,z110,z10])]],
   [[(0,[z0,z129,z13,z2,z4,z5,z14]),(0,[z0,z2,z99,z4,z5,z6,z30]),(0,[z0,z2,z130,z4,z5,z23,z14])],[(0,[z131,z0,z1,z2,z4,z6,z14]),(1,[z0,z2,z4,z5,z6,z132]),(0,[z0,z2,z4,z5,z6,z14,z133])],[(0,[z50,z0,z2,z126,z5,z6,z14]),(0,[z33,z0,z2,z4,z5,z6,z14]),(0,[z0,z134,z40,z2,z4,z5,z14]),(0,[z0,z2,z4,z135,z5,z6,z14])],[(0,[z0,z2,z4,z136,z5,z6,z14]),(0,[z0,z2,z9,z3,z4,z5,z6])],[(0,[z0,z2,z4,z5,z137,z128,z14]),(0,[z0,z1,z2,z4,z5,z6,z18]),(0,[z138,z0,z40,z2,z4,z5,z14]),(0,[z0,z139,z2,z4,z5,z6,z14])],[(0,[z98,z0,z13,z2,z4,z5,z14]),(0,[z0,z140,z2,z4,z5,z23,z14]),(0,[z0,z2,z4,z5,z94,z6,z10])],[],[(0,[z0,z2,z4,z5,z6,z14,z141]),(0,[z26,z0,z2,z4,z5,z23,z14]),(0,[z28,z0,z60,z2,z4,z5,z6]),(0,[z0,z2,z142,z4,z5,z6,z14]),(0,[z0,z80,z2,z4,z5,z6,z14]),(0,[z143,z0,z2,z4,z5,z6,z14]),(1,[z0,z2,z144,z4,z5,z6])],[(0,[z0,z2,z4,z5,z145,z6,z14]),(0,[z0,z2,z4,z5,z146,z14,z73])],[(0,[z147,z0,z2,z4,z5,z6,z14]),(0,[z0,z13,z2,z4,z43,z5,z14]),(0,[z0,z2,z52,z4,z5,z137,z14]),(0,[z0,z2,z4,z148,z5,z6,z14]),(1,[z0,z2,z3,z5,z6,z149])],[(0,[z0,z2,z4,z5,z150,z6,z14]),(0,[z35,z0,z13,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z24,z63,z14]),(0,[z151,z0,z2,z4,z5,z6,z14])],[(0,[z12,z0,z44,z4,z5,z6,z14]),(0,[z152,z0,z2,z4,z5,z6,z14])],[(0,[z50,z0,z2,z4,z5,z6,z14]),(0,[z98,z0,z2,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z153,z6,z14]),(0,[z0,z154,z2,z4,z5,z6,z14]),(0,[z155,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z156,z4,z5,z6,z14]),(0,[z0,z2,z3,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z6,z16,z10]),(0,[z0,z2,z4,z5,z94,z6,z16])],[(0,[z0,z157,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z158,z5,z6,z14]),(0,[z0,z159,z2,z4,z5,z6,z14]),(0,[z0,z160,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z30,z161])],[(1,[z49,z105,z4,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z137,z14]),(0,[z0,z2,z162,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z163,z14])],[(0,[z0,z164,z2,z4,z5,z24,z14]),(0,[z15,z0,z13,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z165,z6,z14]),(0,[z0,z40,z2,z4,z107,z5,z14]),(1,[z0,z40,z2,z9,z4,z5]),(1,[z0,z2,z4,z5,z6,z166])]],
   [[(0,[z0,z2,z167,z168,z5,z6,z14]),(0,[z0,z2,z169,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z170,z14])],[(0,[z171,z0,z2,z4,z5,z6,z14]),(0,[z26,z0,z80,z2,z4,z6,z14]),(0,[z35,z0,z2,z4,z5,z6,z30]),(0,[z0,z1,z2,z4,z5,z62,z14]),(0,[z0,z27,z13,z2,z4,z5,z14]),(0,[z0,z172,z2,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z6,z173]),(1,[z0,z2,z4,z5,z174,z14])],[(0,[z0,z175,z2,z4,z5,z6,z14]),(0,[z138,z0,z2,z4,z5,z6,z14]),(0,[z0,z40,z2,z9,z4,z5,z6]),(0,[z0,z2,z4,z5,z176,z6,z14]),(0,[z0,z2,z4,z107,z5,z6,z16]),(0,[z0,z2,z177,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z178,z6,z14]),(0,[z55,z0,z2,z4,z24,z6,z14]),(0,[z0,z2,z4,z5,z179,z6,z30])],[(0,[z0,z2,z4,z5,z180,z6,z14]),(0,[z0,z2,z4,z5,z6,z16,z16]),(0,[z0,z2,z4,z5,z6,z16,z181])],[(0,[z0,z2,z4,z5,z6,z41,z16]),(1,[z0,z2,z4,z5,z182,z14]),(0,[z183,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z51,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z6,z184,z14]),(0,[z0,z2,z4,z185,z5,z6,z14]),(0,[z0,z186,z2,z4,z5,z6,z14]),(0,[z187,z0,z2,z4,z5,z6,z14])],[(0,[z131,z0,z2,z4,z48,z6,z14]),(0,[z15,z0,z2,z4,z5,z6,z30]),(0,[z0,z13,z2,z9,z4,z5,z14]),(0,[z0,z4,z107,z5,z188,z6,z14])],[(0,[z0,z2,z4,z126,z5,z24,z14]),(0,[z0,z2,z4,z5,z6,z189,z14]),(0,[z0,z2,z168,z5,z190,z6,z14]),(0,[z0,z2,z191,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z192,z14])],[(0,[z0,z193,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z194,z14]),(0,[z0,z27,z2,z4,z5,z6,z30])],[(1,[z0,z2,z4,z5,z6,z195]),(0,[z0,z2,z99,z4,z5,z24,z14])],[(0,[z33,z0,z2,z4,z5,z128,z14]),(0,[z0,z2,z4,z5,z196,z6,z14]),(0,[z197,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z3,z4,z107,z5,z6]),(0,[z0,z2,z4,z5,z6,z14,z100]),(0,[z0,z2,z4,z43,z5,z6,z16])],[(0,[z55,z0,z40,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z89,z36,z6]),(0,[z0,z2,z77,z4,z5,z6,z14])],[(0,[z0,z2,z4,z198,z5,z6,z14]),(0,[z199,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z200,z4,z5,z6,z14])],[],[(0,[z0,z13,z4,z5,z87,z6,z14]),(0,[z0,z2,z4,z5,z23,z14,z201])],[(0,[z0,z2,z4,z5,z202,z6,z14]),(0,[z0,z2,z4,z5,z6,z203,z14])]],
   [[(0,[z12,z0,z105,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z204,z14]),(0,[z0,z60,z4,z5,z6,z92,z14]),(0,[z0,z2,z4,z5,z205,z6,z16])],[(0,[z101,z0,z2,z4,z5,z94,z6]),(0,[z28,z2,z4,z5,z6,z29,z14]),(0,[z0,z2,z206,z4,z5,z6,z14]),(1,[z0,z2,z9,z3,z5,z6])],[(0,[z0,z2,z207,z4,z5,z6,z14]),(0,[z35,z0,z4,z5,z45,z6,z14]),(0,[z0,z2,z208,z9,z4,z5,z6])],[(0,[z2,z51,z4,z126,z5,z6,z14]),(0,[z209,z0,z2,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z210,z14]),(0,[z0,z2,z4,z168,z5,z6,z16])],[(0,[z0,z2,z211,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z94,z6,z63])],[(0,[z0,z2,z4,z5,z212,z6,z14]),(0,[z98,z0,z2,z4,z5,z24,z14]),(0,[z0,z13,z2,z4,z5,z34,z14]),(0,[z0,z2,z4,z5,z6,z14,z213])],[(0,[z12,z0,z2,z4,z5,z214,z14]),(0,[z0,z215,z2,z4,z5,z6,z14])],[(0,[z0,z40,z2,z4,z5,z23,z14])],[(0,[z0,z2,z216,z4,z5,z6,z14])],[(0,[z0,z44,z4,z82,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z217,z14]),(0,[z55,z0,z2,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z6,z218])],[],[(0,[z219,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z220]),(0,[z0,z2,z4,z5,z179,z24,z14])],[(0,[z98,z0,z2,z51,z5,z6,z14]),(0,[z0,z2,z4,z5,z221,z6,z14]),(0,[z0,z4,z5,z6,z222,z8,z14])],[(0,[z0,z2,z56,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z223]),(0,[z0,z2,z4,z5,z224,z6,z14]),(0,[z0,z40,z4,z5,z6,z41,z14]),(0,[z0,z225,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z226,z6,z14]),(0,[z131,z0,z2,z4,z5,z6,z227]),(0,[z0,z115,z40,z2,z4,z5,z14])],[(0,[z15,z0,z2,z4,z5,z24,z14]),(0,[z228,z0,z2,z4,z5,z6,z14]),(0,[z0,z40,z2,z3,z4,z5,z6])]],
   [[(0,[z49,z0,z40,z2,z4,z5,z14]),(0,[z0,z157,z2,z105,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z14,z229]),(0,[z0,z2,z230,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z231,z45,z14]),(1,[z0,z40,z2,z4,z5,z30]),(0,[z0,z60,z2,z4,z5,z6,z66]),(0,[z0,z2,z5,z6,z232,z14,z66]),(0,[z55,z0,z2,z4,z5,z6,z233])],[(0,[z0,z27,z2,z4,z5,z24,z14])],[(0,[z0,z2,z234,z4,z5,z6,z14]),(0,[z0,z1,z2,z4,z5,z6,z132]),(0,[z0,z2,z4,z235,z5,z6,z14]),(0,[z0,z2,z4,z5,z110,z8,z14]),(0,[z0,z2,z4,z5,z236,z23,z14]),(0,[z0,z2,z4,z5,z237,z6,z14])],[(1,[z12,z164,z4,z5,z6,z14]),(0,[z131,z0,z2,z4,z5,z23,z14]),(0,[z0,z238,z2,z4,z5,z6,z14]),(0,[z0,z13,z2,z3,z4,z5,z14]),(0,[z0,z2,z4,z5,z110,z6,z92])],[(0,[z0,z40,z2,z4,z82,z5,z14]),(1,[z0,z2,z4,z5,z6,z239])],[(0,[z26,z0,z2,z9,z4,z5,z6]),(0,[z0,z2,z4,z5,z240,z6,z14])],[(0,[z0,z2,z241,z4,z5,z6,z14])],[(0,[z0,z2,z4,z242,z5,z6,z14]),(0,[z33,z0,z40,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z29,z14]),(1,[z0,z13,z2,z4,z5,z14])],[(0,[z131,z0,z243,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z34,z6])],[(0,[z0,z2,z4,z5,z6,z244,z14]),(0,[z0,z2,z245,z4,z5,z6,z14])],[(0,[z0,z60,z2,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z6,z76,z14])],[],[(0,[z0,z246,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z247,z5,z6,z14]),(0,[z248,z0,z2,z4,z5,z6,z14])],[(0,[z131,z0,z80,z2,z4,z6,z14]),(0,[z249,z0,z2,z4,z5,z6,z14]),(0,[z0,z86,z2,z4,z5,z6,z250]),(0,[z0,z2,z4,z5,z6,z14,z250])],[(0,[z49,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z126,z5,z36,z6,z14]),(0,[z0,z2,z251,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z92,z29]),(1,[z0,z2,z4,z5,z6,z30])],[(0,[z0,z2,z4,z5,z48,z6,z16]),(0,[z0,z2,z4,z5,z252,z6,z14])]],
   [[(0,[z0,z253,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z23,z254,z14]),(0,[z0,z2,z4,z5,z6,z255,z30]),(0,[z0,z256,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z257,z5,z6,z14]),(0,[z50,z0,z40,z2,z4,z5,z14]),(0,[z0,z2,z4,z258,z5,z6,z14]),(0,[z0,z2,z74,z4,z5,z24,z14])],[],[(0,[z259,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z260,z5,z6,z14]),(0,[z0,z2,z4,z5,z261,z6,z14]),(1,[z0,z2,z4,z5,z90,z14])],[(0,[z262,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z263,z14]),(1,[z0,z40,z44,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z14,z264])],[(0,[z0,z164,z2,z4,z5,z6,z14]),(0,[z131,z0,z2,z265,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z266,z14]),(1,[z0,z2,z4,z5,z267,z14]),(0,[z0,z2,z3,z4,z5,z6,z66]),(0,[z0,z2,z4,z5,z6,z268,z14]),(0,[z0,z2,z4,z5,z269,z6,z14]),(0,[z0,z2,z4,z5,z6,z125,z30]),(0,[z270,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z271,z5,z6]),(0,[z272,z0,z2,z4,z5,z23,z14])],[(0,[z0,z2,z4,z5,z273,z6,z14]),(0,[z0,z2,z274,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z275,z14])],[(1,[z0,z2,z4,z5,z214,z14]),(0,[z28,z0,z13,z2,z4,z5,z14]),(0,[z0,z2,z44,z4,z5,z203,z14]),(0,[z0,z40,z2,z4,z5,z6,z16]),(0,[z0,z13,z60,z2,z4,z5,z14]),(0,[z55,z0,z2,z4,z75,z6,z14]),(0,[z0,z2,z276,z4,z5,z6,z14])],[],[(0,[z277,z0,z2,z4,z5,z6,z14]),(0,[z0,z278,z2,z4,z5,z6,z14]),(0,[z0,z2,z52,z5,z6,z8,z14])],[(0,[z0,z279,z2,z105,z4,z6,z14]),(1,[z0,z2,z4,z5,z280,z14]),(0,[z0,z2,z4,z5,z281,z6,z14])],[(0,[z0,z2,z4,z282,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z232,z14]),(0,[z0,z2,z4,z5,z137,z6,z163])],[],[(0,[z0,z2,z4,z126,z5,z6,z14])],[(0,[z0,z283,z2,z4,z5,z6,z14]),(0,[z28,z0,z2,z4,z5,z6,z30]),(0,[z0,z13,z2,z4,z5,z29,z14])],[(0,[z35,z0,z80,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z24,z149,z14])]],
   [[(1,[z0,z2,z4,z5,z6,z263]),(0,[z33,z0,z2,z4,z5,z110,z14]),(0,[z0,z2,z4,z5,z24,z87,z14]),(0,[z0,z284,z2,z4,z5,z6,z30])],[(0,[z98,z0,z2,z126,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z285,z14]),(0,[z0,z2,z4,z5,z6,z14,z286])],[(1,[z0,z2,z109,z5,z6,z14]),(0,[z26,z0,z2,z3,z4,z5,z6]),(0,[z0,z287,z2,z4,z5,z6,z14]),(0,[z0,z80,z2,z4,z168,z6,z14]),(1,[z0,z40,z2,z3,z4,z5]),(0,[z0,z2,z4,z5,z6,z166,z14]),(0,[z0,z2,z4,z5,z24,z6,z14])],[(0,[z288,z0,z2,z4,z5,z6,z14]),(1,[z15,z2,z4,z5,z128,z14]),(0,[z0,z60,z2,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z6,z289,z14])],[(0,[z0,z2,z4,z5,z6,z290,z14]),(0,[z0,z2,z9,z4,z5,z6,z66]),(0,[z0,z2,z291,z9,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z90,z14])],[(0,[z0,z2,z292,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z293,z6,z14]),(0,[z0,z2,z4,z107,z5,z6,z30])],[(0,[z0,z129,z2,z4,z5,z6,z14]),(0,[z2,z4,z5,z6,z29,z14,z73]),(0,[z0,z2,z294,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z16,z30])],[(0,[z0,z2,z295,z4,z5,z6,z14]),(0,[z0,z296,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z41,z30]),(0,[z0,z2,z4,z5,z6,z92,z16]),(1,[z0,z2,z4,z5,z24,z14])],[(1,[z0,z2,z297,z4,z5,z6]),(0,[z0,z2,z4,z5,z298,z14,z66])],[(0,[z0,z2,z4,z5,z299,z6,z14])],[(0,[z0,z2,z4,z38,z5,z6,z195]),(0,[z0,z2,z300,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z23,z14])],[(0,[z98,z0,z2,z4,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z48,z14])],[(0,[z301,z0,z2,z4,z5,z6,z14]),(0,[z131,z0,z2,z4,z5,z302,z14]),(0,[z0,z303,z2,z4,z5,z6,z14]),(0,[z304,z0,z2,z4,z5,z6,z14]),(1,[z0,z2,z305,z4,z5,z6]),(0,[z0,z2,z4,z306,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z307]),(0,[z0,z2,z3,z4,z5,z137,z6])],[(0,[z308,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z309,z5,z6,z14]),(0,[z0,z2,z4,z43,z5,z6,z30])],[(0,[z0,z2,z4,z310,z5,z6,z14]),(0,[z0,z2,z4,z5,z128,z8,z14]),(0,[z0,z2,z9,z4,z5,z6,z30])],[(0,[z0,z2,z4,z5,z311,z6,z14]),(0,[z0,z312,z2,z4,z5,z6,z14]),(0,[z0,z2,z5,z137,z6,z8,z14]),(1,[z0,z2,z4,z5,z6,z313])]],
   [[(0,[z15,z0,z2,z4,z5,z63,z14]),(0,[z0,z2,z314,z4,z82,z5,z14]),(0,[z0,z2,z315,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z173,z14]),(0,[z0,z2,z4,z5,z6,z222,z14]),(0,[z0,z2,z4,z5,z6,z316,z14])],[(0,[z131,z0,z2,z9,z4,z5,z6]),(0,[z317,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z318,z6,z14])],[(0,[z0,z4,z168,z5,z45,z6,z14]),(0,[z0,z2,z4,z5,z45,z23,z14]),(1,[z0,z2,z4,z5,z6,z319]),(0,[z0,z2,z320,z4,z5,z6,z14])],[(0,[z0,z2,z99,z51,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z321])],[],[(0,[z0,z2,z305,z4,z82,z5,z6]),(0,[z0,z2,z4,z5,z6,z14,z322]),(0,[z0,z2,z4,z5,z6,z14,z113]),(0,[z0,z323,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z43,z5,z275,z14])],[(0,[z0,z2,z4,z168,z5,z6,z30]),(0,[z0,z40,z2,z4,z5,z324,z14]),(0,[z0,z2,z325,z4,z5,z6,z14])],[(0,[z28,z0,z115,z2,z4,z5,z6]),(0,[z28,z0,z2,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z24,z14,z125])],[(0,[z0,z243,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z137,z34,z14]),(0,[z0,z1,z13,z2,z4,z5,z14]),(0,[z0,z2,z3,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z326,z6,z14])],[(0,[z12,z0,z2,z4,z5,z327,z14]),(0,[z0,z2,z4,z5,z6,z14,z328]),(0,[z0,z2,z4,z5,z5,z6,z14]),(0,[z0,z13,z2,z4,z5,z166,z14])],[(0,[z26,z0,z2,z4,z5,z6,z16]),(0,[z0,z2,z4,z5,z24,z128,z14])],[(0,[z26,z0,z2,z99,z4,z6,z14]),(0,[z0,z2,z99,z4,z107,z6,z14]),(0,[z0,z2,z4,z107,z5,z174,z14]),(0,[z0,z2,z9,z4,z5,z137,z6]),(0,[z329,z0,z2,z4,z5,z24,z14])],[(0,[z12,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z107,z5,z6])],[(0,[z35,z0,z2,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z6,z330,z14]),(0,[z0,z2,z4,z331,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z14,z10]),(0,[z0,z2,z4,z5,z332,z6,z14]),(0,[z0,z2,z4,z5,z6,z233,z14])],[(0,[z50,z35,z0,z2,z5,z6,z14]),(0,[z0,z40,z2,z4,z333,z5,z14])],[(0,[z0,z334,z2,z4,z5,z6,z14]),(0,[z0,z2,z297,z4,z82,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z335,z6,z14])]],
   [[(0,[z0,z40,z2,z4,z5,z45,z14]),(0,[z0,z2,z4,z5,z6,z336,z14])],[(0,[z0,z13,z2,z4,z5,z23,z14]),(0,[z0,z2,z4,z5,z6,z337,z30])],[(0,[z0,z40,z2,z51,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z14,z338]),(0,[z0,z2,z4,z5,z6,z14,z339]),(1,[z0,z2,z4,z5,z6,z340]),(1,[z0,z2,z4,z5,z341,z14]),(0,[z0,z2,z4,z75,z5,z6,z30])],[(0,[z0,z2,z4,z342,z5,z6,z14]),(1,[z0,z2,z314,z4,z5,z14]),(0,[z0,z40,z2,z4,z5,z41,z14]),(0,[z0,z343,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z6,z344,z14]),(0,[z0,z2,z4,z5,z6,z16,z345])],[(0,[z0,z2,z4,z5,z6,z14,z346]),(0,[z0,z2,z4,z5,z6,z63,z16])],[(0,[z0,z2,z4,z43,z5,z24,z14])],[(0,[z0,z40,z2,z4,z38,z5,z14]),(0,[z0,z115,z2,z4,z5,z6,z92]),(0,[z0,z2,z347,z99,z4,z5,z6]),(0,[z0,z2,z74,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z348,z23,z14]),(0,[z0,z2,z4,z5,z24,z349,z14]),(0,[z350,z0,z2,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z6,z16,z351])],[],[],[(0,[z0,z2,z4,z5,z70,z14,z73]),(0,[z0,z2,z4,z5,z352,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z255])],[(0,[z0,z2,z3,z4,z5,z45,z6]),(0,[z0,z2,z4,z5,z217,z6,z14]),(0,[z0,z4,z5,z87,z6,z41,z14])],[(0,[z0,z40,z86,z2,z4,z5,z14]),(0,[z353,z0,z2,z4,z5,z23,z14]),(0,[z0,z2,z4,z5,z205,z24,z14])],[(0,[z354,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z355,z4,z5,z6,z14])],[(0,[z131,z0,z2,z3,z4,z5,z6]),(0,[z33,z0,z2,z4,z5,z34,z14]),(0,[z0,z2,z4,z5,z6,z14,z356])],[(0,[z0,z2,z4,z38,z5,z6,z30]),(1,[z0,z2,z4,z5,z6,z64]),(0,[z0,z2,z4,z168,z5,z24,z14]),(0,[z357,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z14,z201])]],
   [[(0,[z0,z86,z2,z99,z5,z6,z14]),(0,[z0,z1,z4,z5,z45,z6,z14]),(0,[z0,z358,z2,z4,z5,z6,z14])],[(0,[z0,z40,z2,z4,z168,z5,z14]),(1,[z0,z2,z5,z6,z232,z14]),(0,[z0,z2,z4,z5,z93,z6,z14]),(0,[z0,z2,z359,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z48,z6,z30]),(0,[z0,z2,z4,z5,z34,z23,z14]),(0,[z0,z2,z3,z4,z82,z5,z6]),(0,[z0,z2,z44,z4,z5,z23,z14]),(0,[z0,z2,z4,z5,z45,z6,z16]),(0,[z0,z13,z2,z74,z4,z5,z14]),(0,[z0,z2,z4,z5,z23,z14,z10])],[(0,[z0,z2,z4,z5,z6,z302,z14]),(0,[z15,z0,z2,z52,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z14,z360])],[(0,[z0,z2,z4,z5,z6,z361,z14]),(0,[z0,z2,z4,z5,z298,z6,z14])],[(0,[z362,z0,z2,z4,z5,z6,z14]),(0,[z0,z363,z2,z4,z5,z6,z14]),(0,[z0,z91,z2,z4,z5,z6,z14]),(0,[z0,z2,z52,z4,z5,z6,z30])],[(0,[z0,z2,z3,z4,z5,z6,z125]),(0,[z0,z2,z4,z5,z63,z14,z10])],[(0,[z0,z2,z4,z5,z6,z14,z364]),(0,[z0,z287,z40,z2,z4,z5,z14])],[(0,[z0,z2,z4,z365,z5,z6,z14]),(0,[z0,z2,z56,z105,z5,z6,z14]),(0,[z0,z2,z99,z126,z5,z6,z14]),(0,[z0,z1,z2,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z23,z41,z14]),(0,[z0,z2,z4,z5,z94,z6,z66])],[(0,[z366,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z107,z5,z36,z6,z14])],[(0,[z0,z2,z4,z367,z5,z6,z14]),(0,[z0,z2,z4,z5,z368,z6,z14]),(0,[z0,z40,z2,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z6,z239,z14])],[(0,[z0,z2,z4,z369,z5,z6,z14]),(0,[z0,z2,z297,z4,z5,z6,z14]),(0,[z0,z370,z2,z4,z5,z6,z14]),(0,[z371,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z75,z5,z24,z14])],[(0,[z0,z2,z4,z5,z24,z8,z14])],[(1,[z0,z2,z4,z5,z6,z14])],[(0,[z0,z372,z2,z4,z5,z6,z14]),(0,[z0,z2,z51,z4,z5,z6,z14]),(0,[z373,z0,z2,z4,z5,z6,z14]),(1,[z0,z86,z2,z9,z5,z6]),(0,[z0,z2,z4,z168,z5,z210,z14]),(0,[z0,z134,z2,z99,z5,z6,z14]),(0,[z0,z2,z4,z107,z5,z6,z239])],[(0,[z374,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z375,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z231,z14]),(0,[z0,z2,z4,z5,z6,z16,z66]),(0,[z0,z2,z4,z5,z376,z6,z14])]],
   [[(0,[z98,z0,z40,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z87,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z377])],[(0,[z0,z2,z9,z4,z82,z5,z6]),(0,[z304,z0,z40,z2,z4,z5,z14])],[(0,[z101,z0,z2,z4,z5,z23,z14]),(1,[z0,z2,z4,z5,z378,z14]),(0,[z0,z4,z5,z6,z92,z14,z66]),(0,[z0,z2,z99,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z94,z6,z30])],[(0,[z0,z379,z2,z4,z5,z23,z14])],[(1,[z0,z2,z4,z5,z6,z233])],[(0,[z0,z40,z164,z2,z4,z5,z14]),(0,[z380,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z381,z3,z4,z5,z6]),(0,[z0,z382,z2,z4,z5,z24,z14])],[(0,[z131,z0,z2,z4,z5,z6,z16])],[(0,[z0,z2,z105,z4,z5,z23,z14]),(0,[z131,z0,z2,z99,z4,z6,z14]),(0,[z0,z2,z383,z4,z5,z6,z14]),(0,[z0,z2,z384,z4,z5,z6,z14]),(0,[z0,z40,z2,z4,z75,z5,z14]),(0,[z0,z2,z4,z5,z36,z23,z14])],[(0,[z385,z0,z2,z4,z5,z6,z14]),(0,[z386,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z38,z5,z24,z14]),(0,[z0,z2,z4,z5,z6,z14,z387]),(0,[z35,z0,z40,z4,z5,z6,z14]),(0,[z0,z2,z388,z4,z5,z6,z14]),(0,[z0,z2,z144,z4,z5,z6,z16])],[(0,[z101,z0,z2,z4,z5,z6,z29]),(0,[z0,z2,z4,z5,z6,z324,z14])],[(0,[z0,z2,z4,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z389,z14]),(0,[z15,z0,z40,z2,z4,z5,z14]),(0,[z0,z115,z60,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z92,z30])],[(0,[z0,z2,z4,z5,z48,z24,z14]),(0,[z0,z13,z2,z4,z5,z137,z14])],[(0,[z0,z27,z40,z2,z4,z5,z14]),(0,[z0,z13,z2,z4,z107,z5,z14]),(0,[z0,z2,z4,z5,z6,z14,z390])],[],[(0,[z391,z0,z2,z4,z5,z6,z14]),(0,[z0,z134,z2,z4,z5,z6,z377]),(0,[z0,z2,z52,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z137,z6,z392]),(0,[z0,z2,z3,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z393,z30])],[(0,[z0,z13,z2,z9,z4,z5,z6]),(0,[z0,z2,z394,z4,z5,z6,z14]),(0,[z0,z284,z2,z4,z5,z6,z14])]],
   [[],[(0,[z12,z0,z40,z2,z4,z5,z14]),(0,[z101,z0,z2,z4,z5,z110,z6]),(0,[z0,z2,z4,z5,z6,z254,z14]),(0,[z395,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z44,z4,z5,z6,z16]),(0,[z0,z2,z4,z5,z6,z62,z14]),(0,[z0,z2,z4,z5,z396,z6,z14]),(0,[z0,z397,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z341,z14,z66]),(0,[z0,z2,z3,z4,z75,z5,z6])],[(0,[z0,z2,z4,z5,z6,z398,z14]),(0,[z35,z0,z2,z4,z5,z6,z14])],[(0,[z0,z140,z13,z2,z4,z5,z14]),(0,[z0,z399,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z179,z6,z14])],[(1,[z101,z2,z4,z5,z6,z73]),(0,[z0,z2,z4,z5,z24,z14,z73]),(0,[z0,z2,z4,z5,z6,z14,z400])],[(0,[z26,z0,z13,z2,z4,z5,z14]),(0,[z0,z2,z4,z401,z5,z6,z14])],[(0,[z35,z12,z0,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z402,z14]),(1,[z0,z2,z4,z5,z403,z14]),(0,[z0,z86,z2,z9,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z94,z14]),(0,[z0,z404,z4,z107,z5,z6,z14])],[(0,[z15,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z150,z6,z128])],[(0,[z0,z2,z3,z4,z5,z48,z6])],[(0,[z0,z2,z4,z5,z214,z6,z14]),(0,[z353,z0,z2,z9,z4,z5,z6]),(0,[z0,z27,z2,z4,z5,z6,z14])],[(0,[z49,z12,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z227,z14]),(0,[z0,z2,z4,z405,z5,z6,z14]),(0,[z0,z2,z9,z4,z135,z5,z6]),(0,[z0,z2,z4,z5,z94,z24,z14]),(0,[z406,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z216,z4,z126,z6,z14])],[(0,[z26,z0,z2,z4,z5,z6,z30]),(0,[z0,z2,z4,z407,z5,z6,z14]),(0,[z0,z1,z80,z4,z5,z6,z14]),(0,[z0,z408,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z6,z30,z264])],[(0,[z171,z0,z2,z105,z5,z6,z14]),(0,[z0,z2,z4,z409,z5,z6,z14]),(1,[z0,z115,z4,z5,z6,z66])]],
   [[(0,[z0,z2,z4,z82,z5,z23,z14]),(0,[z0,z2,z4,z168,z5,z267,z14])],[(0,[z0,z2,z4,z5,z6,z410,z14]),(0,[z0,z2,z411,z4,z5,z6,z14]),(0,[z0,z2,z4,z107,z5,z24,z14])],[(1,[z0,z2,z4,z5,z6,z69]),(0,[z0,z2,z4,z5,z412,z6,z14])],[(0,[z15,z0,z2,z4,z5,z110,z14]),(0,[z35,z0,z4,z82,z5,z6,z14]),(0,[z0,z2,z413,z4,z5,z6,z14])],[(0,[z0,z86,z2,z5,z6,z149,z14]),(0,[z0,z2,z4,z5,z137,z23,z14]),(0,[z0,z2,z4,z5,z6,z14,z392]),(0,[z0,z414,z2,z4,z5,z6,z14])],[(1,[z0,z2,z4,z5,z70,z14]),(0,[z0,z40,z2,z4,z5,z16,z14]),(0,[z0,z2,z4,z5,z415,z6,z14]),(0,[z0,z2,z4,z5,z6,z416,z14]),(0,[z0,z2,z9,z4,z5,z417,z6])],[],[(0,[z0,z2,z105,z4,z5,z6,z16]),(0,[z418,z0,z13,z2,z4,z5,z14]),(0,[z419,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z36,z6,z16])],[(0,[z259,z0,z4,z126,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z63,z30])],[(0,[z0,z2,z4,z5,z6,z420,z14]),(0,[z101,z2,z4,z5,z6,z14,z73]),(0,[z0,z2,z4,z5,z6,z14,z421]),(0,[z0,z2,z4,z5,z422,z6,z14])],[(0,[z0,z40,z2,z4,z126,z5,z14]),(0,[z0,z2,z4,z5,z423,z6,z14]),(0,[z0,z2,z4,z5,z6,z149,z16])],[(0,[z0,z40,z44,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z424,z14]),(0,[z0,z2,z347,z3,z4,z5,z6])],[(0,[z0,z13,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z425,z6,z14])],[(1,[z0,z2,z4,z6,z16,z30])],[(0,[z0,z1,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z280,z6,z14]),(0,[z0,z2,z4,z5,z188,z6,z14]),(0,[z0,z2,z3,z394,z4,z5,z6])]],
   [[(1,[z259,z0,z4,z5,z6,z14]),(0,[z0,z2,z3,z51,z4,z5,z6]),(0,[z15,z0,z2,z4,z5,z128,z14]),(0,[z101,z0,z2,z9,z4,z5,z6]),(0,[z0,z2,z426,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z427,z6,z14]),(0,[z0,z2,z4,z5,z110,z23,z14]),(0,[z0,z2,z4,z5,z6,z337,z14])],[(0,[z0,z13,z2,z4,z82,z5,z14]),(1,[z0,z2,z4,z5,z396,z14]),(0,[z428,z0,z13,z2,z4,z5,z14]),(0,[z0,z2,z4,z75,z5,z6,z14])],[(1,[z0,z2,z4,z5,z146,z14]),(1,[z0,z40,z2,z4,z5,z14]),(1,[z0,z2,z4,z5,z178,z6])],[(0,[z28,z0,z2,z4,z5,z6,z73]),(0,[z0,z2,z4,z5,z429,z6,z14]),(0,[z0,z430,z2,z9,z4,z5,z6]),(1,[z0,z2,z4,z5,z23,z16])],[(0,[z0,z2,z3,z4,z5,z6,z73]),(0,[z0,z2,z305,z4,z5,z6,z14])],[(0,[z0,z2,z105,z9,z4,z5,z6]),(0,[z0,z2,z3,z4,z126,z5,z6]),(0,[z0,z2,z3,z4,z38,z5,z6]),(0,[z0,z2,z4,z5,z6,z431,z14])],[(0,[z350,z0,z2,z4,z5,z6,z14]),(0,[z26,z0,z2,z4,z5,z24,z14]),(0,[z33,z2,z4,z5,z34,z6,z14]),(0,[z0,z13,z86,z2,z4,z5,z14])],[(1,[z0,z2,z432,z4,z5,z14]),(0,[z353,z0,z2,z3,z4,z5,z6])],[(0,[z0,z433,z2,z4,z5,z6,z14]),(0,[z434,z0,z2,z4,z5,z6,z14]),(1,[z0,z2,z347,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z14,z435]),(0,[z0,z2,z4,z5,z22,z6,z14])],[(0,[z33,z0,z2,z4,z5,z23,z14]),(0,[z0,z86,z2,z4,z5,z23,z14]),(1,[z0,z2,z4,z5,z6,z123]),(0,[z0,z2,z4,z5,z23,z16,z14]),(0,[z0,z436,z2,z4,z5,z6,z14]),(0,[z0,z2,z437,z4,z5,z6,z14])],[],[(0,[z0,z60,z2,z4,z5,z6,z14])],[(1,[z0,z2,z4,z5,z327,z14]),(0,[z438,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z45,z6]),(0,[z385,z0,z40,z2,z4,z5,z14]),(0,[z0,z2,z74,z52,z5,z6,z14])],[(0,[z0,z2,z4,z5,z6,z439,z14]),(0,[z0,z2,z4,z38,z5,z6,z14]),(0,[z0,z2,z4,z5,z24,z34,z14]),(0,[z0,z116,z2,z4,z5,z6,z14]),(0,[z0,z440,z40,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z14,z441])],[(0,[z0,z2,z9,z51,z4,z5,z6]),(0,[z0,z80,z2,z4,z5,z23,z14]),(0,[z0,z2,z3,z4,z168,z5,z6]),(0,[z0,z442,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z443,z14])]],
   [[(0,[z0,z2,z444,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z16,z125])],[(0,[z0,z445,z2,z4,z5,z6,z14]),(0,[z0,z44,z4,z5,z87,z6,z14])],[(0,[z131,z0,z13,z2,z4,z5,z14]),(0,[z28,z101,z2,z4,z5,z6,z14]),(0,[z28,z0,z40,z2,z4,z5,z14])],[(0,[z0,z2,z446,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z6,z73]),(0,[z0,z2,z4,z5,z6,z174,z14]),(0,[z0,z447,z4,z5,z6,z8,z14]),(1,[z0,z2,z74,z5,z137,z14]),(0,[z0,z2,z3,z4,z5,z178,z6])],[(0,[z49,z2,z105,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z38,z5,z6]),(0,[z0,z40,z2,z4,z5,z63,z14]),(0,[z0,z13,z2,z4,z5,z6,z16]),(0,[z0,z2,z52,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z137,z6,z16]),(0,[z0,z2,z4,z5,z448,z24,z14])],[(1,[z0,z2,z216,z4,z6,z14]),(0,[z0,z2,z4,z5,z6,z128,z16]),(0,[z0,z449,z2,z4,z5,z6,z14]),(1,[z0,z2,z9,z4,z5,z24])],[(0,[z450,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z451,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z452]),(0,[z0,z2,z4,z75,z5,z6,z313])],[(1,[z0,z207,z4,z5,z6,z14]),(0,[z0,z2,z453,z4,z5,z6,z14])],[(0,[z35,z0,z40,z2,z4,z5,z14]),(0,[z0,z2,z156,z5,z6,z14,z66]),(0,[z0,z134,z2,z4,z5,z23,z14]),(0,[z0,z2,z9,z4,z5,z6,z125])],[(0,[z0,z2,z4,z454,z5,z6,z14]),(0,[z131,z0,z2,z4,z5,z6,z30]),(1,[z0,z2,z388,z4,z5,z6]),(0,[z0,z2,z4,z5,z110,z6,z10])],[(0,[z455,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z6,z14,z456]),(0,[z0,z2,z4,z38,z5,z389,z14]),(0,[z33,z0,z2,z74,z4,z5,z14])],[(0,[z0,z440,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z457,z14]),(0,[z0,z2,z142,z4,z82,z5,z14]),(0,[z0,z2,z4,z5,z231,z6,z14]),(0,[z0,z2,z4,z5,z458,z6,z14]),(0,[z0,z2,z4,z5,z94,z63,z14])],[(0,[z0,z459,z2,z4,z5,z6,z14]),(0,[z101,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z460,z5,z6,z14]),(0,[z0,z2,z4,z168,z5,z6,z340]),(0,[z0,z2,z4,z5,z6,z461,z14]),(0,[z462,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z9,z4,z168,z5,z6])],[(0,[z0,z2,z99,z107,z5,z6,z14]),(0,[z353,z0,z2,z4,z5,z6,z16])]],
   [[(0,[z28,z0,z2,z4,z5,z6,z14]),(0,[z35,z0,z2,z44,z5,z6,z14]),(0,[z0,z134,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z463,z6,z14]),(0,[z0,z2,z4,z5,z110,z6,z16])],[(0,[z0,z464,z2,z4,z5,z6,z14]),(0,[z0,z13,z2,z4,z75,z5,z14]),(0,[z0,z465,z2,z4,z5,z6,z14]),(1,[z0,z2,z81,z4,z5,z6]),(0,[z0,z2,z4,z5,z94,z6,z14])],[(0,[z0,z2,z105,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z389,z6,z14])],[(0,[z0,z2,z4,z5,z466,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z10])],[(0,[z329,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z61,z14])],[(0,[z131,z0,z2,z4,z5,z280,z14]),(0,[z0,z2,z4,z5,z34,z6,z16]),(0,[z0,z2,z44,z4,z5,z6,z30])],[(0,[z0,z2,z4,z5,z6,z467,z14]),(0,[z0,z40,z2,z4,z5,z24,z14]),(0,[z468,z0,z2,z4,z5,z6,z14]),(0,[z469,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z470,z4,z5,z6,z14]),(0,[z0,z2,z4,z471,z5,z6,z14]),(0,[z0,z2,z4,z107,z5,z6,z14])],[(0,[z0,z13,z2,z4,z5,z48,z14]),(0,[z0,z2,z4,z38,z5,z403,z14]),(0,[z0,z2,z4,z5,z6,z16,z14])],[(0,[z0,z2,z208,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z41,z14]),(0,[z0,z2,z4,z5,z23,z63,z14]),(0,[z0,z2,z4,z5,z6,z30,z201])],[(0,[z472,z0,z2,z4,z5,z6,z14]),(0,[z0,z86,z2,z4,z5,z6,z16]),(1,[z0,z13,z40,z4,z5,z14]),(0,[z0,z2,z4,z5,z110,z137,z14]),(0,[z0,z2,z4,z5,z6,z14,z181])],[(0,[z0,z473,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z474,z5,z6,z14])],[(1,[z0,z2,z142,z4,z5,z14])],[(0,[z0,z475,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z72,z5,z6,z14]),(0,[z131,z0,z2,z109,z5,z6,z14])],[(1,[z171,z0,z2,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z476,z14])],[(1,[z0,z283,z2,z4,z5,z6]),(0,[z0,z2,z477,z4,z5,z6,z14]),(0,[z0,z2,z3,z4,z4,z5,z6]),(0,[z0,z2,z4,z5,z23,z478,z14]),(0,[z0,z2,z4,z43,z5,z6,z14])]],
   [[(0,[z479,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z132]),(0,[z0,z40,z2,z4,z5,z14,z66]),(0,[z0,z2,z57,z99,z4,z5,z6]),(0,[z0,z2,z480,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z481,z92,z14]),(0,[z0,z2,z3,z4,z5,z24,z6]),(0,[z55,z0,z2,z4,z5,z23,z14]),(0,[z0,z2,z482,z4,z5,z6,z14])],[(0,[z0,z483,z2,z4,z5,z6,z14]),(0,[z131,z0,z2,z4,z5,z24,z14]),(0,[z0,z1,z2,z4,z5,z396,z14]),(1,[z0,z2,z3,z4,z5,z24])],[(0,[z0,z2,z4,z484,z5,z6,z14]),(0,[z0,z2,z485,z4,z5,z6,z14]),(0,[z0,z1,z40,z2,z4,z5,z14]),(0,[z0,z486,z2,z4,z5,z6,z14]),(0,[z0,z2,z9,z42,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z487,z14])],[(0,[z0,z2,z4,z5,z488,z6,z14]),(0,[z0,z2,z4,z489,z5,z6,z14]),(0,[z28,z0,z2,z4,z5,z94,z6]),(0,[z0,z86,z2,z5,z36,z6,z14]),(0,[z0,z13,z2,z4,z490,z5,z14]),(0,[z0,z2,z74,z4,z5,z8,z14]),(0,[z0,z2,z9,z4,z75,z5,z6])],[(1,[z0,z2,z4,z5,z6,z122]),(0,[z101,z0,z2,z4,z5,z6,z16]),(0,[z0,z2,z3,z4,z5,z94,z6]),(0,[z0,z2,z4,z75,z6,z23,z14]),(0,[z0,z2,z4,z5,z205,z6,z14])],[(0,[z0,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z24,z29,z14]),(0,[z0,z40,z2,z52,z4,z5,z14]),(0,[z491,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z8,z16]),(0,[z0,z2,z4,z5,z492,z6,z14]),(0,[z0,z2,z493,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z24,z494,z14])],[(0,[z0,z2,z495,z4,z5,z6,z14]),(0,[z50,z0,z2,z4,z5,z496,z14]),(0,[z33,z0,z2,z9,z4,z5,z6]),(0,[z0,z86,z2,z9,z4,z5,z6]),(0,[z0,z2,z4,z168,z5,z6,z14]),(0,[z0,z134,z2,z4,z5,z6,z16]),(1,[z0,z2,z4,z5,z497,z14]),(0,[z0,z2,z4,z5,z110,z6,z63])],[(0,[z0,z2,z4,z5,z498,z6,z14]),(0,[z0,z40,z2,z4,z5,z92,z14])],[(0,[z0,z40,z2,z4,z5,z14,z30]),(0,[z0,z13,z2,z4,z5,z14,z10]),(0,[z0,z2,z499,z4,z5,z24,z14])],[(0,[z0,z2,z500,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z48,z6]),(0,[z0,z501,z40,z2,z4,z5,z14]),(0,[z0,z502,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z503,z14])],[(0,[z0,z4,z72,z126,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z504,z14]),(0,[z0,z2,z4,z5,z6,z14,z505])],[(0,[z0,z13,z2,z4,z5,z45,z14]),(0,[z0,z80,z2,z9,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z149,z30]),(0,[z0,z2,z4,z5,z506,z6,z14])],[(0,[z507,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z508,z6,z14]),(0,[z0,z2,z4,z5,z6,z509,z14]),(1,[z0,z2,z4,z43,z6,z16])],[(0,[z0,z13,z2,z51,z4,z5,z14]),(0,[z0,z2,z4,z5,z210,z6,z14]),(0,[z0,z2,z4,z5,z6,z510,z14]),(0,[z0,z2,z3,z4,z5,z6,z23])]],
   [[(0,[z0,z2,z4,z5,z6,z340,z14]),(0,[z0,z13,z2,z4,z5,z41,z14])],[(0,[z0,z511,z2,z4,z5,z6,z14]),(1,[z0,z2,z167,z5,z6,z14]),(0,[z0,z2,z4,z5,z512,z24,z14])],[(0,[z50,z0,z2,z9,z4,z5,z6]),(0,[z0,z2,z11,z4,z5,z6,z14]),(0,[z0,z134,z2,z5,z36,z6,z14])],[(0,[z0,z118,z2,z105,z4,z6,z14]),(0,[z0,z2,z4,z5,z513,z6,z14]),(0,[z0,z514,z2,z4,z5,z6,z14])],[(0,[z0,z2,z515,z4,z5,z6,z14]),(0,[z0,z13,z2,z4,z38,z5,z14]),(0,[z0,z115,z2,z4,z5,z23,z14]),(0,[z0,z2,z4,z516,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z94,z6])],[(0,[z0,z2,z4,z5,z23,z14,z66]),(0,[z0,z2,z4,z5,z517,z6,z14])],[(0,[z49,z0,z2,z4,z5,z23,z14]),(0,[z50,z98,z2,z4,z5,z6,z14]),(0,[z0,z134,z2,z9,z4,z5,z6]),(1,[z0,z2,z4,z5,z23,z30]),(0,[z0,z2,z4,z5,z110,z14,z10])],[(0,[z0,z60,z2,z4,z5,z6,z92]),(0,[z0,z2,z4,z5,z494,z6,z14])],[(0,[z0,z2,z518,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z45,z6,z30]),(0,[z0,z40,z80,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z275,z14]),(0,[z0,z2,z4,z5,z6,z14,z345])],[(0,[z0,z519,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z520,z14]),(0,[z0,z501,z2,z4,z5,z6,z14]),(0,[z0,z1,z2,z4,z168,z6,z14]),(1,[z0,z2,z156,z5,z6,z14]),(0,[z0,z2,z57,z4,z5,z6,z16])],[(0,[z0,z2,z4,z5,z448,z6,z14]),(0,[z0,z449,z40,z2,z4,z5,z14]),(0,[z0,z13,z2,z4,z5,z96,z14]),(0,[z0,z2,z4,z5,z521,z6,z14])],[(1,[z0,z2,z4,z5,z6,z250]),(0,[z0,z2,z4,z5,z522,z6,z14]),(0,[z0,z2,z9,z169,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z523,z14])],[(0,[z0,z19,z2,z9,z4,z5,z6])],[(0,[z0,z2,z524,z4,z5,z6,z14]),(0,[z0,z2,z525,z4,z5,z6,z14]),(0,[z0,z2,z526,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z478,z14])],[(0,[z0,z473,z2,z105,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z16,z73]),(0,[z0,z13,z2,z4,z168,z5,z14]),(0,[z0,z2,z4,z5,z23,z92,z14]),(0,[z0,z2,z9,z4,z5,z6,z23]),(0,[z0,z382,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z23,z14,z30]),(0,[z527,z0,z2,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z71,z6,z16]),(0,[z0,z528,z2,z4,z5,z6,z14])]],
   [[(0,[z529,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z530,z4,z5,z6,z14]),(0,[z0,z13,z13,z2,z4,z5,z14])],[(0,[z531,z0,z2,z4,z5,z6,z14]),(0,[z532,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z533]),(0,[z55,z0,z2,z4,z5,z6,z16])],[(0,[z199,z0,z2,z9,z4,z5,z6]),(0,[z0,z2,z4,z5,z121,z6,z14])],[(1,[z0,z475,z2,z4,z5,z6]),(0,[z0,z2,z4,z82,z5,z6,z16]),(1,[z0,z534,z2,z4,z5,z14]),(0,[z0,z2,z4,z535,z5,z6,z14]),(1,[z0,z2,z4,z5,z536,z6]),(0,[z0,z2,z4,z537,z5,z6,z14])],[(0,[z0,z2,z4,z5,z48,z6,z14])],[(0,[z33,z0,z2,z3,z4,z5,z6]),(0,[z0,z86,z2,z3,z4,z5,z6]),(1,[z0,z4,z5,z6,z222,z14]),(0,[z85,z0,z2,z4,z5,z6,z16])],[(0,[z538,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z347,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z6,z14,z393])],[(0,[z428,z0,z2,z4,z5,z6,z14]),(0,[z50,z0,z2,z4,z5,z23,z14]),(0,[z0,z2,z9,z4,z126,z5,z6]),(0,[z26,z2,z4,z38,z5,z6,z14]),(0,[z0,z13,z2,z4,z5,z6,z30]),(0,[z0,z2,z57,z9,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z128,z30])],[(0,[z0,z2,z539,z4,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z149,z14]),(0,[z0,z2,z4,z5,z6,z14,z540]),(0,[z0,z2,z4,z5,z6,z182,z14])],[(0,[z0,z80,z2,z3,z4,z5,z6]),(0,[z0,z541,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z24,z23,z14])],[(0,[z542,z0,z2,z4,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z14,z543]),(0,[z353,z0,z13,z2,z4,z5,z14])],[(0,[z0,z2,z4,z5,z544,z6,z14]),(0,[z0,z40,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z545,z6,z14]),(0,[z0,z2,z3,z4,z5,z6,z92])],[(0,[z0,z2,z4,z5,z6,z14,z546]),(1,[z0,z2,z52,z5,z8,z14])],[(1,[z26,z2,z4,z38,z6,z14]),(1,[z0,z2,z4,z5,z127,z6]),(0,[z0,z40,z2,z411,z4,z5,z14]),(0,[z0,z2,z4,z333,z5,z6,z14]),(0,[z0,z2,z294,z4,z5,z23,z14])],[(0,[z0,z2,z4,z5,z6,z547,z14]),(0,[z50,z0,z2,z3,z4,z5,z6]),(0,[z548,z0,z2,z4,z5,z6,z14]),(1,[z0,z13,z2,z4,z5,z16]),(0,[z55,z0,z2,z9,z4,z5,z6]),(0,[z549,z0,z2,z4,z5,z6,z14])]],
   [[(0,[z0,z534,z2,z4,z5,z45,z14]),(0,[z0,z2,z4,z5,z497,z6,z14]),(0,[z0,z160,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z90,z6])],[(0,[z0,z2,z4,z550,z5,z6,z14]),(0,[z551,z0,z2,z4,z5,z6,z14]),(0,[z0,z40,z2,z44,z4,z5,z14]),(0,[z0,z2,z4,z5,z378,z6,z14]),(0,[z0,z2,z4,z5,z45,z24,z14]),(0,[z0,z2,z4,z552,z5,z6,z14])],[(0,[z553,z0,z2,z4,z5,z6,z14]),(0,[z0,z13,z164,z2,z4,z5,z14]),(1,[z131,z2,z4,z48,z6,z14]),(0,[z554,z0,z2,z4,z5,z6,z14]),(0,[z0,z447,z2,z4,z5,z6,z14]),(0,[z353,z0,z2,z4,z5,z6,z30]),(0,[z0,z111,z2,z4,z5,z6,z16])],[(0,[z0,z2,z4,z5,z6,z14,z66]),(0,[z0,z2,z3,z4,z5,z6,z316]),(0,[z0,z2,z4,z5,z555,z6,z14]),(0,[z0,z2,z4,z5,z6,z114,z16])],[(0,[z15,z0,z2,z4,z5,z34,z14]),(0,[z0,z115,z2,z4,z5,z6,z16])],[(0,[z0,z2,z4,z5,z6,z204,z14]),(0,[z0,z27,z2,z4,z5,z376,z14])],[(0,[z49,z0,z2,z4,z5,z6,z16]),(0,[z556,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z557,z14])],[(0,[z0,z80,z4,z168,z5,z6,z14]),(1,[z0,z2,z99,z107,z6,z14]),(0,[z0,z2,z4,z5,z236,z6,z14])],[(0,[z0,z2,z4,z5,z34,z6,z30])],[(0,[z0,z2,z11,z4,z126,z5,z6]),(0,[z0,z2,z4,z5,z6,z558,z14]),(0,[z0,z2,z4,z5,z559,z6,z14]),(0,[z0,z140,z80,z2,z4,z5,z14])],[(1,[z0,z279,z2,z4,z6,z14])],[(0,[z0,z13,z2,z4,z5,z6,z166]),(0,[z0,z2,z9,z4,z5,z6,z92]),(0,[z0,z2,z4,z5,z6,z14,z560])],[(0,[z0,z2,z3,z44,z4,z5,z6]),(0,[z0,z2,z4,z561,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z92,z14]),(0,[z0,z134,z2,z4,z5,z93,z14])],[(0,[z0,z562,z2,z4,z5,z6,z14]),(0,[z108,z0,z2,z4,z5,z6,z14]),(0,[z33,z0,z2,z4,z5,z6,z16]),(0,[z0,z563,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z30])],[(0,[z0,z2,z4,z5,z6,z14,z46]),(0,[z0,z2,z564,z4,z5,z6,z14]),(1,[z0,z1,z4,z45,z6,z14]),(0,[z0,z2,z4,z5,z565,z6,z14]),(0,[z0,z2,z3,z325,z4,z5,z6]),(0,[z0,z2,z4,z5,z23,z149,z14])],[(0,[z0,z2,z4,z566,z5,z6,z14]),(1,[z0,z2,z4,z5,z6,z163])]],
   [[(0,[z0,z13,z2,z4,z5,z24,z14]),(0,[z0,z2,z499,z4,z5,z6,z14])],[(0,[z567,z0,z2,z4,z5,z6,z14]),(0,[z26,z0,z40,z2,z4,z5,z14]),(0,[z101,z0,z13,z2,z4,z5,z14]),(0,[z0,z40,z2,z4,z5,z14,z125]),(0,[z0,z13,z2,z568,z4,z5,z14]),(0,[z0,z2,z4,z5,z8,z63,z14]),(0,[z0,z2,z4,z5,z5,z23,z14])],[(0,[z270,z0,z2,z4,z5,z6,z14]),(0,[z0,z80,z2,z4,z5,z6,z16]),(0,[z0,z115,z2,z9,z4,z5,z6]),(0,[z0,z569,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z570,z5,z6,z14]),(0,[z0,z134,z2,z4,z36,z6,z14])],[(0,[z49,z0,z2,z9,z4,z5,z6]),(0,[z12,z0,z2,z4,z5,z23,z14]),(0,[z101,z0,z60,z2,z4,z5,z6]),(0,[z0,z571,z2,z4,z5,z6,z14]),(0,[z0,z13,z2,z4,z5,z94,z14]),(0,[z0,z2,z4,z5,z6,z341,z14])],[(0,[z2,z4,z38,z5,z48,z6,z14]),(0,[z0,z2,z4,z168,z5,z6,z123]),(1,[z0,z2,z3,z4,z5,z23]),(0,[z371,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z332,z23,z14])],[(0,[z0,z2,z4,z38,z5,z6,z122])],[(0,[z50,z0,z2,z4,z5,z6,z16]),(0,[z0,z2,z4,z5,z6,z73,z66]),(0,[z0,z2,z211,z3,z4,z5,z6])],[(0,[z101,z0,z2,z4,z5,z6,z30]),(0,[z0,z80,z2,z4,z45,z6,z14]),(0,[z0,z2,z130,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z6,z572,z14])],[(0,[z0,z2,z4,z5,z6,z8,z30]),(0,[z0,z2,z4,z5,z24,z6,z16]),(1,[z0,z27,z2,z4,z6,z30])],[(0,[z0,z2,z4,z5,z6,z14,z573]),(0,[z98,z0,z2,z4,z5,z6,z361]),(0,[z0,z2,z574,z4,z5,z6,z14]),(0,[z353,z0,z2,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z575,z6,z14])],[(0,[z0,z2,z3,z4,z5,z6,z128]),(0,[z576,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z577,z14]),(0,[z0,z578,z2,z4,z5,z6,z14]),(0,[z55,z0,z2,z3,z4,z5,z6])],[(0,[z0,z283,z2,z105,z4,z5,z6]),(0,[z0,z2,z105,z4,z5,z6,z30]),(0,[z0,z2,z579,z4,z5,z6,z14]),(0,[z0,z140,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z580,z6,z14]),(0,[z0,z2,z4,z5,z36,z6,z30]),(0,[z0,z2,z4,z5,z6,z14,z581]),(0,[z0,z2,z4,z5,z237,z23,z14])],[(1,[z0,z157,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z582,z6,z14]),(1,[z0,z2,z4,z5,z481,z14])],[(0,[z0,z40,z2,z105,z4,z5,z14]),(0,[z26,z0,z2,z4,z5,z6,z14]),(0,[z583,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z24,z466,z14])]],
   [[(0,[z0,z80,z164,z4,z5,z6,z14]),(1,[z0,z2,z274,z4,z5,z14]),(0,[z0,z2,z4,z5,z110,z94,z14])],[(0,[z0,z279,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z73,z30]),(0,[z0,z2,z44,z4,z5,z24,z14]),(0,[z0,z2,z9,z4,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z14,z584])],[(0,[z0,z13,z2,z4,z5,z16,z14]),(0,[z0,z2,z4,z5,z6,z192,z16])],[(0,[z0,z13,z2,z4,z5,z92,z14]),(0,[z0,z2,z9,z4,z5,z24,z6]),(0,[z0,z2,z4,z5,z585,z6,z14])],[(0,[z0,z2,z4,z5,z6,z586,z14]),(0,[z0,z2,z4,z5,z24,z137,z14]),(1,[z0,z2,z4,z5,z67,z6]),(0,[z0,z2,z4,z6,z16,z14,z30])],[(0,[z0,z2,z4,z5,z96,z6,z14]),(0,[z0,z2,z3,z52,z4,z5,z6])],[(0,[z0,z2,z4,z5,z23,z14,z125]),(0,[z0,z2,z4,z5,z587,z6,z14])],[(0,[z0,z13,z2,z4,z126,z5,z14])],[(0,[z98,z0,z2,z4,z5,z6,z328]),(0,[z35,z0,z2,z9,z5,z6,z14]),(0,[z588,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z23,z128,z14]),(0,[z0,z2,z4,z5,z6,z589,z14])],[(0,[z0,z2,z4,z5,z6,z267,z14]),(0,[z0,z2,z4,z5,z6,z590,z14]),(0,[z0,z2,z4,z5,z6,z63,z14])],[(0,[z0,z2,z4,z5,z6,z591,z14]),(0,[z0,z2,z4,z5,z6,z14,z195]),(1,[z0,z2,z4,z5,z376,z14])],[(0,[z0,z2,z4,z592,z5,z6,z14]),(0,[z0,z593,z2,z4,z5,z6,z14])],[(0,[z131,z0,z2,z4,z5,z6,z69]),(0,[z0,z78,z13,z2,z4,z5,z14]),(0,[z0,z2,z3,z4,z5,z6,z8]),(0,[z594,z0,z2,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z6,z30,z10])],[(0,[z0,z595,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z271,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z351])],[(1,[z0,z118,z2,z4,z6,z14]),(0,[z0,z115,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z164,z2,z4,z5,z23,z14]),(1,[z0,z2,z4,z5,z6,z227]),(0,[z0,z86,z2,z82,z5,z6,z14]),(0,[z418,z0,z2,z4,z5,z6,z14]),(0,[z0,z596,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z417,z6,z14]),(0,[z249,z0,z2,z3,z4,z5,z6])],[(0,[z49,z0,z2,z3,z4,z5,z6]),(0,[z101,z0,z115,z2,z4,z5,z6]),(0,[z101,z0,z2,z4,z5,z24,z14]),(0,[z0,z40,z40,z2,z4,z5,z14]),(0,[z0,z134,z2,z4,z5,z6,z173]),(0,[z0,z2,z52,z4,z5,z8,z14]),(0,[z0,z2,z4,z5,z5,z6,z16])],[(0,[z0,z2,z4,z5,z6,z92,z73]),(1,[z0,z140,z2,z4,z5,z14]),(0,[z0,z40,z397,z2,z4,z5,z14]),(0,[z0,z2,z4,z107,z5,z497,z14])],[(1,[z0,z79,z2,z4,z5,z14]),(0,[z197,z0,z2,z9,z4,z5,z6]),(0,[z0,z2,z4,z597,z5,z6,z14])],[(0,[z0,z134,z2,z4,z5,z182,z14]),(0,[z0,z2,z9,z52,z4,z5,z6]),(0,[z0,z2,z81,z4,z5,z6,z30])],[(0,[z0,z2,z432,z4,z126,z5,z14])],[(0,[z0,z2,z105,z4,z5,z24,z14]),(0,[z0,z2,z51,z4,z5,z23,z14]),(0,[z0,z2,z4,z82,z5,z6,z30]),(0,[z598,z0,z2,z4,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z36,z14]),(0,[z0,z40,z2,z4,z5,z8,z14]),(0,[z0,z2,z4,z5,z36,z24,z14])],[(0,[z0,z599,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z45,z6,z14]),(0,[z600,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z481,z6,z14])],[(0,[z0,z164,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z126,z5,z23,z14]),(1,[z98,z2,z51,z5,z6,z14]),(1,[z35,z0,z2,z9,z5,z6]),(0,[z0,z2,z4,z5,z87,z23,z14]),(0,[z0,z2,z4,z5,z89,z6,z14]),(0,[z0,z2,z3,z4,z5,z6,z149]),(0,[z0,z2,z4,z601,z5,z6,z14])],[(1,[z0,z404,z4,z5,z6,z14])],[(0,[z49,z0,z2,z4,z5,z6,z456]),(1,[z0,z243,z4,z5,z6,z14]),(0,[z0,z2,z99,z4,z5,z23,z14]),(0,[z0,z2,z4,z5,z137,z6,z30])],[(0,[z35,z0,z4,z5,z87,z6,z14]),(0,[z0,z2,z4,z5,z536,z6,z14]),(1,[z0,z2,z9,z4,z5,z23]),(1,[z0,z2,z4,z5,z316,z14]),(0,[z0,z2,z4,z5,z6,z14,z218]),(1,[z0,z2,z4,z5,z94,z63])],[(0,[z15,z2,z4,z5,z6,z128,z14]),(0,[z0,z40,z2,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z110,z6,z66]),(0,[z0,z2,z9,z4,z5,z6,z8]),(0,[z0,z2,z4,z5,z602,z6,z14])],[(0,[z131,z0,z40,z2,z4,z5,z14]),(1,[z0,z2,z4,z5,z203,z14]),(0,[z0,z40,z2,z4,z5,z87,z14]),(1,[z0,z2,z9,z5,z6,z125])],[(0,[z0,z2,z291,z4,z5,z6,z14]),(0,[z0,z86,z44,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z6,z377])],[(0,[z603,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z94,z6,z92]),(0,[z0,z2,z4,z5,z604,z6,z14]),(1,[z0,z2,z57,z4,z5,z6]),(0,[z0,z2,z4,z5,z605,z6,z14])]],
   [[(0,[z0,z2,z4,z5,z6,z14,z161]),(0,[z0,z2,z568,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z14,z113])],[(0,[z0,z459,z2,z4,z126,z6,z14]),(0,[z0,z2,z4,z5,z127,z6,z14]),(0,[z0,z13,z2,z4,z5,z63,z14]),(0,[z0,z2,z606,z4,z5,z6,z14])],[(0,[z12,z0,z2,z9,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z607,z14]),(0,[z0,z40,z2,z99,z4,z5,z14]),(0,[z119,z0,z13,z2,z4,z5,z14])],[(0,[z0,z2,z4,z5,z608,z6,z14]),(0,[z0,z2,z4,z5,z23,z609,z14]),(1,[z0,z382,z2,z4,z5,z14])],[(0,[z35,z0,z2,z99,z5,z6,z14]),(0,[z0,z2,z4,z490,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z67,z6])],[(0,[z0,z2,z500,z4,z126,z5,z6]),(0,[z0,z2,z4,z610,z5,z6,z14]),(0,[z0,z2,z4,z5,z7,z6,z14])],[(0,[z98,z0,z2,z4,z5,z23,z14]),(0,[z2,z4,z5,z34,z6,z128,z14]),(0,[z0,z2,z4,z5,z190,z6,z14]),(0,[z0,z2,z4,z5,z110,z6,z30])],[(0,[z0,z2,z9,z4,z5,z6,z149])],[(0,[z0,z2,z3,z4,z5,z87,z6])],[(0,[z0,z2,z4,z5,z6,z403,z14]),(0,[z33,z0,z13,z2,z4,z5,z14]),(0,[z0,z571,z40,z2,z4,z5,z14]),(1,[z0,z60,z4,z5,z6,z92]),(0,[z0,z2,z74,z4,z5,z137,z14])],[(0,[z0,z2,z611,z4,z5,z6,z14]),(1,[z35,z0,z40,z4,z5,z14]),(0,[z0,z40,z2,z4,z5,z110,z14]),(0,[z0,z2,z4,z612,z5,z6,z14])],[(0,[z613,z0,z2,z4,z5,z6,z14]),(0,[z131,z0,z2,z4,z5,z6,z14]),(0,[z0,z13,z2,z44,z4,z5,z14]),(0,[z0,z2,z4,z5,z23,z8,z14])],[(0,[z0,z2,z4,z614,z5,z6,z14]),(0,[z357,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z3,z4,z5,z316,z14]),(0,[z0,z615,z2,z4,z5,z6,z14])],[(1,[z0,z2,z4,z5,z6,z361]),(0,[z33,z15,z2,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z6,z307]),(0,[z0,z2,z144,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z616,z6,z14]),(0,[z0,z2,z4,z5,z617,z6,z14]),(0,[z0,z27,z2,z4,z6,z14,z30]),(0,[z0,z2,z4,z43,z6,z16,z14])],[(1,[z0,z473,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z618,z14]),(0,[z0,z40,z2,z4,z5,z14,z73]),(0,[z0,z2,z4,z82,z5,z24,z14]),(0,[z0,z2,z4,z5,z619,z6,z14])]],
   [[(0,[z0,z164,z2,z4,z5,z6,z16]),(0,[z0,z2,z4,z5,z620,z6,z14]),(0,[z15,z0,z2,z4,z5,z23,z14]),(0,[z33,z0,z2,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z6,z621,z14]),(0,[z0,z86,z2,z4,z5,z6,z30])],[],[(0,[z0,z2,z4,z5,z6,z622,z14]),(0,[z131,z0,z207,z4,z5,z6,z14]),(0,[z0,z2,z4,z623,z5,z6,z14]),(0,[z0,z27,z2,z4,z5,z23,z14])],[(0,[z50,z0,z13,z2,z4,z5,z14]),(0,[z0,z2,z4,z624,z5,z6,z14])],[(0,[z0,z2,z4,z265,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z625]),(0,[z0,z2,z4,z626,z5,z6,z14]),(1,[z0,z4,z5,z188,z6,z14])],[(0,[z0,z80,z2,z4,z5,z6,z30])],[(0,[z0,z627,z2,z4,z5,z6,z14]),(0,[z0,z2,z51,z4,z5,z6,z16]),(0,[z0,z2,z4,z5,z6,z628,z14]),(0,[z0,z2,z4,z5,z6,z16,z170])],[(0,[z49,z0,z164,z4,z5,z6,z14]),(0,[z0,z629,z2,z4,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z128,z14]),(0,[z0,z2,z44,z4,z5,z6,z14]),(0,[z0,z134,z13,z2,z4,z5,z14]),(0,[z630,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z126,z5,z6,z16]),(0,[z131,z26,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z87,z6,z16]),(0,[z0,z2,z4,z5,z6,z14,z631])],[(1,[z0,z2,z4,z5,z496,z14]),(0,[z632,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z633,z6,z14]),(0,[z50,z0,z2,z4,z5,z6,z30]),(1,[z0,z2,z4,z5,z6,z328]),(0,[z0,z2,z634,z4,z5,z6,z14]),(0,[z0,z2,z3,z4,z5,z6,z41]),(0,[z0,z2,z4,z5,z512,z6,z14])],[],[(0,[z0,z2,z4,z5,z6,z14,z635]),(0,[z0,z2,z44,z4,z5,z378,z14]),(0,[z0,z40,z2,z4,z43,z5,z14]),(0,[z0,z2,z4,z5,z6,z636,z14])],[(0,[z0,z13,z2,z4,z5,z14,z66]),(0,[z0,z2,z4,z637,z5,z6,z14]),(0,[z638,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z639,z6,z14]),(0,[z272,z0,z2,z4,z5,z6,z14])],[(0,[z0,z164,z2,z9,z4,z5,z6]),(1,[z0,z2,z4,z5,z302,z14]),(0,[z0,z2,z9,z44,z4,z5,z6]),(0,[z0,z13,z2,z4,z5,z6,z319]),(0,[z0,z134,z2,z4,z5,z6,z30])],[(0,[z12,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z110,z24,z14])]],
   [[(0,[z0,z2,z4,z5,z640,z6,z14]),(0,[z0,z2,z51,z5,z36,z6,z14]),(0,[z26,z0,z2,z4,z38,z6,z14])],[(0,[z0,z2,z4,z641,z5,z6,z14]),(0,[z642,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z643,z6,z14]),(0,[z15,z0,z2,z74,z4,z5,z14]),(0,[z0,z13,z312,z2,z4,z5,z14]),(0,[z0,z644,z2,z4,z5,z6,z14]),(1,[z0,z2,z4,z24,z23,z14]),(0,[z0,z79,z2,z4,z5,z24,z14])],[(0,[z0,z2,z381,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z645,z6,z14]),(0,[z0,z2,z74,z4,z5,z23,z14]),(1,[z0,z2,z4,z5,z6,z392]),(1,[z0,z2,z4,z5,z24,z16])],[(0,[z0,z2,z4,z5,z646,z6,z14])],[(0,[z647,z0,z2,z4,z5,z6,z14]),(0,[z164,z2,z105,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z23,z14,z73]),(0,[z0,z2,z4,z5,z6,z146,z14]),(1,[z0,z13,z2,z9,z4,z5]),(0,[z0,z13,z2,z52,z4,z5,z14]),(0,[z0,z2,z4,z107,z5,z6,z307]),(0,[z373,z0,z2,z9,z4,z5,z6]),(0,[z0,z2,z4,z5,z124,z24,z14])],[(0,[z0,z2,z648,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z150,z6]),(0,[z0,z2,z4,z5,z6,z23,z16])],[(0,[z98,z0,z2,z4,z5,z6,z16])],[(0,[z0,z13,z2,z4,z5,z14,z30]),(0,[z0,z115,z4,z5,z6,z14,z66])],[(0,[z649,z0,z2,z4,z5,z6,z14]),(0,[z650,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z651,z4,z5,z6,z14])],[(0,[z131,z2,z4,z5,z48,z6,z14]),(0,[z26,z0,z134,z2,z4,z6,z14]),(0,[z33,z0,z2,z4,z5,z24,z14]),(0,[z0,z86,z2,z4,z5,z24,z14]),(0,[z0,z40,z2,z4,z652,z5,z14]),(0,[z0,z40,z2,z9,z4,z5,z14]),(0,[z653,z0,z2,z4,z5,z6,z14])],[(1,[z0,z2,z500,z4,z5,z6]),(0,[z654,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z74,z3,z4,z5,z6]),(0,[z0,z430,z2,z4,z5,z6,z14])],[(0,[z655,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z314,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z656,z6,z14])],[],[(0,[z0,z2,z9,z4,z5,z6,z128]),(0,[z0,z80,z2,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z24,z14,z441])],[(0,[z0,z2,z4,z5,z6,z327,z14]),(0,[z0,z657,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z658,z5,z6,z14]),(1,[z0,z134,z2,z36,z6,z14]),(0,[z0,z2,z4,z5,z6,z149,z14]),(0,[z0,z2,z4,z5,z24,z443,z14]),(0,[z0,z2,z4,z5,z6,z14,z659])]],
   [[(0,[z55,z0,z13,z2,z4,z5,z14])],[(0,[z0,z2,z4,z5,z6,z14,z543]),(0,[z0,z2,z4,z5,z6,z14,z313]),(0,[z0,z660,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z6,z6,z14])],[(0,[z50,z0,z2,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z661,z6,z14]),(0,[z0,z662,z2,z4,z5,z6,z14]),(0,[z0,z2,z300,z9,z4,z5,z6]),(0,[z0,z2,z3,z5,z6,z149,z14]),(0,[z663,z0,z2,z4,z5,z6,z14])],[(0,[z98,z0,z2,z9,z4,z5,z6]),(0,[z664,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z319]),(0,[z0,z60,z2,z4,z5,z23,z14]),(0,[z0,z2,z359,z3,z4,z5,z6]),(0,[z0,z215,z2,z4,z5,z6,z30])],[(0,[z0,z13,z80,z2,z4,z5,z14]),(0,[z0,z2,z5,z6,z149,z14,z125])],[(0,[z228,z0,z13,z2,z4,z5,z14])],[(0,[z12,z0,z2,z4,z5,z6,z16]),(0,[z0,z134,z2,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z23,z114,z14]),(0,[z55,z0,z2,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z6,z30,z30])],[(0,[z0,z2,z4,z5,z665,z6,z14]),(0,[z0,z666,z2,z4,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z34,z14]),(0,[z35,z0,z2,z5,z6,z149,z14]),(0,[z0,z404,z2,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z23,z14]),(0,[z0,z2,z4,z5,z6,z330,z16])],[(0,[z0,z475,z2,z105,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z14,z667]),(1,[z0,z2,z4,z5,z121,z14])],[(1,[z0,z2,z4,z5,z217,z14]),(0,[z668,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z6,z29,z66])],[(1,[z0,z2,z5,z190,z6,z14]),(1,[z0,z2,z3,z4,z5,z316])],[],[(0,[z15,z0,z2,z9,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z669,z14]),(0,[z0,z13,z40,z4,z5,z6,z14]),(0,[z0,z670,z2,z4,z5,z6,z14]),(0,[z0,z2,z388,z4,z5,z36,z6])],[(0,[z50,z0,z2,z4,z5,z204,z14]),(0,[z0,z2,z4,z5,z6,z671,z14]),(0,[z0,z2,z4,z672,z5,z6,z14]),(0,[z0,z2,z4,z673,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z344,z16])]],
   [[(0,[z0,z115,z2,z4,z5,z6,z66]),(1,[z0,z2,z3,z4,z5,z6]),(0,[z0,z27,z2,z9,z4,z5,z6])],[(0,[z0,z2,z274,z4,z126,z5,z14]),(0,[z0,z2,z4,z652,z5,z6,z14]),(0,[z0,z2,z4,z674,z5,z6,z14]),(0,[z527,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z74,z4,z5,z6,z16])],[(0,[z0,z115,z13,z2,z4,z5,z14]),(0,[z0,z2,z9,z4,z5,z6,z509]),(0,[z0,z2,z4,z5,z24,z14,z10]),(0,[z0,z2,z4,z5,z240,z6,z30])],[(0,[z50,z0,z86,z2,z5,z6,z14]),(1,[z28,z2,z4,z5,z6,z29]),(0,[z0,z2,z3,z4,z5,z36,z6]),(0,[z0,z2,z4,z5,z137,z63,z14])],[(0,[z49,z0,z13,z2,z4,z5,z14]),(0,[z12,z0,z164,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z29,z30]),(1,[z0,z13,z2,z4,z5,z30]),(0,[z0,z2,z675,z4,z5,z6,z14])],[(0,[z50,z2,z4,z126,z5,z6,z14]),(0,[z0,z80,z44,z4,z5,z6,z14]),(0,[z0,z2,z4,z676,z5,z6,z14]),(0,[z353,z0,z40,z2,z4,z5,z14]),(0,[z0,z40,z2,z3,z4,z5,z14]),(0,[z0,z13,z2,z4,z5,z149,z14]),(0,[z0,z134,z2,z4,z107,z6,z14])],[(0,[z0,z2,z4,z5,z6,z18,z14]),(0,[z0,z2,z4,z5,z6,z14,z125]),(1,[z0,z379,z2,z4,z5,z14])],[(0,[z0,z2,z4,z5,z677,z6,z14]),(0,[z28,z0,z2,z4,z5,z23,z14]),(0,[z0,z2,z347,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z24,z16,z14]),(0,[z354,z0,z2,z4,z5,z6,z16])],[(1,[z0,z2,z4,z5,z6,z456]),(0,[z0,z13,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z24,z41,z14]),(0,[z0,z2,z4,z5,z137,z6,z14]),(0,[z0,z2,z3,z4,z5,z23,z14])],[(1,[z0,z2,z265,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z128,z14]),(0,[z0,z115,z2,z4,z5,z6,z30])],[(0,[z0,z678,z2,z4,z5,z6,z14]),(0,[z0,z13,z2,z4,z5,z14,z319])],[(0,[z49,z0,z2,z4,z5,z6,z30]),(0,[z131,z0,z2,z4,z38,z6,z14]),(0,[z679,z0,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z6,z680,z14]),(0,[z0,z2,z4,z681,z5,z6,z14])],[(0,[z35,z0,z2,z4,z5,z23,z14]),(0,[z682,z0,z2,z4,z5,z6,z14])],[(0,[z28,z0,z2,z4,z5,z6,z29]),(0,[z0,z2,z4,z5,z348,z6,z14])]],
   [[(1,[z0,z459,z2,z4,z6,z14]),(0,[z0,z2,z3,z4,z5,z6,z29]),(0,[z0,z2,z3,z99,z4,z5,z6]),(0,[z0,z2,z74,z9,z4,z5,z6]),(0,[z55,z0,z2,z4,z5,z24,z14])],[(0,[z98,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z3,z4,z5,z6]),(1,[z0,z2,z4,z5,z6,z76])],[(0,[z0,z2,z4,z5,z6,z683,z14]),(0,[z0,z2,z167,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z7,z6]),(0,[z0,z2,z9,z3,z5,z6,z14])],[(0,[z0,z164,z2,z4,z5,z6,z30]),(0,[z0,z2,z9,z4,z5,z36,z6])],[(0,[z353,z0,z2,z4,z5,z6,z14]),(1,[z0,z2,z3,z4,z5,z90])],[(0,[z131,z0,z134,z2,z4,z6,z14]),(0,[z0,z684,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z110,z6,z14])],[(0,[z0,z2,z4,z5,z685,z6,z14]),(0,[z35,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z686,z6,z14]),(1,[z0,z2,z4,z75,z23,z14])],[(0,[z0,z2,z432,z4,z5,z6,z14]),(0,[z28,z0,z2,z4,z5,z110,z6]),(0,[z0,z79,z2,z4,z5,z6,z14]),(1,[z0,z2,z4,z5,z298,z14]),(0,[z0,z2,z4,z43,z5,z23,z14]),(0,[z0,z2,z4,z5,z349,z6,z14])],[(0,[z0,z2,z4,z687,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z23,z14]),(0,[z0,z2,z3,z4,z5,z110,z6]),(1,[z0,z2,z4,z5,z6,z16])],[(0,[z688,z0,z2,z4,z5,z6,z14]),(1,[z0,z13,z2,z4,z5,z166])],[(0,[z0,z2,z4,z5,z34,z6,z14]),(0,[z33,z0,z2,z4,z5,z63,z14]),(0,[z0,z40,z60,z2,z4,z5,z14]),(0,[z0,z2,z9,z4,z5,z87,z6])],[(0,[z0,z80,z105,z4,z5,z6,z14]),(0,[z12,z164,z2,z4,z5,z6,z14]),(0,[z15,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z689,z6,z14]),(0,[z0,z13,z2,z4,z690,z5,z14]),(0,[z0,z172,z13,z2,z4,z5,z14])],[(0,[z691,z0,z2,z4,z5,z6,z14]),(1,[z0,z447,z4,z5,z6,z14]),(0,[z0,z692,z2,z4,z5,z6,z14])],[(0,[z0,z2,z99,z4,z5,z6,z16]),(0,[z0,z27,z2,z3,z4,z5,z6])],[(0,[z49,z0,z2,z4,z5,z6,z263]),(0,[z0,z13,z2,z4,z5,z14,z125])],[(0,[z0,z2,z4,z5,z6,z14,z14]),(0,[z0,z2,z9,z4,z5,z6,z29]),(0,[z0,z86,z2,z4,z5,z6,z14]),(0,[z0,z2,z9,z99,z4,z5,z6])]],
   [[(0,[z0,z2,z4,z693,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z14,z694]),(0,[z0,z2,z4,z168,z5,z23,z14]),(0,[z0,z2,z4,z690,z5,z6,z14]),(0,[z0,z2,z4,z5,z24,z6,z30])],[(0,[z0,z13,z2,z4,z5,z128,z14]),(0,[z0,z40,z2,z4,z5,z29,z14])],[(0,[z0,z695,z2,z4,z5,z6,z14]),(0,[z0,z60,z2,z9,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z10]),(0,[z0,z2,z4,z696,z5,z6,z14])],[(1,[z50,z2,z126,z5,z6,z14]),(0,[z35,z0,z86,z4,z5,z6,z14]),(0,[z0,z115,z2,z4,z5,z24,z14])],[(0,[z0,z164,z4,z5,z45,z6,z14]),(0,[z0,z2,z4,z5,z6,z609,z14]),(0,[z0,z697,z2,z4,z5,z6,z14])],[(0,[z49,z0,z2,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z698,z6,z14]),(0,[z0,z699,z2,z4,z5,z6,z14]),(1,[z35,z0,z82,z5,z6,z14]),(0,[z0,z2,z4,z5,z700,z6,z14]),(0,[z0,z701,z2,z4,z5,z6,z14]),(0,[z0,z442,z2,z9,z4,z5,z6]),(0,[z55,z0,z2,z4,z5,z6,z218]),(1,[z0,z2,z4,z5,z24,z30])],[(0,[z594,z0,z2,z4,z5,z6,z14]),(1,[z0,z2,z9,z4,z5,z6])],[(0,[z0,z2,z4,z5,z702,z6,z14]),(1,[z0,z13,z2,z3,z4,z5]),(0,[z0,z2,z4,z5,z536,z6,z8]),(0,[z0,z2,z9,z4,z5,z110,z6])],[(0,[z28,z0,z2,z4,z5,z6,z16]),(0,[z0,z2,z4,z5,z703,z6,z14]),(0,[z0,z2,z4,z5,z6,z23,z30])],[(0,[z0,z1,z2,z4,z5,z23,z14]),(1,[z0,z13,z2,z4,z5,z319]),(0,[z0,z2,z74,z5,z137,z6,z14]),(0,[z0,z2,z3,z4,z5,z6,z16])],[(0,[z101,z0,z2,z4,z5,z6,z14]),(0,[z419,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z43,z5,z6])],[(0,[z0,z2,z4,z5,z496,z6,z14]),(0,[z0,z2,z704,z4,z5,z6,z14]),(0,[z0,z379,z2,z4,z5,z6,z14])],[(0,[z0,z13,z2,z105,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z705,z14]),(0,[z0,z534,z2,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z6,z41]),(0,[z0,z2,z4,z5,z6,z8,z14]),(0,[z0,z2,z4,z75,z5,z23,z14])],[(0,[z0,z105,z4,z5,z45,z6,z14]),(0,[z0,z134,z2,z4,z5,z6,z14])],[(0,[z35,z0,z2,z4,z5,z6,z16])],[(0,[z0,z2,z105,z4,z5,z6,z14]),(0,[z706,z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z36,z6,z14])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z2,z4,z5,z302,z16]),(0,[z131,z2,z4,z48,z24,z14]),(0,[z0,z2,z4,z5,z707,z6])],[(0,[z0,z2,z4,z5,z708,z14]),(0,[z12,z40,z164,z4,z5,z14]),(0,[z0,z2,z4,z5,z709,z14])],[(0,[z49,z157,z105,z4,z5,z14]),(0,[z171,z0,z2,z5,z6,z14]),(0,[z50,z2,z126,z5,z6,z16]),(0,[z600,z2,z4,z5,z6,z29]),(0,[z0,z40,z3,z44,z4,z5]),(0,[z0,z2,z156,z5,z341,z14])],[(0,[z0,z157,z2,z4,z5,z30]),(0,[z0,z2,z710,z4,z5,z6]),(0,[z0,z2,z4,z5,z481,z30]),(0,[z0,z2,z4,z5,z711,z14])],[(0,[z0,z4,z72,z5,z23,z14]),(0,[z35,z0,z82,z5,z6,z16]),(0,[z0,z80,z167,z5,z6,z14]),(0,[z0,z160,z381,z4,z5,z6])],[(0,[z0,z2,z5,z712,z6,z14]),(0,[z65,z2,z4,z5,z128,z14]),(0,[z0,z140,z379,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z713]),(0,[z0,z2,z99,z107,z24,z14]),(0,[z0,z714,z404,z4,z5,z14]),(0,[z0,z2,z4,z5,z174,z307]),(0,[z0,z2,z4,z5,z23,z715])],[(0,[z0,z2,z4,z5,z716,z6]),(0,[z0,z2,z4,z5,z6,z717]),(0,[z0,z2,z718,z4,z5,z6]),(0,[z0,z115,z4,z5,z6,z66]),(0,[z0,z2,z719,z4,z5,z14])],[(0,[z0,z2,z9,z216,z4,z6]),(0,[z0,z511,z2,z9,z5,z6]),(0,[z0,z13,z493,z4,z5,z14]),(0,[z0,z382,z2,z9,z4,z5]),(0,[z0,z2,z4,z5,z240,z10])],[(0,[z0,z13,z283,z2,z4,z5]),(0,[z0,z279,z2,z4,z24,z14]),(0,[z0,z2,z4,z5,z720,z14]),(0,[z0,z2,z721,z4,z5,z6]),(1,[z35,z0,z40,z9,z5]),(0,[z0,z2,z4,z5,z722,z14]),(0,[z108,z2,z4,z5,z332,z14]),(0,[z0,z2,z4,z5,z6,z723])],[(0,[z0,z2,z4,z5,z6,z724]),(0,[z0,z2,z4,z5,z6,z725]),(0,[z0,z2,z4,z5,z6,z122]),(0,[z0,z86,z44,z5,z23,z14]),(0,[z0,z447,z9,z4,z5,z6])],[(0,[z0,z2,z726,z5,z6,z14]),(0,[z0,z2,z3,z5,z6,z589]),(0,[z28,z2,z394,z4,z5,z6]),(0,[z0,z2,z4,z5,z727,z14]),(0,[z0,z2,z4,z5,z24,z728])],[(0,[z0,z2,z4,z5,z729,z14]),(0,[z0,z40,z2,z4,z5,z64]),(0,[z0,z4,z5,z23,z222,z14]),(0,[z0,z2,z4,z5,z14,z730])],[(0,[z0,z2,z4,z5,z70,z14]),(0,[z33,z0,z2,z4,z5,z166]),(0,[z0,z1,z4,z45,z24,z14]),(0,[z0,z2,z4,z5,z497,z14]),(0,[z0,z4,z5,z188,z174,z14]),(0,[z0,z2,z4,z696,z6,z16])],[(0,[z0,z2,z4,z5,z6,z731]),(0,[z50,z2,z3,z126,z5,z6]),(0,[z259,z0,z13,z4,z5,z14]),(0,[z0,z732,z4,z5,z6,z14]),(0,[z35,z0,z9,z5,z45,z6]),(0,[z0,z2,z4,z5,z6,z733]),(0,[z0,z2,z4,z5,z24,z163]),(0,[z0,z2,z4,z5,z734,z14]),(0,[z0,z2,z4,z5,z735,z16])],[(0,[z0,z2,z4,z5,z736,z14]),(0,[z0,z2,z5,z737,z6,z14]),(0,[z259,z0,z432,z4,z5,z14]),(0,[z0,z274,z4,z72,z5,z14]),(0,[z0,z2,z500,z216,z4,z6]),(0,[z0,z2,z4,z5,z6,z738]),(0,[z0,z13,z2,z4,z5,z227]),(0,[z35,z0,z40,z9,z4,z5]),(0,[z0,z2,z4,z5,z739,z14])],[(0,[z0,z2,z740,z4,z5,z6]),(0,[z0,z279,z2,z4,z741,z14]),(0,[z35,z0,z333,z5,z6,z14])]],
   [[(0,[z0,z207,z4,z5,z6,z69]),(0,[z0,z2,z742,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z743]),(0,[z0,z2,z167,z5,z267,z14]),(0,[z0,z2,z4,z5,z744,z14]),(0,[z0,z2,z3,z4,z5,z745])],[(0,[z0,z279,z2,z56,z6,z14]),(0,[z0,z2,z746,z4,z5,z6]),(0,[z35,z0,z40,z82,z5,z14]),(0,[z0,z40,z2,z4,z5,z67]),(0,[z0,z134,z2,z36,z6,z16]),(0,[z0,z2,z81,z347,z5,z6]),(0,[z0,z2,z747,z5,z6,z30])],[(0,[z0,z2,z748,z4,z5,z6]),(0,[z0,z2,z4,z5,z749,z14]),(0,[z0,z2,z4,z5,z750,z14]),(1,[z2,z4,z751,z6,z14]),(0,[z0,z13,z2,z4,z5,z752]),(0,[z0,z2,z3,z5,z6,z560])],[(1,[z753,z4,z5,z6,z14]),(0,[z0,z473,z2,z56,z5,z14]),(0,[z0,z473,z2,z9,z4,z5]),(0,[z0,z2,z5,z6,z232,z250]),(0,[z0,z40,z2,z4,z5,z123]),(0,[z0,z2,z74,z9,z5,z137])],[(0,[z0,z118,z2,z4,z6,z30]),(0,[z35,z0,z9,z82,z5,z6]),(0,[z0,z2,z4,z5,z6,z754]),(0,[z0,z2,z4,z5,z93,z377]),(0,[z0,z2,z4,z6,z16,z30])],[(0,[z0,z13,z2,z109,z5,z14]),(0,[z0,z2,z9,z4,z5,z389]),(0,[z0,z2,z4,z5,z6,z755]),(0,[z0,z2,z3,z4,z5,z210]),(0,[z0,z2,z4,z612,z23,z14])],[(0,[z0,z2,z4,z5,z756,z14]),(0,[z0,z2,z4,z5,z389,z122]),(0,[z0,z2,z4,z5,z6,z757]),(0,[z0,z13,z40,z4,z5,z319]),(0,[z85,z2,z4,z5,z6,z170])],[(0,[z0,z2,z4,z5,z758,z14]),(0,[z0,z759,z4,z5,z6,z14]),(0,[z33,z2,z4,z5,z34,z16]),(0,[z0,z140,z2,z4,z5,z30]),(0,[z0,z80,z2,z4,z96,z14]),(0,[z0,z760,z40,z2,z4,z5]),(0,[z0,z40,z4,z5,z326,z14]),(0,[z0,z2,z9,z4,z5,z758]),(0,[z0,z761,z2,z3,z4,z5])],[(0,[z0,z79,z2,z4,z5,z30]),(0,[z0,z40,z2,z4,z5,z762]),(0,[z0,z2,z4,z5,z90,z92]),(0,[z0,z2,z4,z5,z7,z24]),(0,[z0,z2,z9,z5,z6,z351])],[(0,[z0,z86,z2,z5,z6,z361]),(0,[z763,z0,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z764]),(0,[z15,z2,z4,z5,z150,z128]),(0,[z0,z2,z4,z5,z178,z6]),(0,[z0,z765,z4,z5,z6,z14])],[(0,[z0,z279,z2,z4,z6,z766]),(0,[z0,z2,z3,z4,z5,z204]),(0,[z2,z4,z5,z6,z29,z767]),(0,[z0,z2,z4,z5,z23,z30])],[(0,[z98,z2,z245,z5,z6,z14]),(1,[z2,z4,z5,z6,z767]),(0,[z0,z2,z9,z4,z768,z6]),(0,[z0,z2,z3,z4,z5,z376]),(0,[z0,z2,z4,z5,z121,z16])],[(0,[z0,z2,z4,z88,z6,z30]),(0,[z0,z2,z4,z5,z769,z6]),(0,[z0,z13,z2,z4,z5,z377]),(0,[z55,z0,z2,z4,z24,z16])],[(0,[z0,z2,z56,z5,z6,z16]),(0,[z0,z2,z99,z4,z217,z14]),(0,[z0,z13,z2,z3,z5,z149]),(0,[z0,z2,z4,z5,z178,z770]),(0,[z0,z2,z4,z5,z771,z14])],[(0,[z49,z56,z105,z5,z6,z14]),(0,[z0,z2,z4,z772,z6,z14]),(0,[z0,z2,z4,z5,z773,z14]),(0,[z0,z2,z5,z190,z6,z30]),(0,[z0,z13,z414,z4,z5,z14]),(0,[z0,z404,z4,z5,z6,z30])],[(0,[z0,z243,z4,z5,z6,z30]),(0,[z35,z0,z474,z5,z6,z14]),(0,[z0,z2,z4,z5,z62,z16]),(0,[z0,z2,z4,z5,z90,z316]),(0,[z0,z140,z4,z5,z236,z14])]],
   [[(0,[z0,z2,z4,z774,z6,z14]),(0,[z138,z2,z4,z5,z34,z14]),(0,[z0,z2,z4,z6,z16,z635]),(0,[z0,z40,z2,z4,z5,z233]),(0,[z0,z134,z2,z4,z178,z6]),(0,[z0,z2,z4,z5,z316,z30])],[(0,[z0,z2,z775,z216,z4,z14]),(0,[z0,z2,z4,z5,z280,z227]),(0,[z101,z2,z4,z5,z6,z170]),(0,[z0,z2,z4,z5,z6,z123]),(0,[z0,z2,z4,z6,z30,z117])],[(0,[z0,z2,z4,z5,z203,z30])],[(0,[z0,z40,z2,z500,z4,z5]),(0,[z0,z2,z4,z5,z403,z122]),(0,[z0,z776,z4,z5,z6,z14]),(0,[z0,z2,z4,z552,z23,z14])],[(0,[z0,z2,z4,z5,z716,z327]),(0,[z0,z4,z72,z5,z6,z16]),(0,[z0,z2,z3,z216,z4,z6]),(0,[z33,z2,z9,z4,z5,z34]),(0,[z101,z2,z4,z5,z70,z73]),(0,[z0,z86,z2,z81,z5,z6]),(0,[z0,z2,z9,z5,z559,z6]),(0,[z0,z60,z4,z5,z6,z777]),(0,[z0,z2,z57,z99,z107,z6])],[(0,[z0,z475,z13,z2,z4,z5]),(0,[z0,z157,z2,z56,z5,z14]),(0,[z0,z157,z2,z3,z4,z5]),(0,[z0,z2,z4,z5,z778,z14]),(0,[z0,z459,z2,z11,z4,z6]),(0,[z0,z2,z4,z5,z62,z132]),(0,[z0,z2,z4,z5,z779,z14])],[(0,[z15,z2,z4,z5,z780,z14]),(0,[z781,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z782,z14]),(0,[z0,z447,z3,z4,z5,z6])],[(0,[z0,z2,z9,z4,z5,z70]),(0,[z0,z40,z2,z4,z5,z783]),(0,[z0,z2,z4,z5,z536,z6]),(0,[z0,z2,z9,z5,z585,z6])],[(0,[z0,z2,z4,z5,z6,z784]),(0,[z0,z2,z432,z500,z4,z5]),(0,[z131,z40,z2,z4,z48,z14]),(0,[z0,z363,z4,z5,z6,z66]),(0,[z0,z2,z785,z4,z5,z6]),(0,[z0,z2,z4,z5,z94,z324]),(0,[z0,z2,z3,z5,z23,z149]),(0,[z0,z2,z4,z5,z786,z23]),(0,[z0,z2,z4,z5,z22,z63]),(0,[z0,z382,z2,z4,z5,z30])],[(0,[z0,z2,z109,z5,z6,z227]),(0,[z0,z2,z4,z5,z787,z6]),(0,[z0,z86,z44,z5,z6,z16]),(0,[z0,z2,z788,z4,z5,z6]),(0,[z0,z2,z4,z5,z24,z789]),(0,[z0,z2,z81,z5,z6,z264])],[(0,[z0,z2,z4,z5,z790,z14]),(0,[z0,z40,z2,z4,z43,z16]),(0,[z0,z2,z4,z5,z14,z791]),(0,[z0,z2,z74,z5,z137,z14]),(0,[z0,z2,z4,z508,z6,z30])],[(0,[z0,z13,z2,z4,z5,z361]),(0,[z0,z243,z4,z5,z280,z14]),(0,[z0,z2,z4,z5,z93,z16]),(0,[z0,z2,z347,z4,z178,z6])],[(0,[z0,z2,z4,z5,z792,z14]),(0,[z0,z79,z44,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z793]),(0,[z0,z160,z4,z5,z6,z66]),(0,[z0,z2,z9,z4,z5,z24]),(0,[z0,z2,z3,z4,z5,z794])],[(0,[z49,z105,z4,z5,z23,z14]),(0,[z0,z118,z2,z4,z24,z14]),(0,[z0,z2,z3,z4,z5,z302]),(0,[z0,z2,z4,z795,z6,z14]),(0,[z418,z0,z2,z4,z5,z166])],[(0,[z0,z2,z4,z5,z796,z204]),(0,[z0,z2,z4,z5,z24,z227]),(0,[z0,z2,z4,z5,z6,z797]),(0,[z0,z13,z2,z4,z5,z798]),(0,[z0,z2,z4,z5,z23,z166]),(0,[z0,z2,z4,z5,z6,z799]),(0,[z0,z2,z4,z5,z800,z14])],[(0,[z0,z40,z525,z4,z5,z14]),(0,[z801,z2,z4,z5,z6,z14]),(0,[z35,z0,z40,z4,z5,z30]),(0,[z0,z2,z4,z5,z802,z14]),(0,[z0,z2,z5,z6,z14,z803]),(0,[z0,z2,z4,z5,z22,z114])]],
   [[(0,[z0,z2,z4,z5,z804,z6]),(0,[z0,z2,z4,z5,z805,z14]),(0,[z0,z2,z4,z5,z23,z173])],[(0,[z0,z40,z118,z2,z4,z14]),(0,[z0,z4,z806,z5,z6,z14]),(0,[z0,z807,z2,z4,z5,z14]),(0,[z0,z2,z4,z626,z6,z16])],[(0,[z0,z459,z2,z4,z6,z16]),(0,[z26,z2,z4,z38,z6,z14]),(0,[z0,z2,z3,z4,z5,z389]),(0,[z0,z2,z4,z5,z127,z6]),(0,[z0,z2,z4,z5,z808,z6]),(0,[z0,z2,z4,z5,z809,z6])],[(0,[z0,z2,z500,z4,z5,z23]),(0,[z0,z243,z109,z5,z6,z14])],[(0,[z0,z459,z40,z2,z4,z14]),(0,[z15,z2,z3,z4,z5,z128]),(0,[z0,z810,z9,z4,z5,z6]),(0,[z0,z2,z3,z5,z506,z6])],[(0,[z0,z2,z4,z5,z14,z723])],[(0,[z0,z118,z2,z56,z6,z14]),(0,[z98,z2,z51,z5,z24,z14]),(0,[z0,z2,z9,z401,z5,z6]),(0,[z0,z2,z314,z305,z4,z5])],[(0,[z0,z2,z4,z5,z811,z14]),(0,[z35,z0,z40,z2,z9,z5]),(0,[z0,z2,z812,z4,z5,z6]),(0,[z0,z2,z4,z5,z813,z14]),(0,[z0,z404,z4,z5,z24,z14])],[(0,[z0,z814,z2,z4,z5,z14]),(0,[z0,z2,z11,z4,z5,z24]),(0,[z0,z243,z4,z5,z24,z14]),(0,[z0,z40,z243,z4,z5,z14]),(0,[z0,z2,z4,z5,z23,z195]),(0,[z0,z2,z4,z5,z6,z815]),(0,[z0,z2,z9,z518,z5,z6]),(0,[z0,z2,z297,z314,z4,z5]),(0,[z0,z40,z2,z388,z4,z5]),(0,[z0,z2,z4,z75,z23,z16])],[(0,[z0,z140,z2,z3,z4,z5]),(0,[z0,z816,z2,z4,z5,z14]),(0,[z0,z4,z5,z188,z6,z30])],[(0,[z0,z2,z4,z5,z6,z817]),(0,[z0,z2,z818,z4,z5,z6]),(0,[z0,z86,z5,z180,z6,z14]),(0,[z0,z2,z4,z5,z62,z18]),(0,[z0,z79,z2,z3,z4,z5])],[(0,[z0,z819,z4,z5,z6,z14]),(0,[z0,z2,z820,z4,z5,z6]),(0,[z0,z2,z4,z5,z821,z14]),(0,[z0,z2,z4,z112,z23,z14]),(0,[z0,z2,z9,z156,z5,z6]),(0,[z0,z140,z2,z4,z5,z319]),(0,[z0,z2,z99,z107,z6,z14])],[(0,[z98,z40,z2,z51,z5,z14]),(0,[z0,z2,z4,z5,z182,z377]),(0,[z0,z2,z4,z5,z24,z377]),(0,[z0,z2,z4,z5,z822,z14]),(0,[z0,z823,z2,z4,z5,z14]),(0,[z272,z2,z4,z5,z609,z14])],[(0,[z0,z2,z167,z5,z6,z340]),(0,[z0,z4,z5,z824,z6,z14]),(0,[z0,z13,z2,z4,z5,z825]),(0,[z0,z2,z826,z9,z4,z5]),(0,[z0,z2,z4,z537,z6,z16]),(0,[z0,z4,z5,z23,z827,z14])],[(0,[z49,z105,z4,z5,z6,z456]),(0,[z0,z2,z4,z5,z496,z30]),(0,[z0,z40,z2,z4,z5,z122]),(0,[z0,z828,z2,z4,z5,z14])],[(0,[z829,z0,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z830,z6]),(0,[z26,z2,z4,z38,z389,z14]),(0,[z0,z115,z13,z4,z5,z66]),(0,[z0,z2,z4,z5,z831,z6])]],
   [[(0,[z380,z0,z2,z4,z5,z110]),(0,[z0,z1,z534,z4,z45,z14]),(0,[z0,z13,z2,z4,z5,z392])],[(0,[z33,z2,z3,z4,z5,z34]),(0,[z0,z2,z297,z142,z4,z5]),(0,[z0,z1,z9,z4,z45,z6]),(0,[z0,z13,z40,z4,z5,z14])],[(0,[z0,z2,z9,z785,z5,z6]),(0,[z0,z1,z4,z45,z6,z14]),(0,[z0,z2,z9,z167,z5,z6]),(0,[z0,z40,z103,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z832]),(0,[z0,z2,z4,z5,z833,z14])],[(0,[z0,z2,z4,z5,z834,z14]),(0,[z0,z2,z4,z5,z302,z30]),(0,[z2,z4,z5,z751,z6,z14]),(0,[z0,z2,z142,z4,z5,z14]),(0,[z0,z2,z4,z508,z24,z14]),(0,[z0,z2,z4,z5,z6,z835])],[(0,[z0,z836,z2,z4,z5,z14]),(0,[z259,z0,z274,z4,z5,z14]),(0,[z0,z2,z837,z4,z5,z14]),(0,[z0,z2,z3,z4,z5,z70]),(0,[z28,z2,z4,z5,z6,z100]),(0,[z35,z0,z2,z9,z5,z23]),(0,[z0,z2,z4,z5,z6,z838]),(0,[z0,z2,z4,z5,z94,z341]),(0,[z0,z761,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z348,z201])],[(0,[z50,z2,z126,z5,z6,z30]),(0,[z259,z0,z459,z4,z6,z14]),(0,[z0,z2,z4,z5,z839,z14]),(0,[z668,z2,z4,z5,z6,z73]),(0,[z0,z2,z840,z4,z5,z6]),(0,[z0,z134,z2,z36,z93,z14]),(0,[z0,z841,z4,z5,z6,z14]),(0,[z0,z2,z325,z4,z5,z90]),(0,[z0,z4,z5,z23,z842,z14]),(0,[z0,z4,z5,z6,z843,z30])],[(0,[z0,z283,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z844,z14]),(0,[z0,z2,z5,z190,z210,z14]),(0,[z0,z13,z2,z4,z5,z845]),(0,[z0,z2,z846,z4,z5,z6]),(0,[z0,z442,z2,z4,z5,z509]),(0,[z0,z2,z4,z24,z23,z30]),(0,[z2,z4,z5,z6,z30,z847])],[(0,[z171,z0,z5,z45,z6,z14]),(0,[z0,z2,z9,z32,z5,z6]),(0,[z0,z459,z2,z432,z4,z14]),(0,[z35,z0,z82,z5,z6,z30]),(0,[z0,z60,z4,z5,z24,z92])],[(0,[z35,z98,z0,z40,z5,z14]),(0,[z33,z312,z2,z4,z5,z14]),(1,[z0,z806,z5,z6,z14]),(0,[z0,z2,z3,z848,z4,z5]),(0,[z0,z2,z4,z5,z23,z218])],[(0,[z0,z849,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z850,z14]),(0,[z0,z2,z4,z5,z6,z851]),(0,[z0,z2,z3,z4,z5,z24])],[(0,[z101,z0,z2,z4,z5,z90]),(0,[z0,z514,z40,z4,z5,z14]),(0,[z0,z2,z4,z5,z852,z14]),(0,[z0,z382,z2,z3,z4,z5])],[(0,[z0,z2,z4,z5,z6,z853]),(0,[z0,z2,z4,z5,z24,z361]),(0,[z0,z2,z4,z5,z854,z14]),(0,[z0,z855,z40,z2,z4,z5]),(0,[z0,z2,z57,z4,z5,z23]),(0,[z0,z2,z4,z5,z24,z307]),(0,[z0,z379,z2,z9,z4,z5]),(0,[z0,z2,z4,z5,z856,z30])],[(0,[z26,z2,z4,z38,z403,z14]),(0,[z0,z2,z611,z3,z5,z6]),(0,[z0,z86,z806,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z857])],[(0,[z49,z105,z4,z5,z6,z16]),(0,[z0,z44,z4,z5,z217,z14]),(0,[z0,z13,z2,z4,z5,z858]),(0,[z0,z859,z2,z9,z4,z5]),(0,[z0,z2,z4,z5,z860,z16])],[(0,[z0,z861,z118,z2,z4,z14]),(0,[z0,z27,z2,z4,z6,z30]),(0,[z0,z2,z4,z5,z94,z337])],[(0,[z171,z12,z0,z5,z6,z14]),(0,[z171,z0,z475,z2,z5,z6]),(0,[z0,z2,z862,z216,z4,z14]),(0,[z33,z0,z2,z4,z5,z150]),(0,[z0,z379,z4,z5,z14,z66])]],
   [[(0,[z50,z259,z126,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z863]),(0,[z0,z2,z9,z4,z5,z267]),(0,[z0,z2,z4,z5,z174,z16]),(0,[z0,z2,z81,z3,z5,z6])],[(0,[z0,z2,z4,z5,z6,z864]),(0,[z35,z0,z40,z3,z4,z5]),(0,[z0,z2,z865,z4,z5,z6]),(0,[z385,z397,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z89,z24]),(0,[z0,z2,z866,z4,z5,z6]),(0,[z0,z382,z4,z5,z124,z14])],[(0,[z12,z164,z4,z5,z23,z14]),(0,[z0,z459,z2,z274,z4,z14]),(0,[z0,z2,z4,z5,z867,z6]),(0,[z0,z2,z4,z165,z23,z14]),(0,[z0,z2,z4,z5,z481,z14]),(0,[z0,z4,z5,z188,z24,z14]),(0,[z0,z2,z4,z5,z6,z868])],[(0,[z0,z2,z9,z4,z5,z302]),(0,[z0,z2,z4,z869,z6,z14]),(0,[z0,z40,z701,z4,z5,z14]),(0,[z0,z2,z4,z5,z23,z239]),(0,[z0,z2,z81,z5,z6,z8]),(0,[z0,z2,z4,z23,z572,z14])],[(0,[z0,z2,z870,z4,z5,z6]),(0,[z0,z2,z274,z4,z5,z14]),(0,[z0,z2,z4,z5,z871,z14]),(0,[z0,z40,z2,z4,z5,z250]),(0,[z0,z2,z4,z5,z872,z14]),(0,[z0,z134,z2,z36,z6,z30]),(0,[z0,z2,z873,z4,z5,z14])],[(0,[z0,z44,z5,z559,z6,z14]),(1,[z0,z4,z5,z824,z14]),(0,[z0,z2,z5,z24,z232,z14]),(0,[z0,z2,z3,z4,z5,z874]),(0,[z0,z2,z875,z4,z5,z6]),(0,[z0,z2,z4,z43,z6,z16])],[(0,[z0,z2,z4,z5,z6,z876]),(0,[z0,z473,z2,z3,z4,z5]),(0,[z0,z2,z11,z216,z4,z6]),(0,[z0,z2,z74,z3,z5,z137]),(0,[z0,z2,z4,z5,z110,z723])],[(0,[z0,z2,z109,z5,z302,z14]),(0,[z0,z2,z4,z5,z877,z14]),(0,[z0,z404,z4,z5,z6,z239]),(0,[z0,z2,z4,z5,z878,z14])],[(0,[z0,z2,z4,z5,z14,z879]),(0,[z0,z2,z4,z5,z24,z328]),(0,[z0,z2,z4,z5,z6,z880]),(0,[z0,z2,z167,z5,z6,z14]),(0,[z0,z2,z4,z5,z881,z14]),(0,[z0,z2,z4,z5,z137,z166]),(0,[z0,z2,z4,z5,z67,z6]),(0,[z0,z2,z4,z5,z882,z14])],[(0,[z0,z2,z883,z4,z5,z14]),(0,[z0,z86,z2,z297,z5,z6]),(0,[z0,z2,z4,z5,z6,z884])],[(0,[z0,z2,z4,z5,z885,z6]),(0,[z0,z2,z4,z5,z886,z14]),(0,[z15,z2,z9,z4,z5,z128]),(0,[z0,z79,z2,z4,z217,z14]),(0,[z0,z91,z2,z4,z5,z166]),(0,[z0,z2,z4,z5,z887,z14])],[(0,[z49,z753,z4,z5,z6,z14]),(0,[z49,z105,z9,z4,z5,z6]),(0,[z131,z2,z4,z48,z6,z69]),(0,[z0,z40,z404,z4,z5,z14]),(0,[z0,z40,z4,z5,z41,z16]),(0,[z0,z430,z4,z5,z6,z92]),(0,[z0,z4,z5,z6,z827,z14]),(0,[z0,z2,z4,z5,z24,z888])],[(0,[z0,z2,z4,z5,z6,z889]),(0,[z0,z890,z4,z5,z6,z14])],[(0,[z0,z2,z99,z624,z6,z14]),(0,[z28,z0,z2,z4,z5,z90]),(0,[z0,z2,z4,z5,z891,z14])],[(0,[z0,z2,z4,z5,z892,z204]),(0,[z50,z2,z126,z5,z24,z14]),(0,[z0,z2,z4,z5,z893,z14]),(0,[z0,z115,z453,z4,z5,z6]),(0,[z0,z1,z3,z4,z45,z6]),(1,[z0,z2,z4,z217,z30]),(0,[z0,z40,z2,z4,z5,z178]),(0,[z0,z2,z4,z5,z121,z30])],[(0,[z0,z40,z2,z265,z5,z14]),(0,[z0,z2,z4,z5,z6,z894]),(0,[z0,z2,z4,z5,z6,z895]),(0,[z0,z2,z3,z167,z5,z6]),(0,[z0,z287,z2,z4,z217,z14]),(0,[z0,z2,z4,z5,z217,z30]),(0,[z0,z2,z4,z5,z376,z14]),(0,[z0,z2,z4,z24,z896,z14]),(0,[z0,z2,z4,z5,z6,z789])]],
   [[(0,[z0,z2,z56,z5,z6,z30]),(0,[z0,z2,z4,z5,z110,z229]),(0,[z0,z2,z156,z5,z6,z14]),(0,[z0,z2,z4,z897,z6,z14]),(0,[z0,z2,z52,z5,z536,z8]),(0,[z0,z2,z4,z5,z24,z392])],[(0,[z50,z13,z2,z126,z5,z14]),(0,[z249,z0,z2,z9,z5,z6]),(0,[z0,z2,z4,z5,z61,z16])],[(0,[z98,z2,z898,z5,z6,z14]),(0,[z0,z899,z2,z4,z5,z14]),(0,[z28,z13,z2,z4,z5,z29]),(0,[z0,z2,z4,z5,z6,z250]),(0,[z0,z2,z4,z5,z900,z14]),(0,[z0,z2,z4,z5,z62,z30]),(0,[z0,z2,z5,z137,z901,z14])],[(0,[z0,z118,z2,z4,z6,z14]),(0,[z164,z753,z4,z5,z6,z14]),(0,[z0,z2,z9,z5,z6,z667]),(0,[z0,z2,z4,z5,z417,z63]),(0,[z0,z2,z4,z6,z133,z30])],[(0,[z0,z2,z4,z5,z902,z14]),(0,[z0,z2,z4,z5,z903,z14]),(0,[z0,z86,z9,z44,z5,z6]),(0,[z0,z40,z2,z4,z897,z14]),(0,[z0,z2,z74,z5,z901,z14]),(0,[z371,z2,z211,z4,z5,z6])],[(0,[z272,z2,z4,z5,z128,z14]),(0,[z0,z2,z904,z4,z5,z14]),(0,[z0,z2,z4,z168,z23,z30]),(0,[z0,z2,z4,z5,z89,z882]),(0,[z0,z2,z4,z5,z348,z10])],[(0,[z0,z2,z4,z5,z905,z14]),(0,[z0,z906,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z907,z14]),(0,[z0,z2,z4,z5,z6,z908]),(0,[z0,z40,z4,z5,z203,z14]),(0,[z0,z140,z2,z4,z5,z14])],[(0,[z0,z13,z2,z4,z5,z456]),(0,[z0,z4,z72,z5,z6,z30]),(0,[z0,z2,z81,z5,z36,z6])],[(0,[z0,z118,z2,z9,z4,z6]),(0,[z0,z2,z5,z190,z267,z14]),(0,[z0,z13,z2,z9,z3,z5]),(0,[z0,z2,z4,z5,z6,z909])],[(0,[z0,z2,z4,z5,z910,z14]),(0,[z0,z2,z4,z5,z6,z911]),(0,[z0,z2,z4,z5,z6,z912]),(0,[z0,z2,z4,z67,z23,z14])],[(0,[z0,z475,z2,z4,z5,z6]),(0,[z0,z279,z475,z2,z4,z6]),(0,[z50,z2,z126,z5,z204,z14]),(0,[z0,z534,z2,z4,z5,z14]),(0,[z0,z134,z2,z36,z6,z173])],[(0,[z171,z0,z2,z9,z5,z6]),(0,[z0,z2,z4,z5,z913,z14]),(0,[z0,z2,z4,z24,z299,z14]),(0,[z0,z914,z2,z4,z5,z14])],[(0,[z98,z2,z51,z5,z6,z14]),(0,[z0,z915,z2,z4,z5,z14]),(0,[z0,z4,z5,z6,z222,z14]),(0,[z0,z86,z44,z5,z6,z30]),(0,[z0,z2,z916,z4,z5,z6]),(0,[z0,z2,z917,z5,z6,z14]),(0,[z0,z379,z2,z4,z5,z30]),(0,[z0,z2,z4,z5,z110,z117])],[(0,[z0,z2,z918,z4,z5,z14]),(0,[z0,z2,z4,z5,z919,z14]),(0,[z0,z2,z4,z5,z920,z14]),(0,[z0,z2,z3,z4,z5,z267]),(0,[z0,z134,z2,z36,z182,z14]),(0,[z0,z134,z2,z36,z24,z14]),(0,[z0,z2,z144,z4,z5,z24])],[(0,[z0,z2,z4,z5,z6,z921]),(0,[z0,z922,z2,z4,z6,z14])],[(0,[z0,z2,z4,z5,z23,z263]),(0,[z0,z2,z265,z5,z6,z30]),(0,[z0,z13,z2,z4,z5,z76]),(0,[z0,z923,z4,z5,z188,z14]),(0,[z0,z924,z4,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z23])]],
   [[(0,[z0,z2,z4,z5,z925,z14]),(0,[z0,z80,z207,z4,z6,z14]),(0,[z0,z2,z4,z616,z24,z14]),(0,[z0,z2,z4,z5,z96,z16])],[(0,[z0,z2,z109,z5,z23,z14]),(0,[z0,z2,z4,z5,z150,z23]),(0,[z0,z2,z4,z5,z203,z14]),(0,[z0,z13,z2,z4,z5,z926]),(0,[z0,z13,z2,z927,z4,z5]),(0,[z0,z928,z4,z5,z6,z14]),(0,[z0,z4,z5,z6,z14,z929]),(0,[z0,z2,z9,z5,z6,z125]),(0,[z0,z2,z930,z4,z5,z6]),(0,[z0,z931,z4,z5,z6,z30])],[(0,[z0,z2,z4,z5,z932,z14]),(0,[z0,z40,z579,z4,z5,z14]),(0,[z0,z4,z5,z188,z6,z239]),(0,[z0,z2,z4,z5,z723,z10])],[(0,[z0,z2,z4,z5,z933,z14]),(0,[z0,z934,z2,z4,z5,z6]),(0,[z0,z935,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z936,z14])],[(0,[z0,z2,z937,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z938]),(0,[z0,z134,z40,z2,z36,z14]),(0,[z0,z2,z156,z5,z94,z6]),(1,[z0,z2,z939,z6,z14]),(0,[z0,z2,z52,z5,z8,z14])],[(0,[z0,z459,z2,z4,z6,z30]),(0,[z0,z2,z4,z5,z6,z940]),(1,[z0,z2,z4,z896,z14]),(0,[z0,z2,z4,z5,z30,z730])],[(0,[z0,z2,z4,z5,z6,z941]),(0,[z0,z2,z4,z5,z942,z6]),(0,[z0,z2,z4,z5,z14,z943]),(0,[z0,z2,z4,z5,z944,z14]),(0,[z0,z2,z4,z945,z6,z14]),(0,[z0,z1,z4,z45,z396,z14]),(0,[z0,z40,z2,z946,z5,z14]),(0,[z0,z13,z2,z4,z5,z16]),(0,[z0,z2,z9,z4,z5,z275]),(0,[z0,z2,z4,z5,z896,z14])],[(0,[z0,z2,z4,z5,z947,z14]),(0,[z0,z2,z4,z5,z948,z6]),(0,[z0,z13,z4,z5,z87,z16]),(0,[z0,z2,z4,z5,z949,z6]),(0,[z0,z2,z4,z896,z23,z14])],[(0,[z49,z105,z3,z4,z5,z6]),(0,[z0,z13,z2,z216,z4,z14]),(0,[z0,z2,z4,z5,z6,z950]),(0,[z0,z2,z4,z5,z6,z951]),(0,[z0,z40,z4,z5,z16,z345]),(0,[z0,z40,z2,z4,z5,z163]),(0,[z0,z2,z4,z5,z6,z952])],[(0,[z131,z2,z4,z48,z6,z14]),(0,[z0,z2,z4,z5,z6,z953]),(0,[z0,z2,z4,z5,z166,z319])],[(0,[z0,z2,z954,z4,z5,z6]),(0,[z0,z2,z4,z5,z955,z14]),(0,[z0,z2,z4,z5,z956,z14]),(0,[z0,z2,z5,z190,z24,z14]),(0,[z0,z2,z4,z5,z957,z6]),(0,[z0,z2,z4,z5,z958,z14])],[(0,[z0,z2,z11,z4,z5,z23]),(0,[z0,z2,z4,z5,z6,z959]),(0,[z0,z2,z265,z5,z280,z14]),(0,[z0,z167,z5,z45,z6,z14]),(0,[z0,z960,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z90,z10]),(0,[z0,z2,z4,z75,z23,z30]),(0,[z0,z2,z4,z5,z6,z961])],[(0,[z0,z40,z657,z4,z5,z14]),(0,[z0,z962,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z963,z14]),(0,[z0,z13,z2,z4,z5,z132]),(0,[z0,z2,z4,z5,z298,z30]),(0,[z0,z964,z2,z4,z5,z14]),(1,[z0,z2,z4,z6,z965])],[(0,[z0,z966,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z965])],[(0,[z0,z2,z967,z5,z6,z14]),(0,[z0,z2,z4,z5,z968,z14]),(0,[z0,z4,z5,z969,z6,z14]),(0,[z0,z2,z4,z5,z970,z14]),(0,[z55,z0,z2,z9,z4,z24]),(0,[z0,z2,z4,z5,z23,z313]),(0,[z0,z2,z4,z6,z965,z30])],[(0,[z0,z2,z4,z365,z23,z14]),(0,[z971,z2,z4,z5,z6,z14]),(0,[z0,z13,z2,z5,z232,z14]),(0,[z594,z2,z4,z5,z349,z14])]],
   [[(0,[z12,z164,z9,z4,z5,z6]),(0,[z0,z972,z207,z4,z5,z14]),(0,[z131,z207,z4,z48,z6,z14]),(0,[z35,z0,z430,z9,z5,z6]),(0,[z0,z379,z44,z4,z5,z14]),(0,[z0,z2,z5,z973,z6,z14])],[(0,[z0,z279,z2,z4,z6,z14]),(0,[z0,z2,z4,z5,z6,z361]),(0,[z0,z974,z4,z5,z6,z14]),(0,[z0,z86,z3,z44,z5,z6]),(0,[z0,z1,z40,z4,z45,z14]),(0,[z0,z13,z447,z4,z5,z14]),(0,[z0,z2,z4,z5,z23,z319]),(0,[z0,z2,z4,z5,z6,z307]),(0,[z0,z447,z4,z5,z6,z30]),(0,[z0,z2,z9,z4,z5,z822])],[(0,[z0,z2,z4,z5,z6,z975]),(0,[z0,z2,z4,z5,z976,z14]),(0,[z0,z2,z4,z5,z6,z977]),(0,[z0,z2,z4,z5,z978,z14]),(0,[z0,z2,z74,z687,z5,z14]),(0,[z28,z2,z4,z5,z24,z29]),(0,[z0,z2,z4,z5,z979,z14]),(0,[z0,z2,z980,z4,z5,z14]),(0,[z0,z2,z981,z5,z6,z14]),(0,[z0,z115,z156,z5,z6,z66]),(0,[z0,z60,z4,z5,z92,z113])],[(0,[z0,z473,z2,z4,z5,z14]),(0,[z0,z982,z4,z5,z6,z14]),(0,[z0,z983,z2,z4,z5,z14]),(0,[z0,z2,z74,z490,z5,z14]),(0,[z0,z2,z4,z5,z984,z14]),(0,[z0,z2,z4,z5,z6,z728])],[(0,[z0,z2,z4,z5,z6,z798]),(0,[z0,z2,z985,z4,z5,z6]),(0,[z0,z115,z4,z5,z6,z777]),(0,[z0,z2,z4,z5,z93,z173]),(0,[z0,z2,z4,z5,z986,z14]),(0,[z0,z2,z4,z516,z6,z30])],[(0,[z0,z906,z243,z4,z5,z14]),(0,[z0,z987,z2,z4,z5,z6]),(0,[z0,z40,z2,z305,z4,z5]),(0,[z0,z2,z4,z988,z6,z14]),(0,[z0,z2,z4,z5,z275,z16])],[(0,[z0,z2,z4,z5,z6,z989]),(0,[z0,z2,z990,z4,z5,z6]),(0,[z0,z279,z2,z9,z4,z6]),(0,[z0,z2,z156,z5,z6,z73]),(0,[z0,z2,z4,z405,z23,z14]),(0,[z0,z2,z4,z5,z991,z14]),(0,[z0,z2,z4,z5,z6,z163])],[(0,[z0,z2,z4,z5,z24,z456]),(0,[z49,z171,z105,z5,z6,z14]),(0,[z0,z992,z2,z4,z5,z14]),(0,[z428,z0,z2,z4,z5,z166]),(0,[z0,z2,z927,z4,z5,z14]),(0,[z0,z2,z9,z3,z5,z24])],[(0,[z0,z2,z4,z5,z6,z993]),(0,[z0,z2,z265,z5,z24,z14]),(0,[z0,z2,z994,z5,z6,z14]),(0,[z0,z995,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z996,z14])],[(0,[z0,z997,z2,z4,z6,z14]),(0,[z0,z2,z4,z5,z280,z16]),(0,[z0,z998,z2,z4,z5,z14]),(0,[z0,z2,z9,z4,z5,z217])],[(0,[z0,z2,z4,z5,z70,z92]),(0,[z0,z2,z4,z5,z999,z14])],[(0,[z0,z1000,z2,z4,z5,z14]),(0,[z0,z1001,z4,z5,z6,z14]),(0,[z0,z2,z9,z99,z107,z6])],[(0,[z0,z279,z4,z45,z6,z14]),(0,[z0,z2,z4,z5,z739,z250]),(0,[z0,z2,z4,z5,z6,z1002]),(0,[z0,z2,z3,z4,z5,z23]),(0,[z0,z2,z4,z5,z1003,z6])],[(0,[z0,z2,z4,z5,z496,z14]),(0,[z0,z2,z4,z5,z6,z1004]),(0,[z0,z2,z4,z5,z1005,z6]),(0,[z0,z2,z4,z5,z6,z1006]),(0,[z0,z1,z4,z1007,z6,z14]),(0,[z0,z13,z2,z718,z4,z5]),(0,[z55,z0,z2,z4,z24,z218])],[(0,[z0,z475,z473,z2,z4,z5]),(0,[z0,z2,z4,z5,z6,z328]),(0,[z0,z459,z2,z4,z24,z14]),(0,[z0,z2,z4,z5,z6,z1008]),(0,[z371,z2,z4,z5,z6,z73]),(0,[z35,z0,z40,z333,z5,z14]),(0,[z0,z2,z4,z5,z1009,z203]),(0,[z0,z2,z4,z5,z14,z1010]),(0,[z0,z379,z2,z3,z4,z5])],[(0,[z0,z2,z4,z5,z6,z1011]),(0,[z0,z4,z5,z1012,z188,z14]),(0,[z0,z2,z4,z5,z90,z392]),(0,[z0,z2,z4,z5,z24,z76])]],
   [[(0,[z1013,z2,z4,z5,z23,z14])],[(0,[z171,z0,z80,z5,z6,z14]),(0,[z0,z2,z4,z5,z1014,z14]),(0,[z0,z1015,z2,z4,z5,z14]),(0,[z1016,z259,z0,z4,z5,z14]),(0,[z0,z2,z109,z5,z6,z16]),(0,[z0,z13,z2,z4,z5,z18]),(0,[z0,z2,z4,z5,z23,z340]),(0,[z0,z2,z9,z4,z5,z174]),(0,[z0,z2,z130,z5,z8,z14]),(0,[z0,z2,z4,z5,z63,z392])],[(0,[z1017,z0,z2,z4,z5,z6]),(0,[z15,z2,z4,z5,z128,z16]),(0,[z0,z2,z4,z5,z1018,z14]),(0,[z0,z2,z4,z5,z6,z1019])],[(0,[z0,z40,z283,z2,z4,z5]),(0,[z0,z2,z1020,z4,z5,z14]),(0,[z0,z243,z4,z5,z6,z69]),(0,[z0,z2,z4,z5,z786,z6]),(0,[z0,z2,z4,z5,z6,z1021]),(0,[z0,z2,z4,z5,z174,z30]),(0,[z0,z2,z9,z4,z5,z1022]),(0,[z0,z2,z3,z4,z5,z275])],[(0,[z0,z2,z4,z75,z896,z14]),(0,[z0,z2,z1023,z5,z6,z30])],[(0,[z0,z157,z2,z4,z5,z14]),(0,[z259,z0,z99,z5,z6,z14]),(0,[z0,z2,z4,z5,z14,z1024]),(0,[z0,z2,z5,z190,z6,z340]),(0,[z0,z2,z167,z5,z6,z123]),(0,[z0,z13,z2,z4,z5,z1025]),(0,[z0,z2,z1026,z4,z5,z6]),(0,[z0,z2,z4,z5,z110,z113]),(0,[z0,z1027,z2,z4,z5,z14]),(0,[z0,z2,z4,z24,z23,z14])],[(0,[z0,z2,z4,z23,z14,z635]),(0,[z0,z2,z4,z5,z182,z16]),(0,[z0,z2,z4,z5,z24,z16])],[(0,[z0,z2,z4,z1028,z6,z14]),(0,[z0,z40,z4,z5,z180,z14])],[(0,[z0,z2,z4,z5,z1029,z14]),(0,[z0,z2,z4,z489,z24,z14]),(0,[z0,z1030,z2,z4,z5,z14]),(0,[z35,z0,z4,z5,z217,z14]),(0,[z0,z2,z3,z4,z5,z1031]),(0,[z2,z4,z5,z23,z1032,z14])],[(0,[z0,z2,z742,z265,z5,z6]),(0,[z0,z2,z4,z38,z67,z6]),(0,[z0,z2,z4,z5,z1033,z203])],[(0,[z26,z2,z4,z38,z6,z122]),(0,[z35,z0,z40,z99,z5,z14]),(0,[z0,z2,z4,z5,z856,z14]),(0,[z0,z13,z4,z5,z188,z14]),(0,[z0,z447,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z179,z443])],[(0,[z49,z699,z4,z5,z6,z14]),(0,[z1034,z259,z0,z4,z5,z14]),(0,[z0,z2,z1035,z4,z5,z6]),(0,[z0,z79,z2,z4,z652,z14]),(0,[z0,z1036,z4,z5,z6,z14])],[(0,[z259,z0,z4,z5,z23,z14]),(0,[z0,z2,z4,z5,z1037,z6]),(0,[z0,z2,z4,z5,z6,z1038]),(0,[z0,z2,z4,z5,z24,z132]),(0,[z0,z2,z4,z5,z6,z845]),(0,[z0,z2,z52,z5,z494,z14])],[(0,[z12,z164,z3,z4,z5,z6]),(0,[z33,z2,z4,z5,z34,z30]),(0,[z0,z2,z4,z516,z24,z14])],[(0,[z0,z2,z500,z4,z5,z6]),(0,[z0,z2,z4,z5,z23,z64]),(0,[z0,z40,z2,z4,z5,z911]),(0,[z0,z40,z4,z5,z41,z30]),(0,[z0,z2,z4,z5,z7,z23]),(0,[z0,z2,z4,z5,z1039,z23])],[(0,[z0,z2,z4,z5,z14,z1040]),(1,[z0,z4,z5,z6,z777]),(0,[z350,z2,z4,z5,z6,z100])]],
   [[(0,[z0,z2,z4,z1041,z6,z14]),(0,[z0,z2,z4,z5,z1042,z6])],[(0,[z0,z283,z118,z2,z4,z6]),(0,[z0,z2,z4,z5,z1043,z6]),(0,[z0,z2,z300,z4,z5,z417]),(0,[z0,z2,z144,z4,z5,z1044])],[(0,[z0,z2,z4,z5,z204,z16]),(0,[z0,z13,z615,z4,z5,z14]),(0,[z0,z134,z2,z4,z67,z6]),(0,[z0,z2,z4,z5,z1045,z14]),(0,[z0,z1046,z9,z4,z5,z6]),(0,[z55,z0,z2,z4,z24,z30])],[(0,[z0,z2,z4,z5,z6,z1047]),(0,[z0,z2,z747,z5,z6,z14]),(0,[z0,z2,z4,z5,z1048,z14]),(0,[z35,z0,z82,z5,z24,z14]),(0,[z0,z80,z4,z168,z23,z14]),(0,[z0,z2,z4,z5,z6,z858]),(0,[z0,z13,z4,z5,z824,z14])],[(0,[z0,z2,z4,z5,z1049,z14]),(0,[z0,z13,z2,z4,z5,z715]),(1,[z0,z2,z5,z901,z14]),(0,[z0,z2,z4,z5,z6,z1050]),(0,[z0,z2,z3,z4,z5,z1051]),(0,[z0,z2,z4,z5,z6,z1052]),(0,[z0,z2,z4,z5,z61,z30])],[(0,[z0,z2,z4,z5,z6,z1053]),(0,[z0,z2,z4,z5,z1054,z6]),(0,[z0,z2,z1055,z4,z5,z6]),(0,[z0,z2,z4,z5,z210,z16]),(0,[z0,z2,z4,z652,z6,z30])],[(0,[z35,z0,z297,z82,z5,z6]),(0,[z0,z2,z3,z4,z5,z217]),(0,[z0,z4,z5,z6,z842,z14]),(0,[z0,z2,z99,z107,z497,z14]),(0,[z0,z2,z4,z5,z1031,z14])],[(0,[z0,z2,z9,z484,z5,z6]),(0,[z0,z2,z4,z5,z6,z227]),(0,[z0,z2,z4,z5,z6,z1056]),(0,[z0,z40,z2,z4,z5,z377]),(0,[z0,z40,z4,z5,z222,z14])],[(0,[z50,z2,z898,z5,z6,z14]),(0,[z0,z2,z4,z5,z1057,z14]),(0,[z0,z4,z5,z1058,z6,z14]),(0,[z15,z0,z2,z4,z5,z166]),(0,[z228,z0,z2,z4,z96,z14]),(0,[z0,z2,z3,z99,z107,z6])],[(0,[z0,z2,z4,z5,z1059,z14]),(0,[z0,z2,z4,z5,z6,z1060]),(0,[z0,z1061,z2,z4,z5,z14])],[(0,[z0,z2,z1062,z5,z6,z14]),(1,[z2,z898,z5,z6,z14]),(0,[z1063,z0,z2,z4,z6,z14]),(0,[z35,z0,z305,z82,z5,z6]),(0,[z0,z79,z2,z4,z5,z14])],[(0,[z0,z2,z4,z5,z1064,z6]),(0,[z0,z118,z2,z3,z4,z6]),(0,[z0,z2,z4,z5,z6,z1065]),(0,[z0,z2,z1066,z4,z5,z14]),(0,[z0,z13,z2,z846,z4,z5]),(0,[z0,z2,z4,z5,z6,z752]),(0,[z0,z447,z52,z4,z5,z14]),(0,[z119,z0,z447,z4,z5,z14]),(0,[z0,z2,z4,z696,z24,z14]),(0,[z0,z2,z4,z5,z1044,z14])],[(0,[z0,z2,z4,z5,z23,z14]),(0,[z0,z13,z2,z156,z5,z14]),(0,[z0,z2,z4,z5,z182,z173])],[(0,[z0,z2,z1067,z4,z5,z6]),(0,[z0,z2,z4,z5,z1022,z14]),(0,[z0,z140,z2,z4,z96,z14]),(0,[z0,z2,z826,z4,z5,z14]),(0,[z0,z2,z4,z5,z1068,z14]),(0,[z0,z2,z1023,z5,z24,z14])],[(0,[z0,z2,z4,z5,z1069,z14]),(0,[z171,z0,z2,z3,z5,z6]),(0,[z0,z207,z4,z5,z6,z227]),(0,[z0,z2,z1070,z5,z6,z14]),(0,[z119,z0,z40,z4,z5,z14]),(0,[z0,z2,z4,z5,z217,z14]),(0,[z0,z2,z939,z36,z6,z14]),(0,[z0,z2,z3,z4,z5,z174]),(0,[z0,z2,z1071,z5,z23,z14])],[(0,[z0,z4,z5,z6,z14,z1072]),(0,[z0,z1073,z2,z4,z5,z14]),(0,[z0,z1074,z2,z4,z5,z6]),(0,[z35,z0,z2,z9,z5,z6]),(0,[z0,z2,z142,z305,z4,z5]),(0,[z0,z4,z5,z222,z203,z14]),(0,[z0,z40,z2,z4,z1075,z14]),(0,[z0,z1076,z2,z4,z5,z14]),(0,[z0,z13,z4,z5,z487,z14]),(0,[z0,z60,z2,z156,z5,z6]),(0,[z0,z2,z9,z4,z1077,z6]),(0,[z0,z2,z4,z5,z110,z201]),(0,[z0,z2,z4,z646,z6,z30])]],
   [[(0,[z0,z2,z4,z702,z6,z30]),(0,[z0,z404,z4,z5,z6,z14]),(0,[z0,z2,z5,z190,z6,z14]),(0,[z0,z2,z1078,z4,z5,z6]),(0,[z0,z1079,z2,z4,z5,z14]),(0,[z0,z1080,z2,z3,z4,z5]),(0,[z0,z13,z2,z57,z4,z5]),(0,[z0,z2,z3,z4,z5,z316]),(0,[z0,z2,z3,z4,z5,z1081]),(0,[z0,z2,z4,z5,z1082,z14])],[(0,[z0,z243,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z1083]),(0,[z0,z2,z4,z703,z6,z30]),(0,[z0,z2,z4,z5,z24,z18]),(0,[z0,z2,z4,z490,z5,z166]),(0,[z0,z2,z4,z5,z341,z16]),(0,[z0,z2,z4,z5,z93,z30]),(0,[z0,z2,z3,z4,z5,z1084])],[(0,[z0,z2,z314,z4,z5,z16]),(0,[z0,z2,z4,z5,z316,z14]),(0,[z0,z2,z4,z5,z94,z63])],[(0,[z0,z2,z9,z4,z5,z496]),(0,[z0,z13,z2,z167,z5,z14]),(0,[z0,z2,z4,z5,z96,z30]),(0,[z0,z2,z4,z5,z23,z233])],[(0,[z0,z2,z4,z5,z1085,z14]),(0,[z0,z2,z4,z5,z6,z1086]),(0,[z0,z2,z9,z4,z5,z113]),(0,[z0,z1087,z2,z4,z5,z14])],[(0,[z12,z164,z4,z5,z6,z16]),(0,[z0,z2,z1088,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z377])],[(0,[z0,z40,z2,z4,z5,z361]),(0,[z0,z40,z2,z4,z5,z307]),(0,[z0,z2,z57,z4,z5,z6]),(0,[z2,z4,z5,z6,z1032,z14]),(0,[z0,z2,z3,z355,z5,z6])],[(0,[z0,z2,z1089,z4,z5,z6]),(0,[z0,z2,z1090,z5,z6,z14]),(0,[z0,z134,z2,z265,z6,z14]),(0,[z0,z2,z4,z5,z302,z69]),(0,[z0,z2,z1091,z4,z5,z6]),(0,[z0,z86,z2,z388,z5,z6]),(0,[z0,z44,z4,z1092,z5,z14]),(0,[z0,z2,z4,z5,z14,z113]),(0,[z0,z2,z4,z5,z110,z316])],[(0,[z49,z13,z105,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z1093]),(0,[z28,z2,z4,z5,z6,z29]),(0,[z0,z1094,z2,z3,z4,z5]),(0,[z0,z2,z1095,z4,z5,z6]),(0,[z0,z2,z9,z4,z5,z182]),(0,[z0,z2,z4,z5,z1051,z14]),(0,[z0,z2,z3,z606,z5,z6])],[(0,[z0,z2,z1096,z216,z4,z6]),(0,[z0,z2,z4,z5,z6,z1097]),(0,[z0,z13,z2,z4,z5,z30]),(0,[z0,z2,z4,z5,z1098,z14]),(0,[z0,z2,z4,z5,z94,z114])],[(0,[z0,z2,z4,z5,z1099,z14]),(0,[z131,z2,z4,z751,z6,z14]),(0,[z35,z0,z2,z5,z67,z6]),(0,[z0,z2,z4,z460,z6,z30]),(0,[z0,z382,z2,z4,z5,z14]),(0,[z0,z13,z4,z5,z87,z30]),(0,[z0,z2,z4,z5,z1100,z6]),(0,[z0,z2,z9,z4,z5,z887])],[(0,[z0,z2,z4,z5,z780,z14]),(0,[z0,z83,z40,z4,z5,z14]),(0,[z0,z379,z2,z4,z5,z14]),(0,[z0,z13,z2,z4,z5,z89]),(0,[z0,z382,z4,z5,z87,z14])],[(0,[z0,z2,z56,z5,z24,z14]),(0,[z0,z459,z2,z4,z1101,z14]),(0,[z0,z2,z4,z407,z6,z30])],[(0,[z0,z2,z4,z5,z1102,z456]),(0,[z0,z2,z4,z5,z1103,z14]),(0,[z0,z2,z1104,z4,z5,z6]),(0,[z0,z2,z4,z5,z1105,z14]),(0,[z0,z115,z169,z4,z5,z6]),(0,[z0,z859,z2,z4,z5,z14]),(0,[z0,z2,z4,z25,z6,z16])],[(0,[z0,z2,z265,z5,z6,z14]),(0,[z0,z2,z297,z4,z5,z24]),(0,[z0,z2,z4,z5,z6,z1106]),(0,[z0,z2,z4,z652,z24,z14]),(0,[z0,z2,z437,z3,z5,z6])],[(0,[z0,z2,z4,z5,z150,z8]),(0,[z0,z40,z2,z4,z5,z1107]),(0,[z0,z134,z2,z939,z6,z14])]],
   [[(0,[z0,z2,z4,z5,z6,z1108]),(0,[z0,z40,z86,z44,z5,z14]),(0,[z0,z60,z4,z5,z6,z92]),(0,[z0,z2,z5,z6,z232,z16]),(0,[z0,z2,z5,z6,z1109,z16]),(0,[z187,z0,z2,z4,z5,z110])],[(0,[z171,z0,z118,z2,z6,z14]),(0,[z0,z2,z4,z5,z1110,z14]),(0,[z35,z0,z40,z4,z5,z14]),(0,[z35,z0,z314,z82,z5,z14]),(0,[z0,z27,z13,z2,z4,z30]),(0,[z0,z2,z9,z4,z5,z1111]),(0,[z55,z0,z2,z3,z4,z24])],[(0,[z0,z2,z4,z5,z6,z1112]),(0,[z0,z40,z2,z11,z4,z5]),(0,[z0,z13,z207,z4,z5,z14]),(0,[z0,z2,z1113,z5,z6,z14]),(0,[z0,z2,z305,z4,z5,z24]),(0,[z0,z2,z4,z5,z1114,z14]),(0,[z0,z3,z4,z5,z188,z6]),(0,[z0,z2,z4,z5,z7,z316])],[(0,[z0,z1115,z2,z4,z5,z6]),(0,[z0,z4,z72,z5,z24,z14]),(0,[z0,z40,z2,z4,z5,z328]),(0,[z0,z2,z4,z5,z1116,z14]),(0,[z0,z154,z2,z4,z6,z30]),(0,[z0,z2,z1117,z4,z5,z6]),(0,[z428,z312,z2,z4,z5,z14]),(0,[z0,z2,z77,z9,z5,z6])],[(0,[z101,z2,z4,z5,z23,z73]),(0,[z0,z2,z1118,z4,z5,z6]),(0,[z0,z2,z4,z135,z23,z14]),(0,[z0,z2,z4,z31,z23,z14])],[(0,[z0,z475,z118,z2,z4,z6]),(0,[z0,z2,z4,z5,z1119,z14]),(0,[z0,z1120,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1121]),(0,[z0,z2,z4,z5,z6,z1122]),(0,[z0,z2,z4,z5,z90,z16]),(0,[z0,z2,z4,z5,z6,z76])],[(0,[z0,z459,z4,z72,z6,z14]),(0,[z33,z2,z480,z4,z5,z14]),(0,[z0,z40,z44,z4,z5,z16]),(0,[z0,z40,z4,z5,z466,z14])],[(0,[z0,z2,z432,z11,z4,z5]),(0,[z0,z2,z4,z5,z6,z1123]),(0,[z35,z0,z2,z57,z5,z6]),(0,[z0,z2,z4,z5,z267,z16]),(0,[z0,z2,z4,z5,z96,z166]),(0,[z0,z2,z4,z1077,z6,z14]),(0,[z419,z0,z2,z4,z178,z6]),(0,[z0,z1124,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z1125,z14]),(0,[z0,z86,z44,z5,z24,z14]),(0,[z0,z2,z3,z4,z5,z90]),(0,[z0,z2,z4,z5,z6,z1126]),(0,[z0,z2,z4,z646,z24,z14]),(0,[z0,z2,z4,z5,z275,z30])],[(0,[z0,z279,z2,z3,z4,z6]),(0,[z0,z2,z4,z5,z214,z16]),(0,[z50,z699,z2,z5,z6,z14]),(0,[z0,z459,z2,z9,z4,z6]),(0,[z0,z2,z4,z5,z6,z1127]),(0,[z0,z1128,z2,z9,z4,z5]),(0,[z0,z27,z2,z4,z376,z30])],[(0,[z171,z0,z2,z5,z23,z14]),(0,[z259,z0,z9,z4,z5,z6]),(0,[z0,z40,z4,z1092,z5,z14]),(0,[z0,z2,z4,z5,z6,z1129]),(0,[z0,z2,z5,z298,z232,z14]),(0,[z0,z2,z9,z3,z5,z23])],[(0,[z0,z2,z1130,z4,z5,z6]),(0,[z101,z2,z4,z5,z6,z767]),(0,[z0,z4,z5,z188,z6,z14]),(0,[z0,z2,z4,z5,z298,z14]),(0,[z0,z40,z2,z4,z5,z392]),(0,[z55,z0,z2,z4,z96,z14]),(0,[z0,z2,z1131,z4,z5,z14]),(0,[z0,z447,z4,z5,z63,z14]),(0,[z0,z2,z4,z5,z1132,z30])],[(0,[z0,z2,z4,z273,z23,z14]),(0,[z0,z2,z4,z5,z1133,z14]),(0,[z0,z2,z4,z5,z280,z30]),(0,[z0,z115,z2,z156,z5,z6]),(0,[z0,z2,z4,z5,z174,z239]),(0,[z0,z2,z74,z5,z137,z163]),(0,[z0,z2,z1134,z4,z5,z6]),(0,[z0,z2,z4,z67,z6,z16]),(0,[z0,z1135,z2,z4,z5,z14])],[(0,[z0,z2,z1136,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z1107]),(0,[z0,z2,z4,z5,z6,z1137]),(0,[z0,z13,z2,z4,z5,z166])],[(0,[z0,z13,z2,z4,z5,z1138]),(0,[z0,z13,z4,z5,z87,z166]),(0,[z0,z115,z4,z5,z23,z66])],[(0,[z0,z13,z2,z4,z5,z173]),(0,[z0,z2,z4,z5,z25,z10])]],
   [[(0,[z0,z2,z3,z4,z5,z496]),(0,[z0,z2,z1139,z4,z5,z6]),(0,[z0,z2,z4,z751,z6,z14]),(0,[z0,z447,z4,z5,z6,z14]),(0,[z0,z2,z9,z451,z5,z6]),(0,[z0,z2,z4,z674,z23,z14])],[(0,[z0,z753,z4,z5,z6,z14]),(0,[z259,z0,z500,z4,z5,z6]),(0,[z0,z2,z4,z5,z23,z69]),(0,[z0,z2,z5,z341,z232,z14]),(0,[z0,z2,z3,z4,z5,z113]),(0,[z0,z2,z347,z4,z5,z1140]),(0,[z0,z9,z4,z5,z188,z6])],[(0,[z0,z1141,z4,z5,z6,z14]),(0,[z0,z60,z325,z4,z5,z6]),(0,[z0,z2,z4,z5,z1142,z6])],[(0,[z49,z105,z4,z5,z6,z30]),(0,[z0,z2,z9,z5,z190,z6]),(0,[z0,z2,z9,z4,z5,z61]),(0,[z0,z2,z3,z5,z90,z149])],[(0,[z0,z2,z109,z5,z6,z30]),(0,[z0,z1143,z4,z5,z6,z14]),(0,[z1144,z0,z2,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z888]),(0,[z0,z2,z4,z24,z16,z30])],[(0,[z0,z2,z4,z5,z1145,z14]),(0,[z0,z2,z4,z5,z302,z14]),(0,[z15,z2,z4,z5,z128,z30]),(0,[z0,z806,z82,z5,z6,z14]),(0,[z0,z2,z4,z5,z1146,z14]),(0,[z0,z2,z3,z4,z5,z182]),(0,[z0,z1147,z2,z3,z4,z5])],[(0,[z0,z2,z4,z5,z6,z825]),(0,[z0,z2,z1148,z4,z5,z6]),(0,[z0,z2,z9,z52,z5,z8]),(0,[z0,z2,z9,z4,z5,z316])],[(0,[z50,z2,z126,z5,z6,z14]),(0,[z0,z13,z2,z4,z5,z195]),(0,[z0,z2,z4,z5,z6,z1149]),(0,[z0,z2,z4,z5,z96,z319]),(0,[z0,z13,z2,z81,z4,z5]),(0,[z0,z2,z4,z5,z89,z23]),(0,[z0,z2,z4,z5,z6,z1150])],[(0,[z0,z2,z4,z5,z1151,z14]),(0,[z0,z2,z4,z5,z6,z1152]),(0,[z0,z2,z9,z4,z5,z378]),(0,[z0,z1,z4,z231,z45,z14])],[(0,[z171,z0,z13,z2,z5,z14]),(0,[z0,z2,z4,z1153,z6,z14]),(0,[z0,z2,z4,z5,z1154,z14]),(0,[z0,z2,z1155,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z767]),(0,[z35,z0,z82,z5,z6,z14]),(0,[z35,z0,z40,z9,z5,z14]),(0,[z0,z2,z4,z5,z182,z30]),(0,[z0,z2,z4,z5,z6,z392]),(0,[z0,z52,z5,z222,z8,z14]),(0,[z0,z2,z4,z5,z24,z30])],[(0,[z0,z2,z9,z4,z5,z6]),(0,[z0,z13,z2,z4,z5,z1156]),(0,[z0,z2,z5,z901,z6,z14])],[(0,[z0,z13,z2,z56,z5,z14]),(0,[z0,z2,z4,z5,z1157,z14]),(0,[z0,z2,z4,z768,z6,z14]),(0,[z0,z2,z5,z1158,z6,z14]),(0,[z0,z13,z2,z9,z4,z5]),(0,[z0,z2,z9,z276,z5,z6]),(0,[z0,z2,z3,z4,z5,z1159])],[(0,[z0,z207,z4,z5,z302,z14]),(0,[z0,z40,z2,z4,z5,z227]),(0,[z0,z2,z4,z5,z150,z6]),(0,[z371,z0,z2,z4,z5,z90])],[(0,[z0,z1080,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z90,z63])],[(0,[z0,z473,z118,z2,z4,z14]),(0,[z0,z2,z4,z5,z1160,z14]),(0,[z28,z2,z4,z5,z6,z767]),(0,[z0,z2,z4,z5,z6,z1161]),(0,[z0,z13,z4,z5,z87,z319])],[(0,[z0,z475,z157,z2,z4,z5]),(0,[z0,z1162,z4,z5,z6,z14]),(0,[z0,z2,z862,z4,z5,z14]),(0,[z0,z2,z1163,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1164]),(0,[z0,z40,z9,z4,z5,z41]),(0,[z0,z13,z2,z347,z4,z5]),(0,[z0,z2,z3,z4,z5,z1165]),(0,[z0,z2,z4,z75,z23,z313])]],
   [[(0,[z0,z459,z2,z99,z6,z14]),(0,[z0,z459,z2,z4,z1166,z14]),(0,[z0,z2,z1167,z4,z5,z6]),(0,[z0,z2,z1168,z4,z5,z6]),(0,[z0,z2,z4,z5,z1169,z14])],[(0,[z0,z2,z4,z5,z794,z14]),(0,[z0,z2,z4,z5,z1170,z14]),(0,[z0,z2,z1171,z4,z5,z6])],[(0,[z0,z992,z118,z2,z4,z14]),(0,[z0,z2,z4,z6,z14,z1172]),(0,[z0,z2,z4,z5,z1173,z14]),(0,[z0,z2,z4,z5,z1174,z6]),(0,[z101,z2,z4,z5,z422,z6]),(0,[z0,z697,z2,z9,z5,z6]),(0,[z0,z2,z347,z5,z6,z393]),(0,[z0,z2,z4,z5,z735,z14])],[(0,[z35,z0,z2,z5,z6,z361]),(0,[z0,z2,z265,z5,z6,z69]),(0,[z0,z40,z2,z109,z5,z14]),(0,[z0,z2,z4,z5,z1175,z24])],[(0,[z0,z2,z4,z5,z1176,z14]),(0,[z49,z0,z379,z4,z5,z14]),(0,[z0,z2,z4,z5,z1177,z14]),(0,[z0,z2,z4,z1178,z6,z14]),(0,[z0,z2,z4,z5,z1179,z14]),(0,[z0,z2,z4,z5,z6,z1180]),(0,[z0,z4,z5,z1181,z6,z14]),(0,[z0,z2,z4,z135,z6,z16])],[(0,[z49,z105,z4,z5,z6,z263]),(0,[z0,z2,z5,z6,z14,z1182]),(0,[z0,z2,z4,z5,z204,z30]),(0,[z0,z2,z4,z5,z1183,z6]),(0,[z0,z2,z4,z24,z458,z14]),(0,[z0,z2,z4,z5,z110,z509])],[(0,[z0,z2,z56,z5,z6,z1184]),(0,[z0,z2,z11,z4,z5,z6]),(0,[z0,z2,z4,z5,z403,z16]),(0,[z0,z2,z4,z5,z1185,z14]),(0,[z0,z2,z4,z5,z6,z1186]),(0,[z0,z134,z2,z36,z6,z14])],[(0,[z0,z2,z4,z5,z6,z1187]),(0,[z259,z0,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1188]),(0,[z0,z13,z2,z4,z5,z218]),(0,[z0,z430,z208,z4,z5,z6]),(0,[z0,z2,z3,z5,z24,z149])],[(0,[z0,z2,z1189,z4,z5,z6]),(0,[z0,z2,z1190,z5,z6,z14]),(0,[z0,z382,z79,z4,z5,z14]),(0,[z0,z2,z4,z5,z210,z30]),(0,[z0,z2,z9,z5,z6,z835])],[(0,[z131,z2,z9,z4,z48,z6]),(0,[z0,z2,z4,z5,z23,z123]),(0,[z0,z2,z4,z5,z1191,z14]),(0,[z0,z4,z5,z24,z222,z14]),(0,[z0,z1192,z2,z4,z5,z14])],[(0,[z0,z2,z4,z5,z6,z1193]),(0,[z0,z40,z4,z5,z398,z14]),(0,[z0,z13,z379,z4,z5,z14]),(0,[z0,z2,z4,z5,z1194,z6]),(0,[z0,z2,z4,z5,z89,z1195]),(0,[z527,z2,z4,z5,z6,z46]),(0,[z0,z2,z4,z5,z1196,z16])],[(0,[z0,z2,z4,z5,z6,z1197]),(0,[z2,z4,z38,z751,z6,z14]),(0,[z0,z2,z9,z566,z5,z6]),(0,[z15,z0,z2,z4,z5,z150]),(0,[z0,z2,z4,z5,z1198,z14]),(0,[z0,z40,z2,z3,z5,z149])],[(0,[z49,z105,z4,z5,z24,z14]),(0,[z50,z40,z2,z126,z5,z14]),(0,[z0,z2,z4,z5,z1199,z14]),(0,[z33,z2,z4,z5,z34,z14]),(0,[z418,z2,z4,z5,z128,z14]),(0,[z35,z0,z86,z9,z5,z6]),(0,[z0,z2,z4,z5,z497,z307])],[(0,[z0,z2,z4,z5,z1200,z6]),(0,[z0,z2,z1201,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1202]),(0,[z28,z40,z2,z4,z5,z29]),(0,[z0,z2,z5,z190,z6,z123]),(0,[z0,z2,z4,z5,z24,z166]),(0,[z0,z115,z4,z5,z298,z66]),(0,[z0,z2,z1203,z5,z6,z30])],[(0,[z0,z2,z4,z5,z1204,z14]),(0,[z35,z0,z2,z81,z5,z6]),(0,[z0,z1,z2,z4,z67,z6]),(0,[z0,z2,z4,z5,z1205,z14]),(0,[z0,z2,z4,z5,z1206,z14]),(0,[z0,z2,z9,z4,z5,z90]),(0,[z0,z1207,z4,z5,z23,z14])],[(0,[z0,z2,z4,z5,z1208,z14]),(0,[z0,z4,z5,z1209,z6,z14]),(0,[z0,z2,z4,z38,z217,z14]),(0,[z0,z2,z4,z1075,z6,z14]),(0,[z0,z13,z2,z1026,z4,z5]),(0,[z0,z2,z4,z5,z24,z173]),(0,[z0,z2,z1210,z4,z5,z14])]],
   [[(0,[z0,z157,z118,z2,z4,z14]),(0,[z0,z1211,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z1212,z14]),(0,[z0,z86,z44,z5,z6,z64]),(0,[z0,z2,z3,z5,z190,z6]),(0,[z0,z2,z4,z674,z6,z16]),(0,[z0,z1213,z2,z4,z5,z14]),(0,[z0,z2,z1214,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z61]),(0,[z0,z2,z4,z5,z121,z14])],[(0,[z50,z2,z432,z126,z5,z14]),(0,[z0,z2,z4,z5,z1215,z14]),(0,[z0,z2,z4,z5,z6,z1216]),(0,[z0,z2,z9,z4,z5,z280]),(0,[z0,z2,z1217,z4,z5,z6]),(0,[z0,z2,z4,z5,z94,z166]),(0,[z55,z0,z2,z4,z24,z14])],[(0,[z0,z40,z2,z4,z5,z456]),(0,[z0,z2,z56,z5,z6,z14]),(0,[z0,z2,z1218,z4,z5,z6]),(0,[z0,z13,z2,z4,z5,z239]),(0,[z0,z2,z5,z939,z6,z14]),(0,[z0,z1079,z404,z4,z5,z14]),(0,[z0,z2,z9,z651,z5,z6])],[(0,[z0,z2,z4,z1219,z6,z14]),(0,[z0,z2,z4,z5,z1220,z14]),(0,[z0,z40,z2,z4,z5,z1106]),(0,[z0,z4,z5,z188,z497,z14]),(0,[z0,z2,z3,z52,z5,z8]),(0,[z0,z2,z144,z4,z5,z23])],[(0,[z0,z279,z13,z2,z4,z14]),(0,[z0,z2,z775,z4,z5,z14]),(0,[z0,z2,z216,z4,z23,z14]),(0,[z0,z86,z2,z9,z5,z24]),(0,[z0,z2,z4,z5,z62,z14]),(0,[z0,z2,z9,z4,z5,z231]),(0,[z0,z697,z40,z4,z5,z14]),(0,[z0,z2,z4,z5,z341,z30]),(0,[z0,z2,z144,z99,z5,z6])],[(0,[z679,z35,z0,z5,z6,z14]),(0,[z0,z2,z3,z4,z5,z378]),(0,[z0,z2,z4,z5,z857,z14]),(0,[z0,z2,z4,z597,z23,z14])],[(0,[z0,z207,z4,z5,z23,z14]),(0,[z35,z0,z40,z5,z149,z14]),(0,[z0,z4,z5,z1221,z6,z14])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z1222,z14]),(0,[z0,z2,z4,z5,z1223,z14]),(0,[z0,z2,z4,z5,z24,z195])],[(0,[z0,z2,z9,z4,z5,z327]),(0,[z12,z164,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z6,z1224]),(0,[z0,z1225,z2,z4,z5,z14]),(0,[z0,z2,z1226,z4,z5,z6]),(0,[z0,z2,z4,z5,z1227,z14]),(0,[z0,z2,z4,z5,z1228,z14]),(0,[z0,z134,z2,z4,z217,z14]),(0,[z0,z13,z206,z4,z5,z14]),(0,[z0,z2,z1229,z5,z6,z14]),(0,[z55,z0,z2,z4,z24,z233])],[(0,[z0,z4,z72,z5,z6,z14]),(0,[z0,z2,z4,z5,z1230,z14]),(0,[z0,z1231,z2,z4,z5,z6]),(0,[z0,z2,z9,z4,z5,z62]),(0,[z0,z1232,z2,z4,z5,z14]),(0,[z0,z2,z57,z144,z5,z6])],[(0,[z583,z164,z4,z5,z6,z14]),(0,[z0,z1233,z2,z4,z6,z14]),(0,[z0,z2,z1234,z4,z5,z6]),(0,[z0,z2,z4,z5,z963,z250]),(0,[z0,z2,z4,z5,z6,z1235]),(0,[z0,z40,z2,z4,z5,z76])],[(0,[z0,z810,z4,z5,z6,z14]),(0,[z0,z1236,z4,z5,z6,z14]),(0,[z0,z1237,z2,z4,z5,z14]),(0,[z0,z2,z1238,z4,z5,z6]),(0,[z0,z501,z2,z411,z5,z14]),(0,[z0,z2,z4,z178,z6,z30])],[(0,[z0,z2,z1239,z5,z6,z14]),(0,[z35,z12,z0,z9,z5,z6]),(0,[z0,z40,z3,z4,z5,z41]),(0,[z0,z13,z2,z99,z107,z14]),(0,[z0,z2,z4,z6,z16,z965]),(0,[z0,z2,z4,z5,z94,z572])],[(0,[z0,z1240,z4,z5,z6,z14]),(0,[z0,z2,z1241,z167,z5,z6]),(0,[z0,z60,z4,z5,z6,z255]),(0,[z0,z2,z4,z5,z6,z1242]),(0,[z0,z2,z4,z5,z1243,z23]),(0,[z0,z2,z4,z5,z1140,z30])],[(0,[z0,z2,z4,z1244,z6,z14]),(0,[z0,z2,z5,z6,z1245,z14]),(0,[z0,z207,z3,z4,z5,z6]),(0,[z0,z1246,z2,z4,z5,z14]),(0,[z0,z86,z44,z5,z6,z14]),(0,[z0,z2,z4,z5,z14,z1247]),(0,[z0,z13,z86,z2,z9,z5]),(0,[z0,z13,z80,z4,z168,z14]),(0,[z0,z2,z4,z5,z90,z66]),(0,[z0,z2,z4,z5,z1248,z6]),(0,[z0,z2,z4,z5,z1249,z6])],[(0,[z50,z2,z216,z126,z6,z14]),(0,[z259,z0,z4,z5,z6,z16]),(0,[z0,z1250,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z1251,z6]),(0,[z0,z40,z177,z4,z5,z14]),(0,[z0,z2,z52,z5,z7,z8]),(0,[z0,z2,z4,z5,z646,z63])]],
   [[(0,[z0,z2,z4,z5,z6,z456]),(0,[z2,z51,z898,z5,z6,z14]),(0,[z0,z2,z4,z5,z1252,z6]),(0,[z0,z2,z4,z5,z1253,z6]),(0,[z0,z2,z4,z5,z396,z16])],[(0,[z0,z2,z4,z5,z1254,z14]),(0,[z0,z2,z4,z5,z146,z16]),(0,[z0,z40,z2,z4,z5,z16])],[(0,[z0,z2,z4,z5,z6,z1255])],[(0,[z0,z2,z4,z5,z6,z1256]),(0,[z0,z2,z4,z48,z67,z6]),(0,[z0,z931,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z1257,z14]),(0,[z0,z86,z44,z5,z378,z14]),(0,[z0,z2,z5,z6,z232,z30]),(0,[z0,z2,z4,z5,z6,z1258]),(0,[z0,z2,z3,z4,z5,z1259])],[(0,[z131,z0,z2,z4,z23,z30]),(0,[z0,z13,z4,z5,z236,z14])],[(0,[z0,z1260,z2,z4,z5,z14]),(0,[z0,z2,z3,z53,z5,z6]),(0,[z0,z2,z3,z5,z6,z835]),(0,[z0,z2,z144,z4,z5,z860])],[(0,[z0,z2,z1261,z4,z5,z6]),(0,[z0,z2,z432,z4,z5,z16]),(0,[z131,z2,z3,z4,z48,z6]),(0,[z33,z2,z4,z5,z332,z14]),(0,[z354,z2,z4,z5,z6,z29]),(0,[z0,z2,z4,z5,z396,z132]),(0,[z0,z13,z2,z144,z4,z5])],[(0,[z0,z2,z1262,z4,z5,z14]),(0,[z0,z1263,z2,z5,z6,z14]),(0,[z0,z459,z2,z4,z6,z14]),(0,[z0,z2,z9,z5,z6,z250]),(0,[z0,z2,z4,z5,z110,z341]),(0,[z0,z404,z99,z107,z6,z14]),(0,[z0,z2,z4,z6,z16,z321]),(0,[z0,z2,z4,z5,z24,z218])],[(0,[z0,z207,z265,z5,z6,z14]),(0,[z0,z40,z111,z4,z5,z16]),(0,[z0,z13,z60,z4,z5,z92]),(0,[z0,z13,z4,z5,z14,z659]),(0,[z0,z2,z4,z5,z6,z1264]),(0,[z0,z2,z9,z4,z5,z121]),(0,[z0,z2,z4,z5,z1265,z14]),(0,[z0,z2,z4,z5,z90,z30])],[(0,[z259,z0,z5,z36,z6,z14]),(0,[z0,z972,z2,z4,z5,z14]),(0,[z0,z40,z44,z4,z5,z30]),(0,[z0,z134,z2,z9,z36,z6]),(0,[z0,z2,z4,z5,z1039,z6]),(0,[z0,z2,z4,z5,z7,z6]),(0,[z357,z0,z2,z4,z5,z90]),(0,[z0,z4,z5,z24,z1266,z14])],[(0,[z0,z2,z4,z5,z6,z1267]),(0,[z259,z0,z40,z4,z5,z14]),(0,[z0,z13,z4,z72,z5,z14]),(0,[z0,z2,z4,z5,z267,z30]),(0,[z0,z40,z2,z5,z232,z14]),(0,[z0,z2,z4,z5,z6,z926])],[(0,[z0,z2,z4,z5,z6,z1268]),(0,[z0,z2,z4,z5,z1200,z327]),(0,[z0,z2,z4,z5,z796,z6]),(0,[z0,z13,z186,z4,z5,z14]),(0,[z0,z13,z2,z1269,z4,z5]),(0,[z0,z2,z9,z4,z5,z872])],[(0,[z0,z2,z4,z5,z327,z16]),(0,[z0,z2,z4,z5,z1270,z14]),(0,[z0,z2,z4,z5,z214,z30]),(0,[z2,z4,z898,z5,z6,z14]),(0,[z0,z459,z2,z3,z4,z6]),(0,[z0,z2,z1271,z216,z4,z6]),(0,[z0,z2,z4,z5,z1272,z14]),(0,[z0,z40,z453,z4,z5,z14]),(0,[z0,z40,z447,z4,z5,z14]),(0,[z0,z2,z5,z1273,z6,z14]),(0,[z0,z2,z156,z3,z5,z6])],[(0,[z0,z2,z4,z75,z23,z14]),(0,[z0,z2,z1274,z4,z5,z6])],[(0,[z0,z13,z2,z4,z5,z263]),(0,[z0,z2,z3,z4,z5,z280]),(0,[z0,z44,z806,z5,z6,z14]),(0,[z0,z2,z9,z4,z5,z396]),(0,[z0,z2,z3,z4,z5,z877])],[(0,[z0,z2,z4,z5,z6,z16]),(0,[z0,z13,z2,z4,z5,z127]),(0,[z0,z40,z4,z5,z523,z14]),(0,[z0,z2,z4,z75,z217,z14]),(0,[z0,z2,z3,z4,z5,z1222])]],
   [[(0,[z0,z279,z80,z4,z6,z14]),(0,[z0,z2,z4,z1275,z6,z14]),(0,[z0,z13,z2,z4,z5,z150]),(0,[z0,z40,z2,z4,z795,z14]),(0,[z0,z2,z927,z4,z5,z6]),(0,[z0,z2,z4,z5,z901,z14]),(0,[z0,z2,z9,z4,z135,z23]),(0,[z0,z2,z5,z712,z23,z14])],[(0,[z12,z164,z4,z5,z24,z14]),(0,[z0,z2,z3,z4,z5,z231]),(0,[z0,z2,z4,z5,z231,z16])],[(0,[z0,z2,z1276,z4,z5,z14]),(0,[z0,z2,z4,z5,z24,z239])],[(0,[z0,z2,z9,z446,z5,z6]),(0,[z0,z2,z4,z5,z1277,z14]),(0,[z0,z13,z2,z4,z5,z7]),(0,[z0,z2,z4,z5,z1278,z14]),(0,[z0,z2,z4,z5,z6,z1279]),(0,[z0,z2,z9,z5,z6,z557]),(0,[z0,z2,z347,z4,z271,z6]),(0,[z0,z2,z4,z271,z6,z30]),(0,[z0,z2,z4,z5,z110,z10])],[(0,[z0,z2,z216,z4,z6,z16]),(0,[z0,z2,z4,z5,z23,z122]),(0,[z35,z0,z13,z82,z5,z14]),(0,[z0,z2,z4,z5,z378,z16]),(0,[z0,z2,z1280,z5,z6,z14]),(0,[z0,z2,z57,z4,z135,z6])],[(0,[z0,z2,z4,z1281,z6,z14]),(0,[z0,z2,z5,z1282,z6,z14]),(0,[z0,z2,z5,z1283,z6,z14]),(0,[z0,z2,z3,z4,z5,z327]),(0,[z0,z2,z4,z221,z6,z30]),(0,[z0,z2,z4,z5,z6,z132]),(0,[z0,z2,z4,z597,z6,z16])],[(0,[z0,z2,z4,z1284,z6,z14]),(0,[z0,z207,z4,z5,z6,z16]),(0,[z0,z2,z99,z342,z6,z14]),(0,[z35,z0,z806,z5,z6,z14]),(0,[z0,z2,z3,z4,z5,z62]),(0,[z0,z2,z4,z5,z770,z14]),(0,[z0,z27,z2,z4,z23,z30])],[(0,[z0,z2,z4,z1285,z6,z14])],[(0,[z0,z2,z4,z1286,z6,z14]),(0,[z0,z2,z4,z1092,z5,z14]),(0,[z0,z2,z4,z5,z6,z1287])],[(0,[z259,z0,z11,z4,z5,z6]),(0,[z0,z216,z4,z72,z6,z14]),(0,[z0,z2,z4,z5,z1288,z24]),(0,[z0,z2,z4,z25,z24,z14])],[(0,[z0,z2,z1289,z4,z5,z6]),(0,[z0,z279,z473,z2,z4,z14]),(0,[z0,z2,z4,z6,z14,z1290]),(0,[z0,z2,z1291,z5,z6,z14]),(0,[z0,z2,z4,z5,z1132,z14]),(0,[z0,z4,z5,z6,z92,z777]),(0,[z0,z2,z1292,z4,z5,z14]),(0,[z0,z2,z9,z4,z1219,z6]),(0,[z0,z2,z4,z5,z110,z181])],[(0,[z0,z2,z4,z5,z1293,z14]),(0,[z0,z2,z4,z5,z110,z621]),(0,[z0,z2,z4,z369,z23,z14]),(0,[z0,z2,z4,z5,z396,z18]),(0,[z0,z2,z99,z107,z6,z307]),(0,[z0,z404,z4,z5,z497,z14]),(0,[z0,z528,z2,z4,z6,z30]),(0,[z0,z111,z4,z5,z6,z330])],[(0,[z0,z459,z2,z4,z6,z1294]),(0,[z0,z2,z1295,z4,z5,z6]),(0,[z0,z2,z4,z5,z389,z16]),(0,[z0,z2,z539,z5,z8,z14]),(0,[z0,z40,z2,z4,z5,z18]),(0,[z138,z440,z2,z4,z5,z14]),(0,[z0,z40,z2,z1296,z4,z5]),(0,[z0,z760,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z1297,z14])],[(0,[z0,z2,z4,z5,z6,z1298]),(0,[z0,z2,z4,z5,z1299,z6]),(0,[z0,z13,z2,z4,z5,z536]),(0,[z0,z13,z2,z4,z5,z313]),(0,[z0,z2,z9,z144,z5,z6]),(0,[z0,z2,z3,z5,z6,z149]),(0,[z0,z2,z4,z43,z23,z16])],[(0,[z0,z1115,z118,z2,z4,z6]),(0,[z0,z1300,z2,z4,z5,z6]),(0,[z0,z40,z568,z4,z5,z14]),(0,[z0,z13,z2,z3,z4,z5]),(0,[z0,z447,z4,z5,z110,z14]),(0,[z0,z2,z1301,z5,z6,z16])],[(0,[z0,z2,z4,z5,z6,z1302]),(0,[z0,z2,z1303,z4,z5,z14]),(0,[z0,z2,z74,z5,z137,z392]),(0,[z0,z2,z9,z4,z24,z23]),(0,[z0,z215,z4,z5,z6,z255])]],
   [[(0,[z0,z2,z4,z5,z6,z1304]),(0,[z26,z2,z4,z751,z6,z14]),(0,[z0,z2,z4,z5,z1305,z14]),(0,[z0,z2,z167,z5,z23,z14]),(0,[z0,z13,z2,z4,z5,z319]),(0,[z0,z465,z2,z4,z24,z14]),(0,[z0,z923,z2,z4,z5,z14])],[(0,[z0,z2,z4,z5,z6,z1306]),(0,[z0,z2,z4,z5,z6,z1307]),(0,[z0,z2,z9,z4,z5,z481]),(0,[z0,z2,z4,z5,z30,z113]),(1,[z0,z2,z4,z5,z723])],[(0,[z49,z105,z4,z5,z6,z14]),(0,[z0,z475,z40,z2,z4,z5]),(0,[z0,z80,z648,z4,z6,z14]),(0,[z0,z2,z4,z1308,z6,z14])],[(0,[z0,z2,z109,z5,z280,z14]),(0,[z0,z2,z3,z4,z5,z146]),(0,[z35,z0,z2,z297,z5,z6]),(0,[z0,z2,z4,z939,z6,z14]),(0,[z0,z2,z4,z5,z1309,z6])],[(0,[z0,z2,z4,z5,z6,z1138]),(0,[z0,z207,z9,z4,z5,z6]),(0,[z0,z2,z1035,z265,z5,z6]),(0,[z1310,z0,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z1311,z14]),(0,[z0,z2,z315,z9,z5,z6]),(0,[z0,z2,z1312,z4,z5,z6])],[(0,[z0,z2,z1313,z5,z6,z14]),(0,[z0,z1314,z2,z4,z5,z14]),(0,[z0,z1315,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z1316]),(0,[z0,z40,z4,z5,z188,z14]),(0,[z0,z2,z4,z5,z6,z173]),(0,[z0,z2,z4,z5,z174,z14]),(0,[z0,z2,z3,z4,z5,z121])],[(0,[z0,z2,z4,z5,z1317,z14]),(0,[z0,z2,z9,z4,z5,z341]),(0,[z0,z2,z3,z4,z5,z800]),(0,[z0,z2,z1023,z5,z6,z14])],[(0,[z0,z2,z4,z5,z729,z456]),(0,[z0,z2,z4,z1318,z6,z14]),(0,[z0,z2,z4,z5,z1084,z14]),(0,[z0,z2,z4,z5,z110,z392]),(0,[z0,z2,z359,z4,z5,z316])],[(0,[z35,z0,z242,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z1319]),(0,[z0,z4,z5,z6,z14,z843]),(0,[z0,z2,z1320,z5,z6,z14]),(0,[z0,z2,z4,z252,z6,z30]),(0,[z0,z2,z1321,z5,z6,z14]),(0,[z0,z1094,z2,z4,z5,z14]),(0,[z0,z2,z156,z5,z23,z14]),(0,[z0,z2,z1322,z4,z5,z6]),(0,[z0,z2,z4,z5,z178,z24])],[(0,[z0,z2,z4,z5,z6,z1323]),(0,[z0,z2,z4,z5,z403,z30]),(0,[z199,z2,z4,z5,z6,z29]),(0,[z0,z4,z5,z87,z203,z14]),(0,[z0,z13,z2,z1324,z4,z5])],[(0,[z0,z2,z5,z6,z1325,z14]),(0,[z0,z2,z4,z5,z23,z250]),(0,[z0,z2,z4,z5,z6,z18]),(0,[z0,z13,z2,z4,z5,z1326]),(0,[z0,z2,z3,z4,z5,z1327])],[(0,[z0,z2,z4,z6,z14,z1328]),(0,[z0,z447,z4,z5,z128,z14]),(0,[z35,z0,z40,z44,z5,z14]),(0,[z0,z2,z3,z4,z5,z396]),(0,[z0,z2,z4,z5,z1329,z14]),(0,[z0,z13,z9,z4,z5,z87]),(0,[z0,z2,z144,z5,z6,z192])],[(0,[z0,z2,z946,z5,z6,z14]),(0,[z0,z1330,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z1331,z14]),(0,[z0,z2,z4,z5,z6,z1332])],[(0,[z171,z0,z2,z5,z6,z16]),(0,[z0,z2,z4,z5,z6,z195]),(0,[z0,z1333,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z24,z263]),(0,[z0,z2,z4,z5,z1334,z14]),(0,[z0,z2,z4,z5,z6,z1025]),(0,[z0,z40,z4,z5,z824,z14]),(0,[z0,z60,z4,z5,z481,z92]),(0,[z0,z2,z347,z4,z5,z24]),(0,[z0,z404,z99,z5,z6,z14])],[(0,[z0,z2,z156,z5,z6,z29]),(0,[z0,z3,z4,z5,z6,z222])]],
   [[(0,[z0,z2,z109,z5,z24,z14]),(0,[z0,z13,z2,z4,z5,z340]),(0,[z0,z40,z4,z5,z41,z14]),(0,[z0,z2,z1335,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z1336]),(0,[z0,z2,z4,z5,z6,z1337]),(0,[z0,z2,z9,z3,z5,z316]),(0,[z0,z1338,z4,z5,z24,z14])],[(0,[z0,z3,z4,z72,z5,z6]),(0,[z0,z2,z4,z5,z1339,z14]),(0,[z0,z86,z5,z6,z523,z14]),(0,[z0,z40,z4,z5,z427,z14])],[(0,[z0,z4,z72,z5,z1340,z14]),(0,[z101,z502,z2,z4,z5,z6]),(0,[z35,z0,z40,z5,z36,z14]),(0,[z0,z2,z4,z5,z1111,z14]),(0,[z0,z2,z4,z5,z1341,z14]),(0,[z0,z103,z4,z5,z6,z92])],[(0,[z0,z2,z4,z5,z6,z1342]),(0,[z2,z4,z751,z48,z6,z14]),(0,[z0,z2,z4,z5,z1343,z6]),(0,[z0,z40,z2,z4,z1344,z14]),(0,[z0,z2,z5,z23,z232,z14]),(0,[z0,z2,z381,z4,z5,z90]),(0,[z0,z4,z5,z1266,z6,z14]),(0,[z0,z528,z2,z4,z24,z14])],[(0,[z0,z86,z2,z785,z5,z6]),(0,[z0,z40,z4,z5,z517,z14]),(0,[z0,z2,z9,z3,z5,z6]),(0,[z0,z382,z2,z4,z5,z789])],[(0,[z0,z2,z4,z5,z1345,z14]),(0,[z0,z2,z4,z5,z1346,z14]),(0,[z0,z2,z4,z5,z1347,z14]),(0,[z0,z40,z2,z9,z3,z5]),(0,[z0,z111,z4,z5,z6,z92]),(0,[z0,z2,z4,z5,z61,z14])],[(0,[z0,z2,z4,z5,z70,z16]),(0,[z0,z40,z2,z4,z217,z30]),(0,[z0,z40,z2,z156,z5,z14]),(0,[z0,z2,z156,z5,z110,z6]),(0,[z0,z2,z4,z5,z497,z16]),(0,[z0,z2,z5,z1348,z6,z30])],[(0,[z0,z2,z314,z4,z5,z30]),(0,[z0,z2,z4,z5,z6,z1349]),(0,[z0,z13,z2,z4,z16,z30]),(0,[z0,z2,z5,z6,z149,z835])],[(0,[z0,z1350,z2,z4,z5,z6]),(0,[z0,z2,z9,z4,z5,z403]),(0,[z2,z4,z5,z6,z767,z14]),(0,[z0,z2,z9,z5,z23,z125])],[(0,[z0,z2,z4,z5,z389,z195]),(0,[z2,z4,z5,z780,z6,z14]),(0,[z35,z0,z142,z82,z5,z14]),(0,[z35,z0,z13,z2,z9,z5]),(0,[z0,z2,z4,z492,z23,z14])],[(0,[z0,z2,z4,z5,z892,z6]),(0,[z0,z2,z1351,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z1352]),(0,[z119,z0,z2,z490,z5,z14])],[(0,[z131,z2,z4,z48,z6,z227]),(0,[z0,z2,z1353,z5,z6,z14]),(0,[z0,z115,z40,z4,z5,z66]),(0,[z0,z2,z3,z4,z24,z23])],[(0,[z0,z44,z4,z5,z214,z14]),(0,[z0,z2,z9,z4,z5,z214]),(0,[z0,z2,z4,z5,z6,z1354]),(0,[z35,z0,z9,z5,z87,z6]),(0,[z0,z13,z2,z4,z5,z64]),(0,[z0,z2,z4,z5,z6,z715]),(0,[z0,z2,z4,z5,z24,z313])],[(0,[z12,z753,z4,z5,z6,z14]),(0,[z0,z2,z937,z109,z5,z6]),(0,[z35,z0,z80,z9,z5,z6]),(0,[z35,z0,z2,z388,z5,z6]),(0,[z0,z40,z2,z167,z5,z14]),(0,[z0,z13,z2,z4,z5,z1355]),(0,[z0,z2,z3,z4,z5,z481]),(0,[z0,z9,z4,z5,z6,z222]),(0,[z0,z2,z3,z4,z5,z770])],[(0,[z0,z2,z4,z5,z1356,z14]),(0,[z0,z40,z2,z4,z5,z1267]),(0,[z0,z2,z388,z4,z5,z24]),(0,[z0,z2,z1357,z4,z5,z6])]],
   [[(0,[z0,z473,z283,z2,z4,z5]),(0,[z0,z2,z1358,z5,z6,z14]),(0,[z98,z2,z9,z51,z5,z6]),(0,[z0,z2,z4,z5,z6,z1359]),(0,[z0,z2,z4,z5,z24,z319]),(0,[z0,z2,z9,z4,z67,z23])],[(0,[z131,z2,z4,z48,z23,z14]),(0,[z0,z2,z4,z5,z1360,z14]),(0,[z0,z13,z2,z4,z5,z1361]),(0,[z0,z2,z4,z5,z110,z441])],[(0,[z0,z1362,z2,z4,z5,z14]),(0,[z171,z0,z473,z2,z5,z14]),(0,[z259,z0,z4,z5,z6,z30]),(0,[z0,z2,z4,z5,z89,z6]),(0,[z0,z2,z1363,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z1364]),(0,[z0,z1365,z4,z5,z6,z14]),(0,[z0,z1366,z2,z4,z6,z14]),(0,[z0,z40,z4,z5,z504,z14]),(0,[z0,z2,z4,z5,z396,z30]),(0,[z0,z40,z4,z5,z14,z505]),(0,[z0,z2,z3,z4,z5,z341]),(0,[z0,z2,z4,z5,z93,z14])],[(0,[z12,z164,z4,z5,z214,z14]),(0,[z0,z2,z4,z5,z146,z30]),(0,[z0,z2,z297,z4,z5,z23]),(0,[z0,z1,z2,z4,z217,z14]),(0,[z0,z2,z4,z5,z6,z1367]),(0,[z0,z13,z2,z5,z190,z14]),(0,[z0,z40,z541,z4,z5,z14]),(0,[z0,z2,z57,z4,z67,z6])],[(0,[z35,z0,z4,z5,z214,z14]),(0,[z0,z2,z4,z5,z6,z1368]),(0,[z0,z2,z4,z5,z96,z14]),(0,[z0,z172,z2,z4,z5,z319]),(0,[z0,z2,z3,z4,z5,z93]),(0,[z0,z2,z99,z4,z178,z6]),(0,[z0,z1147,z2,z4,z5,z14])],[(0,[z0,z40,z2,z216,z4,z14]),(0,[z131,z243,z4,z48,z6,z14]),(0,[z0,z2,z4,z5,z6,z1369]),(0,[z0,z2,z99,z107,z23,z14])],[(0,[z0,z2,z4,z5,z403,z195]),(0,[z33,z2,z4,z5,z780,z14]),(0,[z0,z2,z156,z5,z298,z14]),(0,[z0,z2,z81,z4,z5,z24])],[(0,[z0,z2,z305,z4,z5,z23]),(0,[z0,z13,z3,z4,z5,z87]),(0,[z0,z2,z156,z5,z6,z16]),(0,[z0,z2,z1370,z4,z5,z6]),(0,[z0,z2,z4,z5,z771,z16])],[(0,[z0,z279,z2,z4,z23,z14]),(0,[z0,z13,z4,z5,z145,z14]),(0,[z0,z2,z9,z4,z5,z146]),(0,[z0,z382,z80,z4,z5,z14]),(0,[z0,z80,z4,z168,z6,z30]),(0,[z0,z2,z9,z3,z5,z90])],[(0,[z0,z2,z4,z5,z1371,z14]),(0,[z0,z2,z4,z1372,z6,z14]),(0,[z0,z2,z4,z5,z6,z1373]),(0,[z0,z1374,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z1375,z14]),(0,[z0,z40,z2,z4,z5,z132]),(0,[z0,z2,z4,z5,z1376,z14]),(0,[z0,z2,z4,z5,z166,z113]),(0,[z0,z2,z4,z5,z1377,z14])],[(0,[z0,z13,z2,z4,z5,z14]),(0,[z0,z2,z432,z216,z4,z14]),(0,[z0,z1378,z2,z4,z5,z14]),(0,[z0,z2,z4,z45,z23,z30]),(0,[z0,z13,z2,z9,z5,z125])],[(0,[z98,z2,z51,z5,z6,z361]),(0,[z0,z13,z4,z5,z87,z14]),(0,[z0,z2,z1379,z5,z6,z14]),(0,[z0,z2,z4,z6,z16,z322]),(0,[z0,z134,z2,z3,z36,z6]),(0,[z0,z2,z4,z5,z1140,z14]),(0,[z0,z2,z77,z5,z137,z14]),(0,[z0,z2,z4,z5,z1259,z30])],[(0,[z35,z0,z306,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z1380]),(0,[z0,z1,z4,z45,z23,z14]),(0,[z0,z404,z4,z5,z6,z307])],[(0,[z0,z2,z4,z5,z1381,z14]),(0,[z0,z2,z4,z5,z150,z137]),(0,[z0,z2,z4,z5,z1382,z6]),(0,[z0,z2,z9,z561,z5,z6]),(0,[z0,z2,z4,z5,z1383,z14]),(0,[z0,z2,z4,z5,z23,z163]),(0,[z0,z2,z294,z5,z237,z14])],[(0,[z0,z1384,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z327,z30]),(0,[z638,z2,z51,z5,z6,z14]),(0,[z0,z13,z2,z297,z4,z5]),(0,[z0,z40,z4,z5,z14,z345])]],
   [[(0,[z0,z2,z4,z1385,z6,z14]),(0,[z0,z1386,z2,z4,z6,z14]),(0,[z0,z2,z1387,z4,z5,z14]),(0,[z0,z534,z2,z4,z5,z1129]),(0,[z0,z2,z4,z5,z24,z340]),(0,[z0,z2,z5,z1348,z24,z14])],[(0,[z0,z2,z4,z5,z1388,z14]),(0,[z0,z2,z4,z5,z63,z625]),(0,[z0,z2,z9,z5,z6,z364]),(0,[z0,z40,z343,z4,z5,z14]),(0,[z0,z2,z3,z927,z4,z5]),(0,[z0,z1389,z2,z4,z5,z14])],[(0,[z0,z2,z4,z5,z6,z30]),(0,[z0,z157,z283,z2,z4,z5]),(0,[z0,z1,z4,z45,z62,z14]),(0,[z0,z13,z2,z4,z5,z233])],[(0,[z131,z2,z265,z48,z6,z14]),(0,[z0,z1390,z2,z4,z5,z14]),(0,[z0,z2,z411,z5,z137,z14]),(0,[z0,z2,z4,z5,z6,z1391])],[(0,[z259,z98,z0,z5,z6,z14]),(0,[z0,z2,z1392,z4,z5,z14]),(0,[z462,z2,z4,z5,z34,z14]),(0,[z0,z2,z4,z5,z1393,z14]),(0,[z0,z2,z4,z5,z1394,z14]),(0,[z0,z2,z4,z5,z231,z30]),(0,[z0,z2,z9,z162,z5,z6]),(0,[z0,z2,z4,z5,z1195,z14]),(0,[z0,z4,z5,z6,z222,z16]),(0,[z0,z27,z2,z4,z67,z6])],[(0,[z0,z283,z2,z4,z5,z24]),(0,[z35,z0,z169,z5,z6,z14]),(0,[z0,z2,z74,z5,z137,z16]),(0,[z0,z225,z2,z4,z24,z14])],[(0,[z0,z2,z3,z4,z5,z403]),(0,[z0,z2,z4,z5,z6,z1395]),(0,[z0,z13,z2,z1095,z4,z5]),(0,[z0,z140,z2,z4,z690,z14]),(0,[z0,z2,z4,z5,z6,z1396]),(0,[z0,z447,z4,z5,z536,z6]),(0,[z0,z2,z4,z23,z14,z117])],[(0,[z0,z2,z1397,z5,z6,z14]),(0,[z0,z2,z4,z5,z1398,z14]),(0,[z0,z2,z4,z5,z1399,z14]),(0,[z0,z2,z216,z4,z6,z30]),(0,[z0,z2,z4,z5,z6,z1400]),(0,[z0,z2,z5,z6,z149,z250]),(0,[z0,z2,z4,z5,z378,z30]),(0,[z0,z2,z4,z5,z1401,z6]),(0,[z0,z2,z5,z901,z8,z14]),(0,[z0,z79,z4,z5,z466,z14])],[(0,[z0,z2,z4,z5,z6,z1402]),(0,[z0,z2,z4,z5,z6,z1403])],[(0,[z98,z2,z51,z5,z6,z328]),(0,[z0,z207,z4,z5,z6,z30]),(0,[z0,z382,z2,z4,z5,z728])],[(0,[z0,z2,z56,z5,z6,z724]),(0,[z0,z2,z3,z4,z5,z214]),(0,[z131,z13,z2,z4,z48,z14]),(0,[z0,z2,z4,z5,z1404,z14]),(0,[z0,z2,z4,z5,z1405,z14]),(0,[z0,z2,z314,z3,z4,z5]),(0,[z0,z2,z4,z5,z6,z1406]),(0,[z0,z40,z2,z4,z5,z173]),(0,[z0,z2,z4,z5,z275,z14]),(0,[z0,z2,z4,z5,z179,z337])],[(0,[z0,z2,z56,z9,z5,z6]),(0,[z259,z0,z4,z5,z24,z14]),(0,[z0,z2,z405,z36,z6,z14]),(0,[z0,z2,z1407,z5,z190,z6]),(0,[z0,z2,z4,z5,z341,z319])],[(0,[z0,z2,z1408,z4,z5,z6])],[(0,[z753,z105,z4,z5,z6,z14]),(0,[z0,z4,z5,z1409,z6,z14]),(0,[z0,z4,z5,z1410,z6,z14]),(0,[z98,z2,z3,z51,z5,z6]),(0,[z0,z2,z1411,z4,z5,z6]),(0,[z26,z2,z4,z38,z6,z16]),(0,[z0,z2,z4,z5,z24,z64]),(0,[z0,z2,z4,z5,z6,z1412])],[(0,[z0,z2,z4,z5,z280,z14]),(0,[z527,z2,z4,z5,z6,z73]),(0,[z35,z0,z331,z5,z6,z14]),(0,[z0,z2,z144,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z1413]),(0,[z0,z2,z4,z5,z1414,z14]),(0,[z0,z2,z4,z5,z389,z30]),(0,[z2,z4,z5,z6,z767,z73]),(0,[z0,z2,z4,z5,z210,z340]),(0,[z0,z2,z4,z43,z178,z6])]],
   [[(0,[z0,z2,z4,z1007,z6,z14]),(0,[z0,z447,z52,z5,z8,z14]),(0,[z0,z2,z4,z5,z1327,z14]),(0,[z0,z2,z5,z6,z803,z30])],[(0,[z0,z2,z4,z43,z121,z16])],[(0,[z0,z1415,z2,z4,z5,z14]),(0,[z0,z40,z2,z4,z5,z195]),(0,[z35,z0,z40,z9,z5,z6]),(0,[z0,z2,z4,z5,z1416,z14]),(0,[z0,z2,z1407,z4,z5,z6]),(0,[z0,z40,z2,z4,z5,z1417]),(0,[z0,z4,z5,z6,z777,z66])],[(0,[z0,z2,z9,z265,z5,z6]),(0,[z101,z13,z2,z4,z5,z73]),(0,[z0,z2,z9,z314,z4,z5]),(0,[z0,z2,z4,z5,z6,z1418]),(0,[z0,z2,z4,z5,z1419,z30])],[(0,[z0,z2,z1420,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z1421]),(0,[z0,z17,z4,z5,z6,z92]),(0,[z0,z2,z1422,z4,z5,z14]),(0,[z0,z2,z1423,z4,z5,z6]),(0,[z0,z2,z4,z5,z14,z1424]),(0,[z0,z2,z4,z5,z6,z1425]),(0,[z0,z2,z4,z5,z874,z14]),(0,[z0,z1426,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z860,z14])],[(0,[z0,z2,z109,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z1427]),(0,[z0,z40,z2,z9,z4,z5]),(0,[z0,z2,z4,z5,z6,z166]),(0,[z0,z2,z99,z107,z6,z16]),(0,[z0,z2,z52,z5,z901,z14]),(0,[z0,z2,z4,z463,z23,z14])],[(0,[z0,z2,z1428,z4,z5,z6]),(0,[z15,z2,z4,z5,z128,z14]),(0,[z0,z2,z4,z5,z6,z1429]),(0,[z0,z2,z9,z4,z1430,z6])],[(0,[z0,z2,z898,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z1431]),(0,[z0,z4,z5,z188,z6,z307]),(0,[z373,z2,z42,z4,z5,z6]),(0,[z0,z2,z5,z6,z14,z835])],[(0,[z0,z2,z1432,z4,z5,z6]),(0,[z0,z1433,z2,z4,z5,z14]),(0,[z0,z19,z2,z4,z67,z6])],[(0,[z50,z2,z274,z126,z5,z14]),(0,[z0,z2,z4,z1434,z5,z14]),(0,[z0,z13,z243,z4,z5,z14]),(0,[z131,z2,z4,z48,z302,z14]),(0,[z26,z0,z2,z4,z23,z30]),(0,[z0,z2,z4,z5,z1435,z6]),(0,[z35,z0,z379,z4,z5,z14]),(0,[z0,z40,z2,z347,z4,z5]),(0,[z0,z13,z2,z388,z4,z5]),(0,[z0,z2,z4,z31,z6,z30])],[(0,[z0,z2,z4,z5,z24,z14]),(0,[z0,z279,z157,z2,z4,z14]),(0,[z0,z2,z432,z9,z4,z5]),(0,[z0,z2,z4,z5,z6,z1436]),(0,[z0,z2,z4,z5,z1437,z6]),(0,[z0,z2,z4,z5,z182,z14]),(0,[z0,z2,z9,z4,z5,z93]),(0,[z0,z2,z74,z5,z237,z14]),(0,[z0,z2,z4,z5,z178,z23])],[(0,[z0,z1438,z2,z4,z5,z14]),(0,[z0,z2,z9,z142,z4,z5]),(0,[z0,z13,z40,z4,z5,z16]),(0,[z0,z2,z4,z896,z6,z14])],[(0,[z1439,z0,z2,z4,z5,z14]),(0,[z0,z1,z4,z45,z6,z16]),(0,[z0,z80,z2,z4,z67,z6])],[(0,[z0,z118,z2,z4,z23,z14]),(0,[z0,z2,z142,z4,z5,z16]),(0,[z0,z13,z256,z4,z5,z14]),(0,[z354,z2,z4,z5,z6,z344])],[(0,[z0,z2,z4,z5,z978,z328]),(0,[z0,z2,z4,z5,z23,z227]),(0,[z0,z2,z806,z5,z6,z14]),(0,[z0,z1440,z2,z4,z5,z14])]],
   [[(0,[z171,z0,z2,z5,z6,z30]),(0,[z0,z2,z4,z1441,z6,z14]),(0,[z0,z13,z2,z4,z5,z69]),(0,[z0,z2,z4,z5,z70,z66]),(0,[z0,z2,z4,z5,z6,z1417]),(0,[z0,z660,z40,z4,z5,z14]),(0,[z0,z1442,z2,z4,z5,z14]),(0,[z0,z2,z9,z4,z5,z96]),(0,[z0,z2,z107,z939,z6,z14]),(0,[z0,z2,z1443,z4,z5,z6]),(0,[z0,z4,z5,z1058,z23,z14])],[(0,[z0,z2,z4,z5,z1444,z14]),(0,[z0,z1445,z4,z5,z6,z14]),(0,[z0,z2,z99,z610,z6,z14]),(0,[z0,z13,z530,z4,z5,z14]),(0,[z0,z2,z3,z258,z5,z6]),(0,[z0,z2,z4,z565,z23,z14]),(0,[z0,z2,z4,z5,z63,z319]),(0,[z0,z2,z347,z4,z5,z23])],[(0,[z0,z2,z4,z5,z741,z14]),(0,[z0,z2,z4,z5,z24,z233])],[(0,[z0,z2,z4,z5,z1446,z6]),(0,[z0,z2,z4,z5,z6,z1156]),(0,[z0,z1,z4,z45,z6,z132]),(0,[z0,z2,z1447,z4,z5,z14]),(0,[z0,z2,z4,z5,z1448,z6])],[(0,[z0,z2,z500,z274,z4,z5]),(0,[z0,z243,z4,z5,z6,z227]),(0,[z15,z2,z4,z5,z349,z14]),(0,[z0,z1449,z2,z4,z5,z14]),(0,[z0,z13,z2,z4,z5,z733]),(0,[z0,z2,z77,z5,z512,z14])],[(0,[z0,z2,z4,z5,z6,z1450]),(0,[z0,z2,z4,z5,z1451,z14]),(0,[z35,z0,z9,z169,z5,z6]),(0,[z0,z134,z2,z89,z36,z6]),(0,[z0,z116,z4,z5,z6,z345])],[(0,[z0,z2,z4,z5,z6,z319])],[(0,[z0,z2,z4,z5,z204,z14]),(0,[z98,z2,z51,z5,z23,z14]),(0,[z0,z40,z666,z4,z5,z14]),(0,[z0,z2,z1452,z4,z5,z6]),(0,[z0,z2,z1453,z5,z6,z14]),(0,[z0,z134,z13,z2,z36,z14]),(0,[z0,z2,z9,z482,z5,z6])],[(0,[z0,z2,z4,z5,z1454,z14]),(0,[z0,z40,z2,z4,z652,z30]),(0,[z0,z2,z4,z5,z1455,z14]),(0,[z0,z404,z4,z5,z23,z14]),(0,[z270,z2,z394,z4,z5,z6])],[(0,[z0,z475,z2,z4,z5,z24]),(0,[z0,z243,z4,z5,z23,z14]),(0,[z0,z2,z4,z637,z6,z30]),(0,[z0,z2,z4,z5,z536,z24]),(0,[z0,z27,z2,z4,z6,z965])],[(0,[z0,z459,z13,z2,z4,z14]),(0,[z0,z2,z4,z5,z70,z30]),(0,[z0,z86,z2,z9,z5,z23]),(0,[z0,z2,z4,z5,z210,z14]),(0,[z0,z2,z499,z5,z494,z14])],[],[(0,[z0,z2,z4,z5,z6,z1456]),(0,[z0,z2,z4,z5,z1457,z14]),(0,[z0,z86,z44,z5,z6,z250]),(0,[z0,z2,z4,z5,z824,z14]),(0,[z0,z1128,z2,z4,z5,z14])],[(0,[z0,z2,z4,z5,z6,z766]),(0,[z0,z1458,z2,z4,z5,z6]),(0,[z0,z2,z4,z6,z14,z1459]),(0,[z0,z2,z1460,z4,z5,z6]),(0,[z0,z2,z4,z5,z1461,z14]),(0,[z0,z40,z2,z985,z4,z5]),(0,[z0,z2,z4,z5,z481,z16]),(0,[z0,z2,z4,z5,z23,z377])],[(0,[z0,z2,z1462,z5,z6,z14]),(0,[z0,z2,z4,z369,z6,z16]),(0,[z0,z40,z2,z57,z4,z5]),(0,[z0,z2,z9,z5,z6,z232])],[(0,[z0,z2,z1463,z4,z5,z6]),(0,[z0,z2,z274,z4,z5,z16]),(0,[z2,z4,z5,z34,z780,z14]),(0,[z0,z2,z1203,z5,z6,z14])]],
   [[(0,[z0,z2,z3,z265,z5,z6]),(0,[z0,z2,z5,z1464,z190,z6]),(0,[z0,z714,z2,z4,z5,z14]),(0,[z0,z2,z4,z36,z23,z30]),(0,[z0,z2,z4,z5,z7,z63]),(0,[z0,z2,z9,z5,z24,z494]),(0,[z0,z2,z4,z5,z6,z218])],[(0,[z0,z2,z4,z5,z1465,z14]),(0,[z0,z2,z274,z216,z4,z14]),(0,[z0,z2,z4,z5,z6,z1466]),(0,[z0,z2,z265,z5,z6,z227]),(0,[z0,z2,z4,z5,z267,z340]),(0,[z0,z2,z3,z4,z5,z878])],[(0,[z0,z2,z4,z5,z1467,z6]),(0,[z0,z2,z9,z320,z5,z6]),(0,[z0,z2,z388,z4,z5,z23])],[(0,[z0,z2,z4,z5,z6,z1468]),(0,[z0,z2,z4,z5,z280,z69]),(0,[z0,z2,z4,z5,z1469,z14]),(0,[z101,z2,z4,z5,z24,z73]),(0,[z0,z2,z167,z5,z6,z16])],[(0,[z0,z2,z4,z5,z1470,z14]),(0,[z0,z9,z4,z72,z5,z6]),(0,[z0,z2,z4,z5,z1471,z6]),(0,[z0,z2,z4,z5,z127,z24]),(0,[z0,z1,z13,z4,z45,z14]),(0,[z0,z2,z99,z4,z67,z6]),(0,[z0,z99,z107,z188,z6,z14]),(0,[z0,z2,z144,z5,z6,z149])],[(0,[z0,z2,z5,z1472,z6,z14]),(0,[z0,z2,z4,z5,z6,z1473]),(0,[z15,z397,z2,z4,z5,z14]),(0,[z0,z44,z4,z5,z231,z14]),(0,[z0,z2,z4,z5,z166,z10]),(0,[z0,z2,z5,z6,z1474,z30])],[(0,[z49,z40,z105,z4,z5,z14]),(0,[z0,z40,z2,z1136,z5,z14]),(0,[z0,z2,z4,z5,z341,z14]),(0,[z0,z2,z4,z5,z96,z909]),(0,[z0,z13,z2,z4,z5,z67]),(0,[z0,z2,z4,z5,z1475,z14]),(0,[z0,z2,z4,z5,z23,z961]),(0,[z0,z2,z5,z1348,z6,z14]),(0,[z0,z4,z5,z6,z827,z16])],[(0,[z12,z164,z4,z5,z327,z14]),(0,[z0,z2,z314,z4,z5,z14]),(0,[z0,z40,z2,z4,z5,z30]),(0,[z0,z40,z2,z99,z107,z14]),(0,[z0,z1476,z2,z4,z5,z14]),(0,[z0,z399,z2,z4,z6,z30])],[(0,[z0,z1477,z2,z4,z5,z14]),(0,[z0,z2,z1478,z5,z6,z14]),(0,[z0,z1,z4,z45,z6,z18]),(0,[z0,z1479,z2,z4,z5,z6]),(0,[z0,z13,z2,z4,z5,z123]),(0,[z0,z2,z4,z96,z23,z14]),(0,[z0,z2,z9,z4,z5,z298]),(0,[z0,z60,z4,z5,z23,z92])],[(0,[z171,z0,z2,z5,z24,z14]),(0,[z0,z2,z3,z142,z4,z5]),(0,[z0,z40,z2,z4,z5,z89])],[(0,[z12,z164,z4,z5,z6,z14]),(0,[z0,z2,z1480,z5,z6,z14]),(0,[z0,z2,z4,z5,z1481,z14]),(0,[z0,z2,z4,z5,z6,z1482]),(0,[z0,z2,z81,z4,z5,z23]),(0,[z0,z2,z4,z5,z376,z16])],[(0,[z0,z2,z4,z5,z6,z1483]),(0,[z0,z243,z265,z5,z6,z14]),(0,[z0,z2,z109,z5,z6,z69]),(0,[z0,z382,z4,z5,z45,z14]),(0,[z0,z2,z1269,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z239])],[(0,[z0,z2,z1096,z4,z5,z6]),(0,[z0,z2,z432,z4,z5,z30]),(0,[z0,z2,z4,z5,z23,z361]),(0,[z35,z0,z40,z411,z5,z14]),(0,[z0,z2,z52,z333,z5,z14]),(0,[z0,z2,z4,z5,z23,z307]),(0,[z0,z2,z81,z5,z6,z125])],[(0,[z0,z1484,z4,z5,z6,z14]),(0,[z35,z0,z4,z5,z231,z14]),(0,[z0,z2,z4,z5,z1485,z14]),(0,[z0,z379,z80,z4,z5,z14]),(0,[z0,z13,z2,z4,z5,z1486]),(0,[z0,z2,z3,z4,z5,z96]),(0,[z0,z115,z4,z5,z24,z66]),(0,[z0,z2,z347,z99,z107,z6])],[(0,[z0,z2,z4,z5,z1487,z14]),(0,[z0,z118,z2,z4,z6,z16]),(0,[z0,z2,z4,z5,z1488,z14]),(0,[z0,z13,z40,z9,z4,z5]),(0,[z0,z2,z4,z5,z1081,z14]),(0,[z0,z2,z4,z5,z205,z10]),(0,[z0,z2,z4,z5,z94,z443])],[(0,[z15,z2,z4,z5,z422,z14]),(0,[z0,z447,z4,z5,z34,z14]),(0,[z0,z2,z4,z5,z1489,z14]),(0,[z0,z2,z848,z4,z5,z14]),(0,[z0,z2,z4,z5,z1490,z6])]],
   [[(0,[z0,z2,z4,z1344,z6,z14]),(0,[z0,z2,z1491,z4,z5,z14]),(0,[z0,z459,z2,z265,z6,z14]),(0,[z0,z40,z207,z4,z5,z14]),(0,[z0,z2,z4,z5,z24,z69]),(0,[z0,z2,z4,z5,z1492,z14]),(0,[z0,z2,z4,z5,z1493,z14]),(0,[z0,z13,z2,z4,z5,z178]),(0,[z0,z2,z4,z6,z546,z30]),(0,[z0,z2,z4,z5,z23,z1126])],[(0,[z0,z2,z4,z5,z1494,z14]),(0,[z26,z2,z675,z4,z6,z14]),(0,[z0,z140,z2,z4,z5,z16]),(0,[z0,z40,z2,z144,z4,z5]),(0,[z0,z2,z4,z522,z23,z14]),(0,[z0,z2,z4,z5,z6,z1495])],[(0,[z0,z2,z4,z5,z1496,z14]),(0,[z0,z79,z2,z4,z5,z16]),(0,[z304,z0,z2,z333,z5,z14]),(0,[z0,z40,z2,z4,z1308,z14])],[(0,[z0,z2,z4,z5,z1497,z14]),(0,[z171,z0,z157,z2,z5,z14]),(0,[z0,z4,z5,z6,z1498,z14]),(0,[z0,z40,z383,z4,z5,z14]),(0,[z0,z2,z4,z5,z1499,z6]),(0,[z0,z40,z60,z4,z5,z92]),(0,[z0,z855,z2,z4,z5,z6]),(0,[z0,z78,z2,z4,z5,z166]),(0,[z0,z2,z4,z5,z1500,z14]),(0,[z0,z4,z5,z188,z23,z14]),(0,[z0,z2,z3,z4,z5,z886]),(0,[z0,z2,z4,z5,z94,z723])],[(0,[z0,z2,z1501,z5,z6,z14]),(0,[z0,z1502,z2,z4,z6,z14]),(0,[z0,z238,z2,z9,z5,z6]),(0,[z0,z4,z5,z824,z41,z14]),(0,[z781,z2,z4,z5,z6,z30])],[(0,[z0,z2,z4,z5,z6,z1503]),(0,[z0,z2,z4,z5,z6,z1184]),(0,[z0,z2,z4,z1430,z6,z14]),(0,[z0,z40,z4,z72,z5,z14]),(0,[z98,z0,z2,z81,z5,z6]),(0,[z0,z2,z9,z693,z5,z6]),(0,[z2,z4,z5,z780,z128,z14]),(0,[z0,z2,z5,z6,z232,z14]),(0,[z0,z534,z2,z4,z5,z16]),(0,[z0,z2,z4,z5,z1504,z14]),(0,[z0,z2,z5,z6,z1109,z14])],[(0,[z0,z11,z4,z72,z5,z6]),(0,[z0,z1505,z4,z5,z6,z14]),(0,[z0,z2,z4,z148,z23,z14])],[(0,[z0,z2,z4,z5,z6,z1361]),(0,[z98,z2,z51,z5,z6,z16]),(0,[z0,z2,z4,z5,z1506,z14]),(0,[z0,z2,z4,z5,z1507,z14]),(0,[z0,z2,z4,z24,z221,z14]),(0,[z0,z2,z4,z5,z1508,z14]),(0,[z0,z2,z3,z4,z5,z1204])],[(0,[z0,z2,z4,z5,z1509,z14]),(0,[z0,z13,z2,z500,z4,z5]),(0,[z0,z2,z4,z5,z302,z227]),(0,[z0,z2,z4,z5,z6,z1510]),(0,[z0,z1,z2,z4,z96,z14]),(0,[z0,z2,z4,z5,z1511,z14]),(0,[z0,z2,z74,z5,z137,z30]),(0,[z0,z2,z4,z5,z920,z16])],[(0,[z0,z40,z2,z4,z5,z263]),(0,[z0,z2,z4,z5,z1101,z14]),(0,[z0,z2,z4,z5,z23,z328]),(0,[z0,z2,z99,z265,z6,z14]),(0,[z0,z1512,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z1513])],[(0,[z0,z2,z1514,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z127]),(0,[z0,z2,z4,z5,z1515,z14]),(0,[z0,z40,z2,z4,z5,z1421]),(0,[z0,z2,z4,z5,z90,z14]),(0,[z0,z1516,z2,z4,z5,z14])],[(0,[z0,z40,z44,z4,z5,z14]),(0,[z0,z40,z2,z4,z5,z166]),(0,[z0,z2,z3,z5,z6,z232]),(0,[z0,z2,z1517,z4,z5,z6]),(0,[z0,z2,z9,z4,z5,z497]),(0,[z0,z2,z4,z5,z1003,z24])],[(0,[z0,z2,z4,z48,z217,z14]),(0,[z0,z2,z4,z5,z6,z1518]),(0,[z0,z2,z4,z5,z203,z16]),(0,[z0,z2,z4,z5,z267,z14])],[(0,[z171,z0,z279,z2,z6,z14]),(0,[z0,z2,z4,z5,z1519,z14]),(0,[z0,z2,z4,z5,z6,z1520])],[(0,[z0,z2,z4,z5,z214,z14]),(0,[z0,z2,z56,z3,z5,z6]),(0,[z2,z898,z126,z5,z6,z14]),(0,[z0,z2,z4,z5,z1521,z14]),(0,[z0,z40,z2,z4,z5,z7]),(0,[z0,z40,z4,z5,z575,z14]),(0,[z0,z660,z4,z5,z6,z66])],[(0,[z0,z1522,z2,z4,z5,z14]),(0,[z50,z2,z126,z5,z23,z14]),(0,[z0,z2,z4,z5,z1159,z14]),(0,[z0,z13,z2,z4,z43,z16]),(0,[z0,z2,z4,z5,z1012,z14]),(0,[z0,z2,z52,z5,z8,z16])]],
   [[(0,[z0,z1523,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z8,z166]),(0,[z0,z27,z2,z4,z61,z30])],[(0,[z0,z2,z4,z5,z6,z1524]),(0,[z0,z284,z4,z5,z6,z66]),(0,[z0,z2,z99,z939,z6,z14]),(0,[z0,z1525,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z23,z392])],[(0,[z49,z35,z0,z9,z5,z6]),(0,[z0,z1526,z2,z4,z5,z14]),(0,[z0,z243,z4,z5,z302,z14])],[(0,[z0,z2,z4,z5,z6,z1527]),(0,[z0,z2,z1071,z5,z6,z14]),(0,[z0,z571,z2,z4,z5,z324]),(0,[z0,z2,z4,z5,z240,z201])],[(0,[z0,z2,z9,z109,z5,z6]),(0,[z131,z2,z4,z48,z6,z16]),(0,[z1528,z0,z4,z5,z6,z14]),(0,[z0,z2,z4,z690,z23,z14]),(0,[z0,z2,z4,z5,z14,z1529])],[(0,[z554,z105,z4,z5,z6,z14]),(0,[z0,z40,z445,z4,z5,z14]),(0,[z0,z2,z4,z5,z1530,z14]),(0,[z0,z40,z2,z81,z4,z5]),(0,[z0,z2,z3,z4,z5,z298]),(0,[z0,z2,z4,z5,z1531,z14]),(0,[z0,z2,z4,z5,z6,z1532]),(0,[z0,z2,z4,z5,z6,z1533]),(0,[z0,z2,z4,z5,z811,z30])],[(0,[z0,z13,z118,z2,z4,z14]),(0,[z0,z2,z4,z5,z1534,z6]),(0,[z0,z404,z9,z4,z5,z6]),(0,[z0,z1036,z4,z5,z23,z14])],[(0,[z0,z2,z4,z5,z6,z263]),(0,[z0,z243,z9,z4,z5,z6]),(0,[z0,z2,z4,z217,z6,z30]),(0,[z0,z2,z9,z4,z75,z23])],[(0,[z12,z4,z623,z5,z6,z14]),(0,[z0,z207,z4,z5,z280,z14]),(0,[z0,z2,z1535,z4,z5,z6]),(0,[z0,z2,z4,z5,z745,z14]),(0,[z0,z2,z4,z5,z24,z123]),(0,[z0,z40,z2,z4,z5,z536]),(0,[z0,z40,z2,z4,z5,z313]),(0,[z0,z115,z4,z5,z341,z66])],[(0,[z0,z40,z2,z56,z5,z14]),(0,[z0,z40,z2,z3,z4,z5]),(0,[z0,z160,z2,z9,z5,z6])],[(0,[z0,z1384,z118,z2,z4,z6]),(0,[z0,z1536,z2,z4,z5,z6]),(0,[z0,z2,z5,z6,z14,z1537]),(0,[z249,z0,z2,z156,z5,z6]),(0,[z0,z2,z4,z5,z67,z24]),(0,[z0,z1338,z4,z5,z6,z14])],[(0,[z50,z72,z126,z5,z6,z14]),(0,[z0,z1538,z2,z4,z5,z14]),(0,[z0,z13,z433,z4,z5,z14]),(0,[z0,z40,z2,z4,z5,z319]),(0,[z0,z2,z9,z5,z6,z461]),(0,[z0,z2,z4,z5,z1243,z6])],[(0,[z0,z279,z2,z4,z6,z16]),(0,[z0,z1046,z4,z5,z6,z14]),(0,[z131,z599,z2,z4,z6,z14]),(0,[z28,z278,z2,z4,z5,z6]),(0,[z0,z2,z9,z4,z5,z203]),(0,[z0,z2,z9,z681,z5,z6])],[(0,[z0,z2,z4,z5,z6,z1539]),(0,[z0,z4,z5,z6,z14,z777])],[(0,[z0,z473,z2,z4,z5,z16]),(0,[z0,z2,z432,z3,z4,z5]),(0,[z0,z4,z5,z1007,z6,z14]),(0,[z0,z2,z3,z574,z5,z6]),(0,[z0,z134,z2,z36,z23,z14])],[(0,[z0,z2,z4,z5,z1540,z14]),(0,[z0,z2,z265,z5,z302,z14]),(0,[z0,z2,z297,z4,z5,z6]),(0,[z0,z13,z40,z4,z5,z30])]],
   [[(0,[z0,z2,z9,z274,z4,z5]),(0,[z0,z2,z4,z5,z1116,z328]),(0,[z0,z207,z109,z5,z6,z14]),(0,[z0,z2,z1541,z4,z5,z6]),(0,[z0,z1,z4,z45,z6,z30]),(0,[z0,z140,z2,z4,z5,z1025]),(0,[z0,z382,z40,z4,z5,z14]),(0,[z0,z2,z4,z5,z1542,z14])],[(0,[z98,z13,z2,z51,z5,z14]),(0,[z0,z2,z251,z5,z137,z14]),(0,[z0,z2,z142,z4,z5,z30]),(0,[z0,z40,z162,z4,z5,z14]),(0,[z0,z2,z4,z522,z6,z16])],[(0,[z0,z2,z4,z5,z1419,z14]),(0,[z15,z2,z4,z5,z127,z128]),(0,[z0,z2,z9,z5,z6,z400]),(0,[z0,z2,z4,z5,z1543,z14]),(0,[z0,z2,z4,z5,z24,z1544])],[(0,[z49,z283,z105,z4,z5,z6]),(0,[z0,z279,z283,z2,z4,z6]),(0,[z0,z2,z216,z4,z24,z14]),(0,[z26,z2,z9,z4,z38,z6]),(0,[z0,z13,z2,z4,z5,z122]),(0,[z0,z1545,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z1546]),(0,[z0,z2,z305,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1547]),(0,[z0,z2,z4,z5,z6,z1548]),(0,[z0,z2,z9,z1210,z4,z5]),(0,[z0,z2,z4,z23,z16,z30])],[(0,[z50,z2,z500,z126,z5,z6]),(0,[z0,z2,z4,z5,z711,z30])],[(0,[z0,z207,z4,z5,z24,z14]),(0,[z0,z2,z4,z5,z1549,z14]),(0,[z0,z40,z2,z4,z5,z218])],[(0,[z0,z2,z1550,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z313])],[(0,[z0,z2,z4,z1551,z5,z14]),(0,[z0,z2,z4,z5,z1552,z14]),(0,[z0,z534,z2,z9,z4,z5]),(0,[z0,z2,z4,z5,z210,z123]),(0,[z0,z115,z5,z6,z232,z66]),(0,[z0,z1553,z2,z4,z5,z14]),(0,[z0,z134,z2,z36,z6,z377]),(0,[z0,z2,z4,z5,z1554,z6]),(0,[z0,z2,z4,z5,z110,z7])],[(0,[z49,z171,z0,z5,z6,z14]),(0,[z0,z279,z2,z4,z1151,z14]),(0,[z0,z2,z4,z5,z1555,z14]),(0,[z0,z2,z4,z5,z496,z16]),(0,[z0,z2,z4,z1556,z5,z14]),(0,[z0,z2,z3,z4,z5,z497])],[(0,[z0,z2,z4,z5,z6,z1557]),(0,[z1558,z0,z2,z5,z6,z14]),(0,[z0,z1559,z4,z5,z6,z14]),(0,[z0,z2,z276,z5,z137,z14])],[(1,[z2,z4,z5,z780,z14]),(0,[z0,z2,z4,z5,z1560,z14]),(0,[z0,z2,z4,z5,z6,z1561]),(0,[z0,z2,z4,z5,z178,z1031])],[(0,[z0,z2,z4,z5,z403,z14]),(0,[z0,z40,z2,z4,z5,z340]),(0,[z0,z2,z5,z190,z23,z14]),(0,[z0,z2,z4,z5,z1464,z6])],[(0,[z0,z2,z4,z5,z1562,z14]),(0,[z0,z2,z4,z5,z1009,z6]),(0,[z0,z2,z4,z5,z536,z23]),(0,[z0,z2,z4,z5,z205,z441])],[(0,[z0,z2,z4,z5,z1166,z14]),(0,[z0,z2,z4,z5,z497,z30]),(0,[z0,z2,z4,z5,z6,z1563])],[(0,[z0,z4,z72,z5,z1059,z14]),(0,[z26,z2,z4,z38,z6,z195]),(0,[z0,z2,z4,z5,z1564,z6]),(0,[z0,z1565,z4,z5,z6,z14]),(0,[z35,z0,z2,z9,z5,z24]),(0,[z0,z2,z4,z5,z1566,z14]),(0,[z0,z27,z40,z2,z4,z30]),(0,[z0,z2,z4,z5,z1567,z14]),(0,[z0,z2,z4,z5,z179,z63]),(0,[z0,z2,z4,z5,z16,z1024])],[(0,[z0,z2,z1568,z4,z5,z6]),(0,[z0,z2,z4,z5,z1569,z14]),(0,[z0,z459,z2,z36,z6,z14]),(0,[z28,z2,z4,z5,z605,z6]),(0,[z0,z140,z2,z4,z5,z715]),(0,[z0,z2,z4,z5,z14,z1570]),(0,[z0,z2,z99,z107,z174,z14]),(0,[z0,z2,z4,z67,z6,z23]),(0,[z0,z2,z4,z5,z1196,z14])]],
   [[(0,[z0,z157,z2,z4,z5,z16]),(0,[z0,z2,z4,z260,z23,z14]),(0,[z1571,z2,z4,z5,z6,z14]),(0,[z0,z40,z2,z4,z5,z239]),(0,[z0,z2,z4,z217,z24,z14]),(0,[z0,z13,z2,z4,z5,z884]),(0,[z0,z2,z4,z24,z23,z16]),(0,[z0,z2,z4,z5,z63,z723])],[(0,[z0,z2,z4,z5,z1572,z14]),(0,[z0,z2,z3,z109,z5,z6]),(0,[z0,z2,z4,z5,z1573,z14]),(0,[z0,z2,z4,z5,z110,z543])],[(0,[z0,z2,z4,z5,z1574,z6]),(0,[z0,z2,z1575,z4,z5,z6]),(0,[z0,z432,z4,z72,z5,z14]),(0,[z0,z2,z274,z4,z5,z30]),(0,[z0,z2,z4,z5,z6,z1576])],[(0,[z0,z2,z4,z5,z6,z1326]),(0,[z50,z2,z126,z5,z496,z14]),(0,[z28,z2,z4,z5,z23,z29]),(0,[z0,z80,z2,z4,z217,z14]),(0,[z0,z13,z40,z4,z5,z166]),(0,[z0,z40,z2,z4,z16,z30]),(0,[z0,z404,z3,z4,z5,z6]),(0,[z0,z2,z4,z43,z6,z965])],[(0,[z0,z243,z3,z4,z5,z6]),(0,[z0,z1577,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z110,z319]),(0,[z0,z2,z3,z719,z4,z5]),(0,[z0,z2,z3,z4,z75,z23])],[(0,[z0,z2,z4,z5,z6,z1578]),(0,[z0,z1579,z2,z4,z5,z14]),(0,[z0,z2,z4,z6,z457,z30]),(0,[z0,z2,z4,z5,z1580,z14]),(0,[z0,z2,z57,z4,z5,z24])],[(0,[z0,z2,z4,z5,z1581,z14]),(0,[z0,z2,z4,z5,z6,z69]),(0,[z0,z2,z5,z6,z14,z1474]),(0,[z101,z0,z2,z4,z5,z70]),(0,[z0,z44,z5,z6,z461,z14]),(0,[z0,z2,z167,z5,z6,z30]),(0,[z0,z2,z4,z5,z6,z777]),(0,[z0,z2,z4,z5,z1582,z14])],[(0,[z12,z0,z379,z4,z5,z14]),(0,[z0,z2,z4,z5,z127,z23]),(0,[z0,z2,z4,z5,z1033,z6]),(0,[z0,z2,z4,z5,z1288,z6])],[(0,[z0,z2,z4,z5,z23,z456]),(0,[z0,z2,z4,z5,z1583,z14]),(0,[z0,z2,z4,z5,z1584,z6]),(0,[z15,z2,z704,z4,z5,z14]),(0,[z0,z2,z1585,z4,z5,z14]),(0,[z1013,z2,z4,z5,z6,z14])],[(0,[z0,z2,z4,z5,z1586,z14]),(0,[z0,z459,z2,z500,z4,z6]),(0,[z0,z2,z265,z5,z23,z14]),(0,[z0,z40,z4,z550,z5,z14]),(0,[z0,z2,z1587,z4,z5,z6]),(0,[z0,z2,z1588,z4,z5,z6]),(0,[z0,z13,z2,z4,z5,z250]),(0,[z0,z2,z3,z4,z5,z203]),(0,[z0,z2,z4,z5,z6,z340]),(0,[z0,z2,z4,z5,z1589,z14])],[(0,[z0,z2,z1590,z4,z5,z14]),(0,[z0,z534,z2,z4,z5,z1367])],[(0,[z0,z279,z2,z4,z6,z1197]),(0,[z0,z2,z4,z5,z1591,z14]),(0,[z0,z2,z4,z5,z6,z1592]),(0,[z0,z2,z1324,z4,z5,z6]),(0,[z270,z0,z2,z4,z5,z90]),(0,[z0,z2,z4,z5,z1593,z14]),(0,[z0,z2,z4,z43,z275,z16])],[(0,[z0,z2,z4,z5,z6,z1594]),(0,[z0,z2,z1595,z5,z6,z14]),(0,[z0,z2,z1596,z4,z5,z6]),(0,[z0,z40,z86,z2,z9,z5]),(0,[z0,z823,z2,z3,z4,z5])],[(0,[z0,z1597,z2,z4,z5,z14]),(0,[z0,z2,z3,z274,z4,z5]),(0,[z0,z2,z4,z5,z1598,z14]),(0,[z434,z0,z2,z4,z6,z30]),(0,[z0,z2,z4,z5,z1599,z14]),(0,[z0,z2,z1600,z4,z5,z14]),(0,[z249,z0,z325,z4,z5,z6]),(0,[z0,z379,z4,z5,z254,z14]),(0,[z0,z2,z4,z5,z376,z30])],[(0,[z0,z2,z4,z5,z1601,z14]),(0,[z0,z86,z44,z5,z203,z14]),(0,[z0,z2,z156,z5,z6,z30]),(0,[z0,z2,z81,z99,z5,z6])],[(0,[z0,z459,z2,z4,z23,z14]),(0,[z0,z379,z4,z5,z45,z14]),(0,[z0,z40,z2,z5,z190,z14]),(0,[z0,z13,z2,z4,z5,z909])]],
   [[(0,[z0,z2,z4,z5,z6,z1602]),(0,[z49,z118,z105,z4,z6,z14]),(0,[z35,z0,z295,z5,z6,z14]),(0,[z0,z2,z4,z5,z1603,z14]),(0,[z26,z2,z3,z4,z38,z6]),(0,[z0,z2,z52,z566,z5,z14]),(0,[z0,z1604,z2,z4,z5,z14]),(0,[z0,z13,z404,z4,z5,z14]),(0,[z0,z1605,z2,z4,z5,z14]),(0,[z0,z2,z144,z5,z36,z6]),(0,[z0,z2,z4,z5,z14,z1606]),(0,[z0,z2,z4,z5,z23,z76])],[(0,[z35,z507,z0,z5,z6,z14]),(0,[z0,z13,z40,z3,z4,z5]),(0,[z0,z2,z1296,z4,z5,z6])],[(0,[z0,z500,z4,z72,z5,z6]),(0,[z0,z379,z4,z5,z41,z14]),(0,[z0,z2,z4,z5,z1607,z14]),(0,[z0,z2,z4,z5,z94,z113]),(0,[z0,z2,z4,z5,z1608,z6]),(0,[z0,z2,z77,z9,z5,z24]),(0,[z0,z2,z4,z5,z178,z316]),(0,[z0,z2,z130,z5,z478,z14]),(0,[z0,z1124,z4,z5,z23,z14])],[(0,[z829,z171,z0,z2,z5,z6]),(0,[z0,z2,z1609,z4,z5,z14]),(0,[z0,z2,z4,z5,z24,z122]),(0,[z0,z2,z3,z535,z5,z6]),(0,[z0,z2,z4,z5,z6,z1610]),(0,[z0,z2,z3,z4,z5,z1611]),(0,[z0,z2,z4,z6,z14,z965])],[(0,[z259,z0,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z1612]),(0,[z0,z13,z2,z265,z5,z14]),(0,[z0,z2,z4,z217,z14,z30]),(0,[z0,z2,z4,z5,z1175,z6])],[(0,[z0,z86,z525,z5,z6,z14]),(0,[z0,z142,z44,z4,z5,z14]),(0,[z0,z2,z4,z5,z396,z14]),(0,[z0,z4,z1007,z45,z6,z14]),(0,[z0,z2,z1078,z167,z5,z6]),(0,[z0,z2,z4,z5,z1613,z14]),(0,[z0,z27,z2,z4,z24,z30])],[(0,[z0,z40,z2,z4,z5,z14]),(0,[z171,z0,z40,z2,z5,z14]),(0,[z0,z283,z2,z56,z5,z6]),(0,[z0,z4,z5,z6,z1614,z14]),(0,[z0,z2,z4,z5,z6,z1615]),(0,[z0,z1616,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z146,z14]),(0,[z0,z2,z4,z5,z6,z64]),(0,[z0,z2,z4,z661,z23,z14]),(0,[z0,z40,z2,z9,z5,z125]),(0,[z0,z13,z2,z4,z5,z793]),(0,[z0,z2,z4,z5,z1044,z16])],[(0,[z49,z475,z105,z4,z5,z6]),(0,[z0,z2,z9,z230,z5,z6]),(0,[z0,z2,z4,z5,z6,z1355]),(0,[z0,z4,z460,z45,z6,z14]),(1,[z0,z2,z5,z6,z835]),(0,[z0,z2,z4,z5,z23,z16])],[(0,[z0,z534,z2,z4,z5,z30]),(0,[z0,z2,z1241,z4,z5,z6]),(0,[z0,z1617,z2,z4,z5,z14]),(0,[z0,z2,z9,z4,z945,z6]),(0,[z0,z2,z347,z4,z5,z316]),(0,[z0,z2,z4,z5,z1165,z14]),(0,[z0,z2,z4,z5,z205,z181])],[(0,[z259,z0,z216,z4,z6,z14]),(0,[z0,z899,z207,z4,z5,z14]),(0,[z101,z2,z42,z4,z5,z6]),(0,[z28,z0,z2,z4,z5,z70]),(0,[z0,z2,z4,z5,z267,z123]),(0,[z0,z2,z4,z5,z217,z16]),(0,[z0,z13,z4,z5,z222,z14]),(0,[z0,z2,z4,z5,z6,z1618]),(0,[z0,z2,z5,z6,z835,z125])],[(0,[z50,z459,z2,z126,z6,z14]),(0,[z98,z2,z51,z5,z6,z30]),(0,[z0,z40,z2,z297,z4,z5]),(0,[z0,z1619,z2,z4,z5,z14]),(0,[z0,z4,z5,z6,z222,z30]),(0,[z0,z2,z1620,z4,z5,z6])],[(0,[z171,z0,z283,z2,z5,z6]),(0,[z0,z283,z2,z4,z5,z23]),(0,[z50,z0,z2,z81,z5,z6]),(0,[z0,z2,z432,z4,z5,z14]),(0,[z0,z2,z4,z5,z1340,z14]),(0,[z0,z464,z40,z4,z5,z14]),(0,[z0,z2,z5,z190,z6,z16]),(0,[z0,z134,z2,z388,z36,z6]),(0,[z0,z404,z4,z5,z6,z16]),(0,[z0,z447,z4,z5,z23,z14]),(0,[z197,z0,z169,z4,z5,z6]),(0,[z0,z2,z4,z5,z1082,z16])],[(0,[z0,z44,z484,z5,z6,z14]),(0,[z0,z243,z4,z5,z6,z16]),(0,[z0,z2,z1621,z5,z6,z14]),(0,[z2,z4,z5,z1622,z6,z14]),(0,[z2,z4,z5,z6,z14,z847]),(0,[z0,z2,z347,z4,z5,z6]),(0,[z0,z2,z4,z43,z24,z16])],[(0,[z0,z2,z4,z5,z1623,z14]),(0,[z0,z2,z1624,z4,z5,z6]),(0,[z0,z2,z4,z5,z23,z132]),(0,[z0,z40,z111,z4,z5,z14]),(0,[z0,z2,z4,z5,z316,z16])],[(0,[z0,z2,z4,z5,z1625,z14]),(0,[z0,z2,z4,z5,z6,z1626]),(0,[z1016,z0,z2,z4,z5,z14]),(0,[z0,z40,z2,z4,z5,z150]),(0,[z0,z2,z568,z5,z8,z14]),(0,[z0,z2,z4,z5,z1259,z14]),(0,[z55,z0,z2,z4,z67,z6]),(0,[z0,z284,z4,z5,z6,z161])],[(0,[z0,z2,z1271,z4,z5,z6]),(0,[z0,z2,z167,z5,z24,z14]),(0,[z0,z13,z2,z4,z5,z952]),(0,[z0,z2,z4,z6,z572,z16])]],
   [[(1,[z0,z2,z927,z4,z5]),(0,[z0,z2,z4,z5,z16,z113]),(0,[z0,z2,z74,z81,z5,z6])],[(0,[z0,z2,z4,z5,z327,z14]),(0,[z0,z13,z334,z4,z5,z14]),(0,[z329,z2,z4,z5,z34,z14]),(0,[z0,z2,z4,z415,z6,z30]),(0,[z0,z2,z4,z5,z1142,z24])],[(0,[z0,z2,z4,z5,z1627,z14]),(0,[z0,z157,z2,z9,z4,z5]),(0,[z0,z1628,z2,z4,z5,z6]),(0,[z0,z2,z99,z107,z6,z239]),(0,[z0,z2,z52,z5,z8,z30]),(0,[z0,z2,z4,z5,z1629,z6])],[(0,[z0,z2,z4,z5,z6,z1486]),(0,[z1017,z171,z0,z2,z5,z6]),(0,[z0,z1207,z4,z5,z6,z14]),(0,[z0,z4,z1630,z5,z6,z14]),(0,[z26,z2,z4,z38,z6,z30]),(0,[z0,z2,z4,z5,z6,z762]),(0,[z0,z13,z2,z1631,z4,z5]),(0,[z0,z2,z1631,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1632]),(0,[z0,z2,z1633,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z1102,z14]),(0,[z0,z1634,z2,z4,z5,z14]),(0,[z0,z2,z4,z582,z6,z16]),(0,[z35,z0,z82,z5,z23,z14]),(0,[z0,z2,z1635,z5,z6,z14])],[(0,[z0,z86,z2,z9,z5,z6]),(0,[z0,z40,z9,z44,z4,z5]),(0,[z0,z1636,z2,z4,z5,z14]),(0,[z0,z404,z5,z36,z6,z14]),(0,[z0,z2,z9,z4,z5,z903]),(0,[z0,z382,z2,z4,z5,z16])],[(0,[z50,z259,z0,z5,z6,z14]),(0,[z33,z2,z4,z5,z431,z14]),(0,[z434,z0,z2,z4,z24,z14]),(0,[z0,z2,z4,z367,z6,z16]),(0,[z0,z2,z4,z5,z231,z14]),(0,[z0,z379,z2,z4,z5,z16])],[(0,[z0,z2,z4,z5,z1637,z14]),(0,[z395,z2,z126,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z1638]),(0,[z131,z2,z4,z48,z6,z30]),(0,[z0,z2,z4,z5,z6,z1639]),(0,[z0,z2,z1640,z4,z5,z6]),(0,[z0,z692,z40,z4,z5,z14]),(0,[z0,z2,z156,z5,z24,z14]),(0,[z0,z2,z4,z5,z867,z23])],[(0,[z0,z2,z4,z5,z6,z1641]),(0,[z1034,z0,z2,z4,z5,z14]),(0,[z0,z2,z1642,z4,z5,z6]),(0,[z0,z2,z4,z5,z1643,z14]),(0,[z0,z140,z2,z4,z5,z166]),(0,[z0,z13,z2,z4,z5,z307]),(0,[z0,z2,z4,z5,z6,z1544]),(0,[z0,z2,z347,z4,z5,z1259])],[(0,[z50,z35,z0,z40,z5,z14]),(0,[z0,z2,z216,z4,z6,z14]),(0,[z0,z2,z265,z5,z6,z16]),(0,[z0,z2,z4,z5,z378,z14]),(0,[z0,z2,z4,z5,z24,z250]),(0,[z0,z596,z2,z4,z6,z30])],[(0,[z0,z1644,z2,z4,z5,z14]),(0,[z0,z1477,z243,z4,z5,z14]),(0,[z35,z0,z5,z498,z6,z14]),(0,[z35,z0,z142,z4,z5,z14]),(0,[z0,z2,z4,z5,z178,z90])],[(0,[z0,z2,z1645,z5,z6,z14]),(0,[z0,z207,z4,z5,z6,z14]),(0,[z0,z2,z4,z5,z6,z1646]),(0,[z0,z2,z4,z5,z6,z1647]),(0,[z0,z2,z4,z5,z150,z24]),(0,[z0,z2,z4,z5,z6,z1648]),(0,[z0,z115,z4,z5,z6,z345]),(0,[z0,z2,z9,z4,z988,z6]),(0,[z0,z2,z3,z5,z316,z149]),(0,[z0,z2,z4,z5,z6,z233])],[(0,[z0,z459,z2,z4,z6,z1127]),(0,[z0,z2,z1163,z109,z5,z6]),(0,[z35,z0,z40,z4,z5,z16]),(0,[z0,z175,z2,z9,z5,z6]),(0,[z0,z2,z99,z107,z6,z30]),(0,[z0,z447,z74,z4,z5,z14]),(0,[z0,z4,z5,z536,z6,z222]),(1,[z0,z2,z4,z67,z23]),(0,[z0,z2,z3,z4,z5,z1140])],[(0,[z26,z95,z2,z4,z6,z14]),(0,[z0,z4,z1649,z5,z6,z14]),(0,[z0,z2,z4,z5,z1650,z14]),(0,[z0,z13,z2,z4,z5,z163]),(0,[z0,z2,z388,z4,z5,z6]),(0,[z0,z2,z4,z5,z67,z23])],[(0,[z49,z279,z105,z4,z6,z14]),(0,[z101,z40,z2,z4,z5,z73]),(0,[z101,z2,z4,z5,z146,z73]),(0,[z35,z0,z3,z82,z5,z6]),(0,[z0,z2,z167,z5,z210,z14]),(0,[z418,z129,z2,z4,z5,z14]),(0,[z0,z2,z1651,z4,z5,z6]),(0,[z0,z2,z4,z75,z23,z76]),(0,[z329,z2,z4,z5,z448,z14])],[(0,[z0,z279,z2,z4,z6,z30]),(0,[z131,z486,z2,z4,z6,z14]),(0,[z0,z2,z4,z5,z1611,z14])]],
   [[(0,[z49,z473,z105,z4,z5,z14]),(0,[z0,z2,z4,z5,z1652,z6]),(0,[z50,z2,z9,z126,z5,z6]),(0,[z0,z2,z500,z4,z5,z24]),(0,[z0,z2,z4,z5,z6,z1653]),(0,[z0,z2,z4,z5,z94,z705]),(0,[z0,z86,z2,z5,z67,z6]),(0,[z0,z2,z4,z5,z6,z1654]),(0,[z0,z2,z347,z4,z5,z90])],[(0,[z0,z279,z40,z2,z4,z14]),(0,[z0,z473,z2,z4,z5,z30]),(0,[z0,z1,z207,z4,z6,z14]),(0,[z0,z2,z4,z5,z389,z14]),(0,[z0,z2,z9,z5,z619,z6]),(0,[z0,z4,z5,z87,z824,z14]),(0,[z0,z404,z4,z5,z174,z14])],[(0,[z0,z13,z86,z44,z5,z14]),(0,[z0,z2,z4,z5,z23,z18]),(0,[z0,z2,z4,z5,z6,z783]),(0,[z0,z2,z4,z5,z1655,z6]),(0,[z0,z1124,z4,z5,z6,z16])],[(0,[z0,z861,z2,z4,z5,z14]),(0,[z131,z2,z4,z48,z280,z14]),(0,[z0,z78,z2,z568,z5,z14]),(0,[z0,z13,z2,z4,z5,z1002]),(0,[z0,z2,z4,z107,z23,z30]),(0,[z0,z4,z5,z6,z1656,z14]),(0,[z0,z2,z1301,z5,z6,z14])],[(0,[z0,z2,z4,z1657,z6,z14]),(0,[z0,z13,z2,z11,z4,z5]),(0,[z0,z2,z1658,z5,z6,z14]),(0,[z0,z2,z1659,z4,z5,z6]),(0,[z0,z2,z4,z43,z217,z14]),(0,[z0,z1660,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z94,z316]),(0,[z0,z2,z57,z5,z6,z351]),(0,[z0,z2,z4,z5,z71,z63])],[(0,[z0,z13,z2,z4,z5,z328]),(0,[z0,z1661,z2,z4,z5,z14]),(0,[z0,z2,z81,z4,z5,z6]),(0,[z0,z447,z4,z5,z7,z6]),(0,[z199,z2,z291,z4,z5,z6])],[(0,[z2,z753,z4,z5,z6,z14]),(0,[z0,z140,z2,z9,z4,z5]),(0,[z0,z40,z2,z4,z1041,z14]),(0,[z0,z2,z4,z5,z298,z16]),(0,[z0,z4,z5,z188,z6,z16]),(0,[z0,z2,z4,z5,z497,z239]),(0,[z0,z4,z5,z7,z6,z222]),(0,[z0,z2,z4,z5,z23,z1025])],[(0,[z0,z79,z2,z9,z4,z5])],[(0,[z0,z279,z207,z4,z6,z14]),(0,[z0,z2,z4,z5,z1662,z14]),(0,[z0,z2,z9,z4,z5,z210]),(0,[z0,z2,z4,z5,z6,z1663]),(0,[z0,z2,z9,z5,z24,z125])],[(0,[z0,z2,z4,z5,z6,z1294]),(0,[z0,z2,z4,z5,z14,z1664]),(0,[z0,z2,z4,z471,z23,z14]),(0,[z35,z0,z79,z4,z5,z14]),(0,[z0,z2,z1665,z4,z5,z6])],[(0,[z0,z475,z2,z56,z5,z6]),(0,[z0,z13,z2,z305,z4,z5]),(0,[z0,z534,z2,z3,z4,z5]),(0,[z0,z379,z60,z4,z5,z14]),(0,[z0,z2,z9,z5,z494,z6])],[(0,[z131,z2,z109,z48,z6,z14]),(0,[z0,z40,z2,z4,z5,z69]),(0,[z0,z2,z4,z5,z1666,z14]),(0,[z0,z1667,z2,z4,z5,z14]),(0,[z0,z60,z444,z4,z5,z6]),(0,[z0,z447,z4,z5,z6,z16]),(0,[z0,z2,z3,z5,z521,z6]),(0,[z0,z2,z4,z5,z71,z114])],[(0,[z50,z2,z11,z126,z5,z6]),(0,[z26,z2,z4,z38,z24,z14]),(0,[z101,z2,z4,z5,z6,z73]),(0,[z55,z0,z2,z4,z896,z14])],[(0,[z0,z2,z4,z5,z6,z1668]),(0,[z0,z2,z56,z5,z23,z14]),(0,[z0,z2,z4,z5,z1669,z14]),(0,[z0,z2,z9,z4,z5,z204]),(0,[z0,z86,z2,z57,z5,z6]),(0,[z0,z2,z4,z5,z96,z845]),(0,[z0,z2,z482,z5,z8,z14]),(0,[z0,z2,z3,z5,z6,z393])],[(0,[z0,z2,z4,z5,z1670,z14]),(0,[z0,z2,z4,z5,z1671,z14]),(0,[z0,z449,z2,z4,z5,z543]),(0,[z0,z2,z4,z5,z6,z1672]),(0,[z0,z2,z4,z5,z1673,z14]),(0,[z0,z2,z9,z4,z5,z376])],[(0,[z0,z475,z2,z4,z5,z23]),(0,[z0,z1674,z2,z4,z5,z14]),(0,[z0,z2,z11,z274,z4,z5]),(0,[z0,z1675,z2,z4,z5,z14]),(0,[z0,z2,z4,z5,z6,z1676])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 472) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 472).take 469) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 941).take 460) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1401).take 368) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1769)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [472, 469, 460, 368] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 92).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 92).take 92).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 184).take 88).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 272).take 95).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 367).take 94).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 461).take 51).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [92, 92, 88, 95, 94, 51] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_nil pcend))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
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

end PEqualNP.Outside.L_meta_83719

theorem PEqualNP.Outside.L_meta_83719 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3936414336) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3936414336) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83719.solve