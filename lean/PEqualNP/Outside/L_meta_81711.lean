import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81711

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
  Nat.testBit (3941132520 * 2 ^ 32 + 3936937984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x8030a2c3606b70d8#64 ++ 0x100614586c0d6e1b#64 ++ 0xb9f1e7c7e3fff1ff#64 ++ 0x773e3cf8fc7ffe3f#64 : BitVec 256),
   (0x0a864958ad18b62a#64 ++ 0x0150c92b15a316c5#64 ++ 0xfe8e79f8fd18fe3b#64 ++ 0xbfd1cf3f1fa31fc7#64 : BitVec 256),
   (0x250b146d161d1b41#64 ++ 0x04a1628da2c3a368#64 ++ 0xff0f9e7f1e1f1fc5#64 ++ 0xdfe1f3cfe3c3e3f8#64 : BitVec 256),
   (0x17d01f801ba00db0#64 ++ 0x82fa03f0037401b6#64 ++ 0xdff01f801fe01ff9#64 ++ 0xfbfe03f003fc03ff#64 : BitVec 256),
   (0x6fefe0001fd6c000#64 ++ 0x4dfdfc0003fad800#64 ++ 0xefffe0001fffe006#64 ++ 0x1dfffc0003fffc00#64 : BitVec 256),
   (0x57fdffb6c0000000#64 ++ 0x2affbff6d8000000#64 ++ 0xf7ffffffe0000000#64 ++ 0x1efffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z1 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z2 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z3 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0xf7ffffffe0000000 0x1efffffffc000000

def z4 : W := mkw 0x6fefe9189fd6c622 0x4dfdfd2313fad8c4 0xeffff8381fffee06 0x9dffff0703fffdc0

def z5 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z6 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z7 : W := mkw 0xa50b146d367f7bd9 0x14a1628da6cfef7b 0xff0f9e7f1fffffff 0xffe1f3cfe3ffffff

def z8 : W := mkw 0x08064058a418b20a 0x0100c80b14831641 0x200e6078e018e002 0x0401cc0f1c031c00

def z9 : W := mkw 0x1550168012a00990 0x82aa02d002540132 0x0170060002e001c0 0x402e00c0005c0038

def z10 : W := mkw 0x6fefe9109fd6c000 0x4dfdfd2213fad800 0xfffff9f8ffffe006 0x1fffff3f1ffffc00

def z11 : W := mkw 0x57fdffb6d2000900 0x2affbff6da400120 0xfffffffffe001fc1 0xdfffffffffc003f8

def z12 : W := mkw 0x57fdffb6dba00db0 0xaaffbff6db7401b6 0xffffffffffe01ff9 0xfffffffffffc03ff

def z13 : W := mkw 0x77ffffffd61d1b41 0x2efffffffac3a368 0xfffffffffe1f1fc5 0xdfffffffffc3e3f8

def z14 : W := mkw 0x08064958a418b62a 0x0100c92b148316c5 0x300e79f8e018fe3b 0xa601cf3f1c031fc7

def z15 : W := mkw 0x280200001fd6c000 0x4500400003fad800 0x080000001fffe006 0x0100000003fffc00

def z16 : W := mkw 0x4ae4e00009c2c000 0x495c9c0001385800 0x00f0600001e0e002 0x001e0c00003c1c00

def z17 : W := mkw 0x5579b6a640000000 0x2aaf36d4c8000000 0xf77f9e7f00000000 0x1eeff3cfe0000000

def z18 : W := mkw 0x757bb6ef561d1b41 0x2eaf76ddeac3a368 0xff7f9e7f1e1f1fc5 0xdfeff3cfe3c3e3f8

def z19 : W := mkw 0x0000004020083008 0x0000000804010601 0x100001c0e0001039 0x220000381c000207

def z20 : W := mkw 0x402de036c0000000 0x2805bc06d8000000 0x200fe07fe0000000 0x0401fc0ffc000000

def z21 : W := mkw 0x0020a00000424000 0x0004140000084800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z22 : W := mkw 0x47ede036c0000000 0x28fdbc06d8000000 0xe7ffe07fe0000000 0x1cfffc0ffc000000

def z23 : W := mkw 0x250b142c16140b01 0x04a1628582c28160 0x460e18381c000e00 0x88c1c307038001c0

def z24 : W := mkw 0x2f8f5d7dbf1dbf6b 0x05f1ebafb7e3b7ed 0xff8fffffff1fffff 0xfff1ffffffe3ffff

def z25 : W := mkw 0x0a8649188d108622 0x0150c92311a210c4 0x460e18381c000e00 0x88c1c307038001c0

def z26 : W := mkw 0x77ffffffdfbd1ff1 0xaefffffffbf7a3fe 0xffffffffffff1ffd 0xffffffffffffe3ff

def z27 : W := mkw 0x6fcf40001fd6c000 0x4df9e80003fad800 0x4e0e00001fffe006 0x09c1c00003fffc00

def z28 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0x210f867f021f01c4 0x4421f0cfe043e038

def z29 : W := mkw 0x0000004020083008 0x0000000804010601 0xb88061c0e118f03b 0x37100c381c231e07

def z30 : W := mkw 0x2509142512050941 0x04a12284a240a128 0x01018607020701c4 0x402030c0e040e038

def z31 : W := mkw 0x2d0b146d1fdfdb41 0x45a1628da3fbfb68 0xff0f9e7f1fffffc7 0xdfe1f3cfe3fffff8

def z32 : W := mkw 0x0280090009000420 0x0050012001200084 0xde8019801d001e39 0xbbd0033003a003c7

def z33 : W := mkw 0x6fefe9001fd6c420 0x4dfdfd2003fad884 0xfffff9801ffffe3f 0xbfffff3003ffffc7

def z34 : W := mkw 0x000000001ba00db0 0x80000000037401b6 0x080000001fe01ff9 0xe100000003fc03ff

def z35 : W := mkw 0x17f0bf8240000000 0x02fe17f048000000 0xf7f1ffc7e0000000 0x1efe3ff8fc000000

def z36 : W := mkw 0x8aa6e95bed5bf66a 0x1154dd2b7dab7ecd 0xfe8ff9fffd1ffe3f 0xbfd1ff3fffa3ffc7

def z37 : W := mkw 0x1fd65f989fb08fb2 0x83facbf313f611f6 0xdffe1fb81fe01ff9 0xfbffc3f703fc03ff

def z38 : W := mkw 0x7fffffb6dff6cdb0 0xeffffff6dbfed9b6 0xffffffffffffffff 0xffffffffffffffff

def z39 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0x100007c7e00011f9 0x620000f8fc00023f

def z40 : W := mkw 0x97d01fc37ba93df8 0x92fa03f86f7527bf 0xdff01fc7ffe01ff9 0xfbfe03f8fffc03ff

def z41 : W := mkw 0x7fffffd8bffeffba 0xcffffffb17ffdff7 0xfffffff8ffffffff 0xffffffff1fffffff

def z42 : W := mkw 0x250b146d1fbd1ff1 0x84a1628da3f7a3fe 0xff0f9e7f1fff1ffd 0xffe1f3cfe3ffe3ff

def z43 : W := mkw 0x6feff4241fd6c000 0x4dfdfe8483fad800 0xfffffe7f1fffe006 0x1fffffcfe3fffc00

def z44 : W := mkw 0xd2f4ebd3e06b70d8 0x3a5e9d7a7c0d6e1b 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z45 : W := mkw 0x0a844910a900a42a 0x0150892215201485 0x00806180e100e03a 0x20100c301c201c07

def z46 : W := mkw 0x17d01f8000000000 0x02fa03f000000000 0xd7f01f8000000000 0x1afe03f000000000

def z47 : W := mkw 0x80000041204b7048 0x1000000824096e09 0x00000000001fe006 0x000000000003fc00

def z48 : W := mkw 0x10101f8000200db0 0x820203f0000401b6 0x10001f8000001ff9 0xe20003f0000003ff

def z49 : W := mkw 0x07e0a0001bc24000 0x00fc140003784800 0xeff1e0001fffe006 0x1dfe3c0003fffc00

def z50 : W := mkw 0x8010028260202098 0x100200504c040413 0x00000180e0000038 0x200000301c000007

def z51 : W := mkw 0xc7fde2c3606b70d8 0x18ffbc586c0d6e1b 0xffffe7c7e3fff1ff 0x7ffffcf8fc7ffe3f

def z52 : W := mkw 0x1fd65fd8bfb8bfba 0x83facbfb17f717f7 0xfffe7ff8fff8fffb 0xffffcfff1fff1fff

def z53 : W := mkw 0x00000910a000242a 0x0000012214000485 0x00000180e0000038 0x200000301c000007

def z54 : W := mkw 0x90101fc360293df8 0x920203f86c0527bf 0x10001fc7e0001ff9 0xe20003f8fc0003ff

def z55 : W := mkw 0x10001d3480000000 0x220003a690000000 0x0000183800000000 0x0000030700000000

def z56 : W := mkw 0x0000000000000000 0x0000000000000000 0x9880018001001039 0x3310003000200207

def z57 : W := mkw 0x028009001ba00db0 0x80500120037401b6 0xde8019801fe01ff9 0xfbd0033003fc03ff

def z58 : W := mkw 0x250b146d361d3b49 0x04a1628da6c3a769 0xff8fffffff1fffff 0xfff1ffffffe3ffff

def z59 : W := mkw 0x57edfd36c0000000 0x2afdbfa6d8000000 0x660ff87fe0000000 0x0cc1ff0ffc000000

def z60 : W := mkw 0x5070a28240000000 0x2a0e145048000000 0x0070000000000000 0x000e000000000000

def z61 : W := mkw 0xd7fdfff7e06b70d8 0x3affbffefc0d6e1b 0xffffffffe3fff1ff 0x7ffffffffc7ffe3f

def z62 : W := mkw 0xd7fdfff7e04b7048 0x3affbffefc096e09 0xf7ffffffe01fe006 0x1efffffffc03fc00

def z63 : W := mkw 0x0509142400000000 0x00a1228480000000 0xf70f9e7f00000000 0x1ee1f3cfe0000000

def z64 : W := mkw 0x0000146d00091b41 0x0000028da0012368 0x10001e7f00001fc1 0xc20003cfe00003f8

def z65 : W := mkw 0x47ede00000000000 0x08fdbc0000000000 0xe7ffe00000000000 0x1cfffc0000000000

def z66 : W := mkw 0x42ade936c0000000 0x2855bd26d8000000 0xf68ff9ffe0000000 0x1ed1ff3ffc000000

def z67 : W := mkw 0x02900b80092004b0 0x0052017001240096 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z68 : W := mkw 0x0010028000200090 0x0002005000040012 0x99f0078003e011f9 0x733e00f0007c023f

def z69 : W := mkw 0x80100283402100d0 0x100200506804201a 0x00000607000001c0 0x400000c0e0000038

def z70 : W := mkw 0x37db1fed161d1b41 0x06fb63fda2c3a368 0xffff9fff1e1f1fc5 0xdffff3ffe3c3e3f8

def z71 : W := mkw 0x280200491fdfdb41 0x4500400923fbfb68 0x080000001fffffc7 0xc100000003fffff8

def z72 : W := mkw 0x5ffdffb6c9c2c000 0x6bffbff6d9385800 0xf7ffffffe1e0e002 0x1efffffffc3c1c00

def z73 : W := mkw 0x7fffffb6dfd6c000 0x6ffffff6dbfad800 0xffffffffffffe006 0x1ffffffffffffc00

def z74 : W := mkw 0x57cd5d3480000000 0x2af9aba690000000 0x460e183800000000 0x08c1c30700000000

def z75 : W := mkw 0x87f0a2c37beb70d8 0x10fe14586f7d6e1b 0xfff1e7c7fffff1ff 0x7ffe3cf8fffffe3f

def z76 : W := mkw 0xa80200413ffff0d8 0x5500400827fffe1b 0x080000001ffff1ff 0x6100000003fffe3f

def z77 : W := mkw 0x5579b6a640000000 0x2aaf36d4c8000000 0x0171860700000000 0x002e30c0e0000000

def z78 : W := mkw 0x5ffffffeed18b62a 0x2bffffffdda316c5 0xfffffffffd18fe3b 0xbfffffffffa31fc7

def z79 : W := mkw 0x25091465120d1941 0x04a1228ca241a328 0xb9018647021f11c5 0x572030c8e043e238

def z80 : W := mkw 0x5fffffbecd108622 0x2bfffff7d9a210c4 0xf7fffffffc000e00 0x9effffffff8001c0

def z81 : W := mkw 0x47ede0001b800000 0x08fdbc0003700000 0xefffe0001fe00000 0x1dfffc0003fc0000

def z82 : W := mkw 0xf7fffffff67f7bd9 0x3efffffffecfef7b 0xffffffffffffffff 0xffffffffffffffff

def z83 : W := mkw 0x57fdffffc0091b41 0x2affbffff8012368 0xf7ffffffe0001fc1 0xdefffffffc0003f8

def z84 : W := mkw 0xa02ba06f645f7249 0x1405740dec8bee49 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z85 : W := mkw 0x47ede91080000000 0x08fdbd2210000000 0xf7fff9f8e0000000 0x1effff3f1c000000

def z86 : W := mkw 0x97f0bfc37beb7df8 0x92fe17f86f7d6fbf 0xfff1ffc7ffffffff 0xfffe3ff8ffffffff

def z87 : W := mkw 0x6fede0001bc6c000 0x4dfdbc000378d800 0x01f1e00003e7e006 0x003e3c00007cfc00

def z88 : W := mkw 0x0020a00000424000 0x0004140000084800 0x0171800002e70004 0x002e3000005ce000

def z89 : W := mkw 0x0000004100091040 0x0000000820012208 0xb9018647021f11c5 0x572030c8e043e238

def z90 : W := mkw 0x0002004804181200 0x0000400900830240 0xfe0e18781c181e01 0x9fc1c30f038303c0

def z91 : W := mkw 0x078d5d3480000000 0x00f1aba690000000 0xf78fffffe0000000 0x1ef1fffffc000000

def z92 : W := mkw 0x12945fb6c0000000 0x22528bf6d8000000 0xf68e7fffe0000000 0x1ed1cffffc000000

def z93 : W := mkw 0x6549000012840000 0x4ca9200002508000 0x0000000000000000 0x0000000000000000

def z94 : W := mkw 0x20020049161d1b41 0x0400400922c3a368 0x080000001e1f1fc5 0xc100000003c3e3f8

def z95 : W := mkw 0x52f4eb92c0000000 0x2a5e9d7258000000 0x00f06180e0000000 0x001e0c301c000000

def z96 : W := mkw 0x0a84491089008422 0x0150892211201084 0x0000000000000000 0x0000000000000000

def z97 : W := mkw 0x12d00b8000000000 0x025a017000000000 0x00f0018000000000 0x001e003000000000

def z98 : W := mkw 0x12d00b8009a004b0 0x825a017001340096 0x00f0018001e00038 0x201e0030003c0007

def z99 : W := mkw 0x7fdf5f801fb48db0 0xcffbebf003f691b6 0xdffe1f801fe01ff9 0xfbffc3f003fc03ff

def z100 : W := mkw 0x82b0abc3696b74f8 0x105615786d2d6e9f 0xfff1ffc7ffffffff 0xfffe3ff8ffffffff

def z101 : W := mkw 0x0280090009000420 0x0050012001200084 0x460018001c000e00 0x88c00300038001c0

def z102 : W := mkw 0x880200492d7bf6fa 0x1100400925af7edf 0x080000001fffffff 0xe100000003ffffff

def z103 : W := mkw 0x8ab6ebdbed7bf6fa 0x1156dd7b7daf7edf 0xffffffffffffffff 0xffffffffffffffff

def z104 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z105 : W := mkw 0x200b006d041d1241 0x0401600da083a248 0x200f807f001f0004 0x0401f00fe003e000

def z106 : W := mkw 0x0002004824183208 0x0000400904830641 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z107 : W := mkw 0x10101fb6c0000000 0x220203f6d8000000 0x10001fffe0000000 0x020003fffc000000

def z108 : W := mkw 0x57fdffb6c9000420 0x2affbff6d9200084 0xfffffffffd001e39 0xbfffffffffa003c7

def z109 : W := mkw 0x8020a00340434040 0x1004140068086808 0x0001800700070004 0x00003000e000e000

def z110 : W := mkw 0x2000000112050941 0x040000002240a128 0x00000000020701c4 0x400000000040e038

def z111 : W := mkw 0x001002c1002910d0 0x000200582005221a 0xb9f187c703ff11fd 0x773e30f8e07fe23f

def z112 : W := mkw 0x0502144816181b00 0x00a0428902c30360 0xff0e1e781e181fc1 0xdfe1c3cf03c303f8

def z113 : W := mkw 0xe82fe043645ff048 0x5d05fc086c8bfe09 0x200fe047e01fe006 0x0401fc08fc03fc00

def z114 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0x477f80001ee70004 0x08eff00003dce000

def z115 : W := mkw 0x8826e05be45bf24a 0x1104dc0b7c8b7e49 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z116 : W := mkw 0x0500140012000900 0x00a0028002400120 0xdf001e001e001fc1 0xdbe003c003c003f8

def z117 : W := mkw 0x6aefe0000dd6c000 0x4d5dfc0001bad800 0x20ffe00001ffe006 0x041ffc00003ffc00

def z118 : W := mkw 0x652ff47fd61d1b41 0x2ca5fe8ffac3a368 0xff0ffe7ffe1f1fc5 0xdfe1ffcfffc3e3f8

def z119 : W := mkw 0x57fdff8000000000 0x0affbff000000000 0xf7ffff8000000000 0x1efffff000000000

def z120 : W := mkw 0x17c01d001b800d20 0x82f803a0037001a4 0x460018001c000e00 0x88c00300038001c0

def z121 : W := mkw 0x403de2b6c0000000 0x2807bc56d8000000 0xb1ffe7ffe0000000 0x163ffcfffc000000

def z122 : W := mkw 0x355b16ed16bd1bd1 0x86ab62dda2d7a37a 0xff7f9e7f1eff1fc5 0xdfeff3cfe3dfe3f8

def z123 : W := mkw 0x6feff4001fd6c900 0x4dfdfe8003fad920 0xfffffe001fffffc7 0xdfffffc003fffff8

def z124 : W := mkw 0x250b140016140900 0x04a1628002c28120 0xff0f9e001e1f1fc5 0xdfe1f3c003c3e3f8

def z125 : W := mkw 0x682fe0000456c000 0x4d05fc00008ad800 0x200fe000001fe006 0x0401fc000003fc00

def z126 : W := mkw 0x6feff46d1fdfdb41 0x4dfdfe8da3fbfb68 0xfffffe7f1fffffc7 0xdfffffcfe3fffff8

def z127 : W := mkw 0x0284491080000000 0x0050892210000000 0xf68e79f8e0000000 0x1ed1cf3f1c000000

def z128 : W := mkw 0x07c000001b800000 0x00f8000003700000 0x460000001c000000 0x08c0000003800000

def z129 : W := mkw 0x10100b92c0000000 0x2202017258000000 0x00000180e0000000 0x000000301c000000

def z130 : W := mkw 0x0000000000000000 0x0000000000000000 0xa9018000021f0004 0x152030000043e000

def z131 : W := mkw 0x5ffffffee418b20a 0x2bffffffdc831641 0xf7ffffffe018e002 0x1efffffffc031c00

def z132 : W := mkw 0x12d00b8009a004b0 0x825a017001340096 0xdef019801de01e39 0xbbde033003bc03c7

def z133 : W := mkw 0x250b142516150941 0x04a16284a2c2a128 0xef0f86071e1f01c4 0x5de1f0c0e3c3e038

def z134 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0x99f007c7e3e011f9 0x733e00f8fc7c023f

def z135 : W := mkw 0x12d00b801ba00db0 0x825a0170037401b6 0x08f001801fe01ff9 0xe11e003003fc03ff

def z136 : W := mkw 0x6fefe0411fdfd040 0x4dfdfc0823fbfa08 0xffffe6471ffff1c7 0x5ffffcc8e3fffe38

def z137 : W := mkw 0x47ede00000424000 0x08fdbc0000084800 0xefffe00003ffe006 0x1dfffc00007ffc00

def z138 : W := mkw 0x77cf5d7d961d1b41 0x2ef9ebafb2c3a368 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z139 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0x117187c7e2e711fd 0x622e30f8fc5ce23f

def z140 : W := mkw 0xa52bb46f765f7b49 0x14a5768deecbef69 0xff0ffe7ffe1fffc7 0xdfe1ffcfffc3fff8

def z141 : W := mkw 0x0030a2c340091040 0x0006145868012208 0xb9f1e7c7e21f11c5 0x573e3cf8fc43e238

def z142 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0x10f067c7e1e0f1fb 0x621e0cf8fc3c1e3f

def z143 : W := mkw 0x8030b6ef606b7bd9 0x100616ddec0d6f7b 0xb9f1ffffe3ffffff 0xf73e3ffffc7fffff

def z144 : W := mkw 0x4ae4e00009c2c000 0x495c9c0001385800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z145 : W := mkw 0x0030a28240000000 0x0006145048000000 0xb1f1e7c7e0000000 0x163e3cf8fc000000

def z146 : W := mkw 0x57fdffb6c0424000 0x2affbff6d8084800 0xffffffffe3ffe006 0x1ffffffffc7ffc00

def z147 : W := mkw 0x080200483fb8bfba 0x8100400907f717f7 0x080000001ff8fffb 0xe100000003ff1fff

def z148 : W := mkw 0x4fefe0000d108000 0x09fdfc0001a21000 0xefffe0001d18e002 0x1dfffc0003a31c00

def z149 : W := mkw 0x8020a043604b7048 0x100414086c096e09 0x2001e047e01fe006 0x04003c08fc03fc00

def z150 : W := mkw 0x0aa6e958ad5af62a 0x0154dd2b15ab5ec5 0xfffff9f8fffffe3f 0xbfffff3f1fffffc7

def z151 : W := mkw 0xefffe2c37ffff0d8 0x5dfffc586ffffe1b 0xffffe7c7fffff1ff 0x7ffffcf8fffffe3f

def z152 : W := mkw 0x557df6b6c0000000 0x2aafbed6d8000000 0x217fe67fe0000000 0x042ffccffc000000

def z153 : W := mkw 0x0a8640000d108000 0x0150c80001a21000 0xee8e60001d18e002 0x1dd1cc0003a31c00

def z154 : W := mkw 0x52f4eb92c9a004b0 0xaa5e9d7259340096 0x00f06180e1e00038 0x201e0c301c3c0007

def z155 : W := mkw 0x0a964bd8ad38b6ba 0x0152c97b15a716d7 0xfffe7ff8fff8fffb 0xffffcfff1fff1fff

def z156 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0x660fe0001c1fe006 0x0cc1fc000383fc00

def z157 : W := mkw 0x0000004100091040 0x0000000820012208 0x08000000021f11c5 0x410000000043e238

def z158 : W := mkw 0xcaf4e2c369ebf0d8 0x595e9c586d3d7e1b 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z159 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0x46f019801de00e38 0xa8de033003bc01c7

def z160 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0x660f987f1c1f0e04 0x8cc1f30fe383e1c0

def z161 : W := mkw 0x17d01fb6dba00db0 0xa2fa03f6db7401b6 0xdff01fffffe01ff9 0xfbfe03fffffc03ff

def z162 : W := mkw 0x17c01d001ba00db0 0x82f803a0037401b6 0x4e0018001fe01ff9 0xe9c0030003fc03ff

def z163 : W := mkw 0x250b142c16140b01 0x04a1628582c28160 0xf70f9e7f1c000e00 0x9ee1f3cfe38001c0

def z164 : W := mkw 0xa53bb6ef767f7bd9 0x14a776ddeecfef7b 0xffffffffffffffff 0xffffffffffffffff

def z165 : W := mkw 0x0a864058ad18b20a 0x0150c80b15a31641 0xee8e6078fd18e002 0x1dd1cc0f1fa31c00

def z166 : W := mkw 0x8ab6ebdaed7af6ba 0x1156dd7b5daf5ed7 0xfefe79f8fdf8fe3b 0xbfdfcf3f1fbf1fc7

def z167 : W := mkw 0x080200080d108622 0x0100400101a210c4 0x000000001c000e00 0x80000000038001c0

def z168 : W := mkw 0x0fc64958bf98b62a 0x01f8c92b17f316c5 0xfffe79f8fff8fe3b 0xbfffcf3f1fff1fc7

def z169 : W := mkw 0x0000004900091b41 0x0000000920012368 0x0000000000001fc1 0xc0000000000003f8

def z170 : W := mkw 0x0a8649188d108622 0x0150c92311a210c4 0xee8e78381d18ee02 0x9dd1cf0703a31dc0

def z171 : W := mkw 0x0010028240000000 0x0002005048000000 0x100007c7e0000000 0x020000f8fc000000

def z172 : W := mkw 0x250b142c16140b01 0x04a1628582c28160 0xef0f98381e1f0e04 0x9de1f30703c3e1c0

def z173 : W := mkw 0x2f8f40001f148000 0x05f1e80003e29000 0xef8fe0001f1fe006 0x1df1fc0003e3fc00

def z174 : W := mkw 0x6fefe958bfdef62a 0x4dfdfd2b17fbdec5 0xfffff9f8fffffe3f 0xbfffff3f1fffffc7

def z175 : W := mkw 0xd7fdffb7c06340d0 0x3affbff6f80c681a 0xf7ffffffe2e701c4 0x5efffffffc5ce038

def z176 : W := mkw 0x6d2fe0001656c000 0x4da5fc0002cad800 0xef0fe0001e1fe006 0x1de1fc0003c3fc00

def z177 : W := mkw 0x4aafe97eed18b62a 0x2955fd2fdda316c5 0xfe8ff9fffd18fe3b 0xbfd1ff3fffa31fc7

def z178 : W := mkw 0x57fdffb6c0200090 0x2affbff6d8040012 0xffffffffe3e011f9 0x7ffffffffc7c023f

def z179 : W := mkw 0x0a864918ad10a62a 0x0150c92315a214c5 0x468e79b8fd00ee3a 0xa8d1cf371fa01dc7

def z180 : W := mkw 0x57fdff801ba00db0 0x8affbff0037401b6 0xffffff801fe01ff9 0xfffffff003fc03ff

def z181 : W := mkw 0x2a8f497dad1db66b 0x0551e92fb5a3b6cd 0xfe8ff9fffd1ffe3f 0xbfd1ff3fffa3ffc7

def z182 : W := mkw 0x0020a00000424000 0x0004140000084800 0x00f0600001e0e002 0x001e0c00003c1c00

def z183 : W := mkw 0x0509142412000900 0x00a1228482400120 0xff0f9e7f1e001fc1 0xdfe1f3cfe3c003f8

def z184 : W := mkw 0x07c000001b800000 0x00f8000003700000 0xcff000001fe00000 0x19fe000003fc0000

def z185 : W := mkw 0xeffff6ef7ffffbd9 0x5dfffeddefffff7b 0xffffffffffffffff 0xffffffffffffffff

def z186 : W := mkw 0x0000004000081000 0x0000000800010200 0xb800004000181001 0x1700000800030200

def z187 : W := mkw 0x080200482d18b62a 0x0100400905a316c5 0x080000001d18fe3b 0xa100000003a31fc7

def z188 : W := mkw 0x200b000004140000 0x0401600000828000 0x200f8000001f0004 0x0401f0000003e000

def z189 : W := mkw 0x7fffff801ff6cdb0 0xcffffff003fed9b6 0xffffff801fffffff 0xfffffff003ffffff

def z190 : W := mkw 0x680f400004148000 0x4d01e80000829000 0x000e000000000000 0x0001c00000000000

def z191 : W := mkw 0x57fdeb92c0000000 0x2affbd7258000000 0xe7ffe180e0000000 0x1cfffc301c000000

def z192 : W := mkw 0x8020a00260426008 0x100414004c084c01 0x00006000e000e002 0x00000c001c001c00

def z193 : W := mkw 0x17d01fd8bba83fba 0x82fa03fb177507f7 0xdff01ff8ffe01ff9 0xfbfe03ff1ffc03ff

def z194 : W := mkw 0x5579b6a652a00990 0xaaaf36d4ca540132 0x0171860702e001c0 0x402e30c0e05c0038

def z195 : W := mkw 0x0a8640402d18b008 0x0150c80805a31601 0xfe8e61c0fd18f03b 0x3fd1cc381fa31e07

def z196 : W := mkw 0x0010028000200090 0x0002005000040012 0x0170060002e001c0 0x402e00c0005c0038

def z197 : W := mkw 0x6569a00012c64000 0x4cad34000258c800 0x0171800002e70004 0x002e3000005ce000

def z198 : W := mkw 0x07c0000000000000 0x00f8000000000000 0xc7f0000000000000 0x18fe000000000000

def z199 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0x46fe79b8e0000000 0x08dfcf371c000000

def z200 : W := mkw 0x1fd45f90bba0adba 0x83fa8bf2177415b7 0xdff07f80ffe0fffb 0xfbfe0ff01ffc1fff

def z201 : W := mkw 0x52f4eb92c0000000 0x2a5e9d7258000000 0xf6fe79f8e0000000 0x1edfcf3f1c000000

def z202 : W := mkw 0x5549142400000000 0x2aa9228480000000 0x0000000000000000 0x0000000000000000

def z203 : W := mkw 0x280200483fdef62a 0x4500400907fbdec5 0x080000001ffffe3f 0xa100000003ffffc7

def z204 : W := mkw 0x80100bdbe02936fa 0x1002017b7c0526df 0x10001fffe0001ff9 0xe20003fffc0003ff

def z205 : W := mkw 0x57f4ff92c0000000 0x2afe9ff258000000 0xd7f07f80e0000000 0x1afe0ff01c000000

def z206 : W := mkw 0x503dffb6c0000000 0x2a07bff6d8000000 0x300fffffe0000000 0x0601fffffc000000

def z207 : W := mkw 0x2002000016140000 0x0400400002c28000 0x080000001e1f0004 0x0100000003c3e000

def z208 : W := mkw 0x6029a00000464000 0x4c0534000008c800 0x0001800000070004 0x000030000000e000

def z209 : W := mkw 0x1550168012a00990 0x82aa02d002540132 0xdf701e001ee01fc1 0xdbee03c003dc03f8

def z210 : W := mkw 0x00000958a008362a 0x0000012b140106c5 0x100019f8e0001e39 0xa200033f1c0003c7

def z211 : W := mkw 0x0002004904191240 0x0000400920832248 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z212 : W := mkw 0x9570b68352e349d0 0x92ae16d06a5c693a 0x0171860702e701c4 0x402e30c0e05ce038

def z213 : W := mkw 0x6feffd7dbfdfff6b 0x4dfdffafb7fbffed 0xffffffffffffffff 0xffffffffffffffff

def z214 : W := mkw 0x250b146c161c1b01 0x04a1628d82c38360 0xfe0e18781c181e01 0x9fc1c30f038303c0

def z215 : W := mkw 0x67efe00016140000 0x0cfdfc0002c28000 0xefffe0001e1f0004 0x1dfffc0003c3e000

def z216 : W := mkw 0x2d0b00001fd6c000 0x45a1600003fad800 0xef0f80001fffe006 0x1de1f00003fffc00

def z217 : W := mkw 0x801016ef60293bd9 0x100202ddec05277b 0x10001fffe0001ff9 0xe20003fffc0003ff

def z218 : W := mkw 0x0000000000000000 0x0000000000000000 0xa88060000118e002 0x15100c0000231c00

def z219 : W := mkw 0x57dd5fb6c0000000 0x2afbabf6d8000000 0x560e1fffe0000000 0x0ac1c3fffc000000

def z220 : W := mkw 0x10100b80002004b0 0x8202017000040096 0x0000018000000038 0x2000003000000007

def z221 : W := mkw 0x92f0ab8269e264b8 0x925e15704d3c4c97 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z222 : W := mkw 0x0a864910ad10a42a 0x0150c92215a21485 0xee8e6180fd18e03a 0x3dd1cc301fa31c07

def z223 : W := mkw 0x4fefe958ad18b62a 0x09fdfd2b15a316c5 0xfffff9f8fd18fe3b 0xbfffff3f1fa31fc7

def z224 : W := mkw 0x402de00000000000 0x0805bc0000000000 0x200fe00000000000 0x0401fc0000000000

def z225 : W := mkw 0x155016801ba00db0 0x82aa02d0037401b6 0x097006001fe01ff9 0xe12e00c003fc03ff

def z226 : W := mkw 0x5fcf5d3c8d108622 0x2bf9eba791a210c4 0x460e18381c000e00 0x88c1c307038001c0

def z227 : W := mkw 0x17d01f8012a00990 0x82fa03f002540132 0xd7f01f8002e001c0 0x5afe03f0005c0038

def z228 : W := mkw 0xc03de2f7e06b70d8 0x3807bc5efc0d6e1b 0xb9ffe7ffe3fff1ff 0x773ffcfffc7ffe3f

def z229 : W := mkw 0x0a844958a908b62a 0x0150892b152116c5 0x108079f8e100fe3b 0xa2100f3f1c201fc7

def z230 : W := mkw 0x15191fb6c0000000 0x22a323f6d8000000 0xf70f9fffe0000000 0x1ee1f3fffc000000

def z231 : W := mkw 0x6fcf40001f948000 0x4df9e80003f29000 0x460e00001c000000 0x08c1c00003800000

def z232 : W := mkw 0x0002004804181200 0x0000400900830240 0x200e007800180000 0x0401c00f00030000

def z233 : W := mkw 0x0002146d04191b41 0x0000428da0832368 0xfe0e1e7f1c181fc1 0xdfc1c3cfe38303f8

def z234 : W := mkw 0x80000041206b70d8 0x10000008240d6e1b 0x0800000003fff1ff 0x61000000007ffe3f

def z235 : W := mkw 0x0280090009000420 0x0050012001200084 0x0080018001000038 0x2010003000200007

def z236 : W := mkw 0x8ab4eb92e962e4ba 0x11569d725d2c5c97 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z237 : W := mkw 0x0509146d00091b41 0x00a1228da0012368 0xf70f9e7f00001fc1 0xdee1f3cfe00003f8

def z238 : W := mkw 0x6fefe0481fded200 0x4dfdfc0903fbda40 0xfffff8781ffffe07 0x9fffff0f03ffffc0

def z239 : W := mkw 0x7ffffffeffdef62a 0x6fffffffdffbdec5 0xfffffffffffffe3f 0xbfffffffffffffc7

def z240 : W := mkw 0x0a864959ad19b66a 0x0150c92b35a336cd 0xff8fffffff1fffff 0xfff1ffffffe3ffff

def z241 : W := mkw 0x6d6ba0001fd6c000 0x4dad740003fad800 0x097180001fffe006 0x012e300003fffc00

def z242 : W := mkw 0x000000482008362a 0x00000009040106c5 0x0000000000001e39 0xa0000000000003c7

def z243 : W := mkw 0xffffffc37ffffdf8 0xdffffff86fffffbf 0xffffffc7ffffffff 0xfffffff8ffffffff

def z244 : W := mkw 0x250b142d16150b41 0x04a16285a2c2a168 0x470f9e3f1e070fc4 0xc8e1f3c7e3c0e1f8

def z245 : W := mkw 0x57edfd3480000000 0x2afdbfa690000000 0xe7fff83800000000 0x1cffff0700000000

def z246 : W := mkw 0x17d45f909ba00db0 0x82fa8bf2137401b6 0xfffe7ff8ffe01ff9 0xffffcfff1ffc03ff

def z247 : W := mkw 0x57f4ff92dba00db0 0xaafe9ff25b7401b6 0xdff07f80ffe01ff9 0xfbfe0ff01ffc03ff

def z248 : W := mkw 0x2f8f546d1f1d9b41 0x05f1ea8da3e3b368 0xff8ffe7f1f1fffc7 0xdff1ffcfe3e3fff8

def z249 : W := mkw 0xa0020049367f7bd9 0x1400400926cfef7b 0x080000001fffffff 0xe100000003ffffff

def z250 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0x56001f801c001ff9 0xeac003f0038003ff

def z251 : W := mkw 0x278b1d6d1f1d1f61 0x04f163ada3e3a3ec 0xff8f9fff1f1f1ffd 0xfff1f3ffe3e3e3ff

def z252 : W := mkw 0x2000000012c64000 0x440000000258c800 0x0000000002e70004 0x00000000005ce000

def z253 : W := mkw 0x8030a283406340d0 0x10061450680c681a 0xb1f1e7c7e2e701c4 0x563e3cf8fc5ce038

def z254 : W := mkw 0x17d016801ba00990 0x82fa02d003740132 0xcff006001fe001c0 0x59fe00c003fc0038

def z255 : W := mkw 0x7fffff801fd6c000 0x4ffffff003fad800 0xffffff801fffe006 0x1ffffff003fffc00

def z256 : W := mkw 0x1ad44b90a9a0a4ba 0x835a897215341497 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z257 : W := mkw 0x0000091080000000 0x0000012210000000 0x100019f8e0000000 0x0200033f1c000000

def z258 : W := mkw 0x6fefe036dfd6c000 0x6dfdfc06dbfad800 0xefffe07fffffe006 0x1dfffc0ffffffc00

def z259 : W := mkw 0x251b16ed163d1bd1 0x04a362dda2c7a37a 0xffff9fff1fff1ffd 0xfffff3ffe3ffe3ff

def z260 : W := mkw 0x0800000009c2c000 0x4100000001385800 0x0000000001e0e002 0x00000000003c1c00

def z261 : W := mkw 0x7feffd349fd6c000 0x6ffdffa693fad800 0xeffff8381fffe006 0x1dffff0703fffc00

def z262 : W := mkw 0x0280090000000000 0x0050012000000000 0xd680198000000000 0x1ad0033000000000

def z263 : W := mkw 0xd579b6e7606b70d8 0x3aaf36dcec0d6e1b 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z264 : W := mkw 0x200b006d161d1b41 0x0401600da2c3a368 0x280f807f1e1f1fc5 0xc501f00fe3c3e3f8

def z265 : W := mkw 0x050b146c04181200 0x00a1628d80830240 0xff0f9e7f1c181e01 0x9fe1f3cfe38303c0

def z266 : W := mkw 0x80000001006340d0 0x10000000200c681a 0x0000000002e701c4 0x40000000005ce038

def z267 : W := mkw 0x452df436c0000000 0x28a5be86d8000000 0xf70ffe7fe0000000 0x1ee1ffcffc000000

def z268 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0xb90187c7e21f11fd 0x772030f8fc43e23f

def z269 : W := mkw 0xa53ba2c3767f70d8 0x14a774586ecfee1b 0xffffe7c7fffff1ff 0x7ffffcf8fffffe3f

def z270 : W := mkw 0x97f0bf827be26db8 0x92fe17f04f7c4db7 0xdff07f80ffe0fffb 0xfbfe0ff01ffc1fff

def z271 : W := mkw 0xd7fdfff7e02930d8 0x3affbffefc05261b 0xf7ffffffe00011f9 0x7efffffffc00023f

def z272 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0xb88067c7e118f1fb 0x77100cf8fc231e3f

def z273 : W := mkw 0x682fe0001fd6c000 0x4d05fc0003fad800 0x280fe0001fffe006 0x0501fc0003fffc00

def z274 : W := mkw 0x4024e012c0000000 0x28049c0258000000 0x00006000e0000000 0x00000c001c000000

def z275 : W := mkw 0x250b000016140000 0x04a1600002c28000 0xef0f80001e1f0004 0x1de1f00003c3e000

def z276 : W := mkw 0x57fdffb6db800d20 0xaaffbff6db7001a4 0xf7fffffffc000e00 0x9effffffff8001c0

def z277 : W := mkw 0xe579a2c372ef70d8 0x5caf34586e5dee1b 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z278 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0x3001e7c7e01ff1ff 0x66003cf8fc03fe3f

def z279 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0x560e19f8fc001e39 0xaac1c33f1f8003c7

def z280 : W := mkw 0x17f0bf801be24db0 0x82fe17f0037c49b6 0xfff1ff801fffffff 0xfffe3ff003ffffff

def z281 : W := mkw 0x0500144112091940 0x00a0028822412328 0xff019e471e1f1fc5 0xdfe033c8e3c3e3f8

def z282 : W := mkw 0x6fcf40001f948000 0x4df9e80003f29000 0xef0f80001e1f0004 0x1de1f00003c3e000

def z283 : W := mkw 0x90101ff7e02930d8 0x320203fefc05261b 0x10001fffe00011f9 0x620003fffc00023f

def z284 : W := mkw 0x5fcf5d7cad18b62a 0x2bf9ebaf95a316c5 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z285 : W := mkw 0x080200482d18b62a 0x0100400905a316c5 0xb88061c0fd18fe3b 0xb7100c381fa31fc7

def z286 : W := mkw 0x10001d0000000d20 0x820003a0000001a4 0x0000180000000e00 0x80000300000001c0

def z287 : W := mkw 0x8020a043604b7048 0x100414086c096e09 0xa9f1e047e3ffe006 0x153e3c08fc7ffc00

def z288 : W := mkw 0x17d01f8009000420 0x02fa03f001200084 0xdff01f801d001e39 0xbbfe03f003a003c7

def z289 : W := mkw 0x5af4eb8009e2c4b0 0xcb5e9d70013c5896 0x00f0618001e0e03a 0x201e0c30003c1c07

def z290 : W := mkw 0x57dd5fb49ba00db0 0xaafbabf6937401b6 0xdffe1fb81fe01ff9 0xfbffc3f703fc03ff

def z291 : W := mkw 0x280200493f1dbf6b 0x0500400927e3b7ed 0x080000001f1fffff 0xe100000003e3ffff

def z292 : W := mkw 0x17d91fa400000000 0x02fb23f480000000 0xf7ff9fff00000000 0x1efff3ffe0000000

def z293 : W := mkw 0x2fc200001fd6c000 0x45f8400003fad800 0xcff000001fffe006 0x19fe000003fffc00

def z294 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0x560e1e7f1c001fc1 0xcac1c3cfe38003f8

def z295 : W := mkw 0x080000002900a42a 0x0100000005201485 0x000000000100e03a 0x2000000000201c07

def z296 : W := mkw 0x278f5d7d961d1b41 0x04f1ebafb2c3a368 0xff8ffffffe1f1fc5 0xdff1ffffffc3e3f8

def z297 : W := mkw 0xa03ba2ef647f72d9 0x1407745dec8fee5b 0xb9ffe7ffe3fff1ff 0x773ffcfffc7ffe3f

def z298 : W := mkw 0x0a8649188d108622 0x0150c92311a210c4 0xde8e19b81d001e39 0xbbd1c33703a003c7

def z299 : W := mkw 0x682fe06d045fd241 0x4d05fc0da08bfa48 0x200fe07f001fe006 0x0401fc0fe003fc00

def z300 : W := mkw 0x4ae6e958addaf62a 0x495cdd2b15bb5ec5 0xfefe79f8fdf8fe3b 0xbfdfcf3f1fbf1fc7

def z301 : W := mkw 0x252ba00016564000 0x04a5740002cac800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z302 : W := mkw 0x8020a043604b7048 0x100414086c096e09 0xb881e1c7e11ff03f 0x37103c38fc23fe07

def z303 : W := mkw 0x0284491089000420 0x0050892211200084 0xfe8e79f8fd001e39 0xbfd1cf3f1fa003c7

def z304 : W := mkw 0x0030a28240200090 0x0006145048040012 0xb9f1e7c7e3e011f9 0x773e3cf8fc7c023f

def z305 : W := mkw 0x3fd21f801ff6cdb0 0xc7fa43f003fed9b6 0xdff01f801fffffff 0xfbfe03f003ffffff

def z306 : W := mkw 0x0a864958bfb8bfba 0x8150c92b17f717f7 0xfe8e79f8fff8fffb 0xffd1cf3f1fff1fff

def z307 : W := mkw 0x0020a00240000000 0x0004140048000000 0x2001e047e0000000 0x04003c08fc000000

def z308 : W := mkw 0x001002c020283098 0x0002005804050613 0xb9f067c0e3f8f1fb 0x773e0cf81c7f1e3f

def z309 : W := mkw 0x0a8640000d108000 0x0150c80001a21000 0x460e00001c000000 0x08c1c00003800000

def z310 : W := mkw 0x0000000000200090 0x0000000000040012 0x0800000003e011f9 0x61000000007c023f

def z311 : W := mkw 0x17d01f8012000900 0x02fa03f002400120 0xdff01f801e001fc1 0xdbfe03f003c003f8

def z312 : W := mkw 0x8ab4ebd3e96bf4fa 0x11569d7a7d2d7e9f 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z313 : W := mkw 0x12d00b8009a004b0 0x825a017001340096 0x99f0078003e011f9 0x733e00f0007c023f

def z314 : W := mkw 0x0000000000000000 0x0000000000000000 0xb08061c0e0000000 0x16100c381c000000

def z315 : W := mkw 0x57fdffb6d2a00990 0xaaffbff6da540132 0xf7ffffffe2e001c0 0x5efffffffc5c0038

def z316 : W := mkw 0x8030a283606360d8 0x100614506c0c6c1b 0x01f1e787e3e7e1fe 0x603e3cf0fc7cfc3f

def z317 : W := mkw 0x2d0b146d3f1dbf6b 0x05a1628da7e3b7ed 0xff0f9e7f1f1fffff 0xffe1f3cfe3e3ffff

def z318 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0x477f9e3f00000000 0x08eff3c7e0000000

def z319 : W := mkw 0x8030a283406340d0 0x10061450680c681a 0x0171860702e701c4 0x402e30c0e05ce038

def z320 : W := mkw 0x57cd5d3480000000 0x2af9aba690000000 0xf68e79f8e0000000 0x1ed1cf3f1c000000

def z321 : W := mkw 0x0000000012000900 0x0000000002400120 0x080000001e001fc1 0xc100000003c003f8

def z322 : W := mkw 0x2a864958bfdef62a 0x4550c92b17fbdec5 0xfe8e79f8fffffe3f 0xbfd1cf3f1fffffc7

def z323 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0x4e0e18381d18fe3b 0xa9c1c30703a31fc7

def z324 : W := mkw 0x20020049161d1b41 0x0400400922c3a368 0xfe0e18781e1f1fc5 0xdfc1c30f03c3e3f8

def z325 : W := mkw 0x0010028000200090 0x0002005000040012 0x10000780000011f9 0x620000f00000023f

def z326 : W := mkw 0x10101fd8a0283fba 0x820203fb140507f7 0x10001ff8e0001ff9 0xe20003ff1c0003ff

def z327 : W := mkw 0x37cb1d2c1f940f21 0x86f963a583f281e4 0x460e18381c000e00 0x88c1c307038001c0

def z328 : W := mkw 0x6fcf542c1f948b01 0x4df9ea8583f29160 0x460e18381c000e00 0x88c1c307038001c0

def z329 : W := mkw 0x00000958a008362a 0x0000012b140106c5 0xb88079f8e118fe3b 0xb7100f3f1c231fc7

def z330 : W := mkw 0x9ff6ffdbfffbfffa 0x93fedffb7fff7fff 0xffffffffffffffff 0xffffffffffffffff

def z331 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0x01f0078003e001f8 0x603e00f0007c003f

def z332 : W := mkw 0x17d01f801b800d20 0x82fa03f0037001a4 0xd7f01f801c000e00 0x9afe03f0038001c0

def z333 : W := mkw 0x080200482418b20a 0x0100400904831641 0x000000000018e002 0x0000000000031c00

def z334 : W := mkw 0x37db1fed1fbd1ff1 0x86fb63fda3f7a3fe 0xffff9fff1fff1ffd 0xfffff3ffe3ffe3ff

def z335 : W := mkw 0x17f0bf825ba00db0 0x82fe17f04b7401b6 0xfff1ffc7ffe01ff9 0xfffe3ff8fffc03ff

def z336 : W := mkw 0xd2f4eb92e0626098 0x3a5e9d725c0c4c13 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z337 : W := mkw 0x001002801ba00db0 0x80020050037401b6 0x99f007801fe01ff9 0xf33e00f003fc03ff

def z338 : W := mkw 0x0000004020083008 0x0000000804010601 0x20006040e018e002 0x04000c081c031c00

def z339 : W := mkw 0x0000140000000900 0x0000028000000120 0x10001e0000001fc1 0xc20003c0000003f8

def z340 : W := mkw 0xafbfffffff7ffffb 0x15f7ffffffefffff 0xffffffffffffffff 0xffffffffffffffff

def z341 : W := mkw 0x0286495884181200 0x0050c92b10830240 0xfe8e79f8fc181e01 0x9fd1cf3f1f8303c0

def z342 : W := mkw 0x000000001b800000 0x0000000003700000 0x080000001fe00000 0x0100000003fc0000

def z343 : W := mkw 0x97d01fc13beb7df8 0x92fa03f8277d6fbf 0xdff01f801fffffff 0xfbfe03f003ffffff

def z344 : W := mkw 0x57fdfffee008362a 0x2affbfffdc0106c5 0xf7ffffffe0001e39 0xbefffffffc0003c7

def z345 : W := mkw 0x02b4eb92c0000000 0x00569d7258000000 0xf7ffffffe0000000 0x1efffffffc000000

def z346 : W := mkw 0x280200000456c000 0x45004000008ad800 0x00000000001fe006 0x000000000003fc00

def z347 : W := mkw 0xa832a2c37ffff0d8 0x550654586ffffe1b 0xb9f1e7c7fffff1ff 0x773e3cf8fffffe3f

def z348 : W := mkw 0x6fcf49189f948622 0x4df9e92313f290c4 0x460e18381c000e00 0x88c1c307038001c0

def z349 : W := mkw 0x8030a28260626098 0x100614504c0c4c13 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z350 : W := mkw 0x0fc640001f908000 0x01f8c80003f21000 0xeffe60001ff8e002 0x1dffcc0003ff1c00

def z351 : W := mkw 0x07801d001b000d20 0x00f003a0036001a4 0xdf801f801f001ff9 0xfbf003f003e003ff

def z352 : W := mkw 0x0284491080000000 0x0050892210000000 0x460e183800000000 0x08c1c30700000000

def z353 : W := mkw 0x10101ffee008362a 0x220203ffdc0106c5 0x10001fffe0001e39 0xa20003fffc0003c7

def z354 : W := mkw 0x351b1fffd61d1b41 0x26a363fffac3a368 0xff0f9ffffe1f1fc5 0xdfe1f3ffffc3e3f8

def z355 : W := mkw 0x82b4ebd3e06b70d8 0x10569d7a7c0d6e1b 0xffffffffe3fff1ff 0x7ffffffffc7ffe3f

def z356 : W := mkw 0x12c0090009800420 0x8258012001300084 0x0000000000000000 0x0000000000000000

def z357 : W := mkw 0x10101fb6c0200db0 0xa20203f6d80401b6 0x10001fffe0001ff9 0xe20003fffc0003ff

def z358 : W := mkw 0x17d01fc03ba83db8 0x82fa03f8077507b7 0xfff07fc0fff8fffb 0xfffe0ff81fff1fff

def z359 : W := mkw 0x2d0f547db61dbb4b 0x05a1ea8fb6c3b769 0xff0ffe7ffe1fffc7 0xdfe1ffcfffc3fff8

def z360 : W := mkw 0x250b1d7db61d3f6b 0x04a163afb6c3a7ed 0xff0f9ffffe1f1ffd 0xffe1f3ffffc3e3ff

def z361 : W := mkw 0x77fdffb6d2c64000 0x6effbff6da58c800 0xf7ffffffe2e70004 0x1efffffffc5ce000

def z362 : W := mkw 0x200b146d041d1b41 0x0401628da083a368 0x300f9e7f001f1fc5 0xc601f3cfe003e3f8

def z363 : W := mkw 0x1550168000000000 0x02aa02d000000000 0x0170060000000000 0x002e00c000000000

def z364 : W := mkw 0x8ab6e2c36d7bf0d8 0x1156dc586daf7e1b 0xffffe7c7fffff1ff 0x7ffffcf8fffffe3f

def z365 : W := mkw 0x0000004100091040 0x0000000820012208 0x20018047001f0004 0x04003008e003e000

def z366 : W := mkw 0x08064058ad18b62a 0x0100c80b15a316c5 0x280e6078fd18fe3b 0xa501cc0f1fa31fc7

def z367 : W := mkw 0x8020a043604b7048 0x100414086c096e09 0xb901e647e21ff1c7 0x57203cc8fc43fe38

def z368 : W := mkw 0x0a8640482d18b62a 0x0150c80905a316c5 0xee8e60001d18fe3b 0xbdd1cc0003a31fc7

def z369 : W := mkw 0x8030abdbe06b76fa 0x1006157b7c0d6edf 0xb9f1ffffe3ffffff 0xf73e3ffffc7fffff

def z370 : W := mkw 0x52fdebb6c0000000 0x2a5fbd76d8000000 0x20ffe1ffe0000000 0x041ffc3ffc000000

def z371 : W := mkw 0x27cb146d1f9d1b41 0x04f9628da3f3a368 0xffff9e7f1fff1fc5 0xdffff3cfe3ffe3f8

def z372 : W := mkw 0x2002146d161d1b41 0x0400428da2c3a368 0x18001e7f1e1f1fc5 0xc30003cfe3c3e3f8

def z373 : W := mkw 0x0000142c00000b01 0x0000028580000160 0x0000183800000e00 0x80000307000001c0

def z374 : W := mkw 0x4ac4400009808000 0x4958880001301000 0x0000000000000000 0x0000000000000000

def z375 : W := mkw 0x97f0bfc3606b70d8 0x12fe17f86c0d6e1b 0xfff1ffc7e3fff1ff 0x7ffe3ff8fc7ffe3f

def z376 : W := mkw 0x280200001ff6cdb0 0xc500400003fed9b6 0x080000001fffffff 0xe100000003ffffff

def z377 : W := mkw 0x0a865d7dad19bf6b 0x0150cbafb5a337ed 0xfe8e7ffffd18fffb 0xffd1cfffffa31fff

def z378 : W := mkw 0x57fffffec4181200 0x2affffffd8830240 0xfffffffffc181e01 0x9fffffffff8303c0

def z379 : W := mkw 0x0a8649108d108000 0x0150c92211a21000 0xfe8e79f8fd18e002 0x1fd1cf3f1fa31c00

def z380 : W := mkw 0x8832a2cb6d7bf6fa 0x110654596daf7edf 0xb9f1e7c7ffffffff 0xf73e3cf8ffffffff

def z381 : W := mkw 0x5579b6a640000000 0x2aaf36d4c8000000 0xb1f1e7c7e0000000 0x163e3cf8fc000000

def z382 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0x20f1e1c7e1ffe03e 0x241e3c38fc3ffc07

def z383 : W := mkw 0x20020049041d1241 0x040040092083a248 0x00000000001f0004 0x000000000003e000

def z384 : W := mkw 0x400d403480000000 0x2801a80690000000 0x000e003800000000 0x0001c00700000000

def z385 : W := mkw 0x08064058a418b20a 0x0100c80b14831641 0xfe0e7878fc18fe03 0x9fc1cf0f1f831fc0

def z386 : W := mkw 0x0000000000000000 0x0000000000000000 0x89f0000003e00000 0x113e0000007c0000

def z387 : W := mkw 0x6569a00012c64000 0x4cad34000258c800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z388 : W := mkw 0x0a844910a900a42a 0x0150892215201485 0xde807980fd00fe3b 0xbbd00f301fa01fc7

def z389 : W := mkw 0x8020a041206b70d8 0x10041408240d6e1b 0xa9f1e00003fff1ff 0x753e3c00007ffe3f

def z390 : W := mkw 0x17d01f8000200090 0x02fa03f000040012 0xdff01f8003e011f9 0x7bfe03f0007c023f

def z391 : W := mkw 0x6fcf4958bf9cb62a 0x4df9e92b17f396c5 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z392 : W := mkw 0x0000004100091040 0x0000000820012208 0x10000647000011c1 0x420000c8e0000238

def z393 : W := mkw 0x0002000004100000 0x0000400000820000 0xee0e00001c180000 0x1dc1c00003830000

def z394 : W := mkw 0x250b006d161d1241 0x04a1600da2c3a248 0xef0f807f1e1f0004 0x1de1f00fe3c3e000

def z395 : W := mkw 0x7feffd001fd6cd20 0xcffdffa003fad9a4 0xeffff8001fffee06 0x9dffff0003fffdc0

def z396 : W := mkw 0x5af4eb92e900a42a 0x2b5e9d725d201485 0x00f06180e100e03a 0x201e0c301c201c07

def z397 : W := mkw 0x0509000000000000 0x00a1200000000000 0xe70f800000000000 0x1ce1f00000000000

def z398 : W := mkw 0x252bb46d165f5b41 0x04a5768da2cbeb68 0xfffffe7f1fffffc7 0xdfffffcfe3fffff8

def z399 : W := mkw 0x0000000012a00990 0x8000000002540132 0x0000000002e001c0 0x40000000005c0038

def z400 : W := mkw 0x0000004800081200 0x0000000900010240 0x1000187800001e01 0x8200030f000003c0

def z401 : W := mkw 0x15101f8012200db0 0x82a203f0024401b6 0xdf001f801e001ff9 0xfbe003f003c003ff

def z402 : W := mkw 0x80000041202930d8 0x100000082405261b 0x00000000000011f9 0x600000000000023f

def z403 : W := mkw 0x67ede00012c64000 0x4cfdbc000258c800 0xe7ffe00002e70004 0x1cfffc00005ce000

def z404 : W := mkw 0x10101f801ba00db0 0x820203f0037401b6 0x18001f801fe01ff9 0xe30003f003fc03ff

def z405 : W := mkw 0x6fffe2825fd6c000 0x4dfffc504bfad800 0xffffe7c7ffffe006 0x1ffffcf8fffffc00

def z406 : W := mkw 0xcaf4e28269e2e098 0x595e9c504d3c5c13 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z407 : W := mkw 0x355916a512a509d1 0x86ab22d4a254a13a 0x0171860702e701c4 0x402e30c0e05ce038

def z408 : W := mkw 0x0020a00000000000 0x0004140000000000 0xa1f1e00000000000 0x143e3c0000000000

def z409 : W := mkw 0x57cd5d349b800d20 0xaaf9aba6937001a4 0x460e18381c000e00 0x88c1c307038001c0

def z410 : W := mkw 0x800000413beb7df8 0x90000008277d6fbf 0x080000001fffffff 0xe100000003ffffff

def z411 : W := mkw 0x17d01f8009a004b0 0x82fa03f001340096 0xd7f01f8001e00038 0x3afe03f0003c0007

def z412 : W := mkw 0x2509000012040000 0x04a1200002408000 0x0101800002070004 0x002030000040e000

def z413 : W := mkw 0x2822a0001fd6c000 0x4504540003fad800 0xa9f1e0001fffe006 0x153e3c0003fffc00

def z414 : W := mkw 0x6fefe06d1fdfd241 0x4dfdfc0da3fbfa48 0xefffe07f1fffe006 0x1dfffc0fe3fffc00

def z415 : W := mkw 0x0539b6a640000000 0x00a736d4c8000000 0xf7ffffffe0000000 0x1efffffffc000000

def z416 : W := mkw 0x80000041206b70d8 0x10000008240d6e1b 0xb88061c0e3fff1ff 0x77100c381c7ffe3f

def z417 : W := mkw 0x0000091880000622 0x00000123100000c4 0x0000183800000e00 0x80000307000001c0

def z418 : W := mkw 0x57fdffb6db800000 0x2affbff6db700000 0xffffffffffe00000 0x1ffffffffffc0000

def z419 : W := mkw 0x57cd5d3480000000 0x2af9aba690000000 0xf70f9e7f00000000 0x1ee1f3cfe0000000

def z420 : W := mkw 0x8032a2cb647b72d8 0x100654596c8f6e5b 0xffffffffffffffff 0xffffffffffffffff

def z421 : W := mkw 0xefffe2835ff7c0d0 0x5dfffc506bfef81a 0xefffe6071fffe1c6 0x5dfffcc0e3fffc38

def z422 : W := mkw 0x0509146500091040 0x00a1228ca0012208 0xff0f9e7f021f11c5 0x5fe1f3cfe043e238

def z423 : W := mkw 0x8a864959ad7bf6fa 0x1150c92b35af7edf 0xfe8e79f8ffffffff 0xffd1cf3f1fffffff

def z424 : W := mkw 0x1ad64bd8adb8b6ba 0x835ac97b15b716d7 0xfefe79f8fdf8fe3b 0xbfdfcf3f1fbf1fc7

def z425 : W := mkw 0x17c01d0000000000 0x02f803a000000000 0x4600180000000000 0x08c0030000000000

def z426 : W := mkw 0x2f8f5d7cbf1cbf2b 0x05f1ebaf97e397e5 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z427 : W := mkw 0x07c000001ba00db0 0x80f80000037401b6 0xcff000001fe01ff9 0xf9fe000003fc03ff

def z428 : W := mkw 0x0510168012200990 0x00a202d002440132 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z429 : W := mkw 0x7ffff6801ff6c990 0xcffffed003fed932 0xefffe6001fffe1c6 0x5dfffcc003fffc38

def z430 : W := mkw 0x200200491fbd1ff1 0x8400400923f7a3fe 0x080000001fff1ffd 0xe100000003ffe3ff

def z431 : W := mkw 0x0009002400000000 0x0001200480000000 0x200f807f00000000 0x0401f00fe0000000

def z432 : W := mkw 0x6fcf40001f948000 0x4df9e80003f29000 0xcffe00001fe00000 0x19ffc00003fc0000

def z433 : W := mkw 0x10101f8000200db0 0x820203f0000401b6 0x99f01f8003e01ff9 0xf33e03f0007c03ff

def z434 : W := mkw 0x2002000816140b01 0x0400400102c28160 0x000000001c000e00 0x80000000038001c0

def z435 : W := mkw 0x2f8f4958bf1cb62a 0x05f1e92b17e396c5 0xff8ff9f8ff1ffe3f 0xbff1ff3f1fe3ffc7

def z436 : W := mkw 0x0500140012000900 0x00a0028002400120 0x01000600020001c0 0x402000c000400038

def z437 : W := mkw 0x2a864959bf1dbf6b 0x0550c92b37e3b7ed 0xfe8e79f8ff1fffff 0xffd1cf3f1fe3ffff

def z438 : W := mkw 0x02844950a0083008 0x0050892a14010601 0xfe8e79f8e118f03b 0x3fd1cf3f1c231e07

def z439 : W := mkw 0x17c01d001b800d20 0x82f803a0037001a4 0xcff018001fe00e00 0x99fe030003fc01c0

def z440 : W := mkw 0x0000090000000420 0x0000012000000084 0x1000198000001e39 0xa2000330000003c7

def z441 : W := mkw 0x2509142512050941 0x04a12284a240a128 0xdf019e071e071fc5 0xdbe033c0e3c0e3f8

def z442 : W := mkw 0x5ffdffb6e900a42a 0x2bffbff6dd201485 0xf7ffffffe100e03a 0x3efffffffc201c07

def z443 : W := mkw 0x6fefe0491fdfdb41 0x4dfdfc0923fbfb68 0xefffe0001fffffc7 0xddfffc0003fffff8

def z444 : W := mkw 0x52c4491080000000 0x2a58892210000000 0x0000000000000000 0x0000000000000000

def z445 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0x2171e647e2ffe1c6 0x442e3cc8fc5ffc38

def z446 : W := mkw 0x7579b68012e64990 0xceaf36d0025cc932 0x0171860002e701c4 0x402e30c0005ce038

def z447 : W := mkw 0x8a964bdbed39b6fa 0x1152c97b7da736df 0xfe8e7ffffd18fffb 0xffd1cfffffa31fff

def z448 : W := mkw 0x7fffffffff1dbf6b 0x2fffffffffe3b7ed 0xffffffffff1fffff 0xffffffffffe3ffff

def z449 : W := mkw 0x07c009001b800420 0x00f8012003700084 0xdff019801fe01e39 0xbbfe033003fc03c7

def z450 : W := mkw 0x57f9bfa640000000 0x2aff37f4c8000000 0xd7f19f8700000000 0x1afe33f0e0000000

def z451 : W := mkw 0x250b142c16140b01 0x04a1628582c28160 0xdf0e1e381e001fc1 0xdbe1c3c703c003f8

def z452 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0x4e0e18381e1f1fc5 0xc9c1c30703c3e3f8

def z453 : W := mkw 0x10101f8000000000 0x020203f000000000 0x10001f8000000000 0x020003f000000000

def z454 : W := mkw 0x6fefe0000456c000 0x4dfdfc00008ad800 0xe7ffe000001fe006 0x1cfffc000003fc00

def z455 : W := mkw 0x801002c1206b70d8 0x10020058240d6e1b 0x99f0078003fff1ff 0x733e00f0007ffe3f

def z456 : W := mkw 0x7fcf5d001f948d20 0xcff9eba003f291a4 0x460e18001c000e00 0x88c1c300038001c0

def z457 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0x08f06180e3fff1ff 0x611e0c301c7ffe3f

def z458 : W := mkw 0x1fc65d58bf98bf2a 0x83f8cbab17f317e5 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z459 : W := mkw 0x57fdfff7c0091040 0x2affbffef8012208 0xffffffffe21f11c5 0x5ffffffffc43e238

def z460 : W := mkw 0xd579b6a7406340d0 0x3aaf36d4e80c681a 0x0171860702e701c4 0x402e30c0e05ce038

def z461 : W := mkw 0x15501f8012a00db0 0x82aa03f0025401b6 0x11701f8002e01ff9 0xe22e03f0005c03ff

def z462 : W := mkw 0xefefe0413ffff0d8 0x5dfdfc0827fffe1b 0xefffe0001ffff1ff 0x7dfffc0003fffe3f

def z463 : W := mkw 0x1010168000200990 0x820202d000040132 0x00000600000001c0 0x400000c000000038

def z464 : W := mkw 0x250b000016140000 0x04a1600002c28000 0x460e00001c000000 0x08c1c00003800000

def z465 : W := mkw 0x5fffffb6cd108000 0x2bfffff6d9a21000 0xfffffffffd18e002 0x1fffffffffa31c00

def z466 : W := mkw 0xe579a28352e740d0 0x5caf34506a5ce81a 0x0171860702e701c4 0x402e30c0e05ce038

def z467 : W := mkw 0x77ffffffc41d1241 0x2efffffff883a248 0xf7ffffffe01f0004 0x1efffffffc03e000

def z468 : W := mkw 0x08064058a418b20a 0x0100c80b14831641 0xb88e61f8e118f03b 0x3711cc3f1c231e07

def z469 : W := mkw 0x250b146d041d1241 0x04a1628da083a248 0xf70f9e7f001f0004 0x1ee1f3cfe003e000

def z470 : W := mkw 0x57f9bfa65ba00db0 0xaaff37f4cb7401b6 0xdff19f871fe01ff9 0xfbfe33f0e3fc03ff

def z471 : W := mkw 0x0ab6ebdaed18b62a 0x0156dd7b5da316c5 0xfffffffffd18fe3b 0xbfffffffffa31fc7

def z472 : W := mkw 0x8000004360093048 0x100000086c012609 0x00000047e0000000 0x00000008fc000000

def z473 : W := mkw 0x8020a043606b70d8 0x100414086c0d6e1b 0x2801e047e3fff1ff 0x65003c08fc7ffe3f

def z474 : W := mkw 0x6fefe058bfdef20a 0x4dfdfc0b17fbde41 0xefffe078ffffe006 0x1dfffc0f1ffffc00

def z475 : W := mkw 0x2f8f5d7d9f1d9f63 0x05f1ebafb3e3b3ec 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z476 : W := mkw 0x27cb00001f940000 0x04f9600003f28000 0xefff80001fff0004 0x1dfff00003ffe000

def z477 : W := mkw 0x8030a2c37beb7df8 0x900614586f7d6fbf 0xb9f1e7c7ffffffff 0xf73e3cf8ffffffff

def z478 : W := mkw 0x6ae6e0001fd6c000 0x4d5cdc0003fad800 0x08f060001fffe006 0x011e0c0003fffc00

def z479 : W := mkw 0x0000000100010040 0x0000000020002008 0x01018607020701c4 0x402030c0e040e038

def z480 : W := mkw 0x101016a640000000 0x220202d4c8000000 0x0000060700000000 0x000000c0e0000000

def z481 : W := mkw 0x6fffe2801ff6c090 0x4dfffc5003fed812 0xffffe7801ffff1ff 0x7ffffcf003fffe3f

def z482 : W := mkw 0x9030bff7e06b70d8 0x320617fefc0d6e1b 0xb9f1ffffe3fff1ff 0x773e3ffffc7ffe3f

def z483 : W := mkw 0x00000036c0000000 0x20000006d8000000 0x0000007fe0000000 0x0000000ffc000000

def z484 : W := mkw 0x0500146d12091b41 0x00a0028da2412368 0xdf001e7f1e001fc1 0xdbe003cfe3c003f8

def z485 : W := mkw 0x8539b6e7606b70d8 0x10a736dcec0d6e1b 0xffffffffe3fff1ff 0x7ffffffffc7ffe3f

def z486 : W := mkw 0x20020049161d1b41 0x0400400922c3a368 0xb90186471e1f1fc5 0xd72030c8e3c3e3f8

def z487 : W := mkw 0x4029a02640000000 0x28053404c8000000 0x0001800700000000 0x00003000e0000000

def z488 : W := mkw 0x656ba00016d64000 0x4cad740002dac800 0xef7f80001eff0004 0x1deff00003dfe000

def z489 : W := mkw 0xe83fe2c3647ff0d8 0x5d07fc586c8ffe1b 0xb9ffe7c7e3fff1ff 0x773ffcf8fc7ffe3f

def z490 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0x660e7878fc18ee02 0x8cc1cf0f1f831dc0

def z491 : W := mkw 0x682fe0000456c000 0x4d05fc00008ad800 0xa9ffe00003ffe006 0x153ffc00007ffc00

def z492 : W := mkw 0xa539b6a7526749d1 0x14a736d4ea4ce93a 0x0171860702e701c4 0x402e30c0e05ce038

def z493 : W := mkw 0x0010028000200090 0x0002005000040012 0x00f0018001e00038 0x201e0030003c0007

def z494 : W := mkw 0x57dd5fb480000000 0x2afbabf690000000 0xd7fe1fb800000000 0x1affc3f700000000

def z495 : W := mkw 0x0a8640480d189200 0x0150c80901a31240 0xfe8e78781d18fe03 0x9fd1cf0f03a31fc0

def z496 : W := mkw 0x17c01d001b800d20 0x82f803a0037001a4 0xdf001e001e001fc1 0xdbe003c003c003f8

def z497 : W := mkw 0x4824e0000042c000 0x49049c0000085800 0x000060000000e002 0x00000c0000001c00

def z498 : W := mkw 0x8030a28260626098 0x100614504c0c4c13 0xb1f1e7c7e1e0e03a 0x363e3cf8fc3c1c07

def z499 : W := mkw 0x7fffffb6df948000 0x6ffffff6dbf29000 0xf7fffffffc000000 0x1effffffff800000

def z500 : W := mkw 0x8030a28240624090 0x10061450480c4812 0x0070000000e00000 0x000e0000001c0000

def z501 : W := mkw 0x17d01fed1ba91ff1 0x82fa03fda37523fe 0xdff01fff1fe01ff9 0xfbfe03ffe3fc03ff

def z502 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0x46fe60001de0e002 0x08dfcc0003bc1c00

def z503 : W := mkw 0x602fe07fc41d1241 0x2c05fc0ff883a248 0x200fe07fe01f0004 0x0401fc0ffc03e000

def z504 : W := mkw 0x8000000020626098 0x10000000040c4c13 0x0000000001e0e03a 0x20000000003c1c07

def z505 : W := mkw 0x07c014001b800900 0x00f8028003700120 0xdff01e001fe01fc1 0xdbfe03c003fc03f8

def z506 : W := mkw 0x7fcf5d349f948000 0x6ff9eba693f29000 0x460e18381c000000 0x08c1c30703800000

def z507 : W := mkw 0x5ffffffeffb8bfba 0xabffffffdff717f7 0xfffffffffff8fffb 0xffffffffffff1fff

def z508 : W := mkw 0x0000000000000000 0x0000000000000000 0xb101864700000000 0x162030c8e0000000

def z509 : W := mkw 0x57fdffb6c0200db0 0xaaffbff6d80401b6 0xf7ffffffe0001ff9 0xfefffffffc0003ff

def z510 : W := mkw 0xfffffff7fffff0d8 0x7ffffffefffffe1b 0xfffffffffffff1ff 0x7ffffffffffffe3f

def z511 : W := mkw 0x47fde28240000000 0x08ffbc5048000000 0xf7ffe7c7e0000000 0x1efffcf8fc000000

def z512 : W := mkw 0x0000000000000000 0x0000000000000000 0x99000600020011c1 0x532000c000400238

def z513 : W := mkw 0x0280000009000000 0x0050000001200000 0xce8000001d000000 0x19d0000003a00000

def z514 : W := mkw 0x0030a28240000000 0x0006145048000000 0x00f06180e0000000 0x001e0c301c000000

def z515 : W := mkw 0x4ae4e910a9c2e42a 0x495c9d2215385c85 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z516 : W := mkw 0xa51b16ef763d3bd9 0x14a362ddeec7a77b 0xff0f9ffffe1f1ffd 0xffe1f3ffffc3e3ff

def z517 : W := mkw 0x080200482d18b62a 0x0100400905a316c5 0xfe0e18781d18fe3b 0xbfc1c30f03a31fc7

def z518 : W := mkw 0x17d00b801ba004b0 0x82fa017003740096 0xcff001801fe00038 0x39fe003003fc0007

def z519 : W := mkw 0x8030a283406340d0 0x10061450680c681a 0x99f1878703e711fd 0x733e30f0e07ce23f

def z520 : W := mkw 0x0000000000000000 0x0000000000000000 0xde0018001c001e01 0x9bc00300038003c0

def z521 : W := mkw 0x6feff4251fd7c941 0x4dfdfe84a3faf928 0xefffe6071fffe1c6 0x5dfffcc0e3fffc38

def z522 : W := mkw 0x77ffffb6d6140000 0x2efffff6dac28000 0xfffffffffe1f0004 0x1fffffffffc3e000

def z523 : W := mkw 0x00020958a418362a 0x0000412b148306c5 0xfe0e19f8fc181e39 0xbfc1c33f1f8303c7

def z524 : W := mkw 0x250b0041161d1040 0x04a1600822c3a208 0xff0f86471e1f11c5 0x5fe1f0c8e3c3e238

def z525 : W := mkw 0x0509142400000000 0x00a1228480000000 0x0101860700000000 0x002030c0e0000000

def z526 : W := mkw 0x0000000000424000 0x0000000000084800 0x0800000003ffe006 0x01000000007ffc00

def z527 : W := mkw 0x7fffeb92dfd6c000 0x6ffffd725bfad800 0xefffe180ffffe006 0x1dfffc301ffffc00

def z528 : W := mkw 0x47cd400000000000 0x08f9a80000000000 0x460e000000000000 0x08c1c00000000000

def z529 : W := mkw 0x02844958a008362a 0x0050892b140106c5 0xf68e79f8e0001e39 0xbed1cf3f1c0003c7

def z530 : W := mkw 0x0aa6e0000d52c000 0x0154dc0001aa5800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z531 : W := mkw 0x0a8649000d108420 0x0150c92001a21084 0xfe8e79801d18fe3b 0xbfd1cf3003a31fc7

def z532 : W := mkw 0x77fdffb7d2050941 0x2effbff6fa40a128 0xf7ffffffe20701c4 0x5efffffffc40e038

def z533 : W := mkw 0x2509146d120d1b41 0x04a1228da241a368 0x11019e7f02071fc5 0xc22033cfe040e3f8

def z534 : W := mkw 0x1fd65fd8ad18b62a 0x03facbfb15a316c5 0xfffe7ff8fd18fe3b 0xbfffcfff1fa31fc7

def z535 : W := mkw 0x0004401080000000 0x0000880210000000 0x200e6078e0000000 0x0401cc0f1c000000

def z536 : W := mkw 0x17d01fb6c0000000 0x22fa03f6d8000000 0xd7f01fffe0000000 0x1afe03fffc000000

def z537 : W := mkw 0x57fdffb6c9a004b0 0xaaffbff6d9340096 0xf7ffffffe1e00038 0x3efffffffc3c0007

def z538 : W := mkw 0x5ff4ff801be2cdb0 0xcbfe9ff0037c59b6 0xdff07f801fe0fffb 0xfbfe0ff003fc1fff

def z539 : W := mkw 0x7ffff6a65fd6c000 0x6ffffed4cbfad800 0xefffe6071fffe006 0x1dfffcc0e3fffc00

def z540 : W := mkw 0x7fffeb801ff6c4b0 0xcffffd7003fed896 0xefffe1801fffe03e 0x3dfffc3003fffc07

def z541 : W := mkw 0x6569b42512c74941 0x4cad3684a258e928 0x0171860702e701c4 0x402e30c0e05ce038

def z542 : W := mkw 0x6feff42c1fd6cb01 0x4dfdfe8583fad960 0xeffff8381fffee06 0x9dffff0703fffdc0

def z543 : W := mkw 0x1fc65d189f908f22 0x83f8cba313f211e4 0x460e18381c000e00 0x88c1c307038001c0

def z544 : W := mkw 0xdfffffffed7bf6fa 0x3bfffffffdaf7edf 0xffffffffffffffff 0xffffffffffffffff

def z545 : W := mkw 0x250b0048161c1200 0x04a1600902c38240 0xff0f98781e1f1e05 0x9fe1f30f03c3e3c0

def z546 : W := mkw 0x6d2ff46d165fdb41 0x4da5fe8da2cbfb68 0xff0ffe7f1e1fffc7 0xdfe1ffcfe3c3fff8

def z547 : W := mkw 0x801002c3606b70d8 0x100200586c0d6e1b 0x180007c7e3fff1ff 0x630000f8fc7ffe3f

def z548 : W := mkw 0x0a8649588d189622 0x0150c92b11a312c4 0xfe0e18781c181e01 0x9fc1c30f038303c0

def z549 : W := mkw 0x0806401884108202 0x0100c80310821040 0x000e003800000000 0x0001c00700000000

def z550 : W := mkw 0x5579bfb6c0000000 0x2aaf37f6d8000000 0x11719fffe0000000 0x022e33fffc000000

def z551 : W := mkw 0x351b1fed163d1ff1 0x86a363fda2c7a3fe 0xff0f9fff1e1f1ffd 0xffe1f3ffe3c3e3ff

def z552 : W := mkw 0x0002000804100200 0x0000400100820040 0x460e18381c000e00 0x88c1c307038001c0

def z553 : W := mkw 0x6fefe910bfd6e42a 0x4dfdfd2217fadc85 0xefffe180ffffe03e 0x3dfffc301ffffc07

def z554 : W := mkw 0x0284400000000000 0x0050880000000000 0xe68e600000000000 0x1cd1cc0000000000

def z555 : W := mkw 0xefffebdbfffff6fa 0x5dfffd7b7ffffedf 0xffffffffffffffff 0xffffffffffffffff

def z556 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0x08806180fd18fe3b 0xa1100c301fa31fc7

def z557 : W := mkw 0x7579b6a652c64000 0x6eaf36d4ca58c800 0x0171860702e70004 0x002e30c0e05ce000

def z558 : W := mkw 0x8836e2dbe47bf2da 0x1106dc5b7c8f7e5b 0xb9ffe7ffe3fff1ff 0x773ffcfffc7ffe3f

def z559 : W := mkw 0x0000000000200db0 0x80000000000401b6 0x0000000000001ff9 0xe0000000000003ff

def z560 : W := mkw 0x250b0049161d1b41 0x04a1600922c3a368 0xef0f80001e1f1fc5 0xdde1f00003c3e3f8

def z561 : W := mkw 0x8030a2c3602930d8 0x100614586c05261b 0xb1f1e7c7e00011f9 0x763e3cf8fc00023f

def z562 : W := mkw 0x12901f8009200db0 0x825203f0012401b6 0xde801f801d001ff9 0xfbd003f003a003ff

def z563 : W := mkw 0x0000006d00091241 0x0000000da0012248 0x0000007f00000000 0x0000000fe0000000

def z564 : W := mkw 0x0000004120093048 0x0000000824012609 0xb981e7c7e31ff1ff 0x77303cf8fc63fe3f

def z565 : W := mkw 0x3fdf5ffdbfbdbffb 0x87fbebffb7f7b7ff 0xffffffffffffffff 0xffffffffffffffff

def z566 : W := mkw 0x17c01d001b800d20 0x82f803a0037001a4 0xde8019801d001e39 0xbbd0033003a003c7

def z567 : W := mkw 0x8030a28260626098 0x100614504c0c4c13 0x99f06780e3e0f1fb 0x733e0cf01c7c1e3f

def z568 : W := mkw 0x0a844910a900a42a 0x0150892215201485 0xf68e79f8e100e03a 0x3ed1cf3f1c201c07

def z569 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0x01f1e787e0000000 0x003e3cf0fc000000

def z570 : W := mkw 0xa53bb6ef567f5bd1 0x14a776ddeacfeb7a 0xff7f9e7f1eff1fc5 0xdfeff3cfe3dfe3f8

def z571 : W := mkw 0x67eff46d161d1b41 0x0cfdfe8da2c3a368 0xfffffe7f1e1f1fc5 0xdfffffcfe3c3e3f8

def z572 : W := mkw 0x52f4eb92c0000000 0x2a5e9d7258000000 0xb1f1e7c7e0000000 0x163e3cf8fc000000

def z573 : W := mkw 0x02c0000009800000 0x0058000001300000 0x00f0000001e00000 0x001e0000003c0000

def z574 : W := mkw 0x0030a28000624090 0x00061450000c4812 0xb9f1e78003fff1ff 0x773e3cf0007ffe3f

def z575 : W := mkw 0x6d6fe00016d6c000 0x4dadfc0002dad800 0x217fe00002ffe006 0x042ffc00005ffc00

def z576 : W := mkw 0x0f865d58bf18bf2a 0x01f0cbab17e317e5 0xff8e7ff8ff18fffb 0xfff1cfff1fe31fff

def z577 : W := mkw 0x52f4ffb6c0000000 0x2a5e9ff6d8000000 0x10f07fffe0000000 0x021e0ffffc000000

def z578 : W := mkw 0x2509142512050941 0x04a12284a240a128 0xf70f9e7f020701c4 0x5ee1f3cfe040e038

def z579 : W := mkw 0x97f0bf835be34df0 0x92fe17f06b7c69be 0xdff19f871fe71ffd 0xfbfe33f0e3fce3ff

def z580 : W := mkw 0x8030a28260626098 0x100614504c0c4c13 0xa9f1e180e3ffe03e 0x353e3c301c7ffc07

def z581 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0x47701e001ee00fc0 0xc8ee03c003dc01f8

def z582 : W := mkw 0xefffe2827ff6e098 0x5dfffc504ffedc13 0xefffe180ffffe03e 0x3dfffc301ffffc07

def z583 : W := mkw 0x17d45f9080000000 0x02fa8bf210000000 0xf7fe7ff8e0000000 0x1effcfff1c000000

def z584 : W := mkw 0x4060a00000c24000 0x480c140000184800 0x0070000000e00000 0x000e0000001c0000

def z585 : W := mkw 0x0a864958a418b20a 0x0150c92b14831641 0xf68e79f8e018e002 0x1ed1cf3f1c031c00

def z586 : W := mkw 0x0020a00000424000 0x0004140000084800 0x2001e000001fe006 0x04003c000003fc00

def z587 : W := mkw 0x0f8f5d7cad18b62a 0x01f1ebaf95a316c5 0xff8ffffffd18fe3b 0xbff1ffffffa31fc7

def z588 : W := mkw 0x17d91fa41ba00db0 0x82fb23f4837401b6 0xffff9fff1fe01ff9 0xfffff3ffe3fc03ff

def z589 : W := mkw 0x1a965ffeed18b62a 0x2352cbffdda316c5 0xfe8e7ffffd18fe3b 0xbfd1cfffffa31fc7

def z590 : W := mkw 0x67e9a0001bc64000 0x4cfd34000378c800 0xcff180001fe70004 0x19fe300003fce000

def z591 : W := mkw 0x482fe07ee418b20a 0x2905fc0fdc831641 0x200fe07fe018e002 0x0401fc0ffc031c00

def z592 : W := mkw 0x8030a283406340d0 0x10061450680c681a 0xa9f1e60703ffe1c6 0x553e3cc0e07ffc38

def z593 : W := mkw 0x1550168012a00990 0x82aa02d002540132 0x99f0078003e011f9 0x733e00f0007c023f

def z594 : W := mkw 0x280f407da41db24b 0x0501e80fb483b649 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z595 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0x090186071e1f1fc5 0xc12030c0e3c3e3f8

def z596 : W := mkw 0x0500140012000900 0x00a0028002400120 0x460018001c000e00 0x88c00300038001c0

def z597 : W := mkw 0x37db1fac1fb40fb1 0x86fb63f583f681f6 0xdffe1fb81fe01ff9 0xfbffc3f703fc03ff

def z598 : W := mkw 0x6fcf40001f948000 0x4df9e80003f29000 0xee8e60001d18e002 0x1dd1cc0003a31c00

def z599 : W := mkw 0x7fffffb6c456c000 0x6ffffff6d88ad800 0xf7ffffffe01fe006 0x1efffffffc03fc00

def z600 : W := mkw 0x57fdf6a640000000 0x2affbed4c8000000 0xe7ffe60700000000 0x1cfffcc0e0000000

def z601 : W := mkw 0x0806400004108000 0x0100c80000821000 0x200e60000018e002 0x0401cc0000031c00

def z602 : W := mkw 0x200b006d041d1241 0x0401600da083a248 0xfe0f987f1c1f1e05 0x9fc1f30fe383e3c0

def z603 : W := mkw 0x77f9bf801be64db0 0xceff37f0037cc9b6 0xdff19f801fe71ffd 0xfbfe33f003fce3ff

def z604 : W := mkw 0x0030a2c260083008 0x000614584c010601 0xb9f1e7c7e118f03b 0x373e3cf8fc231e07

def z605 : W := mkw 0x0500000012000000 0x00a0000002400000 0xcf0000001e000000 0x19e0000003c00000

def z606 : W := mkw 0x6aafe958ad5ef62a 0x4d55fd2b15abdec5 0xfe8ff9f8fd1ffe3f 0xbfd1ff3f1fa3ffc7

def z607 : W := mkw 0xa032a2cb767f7bd9 0x140654596ecfef7b 0xb9f1e7c7ffffffff 0xf73e3cf8ffffffff

def z608 : W := mkw 0x2f8f5d3c9f148f23 0x05f1eba793e291e4 0x460e18381c000e00 0x88c1c307038001c0

def z609 : W := mkw 0x1fd21fc83fb8bfba 0x83fa43f907f717f7 0xdff01f801ff8fffb 0xfbfe03f003ff1fff

def z610 : W := mkw 0x6fcf546d1f9d9b41 0x4df9ea8da3f3b368 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z611 : W := mkw 0x0000004020083008 0x0000000804010601 0x080000000118f03b 0x2100000000231e07

def z612 : W := mkw 0x17d01f8000200db0 0x82fa03f0000401b6 0xd7f01f8000001ff9 0xfafe03f0000003ff

def z613 : W := mkw 0x12d01f8009a00db0 0x825a03f0013401b6 0x10f01f8001e01ff9 0xe21e03f0003c03ff

def z614 : W := mkw 0x08044010a000a00a 0x0100880214001401 0x00006000e000e002 0x00000c001c001c00

def z615 : W := mkw 0x8030a2c2606a7098 0x100614584c0d4e13 0xb8f061c0e1f8f03b 0x371e0c381c3f1e07

def z616 : W := mkw 0x0500140000000000 0x00a0028000000000 0xd7001e0000000000 0x1ae003c000000000

def z617 : W := mkw 0x0030a28240424000 0x0006145048084800 0xb9f1e7c7e3ffe006 0x173e3cf8fc7ffc00

def z618 : W := mkw 0x07d002801ba00090 0x00fa005003740012 0xdff007801fe011f9 0x7bfe00f003fc023f

def z619 : W := mkw 0x2009002500050041 0x04012004a000a008 0x0001800700070004 0x00003000e000e000

def z620 : W := mkw 0x1540140012800900 0x82a8028002500120 0x0000000000000000 0x0000000000000000

def z621 : W := mkw 0x25021449161d1b41 0x04a0428922c3a368 0xdf001e001e1f1fc5 0xdbe003c003c3e3f8

def z622 : W := mkw 0x8030a2c3406b50d0 0x10061458680d6a1a 0xb971864702ff11c5 0x572e30c8e05fe238

def z623 : W := mkw 0x8530b6c3726b79d8 0x10a616d86e4d6f3b 0xfff1ffc7ffffffff 0xfffe3ff8ffffffff

def z624 : W := mkw 0x028209480d181620 0x0050412901a302c4 0xfe8e19f81d181e39 0xbfd1c33f03a303c7

def z625 : W := mkw 0x4fede00009c2c000 0x49fdbc0001385800 0xe7ffe00001e0e002 0x1cfffc00003c1c00

def z626 : W := mkw 0x00001d7da0093f6b 0x000003afb40127ed 0x10001fffe0001ff9 0xe20003fffc0003ff

def z627 : W := mkw 0x37d91fa51ba50df1 0x86fb23f4a374a1be 0xdff19f871fe71ffd 0xfbfe33f0e3fce3ff

def z628 : W := mkw 0x6fefe0483fdef62a 0x4dfdfc0907fbdec5 0xefffe0001ffffe3f 0xbdfffc0003ffffc7

def z629 : W := mkw 0x0020a041004b5040 0x0004140820096a08 0xb9f1e64703fff1c7 0x573e3cc8e07ffe38

def z630 : W := mkw 0x6fefe0403fdef008 0x4dfdfc0807fbde01 0xffffe1c0fffff03f 0x3ffffc381ffffe07

def z631 : W := mkw 0x80000041206b70d8 0x10000008240d6e1b 0xb901864703fff1ff 0x772030c8e07ffe3f

def z632 : W := mkw 0x250b142416140000 0x04a1628482c28000 0xff0f9e7f1e1f0004 0x1fe1f3cfe3c3e000

def z633 : W := mkw 0x0a8649188d108622 0x0150c92311a210c4 0xf68e79f8fc000e00 0x9ed1cf3f1f8001c0

def z634 : W := mkw 0x682fe058a45ef20a 0x4d05fc0b148bde41 0x200fe078e01fe006 0x0401fc0f1c03fc00

def z635 : W := mkw 0x200b002c04140201 0x0401600580828040 0x000e003800000000 0x0001c00700000000

def z636 : W := mkw 0x1a965fd8ad38bfba 0x8352cbfb15a717f7 0xfe8e7ff8fd18fffb 0xffd1cfff1fa31fff

def z637 : W := mkw 0x37cb1d6d1f9d1f61 0x86f963ada3f3a3ec 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z638 : W := mkw 0xd7fdffb6e0626098 0x3affbff6dc0c4c13 0xf7ffffffe1e0e03a 0x3efffffffc3c1c07

def z639 : W := mkw 0x57fdfff6e0083008 0x2affbffedc010601 0xffffffffe118f03b 0x3ffffffffc231e07

def z640 : W := mkw 0xd7fdfff7fbeb7df8 0xbaffbffeff7d6fbf 0xffffffffffffffff 0xffffffffffffffff

def z641 : W := mkw 0x6fefe0001ff6cdb0 0xcdfdfc0003fed9b6 0xefffe0001fffffff 0xfdfffc0003ffffff

def z642 : W := mkw 0x1030bfb6c0000000 0x220617f6d8000000 0xb1f1ffffe0000000 0x163e3ffffc000000

def z643 : W := mkw 0x02800958a908362a 0x0050012b152106c5 0xde8019f8fd001e39 0xbbd0033f1fa003c7

def z644 : W := mkw 0x253bb6ef561d1b41 0x04a776ddeac3a368 0xfffffffffe1f1fc5 0xdfffffffffc3e3f8

def z645 : W := mkw 0x682fe036c456c000 0x6d05fc06d88ad800 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z646 : W := mkw 0xefefe0437fdff048 0x5dfdfc086ffbfe09 0xefffe047ffffe006 0x1dfffc08fffffc00

def z647 : W := mkw 0x656bb46d16df5b41 0x4cad768da2dbeb68 0xff7f9e7f1eff1fc5 0xdfeff3cfe3dfe3f8

def z648 : W := mkw 0x6fefe0001f948000 0x4dfdfc0003f29000 0xe7ffe0001c000000 0x1cfffc0003800000

def z649 : W := mkw 0x0000142500010941 0x00000284a0002128 0x00000607000001c0 0x400000c0e0000038

def z650 : W := mkw 0x050014001ba00db0 0x80a00280037401b6 0xdf001e001fe01ff9 0xfbe003c003fc03ff

def z651 : W := mkw 0x0000000009000420 0x0000000001200084 0x080000001d001e39 0xa100000003a003c7

def z652 : W := mkw 0x5af6ebdaed18b62a 0x2b5edd7b5da316c5 0xfefe79f8fd18fe3b 0xbfdfcf3f1fa31fc7

def z653 : W := mkw 0x77ffffbed6140b01 0x2efffff7dac28160 0xf7fffffffc000e00 0x9effffffff8001c0

def z654 : W := mkw 0x6aafe0000d56c000 0x4d55fc0001aad800 0xee8fe0001d1fe006 0x1dd1fc0003a3fc00

def z655 : W := mkw 0x7fffffffdfdfdb41 0x6ffffffffbfbfb68 0xffffffffffffffc7 0xdffffffffffffff8

def z656 : W := mkw 0x10101fffc0091b41 0x220203fff8012368 0x10001fffe0001fc1 0xc20003fffc0003f8

def z657 : W := mkw 0x77cf5d3c96140b01 0x2ef9eba792c28160 0x460e18381c000e00 0x88c1c307038001c0

def z658 : W := mkw 0x0540000012800000 0x00a8000002500000 0x0170000002e00000 0x002e0000005c0000

def z659 : W := mkw 0x92f0abc369eb74f8 0x925e15786d3d6e9f 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z660 : W := mkw 0x0000142400000000 0x0000028480000000 0x10001e7f00000000 0x020003cfe0000000

def z661 : W := mkw 0x0000146d00091b41 0x0000028da0012368 0xb9019e7f021f1fc5 0xd72033cfe043e3f8

def z662 : W := mkw 0x9570b6c372eb79d8 0x92ae16d86e5d6f3b 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z663 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0x0971860703fff1ff 0x612e30c0e07ffe3f

def z664 : W := mkw 0x37db1f801fb40db0 0x86fb63f003f681b6 0xffff9f801fff1ffd 0xfffff3f003ffe3ff

def z665 : W := mkw 0xa539b6e7726f79d9 0x14a736dcee4def3b 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z666 : W := mkw 0x7fffffed1fffdff1 0xcffffffda3fffbfe 0xffffffff1fffffff 0xffffffffe3ffffff

def z667 : W := mkw 0x0010028000000000 0x0002005000000000 0x91f0078000000000 0x123e00f000000000

def z668 : W := mkw 0x0002004804181200 0x0000400900830240 0x080000001c181e01 0x81000000038303c0

def z669 : W := mkw 0x0a8209482d18b62a 0x0150412905a316c5 0xde8019801d18fe3b 0xbbd0033003a31fc7

def z670 : W := mkw 0x9030bfc3606b7df8 0x920617f86c0d6fbf 0xb9f1ffc7e3ffffff 0xf73e3ff8fc7fffff

def z671 : W := mkw 0x4569a00000000000 0x08ad340000000000 0x0171800000000000 0x002e300000000000

def z672 : W := mkw 0x0030a28240000000 0x0006145048000000 0x0171860700000000 0x002e30c0e0000000

def z673 : W := mkw 0xb7fbbfef7fff7ff9 0x96ff77fdefffefff 0xffffffffffffffff 0xffffffffffffffff

def z674 : W := mkw 0x200b006d041d1241 0x0401600da083a248 0xb90f867f021f11c5 0x5721f0cfe043e238

def z675 : W := mkw 0x0020a040204a7008 0x0004140804094e01 0xb9f1e1c0e3fff03f 0x373e3c381c7ffe07

def z676 : W := mkw 0x17d01fc11ba91df0 0x82fa03f8237523be 0xfff19fc71fff1ffd 0xfffe33f8e3ffe3ff

def z677 : W := mkw 0x280200001f948000 0x4500400003f29000 0x000000001c000000 0x0000000003800000

def z678 : W := mkw 0x0000000000000000 0x0000000000000000 0xf60e187800000000 0x1ec1c30f00000000

def z679 : W := mkw 0x08020958ad18b62a 0x0100412b15a316c5 0x180019f8fd18fe3b 0xa300033f1fa31fc7

def z680 : W := mkw 0x47edf42400000000 0x08fdbe8480000000 0xf7fffe7f00000000 0x1effffcfe0000000

def z681 : W := mkw 0x0a844950a908b42a 0x0150892a15211685 0xb88061c0e118f03b 0x37100c381c231e07

def z682 : W := mkw 0x0280094029083428 0x0050012805210685 0xfe8079c0fd18fe3b 0xbfd00f381fa31fc7

def z683 : W := mkw 0x17d01f801b800000 0x02fa03f003700000 0xdff01f801fe00000 0x1bfe03f003fc0000

def z684 : W := mkw 0x17d21fc81fb81fb0 0x82fa43f903f703f6 0xfffe1ff81ff81ff9 0xffffc3ff03ff03ff

def z685 : W := mkw 0x0000000020002008 0x0000000004000401 0x00806180e100e03a 0x20100c301c201c07

def z686 : W := mkw 0x4fe4e0001bc2c000 0x49fc9c0003785800 0xcff060001fe0e002 0x19fe0c0003fc1c00

def z687 : W := mkw 0x1050028000a00090 0x820a005000140012 0x0070000000e00000 0x000e0000001c0000

def z688 : W := mkw 0x4ae6e0000dd2c000 0x495cdc0001ba5800 0xeefe60001df8e002 0x1ddfcc0003bf1c00

def z689 : W := mkw 0x1fd65f801fb08db0 0x83facbf003f611b6 0xfffe7f801ff8fffb 0xffffcff003ff1fff

def z690 : W := mkw 0x37d21fc91fbd1ff1 0x86fa43f923f7a3fe 0xdff01f801fff1ffd 0xfbfe03f003ffe3ff

def z691 : W := mkw 0x2509142412040901 0x04a1228482408120 0x0000000000000000 0x0000000000000000

def z692 : W := mkw 0x8030a2c3604b7048 0x100614586c096e09 0xb1f1e7c7e01fe006 0x163e3cf8fc03fc00

def z693 : W := mkw 0x0509142400000000 0x00a1228480000000 0x460e183800000000 0x08c1c30700000000

def z694 : W := mkw 0x00000058a008320a 0x0000000b14010641 0x00000078e0000000 0x0000000f1c000000

def z695 : W := mkw 0xc02de077e04b7048 0x3805bc0efc096e09 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z696 : W := mkw 0x7579b6a752050941 0x2eaf36d4ea40a128 0x01718607020701c4 0x402e30c0e040e038

def z697 : W := mkw 0x42e4e00000000000 0x085c9c0000000000 0x00f0600000000000 0x001e0c0000000000

def z698 : W := mkw 0x080200000d108000 0x0100400001a21000 0x080000001d18e002 0x0100000003a31c00

def z699 : W := mkw 0x2a8640001fd6c000 0x4550c80003fad800 0xee8e60001fffe006 0x1dd1cc0003fffc00

def z700 : W := mkw 0x10101fed00291ff1 0x820203fda00523fe 0x10001fff00001ff9 0xe20003ffe00003ff

def z701 : W := mkw 0x0000000009a004b0 0x8000000001340096 0x0000000001e00038 0x20000000003c0007

def z702 : W := mkw 0x5af4eb92c9c2c000 0x6b5e9d7259385800 0x00f06180e1e0e002 0x001e0c301c3c1c00

def z703 : W := mkw 0x0a84400009008000 0x0150880001201000 0x008060000100e002 0x00100c0000201c00

def z704 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0x208e61f8e118e03a 0x2411cc3f1c231c07

def z705 : W := mkw 0x0284491080000000 0x0050892210000000 0x00806180e0000000 0x00100c301c000000

def z706 : W := mkw 0x000000001b800d20 0x80000000037001a4 0x000000001c000e00 0x80000000038001c0

def z707 : W := mkw 0xc03de2f7e02930d8 0x3807bc5efc05261b 0x300fe7ffe00011f9 0x6601fcfffc00023f

def z708 : W := mkw 0x17f4ff92dba00db0 0x82fe9ff25b7401b6 0xffffffffffe01ff9 0xfffffffffffc03ff

def z709 : W := mkw 0x682fe07da45ff24b 0x4d05fc0fb48bfe49 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z710 : W := mkw 0x07d00b801ba004b0 0x00fa017003740096 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z711 : W := mkw 0x57fdffb6dba00090 0x2affbff6db740012 0xffffffffffe011f9 0x7ffffffffffc023f

def z712 : W := mkw 0x32db0bed0dbd16f1 0x865b617da1b7a2de 0x20ff81ff01ff003c 0x241ff03fe03fe007

def z713 : W := mkw 0x250b146d361d3b49 0x04a1628da6c3a769 0xff0f9ffffe1f1ffd 0xffe1f3ffffc3e3ff

def z714 : W := mkw 0x0022a00004524000 0x00045400008a4800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z715 : W := mkw 0x2fcb00001fd6c000 0x45f9600003fad800 0xefff80001fffe006 0x1dfff00003fffc00

def z716 : W := mkw 0x051016801ba00db0 0x80a202d0037401b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z717 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0xff8ffe7f1f1fffc7 0xdff1ffcfe3e3fff8

def z718 : W := mkw 0x6feff4241fd6c000 0x4dfdfe8483fad800 0xeffff8381fffe006 0x1dffff0703fffc00

def z719 : W := mkw 0x851916e7602930d8 0x10a322dcec05261b 0xf70f9fffe00011f9 0x7ee1f3fffc00023f

def z720 : W := mkw 0x402de036c0000000 0x2805bc06d8000000 0xa1ffe07fe0000000 0x143ffc0ffc000000

def z721 : W := mkw 0x97e0bd437bcb7d68 0x92fc17a86f796fad 0x6601f847fc1fee06 0x8cc03f08ff83fdc0

def z722 : W := mkw 0x6fefe0081fd6cb01 0x4dfdfc0103fad960 0xefffe0001fffee06 0x9dfffc0003fffdc0

def z723 : W := mkw 0x556df436c0000000 0x2aadbe86d8000000 0x200fe07fe0000000 0x0401fc0ffc000000

def z724 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0x4ef019801fe01ff9 0xe9de033003fc03ff

def z725 : W := mkw 0x801002dbe02932da 0x1002005b7c05265b 0x100007ffe00011f9 0x620000fffc00023f

def z726 : W := mkw 0x6fefe0001fd6cd20 0xcdfdfc0003fad9a4 0xefffe0001fffee06 0x9dfffc0003fffdc0

def z727 : W := mkw 0x47ede036c0000000 0x28fdbc06d8000000 0x660fe07fe0000000 0x0cc1fc0ffc000000

def z728 : W := mkw 0x12d01f801ba00db0 0x825a03f0037401b6 0x18f01f801fe01ff9 0xe31e03f003fc03ff

def z729 : W := mkw 0x4fede00009c2c000 0x49fdbc0001385800 0xefffe00003ffe006 0x1dfffc00007ffc00

def z730 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0x56fe7fffe0000000 0x0adfcffffc000000

def z731 : W := mkw 0x57fdffb6c0200db0 0xaaffbff6d80401b6 0xffffffffe3e01ff9 0xfffffffffc7c03ff

def z732 : W := mkw 0x000000001ba00db0 0x80000000037401b6 0x89f000001fe01ff9 0xf13e000003fc03ff

def z733 : W := mkw 0x250b142d16150b41 0x04a16285a2c2a168 0xef0f9e3f1e1f0fc4 0xdde1f3c7e3c3e1f8

def z734 : W := mkw 0x656de036d2c64000 0x6cadbc06da58c800 0x217fe07fe2e70004 0x042ffc0ffc5ce000

def z735 : W := mkw 0x67e9a0001bc64000 0x4cfd34000378c800 0xeff1e0001fffe006 0x1dfe3c0003fffc00

def z736 : W := mkw 0x57dd5fb6dba00db0 0xaafbabf6db7401b6 0xdffe1fffffe01ff9 0xfbffc3fffffc03ff

def z737 : W := mkw 0x8ab6eb9bcd73c6f2 0x1156dd7379ae78de 0x477f9e3f1ee70fc4 0xc8eff3c7e3dce1f8

def z738 : W := mkw 0x0284491080000000 0x0050892210000000 0xf78fffffe0000000 0x1ef1fffffc000000

def z739 : W := mkw 0x02a0a00009424000 0x0054140001284800 0xeff1e0001fffe006 0x1dfe3c0003fffc00

def z740 : W := mkw 0x17dd5fb49ba00db0 0x82fbabf6937401b6 0xffffffffffe01ff9 0xfffffffffffc03ff

def z741 : W := mkw 0x051916a640000000 0x00a322d4c8000000 0xf70f9fffe0000000 0x1ee1f3fffc000000

def z742 : W := mkw 0x38121fb6dfd6c000 0x670243f6dbfad800 0x18001fffffffe006 0x030003fffffffc00

def z743 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0x760f9e7f1c1f1fc5 0xcec1f3cfe383e3f8

def z744 : W := mkw 0x02a4e00000424000 0x00549c0000084800 0xefffe00003ffe006 0x1dfffc00007ffc00

def z745 : W := mkw 0x17d01f80092004b0 0x02fa03f001240096 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z746 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0x09f007801fe01ff9 0xe13e00f003fc03ff

def z747 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0x988007c7e10011f9 0x731000f8fc20023f

def z748 : W := mkw 0x15501f801ba00db0 0x82aa03f0037401b6 0x19701f801fe01ff9 0xe32e03f003fc03ff

def z749 : W := mkw 0xa80200493ffff6fa 0x5500400927fffedf 0x080000001fffffff 0xe100000003ffffff

def z750 : W := mkw 0x7feffd001fd6cd20 0xcffdffa003fad9a4 0xfffff9801ffffe3f 0xbfffff3003ffffc7

def z751 : W := mkw 0x17d01f8012200990 0x02fa03f002440132 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z752 : W := mkw 0x0a864959ad19b66a 0x0150c92b35a336cd 0xfe8e7ffffd18fffb 0xffd1cfffffa31fff

def z753 : W := mkw 0x12d00b801ba00db0 0x825a0170037401b6 0xdef019801fe01ff9 0xfbde033003fc03ff

def z754 : W := mkw 0x402de036c0424000 0x2805bc06d8084800 0xa9ffe07fe3ffe006 0x153ffc0ffc7ffc00

def z755 : W := mkw 0x90101ff7e0293df8 0xb20203fefc0527bf 0x10001fffe0001ff9 0xe20003fffc0003ff

def z756 : W := mkw 0x503dffb6c0000000 0x2a07bff6d8000000 0xb1ffffffe0000000 0x163ffffffc000000

def z757 : W := mkw 0x57fdffb6d2800000 0x2affbff6da500000 0xf7ffffffe2e00000 0x1efffffffc5c0000

def z758 : W := mkw 0x080200482d18b62a 0x0100400905a316c5 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z759 : W := mkw 0x42bdebb6c0000000 0x2857bd76d8000000 0xf7ffffffe0000000 0x1efffffffc000000

def z760 : W := mkw 0x402de00000424000 0x0805bc0000084800 0xa9ffe00003ffe006 0x153ffc00007ffc00

def z761 : W := mkw 0x28020049361dbb4b 0x0500400926c3b769 0x080000001e1fffc7 0xc100000003c3fff8

def z762 : W := mkw 0x2020a00012c64000 0x440414000258c800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z763 : W := mkw 0x402de036dba00db0 0xa805bc06db7401b6 0x280fe07fffe01ff9 0xe501fc0ffffc03ff

def z764 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0xfffe79f8fff8fe3b 0xbfffcf3f1fff1fc7

def z765 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0xffff9e7f1fff1fc5 0xdffff3cfe3ffe3f8

def z766 : W := mkw 0x57fdffb6c0424000 0x2affbff6d8084800 0xf7ffffffe1e0e002 0x1efffffffc3c1c00

def z767 : W := mkw 0xd7cd5d75a06b70d8 0x3af9abaeb40d6e1b 0x4e0e183803fff1ff 0x69c1c307007ffe3f

def z768 : W := mkw 0x0029a02640000000 0x00053404c8000000 0x200fe07fe0000000 0x0401fc0ffc000000

def z769 : W := mkw 0x754b146d161d1b41 0x2ea9628da2c3a368 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z770 : W := mkw 0x17d00b801ba00db0 0x82fa0170037401b6 0xcff001801fe01ff9 0xf9fe003003fc03ff

def z771 : W := mkw 0x2ac200001fd6c000 0x4558400003fad800 0x08f000001fffe006 0x011e000003fffc00

def z772 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0x760fffffe0000000 0x0ec1fffffc000000

def z773 : W := mkw 0x57dd5f801ba00db0 0x8afbabf0037401b6 0xdffe1f801fe01ff9 0xfbffc3f003fc03ff

def z774 : W := mkw 0x2d4200001fd6c000 0x45a8400003fad800 0x097000001fffe006 0x012e000003fffc00

def z775 : W := mkw 0x0a8649108d108420 0x0150c92211a21084 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z776 : W := mkw 0x7feffd3c9fd6cb01 0x6ffdffa793fad960 0xeffff8381fffee06 0x9dffff0703fffdc0

def z777 : W := mkw 0x57fdffb6c0200090 0x2affbff6d8040012 0xf7ffffffe1e00038 0x3efffffffc3c0007

def z778 : W := mkw 0x0520a00012424000 0x00a4140002484800 0xeff1e0001fffe006 0x1dfe3c0003fffc00

def z779 : W := mkw 0x17f9bfa640000000 0x02ff37f4c8000000 0xf7ffffffe0000000 0x1efffffffc000000

def z780 : W := mkw 0x57fdffb6db800900 0x2affbff6db700120 0xffffffffffe01fc1 0xdffffffffffc03f8

def z781 : W := mkw 0xefdf42c37fbdb0d8 0x5dfbe8586ff7b61b 0x560e07c7fc0011f9 0x6ac1c0f8ff80023f

def z782 : W := mkw 0x7feffd349fd6cd20 0xeffdffa693fad9a4 0xeffff8381fffee06 0x9dffff0703fffdc0

def z783 : W := mkw 0x5d7bb6ee6d18b62a 0x2baf76ddcda316c5 0x097186071d18fe3b 0xa12e30c0e3a31fc7

def z784 : W := mkw 0x07c01d001b800d20 0x00f803a0037001a4 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z785 : W := mkw 0x17d016801ba00db0 0x82fa02d0037401b6 0xcff006001fe01ff9 0xf9fe00c003fc03ff

def z786 : W := mkw 0xa0020049247f72d9 0x14004009248fee5b 0x0800000003fff1ff 0x61000000007ffe3f

def z787 : W := mkw 0x0020a00240424000 0x0004140048084800 0xa9f1e047e3ffe006 0x153e3c08fc7ffc00

def z788 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0xffffffffe3e00000 0x1ffffffffc7c0000

def z789 : W := mkw 0x10145fb6c0000000 0x22028bf6d8000000 0x300e7fffe0000000 0x0601cffffc000000

def z790 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0x66fff9ffe0000000 0x0cdfff3ffc000000

def z791 : W := mkw 0x12901f8009200db0 0x825203f0012401b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z792 : W := mkw 0x783fff800476cdb0 0xcf07fff0008ed9b6 0x300fff80001fffff 0xe601fff00003ffff

def z793 : W := mkw 0x57dd5fb49ba00db0 0xaafbabf6937401b6 0xffff9fff1fe01ff9 0xfffff3ffe3fc03ff

def z794 : W := mkw 0x105002801ba00db0 0x820a0050037401b6 0x087000001fe01ff9 0xe10e000003fc03ff

def z795 : W := mkw 0x07901f801b200db0 0x00f203f0036401b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z796 : W := mkw 0x280200492d1db66b 0x0500400925a3b6cd 0x080000001d1ffe3f 0xa100000003a3ffc7

def z797 : W := mkw 0x17d45fb6dba00db0 0xa2fa8bf6db7401b6 0xfffe7fffffe01ff9 0xffffcffffffc03ff

def z798 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0xff8ff9f8ff1ffe3f 0xbff1ff3f1fe3ffc7

def z799 : W := mkw 0x6fefe9001fd6c000 0x4dfdfd2003fad800 0xfffff9801fffe006 0x1fffff3003fffc00

def z800 : W := mkw 0x8032a2ca647a7298 0x100654594c8f4e53 0xfefe79f8fdf8fe3b 0xbfdfcf3f1fbf1fc7

def z801 : W := mkw 0x57dd5fb6c0000000 0x2afbabf6d8000000 0xf70f9fffe0000000 0x1ee1f3fffc000000

def z802 : W := mkw 0x000d403480000000 0x0001a80690000000 0x200fe07fe0000000 0x0401fc0ffc000000

def z803 : W := mkw 0x02944b92c0000000 0x0052897258000000 0xf68e7fffe0000000 0x1ed1cffffc000000

def z804 : W := mkw 0x12945fb6c0000000 0x22528bf6d8000000 0x560e1fffe0000000 0x0ac1c3fffc000000

def z805 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0x09f1e787e3fff1ff 0x613e3cf0fc7ffe3f

def z806 : W := mkw 0x57fdffb6dba00990 0xaaffbff6db740132 0xffffffffffe001c0 0x5ffffffffffc0038

def z807 : W := mkw 0x2f821d493f1dbf6b 0x05f043a927e3b7ed 0xdf801f801f1fffff 0xfbf003f003e3ffff

def z808 : W := mkw 0x402de036c0424000 0x2805bc06d8084800 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z809 : W := mkw 0x6569a958b2ce762a 0x4cad352b1659cec5 0x117199f8e2e71e3d 0xa22e333f1c5ce3c7

def z810 : W := mkw 0x4fe4e0001bc2c000 0x49fc9c0003785800 0xeff1e0001fffe006 0x1dfe3c0003fffc00

def z811 : W := mkw 0x6fefe0189fd6c202 0x4dfdfc0313fad840 0xefffe0381fffe006 0x1dfffc0703fffc00

def z812 : W := mkw 0x0ac64958ad98b62a 0x0158c92b15b316c5 0xfefe79f8fdf8fe3b 0xbfdfcf3f1fbf1fc7

def z813 : W := mkw 0xf579b6a7526749d1 0x3eaf36d4ea4ce93a 0x0171860702e701c4 0x402e30c0e05ce038

def z814 : W := mkw 0x6fefe00016d6c000 0x4dfdfc0002dad800 0xe7ffe00002ffe006 0x1cfffc00005ffc00

def z815 : W := mkw 0x851016c3722939d8 0x10a202d86e45273b 0xdf001fc7fe001ff9 0xfbe003f8ffc003ff

def z816 : W := mkw 0x17d91fb6dba00db0 0xa2fb23f6db7401b6 0xffff9fffffe01ff9 0xfffff3fffffc03ff

def z817 : W := mkw 0x2d0b146d361dbb4b 0x05a1628da6c3b769 0xff0f9e7f1e1fffc7 0xdfe1f3cfe3c3fff8

def z818 : W := mkw 0x6fefe0081fd6c200 0x4dfdfc0103fad840 0xeffff8381fffee06 0x9dffff0703fffdc0

def z819 : W := mkw 0x02a0a90009424420 0x0054152001284884 0xfff1f9801ffffe3f 0xbffe3f3003ffffc7

def z820 : W := mkw 0x4ae4f46d09cbdb41 0x495c9e8da1397b68 0x10f07e7f01e0ffc3 0xc21e0fcfe03c1ff8

def z821 : W := mkw 0x5ffdffb6c9808000 0x6bffbff6d9301000 0xf7ffffffe0000000 0x1efffffffc000000

def z822 : W := mkw 0x880200493ffbfffa 0x9100400927ff7fff 0x080000001fffffff 0xe100000003ffffff

def z823 : W := mkw 0x47ede936c0000000 0x28fdbd26d8000000 0xf7fff9ffe0000000 0x1effff3ffc000000

def z824 : W := mkw 0xa0020049245f7249 0x14004009248bee49 0x00000000001fe006 0x000000000003fc00

def z825 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0x57701f801ee01ff9 0xeaee03f003dc03ff

def z826 : W := mkw 0x6fefe9001fd6c420 0x4dfdfd2003fad884 0xefffe1801fffe03e 0x3dfffc3003fffc07

def z827 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0x677ffe7fe0000000 0x0cefffcffc000000

def z828 : W := mkw 0x6feff4241fd6c900 0x4dfdfe8483fad920 0xfffffe7f1fffffc7 0xdfffffcfe3fffff8

def z829 : W := mkw 0x5af4eb92c9e2c4b0 0xeb5e9d72593c5896 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z830 : W := mkw 0x02864958a4183208 0x0050c92b14830641 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z831 : W := mkw 0x00020958a418362a 0x0000412b148306c5 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z832 : W := mkw 0x452df436d2000900 0x28a5be86da400120 0xff0ffe7ffe001fc1 0xdfe1ffcfffc003f8

def z833 : W := mkw 0x90100bc3602934f8 0x920201786c05269f 0x100007c7e00011f9 0x620000f8fc00023f

def z834 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0x760e79f8fc18fe3b 0xaec1cf3f1f831fc7

def z835 : W := mkw 0x452df436c0000000 0x28a5be86d8000000 0x210fe67fe0000000 0x0421fccffc000000

def z836 : W := mkw 0x57dd5fb6dba00db0 0xaafbabf6db7401b6 0x560e1ffffc001ff9 0xeac1c3ffff8003ff

def z837 : W := mkw 0x17d01f909ba00db0 0x82fa03f2137401b6 0xdff01ff8ffe01ff9 0xfbfe03ff1ffc03ff

def z838 : W := mkw 0x8032a2cb447b52d0 0x10065459688f6a5a 0xff7f9e7f1eff1fc5 0xdfeff3cfe3dfe3f8

def z839 : W := mkw 0x57fdffb6c0200090 0x2affbff6d8040012 0xf7ffffffe00011f9 0x7efffffffc00023f

def z840 : W := mkw 0x72f6ebdbd61d1b41 0x2e5edd7b7ac3a368 0x08f06180fe1f1fc5 0xc11e0c301fc3e3f8

def z841 : W := mkw 0x0529b42640000000 0x00a53684c8000000 0xf70ffe7fe0000000 0x1ee1ffcffc000000

def z842 : W := mkw 0x001002801ba00db0 0x80020050037401b6 0x097006001fe01ff9 0xe12e00c003fc03ff

def z843 : W := mkw 0x250b142416140900 0x04a1628482c28120 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z844 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0x21f1e7c7e3ffe1fe 0x643e3cf8fc7ffc3f

def z845 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0xffffffffe20011c1 0x5ffffffffc400238

def z846 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0xffffe6001ffff1c7 0x5ffffcc003fffe38

def z847 : W := mkw 0xe579b6a752e749d1 0x5caf36d4ea5ce93a 0x0171860702e701c4 0x402e30c0e05ce038

def z848 : W := mkw 0x6d2fe0001656c000 0x4da5fc0002cad800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z849 : W := mkw 0x0010028012200990 0x0002005002440132 0x99f007801fe01ff9 0xf33e00f003fc03ff

def z850 : W := mkw 0x6feff4001fd6c900 0x4dfdfe8003fad920 0xefffe6001fffe1c6 0x5dfffcc003fffc38

def z851 : W := mkw 0x402de936c0000000 0x2805bd26d8000000 0x300ff9ffe0000000 0x0601ff3ffc000000

def z852 : W := mkw 0x17d01f825ba00db0 0x82fa03f04b7401b6 0xdff01fc7ffe01ff9 0xfbfe03f8fffc03ff

def z853 : W := mkw 0x682fe0001fd6c000 0x4d05fc0003fad800 0xa9ffe0001fffe006 0x153ffc0003fffc00

def z854 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0x577f9fffe0000000 0x0aeff3fffc000000

def z855 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0xff8e7ff8ff18fffb 0xfff1cfff1fe31fff

def z856 : W := mkw 0x5ffdffb6dbe2cdb0 0xebffbff6db7c59b6 0xffffffffffe0fffb 0xfffffffffffc1fff

def z857 : W := mkw 0x6fefe9109fd6c000 0x4dfdfd2213fad800 0xefffe180ffffe006 0x1dfffc301ffffc00

def z858 : W := mkw 0x0a844951a909b46a 0x0150892a3521368d 0xb981e7c7e31ff1ff 0x77303cf8fc63fe3f

def z859 : W := mkw 0x403de2b6c0200090 0x2807bc56d8040012 0xb9ffe7ffe3e011f9 0x773ffcfffc7c023f

def z860 : W := mkw 0x1d5656d8b6b8bb9a 0x83aacadb16d71773 0x217e6678e2f8e1c2 0x442fcccf1c5f1c38

def z861 : W := mkw 0x57fdffb6d2200db0 0xaaffbff6da4401b6 0xfffffffffe001ff9 0xffffffffffc003ff

def z862 : W := mkw 0x2f8d5d35bb05ad6b 0x05f1aba6b760b5ad 0x0181e787e307e1fe 0x60303cf0fc60fc3f

def z863 : W := mkw 0x57fdebb6c0000000 0x2affbd76d8000000 0xe7ffe1ffe0000000 0x1cfffc3ffc000000

def z864 : W := mkw 0x0529a00000424000 0x00a5340000084800 0xefffe00003ffe006 0x1dfffc00007ffc00

def z865 : W := mkw 0xb7d21fc93fff7ff9 0x96fa43f927ffefff 0xdff01f801fffffff 0xfbfe03f003ffffff

def z866 : W := mkw 0x2509142512050941 0x04a12284a240a128 0xff0f9e7f1e071fc5 0xdfe1f3cfe3c0e3f8

def z867 : W := mkw 0x6d6fe00016d6c000 0x4dadfc0002dad800 0xa9ffe00003ffe006 0x153ffc00007ffc00

def z868 : W := mkw 0x57fdffb6d2a00990 0xaaffbff6da540132 0xfffffffffee01fc1 0xdfffffffffdc03f8

def z869 : W := mkw 0x6ae6e0001fd6c000 0x4d5cdc0003fad800 0xeefe60001fffe006 0x1ddfcc0003fffc00

def z870 : W := mkw 0x280200001fd6c000 0x4500400003fad800 0x89f000001fffe006 0x113e000003fffc00

def z871 : W := mkw 0x0509146512091940 0x00a1228ca2412328 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z872 : W := mkw 0x7feffd001fd6c000 0x4ffdffa003fad800 0xeffff8001fffe006 0x1dffff0003fffc00

def z873 : W := mkw 0xd579b6a752e349d0 0xbaaf36d4ea5c693a 0x0171860702e701c4 0x402e30c0e05ce038

def z874 : W := mkw 0x501d5fb6c0000000 0x2a03abf6d8000000 0x100e1fffe0000000 0x0201c3fffc000000

def z875 : W := mkw 0x155016801ba00db0 0x82aa02d0037401b6 0xdf701e001fe01ff9 0xfbee03c003fc03ff

def z876 : W := mkw 0x4fefe0000d52c000 0x09fdfc0001aa5800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z877 : W := mkw 0x0000000000424000 0x0000000000084800 0x89f0000003ffe006 0x113e0000007ffc00

def z878 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0xffffffffe118e002 0x1ffffffffc231c00

def z879 : W := mkw 0x054000001ba00db0 0x80a80000037401b6 0x097000001fe01ff9 0xe12e000003fc03ff

def z880 : W := mkw 0x02b4eb92c92004b0 0x00569d7259240096 0xffffffffffe01ff9 0xfffffffffffc03ff

def z881 : W := mkw 0xa82fe07fe45ff24b 0x1505fc0ffc8bfe49 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z882 : W := mkw 0x801002ef602932d9 0x1002005dec05265b 0x100007ffe00011f9 0x620000fffc00023f

def z883 : W := mkw 0x0020a00000424000 0x0004140000084800 0xb9f1e1c0e3ffe006 0x173e3c381c7ffc00

def z884 : W := mkw 0x12b4ffb6c0000000 0x22569ff6d8000000 0xf7ffffffe0000000 0x1efffffffc000000

def z885 : W := mkw 0x02844950a9083428 0x0050892a15210685 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z886 : W := mkw 0x503debb6c0000000 0x2a07bd76d8000000 0x200fe1ffe0000000 0x0401fc3ffc000000

def z887 : W := mkw 0x90101fef60293ff9 0x920203fdec0527ff 0x10001fffe0001ff9 0xe20003fffc0003ff

def z888 : W := mkw 0x0024e012c0000000 0x00049c0258000000 0x200fe07fe0000000 0x0401fc0ffc000000

def z889 : W := mkw 0x403de2b6c0000000 0x2807bc56d8000000 0x300fe7ffe0000000 0x0601fcfffc000000

def z890 : W := mkw 0x37d91f801ba40db0 0x86fb23f0037481b6 0xdff19f801fe71ffd 0xfbfe33f003fce3ff

def z891 : W := mkw 0x801002cb602936fa 0x100200596c0526df 0x100007c7e0001ff9 0xe20000f8fc0003ff

def z892 : W := mkw 0x47ede036db800000 0x28fdbc06db700000 0xefffe07fffe00000 0x1dfffc0ffffc0000

def z893 : W := mkw 0xa53bb6ae76766b99 0x14a776d5cececd73 0x46fe79b8fde0ee3a 0xa8dfcf371fbc1dc7

def z894 : W := mkw 0x4ae4e00009c2c000 0x495c9c0001385800 0x08f0600003ffe006 0x011e0c00007ffc00

def z895 : W := mkw 0x57fdffb6c0000900 0x2affbff6d8000120 0xf7ffffffe0001fc1 0xdefffffffc0003f8

def z896 : W := mkw 0x0020a00000424000 0x0004140000084800 0xb9f1e64703ffe006 0x173e3cc8e07ffc00

def z897 : W := mkw 0x6fefe9109fd6c420 0x4dfdfd2213fad884 0xfffff9f8fffffe3f 0xbfffff3f1fffffc7

def z898 : W := mkw 0x57fdffb6c9a004b0 0xaaffbff6d9340096 0xfffffffffde01e39 0xbfffffffffbc03c7

def z899 : W := mkw 0x88020049245bf24a 0x11004009248b7e49 0x00000000001fe006 0x000000000003fc00

def z900 : W := mkw 0x17d45f909ba00db0 0x82fa8bf2137401b6 0xdffe1fb81fe01ff9 0xfbffc3f703fc03ff

def z901 : W := mkw 0x6569a00012c64000 0x4cad34000258c800 0x0971800003ffe006 0x012e3000007ffc00

def z902 : W := mkw 0x20020049161d1b41 0x0400400922c3a368 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z903 : W := mkw 0x402de036c0000000 0x2805bc06d8000000 0xf60ff87fe0000000 0x1ec1ff0ffc000000

def z904 : W := mkw 0x42ade936c0000000 0x2855bd26d8000000 0x208fe1ffe0000000 0x0411fc3ffc000000

def z905 : W := mkw 0x42ade936c9000420 0x2855bd26d9200084 0xfe8ff9fffd001e39 0xbfd1ff3fffa003c7

def z906 : W := mkw 0x5ffdffb6c9008000 0x2bffbff6d9201000 0xf7ffffffe100e002 0x1efffffffc201c00

def z907 : W := mkw 0x5ffdffb6dbc2c000 0x6bffbff6db785800 0xffffffffffe0e002 0x1ffffffffffc1c00

def z908 : W := mkw 0x6fefe936dfd6c000 0x6dfdfd26dbfad800 0xfffff9ffffffe006 0x1fffff3ffffffc00

def z909 : W := mkw 0x801016c3602939d8 0x100202d86c05273b 0x10001fc7e0001ff9 0xe20003f8fc0003ff

def z910 : W := mkw 0xdaf4eb92e962e4ba 0x3b5e9d725d2c5c97 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z911 : W := mkw 0x57d91fa41ba00db0 0xaafb23f4837401b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z912 : W := mkw 0x57fdffb6d2000000 0x2affbff6da400000 0xfffffffffe000000 0x1fffffffffc00000

def z913 : W := mkw 0x0020a00000424000 0x0004140000084800 0x08f0600003ffe006 0x011e0c00007ffc00

def z914 : W := mkw 0x57fdffb6c9000420 0x2affbff6d9200084 0xf7fffffffc000e00 0x9effffffff8001c0

def z915 : W := mkw 0x7feffd189fd6cf22 0xcffdffa313fad9e4 0xeffff8381fffee06 0x9dffff0703fffdc0

def z916 : W := mkw 0x57fdffb6c0200990 0xaaffbff6d8040132 0xf7ffffffe00001c0 0x5efffffffc000038

def z917 : W := mkw 0x6feff436dfd6c000 0x6dfdfe86dbfad800 0xfffffe7fffffe006 0x1fffffcffffffc00

def z918 : W := mkw 0x7fefe9109fd6c000 0x6ffdfd2213fad800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z919 : W := mkw 0x250b142d16150b41 0x04a16285a2c2a168 0xdf0f9e3f1e071fc5 0xdbe1f3c7e3c0e3f8

def z920 : W := mkw 0x77fdffb6d2040901 0x2effbff6da408120 0xf7ffffffe0000000 0x1efffffffc000000

def z921 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0xffffffffe1001039 0x3ffffffffc200207

def z922 : W := mkw 0x57fdffb6d2200990 0x2affbff6da440132 0xffffffffffe01ff9 0xfffffffffffc03ff

def z923 : W := mkw 0x682fe0000456c000 0x4d05fc00008ad800 0x20ffe00001ffe006 0x041ffc00003ffc00

def z924 : W := mkw 0xc82fe07fe45bf24a 0x3905fc0ffc8b7e49 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z925 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0x990007c7e20011f9 0x732000f8fc40023f

def z926 : W := mkw 0x90101fc3602930d8 0x120203f86c05261b 0x10001fc7e00011f9 0x620003f8fc00023f

def z927 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0x00000180e00011f9 0x600000301c00023f

def z928 : W := mkw 0x0a864959ad19b66a 0x0150c92b35a336cd 0xfe8e79f8ff1fffff 0xffd1cf3f1fe3ffff

def z929 : W := mkw 0x2a864959ad1db66b 0x0550c92b35a3b6cd 0xfe8e79f8fd1ffe3f 0xbfd1cf3f1fa3ffc7

def z930 : W := mkw 0x0020a00000424000 0x0004140000084800 0x0971800003ffe006 0x012e3000007ffc00

def z931 : W := mkw 0x47edfd3480000000 0x08fdbfa690000000 0xf7ffffffe0000000 0x1efffffffc000000

def z932 : W := mkw 0x57fdffb6c9800420 0xaaffbff6d9300084 0xf7ffffffe0000000 0x1efffffffc000000

def z933 : W := mkw 0x202ba00004564000 0x04057400008ac800 0xa9ffe00003ffe006 0x153ffc00007ffc00

def z934 : W := mkw 0x654b146d169d1b41 0x4ca9628da2d3a368 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z935 : W := mkw 0x0826e0000452c000 0x0104dc00008a5800 0xa9ffe00003ffe006 0x153ffc00007ffc00

def z936 : W := mkw 0x57dd5fb6c0000000 0x2afbabf6d8000000 0xf68e7fffe0000000 0x1ed1cffffc000000

def z937 : W := mkw 0x0820a00009c2c000 0x4104140001385800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z938 : W := mkw 0x6fcf5d3c9f948f23 0x4df9eba793f291e4 0x460e18381c000e00 0x88c1c307038001c0

def z939 : W := mkw 0x15191fb6d2200db0 0xa2a323f6da4401b6 0xff0f9ffffe001ff9 0xffe1f3ffffc003ff

def z940 : W := mkw 0x6fefe0025fd6c000 0x4dfdfc004bfad800 0xefffe047ffffe006 0x1dfffc08fffffc00

def z941 : W := mkw 0x52ede936c0000000 0x2a5dbd26d8000000 0x200fe07fe0000000 0x0401fc0ffc000000

def z942 : W := mkw 0x6fefe9189fd6c622 0x4dfdfd2313fad8c4 0xfffff9f8ffffee06 0x9fffff3f1ffffdc0

def z943 : W := mkw 0x57edfd3480424000 0x2afdbfa690084800 0xeffff83803ffe006 0x1dffff07007ffc00

def z944 : W := mkw 0x12945fb6c9200db0 0xa2528bf6d92401b6 0xfe8e7ffffd001ff9 0xffd1cfffffa003ff

def z945 : W := mkw 0x57fdffb6dba00db0 0xaaffbff6db7401b6 0xf7fffffffc001ff9 0xfeffffffff8003ff

def z946 : W := mkw 0x5ac64958ad18b62a 0x2b58c92b15a316c5 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z947 : W := mkw 0x2fcf40001f948000 0x05f9e80003f29000 0xefffe0001fffe006 0x1dfffc0003fffc00

def z948 : W := mkw 0x452df436c0000000 0x28a5be86d8000000 0x660ff87fe0000000 0x0cc1ff0ffc000000

def z949 : W := mkw 0x0030a28240000000 0x0006145048000000 0xf7ffffffe0000000 0x1efffffffc000000

def z950 : W := mkw 0x028209482d183628 0x0050412905a306c5 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z951 : W := mkw 0x080200492d19bf6b 0x0100400925a337ed 0x080000001d18fffb 0xe100000003a31fff

def z952 : W := mkw 0x07bdffb6c0000000 0x00f7bff6d8000000 0xf7ffffffe0000000 0x1efffffffc000000

def z953 : W := mkw 0x400d4036c0000000 0x2801a806d8000000 0x000e007fe0000000 0x0001c00ffc000000

def z954 : W := mkw 0x7feffd001fd6cd20 0xcffdffa003fad9a4 0xfffffe001fffffc7 0xdfffffc003fffff8

def z955 : W := mkw 0x57edfd36c0000000 0x2afdbfa6d8000000 0xe7fff87fe0000000 0x1cffff0ffc000000

def z956 : W := mkw 0x20020049361d3b49 0x0400400926c3a769 0x080000001f1fffff 0xe100000003e3ffff

def z957 : W := mkw 0x050d543480000000 0x00a1aa8690000000 0xf70ffe7fe0000000 0x1ee1ffcffc000000

def z958 : W := mkw 0x1550168012a00990 0x82aa02d002540132 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z959 : W := mkw 0x250b146d361d3b49 0x04a1628da6c3a769 0xff0f9e7f1f1fffff 0xffe1f3cfe3e3ffff

def z960 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0xfff07f801ff8fffb 0xfffe0ff003ff1fff

def z961 : W := mkw 0x02844936c0000000 0x20508926d8000000 0xf68e79ffe0000000 0x1ed1cf3ffc000000

def z962 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0xff8ffffffd18fe3b 0xbff1ffffffa31fc7

def z963 : W := mkw 0x880200492d5bf66a 0x1100400925ab7ecd 0x080000001d1ffe3f 0xa100000003a3ffc7

def z964 : W := mkw 0x880200492d39b6fa 0x1100400925a736df 0x080000001d18fffb 0xe100000003a31fff

def z965 : W := mkw 0x250b146d361d3b49 0x04a1628da6c3a769 0xff0ffe7ffe1fffc7 0xdfe1ffcfffc3fff8

def z966 : W := mkw 0x25091465320d3949 0x04a1228ca641a729 0xb981e7c7e31ff1ff 0x77303cf8fc63fe3f

def z967 : W := mkw 0x42ade036c0000000 0x2855bc06d8000000 0xe68fe07fe0000000 0x1cd1fc0ffc000000

def z968 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0x670f9e7f1e1f0fc4 0xcce1f3cfe3c3e1f8

def z969 : W := mkw 0x57fdffb6d2000900 0x2affbff6da400120 0xf7fffffffc000e00 0x9effffffff8001c0

def z970 : W := mkw 0x280200493fbdbffb 0x8500400927f7b7ff 0x080000001fffffff 0xe100000003ffffff

def z971 : W := mkw 0x6fefe0081fd6c622 0x4dfdfc0103fad8c4 0xefffe0001fffee06 0x9dfffc0003fffdc0

def z972 : W := mkw 0x4824e0000042c000 0x49049c0000085800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z973 : W := mkw 0x90101fc120293df8 0x920203f8240527bf 0x10001f8000001ff9 0xe20003f0000003ff

def z974 : W := mkw 0x0520b40012424900 0x00a4168002484920 0xfff1fe001fffffc7 0xdffe3fc003fffff8

def z975 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0xb10187c7e00011f9 0x762030f8fc00023f

def z976 : W := mkw 0x0560a00012c24000 0x00ac140002584800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z977 : W := mkw 0x6fcf40001fd6c000 0x4df9e80003fad800 0xcffe00001fffe006 0x19ffc00003fffc00

def z978 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0x4e8e79b8fd18fe3b 0xa9d1cf371fa31fc7

def z979 : W := mkw 0x07d002801ba00db0 0x80fa0050037401b6 0xdff007801fe01ff9 0xfbfe00f003fc03ff

def z980 : W := mkw 0x179d5fb6c0000000 0x22f3abf6d8000000 0xf78fffffe0000000 0x1ef1fffffc000000

def z981 : W := mkw 0x3fd21fc93fbdbffb 0x87fa43f927f7b7ff 0xdff01f801fffffff 0xfbfe03f003ffffff

def z982 : W := mkw 0x57fdffb6d2800900 0xaaffbff6da500120 0xf7ffffffe0000000 0x1efffffffc000000

def z983 : W := mkw 0x503dffb6c0200db0 0xaa07bff6d80401b6 0x300fffffe0001ff9 0xe601fffffc0003ff

def z984 : W := mkw 0xd2f4eb92e9e264b8 0xba5e9d725d3c4c97 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z985 : W := mkw 0x2fe2a0001fd6c000 0x45fc540003fad800 0xeff1e0001fffe006 0x1dfe3c0003fffc00

def z986 : W := mkw 0x557df6b6d2a00990 0xaaafbed6da540132 0x217fe67fe2e001c0 0x442ffccffc5c0038

def z987 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0xfff19fc71fe01ff9 0xfffe33f8e3fc03ff

def z988 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0xfff07fc0ffe01ff9 0xfffe0ff81ffc03ff

def z989 : W := mkw 0x90100bd3e02930d8 0x3202017a7c05261b 0x100007c7e00011f9 0x620000f8fc00023f

def z990 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0x570f9e7f1e071fc5 0xcae1f3cfe3c0e3f8

def z991 : W := mkw 0x7579b6a652e64990 0xeeaf36d4ca5cc932 0x0171860702e701c4 0x402e30c0e05ce038

def z992 : W := mkw 0x5579b6a640000000 0x2aaf36d4c8000000 0xf7ffffffe0000000 0x1efffffffc000000

def z993 : W := mkw 0x12d01f8009a00db0 0x825a03f0013401b6 0xdef01f801de01ff9 0xfbde03f003bc03ff

def z994 : W := mkw 0x7feffd36dfd6c000 0x6ffdffa6dbfad800 0xeffff87fffffe006 0x1dffff0ffffffc00

def z995 : W := mkw 0x280200493fdfff6b 0x4500400927fbffed 0x080000001fffffff 0xe100000003ffffff

def z996 : W := mkw 0x57fdffb6dbe24db0 0xaaffbff6db7c49b6 0xffffffffffffffff 0xffffffffffffffff

def z997 : W := mkw 0x2822a0001fd6c000 0x4504540003fad800 0x097180001fffe006 0x012e300003fffc00

def z998 : W := mkw 0x52bdffb6c0000000 0x2a57bff6d8000000 0xf68fffffe0000000 0x1ed1fffffc000000

def z999 : W := mkw 0x77fdffb6d2040000 0x2effbff6da408000 0xf7ffffffe2070004 0x1efffffffc40e000

def z1000 : W := mkw 0x2fc640001fd6c000 0x45f8c80003fad800 0xeffe60001fffe006 0x1dffcc0003fffc00

def z1001 : W := mkw 0x0020a00000424000 0x0004140000084800 0xb9f1e60003fff1c7 0x573e3cc0007ffe38

def z1002 : W := mkw 0x77fdffb6d2840000 0x6effbff6da508000 0xf7ffffffe0000000 0x1efffffffc000000

def z1003 : W := mkw 0xa022a04b645f7249 0x140454096c8bee49 0x2001e047e01fe006 0x04003c08fc03fc00

def z1004 : W := mkw 0x10101fb6c0000000 0x220203f6d8000000 0xf60e1fffe0000000 0x1ec1c3fffc000000

def z1005 : W := mkw 0x507de2b6c0000000 0x2a0fbc56d8000000 0x207fe07fe0000000 0x040ffc0ffc000000

def z1006 : W := mkw 0x57dd5fb6c0000000 0x2afbabf6d8000000 0xd7fe1fffe0000000 0x1affc3fffc000000

def z1007 : W := mkw 0x80100bd3e02930d8 0x1002017a7c05261b 0x10001fffe00011f9 0x620003fffc00023f

def z1008 : W := mkw 0x482de036c042c000 0x6905bc06d8085800 0x200fe07fe000e002 0x0401fc0ffc001c00

def z1009 : W := mkw 0x0822a0000d52c000 0x0104540001aa5800 0xa9f1e0001fffe006 0x153e3c0003fffc00

def z1010 : W := mkw 0x57edfd36db800d20 0xaafdbfa6db7001a4 0x660ff87ffc000e00 0x8cc1ff0fff8001c0

def z1011 : W := mkw 0x57fdffb6db800d20 0xaaffbff6db7001a4 0xffffffffffe00e00 0x9ffffffffffc01c0

def z1012 : W := mkw 0x80101fffe0293ffb 0x100203fffc0527ff 0x10001fffe0001ff9 0xe20003fffc0003ff

def z1013 : W := mkw 0x080200492d19b66a 0x0100400925a336cd 0x080000001f1fffff 0xe100000003e3ffff

def z1014 : W := mkw 0x20020049361d3f6b 0x0400400926c3a7ed 0x080000001e1f1ffd 0xe100000003c3e3ff

def z1015 : W := mkw 0x0aa6e9188d52c622 0x0154dd2311aa58c4 0xeffff8381fffee06 0x9dffff0703fffdc0

def z1016 : W := mkw 0x6fefe0265fd6c000 0x6dfdfc04cbfad800 0xefffe0071fffe006 0x1dfffc00e3fffc00

def z1017 : W := mkw 0x5ffdffb6c042c000 0x6bffbff6d8085800 0xf7ffffffe000e002 0x1efffffffc001c00

def z1018 : W := mkw 0x8030a2c3602930d8 0x100614586c05261b 0x3001e7c7e00011f9 0x66003cf8fc00023f

def z1019 : W := mkw 0x02e0a00009c24000 0x005c140001384800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z1020 : W := mkw 0x0a864959ad19b66a 0x0150c92b35a336cd 0xfe8ff9fffd1ffe3f 0xbfd1ff3fffa3ffc7

def z1021 : W := mkw 0x47fde2b6c0000000 0x28ffbc56d8000000 0xf7ffe7ffe0000000 0x1efffcfffc000000

def z1022 : W := mkw 0x6fefe012dfd6c000 0x6dfdfc025bfad800 0xefffe000ffffe006 0x1dfffc001ffffc00

def z1023 : W := mkw 0x42ede036c0000000 0x285dbc06d8000000 0x20ffe07fe0000000 0x041ffc0ffc000000

def z1024 : W := mkw 0x0a864918ad10a62a 0x0150c92315a214c5 0xee8e79b8fd18ee3a 0xbdd1cf371fa31dc7

def z1025 : W := mkw 0xcaf4eb92e9e2e4ba 0x595e9d725d3c5c97 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z1026 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0xfff1ffc7ffffffff 0xfffe3ff8ffffffff

def z1027 : W := mkw 0x57fdffb6c92004b0 0x2affbff6d9240096 0xffffffffffe01ff9 0xfffffffffffc03ff

def z1028 : W := mkw 0x6aefe0001fd6c000 0x4d5dfc0003fad800 0x28ffe0001fffe006 0x051ffc0003fffc00

def z1029 : W := mkw 0x0529b42400424000 0x00a5368480084800 0xfffffe7f03ffe006 0x1fffffcfe07ffc00

def z1030 : W := mkw 0x17f4ff92c0000000 0x02fe9ff258000000 0xf7ffffffe0000000 0x1efffffffc000000

def z1031 : W := mkw 0x0030a28240624090 0x00061450480c4812 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z1032 : W := mkw 0xa51b16ef763d3bd9 0x14a362ddeec7a77b 0x560e1ffffc001ff9 0xeac1c3ffff8003ff

def z1033 : W := mkw 0x6feff42c1fd6cb01 0x4dfdfe8583fad960 0xfffffe7f1fffee06 0x9fffffcfe3fffdc0

def z1034 : W := mkw 0x7feff4001fd6c900 0xcffdfe8003fad920 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1035 : W := mkw 0x17d01fa41ba00db0 0x82fa03f4837401b6 0xdff01fff1fe01ff9 0xfbfe03ffe3fc03ff

def z1036 : W := mkw 0x2529a00012464000 0x04a534000248c800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z1037 : W := mkw 0x57fdffb6dbc24000 0x2affbff6db784800 0xffffffffffffe006 0x1ffffffffffffc00

def z1038 : W := mkw 0x90101fffe0293bd9 0x320203fffc05277b 0x10001fffe0001ff9 0xe20003fffc0003ff

def z1039 : W := mkw 0x5579bfb6c0000000 0x2aaf37f6d8000000 0xf77f9fffe0000000 0x1eeff3fffc000000

def z1040 : W := mkw 0x57fdffb6c9a004b0 0xaaffbff6d9340096 0xffffffffe3e011f9 0x7ffffffffc7c023f

def z1041 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0x00000607000011f9 0x600000c0e000023f

def z1042 : W := mkw 0x6fefe02c1fd6c201 0x4dfdfc0583fad840 0xefffe0381fffe006 0x1dfffc0703fffc00

def z1043 : W := mkw 0x4ae4e00009c2c000 0x495c9c0001385800 0x20f1e00001ffe006 0x041e3c00003ffc00

def z1044 : W := mkw 0x0539b6a652200990 0x00a736d4ca440132 0xffffffffffe01ff9 0xfffffffffffc03ff

def z1045 : W := mkw 0x801016e7602939d9 0x100202dcec05273b 0x100007c7e00011f9 0x620000f8fc00023f

def z1046 : W := mkw 0x17d45f801ba00db0 0x82fa8bf0037401b6 0xfffe7f801fe01ff9 0xffffcff003fc03ff

def z1047 : W := mkw 0x42ade936c0000000 0x2855bd26d8000000 0x660ff87fe0000000 0x0cc1ff0ffc000000

def z1048 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0x21ffe00003ffe006 0x043ffc00007ffc00

def z1049 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0xffffe1c0ffffe006 0x1ffffc381ffffc00

def z1050 : W := mkw 0x6d6ba00016d6c000 0x4dad740002dad800 0x0171800002ffe006 0x002e3000005ffc00

def z1051 : W := mkw 0x57edfd36c0000000 0x2afdbfa6d8000000 0xf68ff9ffe0000000 0x1ed1ff3ffc000000

def z1052 : W := mkw 0x52f4eb92c0000000 0x2a5e9d7258000000 0xf7ffffffe0000000 0x1efffffffc000000

def z1053 : W := mkw 0x52fdffb6c0000000 0x2a5fbff6d8000000 0x30ffffffe0000000 0x061ffffffc000000

def z1054 : W := mkw 0x801002c1202930d8 0x100200582405261b 0x10000780000011f9 0x620000f00000023f

def z1055 : W := mkw 0x2d2ba0001fd6c000 0x45a5740003fad800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1056 : W := mkw 0x17d91fa41ba00db0 0x82fb23f4837401b6 0xdff19f871fe01ff9 0xfbfe33f0e3fc03ff

def z1057 : W := mkw 0x602de036c0464000 0x6c05bc06d808c800 0x200fe07fe0070004 0x0401fc0ffc00e000

def z1058 : W := mkw 0x6fefe0000456c000 0x4dfdfc00008ad800 0xefffe00003ffe006 0x1dfffc00007ffc00

def z1059 : W := mkw 0x001002c1202930d8 0x000200582405261b 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z1060 : W := mkw 0xa0020049365f7b49 0x1400400926cbef69 0x080000001e1fffc7 0xc100000003c3fff8

def z1061 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0xfffff8001ffffe07 0x9fffff0003ffffc0

def z1062 : W := mkw 0x57fdffb6c0424000 0x2affbff6d8084800 0xf7ffffffe2e70004 0x1efffffffc5ce000

def z1063 : W := mkw 0x7feffd2c1fd6cf21 0xcffdffa583fad9e4 0xeffff8381fffee06 0x9dffff0703fffdc0

def z1064 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0xfff19f801fff1ffd 0xfffe33f003ffe3ff

def z1065 : W := mkw 0x2aa6e0001fd6c000 0x4554dc0003fad800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1066 : W := mkw 0x77fdffb6d2e64990 0xeeffbff6da5cc932 0xf7ffffffe2e701c4 0x5efffffffc5ce038

def z1067 : W := mkw 0x4060a00000c24000 0x480c140000184800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z1068 : W := mkw 0x6feff4001fd6c900 0x4dfdfe8003fad920 0xeffff8001fffee06 0x9dffff0003fffdc0

def z1069 : W := mkw 0x403de2b6c0000000 0x2807bc56d8000000 0x20ffe1ffe0000000 0x041ffc3ffc000000

def z1070 : W := mkw 0x90101fdbe0293ffa 0x920203fb7c0527ff 0x10001fffe0001ff9 0xe20003fffc0003ff

def z1071 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0x668e79f8fd18ee3a 0xacd1cf3f1fa31dc7

def z1072 : W := mkw 0x0002146d04191b41 0x0000428da0832368 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z1073 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0x56f01f801de01ff9 0xeade03f003bc03ff

def z1074 : W := mkw 0x80100bc3602934f8 0x100201786c05269f 0x10001fc7e0001ff9 0xe20003f8fc0003ff

def z1075 : W := mkw 0x52fdebb6c9a004b0 0xaa5fbd76d9340096 0x20ffe1ffe1e00038 0x241ffc3ffc3c0007

def z1076 : W := mkw 0x00090036c0000000 0x20012006d8000000 0x200f807fe0000000 0x0401f00ffc000000

def z1077 : W := mkw 0x6fefe9109fd6c000 0x4dfdfd2213fad800 0xeffff8381fffe006 0x1dffff0703fffc00

def z1078 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0x4f701e001fe01ff9 0xe9ee03c003fc03ff

def z1079 : W := mkw 0x57fdffb6dba00db0 0xaaffbff6db7401b6 0xf7fffffffee00fc0 0xdeffffffffdc01f8

def z1080 : W := mkw 0x682fe0000456c000 0x4d05fc00008ad800 0x217fe00002ffe006 0x042ffc00005ffc00

def z1081 : W := mkw 0x02a4e91080424000 0x00549d2210084800 0xfffff9f8e3ffe006 0x1fffff3f1c7ffc00

def z1082 : W := mkw 0x57fdffb6db800420 0x2affbff6db700084 0xffffffffffe01e39 0xbffffffffffc03c7

def z1083 : W := mkw 0x57fdffb6d2a00990 0xaaffbff6da540132 0xffffffffe3e011f9 0x7ffffffffc7c023f

def z1084 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0x66ffe0001dffe006 0x0cdffc0003bffc00

def z1085 : W := mkw 0x10191fb6c0000000 0x220323f6d8000000 0x300f9fffe0000000 0x0601f3fffc000000

def z1086 : W := mkw 0x57edfd36c0000000 0x2afdbfa6d8000000 0xf70ffe7fe0000000 0x1ee1ffcffc000000

def z1087 : W := mkw 0x6fefe0001fd6c420 0x4dfdfc0003fad884 0xefffe0001ffffe3f 0xbdfffc0003ffffc7

def z1088 : W := mkw 0x57fdffb6c9a00db0 0xaaffbff6d93401b6 0xf7ffffffe1e01ff9 0xfefffffffc3c03ff

def z1089 : W := mkw 0x354b146d169d1b41 0x86a9628da2d3a368 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z1090 : W := mkw 0x0020a041204b7048 0x0004140824096e09 0xb9f1e7c7e3fff1ff 0x773e3cf8fc7ffe3f

def z1091 : W := mkw 0x7feffd3c9fd6c622 0x6ffdffa793fad8c4 0xeffff8381fffee06 0x9dffff0703fffdc0

def z1092 : W := mkw 0x7feffd349fd6c000 0x6ffdffa693fad800 0xfffff9f8ffffe006 0x1fffff3f1ffffc00

def z1093 : W := mkw 0x452de036c0000000 0x28a5bc06d8000000 0xe70fe07fe0000000 0x1ce1fc0ffc000000

def z1094 : W := mkw 0x656ba00016d64000 0x4cad740002dac800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1095 : W := mkw 0x37d91fa41ba40db1 0x86fb23f4837481b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z1096 : W := mkw 0x8a920bc92d7bf6fa 0x1152417925af7edf 0xdff01f801fffffff 0xfbfe03f003ffffff

def z1097 : W := mkw 0x403de2b6c0000000 0x2807bc56d8000000 0x217fe67fe0000000 0x042ffccffc000000

def z1098 : W := mkw 0x57fdffb6d2000900 0x2affbff6da400120 0xf7ffffffe20001c0 0x5efffffffc400038

def z1099 : W := mkw 0x2022a00016564000 0x0404540002cac800 0xa9f1e0001fffe006 0x153e3c0003fffc00

def z1100 : W := mkw 0x57fdffb6c0424000 0x2affbff6d8084800 0xf7ffffffe01fe006 0x1efffffffc03fc00

def z1101 : W := mkw 0x557df6b6c0000000 0x2aafbed6d8000000 0xb1ffe7ffe0000000 0x163ffcfffc000000

def z1102 : W := mkw 0x4aede036c9c2c000 0x695dbc06d9385800 0x20ffe07fe1e0e002 0x041ffc0ffc3c1c00

def z1103 : W := mkw 0x5ffdffb6c9c2c000 0x6bffbff6d9385800 0xffffffffe3ffe006 0x1ffffffffc7ffc00

def z1104 : W := mkw 0xa80200493f7ffffb 0x1500400927efffff 0x080000001fffffff 0xe100000003ffffff

def z1105 : W := mkw 0x57fdffb6dba004b0 0xaaffbff6db740096 0xffffffffffe00038 0x3ffffffffffc0007

def z1106 : W := mkw 0xd7dd5ff7e02930d8 0x3afbabfefc05261b 0x560e1fffe00011f9 0x6ac1c3fffc00023f

def z1107 : W := mkw 0x8030a2cb606b72d8 0x100614596c0d6e5b 0xb9f1ffffe3ffffff 0xf73e3ffffc7fffff

def z1108 : W := mkw 0x02845d3480000000 0x00508ba690000000 0xf68e7fffe0000000 0x1ed1cffffc000000

def z1109 : W := mkw 0x250b0049161d1240 0x04a1600922c3a248 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z1110 : W := mkw 0x6ae6e0000dd6c000 0x4d5cdc0001bad800 0x00f0600001ffe006 0x001e0c00003ffc00

def z1111 : W := mkw 0x155016801ba00db0 0x82aa02d0037401b6 0x99f007801fe01ff9 0xf33e00f003fc03ff

def z1112 : W := mkw 0x0039a2a640000000 0x00073454c8000000 0xb1ffe7ffe0000000 0x163ffcfffc000000

def z1113 : W := mkw 0x77fdffb6d2c64000 0x6effbff6da58c800 0xffffffffe3ffe006 0x1ffffffffc7ffc00

def z1114 : W := mkw 0x77fdffb6dbc64000 0x6effbff6db78c800 0xffffffffffe70004 0x1ffffffffffce000

def z1115 : W := mkw 0x0a844910a900a42a 0x0150892215201485 0xfe8e79f8fd00fe3b 0xbfd1cf3f1fa01fc7

def z1116 : W := mkw 0x15191fb6c0000000 0x22a323f6d8000000 0x560e1fffe0000000 0x0ac1c3fffc000000

def z1117 : W := mkw 0x28020049241db24b 0x050040092483b649 0x00000000001fe006 0x000000000003fc00

def z1118 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0x4efe60001fffe006 0x09dfcc0003fffc00

def z1119 : W := mkw 0x17c01d001ba00db0 0x82f803a0037401b6 0xcff018001fe01ff9 0xf9fe030003fc03ff

def z1120 : W := mkw 0x17f9bfa65ba00db0 0x82ff37f4cb7401b6 0xffffffffffe01ff9 0xfffffffffffc03ff

def z1121 : W := mkw 0x6aafe0000d56c000 0x4d55fc0001aad800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1122 : W := mkw 0x7feff4241fd6c000 0x6ffdfe8483fad800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1123 : W := mkw 0x2822a0000456c000 0x45045400008ad800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z1124 : W := mkw 0x57fdffb6c9000420 0x2affbff6d9200084 0xf7ffffffe1000038 0x3efffffffc200007

def z1125 : W := mkw 0x553dffb6c0000000 0x2aa7bff6d8000000 0xf70fffffe0000000 0x1ee1fffffc000000

def z1126 : W := mkw 0x502dfd36c0000000 0x2a05bfa6d8000000 0x200ff87fe0000000 0x0401ff0ffc000000

def z1127 : W := mkw 0xa0020049363d3bd9 0x1400400926c7a77b 0x080000001e1f1ffd 0xe100000003c3e3ff

def z1128 : W := mkw 0x17d01f92dba00db0 0xa2fa03f25b7401b6 0xdff01f80ffe01ff9 0xfbfe03f01ffc03ff

def z1129 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0xff8f9fff1f1f1ffd 0xfff1f3ffe3e3e3ff

def z1130 : W := mkw 0x57fdffb6c9800000 0x2affbff6d9300000 0xf7ffffffe1e00000 0x1efffffffc3c0000

def z1131 : W := mkw 0x686fe00004d6c000 0x4d0dfc00009ad800 0x207fe00000ffe006 0x040ffc00001ffc00

def z1132 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0xff8ffffffe1f1fc5 0xdff1ffffffc3e3f8

def z1133 : W := mkw 0x05091436c0000000 0x20a12286d8000000 0xf70f9e7fe0000000 0x1ee1f3cffc000000

def z1134 : W := mkw 0x47adfd36c0000000 0x28f5bfa6d8000000 0xf78fffffe0000000 0x1ef1fffffc000000

def z1135 : W := mkw 0x6aefe0000dd6c000 0x4d5dfc0001bad800 0xa9ffe00003ffe006 0x153ffc00007ffc00

def z1136 : W := mkw 0xb579b6a752e749d1 0x96af36d4ea5ce93a 0x0171860702e701c4 0x402e30c0e05ce038

def z1137 : W := mkw 0x050b146d04191240 0x00a1628da0832248 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z1138 : W := mkw 0x80100bd3e02934fa 0x1002017a7c05269f 0x100007c7e00011f9 0x620000f8fc00023f

def z1139 : W := mkw 0x17dd5fb480000000 0x02fbabf690000000 0xf7ffffffe0000000 0x1efffffffc000000

def z1140 : W := mkw 0x6d6fe00016d6c000 0x4dadfc0002dad800 0xef7fe0001effe006 0x1deffc0003dffc00

def z1141 : W := mkw 0x0502144916191b40 0x00a0428922c32368 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z1142 : W := mkw 0x67ede00012c64000 0x4cfdbc000258c800 0xefffe00003ffe006 0x1dfffc00007ffc00

def z1143 : W := mkw 0x05091d3480000000 0x00a123a690000000 0xf70f9fffe0000000 0x1ee1f3fffc000000

def z1144 : W := mkw 0x1fd45f909ba08db2 0x83fa8bf2137411b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z1145 : W := mkw 0x57d45f909ba00db0 0xaafa8bf2137401b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z1146 : W := mkw 0x57fdffb6dba00db0 0xaaffbff6db7401b6 0xf7fffffffde00e38 0xbeffffffffbc01c7

def z1147 : W := mkw 0x901016c3602939d8 0x920202d86c05273b 0x100007c7e00011f9 0x620000f8fc00023f

def z1148 : W := mkw 0x6feffd349fd6c000 0x4dfdffa693fad800 0xffffffffffffe006 0x1ffffffffffffc00

def z1149 : W := mkw 0x456de036c0000000 0x28adbc06d8000000 0x217fe07fe0000000 0x042ffc0ffc000000

def z1150 : W := mkw 0x5fd45f801ba08db0 0xcbfa8bf0037411b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z1151 : W := mkw 0x8a964bdbed39b6fa 0x1152c97b7da736df 0x560e1ffffc001ff9 0xeac1c3ffff8003ff

def z1152 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0x000001c7e0000038 0x20000038fc000007

def z1153 : W := mkw 0x17e0bd001bc24d20 0x82fc17a0037849a4 0xeff1f8001fffee06 0x9dfe3f0003fffdc0

def z1154 : W := mkw 0x10101ffda0293ffb 0x820203ffb40527ff 0x10001fffe0001ff9 0xe20003fffc0003ff

def z1155 : W := mkw 0x801002f7e02930d8 0x3002005efc05261b 0x100007ffe00011f9 0x620000fffc00023f

def z1156 : W := mkw 0x6feffd3c9fd6cf23 0x4dfdffa793fad9e4 0xeffff8381fffee06 0x9dffff0703fffdc0

def z1157 : W := mkw 0x02c000001ba00db0 0x80580000037401b6 0x08f000001fe01ff9 0xe11e000003fc03ff

def z1158 : W := mkw 0xa00200493fff7ff9 0x9400400927ffefff 0x080000001fffffff 0xe100000003ffffff

def z1159 : W := mkw 0x7fcf5d349f948d20 0xeff9eba693f291a4 0x460e18381c000e00 0x88c1c307038001c0

def z1160 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0xffffe6471fffe006 0x1ffffcc8e3fffc00

def z1161 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0xffffffffe21f0004 0x1ffffffffc43e000

def z1162 : W := mkw 0x8030a283606360d8 0x100614506c0c6c1b 0xa9f1e787e3ffe1fe 0x753e3cf0fc7ffc3f

def z1163 : W := mkw 0x12d00b8009a004b0 0x825a017001340096 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z1164 : W := mkw 0x07c009001ba00db0 0x80f80120037401b6 0xdff019801fe01ff9 0xfbfe033003fc03ff

def z1165 : W := mkw 0x9fd21fc93ffbfffa 0x93fa43f927ff7fff 0xdff01f801fffffff 0xfbfe03f003ffffff

def z1166 : W := mkw 0x52f4ffb6c0000000 0x2a5e9ff6d8000000 0xf6fe7fffe0000000 0x1edfcffffc000000

def z1167 : W := mkw 0x028d493480000000 0x0051a92690000000 0xf68ff9ffe0000000 0x1ed1ff3ffc000000

def z1168 : W := mkw 0xe02fe07fe45f7249 0x3c05fc0ffc8bee49 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z1169 : W := mkw 0x0020a00000424000 0x0004140000084800 0x2171e00002ffe006 0x042e3c00005ffc00

def z1170 : W := mkw 0x88020049247bf2da 0x11004009248f7e5b 0x0800000003fff1ff 0x61000000007ffe3f

def z1171 : W := mkw 0x6aefe0000dd6c000 0x4d5dfc0001bad800 0xeeffe0001dffe006 0x1ddffc0003bffc00

def z1172 : W := mkw 0x57cd5d3480000000 0x2af9aba690000000 0xf78fffffe0000000 0x1ef1fffffc000000

def z1173 : W := mkw 0x00100280092004b0 0x0002005001240096 0x99f007801fe01ff9 0xf33e00f003fc03ff

def z1174 : W := mkw 0x77fdffb6c0464000 0x6effbff6d808c800 0xf7ffffffe0070004 0x1efffffffc00e000

def z1175 : W := mkw 0x07e0a00000424000 0x00fc140000084800 0xeff1e00003ffe006 0x1dfe3c00007ffc00

def z1176 : W := mkw 0x82944bd3e02930d8 0x1052897a7c05261b 0xf68e7fffe00011f9 0x7ed1cffffc00023f

def z1177 : W := mkw 0x6feff4241fd6c000 0x4dfdfe8483fad800 0xefffe6071fffe006 0x1dfffcc0e3fffc00

def z1178 : W := mkw 0x6ae6e0001fd6c000 0x4d5cdc0003fad800 0xa9f1e0001fffe006 0x153e3c0003fffc00

def z1179 : W := mkw 0x557dffb6c0000000 0x2aafbff6d8000000 0x317fffffe0000000 0x062ffffffc000000

def z1180 : W := mkw 0x6d6ba0001fd6c000 0x4dad740003fad800 0xa9f1e0001fffe006 0x153e3c0003fffc00

def z1181 : W := mkw 0x57fdffb6c0000420 0x2affbff6d8000084 0xf7ffffffe0001e39 0xbefffffffc0003c7

def z1182 : W := mkw 0x0a864958ad18b62a 0x0150c92b15a316c5 0x568e79f8fd00fe3b 0xaad1cf3f1fa01fc7

def z1183 : W := mkw 0x07c000001bc24000 0x00f8000003784800 0xcff000001fffe006 0x19fe000003fffc00

def z1184 : W := mkw 0x47fdeb92c0000000 0x08ffbd7258000000 0xf7ffffffe0000000 0x1efffffffc000000

def z1185 : W := mkw 0x6d6ba0001fd6c000 0x4dad740003fad800 0xef7f80001fffe006 0x1deff00003fffc00

def z1186 : W := mkw 0x6feff4241fd6c901 0x4dfdfe8483fad920 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1187 : W := mkw 0x7fefe9001fd6c420 0xcffdfd2003fad884 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1188 : W := mkw 0xe82fe06f645ff249 0x5d05fc0dec8bfe49 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z1189 : W := mkw 0x200b006d041d1241 0x0401600da083a248 0xff0f9e7f1e1f1fc5 0xdfe1f3cfe3c3e3f8

def z1190 : W := mkw 0x6fefe0000dd6c000 0x4dfdfc0001bad800 0xe7ffe00001ffe006 0x1cfffc00003ffc00

def z1191 : W := mkw 0x2822a0001fd6c000 0x4504540003fad800 0x08f060001fffe006 0x011e0c0003fffc00

def z1192 : W := mkw 0x08064958a418b62a 0x0100c92b148316c5 0xfe0e79f8fc18fe3b 0xbfc1cf3f1f831fc7

def z1193 : W := mkw 0x08064058a418b20a 0x0100c80b14831641 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z1194 : W := mkw 0x17d45f909ba00db0 0x82fa8bf2137401b6 0xdff07f80ffe01ff9 0xfbfe0ff01ffc03ff

def z1195 : W := mkw 0x52fdebb6c0000000 0x2a5fbd76d8000000 0xb1ffe7ffe0000000 0x163ffcfffc000000

def z1196 : W := mkw 0x15101f8012200db0 0x82a203f0024401b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z1197 : W := mkw 0x0aa4e0000942c000 0x01549c0001285800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z1198 : W := mkw 0x02900b801ba00db0 0x80520170037401b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z1199 : W := mkw 0x7feffd349fd6c000 0x6ffdffa693fad800 0xfffffe7f1fffe006 0x1fffffcfe3fffc00

def z1200 : W := mkw 0x17d45fb6c0000000 0x22fa8bf6d8000000 0xf7fe7fffe0000000 0x1effcffffc000000

def z1201 : W := mkw 0x0020a00000424000 0x0004140000084800 0x20f1e00001ffe006 0x041e3c00003ffc00

def z1202 : W := mkw 0x57fdffb6c02004b0 0xaaffbff6d8040096 0xf7ffffffe0000038 0x3efffffffc000007

def z1203 : W := mkw 0x47fdf6a640000000 0x08ffbed4c8000000 0xf7ffffffe0000000 0x1efffffffc000000

def z1204 : W := mkw 0x3fcf5d3c9f948f23 0x87f9eba793f291e4 0x460e18381c000e00 0x88c1c307038001c0

def z1205 : W := mkw 0x57fdffb6db800d20 0xaaffbff6db7001a4 0xfffffffffe001fc1 0xdfffffffffc003f8

def z1206 : W := mkw 0x453df6b6c0000000 0x28a7bed6d8000000 0xf7ffffffe0000000 0x1efffffffc000000

def z1207 : W := mkw 0x0a864918ad10a62a 0x0150c92315a214c5 0xde8e79b8fd00fe3b 0xbbd1cf371fa01fc7

def z1208 : W := mkw 0x801016e7602930d8 0x100202dcec05261b 0x10001fffe00011f9 0x620003fffc00023f

def z1209 : W := mkw 0x0509142400000000 0x00a1228480000000 0xf78fffffe0000000 0x1ef1fffffc000000

def z1210 : W := mkw 0x6feff4001fd6c000 0x4dfdfe8003fad800 0xfffffe001fffe006 0x1fffffc003fffc00

def z1211 : W := mkw 0x1ac64958ad98b62a 0x8358c92b15b316c5 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z1212 : W := mkw 0x801002cb60293bd9 0x100200596c05277b 0x100007c7e0001ff9 0xe20000f8fc0003ff

def z1213 : W := mkw 0x001002801ba00db0 0x80020050037401b6 0x08f001801fe01ff9 0xe11e003003fc03ff

def z1214 : W := mkw 0x6feffd001fd6cd20 0x4dfdffa003fad9a4 0xffffff801fffffff 0xfffffff003ffffff

def z1215 : W := mkw 0x250b146d161d1b41 0x04a1628da2c3a368 0x4f0f9e3f1e1f1fc5 0xc9e1f3c7e3c3e3f8

def z1216 : W := mkw 0x00044036c0000000 0x20008806d8000000 0x200e607fe0000000 0x0401cc0ffc000000

def z1217 : W := mkw 0x97d01fc37ba93df8 0x92fa03f86f7527bf 0x56001fc7fc001ff9 0xeac003f8ff8003ff

def z1218 : W := mkw 0x1539bfb6c0000000 0x22a737f6d8000000 0xf7ffffffe0000000 0x1efffffffc000000

def z1219 : W := mkw 0x6029a00000464000 0x4c0534000008c800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z1220 : W := mkw 0x254b146d169d1b41 0x04a9628da2d3a368 0xff7f9e7f1eff1fc5 0xdfeff3cfe3dfe3f8

def z1221 : W := mkw 0x6fefe0241fd6c000 0x4dfdfc0483fad800 0xefffe07f1fffe006 0x1dfffc0fe3fffc00

def z1222 : W := mkw 0x17d01f801ba00db0 0x82fa03f0037401b6 0xfffe1ff81fe01ff9 0xffffc3ff03fc03ff

def z1223 : W := mkw 0x5ffdffb6c9008422 0x2bffbff6d9201084 0xf7ffffffe0000000 0x1efffffffc000000

def z1224 : W := mkw 0x6fefe9001fd6c420 0x4dfdfd2003fad884 0xeffff8001fffee06 0x9dffff0003fffdc0

def z1225 : W := mkw 0x0010028000200090 0x0002005000040012 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z1226 : W := mkw 0x80020049247b72d8 0x10004009248f6e5b 0x080000001fffffff 0xe100000003ffffff

def z1227 : W := mkw 0x801002c360293df8 0x900200586c0527bf 0x100007c7e0001ff9 0xe20000f8fc0003ff

def z1228 : W := mkw 0x1fd45f801ba08db0 0x83fa8bf0037411b6 0xdff07f801fe0fffb 0xfbfe0ff003fc1fff

def z1229 : W := mkw 0x57fdffb6c9200db0 0xaaffbff6d92401b6 0xfffffffffd001ff9 0xffffffffffa003ff

def z1230 : W := mkw 0x252bb42c16564b01 0x04a5768582cac960 0xeffff8381fffee06 0x9dffff0703fffdc0

def z1231 : W := mkw 0x2fafe0001f56c000 0x05f5fc0003ead800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1232 : W := mkw 0x6feba0001fd6c000 0x4dfd740003fad800 0xcff180001fffe006 0x19fe300003fffc00

def z1233 : W := mkw 0x07d016801ba00990 0x00fa02d003740132 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z1234 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0x21ffe7ffe0000000 0x043ffcfffc000000

def z1235 : W := mkw 0x557df6b6c0000000 0x2aafbed6d8000000 0xf77ffe7fe0000000 0x1eefffcffc000000

def z1236 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0x677fe0001effe006 0x0ceffc0003dffc00

def z1237 : W := mkw 0x6fede0001bc6c000 0x4dfdbc000378d800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z1238 : W := mkw 0x57fdffb6c0c24000 0x6affbff6d8184800 0xf7ffffffe0e00000 0x1efffffffc1c0000

def z1239 : W := mkw 0x82900bc3692934f8 0x105201786d25269f 0xde801fc7fd001ff9 0xfbd003f8ffa003ff

def z1240 : W := mkw 0xa80200493ffffbd9 0x5500400927ffff7b 0x080000001fffffff 0xe100000003ffffff

def z1241 : W := mkw 0x57fdffb6db800000 0x2affbff6db700000 0xf7fffffffc000000 0x1effffffff800000

def z1242 : W := mkw 0x17d91fb6c0000000 0x22fb23f6d8000000 0xf7ff9fffe0000000 0x1efff3fffc000000

def z1243 : W := mkw 0x47ede0001bc24000 0x08fdbc0003784800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1244 : W := mkw 0x57fdffb6c0624090 0x2affbff6d80c4812 0xffffffffe3fff1ff 0x7ffffffffc7ffe3f

def z1245 : W := mkw 0x47edf436c0000000 0x28fdbe86d8000000 0xf7fffe7fe0000000 0x1effffcffc000000

def z1246 : W := mkw 0x0020a0001bc24000 0x0004140003784800 0xa9f1e0001fffe006 0x153e3c0003fffc00

def z1247 : W := mkw 0x4ae6e0000dd2c000 0x495cdc0001ba5800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1248 : W := mkw 0x6862a0001fd6c000 0x4d0c540003fad800 0x087000001fffe006 0x010e000003fffc00

def z1249 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0xfffff8781fffe006 0x1fffff0f03fffc00

def z1250 : W := mkw 0x6fefe9189fd6c622 0x4dfdfd2313fad8c4 0xfffff9b81ffffe3f 0xbfffff3703ffffc7

def z1251 : W := mkw 0x90101fffe02936fa 0x320203fffc0526df 0x10001fffe0001ff9 0xe20003fffc0003ff

def z1252 : W := mkw 0x6fe6e0001fd6c000 0x4dfcdc0003fad800 0xcff060001fffe006 0x19fe0c0003fffc00

def z1253 : W := mkw 0x57fdffb6c0000d20 0xaaffbff6d80001a4 0xf7ffffffe0000e00 0x9efffffffc0001c0

def z1254 : W := mkw 0x901016e7602930d8 0x320202dcec05261b 0x100007c7e00011f9 0x620000f8fc00023f

def z1255 : W := mkw 0x67efe00016564000 0x0cfdfc0002cac800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1256 : W := mkw 0x57fdffb6c9000000 0x2affbff6d9200000 0xfffffffffd000000 0x1fffffffffa00000

def z1257 : W := mkw 0x02a4e912c0000000 0x00549d2258000000 0xf68ff9ffe0000000 0x1ed1ff3ffc000000

def z1258 : W := mkw 0x402df436c0000000 0x2805be86d8000000 0x300ffe7fe0000000 0x0601ffcffc000000

def z1259 : W := mkw 0x078d5d349b000d20 0x00f1aba6936001a4 0xff8fffffff001ff9 0xfff1ffffffe003ff

def z1260 : W := mkw 0x57cd5d36c0000000 0x2af9aba6d8000000 0x460e187fe0000000 0x08c1c30ffc000000

def z1261 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0xb08067c7e00011f9 0x76100cf8fc00023f

def z1262 : W := mkw 0xe82fe05be45ff24a 0x5d05fc0b7c8bfe49 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z1263 : W := mkw 0x57fdffb6db800d20 0xaaffbff6db7001a4 0xfffffffffd001e39 0xbfffffffffa003c7

def z1264 : W := mkw 0x57fdffb6dba00db0 0xaaffbff6db7401b6 0xf7ffffffe3e001f8 0x7efffffffc7c003f

def z1265 : W := mkw 0x7ffdffb6dbc6c000 0x6fffbff6db78d800 0xf7ffffffe3e7e006 0x1efffffffc7cfc00

def z1266 : W := mkw 0x5ffdffb6c9e2c4b0 0xebffbff6d93c5896 0xf7ffffffe1e0e03a 0x3efffffffc3c1c07

def z1267 : W := mkw 0x250b142d16150b41 0x04a16285a2c2a168 0xf70f9e7f1e070fc4 0xdee1f3cfe3c0e1f8

def z1268 : W := mkw 0x6d6fe0001fd6c000 0x4dadfc0003fad800 0x297fe0001fffe006 0x052ffc0003fffc00

def z1269 : W := mkw 0x57fdf6b6c0000000 0x2affbed6d8000000 0xe7ffe67fe0000000 0x1cfffccffc000000

def z1270 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0xffffe1801ffff03f 0x3ffffc3003fffe07

def z1271 : W := mkw 0x0fe6e0001fd2c000 0x01fcdc0003fa5800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1272 : W := mkw 0x8030a2c3606b70d8 0x100614586c0d6e1b 0xffffffffe3fff1ff 0x7ffffffffc7ffe3f

def z1273 : W := mkw 0x6fefe9109fd6c422 0x4dfdfd2213fad884 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1274 : W := mkw 0x8822a04b645bf24a 0x110454096c8b7e49 0x2001e047e01fe006 0x04003c08fc03fc00

def z1275 : W := mkw 0x57fdffb6c0a00090 0xaaffbff6d8140012 0xf7ffffffe0e00000 0x1efffffffc1c0000

def z1276 : W := mkw 0x8022a04b645b7248 0x100454096c8b6e49 0x200fe07fe01fe006 0x0401fc0ffc03fc00

def z1277 : W := mkw 0x4ac64958ad98b62a 0x4958c92b15b316c5 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z1278 : W := mkw 0x801002cb602932d8 0x100200596c05265b 0x10001fffe0001ff9 0xe20003fffc0003ff

def z1279 : W := mkw 0x17d91fa41ba00db0 0x82fb23f4837401b6 0xdffe1fb81fe01ff9 0xfbffc3f703fc03ff

def z1280 : W := mkw 0x200b146d041d1b41 0x0401628da083a368 0xfe0f9e7f1c1f1fc5 0xdfc1f3cfe383e3f8

def z1281 : W := mkw 0x07c014001ba00db0 0x80f80280037401b6 0xdff01e001fe01ff9 0xfbfe03c003fc03ff

def z1282 : W := mkw 0x17d01fb49ba00db0 0xa2fa03f6937401b6 0xdff01fb81fe01ff9 0xfbfe03f703fc03ff

def z1283 : W := mkw 0x52fdebb6c0000000 0x2a5fbd76d8000000 0xf6fff9ffe0000000 0x1edfff3ffc000000

def z1284 : W := mkw 0x6fefe0109fd6c000 0x4dfdfc0213fad800 0xefffe078ffffe006 0x1dfffc0f1ffffc00

def z1285 : W := mkw 0x6fefe0349fd6c000 0x6dfdfc0693fad800 0xefffe0381fffe006 0x1dfffc0703fffc00

def z1286 : W := mkw 0x0a864918ad10a62a 0x0150c92315a214c5 0xf68e79f8fd00ee3a 0xbed1cf3f1fa01dc7

def z1287 : W := mkw 0x4569a00000424000 0x08ad340000084800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z1288 : W := mkw 0x402de036c0000000 0x2805bc06d8000000 0xb08fe1ffe0000000 0x1611fc3ffc000000

def z1289 : W := mkw 0x503df6b6c0000000 0x2a07bed6d8000000 0x200fe67fe0000000 0x0401fccffc000000

def z1290 : W := mkw 0x0a8640482d18b208 0x0150c80905a31641 0xfe8e79f8fd18fe3b 0xbfd1cf3f1fa31fc7

def z1291 : W := mkw 0x0020a00000424000 0x0004140000084800 0xb9f1e18003fff03f 0x373e3c30007ffe07

def z1292 : W := mkw 0x9af4eb92e9e2e4ba 0x935e9d725d3c5c97 0x00f06180e1e0e03a 0x201e0c301c3c1c07

def z1293 : W := mkw 0x57dd5fb49ba00db0 0xaafbabf6937401b6 0xfffe7ff8ffe01ff9 0xffffcfff1ffc03ff

def z1294 : W := mkw 0x42e4e00000424000 0x085c9c0000084800 0xa9f1e00003ffe006 0x153e3c00007ffc00

def z1295 : W := mkw 0x15501f8012a00db0 0x82aa03f0025401b6 0xdf701f801ee01ff9 0xfbee03f003dc03ff

def z1296 : W := mkw 0x77fdffb6dbe64db0 0xeeffbff6db7cc9b6 0xffffffffffe71ffd 0xfffffffffffce3ff

def z1297 : W := mkw 0x6fefe0001fd6c900 0x4dfdfc0003fad920 0xefffe0001fffffc7 0xddfffc0003fffff8

def z1298 : W := mkw 0x10101f801ba00db0 0x820203f0037401b6 0x99f01f801fe01ff9 0xf33e03f003fc03ff

def z1299 : W := mkw 0x57fdffb6db000d20 0x2affbff6db6001a4 0xffffffffff001ff9 0xffffffffffe003ff

def z1300 : W := mkw 0x17d01fa65ba00db0 0xa2fa03f4cb7401b6 0xdff01f871fe01ff9 0xfbfe03f0e3fc03ff

def z1301 : W := mkw 0x27eba0001fd64000 0x04fd740003fac800 0xefffe0001fffe006 0x1dfffc0003fffc00

def z1302 : W := mkw 0x17d91f801ba00db0 0x82fb23f0037401b6 0xffff9f801fe01ff9 0xfffff3f003fc03ff

def z1303 : W := mkw 0x12d00b801ba00db0 0x825a0170037401b6 0x99f007801fe01ff9 0xf33e00f003fc03ff

def z1304 : W := mkw 0x0034e292c0000000 0x00069c5258000000 0xb1ffe7ffe0000000 0x163ffcfffc000000

def z1305 : W := mkw 0x801002c3602930d8 0x100200586c05261b 0x00000647e00001c0 0x400000c8fc000038

def z1306 : W := mkw 0x6569a00012c64000 0x4cad34000258c800 0x2171e00002ffe006 0x042e3c00005ffc00

def z1307 : W := mkw 0x57fdffb6c0000000 0x2affbff6d8000000 0xfffffffffc001e01 0x9fffffffff8003c0

def z1308 : W := mkw 0x77d91f801ba40db0 0xcefb23f0037481b6 0xdff01f801fe01ff9 0xfbfe03f003fc03ff

def z1309 : W := mkw 0x6feff42c1fd6cb01 0x4dfdfe8583fad960 0xfffffe381fffffc7 0xdfffffc703fffff8

def z1310 : W := mkw 0x57fdffb6c0200090 0x2affbff6d8040012 0xf7ffffffe2e001c0 0x5efffffffc5c0038

def z1311 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0x09f1e0001fffe006 0x013e3c0003fffc00

def z1312 : W := mkw 0xa51216c9367f7bd9 0x14a242d926cfef7b 0xdff01f801fffffff 0xfbfe03f003ffffff

def z1313 : W := mkw 0xd7fdffb6c0624090 0x3affbff6d80c4812 0xf7ffffffe0e00000 0x1efffffffc1c0000

def z1314 : W := mkw 0x402de036c0000000 0x2805bc06d8000000 0xb10fe67fe0000000 0x1621fccffc000000

def z1315 : W := mkw 0x6fefe0001fd6c000 0x4dfdfc0003fad800 0x4f7f80001fffe006 0x09eff00003fffc00

def z1316 : W := mkw 0x57fdffb6d2a00db0 0xaaffbff6da5401b6 0xf7ffffffe2e01ff9 0xfefffffffc5c03ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(1,[z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z6,z5,z7])],[(1,[z8,z9,z2,z3,z6,z5]),(1,[z0,z1,z2,z3,z10,z5]),(1,[z0,z1,z2,z11,z6,z5]),(0,[z0,z1,z2,z12,z6,z13,z5]),(0,[z14,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z15,z16,z3,z5])],[(0,[z0,z1,z2,z17,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z18,z5]),(0,[z19,z0,z1,z2,z3,z6,z5]),(0,[z0,z2,z20,z3,z12,z6,z5]),(1,[z21,z0,z1,z2,z20,z5]),(0,[z0,z1,z2,z22,z3,z6,z5])],[(0,[z0,z1,z23,z24,z3,z6,z5]),(0,[z25,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z6,z26,z5]),(0,[z0,z1,z2,z3,z27,z6,z5])],[(0,[z0,z1,z28,z2,z3,z6,z5]),(0,[z29,z1,z30,z2,z3,z6,z5]),(0,[z0,z1,z2,z31,z3,z6,z5])],[(0,[z32,z0,z1,z2,z3,z33,z5]),(0,[z34,z0,z1,z2,z20,z6,z5]),(0,[z0,z1,z35,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z36])],[(0,[z0,z1,z37,z2,z3,z6,z5]),(0,[z0,z1,z2,z12,z6,z38,z5]),(0,[z0,z1,z2,z3,z39,z5,z40])],[(0,[z0,z1,z2,z3,z6,z41,z5]),(0,[z25,z0,z1,z2,z3,z39,z5]),(0,[z0,z1,z2,z42,z3,z6,z5]),(1,[z0,z1,z2,z3,z43,z5]),(0,[z0,z1,z2,z3,z6,z5,z44])]],
   [[(0,[z45,z0,z1,z2,z3,z6,z5]),(1,[z0,z46,z2,z12,z6,z5]),(0,[z0,z1,z2,z12,z6,z47,z5]),(0,[z0,z48,z1,z2,z15,z3,z5]),(0,[z49,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z50,z5]),(0,[z0,z1,z2,z3,z6,z5,z51])],[(0,[z9,z1,z52,z2,z3,z6,z5]),(0,[z53,z0,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z3,z5,z54]),(0,[z0,z55,z1,z2,z3,z6,z5])],[(0,[z56,z0,z1,z2,z3,z6,z5]),(0,[z57,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z58,z3,z6,z5]),(0,[z0,z1,z2,z59,z3,z6,z5])],[(0,[z0,z1,z2,z60,z3,z6,z5]),(0,[z0,z1,z2,z20,z6,z5,z61]),(0,[z0,z1,z2,z3,z6,z5,z62]),(0,[z63,z0,z1,z3,z6,z13,z5]),(0,[z64,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z65,z3,z6,z5])],[(1,[z0,z1,z2,z66,z6,z5]),(0,[z67,z0,z1,z2,z3,z6,z5]),(0,[z34,z0,z1,z2,z3,z6,z5]),(0,[z68,z21,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z6,z69,z5]),(0,[z0,z1,z2,z70,z3,z6,z5]),(0,[z0,z1,z2,z71,z3,z6,z5]),(0,[z0,z1,z2,z3,z72,z6,z5]),(0,[z0,z1,z2,z3,z73,z39,z5])],[(0,[z0,z1,z2,z20,z74,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z75]),(0,[z0,z1,z2,z3,z6,z5,z76])],[(0,[z1,z2,z77,z3,z78,z6,z5]),(0,[z0,z1,z79,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z80,z6,z5]),(0,[z0,z1,z2,z81,z12,z6,z5]),(0,[z0,z1,z2,z20,z6,z13,z5]),(0,[z0,z1,z2,z3,z13,z39,z5]),(0,[z0,z1,z2,z3,z6,z5,z82]),(0,[z0,z1,z2,z3,z83,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z84])]],
   [[(0,[z0,z1,z2,z85,z3,z6,z5]),(0,[z0,z46,z1,z2,z3,z39,z5]),(0,[z0,z1,z2,z12,z6,z26,z5]),(0,[z68,z0,z2,z3,z12,z6,z5]),(0,[z68,z0,z2,z3,z6,z5,z86])],[(1,[z0,z52,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z87,z6,z5]),(0,[z88,z0,z1,z2,z3,z6,z5])],[(0,[z89,z90,z0,z1,z3,z6,z5]),(0,[z91,z0,z1,z2,z3,z6,z5]),(0,[z0,z92,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z93,z6,z5]),(1,[z0,z1,z94,z95,z6,z5])],[(0,[z96,z0,z1,z2,z3,z6,z5]),(0,[z0,z97,z1,z2,z3,z6,z5]),(0,[z0,z98,z2,z3,z12,z6,z5]),(1,[z0,z1,z2,z20,z6,z5]),(0,[z0,z1,z2,z3,z6,z99,z5])],[(0,[z0,z1,z2,z3,z6,z5,z100]),(0,[z101,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z5,z102,z103]),(0,[z0,z1,z2,z3,z6,z4,z5]),(0,[z104,z21,z0,z1,z2,z3,z5])],[(1,[z90,z1,z24,z3,z6,z5]),(0,[z0,z1,z2,z24,z20,z6,z5]),(0,[z0,z1,z2,z3,z6,z10,z5]),(0,[z0,z1,z105,z2,z3,z39,z5]),(1,[z106,z1,z2,z3,z6,z5])],[(0,[z0,z107,z1,z2,z15,z6,z5])],[(1,[z0,z1,z2,z108,z6,z5]),(0,[z0,z1,z2,z3,z6,z109,z5]),(0,[z0,z1,z110,z2,z3,z6,z5]),(0,[z111,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z39,z5,z61])]],
   [[(0,[z112,z0,z1,z2,z3,z6,z5]),(0,[z29,z0,z1,z2,z20,z6,z5]),(0,[z0,z1,z94,z2,z12,z6,z5]),(0,[z68,z0,z1,z2,z59,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z113])],[(0,[z0,z1,z2,z3,z78,z6,z5]),(0,[z0,z1,z2,z3,z114,z6,z5]),(1,[z0,z2,z3,z6,z5,z115]),(0,[z116,z0,z1,z2,z3,z117,z5]),(0,[z0,z1,z2,z20,z118,z6,z5]),(0,[z0,z1,z2,z119,z3,z6,z5]),(0,[z0,z120,z1,z2,z121,z6,z5]),(0,[z0,z1,z2,z74,z3,z6,z61])],[(1,[z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z122,z3,z6,z5]),(0,[z90,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z103]),(0,[z21,z0,z1,z2,z3,z5,z103]),(0,[z116,z0,z1,z2,z3,z123,z5]),(0,[z21,z0,z46,z1,z2,z3,z5]),(0,[z0,z1,z124,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z125,z126,z5]),(0,[z63,z0,z1,z2,z6,z73,z5]),(0,[z0,z1,z2,z3,z126,z73,z5])],[(0,[z127,z0,z1,z2,z77,z6,z5]),(0,[z0,z107,z1,z2,z12,z6,z5]),(0,[z128,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z43,z5]),(0,[z0,z129,z1,z2,z3,z6,z5]),(0,[z130,z0,z1,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z74,z3,z5])],[(0,[z0,z1,z2,z3,z131,z6,z5]),(0,[z0,z1,z2,z24,z3,z6,z5]),(0,[z0,z132,z1,z2,z3,z6,z5]),(0,[z0,z1,z133,z2,z3,z6,z5]),(0,[z116,z0,z1,z2,z20,z6,z5]),(0,[z34,z0,z98,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z134,z5]),(1,[z0,z135,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z136,z5]),(1,[z0,z1,z2,z137,z3,z5]),(0,[z0,z1,z2,z3,z6,z138,z5])],[(1,[z91,z0,z1,z2,z6,z5]),(0,[z0,z1,z2,z3,z6,z139,z5]),(0,[z0,z1,z2,z3,z6,z5,z102]),(0,[z0,z1,z23,z2,z20,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z54]),(0,[z0,z1,z2,z3,z6,z5,z140])],[(0,[z68,z8,z0,z2,z3,z6,z5]),(0,[z90,z45,z1,z2,z3,z6,z5]),(0,[z90,z0,z1,z2,z3,z39,z5])],[(0,[z29,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z125,z39,z5]),(0,[z141,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z142,z5]),(0,[z0,z1,z2,z3,z6,z5,z143]),(0,[z0,z1,z23,z2,z144,z3,z5]),(0,[z0,z107,z1,z2,z3,z39,z5]),(0,[z145,z0,z1,z2,z6,z5,z61]),(0,[z0,z1,z2,z3,z146,z6,z5])]],
   [[(0,[z147,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z148,z3,z6,z5]),(1,[z0,z1,z2,z12,z39,z5]),(0,[z0,z1,z2,z3,z6,z149,z5]),(0,[z21,z0,z1,z2,z3,z149,z5]),(0,[z21,z0,z150,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z39,z5,z151])],[(1,[z0,z1,z2,z152,z6,z5]),(0,[z153,z0,z1,z2,z20,z6,z5]),(0,[z0,z1,z2,z154,z12,z6,z5]),(0,[z0,z155,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z156,z6,z5]),(0,[z157,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z158]),(0,[z0,z159,z1,z2,z3,z6,z5])],[(0,[z34,z21,z0,z1,z2,z3,z5]),(0,[z0,z1,z160,z2,z3,z6,z5]),(1,[z0,z161,z2,z3,z6,z5]),(0,[z0,z162,z1,z2,z3,z6,z5]),(0,[z145,z0,z1,z2,z74,z6,z5]),(0,[z0,z1,z163,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z69,z39,z5])],[(0,[z0,z1,z24,z3,z6,z5,z164]),(0,[z116,z0,z1,z2,z3,z6,z5]),(0,[z165,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z166])],[(0,[z127,z1,z2,z3,z78,z6,z5]),(0,[z167,z0,z1,z2,z3,z6,z5]),(0,[z0,z168,z1,z2,z3,z6,z5]),(0,[z169,z0,z1,z2,z3,z6,z5]),(0,[z170,z0,z1,z2,z3,z39,z5])],[(0,[z25,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z65,z73,z5]),(0,[z171,z0,z1,z2,z3,z39,z5]),(0,[z0,z1,z172,z2,z3,z6,z5])],[(0,[z0,z1,z2,z173,z3,z6,z5]),(0,[z0,z1,z2,z12,z78,z6,z5]),(0,[z0,z1,z2,z3,z125,z174,z5]),(0,[z0,z1,z2,z3,z6,z5,z175]),(0,[z0,z1,z2,z3,z176,z6,z5]),(0,[z0,z1,z2,z177,z3,z6,z5]),(0,[z0,z1,z2,z3,z178,z6,z5]),(0,[z89,z179,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z180,z3,z6,z5])],[(0,[z0,z1,z2,z12,z6,z5,z103]),(0,[z0,z1,z2,z181,z3,z6,z5]),(0,[z21,z0,z1,z2,z20,z6,z5]),(0,[z182,z21,z0,z1,z2,z3,z5])]],
   [[(0,[z183,z0,z1,z2,z12,z6,z5]),(0,[z49,z0,z1,z2,z3,z5,z86])],[(0,[z34,z184,z0,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z185])],[(0,[z186,z0,z1,z2,z3,z6,z5]),(0,[z187,z0,z107,z1,z2,z6,z5]),(0,[z0,z1,z188,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z126,z189,z5]),(0,[z0,z48,z1,z2,z3,z73,z5]),(0,[z0,z1,z2,z3,z190,z6,z5]),(0,[z0,z1,z2,z191,z3,z6,z5]),(1,[z21,z0,z1,z2,z146,z5])],[(0,[z0,z1,z2,z77,z12,z6,z5]),(1,[z67,z0,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z192,z5]),(0,[z0,z48,z2,z3,z125,z6,z5])],[(0,[z0,z1,z193,z2,z3,z6,z5]),(0,[z0,z1,z2,z194,z3,z6,z5]),(0,[z21,z0,z107,z1,z2,z3,z5]),(0,[z195,z0,z1,z2,z3,z6,z5])],[(0,[z196,z0,z1,z2,z3,z6,z5]),(0,[z153,z0,z1,z2,z3,z197,z5]),(0,[z198,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z12,z6,z149,z5]),(0,[z0,z1,z1,z2,z20,z6,z5]),(0,[z0,z1,z2,z199,z3,z6,z5])],[(0,[z0,z1,z200,z2,z3,z6,z5]),(0,[z0,z1,z2,z201,z3,z6,z5]),(0,[z0,z1,z2,z202,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z6,z5]),(0,[z0,z1,z2,z203,z3,z6,z5]),(0,[z0,z1,z2,z3,z204,z5,z103]),(0,[z0,z1,z2,z205,z3,z6,z5]),(0,[z0,z2,z3,z12,z6,z149,z5]),(1,[z0,z1,z2,z206,z6,z5]),(0,[z0,z1,z207,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z3,z6,z5])],[(0,[z0,z1,z2,z3,z208,z6,z5]),(0,[z0,z209,z1,z2,z3,z6,z5]),(0,[z127,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z77,z3,z39,z5]),(0,[z210,z0,z1,z2,z20,z6,z5]),(0,[z211,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z212])]],
   [[(0,[z0,z1,z2,z3,z6,z213,z5]),(0,[z127,z187,z1,z2,z3,z6,z5]),(0,[z0,z1,z94,z95,z3,z6,z5]),(1,[z21,z0,z1,z2,z3,z5])],[(0,[z127,z0,z1,z2,z6,z73,z5]),(0,[z0,z1,z214,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z215,z6,z5]),(0,[z0,z1,z2,z216,z3,z6,z5]),(1,[z0,z1,z2,z3,z217,z5]),(0,[z218,z21,z0,z1,z2,z3,z5]),(0,[z130,z21,z0,z1,z2,z3,z5]),(1,[z21,z0,z1,z2,z219,z5])],[(0,[z90,z0,z1,z30,z3,z6,z5]),(0,[z21,z63,z0,z1,z2,z3,z5]),(0,[z0,z107,z1,z94,z2,z6,z5])],[(0,[z127,z0,z1,z2,z3,z39,z5]),(0,[z21,z0,z1,z2,z3,z197,z5]),(0,[z0,z1,z2,z3,z6,z5,z115]),(0,[z116,z0,z98,z2,z3,z6,z5]),(0,[z0,z220,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z221]),(0,[z222,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z223,z3,z6,z5])],[(0,[z0,z1,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z224,z3,z6,z5]),(0,[z0,z2,z3,z6,z5,z84,z164])],[(1,[z0,z225,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z226,z6,z5]),(0,[z0,z227,z1,z2,z3,z6,z5]),(0,[z29,z21,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z20,z6,z5,z103]),(0,[z0,z1,z2,z3,z6,z5,z228]),(0,[z229,z0,z1,z2,z3,z6,z5]),(0,[z0,z230,z1,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z3,z231,z5])],[(0,[z232,z0,z1,z2,z3,z6,z5]),(0,[z210,z0,z1,z2,z3,z6,z5]),(0,[z233,z0,z1,z2,z3,z6,z5]),(1,[z0,z92,z1,z2,z6,z5]),(0,[z0,z1,z2,z16,z3,z189,z5]),(0,[z63,z0,z1,z2,z6,z234,z5]),(0,[z0,z1,z2,z3,z231,z39,z5])],[(0,[z235,z0,z1,z2,z3,z6,z5]),(1,[z0,z1,z3,z6,z5,z236]),(0,[z237,z0,z1,z2,z3,z6,z5])]],
   [[(0,[z0,z1,z2,z3,z6,z238,z5]),(0,[z89,z45,z0,z1,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z239,z5]),(0,[z0,z1,z2,z3,z174,z73,z5]),(0,[z0,z1,z95,z3,z6,z13,z5]),(1,[z240,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z50,z39,z5])],[(0,[z0,z1,z2,z3,z241,z6,z5]),(0,[z242,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z243])],[(1,[z0,z1,z244,z3,z6,z5]),(0,[z0,z48,z1,z2,z3,z189,z5]),(0,[z0,z1,z2,z3,z126,z39,z5]),(1,[z21,z0,z1,z2,z3,z151]),(0,[z0,z1,z2,z245,z3,z6,z5])],[(0,[z29,z90,z1,z2,z3,z6,z5]),(1,[z0,z246,z2,z3,z6,z5]),(0,[z210,z0,z1,z2,z3,z197,z5]),(1,[z68,z0,z2,z12,z6,z5]),(0,[z0,z120,z1,z2,z20,z6,z5]),(0,[z0,z1,z2,z20,z6,z149,z5]),(0,[z0,z1,z2,z247,z3,z6,z5])],[(0,[z21,z187,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z248,z3,z6,z5]),(1,[z0,z1,z2,z59,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z249]),(0,[z0,z1,z161,z2,z3,z6,z5]),(0,[z21,z0,z250,z1,z2,z3,z5])],[(0,[z0,z1,z2,z251,z3,z6,z5]),(0,[z0,z1,z2,z2,z3,z6,z5]),(0,[z0,z1,z252,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z253,z5]),(0,[z187,z1,z2,z77,z3,z6,z5]),(0,[z0,z254,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z255,z5]),(0,[z184,z0,z1,z2,z20,z6,z5])],[(0,[z0,z1,z256,z2,z3,z6,z5]),(0,[z25,z1,z2,z24,z3,z6,z5]),(0,[z0,z1,z30,z2,z20,z6,z5]),(0,[z257,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z20,z3,z258,z5]),(0,[z0,z1,z2,z259,z3,z6,z5]),(0,[z260,z0,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z3,z261,z5])],[(0,[z262,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z263]),(0,[z29,z0,z1,z244,z3,z6,z5]),(0,[z0,z1,z264,z2,z3,z6,z5])]],
   [[(0,[z265,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z266,z5]),(0,[z0,z1,z2,z267,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z268,z5]),(0,[z0,z107,z1,z2,z65,z6,z5])],[(0,[z104,z0,z1,z2,z3,z6,z5]),(0,[z0,z9,z1,z2,z66,z6,z5]),(0,[z0,z1,z2,z3,z39,z5,z103]),(0,[z0,z46,z1,z2,z20,z6,z5]),(0,[z89,z0,z1,z2,z12,z6,z5]),(0,[z63,z0,z1,z2,z3,z43,z5]),(0,[z0,z1,z2,z3,z6,z5,z269]),(0,[z0,z1,z2,z3,z6,z5,z270]),(0,[z0,z1,z2,z3,z6,z5,z271])],[(1,[z0,z1,z2,z3,z33,z5]),(1,[z127,z1,z2,z78,z6,z5]),(0,[z0,z1,z2,z3,z6,z272,z5]),(0,[z0,z1,z2,z3,z273,z6,z5]),(0,[z0,z1,z2,z274,z20,z6,z5]),(0,[z0,z1,z275,z2,z20,z6,z5]),(0,[z21,z0,z1,z2,z3,z125,z5]),(0,[z0,z120,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z276,z6,z5])],[(0,[z145,z187,z0,z1,z2,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z277]),(0,[z0,z1,z2,z3,z6,z278,z5]),(0,[z63,z0,z1,z2,z95,z6,z5]),(0,[z279,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z280,z2,z3,z6,z5])],[(0,[z184,z0,z1,z2,z3,z6,z5]),(0,[z281,z0,z1,z2,z3,z6,z5]),(0,[z21,z21,z0,z1,z2,z3,z5])],[(0,[z8,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z30,z2,z3,z6,z5]),(0,[z0,z1,z2,z20,z16,z6,z5]),(0,[z89,z0,z1,z2,z3,z39,z5]),(0,[z0,z1,z2,z3,z6,z217,z5]),(0,[z0,z1,z2,z3,z282,z6,z5]),(0,[z0,z1,z2,z3,z5,z283,z61]),(0,[z0,z1,z2,z3,z284,z6,z5]),(0,[z285,z0,z1,z2,z3,z6,z5])],[(0,[z45,z0,z1,z2,z12,z6,z5]),(0,[z127,z0,z1,z94,z2,z6,z5]),(0,[z0,z48,z1,z2,z12,z6,z5]),(0,[z0,z286,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z287,z5]),(0,[z0,z1,z2,z16,z3,z39,z5])],[(0,[z0,z288,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z39,z149,z5])]],
   [[(0,[z0,z9,z1,z2,z20,z6,z5]),(0,[z0,z1,z2,z3,z174,z189,z5]),(0,[z0,z1,z2,z3,z289,z6,z5]),(0,[z64,z0,z1,z2,z3,z126,z5]),(1,[z0,z2,z290,z3,z6,z5])],[(0,[z8,z0,z1,z2,z3,z39,z5]),(1,[z0,z1,z2,z291,z6,z5]),(0,[z0,z1,z292,z2,z3,z6,z5]),(0,[z0,z1,z2,z274,z3,z6,z5]),(0,[z64,z0,z1,z2,z12,z6,z5]),(1,[z0,z1,z2,z293,z3,z5]),(0,[z0,z1,z275,z2,z3,z6,z5]),(0,[z21,z0,z1,z294,z2,z3,z5])],[(0,[z295,z0,z1,z2,z3,z6,z5]),(0,[z0,z48,z1,z2,z3,z39,z5])],[(0,[z0,z1,z2,z296,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z297]),(0,[z0,z1,z2,z3,z5,z54,z86]),(0,[z298,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z299,z6,z5]),(0,[z0,z1,z2,z300,z3,z6,z5]),(0,[z0,z1,z2,z301,z3,z5,z164])],[(0,[z0,z1,z2,z3,z6,z302,z5]),(1,[z187,z1,z2,z77,z6,z5]),(0,[z210,z21,z0,z1,z2,z3,z5]),(0,[z303,z0,z1,z2,z3,z6,z5]),(0,[z304,z0,z1,z2,z3,z6,z5]),(0,[z64,z0,z1,z16,z3,z6,z5]),(0,[z0,z1,z2,z305,z3,z6,z5])],[(0,[z0,z306,z1,z2,z3,z6,z5]),(0,[z307,z0,z1,z2,z20,z6,z5]),(0,[z63,z0,z1,z2,z20,z6,z5])],[(0,[z308,z0,z1,z2,z3,z6,z5]),(0,[z0,z225,z1,z2,z3,z6,z5]),(0,[z309,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z12,z6,z5]),(0,[z310,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z86]),(0,[z21,z0,z1,z2,z3,z5,z86]),(0,[z0,z311,z1,z2,z3,z6,z5])],[(0,[z0,z9,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z312]),(1,[z0,z2,z20,z12,z6,z5]),(1,[z0,z48,z2,z3,z125,z5]),(0,[z68,z0,z1,z2,z178,z6,z5]),(0,[z0,z313,z1,z2,z3,z6,z5])]],
   [[(0,[z314,z0,z1,z2,z3,z6,z5]),(0,[z210,z1,z2,z3,z197,z6,z5]),(0,[z0,z1,z2,z20,z6,z5,z228])],[(0,[z0,z1,z2,z3,z315,z6,z5]),(0,[z0,z1,z2,z3,z6,z316,z5]),(0,[z0,z1,z2,z317,z3,z6,z5]),(0,[z0,z1,z2,z318,z3,z6,z5]),(0,[z1,z2,z3,z6,z319,z5,z103]),(0,[z0,z2,z3,z6,z5,z115,z103]),(0,[z0,z1,z2,z320,z3,z6,z5]),(0,[z321,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z322,z3,z6,z5]),(0,[z323,z0,z1,z2,z3,z6,z5])],[(1,[z0,z1,z2,z3,z241,z5]),(0,[z0,z1,z324,z2,z3,z6,z5]),(0,[z0,z1,z2,z20,z197,z6,z5]),(0,[z68,z0,z105,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z16,z3,z5]),(0,[z0,z1,z2,z3,z6,z261,z5]),(0,[z325,z0,z1,z2,z3,z39,z5])],[(0,[z32,z0,z52,z2,z3,z6,z5]),(0,[z0,z326,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z3,z117,z5]),(0,[z21,z116,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z327,z3,z6,z5]),(0,[z0,z1,z2,z3,z328,z6,z5]),(0,[z329,z0,z1,z2,z3,z6,z5])],[(0,[z0,z1,z2,z3,z6,z5,z330]),(0,[z0,z331,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z3,z123,z5]),(0,[z307,z0,z1,z2,z3,z6,z5]),(0,[z21,z0,z120,z1,z2,z3,z5]),(0,[z63,z0,z1,z2,z3,z6,z5]),(0,[z182,z0,z1,z2,z3,z6,z5]),(0,[z0,z332,z1,z2,z3,z6,z5])],[(0,[z333,z0,z1,z2,z3,z6,z5]),(0,[z90,z1,z2,z24,z3,z6,z5]),(0,[z0,z1,z246,z2,z3,z6,z5]),(0,[z0,z2,z334,z3,z12,z6,z5]),(0,[z0,z98,z105,z2,z3,z6,z5]),(0,[z0,z1,z335,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z336]),(0,[z337,z0,z2,z74,z3,z6,z5])],[(0,[z0,z1,z2,z3,z6,z33,z5]),(0,[z338,z0,z1,z2,z3,z6,z5]),(0,[z339,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z74,z12,z6,z5]),(0,[z63,z0,z135,z2,z3,z6,z5])],[(0,[z0,z1,z2,z3,z6,z5,z340]),(0,[z0,z1,z2,z95,z12,z6,z5]),(0,[z341,z0,z1,z2,z3,z6,z5])]],
   [[(0,[z0,z1,z2,z334,z12,z6,z5]),(0,[z342,z0,z1,z2,z3,z6,z5]),(0,[z184,z0,z1,z2,z206,z6,z5]),(0,[z184,z0,z1,z2,z3,z125,z5]),(0,[z0,z1,z2,z74,z6,z73,z5])],[(1,[z32,z52,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z343])],[(0,[z0,z1,z2,z291,z3,z6,z5]),(0,[z0,z1,z2,z3,z344,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z236]),(0,[z345,z0,z1,z2,z3,z6,z5]),(1,[z116,z0,z334,z3,z6,z5]),(0,[z0,z1,z2,z346,z3,z6,z5]),(1,[z0,z1,z2,z72,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z347]),(0,[z0,z1,z2,z74,z3,z39,z5])],[(0,[z0,z1,z2,z3,z348,z6,z5]),(0,[z0,z1,z2,z12,z12,z6,z5]),(0,[z0,z1,z2,z12,z6,z5,z86]),(0,[z0,z1,z23,z3,z6,z349,z5])],[(0,[z0,z350,z1,z2,z3,z6,z5]),(0,[z351,z0,z1,z2,z3,z6,z5]),(0,[z352,z0,z1,z2,z3,z6,z5]),(0,[z0,z353,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z334,z3,z39,z5]),(1,[z68,z0,z2,z3,z6,z86]),(0,[z0,z1,z2,z354,z3,z6,z5])],[(0,[z0,z1,z2,z3,z6,z5,z355]),(0,[z0,z356,z1,z2,z3,z6,z5]),(0,[z0,z357,z1,z2,z12,z6,z5]),(0,[z63,z0,z1,z94,z3,z6,z5]),(0,[z0,z1,z94,z2,z6,z73,z5]),(0,[z0,z1,z2,z15,z3,z126,z5])],[(0,[z32,z0,z1,z2,z12,z6,z5]),(0,[z45,z0,z1,z30,z3,z6,z5]),(0,[z218,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z358,z2,z3,z6,z5]),(0,[z184,z0,z2,z3,z12,z6,z5]),(0,[z0,z1,z2,z15,z12,z6,z5]),(1,[z0,z1,z2,z293,z20,z5])],[(0,[z0,z1,z2,z359,z3,z6,z5]),(0,[z0,z1,z94,z2,z3,z39,z5]),(0,[z21,z0,z1,z2,z3,z6,z39])]],
   [[(0,[z0,z0,z1,z2,z3,z6,z5]),(0,[z187,z0,z1,z2,z77,z6,z5]),(0,[z0,z1,z2,z360,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z361,z5])],[(0,[z0,z1,z362,z2,z3,z6,z5]),(1,[z21,z0,z1,z2,z3,z39])],[(0,[z32,z0,z1,z2,z3,z39,z5]),(0,[z0,z363,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z364]),(0,[z365,z0,z1,z2,z3,z6,z5]),(0,[z366,z0,z1,z2,z3,z6,z5]),(0,[z0,z46,z2,z3,z12,z6,z5]),(0,[z0,z2,z74,z290,z3,z6,z5])],[(0,[z0,z1,z2,z3,z6,z367,z5]),(0,[z0,z2,z3,z6,z149,z5,z86]),(0,[z368,z0,z1,z2,z3,z6,z5])],[(0,[z0,z1,z2,z3,z6,z5,z369]),(0,[z345,z0,z1,z2,z6,z5,z103])],[(0,[z116,z0,z1,z2,z370,z6,z5]),(0,[z0,z1,z2,z371,z3,z6,z5]),(0,[z0,z1,z372,z2,z3,z6,z5])],[(0,[z373,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z374,z3,z6,z5])],[(1,[z0,z9,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z375]),(0,[z0,z1,z2,z376,z3,z6,z5]),(0,[z0,z377,z1,z2,z3,z6,z5]),(0,[z0,z1,z23,z2,z3,z6,z5])]],
   [[(0,[z0,z1,z2,z3,z378,z6,z5]),(0,[z29,z0,z1,z2,z3,z6,z319]),(0,[z0,z1,z2,z3,z6,z123,z5]),(0,[z379,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z219,z3,z6,z5]),(0,[z0,z1,z2,z3,z39,z5,z271])],[(0,[z0,z9,z2,z3,z12,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z380]),(0,[z0,z1,z2,z15,z3,z174,z5]),(0,[z0,z1,z2,z381,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z382,z5]),(0,[z0,z1,z2,z20,z12,z6,z5]),(0,[z0,z1,z383,z2,z12,z6,z5]),(0,[z0,z1,z2,z20,z6,z5,z86]),(1,[z0,z1,z2,z20,z258,z5]),(0,[z0,z1,z2,z384,z20,z6,z5])],[(0,[z32,z1,z52,z2,z3,z6,z5]),(1,[z0,z1,z2,z6,z361,z5]),(1,[z0,z1,z2,z6,z5,z102]),(0,[z385,z0,z1,z2,z3,z6,z5]),(1,[z34,z0,z2,z20,z6,z5]),(0,[z386,z0,z1,z2,z3,z6,z5]),(0,[z0,z120,z1,z2,z276,z6,z5])],[(0,[z153,z0,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z3,z387,z5]),(0,[z388,z0,z1,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z3,z12,z5]),(0,[z0,z1,z2,z3,z6,z126,z5]),(0,[z21,z0,z1,z2,z3,z126,z5]),(0,[z0,z1,z2,z3,z6,z389,z5]),(0,[z0,z390,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z391,z6,z5]),(0,[z392,z0,z1,z2,z3,z39,z5])],[(0,[z393,z0,z1,z2,z3,z6,z5]),(0,[z34,z0,z2,z334,z3,z6,z5]),(0,[z0,z1,z394,z2,z3,z6,z5]),(1,[z0,z1,z2,z3,z395,z5]),(1,[z0,z230,z1,z2,z6,z5]),(1,[z0,z1,z2,z146,z6,z5])],[(0,[z8,z0,z2,z3,z6,z149,z5]),(0,[z0,z1,z2,z3,z396,z6,z5]),(0,[z0,z1,z2,z20,z3,z39,z5]),(0,[z397,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z275,z2,z16,z3,z5]),(0,[z21,z0,z1,z2,z398,z3,z5])],[(0,[z0,z1,z52,z2,z12,z6,z5]),(0,[z399,z0,z1,z2,z3,z6,z5]),(0,[z400,z0,z1,z2,z3,z6,z5]),(0,[z210,z153,z1,z2,z3,z6,z5]),(0,[z21,z0,z1,z275,z2,z3,z5]),(0,[z0,z401,z1,z2,z3,z6,z5]),(1,[z89,z0,z1,z3,z6,z164]),(0,[z0,z1,z2,z3,z402,z39,z5])],[(0,[z0,z1,z2,z3,z403,z6,z5]),(0,[z0,z1,z23,z2,z3,z6,z164]),(0,[z0,z404,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z405,z5]),(0,[z0,z1,z2,z3,z6,z5,z406])]],
   [[(0,[z1,z30,z2,z24,z3,z6,z5]),(0,[z0,z1,z2,z407,z3,z6,z5]),(1,[z0,z1,z2,z3,z258,z5]),(0,[z0,z1,z2,z65,z3,z73,z5]),(0,[z408,z21,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z409,z12,z6,z5]),(0,[z0,z1,z2,z3,z6,z410,z5]),(0,[z0,z411,z1,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z15,z3,z5])],[(0,[z0,z1,z52,z2,z3,z39,z5]),(0,[z0,z1,z412,z2,z3,z6,z5]),(0,[z34,z0,z2,z3,z125,z6,z5]),(0,[z0,z1,z23,z2,z3,z6,z349]),(0,[z0,z1,z2,z413,z74,z3,z5])],[(0,[z0,z1,z244,z2,z3,z6,z5]),(1,[z0,z1,z2,z178,z6,z5])],[(0,[z187,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z6,z414,z5]),(0,[z0,z1,z2,z3,z6,z349,z5]),(1,[z415,z0,z1,z2,z6,z5]),(0,[z21,z0,z1,z2,z3,z349,z5]),(0,[z0,z1,z2,z74,z6,z234,z5])],[(0,[z0,z1,z2,z3,z6,z416,z5]),(0,[z417,z0,z1,z2,z3,z6,z5]),(1,[z184,z0,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z418,z6,z5]),(0,[z0,z1,z2,z3,z39,z5,z86]),(0,[z0,z1,z2,z419,z3,z6,z5])],[(0,[z187,z0,z1,z2,z6,z73,z5])],[(0,[z0,z1,z2,z3,z6,z5,z420]),(0,[z0,z1,z2,z3,z6,z319,z5]),(0,[z0,z1,z2,z3,z6,z5,z421]),(0,[z21,z0,z1,z2,z3,z319,z5]),(0,[z68,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z275,z3,z6,z126,z5]),(0,[z179,z0,z1,z2,z3,z6,z5]),(0,[z422,z0,z1,z2,z3,z6,z5])]],
   [[(0,[z90,z0,z1,z24,z3,z6,z5]),(0,[z187,z0,z1,z2,z3,z39,z5]),(0,[z0,z1,z2,z12,z6,z126,z5]),(0,[z0,z1,z2,z3,z6,z5,z423])],[(0,[z21,z0,z9,z1,z2,z3,z5]),(0,[z0,z1,z30,z3,z6,z5,z164]),(0,[z0,z1,z424,z2,z3,z6,z5]),(0,[z34,z0,z46,z2,z3,z6,z5]),(0,[z0,z425,z1,z2,z3,z6,z5]),(0,[z0,z1,z94,z2,z6,z234,z5]),(0,[z0,z1,z2,z426,z3,z6,z5]),(1,[z427,z0,z2,z3,z6,z5]),(0,[z21,z0,z1,z280,z2,z3,z5])],[(0,[z0,z1,z2,z3,z197,z6,z5]),(0,[z116,z0,z1,z334,z3,z6,z5]),(0,[z0,z98,z1,z2,z12,z6,z5]),(0,[z428,z0,z1,z2,z3,z6,z5]),(0,[z21,z279,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z6,z429,z5]),(0,[z25,z0,z1,z2,z20,z6,z5]),(0,[z0,z1,z430,z2,z3,z6,z5]),(0,[z431,z0,z1,z2,z20,z6,z5]),(0,[z68,z0,z1,z2,z3,z39,z5]),(0,[z0,z1,z2,z3,z432,z6,z5]),(0,[z63,z0,z1,z2,z6,z13,z5]),(0,[z21,z0,z1,z2,z3,z6,z151]),(0,[z0,z433,z1,z2,z3,z6,z5])],[(0,[z0,z92,z1,z2,z197,z6,z5]),(0,[z145,z63,z0,z1,z2,z6,z5]),(0,[z0,z1,z434,z2,z3,z6,z5]),(0,[z0,z1,z2,z435,z3,z6,z5])],[(0,[z8,z0,z52,z2,z3,z6,z5]),(0,[z436,z0,z1,z2,z3,z6,z5]),(0,[z145,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z437,z3,z6,z5]),(0,[z0,z1,z2,z3,z217,z5,z164]),(0,[z438,z0,z1,z2,z3,z6,z5]),(0,[z0,z439,z1,z2,z3,z39,z5])],[(0,[z440,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z441,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z442,z6,z5]),(0,[z0,z1,z2,z3,z6,z443,z5]),(0,[z0,z1,z2,z444,z3,z6,z5]),(0,[z0,z1,z2,z16,z3,z6,z5]),(0,[z0,z240,z1,z2,z3,z6,z5])],[(0,[z45,z1,z2,z3,z6,z5,z103]),(0,[z0,z1,z30,z23,z3,z6,z5]),(0,[z104,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z294,z2,z3,z6,z5])]],
   [[(0,[z0,z1,z2,z3,z6,z445,z5]),(0,[z0,z1,z2,z3,z6,z446,z5]),(0,[z0,z1,z2,z3,z6,z395,z5]),(1,[z179,z1,z2,z3,z6,z5]),(0,[z386,z21,z0,z1,z2,z3,z5]),(0,[z21,z0,z1,z2,z146,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z447])],[(0,[z0,z1,z2,z3,z6,z448,z5]),(0,[z449,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z12,z6,z349,z5]),(0,[z145,z0,z1,z2,z3,z39,z5])],[(0,[z0,z1,z2,z450,z3,z6,z5]),(0,[z153,z1,z2,z3,z6,z174,z5]),(0,[z25,z0,z1,z2,z3,z6,z5]),(0,[z431,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z451,z2,z3,z6,z5]),(0,[z0,z1,z452,z2,z3,z6,z5])],[(0,[z116,z0,z2,z334,z3,z6,z5]),(0,[z0,z453,z1,z2,z3,z6,z5]),(0,[z145,z0,z1,z2,z3,z6,z61]),(1,[z337,z0,z2,z3,z6,z5])],[(0,[z0,z1,z2,z12,z6,z319,z5]),(0,[z0,z1,z2,z3,z6,z258,z5]),(1,[z0,z1,z275,z3,z126,z5])],[(1,[z0,z1,z2,z3,z204,z5]),(1,[z0,z120,z2,z3,z6,z149]),(0,[z0,z1,z2,z413,z3,z6,z5])],[(0,[z32,z0,z2,z3,z6,z149,z5]),(0,[z0,z1,z2,z3,z454,z6,z5]),(0,[z0,z1,z2,z20,z6,z126,z5]),(0,[z0,z1,z275,z2,z3,z126,z5])],[(0,[z0,z1,z2,z12,z197,z6,z5]),(0,[z0,z1,z2,z3,z6,z455,z5]),(0,[z21,z184,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z6,z456,z5]),(0,[z0,z1,z2,z3,z6,z457,z5]),(0,[z19,z0,z1,z2,z3,z39,z5])]],
   [[(1,[z210,z1,z2,z3,z197,z5]),(0,[z116,z0,z1,z105,z3,z6,z5]),(0,[z0,z1,z458,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z459,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z460])],[(0,[z68,z32,z0,z2,z3,z6,z5]),(0,[z0,z461,z1,z2,z3,z6,z5]),(0,[z0,z1,z105,z2,z20,z6,z5]),(0,[z0,z1,z2,z20,z231,z6,z5]),(1,[z0,z1,z2,z6,z5,z249]),(0,[z0,z1,z2,z74,z3,z6,z234])],[(1,[z211,z0,z1,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z462])],[(0,[z0,z463,z1,z2,z3,z6,z5]),(0,[z187,z0,z1,z94,z2,z6,z5]),(0,[z0,z46,z1,z2,z3,z6,z5]),(0,[z0,z1,z464,z2,z3,z6,z5])],[(0,[z0,z1,z2,z3,z465,z6,z5]),(0,[z0,z1,z2,z65,z12,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z466])],[(0,[z45,z0,z1,z2,z3,z39,z5]),(0,[z29,z0,z1,z2,z3,z6,z103]),(0,[z0,z1,z2,z3,z6,z467,z5]),(1,[z0,z2,z12,z125,z6,z5]),(0,[z34,z0,z1,z2,z12,z6,z5]),(0,[z468,z0,z1,z2,z3,z6,z5]),(0,[z21,z0,z1,z94,z2,z3,z5]),(0,[z0,z1,z2,z15,z65,z3,z5])],[(0,[z0,z1,z2,z3,z197,z125,z5]),(0,[z0,z1,z2,z81,z3,z6,z5]),(0,[z0,z1,z469,z2,z3,z6,z5]),(0,[z106,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z65,z6,z73,z5])],[(0,[z45,z25,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z470,z3,z6,z5]),(0,[z0,z1,z2,z3,z387,z6,z5]),(0,[z0,z1,z2,z20,z6,z349,z5]),(0,[z0,z471,z1,z2,z3,z6,z5]),(0,[z0,z150,z1,z2,z3,z6,z5])]],
   [[(0,[z21,z0,z1,z52,z2,z3,z5]),(0,[z8,z0,z9,z2,z3,z6,z5]),(0,[z127,z0,z1,z2,z6,z234,z5]),(0,[z0,z1,z105,z2,z3,z6,z5]),(0,[z0,z1,z94,z2,z20,z6,z5]),(0,[z0,z1,z2,z3,z6,z472,z5]),(0,[z64,z0,z1,z2,z3,z39,z5]),(0,[z0,z1,z2,z65,z3,z39,z5]),(1,[z0,z107,z1,z2,z15,z5])],[(0,[z0,z1,z2,z197,z6,z361,z5]),(0,[z0,z1,z2,z3,z6,z473,z5]),(0,[z34,z0,z1,z2,z3,z39,z5])],[(0,[z0,z1,z2,z3,z6,z474,z5]),(0,[z21,z8,z0,z1,z2,z3,z5]),(0,[z90,z0,z1,z2,z20,z6,z5]),(0,[z187,z0,z1,z2,z6,z234,z5]),(0,[z0,z1,z2,z475,z3,z6,z5]),(0,[z0,z1,z2,z20,z6,z319,z5]),(0,[z0,z1,z2,z476,z3,z6,z5]),(0,[z0,z1,z2,z16,z3,z125,z5]),(0,[z0,z230,z1,z2,z16,z6,z5]),(1,[z145,z0,z1,z2,z6,z61])],[(0,[z0,z98,z1,z334,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z477]),(0,[z0,z107,z1,z2,z20,z6,z5]),(1,[z0,z1,z2,z3,z478,z5]),(0,[z89,z21,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z6,z73,z5]),(0,[z21,z0,z1,z2,z3,z73,z5])],[(0,[z479,z0,z1,z2,z3,z6,z5]),(0,[z0,z480,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z481,z5]),(0,[z0,z120,z1,z2,z3,z395,z5]),(0,[z145,z0,z1,z94,z2,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z482])],[(0,[z127,z0,z1,z2,z3,z10,z5]),(0,[z483,z0,z1,z2,z20,z6,z5]),(0,[z484,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z485]),(0,[z0,z1,z486,z2,z3,z6,z5])],[(0,[z21,z127,z0,z1,z2,z3,z5]),(0,[z29,z1,z2,z3,z6,z5,z103]),(0,[z0,z1,z2,z487,z20,z6,z5])],[(0,[z0,z1,z2,z3,z488,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z489]),(0,[z490,z0,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z3,z491,z5]),(0,[z0,z1,z94,z2,z3,z6,z5]),(0,[z1,z2,z3,z6,z5,z492,z164])]],
   [[(0,[z0,z1,z2,z20,z77,z6,z5]),(0,[z493,z0,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z20,z39,z5]),(0,[z68,z0,z1,z2,z3,z6,z86]),(0,[z0,z1,z2,z494,z3,z6,z5]),(0,[z495,z0,z1,z2,z3,z6,z5]),(0,[z0,z496,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z398,z3,z6,z5])],[(0,[z90,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z204,z5]),(0,[z25,z1,z2,z3,z6,z319,z5]),(0,[z0,z1,z2,z497,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z498,z5]),(0,[z0,z1,z2,z3,z6,z499,z5])],[(0,[z0,z1,z2,z3,z6,z500,z5]),(0,[z0,z1,z2,z3,z125,z6,z5]),(0,[z0,z1,z501,z2,z3,z6,z5]),(1,[z64,z0,z1,z16,z3,z5]),(0,[z0,z1,z2,z3,z502,z6,z5]),(0,[z415,z0,z1,z2,z6,z5,z164]),(0,[z0,z107,z1,z2,z3,z6,z5])],[(0,[z1,z2,z24,z3,z6,z5,z103]),(0,[z63,z187,z0,z1,z2,z6,z5]),(0,[z0,z1,z2,z3,z174,z39,z5]),(1,[z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z39,z349,z5]),(0,[z21,z0,z1,z2,z65,z3,z5])],[(0,[z0,z1,z2,z3,z197,z73,z5]),(0,[z483,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z503,z6,z5]),(0,[z0,z1,z2,z3,z6,z504,z5]),(0,[z505,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z506,z5])],[(0,[z0,z1,z2,z3,z507,z6,z5]),(0,[z0,z1,z2,z487,z3,z6,z5]),(0,[z0,z1,z2,z24,z12,z6,z5]),(0,[z145,z127,z0,z1,z2,z6,z5]),(0,[z508,z0,z1,z2,z3,z6,z5]),(0,[z408,z0,z1,z2,z3,z6,z5])],[(1,[z0,z1,z2,z315,z6,z5]),(0,[z0,z1,z2,z3,z78,z39,z5]),(0,[z0,z1,z2,z3,z39,z319,z5]),(0,[z0,z48,z1,z2,z509,z6,z5]),(0,[z0,z1,z2,z95,z3,z39,z5]),(0,[z0,z1,z2,z3,z6,z5,z510]),(0,[z0,z1,z2,z511,z3,z6,z5])],[(1,[z0,z1,z2,z370,z6,z5]),(0,[z512,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z20,z6,z258,z5]),(0,[z106,z1,z2,z3,z6,z5,z164]),(1,[z428,z0,z2,z3,z6,z5]),(1,[z0,z1,z2,z3,z39,z5]),(0,[z170,z0,z1,z2,z3,z6,z5])]],
   [[(0,[z513,z0,z1,z2,z3,z6,z5]),(0,[z29,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z154,z3,z6,z5]),(0,[z0,z1,z2,z12,z6,z73,z5]),(0,[z514,z0,z1,z2,z3,z6,z5]),(0,[z171,z0,z1,z2,z3,z6,z5])],[(0,[z0,z1,z2,z24,z3,z39,z5]),(0,[z0,z1,z2,z515,z3,z6,z5]),(0,[z0,z98,z1,z105,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z516])],[(1,[z29,z1,z2,z3,z6,z103]),(0,[z0,z1,z2,z20,z6,z455,z5]),(0,[z517,z0,z1,z2,z3,z6,z5]),(0,[z0,z518,z1,z2,z3,z6,z5]),(1,[z0,z1,z23,z3,z6,z349]),(0,[z0,z107,z161,z2,z3,z6,z5])],[(0,[z0,z1,z2,z3,z6,z519,z5]),(0,[z0,z1,z2,z3,z6,z189,z5]),(0,[z21,z0,z1,z2,z3,z189,z5]),(0,[z392,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z15,z6,z73,z5])],[(0,[z520,z0,z1,z2,z3,z6,z5]),(0,[z45,z0,z1,z24,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z521,z5]),(1,[z0,z1,z58,z3,z6,z5]),(0,[z29,z0,z1,z2,z3,z39,z5]),(0,[z116,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z6,z522,z5]),(0,[z523,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z234,z5,z61]),(0,[z0,z1,z524,z2,z3,z6,z5])],[(0,[z525,z0,z1,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z77,z3,z5]),(0,[z0,z1,z23,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z478,z6,z5]),(0,[z0,z1,z2,z15,z3,z39,z5]),(0,[z0,z1,z2,z290,z3,z6,z5]),(0,[z526,z21,z0,z1,z2,z3,z5])],[(0,[z29,z25,z1,z2,z3,z6,z5]),(1,[z21,z0,z1,z2,z12,z5]),(0,[z0,z1,z2,z3,z509,z6,z5]),(0,[z0,z1,z2,z3,z6,z527,z5]),(0,[z0,z1,z2,z528,z3,z6,z5]),(0,[z529,z0,z1,z2,z3,z6,z5])],[(0,[z127,z0,z1,z2,z20,z6,z5]),(1,[z345,z0,z1,z2,z6,z5]),(1,[z0,z530,z1,z2,z3,z5]),(0,[z0,z1,z2,z12,z125,z6,z5]),(0,[z183,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z189,z39,z5]),(0,[z0,z1,z2,z3,z491,z6,z5])]],
   [[(0,[z116,z0,z1,z2,z3,z39,z5]),(0,[z0,z2,z3,z12,z125,z6,z5]),(0,[z184,z0,z48,z2,z3,z6,z5]),(0,[z531,z0,z1,z2,z3,z6,z5])],[(0,[z32,z0,z9,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z532,z5]),(0,[z0,z1,z533,z2,z3,z6,z5]),(0,[z153,z0,z1,z2,z12,z6,z5]),(0,[z29,z0,z1,z58,z3,z6,z5]),(0,[z0,z1,z534,z2,z3,z6,z5]),(0,[z535,z0,z1,z2,z20,z6,z5]),(0,[z184,z0,z1,z2,z3,z73,z5]),(0,[z0,z1,z536,z2,z3,z6,z5]),(1,[z1,z2,z3,z6,z5,z492])],[(0,[z45,z1,z30,z2,z3,z6,z5]),(0,[z0,z1,z2,z77,z3,z6,z5]),(0,[z21,z0,z1,z2,z334,z3,z5]),(0,[z0,z1,z2,z3,z537,z6,z5]),(0,[z0,z1,z2,z12,z507,z6,z5]),(0,[z0,z48,z1,z2,z22,z6,z5]),(0,[z0,z1,z2,z3,z538,z6,z5]),(0,[z0,z1,z172,z2,z3,z39,z5])],[(1,[z0,z98,z2,z12,z6,z5]),(0,[z0,z1,z2,z121,z3,z6,z5])],[(0,[z0,z1,z2,z3,z6,z539,z5]),(0,[z0,z1,z2,z3,z6,z5,z5]),(0,[z0,z1,z2,z3,z6,z540,z5]),(0,[z34,z68,z0,z2,z3,z6,z5]),(1,[z184,z0,z2,z3,z189,z5]),(0,[z0,z1,z2,z3,z541,z6,z5]),(1,[z0,z1,z2,z3,z542,z5]),(0,[z21,z0,z1,z2,z3,z5,z5])],[(0,[z0,z1,z543,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z544]),(0,[z0,z1,z545,z2,z3,z6,z5]),(0,[z0,z1,z2,z194,z12,z6,z5]),(0,[z0,z1,z2,z3,z546,z6,z5]),(0,[z0,z1,z2,z3,z6,z547,z5])],[(0,[z21,z0,z1,z2,z24,z3,z5]),(0,[z127,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z20,z6,z73,z5]),(0,[z548,z0,z1,z2,z3,z6,z5])],[(0,[z549,z0,z1,z2,z3,z6,z5]),(0,[z90,z21,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z550,z3,z6,z5]),(0,[z21,z153,z0,z1,z2,z3,z5]),(0,[z67,z0,z2,z3,z6,z5,z103]),(0,[z21,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z551,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z234,z5]),(0,[z21,z0,z1,z2,z3,z234,z5])]],
   [[(0,[z535,z0,z1,z2,z3,z6,z5]),(0,[z552,z0,z1,z2,z3,z6,z5]),(0,[z90,z1,z2,z3,z6,z319,z5]),(0,[z0,z1,z2,z3,z6,z553,z5]),(0,[z0,z98,z1,z2,z267,z6,z5]),(0,[z0,z1,z2,z12,z6,z189,z5]),(0,[z145,z0,z1,z2,z3,z6,z234]),(0,[z0,z1,z2,z3,z472,z39,z5])],[(0,[z554,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z555]),(0,[z556,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z557,z5]),(1,[z0,z1,z2,z3,z5,z283]),(0,[z0,z1,z2,z3,z231,z6,z5])],[(0,[z0,z1,z2,z3,z6,z5,z558]),(0,[z559,z0,z1,z2,z3,z6,z5]),(1,[z0,z2,z3,z6,z5,z84]),(0,[z0,z1,z560,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z561,z5])],[(0,[z8,z9,z1,z2,z3,z6,z5]),(0,[z0,z562,z1,z2,z3,z6,z5]),(0,[z0,z530,z1,z2,z3,z5,z103]),(0,[z0,z105,z2,z334,z3,z6,z5]),(0,[z563,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z384,z3,z6,z5]),(0,[z184,z0,z2,z3,z6,z189,z5]),(0,[z0,z1,z3,z6,z349,z5,z164]),(0,[z415,z0,z1,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z3,z39,z5]),(0,[z0,z1,z2,z3,z6,z39,z5])],[(0,[z153,z0,z1,z2,z3,z174,z5]),(0,[z0,z1,z2,z3,z11,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z164]),(0,[z21,z0,z1,z2,z3,z5,z164]),(0,[z337,z0,z1,z2,z3,z6,z5])],[(0,[z564,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z1,z2,z12,z6,z5]),(0,[z34,z0,z2,z3,z6,z149,z5]),(0,[z0,z1,z2,z20,z125,z6,z5]),(0,[z0,z1,z2,z3,z6,z402,z5])],[(0,[z0,z1,z2,z565,z3,z6,z5]),(0,[z0,z566,z1,z2,z3,z6,z5]),(0,[z0,z1,z23,z2,z3,z542,z5]),(0,[z21,z0,z1,z2,z3,z5,z151]),(0,[z0,z1,z2,z3,z6,z5,z151])],[(0,[z127,z0,z1,z2,z78,z6,z5]),(0,[z210,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z6,z567,z5]),(0,[z0,z1,z2,z293,z20,z3,z5]),(0,[z568,z0,z1,z2,z3,z6,z5])]],
   [[(0,[z0,z1,z2,z569,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z570]),(0,[z0,z1,z2,z370,z3,z6,z5]),(0,[z0,z1,z2,z3,z571,z6,z5])],[(0,[z89,z0,z1,z2,z20,z6,z5]),(0,[z184,z0,z1,z2,z3,z189,z5]),(0,[z0,z1,z2,z572,z3,z6,z5]),(0,[z0,z1,z2,z144,z3,z6,z5])],[(0,[z0,z1,z2,z3,z6,z174,z5]),(0,[z21,z0,z1,z2,z3,z174,z5]),(0,[z573,z0,z1,z2,z3,z6,z5]),(0,[z574,z0,z1,z2,z3,z6,z5]),(0,[z68,z0,z1,z2,z3,z6,z149]),(0,[z427,z0,z107,z2,z3,z6,z5])],[(0,[z32,z0,z1,z2,z3,z575,z5]),(0,[z210,z0,z1,z2,z3,z39,z5]),(0,[z0,z576,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z137,z3,z5,z61]),(0,[z0,z1,z2,z3,z231,z6,z151])],[(0,[z0,z1,z2,z12,z6,z234,z5]),(0,[z0,z1,z2,z577,z3,z6,z5]),(0,[z0,z107,z1,z2,z3,z73,z5])],[(0,[z8,z0,z1,z2,z20,z6,z5]),(0,[z0,z1,z578,z2,z3,z6,z5]),(0,[z21,z0,z98,z1,z2,z3,z5]),(0,[z0,z107,z1,z2,z6,z5,z61])],[(0,[z45,z0,z1,z2,z20,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z579]),(0,[z0,z1,z2,z12,z231,z6,z5]),(0,[z0,z1,z2,z20,z6,z189,z5]),(0,[z0,z48,z1,z2,z20,z6,z5]),(0,[z0,z1,z94,z2,z6,z13,z5]),(0,[z0,z1,z2,z3,z6,z580,z5]),(0,[z0,z1,z2,z16,z72,z6,z5]),(0,[z21,z0,z1,z23,z2,z3,z5])],[(0,[z0,z120,z1,z2,z3,z491,z5]),(0,[z0,z1,z2,z245,z3,z39,z5])]],
   [[(0,[z0,z1,z2,z66,z3,z6,z5]),(0,[z0,z581,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z12,z6,z39,z5]),(0,[z34,z0,z2,z20,z3,z6,z5]),(0,[z89,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z542,z5]),(0,[z0,z1,z2,z3,z6,z5,z582]),(0,[z0,z107,z1,z2,z74,z6,z5]),(0,[z0,z1,z2,z3,z234,z39,z5]),(0,[z21,z0,z1,z2,z219,z6,z5])],[(0,[z0,z98,z1,z2,z3,z39,z5]),(0,[z0,z1,z2,z12,z6,z5,z164]),(0,[z64,z0,z1,z2,z20,z6,z5]),(0,[z0,z250,z1,z2,z3,z6,z5])],[(0,[z0,z1,z583,z2,z3,z6,z5]),(0,[z0,z1,z2,z584,z3,z6,z5]),(0,[z210,z0,z1,z2,z3,z174,z5]),(0,[z585,z0,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z418,z6,z5]),(0,[z586,z0,z1,z2,z3,z6,z5]),(0,[z0,z587,z1,z2,z3,z6,z5]),(1,[z0,z588,z2,z3,z6,z5]),(0,[z0,z1,z589,z2,z3,z6,z5])],[(0,[z0,z1,z2,z3,z590,z6,z5]),(0,[z0,z1,z2,z591,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z592,z5]),(0,[z0,z593,z1,z2,z3,z6,z5]),(0,[z0,z120,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z12,z6,z5,z151]),(0,[z0,z120,z1,z2,z3,z6,z149])],[(0,[z8,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z594,z3,z6,z5])],[(0,[z34,z0,z52,z2,z3,z6,z5]),(0,[z0,z1,z595,z2,z3,z6,z5]),(0,[z596,z0,z1,z2,z3,z6,z5]),(0,[z184,z0,z1,z2,z12,z6,z5]),(0,[z0,z48,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z301,z3,z6,z5]),(0,[z0,z1,z2,z597,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z283])],[(0,[z0,z1,z30,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z598,z6,z5]),(0,[z0,z1,z2,z3,z6,z599,z5]),(0,[z104,z0,z1,z2,z3,z39,z5])],[(0,[z0,z1,z2,z12,z6,z174,z5]),(0,[z0,z530,z1,z2,z3,z6,z5]),(0,[z116,z0,z1,z2,z11,z6,z5]),(0,[z0,z120,z1,z2,z3,z39,z5])]],
   [[(0,[z0,z52,z2,z3,z12,z6,z5]),(0,[z0,z1,z2,z600,z3,z6,z5]),(0,[z89,z0,z1,z2,z3,z6,z164]),(0,[z0,z1,z2,z3,z39,z5,z516])],[(0,[z601,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z602,z2,z3,z6,z5]),(0,[z127,z0,z225,z2,z3,z6,z5]),(0,[z211,z0,z1,z3,z6,z5,z103]),(0,[z0,z46,z1,z2,z12,z6,z5]),(0,[z184,z0,z1,z2,z3,z39,z5]),(0,[z0,z1,z94,z2,z95,z6,z5])],[(0,[z0,z1,z2,z3,z108,z6,z5]),(0,[z0,z1,z30,z2,z3,z39,z5]),(0,[z0,z1,z2,z3,z6,z603,z5]),(0,[z0,z1,z275,z2,z12,z6,z5]),(0,[z0,z1,z2,z20,z6,z234,z5]),(0,[z184,z0,z1,z2,z15,z3,z5]),(0,[z21,z0,z1,z2,z219,z3,z5])],[(0,[z91,z0,z1,z2,z24,z6,z5]),(0,[z1,z30,z2,z3,z6,z319,z5]),(0,[z604,z0,z1,z2,z3,z6,z5]),(0,[z25,z0,z1,z2,z3,z6,z319]),(0,[z605,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z606,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z607]),(0,[z89,z0,z1,z2,z3,z6,z349]),(1,[z0,z1,z2,z413,z3,z5])],[(0,[z0,z1,z2,z608,z3,z6,z5]),(0,[z0,z1,z609,z2,z3,z6,z5]),(0,[z116,z0,z2,z3,z6,z149,z5]),(0,[z0,z1,z2,z3,z610,z6,z5])],[(0,[z0,z1,z2,z3,z3,z6,z5]),(0,[z21,z0,z1,z2,z3,z78,z5]),(0,[z611,z0,z1,z2,z3,z6,z5]),(0,[z303,z0,z1,z2,z12,z6,z5]),(0,[z304,z0,z1,z2,z12,z6,z5]),(0,[z325,z0,z1,z2,z3,z6,z5]),(0,[z63,z0,z1,z2,z3,z478,z5]),(0,[z0,z612,z1,z2,z3,z6,z5])],[(0,[z0,z1,z105,z2,z12,z6,z5]),(0,[z0,z1,z2,z20,z6,z39,z5]),(0,[z21,z0,z48,z1,z2,z3,z5]),(0,[z63,z0,z107,z1,z2,z6,z5]),(0,[z0,z613,z1,z2,z3,z6,z5]),(0,[z0,z1,z275,z2,z3,z39,z5])],[(0,[z614,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z615,z5]),(0,[z127,z0,z246,z2,z3,z6,z5]),(0,[z0,z1,z2,z20,z6,z5,z164])]],
   [[(0,[z0,z9,z1,z2,z12,z6,z5]),(0,[z90,z0,z1,z3,z6,z349,z5]),(0,[z0,z1,z2,z291,z24,z6,z5]),(0,[z616,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z334,z20,z6,z5]),(1,[z0,z2,z12,z6,z149,z5]),(0,[z0,z1,z16,z3,z6,z126,z5]),(0,[z617,z0,z1,z2,z3,z6,z5]),(0,[z618,z0,z1,z2,z3,z6,z5])],[(0,[z0,z1,z619,z2,z3,z6,z5]),(0,[z0,z620,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z267,z6,z5]),(0,[z0,z1,z621,z2,z20,z6,z5]),(0,[z0,z1,z2,z20,z6,z5,z151]),(0,[z0,z1,z2,z20,z65,z6,z5])],[(0,[z0,z1,z2,z3,z6,z622,z5]),(0,[z0,z1,z2,z3,z6,z5,z623]),(0,[z624,z0,z1,z2,z3,z6,z5]),(1,[z0,z98,z105,z3,z6,z5]),(0,[z0,z1,z2,z625,z3,z6,z5]),(1,[z0,z1,z2,z301,z3,z5]),(1,[z0,z1,z2,z144,z3,z5]),(0,[z526,z0,z1,z2,z3,z6,z5])],[(0,[z0,z9,z1,z2,z315,z6,z5]),(0,[z626,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z627,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z628,z5]),(0,[z25,z0,z1,z2,z3,z387,z5]),(0,[z0,z1,z2,z3,z12,z39,z5]),(0,[z629,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z39,z5,z5])],[(0,[z0,z9,z1,z2,z3,z39,z5]),(0,[z0,z1,z2,z3,z6,z630,z5]),(0,[z0,z1,z2,z3,z6,z631,z5]),(0,[z0,z1,z632,z2,z3,z6,z5]),(0,[z633,z0,z1,z2,z3,z6,z5])],[(0,[z0,z1,z2,z20,z6,z174,z5]),(0,[z0,z1,z2,z3,z634,z6,z5]),(0,[z0,z1,z635,z2,z3,z6,z5]),(0,[z63,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z636,z2,z3,z6,z5]),(0,[z0,z1,z2,z74,z3,z6,z5])],[(0,[z32,z0,z1,z2,z20,z6,z5]),(0,[z0,z98,z1,z2,z537,z6,z5]),(0,[z333,z0,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z15,z20,z6,z5]),(0,[z0,z1,z2,z637,z3,z6,z5]),(0,[z0,z1,z2,z95,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z638])],[(0,[z0,z1,z2,z3,z639,z6,z5]),(0,[z0,z1,z2,z334,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z640]),(0,[z0,z1,z2,z3,z6,z641,z5]),(0,[z0,z1,z2,z20,z95,z6,z5]),(0,[z0,z642,z1,z2,z3,z6,z5])]],
   [[(0,[z34,z0,z9,z2,z3,z6,z5]),(0,[z0,z1,z621,z2,z3,z6,z5]),(0,[z643,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z644,z3,z6,z5]),(0,[z586,z21,z0,z1,z2,z3,z5])],[(0,[z0,z48,z1,z2,z3,z125,z5]),(0,[z63,z0,z1,z2,z3,z39,z5]),(0,[z0,z1,z2,z3,z645,z6,z5])],[(0,[z32,z0,z1,z2,z108,z6,z5]),(0,[z21,z0,z1,z30,z2,z3,z5]),(0,[z0,z1,z2,z3,z6,z5,z646]),(0,[z0,z1,z2,z3,z39,z39,z5])],[(0,[z0,z1,z2,z3,z647,z6,z5]),(0,[z0,z1,z2,z346,z12,z6,z5]),(0,[z0,z1,z2,z3,z39,z5,z164])],[(0,[z0,z357,z1,z2,z3,z6,z5]),(0,[z0,z1,z588,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z648,z6,z5])],[(0,[z32,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z15,z3,z6,z5]),(0,[z0,z107,z1,z2,z15,z3,z5])],[(0,[z649,z0,z1,z2,z3,z6,z5]),(1,[z153,z1,z2,z3,z174,z5]),(0,[z650,z0,z1,z2,z3,z6,z5]),(0,[z64,z21,z0,z1,z2,z3,z5]),(0,[z89,z240,z1,z2,z3,z6,z5])],[(0,[z651,z0,z1,z2,z3,z6,z5]),(0,[z68,z116,z0,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z652,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z40])]],
   [[(0,[z68,z0,z120,z2,z3,z6,z5])],[(0,[z0,z1,z2,z20,z20,z6,z5]),(0,[z0,z1,z2,z3,z6,z653,z5])],[(0,[z0,z1,z2,z15,z3,z197,z5]),(0,[z0,z1,z2,z3,z231,z6,z39])],[(0,[z0,z1,z2,z3,z654,z6,z5]),(0,[z0,z1,z2,z20,z177,z6,z5]),(0,[z0,z1,z2,z3,z6,z655,z5]),(0,[z0,z656,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z16,z3,z73,z5])],[(0,[z32,z0,z1,z2,z152,z6,z5]),(0,[z0,z1,z2,z12,z6,z5,z640]),(0,[z0,z120,z1,z2,z3,z6,z86]),(0,[z0,z1,z2,z3,z6,z657,z5]),(0,[z21,z0,z1,z2,z95,z3,z5]),(0,[z88,z21,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z575,z6,z5]),(0,[z658,z0,z1,z2,z3,z6,z5]),(0,[z127,z0,z107,z1,z2,z6,z5]),(0,[z0,z1,z2,z3,z117,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z659]),(0,[z660,z0,z1,z2,z3,z6,z5]),(0,[z661,z0,z1,z2,z3,z6,z5])],[(0,[z0,z1,z52,z2,z20,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z662]),(0,[z127,z0,z1,z2,z3,z241,z5]),(0,[z0,z1,z2,z3,z6,z663,z5]),(0,[z21,z145,z0,z1,z2,z3,z5])],[(0,[z1,z2,z3,z197,z6,z174,z5]),(0,[z0,z1,z2,z664,z3,z6,z5])]],
   [[(0,[z0,z1,z383,z2,z3,z6,z5]),(0,[z0,z1,z2,z20,z3,z6,z5])],[(0,[z0,z1,z2,z3,z6,z5,z665]),(0,[z0,z1,z2,z3,z6,z666,z5]),(0,[z21,z0,z1,z105,z2,z3,z5]),(0,[z667,z0,z1,z2,z3,z6,z5]),(1,[z49,z0,z1,z2,z3,z5])],[(0,[z668,z0,z1,z2,z3,z6,z5]),(1,[z25,z1,z2,z3,z6,z319]),(0,[z669,z0,z1,z2,z20,z6,z5]),(0,[z0,z1,z2,z224,z20,z6,z5]),(0,[z0,z1,z2,z3,z39,z5,z447])],[(0,[z127,z63,z0,z1,z2,z6,z5]),(0,[z0,z120,z2,z3,z6,z149,z5])],[(0,[z187,z0,z1,z2,z20,z6,z5]),(0,[z184,z0,z1,z2,z418,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z670]),(0,[z64,z0,z1,z2,z16,z3,z5]),(0,[z0,z1,z23,z2,z3,z39,z5])],[(0,[z0,z1,z52,z2,z3,z6,z5]),(0,[z0,z1,z2,z671,z3,z6,z5]),(0,[z672,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z673])],[(0,[z21,z0,z1,z2,z20,z3,z5]),(0,[z0,z1,z674,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z5,z249,z164])],[(0,[z675,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z197,z189,z5]),(0,[z68,z0,z1,z2,z20,z6,z5]),(1,[z63,z0,z1,z6,z13,z5]),(0,[z0,z1,z676,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z492]),(0,[z0,z1,z2,z677,z3,z6,z5]),(0,[z21,z0,z1,z2,z3,z146,z5]),(1,[z0,z1,z2,z219,z6,z5])]],
   [[(0,[z678,z0,z1,z2,z3,z6,z5]),(0,[z153,z0,z1,z2,z3,z39,z5]),(0,[z25,z0,z1,z2,z3,z6,z103]),(0,[z0,z1,z2,z409,z3,z6,z5]),(0,[z0,z1,z2,z293,z20,z6,z5]),(0,[z679,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z5,z61]),(0,[z21,z0,z1,z2,z3,z5,z61])],[(0,[z0,z1,z2,z20,z78,z6,z5]),(0,[z669,z0,z1,z2,z3,z6,z5]),(0,[z0,z2,z3,z125,z6,z189,z5]),(1,[z0,z1,z2,z121,z6,z5]),(0,[z0,z1,z2,z680,z3,z6,z5]),(0,[z681,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z73,z5,z61])],[(0,[z0,z98,z1,z2,z20,z6,z5]),(0,[z682,z0,z1,z2,z3,z6,z5]),(0,[z0,z683,z1,z2,z3,z6,z5])],[(0,[z0,z1,z684,z2,z3,z6,z5]),(0,[z685,z0,z1,z2,z3,z6,z5]),(0,[z187,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z686,z3,z6,z5]),(1,[z0,z1,z2,z509,z6,z5])],[(0,[z0,z687,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z13,z5]),(0,[z21,z0,z1,z2,z3,z13,z5]),(0,[z89,z0,z1,z3,z6,z5,z164]),(1,[z0,z1,z2,z74,z6,z234])],[(0,[z0,z1,z2,z152,z3,z6,z5]),(0,[z0,z1,z2,z688,z3,z6,z5]),(0,[z0,z1,z689,z2,z3,z6,z5]),(0,[z145,z0,z1,z2,z20,z6,z5]),(0,[z0,z1,z2,z3,z276,z6,z5]),(0,[z0,z1,z2,z690,z3,z6,z5]),(0,[z64,z0,z1,z275,z3,z6,z5])],[(0,[z0,z1,z691,z2,z3,z6,z5]),(0,[z0,z1,z2,z206,z3,z6,z5]),(0,[z68,z0,z1,z2,z3,z6,z5])],[(1,[z0,z1,z2,z537,z6,z5]),(0,[z104,z0,z1,z2,z20,z6,z5]),(0,[z0,z1,z2,z293,z3,z6,z5])]],
   [[(0,[z32,z8,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z3,z575,z5]),(0,[z0,z1,z2,z3,z6,z692,z5]),(0,[z693,z0,z1,z2,z3,z6,z5]),(0,[z427,z0,z1,z2,z3,z6,z5]),(0,[z0,z439,z1,z2,z3,z6,z5])],[(0,[z694,z0,z1,z2,z3,z6,z5]),(0,[z0,z98,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z38,z5]),(0,[z0,z1,z2,z3,z6,z5,z695]),(0,[z0,z1,z2,z137,z3,z6,z5]),(0,[z0,z1,z2,z74,z3,z261,z5])],[(0,[z0,z1,z2,z3,z6,z696,z5]),(0,[z0,z1,z2,z697,z3,z6,z5]),(0,[z89,z0,z1,z23,z3,z6,z5]),(0,[z428,z0,z2,z3,z6,z5,z164])],[(0,[z698,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z699,z3,z6,z5]),(1,[z0,z2,z334,z12,z6,z5]),(0,[z0,z700,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z6,z47,z5])],[(0,[z45,z0,z1,z3,z6,z349,z5]),(0,[z21,z45,z0,z1,z2,z3,z5]),(0,[z187,z0,z1,z2,z78,z6,z5]),(0,[z701,z0,z1,z2,z3,z6,z5]),(0,[z0,z105,z2,z3,z6,z149,z5]),(0,[z63,z0,z588,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z702,z6,z5]),(0,[z145,z0,z1,z2,z3,z6,z5])],[(0,[z21,z32,z0,z1,z2,z3,z5]),(0,[z703,z0,z1,z2,z3,z6,z5]),(0,[z704,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z12,z6,z5,z61])],[(0,[z21,z25,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z118,z6,z5])],[(0,[z705,z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z197,z39,z5]),(0,[z0,z1,z3,z6,z5,z236,z103]),(0,[z0,z1,z2,z16,z12,z6,z5]),(0,[z706,z0,z1,z2,z3,z6,z5]),(1,[z0,z1,z2,z22,z6,z5]),(0,[z0,z135,z1,z2,z3,z6,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z2,z3,z39,z5,z84])],[(0,[z184,z0,z2,z12,z73,z5])],[],[(0,[z0,z1,z2,z3,z5,z707])],[(0,[z0,z1,z708,z2,z6,z5]),(0,[z428,z0,z2,z12,z6,z5]),(0,[z21,z427,z0,z2,z3,z5])],[(0,[z0,z2,z3,z709,z6,z5]),(0,[z710,z0,z2,z3,z6,z5]),(0,[z0,z1,z2,z711,z6,z5])],[(0,[z0,z2,z12,z208,z6,z5]),(0,[z21,z0,z1,z2,z608,z3]),(0,[z0,z246,z2,z3,z10,z5]),(0,[z0,z2,z712,z3,z6,z5]),(0,[z0,z1,z2,z3,z39,z670])],[(0,[z0,z1,z23,z12,z6,z349]),(0,[z0,z1,z713,z3,z39,z5])],[(0,[z714,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z370,z39,z5]),(0,[z0,z1,z2,z715,z3,z5]),(0,[z21,z0,z2,z12,z149,z5]),(0,[z669,z1,z2,z487,z6,z5]),(0,[z716,z0,z2,z3,z6,z5]),(0,[z21,z0,z1,z717,z3,z5])],[(0,[z0,z1,z2,z3,z718,z5]),(0,[z0,z1,z2,z3,z5,z719])],[(0,[z0,z9,z2,z108,z6,z5]),(0,[z0,z1,z2,z720,z6,z5])],[(0,[z0,z2,z66,z12,z6,z5]),(0,[z379,z1,z2,z3,z174,z5]),(0,[z0,z120,z2,z3,z6,z721]),(0,[z0,z1,z2,z3,z722,z5]),(0,[z21,z0,z161,z2,z3,z5])],[],[(0,[z127,z1,z2,z78,z10,z5]),(0,[z0,z2,z3,z6,z149,z721])],[],[(0,[z535,z0,z1,z2,z258,z5])]],
   [[(0,[z0,z2,z597,z12,z6,z5]),(0,[z64,z0,z1,z3,z5,z516])],[(0,[z0,z1,z2,z723,z6,z5]),(0,[z184,z0,z2,z12,z189,z5]),(0,[z0,z1,z2,z12,z542,z5]),(0,[z0,z433,z2,z12,z6,z5]),(0,[z0,z724,z2,z3,z6,z5])],[],[(0,[z303,z52,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z725,z5]),(0,[z0,z9,z2,z12,z39,z5]),(0,[z21,z184,z0,z2,z12,z5]),(0,[z0,z1,z2,z3,z726,z5]),(0,[z0,z1,z2,z15,z258,z5]),(0,[z0,z48,z2,z3,z5,z40]),(0,[z0,z1,z2,z727,z6,z5])],[(0,[z21,z0,z1,z2,z3,z5]),(0,[z29,z1,z2,z6,z102,z103]),(0,[z0,z728,z2,z3,z6,z5]),(0,[z0,z1,z2,z729,z3,z5]),(0,[z21,z0,z1,z2,z730,z5]),(0,[z0,z1,z2,z731,z6,z5])],[(0,[z240,z1,z2,z20,z6,z5]),(0,[z145,z0,z1,z2,z137,z61]),(0,[z732,z0,z2,z219,z6,z5]),(0,[z0,z1,z733,z3,z39,z5])],[(0,[z0,z1,z2,z734,z6,z5]),(0,[z89,z0,z1,z12,z6,z164]),(0,[z34,z0,z2,z20,z39,z5])],[(0,[z0,z1,z2,z3,z735,z5]),(0,[z0,z609,z2,z12,z6,z5]),(0,[z0,z1,z244,z20,z6,z5]),(0,[z21,z0,z98,z105,z3,z5]),(0,[z21,z0,z1,z2,z736,z5])],[(0,[z0,z246,z2,z20,z6,z5]),(0,[z1,z2,z3,z6,z737,z103]),(0,[z0,z2,z20,z6,z5,z115]),(0,[z0,z1,z2,z121,z6,z5]),(0,[z0,z683,z2,z12,z6,z5]),(0,[z0,z230,z1,z2,z39,z5]),(0,[z0,z1,z23,z3,z542,z349]),(0,[z337,z0,z2,z413,z3,z5]),(0,[z0,z1,z2,z146,z39,z5])],[(0,[z0,z2,z12,z273,z6,z5]),(0,[z738,z0,z1,z2,z6,z5])],[(0,[z739,z0,z1,z2,z3,z5]),(0,[z89,z0,z1,z3,z39,z164])],[(1,[z0,z740,z2,z6,z5]),(0,[z0,z1,z3,z6,z5,z236]),(0,[z145,z0,z1,z2,z6,z485]),(0,[z741,z0,z1,z2,z39,z5])],[(0,[z0,z1,z2,z108,z575,z5]),(0,[z240,z1,z2,z3,z6,z5]),(0,[z0,z439,z2,z12,z39,z5]),(0,[z0,z107,z1,z2,z742,z5]),(0,[z21,z0,z1,z743,z3,z5])],[(0,[z744,z0,z1,z2,z3,z5]),(0,[z0,z745,z2,z3,z6,z5]),(1,[z21,z0,z2,z736,z5])],[(0,[z0,z746,z2,z3,z6,z5]),(0,[z0,z1,z244,z3,z6,z5]),(0,[z0,z2,z627,z12,z6,z5]),(0,[z0,z1,z2,z11,z117,z5]),(0,[z0,z2,z12,z39,z149,z5])],[(0,[z0,z246,z2,z3,z6,z5]),(0,[z68,z0,z2,z12,z6,z5]),(0,[z0,z588,z2,z3,z478,z5])]],
   [[(0,[z0,z1,z2,z3,z747,z5]),(0,[z0,z748,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z5,z749]),(0,[z0,z1,z2,z59,z6,z5]),(0,[z21,z0,z1,z2,z409,z12]),(0,[z63,z0,z1,z118,z6,z5]),(0,[z89,z0,z1,z6,z249,z164])],[(0,[z8,z9,z2,z20,z6,z5]),(0,[z184,z0,z2,z12,z39,z5])],[(0,[z67,z0,z2,z723,z6,z5]),(0,[z0,z1,z2,z3,z750,z5]),(0,[z0,z2,z334,z12,z6,z5]),(0,[z0,z751,z2,z3,z6,z5]),(0,[z617,z0,z1,z2,z6,z61]),(0,[z752,z1,z2,z3,z39,z5])],[(0,[z0,z2,z12,z6,z302,z5]),(0,[z0,z753,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z537,z5]),(0,[z0,z1,z2,z754,z3,z5]),(0,[z21,z0,z120,z2,z3,z149])],[(0,[z0,z2,z3,z39,z5,z115]),(0,[z0,z1,z2,z3,z5,z755]),(0,[z427,z0,z107,z2,z15,z5]),(0,[z0,z1,z2,z736,z6,z5])],[(0,[z303,z1,z2,z78,z6,z5]),(0,[z116,z0,z334,z11,z6,z5]),(0,[z0,z1,z2,z413,z12,z5]),(0,[z49,z0,z1,z2,z20,z5]),(0,[z0,z1,z2,z756,z6,z5]),(0,[z427,z0,z2,z3,z39,z5]),(0,[z0,z2,z736,z3,z6,z5])],[(0,[z0,z1,z2,z152,z575,z5]),(0,[z0,z1,z2,z757,z6,z5]),(0,[z127,z1,z2,z78,z6,z5]),(0,[z758,z1,z2,z3,z6,z5])],[(0,[z9,z52,z2,z12,z6,z5]),(0,[z0,z1,z2,z759,z6,z5]),(0,[z0,z1,z2,z20,z43,z5]),(0,[z0,z1,z2,z760,z3,z5]),(0,[z0,z1,z2,z121,z395,z5])],[(0,[z8,z9,z2,z3,z6,z5]),(0,[z0,z1,z2,z761,z6,z5]),(0,[z0,z246,z2,z78,z6,z5]),(0,[z0,z1,z762,z2,z3,z5]),(0,[z0,z46,z2,z763,z6,z5]),(0,[z21,z764,z1,z2,z3,z5])],[(0,[z0,z98,z334,z12,z6,z5]),(0,[z0,z1,z2,z20,z5,z54]),(0,[z0,z588,z2,z6,z73,z5]),(0,[z21,z0,z1,z765,z3,z5])],[(0,[z0,z98,z105,z267,z6,z5]),(0,[z21,z0,z2,z12,z125,z5]),(0,[z0,z1,z2,z766,z6,z5]),(0,[z145,z0,z1,z2,z6,z767])],[(0,[z768,z0,z1,z2,z6,z5])],[(0,[z67,z0,z3,z6,z5,z236])],[(0,[z0,z1,z2,z291,z6,z5]),(0,[z0,z1,z3,z6,z769,z5]),(0,[z0,z2,z11,z6,z149,z5]),(0,[z0,z770,z2,z3,z6,z5])],[(0,[z0,z1,z2,z771,z267,z5]),(1,[z0,z2,z763,z6,z5]),(0,[z0,z1,z2,z772,z6,z5]),(0,[z0,z1,z2,z3,z43,z5]),(0,[z0,z2,z773,z3,z6,z5])],[(0,[z0,z1,z2,z774,z66,z5]),(0,[z0,z740,z2,z3,z6,z5]),(0,[z0,z46,z2,z12,z6,z5]),(0,[z775,z1,z2,z12,z6,z5]),(0,[z0,z1,z94,z2,z258,z5]),(0,[z0,z1,z2,z3,z776,z5])]],
   [[(0,[z187,z1,z2,z77,z6,z5]),(0,[z0,z1,z2,z3,z5,z54]),(0,[z106,z1,z3,z6,z349,z5])],[(0,[z0,z1,z2,z20,z123,z5])],[(0,[z187,z0,z1,z2,z43,z5]),(0,[z0,z2,z664,z12,z6,z5]),(0,[z535,z1,z2,z177,z6,z5])],[(0,[z0,z1,z2,z777,z6,z5])],[(0,[z778,z0,z1,z2,z3,z5]),(0,[z21,z0,z2,z219,z736,z5])],[(0,[z0,z1,z779,z2,z6,z5]),(0,[z0,z1,z2,z780,z6,z5]),(0,[z428,z0,z2,z6,z5,z249])],[(0,[z0,z1,z20,z6,z5,z236]),(0,[z0,z1,z2,z3,z781,z151])],[(0,[z0,z1,z2,z3,z782,z5]),(0,[z0,z2,z20,z290,z6,z5]),(0,[z184,z0,z2,z376,z3,z5])],[(0,[z0,z1,z2,z3,z123,z5]),(0,[z184,z0,z2,z418,z189,z5])],[(0,[z187,z1,z2,z783,z6,z5]),(0,[z0,z2,z12,z125,z39,z5]),(0,[z0,z107,z1,z2,z146,z5]),(0,[z0,z1,z2,z3,z6,z767])],[(0,[z32,z52,z2,z108,z6,z5]),(0,[z784,z0,z2,z3,z6,z5]),(0,[z0,z785,z2,z3,z6,z5]),(0,[z0,z2,z6,z5,z102,z115]),(0,[z0,z676,z2,z12,z6,z5]),(0,[z0,z1,z94,z6,z5,z7])],[(0,[z211,z0,z3,z6,z5,z115]),(0,[z0,z1,z2,z6,z5,z786]),(0,[z0,z357,z2,z3,z125,z5]),(0,[z787,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z788,z6,z5]),(0,[z0,z1,z2,z478,z73,z5])],[(0,[z0,z789,z1,z2,z6,z5]),(0,[z0,z1,z2,z790,z6,z5])],[(0,[z0,z562,z2,z3,z125,z5]),(0,[z0,z791,z2,z3,z6,z5]),(1,[z0,z2,z3,z792,z5]),(0,[z0,z2,z793,z3,z6,z5])],[(0,[z0,z794,z2,z3,z6,z5]),(0,[z795,z0,z2,z3,z6,z5]),(0,[z345,z0,z530,z1,z2,z5]),(0,[z0,z1,z2,z796,z6,z5]),(0,[z184,z0,z2,z305,z3,z5])],[(0,[z0,z350,z2,z12,z6,z5]),(0,[z0,z92,z797,z2,z6,z5]),(0,[z667,z0,z2,z12,z6,z5])]],
   [[(0,[z0,z689,z2,z12,z6,z5]),(0,[z211,z345,z0,z1,z6,z5]),(0,[z0,z2,z763,z12,z6,z5]),(0,[z0,z120,z2,z121,z6,z149]),(0,[z88,z279,z1,z2,z3,z5]),(0,[z21,z798,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z799,z5]),(0,[z0,z1,z3,z6,z5,z800]),(0,[z127,z225,z2,z78,z6,z5]),(0,[z0,z1,z2,z801,z6,z5]),(0,[z337,z0,z2,z74,z6,z234])],[(0,[z802,z0,z1,z2,z6,z5]),(0,[z187,z1,z2,z437,z6,z5]),(0,[z0,z1,z3,z39,z5,z236]),(0,[z803,z0,z1,z2,z39,z5])],[(0,[z153,z1,z2,z12,z174,z5]),(0,[z0,z804,z1,z2,z387,z5]),(0,[z106,z415,z1,z2,z6,z5])],[(0,[z32,z52,z2,z152,z6,z5]),(0,[z0,z3,z6,z5,z115,z236]),(0,[z0,z404,z2,z20,z6,z5]),(0,[z21,z0,z1,z2,z121,z5]),(0,[z21,z0,z1,z2,z3,z268])],[(0,[z0,z1,z2,z3,z6,z805]),(0,[z0,z1,z2,z806,z6,z5]),(0,[z0,z107,z2,z290,z6,z5])],[(0,[z0,z1,z2,z807,z6,z5]),(0,[z21,z0,z1,z2,z808,z5])],[(0,[z0,z1,z94,z317,z6,z5]),(0,[z0,z1,z2,z12,z39,z5]),(0,[z106,z428,z2,z3,z6,z5])],[(0,[z0,z1,z2,z152,z6,z5]),(0,[z21,z127,z1,z2,z78,z5]),(0,[z0,z1,z2,z22,z73,z5])],[(0,[z1,z2,z3,z809,z174,z5]),(0,[z0,z1,z2,z384,z6,z455]),(0,[z0,z1,z2,z625,z73,z5])],[(0,[z0,z363,z2,z12,z6,z5]),(0,[z0,z1,z2,z810,z3,z5])],[(0,[z0,z1,z2,z3,z811,z5]),(0,[z428,z0,z2,z3,z39,z5])],[(0,[z0,z1,z58,z12,z6,z5]),(0,[z812,z1,z2,z3,z6,z5]),(0,[z0,z588,z2,z274,z6,z5]),(0,[z0,z1,z2,z65,z73,z5])],[(0,[z0,z1,z2,z413,z73,z5]),(0,[z0,z1,z2,z6,z767,z61]),(0,[z0,z1,z172,z3,z50,z5])],[(0,[z0,z225,z2,z66,z6,z5]),(0,[z0,z1,z2,z6,z5,z102]),(1,[z0,z797,z2,z6,z5]),(0,[z0,z1,z621,z95,z6,z5]),(0,[z1,z2,z3,z6,z5,z813]),(0,[z0,z1,z632,z3,z126,z5])],[(0,[z0,z1,z2,z3,z814,z5]),(0,[z25,z1,z2,z12,z6,z319]),(0,[z0,z48,z2,z509,z125,z5])]],
   [[(0,[z0,z1,z58,z3,z39,z5]),(0,[z0,z1,z2,z3,z5,z815]),(0,[z0,z98,z105,z537,z6,z5]),(0,[z0,z98,z712,z3,z6,z5]),(0,[z63,z0,z1,z354,z6,z5]),(0,[z2,z3,z6,z5,z84,z492])],[(0,[z170,z1,z2,z3,z174,z5]),(0,[z0,z37,z2,z12,z6,z5]),(0,[z0,z1,z2,z20,z217,z5]),(0,[z0,z1,z2,z293,z206,z5]),(0,[z0,z816,z2,z16,z6,z5]),(0,[z0,z2,z290,z6,z234,z5])],[],[(0,[z0,z1,z817,z3,z6,z5]),(0,[z0,z1,z2,z3,z818,z5]),(0,[z106,z1,z2,z3,z217,z5])],[(0,[z819,z0,z1,z2,z3,z5]),(0,[z0,z530,z2,z3,z5,z115])],[(0,[z0,z254,z2,z12,z6,z5]),(0,[z0,z1,z2,z146,z197,z5]),(0,[z0,z1,z820,z3,z6,z5]),(0,[z0,z1,z2,z821,z6,z5])],[(0,[z0,z1,z2,z6,z5,z822]),(0,[z0,z1,z2,z823,z6,z5]),(0,[z0,z1,z2,z6,z5,z824]),(0,[z21,z0,z825,z2,z3,z5])],[(0,[z0,z1,z2,z3,z826,z5]),(0,[z0,z1,z2,z827,z6,z5]),(0,[z0,z1,z2,z12,z828,z5]),(0,[z0,z1,z12,z829,z6,z5]),(0,[z830,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z39,z389])],[(0,[z0,z1,z6,z5,z102,z236]),(0,[z0,z2,z70,z12,z6,z5]),(0,[z0,z1,z2,z3,z217,z5]),(0,[z831,z1,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z801,z5]),(0,[z21,z0,z1,z2,z219,z5]),(0,[z0,z2,z219,z736,z6,z5])],[(0,[z0,z1,z2,z832,z6,z5]),(0,[z0,z1,z2,z3,z5,z833]),(1,[z0,z2,z293,z12,z5]),(0,[z0,z1,z2,z12,z5,z283]),(0,[z834,z1,z2,z3,z6,z5])],[(0,[z211,z1,z24,z3,z6,z5]),(0,[z0,z1,z2,z835,z6,z5]),(0,[z0,z1,z2,z81,z38,z5]),(0,[z0,z1,z2,z836,z6,z5]),(0,[z21,z0,z1,z2,z20,z39])],[(0,[z0,z837,z2,z3,z6,z5]),(0,[z0,z48,z2,z22,z125,z5])],[(0,[z1,z2,z3,z6,z5,z838]),(0,[z237,z0,z1,z16,z3,z5])],[(0,[z0,z1,z2,z839,z6,z5])],[],[(0,[z67,z0,z2,z6,z5,z102]),(0,[z63,z0,z1,z6,z840,z5]),(0,[z0,z1,z2,z74,z6,z767])]],
   [[(1,[z1,z2,z783,z6,z5]),(0,[z64,z0,z1,z20,z16,z5]),(0,[z841,z0,z1,z2,z6,z5]),(0,[z21,z63,z0,z1,z13,z5])],[(0,[z842,z0,z2,z3,z6,z5]),(0,[z0,z2,z3,z6,z721,z86]),(0,[z21,z0,z1,z2,z3,z151]),(0,[z170,z1,z2,z3,z69,z5])],[(0,[z0,z1,z2,z20,z33,z5]),(0,[z0,z1,z2,z20,z204,z5]),(0,[z68,z0,z2,z59,z6,z86]),(0,[z408,z0,z1,z2,z146,z5]),(0,[z21,z0,z1,z2,z219,z151])],[(0,[z21,z240,z1,z2,z3,z5])],[(0,[z0,z1,z843,z12,z6,z5]),(0,[z0,z1,z2,z3,z6,z721]),(0,[z0,z1,z6,z840,z13,z5]),(1,[z0,z1,z2,z6,z767])],[(0,[z0,z1,z2,z3,z6,z844]),(0,[z32,z52,z2,z3,z33,z5]),(0,[z0,z1,z740,z2,z6,z5]),(0,[z63,z0,z1,z2,z10,z5]),(0,[z210,z1,z2,z20,z197,z5]),(0,[z0,z1,z2,z12,z4,z5]),(0,[z0,z1,z2,z845,z6,z5]),(0,[z0,z1,z2,z15,z206,z5]),(0,[z21,z0,z1,z2,z3,z561])],[(0,[z0,z1,z2,z12,z10,z5]),(0,[z0,z1,z2,z3,z846,z5]),(0,[z1,z2,z3,z6,z5,z847])],[(0,[z211,z0,z1,z20,z6,z5]),(0,[z0,z1,z2,z3,z848,z5]),(0,[z184,z0,z2,z12,z38,z5])],[(0,[z849,z0,z2,z3,z6,z5]),(0,[z738,z240,z1,z2,z6,z5])],[(0,[z0,z1,z2,z3,z33,z5]),(0,[z0,z1,z2,z3,z850,z5]),(0,[z45,z1,z3,z6,z5,z166]),(0,[z0,z1,z2,z3,z204,z5]),(0,[z0,z1,z2,z276,z6,z5])],[(0,[z0,z1,z2,z851,z6,z5]),(0,[z0,z1,z275,z398,z3,z5]),(0,[z0,z852,z2,z3,z6,z5])],[(0,[z0,z1,z2,z3,z853,z5])],[(0,[z210,z1,z2,z3,z197,z5]),(0,[z0,z1,z2,z854,z6,z5])],[(0,[z855,z1,z2,z3,z6,z5])],[(0,[z211,z0,z1,z3,z6,z5]),(0,[z187,z1,z2,z6,z5,z423]),(0,[z0,z1,z2,z418,z39,z5])],[(0,[z0,z1,z2,z856,z6,z5]),(0,[z0,z1,z2,z301,z12,z5]),(0,[z0,z48,z2,z20,z125,z5])]],
   [[(0,[z0,z1,z2,z3,z857,z5]),(0,[z0,z1,z2,z293,z3,z5]),(1,[z0,z816,z2,z6,z5])],[(0,[z858,z0,z1,z3,z6,z5]),(0,[z0,z2,z12,z125,z6,z5]),(0,[z0,z2,z177,z12,z6,z5]),(0,[z0,z1,z2,z859,z6,z5])],[(0,[z9,z860,z2,z3,z6,z5]),(0,[z0,z1,z2,z20,z241,z5]),(0,[z211,z1,z3,z6,z319,z5]),(0,[z0,z1,z2,z861,z6,z5])],[(0,[z0,z227,z2,z12,z6,z5]),(0,[z0,z107,z1,z2,z413,z5])],[(0,[z1,z862,z24,z3,z6,z5]),(0,[z564,z0,z1,z3,z6,z164]),(0,[z0,z1,z2,z863,z6,z5]),(0,[z0,z1,z2,z20,z491,z5])],[(0,[z0,z1,z2,z39,z5,z102]),(0,[z63,z0,z161,z2,z6,z5])],[(0,[z0,z1,z862,z3,z6,z5]),(0,[z211,z45,z1,z3,z6,z5]),(0,[z0,z48,z2,z3,z125,z5])],[(0,[z90,z1,z3,z6,z500,z5]),(0,[z0,z1,z2,z206,z73,z5]),(0,[z864,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z6,z5,z865])],[(0,[z0,z1,z866,z3,z6,z5]),(0,[z127,z471,z1,z2,z6,z5]),(0,[z116,z0,z334,z3,z123,z5]),(0,[z0,z1,z2,z763,z6,z5]),(0,[z0,z1,z2,z276,z395,z5])],[(0,[z0,z1,z2,z3,z867,z5]),(0,[z0,z200,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z241,z5]),(0,[z0,z1,z2,z217,z5,z249])],[(0,[z90,z1,z24,z12,z6,z5]),(0,[z0,z1,z2,z868,z6,z5]),(0,[z67,z0,z2,z3,z204,z5]),(0,[z68,z21,z0,z2,z12,z5]),(0,[z21,z415,z0,z1,z2,z5])],[(0,[z21,z0,z1,z2,z11,z5]),(0,[z0,z1,z2,z3,z491,z5])],[(0,[z0,z1,z2,z3,z869,z5]),(0,[z428,z0,z2,z20,z6,z5]),(0,[z0,z1,z2,z870,z59,z5]),(0,[z0,z1,z2,z3,z6,z781])],[(0,[z145,z0,z246,z2,z6,z5]),(0,[z871,z0,z1,z3,z6,z5])],[(0,[z0,z246,z2,z487,z6,z5]),(0,[z0,z288,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z872,z5]),(0,[z1,z2,z12,z6,z5,z873]),(0,[z49,z0,z1,z2,z874,z5])],[(0,[z0,z1,z2,z12,z6,z5]),(0,[z0,z875,z2,z3,z6,z5]),(0,[z0,z1,z2,z876,z3,z5]),(0,[z0,z1,z2,z771,z3,z5]),(0,[z0,z1,z23,z20,z6,z349]),(0,[z877,z0,z1,z2,z3,z5])]],
   [[(0,[z304,z0,z1,z2,z6,z640])],[(0,[z21,z32,z52,z2,z3,z5]),(0,[z0,z1,z2,z878,z6,z5]),(0,[z0,z135,z2,z12,z6,z5]),(0,[z0,z2,z3,z6,z792,z5]),(0,[z0,z1,z23,z144,z3,z349])],[(0,[z0,z1,z713,z3,z6,z5]),(0,[z879,z0,z2,z3,z6,z5]),(0,[z880,z0,z1,z2,z6,z5]),(0,[z0,z593,z2,z12,z6,z5]),(0,[z21,z25,z1,z2,z3,z319]),(0,[z21,z0,z230,z1,z2,z5]),(0,[z21,z0,z1,z2,z146,z39]),(0,[z21,z0,z2,z736,z3,z5])],[(0,[z0,z1,z2,z370,z6,z5]),(0,[z428,z0,z2,z3,z6,z5])],[(0,[z0,z2,z12,z546,z6,z5])],[(0,[z0,z2,z3,z6,z5,z881]),(0,[z0,z135,z2,z3,z39,z5]),(0,[z0,z1,z2,z15,z219,z5])],[(0,[z0,z1,z2,z3,z882,z5])],[(0,[z883,z0,z1,z2,z3,z5]),(0,[z21,z0,z2,z334,z12,z5]),(0,[z0,z161,z2,z12,z6,z5])],[(0,[z210,z92,z1,z2,z197,z5]),(0,[z0,z884,z1,z2,z6,z5]),(0,[z885,z1,z2,z3,z6,z5]),(0,[z0,z588,z2,z6,z234,z5]),(1,[z0,z1,z820,z3,z5]),(0,[z0,z1,z2,z886,z6,z5])],[(0,[z0,z1,z2,z3,z5,z887]),(0,[z184,z0,z2,z20,z189,z5]),(0,[z0,z1,z2,z20,z542,z5]),(0,[z337,z0,z2,z59,z6,z5]),(0,[z21,z0,z1,z2,z3,z158])],[(0,[z888,z0,z2,z6,z5,z115]),(0,[z21,z0,z1,z2,z12,z5]),(0,[z0,z588,z2,z6,z13,z5]),(0,[z0,z1,z2,z889,z39,z5])],[(0,[z0,z2,z890,z3,z6,z5]),(0,[z0,z1,z2,z3,z891,z5]),(0,[z0,z2,z267,z12,z6,z5]),(0,[z0,z1,z2,z892,z6,z5]),(0,[z0,z439,z2,z3,z189,z5]),(0,[z0,z1,z3,z6,z349,z893]),(0,[z0,z161,z2,z3,z39,z5]),(0,[z0,z1,z2,z894,z3,z5])],[],[(0,[z0,z1,z2,z895,z6,z5]),(0,[z896,z0,z1,z2,z3,z5])],[(0,[z0,z9,z2,z12,z6,z5]),(0,[z0,z1,z2,z12,z897,z5]),(0,[z89,z0,z1,z20,z6,z164]),(0,[z218,z150,z1,z2,z3,z5])],[(0,[z21,z0,z92,z1,z2,z5])]],
   [[(0,[z0,z1,z2,z898,z6,z5]),(0,[z0,z1,z733,z3,z6,z5]),(0,[z0,z1,z383,z154,z6,z5]),(0,[z184,z0,z2,z3,z189,z5])],[(0,[z0,z1,z2,z6,z361,z5]),(0,[z0,z2,z6,z5,z899,z115]),(0,[z34,z0,z2,z20,z6,z5]),(0,[z0,z120,z2,z276,z6,z149]),(0,[z0,z1,z2,z680,z73,z5])],[(0,[z90,z1,z862,z3,z6,z5]),(0,[z106,z1,z30,z3,z6,z5]),(0,[z0,z900,z2,z3,z6,z5]),(0,[z0,z1,z820,z3,z126,z5]),(0,[z0,z1,z2,z3,z901,z5])],[(0,[z0,z1,z902,z3,z6,z5]),(0,[z0,z588,z2,z3,z43,z5]),(0,[z0,z230,z1,z2,z6,z5]),(0,[z0,z1,z2,z146,z6,z5])],[(0,[z0,z225,z2,z3,z241,z5]),(0,[z0,z2,z274,z12,z6,z5]),(0,[z0,z292,z2,z12,z6,z5]),(0,[z0,z1,z2,z384,z258,z5])],[(0,[z0,z1,z2,z903,z6,z5]),(0,[z0,z1,z2,z904,z6,z5]),(0,[z0,z92,z1,z2,z241,z5]),(0,[z89,z0,z1,z3,z6,z164])],[(0,[z0,z2,z905,z12,z6,z5]),(0,[z0,z1,z2,z906,z6,z5]),(0,[z127,z0,z161,z2,z6,z5]),(0,[z25,z1,z2,z3,z39,z319]),(0,[z0,z1,z2,z907,z6,z5]),(0,[z0,z612,z2,z12,z6,z5]),(0,[z483,z0,z1,z2,z293,z5]),(0,[z741,z0,z1,z2,z6,z5])],[(0,[z0,z1,z2,z3,z908,z5]),(0,[z0,z2,z305,z12,z6,z5]),(0,[z0,z439,z2,z12,z6,z5])],[(0,[z0,z1,z797,z2,z6,z5]),(0,[z0,z1,z2,z3,z909,z5]),(0,[z386,z0,z1,z2,z146,z5])],[(0,[z0,z1,z3,z6,z5,z910]),(0,[z0,z2,z911,z3,z6,z5]),(0,[z0,z1,z2,z912,z6,z5]),(0,[z427,z0,z2,z20,z6,z5]),(0,[z0,z2,z3,z6,z5,z721]),(0,[z913,z0,z1,z2,z3,z5])],[],[(0,[z0,z1,z2,z742,z3,z5])],[(0,[z184,z0,z2,z12,z6,z5]),(0,[z130,z0,z1,z398,z3,z5])],[(0,[z0,z1,z2,z914,z6,z5]),(0,[z0,z1,z2,z3,z915,z5]),(0,[z0,z1,z2,z916,z6,z5]),(0,[z0,z1,z2,z6,z234,z380]),(0,[z0,z1,z2,z267,z917,z5]),(0,[z0,z1,z2,z3,z918,z5]),(0,[z752,z1,z2,z3,z6,z5])],[(0,[z0,z1,z919,z3,z6,z5]),(0,[z8,z860,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z920,z5])],[(0,[z0,z1,z2,z921,z6,z5]),(0,[z304,z0,z2,z12,z6,z149]),(0,[z431,z0,z1,z2,z258,z5]),(0,[z0,z1,z2,z509,z39,z5]),(0,[z428,z0,z2,z922,z6,z5])]],
   [[(0,[z0,z1,z2,z12,z575,z5]),(0,[z427,z0,z2,z3,z6,z5]),(0,[z68,z0,z2,z12,z6,z149]),(0,[z89,z0,z1,z3,z6,z893]),(0,[z0,z1,z2,z3,z923,z5])],[(0,[z0,z2,z3,z6,z5,z924]),(1,[z1,z2,z3,z6,z737]),(0,[z0,z1,z2,z3,z925,z5]),(0,[z0,z1,z2,z3,z5,z926]),(0,[z0,z2,z12,z6,z455,z5]),(0,[z0,z1,z2,z3,z927,z5]),(0,[z89,z240,z1,z3,z6,z164])],[(0,[z21,z187,z1,z2,z77,z5]),(0,[z0,z2,z12,z606,z6,z5]),(0,[z928,z1,z2,z3,z6,z5])],[(0,[z116,z0,z712,z3,z6,z5])],[(0,[z564,z1,z2,z3,z6,z103]),(0,[z183,z0,z334,z12,z6,z5]),(0,[z1,z2,z929,z3,z6,z5]),(0,[z184,z0,z2,z206,z189,z5]),(0,[z184,z0,z2,z3,z792,z5])],[(0,[z930,z0,z1,z2,z3,z5]),(0,[z116,z0,z259,z3,z6,z5])],[(0,[z0,z1,z2,z931,z6,z5]),(0,[z29,z1,z244,z3,z6,z103]),(0,[z0,z1,z2,z932,z6,z5]),(0,[z0,z1,z933,z2,z3,z5]),(0,[z0,z1,z2,z418,z6,z5]),(0,[z68,z21,z0,z2,z3,z86]),(0,[z732,z21,z0,z2,z3,z5])],[(0,[z8,z2,z3,z6,z5,z36]),(0,[z0,z1,z2,z774,z3,z5]),(0,[z0,z1,z2,z85,z73,z5]),(0,[z0,z1,z3,z934,z6,z5]),(0,[z0,z1,z2,z3,z39,z287])],[(0,[z935,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z936,z6,z5]),(0,[z937,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z65,z146,z5])],[(0,[z0,z1,z2,z3,z938,z6]),(0,[z1,z2,z3,z197,z809,z5]),(0,[z303,z1,z2,z507,z6,z5]),(0,[z0,z939,z1,z2,z6,z5]),(0,[z0,z1,z2,z20,z940,z5]),(0,[z307,z0,z1,z2,z6,z228]),(0,[z0,z1,z2,z820,z3,z5]),(0,[z21,z428,z0,z2,z3,z5])],[(0,[z0,z1,z2,z941,z6,z5]),(0,[z0,z1,z2,z3,z942,z5])],[(0,[z0,z1,z2,z22,z39,z5]),(0,[z106,z1,z2,z6,z5,z249]),(0,[z0,z1,z2,z943,z3,z5])],[(0,[z8,z9,z2,z315,z6,z5]),(0,[z0,z2,z12,z634,z6,z5]),(0,[z34,z0,z2,z206,z6,z5])],[(0,[z0,z944,z1,z2,z6,z5]),(0,[z21,z0,z1,z244,z3,z5]),(0,[z386,z0,z280,z2,z3,z5]),(0,[z21,z0,z1,z2,z945,z5])],[(0,[z0,z518,z2,z12,z6,z5]),(0,[z775,z1,z2,z3,z6,z5]),(0,[z0,z107,z1,z2,z478,z5]),(0,[z1,z2,z3,z946,z6,z5]),(0,[z0,z107,z161,z2,z15,z5]),(0,[z0,z1,z2,z3,z39,z482])],[(0,[z0,z1,z2,z947,z3,z5])]],
   [[(0,[z0,z2,z371,z12,z6,z5]),(0,[z184,z0,z2,z12,z125,z5]),(0,[z0,z2,z12,z645,z6,z5]),(0,[z0,z1,z2,z3,z940,z5]),(0,[z0,z1,z2,z6,z5,z249]),(0,[z0,z1,z2,z948,z6,z5]),(0,[z19,z1,z2,z3,z5,z447])],[],[(0,[z415,z0,z1,z2,z217,z5])],[(0,[z949,z0,z1,z2,z6,z5]),(1,[z0,z712,z3,z6,z5]),(0,[z21,z0,z1,z2,z3,z51])],[(0,[z0,z52,z2,z108,z6,z5]),(0,[z187,z1,z2,z194,z6,z5]),(0,[z25,z1,z2,z3,z4,z319]),(0,[z950,z1,z2,z3,z6,z5]),(0,[z427,z0,z2,z206,z6,z5]),(0,[z21,z0,z1,z2,z3,z278]),(0,[z951,z0,z1,z2,z6,z5])],[(0,[z333,z1,z2,z194,z6,z5]),(0,[z21,z0,z1,z2,z720,z5])],[(0,[z952,z0,z1,z2,z6,z5]),(0,[z21,z0,z1,z2,z953,z5])],[(0,[z0,z246,z94,z2,z6,z5]),(0,[z0,z1,z2,z783,z6,z5]),(0,[z0,z107,z1,z2,z15,z5])],[(0,[z0,z461,z2,z12,z6,z5]),(0,[z0,z1,z2,z12,z117,z5]),(0,[z0,z2,z20,z12,z39,z5]),(0,[z629,z0,z1,z2,z3,z39]),(0,[z0,z1,z2,z3,z954,z5]),(0,[z0,z1,z2,z955,z39,z5])],[(0,[z0,z9,z2,z905,z6,z5]),(0,[z0,z1,z956,z58,z6,z5])],[(0,[z957,z0,z1,z2,z6,z5]),(0,[z0,z958,z2,z3,z6,z5]),(0,[z21,z304,z0,z1,z2,z3]),(0,[z0,z1,z816,z2,z6,z5])],[(0,[z0,z1,z959,z3,z6,z5]),(0,[z0,z960,z2,z3,z6,z5]),(0,[z153,z1,z2,z20,z174,z5]),(0,[z0,z2,z407,z12,z6,z5]),(0,[z961,z0,z1,z2,z6,z5]),(0,[z962,z1,z2,z3,z6,z5])],[(0,[z0,z1,z2,z370,z117,z5]),(0,[z0,z2,z409,z12,z6,z149])],[(0,[z0,z52,z2,z12,z39,z5]),(0,[z21,z0,z1,z2,z3,z272]),(0,[z211,z240,z1,z3,z6,z5]),(0,[z106,z1,z2,z12,z6,z5]),(0,[z21,z0,z1,z2,z509,z5]),(0,[z0,z1,z2,z6,z5,z963]),(0,[z803,z0,z1,z2,z6,z5]),(0,[z0,z1,z2,z6,z5,z964])],[(0,[z32,z52,z2,z12,z6,z5]),(0,[z0,z1,z965,z3,z6,z5]),(0,[z1,z966,z2,z3,z6,z5]),(0,[z0,z1,z94,z95,z39,z5])],[(0,[z116,z0,z334,z12,z6,z5]),(0,[z0,z1,z2,z20,z39,z5]),(0,[z0,z2,z763,z3,z6,z5])]],
   [[(0,[z21,z8,z9,z2,z3,z5]),(0,[z0,z1,z2,z967,z6,z5])],[(0,[z0,z1,z968,z3,z6,z5]),(0,[z90,z1,z24,z3,z39,z5]),(0,[z675,z0,z1,z2,z3,z39]),(0,[z0,z1,z2,z969,z6,z5]),(0,[z68,z0,z2,z12,z6,z86]),(0,[z64,z0,z1,z16,z3,z5]),(0,[z106,z1,z2,z3,z39,z5])],[(0,[z32,z52,z2,z3,z39,z5]),(0,[z0,z1,z2,z970,z6,z5]),(0,[z153,z1,z2,z3,z174,z5]),(0,[z0,z92,z1,z2,z73,z5])],[(0,[z0,z1,z2,z3,z971,z5]),(0,[z116,z0,z334,z370,z6,z5]),(0,[z116,z0,z334,z3,z39,z5]),(0,[z0,z1,z2,z972,z3,z5]),(0,[z0,z1,z2,z72,z39,z5]),(0,[z0,z1,z3,z6,z5,z893])],[(0,[z0,z1,z58,z20,z6,z5]),(0,[z669,z0,z1,z2,z258,z5]),(0,[z0,z1,z2,z413,z20,z5])],[(0,[z68,z0,z2,z3,z39,z86]),(0,[z0,z1,z2,z3,z5,z973])],[(0,[z0,z1,z2,z3,z39,z5]),(0,[z106,z1,z58,z3,z6,z5]),(0,[z974,z0,z1,z2,z3,z5]),(0,[z650,z0,z2,z20,z6,z5]),(0,[z0,z1,z2,z3,z975,z5])],[(0,[z976,z0,z1,z2,z3,z5]),(0,[z1,z24,z3,z6,z5,z420]),(0,[z153,z1,z2,z3,z809,z5]),(0,[z25,z1,z2,z20,z6,z319]),(0,[z0,z1,z2,z20,z977,z5]),(0,[z978,z1,z2,z3,z6,z5]),(0,[z979,z0,z2,z3,z6,z5])],[(0,[z0,z980,z1,z2,z6,z5])],[(0,[z91,z0,z1,z2,z39,z5]),(0,[z0,z1,z2,z981,z6,z5]),(0,[z493,z0,z2,z12,z6,z5]),(0,[z0,z230,z1,z2,z478,z5]),(0,[z0,z1,z23,z3,z6,z349])],[(0,[z0,z1,z2,z982,z6,z5]),(0,[z21,z0,z1,z2,z3,z364]),(0,[z449,z0,z2,z3,z189,z5]),(0,[z0,z1,z2,z3,z792,z5])],[(0,[z0,z1,z58,z3,z6,z5]),(0,[z0,z2,z983,z12,z6,z5]),(0,[z0,z1,z3,z6,z5,z984]),(0,[z0,z1,z2,z293,z73,z5]),(0,[z0,z1,z2,z985,z3,z5]),(0,[z21,z0,z1,z2,z772,z5])],[(0,[z0,z1,z2,z986,z6,z5]),(0,[z345,z0,z1,z6,z5,z236]),(0,[z0,z2,z3,z6,z149,z297]),(0,[z0,z48,z2,z3,z645,z5]),(0,[z0,z987,z2,z3,z6,z5]),(0,[z89,z0,z3,z6,z84,z164])],[(1,[z0,z1,z2,z742,z5])],[(0,[z0,z988,z2,z3,z6,z5]),(0,[z0,z530,z1,z2,z3,z5]),(0,[z0,z581,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z977,z5]),(0,[z0,z1,z2,z3,z5,z989]),(0,[z21,z0,z960,z2,z3,z5])],[(0,[z0,z1,z990,z3,z6,z5]),(0,[z29,z1,z2,z3,z6,z737])]],
   [[(0,[z1,z2,z3,z6,z991,z5]),(0,[z0,z1,z2,z146,z126,z5])],[(0,[z0,z1,z2,z12,z395,z5]),(0,[z0,z1,z2,z20,z5,z283]),(0,[z0,z1,z23,z3,z6,z893])],[(0,[z0,z1,z2,z992,z6,z5]),(0,[z0,z230,z1,z2,z15,z5])],[(0,[z67,z0,z2,z12,z6,z5]),(0,[z0,z1,z2,z730,z6,z5]),(0,[z0,z1,z2,z3,z542,z5])],[(0,[z0,z993,z2,z3,z6,z5]),(0,[z184,z0,z2,z15,z12,z5]),(0,[z63,z0,z1,z2,z258,z5]),(0,[z0,z1,z2,z3,z994,z5]),(0,[z64,z0,z230,z1,z16,z5])],[(0,[z303,z52,z2,z3,z6,z5]),(0,[z0,z1,z2,z995,z6,z5]),(0,[z0,z2,z12,z118,z6,z5])],[(0,[z449,z0,z2,z12,z6,z5]),(0,[z0,z1,z2,z3,z828,z5]),(0,[z0,z107,z1,z2,z293,z5]),(0,[z0,z1,z275,z820,z3,z5])],[(0,[z8,z9,z2,z66,z6,z5]),(0,[z67,z0,z2,z3,z39,z5]),(0,[z0,z1,z2,z996,z6,z5]),(0,[z21,z0,z1,z2,z12,z151]),(0,[z0,z1,z2,z39,z5,z249]),(0,[z586,z0,z250,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z283])],[],[(0,[z0,z1,z2,z997,z3,z5]),(0,[z0,z1,z2,z715,z20,z5]),(0,[z0,z1,z2,z206,z39,z5])],[(0,[z0,z1,z2,z998,z6,z5]),(0,[z0,z334,z154,z12,z6,z5]),(0,[z0,z48,z1,z2,z146,z5])],[(0,[z0,z1,z2,z6,z999,z5]),(0,[z0,z1,z2,z146,z174,z5]),(0,[z888,z0,z1,z2,z6,z5]),(0,[z0,z2,z12,z6,z5,z36]),(0,[z34,z0,z2,z293,z20,z5])],[(0,[z0,z225,z2,z12,z6,z5]),(0,[z0,z1,z2,z20,z4,z5]),(0,[z0,z2,z476,z12,z6,z5]),(0,[z0,z2,z16,z12,z125,z5]),(0,[z1,z2,z12,z6,z5,z492])],[(0,[z0,z1,z2,z20,z10,z5]),(0,[z0,z311,z2,z12,z6,z5])],[(0,[z0,z1,z2,z1000,z3,z5]),(0,[z21,z0,z1,z2,z3,z420]),(0,[z21,z0,z1,z2,z3,z139]),(0,[z0,z1,z2,z953,z6,z5])]],
   [[],[(0,[z0,z225,z2,z3,z39,z5]),(0,[z1001,z0,z1,z2,z3,z5])],[(0,[z0,z92,z1,z2,z39,z5]),(0,[z415,z0,z2,z6,z5,z84])],[(0,[z145,z0,z1,z2,z6,z355]),(0,[z0,z1,z2,z6,z1002,z5]),(0,[z0,z1,z843,z3,z6,z5])],[(0,[z0,z825,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z4,z5]),(0,[z0,z250,z2,z3,z125,z5]),(0,[z0,z2,z3,z6,z5,z1003])],[(0,[z0,z1004,z1,z2,z6,z5]),(0,[z0,z1,z2,z1005,z6,z5]),(0,[z0,z1,z2,z3,z10,z5]),(0,[z0,z246,z2,z6,z73,z5]),(0,[z879,z0,z92,z2,z6,z5]),(0,[z0,z501,z2,z12,z6,z5]),(0,[z179,z1,z2,z12,z6,z5])],[(0,[z127,z1,z589,z2,z6,z5]),(0,[z0,z1,z2,z293,z12,z5]),(0,[z0,z2,z12,z6,z5,z84]),(0,[z184,z0,z2,z3,z38,z5]),(0,[z0,z1,z2,z12,z261,z5]),(0,[z0,z1,z2,z1006,z6,z5]),(0,[z0,z120,z2,z3,z491,z149])],[(0,[z90,z1,z58,z3,z6,z5]),(0,[z0,z1,z2,z3,z1007,z5]),(0,[z34,z0,z2,z20,z258,z5]),(0,[z0,z1,z2,z1008,z6,z5])],[(0,[z0,z740,z2,z24,z6,z5]),(0,[z1009,z0,z1,z2,z3,z5]),(0,[z68,z0,z2,z1010,z6,z5]),(0,[z21,z0,z1,z2,z3,z134]),(0,[z0,z1,z2,z1011,z39,z5])],[(0,[z0,z1,z2,z3,z1012,z5]),(0,[z307,z0,z2,z12,z6,z5]),(0,[z0,z1,z275,z12,z126,z5]),(0,[z1013,z0,z1,z2,z6,z5]),(0,[z21,z0,z1,z23,z3,z349])],[(0,[z21,z0,z1,z3,z5,z236]),(0,[z0,z120,z2,z12,z6,z149]),(0,[z0,z150,z1,z2,z146,z5]),(0,[z732,z21,z0,z2,z219,z5])],[(0,[z21,z0,z1,z2,z108,z5]),(0,[z29,z211,z1,z3,z6,z5])],[(0,[z0,z1,z1014,z2,z6,z5]),(0,[z0,z1015,z1,z2,z3,z5]),(0,[z0,z1,z2,z20,z1016,z5])],[(0,[z0,z1,z2,z905,z6,z5]),(0,[z0,z2,z81,z12,z125,z5])],[(0,[z0,z2,z12,z6,z109,z5]),(0,[z91,z0,z794,z2,z6,z5]),(0,[z0,z1,z2,z1017,z6,z5]),(0,[z0,z2,z509,z125,z6,z5]),(0,[z0,z120,z2,z3,z39,z149])],[(0,[z0,z1,z2,z20,z1018,z5]),(0,[z0,z161,z2,z65,z6,z5])]],
   [[(0,[z0,z2,z3,z6,z149,z558]),(0,[z90,z1,z291,z24,z6,z5]),(0,[z1019,z0,z1,z2,z3,z5]),(0,[z1020,z1,z2,z3,z6,z5]),(0,[z0,z2,z290,z12,z6,z5])],[(0,[z29,z1,z2,z3,z204,z103]),(0,[z0,z2,z12,z125,z126,z5]),(0,[z0,z155,z2,z12,z6,z5]),(0,[z21,z0,z1,z2,z836,z5]),(0,[z0,z1,z2,z1021,z6,z5])],[(0,[z0,z1,z2,z20,z1022,z5]),(0,[z0,z1,z2,z1023,z6,z5]),(0,[z1024,z1,z2,z3,z39,z5])],[(0,[z0,z1,z2,z3,z1016,z5]),(0,[z0,z2,z12,z6,z134,z5])],[(0,[z0,z1,z3,z6,z5,z1025]),(0,[z0,z534,z2,z12,z6,z5]),(0,[z0,z2,z12,z6,z5,z140]),(0,[z184,z0,z2,z509,z6,z5]),(0,[z0,z2,z290,z3,z39,z5])],[(0,[z0,z1,z2,z3,z6,z1026]),(0,[z0,z98,z2,z11,z6,z5]),(0,[z1013,z240,z1,z2,z6,z5])],[(0,[z32,z155,z2,z3,z6,z5]),(0,[z0,z1,z2,z1027,z6,z5]),(0,[z345,z0,z1,z2,z204,z5]),(0,[z0,z1,z2,z3,z1028,z5]),(0,[z21,z0,z588,z2,z3,z5]),(0,[z1029,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z39,z143])],[(0,[z0,z1,z2,z20,z6,z5]),(0,[z0,z1,z1030,z2,z6,z5]),(0,[z0,z105,z3,z6,z5,z140]),(0,[z0,z2,z293,z20,z12,z5])],[(0,[z210,z1,z2,z3,z809,z5]),(0,[z0,z1,z2,z3,z6,z737]),(0,[z0,z1,z2,z12,z478,z5]),(0,[z1031,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z1032]),(0,[z0,z1,z2,z74,z6,z389]),(0,[z0,z1,z2,z3,z1033,z5])],[(0,[z0,z1,z2,z3,z1022,z5]),(0,[z0,z1,z2,z760,z20,z5]),(0,[z0,z135,z2,z20,z6,z5]),(0,[z0,z1,z2,z144,z3,z5])],[(0,[z0,z1,z2,z3,z1034,z5]),(0,[z0,z1,z2,z874,z6,z5]),(0,[z89,z415,z0,z1,z6,z164]),(0,[z0,z1,z2,z3,z5,z781])],[(0,[z0,z1035,z2,z3,z6,z5]),(0,[z145,z0,z1,z2,z39,z61])],[(0,[z531,z1,z2,z3,z174,z5])],[(0,[z0,z2,z12,z654,z6,z5]),(0,[z0,z1,z2,z1036,z3,z5]),(0,[z0,z2,z12,z125,z174,z5]),(0,[z0,z1,z712,z3,z6,z5])],[(0,[z0,z2,z293,z3,z12,z5]),(0,[z0,z1,z2,z1037,z6,z5]),(0,[z0,z1,z3,z6,z840,z5]),(0,[z0,z1,z2,z3,z5,z1038])],[(0,[z0,z1,z2,z1039,z6,z5]),(0,[z0,z161,z2,z20,z6,z5]),(0,[z21,z0,z1,z2,z3,z489]),(0,[z21,z0,z135,z2,z3,z5]),(0,[z0,z1,z2,z6,z234,z607]),(0,[z0,z1,z2,z1040,z6,z5]),(0,[z145,z0,z2,z290,z6,z5])]],
   [[(0,[z0,z1,z2,z3,z1041,z5]),(0,[z0,z135,z2,z3,z6,z5]),(0,[z0,z1,z2,z409,z6,z234]),(0,[z0,z1,z2,z137,z3,z5])],[(0,[z0,z2,z565,z12,z6,z5]),(0,[z91,z0,z1,z2,z6,z5]),(0,[z0,z246,z2,z6,z234,z5]),(0,[z1,z2,z77,z783,z6,z5]),(0,[z1,z2,z3,z6,z5,z737]),(0,[z0,z1,z2,z3,z1042,z5]),(0,[z0,z1,z2,z1043,z3,z5])],[(0,[z0,z2,z12,z6,z192,z5]),(0,[z1044,z0,z1,z2,z6,z5]),(0,[z0,z1,z743,z3,z6,z5])],[(0,[z0,z1,z2,z3,z1045,z5]),(0,[z210,z1,z2,z197,z361,z5]),(0,[z798,z1,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z72,z5]),(0,[z0,z161,z2,z224,z6,z5])],[],[(0,[z0,z1046,z2,z3,z6,z5]),(0,[z0,z1,z2,z403,z73,z5]),(0,[z0,z1,z621,z274,z6,z5]),(0,[z0,z2,z276,z6,z149,z5]),(0,[z0,z1,z2,z889,z6,z5])],[(0,[z68,z0,z2,z3,z6,z100]),(0,[z0,z1,z2,z1047,z6,z5]),(0,[z0,z161,z2,z3,z6,z5])],[(0,[z0,z1,z2,z3,z1048,z5]),(0,[z0,z1,z2,z3,z1049,z5]),(0,[z29,z1,z2,z12,z6,z103]),(0,[z67,z0,z2,z1027,z6,z5]),(0,[z68,z0,z2,z3,z6,z623]),(0,[z0,z1,z95,z6,z840,z5])],[(0,[z0,z1,z2,z12,z1050,z5]),(0,[z184,z0,z2,z983,z6,z5])],[],[(0,[z0,z1,z2,z1051,z6,z5]),(0,[z0,z2,z12,z6,z5,z115]),(0,[z1,z2,z6,z5,z249,z492])],[(0,[z0,z132,z2,z12,z6,z5]),(0,[z29,z1,z2,z3,z39,z103])],[(0,[z0,z1,z2,z1052,z6,z5]),(0,[z34,z0,z2,z267,z6,z5])],[(0,[z0,z583,z2,z12,z6,z5]),(0,[z0,z797,z2,z3,z6,z5]),(0,[z0,z1,z2,z1053,z6,z5]),(0,[z0,z1,z2,z3,z897,z5]),(0,[z0,z1,z2,z20,z1054,z5]),(0,[z0,z1,z2,z1055,z3,z5])],[(0,[z585,z9,z2,z3,z6,z5]),(0,[z0,z1056,z2,z3,z6,z5]),(0,[z0,z2,z591,z12,z6,z5]),(0,[z0,z1,z2,z1057,z6,z5]),(0,[z0,z98,z469,z3,z6,z5]),(0,[z0,z1,z2,z3,z1058,z5]),(0,[z0,z1,z2,z301,z20,z5]),(0,[z21,z0,z1,z2,z146,z5])],[(0,[z1059,z0,z1,z2,z3,z6]),(0,[z764,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z5,z1060])]],
   [[(0,[z0,z1,z2,z3,z1061,z5]),(0,[z0,z1,z2,z1062,z6,z5]),(0,[z29,z1,z58,z3,z6,z103]),(0,[z0,z1,z2,z3,z1063,z5]),(0,[z49,z0,z1,z2,z3,z5]),(0,[z0,z2,z3,z792,z189,z5]),(0,[z337,z21,z0,z2,z3,z5]),(0,[z21,z0,z1064,z2,z3,z5])],[(0,[z25,z1,z2,z3,z6,z319]),(0,[z0,z2,z3,z204,z5,z115]),(0,[z21,z0,z1,z2,z409,z3]),(0,[z88,z0,z1,z2,z146,z5])],[(0,[z0,z1,z2,z1065,z3,z5]),(0,[z0,z1,z2,z6,z1066,z5])],[(0,[z0,z1,z2,z1067,z3,z5]),(0,[z29,z530,z1,z2,z3,z103]),(0,[z0,z1,z2,z12,z387,z5]),(0,[z0,z1,z2,z3,z1068,z5]),(0,[z34,z21,z0,z2,z20,z5]),(0,[z0,z2,z6,z5,z249,z84]),(0,[z0,z1,z2,z1069,z6,z5])],[(0,[z0,z1,z2,z3,z1054,z5]),(0,[z428,z415,z0,z2,z6,z5]),(0,[z21,z0,z1,z2,z854,z5])],[(0,[z0,z1,z2,z3,z5,z1070])],[(0,[z63,z0,z1,z6,z13,z5]),(0,[z21,z145,z0,z1,z2,z61])],[(0,[z1071,z1,z2,z3,z6,z5]),(0,[z68,z0,z2,z3,z54,z86]),(0,[z0,z107,z588,z2,z6,z5]),(0,[z0,z107,z1,z2,z137,z5])],[(0,[z0,z1,z2,z20,z575,z5]),(0,[z127,z1,z2,z177,z6,z5]),(0,[z0,z1,z2,z12,z258,z5]),(0,[z0,z335,z2,z20,z6,z5]),(0,[z106,z21,z1,z2,z3,z5])],[(0,[z1072,z0,z1,z3,z6,z5]),(0,[z21,z0,z1,z2,z276,z5]),(0,[z0,z1,z2,z245,z402,z5])],[(0,[z0,z687,z2,z12,z6,z5]),(0,[z0,z2,z12,z6,z278,z5]),(0,[z0,z1,z2,z509,z6,z5]),(0,[z0,z1073,z2,z3,z6,z5]),(0,[z0,z1,z2,z922,z6,z5])],[(0,[z32,z52,z2,z3,z575,z5]),(0,[z106,z1,z24,z3,z6,z5]),(0,[z0,z1,z2,z409,z6,z47]),(0,[z618,z0,z2,z12,z6,z5]),(0,[z0,z1,z2,z6,z234,z767])],[(0,[z0,z1,z2,z3,z1074,z5])],[(0,[z0,z1,z2,z1075,z6,z5]),(0,[z1076,z0,z1,z2,z6,z5])],[(0,[z0,z357,z1,z2,z15,z5]),(0,[z0,z1,z2,z15,z742,z5])],[(0,[z0,z1,z2,z3,z575,z5]),(0,[z0,z1,z2,z3,z1077,z5]),(0,[z0,z1,z2,z11,z123,z5]),(0,[z0,z1,z2,z178,z39,z5]),(0,[z145,z0,z1,z2,z283,z61])]],
   [[(0,[z860,z52,z2,z3,z6,z5]),(0,[z0,z1078,z2,z3,z6,z5]),(0,[z211,z0,z530,z1,z3,z5]),(0,[z415,z0,z1,z2,z39,z5])],[(0,[z0,z1,z2,z1079,z6,z5]),(0,[z0,z1,z2,z3,z1080,z5])],[(0,[z0,z2,z12,z299,z6,z5]),(0,[z0,z390,z2,z12,z6,z5])],[(0,[z1081,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z1082,z6,z5]),(0,[z0,z1,z2,z1083,z6,z5]),(0,[z0,z1,z2,z3,z1084,z5]),(0,[z183,z0,z334,z3,z6,z5]),(0,[z0,z1085,z1,z2,z6,z5])],[(0,[z308,z0,z2,z12,z6,z5]),(0,[z1,z2,z3,z783,z6,z5])],[(0,[z0,z1,z2,z1086,z6,z5])],[(0,[z0,z1,z2,z3,z1087,z5]),(0,[z0,z1,z2,z22,z6,z5])],[(0,[z21,z0,z9,z2,z12,z5]),(0,[z0,z588,z2,z12,z6,z5]),(0,[z484,z0,z1,z16,z3,z5]),(0,[z0,z1,z2,z1088,z6,z5]),(0,[z89,z1,z3,z6,z492,z164]),(0,[z0,z1,z2,z39,z5,z964])],[(0,[z153,z150,z1,z2,z3,z5]),(0,[z0,z1,z12,z6,z5,z236])],[(0,[z21,z0,z1,z2,z20,z5]),(0,[z0,z161,z2,z6,z5,z61])],[(0,[z0,z1,z1089,z3,z6,z5]),(0,[z1090,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z1091,z5]),(0,[z1024,z1,z2,z3,z6,z5]),(0,[z0,z1,z294,z16,z3,z5]),(0,[z89,z428,z0,z3,z6,z164])],[(0,[z564,z21,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z1092,z5]),(0,[z337,z0,z2,z12,z6,z5]),(0,[z0,z588,z2,z3,z39,z5]),(0,[z0,z1,z2,z1093,z6,z5])],[(0,[z184,z0,z2,z346,z12,z5]),(0,[z0,z2,z20,z763,z6,z5]),(0,[z179,z1,z2,z3,z39,z5]),(0,[z0,z161,z2,z74,z6,z5])],[(0,[z0,z1,z2,z3,z1094,z5])],[(0,[z0,z2,z1095,z3,z6,z5]),(0,[z0,z1,z2,z6,z5,z1096]),(0,[z0,z1,z2,z1097,z6,z5]),(0,[z0,z1,z2,z983,z6,z5]),(0,[z505,z0,z2,z12,z6,z5])],[(0,[z0,z1,z3,z204,z5,z236]),(0,[z337,z0,z2,z3,z39,z5])]],
   [[(0,[z0,z1,z2,z1098,z6,z5]),(0,[z0,z1,z2,z20,z117,z5]),(0,[z0,z313,z2,z12,z6,z5]),(0,[z0,z2,z12,z6,z5,z343]),(0,[z0,z2,z3,z125,z792,z5]),(0,[z0,z1,z1099,z2,z3,z5])],[(0,[z63,z0,z1,z13,z39,z5]),(0,[z21,z0,z1,z2,z1100,z5])],[(0,[z0,z1,z2,z1101,z6,z5]),(0,[z0,z1,z2,z1102,z6,z5]),(0,[z0,z1,z2,z144,z1103,z5])],[(0,[z0,z1,z2,z6,z5,z1104]),(0,[z0,z2,z20,z12,z6,z5]),(0,[z21,z0,z1,z2,z20,z151]),(0,[z0,z1,z2,z955,z6,z5]),(0,[z0,z1,z2,z1105,z6,z5]),(1,[z0,z1,z3,z6,z893])],[(0,[z0,z1,z2,z3,z5,z1106])],[(0,[z0,z1,z2,z3,z6,z1107]),(0,[z90,z1,z24,z20,z6,z5]),(0,[z198,z0,z2,z12,z6,z5]),(0,[z106,z1,z2,z20,z6,z5])],[(0,[z32,z52,z2,z20,z6,z5]),(0,[z0,z1,z94,z702,z6,z5])],[(0,[z0,z1,z2,z3,z117,z5]),(0,[z116,z0,z334,z20,z6,z5]),(0,[z0,z98,z105,z12,z6,z5]),(0,[z64,z0,z1,z16,z12,z5]),(0,[z0,z2,z20,z180,z6,z5]),(0,[z1108,z0,z1,z2,z6,z5]),(0,[z21,z0,z1,z2,z3,z547])],[(0,[z0,z52,z2,z12,z6,z5]),(0,[z127,z0,z1,z2,z258,z5]),(1,[z1,z2,z3,z809,z5]),(0,[z0,z1,z1109,z3,z6,z5]),(0,[z0,z1,z2,z219,z73,z5])],[(0,[z0,z1,z2,z12,z1110,z5]),(0,[z68,z0,z2,z20,z6,z86]),(0,[z0,z1,z2,z3,z1018,z5]),(0,[z0,z1,z94,z95,z6,z5]),(0,[z0,z2,z6,z5,z824,z84]),(0,[z0,z1,z2,z742,z73,z5])],[(0,[z0,z1111,z2,z3,z6,z5]),(0,[z0,z1,z2,z267,z39,z5]),(0,[z0,z2,z12,z6,z367,z5])],[(0,[z0,z98,z105,z3,z39,z5]),(0,[z0,z2,z409,z3,z6,z149]),(0,[z415,z1,z2,z6,z5,z492])],[(0,[z90,z1,z24,z3,z6,z5]),(0,[z106,z1,z2,z3,z6,z5]),(0,[z21,z91,z0,z1,z2,z5]),(0,[z21,z0,z225,z2,z3,z5]),(0,[z187,z0,z161,z2,z6,z5]),(0,[z21,z0,z1,z2,z5,z102]),(0,[z21,z0,z1,z2,z59,z5])],[(0,[z32,z52,z2,z3,z6,z5]),(0,[z1112,z0,z1,z2,z6,z5]),(0,[z0,z1,z2,z65,z258,z5])],[(0,[z0,z684,z2,z12,z6,z5]),(0,[z0,z1,z2,z387,z1113,z5]),(0,[z116,z0,z334,z3,z6,z5]),(0,[z0,z1,z2,z72,z6,z5])],[(0,[z29,z67,z2,z3,z6,z103])]],
   [[(0,[z0,z1,z2,z6,z1114,z5]),(0,[z1115,z1,z2,z12,z6,z5]),(0,[z0,z2,z690,z12,z6,z5]),(0,[z68,z0,z2,z3,z6,z86]),(0,[z0,z1,z2,z301,z5,z249]),(0,[z0,z1116,z1,z2,z6,z5]),(0,[z732,z0,z2,z3,z6,z5])],[(0,[z0,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z1117,z6,z5]),(0,[z0,z2,z206,z12,z6,z5]),(0,[z0,z1,z2,z3,z1118,z5]),(0,[z0,z1119,z2,z3,z39,z5])],[(0,[z0,z2,z293,z12,z6,z5]),(0,[z0,z1,z1120,z2,z6,z5])],[(0,[z0,z1,z2,z3,z1121,z5]),(0,[z0,z225,z2,z3,z10,z5])],[(0,[z0,z1,z2,z3,z1122,z5]),(0,[z0,z1,z2,z3,z39,z592]),(0,[z0,z530,z1,z2,z12,z5]),(0,[z0,z1,z2,z1123,z3,z5]),(0,[z0,z1,z621,z2,z258,z5])],[(0,[z0,z2,z334,z11,z6,z5]),(0,[z21,z0,z1,z2,z3,z39])],[(0,[z0,z1,z2,z1124,z6,z5]),(0,[z0,z331,z2,z12,z6,z5]),(0,[z0,z1,z2,z1125,z6,z5])],[(0,[z34,z0,z2,z66,z6,z5]),(0,[z127,z246,z2,z78,z6,z5]),(0,[z0,z1,z717,z3,z6,z5]),(0,[z0,z1,z2,z1126,z6,z5])],[(0,[z0,z1,z2,z1010,z6,z5]),(0,[z21,z0,z1,z2,z22,z5]),(0,[z64,z0,z1,z820,z3,z5])],[(0,[z279,z1,z2,z3,z197,z5]),(0,[z0,z1,z2,z20,z395,z5]),(0,[z0,z250,z1,z2,z146,z5])],[(0,[z0,z1,z2,z315,z39,z5]),(0,[z0,z1,z3,z829,z6,z5]),(0,[z21,z179,z1,z2,z3,z5]),(0,[z0,z1,z2,z6,z5,z1127])],[(0,[z67,z0,z2,z20,z6,z5])],[(0,[z32,z860,z2,z3,z6,z5]),(0,[z0,z1128,z2,z3,z6,z5])],[(1,[z0,z1,z6,z840,z5]),(0,[z89,z0,z1,z301,z3,z164])],[(0,[z0,z1,z1129,z3,z6,z5]),(0,[z0,z1,z2,z1130,z6,z5]),(0,[z0,z1,z2,z20,z144,z5])],[(0,[z0,z1,z2,z3,z1131,z5]),(0,[z0,z1,z2,z808,z6,z5])]],
   [[(0,[z90,z91,z1,z24,z6,z5]),(0,[z67,z345,z0,z2,z6,z5]),(0,[z787,z0,z1,z2,z20,z5]),(0,[z0,z1,z2,z3,z395,z5])],[(0,[z0,z1,z1132,z3,z6,z5]),(0,[z0,z357,z1,z2,z346,z5]),(0,[z0,z1,z2,z224,z258,z5])],[(0,[z67,z0,z2,z3,z6,z5]),(0,[z1,z2,z3,z6,z319,z665]),(0,[z25,z1,z58,z3,z6,z5]),(0,[z1133,z0,z1,z2,z6,z5]),(0,[z0,z1,z2,z121,z491,z5])],[(0,[z0,z1,z2,z1134,z6,z5]),(0,[z1,z2,z862,z3,z6,z5]),(0,[z0,z1,z956,z2,z6,z5]),(0,[z345,z0,z1,z2,z39,z5])],[(0,[z0,z1,z2,z870,z3,z5]),(0,[z0,z230,z816,z2,z6,z5]),(0,[z0,z1,z2,z3,z6,z893]),(0,[z0,z1116,z1,z2,z144,z5])],[(0,[z0,z225,z2,z20,z6,z5]),(0,[z0,z1,z2,z3,z1135,z5]),(0,[z1,z2,z3,z6,z5,z1136]),(0,[z0,z1,z2,z206,z6,z5]),(0,[z0,z2,z59,z12,z6,z5])],[(0,[z1137,z0,z1,z3,z6,z5]),(0,[z0,z1,z2,z1100,z6,z5])],[(0,[z0,z1,z2,z3,z1138,z5]),(0,[z0,z246,z2,z3,z241,z5]),(0,[z21,z67,z0,z2,z3,z5]),(0,[z0,z98,z2,z12,z39,z5]),(0,[z0,z1,z2,z178,z6,z5]),(0,[z68,z49,z0,z2,z3,z86])],[(0,[z0,z1,z1139,z2,z6,z5]),(0,[z89,z0,z1,z3,z6,z420]),(0,[z21,z0,z1,z2,z3,z142]),(0,[z21,z0,z1,z2,z936,z5]),(0,[z0,z1,z2,z219,z39,z5])],[(0,[z0,z1,z2,z3,z1140,z5]),(0,[z21,z0,z1,z2,z3,z316]),(0,[z669,z1,z2,z77,z6,z5]),(0,[z29,z211,z1,z3,z6,z103]),(0,[z0,z105,z712,z3,z6,z5]),(0,[z0,z1,z2,z20,z754,z5])],[(0,[z1141,z0,z1,z3,z6,z5]),(0,[z0,z1,z2,z3,z1142,z5]),(0,[z1143,z0,z1,z2,z6,z5]),(0,[z643,z1,z2,z3,z197,z5])],[(0,[z0,z1144,z2,z3,z6,z5]),(0,[z0,z2,z1145,z3,z6,z5]),(0,[z0,z1,z2,z1146,z6,z5]),(0,[z21,z0,z1,z2,z5,z249]),(0,[z21,z0,z1,z2,z146,z151])],[(0,[z0,z225,z2,z3,z6,z5]),(0,[z0,z1,z2,z754,z6,z5])],[(0,[z0,z1,z2,z3,z5,z1147]),(0,[z0,z1,z2,z3,z1148,z5]),(0,[z0,z92,z1,z2,z6,z5]),(0,[z0,z1,z2,z1149,z6,z5]),(0,[z179,z1,z2,z20,z6,z5]),(0,[z0,z2,z3,z1150,z6,z5])],[(0,[z1,z30,z3,z6,z5,z570]),(0,[z127,z1,z2,z78,z241,z5]),(0,[z0,z1,z2,z3,z5,z1151]),(0,[z0,z1,z2,z3,z1152,z5]),(0,[z0,z1,z2,z20,z261,z5]),(0,[z0,z1,z1153,z2,z3,z5])],[(0,[z21,z0,z246,z2,z3,z5]),(0,[z0,z1,z2,z3,z348,z39]),(0,[z0,z1,z2,z16,z146,z5])]],
   [[(0,[z91,z0,z1,z2,z1148,z5]),(0,[z0,z1,z2,z537,z39,z5]),(0,[z0,z1,z2,z258,z5,z61]),(0,[z21,z0,z1,z2,z878,z5])],[(0,[z0,z1,z275,z20,z126,z5])],[(0,[z0,z1154,z1,z2,z3,z5]),(0,[z29,z1,z3,z6,z236,z103]),(0,[z29,z21,z1,z2,z3,z103]),(0,[z0,z1,z2,z204,z5,z102]),(0,[z25,z1,z2,z3,z387,z319]),(0,[z0,z120,z2,z20,z6,z149])],[(0,[z90,z21,z1,z24,z3,z5]),(0,[z0,z1,z2,z20,z1155,z5]),(0,[z0,z1,z2,z1011,z6,z5])],[(0,[z0,z1,z2,z3,z1156,z5]),(0,[z187,z1,z2,z6,z557,z5]),(0,[z0,z159,z2,z12,z6,z5]),(0,[z1157,z0,z2,z3,z6,z5])],[(0,[z0,z2,z122,z12,z6,z5]),(0,[z0,z2,z12,z197,z125,z5]),(0,[z0,z1,z2,z6,z5,z1158]),(0,[z0,z1,z2,z12,z6,z1159]),(0,[z505,z0,z2,z3,z189,z5]),(0,[z0,z1,z2,z3,z261,z5])],[(0,[z0,z1,z2,z108,z33,z5]),(0,[z8,z9,z2,z12,z6,z5]),(0,[z184,z0,z280,z2,z3,z5]),(0,[z0,z1,z2,z3,z1160,z5]),(0,[z0,z1,z2,z413,z74,z234])],[(0,[z0,z1,z2,z1161,z6,z5]),(0,[z1,z2,z301,z3,z5,z492])],[(0,[z0,z1,z2,z3,z6,z1162]),(0,[z0,z1163,z2,z3,z6,z5]),(0,[z1164,z0,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z5,z1165]),(0,[z0,z2,z12,z6,z473,z5])],[(0,[z0,z120,z2,z3,z6,z149])],[(0,[z0,z1,z2,z11,z39,z5]),(0,[z0,z1,z2,z3,z1155,z5])],[(0,[z0,z1,z2,z1166,z6,z5]),(0,[z1167,z0,z1,z2,z6,z5])],[],[(0,[z1,z30,z58,z3,z6,z5]),(0,[z0,z2,z3,z6,z5,z1168])],[(0,[z1031,z0,z1,z2,z12,z6]),(0,[z0,z1,z2,z6,z840,z5])],[(0,[z1169,z0,z1,z2,z3,z5]),(1,[z860,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z5,z1170]),(0,[z0,z1,z2,z144,z12,z5]),(0,[z0,z2,z290,z3,z6,z5])]],
   [[(0,[z0,z1,z2,z152,z33,z5]),(0,[z0,z1,z2,z20,z478,z5]),(0,[z0,z2,z301,z3,z5,z84])],[(0,[z0,z1,z2,z3,z1171,z5]),(0,[z1,z2,z3,z6,z5,z873]),(0,[z0,z1,z2,z39,z5,z1127])],[(0,[z0,z1,z2,z1172,z6,z5]),(0,[z1173,z0,z2,z3,z6,z5]),(0,[z0,z1,z2,z74,z6,z455]),(0,[z768,z0,z2,z6,z5,z84])],[(0,[z0,z1,z2,z6,z1174,z5]),(0,[z0,z2,z12,z503,z6,z5])],[(0,[z0,z135,z2,z267,z6,z5]),(0,[z1175,z0,z1,z2,z3,z5]),(0,[z428,z2,z3,z6,z5,z492])],[(0,[z0,z2,z108,z6,z149,z5]),(0,[z0,z1,z2,z66,z39,z5]),(0,[z0,z1,z2,z3,z5,z1176]),(0,[z0,z1,z2,z15,z22,z5])],[(0,[z0,z1,z2,z3,z1177,z5]),(0,[z0,z1,z2,z137,z12,z5]),(0,[z21,z0,z1,z2,z3,z75]),(0,[z21,z0,z2,z3,z5,z84]),(0,[z145,z0,z1,z2,z6,z61])],[(0,[z57,z0,z2,z20,z6,z5]),(0,[z0,z797,z2,z197,z6,z5]),(0,[z116,z0,z334,z3,z117,z5]),(0,[z34,z0,z2,z59,z6,z5]),(0,[z0,z1,z2,z3,z478,z5]),(0,[z0,z1,z2,z3,z1178,z5]),(0,[z0,z1,z94,z6,z840,z5])],[(0,[z0,z1,z2,z1179,z6,z5]),(0,[z0,z439,z2,z3,z472,z5]),(0,[z392,z0,z1,z3,z5,z516])],[(0,[z0,z1,z2,z3,z1180,z5]),(0,[z0,z135,z2,z3,z478,z5]),(0,[z0,z1,z2,z742,z65,z5]),(0,[z0,z1119,z2,z3,z6,z5])],[(0,[z21,z0,z1,z2,z291,z5]),(0,[z21,z0,z1,z2,z370,z5]),(0,[z0,z1,z2,z398,z146,z5])],[(0,[z0,z1,z2,z1181,z6,z5]),(0,[z1182,z1,z2,z3,z6,z5]),(0,[z1183,z0,z1,z2,z3,z5])],[(0,[z345,z0,z2,z6,z5,z115]),(0,[z0,z1,z2,z22,z258,z5])],[(0,[z0,z1,z94,z2,z10,z5]),(0,[z0,z1,z2,z1184,z6,z5]),(0,[z21,z0,z46,z2,z12,z5])],[(0,[z0,z1,z2,z3,z1185,z5]),(0,[z0,z1,z2,z3,z1186,z5]),(0,[z0,z1,z2,z3,z1187,z5]),(0,[z0,z2,z3,z6,z5,z1188]),(0,[z428,z0,z2,z301,z3,z5])],[(0,[z21,z0,z1,z2,z361,z5]),(0,[z0,z1,z2,z361,z39,z5]),(0,[z29,z1,z2,z20,z6,z103]),(0,[z25,z1,z2,z3,z6,z737]),(0,[z0,z2,z224,z12,z6,z5])]],
   [[(0,[z0,z1,z1189,z3,z6,z5])],[(0,[z127,z0,z588,z2,z6,z5]),(0,[z111,z0,z2,z12,z6,z5])],[(0,[z0,z1,z2,z3,z1190,z5]),(0,[z0,z161,z2,z15,z6,z5]),(0,[z21,z1182,z1,z2,z3,z5])],[],[(0,[z0,z1,z23,z3,z6,z615]),(0,[z0,z1,z2,z1191,z3,z5])],[(0,[z68,z0,z2,z11,z6,z5]),(0,[z0,z1,z2,z293,z20,z5]),(0,[z68,z0,z2,z3,z6,z477]),(0,[z0,z1,z2,z945,z6,z5])],[(0,[z29,z1,z2,z3,z6,z103]),(0,[z1192,z1,z2,z3,z6,z5]),(0,[z1193,z1,z2,z3,z6,z5]),(0,[z49,z0,z1,z2,z12,z5])],[(0,[z0,z1194,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z1050,z5])],[(0,[z0,z1,z2,z1195,z6,z5]),(0,[z0,z1196,z2,z3,z6,z5]),(0,[z89,z179,z1,z3,z6,z164])],[(0,[z0,z256,z2,z12,z6,z5]),(0,[z0,z1,z2,z66,z908,z5]),(0,[z0,z1197,z1,z2,z3,z5]),(0,[z0,z2,z20,z12,z258,z5]),(0,[z0,z2,z259,z12,z6,z5]),(0,[z0,z1,z765,z3,z6,z5]),(0,[z21,z0,z1,z2,z219,z39])],[(0,[z1198,z0,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z5,z899]),(0,[z0,z1,z2,z3,z1199,z5])],[(0,[z0,z1,z1200,z2,z6,z5]),(0,[z0,z1,z2,z20,z387,z5]),(0,[z1201,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z1202,z6,z5]),(0,[z0,z1,z2,z1203,z6,z5]),(0,[z0,z107,z1,z2,z5,z271])],[(0,[z0,z1,z2,z1204,z3,z6]),(0,[z0,z1,z2,z241,z73,z5]),(0,[z0,z332,z2,z12,z6,z5]),(0,[z21,z1,z2,z3,z5,z492])],[(0,[z63,z0,z1,z478,z13,z5]),(0,[z0,z1,z2,z3,z39,z580]),(0,[z0,z1,z2,z1205,z6,z5])],[(0,[z0,z1,z2,z1206,z6,z5]),(0,[z1207,z1,z2,z3,z6,z5]),(0,[z0,z1,z124,z3,z126,z5]),(0,[z0,z1,z2,z3,z1208,z5])],[(0,[z0,z1,z2,z3,z809,z5]),(0,[z1209,z0,z1,z58,z6,z5]),(0,[z21,z0,z1,z94,z95,z5])]],
   [[(0,[z0,z1,z2,z3,z1210,z5]),(0,[z1,z1211,z2,z3,z6,z5]),(0,[z0,z1,z2,z20,z258,z5]),(0,[z0,z1,z2,z3,z1212,z5]),(0,[z1213,z0,z2,z3,z6,z5])],[(0,[z0,z1,z2,z3,z1214,z5]),(0,[z0,z1,z817,z12,z6,z5])],[(0,[z0,z1,z1215,z3,z6,z5]),(0,[z0,z1,z2,z3,z387,z5]),(0,[z1216,z0,z1,z2,z6,z5]),(0,[z0,z1,z2,z3,z5,z1217]),(0,[z21,z0,z1,z2,z3,z781])],[(0,[z0,z1218,z1,z2,z6,z5]),(0,[z240,z1,z3,z6,z5,z164]),(0,[z0,z2,z290,z3,z261,z5])],[(0,[z0,z1,z2,z3,z1219,z5]),(0,[z0,z1,z1220,z3,z6,z5]),(0,[z877,z0,z1,z2,z20,z5]),(0,[z184,z0,z1,z2,z146,z5]),(0,[z0,z1,z2,z219,z146,z5])],[(0,[z0,z2,z12,z432,z6,z5]),(0,[z0,z1,z2,z20,z1221,z5]),(0,[z0,z401,z2,z3,z125,z5]),(0,[z0,z588,z2,z95,z6,z5])],[(0,[z0,z1222,z2,z3,z6,z5]),(0,[z0,z1,z2,z1223,z6,z5]),(0,[z0,z1,z2,z12,z217,z5]),(0,[z0,z1,z2,z20,z137,z5])],[(0,[z0,z1,z2,z3,z1224,z5]),(0,[z1225,z0,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z1226,z5]),(0,[z0,z1,z2,z3,z258,z5])],[(0,[z0,z1,z2,z3,z1227,z5])],[(0,[z0,z2,z20,z470,z6,z5]),(0,[z304,z0,z1,z2,z6,z61]),(0,[z68,z0,z2,z178,z6,z86]),(0,[z240,z1,z23,z3,z6,z5]),(0,[z1,z2,z3,z217,z5,z492])],[(0,[z1,z860,z2,z3,z6,z5]),(0,[z0,z1228,z2,z3,z6,z5]),(0,[z0,z1,z2,z1229,z6,z5]),(0,[z21,z0,z2,z3,z5,z115]),(0,[z63,z0,z1,z644,z6,z5]),(0,[z428,z0,z2,z3,z217,z5])],[(0,[z68,z0,z2,z108,z6,z5]),(0,[z187,z0,z1,z2,z258,z5]),(0,[z415,z0,z1,z2,z6,z5]),(0,[z0,z1,z2,z1230,z3,z5]),(0,[z0,z2,z413,z290,z3,z5])],[(0,[z21,z0,z1,z2,z66,z5]),(0,[z0,z1,z2,z1231,z3,z5]),(0,[z0,z92,z1,z2,z15,z5]),(0,[z0,z1,z2,z3,z1221,z5])],[(0,[z240,z1,z2,z12,z6,z5]),(0,[z0,z1,z2,z121,z39,z5])],[(0,[z63,z0,z1,z43,z13,z5]),(0,[z0,z161,z94,z2,z6,z5]),(0,[z0,z1,z2,z137,z73,z5])],[(0,[z90,z240,z1,z3,z6,z5]),(0,[z0,z1,z244,z12,z6,z5]),(0,[z0,z588,z2,z20,z6,z5])]],
   [[(0,[z0,z246,z2,z12,z6,z5]),(0,[z0,z530,z1,z2,z20,z5]),(0,[z386,z0,z2,z12,z6,z5])],[(0,[z21,z0,z1,z2,z152,z5]),(0,[z0,z712,z334,z3,z6,z5]),(0,[z21,z0,z1,z2,z1006,z5]),(0,[z21,z0,z1,z2,z1161,z5])],[(0,[z552,z1,z24,z3,z6,z5]),(0,[z0,z1,z2,z20,z1232,z5]),(0,[z1233,z0,z2,z3,z6,z5])],[(0,[z0,z1,z2,z1234,z6,z5]),(0,[z0,z1,z2,z1235,z6,z5]),(0,[z0,z1,z244,z3,z39,z5]),(0,[z586,z0,z2,z12,z6,z5]),(0,[z0,z613,z2,z12,z6,z5]),(0,[z337,z0,z2,z20,z6,z5]),(0,[z0,z1,z2,z276,z491,z5])],[(0,[z0,z1,z2,z3,z1236,z5]),(0,[z0,z246,z2,z3,z39,z5]),(0,[z0,z530,z1,z3,z5,z236]),(0,[z0,z168,z2,z12,z6,z5]),(0,[z68,z0,z2,z12,z39,z5])],[(0,[z0,z1,z2,z12,z5,z755]),(0,[z0,z1,z2,z258,z5,z228]),(0,[z0,z1,z2,z59,z39,z5])],[(0,[z0,z1,z2,z3,z1237,z5]),(0,[z0,z1,z2,z1238,z6,z5]),(0,[z29,z2,z3,z6,z115,z103]),(0,[z0,z588,z2,z3,z6,z5])],[(0,[z179,z1,z2,z3,z6,z5]),(0,[z0,z2,z334,z12,z39,z5]),(0,[z21,z0,z1,z2,z996,z5]),(0,[z0,z1,z2,z1103,z6,z5])],[(0,[z0,z1,z2,z3,z5,z1239]),(0,[z211,z21,z0,z1,z3,z5]),(0,[z431,z0,z1,z118,z6,z5]),(0,[z0,z1,z2,z6,z5,z1240])],[(0,[z0,z1,z2,z3,z1232,z5]),(0,[z0,z358,z2,z12,z6,z5])],[(0,[z337,z0,z2,z3,z6,z5])],[(0,[z196,z0,z2,z12,z6,z5]),(0,[z127,z1,z2,z78,z39,z5]),(0,[z21,z0,z1,z2,z3,z277]),(0,[z0,z1,z275,z3,z126,z5])],[(0,[z0,z98,z2,z832,z6,z5]),(0,[z0,z1,z2,z1241,z6,z5]),(0,[z89,z0,z1,z3,z217,z164])],[(0,[z8,z9,z2,z3,z39,z5]),(0,[z0,z1,z1242,z2,z6,z5])],[(0,[z658,z0,z2,z12,z6,z5]),(0,[z0,z1,z2,z1243,z3,z5])],[(0,[z0,z98,z105,z20,z6,z5]),(0,[z0,z1,z2,z12,z43,z5]),(0,[z21,z0,z1,z2,z754,z5]),(0,[z0,z1,z2,z1244,z6,z5]),(0,[z0,z1,z2,z413,z3,z5])]],
   [[(0,[z21,z0,z52,z2,z12,z5]),(0,[z91,z0,z740,z2,z6,z5]),(0,[z0,z107,z1,z2,z241,z5]),(0,[z0,z1,z2,z1245,z6,z5]),(0,[z1246,z0,z1,z2,z3,z5]),(0,[z64,z0,z1,z16,z72,z5])],[(0,[z211,z67,z0,z3,z6,z5]),(0,[z0,z1,z2,z12,z5,z54]),(0,[z0,z1,z2,z81,z73,z5])],[(0,[z0,z1,z2,z291,z39,z5]),(0,[z0,z1,z2,z1247,z3,z5])],[(0,[z21,z0,z1,z2,z315,z5]),(0,[z0,z530,z1,z2,z5,z102]),(0,[z0,z2,z1010,z12,z6,z5])],[(0,[z0,z1,z2,z3,z1248,z5]),(0,[z0,z46,z2,z12,z39,z5])],[(0,[z187,z1,z2,z77,z39,z5]),(0,[z0,z1,z2,z267,z6,z5]),(0,[z63,z0,z588,z6,z13,z5]),(0,[z0,z230,z1,z2,z73,z5])],[(0,[z0,z1,z2,z3,z1249,z5]),(0,[z0,z98,z105,z3,z6,z5]),(0,[z0,z2,z12,z6,z5,z40]),(0,[z0,z1,z2,z3,z1250,z5])],[(0,[z91,z0,z1,z2,z1248,z5]),(0,[z0,z1,z2,z12,z241,z5]),(0,[z1,z2,z783,z78,z6,z5]),(0,[z21,z834,z1,z2,z3,z5])],[(0,[z0,z1,z2,z12,z782,z5]),(0,[z0,z1,z2,z3,z1110,z5])],[(0,[z0,z1,z2,z3,z5,z1251]),(0,[z0,z1,z2,z12,z123,z5])],[(0,[z564,z90,z1,z3,z6,z5]),(0,[z0,z193,z2,z12,z6,z5]),(0,[z0,z1,z2,z1123,z12,z5])],[(0,[z21,z0,z1,z2,z12,z39]),(0,[z0,z1,z2,z20,z1252,z5]),(0,[z145,z0,z1,z2,z6,z228]),(0,[z0,z1,z2,z1253,z6,z5]),(0,[z0,z120,z2,z3,z395,z149]),(0,[z0,z1,z3,z6,z893,z164]),(0,[z21,z0,z2,z736,z6,z5])],[(0,[z0,z357,z2,z12,z125,z5])],[(0,[z1,z2,z3,z809,z6,z5]),(0,[z21,z0,z1,z58,z3,z5]),(0,[z0,z1,z2,z370,z123,z5]),(0,[z0,z1,z2,z74,z258,z5])],[(0,[z0,z1,z2,z3,z5,z1254]),(0,[z211,z0,z1,z6,z5,z102]),(0,[z63,z0,z135,z6,z13,z5])],[(0,[z1115,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z1255,z5])]],
   [[],[(0,[z0,z1,z2,z1256,z6,z5]),(0,[z68,z0,z2,z3,z6,z721])],[(0,[z0,z1,z2,z3,z1252,z5]),(0,[z1257,z0,z1,z2,z6,z5]),(0,[z427,z0,z2,z3,z73,z5]),(0,[z21,z0,z1,z2,z3,z347]),(0,[z21,z0,z1,z2,z1062,z5])],[(0,[z0,z1,z2,z108,z39,z5]),(0,[z0,z107,z246,z2,z6,z5]),(0,[z21,z0,z1,z2,z267,z5])],[(0,[z0,z424,z2,z12,z6,z5]),(0,[z184,z0,z2,z3,z641,z5]),(0,[z574,z0,z1,z2,z3,z39]),(0,[z0,z1,z2,z1258,z6,z5]),(0,[z21,z0,z1,z2,z766,z5])],[(0,[z0,z1,z2,z315,z6,z5]),(0,[z52,z2,z194,z12,z6,z5]),(0,[z1259,z0,z1,z2,z6,z5]),(0,[z45,z240,z1,z3,z6,z5]),(0,[z0,z1,z2,z1260,z6,z5]),(0,[z171,z0,z1,z2,z5,z271])],[(0,[z0,z860,z2,z3,z6,z5]),(0,[z0,z1,z2,z3,z1261,z5]),(0,[z885,z1,z2,z12,z6,z5]),(0,[z68,z0,z2,z276,z6,z5])],[(0,[z0,z209,z2,z12,z6,z5]),(0,[z0,z2,z3,z6,z5,z1262]),(0,[z0,z1,z2,z1263,z6,z5]),(0,[z34,z0,z2,z293,z3,z5])],[(0,[z21,z0,z1,z2,z178,z5])],[(0,[z63,z0,z246,z2,z6,z5]),(0,[z1,z58,z3,z6,z5,z103]),(0,[z21,z304,z0,z1,z2,z12]),(0,[z182,z0,z1,z2,z146,z5])],[(0,[z0,z1,z2,z1264,z6,z5])],[(0,[z0,z1,z2,z6,z1265,z5]),(0,[z21,z0,z2,z20,z12,z5]),(0,[z0,z1,z2,z1266,z6,z5]),(0,[z21,z0,z1,z2,z74,z234])],[(0,[z25,z1,z2,z3,z6,z622]),(0,[z1,z2,z3,z6,z319,z737])],[(0,[z0,z1,z2,z152,z39,z5]),(0,[z127,z587,z1,z2,z6,z5]),(0,[z0,z1,z1267,z3,z6,z5])],[(0,[z0,z1,z2,z3,z1268,z5]),(0,[z0,z1,z2,z1269,z6,z5]),(0,[z345,z0,z1,z2,z6,z5]),(0,[z0,z2,z832,z12,z6,z5]),(1,[z0,z1,z2,z754,z5]),(0,[z337,z0,z2,z3,z261,z5])],[(0,[z0,z246,z2,z77,z6,z5]),(0,[z127,z0,z1,z2,z43,z5]),(0,[z34,z0,z2,z763,z6,z5]),(0,[z89,z21,z0,z1,z3,z164])]],
   [[(0,[z0,z1,z2,z3,z1270,z5]),(0,[z1,z2,z3,z6,z5,z492]),(0,[z0,z2,z12,z6,z5,z695]),(0,[z0,z411,z2,z12,z6,z5])],[(0,[z145,z0,z588,z2,z6,z5])],[(0,[z0,z1271,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z6,z1272]),(0,[z0,z1,z2,z3,z1273,z5]),(0,[z0,z98,z2,z12,z6,z5])],[(0,[z0,z1,z94,z154,z6,z5]),(0,[z0,z1,z2,z219,z6,z5])],[(0,[z21,z116,z0,z334,z3,z5]),(0,[z0,z162,z2,z20,z6,z5]),(0,[z106,z2,z3,z6,z5,z84]),(0,[z0,z1,z2,z742,z6,z5])],[(0,[z0,z2,z3,z6,z5,z1274]),(0,[z0,z1,z2,z6,z5,z767]),(0,[z21,z0,z1073,z2,z3,z5])],[(0,[z0,z1,z2,z1275,z6,z5]),(0,[z127,z1,z2,z783,z6,z5]),(0,[z617,z0,z1,z2,z3,z39]),(0,[z0,z1,z2,z74,z234,z39])],[(0,[z0,z2,z3,z6,z1276,z5]),(1,[z0,z2,z3,z6,z721]),(0,[z1,z2,z1277,z3,z6,z5])],[(0,[z0,z1,z2,z3,z1278,z5]),(0,[z0,z1,z3,z6,z349,z312]),(0,[z0,z1,z12,z6,z5,z984]),(0,[z0,z1279,z2,z3,z6,z5]),(0,[z0,z1064,z2,z3,z6,z5]),(0,[z0,z1,z2,z74,z6,z234]),(0,[z0,z2,z74,z290,z6,z234]),(0,[z526,z0,z1,z2,z219,z5])],[(0,[z211,z0,z1,z3,z204,z5]),(0,[z0,z2,z3,z6,z5,z84]),(0,[z183,z0,z1,z6,z13,z5])],[(0,[z0,z1,z1280,z3,z6,z5]),(1,[z0,z2,z736,z6,z5])],[(0,[z0,z1,z2,z537,z6,z5])],[(0,[z1281,z0,z2,z3,z6,z5]),(0,[z325,z0,z2,z3,z5,z40])],[(0,[z0,z1,z2,z6,z1113,z5]),(0,[z1,z2,z12,z6,z991,z5]),(0,[z0,z2,z12,z39,z5,z40]),(0,[z0,z1282,z2,z3,z6,z5])],[(0,[z0,z1,z2,z1283,z6,z5]),(0,[z427,z0,z2,z12,z6,z5]),(0,[z0,z1,z2,z20,z1284,z5]),(0,[z0,z1,z2,z20,z1285,z5]),(0,[z1286,z1,z2,z3,z6,z5]),(0,[z415,z0,z1,z2,z301,z5])],[]],
   [[(0,[z0,z1,z2,z1287,z3,z5]),(0,[z0,z2,z20,z247,z6,z5]),(0,[z0,z1,z2,z985,z20,z5])],[(0,[z0,z1,z2,z1288,z6,z5]),(0,[z0,z1,z2,z1243,z12,z5]),(0,[z21,z0,z1,z2,z418,z5]),(0,[z21,z0,z2,z290,z3,z5])],[(0,[z0,z1,z2,z1289,z6,z5]),(0,[z1,z2,z929,z12,z6,z5]),(0,[z1290,z1,z2,z3,z6,z5]),(0,[z0,z1,z2,z839,z39,z5])],[(0,[z1291,z0,z1,z2,z3,z5]),(0,[z0,z1,z3,z6,z5,z1292]),(0,[z29,z1,z2,z3,z6,z420]),(0,[z0,z2,z494,z12,z6,z5]),(0,[z427,z0,z2,z15,z3,z5])],[(0,[z187,z0,z588,z2,z6,z5]),(0,[z529,z1,z2,z3,z197,z5]),(0,[z0,z2,z1293,z3,z6,z5]),(0,[z0,z2,z497,z12,z6,z5]),(0,[z0,z1,z2,z3,z6,z1159]),(0,[z240,z1,z2,z3,z39,z5])],[(0,[z0,z1,z2,z3,z1284,z5]),(0,[z0,z1,z2,z11,z6,z5]),(0,[z0,z1,z2,z3,z1285,z5]),(0,[z0,z1,z2,z1294,z3,z5]),(0,[z0,z2,z3,z217,z5,z84])],[(0,[z1209,z0,z1,z2,z6,z5]),(0,[z0,z1,z2,z3,z917,z5])],[(0,[z21,z345,z0,z1,z2,z5])],[(0,[z0,z2,z487,z12,z6,z5]),(0,[z183,z0,z1,z6,z26,z5])],[(0,[z0,z1295,z2,z3,z6,z5]),(0,[z0,z1,z2,z6,z1296,z5]),(0,[z0,z1,z2,z3,z1297,z5]),(0,[z0,z1298,z2,z3,z6,z5])],[(0,[z0,z1,z2,z12,z33,z5]),(0,[z0,z1,z2,z1299,z6,z5]),(0,[z0,z1,z2,z12,z204,z5]),(0,[z0,z2,z12,z6,z99,z5]),(0,[z0,z1,z16,z820,z3,z5])],[(0,[z1,z2,z20,z6,z5,z492]),(0,[z0,z48,z2,z3,z792,z5])],[(0,[z0,z1300,z2,z3,z6,z5]),(0,[z0,z1,z2,z1301,z3,z5]),(0,[z0,z1302,z2,z3,z6,z5]),(0,[z21,z0,z1,z2,z3,z269]),(0,[z89,z106,z1,z3,z6,z5]),(0,[z428,z0,z2,z941,z6,z5])],[(0,[z210,z1,z2,z12,z197,z5]),(0,[z67,z0,z530,z2,z3,z5]),(0,[z0,z135,z2,z3,z43,z5]),(0,[z0,z1303,z2,z3,z6,z5]),(0,[z307,z0,z2,z290,z6,z5])],[(0,[z1304,z0,z1,z2,z6,z5]),(0,[z0,z97,z2,z12,z6,z5]),(0,[z0,z1,z2,z276,z39,z5])],[(0,[z211,z0,z1,z12,z6,z5]),(0,[z21,z0,z98,z2,z12,z5]),(0,[z0,z2,z12,z6,z5,z113]),(0,[z0,z852,z2,z3,z39,z5])]],
   [[(0,[z0,z1,z2,z66,z6,z5])],[(0,[z21,z0,z1,z2,z788,z5])],[(0,[z0,z804,z1,z2,z6,z5]),(0,[z0,z2,z290,z6,z73,z5])],[(0,[z211,z0,z1,z3,z39,z5]),(0,[z573,z0,z2,z12,z6,z5]),(0,[z0,z1,z172,z3,z126,z5]),(0,[z0,z1,z2,z413,z219,z5]),(0,[z21,z0,z1,z990,z3,z5])],[(0,[z0,z1,z2,z3,z1305,z5]),(0,[z0,z536,z2,z12,z6,z5]),(0,[z0,z1,z2,z1000,z20,z5]),(0,[z0,z2,z20,z6,z5,z84]),(0,[z0,z816,z2,z3,z6,z5]),(0,[z89,z106,z1,z3,z6,z164]),(0,[z106,z1,z2,z301,z3,z5])],[(0,[z21,z0,z1,z2,z206,z5]),(0,[z0,z1,z2,z3,z1306,z5])],[(0,[z0,z1,z2,z1307,z6,z5]),(0,[z0,z2,z3,z6,z1308,z5]),(0,[z0,z1,z2,z59,z994,z5])],[(0,[z63,z0,z1,z296,z6,z5]),(0,[z0,z2,z12,z6,z149,z5]),(0,[z0,z48,z2,z12,z125,z5]),(0,[z1,z2,z3,z39,z5,z492]),(0,[z0,z1,z2,z245,z73,z5])],[(0,[z0,z2,z12,z156,z6,z5]),(0,[z0,z1,z2,z3,z1309,z5]),(0,[z182,z0,z1,z294,z3,z5])],[(0,[z0,z1,z2,z1310,z6,z5]),(0,[z0,z1,z2,z3,z1311,z5]),(0,[z0,z1,z866,z12,z6,z5]),(0,[z0,z1,z2,z301,z3,z5])],[(0,[z29,z345,z1,z2,z6,z103]),(0,[z49,z0,z1,z2,z1037,z5]),(0,[z0,z1,z2,z137,z146,z5])],[(0,[z0,z1,z2,z108,z6,z5]),(0,[z386,z21,z0,z2,z12,z5]),(0,[z0,z1,z2,z6,z5,z1312])],[(0,[z0,z1,z2,z6,z5,z1313]),(0,[z210,z1,z2,z3,z5,z447]),(0,[z0,z1,z2,z12,z491,z5]),(0,[z0,z1,z2,z20,z5,z707]),(0,[z0,z1,z2,z1314,z6,z5]),(0,[z0,z1,z2,z74,z261,z234])],[(0,[z0,z2,z3,z6,z5,z115]),(0,[z0,z2,z12,z176,z6,z5]),(0,[z1157,z0,z230,z2,z6,z5])],[(0,[z0,z1,z2,z3,z1315,z5]),(0,[z871,z0,z1,z12,z6,z5]),(0,[z586,z21,z0,z2,z12,z5])],[(0,[z0,z1,z2,z1316,z6,z5]),(0,[z0,z1,z2,z293,z258,z5])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 497) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 497).take 499) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 996).take 416) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1412)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [497, 499, 416] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 137).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 137).take 126).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 263).take 142).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 405).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [137, 126, 142, 107] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_nil pcend))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_81711

theorem PEqualNP.Outside.L_meta_81711 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132520 * 2 ^ 32 + 3936937984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132520 * 2 ^ 32 + 3936937984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_81711.solve