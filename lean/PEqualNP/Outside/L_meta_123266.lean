import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123266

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
  Nat.testBit (4007717088 * 2 ^ 32 + 4003514368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x221c2378630dbc34#64 ++ 0x0221c2378630dbc3#64 ++ 0xf63c67f8e71ffc76#64 ++ 0xef63c67f8e71ffc7#64 : BitVec 256),
   (0x42c588bb096385d2#64 ++ 0x042c588bb096385d#64 ++ 0xfbc798ff19e38ffb#64 ++ 0x5fbc798ff19e38ff#64 : BitVec 256),
   (0x1c02d50dbe02de81#64 ++ 0x01c02d50dbe02de8#64 ++ 0x7c07ff1ffe03ff8c#64 ++ 0x77c07ff1ffe03ff8#64 : BitVec 256),
   (0x1d681fc016b40b60#64 ++ 0x91d681fc016b40b6#64 ++ 0xfff81fe01ffc0fff#64 ++ 0x9fff81fe01ffc0ff#64 : BitVec 256),
   (0x8fb7e0001ddb6000#64 ++ 0x48fb7e0001ddb600#64 ++ 0x5fffe0001ffff00f#64 ++ 0xe5fffe0001ffff00#64 : BitVec 256),
   (0xefff7ef6c0000000#64 ++ 0x3efff7ef6c000000#64 ++ 0x6fffffffe0000000#64 ++ 0x06fffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [14, 9]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z1 : W := mkw 0x1d681fc016b40b60 0x91d681fc016b40b6 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z2 : W := mkw 0x221c2378630dbc34 0x0221c2378630dbc3 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z3 : W := mkw 0x42c588bb096385d2 0x042c588bb096385d 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z4 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z5 : W := mkw 0xad7a7ec4c0000000 0x3ad7a7ec4c000000 0x6ff87fe0e0000000 0x06ff87fe0e000000

def z6 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x6fffffffe0000000 0x06fffffffe000000

def z7 : W := mkw 0x6d681ef6c0000000 0x36d681ef6c000000 0x6ff81fffe0000000 0x06ff81fffe000000

def z8 : W := mkw 0x42d5a8bb096ba5d2 0x042d5a8bb096ba5d 0xfffff8ff1fffffff 0xffffff8ff1ffffff

def z9 : W := mkw 0x0002c00da802d481 0x00002c00da802d48 0x0007e01fe003f000 0x60007e01fe003f00

def z10 : W := mkw 0x01680ac000b40160 0x901680ac000b4016 0x83f800e001fc0073 0x883f800e001fc007

def z11 : W := mkw 0x0c02540480000000 0x00c0254048000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z12 : W := mkw 0x8fb7f4049ddb6000 0x48fb7f4049ddb600 0x7fffff1ffffff00f 0xe7fffff1ffffff00

def z13 : W := mkw 0x100081093e02de81 0x0100081093e02de8 0x100000001e03ff8c 0x7100000001e03ff8

def z14 : W := mkw 0x8da3c0001cd24000 0x48da3c0001cd2400 0x09c3800018e00009 0x009c3800018e0000

def z15 : W := mkw 0x0d20000014900000 0x00d2000001490000 0x5ff800001ffc000f 0x85ff800001ffc000

def z16 : W := mkw 0x1d22d50dbe92de81 0x01d22d50dbe92de8 0x7fffff1fffffff8f 0xf7fffff1fffffff8

def z17 : W := mkw 0x20182340620c3824 0x020182340620c382 0x04386700e61c7004 0xa04386700e61c700

def z18 : W := mkw 0x40c18883086201c2 0x040c18883086201c 0x09c3980718e00389 0x109c3980718e0038

def z19 : W := mkw 0x1c00150016000a00 0x01c00150016000a0 0x7c001f001e000f8c 0x17c001f001e000f8

def z20 : W := mkw 0x1d6adfcdbeb6dfe1 0x91d6adfcdbeb6dfe 0xffffffffffffffff 0xffffffffffffffff

def z21 : W := mkw 0x83b5a0001ddb6000 0x483b5a0001ddb600 0x13f800001ffff00f 0xe13f800001ffff00

def z22 : W := mkw 0x1d681fc837bdbf74 0x91d681fc837bdbf7 0xfff81fe01fffffff 0xffff81fe01ffffff

def z23 : W := mkw 0x404008bb002085d2 0x0404008bb002085d 0xa00018ff00000ff0 0x1a00018ff00000ff

def z24 : W := mkw 0x8d32600014986000 0x48d3260001498600 0x04386000061c7004 0xa04386000061c700

def z25 : W := mkw 0x404008b200200152 0x0404008b20020015 0x800000e000000070 0x0800000e00000007

def z26 : W := mkw 0x42c508b200000000 0x042c508b20000000 0x6bc798ff00000000 0x06bc798ff0000000

def z27 : W := mkw 0x30481ff862249f74 0x930481ff862249f7 0xa0001ff8e0000ff0 0x1a0001ff8e0000ff

def z28 : W := mkw 0xe29f6276c0000000 0x2e29f6276c000000 0x663fe7ffe0000000 0x0663fe7ffe000000

def z29 : W := mkw 0x60481ef6c0000000 0x360481ef6c000000 0x20001fffe0000000 0x020001fffe000000

def z30 : W := mkw 0xeffffef6dddb6000 0x7effffef6dddb600 0x7ffffffffffff00f 0xe7ffffffffffff00

def z31 : W := mkw 0x0204803909038490 0x0020480390903849 0xfa0798ff19038ffa 0x5fa0798ff19038ff

def z32 : W := mkw 0x000080092802d481 0x0000080092802d48 0x000000000003f000 0x6000000000003f00

def z33 : W := mkw 0x0040088000200140 0x0004008800020014 0xfbc018e019e00ffb 0x1fbc018e019e00ff

def z34 : W := mkw 0x62d5a8bb696bb5d6 0x062d5a8bb696bb5d 0xfbc7f8fff9e3fffb 0x7fbc7f8fff9e3fff

def z35 : W := mkw 0x5fed9ffb1ff78ff2 0x95fed9ffb1ff78ff 0xffff9fff1fff8fff 0xdffff9fff1fff8ff

def z36 : W := mkw 0x1000010016b40b60 0x81000010016b40b6 0x900000001ffc0fff 0x9900000001ffc0ff

def z37 : W := mkw 0xe2976036c0000000 0x2e2976036c000000 0x0007e01fe0000000 0x00007e01fe000000

def z38 : W := mkw 0xad3a6340769c7824 0x4ad3a6340769c782 0x04386700e61c7004 0xa04386700e61c700

def z39 : W := mkw 0x00000108230dbc34 0x000000108230dbc3 0x90000000071ffc76 0xe90000000071ffc7

def z40 : W := mkw 0x1c025504b6005a01 0x01c025504b6005a0 0x04006700e6007004 0x204006700e600700

def z41 : W := mkw 0x2214203040000000 0x0221420304000000 0x00046018e0000000 0x000046018e000000

def z42 : W := mkw 0x0010200000082000 0x0001020000008200 0x04386000061c7004 0xa04386000061c700

def z43 : W := mkw 0x0000800009430000 0x0000080000943000 0x1000000019e3800b 0x41000000019e3800

def z44 : W := mkw 0xcff7e8bb1dfbe5d2 0x4cff7e8bb1dfbe5d 0xfffff8ff1fffffff 0xffffff8ff1ffffff

def z45 : W := mkw 0xed7a7ef6c0000000 0x3ed7a7ef6c000000 0x24387fffe0000000 0x024387fffe000000

def z46 : W := mkw 0x000080001ddb6000 0x4000080001ddb600 0x100000001ffff00f 0xe100000001ffff00

def z47 : W := mkw 0x0000010822009c00 0x00000010822009c0 0x74046718e603fc04 0x674046718e603fc0

def z48 : W := mkw 0x0000800908028480 0x0000080090802848 0x7807981f18038f88 0x57807981f18038f8

def z49 : W := mkw 0x5ec7dcbf9d63c7d3 0x05ec7dcbf9d63c7d 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z50 : W := mkw 0x10001504a2001a01 0x010001504a2001a0 0x00000700e0000000 0x000000700e000000

def z51 : W := mkw 0xefff7ffee30dbc34 0x3efff7ffee30dbc3 0xffffffffe71ffc76 0xeffffffffe71ffc7

def z52 : W := mkw 0x02142108230dbc34 0x002142108230dbc3 0xd63c6000071ffc76 0xed63c6000071ffc7

def z53 : W := mkw 0xfffffffffeb6dfe1 0xbfffffffffeb6dfe 0xffffffffffffffff 0xffffffffffffffff

def z54 : W := mkw 0xefff7ef6c1610152 0x3efff7ef6c161015 0xefffffffe1e00073 0x0efffffffe1e0007

def z55 : W := mkw 0x1d28174016940a20 0x91d28174016940a2 0x04380700061c0004 0x804380700061c000

def z56 : W := mkw 0x4285803b09438492 0x04285803b0943849 0x0007801f00038000 0x40007801f0003800

def z57 : W := mkw 0xc297e03b094be492 0x4c297e03b094be49 0x0007e01f0003f000 0x60007e01f0003f00

def z58 : W := mkw 0x1000150da2009e81 0x01000150da2009e8 0x20001f1fe0000f80 0x120001f1fe0000f8

def z59 : W := mkw 0x9fb7f50dbfdbfe81 0x49fb7f50dbfdbfe8 0x7fffff1fffffff8f 0xf7fffff1fffffff8

def z60 : W := mkw 0xfffffffffe02de81 0x3fffffffffe02de8 0x7ffffffffe03ff8c 0x77ffffffffe03ff8

def z61 : W := mkw 0x3c0ad77dfe06deb5 0x03c0ad77dfe06deb 0xfc07fffffe03fffc 0x7fc07fffffe03fff

def z62 : W := mkw 0x0285800009430000 0x0028580000943000 0x5bc7800019e3800b 0x45bc7800019e3800

def z63 : W := mkw 0xefff7ef6d4986000 0x7efff7ef6d498600 0x6fffffffe61c7004 0xa6fffffffe61c700

def z64 : W := mkw 0x221c2370630d3834 0x0221c2370630d383 0x863867e0e71c7076 0xa863867e0e71c707

def z65 : W := mkw 0x8fb7740480000000 0x08fb774048000000 0x6fffff1fe0000000 0x06fffff1fe000000

def z66 : W := mkw 0x0d681ec000b40160 0x90d681ec000b4016 0xeff81fe001fc0073 0x8eff81fe001fc007

def z67 : W := mkw 0x221c227040000000 0x0221c22704000000 0x663c67f8e0000000 0x0663c67f8e000000

def z68 : W := mkw 0x1d601c8014b00340 0x91d601c8014b0034 0x09c0180018e00389 0x109c0180018e0038

def z69 : W := mkw 0x3f7c3ff877bdbf74 0x93f7c3ff877bdbf7 0xfffc7ff8ffffffff 0xffffc7ff8fffffff

def z70 : W := mkw 0xefbf7676c0000000 0x3efbf7676c000000 0x043fe71fe0000000 0x0043fe71fe000000

def z71 : W := mkw 0x8fb7e000094b6000 0x48fb7e000094b600 0x4fffe0000003f000 0x64fffe0000003f00

def z72 : W := mkw 0x2018224040000000 0x0201822404000000 0x04386700e0000000 0x004386700e000000

def z73 : W := mkw 0xeffffeffc96385d2 0x3effffeffc96385d 0xfffffffff9e38ffb 0x5fffffffff9e38ff

def z74 : W := mkw 0x2216e03de90bf495 0x02216e03de90bf49 0x0007e01fe003f000 0x60007e01fe003f00

def z75 : W := mkw 0x81a1000000d00000 0x481a1000000d0000 0x01c0000000e00001 0x001c0000000e0000

def z76 : W := mkw 0x0204003801018410 0x0020400380101841 0xf20400f801038c72 0x4f20400f801038c7

def z77 : W := mkw 0x0008034002040820 0x0000803400204082 0xf63807e0071c0c76 0x8f63807e0071c0c7

def z78 : W := mkw 0x3e16f53dff0bfe95 0x03e16f53dff0bfe9 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z79 : W := mkw 0x8da3c0001cd24000 0x48da3c0001cd2400 0x5ffb80001ffc000f 0x85ffb80001ffc000

def z80 : W := mkw 0xa3bd227041dd2034 0x4a3bd227041dd203 0x83f800e001fc0073 0x883f800e001fc007

def z81 : W := mkw 0x1c02d4059c024281 0x01c02d4059c02428 0x5c07f8071e03f38c 0x75c07f8071e03f38

def z82 : W := mkw 0x221c227041092000 0x0221c22704109200 0x763c67f8e71ff006 0xe763c67f8e71ff00

def z83 : W := mkw 0xffffffffff0ffeb5 0x3ffffffffff0ffeb 0xffffffffff1ffffe 0xfffffffffff1ffff

def z84 : W := mkw 0x42c508b201610152 0x042c508b20161015 0xebc798ff01e00073 0x0ebc798ff01e0007

def z85 : W := mkw 0x0204003000000000 0x0020400300000000 0x620400f800000000 0x0620400f80000000

def z86 : W := mkw 0xe3fd2af241d92000 0x7e3fd2af241d9200 0x03f800e001fc0003 0x803f800e001fc000

def z87 : W := mkw 0x0008024000040020 0x0000802400004002 0x823800e0011c0072 0x8823800e0011c007

def z88 : W := mkw 0x9fffffc01fff6b60 0xd9fffffc01fff6b6 0xffffffe01fffffff 0xfffffffe01ffffff

def z89 : W := mkw 0xe3fd2af240000000 0x3e3fd2af24000000 0x03f800e000000000 0x003f800e00000000

def z90 : W := mkw 0x0214200001092000 0x0021420000109200 0x563c6000071ff006 0xe563c6000071ff00

def z91 : W := mkw 0xefff7ef6c1092000 0x3efff7ef6c109200 0x7fffffffe71ff006 0xe7fffffffe71ff00

def z92 : W := mkw 0x8da3400000000000 0x08da340000000000 0x09c3800000000000 0x009c380000000000

def z93 : W := mkw 0x0008034822049c20 0x00008034822049c2 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z94 : W := mkw 0x83b5200001d92000 0x483b5200001d9200 0x57fc600007fff007 0xe57fc600007fff00

def z95 : W := mkw 0x1d681fcdb6b49fe1 0x91d681fcdb6b49fe 0xfff81ffffffc0fff 0x9fff81ffffffc0ff

def z96 : W := mkw 0xefff7efec1018410 0x3efff7efec101841 0xffffffffe1038c72 0x4ffffffffe1038c7

def z97 : W := mkw 0xefff7ffee2049c34 0x3efff7ffee2049c3 0xefffffffe0000c70 0x0efffffffe0000c7

def z98 : W := mkw 0x8d32e0001c9a6000 0x48d32e0001c9a600 0x5c3fe0001e1ff00c 0xe5c3fe0001e1ff00

def z99 : W := mkw 0x3e1ef77dff0ffeb5 0x03e1ef77dff0ffeb 0xfe3fffffff1ffffe 0xffe3fffffff1ffff

def z100 : W := mkw 0xcde35c8680000000 0x3cde35c868000000 0x09c3980700000000 0x009c398070000000

def z101 : W := mkw 0x4285003200000000 0x0428500320000000 0x0007801f00000000 0x00007801f0000000

def z102 : W := mkw 0x0214200000000000 0x0021420000000000 0x463c600000000000 0x0463c60000000000

def z103 : W := mkw 0xafbfe3787fdffc34 0x4afbfe3787fdffc3 0xffffe7f8fffffc7f 0xeffffe7f8fffffc7

def z104 : W := mkw 0x2e1e7674c0000000 0x02e1e7674c000000 0x6e3fffffe0000000 0x06e3fffffe000000

def z105 : W := mkw 0x5fed1ff217f50b72 0x95fed1ff217f50b7 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z106 : W := mkw 0x83b5200000000000 0x083b520000000000 0x03f8000000000000 0x003f800000000000

def z107 : W := mkw 0x221420386109b414 0x0221420386109b41 0x00046018e003f000 0x600046018e003f00

def z108 : W := mkw 0x10481fcda2249fe1 0x910481fcda2249fe 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z109 : W := mkw 0xddeb5fc696b40b60 0xbddeb5fc696b40b6 0xfffb9fe71ffc0fff 0x9fffb9fe71ffc0ff

def z110 : W := mkw 0x100081093f0ffeb5 0x0100081093f0ffeb 0x900000001f1ffffe 0xf900000001f1ffff

def z111 : W := mkw 0x2000003860009414 0x0200000386000941 0x00000018e0000000 0x000000018e000000

def z112 : W := mkw 0x5de19c831cf203c2 0x95de19c831cf203c 0x09c3980718e00389 0x109c3980718e0038

def z113 : W := mkw 0x01680ac000000000 0x101680ac00000000 0x03f800e000000000 0x003f800e00000000

def z114 : W := mkw 0x0000010822009c00 0x00000010822009c0 0x100000000603fc04 0x6100000000603fc0

def z115 : W := mkw 0x11680bc016b40b60 0x911680bc016b40b6 0x93f800e01ffc0fff 0x993f800e01ffc0ff

def z116 : W := mkw 0x50481ffb02248ff2 0x950481ffb02248ff 0xa0001fff00000ff0 0x1a0001fff00000ff

def z117 : W := mkw 0x8fb7e00dbddbf481 0x48fb7e00dbddbf48 0x5fffe01ffffff00f 0xe5fffe01ffffff00

def z118 : W := mkw 0xffff7ffef7bdbf74 0xbffff7ffef7bdbf7 0xffffffffffffffff 0xffffffffffffffff

def z119 : W := mkw 0x1d62dc859cb243c1 0x91d62dc859cb243c 0x09c3980718e00389 0x109c3980718e0038

def z120 : W := mkw 0x237c2bf863bdbd74 0x9237c2bf863bdbd7 0xf7fc67f8e7fffc77 0xef7fc67f8e7fffc7

def z121 : W := mkw 0x0000010022001800 0x0000001002200180 0x04006700e6007004 0x204006700e600700

def z122 : W := mkw 0xe297e03fe802d481 0x2e297e03fe802d48 0x0007e01fe003f000 0x60007e01fe003f00

def z123 : W := mkw 0x0214a0001ddb6000 0x40214a0001ddb600 0x563c60001ffff00f 0xe563c60001ffff00

def z124 : W := mkw 0x8fb7600001d92000 0x48fb7600001d9200 0x4fffe00001fc0003 0x84fffe00001fc000

def z125 : W := mkw 0x0d28164000000000 0x10d2816400000000 0x0438070000000000 0x0043807000000000

def z126 : W := mkw 0x000081092b6fbdf6 0x0000081092b6fbdf 0x900000001fffffff 0xf900000001ffffff

def z127 : W := mkw 0x00008009096385d2 0x000008009096385d 0x9000000019e38ffb 0x59000000019e38ff

def z128 : W := mkw 0x1d6a5fc4b6b45b61 0x91d6a5fc4b6b45b6 0xfff87fe0fffc7fff 0xbfff87fe0fffc7ff

def z129 : W := mkw 0x0c02c00dbc02d481 0x00c02c00dbc02d48 0x5c07e01ffe03f00c 0x65c07e01ffe03f00

def z130 : W := mkw 0xad3a7644c0000000 0x3ad3a7644c000000 0x04386700e0000000 0x004386700e000000

def z131 : W := mkw 0x00000100220c3824 0x000000100220c382 0x00000000061c7004 0xa00000000061c700

def z132 : W := mkw 0x3d783fc076bc3b64 0x93d783fc076bc3b6 0xfff87fe0fffc7fff 0xbfff87fe0fffc7ff

def z133 : W := mkw 0x20081644c0000000 0x320081644c000000 0x00000700e0000000 0x000000700e000000

def z134 : W := mkw 0x83b5200001d92000 0x483b5200001d9200 0x03f8000001fc0003 0x803f8000001fc000

def z135 : W := mkw 0xefff7ef6c1d92000 0x7efff7ef6c1d9200 0x6fffffffe1fc0003 0x86fffffffe1fc000

def z136 : W := mkw 0x4ec7dcbf896385d2 0x04ec7dcbf896385d 0xffc7fffff9e38ffb 0x5ffc7fffff9e38ff

def z137 : W := mkw 0x62dd2bfa630dbc34 0x062dd2bfa630dbc3 0xffffffffe71ffc76 0xeffffffffe71ffc7

def z138 : W := mkw 0x8fb7600014900000 0x08fb760001490000 0x5fffe0001ffc000f 0x85fffe0001ffc000

def z139 : W := mkw 0x0204000001010000 0x0020400000101000 0x5204000001038002 0x4520400000103800

def z140 : W := mkw 0x8f36600015996000 0x48f3660001599600 0x563c6000071ff006 0xe563c6000071ff00

def z141 : W := mkw 0xbd3af74dfe02de81 0x3bd3af74dfe02de8 0x7c3fff1ffe03ff8c 0x77c3fff1ffe03ff8

def z142 : W := mkw 0x1000150002000a00 0x01000150002000a0 0x20001f0000000f80 0x120001f0000000f8

def z143 : W := mkw 0x100081093eb6dfe1 0x8100081093eb6dfe 0x900000001fffffff 0xf900000001ffffff

def z144 : W := mkw 0x0c02c0001c024000 0x00c02c0001c02400 0x5c07e0001e03f00c 0x65c07e0001e03f00

def z145 : W := mkw 0x221420386109b414 0x0221420386109b41 0xf20460f8e103fc72 0x6f20460f8e103fc7

def z146 : W := mkw 0x8295200001492000 0x4829520000149200 0x0000000000000000 0x0000000000000000

def z147 : W := mkw 0x4ec75cb680000000 0x04ec75cb68000000 0x6fc7ffffe0000000 0x06fc7ffffe000000

def z148 : W := mkw 0x0214200001092000 0x0021420000109200 0x02380000011c0002 0x802380000011c000

def z149 : W := mkw 0x221c227040000000 0x0221c22704000000 0x023800e000000000 0x0023800e00000000

def z150 : W := mkw 0x0000800908028480 0x0000080090802848 0x1000000018038f88 0x51000000018038f8

def z151 : W := mkw 0x1c02d40d9c02c681 0x01c02d40d9c02c68 0x7807981f18038f88 0x57807981f18038f8

def z152 : W := mkw 0x8fb7e0091ddbe480 0x48fb7e0091ddbe48 0x7ffff81f1fffff8f 0xf7ffff81f1fffff8

def z153 : W := mkw 0x1000010036005a01 0x01000010036005a0 0x0000000006007004 0x2000000000600700

def z154 : W := mkw 0x10481fc002240b60 0x910481fc002240b6 0xa0001fe000000ff0 0x1a0001fe000000ff

def z155 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0x09c7e00018e3f009 0x609c7e00018e3f00

def z156 : W := mkw 0x000000082109b414 0x0000000082109b41 0x000000000003f000 0x6000000000003f00

def z157 : W := mkw 0x10401c8000200340 0x910401c800020034 0x0000180000000380 0x1000018000000038

def z158 : W := mkw 0xe3ff6af6c0000000 0x3e3ff6af6c000000 0x03ffe0ffe0000000 0x003ffe0ffe000000

def z159 : W := mkw 0x1c02d4059c024281 0x01c02d4059c02428 0x6c07ff1ff8000388 0x16c07ff1ff800038

def z160 : W := mkw 0xcde3dc869cd24000 0x7cde3dc869cd2400 0x09c3980718e00009 0x009c3980718e0000

def z161 : W := mkw 0x8fffeac01dff6160 0xd8fffeac01dff616 0xdfffe0e01ffff07f 0xedfffe0e01ffff07

def z162 : W := mkw 0x221c2270410d2034 0x0221c2270410d203 0xd63c60e0071ff076 0xed63c60e0071ff07

def z163 : W := mkw 0x221c2270410d2034 0x0221c2270410d203 0xe63c67f8e11c0072 0x8e63c67f8e11c007

def z164 : W := mkw 0xeffffef7c86201c2 0x3effffef7c86201c 0x6ffffffff8e00389 0x16ffffffff8e0038

def z165 : W := mkw 0x9d32f50dbe9afe81 0x49d32f50dbe9afe8 0x7c3fff1ffe1fff8c 0xf7c3fff1ffe1fff8

def z166 : W := mkw 0x0000000000000000 0x0000000000000000 0x7800180018000f88 0x17800180018000f8

def z167 : W := mkw 0x62dd2af240000000 0x062dd2af24000000 0x6fffffffe0000000 0x06fffffffe000000

def z168 : W := mkw 0x0d28034016940820 0x00d2803401694082 0xfff807e01ffc0c7f 0x8fff807e01ffc0c7

def z169 : W := mkw 0x221c2278610db434 0x0221c2278610db43 0x823c60f8e11ff072 0xe823c60f8e11ff07

def z170 : W := mkw 0x52c589bb3f63dfd3 0x052c589bb3f63dfd 0xfbc798ff1fe3ffff 0x7fbc798ff1fe3fff

def z171 : W := mkw 0x8297e000094b6000 0x48297e000094b600 0x563fe000071ff006 0xe563fe000071ff00

def z172 : W := mkw 0x40c18883086201c2 0x040c18883086201c 0xfbc398e719e00ffb 0x1fbc398e719e00ff

def z173 : W := mkw 0x0d20000014900000 0x00d2000001490000 0x04380000061c0004 0x804380000061c000

def z174 : W := mkw 0x9d3a7740169c6a20 0xd9d3a7740169c6a2 0x04386700061c7004 0xa04386700061c700

def z175 : W := mkw 0xefb7e036dddb6000 0x6efb7e036dddb600 0x5fffe01ffffff00f 0xe5fffe01ffffff00

def z176 : W := mkw 0x6c4a5ef6c0000000 0x36c4a5ef6c000000 0x6c07ffffe0000000 0x06c07ffffe000000

def z177 : W := mkw 0xee977436c0000000 0x2ee977436c000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z178 : W := mkw 0x1d681ec014b40360 0x91d681ec014b4036 0x8bf818e019fc03fb 0x98bf818e019fc03f

def z179 : W := mkw 0x40c1088200600142 0x040c108820060014 0x01c0000000e00001 0x001c0000000e0000

def z180 : W := mkw 0xffffffffff63dfd3 0x3ffffffffff63dfd 0xffffffffffe3ffff 0x7ffffffffffe3fff

def z181 : W := mkw 0x100081093fdbfe81 0x4100081093fdbfe8 0x100000001fffff8f 0xf100000001fffff8

def z182 : W := mkw 0x221ca3787fdffc34 0x4221ca3787fdffc3 0xf63c67f8fffffc7f 0xef63c67f8fffffc7

def z183 : W := mkw 0x1d28174016b40b60 0x91d28174016b40b6 0x943807001ffc0fff 0x9943807001ffc0ff

def z184 : W := mkw 0x8fb7e0091dfbe5d2 0x48fb7e0091dfbe5d 0xdfffe0001fffffff 0xfdfffe0001ffffff

def z185 : W := mkw 0x1c02d4059c024281 0x01c02d4059c02428 0x0803980718000388 0x1080398071800038

def z186 : W := mkw 0x9fb7f4059ddb6281 0x49fb7f4059ddb628 0x5ffff8071ffff38f 0xf5ffff8071ffff38

def z187 : W := mkw 0x60480af240000000 0x360480af24000000 0x000000e000000000 0x0000000e00000000

def z188 : W := mkw 0x100080011c024281 0x0100080011c02428 0x0000000018000388 0x1000000001800038

def z189 : W := mkw 0x0000010822009c00 0x00000010822009c0 0x20000718e0000c00 0x020000718e0000c0

def z190 : W := mkw 0x8297e000094b6000 0x48297e000094b600 0x0007e0000003f000 0x60007e0000003f00

def z191 : W := mkw 0x5ec7ddbfbf63dfd3 0x05ec7ddbfbf63dfd 0xffc7ffffffe3ffff 0x7ffc7ffffffe3fff

def z192 : W := mkw 0x3c1af74dfe0efea5 0x03c1af74dfe0efea 0x7c3fff1ffe1fff8c 0xf7c3fff1ffe1fff8

def z193 : W := mkw 0xedeb5ef6c0000000 0x3edeb5ef6c000000 0x29c39fffe0000000 0x029c39fffe000000

def z194 : W := mkw 0xad3a7744e20c3824 0x3ad3a7744e20c382 0x04386700e61c7004 0xa04386700e61c700

def z195 : W := mkw 0x1d681fc002240b60 0x91d681fc002240b6 0xeff81fe000000ff0 0x1eff81fe000000ff

def z196 : W := mkw 0x0000000000000000 0x0000000000000000 0x64046718e0000000 0x064046718e000000

def z197 : W := mkw 0x321c237877bdbf74 0x8321c237877bdbf7 0xf63c67f8ffffffff 0xff63c67f8fffffff

def z198 : W := mkw 0x0000000001610152 0x0000000000161015 0x8000000001e00073 0x08000000001e0007

def z199 : W := mkw 0xefff7ef6c0200140 0x3efff7ef6c020014 0xfffffffff9e00ffb 0x1fffffffff9e00ff

def z200 : W := mkw 0x021420380109a410 0x0021420380109a41 0xf63c60f8071ffc76 0xef63c60f8071ffc7

def z201 : W := mkw 0x0120000000900000 0x0012000000090000 0x03f8000001fc0003 0x803f8000001fc000

def z202 : W := mkw 0xffff7ff6d6b40b60 0xbffff7ff6d6b40b6 0xfffffffffffc0fff 0x9fffffffffffc0ff

def z203 : W := mkw 0x42c508b200200140 0x042c508b20020014 0xfbc798ff19e00ffb 0x1fbc798ff19e00ff

def z204 : W := mkw 0x0c02c0091c02c480 0x00c02c0091c02c48 0x7c07f81f1e03ff8c 0x77c07f81f1e03ff8

def z205 : W := mkw 0x404088bb082285d2 0x0404088bb082285d 0xf80798ff18038ff8 0x5f80798ff18038ff

def z206 : W := mkw 0x1c00150016b40b60 0x81c00150016b40b6 0xfc001f001ffc0fff 0x9fc001f001ffc0ff

def z207 : W := mkw 0x237c2af041bd2174 0x9237c2af041bd217 0x83f800e001fc0073 0x883f800e001fc007

def z208 : W := mkw 0x0295a000094b2000 0x00295a000094b200 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z209 : W := mkw 0x1d681fc016b40b60 0x91d681fc016b40b6 0xa4381fe0061c0ff4 0x9a4381fe0061c0ff

def z210 : W := mkw 0xefff7ef6c0b40160 0xbefff7ef6c0b4016 0xefffffffe1fc0073 0x8efffffffe1fc007

def z211 : W := mkw 0x62ddabfb6b6fbdf6 0x062ddabfb6b6fbdf 0xffffffffffffffff 0xffffffffffffffff

def z212 : W := mkw 0x00080348230dbc34 0x000080348230dbc3 0xf63807e0071ffc76 0xef63807e0071ffc7

def z213 : W := mkw 0x42c508b201610152 0x042c508b20161015 0x83c000e001e00073 0x083c000e001e0007

def z214 : W := mkw 0x1c02d50dbeb6dfe1 0x81c02d50dbeb6dfe 0xfc07ff1fffffffff 0xffc07ff1ffffffff

def z215 : W := mkw 0x1f7c3fc017bd2b60 0x91f7c3fc017bd2b6 0xfffc7fe01fffffff 0xffffc7fe01ffffff

def z216 : W := mkw 0x10481fc002240b60 0x910481fc002240b6 0xf6381fe0071c0ff6 0x9f6381fe0071c0ff

def z217 : W := mkw 0x0008034002040820 0x0000803400204082 0x04380700061c0004 0x804380700061c000

def z218 : W := mkw 0x4fed9efb096385d2 0x14fed9efb096385d 0xffff9fff19e38ffb 0x5ffff9fff19e38ff

def z219 : W := mkw 0xe3fd2af2410d2034 0x3e3fd2af2410d203 0x83f800e0011c0072 0x883f800e0011c007

def z220 : W := mkw 0x221ca3796b6fbdf6 0x0221ca3796b6fbdf 0xf63c67f8ffffffff 0xff63c67f8fffffff

def z221 : W := mkw 0x404088bb096385d2 0x0404088bb096385d 0xb00018ff19e38ffb 0x5b00018ff19e38ff

def z222 : W := mkw 0xe3fdaafb496385d2 0x3e3fdaafb496385d 0xfbff98ff19e38ffb 0x5fbff98ff19e38ff

def z223 : W := mkw 0xa0126004c0000000 0x2a0126004c000000 0x00006000e0000000 0x000006000e000000

def z224 : W := mkw 0x3f3c3778779dbe34 0x93f3c3778779dbe3 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z225 : W := mkw 0x00480bc002240960 0x000480bc00224096 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z226 : W := mkw 0x1d681fc016b40b60 0x91d681fc016b40b6 0xa9c01fe018e00ff9 0x1a9c01fe018e00ff

def z227 : W := mkw 0x1c02d50dbfdbfe81 0x41c02d50dbfdbfe8 0x7c07ff1fffffff8f 0xf7c07ff1fffffff8

def z228 : W := mkw 0x0285000001410000 0x0028500000141000 0x03c0000001e00003 0x003c0000001e0000

def z229 : W := mkw 0xffff7ef6d4b00340 0xbffff7ef6d4b0034 0x6ffffffff8e00389 0x16ffffffff8e0038

def z230 : W := mkw 0x1d2ad74dbe96dea1 0x91d2ad74dbe96dea 0x7c3fff1ffe1fff8c 0xf7c3fff1ffe1fff8

def z231 : W := mkw 0x60481ffee2049c34 0x360481ffee2049c3 0xa0001fffe0000c70 0x0a0001fffe0000c7

def z232 : W := mkw 0x0002c10daa02dc81 0x00002c10daa02dc8 0x7407e71fe603fc04 0x67407e71fe603fc0

def z233 : W := mkw 0x1000010016000a00 0x01000010016000a0 0x100000001e000f8c 0x1100000001e000f8

def z234 : W := mkw 0x42c589bb2b639dd2 0x042c589bb2b639dd 0xffc7ffffffe3ffff 0x7ffc7ffffffe3fff

def z235 : W := mkw 0xefff7ef6c10d2034 0x3efff7ef6c10d203 0xefffffffe11c0072 0x8efffffffe11c007

def z236 : W := mkw 0x20182348620cbc24 0x020182348620cbc2 0x743c6718e61ffc04 0xe743c6718e61ffc0

def z237 : W := mkw 0x3d383740769c3a24 0x93d383740769c3a2 0x04386700e61c7004 0xa04386700e61c700

def z238 : W := mkw 0x9d327504b6987a01 0x49d327504b6987a0 0x04386700e61c7004 0xa04386700e61c700

def z239 : W := mkw 0x0008024000000000 0x0000802400000000 0x663807e000000000 0x0663807e00000000

def z240 : W := mkw 0x42c508ba01018410 0x042c508ba0101841 0xfbc798ff01038c72 0x4fbc798ff01038c7

def z241 : W := mkw 0x0c02d4049c024000 0x00c02d4049c02400 0x7c07ff1ffe03f00c 0x67c07ff1ffe03f00

def z242 : W := mkw 0xc3f5a8bb09fba5d2 0x4c3f5a8bb09fba5d 0xfbff98ff19ff8ffb 0xdfbff98ff19ff8ff

def z243 : W := mkw 0x221c2378630dbc34 0x0221c2378630dbc3 0xa00467f8e003fc70 0x6a00467f8e003fc7

def z244 : W := mkw 0x8297e0001ddb6000 0x48297e0001ddb600 0x1007e0001ffff00f 0xe1007e0001ffff00

def z245 : W := mkw 0x221c2370430d2834 0x0221c2370430d283 0xf63807e0071c0c76 0x8f63807e0071c0c7

def z246 : W := mkw 0x1d681fc836b49f60 0x91d681fc836b49f6 0xfffc7ff8ffffffff 0xffffc7ff8fffffff

def z247 : W := mkw 0xafbfe2705ddf6034 0x4afbfe2705ddf603 0xdfffe0e01ffff07f 0xedfffe0e01ffff07

def z248 : W := mkw 0x8ffffec01ddb6000 0x58ffffec01ddb600 0x7fffffe01ffff00f 0xe7fffffe01ffff00

def z249 : W := mkw 0x221c2378630dbc34 0x0221c2378630dbc3 0xa23807f8e11c0c72 0x8a23807f8e11c0c7

def z250 : W := mkw 0x0d6a5ec480000000 0x10d6a5ec48000000 0x6fffffffe0000000 0x06fffffffe000000

def z251 : W := mkw 0x0204013823019c10 0x00204013823019c1 0xf60467f8e703fc76 0x6f60467f8e703fc7

def z252 : W := mkw 0x42c588bb09438492 0x042c588bb0943849 0x6bc798ff00038000 0x46bc798ff0003800

def z253 : W := mkw 0x1d28174016940a20 0x91d28174016940a2 0xf63807e0071c0c76 0x8f63807e0071c0c7

def z254 : W := mkw 0x0214200001092000 0x0021420000109200 0x000460000003f000 0x6000460000003f00

def z255 : W := mkw 0x8da3c0001ddb6000 0x48da3c0001ddb600 0x19c380001ffff00f 0xe19c380001ffff00

def z256 : W := mkw 0x0000000000000000 0x0000000000000000 0x540460000603f004 0x6540460000603f00

def z257 : W := mkw 0xa3bd237863ddbc34 0x4a3bd237863ddbc3 0xf7fc67f8e7fffc77 0xef7fc67f8e7fffc7

def z258 : W := mkw 0x8ff7e8801dfb6140 0x48ff7e8801dfb614 0xfffff8e01fffffff 0xffffff8e01ffffff

def z259 : W := mkw 0x02040138230dbc34 0x002040138230dbc3 0xf20400f8071ffc76 0xef20400f8071ffc7

def z260 : W := mkw 0xdde35c8694b00340 0xbdde35c8694b0034 0x09c3980718e00389 0x109c3980718e0038

def z261 : W := mkw 0x000080001c024000 0x0000080001c02400 0x100000001e03f00c 0x6100000001e03f00

def z262 : W := mkw 0x52cd9ffb0b678ff2 0x952cd9ffb0b678ff 0xfbc79fff19e38ffb 0x5fbc79fff19e38ff

def z263 : W := mkw 0x40c188bb086285d2 0x040c188bb086285d 0xa9c398ff18e00ff9 0x1a9c398ff18e00ff

def z264 : W := mkw 0x2008037862049c34 0x02008037862049c3 0xf40467f8e603fc74 0x6f40467f8e603fc7

def z265 : W := mkw 0x8fb7600000000000 0x08fb760000000000 0x4fffe00000000000 0x04fffe0000000000

def z266 : W := mkw 0x42c588bb096385d2 0x042c588bb096385d 0x09c7981f18e38389 0x509c7981f18e3838

def z267 : W := mkw 0x1d6adfcdbe02de81 0x11d6adfcdbe02de8 0x7ffffffffe03ff8c 0x77ffffffffe03ff8

def z268 : W := mkw 0x00408889082285c0 0x000408889082285c 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z269 : W := mkw 0x01680bc002b40960 0x901680bc002b4096 0xf7f807e007fc0c77 0x8f7f807e007fc0c7

def z270 : W := mkw 0xafb7e0387ddbf414 0x4afb7e0387ddbf41 0x5fffe018fffff00f 0xe5fffe018fffff00

def z271 : W := mkw 0x221420386109b414 0x0221420386109b41 0x563c6018e71ff006 0xe563c6018e71ff00

def z272 : W := mkw 0x62cd1ef6c0000000 0x362cd1ef6c000000 0x6bc79fffe0000000 0x06bc79fffe000000

def z273 : W := mkw 0xad3a7644c0000000 0x3ad3a7644c000000 0x6c3fff1fe0000000 0x06c3fff1fe000000

def z274 : W := mkw 0xefffeaf25ddb6000 0x7efffeaf25ddb600 0x5fffe0e01ffff00f 0xe5fffe0e01ffff00

def z275 : W := mkw 0x2008037862049c34 0x02008037862049c3 0xf63807f8e71c0c76 0x8f63807f8e71c0c7

def z276 : W := mkw 0x000081092a029c80 0x0000081092a029c8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z277 : W := mkw 0xcff7e8b21dfb6152 0x4cff7e8b21dfb615 0xdfffe0e01ffff07f 0xedfffe0e01ffff07

def z278 : W := mkw 0x0c02540480000000 0x00c0254048000000 0x04006700e0000000 0x004006700e000000

def z279 : W := mkw 0x00008000094b6000 0x400008000094b600 0x000000000003f000 0x6000000000003f00

def z280 : W := mkw 0x42c58883096301c2 0x042c58883096301c 0x5bc7980719e3838b 0x55bc7980719e3838

def z281 : W := mkw 0x100081093e02de81 0x0100081093e02de8 0x74046718fe03ff8c 0x774046718fe03ff8

def z282 : W := mkw 0x0204003801018410 0x0020400380101841 0x0004001800038000 0x4000400180003800

def z283 : W := mkw 0x0d681ec000000000 0x10d681ec00000000 0x6ff81fe000000000 0x06ff81fe00000000

def z284 : W := mkw 0x1000150da2009e81 0x01000150da2009e8 0x74047f1fe603ff84 0x774047f1fe603ff8

def z285 : W := mkw 0x02048039096385d2 0x002048039096385d 0xf20400f819e38ffb 0x5f20400f819e38ff

def z286 : W := mkw 0x0285800009430000 0x0028580000943000 0x0007800000038000 0x4000780000003800

def z287 : W := mkw 0x8fb7e1083fdffc34 0x48fb7e1083fdffc3 0xdfffe0001ffffc7f 0xedfffe0001ffffc7

def z288 : W := mkw 0x4287c03fa943d493 0x04287c03fa943d49 0x0007e01fe003f000 0x60007e01fe003f00

def z289 : W := mkw 0x1d28174016940a20 0x91d28174016940a2 0x7c381f001e1c0f8c 0x97c381f001e1c0f8

def z290 : W := mkw 0xeffd3ef240000000 0x3effd3ef24000000 0x6ff81fe000000000 0x06ff81fe00000000

def z291 : W := mkw 0x1d6a5fc496b40b60 0x91d6a5fc496b40b6 0xfffffffffffc0fff 0x9fffffffffffc0ff

def z292 : W := mkw 0x8fb7e0381ddbe410 0x48fb7e0381ddbe41 0xffffe0f81ffffc7f 0xeffffe0f81ffffc7

def z293 : W := mkw 0x8db3e0001cda6000 0x48db3e0001cda600 0x0dfbe0001efc700d 0xa0dfbe0001efc700

def z294 : W := mkw 0xe3fd2af241610152 0x3e3fd2af24161015 0x83f800e001e00073 0x083f800e001e0007

def z295 : W := mkw 0x2008037862049c34 0x02008037862049c3 0xa00007f8e0000c70 0x0a00007f8e0000c7

def z296 : W := mkw 0xe3fd2af240b40160 0xbe3fd2af240b4016 0x83f800e001fc0073 0x883f800e001fc007

def z297 : W := mkw 0x5ec59dbb1f638fd2 0x05ec59dbb1f638fd 0xffc79fff1fe38fff 0x5ffc79fff1fe38ff

def z298 : W := mkw 0x0128024000940020 0x9012802400094002 0x00380000001c0000 0x800380000001c000

def z299 : W := mkw 0x0000000001d92000 0x40000000001d9200 0x0000000001fc0003 0x80000000001fc000

def z300 : W := mkw 0x0000000001092000 0x0000000000109200 0x10000000071ff006 0xe10000000071ff00

def z301 : W := mkw 0x0d22c0001c924000 0x00d22c0001c92400 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z302 : W := mkw 0x9fb7e1093fdbfe81 0x49fb7e1093fdbfe8 0x5fffe0001fffff8f 0xf5fffe0001fffff8

def z303 : W := mkw 0x9fb7f50dbe02de81 0x09fb7f50dbe02de8 0x7fffff1ffe03ff8c 0x77fffff1ffe03ff8

def z304 : W := mkw 0x221c2378630dbc34 0x0221c2378630dbc3 0x923800e0071ffc76 0xe923800e0071ffc7

def z305 : W := mkw 0x021c2340030d2820 0x0021c2340030d282 0xf63c67e0071ffc76 0xef63c67e0071ffc7

def z306 : W := mkw 0x00481ec000000000 0x100481ec00000000 0x20001fe000000000 0x020001fe00000000

def z307 : W := mkw 0x00408889096385d2 0x000408889096385d 0xfbc018e019e38ffb 0x5fbc018e019e38ff

def z308 : W := mkw 0x9fffffcdbfffffe1 0xd9fffffcdbfffffe 0xffffffffffffffff 0xffffffffffffffff

def z309 : W := mkw 0x42c508b201610152 0x042c508b20161015 0xfbc018e019e00ffb 0x1fbc018e019e00ff

def z310 : W := mkw 0x1c02d40dbc02d681 0x01c02d40dbc02d68 0x0807f81ff803f388 0x70807f81ff803f38

def z311 : W := mkw 0x0040088000000000 0x0004008800000000 0x6bc018e000000000 0x06bc018e00000000

def z312 : W := mkw 0xc3f528b201f92152 0x4c3f528b201f9215 0x83f800e001fc0073 0x883f800e001fc007

def z313 : W := mkw 0x0000000800008400 0x0000000080000840 0x7004001800038c00 0x47004001800038c0

def z314 : W := mkw 0x40c1888b086285c2 0x040c1888b086285c 0x79c7981f18e38f89 0x579c7981f18e38f8

def z315 : W := mkw 0x4fe588bb1df385d2 0x04fe588bb1df385d 0xffff98ff1fff8fff 0xdffff98ff1fff8ff

def z316 : W := mkw 0x9debdfc01ef64b60 0xd9debdfc01ef64b6 0xfffb9fe01ffc0fff 0x9fffb9fe01ffc0ff

def z317 : W := mkw 0x1c02d50dbf0ffeb5 0x01c02d50dbf0ffeb 0xfc07ff1fff1ffffe 0xffc07ff1fff1ffff

def z318 : W := mkw 0xcfe7dcbf896385d2 0x3cfe7dcbf896385d 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z319 : W := mkw 0x0f34200015992000 0x00f3420001599200 0x5ffc60001ffff00f 0xe5ffc60001ffff00

def z320 : W := mkw 0x20080378630dbc34 0x020080378630dbc3 0xb00007f8e71ffc76 0xeb00007f8e71ffc7

def z321 : W := mkw 0x1002d50daa02de81 0x01002d50daa02de8 0x2007ff1fe003ff80 0x72007ff1fe003ff8

def z322 : W := mkw 0x42c588bb096385d2 0x042c588bb096385d 0x83c780ff01e38073 0x483c780ff01e3807

def z323 : W := mkw 0x0c00140000000000 0x00c0014000000000 0x6c001f0000000000 0x06c001f000000000

def z324 : W := mkw 0x1d62dd8dbeb2dfc1 0x91d62dd8dbeb2dfc 0x7dc7ff1ffee3ff8d 0x77dc7ff1ffee3ff8

def z325 : W := mkw 0x0d20000000000000 0x00d2000000000000 0x4ff8000000000000 0x04ff800000000000

def z326 : W := mkw 0x0040088000200140 0x0004008800020014 0x09c0180018e00389 0x109c0180018e0038

def z327 : W := mkw 0xcff7e8831dfb61c2 0x4cff7e8831dfb61c 0x5ffff8071ffff38f 0xf5ffff8071ffff38

def z328 : W := mkw 0xefffebfb7ffffdf6 0x4efffebfb7ffffdf 0xffffffffffffffff 0xffffffffffffffff

def z329 : W := mkw 0x221c2270410d2034 0x0221c2270410d203 0x823800e0011c0072 0x8823800e0011c007

def z330 : W := mkw 0x8fb7600015d96000 0x48fb7600015d9600 0x07f8600007fc7007 0xa07f8600007fc700

def z331 : W := mkw 0x5cc3dc879c6243c3 0x05cc3dc879c6243c 0x09c3980718e00389 0x109c3980718e0038

def z332 : W := mkw 0x1d20150016900a00 0x01d20150016900a0 0x7ff81f001ffc0f8f 0x97ff81f001ffc0f8

def z333 : W := mkw 0x70481fffe2009e81 0x370481fffe2009e8 0x20001fffe0000f80 0x120001fffe0000f8

def z334 : W := mkw 0x9ff7fc801dfb6340 0xd9ff7fc801dfb634 0x5ffff8001ffff38f 0xf5ffff8001ffff38

def z335 : W := mkw 0x100081093f63dfd3 0x0100081093f63dfd 0x900000001fe3ffff 0x7900000001fe3fff

def z336 : W := mkw 0x01680ac000b40160 0x901680ac000b4016 0xfbf818e019fc0ffb 0x9fbf818e019fc0ff

def z337 : W := mkw 0x020c037803058c30 0x0020c037803058c3 0xf63c07f8071f8c76 0xcf63c07f8071f8c7

def z338 : W := mkw 0x1e87d50dbf43de81 0x01e87d50dbf43de8 0x7fc7ff1fffe3ff8f 0x77fc7ff1fffe3ff8

def z339 : W := mkw 0x221421386309bc14 0x0221421386309bc1 0x74046718e603fc04 0x674046718e603fc0

def z340 : W := mkw 0x2010200060083004 0x0201020006008300 0x00006000e0007000 0x200006000e000700

def z341 : W := mkw 0x4285803b09438492 0x04285803b0943849 0x5bc7801f19e3800b 0x45bc7801f19e3800

def z342 : W := mkw 0xbd3a7744d6940a20 0xbbd3a7744d6940a2 0x04386700e61c0004 0x804386700e61c000

def z343 : W := mkw 0x8d22400014904000 0x48d2240001490400 0x0000000000000000 0x0000000000000000

def z344 : W := mkw 0x321c377de30dbeb5 0x0321c377de30dbeb 0xf63c7fffe71ffff6 0xff63c7fffe71ffff

def z345 : W := mkw 0x1d689fc93eb6dfe1 0x91d689fc93eb6dfe 0xfff81fe01fffffff 0xffff81fe01ffffff

def z346 : W := mkw 0x0fa580001dd30000 0x00fa580001dd3000 0x5fff80001fff800f 0xc5fff80001fff800

def z347 : W := mkw 0xaf3e6378779dfc34 0x4af3e6378779dfc3 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z348 : W := mkw 0x0204003001010010 0x0020400300101001 0x820000e001000072 0x0820000e00100007

def z349 : W := mkw 0x1d601c8014b00340 0x91d601c8014b0034 0x5ff818001ffc038f 0x95ff818001ffc038

def z350 : W := mkw 0x00024004a0005001 0x000024004a000500 0x00006000e0007000 0x200006000e000700

def z351 : W := mkw 0x221c2378630dbc34 0x0221c2378630dbc3 0x043c6718e61ff004 0xe043c6718e61ff00

def z352 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0x14006700fe03ff8c 0x714006700fe03ff8

def z353 : W := mkw 0xcfb7e03b1ddbe492 0x4cfb7e03b1ddbe49 0x5fffe01f1ffff00f 0xe5fffe01f1ffff00

def z354 : W := mkw 0x52c589bb1ff78ff2 0x852c589bb1ff78ff 0xfbc798ff1fff8fff 0xdfbc798ff1fff8ff

def z355 : W := mkw 0x62dd2af2416d2176 0x062dd2af2416d217 0x83f800e001fc0073 0x883f800e001fc007

def z356 : W := mkw 0xcff77c8680000000 0x3cff77c868000000 0x4ffff80700000000 0x04ffff8070000000

def z357 : W := mkw 0xffff7ff6f6005a01 0x3ffff7ff6f6005a0 0x6fffffffe6007004 0x26fffffffe600700

def z358 : W := mkw 0x100081091ff78ff2 0x8100081091ff78ff 0x900000001fff8fff 0xd900000001fff8ff

def z359 : W := mkw 0xeffffeffc9438492 0x3effffeffc943849 0x6fffffffe0038000 0x46fffffffe003800

def z360 : W := mkw 0xe29f637ee30dbc34 0x2e29f637ee30dbc3 0xf63fe7ffe71ffc76 0xef63fe7ffe71ffc7

def z361 : W := mkw 0xc083400680000000 0x2c08340068000000 0x0003800700000000 0x0000380070000000

def z362 : W := mkw 0x1000010016940a20 0x81000010016940a2 0x00000000061c0004 0x800000000061c000

def z363 : W := mkw 0x1c025504b6005a01 0x01c025504b6005a0 0x7c007f00fe007f8c 0x37c007f00fe007f8

def z364 : W := mkw 0xeffffef6c94b6000 0x7effffef6c94b600 0x6fffffffe003f000 0x66fffffffe003f00

def z365 : W := mkw 0xeffffef6dcd24000 0x7effffef6dcd2400 0x6ffffffff8e00009 0x06ffffffff8e0000

def z366 : W := mkw 0x5d681ffb16b48ff2 0x95d681ffb16b48ff 0xfff81fff1ffc0fff 0x9fff81fff1ffc0ff

def z367 : W := mkw 0x60481effc02085d2 0x360481effc02085d 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z368 : W := mkw 0x0d681ec014900000 0x10d681ec01490000 0x7ff81fe01ffc000f 0x87ff81fe01ffc000

def z369 : W := mkw 0xcde35c8680000000 0x3cde35c868000000 0x6dc7ff1fe0000000 0x06dc7ff1fe000000

def z370 : W := mkw 0xe3fd2bfa630dbc34 0x3e3fd2bfa630dbc3 0xf7fc67f8e71ffc76 0xef7fc67f8e71ffc7

def z371 : W := mkw 0xa29fe3786b4ffc34 0x4a29fe3786b4ffc3 0xf63fe7f8e71ffc76 0xef63fe7f8e71ffc7

def z372 : W := mkw 0x3e1ef77dfe02de81 0x03e1ef77dfe02de8 0x7e3ffffffe03ff8c 0x77e3ffffffe03ff8

def z373 : W := mkw 0xc1e1088200000000 0x3c1e108820000000 0x01c0000000000000 0x001c000000000000

def z374 : W := mkw 0x625c2bfb632dbdf6 0x0625c2bfb632dbdf 0xf63c7fffe71ffff6 0xff63c7fffe71ffff

def z375 : W := mkw 0x1000140580000281 0x0100014058000028 0x0000180700000380 0x1000018070000038

def z376 : W := mkw 0x629da37b6b4fbcb6 0x0629da37b6b4fbcb 0xf63fe7ffe71ffc76 0xef63fe7ffe71ffc7

def z377 : W := mkw 0x221c237862049c34 0x0221c237862049c3 0xe63c67f8e0000c70 0x0e63c67f8e0000c7

def z378 : W := mkw 0x221c2340630d3824 0x0221c2340630d382 0x563c6700e71ff006 0xe563c6700e71ff00

def z379 : W := mkw 0x1c00150016000a00 0x01c00150016000a0 0x0400070006000004 0x0040007000600000

def z380 : W := mkw 0x1d601d8016b00b40 0x91d601d8016b00b4 0x7dc01f001ee00f8d 0x17dc01f001ee00f8

def z381 : W := mkw 0x0c02400000000000 0x00c0240000000000 0x4c07e00000000000 0x04c07e0000000000

def z382 : W := mkw 0x221c2370620c3824 0x0221c2370620c382 0x663c67f8e61c7004 0xa663c67f8e61c700

def z383 : W := mkw 0x1d2a5744b6945a21 0x91d2a5744b6945a2 0x04386700e61c7004 0xa04386700e61c700

def z384 : W := mkw 0x0e16e0001d0b6000 0x00e16e0001d0b600 0x5e3fe0001f1ff00e 0xe5e3fe0001f1ff00

def z385 : W := mkw 0xbfbff77dffdffeb5 0x4bfbff77dffdffeb 0xffffffffffffffff 0xffffffffffffffff

def z386 : W := mkw 0x8fb5200015d92000 0x48fb5200015d9200 0x5ff800001ffc000f 0x85ff800001ffc000

def z387 : W := mkw 0xe3fd2af240000000 0x3e3fd2af24000000 0x67fc67f8e0000000 0x067fc67f8e000000

def z388 : W := mkw 0x0000140480000000 0x0000014048000000 0x20001f1fe0000000 0x020001f1fe000000

def z389 : W := mkw 0x1c0ad74dbe06dea1 0x01c0ad74dbe06dea 0xfe3fffffff1ffffe 0xffe3fffffff1ffff

def z390 : W := mkw 0x0d601c8000000000 0x10d601c800000000 0x09c0180000000000 0x009c018000000000

def z391 : W := mkw 0xcdeb5ec680000000 0x3cdeb5ec68000000 0x6ffb9fe700000000 0x06ffb9fe70000000

def z392 : W := mkw 0x42c508b200000000 0x042c508b20000000 0x03c000e000000000 0x003c000e00000000

def z393 : W := mkw 0x3d681ff876b49f74 0x93d681ff876b49f7 0xfff81ff8fffc0fff 0x9fff81ff8fffc0ff

def z394 : W := mkw 0xad3a7644d4986000 0x7ad3a7644d498600 0x04386700e61c7004 0xa04386700e61c700

def z395 : W := mkw 0xe3fd2af240000000 0x3e3fd2af24000000 0x6bff98ff00000000 0x06bff98ff0000000

def z396 : W := mkw 0x1d689fc91eb68fe0 0x91d689fc91eb68fe 0xffff9fff1fff8fff 0xdffff9fff1fff8ff

def z397 : W := mkw 0x0002400480000000 0x0000240048000000 0x0007e01fe0000000 0x00007e01fe000000

def z398 : W := mkw 0xbd3a7744f6005a01 0x3bd3a7744f6005a0 0x04386700e6007004 0x204386700e600700

def z399 : W := mkw 0x1000000014b00340 0x81000000014b0034 0x0000000018e00389 0x10000000018e0038

def z400 : W := mkw 0x8fb7600014986000 0x48fb760001498600 0x4fffe000061c7004 0xa4fffe000061c700

def z401 : W := mkw 0x4285003201410012 0x0428500320141001 0x0000000000000000 0x0000000000000000

def z402 : W := mkw 0xe2d7e8bfc96385d2 0x2e2d7e8bfc96385d 0xfbc7f8fff9e38ffb 0x5fbc7f8fff9e38ff

def z403 : W := mkw 0xafbfe3407fdf7824 0x4afbfe3407fdf782 0x5fffe700fffff00f 0xe5fffe700fffff00

def z404 : W := mkw 0x0000010822049c34 0x00000010822049c3 0x8000000000000c70 0x08000000000000c7

def z405 : W := mkw 0x8d32600000000000 0x08d3260000000000 0x0438600000000000 0x0043860000000000

def z406 : W := mkw 0x0c00000014000000 0x00c0000001400000 0x5c0000001e00000c 0x05c0000001e00000

def z407 : W := mkw 0xffff7ff6d6000a00 0x3ffff7ff6d6000a0 0x7ffffffffe000f8c 0x17ffffffffe000f8

def z408 : W := mkw 0x62ddaafb496fa5f6 0x062ddaafb496fa5f 0xfbff98ff19ff8ffb 0xdfbff98ff19ff8ff

def z409 : W := mkw 0x50401dbfa2209fd3 0x050401dbfa2209fd 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z410 : W := mkw 0x6295a03b694bb496 0x06295a03b694bb49 0x0007e01fe003f000 0x60007e01fe003f00

def z411 : W := mkw 0x8da3c0001cd24000 0x48da3c0001cd2400 0x5dc7e0001ee3f00d 0x65dc7e0001ee3f00

def z412 : W := mkw 0x4285803b09438492 0x04285803b0943849 0xf20780ff01038c72 0x4f20780ff01038c7

def z413 : W := mkw 0x62ddaafb496385d2 0x062ddaafb496385d 0xfffffffff9e38ffb 0x5fffffffff9e38ff

def z414 : W := mkw 0xefff7ffee2009c00 0x3efff7ffee2009c0 0x7fffffffe603fc04 0x67fffffffe603fc0

def z415 : W := mkw 0xafbfe2705ddb6000 0x4afbfe2705ddb600 0x7fffe7f8fffff00f 0xe7fffe7f8fffff00

def z416 : W := mkw 0x221c237042040820 0x0221c23704204082 0xf63c67f8e71c0c76 0x8f63c67f8e71c0c7

def z417 : W := mkw 0x3f7c3ff056b40b60 0x93f7c3ff056b40b6 0xfffc7ff8fffc0fff 0x9fffc7ff8fffc0ff

def z418 : W := mkw 0x1c02d50dbf63dfd3 0x01c02d50dbf63dfd 0xfc07ff1fffe3ffff 0x7fc07ff1fffe3fff

def z419 : W := mkw 0x0000000da0009481 0x00000000da000948 0x0000001fe0000000 0x00000001fe000000

def z420 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0x043fe000061ff004 0xe043fe000061ff00

def z421 : W := mkw 0xfffffef7dc024281 0x3fffffef7dc02428 0x6ffffffff8000388 0x16ffffffff800038

def z422 : W := mkw 0xffff7ff6c2240b60 0xbffff7ff6c2240b6 0xefffffffe0000ff0 0x1efffffffe0000ff

def z423 : W := mkw 0x404008bb002085d2 0x0404008bb002085d 0xfbc018ff19e00ffb 0x1fbc018ff19e00ff

def z424 : W := mkw 0x8fb7600001092000 0x08fb760000109200 0x5fffe000071ff006 0xe5fffe000071ff00

def z425 : W := mkw 0x62dd2bfa636dbd76 0x062dd2bfa636dbd7 0xf7fc67f8e7fffc77 0xef7fc67f8e7fffc7

def z426 : W := mkw 0x8fb7e0001c024000 0x08fb7e0001c02400 0x5fffe0001e03f00c 0x65fffe0001e03f00

def z427 : W := mkw 0x8fbfe3401fdf6820 0x48fbfe3401fdf682 0xffffe7e01ffffc7f 0xeffffe7e01ffffc7

def z428 : W := mkw 0x70481ff6c2240b60 0xb70481ff6c2240b6 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z429 : W := mkw 0x0c02550ca2009c00 0x00c02550ca2009c0 0x7c07ff1fe603fc04 0x67c07ff1fe603fc0

def z430 : W := mkw 0x0000000000000000 0x0000000000000000 0x5bc0000019e0000b 0x05bc0000019e0000

def z431 : W := mkw 0x1c00150db6009e81 0x01c00150db6009e8 0x7c001f1ffe000f8c 0x17c001f1ffe000f8

def z432 : W := mkw 0xcff7e8b21ddb6000 0x4cff7e8b21ddb600 0x7ffff8ff1ffff00f 0xe7ffff8ff1ffff00

def z433 : W := mkw 0x42c588b209430000 0x042c588b20943000 0x7bc798ff19e3800b 0x47bc798ff19e3800

def z434 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z435 : W := mkw 0x40c1088200000000 0x040c108820000000 0x09c3980700000000 0x009c398070000000

def z436 : W := mkw 0x3f7c3ff057bd2b74 0x93f7c3ff057bd2b7 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z437 : W := mkw 0xeffffef6dc024000 0x3effffef6dc02400 0x7ffffffffe03f00c 0x67ffffffffe03f00

def z438 : W := mkw 0x11681fc002b40b60 0x911681fc002b40b6 0xa3f81fe001fc0ff3 0x9a3f81fe001fc0ff

def z439 : W := mkw 0x024408b801218550 0x0024408b80121855 0xfbc418f819e38ffb 0x5fbc418f819e38ff

def z440 : W := mkw 0x424408bb012185d2 0x0424408bb012185d 0xf20418ff01038ff2 0x5f20418ff01038ff

def z441 : W := mkw 0x02c5888009630140 0x002c588800963014 0xfbc798e019e38ffb 0x5fbc798e019e38ff

def z442 : W := mkw 0x1e16f50dbf0bfe81 0x01e16f50dbf0bfe8 0x7e3fff1fff1fff8e 0xf7e3fff1fff1fff8

def z443 : W := mkw 0x0d681fc002040820 0x10d681fc00204082 0xfff81fe0071c0c76 0x8fff81fe0071c0c7

def z444 : W := mkw 0xe295203240000000 0x2e29520324000000 0x0000000000000000 0x0000000000000000

def z445 : W := mkw 0xcde3c8831cf241c2 0x4cde3c8831cf241c 0x09c3980718e00389 0x109c3980718e0038

def z446 : W := mkw 0x8fb7e1083fdbfc00 0x48fb7e1083fdbfc0 0x7fffe718fffffc0f 0xe7fffe718fffffc0

def z447 : W := mkw 0xbffffff87fffff74 0xdbffffff87fffff7 0xfffffff8ffffffff 0xffffffff8fffffff

def z448 : W := mkw 0x1c4adfcdbe26dfe1 0x91c4adfcdbe26dfe 0xfc07fffffe03fffc 0x7fc07fffffe03fff

def z449 : W := mkw 0x000080001cd24000 0x4000080001cd2400 0x0000000018e00009 0x00000000018e0000

def z450 : W := mkw 0x9de3dc801cf24340 0xd9de3dc801cf2434 0x09c3980018e00389 0x109c3980018e0038

def z451 : W := mkw 0x7ffdbffb7fffbff6 0x97ffdbffb7fffbff 0xffffffffffffffff 0xffffffffffffffff

def z452 : W := mkw 0x40400883002001c2 0x040400883002001c 0x0000180700000380 0x1000018070000038

def z453 : W := mkw 0x1c08174016040a20 0x01c08174016040a2 0xfe381fe01f1c0ffe 0x9fe381fe01f1c0ff

def z454 : W := mkw 0x0040088000200140 0x0004008800020014 0xa00018e000000ff0 0x1a00018e000000ff

def z455 : W := mkw 0x20182348630dbc34 0x020182348630dbc3 0x94386700e71ffc76 0xe94386700e71ffc7

def z456 : W := mkw 0x1d689fc01fff6b60 0xd1d689fc01fff6b6 0xfff81fe01fffffff 0xffff81fe01ffffff

def z457 : W := mkw 0x43ed8afb09f785f2 0x943ed8afb09f785f 0xfbff98ff19ff8ffb 0xdfbff98ff19ff8ff

def z458 : W := mkw 0x1c0095093e02de81 0x01c0095093e02de8 0x7c001f001e03ff8c 0x77c001f001e03ff8

def z459 : W := mkw 0x00000009002085d2 0x000000009002085d 0x8000000000000ff0 0x18000000000000ff

def z460 : W := mkw 0xaf3e777ce30dbc34 0x3af3e777ce30dbc3 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z461 : W := mkw 0x9e97f50dbf4bfe81 0x49e97f50dbf4bfe8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z462 : W := mkw 0x221ca3796b0fbcb4 0x0221ca3796b0fbcb 0xfe3fffffff1ffffe 0xffe3fffffff1ffff

def z463 : W := mkw 0x0000000820009400 0x0000000082000940 0x00046018e003f000 0x600046018e003f00

def z464 : W := mkw 0x0285800909438480 0x0028580090943848 0x7bc7981f19e38f8b 0x57bc7981f19e38f8

def z465 : W := mkw 0x42c588bb096385d2 0x042c588bb096385d 0x93c000e019e38ffb 0x593c000e019e38ff

def z466 : W := mkw 0x0000000014900000 0x0000000001490000 0x100000001ffc000f 0x8100000001ffc000

def z467 : W := mkw 0x2008027040000000 0x0200802704000000 0x200007f8e0000000 0x0200007f8e000000

def z468 : W := mkw 0x1c02c1093e02de81 0x01c02c1093e02de8 0x5c07e0001e03ff8c 0x75c07e0001e03ff8

def z469 : W := mkw 0xeffffeffc8028480 0x3effffeffc802848 0x7ffffffff8038f88 0x57ffffffff8038f8

def z470 : W := mkw 0x0c02400014004000 0x00c0240001400400 0x0400600006007004 0x2040060000600700

def z471 : W := mkw 0x1e06d53dbf03de91 0x01e06d53dbf03de9 0xfe07ffffff03fffe 0x7fe07ffffff03fff

def z472 : W := mkw 0x1000950dbe02de81 0x01000950dbe02de8 0x30001f1ffe03ff8c 0x730001f1ffe03ff8

def z473 : W := mkw 0x9fff7fc016b40b60 0x99fff7fc016b40b6 0xffffffe01ffc0fff 0x9ffffffe01ffc0ff

def z474 : W := mkw 0x0000800108020080 0x0000080010802008 0x0803980718000388 0x1080398071800038

def z475 : W := mkw 0x4ec7c8bb1d63c5d2 0x04ec7c8bb1d63c5d 0xffc7f8ff1fe3ffff 0x7ffc7f8ff1fe3fff

def z476 : W := mkw 0x00000108230dbc34 0x000000108230dbc3 0xf4046718e71ffc76 0xef4046718e71ffc7

def z477 : W := mkw 0x1c00150836009e00 0x01c00150836009e0 0x7c047f18fe03ff8c 0x77c047f18fe03ff8

def z478 : W := mkw 0x8fa7c0001dd34000 0x48fa7c0001dd3400 0x5bc7800019e3800b 0x45bc7800019e3800

def z479 : W := mkw 0xeffffef6c9430000 0x3effffef6c943000 0x7ffffffff9e3800b 0x47ffffffff9e3800

def z480 : W := mkw 0x0d681ec000200140 0x10d681ec00020014 0xfff81fe019e00ffb 0x1fff81fe019e00ff

def z481 : W := mkw 0x0000000900008480 0x0000000090000848 0x2000181f00000f80 0x12000181f00000f8

def z482 : W := mkw 0x321ca3797f0ffeb5 0x0321ca3797f0ffeb 0xf63c67f8ff1ffffe 0xff63c67f8ff1ffff

def z483 : W := mkw 0x1002c10dbe02de81 0x01002c10dbe02de8 0x1007e01ffe03ff8c 0x71007e01ffe03ff8

def z484 : W := mkw 0x0000800008020000 0x0000080000802000 0x5807800018038008 0x4580780001803800

def z485 : W := mkw 0x1c42dd8dbe22dfc1 0x01c42dd8dbe22dfc 0xffc7ffffffe3ffff 0x7ffc7ffffffe3fff

def z486 : W := mkw 0xcfe75cb680000000 0x3cfe75cb68000000 0x6bc798ff00000000 0x06bc798ff0000000

def z487 : W := mkw 0x40401c8680000000 0x340401c868000000 0x0000180700000000 0x0000018070000000

def z488 : W := mkw 0xefff7effc02085d2 0x3efff7effc02085d 0xefffffffe0000ff0 0x1efffffffe0000ff

def z489 : W := mkw 0x8130200000982000 0x4813020000098200 0x00380000001c0000 0x800380000001c000

def z490 : W := mkw 0xefff7ef6d4900000 0x3efff7ef6d490000 0x7ffffffffffc000f 0x87ffffffffffc000

def z491 : W := mkw 0x60480bfb62249df6 0x060480bfb62249df 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z492 : W := mkw 0x1c02550db600de81 0x01c02550db600de8 0x24007f1fe6007f84 0x324007f1fe6007f8

def z493 : W := mkw 0x221c2278410da434 0x0221c2278410da43 0xf23c00f8011f8c72 0xcf23c00f8011f8c7

def z494 : W := mkw 0x9fbff7401fdf6a20 0xd9fbff7401fdf6a2 0x5fffe7001ffff00f 0xe5fffe7001ffff00

def z495 : W := mkw 0x8d22540480000000 0x38d2254048000000 0x0000000000000000 0x0000000000000000

def z496 : W := mkw 0xe297603ee109b414 0x2e297603ee109b41 0x0007e01fe003f000 0x60007e01fe003f00

def z497 : W := mkw 0x3f7efffdffbffff5 0x93f7efffdffbffff 0xffffffffffffffff 0xffffffffffffffff

def z498 : W := mkw 0x0000000000000000 0x0000000000000000 0x6807981f00000000 0x06807981f0000000

def z499 : W := mkw 0x1c02d504be025a01 0x01c02d504be025a0 0x5c07e700fe03f00c 0x65c07e700fe03f00

def z500 : W := mkw 0x0002c00588024081 0x00002c0058802408 0x0003800700000000 0x0000380070000000

def z501 : W := mkw 0x20182240400c2024 0x020182240400c202 0x00380000001c0000 0x800380000001c000

def z502 : W := mkw 0x1008174002040a20 0x91008174002040a2 0x0000070000000000 0x0000007000000000

def z503 : W := mkw 0x5ec7ddbfbe02de81 0x05ec7ddbfbe02de8 0x7fc7fffffe03ff8c 0x77fc7fffffe03ff8

def z504 : W := mkw 0x62cd9effc96385d2 0x362cd9effc96385d 0xfbc79ffff9e38ffb 0x5fbc79ffff9e38ff

def z505 : W := mkw 0xdde3dc879c024281 0x3dde3dc879c02428 0x09c3980718000388 0x109c398071800038

def z506 : W := mkw 0x1c02550cb600de01 0x01c02550cb600de0 0x74046718e603fc04 0x674046718e603fc0

def z507 : W := mkw 0x9fb7e1001fff6b60 0xc9fb7e1001fff6b6 0xdfffe0001fffffff 0xfdfffe0001ffffff

def z508 : W := mkw 0x1c481fc016240b60 0x91c481fc016240b6 0xfc001fe01e000ffc 0x1fc001fe01e000ff

def z509 : W := mkw 0x4000003b00008492 0x04000003b0000849 0x0000001f00000000 0x00000001f0000000

def z510 : W := mkw 0x0000003800008410 0x0000000380000841 0xa00000f800000c70 0x0a00000f800000c7

def z511 : W := mkw 0x1000950daa029e81 0x01000950daa029e8 0x78079f1ff8038f88 0x578079f1ff8038f8

def z512 : W := mkw 0x1c02d5059e024a81 0x01c02d5059e024a8 0x7c039f071e000f8c 0x17c039f071e000f8

def z513 : W := mkw 0x42c588bb096385d2 0x042c588bb096385d 0xa00798ff00038ff0 0x5a00798ff00038ff

def z514 : W := mkw 0x8fb7e0001cd24000 0x48fb7e0001cd2400 0x4fffe00018e00009 0x04fffe00018e0000

def z515 : W := mkw 0x0d60088014b00140 0x00d60088014b0014 0xfff818e01ffc0fff 0x9fff818e01ffc0ff

def z516 : W := mkw 0x0d2080001ddb6000 0x40d2080001ddb600 0x5ff800001ffff00f 0xe5ff800001ffff00

def z517 : W := mkw 0xafbf7644c0000000 0x3afbf7644c000000 0x4fffe700e0000000 0x04fffe700e000000

def z518 : W := mkw 0x42c588bb08028480 0x042c588bb0802848 0x7bc798ff18038f88 0x57bc798ff18038f8

def z519 : W := mkw 0xefb76036c0000000 0x2efb76036c000000 0x4fffe01fe0000000 0x04fffe01fe000000

def z520 : W := mkw 0x5fefdfffbff7dff3 0x95fefdfffbff7dff 0xffffffffffffffff 0xffffffffffffffff

def z521 : W := mkw 0x4285803b09438492 0x04285803b0943849 0x7807981f18038f88 0x57807981f18038f8

def z522 : W := mkw 0x1c02550496000a00 0x01c02550496000a0 0x7c07ff1ffe000f8c 0x17c07ff1ffe000f8

def z523 : W := mkw 0x1c02550da2009e81 0x01c02550da2009e8 0x6c07ff1fe0000f80 0x16c07ff1fe0000f8

def z524 : W := mkw 0xffffffffdff78ff2 0xbffffffffdff78ff 0xffffffffffff8fff 0xdffffffffffff8ff

def z525 : W := mkw 0x8fb7e00009430000 0x08fb7e0000943000 0x5fffe00019e3800b 0x45fffe00019e3800

def z526 : W := mkw 0x1d20010016b40b60 0x81d20010016b40b6 0xdff800001ffc0fff 0x9dff800001ffc0ff

def z527 : W := mkw 0x52c59dbfab639fd3 0x052c59dbfab639fd 0xfbc79ffff9e38ffb 0x5fbc79ffff9e38ff

def z528 : W := mkw 0x0000010002040820 0x0000001000204082 0x90000000071c0c76 0x890000000071c0c7

def z529 : W := mkw 0xdffffffb1fffeff2 0xddffffffb1fffeff 0xffffffff1fffffff 0xfffffffff1ffffff

def z530 : W := mkw 0xfffffff6dfff6b60 0xffffffff6dfff6b6 0xffffffffffffffff 0xffffffffffffffff

def z531 : W := mkw 0xefffffffeb6fbdf6 0x3efffffffeb6fbdf 0xffffffffffffffff 0xffffffffffffffff

def z532 : W := mkw 0x625c3ffee30dbc34 0x3625c3ffee30dbc3 0xf63c7fffe71ffc76 0xef63c7fffe71ffc7

def z533 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0x0bfb800019fc000b 0x80bfb800019fc000

def z534 : W := mkw 0x2e1e777ce30dbc34 0x02e1e777ce30dbc3 0xfe3fffffe71ffc76 0xefe3fffffe71ffc7

def z535 : W := mkw 0x9da3d50dbed2de81 0x49da3d50dbed2de8 0x7dc7ff1ffee3ff8d 0x77dc7ff1ffee3ff8

def z536 : W := mkw 0x0002c00008024000 0x00002c0000802400 0x0007e0000003f000 0x60007e0000003f00

def z537 : W := mkw 0x1c401d8016200b40 0x01c401d8016200b4 0xffc01fe01fe00fff 0x1ffc01fe01fe00ff

def z538 : W := mkw 0x8083c00008424000 0x48083c0000842400 0x0003800000000000 0x0000380000000000

def z539 : W := mkw 0x1000010837bdbf74 0x81000010837bdbf7 0x900000001fffffff 0xf900000001ffffff

def z540 : W := mkw 0xc2d7e8bb096be5d2 0x4c2d7e8bb096be5d 0xfbc7f8ff19e3fffb 0x7fbc7f8ff19e3fff

def z541 : W := mkw 0x9fb7f504bfdb7a01 0x49fb7f504bfdb7a0 0x5fffe700fffff00f 0xe5fffe700fffff00

def z542 : W := mkw 0x1000010922009e81 0x01000010922009e8 0x0000000000000f80 0x10000000000000f8

def z543 : W := mkw 0x2f7c3ef040000000 0x12f7c3ef04000000 0x6ffc7ff8e0000000 0x06ffc7ff8e000000

def z544 : W := mkw 0x0000000801018410 0x0000000080101841 0x9000000001038c72 0x49000000001038c7

def z545 : W := mkw 0xcde3dc87886201c2 0x3cde3dc87886201c 0x09c3980718e00389 0x109c3980718e0038

def z546 : W := mkw 0x1d681fc016940a20 0x91d681fc016940a2 0x6ff81fe0061c0004 0x86ff81fe0061c000

def z547 : W := mkw 0x221ee37deb0ffcb5 0x0221ee37deb0ffcb 0xf63fe7ffe71ffc76 0xef63fe7ffe71ffc7

def z548 : W := mkw 0x0000000000000000 0x0000000000000000 0xf20000e001000c72 0x0f20000e001000c7

def z549 : W := mkw 0x220c037863059c34 0x0220c037863059c3 0xf20407f8e1038c72 0x4f20407f8e1038c7

def z550 : W := mkw 0xefff6af240000000 0x3efff6af24000000 0x4fffe0e000000000 0x04fffe0e00000000

def z551 : W := mkw 0x1d681fc016000a00 0x11d681fc016000a0 0x7ff81fe01e000f8c 0x17ff81fe01e000f8

def z552 : W := mkw 0x1c02d5001e024a00 0x01c02d5001e024a0 0x7c07ff001e03ff8c 0x77c07ff001e03ff8

def z553 : W := mkw 0x0081800008420000 0x0008180000842000 0x09c3800018e00009 0x009c3800018e0000

def z554 : W := mkw 0x83b7e00009db6000 0x483b7e00009db600 0x03ffe00001fff003 0xe03ffe00001fff00

def z555 : W := mkw 0x8297e00da94bf481 0x48297e00da94bf48 0x0007e01fe003f000 0x60007e01fe003f00

def z556 : W := mkw 0x42c588bb1dfbe5d2 0x442c588bb1dfbe5d 0xfbc798ff1fffffff 0xffbc798ff1ffffff

def z557 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x07f867e0e0000000 0x007f867e0e000000

def z558 : W := mkw 0x021421082309bc00 0x0021421082309bc0 0x763c6718e71ffc06 0xe763c6718e71ffc0

def z559 : W := mkw 0xcff7e8bb096385d2 0x0cff7e8bb096385d 0xfffff8ff19e38ffb 0x5fffff8ff19e38ff

def z560 : W := mkw 0x00000000010d2034 0x000000000010d203 0x80000000011c0072 0x880000000011c007

def z561 : W := mkw 0x9da3d4059cd24281 0x49da3d4059cd2428 0x09c3980718e00389 0x109c3980718e0038

def z562 : W := mkw 0x0000000000200140 0x0000000000020014 0x9000000019e00ffb 0x19000000019e00ff

def z563 : W := mkw 0x221c22786109b414 0x0221c22786109b41 0x663c67f8e003f000 0x6663c67f8e003f00

def z564 : W := mkw 0x5fed1ff216b40b60 0x95fed1ff216b40b6 0xffff9fff1ffc0fff 0x9ffff9fff1ffc0ff

def z565 : W := mkw 0xffff7fffe2009e81 0x3ffff7fffe2009e8 0x6fffffffe0000f80 0x16fffffffe0000f8

def z566 : W := mkw 0x221c237862009c00 0x0221c237862009c0 0x763c67f8e603fc04 0x6763c67f8e603fc0

def z567 : W := mkw 0xe2d768b6c0000000 0x2e2d768b6c000000 0x6bc7f8ffe0000000 0x06bc7f8ffe000000

def z568 : W := mkw 0x0c02540480000000 0x00c0254048000000 0x0803980700000000 0x0080398070000000

def z569 : W := mkw 0x2f7c3ff8630dbc34 0x12f7c3ff8630dbc3 0xfffc7ff8e71ffc76 0xefffc7ff8e71ffc7

def z570 : W := mkw 0xe3fd3ef6c0000000 0x3e3fd3ef6c000000 0x23f81fffe0000000 0x023f81fffe000000

def z571 : W := mkw 0xe2df7ef6c0000000 0x3e2df7ef6c000000 0x2007ffffe0000000 0x02007ffffe000000

def z572 : W := mkw 0x100081093e02de81 0x0100081093e02de8 0x7807981f1e03ff8c 0x77807981f1e03ff8

def z573 : W := mkw 0x1d601c8014b00340 0x91d601c8014b0034 0xfbc018e019e00ffb 0x1fbc018e019e00ff

def z574 : W := mkw 0x9fb7f5001fdb6a00 0x49fb7f5001fdb6a0 0x7fffff001fffff8f 0xf7fffff001fffff8

def z575 : W := mkw 0x1d6adfc59eb64be1 0x91d6adfc59eb64be 0xfffb9fe71ffc0fff 0x9fffb9fe71ffc0ff

def z576 : W := mkw 0x42c588b209630152 0x042c588b20963015 0xdbc780e019e3807b 0x4dbc780e019e3807

def z577 : W := mkw 0x43ed0af201f50172 0x943ed0af201f5017 0x83f800e001fc0073 0x883f800e001fc007

def z578 : W := mkw 0x60000036c0000000 0x260000036c000000 0x0000001fe0000000 0x00000001fe000000

def z579 : W := mkw 0x0002c00da802d481 0x00002c00da802d48 0x7807f81ff803ff88 0x77807f81ff803ff8

def z580 : W := mkw 0xdff7fdbfbffbffd3 0x4dff7fdbfbffbffd 0xffffffffffffffff 0xffffffffffffffff

def z581 : W := mkw 0x4081800308420082 0x0408180030842008 0x0003800700000000 0x0000380070000000

def z582 : W := mkw 0x8297600000000000 0x0829760000000000 0x0007e00000000000 0x00007e0000000000

def z583 : W := mkw 0x4285803b096385d2 0x04285803b096385d 0x9007801f19e38ffb 0x59007801f19e38ff

def z584 : W := mkw 0x000081083fdffc34 0x4000081083fdffc3 0x900000001ffffc7f 0xe900000001ffffc7

def z585 : W := mkw 0x1d601d8016b40b60 0x91d601d8016b40b6 0x99c018001ffc0fff 0x999c018001ffc0ff

def z586 : W := mkw 0x221c227841018410 0x0221c22784101841 0xf63c67f8e1038c72 0x4f63c67f8e1038c7

def z587 : W := mkw 0x1d689fc91ff78ff2 0x91d689fc91ff78ff 0xfff81fe01fff8fff 0xdfff81fe01fff8ff

def z588 : W := mkw 0x2214203041092014 0x0221420304109201 0x0000000000000000 0x0000000000000000

def z589 : W := mkw 0x1c02540494004201 0x01c0254049400420 0x0000000000000000 0x0000000000000000

def z590 : W := mkw 0x0c02c1083e02dc00 0x00c02c1083e02dc0 0x7c07e718fe03fc0c 0x67c07e718fe03fc0

def z591 : W := mkw 0x404008b200000000 0x0404008b20000000 0x200018ff00000000 0x0200018ff0000000

def z592 : W := mkw 0xeffffeffe802d481 0x3effffeffe802d48 0x6fffffffe003f000 0x66fffffffe003f00

def z593 : W := mkw 0xeffffeffddfbe5d2 0x7effffeffddfbe5d 0xffffffffffffffff 0xffffffffffffffff

def z594 : W := mkw 0x3008177de2049eb5 0x03008177de2049eb 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z595 : W := mkw 0x8297e000094b6000 0x48297e000094b600 0x5bc7e00019e3f00b 0x65bc7e00019e3f00

def z596 : W := mkw 0x0000800908028480 0x0000080090802848 0x0007801f00038000 0x40007801f0003800

def z597 : W := mkw 0x0008034002040820 0x0000803400204082 0xa00007e000000c70 0x0a00007e000000c7

def z598 : W := mkw 0x9ffd3fc017fd2b60 0xd9ffd3fc017fd2b6 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z599 : W := mkw 0x00008009096385d2 0x000008009096385d 0xf807981f19e38ffb 0x5f807981f19e38ff

def z600 : W := mkw 0x22142138630dbc34 0x022142138630dbc3 0x90046018e71ffc76 0xe90046018e71ffc7

def z601 : W := mkw 0x1fed9fc01ff70b60 0x91fed9fc01ff70b6 0xffff9fe01fff8fff 0xdffff9fe01fff8ff

def z602 : W := mkw 0x02858009096385d2 0x002858009096385d 0xdbc7800019e38ffb 0x5dbc7800019e38ff

def z603 : W := mkw 0x00480ac000240160 0x900480ac00024016 0x800000e000000070 0x0800000e00000007

def z604 : W := mkw 0x83b5a00009db2000 0x483b5a00009db200 0x5bff800019ff800b 0xc5bff800019ff800

def z605 : W := mkw 0x0d20000014900000 0x00d2000001490000 0x09c0000018e00009 0x009c0000018e0000

def z606 : W := mkw 0x1c0095091e028e80 0x01c0095091e028e8 0x7c079f1f1e038f8c 0x57c079f1f1e038f8

def z607 : W := mkw 0x5de99fc31ef60be2 0x95de99fc31ef60be 0xfffb9fe71ffc0fff 0x9fffb9fe71ffc0ff

def z608 : W := mkw 0x0285000000000000 0x0028500000000000 0x4bc7800000000000 0x04bc780000000000

def z609 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0x0407e71fe603f004 0x60407e71fe603f00

def z610 : W := mkw 0x1008034016b40b60 0x81008034016b40b6 0xf63807e01ffc0fff 0x9f63807e01ffc0ff

def z611 : W := mkw 0xe297e03fc9438492 0x2e297e03fc943849 0x0007e01fe0038000 0x40007e01fe003800

def z612 : W := mkw 0xe297e036c94b6000 0x6e297e036c94b600 0x0007e01fe003f000 0x60007e01fe003f00

def z613 : W := mkw 0x1d681fc016b40b60 0x91d681fc016b40b6 0x87f807e007fc0077 0x887f807e007fc007

def z614 : W := mkw 0x0e87c0001d434000 0x00e87c0001d43400 0x5fc7e0001fe3f00f 0x65fc7e0001fe3f00

def z615 : W := mkw 0x7c4adffffe02de81 0x37c4adffffe02de8 0x7c07fffffe03ff8c 0x77c07fffffe03ff8

def z616 : W := mkw 0xedfb7ec6c0000000 0x3edfb7ec6c000000 0x0dfbff07e0000000 0x00dfbff07e000000

def z617 : W := mkw 0x9d7a7fc016bc6b60 0xd9d7a7fc016bc6b6 0xfff87fe01ffc7fff 0xbfff87fe01ffc7ff

def z618 : W := mkw 0x1c025504b6005a01 0x01c025504b6005a0 0x6c07ff1fe6007004 0x26c07ff1fe600700

def z619 : W := mkw 0x8e97e0001d4b6000 0x48e97e0001d4b600 0x5c07e0001e03f00c 0x65c07e0001e03f00

def z620 : W := mkw 0x42c588b3096301d2 0x042c588b3096301d 0x8bc398e719e003fb 0x18bc398e719e003f

def z621 : W := mkw 0x20182378620cbc34 0x020182378620cbc3 0xa43867f8e61c7c74 0xaa43867f8e61c7c7

def z622 : W := mkw 0x0c02d40d88028480 0x00c02d40d8802848 0x7c07ff1ff8038f88 0x57c07ff1ff8038f8

def z623 : W := mkw 0x3e1c3778770dbe34 0x03e1c3778770dbe3 0xfe3c7ff8ff1ffffe 0xffe3c7ff8ff1ffff

def z624 : W := mkw 0xefff7efee109b414 0x3efff7efee109b41 0x6fffffffe003f000 0x66fffffffe003f00

def z625 : W := mkw 0x028580001ddb6000 0x4028580001ddb600 0x5bc780001ffff00f 0xe5bc780001ffff00

def z626 : W := mkw 0xfffd3ff256b40b60 0xbfffd3ff256b40b6 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z627 : W := mkw 0x1000010002240b60 0x81000010002240b6 0x8000000000000ff0 0x18000000000000ff

def z628 : W := mkw 0x8012600000086000 0x4801260000008600 0x0000600000007000 0x2000060000000700

def z629 : W := mkw 0x7edfffffff6ffff7 0x07edfffffff6ffff 0xffffffffffffffff 0xffffffffffffffff

def z630 : W := mkw 0x0000800909438492 0x0000080090943849 0x0000000000038000 0x4000000000003800

def z631 : W := mkw 0xaf3e7674c0000000 0x3af3e7674c000000 0x663c67f8e0000000 0x0663c67f8e000000

def z632 : W := mkw 0x1d681ec014b00340 0x91d681ec014b0034 0x6ff81fe018e00389 0x16ff81fe018e0038

def z633 : W := mkw 0x000080091dfbe5d2 0x4000080091dfbe5d 0x900000001fffffff 0xf900000001ffffff

def z634 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0x180398071e03ff8c 0x7180398071e03ff8

def z635 : W := mkw 0x0000000014986000 0x4000000001498600 0x00000000061c7004 0xa00000000061c700

def z636 : W := mkw 0xdde3dd8fbe02de81 0x3dde3dd8fbe02de8 0x7dc7ff1ffe03ff8c 0x77dc7ff1ffe03ff8

def z637 : W := mkw 0x10481fc002240b60 0x910481fc002240b6 0xfbc01fe019e00ffb 0x1fbc01fe019e00ff

def z638 : W := mkw 0x7d681ff6d6b40b60 0xb7d681ff6d6b40b6 0xfff81ffffffc0fff 0x9fff81ffffffc0ff

def z639 : W := mkw 0x20182340620c3824 0x020182340620c382 0xf63867e0e71c7c76 0xaf63867e0e71c7c7

def z640 : W := mkw 0x0000000000000000 0x0000000000000000 0x56380000071c0006 0x856380000071c000

def z641 : W := mkw 0x4fed1ef200000000 0x14fed1ef20000000 0x6fff9fff00000000 0x06fff9fff0000000

def z642 : W := mkw 0x1c02d505be025a81 0x01c02d505be025a8 0x0c03ff07fe00738c 0x30c03ff07fe00738

def z643 : W := mkw 0xbd7a7fc4d6b40b60 0xbbd7a7fc4d6b40b6 0xfff87fe0fffc0fff 0x9fff87fe0fffc0ff

def z644 : W := mkw 0x0000010002000800 0x0000001000200080 0x7400070006000c04 0x07400070006000c0

def z645 : W := mkw 0x100081001fff6b60 0xc100081001fff6b6 0x900000001fffffff 0xf900000001ffffff

def z646 : W := mkw 0x1d681fc016b40b60 0x91d681fc016b40b6 0x0df81f001efc038d 0x90df81f001efc038

def z647 : W := mkw 0x00008001086201c2 0x000008001086201c 0x0000000018e00389 0x10000000018e0038

def z648 : W := mkw 0x5e87d53fbf43de93 0x05e87d53fbf43de9 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z649 : W := mkw 0x42c508ba01618552 0x042c508ba0161855 0xf3c400f801e38c73 0x4f3c400f801e38c7

def z650 : W := mkw 0x2e1ee3787f0ffc34 0x02e1ee3787f0ffc3 0xfe3fe7f8ff1ffc7e 0xefe3fe7f8ff1ffc7

def z651 : W := mkw 0x0285803809438410 0x0028580380943841 0xfbc780f819e38c7b 0x4fbc780f819e38c7

def z652 : W := mkw 0x1d20140014900200 0x91d2014001490020 0x0000000000000000 0x0000000000000000

def z653 : W := mkw 0x0d680ac014b40160 0x90d680ac014b4016 0xdff800e01ffc007f 0x8dff800e01ffc007

def z654 : W := mkw 0x42cd8bfb0b678df2 0x042cd8bfb0b678df 0xffff9fff1fff8fff 0xdffff9fff1fff8ff

def z655 : W := mkw 0xefff7ff6c2040820 0x3efff7ff6c204082 0xffffffffe71c0c76 0x8ffffffffe71c0c7

def z656 : W := mkw 0x1f6c1ff817b58f70 0x91f6c1ff817b58f7 0xfffc1ff81fff8fff 0xdfffc1ff81fff8ff

def z657 : W := mkw 0xa297e038694bf414 0x4a297e038694bf41 0x0007e018e003f000 0x60007e018e003f00

def z658 : W := mkw 0xffffffffffdbfe81 0x7ffffffffffdbfe8 0x7fffffffffffff8f 0xf7fffffffffffff8

def z659 : W := mkw 0x83fd2ac001fd2160 0xd83fd2ac001fd216 0x83f800e001fc0073 0x883f800e001fc007

def z660 : W := mkw 0x0c02c0001c024000 0x00c02c0001c02400 0x0803800018000008 0x0080380001800000

def z661 : W := mkw 0x10481fc016b40b60 0x910481fc016b40b6 0xb0001fe01ffc0fff 0x9b0001fe01ffc0ff

def z662 : W := mkw 0x0000000000b40160 0x80000000000b4016 0x8000000001fc0073 0x88000000001fc007

def z663 : W := mkw 0x62cd8bfb6b679df6 0x062cd8bfb6b679df 0xfbc79ffff9e38ffb 0x5fbc79ffff9e38ff

def z664 : W := mkw 0x229da3786b4fbc34 0x0229da3786b4fbc3 0xffffe7f8fffffc7f 0xeffffe7f8fffffc7

def z665 : W := mkw 0x1040098016b40b60 0x81040098016b40b6 0xfbc018e01ffc0fff 0x9fbc018e01ffc0ff

def z666 : W := mkw 0xafbf6378630dbc34 0x0afbf6378630dbc3 0xffffe7f8e71ffc76 0xeffffe7f8e71ffc7

def z667 : W := mkw 0x0c02c0001ddb6000 0x40c02c0001ddb600 0x5c07e0001ffff00f 0xe5c07e0001ffff00

def z668 : W := mkw 0xcfe7c8bb1df3c5d2 0x4cfe7c8bb1df3c5d 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z669 : W := mkw 0x8d32600014986000 0x48d3260001498600 0x5ff860001ffc700f 0xa5ff860001ffc700

def z670 : W := mkw 0x5c42ddbfbe22dfd3 0x05c42ddbfbe22dfd 0xfc07fffffe03fffc 0x7fc07fffffe03fff

def z671 : W := mkw 0x0040088000200140 0x0004008800020014 0x83c000e001e00073 0x083c000e001e0007

def z672 : W := mkw 0x2008027040040034 0x0200802704004003 0x800000e000000070 0x0800000e00000007

def z673 : W := mkw 0xffff7ff6d6940a20 0xbffff7ff6d6940a2 0x6fffffffe61c0004 0x86fffffffe61c000

def z674 : W := mkw 0xafbff644dddb6000 0x7afbff644dddb600 0x5fffe700fffff00f 0xe5fffe700fffff00

def z675 : W := mkw 0x42c7c8bfa963d5d3 0x042c7c8bfa963d5d 0xfbc7f8fff9e3fffb 0x7fbc7f8fff9e3fff

def z676 : W := mkw 0xefff7ff6e20c3824 0x3efff7ff6e20c382 0x6fffffffe61c7004 0xa6fffffffe61c700

def z677 : W := mkw 0x1d28174016940a20 0x91d28174016940a2 0x5ff807001ffc000f 0x85ff807001ffc000

def z678 : W := mkw 0x42c508bb002085d2 0x042c508bb002085d 0xebc798ff00000ff0 0x1ebc798ff00000ff

def z679 : W := mkw 0x1d6adfc01eb64b60 0x91d6adfc01eb64b6 0xffffffe01fffffff 0xfffffffe01ffffff

def z680 : W := mkw 0x0160088000b00140 0x90160088000b0014 0x01c0000000e00001 0x001c0000000e0000

def z681 : W := mkw 0x5cc3dd8fbe62dfc3 0x05cc3dd8fbe62dfc 0x7dc7ff1ffee3ff8d 0x77dc7ff1ffee3ff8

def z682 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0x28039f1ff8000f88 0x128039f1ff8000f8

def z683 : W := mkw 0xafbf627040000000 0x0afbf62704000000 0x6fffe7f8e0000000 0x06fffe7f8e000000

def z684 : W := mkw 0x325c3ff8632dbf74 0x9325c3ff8632dbf7 0xf63c7ff8e71ffff6 0xff63c7ff8e71ffff

def z685 : W := mkw 0x42c588b3086201c2 0x042c588b3086201c 0x6bc798ff18e00389 0x16bc798ff18e0038

def z686 : W := mkw 0xa138224040000000 0x3a13822404000000 0x0038000000000000 0x0003800000000000

def z687 : W := mkw 0x42c508bb016185d2 0x042c508bb016185d 0xa3c018ff01e00ff3 0x1a3c018ff01e00ff

def z688 : W := mkw 0x8d32e0001ddb6000 0x48d32e0001ddb600 0x143860001ffff00f 0xe143860001ffff00

def z689 : W := mkw 0xcff7fc869ddb6000 0x7cff7fc869ddb600 0x5ffff8071ffff00f 0xe5ffff8071ffff00

def z690 : W := mkw 0xeff77cb6c0000000 0x3eff77cb6c000000 0x09c7f81fe0000000 0x009c7f81fe000000

def z691 : W := mkw 0x225c2bf8632dbd74 0x0225c2bf8632dbd7 0xfffc7ff8ffffffff 0xffffc7ff8fffffff

def z692 : W := mkw 0xeffffffeffdffc34 0x7effffffeffdffc3 0xfffffffffffffc7f 0xefffffffffffffc7

def z693 : W := mkw 0x40c1888b096385d2 0x040c1888b096385d 0x99c3980719e38ffb 0x599c3980719e38ff

def z694 : W := mkw 0x2f3c2378779dbc34 0x02f3c2378779dbc3 0xfffc67f8fffffc7f 0xefffc67f8fffffc7

def z695 : W := mkw 0x3e1e777cf70dfe35 0x03e1e777cf70dfe3 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z696 : W := mkw 0x8fff7ec000000000 0x18fff7ec00000000 0x6fffffe000000000 0x06fffffe00000000

def z697 : W := mkw 0x42c589bb2b6fbdf6 0x042c589bb2b6fbdf 0xfbc798ff1fffffff 0xffbc798ff1ffffff

def z698 : W := mkw 0x625c3ef6c0000000 0x3625c3ef6c000000 0x663c7fffe0000000 0x0663c7fffe000000

def z699 : W := mkw 0xcff768b200000000 0x0cff768b20000000 0x6ffff8ff00000000 0x06ffff8ff0000000

def z700 : W := mkw 0x0c02d40da802d481 0x00c02d40da802d48 0x6c07ff1fe003f000 0x66c07ff1fe003f00

def z701 : W := mkw 0x2008034062041824 0x0200803406204182 0x00000700e0000000 0x000000700e000000

def z702 : W := mkw 0x1c00140014000200 0x01c0014001400020 0x0800180018000388 0x1080018001800038

def z703 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x0bfb98e700000000 0x00bfb98e70000000

def z704 : W := mkw 0x3c1a7744f60c7a25 0x03c1a7744f60c7a2 0x04386700e61c7004 0xa04386700e61c700

def z705 : W := mkw 0x5fe59cbb1df387d2 0x95fe59cbb1df387d 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z706 : W := mkw 0xfe97f53ffe02de81 0x2fe97f53ffe02de8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z707 : W := mkw 0x62d5a8bb496385d2 0x062d5a8bb496385d 0xfbc7f8fff9e38ffb 0x5fbc7f8fff9e38ff

def z708 : W := mkw 0x62dd3ef6c0000000 0x362dd3ef6c000000 0x6fffffffe0000000 0x06fffffffe000000

def z709 : W := mkw 0xefff7ef6c0200140 0x3efff7ef6c020014 0xefffffffe1e00073 0x0efffffffe1e0007

def z710 : W := mkw 0x1d6a5fc496b40b60 0x91d6a5fc496b40b6 0xfff87fe0fffc0fff 0x9fff87fe0fffc0ff

def z711 : W := mkw 0x321c2379630dbeb5 0x0321c2379630dbeb 0xf63c67f8e71ffff6 0xff63c67f8e71ffff

def z712 : W := mkw 0x42c588bb2963d5d3 0x042c588bb2963d5d 0xfbc798ff19e3fffb 0x7fbc798ff19e3fff

def z713 : W := mkw 0x3f743cb875b9b754 0x93f743cb875b9b75 0x09c47818f8e3f389 0x709c47818f8e3f38

def z714 : W := mkw 0x92dfffc00b6f6b60 0xd92dfffc00b6f6b6 0xa007ffe00003fff0 0x7a007ffe00003fff

def z715 : W := mkw 0x1d681fc016b40b60 0x91d681fc016b40b6 0x9bf818e01ffc0fff 0x99bf818e01ffc0ff

def z716 : W := mkw 0xefff7ef6c0200152 0x3efff7ef6c020015 0xefffffffe0000070 0x0efffffffe000007

def z717 : W := mkw 0xefff7ef6c0200140 0x3efff7ef6c020014 0x6ffffffff8e00389 0x16ffffffff8e0038

def z718 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0x1bfb80001ffff00f 0xe1bfb80001ffff00

def z719 : W := mkw 0x0fb5a0001ddb2000 0x00fb5a0001ddb200 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z720 : W := mkw 0x100081093e02de81 0x0100081093e02de8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z721 : W := mkw 0x016acacda8b6d5e1 0x9016acacda8b6d5e 0x83ffe0ffe1fff073 0xe83ffe0ffe1fff07

def z722 : W := mkw 0xe3fd2af240000000 0x3e3fd2af24000000 0x6fffffffe0000000 0x06fffffffe000000

def z723 : W := mkw 0xcff77c8680000000 0x3cff77c868000000 0x6fffff1fe0000000 0x06fffff1fe000000

def z724 : W := mkw 0xefff7ef6c1d92000 0x7efff7ef6c1d9200 0x7fffffffe7fff007 0xe7fffffffe7fff00

def z725 : W := mkw 0xafb7e0305ddb6000 0x4afb7e0305ddb600 0x5fffe018fffff00f 0xe5fffe018fffff00

def z726 : W := mkw 0x8d32e0001c9a6000 0x48d32e0001c9a600 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z727 : W := mkw 0xefff7ef6c0b00140 0xbefff7ef6c0b0014 0x6fffffffe0e00001 0x06fffffffe0e0000

def z728 : W := mkw 0x4295a03b094ba492 0x04295a03b094ba49 0x0007e01f0003f000 0x60007e01f0003f00

def z729 : W := mkw 0x8fb7e0059ddb6081 0x48fb7e0059ddb608 0x5fffe0071ffff00f 0xe5fffe0071ffff00

def z730 : W := mkw 0x9fb7f4049ddb6201 0x49fb7f4049ddb620 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z731 : W := mkw 0x020c037823059c30 0x0020c037823059c3 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z732 : W := mkw 0x0c02540480000000 0x00c0254048000000 0x28039f1fe0000000 0x028039f1fe000000

def z733 : W := mkw 0x100081092a02de81 0x0100081092a02de8 0x000000000003ff80 0x7000000000003ff8

def z734 : W := mkw 0xefff7ef6c1bd2174 0xbefff7ef6c1bd217 0xefffffffe1fc0073 0x8efffffffe1fc007

def z735 : W := mkw 0xefff7ef6d4900000 0x3efff7ef6d490000 0x6fffffffe61c0004 0x86fffffffe61c000

def z736 : W := mkw 0xefff7ef6c1092014 0x3efff7ef6c109201 0x6fffffffe0000000 0x06fffffffe000000

def z737 : W := mkw 0xbd3a7744d69c6a20 0xfbd3a7744d69c6a2 0x04386700e61c7004 0xa04386700e61c700

def z738 : W := mkw 0xcde35d8ea30dbc34 0x3cde35d8ea30dbc3 0x99c39807071ffc76 0xe99c39807071ffc7

def z739 : W := mkw 0xee9f7676c0000000 0x2ee9f7676c000000 0x6e3fffffe0000000 0x06e3fffffe000000

def z740 : W := mkw 0x20182348620cbc24 0x020182348620cbc2 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z741 : W := mkw 0x1c0095093e029e80 0x01c0095093e029e8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z742 : W := mkw 0x100081093f03de91 0x0100081093f03de9 0x900000001f03fffe 0x7900000001f03fff

def z743 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0x100000001e03ff8c 0x7100000001e03ff8

def z744 : W := mkw 0x52c589bb3f63dfd3 0x052c589bb3f63dfd 0x93c000e01fe3ffff 0x793c000e01fe3fff

def z745 : W := mkw 0xcd7268bb14b8e5d2 0x4cd7268bb14b8e5d 0xa43878ff061c7ff4 0xba43878ff061c7ff

def z746 : W := mkw 0x5de3dc879cf243c3 0x95de3dc879cf243c 0x09c3980718e00389 0x109c3980718e0038

def z747 : W := mkw 0x221e6274c0000000 0x0221e6274c000000 0x663fe7ffe0000000 0x0663fe7ffe000000

def z748 : W := mkw 0x42d5a8bb096ba5d2 0x042d5a8bb096ba5d 0xfbc7f8ff19e3fffb 0x7fbc7f8ff19e3fff

def z749 : W := mkw 0x1d681ec014b40360 0x91d681ec014b4036 0xfbf818e019fc0ffb 0x9fbf818e019fc0ff

def z750 : W := mkw 0x3e1ef675dd0f62b5 0x03e1ef675dd0f62b 0x8a3b98e7191c03fa 0x98a3b98e7191c03f

def z751 : W := mkw 0xefff7ef6d5992000 0x3efff7ef6d599200 0x7ffffffffffff00f 0xe7ffffffffffff00

def z752 : W := mkw 0x0d22540480000000 0x00d2254048000000 0x6fffff1fe0000000 0x06fffff1fe000000

def z753 : W := mkw 0x42d5a8bb096385d2 0x042d5a8bb096385d 0xfffff8ff19e38ffb 0x5fffff8ff19e38ff

def z754 : W := mkw 0x100081093e06deb5 0x0100081093e06deb 0x900000001e03fffc 0x7900000001e03fff

def z755 : W := mkw 0x4fef5ef680000000 0x14fef5ef68000000 0x6fffffffe0000000 0x06fffffffe000000

def z756 : W := mkw 0x8fb7e0001c924000 0x08fb7e0001c92400 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z757 : W := mkw 0x1d681fc016b40b60 0x91d681fc016b40b6 0x97f807e01ffc0fff 0x997f807e01ffc0ff

def z758 : W := mkw 0xaf3e7674c0000000 0x3af3e7674c000000 0x6e3fffffe0000000 0x06e3fffffe000000

def z759 : W := mkw 0x42c588bb096385d2 0x042c588bb096385d 0xa9c798ff18e38ff9 0x5a9c798ff18e38ff

def z760 : W := mkw 0x100081093e96dea1 0x8100081093e96dea 0x100000001e1fff8c 0xf100000001e1fff8

def z761 : W := mkw 0x20182378630dbc34 0x020182378630dbc3 0xb43867f8e71ffc76 0xeb43867f8e71ffc7

def z762 : W := mkw 0x221c2379630dbcb4 0x0221c2379630dbcb 0xf63c7fffe71ffff6 0xff63c7fffe71ffff

def z763 : W := mkw 0xefff7ef6d4986000 0x7efff7ef6d498600 0x7ffffffffffc700f 0xa7ffffffffffc700

def z764 : W := mkw 0x100081093e62dfc3 0x0100081093e62dfc 0x100000001ee3ff8d 0x7100000001ee3ff8

def z765 : W := mkw 0xcfe75cb680000000 0x3cfe75cb68000000 0x6fc7ffffe0000000 0x06fc7ffffe000000

def z766 : W := mkw 0x62cd1ef6c0000000 0x362cd1ef6c000000 0x20079fffe0000000 0x020079fffe000000

def z767 : W := mkw 0x604a5ef6c0000000 0x3604a5ef6c000000 0x2007ffffe0000000 0x02007ffffe000000

def z768 : W := mkw 0x2e1e7674c10d2034 0x02e1e7674c10d203 0xee3fffffe11c0072 0x8ee3fffffe11c007

def z769 : W := mkw 0x70481ffb62249ff6 0x970481ffb62249ff 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z770 : W := mkw 0xefbf7676c0000000 0x3efbf7676c000000 0x663fe7ffe0000000 0x0663fe7ffe000000

def z771 : W := mkw 0xadabc3787ed6dc34 0x4adabc3787ed6dc3 0xa9c387f8f8e00c79 0x0a9c387f8f8e00c7

def z772 : W := mkw 0xee977436c0000000 0x2ee977436c000000 0x0407e71fe0000000 0x00407e71fe000000

def z773 : W := mkw 0x1d680bc016b40b60 0x91d680bc016b40b6 0xdff800e01ffc0fff 0x9dff800e01ffc0ff

def z774 : W := mkw 0xcfb7e0069ddb6000 0x6cfb7e0069ddb600 0x5fffe0071ffff00f 0xe5fffe0071ffff00

def z775 : W := mkw 0x0000000000000000 0x0000000000000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z776 : W := mkw 0xf3fdabfb7e02de81 0x3f3fdabfb7e02de8 0x13f800e01e03ff8c 0x713f800e01e03ff8

def z777 : W := mkw 0x42c588bb296395d2 0x042c588bb296395d 0xfbc7f8fff9e3fffb 0x7fbc7f8fff9e3fff

def z778 : W := mkw 0x83b5a0001ddb6000 0x483b5a0001ddb600 0x57fc60001ffff00f 0xe57fc60001ffff00

def z779 : W := mkw 0x01680bc002b40960 0x901680bc002b4096 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z780 : W := mkw 0x60481fffe2249df6 0x360481fffe2249df 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z781 : W := mkw 0xeed77cb6c0000000 0x2eed77cb6c000000 0x6fc7ffffe0000000 0x06fc7ffffe000000

def z782 : W := mkw 0x0d681ec000b40160 0x90d681ec000b4016 0xfff81fe019fc0ffb 0x9fff81fe019fc0ff

def z783 : W := mkw 0x9d32e1093e9afe81 0x49d32e1093e9afe8 0x143860001e1fff8c 0xf143860001e1fff8

def z784 : W := mkw 0x10481fc922249fe1 0x910481fc922249fe 0xa0001fe000000ff0 0x1a0001fe000000ff

def z785 : W := mkw 0x0c02540494000000 0x00c0254049400000 0x7c07ff1ffe00000c 0x07c07ff1ffe00000

def z786 : W := mkw 0x100081093e02de81 0x0100081093e02de8 0x540460001e03ff8c 0x7540460001e03ff8

def z787 : W := mkw 0x60489ef6dddb6000 0x760489ef6dddb600 0x30001ffffffff00f 0xe30001ffffffff00

def z788 : W := mkw 0x8fb7f4049ddb6000 0x48fb7f4049ddb600 0x5fffe700fffff00f 0xe5fffe700fffff00

def z789 : W := mkw 0x4e87543680000000 0x04e8754368000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z790 : W := mkw 0x1d2a574496940a20 0x91d2a574496940a2 0x04386700e61c0004 0x804386700e61c000

def z791 : W := mkw 0x11680bc016b40b60 0x911680bc016b40b6 0xfbf818e01ffc0fff 0x9fbf818e01ffc0ff

def z792 : W := mkw 0x4c425cb680000000 0x04c425cb68000000 0x6c07ffffe0000000 0x06c07ffffe000000

def z793 : W := mkw 0x221c237862049c20 0x0221c237862049c2 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z794 : W := mkw 0x0d2a564480000000 0x10d2a56448000000 0x6c3fff1fe0000000 0x06c3fff1fe000000

def z795 : W := mkw 0xefff7ef6c0b40160 0xbefff7ef6c0b4016 0xfffffffff9fc0ffb 0x9fffffffff9fc0ff

def z796 : W := mkw 0x60480bfa62249d76 0x060480bfa62249d7 0xa00007f8e0000c70 0x0a00007f8e0000c7

def z797 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0xffffffffe1000c72 0x0ffffffffe1000c7

def z798 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x7ffffffff8000f88 0x17ffffffff8000f8

def z799 : W := mkw 0x11681fc016b40b60 0x911681fc016b40b6 0xb3f81fe01ffc0fff 0x9b3f81fe01ffc0ff

def z800 : W := mkw 0x00480ac000240160 0x000480ac00024016 0xfbf818e019fc0ffb 0x9fbf818e019fc0ff

def z801 : W := mkw 0x221c2378630dbc34 0x0221c2378630dbc3 0x963867e0e71ffc76 0xe963867e0e71ffc7

def z802 : W := mkw 0x30481ffde2249ff5 0x930481ffde2249ff 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z803 : W := mkw 0x100081093ff7dff3 0x8100081093ff7dff 0x900000001fffffff 0xf900000001ffffff

def z804 : W := mkw 0xffff7ef6d4b40360 0xbffff7ef6d4b4036 0xeffffffff9fc03fb 0x9effffffff9fc03f

def z805 : W := mkw 0xffff7ef6d4000200 0x3ffff7ef6d400020 0x6ffffffff8000388 0x16ffffffff800038

def z806 : W := mkw 0xbd3a7744f69c3a24 0xbbd3a7744f69c3a2 0x04386700e61c7004 0xa04386700e61c700

def z807 : W := mkw 0x100081093eb2dfc1 0x8100081093eb2dfc 0x100000001ee3ff8d 0x7100000001ee3ff8

def z808 : W := mkw 0x60d9abc36a6e39e6 0x060d9abc36a6e39e 0x0dfbff07fefc738d 0xb0dfbff07fefc738

def z809 : W := mkw 0xefff7ef6c0d00000 0x7efff7ef6c0d0000 0x6fffffffe0e00001 0x06fffffffe0e0000

def z810 : W := mkw 0x40c188bb086285d2 0x040c188bb086285d 0xfbc398ff19e00ffb 0x1fbc398ff19e00ff

def z811 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x243fffffe0000000 0x0243fffffe000000

def z812 : W := mkw 0x1214a1093f0bfe81 0x01214a1093f0bfe8 0x563c60001f1fff8e 0xf563c60001f1fff8

def z813 : W := mkw 0xefff7ef6c1010010 0x3efff7ef6c101001 0xefffffffe1000072 0x0efffffffe100007

def z814 : W := mkw 0x1c02540494000200 0x01c0254049400020 0x6c07ff1ff8000388 0x16c07ff1ff800038

def z815 : W := mkw 0x1d601d8016b00b40 0x01d601d8016b00b4 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z816 : W := mkw 0xffff7ef6d4900200 0xbffff7ef6d490020 0x6fffffffe0000000 0x06fffffffe000000

def z817 : W := mkw 0xefff7ef6c1dd2034 0x7efff7ef6c1dd203 0xefffffffe1fc0073 0x8efffffffe1fc007

def z818 : W := mkw 0x8da3540480000000 0x08da354048000000 0x6dc7ff1fe0000000 0x06dc7ff1fe000000

def z819 : W := mkw 0xefb7f436dddb6000 0x6efb7f436dddb600 0x7fffff1ffffff00f 0xe7fffff1ffffff00

def z820 : W := mkw 0x8fb7e0011ddb6080 0x48fb7e0011ddb608 0x5ffff8071ffff38f 0xf5ffff8071ffff38

def z821 : W := mkw 0x11681fc002b40b60 0x911681fc002b40b6 0xfbf81fe019fc0ffb 0x9fbf81fe019fc0ff

def z822 : W := mkw 0x20182348630dbc34 0x020182348630dbc3 0xf63867e0e71ffc76 0xef63867e0e71ffc7

def z823 : W := mkw 0x1d6a5fc496b44b61 0x91d6a5fc496b44b6 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z824 : W := mkw 0x100081093f0bfe81 0x0100081093f0bfe8 0x100000001f1fff8e 0xf100000001f1fff8

def z825 : W := mkw 0x62cd0af240000000 0x062cd0af24000000 0x6bc79fffe0000000 0x06bc79fffe000000

def z826 : W := mkw 0x9d22d50dbe02de81 0x39d22d50dbe02de8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z827 : W := mkw 0x8fb7e0049ddb6000 0x48fb7e0049ddb600 0x5fffe01ffffff00f 0xe5fffe01ffffff00

def z828 : W := mkw 0x100081093e9afe81 0x4100081093e9afe8 0x100000001e1fff8c 0xf100000001e1fff8

def z829 : W := mkw 0x42c588b209630140 0x042c588b20963014 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z830 : W := mkw 0xad3af64dc96385d2 0x3ad3af64dc96385d 0x94386700f9e38ffb 0x594386700f9e38ff

def z831 : W := mkw 0x5ec75db6b7615b53 0x05ec75db6b7615b5 0x87c067e0e7e07077 0x287c067e0e7e0707

def z832 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0x17f860001ffff00f 0xe17f860001ffff00

def z833 : W := mkw 0x6297e03fe94bf497 0x06297e03fe94bf49 0x0007e01fe003f000 0x60007e01fe003f00

def z834 : W := mkw 0x63fd2af241fd2176 0x963fd2af241fd217 0x83f800e001fc0073 0x883f800e001fc007

def z835 : W := mkw 0x221c2378630dbc34 0x0221c2378630dbc3 0xfe3fffffe71ffc76 0xefe3fffffe71ffc7

def z836 : W := mkw 0x6ecf5ef6c0000000 0x36ecf5ef6c000000 0x6fc7ffffe0000000 0x06fc7ffffe000000

def z837 : W := mkw 0x0c02540480000000 0x00c0254048000000 0x7c07ff1fe603f004 0x67c07ff1fe603f00

def z838 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x7fffffffe71c0006 0x87fffffffe71c000

def z839 : W := mkw 0x3d3a7744f69c7a25 0x93d3a7744f69c7a2 0x04386700e61c7004 0xa04386700e61c700

def z840 : W := mkw 0x000081092a029c80 0x0000081092a029c8 0x100000001e03ff8c 0x7100000001e03ff8

def z841 : W := mkw 0x1d681fc016b40b60 0x91d681fc016b40b6 0xfffc7fe01fffffff 0xffffc7fe01ffffff

def z842 : W := mkw 0xafb7e0305ddb6014 0x4afb7e0305ddb601 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z843 : W := mkw 0x10480bc016b40b60 0x810480bc016b40b6 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z844 : W := mkw 0x1d60098016b40b60 0x81d60098016b40b6 0xfff818e01ffc0fff 0x9fff818e01ffc0ff

def z845 : W := mkw 0x3d681fc4d6b40b60 0xb3d681fc4d6b40b6 0xfff81fe0fffc0fff 0x9fff81fe0fffc0ff

def z846 : W := mkw 0x221c2378630dbc34 0x0221c2378630dbc3 0x863c67f8e71ff076 0xe863c67f8e71ff07

def z847 : W := mkw 0x00408881082201c0 0x000408881082201c 0xfbc398e719e00ffb 0x1fbc398e719e00ff

def z848 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0x7fffe718fffff00f 0xe7fffe718fffff00

def z849 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x2bfb9fffe0000000 0x02bfb9fffe000000

def z850 : W := mkw 0x0e16740481092000 0x00e1674048109200 0x7e3fff1fe71ff006 0xe7e3fff1fe71ff00

def z851 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x7fffffffe603f004 0x67fffffffe603f00

def z852 : W := mkw 0x0e06543480000000 0x00e0654348000000 0x6e07ffffe0000000 0x06e07ffffe000000

def z853 : W := mkw 0x0d680bc016b40960 0x00d680bc016b4096 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z854 : W := mkw 0x100081093ffbffd3 0x4100081093ffbffd 0x900000001fffffff 0xf900000001ffffff

def z855 : W := mkw 0x1d681fc4b6b41b61 0x91d681fc4b6b41b6 0xfff81fe0fffc0fff 0x9fff81fe0fffc0ff

def z856 : W := mkw 0x42c508ba01218550 0x042c508ba0121855 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z857 : W := mkw 0x024488b9092385d0 0x0024488b9092385d 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z858 : W := mkw 0xefff7ef6c1610152 0x3efff7ef6c161015 0xfffffffff9e00ffb 0x1fffffffff9e00ff

def z859 : W := mkw 0x100081093f6ffff7 0x0100081093f6ffff 0x900000001fffffff 0xf900000001ffffff

def z860 : W := mkw 0x62d5a8bb696bb5d6 0x062d5a8bb696bb5d 0xfffff8ffffffffff 0xffffff8fffffffff

def z861 : W := mkw 0x3d681fc076b41b64 0x93d681fc076b41b6 0xfff81fe0fffc0fff 0x9fff81fe0fffc0ff

def z862 : W := mkw 0x6c4a5ef6c0000000 0x36c4a5ef6c000000 0x28039fffe0000000 0x028039fffe000000

def z863 : W := mkw 0xefff7ef6c10d2034 0x3efff7ef6c10d203 0xffffffffe71ff076 0xeffffffffe71ff07

def z864 : W := mkw 0xc295a03b094ba492 0x4c295a03b094ba49 0x0007801f00038000 0x40007801f0003800

def z865 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0xffffe0e01ffffc7f 0xeffffe0e01ffffc7

def z866 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x7ffffffff9e0000b 0x07ffffffff9e0000

def z867 : W := mkw 0x221c2378630dbc34 0x0221c2378630dbc3 0xa43c67f8e61ffc74 0xea43c67f8e61ffc7

def z868 : W := mkw 0x0e16740480000000 0x00e1674048000000 0x6e3fff1fe0000000 0x06e3fff1fe000000

def z869 : W := mkw 0x0e97e0001d4b6000 0x00e97e0001d4b600 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z870 : W := mkw 0x0002400480000000 0x0000240048000000 0x6407e71fe0000000 0x06407e71fe000000

def z871 : W := mkw 0xf2976136d6b40b60 0xaf2976136d6b40b6 0x9007e01ffffc0fff 0x99007e01ffffc0ff

def z872 : W := mkw 0x8fb5a0001ddb6000 0x48fb5a0001ddb600 0x5ff800001ffff00f 0xe5ff800001ffff00

def z873 : W := mkw 0x93b5350da3d9be81 0x493b5350da3d9be8 0x23f81f1fe1fc0f83 0x923f81f1fe1fc0f8

def z874 : W := mkw 0x0295a0001ddb6000 0x40295a0001ddb600 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z875 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x07ffe7ffe0000000 0x007ffe7ffe000000

def z876 : W := mkw 0x8d32e0001ddb6000 0x48d32e0001ddb600 0x5ff860001ffff00f 0xe5ff860001ffff00

def z877 : W := mkw 0x100081093e92de81 0x0100081093e92de8 0x100000001fffff8f 0xf100000001fffff8

def z878 : W := mkw 0x0040088000200140 0x0004008800020014 0xfff818e01ffc0fff 0x9fff818e01ffc0ff

def z879 : W := mkw 0x000081092b639dd2 0x0000081092b639dd 0x900000001fe3ffff 0x7900000001fe3fff

def z880 : W := mkw 0xcde35c8680000000 0x3cde35c868000000 0x29c39f1fe0000000 0x029c39f1fe000000

def z881 : W := mkw 0x221c2340630d3824 0x0221c2340630d382 0xf63c67e0e71ffc76 0xef63c67e0e71ffc7

def z882 : W := mkw 0x0d2080001c924000 0x00d2080001c92400 0x5ff800001ffff00f 0xe5ff800001ffff00

def z883 : W := mkw 0x1c02d5049e024a00 0x01c02d5049e024a0 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z884 : W := mkw 0x93b5a1093fdbfe81 0x493b5a1093fdbfe8 0x13f800001fffff8f 0xf13f800001fffff8

def z885 : W := mkw 0x1d22d50dbe92de81 0x91d22d50dbe92de8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z886 : W := mkw 0x0c4a5ec480000000 0x10c4a5ec48000000 0x6c07ffffe0000000 0x06c07ffffe000000

def z887 : W := mkw 0xefff7ef6d5d92000 0x7efff7ef6d5d9200 0x7ffffffffffc000f 0x87ffffffffffc000

def z888 : W := mkw 0xefff7ef6c1092000 0x3efff7ef6c109200 0x6fffffffe11c0002 0x86fffffffe11c000

def z889 : W := mkw 0x1c02d40dbc02d681 0x01c02d40dbc02d68 0x6c07ff1ff803f388 0x76c07ff1ff803f38

def z890 : W := mkw 0x229d2378630dbc34 0x0229d2378630dbc3 0xffffe7f8e71ffc76 0xeffffe7f8e71ffc7

def z891 : W := mkw 0x6ffd3ef240000000 0x16ffd3ef24000000 0x6fffffffe0000000 0x06fffffffe000000

def z892 : W := mkw 0x0c02d40da802d481 0x00c02d40da802d48 0x7c07ff1ff803ff88 0x77c07ff1ff803ff8

def z893 : W := mkw 0x42c588bb096385d2 0x042c588bb096385d 0x9bc398e719e38ffb 0x59bc398e719e38ff

def z894 : W := mkw 0x1d6a5fc496b40b60 0x91d6a5fc496b40b6 0xfffb9fe71ffc0fff 0x9fffb9fe71ffc0ff

def z895 : W := mkw 0x62ddabfb6b6fbdf6 0x062ddabfb6b6fbdf 0x93f800e01fffffff 0xf93f800e01ffffff

def z896 : W := mkw 0x221c2378630dbc34 0x0221c2378630dbc3 0xfe3c7ff8ff1ffffe 0xffe3c7ff8ff1ffff

def z897 : W := mkw 0x42c58883096301c2 0x042c58883096301c 0xfbc798e719e38ffb 0x5fbc798e719e38ff

def z898 : W := mkw 0x1c02d50dbe06deb5 0x01c02d50dbe06deb 0xfc07ff1ffe03fffc 0x7fc07ff1ffe03fff

def z899 : W := mkw 0x0040088000200140 0x0004008800020014 0xfbc798ff19e00ffb 0x1fbc798ff19e00ff

def z900 : W := mkw 0xe0cb5ef6c0000000 0x3e0cb5ef6c000000 0x20039fffe0000000 0x020039fffe000000

def z901 : W := mkw 0x8d22540480000000 0x38d2254048000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z902 : W := mkw 0x100081093fbffff5 0x8100081093fbffff 0x900000001fffffff 0xf900000001ffffff

def z903 : W := mkw 0xa29d2378634dbc34 0x4a29d2378634dbc3 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z904 : W := mkw 0x9fb7e0011ddb6281 0x49fb7e0011ddb628 0x5fffe0001ffff38f 0xf5fffe0001ffff38

def z905 : W := mkw 0x221c2378630dbc34 0x0221c2378630dbc3 0xfffc67f8fffffc7f 0xefffc67f8fffffc7

def z906 : W := mkw 0xafbf7674c0000000 0x0afbf7674c000000 0x6fffffffe0000000 0x06fffffffe000000

def z907 : W := mkw 0x1c02d50dbe96dea1 0x81c02d50dbe96dea 0x7c07ff1ffe1fff8c 0xf7c07ff1ffe1fff8

def z908 : W := mkw 0x42c588b3096301d2 0x042c588b3096301d 0xfbc398e719e00ffb 0x1fbc398e719e00ff

def z909 : W := mkw 0xcc83540680000000 0x2cc8354068000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z910 : W := mkw 0xefff7ef6c16d2176 0x3efff7ef6c16d217 0xefffffffe1fc0073 0x8efffffffe1fc007

def z911 : W := mkw 0xefff7ef6d4900000 0x3efff7ef6d490000 0x6ffffffff8e00009 0x06ffffffff8e0000

def z912 : W := mkw 0xefff7ef6c1092000 0x3efff7ef6c109200 0x6fffffffe003f000 0x66fffffffe003f00

def z913 : W := mkw 0x1d28034016b40b60 0x81d28034016b40b6 0xfff807e01ffc0fff 0x9fff807e01ffc0ff

def z914 : W := mkw 0x42c508b201610152 0x042c508b20161015 0xfbc798ff19e00ffb 0x1fbc798ff19e00ff

def z915 : W := mkw 0x8e97740480000000 0x08e9774048000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z916 : W := mkw 0x8fb7e0301ddb6010 0x48fb7e0301ddb601 0xdfffe0e01ffff07f 0xedfffe0e01ffff07

def z917 : W := mkw 0x1d681fc016b40b60 0x91d681fc016b40b6 0xfffc7ff8fffc0fff 0x9fffc7ff8fffc0ff

def z918 : W := mkw 0x4ec75cb681610152 0x04ec75cb68161015 0xefc7ffffe1e00073 0x0efc7ffffe1e0007

def z919 : W := mkw 0xed7a7ef6c0000000 0x3ed7a7ef6c000000 0x6c3fffffe0000000 0x06c3fffffe000000

def z920 : W := mkw 0xcfb7e0031ddb6082 0x4cfb7e0031ddb608 0x5fffe0071ffff00f 0xe5fffe0071ffff00

def z921 : W := mkw 0xefff7ef6c0086000 0x7efff7ef6c008600 0x6fffffffe0007000 0x26fffffffe000700

def z922 : W := mkw 0x100081093f43de93 0x0100081093f43de9 0x100000001e03ff8c 0x7100000001e03ff8

def z923 : W := mkw 0x8fb7e000094b2000 0x08fb7e000094b200 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z924 : W := mkw 0x0d681ec014b00140 0x10d681ec014b0014 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z925 : W := mkw 0x50481fffa2249ff3 0x950481fffa2249ff 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z926 : W := mkw 0x9fb7f4001ddb6200 0xd9fb7f4001ddb620 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z927 : W := mkw 0xe29d237a630dbc34 0x2e29d237a630dbc3 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z928 : W := mkw 0x221c2370630d3834 0x0221c2370630d383 0xd63c67e0e71ff076 0xed63c67e0e71ff07

def z929 : W := mkw 0x621c237b630dbcb6 0x0621c237b630dbcb 0xf63c67ffe71ffc76 0xef63c67ffe71ffc7

def z930 : W := mkw 0xcdeb5ec680000000 0x3cdeb5ec68000000 0x6fffffffe0000000 0x06fffffffe000000

def z931 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0x2807ff1ff803ff88 0x72807ff1ff803ff8

def z932 : W := mkw 0x8fb7f4049ddb6000 0x78fb7f4049ddb600 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z933 : W := mkw 0x0fa580001ddb6000 0x40fa580001ddb600 0x5fff80001ffff00f 0xe5fff80001ffff00

def z934 : W := mkw 0xac127404c0000000 0x2ac127404c000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z935 : W := mkw 0x9d6a5fc016b44b60 0xd9d6a5fc016b44b6 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z936 : W := mkw 0x100081093f43de81 0x0100081093f43de8 0x100000001fe3ff8f 0x7100000001fe3ff8

def z937 : W := mkw 0x0f36e0001d9b6000 0x00f36e0001d9b600 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z938 : W := mkw 0xedeb5ef6c0000000 0x3edeb5ef6c000000 0x6ffb9fffe0000000 0x06ffb9fffe000000

def z939 : W := mkw 0x000081092b0fbcb4 0x0000081092b0fbcb 0x900000001f1ffffe 0xf900000001f1ffff

def z940 : W := mkw 0x000081092b4fbcb6 0x0000081092b4fbcb 0x90000000071ffc76 0xe90000000071ffc7

def z941 : W := mkw 0xefff7ef6d5996000 0x7efff7ef6d599600 0x7fffffffe71ff006 0xe7fffffffe71ff00

def z942 : W := mkw 0x1d681fc016b40b60 0x91d681fc016b40b6 0xffff9fff1ffc0fff 0x9ffff9fff1ffc0ff

def z943 : W := mkw 0x100081093e06dea1 0x0100081093e06dea 0x900000001f1ffffe 0xf900000001f1ffff

def z944 : W := mkw 0x321ca3797f0ffeb5 0x0321ca3797f0ffeb 0x923800e01f1ffffe 0xf923800e01f1ffff

def z945 : W := mkw 0x8fb7600001d92000 0x48fb7600001d9200 0x5fffe00007fff007 0xe5fffe00007fff00

def z946 : W := mkw 0xe3fd2af241fd2160 0xfe3fd2af241fd216 0x83f800e001fc0073 0x883f800e001fc007

def z947 : W := mkw 0x83b5200001d92000 0x483b5200001d9200 0x13f8000007fff007 0xe13f8000007fff00

def z948 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0x07ffe00007fff007 0xe07ffe00007fff00

def z949 : W := mkw 0xa297e03de94bf495 0x4a297e03de94bf49 0x0007e01fe003f000 0x60007e01fe003f00

def z950 : W := mkw 0x20182378620cbc34 0x020182378620cbc3 0xf43c67f8e61ffc74 0xef43c67f8e61ffc7

def z951 : W := mkw 0x0c02540480000000 0x00c0254048000000 0x7c07ff1ff8000f88 0x17c07ff1ff8000f8

def z952 : W := mkw 0x2c1a7644c0000000 0x02c1a7644c000000 0x6c3fff1fe0000000 0x06c3fff1fe000000

def z953 : W := mkw 0x10481fc822249f74 0x910481fc822249f7 0xa0001fe000000ff0 0x1a0001fe000000ff

def z954 : W := mkw 0xad7a7ec4c0000000 0x3ad7a7ec4c000000 0x6fffffffe0000000 0x06fffffffe000000

def z955 : W := mkw 0x70481fffe2249fe1 0xb70481fffe2249fe 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z956 : W := mkw 0xefbf7676c0000000 0x3efbf7676c000000 0x6c3fff1fe0000000 0x06c3fff1fe000000

def z957 : W := mkw 0x5d681fc696b40b60 0xb5d681fc696b40b6 0xfff81fe71ffc0fff 0x9fff81fe71ffc0ff

def z958 : W := mkw 0x8fb7600015d96000 0x48fb7600015d9600 0x57fc600007fff007 0xe57fc600007fff00

def z959 : W := mkw 0xffff7ef6d4004201 0x3ffff7ef6d400420 0x6fffffffe0000000 0x06fffffffe000000

def z960 : W := mkw 0x1d6a5fc4b6b45b61 0x91d6a5fc4b6b45b6 0xfffffffffffc7fff 0xbfffffffffffc7ff

def z961 : W := mkw 0x0d20000014900000 0x00d2000001490000 0x5ffc60001ffff00f 0xe5ffc60001ffff00

def z962 : W := mkw 0xefef5ef6c0000000 0x3efef5ef6c000000 0x6bc79fffe0000000 0x06bc79fffe000000

def z963 : W := mkw 0x8da3c0001cd24000 0x48da3c0001cd2400 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z964 : W := mkw 0x20480bf862249d74 0x920480bf862249d7 0xa00007f8e0000c70 0x0a00007f8e0000c7

def z965 : W := mkw 0x83b5a0001ddb6000 0x483b5a0001ddb600 0x5bff80001ffff00f 0xe5bff80001ffff00

def z966 : W := mkw 0x1d6a5fc016b40b60 0x91d6a5fc016b40b6 0xffffffe01ffc0fff 0x9ffffffe01ffc0ff

def z967 : W := mkw 0x1d681fc036b45b61 0x91d681fc036b45b6 0xfff81fe01ffc7fff 0xbfff81fe01ffc7ff

def z968 : W := mkw 0x5fad977b1fd78eb2 0x95fad977b1fd78eb 0x043f871f061f8004 0xc043f871f061f800

def z969 : W := mkw 0x100081093e22dfd3 0x0100081093e22dfd 0x900000001e03fffc 0x7900000001e03fff

def z970 : W := mkw 0x1d609d893eb2dfc1 0x91d609d893eb2dfc 0x19c018001ee3ff8d 0x719c018001ee3ff8

def z971 : W := mkw 0x0e87540480000000 0x00e8754048000000 0x6fc7ff1fe0000000 0x06fc7ff1fe000000

def z972 : W := mkw 0x1d681fc016b40b60 0x91d681fc016b40b6 0xabf81fe019fc0ffb 0x9abf81fe019fc0ff

def z973 : W := mkw 0xefff7ef6c0982000 0x7efff7ef6c098200 0x6fffffffe01c0000 0x86fffffffe01c000

def z974 : W := mkw 0x8fb7600015992000 0x08fb760001599200 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z975 : W := mkw 0x0c02d50daa029c80 0x00c02d50daa029c8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z976 : W := mkw 0x000081092b679df6 0x0000081092b679df 0x9000000019e38ffb 0x59000000019e38ff

def z977 : W := mkw 0x0c02540480000000 0x00c0254048000000 0x0407e71fe0000000 0x00407e71fe000000

def z978 : W := mkw 0x62dd2af2416d2176 0x062dd2af2416d217 0xefffffffe1fc0073 0x8efffffffe1fc007

def z979 : W := mkw 0x100081093e22dfc1 0x0100081093e22dfc 0x900000001fe3ffff 0x7900000001fe3fff

def z980 : W := mkw 0x11688bc93eb6dfe1 0x911688bc93eb6dfe 0x93f800e01fffffff 0xf93f800e01ffffff

def z981 : W := mkw 0xeff77cb6c0000000 0x3eff77cb6c000000 0x6dc7ff1fe0000000 0x06dc7ff1fe000000

def z982 : W := mkw 0xe297e03b694bf496 0x4e297e03b694bf49 0x0007e01fe003f000 0x60007e01fe003f00

def z983 : W := mkw 0x40c188bb086285d2 0x040c188bb086285d 0xf9c798ff18e38ff9 0x5f9c798ff18e38ff

def z984 : W := mkw 0x221c227040000000 0x0221c22704000000 0x6e3fffffe0000000 0x06e3fffffe000000

def z985 : W := mkw 0xcfb7e0321ddb6000 0x4cfb7e0321ddb600 0x5fffe01f1ffff00f 0xe5fffe01f1ffff00

def z986 : W := mkw 0xafbf7644c0000000 0x3afbf7644c000000 0x6fffff1fe0000000 0x06fffff1fe000000

def z987 : W := mkw 0xefff7ef6d5d96000 0x7efff7ef6d5d9600 0x6fffffffe7fc7007 0xa6fffffffe7fc700

def z988 : W := mkw 0x42c588bb096be5d2 0x442c588bb096be5d 0xfbc798ff19e3fffb 0x7fbc798ff19e3fff

def z989 : W := mkw 0x60c91ef6c0000000 0x360c91ef6c000000 0x29c39fffe0000000 0x029c39fffe000000

def z990 : W := mkw 0x1c02c1093e02de81 0x01c02c1093e02de8 0x140060001e03ff8c 0x7140060001e03ff8

def z991 : W := mkw 0x01680ac000b40160 0x901680ac000b4016 0x93f800e019fc0ffb 0x993f800e019fc0ff

def z992 : W := mkw 0x100081092a029e81 0x0100081092a029e8 0x1000000018038f88 0x51000000018038f8

def z993 : W := mkw 0x10481fc002240b60 0x910481fc002240b6 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z994 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0x2407ff1fe603ff84 0x72407ff1fe603ff8

def z995 : W := mkw 0x0c02d40d9c02c480 0x00c02d40d9c02c48 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z996 : W := mkw 0x629d227240000000 0x0629d22724000000 0x663fe7ffe0000000 0x0663fe7ffe000000

def z997 : W := mkw 0xffff7ef6d4b00340 0xbffff7ef6d4b0034 0x7ffffffffffc038f 0x97ffffffffffc038

def z998 : W := mkw 0xe2df7ef6c0000000 0x3e2df7ef6c000000 0x6bc7ffffe0000000 0x06bc7ffffe000000

def z999 : W := mkw 0x02c58889096385c0 0x002c58889096385c 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z1000 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0xfe07ffffff03fffe 0x7fe07ffffff03fff

def z1001 : W := mkw 0x1c02550da2009e81 0x01c02550da2009e8 0x7c07ff1fe603ff84 0x77c07ff1fe603ff8

def z1002 : W := mkw 0x8db3e0001ddb6000 0x48db3e0001ddb600 0x1dfbe0001ffff00f 0xe1dfbe0001ffff00

def z1003 : W := mkw 0x6fed1ef6c0000000 0x36fed1ef6c000000 0x6fff9fffe0000000 0x06fff9fffe000000

def z1004 : W := mkw 0x6d6a5ef6c0000000 0x36d6a5ef6c000000 0x6fffffffe0000000 0x06fffffffe000000

def z1005 : W := mkw 0x42c588bb082285c0 0x042c588bb082285c 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z1006 : W := mkw 0x83b5a00009db2000 0x483b5a00009db200 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z1007 : W := mkw 0xefff7ef6c0040034 0x3efff7ef6c004003 0xefffffffe0000070 0x0efffffffe000007

def z1008 : W := mkw 0x100081093f0bfe95 0x0100081093f0bfe9 0x100000001e03ff8c 0x7100000001e03ff8

def z1009 : W := mkw 0x0d681fc002240960 0x10d681fc00224096 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z1010 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0x7ffff8001fffff8f 0xf7ffff8001fffff8

def z1011 : W := mkw 0x2008037862049c34 0x02008037862049c3 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z1012 : W := mkw 0xefff7ef6c0040020 0x3efff7ef6c004002 0xefffffffe11c0072 0x8efffffffe11c007

def z1013 : W := mkw 0xdde3dc879cf243c3 0x4dde3dc879cf243c 0x09c3980718e00389 0x109c3980718e0038

def z1014 : W := mkw 0x0002540480000000 0x0000254048000000 0x2007ff1fe0000000 0x02007ff1fe000000

def z1015 : W := mkw 0x1d22d50dbe02de81 0x01d22d50dbe02de8 0x7fffff1ffe03ff8c 0x77fffff1ffe03ff8

def z1016 : W := mkw 0x1c02d50daa02de81 0x01c02d50daa02de8 0x6c07ff1fe003ff80 0x76c07ff1fe003ff8

def z1017 : W := mkw 0x9de3dc859cf243c1 0xd9de3dc859cf243c 0x09c3980718e00389 0x109c3980718e0038

def z1018 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0x7ffff81f1ffff00f 0xe7ffff81f1ffff00

def z1019 : W := mkw 0xefbf7676c0000000 0x3efbf7676c000000 0x4fffe71fe0000000 0x04fffe71fe000000

def z1020 : W := mkw 0x629d237a634dbc36 0x0629d237a634dbc3 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z1021 : W := mkw 0xad3a7644c0000000 0x3ad3a7644c000000 0x043fe71fe0000000 0x0043fe71fe000000

def z1022 : W := mkw 0x6edf7ef6c0000000 0x06edf7ef6c000000 0x6fffffffe0000000 0x06fffffffe000000

def z1023 : W := mkw 0x1c0081093e02de81 0x01c0081093e02de8 0x5c0000001e03ff8c 0x75c0000001e03ff8

def z1024 : W := mkw 0xefff7ef6d4b00140 0x3efff7ef6d4b0014 0xfffffffffffc0fff 0x9fffffffffffc0ff

def z1025 : W := mkw 0xefff7ef6c0940020 0xbefff7ef6c094002 0x6fffffffe01c0000 0x86fffffffe01c000

def z1026 : W := mkw 0x100081093fffbff6 0x8100081093fffbff 0x900000001fffffff 0xf900000001ffffff

def z1027 : W := mkw 0x42c588bb086285d2 0x042c588bb086285d 0xebc798ff18e00ff9 0x1ebc798ff18e00ff

def z1028 : W := mkw 0x1d2a574496944a21 0x91d2a574496944a2 0x04380700061c0004 0x804380700061c000

def z1029 : W := mkw 0x1d625c8494b00340 0x91d625c8494b0034 0x6dc7ff1ff8e00389 0x16dc7ff1ff8e0038

def z1030 : W := mkw 0xcfb7e0321ddb6012 0x4cfb7e0321ddb601 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z1031 : W := mkw 0xbd3a7744f69c7a25 0x4bd3a7744f69c7a2 0x04386700e61c7004 0xa04386700e61c700

def z1032 : W := mkw 0x100081093fdffeb5 0x4100081093fdffeb 0x900000001fffffff 0xf900000001ffffff

def z1033 : W := mkw 0xafb7e004dddb6000 0x6afb7e004dddb600 0x5fffe000fffff00f 0xe5fffe000fffff00

def z1034 : W := mkw 0xefff7ef6c1fd2160 0xfefff7ef6c1fd216 0xefffffffe1fc0073 0x8efffffffe1fc007

def z1035 : W := mkw 0xefff7ef6c1492000 0x7efff7ef6c149200 0x6fffffffe0000000 0x06fffffffe000000

def z1036 : W := mkw 0x40c1888b096385d2 0x040c1888b096385d 0xfbc398e719e38ffb 0x5fbc398e719e38ff

def z1037 : W := mkw 0xefff7ef6c1010000 0x3efff7ef6c101000 0x7fffffffe1038002 0x47fffffffe103800

def z1038 : W := mkw 0x0c425c8480200140 0x00c425c848020014 0xffc7fffff9e00ffb 0x1ffc7fffff9e00ff

def z1039 : W := mkw 0xdde3dc879cb243c1 0xbdde3dc879cb243c 0x09c3980718e00389 0x109c3980718e0038

def z1040 : W := mkw 0xe2976036c0000000 0x2e2976036c000000 0x6407e71fe0000000 0x06407e71fe000000

def z1041 : W := mkw 0xefff7ef6c1f92152 0x7efff7ef6c1f9215 0xefffffffe1fc0073 0x8efffffffe1fc007

def z1042 : W := mkw 0x0c02540494004000 0x00c0254049400400 0x6c07ff1fe6007004 0x26c07ff1fe600700

def z1043 : W := mkw 0x1d6a5fc016b44b60 0x91d6a5fc016b44b6 0xfff87fe01ffc7fff 0xbfff87fe01ffc7ff

def z1044 : W := mkw 0x0000140480000000 0x0000014048000000 0x68079f1fe0000000 0x068079f1fe000000

def z1045 : W := mkw 0x42c588b3086201c2 0x042c588b3086201c 0xfbc798ff19e00ffb 0x1fbc798ff19e00ff

def z1046 : W := mkw 0xefb77436c0000000 0x2efb77436c000000 0x6fffff1fe0000000 0x06fffff1fe000000

def z1047 : W := mkw 0x42c588bb096ba5d2 0x042c588bb096ba5d 0xfbc798ff1fffffff 0xffbc798ff1ffffff

def z1048 : W := mkw 0x0295200001492000 0x0029520000149200 0x57fc600007fff007 0xe57fc600007fff00

def z1049 : W := mkw 0xdde3dc869cf24340 0xfdde3dc869cf2434 0x09c3980718e00389 0x109c3980718e0038

def z1050 : W := mkw 0x00080348230dbc34 0x000080348230dbc3 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z1051 : W := mkw 0xe3fd3ef6c0000000 0x3e3fd3ef6c000000 0x6bff9fffe0000000 0x06bff9fffe000000

def z1052 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x0dffff1fe0000000 0x00dffff1fe000000

def z1053 : W := mkw 0x40c188bb096385d2 0x040c188bb096385d 0xb9c398ff19e38ffb 0x5b9c398ff19e38ff

def z1054 : W := mkw 0x012080001ddb6000 0x4012080001ddb600 0x13f800001ffff00f 0xe13f800001ffff00

def z1055 : W := mkw 0x100081093e02de81 0x0100081093e02de8 0x780018001e03ff8c 0x7780018001e03ff8

def z1056 : W := mkw 0xe3fd2af241f92152 0x7e3fd2af241f9215 0x83f800e001fc0073 0x883f800e001fc007

def z1057 : W := mkw 0xe3ff6af6c0000000 0x3e3ff6af6c000000 0x67ffe7ffe0000000 0x067ffe7ffe000000

def z1058 : W := mkw 0xefb7e0325ddb6000 0x6efb7e0325ddb600 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z1059 : W := mkw 0x0d680ac014b40160 0x90d680ac014b4016 0xfff818e01ffc0fff 0x9fff818e01ffc0ff

def z1060 : W := mkw 0x1002d50daa02de81 0x01002d50daa02de8 0x7407ff1fe603ff84 0x77407ff1fe603ff8

def z1061 : W := mkw 0xeedf7ef6c0000000 0x3eedf7ef6c000000 0x6c07ffffe0000000 0x06c07ffffe000000

def z1062 : W := mkw 0x11680bc016b40b60 0x911680bc016b40b6 0xf7f807e01ffc0fff 0x9f7f807e01ffc0ff

def z1063 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0x7e3fff1fff1fff8e 0xf7e3fff1fff1fff8

def z1064 : W := mkw 0x100081093ed2de81 0x4100081093ed2de8 0x100000001ee3ff8d 0x7100000001ee3ff8

def z1065 : W := mkw 0x8fb7740481d92000 0x48fb7740481d9200 0x6fffff1fe1fc0003 0x86fffff1fe1fc000

def z1066 : W := mkw 0xe29f7676c0000000 0x3e29f7676c000000 0x0007e71fe0000000 0x00007e71fe000000

def z1067 : W := mkw 0xedfb7ef6c0000000 0x3edfb7ef6c000000 0x2dfbffffe0000000 0x02dfbffffe000000

def z1068 : W := mkw 0x2e167434c0000000 0x02e167434c000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z1069 : W := mkw 0x229d2378634dbc34 0x0229d2378634dbc3 0xf7fc67f8e7fffc77 0xef7fc67f8e7fffc7

def z1070 : W := mkw 0x0285803909438490 0x0028580390943849 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z1071 : W := mkw 0x42c508bb002085d2 0x042c508bb002085d 0xfbc798ff19e00ffb 0x1fbc798ff19e00ff

def z1072 : W := mkw 0xefff7ef6d4b40160 0xbefff7ef6d4b4016 0xfffffffffffc007f 0x8fffffffffffc007

def z1073 : W := mkw 0xefff7ef6d4000000 0x3efff7ef6d400000 0x7ffffffffe00000c 0x07ffffffffe00000

def z1074 : W := mkw 0xefff7ef6c0082000 0x3efff7ef6c008200 0x6fffffffe61c7004 0xa6fffffffe61c700

def z1075 : W := mkw 0xefff7ef6c00c2024 0x3efff7ef6c00c202 0x6fffffffe01c0000 0x86fffffffe01c000

def z1076 : W := mkw 0x629d237a630dbc34 0x0629d237a630dbc3 0xf63fe7ffe71ffc76 0xef63fe7ffe71ffc7

def z1077 : W := mkw 0x40c18883086201c2 0x040c18883086201c 0xa9c398e718e00ff9 0x1a9c398e718e00ff

def z1078 : W := mkw 0xefff7ef6d4904000 0x7efff7ef6d490400 0x6fffffffe0000000 0x06fffffffe000000

def z1079 : W := mkw 0x1d681fc036b41b60 0x91d681fc036b41b6 0xfff87fe0fffc7fff 0xbfff87fe0fffc7ff

def z1080 : W := mkw 0x1d28174016940a20 0x01d28174016940a2 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z1081 : W := mkw 0x8d32740480000000 0x08d3274048000000 0x6c3fff1fe0000000 0x06c3fff1fe000000

def z1082 : W := mkw 0x0002c10daa02dc81 0x00002c10daa02dc8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z1083 : W := mkw 0x42c588bb096385d2 0x042c588bb096385d 0xabc398ff19e00ffb 0x1abc398ff19e00ff

def z1084 : W := mkw 0x6295a03b494ba496 0x06295a03b494ba49 0x0007801f00038000 0x40007801f0003800

def z1085 : W := mkw 0xefff7ef6c1f50172 0xbefff7ef6c1f5017 0xefffffffe1fc0073 0x8efffffffe1fc007

def z1086 : W := mkw 0xffff7ef6d4b00340 0xbffff7ef6d4b0034 0xfffffffff9e00ffb 0x1fffffffff9e00ff

def z1087 : W := mkw 0xefff7ef6c1410012 0x3efff7ef6c141001 0x6fffffffe0000000 0x06fffffffe000000

def z1088 : W := mkw 0xe297e03fe94bb496 0x2e297e03fe94bb49 0x0007e01fe003f000 0x60007e01fe003f00

def z1089 : W := mkw 0x221c22784109a410 0x0221c22784109a41 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z1090 : W := mkw 0xefff7ef6c0240160 0xbefff7ef6c024016 0xefffffffe0000070 0x0efffffffe000007

def z1091 : W := mkw 0xe3fd2af241fd2176 0x4e3fd2af241fd217 0x83f800e001fc0073 0x883f800e001fc007

def z1092 : W := mkw 0xe2977436c0000000 0x2e2977436c000000 0x2007ff1fe0000000 0x02007ff1fe000000

def z1093 : W := mkw 0x8fb7f4049ddb6000 0x48fb7f4049ddb600 0x5ffff8071ffff00f 0xe5ffff8071ffff00

def z1094 : W := mkw 0xefff7ef6c0000000 0x3efff7ef6c000000 0x29c7ffffe0000000 0x029c7ffffe000000

def z1095 : W := mkw 0x8fff7ec480000000 0x18fff7ec48000000 0x6fffffffe0000000 0x06fffffffe000000

def z1096 : W := mkw 0x70481fffe2249ff7 0x070481fffe2249ff 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z1097 : W := mkw 0xefbf6276c0000000 0x2efbf6276c000000 0x6fffe7ffe0000000 0x06fffe7ffe000000

def z1098 : W := mkw 0x2c0a5644c0000000 0x32c0a5644c000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z1099 : W := mkw 0x6e5e7ef6c0000000 0x36e5e7ef6c000000 0x6e3fffffe0000000 0x06e3fffffe000000

def z1100 : W := mkw 0x1002d50dbe02de81 0x01002d50dbe02de8 0x3007ff1ffe03ff8c 0x73007ff1ffe03ff8

def z1101 : W := mkw 0x100081093fffffe1 0xc100081093fffffe 0x900000001fffffff 0xf900000001ffffff

def z1102 : W := mkw 0x0334200001992000 0x0033420000199200 0x57fc600007fff007 0xe57fc600007fff00

def z1103 : W := mkw 0xe29f6276c0000000 0x2e29f6276c000000 0x043fe71fe0000000 0x0043fe71fe000000

def z1104 : W := mkw 0xbd3a7744f6945a21 0xbbd3a7744f6945a2 0x04386700e61c7004 0xa04386700e61c700

def z1105 : W := mkw 0x0c0a564480000000 0x00c0a56448000000 0x6e3fffffe0000000 0x06e3fffffe000000

def z1106 : W := mkw 0xe3ff7ef6c0000000 0x3e3ff7ef6c000000 0x23ffffffe0000000 0x023ffffffe000000

def z1107 : W := mkw 0xe3fd2af241bd2174 0xbe3fd2af241bd217 0x83f800e001fc0073 0x883f800e001fc007

def z1108 : W := mkw 0xe2d5a8bb496385d2 0x2e2d5a8bb496385d 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z1109 : W := mkw 0x10481fc822249f60 0x910481fc822249f6 0xa0001ff8e0000ff0 0x1a0001ff8e0000ff

def z1110 : W := mkw 0x0f34a0001ddb6000 0x40f34a0001ddb600 0x5ffc60001ffff00f 0xe5ffc60001ffff00

def z1111 : W := mkw 0x1d22d50dbe92de81 0x01d22d50dbe92de8 0x7dc7ff1ffee3ff8d 0x77dc7ff1ffee3ff8

def z1112 : W := mkw 0x1002d50daa02de81 0x01002d50daa02de8 0x7807ff1ff803ff88 0x77807ff1ff803ff8

def z1113 : W := mkw 0x2c0a5674c0000000 0x02c0a5674c000000 0x6c07ffffe0000000 0x06c07ffffe000000

def z1114 : W := mkw 0x021c2348230dbc20 0x0021c2348230dbc2 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z1115 : W := mkw 0x1c481fc016240b60 0x01c481fc016240b6 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z1116 : W := mkw 0x4cc35c8680000000 0x04cc35c868000000 0x6dc7ff1fe0000000 0x06dc7ff1fe000000

def z1117 : W := mkw 0xc297e03fa94bf493 0x4c297e03fa94bf49 0x0007e01fe003f000 0x60007e01fe003f00

def z1118 : W := mkw 0x1d601c8014b00340 0x91d601c8014b0034 0xfff818e01ffc0fff 0x9fff818e01ffc0ff

def z1119 : W := mkw 0x8f36600015996000 0x48f3660001599600 0x5ffc60001ffff00f 0xe5ffc60001ffff00

def z1120 : W := mkw 0x42c51cb680000000 0x042c51cb68000000 0x6bc79fffe0000000 0x06bc79fffe000000

def z1121 : W := mkw 0x70481ffee2249f74 0xb70481ffee2249f7 0xa0001fffe0000ff0 0x1a0001fffe0000ff

def z1122 : W := mkw 0xedfb7ec6c0000000 0x3edfb7ec6c000000 0x6dffff1fe0000000 0x06dffff1fe000000

def z1123 : W := mkw 0x221c2270410d2034 0x0221c2270410d203 0xf63c67f8e71ff076 0xef63c67f8e71ff07

def z1124 : W := mkw 0xefff7ef6c0600142 0x3efff7ef6c060014 0x6fffffffe0e00001 0x06fffffffe0e0000

def z1125 : W := mkw 0xffff7ef6c0200340 0xbffff7ef6c020034 0x6fffffffe0000380 0x16fffffffe000038

def z1126 : W := mkw 0x0c425c8480000000 0x00c425c848000000 0x6fc7ffffe0000000 0x06fc7ffffe000000

def z1127 : W := mkw 0x83b7e0001ddb6000 0x483b7e0001ddb600 0x13ffe0001ffff00f 0xe13ffe0001ffff00

def z1128 : W := mkw 0x104089893e22dfc1 0x0104089893e22dfc 0xfbc018e01fe3ffff 0x7fbc018e01fe3fff

def z1129 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0x7fc7ff1fffe3ff8f 0x77fc7ff1fffe3ff8

def z1130 : W := mkw 0x83b7e00009db6000 0x483b7e00009db600 0x57ffe00007fff007 0xe57ffe00007fff00

def z1131 : W := mkw 0xcff77cb680000000 0x0cff77cb68000000 0x6fffffffe0000000 0x06fffffffe000000

def z1132 : W := mkw 0xe29f6276c0000000 0x2e29f6276c000000 0x2007e7ffe0000000 0x02007e7ffe000000

def z1133 : W := mkw 0x8297e000094b6000 0x48297e000094b600 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z1134 : W := mkw 0x20480bf862249d74 0x020480bf862249d7 0xa0001ff8e0000ff0 0x1a0001ff8e0000ff

def z1135 : W := mkw 0xefff6af240000000 0x0efff6af24000000 0x6fffffffe0000000 0x06fffffffe000000

def z1136 : W := mkw 0x404088bb082285d2 0x0404088bb082285d 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z1137 : W := mkw 0x42c588bb096385d2 0x042c588bb096385d 0xffc7fffff9e38ffb 0x5ffc7fffff9e38ff

def z1138 : W := mkw 0x1d681fc496b40b60 0x91d681fc496b40b6 0xfff81ffffffc0fff 0x9fff81ffffffc0ff

def z1139 : W := mkw 0x9fb7f4059ddb6281 0x49fb7f4059ddb628 0x7fffff1ffffff38f 0xf7fffff1ffffff38

def z1140 : W := mkw 0x0d6a5ec480b40160 0x90d6a5ec480b4016 0xefffffffe1fc0073 0x8efffffffe1fc007

def z1141 : W := mkw 0x0d20000015992000 0x00d2000001599200 0x5ff800001ffff00f 0xe5ff800001ffff00

def z1142 : W := mkw 0x100081092b639fd3 0x0100081092b639fd 0x9000000019e38ffb 0x59000000019e38ff

def z1143 : W := mkw 0xefff7ef6c0900000 0x3efff7ef6c090000 0x6fffffffe1fc0003 0x86fffffffe1fc000

def z1144 : W := mkw 0x1c0095093e02de81 0x01c0095093e02de8 0x180018001e03ff8c 0x7180018001e03ff8

def z1145 : W := mkw 0x6c025436c0000000 0x26c025436c000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z1146 : W := mkw 0xe297e03fc94be492 0x6e297e03fc94be49 0x0007e01fe003f000 0x60007e01fe003f00

def z1147 : W := mkw 0x62d5a8bb496ba5d6 0x062d5a8bb496ba5d 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z1148 : W := mkw 0xefff7ef6c0200140 0x3efff7ef6c020014 0xefffffffe0000ff0 0x1efffffffe0000ff

def z1149 : W := mkw 0x1000950daa029e81 0x01000950daa029e8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z1150 : W := mkw 0x9d6a5fc496b40b60 0xb9d6a5fc496b40b6 0xfff81fe01ffc0fff 0x9fff81fe01ffc0ff

def z1151 : W := mkw 0x40c1888b086285c2 0x040c1888b086285c 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z1152 : W := mkw 0xe2df6af6c0000000 0x2e2df6af6c000000 0x6fffffffe0000000 0x06fffffffe000000

def z1153 : W := mkw 0xedeb5ef6c0000000 0x3edeb5ef6c000000 0x6dc7ffffe0000000 0x06dc7ffffe000000

def z1154 : W := mkw 0x60481ef6c0000000 0x360481ef6c000000 0x68079fffe0000000 0x068079fffe000000

def z1155 : W := mkw 0x1d22d50dbe92de81 0x01d22d50dbe92de8 0x7c3fff1ffe1fff8c 0xf7c3fff1ffe1fff8

def z1156 : W := mkw 0x1c02d50dbe92de81 0x01c02d50dbe92de8 0x7c07ff1fffffff8f 0xf7c07ff1fffffff8

def z1157 : W := mkw 0x000081093ffffdf6 0x4000081093ffffdf 0x900000001fffffff 0xf900000001ffffff

def z1158 : W := mkw 0x42c588bb096385d2 0x042c588bb096385d 0xffff98ff1fff8fff 0xdffff98ff1fff8ff

def z1159 : W := mkw 0x0c02c1093e02dc80 0x00c02c1093e02dc8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z1160 : W := mkw 0x40c1088200200140 0x040c108820020014 0xfbc398e719e00ffb 0x1fbc398e719e00ff

def z1161 : W := mkw 0x8db3e0001cda6000 0x48db3e0001cda600 0x5dffe0001efff00d 0xe5dffe0001efff00

def z1162 : W := mkw 0x8fb7f4001ddb6000 0x48fb7f4001ddb600 0x7fffff001ffff00f 0xe7fffff001ffff00

def z1163 : W := mkw 0x1d2081093e92de81 0x01d2081093e92de8 0x5ff800001fffff8f 0xf5ff800001fffff8

def z1164 : W := mkw 0x000081092b0ffcb5 0x0000081092b0ffcb 0x90000000071ffc76 0xe90000000071ffc7

def z1165 : W := mkw 0x8fb5200015d92000 0x48fb5200015d9200 0x5ffc60001ffff00f 0xe5ffc60001ffff00

def z1166 : W := mkw 0x9fb7f4001ddb6200 0x49fb7f4001ddb620 0x5ffff8001ffff38f 0xf5ffff8001ffff38

def z1167 : W := mkw 0x62c588bb696395d6 0x062c588bb696395d 0xfbc798fff9e38ffb 0x5fbc798fff9e38ff

def z1168 : W := mkw 0xefff7ef6d4004000 0x3efff7ef6d400400 0x6fffffffe6007004 0x26fffffffe600700

def z1169 : W := mkw 0x021421382309bc10 0x0021421382309bc1 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

def z1170 : W := mkw 0x8fb7e0001ddb6000 0x48fb7e0001ddb600 0x0dffe0001efff00d 0xe0dffe0001efff00

def z1171 : W := mkw 0x1c02550cb6009e00 0x01c02550cb6009e0 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z1172 : W := mkw 0x2f7e7ef4c0000000 0x12f7e7ef4c000000 0x6fffffffe0000000 0x06fffffffe000000

def z1173 : W := mkw 0x0fa7c0001dd34000 0x00fa7c0001dd3400 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z1174 : W := mkw 0x1c02d50dbe02de81 0x01c02d50dbe02de8 0x0c07ff1ffe03f38c 0x70c07ff1ffe03f38

def z1175 : W := mkw 0x1c02540494004201 0x01c0254049400420 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z1176 : W := mkw 0x1c02d4059c024281 0x01c02d4059c02428 0x7c07ff1ffe03f38c 0x77c07ff1ffe03f38

def z1177 : W := mkw 0x0d625c8480000000 0x10d625c848000000 0x6dc7ff1fe0000000 0x06dc7ff1fe000000

def z1178 : W := mkw 0x100081093e0efea5 0x0100081093e0efea 0x100000001e1fff8c 0xf100000001e1fff8

def z1179 : W := mkw 0xcde3dc879cf241c2 0x7cde3dc879cf241c 0x09c3980718e00389 0x109c3980718e0038

def z1180 : W := mkw 0x0d22c0001ddb6000 0x40d22c0001ddb600 0x5fffe0001ffff00f 0xe5fffe0001ffff00

def z1181 : W := mkw 0x0160088000b00140 0x00160088000b0014 0xfbf818e019fc0ffb 0x9fbf818e019fc0ff

def z1182 : W := mkw 0x100081093e02de81 0x0100081093e02de8 0x0000000018000f88 0x10000000018000f8

def z1183 : W := mkw 0x1c02d50dbed2de81 0x41c02d50dbed2de8 0x7c07ff1ffee3ff8d 0x77c07ff1ffee3ff8

def z1184 : W := mkw 0x00408889096385d2 0x000408889096385d 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z1185 : W := mkw 0x8fb7e0301ddb6000 0x48fb7e0301ddb600 0x7fffe0f81ffff00f 0xe7fffe0f81ffff00

def z1186 : W := mkw 0x1c02d50dbe06dea1 0x01c02d50dbe06dea 0xfc07ff1fff1ffffe 0xffc07ff1fff1ffff

def z1187 : W := mkw 0x9d22d50dbe92de81 0x49d22d50dbe92de8 0x7c07ff1ffe03ff8c 0x77c07ff1ffe03ff8

def z1188 : W := mkw 0xe3fd2af2416d2176 0x3e3fd2af2416d217 0x83f800e001fc0073 0x883f800e001fc007

def z1189 : W := mkw 0x4c425c8680000000 0x34c425c868000000 0x6c07ff1fe0000000 0x06c07ff1fe000000

def z1190 : W := mkw 0x100081093e26dfe1 0x8100081093e26dfe 0x900000001e03fffc 0x7900000001e03fff

def z1191 : W := mkw 0x0d22540494900000 0x00d2254049490000 0x7fffff1ffffc000f 0x87fffff1ffffc000

def z1192 : W := mkw 0xe2df7ef6c0000000 0x3e2df7ef6c000000 0x663fffffe0000000 0x0663fffffe000000

def z1193 : W := mkw 0x9d3a7744b69c7a21 0xd9d3a7744b69c7a2 0x04386700e61c7004 0xa04386700e61c700

def z1194 : W := mkw 0x42c588bb296bb5d6 0x042c588bb296bb5d 0xfbc798ff19e3fffb 0x7fbc798ff19e3fff

def z1195 : W := mkw 0x0214200001092000 0x0021420000109200 0x5ffc60001ffff00f 0xe5ffc60001ffff00

def z1196 : W := mkw 0x42d5a8bb096ba5d2 0x042d5a8bb096ba5d 0xfbff98ff19ff8ffb 0xdfbff98ff19ff8ff

def z1197 : W := mkw 0x100081093e02de81 0x0100081093e02de8 0x000000000603f004 0x6000000000603f00

def z1198 : W := mkw 0x100081093f4bfe81 0x4100081093f4bfe8 0x100000001e03ff8c 0x7100000001e03ff8

def z1199 : W := mkw 0x42c508b200000000 0x042c508b20000000 0x6fc7ffffe0000000 0x06fc7ffffe000000

def z1200 : W := mkw 0x42c588bb096385d2 0x042c588bb096385d 0xffc7f8ff1fe3ffff 0x7ffc7f8ff1fe3fff

def z1201 : W := mkw 0xefff7ef6c1410000 0x3efff7ef6c141000 0x6fffffffe1e00003 0x06fffffffe1e0000

def z1202 : W := mkw 0x000081092a02dc81 0x0000081092a02dc8 0x100000000603fc04 0x6100000000603fc0

def z1203 : W := mkw 0xc2d5a8bb096ba5d2 0x4c2d5a8bb096ba5d 0xfbc798ff19e38ffb 0x5fbc798ff19e38ff

def z1204 : W := mkw 0x8d32740494986000 0x48d3274049498600 0x6c3fff1fe61c7004 0xa6c3fff1fe61c700

def z1205 : W := mkw 0x9d2a574496940a20 0xb9d2a574496940a2 0x04380700061c0004 0x804380700061c000

def z1206 : W := mkw 0x8da3c0001ddb6000 0x48da3c0001ddb600 0x5ffb80001ffff00f 0xe5ffb80001ffff00

def z1207 : W := mkw 0x221c2370430d2820 0x0221c2370430d282 0xf63c67f8e71ffc76 0xef63c67f8e71ffc7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z7,z4,z6]),(1,[z0,z1,z2,z8,z4,z6])],[(0,[z9,z10,z1,z2,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z12,z6]),(0,[z13,z0,z1,z2,z3,z14,z4]),(0,[z15,z16,z1,z2,z3,z4,z6]),(0,[z0,z1,z17,z18,z3,z4,z6])],[(1,[z19,z20,z2,z3,z4,z6]),(0,[z0,z1,z2,z2,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z21,z6]),(0,[z0,z1,z22,z2,z3,z4,z6]),(0,[z0,z1,z2,z23,z24,z4,z6])],[(0,[z0,z1,z2,z25,z3,z4,z6]),(1,[z0,z1,z17,z18,z4,z6]),(0,[z0,z1,z2,z26,z3,z4,z6])],[(1,[z0,z1,z2,z27,z3,z6]),(1,[z0,z1,z2,z3,z4,z28]),(0,[z0,z1,z2,z3,z29,z6,z30])],[(0,[z31,z0,z1,z2,z3,z4,z6]),(0,[z32,z13,z0,z1,z2,z3,z4]),(0,[z33,z13,z0,z1,z2,z3,z4]),(1,[z0,z1,z2,z34,z4,z6]),(0,[z33,z0,z1,z2,z35,z4,z6]),(0,[z36,z0,z1,z2,z3,z4,z37]),(0,[z0,z1,z2,z3,z4,z38,z6]),(0,[z39,z0,z1,z2,z3,z4,z6])],[(0,[z33,z40,z0,z1,z2,z4,z6]),(0,[z0,z1,z41,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z18,z4,z44,z6]),(0,[z0,z1,z2,z3,z4,z45,z6]),(0,[z46,z0,z1,z2,z3,z29,z6])]],
   [[(0,[z10,z11,z0,z1,z2,z3,z4]),(0,[z47,z48,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z49,z4,z6]),(0,[z50,z0,z1,z2,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z4,z51]),(0,[z52,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z53]),(1,[z0,z1,z2,z3,z4,z54]),(1,[z0,z55,z2,z56,z4,z6]),(0,[z0,z1,z2,z3,z4,z57,z6])],[(0,[z58,z0,z1,z2,z3,z59,z6]),(0,[z0,z1,z2,z3,z4,z6,z60]),(0,[z0,z55,z1,z2,z26,z4,z6]),(0,[z0,z1,z2,z61,z3,z4,z6]),(0,[z62,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z63])],[(0,[z0,z1,z64,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z65,z4,z59]),(0,[z66,z0,z1,z2,z3,z4,z6]),(0,[z13,z0,z1,z67,z2,z3,z4]),(0,[z0,z68,z1,z69,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z70]),(0,[z0,z1,z2,z3,z71,z4,z6]),(0,[z0,z1,z72,z2,z3,z4,z6]),(1,[z0,z1,z2,z26,z4,z73])],[(0,[z0,z1,z74,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z75,z4,z6]),(0,[z76,z11,z0,z1,z2,z3,z4]),(0,[z77,z0,z1,z69,z3,z4,z6]),(0,[z0,z1,z2,z78,z3,z4,z6]),(0,[z0,z1,z2,z3,z79,z4,z6]),(0,[z0,z1,z2,z3,z4,z80,z6]),(0,[z81,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z82,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z83]),(0,[z11,z0,z1,z2,z18,z3,z4]),(0,[z13,z0,z1,z2,z84,z3,z4]),(0,[z85,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z86,z6])],[(0,[z87,z0,z1,z2,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z4,z88]),(0,[z13,z0,z1,z2,z3,z4,z89]),(0,[z90,z0,z1,z2,z3,z4,z91]),(0,[z0,z1,z2,z3,z92,z4,z6])],[(0,[z93,z0,z1,z20,z3,z4,z6]),(1,[z0,z1,z2,z3,z94,z6]),(0,[z0,z1,z95,z2,z3,z4,z6]),(0,[z36,z0,z2,z3,z4,z37,z6]),(0,[z0,z1,z2,z3,z4,z6,z96]),(0,[z0,z1,z2,z3,z4,z6,z97])]],
   [[(0,[z0,z1,z2,z3,z98,z4,z6])],[(1,[z47,z1,z99,z3,z4,z6]),(0,[z0,z1,z3,z4,z100,z6,z51]),(0,[z0,z1,z2,z3,z29,z4,z100])],[(0,[z0,z1,z2,z101,z3,z4,z6]),(0,[z102,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z14,z4,z103,z6])],[(0,[z0,z1,z2,z104,z99,z3,z4]),(0,[z0,z1,z2,z3,z105,z4,z6]),(0,[z0,z1,z2,z3,z106,z4,z6]),(0,[z13,z0,z1,z107,z2,z3,z4]),(0,[z90,z13,z0,z1,z2,z3,z4])],[(1,[z108,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z109,z6])],[(0,[z19,z0,z20,z2,z3,z4,z6]),(0,[z110,z0,z1,z2,z99,z3,z4]),(0,[z0,z1,z111,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z112,z4,z6])],[(0,[z113,z0,z1,z2,z3,z4,z6]),(0,[z114,z0,z1,z2,z3,z4,z6]),(0,[z11,z115,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z116,z4,z6]),(0,[z46,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z117,z6]),(0,[z0,z1,z2,z3,z4,z6,z118])]],
   [[(0,[z0,z119,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z120,z3,z4,z6]),(0,[z13,z0,z1,z17,z2,z3,z4])],[(0,[z121,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z122,z6]),(0,[z36,z13,z0,z1,z2,z3,z4]),(0,[z123,z0,z1,z2,z3,z4,z6])],[(0,[z11,z1,z2,z3,z4,z6,z60]),(0,[z13,z0,z1,z2,z3,z124,z4]),(0,[z125,z0,z1,z2,z3,z4,z6]),(0,[z126,z0,z1,z2,z3,z4,z6]),(0,[z127,z0,z1,z67,z2,z3,z4]),(0,[z0,z1,z2,z3,z29,z4,z51])],[(0,[z40,z0,z128,z2,z3,z4,z6]),(0,[z129,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z130,z37]),(0,[z131,z0,z1,z2,z3,z4,z6])],[(0,[z33,z11,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z132,z3,z4,z6]),(0,[z0,z1,z133,z2,z3,z4,z6])],[(0,[z11,z0,z1,z2,z3,z134,z4]),(0,[z0,z1,z2,z3,z134,z4,z135]),(1,[z115,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z136,z4,z6]),(0,[z0,z1,z2,z3,z4,z51,z30]),(0,[z0,z1,z2,z3,z137,z4,z6])],[(0,[z0,z1,z2,z3,z138,z4,z6]),(0,[z139,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z140,z4,z6]),(0,[z0,z1,z2,z3,z4,z141,z6])],[(0,[z142,z0,z1,z2,z3,z4,z6]),(0,[z143,z0,z1,z2,z3,z4,z6]),(0,[z144,z1,z2,z3,z4,z59,z6]),(0,[z0,z1,z145,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z146,z4,z6]),(1,[z0,z1,z2,z3,z147,z4]),(0,[z144,z13,z0,z1,z2,z3,z4]),(1,[z77,z0,z69,z3,z4,z6])],[(0,[z148,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z149,z2,z3,z4,z6]),(0,[z150,z13,z0,z1,z2,z3,z4]),(0,[z0,z68,z1,z2,z3,z4,z6]),(0,[z0,z68,z1,z107,z3,z4,z6]),(0,[z151,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z152,z6]),(0,[z153,z0,z1,z2,z3,z4,z6]),(0,[z90,z0,z1,z2,z3,z134,z6]),(0,[z11,z154,z0,z1,z2,z3,z4]),(0,[z77,z0,z1,z2,z3,z4,z6]),(0,[z77,z0,z1,z107,z3,z4,z6]),(0,[z0,z1,z2,z3,z155,z4,z6]),(0,[z156,z0,z1,z2,z3,z4,z6])],[(0,[z157,z0,z1,z2,z3,z4,z6]),(0,[z154,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z158,z6]),(0,[z9,z1,z2,z3,z4,z59,z6]),(0,[z15,z154,z0,z2,z3,z4,z6]),(0,[z159,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z160,z6])],[(0,[z0,z1,z2,z3,z4,z161,z6]),(0,[z0,z1,z162,z2,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z4,z37]),(0,[z11,z0,z1,z2,z3,z4,z130]),(0,[z13,z0,z1,z163,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z164]),(0,[z0,z1,z2,z3,z4,z165,z6])],[(0,[z166,z0,z1,z2,z3,z4,z6]),(0,[z13,z0,z1,z2,z99,z3,z4]),(0,[z48,z0,z1,z2,z3,z4,z6]),(0,[z15,z0,z1,z2,z3,z4,z6]),(0,[z15,z0,z1,z2,z3,z88,z6]),(0,[z0,z1,z2,z3,z167,z4,z6]),(0,[z168,z0,z1,z2,z3,z4,z6]),(0,[z39,z0,z1,z2,z26,z3,z4])],[(0,[z0,z1,z169,z2,z3,z4,z6]),(0,[z19,z1,z20,z2,z3,z4,z6]),(0,[z90,z154,z0,z1,z2,z3,z6])]],
   [[(1,[z143,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z59,z6])],[(0,[z0,z1,z2,z3,z170,z4,z6]),(0,[z0,z1,z2,z3,z171,z4,z6]),(0,[z0,z68,z107,z2,z3,z4,z6]),(0,[z0,z1,z107,z2,z172,z4,z6]),(0,[z173,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z174,z6]),(1,[z0,z1,z2,z3,z175,z6])],[(1,[z0,z1,z2,z3,z176,z4]),(0,[z90,z11,z0,z1,z2,z3,z4])],[(0,[z10,z0,z1,z2,z3,z4,z177]),(0,[z0,z178,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z179,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z180]),(1,[z181,z0,z1,z2,z3,z4]),(0,[z11,z0,z1,z2,z3,z4,z12]),(0,[z0,z1,z2,z182,z3,z4,z6])],[(0,[z58,z1,z20,z2,z3,z4,z6]),(0,[z0,z183,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z184,z6])],[(0,[z185,z0,z1,z2,z3,z186,z6]),(0,[z0,z1,z2,z3,z187,z4,z6]),(0,[z188,z13,z0,z1,z2,z3,z4])],[(0,[z189,z0,z1,z2,z3,z4,z6]),(0,[z13,z0,z1,z2,z3,z4,z59]),(0,[z13,z0,z1,z2,z3,z190,z4]),(0,[z33,z0,z1,z2,z56,z4,z6]),(1,[z0,z2,z3,z4,z57,z6])],[(0,[z40,z0,z1,z2,z191,z4,z6]),(0,[z144,z0,z1,z2,z3,z134,z6]),(0,[z13,z0,z1,z2,z69,z3,z4]),(0,[z77,z33,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z192,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z193]),(0,[z0,z1,z2,z3,z4,z194,z6]),(0,[z0,z1,z2,z26,z3,z4,z30]),(0,[z0,z195,z1,z2,z3,z4,z6])]],
   [[(0,[z11,z185,z0,z1,z2,z3,z4]),(0,[z196,z11,z0,z1,z2,z3,z4]),(0,[z13,z0,z1,z2,z3,z35,z4]),(0,[z0,z1,z2,z197,z3,z4,z6])],[(0,[z198,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z199]),(0,[z0,z1,z2,z3,z4,z37,z6]),(0,[z200,z0,z1,z2,z3,z4,z6])],[(0,[z201,z0,z1,z2,z3,z4,z6]),(0,[z10,z0,z2,z3,z4,z6,z202]),(1,[z0,z1,z2,z203,z4,z6]),(0,[z204,z0,z1,z2,z3,z4,z6])],[(0,[z15,z58,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z205,z3,z4,z6]),(0,[z11,z0,z0,z1,z2,z3,z4]),(0,[z206,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z207,z3,z4,z6]),(0,[z0,z1,z2,z203,z3,z4,z6]),(1,[z208,z0,z1,z2,z3,z6])],[(0,[z144,z154,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z175,z6]),(0,[z0,z209,z1,z2,z3,z4,z6])],[(0,[z10,z0,z1,z2,z3,z4,z210]),(0,[z0,z55,z1,z2,z211,z4,z6]),(0,[z212,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z100,z6])],[(0,[z10,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z213,z3,z191,z4,z6]),(0,[z0,z214,z1,z2,z3,z4,z6]),(0,[z0,z1,z215,z2,z3,z4,z6]),(0,[z216,z0,z1,z2,z3,z4,z6])],[(0,[z217,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z218,z4,z6]),(0,[z0,z1,z2,z3,z29,z4,z37]),(0,[z0,z1,z2,z3,z4,z219,z6]),(0,[z0,z1,z2,z220,z3,z4,z6])]],
   [[(0,[z13,z0,z1,z20,z2,z3,z4]),(0,[z0,z1,z2,z221,z3,z4,z6])],[(0,[z10,z36,z0,z2,z3,z4,z6]),(1,[z11,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z222,z6]),(0,[z0,z1,z2,z3,z4,z223,z6]),(0,[z0,z1,z2,z224,z3,z4,z6]),(0,[z225,z0,z2,z3,z211,z4,z6]),(0,[z0,z226,z1,z2,z3,z4,z6]),(0,[z0,z227,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z210]),(0,[z228,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z229]),(0,[z0,z230,z1,z2,z3,z4,z6]),(0,[z0,z1,z67,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z231,z4,z6])],[(0,[z48,z11,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z6]),(0,[z232,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z56,z3,z35,z4,z6]),(0,[z0,z1,z2,z3,z4,z73,z202]),(0,[z0,z1,z2,z3,z14,z4,z6])],[(0,[z9,z11,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z89,z6]),(0,[z11,z0,z1,z2,z3,z4,z73]),(0,[z13,z0,z1,z2,z3,z170,z4]),(0,[z76,z0,z1,z3,z211,z4,z6]),(0,[z0,z1,z2,z3,z167,z211,z4])],[(0,[z108,z0,z1,z20,z2,z3,z6]),(0,[z0,z68,z1,z2,z3,z4,z28])],[(0,[z233,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z234,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z235]),(0,[z0,z1,z236,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z134,z4,z6]),(0,[z0,z1,z2,z237,z3,z4,z6]),(0,[z154,z0,z2,z3,z190,z4,z6]),(0,[z0,z1,z2,z23,z3,z24,z6])],[(0,[z0,z1,z2,z3,z4,z238,z6]),(0,[z239,z0,z1,z2,z3,z4,z6]),(0,[z76,z0,z1,z17,z3,z4,z6]),(0,[z0,z1,z2,z240,z3,z4,z6]),(1,[z0,z1,z2,z23,z24,z6]),(0,[z241,z0,z1,z2,z3,z4,z6])]],
   [[(1,[z0,z1,z2,z3,z186,z6]),(0,[z0,z1,z2,z3,z4,z242,z6]),(0,[z0,z1,z243,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z244,z4,z6])],[(1,[z0,z119,z1,z3,z4,z6]),(0,[z0,z1,z245,z2,z3,z4,z6]),(0,[z0,z1,z246,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z167,z4])],[(0,[z0,z1,z2,z3,z4,z247,z6]),(0,[z0,z1,z2,z3,z4,z248,z6]),(0,[z208,z0,z1,z2,z3,z211,z6]),(0,[z46,z0,z1,z2,z3,z4,z30])],[(0,[z0,z1,z249,z2,z3,z4,z6])],[(0,[z250,z0,z1,z20,z2,z3,z4]),(0,[z0,z1,z2,z213,z3,z4,z6]),(0,[z251,z0,z1,z2,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z29,z4]),(0,[z0,z1,z2,z252,z3,z4,z6]),(0,[z208,z0,z1,z2,z3,z4,z6]),(0,[z0,z253,z1,z2,z3,z4,z6])],[(0,[z181,z0,z1,z2,z3,z4,z6]),(0,[z254,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z23,z211,z4,z6]),(0,[z0,z1,z2,z3,z255,z4,z6]),(0,[z0,z1,z2,z26,z4,z6,z73])],[(0,[z256,z0,z1,z2,z3,z4,z6]),(0,[z40,z0,z1,z2,z213,z4,z6]),(0,[z0,z1,z2,z3,z4,z257,z6]),(0,[z13,z0,z1,z2,z23,z3,z4]),(0,[z13,z0,z1,z2,z3,z4,z51]),(1,[z0,z1,z2,z172,z4,z6]),(0,[z0,z1,z2,z3,z4,z258,z6]),(0,[z39,z0,z1,z2,z3,z4,z202]),(0,[z259,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z104,z3,z4]),(0,[z0,z1,z2,z3,z4,z260,z6]),(0,[z0,z1,z17,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z211,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z177,z6]),(0,[z0,z1,z2,z99,z3,z4,z6]),(0,[z261,z13,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z262,z4,z6]),(1,[z0,z1,z2,z263,z4,z6])],[(0,[z0,z1,z264,z2,z3,z4,z6]),(0,[z13,z0,z1,z2,z3,z265,z4]),(0,[z0,z1,z2,z266,z3,z4,z6]),(0,[z0,z16,z1,z2,z3,z4,z6]),(0,[z0,z1,z267,z2,z3,z4,z6])],[(0,[z268,z0,z1,z2,z3,z4,z6]),(0,[z32,z0,z1,z2,z3,z4,z6]),(0,[z269,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z21,z4,z6]),(0,[z0,z1,z2,z3,z4,z270,z6]),(0,[z33,z0,z1,z2,z3,z4,z6]),(0,[z33,z0,z1,z2,z4,z130,z6]),(0,[z0,z1,z271,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z272,z4,z6])],[(0,[z11,z19,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z186,z6]),(0,[z46,z0,z1,z2,z3,z59,z6])],[(0,[z33,z0,z20,z2,z3,z4,z6]),(0,[z10,z0,z2,z56,z3,z4,z6]),(0,[z0,z1,z2,z213,z3,z4,z273]),(0,[z0,z1,z2,z3,z4,z6,z274]),(0,[z0,z1,z275,z2,z3,z4,z6]),(0,[z276,z1,z2,z3,z211,z4,z6])],[(0,[z268,z0,z1,z20,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z277,z6]),(0,[z278,z11,z0,z1,z2,z3,z4]),(0,[z11,z0,z1,z2,z3,z4,z60]),(1,[z39,z0,z1,z3,z4,z100])],[(0,[z279,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z280,z3,z4,z6]),(0,[z281,z0,z1,z2,z3,z4,z6])],[(0,[z282,z0,z1,z2,z3,z4,z6]),(0,[z283,z0,z1,z2,z3,z4,z37]),(1,[z36,z0,z2,z3,z4,z37]),(0,[z284,z0,z1,z2,z3,z4,z6]),(0,[z285,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z11,z11,z0,z1,z2,z3,z4]),(0,[z286,z0,z1,z2,z3,z4,z6]),(0,[z76,z0,z1,z2,z18,z4,z6]),(0,[z0,z1,z2,z3,z4,z287,z6])],[(0,[z11,z0,z1,z2,z3,z211,z4])],[(0,[z0,z1,z2,z288,z3,z4,z6]),(0,[z0,z289,z1,z2,z3,z4,z6]),(0,[z33,z0,z107,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z290,z6]),(0,[z9,z10,z0,z2,z3,z4,z6]),(0,[z11,z0,z291,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z292,z6]),(0,[z0,z1,z2,z3,z293,z4,z6]),(0,[z0,z1,z2,z3,z4,z294,z6])],[(0,[z9,z58,z1,z2,z3,z4,z6]),(0,[z0,z1,z295,z2,z3,z134,z6]),(0,[z0,z1,z2,z3,z4,z296,z6])],[(0,[z0,z1,z2,z3,z297,z4,z6]),(0,[z298,z0,z1,z2,z3,z4,z6]),(0,[z299,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z291,z2,z3,z4,z6]),(0,[z300,z0,z1,z2,z3,z4,z6]),(0,[z62,z0,z1,z2,z4,z44,z6])],[(1,[z301,z0,z1,z2,z3,z6]),(0,[z13,z0,z1,z2,z3,z4,z302])],[(1,[z40,z1,z2,z213,z4,z6]),(0,[z15,z0,z1,z2,z3,z6,z30]),(0,[z0,z2,z3,z190,z4,z88,z6]),(0,[z0,z1,z2,z3,z4,z303,z6])]],
   [[(0,[z11,z0,z1,z304,z2,z3,z4]),(0,[z305,z0,z1,z2,z3,z4,z6]),(0,[z90,z0,z1,z2,z3,z4,z6])],[(0,[z306,z0,z1,z2,z3,z4,z6]),(0,[z307,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z308,z6]),(0,[z0,z1,z2,z309,z3,z4,z6]),(0,[z310,z0,z1,z2,z3,z4,z6]),(0,[z311,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z312,z6])],[(0,[z313,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z314,z3,z4,z6]),(0,[z0,z1,z2,z3,z315,z4,z6]),(0,[z0,z1,z2,z3,z4,z316,z6]),(0,[z0,z1,z67,z2,z26,z3,z4]),(0,[z0,z317,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z318,z6])],[(0,[z0,z1,z2,z3,z4,z6,z54]),(0,[z13,z0,z1,z2,z56,z3,z4]),(0,[z319,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z320,z2,z3,z4,z6])],[(0,[z13,z0,z1,z2,z3,z24,z4]),(1,[z321,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z37,z30]),(0,[z0,z1,z17,z2,z18,z4,z6])],[(0,[z0,z1,z2,z322,z3,z4,z6]),(0,[z323,z0,z1,z2,z3,z4,z6]),(0,[z196,z0,z1,z2,z3,z4,z6]),(0,[z0,z324,z1,z2,z3,z4,z6]),(0,[z325,z0,z1,z2,z3,z4,z6]),(0,[z36,z0,z1,z2,z3,z4,z6]),(1,[z62,z0,z1,z2,z44,z6])],[(0,[z326,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z211,z4,z44,z6]),(0,[z0,z1,z2,z3,z4,z327,z6])]],
   [[(0,[z48,z33,z0,z1,z2,z4,z6]),(0,[z11,z58,z0,z1,z2,z3,z4]),(1,[z13,z0,z1,z2,z3,z4]),(0,[z13,z154,z0,z1,z2,z3,z4]),(0,[z33,z0,z1,z2,z18,z4,z6]),(0,[z0,z55,z1,z2,z35,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z328])],[(0,[z48,z1,z329,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z330,z4,z6]),(0,[z0,z1,z2,z3,z331,z4,z6]),(0,[z0,z332,z1,z2,z3,z4,z6]),(0,[z11,z0,z55,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z333,z4,z6]),(0,[z0,z1,z2,z3,z4,z334,z6]),(0,[z0,z1,z2,z3,z4,z100,z30])],[(0,[z47,z185,z1,z2,z3,z4,z6]),(0,[z335,z0,z1,z2,z3,z191,z4]),(0,[z336,z40,z0,z2,z3,z4,z6]),(0,[z337,z0,z1,z2,z3,z4,z6]),(0,[z0,z55,z1,z2,z4,z130,z6]),(0,[z0,z1,z338,z2,z3,z4,z6])],[(0,[z0,z1,z339,z2,z3,z4,z6]),(0,[z47,z13,z0,z1,z2,z3,z4]),(0,[z48,z40,z1,z2,z3,z4,z6]),(1,[z48,z1,z2,z191,z4,z6]),(0,[z283,z13,z0,z1,z2,z3,z4]),(0,[z13,z0,z1,z2,z3,z4,z37]),(0,[z13,z0,z1,z2,z3,z4,z130])],[(0,[z0,z20,z2,z3,z4,z6,z202]),(0,[z335,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z340,z2,z3,z4,z6]),(0,[z0,z2,z56,z3,z190,z4,z6]),(0,[z0,z1,z2,z341,z3,z4,z6])],[(0,[z0,z1,z2,z213,z3,z4,z54]),(0,[z144,z0,z1,z2,z3,z4,z6]),(0,[z33,z0,z2,z3,z190,z4,z6]),(1,[z0,z1,z2,z4,z342,z6])],[(0,[z0,z1,z329,z2,z3,z4,z6]),(0,[z150,z0,z1,z2,z3,z4,z6]),(0,[z154,z0,z1,z2,z3,z88,z6]),(0,[z0,z1,z18,z3,z211,z4,z6]),(0,[z0,z1,z2,z3,z343,z4,z6])],[(0,[z0,z1,z2,z344,z3,z4,z6]),(0,[z13,z0,z1,z345,z2,z3,z4]),(0,[z346,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z347,z6]),(0,[z0,z1,z2,z4,z130,z6,z73]),(0,[z0,z1,z2,z3,z4,z6,z30])]],
   [[(0,[z348,z0,z1,z2,z3,z4,z6]),(0,[z0,z349,z1,z2,z3,z4,z6])],[],[(0,[z9,z0,z1,z2,z3,z4,z6]),(0,[z350,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z67,z3,z4,z51])],[(1,[z0,z1,z2,z3,z12,z6]),(0,[z0,z1,z351,z2,z3,z4,z6]),(0,[z352,z0,z1,z2,z3,z4,z6])],[(0,[z9,z0,z20,z2,z3,z4,z6]),(0,[z11,z0,z1,z2,z213,z3,z4]),(1,[z0,z1,z2,z3,z21,z6]),(0,[z0,z1,z2,z3,z4,z353,z6]),(0,[z0,z1,z2,z3,z354,z4,z6]),(1,[z1,z2,z3,z355,z4,z6]),(0,[z0,z1,z2,z3,z4,z356,z6])],[(0,[z0,z1,z2,z3,z4,z6,z357]),(0,[z33,z0,z1,z2,z3,z4,z70]),(0,[z358,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z359]),(0,[z0,z1,z2,z3,z4,z360,z6])],[(0,[z0,z0,z1,z2,z3,z4,z6]),(0,[z13,z185,z0,z1,z2,z3,z4]),(0,[z13,z0,z1,z2,z3,z4,z103]),(0,[z0,z1,z2,z3,z4,z361,z6]),(1,[z0,z68,z107,z3,z4,z6]),(0,[z362,z0,z1,z2,z3,z4,z6]),(0,[z363,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z364]),(0,[z0,z1,z2,z3,z4,z6,z365]),(0,[z0,z1,z2,z3,z366,z4,z6])],[]],
   [[(0,[z11,z40,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z367,z4,z6]),(0,[z368,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z369,z6]),(0,[z13,z0,z1,z2,z3,z4,z44]),(0,[z0,z1,z2,z3,z4,z370,z6]),(0,[z0,z1,z2,z3,z4,z371,z6]),(0,[z0,z1,z2,z372,z3,z4,z6])],[(0,[z301,z0,z1,z20,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z373,z6]),(0,[z0,z1,z2,z3,z35,z4,z6]),(1,[z225,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z374,z4,z6]),(0,[z127,z0,z1,z2,z3,z4,z130])],[(0,[z375,z0,z1,z2,z3,z4,z6]),(0,[z323,z11,z0,z1,z2,z3,z4]),(0,[z0,z68,z1,z2,z3,z4,z229]),(0,[z0,z1,z2,z3,z376,z4,z6]),(0,[z276,z0,z1,z2,z3,z4,z6]),(0,[z127,z0,z1,z2,z26,z4,z6]),(0,[z0,z1,z377,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z28,z6]),(0,[z0,z1,z2,z24,z4,z44,z6]),(0,[z0,z1,z378,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z63]),(0,[z0,z1,z2,z3,z4,z130,z6])],[(0,[z11,z0,z1,z2,z3,z136,z4]),(0,[z13,z0,z1,z295,z2,z3,z4]),(0,[z90,z0,z1,z3,z4,z103,z6])],[(0,[z379,z0,z1,z2,z3,z4,z6]),(1,[z93,z0,z1,z3,z4,z6]),(0,[z33,z10,z0,z2,z3,z4,z6]),(0,[z0,z380,z1,z2,z3,z4,z6]),(0,[z381,z11,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z12,z6]),(0,[z0,z1,z382,z2,z3,z4,z6])],[(0,[z0,z383,z1,z2,z3,z4,z6]),(0,[z384,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z385,z6]),(0,[z13,z13,z0,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z386,z4,z6]),(1,[z9,z10,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z387,z6]),(0,[z388,z11,z0,z1,z2,z3,z4]),(0,[z0,z389,z1,z2,z3,z4,z6]),(0,[z390,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z391,z6]),(0,[z0,z55,z2,z56,z3,z4,z6]),(0,[z0,z1,z2,z3,z37,z175,z6])],[(0,[z0,z1,z2,z392,z3,z4,z6]),(0,[z11,z15,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z393,z3,z4,z6]),(0,[z0,z1,z2,z3,z265,z4,z6]),(0,[z0,z1,z2,z3,z4,z394,z6])],[(0,[z0,z383,z1,z20,z2,z4,z6]),(0,[z47,z11,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z395,z6]),(0,[z13,z0,z1,z2,z3,z4,z73])],[(0,[z0,z1,z396,z2,z3,z4,z6]),(0,[z278,z0,z1,z2,z3,z4,z6]),(0,[z397,z11,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z398,z6]),(0,[z399,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z67,z2,z3,z4,z202]),(0,[z0,z1,z2,z3,z400,z4,z6])],[(0,[z0,z1,z2,z401,z3,z4,z6]),(0,[z1,z329,z2,z213,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z191,z4]),(0,[z0,z1,z2,z3,z4,z6,z202]),(0,[z0,z1,z2,z3,z4,z402,z6]),(0,[z0,z1,z2,z3,z4,z403,z6]),(0,[z404,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z405,z4,z6])],[(0,[z406,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z407]),(0,[z77,z185,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z408,z4,z6]),(0,[z0,z1,z2,z3,z409,z4,z6]),(0,[z39,z13,z0,z1,z2,z3,z4]),(0,[z0,z2,z3,z410,z211,z4,z6])],[(0,[z0,z20,z2,z56,z3,z4,z6]),(0,[z47,z1,z2,z213,z3,z4,z6]),(0,[z0,z1,z2,z3,z411,z4,z6]),(0,[z40,z0,z55,z1,z2,z4,z6]),(0,[z11,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z412,z3,z4,z6]),(0,[z90,z15,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z413,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z414]),(0,[z0,z1,z163,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z415,z6])]],
   [[(0,[z0,z1,z1,z2,z3,z4,z6]),(0,[z0,z119,z1,z20,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z14,z4]),(0,[z13,z0,z1,z2,z3,z4,z100]),(0,[z15,z0,z1,z2,z3,z190,z6]),(1,[z15,z0,z2,z3,z88,z6]),(0,[z0,z1,z416,z2,z3,z4,z6]),(0,[z0,z1,z2,z417,z3,z4,z6])],[(0,[z0,z1,z2,z3,z94,z4,z6]),(0,[z0,z418,z1,z2,z3,z4,z6])],[(0,[z9,z19,z1,z2,z3,z4,z6]),(0,[z419,z0,z1,z2,z3,z4,z6]),(0,[z47,z1,z2,z99,z3,z4,z6]),(0,[z62,z13,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z420,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z421]),(0,[z66,z13,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z422]),(1,[z154,z0,z2,z3,z190,z6]),(0,[z0,z1,z2,z423,z3,z4,z6]),(0,[z0,z1,z2,z3,z424,z4,z6])],[(0,[z48,z0,z1,z2,z191,z4,z6]),(1,[z0,z1,z2,z3,z4,z135]),(0,[z90,z0,z1,z2,z3,z103,z6])],[(0,[z250,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z425,z4,z6]),(0,[z0,z1,z2,z3,z426,z4,z6]),(0,[z0,z1,z2,z3,z4,z427,z6]),(0,[z0,z1,z2,z3,z428,z4,z6]),(0,[z90,z0,z1,z2,z3,z14,z6]),(0,[z429,z0,z1,z2,z3,z4,z6])],[(0,[z127,z13,z0,z1,z2,z3,z4]),(0,[z430,z0,z1,z2,z3,z4,z6]),(0,[z431,z0,z1,z2,z3,z4,z6]),(0,[z39,z0,z1,z2,z3,z4,z100]),(0,[z0,z1,z2,z3,z4,z432,z6]),(0,[z0,z1,z2,z433,z3,z4,z6])],[(0,[z434,z13,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z435,z3,z4,z6])]],
   [[(0,[z47,z77,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z436,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z437]),(0,[z0,z1,z107,z2,z3,z4,z6])],[(0,[z438,z0,z1,z2,z3,z4,z6]),(0,[z0,z55,z1,z2,z56,z4,z6]),(0,[z127,z0,z1,z2,z3,z4,z73]),(1,[z0,z1,z2,z3,z265,z30])],[(0,[z48,z1,z2,z3,z191,z4,z6]),(0,[z11,z0,z1,z67,z2,z3,z4]),(0,[z13,z1,z2,z3,z4,z89,z6]),(0,[z439,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z295,z2,z3,z4,z6]),(0,[z0,z1,z2,z440,z3,z4,z6])],[(0,[z144,z15,z0,z1,z2,z3,z6]),(1,[z11,z0,z291,z2,z3,z4]),(0,[z0,z1,z2,z84,z3,z4,z6]),(0,[z441,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z442,z2,z3,z4,z6]),(1,[z90,z0,z1,z3,z103,z6]),(0,[z443,z0,z1,z2,z3,z4,z6]),(0,[z46,z0,z1,z2,z3,z265,z6])],[(0,[z0,z1,z2,z3,z4,z444,z6]),(0,[z0,z1,z2,z3,z8,z4,z6]),(0,[z0,z1,z2,z3,z4,z445,z6])],[(0,[z10,z1,z20,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z446,z6]),(0,[z261,z0,z1,z2,z3,z4,z6]),(1,[z144,z1,z2,z3,z59,z6]),(0,[z90,z0,z1,z2,z3,z59,z6]),(0,[z11,z0,z1,z2,z3,z4,z89]),(0,[z0,z1,z2,z3,z4,z447,z6]),(0,[z0,z1,z2,z3,z4,z6,z229]),(0,[z0,z448,z1,z2,z3,z4,z6]),(0,[z449,z0,z1,z2,z3,z4,z6])],[(0,[z114,z13,z0,z1,z2,z3,z4]),(0,[z13,z0,z1,z2,z18,z3,z4]),(0,[z46,z13,z0,z1,z2,z3,z4]),(0,[z77,z0,z2,z69,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z450,z6])],[(0,[z13,z0,z1,z2,z3,z4,z88]),(0,[z0,z1,z2,z3,z451,z4,z6]),(0,[z0,z1,z2,z452,z3,z4,z6]),(0,[z39,z0,z1,z2,z3,z4,z51])]],
   [[(0,[z0,z453,z1,z2,z3,z4,z6]),(1,[z110,z0,z1,z2,z3,z4]),(0,[z58,z13,z0,z1,z2,z3,z4]),(0,[z454,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z24,z4,z63]),(0,[z0,z1,z455,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z29,z4,z6]),(0,[z0,z1,z456,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z457,z4,z6]),(1,[z11,z1,z2,z3,z4,z60]),(0,[z458,z0,z1,z2,z3,z4,z6]),(0,[z459,z0,z1,z2,z3,z4,z6]),(0,[z127,z0,z1,z2,z3,z29,z4]),(0,[z0,z1,z2,z3,z4,z460,z6])],[(0,[z185,z0,z1,z2,z3,z4,z6]),(0,[z144,z58,z1,z2,z3,z4,z6]),(1,[z11,z0,z1,z2,z3,z12]),(0,[z11,z0,z1,z107,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z461,z6])],[(0,[z0,z1,z2,z462,z3,z4,z6]),(0,[z62,z0,z1,z2,z3,z24,z6])],[(0,[z463,z0,z1,z2,z3,z4,z6]),(0,[z464,z0,z1,z2,z3,z4,z6]),(0,[z11,z0,z1,z2,z465,z3,z4]),(0,[z466,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z467,z2,z3,z4,z6]),(0,[z468,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z469]),(0,[z470,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z176,z134,z4])],[(0,[z0,z1,z2,z56,z3,z4,z6]),(0,[z0,z1,z471,z2,z3,z4,z6]),(0,[z472,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z473,z6])],[(0,[z474,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z475,z4,z6]),(0,[z11,z0,z1,z17,z2,z3,z4]),(0,[z476,z0,z1,z2,z3,z4,z6]),(0,[z154,z0,z1,z2,z3,z6,z30])]],
   [[(0,[z477,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z478,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z479]),(0,[z480,z0,z1,z2,z3,z4,z6])],[(0,[z481,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z482,z3,z4,z6]),(0,[z15,z0,z2,z3,z4,z88,z6]),(0,[z483,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z177]),(0,[z144,z0,z1,z2,z3,z59,z6]),(0,[z77,z13,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z27,z3,z4,z6])],[(0,[z143,z0,z1,z20,z2,z3,z4]),(0,[z48,z0,z1,z2,z213,z4,z6]),(0,[z0,z1,z2,z3,z59,z6,z30]),(0,[z15,z321,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z190,z4,z6])],[(1,[z0,z383,z1,z2,z4,z6]),(0,[z484,z0,z1,z2,z3,z4,z6]),(0,[z0,z485,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z486,z6]),(0,[z0,z1,z2,z487,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z488])],[(0,[z127,z11,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z489,z4,z6]),(0,[z13,z0,z1,z2,z3,z134,z4]),(0,[z434,z11,z0,z1,z2,z3,z4]),(0,[z15,z13,z0,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z4,z490]),(1,[z76,z0,z1,z211,z4,z6]),(1,[z0,z1,z2,z3,z491,z6]),(1,[z0,z1,z2,z3,z4,z91]),(0,[z492,z0,z1,z2,z3,z4,z6])],[(0,[z58,z0,z1,z2,z3,z134,z6]),(0,[z11,z0,z1,z2,z26,z3,z4]),(0,[z33,z15,z0,z2,z3,z4,z6]),(0,[z36,z0,z1,z2,z3,z4,z202]),(0,[z0,z1,z2,z263,z3,z4,z6])]],
   [[(0,[z10,z19,z0,z2,z3,z4,z6]),(0,[z0,z1,z493,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z494,z6]),(0,[z0,z1,z2,z3,z495,z4,z6]),(0,[z0,z1,z2,z3,z4,z496,z6]),(1,[z127,z0,z1,z2,z4,z130])],[(0,[z0,z1,z2,z497,z3,z4,z6]),(0,[z498,z11,z0,z1,z2,z3,z4]),(0,[z499,z0,z1,z2,z3,z4,z6])],[(0,[z500,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z501,z2,z3,z4,z6]),(0,[z502,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z503,z4,z6]),(0,[z0,z1,z2,z3,z504,z4,z6])],[(0,[z36,z0,z20,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z505,z6]),(0,[z506,z0,z1,z2,z3,z4,z6])],[(0,[z381,z0,z1,z2,z3,z4,z6]),(0,[z58,z154,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z124,z4,z6]),(0,[z0,z1,z2,z172,z3,z4,z6]),(0,[z283,z0,z2,z3,z4,z6,z202]),(0,[z0,z1,z2,z3,z4,z507,z6])],[(0,[z58,z1,z2,z3,z134,z4,z6]),(0,[z0,z508,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z302,z6]),(0,[z0,z55,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z509,z3,z4,z6]),(0,[z510,z0,z1,z2,z3,z4,z6]),(0,[z511,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z265,z4,z30])],[(0,[z388,z0,z1,z2,z3,z4,z6]),(0,[z512,z0,z1,z2,z3,z4,z6]),(0,[z0,z107,z2,z56,z3,z4,z6]),(0,[z0,z1,z2,z513,z3,z4,z6]),(0,[z90,z62,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z514,z4,z6])],[(0,[z40,z1,z2,z213,z3,z4,z6]),(0,[z515,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z47,z0,z1,z2,z3,z4,z6]),(0,[z115,z0,z1,z2,z3,z4,z6]),(0,[z77,z0,z68,z2,z3,z4,z6]),(0,[z283,z0,z1,z2,z3,z4,z6]),(0,[z516,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z517,z6])],[(0,[z397,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z104,z3,z4,z6]),(0,[z0,z1,z2,z518,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z519,z6])],[(0,[z185,z0,z68,z1,z3,z4,z6]),(0,[z13,z0,z1,z2,z213,z3,z4]),(0,[z11,z0,z68,z1,z2,z3,z4]),(0,[z11,z0,z1,z2,z3,z4,z30]),(0,[z0,z1,z2,z26,z3,z4,z130])],[(0,[z110,z0,z1,z2,z3,z4,z6]),(0,[z283,z36,z0,z2,z3,z4,z6]),(0,[z62,z0,z1,z295,z2,z3,z6])],[(0,[z0,z1,z2,z3,z520,z4,z6]),(0,[z0,z1,z2,z521,z3,z4,z6]),(0,[z0,z1,z329,z2,z3,z4,z235]),(0,[z39,z0,z1,z2,z3,z4,z37]),(0,[z0,z2,z3,z4,z57,z44,z6])],[(0,[z185,z0,z1,z329,z3,z4,z6]),(0,[z11,z0,z1,z329,z2,z3,z4]),(0,[z11,z0,z1,z2,z3,z4,z59]),(0,[z522,z0,z1,z2,z3,z4,z6]),(0,[z523,z0,z1,z2,z3,z4,z6])],[(0,[z11,z0,z1,z2,z69,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z524]),(0,[z0,z1,z2,z3,z525,z4,z6]),(0,[z0,z526,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z527,z4,z6]),(0,[z11,z0,z1,z2,z3,z35,z4]),(0,[z528,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z70,z6]),(0,[z0,z1,z2,z3,z4,z529,z6]),(0,[z0,z1,z2,z3,z4,z6,z530]),(0,[z0,z1,z2,z3,z4,z6,z531]),(0,[z0,z1,z2,z3,z532,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z533,z4,z6]),(1,[z33,z0,z2,z35,z4,z6])],[(0,[z0,z1,z2,z534,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z273,z6]),(0,[z0,z1,z2,z3,z134,z6,z30]),(0,[z11,z0,z1,z291,z2,z3,z4]),(0,[z76,z13,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z535,z6])],[(0,[z11,z115,z0,z2,z3,z4,z6]),(0,[z90,z0,z1,z2,z8,z4,z6])],[(0,[z536,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z329,z2,z3,z4,z369]),(0,[z0,z537,z1,z2,z3,z4,z6]),(0,[z13,z0,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z538,z4,z6]),(0,[z539,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z540,z6]),(1,[z46,z0,z1,z2,z3,z29])],[(0,[z188,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z65,z4]),(0,[z0,z1,z2,z3,z4,z130,z202]),(0,[z225,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z23,z3,z4,z6])],[(1,[z335,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z541,z6]),(0,[z542,z13,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z543,z3,z4,z6]),(0,[z544,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z295,z2,z3,z103,z6]),(0,[z0,z1,z2,z3,z4,z545,z6]),(0,[z0,z546,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z547,z3,z4,z6]),(0,[z181,z0,z1,z2,z3,z4,z59]),(0,[z11,z283,z0,z1,z2,z3,z4]),(0,[z548,z0,z1,z2,z3,z4,z6]),(0,[z319,z0,z1,z2,z69,z3,z6]),(0,[z0,z1,z295,z2,z3,z14,z6]),(0,[z0,z1,z549,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z550,z6]),(0,[z0,z551,z1,z2,z3,z4,z6]),(0,[z552,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z410,z4,z6]),(0,[z553,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z554,z4,z6]),(0,[z185,z0,z1,z2,z3,z94,z6]),(0,[z0,z1,z2,z3,z555,z4,z6]),(0,[z0,z1,z2,z3,z556,z4,z6])],[(0,[z0,z1,z2,z3,z4,z557,z6]),(0,[z13,z0,z1,z2,z3,z191,z4]),(0,[z558,z0,z1,z2,z3,z4,z6]),(1,[z11,z0,z1,z2,z3,z4]),(1,[z13,z1,z2,z3,z4,z89]),(0,[z0,z1,z2,z3,z491,z4,z6]),(0,[z0,z1,z2,z3,z4,z559,z6])],[(0,[z560,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z561,z6]),(0,[z0,z55,z1,z2,z18,z4,z6]),(0,[z0,z1,z67,z2,z3,z4,z100])],[(0,[z13,z0,z1,z2,z3,z4,z6]),(0,[z562,z0,z1,z2,z3,z4,z6]),(1,[z283,z0,z2,z3,z4,z202]),(0,[z0,z1,z563,z2,z3,z4,z6]),(0,[z0,z1,z2,z18,z3,z4,z6]),(0,[z0,z1,z2,z3,z564,z4,z6])],[(1,[z185,z1,z329,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z565]),(1,[z0,z291,z2,z3,z4,z6]),(0,[z0,z1,z566,z2,z3,z4,z6]),(1,[z319,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z567,z6]),(0,[z321,z0,z1,z2,z3,z4,z6])],[(0,[z568,z11,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z569,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z570,z6]),(0,[z0,z1,z295,z2,z3,z59,z6]),(0,[z11,z0,z1,z2,z3,z4,z202]),(1,[z0,z1,z2,z3,z4,z571]),(0,[z0,z1,z2,z3,z4,z44,z6]),(0,[z572,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z47,z0,z68,z1,z3,z4,z6]),(0,[z154,z0,z1,z2,z3,z190,z6]),(0,[z0,z2,z3,z4,z37,z6,z202]),(0,[z0,z573,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z574,z6]),(0,[z0,z1,z575,z2,z3,z4,z6]),(1,[z336,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z193,z6]),(0,[z0,z1,z2,z3,z24,z4,z6]),(0,[z0,z1,z2,z26,z3,z4,z73])],[(0,[z0,z1,z2,z576,z3,z4,z6])],[(0,[z47,z0,z1,z329,z3,z4,z6]),(0,[z1,z329,z2,z99,z3,z4,z6]),(0,[z0,z1,z2,z3,z147,z191,z4]),(0,[z0,z1,z2,z3,z577,z4,z6]),(1,[z16,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z571,z6]),(0,[z0,z1,z2,z3,z578,z4,z6]),(0,[z0,z1,z295,z3,z14,z4,z6])],[(0,[z579,z0,z1,z2,z3,z4,z6]),(0,[z154,z0,z1,z295,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z30,z202]),(0,[z0,z1,z67,z2,z3,z4,z51]),(0,[z0,z1,z2,z23,z3,z44,z6])],[(0,[z0,z1,z20,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z580,z6]),(0,[z0,z1,z2,z3,z147,z4,z6]),(0,[z11,z0,z1,z2,z23,z3,z4]),(0,[z13,z0,z1,z2,z3,z29,z4]),(0,[z0,z1,z2,z3,z4,z6,z51])],[(0,[z0,z1,z2,z581,z3,z4,z6]),(0,[z0,z1,z2,z3,z582,z4,z6]),(0,[z0,z1,z2,z583,z3,z4,z6]),(0,[z584,z0,z1,z2,z3,z4,z6]),(0,[z0,z585,z1,z2,z3,z4,z6]),(0,[z0,z1,z586,z2,z3,z4,z6]),(0,[z0,z1,z587,z2,z3,z4,z6])],[(0,[z0,z1,z588,z2,z3,z4,z6]),(0,[z589,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z199]),(0,[z15,z0,z1,z295,z2,z3,z6]),(0,[z590,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z591,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z592]),(0,[z11,z0,z1,z2,z3,z265,z4]),(0,[z0,z1,z2,z3,z4,z6,z593])],[(0,[z0,z1,z2,z594,z3,z4,z6]),(0,[z0,z1,z2,z3,z595,z4,z6]),(0,[z1,z2,z3,z355,z211,z4,z6]),(0,[z0,z1,z2,z26,z3,z29,z4])],[(0,[z0,z1,z128,z2,z3,z4,z6]),(0,[z33,z0,z55,z2,z3,z4,z6]),(0,[z76,z0,z1,z2,z211,z4,z6]),(0,[z90,z0,z1,z2,z23,z3,z6])],[(0,[z301,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z23,z18,z4,z6]),(0,[z127,z0,z1,z2,z3,z4,z6]),(0,[z127,z0,z1,z2,z4,z130,z6])],[(0,[z434,z0,z1,z2,z3,z4,z6]),(0,[z13,z19,z0,z1,z2,z3,z4]),(0,[z596,z0,z1,z2,z3,z4,z6]),(0,[z597,z0,z1,z2,z3,z4,z6]),(1,[z515,z0,z2,z3,z4,z6])],[(0,[z185,z1,z329,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z598,z6])],[(0,[z13,z0,z1,z2,z3,z4,z60]),(0,[z599,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z600,z2,z3,z4,z6]),(1,[z126,z0,z1,z2,z3,z4]),(0,[z0,z1,z601,z2,z3,z4,z6])],[(0,[z498,z0,z1,z2,z3,z4,z6]),(0,[z602,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z19,z0,z1,z2,z3,z4,z6]),(0,[z603,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z604,z4,z6]),(0,[z605,z0,z1,z2,z3,z4,z6]),(0,[z606,z0,z1,z2,z3,z4,z6]),(1,[z276,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z607,z4,z6]),(0,[z608,z0,z1,z2,z3,z4,z6])],[(0,[z40,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z89,z6,z60]),(0,[z609,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z29,z4,z202]),(0,[z610,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z611,z6]),(0,[z0,z1,z2,z3,z4,z612,z6])],[(0,[z0,z1,z2,z3,z191,z4,z6]),(0,[z13,z0,z1,z2,z3,z211,z4]),(0,[z39,z127,z0,z1,z2,z3,z4])],[(0,[z0,z613,z1,z2,z3,z4,z6]),(0,[z48,z0,z55,z1,z2,z4,z6]),(0,[z614,z0,z1,z2,z3,z4,z6]),(0,[z336,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z615,z4,z6])],[(0,[z11,z0,z1,z2,z534,z3,z4]),(0,[z0,z1,z2,z3,z34,z4,z6]),(0,[z0,z1,z2,z3,z4,z616,z6]),(0,[z0,z1,z2,z3,z4,z617,z6]),(0,[z618,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z619,z4,z6]),(0,[z0,z1,z2,z620,z3,z4,z6]),(0,[z58,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z621,z2,z3,z4,z6]),(0,[z622,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z623,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z624]),(0,[z33,z0,z1,z2,z3,z4,z199]),(0,[z62,z0,z1,z2,z3,z44,z6])],[(0,[z0,z1,z2,z3,z4,z6,z135]),(0,[z11,z0,z1,z2,z3,z21,z4]),(0,[z39,z11,z0,z1,z2,z3,z4]),(0,[z0,z1,z17,z2,z211,z4,z6]),(0,[z625,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z185,z0,z1,z99,z3,z4,z6]),(0,[z62,z0,z1,z2,z23,z4,z6])],[(0,[z108,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z626]),(0,[z627,z0,z1,z2,z3,z4,z6])],[(0,[z33,z0,z1,z2,z211,z4,z6]),(0,[z0,z1,z2,z3,z628,z4,z6]),(1,[z516,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z29,z265,z4])],[(0,[z0,z1,z2,z3,z629,z4,z6]),(0,[z11,z0,z1,z2,z56,z3,z4]),(0,[z630,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z631,z6]),(0,[z0,z632,z1,z2,z3,z4,z6]),(0,[z633,z0,z1,z2,z3,z4,z6])],[(0,[z1,z20,z2,z3,z4,z59,z6]),(0,[z0,z1,z2,z3,z65,z4,z6]),(0,[z62,z11,z0,z1,z2,z3,z4]),(0,[z11,z0,z1,z2,z3,z24,z4]),(0,[z15,z0,z1,z2,z3,z4,z490]),(0,[z0,z1,z2,z3,z4,z103,z6]),(0,[z634,z0,z1,z2,z3,z4,z6]),(0,[z635,z0,z1,z2,z3,z4,z6]),(0,[z46,z0,z1,z2,z3,z29,z4])],[(0,[z153,z13,z0,z1,z2,z3,z4]),(0,[z13,z0,z1,z2,z26,z3,z4]),(1,[z0,z2,z3,z410,z4,z6]),(0,[z0,z1,z2,z3,z4,z636,z6]),(0,[z637,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z638,z4,z6])],[(0,[z0,z1,z639,z2,z3,z4,z6])],[(1,[z58,z1,z2,z3,z134,z6]),(0,[z640,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z641,z4,z6]),(0,[z642,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z643,z6])]],
   [[(0,[z644,z0,z1,z2,z3,z4,z6]),(0,[z46,z0,z1,z2,z3,z134,z6]),(0,[z645,z0,z1,z2,z3,z4,z6])],[(0,[z48,z13,z0,z1,z2,z3,z4]),(0,[z0,z1,z67,z2,z3,z4,z37]),(0,[z0,z646,z1,z2,z3,z4,z6]),(0,[z647,z0,z1,z2,z3,z4,z6])],[(0,[z9,z13,z0,z1,z2,z3,z4]),(0,[z13,z0,z55,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z648,z4,z6]),(0,[z0,z1,z2,z4,z342,z6,z202]),(0,[z90,z0,z1,z2,z3,z4,z193]),(1,[z0,z1,z2,z3,z272,z4])],[(0,[z0,z1,z2,z649,z3,z4,z6]),(0,[z0,z1,z2,z650,z3,z4,z6]),(0,[z651,z0,z1,z2,z3,z4,z6])],[(1,[z11,z0,z1,z2,z3,z21]),(0,[z11,z36,z0,z1,z2,z3,z4]),(0,[z13,z0,z1,z2,z482,z3,z4])],[(0,[z0,z652,z1,z2,z3,z4,z6]),(0,[z46,z154,z0,z1,z2,z3,z6])],[(0,[z11,z144,z0,z1,z2,z3,z4]),(0,[z516,z0,z1,z2,z3,z37,z6]),(0,[z515,z0,z2,z3,z4,z44,z6])],[(1,[z0,z1,z2,z3,z4,z210]),(0,[z653,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z654,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z655]),(0,[z0,z1,z656,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z657,z6])]],
   [[(1,[z0,z1,z2,z3,z4,z6]),(0,[z11,z0,z1,z2,z99,z3,z4]),(0,[z46,z11,z0,z1,z2,z3,z4]),(0,[z13,z0,z68,z1,z2,z3,z4]),(0,[z13,z0,z1,z2,z3,z4,z30]),(0,[z0,z1,z107,z2,z34,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z658]),(0,[z0,z1,z304,z2,z3,z4,z6]),(0,[z283,z0,z1,z2,z3,z4,z202])],[(0,[z93,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z465,z3,z4,z6]),(0,[z0,z1,z2,z3,z659,z4,z6])],[(0,[z660,z0,z1,z2,z3,z4,z6]),(0,[z13,z0,z1,z329,z2,z3,z4]),(1,[z0,z1,z2,z3,z4,z235]),(0,[z0,z1,z2,z3,z272,z24,z4]),(0,[z661,z0,z1,z2,z3,z4,z6])],[(1,[z250,z0,z1,z2,z3,z4]),(0,[z662,z0,z1,z2,z3,z4,z6]),(0,[z568,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z69,z3,z4,z6]),(0,[z0,z1,z2,z3,z663,z4,z6]),(0,[z0,z1,z2,z664,z3,z4,z6]),(0,[z665,z0,z1,z2,z3,z4,z6])],[(0,[z11,z0,z1,z2,z3,z4,z103]),(0,[z126,z0,z1,z2,z3,z211,z4]),(0,[z0,z1,z2,z3,z4,z666,z6]),(0,[z0,z1,z2,z3,z265,z6,z30])],[(0,[z47,z0,z1,z99,z3,z4,z6]),(0,[z667,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z668,z6])],[(1,[z0,z128,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z669,z4,z6]),(0,[z0,z1,z2,z3,z4,z37,z73]),(0,[z0,z1,z2,z3,z670,z4,z6])]],
   [[(0,[z671,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z672,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z273]),(0,[z11,z0,z1,z2,z3,z190,z4]),(0,[z11,z0,z1,z2,z3,z4,z44]),(0,[z0,z1,z345,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z673]),(0,[z0,z1,z2,z3,z4,z674,z6])],[(0,[z0,z1,z2,z3,z675,z4,z6]),(0,[z10,z13,z0,z1,z2,z3,z4]),(0,[z13,z40,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z490]),(0,[z0,z1,z2,z3,z4,z342,z6]),(0,[z0,z1,z2,z3,z4,z6,z676]),(0,[z0,z1,z2,z3,z4,z6,z91]),(0,[z0,z677,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z678,z3,z4,z6])],[(0,[z33,z0,z1,z2,z26,z4,z6]),(0,[z0,z1,z2,z3,z355,z4,z6])],[(1,[z0,z1,z2,z3,z4,z369]),(0,[z0,z1,z679,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z4,z6]),(0,[z0,z1,z2,z3,z4,z88,z6])],[(0,[z680,z0,z1,z2,z3,z4,z6]),(0,[z77,z11,z0,z1,z2,z3,z4]),(0,[z11,z0,z1,z295,z2,z3,z4]),(0,[z0,z1,z2,z3,z681,z4,z6]),(0,[z682,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z683,z6])],[(1,[z268,z0,z1,z2,z4,z6]),(0,[z77,z0,z2,z56,z3,z4,z6]),(0,[z0,z1,z2,z27,z69,z3,z6]),(0,[z0,z1,z2,z684,z3,z4,z6]),(0,[z0,z1,z2,z685,z3,z4,z6]),(0,[z39,z0,z1,z3,z4,z100,z6])],[(0,[z0,z1,z2,z3,z4,z686,z6]),(0,[z0,z1,z2,z687,z3,z4,z6]),(0,[z1,z2,z3,z134,z4,z59,z6]),(0,[z0,z1,z2,z3,z176,z4,z6]),(0,[z11,z13,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z688,z4,z6])],[(0,[z76,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z689,z6]),(0,[z127,z0,z1,z2,z3,z4,z30])]],
   [[(0,[z0,z1,z2,z3,z4,z690,z6]),(0,[z0,z1,z2,z691,z3,z4,z6]),(0,[z0,z1,z2,z203,z4,z6,z202]),(0,[z0,z1,z2,z3,z4,z6,z692]),(0,[z0,z1,z2,z693,z3,z4,z6])],[(0,[z233,z13,z0,z1,z2,z3,z4]),(0,[z33,z0,z2,z3,z35,z4,z6]),(0,[z15,z0,z2,z56,z3,z4,z6]),(0,[z0,z1,z2,z694,z3,z4,z6]),(0,[z46,z15,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z6,z73])],[(0,[z11,z0,z1,z20,z2,z3,z4]),(0,[z0,z1,z2,z695,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z696,z6]),(0,[z0,z1,z2,z3,z697,z4,z6])],[(0,[z542,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z491,z211,z6]),(0,[z90,z0,z1,z2,z263,z4,z6]),(0,[z0,z1,z2,z3,z698,z4,z6]),(0,[z0,z1,z2,z3,z4,z699,z6])],[(0,[z0,z107,z2,z69,z3,z4,z6]),(0,[z700,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z701,z2,z3,z4,z6]),(0,[z0,z1,z295,z2,z23,z3,z6])],[(1,[z11,z115,z0,z2,z3,z4]),(0,[z13,z0,z1,z2,z3,z4,z202]),(0,[z15,z0,z1,z2,z3,z4,z571]),(0,[z90,z0,z1,z295,z3,z4,z6]),(0,[z39,z0,z1,z67,z3,z4,z6]),(0,[z0,z1,z67,z3,z4,z6,z51])],[(0,[z11,z13,z1,z2,z3,z4,z6])],[(0,[z702,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z703,z6]),(0,[z0,z1,z2,z704,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z4,z100]),(0,[z0,z1,z2,z3,z705,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z706])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z707,z4,z6]),(0,[z0,z1,z2,z26,z4,z199]),(0,[z0,z1,z2,z3,z708,z4])],[(0,[z115,z0,z2,z3,z4,z6]),(0,[z9,z10,z11,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z709]),(0,[z0,z710,z2,z3,z4,z6]),(0,[z0,z1,z711,z3,z4,z6]),(0,[z523,z1,z2,z3,z134,z6]),(0,[z13,z0,z1,z2,z712,z4]),(0,[z0,z107,z713,z3,z4,z6]),(0,[z516,z0,z1,z2,z3,z6]),(0,[z15,z0,z2,z3,z714,z6])],[(0,[z0,z715,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z716]),(0,[z196,z0,z291,z2,z3,z4]),(0,[z13,z1,z2,z3,z4,z294]),(0,[z0,z1,z2,z3,z4,z717])],[(0,[z0,z1,z2,z3,z718,z6]),(0,[z36,z0,z291,z2,z3,z4]),(0,[z11,z1,z2,z3,z4,z141]),(0,[z76,z13,z0,z1,z211,z4]),(0,[z719,z0,z1,z2,z3,z6]),(0,[z720,z1,z2,z3,z4,z6])],[(1,[z721,z2,z3,z4,z6]),(0,[z332,z20,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z722]),(0,[z0,z1,z2,z3,z4,z723]),(0,[z11,z81,z1,z2,z3,z4]),(0,[z11,z284,z1,z2,z3,z4]),(0,[z13,z159,z1,z2,z3,z4]),(0,[z0,z2,z3,z410,z4,z6]),(0,[z126,z0,z2,z3,z410,z4])],[(0,[z0,z1,z2,z3,z94,z724]),(0,[z188,z0,z1,z163,z3,z4]),(0,[z0,z1,z2,z3,z725,z6]),(0,[z200,z0,z1,z211,z4,z6])],[(0,[z0,z1,z2,z3,z726,z6]),(0,[z0,z1,z2,z3,z4,z727]),(0,[z11,z310,z1,z2,z3,z4]),(0,[z46,z0,z1,z2,z3,z571]),(0,[z0,z2,z728,z3,z4,z6])],[(0,[z0,z1,z2,z3,z729,z6]),(0,[z0,z1,z2,z3,z730,z6])]],
   [[(0,[z731,z0,z1,z3,z4,z6]),(0,[z732,z0,z1,z2,z3,z4])],[(0,[z11,z1,z2,z207,z3,z4]),(0,[z733,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z734]),(0,[z0,z1,z2,z3,z4,z735]),(0,[z515,z0,z2,z18,z4,z6])],[(0,[z108,z0,z119,z1,z3,z6]),(0,[z0,z1,z2,z3,z4,z736]),(0,[z58,z13,z1,z2,z3,z134]),(0,[z11,z230,z1,z2,z3,z4]),(0,[z0,z1,z2,z4,z737,z6]),(0,[z0,z1,z3,z4,z100,z738])],[(0,[z0,z1,z2,z3,z4,z739]),(0,[z336,z13,z0,z2,z3,z4]),(0,[z11,z115,z0,z2,z3,z21])],[(0,[z143,z0,z1,z2,z3,z4]),(0,[z144,z16,z1,z2,z3,z6]),(0,[z11,z1,z2,z3,z355,z4]),(0,[z11,z115,z2,z3,z4,z60])],[(0,[z0,z1,z740,z3,z4,z6]),(0,[z144,z13,z1,z2,z3,z59]),(0,[z77,z0,z27,z69,z3,z6]),(0,[z741,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z175,z6]),(0,[z742,z0,z1,z2,z3,z4]),(0,[z743,z0,z1,z2,z3,z4])],[(0,[z301,z19,z20,z2,z3,z6]),(0,[z0,z1,z2,z3,z744,z4]),(0,[z0,z1,z2,z3,z176,z4]),(0,[z76,z11,z0,z1,z211,z4]),(0,[z62,z0,z1,z2,z745,z6])],[(0,[z0,z1,z3,z746,z4,z6]),(0,[z0,z1,z2,z747,z3,z4]),(0,[z11,z552,z1,z2,z3,z4]),(0,[z0,z1,z2,z748,z4,z6]),(0,[z0,z1,z2,z23,z8,z6])]],
   [[(0,[z77,z0,z246,z3,z4,z6]),(0,[z0,z749,z2,z3,z4,z6]),(0,[z47,z1,z750,z3,z4,z6]),(0,[z77,z0,z691,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z751]),(0,[z752,z16,z1,z2,z3,z4]),(0,[z0,z1,z2,z753,z4,z6]),(0,[z754,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z755,z4]),(0,[z0,z1,z2,z3,z756,z6]),(0,[z0,z757,z2,z3,z4,z6]),(0,[z15,z16,z2,z3,z88,z6])],[(0,[z0,z1,z2,z3,z4,z758]),(0,[z11,z0,z1,z2,z3,z718]),(0,[z90,z0,z1,z263,z103,z6]),(0,[z0,z1,z67,z3,z4,z738])],[(0,[z250,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z759,z4,z6]),(0,[z760,z0,z1,z2,z3,z4]),(0,[z276,z126,z1,z2,z3,z4]),(0,[z0,z1,z761,z3,z4,z6])],[(0,[z0,z1,z762,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z763]),(0,[z764,z0,z1,z2,z3,z4])],[(1,[z1,z750,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z765]),(0,[z11,z0,z55,z2,z56,z4]),(0,[z0,z1,z2,z3,z766,z4])],[(0,[z0,z128,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z767,z4]),(0,[z0,z1,z2,z768,z3,z4]),(0,[z0,z1,z2,z3,z769,z6]),(0,[z0,z1,z2,z3,z4,z770]),(0,[z0,z1,z2,z203,z4,z6]),(0,[z0,z1,z3,z4,z771,z6])],[(0,[z0,z1,z2,z3,z4,z273]),(0,[z336,z0,z2,z3,z4,z772]),(0,[z0,z773,z2,z3,z4,z6]),(0,[z13,z522,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z774,z6])]],
   [[(0,[z775,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z776,z60]),(0,[z13,z227,z1,z2,z3,z4])],[(0,[z0,z1,z2,z777,z4,z6]),(0,[z0,z1,z2,z3,z778,z6])],[(0,[z779,z0,z2,z3,z4,z6]),(0,[z498,z0,z1,z2,z3,z12]),(0,[z15,z0,z2,z3,z88,z490]),(0,[z0,z1,z2,z3,z780,z6])],[(0,[z0,z1,z2,z3,z4,z781]),(0,[z0,z1,z291,z2,z3,z12]),(0,[z11,z1,z267,z2,z3,z4]),(0,[z782,z13,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z783]),(0,[z784,z0,z1,z2,z3,z6]),(0,[z39,z0,z1,z482,z3,z4]),(0,[z16,z1,z2,z3,z6,z30]),(0,[z307,z0,z1,z2,z4,z130])],[(0,[z93,z11,z0,z1,z3,z4]),(0,[z785,z0,z1,z2,z3,z4])],[(0,[z11,z13,z1,z2,z3,z4]),(0,[z33,z0,z2,z410,z4,z6]),(0,[z283,z0,z2,z4,z342,z202]),(0,[z786,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z787,z4])],[(0,[z143,z0,z119,z1,z3,z4]),(0,[z0,z1,z2,z3,z788,z6]),(0,[z0,z1,z2,z3,z789,z4]),(0,[z0,z2,z728,z8,z4,z6])],[(0,[z58,z448,z1,z2,z3,z6]),(0,[z11,z0,z790,z1,z2,z4]),(0,[z11,z468,z1,z2,z3,z4]),(0,[z0,z1,z2,z84,z4,z73])]],
   [[(0,[z33,z0,z396,z2,z4,z6]),(0,[z791,z0,z2,z3,z4,z6]),(0,[z33,z0,z2,z35,z4,z199]),(0,[z126,z1,z2,z3,z355,z4]),(0,[z0,z1,z2,z3,z792,z4])],[(0,[z0,z1,z793,z3,z4,z6]),(0,[z15,z0,z679,z2,z3,z6]),(0,[z33,z0,z2,z564,z4,z6]),(0,[z794,z0,z1,z2,z3,z4])],[(0,[z13,z108,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z4,z795]),(0,[z0,z1,z2,z3,z796,z6]),(0,[z11,z58,z1,z2,z3,z134]),(0,[z0,z1,z2,z3,z176,z30]),(0,[z0,z1,z2,z3,z4,z797]),(0,[z0,z2,z56,z4,z540,z6]),(0,[z0,z1,z82,z3,z4,z51])],[(0,[z0,z1,z2,z3,z4,z798]),(0,[z13,z0,z1,z2,z3,z94]),(0,[z799,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z23,z24,z6])],[(0,[z800,z0,z2,z3,z4,z6]),(0,[z11,z115,z0,z2,z3,z4]),(0,[z11,z0,z1,z801,z3,z4]),(0,[z0,z291,z2,z3,z12,z6])],[(0,[z0,z119,z1,z3,z4,z6]),(0,[z0,z1,z2,z802,z3,z6]),(0,[z250,z0,z119,z1,z3,z4]),(0,[z0,z291,z2,z3,z21,z6]),(0,[z0,z1,z2,z23,z140,z6]),(0,[z0,z1,z2,z263,z4,z91]),(0,[z0,z1,z2,z3,z771,z6])],[(0,[z803,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z804]),(0,[z336,z40,z2,z213,z4,z6])],[(0,[z0,z1,z2,z3,z4,z805]),(0,[z0,z1,z2,z4,z806,z6]),(0,[z807,z0,z1,z2,z3,z4]),(0,[z0,z1,z3,z808,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z809]),(0,[z48,z13,z1,z2,z191,z4]),(0,[z13,z0,z1,z2,z3,z175]),(0,[z0,z1,z2,z810,z4,z6]),(0,[z0,z1,z2,z3,z4,z811])],[(0,[z19,z20,z2,z3,z4,z6]),(0,[z812,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z813]),(0,[z814,z0,z1,z2,z3,z4]),(0,[z0,z1,z17,z18,z4,z6])],[(0,[z268,z13,z0,z1,z2,z4]),(0,[z48,z335,z1,z2,z191,z4]),(0,[z0,z815,z2,z3,z4,z6]),(0,[z276,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z816]),(0,[z208,z0,z1,z2,z8,z6]),(0,[z0,z1,z2,z3,z4,z817]),(0,[z0,z1,z2,z3,z818,z4])],[(0,[z0,z1,z2,z3,z819,z6]),(0,[z0,z1,z2,z3,z820,z6]),(0,[z821,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z34,z4,z6]),(0,[z0,z713,z69,z3,z4,z6]),(0,[z0,z1,z822,z3,z4,z6])],[(0,[z0,z1,z750,z3,z4,z6]),(0,[z0,z823,z2,z3,z4,z6]),(0,[z0,z1,z2,z26,z504,z4])],[(0,[z824,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z825,z4])],[(0,[z90,z16,z1,z2,z3,z6]),(0,[z276,z76,z1,z211,z4,z6]),(0,[z1,z2,z3,z4,z826,z6])]],
   [[(0,[z0,z1,z2,z3,z827,z6]),(0,[z13,z523,z1,z2,z3,z4]),(0,[z0,z55,z2,z56,z4,z6]),(0,[z828,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z265,z12]),(0,[z0,z1,z2,z829,z4,z6]),(0,[z0,z1,z2,z3,z4,z830]),(0,[z0,z1,z2,z4,z130,z830])],[(0,[z47,z389,z1,z3,z4,z6]),(0,[z48,z485,z1,z2,z4,z6]),(0,[z1,z2,z213,z831,z4,z6]),(0,[z11,z0,z1,z2,z3,z832]),(0,[z13,z0,z1,z2,z27,z3]),(0,[z0,z1,z2,z23,z745,z6]),(0,[z0,z1,z2,z26,z4,z73])],[(0,[z36,z0,z2,z3,z4,z37])],[(0,[z301,z0,z2,z56,z3,z6]),(0,[z0,z2,z3,z833,z4,z6]),(0,[z1,z2,z3,z834,z4,z6]),(0,[z368,z0,z2,z3,z4,z202])],[(0,[z0,z1,z835,z3,z4,z6]),(0,[z0,z1,z2,z3,z836,z4]),(0,[z33,z0,z2,z607,z4,z6]),(0,[z837,z0,z1,z2,z3,z4])],[(0,[z268,z11,z0,z1,z2,z4]),(0,[z11,z281,z1,z2,z3,z4]),(0,[z0,z1,z3,z771,z103,z6])],[(0,[z0,z383,z2,z56,z4,z6]),(0,[z36,z0,z345,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z838])]],
   [[(0,[z0,z1,z2,z839,z4,z6]),(0,[z0,z1,z2,z3,z176,z21]),(0,[z840,z0,z1,z2,z3,z4]),(0,[z0,z2,z713,z3,z4,z6])],[(0,[z0,z841,z2,z3,z4,z6]),(0,[z47,z13,z1,z99,z3,z4]),(0,[z33,z0,z2,z34,z4,z6])],[(0,[z301,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z842,z6]),(0,[z11,z0,z1,z2,z3,z94]),(0,[z33,z13,z0,z2,z35,z4]),(0,[z321,z1,z2,z3,z4,z490]),(0,[z843,z0,z2,z3,z4,z6]),(0,[z62,z515,z0,z2,z44,z6]),(0,[z0,z844,z2,z3,z4,z6])],[(0,[z11,z1,z2,z3,z12,z60]),(0,[z13,z0,z1,z17,z18,z4])],[(0,[z0,z383,z128,z2,z4,z6]),(0,[z185,z1,z329,z3,z186,z6]),(0,[z11,z1,z2,z3,z21,z60]),(0,[z13,z0,z1,z2,z172,z4]),(0,[z0,z2,z845,z3,z4,z6])],[(0,[z0,z1,z2,z534,z3,z12]),(0,[z11,z389,z1,z2,z3,z4])],[(0,[z0,z1,z846,z3,z4,z6]),(0,[z847,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z772]),(0,[z0,z1,z2,z3,z124,z30]),(0,[z154,z0,z2,z393,z3,z6]),(1,[z0,z1,z808,z4,z6])],[(0,[z0,z1,z2,z3,z848,z6]),(0,[z0,z585,z2,z3,z4,z37]),(0,[z0,z1,z3,z4,z738,z51])]],
   [[(0,[z0,z1,z2,z3,z4,z849]),(0,[z47,z1,z462,z3,z4,z6]),(0,[z0,z1,z2,z3,z21,z12])],[(0,[z321,z1,z2,z3,z4,z6]),(0,[z850,z0,z1,z2,z3,z4]),(0,[z11,z0,z1,z2,z203,z4])],[(0,[z10,z0,z2,z203,z4,z6]),(0,[z0,z1,z2,z3,z4,z851]),(0,[z115,z0,z2,z3,z4,z202]),(0,[z622,z13,z1,z2,z3,z4]),(0,[z0,z2,z56,z34,z4,z6]),(0,[z0,z1,z2,z203,z4,z30]),(0,[z852,z0,z1,z2,z3,z4]),(0,[z853,z0,z2,z3,z4,z6])],[(0,[z854,z0,z1,z2,z3,z4]),(0,[z13,z0,z128,z2,z3,z4]),(0,[z0,z855,z2,z3,z4,z6]),(0,[z0,z1,z2,z856,z4,z6])],[(0,[z857,z0,z1,z2,z4,z6]),(0,[z301,z250,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z4,z858]),(0,[z859,z0,z1,z2,z3,z4]),(1,[z1,z2,z831,z4,z6]),(0,[z11,z0,z1,z835,z3,z4]),(0,[z0,z1,z2,z860,z4,z6]),(0,[z0,z2,z861,z3,z4,z6])],[(0,[z0,z1,z2,z3,z862,z4]),(0,[z0,z1,z2,z3,z4,z863]),(0,[z0,z2,z3,z4,z864,z6]),(0,[z33,z11,z0,z2,z35,z4]),(0,[z0,z1,z2,z3,z865,z6]),(0,[z0,z1,z2,z3,z4,z866])],[(0,[z516,z13,z0,z1,z2,z3]),(0,[z0,z1,z867,z3,z4,z6]),(0,[z868,z0,z1,z2,z3,z4])],[(0,[z869,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z147,z4]),(0,[z11,z13,z1,z2,z3,z21]),(0,[z397,z0,z1,z2,z3,z12]),(0,[z568,z0,z1,z304,z3,z4]),(0,[z870,z0,z1,z2,z3,z4]),(0,[z13,z154,z0,z2,z3,z190]),(0,[z77,z0,z69,z3,z4,z6]),(0,[z77,z0,z713,z3,z4,z6]),(0,[z283,z0,z2,z3,z4,z871])]],
   [[(0,[z0,z1,z2,z3,z872,z6]),(0,[z1,z2,z3,z873,z59,z6]),(0,[z11,z13,z115,z2,z3,z4]),(0,[z0,z291,z2,z3,z4,z130]),(0,[z874,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z787,z6])],[(0,[z0,z1,z2,z3,z4,z875]),(0,[z0,z1,z2,z4,z342,z6]),(0,[z0,z1,z2,z3,z876,z6]),(0,[z0,z1,z2,z4,z830,z73])],[(0,[z93,z143,z0,z1,z3,z4]),(0,[z11,z0,z715,z2,z3,z4]),(0,[z150,z0,z1,z2,z170,z4]),(0,[z877,z16,z1,z2,z3,z4]),(0,[z878,z0,z2,z3,z4,z6])],[(0,[z879,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z880]),(0,[z11,z16,z1,z2,z3,z4]),(0,[z0,z1,z881,z3,z4,z6])],[(0,[z301,z0,z119,z1,z3,z6]),(0,[z882,z0,z1,z2,z3,z6]),(0,[z33,z0,z2,z654,z4,z6]),(0,[z90,z0,z1,z694,z3,z6]),(0,[z883,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z884]),(0,[z225,z11,z0,z2,z3,z4]),(0,[z885,z1,z2,z3,z4,z6])],[(0,[z886,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z887]),(0,[z0,z1,z2,z3,z4,z888]),(0,[z0,z1,z2,z3,z12,z6]),(0,[z889,z1,z2,z3,z4,z6]),(0,[z225,z0,z2,z3,z491,z6]),(0,[z0,z1,z890,z3,z4,z6])]],
   [[(0,[z1,z2,z3,z355,z4,z6]),(0,[z0,z1,z2,z3,z21,z6]),(0,[z1,z2,z3,z4,z873,z6]),(0,[z0,z1,z2,z3,z891,z4]),(0,[z276,z1,z2,z3,z167,z4])],[(0,[z90,z13,z0,z1,z3,z103]),(0,[z892,z1,z2,z3,z4,z6]),(0,[z154,z0,z1,z2,z3,z91])],[(0,[z11,z0,z383,z1,z2,z4]),(0,[z0,z1,z2,z893,z4,z6]),(0,[z0,z894,z2,z3,z4,z6]),(0,[z181,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z895,z4])],[(0,[z0,z1,z2,z465,z4,z130])],[(0,[z0,z1,z896,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z778]),(0,[z0,z1,z2,z897,z4,z6]),(0,[z127,z0,z1,z2,z697,z4])],[(1,[z0,z291,z2,z3,z12]),(0,[z0,z2,z3,z4,z57,z6]),(0,[z898,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z4,z830])],[(0,[z19,z119,z20,z3,z4,z6]),(0,[z899,z0,z291,z2,z4,z6]),(0,[z0,z1,z304,z3,z4,z100]),(0,[z319,z0,z1,z2,z3,z900]),(0,[z15,z0,z456,z2,z3,z6]),(0,[z0,z1,z2,z3,z901,z4]),(0,[z0,z1,z2,z3,z4,z193])],[(0,[z902,z0,z1,z2,z3,z4]),(0,[z0,z1,z3,z4,z903,z6]),(0,[z0,z1,z2,z3,z904,z6]),(0,[z13,z0,z1,z2,z3,z491]),(0,[z0,z1,z905,z3,z4,z6]),(0,[z90,z0,z1,z664,z3,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z906]),(0,[z13,z185,z1,z329,z3,z4]),(0,[z13,z0,z291,z2,z3,z4]),(0,[z13,z784,z0,z1,z2,z3]),(0,[z13,z0,z1,z2,z8,z4]),(0,[z0,z1,z2,z3,z4,z199]),(0,[z0,z1,z2,z4,z130,z199]),(0,[z907,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z908,z4,z6]),(0,[z336,z11,z0,z2,z3,z4]),(0,[z515,z13,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z909]),(0,[z1,z2,z3,z355,z4,z910]),(0,[z0,z1,z67,z3,z137,z4])],[(0,[z0,z20,z2,z3,z4,z199]),(0,[z11,z0,z128,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z911]),(0,[z0,z1,z2,z3,z4,z912]),(0,[z208,z0,z1,z2,z3,z6])],[(0,[z13,z19,z20,z2,z3,z4]),(0,[z0,z20,z2,z203,z4,z6]),(0,[z321,z1,z2,z3,z4,z571]),(0,[z0,z913,z2,z3,z4,z6])],[(0,[z0,z1,z2,z831,z4,z6]),(0,[z11,z0,z757,z2,z3,z4]),(0,[z13,z0,z1,z2,z914,z4]),(0,[z0,z1,z2,z3,z915,z4])],[(0,[z0,z1,z2,z3,z916,z6]),(0,[z11,z477,z1,z2,z3,z4]),(0,[z0,z1,z67,z534,z3,z4]),(0,[z0,z2,z3,z410,z167,z4]),(0,[z0,z1,z2,z23,z272,z24])],[(0,[z0,z917,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z918,z4]),(0,[z0,z1,z2,z3,z4,z919]),(0,[z0,z1,z2,z3,z920,z6]),(0,[z0,z1,z2,z3,z4,z921]),(0,[z922,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z923,z6]),(0,[z924,z0,z2,z3,z4,z6])],[(0,[z13,z0,z1,z2,z3,z12]),(0,[z0,z291,z2,z3,z4,z73]),(0,[z33,z0,z1,z2,z167,z4])]],
   [[(0,[z0,z1,z2,z3,z925,z6]),(0,[z0,z1,z2,z3,z926,z6]),(0,[z0,z2,z3,z190,z353,z6])],[(0,[z0,z1,z2,z3,z4,z229]),(0,[z276,z55,z1,z2,z4,z6])],[(0,[z0,z1,z3,z4,z927,z6]),(0,[z0,z1,z928,z3,z4,z6]),(0,[z542,z0,z1,z2,z3,z124]),(0,[z878,z0,z2,z8,z4,z6])],[(0,[z0,z1,z3,z929,z4,z6]),(0,[z752,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z930]),(0,[z268,z143,z0,z1,z2,z4]),(0,[z0,z1,z2,z3,z177,z819]),(0,[z931,z1,z2,z3,z4,z6]),(0,[z15,z0,z2,z3,z88,z6]),(0,[z0,z1,z2,z3,z932,z6]),(0,[z0,z1,z2,z3,z745,z6])],[(0,[z62,z13,z0,z1,z2,z44]),(0,[z933,z0,z1,z2,z3,z6]),(0,[z15,z0,z215,z2,z3,z6]),(0,[z0,z2,z3,z4,z37,z871])],[(0,[z0,z1,z2,z3,z4,z934]),(0,[z733,z321,z1,z2,z3,z4]),(0,[z1,z2,z3,z491,z355,z6]),(0,[z0,z2,z3,z4,z935,z6]),(0,[z936,z0,z1,z2,z3,z4])],[(0,[z93,z108,z0,z1,z3,z6]),(0,[z937,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z712,z4,z6]),(0,[z0,z1,z2,z3,z186,z6]),(0,[z0,z291,z2,z3,z29,z4]),(0,[z32,z66,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z938]),(0,[z154,z0,z2,z3,z190,z6]),(0,[z39,z0,z1,z2,z203,z4])]],
   [[(0,[z1,z329,z750,z3,z4,z6]),(0,[z939,z0,z1,z2,z3,z4]),(0,[z11,z1,z2,z372,z3,z4]),(0,[z66,z0,z2,z3,z4,z202]),(0,[z0,z1,z163,z3,z4,z51]),(0,[z0,z1,z2,z3,z167,z4]),(0,[z90,z0,z1,z3,z103,z91])],[(0,[z208,z0,z2,z3,z410,z6])],[(0,[z11,z0,z710,z2,z3,z4]),(0,[z13,z0,z1,z2,z4,z342]),(0,[z940,z0,z1,z2,z3,z4]),(0,[z480,z0,z2,z3,z4,z202]),(0,[z0,z1,z2,z3,z4,z941])],[(0,[z13,z0,z2,z3,z4,z57])],[(0,[z0,z942,z2,z3,z4,z6]),(0,[z943,z0,z1,z2,z3,z4]),(1,[z0,z1,z2,z3,z787])],[(0,[z0,z1,z2,z944,z3,z4]),(0,[z13,z0,z1,z2,z3,z945]),(0,[z0,z1,z2,z172,z4,z6]),(0,[z1,z2,z3,z4,z946,z6]),(0,[z0,z1,z2,z3,z947,z6]),(0,[z0,z1,z2,z3,z265,z30])],[(0,[z0,z1,z2,z3,z948,z6]),(0,[z19,z383,z20,z2,z4,z6]),(0,[z0,z1,z2,z104,z3,z4]),(0,[z0,z2,z3,z4,z949,z6]),(0,[z11,z0,z1,z2,z3,z491]),(0,[z13,z0,z1,z2,z34,z4]),(0,[z0,z1,z2,z8,z4,z193]),(0,[z0,z1,z2,z24,z745,z6])],[(0,[z11,z185,z1,z329,z3,z4]),(0,[z0,z1,z950,z3,z4,z6]),(0,[z11,z0,z291,z2,z3,z4]),(0,[z11,z0,z1,z2,z8,z4]),(0,[z951,z0,z1,z2,z3,z4]),(0,[z0,z2,z3,z4,z6,z871]),(0,[z0,z1,z2,z263,z4,z6]),(0,[z0,z1,z2,z952,z3,z4]),(0,[z0,z1,z18,z808,z4,z6]),(0,[z90,z0,z1,z3,z103,z6]),(0,[z52,z0,z1,z3,z4,z100])]],
   [[(0,[z62,z11,z0,z1,z2,z44]),(0,[z953,z0,z1,z2,z3,z6])],[(0,[z93,z19,z20,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z954]),(0,[z0,z1,z2,z3,z955,z6]),(0,[z127,z0,z1,z2,z3,z12])],[(0,[z11,z19,z20,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z956]),(0,[z11,z0,z1,z2,z3,z827]),(0,[z0,z2,z3,z957,z4,z6])],[(0,[z93,z0,z383,z1,z4,z6]),(0,[z0,z1,z2,z3,z958,z6]),(0,[z0,z1,z2,z3,z4,z959]),(0,[z196,z0,z1,z534,z3,z4]),(0,[z0,z960,z2,z3,z4,z6])],[(0,[z961,z0,z1,z2,z3,z6]),(0,[z110,z0,z1,z2,z3,z4]),(0,[z388,z0,z291,z2,z3,z4]),(0,[z0,z55,z2,z4,z643,z6]),(0,[z36,z0,z2,z3,z4,z871]),(0,[z516,z36,z0,z2,z3,z37]),(0,[z0,z1,z2,z3,z4,z962]),(0,[z39,z0,z1,z3,z4,z100]),(0,[z0,z1,z2,z3,z787,z30])],[],[(0,[z0,z1,z2,z3,z963,z6]),(0,[z0,z1,z964,z2,z3,z6]),(0,[z48,z11,z1,z2,z191,z4])],[(0,[z11,z0,z1,z2,z3,z965]),(0,[z11,z0,z966,z2,z3,z4]),(0,[z381,z0,z1,z2,z3,z12]),(0,[z13,z0,z967,z2,z3,z4]),(0,[z775,z276,z1,z2,z3,z4])]],
   [[(0,[z115,z0,z291,z2,z3,z4]),(0,[z11,z572,z1,z2,z3,z4]),(0,[z33,z0,z2,z968,z4,z6]),(0,[z969,z0,z1,z2,z3,z4])],[(0,[z11,z15,z0,z2,z3,z88]),(0,[z276,z11,z1,z2,z3,z4]),(0,[z0,z970,z1,z2,z3,z4]),(0,[z76,z0,z1,z491,z211,z6]),(0,[z971,z0,z1,z2,z3,z4])],[(0,[z0,z972,z2,z3,z4,z6])],[(0,[z185,z324,z1,z3,z4,z6]),(0,[z48,z1,z2,z147,z191,z4]),(0,[z0,z1,z67,z2,z203,z4])],[(0,[z11,z108,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z21,z30]),(0,[z11,z1,z2,z3,z4,z303])],[(0,[z0,z1,z2,z3,z4,z973]),(0,[z13,z1,z2,z3,z4,z86]),(0,[z0,z1,z2,z3,z974,z6]),(0,[z975,z1,z2,z3,z4,z6]),(0,[z976,z0,z1,z2,z3,z4])],[(0,[z47,z110,z1,z99,z3,z4]),(0,[z40,z1,z2,z213,z4,z6]),(0,[z144,z1,z2,z3,z873,z6]),(0,[z15,z321,z2,z3,z88,z6]),(0,[z15,z0,z2,z3,z88,z571])],[(0,[z301,z13,z0,z1,z2,z3]),(0,[z977,z0,z1,z2,z3,z4]),(0,[z0,z790,z291,z2,z4,z6]),(0,[z0,z1,z2,z3,z978,z4]),(0,[z0,z68,z713,z3,z4,z6])]],
   [[(0,[z0,z383,z1,z2,z4,z6]),(0,[z979,z0,z1,z2,z3,z4])],[(0,[z980,z0,z1,z2,z3,z4]),(0,[z268,z108,z0,z1,z2,z6]),(0,[z36,z0,z2,z3,z4,z177]),(0,[z11,z0,z1,z2,z4,z342]),(0,[z0,z1,z2,z3,z4,z900]),(0,[z0,z1,z2,z4,z130,z673]),(0,[z0,z2,z56,z968,z4,z6]),(0,[z62,z0,z2,z57,z44,z6])],[(0,[z0,z1,z2,z3,z4,z981]),(0,[z11,z0,z1,z2,z3,z175]),(0,[z0,z1,z2,z3,z4,z490]),(0,[z0,z1,z2,z3,z491,z6]),(0,[z0,z2,z3,z4,z982,z6]),(0,[z0,z1,z2,z3,z4,z91])],[(0,[z515,z0,z2,z211,z4,z6])],[(0,[z10,z0,z2,z3,z4,z199]),(0,[z0,z1,z2,z983,z4,z6]),(0,[z0,z1,z984,z2,z3,z4]),(0,[z11,z0,z917,z2,z3,z4]),(0,[z115,z0,z2,z3,z12,z6]),(0,[z0,z1,z2,z3,z985,z6]),(0,[z0,z2,z3,z190,z714,z6])],[(0,[z9,z653,z2,z3,z4,z6]),(0,[z40,z128,z2,z213,z4,z6]),(0,[z0,z1,z2,z3,z4,z986]),(0,[z11,z634,z1,z2,z3,z4]),(0,[z899,z0,z1,z2,z4,z6]),(0,[z115,z0,z2,z3,z21,z6]),(0,[z15,z13,z0,z2,z3,z88]),(0,[z13,z0,z1,z2,z263,z4]),(0,[z0,z526,z2,z3,z4,z37]),(0,[z208,z1,z2,z3,z355,z6]),(0,[z62,z0,z1,z2,z44,z6]),(0,[z127,z0,z1,z2,z4,z830])],[(0,[z0,z1,z2,z3,z4,z987]),(0,[z58,z16,z1,z2,z3,z6]),(0,[z11,z352,z1,z2,z3,z4]),(0,[z46,z0,z1,z2,z3,z302]),(0,[z33,z16,z2,z3,z4,z6]),(0,[z0,z1,z2,z988,z4,z6]),(0,[z0,z1,z2,z3,z989,z4]),(0,[z990,z0,z1,z2,z3,z4]),(0,[z991,z0,z2,z3,z4,z6])],[(0,[z13,z0,z1,z2,z3,z4]),(0,[z47,z11,z1,z99,z3,z4]),(0,[z992,z0,z1,z2,z3,z4]),(0,[z0,z1,z145,z211,z4,z6]),(0,[z665,z0,z2,z3,z4,z37]),(0,[z208,z0,z1,z2,z3,z167]),(0,[z993,z0,z2,z3,z4,z6])]],
   [[(0,[z0,z107,z3,z376,z4,z6]),(0,[z994,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z745,z6]),(0,[z995,z1,z2,z3,z4,z6])],[(0,[z93,z301,z0,z1,z3,z6]),(0,[z0,z1,z2,z3,z996,z4]),(0,[z0,z1,z2,z3,z4,z997])],[(0,[z1,z329,z3,z425,z4,z6]),(0,[z48,z1,z2,z191,z4,z6]),(0,[z11,z0,z291,z2,z3,z12]),(0,[z13,z418,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z998])],[(0,[z999,z0,z1,z2,z4,z6]),(0,[z1000,z1,z2,z3,z4,z6]),(0,[z16,z1,z295,z2,z3,z6]),(0,[z1001,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z830,z6])],[(0,[z11,z0,z1,z2,z27,z3]),(0,[z0,z1,z2,z3,z1002,z6]),(0,[z0,z1,z2,z26,z413,z4])],[(0,[z11,z291,z2,z3,z4,z60]),(0,[z11,z1,z2,z3,z503,z4]),(0,[z0,z1,z2,z3,z1003,z4])],[(0,[z721,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1004,z4]),(0,[z0,z1,z2,z1005,z4,z6]),(0,[z11,z204,z1,z2,z3,z4])],[(0,[z301,z1,z2,z3,z59,z6]),(0,[z0,z1,z2,z3,z1006,z6]),(0,[z0,z1,z2,z3,z4,z1007]),(0,[z0,z1,z2,z3,z134,z91]),(0,[z1008,z0,z1,z2,z3,z4]),(0,[z1009,z0,z2,z3,z4,z6])]],
   [[(0,[z721,z20,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z12,z202]),(0,[z0,z55,z2,z410,z4,z6])],[(0,[z0,z1,z2,z3,z1010,z6]),(0,[z0,z1,z1011,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1012]),(0,[z0,z1,z3,z4,z1013,z6]),(0,[z0,z291,z2,z3,z4,z12]),(0,[z1014,z0,z1,z2,z3,z4]),(0,[z882,z13,z0,z1,z2,z3]),(0,[z1015,z1,z2,z3,z4,z6]),(0,[z1016,z1,z2,z3,z4,z6]),(0,[z0,z1,z67,z3,z4,z51])],[(0,[z0,z383,z119,z1,z4,z6]),(0,[z76,z0,z410,z211,z4,z6])],[(0,[z93,z250,z0,z1,z3,z4]),(0,[z0,z1,z3,z4,z1017,z6]),(0,[z11,z0,z1,z2,z3,z1018]),(0,[z429,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1019])],[(0,[z0,z1,z3,z1020,z4,z6]),(0,[z0,z1,z2,z3,z4,z1021]),(0,[z9,z10,z2,z3,z4,z177]),(0,[z0,z1,z2,z3,z1022,z4]),(0,[z33,z0,z2,z35,z4,z6]),(0,[z1023,z0,z1,z2,z3,z4])],[(0,[z11,z0,z1,z17,z18,z4]),(0,[z0,z68,z107,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1024]),(0,[z0,z1,z2,z3,z29,z787])],[(0,[z0,z1,z2,z3,z4,z1025]),(0,[z11,z0,z1,z2,z172,z4]),(0,[z11,z515,z0,z2,z3,z4]),(0,[z13,z0,z2,z3,z410,z4]),(0,[z13,z0,z1,z2,z23,z24]),(0,[z1026,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1027,z4,z6]),(0,[z127,z0,z1,z2,z4,z394])],[(0,[z0,z1,z2,z914,z4,z6]),(0,[z0,z1028,z1,z2,z4,z6]),(0,[z0,z1029,z1,z2,z3,z4]),(0,[z11,z1,z2,z3,z615,z4]),(0,[z840,z276,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z1030,z6]),(0,[z0,z1,z2,z4,z1031,z6]),(0,[z1032,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1033,z6]),(0,[z0,z1,z2,z3,z4,z1034]),(0,[z46,z0,z1,z2,z3,z29])],[(0,[z13,z0,z119,z1,z3,z4]),(0,[z0,z1,z2,z3,z4,z1035]),(0,[z0,z68,z575,z3,z4,z6]),(0,[z40,z1,z2,z831,z4,z6]),(0,[z11,z0,z291,z2,z3,z21]),(0,[z225,z0,z2,z3,z4,z6]),(0,[z46,z16,z1,z2,z3,z6])],[(0,[z335,z0,z1,z2,z3,z4]),(0,[z77,z319,z0,z69,z3,z6]),(0,[z0,z1,z2,z1036,z4,z6])],[(0,[z721,z19,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z138,z30]),(0,[z0,z1,z2,z3,z4,z1037]),(0,[z0,z1,z2,z3,z4,z63])],[(0,[z11,z0,z1,z2,z3,z848]),(0,[z11,z472,z1,z2,z3,z4])],[(0,[z93,z0,z1,z3,z4,z6]),(0,[z93,z268,z0,z1,z4,z6]),(0,[z11,z144,z1,z2,z3,z59]),(0,[z1038,z0,z1,z2,z3,z4]),(0,[z13,z1,z2,z3,z4,z296]),(0,[z877,z0,z1,z2,z3,z4]),(0,[z0,z2,z3,z4,z871,z202])],[(0,[z11,z0,z1,z2,z3,z4]),(0,[z11,z301,z0,z1,z2,z3]),(0,[z0,z1,z3,z4,z1039,z6]),(0,[z9,z10,z2,z3,z4,z210]),(0,[z0,z1,z2,z3,z4,z1040]),(0,[z0,z967,z2,z3,z4,z6]),(0,[z13,z1,z2,z3,z4,z89]),(0,[z0,z1,z2,z3,z4,z1041]),(0,[z1042,z0,z1,z2,z3,z4])],[(0,[z9,z10,z2,z3,z4,z6]),(0,[z93,z0,z56,z3,z4,z6]),(0,[z0,z1043,z2,z3,z4,z6]),(0,[z40,z1,z2,z213,z4,z54]),(0,[z90,z11,z0,z1,z3,z103]),(0,[z1044,z0,z1,z2,z3,z4]),(0,[z208,z13,z0,z1,z2,z3]),(0,[z0,z1,z2,z1045,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z1046]),(0,[z0,z1,z2,z3,z965,z6]),(0,[z127,z0,z1,z2,z170,z4]),(0,[z16,z1,z2,z3,z4,z490]),(0,[z283,z0,z2,z3,z4,z202]),(0,[z0,z1,z2,z1047,z4,z6]),(0,[z0,z1,z2,z4,z745,z6])],[(0,[z33,z0,z383,z2,z4,z6]),(0,[z0,z291,z2,z3,z4,z6]),(0,[z9,z721,z2,z3,z4,z6]),(0,[z185,z1,z329,z3,z4,z6]),(0,[z1048,z0,z1,z2,z3,z6]),(0,[z11,z154,z0,z2,z3,z190]),(0,[z13,z321,z1,z2,z3,z4]),(0,[z319,z0,z1,z2,z3,z6])],[(0,[z58,z1,z2,z3,z134,z135]),(0,[z0,z1,z2,z203,z4,z199]),(0,[z0,z2,z3,z968,z4,z6])],[(0,[z268,z301,z0,z1,z2,z6]),(1,[z0,z2,z3,z714,z6]),(0,[z0,z1,z3,z4,z1049,z6]),(1,[z0,z1,z3,z4,z738])],[(0,[z185,z1,z329,z3,z4,z235]),(0,[z323,z0,z291,z2,z3,z4])],[(0,[z336,z0,z2,z3,z4,z6]),(0,[z1050,z0,z1,z3,z4,z6]),(0,[z1,z2,z3,z831,z4,z6]),(0,[z0,z1,z2,z3,z4,z1051]),(0,[z0,z1,z2,z3,z4,z1052]),(1,[z0,z2,z968,z4,z6]),(0,[z0,z1,z2,z1053,z4,z6])],[(0,[z1054,z0,z1,z2,z3,z177]),(0,[z0,z1,z2,z3,z945,z6]),(0,[z1055,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z1056,z6])],[(0,[z16,z1,z2,z3,z4,z6])]],
   [[(0,[z1,z750,z99,z3,z4,z6]),(0,[z115,z0,z2,z3,z4,z37]),(0,[z15,z0,z1,z2,z3,z91]),(0,[z154,z0,z2,z3,z612,z6])],[(0,[z0,z1,z2,z3,z4,z1057]),(0,[z0,z1,z2,z3,z1058,z6]),(0,[z1059,z0,z2,z3,z4,z6]),(0,[z1060,z1,z2,z3,z4,z6]),(0,[z0,z2,z968,z35,z4,z6]),(0,[z0,z2,z3,z714,z88,z6])],[(0,[z93,z33,z0,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1061]),(0,[z208,z11,z0,z1,z2,z3]),(0,[z154,z0,z2,z3,z714,z6])],[(0,[z1,z2,z213,z408,z4,z6]),(0,[z0,z1,z801,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z135]),(0,[z899,z11,z0,z291,z2,z4]),(0,[z11,z1062,z0,z2,z3,z4]),(0,[z11,z1,z2,z3,z4,z535]),(0,[z13,z618,z1,z2,z3,z4]),(0,[z1063,z1,z2,z3,z4,z6]),(0,[z1014,z321,z1,z2,z3,z4]),(0,[z1064,z0,z1,z2,z3,z4])],[(0,[z108,z0,z383,z1,z2,z6]),(0,[z185,z1,z329,z3,z4,z369]),(0,[z682,z1,z2,z3,z134,z6]),(0,[z0,z1,z2,z3,z714,z6])],[(0,[z268,z19,z20,z2,z4,z6]),(0,[z268,z250,z0,z1,z2,z4]),(0,[z13,z40,z1,z2,z213,z4]),(0,[z0,z1,z2,z3,z1065,z4]),(0,[z11,z0,z1,z2,z23,z24]),(0,[z11,z1,z2,z3,z4,z706]),(0,[z0,z1,z67,z3,z4,z360]),(0,[z516,z0,z1,z2,z3,z29]),(0,[z276,z1,z2,z3,z491,z6]),(0,[z0,z1,z2,z3,z4,z1066])],[(0,[z250,z0,z2,z3,z4,z202]),(0,[z250,z108,z0,z1,z2,z3]),(0,[z0,z790,z1,z2,z4,z6]),(0,[z0,z1,z2,z26,z136,z4]),(0,[z0,z1,z2,z968,z4,z6]),(0,[z0,z1,z2,z3,z519,z30]),(0,[z0,z1,z2,z3,z4,z1067])],[(0,[z0,z1,z2,z1068,z3,z4]),(0,[z0,z1,z2,z3,z491,z167])]],
   [[(0,[z11,z0,z119,z1,z3,z4]),(0,[z0,z1,z1069,z3,z4,z6]),(0,[z46,z0,z1,z2,z3,z65]),(0,[z13,z1,z2,z3,z4,z776])],[(0,[z1054,z0,z1,z2,z3,z6]),(0,[z1070,z0,z1,z2,z4,z6]),(0,[z40,z230,z1,z2,z4,z6]),(0,[z46,z0,z1,z2,z3,z176]),(0,[z13,z0,z1,z2,z3,z21]),(0,[z0,z68,z107,z3,z4,z28]),(0,[z0,z1,z2,z1071,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1072]),(0,[z397,z115,z0,z2,z3,z4]),(0,[z233,z0,z345,z2,z3,z4]),(0,[z13,z1,z2,z3,z355,z4]),(0,[z0,z68,z107,z34,z4,z6]),(0,[z225,z208,z0,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z1073]),(0,[z33,z0,z2,z457,z4,z6]),(1,[z1,z2,z3,z873,z6]),(0,[z241,z1,z2,z3,z59,z6]),(0,[z0,z1,z2,z3,z4,z1074])],[(0,[z0,z1,z2,z3,z4,z1075]),(0,[z144,z1,z2,z3,z59,z6]),(0,[z0,z1,z2,z3,z65,z12]),(0,[z11,z0,z1,z2,z893,z4]),(0,[z0,z1,z3,z1076,z4,z6]),(0,[z0,z1,z2,z1077,z4,z6]),(0,[z0,z1,z2,z3,z4,z871]),(0,[z0,z1,z2,z3,z4,z1078])],[(0,[z0,z1079,z2,z3,z4,z6]),(0,[z0,z1080,z2,z3,z4,z6]),(0,[z782,z0,z2,z3,z4,z6]),(0,[z13,z0,z1,z2,z3,z904]),(0,[z0,z1,z2,z808,z4,z6]),(0,[z276,z225,z2,z3,z4,z6]),(0,[z0,z1,z3,z4,z738,z6]),(0,[z0,z1,z2,z3,z1081,z4]),(0,[z0,z1,z2,z3,z400,z30])],[(0,[z0,z1,z713,z3,z4,z6]),(0,[z1082,z1,z2,z3,z4,z6]),(0,[z0,z1,z808,z211,z4,z6]),(0,[z76,z208,z0,z1,z211,z6]),(0,[z0,z1,z2,z263,z4,z193])],[(0,[z0,z1,z2,z1083,z4,z6]),(0,[z0,z2,z3,z1084,z4,z6]),(0,[z0,z1,z2,z3,z59,z91]),(0,[z15,z0,z2,z3,z258,z6]),(0,[z33,z0,z2,z35,z4,z70]),(0,[z0,z1,z2,z3,z4,z1085]),(0,[z0,z1,z2,z3,z4,z1086]),(0,[z0,z1,z295,z3,z374,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z1087]),(0,[z11,z1,z2,z3,z4,z60]),(0,[z0,z2,z3,z4,z1088,z6]),(0,[z0,z1,z1089,z3,z4,z6]),(0,[z0,z1,z2,z3,z29,z688])],[(0,[z0,z1,z2,z3,z4,z1090]),(0,[z11,z0,z1,z2,z3,z12]),(0,[z225,z2,z3,z355,z4,z6]),(0,[z1,z2,z3,z4,z1091,z6])],[(0,[z0,z1,z2,z3,z4,z1092]),(0,[z1,z2,z3,z4,z6,z776]),(0,[z76,z0,z1,z167,z211,z4]),(0,[z0,z1,z17,z808,z4,z6])],[(0,[z11,z0,z1,z2,z3,z1093]),(0,[z261,z0,z1,z2,z3,z302]),(0,[z13,z0,z55,z2,z56,z4]),(0,[z1,z2,z3,z4,z89,z776]),(0,[z0,z1,z2,z3,z4,z1094])],[(0,[z0,z1,z2,z3,z4,z1095]),(0,[z0,z1,z2,z3,z29,z21]),(0,[z515,z0,z2,z3,z4,z1024])],[(0,[z0,z1,z2,z3,z1096,z6]),(0,[z0,z1,z2,z3,z4,z1097]),(0,[z16,z2,z56,z3,z4,z6]),(0,[z0,z1,z2,z203,z4,z130])],[(0,[z0,z291,z304,z2,z3,z4]),(0,[z0,z1,z2,z1098,z3,z4])],[(0,[z0,z1,z2,z3,z1099,z4]),(0,[z0,z1,z2,z3,z832,z6]),(0,[z1100,z1,z2,z3,z4,z6])]],
   [[(0,[z143,z0,z383,z1,z2,z4]),(0,[z47,z1,z104,z99,z3,z4]),(0,[z498,z0,z1,z2,z136,z4]),(0,[z13,z214,z1,z2,z3,z4]),(0,[z33,z0,z2,z315,z4,z6]),(0,[z76,z1,z355,z211,z4,z6]),(0,[z225,z76,z0,z211,z4,z6])],[(0,[z0,z1,z2,z3,z4,z177]),(0,[z1101,z0,z1,z2,z3,z4]),(0,[z1102,z0,z1,z2,z3,z6]),(0,[z1,z2,z750,z3,z4,z6]),(0,[z16,z1,z2,z3,z4,z571]),(0,[z0,z1,z2,z3,z4,z1103])],[(0,[z33,z0,z128,z2,z4,z6]),(0,[z278,z0,z1,z2,z465,z4])],[(0,[z0,z1,z2,z4,z1104,z6]),(0,[z58,z1,z2,z3,z134,z6]),(0,[z579,z11,z1,z2,z3,z4]),(0,[z11,z1,z2,z3,z4,z636]),(0,[z1105,z0,z1,z2,z3,z4])],[(0,[z11,z0,z1,z2,z3,z788]),(0,[z46,z0,z1,z2,z3,z787])],[(0,[z0,z1,z2,z3,z4,z1106]),(0,[z11,z0,z2,z3,z4,z57]),(0,[z0,z1,z2,z26,z3,z12]),(0,[z76,z0,z1,z211,z4,z6]),(0,[z208,z0,z1,z2,z44,z6]),(0,[z126,z0,z1,z2,z3,z491])],[(0,[z1,z2,z3,z4,z1107,z6]),(0,[z39,z0,z1,z3,z4,z260]),(0,[z36,z0,z2,z3,z37,z175]),(0,[z0,z1,z2,z3,z424,z30]),(0,[z0,z1,z2,z3,z272,z4])],[(0,[z250,z0,z383,z1,z2,z4]),(0,[z0,z1,z2,z4,z1108,z6]),(0,[z1109,z0,z1,z2,z3,z6]),(0,[z11,z1,z2,z3,z4,z776]),(0,[z1110,z0,z1,z2,z3,z6]),(0,[z0,z632,z2,z3,z4,z202]),(0,[z0,z1,z2,z23,z663,z6]),(0,[z127,z0,z1,z2,z4,z130])]],
   [[(0,[z185,z1,z329,z3,z94,z6]),(0,[z11,z0,z1,z2,z3,z21]),(0,[z11,z0,z1,z2,z34,z4]),(0,[z1111,z1,z2,z3,z4,z6]),(0,[z1112,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z571,z30]),(0,[z0,z1,z2,z1113,z3,z4])],[(0,[z40,z1,z2,z213,z4,z273]),(0,[z11,z458,z1,z2,z3,z4]),(0,[z2,z3,z410,z355,z4,z6])],[(0,[z1114,z0,z1,z3,z4,z6]),(0,[z0,z1115,z2,z3,z4,z6]),(0,[z13,z115,z0,z2,z3,z4]),(0,[z13,z0,z1,z711,z3,z4]),(0,[z0,z2,z410,z34,z4,z6]),(0,[z0,z1,z2,z3,z1116,z4]),(0,[z90,z0,z1,z8,z103,z6])],[(0,[z0,z1,z2,z3,z4,z210]),(0,[z0,z1,z2,z3,z873,z6])],[(0,[z0,z1,z2,z3,z4,z6]),(0,[z108,z19,z20,z2,z3,z6]),(0,[z0,z2,z3,z4,z1117,z6]),(0,[z11,z0,z894,z2,z3,z4]),(0,[z13,z0,z68,z107,z3,z4]),(0,[z13,z317,z1,z2,z3,z4]),(0,[z0,z1118,z2,z3,z4,z6])],[(0,[z388,z0,z1,z2,z3,z21]),(0,[z0,z291,z2,z3,z4,z30])],[(0,[z93,z13,z0,z1,z3,z4]),(0,[z0,z1,z2,z3,z1119,z6])],[(0,[z0,z1,z2,z3,z4,z235]),(0,[z0,z1,z2,z1120,z3,z4]),(0,[z11,z0,z1,z2,z3,z872]),(0,[z0,z1,z2,z3,z1121,z6])]],
   [[(0,[z0,z1,z2,z3,z12,z100])],[(0,[z0,z1,z2,z3,z4,z1122]),(0,[z0,z1,z1123,z3,z4,z6]),(0,[z278,z0,z291,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1124]),(0,[z13,z0,z1,z2,z3,z186]),(0,[z0,z55,z1,z2,z167,z4])],[(0,[z58,z1,z2,z3,z386,z6]),(0,[z0,z1,z2,z3,z4,z1125]),(0,[z1126,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z1127,z6]),(0,[z1128,z0,z1,z2,z3,z4]),(0,[z1129,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z203,z4,z73]),(0,[z515,z0,z2,z3,z4,z1066])],[(0,[z0,z2,z3,z4,z177,z202]),(0,[z58,z1,z2,z3,z176,z134]),(0,[z11,z1,z2,z3,z4,z312]),(1,[z1,z2,z3,z4,z776]),(0,[z0,z1,z2,z3,z4,z910]),(0,[z0,z1,z2,z745,z44,z6])],[(0,[z283,z0,z291,z2,z3,z4]),(0,[z123,z0,z1,z2,z3,z29])],[(0,[z0,z1,z2,z3,z1130,z6]),(0,[z0,z1,z2,z3,z4,z369]),(0,[z0,z1,z2,z3,z4,z1131]),(0,[z0,z966,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1132]),(0,[z0,z1,z2,z3,z4,z738])]],
   [[(0,[z39,z0,z291,z2,z3,z4]),(0,[z0,z1,z2,z3,z1133,z6]),(0,[z0,z1,z1134,z2,z3,z6]),(0,[z516,z0,z1,z2,z3,z571]),(0,[z0,z1,z2,z3,z4,z1135])],[(0,[z268,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z1136,z4,z6]),(0,[z0,z1,z2,z1137,z4,z6]),(0,[z1062,z0,z2,z3,z4,z6]),(0,[z0,z1138,z2,z3,z4,z6]),(0,[z90,z0,z1,z3,z257,z6]),(0,[z11,z799,z0,z2,z3,z4]),(0,[z11,z0,z1138,z2,z3,z4]),(0,[z0,z1,z2,z3,z12,z51]),(0,[z0,z1,z2,z26,z4,z830])],[(0,[z11,z0,z1,z2,z3,z1127]),(0,[z1,z2,z3,z355,z901,z4]),(0,[z0,z1,z2,z3,z1139,z6])],[(0,[z1140,z0,z1,z2,z3,z4]),(0,[z0,z291,z2,z3,z136,z4]),(0,[z76,z0,z1,z808,z4,z6]),(0,[z1141,z0,z1,z2,z3,z6])],[(0,[z0,z1,z2,z3,z1093,z6]),(0,[z0,z1,z2,z3,z65,z4]),(0,[z11,z0,z773,z2,z3,z4]),(0,[z46,z0,z1,z2,z3,z12]),(0,[z0,z2,z3,z4,z714,z6]),(0,[z0,z1,z2,z203,z29,z4])],[(0,[z1142,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z8,z4,z91])],[(0,[z0,z1,z2,z3,z4,z1143]),(0,[z0,z1,z2,z3,z4,z724]),(0,[z1,z2,z3,z134,z873,z6]),(0,[z11,z1,z2,z61,z3,z4]),(0,[z1144,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1145,z4]),(0,[z276,z208,z1,z2,z3,z6]),(0,[z0,z2,z3,z4,z1146,z6])],[(0,[z250,z36,z0,z2,z3,z4]),(0,[z0,z1,z2,z1147,z4,z6]),(0,[z11,z791,z0,z2,z3,z4]),(0,[z11,z0,z1,z2,z263,z4]),(0,[z77,z13,z0,z69,z3,z4]),(0,[z0,z1,z2,z3,z4,z1148]),(0,[z1149,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z1150,z6]),(0,[z90,z0,z1,z3,z771,z6])]],
   [[(0,[z143,z19,z20,z2,z3,z4]),(0,[z721,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z1151,z4,z6]),(0,[z9,z10,z13,z2,z3,z4])],[(0,[z301,z58,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z862,z94]),(0,[z144,z181,z1,z2,z3,z59]),(0,[z11,z319,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z4,z1152])],[(0,[z0,z1,z2,z3,z4,z1153]),(0,[z0,z1,z2,z3,z1154,z4]),(0,[z899,z11,z0,z1,z2,z4]),(0,[z1155,z1,z2,z3,z4,z6]),(0,[z1156,z1,z2,z3,z4,z6])],[(0,[z11,z0,z68,z107,z3,z4]),(0,[z208,z0,z1,z2,z23,z6]),(0,[z1157,z0,z1,z2,z3,z4])],[(0,[z250,z0,z291,z2,z3,z4]),(0,[z13,z1,z2,z3,z4,z219]),(0,[z0,z1,z2,z1158,z4,z6]),(0,[z0,z1,z2,z8,z4,z6]),(0,[z1159,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z1160,z4,z6])],[(0,[z0,z1,z2,z3,z1161,z6]),(0,[z11,z0,z1,z2,z3,z1162]),(0,[z319,z0,z1,z2,z3,z751]),(0,[z126,z225,z0,z2,z3,z4])],[(0,[z11,z0,z942,z2,z3,z4]),(0,[z319,z13,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z4,z571]),(0,[z0,z2,z3,z491,z410,z6])],[(0,[z250,z19,z20,z2,z3,z4]),(0,[z301,z16,z1,z2,z3,z6]),(0,[z185,z1,z750,z3,z4,z6]),(0,[z0,z1163,z1,z2,z3,z4]),(0,[z13,z0,z1,z2,z203,z4]),(0,[z0,z68,z107,z3,z4,z229])]],
   [[(0,[z1164,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1165,z6]),(0,[z81,z1,z2,z3,z59,z6]),(0,[z11,z0,z790,z291,z2,z4]),(0,[z0,z1,z2,z3,z4,z28]),(0,[z0,z1,z2,z27,z3,z6])],[(0,[z0,z1,z2,z3,z1166,z6]),(0,[z11,z0,z1,z2,z3,z186]),(0,[z144,z1,z2,z3,z65,z59]),(0,[z568,z0,z1,z2,z3,z12]),(0,[z0,z1,z2,z1167,z4,z6])],[(0,[z143,z108,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z4,z1168]),(0,[z77,z11,z0,z69,z3,z4]),(0,[z283,z0,z2,z203,z4,z202]),(0,[z516,z0,z1,z2,z3,z30]),(0,[z1,z2,z3,z167,z355,z4])],[(0,[z0,z1,z2,z3,z1162,z6]),(0,[z268,z0,z119,z1,z4,z6]),(0,[z1169,z0,z1,z3,z4,z6]),(0,[z114,z0,z1,z482,z3,z4]),(0,[z0,z1,z2,z3,z1170,z6]),(0,[z1171,z1,z2,z3,z4,z6]),(0,[z0,z55,z2,z968,z4,z6]),(0,[z62,z0,z1,z2,z8,z6])],[(0,[z0,z1,z2,z1172,z3,z4]),(0,[z1173,z0,z1,z2,z3,z6]),(0,[z1174,z1,z2,z3,z4,z6]),(0,[z276,z2,z3,z410,z4,z6])],[(0,[z0,z1,z2,z3,z4,z54]),(0,[z0,z1,z2,z3,z4,z776]),(0,[z126,z208,z0,z1,z2,z3]),(0,[z1175,z0,z1,z2,z3,z4]),(0,[z1176,z1,z2,z3,z4,z6])],[(0,[z301,z0,z383,z1,z2,z6]),(0,[z11,z13,z291,z2,z3,z4]),(0,[z1177,z0,z1,z2,z3,z4]),(1,[z0,z2,z3,z4,z871]),(0,[z1178,z0,z1,z2,z3,z4]),(0,[z39,z0,z1,z220,z3,z4]),(0,[z0,z1,z3,z4,z1179,z6])],[(0,[z1180,z0,z1,z2,z3,z6]),(0,[z1181,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z70])]],
   [[(0,[z0,z1,z2,z3,z65,z30]),(0,[z11,z0,z1,z2,z1137,z4]),(0,[z11,z0,z2,z3,z410,z4]),(0,[z0,z291,z67,z2,z3,z4]),(0,[z1182,z0,z1,z2,z3,z4]),(1,[z0,z713,z3,z4,z6]),(0,[z1183,z1,z2,z3,z4,z6])],[(0,[z13,z16,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z787,z265])],[(0,[z10,z700,z2,z3,z4,z6]),(0,[z0,z55,z128,z2,z4,z6]),(0,[z11,z483,z1,z2,z3,z4]),(0,[z225,z0,z2,z3,z167,z4]),(0,[z0,z1,z2,z23,z24,z63])],[(0,[z1184,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z94,z6]),(0,[z0,z68,z107,z172,z4,z6]),(0,[z515,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1185,z6])],[(0,[z522,z20,z2,z3,z4,z6]),(0,[z1186,z1,z2,z3,z4,z6]),(0,[z126,z76,z0,z1,z211,z4]),(0,[z1,z2,z3,z4,z1187,z6]),(0,[z1,z2,z3,z4,z1188,z6])],[(0,[z47,z1,z99,z3,z4,z6]),(0,[z11,z13,z1,z2,z3,z12]),(0,[z241,z13,z1,z2,z3,z4]),(0,[z126,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1189,z4])],[(0,[z10,z721,z2,z3,z4,z6]),(0,[z115,z0,z2,z3,z4,z177]),(0,[z48,z1,z2,z234,z4,z6]),(0,[z0,z1,z2,z3,z12,z37]),(0,[z1190,z0,z1,z2,z3,z4])],[(0,[z276,z1,z2,z3,z4,z6]),(0,[z1191,z0,z1,z2,z3,z4]),(0,[z700,z13,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1192])]],
   [[(0,[z108,z0,z1,z2,z3,z6]),(0,[z13,z0,z383,z1,z2,z4]),(0,[z0,z1,z2,z4,z1193,z6]),(0,[z58,z1,z2,z3,z873,z6]),(0,[z11,z516,z0,z1,z2,z3]),(0,[z0,z1,z2,z1194,z4,z6]),(0,[z1195,z0,z1,z2,z3,z6])],[(0,[z0,z1,z2,z1196,z4,z6]),(0,[z13,z0,z1,z1123,z3,z4]),(0,[z1197,z0,z1,z2,z3,z4]),(0,[z1198,z0,z1,z2,z3,z4]),(0,[z90,z0,z1,z3,z103,z193])],[(0,[z33,z301,z0,z2,z3,z6]),(0,[z0,z1,z2,z1199,z3,z4]),(0,[z0,z1,z2,z1200,z4,z6]),(0,[z0,z1,z2,z3,z4,z1201]),(0,[z0,z1,z351,z18,z4,z6])],[(0,[z363,z20,z2,z3,z4,z6]),(0,[z301,z143,z0,z1,z2,z3]),(0,[z1,z2,z831,z191,z4,z6]),(0,[z336,z0,z2,z3,z4,z795]),(0,[z11,z321,z1,z2,z3,z4]),(0,[z1202,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z4,z1203,z6]),(0,[z11,z115,z0,z2,z3,z12])],[(0,[z0,z1,z2,z3,z1018,z6]),(0,[z0,z1,z2,z465,z3,z12]),(0,[z11,z1,z2,z3,z659,z4]),(0,[z0,z1,z2,z3,z1204,z4]),(0,[z153,z0,z1,z2,z84,z4]),(0,[z0,z1,z2,z4,z1205,z6])],[(0,[z39,z0,z1,z3,z4,z738])],[(0,[z10,z609,z2,z3,z4,z6]),(0,[z48,z1,z2,z831,z4,z6]),(0,[z154,z0,z95,z2,z3,z6]),(0,[z225,z13,z0,z2,z3,z4]),(0,[z0,z1,z2,z3,z1206,z6]),(0,[z276,z33,z1,z2,z4,z6]),(0,[z0,z1,z1207,z3,z4,z6]),(0,[z0,z1,z378,z18,z4,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 530) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 530).take 526) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1056).take 175) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1231)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [530, 526, 175] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 123).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 123).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 230).take 26).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [123, 107, 26] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_nil pcend)))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 8) (nb2 := 256) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_123266

theorem PEqualNP.Outside.L_meta_123266 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717088 * 2 ^ 32 + 4003514368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4003514368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_123266.solve