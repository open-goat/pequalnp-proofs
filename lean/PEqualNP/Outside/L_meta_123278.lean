import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123278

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
  Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x110e185bc0785ada#64 ++ 0x0221c30b780f0b5b#64 ++ 0xfb1e38ffc0f8fffd#64 ++ 0x7f63c71ff81f1fff#64 : BitVec 256),
   (0x0162c3385b1bc629#64 ++ 0x002c58670b6378c5#64 ++ 0xfde3c738ff3fc63f#64 ++ 0xbfbc78e71fe7f8c7#64 : BitVec 256),
   (0x2e016dc0af80ad70#64 ++ 0x85c02db815f015ae#64 ++ 0xfe03ffc0ffc0ffff#64 ++ 0xdfc07ff81ff81fff#64 : BitVec 256),
   (0x0eb407ad05ed0780#64 ++ 0x41d680f5a0bda0f0#64 ++ 0x3ffc07ff07ff07c1#64 ++ 0xe7ff80ffe0ffe0f8#64 : BitVec 256),
   (0x67dff00006f6f000#64 ++ 0x2cfbfe0000dede00#64 ++ 0xaffff80007fff801#64 ++ 0xf5ffff0000ffff00#64 : BitVec 256),
   (0xd7fbbef6f0000000#64 ++ 0x1aff77dede000000#64 ++ 0x37fffffff8000006#64 ++ 0x06ffffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [13, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0162c3385b1bc629 0x002c58670b6378c5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z1 : W := mkw 0x0eb407ad05ed0780 0x41d680f5a0bda0f0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z2 : W := mkw 0x110e185bc0785ada 0x0221c30b780f0b5b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z3 : W := mkw 0x2e016dc0af80ad70 0x85c02db815f015ae 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z4 : W := mkw 0x67dff00006f6f000 0x2cfbfe0000dede00 0xaffff80007fff801 0xf5ffff0000ffff00

def z5 : W := mkw 0xd7fbbef6f0000000 0x1aff77dede000000 0x37fffffff8000006 0x06ffffffff000000

def z6 : W := mkw 0xdffbbff6f9000d70 0x9bff77fedf2001ae 0x77fffffff80007fe 0x0effffffff0000ff

def z7 : W := mkw 0x110a1852c0000850 0x0221430a5800010a 0xfb1e38ffc0c0fffd 0x5f63c71ff8181fff

def z8 : W := mkw 0xfffbfff6ff80ad70 0x9fff7ffedff015ae 0xffffffffffc0ffff 0xdffffffffff81fff

def z9 : W := mkw 0x116e923b507b528b 0x022dd2476a0f6a51 0x01fc003f003f0000 0x203f8007e007e000

def z10 : W := mkw 0x116edb7bdb7bdefb 0x022ddb6f7b6f7bdf 0xffffffffffffffff 0xffffffffffffffff

def z11 : W := mkw 0x2e01248024802100 0x85c0249004900420 0x0000000000000000 0x0000000000000000

def z12 : W := mkw 0x110a185ac0184208 0x0221430b58030841 0xfb1e38ffc038c63d 0x3f63c71ff80718c7

def z13 : W := mkw 0x0004000900680280 0x00008001200d0050 0x3b1c00ff00f807c1 0x6763801fe01f00f8

def z14 : W := mkw 0x1fbe1fffc5fd5fda 0x43f7c3fff8bfabfb 0xfffe3fffc7fffffd 0xffffc7fff8ffffff

def z15 : W := mkw 0x2e0165802f80a520 0x85c02cb005f014a4 0x0401c7003f000002 0x808038e007e00000

def z16 : W := mkw 0x0142c0000212c000 0x0028580000425800 0x8003c0000000c000 0x1000780000001800

def z17 : W := mkw 0xd7fbbffef9090629 0x1aff77ffdf2120c5 0x77fffffff800063e 0x0effffffff0000c7

def z18 : W := mkw 0x06b006a400000000 0x00d600d480000000 0x37fc07ff00000000 0x06ff80ffe0000000

def z19 : W := mkw 0xd7ffbefff0785ada 0x1afff7dffe0f0b5b 0xfffffffff8f8ffff 0x7fffffffff1f1fff

def z20 : W := mkw 0x1000085bc0080ada 0x0200010b7801015b 0x500000ffc00007fc 0x0a00001ff80000ff

def z21 : W := mkw 0x77dff85bc6fefada 0x2efbff0b78dfdf5b 0xfffff8ffc7fffffd 0xffffff1ff8ffffff

def z22 : W := mkw 0x0e94048504e40180 0x41d28090a09c8030 0x021c00c700c001c0 0x40438018e0180038

def z23 : W := mkw 0x0ff6c7bd5fffc7a9 0x41fed8f7abfff8f5 0xffffc7ffffffc7ff 0xfffff8fffffff8ff

def z24 : W := mkw 0xfffbfff6ff80a520 0x9fff7ffedff014a4 0x37ffffffff000006 0x86ffffffffe00000

def z25 : W := mkw 0x010e100000705000 0x0021c200000e0a00 0xab1e380000f8f801 0x7563c700001f1f00

def z26 : W := mkw 0x66d1e0000686a000 0x2cda3c0000d0d400 0x04e1c00007070000 0x809c380000e0e000

def z27 : W := mkw 0xc6f1a6a430000000 0x18de34d486000000 0x04e1c70038000002 0x009c38e007000000

def z28 : W := mkw 0xd1fa923650000000 0x1a3f5246ca000000 0x01fc003f00000000 0x003f8007e0000000

def z29 : W := mkw 0x0e2007ad05890780 0x41c400f5a0b120f0 0x3e0007ff07c007c1 0xc7c000ffe0f800f8

def z30 : W := mkw 0x0106001940784288 0x0020c003280f0851 0xfb1e00ffc0f8c7fd 0x7f63c01ff81f18ff

def z31 : W := mkw 0x200441080ffff629 0x2400882101fffec5 0xc800000007fffe39 0xf900000000ffffc7

def z32 : W := mkw 0x0694000004e40000 0x00d28000009c8000 0x2ffc000007ff0001 0xe5ff800000ffe000

def z33 : W := mkw 0x669d300004e43000 0x2cd3a600009c8600 0x021c380000c03800 0x4043870000180700

def z34 : W := mkw 0x116adb7adb1bde7b 0x022d5b6f5b637bcf 0xfde3ff38ff3ffe3f 0xbfbc7fe71fe7ffc7

def z35 : W := mkw 0x110a1852c010585a 0x0221430a58020b0b 0xc0023800c000f83c 0x1800470018001f07

def z36 : W := mkw 0x614bf0000212f000 0x2c297e0000425e00 0x8003f8000000f800 0x10007f0000001f00

def z37 : W := mkw 0x2e0045800f80ad70 0x85c008b001f015ae 0xfe0007c007c0fff9 0xdfc000f800f81fff

def z38 : W := mkw 0xd7fbbef6f0000850 0x1aff77dede00010a 0xfffffffff8c0ffff 0x5fffffffff181fff

def z39 : W := mkw 0x260168408680a850 0x04c02d0810d0150a 0xfe03f8c0c7c0fffd 0xdfc07f1818f81fff

def z40 : W := mkw 0x2f036dd8ef98ef78 0x85e06dbb1df31def 0xff03fff8fff8ffff 0xffe07fff1fff1fff

def z41 : W := mkw 0xfffbbef6f4802950 0x9fff77dede90052a 0x37fffffff8c039c6 0x46ffffffff180738

def z42 : W := mkw 0x010e101840785208 0x0021c203080f0a41 0xfb1e3838c0f8fe3d 0x7f63c707181f1fc7

def z43 : W := mkw 0x0162823050000000 0x002c50460a000000 0x35e3c738f8000006 0x06bc78e71f000000

def z44 : W := mkw 0xd6993cc6a0000000 0x1ad32798d4000000 0x021c38c700000000 0x00438718e0000000

def z45 : W := mkw 0xde9d3cc7a4e40180 0x5bd3a798f49c8030 0x021c38c700c001c0 0x40438718e0180038

def z46 : W := mkw 0x0000084080000850 0x000001081000010a 0xfa0238c0c0c0fffd 0x5f40471818181fff

def z47 : W := mkw 0x6fdffdc0aff6fd70 0xadfbffb815fedfae 0xffffffc0ffffffff 0xfffffff81fffffff

def z48 : W := mkw 0x0763eff8fb1bc629 0x00ec7dff1f6378c5 0xffe3fff8ff3fc63f 0xbffc7fff1fe7f8c7

def z49 : W := mkw 0x57dfb85bc0785ada 0x0afbf70b780f0b5b 0xfffff8ffc0f8fffd 0x7fffff1ff81f1fff

def z50 : W := mkw 0x1008184280001852 0x020103085000030a 0x0000380000003800 0x0000070000000700

def z51 : W := mkw 0xd1fe923f5078528a 0x1a3fd247ea0f0a51 0x01fc003f00380000 0x203f8007e0070000

def z52 : W := mkw 0x4ffe97ad05ff5780 0x69ffd2f5a0bfeaf0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z53 : W := mkw 0x002043385b1bc629 0x000408670b6378c5 0xd8000738ff3fc63f 0xbb0000e71fe7f8c7

def z54 : W := mkw 0x67fff32807fff600 0x2cfffe6500fffec0 0xbfffff3807fffe01 0xf7ffffe700ffffc0

def z55 : W := mkw 0x0142c0105a12c029 0x002858020b425805 0xc003c000f800c03e 0x180078001f001807

def z56 : W := mkw 0x0804000104e40180 0x41008000209c8030 0x0000000000c001c0 0x4000000000180038

def z57 : W := mkw 0x0102001840184208 0x0020400308030841 0xf9020038c038c63d 0x3f204007180718c7

def z58 : W := mkw 0x0eb407a405e50500 0x41d680f480bca0a0 0x2ffc070007ff0001 0xe5ff80e000ffe000

def z59 : W := mkw 0x0020032019010421 0x0004006403202084 0x0000070038000002 0x000000e007000000

def z60 : W := mkw 0x2743e0000692e000 0x04e87c0000d25c00 0xafe3f80007fff801 0xf5fc7f0000ffff00

def z61 : W := mkw 0x2f63eff8ff9bef79 0x85ec7dff1ff37def 0xffe3fff8ffffffff 0xfffc7fff1fffffff

def z62 : W := mkw 0x000041000b038421 0x0000082001607084 0x0000000007070000 0x8000000000e0e000

def z63 : W := mkw 0x6ffff7ad07fff780 0x6dfffef5a0fffef0 0xbfffffff07ffffc1 0xf7ffffffe0fffff8

def z64 : W := mkw 0x000041080b1bc629 0x00000821016378c5 0xc8000000073fc639 0xb900000000e7f8c7

def z65 : W := mkw 0xd7fbfffefb1bc629 0x1aff7fffdf6378c5 0xffffffffff3fc63f 0xbfffffffffe7f8c7

def z66 : W := mkw 0x0eb007a405850500 0x41d600f480b0a0a0 0x04e0070007070000 0x809c00e000e0e000

def z67 : W := mkw 0x110a185bc0185ada 0x0221430b78030b5b 0xd00238ffc000fffc 0x1a00471ff8001fff

def z68 : W := mkw 0x0004000900785ada 0x00008001200f0b5b 0xfb1c00ff00f8fff9 0x7f63801fe01f1fff

def z69 : W := mkw 0x61ded00006f6f000 0x2c3bda0000dede00 0x89fc000007fff801 0xf13f800000ffff00

def z70 : W := mkw 0xd1fad33e5b1bc629 0x1a3f5a67cb6378c5 0xfdffc73fff3fc63f 0xbfbff8e7ffe7f8c7

def z71 : W := mkw 0x2004400006f6f000 0x2400880000dede00 0x8800000007fff801 0xf100000000ffff00

def z72 : W := mkw 0x90200ef6f0000000 0x120401dede000000 0x100007fff8000006 0x020000ffff000000

def z73 : W := mkw 0x0000010801090600 0x00000021002120c0 0x08000000073f0601 0xa100000000e7e0c0

def z74 : W := mkw 0xd7fbbefef0184208 0x1aff77dfde030841 0xfffffffff838c63f 0x3fffffffff0718c7

def z75 : W := mkw 0x280041000f80ad70 0x8500082001f015ae 0xfc03c700ffc0ffff 0xdf8078e01ff81fff

def z76 : W := mkw 0x10000852c000085a 0x0200010a5800010b 0x40000000c000003c 0x0800000018000007

def z77 : W := mkw 0x0162c3305b038421 0x002c58660b607084 0x35e3c738ff070006 0x86bc78e71fe0e000

def z78 : W := mkw 0x000041000b008420 0x0000082001601084 0xfc03c700ff00c63f 0x9f8078e01fe018c7

def z79 : W := mkw 0x2e012cc0a4802950 0x85c025981490052a 0x020038c000c039c0 0x4040071800180738

def z80 : W := mkw 0xd14bb852f0000000 0x1a29770a5e000000 0x331ff8fff8000006 0x0663ff1fff000000

def z81 : W := mkw 0x082007ad01090780 0x410400f5a02120f0 0x100007ff000007c0 0x020000ffe00000f8

def z82 : W := mkw 0xdffbbffff1090780 0x5bff77fffe2120f0 0x37fffffff80007c6 0x06ffffffff0000f8

def z83 : W := mkw 0x08200ff8f9090f79 0x810401ff1f2121ef 0x500007f8f80007fe 0x0a0000ff1f0000ff

def z84 : W := mkw 0x0142c0000212c000 0x0028580000425800 0xade3c000073fc001 0xb5bc780000e7f800

def z85 : W := mkw 0x414bb00000000000 0x0829760000000000 0x0003f80000000000 0x00007f0000000000

def z86 : W := mkw 0x082407ad05ed0780 0x410480f5a0bda0f0 0x180007ff07ff07c1 0xe30000ffe0ffe0f8

def z87 : W := mkw 0x6fdbfdc0af80ad70 0x8dfb7fb815f015ae 0xffffffc0ffc0ffff 0xdffffff81ff81fff

def z88 : W := mkw 0x000441090b7bdefb 0x00008821216f7bdf 0xc800000007fffff9 0xf900000000ffffff

def z89 : W := mkw 0xd1fbba76f0000000 0x1a3f774ede000000 0x01fff83ff8000006 0x003fff07ff000000

def z90 : W := mkw 0x270f700006f0f000 0x04e1ee0000de1e00 0xaf1ff80007f8f801 0xf5e3ff0000ff1f00

def z91 : W := mkw 0x100c1843806018d2 0x02018308700c031a 0x021c38c700c039c0 0x40438718e0180738

def z92 : W := mkw 0x2004000004e43000 0x24008000009c8600 0x0000000000c03800 0x4000000000180700

def z93 : W := mkw 0x0000400002008000 0x0000080000401000 0xac03c0000700c001 0x9580780000e01800

def z94 : W := mkw 0x110e185bc0785ada 0x0221c30b780f0b5b 0xc11e383fc038f83c 0x3823c707f8071f07

def z95 : W := mkw 0x260160000680a000 0x04c02c0000d01400 0xae03f80007c0f801 0xd5c07f0000f81f00

def z96 : W := mkw 0x2eb16fe4af80ad70 0x85d62dfc95f015ae 0xffffffffffc0ffff 0xdffffffffff81fff

def z97 : W := mkw 0x016ed3385b7bd629 0x002dda670b6f7ac5 0xffffff38fffffe3f 0xffffffe71fffffc7

def z98 : W := mkw 0x00040009006d0280 0x40008001200da050 0x00000000003f0000 0x200000000007e000

def z99 : W := mkw 0x2694400006f6f000 0x24d2880000dede00 0xaffc000007fff801 0xf5ff800000ffff00

def z100 : W := mkw 0x370f785bc6f8fada 0x06e1ef0b78df1f5b 0xff1ff8ffc7f8fffd 0xffe3ff1ff8ff1fff

def z101 : W := mkw 0x0e000dc085800d50 0x01c001b810b001aa 0xfe023fc0c7c0fffd 0xdfc047f818f81fff

def z102 : W := mkw 0x0690000000000000 0x00d2000000000000 0x27fc000000000000 0x04ff800000000000

def z103 : W := mkw 0x110a1852c0000000 0x0221430a58000000 0x331e38ffc0000004 0x0663c71ff8000000

def z104 : W := mkw 0x116a9a72d0000000 0x022d534e5a000000 0x37fffffff8000006 0x06ffffffff000000

def z105 : W := mkw 0x010e184080705850 0x0021c308100e0b0a 0xfb1e38c0c0f8fffd 0x7f63c718181f1fff

def z106 : W := mkw 0x2e012dc0ad802d70 0x85c025b815b005ae 0x52003fc0f8c03ffe 0x4a4007f81f1807ff

def z107 : W := mkw 0x0e000dc0ad800d70 0x81c001b815b001ae 0x7e0007c0ffc007ff 0xcfc000f81ff800ff

def z108 : W := mkw 0x280041000f80ad70 0x8500082001f015ae 0xc800000007c0fff9 0xd900000000f81fff

def z109 : W := mkw 0x0142c1000b12c420 0x0028582001625884 0xfde3c700ff3fc63f 0xbfbc78e01fe7f8c7

def z110 : W := mkw 0x0e90048404840100 0x41d2009080908020 0x0000000000000000 0x0000000000000000

def z111 : W := mkw 0x000041000b008420 0x0000082001601084 0xc80000000700c639 0x9900000000e018c7

def z112 : W := mkw 0x0eb447ad0fffc7a9 0x41d688f5a1fff8f5 0xfffc07ff07ffc7f9 0xffff80ffe0fff8ff

def z113 : W := mkw 0x3f0f7ddbeff8fffa 0x87e1efbb7dff1fff 0xff1ffffffff8ffff 0xffe3ffffffff1fff

def z114 : W := mkw 0x200040000686a000 0x2400080000d0d400 0x0000000007070000 0x8000000000e0e000

def z115 : W := mkw 0x26016cc0a680a000 0x04c02d9814d01400 0xbe03ffc0ffc0f807 0xd7c07ff81ff81f00

def z116 : W := mkw 0x000049408b008c70 0x000009281160118e 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z117 : W := mkw 0x01628238501b4209 0x002c50470a036841 0x01e00038003f0000 0x203c00070007e000

def z118 : W := mkw 0xe6f1e6a43686a000 0x3cde3cd486d0d400 0x04e1c7003f070002 0x809c38e007e0e000

def z119 : W := mkw 0xd7ffbef6f0705000 0x1afff7dede0e0a00 0xbffffffff8f8f807 0x77ffffffff1f1f00

def z120 : W := mkw 0xdffe97bf55ed0780 0x5bffd2f7eabda0f0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z121 : W := mkw 0x079e100004f45000 0x00f3c200009e8a00 0xaffe380007fff801 0xf5ffc70000ffff00

def z122 : W := mkw 0x66d5e00006e6a000 0x2cdabc0000dcd400 0x2ffdc00007ff0001 0xe5ffb80000ffe000

def z123 : W := mkw 0x6fffffedaffffff0 0xedfffffdb5fffffe 0xffffffffffffffff 0xffffffffffffffff

def z124 : W := mkw 0x110e185bc0785ada 0x0221c30b780f0b5b 0xc8023800c0f8fffd 0x79004700181f1fff

def z125 : W := mkw 0x06012cc0a0000000 0x00c0259814000000 0x020038c000000000 0x0040071800000000

def z126 : W := mkw 0x0122033841194608 0x00244067082328c1 0xfde20738c73fc63d 0xbfbc40e718e7f8c7

def z127 : W := mkw 0x67f3e3385f9fe629 0x2cfe7c670bf3fcc5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z128 : W := mkw 0x18200fffc1090fda 0x430401fff82121fb 0x500007ffc00007fc 0x0a0000fff80000ff

def z129 : W := mkw 0x2e056dc9afedaff0 0xc5c0adb935fdb5fe 0xfe03ffc0ffffffff 0xffc07ff81fffffff

def z130 : W := mkw 0x0060c3201b038421 0x000c186403607084 0x04e1c7003f070002 0x809c38e007e0e000

def z131 : W := mkw 0xd14bf852fa12c029 0x1a297f0a5f425805 0xc003f800f800c03e 0x18007f001f001807

def z132 : W := mkw 0x0004000900785ada 0x00008001200f0b5b 0xc800000000f8fff9 0x79000000001f1fff

def z133 : W := mkw 0x280441090fedaff0 0xc500882121fdb5fe 0xc800000007fffff9 0xf900000000ffffff

def z134 : W := mkw 0x616bf3385b1bf629 0x2c2d7e670b637ec5 0xfde3ff38ff3ffe3f 0xbfbc7fe71fe7ffc7

def z135 : W := mkw 0x06012cc0a0000850 0x00c025981400010a 0xfe03ffc0f8c0ffff 0x5fc07ff81f181fff

def z136 : W := mkw 0x2eb567ad07eda780 0x45d6acf5a0fdb4f0 0xbfffffff07ffffc1 0xf7ffffffe0fffff8

def z137 : W := mkw 0xc7f3a6b470000000 0x18fe74d68e000000 0x35e3c738f8000006 0x06bc78e71f000000

def z138 : W := mkw 0x010a100000000000 0x0021420000000000 0x231e380000000000 0x0463c70000000000

def z139 : W := mkw 0x2e61e7a03f83a521 0x85cc3cf407f074a4 0x04e1c7003f070002 0x809c38e007e0e000

def z140 : W := mkw 0x614ff0000272f000 0x2c29fe00004e5e00 0xab1ff80000f8f801 0x7563ff00001f1f00

def z141 : W := mkw 0x170b3cd2e0000000 0x02e1679a5c000000 0x371ffffff8000006 0x06e3ffffff000000

def z142 : W := mkw 0x0eb007a405850500 0x41d600f480b0a0a0 0x37fc07ff07070000 0x86ff80ffe0e0e000

def z143 : W := mkw 0x08000dc0a9000d70 0x810001b8152001ae 0x500007c0f80007fe 0x0a0000f81f0000ff

def z144 : W := mkw 0x67d3e0000696e000 0x2cfa7c0000d2dc00 0xade3c000073fc001 0xb5bc780000e7f800

def z145 : W := mkw 0x0094000000640000 0x00128000000c8000 0x01fc0000003f0000 0x203f80000007e000

def z146 : W := mkw 0x0000084080000850 0x000001081000010a 0x500000c0c00007fc 0x0a000018180000ff

def z147 : W := mkw 0x0020032801090600 0x00040065002120c0 0x3de00738073f0601 0xa7bc00e700e7e0c0

def z148 : W := mkw 0x11be1a7fc07d5ada 0x4237c34ff80fab5b 0xfbfe38ffc0fffffd 0x7f7fc71ff81fffff

def z149 : W := mkw 0x014ed0000272d000 0x0029da00004e5a00 0xaffff80007fff801 0xf5ffff0000ffff00

def z150 : W := mkw 0x0020033859090629 0x000400670b2120c5 0x50000738f800063e 0x0a0000e71f0000c7

def z151 : W := mkw 0x0142c1185b1bc629 0x002858230b6378c5 0xc803c000ff3fc63f 0xb90078001fe7f8c7

def z152 : W := mkw 0x000040000a008020 0x0000080001401004 0xc003c000f800c03e 0x180078001f001807

def z153 : W := mkw 0x110a185ac0185a5a 0x0221430b58030b4b 0xf9023838c038fe3d 0x3f20470718071fc7

def z154 : W := mkw 0x0000000000000850 0x000000000000010a 0xc800000000c0fff9 0x5900000000181fff

def z155 : W := mkw 0x0eb447ad0fed87a0 0x41d688f5a1fdb0f4 0xffffc7ffffffc7ff 0xfffff8fffffff8ff

def z156 : W := mkw 0xd14bb852f0000000 0x1a29770a5e000000 0x0003f800f8000006 0x00007f001f000000

def z157 : W := mkw 0x2e0165802f80ad70 0x85c02cb005f015ae 0xcc01c7003fc0fffb 0xd98038e007f81fff

def z158 : W := mkw 0x41de900000765000 0x283bd200000eca00 0x01fc0000003f0000 0x203f80000007e000

def z159 : W := mkw 0x280041080f9bef79 0x8500082101f37def 0xc800000007fffff9 0xf900000000ffffff

def z160 : W := mkw 0x116e9a7bd07b5adb 0x022dd34f7a0f6b5b 0xfbfe38ffc0fffffd 0x7f7fc71ff81fffff

def z161 : W := mkw 0x0004084980680ad0 0x00008109300d015a 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z162 : W := mkw 0x2eb56fedafedaff0 0xc5d6adfdb5fdb5fe 0xffffffffffffffff 0xffffffffffffffff

def z163 : W := mkw 0x260161000f80a420 0x04c02c2001f01484 0xfe03ff00ffc0fe3f 0xdfc07fe01ff81fc7

def z164 : W := mkw 0x669d700006f6f000 0x2cd3ae0000dede00 0x8a1c380007fff801 0xf143870000ffff00

def z165 : W := mkw 0x1fbe1fffc5ed0780 0x43f7c3fff8bda0f0 0x3ffe3fffc7ff07c5 0xe7ffc7fff8ffe0f8

def z166 : W := mkw 0x002043280b098620 0x00040865016130c4 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z167 : W := mkw 0x2695600006e4a000 0x04d2ac0000dc9400 0xaffff80007fff801 0xf5ffff0000ffff00

def z168 : W := mkw 0xfffffffff7fff780 0x7ffffffffefffef0 0xbfffffffffffffc7 0xf7fffffffffffff8

def z169 : W := mkw 0x0694000904ec0280 0x00d28001209d8050 0x3ffc00ff07ff07c1 0xe7ff801fe0ffe0f8

def z170 : W := mkw 0xd74bbcd2f0000000 0x1ae9779a5e000000 0x3603ffc0f8000006 0x06c07ff81f000000

def z171 : W := mkw 0x010241184b18c628 0x00204823096318c5 0xfd03c738ff38c63f 0xbfa078e71fe718c7

def z172 : W := mkw 0x110e101b4078528a 0x0221c203680f0a51 0x011c003f00380000 0x20238007e0070000

def z173 : W := mkw 0x769d384384e438d2 0x2ed3a708709c871a 0x021c38c700c039c0 0x40438718e0180738

def z174 : W := mkw 0x0162c238521bc209 0x002c58470a437841 0xade3c038073fc001 0xb5bc780700e7f800

def z175 : W := mkw 0x66f1e3201f87a421 0x2cde3c6403f0f484 0x04e1c7003f070002 0x809c38e007e0e000

def z176 : W := mkw 0x110e1853c07058da 0x0221c30a780e0b1b 0xc21e38c7c0c0f9fc 0x5843c718f8181f3f

def z177 : W := mkw 0x0060822010000000 0x000c104402000000 0x04e1c70038000002 0x009c38e007000000

def z178 : W := mkw 0x2e016cc0a680a950 0x85c02d9814d0152a 0xae03f8c007c0f9c1 0xd5c07f1800f81f38

def z179 : W := mkw 0x67dff840aef6f870 0xacfbff0815dedf0e 0xeffff800fffff83f 0xfdffff001fffff07

def z180 : W := mkw 0x0162cb78db1bce79 0x002c596f1b6379cf 0xffe3fff8ffffffff 0xfffc7fff1fffffff

def z181 : W := mkw 0x0024032901690680 0x00048065202d20d0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z182 : W := mkw 0x0040c00002028000 0x0008180000405000 0x04e1c00007070000 0x809c380000e0e000

def z183 : W := mkw 0xd14bb852f010585a 0x1a29770a5e020b0b 0xc003f800f800f83e 0x18007f001f001f07

def z184 : W := mkw 0x6fdff48506f6f180 0x6dfbfe90a0dede30 0xaffff8c707fff9c1 0xf5ffff18e0ffff38

def z185 : W := mkw 0xd7ffbefff0680280 0x1afff7dffe0d0050 0x3ffffffff8f807c7 0x67ffffffff1f00f8

def z186 : W := mkw 0xdfffbffff5fd5fda 0x5bfff7fffebfabfb 0xffffffffffffffff 0xffffffffffffffff

def z187 : W := mkw 0x96b00ef6f0000000 0x12d601dede000000 0x37fc07fff8000006 0x06ff80ffff000000

def z188 : W := mkw 0x110e185bc0785ada 0x0221c30b780f0b5b 0x511c00ffc03807fc 0x2a23801ff80700ff

def z189 : W := mkw 0x0162c3385b1bc629 0x002c58670b6378c5 0xc9e00038073fc639 0xb93c000700e7f8c7

def z190 : W := mkw 0xd1fa923e501b4209 0x1a3f5247ca036841 0x01fc003f003f0000 0x203f8007e007e000

def z191 : W := mkw 0x0800058029000520 0x810000b0052000a4 0x0000070038000002 0x000000e007000000

def z192 : W := mkw 0x2800000004802950 0x850000000090052a 0x0000000000c039c0 0x4000000000180738

def z193 : W := mkw 0x110e1853c06018d2 0x0221c30a780c031a 0x331e38ffc0c039c4 0x4663c71ff8180738

def z194 : W := mkw 0x000041080b1bc629 0x00000821016378c5 0xfc03c700ff3fc63f 0xbf8078e01fe7f8c7

def z195 : W := mkw 0x3f6ffffbfffbfffb 0x87edffff7fff7fff 0xffffffffffffffff 0xffffffffffffffff

def z196 : W := mkw 0x1e9c1cc784e419d2 0x43d38398f09c833a 0x021c38c700c039c0 0x40438718e0180738

def z197 : W := mkw 0xdfffbffff5ed0780 0x5bfff7fffebda0f0 0x3fffffffffff07c7 0xe7ffffffffffe0f8

def z198 : W := mkw 0xd16bfb7afb1bc629 0x1a2d7f6f5f6378c5 0xfde3ff38ff3fc63f 0xbfbc7fe71fe7f8c7

def z199 : W := mkw 0xeef1efe4bf80ad70 0x9dde3dfc97f015ae 0xfee3ffc0ffc0ffff 0xdfdc7ff81ff81fff

def z200 : W := mkw 0x67fff3385ffff629 0x2cfffe670bfffec5 0xffffff38fffffe3f 0xffffffe71fffffc7

def z201 : W := mkw 0x0000000800080200 0x0000000100010040 0x3900003800380601 0x27200007000700c0

def z202 : W := mkw 0x409c100000641000 0x28138200000c8200 0x001c000000000000 0x0003800000000000

def z203 : W := mkw 0x67fff23856fff209 0x2cfffe470adffe41 0xaffff83807fff801 0xf5ffff0700ffff00

def z204 : W := mkw 0x112e1b7bd9795efb 0x0225c36f7b2f2bdf 0xfb1e3ffff8f8ffff 0x7f63c7ffff1f1fff

def z205 : W := mkw 0x0f62c7b85f9bc729 0x01ec58f70bf378e5 0xffe3c7f8ffffc7ff 0xfffc78ff1ffff8ff

def z206 : W := mkw 0x47dfb00000765000 0x28fbf600000eca00 0x27fff800003f0000 0x24ffff000007e000

def z207 : W := mkw 0xf7fffef6f6f6f000 0x3effffdededede00 0xbffffffffffff807 0xf7ffffffffffff00

def z208 : W := mkw 0x116e9a7bd0785ada 0x022dd34f7a0f0b5b 0xfffffffff8f8ffff 0x7fffffffff1f1fff

def z209 : W := mkw 0xf7dff852f6f6f000 0x3efbff0a5edede00 0xaffff800fffff807 0xf5ffff001fffff00

def z210 : W := mkw 0xdebd3fefa5ed0780 0x5bd7a7fdf4bda0f0 0x3ffc3fff07ff07c1 0xe7ff87ffe0ffe0f8

def z211 : W := mkw 0x110a185bc0080ada 0x0221430b7801015b 0x731e38ffc00007fc 0x0e63c71ff80000ff

def z212 : W := mkw 0x2004400906fefada 0x2400880120dfdf5b 0xc800000007fffff9 0xf900000000ffffff

def z213 : W := mkw 0xf7fbfef6f686a000 0x3eff7fdeded0d400 0x37ffffffff070006 0x86ffffffffe0e000

def z214 : W := mkw 0x000040000a12c029 0x0000080001425805 0xc00000000000c038 0x1800000000001807

def z215 : W := mkw 0x0102000000104000 0x0020400000020800 0xa90200000038c001 0x3520400000071800

def z216 : W := mkw 0x6041e0000202a000 0x2c083c0000405400 0x0001c00000000000 0x0000380000000000

def z217 : W := mkw 0x00b0022400050000 0x401600448000a000 0x00e0000000070000 0x001c00000000e000

def z218 : W := mkw 0x06b12ee4a0000000 0x00d625dc94000000 0x37fffffff8000006 0x06ffffffff000000

def z219 : W := mkw 0x0804010905ed0780 0x4100802120bda0f0 0x3b1c00ff07ff07c1 0xe763801fe0ffe0f8

def z220 : W := mkw 0x47dbbcc0a0000000 0x08fb779814000000 0x37ffffc0f8000006 0x06fffff81f000000

def z221 : W := mkw 0x1ebc1fef85ed1fd2 0x43d783fdf0bda3fa 0x3ffc3fff07ff3fc1 0xe7ff87ffe0ffe7f8

def z222 : W := mkw 0x01628238501b4209 0x002c50470a036841 0xf9e20038c03fc63d 0x3f3c40071807f8c7

def z223 : W := mkw 0x114ad852da12d87b 0x02295b0a5b425b0f 0xc003f800f800f83e 0x18007f001f001f07

def z224 : W := mkw 0x67dff1000ff6f420 0x2cfbfe2001fede84 0xffffff00fffffe3f 0xffffffe01fffffc7

def z225 : W := mkw 0x2e0161000f80ad70 0x85c02c2001f015ae 0xee03f80007c0fff9 0xddc07f0000f81fff

def z226 : W := mkw 0x714ff85bc27afada 0x2e29ff0b784f5f5b 0xfb1ff8ffc0f8fffd 0x7f63ff1ff81f1fff

def z227 : W := mkw 0x002043280b1bc629 0x00040865016378c5 0xfde00738073fc639 0xbfbc00e700e7f8c7

def z228 : W := mkw 0x669d700006e4b000 0x2cd3ae0000dc9600 0xae1ff80007c0f801 0xd5c3ff0000f81f00

def z229 : W := mkw 0x07f286b450000000 0x00fe50d68a000000 0x37ffc7fff8000006 0x06fff8ffff000000

def z230 : W := mkw 0xd7ffbef7f06018d2 0x1afff7defe0c031a 0x37fffffff8c039c6 0x46ffffffff180738

def z231 : W := mkw 0x2e016dc8af9bef79 0x85c02db915f37def 0xfe03ffc0ffffffff 0xffc07ff81fffffff

def z232 : W := mkw 0x0106001940785ada 0x0020c003280f0b5b 0xf9020038c0f8fffd 0x7f204007181f1fff

def z233 : W := mkw 0x0804010905ed0780 0x4100802120bda0f0 0x0800000007ff07c1 0xe100000000ffe0f8

def z234 : W := mkw 0x110e101b40785ada 0x0221c203680f0b5b 0xc91c003f00f8fff9 0x79238007e01f1fff

def z235 : W := mkw 0x10200b7bd9090efb 0x0204016f7b2121df 0x500007fff80007fe 0x0a0000ffff0000ff

def z236 : W := mkw 0x0eb406ad04ed0380 0x41d680d5a09da070 0x03fc00ff00ff01c0 0x607f801fe01fe038

def z237 : W := mkw 0x07f2c7bc5b1bc629 0x00fe58f78b6378c5 0xffffc7ffff3fc63f 0xbffff8ffffe7f8c7

def z238 : W := mkw 0x0094000500640080 0x40128000a00c8010 0x001c000700000000 0x00038000e0000000

def z239 : W := mkw 0x110a10124010500a 0x0221420248020a01 0x0000000000000000 0x0000000000000000

def z240 : W := mkw 0xc6f1a6a430000000 0x18de34d486000000 0x37fdc7ff38000002 0x06ffb8ffe7000000

def z241 : W := mkw 0x200040000a00a870 0x840008000140150e 0xc00000000000f838 0x1800000000001f07

def z242 : W := mkw 0x06012cc0a0000000 0x00c0259814000000 0x3603ffc0f8000006 0x06c07ff81f000000

def z243 : W := mkw 0x2eb167a42f85a520 0xc5d62cf485f0b4a4 0x04e1c7003f070002 0x809c38e007e0e000

def z244 : W := mkw 0x714bf852c212f85a 0x2e297f0a58425f0b 0xc003f800c000f83c 0x18007f0018001f07

def z245 : W := mkw 0x0004000000765000 0x20008000000eca00 0x00000000003f0000 0x200000000007e000

def z246 : W := mkw 0x66ddf00006e6b000 0x2cdbbe0000dcd600 0x06fdf80007c73800 0xc0dfbf0000f8e700

def z247 : W := mkw 0x100c184b80785ada 0x02018309700f0b5b 0xca1c38c700f8fff9 0x79438718e01f1fff

def z248 : W := mkw 0x00b4032d016d0680 0x40168065a02da0d0 0x3dfc073f073f0601 0xa7bf80e7e0e7e0c0

def z249 : W := mkw 0x614bf840aa12f870 0xac297f0815425f0e 0xc003f800f800f83e 0x18007f001f001f07

def z250 : W := mkw 0x47dbb00000000000 0x08fb760000000000 0x27fff80000000000 0x04ffff0000000000

def z251 : W := mkw 0x000400090078528a 0x00008001200f0a51 0x0000000000380000 0x2000000000070000

def z252 : W := mkw 0x3e016ddbef88affa 0x87c02dbb7df115ff 0xfe03ffffffc0ffff 0xdfc07ffffff81fff

def z253 : W := mkw 0x2143e850fa12e879 0x84287d0a1f425d0f 0xc003f800f800f83e 0x18007f001f001f07

def z254 : W := mkw 0x00b4022d006d0280 0x40168045a00da050 0x01fc003f003f0000 0x203f8007e007e000

def z255 : W := mkw 0x20016840aa00a870 0x84002d081540150e 0xc003f800f800f83e 0x18007f001f001f07

def z256 : W := mkw 0x100c184b80681ad2 0x02018309700d035a 0x3b1c38ff00f83fc1 0x6763871fe01f07f8

def z257 : W := mkw 0x2601200004802000 0x04c0240000900400 0x0200380000c03800 0x4040070000180700

def z258 : W := mkw 0x0142c0185a1ac229 0x002858030b435845 0xf903c038f838c63f 0x3f2078071f0718c7

def z259 : W := mkw 0x6fdffcc0a6f6f950 0xadfbff9814dedf2a 0xaffff8c007fff9c1 0xf5ffff1800ffff38

def z260 : W := mkw 0x17ba1ef6c0000000 0x02f743ded8000000 0x37fe3fffc0000004 0x06ffc7fff8000000

def z261 : W := mkw 0x0e012dc0a5800500 0x01c025b814b000a0 0x3e03ffc0ffc007c7 0xc7c07ff81ff800f8

def z262 : W := mkw 0x390e595bcff8fffa 0x8721cb2b79ff1fff 0xfb1e38ffc7f8fffd 0xff63c71ff8ff1fff

def z263 : W := mkw 0x67dbf0000696f000 0x2cfb7e0000d2de00 0x84e3f8000707f800 0x909c7f0000e0ff00

def z264 : W := mkw 0x080441090fffc7a9 0x4100882121fff8f5 0xc800000007ffc7f9 0xf900000000fff8ff

def z265 : W := mkw 0x2f63eff0ff80ad70 0x85ec7dfe1ff015ae 0xffe3fff8ffc0ffff 0xdffc7fff1ff81fff

def z266 : W := mkw 0x0000010001000400 0x0000002000200080 0x3c00070007000601 0x878000e000e000c0

def z267 : W := mkw 0x2e0165802f80a520 0x85c02cb005f014a4 0xae03ff003fc0f803 0xd5c07fe007f81f00

def z268 : W := mkw 0x112e1b7bc1795eda 0x0225c36f782f2bdb 0xfffe3fffc7fffffd 0xffffc7fff8ffffff

def z269 : W := mkw 0x1004085bc0680ada 0x0200810b780d015b 0x7b1c00ffc0f807fd 0x6f63801ff81f00ff

def z270 : W := mkw 0x6e9d3cc0a4e43950 0xadd3a798149c872a 0x021c38c000c039c0 0x4043871800180738

def z271 : W := mkw 0x0162833851090600 0x002c50670a2120c0 0x3de3c738ff3f0607 0xa7bc78e71fe7e0c0

def z272 : W := mkw 0x0020032801090600 0x00040065002120c0 0x1000073800000600 0x020000e7000000c0

def z273 : W := mkw 0x0e94048d04ec0380 0x41d28091a09d8070 0x3b1c00ff00f807c1 0x6763801fe01f00f8

def z274 : W := mkw 0x6ef5e7ad07efa780 0x6ddebcf5a0fdf4f0 0x3ffdc7ff07ff07c1 0xe7ffb8ffe0ffe0f8

def z275 : W := mkw 0x2163eb78fb1bee79 0x842c7d6f1f637dcf 0xfde3ff38ff3ffe3f 0xbfbc7fe71fe7ffc7

def z276 : W := mkw 0x0000001840080208 0x0000000308010041 0x50000038c000063c 0x0a000007180000c7

def z277 : W := mkw 0x3f0b7dd2ef80ad70 0x87e16fba5df015ae 0xff1fffffffc0ffff 0xdfe3fffffff81fff

def z278 : W := mkw 0xc7f3e7bc7b1bc629 0x18fe7cf78f6378c5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z279 : W := mkw 0x170f3cdbe0785ada 0x02e1e79b7c0f0b5b 0xff1ffffff8f8ffff 0x7fe3ffffff1f1fff

def z280 : W := mkw 0x51de901b407e528a 0x2a3bd203680fca51 0x01fc003f003f0000 0x203f8007e007e000

def z281 : W := mkw 0x6ffff7bd5ffff7a9 0x6dfffef7abfffef5 0xffffffffffffffff 0xffffffffffffffff

def z282 : W := mkw 0x67dff0105ef6f029 0x2cfbfe020bdede05 0xeffff800fffff83f 0xfdffff001fffff07

def z283 : W := mkw 0x67dff00006f6f000 0x2cfbfe0000dede00 0x821ff80000c0f800 0x5043ff0000181f00

def z284 : W := mkw 0x0142800000124000 0x0028500000024800 0x01e00000003f0000 0x203c00000007e000

def z285 : W := mkw 0x2605600006f6f000 0x24c0ac0000dede00 0xae03f80007fff801 0xf5c07f0000ffff00

def z286 : W := mkw 0x00000840a8000870 0x800001081500010e 0x40000000f800003e 0x080000001f000007

def z287 : W := mkw 0x6ef1e7a40787a500 0x6dde3cf480f0f4a0 0x04e1c70007070000 0x809c38e000e0e000

def z288 : W := mkw 0x110e185bc078528a 0x0221c30b780f0a51 0x331e38ffc0380004 0x2663c71ff8070000

def z289 : W := mkw 0x0102001040104008 0x0020400208020801 0xc0020000c000c03c 0x1800400018001807

def z290 : W := mkw 0x100c100300601082 0x02018200600c0210 0x001c000700000000 0x00038000e0000000

def z291 : W := mkw 0x0142c1080b1bc629 0x00285821016378c5 0xede3c000073fc639 0xbdbc780000e7f8c7

def z292 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z293 : W := mkw 0xf14bf852f212f000 0x3e297f0a5e425e00 0x8003f800f800f806 0x10007f001f001f00

def z294 : W := mkw 0x0e00058005800500 0x01c000b000b000a0 0x3e0007c007c007c1 0xc7c000f800f800f8

def z295 : W := mkw 0x0eb407ad05ed0780 0x41d680f5a0bda0f0 0x0ce0070007ff07c1 0xe19c00e000ffe0f8

def z296 : W := mkw 0x0162c3305b008420 0x002c58660b601084 0xfde3c738ff00c63f 0x9fbc78e71fe018c7

def z297 : W := mkw 0x0000000000000000 0x0000000000000000 0x3403c700f8000006 0x068078e01f000000

def z298 : W := mkw 0x06b007ac01090600 0x00d600f5802120c0 0x3ffc07ff073f0601 0xa7ff80ffe0e7e0c0

def z299 : W := mkw 0x6fdff58007f6f500 0x2dfbfeb000fedea0 0xbfffffc007ffffc1 0xf7fffff800fffff8

def z300 : W := mkw 0x00012840a0000000 0x0000250814000000 0x0003f800f8000006 0x00007f001f000000

def z301 : W := mkw 0x2eb52feda5ed2fd0 0xc5d6a5fdb4bda5fa 0x3ffc3fff07ff3fc1 0xe7ff87ffe0ffe7f8

def z302 : W := mkw 0xfffffff6fff6fd70 0xbffffffedffedfae 0xffffffffffffffff 0xffffffffffffffff

def z303 : W := mkw 0xd7fffffffb7bdefb 0x1affffffff6f7bdf 0xffffffffffffffff 0xffffffffffffffff

def z304 : W := mkw 0x10000843800008d2 0x020001087000011a 0x000000c7000001c0 0x00000018e0000038

def z305 : W := mkw 0x2f63e7b87f9be729 0x85ec7cf70ff37ce5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z306 : W := mkw 0xf7fffffefffff629 0x3effffffdffffec5 0xfffffffffffffe3f 0xffffffffffffffc7

def z307 : W := mkw 0x6ffff7a407f7f500 0x6dfffef480fefea0 0xafffff0007fff801 0xf5ffffe000ffff00

def z308 : W := mkw 0xd7fbbef6f010585a 0x1aff77dede020b0b 0xf7fffffff800f83e 0x1effffffff001f07

def z309 : W := mkw 0x000000000010585a 0x0000000000020b0b 0xc00000000000f838 0x1800000000001f07

def z310 : W := mkw 0x98200ffff1090780 0x530401fffe2120f0 0x100007fff80007c6 0x020000ffff0000f8

def z311 : W := mkw 0x0000010009000420 0x0000002001200084 0x50000700f800063e 0x0a0000e01f0000c7

def z312 : W := mkw 0x2e016dc0af80ad70 0x85c02db815f015ae 0xc403ff00ff00f83e 0x98807fe01fe01f07

def z313 : W := mkw 0x114ed85bda7adafb 0x0229db0b7b4f5b5f 0xfb1ff8fff8f8ffff 0x7f63ff1fff1f1fff

def z314 : W := mkw 0x90000cc6a0000000 0x12000198d4000000 0x000000c700000000 0x00000018e0000000

def z315 : W := mkw 0x2e012cc0a4802950 0x85c025981490052a 0x3603ffc0f8c039c6 0x46c07ff81f180738

def z316 : W := mkw 0x0060c3201b038421 0x000c186403607084 0xfce3c700ff07c63f 0x9f9c78e01fe0f8c7

def z317 : W := mkw 0xd69d3cc7a06018d2 0x1ad3a798f40c031a 0x021c38c700c039c0 0x40438718e0180738

def z318 : W := mkw 0xd7fbfff6fb008420 0x1aff7ffedf601084 0xffffffffff00c63f 0x9fffffffffe018c7

def z319 : W := mkw 0x6fdff10907fff780 0x6dfbfe2120fffef0 0xaffff80007ffffc1 0xf5ffff0000fffff8

def z320 : W := mkw 0x0142c1105b12c429 0x002858220b625885 0xfc03c700ff00c63f 0x9f8078e01fe018c7

def z321 : W := mkw 0x6f4bfdc0af92fd70 0xade97fb815f25fae 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z322 : W := mkw 0x06b406ad00680280 0x00d680d5a00d0050 0x3ffc07ff00f807c1 0x67ff80ffe01f00f8

def z323 : W := mkw 0x0004084980785ada 0x00008109300f0b5b 0xfa0238c0c0f8fffd 0x7f404718181f1fff

def z324 : W := mkw 0x0000000000000000 0x0000000000000000 0x2de00000073f0001 0xa5bc000000e7e000

def z325 : W := mkw 0x41ded0000276d000 0x283bda00004eda00 0xadffc000073fc001 0xb5bff80000e7f800

def z326 : W := mkw 0x0eb407ad05ed0780 0x41d680f5a0bda0f0 0x121c07ff00c007c0 0x424380ffe01800f8

def z327 : W := mkw 0x614bf0000212f000 0x2c297e0000425e00 0xade3f800073ff801 0xb5bc7f0000e7ff00

def z328 : W := mkw 0x0962c7bd5b1bc7a9 0x412c58f7ab6378f5 0xfde3c7ffff3fc7ff 0xbfbc78ffffe7f8ff

def z329 : W := mkw 0x002006a400000000 0x000400d480000000 0x100007ff00000000 0x020000ffe0000000

def z330 : W := mkw 0x0804010905fd5fda 0x4100802120bfabfb 0xc800000007fffff9 0xf900000000ffffff

def z331 : W := mkw 0x08200feda9090ff0 0xc10401fdb52121fe 0x500007fff80007fe 0x0a0000ffff0000ff

def z332 : W := mkw 0x01628338511b4609 0x002c50670a2368c1 0x3de00738073f0601 0xa7bc00e700e7e0c0

def z333 : W := mkw 0x0162c3385b1bc629 0x002c58670b6378c5 0xd003c738f800c63e 0x1a0078e71f0018c7

def z334 : W := mkw 0x179e185bc4fc5ada 0x02f3c30b789f8b5b 0xfffe38ffc7fffffd 0xffffc71ff8ffffff

def z335 : W := mkw 0x0020022800090200 0x0004004500012040 0x01e00038003f0000 0x203c00070007e000

def z336 : W := mkw 0x0020022000000000 0x0004004400000000 0x35e0073800000000 0x06bc00e700000000

def z337 : W := mkw 0xf7fbfef6f680a000 0x1eff7fdeded01400 0xbfffffffffc0f807 0xd7fffffffff81f00

def z338 : W := mkw 0x110e101b4078528a 0x0221c203680f0a51 0xab1e383f00f8f801 0x7563c707e01f1f00

def z339 : W := mkw 0x4fffb7ad05ed0780 0x49fff6f5a0bda0f0 0x3fffffff07ff07c1 0xe7ffffffe0ffe0f8

def z340 : W := mkw 0x07d6c00006f6c000 0x00fad80000ded800 0xafffc00007ffc001 0xf5fff80000fff800

def z341 : W := mkw 0x210e500006f6f000 0x2421ca0000dede00 0xab1e380007fff801 0xf563c70000ffff00

def z342 : W := mkw 0x0102001840184208 0x0020400308030841 0x0100003800380000 0x2020000700070000

def z343 : W := mkw 0xd7fbbefef01b4209 0x1aff77dfde036841 0x37fffffff83f0006 0x26ffffffff07e000

def z344 : W := mkw 0x0eb407bd5ded07a9 0x41d680f7abbda0f5 0x7ffc07ffffff07ff 0xefff80ffffffe0ff

def z345 : W := mkw 0xfe993cc6a4802950 0x9fd32798d490052a 0x021c38c700c039c0 0x40438718e0180738

def z346 : W := mkw 0x01f6c33d5b7fc6a9 0x403ed867ab6ff8d5 0xfdffc73fff3fc63f 0xbfbff8e7ffe7f8c7

def z347 : W := mkw 0xd16bbef6f0000000 0x1a2d77dede000000 0x1003fffff8000006 0x02007fffff000000

def z348 : W := mkw 0x0004000100600080 0x00008000200c0010 0x021c00c700c001c0 0x40438018e0180038

def z349 : W := mkw 0x000c100000601000 0x00018200000c0200 0x021c380000c03800 0x4043870000180700

def z350 : W := mkw 0xd7fbbef6f0000000 0x1aff77dede000000 0x04e3ff00f8000006 0x009c7fe01f000000

def z351 : W := mkw 0x17be1effc0785ada 0x02f7c3dff80f0b5b 0xfffe3fffc0f8fffd 0x7fffc7fff81f1fff

def z352 : W := mkw 0xd7fbb6b670000000 0x1aff76d6ce000000 0x05fdc73f38000002 0x00bfb8e7e7000000

def z353 : W := mkw 0x0040c0001a028021 0x0008180003405004 0x0001c00038000002 0x0000380007000000

def z354 : W := mkw 0x7fffffffc7ffffda 0x6ffffffff8fffffb 0xffffffffc7fffffd 0xfffffffff8ffffff

def z355 : W := mkw 0x0e00058005800500 0x01c000b000b000a0 0x0400070007000000 0x808000e000e00000

def z356 : W := mkw 0x2e0165802f80a520 0x85c02cb005f014a4 0x3e01c7c03fc007c3 0xc7c038f807f800f8

def z357 : W := mkw 0x0eb007ad058d0780 0x41d600f5a0b1a0f0 0x14e007ff070707c0 0x829c00ffe0e0e0f8

def z358 : W := mkw 0x2e056dc9aff8fffa 0x85c0adb935ff1fff 0xfe03ffc0fff8ffff 0xffc07ff81fff1fff

def z359 : W := mkw 0x00000008001b4209 0x0000000100036841 0x00000000003f0000 0x200000000007e000

def z360 : W := mkw 0x90000852f0000000 0x1200010a5e000000 0x00000000f8000006 0x000000001f000000

def z361 : W := mkw 0x116ed33b5b7bd6ab 0x022dda676b6f7ad5 0xfdffc73fff3fc63f 0xbfbff8e7ffe7f8c7

def z362 : W := mkw 0x0e012dc0a9000d70 0x81c025b8152001ae 0x7603ffc0f80007fe 0x0ec07ff81f0000ff

def z363 : W := mkw 0xd0093842a0000000 0x1a01270854000000 0x0000380000000000 0x0000070000000000

def z364 : W := mkw 0x0020023050000000 0x000400460a000000 0x10000738f8000006 0x020000e71f000000

def z365 : W := mkw 0x0060c3281b0b8621 0x000c1865036170c4 0x3de1c7383f3f0603 0xa7bc38e707e7e0c0

def z366 : W := mkw 0x110a1852c0000000 0x0221430a58000000 0x00023800c0000004 0x0000470018000000

def z367 : W := mkw 0x0166c3395b7bdefb 0x002cd8672b6f7bdf 0xfde3c738ffffffff 0xffbc78e71fffffff

def z368 : W := mkw 0x0166c3395b7bc6a9 0x002cd8672b6f78d5 0xffffc7ffffffc7ff 0xfffff8fffffff8ff

def z369 : W := mkw 0x082407ad01690780 0x410480f5a02d20f0 0x3b1c07ff00f807c1 0x676380ffe01f00f8

def z370 : W := mkw 0x2e012dc0a5802d50 0x85c025b814b005aa 0x3e003fc007c03fc1 0xc7c007f800f807f8

def z371 : W := mkw 0xd7fbbefff0080ada 0x1aff77dffe01015b 0x77fffffff80007fe 0x0effffffff0000ff

def z372 : W := mkw 0x002043385b098629 0x000408670b6130c5 0xfc03c738ff00c63f 0x9f8078e71fe018c7

def z373 : W := mkw 0x77dff01b46fef28a 0x2efbfe0368dfde51 0xaffff83f07fff801 0xf5ffff07e0ffff00

def z374 : W := mkw 0x2e0165800780a500 0x05c02cb000f014a0 0xbe03ffc007c0ffc1 0xd7c07ff800f81ff8

def z375 : W := mkw 0x110a1852c010585a 0x0221430a58020b0b 0xf31e38ffc000f83c 0x1e63c71ff8001f07

def z376 : W := mkw 0x0162c3201b13c421 0x002c586403627884 0xade3c7003f3fc003 0xb5bc78e007e7f800

def z377 : W := mkw 0x1102085bc0184ada 0x0220410b7803095b 0xf90200ffc038c7fd 0x3f20401ff80718ff

def z378 : W := mkw 0x110e595bcb7bdefb 0x0221cb2b796f7bdf 0xfb1e38ffc7fffffd 0xff63c71ff8ffffff

def z379 : W := mkw 0x0142c0105a12c029 0x002858020b425805 0xede3c000ff3fc03f 0xbdbc78001fe7f807

def z380 : W := mkw 0x0601248020000000 0x00c0249004000000 0x0401c70038000002 0x008038e007000000

def z381 : W := mkw 0x114ed85bc27adada 0x0229db0b784f5b5b 0xfffff8ffc7fffffd 0xffffff1ff8ffffff

def z382 : W := mkw 0x2804410907fff780 0x6500882120fffef0 0x8800000007ffffc1 0xf100000000fffff8

def z383 : W := mkw 0x2e956dc0afe4ad70 0x85d2adb815fc95ae 0xffffffc0ffffffff 0xfffffff81fffffff

def z384 : W := mkw 0x280041000f80a520 0x8500082001f014a4 0x0000000007000000 0x8000000000e00000

def z385 : W := mkw 0x2f0f7dc0aff0fd70 0x85e1efb815fe1fae 0xff1fffc0fff8ffff 0xffe3fff81fff1fff

def z386 : W := mkw 0x41da900000000000 0x083b520000000000 0x01fc000000000000 0x003f800000000000

def z387 : W := mkw 0xd7dbbcd6f0000000 0x1afb779ade000000 0x021ff8c7f8000006 0x0043ff18ff000000

def z388 : W := mkw 0x0000000800184208 0x0000000100030841 0xc80000000038c639 0x39000000000718c7

def z389 : W := mkw 0x0ff6c7ad07ffc780 0x41fed8f5a0fff8f0 0xbfffc7ff07ffc7c1 0xf7fff8ffe0fff8f8

def z390 : W := mkw 0x0162c2385a1bc229 0x002c58470b437845 0xc1e3c038f83fc03e 0x383c78071f07f807

def z391 : W := mkw 0x0600000004800000 0x00c0000000900000 0x2e00000007c00001 0xc5c0000000f80000

def z392 : W := mkw 0x0162c2305a12c029 0x002c58460b425805 0xf5e3c738f800c03e 0x1ebc78e71f001807

def z393 : W := mkw 0x10000852c0000000 0x0200010a58000000 0x100000ffc0000004 0x0200001ff8000000

def z394 : W := mkw 0x66d5e00006f6f000 0x2cdabc0000dede00 0x8ce1c00007fff801 0xf19c380000ffff00

def z395 : W := mkw 0x18000ddbe9080ffa 0x830001bb7d2101ff 0x500007fff80007fe 0x0a0000ffff0000ff

def z396 : W := mkw 0x0800058001000500 0x010000b0002000a0 0x100007c0000007c0 0x020000f8000000f8

def z397 : W := mkw 0x110a1852c010585a 0x0221430a58020b0b 0xfa0238c0c0c0fffd 0x5f40471818181fff

def z398 : W := mkw 0x082007ad01090780 0x410400f5a02120f0 0x3de007ff073f07c1 0xa7bc00ffe0e7e0f8

def z399 : W := mkw 0x28016dc0ab00ad70 0x85002db8156015ae 0xd003ffc0f800fffe 0x1a007ff81f001fff

def z400 : W := mkw 0x0020032001010400 0x0004006400202080 0x04e0070007070000 0x809c00e000e0e000

def z401 : W := mkw 0x47fbb6a400000000 0x08ff76d480000000 0x37ffffff00000000 0x06ffffffe0000000

def z402 : W := mkw 0xf7ffbef6f4e43000 0x3efff7dede9c8600 0x37fffffff8c03806 0x46ffffffff180700

def z403 : W := mkw 0x2e016dc0af80ad70 0x85c02db815f015ae 0x5401c7c0ff0007fe 0x8a8038f81fe000ff

def z404 : W := mkw 0x47dbf0000212c000 0x08fb7e0000425800 0xaffff800073fc001 0xb5ffff0000e7f800

def z405 : W := mkw 0x110e101b4078528a 0x0221c203680f0a51 0x3b1c00ff00f807c1 0x6763801fe01f00f8

def z406 : W := mkw 0x110e1852c070585a 0x0221c30a580e0b0b 0xeb1e3800c0f8f83d 0x7d63c700181f1f07

def z407 : W := mkw 0x01020858c0184a58 0x0020410b1803094b 0xfb0238f8c0f8fffd 0x7f60471f181f1fff

def z408 : W := mkw 0x67dbf0000680a000 0x0cfb7e0000d01400 0xaffff80007c0f801 0xd5ffff0000f81f00

def z409 : W := mkw 0x0e94010905ed0780 0x41d2802120bda0f0 0x2ffc000007ff07c1 0xe5ff800000ffe0f8

def z410 : W := mkw 0x2e61efe0bf83ad71 0x85cc3dfc17f075ae 0xfee3ffc0ffc7ffff 0xdfdc7ff81ff8ffff

def z411 : W := mkw 0x57dbb852c0000000 0x0afb770a58000000 0x37fff8ffc0000004 0x06ffff1ff8000000

def z412 : W := mkw 0x90200ffef9090629 0x120401ffdf2120c5 0x500007fff800063e 0x0a0000ffff0000c7

def z413 : W := mkw 0x0004000000705000 0x00008000000e0a00 0x8800000000f8f801 0x71000000001f1f00

def z414 : W := mkw 0xd1fe923650765000 0x3a3fd246ca0eca00 0x01fc003f003f0000 0x203f8007e007e000

def z415 : W := mkw 0x47fbb23050000000 0x08ff76460a000000 0x37ffff38f8000006 0x06ffffe71f000000

def z416 : W := mkw 0x47de900004f65000 0x28fbd200009eca00 0x2ffc000007ff0001 0xe5ff800000ffe000

def z417 : W := mkw 0x2962c3385f9bef79 0x852c58670bf37def 0xfde3c738ffffffff 0xffbc78e71fffffff

def z418 : W := mkw 0x01f6823d507f4289 0x403ed047aa0fe851 0x01fc003f003f0000 0x203f8007e007e000

def z419 : W := mkw 0x2e012cc0a4802950 0x85c025981490052a 0xfa0238c0c0c0fffd 0x5f40471818181fff

def z420 : W := mkw 0x0e94048504e40180 0x41d28090a09c8030 0x2ffc00c707ff01c1 0xe5ff8018e0ffe038

def z421 : W := mkw 0x0600048000000000 0x00c0009000000000 0x360007c000000000 0x06c000f800000000

def z422 : W := mkw 0x0eb407ad05fd5fda 0x41d680f5a0bfabfb 0xfffc07ff07fffff9 0xffff80ffe0ffffff

def z423 : W := mkw 0x110e595bcb78defa 0x0221cb2b796f1bdf 0xff1ffffffff8ffff 0xffe3ffffffff1fff

def z424 : W := mkw 0x67dff1080ffff629 0x2cfbfe2101fffec5 0xeffff80007fffe39 0xfdffff0000ffffc7

def z425 : W := mkw 0x0142801050000000 0x002850020a000000 0x0003c000f8000006 0x000078001f000000

def z426 : W := mkw 0x20016940ab00ac70 0x84002d281560158e 0xfc03ff00ff00fe3f 0x9f807fe01fe01fc7

def z427 : W := mkw 0xd098100600000000 0x1a130200c0000000 0x001c000700000000 0x00038000e0000000

def z428 : W := mkw 0x010e100900785280 0x0021c201200f0a50 0xbb1e38ff00f8ffc1 0x7763c71fe01f1ff8

def z429 : W := mkw 0x41de900000765000 0x283bd200000eca00 0xabfe380000fff801 0x757fc700001fff00

def z430 : W := mkw 0x000041000b008420 0x0000082001601084 0x0401c7003f000002 0x808038e007e00000

def z431 : W := mkw 0xdffbbff6f5800500 0x1bff77fedeb000a0 0x3fffffffffc007c7 0xc7fffffffff800f8

def z432 : W := mkw 0x0e94058005e40500 0x01d280b000bc80a0 0x3ffc07c007ff07c1 0xe7ff80f800ffe0f8

def z433 : W := mkw 0x010e100900785ada 0x0021c201200f0b5b 0xeb1e380000f8fff9 0x7d63c700001f1fff

def z434 : W := mkw 0xd6993cc6a0000000 0x1ad32798d4000000 0x361fffc7f8000006 0x06c3fff8ff000000

def z435 : W := mkw 0xdffbbff6f5850500 0x5bff77fedeb0a0a0 0x37ffffffff070006 0x86ffffffffe0e000

def z436 : W := mkw 0x0eb007a405800500 0x01d600f480b000a0 0x3ffc07ff07c007c1 0xc7ff80ffe0f800f8

def z437 : W := mkw 0xd1fa923650000000 0x1a3f5246ca000000 0x35ffc73ff8000006 0x06bff8e7ff000000

def z438 : W := mkw 0x67dff00906fef280 0x2cfbfe0120dfde50 0xbffff8ff07ffffc1 0xf7ffff1fe0fffff8

def z439 : W := mkw 0x0060c3385b0b8629 0x000c18670b6170c5 0x54e1c738ff07063e 0x8a9c38e71fe0e0c7

def z440 : W := mkw 0xf7dffcc6a6f6f000 0x3efbff98d4dede00 0xaffff8c707fff801 0xf5ffff18e0ffff00

def z441 : W := mkw 0xf14bf852fa00a870 0x9e297f0a5f40150e 0xc003f800f800f83e 0x18007f001f001f07

def z442 : W := mkw 0xff4bfdd2ff80ad70 0x9fe97fba5ff015ae 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z443 : W := mkw 0xc691248420000000 0x18d2249084000000 0x0000000000000000 0x0000000000000000

def z444 : W := mkw 0x100c1843806018d2 0x02018308700c031a 0xfa1e38c7c0c0fffd 0x5f43c718f8181fff

def z445 : W := mkw 0x0000000000000000 0x0000000000000000 0x331c00ff00000000 0x0663801fe0000000

def z446 : W := mkw 0x2eb16fe4af85ad70 0xc5d62dfc95f0b5ae 0xfee3ffc0ffc7ffff 0xdfdc7ff81ff8ffff

def z447 : W := mkw 0x802006a430000000 0x100400d486000000 0x0000070038000002 0x000000e007000000

def z448 : W := mkw 0x0eb007ad01090780 0x41d600f5a02120f0 0x37fc07ff000007c0 0x06ff80ffe00000f8

def z449 : W := mkw 0xd1fe923f506d0280 0x5a3fd247ea0da050 0x01fc003f003f0000 0x203f8007e007e000

def z450 : W := mkw 0x0690048400000000 0x00d2009080000000 0x021c00c700000000 0x00438018e0000000

def z451 : W := mkw 0x2e216ff8ff89af79 0x85c42dff1ff135ef 0xfe03fff8ffc0ffff 0xdfc07fff1ff81fff

def z452 : W := mkw 0x4699300000000000 0x08d3260000000000 0x021c380000000000 0x0043870000000000

def z453 : W := mkw 0x0162c3305b13c429 0x002c58660b627885 0xc4e3c700ff07c03e 0x989c78e01fe0f807

def z454 : W := mkw 0x1fbe17bf45fd578a 0x43f7c2f7e8bfaaf1 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z455 : W := mkw 0x614ff00006f6f000 0x2c29fe0000dede00 0x8803f80007fff801 0xf1007f0000ffff00

def z456 : W := mkw 0x0800010009000d70 0x81000020012001ae 0x40000000000007f8 0x08000000000000ff

def z457 : W := mkw 0xf7fbfef6f212f000 0x3eff7fdede425e00 0xb7fffffff800f806 0x16ffffffff001f00

def z458 : W := mkw 0x6ed1e5802f86a520 0xadda3cb005f0d4a4 0x04e1c7003f070002 0x809c38e007e0e000

def z459 : W := mkw 0x0162823050000000 0x002c50460a000000 0x01e0003800000000 0x003c000700000000

def z460 : W := mkw 0x100c185bc0681ada 0x0201830b780d035b 0x521c38ffc0c03ffc 0x4a43871ff81807ff

def z461 : W := mkw 0x67dff01846fef208 0x2cfbfe0308dfde41 0xfffff838c7fffe3d 0xffffff0718ffffc7

def z462 : W := mkw 0x0000000900080ada 0x000000012001015b 0x40000000000007f8 0x08000000000000ff

def z463 : W := mkw 0xeef1e7a43f80a520 0x9dde3cf487f014a4 0x04e1c7003f000002 0x809c38e007e00000

def z464 : W := mkw 0x08004dc0ab008d70 0x810009b8156011ae 0xfc03c7c0ff00c7ff 0x9f8078f81fe018ff

def z465 : W := mkw 0xd7fa96b650000000 0x1aff52d6ca000000 0x37fc07ff00000000 0x06ff80ffe0000000

def z466 : W := mkw 0xfffffffffff8fffa 0x9fffffffffff1fff 0xfffffffffff8ffff 0xffffffffffff1fff

def z467 : W := mkw 0xc0f0822410000000 0x181e104482000000 0x00e0000000000000 0x001c000000000000

def z468 : W := mkw 0x0122033859194629 0x002440670b2328c5 0xf9020738f838c63f 0x3f2040e71f0718c7

def z469 : W := mkw 0x9020023650000000 0x12040046ca000000 0x0000003f00000000 0x00000007e0000000

def z470 : W := mkw 0x06b4022d04ed0280 0x40d68045a09da050 0x2ffc003f07ff0001 0xe5ff8007e0ffe000

def z471 : W := mkw 0x0eb407a505e50580 0x41d680f4a0bca0b0 0x06fc07c707c701c0 0xc0df80f8e0f8e038

def z472 : W := mkw 0x000040000212c000 0x0000080000425800 0x88000000073fc001 0xb100000000e7f800

def z473 : W := mkw 0x280441090ff8fffa 0x8500882121ff1fff 0xc800000007f8fff9 0xf900000000ff1fff

def z474 : W := mkw 0x010241184b1bc629 0x00204823096378c5 0xf9020038c73fc63d 0xbf20400718e7f8c7

def z475 : W := mkw 0x200040000680a000 0x0400080000d01400 0x8800000007c0f801 0xd100000000f81f00

def z476 : W := mkw 0x67dff84086f6f850 0x2cfbff0810dedf0a 0xfffff8c0c7fffffd 0xffffff1818ffffff

def z477 : W := mkw 0x9eb40ffff5ed0780 0x53d681fffebda0f0 0x3ffc07ffffff07c7 0xe7ff80ffffffe0f8

def z478 : W := mkw 0x200040000212f000 0x2400080000425e00 0x800000000000f800 0x1000000000001f00

def z479 : W := mkw 0x0eb007a405850500 0x41d600f480b0a0a0 0x3ee007c007c707c1 0xc7dc00f800f8e0f8

def z480 : W := mkw 0x2e216fe8af89af70 0x85c42dfd15f135ee 0xffe3fff8ffffffff 0xfffc7fff1fffffff

def z481 : W := mkw 0x0060822010030001 0x000c104402006000 0x00e0000000070000 0x001c00000000e000

def z482 : W := mkw 0x06b4032805ed0600 0x00d6806500bda0c0 0x3ffc073807ff0601 0xe7ff80e700ffe0c0

def z483 : W := mkw 0x2763e3385f9be629 0x04ec7c670bf37cc5 0xffe3ff38fffffe3f 0xfffc7fe71fffffc7

def z484 : W := mkw 0x41fe9238507f5209 0x283fd2470a0fea41 0x01fc0038003f0000 0x203f80070007e000

def z485 : W := mkw 0xffffffffffedaff0 0xdffffffffffdb5fe 0xffffffffffffffff 0xffffffffffffffff

def z486 : W := mkw 0x0142801050124009 0x002850020a024801 0x0000000000000000 0x0000000000000000

def z487 : W := mkw 0x91628ef6f0000000 0x122c51dede000000 0x35e3c7fff8000006 0x06bc78ffff000000

def z488 : W := mkw 0x67dffcc0a6f6f000 0x2cfbff9814dede00 0xbfffffc0fffff807 0xf7fffff81fffff00

def z489 : W := mkw 0x00040001006018d2 0x00008000200c031a 0x0000000000c039c0 0x4000000000180738

def z490 : W := mkw 0x90200efff0080ada 0x120401dffe01015b 0x500007fff80007fe 0x0a0000ffff0000ff

def z491 : W := mkw 0x06b406a404e40000 0x00d680d4809c8000 0x3ffc07ff07ff0001 0xe7ff80ffe0ffe000

def z492 : W := mkw 0x0ef0c7a41f878521 0x41de18f483f0f0a4 0x04e1c7003f070002 0x809c38e007e0e000

def z493 : W := mkw 0x0162c3385b1bc629 0x002c58670b6378c5 0x05e1c7383f3f0002 0xa0bc38e707e7e000

def z494 : W := mkw 0x0962cff8fb1bcf79 0x812c59ff1f6379ef 0xfde3c7f8ff3fc7ff 0xbfbc78ff1fe7f8ff

def z495 : W := mkw 0x414a900000125000 0x2829520000024a00 0x0000000000000000 0x0000000000000000

def z496 : W := mkw 0x40d0800000060000 0x281a10000000c000 0x00e0000000070000 0x001c00000000e000

def z497 : W := mkw 0x2e056dc0aff6fd70 0xa5c0adb815fedfae 0xfe03ffc0ffffffff 0xffc07ff81fffffff

def z498 : W := mkw 0x1162cb7bdb1bcefb 0x022c596f7b6379df 0xfde3c7ffff3fc7ff 0xbfbc78ffffe7f8ff

def z499 : W := mkw 0x67dff00906fefada 0x2cfbfe0120dfdf5b 0xeffff80007fffff9 0xfdffff0000ffffff

def z500 : W := mkw 0x2166c3385ffff629 0x242cd8670bfffec5 0xfde3c738fffffe3f 0xffbc78e71fffffc7

def z501 : W := mkw 0x669d300004e43000 0x2cd3a600009c8600 0x2ffc380007ff3801 0xe5ff870000ffe700

def z502 : W := mkw 0x6ebd37ad05ed3780 0x6dd7a6f5a0bda6f0 0x3ffc3fff07ff3fc1 0xe7ff87ffe0ffe7f8

def z503 : W := mkw 0x0e04058905e80780 0x01c080b120bd00f0 0x3f1c07ff07f807c1 0xe7e380ffe0ff00f8

def z504 : W := mkw 0x06b406ad006d0280 0x40d680d5a00da050 0x37fc07ff003f0000 0x26ff80ffe007e000

def z505 : W := mkw 0x28004dc0af80ad70 0x850009b815f015ae 0xd80007c0ffc0ffff 0xdb0000f81ff81fff

def z506 : W := mkw 0x0966c3395fffc7a9 0x412cd8672bfff8f5 0xfde3c738ffffc7ff 0xffbc78e71ffff8ff

def z507 : W := mkw 0x67dff00006f6f000 0x2cfbfe0000dede00 0x05fdc000073f0000 0xa0bfb80000e7e000

def z508 : W := mkw 0x77dff852c6f6f000 0x2efbff0a58dede00 0xbffff8ffc7fff805 0xf7ffff1ff8ffff00

def z509 : W := mkw 0x2e016dc0af80a520 0x85c02db815f014a4 0x3603ffc0ff000006 0x86c07ff81fe00000

def z510 : W := mkw 0x200160002a00a020 0x84002c0005401404 0x0001c00038000002 0x0000380007000000

def z511 : W := mkw 0x0000000000000000 0x0000000000000000 0xaa02380000c0f801 0x5540470000181f00

def z512 : W := mkw 0x41fed3385b7fd629 0x283fda670b6ffac5 0xfdffc738ff3fc63f 0xbfbff8e71fe7f8c7

def z513 : W := mkw 0x0e94058505e40580 0x41d280b0a0bc80b0 0x3e1c07c707c007c1 0xc7c380f8e0f800f8

def z514 : W := mkw 0xe7fff6a436f6f000 0x3cfffed486dede00 0xafffff003ffff803 0xf5ffffe007ffff00

def z515 : W := mkw 0x0004000900680280 0x00008001200d0050 0x011c003f00380000 0x20238007e0070000

def z516 : W := mkw 0xd7ffbef6f4e40000 0x1afff7dede9c8000 0x3fffffffffff0007 0xe7ffffffffffe000

def z517 : W := mkw 0x20012840a0002850 0x840025081400050a 0x0000380000003800 0x0000070000000700

def z518 : W := mkw 0x6ffffff8ffffff79 0xadffffff1fffffef 0xfffffff8ffffffff 0xffffffff1fffffff

def z519 : W := mkw 0x61dff0000276f000 0x2c3bfe00004ede00 0x81fff800003ff800 0x303fff000007ff00

def z520 : W := mkw 0x0800010005800500 0x0100002000b000a0 0x0800000007c007c1 0xc100000000f800f8

def z521 : W := mkw 0x674bf0000692f000 0x2ce97e0000d25e00 0xae03f80007c0f801 0xd5c07f0000f81f00

def z522 : W := mkw 0x3e0d3cc3a4e039d2 0x87c1a798749c073a 0x021c38c700c039c0 0x40438718e0180738

def z523 : W := mkw 0x66d1e0000686a000 0x2cda3c0000d0d400 0xaee3f80007c7f801 0xd5dc7f0000f8ff00

def z524 : W := mkw 0xd1fa9ef6f0000000 0x1a3f53dede000000 0x11fc07fff8000006 0x023f80ffff000000

def z525 : W := mkw 0xf7fff23656f6f000 0x3efffe46cadede00 0xaffff83f07fff801 0xf5ffff07e0ffff00

def z526 : W := mkw 0x110e101b4078528a 0x0221c203680f0a51 0xf91e003fc038c63d 0x3f23c007f80718c7

def z527 : W := mkw 0x200160000200a000 0x04002c0000401400 0x8003f8000000f800 0x10007f0000001f00

def z528 : W := mkw 0x26016cc0aa00a870 0x84c02d981540150e 0xf603ffc0f800f83e 0x1ec07ff81f001f07

def z529 : W := mkw 0x01628238501b4209 0x002c50470a036841 0x35e3c738f83f0006 0x26bc78e71f07e000

def z530 : W := mkw 0x0020023850090209 0x000400470a012041 0x0000003800000000 0x0000000700000000

def z531 : W := mkw 0x110e185bc0680280 0x0221c30b780d0050 0x3b1e38ffc0f807c5 0x6763c71ff81f00f8

def z532 : W := mkw 0x779f385bc4fc7ada 0x2ef3e70b789f8f5b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z533 : W := mkw 0x0800010901090780 0x41000021202120f0 0x00000000000007c0 0x00000000000000f8

def z534 : W := mkw 0xd7dbbcc6a0000000 0x1afb7798d4000000 0x27fff8c700000000 0x04ffff18e0000000

def z535 : W := mkw 0x41fe922d007f5280 0x683fd245a00fea50 0x01fc003f003f0000 0x203f8007e007e000

def z536 : W := mkw 0x260160000680a000 0x04c02c0000d01400 0x0401c00007000000 0x8080380000e00000

def z537 : W := mkw 0x2eb447ad07fff780 0x65d688f5a0fffef0 0xbffc07ff07ffffc1 0xf7ff80ffe0fffff8

def z538 : W := mkw 0x0e0045800f808520 0x01c008b001f010a4 0xfe03c7c0ffc0c7ff 0xdfc078f81ff818ff

def z539 : W := mkw 0x01628338591b4629 0x002c50670b2368c5 0x51e00738f83f063e 0x2a3c00e71f07e0c7

def z540 : W := mkw 0xdfffffffffffc7a9 0x5bfffffffffff8f5 0xffffffffffffc7ff 0xfffffffffffff8ff

def z541 : W := mkw 0x0800048500000180 0x41000090a0000030 0x000000c7000001c0 0x00000018e0000038

def z542 : W := mkw 0x77dff84386f6f8d2 0x2efbff0870dedf1a 0xaffff8c707fff9c1 0xf5ffff18e0ffff38

def z543 : W := mkw 0x0763aef0f0000000 0x00ec75de1e000000 0x37e3fff8f8000006 0x06fc7fff1f000000

def z544 : W := mkw 0x2e952cc5a4e429d0 0xc5d2a598b49c853a 0x021c38c700c039c0 0x40438718e0180738

def z545 : W := mkw 0x0eb40fed85ed0fd0 0x41d681fdb0bda1fa 0xfffe3fffc7fffffd 0xffffc7fff8ffffff

def z546 : W := mkw 0x0060c3281b1bc629 0x000c1865036378c5 0xcce1c7003f3fc63b 0xb99c38e007e7f8c7

def z547 : W := mkw 0x51de985bc07e5ada 0x2a3bd30b780fcb5b 0xfbfe38ffc0fffffd 0x7f7fc71ff81fffff

def z548 : W := mkw 0x0e04058905ed0780 0x41c080b120bda0f0 0x3e0007c007ff07c1 0xe7c000f800ffe0f8

def z549 : W := mkw 0x08000cc0a0000950 0x810001981400012a 0x000000c0000001c0 0x0000001800000038

def z550 : W := mkw 0x3e0d7dc3afe0bdf2 0x87c1afb875fc17be 0xfe1fffc7ffc0ffff 0xdfc3fff8fff81fff

def z551 : W := mkw 0x0004000004e40000 0x00008000009c8000 0x0800000007ff0001 0xe100000000ffe000

def z552 : W := mkw 0x614bf0105a12f029 0x2c297e020b425e05 0xc003f800f800f83e 0x18007f001f001f07

def z553 : W := mkw 0x0004000000600000 0x00008000000c0000 0x2b1c000000f80001 0x65638000001f0000

def z554 : W := mkw 0xd6f1aef6f0000000 0x1ade35dede000000 0x14e1c7fff8000006 0x029c38ffff000000

def z555 : W := mkw 0xd7fbfff6fb038421 0x1aff7ffedf607084 0x37ffffffff070006 0x86ffffffffe0e000

def z556 : W := mkw 0xc6f1e7a43b038421 0x18de3cf487607084 0x04e1c7003f070002 0x809c38e007e0e000

def z557 : W := mkw 0x0162c328031bc600 0x002c5865006378c0 0xbde3c738073fc601 0xb7bc78e700e7f8c0

def z558 : W := mkw 0x0162823850184208 0x002c50470a030841 0xfde3c738f838c63f 0x3fbc78e71f0718c7

def z559 : W := mkw 0x0142c018421ac208 0x0028580308435841 0xfde3c038c73fc63d 0xbfbc780718e7f8c7

def z560 : W := mkw 0x116adb7adb1bc629 0x022d5b6f5b6378c5 0xffffffffff3fc63f 0xbfffffffffe7f8c7

def z561 : W := mkw 0x0ff687bd55ff4789 0x41fed0f7aabfe8f1 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z562 : W := mkw 0x0142800000000000 0x0028500000000000 0x25e3c00000000000 0x04bc780000000000

def z563 : W := mkw 0x0ff2c7bc5f9fc729 0x41fe58f78bf3f8e5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z564 : W := mkw 0x280049408f80ad70 0x8500092811f015ae 0xfa0238c0c7c0fffd 0xdf40471818f81fff

def z565 : W := mkw 0x0000001058000029 0x000000020b000005 0x40000000f800003e 0x080000001f000007

def z566 : W := mkw 0x0004000900680280 0x00008001200d0050 0x0800000000f807c1 0x61000000001f00f8

def z567 : W := mkw 0x77dff852c6f6f85a 0x2efbff0a58dedf0b 0xeffff800c7fff83d 0xfdffff0018ffff07

def z568 : W := mkw 0x2e956dc5afe4adf0 0xc5d2adb8b5fc95be 0xfe1fffc7ffc0ffff 0xdfc3fff8fff81fff

def z569 : W := mkw 0x2e016cc0ae80a970 0x85c02d9815d0152e 0xc203f8c0f8c0f9fe 0x58407f181f181f3f

def z570 : W := mkw 0x0e94058d05ed0780 0x41d280b1a0bda0f0 0x0a1c00c707ff07c1 0xe1438018e0ffe0f8

def z571 : W := mkw 0x0824032905ed0780 0x4104806520bda0f0 0x3de0073807ff07c1 0xe7bc00e700ffe0f8

def z572 : W := mkw 0xc041a00030000000 0x1808340006000000 0x0001c00038000002 0x0000380007000000

def z573 : W := mkw 0x0102001040000000 0x0020400208000000 0x31020038c0000004 0x0620400718000000

def z574 : W := mkw 0xd7dbb852f0000000 0x1afb770a5e000000 0x27fff800f8000006 0x04ffff001f000000

def z575 : W := mkw 0x0020033859090629 0x000400670b2120c5 0x7de00738ff3f063f 0xafbc00e71fe7e0c7

def z576 : W := mkw 0x310e585bc6fefada 0x2621cb0b78dfdf5b 0xfb1e38ffc7fffffd 0xff63c71ff8ffffff

def z577 : W := mkw 0xd7fbfef6f212c000 0x1aff7fdede425800 0xbfffffffff3fc007 0xb7ffffffffe7f800

def z578 : W := mkw 0x07f6c3385fffc629 0x00fed8670bfff8c5 0xffffc738ffffc63f 0xfffff8e71ffff8c7

def z579 : W := mkw 0x1ffedfffdfffdffb 0x43ffdbfffbfffbff 0xffffffffffffffff 0xffffffffffffffff

def z580 : W := mkw 0x0020022d00090280 0x40040045a0012050 0x0000003f00000000 0x00000007e0000000

def z581 : W := mkw 0x67dbf0000212f000 0x2cfb7e0000425e00 0xa7fff8000000f800 0x14ffff0000001f00

def z582 : W := mkw 0x08000dc0a9000d70 0x810001b8152001ae 0xfa023fc0f8c0ffff 0x5f4047f81f181fff

def z583 : W := mkw 0x47fbf3385b1bc629 0x08ff7e670b6378c5 0xffffff38ff3fc63f 0xbfffffe71fe7f8c7

def z584 : W := mkw 0x67fff6a406f6f000 0x2cfffed480dede00 0xbfffffff07fff801 0xf7ffffffe0ffff00

def z585 : W := mkw 0x190e195bc5fd5fda 0x4321c32b78bfabfb 0xfb1e38ffc7fffffd 0xff63c71ff8ffffff

def z586 : W := mkw 0x2eb447ad0fedaff0 0xc5d688f5a1fdb5fe 0xfffc07ff07fffff9 0xffff80ffe0ffffff

def z587 : W := mkw 0x67fff3201ff7f421 0x2cfffe6403fefe84 0xafffff003ffff803 0xf5ffffe007ffff00

def z588 : W := mkw 0x679f300004f47000 0x2cf3e600009e8e00 0xab1e380000f8f801 0x7563c700001f1f00

def z589 : W := mkw 0x6e9d7dc0afe4bd70 0xadd3afb815fc97ae 0xfe1fffc0ffc0ffff 0xdfc3fff81ff81fff

def z590 : W := mkw 0x0ff687bd55ed0780 0x41fed0f7aabda0f0 0x3fffc7ffffff07c7 0xe7fff8ffffffe0f8

def z591 : W := mkw 0x190e1ddbe9785ffa 0x8321c3bb7d2f0bff 0xfb1e3ffff8f8ffff 0x7f63c7ffff1f1fff

def z592 : W := mkw 0xf7fffefff6fefada 0x3effffdffedfdf5b 0xffffffffffffffff 0xffffffffffffffff

def z593 : W := mkw 0xd6f9bee6b0000000 0x1adf37dcd6000000 0x06fdffc738000002 0x00dfbff8e7000000

def z594 : W := mkw 0x0eb407ad05ed0780 0x41d680f5a0bda0f0 0x05fc073f073f0000 0xa0bf80e7e0e7e000

def z595 : W := mkw 0xf7fbfef6fa00a870 0x9eff7fdedf40150e 0xf7fffffff800f83e 0x1effffffff001f07

def z596 : W := mkw 0x47dfb00000705000 0x08fbf600000e0a00 0xaffff80000f8f801 0x75ffff00001f1f00

def z597 : W := mkw 0x08b4032d05ed0780 0x41168065a0bda0f0 0x09fc003f07ff07c1 0xe13f8007e0ffe0f8

def z598 : W := mkw 0x2e056dc9afe8aff0 0x85c0adb935fd15fe 0xff1ffffffff8ffff 0xffe3ffffffff1fff

def z599 : W := mkw 0x11be123f407d528a 0x4237c247e80faa51 0x01fc003f003f0000 0x203f8007e007e000

def z600 : W := mkw 0xd79b3cd6e0000000 0x1af3679adc000000 0x331e38ffc0000004 0x0663c71ff8000000

def z601 : W := mkw 0x0eb007ac058d0700 0x41d600f580b1a0e0 0x3de00738073f0601 0xa7bc00e700e7e0c0

def z602 : W := mkw 0xd7fbbef6f0000000 0x1aff77dede000000 0x03fc38ff00000000 0x007f871fe0000000

def z603 : W := mkw 0x912a1ef6f0000000 0x122543dede000000 0x331e3ffff8000006 0x0663c7ffff000000

def z604 : W := mkw 0xbe216ff6ff80ad70 0x97c42dfedff015ae 0xfe03ffffffc0ffff 0xdfc07ffffff81fff

def z605 : W := mkw 0x110e1843807058d2 0x0221c308700e0b1a 0xab1e38c700f8f9c1 0x7563c718e01f1f38

def z606 : W := mkw 0x192e1fffc1795fda 0x4325c3fff82f2bfb 0xfb1e3fffc0f8fffd 0x7f63c7fff81f1fff

def z607 : W := mkw 0x26016840ae80a870 0x84c02d0815d0150e 0xee03f800ffc0f83f 0xddc07f001ff81f07

def z608 : W := mkw 0x0eb52feda5ed0780 0x41d6a5fdb4bda0f0 0x3fffffffffff07c7 0xe7ffffffffffe0f8

def z609 : W := mkw 0x67dfb00004f67000 0x2cfbf600009ece00 0x03fc380000ff3800 0x607f8700001fe700

def z610 : W := mkw 0x2146c00006f6f000 0x2428d80000dede00 0xade3c00007fff801 0xf5bc780000ffff00

def z611 : W := mkw 0x67fff22d06fff280 0x6cfffe45a0dffe50 0xaffff83f07fff801 0xf5ffff07e0ffff00

def z612 : W := mkw 0x2e0165802f80a520 0x85c02cb005f014a4 0xfc03c700ff00c63f 0x9f8078e01fe018c7

def z613 : W := mkw 0x6e9d348504e43180 0x6dd3a690a09c8630 0x021c38c700c039c0 0x40438718e0180738

def z614 : W := mkw 0x0e00048004800100 0x01c0009000900020 0x020000c000c001c0 0x4040001800180038

def z615 : W := mkw 0x00b0022400000000 0x0016004480000000 0x01fc003f00000000 0x003f8007e0000000

def z616 : W := mkw 0x9162cffefb1bc629 0x122c59ffdf6378c5 0xfde3c7ffff3fc63f 0xbfbc78ffffe7f8c7

def z617 : W := mkw 0x1f0e1ddbc5f85fda 0x03e1c3bb78bf0bfb 0xff1e3fffc7f8fffd 0xffe3c7fff8ff1fff

def z618 : W := mkw 0x0601200000000000 0x00c0240000000000 0x2603f80000000000 0x04c07f0000000000

def z619 : W := mkw 0x98200ff6f9000d70 0x930401fedf2001ae 0x500007fff80007fe 0x0a0000ffff0000ff

def z620 : W := mkw 0x082007bd590907a9 0x410400f7ab2120f5 0x500007fff80007fe 0x0a0000ffff0000ff

def z621 : W := mkw 0x2e016dc0af80ad70 0x85c02db815f015ae 0xca0038c007c0fff9 0xd940071800f81fff

def z622 : W := mkw 0x110a101240000000 0x0221420248000000 0x011c003f00000000 0x00238007e0000000

def z623 : W := mkw 0xd7fbbffef1090600 0x1aff77ffde2120c0 0x3fffffffff3f0607 0xa7ffffffffe7e0c0

def z624 : W := mkw 0x0000000000000000 0x0000000000000000 0xf8020000c000c63d 0x1f004000180018c7

def z625 : W := mkw 0x110e185bc0785ada 0x0221c30b780f0b5b 0x031c38ff00f839c0 0x6063871fe01f0738

def z626 : W := mkw 0x0000000900080280 0x0000000120010050 0x100000ff000007c0 0x0200001fe00000f8

def z627 : W := mkw 0x1004085bc0785ada 0x0200810b780f0b5b 0xd80000ffc0f8fffd 0x7b00001ff81f1fff

def z628 : W := mkw 0xfffbfffeff9bef79 0x9fff7fffdff37def 0xffffffffffffffff 0xffffffffffffffff

def z629 : W := mkw 0xd1fa9a76d0000000 0x1a3f534eda000000 0x33fe38ffc0000004 0x067fc71ff8000000

def z630 : W := mkw 0x0694000004e40000 0x00d28000009c8000 0x021c000000c00000 0x4043800000180000

def z631 : W := mkw 0xdfffbef7f4e40180 0x5bfff7defe9c8030 0x37fffffff8c001c6 0x46ffffffff180038

def z632 : W := mkw 0x6fdff1000ff6fd70 0xadfbfe2001fedfae 0xeffff80007fffff9 0xfdffff0000ffffff

def z633 : W := mkw 0x0e2007a805890700 0x01c400f500b120e0 0x3fe007f807ff07c1 0xe7fc00ff00ffe0f8

def z634 : W := mkw 0x0000084080000850 0x000001081000010a 0xc0023800c000f83c 0x1800470018001f07

def z635 : W := mkw 0x6009300000003000 0x2c01260000000600 0x0000380000003800 0x0000070000000700

def z636 : W := mkw 0x67fff23056f6f000 0x2cfffe460adede00 0xbfffff38fffff807 0xf7ffffe71fffff00

def z637 : W := mkw 0xd14a901250000000 0x1a2952024a000000 0x0000000000000000 0x0000000000000000

def z638 : W := mkw 0xc6f1aee4b0000000 0x18de35dc96000000 0x36e3ffc0f8000006 0x06dc7ff81f000000

def z639 : W := mkw 0x1008184280000000 0x0201030850000000 0x021c38c700000000 0x00438718e0000000

def z640 : W := mkw 0x0eb406a504e40180 0x41d680d4a09c8030 0x37fc07ff00c001c0 0x46ff80ffe0180038

def z641 : W := mkw 0xd14fb85bf0785ada 0x1a29f70b7e0f0b5b 0xfb1ff8fff8f8ffff 0x7f63ff1fff1f1fff

def z642 : W := mkw 0x310b7852ea10f87a 0x86216f0a5d421f0f 0xc003f800f800f83e 0x18007f001f001f07

def z643 : W := mkw 0x08b407ad016d0780 0x411680f5a02da0f0 0x11fc07ff003f07c0 0x223f80ffe007e0f8

def z644 : W := mkw 0x96212ef6f0000000 0x12c425dede000000 0x3603fffff8000006 0x06c07fffff000000

def z645 : W := mkw 0x77fffb7bdffffefb 0x2effff6f7bffffdf 0xffffffffffffffff 0xffffffffffffffff

def z646 : W := mkw 0x06b006a400000000 0x00d600d480000000 0x04e0070000000000 0x009c00e000000000

def z647 : W := mkw 0x010a100000105000 0x0021420000020a00 0x800238000000f800 0x1000470000001f00

def z648 : W := mkw 0xd7ffbefff078528a 0x1afff7dffe0f0a51 0x37fffffff8380006 0x26ffffffff070000

def z649 : W := mkw 0x00b4022d006d0280 0x40168045a00da050 0x3bfc00ff00ff07c1 0x677f801fe01fe0f8

def z650 : W := mkw 0x0162c2305212c000 0x002c58460a425800 0xbde3c738ff3fc007 0xb7bc78e71fe7f800

def z651 : W := mkw 0x28016940af80ad70 0x85002d2815f015ae 0xc803f800ffc0ffff 0xd9007f001ff81fff

def z652 : W := mkw 0x6fdff5802ff6f520 0xadfbfeb005fedea4 0xafffff003ffff803 0xf5ffffe007ffff00

def z653 : W := mkw 0x67dbf0000686a000 0x2cfb7e0000d0d400 0x27fff80007070000 0x84ffff0000e0e000

def z654 : W := mkw 0x0000010809090629 0x00000021012120c5 0x4000000000000638 0x08000000000000c7

def z655 : W := mkw 0x310f785bea78fafa 0x8621ef0b7d4f1f5f 0xfb1ff8fff8f8ffff 0x7f63ff1fff1f1fff

def z656 : W := mkw 0xd7ffbef6f0765000 0x3afff7dede0eca00 0x37fffffff83f0006 0x26ffffffff07e000

def z657 : W := mkw 0x2f43edd0ff92ed79 0x85e87dba1ff25daf 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z658 : W := mkw 0x1000085bc0080ada 0x0200010b7801015b 0xfa0238ffc0c0fffd 0x5f40471ff8181fff

def z659 : W := mkw 0xf69d3cc6a4e43000 0x3ed3a798d49c8600 0x021c38c700c03800 0x40438718e0180700

def z660 : W := mkw 0x0162833859090629 0x002c50670b2120c5 0x75e3c738f800063e 0x0ebc78e71f0000c7

def z661 : W := mkw 0xfe997dc6af80ad70 0x9fd32fb8d5f015ae 0xfe1fffc7ffc0ffff 0xdfc3fff8fff81fff

def z662 : W := mkw 0xd6b93ee6a0000000 0x1ad727dcd4000000 0x37fc3fff00000000 0x06ff87ffe0000000

def z663 : W := mkw 0xd7ffbefff06d0280 0x5afff7dffe0da050 0x37fffffff83f0006 0x26ffffffff07e000

def z664 : W := mkw 0x47dfb00004e40000 0x08fbf600009c8000 0x2ffff80007ff0001 0xe5ffff0000ffe000

def z665 : W := mkw 0x2eb567ad2feda7a0 0xc5d6acf5a5fdb4f4 0x3ffdc7ff3fff07c3 0xe7ffb8ffe7ffe0f8

def z666 : W := mkw 0x0000000000000000 0x0000000000000000 0x3a0000c000c007c1 0x47400018001800f8

def z667 : W := mkw 0x0690000004840000 0x00d2000000908000 0x04e0000007070000 0x809c000000e0e000

def z668 : W := mkw 0x3f0b7dd2ef90fd7a 0x87e16fba5df21faf 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z669 : W := mkw 0x1000001b4008028a 0x0200000368010051 0x0000003f00000000 0x00000007e0000000

def z670 : W := mkw 0xd7fbfef6fa12c029 0x1aff7fdedf425805 0xf7fffffff800c03e 0x1effffffff001807

def z671 : W := mkw 0x6691200004842000 0x2cd2240000908400 0x0000000000000000 0x0000000000000000

def z672 : W := mkw 0x0ef4c7ad1fef87a1 0x41de98f5a3fdf0f4 0x3ffdc7ff3fff07c3 0xe7ffb8ffe7ffe0f8

def z673 : W := mkw 0xc7fbb6a430000000 0x18ff76d486000000 0x27ffff0038000002 0x04ffffe007000000

def z674 : W := mkw 0x280441000ff6fd70 0xa500882001fedfae 0xc800000007fffff9 0xf900000000ffffff

def z675 : W := mkw 0x0000084080000850 0x000001081000010a 0x020038c000c039c0 0x4040071800180738

def z676 : W := mkw 0x2e216fedaf89aff0 0xc5c42dfdb5f135fe 0xfe03ffffffc0ffff 0xdfc07ffffff81fff

def z677 : W := mkw 0x0000084080000000 0x0000010810000000 0x320238c0c0000004 0x0640471818000000

def z678 : W := mkw 0x6ed1edc0af86ad70 0xadda3db815f0d5ae 0xfee3ffc0ffc7ffff 0xdfdc7ff81ff8ffff

def z679 : W := mkw 0x1f9e1cdfc4fc5bda 0x43f3c39bf89f8b7b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z680 : W := mkw 0x46d1a00000000000 0x08da340000000000 0x04e1c00000000000 0x009c380000000000

def z681 : W := mkw 0x0eb40fedaded0ff0 0xc1d681fdb5bda1fe 0x7ffc07ffffff07ff 0xefff80ffffffe0ff

def z682 : W := mkw 0xd6b93ef6f0000000 0x1ad727dede000000 0x121c3ffff8000006 0x024387ffff000000

def z683 : W := mkw 0x67dfb00004e43000 0x2cfbf600009c8600 0x27fff80000c03800 0x44ffff0000180700

def z684 : W := mkw 0xd79f3cdfe0785ada 0x1af3e79bfc0f0b5b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z685 : W := mkw 0x912e1efff0785ada 0x1225c3dffe0f0b5b 0xfb1e3ffff8f8ffff 0x7f63c7ffff1f1fff

def z686 : W := mkw 0x2f43edc0af92ed70 0x85e87db815f25dae 0xffe3ffc0ffffffff 0xfffc7ff81fffffff

def z687 : W := mkw 0x1eb40fffc5ed0fda 0x43d681fff8bda1fb 0x7ffc07ffc7ff07fd 0xefff80fff8ffe0ff

def z688 : W := mkw 0x3f0f3cdbe4f87bda 0x87e1e79b7c9f0f7b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z689 : W := mkw 0x0fbe17ad05fd5780 0x41f7c2f5a0bfaaf0 0xbffe3fff07ffffc1 0xf7ffc7ffe0fffff8

def z690 : W := mkw 0x082007a401010500 0x410400f4802020a0 0x0000070000000000 0x000000e000000000

def z691 : W := mkw 0x010e100000705000 0x0021c200000e0a00 0x011c000000380000 0x2023800000070000

def z692 : W := mkw 0x2ff7effdffffeff9 0xc5fefdffbffffdff 0xffffffffffffffff 0xffffffffffffffff

def z693 : W := mkw 0x2e016dc0af80ad70 0x85c02db815f015ae 0x0601ffc03fc039c2 0xc0c03ff807f80738

def z694 : W := mkw 0xd7fbb23650000000 0x1aff7646ca000000 0x27fff83f00000000 0x04ffff07e0000000

def z695 : W := mkw 0x06016dc0ab008420 0x00c02db815601084 0xfe03ffc0ff00c63f 0x9fc07ff81fe018c7

def z696 : W := mkw 0x7fdffddbeffefffa 0xaffbffbb7dffdfff 0xffffffffffffffff 0xffffffffffffffff

def z697 : W := mkw 0xcef5a7ad35ed0780 0x59deb4f5a6bda0f0 0x3ffdc7ff3fff07c3 0xe7ffb8ffe7ffe0f8

def z698 : W := mkw 0x20016840aa00a870 0x84002d081540150e 0xfa03f8c0f8c0ffff 0x5f407f181f181fff

def z699 : W := mkw 0x110e1852c0705000 0x0221c30a580e0a00 0xbb1e38ffc0f8f805 0x7763c71ff81f1f00

def z700 : W := mkw 0x0fb607bd45fd4788 0x41f6c0f7a8bfa8f1 0xfffe07ffc7ffc7fd 0xffffc0fff8fff8ff

def z701 : W := mkw 0x00000cc0a0000000 0x0000019814000000 0x100007c0f8000006 0x020000f81f000000

def z702 : W := mkw 0xd16bba72f0000000 0x1a2d774e5e000000 0x35e3ff38f8000006 0x06bc7fe71f000000

def z703 : W := mkw 0xd1fe9a7fd0785ada 0x1a3fd34ffa0f0b5b 0xfbfe38ffc0f8fffd 0x7f7fc71ff81f1fff

def z704 : W := mkw 0x3fbf7fffeffdfffa 0xc7f7effffdffbfff 0xffffffffffffffff 0xffffffffffffffff

def z705 : W := mkw 0x0800010005850500 0x4100002000b0a0a0 0x0000000007070000 0x8000000000e0e000

def z706 : W := mkw 0xcef1a7a435850500 0x59de34f486b0a0a0 0x04e1c7003f070002 0x809c38e007e0e000

def z707 : W := mkw 0x669d700006f6f000 0x2cd3ae0000dede00 0xaffc380007fff801 0xf5ff870000ffff00

def z708 : W := mkw 0x41ded0000276d000 0x283bda00004eda00 0xaffff80007fff801 0xf5ffff0000ffff00

def z709 : W := mkw 0x390a5952cf80ad70 0x87214b2a59f015ae 0xfb1e38ffc7c0fffd 0xdf63c71ff8f81fff

def z710 : W := mkw 0xd7fbbef6f0104008 0x1aff77dede020801 0xf7fffffff800c03e 0x1effffffff001807

def z711 : W := mkw 0x000441090b7bc6a9 0x00008821216f78d5 0xc800000007ffc7f9 0xf900000000fff8ff

def z712 : W := mkw 0xd7fbbef6f0050000 0x5aff77dede00a000 0x37fffffff8070006 0x06ffffffff00e000

def z713 : W := mkw 0x28016dc0ab00ad70 0x85002db8156015ae 0xfa03ffc0f8c0ffff 0x5f407ff81f181fff

def z714 : W := mkw 0x2e952cc0a4e42950 0x85d2a598149c852a 0x021c38c000c039c0 0x4043871800180738

def z715 : W := mkw 0x49de9dc0a9765d70 0xa93bd3b8152ecbae 0x51fc07c0f83f07fe 0x2a3f80f81f07e0ff

def z716 : W := mkw 0x110e1852c0705850 0x0221c30a580e0b0a 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z717 : W := mkw 0x110e185bc07e5ada 0x2221c30b780fcb5b 0xfb1e38ffc0fffffd 0x7f63c71ff81fffff

def z718 : W := mkw 0xd7fbbef6f0124009 0x1aff77dede024801 0x37fffffff8000006 0x06ffffffff000000

def z719 : W := mkw 0x114ad852c212d85a 0x02295b0a58425b0b 0xc003f800c000f83c 0x18007f0018001f07

def z720 : W := mkw 0x2e016dc0af80ad70 0x85c02db815f015ae 0xff1fffffffc0ffff 0xdfe3fffffff81fff

def z721 : W := mkw 0x016ad3385b1bd629 0x002d5a670b637ac5 0xfde3ff38ff3ffe3f 0xbfbc7fe71fe7ffc7

def z722 : W := mkw 0x696bf7ad031bf780 0x6d2d7ef5a0637ef0 0x9003ffff0000ffc0 0x12007fffe0001ff8

def z723 : W := mkw 0x67d3e0000696e000 0x2cfa7c0000d2dc00 0xafe3f80007fff801 0xf5fc7f0000ffff00

def z724 : W := mkw 0x2eb527ad05ed2780 0x45d6a4f5a0bda4f0 0x3ffc3fff07ff3fc1 0xe7ff87ffe0ffe7f8

def z725 : W := mkw 0x0fd6c4955ef6c1a9 0x41fad892abded835 0xc21fc0c7f8c0c1fe 0x5843f818ff18183f

def z726 : W := mkw 0xd7fbb6b670000000 0x1aff76d6ce000000 0x35ffc73ff8000006 0x06bff8e7ff000000

def z727 : W := mkw 0x100c185bc0681ada 0x0201830b780d035b 0xfa1e38ffc0c0fffd 0x5f43c71ff8181fff

def z728 : W := mkw 0x280441090fe8aff0 0x8500882121fd15fe 0xc800000007f8fff9 0xf900000000ff1fff

def z729 : W := mkw 0x280441090ffffff0 0xe500882121fffffe 0xc800000007fffff9 0xf900000000ffffff

def z730 : W := mkw 0xd7fbbef6f010585a 0x1aff77dede020b0b 0xfffffffff8c0ffff 0x5fffffffff181fff

def z731 : W := mkw 0xd7fbbef6f0000000 0x1aff77dede000000 0x3fffffffff3f0007 0xa7ffffffffe7e000

def z732 : W := mkw 0x280441090ffbfffb 0x8500882121ff7fff 0xc800000007fffff9 0xf900000000ffffff

def z733 : W := mkw 0x06012cc0a0000000 0x00c0259814000000 0x371ffffff8000006 0x06e3ffffff000000

def z734 : W := mkw 0x6e9d3cc5a4e439d0 0xedd3a798b49c873a 0x021c38c700c039c0 0x40438718e0180738

def z735 : W := mkw 0x67dbf0000212f000 0x2cfb7e0000425e00 0xaffff800073ff801 0xb5ffff0000e7ff00

def z736 : W := mkw 0x0eb407ad0ded07a0 0x41d680f5a1bda0f4 0x7ffc07ffffff07ff 0xefff80ffffffe0ff

def z737 : W := mkw 0x1004085bc0680ada 0x0200810b780d015b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z738 : W := mkw 0x57dbbcd2e0000000 0x0afb779a5c000000 0x37fffffff8000006 0x06ffffffff000000

def z739 : W := mkw 0x76d1e85bc68eaada 0x2eda3d0b78d1d55b 0x54e1c0ffc70707fc 0x8a9c381ff8e0e0ff

def z740 : W := mkw 0x0162833851194608 0x002c50670a2328c1 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z741 : W := mkw 0xc6f5a6ad30785ada 0x18deb4d5a60f0b5b 0xcce1c70038f8fffb 0x799c38e0071f1fff

def z742 : W := mkw 0x66bd33385ded3629 0x2cd7a6670bbda6c5 0x521c3f38f8c03e3e 0x4a4387e71f1807c7

def z743 : W := mkw 0xf7dff01256f6f000 0x3efbfe024adede00 0xaffff80007fff801 0xf5ffff0000ffff00

def z744 : W := mkw 0x3f0f759b6ff8f7aa 0x87e1eeb36dff1ef5 0x051dc73f3f380002 0xa0a3b8e7e7e70000

def z745 : W := mkw 0x2e016dc0af86ad70 0xa5c02db815f0d5ae 0xfe03ffc0ffc7ffff 0xdfc07ff81ff8ffff

def z746 : W := mkw 0xd1fa9a76d0000000 0x1a3f534eda000000 0x37fffffff8000006 0x06ffffffff000000

def z747 : W := mkw 0x06b4032905ed0680 0x00d6806520bda0d0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z748 : W := mkw 0x98200ffef9090f79 0x930401ffdf2121ef 0x500007fff80007fe 0x0a0000ffff0000ff

def z749 : W := mkw 0xde9d3cc7a4e419d2 0x5bd3a798f49c833a 0x021c38c700c039c0 0x40438718e0180738

def z750 : W := mkw 0x100c184b80681ad2 0x02018309700d035a 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z751 : W := mkw 0x67dff48006f6f000 0x2cfbfe9000dede00 0xbfffffc007fff801 0xf7fffff800ffff00

def z752 : W := mkw 0x0162c3305b12c420 0x002c58660b625884 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z753 : W := mkw 0x7e9d3cc3a4e439d2 0xafd3a798749c873a 0x021c38c700c039c0 0x40438718e0180738

def z754 : W := mkw 0x08b4032d05ed0780 0x41168065a0bda0f0 0x3bfc00ff07ff07c1 0xe77f801fe0ffe0f8

def z755 : W := mkw 0x08200fe8a9090f70 0x810401fd152121ee 0x500007f8f80007fe 0x0a0000ff1f0000ff

def z756 : W := mkw 0x66ddf00006f6f000 0x2cdbbe0000dede00 0x8efdf80007fff801 0xf1dfbf0000ffff00

def z757 : W := mkw 0xd1fbbef6f0000000 0x1a3f77dede000000 0x11fffffff8000006 0x023fffffff000000

def z758 : W := mkw 0x010e184980785ad0 0x0021c309300f0b5a 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z759 : W := mkw 0x110e185bc07d5ada 0x4221c30b780fab5b 0xfb1e38ffc0fffffd 0x7f63c71ff81fffff

def z760 : W := mkw 0xd94fb95bf5ed0780 0x5b29f72b7ebda0f0 0x0803f800ffff07c7 0xe1007f001fffe0f8

def z761 : W := mkw 0x106cdb639b639cf3 0x020d9b6c736c739e 0x06fdffc73fc739c2 0xc0dfbff8e7f8e738

def z762 : W := mkw 0x06b006a400000000 0x00d600d480000000 0x37ffc7fff8000006 0x06fff8ffff000000

def z763 : W := mkw 0x08200feda1090fd0 0xc10401fdb42121fa 0x100007ff000007c0 0x020000ffe00000f8

def z764 : W := mkw 0x2eb407ad05ed3780 0x65d680f5a0bda6f0 0x3ffc07ff07ff3fc1 0xe7ff80ffe0ffe7f8

def z765 : W := mkw 0x0162c3385b1bc629 0x002c58670b6378c5 0x55e1c738ff3f063e 0xaabc38e71fe7e0c7

def z766 : W := mkw 0x0e94010905ed0780 0x41d2802120bda0f0 0x3ffc00ff07ff07c1 0xe7ff801fe0ffe0f8

def z767 : W := mkw 0x67dfb00004f67000 0x2cfbf600009ece00 0x2ffc380007ff3801 0xe5ff870000ffe700

def z768 : W := mkw 0x114e985bd0785ada 0x0229d30b7a0f0b5b 0xfb1ff8fff8f8ffff 0x7f63ff1fff1f1fff

def z769 : W := mkw 0x61dff0000276f000 0x2c3bfe00004ede00 0xadfff800073ff801 0xb5bfff0000e7ff00

def z770 : W := mkw 0xf7fbbef6f4802000 0x1eff77dede900400 0x37fffffff8c03806 0x46ffffffff180700

def z771 : W := mkw 0x0162c3280b1bc620 0x002c5865016378c4 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z772 : W := mkw 0x010e100900785ada 0x0021c201200f0b5b 0xfb1e38ff00f8fff9 0x7f63c71fe01f1fff

def z773 : W := mkw 0x0e004dc08f808d70 0x01c009b811f011ae 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z774 : W := mkw 0x67dff48406f6f000 0x2cfbfe9080dede00 0xaffff8c707fff801 0xf5ffff18e0ffff00

def z775 : W := mkw 0x18200fffe9090ffa 0xc30401fffd2121ff 0x500007fff80007fe 0x0a0000ffff0000ff

def z776 : W := mkw 0xf69d3cc7a4e438d2 0x3ed3a798f49c871a 0x021c38c700c039c0 0x40438718e0180738

def z777 : W := mkw 0x2ef1e7a43f87a521 0xc5de3cf487f0f4a4 0x04e1c7003f070002 0x809c38e007e0e000

def z778 : W := mkw 0x0eb407ad05ed0780 0x41d680f5a0bda0f0 0x07fc07ff07ff01c0 0xe0ff80ffe0ffe038

def z779 : W := mkw 0x0eb007ac05890700 0x01d600f580b120e0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z780 : W := mkw 0x012243384b19c628 0x00244867096338c5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z781 : W := mkw 0x6fdff48026f6f100 0xadfbfe9004dede20 0xaffff80007fff801 0xf5ffff0000ffff00

def z782 : W := mkw 0xe7dff00036f6f000 0x3cfbfe0006dede00 0xaffff8003ffff803 0xf5ffff0007ffff00

def z783 : W := mkw 0xd16ad33a5b1bc629 0x1a2d5a674b6378c5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z784 : W := mkw 0xf14bf852f212f85a 0x3e297f0a5e425f0b 0xc003f800f800f83e 0x18007f001f001f07

def z785 : W := mkw 0xdffbbef6f4840100 0x5bff77dede908020 0x37fffffff8000006 0x06ffffffff000000

def z786 : W := mkw 0xd7fbbef6f000085a 0x1aff77dede00010b 0x77fffffff800003e 0x0effffffff000007

def z787 : W := mkw 0x0eb406ad04ed0380 0x41d680d5a09da070 0x2ffc00ff07ff01c1 0xe5ff801fe0ffe038

def z788 : W := mkw 0x47fbbee4a0000000 0x08ff77dc94000000 0x37fffffff8000006 0x06ffffffff000000

def z789 : W := mkw 0x0e012dc0a9000d70 0x81c025b8152001ae 0xfe03ffc0f8c0ffff 0x5fc07ff81f181fff

def z790 : W := mkw 0x07ded00006f6d000 0x00fbda0000deda00 0xaffff80007fff801 0xf5ffff0000ffff00

def z791 : W := mkw 0x110e185bc0785ada 0x0221c30b780f0b5b 0xcb1c38ff00f8fff9 0x7963871fe01f1fff

def z792 : W := mkw 0xd6b93ef6f0000000 0x1ad727dede000000 0x361ffffff8000006 0x06c3ffffff000000

def z793 : W := mkw 0xd6997dceab1bc629 0x1ad32fb9d56378c5 0xca1c38c7073fc639 0xb9438718e0e7f8c7

def z794 : W := mkw 0x6fdff48006f6f100 0x2dfbfe9000dede20 0xaffff8c007fff9c1 0xf5ffff1800ffff38

def z795 : W := mkw 0x67dff00006f6f000 0x2cfbfe0000dede00 0x8ce3f80007fff801 0xf19c7f0000ffff00

def z796 : W := mkw 0x2143e0000212e000 0x04287c0000425c00 0xade3f800073ff801 0xb5bc7f0000e7ff00

def z797 : W := mkw 0x176bbef2f0000000 0x02ed77de5e000000 0x37fffffff8000006 0x06ffffffff000000

def z798 : W := mkw 0x280049408f80ad70 0x8500092811f015ae 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z799 : W := mkw 0xd6f9bee6b0000000 0x1adf37dcd6000000 0x37fdffff38000002 0x06ffbfffe7000000

def z800 : W := mkw 0x100c185bc0785ada 0x0201830b780f0b5b 0xda1c38ffc0f8fffd 0x7b43871ff81f1fff

def z801 : W := mkw 0xd7fbbef6f0000000 0x1aff77dede000000 0x15fdc7fff8000006 0x02bfb8ffff000000

def z802 : W := mkw 0xd7fa96b650000000 0x1aff52d6ca000000 0x37ffc7fff8000006 0x06fff8ffff000000

def z803 : W := mkw 0x1fba1ff6c5955d5a 0x43f743fed8b2abab 0xc4e23f00c707f83c 0x989c47e018e0ff07

def z804 : W := mkw 0x116ad33a5b1bc629 0x022d5a674b6378c5 0xfdffc73fff3fc63f 0xbfbff8e7ffe7f8c7

def z805 : W := mkw 0x61ded00006f6f000 0x2c3bda0000dede00 0xabfe380007fff801 0xf57fc70000ffff00

def z806 : W := mkw 0xeef1e7a43f86a520 0xbdde3cf487f0d4a4 0x04e1c7003f070002 0x809c38e007e0e000

def z807 : W := mkw 0xf9fad3365f80ad70 0x9f3f5a66cbf015ae 0xc9fc003f07c0fff9 0xd93f8007e0f81fff

def z808 : W := mkw 0x2f63aef8f49b6b59 0x85ec75df1e936d6b 0x03e038f800ff39c0 0x607c071f001fe738

def z809 : W := mkw 0x67dff00006f6f000 0x2cfbfe0000dede00 0x8bfc380007fff801 0xf17f870000ffff00

def z810 : W := mkw 0x2e0161000f80ad70 0x85c02c2001f015ae 0xfe03ff00ffc0ffff 0xdfc07fe01ff81fff

def z811 : W := mkw 0xd16bbef6f0000000 0x1a2d77dede000000 0x331ffffff8000006 0x0663ffffff000000

def z812 : W := mkw 0xd7fbbef6f0105000 0x1aff77dede020a00 0xb7fffffff800f806 0x16ffffffff001f00

def z813 : W := mkw 0x514e985bc07a5ada 0x2a29d30b780f4b5b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z814 : W := mkw 0x6fdff48406f6f100 0x6dfbfe9080dede20 0xaffff80007fff801 0xf5ffff0000ffff00

def z815 : W := mkw 0x0eb407ad05ed0780 0x41d680f5a0bda0f0 0xfffe07ffc7ffc7fd 0xffffc0fff8fff8ff

def z816 : W := mkw 0x000441090b7fc6a9 0x40008821216ff8d5 0xc8000000073fc639 0xb900000000e7f8c7

def z817 : W := mkw 0x016ad3385b1bc629 0x002d5a670b6378c5 0xffffff38ff3fc63f 0xbfffffe71fe7f8c7

def z818 : W := mkw 0x0060c3385b1bc629 0x000c18670b6378c5 0xdce1c738ff3fc63f 0xbb9c38e71fe7f8c7

def z819 : W := mkw 0x0142c1184b1ac628 0x00285823096358c5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z820 : W := mkw 0x67dbf0000692e000 0x0cfb7e0000d25c00 0xaffff80007fff801 0xf5ffff0000ffff00

def z821 : W := mkw 0xf7dff00606f6f000 0x3efbfe00c0dede00 0xaffff80707fff801 0xf5ffff00e0ffff00

def z822 : W := mkw 0x114e985bc0785ada 0x0229d30b780f0b5b 0xfffff8ffc0f8fffd 0x7fffff1ff81f1fff

def z823 : W := mkw 0x67dbf0000696f000 0x2cfb7e0000d2de00 0xade3f800073ff801 0xb5bc7f0000e7ff00

def z824 : W := mkw 0x0162c3395b1bc6a9 0x002c58672b6378d5 0xfde3c7ffff3fc7ff 0xbfbc78ffffe7f8ff

def z825 : W := mkw 0x3e9d3cc7a4e439d2 0xc7d3a798f49c873a 0x021c38c700c039c0 0x40438718e0180738

def z826 : W := mkw 0x0162c33d5b1bc6a9 0x402c5867ab6378d5 0xfde3c73fff3fc63f 0xbfbc78e7ffe7f8c7

def z827 : W := mkw 0x26016cc0a680a850 0x04c02d9814d0150a 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z828 : W := mkw 0x0eb406a504e40180 0x41d680d4a09c8030 0x3ffc07ff07ff01c1 0xe7ff80ffe0ffe038

def z829 : W := mkw 0x8eb407ad35ed0780 0x51d680f5a6bda0f0 0x3ffc07ff3fff07c3 0xe7ff80ffe7ffe0f8

def z830 : W := mkw 0x6e916dc0af84ad70 0xadd22db815f095ae 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z831 : W := mkw 0x0eb407ad05ed0780 0x41d680f5a0bda0f0 0x3fffc7ffffff07c7 0xe7fff8ffffffe0f8

def z832 : W := mkw 0x2e916dc0af84ad70 0x85d22db815f095ae 0xfee3ffc0ffc7ffff 0xdfdc7ff81ff8ffff

def z833 : W := mkw 0x90200ffff9090efb 0x120401ffff2121df 0x500007fff80007fe 0x0a0000ffff0000ff

def z834 : W := mkw 0xd7fbbef6f0125000 0x3aff77dede024a00 0x37fffffff8000006 0x06ffffffff000000

def z835 : W := mkw 0x67dff00006e4a000 0x0cfbfe0000dc9400 0xaffff80007fff801 0xf5ffff0000ffff00

def z836 : W := mkw 0x07f3aef4f0000000 0x00fe75de9e000000 0x37fffffff8000006 0x06ffffffff000000

def z837 : W := mkw 0xb0244ef6f6f6f000 0x360489dededede00 0x980007fffffff807 0xf30000ffffffff00

def z838 : W := mkw 0x66d5e00006f6f000 0x2cdabc0000dede00 0xaee3f80007fff801 0xf5dc7f0000ffff00

def z839 : W := mkw 0x0eb527ad05ed0780 0x41d6a4f5a0bda0f0 0x3fffffff07ff07c1 0xe7ffffffe0ffe0f8

def z840 : W := mkw 0x114e985bd07a5adb 0x0229d30b7a0f4b5b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z841 : W := mkw 0xd7fbbef6f0000000 0x1aff77dede000000 0x07fdffff38000002 0x00ffbfffe7000000

def z842 : W := mkw 0xd7fbbef6f0030001 0x1aff77dede006000 0x37fffffff8070006 0x06ffffffff00e000

def z843 : W := mkw 0xbe016dc6af80ad70 0x97c02db8d5f015ae 0xfe03ffc7ffc0ffff 0xdfc07ff8fff81fff

def z844 : W := mkw 0x280441090feda7a0 0xc500882121fdb4f4 0x0800000007ff07c1 0xe100000000ffe0f8

def z845 : W := mkw 0x77dff01246f6f00a 0x2efbfe0248dede01 0xaffff80007fff801 0xf5ffff0000ffff00

def z846 : W := mkw 0x2eb167a42f80a520 0x85d62cf485f014a4 0x04e1c7003f000002 0x809c38e007e00000

def z847 : W := mkw 0x57fbba72d0000000 0x0aff774e5a000000 0x37fffffff8000006 0x06ffffffff000000

def z848 : W := mkw 0x0e2407a905e90780 0x01c480f520bd20f0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z849 : W := mkw 0x0004000900680280 0x00008001200d0050 0x3ffc00ff07ff07c1 0xe7ff801fe0ffe0f8

def z850 : W := mkw 0x110a1852c010585a 0x0221430a58020b0b 0xfb1e38ffc0c0fffd 0x5f63c71ff8181fff

def z851 : W := mkw 0x20b56a6daa6daaf0 0xc416ad4db54db55e 0xc1fff83ff83ff83e 0x383fff07ff07ff07

def z852 : W := mkw 0x0eb527ad25ed0780 0x41d6a4f5a4bda0f0 0x3ffdc7ff3fff07c3 0xe7ffb8ffe7ffe0f8

def z853 : W := mkw 0xc6f1aee4b0000000 0x18de35dc96000000 0x37fffffff8000006 0x06ffffffff000000

def z854 : W := mkw 0x0060c3385b0b8629 0x000c18670b6170c5 0x7de1c738ff3f063f 0xafbc38e71fe7e0c7

def z855 : W := mkw 0x06b406ad04ec0280 0x00d680d5a09d8050 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z856 : W := mkw 0x67dfb00004e43000 0x2cfbf600009c8600 0x2ffff80007ff3801 0xe5ffff0000ffe700

def z857 : W := mkw 0xd7fbbef6f0104000 0x1aff77dede020800 0xbffffffff838c007 0x37ffffffff071800

def z858 : W := mkw 0x280441090fffeff9 0xc500882121fffdff 0xc800000007fffff9 0xf900000000ffffff

def z859 : W := mkw 0x116e923b5078528a 0x022dd2476a0f0a51 0x01fc003f00380000 0x203f8007e0070000

def z860 : W := mkw 0xceb527ad25ed0780 0x59d6a4f5a4bda0f0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z861 : W := mkw 0x0162c3385b098620 0x002c58670b6130c4 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z862 : W := mkw 0xd79b3cd6e0000000 0x1af3679adc000000 0x371ffffff8000006 0x06e3ffffff000000

def z863 : W := mkw 0xd7fbbef6f0000000 0x1aff77dede000000 0x05ffff3ff8000006 0x00bfffe7ff000000

def z864 : W := mkw 0x00200b78d9090e79 0x0004016f1b2121cf 0x500007f8f80007fe 0x0a0000ff1f0000ff

def z865 : W := mkw 0x082407ad01690780 0x410480f5a02d20f0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z866 : W := mkw 0x0e94048d04ec0380 0x41d28091a09d8070 0x3ffc00ff07ff07c1 0xe7ff801fe0ffe0f8

def z867 : W := mkw 0x00200b78f9090e79 0x8004016f1f2121cf 0x50000738f800063e 0x0a0000e71f0000c7

def z868 : W := mkw 0x0eb407ad05ed0780 0x41d680f5a0bda0f0 0xbffe3fff07ffffc1 0xf7ffc7ffe0fffff8

def z869 : W := mkw 0xd7fbbef6f0001852 0x1aff77dede00030a 0x37fffffff8003806 0x06ffffffff000700

def z870 : W := mkw 0x67dff0000ef6f020 0x2cfbfe0001dede04 0xeffff800fffff83f 0xfdffff001fffff07

def z871 : W := mkw 0x51fe923b507f528b 0x2a3fd2476a0fea51 0x01fc003f003f0000 0x203f8007e007e000

def z872 : W := mkw 0x67dff00106f6f080 0x2cfbfe0020dede10 0xaffff8c707fff9c1 0xf5ffff18e0ffff38

def z873 : W := mkw 0xee916dc4af80ad70 0x9dd22db895f015ae 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z874 : W := mkw 0xf14bf852fa12e879 0x9e297f0a5f425d0f 0xc003f800f800f83e 0x18007f001f001f07

def z875 : W := mkw 0x280441090ffefffa 0xa500882121ffdfff 0xc800000007fffff9 0xf900000000ffffff

def z876 : W := mkw 0x714bf852da12f87b 0x2e297f0a5b425f0f 0xc003f800f800f83e 0x18007f001f001f07

def z877 : W := mkw 0x000041000b008420 0x0000082001601084 0xfde3c700ff3fc63f 0xbfbc78e01fe7f8c7

def z878 : W := mkw 0xd1fa9ef6f0000000 0x1a3f53dede000000 0x35ffc7fff8000006 0x06bff8ffff000000

def z879 : W := mkw 0xfe9d3cc7a4e429d0 0xdfd3a798f49c853a 0x021c38c700c039c0 0x40438718e0180738

def z880 : W := mkw 0x714bf852ea12f87a 0xae297f0a5d425f0f 0xc003f800f800f83e 0x18007f001f001f07

def z881 : W := mkw 0x0eb407a405e40500 0x01d680f480bc80a0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z882 : W := mkw 0x47fbb6b450000000 0x08ff76d68a000000 0x37fffffff8000006 0x06ffffffff000000

def z883 : W := mkw 0x616bf3385b1bf629 0x2c2d7e670b637ec5 0xd003ff38f800fe3e 0x1a007fe71f001fc7

def z884 : W := mkw 0x98200ffff1090fda 0x530401fffe2121fb 0x500007fff80007fe 0x0a0000ffff0000ff

def z885 : W := mkw 0xd7fbbef6f4840000 0x1aff77dede908000 0x37ffffffff070006 0x86ffffffffe0e000

def z886 : W := mkw 0x2e916dc0af80ad70 0x85d22db815f015ae 0xffffffc0ffc0ffff 0xdffffff81ff81fff

def z887 : W := mkw 0x01060859c0784ad8 0x0020c10b380f095b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z888 : W := mkw 0x0eb407ad0ded07a9 0x41d680f5a1bda0f5 0x7ffc07ff07ff07f9 0xefff80ffe0ffe0ff

def z889 : W := mkw 0x116ad33a5b1bd62b 0x022d5a674b637ac5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z890 : W := mkw 0x6ef1e7a41f87a521 0x6dde3cf483f0f4a4 0x04e1c7003f070002 0x809c38e007e0e000

def z891 : W := mkw 0xfe9d3cc6a4e43950 0xbfd3a798d49c872a 0x021c38c700c039c0 0x40438718e0180738

def z892 : W := mkw 0x67dff00506f6f080 0x6cfbfe00a0dede10 0xaffff80707fff801 0xf5ffff00e0ffff00

def z893 : W := mkw 0x274ff00006f2f000 0x04e9fe0000de5e00 0xaffff80007fff801 0xf5ffff0000ffff00

def z894 : W := mkw 0xd7fbbef6f0000850 0x1aff77dede00010a 0xf7fffffff800f83e 0x1effffffff001f07

def z895 : W := mkw 0x6ef1e7a42f87a520 0xedde3cf485f0f4a4 0x04e1c7003f070002 0x809c38e007e0e000

def z896 : W := mkw 0x0142c0000212c000 0x0028580000425800 0xafe3f80007fff801 0xf5fc7f0000ffff00

def z897 : W := mkw 0x0694000004e40000 0x00d28000009c8000 0xaffe380007fff801 0xf5ffc70000ffff00

def z898 : W := mkw 0x214ed00006f6f000 0x2429da0000dede00 0xaffff80007fff801 0xf5ffff0000ffff00

def z899 : W := mkw 0xd7fbbef6f0000000 0x1aff77dede000000 0x3ffffffff8c007c7 0x47ffffffff1800f8

def z900 : W := mkw 0x0162c3385b1bc629 0x002c58670b6378c5 0xffffc7ffff3fc63f 0xbffff8ffffe7f8c7

def z901 : W := mkw 0x0162c3385b1bc629 0x002c58670b6378c5 0xcce3c700ff3fc63f 0xb99c78e01fe7f8c7

def z902 : W := mkw 0x2e0165800f80a520 0x05c02cb001f014a4 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z903 : W := mkw 0x67dff01046f6f008 0x2cfbfe0208dede01 0xeffff800c7fff83d 0xfdffff0018ffff07

def z904 : W := mkw 0xd1fe923f507b528b 0x1a3fd247ea0f6a51 0x01fc003f003f0000 0x203f8007e007e000

def z905 : W := mkw 0xd6f1aef6f0000000 0x1ade35dede000000 0x37fdc7fff8000006 0x06ffb8ffff000000

def z906 : W := mkw 0x2e016dc0af85ad70 0xc5c02db815f0b5ae 0xfe03ffc0ffc7ffff 0xdfc07ff81ff8ffff

def z907 : W := mkw 0x61dff00006f6f000 0x2c3bfe0000dede00 0x89fff80007fff801 0xf13fff0000ffff00

def z908 : W := mkw 0x910e185bf0785ada 0x1221c30b7e0f0b5b 0xfb1e38fff8f8ffff 0x7f63c71fff1f1fff

def z909 : W := mkw 0x0000084080000850 0x000001081000010a 0xfb1e38ffc0c0fffd 0x5f63c71ff8181fff

def z910 : W := mkw 0x0162c3385b1bc629 0x002c58670b6378c5 0xffe3ff38fffffe3f 0xfffc7fe71fffffc7

def z911 : W := mkw 0x1162c33b5b1bc6ab 0x022c58676b6378d5 0xfde3c73fff3fc63f 0xbfbc78e7ffe7f8c7

def z912 : W := mkw 0x2e016dc0af80ad70 0x85c02db815f015ae 0xd203ffc0f8c0fffe 0x5a407ff81f181fff

def z913 : W := mkw 0x6fdff00106f6f180 0x6dfbfe0020dede30 0xaffff80007fff9c1 0xf5ffff0000ffff38

def z914 : W := mkw 0x2e012cc0a4802950 0x85c025981490052a 0xfe03ffc0f8c0ffff 0x5fc07ff81f181fff

def z915 : W := mkw 0x010e100000705000 0x0021c200000e0a00 0xaffe380007fff801 0xf5ffc70000ffff00

def z916 : W := mkw 0x77dff00306f6f082 0x2efbfe0060dede10 0xaffff80707fff801 0xf5ffff00e0ffff00

def z917 : W := mkw 0xc7f3a6b470000000 0x18fe74d68e000000 0x37ffc7fff8000006 0x06fff8ffff000000

def z918 : W := mkw 0x08b407ad016d0780 0x411680f5a02da0f0 0x3dfc07ff073f07c1 0xa7bf80ffe0e7e0f8

def z919 : W := mkw 0x67dff00006f6f000 0x2cfbfe0000dede00 0xbffff8c007ffffc1 0xf7ffff1800fffff8

def z920 : W := mkw 0x67dff00006f6f000 0x2cfbfe0000dede00 0xbffff8ff07fff801 0xf7ffff1fe0ffff00

def z921 : W := mkw 0x20016940ab00ac70 0x84002d281560158e 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z922 : W := mkw 0xd1fa923650000000 0x1a3f5246ca000000 0x05fdc73f38000002 0x00bfb8e7e7000000

def z923 : W := mkw 0x2695200004e42000 0x04d2a400009c8400 0x2ffc380007ff3801 0xe5ff870000ffe700

def z924 : W := mkw 0xdffbbef6f0000950 0x9bff77dede00012a 0x37fffffff80001c6 0x06ffffffff000038

def z925 : W := mkw 0x972b3ef6f0000000 0x12e567dede000000 0x371ffffff8000006 0x06e3ffffff000000

def z926 : W := mkw 0x0162c2305a12c029 0x002c58460b425805 0xfde3c738ff3fc03f 0xbfbc78e71fe7f807

def z927 : W := mkw 0xd1fe923f507d528a 0x5a3fd247ea0faa51 0x01fc003f003f0000 0x203f8007e007e000

def z928 : W := mkw 0x110a185bc0080ada 0x0221430b7801015b 0xfb1e38ffc0c0fffd 0x5f63c71ff8181fff

def z929 : W := mkw 0xd7fbbef6f0000000 0x1aff77dede000000 0xfffffffff800c63f 0x1fffffffff0018c7

def z930 : W := mkw 0x27d7e00006f6e000 0x04fafc0000dedc00 0xaffff80007fff801 0xf5ffff0000ffff00

def z931 : W := mkw 0x97f28ef6f0000000 0x12fe51dede000000 0x37ffc7fff8000006 0x06fff8ffff000000

def z932 : W := mkw 0x200441090ffffefb 0x2400882121ffffdf 0xc800000007fffff9 0xf900000000ffffff

def z933 : W := mkw 0x0eb407ad1ded07a1 0x41d680f5a3bda0f4 0x3ffc07ff3fff07c3 0xe7ff80ffe7ffe0f8

def z934 : W := mkw 0x0162c3201b13c421 0x002c586403627884 0xfde3c700ff3fc63f 0xbfbc78e01fe7f8c7

def z935 : W := mkw 0x06b4022d04ed0280 0x40d68045a09da050 0x3ffc00ff07ff07c1 0xe7ff801fe0ffe0f8

def z936 : W := mkw 0x6eb527ad05ed2780 0x6dd6a4f5a0bda4f0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z937 : W := mkw 0x06b407ad01690680 0x00d680f5a02d20d0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z938 : W := mkw 0x100c184b80785ada 0x02018309700f0b5b 0xfb1c38ff00f8fff9 0x7f63871fe01f1fff

def z939 : W := mkw 0xd7fbb6b670000000 0x1aff76d6ce000000 0x27ffff3f38000002 0x04ffffe7e7000000

def z940 : W := mkw 0x26016cc0aa00a870 0x84c02d981540150e 0xfe03ffc0f8c0ffff 0x5fc07ff81f181fff

def z941 : W := mkw 0x0162c3305b13c429 0x002c58660b627885 0xede3c700ff3fc03f 0xbdbc78e01fe7f807

def z942 : W := mkw 0x67dff0001ef6f021 0x2cfbfe0003dede04 0xaffff8003ffff803 0xf5ffff0007ffff00

def z943 : W := mkw 0x67dff0002ef6f020 0xacfbfe0005dede04 0xaffff8003ffff803 0xf5ffff0007ffff00

def z944 : W := mkw 0x2e916dc4af80ad70 0x85d22db895f015ae 0xfe1fffc7ffc0ffff 0xdfc3fff8fff81fff

def z945 : W := mkw 0x28016dc0af80ad70 0x85002db815f015ae 0xd803ffc0ffc0ffff 0xdb007ff81ff81fff

def z946 : W := mkw 0x2162c3385b1bf629 0x242c58670b637ec5 0xfde3c738ff3ffe3f 0xbfbc78e71fe7ffc7

def z947 : W := mkw 0xd7fbb23650000000 0x1aff7646ca000000 0x37ffff3ff8000006 0x06ffffe7ff000000

def z948 : W := mkw 0x67dff00006f6f000 0x2cfbfe0000dede00 0x85fff800073ff800 0xb0bfff0000e7ff00

def z949 : W := mkw 0xf7fbbef6f0003000 0x3eff77dede000600 0x37fffffff8003806 0x06ffffffff000700

def z950 : W := mkw 0x67dff01046f6f000 0x2cfbfe0208dede00 0xbffff838c7fff805 0xf7ffff0718ffff00

def z951 : W := mkw 0xd74bbcd2f0000000 0x1ae9779a5e000000 0x371ffffff8000006 0x06e3ffffff000000

def z952 : W := mkw 0x18200fffd9090ffb 0x430401fffb2121ff 0x500007fff80007fe 0x0a0000ffff0000ff

def z953 : W := mkw 0x679f300004f47000 0x2cf3e600009e8e00 0xaffe380007fff801 0xf5ffc70000ffff00

def z954 : W := mkw 0x06b126a420000000 0x00d624d484000000 0x37fdc7ff38000002 0x06ffb8ffe7000000

def z955 : W := mkw 0x06052cc9a0785ada 0x00c0a599340f0b5b 0xfe03ffc0f8f8ffff 0x7fc07ff81f1f1fff

def z956 : W := mkw 0x10200b7bc1090eda 0x0204016f782121db 0x500007ffc00007fc 0x0a0000fff80000ff

def z957 : W := mkw 0xd7fbbef6f0000000 0x1aff77dede000000 0xbffffffff8c0f807 0x57ffffffff181f00

def z958 : W := mkw 0x000441090b7bd6ab 0x00008821216f7ad5 0xc8000000073fc639 0xb900000000e7f8c7

def z959 : W := mkw 0x67dff48026f6f000 0x2cfbfe9004dede00 0xafffff003ffff803 0xf5ffffe007ffff00

def z960 : W := mkw 0xe7dff48426f6f000 0x3cfbfe9084dede00 0xaffff80007fff801 0xf5ffff0000ffff00

def z961 : W := mkw 0x2e016dc0af83ad71 0x85c02db815f075ae 0xfe03ffc0ffc7ffff 0xdfc07ff81ff8ffff

def z962 : W := mkw 0x110e185bc07b5adb 0x0221c30b780f6b5b 0xfb1e38ffc0fffffd 0x7f63c71ff81fffff

def z963 : W := mkw 0x66ddf00006e6b000 0x2cdbbe0000dcd600 0x2ffdf80007ff3801 0xe5ffbf0000ffe700

def z964 : W := mkw 0x669d700006e4b000 0x2cd3ae0000dc9600 0xaffff80007fff801 0xf5ffff0000ffff00

def z965 : W := mkw 0x002043280b1bc629 0x00040865016378c5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z966 : W := mkw 0xd7fbbef6f0000000 0x1aff77dede000000 0x121ffffff8000006 0x0243ffffff000000

def z967 : W := mkw 0x614ff0000272f000 0x2c29fe00004e5e00 0xaffff80007fff801 0xf5ffff0000ffff00

def z968 : W := mkw 0x110a185ac0184a58 0x0221430b5803094b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z969 : W := mkw 0x0142c1105b12c429 0x002858220b625885 0xfde3c700ff3fc63f 0xbfbc78e01fe7f8c7

def z970 : W := mkw 0xd6f9bef6f0000000 0x1adf37dede000000 0x16fdfffff8000006 0x02dfbfffff000000

def z971 : W := mkw 0x06016dc0ab008c70 0x00c02db81560118e 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z972 : W := mkw 0x06f086a410000000 0x00de10d482000000 0x37fdc7ff38000002 0x06ffb8ffe7000000

def z973 : W := mkw 0x080441090fffdffb 0x4100882121fffbff 0xc800000007fffff9 0xf900000000ffffff

def z974 : W := mkw 0x67dff01056f6f009 0x2cfbfe020adede01 0xaffff80007fff801 0xf5ffff0000ffff00

def z975 : W := mkw 0x67dff00006f6f000 0x2cfbfe0000dede00 0x07fdf80007ff3800 0xe0ffbf0000ffe700

def z976 : W := mkw 0x314bf852fa12f87b 0x86297f0a5f425f0f 0xc003f800f800f83e 0x18007f001f001f07

def z977 : W := mkw 0xeef1e7a43f83a521 0x9dde3cf487f074a4 0x04e1c7003f070002 0x809c38e007e0e000

def z978 : W := mkw 0x110e185bc0680ad0 0x0221c30b780d015a 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z979 : W := mkw 0x08200ffdf9090ff9 0xc10401ffbf2121ff 0x500007fff80007fe 0x0a0000ffff0000ff

def z980 : W := mkw 0x110a1852c0000000 0x0221430a58000000 0x371ffffff8000006 0x06e3ffffff000000

def z981 : W := mkw 0x0162c3385b1bc629 0x002c58670b6378c5 0xc5e3c738ff3fc03e 0xb8bc78e71fe7f807

def z982 : W := mkw 0xd1fe923f507e528a 0x3a3fd247ea0fca51 0x01fc003f003f0000 0x203f8007e007e000

def z983 : W := mkw 0x280441090ffff7a9 0x6500882121fffef5 0xc800000007fffff9 0xf900000000ffffff

def z984 : W := mkw 0x260169408f80ac70 0x04c02d2811f0158e 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z985 : W := mkw 0x0000084080000850 0x000001081000010a 0xfe03ffc0f8c0ffff 0x5fc07ff81f181fff

def z986 : W := mkw 0x96b12ef6f0000000 0x12d625dede000000 0x37fffffff8000006 0x06ffffffff000000

def z987 : W := mkw 0x77dff01246f6f000 0x2efbfe0248dede00 0xaffff83f07fff801 0xf5ffff07e0ffff00

def z988 : W := mkw 0x0142c1080b1bc629 0x00285821016378c5 0xfde3c700ff3fc63f 0xbfbc78e01fe7f8c7

def z989 : W := mkw 0x2e916dc4af84ad70 0xc5d22db895f095ae 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z990 : W := mkw 0x28016940af80ad70 0x85002d2815f015ae 0xfc03ff00ffc0ffff 0xdf807fe01ff81fff

def z991 : W := mkw 0x67dff00006f6f000 0x2cfbfe0000dede00 0xbfffff00fffff807 0xf7ffffe01fffff00

def z992 : W := mkw 0x416ad3385b1bd629 0x282d5a670b637ac5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z993 : W := mkw 0xf14bf852fa12f870 0xbe297f0a5f425f0e 0xc003f800f800f83e 0x18007f001f001f07

def z994 : W := mkw 0x08004dc0ab008d70 0x810009b8156011ae 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z995 : W := mkw 0xf7fbbef6f4842000 0x3eff77dede908400 0x37fffffff8000006 0x06ffffffff000000

def z996 : W := mkw 0xd16bba72f0000000 0x1a2d774e5e000000 0x37fffffff8000006 0x06ffffffff000000

def z997 : W := mkw 0x0eb407ad05ed0780 0x41d680f5a0bda0f0 0x0bfc00ff07ff07c1 0xe17f801fe0ffe0f8

def z998 : W := mkw 0x10200b7ad9090e7b 0x0204016f5b2121cf 0x50000738f800063e 0x0a0000e71f0000c7

def z999 : W := mkw 0xc7fbb6a430000000 0x18ff76d486000000 0x37ffffff38000002 0x06ffffffe7000000

def z1000 : W := mkw 0x0162c3385b1bc629 0x002c58670b6378c5 0xffe3c7f8ffffc7ff 0xfffc78ff1ffff8ff

def z1001 : W := mkw 0x01f2823450000000 0x003e50468a000000 0x35ffc73ff8000006 0x06bff8e7ff000000

def z1002 : W := mkw 0xd14bf852fa12d87b 0x1a297f0a5f425b0f 0xc003f800f800f83e 0x18007f001f001f07

def z1003 : W := mkw 0x47dfb00004f45000 0x08fbf600009e8a00 0xaffff80007fff801 0xf5ffff0000ffff00

def z1004 : W := mkw 0xd7fbbef6f0000850 0x1aff77dede00010a 0x77fffffff80007fe 0x0effffffff0000ff

def z1005 : W := mkw 0x08b407ad05ed0780 0x411680f5a0bda0f0 0x19fc07ff07ff07c1 0xe33f80ffe0ffe0f8

def z1006 : W := mkw 0x2747e00006f6f000 0x24e8fc0000dede00 0xafe3f80007fff801 0xf5fc7f0000ffff00

def z1007 : W := mkw 0xf7fbbef6f0002850 0x9eff77dede00050a 0x37fffffff8003806 0x06ffffffff000700

def z1008 : W := mkw 0x0162833859090629 0x002c50670b2120c5 0x7de3c738ff3f063f 0xafbc78e71fe7e0c7

def z1009 : W := mkw 0x110e185bc0785ada 0x0221c30b780f0b5b 0xfffe38ffc7fffffd 0xffffc71ff8ffffff

def z1010 : W := mkw 0x67dff01056f6f000 0x2cfbfe020adede00 0xaffff800fffff807 0xf5ffff001fffff00

def z1011 : W := mkw 0x2eb527ad25ed2780 0xc5d6a4f5a4bda4f0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z1012 : W := mkw 0x260160000680a000 0x04c02c0000d01400 0xafe3f80007fff801 0xf5fc7f0000ffff00

def z1013 : W := mkw 0x674bf0000692f000 0x2ce97e0000d25e00 0xafe3f80007fff801 0xf5fc7f0000ffff00

def z1014 : W := mkw 0xfffbbef6f4802100 0x9fff77dede900420 0x37fffffff8000006 0x06ffffffff000000

def z1015 : W := mkw 0x110e185bc0785ada 0x0221c30b780f0b5b 0xff1ffffff8f8ffff 0x7fe3ffffff1f1fff

def z1016 : W := mkw 0x0162823050000000 0x002c50460a000000 0x37ffc7fff8000006 0x06fff8ffff000000

def z1017 : W := mkw 0xd7fbbef6f0060000 0x3aff77dede00c000 0x37fffffff8070006 0x06ffffffff00e000

def z1018 : W := mkw 0x0eb407ad2ded07a0 0xc1d680f5a5bda0f4 0x3ffc07ff3fff07c3 0xe7ff80ffe7ffe0f8

def z1019 : W := mkw 0x9162c33e5b1bc629 0x122c5867cb6378c5 0xfde3c73fff3fc63f 0xbfbc78e7ffe7f8c7

def z1020 : W := mkw 0x17fa9ef6d0000000 0x02ff53deda000000 0x37fffffff8000006 0x06ffffffff000000

def z1021 : W := mkw 0x279f700006f4f000 0x04f3ee0000de9e00 0xaffff80007fff801 0xf5ffff0000ffff00

def z1022 : W := mkw 0x0e012dc0a5800d50 0x01c025b814b001aa 0xfe03ffc0ffc0ffff 0xdfc07ff81ff81fff

def z1023 : W := mkw 0xc6f1a6a430000000 0x18de34d486000000 0x05fdc73f38000002 0x00bfb8e7e7000000

def z1024 : W := mkw 0x0162c238521ac208 0x002c58470a435841 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z1025 : W := mkw 0x67dff00006f6f000 0x2cfbfe0000dede00 0xfffff800c7fffe3d 0xffffff0018ffffc7

def z1026 : W := mkw 0x916a9ef6f0000000 0x122d53dede000000 0x37fffffff8000006 0x06ffffffff000000

def z1027 : W := mkw 0x080441090fed87a0 0x4100882121fdb0f4 0xc800000007ffc7f9 0xf900000000fff8ff

def z1028 : W := mkw 0x08200fed81090fd0 0x410401fdb02121fa 0x500007ffc00007fc 0x0a0000fff80000ff

def z1029 : W := mkw 0x080441090fef87a1 0x4100882121fdf0f4 0x0800000007ff07c1 0xe100000000ffe0f8

def z1030 : W := mkw 0x66d5e00006e6a000 0x2cdabc0000dcd400 0xaffff80007fff801 0xf5ffff0000ffff00

def z1031 : W := mkw 0x110e1853c06018d2 0x0221c30a780c031a 0xfb1e38ffc0c0fffd 0x5f63c71ff8181fff

def z1032 : W := mkw 0x0eb007ad01090780 0x41d600f5a02120f0 0x3ffc07ff073f07c1 0xa7ff80ffe0e7e0f8

def z1033 : W := mkw 0x67dff0000ef6f029 0x2cfbfe0001dede05 0xeffff80007fff839 0xfdffff0000ffff07

def z1034 : W := mkw 0x2e016dc0af80ad70 0x85c02db815f015ae 0xcc03ff00ffc0ffff 0xd9807fe01ff81fff

def z1035 : W := mkw 0x98200ffff9090ff0 0xd30401ffff2121fe 0x500007fff80007fe 0x0a0000ffff0000ff

def z1036 : W := mkw 0x116a923250000000 0x022d52464a000000 0x35ffc73ff8000006 0x06bff8e7ff000000

def z1037 : W := mkw 0x6ebd37ad05ed3780 0x6dd7a6f5a0bda6f0 0x121c3fff00c03fc0 0x424387ffe01807f8

def z1038 : W := mkw 0x41fe923d507f5289 0x683fd247aa0fea51 0x01fc003f003f0000 0x203f8007e007e000

def z1039 : W := mkw 0xd7fbbef6f0000850 0x1aff77dede00010a 0x37fffffff8c039c6 0x46ffffffff180738

def z1040 : W := mkw 0x2e016dc0af80ad70 0x85c02db815f015ae 0xffe3ffc0ffffffff 0xfffc7ff81fffffff

def z1041 : W := mkw 0xd1fbba76f0000000 0x1a3f774ede000000 0x35ffff3ff8000006 0x06bfffe7ff000000

def z1042 : W := mkw 0x280441090ffdfffa 0xc500882121ffbfff 0xc800000007fffff9 0xf900000000ffffff

def z1043 : W := mkw 0x0004084980785ada 0x00008109300f0b5b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z1044 : W := mkw 0x2695600006f6f000 0x24d2ac0000dede00 0xaffff80007fff801 0xf5ffff0000ffff00

def z1045 : W := mkw 0x000441090b78defa 0x00008821216f1bdf 0xc800000007f8fff9 0xf900000000ff1fff

def z1046 : W := mkw 0x0060c3281b1bc629 0x000c1865036378c5 0xfce3c700ff3fc63f 0xbf9c78e01fe7f8c7

def z1047 : W := mkw 0xdffbbef6f4800100 0x1bff77dede900020 0x37fffffff8c001c6 0x46ffffffff180038

def z1048 : W := mkw 0xd7fbbef6f4800000 0x1aff77dede900000 0x3fffffffffc00007 0xc7fffffffff80000

def z1049 : W := mkw 0xeef1e7a43f85a520 0xddde3cf487f0b4a4 0x04e1c7003f070002 0x809c38e007e0e000

def z1050 : W := mkw 0xd14e985bd0785ada 0x1a29d30b7a0f0b5b 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z1051 : W := mkw 0x614ff00006f6f000 0x2c29fe0000dede00 0xade3f80007fff801 0xf5bc7f0000ffff00

def z1052 : W := mkw 0x18200ffbf9090ffb 0x830401ff7f2121ff 0x500007fff80007fe 0x0a0000ffff0000ff

def z1053 : W := mkw 0x069c100004e41000 0x00d38200009c8200 0x2ffc380007ff3801 0xe5ff870000ffe700

def z1054 : W := mkw 0x47de900004f65000 0x28fbd200009eca00 0xaffe380007fff801 0xf5ffc70000ffff00

def z1055 : W := mkw 0x0824032905ed0780 0x4104806520bda0f0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z1056 : W := mkw 0x114e985bc07a5ada 0x0229d30b780f4b5b 0xfbfe38ffc0fffffd 0x7f7fc71ff81fffff

def z1057 : W := mkw 0xd7fbbef6f0124000 0x1aff77dede024800 0x37fffffff83f0006 0x26ffffffff07e000

def z1058 : W := mkw 0xd7fbb6b670000000 0x1aff76d6ce000000 0x37fdc7ff38000002 0x06ffb8ffe7000000

def z1059 : W := mkw 0xd7fbbef6f010500a 0x1aff77dede020a01 0x37fffffff8000006 0x06ffffffff000000

def z1060 : W := mkw 0x0e94058905ec0780 0x01d280b120bd80f0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z1061 : W := mkw 0x010e101940785288 0x0021c203280f0a51 0xfb1e38ffc0f8fffd 0x7f63c71ff81f1fff

def z1062 : W := mkw 0x00b4032d016d0680 0x40168065a02da0d0 0x3ffc07ff07ff07c1 0xe7ff80ffe0ffe0f8

def z1063 : W := mkw 0xfffbbef6f4802950 0x9fff77dede90052a 0xfffffffff8c0ffff 0x5fffffffff181fff

def z1064 : W := mkw 0x0060c3281b0b8621 0x000c1865036170c4 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z1065 : W := mkw 0xd6b93ee6a0000000 0x1ad727dcd4000000 0x37fffffff8000006 0x06ffffffff000000

def z1066 : W := mkw 0x17bb3ef6e0000000 0x02f767dedc000000 0x37fffffff8000006 0x06ffffffff000000

def z1067 : W := mkw 0x279e500006f6f000 0x24f3ca0000dede00 0xaffe380007fff801 0xf5ffc70000ffff00

def z1068 : W := mkw 0x0962c3395b1bc7a9 0x412c58672b6378f5 0xfde3c738ff3fc7ff 0xbfbc78e71fe7f8ff

def z1069 : W := mkw 0x110e185bc0785ada 0x0221c30b780f0b5b 0xd21e38ffc0c0fffc 0x5a43c71ff8181fff

def z1070 : W := mkw 0x47dff0000272d000 0x08fbfe00004e5a00 0xaffff80007fff801 0xf5ffff0000ffff00

def z1071 : W := mkw 0x002043385b098629 0x000408670b6130c5 0xfde3c738ff3fc63f 0xbfbc78e71fe7f8c7

def z1072 : W := mkw 0x0eb407ad05ed0780 0x41d680f5a0bda0f0 0x15fc07ff073f07c0 0xa2bf80ffe0e7e0f8

def z1073 : W := mkw 0x11fe923f507f528b 0x423fd247ea0fea51 0x01fc003f003f0000 0x203f8007e007e000

def z1074 : W := mkw 0x18200fef81090fd2 0x430401fdf02121fa 0x100007ff000007c0 0x020000ffe00000f8

def z1075 : W := mkw 0x014ad0000212d000 0x00295a0000425a00 0xade3f800073ff801 0xb5bc7f0000e7ff00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z7,z3,z4,z5,z8])],[(0,[z0,z1,z2,z9,z10,z4,z5]),(0,[z0,z1,z2,z11,z3,z4,z5]),(0,[z0,z1,z12,z2,z3,z4,z5]),(0,[z13,z0,z2,z14,z3,z4,z5]),(0,[z13,z0,z1,z15,z3,z4,z5])],[(0,[z16,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z17]),(0,[z0,z18,z1,z2,z3,z4,z19]),(0,[z0,z1,z20,z2,z3,z21,z5])],[(0,[z22,z1,z23,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z24]),(0,[z25,z0,z1,z2,z3,z26,z5]),(0,[z0,z1,z2,z3,z4,z27,z28]),(0,[z0,z29,z1,z2,z3,z4,z5])],[(0,[z30,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z31,z3,z4,z5]),(0,[z0,z32,z1,z2,z3,z33,z5]),(0,[z0,z1,z2,z34,z3,z4,z5]),(0,[z0,z35,z2,z3,z36,z4,z5]),(0,[z0,z1,z2,z37,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z38]),(0,[z0,z1,z2,z39,z3,z4,z5])],[(0,[z0,z1,z2,z3,z40,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z41]),(0,[z42,z0,z1,z2,z3,z4,z5]),(0,[z43,z0,z1,z2,z3,z4,z44]),(0,[z13,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z45]),(0,[z46,z0,z1,z2,z3,z4,z38]),(0,[z0,z1,z2,z3,z4,z47,z5]),(0,[z0,z48,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z49,z4,z5])],[],[(0,[z0,z1,z50,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z51,z5,z19]),(0,[z0,z1,z2,z3,z52,z4,z5]),(0,[z53,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z54,z5]),(1,[z55,z22,z2,z3,z4,z5]),(0,[z55,z0,z22,z2,z3,z4,z5]),(0,[z0,z56,z1,z2,z3,z4,z5]),(0,[z57,z1,z2,z10,z3,z4,z5]),(0,[z0,z58,z1,z2,z3,z4,z5])],[(0,[z59,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z60,z3,z61,z5])],[(0,[z62,z0,z1,z2,z3,z4,z5]),(0,[z43,z0,z18,z1,z2,z3,z4]),(0,[z0,z2,z3,z36,z4,z63,z5])],[(0,[z64,z0,z1,z2,z3,z4,z65]),(0,[z0,z66,z1,z14,z3,z4,z5]),(0,[z0,z1,z67,z2,z3,z4,z5]),(0,[z68,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z69,z4,z5]),(0,[z0,z1,z2,z3,z4,z70,z5]),(0,[z0,z1,z2,z71,z3,z4,z72])],[(0,[z73,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z74]),(1,[z43,z1,z2,z3,z4,z65]),(0,[z0,z1,z2,z75,z3,z4,z5]),(0,[z0,z1,z76,z2,z3,z4,z5]),(0,[z77,z0,z1,z2,z3,z4,z5])],[(0,[z78,z0,z1,z2,z79,z4,z5]),(0,[z0,z1,z2,z3,z4,z80,z5]),(0,[z0,z81,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z82]),(0,[z46,z0,z1,z2,z15,z4,z5])],[(1,[z0,z83,z1,z2,z3,z5]),(0,[z84,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z85,z4,z5]),(0,[z0,z86,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z87,z5])],[(0,[z0,z1,z23,z2,z3,z4,z5]),(0,[z88,z0,z1,z2,z10,z3,z4]),(0,[z0,z1,z2,z3,z4,z89,z5]),(0,[z0,z1,z2,z90,z3,z4,z5])]],
   [[(0,[z1,z91,z2,z10,z3,z4,z5]),(0,[z0,z1,z2,z92,z3,z4,z5]),(1,[z0,z1,z7,z3,z4,z5])],[(1,[z0,z1,z2,z9,z4,z5]),(0,[z93,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z94,z2,z3,z4,z5]),(0,[z0,z32,z1,z2,z95,z3,z5]),(0,[z0,z1,z2,z3,z96,z4,z5]),(0,[z0,z97,z1,z2,z3,z4,z5])],[(0,[z13,z0,z2,z3,z36,z4,z5]),(0,[z98,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z99,z3,z4,z5]),(0,[z0,z1,z2,z3,z100,z4,z5])],[(0,[z0,z101,z1,z2,z3,z4,z5]),(0,[z0,z102,z1,z2,z3,z4,z5]),(0,[z0,z1,z103,z3,z4,z5,z19])],[(0,[z55,z22,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z104,z3,z4,z5]),(0,[z105,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z106,z3,z4,z5]),(0,[z0,z32,z1,z2,z3,z36,z5]),(0,[z0,z107,z1,z2,z3,z4,z5]),(0,[z0,z18,z1,z2,z108,z3,z4]),(0,[z109,z0,z1,z2,z3,z4,z5])],[(0,[z0,z110,z1,z2,z3,z4,z5]),(0,[z111,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z60,z3,z4,z5]),(0,[z0,z1,z112,z2,z3,z4,z5]),(0,[z64,z0,z1,z2,z3,z4,z28]),(0,[z0,z1,z2,z3,z113,z4,z5]),(0,[z0,z1,z2,z114,z3,z4,z5]),(0,[z0,z1,z2,z115,z3,z4,z5])],[(0,[z116,z0,z1,z2,z10,z4,z5]),(0,[z117,z1,z2,z79,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z118])]],
   [[(0,[z0,z22,z1,z2,z3,z4,z5]),(0,[z78,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z119]),(0,[z0,z1,z2,z3,z4,z5,z120])],[(1,[z0,z121,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z122,z4,z5]),(0,[z0,z1,z2,z3,z4,z123,z5]),(0,[z0,z1,z124,z2,z3,z4,z5])],[(0,[z0,z125,z1,z2,z3,z4,z5]),(0,[z126,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z127,z5]),(1,[z0,z1,z2,z95,z47,z5])],[(0,[z0,z1,z2,z128,z14,z3,z5]),(0,[z0,z1,z2,z3,z129,z4,z5])],[],[(0,[z130,z0,z1,z91,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z131,z5]),(0,[z64,z132,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z133,z3,z4,z5]),(0,[z0,z1,z2,z3,z134,z4,z5]),(0,[z0,z135,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z136,z4,z5])],[(0,[z0,z1,z2,z3,z4,z137,z5]),(0,[z138,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z139,z4,z5]),(0,[z0,z1,z2,z3,z140,z4,z5]),(0,[z0,z1,z2,z141,z3,z113,z4]),(0,[z0,z142,z1,z2,z3,z4,z5]),(0,[z0,z143,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z28,z5,z8])]],
   [[(0,[z0,z1,z2,z3,z144,z4,z5]),(0,[z145,z0,z1,z2,z3,z4,z5]),(0,[z146,z0,z1,z2,z3,z4,z5])],[(0,[z13,z147,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z148,z3,z4,z5])],[(0,[z149,z0,z1,z2,z3,z4,z5]),(0,[z150,z0,z143,z1,z2,z3,z5]),(0,[z43,z1,z2,z3,z4,z5,z65]),(0,[z151,z0,z1,z2,z3,z4,z5]),(0,[z46,z0,z1,z3,z113,z4,z5])],[(0,[z152,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z153,z2,z3,z4,z5]),(0,[z154,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z155,z2,z3,z4,z5]),(0,[z0,z18,z1,z2,z3,z4,z156]),(0,[z0,z1,z2,z15,z3,z4,z5]),(0,[z0,z1,z2,z157,z3,z4,z5]),(0,[z0,z135,z1,z2,z4,z5,z19]),(0,[z0,z1,z2,z95,z3,z47,z5]),(0,[z0,z143,z1,z2,z3,z158,z5])],[(0,[z0,z1,z2,z159,z3,z4,z5]),(0,[z0,z1,z2,z160,z3,z4,z5]),(0,[z161,z0,z1,z3,z162,z4,z5])],[(0,[z0,z1,z2,z163,z3,z4,z5]),(0,[z0,z1,z2,z3,z164,z4,z5]),(0,[z0,z1,z2,z165,z3,z4,z5])],[(0,[z0,z1,z35,z2,z3,z4,z5]),(0,[z166,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z167,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z168]),(0,[z0,z169,z2,z3,z4,z21,z5])],[(0,[z0,z1,z2,z3,z4,z170,z5]),(0,[z171,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z172,z15,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z173,z5])],[(0,[z150,z25,z0,z1,z2,z3,z5]),(0,[z174,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z175,z4,z5])],[(0,[z0,z1,z176,z2,z3,z4,z5]),(0,[z0,z143,z1,z2,z158,z4,z5])],[(0,[z177,z0,z1,z2,z3,z4,z5]),(0,[z84,z0,z143,z1,z2,z3,z5]),(0,[z0,z1,z2,z178,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z179,z5]),(0,[z0,z180,z1,z2,z3,z4,z5]),(0,[z0,z1,z172,z2,z3,z4,z5])],[(0,[z181,z0,z1,z2,z3,z4,z5]),(0,[z182,z0,z1,z2,z3,z4,z5]),(1,[z130,z1,z91,z3,z4,z5]),(0,[z46,z0,z1,z172,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z183,z5])],[(0,[z0,z1,z2,z3,z4,z184,z5]),(0,[z64,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z185]),(0,[z0,z1,z2,z3,z4,z5,z186]),(0,[z0,z1,z2,z167,z3,z162,z5]),(0,[z0,z1,z2,z3,z4,z187,z5]),(1,[z25,z0,z1,z3,z21,z5]),(0,[z0,z1,z188,z2,z3,z4,z5]),(0,[z189,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z190,z5]),(0,[z0,z143,z81,z1,z2,z3,z5]),(0,[z0,z191,z1,z2,z3,z4,z5])],[(0,[z0,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z192,z3,z4,z5]),(0,[z0,z1,z193,z2,z3,z4,z5]),(0,[z194,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z195,z4,z5]),(1,[z0,z1,z2,z60,z3,z5]),(0,[z0,z1,z2,z196,z3,z4,z5]),(0,[z0,z18,z2,z3,z4,z5,z197]),(0,[z0,z1,z2,z3,z4,z198,z5])],[(0,[z78,z147,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z199])],[(0,[z0,z81,z1,z2,z3,z200,z5]),(1,[z13,z0,z14,z3,z4,z5])],[(0,[z201,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z202,z4,z5]),(0,[z0,z1,z2,z3,z4,z203,z5]),(0,[z84,z0,z1,z2,z3,z200,z5]),(0,[z0,z18,z1,z2,z3,z4,z197])],[(0,[z0,z1,z2,z204,z3,z4,z5]),(0,[z13,z0,z32,z2,z3,z4,z5]),(0,[z0,z66,z1,z35,z3,z4,z5]),(0,[z0,z1,z205,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z206,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z207])],[(0,[z130,z57,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z208,z3,z4,z5]),(1,[z64,z1,z2,z3,z4,z44]),(0,[z0,z1,z2,z3,z4,z5,z209])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z210]),(0,[z0,z1,z211,z2,z3,z4,z5])],[(0,[z78,z117,z1,z2,z3,z4,z5]),(0,[z0,z81,z1,z20,z2,z3,z5]),(0,[z0,z1,z2,z212,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z213])],[(0,[z214,z0,z1,z2,z3,z4,z5]),(0,[z215,z0,z1,z2,z3,z4,z5]),(0,[z78,z1,z2,z3,z33,z4,z5]),(0,[z84,z0,z1,z20,z2,z3,z5]),(0,[z0,z1,z2,z3,z216,z4,z5]),(0,[z132,z0,z1,z2,z108,z3,z4])],[(0,[z88,z0,z1,z2,z3,z4,z5]),(0,[z217,z0,z1,z2,z3,z4,z5]),(1,[z161,z0,z1,z3,z4,z5]),(0,[z0,z218,z1,z2,z3,z4,z5]),(1,[z0,z135,z1,z2,z4,z5]),(0,[z0,z219,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z220,z4,z5]),(0,[z0,z1,z2,z108,z3,z4,z5])],[(0,[z0,z1,z2,z221,z3,z4,z5]),(0,[z222,z0,z1,z2,z3,z4,z5]),(0,[z132,z0,z1,z3,z4,z27,z5])],[(0,[z0,z1,z2,z223,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z224,z5]),(0,[z0,z1,z2,z133,z3,z162,z4]),(0,[z0,z1,z2,z225,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z226,z5]),(0,[z227,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z228,z4,z5])]],
   [[(0,[z0,z229,z1,z23,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z5,z230]),(0,[z0,z1,z2,z3,z231,z4,z5]),(0,[z232,z0,z1,z2,z3,z4,z5]),(0,[z0,z233,z2,z3,z4,z156,z5]),(0,[z0,z1,z234,z2,z3,z4,z5])],[(0,[z0,z1,z235,z2,z10,z3,z5]),(0,[z0,z236,z1,z2,z3,z4,z5]),(0,[z0,z237,z1,z2,z3,z4,z5])],[],[(0,[z13,z55,z0,z2,z3,z4,z5]),(0,[z238,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z239,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z240,z5]),(0,[z0,z1,z2,z241,z3,z4,z5]),(0,[z0,z32,z1,z2,z3,z63,z5]),(0,[z0,z242,z1,z2,z4,z5,z8])],[(0,[z0,z1,z3,z243,z162,z4,z5]),(0,[z0,z18,z1,z2,z3,z4,z27]),(0,[z0,z1,z2,z3,z4,z244,z5])],[(0,[z0,z242,z1,z172,z2,z4,z5]),(0,[z245,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z246,z4,z5]),(0,[z0,z1,z247,z2,z3,z4,z5])],[(0,[z248,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z249,z4,z5]),(1,[z0,z1,z2,z3,z250,z207])]],
   [[(0,[z0,z1,z2,z10,z3,z4,z5]),(0,[z251,z0,z1,z2,z3,z4,z5]),(1,[z0,z169,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z252,z4,z5])],[(0,[z0,z1,z2,z253,z3,z4,z5]),(0,[z254,z0,z1,z2,z255,z4,z5]),(0,[z0,z242,z1,z2,z3,z4,z28])],[(0,[z64,z0,z233,z1,z2,z3,z4])],[(0,[z0,z1,z256,z2,z3,z4,z5]),(0,[z0,z1,z2,z257,z3,z4,z5]),(0,[z258,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z259,z5]),(0,[z0,z1,z2,z260,z3,z4,z5]),(0,[z0,z261,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z262,z4,z5])],[(0,[z0,z1,z2,z3,z263,z4,z5]),(0,[z46,z0,z66,z1,z3,z4,z5]),(1,[z0,z1,z2,z133,z3,z4])],[(0,[z0,z264,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z265,z4,z5]),(0,[z25,z0,z1,z2,z3,z4,z5])],[(0,[z266,z0,z1,z2,z3,z4,z5]),(0,[z147,z0,z23,z2,z3,z4,z5]),(0,[z0,z1,z91,z2,z3,z4,z5]),(0,[z64,z1,z2,z3,z4,z44,z5]),(0,[z0,z1,z2,z267,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z27,z8])]],
   [[(0,[z0,z1,z2,z268,z3,z4,z5]),(1,[z0,z32,z2,z3,z63,z5]),(0,[z0,z1,z269,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z270,z47,z5])],[(0,[z271,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z71,z3,z72,z5])],[(0,[z272,z0,z1,z2,z3,z4,z5]),(0,[z0,z273,z1,z2,z3,z4,z5]),(0,[z64,z0,z1,z2,z3,z4,z44]),(0,[z254,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z274,z5])],[(0,[z0,z1,z2,z275,z3,z4,z5]),(0,[z0,z1,z172,z2,z4,z28,z5])],[(0,[z276,z0,z1,z2,z3,z4,z5]),(0,[z46,z0,z1,z103,z3,z4,z5]),(0,[z0,z1,z2,z3,z277,z4,z5]),(0,[z0,z1,z2,z3,z4,z278,z5]),(0,[z0,z1,z2,z279,z3,z4,z5])],[(0,[z0,z18,z233,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z280,z4,z5]),(0,[z0,z1,z2,z71,z3,z4,z5]),(0,[z0,z1,z2,z3,z250,z4,z207])],[(0,[z0,z1,z2,z3,z4,z281,z5]),(0,[z55,z0,z1,z2,z3,z282,z5])],[(0,[z0,z1,z2,z3,z283,z4,z5]),(0,[z284,z0,z1,z2,z3,z4,z5]),(0,[z64,z0,z18,z1,z2,z3,z4]),(0,[z0,z32,z1,z2,z3,z4,z5]),(0,[z0,z233,z1,z2,z3,z4,z19]),(0,[z0,z1,z2,z285,z3,z4,z5])]],
   [[(0,[z147,z55,z1,z2,z3,z4,z5]),(1,[z150,z1,z2,z3,z33,z5]),(0,[z43,z0,z1,z2,z3,z4,z8]),(0,[z0,z66,z1,z15,z3,z4,z5]),(0,[z286,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z287,z5]),(0,[z0,z1,z288,z2,z3,z4,z5])],[(0,[z289,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z290,z2,z3,z4,z5]),(0,[z291,z0,z1,z2,z3,z4,z5])],[(0,[z292,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z293])],[(0,[z0,z294,z2,z3,z162,z4,z5]),(0,[z0,z218,z1,z2,z3,z162,z4]),(0,[z0,z295,z1,z2,z3,z4,z5]),(0,[z296,z0,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z282,z5]),(0,[z297,z0,z1,z2,z3,z4,z5]),(0,[z0,z298,z1,z2,z3,z4,z5]),(0,[z0,z1,z35,z2,z3,z4,z240]),(0,[z0,z1,z2,z3,z4,z299,z5]),(0,[z300,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z141,z3,z4])],[(0,[z0,z1,z2,z3,z301,z4,z5]),(0,[z0,z143,z1,z2,z3,z47,z5])],[(0,[z147,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z302])],[(0,[z0,z1,z2,z3,z4,z5,z303]),(0,[z0,z1,z304,z2,z3,z4,z5]),(0,[z25,z0,z81,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z305,z4,z5])]],
   [[(1,[z0,z1,z2,z3,z4,z41]),(0,[z0,z1,z2,z3,z4,z5,z306]),(0,[z0,z1,z2,z3,z4,z307,z5]),(0,[z0,z1,z2,z3,z4,z5,z308]),(0,[z309,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z156,z5]),(0,[z0,z1,z2,z3,z4,z310,z5]),(0,[z25,z0,z1,z2,z3,z21,z5])],[(0,[z311,z0,z1,z2,z3,z4,z5]),(0,[z1,z2,z79,z3,z33,z4,z5]),(0,[z64,z0,z1,z103,z2,z3,z4]),(0,[z254,z0,z1,z2,z162,z4,z5]),(0,[z0,z1,z2,z108,z4,z28,z5])],[(0,[z0,z1,z2,z312,z3,z4,z5]),(0,[z0,z242,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z313,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z314,z5]),(0,[z0,z1,z2,z315,z3,z4,z5]),(0,[z316,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z103,z2,z3,z4,z19]),(0,[z0,z1,z2,z3,z4,z317,z5])],[(0,[z0,z1,z2,z3,z4,z5,z318]),(0,[z0,z1,z2,z3,z4,z319,z5])],[(0,[z254,z0,z294,z2,z3,z4,z5]),(0,[z320,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z321,z5]),(0,[z0,z2,z3,z4,z244,z21,z5]),(0,[z0,z322,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z108,z3,z4,z28]),(0,[z323,z0,z1,z2,z3,z4,z5])],[(0,[z324,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z325,z4,z5]),(0,[z0,z326,z1,z2,z3,z4,z5]),(0,[z254,z0,z2,z255,z3,z4,z5]),(0,[z0,z18,z1,z2,z3,z4,z5])],[(0,[z147,z0,z35,z2,z3,z4,z5]),(0,[z0,z22,z1,z2,z3,z327,z5]),(0,[z0,z328,z1,z2,z3,z4,z5]),(0,[z329,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z20,z3,z26,z4,z5])]],
   [[(0,[z0,z330,z1,z2,z3,z4,z5]),(0,[z0,z331,z1,z2,z3,z4,z5]),(0,[z332,z0,z1,z2,z3,z4,z5]),(0,[z333,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z334,z3,z4,z5]),(1,[z0,z81,z2,z3,z36,z5]),(0,[z0,z1,z2,z158,z4,z47,z5])],[(0,[z335,z0,z1,z2,z3,z4,z5]),(0,[z336,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z337]),(0,[z0,z1,z338,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z339,z4,z5]),(1,[z0,z1,z2,z71,z3,z72])],[(0,[z0,z340,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z282,z5]),(1,[z116,z0,z1,z2,z4,z5]),(0,[z0,z233,z1,z2,z108,z3,z4]),(0,[z132,z0,z1,z2,z3,z4,z19]),(0,[z0,z1,z2,z341,z3,z4,z5])],[(0,[z0,z1,z2,z2,z3,z4,z5]),(0,[z342,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z343]),(0,[z0,z1,z344,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z345])],[(0,[z0,z1,z35,z2,z3,z4,z308]),(0,[z0,z346,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z347,z5]),(0,[z46,z0,z242,z1,z2,z4,z5])],[(0,[z348,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z235,z2,z3,z5]),(0,[z150,z0,z1,z2,z3,z33,z5]),(0,[z0,z169,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z4,z51,z5])],[(0,[z349,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z350,z5]),(0,[z0,z294,z1,z2,z255,z4,z5])],[(0,[z84,z1,z2,z79,z3,z4,z5]),(0,[z0,z1,z2,z351,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z352])]],
   [[(0,[z55,z0,z1,z2,z3,z4,z5]),(0,[z0,z2,z223,z10,z3,z4,z5]),(0,[z0,z331,z1,z2,z3,z162,z5]),(0,[z0,z1,z2,z3,z4,z63,z5])],[(0,[z353,z0,z1,z2,z3,z4,z5]),(0,[z13,z0,z1,z14,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z354,z5]),(0,[z0,z355,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z356,z3,z4,z5]),(0,[z166,z1,z2,z3,z162,z4,z5]),(0,[z0,z357,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z28,z19]),(0,[z0,z1,z2,z3,z358,z4,z5])],[(0,[z359,z0,z1,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z156,z5,z197])],[(0,[z57,z0,z1,z91,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z360,z5]),(0,[z0,z1,z2,z361,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z19]),(0,[z0,z362,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z363,z5]),(0,[z130,z1,z91,z2,z3,z4,z5]),(0,[z364,z0,z1,z2,z3,z4,z5]),(0,[z365,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z366,z2,z3,z4,z5]),(0,[z0,z367,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z4,z5]),(0,[z0,z368,z1,z2,z3,z4,z5]),(0,[z0,z369,z1,z2,z3,z4,z5]),(0,[z0,z1,z103,z2,z108,z3,z4])],[(0,[z0,z1,z2,z370,z3,z4,z5]),(0,[z130,z0,z1,z10,z3,z4,z5]),(0,[z0,z81,z1,z2,z3,z33,z5]),(0,[z46,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z371]),(0,[z372,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z84,z0,z1,z2,z3,z33,z5]),(0,[z0,z1,z2,z3,z4,z373,z5])],[(0,[z0,z1,z2,z374,z3,z4,z5]),(0,[z0,z1,z375,z2,z3,z4,z5]),(0,[z25,z0,z1,z3,z4,z21,z5])],[(0,[z150,z0,z1,z2,z95,z3,z5]),(0,[z376,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z158,z4,z5])],[(0,[z0,z1,z377,z2,z3,z4,z5]),(0,[z43,z0,z1,z2,z3,z4,z65])],[(0,[z0,z1,z2,z378,z3,z4,z5]),(0,[z379,z0,z1,z2,z3,z4,z5]),(0,[z0,z380,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z381,z3,z4,z5]),(1,[z84,z1,z2,z3,z200,z5]),(0,[z0,z1,z2,z382,z3,z4,z5]),(0,[z0,z242,z233,z1,z2,z3,z4])],[(0,[z0,z32,z1,z2,z3,z200,z5]),(0,[z150,z0,z1,z2,z3,z36,z5]),(0,[z0,z1,z2,z3,z383,z4,z5]),(0,[z0,z1,z2,z384,z3,z4,z5]),(0,[z0,z1,z2,z3,z385,z4,z5]),(0,[z0,z1,z2,z3,z386,z4,z5])],[(0,[z0,z1,z2,z3,z4,z387,z5]),(0,[z388,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z389,z2,z3,z4,z5]),(0,[z390,z0,z1,z2,z3,z4,z5]),(0,[z0,z391,z1,z2,z3,z4,z5]),(0,[z392,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z393,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z394,z4,z5])]],
   [[(0,[z0,z22,z1,z2,z3,z184,z5]),(0,[z0,z121,z1,z2,z14,z3,z5]),(0,[z0,z1,z2,z395,z3,z4,z5]),(1,[z0,z1,z172,z15,z4,z5]),(0,[z0,z1,z2,z3,z4,z72,z5])],[(0,[z0,z396,z1,z2,z3,z4,z5]),(0,[z0,z1,z397,z2,z3,z4,z5])],[(1,[z147,z23,z2,z3,z4,z5]),(0,[z0,z398,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z399,z3,z4,z5])],[(0,[z400,z0,z1,z2,z3,z4,z5]),(0,[z0,z32,z1,z20,z2,z3,z5]),(0,[z0,z1,z2,z3,z401,z4,z5]),(0,[z0,z1,z3,z4,z27,z5,z19])],[(0,[z0,z1,z2,z3,z4,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z402]),(0,[z0,z81,z1,z2,z95,z3,z5])],[(0,[z0,z1,z235,z2,z3,z4,z5]),(1,[z88,z0,z1,z2,z3,z4]),(0,[z84,z0,z1,z2,z95,z3,z5]),(0,[z0,z1,z2,z403,z3,z4,z5]),(0,[z0,z143,z1,z2,z95,z4,z5])],[(0,[z0,z1,z2,z128,z3,z4,z5])],[(0,[z0,z1,z2,z3,z404,z4,z5]),(0,[z0,z1,z405,z2,z3,z4,z5]),(0,[z0,z1,z406,z2,z3,z4,z5])]],
   [[(0,[z407,z0,z1,z2,z3,z4,z5]),(0,[z84,z1,z2,z3,z4,z200,z5]),(0,[z0,z81,z1,z2,z3,z36,z5]),(0,[z0,z1,z2,z3,z408,z4,z5]),(0,[z0,z409,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z410,z4,z5]),(0,[z78,z0,z1,z2,z61,z4,z5]),(0,[z84,z0,z1,z2,z3,z36,z5]),(0,[z0,z1,z2,z3,z411,z4,z5]),(1,[z0,z143,z1,z2,z158,z5])],[(0,[z0,z1,z2,z3,z4,z412,z5]),(0,[z0,z242,z18,z1,z2,z3,z4]),(0,[z0,z233,z1,z2,z3,z4,z197]),(0,[z413,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z414,z5])],[(0,[z0,z1,z2,z3,z415,z4,z5]),(0,[z0,z1,z2,z3,z416,z4,z5]),(0,[z0,z1,z2,z417,z3,z4,z5])],[(1,[z117,z1,z2,z79,z4,z5])],[(0,[z0,z418,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z419,z3,z4,z5]),(0,[z0,z420,z1,z2,z3,z4,z5]),(0,[z0,z421,z1,z2,z3,z4,z5]),(0,[z0,z1,z422,z2,z3,z4,z5])],[(1,[z149,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z423,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z424,z5])],[]],
   [[(0,[z425,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z426,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z427,z5]),(0,[z428,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z429,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z8])],[(0,[z430,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z431]),(0,[z0,z432,z1,z2,z3,z4,z5]),(0,[z433,z0,z1,z2,z3,z4,z5])],[(0,[z0,z264,z1,z23,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z434,z5]),(0,[z0,z1,z2,z3,z4,z5,z435]),(1,[z166,z1,z2,z3,z4,z5]),(0,[z0,z1,z172,z2,z113,z4,z5]),(0,[z0,z436,z1,z2,z3,z4,z5])],[(1,[z181,z0,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z4,z437]),(0,[z0,z1,z2,z3,z4,z44,z5]),(0,[z0,z1,z2,z3,z4,z438,z5]),(0,[z439,z0,z1,z2,z3,z4,z5]),(0,[z0,z242,z1,z103,z2,z3,z4])],[(1,[z0,z2,z223,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z440]),(0,[z0,z1,z2,z3,z4,z5,z441])],[(0,[z0,z1,z2,z3,z33,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z442]),(0,[z0,z1,z2,z3,z4,z21,z5])],[(1,[z0,z229,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z443,z5]),(0,[z0,z1,z444,z2,z3,z4,z5]),(0,[z445,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z446,z4,z5]),(0,[z0,z1,z2,z3,z4,z447,z5]),(0,[z0,z448,z1,z2,z3,z4,z5])]],
   [[(1,[z78,z1,z2,z61,z4,z5]),(1,[z0,z294,z2,z162,z4,z5]),(0,[z0,z1,z2,z3,z4,z449,z5])],[(0,[z0,z450,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z9,z3,z4,z5]),(0,[z117,z0,z1,z172,z2,z4,z5]),(0,[z0,z1,z2,z3,z451,z4,z5]),(0,[z0,z1,z2,z3,z452,z4,z5]),(0,[z453,z0,z1,z2,z3,z4,z5]),(0,[z0,z233,z1,z2,z3,z4,z27]),(0,[z0,z1,z2,z454,z3,z4,z5])],[(0,[z130,z0,z1,z2,z3,z4,z5])],[(0,[z181,z0,z2,z10,z3,z4,z5]),(0,[z0,z1,z2,z3,z455,z4,z5]),(0,[z0,z456,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z457]),(0,[z0,z1,z2,z3,z4,z458,z5])],[(0,[z459,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z460,z2,z3,z4,z5]),(1,[z0,z218,z1,z2,z3,z4]),(0,[z46,z0,z1,z2,z4,z28,z5])],[(0,[z0,z1,z2,z3,z4,z461,z5]),(1,[z0,z331,z1,z2,z3,z5]),(0,[z462,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z463])],[(0,[z0,z464,z1,z2,z3,z4,z5]),(0,[z43,z0,z1,z2,z3,z4,z5]),(0,[z0,z66,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z465,z5]),(0,[z0,z1,z2,z3,z4,z5,z466]),(0,[z0,z1,z2,z3,z4,z467,z5])]],
   [[(0,[z150,z84,z1,z2,z3,z4,z5]),(0,[z468,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z469,z5]),(0,[z0,z470,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z108,z4,z28])],[(0,[z0,z471,z1,z2,z3,z4,z5]),(0,[z472,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z473,z3,z4,z5]),(0,[z474,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z475,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z476,z5]),(0,[z0,z1,z2,z3,z4,z477,z5])],[(0,[z0,z32,z35,z2,z3,z4,z5]),(0,[z0,z1,z2,z478,z3,z4,z5]),(0,[z0,z1,z2,z95,z3,z4,z5])],[(0,[z55,z0,z23,z2,z3,z4,z5]),(1,[z254,z0,z2,z255,z4,z5]),(1,[z0,z1,z2,z473,z3,z4]),(0,[z0,z479,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z480,z4,z5]),(0,[z0,z1,z2,z104,z10,z3,z4]),(0,[z481,z0,z1,z2,z3,z4,z5]),(0,[z0,z482,z1,z2,z3,z4,z5]),(0,[z64,z0,z1,z2,z3,z4,z8]),(0,[z0,z1,z20,z2,z3,z26,z5]),(0,[z0,z1,z103,z2,z3,z4,z27]),(0,[z0,z1,z2,z483,z3,z4,z5]),(0,[z0,z242,z1,z2,z108,z4,z5])],[(0,[z0,z1,z2,z3,z484,z4,z5]),(0,[z64,z43,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z485]),(0,[z109,z1,z2,z3,z4,z47,z5])],[(0,[z486,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z487,z5]),(0,[z0,z1,z2,z3,z4,z5,z197]),(0,[z0,z1,z2,z3,z4,z51,z5]),(0,[z0,z1,z2,z3,z4,z488,z5])]],
   [[(0,[z0,z121,z1,z2,z3,z4,z5]),(0,[z0,z66,z35,z2,z3,z4,z5])],[(0,[z489,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z38]),(0,[z0,z1,z2,z3,z4,z490,z5]),(1,[z0,z1,z3,z4,z5,z463]),(0,[z0,z1,z2,z3,z250,z5,z207])],[(1,[z132,z0,z1,z3,z4,z27]),(0,[z0,z491,z1,z2,z3,z4,z5])],[(0,[z0,z1,z492,z2,z3,z4,z5]),(0,[z117,z0,z1,z2,z79,z4,z5]),(1,[z0,z1,z2,z3,z4,z240]),(0,[z493,z0,z1,z2,z3,z4,z5]),(0,[z132,z0,z1,z103,z3,z4,z5]),(0,[z0,z494,z1,z2,z3,z4,z5])],[(0,[z150,z0,z1,z2,z3,z63,z5]),(0,[z0,z1,z2,z3,z495,z4,z5]),(0,[z0,z1,z2,z3,z496,z4,z5]),(1,[z0,z1,z103,z3,z4,z19]),(0,[z0,z1,z2,z3,z4,z19,z8]),(0,[z132,z0,z1,z2,z3,z4,z27]),(0,[z0,z1,z2,z3,z497,z4,z5])],[(1,[z46,z0,z1,z113,z4,z5]),(0,[z0,z1,z2,z498,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z499,z5]),(0,[z0,z1,z2,z3,z250,z4,z72]),(0,[z0,z1,z2,z500,z3,z4,z5])],[(0,[z55,z0,z1,z2,z3,z501,z5]),(0,[z0,z1,z2,z3,z4,z502,z5]),(0,[z0,z503,z1,z2,z3,z4,z5]),(0,[z0,z504,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z505,z3,z4,z5])],[(0,[z116,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z3,z4,z5]),(0,[z0,z506,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z507,z4,z5]),(0,[z0,z1,z2,z3,z4,z508,z5]),(0,[z0,z1,z2,z509,z3,z4,z5])],[(0,[z0,z1,z2,z510,z3,z4,z5]),(0,[z511,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z512,z4,z5])],[(0,[z46,z78,z0,z1,z2,z4,z5]),(0,[z0,z513,z1,z2,z3,z4,z5])],[(0,[z46,z0,z1,z2,z3,z4,z352]),(0,[z0,z1,z15,z3,z4,z27,z5]),(0,[z0,z1,z2,z3,z4,z5,z514]),(0,[z0,z1,z2,z71,z3,z4,z207])],[(1,[z0,z1,z2,z3,z501,z5]),(0,[z515,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z516]),(1,[z109,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z517,z3,z4,z5]),(0,[z117,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z518,z5]),(0,[z0,z1,z2,z3,z519,z4,z5]),(0,[z0,z520,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z521,z4,z5]),(0,[z0,z81,z1,z2,z3,z63,z5]),(0,[z0,z1,z2,z3,z522,z4,z5]),(0,[z0,z1,z2,z3,z523,z4,z5]),(0,[z0,z1,z2,z3,z4,z524,z5])],[(0,[z84,z0,z1,z2,z3,z63,z5]),(0,[z0,z1,z2,z3,z4,z5,z525])]],
   [[(0,[z0,z1,z526,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z44,z5,z65]),(0,[z0,z1,z2,z527,z3,z4,z5]),(0,[z0,z1,z2,z528,z3,z4,z5]),(0,[z529,z0,z1,z2,z3,z4,z5])],[(0,[z530,z0,z1,z2,z3,z4,z5]),(0,[z0,z32,z143,z1,z2,z3,z5]),(0,[z0,z1,z531,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z532,z5]),(0,[z43,z0,z233,z1,z2,z3,z4]),(0,[z0,z294,z1,z2,z3,z4,z5]),(0,[z0,z533,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z104,z3,z4]),(0,[z0,z1,z2,z3,z4,z534,z5]),(1,[z0,z1,z2,z3,z4,z308]),(1,[z0,z1,z2,z167,z3,z5]),(0,[z0,z1,z2,z3,z535,z4,z5]),(0,[z0,z233,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z536,z3,z4,z5]),(0,[z0,z1,z2,z3,z537,z4,z5])],[(0,[z0,z538,z1,z2,z3,z4,z5]),(0,[z55,z0,z35,z2,z3,z4,z5]),(0,[z78,z22,z1,z2,z3,z4,z5]),(0,[z0,z233,z1,z2,z3,z4,z156])],[(0,[z539,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z540])],[(0,[z147,z1,z2,z79,z3,z4,z5]),(0,[z0,z541,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z542,z5]),(0,[z0,z543,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z79,z3,z4,z41]),(0,[z0,z1,z2,z3,z544,z4,z5]),(0,[z0,z1,z2,z3,z162,z4,z5]),(0,[z0,z1,z545,z2,z3,z4,z5]),(0,[z546,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z547,z4,z5]),(0,[z0,z548,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z549,z1,z2,z3,z4,z5]),(0,[z150,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z550,z4,z5]),(0,[z13,z0,z66,z2,z3,z4,z5]),(1,[z0,z1,z2,z128,z3,z5]),(1,[z1,z2,z3,z544,z4,z5]),(0,[z551,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z552,z4,z5]),(0,[z553,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z554,z5])],[(0,[z0,z1,z2,z3,z501,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z555]),(0,[z0,z1,z2,z3,z4,z556,z5]),(0,[z557,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z172,z2,z15,z4,z5]),(0,[z0,z1,z103,z15,z3,z4,z5])],[(0,[z0,z2,z255,z3,z162,z4,z5]),(0,[z558,z0,z1,z2,z3,z4,z5])],[(1,[z0,z1,z2,z3,z327,z5]),(0,[z78,z1,z2,z3,z61,z4,z5]),(0,[z559,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z560,z3,z4,z5])],[(0,[z0,z1,z561,z2,z3,z4,z5])],[(0,[z562,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z563,z2,z3,z4,z5]),(0,[z0,z1,z103,z2,z3,z4,z5]),(0,[z0,z1,z2,z564,z3,z4,z5])]],
   [[(0,[z565,z0,z1,z2,z3,z4,z5]),(0,[z566,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z71,z3,z250,z5])],[(0,[z22,z1,z2,z79,z3,z4,z5]),(0,[z25,z84,z0,z1,z2,z3,z5]),(0,[z43,z0,z1,z2,z3,z4,z28]),(1,[z0,z66,z35,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z567,z5]),(0,[z0,z294,z1,z2,z162,z4,z5])],[(0,[z0,z1,z2,z3,z568,z4,z5])],[(0,[z0,z1,z2,z569,z3,z4,z5]),(0,[z0,z570,z1,z2,z3,z4,z5]),(0,[z0,z571,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z572,z5])],[(1,[z0,z264,z1,z2,z3,z4]),(0,[z573,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z574,z5]),(0,[z575,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z576,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z577]),(0,[z0,z578,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z352,z5])],[(0,[z57,z0,z1,z10,z3,z4,z5]),(0,[z0,z32,z81,z2,z3,z4,z5]),(0,[z132,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z579,z3,z4,z5]),(0,[z580,z0,z1,z2,z3,z4,z5])]],
   [[],[(0,[z43,z0,z1,z103,z2,z3,z4]),(0,[z161,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z581,z4,z5]),(0,[z0,z582,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z327,z4,z5]),(0,[z0,z1,z2,z473,z3,z113,z4]),(0,[z0,z1,z2,z3,z583,z4,z5])],[(0,[z0,z83,z1,z2,z3,z61,z5]),(0,[z0,z1,z2,z3,z4,z584,z5]),(0,[z0,z1,z2,z585,z3,z4,z5]),(0,[z0,z1,z2,z3,z586,z4,z5])],[(0,[z0,z1,z2,z3,z4,z587,z5]),(0,[z0,z1,z2,z3,z588,z4,z5]),(0,[z0,z1,z2,z3,z4,z589,z5]),(0,[z0,z1,z590,z2,z3,z4,z5]),(0,[z0,z1,z2,z591,z3,z4,z5])],[(0,[z0,z1,z2,z79,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z437,z5]),(0,[z0,z1,z2,z3,z4,z5,z592])],[(0,[z0,z1,z2,z3,z4,z593,z5]),(0,[z25,z0,z32,z1,z2,z3,z5]),(0,[z0,z594,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z28,z5])],[(0,[z0,z1,z2,z14,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z595]),(0,[z0,z81,z2,z3,z36,z4,z5]),(1,[z0,z1,z20,z3,z26,z5]),(0,[z0,z1,z2,z3,z596,z4,z5]),(0,[z0,z597,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z5]),(0,[z0,z1,z2,z3,z598,z4,z5]),(0,[z0,z1,z2,z599,z3,z4,z5]),(0,[z0,z242,z1,z2,z3,z4,z8])],[(0,[z0,z1,z2,z3,z4,z600,z5]),(0,[z0,z601,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z602,z5]),(0,[z0,z1,z2,z3,z4,z603,z5]),(0,[z0,z1,z2,z3,z4,z27,z5]),(0,[z0,z1,z2,z3,z4,z604,z5])],[(0,[z0,z1,z605,z2,z3,z4,z5]),(0,[z0,z1,z2,z606,z3,z4,z5]),(0,[z0,z1,z2,z607,z3,z4,z5]),(0,[z0,z1,z608,z2,z3,z4,z5]),(0,[z0,z1,z7,z2,z3,z4,z5])],[(0,[z0,z1,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z609,z4,z5]),(0,[z0,z1,z2,z610,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z611,z5])],[(0,[z0,z1,z2,z612,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z613,z5])],[(0,[z0,z614,z1,z2,z3,z4,z5]),(0,[z615,z0,z1,z2,z3,z4,z5]),(0,[z46,z0,z1,z2,z113,z4,z5]),(0,[z0,z1,z2,z3,z4,z616,z5])],[(1,[z0,z1,z2,z3,z184,z5]),(0,[z149,z0,z1,z2,z10,z3,z5]),(0,[z0,z1,z2,z3,z61,z4,z5]),(0,[z0,z1,z2,z617,z3,z4,z5]),(0,[z0,z618,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z619,z5])],[(0,[z0,z620,z1,z2,z3,z4,z5]),(0,[z46,z117,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z621,z3,z4,z5]),(0,[z13,z0,z1,z35,z3,z4,z5]),(0,[z0,z1,z622,z2,z3,z4,z5]),(1,[z0,z2,z3,z4,z244,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z623]),(0,[z624,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z625,z2,z3,z4,z5]),(0,[z0,z83,z1,z2,z3,z4,z5]),(0,[z626,z0,z1,z2,z3,z4,z5]),(1,[z0,z233,z2,z3,z4,z156]),(0,[z0,z1,z627,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z628]),(0,[z1,z2,z3,z33,z4,z200,z5]),(0,[z0,z1,z2,z3,z4,z629,z5]),(1,[z0,z242,z1,z2,z4,z8])],[(0,[z0,z630,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z631]),(0,[z150,z1,z2,z3,z33,z4,z5]),(0,[z0,z1,z2,z3,z26,z4,z5]),(0,[z0,z1,z3,z4,z5,z463,z8]),(0,[z0,z1,z2,z3,z4,z632,z5])],[(0,[z0,z633,z1,z2,z3,z4,z5]),(0,[z46,z13,z0,z1,z3,z4,z5]),(0,[z634,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z635,z4,z5]),(0,[z117,z0,z1,z2,z61,z4,z5]),(0,[z0,z1,z2,z3,z4,z636,z5]),(0,[z0,z1,z2,z3,z4,z637,z5]),(0,[z0,z1,z2,z3,z4,z638,z5])],[(0,[z0,z1,z639,z2,z3,z4,z5]),(0,[z0,z640,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z641,z5]),(0,[z46,z0,z1,z3,z4,z27,z5]),(0,[z0,z1,z2,z3,z642,z4,z5]),(0,[z0,z643,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z644,z5])],[(0,[z0,z1,z2,z3,z4,z645,z5]),(0,[z0,z646,z1,z2,z3,z4,z5]),(0,[z647,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z648]),(0,[z649,z0,z1,z2,z3,z4,z5]),(0,[z650,z0,z1,z2,z3,z4,z5])],[(0,[z150,z0,z1,z2,z3,z200,z5]),(0,[z0,z1,z2,z651,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z652,z5]),(0,[z0,z1,z2,z3,z653,z4,z5])]],
   [[(0,[z654,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z655,z4,z5]),(0,[z0,z1,z2,z3,z36,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z656])],[(0,[z0,z1,z2,z3,z657,z4,z5]),(0,[z0,z1,z658,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z243,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z659]),(0,[z660,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z661]),(0,[z0,z1,z2,z95,z3,z158,z5])],[(0,[z1,z2,z79,z3,z61,z4,z5]),(0,[z150,z0,z1,z20,z2,z3,z5]),(0,[z0,z32,z2,z3,z4,z63,z5]),(0,[z132,z0,z242,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z662,z5]),(0,[z0,z1,z2,z3,z4,z5,z663]),(0,[z0,z1,z2,z3,z664,z4,z5]),(0,[z0,z1,z2,z3,z665,z4,z5])],[(0,[z0,z1,z2,z3,z4,z200,z5]),(0,[z666,z0,z1,z2,z3,z4,z5]),(0,[z0,z667,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z668,z4,z5]),(0,[z0,z1,z2,z141,z3,z4,z5]),(0,[z0,z1,z669,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z670]),(0,[z0,z1,z2,z3,z671,z4,z5]),(0,[z0,z1,z672,z2,z3,z4,z5]),(0,[z0,z1,z2,z255,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z673,z5]),(0,[z0,z1,z2,z674,z3,z4,z5])]],
   [[(1,[z57,z1,z10,z3,z4,z5]),(0,[z0,z1,z15,z3,z113,z4,z5]),(0,[z0,z1,z20,z2,z3,z4,z5])],[(0,[z57,z0,z1,z2,z3,z4,z5]),(0,[z675,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z676,z4,z5]),(0,[z677,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z678,z5])],[(0,[z0,z1,z2,z679,z3,z4,z5]),(0,[z0,z1,z2,z3,z680,z4,z5]),(0,[z0,z1,z681,z2,z3,z4,z5])],[(0,[z0,z1,z2,z79,z3,z4,z437]),(0,[z0,z35,z2,z14,z3,z4,z5]),(0,[z0,z1,z3,z26,z4,z21,z5])],[(0,[z0,z1,z2,z3,z4,z682,z5]),(0,[z0,z1,z2,z3,z683,z4,z5]),(0,[z0,z1,z2,z3,z4,z684,z5]),(0,[z0,z1,z2,z108,z3,z4,z8]),(0,[z0,z1,z2,z3,z4,z685,z5])],[(0,[z0,z1,z2,z3,z686,z4,z5]),(1,[z0,z1,z3,z243,z4,z5]),(0,[z0,z1,z2,z687,z3,z4,z5])],[(0,[z147,z0,z22,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z688,z4,z5]),(0,[z0,z1,z689,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z65]),(0,[z0,z690,z1,z2,z3,z4,z5]),(0,[z691,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z250,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z692,z4,z5]),(0,[z0,z1,z2,z693,z3,z4,z5]),(0,[z78,z84,z1,z2,z3,z4,z5]),(0,[z132,z43,z0,z1,z2,z3,z4]),(0,[z1,z2,z3,z544,z162,z4,z5]),(0,[z0,z1,z2,z95,z4,z47,z5]),(0,[z0,z1,z2,z3,z4,z694,z5])],[(0,[z147,z1,z23,z2,z3,z4,z5]),(0,[z0,z695,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z696,z5]),(0,[z0,z1,z2,z3,z4,z697,z5]),(0,[z0,z1,z2,z3,z4,z270,z5])],[(0,[z0,z1,z2,z698,z3,z4,z5]),(0,[z25,z0,z1,z20,z3,z4,z5]),(0,[z0,z1,z699,z2,z3,z4,z5])],[(0,[z0,z229,z1,z2,z3,z4,z5]),(0,[z0,z1,z700,z2,z3,z4,z5]),(0,[z78,z0,z1,z172,z2,z4,z5]),(1,[z1,z2,z3,z4,z270,z5]),(0,[z701,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z702,z5]),(0,[z0,z1,z2,z3,z4,z703,z5])],[(0,[z0,z1,z2,z3,z704,z4,z5]),(0,[z0,z1,z2,z3,z72,z5,z207])],[(1,[z0,z18,z2,z3,z4,z197])],[(0,[z0,z705,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z706,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z707,z5]),(0,[z22,z2,z3,z301,z4,z5]),(0,[z0,z1,z2,z3,z708,z5]),(0,[z0,z121,z35,z2,z3,z5]),(0,[z0,z1,z2,z3,z709,z4])],[(0,[z0,z1,z2,z3,z4,z710]),(0,[z0,z2,z223,z104,z3,z4]),(0,[z711,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z712]),(0,[z0,z1,z2,z713,z4,z5]),(0,[z1,z2,z3,z714,z4,z5]),(0,[z0,z1,z2,z715,z4,z5]),(0,[z0,z1,z716,z3,z4,z5]),(0,[z0,z1,z717,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z718]),(0,[z0,z2,z719,z3,z4,z5]),(0,[z0,z1,z2,z95,z686,z5]),(0,[z84,z97,z1,z2,z3,z5]),(0,[z0,z331,z1,z2,z3,z5]),(0,[z0,z135,z1,z103,z4,z19])],[(0,[z0,z32,z76,z2,z3,z5]),(0,[z0,z1,z2,z141,z3,z4]),(0,[z0,z1,z2,z95,z715,z5]),(0,[z0,z242,z1,z7,z4,z8])]],
   [[(0,[z84,z1,z2,z483,z3,z5]),(0,[z0,z1,z2,z720,z4,z5]),(0,[z13,z0,z545,z3,z4,z5]),(0,[z721,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z722,z5]),(0,[z0,z1,z124,z3,z4,z27]),(0,[z0,z1,z375,z3,z4,z19])],[(0,[z0,z1,z2,z3,z184,z5]),(0,[z0,z1,z2,z3,z723,z5]),(0,[z0,z2,z3,z724,z4,z5]),(0,[z13,z0,z121,z2,z3,z5]),(0,[z0,z1,z167,z3,z243,z5])],[(1,[z725,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z726]),(0,[z0,z233,z112,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z41]),(0,[z0,z1,z727,z3,z4,z5]),(0,[z0,z1,z2,z728,z3,z4]),(0,[z218,z1,z2,z3,z544,z4]),(0,[z0,z1,z2,z729,z3,z4])]],
   [[(0,[z1,z2,z60,z79,z3,z5]),(0,[z0,z1,z2,z3,z4,z730]),(0,[z0,z1,z2,z473,z3,z4])],[(0,[z0,z1,z2,z3,z4,z731]),(0,[z0,z1,z2,z732,z3,z4])],[(0,[z1,z2,z79,z3,z327,z5]),(0,[z0,z18,z590,z2,z3,z4]),(0,[z0,z733,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z734,z5])],[(0,[z0,z1,z2,z3,z735,z5]),(0,[z88,z149,z0,z1,z2,z3]),(0,[z0,z736,z2,z3,z4,z5]),(0,[z0,z1,z737,z3,z4,z5]),(0,[z0,z1,z2,z3,z738,z4]),(0,[z25,z0,z1,z3,z739,z5])]],
   [[(0,[z88,z0,z2,z223,z3,z4]),(0,[z0,z1,z2,z104,z9,z4]),(0,[z740,z1,z2,z3,z4,z5]),(0,[z0,z2,z3,z722,z63,z5]),(1,[z0,z1,z3,z4,z741])],[(0,[z57,z1,z9,z10,z4,z5]),(0,[z0,z242,z1,z7,z4,z5])],[(0,[z117,z1,z2,z79,z4,z437]),(1,[z1,z2,z3,z742,z5]),(0,[z84,z1,z2,z3,z742,z5]),(0,[z43,z1,z2,z3,z4,z70]),(0,[z0,z1,z2,z3,z5,z743]),(0,[z0,z1,z2,z4,z28,z38]),(1,[z0,z1,z744,z4,z5]),(0,[z0,z1,z2,z4,z28,z648]),(0,[z0,z1,z2,z745,z4,z5]),(0,[z132,z0,z1,z3,z4,z27])],[(0,[z0,z1,z2,z3,z4,z746]),(0,[z0,z747,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z748,z5]),(0,[z0,z1,z2,z3,z4,z240]),(0,[z1,z2,z3,z4,z5,z749]),(0,[z0,z81,z2,z3,z36,z5]),(0,[z0,z1,z15,z744,z4,z5]),(0,[z0,z135,z1,z103,z3,z4])]],
   [[(0,[z0,z1,z750,z3,z4,z5]),(0,[z0,z1,z2,z3,z751,z5]),(0,[z0,z1,z20,z3,z739,z5]),(0,[z0,z1,z7,z3,z4,z19]),(0,[z752,z1,z2,z3,z4,z5])],[(0,[z116,z0,z1,z2,z4,z5]),(0,[z166,z1,z2,z133,z3,z4]),(0,[z46,z0,z1,z113,z4,z5]),(0,[z1,z2,z3,z4,z753,z5]),(0,[z0,z1,z3,z739,z21,z5]),(0,[z132,z0,z135,z1,z2,z4])],[(0,[z46,z0,z1,z277,z4,z5]),(0,[z0,z754,z2,z3,z4,z5])],[(0,[z0,z755,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z756,z5]),(0,[z181,z0,z2,z9,z4,z5]),(0,[z84,z1,z2,z163,z3,z5]),(0,[z0,z1,z2,z3,z4,z757]),(0,[z758,z0,z1,z3,z4,z5]),(0,[z0,z1,z759,z3,z4,z5]),(0,[z0,z233,z2,z3,z4,z760])]],
   [[(0,[z57,z1,z761,z3,z4,z5]),(0,[z0,z762,z1,z2,z3,z4]),(0,[z0,z763,z1,z2,z3,z5]),(0,[z0,z1,z2,z4,z51,z5])],[(0,[z55,z22,z2,z3,z282,z5]),(0,[z149,z0,z2,z223,z3,z5]),(0,[z1,z91,z761,z3,z4,z5]),(0,[z0,z2,z3,z764,z4,z5]),(0,[z765,z1,z2,z3,z4,z5]),(0,[z0,z766,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z767,z5]),(0,[z0,z1,z768,z3,z4,z5]),(0,[z0,z1,z2,z3,z769,z5]),(0,[z0,z1,z2,z3,z4,z770]),(0,[z771,z1,z2,z3,z4,z5]),(0,[z772,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z352])],[(0,[z725,z23,z2,z3,z4,z5]),(0,[z0,z773,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z774,z5]),(0,[z0,z1,z2,z775,z3,z5]),(0,[z0,z18,z2,z3,z4,z697]),(0,[z1,z2,z3,z4,z5,z776])]],
   [[(0,[z0,z1,z2,z3,z501,z5]),(0,[z0,z1,z3,z777,z4,z5]),(0,[z0,z778,z2,z3,z4,z5]),(0,[z181,z57,z10,z3,z4,z5]),(0,[z0,z779,z2,z3,z4,z5]),(0,[z780,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z781,z5]),(0,[z109,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z315,z4,z8]),(0,[z0,z1,z2,z3,z5,z782]),(0,[z1,z2,z3,z4,z783,z5]),(0,[z0,z2,z3,z4,z5,z784]),(0,[z0,z1,z103,z279,z3,z4])],[(0,[z0,z1,z2,z3,z4,z785]),(0,[z0,z1,z2,z3,z4,z786]),(0,[z0,z1,z7,z4,z28,z5])],[(0,[z0,z787,z2,z3,z4,z5]),(0,[z64,z1,z2,z3,z4,z44]),(0,[z0,z1,z2,z3,z788,z4]),(0,[z0,z1,z3,z744,z4,z5]),(0,[z25,z0,z3,z244,z21,z5]),(0,[z0,z169,z20,z2,z3,z5]),(0,[z0,z789,z1,z2,z4,z5])]],
   [[(0,[z0,z790,z1,z2,z3,z5]),(0,[z0,z1,z791,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z792]),(0,[z0,z1,z2,z3,z4,z793]),(0,[z0,z1,z3,z243,z4,z5]),(0,[z0,z218,z331,z1,z2,z3]),(0,[z0,z1,z141,z15,z3,z4]),(1,[z0,z1,z3,z739,z5]),(0,[z0,z135,z1,z4,z27,z5])],[(0,[z78,z1,z2,z3,z327,z5]),(0,[z0,z1,z2,z3,z794,z5]),(0,[z117,z1,z2,z79,z4,z41]),(0,[z150,z494,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z795,z5]),(0,[z0,z1,z2,z796,z3,z5])],[(0,[z0,z35,z313,z3,z4,z5]),(0,[z0,z1,z2,z797,z3,z4]),(0,[z0,z1,z2,z798,z4,z5]),(0,[z1,z2,z167,z3,z544,z5])],[(0,[z0,z1,z2,z3,z4,z799]),(0,[z0,z1,z2,z104,z3,z4]),(0,[z0,z1,z800,z3,z4,z5]),(0,[z13,z0,z128,z14,z3,z5]),(0,[z0,z1,z2,z3,z4,z801]),(0,[z0,z135,z1,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z802]),(0,[z0,z1,z803,z3,z4,z5]),(0,[z161,z0,z294,z162,z4,z5]),(0,[z0,z18,z2,z3,z4,z760]),(0,[z1,z2,z804,z3,z4,z5]),(0,[z0,z1,z2,z3,z805,z5]),(0,[z0,z1,z3,z4,z5,z806]),(0,[z0,z1,z2,z4,z28,z807])],[(0,[z1,z2,z79,z808,z4,z5]),(0,[z0,z2,z3,z4,z760,z197]),(1,[z0,z1,z2,z4,z807])],[(0,[z0,z1,z2,z3,z809,z5]),(0,[z1,z2,z3,z4,z270,z5]),(0,[z1,z2,z79,z4,z589,z5]),(0,[z0,z1,z2,z810,z4,z5]),(0,[z0,z1,z2,z3,z4,z811]),(0,[z0,z1,z2,z3,z4,z812]),(0,[z0,z1,z3,z813,z4,z5]),(1,[z0,z2,z3,z722,z5]),(0,[z0,z81,z681,z2,z3,z5]),(1,[z0,z242,z1,z7,z4])],[(0,[z0,z1,z2,z3,z814,z5]),(0,[z0,z815,z2,z3,z4,z5]),(0,[z816,z0,z1,z2,z3,z4]),(0,[z817,z1,z2,z3,z4,z5]),(0,[z818,z1,z2,z3,z4,z5])]],
   [[(0,[z819,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z820,z5]),(0,[z0,z1,z2,z3,z5,z821]),(0,[z0,z1,z822,z3,z4,z5]),(0,[z0,z66,z35,z3,z4,z240])],[(0,[z0,z725,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z823,z5]),(0,[z64,z0,z1,z7,z3,z4]),(0,[z824,z1,z2,z3,z4,z5]),(0,[z0,z803,z14,z3,z4,z5]),(0,[z1,z2,z3,z825,z4,z5]),(0,[z826,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z827,z4,z5])],[(0,[z0,z828,z2,z3,z4,z5]),(0,[z0,z242,z1,z2,z96,z4]),(0,[z46,z0,z1,z744,z4,z5])]],
   [[(0,[z0,z2,z3,z4,z829,z5])],[(0,[z0,z1,z2,z3,z327,z5]),(0,[z0,z1,z2,z4,z830,z5]),(0,[z0,z831,z2,z3,z4,z5]),(0,[z0,z1,z2,z832,z4,z5]),(0,[z0,z35,z803,z3,z4,z5]),(0,[z0,z294,z2,z167,z162,z5])],[(0,[z57,z1,z235,z10,z3,z5]),(0,[z116,z0,z1,z235,z2,z5]),(0,[z0,z1,z2,z3,z833,z5]),(0,[z0,z1,z2,z3,z4,z834]),(0,[z0,z1,z2,z3,z835,z5]),(0,[z0,z233,z2,z3,z586,z4]),(0,[z132,z0,z1,z3,z4,z741]),(0,[z0,z1,z2,z158,z715,z5])],[(0,[z0,z836,z1,z2,z3,z4]),(0,[z1,z2,z808,z61,z4,z5]),(0,[z0,z1,z2,z3,z250,z207]),(0,[z0,z1,z2,z71,z3,z837])]],
   [[(0,[z84,z549,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z838,z5]),(0,[z0,z839,z2,z3,z4,z5])],[(0,[z0,z1,z840,z3,z4,z5]),(0,[z13,z0,z2,z3,z501,z5]),(0,[z0,z1,z2,z3,z4,z841]),(0,[z0,z1,z2,z3,z4,z842]),(0,[z0,z1,z2,z4,z843,z5]),(0,[z64,z506,z1,z2,z3,z4]),(0,[z0,z218,z1,z3,z243,z4]),(0,[z0,z2,z3,z4,z722,z5]),(0,[z0,z1,z2,z844,z3,z4]),(0,[z132,z0,z1,z3,z262,z4]),(0,[z0,z1,z2,z4,z807,z8])],[(0,[z0,z1,z2,z3,z742,z5]),(0,[z0,z1,z2,z3,z845,z5]),(0,[z0,z331,z1,z3,z243,z5]),(0,[z0,z1,z744,z113,z4,z5])],[(0,[z55,z22,z2,z3,z4,z5]),(0,[z78,z1,z2,z60,z61,z5]),(0,[z43,z237,z1,z2,z3,z4]),(0,[z0,z1,z3,z846,z4,z5]),(0,[z0,z242,z1,z4,z463,z8])]],
   [[(0,[z0,z264,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z847,z4]),(0,[z84,z1,z2,z3,z224,z5]),(0,[z84,z1,z2,z3,z134,z5]),(0,[z0,z420,z2,z3,z63,z5]),(0,[z0,z1,z2,z621,z4,z28]),(0,[z0,z1,z3,z4,z27,z24])],[(0,[z57,z1,z104,z10,z3,z4]),(0,[z0,z848,z2,z3,z4,z5]),(0,[z849,z0,z2,z3,z4,z5]),(0,[z1,z2,z3,z742,z200,z5]),(0,[z0,z1,z850,z3,z4,z5]),(0,[z0,z2,z255,z851,z4,z5]),(0,[z0,z852,z2,z3,z4,z5])],[(0,[z130,z1,z761,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z853])],[(0,[z379,z1,z2,z3,z200,z5]),(0,[z854,z1,z2,z3,z4,z5]),(0,[z0,z135,z1,z103,z2,z4])]],
   [[(0,[z57,z223,z10,z3,z4,z5]),(0,[z78,z1,z2,z808,z4,z5]),(0,[z0,z32,z2,z3,z63,z5]),(0,[z0,z1,z2,z95,z383,z5]),(0,[z0,z855,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z856,z5]),(0,[z149,z0,z1,z2,z3,z5]),(0,[z0,z66,z35,z3,z4,z308])],[(0,[z0,z1,z2,z3,z4,z857]),(0,[z116,z88,z0,z1,z2,z4]),(0,[z0,z1,z20,z606,z3,z5]),(0,[z0,z242,z1,z7,z3,z4])],[(0,[z0,z1,z2,z858,z3,z4]),(0,[z25,z0,z1,z381,z3,z5]),(0,[z0,z1,z2,z859,z4,z5])]],
   [[(0,[z0,z1,z2,z9,z4,z5]),(0,[z0,z2,z3,z4,z860,z5]),(0,[z861,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z862]),(0,[z0,z1,z2,z3,z4,z863]),(0,[z166,z1,z3,z243,z4,z5]),(0,[z864,z0,z1,z2,z3,z5])],[(0,[z166,z1,z2,z3,z4,z5]),(0,[z0,z865,z2,z3,z4,z5]),(0,[z0,z866,z2,z3,z4,z5]),(0,[z46,z0,z1,z423,z4,z5]),(0,[z64,z1,z2,z3,z4,z793]),(0,[z867,z0,z1,z2,z3,z5]),(0,[z0,z868,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z869]),(0,[z0,z1,z2,z3,z870,z5]),(0,[z0,z1,z2,z871,z4,z5]),(0,[z0,z294,z2,z133,z162,z4])]],
   [[(0,[z0,z2,z223,z3,z4,z5]),(0,[z0,z1,z2,z3,z872,z5]),(0,[z149,z0,z1,z2,z104,z3]),(0,[z0,z1,z2,z4,z5,z873]),(0,[z0,z2,z3,z4,z5,z874]),(0,[z150,z1,z2,z3,z33,z5]),(0,[z1,z2,z3,z4,z44,z793]),(0,[z0,z1,z2,z875,z3,z4])],[(0,[z181,z0,z2,z104,z3,z4]),(0,[z0,z2,z3,z4,z876,z5]),(0,[z0,z1,z15,z446,z4,z5]),(0,[z877,z1,z2,z3,z4,z5]),(0,[z109,z1,z2,z95,z47,z5]),(0,[z0,z1,z2,z108,z4,z807])],[(0,[z147,z155,z2,z3,z4,z5]),(0,[z0,z229,z1,z2,z3,z4]),(0,[z0,z1,z235,z2,z9,z5]),(0,[z0,z1,z2,z3,z4,z878]),(1,[z0,z803,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z879]),(0,[z0,z81,z2,z687,z3,z5]),(0,[z0,z2,z3,z4,z880,z5]),(0,[z0,z881,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z882,z4]),(0,[z78,z1,z2,z61,z4,z5]),(0,[z0,z1,z2,z3,z883,z5]),(0,[z0,z1,z2,z3,z884,z5]),(0,[z0,z1,z2,z3,z4,z885]),(0,[z0,z2,z851,z3,z4,z5]),(0,[z0,z1,z2,z886,z4,z5]),(0,[z0,z1,z2,z715,z47,z5])]],
   [[(0,[z0,z1,z2,z3,z282,z5]),(0,[z887,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z808,z4,z5]),(0,[z0,z888,z2,z3,z4,z5]),(0,[z0,z121,z1,z2,z3,z5]),(0,[z1,z2,z889,z3,z4,z5])],[(0,[z147,z725,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z890,z5]),(0,[z0,z235,z2,z223,z3,z5]),(0,[z0,z331,z1,z2,z133,z3]),(0,[z1,z2,z3,z4,z5,z891]),(0,[z0,z1,z2,z3,z837,z207])],[(0,[z0,z1,z2,z3,z892,z5]),(0,[z116,z0,z1,z2,z104,z4]),(0,[z0,z1,z2,z893,z3,z5]),(0,[z43,z0,z1,z7,z3,z4]),(0,[z0,z1,z2,z3,z4,z894]),(0,[z0,z1,z3,z4,z895,z5]),(0,[z896,z0,z1,z2,z3,z5]),(0,[z0,z897,z1,z2,z3,z5]),(0,[z0,z1,z3,z4,z27,z741])],[(0,[z78,z1,z2,z480,z4,z5]),(0,[z0,z1,z2,z898,z3,z5]),(0,[z0,z1,z2,z3,z4,z899]),(0,[z900,z1,z2,z3,z4,z5]),(0,[z901,z1,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z244,z5]),(0,[z46,z0,z1,z2,z141,z4])]],
   [[(0,[z1,z2,z3,z33,z259,z5]),(0,[z0,z218,z1,z2,z3,z4]),(0,[z0,z32,z689,z2,z3,z5]),(0,[z0,z233,z2,z3,z4,z156]),(1,[z0,z1,z2,z715,z5])],[(0,[z88,z181,z0,z2,z3,z4]),(0,[z0,z1,z7,z3,z4,z38]),(0,[z0,z1,z103,z3,z4,z38]),(0,[z0,z242,z1,z2,z4,z8])],[(0,[z0,z1,z2,z902,z4,z5]),(0,[z0,z1,z2,z3,z903,z5]),(0,[z0,z1,z2,z4,z904,z5]),(0,[z0,z326,z2,z3,z36,z5]),(0,[z0,z1,z2,z3,z4,z905])],[(0,[z1,z2,z3,z742,z4,z5]),(0,[z0,z1,z2,z906,z4,z5]),(0,[z0,z1,z2,z3,z907,z5]),(0,[z0,z1,z3,z4,z908,z5]),(0,[z909,z0,z1,z3,z4,z5]),(0,[z910,z1,z2,z3,z4,z5]),(0,[z1,z2,z911,z3,z4,z5]),(0,[z0,z1,z2,z108,z4,z28])]],
   [[(0,[z0,z1,z2,z912,z4,z5]),(0,[z0,z1,z2,z3,z913,z5]),(0,[z0,z1,z2,z914,z4,z5]),(0,[z78,z83,z1,z2,z61,z5]),(0,[z78,z180,z1,z2,z4,z5]),(0,[z64,z1,z2,z3,z4,z345]),(1,[z0,z2,z3,z4,z760])],[(0,[z915,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z916,z5]),(0,[z0,z135,z1,z2,z4,z28])],[(0,[z0,z1,z2,z3,z4,z917]),(0,[z22,z725,z2,z3,z4,z5]),(0,[z0,z918,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z919,z5]),(0,[z0,z1,z2,z3,z920,z5]),(0,[z0,z218,z1,z2,z167,z3]),(0,[z0,z1,z172,z744,z4,z5]),(0,[z0,z1,z103,z4,z51,z19])],[(0,[z0,z1,z2,z921,z4,z5]),(0,[z0,z1,z2,z3,z4,z922]),(0,[z0,z1,z2,z923,z3,z5]),(0,[z0,z1,z2,z3,z4,z924]),(0,[z254,z0,z2,z255,z4,z5]),(0,[z0,z1,z2,z108,z129,z4]),(0,[z0,z1,z2,z3,z4,z925])]],
   [[(0,[z926,z1,z2,z3,z4,z5]),(0,[z0,z233,z2,z3,z4,z183])],[(0,[z116,z57,z1,z10,z4,z5]),(0,[z78,z1,z2,z60,z3,z5]),(0,[z0,z1,z2,z4,z927,z5]),(0,[z46,z0,z1,z113,z4,z352]),(0,[z0,z1,z928,z3,z4,z5]),(0,[z0,z1,z2,z71,z3,z72])],[(0,[z0,z1,z2,z3,z4,z929]),(0,[z0,z2,z851,z162,z4,z5]),(0,[z0,z2,z3,z36,z722,z5])],[(0,[z0,z1,z2,z930,z3,z5]),(0,[z0,z1,z2,z3,z4,z931]),(0,[z1,z761,z10,z3,z4,z5]),(0,[z0,z1,z2,z932,z3,z4]),(0,[z0,z933,z2,z3,z4,z5]),(0,[z0,z1,z20,z204,z3,z5]),(0,[z333,z1,z2,z3,z33,z5]),(0,[z1,z2,z3,z4,z793,z65]),(0,[z934,z1,z2,z3,z4,z5]),(0,[z0,z935,z2,z3,z4,z5])]],
   [[(0,[z1,z725,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z936,z5]),(0,[z0,z937,z2,z3,z4,z5]),(0,[z1,z2,z3,z33,z742,z5]),(0,[z0,z1,z133,z3,z243,z4]),(0,[z0,z143,z1,z2,z676,z5]),(0,[z0,z1,z3,z4,z5,z463])],[(0,[z0,z1,z938,z3,z4,z5]),(0,[z0,z1,z235,z2,z3,z5]),(0,[z161,z0,z218,z1,z3,z4]),(0,[z0,z1,z2,z3,z4,z939])],[(0,[z64,z367,z1,z2,z3,z4]),(0,[z0,z1,z2,z940,z4,z5]),(0,[z0,z1,z7,z3,z4,z27])],[(0,[z46,z0,z1,z598,z4,z5]),(0,[z941,z1,z2,z3,z4,z5]),(0,[z0,z1,z103,z3,z4,z19]),(0,[z109,z1,z2,z95,z3,z5])]],
   [[(0,[z13,z0,z268,z3,z4,z5]),(0,[z0,z1,z2,z3,z942,z5]),(0,[z57,z1,z10,z3,z4,z5]),(0,[z46,z0,z1,z141,z3,z4]),(0,[z0,z1,z2,z3,z4,z741])],[(0,[z1,z2,z79,z568,z4,z5]),(0,[z130,z1,z91,z3,z4,z5]),(0,[z57,z149,z1,z10,z3,z5]),(0,[z0,z1,z2,z3,z943,z5]),(0,[z294,z2,z544,z162,z4,z5]),(0,[z25,z0,z169,z2,z3,z5])],[(0,[z0,z1,z2,z944,z4,z5]),(0,[z88,z0,z1,z2,z9,z4]),(0,[z78,z1,z2,z686,z4,z5]),(0,[z43,z1,z2,z3,z4,z793]),(0,[z0,z1,z2,z945,z4,z5]),(0,[z1,z2,z946,z3,z4,z5]),(0,[z0,z1,z3,z4,z27,z38]),(0,[z0,z1,z2,z744,z4,z5]),(0,[z251,z0,z242,z1,z2,z4]),(0,[z25,z0,z1,z3,z21,z5])],[(1,[z1,z761,z3,z4,z5]),(0,[z0,z2,z223,z9,z4,z5]),(0,[z0,z1,z2,z3,z4,z947]),(0,[z0,z1,z2,z3,z948,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z949]),(0,[z0,z1,z2,z3,z950,z5]),(0,[z0,z1,z235,z2,z104,z3]),(0,[z88,z0,z1,z235,z2,z3]),(0,[z0,z32,z2,z3,z438,z5]),(0,[z0,z1,z2,z3,z4,z951]),(1,[z0,z135,z1,z103,z4]),(0,[z0,z135,z1,z2,z4,z8])],[(0,[z0,z1,z2,z952,z3,z5]),(0,[z0,z1,z2,z3,z953,z5]),(0,[z0,z1,z2,z60,z3,z5]),(0,[z0,z1,z172,z160,z4,z5]),(0,[z0,z954,z1,z2,z3,z4]),(0,[z0,z1,z15,z4,z5,z199]),(0,[z0,z955,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z956,z2,z3,z5]),(0,[z55,z22,z2,z3,z184,z5]),(0,[z254,z0,z2,z851,z4,z5]),(0,[z0,z135,z18,z1,z2,z4]),(0,[z0,z1,z2,z3,z4,z957]),(0,[z958,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z959,z5]),(0,[z0,z1,z2,z108,z358,z4]),(0,[z0,z242,z1,z7,z2,z4])],[(0,[z0,z1,z2,z3,z5,z960]),(0,[z0,z1,z2,z961,z4,z5]),(0,[z0,z1,z962,z3,z4,z5]),(0,[z132,z0,z1,z378,z3,z4]),(0,[z13,z0,z14,z3,z4,z5]),(0,[z0,z66,z3,z665,z4,z5]),(0,[z0,z1,z3,z26,z739,z5])]],
   [[(0,[z0,z1,z2,z3,z963,z5]),(0,[z0,z1,z2,z3,z964,z5]),(0,[z0,z66,z803,z3,z4,z5]),(0,[z166,z294,z2,z162,z4,z5]),(0,[z965,z1,z2,z3,z4,z5]),(1,[z46,z0,z1,z141,z4]),(0,[z46,z0,z1,z141,z113,z4])],[(0,[z0,z1,z2,z3,z4,z966]),(0,[z0,z1,z2,z3,z967,z5]),(0,[z116,z149,z0,z1,z2,z5]),(1,[z1,z2,z808,z4,z5]),(0,[z0,z1,z968,z3,z4,z5]),(0,[z13,z0,z121,z14,z3,z5]),(0,[z969,z1,z2,z3,z4,z5]),(0,[z0,z242,z1,z2,z4,z38]),(0,[z46,z0,z1,z4,z467,z5]),(0,[z0,z1,z172,z4,z703,z5])],[(0,[z147,z264,z23,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z970]),(0,[z0,z971,z1,z2,z4,z5]),(0,[z0,z972,z1,z2,z3,z4]),(0,[z161,z1,z3,z544,z4,z5]),(0,[z0,z1,z2,z167,z133,z3])],[(0,[z0,z973,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z974,z5]),(0,[z0,z1,z2,z3,z975,z5]),(0,[z149,z0,z1,z2,z9,z5]),(0,[z331,z1,z2,z3,z544,z5])]],
   [[(0,[z0,z2,z3,z976,z4,z5]),(0,[z0,z1,z3,z4,z5,z977]),(0,[z0,z1,z2,z851,z4,z5]),(0,[z0,z1,z978,z3,z4,z5]),(0,[z0,z1,z2,z3,z715,z5]),(0,[z0,z1,z7,z108,z3,z4])],[(0,[z0,z979,z1,z2,z3,z5]),(0,[z181,z149,z0,z2,z3,z5]),(0,[z117,z1,z2,z808,z4,z5]),(0,[z84,z1,z2,z3,z200,z5]),(0,[z166,z218,z1,z2,z3,z4]),(0,[z46,z0,z1,z473,z113,z4]),(0,[z0,z1,z2,z3,z250,z837])],[(0,[z0,z1,z980,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z308]),(0,[z981,z1,z2,z3,z4,z5]),(0,[z161,z0,z1,z3,z4,z5]),(0,[z166,z331,z1,z2,z3,z5]),(0,[z0,z1,z2,z167,z3,z5]),(0,[z0,z18,z2,z3,z4,z197]),(0,[z46,z0,z1,z113,z4,z38]),(0,[z0,z1,z2,z4,z982,z5])],[(0,[z0,z1,z2,z983,z3,z4]),(0,[z55,z725,z2,z3,z4,z5]),(0,[z0,z1,z2,z984,z4,z5]),(0,[z150,z1,z2,z3,z742,z5]),(0,[z985,z0,z1,z2,z4,z5]),(0,[z43,z1,z2,z560,z3,z4]),(0,[z0,z1,z2,z3,z4,z986]),(0,[z0,z1,z2,z3,z987,z5]),(0,[z0,z1,z3,z4,z741,z5]),(0,[z988,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z837,z5])]],
   [[(0,[z0,z35,z2,z3,z501,z5]),(0,[z0,z1,z2,z989,z4,z5]),(0,[z0,z1,z2,z990,z4,z5]),(0,[z0,z1,z2,z3,z991,z5]),(0,[z117,z1,z2,z361,z4,z5]),(0,[z0,z218,z294,z2,z162,z4]),(0,[z1,z2,z3,z992,z4,z5]),(0,[z0,z2,z3,z4,z5,z760]),(0,[z0,z1,z172,z15,z4,z5]),(0,[z46,z0,z1,z279,z4,z5]),(0,[z0,z1,z2,z3,z739,z5]),(0,[z0,z2,z3,z4,z5,z993])],[(0,[z0,z994,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z995]),(0,[z0,z331,z294,z2,z162,z5]),(0,[z0,z1,z2,z4,z5,z807])],[(0,[z147,z23,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z996]),(0,[z0,z997,z2,z3,z4,z5]),(0,[z0,z1,z998,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z999]),(0,[z0,z1,z172,z2,z141,z4]),(0,[z0,z135,z1,z103,z4,z5])],[(0,[z150,z1,z2,z3,z613,z5]),(0,[z150,z1,z2,z498,z3,z5]),(0,[z1000,z1,z2,z3,z4,z5]),(0,[z0,z1001,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z760]),(0,[z25,z0,z169,z3,z21,z5])]],
   [[(0,[z1,z2,z3,z544,z4,z5]),(0,[z88,z57,z1,z10,z3,z4]),(0,[z0,z2,z3,z4,z1002,z5]),(0,[z0,z1,z2,z128,z3,z5]),(0,[z0,z1,z2,z3,z1003,z5]),(0,[z0,z1,z2,z3,z4,z38]),(0,[z0,z1,z2,z3,z4,z1004]),(0,[z46,z0,z1,z141,z4,z5]),(0,[z0,z1005,z2,z3,z4,z5])],[(0,[z88,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1006,z3,z5]),(0,[z0,z2,z3,z36,z567,z5]),(0,[z1,z2,z133,z3,z544,z4]),(0,[z0,z1,z103,z384,z3,z4]),(1,[z0,z1,z2,z3,z837])],[(0,[z0,z1,z2,z3,z4,z1007]),(0,[z161,z0,z1,z167,z3,z5]),(0,[z0,z32,z2,z3,z136,z5]),(0,[z1008,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z72,z837])],[(0,[z0,z1,z1009,z3,z4,z5]),(0,[z0,z1,z2,z3,z1010,z5]),(0,[z0,z2,z3,z1011,z4,z5]),(0,[z1,z2,z95,z270,z47,z5])]],
   [[(0,[z0,z1,z2,z1012,z3,z5]),(0,[z147,z229,z23,z2,z3,z4]),(0,[z13,z0,z334,z3,z4,z5]),(0,[z25,z0,z1,z334,z3,z5]),(0,[z0,z2,z3,z4,z156,z760]),(0,[z0,z242,z1,z2,z277,z4])],[(0,[z55,z22,z2,z3,z501,z5]),(0,[z0,z1,z2,z3,z1013,z5]),(0,[z116,z181,z0,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z1014]),(0,[z0,z1,z1015,z3,z4,z5]),(0,[z0,z143,z1,z2,z451,z5]),(0,[z1016,z0,z1,z2,z3,z4]),(0,[z0,z2,z803,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1017]),(0,[z0,z1018,z2,z3,z4,z5]),(0,[z0,z143,z1,z2,z158,z5]),(0,[z1,z2,z3,z4,z1019,z5])],[(0,[z0,z1,z2,z1020,z3,z4]),(0,[z0,z1,z2,z1021,z3,z5]),(0,[z0,z1022,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z1023]),(0,[z1024,z1,z2,z3,z4,z5]),(0,[z0,z1,z103,z3,z4,z741]),(0,[z0,z143,z1,z2,z715,z5]),(0,[z0,z1,z2,z3,z4,z837])],[(0,[z0,z1,z2,z3,z1025,z5]),(0,[z181,z0,z235,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z1026]),(0,[z0,z1027,z1,z2,z3,z4]),(0,[z0,z169,z2,z3,z4,z5]),(0,[z0,z1028,z1,z2,z3,z5]),(0,[z0,z242,z1,z2,z4,z807])]],
   [[(0,[z0,z1029,z1,z2,z3,z4]),(0,[z117,z1,z2,z79,z4,z5]),(0,[z43,z1,z2,z3,z4,z65]),(0,[z0,z66,z35,z3,z4,z5]),(0,[z0,z1,z2,z3,z1030,z5]),(0,[z0,z135,z1,z2,z4,z38])],[(0,[z116,z0,z2,z223,z4,z5]),(0,[z0,z1,z1031,z3,z4,z5]),(0,[z0,z1032,z2,z3,z4,z5]),(0,[z0,z294,z243,z162,z4,z5]),(0,[z0,z18,z608,z2,z3,z4]),(0,[z46,z0,z242,z1,z103,z4])],[(0,[z0,z1,z2,z3,z1033,z5]),(0,[z1,z761,z2,z3,z4,z5]),(0,[z0,z83,z1,z2,z3,z5]),(0,[z0,z32,z2,z3,z502,z5]),(0,[z0,z1,z2,z1034,z4,z5]),(0,[z13,z0,z803,z3,z4,z5]),(0,[z161,z0,z331,z1,z3,z5]),(0,[z0,z1,z2,z3,z1035,z5]),(0,[z0,z32,z2,z3,z722,z5]),(0,[z0,z1,z2,z1036,z3,z4])],[(0,[z0,z1,z2,z3,z1037,z5]),(0,[z1,z2,z3,z4,z793,z5]),(0,[z0,z294,z2,z851,z4,z5])]],
   [[(0,[z0,z1,z2,z1038,z4,z5]),(0,[z0,z1,z2,z3,z4,z1039]),(0,[z0,z1,z2,z133,z3,z4]),(0,[z428,z0,z32,z2,z3,z5]),(0,[z0,z1,z7,z3,z4,z5]),(0,[z323,z0,z1,z3,z4,z27])],[(0,[z0,z1,z2,z1040,z4,z5]),(0,[z0,z1,z2,z3,z4,z1041]),(0,[z0,z81,z2,z3,z552,z5]),(0,[z0,z1,z2,z1042,z3,z4]),(0,[z1043,z0,z1,z3,z4,z5]),(0,[z0,z1,z2,z1044,z3,z5])],[(0,[z1045,z0,z1,z2,z3,z4]),(0,[z1046,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1047]),(0,[z0,z1,z761,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1048]),(0,[z161,z166,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1049]),(0,[z0,z1,z3,z4,z1050,z5]),(0,[z0,z1,z2,z564,z4,z28])]],
   [[(0,[z181,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1051,z5]),(0,[z0,z1,z2,z1052,z3,z5]),(0,[z0,z1053,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z437]),(0,[z0,z1,z103,z208,z3,z4]),(0,[z0,z1,z2,z3,z1054,z5])],[(0,[z0,z1055,z2,z3,z4,z5]),(0,[z0,z35,z3,z4,z226,z5])],[(0,[z0,z1,z1056,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1057]),(0,[z0,z1,z2,z3,z4,z1058]),(0,[z0,z1,z2,z3,z4,z1059]),(0,[z0,z1060,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z807])],[(0,[z147,z368,z2,z3,z4,z5]),(0,[z1061,z0,z1,z3,z4,z5]),(0,[z1062,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1063]),(0,[z0,z81,z2,z3,z722,z5]),(0,[z109,z143,z1,z2,z3,z5])]],
   [[(0,[z1,z2,z3,z808,z4,z5]),(1,[z1,z2,z3,z4,z793]),(0,[z1064,z1,z2,z3,z4,z5]),(0,[z0,z294,z2,z162,z4,z5]),(0,[z1,z3,z544,z243,z4,z5]),(0,[z161,z0,z1,z133,z3,z4]),(0,[z0,z135,z233,z1,z2,z4])],[(0,[z0,z1,z2,z3,z4,z1065]),(0,[z55,z2,z34,z3,z4,z5]),(0,[z0,z1,z2,z1066,z3,z4]),(0,[z0,z1,z2,z1067,z3,z5]),(0,[z1068,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z739,z5])],[(0,[z0,z1,z1069,z3,z4,z5]),(0,[z55,z22,z2,z3,z327,z5]),(0,[z0,z1,z2,z3,z1070,z5]),(1,[z0,z2,z851,z4,z5]),(0,[z1071,z1,z2,z3,z4,z5]),(0,[z0,z1072,z2,z3,z4,z5]),(0,[z46,z0,z1,z4,z27,z28]),(0,[z0,z1,z20,z3,z26,z5]),(0,[z0,z1,z2,z95,z47,z5])],[(0,[z0,z1,z2,z1073,z4,z5]),(0,[z0,z1,z2,z1074,z3,z5]),(0,[z1075,z0,z1,z2,z3,z5]),(0,[z166,z1,z2,z167,z3,z5]),(0,[z0,z1,z3,z4,z741,z19])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 4 128 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 554) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 554).take 472) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1026)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [554, 472] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_nil pbend))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 92).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 92).take 36).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 128)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [92, 36] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 4) (nb2 := 128) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_123278

theorem PEqualNP.Outside.L_meta_123278 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_123278.solve