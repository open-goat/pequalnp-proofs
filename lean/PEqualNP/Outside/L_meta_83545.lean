import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83545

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
  Nat.testBit (3939033088 * 2 ^ 32 + 3904954368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x4842be1f0c6fc61a#64 ++ 0x890857c3e18df8c3#64 ++ 0xede7fe3f1cffc63a#64 ++ 0xddbcffc7e39ff8c7#64 : BitVec 256),
   (0x040982ef6116dec1#64 ++ 0x8081305dec22dbd8#64 ++ 0x76f987ffe31fffc7#64 ++ 0x6edf30fffc63fff8#64 : BitVec 256),
   (0x02360741b6a16b68#64 ++ 0x4046c0e836d42d6d#64 ++ 0x7ffe07c3ffe1ffff#64 ++ 0xefffc0f87ffc3fff#64 : BitVec 256),
   (0x217dd802dbda05b0#64 ++ 0x242fbb005b7b40b6#64 ++ 0xbf7ff803fffe07fb#64 ++ 0xf7efff007fffc0ff#64 : BitVec 256),
   (0xe0bf6db403fdb000#64 ++ 0x1c17edb6807fb600#64 ++ 0xc7fffffc03fff804#64 ++ 0x78ffffff807fff00#64 : BitVec 256),
   (0x1fdff7fbfc000000#64 ++ 0x03fbfeff7f800000#64 ++ 0xf85ffffffc000000#64 ++ 0x7f0bffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [14, 13]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0009800241120480 0x0001300048224090 0x36798003e31e07c3 0x66cf30007c63c0f8

def z1 : W := mkw 0x02360741b6a16b68 0x4046c0e836d42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z2 : W := mkw 0x040982ef6116dec1 0x8081305dec22dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z3 : W := mkw 0x1fdff7fbfc000000 0x03fbfeff7f800000 0xf85ffffffc000000 0x7f0bffffff800000

def z4 : W := mkw 0x217dd802dbda05b0 0x242fbb005b7b40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z5 : W := mkw 0x4842be1f0c6fc61a 0x890857c3e18df8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z6 : W := mkw 0xe0bf6db403fdb000 0x1c17edb6807fb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z7 : W := mkw 0x009f65b000000000 0x0013ecb600000000 0xc05ffffc00000000 0x780bffff80000000

def z8 : W := mkw 0x0842b61b0c000000 0x010856c361800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z9 : W := mkw 0x0c4bb6ff6d16dec1 0x818976dfeda2dbd8 0xfeffffffff1fffc7 0x7fdfffffffe3fff8

def z10 : W := mkw 0xe1f67d109ae92130 0x3c3ecfa2135d2426 0x890678001ce00038 0x9120cf00039c0007

def z11 : W := mkw 0xe1fffdb6dbffb5b0 0x3c3fffb6db7ff6b6 0xffffffffffffffff 0xffffffffffffffff

def z12 : W := mkw 0x4a763f51bee96b7a 0x494ec7ea37dd2d6f 0xfffe7fc3ffe1ffff 0xffffcff87ffc3fff

def z13 : W := mkw 0xe020080403fffec1 0x9c040100807fffd8 0x07a0000003ffffc7 0x00f40000007ffff8

def z14 : W := mkw 0x0034000092800120 0x0006800012500024 0x3f7e0003ffe007fb 0xe7efc0007ffc00ff

def z15 : W := mkw 0x4842b61f0c25c20a 0x890856c3e184b841 0xe8c7fe3f1c01c000 0x5d18ffc7e3803800

def z16 : W := mkw 0x1ffff7fbfea16b68 0x43fffeff7fd42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z17 : W := mkw 0xe020080403fdb000 0x1c040100807fb600 0x07a0000003fff804 0x00f40000007fff00

def z18 : W := mkw 0x213d4000d39001a0 0x2427a8001a720034 0x12180000e30001c1 0x224300001c600038

def z19 : W := mkw 0x4840b81e084e8412 0x89081703c109d082 0x8001f83c001e0000 0x10003f078003c000

def z20 : W := mkw 0x257ddaeffbdedff1 0xa4afbb5dff7bdbfe 0xffffffffffffffff 0xffffffffffffffff

def z21 : W := mkw 0x003f05a403b5b000 0x0007e0b48076b600 0x47ff87fc03fff804 0x68fff0ff807fff00

def z22 : W := mkw 0xfdc9f8be495c9000 0x1fb93f17c92b9200 0x8001f83c001e0000 0x10003f078003c000

def z23 : W := mkw 0x4802261d0425c20a 0x890044c3a084b841 0x4080063c0001c000 0x081000c780003800

def z24 : W := mkw 0x0236050096a12128 0x4046c0a012d42425 0x090600001ce00038 0x8120c000039c0007

def z25 : W := mkw 0xe08968b4015c9000 0x1c112d16802b9200 0xc6f9fffc031ff804 0x78df3fff8063ff00

def z26 : W := mkw 0x017dd002da800120 0x002fba005b500024 0xbf7ff803ffe007fb 0xf7efff007ffc00ff

def z27 : W := mkw 0x040900e0611018c1 0x0081201c0c220318 0x121801c0e30039c5 0x224300381c600738

def z28 : W := mkw 0x02000241b4004b68 0x404000483680096d 0x38000003fc0007fb 0x870000007f8000ff

def z29 : W := mkw 0xe2bf6ff5b7fdfb68 0x5c57edfeb6ffbf6d 0xffffffffffffffff 0xffffffffffffffff

def z30 : W := mkw 0x1ec2b7fb2c000000 0x03d856ff65800000 0xe847ffff1c000000 0x5d08ffffe3800000

def z31 : W := mkw 0xe020080403fff61a 0x9c040100807ffec3 0x07a0000003fffe3e 0x80f40000007fffc7

def z32 : W := mkw 0x0840920b0c02461a 0x81081241618048c3 0x280000031c00063a 0x85000000638000c7

def z33 : W := mkw 0x2020080003da05b0 0x24040100007b40b6 0x0720000003fe07fb 0x80e40000007fc0ff

def z34 : W := mkw 0x0020000002a16b68 0x4004000000542d6d 0x07a0000003e1ffff 0x80f40000007c3fff

def z35 : W := mkw 0x203f4d0003f92000 0x0407e9a0007f2400 0xc7ffffc003fff804 0x78fffff8007fff00

def z36 : W := mkw 0x000000040116dec1 0x800000008022dbd8 0x06a00000031fffc7 0x00d400000063fff8

def z37 : W := mkw 0x1bd675109c000000 0x037acea213800000 0x880678001c000000 0x1100cf0003800000

def z38 : W := mkw 0x01409002d80205b0 0x202812005b0040b6 0x38000003fc0007fb 0x870000007f8000ff

def z39 : W := mkw 0x1bd6f71b9c000000 0x037adee373800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z40 : W := mkw 0x40022c14006d8000 0x08004582800db000 0xc5e7fe3c00ffc000 0x58bcffc7801ff800

def z41 : W := mkw 0xc08225b40025b000 0x181044b68004b600 0x408007fc0001f804 0x081000ff80003f00

def z42 : W := mkw 0x5fdffffffc6d8000 0x0bfbffffff8db000 0xfdfffffffcffc000 0x7fbfffffff9ff800

def z43 : W := mkw 0x4a763d109ee9213a 0x494ec7a213dd2427 0x890678001ce00038 0x9120cf00039c0007

def z44 : W := mkw 0x4a76bf5fbeefef7a 0xc94ed7ebf7ddfdef 0xffffffffffffffff 0xffffffffffffffff

def z45 : W := mkw 0x217458009ac80130 0x242e8b0013590026 0x890678001ce00038 0x9120cf00039c0007

def z46 : W := mkw 0x063f87eff7b7ffe9 0xc0c7f0fdfef6fffd 0x7fff87ffffffffff 0xeffff0ffffffffff

def z47 : W := mkw 0x1dc9f0ba48000000 0x03b93e1749000000 0x8001f83c00000000 0x10003f0780000000

def z48 : W := mkw 0x1e8227f924000000 0x03d044ff24800000 0x400007fc00000000 0x080000ff80000000

def z49 : W := mkw 0x48dfffbf0c6fc61a 0x891bfff7e18df8c3 0xedffffff1cffc63a 0xfdbfffffe39ff8c7

def z50 : W := mkw 0x203d480003d80000 0x0407a900007b0000 0x877ff80003fe0000 0x70efff00007fc000

def z51 : W := mkw 0x000000a400049000 0x0000001480009200 0x408007fc0001f804 0x081000ff80003f00

def z52 : W := mkw 0x02160741b4000000 0x0042c0e836800000 0x785e07c3fc000000 0x6f0bc0f87f800000

def z53 : W := mkw 0x0202074124216a48 0x404040e824842d49 0x408007c00001f804 0x081000f800003f00

def z54 : W := mkw 0x1dddf0bad8000000 0x03bbbe175b000000 0xb85ff83ffc000000 0x770bff07ff800000

def z55 : W := mkw 0x0002060104214208 0x000040c020842841 0x6de606031ce1c63a 0xcdbcc0c0639c38c7

def z56 : W := mkw 0x0400824b60024ec1 0x808010496c0049d8 0x30000003e00007c3 0x060000007c0000f8

def z57 : W := mkw 0xe08968b4015c9000 0x1c112d16802b9200 0x8001f83c001e0000 0x10003f078003c000

def z58 : W := mkw 0x179dc3ebf0000000 0x02f3b87d7e000000 0x705987ffe0000000 0x6e0b30fffc000000

def z59 : W := mkw 0x0040900208020410 0x0008120041004082 0x280000031c00063a 0x85000000638000c7

def z60 : W := mkw 0x00bf65b002a12000 0x0017ecb600542400 0xc7fffffc03e1f804 0x78ffffff807c3f00

def z61 : W := mkw 0x22360f41b7fb6ff8 0x6446c1e836ff6dff 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z62 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z63 : W := mkw 0x0236070196a16328 0x4046c0e032d42c65 0x6de606031ce1c63a 0xcdbcc0c0639c38c7

def z64 : W := mkw 0x00409802084a0410 0x0008130041094082 0xad67f8031cfe063a 0xd5acff00639fc0c7

def z65 : W := mkw 0x179d41e0f0000000 0x02f3a83c1e000000 0x101801c0e0000000 0x220300381c000000

def z66 : W := mkw 0x0000024120004a40 0x0000004824000948 0x76f807c3e301ffc7 0x6edf00f87c603ff8

def z67 : W := mkw 0x0a56b75bbc000000 0x014ad6eb77800000 0xf85ffffffc000000 0x7f0bffffff800000

def z68 : W := mkw 0x02340140b2802960 0x404680281650052c 0x121801c0e30039c5 0x224300381c600738

def z69 : W := mkw 0x1fdff7fbfc024ec1 0x83fbfeff7f8049d8 0xf85ffffffc0007c3 0x7f0bffffff8000f8

def z70 : W := mkw 0x40000804006fc61a 0x88000100800df8c3 0x05a0000000ffc63a 0x80b40000001ff8c7

def z71 : W := mkw 0xe2bf6df4b3fdb960 0x5c57edbe967fb72c 0xd7fffffce3fff9c5 0x7affffff9c7fff38

def z72 : W := mkw 0x04499aef695eded1 0x8089335ded2bdbda 0xffffffffffffffff 0xffffffffffffffff

def z73 : W := mkw 0xc00000040025b000 0x180000008004b600 0x008000000001f804 0x0010000000003f00

def z74 : W := mkw 0x040082ef2006de41 0x8080105de400dbc8 0x64e187ff001ffe06 0x4c9c30ffe003ffc0

def z75 : W := mkw 0x000900a401149000 0x0001201480229200 0x46f987fc031ff804 0x68df30ff8063ff00

def z76 : W := mkw 0x40000804006d8000 0x08000100800db000 0x05a0000000ffc000 0x00b40000001ff800

def z77 : W := mkw 0xc09f65b40025b000 0x1813ecb68004b600 0xc0dffffc0001f804 0x781bffff80003f00

def z78 : W := mkw 0x1f40924bfc000000 0x03e812497f800000 0x38000003fc000000 0x070000007f800000

def z79 : W := mkw 0x2149d802495a0490 0x24293b00492b4092 0x8001f800001e0000 0x10003f000003c000

def z80 : W := mkw 0xe2360f45b7fdfb68 0x5c46c1e8b6ffbf6d 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z81 : W := mkw 0x3ffffffbffda05b0 0x27ffffff7ffb40b6 0xff7ffffffffe07fb 0xffefffffffffc0ff

def z82 : W := mkw 0x000900a001101000 0x0001201400220200 0x021801c003003804 0x2043003800600700

def z83 : W := mkw 0x3fdffffbfd5a0490 0x27fbffff7fab4092 0xf85ffffffc1e0000 0x7f0bffffff83c000

def z84 : W := mkw 0x095ff61bdc000000 0x012bfec37b800000 0xf85ffe3ffc000000 0x7f0bffc7ff800000

def z85 : W := mkw 0x0036060196a14328 0x0006c0c032d42865 0x7ffe0603ffe1c7fb 0xefffc0c07ffc38ff

def z86 : W := mkw 0x1dc9f2ff6916dec1 0x83b93e5fed22dbd8 0xf6f9ffffe31fffc7 0x7edf3ffffc63fff8

def z87 : W := mkw 0x000902e52114da40 0x0001205ca4229b48 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z88 : W := mkw 0xa2bd41e0b3903960 0x5457a83c1672072c 0x121801c0e30039c5 0x224300381c600738

def z89 : W := mkw 0x040982eb60024ec1 0x8081305d6c0049d8 0x705987ffe00007c3 0x6e0b30fffc0000f8

def z90 : W := mkw 0xe0000804015c9000 0x1c000100802b9200 0x00000000001e0000 0x000000000003c000

def z91 : W := mkw 0xfffffffffffff61a 0x9ffffffffffffec3 0xfffffffffffffe3e 0xffffffffffffffc7

def z92 : W := mkw 0xe5fffffffbfffff1 0xbcbfffffff7ffffe 0xffffffffffffffff 0xffffffffffffffff

def z93 : W := mkw 0x040000e020001841 0x0080001c04000308 0x000001c000003804 0x0000003800000700

def z94 : W := mkw 0x409f6db4006d8000 0x0813edb6800db000 0xc5fffffc00ffc000 0x78bfffff801ff800

def z95 : W := mkw 0xe2bf6db497fdb128 0x5c57edb692ffb625 0xcffffffc1ffff83c 0xf9ffffff83ffff07

def z96 : W := mkw 0x040982eb60000000 0x0081305d6c000000 0x705987ffe0000000 0x6e0b30fffc000000

def z97 : W := mkw 0x040002ed2004da41 0x8080005da4009b48 0x408007fc0001f804 0x081000ff80003f00

def z98 : W := mkw 0x206098020bda05b0 0x240c1300417b40b6 0xaf67f8031ffe07fb 0xd5ecff0063ffc0ff

def z99 : W := mkw 0x237fdf43fffb6ff8 0x646ffbe87fff6dff 0xffffffc3ffffffff 0xfffffff87fffffff

def z100 : W := mkw 0xe03d480403fdb000 0x1c07a900807fb600 0x87fff80003fff804 0x70ffff00007fff00

def z101 : W := mkw 0x1fdff7fffd16dec1 0x83fbfeffffa2dbd8 0xfeffffffff1fffc7 0x7fdfffffffe3fff8

def z102 : W := mkw 0xa0bd41a003903000 0x1417a83400720600 0x021801c003003804 0x2043003800600700

def z103 : W := mkw 0x0000000000000000 0x0000000000000000 0x36780003e30007c3 0x66cf00007c6000f8

def z104 : W := mkw 0x040980ae41169481 0x80813015c822d290 0x0001803c001e0000 0x000030078003c000

def z105 : W := mkw 0x40000804017fdedb 0x88000100802ffbdb 0x07a0000003ffffff 0x80f40000007fffff

def z106 : W := mkw 0x0000024120000000 0x0000004824000000 0x705807c3e0000000 0x6e0b00f87c000000

def z107 : W := mkw 0x1e8227f924216a48 0x43d044ff24842d49 0x408007fc0001f804 0x081000ff80003f00

def z108 : W := mkw 0xfffffffffffdb000 0x1fffffffffffb600 0xfffffffffffff804 0x7fffffffffffff00

def z109 : W := mkw 0x055dd2eff916dec1 0x80abba5dff22dbd8 0xfeffffffff1fffc7 0x7fdfffffffe3fff8

def z110 : W := mkw 0x015dd002d8000000 0x002bba005b000000 0xb85ff803fc000000 0x770bff007f800000

def z111 : W := mkw 0x37bd41e0f39001a0 0x26f7a83c1e720034 0x121801c0e30001c1 0x224300381c600038

def z112 : W := mkw 0x1f76974bfea16b68 0x43eed2e97fd42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z113 : W := mkw 0x0000824f2006ce40 0x80001049e400d9c8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z114 : W := mkw 0x0202074124216a48 0x404040e824842d49 0x76f807c3e301ffc7 0x6edf00f87c603ff8

def z115 : W := mkw 0x48423c100c69001a 0x09084782018d2003 0x890678001ce00038 0x9120cf00039c0007

def z116 : W := mkw 0x217dd8a6dbde95b0 0x242fbb14db7bd2b6 0xffffffffffffffff 0xffffffffffffffff

def z117 : W := mkw 0x1fdff7fffc04da41 0x83fbfeffff809b48 0xf8dffffffc01f804 0x7f1bffffff803f00

def z118 : W := mkw 0x48409a0f0c6fc61a 0x89081341e18df8c3 0x2da000031cffc63a 0x85b40000639ff8c7

def z119 : W := mkw 0x0000800e00068400 0x80001001c000d080 0x0001803c001e0000 0x000030078003c000

def z120 : W := mkw 0x237dda43ffda4ff8 0x646fbb487ffb49ff 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z121 : W := mkw 0x03769743fea36ff8 0x606ed2e87fd46dff 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z122 : W := mkw 0x7fffffffffffc7ba 0xaffffffffffff8f7 0xffffffffffffc7fb 0xfffffffffffff8ff

def z123 : W := mkw 0x1dcbf6bb4c000000 0x03b97ed769800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z124 : W := mkw 0x1fd677f9bc000000 0x03faceff37800000 0xc8067ffc1c000000 0x1900cfff83800000

def z125 : W := mkw 0xe8ffffbf0ffff61a 0x9d1ffff7e1fffec3 0xefffffff1ffffe3e 0xfdffffffe3ffffc7

def z126 : W := mkw 0x02020741b4216b68 0x404040e836842d6d 0x788007c3fc01ffff 0x8f1000f87f803fff

def z127 : W := mkw 0x040002ed2004da41 0x8080005da4009b48 0x76f807ffe301ffc7 0x6edf00fffc603ff8

def z128 : W := mkw 0x4842be1f0d7fdedb 0x890857c3e1affbdb 0xefe7fe3f1fffffff 0xddfcffc7e3ffffff

def z129 : W := mkw 0xe0b66db402edb000 0x1c16cdb6805db600 0xc1867ffc00e1f804 0x1830cfff801c3f00

def z130 : W := mkw 0x203dc80243da0480 0x0407b900487b4090 0xb77ff803e3fe07c3 0x76efff007c7fc0f8

def z131 : W := mkw 0xe0bf6db403ffb5b0 0x3c17edb6807ff6b6 0xc7fffffc03ffffff 0xf8ffffff807fffff

def z132 : W := mkw 0xc48227fd2025fa41 0x989044ffa404bf48 0x408007fc0001f804 0x081000ff80003f00

def z133 : W := mkw 0xe1bf6db4d3fdb1a0 0x3c37edb69a7fb634 0xd7fffffce3fff9c5 0x7affffff9c7fff38

def z134 : W := mkw 0x0000000401169481 0x800000008022d290 0x00000000001e0000 0x000000000003c000

def z135 : W := mkw 0xe1fffdb64bffb490 0x3c3fffb6c97ff692 0xc7fffffc03fff804 0x78ffffff807fff00

def z136 : W := mkw 0x4002ae1f006fc600 0x880055c3e00df8c0 0xe5e7fe3f00ffc602 0x5cbcffc7e01ff8c0

def z137 : W := mkw 0x0040900208000000 0x0008120041000000 0xa847f8031c000000 0x5508ff0063800000

def z138 : W := mkw 0x4c4bbeff6d7fdedb 0x898977dfedaffbdb 0xffffffffffffffff 0xffffffffffffffff

def z139 : W := mkw 0xe2bf6ff527fdfa48 0x5c57edfea4ffbf49 0xc7fffffc03fff804 0x78ffffff807fff00

def z140 : W := mkw 0x1eb627f9b6a16b68 0x43d6c4ff36d42d6d 0x7ffe07ffffe1ffff 0xefffc0fffffc3fff

def z141 : W := mkw 0x233d4140f39029e0 0x6467a8281e72053c 0x121801c0e30039c5 0x224300381c600738

def z142 : W := mkw 0x0000000000214208 0x0000000000042841 0x05a0000000e1c63a 0x80b40000001c38c7

def z143 : W := mkw 0x0036050002a12000 0x0006c0a000542400 0x47fe07c003e1f804 0x68ffc0f8007c3f00

def z144 : W := mkw 0x1ffff7fbfea12000 0x03fffeff7fd42400 0xffffffffffe1f804 0x7ffffffffffc3f00

def z145 : W := mkw 0x217dd802dbda05b0 0x242fbb005b7b40b6 0x9219f800e31e01c1 0x32433f001c63c038

def z146 : W := mkw 0xe8ffffbf0ffdb000 0x1d1ffff7e1ffb600 0xefffffff1ffff804 0x7dffffffe3ffff00

def z147 : W := mkw 0xe0360d0403fdb000 0x1c06c1a0807fb600 0x47fe07c003fff804 0x68ffc0f8007fff00

def z148 : W := mkw 0xe020080403ffb5b0 0x3c040100807ff6b6 0x07a0000003ffffff 0x80f40000007fffff

def z149 : W := mkw 0x0000020104004208 0x0000004020800841 0x280000031c00063a 0x85000000638000c7

def z150 : W := mkw 0x694bfe1f4d7fc69a 0xad297fc3e9aff8d3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z151 : W := mkw 0x000000040006c600 0x800000008000d8c0 0x04a00000001fc602 0x009400000003f8c0

def z152 : W := mkw 0x0000820f0006c600 0x80001041e000d8c0 0x64e1863f001fc602 0x4c9c30c7e003f8c0

def z153 : W := mkw 0x02360741b6a16b68 0x4046c0e836d42d6d 0x39060003fce007fb 0x8720c0007f9c00ff

def z154 : W := mkw 0x0a76974bbea36f7a 0xc14ed2e977d46def 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z155 : W := mkw 0x0002060104000000 0x000040c020800000 0x684606031c000000 0x4d08c0c063800000

def z156 : W := mkw 0x0c4992ef6d16dedb 0x8189325deda2dbdb 0x7ef987ffff1fffff 0xefdf30ffffe3ffff

def z157 : W := mkw 0x00499802495a0490 0x00093300492b4092 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z158 : W := mkw 0x4842bc1e0c6f841a 0x89085783c18df083 0x8907f83c1cfe0038 0x9120ff07839fc007

def z159 : W := mkw 0x0234010092802120 0x4046802012500424 0x0000000000000000 0x0000000000000000

def z160 : W := mkw 0xc0b625b402a5b000 0x1816c4b68054b600 0x47fe07fc03e1f804 0x68ffc0ff807c3f00

def z161 : W := mkw 0x203d480093d80120 0x0407a900127b0024 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z162 : W := mkw 0x4842be1b0c69001a 0x090857c3618d2003 0xe947fe3f1ce00038 0xdd28ffc7e39c0007

def z163 : W := mkw 0x1bf675109ea12128 0x437ecea213d42425 0x890678001ce00038 0x9120cf00039c0007

def z164 : W := mkw 0x217dd802dbfb6ff8 0x642fbb005b7f6dff 0xbffff803ffffffff 0xf7ffff007fffffff

def z165 : W := mkw 0x0a40924bbc024f7a 0xc1481249778049ef 0x38000003fc0007fb 0x870000007f8000ff

def z166 : W := mkw 0x2020080403dedff1 0xa4040100807bdbfe 0x07a0000003ffffff 0x80f40000007fffff

def z167 : W := mkw 0x17bf47e1f6a16b68 0x42f7e8fc3ed42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z168 : W := mkw 0xe4bfefff63fffec1 0x9c97fdffec7fffd8 0xf7ffffffe3ffffc7 0x7efffffffc7ffff8

def z169 : W := mkw 0x5dcbfebf4c6fc61a 0x8bb97fd7e98df8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z170 : W := mkw 0x043d82eff396dfe1 0x8087b05dfe72dbfc 0x7fff87ffffffffff 0xeffff0ffffffffff

def z171 : W := mkw 0x0840b01a08000000 0x0108160341000000 0x8001f83c00000000 0x10003f0780000000

def z172 : W := mkw 0x5e8227fd2425c20a 0x8bd044ffa484b841 0x408007fc0001c000 0x081000ff80003800

def z173 : W := mkw 0x1f40924bfc02461a 0x83e812497f8048c3 0x38000003fc00063a 0x870000007f8000c7

def z174 : W := mkw 0x4c0ba6ff6537decb 0x898174dfeca6fbd9 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z175 : W := mkw 0x1fdff7fbfc0205b0 0x23fbfeff7f8040b6 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z176 : W := mkw 0x0036074122a16a40 0x0006c0e824542d48 0x77fe07c3e3e1ffc7 0x6effc0f87c7c3ff8

def z177 : W := mkw 0xe020080002e92000 0x1c040100005d2400 0x0100000000e00000 0x00200000001c0000

def z178 : W := mkw 0x4c4bbeff6c6fc61a 0x898977dfed8df8c3 0xfdfffffffcffc63a 0xffbfffffff9ff8c7

def z179 : W := mkw 0x1fdff7fbfc004a40 0x03fbfeff7f800948 0xfeffffffff01ffc7 0x7fdfffffffe03ff8

def z180 : W := mkw 0x697ffe1fdfffc7ba 0xad2fffc3fbfff8f7 0xfffffe3fffffc7fb 0xffffffc7fffff8ff

def z181 : W := mkw 0x4842be1f0c6d8000 0x090857c3e18db000 0xede7fe3f1cffc000 0x5dbcffc7e39ff800

def z182 : W := mkw 0x0940920bdc0247ba 0xa12812417b8048f7 0x38000003fc0007fb 0x870000007f8000ff

def z183 : W := mkw 0x1f42b65bfc000000 0x03e856cb7f800000 0xf847fe3ffc000000 0x5f08ffc7ff800000

def z184 : W := mkw 0x1ddff5ba48000000 0x03bbfeb749000000 0xc05ffffc00000000 0x780bffff80000000

def z185 : W := mkw 0x049fe7fb60000000 0x0093fcff6c000000 0xf05fffffe0000000 0x7e0bfffffc000000

def z186 : W := mkw 0xe2b66d1096e92128 0x5c56cda212dd2425 0x890678001ce00038 0x9120cf00039c0007

def z187 : W := mkw 0x0400824b60024ec1 0x808010496c0049d8 0x76f807c3e301ffc7 0x6edf00f87c603ff8

def z188 : W := mkw 0x0009820f4116c680 0x80013041e822d8d0 0x76f9863fe31fc7c3 0x6edf30c7fc63f8f8

def z189 : W := mkw 0x040982ef61169481 0x8081305dec22d290 0x705987ffe01e0000 0x6e0b30fffc03c000

def z190 : W := mkw 0xe0bf6db493fdb120 0x1c17edb6927fb624 0xffffffffffffffff 0xffffffffffffffff

def z191 : W := mkw 0xe0fffdb60bffb410 0x1c1fffb6c17ff682 0xefffffff1ffffe3e 0xfdffffffe3ffffc7

def z192 : W := mkw 0x0034000092800120 0x0006800012500024 0x12180000e30001c1 0x224300001c600038

def z193 : W := mkw 0x040002e920000000 0x0080005d24000000 0x400007fc00000000 0x080000ff80000000

def z194 : W := mkw 0xe1fffdb6dbfdb000 0x1c3fffb6db7fb600 0xfffffffffffff804 0x7fffffffffffff00

def z195 : W := mkw 0x3dfdf8badbda05b0 0x27bfbf175b7b40b6 0xbf7ff83ffffe07fb 0xf7efff07ffffc0ff

def z196 : W := mkw 0x0009824361124ec0 0x000130486c2249d8 0x76f987c3e31fffc7 0x6edf30f87c63fff8

def z197 : W := mkw 0xe4bfefff63fdb000 0x1c97fdffec7fb600 0xf7ffffffe3fff804 0x7efffffffc7fff00

def z198 : W := mkw 0x243dcaef63dedec1 0x8487b95dec7bdbd8 0xf7ffffffe3ffffc7 0x7efffffffc7ffff8

def z199 : W := mkw 0x237fdf43ffda05b0 0x246ffbe87ffb40b6 0xff7fffc3fffe07fb 0xffeffff87fffc0ff

def z200 : W := mkw 0x02360741b6a16b68 0x4046c0e836d42d6d 0x529807c0e301f9c5 0x2a5300f81c603f38

def z201 : W := mkw 0x4876be1f9eefc73a 0x890ed7c3f3ddf8e7 0xfffffe3fffffc7fb 0xffffffc7fffff8ff

def z202 : W := mkw 0x063f07e1f7b17be9 0x40c7e0fc3ef62f7d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z203 : W := mkw 0x1e8ba7fb64000000 0x03d174ff6c800000 0x705987ffe0000000 0x6e0b30fffc000000

def z204 : W := mkw 0x1c8020b800000000 0x0390041700000000 0x0000003c00000000 0x0000000780000000

def z205 : W := mkw 0x4840b81e086fc61a 0x89081703c10df8c3 0x85a1f83c00ffc63a 0x90b43f07801ff8c7

def z206 : W := mkw 0x203d400003900000 0x0407a80000720000 0x0218000003000000 0x2043000000600000

def z207 : W := mkw 0xe08b6cb4017d9000 0x1c116d96802fb200 0xc5e7fe3c00ffc000 0x58bcffc7801ff800

def z208 : W := mkw 0xa4bdc3ef6396fec1 0x9497b87dec72dfd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z209 : W := mkw 0x1ffff7fbfe800120 0x03fffeff7fd00024 0xff7fffffffe007fb 0xffeffffffffc00ff

def z210 : W := mkw 0x6d7ffeffffffdffb 0xadafffdffffffbff 0xffffffffffffffff 0xffffffffffffffff

def z211 : W := mkw 0x02340140b2802960 0x404680281650052c 0x3f7e01c3ffe03fff 0xe7efc0387ffc07ff

def z212 : W := mkw 0x02360745b7b7ffe9 0xc046c0e8b6f6fffd 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z213 : W := mkw 0xa0bd41a40394b000 0x1417a83480729600 0x46f987fc031ff804 0x68df30ff8063ff00

def z214 : W := mkw 0xe6bfeffff7ffffe9 0xdcd7fdfffefffffd 0xffffffffffffffff 0xffffffffffffffff

def z215 : W := mkw 0x0002040004210008 0x0000408000842001 0x090600001ce00038 0x8120c000039c0007

def z216 : W := mkw 0x4842bc1e086f8412 0x89085783c10df082 0xc5e7fe3c00ffc000 0x58bcffc7801ff800

def z217 : W := mkw 0x5ffffffffeefef7a 0xcbffffffffddfdef 0xffffffffffffffff 0xffffffffffffffff

def z218 : W := mkw 0x0400824b60000000 0x008010496c000000 0x30000003e0000000 0x060000007c000000

def z219 : W := mkw 0x040900e46116dec1 0x8081201c8c22dbd8 0x16b801c0e31fffc7 0x22d700381c63fff8

def z220 : W := mkw 0x0409824b61124ec1 0x808130496c2249d8 0x36798003e31e07c3 0x66cf30007c63c0f8

def z221 : W := mkw 0x0842960b0c23461a 0x810852c1618468c3 0x6de606031ce1c63a 0xcdbcc0c0639c38c7

def z222 : W := mkw 0x5ec2bfff2c6fc61a 0x8bd857ffe58df8c3 0xede7ffff1cffc63a 0xddbcffffe39ff8c7

def z223 : W := mkw 0x2169d8024bda05b0 0x242d3b00497b40b6 0x8721f80003fe07fb 0x90e43f00007fc0ff

def z224 : W := mkw 0xffdffffffd5c9000 0x1ffbffffffab9200 0xf85ffffffc1e0000 0x7f0bffffff83c000

def z225 : W := mkw 0x02360741b6a12128 0x4046c0e836d42425 0x795e07c3fce00038 0xef2bc0f87f9c0007

def z226 : W := mkw 0x1fdff7fbfd1018c1 0x03fbfeff7fa20318 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z227 : W := mkw 0x4840b81e084e8412 0x89081703c109d082 0xad67f83f1cfe063a 0xd5acff07e39fc0c7

def z228 : W := mkw 0xfbff7db49ffdb000 0x1f7fefb693ffb600 0xcffffffc1ffff804 0x79ffffff83ffff00

def z229 : W := mkw 0x400008000069001a 0x08000100000d2003 0x0100000000e00038 0x80200000001c0007

def z230 : W := mkw 0xdfdff7fffc25b000 0x1bfbfeffff84b600 0xf8dffffffc01f804 0x7f1bffffff803f00

def z231 : W := mkw 0x4840381008480012 0x0908070201090002 0x8000780000000000 0x10000f0000000000

def z232 : W := mkw 0x03409243fc024ff8 0x606812487f8049ff 0x38000003fc0007fb 0x870000007f8000ff

def z233 : W := mkw 0x0236874fb6a7ef68 0xc046d0e9f6d4fded 0x7fff87ffffffffff 0xeffff0ffffffffff

def z234 : W := mkw 0xc88227bd0425f20a 0x991044f7a084be41 0x408007fc0001f804 0x081000ff80003f00

def z235 : W := mkw 0x217fdd02dbfb25b0 0x242ffba05b7f64b6 0xffffffc3ffffffff 0xfffffff87fffffff

def z236 : W := mkw 0x4c49b8be495e9493 0x89893717c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z237 : W := mkw 0x0002241000000000 0x0000448200000000 0xc047fe3c00000000 0x5808ffc780000000

def z238 : W := mkw 0xfebf6ffd27fdb000 0x1fd7edffa4ffb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z239 : W := mkw 0x4042bc16086f8410 0x08085782c10df082 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z240 : W := mkw 0x1e9f67f924000000 0x03d3ecff24800000 0xc05ffffc00000000 0x780bffff80000000

def z241 : W := mkw 0x179f65f0f0000000 0x02f3ecbe1e000000 0xd05ffffce0000000 0x7a0bffff9c000000

def z242 : W := mkw 0x1dc9f0be49169481 0x83b93e17c922d290 0x8001f83c001e0000 0x10003f078003c000

def z243 : W := mkw 0x0000000400048000 0x0000000080009000 0x44e1863c001fc000 0x489c30c78003f800

def z244 : W := mkw 0x0000000090000120 0x0000000012000024 0x38000003fc0007fb 0x870000007f8000ff

def z245 : W := mkw 0xe08b6db4017db000 0x1c116db6802fb600 0xc081fffc001ff804 0x18103fff8003ff00

def z246 : W := mkw 0xe0bf6fb507fdf208 0x1c17edf6a0ffbe41 0xefffffff1ffffe3e 0xfdffffffe3ffffc7

def z247 : W := mkw 0x0802261904000000 0x010044c320800000 0x4000063c00000000 0x080000c780000000

def z248 : W := mkw 0x5fdffffffc6fc61a 0x8bfbffffff8df8c3 0xfdfffffffcffc63a 0xffbfffffff9ff8c7

def z249 : W := mkw 0x040982ef6004da41 0x8081305dec009b48 0x70d987ffe001f804 0x6e1b30fffc003f00

def z250 : W := mkw 0x6020080403ffc7ba 0xac040100807ff8f7 0x07a0000003ffc7fb 0x80f40000007ff8ff

def z251 : W := mkw 0x2134400092800120 0x2426880012500024 0x0000000000000000 0x0000000000000000

def z252 : W := mkw 0x1f4992ebfc000000 0x03e9325d7f800000 0x785987fffc000000 0x6f0b30ffff800000

def z253 : W := mkw 0x1bd67751bc000000 0x037aceea37800000 0xf85e7fc3fc000000 0x7f0bcff87f800000

def z254 : W := mkw 0x00409a0f084ec610 0x80081341e109d8c2 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z255 : W := mkw 0x0000820f0116dec1 0x80001041e022dbd8 0x66e1863f031fffc7 0x4cdc30c7e063fff8

def z256 : W := mkw 0x3ffff7fbff9001a0 0x27fffeff7ff20034 0xfa5fffffff0001c1 0x7f4bffffffe00038

def z257 : W := mkw 0x1f40924bfc0205b0 0x23e812497f8040b6 0x38000003fc0007fb 0x870000007f8000ff

def z258 : W := mkw 0x44098aef617fdedb 0x8881315dec2ffbdb 0x77f987ffe3ffffff 0xeeff30fffc7fffff

def z259 : W := mkw 0x3ffffffbffd80000 0x07ffffff7ffb0000 0xff7ffffffffe0000 0x7fefffffffffc000

def z260 : W := mkw 0x1d40900a48000000 0x03a8120149000000 0x0000000000000000 0x0000000000000000

def z261 : W := mkw 0x084010000c00001a 0x0108020001800003 0x080000001c000038 0x8100000003800007

def z262 : W := mkw 0xc0822db4006db000 0x181045b6800db600 0xc5e7fffc00fff804 0x58bcffff801fff00

def z263 : W := mkw 0x01dff5b2d8000000 0x003bfeb65b000000 0xf85ffffffc000000 0x7f0bffffff800000

def z264 : W := mkw 0x0009000001100000 0x0001200000220000 0x06798000031e0000 0x60cf30000063c000

def z265 : W := mkw 0x17ddd1e2f8000000 0x02fbba3c5f000000 0xb85ff9c3fc000000 0x770bff387f800000

def z266 : W := mkw 0x0400824f6006cec1 0x80801049ec00d9d8 0x74e1863fe01fc7c3 0x4e9c30c7fc03f8f8

def z267 : W := mkw 0x40020e05046fc61a 0x880041c0a08df8c3 0x6de606031cffc63a 0xcdbcc0c0639ff8c7

def z268 : W := mkw 0xe0bf6db403fdb000 0x1c17edb6807fb600 0x8107f83c00fe0000 0x1020ff07801fc000

def z269 : W := mkw 0x4802a61f0427c60a 0x890054c3e084f8c1 0x64e1863f001fc602 0x4c9c30c7e003f8c0

def z270 : W := mkw 0x2034080093da05b0 0x24068100127b40b6 0x3f7e0003fffe07fb 0xe7efc0007fffc0ff

def z271 : W := mkw 0xe8fffdbe0bffb412 0x9d1fffb7c17ff682 0xc7fffffc03fff804 0x78ffffff807fff00

def z272 : W := mkw 0x0540924bf8024ff1 0xa0a812497f0049fe 0x38000003fc0007fb 0x870000007f8000ff

def z273 : W := mkw 0x4c0226fd2425da4b 0x898044dfa484bb49 0x408007fc0001f804 0x081000ff80003f00

def z274 : W := mkw 0x040000ac00049001 0x8080001580009200 0x0000003c00000000 0x0000000780000000

def z275 : W := mkw 0x1fc9f2fbfc000000 0x03f93e5f7f800000 0xb801f83ffc000000 0x17003f07ff800000

def z276 : W := mkw 0x2149d802d95a05b0 0x24293b005b2b40b6 0xb801f803fc1e07fb 0x97003f007f83c0ff

def z277 : W := mkw 0xfbf67d109ee92000 0x1f7ecfa213dd2400 0x890678001ce00000 0x1120cf00039c0000

def z278 : W := mkw 0x1ffff7fbfea12128 0x43fffeff7fd42425 0xf95ffffffce00038 0xff2bffffff9c0007

def z279 : W := mkw 0x040982ef6006c600 0x8081305dec00d8c0 0x74f987ffe01fc602 0x6e9f30fffc03f8c0

def z280 : W := mkw 0x08409a0b0c4a461a 0x81081341618948c3 0xad67f8031cfe063a 0xd5acff00639fc0c7

def z281 : W := mkw 0x02200241b6a16b68 0x4044004836d42d6d 0x3fa00003ffe1ffff 0x87f400007ffc3fff

def z282 : W := mkw 0x0000820b00000000 0x0000104160000000 0x6041863f00000000 0x4c0830c7e0000000

def z283 : W := mkw 0x1f40924bfc004b68 0x43e812497f80096d 0x38000003fc0007fb 0x870000007f8000ff

def z284 : W := mkw 0x04000040600008c1 0x008000080c000118 0x10000000e00001c1 0x020000001c000038

def z285 : W := mkw 0xa0bf65b003903000 0x1417ecb600720600 0xc25ffffc03003804 0x784bffff80600700

def z286 : W := mkw 0x0036070106a16208 0x0006c0e020d42c41 0x6ffe07c31fe1fe3e 0xedffc0f863fc3fc7

def z287 : W := mkw 0x48022e1d046dc20a 0x890045c3a08db841 0xc5e7fe3c00ffc000 0x58bcffc7801ff800

def z288 : W := mkw 0x4a56bf5fbc6fc61a 0x894ad7ebf78df8c3 0xfdfffffffcffc63a 0xffbfffffff9ff8c7

def z289 : W := mkw 0x040b86ef6537dec9 0x808170ddeca6fbd9 0x7fff87ffffffffff 0xeffff0ffffffffff

def z290 : W := mkw 0xe0bf6db403fff61a 0x9c17edb6807ffec3 0xc7fffffc03fffe3e 0xf8ffffff807fffc7

def z291 : W := mkw 0xc8c2bfbf0c6ff61a 0x991857f7e18dfec3 0xede7ffff1cfffe3e 0xddbcffffe39fffc7

def z292 : W := mkw 0x1fdff7fbfc02461a 0x83fbfeff7f8048c3 0xf85ffffffc00063a 0xff0bffffff8000c7

def z293 : W := mkw 0xe020080403fdfb68 0x5c040100807fbf6d 0x07a0000003ffffff 0x80f40000007fffff

def z294 : W := mkw 0x0636874bf6a36fe9 0xc0c6d0e97ed46dfd 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z295 : W := mkw 0x217dd002db9001a0 0x242fba005b720034 0xba5ff803ff0001c1 0x774bff007fe00038

def z296 : W := mkw 0x0842b61b0c02461a 0x810856c3618048c3 0xe847fe3f1c00063a 0xdd08ffc7e38000c7

def z297 : W := mkw 0x040900e060000000 0x0081201c0c000000 0x101801c0e0000000 0x220300381c000000

def z298 : W := mkw 0xe0b66d1002e92000 0x1c16cda2005d2400 0x8106780000e00000 0x1020cf00001c0000

def z299 : W := mkw 0x0840920f0c06c61a 0x81081241e180d8c3 0x6ce1863f1c1fc63a 0xcd9c30c7e383f8c7

def z300 : W := mkw 0x0200024124004a48 0x4040004824800949 0x0000000000000000 0x0000000000000000

def z301 : W := mkw 0x20000800015a0490 0x24000100002b4092 0x00000000001e0000 0x000000000003c000

def z302 : W := mkw 0x4020080402efef7a 0xc8040100805dfdef 0x07a0000003ffffff 0x80f40000007fffff

def z303 : W := mkw 0x063d83eff396ffe1 0xc0c7b07dfe72dffc 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z304 : W := mkw 0x02160741b4004b68 0x4042c0e83680096d 0x785e07c3fc0007fb 0xef0bc0f87f8000ff

def z305 : W := mkw 0x02020641b4214b68 0x404040c83684296d 0x7de60603fce1c7fb 0xcfbcc0c07f9c38ff

def z306 : W := mkw 0x40022e15046dc208 0x080045c2a08db841 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z307 : W := mkw 0x4c42beff2c6fde5b 0x898857dfe58dfbcb 0xede7ffff1cfffe3e 0xddbcffffe39fffc7

def z308 : W := mkw 0x00000000000205b0 0x20000000000040b6 0x00000000000007fb 0x80000000000000ff

def z309 : W := mkw 0x015dd002d9120480 0x002bba005b224090 0xbe7ff803ff1e07c3 0x77cfff007fe3c0f8

def z310 : W := mkw 0xe1c9f8b6495e9490 0x3c393f16c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z311 : W := mkw 0x007498029aca0530 0x000e9300535940a6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z312 : W := mkw 0x000900a000000000 0x0001201400000000 0x405987fc00000000 0x680b30ff80000000

def z313 : W := mkw 0x1f9f67f9f4000000 0x03f3ecff3e800000 0x501807fce0000000 0x2a0300ff9c000000

def z314 : W := mkw 0xbffff7fbff903000 0x17fffeff7ff20600 0xfa5fffffff003804 0x7f4bffffffe00700

def z315 : W := mkw 0x1fdff5badc000000 0x03fbfeb75b800000 0x8807f83c1c000000 0x1100ff0783800000

def z316 : W := mkw 0x0842b61b0c214208 0x010856c361842841 0xede7fe3f1ce1c63a 0xddbcffc7e39c38c7

def z317 : W := mkw 0x01409002d8000000 0x002812005b000000 0x38000003fc000000 0x070000007f800000

def z318 : W := mkw 0x015dd802d84a0410 0x002bbb005b094082 0xbd7ff803fcfe063a 0xf7afff007f9fc0c7

def z319 : W := mkw 0x0400800a40020481 0x8080100148004090 0x0000000000000000 0x0000000000000000

def z320 : W := mkw 0x400b2cb4017d9000 0x08016596802fb200 0xc7fffffc03fff804 0x78ffffff807fff00

def z321 : W := mkw 0xf7bf6df4f3fdb000 0x1ef7edbe9e7fb600 0xd7fffffce3fff804 0x7affffff9c7fff00

def z322 : W := mkw 0x1fdff7fbfd120480 0x03fbfeff7fa24090 0xfe7fffffff1e07c3 0x7fcfffffffe3c0f8

def z323 : W := mkw 0xe0b66d1402eda000 0x1c16cda2805db400 0xc5e7fe3c00ffc000 0x58bcffc7801ff800

def z324 : W := mkw 0xe8bf6fbd07fdf20a 0x9d17edf7a0ffbe41 0xc7fffffc03fff804 0x78ffffff807fff00

def z325 : W := mkw 0x0000020d0004c200 0x80000041a0009840 0x4080063c0001c000 0x081000c780003800

def z326 : W := mkw 0x0149d00248000000 0x00293a0049000000 0x8001f80000000000 0x10003f0000000000

def z327 : W := mkw 0x4a02275d2425ea4a 0xc94044eba484bd49 0x408007fc0001f804 0x081000ff80003f00

def z328 : W := mkw 0x1fdff7fbfc004b68 0x43fbfeff7f80096d 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z329 : W := mkw 0x02160741b4004a40 0x0042c0e836800948 0x7efe07c3ff01ffc7 0x6fdfc0f87fe03ff8

def z330 : W := mkw 0x02360741b6800120 0x0046c0e836d00024 0x7f7e07c3ffe007fb 0xefefc0f87ffc00ff

def z331 : W := mkw 0x3ffffffbfffb6ff8 0x67ffffff7fff6dff 0xffffffffffffffff 0xffffffffffffffff

def z332 : W := mkw 0x0009800240000000 0x0001300048000000 0x30598003e0000000 0x660b30007c000000

def z333 : W := mkw 0x040902ed2114da41 0x8081205da4229b48 0x46f987fc031ff804 0x68df30ff8063ff00

def z334 : W := mkw 0x0020000002800120 0x0004000000500024 0x0720000003e007fb 0x80e40000007c00ff

def z335 : W := mkw 0x4c42be5f6c6fcedb 0x898857cbed8df9db 0xfde7fe3ffcffc7fb 0xdfbcffc7ff9ff8ff

def z336 : W := mkw 0x0000024120004a40 0x0000004824000948 0x408007c00001f804 0x081000f800003f00

def z337 : W := mkw 0x0154500098000000 0x002a8a0013000000 0x880678001c000000 0x1100cf0003800000

def z338 : W := mkw 0x015dd002d80205b0 0x202bba005b0040b6 0xb85ff803fc0007fb 0xf70bff007f8000ff

def z339 : W := mkw 0x2009480001580000 0x04012900002b0000 0x8001f800001e0000 0x10003f000003c000

def z340 : W := mkw 0x48423c140c6d801a 0x09084782818db003 0xcde7fe3c1cffc038 0xd9bcffc7839ff807

def z341 : W := mkw 0x0014000090000000 0x0002800012000000 0x385e0003fc000000 0x670bc0007f800000

def z342 : W := mkw 0x1fdff7fbfc214208 0x03fbfeff7f842841 0xfdfffffffce1c63a 0xffbfffffff9c38c7

def z343 : W := mkw 0x1f40924bfc024ec1 0x83e812497f8049d8 0x38000003fc0007c3 0x070000007f8000f8

def z344 : W := mkw 0x0222074126a16b68 0x404440e824d42d6d 0x47a007c003e1ffff 0x88f400f8007c3fff

def z345 : W := mkw 0x4a42bf5f2c6fee5a 0xc94857ebe58dfdcb 0xede7ffff1cfffe3e 0xddbcffffe39fffc7

def z346 : W := mkw 0xe8cbfebf0d7fd61a 0x9d197fd7e1affac3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z347 : W := mkw 0x1ffff7ffffb7ffe9 0xc3fffefffff6fffd 0xffffffffffffffff 0xffffffffffffffff

def z348 : W := mkw 0x158940a040000000 0x02b1281408000000 0x0000000000000000 0x0000000000000000

def z349 : W := mkw 0x0236050096a12128 0x4046c0a012d42425 0x3f7e0003ffe007fb 0xe7efc0007ffc00ff

def z350 : W := mkw 0x40022c14006fc61a 0x88004582800df8c3 0xc5e7fe3c00ffc63a 0xd8bcffc7801ff8c7

def z351 : W := mkw 0x1fddf1faf8000000 0x03fbbe3f5f000000 0x9019f9fce0000000 0x32033f3f9c000000

def z352 : W := mkw 0xc082251000212000 0x181044a200042400 0x0000000000000000 0x0000000000000000

def z353 : W := mkw 0x02160741b4216a48 0x4042c0e836842d49 0x78de07c3fc01f804 0x6f1bc0f87f803f00

def z354 : W := mkw 0x6976fe1f9eefc73a 0xad2edfc3f3ddf8e7 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z355 : W := mkw 0x001d400000000000 0x0003a80000000000 0x805ff80000000000 0x700bff0000000000

def z356 : W := mkw 0x0020000002a12128 0x4004000000542425 0x0100000000e00038 0x80200000001c0007

def z357 : W := mkw 0x0000000000216a48 0x4000000000042d49 0x008000000001f804 0x0010000000003f00

def z358 : W := mkw 0x0842b61f0c06c600 0x810856c3e180d8c0 0xece7fe3f1c1fc602 0x5d9cffc7e383f8c0

def z359 : W := mkw 0x217458009ac80130 0x242e8b0013590026 0xbf7e7803ffe007fb 0xf7efcf007ffc00ff

def z360 : W := mkw 0x17bd41e0f2802960 0x42f7a83c1e50052c 0x121801c0e30039c5 0x224300381c600738

def z361 : W := mkw 0xe0a968b403fdb000 0x1c152d16807fb600 0x87a1f83c03fff804 0x10f43f07807fff00

def z362 : W := mkw 0x000002452116dec1 0x80000048a422dbd8 0x76f807c3e31fffc7 0x6edf00f87c63fff8

def z363 : W := mkw 0xe862be1f0ffff61a 0x9d0c57c3e1fffec3 0xefe7fe3f1ffffe3e 0xddfcffc7e3ffffc7

def z364 : W := mkw 0xa1bd41a0d39031a0 0x3437a8341a720634 0x121801c0e30039c5 0x224300381c600738

def z365 : W := mkw 0x0842be1b0c4a0410 0x010857c361894082 0xed67fe3f1cfe063a 0xddacffc7e39fc0c7

def z366 : W := mkw 0x009f65b401149000 0x0013ecb680229200 0xc6fffffc031ff804 0x78dfffff8063ff00

def z367 : W := mkw 0x0009000041100080 0x0001200008220010 0x12180000e30001c1 0x224300001c600038

def z368 : W := mkw 0x179dc3eff116dec1 0x82f3b87dfe22dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z369 : W := mkw 0xe0bd49a403fdb000 0x1c17a934807fb600 0x07b801c003fff804 0x20f70038007fff00

def z370 : W := mkw 0x0034010002802000 0x0006802000500400 0x021801c003003804 0x2043003800600700

def z371 : W := mkw 0x055dd2ebf8000000 0x00abba5d7f000000 0xf85ffffffc000000 0x7f0bffffff800000

def z372 : W := mkw 0x1ffff7fbfe802960 0x43fffeff7fd0052c 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z373 : W := mkw 0x0036050092a12120 0x0006c0a012542424 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z374 : W := mkw 0x063d01e0f39039e1 0x40c7a03c1e72073c 0x121801c0e30039c5 0x224300381c600738

def z375 : W := mkw 0x02bf67f1b6a16b68 0x4057ecfe36d42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z376 : W := mkw 0x1fdf75f0fc000000 0x03fbeebe1f800000 0x981e79c0fc000000 0x3303cf381f800000

def z377 : W := mkw 0x217d5800dbd801b0 0x242fab001b7b0036 0x9b1e7800ffe001f9 0xb363cf001ffc003f

def z378 : W := mkw 0x1f5dd24bfc000000 0x03ebba497f800000 0xb85ff803fc000000 0x770bff007f800000

def z379 : W := mkw 0x061f87ebf4000000 0x00c3f0fd7e800000 0x785f87fffc000000 0x6f0bf0ffff800000

def z380 : W := mkw 0x0140900248020490 0x2028120049004092 0x0000000000000000 0x0000000000000000

def z381 : W := mkw 0xc28227f52425fa48 0x585044fea484bf49 0x408007fc0001f804 0x081000ff80003f00

def z382 : W := mkw 0x1fdff7fbfc216a48 0x43fbfeff7f842d49 0xf8dffffffc01f804 0x7f1bffffff803f00

def z383 : W := mkw 0x1bdff512dc000000 0x037bfea25b800000 0xb85ff803fc000000 0x770bff007f800000

def z384 : W := mkw 0x02000040b0000960 0x404000081600012c 0x10000000e00001c1 0x020000001c000038

def z385 : W := mkw 0xe4bf6ffd23fdfa41 0x9c97edffa47fbf48 0xc7fffffc03fff804 0x78ffffff807fff00

def z386 : W := mkw 0x0016050000000000 0x0002c0a000000000 0x405e07c000000000 0x680bc0f800000000

def z387 : W := mkw 0x5fdffffffd7fdedb 0x8bfbffffffaffbdb 0xffffffffffffffff 0xffffffffffffffff

def z388 : W := mkw 0x1fc2b7fbfc000000 0x03f856ff7f800000 0x780007fffc000000 0x0f0000ffff800000

def z389 : W := mkw 0x0840900a08020412 0x8108120141004082 0x0000000000000000 0x0000000000000000

def z390 : W := mkw 0x1dc9f2fb68000000 0x03b93e5f6d000000 0xf059ffffe0000000 0x7e0b3ffffc000000

def z391 : W := mkw 0x40000804004e8412 0x880001008009d082 0x00000000001e0000 0x000000000003c000

def z392 : W := mkw 0x253d40e0f39019e1 0x24a7a81c1e72033c 0x121801c0e30039c5 0x224300381c600738

def z393 : W := mkw 0x003d8002d39205a0 0x0007b0005a7240b4 0x3f7f8003fffe07fb 0xe7eff0007fffc0ff

def z394 : W := mkw 0xe0bf6db002e92000 0x1c17edb6005d2400 0xc15ffffc00e00000 0x782bffff801c0000

def z395 : W := mkw 0x0000000401149000 0x0000000080229200 0x06a00000031ff804 0x00d400000063ff00

def z396 : W := mkw 0x223f4f41b7f96b68 0x4447e9e836ff2d6d 0xffffffc3ffffffff 0xfffffff87fffffff

def z397 : W := mkw 0x4802261d0425c20a 0x890044c3a084b841 0x6de6063f1ce1c63a 0xcdbcc0c7e39c38c7

def z398 : W := mkw 0x697ffc12dffb05ba 0x2d2fff825bff60b7 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z399 : W := mkw 0x217dd802dac80130 0x242fbb005b590026 0xb95ff803fce00038 0xf72bff007f9c0007

def z400 : W := mkw 0xa020000003903000 0x1404000000720600 0x0200000003003804 0x0040000000600700

def z401 : W := mkw 0x084234100c000000 0x0108468201800000 0x880678001c000000 0x1100cf0003800000

def z402 : W := mkw 0xe489eaff615edec1 0x9c913d5fec2bdbd8 0xf6f9ffffe31fffc7 0x7edf3ffffc63fff8

def z403 : W := mkw 0x00000000011018c1 0x0000000000220318 0x02000000030039c5 0x0040000000600738

def z404 : W := mkw 0xa0bd49a003d83000 0x1417a934007b0600 0x877ff9c003fe3804 0x70efff38007fc700

def z405 : W := mkw 0x4842be5f2c6fce5a 0x890857cbe58df9cb 0xffffffffffffffff 0xffffffffffffffff

def z406 : W := mkw 0x40362d1402eda000 0x0806c5a2805db400 0xc7fffffc03fff804 0x78ffffff807fff00

def z407 : W := mkw 0x213dc002d39205a0 0x2427b8005a7240b4 0x36798003e31e07c3 0x66cf30007c63c0f8

def z408 : W := mkw 0x0c4bb6fb6c000000 0x018976df6d800000 0xf85ffffffc000000 0x7f0bffffff800000

def z409 : W := mkw 0x1fdff7fffd149000 0x03fbfeffffa29200 0xfeffffffff1ff804 0x7fdfffffffe3ff00

def z410 : W := mkw 0x000980a641169480 0x00013014c822d290 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z411 : W := mkw 0x179d41e0f11018c1 0x02f3a83c1e220318 0x121801c0e30039c5 0x224300381c600738

def z412 : W := mkw 0x0002064124214a48 0x000040c824842949 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z413 : W := mkw 0x400000040025c20a 0x880000008004b841 0x008000000001c000 0x0010000000003800

def z414 : W := mkw 0xfffffffffffdfb68 0x5fffffffffffbf6d 0xffffffffffffffff 0xffffffffffffffff

def z415 : W := mkw 0x0a76b75bbea16b68 0x414ed6eb77d42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z416 : W := mkw 0x0000000000004a40 0x0000000000000948 0x06a000000301ffc7 0x00d4000000603ff8

def z417 : W := mkw 0x1bdf75b09c000000 0x037beeb613800000 0xc85ffffc1c000000 0x790bffff83800000

def z418 : W := mkw 0xe080681000480000 0x1c100d0200090000 0x8000780000000000 0x10000f0000000000

def z419 : W := mkw 0x4842be1f0c4e8412 0x890857c3e189d082 0xe847fe3f1c1e0000 0x5d08ffc7e383c000

def z420 : W := mkw 0x0000000000024ec1 0x80000000000049d8 0x00000000000007c3 0x00000000000000f8

def z421 : W := mkw 0x3dc9f8ba495a0490 0x27b93f17492b4092 0x8001f83c001e0000 0x10003f078003c000

def z422 : W := mkw 0x20200000039001a0 0x2404000000720034 0x02000000030001c1 0x0040000000600038

def z423 : W := mkw 0x0600824bf4024fe9 0xc0c010497e8049fd 0x38000003fc0007fb 0x870000007f8000ff

def z424 : W := mkw 0x6b7fff5fffffeffa 0xed6fffebfffffdff 0xffffffffffffffff 0xffffffffffffffff

def z425 : W := mkw 0x4842be1f0c6fc61a 0x890857c3e18df8c3 0xc081fe3c001fc000 0x18103fc78003f800

def z426 : W := mkw 0x02340341b2806b60 0x4046806836500d6c 0x76f807c3e301ffc7 0x6edf00f87c603ff8

def z427 : W := mkw 0x4862be1f0eefef7a 0xc90c57c3e1ddfdef 0xefe7fe3f1fffffff 0xddfcffc7e3ffffff

def z428 : W := mkw 0x4842bc120c6b041a 0x09085782418d6083 0xad67f8031cfe063a 0xd5acff00639fc0c7

def z429 : W := mkw 0x20bf6db003d80000 0x0417edb6007b0000 0xc77ffffc03fe0000 0x78efffff807fc000

def z430 : W := mkw 0x4c4bbebf4d7fd69b 0x898977d7e9affad3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z431 : W := mkw 0x0002060104214208 0x000040c020842841 0x408006000001c000 0x081000c000003800

def z432 : W := mkw 0xe8ff7db40ffdb01a 0x1d1fefb681ffb603 0xcffffffc1ffff83c 0xf9ffffff83ffff07

def z433 : W := mkw 0x42360f45b6efef7a 0xc846c1e8b6ddfdef 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z434 : W := mkw 0xe0bfedb643ffb480 0x1c17fdb6c87ff690 0xf7ffffffe3ffffc7 0x7efffffffc7ffff8

def z435 : W := mkw 0x257dda4bfbda4ff1 0xa4afbb497f7b49fe 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z436 : W := mkw 0xe0bf6ff523fdfa40 0x1c17edfea47fbf48 0xf7ffffffe3ffffc7 0x7efffffffc7ffff8

def z437 : W := mkw 0xfdfffdbe4bfdb000 0x1fbfffb7c97fb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z438 : W := mkw 0x0000000000000000 0x0000000000000000 0x2d6600031ce0063a 0xc5acc000639c00c7

def z439 : W := mkw 0xfffffffffffffec1 0x9fffffffffffffd8 0xffffffffffffffc7 0x7ffffffffffffff8

def z440 : W := mkw 0x495ffe1fdc6fc61a 0x892bffc3fb8df8c3 0xfdfffe3ffcffc63a 0xffbfffc7ff9ff8c7

def z441 : W := mkw 0x0c40924b6c024edb 0x818812496d8049db 0x38000003fc0007fb 0x870000007f8000ff

def z442 : W := mkw 0xfffffffbfee92000 0x1fffffff7fdd2400 0xf95ffffffce00000 0x7f2bffffff9c0000

def z443 : W := mkw 0x0202074124216a48 0x404040e824842d49 0x6de607c31ce1fe3e 0xcdbcc0f8639c3fc7

def z444 : W := mkw 0x217dd8024bda0490 0x242fbb00497b4092 0x877ff80003fe0000 0x70efff00007fc000

def z445 : W := mkw 0xe2b66f51b6e96b68 0x5c56cdea36dd2d6d 0xfffe7fc3ffe1ffff 0xffffcff87ffc3fff

def z446 : W := mkw 0x040980ae4116dec1 0x80813015c822dbd8 0x06a1803c031fffc7 0x00d430078063fff8

def z447 : W := mkw 0x040900e4611498c1 0x0081201c8c229318 0x56f987fce31ff9c5 0x6adf30ff9c63ff38

def z448 : W := mkw 0x1fcbf7fb6c000000 0x03f97eff6d800000 0xc001fffc00000000 0x18003fff80000000

def z449 : W := mkw 0x217dda0fdbdec7b0 0xa42fbb41fb7bd8f6 0xfffffe3fffffc7fb 0xffffffc7fffff8ff

def z450 : W := mkw 0x2149d802495a0490 0x24293b00492b4092 0xad67f8031cfe063a 0xd5acff00639fc0c7

def z451 : W := mkw 0x0200000094000128 0x4040000012800025 0x080000001c000038 0x8100000003800007

def z452 : W := mkw 0xe4bfedbe43ffb481 0x9c97fdb7c87ff690 0xc7fffffc03fff804 0x78ffffff807fff00

def z453 : W := mkw 0x009d41a000000000 0x0013a83400000000 0x001801c000000000 0x2003003800000000

def z454 : W := mkw 0xa2bf47e1b7b17b68 0x5457e8fc36f62f6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z455 : W := mkw 0x1f56974bfc000000 0x03ead2e97f800000 0x785e07c3fc000000 0x6f0bc0f87f800000

def z456 : W := mkw 0x42362f55b6edeb68 0x4846c5eab6ddbd6d 0xffffffffffffffff 0xffffffffffffffff

def z457 : W := mkw 0xe8f67d100ee9201a 0x1d1ecfa201dd2403 0x890678001ce00038 0x9120cf00039c0007

def z458 : W := mkw 0xa1fdd9a2dbda35b0 0x343fbb345b7b46b6 0xbf7ff9c3fffe3fff 0xf7efff387fffc7ff

def z459 : W := mkw 0xe0bf6db403fdfb68 0x5c17edb6807fbf6d 0xc7fffffc03ffffff 0xf8ffffff807fffff

def z460 : W := mkw 0x617dd806dbffc7ba 0xac2fbb00db7ff8f7 0xbffff803ffffc7fb 0xf7ffff007ffff8ff

def z461 : W := mkw 0x0020000002a12000 0x0004000000542400 0x07a0000003e1f804 0x00f40000007c3f00

def z462 : W := mkw 0xe0bd68b403dc9000 0x1c17ad16807b9200 0x877ff83c03fe0000 0x70efff07807fc000

def z463 : W := mkw 0x02340140b2a16b68 0x4046802816542d6d 0x17b801c0e3e1ffff 0xa2f700381c7c3fff

def z464 : W := mkw 0x040980e261121cc1 0x0081301c4c224398 0x367981c3e31e3fc7 0x66cf30387c63c7f8

def z465 : W := mkw 0x217d58009bd80130 0x242fab00137b0026 0x8f7ff8001ffe0038 0xf1efff0003ffc007

def z466 : W := mkw 0xe17dd806dbffb5b0 0x3c2fbb00db7ff6b6 0xbffff803ffffffff 0xf7ffff007fffffff

def z467 : W := mkw 0x4942be1fdc6fc7ba 0xa92857c3fb8df8f7 0xfde7fe3ffcffc7fb 0xdfbcffc7ff9ff8ff

def z468 : W := mkw 0x0000000000000000 0x0000000000000000 0x46f807c00301f804 0x68df00f800603f00

def z469 : W := mkw 0x0000080000480000 0x0000010000090000 0x8567f80000fe0000 0x50acff00001fc000

def z470 : W := mkw 0x02360540b2a12960 0x4046c0a81654252c 0x57fe07c0e3e1f9c5 0x6affc0f81c7c3f38

def z471 : W := mkw 0x0840920b0c000000 0x0108124161800000 0x280000031c000000 0x0500000063800000

def z472 : W := mkw 0x1e9627f9b4000000 0x03d2c4ff36800000 0x785e07fffc000000 0x6f0bc0ffff800000

def z473 : W := mkw 0x217fde03dffb47b8 0x242ffbc07bff68f7 0xfffffe03ffffc7fb 0xffffffc07ffff8ff

def z474 : W := mkw 0x01409802d84a05b0 0x202813005b0940b6 0xbd67f803fcfe07fb 0xd7acff007f9fc0ff

def z475 : W := mkw 0x215dd802d95a0490 0x242bbb005b2b4092 0xb85ff803fc1e0000 0x770bff007f83c000

def z476 : W := mkw 0x5bd6ff1f9c6fc61a 0x8b7adfe3f38df8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z477 : W := mkw 0x000000000002461a 0x80000000000048c3 0x000000000000063a 0x80000000000000c7

def z478 : W := mkw 0x054992eff916dff1 0xa0a9325dff22dbfe 0x7ef987ffff1fffff 0xefdf30ffffe3ffff

def z479 : W := mkw 0x5fdffffbfc69001a 0x0bfbffff7f8d2003 0xf95ffffffce00038 0xff2bffffff9c0007

def z480 : W := mkw 0x1fd6f75bfc000000 0x03fadeeb7f800000 0xb8067803fc000000 0x1700cf007f800000

def z481 : W := mkw 0x060b87ef6537fec9 0xc0c170fdeca6ffd9 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z482 : W := mkw 0x168001e020000000 0x02d0003c04000000 0x000001c000000000 0x0000003800000000

def z483 : W := mkw 0x1394410090000000 0x0272882012000000 0x0000000000000000 0x0000000000000000

def z484 : W := mkw 0x0034000002800000 0x0006800000500000 0x077e000003e00000 0x60efc000007c0000

def z485 : W := mkw 0x0020000403b7ffe9 0xc00400008076fffd 0x07a0000003ffffff 0x80f40000007fffff

def z486 : W := mkw 0x00340241b2804b60 0x000680483650096c 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z487 : W := mkw 0x4840ba1f0c4ec61a 0x89081743e189d8c3 0xa801f83f1c1e063a 0x95003f07e383c0c7

def z488 : W := mkw 0x01000000d00001a0 0x202000001a000034 0x10000000e00001c1 0x020000001c000038

def z489 : W := mkw 0x4002241400258000 0x080044828004b000 0x4080063c0001c000 0x081000c780003800

def z490 : W := mkw 0x0236074126a16a48 0x4046c0e824d42d49 0x47fe07c003e1f804 0x68ffc0f8007c3f00

def z491 : W := mkw 0x0034000092800120 0x0006800012500024 0x090600001ce00038 0x8120c000039c0007

def z492 : W := mkw 0x217dd802dbd80000 0x042fbb005b7b0000 0xbf7ff803fffe0000 0x77efff007fffc000

def z493 : W := mkw 0xde8227fd2425b000 0x1bd044ffa484b600 0x408007fc0001f804 0x081000ff80003f00

def z494 : W := mkw 0x179f47e1f4000000 0x02f3e8fc3e800000 0x785e07c3fc000000 0x6f0bc0f87f800000

def z495 : W := mkw 0x0236050096a16b68 0x4046c0a012d42d6d 0x0fa600001fe1ffff 0x81f4c00003fc3fff

def z496 : W := mkw 0x02360741b6a16b68 0x4046c0e836d42d6d 0x498607c01ce1f83c 0x8930c0f8039c3f07

def z497 : W := mkw 0x217dda43fbda4ff0 0x242fbb487f7b49fe 0xffffffc3ffffffff 0xfffffff87fffffff

def z498 : W := mkw 0x040082ef6006dec1 0x8080105dec00dbd8 0x708007ffe001ffc7 0x0e1000fffc003ff8

def z499 : W := mkw 0x4842be1b0c6b461a 0x890857c3618d68c3 0xa90678031ce0063a 0x9520cf00639c00c7

def z500 : W := mkw 0x6949f81e495e8492 0xad293f03c92bd092 0x8001f83c001e0000 0x10003f078003c000

def z501 : W := mkw 0x23765f41bee96b78 0x646ecbe837dd2d6f 0xfffe7fc3ffe1ffff 0xffffcff87ffc3fff

def z502 : W := mkw 0x213d4800d3da05b0 0x2427a9001a7b40b6 0x17380000e3fe07fb 0xa2e700001c7fc0ff

def z503 : W := mkw 0x040982eb611018c1 0x0081305d6c220318 0x725987ffe30039c5 0x6e4b30fffc600738

def z504 : W := mkw 0x008960b000000000 0x00112c1600000000 0x8001f83c00000000 0x10003f0780000000

def z505 : W := mkw 0x0200014020002840 0x4040002804000508 0x000001c000003804 0x0000003800000700

def z506 : W := mkw 0x1fdff7fffc06c600 0x83fbfeffff80d8c0 0xfcfffffffc1fc602 0x7f9fffffff83f8c0

def z507 : W := mkw 0x203d48a403dc9000 0x0407a914807b9200 0xc7fffffc03fff804 0x78ffffff807fff00

def z508 : W := mkw 0xe0bf65b403b5b000 0x1c17ecb68076b600 0x429807fc0301f804 0x285300ff80603f00

def z509 : W := mkw 0x080002090400420a 0x8100004120800841 0x0000000000000000 0x0000000000000000

def z510 : W := mkw 0x4842b61f0c27c61a 0x890856c3e184f8c3 0x6880063f1c01c63a 0x8d1000c7e38038c7

def z511 : W := mkw 0xe8c9f8be095e9412 0x9d193f17c12bd282 0x8001f83c001e0000 0x10003f078003c000

def z512 : W := mkw 0xa4bd41e0639038c1 0x1497a83c0c720718 0x121801c0e30039c5 0x224300381c600738

def z513 : W := mkw 0x0000004020000840 0x0000000804000108 0x121801c0e30039c5 0x224300381c600738

def z514 : W := mkw 0x040982eb61120480 0x0081305d6c224090 0x767987ffe31e07c3 0x6ecf30fffc63c0f8

def z515 : W := mkw 0x1fddd3ebfc000000 0x03fbba7d7f800000 0x381801c3fc000000 0x270300387f800000

def z516 : W := mkw 0x1e8ba7ff6516dec1 0x83d174ffeca2dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z517 : W := mkw 0x4840ba1f084ec612 0x89081743e109d8c2 0xe4e1fe3f001fc602 0x5c9c3fc7e003f8c0

def z518 : W := mkw 0x297dda0bdfda47ba 0xa52fbb417bfb48f7 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z519 : W := mkw 0x48423e1d0c6dc21a 0x890847c3a18db843 0xc9867e3c1ce1c038 0x9930cfc7839c3807

def z520 : W := mkw 0x08dff7bb0c000000 0x011bfef761800000 0xe85fffff1c000000 0x7d0bffffe3800000

def z521 : W := mkw 0xa08940a001101000 0x1411281400220200 0x0000000000000000 0x0000000000000000

def z522 : W := mkw 0x01499002d91205b0 0x202932005b2240b6 0x3e798003ff1e07fb 0xe7cf30007fe3c0ff

def z523 : W := mkw 0x69767c109ee9013a 0x2d2ecf8213dd2027 0x890678001ce00038 0x9120cf00039c0007

def z524 : W := mkw 0x0000820b00024600 0x80001041600048c0 0x2000000300000602 0x04000000600000c0

def z525 : W := mkw 0x000900a40116dec1 0x800120148022dbd8 0x46f987fc031fffc7 0x68df30ff8063fff8

def z526 : W := mkw 0x40002814004c8000 0x0800050280099000 0x8001f83c001e0000 0x10003f078003c000

def z527 : W := mkw 0x207dd8020bda0410 0x040fbb00417b4082 0xaf7ff8031ffe063a 0xf5efff0063ffc0c7

def z528 : W := mkw 0x1fdff7fffd169481 0x83fbfeffffa2d290 0xf85ffffffc1e0000 0x7f0bffffff83c000

def z529 : W := mkw 0x02000241b4000000 0x0040004836800000 0x38000003fc000000 0x070000007f800000

def z530 : W := mkw 0x440baeff617fdec1 0x888175dfec2ffbd8 0xf7ffffffe3ffffc7 0x7efffffffc7ffff8

def z531 : W := mkw 0x2140580008480010 0x24280b0001090002 0x8000780000000000 0x10000f0000000000

def z532 : W := mkw 0x040902e161105ac1 0x0081205c2c220b58 0x76f807c3e301ffc7 0x6edf00f87c603ff8

def z533 : W := mkw 0x2549d8ae495e9491 0xa4a93b15c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z534 : W := mkw 0x4c49baff695eded3 0x8989375fed2bdbda 0xf6f9ffffe31fffc7 0x7edf3ffffc63fff8

def z535 : W := mkw 0x0020024122a16b68 0x4004004824542d6d 0x77f807c3e3e1ffff 0xeeff00f87c7c3fff

def z536 : W := mkw 0xc2b627f5b6a5fb68 0x5856c4feb6d4bf6d 0x7ffe07ffffe1ffff 0xefffc0fffffc3fff

def z537 : W := mkw 0x040982eb61125ec1 0x8081305d6c224bd8 0x321801c3e3003fc7 0x264300387c6007f8

def z538 : W := mkw 0x40022c1000690000 0x08004582000d2000 0x8106780000e00000 0x1020cf00001c0000

def z539 : W := mkw 0x2174d802daca05b0 0x242e9b005b5940b6 0xb9067803fce007fb 0x9720cf007f9c00ff

def z540 : W := mkw 0x000980064116dec1 0x80013000c822dbd8 0x36f98003e31fffc7 0x66df30007c63fff8

def z541 : W := mkw 0x0000800200020400 0x0000100040004080 0x24618003001e0602 0x448c30006003c0c0

def z542 : W := mkw 0x484bbebf0d7fd61a 0x890977d7e1affac3 0xefffffff1ffffe3e 0xfdffffffe3ffffc7

def z543 : W := mkw 0x02340341b6806b68 0x4046806836d00d6d 0x3a1801c3ff003fff 0xa74300387fe007ff

def z544 : W := mkw 0x060982eff516dfe9 0xc0c1305dfea2dbfd 0x7ef987ffff1fffff 0xefdf30ffffe3ffff

def z545 : W := mkw 0x1f4992effd16dec1 0x83e9325dffa2dbd8 0x7ef987ffff1fffc7 0x6fdf30ffffe3fff8

def z546 : W := mkw 0xe4298aef63fffec1 0x9c85315dec7fffd8 0x77f987ffe3ffffc7 0x6eff30fffc7ffff8

def z547 : W := mkw 0x21609802dbda05b0 0x242c13005b7b40b6 0x3f200003fffe07fb 0x87e400007fffc0ff

def z548 : W := mkw 0x4e7fbffffffffffb 0xc9cff7ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z549 : W := mkw 0x17000040f0000000 0x02e000081e000000 0x10000000e0000000 0x020000001c000000

def z550 : W := mkw 0x040982eb60004a40 0x0081305d6c000948 0x76f987ffe301ffc7 0x6edf30fffc603ff8

def z551 : W := mkw 0x008225b000000000 0x001044b600000000 0x400007fc00000000 0x080000ff80000000

def z552 : W := mkw 0x1e8227fd2404da41 0x83d044ffa4809b48 0x408007fc0001f804 0x081000ff80003f00

def z553 : W := mkw 0xe1fdf8b6dbde95b0 0x3c3fbf16db7bd2b6 0xbf7ff83ffffe07fb 0xf7efff07ffffc0ff

def z554 : W := mkw 0x217dd806dbdedff1 0xa42fbb00db7bdbfe 0xbffff803ffffffff 0xf7ffff007fffffff

def z555 : W := mkw 0x1e00024924000000 0x03c0004924800000 0x0000000000000000 0x0000000000000000

def z556 : W := mkw 0xe1fffd12dbfb25b0 0x3c3fffa25b7f64b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z557 : W := mkw 0x808001a000003000 0x1010003400000600 0x000001c000003804 0x0000003800000700

def z558 : W := mkw 0x213d4000d39001a0 0x2427a8001a720034 0x3f7e0003ffe007fb 0xe7efc0007ffc00ff

def z559 : W := mkw 0xe0bf6db403fffec1 0x9c17edb6807fffd8 0xc7fffffc03ffffc7 0x78ffffff807ffff8

def z560 : W := mkw 0x1a82251004000000 0x035044a200800000 0x0000000000000000 0x0000000000000000

def z561 : W := mkw 0x21fffdb2dbda05b0 0x243fffb65b7b40b6 0xff7ffffffffe07fb 0xffefffffffffc0ff

def z562 : W := mkw 0x0000000000004b68 0x400000000000096d 0x00000000000007fb 0x80000000000000ff

def z563 : W := mkw 0x2549daef695eded1 0xa4a93b5ded2bdbda 0xf6f9ffffe31fffc7 0x7edf3ffffc63fff8

def z564 : W := mkw 0x237fdd02dffb25b8 0x646ffba05bff64b7 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z565 : W := mkw 0x0000000001120480 0x0000000000224090 0x06200000031e07c3 0x00c400000063c0f8

def z566 : W := mkw 0x603f6c1403fd8000 0x0c07ed82807fb000 0xc7fffe3c03ffc000 0x78ffffc7807ff800

def z567 : W := mkw 0x040980ae41169481 0x80813015c822d290 0x3679803fe31e07c3 0x66cf3007fc63c0f8

def z568 : W := mkw 0x0022060106a16b68 0x400440c020d42d6d 0x6fe606031fe1ffff 0xcdfcc0c063fc3fff

def z569 : W := mkw 0x37fdd9e2fbda05b0 0x26ffbb3c5f7b40b6 0xbf7ff9c3fffe07fb 0xf7efff387fffc0ff

def z570 : W := mkw 0x023f07e5b7b5fb68 0x4047e0fcb6f6bf6d 0x7fff87ffffffffff 0xeffff0ffffffffff

def z571 : W := mkw 0x000900a401149000 0x0001201480229200 0x0001803c001e0000 0x000030078003c000

def z572 : W := mkw 0xe2bf6ff5b7fdb000 0x1c57edfeb6ffb600 0xfffffffffffff804 0x7fffffffffffff00

def z573 : W := mkw 0x00000800004a0410 0x0000010000094082 0x0520000000fe063a 0x80a40000001fc0c7

def z574 : W := mkw 0xb7bd41e0f3903000 0x16f7a83c1e720600 0x121801c0e3003804 0x224300381c600700

def z575 : W := mkw 0x0400024920004a41 0x8080004924000948 0x0000000000000000 0x0000000000000000

def z576 : W := mkw 0x0202074124000000 0x004040e824800000 0x400007c000000000 0x080000f800000000

def z577 : W := mkw 0x0096651000000000 0x0012cca200000000 0x8006780000000000 0x1000cf0000000000

def z578 : W := mkw 0x2020080002c80130 0x2404010000590026 0x0100000000e00038 0x80200000001c0007

def z579 : W := mkw 0x049fe7ff6116dec1 0x8093fcffec22dbd8 0xf6ffffffe31fffc7 0x7edffffffc63fff8

def z580 : W := mkw 0x233f4741f7b16be8 0x6467e8e83ef62d7d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z581 : W := mkw 0x3bfffd12dfda05b0 0x277fffa25bfb40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z582 : W := mkw 0xc48ba7ff6137fec1 0x989174ffec26ffd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z583 : W := mkw 0x0202050004212008 0x404040a000842401 0x0000000000000000 0x0000000000000000

def z584 : W := mkw 0x237dd942fbda2df0 0x646fbb285f7b45be 0xbf7ff9c3fffe3fff 0xf7efff387fffc7ff

def z585 : W := mkw 0xe0b66d1403fdb000 0x1c16cda2807fb600 0x87a6780003fff804 0x10f4cf00007fff00

def z586 : W := mkw 0x687ffe1f0fffc61a 0x8d0fffc3e1fff8c3 0xeffffe3f1fffc63a 0xfdffffc7e3fff8c7

def z587 : W := mkw 0x060207ed2425fa49 0xc0c040fda484bf49 0x408007fc0001f804 0x081000ff80003f00

def z588 : W := mkw 0x3fffffffffdedff1 0xa7fffffffffbdbfe 0xffffffffffffffff 0xffffffffffffffff

def z589 : W := mkw 0xc08b25b40135b000 0x181164b68026b600 0x46f987fc031ff804 0x68df30ff8063ff00

def z590 : W := mkw 0x2149d802495a0490 0x24293b00492b4092 0xb679f803e31e07c3 0x76cf3f007c63c0f8

def z591 : W := mkw 0x697df81edbde85b2 0xad2fbf03db7bd0b6 0xbf7ff83ffffe07fb 0xf7efff07ffffc0ff

def z592 : W := mkw 0x040980aa40000000 0x0081301548000000 0x0001803c00000000 0x0000300780000000

def z593 : W := mkw 0x040982ef6116dec1 0x8081305dec22dbd8 0x3001803fe01e07c3 0x06003007fc03c0f8

def z594 : W := mkw 0xecffffff6ffffedb 0x9d9fffffedffffdb 0xffffffffffffffff 0xffffffffffffffff

def z595 : W := mkw 0x3bf67d109ec80130 0x277ecfa213d90026 0x890678001ce00038 0x9120cf00039c0007

def z596 : W := mkw 0x5fdff7fffc25c20a 0x8bfbfeffff84b841 0xf8dffffffc01c000 0x7f1bffffff803800

def z597 : W := mkw 0xa0b4410002802000 0x1416882000500400 0x0000000000000000 0x0000000000000000

def z598 : W := mkw 0xe09f6db4015c9000 0x1c13edb6802b9200 0xc05ffffc001e0000 0x780bffff8003c000

def z599 : W := mkw 0xe3fffff7fffffff8 0x7c7ffffeffffffff 0xffffffffffffffff 0xffffffffffffffff

def z600 : W := mkw 0xe1ff7db49bfdb130 0x3c3fefb6937fb626 0xcffffffc1ffff83c 0xf9ffffff83ffff07

def z601 : W := mkw 0x023f8743f7b36fe8 0x4047f0e87ef66dfd 0x7fff87c3ffffffff 0xeffff0f87fffffff

def z602 : W := mkw 0x063607edb6a5fb69 0xc0c6c0fdb6d4bf6d 0x7ffe07ffffe1ffff 0xefffc0fffffc3fff

def z603 : W := mkw 0x0002050000212000 0x000040a000042400 0x408007c00001f804 0x081000f800003f00

def z604 : W := mkw 0x4800201c00048002 0x8900040380009000 0x0000003c00000000 0x0000000780000000

def z605 : W := mkw 0x040982ef61149000 0x0081305dec229200 0x76f987ffe31ff804 0x6edf30fffc63ff00

def z606 : W := mkw 0x217458009bda05b0 0x242e8b00137b40b6 0x8f2678001ffe07fb 0x91e4cf0003ffc0ff

def z607 : W := mkw 0x1bf67751bea16b68 0x437eceea37d42d6d 0xfffe7fc3ffe1ffff 0xffffcff87ffc3fff

def z608 : W := mkw 0x6862be1f0fffc7ba 0xad0c57c3e1fff8f7 0xefe7fe3f1fffc7fb 0xddfcffc7e3fff8ff

def z609 : W := mkw 0x0000800240020480 0x0000100048004090 0x30000003e00007c3 0x060000007c0000f8

def z610 : W := mkw 0x0236050096a12128 0x4046c0a012d42425 0x4ffe07c01fe1f83c 0xe9ffc0f803fc3f07

def z611 : W := mkw 0xc08020b400049000 0x1810041680009200 0x0000003c00000000 0x0000000780000000

def z612 : W := mkw 0x040982af4116d681 0x80813055e822dad0 0x64e1863f001fc602 0x4c9c30c7e003f8c0

def z613 : W := mkw 0x4a42be5fbc6fcf7a 0xc94857cbf78df9ef 0xfde7fe3ffcffc7fb 0xdfbcffc7ff9ff8ff

def z614 : W := mkw 0x0140100098000130 0x2028020013000026 0x080000001c000038 0x8100000003800007

def z615 : W := mkw 0xe0a22db403fdb000 0x1c1445b6807fb600 0x47a007fc03fff804 0x08f400ff807fff00

def z616 : W := mkw 0x5f42be5ffc6fc61a 0x8be857cbff8df8c3 0xfde7fe3ffcffc63a 0xdfbcffc7ff9ff8c7

def z617 : W := mkw 0x4876bf1f0eefe61a 0x890ed7e3e1ddfcc3 0xefffffff1ffffe3e 0xfdffffffe3ffffc7

def z618 : W := mkw 0x4a36275db6a5eb6a 0xc946c4ebb6d4bd6d 0x7ffe07ffffe1ffff 0xefffc0fffffc3fff

def z619 : W := mkw 0x0036050002a12000 0x0006c0a000542400 0x0106000000e00000 0x0020c000001c0000

def z620 : W := mkw 0x040982ef6116dec1 0x8081305dec22dbd8 0x408187fc001ff804 0x081030ff8003ff00

def z621 : W := mkw 0x297ffe1bdfda05b0 0x252fffc37bfb40b6 0xff7ffe3ffffe07fb 0xffefffc7ffffc0ff

def z622 : W := mkw 0x040002ed2116dec1 0x8080005da422dbd8 0x46a007fc031fffc7 0x08d400ff8063fff8

def z623 : W := mkw 0x02360741b6802960 0x4046c0e836d0052c 0x7a5e07c3ff0039c5 0x6f4bc0f87fe00738

def z624 : W := mkw 0x035fd743fc000000 0x006bfae87f800000 0xf85fffc3fc000000 0x7f0bfff87f800000

def z625 : W := mkw 0x029f67f1b4000000 0x0053ecfe36800000 0xf85ffffffc000000 0x7f0bffffff800000

def z626 : W := mkw 0x0020000002802960 0x400400000050052c 0x02000000030039c5 0x0040000000600738

def z627 : W := mkw 0x2029880243da05b0 0x24053100487b40b6 0x37798003e3fe07fb 0xe6ef30007c7fc0ff

def z628 : W := mkw 0x040900a041101081 0x0081201408220210 0x0000000000000000 0x0000000000000000

def z629 : W := mkw 0x480224100421000a 0x0900448200842001 0x0000000000000000 0x0000000000000000

def z630 : W := mkw 0x037fd743fea16b68 0x406ffae87fd42d6d 0xffffffc3ffe1ffff 0xfffffff87ffc3fff

def z631 : W := mkw 0x0009800241120480 0x0001300048224090 0x00018000001e0000 0x000030000003c000

def z632 : W := mkw 0x2174d8029aca0530 0x242e9b00535940a6 0xad67f8031cfe063a 0xd5acff00639fc0c7

def z633 : W := mkw 0x3ffffffbfec80130 0x27ffffff7fd90026 0xf95ffffffce00038 0xff2bffffff9c0007

def z634 : W := mkw 0x000000040004da41 0x8000000080009b48 0x008000000001f804 0x0010000000003f00

def z635 : W := mkw 0x02160741b4214208 0x0042c0e836842841 0x7dfe07c3fce1c63a 0xefbfc0f87f9c38c7

def z636 : W := mkw 0x253dc2eff396dfe1 0xa4a7b85dfe72dbfc 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z637 : W := mkw 0x4a76bf1f9eefe73a 0xc94ed7e3f3ddfce7 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z638 : W := mkw 0x061f87eff516dec1 0x80c3f0fdfea2dbd8 0x7eff87ffff1fffc7 0x6fdff0ffffe3fff8

def z639 : W := mkw 0x48423e110c69421a 0x090847c2218d2843 0xede67e031ce1c63a 0xddbccfc0639c38c7

def z640 : W := mkw 0x213d4800d3d801a0 0x2427a9001a7b0034 0x977ff800e3fe01c1 0x72efff001c7fc038

def z641 : W := mkw 0x000982af0116d600 0x80013055e022dac0 0x66f987ff031ffe06 0x6cdf30ffe063ffc0

def z642 : W := mkw 0x02000241b4004b68 0x404000483680096d 0x7ef807c3ff01ffff 0xefdf00f87fe03fff

def z643 : W := mkw 0x257dd8aedbde95b1 0xa4afbb15db7bd2b6 0xbf7ff83ffffe07fb 0xf7efff07ffffc0ff

def z644 : W := mkw 0x277fdfeffffffff9 0xe4effbfdffffffff 0xffffffffffffffff 0xffffffffffffffff

def z645 : W := mkw 0x042982ef63b7ffe9 0xc085305dec76fffd 0x77f987ffe3ffffff 0xeeff30fffc7fffff

def z646 : W := mkw 0x0400824f6116dec1 0x80801049ec22dbd8 0x36a00003e31fffc7 0x06d400007c63fff8

def z647 : W := mkw 0x19c0701008000000 0x03380e0201000000 0x8000780000000000 0x10000f0000000000

def z648 : W := mkw 0xe0bf6db003f93000 0x1c17edb6007f2600 0x831e79c003e03804 0x3063cf38007c0700

def z649 : W := mkw 0x5bd67d109c69001a 0x0b7acfa2138d2003 0x890678001ce00038 0x9120cf00039c0007

def z650 : W := mkw 0x0000024120004a40 0x0000004824000948 0x30000003e00007c3 0x060000007c0000f8

def z651 : W := mkw 0x040980ee61169cc1 0x8081301dcc22d398 0x121981fce31e39c5 0x2243303f9c63c738

def z652 : W := mkw 0x23765d009ee92138 0x646ecba013dd2427 0x890678001ce00038 0x9120cf00039c0007

def z653 : W := mkw 0x257ddaebfbda05b0 0x24afbb5d7f7b40b6 0xff7ffffffffe07fb 0xffefffffffffc0ff

def z654 : W := mkw 0x217dd802dbda05b0 0x242fbb005b7b40b6 0x8907f8001cfe0038 0x9120ff00039fc007

def z655 : W := mkw 0x1fdffffbfc4a0410 0x03fbffff7f894082 0xfd7ffffffcfe063a 0xffafffffff9fc0c7

def z656 : W := mkw 0x02340241b6804b68 0x4046804836d0096d 0x3f7e0003ffe007fb 0xe7efc0007ffc00ff

def z657 : W := mkw 0xe4bf6df463fdb8c1 0x1c97edbe8c7fb718 0xd7fffffce3fff9c5 0x7affffff9c7fff38

def z658 : W := mkw 0x48022e1d046fc61a 0x890045c3a08df8c3 0x45a0063c00ffc63a 0x88b400c7801ff8c7

def z659 : W := mkw 0x2034480002c80000 0x0406890000590000 0x8106780000e00000 0x1020cf00001c0000

def z660 : W := mkw 0xe489e8be415e9481 0x9c913d17c82bd290 0x8001f83c001e0000 0x10003f078003c000

def z661 : W := mkw 0x043f87ef63b7fec1 0x8087f0fdec76ffd8 0x77ff87ffe3ffffc7 0x6efff0fffc7ffff8

def z662 : W := mkw 0x1b4010009c000000 0x0368020013800000 0x080000001c000000 0x0100000003800000

def z663 : W := mkw 0x02360540b6a12968 0x4046c0a816d4252d 0x1b1e01c0ffe039fd 0xa363c0381ffc073f

def z664 : W := mkw 0xffffffffffffb5b0 0x3ffffffffffff6b6 0xffffffffffffffff 0xffffffffffffffff

def z665 : W := mkw 0x2020080003d80000 0x04040100007b0000 0x0720000003fe0000 0x00e40000007fc000

def z666 : W := mkw 0x0040180008480010 0x0008030001090002 0x890678001ce00038 0x9120cf00039c0007

def z667 : W := mkw 0x5dc9f8be484e8412 0x8bb93f17c909d082 0x8001f83c001e0000 0x10003f078003c000

def z668 : W := mkw 0x040980ae41169481 0x80813015c822d290 0x46f987fc031ff804 0x68df30ff8063ff00

def z669 : W := mkw 0x2109400041100080 0x2421280008220010 0x0000000000000000 0x0000000000000000

def z670 : W := mkw 0x5fdffffffc4e8412 0x8bfbffffff89d082 0xf85ffffffc1e0000 0x7f0bffffff83c000

def z671 : W := mkw 0x0000020100004200 0x0000004020000840 0x64e006030001c602 0x4c9c00c0600038c0

def z672 : W := mkw 0x3f7dda4bffda05b0 0x27efbb497ffb40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z673 : W := mkw 0xe0b66d1002e92000 0x1c16cda2005d2400 0xc7fe7fc003e1f804 0x78ffcff8007c3f00

def z674 : W := mkw 0xeaffffffbfffff7a 0xdd5ffffff7ffffef 0xffffffffffffffff 0xffffffffffffffff

def z675 : W := mkw 0x257dd8e2fbda1df1 0x24afbb1c5f7b43be 0xbf7ff9c3fffe3fff 0xf7efff387fffc7ff

def z676 : W := mkw 0x0034000092a16b68 0x4006800012542d6d 0x3ffe0003ffe1ffff 0xe7ffc0007ffc3fff

def z677 : W := mkw 0x203d480003da05b0 0x2407a900007b40b6 0x877ff80003fe07fb 0xf0efff00007fc0ff

def z678 : W := mkw 0x011d4000d0000000 0x0023a8001a000000 0x10180000e0000000 0x220300001c000000

def z679 : W := mkw 0x24298aef63dedff1 0xa485315dec7bdbfe 0x77f987ffe3ffffff 0xeeff30fffc7fffff

def z680 : W := mkw 0x02140140b0000000 0x0042802816000000 0x101801c0e0000000 0x220300381c000000

def z681 : W := mkw 0x617ffc16dbff85b0 0x2c2fff82db7ff0b6 0xfffffe3fffffc7fb 0xffffffc7fffff8ff

def z682 : W := mkw 0xe0bd69b403dcb000 0x1c17ad36807b9600 0x8219f9fc031e3804 0x30433f3f8063c700

def z683 : W := mkw 0x063f87ebf6a16b68 0x40c7f0fd7ed42d6d 0x7fff87ffffe1ffff 0xeffff0fffffc3fff

def z684 : W := mkw 0xe0bf6d1003f92000 0x1c17eda2007f2400 0x877ff80003fe0000 0x70efff00007fc000

def z685 : W := mkw 0x02360741b6a12000 0x0046c0e836d42400 0x7ffe07c3ffe1f804 0x6fffc0f87ffc3f00

def z686 : W := mkw 0x00409802084a0410 0x0008130041094082 0x8001f800001e0000 0x10003f000003c000

def z687 : W := mkw 0x484bbe1f4d7fc69a 0x890977c3e9aff8d3 0xfffffe3fffffc7fb 0xffffffc7fffff8ff

def z688 : W := mkw 0x40409806086fc61a 0x88081300c10df8c3 0xade7f8031cffc63a 0xd5bcff00639ff8c7

def z689 : W := mkw 0xe0222c1403fdb000 0x1c044582807fb600 0xc7e7fe3c03fff804 0x58fcffc7807fff00

def z690 : W := mkw 0x01749002da8205b0 0x202e92005b5040b6 0x3f7e0003ffe007fb 0xe7efc0007ffc00ff

def z691 : W := mkw 0x48423c140c6fc61a 0x89084782818df8c3 0x8da678001cffc63a 0x91b4cf00039ff8c7

def z692 : W := mkw 0x2020080003fb6ff8 0x64040100007f6dff 0x07a0000003ffffff 0x80f40000007fffff

def z693 : W := mkw 0xa0bf45a003b13000 0x1417e8b400762600 0x47fe07c003e1f804 0x68ffc0f8007c3f00

def z694 : W := mkw 0x217dd002db9205b0 0x242fba005b7240b6 0x3a180003ff0007fb 0xa74300007fe000ff

def z695 : W := mkw 0x00429e030c6b4618 0x000853c0618d68c3 0xede7fe031cffc63a 0xddbcffc0639ff8c7

def z696 : W := mkw 0x0002040000210000 0x0000408000042000 0x45e6060000e1c000 0x48bcc0c0001c3800

def z697 : W := mkw 0x0216050094000000 0x0042c0a012800000 0x080600001c000000 0x0100c00003800000

def z698 : W := mkw 0xe9ffffbfdffff7ba 0xbd3ffff7fbfffef7 0xffffffffffffffff 0xffffffffffffffff

def z699 : W := mkw 0xe8f6ff1f0eefe61a 0x9d1edfe3e1ddfcc3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z700 : W := mkw 0x0002860f0427c608 0x800050c1e084f8c1 0x6de7863f1cffc63a 0xcdbcf0c7e39ff8c7

def z701 : W := mkw 0x02769f43beeb6f78 0x404ed3e877dd6def 0xffffffc3ffffffff 0xfffffff87fffffff

def z702 : W := mkw 0xe02908a403fdb000 0x1c052114807fb600 0x47f987fc03fff804 0x68ff30ff807fff00

def z703 : W := mkw 0x40008a0f006fc61a 0x88001141e00df8c3 0x65e1863f00ffc63a 0xccbc30c7e01ff8c7

def z704 : W := mkw 0xe0bfefbf03fff600 0x9c17fdf7e07ffec0 0xe7ffffff03fffe06 0x7cffffffe07fffc0

def z705 : W := mkw 0x0036050002a16b68 0x4006c0a000542d6d 0x47fe07c003e1ffff 0xe8ffc0f8007c3fff

def z706 : W := mkw 0x040902ed6114dac1 0x8081205dac229b58 0x529807fce301f9c5 0x2a5300ff9c603f38

def z707 : W := mkw 0x1d40b01a48000000 0x03a8160349000000 0x8001f83c00000000 0x10003f0780000000

def z708 : W := mkw 0x159f65b040000000 0x02b3ecb608000000 0xc05ffffc00000000 0x780bffff80000000

def z709 : W := mkw 0x0c42b6fb2c000000 0x018856df65800000 0xe847ffff1c000000 0x5d08ffffe3800000

def z710 : W := mkw 0x40000804017fd61a 0x88000100802ffac3 0x07a0000003fffe3e 0x80f40000007fffc7

def z711 : W := mkw 0x1fdff7fbfc210008 0x03fbfeff7f842001 0xf95ffffffce00038 0xff2bffffff9c0007

def z712 : W := mkw 0x1fcbf6fbfc000000 0x03f97edf7f800000 0xf847fe3ffc000000 0x5f08ffc7ff800000

def z713 : W := mkw 0x20000804015eded1 0xa4000100802bdbda 0x06a00000031fffc7 0x00d400000063fff8

def z714 : W := mkw 0x0034080092c80120 0x0006810012590024 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z715 : W := mkw 0xde8227fd2425fa48 0x5bd044ffa484bf49 0x408007fc0001f804 0x081000ff80003f00

def z716 : W := mkw 0x1589c2ef6116dec1 0x82b1385dec22dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z717 : W := mkw 0x1fdff7fbfd124ec0 0x03fbfeff7fa249d8 0xfeffffffff1fffc7 0x7fdfffffffe3fff8

def z718 : W := mkw 0x1bf6f75bbea16b68 0x437edeeb77d42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z719 : W := mkw 0xe0a968b403fdb000 0x1c152d16807fb600 0xc7f9fffc03fff804 0x78ff3fff807fff00

def z720 : W := mkw 0x139f65b090000000 0x0273ecb612000000 0xc05ffffc00000000 0x780bffff80000000

def z721 : W := mkw 0xa2b64741b6a16b68 0x5456c8e836d42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z722 : W := mkw 0x040982ef6006ce40 0x8081305dec00d9c8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z723 : W := mkw 0x0489e2fb60000000 0x00913c5f6c000000 0xf059ffffe0000000 0x7e0b3ffffc000000

def z724 : W := mkw 0x1ffff7fbfe802120 0x43fffeff7fd00424 0xf85ffffffc000000 0x7f0bffffff800000

def z725 : W := mkw 0x1ffff7fbfea12128 0x43fffeff7fd42425 0xff7fffffffe007fb 0xffeffffffffc00ff

def z726 : W := mkw 0x3ea22ff927da05b0 0x27d445ff24fb40b6 0x472007fc03fe07fb 0x88e400ff807fc0ff

def z727 : W := mkw 0xc0000804006ff61a 0x98000100800dfec3 0x05a0000000fffe3e 0x80b40000001fffc7

def z728 : W := mkw 0xe0000804015c9000 0x1c000100802b9200 0x06a00000031ff804 0x00d400000063ff00

def z729 : W := mkw 0xe020080403ffb412 0x9c040100807ff682 0x07a0000003fff804 0x00f40000007fff00

def z730 : W := mkw 0x40000804006fc61a 0x88000100800df8c3 0x2de600031cffc63a 0xc5bcc000639ff8c7

def z731 : W := mkw 0x579d49e4f06fc61a 0x8af3a93c9e0df8c3 0x15b801c0e0ffc63a 0xa2b700381c1ff8c7

def z732 : W := mkw 0x040982ef611498c1 0x0081305dec229318 0x76f987ffe31ff9c5 0x6edf30fffc63ff38

def z733 : W := mkw 0x4842be5f2c6fce5a 0x890857cbe58df9cb 0xfde7fe3ffcffc7fb 0xdfbcffc7ff9ff8ff

def z734 : W := mkw 0xe2bf6db497fdb000 0x1c57edb692ffb600 0xcffffffc1ffff804 0x79ffffff83ffff00

def z735 : W := mkw 0x1fdff7fbfc004a48 0x43fbfeff7f800949 0xf85ffffffc000000 0x7f0bffffff800000

def z736 : W := mkw 0x4040b816084e8410 0x08081702c109d082 0xad67f83f1cfe063a 0xd5acff07e39fc0c7

def z737 : W := mkw 0x1dc9f0ba48000000 0x03b93e1749000000 0xc059fffc00000000 0x780b3fff80000000

def z738 : W := mkw 0x044992eb68000000 0x0089325d6d000000 0xf85ffffffc000000 0x7f0bffffff800000

def z739 : W := mkw 0x000902e52116dec1 0x8001205ca422dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z740 : W := mkw 0x3d7dd80adbda05b0 0x27afbb015b7b40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z741 : W := mkw 0x0016251000000000 0x0002c4a200000000 0xc05ffffc00000000 0x780bffff80000000

def z742 : W := mkw 0x02362751b6a16b68 0x4046c4ea36d42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z743 : W := mkw 0xe2220f4527fdfa48 0x5c4441e8a4ffbf49 0x47a007c003fff804 0x08f400f8007fff00

def z744 : W := mkw 0x08d6f71b0c000000 0x011adee361800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z745 : W := mkw 0xe020080403fdf20a 0x9c040100807fbe41 0x07a0000003fff804 0x00f40000007fff00

def z746 : W := mkw 0x0842b65b2c000000 0x010856cb65800000 0xf85ffffffc000000 0x7f0bffffff800000

def z747 : W := mkw 0x40000804015eded3 0x88000100802bdbda 0x06a00000031fffc7 0x00d400000063fff8

def z748 : W := mkw 0x2020080403dc9000 0x04040100807b9200 0x07a0000003fff804 0x00f40000007fff00

def z749 : W := mkw 0xc0000804006db000 0x18000100800db600 0x05a0000000fff804 0x00b40000001fff00

def z750 : W := mkw 0x00dff5b208000000 0x001bfeb641000000 0xe85fffff1c000000 0x7d0bffffe3800000

def z751 : W := mkw 0x207498029bda05b0 0x240e9300537b40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z752 : W := mkw 0x40000804017fd69b 0x88000100802ffad3 0x05a0000000ffc63a 0x80b40000001ff8c7

def z753 : W := mkw 0x1de9f0ba4aa16b68 0x43bd3e1749542d6d 0x87a1f83c03e1ffff 0x90f43f07807c3fff

def z754 : W := mkw 0x1a9f65b004000000 0x0353ecb600800000 0xc05ffffc00000000 0x780bffff80000000

def z755 : W := mkw 0x02200241b6a16b68 0x4044004836d42d6d 0x7ff807c3ffe1ffff 0xefff00f87ffc3fff

def z756 : W := mkw 0x1c8960b800000000 0x03912c1700000000 0x8001f83c00000000 0x10003f0780000000

def z757 : W := mkw 0xe020080403fdf208 0x1c040100807fbe41 0x07a0000003fffe3e 0x80f40000007fffc7

def z758 : W := mkw 0x48022c14046fc61a 0x89004582808df8c3 0x05a0000000ffc63a 0x80b40000001ff8c7

def z759 : W := mkw 0x603f6d1403fda000 0x0c07eda2807fb400 0xc7fffffc03fff804 0x78ffffff807fff00

def z760 : W := mkw 0x3ffff7fbff9029e0 0x67fffeff7ff2053c 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z761 : W := mkw 0xe020080403fdfa48 0x5c040100807fbf49 0x07a0000003fff804 0x00f40000007fff00

def z762 : W := mkw 0x029f67f124216a48 0x4053ecfe24842d49 0xc0dffffc0001f804 0x781bffff80003f00

def z763 : W := mkw 0x1fd677f9bc000000 0x03faceff37800000 0xf85e7ffffc000000 0x7f0bcfffff800000

def z764 : W := mkw 0xa489c2ef6116dec1 0x9491385dec22dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z765 : W := mkw 0x40020c04006fc61a 0x88004180800df8c3 0x45e6060000ffc63a 0xc8bcc0c0001ff8c7

def z766 : W := mkw 0x484018040c6fc61a 0x89080300818df8c3 0x0da000001cffc63a 0x81b40000039ff8c7

def z767 : W := mkw 0x1f5ff65bfc000000 0x03ebfecb7f800000 0xf85ffe3ffc000000 0x7f0bffc7ff800000

def z768 : W := mkw 0x1fdff7fbfc000000 0x03fbfeff7f800000 0xfe7fffffff0007c3 0x7fcfffffffe000f8

def z769 : W := mkw 0xa6bd41e0f39039e1 0x54d7a83c1e72073c 0x121801c0e30039c5 0x224300381c600738

def z770 : W := mkw 0x0c4992ef6d16dec1 0x8189325deda2dbd8 0x7ef987ffff1fffc7 0x6fdf30ffffe3fff8

def z771 : W := mkw 0x00bf65b002800000 0x0017ecb600500000 0xc77ffffc03e00000 0x78efffff807c0000

def z772 : W := mkw 0x603f6cb403fd9000 0x0c07ed96807fb200 0xc7fffffc03fff804 0x78ffffff807fff00

def z773 : W := mkw 0x4842be1f0c6fc61a 0x890857c3e18df8c3 0xa907f83f1cfe063a 0x9520ff07e39fc0c7

def z774 : W := mkw 0x4840b81e086fc61a 0x89081703c10df8c3 0xade7f83f1cffc63a 0xd5bcff07e39ff8c7

def z775 : W := mkw 0x3dfdf0badb9001a0 0x27bfbe175b720034 0x9219f83ce30001c1 0x32433f079c600038

def z776 : W := mkw 0x21bd41a0d39001a0 0x2437a8341a720034 0x121801c0e30001c1 0x224300381c600038

def z777 : W := mkw 0xff609a4ffffdb000 0x1fec1349ffffb600 0x3fa00003fffff804 0x07f400007fffff00

def z778 : W := mkw 0x217dd802dbd80120 0x042fbb005b7b0024 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z779 : W := mkw 0xe034080493fdb120 0x1c068100927fb624 0x3ffe0003ffffffff 0xe7ffc0007fffffff

def z780 : W := mkw 0x1f40b25bfc000000 0x03e8164b7f800000 0xb801f83ffc000000 0x17003f07ff800000

def z781 : W := mkw 0x1e8b67f924000000 0x03d16cff24800000 0xc001fffc00000000 0x18003fff80000000

def z782 : W := mkw 0x03fff7f3fea16b68 0x407ffefe7fd42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z783 : W := mkw 0x179f67f1f4000000 0x02f3ecfe3e800000 0xf85ffffffc000000 0x7f0bffffff800000

def z784 : W := mkw 0xe4b6ef5b62eb6ec1 0x9c96ddeb6c5d6dd8 0xb1067803e0e007c3 0x1620cf007c1c00f8

def z785 : W := mkw 0x0c42b65b6c024ec1 0x818856cb6d8049d8 0xf847fe3ffc0007c3 0x5f08ffc7ff8000f8

def z786 : W := mkw 0x1fdff7fbfd124ec1 0x83fbfeff7fa249d8 0xfe7fffffff1e07c3 0x7fcfffffffe3c0f8

def z787 : W := mkw 0xe2896af5b55cdb68 0x5c512d5eb6ab9b6d 0xb801f83ffc1e07fb 0x97003f07ff83c0ff

def z788 : W := mkw 0x40000804006d801a 0x08000100800db003 0x05a0000000ffc038 0x80b40000001ff807

def z789 : W := mkw 0x1edff7fb2c000000 0x03dbfeff65800000 0xe85fffff1c000000 0x7d0bffffe3800000

def z790 : W := mkw 0xfbf67d109ee92128 0x5f7ecfa213dd2425 0x890678001ce00038 0x9120cf00039c0007

def z791 : W := mkw 0x1f76b75bfea16b68 0x43eed6eb7fd42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z792 : W := mkw 0x1fdff7fbfc000000 0x03fbfeff7f800000 0xb807f83ffc000000 0x1700ff07ff800000

def z793 : W := mkw 0x4020080402efc73a 0x88040100805df8e7 0x07a0000003ffc7fb 0x80f40000007ff8ff

def z794 : W := mkw 0x25745aedbaccdb71 0xa4ae8b5db7599b6e 0xc9867ffc1ce1f83c 0x9930cfff839c3f07

def z795 : W := mkw 0x017dd802daca0530 0x002fbb005b5940a6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z796 : W := mkw 0x0036251002a12000 0x0006c4a200542400 0xc7fffffc03e1f804 0x78ffffff807c3f00

def z797 : W := mkw 0x4c02265d2425ca4b 0x898044cba484b949 0x4080063c0001c000 0x081000c780003800

def z798 : W := mkw 0xe0bf6db407fdb008 0x1c17edb680ffb601 0xcffffffc1ffff83c 0xf9ffffff83ffff07

def z799 : W := mkw 0x000900a401149000 0x0001201480229200 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z800 : W := mkw 0x0000824f2116dec1 0x80001049e422dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z801 : W := mkw 0x0c49b0ba48000000 0x0189361749000000 0x8001f83c00000000 0x10003f0780000000

def z802 : W := mkw 0xb7bd41e0f3903960 0x56f7a83c1e72072c 0x121801c0e30039c5 0x224300381c600738

def z803 : W := mkw 0x008b65b000000000 0x00116cb600000000 0xc001fffc00000000 0x18003fff80000000

def z804 : W := mkw 0x1fdff7fbfc214208 0x03fbfeff7f842841 0xf8dffffffc01c000 0x7f1bffffff803800

def z805 : W := mkw 0x0d5ff6fbfc000000 0x01abfedf7f800000 0xf85ffffffc000000 0x7f0bffffff800000

def z806 : W := mkw 0x0942b61bdc0205b0 0x212856c37b8040b6 0xf847fe3ffc0007fb 0xdf08ffc7ff8000ff

def z807 : W := mkw 0x1bd677199c000000 0x037acee333800000 0xc8067e3c1c000000 0x1900cfc783800000

def z808 : W := mkw 0x1bd675b09c000000 0x037aceb613800000 0xc8067ffc1c000000 0x1900cfff83800000

def z809 : W := mkw 0x4842be1f0c6fc61a 0x890857c3e18df8c3 0xc987fe3c1cffc038 0x9930ffc7839ff807

def z810 : W := mkw 0xe0bf6db403fdb130 0x3c17edb6807fb626 0xc7fffffc03fff83c 0xf8ffffff807fff07

def z811 : W := mkw 0x1fdff7fbfc001841 0x03fbfeff7f800308 0xf85ffffffc003804 0x7f0bffffff800700

def z812 : W := mkw 0x1fcbf5ba4c000000 0x03f97eb749800000 0x8001f83c00000000 0x10003f0780000000

def z813 : W := mkw 0xfbf67d109ee92130 0x3f7ecfa213dd2426 0x890678001ce00038 0x9120cf00039c0007

def z814 : W := mkw 0x1dcbf5ba48000000 0x03b97eb749000000 0xc001fffc00000000 0x18003fff80000000

def z815 : W := mkw 0xe03d480403fdb000 0x1c07a900807fb600 0x07b8000003fff804 0x20f70000007fff00

def z816 : W := mkw 0x40022c14046d8008 0x08004582808db001 0xcde7fe3c1cffc038 0xd9bcffc7839ff807

def z817 : W := mkw 0x4942be1f4c6fc69a 0xa92857c3e98df8d3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z818 : W := mkw 0x0540924b68024ed1 0xa0a812496d0049da 0x30000003e00007c3 0x060000007c0000f8

def z819 : W := mkw 0x029f65f0b0000000 0x0053ecbe16000000 0xd05ffffce0000000 0x7a0bffff9c000000

def z820 : W := mkw 0xe020080403fff600 0x9c040100807ffec0 0x07a0000003fffe06 0x00f40000007fffc0

def z821 : W := mkw 0x40000a05006fc61a 0x88000140a00df8c3 0x65e0060300ffc63a 0xccbc00c0601ff8c7

def z822 : W := mkw 0x4842be1f0c6fc61a 0x890857c3e18df8c3 0xefffffff1ffffe3e 0xfdffffffe3ffffc7

def z823 : W := mkw 0xe9c9f8be495e9492 0xbd393f17c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z824 : W := mkw 0x0840b01a08020412 0x8108160341004082 0x8001f83c00000000 0x10003f0780000000

def z825 : W := mkw 0x040982ef61169480 0x0081305dec22d290 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z826 : W := mkw 0x158960b040000000 0x02b12c1608000000 0x8001f83c00000000 0x10003f0780000000

def z827 : W := mkw 0xe1bf6db4d3fdb1a0 0x3c37edb69a7fb634 0xffffffffffffffff 0xffffffffffffffff

def z828 : W := mkw 0x0876b71b0ea12000 0x010ed6e361d42400 0xefffffff1fe1f804 0x7dffffffe3fc3f00

def z829 : W := mkw 0x40000804015e9493 0x88000100802bd292 0x00000000001e0000 0x000000000003c000

def z830 : W := mkw 0x000900a441149080 0x0001201488229210 0x56f987fce31ff9c5 0x6adf30ff9c63ff38

def z831 : W := mkw 0x1e8227fd2425fa49 0xc3d044ffa484bf49 0x408007fc0001f804 0x081000ff80003f00

def z832 : W := mkw 0x42360f45b6edeb68 0x4846c1e8b6ddbd6d 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z833 : W := mkw 0xe1bf6db443fdb080 0x3c37edb6887fb610 0xc7fffffc03fff804 0x78ffffff807fff00

def z834 : W := mkw 0x0840924b2c024e5a 0x81081249658049cb 0x38000003fc0007fb 0x870000007f8000ff

def z835 : W := mkw 0x5dc9f8be495e9493 0x8bb93f17c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z836 : W := mkw 0xe020080403fff7ba 0xbc040100807ffef7 0x07a0000003ffffff 0x80f40000007fffff

def z837 : W := mkw 0x40022d14006da000 0x080045a2800db400 0xc5e7fffc00fff804 0x58bcffff801fff00

def z838 : W := mkw 0x1fdff7fbfc00001a 0x03fbfeff7f800003 0xf85ffffffc000038 0xff0bffffff800007

def z839 : W := mkw 0x17bd41e0f39039e1 0x42f7a83c1e72073c 0x121801c0e30039c5 0x224300381c600738

def z840 : W := mkw 0x1fdff7fbfc004208 0x03fbfeff7f800841 0xf85ffffffc00063a 0xff0bffffff8000c7

def z841 : W := mkw 0x1ffff7fbfea16b68 0x43fffeff7fd42d6d 0xf9dffffffce1f83c 0xff3bffffff9c3f07

def z842 : W := mkw 0x1ecbb7fb6c000000 0x03d976ff6d800000 0xf85ffffffc000000 0x7f0bffffff800000

def z843 : W := mkw 0x1fdff7fbfc0008c1 0x03fbfeff7f800118 0xf85ffffffc0001c1 0x7f0bffffff800038

def z844 : W := mkw 0x1fc9f1fa68000000 0x03f93e3f4d000000 0x8001f9fc00000000 0x10003f3f80000000

def z845 : W := mkw 0xa8fdd3ab0f92761a 0x951fba7561f24ec3 0x2a1801c31f003e3e 0xa543003863e007c7

def z846 : W := mkw 0x0a76b71b9ea12128 0x414ed6e373d42425 0xe947fe3f1ce00038 0xdd28ffc7e39c0007

def z847 : W := mkw 0x040982ef6114da40 0x0081305dec229b48 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z848 : W := mkw 0xe0bf6db403fdb01a 0x1c17edb6807fb603 0xc7fffffc03fff83c 0xf8ffffff807fff07

def z849 : W := mkw 0xe020080403fdb128 0x5c040100807fb625 0x07a0000003fff83c 0x80f40000007fff07

def z850 : W := mkw 0x4c409a4f6d7fdedb 0x89881349edaffbdb 0x3fa00003ffffffff 0x87f400007fffffff

def z851 : W := mkw 0x00bf65b002802000 0x0017ecb600500400 0xc25ffffc03003804 0x784bffff80600700

def z852 : W := mkw 0x213d40a0d39011a0 0x2427a8141a720234 0x121801c0e30039c5 0x224300381c600738

def z853 : W := mkw 0x02340140b2a16b68 0x4046802816542d6d 0x3ffe01c3ffe1ffff 0xe7ffc0387ffc3fff

def z854 : W := mkw 0xe020080403fdb1a0 0x3c040100807fb634 0x07a0000003fff9c5 0x00f40000007fff38

def z855 : W := mkw 0x1e9f67f9b4000000 0x03d3ecff36800000 0xf85ffffffc000000 0x7f0bffffff800000

def z856 : W := mkw 0xe8bf6db407fdb00a 0x1d17edb680ffb601 0xc7fffffc03fff804 0x78ffffff807fff00

def z857 : W := mkw 0x1bd675149d16dec1 0x837acea293a2dbd8 0x8ea678001f1fffc7 0x11d4cf0003e3fff8

def z858 : W := mkw 0xe42908e463fdb8c1 0x1c85211c8c7fb718 0x17b801c0e3fff9c5 0x22f700381c7fff38

def z859 : W := mkw 0x0042b41208000000 0x0008568241000000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z860 : W := mkw 0x0842be1b0c6b4618 0x010857c3618d68c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z861 : W := mkw 0x234bdf436d7b6ed8 0x64697be86daf6ddb 0xc081ffc0001ff804 0x18103ff80003ff00

def z862 : W := mkw 0xe0bf6db403fdb000 0x1c17edb6807fb600 0xf7ffffffe3ffffc7 0x7efffffffc7ffff8

def z863 : W := mkw 0x207dd8029bda0530 0x040fbb00537b40a6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z864 : W := mkw 0x409f6db4017d9000 0x0813edb6802fb200 0xc7fffffc03fff804 0x78ffffff807fff00

def z865 : W := mkw 0x40022cb4006d9000 0x08004596800db200 0xc5e7fffc00fff804 0x58bcffff801fff00

def z866 : W := mkw 0x1f40924bfc024f7a 0xc3e812497f8049ef 0x38000003fc0007fb 0x870000007f8000ff

def z867 : W := mkw 0x001f641000000000 0x0003ec8200000000 0xc05ffe3c00000000 0x780bffc780000000

def z868 : W := mkw 0x1fdff7fbfc020490 0x23fbfeff7f804092 0xf85ffffffc000000 0x7f0bffffff800000

def z869 : W := mkw 0x4a74b95ebacead72 0xc94e972bd759d5ae 0x9219f9fce31e39c5 0x32433f3f9c63c738

def z870 : W := mkw 0x0e7fb7fbfea16b68 0x41cff6ff7fd42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z871 : W := mkw 0x0802261904000000 0x010044c320800000 0xc047fe3c00000000 0x5808ffc780000000

def z872 : W := mkw 0x40360d0402eda000 0x0806c1a0805db400 0x47fe07c003fff804 0x68ffc0f8007fff00

def z873 : W := mkw 0x02340341b6a16b68 0x4046806836d42d6d 0x3fb801c3ffe1ffff 0xa7f700387ffc3fff

def z874 : W := mkw 0x1fdff5fafc000000 0x03fbfebf5f800000 0x981ff9fcfc000000 0x3303ff3f9f800000

def z875 : W := mkw 0x0a56b71b9c000000 0x014ad6e373800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z876 : W := mkw 0x48409a0f0c4ec61a 0x89081341e189d8c3 0x280000031c1e063a 0x850000006383c0c7

def z877 : W := mkw 0x009f65b000212000 0x0013ecb600042400 0xc0dffffc0001f804 0x781bffff80003f00

def z878 : W := mkw 0x1fddf3fbfc000000 0x03fbbe7f7f800000 0xb819f9fffc000000 0x37033f3fff800000

def z879 : W := mkw 0xa1fdd902dbda25b0 0x343fbb205b7b44b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z880 : W := mkw 0x0c40924b6c024ec1 0x818812496d8049d8 0x38000003fc0007c3 0x070000007f8000f8

def z881 : W := mkw 0x0842b61b0c23461a 0x810856c3618468c3 0xede7fe3f1ce1c63a 0xddbcffc7e39c38c7

def z882 : W := mkw 0x3ffff7fbffb16be8 0x67fffeff7ff62d7d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z883 : W := mkw 0xc2b62751b6a16b68 0x5856c4ea36d42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z884 : W := mkw 0x40008806006fc61a 0x88001100c00df8c3 0x25e1800300ffc63a 0xc4bc3000601ff8c7

def z885 : W := mkw 0xe020080403ffb410 0x1c040100807ff682 0x07a0000003fffe3e 0x80f40000007fffc7

def z886 : W := mkw 0x1dc9f2bb4c02461a 0x83b93e57698048c3 0xa801f83f1c00063a 0x95003f07e38000c7

def z887 : W := mkw 0x1ff677f9bea16b68 0x43feceff37d42d6d 0xfffe7fffffe1ffff 0xffffcffffffc3fff

def z888 : W := mkw 0x00bf65b002a16b68 0x4017ecb600542d6d 0xc7fffffc03e1ffff 0xf8ffffff807c3fff

def z889 : W := mkw 0xe0bf6db403fdb000 0x1c17edb6807fb600 0xefffffff1ffffe3e 0xfdffffffe3ffffc7

def z890 : W := mkw 0x1ddff5bad8000000 0x03bbfeb75b000000 0xf85ffffffc000000 0x7f0bffffff800000

def z891 : W := mkw 0xe08948a4015c9000 0x1c112914802b9200 0x00000000001e0000 0x000000000003c000

def z892 : W := mkw 0x1ffff7fbfe806b60 0x43fffeff7fd00d6c 0xfeffffffff01ffc7 0x7fdfffffffe03ff8

def z893 : W := mkw 0x1fdf75f0fc000000 0x03fbeebe1f800000 0xd85ffffcfc000000 0x7b0bffff9f800000

def z894 : W := mkw 0x1cc0b0ba08000000 0x0398161741000000 0x8001f83c00000000 0x10003f0780000000

def z895 : W := mkw 0x6d49f8be495e9493 0xada93f17c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z896 : W := mkw 0x40000804017d9000 0x08000100802fb200 0x07a0000003fff804 0x00f40000007fff00

def z897 : W := mkw 0x3ffff7fbff9001a0 0x27fffeff7ff20034 0xff7fffffffe007fb 0xffeffffffffc00ff

def z898 : W := mkw 0x40423c14086d8010 0x08084782810db002 0xcde7fe3c1cffc038 0xd9bcffc7839ff807

def z899 : W := mkw 0x613d4804d3ffc7ba 0xac27a9009a7ff8f7 0x17b80000e3ffc7fb 0xa2f700001c7ff8ff

def z900 : W := mkw 0x4020080402eda000 0x08040100805db400 0x07a0000003fff804 0x00f40000007fff00

def z901 : W := mkw 0x1dc9f2fb68000000 0x03b93e5f6d000000 0xc001fffc00000000 0x18003fff80000000

def z902 : W := mkw 0x4c4b3cf06d7918db 0x0989679e0daf231b 0x9b1e79c0ffe039fd 0xb363cf381ffc073f

def z903 : W := mkw 0x040902ed6116dec1 0x8081205dac22dbd8 0x56b807fce31fffc7 0x2ad700ff9c63fff8

def z904 : W := mkw 0x1dc9f0ba49120480 0x03b93e1749224090 0xb679f83fe31e07c3 0x76cf3f07fc63c0f8

def z905 : W := mkw 0x1ec2b7fb2c000000 0x03d856ff65800000 0xc001fffc00000000 0x18003fff80000000

def z906 : W := mkw 0x3ffff7fbff900000 0x07fffeff7ff20000 0xfa5fffffff000000 0x7f4bffffffe00000

def z907 : W := mkw 0x1ffff7fbfea12960 0x43fffeff7fd4252c 0xffffffffffe1f9c5 0x7ffffffffffc3f38

def z908 : W := mkw 0x2509c2ef6116dec1 0xa4a1385dec22dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z909 : W := mkw 0xc1c2b5b6d827b5b0 0x383856b6db04f6b6 0x788007fffc01ffff 0x8f1000ffff803fff

def z910 : W := mkw 0xa2bd41a093903120 0x5457a83412720624 0x021801c003003804 0x2043003800600700

def z911 : W := mkw 0x063f85aed7b7b5a9 0xc0c7f0b5daf6f6b5 0x0907803c1cfe0038 0x8120f007839fc007

def z912 : W := mkw 0x3bf67d109ee92138 0x677ecfa213dd2427 0x890678001ce00038 0x9120cf00039c0007

def z913 : W := mkw 0x0842b61f0c27c608 0x810856c3e184f8c1 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z914 : W := mkw 0x1fddf1faf8000000 0x03fbbe3f5f000000 0xb85ff9fffc000000 0x770bff3fff800000

def z915 : W := mkw 0x0040920b08000000 0x0008124161000000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z916 : W := mkw 0x179fe7fbf0000000 0x02f3fcff7e000000 0xf05fffffe0000000 0x7e0bfffffc000000

def z917 : W := mkw 0xe1bf6db4d3fdb000 0x1c37edb69a7fb600 0xd7fffffce3fff804 0x7affffff9c7fff00

def z918 : W := mkw 0x2020080403dedec1 0x84040100807bdbd8 0x07a0000003ffffc7 0x00f40000007ffff8

def z919 : W := mkw 0x0000201000000000 0x0000040200000000 0x8001f83c00000000 0x10003f0780000000

def z920 : W := mkw 0x049fe7fb60024ec1 0x8093fcff6c0049d8 0xf05fffffe00007c3 0x7e0bfffffc0000f8

def z921 : W := mkw 0x0a360749b6a16b6a 0xc146c0e936d42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z922 : W := mkw 0x1dc9f0ba48020490 0x23b93e1749004092 0x8001f83c00000000 0x10003f0780000000

def z923 : W := mkw 0x4020080403fffffb 0xc8040100807fffff 0x07a0000003ffffff 0x80f40000007fffff

def z924 : W := mkw 0x40bf6db402eda000 0x0817edb6805db400 0xc7fffffc03fff804 0x78ffffff807fff00

def z925 : W := mkw 0x000900e421149840 0x0001201c84229308 0x56f987fce31ff9c5 0x6adf30ff9c63ff38

def z926 : W := mkw 0x040982ef6116dec1 0x8081305dec22dbd8 0x7fff87ffffffffff 0xeffff0ffffffffff

def z927 : W := mkw 0x0a42b65bbc004b68 0x414856cb7780096d 0xf847fe3ffc0007fb 0xdf08ffc7ff8000ff

def z928 : W := mkw 0x1fdff7fbfc020410 0x03fbfeff7f804082 0xf85ffffffc00063a 0xff0bffffff8000c7

def z929 : W := mkw 0x257dd8aadbda05b0 0x24afbb155b7b40b6 0xbf7ff83ffffe07fb 0xf7efff07ffffc0ff

def z930 : W := mkw 0xe3f67d109ee92138 0x7c7ecfa213dd2427 0x890678001ce00038 0x9120cf00039c0007

def z931 : W := mkw 0x017dd002db9205a0 0x002fba005b7240b4 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z932 : W := mkw 0x0040980e084e8410 0x80081301c109d082 0xad67f83f1cfe063a 0xd5acff07e39fc0c7

def z933 : W := mkw 0x2174d802dbda05b0 0x242e9b005b7b40b6 0xbf267803fffe07fb 0x97e4cf007fffc0ff

def z934 : W := mkw 0x0036074126a16a48 0x0006c0e824d42d49 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z935 : W := mkw 0x40000804006fde5b 0x88000100800dfbcb 0x05a0000000fffe3e 0x80b40000001fffc7

def z936 : W := mkw 0x0036070196a16328 0x0006c0e032d42c65 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z937 : W := mkw 0x1ffdf1fafa802960 0x43ffbe3f5f50052c 0x9219f9fce30039c5 0x32433f3f9c600738

def z938 : W := mkw 0xc08b2db4017db000 0x181165b6802fb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z939 : W := mkw 0x1ffff7fbfe802960 0x43fffeff7fd0052c 0xff7fffffffe03fff 0xffeffffffffc07ff

def z940 : W := mkw 0x1fc9f2fbfc000000 0x03f93e5f7f800000 0xf859fffffc000000 0x7f0b3fffff800000

def z941 : W := mkw 0x1fd6f7fbfc000000 0x03fadeff7f800000 0xf8067ffffc000000 0x1f00cfffff800000

def z942 : W := mkw 0x1fdff7fbfc020480 0x03fbfeff7f804090 0xf85ffffffc0007c3 0x7f0bffffff8000f8

def z943 : W := mkw 0x02b66751b6a16b68 0x4056ccea36d42d6d 0xfffe7fc3ffe1ffff 0xffffcff87ffc3fff

def z944 : W := mkw 0x040902ed6114dac1 0x8081205dac229b58 0x56f987fce31ff9c5 0x6adf30ff9c63ff38

def z945 : W := mkw 0x37bd41e0f39029e0 0x66f7a83c1e72053c 0x121801c0e30039c5 0x224300381c600738

def z946 : W := mkw 0x084236190c000000 0x010846c321800000 0xc8067e3c1c000000 0x1900cfc783800000

def z947 : W := mkw 0x40000804006f8410 0x08000100800df082 0x05a0000000ffc63a 0x80b40000001ff8c7

def z948 : W := mkw 0x21bf65b0d39001a0 0x2437ecb61a720034 0xd25ffffce30001c1 0x7a4bffff9c600038

def z949 : W := mkw 0x297ff61bdf9001a0 0x252ffec37bf20034 0xfa5ffe3fff0001c1 0x7f4bffc7ffe00038

def z950 : W := mkw 0x01fff5b2daa12120 0x003ffeb65b542424 0xffffffffffe1ffff 0xfffffffffffc3fff

def z951 : W := mkw 0x0b40924bfc024ffa 0xe16812497f8049ff 0x38000003fc0007fb 0x870000007f8000ff

def z952 : W := mkw 0xbffff7fbff903960 0x57fffeff7ff2072c 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z953 : W := mkw 0x015dd0a2d8000000 0x002bba145b000000 0xf85ffffffc000000 0x7f0bffffff800000

def z954 : W := mkw 0x40000804004c8000 0x0800010080099000 0x00000000001e0000 0x000000000003c000

def z955 : W := mkw 0x009f65b090000000 0x0013ecb612000000 0xf85ffffffc000000 0x7f0bffffff800000

def z956 : W := mkw 0x169f65f020000000 0x02d3ecbe04000000 0xc05ffffc00000000 0x780bffff80000000

def z957 : W := mkw 0xe0b66d1092e92120 0x1c16cda2125d2424 0x890678001ce00038 0x9120cf00039c0007

def z958 : W := mkw 0x3ffff7fbff9019e1 0x27fffeff7ff2033c 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z959 : W := mkw 0xa0bf65b002802000 0x1417ecb600500400 0xc05ffffc00000000 0x780bffff80000000

def z960 : W := mkw 0xe09f6db4017db000 0x1c13edb6802fb600 0xc0dffffc001ff804 0x781bffff8003ff00

def z961 : W := mkw 0x008960b401149000 0x00112c1680229200 0xc6f9fffc031ff804 0x78df3fff8063ff00

def z962 : W := mkw 0x0549d2eb68000000 0x00a93a5d6d000000 0xf059ffffe0000000 0x7e0b3ffffc000000

def z963 : W := mkw 0x0842be1f0c4ec610 0x810857c3e189d8c2 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z964 : W := mkw 0x1ebf67f9b6a16b68 0x43d7ecff36d42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z965 : W := mkw 0xe2360f45b7fdb000 0x1c46c1e8b6ffb600 0x7ffe07c3fffff804 0x6fffc0f87fffff00

def z966 : W := mkw 0x4a769f4fbeefef7a 0xc94ed3e9f7ddfdef 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z967 : W := mkw 0x257dd2ebfb9019e1 0x24afba5d7f72033c 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z968 : W := mkw 0x089f67b904000000 0x0113ecf720800000 0xc05ffffc00000000 0x780bffff80000000

def z969 : W := mkw 0x1dddf2fbf8000000 0x03bbbe5f7f000000 0xf85ffffffc000000 0x7f0bffffff800000

def z970 : W := mkw 0xa3bd41e0f39039e0 0x7477a83c1e72073c 0x121801c0e30039c5 0x224300381c600738

def z971 : W := mkw 0x1dddf0bad8000000 0x03bbbe175b000000 0x9019f83ce0000000 0x32033f079c000000

def z972 : W := mkw 0x0840b81a084a0410 0x0108170341094082 0xad67f83f1cfe063a 0xd5acff07e39fc0c7

def z973 : W := mkw 0x48423c140c6fc61a 0x89084782818df8c3 0xcde7fe3c1cffc63a 0xd9bcffc7839ff8c7

def z974 : W := mkw 0x1ffff7fbfe804b60 0x03fffeff7fd0096c 0xffffffffffe1ffff 0xfffffffffffc3fff

def z975 : W := mkw 0x4840b81e084e8412 0x89081703c109d082 0x8907f83c1cfe0038 0x9120ff07839fc007

def z976 : W := mkw 0xe0000804015e9490 0x3c000100802bd292 0x00000000001e0000 0x000000000003c000

def z977 : W := mkw 0x009fe7bb00000000 0x0013fcf760000000 0xe05fffff00000000 0x7c0bffffe0000000

def z978 : W := mkw 0x1ed6b7fbbc000000 0x03dad6ff77800000 0xf85ffffffc000000 0x7f0bffffff800000

def z979 : W := mkw 0xe020080403ffb481 0x9c040100807ff690 0x07a0000003fff804 0x00f40000007fff00

def z980 : W := mkw 0x35bd40a0d39001a0 0x26b7a8141a720034 0x12180000e30001c1 0x224300001c600038

def z981 : W := mkw 0x1ffff7fbfea12120 0x03fffeff7fd42424 0xffffffffffe1ffff 0xfffffffffffc3fff

def z982 : W := mkw 0x08fff7bb0ea16208 0x011ffef761d42c41 0xefffffff1fe1fe3e 0xfdffffffe3fc3fc7

def z983 : W := mkw 0x1fdff7fbfc000000 0x03fbfeff7f800000 0xd019fffce0000000 0x3a033fff9c000000

def z984 : W := mkw 0x1fdff7fbfd1205b0 0x23fbfeff7fa240b6 0xfe7fffffff1e07fb 0xffcfffffffe3c0ff

def z985 : W := mkw 0x044992ef6916dec1 0x8089325ded22dbd8 0xfeffffffff1fffc7 0x7fdfffffffe3fff8

def z986 : W := mkw 0x1fdff7fbfc210000 0x03fbfeff7f842000 0xfdfffffffce1c000 0x7fbfffffff9c3800

def z987 : W := mkw 0xa5bd41e0f39039e1 0x34b7a83c1e72073c 0x121801c0e30039c5 0x224300381c600738

def z988 : W := mkw 0x041dc2eb60000000 0x0083b85d6c000000 0xf05fffffe0000000 0x7e0bfffffc000000

def z989 : W := mkw 0x1dc9f0bad8000000 0x03b93e175b000000 0xb801f83ffc000000 0x17003f07ff800000

def z990 : W := mkw 0x1d40924b68024ec1 0x83a812496d0049d8 0x30000003e00007c3 0x060000007c0000f8

def z991 : W := mkw 0xa2bf67f1b7903960 0x5457ecfe36f2072c 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z992 : W := mkw 0x049f67f920000000 0x0093ecff24000000 0xc05ffffc00000000 0x780bffff80000000

def z993 : W := mkw 0x1ac2b71b0c000000 0x035856e361800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z994 : W := mkw 0x0202074124216a48 0x404040e824842d49 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z995 : W := mkw 0xe0bd49a403dcb000 0x1c17a934807b9600 0x021801c0031e3804 0x204300380063c700

def z996 : W := mkw 0xe2360f45b7ffffe9 0xdc46c1e8b6fffffd 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z997 : W := mkw 0xe029880643ffb480 0x1c053100c87ff690 0x37f98003e3ffffc7 0x66ff30007c7ffff8

def z998 : W := mkw 0xbffff7fbfe802000 0x17fffeff7fd00400 0xf85ffffffc000000 0x7f0bffffff800000

def z999 : W := mkw 0x1fdff7fbfd101000 0x03fbfeff7fa20200 0xfa5fffffff003804 0x7f4bffffffe00700

def z1000 : W := mkw 0xc842be1f0c6ff61a 0x990857c3e18dfec3 0xede7fe3f1cfffe3e 0xddbcffc7e39fffc7

def z1001 : W := mkw 0x1fdff7fbfc004a40 0x03fbfeff7f800948 0xf8dffffffc01f804 0x7f1bffffff803f00

def z1002 : W := mkw 0x1bff75b09ea12128 0x437feeb613d42425 0xcffffffc1fe1f83c 0xf9ffffff83fc3f07

def z1003 : W := mkw 0x097ff61bdea14328 0x012ffec37bd42865 0xfffffe3fffe1c7fb 0xffffffc7fffc38ff

def z1004 : W := mkw 0x1fcbf7fbfc000000 0x03f97eff7f800000 0xf801fffffc000000 0x1f003fffff800000

def z1005 : W := mkw 0x1fdff7fbfc214a48 0x03fbfeff7f842949 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1006 : W := mkw 0x48429e0f0c6fc61a 0x890853c1e18df8c3 0x6de606031cffc63a 0xcdbcc0c0639ff8c7

def z1007 : W := mkw 0xecc9f8be495e9493 0x9d993f17c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z1008 : W := mkw 0x44008a4f606fcedb 0x88801149ec0df9db 0x35a00003e0ffc7fb 0x86b400007c1ff8ff

def z1009 : W := mkw 0x1dcbf6fb6c000000 0x03b97edf6d800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1010 : W := mkw 0x009fe5b240000000 0x0013fcb648000000 0xf05fffffe0000000 0x7e0bfffffc000000

def z1011 : W := mkw 0x0042bc12084a0410 0x0008578241094082 0xed67fe3f1cfe063a 0xddacffc7e39fc0c7

def z1012 : W := mkw 0x1fdff7fbfc212008 0x43fbfeff7f842401 0xf85ffffffc000000 0x7f0bffffff800000

def z1013 : W := mkw 0x049fe5ba40000000 0x0093fcb748000000 0xc05ffffc00000000 0x780bffff80000000

def z1014 : W := mkw 0x35fdd8a2dbda05b0 0x26bfbb145b7b40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1015 : W := mkw 0x029f67f124000000 0x0053ecfe24800000 0xc05ffffc00000000 0x780bffff80000000

def z1016 : W := mkw 0x0c4bb6fb6c214a48 0x018976df6d842949 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1017 : W := mkw 0x040980e661169cc1 0x0081301ccc22d398 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1018 : W := mkw 0x4842be1f0c4e8412 0x890857c3e189d082 0xed67fe3f1cfe063a 0xddacffc7e39fc0c7

def z1019 : W := mkw 0x3dc9f0ba49100080 0x27b93e1749220010 0x8001f83c00000000 0x10003f0780000000

def z1020 : W := mkw 0x084234100c000000 0x0108468201800000 0xc847fe3c1c000000 0x5908ffc783800000

def z1021 : W := mkw 0x0a362759b6a16b68 0x4146c4eb36d42d6d 0x7ffe07ffffe1ffff 0xefffc0fffffc3fff

def z1022 : W := mkw 0x41409806d86fc7ba 0xa8281300db0df8f7 0x3da00003fcffc7fb 0x87b400007f9ff8ff

def z1023 : W := mkw 0x1fddf3fbf8000000 0x03fbbe7f7f000000 0xf059ffffe0000000 0x7e0b3ffffc000000

def z1024 : W := mkw 0x1fdff7fbfc000000 0x03fbfeff7f800000 0xfd7ffffffce0063a 0xffafffffff9c00c7

def z1025 : W := mkw 0xe0220c0403fdb000 0x1c044180807fb600 0x47e6060003fff804 0x48fcc0c0007fff00

def z1026 : W := mkw 0x1fdff5faf8000000 0x03fbfebf5f000000 0xd05ffffce0000000 0x7a0bffff9c000000

def z1027 : W := mkw 0x001d40a401149000 0x0003a81480229200 0xc6fffffc031ff804 0x78dfffff8063ff00

def z1028 : W := mkw 0x0a76b75bbea36f7a 0xc14ed6eb77d46def 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1029 : W := mkw 0xa17dd802dbda35b0 0x342fbb005b7b46b6 0xbf7ff803fffe3fff 0xf7efff007fffc7ff

def z1030 : W := mkw 0x4a609a4fbeefef7a 0xc94c1349f7ddfdef 0x3fa00003ffffffff 0x87f400007fffffff

def z1031 : W := mkw 0x213d4800d3d801a0 0x2427a9001a7b0034 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1032 : W := mkw 0x1fdff7fbfd100080 0x03fbfeff7fa20010 0xfa5fffffff0001c1 0x7f4bffffffe00038

def z1033 : W := mkw 0x049f65f0611018c1 0x0093ecbe0c220318 0xd25ffffce30039c5 0x7a4bffff9c600738

def z1034 : W := mkw 0x17bf67f1f6a16b68 0x42f7ecfe3ed42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1035 : W := mkw 0x1ffff7fbfe800000 0x03fffeff7fd00000 0xff7fffffffe00000 0x7feffffffffc0000

def z1036 : W := mkw 0x0c40924b68024ed3 0x818812496d0049da 0x30000003e00007c3 0x060000007c0000f8

def z1037 : W := mkw 0xe0360d0403fdb000 0x1c06c1a0807fb600 0x07a6000003fff804 0x00f4c000007fff00

def z1038 : W := mkw 0x1fdff7fbfc020412 0x83fbfeff7f804082 0xf85ffffffc000000 0x7f0bffffff800000

def z1039 : W := mkw 0x4842bc1e0c6f841a 0x89085783c18df083 0xad67f83f1cfe063a 0xd5acff07e39fc0c7

def z1040 : W := mkw 0x040002ed2116dec1 0x8080005da422dbd8 0x76f807ffe31fffc7 0x6edf00fffc63fff8

def z1041 : W := mkw 0x0549d0aa48000000 0x00a93a1549000000 0x8001f83c00000000 0x10003f0780000000

def z1042 : W := mkw 0xc09f65b000212000 0x1813ecb600042400 0xc05ffffc00000000 0x780bffff80000000

def z1043 : W := mkw 0x008225b000000000 0x001044b600000000 0xc047fffc00000000 0x5808ffff80000000

def z1044 : W := mkw 0x00409806084e8410 0x00081300c109d082 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1045 : W := mkw 0xe0360d0493ffb5b0 0x3c06c1a0927ff6b6 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z1046 : W := mkw 0x094bf61b4c000000 0x01297ec369800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1047 : W := mkw 0x0842b65b2c004a40 0x010856cb65800948 0xfeffffffff01ffc7 0x7fdfffffffe03ff8

def z1048 : W := mkw 0x5f409a4ffc6fc61a 0x8be81349ff8df8c3 0x3da00003fcffc63a 0x87b400007f9ff8c7

def z1049 : W := mkw 0x01dff5b2d80205b0 0x203bfeb65b0040b6 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1050 : W := mkw 0x009fe5b241120480 0x0013fcb648224090 0xf67fffffe31e07c3 0x7ecffffffc63c0f8

def z1051 : W := mkw 0x00409a0b084a0410 0x0008134161094082 0xed67fe3f1cfe063a 0xddacffc7e39fc0c7

def z1052 : W := mkw 0xe0a009a403fdb000 0x1c140134807fb600 0x07a001c003fff804 0x00f40038007fff00

def z1053 : W := mkw 0x029f65b094000000 0x0053ecb612800000 0xc85ffffc1c000000 0x790bffff83800000

def z1054 : W := mkw 0x1dc9f0ba48000000 0x03b93e1749000000 0xb059f83fe0000000 0x760b3f07fc000000

def z1055 : W := mkw 0xe020080403fdfa41 0x9c040100807fbf48 0x07a0000003fff804 0x00f40000007fff00

def z1056 : W := mkw 0x008960b000000000 0x00112c1600000000 0xc059fffc00000000 0x780b3fff80000000

def z1057 : W := mkw 0xe0bf6db493fdb000 0x1c17edb6927fb600 0xfffffffffffff804 0x7fffffffffffff00

def z1058 : W := mkw 0x1fcbf7fb6c000000 0x03f97eff6d800000 0xf059ffffe0000000 0x7e0b3ffffc000000

def z1059 : W := mkw 0x040ba6fb60000000 0x008174df6c000000 0xf05fffffe0000000 0x7e0bfffffc000000

def z1060 : W := mkw 0xbffff7fbffb17b68 0x57fffeff7ff62f6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1061 : W := mkw 0xf5bf6db443fdb000 0x1eb7edb6887fb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z1062 : W := mkw 0x0a42b75b2c000000 0x014856eb65800000 0xe847ffff1c000000 0x5d08ffffe3800000

def z1063 : W := mkw 0x00000804004ec610 0x800001008009d8c2 0x05a0000000ffc63a 0x80b40000001ff8c7

def z1064 : W := mkw 0x1fdff7fbfc004a41 0x83fbfeff7f800948 0xf85ffffffc000000 0x7f0bffffff800000

def z1065 : W := mkw 0xa0bd49a403dcb000 0x1417a934807b9600 0xc7fffffc03fff804 0x78ffffff807fff00

def z1066 : W := mkw 0x4842bc1e0c6f841a 0x89085783c18df083 0xcde7fe3c1cffc038 0xd9bcffc7839ff807

def z1067 : W := mkw 0x693f661dd7b5c3aa 0xad27ecc3baf6b875 0x5298063ce301c1c1 0x2a5300c79c603838

def z1068 : W := mkw 0x009f65b000000000 0x0013ecb600000000 0xc6fffffc0301f804 0x78dfffff80603f00

def z1069 : W := mkw 0x0740924bfc024ff9 0xe0e812497f8049ff 0x38000003fc0007fb 0x870000007f8000ff

def z1070 : W := mkw 0x04bfe7fb62a16a40 0x0097fcff6c542d48 0xf7ffffffe3e1ffc7 0x7efffffffc7c3ff8

def z1071 : W := mkw 0x2174d802daca05b0 0x242e9b005b5940b6 0xbd67f803fcfe07fb 0xd7acff007f9fc0ff

def z1072 : W := mkw 0x00409802084a0410 0x0008130041094082 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1073 : W := mkw 0x5ac2bf1f0c6fc61a 0x8b5857e3e18df8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1074 : W := mkw 0x1ffff7fbfea16328 0x43fffeff7fd42c65 0xfdfffffffce1c63a 0xffbfffffff9c38c7

def z1075 : W := mkw 0xe4bd49e463fffec1 0x9c97a93c8c7fffd8 0x17b801c0e3ffffc7 0x22f700381c7ffff8

def z1076 : W := mkw 0x1fdff7fbfc00420a 0x83fbfeff7f800841 0xf85ffffffc000000 0x7f0bffffff800000

def z1077 : W := mkw 0x1dc9f0ba48020412 0x83b93e1749004082 0x8001f83c00000000 0x10003f0780000000

def z1078 : W := mkw 0xa8fff7bb0f903000 0x151ffef761f20600 0xea5fffff1f003804 0x7d4bffffe3e00700

def z1079 : W := mkw 0x1ffff7fbff9039e1 0x43fffeff7ff2073c 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z1080 : W := mkw 0x0c40924b2c024e5b 0x81881249658049cb 0x280000031c00063a 0x85000000638000c7

def z1081 : W := mkw 0xe0a22db403fdb000 0x1c1445b6807fb600 0xc7e7fffc03fff804 0x58fcffff807fff00

def z1082 : W := mkw 0xc8c2bf1f0c6fe61a 0x991857e3e18dfcc3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1083 : W := mkw 0x1e9fe7fb64000000 0x03d3fcff6c800000 0xf05fffffe0000000 0x7e0bfffffc000000

def z1084 : W := mkw 0x217dd902dbda25b0 0x242fbb205b7b44b6 0xbf7ff9c3fffe3fff 0xf7efff387fffc7ff

def z1085 : W := mkw 0x17bf65f0f2a12960 0x42f7ecbe1e54252c 0xd7fffffce3e1f9c5 0x7affffff9c7c3f38

def z1086 : W := mkw 0x4a42be5f2c6fce5a 0xc94857cbe58df9cb 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1087 : W := mkw 0xe2360f45b7ffff7a 0xdc46c1e8b6ffffef 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z1088 : W := mkw 0x1ab62751b6a16b68 0x4356c4ea36d42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1089 : W := mkw 0x3ffff7fbfe800120 0x27fffeff7fd00024 0xf85ffffffc000000 0x7f0bffffff800000

def z1090 : W := mkw 0x1ffff5badea12128 0x43fffeb75bd42425 0x8907f83c1ce00038 0x9120ff07839c0007

def z1091 : W := mkw 0x19df75b008000000 0x033beeb601000000 0xc05ffffc00000000 0x780bffff80000000

def z1092 : W := mkw 0x000982e76116dec0 0x0001305cec22dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1093 : W := mkw 0xe020080403ffff7a 0xdc040100807fffef 0x07a0000003ffffff 0x80f40000007fffff

def z1094 : W := mkw 0xa2bf67f1b7b17b68 0x5457ecfe36f62f6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1095 : W := mkw 0x1ddff7fb68000000 0x03bbfeff6d000000 0xf05fffffe0000000 0x7e0bfffffc000000

def z1096 : W := mkw 0x40020c04006d8000 0x08004180800db000 0x45e6060000ffc000 0x48bcc0c0001ff800

def z1097 : W := mkw 0x02340341b2806b60 0x4046806836500d6c 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1098 : W := mkw 0x1e360749b6a16b68 0x43c6c0e936d42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1099 : W := mkw 0x1ef6b7fbbea16b68 0x43ded6ff77d42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1100 : W := mkw 0x4842be1f0c6fcedb 0x890857c3e18df9db 0xede7fe3f1cffc7fb 0xddbcffc7e39ff8ff

def z1101 : W := mkw 0xe0a22d1403fdb000 0x1c1445a2807fb600 0x07a0000003fff804 0x00f40000007fff00

def z1102 : W := mkw 0x5bf67d109ee9213a 0x4b7ecfa213dd2427 0x890678001ce00038 0x9120cf00039c0007

def z1103 : W := mkw 0x42000a45b46fcf7a 0xc8400148b68df9ef 0x3da00003fcffc7fb 0x87b400007f9ff8ff

def z1104 : W := mkw 0xa1bd40a0d39011a0 0x3437a8141a720234 0x12180000e30001c1 0x224300001c600038

def z1105 : W := mkw 0x3dc9f8be495e9491 0xa7b93f17c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z1106 : W := mkw 0xc09f65b40135b000 0x1813ecb68026b600 0xc6fffffc031ff804 0x78dfffff8063ff00

def z1107 : W := mkw 0x1fdff7fbfc004200 0x03fbfeff7f800840 0xfcfffffffc01c602 0x7f9fffffff8038c0

def z1108 : W := mkw 0x1f40924bfc024fe9 0xc3e812497f8049fd 0x38000003fc0007fb 0x870000007f8000ff

def z1109 : W := mkw 0x040982ef6116dedb 0x8081305dec22dbdb 0x76f987ffe31fffff 0xeedf30fffc63ffff

def z1110 : W := mkw 0x40409a0f086fc61a 0x88081341e10df8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1111 : W := mkw 0x40000a45206fce5a 0x88000148a40df9cb 0x77f807c3e3ffffff 0xeeff00f87c7fffff

def z1112 : W := mkw 0x009f65b001100000 0x0013ecb600220000 0xc67ffffc031e0000 0x78cfffff8063c000

def z1113 : W := mkw 0x015dd20bd8000000 0x002bba417b000000 0xf85ffe3ffc000000 0x7f0bffc7ff800000

def z1114 : W := mkw 0x1fdff7fbfc000960 0x43fbfeff7f80012c 0xf85ffffffc0001c1 0x7f0bffffff800038

def z1115 : W := mkw 0x02360741b6a12120 0x0046c0e836d42424 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1116 : W := mkw 0x21fdd9a2dbda05b0 0x243fbb345b7b40b6 0xbf7ff9c3fffe07fb 0xf7efff387fffc0ff

def z1117 : W := mkw 0x0842b61b0c210008 0x010856c361842001 0xe947fe3f1ce00038 0xdd28ffc7e39c0007

def z1118 : W := mkw 0xe020080403fdb960 0x5c040100807fb72c 0x07a0000003fff9c5 0x00f40000007fff38

def z1119 : W := mkw 0x37bd41e0f39019e1 0x26f7a83c1e72033c 0x121801c0e30039c5 0x224300381c600738

def z1120 : W := mkw 0x5e8227fd2425ea4a 0xcbd044ffa484bd49 0x408007fc0001f804 0x081000ff80003f00

def z1121 : W := mkw 0x0489e0ba40000000 0x00913c1748000000 0x8001f83c00000000 0x10003f0780000000

def z1122 : W := mkw 0x203d480093da05b0 0x2407a900127b40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1123 : W := mkw 0x6020080402efc73a 0xac040100805df8e7 0x05a0000000ffc63a 0x80b40000001ff8c7

def z1124 : W := mkw 0x08c2b7bb0c000000 0x011856f761800000 0xe847ffff1c000000 0x5d08ffffe3800000

def z1125 : W := mkw 0x217dd8a2dbda15b0 0x242fbb145b7b42b6 0xbf7ff9c3fffe3fff 0xf7efff387fffc7ff

def z1126 : W := mkw 0x1ffff7fbfea36ff8 0x63fffeff7fd46dff 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1127 : W := mkw 0x2020080403de95b0 0x24040100807bd2b6 0x07a0000003ffffff 0x80f40000007fffff

def z1128 : W := mkw 0x095ff61bdc0247ba 0xa12bfec37b8048f7 0xf85ffe3ffc0007fb 0xff0bffc7ff8000ff

def z1129 : W := mkw 0x1ffff7fbfea12000 0x03fffeff7fd42400 0xf95ffffffce00000 0x7f2bffffff9c0000

def z1130 : W := mkw 0x273d41e0f39039e1 0x64e7a83c1e72073c 0x121801c0e30039c5 0x224300381c600738

def z1131 : W := mkw 0xe0360f0507fff61a 0x9c06c1e0a0fffec3 0x6ffe07c31ffffe3e 0xedffc0f863ffffc7

def z1132 : W := mkw 0x1bd6f51a9c000000 0x037adea353800000 0x8807f83c1c000000 0x1100ff0783800000

def z1133 : W := mkw 0x001d40a000000000 0x0003a81400000000 0xc05ffffc00000000 0x780bffff80000000

def z1134 : W := mkw 0x4842be1f0c6fee5a 0xc90857c3e18dfdcb 0xede7fe3f1cfffe3e 0xddbcffc7e39fffc7

def z1135 : W := mkw 0xa1bd41a093903120 0x3437a83412720624 0x021801c003003804 0x2043003800600700

def z1136 : W := mkw 0x1fdff7bbdc000000 0x03fbfef77b800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1137 : W := mkw 0xe020080403fffff1 0xbc040100807ffffe 0x07a0000003ffffff 0x80f40000007fffff

def z1138 : W := mkw 0x1fc9f0faf8000000 0x03f93e1f5f000000 0x9001f83ce0000000 0x12003f079c000000

def z1139 : W := mkw 0x040982ef6516dec9 0x8081305deca2dbd9 0x7ef987ffff1fffff 0xefdf30ffffe3ffff

def z1140 : W := mkw 0x4842be1f4c6fc69a 0x890857c3e98df8d3 0xfde7fe3ffcffc7fb 0xdfbcffc7ff9ff8ff

def z1141 : W := mkw 0x1ffff7fbfea12128 0x43fffeff7fd42425 0xffffffffffe1f83c 0xfffffffffffc3f07

def z1142 : W := mkw 0x0842be1b0c4a461a 0x810857c3618948c3 0xed67fe3f1cfe063a 0xddacffc7e39fc0c7

def z1143 : W := mkw 0x3ffff7fbff9205b0 0x27fffeff7ff240b6 0xfa5fffffff0007fb 0xff4bffffffe000ff

def z1144 : W := mkw 0x40000804006fee5a 0xc8000100800dfdcb 0x05a0000000fffe3e 0x80b40000001fffc7

def z1145 : W := mkw 0x1bd675109c000000 0x037acea213800000 0xc847fe3c1c000000 0x5908ffc783800000

def z1146 : W := mkw 0x0a40924b2c024e5a 0xc1481249658049cb 0x280000031c00063a 0x85000000638000c7

def z1147 : W := mkw 0xca8227fd2425fa4a 0xd95044ffa484bf49 0x408007fc0001f804 0x081000ff80003f00

def z1148 : W := mkw 0x40000804006f8412 0x88000100800df082 0x05a0000000ffc000 0x00b40000001ff800

def z1149 : W := mkw 0x42362d1096e92128 0x4846c5a212dd2425 0x890678001ce00038 0x9120cf00039c0007

def z1150 : W := mkw 0xe4bf6db443fdb081 0x1c97edb6887fb610 0xc7fffffc03fff804 0x78ffffff807fff00

def z1151 : W := mkw 0x000908a4015c9000 0x00012114802b9200 0xc7fffffc03fff804 0x78ffffff807fff00

def z1152 : W := mkw 0x1fd675b89c000000 0x03faceb713800000 0x8806783c1c000000 0x1100cf0783800000

def z1153 : W := mkw 0x42020f45246fee5a 0xc84041e8a48dfdcb 0x45a007c000fffe3e 0x88b400f8001fffc7

def z1154 : W := mkw 0xe08968b4015c9000 0x1c112d16802b9200 0xc081fffc001ff804 0x18103fff8003ff00

def z1155 : W := mkw 0x4042be1f086fc610 0x880857c3e10df8c2 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1156 : W := mkw 0x015dd802d84a05b0 0x202bbb005b0940b6 0xbd7ff803fcfe07fb 0xf7afff007f9fc0ff

def z1157 : W := mkw 0xe0ab6db403fdb000 0x1c156db6807fb600 0xc7a1fffc03fff804 0x18f43fff807fff00

def z1158 : W := mkw 0xe1bf6db493fdb120 0x3c37edb6927fb624 0xc7fffffc03fff804 0x78ffffff807fff00

def z1159 : W := mkw 0xcc8227fd2425fa4b 0x999044ffa484bf49 0x408007fc0001f804 0x081000ff80003f00

def z1160 : W := mkw 0x1fdff7fbfc024edb 0x83fbfeff7f8049db 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1161 : W := mkw 0x4842be5f2c6fce5a 0x890857cbe58df9cb 0xede7ffff1cfffe3e 0xddbcffffe39fffc7

def z1162 : W := mkw 0xa09f65b001101000 0x1413ecb600220200 0xc05ffffc00000000 0x780bffff80000000

def z1163 : W := mkw 0xe2340944b3fdb960 0x5c468128967fb72c 0x17b801c0e3fff9c5 0x22f700381c7fff38

def z1164 : W := mkw 0x1fdff7fbfd101081 0x03fbfeff7fa20210 0xf85ffffffc000000 0x7f0bffffff800000

def z1165 : W := mkw 0x0856b71b0c000000 0x010ad6e361800000 0xe85fffff1c000000 0x7d0bffffe3800000

def z1166 : W := mkw 0x084bb61b4d120480 0x010976c369a24090 0xfe7ffe3fff1e07c3 0x7fcfffc7ffe3c0f8

def z1167 : W := mkw 0x1fdff7fbfc024600 0x83fbfeff7f8048c0 0xf85ffffffc000602 0x7f0bffffff8000c0

def z1168 : W := mkw 0x1bdff71bdc000000 0x037bfee37b800000 0xf85ffe3ffc000000 0x7f0bffc7ff800000

def z1169 : W := mkw 0x0c49b2fb68000000 0x0189365f6d000000 0xf059ffffe0000000 0x7e0b3ffffc000000

def z1170 : W := mkw 0x1fdff7fbfc000000 0x03fbfeff7f800000 0xfeffffffff01f804 0x7fdfffffffe03f00

def z1171 : W := mkw 0x0c0982ef6516decb 0x8181305deca2dbd9 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1172 : W := mkw 0x2020080403de95b1 0xa4040100807bd2b6 0x0720000003fe07fb 0x80e40000007fc0ff

def z1173 : W := mkw 0x40000804006fc600 0x88000100800df8c0 0x05a0000000ffc602 0x00b40000001ff8c0

def z1174 : W := mkw 0x1ffff7fbff9205a0 0x03fffeff7ff240b4 0xff7ffffffffe07fb 0xffefffffffffc0ff

def z1175 : W := mkw 0xe2bf6db493fdb120 0x5c57edb6927fb624 0xc7fffffc03fff804 0x78ffffff807fff00

def z1176 : W := mkw 0x00429e0f0c6fc618 0x800853c1e18df8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1177 : W := mkw 0x0876b61b9e800120 0x010ed6c373d00024 0xff7ffe3fffe007fb 0xffefffc7fffc00ff

def z1178 : W := mkw 0x0956f61b9c000000 0x012adec373800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1179 : W := mkw 0xbdc9f0ba49101000 0x17b93e1749220200 0x8001f83c00000000 0x10003f0780000000

def z1180 : W := mkw 0xe034080403fdb000 0x1c068100807fb600 0x07fe000003fff804 0x60ffc000007fff00

def z1181 : W := mkw 0x179d61f0f0000000 0x02f3ac3e1e000000 0x9019f9fce0000000 0x32033f3f9c000000

def z1182 : W := mkw 0x1fcbf7fb6c216a48 0x43f97eff6d842d49 0xc081fffc0001f804 0x18103fff80003f00

def z1183 : W := mkw 0x48022e1d046dc20a 0x890045c3a08db841 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1184 : W := mkw 0x01749802daca05b0 0x202e93005b5940b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1185 : W := mkw 0x1ebf67f926a16a48 0x43d7ecff24d42d49 0xc7fffffc03e1f804 0x78ffffff807c3f00

def z1186 : W := mkw 0x0842b61b0c214208 0x010856c361842841 0xe8c7fe3f1c01c000 0x5d18ffc7e3803800

def z1187 : W := mkw 0xbfdff7fbfd101000 0x17fbfeff7fa20200 0xf85ffffffc000000 0x7f0bffffff800000

def z1188 : W := mkw 0x19c970b008000000 0x03392e1601000000 0x8001f83c00000000 0x10003f0780000000

def z1189 : W := mkw 0xdfdff7fbfc212000 0x1bfbfeff7f842400 0xf85ffffffc000000 0x7f0bffffff800000

def z1190 : W := mkw 0x1f5dd2ebfc000000 0x03ebba5d7f800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1191 : W := mkw 0xe4208a4f63fffec1 0x9c841149ec7fffd8 0x37a00003e3ffffc7 0x06f400007c7ffff8

def z1192 : W := mkw 0x1fdf77f9bc000000 0x03fbeeff37800000 0xc85ffffc1c000000 0x790bffff83800000

def z1193 : W := mkw 0x1dc9f2fb68000000 0x03b93e5f6d000000 0xb001f83fe0000000 0x16003f07fc000000

def z1194 : W := mkw 0x09dff7bbdc000000 0x013bfef77b800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1195 : W := mkw 0x1fdff7fbfc000120 0x03fbfeff7f800024 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1196 : W := mkw 0x040982ef6116dec1 0x8081305dec22dbd8 0x529987fce31ff9c5 0x2a5330ff9c63ff38

def z1197 : W := mkw 0x0002261104214208 0x000044c220842841 0xede7fe3f1ce1c63a 0xddbcffc7e39c38c7

def z1198 : W := mkw 0x069fe7fbf4000000 0x00d3fcff7e800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1199 : W := mkw 0xe020080403ffffe9 0xdc040100807ffffd 0x07a0000003ffffff 0x80f40000007fffff

def z1200 : W := mkw 0x1ffff7fbfe800120 0x03fffeff7fd00024 0xfa5fffffff0001c1 0x7f4bffffffe00038

def z1201 : W := mkw 0x1f40924bfc024edb 0x83e812497f8049db 0x38000003fc0007fb 0x870000007f8000ff

def z1202 : W := mkw 0xc09f6db4006db000 0x1813edb6800db600 0xc5fffffc00fff804 0x78bfffff801fff00

def z1203 : W := mkw 0x1dc9f0ba49101081 0x03b93e1749220210 0x8001f83c00000000 0x10003f0780000000

def z1204 : W := mkw 0x40000804006dc208 0x08000100800db841 0x05a0000000ffc63a 0x80b40000001ff8c7

def z1205 : W := mkw 0x25609a4ffbdedff1 0xa4ac1349ff7bdbfe 0x3fa00003ffffffff 0x87f400007fffffff

def z1206 : W := mkw 0x1fdff7fbfc002840 0x43fbfeff7f800508 0xf85ffffffc003804 0x7f0bffffff800700

def z1207 : W := mkw 0x08cbf6bb0c000000 0x01197ed761800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1208 : W := mkw 0x4a42bf1f0c6fe61a 0xc94857e3e18dfcc3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1209 : W := mkw 0xe0b66db402edb000 0x1c16cdb6805db600 0xc5e7fffc00fff804 0x58bcffff801fff00

def z1210 : W := mkw 0x1fdff5badc000000 0x03fbfeb75b800000 0xc85ffffc1c000000 0x790bffff83800000

def z1211 : W := mkw 0xa08960b001101000 0x14112c1600220200 0x8001f83c00000000 0x10003f0780000000

def z1212 : W := mkw 0x040900e46116dec1 0x8081201c8c22dbd8 0x56f987fce31fffc7 0x6adf30ff9c63fff8

def z1213 : W := mkw 0xe0b66d1402eda000 0x1c16cda2805db400 0xc7fffffc03fff804 0x78ffffff807fff00

def z1214 : W := mkw 0x4842be1f0c6f841a 0x890857c3e18df083 0xe947fe3f1cfe0038 0xdd28ffc7e39fc007

def z1215 : W := mkw 0x400928b4015c9000 0x08012516802b9200 0xc6f9fffc031ff804 0x78df3fff8063ff00

def z1216 : W := mkw 0xe020080402edb000 0x1c040100805db600 0x0180000000e1f804 0x00300000001c3f00

def z1217 : W := mkw 0x257dd80adbda05b1 0xa4afbb015b7b40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1218 : W := mkw 0x03dff7f3fc000000 0x007bfefe7f800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1219 : W := mkw 0x0842b61b0c00001a 0x010856c361800003 0xe847fe3f1c000038 0xdd08ffc7e3800007

def z1220 : W := mkw 0xc0822db4006db000 0x181045b6800db600 0xc081fffc001ff804 0x18103fff8003ff00

def z1221 : W := mkw 0x0842b61b0c004208 0x010856c361800841 0xe847fe3f1c00063a 0xdd08ffc7e38000c7

def z1222 : W := mkw 0x00360741b2a16b60 0x0006c0e836542d6c 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1223 : W := mkw 0x01499802d95a05b0 0x202933005b2b40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1224 : W := mkw 0x000982af4116d680 0x80013055e822dad0 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1225 : W := mkw 0x0a56b75bbc024f7a 0xc14ad6eb778049ef 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1226 : W := mkw 0x4c42be5f2c6fce5b 0x898857cbe58df9cb 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1227 : W := mkw 0x0c4bb6fb6d1018c1 0x018976df6da20318 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z1228 : W := mkw 0x0942b61bdc000000 0x012856c37b800000 0xf847fe3ffc000000 0x5f08ffc7ff800000

def z1229 : W := mkw 0x01dff5b248000000 0x003bfeb649000000 0xc05ffffc00000000 0x780bffff80000000

def z1230 : W := mkw 0xe020080403fdb120 0x1c040100807fb624 0x07a0000003ffffff 0x80f40000007fffff

def z1231 : W := mkw 0x044992ef6916ded1 0x8089325ded22dbda 0x7ef987ffff1fffff 0xefdf30ffffe3ffff

def z1232 : W := mkw 0x6020080403de85b2 0xac040100807bd0b6 0x0720000003fe07fb 0x80e40000007fc0ff

def z1233 : W := mkw 0xfabf6db407fdb000 0x1f57edb680ffb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z1234 : W := mkw 0x0000024120004a40 0x0000004824000948 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1235 : W := mkw 0xe0000804017db000 0x1c000100802fb600 0x00800000001ff804 0x001000000003ff00

def z1236 : W := mkw 0xe1b66d1092e92120 0x3c36cda2125d2424 0x8106780000e00000 0x1020cf00001c0000

def z1237 : W := mkw 0x4a42bf5f2c6fc61a 0x894857ebe58df8c3 0xede7ffff1cffc63a 0xddbcffffe39ff8c7

def z1238 : W := mkw 0x42340944b2efef7a 0xc8468128965dfdef 0x17b801c0e3ffffff 0xa2f700381c7fffff

def z1239 : W := mkw 0x253d40a0d39011a1 0x24a7a8141a720234 0x12180000e30001c1 0x224300001c600038

def z1240 : W := mkw 0x253d40e0f39001a0 0x24a7a81c1e720034 0x121801c0e30001c1 0x224300381c600038

def z1241 : W := mkw 0x0862b61b0ea16b68 0x410c56c361d42d6d 0xefe7fe3f1fe1ffff 0xddfcffc7e3fc3fff

def z1242 : W := mkw 0x19c2f61b0c000000 0x03385ec361800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1243 : W := mkw 0x02160741b4214a48 0x0042c0e836842949 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1244 : W := mkw 0xe020080402efe61a 0x9c040100805dfcc3 0x05a0000000ffc63a 0x80b40000001ff8c7

def z1245 : W := mkw 0x085ff61b0c000000 0x010bfec361800000 0xe85ffe3f1c000000 0x7d0bffc7e3800000

def z1246 : W := mkw 0x4842be1f0c6d801a 0x090857c3e18db003 0xede7fe3f1cffc038 0xddbcffc7e39ff807

def z1247 : W := mkw 0x1f4bb6fbfc000000 0x03e976df7f800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1248 : W := mkw 0xe02908a403fdb000 0x1c052114807fb600 0x07b801c003fff804 0x20f70038007fff00

def z1249 : W := mkw 0xe0200a4523fdfa40 0x1c040148a47fbf48 0x77f807c3e3ffffc7 0x6eff00f87c7ffff8

def z1250 : W := mkw 0x1fdff7fbfc000130 0x23fbfeff7f800026 0xf85ffffffc000038 0xff0bffffff800007

def z1251 : W := mkw 0x1fdff7fbfc212000 0x03fbfeff7f842400 0xf8dffffffc01f804 0x7f1bffffff803f00

def z1252 : W := mkw 0x4842bc1e086f8412 0x89085783c10df082 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1253 : W := mkw 0x200948a4015c9000 0x04012914802b9200 0xc6f9fffc031ff804 0x78df3fff8063ff00

def z1254 : W := mkw 0xe2b66d1092e92120 0x5c56cda2125d2424 0x8106780000e00000 0x1020cf00001c0000

def z1255 : W := mkw 0x000b24b401149000 0x0001649680229200 0xc6fffffc031ff804 0x78dfffff8063ff00

def z1256 : W := mkw 0x0842b41a0c000000 0x0108568341800000 0x8807f83c1c000000 0x1100ff0783800000

def z1257 : W := mkw 0x0840b21b0c000000 0x0108164361800000 0xa801f83f1c000000 0x15003f07e3800000

def z1258 : W := mkw 0x4c42be5f6c6fc61a 0x898857cbed8df8c3 0xfde7fe3ffcffc63a 0xdfbcffc7ff9ff8c7

def z1259 : W := mkw 0x24298aeb63da05b0 0x2485315d6c7b40b6 0x777987ffe3fe07fb 0xeeef30fffc7fc0ff

def z1260 : W := mkw 0x0c4bb6bb4c000000 0x018976d769800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1261 : W := mkw 0x1fd6f75bfc000000 0x03fadeeb7f800000 0xf847fe3ffc000000 0x5f08ffc7ff800000

def z1262 : W := mkw 0x1ffff7fbfea16a40 0x03fffeff7fd42d48 0xffffffffffe1ffc7 0x7ffffffffffc3ff8

def z1263 : W := mkw 0x13b64741b6a16b68 0x4276c8e836d42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1264 : W := mkw 0x1ffff7fbfea36f7a 0xc3fffeff7fd46def 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1265 : W := mkw 0xe0a948a403fdb000 0x1c152914807fb600 0x07a0000003fff804 0x00f40000007fff00

def z1266 : W := mkw 0x0c4992ef6916ded3 0x8189325ded22dbda 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1267 : W := mkw 0x40000804006dc20a 0x88000100800db841 0x05a0000000ffc000 0x00b40000001ff800

def z1268 : W := mkw 0x0e40924bfc024ffb 0xc1c812497f8049ff 0x38000003fc0007fb 0x870000007f8000ff

def z1269 : W := mkw 0xe0bf6db443fdb080 0x1c17edb6887fb610 0xd7fffffce3fff9c5 0x7affffff9c7fff38

def z1270 : W := mkw 0x040982eb61124ec0 0x0081305d6c2249d8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1271 : W := mkw 0x40000804004e8412 0x880001008009d082 0x0520000000fe063a 0x80a40000001fc0c7

def z1272 : W := mkw 0x0c42b65b6c000000 0x018856cb6d800000 0xf847fe3ffc000000 0x5f08ffc7ff800000

def z1273 : W := mkw 0x1fdff7fbfc0001a0 0x23fbfeff7f800034 0xf85ffffffc0001c1 0x7f0bffffff800038

def z1274 : W := mkw 0x5e8227fd2425da4b 0x8bd044ffa484bb49 0x408007fc0001f804 0x081000ff80003f00

def z1275 : W := mkw 0xe020080402eda000 0x1c040100805db400 0x05a0000000ffc000 0x00b40000001ff800

def z1276 : W := mkw 0x1bdf77f1bc000000 0x037beefe37800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1277 : W := mkw 0x0a76b75bbe802960 0x414ed6eb77d0052c 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z1278 : W := mkw 0x1dc9f0fa68000000 0x03b93e1f4d000000 0x9019f9fce0000000 0x32033f3f9c000000

def z1279 : W := mkw 0xe03d48a403fdb000 0x1c07a914807fb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z1280 : W := mkw 0x4a42bf5f2c6fee5a 0xc94857ebe58dfdcb 0xffffffffffffffff 0xffffffffffffffff

def z1281 : W := mkw 0x4842bf1f0c6fe61a 0x890857e3e18dfcc3 0xede7ffff1cfffe3e 0xddbcffffe39fffc7

def z1282 : W := mkw 0x1fdff7fbfc216a48 0x43fbfeff7f842d49 0xfeffffffff01ffc7 0x7fdfffffffe03ff8

def z1283 : W := mkw 0x4e0227fd2425fa4b 0xc9c044ffa484bf49 0x408007fc0001f804 0x081000ff80003f00

def z1284 : W := mkw 0x009d61b000000000 0x0013ac3600000000 0x8019f9fc00000000 0x30033f3f80000000

def z1285 : W := mkw 0x4842be1f0c6fde5b 0x890857c3e18dfbcb 0xede7fe3f1cfffe3e 0xddbcffc7e39fffc7

def z1286 : W := mkw 0xe020080403fdb130 0x3c040100807fb626 0x07a0000003fff83c 0x80f40000007fff07

def z1287 : W := mkw 0xbdfdf1ba4b903000 0x17bfbe3749720600 0x8219f9fc03003804 0x30433f3f80600700

def z1288 : W := mkw 0x2174d8029aca0530 0x242e9b00535940a6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1289 : W := mkw 0x0400824f6006cec1 0x80801049ec00d9d8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1290 : W := mkw 0x2149d802d95a05b0 0x24293b005b2b40b6 0xbd67f803fcfe07fb 0xd7acff007f9fc0ff

def z1291 : W := mkw 0x08409a0f0c4ec61a 0x81081341e189d8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1292 : W := mkw 0x1bdff5b2dc000000 0x037bfeb65b800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1293 : W := mkw 0x1fc9f2fbfc004b68 0x43f93e5f7f80096d 0xb801f83ffc0007fb 0x97003f07ff8000ff

def z1294 : W := mkw 0x1ffff7fbfe802000 0x03fffeff7fd00400 0xfa5fffffff003804 0x7f4bffffffe00700

def z1295 : W := mkw 0xb7bd41e0f39031a0 0x36f7a83c1e720634 0x121801c0e30039c5 0x224300381c600738

def z1296 : W := mkw 0x0840b01a08000000 0x0108160341000000 0xa847f83f1c000000 0x5508ff07e3800000

def z1297 : W := mkw 0x48423e150c6dc21a 0x090847c2a18db843 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1298 : W := mkw 0xe0bf6db403fdb120 0x1c17edb6807fb624 0xc7fffffc03ffffff 0xf8ffffff807fffff

def z1299 : W := mkw 0x1dc9f0ba48020481 0x83b93e1749004090 0x8001f83c00000000 0x10003f0780000000

def z1300 : W := mkw 0x084bb61b4c000000 0x010976c369800000 0xf85ffe3ffc000000 0x7f0bffc7ff800000

def z1301 : W := mkw 0x0949f01a48000000 0x01293e0349000000 0x8001f83c00000000 0x10003f0780000000

def z1302 : W := mkw 0x01ddf0b2d8000000 0x003bbe165b000000 0xb85ff83ffc000000 0x770bff07ff800000

def z1303 : W := mkw 0x0842b61b0c020410 0x010856c361804082 0xe847fe3f1c00063a 0xdd08ffc7e38000c7

def z1304 : W := mkw 0x1bf6f71b9ea16328 0x437edee373d42c65 0xede7fe3f1ce1c63a 0xddbcffc7e39c38c7

def z1305 : W := mkw 0x1d42b61b4c000000 0x03a856c369800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1306 : W := mkw 0x06bfe7fbf6a16b68 0x40d7fcff7ed42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1307 : W := mkw 0x00409802484a0490 0x0008130049094092 0xbd67f803fcfe07fb 0xd7acff007f9fc0ff

def z1308 : W := mkw 0x000982ef2116de40 0x8001305de422dbc8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1309 : W := mkw 0x06360749b6a16b69 0xc0c6c0e936d42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1310 : W := mkw 0x203f4da403fdb000 0x0407e9b4807fb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z1311 : W := mkw 0x1f40924bfc024ff8 0x63e812497f8049ff 0x38000003fc0007fb 0x870000007f8000ff

def z1312 : W := mkw 0x17dff5f2f8000000 0x02fbfebe5f000000 0xf85ffffffc000000 0x7f0bffffff800000

def z1313 : W := mkw 0x009f67f120000000 0x0013ecfe24000000 0xf05fffffe0000000 0x7e0bfffffc000000

def z1314 : W := mkw 0x40000804017fc69a 0x88000100802ff8d3 0x07a0000003ffc7fb 0x80f40000007ff8ff

def z1315 : W := mkw 0x2149d802495a0490 0x24293b00492b4092 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1316 : W := mkw 0x1fdff7fbfc024ff8 0x63fbfeff7f8049ff 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1317 : W := mkw 0x040902e56114dac1 0x0081205cac229b58 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1318 : W := mkw 0x4842be1f0c6f8410 0x090857c3e18df082 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1319 : W := mkw 0x217dd802dbda05b0 0x242fbb005b7b40b6 0xffffffc3ffffffff 0xfffffff87fffffff

def z1320 : W := mkw 0xa0bd61b003903000 0x1417ac3600720600 0x8219f9fc03003804 0x30433f3f80600700

def z1321 : W := mkw 0x1ec2b7fb2c216a48 0x43d856ff65842d49 0xede7ffff1ce1fe3e 0xddbcffffe39c3fc7

def z1322 : W := mkw 0x1fdff7fbfc020400 0x03fbfeff7f804080 0xfc7ffffffc1e0602 0x7f8fffffff83c0c0

def z1323 : W := mkw 0x01df75b098000000 0x003beeb613000000 0xc85ffffc1c000000 0x790bffff83800000

def z1324 : W := mkw 0x4842be1f0c6fce5a 0x890857c3e18df9cb 0xefe7fe3f1fffffff 0xddfcffc7e3ffffff

def z1325 : W := mkw 0xe0220e0507fdf208 0x1c0441c0a0ffbe41 0x6fe606031ffffe3e 0xcdfcc0c063ffffc7

def z1326 : W := mkw 0x0009824f6116cec0 0x80013049ec22d9d8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1327 : W := mkw 0x2149d8a6495e9490 0x24293b14c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z1328 : W := mkw 0x4842be1f0c6dc208 0x090857c3e18db841 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1329 : W := mkw 0x1fdff7fbfc000128 0x43fbfeff7f800025 0xf85ffffffc000038 0xff0bffffff800007

def z1330 : W := mkw 0x69609a0fdfffc7ba 0xad2c1341fbfff8f7 0x3fa00003ffffc7fb 0x87f400007ffff8ff

def z1331 : W := mkw 0x1f42b65bfc214b68 0x43e856cb7f84296d 0xfde7fe3ffce1c7fb 0xdfbcffc7ff9c38ff

def z1332 : W := mkw 0x6020080403ffeffa 0xec040100807ffdff 0x07a0000003ffffff 0x80f40000007fffff

def z1333 : W := mkw 0x05dff7fbf8000000 0x00bbfeff7f000000 0xf85ffffffc000000 0x7f0bffffff800000

def z1334 : W := mkw 0xe2bf6db497fdb128 0x5c57edb692ffb625 0xffffffffffffffff 0xffffffffffffffff

def z1335 : W := mkw 0x0c4bb6fb6c024edb 0x818976df6d8049db 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1336 : W := mkw 0xe0bf4da403fdb000 0x1c17e9b4807fb600 0x47fe07c003fff804 0x68ffc0f8007fff00

def z1337 : W := mkw 0x206998024bda05b0 0x240d3300497b40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1338 : W := mkw 0x1dfff5ba4aa12000 0x03bffeb749542400 0xc7fffffc03e1f804 0x78ffffff807c3f00

def z1339 : W := mkw 0xe0000804015e9412 0x9c000100802bd282 0x00000000001e0000 0x000000000003c000

def z1340 : W := mkw 0x62360f45b7ffeffa 0xec46c1e8b6fffdff 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z1341 : W := mkw 0x253d48e4f3dedff1 0xa4a7a91c9e7bdbfe 0x17b801c0e3ffffff 0xa2f700381c7fffff

def z1342 : W := mkw 0x00bf65b403b5b000 0x0017ecb68076b600 0xc7fffffc03fff804 0x78ffffff807fff00

def z1343 : W := mkw 0xe0bf6db403fdb128 0x5c17edb6807fb625 0xc7fffffc03fff83c 0xf8ffffff807fff07

def z1344 : W := mkw 0x40008a0f006fc61a 0x88001141e00df8c3 0x25a0000300ffc63a 0x84b40000601ff8c7

def z1345 : W := mkw 0x0440924b68024ed1 0x808812496d0049da 0x38000003fc0007fb 0x870000007f8000ff

def z1346 : W := mkw 0x4020080402edeb68 0x48040100805dbd6d 0x07a0000003ffffff 0x80f40000007fffff

def z1347 : W := mkw 0x02162751b4000000 0x0042c4ea36800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1348 : W := mkw 0xa0bf65b40394b000 0x1417ecb680729600 0xc6fffffc031ff804 0x78dfffff8063ff00

def z1349 : W := mkw 0x2020080403dec7b0 0xa4040100807bd8f6 0x07a0000003ffc7fb 0x80f40000007ff8ff

def z1350 : W := mkw 0x4842be5f2c6fc61a 0x890857cbe58df8c3 0xfdfffffffcffc63a 0xffbfffffff9ff8c7

def z1351 : W := mkw 0x1fdff7fbfd125ec1 0x83fbfeff7fa24bd8 0xfa5fffffff003fc7 0x7f4bffffffe007f8

def z1352 : W := mkw 0x4840980e084e8412 0x89081301c109d082 0x00000000001e0000 0x000000000003c000

def z1353 : W := mkw 0x0842b61b0c000000 0x010856c361800000 0xc001fe3c00000000 0x18003fc780000000

def z1354 : W := mkw 0x08df75b00c000000 0x011beeb601800000 0xc85ffffc1c000000 0x790bffff83800000

def z1355 : W := mkw 0x0036050092a16b68 0x4006c0a012542d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1356 : W := mkw 0x01c9f0b248000000 0x00393e1649000000 0x8001f83c00000000 0x10003f0780000000

def z1357 : W := mkw 0x08dff5ba08000000 0x011bfeb741000000 0xc05ffffc00000000 0x780bffff80000000

def z1358 : W := mkw 0x0842b61b0c210000 0x010856c361842000 0xede7fe3f1ce1c000 0x5dbcffc7e39c3800

def z1359 : W := mkw 0x40000804006fc61a 0x88000100800df8c3 0x00800000001fc000 0x001000000003f800

def z1360 : W := mkw 0x019f65b0d0000000 0x0033ecb61a000000 0xd05ffffce0000000 0x7a0bffff9c000000

def z1361 : W := mkw 0x40000804006f841a 0x88000100800df083 0x0100000000fe0038 0x80200000001fc007

def z1362 : W := mkw 0x20bf6db003f92000 0x0417edb6007f2400 0xc7fffffc03fff804 0x78ffffff807fff00

def z1363 : W := mkw 0x095df01ad8000000 0x012bbe035b000000 0xb85ff83ffc000000 0x770bff07ff800000

def z1364 : W := mkw 0x0002261104000000 0x000044c220800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1365 : W := mkw 0x4842b61b0c21000a 0x090856c361842001 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1366 : W := mkw 0x1dcbf4ba4c000000 0x03b97e9749800000 0x8807f83c1c000000 0x1100ff0783800000

def z1367 : W := mkw 0xe13d4804d3fdb1a0 0x3c27a9009a7fb634 0x17b80000e3fff9c5 0x22f700001c7fff38

def z1368 : W := mkw 0x0022064126a16b68 0x400440c824d42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1369 : W := mkw 0x20bf65b003900000 0x0417ecb600720000 0xc25ffffc03000000 0x784bffff80600000

def z1370 : W := mkw 0x1fdff7fbfc020481 0x83fbfeff7f804090 0xf85ffffffc000000 0x7f0bffffff800000

def z1371 : W := mkw 0x217d58009bd80130 0x242fab00137b0026 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1372 : W := mkw 0x0236050096a12128 0x4046c0a012d42425 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1373 : W := mkw 0x040082ef2006de41 0x8080105de400dbc8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1374 : W := mkw 0x1bff77f1bea16b68 0x437feefe37d42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1375 : W := mkw 0x237dd902dbda25b0 0x646fbb205b7b44b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1376 : W := mkw 0x0b5ff75bfc000000 0x016bfeeb7f800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1377 : W := mkw 0x015dd006d916dec1 0x802bba00db22dbd8 0xbefff803ff1fffc7 0x77dfff007fe3fff8

def z1378 : W := mkw 0xbffff7fbff9038c1 0x17fffeff7ff20718 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z1379 : W := mkw 0x40000804006fcedb 0x88000100800df9db 0x05a0000000ffc7fb 0x80b40000001ff8ff

def z1380 : W := mkw 0x000980a64116dec1 0x80013014c822dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1381 : W := mkw 0x4840ba1f0c4ec61a 0x89081743e189d8c3 0xad67f83f1cfe063a 0xd5acff07e39fc0c7

def z1382 : W := mkw 0xe020080403fdb000 0x1c040100807fb600 0x0100000000fe0000 0x00200000001fc000

def z1383 : W := mkw 0xe2360d0497fdb128 0x5c46c1a092ffb625 0x0fa600001ffff83c 0x81f4c00003ffff07

def z1384 : W := mkw 0x1e8227f924000000 0x03d044ff24800000 0xc047fffc00000000 0x5808ffff80000000

def z1385 : W := mkw 0x40000804004ec612 0x880001008009d8c2 0x04a00000001fc602 0x009400000003f8c0

def z1386 : W := mkw 0x1ffff7fbffb17be9 0x43fffeff7ff62f7d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1387 : W := mkw 0x4842be1f0c6fc61a 0x890857c3e18df8c3 0xfffffe3fffffc7fb 0xffffffc7fffff8ff

def z1388 : W := mkw 0x23364741b6a16b68 0x6466c8e836d42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1389 : W := mkw 0x0840b21b08000000 0x0108164361000000 0xe041fe3f00000000 0x5c083fc7e0000000

def z1390 : W := mkw 0x0842b61b0c000000 0x010856c361800000 0xed67fe3f1ce0063a 0xddacffc7e39c00c7

def z1391 : W := mkw 0x1ddff7bb4c000000 0x03bbfef769800000 0xe85fffff1c000000 0x7d0bffffe3800000

def z1392 : W := mkw 0x0842b41a08000000 0x0108568341000000 0xc047fe3c00000000 0x5808ffc780000000

def z1393 : W := mkw 0x1fdff7fbfd100000 0x03fbfeff7fa20000 0xfe7fffffff1e0000 0x7fcfffffffe3c000

def z1394 : W := mkw 0x00000804015eded1 0x80000100802bdbda 0x07a0000003ffffff 0x80f40000007fffff

def z1395 : W := mkw 0x1ffff7fbfea16a48 0x43fffeff7fd42d49 0xffffffffffe1f804 0x7ffffffffffc3f00

def z1396 : W := mkw 0xe029080403fdb000 0x1c052100807fb600 0x07f9800003fff804 0x60ff3000007fff00

def z1397 : W := mkw 0x009f67f120004a40 0x0013ecfe24000948 0xf6ffffffe301ffc7 0x7edffffffc603ff8

def z1398 : W := mkw 0x1fdff7fb6c000000 0x03fbfeff6d800000 0xc05ffffc00000000 0x780bffff80000000

def z1399 : W := mkw 0x0842b61b0c020412 0x810856c361804082 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1400 : W := mkw 0xe0220d0403fdb000 0x1c0441a0807fb600 0x47a007c003fff804 0x08f400f8007fff00

def z1401 : W := mkw 0x1fdff7fbfc024f7a 0xc3fbfeff7f8049ef 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1402 : W := mkw 0x055dd0aad8000000 0x00abba155b000000 0xb85ff83ffc000000 0x770bff07ff800000

def z1403 : W := mkw 0x40360d0402efe61a 0x8806c1a0805dfcc3 0x47fe07c003fffe3e 0xe8ffc0f8007fffc7

def z1404 : W := mkw 0xe02b2cb403fdb000 0x1c056596807fb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z1405 : W := mkw 0x0002241000210000 0x0000448200042000 0xc5e7fe3c00e1c000 0x58bcffc7801c3800

def z1406 : W := mkw 0xe9f67d109ee9213a 0x3d3ecfa213dd2427 0x890678001ce00038 0x9120cf00039c0007

def z1407 : W := mkw 0xe0bf6db403fdb000 0x1c17edb6807fb600 0xc187fffc00fff804 0x1830ffff801fff00

def z1408 : W := mkw 0x00340241b2a16b68 0x4006804836542d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1409 : W := mkw 0x1dc9f2fb68004a40 0x03b93e5f6d000948 0xf6f9ffffe301ffc7 0x7edf3ffffc603ff8

def z1410 : W := mkw 0x48000a0d046fc61a 0x89000141a08df8c3 0x05a0000000ffc63a 0x80b40000001ff8c7

def z1411 : W := mkw 0x075fd7ebfc000000 0x00ebfafd7f800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1412 : W := mkw 0x1fcbf7fb6c000000 0x03f97eff6d800000 0xe847ffff1c000000 0x5d08ffffe3800000

def z1413 : W := mkw 0x040980ae41169481 0x80813015c822d290 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1414 : W := mkw 0x22360f45b7fffff9 0xe446c1e8b6ffffff 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z1415 : W := mkw 0x054992ef6916ded1 0xa0a9325ded22dbda 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1416 : W := mkw 0xa0bd41a093903120 0x1417a83412720624 0x121801c0e30039c5 0x224300381c600738

def z1417 : W := mkw 0xe1bd49a4d3ffb5b0 0x3c37a9349a7ff6b6 0x17b801c0e3ffffff 0xa2f700381c7fffff

def z1418 : W := mkw 0x1fdff7fbfc214b68 0x43fbfeff7f84296d 0xfdfffffffce1c7fb 0xffbfffffff9c38ff

def z1419 : W := mkw 0x40020e45257fdedb 0x880041c8a4affbdb 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z1420 : W := mkw 0x5d42be1f4c6fc61a 0x8ba857c3e98df8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1421 : W := mkw 0x1fdff7fbfd105ac1 0x03fbfeff7fa20b58 0xfeffffffff01ffc7 0x7fdfffffffe03ff8

def z1422 : W := mkw 0x420227552425ea48 0x484044eaa484bd49 0x408007fc0001f804 0x081000ff80003f00

def z1423 : W := mkw 0x009f65b000000000 0x0013ecb600000000 0x8007f83c00000000 0x1000ff0780000000

def z1424 : W := mkw 0xe0bf6db403fdb000 0x1c17edb6807fb600 0xc299fffc031ff804 0x38533fff8063ff00

def z1425 : W := mkw 0x009f67b104214208 0x0013ecf620842841 0xedffffff1ce1c63a 0xfdbfffffe39c38c7

def z1426 : W := mkw 0x02360741b6804b60 0x0046c0e836d0096c 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1427 : W := mkw 0x20000804015e9491 0xa4000100802bd292 0x00000000001e0000 0x000000000003c000

def z1428 : W := mkw 0xe020080403ffb480 0x1c040100807ff690 0x07a0000003ffffc7 0x00f40000007ffff8

def z1429 : W := mkw 0x6020080403ffc61a 0x8c040100807ff8c3 0x07a0000003ffc63a 0x80f40000007ff8c7

def z1430 : W := mkw 0xeaf67d109ee9213a 0x5d5ecfa213dd2427 0x890678001ce00038 0x9120cf00039c0007

def z1431 : W := mkw 0x5fdff7fbfc21000a 0x0bfbfeff7f842001 0xf85ffffffc000000 0x7f0bffffff800000

def z1432 : W := mkw 0x1fc9f0badc000000 0x03f93e175b800000 0x8801f83c1c000000 0x11003f0783800000

def z1433 : W := mkw 0xe1609806dbffb5b0 0x3c2c1300db7ff6b6 0x3fa00003ffffffff 0x87f400007fffffff

def z1434 : W := mkw 0x1ffff7fbfe800120 0x03fffeff7fd00024 0xf95ffffffce00038 0xff2bffffff9c0007

def z1435 : W := mkw 0x0856b61b9c000000 0x010ad6c373800000 0xf85ffe3ffc000000 0x7f0bffc7ff800000

def z1436 : W := mkw 0xe0000804017fd61a 0x9c000100802ffac3 0x05a0000000ffc63a 0x80b40000001ff8c7

def z1437 : W := mkw 0x1e42b65b2c000000 0x03c856cb65800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1438 : W := mkw 0xe2bd49e4b3fdfb68 0x5c57a93c967fbf6d 0x17b801c0e3ffffff 0xa2f700381c7fffff

def z1439 : W := mkw 0xe2360f45b7fffff8 0x7c46c1e8b6ffffff 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z1440 : W := mkw 0x40000804006fcf7a 0xc8000100800df9ef 0x05a0000000ffc7fb 0x80b40000001ff8ff

def z1441 : W := mkw 0x0842b61b0c00420a 0x810856c361800841 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1442 : W := mkw 0x33fdd902dbda05b0 0x267fbb205b7b40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1443 : W := mkw 0x1dfdf0bada800120 0x03bfbe175b500024 0xbf7ff83fffe007fb 0xf7efff07fffc00ff

def z1444 : W := mkw 0xe0000804015e9481 0x9c000100802bd290 0x00000000001e0000 0x000000000003c000

def z1445 : W := mkw 0x029f67f1b4004b68 0x4053ecfe3680096d 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1446 : W := mkw 0x6020080403fd8000 0x0c040100807fb000 0x07a0000003ffc000 0x00f40000007ff800

def z1447 : W := mkw 0x044998ae495e9491 0x80893315c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z1448 : W := mkw 0x015dd802d95a0490 0x002bbb005b2b4092 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1449 : W := mkw 0x40020c04046fc61a 0x88004180808df8c3 0x0da600001cffc63a 0x81b4c000039ff8c7

def z1450 : W := mkw 0xe0362d1403fdb000 0x1c06c5a2807fb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z1451 : W := mkw 0x40022e15046fc61a 0x880045c2a08df8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1452 : W := mkw 0xe0bf6db493fdb120 0x1c17edb6927fb624 0xd7fffffce3fff9c5 0x7affffff9c7fff38

def z1453 : W := mkw 0x00bf65b092800120 0x0017ecb612500024 0xff7fffffffe007fb 0xffeffffffffc00ff

def z1454 : W := mkw 0xe0000804017d9000 0x1c000100802fb200 0x05a0000000ffc000 0x00b40000001ff800

def z1455 : W := mkw 0x1bdff7bb9c000000 0x037bfef773800000 0xe85fffff1c000000 0x7d0bffffe3800000

def z1456 : W := mkw 0x1ff677f9bea16b68 0x43feceff37d42d6d 0xc9867ffc1ce1f83c 0x9930cfff839c3f07

def z1457 : W := mkw 0x1ec237f92c000000 0x03d846ff25800000 0xc8067ffc1c000000 0x1900cfff83800000

def z1458 : W := mkw 0x4802265d2425ca4a 0x890044cba484b949 0x408007fc0001f804 0x081000ff80003f00

def z1459 : W := mkw 0x217458009bda05b0 0x242e8b00137b40b6 0xbf7e7803fffe07fb 0xf7efcf007fffc0ff

def z1460 : W := mkw 0x1ffff7fbfe804b68 0x43fffeff7fd0096d 0xff7fffffffe007fb 0xffeffffffffc00ff

def z1461 : W := mkw 0x000002452004ca40 0x00000048a4009948 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1462 : W := mkw 0x4a362751b6a16b6a 0x4946c4ea36d42d6d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1463 : W := mkw 0x42160f45b46fc61a 0x8842c1e8b68df8c3 0x7dfe07c3fcffc63a 0xefbfc0f87f9ff8c7

def z1464 : W := mkw 0x0549d2ef6916dec1 0x80a93a5ded22dbd8 0xf6f9ffffe31fffc7 0x7edf3ffffc63fff8

def z1465 : W := mkw 0x008b64b000000000 0x00116c9600000000 0xc047fe3c00000000 0x5808ffc780000000

def z1466 : W := mkw 0x1dddf0bad8000000 0x03bbbe175b000000 0x8807f83c1c000000 0x1100ff0783800000

def z1467 : W := mkw 0xe2bf6db407fdb008 0x5c57edb680ffb601 0xc7fffffc03fff804 0x78ffffff807fff00

def z1468 : W := mkw 0xe5c9f8be495e9491 0xbcb93f17c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z1469 : W := mkw 0xe09f6db4015c9000 0x1c13edb6802b9200 0xc6fffffc031ff804 0x78dfffff8063ff00

def z1470 : W := mkw 0xf7bd49e4f3fdb000 0x1ef7a93c9e7fb600 0x17b801c0e3fff804 0x22f700381c7fff00

def z1471 : W := mkw 0x1f9f67f9f4000000 0x03f3ecff3e800000 0xd05ffffce0000000 0x7a0bffff9c000000

def z1472 : W := mkw 0x40000804006fce5a 0x88000100800df9cb 0x07a0000003ffffff 0x80f40000007fffff

def z1473 : W := mkw 0x1cc2b6bb0c000000 0x039856d761800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1474 : W := mkw 0x1fdff7fbfc23461a 0x83fbfeff7f8468c3 0xfdfffffffce1c63a 0xffbfffffff9c38c7

def z1475 : W := mkw 0x1dc9f0ba49120480 0x03b93e1749224090 0x8001f83c001e0000 0x10003f078003c000

def z1476 : W := mkw 0x0842b61b0c004200 0x010856c361800840 0xece7fe3f1c01c602 0x5d9cffc7e38038c0

def z1477 : W := mkw 0x1fdff7fbfc000000 0x03fbfeff7f800000 0xc807fffc1c000000 0x1900ffff83800000

def z1478 : W := mkw 0xe020080403ffb490 0x3c040100807ff692 0x07a0000003fff804 0x00f40000007fff00

def z1479 : W := mkw 0x203dc802d3da05a0 0x0407b9005a7b40b4 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1480 : W := mkw 0x4034080492efc73a 0x88068100925df8e7 0x3ffe0003ffffc7fb 0xe7ffc0007ffff8ff

def z1481 : W := mkw 0xe0bd49a403fff61a 0x9c17a934807ffec3 0x07b801c003fffe3e 0xa0f70038007fffc7

def z1482 : W := mkw 0x40000804006fc7ba 0xa8000100800df8f7 0x05a0000000ffc7fb 0x80b40000001ff8ff

def z1483 : W := mkw 0x1ffff7fbfea36fe9 0xc3fffeff7fd46dfd 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1484 : W := mkw 0x1ffff7fbfea12968 0x43fffeff7fd4252d 0xfb5fffffffe039fd 0xff6bfffffffc073f

def z1485 : W := mkw 0x1b42b61b9c000000 0x036856c373800000 0xe847fe3f1c000000 0x5d08ffc7e3800000

def z1486 : W := mkw 0x1fdff5badc000000 0x03fbfeb75b800000 0xb85ff83ffc000000 0x770bff07ff800000

def z1487 : W := mkw 0x0cdff7fb6c000000 0x019bfeff6d800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1488 : W := mkw 0x0b7ff75bfea16b68 0x416ffeeb7fd42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1489 : W := mkw 0x057dd2ebfa804b60 0x00afba5d7f50096c 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1490 : W := mkw 0x6020080403ffdffb 0xac040100807ffbff 0x07a0000003ffffff 0x80f40000007fffff

def z1491 : W := mkw 0xfdc9f8be495e9490 0x3fb93f17c92bd292 0x8001f83c001e0000 0x10003f078003c000

def z1492 : W := mkw 0x42360f45b7fffffb 0xc846c1e8b6ffffff 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z1493 : W := mkw 0x1dc9f2bb4c000000 0x03b93e5769800000 0xa801f83f1c000000 0x15003f07e3800000

def z1494 : W := mkw 0x48423c140c6d801a 0x09084782818db003 0x8907f83c1cfe0038 0x9120ff07839fc007

def z1495 : W := mkw 0x007d9802dbda05b0 0x000fb3005b7b40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1496 : W := mkw 0xe0bf6db403fdb1a0 0x3c17edb6807fb634 0xc7fffffc03fff9c5 0x78ffffff807fff38

def z1497 : W := mkw 0x4042bc16086fc61a 0x88085782c10df8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1498 : W := mkw 0x1fc9f2fb6c000000 0x03f93e5f6d800000 0x8001f83c00000000 0x10003f0780000000

def z1499 : W := mkw 0x217dd8a2dbda05b0 0x242fbb145b7b40b6 0xff7ffffffffe07fb 0xffefffffffffc0ff

def z1500 : W := mkw 0xa4bfe7fb639038c1 0x1497fcff6c720718 0xf25fffffe30039c5 0x7e4bfffffc600738

def z1501 : W := mkw 0xe2bf4fe5b7fdfb68 0x5c57e9fcb6ffbf6d 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z1502 : W := mkw 0x40022c14006d8000 0x08004582800db000 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1503 : W := mkw 0xe020080403dc9000 0x1c040100807b9200 0x0720000003fe0000 0x00e40000007fc000

def z1504 : W := mkw 0x1fddf1bad8000000 0x03fbbe375b000000 0x8001f83c00000000 0x10003f0780000000

def z1505 : W := mkw 0x1ffff7fbfea14328 0x03fffeff7fd42865 0xffffffffffe1c7fb 0xfffffffffffc38ff

def z1506 : W := mkw 0x1dcbf4ba48000000 0x03b97e9749000000 0xc047fe3c00000000 0x5808ffc780000000

def z1507 : W := mkw 0x1dddf0ba48000000 0x03bbbe1749000000 0x805ff83c00000000 0x700bff0780000000

def z1508 : W := mkw 0x5e42be5f2c6fc61a 0x8bc857cbe58df8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1509 : W := mkw 0x1fdff7fbfc216a48 0x43fbfeff7f842d49 0xfdfffffffce1fe3e 0xffbfffffff9c3fc7

def z1510 : W := mkw 0x1fdff7fbfc000840 0x03fbfeff7f800108 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z1511 : W := mkw 0x1fdff7fbfc024ec1 0x83fbfeff7f8049d8 0xfeffffffff01ffc7 0x7fdfffffffe03ff8

def z1512 : W := mkw 0x000b24b000000000 0x0001649600000000 0xc05ffffc00000000 0x780bffff80000000

def z1513 : W := mkw 0xbffff7fbff9031a0 0x37fffeff7ff20634 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z1514 : W := mkw 0x6020080403ff85b0 0x2c040100807ff0b6 0x07a0000003ffc7fb 0x80f40000007ff8ff

def z1515 : W := mkw 0x42360d0496efe73a 0xc846c1a092ddfce7 0x0da600001cffc63a 0x81b4c000039ff8c7

def z1516 : W := mkw 0x055dd2ebf8024ff1 0xa0abba5d7f0049fe 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1517 : W := mkw 0xa0bf65b003b13000 0x1417ecb600762600 0xc7fffffc03e1f804 0x78ffffff807c3f00

def z1518 : W := mkw 0x077fd7ebfea16b68 0x40effafd7fd42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1519 : W := mkw 0x48423e1d0c6dc21a 0x890847c3a18db843 0xcde7fe3c1cffc038 0xd9bcffc7839ff807

def z1520 : W := mkw 0x0842b61b0c024600 0x810856c3618048c0 0xe847fe3f1c000602 0x5d08ffc7e38000c0

def z1521 : W := mkw 0x1dc9f0ba48000000 0x03b93e1749000000 0xa847f83f1c000000 0x5508ff07e3800000

def z1522 : W := mkw 0x1fdf77f9fc000000 0x03fbeeff3f800000 0xd81e7ffcfc000000 0x3b03cfff9f800000

def z1523 : W := mkw 0x297dd80adbda05b2 0xa52fbb015b7b40b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1524 : W := mkw 0xe08b6cb4017d9000 0x1c116d96802fb200 0xc7fffffc03fff804 0x78ffffff807fff00

def z1525 : W := mkw 0x060982ef6516dec9 0xc0c1305deca2dbd9 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1526 : W := mkw 0x0096651000000000 0x0012cca200000000 0xc047fe3c00000000 0x5808ffc780000000

def z1527 : W := mkw 0x4020080402efe73a 0xc8040100805dfce7 0x05a0000000ffc63a 0x80b40000001ff8c7

def z1528 : W := mkw 0x0adff7fbbc000000 0x015bfeff77800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1529 : W := mkw 0x1ffff7fbfea16b68 0x43fffeff7fd42d6d 0xf95ffffffce007fb 0xff2bffffff9c00ff

def z1530 : W := mkw 0x009665b000000000 0x0012ccb600000000 0xc0067ffc00000000 0x1800cfff80000000

def z1531 : W := mkw 0xe020080403fdb000 0x1c040100807fb600 0x47f807c003fff804 0x68ff00f8007fff00

def z1532 : W := mkw 0x60000804017fc69a 0xac000100802ff8d3 0x05a0000000ffc63a 0x80b40000001ff8c7

def z1533 : W := mkw 0xe0000804015edec1 0x9c000100802bdbd8 0x06a00000031fffc7 0x00d400000063fff8

def z1534 : W := mkw 0xf3bf6db493fdb000 0x1e77edb6927fb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z1535 : W := mkw 0x009f65b001101000 0x0013ecb600220200 0xc25ffffc03003804 0x784bffff80600700

def z1536 : W := mkw 0x1fdff7fbfd120480 0x03fbfeff7fa24090 0xf85ffffffc1e0000 0x7f0bffffff83c000

def z1537 : W := mkw 0x1fd6f7fbbc000000 0x03fadeff77800000 0xe847ffff1c000000 0x5d08ffffe3800000

def z1538 : W := mkw 0x440908e4617fdedb 0x8881211c8c2ffbdb 0x17b801c0e3ffffff 0xa2f700381c7fffff

def z1539 : W := mkw 0x809f65b000003000 0x1013ecb600000600 0xc05ffffc00003804 0x780bffff80000700

def z1540 : W := mkw 0x015ff412d8000000 0x002bfe825b000000 0xf85ffe3ffc000000 0x7f0bffc7ff800000

def z1541 : W := mkw 0x4042be170c6fc618 0x080857c2e18df8c3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1542 : W := mkw 0xe2200a45b7fdfb68 0x5c440148b6ffbf6d 0x3fa00003ffffffff 0x87f400007fffffff

def z1543 : W := mkw 0xa1fdd8a2dbda15b0 0x343fbb145b7b42b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1544 : W := mkw 0xe034090403fdb000 0x1c068120807fb600 0x07b801c003fff804 0x20f70038007fff00

def z1545 : W := mkw 0x1ffff7fbfea16b68 0x43fffeff7fd42d6d 0xfadfffffff01f9c5 0x7f5bffffffe03f38

def z1546 : W := mkw 0x00bf65b002a12000 0x0017ecb600542400 0xc15ffffc00e00000 0x782bffff801c0000

def z1547 : W := mkw 0x3ffff7fbff9205a0 0x27fffeff7ff240b4 0xfe7fffffff1e07c3 0x7fcfffffffe3c0f8

def z1548 : W := mkw 0x4002ae1f046fc608 0x880055c3e08df8c1 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1549 : W := mkw 0xc0b62db402edb000 0x1816c5b6805db600 0xc7fffffc03fff804 0x78ffffff807fff00

def z1550 : W := mkw 0x4020080402efe61a 0x88040100805dfcc3 0x07a0000003fffe3e 0x80f40000007fffc7

def z1551 : W := mkw 0xe0b4490403fdb000 0x1c168920807fb600 0x07a0000003fff804 0x00f40000007fff00

def z1552 : W := mkw 0x1fddf2fbfc000000 0x03fbbe5f7f800000 0xb85ff83ffc000000 0x770bff07ff800000

def z1553 : W := mkw 0x40020e05046dc208 0x080041c0a08db841 0x6de606031cffc63a 0xcdbcc0c0639ff8c7

def z1554 : W := mkw 0x217dd802dbda05b0 0x242fbb005b7b40b6 0xb907f803fcfe07fb 0x9720ff007f9fc0ff

def z1555 : W := mkw 0x1ddff5ba48000000 0x03bbfeb749000000 0x8007f83c00000000 0x1000ff0780000000

def z1556 : W := mkw 0x6b767d109ee9213a 0x6d6ecfa213dd2427 0x890678001ce00038 0x9120cf00039c0007

def z1557 : W := mkw 0x009d60b000000000 0x0013ac1600000000 0x805ff83c00000000 0x700bff0780000000

def z1558 : W := mkw 0x1ffff7fbfe8205b0 0x23fffeff7fd040b6 0xff7fffffffe007fb 0xffeffffffffc00ff

def z1559 : W := mkw 0x0a42b65bbc000000 0x014856cb77800000 0xf847fe3ffc000000 0x5f08ffc7ff800000

def z1560 : W := mkw 0x0002a61b00000000 0x000054c360000000 0xe047fe3f00000000 0x5c08ffc7e0000000

def z1561 : W := mkw 0x08dff7bb0c02461a 0x811bfef7618048c3 0xe85fffff1c00063a 0xfd0bffffe38000c7

def z1562 : W := mkw 0x1fdff7fbfc004a40 0x03fbfeff7f800948 0xf85ffffffc0007c3 0x7f0bffffff8000f8

def z1563 : W := mkw 0x17ddd3ebf8000000 0x02fbba7d7f000000 0xf85ffffffc000000 0x7f0bffffff800000

def z1564 : W := mkw 0xe020080403de95b0 0x3c040100807bd2b6 0x0720000003fe07fb 0x80e40000007fc0ff

def z1565 : W := mkw 0x60000804015e8492 0xac000100802bd092 0x00000000001e0000 0x000000000003c000

def z1566 : W := mkw 0x60360e0597ffc7ba 0xac06c1c0b2fff8f7 0x7ffe0603ffffc7fb 0xefffc0c07ffff8ff

def z1567 : W := mkw 0x9fdff7fbfc003000 0x13fbfeff7f800600 0xf85ffffffc003804 0x7f0bffffff800700

def z1568 : W := mkw 0x20340a45b3dedff1 0xa4068148b67bdbfe 0x7ffe07c3ffffffff 0xefffc0f87fffffff

def z1569 : W := mkw 0x4c42be1f4c6fc69b 0x898857c3e98df8d3 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1570 : W := mkw 0xe0360f4523fffec1 0x9c06c1e8a47fffd8 0x77fe07c3e3ffffc7 0x6effc0f87c7ffff8

def z1571 : W := mkw 0x1d4992ef6916dec1 0x83a9325ded22dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1572 : W := mkw 0x08c9f0ba08000000 0x01193e1741000000 0x8001f83c00000000 0x10003f0780000000

def z1573 : W := mkw 0x4840980e086fc61a 0x89081301c10df8c3 0x05a0000000ffc63a 0x80b40000001ff8c7

def z1574 : W := mkw 0x20bf6db403dc9000 0x0417edb6807b9200 0xc7fffffc03fff804 0x78ffffff807fff00

def z1575 : W := mkw 0x1bd6f75bbc000000 0x037adeeb77800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1576 : W := mkw 0x3fdff7fbfd100080 0x27fbfeff7fa20010 0xf85ffffffc000000 0x7f0bffffff800000

def z1577 : W := mkw 0x084bb6bb0c000000 0x010976d761800000 0xe85fffff1c000000 0x7d0bffffe3800000

def z1578 : W := mkw 0x1dc9f0fa691018c1 0x03b93e1f4d220318 0x9219f9fce30039c5 0x32433f3f9c600738

def z1579 : W := mkw 0x02bf65f0b2802960 0x4057ecbe1650052c 0xd25ffffce30039c5 0x7a4bffff9c600738

def z1580 : W := mkw 0x1fdff7fbfc004b68 0x43fbfeff7f80096d 0xfeffffffff01ffff 0xffdfffffffe03fff

def z1581 : W := mkw 0x1ffff7fbfe806b68 0x43fffeff7fd00d6d 0xfa5fffffff003fff 0xff4bffffffe007ff

def z1582 : W := mkw 0x4842bc1e0c6fc61a 0x89085783c18df8c3 0x8da7f83c1cffc63a 0x91b4ff07839ff8c7

def z1583 : W := mkw 0xe0bf6db493fdb120 0x1c17edb6927fb624 0xcffffffc1ffff83c 0xf9ffffff83ffff07

def z1584 : W := mkw 0x1dcbf6bb4c000000 0x03b97ed769800000 0xc001fe3c00000000 0x18003fc780000000

def z1585 : W := mkw 0x1fc2b7fbfc000000 0x03f856ff7f800000 0xf847fffffc000000 0x5f08ffffff800000

def z1586 : W := mkw 0x009f67b104000000 0x0013ecf620800000 0xe85fffff1c000000 0x7d0bffffe3800000

def z1587 : W := mkw 0x1f40924bfc024ff1 0xa3e812497f8049fe 0x38000003fc0007fb 0x870000007f8000ff

def z1588 : W := mkw 0x0e5fb7fbfc000000 0x01cbf6ff7f800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1589 : W := mkw 0x1ffff7fbfea16208 0x03fffeff7fd42c41 0xffffffffffe1fe3e 0xfffffffffffc3fc7

def z1590 : W := mkw 0x4840ba1f084ec612 0x89081743e109d8c2 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1591 : W := mkw 0x1fdff7fbfc024ff1 0xa3fbfeff7f8049fe 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1592 : W := mkw 0x0840b21b0c02461a 0x81081643618048c3 0xa801f83f1c00063a 0x95003f07e38000c7

def z1593 : W := mkw 0x040980ee61169cc1 0x8081301dcc22d398 0x56f987fce31ff9c5 0x6adf30ff9c63ff38

def z1594 : W := mkw 0x403f2db403fdb000 0x0807e5b6807fb600 0xc7fffffc03fff804 0x78ffffff807fff00

def z1595 : W := mkw 0x0034000092800120 0x0006800012500024 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1596 : W := mkw 0xe020080403fdfa40 0x1c040100807fbf48 0x07a0000003ffffc7 0x00f40000007ffff8

def z1597 : W := mkw 0x40000804004ec61a 0x880001008009d8c3 0x00000000001e063a 0x800000000003c0c7

def z1598 : W := mkw 0x02bf65b096a12128 0x4057ecb612d42425 0xc95ffffc1ce00038 0xf92bffff839c0007

def z1599 : W := mkw 0x1fdff7fbfc0247ba 0xa3fbfeff7f8048f7 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1600 : W := mkw 0x02340241b6804b68 0x4046804836d0096d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1601 : W := mkw 0x40000a05046fc61a 0x88000140a08df8c3 0x2da000031cffc63a 0x85b40000639ff8c7

def z1602 : W := mkw 0x00360641b6a14b68 0x0006c0c836d4296d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1603 : W := mkw 0xe0bd68b403dc9000 0x1c17ad16807b9200 0xc7fffffc03fff804 0x78ffffff807fff00

def z1604 : W := mkw 0xe0bd69b403dcb000 0x1c17ad36807b9600 0xc6f9fffc031ff804 0x78df3fff8063ff00

def z1605 : W := mkw 0xe020080403fffedb 0x9c040100807fffdb 0x07a0000003ffffff 0x80f40000007fffff

def z1606 : W := mkw 0x40000804017fdec1 0x88000100802ffbd8 0x07a0000003ffffc7 0x00f40000007ffff8

def z1607 : W := mkw 0x19c0f01a08000000 0x03381e0341000000 0x8001f83c00000000 0x10003f0780000000

def z1608 : W := mkw 0x1bdf75b09c000000 0x037beeb613800000 0x8807f83c1c000000 0x1100ff0783800000

def z1609 : W := mkw 0xe8609a0f0ffff61a 0x9d0c1341e1fffec3 0x2fa000031ffffe3e 0x85f4000063ffffc7

def z1610 : W := mkw 0x1dc9f2bb48000000 0x03b93e5769000000 0xe041fe3f00000000 0x5c083fc7e0000000

def z1611 : W := mkw 0x1c9f65b800000000 0x0393ecb700000000 0xc05ffffc00000000 0x780bffff80000000

def z1612 : W := mkw 0x207dd8024bda0490 0x040fbb00497b4092 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1613 : W := mkw 0x1fdff7fbfd121cc1 0x03fbfeff7fa24398 0xfe7fffffff1e3fc7 0x7fcfffffffe3c7f8

def z1614 : W := mkw 0x040902ed2114da41 0x8081205da4229b48 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1615 : W := mkw 0xe020080403dcb000 0x1c040100807b9600 0x02000000031e3804 0x004000000063c700

def z1616 : W := mkw 0x40098806417fc69a 0x88013100c82ff8d3 0x37f98003e3ffc7fb 0xe6ff30007c7ff8ff

def z1617 : W := mkw 0x40022c14006d8000 0x08004582800db000 0xc7fffffc03fff804 0x78ffffff807fff00

def z1618 : W := mkw 0x009f65b000210000 0x0013ecb600042000 0xc5fffffc00e1c000 0x78bfffff801c3800

def z1619 : W := mkw 0x00409802984a0530 0x00081300530940a6 0xbd67f803fcfe07fb 0xd7acff007f9fc0ff

def z1620 : W := mkw 0x1f56b75bfc000000 0x03ead6eb7f800000 0xf85ffffffc000000 0x7f0bffffff800000

def z1621 : W := mkw 0x4842be1b0c6b041a 0x090857c3618d6083 0xed67fe3f1cfe063a 0xddacffc7e39fc0c7

def z1622 : W := mkw 0x40020e05046fc61a 0x880041c0a08df8c3 0x45a0060000ffc63a 0x88b400c0001ff8c7

def z1623 : W := mkw 0xe020080403fdb8c1 0x1c040100807fb718 0x07a0000003fff9c5 0x00f40000007fff38

def z1624 : W := mkw 0x1dc070b808000000 0x03b80e1701000000 0x8000783c00000000 0x10000f0780000000

def z1625 : W := mkw 0xe08b6db4017db000 0x1c116db6802fb600 0xc5e7fffc00fff804 0x58bcffff801fff00

def z1626 : W := mkw 0x0afff7fbbea16b68 0x415ffeff77d42d6d 0xffffffffffe1ffff 0xfffffffffffc3fff

def z1627 : W := mkw 0x4c42be5f6c6fcedb 0x898857cbed8df9db 0xffffffffffffffff 0xffffffffffffffff

def z1628 : W := mkw 0xa1fff5b2db9031a0 0x343ffeb65b720634 0xfa5fffffff0039c5 0x7f4bffffffe00738

def z1629 : W := mkw 0x02360540b2a12960 0x4046c0a81654252c 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1630 : W := mkw 0x1dddf1ba48000000 0x03bbbe3749000000 0x8019f9fc00000000 0x30033f3f80000000

def z1631 : W := mkw 0x4842bc160c6f841a 0x09085782c18df083 0xede7fe3f1cffc63a 0xddbcffc7e39ff8c7

def z1632 : W := mkw 0x049f65f060000000 0x0093ecbe0c000000 0xd05ffffce0000000 0x7a0bffff9c000000

def z1633 : W := mkw 0x2020080403fffff9 0xe4040100807fffff 0x07a0000003ffffff 0x80f40000007fffff

def z1634 : W := mkw 0x40000804006dc21a 0x88000100800db843 0x0180000000e1c038 0x80300000001c3807

def z1635 : W := mkw 0xe020080403fdb01a 0x1c040100807fb603 0x07a0000003fff83c 0x80f40000007fff07

def z1636 : W := mkw 0xc68227fd2425fa49 0xd8d044ffa484bf49 0x408007fc0001f804 0x081000ff80003f00

def z1637 : W := mkw 0x1ffff7fbffb36fe8 0x43fffeff7ff66dfd 0xffffffffffffffff 0xffffffffffffffff

def z1638 : W := mkw 0x1fc277f92c000000 0x03f84eff25800000 0xc0007ffc00000000 0x18000fff80000000

def z1639 : W := mkw 0x1dc9f0bad80205b0 0x23b93e175b0040b6 0xb801f83ffc0007fb 0x97003f07ff8000ff

def z1640 : W := mkw 0xe08b6db4017db000 0x1c116db6802fb600 0xc6f9fffc031ff804 0x78df3fff8063ff00

def z1641 : W := mkw 0x1dc9f2fb68024ec1 0x83b93e5f6d0049d8 0xb001f83fe00007c3 0x16003f07fc0000f8

def z1642 : W := mkw 0x4a02265d2425ca4a 0xc94044cba484b949 0x4080063c0001c000 0x081000c780003800

def z1643 : W := mkw 0x0d40924bfc024ffb 0xa1a812497f8049ff 0x38000003fc0007fb 0x870000007f8000ff

def z1644 : W := mkw 0x0a42b75b2c216a48 0x414856eb65842d49 0xe8c7ffff1c01f804 0x5d18ffffe3803f00

def z1645 : W := mkw 0x21609802dbda05b0 0x242c13005b7b40b6 0xbf67f803fffe07fb 0xd7ecff007fffc0ff

def z1646 : W := mkw 0x257dd8a2dbda15b1 0x24afbb145b7b42b6 0xbf7ff803fffe07fb 0xf7efff007fffc0ff

def z1647 : W := mkw 0x1ddff6bbdc000000 0x03bbfed77b800000 0xf85ffe3ffc000000 0x7f0bffc7ff800000

def z1648 : W := mkw 0x40409806086fc61a 0x88081300c10df8c3 0x2da000031cffc63a 0x85b40000639ff8c7

def z1649 : W := mkw 0x1e0982ef6516dec1 0x83c1305deca2dbd8 0x76f987ffe31fffc7 0x6edf30fffc63fff8

def z1650 : W := mkw 0xbffff7fbffb13000 0x17fffeff7ff62600 0xffffffffffe1f804 0x7ffffffffffc3f00

def z1651 : W := mkw 0x1fdff7fbfc024fe9 0xc3fbfeff7f8049fd 0xf85ffffffc0007fb 0xff0bffffff8000ff

def z1652 : W := mkw 0x0540924bf8024ec1 0x80a812497f0049d8 0x38000003fc0007c3 0x070000007f8000f8

def z1653 : W := mkw 0x1fdff7fbfc216b68 0x43fbfeff7f842d6d 0xf8dffffffc01ffff 0xff1bffffff803fff

def z1654 : W := mkw 0xe020080403fffff8 0x7c040100807fffff 0x07a0000003ffffff 0x80f40000007fffff

def z1655 : W := mkw 0x0842b61b0c020400 0x010856c361804080 0xec67fe3f1c1e0602 0x5d8cffc7e383c0c0

def z1656 : W := mkw 0x02020641b4214b68 0x404040c83684296d 0x7ffe07c3ffe1ffff 0xefffc0f87ffc3fff

def z1657 : W := mkw 0x1dcbf6bb4c214208 0x03b97ed769842841 0xede7fe3f1ce1c63a 0xddbcffc7e39c38c7

def z1658 : W := mkw 0x1e9667f924000000 0x03d2ccff24800000 0xc0067ffc00000000 0x1800cfff80000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z7,z1,z2,z4,z5,z6]),(0,[z1,z2,z8,z9,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z10,z11])],[(0,[z1,z2,z3,z4,z5,z12,z6]),(1,[z1,z2,z4,z5,z13,z6])],[(0,[z14,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z15,z5,z6])],[(0,[z1,z2,z16,z4,z5,z17,z6]),(0,[z1,z2,z3,z18,z4,z19,z6]),(0,[z0,z1,z2,z3,z20,z5,z6])],[(0,[z21,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z22]),(1,[z1,z2,z3,z18,z23,z6])],[],[(0,[z24,z1,z2,z3,z4,z5,z25]),(0,[z26,z1,z2,z16,z4,z5,z6]),(0,[z1,z27,z2,z3,z18,z4,z6])],[(0,[z28,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z30,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z31,z6])],[(0,[z1,z2,z32,z16,z4,z5,z6]),(0,[z1,z2,z16,z33,z4,z5,z6]),(0,[z34,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z3,z35,z4,z5,z6]),(0,[z36,z1,z2,z37,z4,z5,z6]),(0,[z38,z1,z2,z4,z5,z17,z6])],[(0,[z1,z2,z39,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z5,z41]),(0,[z1,z2,z3,z4,z5,z42,z6])],[(0,[z1,z3,z4,z5,z43,z44,z6]),(0,[z0,z1,z2,z3,z45,z5,z6])],[(0,[z1,z2,z46,z4,z5,z17,z6]),(0,[z1,z2,z47,z48,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z49,z6]),(0,[z1,z2,z3,z4,z5,z49,z6]),(0,[z1,z2,z3,z50,z4,z5,z11])],[(0,[z14,z1,z2,z3,z5,z41,z6]),(0,[z51,z1,z2,z3,z4,z5,z6])],[(0,[z52,z1,z2,z3,z4,z5,z6]),(0,[z53,z1,z2,z54,z4,z5,z6]),(0,[z55,z1,z2,z3,z4,z40,z6]),(0,[z1,z56,z2,z3,z4,z5,z57]),(0,[z1,z2,z58,z3,z4,z5,z6]),(0,[z59,z1,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z10])],[(0,[z60,z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z8,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z61,z5,z6])],[(0,[z62,z1,z2,z3,z4,z5,z6]),(0,[z63,z1,z2,z3,z4,z5,z6]),(0,[z64,z1,z2,z65,z3,z4,z6]),(0,[z62,z7,z1,z2,z4,z5,z6])]],
   [[(1,[z66,z46,z3,z4,z5,z6]),(0,[z1,z2,z67,z3,z4,z5,z6]),(0,[z68,z2,z3,z4,z19,z5,z6]),(0,[z1,z56,z2,z69,z4,z5,z6]),(0,[z1,z2,z18,z4,z70,z5,z6])],[],[(1,[z1,z2,z4,z5,z17,z6])],[(0,[z53,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z71]),(0,[z1,z2,z72,z3,z4,z5,z6])],[(0,[z1,z2,z32,z4,z70,z5,z6]),(0,[z1,z2,z4,z5,z73,z17,z6]),(0,[z1,z74,z2,z3,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z44,z6]),(0,[z75,z1,z3,z45,z4,z5,z6]),(1,[z1,z2,z4,z76,z5,z6])],[(0,[z1,z2,z3,z4,z5,z77,z6]),(0,[z1,z2,z78,z4,z70,z5,z6])],[(0,[z53,z1,z2,z3,z79,z5,z6]),(1,[z1,z2,z4,z5,z6,z80])],[(0,[z1,z2,z47,z4,z81,z5,z6]),(0,[z82,z1,z2,z3,z4,z5,z6])],[(1,[z34,z2,z47,z4,z5,z6]),(0,[z1,z56,z2,z8,z4,z5,z6])],[(0,[z1,z2,z3,z4,z83,z5,z6]),(0,[z1,z2,z8,z4,z70,z5,z6])],[(0,[z1,z2,z3,z4,z23,z5,z6])],[(1,[z1,z2,z84,z4,z5,z6])],[(0,[z85,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z47,z86,z4,z5,z6]),(0,[z87,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z88,z6,z29]),(0,[z1,z89,z2,z3,z4,z5,z6])],[(0,[z66,z55,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z90,z6]),(0,[z55,z1,z2,z3,z4,z5,z6]),(0,[z55,z7,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z45,z4,z5,z6]),(0,[z7,z1,z2,z45,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z91])]],
   [[(0,[z1,z2,z3,z4,z19,z5,z6]),(0,[z68,z1,z2,z3,z4,z19,z6]),(0,[z7,z1,z2,z4,z19,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z92]),(0,[z1,z93,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z94,z5,z6])],[(1,[z1,z2,z3,z4,z5,z95]),(0,[z1,z2,z47,z50,z4,z5,z6]),(0,[z7,z1,z96,z2,z4,z5,z6]),(0,[z0,z1,z97,z3,z4,z5,z6]),(0,[z1,z2,z3,z98,z4,z5,z6])],[(0,[z1,z2,z8,z4,z99,z5,z6]),(0,[z1,z2,z3,z4,z5,z100,z6])],[(1,[z1,z96,z101,z4,z5,z6])],[(0,[z1,z2,z4,z99,z70,z5,z6]),(1,[z28,z2,z3,z4,z5,z57]),(0,[z1,z56,z2,z3,z50,z4,z5]),(0,[z1,z2,z3,z4,z40,z5,z102])],[(0,[z103,z1,z2,z3,z4,z5,z6]),(0,[z24,z104,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z105,z5,z6])],[(0,[z106,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z107,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z17,z6,z108])],[(0,[z1,z2,z109,z3,z4,z5,z6]),(0,[z110,z1,z2,z4,z81,z5,z6])],[(0,[z1,z2,z3,z4,z111,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z108]),(0,[z1,z2,z112,z3,z4,z5,z6])],[(0,[z113,z1,z3,z4,z5,z44,z6]),(0,[z114,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z70,z115,z5,z6])],[(0,[z1,z2,z3,z4,z116,z5,z6]),(0,[z75,z1,z2,z32,z3,z4,z5])],[(0,[z1,z2,z3,z117,z4,z5,z6]),(1,[z1,z2,z4,z118,z5,z6])],[(1,[z24,z104,z3,z4,z5,z6]),(0,[z119,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z120,z5,z6]),(0,[z1,z121,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z40,z115,z6])],[(0,[z1,z2,z3,z4,z5,z122,z6])],[(1,[z1,z2,z123,z4,z5,z6]),(1,[z1,z2,z124,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z125]),(0,[z126,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z76,z40,z5,z6])]],
   [[(0,[z1,z127,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z128,z6]),(0,[z1,z2,z3,z4,z5,z129,z6]),(0,[z1,z2,z3,z130,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z131])],[(0,[z1,z2,z3,z4,z5,z132,z6]),(0,[z1,z2,z3,z4,z5,z6,z133])],[(0,[z134,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z135]),(0,[z1,z2,z3,z4,z136,z5,z6]),(0,[z137,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z16,z4,z5,z138,z6]),(0,[z1,z2,z3,z4,z5,z6,z139]),(0,[z64,z53,z1,z2,z3,z5,z6])],[(0,[z1,z2,z8,z4,z23,z5,z6])],[(0,[z1,z2,z140,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z141,z5,z6]),(0,[z142,z1,z2,z4,z70,z5,z6])],[(0,[z143,z1,z2,z144,z4,z5,z6])],[(0,[z1,z2,z3,z16,z4,z5,z6]),(0,[z7,z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z3,z145,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z146])],[(1,[z1,z2,z4,z5,z147,z6]),(0,[z1,z2,z37,z4,z5,z17,z6]),(0,[z1,z56,z2,z4,z5,z17,z6]),(1,[z1,z2,z4,z5,z148,z6])],[(0,[z0,z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z16,z4,z5,z41,z6]),(0,[z149,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z150,z6]),(0,[z151,z1,z2,z3,z4,z5,z6])],[(0,[z152,z1,z3,z4,z5,z138,z6]),(0,[z153,z1,z2,z3,z4,z5,z6])],[(0,[z1,z27,z2,z3,z4,z138,z6]),(0,[z1,z2,z154,z3,z4,z5,z6])],[(0,[z155,z1,z2,z3,z4,z5,z6]),(0,[z1,z32,z156,z3,z4,z5,z6])],[(0,[z157,z1,z2,z3,z5,z138,z6])]],
   [[(0,[z1,z2,z4,z5,z138,z17,z6])],[(0,[z1,z2,z3,z4,z158,z5,z6])],[(0,[z159,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z47,z78,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z160,z6]),(0,[z1,z2,z3,z161,z4,z5,z6]),(0,[z1,z2,z3,z4,z162,z5,z6])],[(0,[z1,z2,z163,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z164,z5,z6]),(0,[z152,z1,z2,z3,z4,z115,z6])],[(1,[z1,z2,z165,z3,z4,z5]),(1,[z1,z2,z166,z4,z5,z6]),(0,[z1,z2,z3,z4,z70,z5,z6]),(0,[z1,z2,z167,z3,z4,z5,z6]),(0,[z7,z1,z2,z4,z70,z5,z6])],[(0,[z1,z2,z16,z4,z5,z6,z168]),(0,[z1,z2,z47,z4,z5,z169,z6]),(0,[z1,z2,z170,z3,z4,z5,z6]),(0,[z1,z2,z171,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z172,z6]),(0,[z1,z2,z173,z3,z4,z5,z6])],[(0,[z0,z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z5,z174,z6]),(0,[z1,z2,z32,z3,z4,z5,z41])],[(0,[z52,z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z50,z4,z70,z5,z6]),(0,[z38,z1,z2,z175,z4,z5,z6])],[(0,[z14,z2,z3,z4,z99,z5,z6]),(0,[z7,z53,z1,z2,z4,z5,z6]),(0,[z1,z2,z124,z3,z4,z5,z6]),(0,[z176,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z177,z17,z6])],[(0,[z62,z1,z2,z16,z4,z5,z6]),(0,[z75,z1,z2,z47,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z43,z6]),(0,[z1,z2,z3,z4,z5,z178,z6])],[(0,[z1,z2,z3,z179,z4,z5,z6]),(0,[z1,z2,z16,z4,z5,z180,z6]),(0,[z1,z2,z65,z3,z18,z4,z6])],[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z7,z38,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z181,z5,z6]),(0,[z1,z2,z182,z3,z4,z5,z6]),(0,[z1,z2,z183,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z99,z5,z6]),(0,[z7,z1,z2,z4,z99,z5,z6]),(0,[z28,z1,z2,z184,z4,z5,z6]),(0,[z1,z2,z185,z4,z5,z6,z168])],[(0,[z53,z1,z2,z16,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z186]),(0,[z1,z187,z2,z3,z4,z5,z6]),(1,[z64,z1,z2,z3,z180,z6]),(0,[z188,z1,z2,z3,z4,z5,z6])],[(0,[z1,z189,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z190])],[(0,[z1,z2,z3,z4,z5,z6,z191])]],
   [[(0,[z192,z1,z2,z3,z4,z5,z6]),(0,[z1,z193,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z194])],[(1,[z1,z2,z175,z4,z5,z6])],[(0,[z1,z2,z47,z4,z195,z5,z6]),(0,[z196,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z156,z3,z4,z5,z6])],[(0,[z52,z1,z2,z4,z70,z5,z6]),(0,[z143,z2,z3,z79,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z197]),(0,[z75,z0,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z198,z5,z6])],[(0,[z1,z2,z3,z4,z199,z5,z6]),(0,[z143,z1,z2,z32,z3,z4,z5]),(0,[z200,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z50,z5,z6,z11])],[(0,[z1,z2,z3,z4,z5,z201,z6]),(0,[z62,z1,z2,z4,z70,z5,z6])],[(0,[z1,z2,z202,z3,z4,z5,z6])],[(1,[z14,z2,z3,z99,z5,z6]),(0,[z1,z97,z2,z8,z4,z5,z6]),(0,[z1,z2,z203,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z17,z6,z125])],[(0,[z1,z2,z204,z47,z4,z5,z6]),(0,[z1,z2,z47,z33,z4,z5,z6]),(0,[z7,z1,z56,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z205,z5,z6]),(0,[z55,z1,z2,z16,z4,z5,z6]),(0,[z53,z1,z2,z4,z70,z5,z6]),(0,[z68,z1,z2,z4,z5,z17,z6]),(0,[z1,z96,z2,z4,z5,z17,z6]),(0,[z7,z1,z2,z4,z5,z6,z125]),(0,[z1,z2,z3,z4,z5,z6,z125])],[(0,[z1,z2,z3,z206,z4,z5,z6])],[],[(0,[z66,z2,z46,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z207,z6]),(0,[z1,z2,z3,z4,z5,z208,z6])],[(1,[z1,z2,z209,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z210,z6]),(0,[z211,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z11,z29]),(0,[z1,z96,z2,z33,z4,z5,z6]),(0,[z1,z212,z2,z3,z4,z5,z6]),(0,[z1,z2,z45,z4,z5,z17,z6]),(0,[z7,z1,z2,z4,z23,z5,z6])],[(0,[z1,z27,z2,z47,z4,z5,z6]),(0,[z143,z1,z2,z3,z4,z40,z5]),(0,[z1,z2,z3,z4,z5,z213,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z214]),(0,[z1,z2,z107,z16,z4,z5,z6]),(0,[z1,z2,z47,z79,z4,z5,z6]),(0,[z75,z1,z27,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z13,z6,z168]),(0,[z1,z2,z4,z5,z148,z6,z11])],[(0,[z215,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z216,z5,z6]),(0,[z1,z2,z8,z4,z115,z5,z6]),(0,[z1,z2,z32,z3,z4,z5,z102])],[(0,[z28,z1,z2,z32,z3,z4,z5]),(0,[z110,z1,z2,z4,z5,z17,z6]),(0,[z1,z2,z33,z4,z81,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z146])],[(0,[z1,z2,z16,z4,z5,z217,z6]),(0,[z1,z218,z2,z3,z4,z5,z6]),(1,[z1,z2,z48,z33,z5,z6]),(0,[z1,z219,z2,z8,z4,z5,z6])],[(0,[z1,z220,z2,z3,z4,z5,z6])],[(0,[z14,z1,z2,z4,z5,z17,z6]),(0,[z55,z1,z2,z4,z70,z5,z6])],[(0,[z1,z2,z221,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z222,z6])],[(0,[z24,z1,z2,z47,z4,z5,z6]),(0,[z1,z2,z3,z223,z4,z5,z6]),(0,[z1,z2,z8,z4,z20,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z224]),(0,[z225,z1,z2,z3,z4,z5,z6]),(1,[z36,z1,z37,z4,z5,z6]),(0,[z1,z2,z3,z226,z4,z5,z6])],[(0,[z53,z1,z2,z3,z4,z227,z6]),(0,[z1,z2,z3,z4,z5,z6,z228]),(0,[z1,z2,z4,z229,z70,z5,z6]),(0,[z1,z2,z3,z4,z5,z230,z6])],[(0,[z1,z2,z3,z4,z231,z5,z6]),(0,[z1,z232,z2,z3,z4,z5,z6]),(0,[z1,z233,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z234,z6])],[(0,[z66,z14,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z235,z5,z6]),(0,[z2,z3,z4,z5,z236,z138,z6]),(0,[z1,z2,z4,z115,z5,z17,z6]),(1,[z237,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z108])],[(0,[z134,z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z238]),(0,[z1,z2,z4,z5,z102,z17,z6]),(0,[z1,z2,z3,z4,z239,z5,z6]),(0,[z38,z1,z2,z240,z4,z5,z6]),(0,[z1,z2,z32,z241,z4,z5,z6])],[(0,[z66,z2,z3,z79,z4,z5,z6]),(0,[z28,z1,z2,z3,z4,z40,z5]),(0,[z1,z2,z242,z3,z4,z5,z6]),(0,[z243,z1,z2,z3,z4,z5,z6])],[(0,[z244,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z245]),(0,[z1,z2,z3,z4,z5,z6,z246]),(0,[z152,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z247,z3,z4,z5,z6]),(0,[z1,z2,z8,z3,z4,z248,z6])],[(0,[z1,z2,z4,z20,z5,z17,z6]),(0,[z1,z2,z4,z81,z5,z17,z6]),(0,[z1,z249,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z250,z6])]],
   [[(0,[z1,z2,z3,z251,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z138,z6]),(0,[z1,z2,z252,z3,z4,z5,z6]),(0,[z64,z1,z2,z3,z5,z6,z11])],[(0,[z1,z96,z2,z37,z4,z5,z6]),(0,[z1,z2,z9,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z6,z186,z29])],[(0,[z1,z2,z16,z18,z4,z5,z6]),(0,[z143,z1,z2,z47,z4,z5,z6]),(0,[z1,z2,z8,z48,z4,z5,z6])],[(0,[z1,z2,z253,z3,z4,z5,z6]),(0,[z75,z1,z2,z78,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z41,z29]),(1,[z254,z1,z2,z3,z4,z6]),(0,[z255,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z256,z5,z6])],[(0,[z68,z1,z2,z123,z4,z5,z6]),(0,[z75,z1,z2,z3,z4,z5,z6]),(0,[z75,z7,z1,z2,z4,z5,z6]),(0,[z1,z2,z257,z3,z4,z5,z6]),(0,[z1,z2,z4,z70,z258,z5,z6]),(1,[z1,z2,z240,z4,z5,z6])],[(0,[z1,z97,z2,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z259,z5,z6])],[(0,[z1,z2,z260,z3,z4,z5,z6]),(0,[z1,z2,z261,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z262]),(0,[z263,z1,z2,z4,z5,z6,z11])],[(0,[z264,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z262,z6]),(0,[z1,z2,z265,z3,z4,z5,z6]),(0,[z38,z1,z2,z3,z4,z5,z11])],[(0,[z1,z2,z47,z4,z5,z147,z6]),(0,[z1,z266,z2,z3,z4,z5,z6])],[],[(1,[z1,z2,z4,z267,z5,z6])],[(0,[z1,z2,z163,z16,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z268,z6]),(1,[z1,z2,z171,z4,z5,z6]),(0,[z14,z1,z2,z3,z4,z5,z245]),(0,[z1,z2,z3,z4,z269,z5,z6])],[(0,[z1,z2,z47,z270,z4,z5,z6]),(0,[z2,z3,z79,z4,z5,z57,z6]),(0,[z1,z2,z3,z4,z5,z6,z271]),(1,[z1,z2,z144,z4,z5,z6]),(0,[z1,z2,z272,z3,z4,z20,z5]),(0,[z1,z2,z3,z5,z273,z138,z6])]],
   [[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z274,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z4,z81,z5,z6])],[(0,[z28,z1,z2,z47,z4,z5,z6]),(0,[z1,z2,z275,z3,z4,z5,z6]),(0,[z1,z2,z3,z276,z4,z5,z6]),(0,[z151,z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z277])],[(0,[z24,z1,z2,z278,z4,z5,z6]),(0,[z1,z279,z2,z3,z4,z5,z6]),(0,[z1,z2,z280,z3,z4,z5,z6])],[(0,[z1,z2,z47,z4,z5,z138,z6]),(0,[z1,z2,z4,z70,z5,z17,z6]),(0,[z1,z2,z4,z5,z180,z17,z6])],[(0,[z1,z2,z48,z101,z4,z5,z6]),(0,[z281,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z204,z3,z4,z5,z6]),(0,[z282,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z283,z3,z4,z5,z6]),(0,[z1,z284,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z6,z125])],[(0,[z1,z2,z4,z70,z5,z180,z6])],[(0,[z1,z2,z3,z4,z5,z285,z6]),(0,[z286,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z8,z50,z4,z5,z6]),(0,[z1,z2,z3,z4,z287,z5,z6])],[(0,[z1,z2,z47,z4,z5,z41,z6]),(0,[z7,z1,z2,z32,z4,z5,z6]),(0,[z263,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z288,z6]),(0,[z1,z2,z289,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z115,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z290]),(0,[z1,z2,z3,z4,z5,z291,z6]),(0,[z1,z2,z32,z292,z4,z5,z6])],[(0,[z1,z2,z4,z5,z293,z6,z29]),(0,[z1,z27,z2,z3,z4,z5,z6]),(0,[z1,z2,z294,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z111,z6]),(1,[z1,z2,z8,z4,z248,z6]),(0,[z1,z2,z3,z295,z4,z5,z6]),(0,[z1,z2,z296,z3,z4,z5,z6])],[(0,[z55,z1,z2,z3,z4,z44,z6])],[(0,[z1,z2,z260,z47,z4,z5,z6]),(0,[z1,z297,z2,z3,z4,z5,z6]),(0,[z75,z1,z2,z3,z4,z5,z298]),(0,[z1,z2,z299,z3,z4,z5,z6])],[(1,[z1,z56,z3,z4,z5,z298])]],
   [[(0,[z1,z96,z3,z101,z4,z5,z6])],[(0,[z1,z2,z3,z4,z20,z5,z6]),(0,[z7,z1,z2,z4,z20,z5,z6]),(0,[z1,z56,z3,z4,z5,z298,z6])],[(0,[z300,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z17,z6,z6])],[(0,[z1,z2,z16,z301,z4,z5,z6]),(0,[z1,z2,z3,z4,z302,z5,z6]),(0,[z1,z2,z303,z3,z4,z5,z6]),(0,[z304,z1,z2,z4,z5,z17,z6]),(0,[z305,z1,z2,z3,z4,z5,z6])],[(0,[z24,z1,z2,z3,z4,z5,z6]),(0,[z53,z1,z2,z3,z50,z5,z6]),(0,[z7,z68,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z2,z3,z4,z306,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z6])],[(0,[z14,z64,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z307,z6]),(0,[z308,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z32,z8,z4,z5,z6]),(1,[z263,z1,z2,z4,z5,z6])],[(0,[z1,z2,z47,z4,z5,z17,z6]),(0,[z309,z1,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z310])],[(0,[z104,z2,z3,z4,z19,z5,z6]),(0,[z1,z2,z3,z4,z227,z5,z6]),(0,[z311,z1,z2,z3,z5,z44,z6]),(0,[z1,z27,z3,z4,z115,z5,z6]),(0,[z64,z1,z2,z3,z4,z180,z6])],[(0,[z312,z1,z2,z3,z4,z5,z6]),(0,[z312,z7,z1,z2,z4,z5,z6]),(0,[z1,z2,z313,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z314,z6])],[(0,[z1,z2,z315,z3,z4,z5,z6]),(0,[z36,z1,z2,z47,z4,z5,z6]),(0,[z237,z1,z2,z4,z40,z5,z6])],[(0,[z1,z2,z47,z4,z5,z180,z6])],[(0,[z7,z52,z1,z2,z4,z5,z6]),(1,[z1,z2,z316,z4,z5,z6]),(0,[z1,z2,z165,z3,z4,z5,z6]),(0,[z317,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z8,z4,z5,z6])],[(0,[z75,z24,z1,z3,z4,z5,z6]),(0,[z318,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z25]),(0,[z1,z319,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z320,z5]),(0,[z7,z1,z2,z48,z4,z5,z6]),(0,[z1,z2,z33,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z5,z6,z321])],[(0,[z1,z2,z16,z4,z5,z102,z6]),(1,[z1,z2,z322,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z323,z6]),(0,[z1,z2,z3,z4,z5,z6,z324])],[(0,[z24,z1,z3,z4,z115,z5,z6]),(0,[z325,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z326,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z327,z44,z6]),(0,[z143,z1,z2,z3,z4,z5,z6]),(0,[z143,z7,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z138,z102,z6])],[(0,[z14,z53,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z328,z4,z5,z6]),(0,[z329,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z48,z3,z4,z5,z6]),(0,[z330,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z331,z5,z6]),(0,[z332,z1,z2,z3,z4,z5,z6]),(1,[z64,z1,z2,z8,z4,z6]),(0,[z1,z2,z3,z18,z4,z5,z262]),(0,[z1,z333,z2,z3,z4,z5,z6])],[(0,[z1,z104,z2,z47,z4,z5,z6]),(0,[z334,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z335,z6]),(0,[z38,z1,z56,z2,z3,z4,z5]),(1,[z7,z1,z2,z4,z5,z17])],[(0,[z336,z1,z2,z3,z4,z5,z6])],[(0,[z337,z1,z2,z3,z4,z5,z6]),(0,[z338,z1,z2,z4,z5,z17,z6])],[(0,[z1,z2,z3,z339,z4,z5,z6]),(1,[z1,z2,z3,z4,z340,z6])],[(0,[z341,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z342,z4,z5,z6]),(0,[z1,z2,z343,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z115,z102,z6]),(0,[z344,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z345,z6]),(0,[z1,z2,z272,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z346]),(0,[z36,z1,z2,z101,z4,z5,z6])],[(0,[z1,z2,z16,z347,z4,z5,z6]),(0,[z1,z2,z348,z47,z4,z5,z6]),(0,[z349,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z81,z5,z6]),(0,[z1,z2,z3,z4,z5,z73,z6]),(0,[z1,z2,z8,z78,z4,z5,z6]),(0,[z1,z2,z3,z4,z350,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z310])],[(0,[z55,z1,z2,z351,z4,z5,z6]),(1,[z1,z2,z67,z4,z5,z6]),(0,[z1,z56,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z5,z352,z6]),(0,[z353,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z354,z6]),(0,[z355,z1,z2,z3,z4,z5,z6]),(0,[z355,z7,z1,z2,z4,z5,z6])],[(0,[z356,z1,z2,z3,z4,z5,z6]),(0,[z357,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z358,z3,z4,z5,z6])],[(0,[z1,z2,z3,z359,z4,z5,z6]),(0,[z1,z2,z360,z3,z4,z5,z6]),(0,[z28,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z16,z4,z40,z5,z6]),(0,[z1,z2,z8,z3,z4,z70,z6]),(1,[z1,z2,z296,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z361,z6]),(0,[z75,z1,z2,z16,z4,z5,z6]),(0,[z362,z1,z2,z47,z4,z5,z6]),(0,[z14,z1,z2,z209,z4,z5,z6]),(1,[z113,z1,z3,z4,z5,z6])],[(0,[z1,z2,z4,z5,z17,z6,z363]),(1,[z1,z2,z3,z4,z364,z6])],[(0,[z55,z2,z3,z4,z5,z44,z6]),(0,[z1,z2,z365,z3,z4,z81,z6])],[(0,[z7,z1,z2,z50,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z363]),(0,[z1,z2,z3,z50,z4,z5,z6])],[(0,[z1,z2,z46,z47,z4,z5,z6])],[(1,[z366,z1,z2,z3,z4,z5]),(0,[z367,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z368,z3,z4,z5,z6])],[(0,[z326,z1,z2,z47,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z273,z6]),(0,[z1,z2,z78,z4,z5,z17,z6])],[],[(1,[z1,z2,z4,z5,z369,z6])],[(0,[z66,z1,z2,z3,z4,z5,z6]),(0,[z66,z7,z1,z2,z4,z5,z6]),(0,[z1,z3,z45,z4,z20,z5,z6]),(0,[z1,z2,z4,z70,z5,z41,z6]),(1,[z1,z156,z3,z4,z5,z6])],[(0,[z370,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z371,z4,z5,z6]),(0,[z1,z2,z3,z292,z4,z5,z6])],[(1,[z1,z2,z372,z4,z5,z6]),(0,[z1,z2,z3,z4,z19,z115,z6]),(0,[z75,z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z3,z69,z4,z5,z6]),(0,[z373,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z47,z4,z267,z5,z6])],[(0,[z1,z2,z4,z40,z5,z17,z6]),(1,[z1,z2,z30,z4,z5,z6])],[(1,[z7,z1,z2,z4,z5,z108])]],
   [[(0,[z1,z2,z374,z3,z4,z5,z6]),(0,[z1,z2,z283,z16,z4,z5,z6]),(0,[z1,z2,z8,z33,z4,z5,z6]),(1,[z1,z375,z2,z4,z5,z6])],[(0,[z36,z110,z1,z2,z4,z5,z6]),(0,[z1,z2,z376,z3,z4,z5,z6]),(0,[z1,z2,z3,z377,z4,z5,z6]),(0,[z1,z2,z378,z3,z4,z5,z6])],[(0,[z1,z2,z379,z3,z4,z5,z6]),(0,[z380,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z381,z6,z29])],[(0,[z1,z2,z47,z18,z4,z5,z6]),(0,[z1,z2,z3,z382,z4,z5,z6]),(1,[z1,z2,z185,z4,z5,z6]),(0,[z1,z2,z3,z4,z340,z5,z6])],[],[(0,[z1,z2,z16,z4,z5,z57,z6]),(1,[z1,z2,z4,z5,z293,z6]),(0,[z1,z2,z383,z3,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z6,z168]),(0,[z7,z1,z2,z8,z4,z5,z6])],[(0,[z1,z27,z2,z16,z4,z5,z6]),(0,[z384,z1,z2,z3,z4,z5,z6]),(0,[z36,z1,z2,z3,z4,z5,z6]),(0,[z36,z7,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z8,z4,z5,z6]),(1,[z38,z1,z2,z3,z5,z41])],[(0,[z1,z2,z8,z79,z4,z5,z6]),(0,[z55,z1,z2,z342,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z385]),(1,[z1,z2,z3,z4,z5,z133])],[(1,[z1,z2,z184,z4,z5,z6])],[(0,[z386,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z387,z6]),(0,[z1,z56,z2,z3,z4,z335,z6]),(0,[z386,z7,z1,z2,z4,z5,z6]),(0,[z1,z2,z388,z3,z4,z5,z6])],[],[(0,[z14,z104,z2,z3,z4,z5,z6])],[(0,[z55,z1,z2,z3,z4,z19,z6]),(0,[z1,z56,z2,z3,z4,z340,z6]),(1,[z1,z2,z8,z4,z70,z6])],[(0,[z24,z1,z2,z16,z4,z5,z6]),(0,[z7,z1,z2,z4,z115,z5,z6]),(0,[z1,z56,z2,z3,z4,z40,z5])],[(0,[z64,z7,z1,z2,z4,z5,z6]),(0,[z64,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z104,z2,z3,z4,z5,z6]),(0,[z66,z1,z2,z47,z4,z5,z6]),(0,[z1,z2,z389,z3,z4,z5,z6]),(0,[z1,z2,z65,z3,z4,z5,z6])],[(0,[z1,z2,z390,z3,z4,z5,z6]),(0,[z152,z1,z2,z4,z5,z17,z6])],[(0,[z1,z2,z4,z391,z19,z5,z6]),(0,[z1,z2,z3,z4,z392,z5,z6]),(0,[z1,z27,z2,z4,z70,z5,z6])],[(0,[z393,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z37,z4,z5,z6])],[(0,[z52,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z394,z6]),(0,[z1,z2,z3,z4,z5,z13,z6]),(0,[z7,z1,z2,z78,z4,z5,z6]),(0,[z395,z1,z2,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z396,z5,z6])],[(0,[z66,z75,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z397,z5,z6]),(0,[z143,z1,z2,z275,z4,z5,z6])],[(1,[z1,z2,z278,z4,z5,z6]),(0,[z62,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z169,z6]),(0,[z1,z2,z348,z3,z4,z5,z6]),(0,[z113,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z398,z6])],[(0,[z1,z2,z47,z4,z5,z6,z168]),(0,[z53,z1,z2,z382,z4,z5,z6]),(0,[z1,z2,z3,z399,z4,z5,z6]),(0,[z1,z2,z3,z4,z392,z20,z6])],[(0,[z1,z2,z3,z4,z5,z400,z6])],[(0,[z24,z1,z2,z4,z70,z5,z6]),(0,[z143,z1,z2,z16,z4,z5,z6]),(0,[z53,z1,z2,z8,z4,z5,z6]),(0,[z366,z1,z2,z3,z101,z4,z5]),(0,[z1,z2,z401,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z31,z6])],[(0,[z1,z2,z48,z16,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z102,z6])],[(0,[z1,z2,z3,z4,z5,z6,z402])],[(0,[z1,z2,z16,z4,z5,z298,z6]),(0,[z362,z1,z2,z3,z4,z5,z6]),(0,[z403,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z404,z6])],[(0,[z143,z28,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z40,z125])],[(0,[z66,z1,z2,z3,z4,z405,z6]),(1,[z1,z2,z3,z4,z406,z5]),(0,[z1,z2,z3,z4,z406,z5,z6]),(0,[z1,z2,z3,z407,z4,z5,z6])]],
   [[(0,[z1,z2,z408,z4,z5,z138,z6]),(0,[z1,z2,z3,z409,z4,z5,z6]),(0,[z1,z2,z3,z5,z41,z6,z11])],[(0,[z1,z2,z46,z3,z4,z5,z6]),(1,[z410,z1,z3,z4,z5,z6])],[(0,[z1,z2,z37,z47,z4,z5,z6]),(0,[z1,z2,z411,z3,z4,z5,z6]),(0,[z412,z2,z3,z4,z5,z138,z6]),(0,[z1,z2,z3,z4,z413,z5,z6]),(0,[z1,z2,z4,z76,z70,z5,z6])],[],[(0,[z1,z2,z3,z4,z195,z5,z6]),(0,[z53,z1,z2,z3,z5,z41,z6])],[(0,[z1,z2,z3,z4,z5,z6,z414]),(0,[z64,z1,z2,z47,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z190]),(1,[z1,z2,z415,z4,z5,z6])],[(0,[z416,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z16,z4,z391,z5,z6]),(0,[z1,z2,z65,z47,z4,z5,z6]),(0,[z55,z1,z2,z8,z4,z5,z6]),(0,[z143,z1,z2,z4,z70,z5,z6])],[(0,[z0,z1,z2,z4,z5,z17,z6]),(1,[z1,z2,z417,z4,z5,z6]),(1,[z7,z1,z56,z2,z4,z5]),(0,[z1,z2,z48,z4,z70,z5,z6])],[(0,[z1,z2,z3,z4,z5,z418,z6]),(0,[z28,z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z360,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z419,z5,z6]),(0,[z420,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z421,z5,z6]),(0,[z1,z2,z3,z422,z4,z5,z6]),(0,[z1,z2,z4,z5,z17,z6,z80]),(0,[z1,z2,z50,z4,z5,z17,z6])],[(0,[z1,z2,z184,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z5,z11])],[(0,[z1,z2,z423,z3,z4,z5,z6]),(0,[z1,z2,z3,z33,z4,z5,z6]),(0,[z7,z1,z2,z33,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z80])],[(0,[z1,z2,z8,z4,z5,z138,z6]),(0,[z1,z2,z415,z3,z4,z5,z6]),(0,[z64,z1,z2,z3,z4,z102,z6])],[(0,[z1,z2,z3,z4,z5,z424,z6]),(0,[z1,z97,z3,z45,z4,z5,z6]),(0,[z1,z2,z4,z70,z40,z5,z6])],[(0,[z1,z2,z3,z4,z425,z5,z6]),(0,[z426,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z4,z81,z5,z6])],[(0,[z1,z2,z3,z4,z5,z427,z6]),(0,[z1,z2,z47,z4,z5,z102,z6]),(0,[z1,z2,z3,z4,z428,z5,z6]),(0,[z1,z2,z3,z429,z4,z5,z6]),(0,[z1,z2,z4,z5,z41,z17,z6])],[]],
   [[(0,[z1,z2,z3,z4,z5,z430,z6]),(0,[z1,z2,z16,z4,z5,z44,z6])],[(0,[z431,z1,z2,z3,z4,z5,z6]),(1,[z157,z1,z2,z3,z5,z6]),(0,[z64,z1,z2,z3,z4,z23,z6]),(0,[z38,z1,z2,z3,z23,z5,z6])],[(0,[z1,z2,z3,z79,z4,z5,z6]),(0,[z7,z1,z2,z79,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z432]),(0,[z1,z2,z8,z4,z5,z41,z6]),(1,[z1,z2,z4,z433,z5,z6]),(0,[z1,z2,z3,z18,z4,z5,z133])],[(0,[z1,z2,z3,z4,z5,z6,z434])],[(0,[z66,z1,z2,z16,z4,z5,z6]),(0,[z38,z1,z2,z47,z4,z5,z6]),(1,[z1,z3,z4,z5,z43,z6]),(0,[z28,z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z18,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z239,z6,z11])],[(0,[z24,z1,z46,z3,z4,z5,z6]),(1,[z1,z2,z4,z391,z5,z6]),(0,[z1,z2,z3,z4,z435,z5,z6])],[(0,[z1,z27,z2,z226,z4,z5,z6]),(0,[z7,z1,z27,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z436])],[(0,[z1,z2,z3,z4,z105,z5,z6]),(0,[z1,z2,z32,z4,z5,z17,z6])],[(0,[z14,z1,z2,z3,z99,z5,z6]),(0,[z1,z2,z84,z4,z5,z180,z6]),(1,[z1,z2,z183,z4,z5,z6])],[(0,[z1,z2,z16,z45,z4,z5,z6]),(0,[z1,z2,z47,z4,z5,z6,z437]),(0,[z438,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z16,z4,z19,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z439]),(0,[z0,z1,z3,z4,z5,z298,z6]),(0,[z1,z2,z3,z4,z5,z440,z6]),(0,[z1,z2,z4,z5,z90,z17,z6])],[(0,[z1,z2,z441,z3,z4,z5,z138])],[(1,[z1,z2,z47,z4,z5,z6]),(1,[z55,z2,z3,z4,z44,z6]),(1,[z1,z2,z3,z4,z392,z6]),(0,[z1,z2,z3,z4,z5,z6,z442]),(0,[z1,z2,z8,z4,z5,z17,z6]),(0,[z7,z1,z2,z4,z118,z5,z6]),(0,[z1,z2,z3,z4,z118,z5,z6]),(0,[z443,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z47,z4,z40,z5,z6]),(0,[z1,z2,z3,z444,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z57,z11]),(0,[z1,z3,z4,z5,z298,z6,z168]),(0,[z1,z2,z3,z4,z5,z6,z445])]],
   [[(0,[z36,z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z48,z3,z81,z5,z6]),(0,[z64,z1,z2,z3,z4,z40,z6])],[(0,[z1,z2,z4,z302,z5,z44,z6])],[(0,[z1,z446,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z381,z6]),(0,[z1,z2,z8,z4,z5,z180,z6]),(0,[z1,z2,z4,z70,z5,z5,z6]),(0,[z1,z447,z32,z3,z4,z5,z6])],[(0,[z68,z1,z2,z372,z4,z5,z6]),(0,[z1,z2,z4,z19,z5,z17,z6])],[(1,[z1,z2,z448,z4,z5,z6]),(0,[z0,z1,z2,z124,z4,z5,z6]),(0,[z1,z2,z3,z4,z449,z5,z6]),(1,[z1,z2,z3,z50,z5,z11])],[(0,[z1,z2,z3,z450,z4,z5,z6]),(0,[z155,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z78,z3,z4,z5,z17])],[(0,[z451,z1,z2,z3,z4,z5,z6]),(0,[z52,z2,z3,z16,z4,z5,z6]),(0,[z55,z1,z2,z4,z5,z17,z6]),(0,[z1,z56,z2,z32,z3,z4,z5]),(0,[z237,z1,z2,z3,z4,z5,z6]),(0,[z237,z7,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z452]),(0,[z453,z1,z2,z3,z4,z5,z6]),(0,[z453,z7,z1,z2,z4,z5,z6])],[(0,[z66,z1,z3,z4,z115,z5,z6]),(0,[z1,z2,z4,z99,z5,z17,z6]),(0,[z1,z2,z3,z4,z5,z454,z6])],[(0,[z1,z2,z3,z4,z320,z5,z138]),(0,[z75,z1,z2,z3,z4,z5,z168])],[(0,[z66,z24,z2,z3,z4,z5,z6]),(0,[z1,z104,z2,z16,z4,z5,z6]),(0,[z1,z2,z16,z4,z5,z6,z11]),(0,[z1,z2,z455,z3,z4,z5,z6]),(0,[z1,z27,z2,z39,z4,z5,z6]),(0,[z1,z2,z3,z4,z456,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z457])],[(0,[z1,z2,z16,z4,z5,z6,z29]),(0,[z14,z1,z2,z3,z23,z5,z6]),(1,[z0,z1,z3,z20,z5,z6]),(0,[z1,z2,z166,z4,z20,z5,z6]),(0,[z75,z1,z3,z4,z5,z138,z6]),(0,[z1,z2,z3,z4,z5,z458,z6])],[(0,[z1,z2,z3,z4,z5,z147,z6]),(0,[z36,z1,z2,z4,z70,z5,z6]),(0,[z412,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z148,z6])],[],[(0,[z1,z2,z3,z4,z5,z6,z459]),(0,[z14,z1,z2,z47,z4,z5,z6]),(1,[z311,z1,z2,z3,z5,z6]),(0,[z1,z56,z2,z417,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z460,z6])],[(0,[z1,z2,z37,z3,z4,z5,z6]),(0,[z461,z1,z2,z4,z5,z17,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z462,z6]),(0,[z311,z1,z2,z3,z4,z5,z6]),(0,[z463,z1,z2,z3,z4,z5,z6]),(0,[z1,z464,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z270,z4,z5,z6]),(0,[z1,z2,z3,z465,z4,z5,z6]),(0,[z1,z2,z4,z5,z17,z6,z466]),(0,[z1,z2,z3,z4,z5,z467,z6])],[(0,[z468,z1,z2,z3,z4,z5,z6]),(0,[z1,z1,z2,z47,z4,z5,z6]),(0,[z1,z96,z2,z101,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z466])],[(0,[z1,z2,z316,z3,z4,z5,z6]),(0,[z34,z1,z2,z47,z4,z5,z6]),(0,[z14,z1,z2,z448,z4,z5,z6]),(0,[z469,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z4,z256,z5,z6]),(0,[z470,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z47,z4,z5,z57,z6]),(0,[z1,z2,z3,z4,z5,z138,z6]),(0,[z7,z1,z2,z4,z5,z138,z6])],[(0,[z1,z104,z2,z4,z70,z5,z6]),(0,[z28,z2,z3,z4,z5,z57,z6]),(0,[z1,z2,z471,z3,z4,z5,z6])],[(0,[z1,z2,z472,z3,z4,z5,z6]),(0,[z1,z2,z3,z166,z4,z5,z6])],[(0,[z1,z2,z3,z4,z473,z5,z6]),(0,[z64,z1,z97,z2,z3,z5,z6]),(0,[z474,z1,z2,z3,z5,z102,z6])],[(0,[z1,z2,z3,z475,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z476,z6]),(0,[z477,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z23,z5,z180,z6]),(0,[z1,z2,z478,z3,z4,z5,z6])],[(1,[z143,z2,z3,z4,z5,z29]),(0,[z1,z2,z4,z70,z5,z298,z6])],[(0,[z66,z1,z46,z3,z4,z5,z6]),(0,[z1,z2,z46,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z479,z6]),(0,[z1,z2,z480,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z258,z5,z6])],[(0,[z1,z2,z16,z4,z5,z248,z6]),(0,[z1,z2,z481,z3,z4,z5,z6]),(0,[z1,z2,z482,z3,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z41,z6]),(0,[z1,z2,z3,z4,z5,z41,z6])],[(0,[z1,z2,z3,z4,z306,z6,z29]),(0,[z1,z2,z4,z105,z5,z138,z6]),(0,[z75,z1,z3,z4,z5,z6,z168]),(0,[z1,z2,z3,z18,z4,z180,z6])],[(1,[z52,z2,z16,z4,z5,z6]),(0,[z1,z2,z483,z3,z4,z5,z6])],[(0,[z484,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z335,z6])]],
   [[(0,[z7,z28,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z70,z433,z5,z6])],[(0,[z485,z1,z2,z3,z4,z5,z6]),(0,[z152,z1,z2,z3,z18,z4,z6]),(0,[z38,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z229,z5,z6]),(0,[z486,z2,z3,z4,z20,z5,z6])],[(0,[z1,z2,z101,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z487,z5,z6]),(0,[z2,z3,z4,z5,z57,z6,z29]),(0,[z1,z2,z185,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z111,z81,z6]),(0,[z488,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z489,z5,z6]),(0,[z490,z1,z2,z3,z4,z5,z6])],[(0,[z2,z3,z79,z4,z99,z5,z6]),(0,[z1,z2,z3,z4,z5,z345,z6]),(0,[z1,z2,z3,z175,z4,z5,z6])],[(0,[z491,z1,z2,z3,z4,z5,z6]),(0,[z2,z47,z3,z16,z4,z5,z6]),(0,[z1,z56,z2,z47,z4,z5,z6]),(1,[z1,z2,z54,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z177,z6]),(0,[z1,z2,z4,z5,z17,z6,z168]),(0,[z1,z2,z3,z492,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z493,z6]),(0,[z1,z2,z3,z18,z23,z5,z6])],[(0,[z1,z2,z494,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z17,z17,z6]),(1,[z373,z2,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z4,z5,z11])],[(0,[z1,z2,z46,z4,z70,z5,z6]),(0,[z1,z2,z16,z4,z99,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z168])],[(0,[z495,z1,z2,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z4,z115,z6]),(0,[z7,z1,z2,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z5,z17,z6])],[(0,[z496,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z8,z18,z4,z6])],[(0,[z1,z2,z3,z4,z497,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z18,z4,z5,z6]),(0,[z1,z2,z3,z4,z76,z5,z6]),(1,[z7,z1,z2,z4,z5,z6]),(0,[z1,z498,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z50,z4,z5,z41])],[(0,[z1,z2,z3,z4,z499,z5,z6]),(0,[z7,z1,z2,z4,z5,z180,z6]),(0,[z1,z2,z3,z4,z5,z500,z6]),(0,[z1,z2,z3,z4,z5,z180,z6])],[(0,[z1,z2,z47,z4,z5,z298,z6]),(0,[z7,z1,z97,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z501,z5,z6]),(0,[z1,z2,z8,z502,z4,z5,z6]),(0,[z1,z503,z2,z3,z4,z5,z6]),(0,[z7,z281,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z364,z6])],[],[(0,[z504,z1,z2,z4,z5,z57,z6]),(0,[z1,z96,z2,z3,z4,z5,z6]),(0,[z1,z2,z101,z4,z70,z5,z6])]],
   [[(0,[z64,z1,z2,z8,z3,z4,z6])],[(0,[z505,z1,z2,z3,z4,z5,z6]),(0,[z75,z1,z2,z3,z4,z5,z57]),(1,[z1,z2,z408,z4,z5,z6])],[(0,[z7,z24,z1,z2,z4,z5,z6])],[],[(0,[z1,z2,z16,z4,z5,z6,z125]),(0,[z1,z2,z3,z506,z4,z5,z6]),(1,[z412,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z18,z4,z23,z6])],[(0,[z1,z2,z247,z8,z4,z5,z6])],[(1,[z1,z2,z78,z4,z5,z17])],[(0,[z52,z1,z2,z4,z5,z17,z6]),(0,[z1,z2,z3,z507,z4,z20,z5]),(0,[z1,z2,z8,z65,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z508,z6])],[(1,[z60,z1,z2,z4,z5,z6]),(0,[z14,z1,z2,z3,z4,z5,z190]),(0,[z110,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z16,z4,z23,z5,z6]),(0,[z1,z2,z4,z391,z70,z5,z6]),(0,[z62,z1,z2,z4,z5,z17,z6]),(0,[z1,z2,z509,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z510,z5,z6])],[(0,[z1,z2,z48,z3,z33,z5,z6]),(0,[z1,z2,z8,z4,z5,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z511]),(0,[z1,z2,z3,z5,z102,z458,z6])],[(0,[z14,z1,z2,z3,z4,z5,z6]),(0,[z14,z7,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z512,z6])],[(0,[z1,z2,z3,z4,z115,z44,z6]),(0,[z1,z2,z371,z3,z4,z5,z6])],[(0,[z34,z52,z2,z3,z4,z5,z6]),(0,[z1,z2,z16,z4,z5,z90,z6]),(0,[z53,z1,z2,z4,z5,z17,z6]),(0,[z75,z1,z2,z8,z4,z5,z6])],[],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z513,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z47,z47,z4,z5,z6]),(0,[z14,z1,z2,z3,z79,z5,z6])]],
   [[(0,[z7,z1,z2,z37,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z168]),(0,[z1,z514,z2,z3,z4,z5,z6]),(0,[z1,z2,z515,z3,z4,z5,z6])],[(0,[z34,z1,z2,z3,z4,z5,z6]),(0,[z34,z7,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z40,z138,z6]),(0,[z1,z2,z516,z3,z4,z5,z6])],[(0,[z66,z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z517,z5,z6]),(0,[z504,z1,z2,z3,z4,z5,z6]),(0,[z504,z7,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z18,z4,z40,z6]),(0,[z1,z2,z3,z4,z518,z5,z6])],[(0,[z1,z2,z3,z4,z519,z5,z6]),(0,[z1,z2,z520,z3,z4,z5,z6])],[(0,[z24,z1,z104,z3,z4,z5,z6]),(0,[z68,z1,z2,z47,z4,z5,z6]),(0,[z1,z96,z2,z47,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z57,z6])],[(0,[z1,z2,z16,z4,z5,z6,z108]),(0,[z1,z2,z3,z4,z5,z327,z6])],[(0,[z1,z2,z4,z70,z5,z6,z11])],[(0,[z1,z2,z3,z4,z5,z521,z6]),(0,[z75,z1,z2,z3,z50,z4,z5]),(0,[z522,z1,z2,z3,z4,z5,z6]),(0,[z1,z89,z2,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z5,z523,z6]),(0,[z1,z2,z3,z4,z256,z5,z6]),(0,[z2,z3,z4,z5,z6,z310,z11])],[(0,[z66,z1,z2,z179,z4,z5,z6]),(0,[z1,z2,z37,z16,z4,z5,z6]),(0,[z524,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z79,z4,z70,z5,z6])],[(0,[z68,z1,z2,z3,z4,z102,z6]),(0,[z1,z3,z4,z115,z5,z138,z6]),(1,[z1,z2,z365,z3,z4,z6])],[(1,[z1,z2,z4,z5,z90,z6]),(0,[z64,z1,z2,z16,z4,z5,z6])],[(0,[z1,z2,z65,z16,z4,z5,z6])],[(0,[z110,z1,z2,z47,z4,z5,z6]),(0,[z143,z2,z3,z4,z5,z6,z29]),(0,[z1,z2,z8,z3,z18,z4,z6])],[(0,[z1,z2,z47,z101,z4,z5,z6]),(0,[z1,z2,z3,z4,z267,z5,z6]),(0,[z525,z1,z2,z3,z4,z5,z6])]],
   [[(1,[z1,z2,z3,z4,z405,z6]),(0,[z1,z2,z3,z4,z526,z5,z6]),(0,[z1,z56,z2,z78,z3,z4,z5]),(0,[z1,z2,z3,z527,z4,z5,z6])],[(0,[z1,z2,z171,z47,z4,z5,z6])],[(0,[z1,z2,z3,z528,z4,z5,z6]),(0,[z529,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z144,z4,z5,z6]),(0,[z1,z56,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z530,z5,z6])],[(0,[z1,z27,z2,z8,z4,z5,z6])],[(1,[z1,z2,z3,z5,z273,z6])],[(0,[z1,z2,z3,z531,z4,z5,z6]),(0,[z1,z532,z2,z3,z4,z5,z6]),(0,[z36,z1,z37,z3,z4,z5,z6]),(0,[z1,z2,z37,z4,z70,z5,z6]),(0,[z2,z3,z4,z533,z20,z5,z6]),(0,[z7,z1,z2,z18,z4,z5,z6]),(0,[z1,z2,z3,z18,z4,z5,z6])],[(0,[z1,z2,z16,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z534,z6]),(1,[z1,z2,z441,z3,z4,z5]),(0,[z1,z2,z8,z4,z5,z102,z6]),(0,[z1,z2,z3,z4,z40,z5,z125])],[(0,[z1,z2,z3,z502,z4,z5,z6])],[(0,[z104,z2,z46,z3,z4,z5,z6]),(0,[z1,z2,z165,z3,z4,z5,z44]),(0,[z535,z1,z2,z3,z4,z5,z6]),(0,[z152,z1,z2,z3,z4,z138,z6]),(0,[z64,z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z5,z536,z6]),(0,[z1,z537,z2,z3,z4,z5,z6])],[(0,[z504,z1,z2,z47,z4,z5,z6]),(0,[z1,z2,z3,z4,z538,z5,z6]),(0,[z1,z2,z3,z539,z4,z5,z6]),(0,[z540,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z65,z4,z70,z5,z6])],[(0,[z1,z2,z47,z4,z5,z6,z11]),(0,[z541,z1,z2,z3,z4,z5,z6]),(0,[z0,z64,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z542,z6]),(0,[z543,z1,z2,z3,z4,z5,z6])],[(0,[z24,z1,z2,z8,z4,z5,z6]),(0,[z38,z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z47,z4,z5,z6,z29]),(0,[z143,z1,z2,z3,z4,z5,z57]),(0,[z1,z2,z544,z3,z4,z5,z6]),(0,[z110,z1,z96,z2,z4,z5,z6]),(0,[z1,z2,z545,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z17,z6,z546])],[(0,[z1,z2,z3,z547,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z546])],[(0,[z1,z2,z3,z4,z5,z548,z6]),(0,[z1,z2,z30,z18,z4,z5,z6])],[(0,[z254,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z68,z1,z2,z3,z4,z40,z6]),(1,[z1,z2,z275,z4,z5,z6]),(0,[z1,z2,z3,z507,z4,z5,z6]),(0,[z1,z97,z2,z3,z23,z5,z6]),(0,[z1,z2,z549,z3,z4,z5,z6])],[(0,[z1,z550,z2,z3,z4,z5,z6]),(0,[z64,z1,z27,z2,z3,z4,z6]),(0,[z551,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z65,z4,z5,z6]),(0,[z551,z7,z1,z2,z4,z5,z6])],[(0,[z1,z2,z16,z4,z70,z5,z6]),(0,[z1,z2,z8,z4,z5,z369,z6])],[(0,[z1,z97,z2,z47,z4,z5,z6]),(0,[z1,z2,z552,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z553]),(0,[z1,z2,z3,z4,z554,z5,z6]),(0,[z1,z2,z555,z3,z4,z5,z6]),(0,[z1,z2,z78,z3,z4,z5,z108])],[(1,[z1,z2,z16,z4,z5,z6]),(0,[z254,z1,z2,z3,z4,z20,z6]),(0,[z1,z2,z3,z4,z5,z6,z556]),(0,[z1,z2,z3,z4,z5,z557,z6])],[],[(0,[z143,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z40,z5,z6]),(0,[z38,z1,z2,z4,z70,z5,z6])],[(0,[z1,z2,z3,z558,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z559]),(0,[z1,z2,z560,z3,z4,z5,z6]),(0,[z7,z1,z2,z4,z561,z5,z6]),(0,[z1,z2,z3,z4,z561,z5,z6])],[(0,[z104,z2,z3,z79,z4,z5,z6]),(0,[z1,z96,z2,z16,z4,z5,z6]),(0,[z28,z1,z2,z3,z4,z5,z57]),(1,[z1,z2,z65,z4,z70,z6]),(0,[z304,z1,z2,z3,z4,z5,z6]),(0,[z373,z2,z3,z4,z5,z6,z11]),(0,[z410,z1,z3,z4,z5,z6,z11])],[(0,[z66,z1,z2,z3,z4,z158,z6]),(0,[z7,z1,z2,z4,z5,z6,z168]),(0,[z1,z56,z2,z3,z4,z5,z298]),(0,[z1,z2,z65,z3,z4,z248,z6])],[(0,[z562,z1,z2,z3,z4,z5,z6]),(0,[z137,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z47,z3,z4,z5,z6]),(0,[z1,z2,z16,z4,z20,z5,z6]),(0,[z1,z2,z47,z4,z5,z248,z6]),(0,[z1,z2,z3,z4,z563,z5,z6])],[(0,[z1,z2,z3,z4,z564,z5,z6]),(0,[z55,z104,z2,z3,z4,z5,z6]),(0,[z565,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z566,z6])],[(0,[z34,z2,z47,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z245,z6])],[]],
   [[(0,[z1,z567,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z44,z6]),(0,[z568,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z31,z6,z125])],[(0,[z1,z2,z3,z322,z4,z5,z6]),(1,[z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z569,z5,z6]),(0,[z1,z2,z3,z18,z4,z102,z6])],[(0,[z110,z1,z2,z16,z4,z5,z6]),(0,[z68,z1,z2,z3,z4,z5,z6]),(0,[z1,z570,z2,z3,z4,z5,z6])],[(0,[z571,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z572]),(0,[z1,z2,z3,z209,z4,z5,z6]),(0,[z0,z1,z2,z322,z4,z5,z6]),(0,[z573,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z574,z6])],[(0,[z1,z575,z2,z3,z4,z5,z6])],[(0,[z576,z1,z2,z3,z4,z5,z6]),(0,[z14,z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z3,z301,z4,z5,z6]),(0,[z28,z1,z2,z8,z4,z5,z6]),(0,[z1,z37,z3,z101,z4,z5,z6]),(0,[z577,z1,z2,z3,z4,z5,z6]),(0,[z157,z1,z2,z3,z4,z5,z6]),(0,[z577,z7,z1,z2,z4,z5,z6])],[(1,[z504,z1,z2,z4,z5,z6]),(0,[z1,z2,z295,z4,z70,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z17])],[(1,[z1,z2,z179,z4,z5,z6]),(0,[z1,z2,z3,z578,z4,z5,z6])],[],[(0,[z1,z1,z2,z16,z4,z5,z6]),(0,[z7,z1,z2,z579,z4,z5,z6])],[(0,[z152,z1,z2,z47,z4,z5,z6]),(1,[z152,z1,z3,z4,z138,z6]),(0,[z1,z2,z3,z4,z580,z5,z6])],[(0,[z34,z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z4,z70,z19,z5,z6])],[],[(1,[z1,z2,z3,z4,z88,z6]),(0,[z1,z2,z8,z4,z5,z57,z6]),(0,[z1,z2,z3,z4,z581,z5,z6]),(0,[z1,z2,z3,z4,z5,z582,z6]),(1,[z474,z1,z2,z3,z5,z6])],[(0,[z583,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z171,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z584,z5,z6]),(0,[z1,z2,z3,z4,z5,z585,z6]),(0,[z1,z2,z3,z4,z5,z586,z6])]],
   [[(0,[z1,z2,z587,z3,z4,z5,z6]),(0,[z64,z1,z2,z3,z4,z44,z6]),(0,[z1,z2,z3,z4,z588,z5,z6]),(0,[z1,z2,z3,z4,z5,z589,z6]),(0,[z7,z1,z56,z2,z3,z4,z5]),(0,[z7,z1,z2,z4,z5,z102,z6]),(0,[z1,z2,z3,z4,z5,z102,z6])],[(0,[z66,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z3,z590,z4,z5,z6]),(0,[z14,z1,z2,z4,z70,z5,z6]),(1,[z1,z2,z3,z4,z227,z6])],[(0,[z1,z2,z3,z4,z5,z591,z6])],[(0,[z1,z2,z47,z4,z5,z44,z6]),(0,[z1,z2,z4,z5,z248,z17,z6])],[(0,[z1,z592,z2,z47,z4,z5,z6])],[(0,[z1,z593,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z594]),(1,[z110,z1,z2,z81,z5,z6])],[(0,[z1,z2,z408,z3,z4,z5,z6]),(1,[z1,z2,z241,z4,z5,z6])],[(0,[z34,z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z595,z5,z6])],[(0,[z1,z2,z3,z4,z5,z217,z6]),(0,[z1,z2,z448,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z405,z6]),(0,[z1,z2,z3,z4,z5,z596,z6])],[(0,[z24,z1,z2,z3,z4,z5,z95]),(0,[z1,z2,z3,z4,z5,z6,z95]),(1,[z2,z3,z4,z5,z236,z6]),(0,[z1,z2,z3,z4,z5,z597,z6])],[(0,[z1,z2,z3,z4,z5,z598,z6]),(0,[z1,z2,z3,z4,z5,z6,z599]),(0,[z1,z2,z3,z4,z44,z138,z6]),(1,[z68,z2,z3,z4,z19,z6]),(0,[z87,z1,z3,z4,z5,z6,z29]),(0,[z1,z2,z4,z70,z5,z6,z29]),(0,[z1,z2,z4,z81,z70,z5,z6])],[(0,[z1,z2,z3,z347,z4,z5,z6]),(0,[z1,z56,z2,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z437]),(0,[z1,z2,z3,z4,z5,z369,z6])],[(0,[z1,z2,z47,z45,z4,z5,z6]),(0,[z36,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z600]),(0,[z1,z2,z48,z33,z4,z5,z6]),(0,[z1,z2,z78,z3,z4,z5,z6])],[(0,[z1,z2,z47,z4,z19,z5,z6]),(0,[z55,z68,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z415,z4,z5,z6])],[(0,[z1,z2,z3,z372,z4,z5,z6]),(0,[z1,z601,z2,z3,z4,z5,z6]),(0,[z1,z2,z602,z3,z4,z5,z6])]],
   [[(0,[z603,z1,z2,z3,z4,z5,z6]),(0,[z1,z97,z2,z3,z4,z5,z6])],[(0,[z1,z2,z316,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z604,z5,z6]),(0,[z7,z1,z2,z4,z40,z5,z6]),(0,[z1,z605,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z5,z6])],[(1,[z2,z47,z16,z4,z5,z6]),(0,[z1,z2,z3,z606,z4,z5,z6]),(0,[z1,z2,z607,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z108]),(0,[z1,z2,z240,z3,z4,z5,z6])],[(0,[z1,z97,z2,z3,z20,z5,z6]),(0,[z7,z1,z375,z2,z4,z5,z6]),(0,[z1,z2,z32,z3,z4,z5,z125])],[(0,[z28,z1,z2,z328,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z608,z6])],[(0,[z1,z2,z101,z4,z81,z5,z6]),(1,[z1,z2,z226,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z298,z6])],[(0,[z1,z2,z47,z4,z5,z6,z108]),(0,[z1,z2,z4,z5,z44,z17,z6]),(0,[z609,z1,z2,z3,z4,z5,z6]),(0,[z64,z1,z2,z8,z4,z5,z6])],[(0,[z1,z104,z2,z8,z4,z5,z6]),(0,[z610,z1,z2,z3,z4,z5,z6]),(0,[z110,z1,z2,z3,z81,z5,z6])],[(1,[z1,z2,z3,z4,z158,z6]),(0,[z1,z2,z3,z4,z5,z611,z6]),(0,[z1,z2,z3,z4,z5,z293,z6]),(0,[z1,z56,z2,z4,z70,z5,z6])],[(0,[z1,z612,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z507,z4,z5]),(1,[z1,z97,z3,z45,z5,z6]),(0,[z38,z1,z2,z3,z4,z5,z41])],[(0,[z1,z2,z3,z4,z5,z613,z6]),(0,[z1,z97,z2,z3,z45,z5,z6]),(0,[z614,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z615,z6]),(0,[z1,z2,z3,z4,z5,z616,z6]),(0,[z1,z2,z4,z5,z400,z17,z6])],[(0,[z66,z2,z3,z4,z19,z5,z6]),(0,[z66,z152,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z617,z6]),(0,[z1,z219,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z248,z6]),(1,[z1,z2,z4,z5,z250,z6]),(0,[z1,z2,z3,z4,z5,z618,z6])],[(0,[z619,z1,z2,z3,z4,z5,z6]),(0,[z1,z620,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z4,z621,z5,z6])],[(0,[z1,z2,z3,z4,z5,z236,z6]),(0,[z1,z2,z441,z3,z4,z5,z6]),(0,[z75,z7,z1,z2,z3,z4,z5])],[(1,[z1,z2,z3,z5,z381,z6]),(0,[z7,z1,z2,z547,z4,z5,z6]),(0,[z1,z2,z520,z4,z5,z6,z125])]],
   [[(0,[z1,z2,z171,z4,z19,z5,z6]),(0,[z75,z1,z2,z4,z5,z17,z6])],[(0,[z1,z2,z32,z47,z4,z5,z6]),(0,[z1,z2,z3,z161,z5,z6,z29]),(0,[z1,z622,z2,z3,z4,z5,z6]),(0,[z1,z2,z401,z8,z4,z5,z6]),(0,[z623,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z32,z3,z4,z102])],[(0,[z1,z624,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z186]),(1,[z1,z625,z2,z4,z5,z6]),(1,[z2,z3,z4,z533,z5,z6]),(0,[z477,z1,z2,z4,z70,z5,z6]),(0,[z38,z1,z2,z3,z50,z5,z6])],[(0,[z626,z1,z2,z3,z4,z5,z6]),(0,[z14,z2,z3,z4,z5,z57,z6]),(0,[z1,z2,z3,z627,z4,z5,z6])],[],[(0,[z1,z628,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z17,z57,z6]),(0,[z1,z2,z3,z4,z629,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z10]),(0,[z1,z2,z3,z4,z102,z6,z125])],[(0,[z24,z1,z2,z390,z4,z5,z6]),(0,[z1,z2,z47,z16,z4,z5,z6]),(0,[z1,z630,z2,z3,z4,z5,z6])],[(0,[z631,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z47,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z57,z6]),(0,[z152,z1,z2,z3,z4,z5,z6]),(0,[z152,z7,z1,z2,z4,z5,z6])],[(0,[z1,z2,z46,z8,z4,z5,z6]),(0,[z1,z2,z351,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z458,z6])],[(0,[z1,z2,z3,z278,z4,z5,z6]),(0,[z1,z2,z16,z4,z115,z5,z6]),(1,[z486,z2,z3,z4,z5,z6]),(1,[z1,z2,z39,z4,z5,z6]),(0,[z1,z2,z3,z632,z4,z5,z6])],[(0,[z1,z2,z3,z4,z633,z5,z6]),(0,[z1,z2,z3,z4,z320,z5,z6])],[(0,[z634,z1,z2,z3,z4,z5,z6]),(0,[z635,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z636,z5,z6])],[(0,[z68,z1,z2,z16,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z637,z6]),(0,[z1,z2,z638,z3,z4,z5,z6]),(0,[z142,z1,z2,z3,z4,z5,z6])],[(0,[z66,z1,z104,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z639,z5,z6]),(0,[z1,z2,z37,z48,z4,z5,z6]),(0,[z1,z2,z3,z640,z4,z5,z6])],[(0,[z38,z1,z2,z3,z5,z41,z6])]],
   [[(0,[z64,z1,z2,z3,z5,z180,z6]),(0,[z641,z1,z2,z3,z4,z5,z6])],[(0,[z1,z592,z2,z3,z4,z5,z6]),(0,[z642,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z643,z5,z6]),(0,[z1,z2,z47,z4,z70,z5,z6]),(0,[z36,z1,z2,z33,z4,z5,z6])],[(0,[z1,z2,z3,z4,z644,z5,z6]),(1,[z1,z2,z3,z161,z5,z6]),(0,[z1,z2,z3,z4,z5,z460,z6])],[(0,[z1,z2,z645,z3,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z6,z125]),(0,[z1,z646,z2,z3,z4,z5,z6]),(0,[z1,z447,z2,z3,z4,z5,z6])],[(0,[z1,z2,z647,z47,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z648,z6]),(0,[z1,z2,z3,z4,z5,z649,z6]),(1,[z1,z2,z4,z5,z285,z6])],[(1,[z1,z2,z3,z4,z306,z6]),(0,[z1,z2,z3,z4,z5,z88,z6]),(0,[z1,z2,z3,z4,z533,z5,z6]),(0,[z1,z27,z2,z4,z5,z17,z6]),(0,[z1,z503,z2,z4,z70,z5,z6]),(0,[z1,z2,z296,z4,z5,z17,z6])],[(0,[z650,z1,z2,z3,z4,z5,z6]),(0,[z1,z104,z2,z4,z5,z17,z6]),(0,[z1,z651,z2,z3,z4,z5,z6]),(1,[z1,z2,z351,z4,z5,z6]),(0,[z1,z2,z8,z101,z4,z5,z6]),(0,[z1,z2,z365,z3,z4,z5,z6])],[(0,[z68,z1,z2,z4,z70,z5,z6]),(1,[z87,z1,z3,z4,z5,z6]),(0,[z1,z96,z2,z4,z70,z5,z6])],[(0,[z573,z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z4,z70,z23,z5,z6])],[(0,[z1,z2,z47,z4,z99,z5,z6]),(0,[z1,z2,z3,z4,z652,z5,z6])],[(0,[z1,z2,z3,z4,z653,z5,z6])],[(0,[z1,z2,z3,z654,z4,z5,z6]),(0,[z1,z2,z86,z3,z4,z5,z6]),(0,[z14,z1,z2,z3,z50,z5,z6]),(0,[z1,z2,z32,z3,z4,z40,z6])],[(0,[z1,z2,z3,z4,z5,z25,z6]),(0,[z7,z1,z104,z2,z4,z5,z6]),(0,[z1,z625,z2,z4,z5,z6,z29]),(0,[z1,z2,z45,z4,z70,z5,z6]),(0,[z1,z2,z4,z5,z17,z298,z6]),(0,[z1,z2,z3,z655,z4,z5,z6])],[(0,[z66,z1,z2,z315,z4,z5,z6]),(0,[z24,z1,z2,z4,z5,z17,z6]),(0,[z1,z2,z4,z5,z90,z57,z6]),(0,[z282,z1,z2,z3,z4,z5,z6]),(0,[z338,z1,z2,z3,z4,z5,z6]),(0,[z656,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z298,z6]),(0,[z7,z1,z2,z4,z5,z298,z6])]],
   [[(0,[z1,z2,z16,z4,z331,z5,z6]),(0,[z1,z2,z16,z4,z5,z6,z414]),(1,[z1,z2,z4,z302,z5,z6]),(0,[z64,z1,z2,z3,z4,z19,z6]),(0,[z1,z2,z3,z4,z5,z6,z657]),(0,[z1,z2,z3,z4,z658,z5,z6])],[(0,[z1,z2,z3,z659,z4,z5,z6]),(0,[z110,z1,z2,z4,z70,z5,z6])],[(0,[z2,z3,z4,z19,z5,z44,z6]),(0,[z1,z2,z123,z3,z4,z5,z6]),(0,[z75,z1,z56,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z660]),(0,[z1,z2,z8,z4,z5,z6,z11])],[(0,[z1,z2,z3,z18,z4,z44,z6]),(0,[z1,z2,z661,z3,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z29])],[(0,[z1,z2,z662,z3,z4,z5,z6]),(0,[z663,z1,z2,z3,z4,z5,z6]),(0,[z152,z64,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z664]),(0,[z1,z2,z3,z665,z4,z5,z6])],[(0,[z1,z2,z3,z4,z433,z5,z6]),(1,[z1,z2,z4,z5,z314,z6])],[(0,[z53,z2,z3,z79,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z6,z108]),(0,[z1,z2,z4,z76,z5,z17,z6])],[(0,[z1,z2,z78,z16,z4,z5,z6]),(0,[z1,z2,z47,z4,z5,z6,z125]),(0,[z666,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z621,z5,z6])],[(0,[z1,z2,z16,z4,z81,z5,z6]),(0,[z1,z2,z3,z4,z391,z5,z6]),(0,[z1,z2,z3,z4,z5,z667,z6])],[(0,[z64,z1,z2,z3,z18,z5,z6])],[(0,[z1,z97,z2,z16,z4,z5,z6]),(0,[z143,z1,z2,z4,z5,z17,z6]),(0,[z1,z3,z4,z5,z138,z298,z6])],[(0,[z1,z668,z2,z3,z4,z5,z6]),(0,[z1,z27,z3,z4,z5,z298,z6]),(0,[z1,z2,z48,z4,z5,z17,z6]),(0,[z1,z2,z579,z3,z4,z5,z6]),(0,[z1,z2,z84,z3,z4,z5,z6])],[(0,[z26,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z47,z4,z23,z5,z6]),(0,[z1,z2,z3,z669,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z670,z6])],[(0,[z671,z1,z2,z3,z4,z5,z6]),(0,[z152,z24,z1,z3,z4,z5,z6]),(0,[z1,z2,z16,z79,z4,z5,z6]),(0,[z237,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z183,z4,z5,z102,z6])],[(0,[z1,z625,z2,z3,z4,z5,z6]),(1,[z1,z2,z328,z4,z5,z6]),(0,[z0,z1,z3,z4,z20,z5,z6]),(0,[z1,z2,z4,z20,z70,z5,z6]),(0,[z1,z2,z32,z3,z4,z5,z6])],[(0,[z75,z1,z2,z3,z4,z5,z29]),(0,[z1,z2,z371,z4,z20,z5,z6])]],
   [[(0,[z1,z2,z101,z4,z5,z17,z6]),(0,[z0,z1,z2,z3,z23,z5,z6]),(0,[z486,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z672,z5,z6])],[(0,[z1,z2,z16,z50,z4,z5,z6]),(0,[z7,z1,z2,z47,z4,z5,z6]),(0,[z14,z143,z2,z3,z4,z5,z6]),(0,[z53,z1,z2,z3,z99,z5,z6]),(0,[z1,z2,z3,z4,z19,z138,z6]),(0,[z110,z1,z2,z3,z33,z5,z6]),(0,[z1,z2,z241,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z44,z6]),(0,[z1,z375,z2,z3,z4,z5,z6])],[(0,[z24,z1,z3,z4,z5,z298,z6]),(0,[z0,z1,z2,z47,z4,z5,z6]),(0,[z53,z1,z2,z3,z4,z345,z6])],[(0,[z60,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z342,z4,z5,z6]),(0,[z152,z1,z27,z3,z4,z5,z6]),(0,[z1,z2,z8,z3,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z248,z6])],[(0,[z1,z2,z3,z4,z5,z673,z6]),(1,[z1,z447,z3,z4,z5,z6])],[(0,[z1,z97,z2,z4,z70,z5,z6])],[(0,[z1,z2,z3,z4,z5,z41,z57]),(0,[z110,z1,z2,z48,z4,z5,z6]),(0,[z463,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z674]),(0,[z28,z1,z2,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z675,z5,z6])],[(1,[z75,z1,z3,z4,z5,z168]),(0,[z676,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z677,z4,z5,z6]),(0,[z1,z2,z3,z23,z5,z6,z11])],[],[(0,[z36,z1,z96,z3,z4,z5,z6])],[(0,[z366,z1,z2,z3,z4,z5,z6]),(0,[z678,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z364,z6,z11]),(0,[z1,z2,z4,z5,z102,z314,z6])],[(1,[z1,z2,z272,z3,z4,z5]),(0,[z1,z2,z3,z4,z679,z5,z6]),(0,[z1,z2,z471,z8,z4,z5,z6]),(1,[z1,z2,z3,z4,z239,z6])],[(0,[z680,z1,z2,z3,z4,z5,z6]),(0,[z1,z550,z2,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z681,z6])],[(0,[z1,z2,z3,z4,z5,z682,z6]),(0,[z1,z2,z3,z4,z406,z5,z44])]],
   [[(0,[z52,z1,z2,z47,z4,z5,z6]),(0,[z68,z1,z2,z3,z4,z44,z6]),(0,[z1,z2,z683,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z684,z6]),(0,[z1,z2,z4,z413,z70,z5,z6])],[(0,[z152,z1,z2,z16,z4,z5,z6]),(0,[z1,z2,z3,z101,z4,z5,z6]),(0,[z7,z1,z2,z101,z4,z5,z6]),(1,[z1,z2,z520,z4,z5,z6])],[(0,[z1,z2,z647,z3,z4,z5,z6]),(0,[z62,z1,z2,z47,z4,z5,z6]),(0,[z1,z2,z54,z3,z4,z5,z6]),(0,[z1,z2,z4,z70,z70,z5,z6])],[(0,[z53,z1,z2,z3,z23,z5,z6]),(1,[z1,z2,z3,z5,z327,z6]),(0,[z1,z2,z4,z70,z5,z285,z6]),(0,[z685,z1,z2,z3,z4,z5,z6]),(0,[z474,z1,z2,z3,z4,z5,z6])],[(0,[z66,z1,z2,z4,z5,z17,z6]),(0,[z686,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z67,z4,z5,z44,z6]),(0,[z1,z2,z3,z4,z5,z687,z6])],[(0,[z461,z1,z2,z3,z4,z5,z6]),(0,[z1,z56,z2,z3,z4,z5,z168])],[(0,[z53,z1,z2,z47,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z6,z290]),(0,[z7,z1,z646,z2,z4,z5,z6])],[(1,[z1,z2,z343,z3,z4,z5]),(0,[z623,z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z4,z23,z5,z17,z6]),(0,[z1,z2,z4,z5,z250,z180,z6])],[(0,[z7,z1,z2,z46,z4,z5,z6]),(0,[z1,z2,z343,z3,z101,z4,z5]),(0,[z1,z3,z45,z4,z5,z298,z6]),(0,[z1,z2,z3,z4,z688,z5,z6]),(0,[z38,z1,z2,z8,z4,z5,z6]),(1,[z1,z2,z292,z4,z5,z6])],[(1,[z1,z2,z69,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z57,z6]),(0,[z1,z2,z4,z5,z17,z6,z11]),(0,[z1,z2,z32,z3,z4,z102,z6])],[(0,[z1,z2,z79,z4,z5,z17,z6]),(0,[z1,z2,z8,z4,z5,z44,z6]),(0,[z1,z2,z4,z5,z17,z6,z29]),(0,[z75,z38,z1,z2,z3,z4,z5])],[(1,[z1,z2,z315,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6,z11]),(0,[z1,z2,z3,z4,z5,z6,z11])],[(0,[z1,z2,z3,z4,z5,z6,z29]),(0,[z7,z1,z2,z4,z5,z6,z29]),(0,[z395,z1,z2,z3,z4,z5,z6]),(0,[z152,z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z5,z689,z6])],[(0,[z690,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z65,z3,z4,z70,z6])],[]],
   [[(1,[z1,z2,z382,z4,z5,z6]),(0,[z1,z2,z3,z4,z691,z5,z6]),(0,[z36,z1,z2,z4,z5,z17,z6])],[],[(0,[z55,z1,z2,z47,z4,z5,z6]),(0,[z1,z2,z3,z692,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z693,z6]),(0,[z75,z1,z2,z3,z4,z40,z5]),(0,[z1,z2,z417,z3,z4,z5,z6]),(1,[z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z3,z694,z4,z5,z6])],[(1,[z75,z7,z1,z2,z4,z5]),(0,[z64,z38,z1,z2,z3,z5,z6])],[(0,[z695,z1,z2,z3,z4,z5,z6]),(0,[z696,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z8,z45,z4,z5,z6])],[(0,[z697,z1,z2,z3,z4,z5,z6]),(0,[z68,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z19,z5,z6]),(0,[z1,z96,z2,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z698])],[(0,[z1,z2,z3,z4,z5,z6,z699]),(0,[z1,z2,z665,z4,z5,z17,z6])],[(0,[z55,z1,z2,z3,z4,z102,z6])],[(0,[z66,z1,z3,z4,z5,z298,z6]),(0,[z700,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z47,z4,z115,z5,z6]),(0,[z143,z1,z2,z3,z4,z5,z29]),(0,[z7,z110,z1,z2,z4,z5,z6]),(0,[z64,z1,z2,z4,z5,z17,z6]),(0,[z1,z701,z2,z3,z4,z5,z6])],[(1,[z1,z2,z390,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z702,z6]),(0,[z1,z2,z65,z4,z5,z17,z6])],[(0,[z1,z2,z3,z4,z703,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z704])],[(0,[z1,z2,z33,z4,z70,z5,z6]),(0,[z705,z1,z2,z3,z4,z5,z6]),(0,[z1,z706,z2,z3,z4,z5,z6])],[(0,[z410,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z2,z37,z4,z81,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z108]),(0,[z1,z2,z3,z4,z5,z248,z6]),(0,[z7,z1,z2,z4,z5,z248,z6]),(0,[z7,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z47,z4,z20,z5,z6]),(0,[z110,z1,z2,z8,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z707,z4,z5,z6]),(0,[z113,z55,z3,z4,z5,z6]),(0,[z68,z2,z372,z4,z19,z6])],[(0,[z1,z2,z708,z4,z5,z6]),(0,[z1,z2,z8,z343,z4,z5]),(0,[z1,z2,z709,z4,z5,z6]),(0,[z1,z2,z4,z710,z5,z6])],[(0,[z1,z2,z711,z4,z5,z6]),(0,[z64,z1,z2,z316,z4,z6]),(0,[z1,z2,z712,z4,z5,z6]),(0,[z1,z2,z4,z5,z262,z17])],[(0,[z1,z2,z713,z4,z5,z6]),(0,[z714,z1,z2,z3,z5,z6])],[(0,[z1,z2,z16,z4,z335,z6]),(0,[z1,z2,z16,z5,z715,z6]),(0,[z1,z716,z3,z4,z5,z6]),(0,[z1,z2,z717,z4,z5,z6]),(0,[z0,z3,z533,z20,z5,z6])],[(0,[z0,z1,z47,z20,z5,z6]),(0,[z68,z2,z171,z4,z19,z6]),(0,[z1,z2,z718,z4,z5,z6])],[(0,[z14,z2,z3,z396,z5,z6]),(0,[z695,z1,z2,z8,z4,z6]),(0,[z1,z2,z3,z4,z406,z5]),(0,[z7,z1,z2,z4,z406,z5]),(0,[z1,z3,z5,z381,z6,z186]),(0,[z1,z2,z343,z69,z4,z5]),(0,[z157,z1,z2,z3,z40,z6])],[(0,[z1,z2,z3,z4,z5,z719]),(0,[z373,z2,z3,z4,z5,z190]),(0,[z1,z2,z5,z327,z17,z6]),(0,[z2,z371,z4,z533,z5,z6]),(0,[z1,z2,z8,z4,z307,z6]),(0,[z1,z2,z441,z720,z4,z5]),(0,[z2,z3,z4,z5,z721,z6]),(0,[z1,z2,z39,z18,z4,z6])],[(0,[z1,z722,z3,z4,z5,z6]),(0,[z410,z1,z3,z4,z5,z6])],[(0,[z1,z2,z54,z4,z5,z6]),(0,[z1,z2,z16,z4,z345,z6]),(0,[z2,z4,z433,z19,z5,z6]),(0,[z87,z1,z4,z5,z17,z6]),(0,[z1,z2,z723,z4,z5,z6]),(0,[z1,z2,z32,z4,z70,z102])],[(0,[z1,z2,z724,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z25]),(0,[z373,z2,z3,z4,z5,z6]),(0,[z1,z2,z725,z4,z5,z6]),(0,[z1,z2,z4,z70,z320,z5]),(1,[z1,z2,z726,z5,z6]),(0,[z1,z2,z4,z5,z727,z6])],[(0,[z1,z2,z4,z5,z728,z6]),(0,[z1,z2,z4,z5,z729,z6]),(0,[z395,z7,z1,z2,z4,z5])],[(0,[z1,z2,z415,z4,z5,z6]),(0,[z211,z2,z16,z4,z5,z6]),(0,[z1,z2,z107,z33,z5,z6]),(0,[z1,z2,z3,z4,z5,z190]),(0,[z7,z1,z2,z4,z5,z190]),(0,[z2,z4,z70,z5,z236,z6])],[(0,[z1,z2,z4,z730,z5,z6]),(0,[z1,z2,z4,z5,z17,z559]),(0,[z1,z2,z408,z4,z320,z5]),(0,[z1,z2,z4,z70,z731,z6]),(0,[z1,z732,z3,z4,z5,z6])],[(0,[z1,z2,z417,z4,z5,z6]),(0,[z1,z2,z32,z241,z4,z102])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z733,z6]),(0,[z1,z2,z3,z4,z5,z734]),(0,[z1,z2,z8,z4,z5,z95]),(0,[z1,z16,z4,z5,z6,z10]),(0,[z1,z2,z735,z4,z5,z6]),(0,[z1,z2,z3,z4,z736,z6]),(0,[z1,z2,z737,z4,z5,z6]),(0,[z1,z2,z738,z4,z5,z6])]],
   [[(0,[z1,z2,z4,z70,z335,z6]),(0,[z64,z1,z2,z70,z180,z6]),(0,[z1,z2,z32,z4,z5,z285])],[(0,[z113,z1,z16,z4,z5,z6]),(0,[z1,z2,z4,z267,z44,z6]),(0,[z739,z1,z47,z4,z5,z6]),(0,[z1,z2,z3,z740,z5,z6]),(0,[z741,z1,z2,z4,z406,z5]),(0,[z7,z1,z2,z4,z5,z197]),(1,[z742,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z285,z17]),(0,[z1,z3,z50,z5,z10,z11])],[(0,[z1,z2,z16,z4,z364,z6]),(0,[z1,z2,z3,z510,z5,z11])],[(0,[z1,z2,z4,z5,z6,z743]),(0,[z55,z3,z4,z43,z44,z6]),(0,[z1,z4,z5,z293,z6,z186]),(0,[z1,z2,z744,z4,z5,z6]),(0,[z1,z2,z4,z5,z745,z6])],[(0,[z1,z2,z746,z4,z5,z6]),(0,[z143,z2,z47,z4,z5,z29]),(0,[z1,z2,z4,z747,z5,z6]),(0,[z1,z2,z33,z554,z5,z6]),(0,[z1,z219,z37,z4,z5,z6]),(0,[z1,z2,z748,z507,z4,z5])],[(0,[z1,z2,z4,z70,z345,z6]),(0,[z2,z3,z4,z5,z57,z135]),(0,[z7,z1,z2,z409,z4,z5]),(0,[z1,z2,z50,z70,z5,z11]),(0,[z1,z2,z4,z5,z749,z6]),(0,[z750,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z158,z17,z6]),(0,[z1,z2,z47,z751,z5,z6])],[(0,[z1,z2,z390,z4,z5,z95]),(0,[z1,z2,z4,z752,z5,z6]),(0,[z225,z2,z16,z4,z5,z6]),(0,[z55,z311,z2,z3,z44,z6])],[(0,[z52,z2,z753,z4,z5,z6]),(0,[z157,z1,z2,z3,z5,z6]),(0,[z1,z2,z272,z754,z4,z5]),(0,[z7,z1,z2,z4,z5,z321]),(0,[z7,z755,z2,z4,z5,z6])],[(0,[z1,z2,z316,z4,z248,z6]),(0,[z1,z2,z756,z4,z5,z6]),(0,[z1,z96,z86,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z245]),(0,[z1,z2,z4,z5,z757,z6]),(0,[z1,z2,z4,z758,z5,z6])],[(0,[z7,z1,z232,z2,z4,z5]),(0,[z1,z2,z3,z4,z5,z759]),(0,[z1,z2,z4,z760,z5,z6]),(0,[z1,z2,z4,z5,z761,z6]),(0,[z1,z762,z2,z4,z5,z6]),(0,[z741,z1,z2,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z310])],[(0,[z1,z2,z763,z4,z5,z6]),(0,[z1,z156,z16,z4,z5,z6]),(0,[z1,z3,z4,z5,z764,z6]),(0,[z1,z2,z4,z765,z5,z6]),(0,[z1,z2,z4,z766,z5,z6]),(0,[z1,z2,z767,z4,z5,z6]),(0,[z373,z263,z2,z4,z5,z6])],[(0,[z1,z2,z768,z4,z5,z6]),(0,[z1,z2,z3,z4,z769,z6]),(0,[z1,z2,z4,z391,z5,z6]),(0,[z60,z1,z2,z4,z5,z6]),(0,[z55,z2,z16,z4,z44,z6]),(0,[z1,z2,z3,z320,z5,z273]),(0,[z1,z8,z770,z4,z5,z6])],[(0,[z771,z1,z2,z4,z5,z6]),(0,[z113,z1,z4,z70,z5,z6]),(0,[z1,z2,z4,z88,z293,z6]),(0,[z1,z2,z507,z4,z70,z5]),(0,[z1,z2,z3,z4,z5,z772]),(0,[z64,z1,z2,z8,z502,z6])],[(0,[z1,z2,z3,z4,z773,z6]),(0,[z1,z2,z3,z4,z774,z6]),(0,[z1,z2,z4,z775,z5,z6]),(0,[z14,z2,z3,z35,z5,z6]),(0,[z1,z2,z4,z70,z364,z6]),(0,[z7,z1,z2,z4,z776,z6]),(0,[z1,z2,z3,z4,z776,z6]),(1,[z1,z2,z4,z5,z777])],[(0,[z1,z2,z3,z778,z5,z6]),(0,[z1,z2,z4,z5,z779,z6]),(0,[z1,z2,z780,z4,z5,z6]),(0,[z1,z2,z781,z4,z5,z6]),(0,[z461,z2,z4,z5,z6,z80]),(0,[z1,z782,z2,z4,z5,z6])]],
   [[(0,[z373,z2,z47,z4,z5,z6]),(0,[z2,z415,z4,z19,z5,z6]),(0,[z1,z2,z783,z4,z5,z6]),(0,[z1,z2,z720,z4,z5,z6])],[(0,[z1,z2,z360,z4,z70,z6]),(0,[z1,z89,z101,z4,z5,z6]),(0,[z1,z3,z4,z5,z784,z168]),(0,[z1,z2,z785,z4,z5,z6]),(0,[z38,z1,z2,z175,z5,z41]),(0,[z1,z2,z786,z4,z5,z6])],[(0,[z24,z104,z390,z4,z5,z6]),(0,[z1,z2,z32,z8,z4,z102])],[(0,[z1,z2,z3,z4,z5,z787]),(0,[z1,z2,z4,z788,z340,z6]),(0,[z1,z2,z4,z70,z15,z6]),(0,[z1,z2,z8,z4,z5,z262]),(0,[z304,z2,z4,z5,z90,z6]),(0,[z1,z2,z789,z4,z5,z6])],[(0,[z1,z16,z4,z5,z6,z790]),(0,[z0,z1,z272,z3,z20,z5]),(0,[z474,z1,z2,z5,z17,z6]),(0,[z1,z2,z791,z4,z5,z6])],[(0,[z1,z2,z792,z4,z5,z6])],[(0,[z1,z2,z4,z793,z5,z6]),(0,[z1,z3,z794,z20,z5,z6]),(0,[z373,z2,z3,z50,z5,z11])],[(0,[z795,z1,z2,z16,z5,z6]),(0,[z796,z1,z2,z4,z5,z6]),(0,[z1,z156,z4,z70,z5,z6])],[(0,[z1,z2,z3,z797,z335,z6])],[(0,[z1,z2,z3,z4,z5,z798]),(0,[z1,z2,z16,z4,z5,z133]),(0,[z799,z1,z3,z4,z5,z6])],[(0,[z800,z1,z3,z4,z5,z6]),(0,[z1,z2,z4,z345,z17,z6]),(0,[z1,z3,z4,z794,z5,z6]),(0,[z2,z801,z4,z5,z236,z6])],[(0,[z1,z2,z16,z4,z802,z6]),(0,[z803,z1,z2,z4,z5,z245]),(0,[z1,z2,z804,z4,z5,z6]),(0,[z540,z1,z37,z4,z5,z6]),(0,[z1,z646,z37,z4,z5,z6]),(0,[z1,z2,z805,z4,z5,z6]),(0,[z1,z97,z3,z5,z174,z6]),(0,[z1,z2,z806,z4,z5,z6]),(0,[z1,z2,z807,z4,z5,z6])],[(0,[z311,z1,z2,z3,z406,z5]),(0,[z366,z1,z96,z2,z4,z5]),(0,[z36,z1,z4,z679,z5,z6]),(0,[z1,z32,z156,z3,z4,z102])],[(0,[z1,z2,z296,z4,z248,z6]),(0,[z1,z2,z4,z5,z285,z108]),(0,[z386,z375,z2,z4,z5,z6]),(0,[z1,z2,z808,z4,z5,z6])],[(0,[z1,z2,z3,z4,z809,z6]),(0,[z412,z2,z47,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z810]),(0,[z1,z2,z811,z4,z5,z6])],[(0,[z1,z2,z4,z5,z17,z95]),(0,[z486,z2,z812,z4,z5,z6]),(0,[z157,z1,z27,z2,z3,z6]),(0,[z1,z3,z4,z5,z6,z813]),(0,[z1,z2,z32,z4,z102,z17]),(0,[z1,z2,z814,z4,z5,z6])]],
   [[(0,[z1,z2,z4,z5,z90,z6]),(0,[z1,z2,z316,z4,z44,z6]),(0,[z1,z2,z3,z4,z40,z542]),(0,[z1,z2,z4,z5,z815,z6])],[(0,[z1,z2,z3,z4,z816,z95]),(0,[z1,z2,z3,z4,z817,z6]),(0,[z87,z7,z1,z4,z5,z6])],[(0,[z1,z2,z818,z3,z4,z5]),(0,[z1,z819,z2,z4,z5,z6]),(0,[z1,z2,z3,z161,z5,z11]),(0,[z28,z2,z4,z5,z17,z57]),(0,[z486,z7,z2,z4,z5,z6]),(0,[z1,z2,z32,z3,z5,z458])],[(0,[z143,z2,z275,z4,z5,z29]),(0,[z1,z2,z4,z5,z820,z6]),(0,[z152,z1,z3,z4,z320,z138])],[(0,[z1,z2,z3,z4,z405,z6]),(0,[z1,z2,z4,z821,z5,z6]),(0,[z7,z1,z2,z4,z405,z6]),(0,[z1,z2,z3,z4,z822,z6]),(0,[z700,z1,z2,z8,z4,z6]),(0,[z254,z1,z2,z166,z4,z6]),(0,[z412,z2,z3,z4,z102,z6]),(0,[z2,z3,z4,z5,z6,z823])],[(0,[z2,z607,z47,z4,z5,z6]),(0,[z311,z1,z2,z3,z5,z6]),(0,[z1,z2,z824,z4,z5,z6]),(0,[z1,z825,z3,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z133]),(0,[z1,z2,z3,z18,z23,z262])],[(0,[z1,z2,z826,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z827]),(0,[z1,z2,z33,z726,z5,z6]),(0,[z64,z1,z2,z250,z180,z6])],[(0,[z2,z47,z4,z533,z5,z6]),(0,[z1,z2,z828,z4,z5,z6]),(0,[z2,z4,z829,z5,z236,z6]),(0,[z75,z1,z156,z3,z4,z5]),(0,[z830,z1,z3,z4,z5,z6])],[(0,[z1,z2,z831,z3,z5,z6]),(0,[z143,z2,z16,z4,z5,z29]),(0,[z1,z2,z4,z832,z5,z6])],[(0,[z1,z2,z746,z4,z405,z6]),(0,[z1,z2,z165,z47,z4,z5]),(0,[z1,z2,z3,z4,z5,z833]),(0,[z2,z408,z4,z5,z236,z6])],[(0,[z1,z2,z834,z3,z4,z405]),(0,[z24,z104,z4,z5,z17,z6]),(0,[z143,z375,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z835,z6]),(0,[z1,z2,z441,z3,z4,z5]),(0,[z1,z56,z8,z4,z5,z298]),(0,[z1,z2,z4,z5,z836,z6])],[(1,[z2,z753,z4,z5,z6]),(0,[z1,z2,z3,z4,z837,z345]),(0,[z1,z2,z838,z4,z5,z6]),(0,[z1,z2,z65,z4,z256,z6])],[(0,[z1,z2,z839,z16,z4,z6]),(0,[z304,z2,z16,z4,z5,z6]),(0,[z1,z2,z840,z4,z5,z6]),(0,[z1,z2,z841,z4,z5,z6]),(0,[z0,z1,z3,z794,z5,z6]),(0,[z1,z2,z842,z4,z5,z6]),(0,[z1,z2,z843,z4,z5,z6]),(0,[z1,z3,z4,z5,z298,z784]),(0,[z1,z3,z4,z239,z6,z10])],[(0,[z656,z2,z3,z4,z5,z57]),(0,[z75,z1,z3,z130,z4,z5]),(0,[z1,z2,z844,z4,z5,z6]),(0,[z1,z2,z3,z4,z845,z6])],[],[(0,[z1,z2,z846,z4,z5,z6]),(0,[z1,z2,z16,z4,z40,z125]),(0,[z53,z2,z3,z5,z536,z6])]],
   [[(0,[z1,z2,z16,z4,z406,z5]),(0,[z1,z847,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z848]),(0,[z1,z2,z4,z335,z17,z6]),(0,[z742,z2,z4,z40,z5,z6]),(0,[z1,z2,z3,z4,z102,z845])],[(0,[z1,z2,z4,z5,z849,z95]),(0,[z75,z7,z1,z27,z4,z5]),(0,[z1,z2,z4,z239,z17,z6])],[(0,[z1,z722,z16,z4,z5,z6]),(0,[z410,z1,z16,z4,z5,z6]),(0,[z64,z1,z2,z47,z180,z6]),(1,[z2,z3,z4,z5,z787]),(0,[z1,z2,z4,z5,z850,z6]),(0,[z1,z2,z18,z256,z23,z6])],[(0,[z1,z2,z3,z751,z5,z6]),(0,[z851,z1,z2,z4,z5,z6]),(0,[z1,z2,z441,z408,z4,z5])],[(0,[z1,z3,z4,z5,z298,z95]),(0,[z1,z2,z275,z4,z5,z6])],[(0,[z52,z2,z16,z4,z5,z6]),(0,[z14,z2,z8,z99,z5,z6]),(0,[z7,z1,z2,z4,z5,z702]),(0,[z1,z2,z272,z4,z70,z5]),(0,[z1,z2,z3,z852,z4,z6]),(0,[z853,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z17,z777]),(0,[z1,z2,z4,z5,z854,z6])],[(0,[z1,z2,z16,z4,z5,z190]),(0,[z1,z2,z855,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z856])],[(0,[z1,z2,z67,z5,z327,z6]),(0,[z1,z3,z4,z5,z298,z600])],[(0,[z1,z2,z8,z4,z5,z25]),(0,[z1,z165,z3,z4,z5,z43]),(0,[z1,z2,z365,z101,z4,z6]),(0,[z1,z2,z69,z4,z340,z6]),(0,[z1,z8,z156,z4,z5,z6])],[(0,[z1,z2,z16,z4,z5,z6]),(0,[z24,z104,z3,z4,z5,z95]),(0,[z104,z3,z4,z563,z5,z6]),(0,[z1,z2,z8,z4,z169,z6]),(0,[z344,z2,z47,z4,z5,z6]),(0,[z1,z96,z857,z4,z5,z6]),(0,[z2,z4,z533,z70,z5,z6]),(0,[z412,z2,z3,z4,z40,z6]),(0,[z1,z2,z4,z5,z6,z858]),(0,[z1,z56,z3,z4,z5,z784]),(0,[z7,z1,z2,z32,z4,z102])],[(0,[z1,z2,z47,z4,z405,z6]),(0,[z28,z2,z415,z4,z5,z6]),(0,[z859,z1,z2,z4,z239,z6]),(0,[z1,z2,z32,z3,z4,z845])],[(0,[z1,z2,z860,z3,z4,z6]),(0,[z2,z171,z415,z4,z5,z6]),(0,[z2,z3,z861,z99,z5,z6]),(0,[z152,z412,z3,z4,z138,z6]),(0,[z1,z2,z8,z4,z731,z6]),(0,[z142,z2,z4,z433,z5,z6]),(0,[z1,z2,z4,z70,z40,z125])],[(0,[z1,z2,z3,z4,z5,z862]),(0,[z1,z2,z4,z70,z406,z5]),(0,[z1,z2,z3,z863,z5,z6]),(0,[z1,z2,z161,z70,z5,z6]),(0,[z1,z2,z3,z4,z864,z5]),(0,[z1,z2,z3,z4,z865,z5])],[(0,[z477,z1,z2,z4,z5,z285])],[(0,[z1,z2,z866,z16,z4,z5]),(0,[z1,z2,z47,z5,z273,z6]),(0,[z311,z1,z3,z5,z43,z6]),(0,[z410,z1,z4,z70,z5,z6]),(0,[z867,z1,z2,z4,z5,z6]),(0,[z64,z1,z2,z84,z180,z6]),(0,[z1,z2,z32,z3,z102,z458])],[(0,[z75,z1,z3,z4,z405,z6]),(0,[z1,z16,z4,z5,z6,z186]),(0,[z1,z2,z868,z4,z5,z6]),(0,[z2,z3,z4,z19,z869,z6]),(0,[z1,z2,z343,z4,z70,z5]),(0,[z1,z2,z365,z37,z4,z6])]],
   [[(0,[z1,z2,z47,z507,z4,z5]),(0,[z143,z2,z3,z4,z88,z29]),(0,[z1,z2,z371,z507,z4,z5]),(0,[z1,z2,z870,z4,z5,z6]),(0,[z1,z2,z48,z547,z5,z6]),(0,[z1,z2,z8,z18,z4,z6]),(0,[z1,z2,z871,z4,z5,z6]),(0,[z1,z2,z4,z872,z5,z6]),(0,[z7,z873,z2,z4,z5,z6])],[(0,[z1,z2,z874,z4,z5,z6]),(0,[z1,z2,z875,z4,z5,z6]),(0,[z1,z2,z4,z876,z5,z6]),(0,[z1,z2,z4,z267,z19,z6]),(0,[z877,z1,z2,z4,z5,z6]),(0,[z1,z2,z878,z4,z5,z6]),(0,[z1,z2,z3,z5,z879,z6]),(0,[z1,z2,z8,z4,z340,z6]),(0,[z1,z2,z880,z3,z4,z5])],[(0,[z1,z2,z881,z4,z5,z6]),(0,[z685,z2,z16,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z190]),(0,[z75,z7,z1,z4,z5,z168])],[(0,[z1,z2,z4,z882,z5,z6]),(0,[z2,z3,z4,z5,z883,z6]),(0,[z1,z732,z4,z70,z5,z6])],[(0,[z1,z2,z4,z884,z5,z6]),(1,[z1,z3,z794,z5,z6]),(0,[z1,z2,z4,z5,z885,z6])],[(0,[z1,z2,z4,z70,z5,z6]),(0,[z1,z2,z886,z4,z5,z6]),(0,[z1,z2,z8,z4,z691,z6]),(0,[z1,z2,z887,z4,z5,z6]),(0,[z75,z1,z441,z3,z4,z5]),(0,[z75,z1,z185,z4,z5,z168]),(0,[z1,z3,z4,z335,z298,z6]),(0,[z263,z1,z4,z5,z6,z10]),(0,[z1,z2,z3,z4,z40,z845])],[(0,[z888,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z889]),(0,[z1,z2,z890,z4,z5,z6]),(0,[z1,z2,z4,z5,z891,z6]),(0,[z254,z7,z1,z2,z4,z6]),(0,[z1,z2,z892,z4,z5,z6]),(0,[z38,z1,z2,z3,z435,z5])],[],[(0,[z66,z170,z3,z4,z5,z6]),(0,[z1,z2,z408,z4,z5,z6]),(0,[z1,z2,z893,z4,z5,z6])],[(0,[z1,z2,z16,z778,z5,z6]),(0,[z34,z2,z4,z5,z6,z80]),(0,[z504,z1,z56,z2,z4,z5]),(0,[z1,z2,z894,z4,z5,z6]),(0,[z1,z2,z365,z4,z17,z6])],[(0,[z64,z1,z2,z3,z201,z6]),(0,[z0,z1,z3,z507,z4,z5]),(0,[z2,z3,z4,z5,z895,z6]),(0,[z1,z2,z4,z896,z320,z5]),(0,[z1,z503,z4,z229,z5,z6])],[(0,[z412,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z897,z5,z6]),(0,[z1,z2,z3,z4,z898,z6]),(0,[z1,z2,z3,z4,z40,z432]),(0,[z1,z2,z4,z5,z899,z6])],[(0,[z14,z2,z3,z497,z5,z6]),(0,[z1,z2,z4,z900,z406,z5]),(0,[z0,z254,z1,z2,z3,z6]),(0,[z1,z2,z901,z4,z5,z6]),(0,[z1,z2,z3,z4,z902,z6]),(0,[z1,z903,z3,z4,z5,z6]),(0,[z410,z3,z4,z5,z6,z310]),(0,[z1,z2,z3,z694,z5,z41])],[(0,[z1,z2,z904,z4,z5,z6]),(0,[z1,z219,z401,z4,z5,z6]),(0,[z1,z2,z78,z4,z5,z17])],[(0,[z1,z2,z272,z8,z4,z5]),(0,[z38,z1,z2,z3,z5,z508])],[(0,[z1,z2,z753,z4,z5,z6]),(0,[z1,z2,z16,z4,z392,z6]),(0,[z143,z2,z3,z4,z5,z190]),(0,[z1,z2,z905,z4,z5,z6]),(0,[z1,z2,z3,z794,z5,z6]),(0,[z1,z2,z4,z906,z5,z6]),(0,[z1,z2,z907,z4,z5,z6])]],
   [[(0,[z1,z3,z4,z908,z5,z6]),(0,[z486,z2,z371,z4,z5,z6]),(0,[z1,z2,z5,z273,z17,z6]),(0,[z7,z1,z2,z4,z5,z615]),(0,[z1,z2,z3,z50,z5,z909])],[(0,[z66,z46,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z910,z6]),(0,[z375,z104,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z88,z6]),(0,[z1,z3,z4,z306,z6,z186]),(0,[z7,z1,z2,z4,z88,z6])],[(0,[z2,z911,z3,z4,z5,z6]),(0,[z1,z16,z4,z912,z5,z6]),(0,[z38,z1,z2,z5,z41,z17])],[(0,[z1,z532,z3,z4,z115,z6]),(0,[z1,z2,z33,z5,z460,z6])],[(0,[z1,z2,z913,z16,z4,z6]),(0,[z366,z1,z2,z16,z4,z5]),(0,[z495,z2,z47,z4,z5,z6]),(0,[z1,z2,z914,z4,z5,z6]),(0,[z915,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z392,z17,z6]),(0,[z1,z3,z4,z138,z648,z6]),(0,[z1,z2,z916,z4,z5,z6]),(0,[z7,z1,z56,z2,z4,z340]),(0,[z1,z2,z3,z4,z5,z917]),(0,[z1,z2,z918,z4,z5,z6])],[(0,[z1,z2,z16,z50,z5,z11]),(0,[z919,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z227,z6]),(0,[z7,z1,z2,z4,z227,z6]),(0,[z1,z2,z4,z900,z5,z6]),(0,[z1,z2,z920,z4,z5,z6]),(0,[z2,z921,z3,z4,z5,z6]),(0,[z1,z2,z32,z3,z4,z364]),(0,[z1,z2,z922,z4,z5,z6])],[(0,[z1,z2,z4,z923,z5,z6]),(0,[z1,z2,z16,z4,z924,z5]),(0,[z1,z2,z4,z70,z419,z6]),(0,[z925,z1,z3,z4,z5,z6]),(0,[z412,z3,z4,z115,z5,z6]),(0,[z1,z2,z3,z5,z909,z11])],[(0,[z254,z1,z2,z16,z4,z6]),(0,[z1,z926,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z845])],[(0,[z1,z2,z927,z4,z5,z6]),(0,[z1,z2,z4,z239,z148,z6])],[(0,[z1,z2,z4,z306,z17,z6]),(0,[z2,z441,z3,z4,z5,z236]),(0,[z110,z1,z2,z81,z5,z6]),(0,[z1,z2,z928,z4,z5,z6])],[(0,[z1,z2,z3,z929,z5,z6]),(0,[z254,z1,z2,z47,z4,z6]),(0,[z1,z3,z4,z5,z6,z930]),(0,[z254,z1,z2,z371,z4,z6])],[(0,[z66,z375,z2,z4,z5,z6]),(0,[z931,z1,z2,z3,z5,z6]),(0,[z1,z2,z316,z4,z391,z6]),(0,[z55,z2,z4,z70,z44,z6])],[(0,[z932,z1,z2,z3,z4,z6]),(0,[z0,z1,z16,z20,z5,z6]),(0,[z1,z2,z4,z227,z17,z6]),(0,[z113,z1,z4,z302,z5,z6]),(0,[z7,z1,z2,z165,z4,z5]),(0,[z1,z2,z3,z933,z5,z6]),(0,[z934,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z933,z5,z6])],[(0,[z60,z1,z2,z4,z5,z414]),(0,[z55,z2,z3,z4,z456,z6]),(0,[z87,z143,z3,z4,z5,z29]),(0,[z1,z2,z4,z935,z5,z6]),(0,[z7,z1,z2,z4,z5,z432]),(0,[z237,z1,z2,z4,z5,z369]),(0,[z936,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z18,z458,z6])],[(0,[z2,z3,z4,z5,z236,z6]),(0,[z113,z55,z3,z4,z44,z6]),(0,[z2,z3,z161,z5,z57,z6]),(0,[z1,z2,z8,z4,z440,z6]),(0,[z263,z1,z2,z4,z239,z6])],[(0,[z1,z2,z937,z4,z5,z6]),(0,[z68,z2,z3,z4,z19,z6]),(0,[z1,z2,z3,z4,z5,z938])]],
   [[(0,[z1,z2,z316,z4,z19,z6]),(0,[z281,z2,z47,z4,z5,z6]),(0,[z1,z2,z939,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z364])],[(0,[z1,z2,z940,z4,z5,z6]),(0,[z1,z2,z941,z4,z5,z6]),(0,[z1,z2,z942,z4,z5,z6])],[(0,[z143,z2,z3,z5,z381,z29]),(0,[z75,z1,z3,z4,z5,z402]),(0,[z943,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z69,z4,z5]),(0,[z1,z2,z365,z3,z4,z6])],[(0,[z113,z1,z3,z4,z115,z6]),(0,[z1,z944,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z945,z6]),(0,[z152,z1,z47,z4,z138,z6]),(0,[z2,z3,z4,z5,z57,z190]),(0,[z1,z2,z946,z4,z5,z6]),(0,[z2,z272,z3,z4,z533,z5]),(0,[z1,z2,z754,z4,z5,z6]),(0,[z1,z56,z69,z4,z5,z298])],[(0,[z75,z1,z2,z3,z4,z306]),(0,[z366,z1,z2,z48,z4,z5]),(0,[z1,z2,z8,z4,z703,z6]),(0,[z2,z3,z4,z320,z5,z236]),(0,[z1,z2,z441,z3,z4,z40]),(0,[z1,z2,z4,z947,z5,z6]),(0,[z1,z2,z4,z948,z5,z6])],[(0,[z104,z3,z4,z5,z534,z6]),(0,[z2,z47,z16,z4,z5,z6]),(0,[z38,z1,z2,z16,z5,z41]),(0,[z1,z2,z4,z5,z147,z29]),(0,[z2,z4,z105,z5,z236,z6]),(0,[z1,z2,z4,z949,z5,z6])],[(0,[z1,z27,z2,z316,z4,z6]),(0,[z329,z2,z16,z4,z5,z6]),(0,[z1,z2,z47,z4,z88,z6]),(0,[z286,z1,z2,z3,z4,z40])],[(0,[z64,z1,z2,z415,z4,z6])],[(0,[z950,z1,z2,z4,z5,z6]),(0,[z38,z1,z2,z47,z5,z41]),(0,[z0,z1,z3,z392,z20,z6])],[(0,[z309,z1,z2,z81,z5,z6]),(0,[z1,z2,z8,z4,z111,z6]),(0,[z1,z2,z84,z18,z4,z6])],[(0,[z1,z2,z47,z4,z227,z6]),(0,[z1,z2,z951,z3,z4,z5]),(0,[z1,z2,z3,z5,z273,z6]),(0,[z7,z1,z2,z5,z273,z6]),(0,[z623,z2,z4,z391,z5,z6])],[(0,[z2,z3,z4,z19,z430,z6]),(0,[z1,z2,z4,z5,z17,z245]),(0,[z68,z2,z4,z391,z19,z6]),(0,[z1,z2,z4,z5,z952,z6]),(0,[z953,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z364,z458,z6])],[(0,[z1,z97,z3,z45,z5,z6]),(0,[z1,z2,z3,z507,z4,z5]),(0,[z7,z1,z2,z507,z4,z5])],[(0,[z1,z2,z4,z954,z5,z6]),(0,[z955,z1,z2,z4,z5,z190]),(0,[z1,z2,z5,z381,z293,z6]),(0,[z1,z2,z956,z4,z5,z6])],[(0,[z1,z3,z4,z5,z957,z190]),(0,[z1,z2,z3,z5,z41,z139]),(0,[z1,z2,z4,z392,z958,z6]),(0,[z1,z2,z4,z5,z959,z6]),(0,[z1,z156,z241,z4,z5,z6])]],
   [[(0,[z412,z2,z3,z4,z405,z6]),(0,[z1,z2,z3,z4,z5,z960]),(0,[z1,z2,z47,z929,z5,z6]),(0,[z961,z1,z2,z3,z4,z5]),(0,[z1,z2,z962,z4,z5,z6]),(0,[z410,z1,z3,z4,z5,z57]),(0,[z1,z2,z963,z3,z4,z6]),(0,[z1,z2,z4,z5,z250,z6]),(0,[z1,z2,z964,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z965]),(0,[z1,z2,z8,z4,z428,z6]),(0,[z64,z1,z2,z3,z449,z6]),(0,[z1,z2,z4,z5,z966,z6])],[(0,[z1,z3,z4,z115,z405,z6]),(0,[z24,z104,z3,z4,z5,z25]),(0,[z1,z2,z4,z967,z5,z6]),(0,[z75,z1,z2,z185,z4,z5]),(0,[z1,z2,z968,z4,z5,z6])],[(0,[z1,z2,z969,z4,z5,z6]),(0,[z2,z683,z47,z4,z5,z6]),(0,[z1,z2,z3,z5,z381,z6]),(0,[z1,z2,z3,z4,z970,z6]),(0,[z7,z1,z2,z5,z381,z6]),(0,[z1,z2,z971,z4,z5,z6])],[(0,[z1,z2,z972,z3,z4,z6]),(0,[z1,z2,z3,z4,z973,z6]),(0,[z486,z2,z974,z4,z5,z6]),(0,[z1,z2,z3,z4,z975,z6]),(0,[z412,z2,z3,z5,z273,z6])],[(0,[z1,z2,z4,z5,z976,z6]),(0,[z68,z2,z47,z4,z19,z6]),(0,[z1,z625,z56,z2,z4,z5]),(0,[z1,z3,z45,z5,z6,z556]),(0,[z977,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z70,z608,z6]),(0,[z1,z2,z3,z18,z23,z133]),(0,[z1,z2,z32,z3,z4,z102])],[(0,[z2,z3,z4,z533,z5,z6]),(0,[z1,z2,z978,z4,z5,z6]),(0,[z157,z1,z2,z3,z44,z6]),(0,[z412,z2,z441,z3,z4,z5]),(0,[z577,z1,z646,z4,z5,z6])],[(0,[z1,z2,z4,z5,z979,z6]),(0,[z373,z2,z16,z4,z5,z6]),(0,[z1,z2,z47,z4,z980,z6]),(0,[z143,z2,z4,z70,z5,z29]),(0,[z2,z8,z4,z5,z236,z6]),(1,[z1,z2,z4,z731,z6]),(0,[z373,z2,z981,z4,z5,z6])],[(0,[z1,z2,z834,z3,z4,z5]),(0,[z1,z2,z69,z4,z335,z6]),(0,[z7,z1,z56,z4,z5,z298]),(0,[z1,z56,z2,z240,z4,z5]),(0,[z7,z1,z89,z2,z4,z5])],[(0,[z1,z2,z982,z4,z5,z6]),(0,[z1,z2,z983,z4,z5,z6]),(0,[z143,z2,z3,z4,z306,z29]),(0,[z75,z1,z3,z4,z5,z434]),(0,[z1,z2,z984,z4,z5,z6]),(0,[z1,z985,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z40,z125])],[(0,[z7,z1,z2,z4,z5,z361]),(0,[z1,z2,z441,z4,z105,z5]),(0,[z1,z2,z441,z4,z5,z17]),(0,[z237,z1,z2,z4,z118,z6]),(0,[z38,z1,z2,z70,z5,z41])],[(0,[z55,z2,z342,z4,z44,z6]),(0,[z1,z2,z986,z4,z5,z6]),(0,[z2,z3,z4,z5,z57,z787]),(0,[z1,z2,z8,z4,z476,z6]),(0,[z1,z2,z3,z4,z987,z6]),(0,[z1,z2,z8,z4,z320,z5]),(0,[z1,z2,z3,z18,z569,z6]),(0,[z1,z2,z4,z76,z6,z363]),(0,[z1,z2,z988,z4,z5,z6]),(0,[z373,z2,z3,z50,z5,z6]),(0,[z1,z2,z989,z4,z5,z6])],[(0,[z2,z47,z753,z4,z5,z6]),(0,[z1,z2,z990,z47,z4,z5]),(0,[z630,z2,z47,z4,z5,z6]),(0,[z1,z3,z4,z406,z5,z43]),(0,[z1,z2,z4,z5,z991,z6]),(0,[z254,z2,z3,z4,z533,z6]),(0,[z1,z2,z992,z4,z5,z6]),(0,[z1,z2,z981,z4,z5,z6]),(0,[z1,z2,z3,z640,z5,z11])],[(0,[z486,z2,z3,z4,z5,z6]),(0,[z75,z1,z3,z4,z5,z436]),(0,[z1,z2,z3,z50,z5,z190]),(0,[z1,z2,z39,z4,z5,z6]),(0,[z1,z2,z993,z4,z392,z6]),(0,[z1,z97,z45,z70,z5,z6]),(0,[z994,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z422,z4,z6])],[(0,[z1,z2,z4,z5,z995,z6]),(0,[z375,z2,z4,z5,z57,z6]),(0,[z7,z1,z2,z441,z4,z5]),(0,[z1,z2,z4,z5,z6,z996])],[(0,[z113,z1,z3,z5,z327,z6]),(0,[z1,z2,z4,z5,z997,z6]),(0,[z1,z2,z4,z5,z998,z6]),(0,[z1,z2,z999,z4,z5,z6]),(0,[z1,z4,z70,z5,z6,z10]),(0,[z1,z2,z4,z1000,z17,z6])]],
   [[(0,[z1,z2,z3,z327,z345,z6]),(0,[z1,z2,z65,z4,z70,z6])],[(0,[z1,z2,z1001,z4,z5,z6]),(0,[z1,z2,z1002,z4,z5,z6]),(0,[z1,z2,z1003,z4,z5,z6]),(0,[z1,z2,z1004,z4,z5,z6]),(0,[z1,z2,z1005,z4,z5,z6]),(0,[z1,z2,z8,z4,z335,z6]),(0,[z237,z742,z2,z4,z5,z6])],[(0,[z1,z2,z47,z4,z158,z6]),(0,[z1,z2,z4,z1006,z5,z6])],[(0,[z1,z2,z390,z4,z5,z25]),(0,[z1,z97,z47,z45,z5,z6]),(0,[z1,z56,z2,z3,z161,z5]),(0,[z2,z3,z4,z5,z6,z1007]),(0,[z1,z2,z4,z1008,z5,z6]),(0,[z373,z2,z4,z70,z5,z6])],[(0,[z1,z2,z1009,z4,z5,z6]),(0,[z1,z2,z47,z4,z239,z6]),(0,[z1,z2,z3,z161,z5,z190]),(0,[z1,z2,z382,z4,z345,z6]),(0,[z1010,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z920,z4,z5]),(0,[z1011,z7,z1,z2,z4,z6])],[(0,[z1,z2,z1012,z4,z5,z6]),(0,[z1,z2,z1013,z4,z5,z6]),(0,[z412,z2,z16,z4,z5,z6]),(0,[z1,z2,z47,z1014,z5,z6]),(0,[z1,z1015,z2,z4,z5,z6]),(0,[z87,z1,z625,z4,z5,z6])],[(0,[z1,z2,z8,z4,z345,z6])],[(0,[z1,z2,z1016,z4,z5,z6])],[(0,[z2,z16,z4,z5,z6,z310]),(0,[z2,z3,z79,z5,z6,z553]),(0,[z420,z7,z1,z2,z4,z5]),(0,[z1,z2,z4,z340,z17,z6]),(0,[z1,z1017,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1018,z6]),(0,[z1,z2,z47,z5,z381,z6]),(0,[z1,z2,z4,z5,z285,z6]),(0,[z1,z2,z4,z1019,z5,z6])],[(0,[z1,z2,z3,z5,z41,z190]),(0,[z1,z2,z3,z4,z306,z6]),(0,[z55,z2,z3,z4,z406,z44]),(0,[z7,z1,z2,z4,z306,z6]),(0,[z152,z412,z3,z4,z5,z6]),(0,[z412,z2,z1005,z4,z5,z6]),(0,[z1,z2,z1020,z4,z340,z6]),(0,[z1,z2,z4,z40,z118,z6]),(0,[z1,z2,z3,z50,z239,z11])],[(0,[z24,z3,z4,z5,z6,z445]),(0,[z1,z2,z16,z4,z88,z6]),(0,[z1,z2,z4,z302,z406,z5]),(0,[z2,z1021,z3,z4,z5,z6]),(0,[z1,z2,z4,z1022,z5,z6])],[(0,[z1,z2,z1023,z4,z5,z6]),(0,[z1,z2,z1024,z4,z5,z6]),(0,[z1,z2,z4,z5,z1025,z6]),(0,[z1,z2,z1026,z4,z5,z6]),(0,[z1027,z1,z2,z3,z4,z5]),(0,[z1,z2,z1028,z4,z5,z6]),(0,[z1,z2,z5,z1029,z17,z6])],[(0,[z504,z1,z2,z4,z5,z6]),(0,[z1,z2,z316,z4,z70,z6]),(0,[z1,z2,z4,z5,z1030,z6]),(0,[z1,z2,z3,z1031,z5,z6]),(0,[z1,z2,z1032,z4,z5,z6]),(0,[z1,z2,z1033,z4,z5,z6]),(0,[z1,z56,z4,z5,z17,z298]),(0,[z1,z2,z8,z4,z949,z6]),(0,[z1,z2,z665,z5,z6,z466]),(0,[z1,z2,z1034,z4,z5,z6]),(0,[z1,z2,z183,z5,z458,z6])],[(0,[z1,z2,z179,z4,z5,z6]),(0,[z1,z2,z1035,z4,z5,z6]),(0,[z113,z1,z8,z4,z5,z6]),(0,[z1,z2,z1036,z3,z4,z5]),(0,[z1,z156,z292,z4,z5,z6])],[(0,[z1,z2,z4,z5,z1037,z6]),(0,[z1,z2,z16,z4,z227,z6]),(0,[z1,z2,z4,z40,z5,z147]),(0,[z1,z2,z1038,z4,z5,z6]),(0,[z1,z96,z579,z4,z5,z6]),(0,[z2,z8,z4,z533,z5,z6]),(0,[z1,z2,z8,z4,z364,z6])]],
   [[(0,[z1,z2,z3,z4,z1039,z6]),(0,[z157,z1,z2,z16,z5,z6]),(0,[z1,z1040,z47,z4,z5,z6]),(0,[z1,z2,z3,z4,z837,z5]),(0,[z2,z1041,z4,z533,z5,z6]),(0,[z1,z2,z4,z5,z1042,z6]),(0,[z1043,z1,z2,z4,z5,z262])],[(0,[z152,z1,z3,z4,z138,z6]),(0,[z412,z2,z4,z70,z5,z6]),(0,[z1044,z1,z2,z3,z4,z6])],[(0,[z1,z47,z4,z5,z6,z10]),(0,[z1,z2,z4,z5,z1045,z6]),(0,[z1,z2,z47,z5,z458,z6]),(0,[z1,z2,z54,z4,z227,z6]),(0,[z1,z2,z1046,z4,z5,z6]),(0,[z38,z1,z2,z240,z5,z41])],[(0,[z1,z2,z1047,z4,z5,z6]),(0,[z486,z2,z47,z4,z5,z6]),(0,[z110,z1,z2,z195,z5,z6]),(0,[z55,z2,z3,z327,z44,z6]),(0,[z486,z2,z3,z4,z392,z6]),(0,[z110,z1,z2,z365,z4,z6]),(0,[z1,z2,z4,z5,z1048,z6]),(0,[z1,z2,z4,z70,z181,z6])],[(0,[z28,z2,z3,z4,z5,z787]),(0,[z412,z2,z408,z4,z5,z6]),(0,[z1049,z1,z2,z4,z5,z6]),(0,[z474,z1,z2,z3,z5,z6])],[(0,[z1050,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z896,z5,z6])],[(0,[z66,z75,z7,z1,z4,z5]),(0,[z1,z3,z5,z327,z43,z6]),(0,[z1051,z1,z2,z3,z4,z6]),(0,[z1,z2,z4,z5,z1052,z6])],[(0,[z1,z1053,z2,z4,z5,z6]),(0,[z1,z2,z1054,z4,z5,z6]),(0,[z0,z1,z20,z70,z5,z6]),(0,[z1,z2,z4,z70,z574,z6])],[(0,[z1,z2,z3,z18,z327,z6]),(0,[z1,z2,z4,z788,z5,z6]),(0,[z7,z1,z2,z365,z4,z6]),(0,[z7,z1,z4,z5,z6,z10])],[(0,[z55,z2,z8,z4,z44,z6]),(0,[z1,z2,z165,z67,z4,z5]),(0,[z1,z2,z8,z4,z392,z6]),(0,[z1,z2,z4,z5,z314,z6])],[(0,[z2,z16,z4,z5,z6,z445]),(0,[z366,z1,z2,z47,z4,z5]),(0,[z1,z2,z4,z5,z1055,z6])],[(0,[z1056,z1,z2,z4,z5,z25]),(0,[z1,z2,z4,z5,z17,z25]),(0,[z1,z2,z4,z406,z5,z17])],[(0,[z1,z2,z3,z4,z5,z1057]),(0,[z1,z2,z165,z4,z70,z5]),(0,[z1,z56,z3,z4,z5,z186]),(0,[z7,z1,z2,z4,z5,z689]),(0,[z7,z1,z605,z2,z4,z5])],[(0,[z1,z2,z1058,z4,z5,z6]),(0,[z1,z2,z47,z161,z5,z6]),(0,[z1,z2,z204,z270,z5,z6]),(0,[z1,z2,z4,z88,z952,z6]),(0,[z75,z1,z2,z4,z5,z285]),(0,[z742,z2,z3,z4,z5,z6]),(0,[z1,z2,z241,z4,z5,z6]),(0,[z1,z2,z65,z4,z118,z6]),(0,[z1,z2,z1059,z4,z5,z6])],[(0,[z1,z2,z16,z4,z945,z6]),(0,[z1,z2,z4,z5,z1060,z6]),(0,[z1,z2,z47,z4,z5,z1061]),(0,[z1,z2,z1062,z4,z345,z6]),(0,[z1063,z254,z1,z2,z4,z6]),(0,[z1,z2,z1064,z4,z5,z6])],[(0,[z1,z2,z165,z708,z4,z5]),(0,[z1,z2,z3,z4,z5,z1065]),(0,[z1,z2,z8,z50,z5,z11]),(0,[z3,z4,z5,z6,z310,z10])]],
   [[(0,[z1,z2,z3,z4,z1066,z6]),(0,[z1,z2,z47,z4,z306,z6]),(0,[z14,z2,z209,z99,z5,z6]),(0,[z1,z2,z3,z18,z1067,z6]),(0,[z1,z2,z3,z5,z41,z909])],[(0,[z1068,z1,z2,z4,z5,z6]),(0,[z1,z2,z16,z4,z405,z6]),(0,[z1,z2,z1069,z3,z4,z5]),(0,[z55,z2,z351,z4,z44,z6]),(0,[z143,z3,z4,z5,z186,z29]),(0,[z28,z1,z2,z3,z4,z306]),(0,[z1,z2,z4,z76,z5,z285]),(0,[z1,z2,z296,z4,z70,z6])],[(0,[z104,z911,z3,z4,z5,z6]),(0,[z1,z2,z1070,z4,z5,z6]),(0,[z87,z1,z47,z4,z5,z6]),(0,[z705,z2,z47,z4,z5,z6]),(0,[z1,z2,z3,z1071,z5,z6])],[(0,[z1072,z1,z2,z3,z5,z6]),(0,[z1,z2,z48,z270,z5,z6]),(0,[z610,z2,z3,z4,z5,z29]),(0,[z1,z2,z3,z4,z1073,z6]),(0,[z1,z2,z1074,z4,z5,z6])],[(0,[z1,z592,z86,z4,z5,z6]),(0,[z1,z2,z348,z4,z267,z6]),(0,[z1,z2,z3,z4,z980,z6])],[(0,[z1,z2,z16,z5,z273,z6]),(0,[z1,z2,z4,z5,z6,z1075]),(0,[z463,z2,z171,z4,z5,z6]),(0,[z1,z2,z1076,z4,z5,z6]),(0,[z1,z2,z1077,z4,z5,z6])],[(0,[z0,z1,z8,z20,z5,z6]),(0,[z1,z2,z8,z4,z5,z133]),(0,[z1,z2,z4,z5,z1078,z6]),(0,[z1,z2,z50,z5,z17,z11])],[(0,[z1,z2,z1079,z4,z5,z6]),(0,[z1,z2,z16,z507,z4,z5]),(0,[z1,z2,z1080,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1081])],[(0,[z1,z2,z342,z4,z5,z6]),(0,[z375,z2,z47,z4,z5,z6]),(0,[z143,z625,z2,z4,z5,z29]),(0,[z1,z2,z3,z4,z1082,z6]),(0,[z1,z2,z1083,z4,z5,z6])],[(0,[z375,z2,z4,z5,z44,z6]),(0,[z1,z2,z3,z1084,z5,z6]),(0,[z143,z2,z3,z4,z5,z787]),(0,[z1,z447,z3,z4,z5,z6]),(0,[z1,z2,z8,z4,z350,z6]),(0,[z1,z2,z471,z4,z5,z369])],[(0,[z1,z2,z1085,z4,z5,z6]),(0,[z1,z2,z3,z4,z1086,z6]),(0,[z55,z2,z4,z302,z44,z6]),(0,[z1,z2,z993,z4,z5,z6]),(0,[z1,z2,z3,z18,z675,z6]),(0,[z1,z2,z429,z4,z5,z17]),(0,[z64,z1,z2,z4,z369,z6]),(0,[z410,z1,z3,z4,z239,z6]),(0,[z1,z2,z4,z5,z6,z1087])],[(0,[z1,z2,z47,z18,z23,z6]),(0,[z75,z1,z3,z4,z198,z5]),(0,[z1,z2,z520,z4,z40,z125])],[(0,[z87,z1,z4,z5,z293,z6]),(0,[z1,z2,z226,z4,z5,z6]),(0,[z1,z2,z296,z4,z76,z6]),(0,[z373,z2,z3,z4,z239,z6])],[(0,[z1,z2,z4,z70,z405,z6]),(0,[z1,z2,z16,z5,z381,z6]),(0,[z2,z1088,z3,z4,z5,z6]),(0,[z1,z2,z4,z1089,z5,z6]),(0,[z395,z1,z4,z5,z6,z546])],[(0,[z1,z2,z1090,z4,z5,z6]),(0,[z1,z2,z1091,z4,z5,z6]),(0,[z64,z1,z2,z171,z4,z6]),(0,[z535,z2,z47,z4,z5,z6]),(0,[z7,z1,z2,z35,z4,z5]),(0,[z1092,z1,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z1093,z6]),(0,[z237,z64,z1,z2,z4,z6]),(0,[z1,z2,z4,z5,z1094,z6]),(0,[z1,z2,z30,z18,z23,z6])],[(0,[z1,z2,z3,z4,z158,z6]),(0,[z7,z1,z2,z4,z158,z6]),(0,[z1,z2,z1095,z4,z5,z6]),(0,[z1,z2,z4,z1096,z5,z6]),(0,[z1097,z2,z3,z4,z5,z6])]],
   [[(0,[z66,z3,z4,z231,z5,z6]),(0,[z2,z1098,z3,z4,z5,z6]),(0,[z1,z2,z4,z40,z5,z369]),(0,[z1,z2,z1099,z4,z5,z6])],[(0,[z14,z2,z3,z99,z5,z245]),(0,[z1,z2,z3,z4,z1100,z6]),(0,[z1,z2,z272,z3,z4,z5]),(0,[z1,z2,z4,z5,z1101,z6]),(0,[z7,z1,z2,z4,z239,z6]),(0,[z1,z2,z3,z4,z239,z6]),(1,[z1,z2,z3,z4,z845])],[(0,[z1,z16,z4,z5,z1102,z6]),(0,[z1,z2,z3,z1014,z5,z6]),(0,[z1,z2,z4,z1103,z5,z6])],[(0,[z1,z2,z179,z4,z405,z6]),(0,[z1,z2,z3,z4,z1104,z6]),(0,[z1,z97,z3,z794,z5,z6])],[(0,[z955,z1,z2,z4,z5,z6]),(0,[z2,z3,z4,z1105,z5,z6]),(0,[z1,z2,z3,z4,z5,z1106]),(0,[z1,z2,z408,z5,z273,z6])],[(0,[z1,z2,z1107,z4,z5,z6]),(0,[z1,z2,z1108,z16,z4,z5]),(0,[z1,z3,z4,z5,z957,z6]),(0,[z143,z2,z8,z4,z5,z29]),(0,[z373,z2,z3,z4,z5,z57]),(0,[z1,z1109,z3,z4,z5,z6]),(0,[z2,z3,z4,z239,z6,z310]),(0,[z1,z2,z5,z458,z314,z6])],[(0,[z157,z1,z2,z3,z19,z6]),(0,[z143,z1,z2,z3,z4,z306]),(0,[z1,z2,z3,z4,z1110,z6])],[(0,[z1,z2,z4,z1111,z5,z6]),(0,[z326,z1,z2,z195,z5,z6]),(0,[z1,z2,z209,z4,z5,z245]),(0,[z1,z2,z3,z5,z327,z6]),(0,[z7,z1,z2,z5,z327,z6]),(0,[z1112,z1,z2,z4,z5,z6]),(0,[z1113,z1,z2,z4,z5,z6])],[(0,[z1,z2,z1114,z4,z5,z6]),(0,[z28,z2,z154,z3,z4,z5]),(0,[z1115,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1116,z5,z6]),(0,[z7,z1,z2,z1116,z5,z6])],[(0,[z1,z2,z1117,z4,z5,z6]),(0,[z1,z625,z2,z4,z5,z6]),(0,[z412,z2,z3,z4,z44,z6]),(0,[z1,z2,z4,z5,z1118,z6]),(0,[z143,z2,z3,z161,z5,z29]),(0,[z1,z2,z3,z4,z1119,z6]),(0,[z75,z7,z1,z56,z4,z5]),(0,[z1,z2,z4,z70,z5,z848])],[(0,[z1,z2,z3,z5,z1120,z6]),(0,[z1,z2,z1121,z4,z5,z6]),(0,[z362,z1,z37,z4,z5,z6]),(0,[z1,z2,z3,z1122,z5,z6]),(0,[z14,z2,z3,z5,z611,z6]),(0,[z1,z2,z4,z5,z1123,z6]),(0,[z1,z2,z1124,z4,z5,z6])],[(0,[z36,z366,z1,z2,z4,z5]),(0,[z1,z2,z343,z3,z4,z5]),(0,[z1,z2,z3,z1125,z5,z6])],[(0,[z1,z2,z1126,z4,z5,z6]),(0,[z1,z2,z1127,z4,z5,z6]),(0,[z1,z2,z292,z4,z5,z6]),(0,[z1,z2,z1128,z4,z5,z6])],[(0,[z1,z1040,z3,z4,z5,z6]),(0,[z1,z2,z8,z4,z406,z5]),(0,[z1,z2,z69,z4,z5,z6]),(0,[z75,z1,z579,z3,z4,z5])],[(0,[z1,z2,z1129,z4,z5,z6]),(0,[z64,z1,z2,z8,z180,z6])],[(0,[z1,z2,z3,z4,z1130,z6]),(0,[z1,z2,z4,z5,z1131,z6]),(0,[z1,z447,z47,z4,z5,z6]),(0,[z1,z2,z1132,z4,z5,z6]),(0,[z1,z4,z70,z5,z6,z186]),(0,[z1133,z1,z2,z4,z5,z6]),(0,[z410,z1,z8,z4,z5,z6]),(0,[z7,z1,z2,z5,z458,z6]),(0,[z1,z2,z3,z5,z1067,z6]),(0,[z1,z2,z3,z5,z458,z6])]],
   [[(0,[z1,z2,z3,z4,z1134,z6]),(0,[z1,z2,z3,z4,z1135,z6])],[(0,[z1,z2,z1136,z4,z5,z6]),(0,[z1,z2,z8,z4,z267,z6]),(0,[z14,z2,z99,z70,z5,z6]),(0,[z1,z2,z4,z5,z1137,z6]),(0,[z373,z2,z8,z4,z5,z6]),(0,[z1,z2,z1138,z4,z5,z6])],[(0,[z1,z2,z374,z8,z4,z6]),(0,[z157,z7,z1,z2,z5,z6]),(0,[z64,z1,z2,z180,z17,z6])],[(0,[z75,z1,z47,z4,z5,z168]),(0,[z1,z2,z8,z4,z5,z190]),(0,[z55,z2,z3,z4,z869,z6])],[(0,[z1,z1139,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1140,z6])],[(0,[z1,z2,z1141,z4,z5,z6]),(0,[z1,z2,z1142,z3,z4,z6]),(0,[z1,z2,z4,z5,z17,z131]),(0,[z1,z2,z4,z1143,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6]),(0,[z2,z16,z4,z421,z5,z6]),(0,[z1,z2,z4,z1144,z345,z6]),(0,[z1,z2,z4,z5,z17,z133]),(0,[z1,z2,z1145,z4,z5,z6])],[(0,[z60,z1,z2,z4,z5,z57])],[(0,[z1072,z1,z2,z3,z405,z6]),(0,[z2,z16,z4,z5,z6,z80]),(0,[z1,z2,z1146,z3,z4,z345])],[(0,[z676,z2,z47,z4,z5,z6]),(0,[z1,z2,z3,z5,z1147,z6])],[(0,[z1,z2,z3,z161,z5,z6]),(0,[z7,z1,z2,z161,z5,z6]),(0,[z1,z2,z4,z1148,z5,z6]),(0,[z1,z96,z109,z4,z5,z6]),(0,[z1,z2,z441,z3,z5,z273]),(0,[z410,z1,z3,z50,z4,z5]),(0,[z1,z3,z4,z1149,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1150]),(0,[z152,z1,z16,z4,z138,z6]),(0,[z1,z2,z3,z4,z5,z1061]),(0,[z75,z7,z1,z4,z5,z138]),(0,[z1151,z1,z2,z3,z4,z5]),(0,[z373,z2,z3,z5,z41,z6])],[(0,[z1,z2,z171,z18,z4,z6]),(0,[z1,z2,z1152,z4,z5,z6]),(0,[z1,z2,z4,z1153,z5,z6])],[(0,[z1,z2,z47,z5,z327,z6]),(0,[z254,z1,z2,z4,z70,z6]),(0,[z504,z281,z2,z4,z5,z6]),(0,[z1,z2,z50,z5,z148,z11]),(0,[z1,z2,z4,z40,z31,z125])],[(0,[z1,z2,z351,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1154]),(0,[z64,z1,z93,z2,z3,z6])],[(0,[z87,z1,z3,z4,z5,z6]),(0,[z1,z550,z347,z4,z5,z6]),(0,[z75,z7,z1,z579,z4,z5])]],
   [[(0,[z1,z2,z47,z1122,z5,z6]),(0,[z14,z7,z2,z99,z5,z6]),(0,[z690,z1,z2,z3,z5,z41]),(0,[z1,z2,z3,z4,z1155,z6]),(0,[z1156,z1,z2,z5,z17,z6])],[(0,[z66,z289,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1157]),(0,[z1,z2,z3,z4,z5,z1158]),(0,[z1,z2,z3,z5,z1159,z6]),(0,[z1,z2,z441,z1160,z4,z5]),(0,[z1,z3,z4,z364,z6,z10])],[(0,[z1,z2,z3,z4,z1161,z6]),(0,[z60,z38,z1,z2,z4,z5]),(0,[z1,z47,z4,z5,z6,z186]),(0,[z1,z2,z4,z5,z1162,z6]),(0,[z1,z2,z4,z5,z6,z1163]),(0,[z110,z1,z2,z111,z81,z6]),(0,[z64,z1,z2,z296,z4,z6])],[(0,[z1,z2,z1164,z4,z5,z6]),(0,[z1,z2,z1165,z4,z5,z6]),(0,[z1,z2,z1166,z4,z5,z6]),(0,[z1,z2,z1167,z4,z5,z6])],[(0,[z1,z2,z1168,z4,z5,z6])],[(0,[z1,z2,z1169,z4,z5,z6]),(0,[z1,z2,z4,z5,z13,z6])],[(0,[z157,z1,z2,z47,z5,z6]),(0,[z2,z3,z4,z5,z787,z29]),(1,[z1,z857,z4,z5,z6]),(0,[z152,z157,z1,z2,z3,z6]),(0,[z1,z2,z4,z364,z17,z6])],[(0,[z1,z2,z1170,z4,z5,z6]),(0,[z1,z2,z4,z302,z5,z6]),(0,[z152,z1,z4,z70,z138,z6])],[(0,[z803,z1,z2,z4,z5,z6]),(0,[z7,z1,z4,z5,z6,z186]),(0,[z7,z1,z2,z18,z23,z6]),(0,[z1,z2,z3,z18,z23,z6]),(0,[z1,z1171,z3,z4,z5,z6])],[(0,[z1,z2,z1172,z4,z5,z6]),(0,[z28,z2,z184,z4,z5,z57]),(0,[z1,z2,z4,z1173,z5,z6]),(0,[z1,z2,z4,z256,z5,z262])],[(0,[z1,z2,z1174,z4,z5,z6]),(0,[z1,z2,z4,z70,z88,z6]),(0,[z2,z4,z533,z5,z17,z6]),(0,[z152,z1,z408,z4,z138,z6])],[(0,[z1,z2,z3,z4,z5,z1175]),(0,[z623,z2,z16,z4,z5,z6]),(0,[z1,z3,z4,z902,z138,z6])],[(0,[z1176,z1,z2,z3,z4,z6]),(0,[z68,z2,z16,z4,z19,z6]),(0,[z1,z2,z1177,z4,z5,z6]),(0,[z1,z2,z1178,z4,z5,z6]),(0,[z152,z1,z441,z3,z4,z138])],[(0,[z1,z2,z161,z5,z17,z6]),(0,[z1,z514,z101,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z572]),(0,[z60,z1,z2,z50,z4,z5]),(0,[z1,z2,z1062,z4,z5,z6]),(0,[z1,z2,z4,z70,z227,z6]),(0,[z1,z56,z3,z4,z340,z298]),(0,[z1,z56,z2,z920,z4,z5]),(0,[z1,z2,z4,z5,z1179,z6])],[(0,[z1,z2,z4,z5,z1180,z6]),(0,[z311,z7,z1,z2,z5,z6]),(0,[z200,z2,z3,z4,z19,z6]),(0,[z1,z2,z1181,z4,z5,z6]),(0,[z1,z2,z32,z3,z4,z335]),(0,[z1,z56,z2,z4,z118,z5]),(0,[z410,z1,z4,z5,z17,z6]),(0,[z1,z2,z4,z76,z40,z125])]],
   [[(0,[z1,z2,z1182,z4,z5,z6]),(0,[z1,z2,z3,z4,z1183,z6]),(0,[z113,z1,z165,z3,z4,z5]),(0,[z1184,z1,z2,z3,z5,z6]),(0,[z2,z8,z1021,z4,z5,z6])],[(0,[z1,z2,z1185,z4,z5,z6]),(0,[z1,z550,z101,z4,z5,z6]),(0,[z34,z2,z4,z433,z5,z6]),(0,[z1,z2,z857,z4,z5,z6]),(0,[z1,z2,z295,z413,z5,z6])],[(0,[z1,z2,z1186,z4,z5,z6]),(0,[z2,z415,z79,z4,z5,z6]),(0,[z1,z2,z4,z5,z1187,z6]),(1,[z1,z3,z4,z5,z784]),(0,[z64,z1,z2,z3,z40,z11])],[(0,[z1,z2,z278,z4,z5,z95]),(0,[z1,z2,z1188,z4,z5,z6]),(0,[z1,z2,z4,z5,z17,z190]),(0,[z1,z2,z4,z5,z1189,z6]),(0,[z1,z2,z1190,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1191])],[(0,[z1,z2,z1192,z4,z5,z6]),(0,[z1,z2,z1193,z4,z5,z6]),(0,[z1,z2,z1194,z4,z5,z6])],[(0,[z1,z2,z328,z4,z5,z6]),(0,[z1,z2,z1195,z4,z5,z6])],[(0,[z1056,z1,z2,z4,z5,z6]),(0,[z1,z16,z4,z5,z43,z6]),(0,[z1,z1196,z3,z4,z5,z6]),(0,[z755,z2,z3,z4,z5,z6]),(0,[z254,z1,z2,z8,z4,z6]),(0,[z1197,z1,z2,z4,z5,z6])],[(0,[z1,z2,z1198,z4,z5,z6]),(0,[z1,z2,z4,z5,z1199,z6]),(0,[z1,z2,z1200,z4,z5,z6]),(0,[z1,z2,z3,z88,z381,z6]),(0,[z1,z2,z1201,z3,z4,z5]),(0,[z157,z1,z2,z70,z5,z6]),(0,[z1,z2,z3,z4,z5,z1202])],[(0,[z2,z16,z4,z456,z5,z6]),(0,[z68,z2,z4,z70,z19,z6]),(0,[z152,z3,z4,z236,z138,z6])],[(0,[z1,z2,z16,z4,z158,z6]),(0,[z1,z2,z316,z18,z4,z6]),(0,[z1,z2,z1160,z4,z5,z6]),(0,[z1,z2,z1203,z4,z5,z6])],[(0,[z1,z97,z16,z45,z5,z6]),(0,[z1,z2,z365,z16,z4,z6]),(0,[z1,z2,z4,z1204,z5,z6]),(0,[z1,z2,z411,z4,z70,z6]),(0,[z1,z2,z4,z1205,z5,z6]),(0,[z1,z2,z3,z4,z40,z335]),(0,[z1,z2,z18,z23,z17,z6])],[(0,[z1,z2,z8,z4,z405,z6]),(0,[z1,z2,z16,z4,z239,z6]),(0,[z1,z2,z1206,z4,z5,z6]),(0,[z1,z2,z1207,z4,z5,z6]),(0,[z486,z2,z3,z507,z4,z5])],[(0,[z1,z2,z3,z4,z1208,z6]),(0,[z1,z2,z3,z4,z5,z1209]),(0,[z1,z2,z295,z81,z5,z6]),(0,[z7,z38,z1,z2,z5,z41])],[(0,[z1,z2,z1210,z4,z5,z6]),(0,[z34,z2,z47,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z784])],[(0,[z24,z104,z278,z4,z5,z6]),(0,[z1,z2,z4,z5,z1211,z6]),(0,[z1,z1212,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1213]),(0,[z64,z1,z2,z8,z621,z6]),(0,[z1,z2,z1142,z4,z17,z6])]],
   [[(0,[z1,z2,z3,z4,z1214,z6]),(0,[z311,z1,z2,z16,z5,z6]),(0,[z1,z2,z3,z4,z1215,z5]),(0,[z1,z2,z4,z5,z1216,z6]),(0,[z75,z1,z3,z4,z5,z168]),(0,[z1,z2,z84,z4,z5,z6])],[(0,[z66,z570,z3,z4,z5,z6]),(0,[z1,z2,z3,z1217,z5,z6]),(0,[z1,z2,z16,z5,z327,z6]),(0,[z1,z1218,z2,z4,z5,z6]),(0,[z113,z1,z4,z5,z17,z6]),(0,[z1,z2,z4,z105,z320,z5])],[(0,[z1,z2,z3,z18,z4,z406]),(0,[z1,z2,z1219,z4,z5,z6]),(0,[z110,z1,z2,z726,z5,z6]),(0,[z1,z2,z4,z111,z256,z6])],[(0,[z1,z2,z831,z16,z5,z6]),(0,[z330,z2,z16,z4,z5,z6]),(0,[z311,z1,z2,z47,z5,z6]),(0,[z1,z2,z3,z4,z5,z1220]),(0,[z1,z2,z1221,z4,z5,z6]),(0,[z1222,z2,z3,z4,z5,z6]),(0,[z1223,z1,z2,z3,z5,z6]),(0,[z1224,z1,z3,z4,z5,z6]),(0,[z38,z1,z2,z3,z5,z909])],[(0,[z1,z2,z16,z5,z1120,z6]),(0,[z486,z254,z2,z3,z4,z6]),(0,[z152,z1,z72,z3,z4,z6])],[(0,[z1,z2,z4,z70,z158,z6]),(0,[z1,z2,z441,z16,z4,z5]),(0,[z1,z2,z1225,z4,z5,z6]),(0,[z1,z2,z3,z4,z1226,z6]),(0,[z1,z2,z1227,z4,z5,z6]),(0,[z38,z1,z2,z8,z5,z41]),(0,[z1,z2,z1228,z4,z5,z6])],[(0,[z64,z38,z1,z2,z8,z6])],[(0,[z7,z1,z2,z4,z5,z437]),(0,[z1229,z1,z2,z4,z5,z6]),(0,[z1,z4,z302,z5,z43,z6]),(0,[z1,z96,z101,z4,z5,z6]),(0,[z1,z2,z3,z726,z5,z6]),(0,[z1,z2,z4,z70,z239,z6])],[(0,[z134,z1,z163,z4,z5,z6]),(0,[z1,z2,z4,z5,z1230,z190]),(0,[z28,z2,z3,z4,z5,z57]),(0,[z7,z1,z2,z4,z5,z600]),(0,[z573,z1,z2,z365,z4,z6]),(0,[z1,z2,z520,z4,z5,z6]),(0,[z1,z1231,z3,z4,z5,z6])],[(0,[z1,z2,z16,z5,z458,z6]),(0,[z14,z2,z3,z5,z41,z57]),(0,[z1,z2,z67,z18,z4,z6]),(0,[z412,z2,z3,z4,z19,z6]),(0,[z410,z64,z1,z3,z5,z6])],[(0,[z66,z46,z47,z4,z5,z6]),(0,[z486,z2,z16,z4,z5,z6]),(0,[z1,z2,z4,z5,z1232,z6]),(0,[z1,z2,z3,z4,z5,z1233]),(0,[z1,z2,z48,z502,z5,z6]),(0,[z1,z8,z4,z5,z6,z10]),(0,[z1,z2,z3,z1067,z180,z6])],[(0,[z1,z2,z179,z4,z158,z6]),(0,[z1,z2,z4,z5,z1230,z6]),(0,[z1,z1109,z4,z70,z5,z6]),(0,[z1,z156,z4,z5,z17,z6]),(0,[z1234,z2,z3,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z147]),(0,[z1,z2,z4,z5,z1235,z245]),(0,[z14,z64,z1,z2,z8,z6]),(0,[z75,z0,z7,z1,z4,z5]),(0,[z853,z2,z8,z4,z5,z6]),(0,[z237,z1,z2,z18,z4,z6]),(0,[z1,z2,z8,z4,z616,z6])],[(0,[z1,z2,z296,z18,z4,z6]),(0,[z1,z3,z4,z5,z6,z1236]),(0,[z1,z2,z4,z364,z148,z6])],[(0,[z1,z2,z3,z4,z1237,z6]),(0,[z1,z2,z4,z1238,z5,z6]),(0,[z7,z2,z4,z5,z236,z6]),(0,[z7,z742,z2,z4,z5,z6]),(0,[z1,z2,z3,z5,z909,z6])],[(0,[z1,z2,z3,z4,z1239,z6]),(0,[z1,z2,z3,z4,z1240,z6]),(0,[z75,z614,z1,z3,z4,z5]),(0,[z1,z2,z4,z118,z5,z6])]],
   [[(0,[z24,z104,z3,z4,z5,z6]),(0,[z1,z2,z1241,z4,z5,z6]),(0,[z2,z3,z4,z392,z533,z6]),(0,[z1,z2,z3,z23,z307,z6]),(0,[z64,z1,z2,z3,z458,z6])],[(0,[z1,z2,z272,z4,z5,z17]),(0,[z254,z1,z2,z272,z3,z4]),(0,[z1,z3,z4,z5,z6,z784])],[(0,[z66,z3,z4,z19,z115,z6]),(0,[z1,z2,z1242,z4,z5,z6]),(0,[z1,z2,z3,z4,z306,z41]),(0,[z1,z2,z5,z458,z17,z6])],[(0,[z1,z2,z315,z4,z5,z6])],[(0,[z66,z7,z46,z4,z5,z6]),(0,[z1,z2,z16,z161,z5,z6]),(0,[z55,z2,z4,z44,z17,z6]),(0,[z311,z1,z2,z70,z5,z6]),(0,[z1243,z2,z3,z4,z5,z6]),(0,[z75,z1,z2,z240,z4,z5]),(0,[z1,z2,z4,z5,z1244,z6]),(0,[z1,z2,z1245,z4,z5,z6])],[(0,[z2,z3,z4,z19,z405,z6]),(0,[z152,z1,z3,z4,z405,z6]),(0,[z1,z2,z3,z4,z1246,z6]),(0,[z1,z2,z1247,z4,z5,z6]),(0,[z1,z2,z4,z5,z1248,z6])],[(0,[z1,z2,z4,z5,z1249,z6]),(0,[z1,z2,z860,z16,z4,z6]),(0,[z1,z2,z4,z1144,z5,z6]),(0,[z486,z2,z4,z70,z5,z6]),(0,[z1,z2,z1250,z4,z5,z6]),(0,[z64,z1,z2,z3,z467,z6]),(0,[z410,z1,z4,z5,z148,z6])],[(0,[z1,z2,z16,z4,z306,z6]),(0,[z1,z2,z382,z4,z5,z6]),(0,[z2,z47,z112,z4,z5,z6]),(0,[z1,z2,z1251,z4,z5,z6]),(0,[z1,z2,z3,z4,z1252,z6]),(0,[z1,z2,z3,z1253,z4,z5]),(0,[z1,z3,z4,z5,z6,z1254]),(0,[z1255,z1,z2,z8,z4,z5]),(0,[z1,z2,z4,z40,z5,z285])],[(0,[z1,z2,z1256,z4,z5,z6]),(0,[z1,z2,z171,z4,z169,z6]),(0,[z1,z2,z1257,z4,z5,z6]),(0,[z1,z2,z3,z4,z1258,z6]),(0,[z1,z2,z4,z1259,z5,z6]),(0,[z75,z1,z3,z4,z5,z784]),(0,[z2,z4,z70,z5,z6,z310])],[(0,[z87,z1,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z406,z115]),(0,[z1,z503,z101,z4,z5,z6])],[(0,[z1,z2,z1260,z4,z5,z6]),(0,[z1,z2,z1261,z4,z5,z6]),(0,[z75,z7,z1,z2,z4,z5]),(0,[z1,z2,z1262,z4,z5,z6]),(0,[z1,z56,z2,z241,z4,z5]),(0,[z1,z2,z173,z4,z5,z17])],[(0,[z1,z2,z47,z4,z5,z95]),(0,[z1,z625,z2,z4,z88,z6]),(0,[z1,z2,z343,z4,z5,z17]),(0,[z2,z1263,z3,z4,z5,z6]),(0,[z254,z1,z2,z3,z507,z4]),(0,[z551,z1,z2,z547,z5,z6])],[(0,[z1,z2,z1264,z4,z5,z6]),(0,[z1,z2,z4,z5,z1265,z6]),(0,[z1,z1266,z3,z4,z5,z6]),(0,[z1,z2,z4,z306,z293,z6]),(0,[z1,z2,z4,z1267,z5,z6])],[(0,[z66,z700,z3,z4,z5,z6]),(0,[z1,z2,z1268,z3,z4,z5]),(0,[z1,z2,z4,z5,z147,z6]),(0,[z366,z1,z2,z4,z70,z5]),(0,[z1,z2,z3,z4,z5,z1269]),(0,[z1156,z1,z2,z3,z5,z6])],[(0,[z1,z1270,z3,z4,z5,z6]),(0,[z28,z2,z47,z4,z5,z57]),(0,[z1,z2,z4,z1271,z5,z6]),(0,[z2,z4,z5,z57,z6,z80]),(0,[z1,z27,z4,z70,z115,z6]),(0,[z1,z2,z1272,z4,z335,z6]),(0,[z110,z1,z2,z365,z81,z6]),(0,[z1,z2,z1273,z4,z5,z6])],[(0,[z26,z1,z2,z331,z5,z6]),(0,[z75,z1,z2,z3,z161,z5]),(0,[z1,z2,z3,z5,z1274,z6]),(0,[z1,z2,z4,z5,z1275,z6]),(0,[z1,z2,z1020,z4,z5,z6])]],
   [[(0,[z75,z1,z3,z4,z5,z95]),(0,[z1,z2,z1276,z4,z5,z6]),(0,[z2,z3,z4,z861,z5,z6]),(0,[z1,z2,z1277,z4,z5,z6]),(0,[z68,z2,z3,z4,z869,z6]),(0,[z1,z2,z1278,z4,z5,z6]),(0,[z1,z2,z4,z5,z777,z108])],[(0,[z1,z2,z390,z4,z5,z6]),(0,[z1,z911,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1279]),(0,[z1,z2,z3,z4,z1280,z6])],[(0,[z1,z2,z16,z18,z23,z6]),(0,[z68,z2,z3,z4,z454,z6]),(0,[z412,z2,z8,z4,z5,z6])],[(0,[z1,z2,z4,z70,z306,z6]),(0,[z1,z903,z8,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1281,z6]),(0,[z1,z2,z1282,z4,z5,z6])],[(0,[z1,z2,z3,z5,z1283,z6]),(0,[z1,z2,z47,z4,z5,z245]),(0,[z1284,z1,z2,z4,z5,z6]),(0,[z87,z1,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z1285,z6]),(0,[z1,z2,z4,z5,z1286,z6]),(0,[z873,z2,z3,z4,z5,z6])],[(0,[z1,z2,z4,z5,z1287,z6]),(0,[z7,z2,z4,z533,z5,z6])],[(0,[z1,z2,z3,z1288,z5,z6]),(0,[z26,z1,z2,z81,z5,z6]),(0,[z7,z68,z2,z4,z19,z6]),(0,[z110,z1,z2,z561,z5,z6]),(0,[z1,z2,z4,z947,z239,z6])],[(0,[z1,z2,z165,z3,z4,z5]),(0,[z1,z1289,z3,z4,z5,z6]),(0,[z1,z2,z3,z1290,z5,z6]),(0,[z143,z2,z4,z5,z17,z29]),(0,[z1,z3,z161,z5,z6,z186]),(0,[z1,z2,z8,z4,z88,z6]),(0,[z7,z28,z2,z4,z5,z57]),(0,[z1,z2,z1291,z3,z4,z6])],[(0,[z64,z1,z2,z3,z345,z6]),(0,[z113,z7,z1,z4,z5,z6]),(0,[z1,z2,z1292,z4,z5,z6]),(0,[z151,z1,z4,z258,z5,z6])],[(0,[z1,z2,z1293,z4,z5,z6]),(0,[z2,z167,z47,z4,z5,z6]),(0,[z1,z2,z1294,z4,z5,z6]),(0,[z1,z2,z358,z4,z70,z6]),(0,[z1,z2,z3,z4,z1295,z6]),(0,[z1,z2,z65,z4,z731,z6])],[(0,[z152,z1,z2,z316,z4,z6]),(0,[z2,z47,z4,z5,z6,z310]),(0,[z1,z2,z448,z4,z5,z245]),(0,[z1,z2,z1296,z4,z5,z6]),(0,[z1,z770,z3,z4,z5,z6]),(0,[z1,z2,z4,z118,z102,z6]),(0,[z1,z2,z4,z40,z17,z125])],[(0,[z1,z2,z3,z4,z1297,z6]),(0,[z474,z1,z2,z16,z5,z6]),(0,[z1,z2,z3,z4,z5,z1298]),(0,[z1,z2,z8,z4,z227,z6]),(0,[z1,z2,z3,z161,z88,z6]),(0,[z1,z2,z507,z4,z5,z17]),(0,[z1,z2,z1299,z4,z5,z6])],[(0,[z1,z2,z1300,z4,z5,z6]),(0,[z1,z2,z18,z4,z949,z6]),(0,[z7,z1,z2,z4,z5,z369]),(0,[z1,z2,z4,z5,z731,z6])],[(0,[z1,z2,z1301,z4,z5,z6]),(0,[z55,z2,z415,z4,z5,z6]),(0,[z1302,z1,z2,z4,z5,z6]),(0,[z1,z97,z45,z5,z17,z6]),(0,[z1,z56,z3,z4,z335,z298]),(0,[z1,z2,z4,z5,z31,z6])],[(0,[z36,z1,z857,z4,z5,z6]),(0,[z373,z3,z4,z5,z6,z10])]],
   [[(0,[z1,z2,z4,z5,z17,z290]),(0,[z1,z2,z1303,z4,z5,z6])],[(0,[z1,z2,z1304,z4,z5,z6]),(0,[z87,z1,z3,z4,z88,z6]),(0,[z1,z2,z1305,z4,z5,z6]),(0,[z1,z2,z1306,z4,z5,z6]),(0,[z1307,z1,z2,z3,z335,z6]),(0,[z64,z1,z2,z3,z180,z6])],[(0,[z1308,z1,z3,z4,z5,z6]),(0,[z2,z1309,z3,z4,z5,z6]),(0,[z1,z4,z5,z17,z6,z10]),(0,[z64,z1,z2,z3,z364,z6]),(0,[z1,z2,z30,z4,z5,z262])],[(0,[z1,z2,z3,z1310,z4,z5]),(0,[z1,z2,z1311,z3,z4,z5]),(0,[z1,z2,z8,z165,z4,z5]),(0,[z1,z2,z4,z320,z5,z17]),(0,[z1,z2,z4,z76,z5,z290]),(0,[z1,z2,z1312,z4,z5,z6])],[(0,[z1313,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z1314,z5,z6]),(0,[z1,z3,z4,z5,z6,z10]),(0,[z373,z2,z4,z5,z17,z6])],[(0,[z1,z2,z3,z1315,z5,z6]),(0,[z463,z2,z47,z4,z5,z6]),(0,[z1,z2,z1316,z4,z5,z6]),(0,[z1,z1317,z3,z4,z5,z6]),(0,[z412,z75,z3,z4,z5,z6]),(0,[z1,z2,z175,z4,z5,z6]),(0,[z1,z2,z3,z4,z1318,z6])],[(0,[z1,z2,z3,z1319,z5,z6]),(0,[z931,z1,z2,z16,z5,z6]),(0,[z1,z447,z16,z4,z5,z6]),(0,[z1,z2,z4,z5,z1320,z6]),(0,[z68,z2,z8,z4,z19,z6]),(0,[z366,z1,z2,z8,z4,z5]),(0,[z0,z1,z124,z20,z5,z6]),(0,[z7,z1,z2,z4,z5,z100])],[(0,[z66,z46,z3,z4,z5,z6]),(0,[z66,z233,z3,z4,z5,z6]),(0,[z1,z2,z1321,z4,z5,z6]),(0,[z1,z2,z1322,z4,z5,z6]),(0,[z1323,z1,z2,z4,z5,z6])],[(0,[z1,z2,z315,z4,z405,z6]),(0,[z14,z2,z3,z99,z5,z190]),(0,[z1,z2,z8,z4,z141,z6]),(0,[z75,z1,z3,z4,z5,z186]),(0,[z7,z474,z1,z2,z5,z6])],[(0,[z1,z2,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z1324,z6]),(0,[z1,z2,z4,z5,z1325,z6]),(0,[z2,z4,z5,z236,z17,z6]),(0,[z1,z2,z4,z256,z5,z133])],[(0,[z911,z46,z3,z4,z5,z6]),(0,[z75,z1,z16,z4,z5,z168]),(0,[z36,z1,z163,z4,z5,z6]),(0,[z7,z1,z2,z343,z4,z5]),(0,[z152,z1,z4,z138,z17,z6]),(0,[z1,z441,z156,z3,z4,z5]),(0,[z7,z1,z56,z2,z4,z335])],[(0,[z1,z2,z3,z4,z816,z6]),(0,[z55,z2,z4,z433,z5,z6]),(0,[z1,z2,z3,z4,z40,z617])],[(0,[z2,z47,z140,z4,z5,z6]),(0,[z1326,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z406,z5,z327]),(0,[z2,z3,z1327,z4,z5,z6]),(0,[z1,z2,z4,z76,z5,z6])],[(0,[z1,z2,z3,z4,z1328,z6]),(0,[z1,z625,z2,z5,z381,z6]),(0,[z366,z1,z2,z4,z81,z5]),(0,[z1133,z1,z2,z507,z4,z5]),(0,[z152,z1,z3,z4,z902,z6])],[(0,[z1,z2,z1329,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z80]),(0,[z1,z2,z209,z4,z5,z190]),(0,[z1,z2,z166,z4,z392,z6]),(0,[z1,z2,z4,z5,z1330,z6])],[(0,[z75,z60,z1,z2,z4,z5]),(0,[z1,z2,z1331,z4,z5,z6]),(0,[z14,z2,z3,z861,z5,z6]),(0,[z486,z2,z272,z3,z4,z5]),(0,[z1,z2,z441,z3,z4,z102])]],
   [[(1,[z911,z3,z4,z5,z6]),(0,[z1,z2,z365,z47,z4,z6]),(0,[z1,z3,z4,z5,z902,z6])],[(0,[z1,z2,z1041,z4,z5,z6]),(0,[z1,z2,z4,z5,z1332,z6]),(0,[z0,z7,z1,z20,z5,z6]),(0,[z1,z2,z1333,z4,z5,z6])],[(0,[z1,z2,z32,z3,z4,z613]),(0,[z1,z2,z3,z4,z5,z1334]),(0,[z412,z2,z4,z5,z17,z6]),(0,[z1,z2,z8,z5,z273,z6]),(0,[z1,z2,z1335,z4,z5,z6]),(0,[z1,z447,z4,z70,z5,z6]),(0,[z263,z1,z2,z4,z364,z6])],[(0,[z1,z2,z283,z4,z5,z17]),(0,[z1,z2,z4,z5,z1336,z6]),(0,[z1,z2,z3,z1337,z5,z6]),(0,[z2,z166,z4,z533,z5,z6]),(0,[z1,z2,z415,z18,z4,z6]),(0,[z312,z1,z579,z4,z5,z6])],[(0,[z1,z2,z1338,z4,z5,z6]),(0,[z1,z3,z4,z912,z5,z6]),(0,[z1,z2,z8,z507,z4,z5]),(0,[z1,z97,z8,z45,z5,z6])],[(0,[z1,z2,z4,z5,z1339,z6]),(0,[z1,z441,z3,z4,z5,z298]),(0,[z1,z2,z4,z5,z1340,z6]),(0,[z237,z1,z2,z4,z40,z125])],[(0,[z1,z2,z4,z1341,z5,z6]),(0,[z75,z1,z4,z70,z5,z168])],[(0,[z1342,z1,z2,z3,z4,z5]),(0,[z2,z4,z391,z433,z5,z6]),(0,[z1,z2,z48,z33,z5,z6])],[(0,[z1,z2,z3,z4,z5,z95]),(0,[z1,z2,z3,z4,z5,z1343]),(0,[z7,z1,z2,z4,z5,z95]),(0,[z0,z1,z20,z5,z17,z6]),(0,[z1,z2,z78,z69,z4,z5])],[(0,[z1,z3,z4,z5,z6,z790]),(0,[z1,z2,z4,z1344,z5,z6]),(0,[z1,z2,z1345,z3,z4,z5]),(0,[z64,z1,z2,z3,z5,z133]),(0,[z64,z1,z2,z84,z4,z6]),(0,[z1,z2,z4,z1346,z5,z6])],[(0,[z24,z104,z16,z4,z5,z6]),(0,[z1,z8,z4,z5,z6,z186]),(0,[z1,z2,z8,z5,z381,z6]),(0,[z1347,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z849,z6]),(0,[z1,z2,z441,z47,z4,z5]),(0,[z64,z1,z2,z3,z327,z6]),(0,[z0,z1,z166,z20,z5,z6]),(0,[z1,z2,z3,z507,z4,z392]),(0,[z1,z2,z296,z4,z400,z6])],[(0,[z384,z1,z2,z3,z4,z40]),(0,[z36,z1,z37,z4,z5,z6]),(0,[z1,z2,z4,z105,z5,z6]),(0,[z1,z2,z3,z4,z5,z1348]),(0,[z1,z2,z1349,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1350,z6]),(0,[z1,z2,z1351,z4,z5,z6])],[(0,[z1,z2,z4,z267,z40,z6]),(0,[z504,z375,z2,z4,z5,z6]),(0,[z1,z2,z4,z1352,z5,z6]),(0,[z237,z1,z56,z2,z4,z5])],[]],
   [[(0,[z75,z7,z24,z1,z4,z5]),(0,[z1,z2,z32,z16,z4,z102]),(0,[z1,z2,z47,z343,z4,z5]),(0,[z1,z2,z1353,z4,z5,z6]),(0,[z1,z96,z9,z4,z5,z6])],[(0,[z14,z2,z47,z99,z5,z6]),(0,[z113,z1,z3,z18,z4,z6]),(0,[z1,z625,z2,z161,z5,z6]),(0,[z1,z2,z70,z5,z273,z6]),(0,[z1,z2,z1354,z4,z5,z6]),(0,[z338,z1,z2,z81,z5,z6]),(0,[z1355,z2,z3,z4,z5,z6]),(0,[z338,z1,z2,z5,z73,z6])],[(0,[z504,z1,z2,z4,z5,z437]),(0,[z1356,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z245]),(0,[z7,z1,z2,z4,z5,z245]),(0,[z64,z53,z1,z2,z8,z6]),(0,[z1,z2,z1357,z4,z5,z6]),(0,[z1,z2,z1358,z4,z5,z6]),(0,[z1,z2,z3,z161,z5,z41]),(0,[z1,z2,z3,z50,z116,z5]),(0,[z1,z2,z3,z4,z40,z291])],[(0,[z1,z2,z4,z1359,z5,z6]),(0,[z14,z701,z2,z3,z5,z6]),(0,[z87,z1,z3,z5,z381,z6]),(0,[z0,z486,z3,z20,z5,z6]),(0,[z1043,z1,z2,z4,z5,z6]),(0,[z64,z1,z2,z3,z1067,z6]),(0,[z1360,z1,z2,z4,z5,z133])],[(0,[z1,z2,z4,z1361,z5,z6]),(0,[z1,z625,z2,z4,z306,z6]),(0,[z486,z2,z8,z4,z5,z6]),(0,[z75,z157,z1,z3,z5,z6])],[(0,[z1,z2,z3,z1362,z4,z5]),(0,[z1,z2,z1363,z4,z5,z6]),(0,[z1364,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z1365,z5,z6]),(0,[z412,z2,z4,z105,z5,z6]),(0,[z1,z2,z8,z441,z4,z5]),(0,[z1,z2,z1366,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1367])],[(0,[z1,z2,z123,z4,z5,z6]),(0,[z68,z375,z2,z4,z5,z6]),(0,[z1,z2,z124,z4,z5,z6]),(0,[z1368,z2,z3,z4,z5,z6]),(0,[z75,z1,z3,z4,z5,z657])],[(0,[z14,z2,z448,z99,z5,z6]),(0,[z113,z1,z67,z4,z5,z6]),(0,[z1,z2,z4,z111,z70,z6]),(0,[z1,z2,z1369,z4,z5,z6]),(0,[z1,z2,z183,z18,z4,z6]),(0,[z1,z447,z241,z4,z5,z6])],[(0,[z1,z1270,z16,z4,z5,z6])],[(0,[z1,z2,z1370,z4,z5,z6]),(0,[z1,z2,z3,z1371,z5,z6]),(0,[z1,z2,z272,z166,z4,z5]),(0,[z1372,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z256,z5,z6])],[(0,[z2,z753,z3,z4,z5,z6]),(0,[z75,z504,z1,z2,z4,z5]),(0,[z1,z1373,z3,z4,z5,z6]),(0,[z1,z2,z1374,z4,z5,z6]),(0,[z410,z7,z1,z4,z5,z6])],[(0,[z1,z2,z3,z1375,z5,z6]),(0,[z1,z2,z1376,z4,z5,z6]),(0,[z1377,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1378,z6]),(0,[z1,z2,z4,z1379,z335,z6]),(0,[z1380,z1,z3,z4,z5,z6]),(0,[z373,z2,z4,z5,z148,z6])],[(0,[z66,z46,z3,z4,z405,z6]),(0,[z7,z1,z2,z4,z5,z262]),(0,[z1,z2,z3,z4,z5,z262])],[(0,[z1,z2,z47,z4,z340,z6]),(0,[z1,z2,z3,z4,z1381,z6]),(0,[z1,z2,z8,z4,z688,z6]),(0,[z1356,z2,z4,z5,z6,z310])],[(0,[z1,z2,z4,z5,z1382,z6]),(0,[z1,z2,z4,z5,z6,z1383]),(0,[z113,z3,z4,z19,z5,z6]),(0,[z7,z1,z2,z4,z5,z777]),(0,[z1,z2,z3,z4,z5,z777])],[(0,[z1,z2,z1384,z4,z5,z6])]],
   [[(0,[z1,z2,z4,z1385,z5,z6]),(0,[z1,z2,z4,z267,z5,z6]),(0,[z1,z2,z1386,z4,z5,z6]),(0,[z1,z375,z56,z2,z4,z5]),(0,[z1,z2,z4,z5,z148,z6]),(0,[z237,z1,z2,z4,z5,z146])],[(0,[z1,z2,z3,z4,z1387,z6]),(0,[z1,z2,z8,z4,z306,z6]),(0,[z410,z1,z3,z4,z5,z29])],[(0,[z55,z2,z67,z4,z44,z6]),(0,[z0,z64,z1,z2,z8,z6]),(0,[z2,z3,z4,z1388,z5,z6]),(0,[z1,z2,z3,z5,z1029,z6])],[(0,[z1,z2,z1389,z4,z5,z6]),(0,[z1,z2,z1390,z4,z5,z6]),(0,[z311,z1,z2,z302,z5,z6]),(0,[z1,z2,z1391,z4,z5,z6]),(0,[z1,z2,z1392,z4,z5,z6]),(0,[z1,z2,z1393,z4,z5,z6]),(0,[z1,z2,z1272,z4,z5,z6]),(0,[z7,z943,z2,z4,z5,z6]),(0,[z1394,z1,z2,z4,z5,z6]),(0,[z1,z2,z1395,z4,z5,z6])],[(0,[z68,z2,z4,z19,z17,z6]),(0,[z1,z2,z4,z70,z128,z6]),(0,[z1,z2,z4,z5,z1396,z6]),(0,[z157,z1,z3,z5,z298,z6])],[(0,[z1,z2,z3,z161,z306,z6]),(0,[z1063,z1,z2,z4,z5,z6]),(0,[z1,z4,z5,z148,z6,z10])],[(0,[z1397,z1,z2,z4,z5,z6]),(0,[z64,z1,z2,z3,z5,z190]),(0,[z1,z2,z1398,z4,z5,z6]),(0,[z1,z2,z1399,z4,z5,z6]),(0,[z137,z1,z2,z621,z5,z6]),(0,[z410,z38,z1,z3,z4,z5])],[(0,[z1,z2,z4,z5,z1400,z6]),(0,[z1,z2,z165,z1401,z4,z5]),(0,[z469,z1,z2,z3,z5,z11])],[(0,[z1,z2,z1402,z4,z5,z6]),(0,[z212,z2,z16,z4,z5,z6]),(0,[z152,z1,z8,z4,z138,z6]),(0,[z1,z56,z156,z3,z4,z5])],[(0,[z1,z2,z4,z1403,z5,z6]),(0,[z1,z2,z3,z4,z5,z1404])],[(0,[z87,z1,z3,z4,z306,z6]),(0,[z1,z2,z4,z88,z17,z6]),(0,[z36,z1,z4,z258,z5,z6]),(0,[z2,z3,z4,z364,z6,z310])],[(0,[z1405,z1,z2,z4,z5,z6]),(0,[z55,z1,z2,z3,z4,z406]),(0,[z1,z2,z166,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1406])],[(0,[z1,z2,z3,z4,z5,z1407]),(0,[z28,z2,z4,z5,z90,z57]),(0,[z1,z857,z101,z4,z5,z6]),(0,[z1408,z2,z3,z4,z5,z6]),(0,[z188,z64,z1,z2,z3,z6])],[(0,[z1,z2,z1409,z4,z5,z6]),(0,[z1,z2,z316,z4,z40,z6]),(0,[z1,z2,z65,z4,z267,z6]),(0,[z1,z2,z382,z4,z227,z6]),(0,[z157,z2,z3,z5,z236,z6]),(0,[z1,z2,z8,z4,z658,z6]),(0,[z1,z2,z4,z1410,z5,z6])],[(0,[z1,z2,z1411,z4,z5,z6]),(0,[z1,z2,z1412,z4,z5,z6]),(0,[z1,z1413,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z869,z6]),(0,[z1,z2,z812,z4,z5,z6]),(0,[z1,z2,z4,z1414,z5,z6])],[(0,[z1,z2,z278,z4,z5,z25]),(0,[z1,z1415,z3,z4,z5,z6]),(0,[z143,z2,z3,z4,z456,z5]),(0,[z2,z3,z507,z4,z533,z5]),(0,[z64,z1,z97,z2,z8,z6]),(0,[z1,z2,z8,z365,z4,z6])]],
   [[(0,[z1,z2,z3,z4,z1416,z190]),(0,[z1,z2,z165,z3,z5,z327]),(0,[z143,z2,z3,z161,z5,z6]),(0,[z1,z2,z8,z4,z248,z6])],[(0,[z66,z46,z16,z4,z5,z6]),(0,[z24,z911,z3,z4,z5,z6]),(0,[z1,z2,z302,z5,z327,z6]),(0,[z1,z2,z4,z958,z5,z6]),(0,[z1,z2,z4,z5,z6,z1417]),(0,[z1,z2,z1418,z4,z5,z6])],[(0,[z1,z2,z4,z1419,z5,z6]),(0,[z1,z2,z47,z4,z1420,z6]),(0,[z1,z2,z47,z4,z5,z262]),(0,[z474,z1,z2,z47,z5,z6]),(0,[z14,z2,z99,z5,z17,z6]),(0,[z1,z2,z1421,z4,z5,z6]),(0,[z1,z4,z5,z17,z6,z186]),(0,[z157,z1,z2,z8,z5,z6]),(0,[z1,z56,z417,z4,z5,z298]),(0,[z1,z2,z3,z1422,z5,z6]),(0,[z1,z447,z32,z3,z4,z102])],[(0,[z1423,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1424]),(0,[z1425,z1,z2,z4,z5,z6]),(0,[z504,z28,z2,z4,z5,z57]),(0,[z1426,z2,z3,z4,z5,z6]),(0,[z1,z56,z3,z4,z5,z298])],[(0,[z1,z3,z4,z5,z6,z186]),(0,[z1,z2,z1427,z4,z5,z6]),(0,[z1,z2,z4,z1271,z227,z6]),(0,[z1,z2,z4,z5,z1428,z6]),(0,[z742,z2,z8,z4,z5,z6]),(0,[z1,z2,z4,z5,z1429,z6])],[(0,[z60,z1,z2,z4,z5,z29]),(0,[z1,z3,z4,z5,z6,z1430]),(0,[z1,z2,z4,z5,z1431,z6]),(0,[z1,z2,z1432,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1433]),(0,[z1,z2,z3,z4,z364,z133])],[(0,[z1,z4,z70,z5,z43,z6]),(0,[z1307,z1,z2,z3,z5,z6]),(0,[z1,z2,z32,z4,z5,z369])],[(0,[z1,z2,z1434,z4,z5,z6]),(0,[z2,z242,z16,z4,z5,z6]),(0,[z1,z2,z16,z4,z1328,z6]),(0,[z1,z2,z1435,z4,z5,z6]),(0,[z1,z2,z4,z5,z1436,z6]),(0,[z75,z1,z3,z4,z40,z138]),(0,[z1,z2,z1437,z4,z364,z6])],[(0,[z7,z24,z104,z4,z5,z6]),(0,[z1,z2,z165,z4,z5,z17]),(0,[z2,z3,z4,z5,z6,z787]),(0,[z2,z3,z50,z5,z310,z11])],[(0,[z1,z2,z4,z5,z17,z598]),(0,[z254,z1,z97,z2,z3,z6]),(0,[z410,z1,z32,z3,z4,z5])],[(0,[z34,z2,z753,z4,z5,z6]),(0,[z14,z2,z415,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1438]),(0,[z110,z1,z2,z653,z5,z6]),(0,[z1255,z1,z2,z3,z4,z5]),(0,[z355,z1,z2,z561,z5,z6]),(0,[z1,z2,z4,z5,z6,z1439])],[(0,[z1,z2,z990,z3,z4,z5]),(0,[z426,z2,z3,z4,z19,z6]),(0,[z1,z2,z4,z1440,z5,z6])],[(0,[z1,z2,z107,z301,z5,z6]),(0,[z1,z2,z4,z267,z102,z6]),(0,[z1,z2,z1441,z4,z5,z6])],[(0,[z66,z46,z4,z70,z5,z6]),(0,[z1,z2,z4,z5,z728,z25]),(0,[z1,z2,z3,z1442,z5,z6]),(0,[z1,z2,z8,z4,z49,z6])],[(0,[z1,z2,z1443,z4,z5,z6]),(0,[z1,z2,z4,z5,z1444,z6]),(0,[z14,z2,z3,z99,z5,z6]),(0,[z75,z1,z625,z2,z4,z5])],[(0,[z1,z2,z316,z4,z5,z6]),(0,[z1,z1445,z2,z4,z5,z6]),(0,[z453,z1,z2,z4,z118,z6]),(0,[z1,z2,z4,z5,z1446,z6]),(0,[z2,z1447,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z315,z4,z158,z6]),(0,[z1,z2,z260,z4,z5,z147]),(0,[z1,z2,z1146,z3,z4,z5]),(0,[z1448,z1,z2,z3,z5,z6]),(0,[z1,z37,z857,z4,z5,z6]),(0,[z0,z1,z72,z3,z5,z6]),(0,[z1,z447,z8,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z25]),(0,[z1,z2,z4,z1449,z5,z6]),(0,[z7,z1,z2,z4,z5,z25]),(0,[z1,z2,z1296,z4,z227,z6])],[(0,[z1,z2,z16,z4,z5,z95]),(0,[z1,z2,z47,z4,z5,z1450]),(0,[z1,z2,z47,z4,z1451,z6]),(0,[z1,z2,z3,z4,z5,z1452]),(0,[z1453,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1454,z6]),(0,[z1,z2,z1455,z4,z5,z6]),(0,[z1,z2,z30,z4,z5,z133])],[(0,[z66,z46,z179,z4,z5,z6]),(0,[z1,z2,z1456,z4,z5,z6]),(0,[z1,z2,z283,z4,z5,z90]),(0,[z1,z2,z866,z3,z4,z5]),(0,[z1,z2,z1305,z4,z88,z6]),(0,[z254,z1,z2,z4,z17,z6]),(0,[z1,z2,z1457,z4,z5,z6]),(0,[z1,z2,z257,z4,z5,z17]),(0,[z474,z1,z2,z70,z5,z6]),(0,[z410,z263,z1,z4,z5,z6])],[(0,[z1,z2,z3,z1458,z5,z6]),(0,[z1,z2,z3,z1459,z5,z6]),(0,[z1,z2,z209,z4,z5,z6]),(0,[z75,z1,z8,z4,z5,z168]),(0,[z1,z2,z3,z4,z731,z6]),(0,[z410,z1,z3,z4,z40,z5]),(0,[z1,z2,z1460,z4,z5,z6]),(0,[z1461,z1,z3,z4,z5,z6])],[(0,[z1,z2,z1256,z4,z158,z6]),(0,[z28,z2,z16,z4,z5,z57]),(0,[z1,z2,z1401,z4,z5,z6]),(0,[z1,z2,z4,z1204,z306,z6])],[(0,[z1,z2,z8,z4,z158,z6]),(0,[z543,z2,z16,z4,z5,z6]),(0,[z1,z2,z47,z4,z111,z6]),(0,[z1,z2,z67,z4,z406,z5]),(0,[z2,z3,z4,z5,z1462,z6]),(0,[z1,z2,z417,z4,z335,z6]),(0,[z110,z1,z2,z621,z5,z6]),(0,[z64,z1,z2,z8,z4,z6]),(0,[z1,z2,z3,z23,z1067,z6])],[(0,[z7,z1,z2,z423,z4,z5]),(0,[z1,z2,z4,z1463,z5,z6]),(0,[z1,z2,z3,z5,z715,z6]),(0,[z1,z1464,z47,z4,z5,z6]),(0,[z55,z7,z2,z4,z44,z6]),(0,[z1465,z1,z2,z4,z5,z6]),(0,[z64,z1,z2,z3,z591,z6]),(0,[z1,z2,z1466,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z17])],[(0,[z1,z2,z3,z4,z5,z1467]),(0,[z113,z1,z3,z4,z138,z6]),(0,[z0,z1,z3,z116,z5,z6]),(0,[z2,z3,z4,z5,z6,z1468]),(0,[z1,z2,z8,z4,z239,z6])],[(0,[z1,z2,z4,z405,z17,z6]),(0,[z1,z2,z3,z4,z5,z1469]),(0,[z1,z47,z4,z5,z43,z6]),(0,[z1,z56,z47,z4,z5,z298]),(0,[z1,z857,z3,z4,z5,z6]),(0,[z1,z2,z417,z4,z340,z6]),(0,[z1,z2,z4,z5,z6,z1470]),(0,[z1,z2,z1471,z4,z5,z6])],[(0,[z1,z2,z4,z1472,z5,z6]),(0,[z2,z16,z4,z5,z618,z6]),(0,[z1,z2,z1473,z4,z5,z6]),(0,[z1,z2,z3,z4,z340,z6]),(0,[z157,z1,z2,z3,z320,z5]),(0,[z7,z1,z2,z4,z340,z6])],[(0,[z353,z2,z16,z4,z5,z6]),(0,[z113,z1,z3,z4,z406,z5]),(0,[z1,z2,z1474,z4,z5,z6]),(0,[z1,z2,z1475,z4,z5,z6])],[(0,[z1,z2,z1476,z4,z5,z6]),(0,[z1,z2,z16,z4,z5,z245]),(0,[z1,z2,z272,z16,z4,z5]),(0,[z2,z16,z4,z5,z236,z6])],[(0,[z1,z2,z1477,z4,z5,z6]),(1,[z2,z3,z4,z869,z6]),(0,[z1,z3,z507,z45,z4,z5])],[(0,[z1,z2,z4,z70,z5,z95]),(0,[z1,z2,z4,z5,z1478,z6]),(0,[z1,z2,z8,z5,z327,z6]),(0,[z1,z2,z18,z4,z369,z6]),(0,[z64,z1,z2,z8,z6,z11]),(0,[z410,z1,z3,z4,z364,z6])],[(0,[z1,z2,z67,z4,z5,z6]),(0,[z1,z2,z16,z1362,z4,z5]),(0,[z7,z1,z4,z5,z43,z6]),(0,[z311,z1,z2,z8,z5,z6])]],
   [[(0,[z1,z2,z3,z1479,z5,z6]),(1,[z1,z2,z3,z1067,z6])],[(0,[z961,z1,z2,z47,z4,z5]),(0,[z311,z1,z2,z165,z3,z5]),(0,[z28,z2,z4,z70,z5,z57])],[(0,[z1,z2,z4,z1480,z5,z6]),(0,[z237,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1481,z6]),(0,[z1,z2,z4,z70,z5,z1348]),(0,[z1,z2,z4,z1482,z5,z6])],[(0,[z1,z2,z1483,z4,z5,z6]),(0,[z2,z3,z4,z5,z869,z6]),(0,[z1,z2,z1484,z4,z5,z6]),(0,[z1,z2,z1485,z4,z5,z6]),(0,[z1,z2,z296,z4,z5,z6]),(0,[z2,z8,z4,z5,z6,z310])],[(0,[z2,z753,z16,z4,z5,z6]),(0,[z60,z1,z2,z32,z4,z5]),(0,[z60,z1,z2,z4,z5,z17]),(0,[z1,z2,z3,z4,z406,z138]),(0,[z7,z1,z2,z4,z5,z585])],[(0,[z1,z2,z1486,z4,z5,z6]),(0,[z1,z2,z972,z47,z4,z6]),(0,[z143,z2,z144,z4,z5,z29]),(0,[z412,z157,z2,z3,z5,z6]),(0,[z1,z2,z1487,z4,z5,z6]),(0,[z1,z2,z4,z731,z248,z6]),(0,[z1,z2,z1488,z4,z5,z6]),(0,[z263,z1,z2,z50,z5,z11])],[(0,[z1,z2,z1489,z4,z5,z6]),(0,[z1,z2,z343,z16,z4,z5]),(0,[z1,z2,z32,z47,z4,z102]),(0,[z0,z254,z1,z3,z20,z6]),(0,[z1,z2,z4,z5,z1490,z6]),(0,[z157,z1,z2,z441,z3,z5]),(0,[z2,z3,z4,z5,z6,z1491]),(0,[z1,z2,z8,z5,z458,z6])],[(0,[z1,z2,z47,z4,z5,z25]),(0,[z1,z2,z47,z4,z320,z5]),(0,[z1,z2,z4,z726,z5,z6])],[(0,[z1,z2,z32,z4,z5,z147]),(0,[z1,z2,z4,z70,z5,z245]),(0,[z1,z2,z4,z1492,z5,z6]),(0,[z157,z1,z2,z5,z17,z6]),(0,[z859,z1,z2,z4,z5,z6]),(0,[z1,z2,z1493,z4,z5,z6])],[(0,[z55,z2,z3,z4,z405,z6]),(0,[z1,z2,z913,z3,z4,z6]),(0,[z24,z104,z4,z70,z5,z6]),(0,[z1,z2,z3,z4,z1494,z6]),(0,[z366,z1,z2,z3,z4,z5])],[(0,[z1495,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z910,z95]),(0,[z1,z2,z47,z1459,z5,z6]),(0,[z504,z1,z2,z4,z5,z147]),(0,[z7,z1,z2,z272,z4,z5]),(0,[z412,z3,z4,z5,z298,z6]),(0,[z1,z2,z3,z4,z5,z1496])],[(0,[z1,z2,z4,z829,z5,z6]),(0,[z1,z2,z316,z4,z102,z6]),(0,[z113,z64,z1,z3,z4,z6]),(0,[z152,z1,z4,z105,z138,z6]),(0,[z1,z2,z3,z4,z1497,z6]),(0,[z1,z2,z1498,z4,z5,z6])],[(0,[z1,z2,z70,z5,z381,z6]),(0,[z1,z2,z3,z1499,z5,z6]),(0,[z254,z1,z2,z3,z4,z6]),(0,[z1,z2,z4,z5,z1500,z6]),(0,[z7,z1,z2,z1499,z5,z6])],[(0,[z1,z2,z47,z4,z335,z6]),(0,[z14,z2,z3,z235,z5,z6]),(0,[z1,z2,z70,z5,z327,z6]),(0,[z1,z2,z240,z4,z5,z6]),(0,[z1,z2,z4,z5,z369,z6]),(0,[z1,z2,z8,z18,z4,z262]),(0,[z64,z1,z2,z183,z4,z6])],[(0,[z1,z3,z4,z405,z298,z6]),(0,[z21,z7,z1,z2,z4,z5]),(0,[z1,z2,z4,z5,z6,z1501])],[(0,[z795,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z1420,z6]),(0,[z1,z2,z3,z4,z1502,z190]),(0,[z1,z2,z3,z23,z345,z6]),(0,[z1,z2,z8,z4,z256,z6])]],
   [[(0,[z52,z375,z2,z4,z5,z6]),(0,[z1,z2,z372,z4,z5,z6]),(0,[z1,z2,z171,z4,z267,z6]),(0,[z1,z2,z4,z5,z1503,z6]),(0,[z1,z2,z161,z5,z293,z6]),(0,[z1,z2,z1504,z4,z5,z6]),(0,[z1,z2,z1505,z4,z5,z6]),(0,[z1,z2,z1506,z4,z5,z6])],[(0,[z1,z2,z8,z161,z5,z6]),(0,[z373,z64,z2,z3,z5,z6])],[(0,[z1,z2,z47,z4,z345,z6]),(0,[z1,z2,z3,z4,z1502,z6]),(0,[z1,z625,z4,z5,z6,z186])],[(0,[z1,z2,z316,z4,z217,z6]),(0,[z635,z2,z16,z4,z5,z6]),(0,[z143,z7,z2,z4,z5,z29]),(0,[z1,z2,z1507,z4,z5,z6])],[(0,[z66,z46,z3,z4,z158,z6]),(0,[z1,z375,z2,z4,z5,z6]),(0,[z2,z16,z4,z533,z5,z6]),(0,[z1,z3,z4,z5,z1102,z6]),(0,[z1,z2,z3,z4,z1508,z6]),(0,[z1,z2,z1509,z4,z5,z6])],[(0,[z1,z2,z1510,z4,z5,z6]),(0,[z1,z2,z171,z4,z5,z6]),(0,[z64,z1,z2,z3,z4,z406]),(0,[z1,z3,z4,z88,z6,z186]),(0,[z1,z2,z1511,z4,z5,z6]),(0,[z0,z1,z322,z20,z5,z6]),(0,[z1512,z1,z2,z4,z320,z5]),(0,[z64,z1,z2,z3,z621,z6]),(0,[z1,z2,z70,z5,z458,z6]),(0,[z1,z2,z4,z5,z749,z262]),(0,[z1,z2,z4,z364,z1513,z6])],[(0,[z1,z2,z144,z4,z5,z6]),(0,[z1,z56,z2,z3,z4,z306]),(0,[z87,z1,z8,z4,z5,z6]),(0,[z373,z2,z3,z4,z5,z29]),(0,[z1,z2,z748,z4,z5,z6]),(0,[z75,z1,z2,z241,z4,z5]),(0,[z1,z2,z48,z726,z5,z6]),(0,[z573,z1,z2,z8,z4,z6]),(0,[z1,z2,z4,z5,z1514,z6])],[(0,[z1,z2,z4,z1515,z5,z6]),(0,[z1,z2,z185,z4,z5,z6]),(0,[z1,z2,z1516,z4,z5,z6]),(0,[z75,z7,z1,z646,z4,z5])],[(0,[z1,z2,z4,z5,z1517,z6]),(0,[z1,z2,z1518,z4,z5,z6]),(0,[z64,z1,z2,z8,z18,z6]),(0,[z1,z89,z4,z5,z177,z6]),(0,[z1,z2,z3,z23,z364,z6])],[(0,[z1,z2,z3,z4,z1519,z6]),(0,[z412,z2,z1504,z4,z5,z6]),(0,[z1,z2,z441,z3,z4,z335])],[(0,[z113,z1,z47,z4,z5,z6]),(0,[z1,z2,z3,z4,z102,z71]),(0,[z87,z1,z3,z161,z5,z6]),(0,[z1,z2,z1520,z4,z5,z6])],[(0,[z1,z2,z47,z4,z364,z6]),(0,[z157,z1,z2,z105,z5,z6]),(0,[z1,z2,z1521,z4,z5,z6]),(0,[z38,z1,z2,z3,z5,z41])],[(0,[z36,z1,z4,z5,z6,z546])],[(0,[z1,z2,z184,z4,z5,z6]),(0,[z64,z1,z2,z67,z4,z6]),(0,[z1,z2,z1522,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z5,z1450]),(0,[z1,z2,z3,z4,z1451,z6]),(0,[z1,z2,z8,z18,z23,z6]),(0,[z373,z7,z2,z4,z5,z6]),(0,[z1,z2,z296,z4,z102,z6])]],
   [[(0,[z1,z2,z3,z1523,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1524]),(0,[z1,z1525,z3,z4,z5,z6]),(0,[z1526,z1,z2,z4,z5,z6]),(0,[z1,z2,z8,z4,z70,z6]),(0,[z1,z2,z3,z50,z364,z11])],[(0,[z1,z2,z4,z1527,z5,z6])],[(0,[z2,z16,z4,z433,z5,z6]),(0,[z1,z2,z4,z5,z17,z459]),(0,[z1,z2,z3,z306,z381,z6]),(0,[z1,z56,z2,z185,z4,z5]),(0,[z1,z2,z3,z4,z111,z6]),(0,[z1,z2,z365,z4,z70,z6]),(0,[z7,z1,z2,z4,z111,z6])],[(0,[z1,z2,z839,z3,z4,z6]),(0,[z1,z156,z47,z4,z5,z6]),(0,[z1,z1464,z3,z4,z5,z6]),(0,[z1,z2,z1528,z4,z5,z6]),(0,[z1,z2,z1529,z4,z5,z6])],[(0,[z311,z1,z2,z5,z17,z6]),(0,[z1,z2,z4,z70,z162,z6]),(0,[z1530,z1,z2,z4,z5,z6]),(0,[z1,z2,z371,z4,z392,z6]),(0,[z1,z2,z4,z5,z1513,z6])],[(0,[z1,z2,z8,z4,z205,z6]),(0,[z2,z16,z4,z5,z667,z6]),(0,[z1,z2,z3,z4,z1416,z6]),(0,[z311,z1,z2,z67,z5,z6]),(0,[z68,z2,z123,z4,z19,z6]),(0,[z1360,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z5,z404,z11])],[(0,[z1,z2,z4,z5,z1531,z6]),(0,[z1,z2,z4,z5,z1532,z6]),(0,[z1,z2,z4,z5,z1533,z6]),(0,[z1,z2,z3,z4,z5,z1534]),(0,[z486,z2,z4,z5,z17,z6]),(0,[z1535,z1,z2,z4,z5,z6]),(0,[z237,z75,z1,z2,z4,z5])],[(0,[z1,z3,z4,z5,z186,z95]),(0,[z1,z2,z1536,z4,z5,z6]),(0,[z14,z2,z16,z99,z5,z6]),(0,[z68,z1,z2,z3,z4,z406]),(0,[z1,z2,z1537,z4,z5,z6]),(0,[z1,z2,z4,z1538,z5,z6]),(0,[z75,z1,z375,z2,z4,z5]),(0,[z1,z2,z3,z4,z40,z191]),(0,[z1,z2,z4,z5,z1539,z6]),(0,[z1540,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1541,z6]),(0,[z113,z311,z1,z3,z5,z6]),(0,[z1,z2,z4,z5,z6,z1542]),(1,[z1,z2,z3,z5,z909]),(0,[z1,z447,z292,z4,z5,z6])],[(0,[z1,z2,z3,z5,z1543,z6]),(0,[z1,z2,z4,z5,z1544,z6])],[(0,[z1,z2,z8,z4,z178,z6]),(0,[z1,z3,z45,z794,z5,z6]),(0,[z2,z4,z5,z17,z6,z310])],[(0,[z55,z2,z165,z3,z4,z44]),(0,[z263,z1,z2,z4,z5,z6]),(0,[z1,z2,z1545,z4,z5,z6])],[(0,[z1546,z1,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z310]),(0,[z412,z7,z2,z4,z5,z6]),(0,[z1,z2,z4,z1547,z5,z6])],[(0,[z1,z2,z4,z392,z70,z6]),(0,[z1,z2,z441,z4,z70,z5]),(0,[z75,z1,z2,z4,z118,z5]),(0,[z373,z2,z32,z3,z4,z5])],[(0,[z1,z2,z3,z23,z5,z133]),(0,[z1,z2,z3,z4,z845,z125])]],
   [[(0,[z1,z2,z3,z4,z1548,z6]),(0,[z1,z2,z3,z4,z5,z1549]),(0,[z64,z1,z2,z39,z4,z6]),(0,[z1,z2,z78,z4,z5,z369]),(0,[z1,z2,z32,z4,z102,z314])],[(0,[z1,z2,z4,z1361,z158,z6]),(0,[z1,z2,z4,z1550,z5,z6]),(0,[z1,z2,z4,z5,z1551,z6])],[(0,[z1,z2,z47,z4,z5,z133]),(0,[z1,z2,z1552,z4,z5,z6]),(0,[z7,z366,z1,z2,z4,z5]),(0,[z0,z1,z371,z20,z5,z6]),(0,[z1,z985,z3,z4,z5,z6]),(0,[z7,z1,z2,z4,z40,z125]),(0,[z1,z2,z4,z1553,z5,z6]),(0,[z1,z2,z3,z4,z40,z125])],[(0,[z1,z2,z3,z1554,z5,z6]),(0,[z1,z847,z3,z4,z5,z6]),(0,[z1,z2,z974,z4,z5,z6]),(0,[z1,z2,z1555,z4,z5,z6]),(0,[z1,z2,z33,z5,z6,z466])],[(0,[z1,z2,z16,z4,z340,z6]),(0,[z1,z3,z4,z5,z1556,z6]),(0,[z1557,z1,z2,z4,z5,z6]),(0,[z1,z2,z1558,z4,z5,z6]),(0,[z1,z2,z3,z4,z320,z5]),(0,[z7,z1,z2,z4,z320,z5]),(0,[z1,z2,z296,z4,z40,z6]),(0,[z2,z4,z5,z976,z6,z310])],[(0,[z52,z2,z415,z4,z5,z6]),(0,[z642,z2,z16,z4,z5,z6]),(0,[z1,z2,z1559,z4,z5,z6]),(0,[z1,z2,z322,z4,z5,z6]),(0,[z1560,z1,z2,z4,z5,z6]),(0,[z1,z1212,z8,z4,z5,z6]),(0,[z1,z2,z1561,z4,z5,z6]),(0,[z410,z373,z3,z4,z5,z6])],[(0,[z1,z2,z1562,z4,z5,z6]),(0,[z1,z2,z1563,z4,z5,z6])],[(0,[z1,z2,z4,z5,z1564,z6]),(0,[z7,z1,z447,z4,z5,z6]),(0,[z263,z2,z4,z5,z6,z310])],[(0,[z1,z2,z4,z5,z1565,z6]),(0,[z1,z2,z4,z5,z1566,z6]),(0,[z1,z2,z4,z5,z1567,z6]),(0,[z1,z2,z3,z4,z102,z133])],[(0,[z1,z2,z1568,z4,z5,z6]),(0,[z1,z2,z4,z5,z1235,z6]),(0,[z1,z2,z54,z4,z345,z6]),(0,[z1,z2,z3,z4,z1000,z6]),(0,[z282,z1,z9,z4,z5,z6]),(0,[z373,z2,z3,z4,z40,z5])],[(0,[z1,z2,z3,z4,z1569,z6]),(0,[z1,z2,z4,z5,z1570,z6]),(0,[z1,z1571,z47,z4,z5,z6]),(0,[z1,z2,z1572,z4,z5,z6]),(0,[z1,z2,z4,z1573,z5,z6]),(0,[z1,z2,z3,z1574,z4,z5]),(0,[z1,z2,z3,z4,z335,z6]),(0,[z7,z1,z2,z4,z335,z6])],[(0,[z1,z2,z1575,z4,z5,z6]),(0,[z1,z2,z4,z1576,z5,z6]),(0,[z1,z2,z5,z381,z17,z6]),(0,[z152,z157,z1,z3,z138,z6]),(0,[z7,z1,z56,z2,z4,z5]),(0,[z1,z2,z1577,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z194])],[(0,[z1,z2,z4,z5,z17,z394]),(0,[z1,z266,z3,z4,z138,z6])],[(0,[z1,z2,z1578,z4,z5,z6]),(0,[z1,z1579,z2,z4,z5,z6]),(0,[z412,z2,z3,z4,z320,z5]),(0,[z1,z2,z1580,z4,z5,z6]),(0,[z1,z2,z1581,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1582,z6]),(0,[z1,z299,z3,z4,z138,z6]),(0,[z1,z2,z8,z4,z118,z6])],[(0,[z1,z2,z3,z4,z5,z1583]),(0,[z1342,z1,z2,z16,z4,z5]),(0,[z1,z2,z3,z4,z345,z6]),(0,[z7,z1,z2,z4,z345,z6]),(0,[z28,z2,z8,z4,z5,z57]),(0,[z153,z2,z3,z4,z5,z57]),(0,[z366,z1,z96,z101,z4,z5]),(0,[z1,z2,z726,z81,z5,z6]),(0,[z1,z156,z3,z4,z40,z6])]],
   [[(0,[z1,z2,z4,z70,z340,z6]),(0,[z155,z2,z415,z4,z5,z6]),(0,[z1,z2,z1584,z4,z5,z6])],[(0,[z2,z4,z5,z90,z6,z80]),(0,[z2,z415,z47,z4,z5,z6]),(0,[z1,z2,z3,z861,z5,z6]),(0,[z1,z2,z1585,z4,z5,z6])],[(0,[z1,z2,z272,z47,z4,z5]),(0,[z1586,z1,z2,z4,z5,z6]),(0,[z1,z2,z1587,z3,z4,z5]),(0,[z1,z2,z272,z371,z4,z5]),(0,[z1,z2,z272,z3,z4,z392]),(0,[z1,z2,z8,z655,z4,z6]),(0,[z1,z2,z3,z40,z5,z458]),(0,[z474,z1,z2,z183,z5,z6])],[(0,[z1,z2,z1588,z4,z5,z6]),(0,[z237,z873,z2,z4,z5,z6]),(0,[z1,z3,z4,z5,z1236,z133]),(0,[z373,z2,z3,z4,z364,z6]),(0,[z1,z2,z1589,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1590,z6]),(0,[z60,z1,z2,z4,z5,z90]),(0,[z2,z3,z4,z869,z44,z6]),(0,[z143,z2,z4,z5,z6,z80]),(0,[z1,z2,z1591,z4,z5,z6]),(0,[z830,z1,z3,z4,z5,z133])],[(0,[z1,z2,z1592,z4,z5,z6]),(0,[z243,z1,z3,z4,z138,z6])],[(0,[z1,z2,z4,z433,z5,z6]),(0,[z1,z1593,z3,z4,z5,z6]),(0,[z75,z1,z4,z5,z13,z168])],[(0,[z113,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1594,z5]),(0,[z24,z104,z8,z4,z5,z6]),(0,[z1,z716,z47,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z246]),(0,[z75,z7,z1,z45,z4,z5]),(0,[z1595,z2,z3,z4,z5,z6]),(0,[z573,z1,z2,z5,z460,z6]),(0,[z474,z1,z2,z5,z314,z6])],[(0,[z1,z3,z4,z5,z43,z6]),(0,[z60,z1,z56,z2,z4,z5]),(0,[z1,z2,z4,z5,z147,z57]),(0,[z1,z2,z47,z4,z40,z125]),(0,[z2,z3,z5,z273,z236,z6]),(0,[z1,z2,z8,z4,z222,z6]),(0,[z7,z1,z2,z4,z364,z6]),(0,[z1,z2,z3,z4,z364,z6]),(0,[z410,z1,z3,z23,z5,z6])],[(0,[z1,z2,z16,z4,z5,z262]),(0,[z1,z2,z47,z4,z406,z5]),(0,[z2,z1427,z4,z533,z5,z6]),(0,[z1,z2,z166,z507,z4,z5]),(0,[z373,z2,z1498,z4,z5,z6])],[(0,[z1,z2,z4,z5,z1596,z6]),(0,[z1,z2,z4,z1597,z5,z6]),(0,[z1011,z1,z2,z3,z4,z6]),(0,[z373,z2,z3,z23,z5,z6])],[(0,[z1,z1598,z2,z4,z5,z6]),(0,[z60,z1,z2,z4,z40,z5]),(0,[z410,z1,z47,z4,z5,z6]),(0,[z143,z2,z4,z5,z293,z29]),(0,[z1,z2,z1599,z4,z5,z6])],[(0,[z362,z1,z647,z4,z5,z6]),(0,[z2,z47,z4,z5,z236,z6]),(0,[z1,z2,z3,z23,z5,z190]),(0,[z395,z366,z1,z2,z4,z5]),(0,[z1600,z2,z3,z4,z5,z6]),(0,[z75,z1,z3,z4,z530,z5])],[(0,[z1,z2,z4,z1601,z5,z6]),(0,[z1602,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z146]),(0,[z1,z2,z183,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z133]),(0,[z474,z1,z2,z32,z3,z102])],[(0,[z1,z2,z3,z4,z5,z1603]),(0,[z157,z1,z2,z408,z5,z6]),(0,[z1,z56,z2,z4,z5,z285])],[(0,[z1,z2,z3,z4,z5,z1604]),(0,[z1,z2,z4,z70,z427,z6]),(0,[z1,z2,z47,z4,z5,z190]),(0,[z1,z2,z3,z4,z5,z909])]],
   [[(0,[z1,z1053,z2,z4,z5,z95]),(0,[z24,z3,z4,z5,z12,z6]),(0,[z1364,z1,z2,z4,z306,z6]),(0,[z0,z1,z3,z507,z20,z5]),(0,[z1,z2,z4,z5,z1605,z6]),(0,[z1,z2,z4,z1606,z5,z6])],[(0,[z1,z2,z1607,z4,z5,z6]),(0,[z1,z2,z1608,z4,z5,z6]),(0,[z1,z156,z3,z4,z5,z6]),(0,[z410,z1,z3,z50,z5,z11]),(0,[z1,z2,z32,z292,z4,z102])],[(0,[z1,z2,z47,z4,z5,z6]),(0,[z1,z2,z78,z4,z5,z147]),(0,[z55,z2,z3,z4,z44,z6]),(0,[z1,z2,z371,z4,z5,z6]),(0,[z1,z2,z3,z4,z392,z6]),(0,[z7,z1,z2,z4,z392,z6]),(0,[z1,z2,z4,z5,z77,z17]),(0,[z1,z2,z4,z5,z6,z1609]),(0,[z1,z2,z4,z5,z854,z133])],[(0,[z799,z1,z3,z4,z5,z190]),(0,[z1,z2,z1610,z4,z5,z6]),(0,[z1,z2,z4,z1379,z5,z6]),(0,[z1,z447,z4,z5,z17,z6]),(0,[z64,z1,z2,z3,z681,z6])],[(0,[z1,z2,z47,z740,z5,z6]),(0,[z1,z2,z1611,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z228]),(0,[z1,z2,z3,z1612,z5,z6]),(0,[z1,z2,z1613,z4,z5,z6])],[(0,[z1,z2,z448,z4,z5,z190]),(0,[z1,z1614,z3,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z213]),(0,[z75,z1,z3,z4,z335,z6]),(0,[z1,z2,z30,z4,z5,z6]),(0,[z1,z2,z4,z70,z5,z262])],[(0,[z7,z1,z156,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z108])],[(0,[z1,z2,z4,z5,z1615,z6]),(0,[z1,z2,z4,z1616,z5,z6]),(0,[z75,z1,z4,z5,z17,z168]),(0,[z7,z1,z2,z4,z5,z238]),(0,[z1,z2,z4,z70,z6,z363])],[(0,[z1,z2,z3,z4,z1617,z405]),(0,[z66,z911,z3,z4,z5,z6]),(0,[z1,z2,z448,z4,z5,z6]),(0,[z1618,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z4,z5,z589]),(0,[z1,z2,z280,z8,z4,z6]),(0,[z7,z1,z2,z50,z5,z11]),(0,[z1,z2,z3,z50,z5,z11])],[(0,[z1,z2,z3,z4,z924,z5]),(0,[z1,z2,z801,z4,z5,z6]),(0,[z1619,z1,z2,z3,z5,z6]),(0,[z366,z1,z2,z4,z5,z17]),(0,[z64,z1,z2,z3,z687,z6]),(0,[z486,z2,z166,z4,z5,z6]),(0,[z1,z2,z8,z880,z4,z5]),(0,[z318,z1,z2,z8,z4,z6])],[(0,[z1,z67,z4,z5,z43,z6]),(0,[z1,z2,z1620,z4,z5,z6]),(0,[z1,z2,z3,z4,z1621,z6])],[(0,[z1,z2,z4,z1622,z5,z6]),(0,[z1,z2,z4,z5,z1623,z6]),(0,[z64,z7,z1,z2,z180,z6])],[(0,[z1,z2,z3,z1458,z405,z6]),(0,[z1,z2,z4,z5,z293,z6]),(0,[z873,z2,z8,z4,z5,z6]),(0,[z1,z2,z4,z94,z5,z17])],[(0,[z1,z2,z16,z4,z111,z6]),(0,[z568,z2,z47,z4,z5,z6]),(0,[z2,z415,z4,z5,z6,z29]),(0,[z7,z1,z97,z45,z5,z6]),(0,[z1,z2,z8,z18,z4,z133])],[(0,[z1,z2,z1624,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1625]),(0,[z28,z2,z328,z4,z5,z57]),(0,[z2,z4,z5,z148,z6,z310]),(0,[z1,z2,z1626,z4,z5,z6])],[(0,[z1,z2,z360,z4,z391,z6]),(0,[z1,z2,z3,z4,z1627,z6]),(0,[z0,z1,z3,z20,z5,z6]),(0,[z1,z56,z478,z3,z4,z5]),(0,[z1,z2,z4,z5,z1628,z6]),(0,[z7,z1,z2,z4,z5,z133]),(0,[z1,z2,z3,z4,z5,z133]),(0,[z1629,z2,z3,z4,z5,z6]),(0,[z1,z2,z1630,z4,z5,z6])]],
   [[(0,[z1,z56,z16,z4,z5,z298]),(0,[z915,z254,z1,z2,z4,z6]),(0,[z1,z2,z3,z4,z1631,z6]),(0,[z1512,z1,z2,z4,z5,z6]),(0,[z1,z2,z1632,z4,z5,z6])],[(0,[z1,z2,z1633,z4,z5,z6]),(0,[z1,z2,z3,z4,z802,z6]),(0,[z1,z8,z4,z5,z43,z6]),(0,[z1,z2,z4,z1634,z5,z6]),(0,[z157,z1,z2,z3,z102,z6]),(0,[z1,z2,z4,z5,z1635,z6]),(0,[z1,z2,z365,z33,z4,z6]),(0,[z1,z2,z78,z4,z5,z777]),(0,[z1,z2,z1437,z4,z5,z6])],[(0,[z1,z2,z4,z1472,z405,z6]),(0,[z1,z2,z3,z5,z1636,z6]),(0,[z1,z2,z1637,z4,z5,z6]),(0,[z2,z16,z4,z5,z6,z22]),(0,[z1,z2,z3,z4,z306,z11]),(0,[z1,z742,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1617,z5]),(0,[z1,z2,z165,z16,z4,z5]),(0,[z60,z1,z2,z4,z5,z108]),(0,[z1,z2,z165,z4,z302,z5]),(0,[z152,z7,z1,z4,z138,z6])],[(0,[z1,z2,z1638,z4,z5,z6]),(0,[z1,z2,z1639,z4,z5,z6]),(0,[z443,z2,z3,z4,z44,z6]),(0,[z1,z2,z8,z295,z4,z6]),(0,[z1,z2,z4,z5,z6,z777])],[(0,[z1,z2,z3,z4,z5,z1640]),(0,[z1,z2,z1641,z4,z5,z6]),(0,[z1,z2,z3,z5,z1642,z6]),(0,[z1,z2,z1643,z3,z4,z5])],[(0,[z1,z2,z1644,z4,z5,z6]),(0,[z1,z2,z3,z1645,z5,z6]),(0,[z237,z1,z2,z4,z49,z6]),(0,[z7,z1,z2,z1645,z5,z6]),(0,[z1,z2,z32,z183,z4,z102])],[(0,[z1,z2,z3,z1646,z5,z6]),(0,[z1,z1571,z3,z4,z5,z6]),(0,[z1,z2,z1647,z4,z5,z6]),(0,[z1,z2,z4,z1648,z5,z6])],[(0,[z66,z46,z315,z4,z5,z6]),(0,[z55,z2,z47,z4,z44,z6]),(0,[z1,z2,z47,z4,z392,z6])],[(0,[z1,z96,z343,z101,z4,z5]),(0,[z1,z56,z545,z3,z4,z5]),(0,[z1,z2,z3,z4,z1067,z6])],[(0,[z1,z2,z1108,z3,z4,z5]),(0,[z1,z2,z48,z627,z5,z6]),(0,[z1,z1649,z3,z4,z5,z6])],[(0,[z739,z1,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z1650,z6]),(0,[z1,z2,z247,z502,z5,z6])],[(0,[z113,z1,z3,z4,z405,z6]),(0,[z1,z2,z1651,z4,z5,z6]),(0,[z2,z16,z4,z61,z5,z6]),(0,[z64,z1,z2,z16,z180,z6]),(0,[z1,z4,z5,z43,z17,z6]),(0,[z1,z56,z4,z70,z5,z298])],[(0,[z1,z2,z278,z4,z5,z6]),(0,[z1,z2,z8,z4,z288,z6]),(0,[z800,z1,z47,z4,z5,z6]),(0,[z1,z2,z3,z5,z797,z6]),(0,[z1,z2,z1652,z3,z4,z5]),(0,[z1,z2,z4,z111,z17,z6]),(0,[z1,z2,z8,z4,z291,z6]),(0,[z1,z2,z1653,z4,z5,z6]),(0,[z1,z156,z3,z4,z102,z6])],[(0,[z66,z46,z8,z4,z5,z6]),(0,[z1,z2,z16,z4,z5,z25]),(0,[z1,z2,z16,z4,z320,z5]),(0,[z1,z2,z1311,z16,z4,z5]),(0,[z1,z2,z47,z50,z5,z11]),(0,[z1,z2,z4,z5,z1654,z6]),(0,[z143,z2,z3,z4,z5,z29]),(0,[z1,z2,z1655,z4,z5,z6]),(0,[z1,z2,z272,z1591,z4,z5]),(0,[z152,z1,z3,z273,z138,z6]),(0,[z1,z2,z105,z5,z273,z6]),(0,[z1656,z2,z3,z4,z5,z6]),(0,[z474,z1,z2,z8,z5,z6])],[(0,[z1,z2,z1657,z4,z5,z6]),(0,[z1,z2,z1658,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 483) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 483).take 470) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 953).take 480) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1433).take 201) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1634)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [483, 470, 480, 201] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 102).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 102).take 100).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 202).take 110).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 312).take 103).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 415).take 97).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [102, 100, 110, 103, 97] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_nil pcend)))))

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

end PEqualNP.Outside.L_meta_83545

theorem PEqualNP.Outside.L_meta_83545 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939033088 * 2 ^ 32 + 3904954368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939033088 * 2 ^ 32 + 3904954368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83545.solve