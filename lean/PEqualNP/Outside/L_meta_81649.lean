import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81649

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
  Nat.testBit (3941132480 * 2 ^ 32 + 3936938112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0xa0c3637803361b60#64 ++ 0x05061b1bc019b0db#64 ++ 0xe7c7e7f81ffe3ffe#64 ++ 0xff3e3f3fc0fff1ff#64 : BitVec 256),
   (0x0a18a8ab688ac5a8#64 ++ 0x0850c5455b44562d#64 ++ 0xfa38f8ffe88fc7f7#64 ++ 0x7fd1c7c7ff447e3f#64 : BitVec 256),
   (0x542d1515b0d168c4#64 ++ 0x12a168a8ad868b46#64 ++ 0xfc3f1f1ff0f1f8fb#64 ++ 0xbfe1f8f8ff878fc7#64 : BitVec 256),
   (0x1f401ec0dd01b602#64 ++ 0x40fa00f606e80db0#64 ++ 0xffc01fe0ff01ff03#64 ++ 0xd7fe00ff07f80ff8#64 : BitVec 256),
   (0x5fbec000feec0001#64 ++ 0x22fdf60007f76000#64 ++ 0x5fffe000fffe001c#64 ++ 0x1affff0007fff000#64 : BitVec 256),
   (0x9ff7fffe00000000#64 ++ 0xfcffbffff0000000#64 ++ 0x9fffffff00000000#64 ++ 0x1cfffffff8000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z1 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z2 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z3 : W := mkw 0x556d1755b5d17ac6 0x52ab68baadae8bd6 0xfdff1f1ff7f1f8fb 0xbfeff8f8ffbf8fc7

def z4 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0x5fffe000fffe001c 0x1affff0007fff000

def z5 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0x9fffffff00000000 0x1cfffffff8000000

def z6 : W := mkw 0xa0c3637803361b60 0x05061b1bc019b0db 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z7 : W := mkw 0x0018a02b208a41a8 0x0800c5015904520d 0x0038e01f008e00f4 0x2801c700f8047007

def z8 : W := mkw 0x0082400002240000 0x0004120000112000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z9 : W := mkw 0x0010a02a00000000 0x0800850150000000 0x0038e01f00000000 0x0801c700f8000000

def z10 : W := mkw 0x0a10a8aa00000000 0x0850854550000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z11 : W := mkw 0x00080001688ac5a8 0x000040000b44562d 0x60000000e88fc7f7 0x6300000007447e3f

def z12 : W := mkw 0x1425151400000000 0x10a128a8a0000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z13 : W := mkw 0x1f401ec000000000 0x40fa00f600000000 0x9fc01fe000000000 0x14fe00ff00000000

def z14 : W := mkw 0xa041237801121b60 0x0502091bc00890db 0xa00007f800003fe2 0xe500003fc00001ff

def z15 : W := mkw 0x0b92c0004e2c0001 0x205c960002716000 0x03c0e0000f0e0004 0x001e070000787000

def z16 : W := mkw 0x9ff7fffedd01b602 0xfcffbffff6e80db0 0xffffffffff01ff03 0xdffffffffff80ff8

def z17 : W := mkw 0x40080001b0d168c4 0x020040000d868b46 0x60000000f0f1f8fb 0xa300000007878fc7

def z18 : W := mkw 0x80c2626800000000 0x0406131340000000 0x03c0e0e000000000 0x001e070700000000

def z19 : W := mkw 0x1f349c8600000000 0xf8f9a4e430000000 0x1838180700000000 0x00c1c0c038000000

def z20 : W := mkw 0x5f3c8000fcc80001 0x22f9e40007e64000 0x18380000e0000000 0x00c1c00007000000

def z21 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0x64070700f0f1f8fb 0xa320383807878fc7

def z22 : W := mkw 0xf4ef777db3f77be4 0x17a77bbbed9fbbdf 0xffffffffffffffff 0xffffffffffffffff

def z23 : W := mkw 0x4a188000feec0001 0x0250c40007f76000 0x5a38e000fffe001c 0x1ad1c70007fff000

def z24 : W := mkw 0x40080000feec0001 0x0200400007f76000 0x40000000fffe001c 0x0200000007fff000

def z25 : W := mkw 0x00080001208a41a8 0x000040000904520d 0x00000000008e00f4 0x2000000000047007

def z26 : W := mkw 0xbfc37ff803361b60 0x45fe1bffc019b0db 0xffc7fff81ffe3ffe 0xfffe3fffc0fff1ff

def z27 : W := mkw 0xbff7fffe03361b60 0xfdffbffff019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z28 : W := mkw 0x0008000120804080 0x0000400009040204 0xf838181fe081c0f3 0x3fc1c0c0ff040e07

def z29 : W := mkw 0xa0c3435003341a40 0x05061a1a8019a0d2 0x05c7070017703808 0x802e383800bb81c0

def z30 : W := mkw 0x0b400ac04d009602 0x405a0056026804b0 0x03c000e00f000700 0x401e000700780038

def z31 : W := mkw 0x402d011520d048c4 0x12016808a9068246 0x003f001f00f000f8 0x2801f800f8078007

def z32 : W := mkw 0x9fffffff208a41a8 0xfcfffffff904520d 0x9fffffff008e00f4 0x3cfffffff8047007

def z33 : W := mkw 0x0a18800068880000 0x0050c40003444000 0x5a38e000e88e0014 0x1ad1c70007447000

def z34 : W := mkw 0x00401ec00101b602 0x400200f600080db0 0xa0001fe00001ff03 0xc50000ff00000ff8

def z35 : W := mkw 0x00000000dd01b602 0x0000000006e80db0 0x60000000ff01ff03 0xc300000007f80ff8

def z36 : W := mkw 0x1540164095013202 0x40aa00b204a80990 0x05c0070017003800 0x802e003800b801c0

def z37 : W := mkw 0x1f58beebfd8bf7aa 0x48fac5f75fec5fbd 0xfff8ffffff8ffff7 0xffffc7fffffc7fff

def z38 : W := mkw 0x5fb6c000de6c0001 0x22fdb60006f36000 0x07c7e0001f7e000c 0x003e3f0000fbf000

def z39 : W := mkw 0x000008830000c488 0x0800004418000624 0x000018070001c001 0x000000c038000e00

def z40 : W := mkw 0x80c3637800000000 0x04061b1bc0000000 0x87c7e7f800000000 0x1c3e3f3fc0000000

def z41 : W := mkw 0x9fffffff688ac5a8 0xfcfffffffb44562d 0xffffffffe88fc7f7 0x7fffffffff447e3f

def z42 : W := mkw 0x542d0115b0d048c4 0x12a16808ad868246 0x5c3f001ff0f000f8 0x3ae1f800ff878007

def z43 : W := mkw 0x5ffec240ffec1201 0x22fff61207ff6090 0xffffe7e0fffe3f1e 0xdfffff3f07fff1f8

def z44 : W := mkw 0x8bd2eaea00000000 0xec5e975750000000 0x03c0e0e000000000 0x001e070700000000

def z45 : W := mkw 0x54ae4000b2e40000 0x02a5720005972000 0x5fffe000fffe001c 0x1affff0007fff000

def z46 : W := mkw 0x5fbec001feeec5a9 0x22fdf6000ff7762d 0x7fffe000ffffc7ff 0x7bffff0007fffe3f

def z47 : W := mkw 0x80b7e13e00000000 0xbc05bf09f0000000 0x003fe01f00000000 0x0801ff00f8000000

def z48 : W := mkw 0xd4bff53fb0d168c4 0xbea5ffa9fd868b46 0xfc3fff1ff0f1f8fb 0xbfe1fff8ff878fc7

def z49 : W := mkw 0x8041237800000000 0x0402091bc0000000 0x800007f800000000 0x0400003fc0000000

def z50 : W := mkw 0xa0b7e13e02360960 0xbd05bf09f011b04b 0x003fe01f00fe00fc 0x2801ff00f807f007

def z51 : W := mkw 0x8ab7e9be00000000 0xbc55bf4df0000000 0x9a3ff8ff00000000 0x1cd1ffc7f8000000

def z52 : W := mkw 0x5e3d9515f8d968c4 0x12f1eca8afc6cb46 0xfe3fff1ff8fff8ff 0xbff1fff8ffc7ffc7

def z53 : W := mkw 0x5fbec883feecc489 0x2afdf6441ff76624 0x5ffff807ffffc01d 0x1affffc03ffffe00

def z54 : W := mkw 0x0092c000022c0001 0x2004960000116000 0x0000e000000e0004 0x0000070000007000

def z55 : W := mkw 0x8092e02a00000000 0xac04970150000000 0x0000e00000000000 0x0000070000000000

def z56 : W := mkw 0x1fbec00068880000 0x20fdf60003444000 0x5fffe000e88e0014 0x1affff0007447000

def z57 : W := mkw 0x40080001b0d168c4 0x020040000d868b46 0xf838181ff0f1f8fb 0xbfc1c0c0ff878fc7

def z58 : W := mkw 0x8001213e00000000 0x9c000909f0000000 0x0000001f00000000 0x00000000f8000000

def z59 : W := mkw 0x40bec00022ec0001 0x2205f60001176000 0x003fe00000fe001c 0x0801ff000007f000

def z60 : W := mkw 0x80413ffe0101b602 0xdc0209fff0080db0 0xa0001fff0001ff03 0xc50000fff8000ff8

def z61 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z62 : W := mkw 0xa0c2626803261320 0x0506131340193099 0x03c0e0e00f0e0704 0x401e070700787038

def z63 : W := mkw 0x8bd2eaea00000000 0xec5e975750000000 0x9bf8f8ff00000000 0x1cdfc7c7f8000000

def z64 : W := mkw 0x0a10a8aa480a8528 0x0850854552405429 0x9a38f8ff080e0704 0x5cd1c7c7f8407038

def z65 : W := mkw 0xaa59abfb699adfe8 0x0d52cd5fdb4cd6ff 0xfa38ffffe88ffff7 0xffd1c7ffff447fff

def z66 : W := mkw 0x0140024005001202 0x400a001200280090 0x01c0000007000000 0x000e000000380000

def z67 : W := mkw 0x5fbedc80feeda403 0x62fdf6e407f76d20 0x5ffff800ffffc01d 0x1affffc007fffe00

def z68 : W := mkw 0xd5e7575490512844 0xf6af3abaa4828942 0x05c7070010703808 0x802e3838008381c0

def z69 : W := mkw 0x5f6d1fd5fdd1fec6 0x52fb68feafee8ff6 0xffff1ffffff1fffb 0xfffff8ffffff8fff

def z70 : W := mkw 0x9f75bffe00000000 0xfcfbadfff0000000 0x98381fff00000000 0x04c1c0fff8000000

def z71 : W := mkw 0xa0c3637803361b60 0x05061b1bc019b0db 0x07c7e7e01f7e3f0c 0xc03e3f3f00fbf1f8

def z72 : W := mkw 0xdfffffffb0d168c4 0xfefffffffd868b46 0xfffffffff0f1f8fb 0xbfffffffff878fc7

def z73 : W := mkw 0x55a6400096640001 0x22ad320004b32000 0x05c7000017700008 0x002e380000bb8000

def z74 : W := mkw 0x0000000048008400 0x0000000002400420 0x60000000e801c703 0x4300000007400e38

def z75 : W := mkw 0x0a10a8ab0002c5a8 0x085085455800162d 0xba38f8ff0001c7e3 0x7dd1c7c7f8000e3f

def z76 : W := mkw 0x5ffedec0ffedb603 0x62fff6f607ff6db0 0xffffffe0ffffff1f 0xdfffffff07fffff8

def z77 : W := mkw 0x00011515001168c4 0x100008a8a8008b46 0xa0001f1f0001f8e3 0xa50000f8f8000fc7

def z78 : W := mkw 0x0b10888200000000 0xe858844410000000 0x0000000000000000 0x0000000000000000

def z79 : W := mkw 0x5424140490412004 0x12a120a024820900 0x0000000000000000 0x0000000000000000

def z80 : W := mkw 0x0a18800068880000 0x0050c40003444000 0x18380000e0000000 0x00c1c00007000000

def z81 : W := mkw 0x1540164095013202 0x40aa00b204a80990 0xe7c007e01f003f02 0xd73e003f00f801f8

def z82 : W := mkw 0x0b92c0004e2c0001 0x205c960002716000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z83 : W := mkw 0x542c1405b0c16084 0x12a160a02d860b04 0x18381807e001c001 0x00c1c0c03f000e00

def z84 : W := mkw 0x0000202800020120 0x0000010140001009 0x0000e018008e00f4 0x28000700c0047007

def z85 : W := mkw 0xa083613802360960 0x05041b09c011b04b 0x0007e01800fe00fc 0x28003f00c007f007

def z86 : W := mkw 0x9ff7dfd600000000 0xfcffbefeb0000000 0x1dff1f0700000000 0x00eff8f838000000

def z87 : W := mkw 0xabc36bf84f369f62 0x455e1b5fc279b4fb 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z88 : W := mkw 0x60080000fffe1b61 0x0300400007fff0db 0x60000000fffe3ffe 0xe300000007fff1ff

def z89 : W := mkw 0x0000202800020120 0x0000010140001009 0xe200e0f8088e07f6 0x7f100707c044703f

def z90 : W := mkw 0xdffffffefeec0001 0xfefffffff7f76000 0xdffffffffffe001c 0x1efffffffffff000

def z91 : W := mkw 0x0082400000000000 0x0004120000000000 0x07c7e00000000000 0x183e3f0000000000

def z92 : W := mkw 0x0b92e8aa4e2e8529 0x285c974552717429 0x03c0e0e00f0e0704 0x401e070700787038

def z93 : W := mkw 0xffffc350fffc1a41 0x27fffe1a87ffe0d2 0x5fffe700fffe381c 0x9affff3807fff1c0

def z94 : W := mkw 0x1f481ec1fd8bf7aa 0x40fa40f60fec5fbd 0xffc01fe0ff8ffff7 0xf7fe00ff07fc7fff

def z95 : W := mkw 0xa0412bfb0112dfe8 0x0d02095fd80896ff 0xa0001fff0001ffe3 0xe50000fff8000fff

def z96 : W := mkw 0x1400140090012000 0x00a000a004800900 0xfc001f00f001f803 0x97e000f807800fc0

def z97 : W := mkw 0x8bf7ebfe00000000 0xfc5fbf5ff0000000 0x03ffe0ff00000000 0x081fff07f8000000

def z98 : W := mkw 0x1424140400000000 0x10a120a020000000 0x1838180700000000 0x00c1c0c038000000

def z99 : W := mkw 0x0001011000100840 0x0000080880008042 0xe407071810f038fa 0xbf203838c08781c7

def z100 : W := mkw 0x9ff7fffe00100840 0xfcffbffff0008042 0xffffffff10f038fa 0xbffffffff88781c7

def z101 : W := mkw 0x1fb6c00002240000 0x20fdb60000112000 0x5fffe0001ffe001c 0x1affff0000fff000

def z102 : W := mkw 0x5425151490512844 0x12a128a8a4828942 0x0407070010703808 0x80203838008381c0

def z103 : W := mkw 0x5fbee8abfeeec5a9 0x2afdf7455ff7762d 0xfffff8ffffffc7ff 0x7fffffc7fffffe3f

def z104 : W := mkw 0x5fbfd515fefd68c5 0x32fdfea8aff7eb46 0xffffff1ffffff8ff 0xbffffff8ffffffc7

def z105 : W := mkw 0x0a18a8aa68880000 0x0850c54553444000 0xda38f8ffe88e0014 0x1ed1c7c7ff447000

def z106 : W := mkw 0x9ff7fffedc01a402 0xfcffbffff6e00d20 0x9fffffffe001c001 0x1cffffffff000e00

def z107 : W := mkw 0x5f3d9d97b0d168c4 0xfaf9ececbd868b46 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z108 : W := mkw 0xdff7fffe90512844 0xfeffbffff4828942 0x9fffffff10703808 0x9cfffffff88381c0

def z109 : W := mkw 0x54081401b0d168c4 0x02a040a00d868b46 0xfc001f00f0f1f8fb 0xb7e000f807878fc7

def z110 : W := mkw 0xaadaeaeb6baed7a8 0x0d56d7575b5d76bd 0xfbf8f8ffef8fc7f7 0x7fdfc7c7ff7c7e3f

def z111 : W := mkw 0xffffe378fffe1b61 0x27ffff1bc7fff0db 0xffffe7f8fffe3ffe 0xffffff3fc7fff1ff

def z112 : W := mkw 0x542d1515f8dbedec 0x12a168a8afc6df6f 0xfc3f1f1ff8ffffff 0xffe1f8f8ffc7ffff

def z113 : W := mkw 0x0a9ac0006aac0000 0x0054d60003556000 0x5fffe000fffe001c 0x1affff0007fff000

def z114 : W := mkw 0xaadbebfb6bbedfe8 0x0d56df5fdb5df6ff 0xffffffffffffffff 0xffffffffffffffff

def z115 : W := mkw 0x0a10a8aa480a8528 0x0850854552405429 0x0200e0e0080e0704 0x4010070700407038

def z116 : W := mkw 0xdffffffe22ec0001 0xfefffffff1176000 0x9fffffff00fe001c 0x1cfffffff807f000

def z117 : W := mkw 0x1f001c80dc01a402 0x40f800e406e00d20 0x18001800e001c001 0x00c000c007000e00

def z118 : W := mkw 0x542c0000b0c00000 0x02a1600005860000 0x5c3f0000f0f00018 0x1ae1f80007878000

def z119 : W := mkw 0x5f3d9515fcd968c5 0x32f9eca8afe6cb46 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z120 : W := mkw 0xbff7fffe01121b60 0xfdffbffff00890db 0xbfffffff00003fe2 0xfdfffffff80001ff

def z121 : W := mkw 0xabd2eaea03261320 0xed5e975750193099 0x03c0e0e00f0e0704 0x401e070700787038

def z122 : W := mkw 0x0040226801021320 0x0002011340081099 0xe7c0e7f81f8e3ff6 0xff3e073fc0fc71ff

def z123 : W := mkw 0x0001213800120960 0x00000909c000904b 0xe607e7f818fe3ffe 0xff303f3fc0c7f1ff

def z124 : W := mkw 0x0a1888836888c488 0x0850c4441b444624 0x18381807e001c001 0x00c1c0c03f000e00

def z125 : W := mkw 0x55a6400096640001 0x22ad320004b32000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z126 : W := mkw 0x742d1515b3f77be4 0x13a168a8ad9fbbdf 0xfc3f1f1fffffffff 0xffe1f8f8ffffffff

def z127 : W := mkw 0x000028ab0002c5a8 0x080001455800162d 0xa00018ff0001c7e3 0x650000c7f8000e3f

def z128 : W := mkw 0xb5e7575403341a40 0xf5af3abaa019a0d2 0x05c7070017703808 0x802e383800bb81c0

def z129 : W := mkw 0x0a00088048008400 0x0050004402400420 0xfa0018e0e801c703 0x57d000c707400e38

def z130 : W := mkw 0xdfbfe13efeec0001 0xbefdff09f7f76000 0x5fffe01ffffe001c 0x1affff00fffff000

def z131 : W := mkw 0x0082602802260120 0x0004130140113009 0xe7c7e0f81ffe07fe 0x7f3e3f07c0fff03f

def z132 : W := mkw 0x0001011000000000 0x0000080880000000 0x8407071800000000 0x1c203838c0000000

def z133 : W := mkw 0x5565175495513a46 0x52ab28baa4aa89d2 0x05c7070017703808 0x802e383800bb81c0

def z134 : W := mkw 0x1fb6dc8600000000 0xf8fdb6e430000000 0x1ffff80700000000 0x18ffffc038000000

def z135 : W := mkw 0x0a400ac049009600 0x00520056024804b0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z136 : W := mkw 0xa0c3637803361b60 0x05061b1bc019b0db 0xa007e7f800fe3ffe 0xed003f3fc007f1ff

def z137 : W := mkw 0x0000000000000000 0x0000000000000000 0x4200e000088e0014 0x1a10070000447000

def z138 : W := mkw 0x1f000000dc000000 0x00f8000006e00000 0x5fc00000ff000000 0x12fe000007f80000

def z139 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0xb83818ffe001c7e3 0x65c1c0c7ff000e3f

def z140 : W := mkw 0x1f651fd400000000 0x50fb28fea0000000 0x9fff1fff00000000 0x1cfff8fff8000000

def z141 : W := mkw 0x1fc25ec0df25b602 0x40fe12f606f92db0 0xffc7ffe0ffffff1f 0xdffe3fff07fffff8

def z142 : W := mkw 0x1f50beea00000000 0x48fa85f750000000 0x9ff8ffff00000000 0x1cffc7fff8000000

def z143 : W := mkw 0x8ad3ebfa00000000 0x0c569f5fd0000000 0x9fffffff00000000 0x1cfffffff8000000

def z144 : W := mkw 0x9ff7fffe4e2c0001 0xfcffbffff2716000 0x9fffffff0f0e0004 0x1cfffffff8787000

def z145 : W := mkw 0x542c0000feec0001 0x02a1600007f76000 0x5c3f0000fffe001c 0x1ae1f80007fff000

def z146 : W := mkw 0x0a1888836888c488 0x0850c4441b444624 0x5a38f807e88fc015 0x1ad1c7c03f447e00

def z147 : W := mkw 0xa0413ffe01121b60 0xdd0209fff00890db 0xa0001fff00003fe2 0xe50000fff80001ff

def z148 : W := mkw 0x1f000000dd01b602 0x00f8000006e80db0 0x7fc00000ff01ff03 0xd3fe000007f80ff8

def z149 : W := mkw 0x0018800320884088 0x0800c40019044204 0x0038000700000000 0x0001c00038000000

def z150 : W := mkw 0x1e35bdbe00000000 0x18f1adedf0000000 0x9e3fffff00000000 0x1cf1fffff8000000

def z151 : W := mkw 0xaad2eaea4b2e9728 0x0d569757525974b9 0x03c0e0e00f0e0704 0x401e070700787038

def z152 : W := mkw 0x1425151490012000 0x10a128a8a4800900 0xfc3f1f1ff001f803 0x9fe1f8f8ff800fc0

def z153 : W := mkw 0x20000000df37bf62 0x0100000006f9bdfb 0x60000000ffffffff 0xe300000007ffffff

def z154 : W := mkw 0x1f3c9c876888c488 0xf8f9e4e43b444624 0x18381807e001c001 0x00c1c0c03f000e00

def z155 : W := mkw 0xfffffffefffe1b61 0xfffffffff7fff0db 0xfffffffffffe3ffe 0xfffffffffffff1ff

def z156 : W := mkw 0xf4e7777c93773b64 0x17a73bbbe49bb9db 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z157 : W := mkw 0x0b400ac0dd01b602 0x405a005606e80db0 0x63c000e0ff01ff03 0xc31e000707f80ff8

def z158 : W := mkw 0x1fb6c000dc000000 0x20fdb60006e00000 0x5fffe000ff000000 0x1affff0007f80000

def z159 : W := mkw 0x9fe75fd400000000 0xf4ff3afea0000000 0x9fc71fe000000000 0x14fe38ff00000000

def z160 : W := mkw 0x4a3da9bf68dacdec 0x1a51ed4dfb46d66f 0xfa3ff8ffe8ffc7ff 0x7fd1ffc7ff47fe3f

def z161 : W := mkw 0x55e6564097653203 0x62af32b204bb2990 0x05c7070017703808 0x802e383800bb81c0

def z162 : W := mkw 0x2082400003361b60 0x010412000019b0db 0x67c7e0001ffe3ffe 0xfb3e3f0000fff1ff

def z163 : W := mkw 0x40080001f8dbedec 0x020040000fc6df6f 0x60000000f8ffffff 0xe300000007c7ffff

def z164 : W := mkw 0x5e3dbdbff8dbedec 0x1af1ededffc6df6f 0xfe3ffffff8ffffff 0xfff1ffffffc7ffff

def z165 : W := mkw 0x80413ffe00000000 0xdc0209fff0000000 0x80001fff00000000 0x040000fff8000000

def z166 : W := mkw 0x9ff7fffe0101b602 0xfcffbffff0080db0 0xbfffffff0001ff03 0xddfffffff8000ff8

def z167 : W := mkw 0x2000000002360960 0x010000000011b04b 0x0000000000fe00fc 0x200000000007f007

def z168 : W := mkw 0xbfc37ff8df37bf62 0x45fe1bffc6f9bdfb 0xffc7fff8ffffffff 0xfffe3fffc7ffffff

def z169 : W := mkw 0x1f403ee8dd03b722 0x40fa01f746e81db9 0xffc0fff8ff8ffff7 0xfffe07ffc7fc7fff

def z170 : W := mkw 0x542d1514b0c00000 0x12a168a8a5860000 0xdc3f1f1ff0f00018 0x1ee1f8f8ff878000

def z171 : W := mkw 0x2000000003361b60 0x010000000019b0db 0x600000001ffe3ffe 0xe300000000fff1ff

def z172 : W := mkw 0x94653ffe00000000 0xdca329fff0000000 0x9c3f1fff00000000 0x1ce1f8fff8000000

def z173 : W := mkw 0x5f651fd4dd51be46 0x52fb28fea6ea8df2 0xffc71fe0ff71ff0b 0xd7fe38ff07fb8ff8

def z174 : W := mkw 0xa0c3637803361b60 0x05061b1bc019b0db 0x03c7e0f80ffe07fc 0x681e3f07c07ff03f

def z175 : W := mkw 0xffbfe138fefe0961 0x27fdff09c7f7f04b 0x5fffe018fffe00fc 0x3affff00c7fff007

def z176 : W := mkw 0x40090111b0d168c4 0x020048088d868b46 0xe4070718f0f1f8fb 0xbf203838c7878fc7

def z177 : W := mkw 0x5f2c0000fcc00000 0x02f9600007e60000 0x5fff0000fff00018 0x1afff80007ff8000

def z178 : W := mkw 0xdffffffffdd1fec6 0xfeffffffffee8ff6 0xfffffffffff1fffb 0xffffffffffff8fff

def z179 : W := mkw 0x1524140400000000 0xf0a920a020000000 0x0000000000000000 0x0000000000000000

def z180 : W := mkw 0x542d1515b0c16084 0x12a168a8ad860b04 0x9c3f1f1fe001c001 0x1ce1f8f8ff000e00

def z181 : W := mkw 0x0000202800020120 0x0000010140001009 0x0200e0e0080e0704 0x4010070700407038

def z182 : W := mkw 0x9ff7fffe90012000 0xfcffbffff4800900 0xfffffffff001f803 0x9fffffffff800fc0

def z183 : W := mkw 0x9ff6feee00000000 0xfcffb7f770000000 0x1bf8f8e700000000 0x00dfc7c738000000

def z184 : W := mkw 0x9fc37ff8dd01b602 0x44fe1bffc6e80db0 0xffc7fff8ff01ff03 0xdffe3fffc7f80ff8

def z185 : W := mkw 0x1f401ec001001200 0x40fa00f600080090 0xffc01fe01f003f02 0xd7fe00ff00f801f8

def z186 : W := mkw 0x0040024001001200 0x0002001200080090 0xe7c007e01f003f02 0xd73e003f00f801f8

def z187 : W := mkw 0x95e7575400000000 0xf4af3abaa0000000 0x05c7070000000000 0x002e383800000000

def z188 : W := mkw 0x0a080881688ac5a8 0x005040440b44562d 0xfa0018e0e88fc7f7 0x77d000c707447e3f

def z189 : W := mkw 0x40bec00022ec0001 0x2205f60001176000 0x47ffe0001ffe001c 0x1a3fff0000fff000

def z190 : W := mkw 0xa0cb63796bbedfe8 0x05065b1bcb5df6ff 0xe7c7e7f8ffffffff 0xff3e3f3fc7ffffff

def z191 : W := mkw 0x4a18a8abf8dbedec 0x0a50c5455fc6df6f 0xfa38f8fff8ffffff 0xffd1c7c7ffc7ffff

def z192 : W := mkw 0x1f3cbcaf688ac5a8 0xf8f9e5e57b44562d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z193 : W := mkw 0x9fd2feea00000000 0xecfe97f750000000 0x9fc0ffe000000000 0x14fe07ff00000000

def z194 : W := mkw 0x80f7fffe00000000 0xfc07bffff0000000 0x803fffff00000000 0x0c01fffff8000000

def z195 : W := mkw 0x1f349c86dc01a402 0xf8f9a4e436e00d20 0x18381807e001c001 0x00c1c0c03f000e00

def z196 : W := mkw 0x80bfe13f208a41a8 0xbc05ff09f904520d 0x003fe01f008e00f4 0x2801ff00f8047007

def z197 : W := mkw 0x542d1515fdd1fec6 0x12a168a8afee8ff6 0xfc3f1f1ffff1fffb 0xffe1f8f8ffff8fff

def z198 : W := mkw 0xa0c2626803361b60 0x050613134019b0db 0x63c0e0e01ffe3ffe 0xe31e070700fff1ff

def z199 : W := mkw 0x0a000880dd01b602 0x0050004406e80db0 0xfa0018e0ff01ff03 0xd7d000c707f80ff8

def z200 : W := mkw 0x0041035001101a40 0x0002081a800880d2 0xe7c707f81ff03ffa 0xff3e383fc0ff81ff

def z201 : W := mkw 0x40080001feeec5a9 0x020040000ff7762d 0x60000000ffffc7ff 0x6300000007fffe3f

def z202 : W := mkw 0x9ff7d75400000000 0xf4ffbebaa0000000 0x1fffe70000000000 0x18ffff3800000000

def z203 : W := mkw 0xaad3ebfa03361b60 0x0d569f5fd019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z204 : W := mkw 0x94e7777c00000000 0x14a73bbbe0000000 0x9fffffff00000000 0x1cfffffff8000000

def z205 : W := mkw 0x40091515b0d168c4 0x120048a8ad868b46 0xe0001f1ff0f1f8fb 0xa70000f8ff878fc7

def z206 : W := mkw 0x0a9ae8ab6aaec5a8 0x0854d7455b55762d 0xfffff8ffffffc7ff 0x7fffffc7fffffe3f

def z207 : W := mkw 0xbfdbfffbffbfffea 0x4dfedfffdffdffff 0xffffffffffffffff 0xffffffffffffffff

def z208 : W := mkw 0x2000000001121b60 0x01000000000890db 0x2000000000003fe2 0xe1000000000001ff

def z209 : W := mkw 0x0a00088000000000 0x0050004400000000 0x9a0018e000000000 0x14d000c700000000

def z210 : W := mkw 0x2040024003361b60 0x010200120019b0db 0xe7c007e01ffe3ffe 0xf73e003f00fff1ff

def z211 : W := mkw 0x0001011000100840 0x0000080880008042 0xa0000718000038e2 0xa5000038c00001c7

def z212 : W := mkw 0x1425151400000000 0x10a128a8a0000000 0x0407070000000000 0x0020383800000000

def z213 : W := mkw 0x1500000094000000 0x00a8000004a00000 0x05c0000017000000 0x002e000000b80000

def z214 : W := mkw 0xbff7fffedf37bf62 0xfdffbffff6f9bdfb 0xffffffffffffffff 0xffffffffffffffff

def z215 : W := mkw 0x1f749ec6dd01b602 0xf8fba4f636e80db0 0xfff81fe7ff01ff03 0xd7ffc0ff3ff80ff8

def z216 : W := mkw 0x1f359d9600000000 0xf8f9acecb0000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z217 : W := mkw 0x0a10a8aa00000000 0x0850854550000000 0x0200e0e000000000 0x0010070700000000

def z218 : W := mkw 0x000028aa00000000 0x0800014550000000 0x800018ff00000000 0x040000c7f8000000

def z219 : W := mkw 0x5f3c8883fcc8c489 0x2af9e4441fe64624 0x18381807e001c001 0x00c1c0c03f000e00

def z220 : W := mkw 0x1f589ec3fd89f68a 0x48fac4f61fec4fb4 0xfff81fe7ff01ff03 0xd7ffc0ff3ff80ff8

def z221 : W := mkw 0x543db53fb0db69ec 0x1aa1eda9fd86db4f 0xfc3fff1ff0fff8ff 0xbfe1fff8ff87ffc7

def z222 : W := mkw 0x9ff7fffe02240000 0xfcffbffff0112000 0xdfffffff1ffe001c 0x1efffffff8fff000

def z223 : W := mkw 0xabd2e2684f2e1321 0x255e971342797099 0x03c0e0e00f0e0704 0x401e070700787038

def z224 : W := mkw 0x00b6c00000000000 0x2005b60000000000 0x003fe00000000000 0x0801ff0000000000

def z225 : W := mkw 0x8083613800000000 0x04041b09c0000000 0x0007e01800000000 0x08003f00c0000000

def z226 : W := mkw 0x80413fff001168c4 0xdc0209fff8008b46 0xa0001fff0001f8e3 0xa50000fff8000fc7

def z227 : W := mkw 0xbff7e37803361b60 0x25ffbf1bc019b0db 0xffffe7f81ffe3ffe 0xffffff3fc0fff1ff

def z228 : W := mkw 0xdffffffefcc80001 0xfefffffff7e64000 0x9fffffffe0000000 0x1cffffffff000000

def z229 : W := mkw 0x0000000000000000 0x0000000000000000 0xf8001800e001c003 0x17c000c007000e00

def z230 : W := mkw 0x5fbee8aafeec0001 0x2afdf74557f76000 0xdffff8fffffe001c 0x1effffc7fffff000

def z231 : W := mkw 0x402d0115b0d168c4 0x12016808ad868b46 0x603f001ff0f1f8fb 0xab01f800ff878fc7

def z232 : W := mkw 0x5f080000feec0001 0x02f8400007f76000 0x5fc00000fffe001c 0x12fe000007fff000

def z233 : W := mkw 0x5f7c9ec0fdc9b603 0x62fbe4f607ee4db0 0xfff81fe0ff01ff03 0xd7ffc0ff07f80ff8

def z234 : W := mkw 0x200800016bbedfe8 0x010040000b5df6ff 0x60000000ffffffff 0xe300000007ffffff

def z235 : W := mkw 0x40bfc11522fc48c5 0x3205fe08a917e246 0x003fe01f00fe00fc 0x2801ff00f807f007

def z236 : W := mkw 0x8bd3ebfa00000000 0xec5e9f5fd0000000 0x87c7e7f800000000 0x1c3e3f3fc0000000

def z237 : W := mkw 0x1500140094012002 0x40a800a004a00900 0x0000000000000000 0x0000000000000000

def z238 : W := mkw 0x0a10800000000000 0x0050840000000000 0x1a38e00000000000 0x18d1c70000000000

def z239 : W := mkw 0x54af5515b2f568c4 0x12a57aa8ad97ab46 0xffffff1ffffff8ff 0xbffffff8ffffffc7

def z240 : W := mkw 0x4abec0006aec0001 0x2255f60003576000 0x5a3fe000e8fe001c 0x1ad1ff000747f000

def z241 : W := mkw 0x0a10a8ab480ac5a8 0x085085455a40562d 0xa200f8ff080fc7e7 0x651007c7f8407e3f

def z242 : W := mkw 0x8bd3fffe00000000 0xfc5e9ffff0000000 0x83c0ffff00000000 0x041e07fff8000000

def z243 : W := mkw 0x542d1515fefd68c5 0x12a168a8aff7eb46 0xfc3f1f1ffffff8ff 0xbfe1f8f8ffffffc7

def z244 : W := mkw 0x9fb7fdbe00000000 0xfcfdbfedf0000000 0x183ff81f00000000 0x08c1ffc0f8000000

def z245 : W := mkw 0x1400140090012000 0x00a000a004800900 0x0400070010003800 0x80200038008001c0

def z246 : W := mkw 0x1f92c000de2c0001 0x20fc960006f16000 0x5fc0e000ff0e0004 0x12fe070007f87000

def z247 : W := mkw 0x1f50beeadd01b602 0x48fa85f756e80db0 0xfff8ffffff01ff03 0xdfffc7fffff80ff8

def z248 : W := mkw 0x402c000020c00000 0x0201600001060000 0x003f000000f00018 0x0801f80000078000

def z249 : W := mkw 0x40080000ffedb603 0x0200400007ff6db0 0x60000000ffffff1f 0xc300000007fffff8

def z250 : W := mkw 0xa0413ff80113bf62 0x450209ffc0089dfb 0xa0001ff80001ffe3 0xe50000ffc0000fff

def z251 : W := mkw 0x5425151490512844 0x12a128a8a4828942 0x9c3f1f1f10703808 0x9ce1f8f8f88381c0

def z252 : W := mkw 0x0040024001001200 0x0002001200080090 0x03c000e00f000700 0x401e000700780038

def z253 : W := mkw 0x00082029208241a0 0x000041014904120d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z254 : W := mkw 0xa041035001101a40 0x0502081a800880d2 0x0000070000003800 0x80000038000001c0

def z255 : W := mkw 0x1f401640dd013202 0x40fa00b206e80990 0x5fc00700ff003800 0x92fe003807f801c0

def z256 : W := mkw 0x0a188883688ac5a8 0x0850c4441b44562d 0x78381807e88fc7f7 0x63c1c0c03f447e3f

def z257 : W := mkw 0x0a10a8aa480a8528 0x0850854552405429 0xfa00f8e0e80fc707 0x57d007c707407e38

def z258 : W := mkw 0x0a58aaeb698ad7a8 0x0852c5575b4c56bd 0xfff8ffffff8ffff7 0xffffc7fffffc7fff

def z259 : W := mkw 0x80a7411400000000 0xb4053a08a0000000 0x0007000000000000 0x0000380000000000

def z260 : W := mkw 0x4008000022ec0001 0x0200400001176000 0x0000000000fe001c 0x000000000007f000

def z261 : W := mkw 0x1fb7d51400000000 0x30fdbea8a0000000 0x9fffff1f00000000 0x1cfffff8f8000000

def z262 : W := mkw 0x0a19bdbf689bedec 0x1850cdedfb44df6f 0xfa38ffffe88ffff7 0xffd1c7ffff447fff

def z263 : W := mkw 0xe0cb6378fffe1b61 0x07065b1bc7fff0db 0xe7c7e7f8fffe3ffe 0xff3e3f3fc7fff1ff

def z264 : W := mkw 0xa0c2626803261320 0x0506131340193099 0x47c7e0e01ffe071c 0x5a3e3f0700fff038

def z265 : W := mkw 0x5fbedc86feec0001 0xfafdf6e437f76000 0x5ffff807fffe001c 0x1affffc03ffff000

def z266 : W := mkw 0x55af5515b6f568c5 0x32ad7aa8adb7ab46 0xfdff1f1ff7f1f8fb 0xbfeff8f8ffbf8fc7

def z267 : W := mkw 0xb4e7777c03361b60 0x15a73bbbe019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z268 : W := mkw 0x80c3637801001200 0x04061b1bc0080090 0xe7c7e7f81f003f02 0xdf3e3f3fc0f801f8

def z269 : W := mkw 0xf4ef5755b3f57ac4 0x17a77abaad9fabd6 0xfdff1f1ff7f1f8fb 0xbfeff8f8ffbf8fc7

def z270 : W := mkw 0x0a18800168884080 0x0050c4000b444204 0xfa38f81fe88fc0f7 0x3fd1c7c0ff447e07

def z271 : W := mkw 0x1e3dbdbf688ac5a8 0x18f1ededfb44562d 0xfe3fffffe88fc7f7 0x7ff1ffffff447e3f

def z272 : W := mkw 0x0000000000100840 0x0000000000008042 0x6000000010f038fa 0xa3000000008781c7

def z273 : W := mkw 0x1f18a8abfc8ac5a8 0x08f8c5455fe4562d 0xfff8f8ffff8fc7f7 0x7fffc7c7fffc7e3f

def z274 : W := mkw 0x0a10888200000000 0x0850844410000000 0x1838180700000000 0x00c1c0c038000000

def z275 : W := mkw 0xa083613802360960 0x05041b09c011b04b 0xe407e71810fe38fe 0xbf203f38c087f1c7

def z276 : W := mkw 0x9ff7ffff001168c4 0xfcffbffff8008b46 0xbfffffff0001f8e3 0xbdfffffff8000fc7

def z277 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0x6200e0e0e88fc7f7 0x6310070707447e3f

def z278 : W := mkw 0xa09be13b22be49e8 0x0d04df09d915f24f 0x003fe01f00fe00fc 0x2801ff00f807f007

def z279 : W := mkw 0x5f2c1c85fcc1e486 0x52f960e42fe60f24 0x18381807e001c001 0x00c1c0c03f000e00

def z280 : W := mkw 0x1440164091013200 0x00a200b204880990 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z281 : W := mkw 0x5425151490512844 0x12a128a8a4828942 0xfc071f00f071f80b 0x97e038f807838fc0

def z282 : W := mkw 0xe0af613d22f649e4 0x17057b09e917b24f 0x003fe01f00fe00fc 0x2801ff00f807f007

def z283 : W := mkw 0x5fbec001feec4081 0x22fdf6000ff76204 0xfffff81fffffc0ff 0x3fffffc0fffffe07

def z284 : W := mkw 0xa083411002340840 0x05041a088011a042 0x0007000000700008 0x0000380000038000

def z285 : W := mkw 0xf46d377db1d37be4 0x17a369bbed8e9bdf 0xfc3f1ffff0f1fffb 0xffe1f8ffff878fff

def z286 : W := mkw 0x0a10a8aa00020120 0x0850854550001009 0xfa38f8ff088e07f6 0x7fd1c7c7f844703f

def z287 : W := mkw 0x0000088000008400 0x0000004400000420 0xa00018e00001c703 0x450000c700000e38

def z288 : W := mkw 0x9ff7fffe95013202 0xfcffbffff4a80990 0x9fffffff17003800 0x9cfffffff8b801c0

def z289 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0x07c007e01f003f00 0xc03e003f00f801f8

def z290 : W := mkw 0x8bd2eaea480a8528 0xec5e975752405429 0x03c0e0e0080e0704 0x401e070700407038

def z291 : W := mkw 0x15401640dd01b602 0x40aa00b206e80db0 0x65c00700ff01ff03 0xc32e003807f80ff8

def z292 : W := mkw 0x94b7f53e00000000 0xbca5bfa9f0000000 0x9c3fff1f00000000 0x1ce1fff8f8000000

def z293 : W := mkw 0xffffebfbfffedfe9 0x2fffff5fdffff6ff 0xffffffffffffffff 0xffffffffffffffff

def z294 : W := mkw 0x542c1405b0c16084 0x12a160a02d860b04 0xf838181fe081c0f3 0x3fc1c0c0ff040e07

def z295 : W := mkw 0x00411fd50111fec6 0x500208fea8088ff6 0xa0001fff0001ffe3 0xe50000fff8000fff

def z296 : W := mkw 0x14251515001168c4 0x10a128a8a8008b46 0xbc3f1f1f0001f8e3 0xbde1f8f8f8000fc7

def z297 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0x1838f81fe08fc0f5 0x28c1c7c0ff047e07

def z298 : W := mkw 0x1e18bcabf88be5a8 0x08f0c5e55fc45f2d 0xfe38fffff88ffff7 0xfff1c7ffffc47fff

def z299 : W := mkw 0x546d1755b1d17ac4 0x12a368baad8e8bd6 0xffff1ffffff1fffb 0xfffff8ffffff8fff

def z300 : W := mkw 0xf4e7575493753a44 0x17a73abaa49ba9d2 0x05c7070017703808 0x802e383800bb81c0

def z301 : W := mkw 0x0040024001001200 0x0002001200080090 0xa00007e000003f02 0xc500003f000001f8

def z302 : W := mkw 0x1f411fd0dd11be42 0x40fa08fe86e88df2 0xffc71ff8fff1fffb 0xfffe38ffc7ff8fff

def z303 : W := mkw 0x0a10800048080000 0x0050840002404000 0x0200e000080e0004 0x0010070000407000

def z304 : W := mkw 0x000000004d009602 0x00000000026804b0 0x000000000f000700 0x4000000000780038

def z305 : W := mkw 0x9ff7fffe01001200 0xfcffbffff0080090 0xffffffff1f003f02 0xdffffffff8f801f8

def z306 : W := mkw 0x1f001c8000000000 0x40f800e400000000 0x1800180000000000 0x00c000c000000000

def z307 : W := mkw 0x542d353db0d369e4 0x12a169a9ed869b4f 0xfe3ffffff8ffffff 0xfff1ffffffc7ffff

def z308 : W := mkw 0xa083613802360960 0x05041b09c011b04b 0x47c7e0181ffe00fc 0x3a3e3f00c0fff007

def z309 : W := mkw 0x1f188000fc880000 0x00f8c40007e44000 0x5ff8e000ff8e0014 0x1affc70007fc7000

def z310 : W := mkw 0x0000000100004080 0x0000000008000204 0xa000181f0001c0e3 0x250000c0f8000e07

def z311 : W := mkw 0x5e3c8000f8c80000 0x02f1e40007c64000 0x5e3fe000f8fe001c 0x1af1ff0007c7f000

def z312 : W := mkw 0xbf413ff8dd13bf62 0x45fa09ffc6e89dfb 0xffc01ff8ff01ffe3 0xf7fe00ffc7f80fff

def z313 : W := mkw 0xb5e7777c03361b60 0xf5af3bbbe019b0db 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z314 : W := mkw 0x9fc37ff800000000 0x44fe1bffc0000000 0x9fc7fff800000000 0x1cfe3fffc0000000

def z315 : W := mkw 0x5ffecac0ffec9603 0x62fff65607ff64b0 0x5fffe0e0fffe071c 0x5affff0707fff038

def z316 : W := mkw 0x0040024001001200 0x0002001200080090 0x05c0070017003800 0x802e003800b801c0

def z317 : W := mkw 0x0001011000100840 0x0000080880008042 0x0407070010703808 0x80203838008381c0

def z318 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0xb8001fe0e001ff03 0xc5c000ff07000ff8

def z319 : W := mkw 0x8041175400000000 0xd40208baa0000000 0x0000070000000000 0x0000003800000000

def z320 : W := mkw 0x95e7575400000000 0xf4af3abaa0000000 0x9dff1f1f00000000 0x1ceff8f8f8000000

def z321 : W := mkw 0xa0c3435003341a40 0x05061a1a8019a0d2 0xe5c7071817f038fa 0xbf2e3838c0bf81c7

def z322 : W := mkw 0x5ffed640ffed3203 0x62fff6b207ff6990 0x5fffe700fffe381c 0x9affff3807fff1c0

def z323 : W := mkw 0x80f7e37e00000000 0xbc07bf1bf0000000 0x87ffe7ff00000000 0x1c3fff3ff8000000

def z324 : W := mkw 0x0b1080004c080001 0x2058840002604000 0x0000000000000000 0x0000000000000000

def z325 : W := mkw 0xdffeeaeafeec0001 0xeefff75757f76000 0x5fffe0e0fffe001c 0x1affff0707fff000

def z326 : W := mkw 0x0082400002240000 0x0004120000112000 0x05c7000017700008 0x002e380000bb8000

def z327 : W := mkw 0x5fbee028feee0121 0x22fdf70147f77009 0xffffe0f8fffe07fe 0x7fffff07c7fff03f

def z328 : W := mkw 0x00080001fd8bf7aa 0x000040000fec5fbd 0x60000000ff8ffff7 0xe300000007fc7fff

def z329 : W := mkw 0x0000000000000000 0x0000000000000000 0x9838181f00000000 0x1cc1c0c0f8000000

def z330 : W := mkw 0xa082602802260120 0x0504130140113009 0x0000e000000e0004 0x0000070000007000

def z331 : W := mkw 0x000000000101b602 0x0000000000080db0 0x200000000001ff03 0xc100000000000ff8

def z332 : W := mkw 0x1f749ec600000000 0xf8fba4f630000000 0x9ff81fe700000000 0x14ffc0ff38000000

def z333 : W := mkw 0x14001400dd01b602 0x00a000a006e80db0 0xfc001f00ff01ff03 0xd7e000f807f80ff8

def z334 : W := mkw 0x40080001fdd1fec6 0x020040000fee8ff6 0x60000000fff1fffb 0xe300000007ff8fff

def z335 : W := mkw 0x00011515001168c4 0x100008a8a8008b46 0xe4071f1f10f1f8fb 0xbf2038f8f8878fc7

def z336 : W := mkw 0xffef7ffdfff7ffe6 0x57ff7bffefffbfff 0xffffffffffffffff 0xffffffffffffffff

def z337 : W := mkw 0x0000000001001200 0x0000000000080090 0x600000001f003f02 0xc300000000f801f8

def z338 : W := mkw 0x0a18888068888400 0x0050c44403444420 0xfa38f8e0e88fc717 0x5fd1c7c707447e38

def z339 : W := mkw 0x0001151400112844 0x100008a8a0008942 0x0000070000003800 0x80000038000001c0

def z340 : W := mkw 0x5f3c8000fcc80001 0x22f9e40007e64000 0x5c3f0000f0f00018 0x1ae1f80007878000

def z341 : W := mkw 0x00400240dd01b602 0x0002001206e80db0 0xe7c007e0ff01ff03 0xd73e003f07f80ff8

def z342 : W := mkw 0x55bec000b6ec0001 0x22adf60005b76000 0x05ffe00017fe001c 0x082fff0000bff000

def z343 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0x1c3f1f07f071f809 0x80e1f8f83f838fc0

def z344 : W := mkw 0xa0c3777d03377be4 0x15061bbbe819bbdf 0xe7c7ffff1fffffff 0xff3e3ffff8ffffff

def z345 : W := mkw 0x00001c8600000000 0xd80000e430000000 0x0000180700000000 0x000000c038000000

def z346 : W := mkw 0x0000000095013202 0x0000000004a80990 0x0000000017003800 0x8000000000b801c0

def z347 : W := mkw 0x542c0000b0c00000 0x02a1600005860000 0x18380000e0000000 0x00c1c00007000000

def z348 : W := mkw 0x0b58aaeb6d8ad7aa 0x485ac5575b6c56bd 0xfbf8f8ffef8fc7f7 0x7fdfc7c7ff7c7e3f

def z349 : W := mkw 0x1f001400dc012000 0x00f800a006e00900 0xffc01f00ff01f803 0x97fe00f807f80fc0

def z350 : W := mkw 0x542c1405b0d168c4 0x12a160a02d868b46 0x78381807f0f1f8fb 0xa3c1c0c03f878fc7

def z351 : W := mkw 0x1f50beeadd0bb72a 0x48fa85f756e85db9 0xffc0ffe0ff0fff07 0xd7fe07ff07f87ff8

def z352 : W := mkw 0x0b401ec04d01b602 0x405a00f602680db0 0xa3c01fe00f01ff03 0xc51e00ff00780ff8

def z353 : W := mkw 0x80413fff0002c5a8 0xdc0209fff800162d 0xa0001fff0001c7e3 0x650000fff8000e3f

def z354 : W := mkw 0x0000000002240000 0x0000000000112000 0x400000001ffe001c 0x0200000000fff000

def z355 : W := mkw 0x5fbee02bfeee41a9 0x2afdf7015ff7720d 0x5fffe01ffffe00fc 0x3affff00fffff007

def z356 : W := mkw 0x5e3dbdbfb0d168c4 0x1af1ededfd868b46 0xfe3ffffff0f1f8fb 0xbff1ffffff878fc7

def z357 : W := mkw 0x542d151520d048c4 0x12a168a8a9068246 0x9c3f1f1f00f000f8 0x3ce1f8f8f8078007

def z358 : W := mkw 0x9ff7fffe48008400 0xfcffbffff2400420 0xffffffffe801c703 0x5fffffffff400e38

def z359 : W := mkw 0xbff7fffe03341a40 0xfdffbffff019a0d2 0x9fffffff17703808 0x9cfffffff8bb81c0

def z360 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0x1a38f8e7e80fc705 0x40d1c7c73f407e38

def z361 : W := mkw 0x1f401ec095013202 0x40fa00f604a80990 0x9fc01fe017003800 0x94fe00ff00b801c0

def z362 : W := mkw 0x408a4000feec0001 0x0204520007f76000 0x47c7e000fffe001c 0x1a3e3f0007fff000

def z363 : W := mkw 0xdffffffeffedb603 0xfefffffff7ff6db0 0xffffffffffffff1f 0xdffffffffffffff8

def z364 : W := mkw 0x00013dbf0013edec 0x180009edf8009f6f 0xa0001fff0001ffe3 0xe50000fff8000fff

def z365 : W := mkw 0x0a58beeb698bf7aa 0x4852c5f75b4c5fbd 0xfa38ffffe88ffff7 0xffd1c7ffff447fff

def z366 : W := mkw 0x0001151400000000 0x100008a8a0000000 0x80001f1f00000000 0x040000f8f8000000

def z367 : W := mkw 0x4b9ac000feec0001 0x225cd60007f76000 0x43c0e000fffe001c 0x021e070007fff000

def z368 : W := mkw 0x5fbee8aafeee8529 0x2afdf74557f77429 0x5fffe0e0fffe071c 0x5affff0707fff038

def z369 : W := mkw 0x9ff7fffe480a8528 0xfcffbffff2405429 0x9fffffff080e0704 0x5cfffffff8407038

def z370 : W := mkw 0x2001011003361b60 0x010008088019b0db 0xe40707181ffe3ffe 0xff203838c0fff1ff

def z371 : W := mkw 0x4000000096640001 0x0200000004b32000 0x0000000017700008 0x0000000000bb8000

def z372 : W := mkw 0x00090111209048c0 0x0000480889048246 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z373 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0x183fe000e0fe001c 0x08c1ff000707f000

def z374 : W := mkw 0x1400140000000000 0x00a000a000000000 0x9c001f0000000000 0x14e000f800000000

def z375 : W := mkw 0x1f651fd4dd01b602 0x50fb28fea6e80db0 0xffff1fffff01ff03 0xdffff8fffff80ff8

def z376 : W := mkw 0xa0c2424003241200 0x0506121200192090 0x01c0000007000000 0x000e000000380000

def z377 : W := mkw 0x5fbed405feed6085 0x32fdf6a02ff76b04 0x5ffff807ffffc01d 0x1affffc03ffffe00

def z378 : W := mkw 0x0a00000048000000 0x0050000002400000 0x5a000000e8000000 0x12d0000007400000

def z379 : W := mkw 0x1f18bcabfc8be5aa 0x48f8c5e55fe45f2d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z380 : W := mkw 0x0000140500016084 0x100000a028000b04 0x000018070001c001 0x000000c038000e00

def z381 : W := mkw 0x1f189c83fc89e48a 0x48f8c4e41fe44f24 0x18381807e001c001 0x00c1c0c03f000e00

def z382 : W := mkw 0xbff7fffe03261320 0xfdffbffff0193099 0x9fffffff0f0e0704 0x5cfffffff8787038

def z383 : W := mkw 0x5e3c9c87f8c9e48c 0x1af1e4e43fc64f24 0x18381807e001c001 0x00c1c0c03f000e00

def z384 : W := mkw 0x1f401ec048008400 0x40fa00f602400420 0xffc01fe0e801c703 0x57fe00ff07400e38

def z385 : W := mkw 0xb4c3777893373b60 0x05a61bbbc499b9db 0xffc7fff8ffffffff 0xfffe3fffc7ffffff

def z386 : W := mkw 0x1424000000000000 0x00a1200000000000 0x1c3f000000000000 0x18e1f80000000000

def z387 : W := mkw 0x15401ec09501b602 0x40aa00f604a80db0 0xa5c01fe01701ff03 0xc52e00ff00b80ff8

def z388 : W := mkw 0xfffee268ffee1321 0x27fff71347ff7099 0x5fffe0e0fffe071c 0x5affff0707fff038

def z389 : W := mkw 0x0010a02a000a0128 0x0800850150005009 0x0000e000000e0004 0x0000070000007000

def z390 : W := mkw 0x0082400002240000 0x0004120000112000 0x0007e00000fe001c 0x08003f000007f000

def z391 : W := mkw 0x80c3637800020120 0x04061b1bc0001009 0xe7c7e7f8088e07f6 0x7f3e3f3fc044703f

def z392 : W := mkw 0x00091515209168c4 0x100048a8a9048b46 0xf8381f1fe081f8f3 0xbfc1c0f8ff040fc7

def z393 : W := mkw 0xbff7fffe02360960 0xfdffbffff011b04b 0x9fffffff00fe00fc 0x3cfffffff807f007

def z394 : W := mkw 0xd4ef777db0d168c4 0x16a77bbbed868b46 0xfffffffff0f1f8fb 0xbfffffffff878fc7

def z395 : W := mkw 0x1f34bcae00000000 0xf8f9a5e570000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z396 : W := mkw 0x0a10a8aa48008400 0x0850854552400420 0xfa38f8ffe801c703 0x5fd1c7c7ff400e38

def z397 : W := mkw 0xa041237801121b60 0x0502091bc00890db 0xe7c007f81f003fe2 0xf73e003fc0f801ff

def z398 : W := mkw 0x4008000120d048c4 0x0200400009068246 0x0000000000f000f8 0x2000000000078007

def z399 : W := mkw 0x000800016888c488 0x000040000b444624 0x00000000e001c001 0x0000000007000e00

def z400 : W := mkw 0x5f481ec1fdd1fec6 0x42fa40f60fee8ff6 0xffc01fe0fff1fffb 0xf7fe00ff07ff8fff

def z401 : W := mkw 0x5fe65ec0df65b603 0x62ff32f606fb2db0 0xffc71fe0ff71ff0b 0xd7fe38ff07fb8ff8

def z402 : W := mkw 0xdff7fffe96640001 0xfeffbffff4b32000 0x9fffffff17700008 0x1cfffffff8bb8000

def z403 : W := mkw 0x55a7551496752845 0x32ad3aa8a4b3a942 0x05c7070017703808 0x802e383800bb81c0

def z404 : W := mkw 0x0a0028ab4802c5a8 0x085001455a40162d 0xfa0018ffe801c7e3 0x77d000c7ff400e3f

def z405 : W := mkw 0x0b400ac04d009602 0x405a0056026804b0 0xe7c007e01f003f02 0xd73e003f00f801f8

def z406 : W := mkw 0x40a6400002640001 0x2205320000132000 0x0007000000700008 0x0000380000038000

def z407 : W := mkw 0xa0c36378df37bf62 0x05061b1bc6f9bdfb 0xe7c7e7f8ffffffff 0xff3e3f3fc7ffffff

def z408 : W := mkw 0xa0f7e37e03361b60 0xbd07bf1bf019b0db 0xe7ffe7ff1ffe3ffe 0xff3fff3ff8fff1ff

def z409 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0x1bc018e0ef01c701 0x40de00c707780e38

def z410 : W := mkw 0x1fb6e8aa00000000 0x28fdb74550000000 0x9ffff8ff00000000 0x1cffffc7f8000000

def z411 : W := mkw 0x8abfe9bf688ac5a8 0xbc55ff4dfb44562d 0xfa3ff8ffe88fc7f7 0x7fd1ffc7ff447e3f

def z412 : W := mkw 0x3f401ec0df37bf62 0x41fa00f606f9bdfb 0xffc01fe0ffffffff 0xf7fe00ff07ffffff

def z413 : W := mkw 0x402c000520c04084 0x1201600029060204 0x0038000700000000 0x0001c00038000000

def z414 : W := mkw 0x000000004e2c0001 0x0000000002716000 0x000000000f0e0004 0x0000000000787000

def z415 : W := mkw 0x0083411002340840 0x00041a088011a042 0xe7c7e7181ffe38fe 0xbf3e3f38c0fff1c7

def z416 : W := mkw 0x60080001b3f77be4 0x030040000d9fbbdf 0x60000000ffffffff 0xe300000007ffffff

def z417 : W := mkw 0x1fb6c00000000000 0x20fdb60000000000 0x1fffe00000000000 0x18ffff0000000000

def z418 : W := mkw 0x542c0001b0d168c4 0x02a160000d868b46 0x7c3f0000f0f1f8fb 0xbbe1f80007878fc7

def z419 : W := mkw 0x5425151490512844 0x12a128a8a4828942 0xe407071810f038fa 0xbf203838c08781c7

def z420 : W := mkw 0x95e7575495013202 0xf4af3abaa4a80990 0x05c7070017003800 0x802e383800b801c0

def z421 : W := mkw 0xd5e7575496640001 0xf6af3abaa4b32000 0x05c7070017700008 0x002e383800bb8000

def z422 : W := mkw 0x8bd2eaea4e2c0001 0xec5e975752716000 0x03c0e0e00f0e0004 0x001e070700787000

def z423 : W := mkw 0x5fbec001fefd68c5 0x22fdf6000ff7eb46 0x7fffe000fffff8ff 0xbbffff0007ffffc7

def z424 : W := mkw 0x0008000120804080 0x0000400009040204 0x18381807e001c001 0x00c1c0c03f000e00

def z425 : W := mkw 0x0000000090012000 0x0000000004800900 0x60000000f001f803 0x8300000007800fc0

def z426 : W := mkw 0x1f001c80dc01a402 0x40f800e406e00d20 0x5fc01800ff01c001 0x12fe00c007f80e00

def z427 : W := mkw 0x5fbec000b0c00000 0x22fdf60005860000 0x5fffe000f0f00018 0x1affff0007878000

def z428 : W := mkw 0x5f3c8000feec0001 0x22f9e40007f76000 0x58380000fffe001c 0x02c1c00007fff000

def z429 : W := mkw 0x0a00088048008400 0x0050004402400420 0x020000e008000700 0x4010000700400038

def z430 : W := mkw 0xfffffff8ffffbf63 0x67ffffffc7fffdfb 0xfffffff8ffffffff 0xffffffffc7ffffff

def z431 : W := mkw 0x0000000000000000 0x0000000000000000 0xe0000018008000f2 0x3f000000c0040007

def z432 : W := mkw 0x5ffedec0feec0001 0x62fff6f607f76000 0xdfffffe0fffe001c 0x1effffff07fff000

def z433 : W := mkw 0x80c3637800100840 0x04061b1bc0008042 0xe7c7e7f810f038fa 0xbf3e3f3fc08781c7

def z434 : W := mkw 0x0008000068880000 0x0000400003444000 0x40000000e88e0014 0x0200000007447000

def z435 : W := mkw 0x0a18a8ab208a41a8 0x0850c5455904520d 0x9a38f8ff008e00f4 0x3cd1c7c7f8047007

def z436 : W := mkw 0x1f34800000000000 0x20f9a40000000000 0x1838000000000000 0x00c1c00000000000

def z437 : W := mkw 0x0008000120804080 0x0000400009040204 0x60000000e081c0f3 0x2300000007040e07

def z438 : W := mkw 0x5fb6c00096640001 0x22fdb60004b32000 0x1fffe00017700008 0x18ffff0000bb8000

def z439 : W := mkw 0x9ff7fffe4d009602 0xfcffbffff26804b0 0x9fffffff0f000700 0x5cfffffff8780038

def z440 : W := mkw 0x1f400240dd001200 0x00fa001206e80090 0xffc007e0ff003f02 0xd7fe003f07f801f8

def z441 : W := mkw 0x1f589ec0fd89b602 0x40fac4f607ec4db0 0xfff8ffe0ff8fff17 0xdfffc7ff07fc7ff8

def z442 : W := mkw 0x5fbed400feed2001 0x22fdf6a007f76900 0xffffff00fffff81f 0x9ffffff807ffffc0

def z443 : W := mkw 0x40080001fefd68c5 0x020040000ff7eb46 0x60000000fffff8ff 0xa300000007ffffc7

def z444 : W := mkw 0x5ffefeebffeff7ab 0x6afff7f75fff7fbd 0xffffffffffffffff 0xffffffffffffffff

def z445 : W := mkw 0x00400ac001009602 0x40020056000804b0 0x000000e000000700 0x4000000700000038

def z446 : W := mkw 0x1f00000000000000 0x00f8000000000000 0x1fc0000000000000 0x10fe000000000000

def z447 : W := mkw 0x5f6c1ec0fdc1b602 0x42fb60f607ee0db0 0xffff1fe0fff1ff1b 0xdffff8ff07ff8ff8

def z448 : W := mkw 0x5f3c9c87b0c16084 0xfaf9e4e43d860b04 0x18381807e001c001 0x00c1c0c03f000e00

def z449 : W := mkw 0x1ff6dec0dd01b602 0x60ffb6f606e80db0 0xffffffe0ff01ff03 0xdfffffff07f80ff8

def z450 : W := mkw 0x40bee02b22ee41a9 0x2a05f7015917720d 0x003fe01f00fe00fc 0x2801ff00f807f007

def z451 : W := mkw 0x9ff7fffedc000000 0xfcffbffff6e00000 0xdfffffffff000000 0x1efffffffff80000

def z452 : W := mkw 0x0034800600000000 0xb801a40030000000 0x0038000700000000 0x0001c00038000000

def z453 : W := mkw 0xe0cb6379b3f77be4 0x07065b1bcd9fbbdf 0xe7c7e7f8ffffffff 0xff3e3f3fc7ffffff

def z454 : W := mkw 0x1425151400100840 0x10a128a8a0008042 0xfc3f1f1f10f038fa 0xbfe1f8f8f88781c7

def z455 : W := mkw 0x5f6d1fd5b0d168c4 0x52fb68fead868b46 0xffff1ffff0f1f8fb 0xbffff8ffff878fc7

def z456 : W := mkw 0x5f2d1d95fcd1ecc6 0x52f968ecafe68f66 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z457 : W := mkw 0x0018a02b208a41a8 0x0800c5015904520d 0xf838f81fe08fc0f7 0x3fc1c7c0ff047e07

def z458 : W := mkw 0x0025011400000000 0x10012808a0000000 0x003f001f00000000 0x0801f800f8000000

def z459 : W := mkw 0x00000000dc01a402 0x0000000006e00d20 0x00000000e001c001 0x0000000007000e00

def z460 : W := mkw 0x55ae4000b6e40001 0x22ad720005b72000 0x5dff0000f7f00018 0x1aeff80007bf8000

def z461 : W := mkw 0x0a10a8aa480a8528 0x0850854552405429 0xe200e0f8088e07f6 0x7f100707c044703f

def z462 : W := mkw 0x0b400ac000000000 0x405a005600000000 0x03c000e000000000 0x001e000700000000

def z463 : W := mkw 0x00000000dc000000 0x0000000006e00000 0x40000000ff000000 0x0200000007f80000

def z464 : W := mkw 0xabd3ebfa03361b60 0xed5e9f5fd019b0db 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z465 : W := mkw 0x1540164095013202 0x40aa00b204a80990 0xfdc01f00f701f803 0x97ee00f807b80fc0

def z466 : W := mkw 0x40080001b0c16084 0x020040000d860b04 0x00000000e001c001 0x0000000007000e00

def z467 : W := mkw 0x1f411fd5dd11fec6 0x50fa08feaee88ff6 0xffc01fffff01ffe3 0xf7fe00fffff80fff

def z468 : W := mkw 0x0082400002240000 0x0004120000112000 0x03c0e0000f0e0004 0x001e070000787000

def z469 : W := mkw 0x0b9ac0006eac0001 0x205cd60003756000 0x5bf8e000ef8e0014 0x1adfc700077c7000

def z470 : W := mkw 0x0018800020880000 0x0000c40001044000 0x0038e000008e0014 0x0801c70000047000

def z471 : W := mkw 0x1400140090012000 0x00a000a004800900 0x18001800e001c001 0x00c000c007000e00

def z472 : W := mkw 0x5e3d9d97f8d9eccc 0x1af1ececbfc6cf66 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z473 : W := mkw 0x402d151520d168c4 0x120168a8a9068b46 0xa03f1f1f00f1f8fb 0xad01f8f8f8078fc7

def z474 : W := mkw 0x8a59bfff688ac5a8 0xdc52cdfffb44562d 0xfa38ffffe88fc7f7 0x7fd1c7ffff447e3f

def z475 : W := mkw 0x54bfd515b2fd68c5 0x32a5fea8ad97eb46 0xfc3fff1ff0fff8ff 0xbfe1fff8ff87ffc7

def z476 : W := mkw 0xaad3ebfa4b3e9f68 0x0d569f5fd259f4fb 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z477 : W := mkw 0x0a19a9bb689acde8 0x0850cd4ddb44d66f 0xfe3ffffff8ffffff 0xfff1ffffffc7ffff

def z478 : W := mkw 0x55ae4000feec0001 0x22ad720007f76000 0x45c70000fffe001c 0x022e380007fff000

def z479 : W := mkw 0x4bbec0006eec0001 0x225df60003776000 0x03ffe0000ffe001c 0x081fff00007ff000

def z480 : W := mkw 0x40bec000feec0001 0x2205f60007f76000 0x403fe000fffe001c 0x0a01ff0007fff000

def z481 : W := mkw 0x0000000000000000 0x0000000000000000 0x4407000010f00018 0x1a20380000878000

def z482 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0x043f071f10f038f8 0xa821f838f88781c7

def z483 : W := mkw 0x0a0808816880c480 0x005040440b440624 0xfa3818ffe881c7f3 0x7fd1c0c7ff440e3f

def z484 : W := mkw 0x0000000000020120 0x0000000000001009 0x60000000088e07f6 0x630000000044703f

def z485 : W := mkw 0xbfc36378df361b60 0x05fe1b1bc6f9b0db 0xffc7e7f8fffe3ffe 0xfffe3f3fc7fff1ff

def z486 : W := mkw 0x542c1400b0c12000 0x02a160a005860900 0xfc3f1f00f0f1f81b 0x9fe1f8f807878fc0

def z487 : W := mkw 0x5f3ca8abfccac5a9 0x2af9e5455fe6562d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z488 : W := mkw 0x0000000000000000 0x0000000000000000 0xe20000e008000702 0x5710000700400038

def z489 : W := mkw 0x9ff7fffe00020120 0xfcffbffff0001009 0xffffffff088e07f6 0x7ffffffff844703f

def z490 : W := mkw 0x0bd2cac04f2c9603 0x605e9656027964b0 0x03c0e0e00f0e0704 0x401e070700787038

def z491 : W := mkw 0xa041237803361b60 0x0502091bc019b0db 0xe00007f81ffe3ffe 0xe700003fc0fff1ff

def z492 : W := mkw 0xa0dbe37b23be5be8 0x0d06df1bd91df2df 0xe7ffe7ff1ffe3ffe 0xff3fff3ff8fff1ff

def z493 : W := mkw 0x9ff6eaea00000000 0xecffb75750000000 0x1fffe0e000000000 0x18ffff0700000000

def z494 : W := mkw 0x0018a8ab208ac5a8 0x0800c5455904562d 0xa038f8ff008fc7f7 0x6d01c7c7f8047e3f

def z495 : W := mkw 0x00c2424003241200 0x0006121200192090 0xe7c7e7e01ffe3f1e 0xdf3e3f3f00fff1f8

def z496 : W := mkw 0xf5e7637897761b61 0x27af3b1bc4bbb0db 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z497 : W := mkw 0xa0c3435003361b60 0x05061a1a8019b0db 0x65c707001ffe3ffe 0xe32e383800fff1ff

def z498 : W := mkw 0xa0c3637803261320 0x05061b1bc0193099 0x87c7e7f80f0e0704 0x5c3e3f3fc0787038

def z499 : W := mkw 0x0a18a02b688a41a8 0x0850c5015b44520d 0x5a38e01fe88e00f4 0x3ad1c700ff447007

def z500 : W := mkw 0xc0bfe13f20d048c4 0xbe05ff09f9068246 0x003fe01f00f000f8 0x2801ff00f8078007

def z501 : W := mkw 0xdffffffff8dbedec 0xfeffffffffc6df6f 0xfffffffff8ffffff 0xffffffffffc7ffff

def z502 : W := mkw 0x00000000480a8528 0x0000000002405429 0x00000000080e0704 0x4000000000407038

def z503 : W := mkw 0xb5c3777897373b62 0x45ae1bbbc4b9b9db 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z504 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0x1dc01f00f701f801 0x80ee00f807b80fc0

def z505 : W := mkw 0x000000010002c5a8 0x000000000800162d 0x200000000001c7e3 0x6100000000000e3f

def z506 : W := mkw 0x00082029688ac5a8 0x000041014b44562d 0xe200e0f8e88fc7f7 0x7f100707c7447e3f

def z507 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0x07c7e7e000000000 0x003e3f3f00000000

def z508 : W := mkw 0x000028aa00028528 0x0800014550001429 0x000000e000000700 0x4000000700000038

def z509 : W := mkw 0x5fbfd515b0d168c4 0x32fdfea8ad868b46 0xffffff1ff0f1f8fb 0xbffffff8ff878fc7

def z510 : W := mkw 0x0b9ae8ab6eaec5a9 0x285cd7455b75762d 0xfbf8f8ffef8fc7f7 0x7fdfc7c7ff7c7e3f

def z511 : W := mkw 0xe0ef637d23f65be4 0x17077b1be91fb2df 0xe7ffe7ff1ffe3ffe 0xff3fff3ff8fff1ff

def z512 : W := mkw 0x14011515901168c4 0x10a008a8ac808b46 0xfc001f1ff001f8e3 0xb7e000f8ff800fc7

def z513 : W := mkw 0x81c2424000000000 0xe40e121200000000 0x01c0000000000000 0x000e000000000000

def z514 : W := mkw 0x0000202800000000 0x0000010140000000 0x8200e0f800000000 0x1c100707c0000000

def z515 : W := mkw 0xd46d3fffb0d168c4 0xdea369fffd868b46 0xfc3f1ffff0f1f8fb 0xbfe1f8ffff878fc7

def z516 : W := mkw 0x1400000090000000 0x00a0000004800000 0x5c000000f0000000 0x12e0000007800000

def z517 : W := mkw 0xabc26ae84f269722 0x455e1357427934b9 0x03c0e0e00f0e0704 0x401e070700787038

def z518 : W := mkw 0x40080000fcc80001 0x0200400007e64000 0x00000000e0000000 0x0000000007000000

def z519 : W := mkw 0xa0c3637803361b60 0x05061b1bc019b0db 0x05c7e71817fe38fc 0xa82e3f38c0bff1c7

def z520 : W := mkw 0x2000000003341a40 0x010000000019a0d2 0x0000000017703808 0x8000000000bb81c0

def z521 : W := mkw 0xabd3e3784f3e1b61 0x255e9f1bc279f0db 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z522 : W := mkw 0x1fb6c0004e2c0001 0x20fdb60002716000 0x1fffe0000f0e0004 0x18ffff0000787000

def z523 : W := mkw 0x1f000000dc000000 0x00f8000006e00000 0x18000000e0000000 0x00c0000007000000

def z524 : W := mkw 0x1f401ec0dc01a402 0x40fa00f606e00d20 0x9fc01fe0e001c001 0x14fe00ff07000e00

def z525 : W := mkw 0x0000202b000241a8 0x080001015800120d 0x0000001f000000e0 0x20000000f8000007

def z526 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0x1bf8e000ef0e0004 0x00dfc70007787000

def z527 : W := mkw 0xa001213800120960 0x05000909c000904b 0x00000018000000e0 0x20000000c0000007

def z528 : W := mkw 0x0008000020800000 0x0000400001040000 0x58380000e0800010 0x1ac1c00007040000

def z529 : W := mkw 0x5fbec000fcc80001 0x22fdf60007e64000 0x1fffe000e0000000 0x18ffff0007000000

def z530 : W := mkw 0x15a6400000000000 0x20ad320000000000 0x05c7000000000000 0x002e380000000000

def z531 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0x0238e0ff088e07f4 0x6811c707f844703f

def z532 : W := mkw 0x0000000000000000 0x0000000000000000 0x47c000001f000000 0x123e000000f80000

def z533 : W := mkw 0xa040226801021320 0x0502011340081099 0x000000e000000700 0x4000000700000038

def z534 : W := mkw 0xa0c3637802360960 0x05061b1bc011b04b 0x87c7e7f800fe00fc 0x3c3e3f3fc007f007

def z535 : W := mkw 0xa0c3637803361b60 0x05061b1bc019b0db 0xa5c707f817703fea 0xe52e383fc0bb81ff

def z536 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0xb8381f1fe001f8e3 0xa5c1c0f8ff000fc7

def z537 : W := mkw 0x1f400ac0dd009602 0x40fa005606e804b0 0x5fc000e0ff000700 0x52fe000707f80038

def z538 : W := mkw 0x0040024000000000 0x0002001200000000 0x87c007e000000000 0x143e003f00000000

def z539 : W := mkw 0x5424000090400000 0x02a1200004820000 0x0407000010700008 0x0020380000838000

def z540 : W := mkw 0x5f3c9c80fcc9a403 0x62f9e4e407e64d20 0x18381800e001c001 0x00c1c0c007000e00

def z541 : W := mkw 0x0018a02b688ac5a8 0x0800c5015b44562d 0x6038e01fe88fc7f7 0x6b01c700ff447e3f

def z542 : W := mkw 0x0a18a8aa688a8528 0x0850c54553445429 0x5a38e0e0e88e0714 0x5ad1c70707447038

def z543 : W := mkw 0xf4ef6378b3f61b60 0x07a77b1bc59fb0db 0xffffe7f8fffe3ffe 0xffffff3fc7fff1ff

def z544 : W := mkw 0x000828ab2082c5a8 0x080041455904162d 0xf83818ffe081c7f3 0x7fc1c0c7ff040e3f

def z545 : W := mkw 0x403c800020c80001 0x2201e40001064000 0x0038000000000000 0x0001c00000000000

def z546 : W := mkw 0x95e7777c00000000 0xf4af3bbbe0000000 0x87c7e7f800000000 0x1c3e3f3fc0000000

def z547 : W := mkw 0x5fa64000de640001 0x22fd320006f32000 0x5fc70000ff700008 0x12fe380007fb8000

def z548 : W := mkw 0xa0c37ffe03361b60 0xdd061bfff019b0db 0xe7c7ffff1ffe3ffe 0xff3e3ffff8fff1ff

def z549 : W := mkw 0x542d1514b0d12844 0x12a168a8a5868942 0x5c3f0700f0f03818 0x9ae1f838078781c0

def z550 : W := mkw 0x0000140000012000 0x000000a000000900 0xa0001f000001f803 0x850000f800000fc0

def z551 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0x183f181fe0f1c0f9 0x28c1f8c0ff078e07

def z552 : W := mkw 0xa0c3435003341a40 0x05061a1a8019a0d2 0x47c7e7001ffe381c 0x9a3e3f3800fff1c0

def z553 : W := mkw 0xa041377d01137be4 0x150209bbe8089bdf 0xa0001fff0001ffe3 0xe50000fff8000fff

def z554 : W := mkw 0xaa9be9bb6abecde8 0x0d54df4ddb55f66f 0xfa3ff8ffe8ffc7ff 0x7fd1ffc7ff47fe3f

def z555 : W := mkw 0x5f3c8000fcc80001 0x22f9e40007e64000 0x5ff80000ff000000 0x12ffc00007f80000

def z556 : W := mkw 0xa0c3637803361b60 0x05061b1bc019b0db 0xa3c0e7f80f0e3fe6 0xe51e073fc07871ff

def z557 : W := mkw 0x1ff6dec000000000 0x60ffb6f600000000 0x9fffffe000000000 0x1cffffff00000000

def z558 : W := mkw 0x1fd2dec0df2db603 0x60fe96f606f96db0 0xffc0ffe0ff0fff07 0xd7fe07ff07f87ff8

def z559 : W := mkw 0x142d151520804080 0x10a168a8a9040204 0xfc3f1f1fe081c0f3 0x3fe1f8f8ff040e07

def z560 : W := mkw 0x40080000b0c00000 0x0200400005860000 0x40000000f0f00018 0x0200000007878000

def z561 : W := mkw 0xa0c36bfb0336dfe8 0x0d061b5fd819b6ff 0xe7c7ffff1fffffff 0xff3e3ffff8ffffff

def z562 : W := mkw 0x0b0008804c008402 0x4058004402600420 0x0000000000000000 0x0000000000000000

def z563 : W := mkw 0x80402aea00000000 0xcc02015750000000 0x000000e000000000 0x0000000700000000

def z564 : W := mkw 0x4000000090512844 0x0200000004828942 0x0000000010703808 0x80000000008381c0

def z565 : W := mkw 0xaadbe3786bbe1b60 0x0556df1bc35df0db 0xffffe7f8fffe3ffe 0xffffff3fc7fff1ff

def z566 : W := mkw 0x80c3435000000000 0x04061a1a80000000 0x05c7070000000000 0x002e383800000000

def z567 : W := mkw 0xa083613803361b60 0x05041b09c019b0db 0x6007e0181ffe3ffe 0xeb003f00c0fff1ff

def z568 : W := mkw 0x0b92c00000000000 0x205c960000000000 0x03c0e00000000000 0x001e070000000000

def z569 : W := mkw 0xdfffe378feec0001 0x26ffff1bc7f76000 0xdfffe7f8fffe001c 0x1effff3fc7fff000

def z570 : W := mkw 0x0a0028a848028520 0x0050014542401429 0xfa00f8f8e88fc7f7 0x7fd007c7c7447e3f

def z571 : W := mkw 0x95f7f77e00000000 0xfcafbfbbf0000000 0x05ffe71f00000000 0x082fff38f8000000

def z572 : W := mkw 0xa041237801121b60 0x0502091bc00890db 0xe200e7f8088e3ff6 0xff10073fc04471ff

def z573 : W := mkw 0x4a18a8abfeeec5a9 0x0a50c5455ff7762d 0xfa38f8ffffffc7ff 0x7fd1c7c7fffffe3f

def z574 : W := mkw 0xf5e7435097741a41 0x27af3a1a84bba0d2 0x05c7070017703808 0x802e383800bb81c0

def z575 : W := mkw 0x0008000120804080 0x0000400009040204 0x0038001f008000f0 0x2801c000f8040007

def z576 : W := mkw 0x8a51bffe00000000 0xdc528dfff0000000 0x9a38ffff00000000 0x1cd1c7fff8000000

def z577 : W := mkw 0xe0ffe37823fe1b61 0x2707ff1bc11ff0db 0xe7ffe7f81ffe3ffe 0xff3fff3fc0fff1ff

def z578 : W := mkw 0xa0c3435003341a40 0x05061a1a8019a0d2 0xe7c707e01f703f0a 0xd73e383f00fb81f8

def z579 : W := mkw 0x0a10888248088408 0x0850844412404420 0x0000000000000000 0x0000000000000000

def z580 : W := mkw 0x1f824000de240000 0x00fc120006f12000 0x5fc7e000fffe001c 0x1afe3f0007fff000

def z581 : W := mkw 0xe0bfe13822fe0961 0x2705ff09c117f04b 0x003fe01800fe00fc 0x2801ff00c007f007

def z582 : W := mkw 0x8bd2eaea4d009602 0xec5e9757526804b0 0x03c0e0e00f000700 0x401e070700780038

def z583 : W := mkw 0x1fbee8ab688ac5a8 0x28fdf7455b44562d 0xfffff8ffe88fc7f7 0x7fffffc7ff447e3f

def z584 : W := mkw 0x5fbec880feec8401 0x22fdf64407f76420 0xfffff8e0ffffc71f 0x5fffffc707fffe38

def z585 : W := mkw 0xb5c3575097353a42 0x45ae1aba84b9a9d2 0x05c7070017703808 0x802e383800bb81c0

def z586 : W := mkw 0x542d0110b0d00840 0x02a1680885868042 0xfc3f0718f0f038fa 0xbfe1f838c78781c7

def z587 : W := mkw 0x5fbfd514feec0001 0x32fdfea8a7f76000 0xdfffff1ffffe001c 0x1efffff8fffff000

def z588 : W := mkw 0x14081401b0816080 0x00a040a00d840b04 0xfc381f1ff081f8f3 0xbfe1c0f8ff840fc7

def z589 : W := mkw 0x0182400006240001 0x200c120000312000 0x01c0000007000000 0x000e000000380000

def z590 : W := mkw 0x0b400ac04d009602 0x405a0056026804b0 0xfbc018e0ef01c703 0x57de00c707780e38

def z591 : W := mkw 0x5f3c9c86fcc80001 0xfaf9e4e437e64000 0x18381807e0000000 0x00c1c0c03f000000

def z592 : W := mkw 0x9f413ffedd01b602 0xdcfa09fff6e80db0 0xffc01fffff01ff03 0xd7fe00fffff80ff8

def z593 : W := mkw 0xa083613802360960 0x05041b09c011b04b 0xe207e0f808fe07fe 0x7f103f07c047f03f

def z594 : W := mkw 0x0a18a8abfd8bf7aa 0x0850c5455fec5fbd 0xfa38f8ffff8ffff7 0xffd1c7c7fffc7fff

def z595 : W := mkw 0x542c1405b0c16084 0x12a160a02d860b04 0x5c3f1807f0f1c019 0x1ae1f8c03f878e00

def z596 : W := mkw 0x5e2d1d95f8d1ecc4 0x12f168ecafc68f66 0xfe3f1ffff8f1fffb 0xfff1f8ffffc78fff

def z597 : W := mkw 0x1f001c80dd01b602 0x40f800e406e80db0 0x78001800ff01ff03 0xc3c000c007f80ff8

def z598 : W := mkw 0x9fb7e13e00000000 0xbcfdbf09f0000000 0x1fffe01f00000000 0x18ffff00f8000000

def z599 : W := mkw 0x5f6c1ec5fdc1f686 0x52fb60f62fee0fb4 0xfff81fe7ff01ff03 0xd7ffc0ff3ff80ff8

def z600 : W := mkw 0x5fffdfd5fffdfec7 0x72fffefeafffeff6 0xffffffffffffffff 0xffffffffffffffff

def z601 : W := mkw 0x5fbfc115fefc48c5 0x32fdfe08aff7e246 0x5fffe01ffffe00fc 0x3affff00fffff007

def z602 : W := mkw 0x0000000000000000 0x0000000000000000 0xe400070010003802 0x97200038008001c0

def z603 : W := mkw 0xdfffd754feec0001 0xf6fffebaa7f76000 0x5fffe700fffe001c 0x1affff3807fff000

def z604 : W := mkw 0x4025011400500844 0x12012808a0028042 0x0007000000700008 0x0000380000038000

def z605 : W := mkw 0x5e3cbcaff8cbe5ac 0x1af1e5e57fc65f2d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z606 : W := mkw 0x9ffffffffd8bf7aa 0xfcffffffffec5fbd 0xffffffffff8ffff7 0xfffffffffffc7fff

def z607 : W := mkw 0x1f000880dc008400 0x00f8004406e00420 0xffc018e0ff01c703 0x57fe00c707f80e38

def z608 : W := mkw 0xa0c3637803341a40 0x05061b1bc019a0d2 0x87c7e7f817703808 0x9c3e3f3fc0bb81c0

def z609 : W := mkw 0x4abee8ab6aeec5a9 0x2a55f7455b57762d 0xfa3ff8ffe8ffc7ff 0x7fd1ffc7ff47fe3f

def z610 : W := mkw 0x000028ab0002c5a8 0x080001455800162d 0xe200f8ff088fc7f7 0x7f1007c7f8447e3f

def z611 : W := mkw 0x542d3dbfb0d3edec 0x1aa169edfd869f6f 0xfc3f1ffff0f1fffb 0xffe1f8ffff878fff

def z612 : W := mkw 0xffffffffb3f77be4 0xfffffffffd9fbbdf 0xffffffffffffffff 0xffffffffffffffff

def z613 : W := mkw 0x1540164000000000 0x40aa00b200000000 0x05c0070000000000 0x002e003800000000

def z614 : W := mkw 0x00000001001168c4 0x0000000008008b46 0x200000000001f8e3 0xa100000000000fc7

def z615 : W := mkw 0x0a401ec04901b602 0x405200f602480db0 0xfa001fe0e801ff03 0xd7d000ff07400ff8

def z616 : W := mkw 0x54bec000b2ec0001 0x22a5f60005976000 0x5c3fe000f0fe001c 0x1ae1ff000787f000

def z617 : W := mkw 0x0b50aaea4d0a972a 0x485a8557526854b9 0x03c0e0e00f0e0704 0x401e070700787038

def z618 : W := mkw 0x0000202800020120 0x0000010140001009 0xa00000f8000007e2 0x65000007c000003f

def z619 : W := mkw 0xdffffffeb0c00000 0xfefffffff5860000 0xdffffffff0f00018 0x1effffffff878000

def z620 : W := mkw 0xdffffffffefd68c5 0xfefffffffff7eb46 0xfffffffffffff8ff 0xbfffffffffffffc7

def z621 : W := mkw 0x5f7dbffffddbffee 0x5afbedffffeedfff 0xffffffffffffffff 0xffffffffffffffff

def z622 : W := mkw 0x95e77ffe00000000 0xfcaf3bfff0000000 0x85c71fff00000000 0x042e38fff8000000

def z623 : W := mkw 0xa041237801121b60 0x0502091bc00890db 0xe40707f810f03ffa 0xff20383fc08781ff

def z624 : W := mkw 0x5fbfd514fefd2845 0x32fdfea8a7f7e942 0x5fffe700fffe381c 0x9affff3807fff1c0

def z625 : W := mkw 0x1f001c80dc01a402 0x40f800e406e00d20 0xfa0018e0e801c703 0x57d000c707400e38

def z626 : W := mkw 0x0a18a028688a0120 0x0050c50143445009 0xfa38e0f8e88e07f6 0x7fd1c707c744703f

def z627 : W := mkw 0xa0c2626803261320 0x0506131340193099 0xe7c0e7e01f0e3f06 0xd73e073f00f871f8

def z628 : W := mkw 0x1f401ec04d009602 0x40fa00f6026804b0 0x9fc01fe00f000700 0x54fe00ff00780038

def z629 : W := mkw 0xc0bfe13e22ec0001 0xbe05ff09f1176000 0x003fe01f00fe001c 0x0801ff00f807f000

def z630 : W := mkw 0x1f403eebdd03f7aa 0x48fa01f75ee81fbd 0xffc01fffff01ffe3 0xf7fe00fffff80fff

def z631 : W := mkw 0x1e001c80d801a400 0x00f000e406c00d20 0xfe001fe0f801ff03 0xd7f000ff07c00ff8

def z632 : W := mkw 0xfefffffffbffffec 0x1ff7ffffffdfffff 0xffffffffffffffff 0xffffffffffffffff

def z633 : W := mkw 0x9fffffff6888c488 0xfcfffffffb444624 0x9fffffffe001c001 0x1cffffffff000e00

def z634 : W := mkw 0x8bdaeaeb688ac5a8 0xec5ed7575b44562d 0xfbf8f8ffe88fc7f7 0x7fdfc7c7ff447e3f

def z635 : W := mkw 0x0a1888836888c488 0x0850c4441b444624 0xf838181fe081c0f3 0x3fc1c0c0ff040e07

def z636 : W := mkw 0xa0c3637801121b60 0x05061b1bc00890db 0xa7c7e7f800003fe2 0xfd3e3f3fc00001ff

def z637 : W := mkw 0xdfffffff20d048c4 0xfefffffff9068246 0x9fffffff00f000f8 0x3cfffffff8078007

def z638 : W := mkw 0x403da13f20da49ec 0x1a01ed09f906d24f 0x003fe01f00fe00fc 0x2801ff00f807f007

def z639 : W := mkw 0x5524000094400001 0x22a9200004a20000 0x0000000000000000 0x0000000000000000

def z640 : W := mkw 0x00001c800001a402 0x400000e400000d20 0x000018000001c001 0x000000c000000e00

def z641 : W := mkw 0x5fbec000ffedb603 0x22fdf60007ff6db0 0x7fffe000ffffff1f 0xdbffff0007fffff8

def z642 : W := mkw 0x00401ec0dd01b602 0x400200f606e80db0 0xe0001fe0ff01ff03 0xc70000ff07f80ff8

def z643 : W := mkw 0x0a188001688ac5a8 0x0050c4000b44562d 0x7a38e000e88fc7f7 0x7bd1c70007447e3f

def z644 : W := mkw 0x402d011520d048c4 0x12016808a9068246 0xe43f071f10f038fa 0xbf21f838f88781c7

def z645 : W := mkw 0x00401ec000000000 0x400200f600000000 0x80001fe000000000 0x040000ff00000000

def z646 : W := mkw 0x1f58beeb688ac5a8 0x48fac5f75b44562d 0xfff8ffffe88fc7f7 0x7fffc7ffff447e3f

def z647 : W := mkw 0x1f401ec00101b602 0x40fa00f600080db0 0xbfc01fe00001ff03 0xd5fe00ff00000ff8

def z648 : W := mkw 0x0018a02b208a41a8 0x0800c5015904520d 0xe238e0ff088e07f6 0x7f11c707f844703f

def z649 : W := mkw 0xdfffffffb0c16084 0xfefffffffd860b04 0x9fffffffe001c001 0x1cffffffff000e00

def z650 : W := mkw 0x5f2d1515fcd168c4 0x12f968a8afe68b46 0xffff1f1ffff1f8fb 0xbffff8f8ffff8fc7

def z651 : W := mkw 0x5e3ca8abf8cac5a8 0x0af1e5455fc6562d 0xfe3ff8fff8ffc7ff 0x7ff1ffc7ffc7fe3f

def z652 : W := mkw 0x9ff7e37800000000 0x24ffbf1bc0000000 0x9fffe7f800000000 0x1cffff3fc0000000

def z653 : W := mkw 0x1f401ec090012000 0x40fa00f604800900 0xffc01fe0f001f803 0x97fe00ff07800fc0

def z654 : W := mkw 0xbfffffff6bbedfe8 0xfdfffffffb5df6ff 0xffffffffffffffff 0xffffffffffffffff

def z655 : W := mkw 0x5fbec00022ec0001 0x22fdf60001176000 0x1fffe00000fe001c 0x18ffff000007f000

def z656 : W := mkw 0xbfc35fd0df35be42 0x45fe1afe86f9adf2 0xffc71fe0ff71ff0b 0xd7fe38ff07fb8ff8

def z657 : W := mkw 0x9ffffffe68880000 0xfcfffffff3444000 0xdfffffffe88e0014 0x1effffffff447000

def z658 : W := mkw 0x542c0001b0c04080 0x02a160000d860204 0xfc3f181ff0f1c0fb 0x3fe1f8c0ff878e07

def z659 : W := mkw 0x7fbec000fffe1b61 0x23fdf60007fff0db 0x7fffe000fffe3ffe 0xfbffff0007fff1ff

def z660 : W := mkw 0xa0cb637923b65be0 0x05065b1bc91db2df 0xffffffffffffffff 0xffffffffffffffff

def z661 : W := mkw 0xfffff77dffff7be5 0x37ffffbbeffffbdf 0xffffffffffffffff 0xffffffffffffffff

def z662 : W := mkw 0xa0c2626803261320 0x0506131340193099 0xe3c0e0f80f8e07f6 0x7f1e0707c07c703f

def z663 : W := mkw 0x5f481ec0ffedb603 0x42fa40f607ff6db0 0xffc01fe0ffffff1f 0xd7fe00ff07fffff8

def z664 : W := mkw 0x9ff7ffff0002c5a8 0xfcffbffff800162d 0xbfffffff0001c7e3 0x7dfffffff8000e3f

def z665 : W := mkw 0x2000202803361b60 0x010001014019b0db 0xe200e0f81ffe3ffe 0xff100707c0fff1ff

def z666 : W := mkw 0xa0c37ff80337bf62 0x45061bffc019bdfb 0xe7c7fff81fffffff 0xff3e3fffc0ffffff

def z667 : W := mkw 0x1f401ec0dc000000 0x40fa00f606e00000 0xdfc01fe0ff000000 0x16fe00ff07f80000

def z668 : W := mkw 0x546d1fd5b1d1fec6 0x52a368fead8e8ff6 0xfc3f1ffff0f1fffb 0xffe1f8ffff878fff

def z669 : W := mkw 0x0a1888836888c488 0x0850c4441b444624 0xfa3818e7e801c703 0x57d1c0c73f400e38

def z670 : W := mkw 0x542c1405b0c16084 0x12a160a02d860b04 0xfc381f07f001f803 0x97e1c0f83f800fc0

def z671 : W := mkw 0x80c3637802240000 0x04061b1bc0112000 0xc7c7e7f81ffe001c 0x1e3e3f3fc0fff000

def z672 : W := mkw 0x9f413ffe00000000 0xdcfa09fff0000000 0x9fc01fff00000000 0x14fe00fff8000000

def z673 : W := mkw 0x0040164001013202 0x400200b200080990 0x0000070000003800 0x80000038000001c0

def z674 : W := mkw 0x00010115001048c4 0x10000808a8008246 0x0000001f000000e0 0x20000000f8000007

def z675 : W := mkw 0x0a18a8ab20804080 0x0850c54559040204 0xfa38f8ffe081c0f3 0x3fd1c7c7ff040e07

def z676 : W := mkw 0x8adbebfb688ac5a8 0x0c56df5fdb44562d 0xffffffffe88fc7f7 0x7fffffffff447e3f

def z677 : W := mkw 0x5f3c9405fcc96085 0x32f9e4a02fe64b04 0x18381807e001c001 0x00c1c0c03f000e00

def z678 : W := mkw 0xf4af753db2f769e4 0x17a57ba9ed97bb4f 0xfc3fff1ff0fff8ff 0xbfe1fff8ff87ffc7

def z679 : W := mkw 0x1f481ec1fd81f682 0x40fa40f60fec0fb4 0xfff81fffff81fff3 0xffffc0fffffc0fff

def z680 : W := mkw 0x9fe75fd4dd01b602 0xf4ff3afea6e80db0 0xffc71fe0ff01ff03 0xd7fe38ff07f80ff8

def z681 : W := mkw 0xbfc27ee8df27b722 0x45fe13f746f93db9 0xffc0ffe0ff0fff07 0xd7fe07ff07f87ff8

def z682 : W := mkw 0x1f001c80dc01a402 0x40f800e406e00d20 0xfc001f00f001f803 0x97e000f807800fc0

def z683 : W := mkw 0x2a18a8ab6bbedfe8 0x0950c5455b5df6ff 0xfa38f8ffffffffff 0xffd1c7c7ffffffff

def z684 : W := mkw 0x80c37ffe00000000 0xdc061bfff0000000 0x87c7ffff00000000 0x1c3e3ffff8000000

def z685 : W := mkw 0x1401151090112840 0x00a008a884808942 0xfc071f18f0f1f8fb 0xbfe038f8c7878fc7

def z686 : W := mkw 0x000828ab688ac5a8 0x080041455b44562d 0xe00018ffe88fc7f7 0x670000c7ff447e3f

def z687 : W := mkw 0x0a18a8ab6888c488 0x0850c5455b444624 0x9a38f8ffe001c001 0x1cd1c7c7ff000e00

def z688 : W := mkw 0x0a00088048008400 0x0050004402400420 0x18001800e001c001 0x00c000c007000e00

def z689 : W := mkw 0x00403eeb0103f7aa 0x480201f758081fbd 0xa0001fff0001ffe3 0xe50000fff8000fff

def z690 : W := mkw 0x54251515905168c4 0x12a128a8ac828b46 0xa4071f1f1071f8eb 0xa52038f8f8838fc7

def z691 : W := mkw 0x0b0000004c000000 0x0058000002600000 0x03c000000f000000 0x001e000000780000

def z692 : W := mkw 0x2000000003261320 0x0100000000193099 0x000000000f0e0704 0x4000000000787038

def z693 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0x1dff0000f7700008 0x00eff80007bb8000

def z694 : W := mkw 0x00080001688ac5a8 0x000040000b44562d 0xf838181fe88fc7f7 0x7fc1c0c0ff447e3f

def z695 : W := mkw 0x9fd2feeadd01b602 0xecfe97f756e80db0 0xffc0ffe0ff01ff03 0xd7fe07ff07f80ff8

def z696 : W := mkw 0x5fbffdbffeffeded 0x3afdffedfff7ff6f 0xffffffffffffffff 0xffffffffffffffff

def z697 : W := mkw 0x5f3c8000fcc80001 0x22f9e40007e64000 0x5a38e000e88e0014 0x1ad1c70007447000

def z698 : W := mkw 0x14401ec09101b602 0x40a200f604880db0 0xfc001fe0f001ff03 0xd7e000ff07800ff8

def z699 : W := mkw 0x00401ec00101b602 0x400200f600080db0 0xe7c01fe01f01ff03 0xd73e00ff00f80ff8

def z700 : W := mkw 0x9fffffff20804080 0xfcfffffff9040204 0xffffffffe081c0f3 0x3fffffffff040e07

def z701 : W := mkw 0xdffffffffeeec5a9 0xfefffffffff7762d 0xffffffffffffc7ff 0x7ffffffffffffe3f

def z702 : W := mkw 0xd5ef5755b0d168c4 0xf6af7abaad868b46 0xfdff1f1ff0f1f8fb 0xbfeff8f8ff878fc7

def z703 : W := mkw 0x0001011000100840 0x0000080880008042 0x0007001800f000f8 0x28003800c0078007

def z704 : W := mkw 0x402d011520d048c4 0x12016808a9068246 0xf83f181fe0f1c0fb 0x3fc1f8c0ff078e07

def z705 : W := mkw 0x5fbfc110fefc0841 0x22fdfe0887f7e042 0xffffe718fffe38fe 0xbfffff38c7fff1c7

def z706 : W := mkw 0xaac36bf84b369f60 0x05561b5fc259b4fb 0xffc7fff8ffffffff 0xfffe3fffc7ffffff

def z707 : W := mkw 0xa0492379699adfe8 0x0502491bcb4cd6ff 0xe00007f8e88ffff7 0xe700003fc7447fff

def z708 : W := mkw 0x0082400002240000 0x0004120000112000 0xe7c7e0e01ffe071e 0x5f3e3f0700fff038

def z709 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0x1bffe000effe001c 0x08dfff00077ff000

def z710 : W := mkw 0x0092c000022c0001 0x2004960000116000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z711 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0x47c7e000fffe001c 0x023e3f0007fff000

def z712 : W := mkw 0xff7da378fdda1b61 0x27fbed1bc7eed0db 0xb83807f8e0003fe2 0xe5c1c03fc70001ff

def z713 : W := mkw 0xa0413fff01137be4 0xdd0209fff8089bdf 0xa0001fff0001ffe3 0xe50000fff8000fff

def z714 : W := mkw 0x55ae4001b6f568c5 0x22ad72000db7ab46 0x65c70000f7f1f8fb 0xa32e380007bf8fc7

def z715 : W := mkw 0x5424140490412004 0x12a120a024820900 0x1838180700000000 0x00c1c0c038000000

def z716 : W := mkw 0xaadbcbd36bbcdec8 0x0d56de5e9b5de6f6 0x1dff1f07f771f809 0x80eff8f83fbb8fc0

def z717 : W := mkw 0x1f641ec4dd01b602 0x50fb20f626e80db0 0xfff81fe7ff01ff03 0xd7ffc0ff3ff80ff8

def z718 : W := mkw 0x1f251514dc000000 0x10f928a8a6e00000 0xdfff1f1fff000000 0x1efff8f8fff80000

def z719 : W := mkw 0xbf837db8de37ad62 0x45fc1bedc6f1bd6b 0x1807f818e0ffc0fd 0x28c03fc0c707fe07

def z720 : W := mkw 0xbff7e37e03361b60 0xbdffbf1bf019b0db 0xffffe7ff1ffe3ffe 0xffffff3ff8fff1ff

def z721 : W := mkw 0x00080001208a41a8 0x000040000904520d 0x60000000088e07f6 0x630000000044703f

def z722 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0xfe38fffff88ffff7 0xfff1c7ffffc47fff

def z723 : W := mkw 0x40082029b0d369e4 0x020041014d869b4f 0xe200e0f8f8ffffff 0xff100707c7c7ffff

def z724 : W := mkw 0x408a400022ec0001 0x0204520001176000 0x0007e00000fe001c 0x08003f000007f000

def z725 : W := mkw 0xbff6feee03261320 0xfdffb7f770193099 0x1bf8f8e70f0e0704 0x40dfc7c738787038

def z726 : W := mkw 0x8bb7e13e4e2c0001 0xbc5dbf09f2716000 0x03ffe01f0f0e0004 0x081fff00f8787000

def z727 : W := mkw 0x1425151400000000 0x10a128a8a0000000 0x98381f1f00000000 0x04c1c0f8f8000000

def z728 : W := mkw 0x5f481ec1fffdfec7 0x42fa40f60fffeff6 0xffc01fe0ffffffff 0xf7fe00ff07ffffff

def z729 : W := mkw 0x3425151403361b60 0x11a128a8a019b0db 0xfc3f1f1f1ffe3ffe 0xffe1f8f8f8fff1ff

def z730 : W := mkw 0x1e34a8aa00000000 0x08f1a54550000000 0x9e3ff8ff00000000 0x1cf1ffc7f8000000

def z731 : W := mkw 0x9fd2feea00000000 0xecfe97f750000000 0x9ff8ffff00000000 0x1cffc7fff8000000

def z732 : W := mkw 0x0082400002240000 0x0004120000112000 0x05c7e00017fe001c 0x082e3f0000bff000

def z733 : W := mkw 0x9ff7fffe02240000 0xfcffbffff0112000 0x9fffffff17700008 0x1cfffffff8bb8000

def z734 : W := mkw 0xbff7fffe03361b60 0xfdffbffff019b0db 0x9fffffff1f7e3f0c 0xdcfffffff8fbf1f8

def z735 : W := mkw 0xaa51abfa01121b60 0x0d528d5fd00890db 0xba38ffff00003fe2 0xfdd1c7fff80001ff

def z736 : W := mkw 0xf4ee766db3e773a4 0x17a773b36d9f3b9d 0x1bf8f8e7ef0fc705 0x40dfc7c73f787e38

def z737 : W := mkw 0x14a7551400000000 0x10a53aa8a0000000 0x9fffff1f00000000 0x1cfffff8f8000000

def z738 : W := mkw 0x95ef5755688ac5a8 0xf4af7abaab44562d 0x65c70700e88fc7f7 0x632e383807447e3f

def z739 : W := mkw 0x9f75bffedd01b602 0xfcfbadfff6e80db0 0xb8381fffe001ff03 0xc5c1c0ffff000ff8

def z740 : W := mkw 0x5fbedc80feec0001 0x62fdf6e407f76000 0x5ffff800fffe001c 0x1affffc007fff000

def z741 : W := mkw 0x40fedec023edb603 0x6207f6f6011f6db0 0xa03fffe000ffff1f 0xcd01ffff0007fff8

def z742 : W := mkw 0x80b7e13edd01b602 0xbc05bf09f6e80db0 0x603fe01fff01ff03 0xcb01ff00fff80ff8

def z743 : W := mkw 0xdff7fffe90512844 0xfeffbffff4828942 0xffffffff10f038fa 0xbffffffff88781c7

def z744 : W := mkw 0x1f34bcae480a8528 0xf8f9a5e572405429 0x1a38f8e7080e0704 0x40d1c7c738407038

def z745 : W := mkw 0x15401640dd01b602 0x40aa00b206e80db0 0xe7c007e0ff01ff03 0xd73e003f07f80ff8

def z746 : W := mkw 0xbff7fffe01021320 0xfdffbffff0081099 0x9fffffff00000700 0x5cfffffff8000038

def z747 : W := mkw 0x80b7e13e02240000 0xbc05bf09f0112000 0x47ffe01f1ffe001c 0x1a3fff00f8fff000

def z748 : W := mkw 0xbff7fffe02360960 0xfdffbffff011b04b 0xdfffffff1ffe00fc 0x3efffffff8fff007

def z749 : W := mkw 0x9ff7fffe05001202 0xfcffbffff0280090 0x9fffffff07000000 0x1cfffffff8380000

def z750 : W := mkw 0x0b8240004e240000 0x005c120002712000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z751 : W := mkw 0x94653ffe00000000 0xdca329fff0000000 0x98381fff00000000 0x04c1c0fff8000000

def z752 : W := mkw 0x8a51bffe00000000 0xdc528dfff0000000 0x98381fff00000000 0x04c1c0fff8000000

def z753 : W := mkw 0x40090111b0d168c4 0x020048088d868b46 0x60070018f0f1f8fb 0xab003800c7878fc7

def z754 : W := mkw 0x0008000120804080 0x0000400009040204 0x00000000008000f0 0x2000000000040007

def z755 : W := mkw 0x000800016aaec5a8 0x000040000b55762d 0x60000000ffffc7ff 0x6300000007fffe3f

def z756 : W := mkw 0xa04123780113bf62 0x0502091bc0089dfb 0xa00007f80001ffe3 0xe500003fc0000fff

def z757 : W := mkw 0x1f75bffe00000000 0x58fbadfff0000000 0x9fffffff00000000 0x1cfffffff8000000

def z758 : W := mkw 0x00080001688ac5a8 0x000040000b44562d 0x20000000e001c7e3 0x6100000007000e3f

def z759 : W := mkw 0x8ad3ebfa49009600 0x0c569f5fd24804b0 0xffffffffff01ff03 0xdffffffffff80ff8

def z760 : W := mkw 0x8bd2eaea4d009602 0xec5e9757526804b0 0xfbf8f8ffef01c703 0x5fdfc7c7ff780e38

def z761 : W := mkw 0x0082400002240000 0x0004120000112000 0x07c7e0001f7e000c 0x003e3f0000fbf000

def z762 : W := mkw 0x0a10a8aa48028520 0x0850854552401429 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z763 : W := mkw 0x1e251d9400000000 0x10f128eca0000000 0x9e3f1fff00000000 0x1cf1f8fff8000000

def z764 : W := mkw 0x1f109c82dc01a402 0x48f884e416e00d20 0x18381807e001c001 0x00c1c0c03f000e00

def z765 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0xfe3ff8fff8ffc7ff 0x7ff1ffc7ffc7fe3f

def z766 : W := mkw 0x9ff7fffe9501b602 0xfcffbffff4a80db0 0xbfffffff1701ff03 0xddfffffff8b80ff8

def z767 : W := mkw 0x40080001fffdfec7 0x020040000fffeff6 0x60000000ffffffff 0xe300000007ffffff

def z768 : W := mkw 0x1f825c80de25a402 0x40fc12e406f12d20 0x5fc7f800ffffc01d 0x1afe3fc007fffe00

def z769 : W := mkw 0x1fb7d514dc012000 0x30fdbea8a6e00900 0xffffff1fff01f803 0x9ffffff8fff80fc0

def z770 : W := mkw 0xa08b613922be49e8 0x05045b09c915f24f 0x0007e01800fe00fc 0x28003f00c007f007

def z771 : W := mkw 0x0ab6e8aa00000000 0x2855b74550000000 0x9a3ff8ff00000000 0x1cd1ffc7f8000000

def z772 : W := mkw 0x4008000168dacdec 0x020040000b46d66f 0x60000000e8ffc7ff 0x630000000747fe3f

def z773 : W := mkw 0x0b508ac24d009602 0xe85a8456126804b0 0x03c000e00f000700 0x401e000700780038

def z774 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0xffffffff008000f2 0x3ffffffff8040007

def z775 : W := mkw 0x1f34bcae00000000 0xf8f9a5e570000000 0x983818ff00000000 0x04c1c0c7f8000000

def z776 : W := mkw 0x5f349c8694400001 0xfaf9a4e434a20000 0x1838180700000000 0x00c1c0c038000000

def z777 : W := mkw 0x8a92e8aa00000000 0xac54974550000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z778 : W := mkw 0x9f75bffe00000000 0xfcfbadfff0000000 0x9a38ffff00000000 0x1cd1c7fff8000000

def z779 : W := mkw 0x1f349c8690012000 0xf8f9a4e434800900 0xfc381f07f001f803 0x97e1c0f83f800fc0

def z780 : W := mkw 0x00082029208a41a8 0x000041014904520d 0xe200e0f8088e07f6 0x7f100707c044703f

def z781 : W := mkw 0x1424140400000000 0x10a120a020000000 0x9c381f0700000000 0x14e1c0f838000000

def z782 : W := mkw 0x1e251d9448008400 0x10f128eca2400420 0xfe3f1fffe801c703 0x5ff1f8ffff400e38

def z783 : W := mkw 0x5fbec001feec4081 0x22fdf6000ff76204 0x7fffe000ffffc0ff 0x3bffff0007fffe07

def z784 : W := mkw 0xbff7fffe03361b60 0xfdffbffff019b0db 0x9fffffff0ffe07fc 0x7cfffffff87ff03f

def z785 : W := mkw 0x8bb7e13e00000000 0xbc5dbf09f0000000 0x03ffe01f00000000 0x081fff00f8000000

def z786 : W := mkw 0xcbdaeaebb0d168c4 0xee5ed7575d868b46 0x63c0e0e0f0f1f8fb 0xa31e070707878fc7

def z787 : W := mkw 0x9fd3fffa00000000 0x4cfe9fffd0000000 0x9fffffff00000000 0x1cfffffff8000000

def z788 : W := mkw 0x0a11a9ba00000000 0x08508d4dd0000000 0x9e3fffff00000000 0x1cf1fffff8000000

def z789 : W := mkw 0x0b50aaea00000000 0x485a855750000000 0x9bf8f8ff00000000 0x1cdfc7c7f8000000

def z790 : W := mkw 0x00082029688ac5a8 0x000041014b44562d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z791 : W := mkw 0x5fbed401feed6081 0x22fdf6a00ff76b04 0xffffff1ffffff8ff 0xbffffff8ffffffc7

def z792 : W := mkw 0x5425151490512844 0x12a128a8a4828942 0xfc3f1f1f10f038fa 0xbfe1f8f8f88781c7

def z793 : W := mkw 0x9ff7fffedd01b602 0xfcffbffff6e80db0 0xbfffffffe001ff03 0xddffffffff000ff8

def z794 : W := mkw 0x40481ec1b1d1fec6 0x420240f60d8e8ff6 0xe0001fe0f0f1fffb 0xe70000ff07878fff

def z795 : W := mkw 0x40080001feecc489 0x020040000ff76624 0x40000000ffffc01d 0x0200000007fffe00

def z796 : W := mkw 0x9ff7fffe90000000 0xfcffbffff4800000 0xdffffffff0000000 0x1effffffff800000

def z797 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0x1bfff8ff00000000 0x08dfffc7f8000000

def z798 : W := mkw 0xf4e7777c93773b64 0x17a73bbbe49bb9db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z799 : W := mkw 0x3f349c8603361b60 0xf9f9a4e43019b0db 0x783818071ffe3ffe 0xe3c1c0c038fff1ff

def z800 : W := mkw 0x00082029208a41a8 0x000041014904520d 0x0000e018008e00f4 0x28000700c0047007

def z801 : W := mkw 0x4b480ac1fdd1fec6 0x425a40560fee8ff6 0x63c000e0fff1fffb 0xe31e000707ff8fff

def z802 : W := mkw 0x9ff7f77c00000000 0x34ffbfbbe0000000 0x9fffffff00000000 0x1cfffffff8000000

def z803 : W := mkw 0x1f251d94dc01a402 0x50f928eca6e00d20 0x9c3f1f1fe001c001 0x1ce1f8f8ff000e00

def z804 : W := mkw 0xe08b613922f649e4 0x07045b09c917b24f 0x0007e01800fe00fc 0x28003f00c007f007

def z805 : W := mkw 0x1fb6c000de240000 0x20fdb60006f12000 0x5fffe000fffe001c 0x1affff0007fff000

def z806 : W := mkw 0x8af7ebfe00000000 0xbc57bf5ff0000000 0x9fffffff00000000 0x1cfffffff8000000

def z807 : W := mkw 0x9ff7fffe00100840 0xfcffbffff0008042 0x9fffffff00f000f8 0x3cfffffff8078007

def z808 : W := mkw 0x9ff7fffe4f2c9603 0xfcffbffff27964b0 0x9fffffff0f0e0704 0x5cfffffff8787038

def z809 : W := mkw 0x0a00088048008400 0x0050004402400420 0xfa3818ffe801c703 0x5fd1c0c7ff400e38

def z810 : W := mkw 0xa0413fff0112dfe8 0xdd0209fff80896ff 0xa0001fff0001ffe3 0xe50000fff8000fff

def z811 : W := mkw 0x00080001208ac5a8 0x000040000904562d 0x20000000008fc7f7 0x6100000000047e3f

def z812 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0xfa00f8e0e88fc7f7 0x77d007c707447e3f

def z813 : W := mkw 0x9ff7fffe95013202 0xfcffbffff4a80990 0xfffffffff701f803 0x9fffffffffb80fc0

def z814 : W := mkw 0xaacb6bf96bbedfe8 0x05565b5fcb5df6ff 0xffc7fff8ffffffff 0xfffe3fffc7ffffff

def z815 : W := mkw 0x74481641b3f77be4 0x03a240b20d9fbbdf 0xffc01fe0ffffffff 0xf7fe00ff07ffffff

def z816 : W := mkw 0x54ae4000feec0001 0x02a5720007f76000 0x5fffe000fffe001c 0x1affff0007fff000

def z817 : W := mkw 0x14a7551402240000 0x10a53aa8a0112000 0xdfffff1f1ffe001c 0x1efffff8f8fff000

def z818 : W := mkw 0xabd2eaea4b2e9728 0xed5e9757525974b9 0x03c0e0e00f0e0704 0x401e070700787038

def z819 : W := mkw 0x402d0115b0d168c4 0x12016808ad868b46 0x60070000f0f1f8fb 0xa300380007878fc7

def z820 : W := mkw 0xbff7fffe97373b62 0xfdffbffff4b9b9db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z821 : W := mkw 0x0b93d5154e3d68c5 0x305c9ea8aa71eb46 0xa3c0ff1f0f0ff8e7 0xa51e07f8f8787fc7

def z822 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0xffffffff08000702 0x5ffffffff8400038

def z823 : W := mkw 0x81f7e37e00000000 0xfc0fbf1bf0000000 0x01ffe01f00000000 0x080fff00f8000000

def z824 : W := mkw 0x1e34bcae00000000 0x18f1a5e570000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z825 : W := mkw 0xa041237b01125be8 0x0d02091bd80892df 0xa00007ff00003fe2 0xe500003ff80001ff

def z826 : W := mkw 0x0a10a8aa00020120 0x0850854550001009 0xba38f8ff000007e2 0x7dd1c7c7f800003f

def z827 : W := mkw 0x542c1405b0c16084 0x12a160a02d860b04 0x00000000e001c001 0x0000000007000e00

def z828 : W := mkw 0xa0412bfa01121b60 0x0d02095fd00890db 0xa0001fff00003fe2 0xe50000fff80001ff

def z829 : W := mkw 0x40080001b1d17ac4 0x020040000d8e8bd6 0x60000000fff1fffb 0xe300000007ff8fff

def z830 : W := mkw 0x1f641ec4dd01b602 0xf0fb20f626e80db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z831 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0xffffe018fffe00fe 0x3fffff00c7fff007

def z832 : W := mkw 0x1e10bcaa00000000 0x08f085e550000000 0x9e38ffff00000000 0x1cf1c7fff8000000

def z833 : W := mkw 0x9ff7ebfe00000000 0xfcffbf5ff0000000 0x1fffe0ff00000000 0x18ffff07f8000000

def z834 : W := mkw 0x5f8a4000feec0001 0x02fc520007f76000 0x5fc7e000fffe001c 0x1afe3f0007fff000

def z835 : W := mkw 0x1424140400000000 0x10a120a020000000 0x1c3f180700000000 0x18e1f8c038000000

def z836 : W := mkw 0x1f401ec091013200 0x40fa00f604880990 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z837 : W := mkw 0x9ff7fffedc01a402 0xfcffbffff6e00d20 0xffffffffe801c703 0x5fffffffff400e38

def z838 : W := mkw 0x0a10a8aa480a8528 0x0850854552405429 0x0238e0ff080e0704 0x4811c707f8407038

def z839 : W := mkw 0x4008000122fc48c5 0x020040000917e246 0x0000000000fe00fc 0x200000000007f007

def z840 : W := mkw 0x1fb6dc8600000000 0xf8fdb6e430000000 0x1bf8f80700000000 0x00dfc7c038000000

def z841 : W := mkw 0x0b92e8aa4e2c0001 0x285c974552716000 0x9bf8f8ff0f0e0004 0x1cdfc7c7f8787000

def z842 : W := mkw 0x40080001feec4081 0x020040000ff76204 0x60000000ffffc0ff 0x2300000007fffe07

def z843 : W := mkw 0x1f34bcaedc01a402 0xf8f9a5e576e00d20 0xfa38f8ffe801c703 0x5fd1c7c7ff400e38

def z844 : W := mkw 0x5fbed404feec0001 0x32fdf6a027f76000 0x5ffff807fffe001c 0x1affffc03ffff000

def z845 : W := mkw 0x1fb6c0004e2c0001 0x20fdb60002716000 0x5fffe0001ffe001c 0x1affff0000fff000

def z846 : W := mkw 0x00080001208241a0 0x000040000904120d 0x60000000e88fc7f7 0x6300000007447e3f

def z847 : W := mkw 0x8025213e00000000 0x9c012909f0000000 0x003f001f00000000 0x0801f800f8000000

def z848 : W := mkw 0x9ff7fffede240000 0xfcffbffff6f12000 0xdffffffffffe001c 0x1efffffffffff000

def z849 : W := mkw 0x0040024001001200 0x0002001200080090 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z850 : W := mkw 0x1f509ec2dd01b602 0x48fa84f616e80db0 0xfff81fe7ff01ff03 0xd7ffc0ff3ff80ff8

def z851 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0xfffff800ffffc01f 0x1fffffc007fffe00

def z852 : W := mkw 0xfff7fffe93773b64 0xffffbffff49bb9db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z853 : W := mkw 0x5fbec0006eec0001 0x22fdf60003776000 0x1fffe0000ffe001c 0x18ffff00007ff000

def z854 : W := mkw 0xa041237801121b60 0x0502091bc00890db 0xe00007f800803ff2 0xff00003fc00401ff

def z855 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0xfff81fffff01ff03 0xdfffc0fffff80ff8

def z856 : W := mkw 0x14b7d51400000000 0x30a5bea8a0000000 0x9c3fff1f00000000 0x1ce1fff8f8000000

def z857 : W := mkw 0xfff7fffe97741a41 0xffffbffff4bba0d2 0x9fffffff17703808 0x9cfffffff8bb81c0

def z858 : W := mkw 0x40bec000feec0001 0x2205f60007f76000 0x47ffe000fffe001c 0x1a3fff0007fff000

def z859 : W := mkw 0x5f080001fcd168c4 0x02f840000fe68b46 0x7fc00000fff1f8fb 0xb3fe000007ff8fc7

def z860 : W := mkw 0x80b7e13e00100840 0xbc05bf09f0008042 0xe43fe71f10f038fa 0xbf21ff38f88781c7

def z861 : W := mkw 0x55a668ab9666c5a9 0x2aad33455cb3362d 0xa5c718ff1771c7eb 0x652e38c7f8bb8e3f

def z862 : W := mkw 0x0a92c0004a2c0000 0x0054960002516000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z863 : W := mkw 0x0a10888200000000 0x0850844410000000 0x9a3818e700000000 0x14d1c0c738000000

def z864 : W := mkw 0x5fbec001feecc489 0x22fdf6000ff76624 0x5fffe000ffffc01d 0x1affff0007fffe00

def z865 : W := mkw 0x9ff7fffe4c008402 0xfcffbffff2600420 0x9fffffff00000000 0x1cfffffff8000000

def z866 : W := mkw 0x80b7e13e022c0001 0xbc05bf09f0116000 0x003fe01f000e0004 0x0801ff00f8007000

def z867 : W := mkw 0x0082400002240000 0x0004120000112000 0xe7c7e7001ffe381e 0x9f3e3f3800fff1c0

def z868 : W := mkw 0x9465377c00000000 0x14a329bbe0000000 0x9c3f1fff00000000 0x1ce1f8fff8000000

def z869 : W := mkw 0x80b7e13e00000000 0xbc05bf09f0000000 0x823fe0ff00000000 0x1c11ff07f8000000

def z870 : W := mkw 0x9f653ffedd01b602 0xdcfb29fff6e80db0 0xffff1fffff01ff03 0xdffff8fffff80ff8

def z871 : W := mkw 0x0a10888200000000 0x0850844410000000 0x9838181f00000000 0x1cc1c0c0f8000000

def z872 : W := mkw 0x94b7f53e00000000 0xbca5bfa9f0000000 0x043fe71f00000000 0x0821ff38f8000000

def z873 : W := mkw 0x5f481ec1ffeff7ab 0x42fa40f60fff7fbd 0xffc01fe0ffffffff 0xf7fe00ff07ffffff

def z874 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0xdffff81ffffe001c 0x1effffc0fffff000

def z875 : W := mkw 0x00401ec60101b602 0xd80200f630080db0 0xa0001fe70001ff03 0xc50000ff38000ff8

def z876 : W := mkw 0x0a9ac8836aacc488 0x0854d6441b556624 0x5ffff807ffffc01d 0x1affffc03ffffe00

def z877 : W := mkw 0x5fbec880feec0001 0x22fdf64407f76000 0xdffff8e0fffe001c 0x1effffc707fff000

def z878 : W := mkw 0x40090111b0d168c4 0x020048088d868b46 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z879 : W := mkw 0x1f349c8600000000 0xf8f9a4e430000000 0x9838181f00000000 0x1cc1c0c0f8000000

def z880 : W := mkw 0x9ff7fffedf2db603 0xfcffbffff6f96db0 0xffffffffff0fff07 0xdffffffffff87ff8

def z881 : W := mkw 0xe0ca6269b3f77be4 0x070653134d9fbbdf 0x63c0e0e0ffffffff 0xe31e070707ffffff

def z882 : W := mkw 0x5fbedc83feede48b 0x6afdf6e41ff76f24 0x5ffff807ffffc01d 0x1affffc03ffffe00

def z883 : W := mkw 0x9ff7fffe01009602 0xfcffbffff00804b0 0x9fffffff00000700 0x5cfffffff8000038

def z884 : W := mkw 0x1fb6dc8602240000 0xf8fdb6e430112000 0x5ffff8071ffe001c 0x1affffc038fff000

def z885 : W := mkw 0x1f400ac0dd009600 0x00fa005606e804b0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z886 : W := mkw 0x9f759fd600000000 0xfcfbacfeb0000000 0x18381f0700000000 0x00c1c0f838000000

def z887 : W := mkw 0xbff7fffe03261320 0xfdffbffff0193099 0xffffffff0f8e07f6 0x7ffffffff87c703f

def z888 : W := mkw 0x0040024049009600 0x00020012024804b0 0xe7c007e0ff01ff03 0xd73e003f07f80ff8

def z889 : W := mkw 0x552d1515b4d168c5 0x32a968a8ada68b46 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z890 : W := mkw 0x80653ffe00000000 0xdc0329fff0000000 0x803f1fff00000000 0x0c01f8fff8000000

def z891 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0x1fffe000ff7e000c 0x00ffff0007fbf000

def z892 : W := mkw 0x9ff7fffe4c000000 0xfcffbffff2600000 0x9fffffff0f000000 0x1cfffffff8780000

def z893 : W := mkw 0x5fbec006feec0001 0xbafdf60037f76000 0x5fffe007fffe001c 0x1affff003ffff000

def z894 : W := mkw 0x1424140490012000 0x10a120a024800900 0xfc381f07f001f803 0x97e1c0f83f800fc0

def z895 : W := mkw 0x552d1515b0d168c4 0xf2a968a8ad868b46 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z896 : W := mkw 0xbff7fffe00120960 0xfdffbffff000904b 0x9fffffff000000e0 0x3cfffffff8000007

def z897 : W := mkw 0x40080001b0d168c4 0x020040000d868b46 0xf8001800f0f1f8fb 0xb7c000c007878fc7

def z898 : W := mkw 0x8ad2eaea00000000 0x0c56975750000000 0x9bf8f8ff00000000 0x1cdfc7c7f8000000

def z899 : W := mkw 0xbff7fffe4f369f62 0xfdffbffff279b4fb 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z900 : W := mkw 0xb4a7753c02360960 0x15a53ba9e011b04b 0x9c3fff1f00fe00fc 0x3ce1fff8f807f007

def z901 : W := mkw 0x5fbec001feec4081 0x22fdf6000ff76204 0x5fffe01ffffe00fc 0x3affff00fffff007

def z902 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0x67c007e0ff01ff03 0xc33e003f07f80ff8

def z903 : W := mkw 0x2008000123b65be0 0x01004000091db2df 0x60000000ffffffff 0xe300000007ffffff

def z904 : W := mkw 0x400800016aeec5a9 0x020040000b57762d 0x60000000e8ffc7ff 0x630000000747fe3f

def z905 : W := mkw 0x9ff7fffe00020120 0xfcffbffff0001009 0x9fffffff008e00f4 0x3cfffffff8047007

def z906 : W := mkw 0x5fbedc80feeda401 0x22fdf6e407f76d20 0xffffffe0ffffff1f 0xdfffffff07fffff8

def z907 : W := mkw 0x9ff7fffe480a8528 0xfcffbffff2405429 0xffffffffe80fc707 0x5fffffffff407e38

def z908 : W := mkw 0xdff7fffe90412004 0xfeffbffff4820900 0x9fffffff00000000 0x1cfffffff8000000

def z909 : W := mkw 0x00824000de240000 0x0004120006f12000 0x47c7e000fffe001c 0x1a3e3f0007fff000

def z910 : W := mkw 0xbfd3fffa03361b60 0x4dfe9fffd019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z911 : W := mkw 0x60080001fffedfe9 0x030040000ffff6ff 0x60000000ffffffff 0xe300000007ffffff

def z912 : W := mkw 0xdff7fffe97653203 0xfeffbffff4bb2990 0x9fffffff17703808 0x9cfffffff8bb81c0

def z913 : W := mkw 0xc0493ffefeec0001 0xde0249fff7f76000 0xc0001ffffffe001c 0x060000fffffff000

def z914 : W := mkw 0x5425151490512844 0x12a128a8a4828942 0xfc3f1f1ff071f80b 0x9fe1f8f8ff838fc0

def z915 : W := mkw 0xc0b7e13e00500844 0xbe05bf09f0028042 0x003fe01f00700008 0x0801ff00f8038000

def z916 : W := mkw 0x1f349c8690012000 0xf8f9a4e434800900 0x18381807e001c001 0x00c1c0c03f000e00

def z917 : W := mkw 0x5f081c81fcc1e486 0x42f840e40fe60f24 0x18001800e001c001 0x00c000c007000e00

def z918 : W := mkw 0xbfd3fffadf37bf62 0x4dfe9fffd6f9bdfb 0xffffffffffffffff 0xffffffffffffffff

def z919 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0xffffffff10003802 0x9ffffffff88001c0

def z920 : W := mkw 0x0a10a8aa000a0128 0x0850854550005009 0x9a38f8ff000e0004 0x1cd1c7c7f8007000

def z921 : W := mkw 0x0a080001688ac5a8 0x005040000b44562d 0x7a000000e88fc7f7 0x73d0000007447e3f

def z922 : W := mkw 0x80b6e02e00000000 0xbc05b70170000000 0x0038e00700000000 0x0001c70038000000

def z923 : W := mkw 0xbff7f77c03361b60 0x35ffbfbbe019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z924 : W := mkw 0xa0413ffb0113ffea 0x4d0209ffd8089fff 0xa0001fff0001ffe3 0xe50000fff8000fff

def z925 : W := mkw 0x5fbec882feec0001 0x2afdf64417f76000 0x5ffff807fffe001c 0x1affffc03ffff000

def z926 : W := mkw 0x00b6c00600000000 0xb805b60030000000 0x003fe00700000000 0x0801ff0038000000

def z927 : W := mkw 0x5fb6c000de6c0001 0x22fdb60006f36000 0x1fffe0001f7e000c 0x18ffff0000fbf000

def z928 : W := mkw 0x9ff7fffedd01b602 0xfcffbffff6e80db0 0x9fffffffef01c701 0x5cffffffff780e38

def z929 : W := mkw 0x5fbec001feec4081 0x22fdf6000ff76204 0x5ffff807ffffc01d 0x1affffc03ffffe00

def z930 : W := mkw 0x0a11a9ba00100840 0x08508d4dd0008042 0xfe3fffff10f038fa 0xbff1fffff88781c7

def z931 : W := mkw 0x0a92e8aa02240000 0x0854974550112000 0xdffff8ff1ffe001c 0x1effffc7f8fff000

def z932 : W := mkw 0x40080001b0d168c4 0x020040000d868b46 0x20000000e001f8e3 0xa100000007000fc7

def z933 : W := mkw 0x0a92c00002240000 0x0054960000112000 0x5fffe0001ffe001c 0x1affff0000fff000

def z934 : W := mkw 0xe0cb6379ffff7be5 0x07065b1bcffffbdf 0xe7c7e7f8ffffffff 0xff3e3f3fc7ffffff

def z935 : W := mkw 0x40080001b2fd68c5 0x020040000d97eb46 0x60000000f0fff8ff 0xa30000000787ffc7

def z936 : W := mkw 0x9ff6feeedd01b602 0xfcffb7f776e80db0 0xfff8ffe7ff01ff03 0xd7ffc7ff3ff80ff8

def z937 : W := mkw 0x8093e13a00000000 0x0c049f09d0000000 0x003fe01f00000000 0x0801ff00f8000000

def z938 : W := mkw 0xaa59abfb699adfe8 0x0d52cd5fdb4cd6ff 0xb8381fffe001ffe3 0xe5c1c0ffff000fff

def z939 : W := mkw 0x9ff7fffe02260120 0xfcffbffff0113009 0xffffffff1ffe07fe 0x7ffffffff8fff03f

def z940 : W := mkw 0x1434940600000000 0xb8a1a4a030000000 0x1838180700000000 0x00c1c0c038000000

def z941 : W := mkw 0x94a7551400000000 0xb4a53aa8a0000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z942 : W := mkw 0xa041377801133b62 0x450209bbc00899db 0xa00007f800003fe2 0xe500003fc00001ff

def z943 : W := mkw 0x1e10bcaa90012000 0x08f085e554800900 0xfe38fffff001f803 0x9ff1c7ffff800fc0

def z944 : W := mkw 0x1f348000dc000000 0x20f9a40006e00000 0x5ff80000ff000000 0x12ffc00007f80000

def z945 : W := mkw 0x1f109c8200000000 0x48f884e410000000 0x1838180700000000 0x00c1c0c038000000

def z946 : W := mkw 0x000800016eaec5a9 0x000040000b75762d 0x60000000ef8fc7f7 0x63000000077c7e3f

def z947 : W := mkw 0xa049237921925be0 0x0502491bc90c92df 0xf8381fffe081fff3 0xffc1c0ffff040fff

def z948 : W := mkw 0x9ff7fffe00100840 0xfcffbffff0008042 0x9fffffff10703808 0x9cfffffff88381c0

def z949 : W := mkw 0x54a6400092640000 0x02a5320004932000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z950 : W := mkw 0x4b6d0bd56dd0dec6 0x525b685eab6e86f6 0x03ff00ff0ff007f8 0x681ff807f87f803f

def z951 : W := mkw 0x9ff7fffe9101b602 0xfcffbffff4880db0 0xfffffffff001ff03 0xdfffffffff800ff8

def z952 : W := mkw 0x40090111b0d168c4 0x020048088d868b46 0x64070700f0f1f8fb 0xa320383807878fc7

def z953 : W := mkw 0x9ff7fffe00020120 0xfcffbffff0001009 0x9fffffff080e0704 0x5cfffffff8407038

def z954 : W := mkw 0x0a50beea00000000 0x485285f750000000 0x9a38ffff00000000 0x1cd1c7fff8000000

def z955 : W := mkw 0x1f749ec601001200 0xf8fba4f630080090 0xfff81fe71f003f02 0xd7ffc0ff38f801f8

def z956 : W := mkw 0x8bf7ebfe00000000 0xfc5fbf5ff0000000 0x9bfff8ff00000000 0x1cdfffc7f8000000

def z957 : W := mkw 0xa0f7e37e03261320 0xbd07bf1bf0193099 0x03ffe0ff0f0e0704 0x481fff07f8787038

def z958 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0xb83f1f1fe0f1f8fb 0xadc1f8f8ff078fc7

def z959 : W := mkw 0x1f50beeadd03b722 0x48fa85f756e81db9 0xfff8ffffff8ffff7 0xffffc7fffffc7fff

def z960 : W := mkw 0x80e7637c00000000 0x14073b1be0000000 0x87ffe7ff00000000 0x1c3fff3ff8000000

def z961 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0x1dffff1f00000000 0x08effff8f8000000

def z962 : W := mkw 0x1fb6e8aa02260120 0x28fdb74550113009 0xfffff8ff1ffe07fe 0x7fffffc7f8fff03f

def z963 : W := mkw 0x9ff7fffedc012000 0xfcffbffff6e00900 0xffffffffff01f803 0x9ffffffffff80fc0

def z964 : W := mkw 0x9ff7fffe02340840 0xfcffbffff011a042 0xffffffff1ffe38fe 0xbffffffff8fff1c7

def z965 : W := mkw 0x8035a13e00000000 0xbc01ad09f0000000 0x0038001f00000000 0x0001c000f8000000

def z966 : W := mkw 0x40080001fcd1ecc6 0x020040000fe68f66 0x60000000f0f1f8fb 0xa300000007878fc7

def z967 : W := mkw 0x9ff7fffe00020120 0xfcffbffff0001009 0xbfffffff000007e2 0x7dfffffff800003f

def z968 : W := mkw 0x1f349c8600000000 0xf8f9a4e430000000 0x9a3818e700000000 0x14d1c0c738000000

def z969 : W := mkw 0x1f749ec600000000 0xf8fba4f630000000 0x1df81f0700000000 0x00efc0f838000000

def z970 : W := mkw 0x80b7c11600000000 0xbc05be08b0000000 0x003f000700000000 0x0001f80038000000

def z971 : W := mkw 0x5fbed400feed2003 0x62fdf6a007f76900 0x5fffe000fffe001c 0x1affff0007fff000

def z972 : W := mkw 0x1f349c86dc000000 0xf8f9a4e436e00000 0x18381807e0000000 0x00c1c0c03f000000

def z973 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0xfff8f8ffff8fc7f7 0x7fffc7c7fffc7e3f

def z974 : W := mkw 0x1f651fd4dd11be42 0x50fb28fea6e88df2 0xffff1ffffff1fffb 0xfffff8ffffff8fff

def z975 : W := mkw 0xdff7fffede640001 0xfeffbffff6f32000 0xdfffffffff700008 0x1efffffffffb8000

def z976 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0xffff1f1ffff1f8fb 0xbffff8f8ffff8fc7

def z977 : W := mkw 0x0a10a8aa00000000 0x0850854550000000 0xda38f8ff088e0014 0x1ed1c7c7f8447000

def z978 : W := mkw 0x9ff7fffe4d009602 0xfcffbffff26804b0 0xffffffffef01c703 0x5fffffffff780e38

def z979 : W := mkw 0x80f7fffe0101b602 0xfc07bffff0080db0 0xa03fffff0001ff03 0xcd01fffff8000ff8

def z980 : W := mkw 0x9ff7fffe91013200 0xfcffbffff4880990 0xffffffffff01ff03 0xdffffffffff80ff8

def z981 : W := mkw 0x9f75bffedd01b602 0xfcfbadfff6e80db0 0xfff81fffff01ff03 0xd7ffc0fffff80ff8

def z982 : W := mkw 0x008a400022a40000 0x0004520001152000 0x5fffe000fffe001c 0x1affff0007fff000

def z983 : W := mkw 0x9ff7fffe06240001 0xfcffbffff0312000 0x9fffffff07000000 0x1cfffffff8380000

def z984 : W := mkw 0x0010a8aa00000000 0x0800854550000000 0x8038f8ff00000000 0x0c01c7c7f8000000

def z985 : W := mkw 0x000800016880c480 0x000040000b440624 0x60000000e881c7f3 0x6300000007440e3f

def z986 : W := mkw 0x0025011400100840 0x10012808a0008042 0x003f001f00f000f8 0x2801f800f8078007

def z987 : W := mkw 0x1425151490012000 0x10a128a8a4800900 0x9c3f1f1f10003800 0x9ce1f8f8f88001c0

def z988 : W := mkw 0x9ff7dfd6dd01b602 0xfcffbefeb6e80db0 0xffff1fe7ff01ff03 0xd7fff8ff3ff80ff8

def z989 : W := mkw 0x5fbec000b2e40000 0x22fdf60005972000 0x5fffe000fffe001c 0x1affff0007fff000

def z990 : W := mkw 0x1f349c8648008400 0xf8f9a4e432400420 0xfa3818e7e801c703 0x57d1c0c73f400e38

def z991 : W := mkw 0x55ae4001feeec5a9 0x22ad72000ff7762d 0x65c70000ffffc7ff 0x632e380007fffe3f

def z992 : W := mkw 0xe0bfe13b22fe49e9 0x2f05ff09d917f24f 0x003fe01f00fe00fc 0x2801ff00f807f007

def z993 : W := mkw 0xd4b7f53e90512844 0xbea5bfa9f4828942 0x043fe71f10703808 0x8821ff38f88381c0

def z994 : W := mkw 0x1f10a8aadc000000 0x08f8854556e00000 0xdff8f8ffff000000 0x1effc7c7fff80000

def z995 : W := mkw 0xa041377c01121b60 0x150209bbe00890db 0xa0001fff00003fe2 0xe50000fff80001ff

def z996 : W := mkw 0x1f349c8600000000 0xf8f9a4e430000000 0x1ff8180700000000 0x10ffc0c038000000

def z997 : W := mkw 0x80b7f53e00000000 0xbc05bfa9f0000000 0x803fff1f00000000 0x0c01fff8f8000000

def z998 : W := mkw 0x54081401b0d168c4 0x02a040a00d868b46 0x78001800f0f1f8fb 0xa3c000c007878fc7

def z999 : W := mkw 0x9eb7fdbe00000000 0xbcf5bfedf0000000 0x9e3fffff00000000 0x1cf1fffff8000000

def z1000 : W := mkw 0x0b400ac0dd01b602 0x405a005606e80db0 0xe7c007e0ff01ff03 0xd73e003f07f80ff8

def z1001 : W := mkw 0x1425151400100840 0x10a128a8a0008042 0xbc3f1f1f000038e2 0xbde1f8f8f80001c7

def z1002 : W := mkw 0x40091515b0d168c4 0x120048a8ad868b46 0x60000700f0f1f8fb 0xa300003807878fc7

def z1003 : W := mkw 0x8075bffe00000000 0xfc03adfff0000000 0x80381fff00000000 0x0401c0fff8000000

def z1004 : W := mkw 0x8bd2eaea00000000 0xec5e975750000000 0x1bf8f8e700000000 0x00dfc7c738000000

def z1005 : W := mkw 0x5fbec000feec8401 0x22fdf60007f76420 0x7fffe000ffffc71f 0x5bffff0007fffe38

def z1006 : W := mkw 0x40bfe13f22fe49ed 0x3a05ff09f917f24f 0x003fe01f00fe00fc 0x2801ff00f807f007

def z1007 : W := mkw 0x9ff7fffedd01b602 0xfcffbffff6e80db0 0x9ffffffff701f801 0x9cffffffffb80fc0

def z1008 : W := mkw 0x95b7f53e00000000 0xfcadbfa9f0000000 0x003fe01f00000000 0x0801ff00f8000000

def z1009 : W := mkw 0x5fbec880feec8401 0x22fdf64407f76420 0x5fffe0e0fffe071c 0x5affff0707fff038

def z1010 : W := mkw 0xe0cb6379fffedfe9 0x07065b1bcffff6ff 0xe7c7e7f8ffffffff 0xff3e3f3fc7ffffff

def z1011 : W := mkw 0x1425011400000000 0x10a12808a0000000 0x1c3f001f00000000 0x18e1f800f8000000

def z1012 : W := mkw 0xbff7fffedf27b722 0xfdffbffff6f93db9 0xffffffffff0fff07 0xdffffffffff87ff8

def z1013 : W := mkw 0xa0f7fffe03361b60 0xfd07bffff019b0db 0xe7ffffff1ffe3ffe 0xff3ffffff8fff1ff

def z1014 : W := mkw 0xabd2eaea03261320 0xed5e975750193099 0xfbf8f8ff0f8e07f6 0x7fdfc7c7f87c703f

def z1015 : W := mkw 0x1fb6e8aadc008400 0x28fdb74556e00420 0xfffff8ffff01c703 0x5fffffc7fff80e38

def z1016 : W := mkw 0x1f349c8600000000 0xf8f9a4e430000000 0x1c3f180700000000 0x18e1f8c038000000

def z1017 : W := mkw 0x80b7e13e00000000 0xbc05bf09f0000000 0x843fe71f00000000 0x1c21ff38f8000000

def z1018 : W := mkw 0x9ff7fffe48008400 0xfcffbffff2400420 0x9fffffff08000700 0x5cfffffff8400038

def z1019 : W := mkw 0x55af5515fefd68c5 0x32ad7aa8aff7eb46 0x65c70700fffff8ff 0xa32e383807ffffc7

def z1020 : W := mkw 0x1f34bcae00000000 0xf8f9a5e570000000 0x1838f81f00000000 0x08c1c7c0f8000000

def z1021 : W := mkw 0x0082400002240000 0x0004120000112000 0xe7c7e0181ffe00fe 0x3f3e3f00c0fff007

def z1022 : W := mkw 0x00082029688ac5a8 0x000041014b44562d 0x6200e0e0e88fc7f7 0x6310070707447e3f

def z1023 : W := mkw 0x8a51abfa00000000 0x0c528d5fd0000000 0x9a38ffff00000000 0x1cd1c7fff8000000

def z1024 : W := mkw 0x40080001fefc48c5 0x020040000ff7e246 0x40000000fffe00fc 0x2200000007fff007

def z1025 : W := mkw 0x0a10bcae00000000 0xd85085e570000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z1026 : W := mkw 0x94f7fffe00000000 0xfca7bffff0000000 0x9c3fffff00000000 0x1ce1fffff8000000

def z1027 : W := mkw 0x00082029688ac5a8 0x000041014b44562d 0x6000e018e88fc7f7 0x6b000700c7447e3f

def z1028 : W := mkw 0x5e35bdbed85bad6c 0x1af1adedf6c2dd6b 0x0607e7e0187e3f0c 0xc0303f3f00c3f1f8

def z1029 : W := mkw 0x14401ec09101b602 0x40a200f604880db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1030 : W := mkw 0x8bd3fffe00000000 0xfc5e9ffff0000000 0x9bf8ffff00000000 0x1cdfc7fff8000000

def z1031 : W := mkw 0x1425151400000000 0x10a128a8a0000000 0x1c3f1f0700000000 0x00e1f8f838000000

def z1032 : W := mkw 0x40080001b0d168c4 0x020040000d868b46 0x0000000010f038f8 0xa0000000008781c7

def z1033 : W := mkw 0x8a51bffe4901b602 0xdc528dfff2480db0 0xfa38ffffe801ff03 0xdfd1c7ffff400ff8

def z1034 : W := mkw 0xbff7fffe4b2e9728 0xfdffbffff25974b9 0x9fffffff0f0e0704 0x5cfffffff8787038

def z1035 : W := mkw 0x14651fd400000000 0x50a328fea0000000 0x9c3f1fff00000000 0x1ce1f8fff8000000

def z1036 : W := mkw 0x9ff7fffe4d01b602 0xfcffbffff2680db0 0xbfffffff0f01ff03 0xddfffffff8780ff8

def z1037 : W := mkw 0x4b9ac000feec0001 0x225cd60007f76000 0x47c7e000fffe001c 0x1a3e3f0007fff000

def z1038 : W := mkw 0x5fb6dc8696640001 0xfafdb6e434b32000 0x1dff180717700008 0x00eff8c038bb8000

def z1039 : W := mkw 0xbf413ff8dd13bf62 0x45fa09ffc6e89dfb 0xb8001ff8e001ffe3 0xe5c000ffc7000fff

def z1040 : W := mkw 0x5fbed404feec0001 0xf2fdf6a027f76000 0x5fffe000fffe001c 0x1affff0007fff000

def z1041 : W := mkw 0x0a10a8aa48088408 0x0850854552404420 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z1042 : W := mkw 0xa041237901125be0 0x0502091bc80892df 0xa0001fff0001ffe3 0xe50000fff8000fff

def z1043 : W := mkw 0x00413fff0113ffee 0x580209fff8089fff 0xa0001fff0001ffe3 0xe50000fff8000fff

def z1044 : W := mkw 0x1f349c8694012002 0xf8f9a4e434a00900 0x1838180700000000 0x00c1c0c038000000

def z1045 : W := mkw 0x1e349c8600000000 0x18f1a4e430000000 0x1838180700000000 0x00c1c0c038000000

def z1046 : W := mkw 0x94e7575400000000 0x14a73abaa0000000 0x9dff1f1f00000000 0x1ceff8f8f8000000

def z1047 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0xba38f8ffe80fc7e7 0x65d1c7c7ff407e3f

def z1048 : W := mkw 0x5fb6c00096640001 0x22fdb60004b32000 0x5fffe0001ffe001c 0x1affff0000fff000

def z1049 : W := mkw 0x552d1515b4d168c6 0x52a968a8ada68b46 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z1050 : W := mkw 0x0034a02e00000000 0xb801a50170000000 0x0038e01f00000000 0x0801c700f8000000

def z1051 : W := mkw 0x0008000120804080 0x0000400009040204 0xf8001800e081c0f3 0x37c000c007040e07

def z1052 : W := mkw 0x4b9ae8abfeeec5a9 0x2a5cd7455ff7762d 0x63c0e0e0ffffc7ff 0x631e070707fffe3f

def z1053 : W := mkw 0x5425151490512844 0x12a128a8a4828942 0x043f071f10703808 0x8821f838f88381c0

def z1054 : W := mkw 0x95e7777c00000000 0xf4af3bbbe0000000 0x9fffffff00000000 0x1cfffffff8000000

def z1055 : W := mkw 0xa041237801121b60 0x0502091bc00890db 0xe40007f810003fe2 0xf720003fc08001ff

def z1056 : W := mkw 0x54ae5405b2e56084 0x12a572a02d972b04 0x5ffff807ffffc01d 0x1affffc03ffffe00

def z1057 : W := mkw 0xbf75bffe01121b60 0xfdfbadfff00890db 0xb8381fff00003fe2 0xe5c1c0fff80001ff

def z1058 : W := mkw 0x9ff7fffe48000000 0xfcffbffff2400000 0xdfffffffe8000000 0x1effffffff400000

def z1059 : W := mkw 0xbff7fffe4f269722 0xfdffbffff27934b9 0x9fffffff0f0e0704 0x5cfffffff8787038

def z1060 : W := mkw 0x0a8248804a248400 0x0054124402512420 0xffc7f8e0ffffc71f 0x5ffe3fc707fffe38

def z1061 : W := mkw 0x408a4001b2f568c4 0x020452000d97ab46 0x67c7e000fffff8ff 0xbb3e3f0007ffffc7

def z1062 : W := mkw 0x0a18a8ab208241a0 0x0850c5455904120d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z1063 : W := mkw 0x6008000122f649e4 0x030040000917b24f 0x0000000000fe00fc 0x200000000007f007

def z1064 : W := mkw 0x9fb7fdbedc01a402 0xfcfdbfedf6e00d20 0x183ff81fe001c001 0x08c1ffc0ff000e00

def z1065 : W := mkw 0x200800016abecde8 0x010040000b55f66f 0x60000000e8ffc7ff 0x630000000747fe3f

def z1066 : W := mkw 0x5fbec882feec0001 0xeafdf64417f76000 0x5fffe000fffe001c 0x1affff0007fff000

def z1067 : W := mkw 0x1558b66bb58b73aa 0x48aac5b35dac5b9d 0x05f8e71f178e38f4 0xa82fc738f8bc71c7

def z1068 : W := mkw 0x0000000000000000 0x0000000000000000 0x0038001f00000000 0x0801c000f8000000

def z1069 : W := mkw 0x0a10a8aa48000000 0x0850854552400000 0xda38f8ffe8000000 0x1ed1c7c7ff400000

def z1070 : W := mkw 0x0018a02b208a41a8 0x0800c5015904520d 0x0000e000008e00f4 0x2000070000047007

def z1071 : W := mkw 0x542c0001b0d168c4 0x02a160000d868b46 0x64070000f0f1f8fb 0xa320380007878fc7

def z1072 : W := mkw 0xdff7fffe00500844 0xfeffbffff0028042 0x9fffffff00700008 0x1cfffffff8038000

def z1073 : W := mkw 0x00482269fd8bf7aa 0x000241134fec5fbd 0xe7c0e7f8ff8ffff7 0xff3e073fc7fc7fff

def z1074 : W := mkw 0xbff7fffe02340840 0xfdffbffff011a042 0x9fffffff00700008 0x1cfffffff8038000

def z1075 : W := mkw 0x0a10888248008400 0x0850844412400420 0xfa3818e7e801c703 0x57d1c0c73f400e38

def z1076 : W := mkw 0x9ff7fffed801a400 0xfcffbffff6c00d20 0xfffffffff801ff03 0xdfffffffffc00ff8

def z1077 : W := mkw 0x1fb6dc86dc01a402 0xf8fdb6e436e00d20 0x5ffff807ff01c001 0x1affffc03ff80e00

def z1078 : W := mkw 0x0a34a8ae00000000 0xb851a54570000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z1079 : W := mkw 0x000800016888c488 0x000040000b444624 0x40000000e88fc015 0x0200000007447e00

def z1080 : W := mkw 0x0a50aaea00000000 0x0852855750000000 0x9ff8ffff00000000 0x1cffc7fff8000000

def z1081 : W := mkw 0x1f401ec049009600 0x40fa00f6024804b0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1082 : W := mkw 0xbff7ebfa03361b60 0x2dffbf5fd019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1083 : W := mkw 0x8011a13e00000000 0x9c008d09f0000000 0x0038e01f00000000 0x0801c700f8000000

def z1084 : W := mkw 0x9ff7ebfa00000000 0x2cffbf5fd0000000 0x9fffffff00000000 0x1cfffffff8000000

def z1085 : W := mkw 0x00080001689bedec 0x000040000b44df6f 0x60000000e88ffff7 0xe300000007447fff

def z1086 : W := mkw 0x00080001fc8be5aa 0x000040000fe45f2d 0x60000000e88fc7f7 0x6300000007447e3f

def z1087 : W := mkw 0x40080001b0c16084 0x020040000d860b04 0x60000000f001f803 0x8300000007800fc0

def z1088 : W := mkw 0x9ef7fffe00000000 0x1cf7bffff0000000 0x9fffffff00000000 0x1cfffffff8000000

def z1089 : W := mkw 0xbff7fffedf361b60 0xfdffbffff6f9b0db 0xfffffffffffe3ffe 0xfffffffffffff1ff

def z1090 : W := mkw 0x5fbec00022ec0001 0x22fdf60001176000 0x5fffe0001ffe001c 0x1affff0000fff000

def z1091 : W := mkw 0x1425151400000000 0x10a128a8a0000000 0xfc3f1f1f10003802 0x9fe1f8f8f88001c0

def z1092 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0x983fffff00000000 0x0cc1fffff8000000

def z1093 : W := mkw 0x8bd3ebfa00000000 0xec5e9f5fd0000000 0x9fffffff00000000 0x1cfffffff8000000

def z1094 : W := mkw 0xabf7ebfe03361b60 0xfd5fbf5ff019b0db 0x03ffe0ff0ffe07fc 0x681fff07f87ff03f

def z1095 : W := mkw 0x1f749ec64d009602 0xf8fba4f6326804b0 0x1bf818e70f000700 0x40dfc0c738780038

def z1096 : W := mkw 0x9ff7dfd6dd01b602 0xfcffbefeb6e80db0 0x1dff1f07f701f801 0x80eff8f83fb80fc0

def z1097 : W := mkw 0x0a10888248008400 0x0850844412400420 0x18381807e001c001 0x00c1c0c03f000e00

def z1098 : W := mkw 0x8ad3fffe00000000 0xdc569ffff0000000 0x9fffffff00000000 0x1cfffffff8000000

def z1099 : W := mkw 0xa0413ffe0113bf62 0xdd0209fff0089dfb 0xa0001fff0001ffe3 0xe50000fff8000fff

def z1100 : W := mkw 0x14401640dd01b602 0x00a200b206e80db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1101 : W := mkw 0x40080001ffeff7ab 0x020040000fff7fbd 0x60000000ffffffff 0xe300000007ffffff

def z1102 : W := mkw 0x9f51bffedd01b602 0xdcfa8dfff6e80db0 0xfff8ffffff01ff03 0xdfffc7fffff80ff8

def z1103 : W := mkw 0x1fb6dc8600000000 0xf8fdb6e430000000 0x183ff80700000000 0x08c1ffc038000000

def z1104 : W := mkw 0x408a4000b2e40000 0x0204520005972000 0x47c7e000fffe001c 0x1a3e3f0007fff000

def z1105 : W := mkw 0x9ff7fffe02240000 0xfcffbffff0112000 0x9fffffff00fe001c 0x1cfffffff807f000

def z1106 : W := mkw 0xabd2eaea4f269722 0xed5e9757527934b9 0x03c0e0e00f0e0704 0x401e070700787038

def z1107 : W := mkw 0x0040024091013200 0x0002001204880990 0xe7c007e0ff01ff03 0xd73e003f07f80ff8

def z1108 : W := mkw 0x60080001b1d37be4 0x030040000d8e9bdf 0x60000000f0f1fffb 0xe300000007878fff

def z1109 : W := mkw 0x1435b53e00000000 0x18a1ada9f0000000 0x9c3fff1f00000000 0x1ce1fff8f8000000

def z1110 : W := mkw 0x1582400096240000 0x00ac120004b12000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z1111 : W := mkw 0x1f509ec200000000 0x48fa84f610000000 0x9ff81fe700000000 0x14ffc0ff38000000

def z1112 : W := mkw 0x9ff7fffe02240000 0xfcffbffff0112000 0x9fffffff0f0e0004 0x1cfffffff8787000

def z1113 : W := mkw 0x1fb7dd9600000000 0xf8fdbeecb0000000 0x9fffff1f00000000 0x1cfffff8f8000000

def z1114 : W := mkw 0xe0bfe13f22fe49ec 0x1f05ff09f917f24f 0x003fe01f00fe00fc 0x2801ff00f807f007

def z1115 : W := mkw 0x4bbec000feec0001 0x225df60007f76000 0x43ffe000fffe001c 0x0a1fff0007fff000

def z1116 : W := mkw 0x542d1515f8dbedec 0x12a168a8afc6df6f 0x64070700f8ffffff 0xe320383807c7ffff

def z1117 : W := mkw 0xa0c3637803361b60 0x05061b1bc019b0db 0x67c7e7e01ffe3ffe 0xe33e3f3f00fff1ff

def z1118 : W := mkw 0xa0f7e37e03341a40 0xbd07bf1bf019a0d2 0x05ffe71f17703808 0x882fff38f8bb81c0

def z1119 : W := mkw 0x80f7e37e01001200 0xbc07bf1bf0080090 0xe7ffe7ff1f003f02 0xdf3fff3ff8f801f8

def z1120 : W := mkw 0x5fbec000feeda403 0x22fdf60007f76d20 0x5fffe000ffffc01d 0x1affff0007fffe00

def z1121 : W := mkw 0x000800016d8ad7aa 0x000040000b6c56bd 0x60000000ef8fc7f7 0x63000000077c7e3f

def z1122 : W := mkw 0x80d3e37a00000000 0x0c069f1bd0000000 0x87ffe7ff00000000 0x1c3fff3ff8000000

def z1123 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0xdfffffff088e0014 0x1efffffff8447000

def z1124 : W := mkw 0xa0412bfa01121b60 0xcd02095fd00890db 0xa00007f800003fe2 0xe500003fc00001ff

def z1125 : W := mkw 0x8bdaeaeb688ac5a8 0xec5ed7575b44562d 0x63c0e0e0e88fc7f7 0x631e070707447e3f

def z1126 : W := mkw 0x55bec000b6ec0001 0x22adf60005b76000 0x5dffe000f7fe001c 0x1aefff0007bff000

def z1127 : W := mkw 0x4008000120d048c4 0x0200400009068246 0x6000000010f038fa 0xa3000000008781c7

def z1128 : W := mkw 0xa0413ff801121b60 0x450209ffc00890db 0xa0001ff800003fe2 0xe50000ffc00001ff

def z1129 : W := mkw 0x80f7e37e00000000 0xbc07bf1bf0000000 0x03ffe0ff00000000 0x081fff07f8000000

def z1130 : W := mkw 0x8051bffe00000000 0xdc028dfff0000000 0x8038ffff00000000 0x0c01c7fff8000000

def z1131 : W := mkw 0xa041237e01121b60 0x9d02091bf00890db 0xa00007ff00003fe2 0xe500003ff80001ff

def z1132 : W := mkw 0x1f651fd401101a40 0x50fb28fea00880d2 0xffff1fff1ff03ffa 0xfffff8fff8ff81ff

def z1133 : W := mkw 0xbff7fffe0337bf62 0xfdffbffff019bdfb 0xffffffff1fffffff 0xfffffffff8ffffff

def z1134 : W := mkw 0x40080001fccac5a9 0x020040000fe6562d 0x60000000e88fc7f7 0x6300000007447e3f

def z1135 : W := mkw 0x0a1888816888c480 0x0050c4440b444624 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z1136 : W := mkw 0x0a10a8aa480a8528 0x0850854552405429 0xfa38f8ffe80fc707 0x5fd1c7c7ff407e38

def z1137 : W := mkw 0xb465377c01121b60 0x15a329bbe00890db 0xbc3f1fff00003fe2 0xfde1f8fff80001ff

def z1138 : W := mkw 0x40080001fcd968c5 0x020040000fe6cb46 0x60000000f0f1f8fb 0xa300000007878fc7

def z1139 : W := mkw 0x00401ec0dd01b602 0x400200f606e80db0 0xe7c01fe0ff01ff03 0xd73e00ff07f80ff8

def z1140 : W := mkw 0x40080001b0db69ec 0x020040000d86db4f 0x60000000f0fff8ff 0xa30000000787ffc7

def z1141 : W := mkw 0x1f10bcaadc01a402 0x48f885e556e00d20 0x9a38f8ffe001c001 0x1cd1c7c7ff000e00

def z1142 : W := mkw 0x40080001b0d168c4 0x020040000d868b46 0x00000000f071f809 0x8000000007838fc0

def z1143 : W := mkw 0x95e7575400000000 0xf4af3abaa0000000 0x1dff1f0700000000 0x00eff8f838000000

def z1144 : W := mkw 0x40080001b0d048c4 0x020040000d868246 0x40000000f0f000f8 0x2200000007878007

def z1145 : W := mkw 0x1425151400000000 0x10a128a8a0000000 0xfc3f1f1f008000f2 0x3fe1f8f8f8040007

def z1146 : W := mkw 0xe0cb4351b3f57ac4 0x07065a1a8d9fabd6 0x65c70700f7f1f8fb 0xa32e383807bf8fc7

def z1147 : W := mkw 0x80a7613c00000000 0x14053b09e0000000 0x003fe01f00000000 0x0801ff00f8000000

def z1148 : W := mkw 0x1f759fd6dd01b602 0xf8fbacfeb6e80db0 0xffff1fffff01ff03 0xdffff8fffff80ff8

def z1149 : W := mkw 0x40a6400002640001 0x2205320000132000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z1150 : W := mkw 0xbff7fffe03361b60 0xfdffbffff019b0db 0xbfffffff00fe3ffe 0xfdfffffff807f1ff

def z1151 : W := mkw 0x4a9ac000feec0001 0x0254d60007f76000 0x5fffe000fffe001c 0x1affff0007fff000

def z1152 : W := mkw 0x40080001feffeded 0x020040000ff7ff6f 0x60000000ffffffff 0xe300000007ffffff

def z1153 : W := mkw 0x00b6c00002240000 0x2005b60000112000 0x47ffe0001ffe001c 0x1a3fff0000fff000

def z1154 : W := mkw 0x1f74beeedd01b602 0xf8fba5f776e80db0 0xfff8ffffff01ff03 0xdfffc7fffff80ff8

def z1155 : W := mkw 0x5fbec000feed2001 0x22fdf60007f76900 0x7fffe000fffff81f 0x9bffff0007ffffc0

def z1156 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0x0407070010f038f8 0xa0203838008781c7

def z1157 : W := mkw 0x1400140000000000 0x00a000a000000000 0x9c381f1f00000000 0x1ce1c0f8f8000000

def z1158 : W := mkw 0x1f749ec695013202 0xf8fba4f634a80990 0x1df81f0717003800 0x80efc0f838b801c0

def z1159 : W := mkw 0x0b18a8ab688ac5a8 0xe858c5455b44562d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z1160 : W := mkw 0x9fe77ffcdd01b602 0x54ff3bffe6e80db0 0xffffffffff01ff03 0xdffffffffff80ff8

def z1161 : W := mkw 0x0a10a8aa48008400 0x0850854552400420 0x9a38f8ffe001c001 0x1cd1c7c7ff000e00

def z1162 : W := mkw 0x00080001fd81f682 0x000040000fec0fb4 0x60000000ff81fff3 0xe300000007fc0fff

def z1163 : W := mkw 0x60080001fbffffec 0x030040000fdfffff 0x60000000ffffffff 0xe300000007ffffff

def z1164 : W := mkw 0x1f749ec0dd01b602 0x60fba4f606e80db0 0xfff81fe0ff01ff03 0xd7ffc0ff07f80ff8

def z1165 : W := mkw 0xbff7fffe01121b60 0xfdffbffff00890db 0xffffffff10f03ffa 0xfffffffff88781ff

def z1166 : W := mkw 0x1f401ec000000000 0x40fa00f600000000 0x9ff81fff00000000 0x1cffc0fff8000000

def z1167 : W := mkw 0x4008000122ee41a9 0x020040000917720d 0x0000000000fe00fc 0x200000000007f007

def z1168 : W := mkw 0xe0492379b1d37be4 0x0702491bcd8e9bdf 0xe00007f8f0f1fffb 0xe700003fc7878fff

def z1169 : W := mkw 0x9ff7fffedc01a402 0xfcffbffff6e00d20 0xdfffffffff01c001 0x1efffffffff80e00

def z1170 : W := mkw 0x1fb6c00600000000 0xb8fdb60030000000 0x1fffe00700000000 0x18ffff0038000000

def z1171 : W := mkw 0x80b7e9be00000000 0xbc05bf4df0000000 0x803ff8ff00000000 0x0c01ffc7f8000000

def z1172 : W := mkw 0x9fb6fcae00000000 0xfcfdb7e570000000 0x1838f80700000000 0x00c1c7c038000000

def z1173 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0xffffe700fffe381e 0x9fffff3807fff1c0

def z1174 : W := mkw 0x9ff7fffedc000000 0xfcffbffff6e00000 0x9fffffffe0000000 0x1cffffffff000000

def z1175 : W := mkw 0x00080001688a41a8 0x000040000b44520d 0x40000000e88e00f4 0x2200000007447007

def z1176 : W := mkw 0x1f25151400000000 0x10f928a8a0000000 0x9fff1f1f00000000 0x1cfff8f8f8000000

def z1177 : W := mkw 0xbff7fffe0113bf62 0xfdffbffff0089dfb 0xbfffffff0001ffe3 0xfdfffffff8000fff

def z1178 : W := mkw 0x14241c8600000000 0xd8a120e430000000 0x1838180700000000 0x00c1c0c038000000

def z1179 : W := mkw 0x5fbedc87feecc489 0xfafdf6e43ff76624 0x5ffff807ffffc01d 0x1affffc03ffffe00

def z1180 : W := mkw 0xbff7fffe03361b60 0xfdffbffff019b0db 0xbfffffff0f0e3fe6 0xfdfffffff87871ff

def z1181 : W := mkw 0xbff7fffe03261320 0xfdffbffff0193099 0xdfffffff1ffe071c 0x5efffffff8fff038

def z1182 : W := mkw 0x0b10888200000000 0xe858844410000000 0x1838180700000000 0x00c1c0c038000000

def z1183 : W := mkw 0x40080001b6f568c5 0x020040000db7ab46 0x60000000f7f1f8fb 0xa300000007bf8fc7

def z1184 : W := mkw 0x5fbedc86feeda403 0xfafdf6e437f76d20 0x5ffff807ffffc01d 0x1affffc03ffffe00

def z1185 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0x1fffffe700000000 0x00ffffff38000000

def z1186 : W := mkw 0x55b6c000966c0001 0x22adb60004b36000 0x05c7e000177e000c 0x002e3f0000bbf000

def z1187 : W := mkw 0xdff7fffede6c0001 0xfeffbffff6f36000 0x9fffffff1f7e000c 0x1cfffffff8fbf000

def z1188 : W := mkw 0x0b401ec0dd01b602 0x405a00f606e80db0 0xe3c01fe0ff01ff03 0xc71e00ff07f80ff8

def z1189 : W := mkw 0x0a10a8aa00020120 0x0850854550001009 0x9a38f8ff080e0704 0x5cd1c7c7f8407038

def z1190 : W := mkw 0x00080001fd89f68a 0x000040000fec4fb4 0x60000000ff01ff03 0xc300000007f80ff8

def z1191 : W := mkw 0xa0e7637c03361b60 0x15073b1be019b0db 0xe7ffe7ff1ffe3ffe 0xff3fff3ff8fff1ff

def z1192 : W := mkw 0x40081401b0d168c4 0x020040a00d868b46 0xe0001f00f0f1f8fb 0xa70000f807878fc7

def z1193 : W := mkw 0xbff7fffe01121b60 0xfdffbffff00890db 0xffffffff1f003fe2 0xfffffffff8f801ff

def z1194 : W := mkw 0xe0cb637923f65be4 0x07065b1bc91fb2df 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z1195 : W := mkw 0x1ff6dec6dd01b602 0xf8ffb6f636e80db0 0xffffffe7ff01ff03 0xdfffffff3ff80ff8

def z1196 : W := mkw 0x0b92c0004e2c0001 0x205c960002716000 0x07c7e0001f7e000c 0x003e3f0000fbf000

def z1197 : W := mkw 0xe0bfe13f22f649e4 0xbf05ff09f917b24f 0x003fe01f00fe00fc 0x2801ff00f807f007

def z1198 : W := mkw 0xa041237d01125be4 0x1502091be80892df 0xa00007ff00003fe2 0xe500003ff80001ff

def z1199 : W := mkw 0x80b7e13e000a0128 0xbc05bf09f0005009 0x003fe01f000e0004 0x0801ff00f8007000

def z1200 : W := mkw 0x9ff7fffe49009600 0xfcffbffff24804b0 0xffffffffff01ff03 0xdffffffffff80ff8

def z1201 : W := mkw 0x8a11a9be00000000 0x9c508d4df0000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z1202 : W := mkw 0x5f081401fefd68c5 0x02f840a00ff7eb46 0xffc01f00fffff8ff 0xb7fe00f807ffffc7

def z1203 : W := mkw 0x40080001f8d968c4 0x020040000fc6cb46 0x60000000f8fff8ff 0xa300000007c7ffc7

def z1204 : W := mkw 0xbff7fffedd13bf62 0xfdffbffff6e89dfb 0xffffffffff01ffe3 0xfffffffffff80fff

def z1205 : W := mkw 0xe0cb6379fff7ffe6 0x07065b1bcfffbfff 0xe7c7e7f8ffffffff 0xff3e3f3fc7ffffff

def z1206 : W := mkw 0x1f92c000de2c0001 0x20fc960006f16000 0x5fc7e000fffe001c 0x1afe3f0007fff000

def z1207 : W := mkw 0xaad3fffe03361b60 0xdd569ffff019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1208 : W := mkw 0x9ff7fffe00008400 0xfcffbffff0000420 0xbfffffff0001c703 0x5dfffffff8000e38

def z1209 : W := mkw 0x1f759fd600000000 0xf8fbacfeb0000000 0x9fff1fff00000000 0x1cfff8fff8000000

def z1210 : W := mkw 0x0182400006240001 0x200c120000312000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z1211 : W := mkw 0xdff7fffe96640001 0xfeffbffff4b32000 0xdfffffff1ffe001c 0x1efffffff8fff000

def z1212 : W := mkw 0x00b7c11400000000 0x3005be08a0000000 0x003fe01f00000000 0x0801ff00f8000000

def z1213 : W := mkw 0x9fb7fdbe00000000 0xfcfdbfedf0000000 0x1ffff81f00000000 0x18ffffc0f8000000

def z1214 : W := mkw 0x00080001688ac5a8 0x000040000b44562d 0x6200e000e88fc7f7 0x7b10070007447e3f

def z1215 : W := mkw 0x1425151400000000 0x10a128a8a0000000 0x183f181f00000000 0x08c1f8c0f8000000

def z1216 : W := mkw 0x95f7f77e00000000 0xfcafbfbbf0000000 0x9dffff1f00000000 0x1ceffff8f8000000

def z1217 : W := mkw 0x4b9ac001fefd68c5 0x225cd6000ff7eb46 0x63c0e000fffff8ff 0xa31e070007ffffc7

def z1218 : W := mkw 0xa0c3637803361b60 0x05061b1bc019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1219 : W := mkw 0x4abec0006aec0001 0x2255f60003576000 0x5fffe000fffe001c 0x1affff0007fff000

def z1220 : W := mkw 0x9ff7fffedd0bb72a 0xfcffbffff6e85db9 0xffffffffff0fff07 0xdffffffffff87ff8

def z1221 : W := mkw 0x1f481ec1fd89f68a 0x40fa40f60fec4fb4 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1222 : W := mkw 0x1425151400100840 0x10a128a8a0008042 0x9c3f1f1f10703808 0x9ce1f8f8f88381c0

def z1223 : W := mkw 0xc0cb6379b0d168c4 0x06065b1bcd868b46 0xe7c7e7f8f0f1f8fb 0xbf3e3f3fc7878fc7

def z1224 : W := mkw 0x1f74beee00000000 0xf8fba5f770000000 0x9ff8ffff00000000 0x1cffc7fff8000000

def z1225 : W := mkw 0x40080001f8cbe5ac 0x020040000fc65f2d 0x60000000e88fc7f7 0x6300000007447e3f

def z1226 : W := mkw 0x4bb6c0004e6c0001 0x225db60002736000 0x03c7e0000f7e000c 0x001e3f00007bf000

def z1227 : W := mkw 0x14253dbe00000000 0x18a129edf0000000 0x9c3f1fff00000000 0x1ce1f8fff8000000

def z1228 : W := mkw 0xfff7fffe93753a44 0xffffbffff49ba9d2 0x9fffffff17703808 0x9cfffffff8bb81c0

def z1229 : W := mkw 0x1f749ec60101b602 0xf8fba4f630080db0 0xb8381fe70001ff03 0xc5c1c0ff38000ff8

def z1230 : W := mkw 0xbef7fffe03361b60 0x1df7bffff019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1231 : W := mkw 0xa0c3637803361b60 0x05061b1bc019b0db 0x07c7e7f81ffe3ffc 0xe83e3f3fc0fff1ff

def z1232 : W := mkw 0x1e35951400000000 0x10f1aca8a0000000 0x9e3fff1f00000000 0x1cf1fff8f8000000

def z1233 : W := mkw 0x9ff6feee00000000 0xfcffb7f770000000 0x1ffff8e700000000 0x18ffffc738000000

def z1234 : W := mkw 0x8a50aaea00000000 0xcc52855750000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z1235 : W := mkw 0x5fb6c000de6c0001 0x22fdb60006f36000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z1236 : W := mkw 0x9425353e00000000 0x9ca129a9f0000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z1237 : W := mkw 0x1465175400000000 0x10a328baa0000000 0x9fff1fff00000000 0x1cfff8fff8000000

def z1238 : W := mkw 0x55ae4000feec0001 0x22ad720007f76000 0x47c7e000fffe001c 0x1a3e3f0007fff000

def z1239 : W := mkw 0x54081401b0d168c4 0x02a040a00d868b46 0x64000700f0f1f8fb 0xa320003807878fc7

def z1240 : W := mkw 0xb4653ffe01121b60 0xdda329fff00890db 0xfc3f1fff10f03ffa 0xffe1f8fff88781ff

def z1241 : W := mkw 0x5f641ec0dd41b602 0x42fb20f606ea0db0 0xffc71fe0ff71ff0b 0xd7fe38ff07fb8ff8

def z1242 : W := mkw 0x95e7575400000000 0xf4af3abaa0000000 0x05ff071f00000000 0x082ff838f8000000

def z1243 : W := mkw 0x14a6400002240000 0x00a5320000112000 0x5fffe0001ffe001c 0x1affff0000fff000

def z1244 : W := mkw 0xa041377801133b60 0x050209bbc00899db 0xa0001ff80001ffe3 0xe50000ffc0000fff

def z1245 : W := mkw 0x14251514dd01b602 0x10a128a8a6e80db0 0xfc3f1f1fff01ff03 0xdfe1f8f8fff80ff8

def z1246 : W := mkw 0x0b400ac04d009602 0x405a0056026804b0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1247 : W := mkw 0x4009011120d048c4 0x0200480889068246 0x0007001800f000f8 0x28003800c0078007

def z1248 : W := mkw 0x1f7cbeeffd8bf7aa 0xf8fbe5f77fec5fbd 0xfff8ffffff8ffff7 0xffffc7fffffc7fff

def z1249 : W := mkw 0x8092e02a00000000 0xac04970150000000 0x0038e01f00000000 0x0801c700f8000000

def z1250 : W := mkw 0xabf7ebfe03361b60 0xfd5fbf5ff019b0db 0xe7ffe7ff1ffe3ffe 0xff3fff3ff8fff1ff

def z1251 : W := mkw 0x408a400022ec0001 0x0204520001176000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z1252 : W := mkw 0x0a92e8aa00000000 0x0854974550000000 0x9ffff8ff00000000 0x1cffffc7f8000000

def z1253 : W := mkw 0xaa412bf849129f60 0x0552095fc24894fb 0xfa001ff8e801ffe3 0xf7d000ffc7400fff

def z1254 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0xffffffffe001c003 0x1fffffffff000e00

def z1255 : W := mkw 0x95e77ffe00000000 0xfcaf3bfff0000000 0x9dff1fff00000000 0x1ceff8fff8000000

def z1256 : W := mkw 0x6008000123f65be4 0x03004000091fb2df 0x600000001ffe3ffe 0xe300000000fff1ff

def z1257 : W := mkw 0x00080001688ac5a8 0x000040000b44562d 0xe20000e0e88fc7f7 0x7710000707447e3f

def z1258 : W := mkw 0x1f401640dd013200 0x00fa00b206e80990 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1259 : W := mkw 0x1400140090012000 0x00a000a004800900 0xfc381f1ff001f803 0x9fe1c0f8ff800fc0

def z1260 : W := mkw 0x1465175401001200 0x10a328baa0080090 0xffff1fff1f003f02 0xdffff8fff8f801f8

def z1261 : W := mkw 0x9f74beee00000000 0xfcfba5f770000000 0x183818e700000000 0x00c1c0c738000000

def z1262 : W := mkw 0x5fbec001feed6085 0x22fdf6000ff76b04 0x5fffe000ffffc01d 0x1affff0007fffe00

def z1263 : W := mkw 0x00080001688ac5a8 0x000040000b44562d 0xe0000018e88fc7f7 0x7f000000c7447e3f

def z1264 : W := mkw 0x0a50beea0101b602 0x485285f750080db0 0xba38ffff0001ff03 0xddd1c7fff8000ff8

def z1265 : W := mkw 0x5425151490412004 0x12a128a8a4820900 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z1266 : W := mkw 0x40080001b0c16084 0x020040000d860b04 0x60000000e081c0f3 0x2300000007040e07

def z1267 : W := mkw 0xa041237801121b60 0x0502091bc00890db 0x000007e000003f00 0xc000003f000001f8

def z1268 : W := mkw 0x0083613802360960 0x00041b09c011b04b 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z1269 : W := mkw 0x9fd2feeadd01b602 0xecfe97f756e80db0 0xfff8ffffff01ff03 0xdfffc7fffff80ff8

def z1270 : W := mkw 0x1425151400000000 0x10a128a8a0000000 0x043f071f00000000 0x0821f838f8000000

def z1271 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0x9dff1fff00000000 0x04eff8fff8000000

def z1272 : W := mkw 0xa093e13a02360960 0x0d049f09d011b04b 0x003fe01f00fe00fc 0x2801ff00f807f007

def z1273 : W := mkw 0x9ff7fffe01001200 0xfcffbffff0080090 0xbfffffff00003f02 0xddfffffff80001f8

def z1274 : W := mkw 0x1ff6dec600000000 0xf8ffb6f630000000 0x9fffffe700000000 0x1cffffff38000000

def z1275 : W := mkw 0x40080001b2f568c4 0x020040000d97ab46 0x60000000fffff8ff 0xa300000007ffffc7

def z1276 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0x04070700f071f809 0x8020383807838fc0

def z1277 : W := mkw 0x9ff7fffedd009602 0xfcffbffff6e804b0 0xdfffffffff000700 0x5efffffffff80038

def z1278 : W := mkw 0x80f7e37e00000000 0xbc07bf1bf0000000 0x05ffe71f00000000 0x082fff38f8000000

def z1279 : W := mkw 0x00080001688ac5a8 0x000040000b44562d 0x00000000e08fc0f5 0x2000000007047e07

def z1280 : W := mkw 0x1425151400100840 0x10a128a8a0008042 0x9c3f1f1f00f000f8 0x3ce1f8f8f8078007

def z1281 : W := mkw 0x000800012082c5a8 0x000040000904162d 0x60000000e081c7f3 0x6300000007040e3f

def z1282 : W := mkw 0x1565175495013202 0x50ab28baa4a80990 0x9dff1f1f17003800 0x9ceff8f8f8b801c0

def z1283 : W := mkw 0x5f641ec0dd41b603 0x62fb20f606ea0db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1284 : W := mkw 0x1fb6c00000000000 0x20fdb60000000000 0x9ffff81f00000000 0x1cffffc0f8000000

def z1285 : W := mkw 0x8ab7e13e00000000 0xbc55bf09f0000000 0x1a3fe01f00000000 0x18d1ff00f8000000

def z1286 : W := mkw 0x1f34940400000000 0x30f9a4a020000000 0x1838180700000000 0x00c1c0c038000000

def z1287 : W := mkw 0xb5e7575403341a40 0xf5af3abaa019a0d2 0xfdff1f1f17f038fa 0xbfeff8f8f8bf81c7

def z1288 : W := mkw 0x2a480ac16bbedfe8 0x015240560b5df6ff 0xffc01fe0ffffffff 0xf7fe00ff07ffffff

def z1289 : W := mkw 0x1f349c864c008402 0xf8f9a4e432600420 0x1838180700000000 0x00c1c0c038000000

def z1290 : W := mkw 0x0018a02b688ac5a8 0x0800c5015b44562d 0x6000e000e88fc7f7 0x6300070007447e3f

def z1291 : W := mkw 0x0a0808816888c488 0x005040440b444624 0xfa0018e0e801c703 0x57d000c707400e38

def z1292 : W := mkw 0x00080001f88be5a8 0x000040000fc45f2d 0x60000000f88ffff7 0xe300000007c47fff

def z1293 : W := mkw 0x0a34888600000000 0xb851a44430000000 0x1838180700000000 0x00c1c0c038000000

def z1294 : W := mkw 0xa0413ffd0113ffe6 0x550209ffe8089fff 0xa0001fff0001ffe3 0xe50000fff8000fff

def z1295 : W := mkw 0x4008000120d168c4 0x0200400009068b46 0x2000000000f1f8fb 0xa100000000078fc7

def z1296 : W := mkw 0x20c2424003361b60 0x010612120019b0db 0xe7c7e7e01ffe3ffe 0xff3e3f3f00fff1ff

def z1297 : W := mkw 0x5e081c81f8dbedec 0x02f040e40fc6df6f 0xfe001fe0f8ffffff 0xf7f000ff07c7ffff

def z1298 : W := mkw 0xa0f7e37e01121b60 0xbd07bf1bf00890db 0xa03fe7ff00003fe2 0xed01ff3ff80001ff

def z1299 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0x07ffe0001ffe001c 0x083fff0000fff000

def z1300 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0x07ffe7ff00000000 0x083fff3ff8000000

def z1301 : W := mkw 0x80b7e13e00020120 0xbc05bf09f0001009 0xe23fe0ff088e07f6 0x7f11ff07f844703f

def z1302 : W := mkw 0x1fb7c11400000000 0x30fdbe08a0000000 0x1fffe01f00000000 0x18ffff00f8000000

def z1303 : W := mkw 0x0a10a8aa480a8528 0x0850854552405429 0x1a38f8e7080e0704 0x40d1c7c738407038

def z1304 : W := mkw 0xfff7fffe97761b61 0xffffbffff4bbb0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1305 : W := mkw 0x1f35951400000000 0x30f9aca8a0000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z1306 : W := mkw 0x00090111689acde8 0x000048088b44d66f 0xe4070718f8ffffff 0xff203838c7c7ffff

def z1307 : W := mkw 0x1fb6dc864e2c0001 0xf8fdb6e432716000 0x1bf8f8070f0e0004 0x00dfc7c038787000

def z1308 : W := mkw 0xb5f7f77e03361b60 0xfdafbfbbf019b0db 0x05ffe71f17fe38fc 0xa82fff38f8bff1c7

def z1309 : W := mkw 0x1f509ec2dd09b60a 0x48fa84f616e84db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1310 : W := mkw 0x1f10bcaa00000000 0x48f885e550000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z1311 : W := mkw 0x1f481ec1688ac5a8 0x40fa40f60b44562d 0xffc01fe0e88fc7f7 0x77fe00ff07447e3f

def z1312 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0x1a38f8ffe88fc7f5 0x68d1c7c7ff447e3f

def z1313 : W := mkw 0x40080001b0d168c4 0x020040000d868b46 0x00000000e0f1c0f9 0x2000000007078e07

def z1314 : W := mkw 0x8af7fffe00000000 0xfc57bffff0000000 0x9a3fffff00000000 0x1cd1fffff8000000

def z1315 : W := mkw 0x402d011520d048c4 0x12016808a9068246 0x0007000000f000f8 0x2000380000078007

def z1316 : W := mkw 0x0a10a8aa48008400 0x0850854552400420 0x9a38f8ff08000700 0x5cd1c7c7f8400038

def z1317 : W := mkw 0xa041237901137be4 0x0502091bc8089bdf 0xa00007f80001ffe3 0xe500003fc0000fff

def z1318 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0xdfffffff10f00018 0x1efffffff8878000

def z1319 : W := mkw 0xbff7fffe93373b60 0xfdffbffff499b9db 0xffffffffffffffff 0xffffffffffffffff

def z1320 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0xdfffffff1f000000 0x1efffffff8f80000

def z1321 : W := mkw 0x9ff7d75400000000 0xf4ffbebaa0000000 0x9fffff1f00000000 0x1cfffff8f8000000

def z1322 : W := mkw 0x5f641ec4dd41b606 0x52fb20f626ea0db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1323 : W := mkw 0x9fd3fffadd01b602 0x4cfe9fffd6e80db0 0xffffffffff01ff03 0xdffffffffff80ff8

def z1324 : W := mkw 0x80b7e13e00100840 0xbc05bf09f0008042 0x003fe01f00f000f8 0x2801ff00f8078007

def z1325 : W := mkw 0x9ff7fffe01101a40 0xfcffbffff00880d2 0xffffffff1ff03ffa 0xfffffffff8ff81ff

def z1326 : W := mkw 0x5ffedec6ffedb603 0xfafff6f637ff6db0 0xffffffe7ffffff1f 0xdfffffff3ffffff8

def z1327 : W := mkw 0x1f349c8648088408 0xf8f9a4e432404420 0x1838180700000000 0x00c1c0c038000000

def z1328 : W := mkw 0x55bec000feec0001 0x22adf60007f76000 0x45ffe000fffe001c 0x0a2fff0007fff000

def z1329 : W := mkw 0x1425151400012000 0x10a128a8a0000900 0xbc3f1f1f0001f803 0x9de1f8f8f8000fc0

def z1330 : W := mkw 0x0010a02a00020120 0x0800850150001009 0xe238e0ff088e07f6 0x7f11c707f844703f

def z1331 : W := mkw 0x94e77ffe00000000 0xdca73bfff0000000 0x9fffffff00000000 0x1cfffffff8000000

def z1332 : W := mkw 0x0010800200000000 0x0800840010000000 0x0038000700000000 0x0001c00038000000

def z1333 : W := mkw 0x14081401f88be5a8 0x00a040a00fc45f2d 0xfc001f00f88ffff7 0xf7e000f807c47fff

def z1334 : W := mkw 0x9ff7fffe48088408 0xfcffbffff2404420 0x9fffffff00000000 0x1cfffffff8000000

def z1335 : W := mkw 0x9ff7fffedd11be42 0xfcffbffff6e88df2 0xfffffffffff1fffb 0xffffffffffff8fff

def z1336 : W := mkw 0x8bf6eaee00000000 0xfc5fb75770000000 0x03f8e0e700000000 0x001fc70738000000

def z1337 : W := mkw 0x15401ec0dd01b602 0x40aa00f606e80db0 0xe5c01fe0ff01ff03 0xc72e00ff07f80ff8

def z1338 : W := mkw 0x40490351fdd1fec6 0x0202481a8fee8ff6 0xe7c707f8fff1fffb 0xff3e383fc7ff8fff

def z1339 : W := mkw 0x14651fd40101b602 0x50a328fea0080db0 0xbc3f1fff0001ff03 0xdde1f8fff8000ff8

def z1340 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0xffffe0e0fffe071e 0x5fffff0707fff038

def z1341 : W := mkw 0x1425151490112840 0x10a128a8a4808942 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z1342 : W := mkw 0x0a0828a96882c5a0 0x005041454b44162d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z1343 : W := mkw 0xdff7fffe94400001 0xfeffbffff4a20000 0x9fffffff00000000 0x1cfffffff8000000

def z1344 : W := mkw 0x5fbed400feed2001 0x22fdf6a007f76900 0x5ffff800ffffc01d 0x1affffc007fffe00

def z1345 : W := mkw 0x0a080881688ac5a8 0x005040440b44562d 0x620000e0e88fc7f7 0x6310000707447e3f

def z1346 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0xbbc01fe0ef01ff03 0xc5de00ff07780ff8

def z1347 : W := mkw 0x9f75bffe00000000 0xfcfbadfff0000000 0x9c3f1fff00000000 0x1ce1f8fff8000000

def z1348 : W := mkw 0x0000000000000000 0x0000000000000000 0xf838181fe001c003 0x1fc1c0c0ff000e00

def z1349 : W := mkw 0x1525151400000000 0xf0a928a8a0000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z1350 : W := mkw 0x1fb7d51402340840 0x30fdbea8a011a042 0xffffff1f1ffe38fe 0xbffffff8f8fff1c7

def z1351 : W := mkw 0xbff7fffe01101a40 0xfdffbffff00880d2 0x9fffffff00003800 0x9cfffffff80001c0

def z1352 : W := mkw 0x9fe75fd400000000 0xf4ff3afea0000000 0x9fff1fff00000000 0x1cfff8fff8000000

def z1353 : W := mkw 0x5f6d1fd5fdd1fec6 0x52fb68feafee8ff6 0xffc71fe0fff1fffb 0xf7fe38ff07ff8fff

def z1354 : W := mkw 0x1f641ec400000000 0x50fb20f620000000 0x9ff81fe700000000 0x14ffc0ff38000000

def z1355 : W := mkw 0x00082029688ac5a8 0x000041014b44562d 0xe00000f8e88fc7f7 0x67000007c7447e3f

def z1356 : W := mkw 0x1f401ec6dd01b602 0xd8fa00f636e80db0 0xffc01fe7ff01ff03 0xd7fe00ff3ff80ff8

def z1357 : W := mkw 0x5fa64000de640001 0x22fd320006f32000 0x5fc7e000fffe001c 0x1afe3f0007fff000

def z1358 : W := mkw 0x5fbec000b6ec0001 0x22fdf60005b76000 0x1fffe00017fe001c 0x18ffff0000bff000

def z1359 : W := mkw 0x1f241c84dc01a402 0x50f920e426e00d20 0x18381807e001c001 0x00c1c0c03f000e00

def z1360 : W := mkw 0x00080001fc8ac5a8 0x000040000fe4562d 0x60000000ff8fc7f7 0x6300000007fc7e3f

def z1361 : W := mkw 0x9ff7fffe00120960 0xfcffbffff000904b 0xffffffff18fe3ffe 0xfffffffff8c7f1ff

def z1362 : W := mkw 0x1f359d9600000000 0xf8f9acecb0000000 0x98381f1f00000000 0x04c1c0f8f8000000

def z1363 : W := mkw 0x9fb7e9be00000000 0xbcfdbf4df0000000 0x9ffff8ff00000000 0x1cffffc7f8000000

def z1364 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0xbdc01fe0f701ff03 0xc5ee00ff07b80ff8

def z1365 : W := mkw 0x5fbed400feec0001 0x22fdf6a007f76000 0xdfffff00fffe001c 0x1efffff807fff000

def z1366 : W := mkw 0x9ff7fffe4e2e8529 0xfcffbffff2717429 0x9fffffff0f0e0704 0x5cfffffff8787038

def z1367 : W := mkw 0x1f34bcae00020120 0xf8f9a5e570001009 0xfa38f8ff088e07f6 0x7fd1c7c7f844703f

def z1368 : W := mkw 0xf5e7575497753a46 0x57af3abaa4bba9d2 0x05c7070017703808 0x802e383800bb81c0

def z1369 : W := mkw 0x1425151400000000 0x10a128a8a0000000 0xdc3f1f1f10f00018 0x1ee1f8f8f8878000

def z1370 : W := mkw 0x1425151400112844 0x10a128a8a0008942 0x9c3f1f1f00003800 0x9ce1f8f8f80001c0

def z1371 : W := mkw 0x9fb7e13edc000000 0xbcfdbf09f6e00000 0x5fffe01fff000000 0x1affff00fff80000

def z1372 : W := mkw 0x5f081c81fcd1ecc6 0x42f840e40fe68f66 0x78001800f0f1f8fb 0xa3c000c007878fc7

def z1373 : W := mkw 0x9ff7e37e00000000 0xbcffbf1bf0000000 0x9fffe7ff00000000 0x1cffff3ff8000000

def z1374 : W := mkw 0x9ff7fffe4d009602 0xfcffbffff26804b0 0xffffffff1f003f02 0xdffffffff8f801f8

def z1375 : W := mkw 0x15a7551400000000 0x30ad3aa8a0000000 0x9dff1f1f00000000 0x1ceff8f8f8000000

def z1376 : W := mkw 0x008a40006aac0000 0x0004520003556000 0x47c7e000fffe001c 0x1a3e3f0007fff000

def z1377 : W := mkw 0x1f34800600000000 0xb8f9a40030000000 0x1838000700000000 0x00c1c00038000000

def z1378 : W := mkw 0x9465175400000000 0xd4a328baa0000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z1379 : W := mkw 0x5fbedc87feed6085 0xfafdf6e43ff76b04 0x5ffff807ffffc01d 0x1affffc03ffffe00

def z1380 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0xfe3fff1ff8fff8ff 0xbff1fff8ffc7ffc7

def z1381 : W := mkw 0x0010a02a000a0128 0x0800850150005009 0x0038e01f000e0004 0x0801c700f8007000

def z1382 : W := mkw 0x9ff7fffe94000000 0xfcffbffff4a00000 0x9fffffff17000000 0x1cfffffff8b80000

def z1383 : W := mkw 0xaaf7ebfe03361b60 0xbd57bf5ff019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1384 : W := mkw 0xa0c3637803361b60 0x05061b1bc019b0db 0xffc7fff8ffffffff 0xfffe3fffc7ffffff

def z1385 : W := mkw 0x1e35bdbe00120960 0x18f1adedf000904b 0xfe3fffff18fe3ffe 0xfff1fffff8c7f1ff

def z1386 : W := mkw 0xdff7fffedd51be46 0xfeffbffff6ea8df2 0xffffffffff71ff0b 0xdffffffffffb8ff8

def z1387 : W := mkw 0xa0413fff0113ffec 0x1d0209fff8089fff 0xa0001fff0001ffe3 0xe50000fff8000fff

def z1388 : W := mkw 0x142d1515209048c0 0x10a168a8a9048246 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z1389 : W := mkw 0xbff7fffedf35be42 0xfdffbffff6f9adf2 0xffffffffff71ff0b 0xdffffffffffb8ff8

def z1390 : W := mkw 0xbff7fffe4b369f60 0xfdffbffff259b4fb 0xffffffffffffffff 0xffffffffffffffff

def z1391 : W := mkw 0x1425353c00000000 0x10a129a9e0000000 0x9e3fffff00000000 0x1cf1fffff8000000

def z1392 : W := mkw 0x9ff6feeedd01b602 0xfcffb7f776e80db0 0x1bf8f8e7ef01c701 0x40dfc7c73f780e38

def z1393 : W := mkw 0xf5e7575493753a44 0xf7af3abaa49ba9d2 0x05c7070017703808 0x802e383800bb81c0

def z1394 : W := mkw 0x0010a02a00000000 0x0800850150000000 0x8238e0ff00000000 0x1c11c707f8000000

def z1395 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0xffc0ffe0ff8fff17 0xdffe07ff07fc7ff8

def z1396 : W := mkw 0x5425151400500844 0x12a128a8a0028042 0x9c3f1f1f00700008 0x1ce1f8f8f8038000

def z1397 : W := mkw 0x4008000120d048c4 0x0200400009068246 0x60000000e0f1c0fb 0x2300000007078e07

def z1398 : W := mkw 0x1f400240dd01b602 0x00fa001206e80db0 0xffc007e0ff01ff03 0xd7fe003f07f80ff8

def z1399 : W := mkw 0x5fb6e8aa96640001 0x2afdb74554b32000 0x9ffff8ff17700008 0x1cffffc7f8bb8000

def z1400 : W := mkw 0x00080881688ac5a8 0x000040440b44562d 0xe00018e0e88fc7f7 0x670000c707447e3f

def z1401 : W := mkw 0x552d1515b4d168c4 0x12a968a8ada68b46 0xfdff1f1ff7f1f8fb 0xbfeff8f8ffbf8fc7

def z1402 : W := mkw 0x1f359d96dc01a402 0xf8f9acecb6e00d20 0xfc3f1f1ff001f803 0x9fe1f8f8ff800fc0

def z1403 : W := mkw 0x0035a13e00000000 0x1801ad09f0000000 0x003fe01f00000000 0x0801ff00f8000000

def z1404 : W := mkw 0x8bf7fffe00000000 0xfc5fbffff0000000 0x83ffffff00000000 0x0c1ffffff8000000

def z1405 : W := mkw 0x5fb6c000de6c0001 0x22fdb60006f36000 0x5fc7e000ff7e000c 0x12fe3f0007fbf000

def z1406 : W := mkw 0xa041377c01133b64 0x150209bbe00899db 0xa00007f800003fe2 0xe500003fc00001ff

def z1407 : W := mkw 0xaad3ebfa03341a40 0x0d569f5fd019a0d2 0x9fffffff17703808 0x9cfffffff8bb81c0

def z1408 : W := mkw 0x1564164495013202 0xf0ab20b224a80990 0x05c0070017003800 0x802e003800b801c0

def z1409 : W := mkw 0xa041377c01121b60 0xd50209bbe00890db 0xa00007f800003fe2 0xe500003fc00001ff

def z1410 : W := mkw 0x0b92c00002240000 0x205c960000112000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z1411 : W := mkw 0x5fb7d51496752845 0x32fdbea8a4b3a942 0x9fffff1f17703808 0x9cfffff8f8bb81c0

def z1412 : W := mkw 0x40080001fcc1e486 0x020040000fe60f24 0x00000000e001c001 0x0000000007000e00

def z1413 : W := mkw 0x9ff7fffe4e2c0001 0xfcffbffff2716000 0xdfffffff1ffe001c 0x1efffffff8fff000

def z1414 : W := mkw 0xa0b7e13e00120960 0xbd05bf09f000904b 0x003fe01f000000e0 0x2801ff00f8000007

def z1415 : W := mkw 0x80b7e13e00020120 0xbc05bf09f0001009 0x003fe01f008e00f4 0x2801ff00f8047007

def z1416 : W := mkw 0x1e35bdbed801a400 0x18f1adedf6c00d20 0xfe3ffffff801ff03 0xdff1ffffffc00ff8

def z1417 : W := mkw 0x1524140400000000 0xf0a920a020000000 0x1838180700000000 0x00c1c0c038000000

def z1418 : W := mkw 0x0024000400000000 0x1001200020000000 0x0038000700000000 0x0001c00038000000

def z1419 : W := mkw 0x20080001699adfe8 0x010040000b4cd6ff 0x60000000e88ffff7 0xe300000007447fff

def z1420 : W := mkw 0x5f080881feeec5a9 0x02f840440ff7762d 0xffc018e0ffffc7ff 0x77fe00c707fffe3f

def z1421 : W := mkw 0x00080001688ac5a8 0x000040000b44562d 0x00000000088e07f4 0x600000000044703f

def z1422 : W := mkw 0x2008000123be5be8 0x01004000091df2df 0x600000001ffe3ffe 0xe300000000fff1ff

def z1423 : W := mkw 0x8a93e9ba00000000 0x0c549f4dd0000000 0x9a3ff8ff00000000 0x1cd1ffc7f8000000

def z1424 : W := mkw 0x1f641ec0dd01b602 0x40fb20f606e80db0 0xffff1fe0ff01ff03 0xdffff8ff07f80ff8

def z1425 : W := mkw 0x9ff6dec600000000 0xfcffb6f630000000 0x19f8180700000000 0x00cfc0c038000000

def z1426 : W := mkw 0x40bec00022ec0001 0x2205f60001176000 0x05ffe00017fe001c 0x082fff0000bff000

def z1427 : W := mkw 0x1482540092252000 0x00a412a004912900 0xffc7ff00fffff81f 0x9ffe3ff807ffffc0

def z1428 : W := mkw 0x9ff7fffedd03b722 0xfcffbffff6e81db9 0xffffffffff8ffff7 0xfffffffffffc7fff

def z1429 : W := mkw 0xc0b7e13e02640001 0xbe05bf09f0132000 0x003fe01f00700008 0x0801ff00f8038000

def z1430 : W := mkw 0x9e75bffe00000000 0xdcf3adfff0000000 0x9e3fffff00000000 0x1cf1fffff8000000

def z1431 : W := mkw 0x9ff7fffe48008400 0xfcffbffff2400420 0x9fffffffe001c001 0x1cffffffff000e00

def z1432 : W := mkw 0x1f10a8aa00000000 0x08f8854550000000 0x9ff8f8ff00000000 0x1cffc7c7f8000000

def z1433 : W := mkw 0x40080001f8d9eccc 0x020040000fc6cf66 0x60000000f0f1f8fb 0xa300000007878fc7

def z1434 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0x0200e0e0e80fc705 0x4010070707407e38

def z1435 : W := mkw 0x5f491fd1fdd1fec6 0x42fa48fe8fee8ff6 0xffc71ff8fff1fffb 0xfffe38ffc7ff8fff

def z1436 : W := mkw 0x8bf7ebfe00000000 0xfc5fbf5ff0000000 0x87ffe7ff00000000 0x1c3fff3ff8000000

def z1437 : W := mkw 0x4bbec0006eec0001 0x225df60003776000 0x47ffe0001ffe001c 0x1a3fff0000fff000

def z1438 : W := mkw 0x9ff7fffe90012000 0xfcffbffff4800900 0x9fffffff10003800 0x9cfffffff88001c0

def z1439 : W := mkw 0x54081401b0c16084 0x02a040a00d860b04 0x18001800e001c001 0x00c000c007000e00

def z1440 : W := mkw 0x55e7575497753a47 0x72af3abaa4bba9d2 0x05c7070017703808 0x802e383800bb81c0

def z1441 : W := mkw 0x1534940600000000 0xf8a9a4a030000000 0x0038000700000000 0x0001c00038000000

def z1442 : W := mkw 0xe0bfe13d22fe49e5 0x3705ff09e917f24f 0x003fe01f00fe00fc 0x2801ff00f807f007

def z1443 : W := mkw 0x1f359d9600100840 0xf8f9acecb0008042 0xfc3f1f1f10f038fa 0xbfe1f8f8f88781c7

def z1444 : W := mkw 0xf4ef777db3f77be4 0x17a77bbbed9fbbdf 0xe7c7e7f8ffffffff 0xff3e3f3fc7ffffff

def z1445 : W := mkw 0x0a10a8aa00020120 0x0850854550001009 0x9a38f8ff008e00f4 0x3cd1c7c7f8047007

def z1446 : W := mkw 0x0a400ac0dd01b602 0x0052005606e80db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1447 : W := mkw 0x5fbec881feecc481 0x22fdf6440ff76624 0xfffff8ffffffc7ff 0x7fffffc7fffffe3f

def z1448 : W := mkw 0x5fbec003feec4089 0x2afdf6001ff76204 0x5fffe007fffe001c 0x1affff003ffff000

def z1449 : W := mkw 0x9ff7fffe4c080001 0xfcffbffff2604000 0x9fffffff00000000 0x1cfffffff8000000

def z1450 : W := mkw 0x9ff7dfd600000000 0xfcffbefeb0000000 0x1fffff0700000000 0x18fffff838000000

def z1451 : W := mkw 0x008240004e2c0001 0x0004120002716000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z1452 : W := mkw 0x1e35bdbe480a8528 0x18f1adedf2405429 0x9e3fffff080e0704 0x5cf1fffff8407038

def z1453 : W := mkw 0x9ff7fffe0001a402 0xfcffbffff0000d20 0x9fffffff0001c001 0x1cfffffff8000e00

def z1454 : W := mkw 0x0b9ac0006eac0001 0x205cd60003756000 0x5fffe000fffe001c 0x1affff0007fff000

def z1455 : W := mkw 0x0b18a8ab6c8ac5aa 0x4858c5455b64562d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z1456 : W := mkw 0x40080001fcd168c4 0x020040000fe68b46 0x60000000fff1f8fb 0xa300000007ff8fc7

def z1457 : W := mkw 0x5f349c8690412004 0xfaf9a4e434820900 0x1838180700000000 0x00c1c0c038000000

def z1458 : W := mkw 0xa0ca62696baed7a8 0x050653134b5d76bd 0x63c0e0e0ef8fc7f7 0x631e0707077c7e3f

def z1459 : W := mkw 0x1f749ec600000000 0xf8fba4f630000000 0x98381fe700000000 0x04c1c0ff38000000

def z1460 : W := mkw 0x0a10a8aadd01b602 0x0850854556e80db0 0xfa38f8ffff01ff03 0xdfd1c7c7fff80ff8

def z1461 : W := mkw 0xa0c3637e03361b60 0x9d061b1bf019b0db 0xe7c7e7ff1ffe3ffe 0xff3e3f3ff8fff1ff

def z1462 : W := mkw 0x80cb6379688ac5a8 0x04065b1bcb44562d 0xe7c7e7f8e88fc7f7 0x7f3e3f3fc7447e3f

def z1463 : W := mkw 0xaad3ebfa4b369f60 0x0d569f5fd259b4fb 0xffffffffffffffff 0xffffffffffffffff

def z1464 : W := mkw 0x40080001b0c16084 0x020040000d860b04 0x40000000f0f1c019 0x0200000007878e00

def z1465 : W := mkw 0xbfb7e13e02360960 0xbdfdbf09f011b04b 0x5fffe01f1ffe00fc 0x3affff00f8fff007

def z1466 : W := mkw 0x000028aa00000000 0x0800014550000000 0x983818ff00000000 0x1cc1c0c7f8000000

def z1467 : W := mkw 0x9ff7fffe01001200 0xfcffbffff0080090 0x9fffffff0f000700 0x5cfffffff8780038

def z1468 : W := mkw 0x0a18a029688a41a0 0x0050c5014b44520d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z1469 : W := mkw 0x402d151520d168c4 0x120168a8a9068b46 0xf83f1f1fe0f1f8fb 0xbfc1f8f8ff078fc7

def z1470 : W := mkw 0xa0412bfa01129f68 0x0d02095fd00894fb 0xa00007f800003fe2 0xe500003fc00001ff

def z1471 : W := mkw 0x9ff7fffede2c0001 0xfcffbffff6f16000 0xdfffffffff0e0004 0x1efffffffff87000

def z1472 : W := mkw 0x5fbec000feec0001 0x22fdf60007f76000 0x1dffe000f7fe001c 0x08efff0007bff000

def z1473 : W := mkw 0x000828ab688ac5a8 0x080041455b44562d 0x600000e0e88fc7f7 0x6300000707447e3f

def z1474 : W := mkw 0x0b92e8aa00000000 0x285c974550000000 0x9bf8f8ff00000000 0x1cdfc7c7f8000000

def z1475 : W := mkw 0x1f50beea4d0a972a 0x48fa85f7526854b9 0x9ff8ffff0f0e0704 0x5cffc7fff8787038

def z1476 : W := mkw 0x5fbed405feed6085 0x32fdf6a02ff76b04 0xffffff07fffff81f 0x9ffffff83fffffc0

def z1477 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0xbc3f1f1ff071f8eb 0xa5e1f8f8ff838fc7

def z1478 : W := mkw 0x0a10a8aa00000000 0x0850854550000000 0x0238e0ff00000000 0x0811c707f8000000

def z1479 : W := mkw 0x7f481ec1fff7ffe6 0x43fa40f60fffbfff 0xffc01fe0ffffffff 0xf7fe00ff07ffffff

def z1480 : W := mkw 0x55bec000b6ec0001 0x22adf60005b76000 0x47ffe0001ffe001c 0x1a3fff0000fff000

def z1481 : W := mkw 0x408a6029feeec5a9 0x020453014ff7762d 0xe7c7e0f8ffffc7ff 0x7f3e3f07c7fffe3f

def z1482 : W := mkw 0x5fbec883feecc489 0x2afdf6441ff76624 0xfffff81fffffc0ff 0x3fffffc0fffffe07

def z1483 : W := mkw 0x9ff7fffe00000000 0xfcffbffff0000000 0x9bf8ffff00000000 0x04dfc7fff8000000

def z1484 : W := mkw 0x0a8240004a240000 0x0054120002512000 0x5fc7e000fffe001c 0x1afe3f0007fff000

def z1485 : W := mkw 0x1f359d9600000000 0xf8f9acecb0000000 0x1c3f1f0700000000 0x00e1f8f838000000

def z1486 : W := mkw 0x542d0111b0d048c0 0x02a168088d868246 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z1487 : W := mkw 0xb5e7777c03361b60 0xf5af3bbbe019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1488 : W := mkw 0x0035811600000000 0xb801ac08b0000000 0x003f001f00000000 0x0801f800f8000000

def z1489 : W := mkw 0x15481641fd8bf7aa 0x40aa40b20fec5fbd 0x65c00700ff8ffff7 0xe32e003807fc7fff

def z1490 : W := mkw 0x94f7f77e00000000 0xbca7bfbbf0000000 0x9fffffff00000000 0x1cfffffff8000000

def z1491 : W := mkw 0x60080001b3f57ac4 0x030040000d9fabd6 0x60000000f7f1f8fb 0xa300000007bf8fc7

def z1492 : W := mkw 0x54080001b0d168c4 0x02a040000d868b46 0x7c000000f0f1f8fb 0xb3e0000007878fc7

def z1493 : W := mkw 0xa041237801121b60 0x0502091bc00890db 0x000000f8000007e0 0x60000007c000003f

def z1494 : W := mkw 0x40080001fdc1f686 0x020040000fee0fb4 0x60000000ff01ff03 0xc300000007f80ff8

def z1495 : W := mkw 0x40080001f8d1ecc4 0x020040000fc68f66 0x60000000f8f1fffb 0xe300000007c78fff

def z1496 : W := mkw 0x95e7575495013202 0xf4af3abaa4a80990 0xfdff1f1ff701f803 0x9feff8f8ffb80fc0

def z1497 : W := mkw 0x5fbedc80feeda403 0x62fdf6e407f76d20 0xfffff8e0ffffc71f 0x5fffffc707fffe38

def z1498 : W := mkw 0xbff7fffe02360960 0xfdffbffff011b04b 0xffffffff08fe07fe 0x7ffffffff847f03f

def z1499 : W := mkw 0xaad2eaea03261320 0x0d56975750193099 0x9bf8f8ff0f0e0704 0x5cdfc7c7f8787038

def z1500 : W := mkw 0x1f509ec0dd09b603 0x60fa84f606e84db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1501 : W := mkw 0x0000202800020120 0x0000010140001009 0xfa38f8ff088e07f6 0x7fd1c7c7f844703f

def z1502 : W := mkw 0x0000000000000000 0x0000000000000000 0x1838180700000000 0x00c1c0c038000000

def z1503 : W := mkw 0x54091511b0d168c4 0x02a048a88d868b46 0xfc071f18f0f1f8fb 0xbfe038f8c7878fc7

def z1504 : W := mkw 0x542c1401b0c16080 0x02a160a00d860b04 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z1505 : W := mkw 0x1f241c8400000000 0x50f920e420000000 0x1838180700000000 0x00c1c0c038000000

def z1506 : W := mkw 0xbff7fffe4f2e1321 0xfdffbffff2797099 0x9fffffff0f0e0704 0x5cfffffff8787038

def z1507 : W := mkw 0x00c2626803261320 0x0006131340193099 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z1508 : W := mkw 0x9ff7dfd600000000 0xfcffbefeb0000000 0x9dff1f1f00000000 0x1ceff8f8f8000000

def z1509 : W := mkw 0x0001151400000000 0x100008a8a0000000 0x98381f1f00000000 0x1cc1c0f8f8000000

def z1510 : W := mkw 0x94a7753c00000000 0x14a53ba9e0000000 0x9c3fff1f00000000 0x1ce1fff8f8000000

def z1511 : W := mkw 0x80b7e13e00000000 0xbc05bf09f0000000 0x07ffe01f00000000 0x183fff00f8000000

def z1512 : W := mkw 0x0a109c8600000000 0xd85084e430000000 0x1838180700000000 0x00c1c0c038000000

def z1513 : W := mkw 0x5e35bdbe90512844 0x1af1adedf4828942 0x9e3fffff10703808 0x9cf1fffff88381c0

def z1514 : W := mkw 0x40080001b0d168c4 0x020040000d868b46 0xe0000018f0f1f8fb 0xbf000000c7878fc7

def z1515 : W := mkw 0x0008000120884088 0x0000400009044204 0x0000000000000000 0x0000000000000000

def z1516 : W := mkw 0x1425151490000000 0x10a128a8a4800000 0xdc3f1f1ff0000000 0x1ee1f8f8ff800000

def z1517 : W := mkw 0x0a10a8aa480a8528 0x0850854552405429 0xfa38f8ff088e07f6 0x7fd1c7c7f844703f

def z1518 : W := mkw 0x0a10888248088408 0x0850844412404420 0x1838180700000000 0x00c1c0c038000000

def z1519 : W := mkw 0x1f251d9400000000 0x50f928eca0000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z1520 : W := mkw 0x60080001b2f769e4 0x030040000d97bb4f 0x60000000f0fff8ff 0xa30000000787ffc7

def z1521 : W := mkw 0x408b4111fefd68c5 0x02045a088ff7eb46 0xe7c7e718fffff8ff 0xbf3e3f38c7ffffc7

def z1522 : W := mkw 0x0b10a8aa00000000 0xe858854550000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z1523 : W := mkw 0x008a40016aaec5a8 0x000452000b55762d 0x67c7e000ffffc7ff 0x7b3e3f0007fffe3f

def z1524 : W := mkw 0x95f7f77e00000000 0xfcafbfbbf0000000 0x87ffe7ff00000000 0x1c3fff3ff8000000

def z1525 : W := mkw 0x40080001fddbffee 0x020040000feedfff 0x60000000ffffffff 0xe300000007ffffff

def z1526 : W := mkw 0x9ff7fffe01013202 0xfcffbffff0080990 0x9fffffff00003800 0x9cfffffff80001c0

def z1527 : W := mkw 0x1fb6e8aa4e2e8529 0x28fdb74552717429 0x9ffff8ff0f0e0704 0x5cffffc7f8787038

def z1528 : W := mkw 0x0018a8ab208ac5a8 0x0800c5455904562d 0xf838f8ffe08fc7f7 0x7fc1c7c7ff047e3f

def z1529 : W := mkw 0x9ff7fffe01001200 0xfcffbffff0080090 0x9fffffff17003800 0x9cfffffff8b801c0

def z1530 : W := mkw 0x80f7fffe00000000 0xfc07bffff0000000 0x87ffffff00000000 0x1c3ffffff8000000

def z1531 : W := mkw 0x1f651fd44d009602 0x50fb28fea26804b0 0x9fff1fff0f000700 0x5cfff8fff8780038

def z1532 : W := mkw 0x0a10a8aa00000000 0x0850854550000000 0x983818ff00000000 0x04c1c0c7f8000000

def z1533 : W := mkw 0x40480241b1d17ac4 0x020240120d8e8bd6 0xe7c007e0fff1fffb 0xf73e003f07ff8fff

def z1534 : W := mkw 0x0a10888200000000 0x0850844410000000 0x1a38f80700000000 0x18d1c7c038000000

def z1535 : W := mkw 0x9fb7e13e00000000 0xbcfdbf09f0000000 0x183fe01f00000000 0x08c1ff00f8000000

def z1536 : W := mkw 0x0b401ec04d01b602 0x405a00f602680db0 0xfbc01fe0ef01ff03 0xd7de00ff07780ff8

def z1537 : W := mkw 0xbff7fffe03261320 0xfdffbffff0193099 0xffffffff1f0e3f06 0xdffffffff8f871f8

def z1538 : W := mkw 0xbff7fffe4b3e9f68 0xfdffbffff259f4fb 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1539 : W := mkw 0x4008000120c04084 0x0200400009060204 0x0000000000000000 0x0000000000000000

def z1540 : W := mkw 0x8ab7e9be480a8528 0xbc55bf4df2405429 0x023fe0ff080e0704 0x4811ff07f8407038

def z1541 : W := mkw 0xa041237801121b60 0x0502091bc00890db 0xe20007f808003fe2 0xf710003fc04001ff

def z1542 : W := mkw 0x4a18a8abf8dbedec 0x0a50c5455fc6df6f 0x6200e0e0f8ffffff 0xe310070707c7ffff

def z1543 : W := mkw 0x8ab7e9be00000000 0xbc55bf4df0000000 0x183ff81f00000000 0x08c1ffc0f8000000

def z1544 : W := mkw 0xa0f7fffe03361b60 0xfd07bffff019b0db 0xa03fffff00fe3ffe 0xed01fffff807f1ff

def z1545 : W := mkw 0x1f50beeadd0bb72a 0x48fa85f756e85db9 0xfff8ffffff0fff07 0xdfffc7fffff87ff8

def z1546 : W := mkw 0xbfcb7ff9ffbfffea 0x45fe5bffcffdffff 0xffc7fff8ffffffff 0xfffe3fffc7ffffff

def z1547 : W := mkw 0x00080001688ac5a8 0x000040000b44562d 0x00000000e80fc705 0x4000000007407e38

def z1548 : W := mkw 0x15401ec09501b602 0x40aa00f604a80db0 0xfdc01fe0f701ff03 0xd7ee00ff07b80ff8

def z1549 : W := mkw 0x0000202800000000 0x0000010140000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z1550 : W := mkw 0x0025011400000000 0x10012808a0000000 0x843f071f00000000 0x1c21f838f8000000

def z1551 : W := mkw 0x40080001fcc96085 0x020040000fe64b04 0x00000000e001c001 0x0000000007000e00

def z1552 : W := mkw 0xaa93e9ba02360960 0x0d549f4dd011b04b 0x9a3ff8ff00fe00fc 0x3cd1ffc7f807f007

def z1553 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0xfc071f00f0f1f8fb 0xb7e038f807878fc7

def z1554 : W := mkw 0x9ff7fffe48080000 0xfcffbffff2404000 0x9fffffff080e0004 0x1cfffffff8407000

def z1555 : W := mkw 0x0008000168884080 0x000040000b444204 0x60000000e88fc0f7 0x2300000007447e07

def z1556 : W := mkw 0x9ff7fffedc008400 0xfcffbffff6e00420 0xffffffffff01c703 0x5ffffffffff80e38

def z1557 : W := mkw 0xdff7fffe02640001 0xfeffbffff0132000 0x9fffffff00700008 0x1cfffffff8038000

def z1558 : W := mkw 0x40080001b5d17ac6 0x020040000dae8bd6 0x60000000f7f1f8fb 0xa300000007bf8fc7

def z1559 : W := mkw 0x5fbec005feec4085 0x32fdf6002ff76204 0x5fffe007fffe001c 0x1affff003ffff000

def z1560 : W := mkw 0x40090111b0d168c4 0x020048088d868b46 0xe0000718f0f1f8fb 0xa7000038c7878fc7

def z1561 : W := mkw 0xdff7fffe90512844 0xfeffbffff4828942 0xfffffffff071f80b 0x9fffffffff838fc0

def z1562 : W := mkw 0xa08b613922b649e0 0x05045b09c915b24f 0x003fe01f00fe00fc 0x2801ff00f807f007

def z1563 : W := mkw 0xabd2eaea4f2e9729 0x2d5e9757527974b9 0x03c0e0e00f0e0704 0x401e070700787038

def z1564 : W := mkw 0xbff7fffe03341a40 0xfdffbffff019a0d2 0xffffffff17f038fa 0xbffffffff8bf81c7

def z1565 : W := mkw 0x1f509ec0dd01b602 0x40fa84f606e80db0 0xfff8ffe0ff01ff03 0xdfffc7ff07f80ff8

def z1566 : W := mkw 0x0b92c0004e2c0001 0x205c960002716000 0x03c7e0000ffe001c 0x081e3f00007ff000

def z1567 : W := mkw 0x00080001698bf7aa 0x000040000b4c5fbd 0x60000000e88ffff7 0xe300000007447fff

def z1568 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0xffc71fe0fff1ff1b 0xdffe38ff07ff8ff8

def z1569 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0x1fc01fe0ff01ff01 0xc0fe00ff07f80ff8

def z1570 : W := mkw 0xa0b7e13e02340840 0xbd05bf09f011a042 0x003fe01f00700008 0x0801ff00f8038000

def z1571 : W := mkw 0x0a10a8aa00028528 0x0850854550001429 0x9a38f8ff00000700 0x5cd1c7c7f8000038

def z1572 : W := mkw 0x80b7e13e02240000 0xbc05bf09f0112000 0x003fe01f00fe001c 0x0801ff00f807f000

def z1573 : W := mkw 0x5f3c9c87fcc9e48d 0x3af9e4e43fe64f24 0x18381807e001c001 0x00c1c0c03f000e00

def z1574 : W := mkw 0x9ff7fffe03241200 0xfcffbffff0192090 0xffffffff1ffe3f1e 0xdffffffff8fff1f8

def z1575 : W := mkw 0x0a188883688ac5a8 0x0850c4441b44562d 0x60000000e88fc7f7 0x6300000007447e3f

def z1576 : W := mkw 0x402d011520d048c4 0x12016808a9068246 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z1577 : W := mkw 0x9ff7fffe90112840 0xfcffbffff4808942 0xfffffffff0f1f8fb 0xbfffffffff878fc7

def z1578 : W := mkw 0x0a10a8aa00000000 0x0850854550000000 0xfa38f8ff008000f2 0x3fd1c7c7f8040007

def z1579 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0x1c3f1f1ff0f1f8f9 0xa8e1f8f8ff878fc7

def z1580 : W := mkw 0x4008000120da49ec 0x020040000906d24f 0x0000000000fe00fc 0x200000000007f007

def z1581 : W := mkw 0x55ae4000b6e40001 0x22ad720005b72000 0x5fffe000fffe001c 0x1affff0007fff000

def z1582 : W := mkw 0x5fbec882feec8409 0x2afdf64417f76420 0x5fffe000fffe001c 0x1affff0007fff000

def z1583 : W := mkw 0x1424000000000000 0x00a1200000000000 0x9c3f181f00000000 0x1ce1f8c0f8000000

def z1584 : W := mkw 0x9ff7fffedf25b602 0xfcffbffff6f92db0 0xffffffffffffff1f 0xdffffffffffffff8

def z1585 : W := mkw 0x8bb7e9be00000000 0xfc5dbf4df0000000 0x003fe01f00000000 0x0801ff00f8000000

def z1586 : W := mkw 0x1e401ec0d901b600 0x00f200f606c80db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1587 : W := mkw 0xabd3ebfa03361b60 0xed5e9f5fd019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1588 : W := mkw 0x4bbec0006eec0001 0x225df60003776000 0x5bffe000effe001c 0x1adfff00077ff000

def z1589 : W := mkw 0x40080001b1d1fec6 0x020040000d8e8ff6 0x60000000f0f1fffb 0xe300000007878fff

def z1590 : W := mkw 0x40ae400022e40000 0x0205720001172000 0x47ffe0001ffe001c 0x1a3fff0000fff000

def z1591 : W := mkw 0x95f7d75600000000 0xfcafbebab0000000 0x05ff070700000000 0x002ff83838000000

def z1592 : W := mkw 0x4009011120d048c4 0x0200480889068246 0xe407071810f038fa 0xbf203838c08781c7

def z1593 : W := mkw 0x200800016baed7a8 0x010040000b5d76bd 0x60000000ef8fc7f7 0x63000000077c7e3f

def z1594 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0xe4070718f0f1f8fb 0xbf203838c7878fc7

def z1595 : W := mkw 0x9ff7fffe00112844 0xfcffbffff0008942 0x9fffffff00003800 0x9cfffffff80001c0

def z1596 : W := mkw 0xaad3ebfa4b3e9f68 0x0d569f5fd259f4fb 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1597 : W := mkw 0x5f3c8000fcc80000 0x02f9e40007e64000 0x5fffe000fffe001c 0x1affff0007fff000

def z1598 : W := mkw 0x0001011000000000 0x0000080880000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z1599 : W := mkw 0x9f653ffe00000000 0xdcfb29fff0000000 0x9fff1fff00000000 0x1cfff8fff8000000

def z1600 : W := mkw 0xa0cb637923b65be0 0x05065b1bc91db2df 0xe7c7e7f8ffffffff 0xff3e3f3fc7ffffff

def z1601 : W := mkw 0x55a7551496640001 0x32ad3aa8a4b32000 0x9dff1f1f17700008 0x1ceff8f8f8bb8000

def z1602 : W := mkw 0x00082029208241a0 0x000041014904120d 0xe200e0f8e88fc7f7 0x7f100707c7447e3f

def z1603 : W := mkw 0x0008000120804080 0x0000400009040204 0x00000000e001c001 0x0000000007000e00

def z1604 : W := mkw 0x8bd2eaea00000000 0xec5e975750000000 0x03f8e0ff00000000 0x081fc707f8000000

def z1605 : W := mkw 0x00349c8600000000 0xf801a4e430000000 0x0038180700000000 0x0001c0c038000000

def z1606 : W := mkw 0xb5f7f77e03361b60 0xfdafbfbbf019b0db 0xe7ffe7ff1ffe3ffe 0xff3fff3ff8fff1ff

def z1607 : W := mkw 0xbfe77ffc03361b60 0x55ff3bffe019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1608 : W := mkw 0x5fbed400feed2001 0x22fdf6a007f76900 0x5fffe700fffe381c 0x9affff3807fff1c0

def z1609 : W := mkw 0x0a50aaea01001200 0x0852855750080090 0xfff8ffff1f003f02 0xdfffc7fff8f801f8

def z1610 : W := mkw 0x1f349c864c080001 0xf8f9a4e432604000 0x1838180700000000 0x00c1c0c038000000

def z1611 : W := mkw 0x9ff7fffe022c0001 0xfcffbffff0116000 0x9fffffff000e0004 0x1cfffffff8007000

def z1612 : W := mkw 0x9ff7fffedc01a402 0xfcffbffff6e00d20 0xfffffffff001f803 0x9fffffffff800fc0

def z1613 : W := mkw 0x4082400096640001 0x0204120004b32000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z1614 : W := mkw 0x1f50beea95013202 0x48fa85f754a80990 0x9ff8ffff17003800 0x9cffc7fff8b801c0

def z1615 : W := mkw 0x1f081c81fc8be5aa 0x40f840e40fe45f2d 0x78001800e88fc7f7 0x63c000c007447e3f

def z1616 : W := mkw 0x8bf7ebfe4d009602 0xfc5fbf5ff26804b0 0x03ffe0ff0f000700 0x481fff07f8780038

def z1617 : W := mkw 0xbfe77ffcdf37bf62 0x55ff3bffe6f9bdfb 0xffffffffffffffff 0xffffffffffffffff

def z1618 : W := mkw 0xffcb7ff9fff7ffe6 0x47fe5bffcfffbfff 0xffc7fff8ffffffff 0xfffe3fffc7ffffff

def z1619 : W := mkw 0x5f481ec1fdc1f686 0x42fa40f60fee0fb4 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1620 : W := mkw 0x14081401b0816080 0x00a040a00d840b04 0xfc001f00f081f8f3 0xb7e000f807840fc7

def z1621 : W := mkw 0xd5ef5755b0d168c4 0xf6af7abaad868b46 0x65c70700f0f1f8fb 0xa32e383807878fc7

def z1622 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0xe200e0f8e88fc7f7 0x7f100707c7447e3f

def z1623 : W := mkw 0x1fb6fcae00000000 0xf8fdb7e570000000 0x9ffff8ff00000000 0x1cffffc7f8000000

def z1624 : W := mkw 0xf4e7777c93753a44 0x17a73bbbe49ba9d2 0x9fffffff17703808 0x9cfffffff8bb81c0

def z1625 : W := mkw 0x0a1888836888c488 0x0850c4441b444624 0x00000000e001c001 0x0000000007000e00

def z1626 : W := mkw 0x0025151400000000 0x100128a8a0000000 0x803f1f1f00000000 0x0c01f8f8f8000000

def z1627 : W := mkw 0xb5e7575497353a42 0xf5af3abaa4b9a9d2 0x05c7070017703808 0x802e383800bb81c0

def z1628 : W := mkw 0xa04123790112dfe8 0x0502091bc80896ff 0xa00007f80001ffe3 0xe500003fc0000fff

def z1629 : W := mkw 0x1f359d9600000000 0xf8f9acecb0000000 0x183f181f00000000 0x08c1f8c0f8000000

def z1630 : W := mkw 0x1f58beebfd8bf7aa 0x48fac5f75fec5fbd 0xffc0ffe0ff8ffff7 0xf7fe07ff07fc7fff

def z1631 : W := mkw 0xa0412bf801129f60 0x0502095fc00894fb 0xa0001ff80001ffe3 0xe50000ffc0000fff

def z1632 : W := mkw 0x9ff7fffedd001200 0xfcffbffff6e80090 0xffffffffff003f02 0xdffffffffff801f8

def z1633 : W := mkw 0x542c1405b0d168c4 0x12a160a02d868b46 0x60000000f0f1f8fb 0xa300000007878fc7

def z1634 : W := mkw 0x1f349c86dd01b602 0xf8f9a4e436e80db0 0x78381807ff01ff03 0xc3c1c0c03ff80ff8

def z1635 : W := mkw 0x1fb6dc8600000000 0xf8fdb6e430000000 0x1dff180700000000 0x00eff8c038000000

def z1636 : W := mkw 0x000828ab2082c5a8 0x080041455904162d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z1637 : W := mkw 0x55a6400096640001 0x22ad320004b32000 0x07c7e0001f7e000c 0x003e3f0000fbf000

def z1638 : W := mkw 0x94b7f53e00000000 0xbca5bfa9f0000000 0x183ff81f00000000 0x08c1ffc0f8000000

def z1639 : W := mkw 0xa041237801121b60 0x0502091bc00890db 0x00000718000038e0 0xa0000038c00001c7

def z1640 : W := mkw 0x1435951600000000 0xb8a1aca8b0000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z1641 : W := mkw 0xdff7fffe95513a46 0xfeffbffff4aa89d2 0x9fffffff17703808 0x9cfffffff8bb81c0

def z1642 : W := mkw 0x00080001689acde8 0x000040000b44d66f 0x60000000f8ffffff 0xe300000007c7ffff

def z1643 : W := mkw 0xa0b7e13e02260120 0xbd05bf09f0113009 0x003fe01f000e0004 0x0801ff00f8007000

def z1644 : W := mkw 0x1f9ac000feac0000 0x00fcd60007f56000 0x5fffe000fffe001c 0x1affff0007fff000

def z1645 : W := mkw 0xbff7fffe97353a42 0xfdffbffff4b9a9d2 0x9fffffff17703808 0x9cfffffff8bb81c0

def z1646 : W := mkw 0x1ff7dfd4dd01b602 0x70ffbefea6e80db0 0xffffffffff01ff03 0xdffffffffff80ff8

def z1647 : W := mkw 0xbff7fffe03361b60 0xfdffbffff019b0db 0x9fffffff17fe38fc 0xbcfffffff8bff1c7

def z1648 : W := mkw 0x00080001688ac5a8 0x000040000b44562d 0xf8001800e88fc7f7 0x77c000c007447e3f

def z1649 : W := mkw 0x0025011400100840 0x10012808a0008042 0xe43f071f10f038fa 0xbf21f838f88781c7

def z1650 : W := mkw 0x5f481ec1b0d168c4 0x42fa40f60d868b46 0xffc01fe0f0f1f8fb 0xb7fe00ff07878fc7

def z1651 : W := mkw 0x9ff7fffe95013202 0xfcffbffff4a80990 0xffffffff1f003f02 0xdffffffff8f801f8

def z1652 : W := mkw 0x0a10800000000000 0x0050840000000000 0x9a38f81f00000000 0x1cd1c7c0f8000000

def z1653 : W := mkw 0x55a6400096640001 0x22ad320004b32000 0x05c7e00017fe001c 0x082e3f0000bff000

def z1654 : W := mkw 0x1f34a8aa00000000 0x28f9a54550000000 0x9a38f8ff00000000 0x1cd1c7c7f8000000

def z1655 : W := mkw 0x4a080881f8d1ecc4 0x025040440fc68f66 0xfa0018e0f8f1fffb 0xf7d000c707c78fff

def z1656 : W := mkw 0x40080001b0d168c4 0x020040000d868b46 0xe4000700f0f1f8fb 0xb720003807878fc7

def z1657 : W := mkw 0x1424140400000000 0x10a120a020000000 0x9838181f00000000 0x1cc1c0c0f8000000

def z1658 : W := mkw 0x9ff6feee00000000 0xfcffb7f770000000 0x9ff8ffe700000000 0x14ffc7ff38000000

def z1659 : W := mkw 0x15a6400002240000 0x20ad320000112000 0x47c7e0001ffe001c 0x1a3e3f0000fff000

def z1660 : W := mkw 0x0a188001688ac5a8 0x0050c4000b44562d 0x6200e000e88fc7f7 0x6310070007447e3f

def z1661 : W := mkw 0x5425151490512844 0x12a128a8a4828942 0x1c3f1f0710703808 0x80e1f8f8388381c0

def z1662 : W := mkw 0x1f401ec0dd01b602 0x40fa00f606e80db0 0xffc01ff8ff81fff3 0xfffe00ffc7fc0fff

def z1663 : W := mkw 0x0a35a9be00000000 0x1851ad4df0000000 0x9a3ff8ff00000000 0x1cd1ffc7f8000000

def z1664 : W := mkw 0xe08b6139b2f769e4 0x07045b09cd97bb4f 0x6007e018f0fff8ff 0xab003f00c787ffc7

def z1665 : W := mkw 0x0b18a8ab6c8ac5a9 0x2858c5455b64562d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z1666 : W := mkw 0x9ff7fffe4d0a972a 0xfcffbffff26854b9 0x9fffffff0f0e0704 0x5cfffffff8787038

def z1667 : W := mkw 0x1f349c8648008400 0xf8f9a4e432400420 0x18381807e001c001 0x00c1c0c03f000e00

def z1668 : W := mkw 0x94b7e13e00000000 0xbca5bf09f0000000 0x1c3fe01f00000000 0x18e1ff00f8000000

def z1669 : W := mkw 0x1f080001fc8ac5a8 0x00f840000fe4562d 0x7fc00000ff8fc7f7 0x73fe000007fc7e3f

def z1670 : W := mkw 0xaadbebfb6bbedfe8 0x0d56df5fdb5df6ff 0xe7c7e7f8ffffffff 0xff3e3f3fc7ffffff

def z1671 : W := mkw 0xdff7fffe90400000 0xfeffbffff4820000 0x9fffffff10700008 0x1cfffffff8838000

def z1672 : W := mkw 0x5f359d9690512844 0xfaf9acecb4828942 0x1c3f1f0710703808 0x80e1f8f8388381c0

def z1673 : W := mkw 0x00080001209168c4 0x0000400009048b46 0x60000000e081f8f3 0xa300000007040fc7

def z1674 : W := mkw 0xa08b61396abecde8 0x05045b09cb55f66f 0x6007e018e8ffc7ff 0x6b003f00c747fe3f

def z1675 : W := mkw 0x00480241698ad7a8 0x000240120b4c56bd 0xe7c007e0ff8ffff7 0xf73e003f07fc7fff

def z1676 : W := mkw 0x94653ffe9101b602 0xdca329fff4880db0 0xfc3f1ffff001ff03 0xdfe1f8ffff800ff8

def z1677 : W := mkw 0x1fbec0006aac0000 0x20fdf60003556000 0x5fffe000fffe001c 0x1affff0007fff000

def z1678 : W := mkw 0x000800016888c488 0x000040000b444624 0x60000000e801c703 0x4300000007400e38

def z1679 : W := mkw 0xa0d3e37a03361b60 0x0d069f1bd019b0db 0xe7ffe7ff1ffe3ffe 0xff3fff3ff8fff1ff

def z1680 : W := mkw 0x9fb7f53e00000000 0xbcfdbfa9f0000000 0x9fffff1f00000000 0x1cfffff8f8000000

def z1681 : W := mkw 0xaab7e9be02360960 0xbd55bf4df011b04b 0xfa3ff8ff08fe07fe 0x7fd1ffc7f847f03f

def z1682 : W := mkw 0x00080001209048c0 0x0000400009048246 0x60000000f0f1f8fb 0xa300000007878fc7

def z1683 : W := mkw 0x1424140490012000 0x10a120a024800900 0x18381807e001c001 0x00c1c0c03f000e00

def z1684 : W := mkw 0x80b7fdbe00000000 0xfc05bfedf0000000 0x003ff81f00000000 0x0801ffc0f8000000

def z1685 : W := mkw 0x9ff7fffe480a8528 0xfcffbffff2405429 0xffffffff088e07f6 0x7ffffffff844703f

def z1686 : W := mkw 0xbff7fffe03241200 0xfdffbffff0192090 0x9fffffff07000000 0x1cfffffff8380000

def z1687 : W := mkw 0x9f75bffe00000000 0xfcfbadfff0000000 0x9ff81fff00000000 0x14ffc0fff8000000

def z1688 : W := mkw 0x5fbedc85feede487 0x72fdf6e42ff76f24 0x5ffff807ffffc01d 0x1affffc03ffffe00

def z1689 : W := mkw 0xbfb7fdbe02360960 0xfdfdbfedf011b04b 0x183ff81f00fe00fc 0x28c1ffc0f807f007

def z1690 : W := mkw 0x9ff7dfd600000000 0xfcffbefeb0000000 0x9fff1fe700000000 0x14fff8ff38000000

def z1691 : W := mkw 0x80f7f77e00000000 0xfc07bfbbf0000000 0x003fe71f00000000 0x0801ff38f8000000

def z1692 : W := mkw 0x0000000000000000 0x0000000000000000 0xf838181f008000f2 0x3fc1c0c0f8040007

def z1693 : W := mkw 0x9ff7fffe4901b602 0xfcffbffff2480db0 0xffffffffe801ff03 0xdfffffffff400ff8

def z1694 : W := mkw 0x1ff7dfd400000000 0x70ffbefea0000000 0x9fffffff00000000 0x1cfffffff8000000

def z1695 : W := mkw 0x1fb6c88200000000 0x28fdb64410000000 0x1ffff80700000000 0x18ffffc038000000

def z1696 : W := mkw 0x9ff7fffe90012000 0xfcffbffff4800900 0x9fffffffe001c001 0x1cffffffff000e00

def z1697 : W := mkw 0x5fae4000fee40000 0x02fd720007f72000 0x5fffe000fffe001c 0x1affff0007fff000

def z1698 : W := mkw 0x1425151490012000 0x10a128a8a4800900 0x9c3f1f1fe001c001 0x1ce1f8f8ff000e00

def z1699 : W := mkw 0xb4e7575403341a40 0x15a73abaa019a0d2 0x9dff1f1f17703808 0x9ceff8f8f8bb81c0

def z1700 : W := mkw 0x0a10a8aa00000000 0x0850854550000000 0xfa38f8ffe001c003 0x1fd1c7c7ff000e00

def z1701 : W := mkw 0x40080001b0d369e4 0x020040000d869b4f 0x60000000f8ffffff 0xe300000007c7ffff

def z1702 : W := mkw 0x1f001c80dc01a400 0x00f800e406e00d20 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1703 : W := mkw 0x008a400122a44080 0x0004520009152204 0xfffff81fffffc0ff 0x3fffffc0fffffe07

def z1704 : W := mkw 0xbff7fffe03341a40 0xfdffbffff019a0d2 0xdfffffff1ffe381c 0x9efffffff8fff1c0

def z1705 : W := mkw 0x95f7f77e95013202 0xfcafbfbbf4a80990 0x05ffe71f17003800 0x882fff38f8b801c0

def z1706 : W := mkw 0xbff7fffe01121b60 0xfdffbffff00890db 0xffffffff088e3ff6 0xfffffffff84471ff

def z1707 : W := mkw 0x40080001fcc8c489 0x020040000fe64624 0x00000000e001c001 0x0000000007000e00

def z1708 : W := mkw 0x0b34888600000000 0xf859a44430000000 0x0038000700000000 0x0001c00038000000

def z1709 : W := mkw 0x94e7777c91013200 0x14a73bbbe4880990 0xffffffffff01ff03 0xdffffffffff80ff8

def z1710 : W := mkw 0x0a10a02a00000000 0x0850850150000000 0x1a38e01f00000000 0x18d1c700f8000000

def z1711 : W := mkw 0x1e359d9600000000 0x18f1acecb0000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z1712 : W := mkw 0x1f349c860001a402 0xf8f9a4e430000d20 0x183818070001c001 0x00c1c0c038000e00

def z1713 : W := mkw 0xb4f7f77e03361b60 0xbda7bfbbf019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1714 : W := mkw 0x0a080881688ac5a8 0x005040440b44562d 0x78001800e88fc7f7 0x63c000c007447e3f

def z1715 : W := mkw 0x0001011000100840 0x0000080880008042 0xfc3f1f1f10f038fa 0xbfe1f8f8f88781c7

def z1716 : W := mkw 0x2008000122be49e8 0x010040000915f24f 0x0000000000fe00fc 0x200000000007f007

def z1717 : W := mkw 0xaad3ebfa4b2e9728 0x0d569f5fd25974b9 0x9fffffff0f0e0704 0x5cfffffff8787038

def z1718 : W := mkw 0xb4e77ffe03361b60 0xdda73bfff019b0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1719 : W := mkw 0x1f509ec0dd09b602 0x40fa84f606e84db0 0xffc0ffe0ff0fff07 0xd7fe07ff07f87ff8

def z1720 : W := mkw 0x0a0808816880c480 0x005040440b440624 0xfa0018e0e881c7f3 0x77d000c707440e3f

def z1721 : W := mkw 0x95b7e13e00000000 0xbcadbf09f0000000 0x05ffe01f00000000 0x082fff00f8000000

def z1722 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0xb838f8ffe08fc7f7 0x6dc1c7c7ff047e3f

def z1723 : W := mkw 0x2a10a8aa03361b60 0x095085455019b0db 0xfa38f8ff1ffe3ffe 0xffd1c7c7f8fff1ff

def z1724 : W := mkw 0x0025011400000000 0x10012808a0000000 0x983f181f00000000 0x1cc1f8c0f8000000

def z1725 : W := mkw 0x0b9ac0016eaec5a9 0x205cd6000b75762d 0x63c0e000ef8fc7f7 0x631e0700077c7e3f

def z1726 : W := mkw 0xf5e7575497753a45 0x37af3abaa4bba9d2 0x05c7070017703808 0x802e383800bb81c0

def z1727 : W := mkw 0x80413ffe00000000 0xdc0209fff0000000 0x98381fff00000000 0x1cc1c0fff8000000

def z1728 : W := mkw 0xb441377891133b60 0x05a209bbc48899db 0xfc001ff8f001ffe3 0xf7e000ffc7800fff

def z1729 : W := mkw 0x0018a02b208a41a8 0x0800c5015904520d 0xfa38f8ffe88fc7f7 0x7fd1c7c7ff447e3f

def z1730 : W := mkw 0x55481641b5d17ac6 0x42aa40b20dae8bd6 0x65c00700f7f1f8fb 0xa32e003807bf8fc7

def z1731 : W := mkw 0x20080001ffbfffea 0x010040000ffdffff 0x60000000ffffffff 0xe300000007ffffff

def z1732 : W := mkw 0x40080001feed6085 0x020040000ff76b04 0x40000000ffffc01d 0x0200000007fffe00

def z1733 : W := mkw 0x5fbec880feec8401 0x22fdf64407f76420 0x5ffff800ffffc01d 0x1affffc007fffe00

def z1734 : W := mkw 0x1ff6feeadd01b602 0x68ffb7f756e80db0 0xffffffffff01ff03 0xdffffffffff80ff8

def z1735 : W := mkw 0x14091511b09168c0 0x00a048a88d848b46 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z1736 : W := mkw 0xb4e7777c93373b60 0x15a73bbbe499b9db 0xffffffffffffffff 0xffffffffffffffff

def z1737 : W := mkw 0xa0a7613c02360960 0x15053b09e011b04b 0x003fe01f00fe00fc 0x2801ff00f807f007

def z1738 : W := mkw 0x80b7e13e00000000 0xbc05bf09f0000000 0x983ff81f00000000 0x1cc1ffc0f8000000

def z1739 : W := mkw 0x1f349c86dc000000 0xf8f9a4e436e00000 0x5ff81807ff000000 0x12ffc0c03ff80000

def z1740 : W := mkw 0xf4cb7779b3f77be4 0x07a65bbbcd9fbbdf 0xffc7fff8ffffffff 0xfffe3fffc7ffffff

def z1741 : W := mkw 0x1fb6d40400000000 0x30fdb6a020000000 0x1ffff80700000000 0x18ffffc038000000

def z1742 : W := mkw 0x0b58aaebfd8bf7aa 0x485ac5575fec5fbd 0x63c0e0e0ff8ffff7 0xe31e070707fc7fff

def z1743 : W := mkw 0x1f34bcae00000000 0xf8f9a5e570000000 0x1a38f8e700000000 0x00d1c7c738000000

def z1744 : W := mkw 0xa0cb637923be5be8 0x05065b1bc91df2df 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z1745 : W := mkw 0x41bec00026ec0001 0x220df60001376000 0x01ffe00007fe001c 0x080fff00003ff000

def z1746 : W := mkw 0x0a18a8ab688ac5a8 0x0850c5455b44562d 0x0200e0e0088e07f4 0x601007070044703f

def z1747 : W := mkw 0x0010a02a00000000 0x0800850150000000 0x9838f81f00000000 0x1cc1c7c0f8000000

def z1748 : W := mkw 0x1482400092240000 0x00a4120004912000 0x5fc7e000fffe001c 0x1afe3f0007fff000

def z1749 : W := mkw 0x54081401b0c16084 0x02a040a00d860b04 0xfc001f00f001f803 0x97e000f807800fc0

def z1750 : W := mkw 0xa0cb6379ffbfffea 0x05065b1bcffdffff 0xe7c7e7f8ffffffff 0xff3e3f3fc7ffffff

def z1751 : W := mkw 0x60080001ffff7be5 0x030040000ffffbdf 0x60000000ffffffff 0xe300000007ffffff

def z1752 : W := mkw 0x1f50beea01021320 0x48fa85f750081099 0xfff8ffff1f8e3ff6 0xffffc7fff8fc71ff

def z1753 : W := mkw 0xbff7fffe02360960 0xfdffbffff011b04b 0xffffffff10fe38fe 0xbffffffff887f1c7

def z1754 : W := mkw 0xaadaeaeb6bbedfe8 0x0d56d7575b5df6ff 0x63c0e0e0ffffffff 0xe31e070707ffffff

def z1755 : W := mkw 0x95f7fffe00000000 0xfcafbffff0000000 0x85ffffff00000000 0x0c2ffffff8000000

def z1756 : W := mkw 0x5f481ec1fddbffee 0x42fa40f60feedfff 0xffc01fe0ffffffff 0xf7fe00ff07ffffff

def z1757 : W := mkw 0x9ff7fffe48028520 0xfcffbffff2401429 0xffffffffe88fc7f7 0x7fffffffff447e3f

def z1758 : W := mkw 0x40080001b0d168c4 0x020040000d868b46 0x64070000f0f1f8fb 0xbb20380007878fc7

def z1759 : W := mkw 0x8ab7e9be48008400 0xbc55bf4df2400420 0xfa3ff8ffe801c703 0x5fd1ffc7ff400e38

def z1760 : W := mkw 0x1f35bdbe00000000 0xf8f9adedf0000000 0x9e3fffff00000000 0x1cf1fffff8000000

def z1761 : W := mkw 0xbff7fffe03361b60 0xfdffbffff019b0db 0xbfffffff17703fea 0xfdfffffff8bb81ff

def z1762 : W := mkw 0x009ac00022ac0000 0x0004d60001156000 0x47ffe0001ffe001c 0x1a3fff0000fff000

def z1763 : W := mkw 0x9fb7fdbe00000000 0xfcfdbfedf0000000 0x9a3ff8ff00000000 0x1cd1ffc7f8000000

def z1764 : W := mkw 0x80a7411400000000 0xb4053a08a0000000 0x003f001f00000000 0x0801f800f8000000

def z1765 : W := mkw 0x5f3c9c83fcc9e48b 0x6af9e4e41fe64f24 0x18381807e001c001 0x00c1c0c03f000e00

def z1766 : W := mkw 0x556d1755fdd1fec6 0x52ab68baafee8ff6 0x65c70700fff1fffb 0xe32e383807ff8fff

def z1767 : W := mkw 0x54bec000b2ec0001 0x22a5f60005976000 0x5fffe000fffe001c 0x1affff0007fff000

def z1768 : W := mkw 0x1f483ee9fd8bf7aa 0x40fa41f74fec5fbd 0xffc0fff8ff8ffff7 0xfffe07ffc7fc7fff

def z1769 : W := mkw 0xbff7dfd603341a40 0xfdffbefeb019a0d2 0x1dff1f0717703808 0x80eff8f838bb81c0

def z1770 : W := mkw 0xb4e7777c03261320 0x15a73bbbe0193099 0x9fffffff0f0e0704 0x5cfffffff8787038

def z1771 : W := mkw 0x00091515209168c4 0x100048a8a9048b46 0xfc3f1f1ff0f1f8fb 0xbfe1f8f8ff878fc7

def z1772 : W := mkw 0x0b50aaea4d009602 0x485a8557526804b0 0x9bf8f8ff0f000700 0x5cdfc7c7f8780038

def z1773 : W := mkw 0x0a0828a9688ac5a8 0x005041454b44562d 0xfa00f8f8e88fc7f7 0x7fd007c7c7447e3f

def z1774 : W := mkw 0x0a0808816888c488 0x005040440b444624 0x18001800e001c001 0x00c000c007000e00

def z1775 : W := mkw 0x542d1515b0d168c4 0x12a168a8ad868b46 0xfe3f1ffff8f1fffb 0xfff1f8ffffc78fff

def z1776 : W := mkw 0x9ff7fffe00100840 0xfcffbffff0008042 0xbfffffff000038e2 0xbdfffffff80001c7

def z1777 : W := mkw 0x1425353c00020120 0x10a129a9e0001009 0xfe3fffff088e07f6 0x7ff1fffff844703f

def z1778 : W := mkw 0xe0cb6379fbffffec 0x07065b1bcfdfffff 0xe7c7e7f8ffffffff 0xff3e3f3fc7ffffff

def z1779 : W := mkw 0x00080001698ad7a8 0x000040000b4c56bd 0x60000000ff8ffff7 0xe300000007fc7fff

def z1780 : W := mkw 0x9fe75fd4dd01b602 0xf4ff3afea6e80db0 0xffff1fffff01ff03 0xdffff8fffff80ff8

def z1781 : W := mkw 0xaa51bffe01121b60 0xdd528dfff00890db 0xfa38ffff088e3ff6 0xffd1c7fff84471ff

def z1782 : W := mkw 0x9ff7fffe00012000 0xfcffbffff0000900 0xbfffffff0001f803 0x9dfffffff8000fc0

def z1783 : W := mkw 0xabd2eaea4f2e972a 0x4d5e9757527974b9 0x03c0e0e00f0e0704 0x401e070700787038

def z1784 : W := mkw 0x00080001208a41a8 0x000040000904520d 0x60000000e08fc0f7 0x2300000007047e07

def z1785 : W := mkw 0x9f51bffe00000000 0xdcfa8dfff0000000 0x9ff8ffff00000000 0x1cffc7fff8000000

def z1786 : W := mkw 0x40080001f8c9e48c 0x020040000fc64f24 0x00000000e001c001 0x0000000007000e00

def z1787 : W := mkw 0x1425151400000000 0x10a128a8a0000000 0xfc3f1f1fe001c003 0x1fe1f8f8ff000e00

def z1788 : W := mkw 0x40080001f8cac5a8 0x020040000fc6562d 0x60000000f8ffc7ff 0x6300000007c7fe3f

def z1789 : W := mkw 0x00080001fc89e48a 0x000040000fe44f24 0x00000000e001c001 0x0000000007000e00

def z1790 : W := mkw 0x5fbed405feed6085 0x32fdf6a02ff76b04 0xfffff81fffffc0ff 0x3fffffc0fffffe07

def z1791 : W := mkw 0x00c3435003341a40 0x00061a1a8019a0d2 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z1792 : W := mkw 0x1f509ec2dd01b602 0xe8fa84f616e80db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1793 : W := mkw 0x00b6e02a00000000 0x2805b70150000000 0x003fe01f00000000 0x0801ff00f8000000

def z1794 : W := mkw 0x1ff6feea00000000 0x68ffb7f750000000 0x9fffffff00000000 0x1cfffffff8000000

def z1795 : W := mkw 0x9ff7fffedd01b602 0xfcffbffff6e80db0 0x9fffffff1f003f00 0xdcfffffff8f801f8

def z1796 : W := mkw 0x1f481ec1fd81f682 0x40fa40f60fec0fb4 0xffc01fe0ff81fff3 0xf7fe00ff07fc0fff

def z1797 : W := mkw 0x9ff6feee00000000 0xfcffb7f770000000 0x9bf8f8ff00000000 0x1cdfc7c7f8000000

def z1798 : W := mkw 0xdff7fffedf65b603 0xfeffbffff6fb2db0 0xffffffffff71ff0b 0xdffffffffffb8ff8

def z1799 : W := mkw 0x0008000120804080 0x0000400009040204 0xe0000018e081c0f3 0x3f000000c7040e07

def z1800 : W := mkw 0x40092139f8dbedec 0x02004909cfc6df6f 0xe607e7f8f8ffffff 0xff303f3fc7c7ffff

def z1801 : W := mkw 0x40080001feee41a9 0x020040000ff7720d 0x40000000fffe00fc 0x2200000007fff007

def z1802 : W := mkw 0xa0bfe13f22be49e8 0xbd05ff09f915f24f 0x003fe01f00fe00fc 0x2801ff00f807f007

def z1803 : W := mkw 0x5fbedc80feeda403 0x62fdf6e407f76d20 0xffffff00fffff81f 0x9ffffff807ffffc0

def z1804 : W := mkw 0x0010a02a00020120 0x0800850150001009 0x0038e01f008e00f4 0x2801c700f8047007

def z1805 : W := mkw 0x0a00088000000000 0x0050004400000000 0x9a3818ff00000000 0x1cd1c0c7f8000000

def z1806 : W := mkw 0x5f3c9c87fcc9e48e 0x5af9e4e43fe64f24 0x18381807e001c001 0x00c1c0c03f000e00

def z1807 : W := mkw 0x8ab7e9be00000000 0xbc55bf4df0000000 0x023fe0ff00000000 0x0811ff07f8000000

def z1808 : W := mkw 0xd5b7e13e96640001 0xbeadbf09f4b32000 0x05ffe01f17700008 0x082fff00f8bb8000

def z1809 : W := mkw 0x80c3637800000000 0x04061b1bc0000000 0x9fffffff00000000 0x1cfffffff8000000

def z1810 : W := mkw 0x80f7e37e00000000 0xbc07bf1bf0000000 0x803fe7ff00000000 0x0c01ff3ff8000000

def z1811 : W := mkw 0x1f34888200000000 0x28f9a44410000000 0x1838180700000000 0x00c1c0c038000000

def z1812 : W := mkw 0x1f349c8600000000 0xf8f9a4e430000000 0x1a38f80700000000 0x18d1c7c038000000

def z1813 : W := mkw 0x1f081c81fc89e48a 0x40f840e40fe44f24 0x18001800e001c001 0x00c000c007000e00

def z1814 : W := mkw 0x0a10a8aa48080000 0x0850854552404000 0x9a38f8ff080e0004 0x1cd1c7c7f8407000

def z1815 : W := mkw 0x5425151490400000 0x12a128a8a4820000 0x9c3f1f1f10700008 0x1ce1f8f8f8838000

def z1816 : W := mkw 0x40080001b0c04080 0x020040000d860204 0x60000000f0f1c0fb 0x2300000007878e07

def z1817 : W := mkw 0x0a10a8aa00000000 0x0850854550000000 0xfa38f8ff08000702 0x5fd1c7c7f8400038

def z1818 : W := mkw 0xdff7fffe96752845 0xfeffbffff4b3a942 0x9fffffff17703808 0x9cfffffff8bb81c0

def z1819 : W := mkw 0x00080001b0816080 0x000040000d840b04 0x60000000f081f8f3 0xa300000007840fc7

def z1820 : W := mkw 0xbff7fffe4f3e1b61 0xfdffbffff279f0db 0xffffffff1ffe3ffe 0xfffffffff8fff1ff

def z1821 : W := mkw 0x5fbedc87feede48d 0x3afdf6e43ff76f24 0x5ffff807ffffc01d 0x1affffc03ffffe00

def z1822 : W := mkw 0x9ff7fffedd013202 0xfcffbffff6e80990 0xdfffffffff003800 0x9efffffffff801c0

def z1823 : W := mkw 0x9ff7fffe94012002 0xfcffbffff4a00900 0x9fffffff00000000 0x1cfffffff8000000

def z1824 : W := mkw 0x0a10a8aa00000000 0x0850854550000000 0x1a38f8e700000000 0x00d1c7c738000000

def z1825 : W := mkw 0x14251d9600000000 0xd8a128ecb0000000 0x9c3f1f1f00000000 0x1ce1f8f8f8000000

def z1826 : W := mkw 0x4025011400500844 0x12012808a0028042 0x003f001f00700008 0x0801f800f8038000

def z1827 : W := mkw 0x9fe77ffc00000000 0x54ff3bffe0000000 0x9fffffff00000000 0x1cfffffff8000000

def z1828 : W := mkw 0x00090111209048c0 0x0000480889048246 0xe4070718f0f1f8fb 0xbf203838c7878fc7

def z1829 : W := mkw 0xbff7fffe03341a40 0xfdffbffff019a0d2 0xffffffff1f703f0a 0xdffffffff8fb81f8

def z1830 : W := mkw 0x0a10a8aa00000000 0x0850854550000000 0x1838f81f00000000 0x08c1c7c0f8000000

def z1831 : W := mkw 0xa0412bf801129f62 0x4502095fc00894fb 0xa00007f800003fe2 0xe500003fc00001ff

def z1832 : W := mkw 0x0a11bdbe00000000 0x18508dedf0000000 0x9a38ffff00000000 0x1cd1c7fff8000000

def z1833 : W := mkw 0x9f35bdbe00000000 0xfcf9adedf0000000 0x1838181f00000000 0x00c1c0c0f8000000

def z1834 : W := mkw 0x80f7ebfe00000000 0xfc07bf5ff0000000 0x003fe0ff00000000 0x0801ff07f8000000

def z1835 : W := mkw 0x9fb7dd9600000000 0xfcfdbeecb0000000 0x183f180700000000 0x00c1f8c038000000

def z1836 : W := mkw 0x1540164095013202 0x40aa00b204a80990 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1837 : W := mkw 0x0b480ac16d8ad7aa 0x405a40560b6c56bd 0x63c000e0ef8fc7f7 0x631e0007077c7e3f

def z1838 : W := mkw 0xb4b7f53e02360960 0xbda5bfa9f011b04b 0xfc3fff1f10fe38fe 0xbfe1fff8f887f1c7

def z1839 : W := mkw 0x9ff7f77e00000000 0xfcffbfbbf0000000 0x1fffe71f00000000 0x18ffff38f8000000

def z1840 : W := mkw 0xf46d377db1d37be4 0x17a369bbed8e9bdf 0xb8381fffe001ffe3 0xe5c1c0ffff000fff

def z1841 : W := mkw 0x1fb7fdbe00000000 0x38fdbfedf0000000 0x9fffffff00000000 0x1cfffffff8000000

def z1842 : W := mkw 0x9ff6eaea00000000 0xecffb75750000000 0x9ffff8ff00000000 0x1cffffc7f8000000

def z1843 : W := mkw 0x1fb7d5144e2c0001 0x30fdbea8a2716000 0x9fffff1f0f0e0004 0x1cfffff8f8787000

def z1844 : W := mkw 0x5f7d9fd7fdd1fec6 0xfafbecfebfee8ff6 0xffff1ffffff1fffb 0xfffff8ffffff8fff

def z1845 : W := mkw 0x9ff7fffe0101b602 0xfcffbffff0080db0 0xffffffff1f01ff03 0xdffffffff8f80ff8

def z1846 : W := mkw 0x94b7f53e90012000 0xbca5bfa9f4800900 0xfc3fff1ff001f803 0x9fe1fff8ff800fc0

def z1847 : W := mkw 0x40bec00022ec0001 0x2205f60001176000 0x03ffe0000ffe001c 0x081fff00007ff000

def z1848 : W := mkw 0x5f651fd4dd51be46 0x52fb28fea6ea8df2 0xffff1fffff71ff0b 0xdffff8fffffb8ff8

def z1849 : W := mkw 0x1f749ec600000000 0xf8fba4f630000000 0x1bf818e700000000 0x00dfc0c738000000

def z1850 : W := mkw 0x9ff7fffe01021320 0xfcffbffff0081099 0xffffffff1f8e3ff6 0xfffffffff8fc71ff

def z1851 : W := mkw 0x1f82400002240000 0x00fc120000112000 0x5fc7e0001ffe001c 0x1afe3f0000fff000

def z1852 : W := mkw 0x0a401ec04901b602 0x405200f602480db0 0xffc01fe0ff01ff03 0xd7fe00ff07f80ff8

def z1853 : W := mkw 0x1fb6e02a00000000 0x28fdb70150000000 0x1fffe01f00000000 0x18ffff00f8000000

def z1854 : W := mkw 0x00481ec1698bf7aa 0x400240f60b4c5fbd 0xe0001fe0e88ffff7 0xe70000ff07447fff

def z1855 : W := mkw 0xf4ef5755b3f77be4 0x17a77abaad9fbbdf 0x65c70700ffffffff 0xe32e383807ffffff

def z1856 : W := mkw 0xa0b7e13e03361b60 0xbd05bf09f019b0db 0x603fe01f1ffe3ffe 0xeb01ff00f8fff1ff

def z1857 : W := mkw 0x0bd2eaea4f2e972b 0x685e9757527974b9 0x03c0e0e00f0e0704 0x401e070700787038

def z1858 : W := mkw 0x1565175400000000 0x50ab28baa0000000 0x9dff1f1f00000000 0x1ceff8f8f8000000

def z1859 : W := mkw 0x60080001fff7ffe6 0x030040000fffbfff 0x60000000ffffffff 0xe300000007ffffff

def z1860 : W := mkw 0x5fbec883feecc489 0x2afdf6441ff76624 0xfffff8e7ffffc71f 0x5fffffc73ffffe38

def z1861 : W := mkw 0x9ff7fffe00028528 0xfcffbffff0001429 0x9fffffff00000700 0x5cfffffff8000038

def z1862 : W := mkw 0x1f349c8600000000 0xf8f9a4e430000000 0x9c381f0700000000 0x14e1c0f838000000

def z1863 : W := mkw 0x5f3c9c85fcc9e487 0x72f9e4e42fe64f24 0x18381807e001c001 0x00c1c0c03f000e00

def z1864 : W := mkw 0x9ff7fffe000a0128 0xfcffbffff0005009 0x9fffffff000e0004 0x1cfffffff8007000

def z1865 : W := mkw 0x000800016888c488 0x000040000b444624 0x60000000e081c0f3 0x2300000007040e07

def z1866 : W := mkw 0x0041237801121b60 0x0002091bc00890db 0xe7c7e7f81ffe3ffe 0xff3e3f3fc0fff1ff

def z1867 : W := mkw 0x1f75bffedd01b602 0x58fbadfff6e80db0 0xffffffffff01ff03 0xdffffffffff80ff8

def z1868 : W := mkw 0xbff7fffe02260120 0xfdffbffff0113009 0x9fffffff000e0004 0x1cfffffff8007000

def z1869 : W := mkw 0x9fb7fdbe00000000 0xfcfdbfedf0000000 0x9c3fff1f00000000 0x1ce1fff8f8000000

def z1870 : W := mkw 0x40080001b0d3edec 0x020040000d869f6f 0x60000000f0f1fffb 0xe300000007878fff

def z1871 : W := mkw 0x3f481ec1ffbfffea 0x41fa40f60ffdffff 0xffc01fe0ffffffff 0xf7fe00ff07ffffff

def z1872 : W := mkw 0x0082400002240000 0x0004120000112000 0x03c7e0000ffe001c 0x081e3f00007ff000

def z1873 : W := mkw 0x5fbec880feec8403 0x62fdf64407f76420 0x5fffe000fffe001c 0x1affff0007fff000

def z1874 : W := mkw 0xa0cb43516bbedfe8 0x05065a1a8b5df6ff 0x65c70700ffffffff 0xe32e383807ffffff

def z1875 : W := mkw 0x5fbed404feed2005 0x32fdf6a027f76900 0x5fffe000fffe001c 0x1affff0007fff000

def z1876 : W := mkw 0x5ebec000faec0000 0x02f5f60007d76000 0x5fffe000fffe001c 0x1affff0007fff000

def z1877 : W := mkw 0x0a10a8aa00008400 0x0850854550000420 0xba38f8ff0001c703 0x5dd1c7c7f8000e38

def z1878 : W := mkw 0x0b18a8ab6c8ac5a8 0x0858c5455b64562d 0xfbf8f8ffef8fc7f7 0x7fdfc7c7ff7c7e3f

def z1879 : W := mkw 0x5f651fd495513a46 0x52fb28fea4aa89d2 0x9fff1fff17703808 0x9cfff8fff8bb81c0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6])],[(0,[z7,z8,z0,z1,z2,z5,z6]),(0,[z9,z10,z0,z1,z2,z4,z6]),(0,[z11,z0,z12,z1,z2,z4,z6]),(0,[z0,z13,z1,z2,z5,z14,z6]),(0,[z0,z15,z1,z2,z4,z16,z6]),(0,[z0,z1,z17,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z18,z5,z6]),(0,[z0,z19,z1,z2,z20,z4,z6])],[(1,[z0,z1,z21,z2,z4,z6]),(0,[z10,z0,z1,z2,z4,z6,z22]),(0,[z0,z1,z23,z2,z4,z5,z6])],[(0,[z10,z0,z1,z24,z2,z4,z6]),(0,[z25,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z26]),(1,[z0,z1,z2,z20,z5,z14]),(0,[z0,z1,z2,z4,z14,z6,z27])],[(0,[z28,z1,z2,z4,z5,z29,z6]),(1,[z0,z30,z31,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z32,z6]),(0,[z10,z33,z0,z1,z2,z4,z6]),(0,[z34,z10,z0,z1,z2,z4,z6]),(0,[z11,z11,z0,z1,z2,z4,z6]),(0,[z35,z0,z12,z1,z2,z4,z6])],[(0,[z36,z1,z37,z2,z4,z5,z6]),(1,[z0,z1,z2,z38,z5,z6]),(0,[z39,z0,z1,z2,z4,z5,z6])],[(0,[z10,z0,z1,z2,z4,z40,z6]),(0,[z8,z0,z1,z2,z5,z41,z6]),(0,[z0,z1,z42,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z43,z5,z6]),(0,[z0,z1,z17,z4,z44,z5,z6]),(0,[z0,z1,z2,z45,z5,z6,z22])],[(0,[z0,z1,z2,z4,z46,z5,z6]),(0,[z0,z1,z2,z4,z47,z6,z48]),(0,[z0,z1,z2,z4,z49,z5,z6]),(0,[z0,z1,z2,z4,z5,z50,z6])],[(0,[z0,z36,z1,z2,z4,z51,z6]),(0,[z0,z1,z2,z52,z4,z5,z6]),(0,[z35,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z53,z5,z6]),(0,[z54,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z55,z47,z6]),(1,[z0,z1,z2,z4,z6,z27])],[(0,[z0,z1,z56,z2,z4,z5,z6]),(0,[z0,z1,z57,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z47,z29,z6])],[(0,[z0,z1,z2,z4,z58,z5,z6]),(0,[z0,z1,z59,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z60,z5,z6]),(0,[z61,z0,z12,z1,z2,z4,z6]),(0,[z0,z1,z17,z2,z5,z14,z6])],[(0,[z0,z1,z4,z5,z62,z6,z22])],[(0,[z0,z1,z2,z4,z63,z5,z6]),(0,[z64,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z65])],[(0,[z66,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z67,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z68])],[(0,[z10,z0,z1,z2,z20,z4,z6]),(0,[z61,z11,z0,z1,z2,z4,z6]),(0,[z0,z12,z1,z2,z4,z29,z6]),(0,[z0,z1,z31,z2,z4,z5,z6]),(0,[z0,z1,z2,z69,z4,z47,z6]),(0,[z0,z12,z1,z2,z69,z4,z6]),(1,[z0,z12,z1,z2,z14,z6]),(1,[z0,z1,z2,z4,z70,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z71,z6]),(1,[z8,z0,z12,z1,z2,z6]),(0,[z0,z1,z2,z5,z14,z6,z72])],[(0,[z0,z15,z1,z2,z73,z5,z6]),(0,[z74,z11,z0,z1,z2,z4,z6]),(0,[z34,z8,z0,z1,z2,z5,z6]),(0,[z75,z0,z1,z2,z4,z5,z6])],[(0,[z0,z19,z1,z2,z4,z76,z6]),(0,[z77,z0,z1,z2,z4,z47,z6]),(0,[z0,z78,z19,z1,z2,z4,z6])],[(0,[z0,z1,z79,z2,z4,z5,z6]),(0,[z80,z0,z1,z2,z4,z5,z6]),(1,[z11,z0,z1,z2,z14,z6]),(0,[z0,z81,z1,z2,z4,z5,z6]),(0,[z0,z82,z1,z83,z2,z5,z6])],[(0,[z84,z0,z1,z2,z4,z5,z6]),(0,[z7,z0,z2,z4,z5,z85,z6]),(1,[z0,z1,z2,z4,z86,z6]),(0,[z0,z1,z2,z4,z5,z6,z87]),(0,[z0,z1,z2,z4,z88,z5,z6])],[(0,[z89,z0,z1,z2,z5,z14,z6]),(0,[z0,z1,z2,z4,z47,z85,z6]),(0,[z0,z1,z2,z4,z6,z27,z90]),(0,[z91,z8,z0,z1,z2,z5,z6])],[(0,[z0,z92,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z93])],[(0,[z11,z10,z1,z2,z4,z5,z6]),(0,[z11,z0,z1,z94,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z95,z6]),(0,[z0,z96,z1,z2,z4,z97,z6]),(0,[z0,z98,z1,z2,z4,z5,z6]),(0,[z99,z0,z1,z2,z4,z100,z6]),(0,[z0,z1,z101,z2,z4,z6,z27])],[(0,[z0,z1,z102,z2,z4,z47,z6]),(0,[z0,z1,z2,z103,z104,z5,z6]),(0,[z34,z0,z19,z1,z2,z4,z6]),(0,[z105,z0,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z106,z6]),(0,[z0,z19,z1,z2,z107,z4,z6])],[(1,[z0,z1,z2,z4,z6,z108]),(0,[z0,z1,z109,z2,z4,z47,z6]),(0,[z0,z12,z1,z2,z4,z85,z6]),(0,[z0,z1,z2,z4,z5,z6,z110]),(0,[z0,z1,z2,z5,z14,z62,z6]),(0,[z0,z1,z2,z4,z6,z27,z111]),(0,[z0,z1,z2,z20,z4,z6,z27])],[(0,[z0,z1,z59,z2,z73,z5,z6]),(0,[z11,z0,z1,z2,z112,z4,z6]),(0,[z0,z113,z1,z2,z5,z6,z114]),(0,[z0,z1,z2,z69,z4,z16,z6])],[(0,[z8,z0,z1,z2,z5,z62,z6])],[(0,[z115,z0,z12,z1,z2,z4,z6]),(0,[z11,z0,z1,z2,z4,z29,z6]),(0,[z11,z0,z1,z2,z69,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z116]),(0,[z0,z19,z13,z1,z2,z4,z6]),(0,[z0,z117,z19,z1,z2,z4,z6]),(0,[z0,z1,z118,z2,z4,z5,z6]),(0,[z0,z1,z2,z119,z4,z5,z6]),(0,[z0,z1,z2,z5,z14,z6,z120]),(0,[z0,z1,z2,z4,z5,z6,z121])],[(0,[z122,z0,z1,z2,z4,z5,z6]),(0,[z123,z0,z1,z2,z4,z5,z6]),(0,[z124,z0,z1,z2,z125,z5,z6]),(0,[z77,z0,z1,z2,z4,z16,z6])],[]],
   [[(0,[z10,z0,z1,z2,z4,z76,z6]),(0,[z0,z1,z2,z4,z47,z47,z6]),(0,[z0,z1,z2,z4,z126,z5,z6])],[(0,[z0,z36,z1,z2,z4,z5,z6]),(0,[z127,z0,z12,z1,z2,z4,z6]),(0,[z77,z0,z1,z2,z5,z14,z6]),(0,[z0,z1,z2,z4,z6,z128,z27])],[(0,[z7,z129,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z130])],[(1,[z124,z1,z2,z4,z5,z29]),(0,[z0,z30,z1,z69,z4,z5,z6]),(0,[z0,z13,z1,z2,z4,z5,z6])],[(0,[z0,z1,z102,z2,z4,z16,z6]),(0,[z131,z0,z1,z2,z4,z5,z6]),(0,[z132,z0,z12,z1,z2,z4,z6])],[(0,[z127,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z133,z4,z5,z6]),(0,[z0,z19,z1,z31,z2,z4,z6]),(0,[z0,z12,z1,z2,z4,z47,z6]),(1,[z0,z1,z134,z2,z4,z6])],[(0,[z0,z135,z2,z4,z5,z6,z114]),(0,[z0,z1,z2,z4,z5,z136,z6]),(0,[z35,z0,z2,z4,z47,z5,z6]),(0,[z0,z1,z2,z4,z5,z14,z6])],[(0,[z0,z1,z2,z4,z47,z6,z90]),(0,[z0,z1,z17,z2,z4,z44,z6])],[(0,[z11,z0,z1,z2,z4,z85,z6]),(0,[z137,z8,z0,z1,z2,z5,z6])],[(0,[z0,z138,z1,z2,z4,z47,z6]),(0,[z0,z117,z2,z4,z5,z85,z6]),(0,[z139,z0,z1,z2,z4,z5,z6])],[(1,[z0,z1,z140,z2,z4,z6]),(0,[z8,z0,z1,z141,z2,z5,z6])],[(0,[z0,z1,z142,z2,z4,z5,z6]),(0,[z10,z0,z13,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z143,z6,z114]),(0,[z0,z1,z2,z4,z5,z144,z6]),(0,[z0,z1,z145,z2,z4,z5,z6])],[(0,[z0,z30,z1,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z47,z16,z6]),(0,[z0,z1,z2,z4,z47,z6,z111]),(0,[z0,z12,z1,z2,z4,z6,z90]),(0,[z0,z1,z101,z2,z5,z6,z27])],[(0,[z10,z0,z96,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z41,z6,z27]),(0,[z0,z1,z17,z2,z4,z5,z6]),(0,[z146,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z147,z6,z27])],[(0,[z129,z0,z1,z2,z5,z14,z6]),(0,[z10,z0,z0,z1,z2,z4,z6]),(0,[z0,z148,z1,z2,z4,z5,z6])],[(0,[z149,z0,z1,z2,z4,z5,z6]),(1,[z0,z150,z1,z2,z4,z6]),(0,[z10,z124,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z151]),(0,[z0,z152,z1,z2,z4,z5,z6]),(0,[z0,z1,z83,z2,z4,z5,z6])]],
   [[(1,[z10,z0,z1,z2,z4,z6]),(0,[z0,z1,z83,z4,z5,z62,z6])],[(0,[z0,z12,z1,z2,z4,z16,z6]),(0,[z0,z12,z1,z2,z4,z6,z111])],[(0,[z33,z0,z12,z1,z2,z4,z6]),(0,[z0,z1,z17,z2,z4,z103,z6]),(0,[z0,z1,z153,z2,z4,z5,z6])],[(0,[z10,z0,z1,z31,z2,z4,z6]),(0,[z0,z154,z1,z2,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z5,z6,z155])],[(1,[z64,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z6,z156]),(0,[z0,z1,z2,z4,z47,z6,z114]),(0,[z0,z138,z1,z2,z4,z16,z6])],[(0,[z28,z0,z12,z1,z2,z4,z6]),(1,[z0,z1,z109,z2,z4,z6]),(0,[z0,z157,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z14,z6,z120])],[(0,[z0,z1,z2,z73,z4,z6,z27]),(0,[z89,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z158,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z47,z6]),(0,[z0,z15,z1,z2,z4,z144,z6])],[(0,[z0,z1,z2,z4,z159,z5,z6]),(0,[z0,z30,z1,z2,z4,z16,z6]),(0,[z0,z1,z160,z2,z4,z5,z6]),(0,[z0,z1,z2,z161,z4,z5,z6]),(0,[z0,z1,z162,z2,z4,z5,z6])],[(0,[z0,z1,z163,z2,z164,z4,z6]),(0,[z11,z0,z1,z83,z2,z4,z6]),(0,[z0,z1,z2,z4,z165,z47,z6])],[(0,[z28,z11,z0,z1,z2,z4,z6]),(0,[z11,z0,z1,z2,z4,z6,z90]),(0,[z0,z12,z1,z2,z4,z6,z114]),(1,[z0,z1,z2,z4,z166,z6]),(0,[z0,z1,z167,z2,z4,z16,z6]),(0,[z0,z2,z4,z5,z85,z6,z168])],[(0,[z0,z1,z169,z2,z4,z5,z6]),(0,[z0,z1,z170,z2,z4,z5,z6])],[(0,[z0,z1,z171,z2,z4,z47,z6]),(1,[z0,z1,z2,z4,z172,z6]),(1,[z8,z0,z1,z2,z5,z6])],[(0,[z25,z0,z1,z2,z4,z16,z6]),(1,[z0,z2,z4,z16,z85,z6]),(0,[z61,z0,z1,z2,z4,z47,z6]),(0,[z0,z15,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z5,z14,z6,z22])],[(0,[z0,z1,z2,z173,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z174,z6]),(0,[z0,z1,z2,z4,z5,z6,z175]),(0,[z8,z0,z1,z2,z4,z5,z111]),(0,[z0,z1,z176,z2,z4,z5,z6])],[(0,[z11,z0,z1,z2,z4,z16,z6]),(0,[z0,z1,z2,z177,z4,z5,z6]),(0,[z8,z0,z1,z2,z5,z6,z22]),(0,[z8,z0,z1,z2,z70,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z16,z6,z178]),(0,[z0,z179,z19,z1,z2,z4,z6]),(0,[z0,z1,z180,z2,z4,z5,z6])],[(0,[z181,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z182,z6]),(0,[z99,z0,z1,z2,z4,z183,z6]),(0,[z0,z1,z2,z4,z184,z5,z6])],[],[(0,[z35,z0,z1,z2,z4,z16,z6]),(1,[z0,z19,z1,z2,z4,z6]),(0,[z0,z185,z1,z2,z4,z5,z6])],[(0,[z186,z129,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z187,z5,z14,z6]),(0,[z188,z0,z1,z2,z4,z5,z6]),(0,[z0,z117,z1,z189,z2,z5,z6])],[(0,[z11,z0,z1,z2,z4,z6,z190]),(0,[z0,z1,z2,z4,z165,z16,z6]),(0,[z0,z1,z191,z2,z4,z5,z6]),(0,[z0,z19,z192,z1,z2,z4,z6])],[(0,[z0,z1,z142,z37,z2,z4,z6]),(0,[z0,z1,z2,z4,z193,z5,z6]),(0,[z0,z138,z1,z2,z4,z194,z6]),(0,[z0,z195,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z196,z5,z6]),(0,[z0,z1,z2,z4,z143,z5,z6]),(0,[z0,z1,z2,z197,z4,z5,z6]),(0,[z0,z15,z1,z2,z5,z14,z6]),(0,[z0,z1,z2,z4,z5,z198,z6])],[(0,[z0,z1,z2,z4,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z6,z114]),(0,[z199,z0,z1,z2,z4,z5,z6]),(0,[z200,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z76,z5,z6]),(0,[z0,z1,z171,z2,z4,z16,z6]),(1,[z0,z19,z1,z2,z4,z27])],[(0,[z0,z19,z1,z2,z164,z4,z6]),(0,[z33,z1,z2,z4,z103,z5,z6]),(0,[z0,z1,z201,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z202,z5,z6])],[(1,[z0,z1,z2,z4,z6,z203])],[(0,[z0,z1,z2,z4,z204,z6,z22]),(0,[z0,z1,z205,z2,z4,z5,z6]),(0,[z0,z206,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z207]),(0,[z0,z1,z2,z4,z5,z6,z168]),(0,[z0,z1,z208,z2,z5,z14,z6]),(0,[z0,z19,z1,z171,z2,z4,z6])],[(0,[z124,z1,z2,z4,z5,z29,z6])],[(0,[z209,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z201,z2,z4,z103,z6]),(0,[z89,z0,z1,z17,z2,z4,z6]),(0,[z0,z1,z210,z2,z4,z47,z6])],[(0,[z115,z0,z1,z2,z4,z47,z6]),(0,[z0,z12,z1,z59,z2,z4,z6]),(0,[z211,z0,z1,z2,z5,z14,z6])]],
   [[(0,[z129,z0,z1,z2,z4,z5,z6]),(0,[z0,z212,z1,z2,z4,z5,z6]),(0,[z99,z0,z1,z83,z4,z5,z6])],[(0,[z0,z213,z1,z2,z4,z5,z6]),(0,[z0,z1,z59,z2,z5,z14,z6])],[(0,[z10,z0,z12,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z178]),(1,[z0,z1,z2,z4,z6,z214]),(0,[z8,z0,z1,z2,z104,z5,z6]),(1,[z0,z1,z2,z4,z204,z6]),(2,[z0,z215,z2,z4,z6])],[(0,[z127,z0,z1,z2,z4,z47,z6]),(0,[z0,z216,z1,z2,z4,z62,z6])],[(0,[z217,z10,z0,z1,z2,z4,z6]),(0,[z218,z10,z0,z1,z2,z4,z6]),(0,[z0,z1,z118,z4,z104,z5,z6])],[(0,[z0,z1,z2,z219,z4,z5,z6]),(0,[z0,z1,z220,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z5,z6,z72])],[(0,[z0,z1,z2,z221,z4,z5,z6]),(1,[z28,z1,z164,z4,z5,z6]),(1,[z8,z0,z1,z17,z2,z6]),(0,[z8,z0,z1,z2,z4,z222,z6]),(0,[z0,z1,z2,z4,z5,z6,z223])],[(0,[z10,z0,z1,z2,z164,z4,z6]),(0,[z8,z0,z1,z83,z2,z5,z6]),(0,[z0,z1,z2,z5,z147,z6,z27])],[(0,[z186,z0,z12,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z27,z155])],[(0,[z0,z96,z12,z1,z2,z4,z6]),(0,[z0,z12,z138,z1,z2,z4,z6]),(0,[z224,z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z47,z6,z130]),(0,[z0,z1,z2,z4,z225,z47,z6]),(0,[z0,z1,z2,z4,z226,z5,z6])],[(0,[z10,z0,z1,z171,z2,z4,z6]),(0,[z77,z0,z1,z17,z2,z4,z6])],[(0,[z115,z0,z1,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z5,z6,z227]),(0,[z0,z1,z2,z4,z5,z6,z228])],[(0,[z229,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z230,z5,z6]),(0,[z0,z1,z231,z2,z4,z5,z6]),(0,[z0,z1,z2,z232,z4,z47,z6]),(0,[z8,z0,z1,z2,z40,z5,z6]),(0,[z0,z1,z2,z233,z4,z5,z6])],[(0,[z25,z7,z0,z1,z2,z4,z6]),(0,[z0,z36,z1,z2,z4,z6,z27]),(0,[z0,z1,z2,z4,z5,z5,z6]),(0,[z11,z0,z1,z59,z2,z4,z6]),(0,[z0,z1,z234,z2,z4,z6,z114]),(0,[z99,z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z47,z14,z6]),(0,[z0,z1,z235,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z236,z5,z6])],[(0,[z0,z237,z1,z2,z4,z5,z6]),(0,[z238,z10,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z103,z5,z6]),(0,[z127,z0,z1,z2,z4,z16,z6]),(0,[z0,z13,z1,z2,z4,z6,z27]),(0,[z0,z1,z2,z239,z4,z5,z6])]],
   [[(0,[z0,z1,z240,z2,z4,z5,z6]),(0,[z0,z19,z1,z2,z69,z4,z6]),(0,[z241,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z242,z5,z6]),(0,[z0,z1,z134,z2,z4,z14,z6])],[(0,[z115,z1,z102,z2,z4,z5,z6]),(0,[z0,z1,z2,z69,z5,z14,z6]),(0,[z0,z1,z2,z243,z4,z5,z6]),(1,[z0,z1,z24,z2,z165,z6])],[(0,[z0,z12,z1,z2,z4,z14,z6])],[(1,[z0,z1,z2,z4,z244,z6])],[(0,[z0,z245,z1,z2,z4,z5,z6]),(0,[z33,z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z246,z2,z4,z5,z6])],[(0,[z0,z1,z2,z164,z4,z47,z6]),(0,[z0,z1,z17,z102,z2,z4,z6]),(0,[z0,z113,z1,z2,z4,z5,z6])],[(0,[z10,z0,z1,z247,z2,z4,z6])],[(0,[z129,z0,z1,z17,z2,z4,z6]),(0,[z11,z0,z138,z1,z2,z4,z6]),(0,[z0,z15,z1,z118,z2,z5,z6])],[(0,[z28,z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z248,z2,z4,z5,z6]),(0,[z0,z1,z249,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z250,z6])],[(0,[z0,z1,z251,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z29,z6,z27]),(0,[z0,z96,z2,z69,z4,z5,z6]),(0,[z99,z0,z1,z2,z4,z16,z6]),(0,[z0,z15,z1,z2,z4,z5,z6]),(0,[z0,z1,z17,z2,z4,z6,z27])],[(0,[z0,z1,z102,z2,z5,z14,z6]),(0,[z0,z96,z1,z31,z4,z5,z6]),(1,[z0,z1,z189,z2,z5,z6])],[(0,[z129,z0,z37,z2,z4,z5,z6]),(0,[z252,z0,z1,z2,z4,z5,z6]),(0,[z35,z186,z0,z2,z4,z5,z6]),(0,[z0,z1,z83,z2,z4,z6,z27]),(0,[z8,z0,z1,z2,z5,z222,z6])],[(0,[z99,z0,z1,z2,z5,z14,z6]),(0,[z253,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z83,z4,z5,z62])],[(0,[z0,z1,z2,z4,z5,z254,z6]),(0,[z0,z255,z1,z2,z4,z5,z6]),(0,[z256,z0,z1,z2,z4,z5,z6])],[(0,[z10,z0,z1,z2,z4,z29,z6]),(0,[z10,z0,z1,z2,z69,z4,z6]),(0,[z257,z0,z1,z2,z4,z5,z6]),(0,[z0,z258,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z83,z2,z4,z6]),(0,[z0,z1,z208,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z14,z6,z120])],[(0,[z0,z1,z2,z4,z259,z5,z6])]],
   [[(0,[z33,z0,z1,z2,z4,z16,z6]),(0,[z11,z0,z1,z2,z4,z14,z6]),(0,[z0,z1,z260,z2,z4,z16,z6]),(0,[z0,z1,z261,z2,z4,z104,z6]),(0,[z0,z262,z1,z2,z4,z5,z6]),(0,[z0,z19,z1,z215,z2,z4,z6])],[(0,[z0,z1,z2,z164,z4,z16,z6]),(0,[z211,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z263])],[(0,[z0,z1,z2,z4,z44,z16,z6]),(0,[z0,z1,z2,z4,z5,z264,z6]),(1,[z0,z1,z2,z265,z5,z6])],[(0,[z0,z1,z2,z266,z4,z5,z6]),(0,[z0,z1,z17,z2,z73,z4,z6]),(0,[z0,z1,z59,z2,z4,z5,z6]),(0,[z186,z0,z1,z2,z4,z5,z168]),(0,[z0,z1,z2,z4,z5,z6,z267])],[(0,[z28,z0,z1,z2,z4,z16,z6]),(0,[z0,z30,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z268,z16,z6])],[(1,[z0,z1,z2,z4,z143,z6]),(0,[z0,z1,z2,z4,z5,z6,z269]),(0,[z270,z0,z1,z2,z4,z5,z6]),(0,[z0,z271,z1,z2,z4,z5,z6]),(0,[z272,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z134,z2,z5,z14,z6])],[(0,[z0,z273,z1,z2,z4,z5,z6])],[(0,[z274,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z275,z6]),(0,[z0,z1,z2,z4,z5,z276,z6]),(1,[z277,z0,z1,z2,z4,z6]),(0,[z0,z12,z1,z2,z5,z14,z6])],[(0,[z0,z2,z4,z5,z278,z6,z114]),(0,[z0,z31,z2,z69,z4,z5,z6]),(0,[z0,z1,z2,z279,z4,z5,z6]),(0,[z0,z280,z1,z2,z4,z5,z6])],[(0,[z10,z0,z1,z2,z4,z85,z6]),(0,[z11,z0,z30,z1,z2,z4,z6]),(0,[z0,z1,z141,z2,z4,z5,z6]),(0,[z0,z19,z1,z171,z2,z4,z5])],[(0,[z0,z1,z281,z2,z4,z5,z6]),(0,[z8,z0,z12,z1,z2,z4,z6]),(0,[z0,z2,z4,z5,z6,z282,z22])],[(0,[z28,z0,z1,z2,z283,z5,z6]),(0,[z11,z0,z1,z17,z2,z4,z6]),(0,[z89,z124,z1,z2,z4,z5,z6]),(0,[z0,z138,z1,z2,z5,z14,z6]),(0,[z8,z0,z1,z59,z2,z5,z6])],[(0,[z0,z1,z2,z4,z5,z284,z6]),(0,[z0,z1,z83,z2,z4,z5,z22]),(0,[z0,z1,z2,z5,z14,z6,z285]),(0,[z286,z0,z1,z2,z4,z6,z27])],[(0,[z0,z1,z2,z4,z55,z5,z6])],[(0,[z287,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z288,z6]),(0,[z0,z289,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z290,z5,z6]),(0,[z0,z30,z1,z2,z5,z14,z6])],[(1,[z8,z0,z1,z2,z5,z14]),(0,[z0,z185,z1,z2,z4,z6,z27])]],
   [[(0,[z33,z0,z1,z2,z73,z5,z6]),(0,[z0,z15,z1,z2,z103,z5,z6])],[],[(0,[z7,z36,z1,z2,z4,z5,z6]),(0,[z11,z115,z0,z1,z2,z4,z6]),(0,[z0,z19,z1,z2,z4,z6,z111])],[(1,[z0,z1,z2,z125,z5,z6]),(0,[z0,z1,z2,z69,z4,z5,z6]),(0,[z0,z1,z2,z4,z47,z6,z168]),(0,[z0,z280,z2,z4,z5,z6,z22])],[(0,[z0,z291,z1,z2,z4,z5,z6]),(0,[z10,z0,z1,z2,z4,z47,z6]),(1,[z0,z1,z2,z4,z292,z6]),(0,[z0,z1,z171,z17,z2,z4,z6])],[(1,[z25,z0,z1,z2,z4,z6]),(0,[z11,z0,z1,z2,z5,z14,z6]),(0,[z8,z0,z138,z1,z2,z5,z6])],[(0,[z77,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z17,z118,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z6,z293]),(0,[z0,z1,z294,z2,z4,z5,z6]),(0,[z295,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z16,z6,z27]),(0,[z0,z296,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z86,z5,z6]),(0,[z297,z0,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z2,z4,z6,z168])],[(0,[z0,z298,z1,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z5,z14,z6]),(0,[z0,z1,z2,z4,z67,z5,z6]),(0,[z77,z0,z15,z1,z4,z5,z6])],[(0,[z0,z1,z59,z2,z103,z5,z6]),(0,[z186,z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z2,z299,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z300])],[(0,[z8,z129,z0,z1,z2,z5,z6]),(0,[z10,z0,z1,z2,z4,z6,z90]),(1,[z89,z1,z2,z4,z5,z114]),(0,[z301,z0,z1,z2,z5,z14,z6])],[(0,[z0,z1,z102,z2,z4,z5,z6]),(0,[z89,z0,z1,z2,z4,z5,z29]),(0,[z61,z0,z1,z2,z4,z16,z6]),(0,[z272,z0,z1,z17,z2,z4,z6]),(0,[z0,z1,z302,z2,z4,z5,z6])],[(0,[z303,z0,z1,z2,z4,z5,z6]),(0,[z304,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z16,z6,z214]),(0,[z186,z0,z1,z2,z4,z305,z6]),(0,[z0,z98,z19,z1,z2,z4,z6])],[(1,[z0,z135,z2,z4,z5,z6]),(0,[z0,z1,z31,z2,z4,z6,z27]),(0,[z0,z306,z1,z2,z4,z5,z6]),(0,[z0,z1,z109,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z47,z44,z6]),(0,[z0,z1,z171,z2,z5,z14,z6])],[(0,[z0,z1,z2,z307,z4,z5,z6]),(0,[z124,z0,z1,z2,z4,z5,z114]),(0,[z0,z1,z2,z4,z5,z308,z6]),(0,[z61,z0,z1,z2,z5,z14,z6])]],
   [[(0,[z0,z309,z1,z2,z4,z5,z6]),(0,[z10,z0,z1,z2,z4,z6,z111]),(0,[z10,z0,z1,z2,z4,z16,z6])],[(0,[z310,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z311,z4,z5,z6])],[(0,[z0,z12,z1,z2,z4,z44,z6]),(0,[z8,z139,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z312])],[(0,[z0,z1,z2,z4,z47,z5,z6])],[],[(0,[z0,z1,z102,z2,z4,z6,z108]),(0,[z11,z0,z1,z2,z4,z6,z168]),(0,[z0,z1,z2,z4,z5,z6,z313]),(0,[z186,z0,z1,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z314,z5,z6])],[(0,[z0,z36,z19,z1,z2,z4,z6]),(0,[z115,z0,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z16,z41,z6]),(0,[z0,z1,z2,z4,z315,z5,z6]),(0,[z8,z0,z30,z1,z2,z5,z6]),(0,[z0,z1,z17,z2,z4,z165,z6]),(1,[z0,z216,z1,z2,z4,z6]),(0,[z0,z1,z134,z2,z4,z5,z6])],[(0,[z316,z0,z1,z2,z4,z5,z6]),(0,[z317,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z17,z2,z4,z187,z6]),(0,[z8,z0,z15,z1,z2,z5,z6]),(0,[z8,z0,z318,z1,z2,z5,z6])],[(0,[z99,z115,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z319,z5,z6]),(0,[z0,z12,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z17,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z27])],[(0,[z115,z0,z1,z2,z4,z320,z6]),(0,[z0,z1,z2,z4,z5,z321,z6])],[(0,[z0,z1,z2,z4,z322,z5,z6]),(0,[z0,z1,z2,z4,z103,z6,z27])],[(0,[z115,z0,z1,z164,z4,z5,z6]),(0,[z0,z1,z118,z2,z4,z6,z27])],[(0,[z8,z0,z1,z2,z187,z5,z6]),(0,[z0,z138,z1,z2,z4,z5,z6]),(1,[z35,z0,z2,z4,z47,z6]),(0,[z0,z117,z1,z2,z4,z323,z6]),(0,[z0,z324,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z17,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z325])],[(0,[z326,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z327,z5,z6]),(1,[z0,z1,z2,z4,z40,z27])],[(0,[z328,z0,z1,z2,z4,z5,z6]),(0,[z34,z0,z138,z2,z4,z5,z6])]],
   [[(0,[z1,z102,z2,z164,z4,z5,z6]),(0,[z8,z115,z0,z1,z2,z5,z6]),(0,[z0,z30,z1,z2,z4,z5,z6]),(0,[z0,z15,z1,z4,z104,z5,z6])],[(0,[z115,z0,z1,z2,z5,z14,z6]),(0,[z329,z10,z0,z1,z2,z4,z6]),(0,[z11,z0,z1,z2,z4,z44,z6]),(0,[z0,z1,z2,z4,z5,z330,z6])],[(0,[z11,z7,z0,z1,z2,z4,z6]),(1,[z0,z1,z2,z4,z97,z6]),(0,[z331,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z167,z2,z4,z5,z6]),(0,[z0,z1,z332,z2,z4,z85,z6]),(0,[z0,z333,z1,z2,z4,z5,z6]),(0,[z253,z1,z2,z4,z5,z6,z22]),(0,[z0,z19,z1,z176,z2,z4,z6])],[(1,[z11,z1,z2,z4,z187,z6]),(0,[z0,z19,z1,z2,z4,z29,z6]),(0,[z0,z1,z334,z2,z69,z4,z6]),(1,[z8,z0,z19,z1,z2,z6]),(0,[z335,z0,z1,z2,z4,z5,z6])],[(0,[z99,z28,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z336]),(0,[z337,z0,z1,z2,z4,z5,z6])],[(0,[z25,z0,z1,z2,z4,z5,z6]),(0,[z127,z0,z1,z2,z5,z14,z6]),(0,[z338,z0,z1,z2,z4,z5,z6]),(0,[z0,z15,z1,z2,z4,z6,z27]),(0,[z99,z0,z1,z17,z2,z4,z6])],[(0,[z339,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z340,z4,z5,z6]),(0,[z0,z1,z2,z5,z254,z14,z6]),(1,[z341,z0,z2,z4,z5,z6])],[(0,[z0,z1,z2,z73,z104,z5,z6]),(0,[z11,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z342,z4,z5,z6]),(0,[z0,z1,z343,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z344]),(0,[z345,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z147,z6,z27])],[(0,[z7,z0,z12,z1,z2,z4,z6]),(0,[z346,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z106,z6]),(0,[z0,z1,z347,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z108]),(0,[z0,z1,z2,z4,z172,z5,z6]),(0,[z0,z1,z2,z4,z265,z5,z6])],[(0,[z0,z348,z1,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z5,z6])],[(0,[z33,z0,z1,z17,z2,z4,z6]),(0,[z11,z0,z1,z2,z4,z103,z6]),(0,[z0,z15,z1,z2,z76,z5,z6]),(0,[z0,z1,z2,z4,z16,z62,z6]),(0,[z0,z349,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z2,z2,z4,z6]),(0,[z0,z1,z350,z2,z4,z5,z6])],[(0,[z301,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z165,z5,z6])],[(0,[z0,z1,z351,z2,z4,z5,z6]),(0,[z10,z0,z1,z59,z2,z4,z6]),(1,[z11,z8,z0,z1,z2,z6]),(0,[z0,z19,z1,z2,z4,z85,z6])],[(0,[z0,z352,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z2,z4,z6,z267])]],
   [[(0,[z11,z129,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z353,z5,z6]),(0,[z0,z12,z1,z17,z2,z4,z6]),(0,[z0,z1,z171,z2,z4,z5,z6])],[(0,[z61,z0,z1,z2,z4,z5,z6]),(0,[z8,z0,z36,z1,z2,z5,z6]),(0,[z354,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z215,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z355,z5,z6]),(0,[z127,z0,z1,z2,z73,z5,z6]),(0,[z11,z0,z1,z2,z4,z46,z6]),(1,[z77,z0,z15,z1,z5,z6])],[(0,[z10,z0,z1,z2,z356,z4,z6]),(0,[z0,z1,z2,z356,z4,z5,z6]),(0,[z0,z1,z357,z2,z4,z5,z6]),(0,[z0,z19,z1,z2,z4,z14,z6])],[(1,[z0,z1,z2,z4,z358,z6]),(0,[z0,z12,z1,z37,z2,z4,z6]),(1,[z0,z1,z2,z4,z6,z359]),(0,[z0,z138,z1,z17,z2,z4,z6])],[(0,[z28,z0,z1,z164,z4,z5,z6]),(0,[z0,z1,z2,z4,z320,z5,z6]),(0,[z360,z0,z1,z2,z4,z5,z6])],[(0,[z33,z0,z1,z2,z5,z14,z6]),(0,[z0,z361,z1,z2,z4,z5,z6]),(0,[z89,z0,z1,z2,z4,z6,z27]),(0,[z0,z2,z4,z47,z5,z16,z6])],[(0,[z0,z1,z2,z164,z5,z14,z6]),(1,[z0,z1,z2,z4,z6,z120])],[(0,[z10,z0,z138,z1,z2,z4,z6]),(0,[z0,z19,z1,z362,z2,z5,z6])],[(0,[z34,z0,z59,z2,z4,z5,z6]),(0,[z34,z0,z12,z1,z2,z4,z6]),(0,[z0,z19,z1,z2,z4,z47,z6]),(1,[z0,z82,z1,z2,z5,z6]),(0,[z0,z1,z2,z20,z4,z5,z111])],[(0,[z328,z0,z1,z37,z2,z4,z6]),(0,[z28,z0,z1,z2,z5,z14,z6]),(0,[z34,z0,z1,z59,z2,z5,z6])],[(1,[z129,z37,z2,z4,z5,z6]),(0,[z7,z0,z36,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z16,z6,z363]),(0,[z8,z0,z206,z1,z2,z5,z6]),(1,[z8,z0,z1,z2,z6,z27])],[(0,[z364,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z17,z2,z4,z41,z6]),(0,[z0,z1,z234,z2,z4,z5,z6])],[(0,[z11,z0,z1,z251,z2,z4,z6]),(0,[z11,z0,z15,z1,z2,z4,z6])],[(0,[z0,z365,z1,z2,z4,z5,z6]),(1,[z0,z280,z2,z4,z5,z6])],[(0,[z0,z1,z2,z69,z4,z6,z27]),(1,[z186,z0,z2,z4,z5,z168]),(0,[z366,z0,z12,z1,z2,z4,z6]),(0,[z0,z12,z1,z367,z2,z4,z6]),(0,[z0,z19,z1,z83,z2,z4,z6])]],
   [[(0,[z0,z1,z37,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z368,z5,z6]),(0,[z0,z19,z1,z2,z4,z6,z90]),(1,[z0,z1,z2,z4,z222,z6])],[(0,[z0,z1,z2,z38,z4,z5,z6]),(1,[z0,z1,z2,z4,z369,z6]),(0,[z10,z0,z1,z2,z4,z14,z6]),(0,[z89,z0,z1,z2,z4,z86,z6]),(0,[z0,z1,z370,z2,z4,z5,z6]),(1,[z8,z0,z1,z2,z70,z6])],[(0,[z11,z0,z1,z37,z2,z4,z6]),(0,[z0,z1,z371,z2,z4,z5,z6]),(0,[z124,z0,z12,z1,z2,z4,z6]),(0,[z35,z0,z1,z17,z2,z4,z6]),(0,[z0,z1,z210,z2,z4,z5,z6]),(0,[z77,z0,z1,z2,z4,z6,z27])],[(0,[z115,z0,z1,z2,z4,z5,z6]),(0,[z372,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z104,z47,z6]),(0,[z0,z1,z2,z373,z4,z5,z6]),(1,[z0,z1,z2,z4,z323,z6]),(0,[z0,z374,z12,z1,z2,z4,z6]),(0,[z0,z12,z1,z375,z2,z4,z6]),(1,[z0,z19,z215,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z376,z6]),(0,[z115,z0,z1,z4,z5,z62,z6]),(1,[z0,z1,z2,z377,z5,z6]),(1,[z0,z1,z2,z5,z147,z6])],[(0,[z0,z96,z1,z69,z4,z5,z6]),(0,[z0,z19,z1,z2,z4,z16,z6]),(0,[z0,z12,z271,z1,z2,z4,z6]),(0,[z0,z19,z215,z2,z4,z5,z6])],[(0,[z378,z0,z1,z2,z4,z5,z6]),(0,[z129,z0,z19,z1,z2,z4,z6]),(0,[z0,z379,z1,z2,z4,z5,z6]),(0,[z380,z0,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z2,z4,z198,z6])],[(0,[z0,z381,z1,z2,z4,z5,z6]),(0,[z28,z1,z2,z164,z4,z5,z6]),(0,[z127,z0,z1,z2,z4,z5,z6]),(0,[z0,z59,z2,z4,z76,z5,z6]),(0,[z0,z1,z2,z4,z76,z6,z27]),(0,[z0,z1,z17,z2,z4,z6,z72]),(1,[z0,z1,z2,z4,z6,z382])],[(0,[z0,z12,z36,z1,z2,z4,z6]),(0,[z0,z1,z102,z2,z4,z6,z27]),(0,[z61,z0,z1,z17,z2,z4,z6])],[(0,[z0,z1,z2,z383,z4,z5,z6]),(0,[z0,z384,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z166,z6])],[(0,[z0,z1,z2,z5,z14,z6,z111])],[(0,[z0,z1,z37,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z5,z6,z385]),(0,[z0,z386,z1,z2,z4,z5,z6]),(1,[z0,z1,z17,z2,z14,z6])],[(0,[z0,z387,z1,z2,z4,z5,z6]),(0,[z10,z0,z1,z83,z2,z4,z6]),(0,[z224,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z225,z5,z6]),(0,[z8,z0,z1,z2,z5,z6,z111])],[(0,[z0,z19,z1,z2,z4,z6,z114]),(0,[z0,z96,z1,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z5,z6,z388])],[(0,[z129,z0,z1,z2,z4,z6,z27]),(0,[z389,z0,z1,z2,z4,z5,z6]),(0,[z390,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z104,z16,z6])]],
   [[(0,[z0,z1,z2,z4,z391,z5,z6]),(0,[z0,z1,z2,z232,z4,z5,z6])],[(0,[z392,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z182,z6]),(0,[z0,z1,z2,z4,z85,z6,z393]),(0,[z0,z1,z17,z2,z4,z62,z6]),(0,[z99,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z394])],[(0,[z0,z36,z1,z2,z4,z288,z6]),(0,[z186,z0,z1,z17,z2,z4,z6])],[(1,[z0,z98,z1,z2,z4,z6]),(0,[z0,z12,z1,z4,z5,z6,z72])],[],[(0,[z0,z1,z94,z2,z4,z5,z6]),(0,[z0,z395,z1,z2,z4,z29,z6]),(0,[z396,z0,z1,z2,z4,z16,z6])],[(0,[z11,z0,z36,z1,z2,z4,z6]),(0,[z10,z0,z1,z2,z5,z14,z6]),(1,[z396,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z0,z1,z2,z4,z5,z397,z6])],[(0,[z33,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z95,z6,z114]),(0,[z0,z1,z398,z31,z2,z4,z6]),(0,[z0,z1,z260,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z16,z85,z6]),(0,[z0,z15,z1,z2,z4,z172,z6])],[(0,[z129,z1,z37,z2,z4,z5,z6]),(0,[z0,z1,z2,z164,z4,z5,z6]),(0,[z399,z124,z0,z1,z2,z4,z6]),(0,[z0,z138,z1,z2,z4,z6,z27]),(0,[z0,z1,z2,z4,z40,z16,z6]),(0,[z0,z19,z1,z2,z4,z6,z168]),(0,[z0,z1,z2,z400,z4,z5,z6])],[(0,[z0,z1,z2,z4,z401,z5,z6]),(0,[z0,z1,z4,z5,z6,z151,z114]),(0,[z0,z96,z1,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z44,z5,z6])],[(0,[z7,z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z2,z73,z4,z6,z402]),(0,[z0,z1,z2,z403,z4,z5,z6])],[(0,[z28,z0,z1,z2,z4,z5,z6]),(0,[z10,z0,z1,z2,z4,z6,z114]),(0,[z0,z30,z1,z2,z4,z6,z27]),(0,[z0,z1,z2,z76,z5,z14,z6]),(0,[z404,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z268,z5,z6]),(0,[z186,z0,z1,z2,z5,z14,z6]),(0,[z0,z405,z1,z2,z4,z5,z6])],[(0,[z0,z1,z406,z2,z4,z5,z6]),(0,[z28,z0,z1,z4,z5,z62,z6]),(0,[z89,z10,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z407]),(1,[z0,z1,z2,z4,z6,z408]),(0,[z0,z409,z1,z2,z4,z5,z6])],[(1,[z0,z1,z410,z2,z4,z6]),(0,[z127,z0,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z411,z5,z6]),(0,[z186,z0,z117,z2,z4,z5,z6]),(0,[z0,z1,z412,z2,z4,z5,z6])],[(0,[z11,z0,z1,z102,z2,z4,z6]),(0,[z0,z1,z413,z2,z4,z5,z6]),(0,[z414,z0,z1,z2,z4,z5,z6]),(0,[z0,z15,z19,z1,z2,z4,z6])]],
   [[(0,[z8,z0,z1,z37,z2,z5,z6]),(0,[z0,z138,z1,z2,z76,z5,z6]),(1,[z0,z2,z4,z47,z16,z6]),(0,[z0,z1,z2,z4,z6,z168,z27]),(0,[z415,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z416,z5,z6])],[(0,[z127,z33,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z2,z4,z103,z6])],[(0,[z0,z1,z2,z4,z5,z6,z214]),(0,[z0,z1,z417,z2,z4,z47,z6]),(0,[z0,z1,z418,z2,z4,z5,z6])],[(0,[z0,z1,z2,z112,z4,z5,z6]),(0,[z11,z0,z1,z2,z4,z6,z27]),(0,[z0,z19,z1,z59,z2,z4,z6]),(0,[z0,z1,z2,z4,z62,z6,z27])],[(1,[z329,z0,z1,z2,z4,z6]),(0,[z0,z1,z419,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z420,z16,z6]),(0,[z0,z1,z2,z4,z5,z6,z421]),(0,[z0,z1,z2,z4,z422,z5,z6]),(0,[z0,z19,z1,z2,z4,z265,z6])],[(0,[z0,z1,z2,z4,z16,z6,z72]),(0,[z0,z1,z17,z2,z4,z423,z6])],[(0,[z424,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z168,z214]),(0,[z0,z1,z17,z2,z4,z104,z6]),(0,[z425,z0,z1,z17,z2,z4,z6]),(0,[z0,z426,z1,z2,z5,z14,z6])],[(0,[z7,z0,z1,z2,z4,z16,z6]),(0,[z10,z0,z1,z2,z4,z6,z168]),(0,[z11,z186,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z427,z4,z5,z6]),(0,[z0,z1,z2,z428,z4,z5,z6])],[(0,[z429,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z1,z2,z4,z47,z6]),(1,[z0,z1,z2,z45,z5,z6]),(0,[z0,z1,z2,z45,z4,z5,z6])],[(0,[z77,z10,z0,z1,z2,z4,z6]),(0,[z89,z8,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z430]),(1,[z0,z1,z2,z400,z4,z6]),(0,[z0,z1,z417,z2,z4,z6,z90]),(0,[z0,z1,z2,z4,z165,z6,z27])],[(0,[z431,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z432,z5,z6])],[(0,[z0,z1,z2,z4,z433,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z128])],[(0,[z0,z1,z2,z4,z5,z41,z6]),(0,[z434,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z5,z14,z29,z6]),(0,[z435,z0,z1,z2,z4,z5,z6]),(0,[z0,z436,z1,z2,z4,z5,z6]),(0,[z0,z1,z171,z2,z4,z6,z27])],[(0,[z1,z2,z73,z4,z103,z5,z6]),(0,[z11,z0,z1,z2,z73,z4,z6]),(0,[z0,z1,z2,z4,z6,z114,z27]),(0,[z274,z0,z19,z1,z2,z4,z6])],[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z5,z29,z6]),(0,[z0,z1,z417,z2,z4,z16,z6])],[(0,[z33,z0,z1,z2,z103,z5,z6]),(0,[z8,z0,z1,z2,z4,z47,z6]),(0,[z0,z19,z1,z2,z4,z5,z27])]],
   [[(1,[z0,z1,z2,z4,z6,z402]),(0,[z437,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z438,z4,z5,z6]),(0,[z89,z0,z19,z1,z2,z4,z6]),(1,[z0,z1,z101,z2,z5,z6])],[(1,[z0,z1,z2,z4,z439,z6]),(0,[z0,z440,z1,z2,z4,z5,z6])],[(0,[z0,z1,z441,z2,z4,z5,z6]),(0,[z10,z0,z1,z2,z4,z44,z6]),(0,[z0,z1,z59,z2,z4,z6,z27])],[(0,[z28,z0,z1,z17,z2,z4,z6]),(0,[z0,z96,z1,z2,z442,z5,z6])],[(0,[z209,z10,z0,z1,z2,z4,z6]),(0,[z124,z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z1,z2,z4,z16,z6]),(0,[z0,z1,z443,z2,z4,z104,z6]),(0,[z0,z1,z17,z2,z4,z6,z22])],[(0,[z0,z1,z2,z4,z444,z5,z6]),(0,[z445,z0,z1,z2,z4,z5,z6]),(0,[z0,z446,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z447,z4,z5,z6]),(0,[z77,z8,z0,z1,z2,z5,z6]),(0,[z99,z0,z1,z4,z5,z6,z22])],[(0,[z74,z0,z1,z2,z4,z5,z6]),(0,[z129,z10,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z448,z4,z5,z6])],[(0,[z0,z1,z2,z5,z14,z85,z6]),(0,[z0,z1,z367,z2,z4,z5,z6]),(0,[z0,z1,z449,z2,z4,z5,z6])],[(0,[z0,z1,z450,z2,z4,z5,z6]),(0,[z10,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z451,z6]),(0,[z452,z0,z1,z2,z4,z47,z6]),(1,[z0,z1,z2,z4,z6,z453]),(0,[z0,z454,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z455,z4,z5,z6]),(0,[z0,z1,z2,z456,z4,z5,z6]),(0,[z8,z0,z1,z2,z5,z85,z6]),(0,[z0,z1,z17,z2,z4,z40,z6])],[(0,[z457,z0,z1,z2,z4,z5,z6]),(0,[z458,z0,z1,z31,z2,z4,z6]),(0,[z396,z0,z1,z2,z4,z5,z6])],[(0,[z8,z0,z1,z2,z4,z16,z6]),(0,[z459,z0,z1,z2,z4,z5,z6]),(0,[z341,z0,z19,z2,z4,z5,z6])],[(0,[z0,z1,z2,z460,z4,z5,z6]),(1,[z0,z1,z4,z5,z6,z151]),(0,[z77,z0,z19,z1,z2,z4,z6]),(0,[z461,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z14,z14,z6])],[(0,[z8,z0,z1,z102,z2,z5,z6]),(0,[z0,z462,z1,z2,z4,z5,z6]),(0,[z463,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z464])],[(0,[z186,z0,z1,z2,z4,z5,z6]),(0,[z277,z0,z12,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z5,z14,z6]),(0,[z0,z1,z362,z2,z4,z5,z6])],[(0,[z0,z465,z1,z2,z4,z5,z6]),(0,[z115,z0,z1,z2,z4,z6,z27]),(0,[z0,z13,z2,z4,z5,z16,z6]),(0,[z0,z1,z466,z83,z2,z4,z6])]],
   [[(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z399,z11,z0,z1,z2,z4,z6]),(0,[z124,z0,z1,z2,z4,z16,z6]),(0,[z186,z0,z1,z2,z4,z5,z85])],[(0,[z0,z1,z17,z2,z20,z4,z6]),(0,[z0,z19,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z62,z6]),(0,[z0,z1,z2,z4,z6,z27,z27])],[(0,[z0,z1,z24,z2,z4,z47,z6]),(1,[z0,z1,z443,z2,z4,z6])],[(0,[z0,z1,z467,z2,z4,z5,z6]),(0,[z468,z0,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z2,z4,z165,z6]),(0,[z0,z1,z2,z40,z5,z14,z6])],[(1,[z0,z1,z466,z2,z4,z6]),(0,[z0,z306,z19,z1,z2,z4,z6])],[(0,[z0,z469,z1,z2,z4,z5,z6])],[(0,[z470,z0,z1,z2,z4,z5,z6]),(0,[z0,z471,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z103,z5,z14,z6]),(0,[z0,z1,z2,z472,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z27,z214])],[(0,[z0,z1,z473,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z474,z5,z6]),(0,[z0,z426,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z475,z4,z5,z6]),(0,[z0,z1,z24,z2,z4,z6,z90]),(0,[z0,z1,z2,z5,z14,z6,z90])],[(0,[z11,z10,z0,z1,z2,z4,z6])],[(0,[z8,z0,z1,z2,z73,z5,z6]),(0,[z0,z1,z2,z4,z47,z411,z6]),(0,[z8,z0,z1,z2,z5,z6,z90]),(0,[z0,z19,z1,z2,z5,z14,z6])],[(0,[z0,z1,z83,z2,z4,z5,z62])],[(0,[z10,z0,z30,z1,z2,z4,z6]),(1,[z0,z138,z2,z76,z5,z6]),(0,[z132,z0,z1,z2,z4,z5,z6]),(0,[z99,z0,z1,z2,z4,z6,z27]),(0,[z326,z8,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z5,z288,z6]),(0,[z10,z0,z15,z1,z2,z4,z6]),(0,[z0,z1,z24,z2,z4,z16,z6])],[(0,[z7,z186,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z476]),(0,[z10,z0,z1,z17,z2,z4,z6]),(0,[z77,z0,z1,z118,z4,z5,z6]),(0,[z0,z12,z19,z1,z2,z4,z6]),(0,[z0,z477,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z478,z4,z5,z6]),(0,[z0,z96,z1,z479,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z363]),(0,[z8,z0,z1,z2,z5,z16,z6]),(1,[z0,z1,z215,z2,z4,z6])],[(0,[z11,z0,z1,z2,z4,z165,z6]),(0,[z0,z1,z480,z2,z4,z5,z6]),(0,[z481,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z482,z2,z4,z5,z6]),(0,[z0,z1,z37,z2,z5,z14,z6]),(0,[z10,z0,z1,z2,z478,z4,z6]),(0,[z0,z30,z96,z2,z4,z5,z6]),(0,[z425,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z17,z2,z4,z76,z6]),(0,[z0,z1,z2,z4,z16,z6,z22])],[(0,[z483,z0,z1,z2,z4,z5,z6]),(0,[z0,z138,z19,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z47,z6,z27]),(1,[z0,z1,z2,z4,z100,z6]),(1,[z0,z19,z1,z362,z2,z6])],[(0,[z0,z12,z1,z102,z2,z4,z6]),(0,[z33,z0,z1,z2,z4,z6,z27]),(0,[z484,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z29,z6,z359])],[(0,[z129,z0,z2,z4,z5,z85,z6]),(0,[z0,z1,z2,z164,z4,z6,z27]),(0,[z0,z1,z2,z4,z5,z6,z485])],[(0,[z10,z115,z0,z1,z2,z4,z6]),(0,[z0,z96,z1,z17,z2,z4,z6]),(0,[z0,z30,z19,z1,z2,z4,z6]),(0,[z0,z1,z486,z2,z4,z5,z6]),(0,[z0,z1,z2,z487,z4,z5,z6])],[(0,[z488,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z14,z6,z114])],[(1,[z0,z1,z2,z4,z489,z6]),(0,[z452,z0,z1,z2,z4,z6,z168]),(0,[z0,z12,z1,z2,z4,z6,z27])],[(0,[z8,z0,z1,z2,z5,z6,z114]),(1,[z0,z1,z234,z2,z4,z6]),(0,[z0,z490,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z305,z6]),(0,[z458,z0,z12,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z491,z6])],[(0,[z0,z1,z2,z4,z5,z6,z492]),(0,[z0,z1,z2,z4,z187,z16,z6]),(0,[z0,z1,z2,z4,z493,z5,z6])],[(0,[z1,z2,z4,z187,z5,z41,z6]),(0,[z35,z0,z13,z2,z4,z5,z6])],[(0,[z494,z0,z1,z2,z4,z5,z6]),(0,[z495,z0,z1,z2,z4,z5,z6]),(0,[z0,z117,z1,z2,z4,z5,z168])],[(0,[z0,z1,z163,z2,z4,z5,z6]),(1,[z115,z1,z102,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z496]),(0,[z274,z10,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z203]),(0,[z11,z0,z19,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z183,z5,z6])],[(0,[z0,z1,z2,z4,z5,z497,z6]),(0,[z8,z0,z1,z118,z2,z5,z6]),(0,[z0,z1,z17,z2,z4,z498,z6]),(0,[z99,z0,z1,z2,z4,z5,z22]),(0,[z345,z0,z19,z1,z2,z4,z6])],[(0,[z0,z82,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z96,z1,z2,z5,z14,z6]),(0,[z0,z1,z189,z2,z4,z5,z6]),(0,[z354,z8,z0,z1,z2,z5,z6])],[(0,[z127,z0,z1,z2,z103,z5,z6]),(0,[z499,z0,z1,z2,z4,z5,z6]),(0,[z35,z0,z19,z1,z2,z4,z6]),(0,[z0,z1,z332,z2,z4,z5,z6])],[(0,[z0,z12,z1,z2,z73,z4,z6]),(0,[z0,z1,z2,z5,z14,z6,z168]),(0,[z0,z1,z2,z4,z5,z6,z500])],[(0,[z7,z0,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z501]),(0,[z0,z1,z21,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z47,z41,z6])],[(0,[z502,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z70,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z503]),(0,[z0,z1,z17,z31,z2,z4,z6]),(1,[z186,z0,z2,z4,z16,z6]),(0,[z8,z0,z117,z1,z2,z5,z6])],[(1,[z0,z1,z2,z342,z5,z6]),(0,[z0,z1,z2,z5,z41,z14,z6]),(0,[z0,z1,z83,z2,z377,z5,z6]),(0,[z0,z1,z2,z5,z14,z6,z65])],[(0,[z10,z0,z36,z1,z2,z4,z6]),(1,[z437,z0,z1,z2,z4,z6]),(0,[z0,z504,z1,z2,z4,z5,z6]),(1,[z0,z12,z1,z2,z4,z6]),(0,[z0,z19,z1,z2,z4,z44,z6])],[(0,[z8,z10,z0,z1,z2,z5,z6]),(0,[z0,z12,z1,z2,z4,z41,z6]),(0,[z505,z11,z0,z1,z2,z4,z6]),(0,[z506,z0,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z283,z5,z6]),(0,[z124,z0,z1,z2,z53,z5,z6])],[(0,[z0,z1,z2,z4,z507,z5,z6]),(0,[z89,z28,z1,z2,z4,z5,z6]),(0,[z508,z0,z1,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z6,z27]),(0,[z9,z0,z1,z2,z4,z47,z6])],[(0,[z115,z0,z1,z102,z4,z5,z6]),(1,[z11,z0,z1,z2,z4,z6]),(1,[z0,z1,z334,z2,z4,z6]),(1,[z0,z19,z1,z2,z14,z6])],[(1,[z0,z1,z101,z2,z6,z27])],[(0,[z7,z0,z1,z2,z5,z14,z6]),(0,[z0,z1,z2,z4,z509,z5,z6]),(0,[z0,z19,z1,z2,z4,z5,z6])],[(0,[z34,z0,z1,z2,z4,z47,z6]),(0,[z0,z510,z1,z2,z4,z5,z6]),(0,[z0,z98,z12,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z6,z511])]],
   [[(0,[z61,z0,z1,z2,z4,z6,z27])],[(0,[z0,z512,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z282])],[(0,[z0,z1,z2,z4,z513,z5,z6]),(0,[z0,z19,z1,z2,z4,z103,z6]),(0,[z514,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z515])],[(1,[z0,z1,z2,z4,z63,z6]),(0,[z0,z516,z1,z2,z4,z5,z6]),(0,[z0,z117,z1,z2,z4,z47,z6])],[(0,[z0,z1,z37,z2,z4,z5,z6]),(0,[z99,z10,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z97,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z517]),(0,[z0,z1,z417,z2,z5,z14,z6]),(0,[z0,z1,z518,z2,z4,z5,z6]),(0,[z0,z1,z2,z107,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z519,z6]),(0,[z10,z0,z291,z1,z2,z4,z6]),(0,[z0,z1,z520,z2,z4,z5,z6]),(0,[z0,z12,z1,z118,z2,z4,z6])],[(1,[z127,z1,z2,z73,z5,z6]),(0,[z11,z0,z1,z2,z4,z41,z6]),(0,[z0,z1,z2,z4,z194,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z521])],[(0,[z129,z0,z1,z2,z4,z358,z6]),(0,[z0,z1,z2,z4,z104,z5,z6]),(0,[z8,z0,z1,z17,z2,z4,z6]),(0,[z459,z0,z1,z2,z4,z6,z27])],[(0,[z0,z1,z2,z4,z47,z62,z6]),(0,[z0,z1,z522,z17,z2,z4,z6])],[(0,[z115,z0,z19,z1,z2,z4,z6]),(0,[z10,z1,z2,z4,z5,z41,z6])],[(0,[z34,z0,z1,z2,z4,z16,z6]),(1,[z452,z0,z1,z2,z4,z6]),(0,[z186,z0,z1,z2,z4,z6,z27]),(0,[z0,z1,z2,z4,z5,z6,z72]),(0,[z8,z0,z1,z417,z2,z5,z6])],[(1,[z0,z1,z247,z2,z4,z6]),(0,[z11,z1,z2,z4,z187,z5,z6]),(0,[z8,z0,z19,z1,z2,z5,z6])],[(0,[z124,z0,z1,z17,z2,z4,z6]),(0,[z0,z523,z1,z2,z4,z5,z6]),(0,[z0,z12,z117,z1,z2,z4,z6]),(0,[z0,z524,z1,z2,z4,z5,z6])],[(0,[z525,z0,z1,z2,z4,z5,z6]),(0,[z127,z0,z19,z1,z2,z4,z6]),(1,[z0,z1,z94,z2,z4,z6]),(0,[z34,z0,z1,z2,z5,z14,z6]),(0,[z0,z12,z1,z2,z4,z62,z6]),(0,[z0,z1,z2,z526,z4,z5,z6]),(1,[z0,z1,z2,z4,z183,z6]),(0,[z0,z1,z2,z5,z527,z14,z6])],[],[(0,[z528,z0,z1,z2,z4,z5,z6]),(0,[z0,z117,z1,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z377,z5,z6]),(0,[z0,z1,z2,z4,z5,z147,z6]),(0,[z0,z1,z2,z529,z4,z5,z6])]],
   [[(0,[z10,z0,z1,z2,z4,z103,z6]),(0,[z0,z530,z1,z2,z4,z5,z6]),(0,[z99,z8,z0,z1,z2,z5,z6])],[(0,[z0,z1,z466,z17,z2,z4,z6]),(0,[z0,z1,z417,z2,z5,z6,z90]),(0,[z0,z1,z2,z4,z40,z5,z6])],[(0,[z0,z1,z2,z4,z47,z187,z6]),(0,[z0,z96,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z165,z5,z14,z6])],[(0,[z11,z0,z1,z118,z2,z4,z6]),(0,[z531,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z332,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z358,z6]),(0,[z28,z0,z1,z102,z4,z5,z6]),(0,[z0,z150,z1,z2,z164,z4,z6]),(0,[z0,z1,z2,z73,z4,z47,z6]),(0,[z0,z1,z2,z4,z5,z6,z359])],[(0,[z532,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z118,z104,z5,z6])],[(0,[z127,z0,z1,z2,z4,z6,z27]),(0,[z124,z0,z1,z2,z5,z14,z6]),(1,[z0,z1,z2,z4,z416,z6]),(0,[z0,z1,z2,z4,z40,z5,z27])],[(0,[z0,z12,z1,z2,z4,z187,z6]),(0,[z0,z1,z2,z47,z5,z14,z6]),(0,[z99,z0,z19,z1,z2,z4,z6]),(0,[z0,z1,z2,z5,z533,z14,z6]),(0,[z0,z1,z2,z4,z5,z6,z120])],[(0,[z0,z19,z1,z37,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z534,z6]),(0,[z341,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z17,z2,z164,z4,z6]),(0,[z0,z1,z2,z4,z5,z535,z6]),(0,[z0,z1,z17,z2,z400,z4,z6]),(0,[z0,z1,z536,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z51,z5,z6]),(0,[z11,z0,z117,z1,z2,z4,z6]),(0,[z0,z1,z24,z17,z2,z4,z6])],[(0,[z0,z1,z37,z17,z2,z4,z6]),(0,[z11,z0,z1,z2,z4,z62,z6]),(0,[z1,z2,z4,z5,z29,z6,z114]),(0,[z458,z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z323,z5,z6])],[(0,[z0,z1,z2,z4,z420,z5,z6])],[(0,[z0,z537,z1,z2,z4,z5,z6]),(0,[z0,z157,z12,z1,z2,z4,z6])],[(0,[z33,z0,z19,z1,z2,z4,z6]),(0,[z538,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z498,z6])],[(0,[z7,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z539,z2,z4,z5,z6]),(0,[z0,z1,z2,z540,z4,z5,z6]),(0,[z0,z1,z118,z2,z104,z5,z6]),(0,[z0,z1,z2,z165,z5,z6,z90])]],
   [[(0,[z0,z1,z2,z73,z4,z16,z6]),(0,[z0,z1,z2,z4,z5,z222,z6]),(1,[z0,z1,z134,z2,z14,z6])],[(0,[z0,z1,z2,z4,z5,z369,z6]),(0,[z35,z10,z0,z1,z2,z4,z6]),(0,[z541,z0,z1,z2,z4,z5,z6]),(0,[z542,z0,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z417,z2,z4,z6])],[(0,[z28,z0,z19,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z6,z543])],[(0,[z0,z1,z24,z2,z5,z14,z6])],[(0,[z11,z0,z1,z2,z4,z187,z6]),(0,[z544,z0,z1,z2,z4,z5,z6]),(0,[z329,z0,z12,z1,z2,z4,z6])],[(0,[z10,z0,z1,z37,z2,z4,z6]),(0,[z9,z7,z0,z1,z2,z4,z6]),(0,[z0,z1,z545,z2,z4,z5,z6]),(1,[z0,z1,z2,z16,z14,z6]),(0,[z0,z1,z417,z2,z4,z5,z6]),(0,[z0,z19,z1,z362,z2,z4,z6])],[(0,[z61,z10,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z546,z5,z6]),(0,[z0,z30,z1,z2,z4,z292,z6]),(0,[z0,z1,z2,z4,z5,z6,z382])],[(0,[z0,z1,z2,z547,z4,z5,z6]),(0,[z28,z0,z1,z2,z38,z5,z6]),(0,[z0,z1,z17,z2,z4,z6,z453]),(0,[z0,z1,z2,z4,z5,z6,z548]),(1,[z0,z1,z362,z2,z5,z6])],[(0,[z11,z8,z0,z1,z2,z5,z6]),(1,[z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z44,z6,z27])],[(0,[z0,z1,z549,z2,z4,z5,z6]),(1,[z8,z0,z1,z2,z5,z111])],[(0,[z28,z0,z1,z2,z4,z6,z27]),(1,[z10,z0,z1,z2,z14,z6])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z11,z0,z361,z1,z2,z4,z6]),(1,[z0,z19,z1,z2,z265,z6])],[(0,[z0,z1,z2,z4,z5,z278,z6]),(0,[z35,z8,z0,z1,z2,z5,z6]),(1,[z506,z0,z1,z2,z4,z6])],[(0,[z550,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z398,z2,z4,z6])],[(0,[z11,z0,z1,z417,z2,z4,z6]),(0,[z0,z395,z1,z2,z4,z5,z6]),(0,[z0,z1,z551,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z6,z393]),(0,[z0,z1,z2,z4,z6,z27,z72])]],
   [[(1,[z0,z1,z201,z2,z4,z6]),(0,[z0,z1,z17,z2,z69,z4,z6])],[(0,[z0,z1,z2,z4,z5,z552,z6]),(0,[z186,z10,z0,z1,z2,z4,z6]),(1,[z0,z1,z2,z5,z553,z6])],[(0,[z10,z0,z1,z2,z4,z165,z6]),(0,[z0,z1,z59,z2,z104,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z554]),(0,[z0,z436,z19,z1,z2,z4,z6])],[(0,[z8,z0,z1,z2,z76,z5,z6]),(0,[z0,z1,z2,z555,z4,z5,z6]),(0,[z91,z0,z1,z2,z4,z5,z6]),(0,[z61,z8,z0,z1,z2,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z14]),(0,[z0,z1,z2,z4,z5,z6,z285])],[(0,[z0,z1,z522,z2,z4,z5,z6])],[(0,[z0,z19,z1,z102,z2,z4,z6]),(1,[z0,z1,z2,z4,z16,z6]),(1,[z0,z215,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z556,z6])],[(0,[z0,z1,z557,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z5,z6,z168]),(0,[z0,z1,z558,z2,z4,z5,z6]),(0,[z0,z212,z12,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z22])],[(0,[z0,z559,z1,z2,z4,z5,z6]),(0,[z124,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z560,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z561]),(1,[z1,z2,z4,z5,z6,z300]),(0,[z0,z19,z1,z2,z4,z6,z27])],[(0,[z7,z0,z37,z2,z4,z5,z6]),(0,[z0,z562,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z20,z4,z47,z6]),(0,[z0,z1,z2,z4,z563,z5,z6]),(0,[z0,z1,z564,z17,z2,z4,z6]),(0,[z61,z0,z19,z1,z2,z4,z6])],[(1,[z0,z1,z2,z4,z6,z190])],[(0,[z0,z1,z2,z4,z5,z6,z565]),(0,[z0,z1,z2,z103,z76,z5,z6]),(0,[z0,z1,z2,z4,z566,z5,z6]),(1,[z34,z0,z59,z2,z5,z6]),(0,[z452,z0,z1,z2,z4,z5,z6])],[(0,[z127,z10,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z567,z6]),(0,[z0,z1,z2,z4,z5,z6,z408]),(0,[z0,z568,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z2,z20,z4,z6]),(0,[z0,z1,z466,z2,z4,z5,z6]),(0,[z0,z1,z417,z17,z2,z4,z6]),(0,[z8,z0,z1,z2,z239,z5,z6])],[(1,[z0,z1,z142,z2,z4,z6]),(0,[z10,z0,z19,z1,z2,z4,z6])],[(0,[z11,z0,z1,z24,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z569])]],
   [[(0,[z10,z0,z1,z21,z2,z4,z6]),(0,[z186,z0,z96,z2,z4,z5,z6]),(0,[z0,z1,z334,z2,z4,z5,z6]),(0,[z35,z0,z2,z4,z5,z85,z6]),(0,[z570,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z518,z2,z4,z6,z27])],[(1,[z0,z1,z2,z4,z571,z6]),(0,[z0,z1,z2,z4,z5,z572,z6]),(0,[z0,z1,z140,z2,z69,z4,z6]),(0,[z0,z1,z2,z4,z47,z6,z72]),(0,[z0,z1,z573,z2,z4,z5,z6])],[(0,[z468,z8,z0,z1,z2,z5,z6]),(1,[z8,z0,z1,z2,z222,z6]),(0,[z0,z1,z2,z4,z5,z6,z574]),(0,[z0,z1,z2,z4,z6,z121,z27])],[(0,[z10,z0,z1,z102,z2,z4,z6]),(0,[z0,z19,z1,z2,z73,z4,z6]),(0,[z0,z96,z1,z2,z4,z182,z6]),(0,[z0,z1,z2,z4,z104,z6,z27])],[(0,[z575,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z576,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z577]),(1,[z0,z152,z1,z2,z4,z6]),(0,[z186,z0,z19,z1,z2,z4,z6]),(0,[z0,z1,z261,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z578,z6]),(0,[z77,z0,z1,z2,z104,z5,z6]),(0,[z0,z1,z17,z191,z2,z4,z6])],[(0,[z579,z0,z1,z2,z4,z5,z6]),(0,[z137,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z194,z6]),(0,[z34,z0,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z20,z4,z16,z6]),(0,[z0,z1,z580,z2,z4,z5,z6]),(0,[z0,z12,z1,z2,z4,z6,z72]),(0,[z0,z1,z24,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z581])],[(0,[z10,z0,z1,z2,z4,z6,z27]),(0,[z0,z1,z2,z5,z553,z6,z22]),(0,[z0,z454,z1,z2,z4,z6,z27])],[(0,[z437,z28,z0,z1,z2,z4,z6]),(0,[z0,z1,z398,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z582,z16,z6]),(1,[z0,z1,z2,z4,z50,z6])],[(0,[z127,z8,z0,z1,z2,z5,z6]),(1,[z253,z1,z2,z4,z5,z6]),(0,[z0,z1,z583,z2,z4,z5,z6])],[(1,[z0,z1,z2,z584,z5,z6]),(0,[z8,z0,z1,z2,z103,z5,z6]),(0,[z0,z1,z2,z73,z4,z576,z6]),(0,[z0,z1,z2,z4,z5,z6,z585]),(0,[z0,z1,z580,z2,z5,z6,z168]),(1,[z0,z1,z417,z2,z6,z90]),(0,[z0,z1,z586,z2,z4,z5,z6])],[(1,[z328,z0,z1,z2,z4,z6]),(0,[z11,z0,z1,z2,z20,z4,z6]),(0,[z0,z117,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z85,z6,z27]),(0,[z0,z12,z1,z2,z4,z587,z6])],[(0,[z0,z588,z1,z2,z4,z5,z6])],[(0,[z589,z0,z1,z2,z4,z5,z6])],[(0,[z0,z590,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z16,z29,z6]),(1,[z0,z1,z2,z442,z5,z6]),(0,[z0,z96,z1,z2,z4,z6,z27]),(0,[z0,z1,z2,z591,z4,z5,z6])],[(0,[z0,z1,z560,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z592,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z593,z6]),(0,[z0,z1,z2,z4,z5,z6,z402]),(0,[z0,z1,z2,z5,z16,z14,z6])],[(0,[z10,z0,z1,z2,z73,z4,z6]),(0,[z0,z15,z1,z59,z2,z5,z6]),(0,[z0,z594,z1,z2,z4,z5,z6]),(0,[z390,z8,z0,z1,z2,z5,z6]),(0,[z0,z1,z595,z2,z5,z14,z6])],[(0,[z28,z10,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z187,z5,z6]),(0,[z89,z0,z1,z2,z4,z489,z6]),(0,[z0,z1,z17,z2,z4,z6,z111])],[(0,[z0,z1,z2,z596,z4,z5,z6])],[(0,[z11,z0,z1,z2,z4,z6,z72]),(0,[z0,z135,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z204,z5,z6]),(0,[z0,z597,z1,z2,z4,z5,z6])],[(0,[z34,z0,z1,z2,z4,z598,z6]),(0,[z0,z117,z1,z2,z5,z14,z6]),(0,[z0,z1,z2,z599,z4,z5,z6]),(0,[z0,z1,z2,z4,z50,z6,z27]),(1,[z0,z1,z176,z2,z4,z6])],[(0,[z0,z1,z2,z4,z600,z5,z6]),(0,[z0,z1,z2,z4,z601,z5,z6]),(0,[z0,z19,z1,z118,z2,z4,z6])],[(0,[z10,z0,z1,z2,z4,z41,z6]),(0,[z602,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z603]),(1,[z458,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z451,z6]),(0,[z0,z1,z2,z4,z5,z6,z453]),(1,[z0,z1,z2,z14,z6,z27])],[(0,[z0,z1,z604,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z16,z85,z6])],[(0,[z89,z1,z2,z4,z5,z6,z114]),(0,[z0,z1,z2,z605,z4,z5,z6]),(0,[z8,z0,z1,z536,z2,z5,z6])],[(0,[z7,z0,z1,z2,z4,z6,z27]),(0,[z0,z1,z2,z4,z16,z606,z6]),(0,[z0,z1,z375,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z587,z5,z6])],[(0,[z0,z607,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z608,z6]),(0,[z0,z1,z609,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z27,z22]),(0,[z610,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z611,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z612]),(0,[z8,z0,z1,z24,z2,z5,z6])],[(0,[z0,z613,z1,z2,z4,z5,z6]),(0,[z28,z8,z0,z1,z2,z5,z6]),(1,[z0,z1,z2,z53,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z48])],[(0,[z8,z33,z0,z1,z2,z5,z6]),(1,[z0,z1,z2,z4,z576,z6]),(1,[z0,z1,z261,z2,z4,z6]),(0,[z614,z0,z1,z2,z4,z5,z6])]],
   [[],[(0,[z0,z615,z1,z2,z4,z5,z6]),(0,[z89,z0,z12,z1,z2,z4,z6])],[(0,[z0,z1,z2,z616,z4,z5,z6])],[(0,[z0,z617,z1,z2,z4,z5,z6]),(0,[z618,z0,z1,z2,z5,z14,z6])],[(0,[z10,z0,z1,z118,z2,z4,z6]),(0,[z186,z0,z1,z2,z4,z244,z6])],[(0,[z89,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z619]),(0,[z0,z12,z1,z2,z4,z104,z6]),(0,[z0,z1,z2,z4,z5,z6,z620])],[(0,[z0,z1,z2,z621,z4,z5,z6]),(0,[z0,z1,z564,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z622,z5,z6]),(0,[z0,z1,z2,z73,z5,z14,z6]),(0,[z0,z30,z31,z2,z4,z5,z6]),(0,[z0,z1,z2,z44,z5,z14,z6])],[(0,[z0,z1,z2,z4,z58,z47,z6]),(0,[z0,z1,z2,z4,z5,z623,z6]),(0,[z0,z19,z1,z2,z4,z165,z6])],[(0,[z0,z1,z2,z4,z624,z5,z6]),(0,[z0,z19,z1,z2,z4,z187,z6]),(0,[z0,z1,z101,z2,z4,z5,z6])],[(0,[z0,z625,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z44,z5,z6,z72]),(0,[z8,z0,z1,z2,z20,z5,z6]),(0,[z626,z0,z1,z2,z4,z5,z6])],[(0,[z1,z102,z2,z4,z5,z29,z6]),(0,[z11,z0,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z627,z6]),(0,[z0,z628,z1,z17,z2,z4,z6])],[(1,[z9,z0,z1,z2,z4,z6]),(0,[z10,z0,z117,z1,z2,z4,z6]),(1,[z0,z1,z479,z2,z5,z6]),(0,[z0,z1,z31,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z16,z6,z90]),(1,[z0,z1,z2,z4,z144,z6])],[(0,[z10,z0,z1,z2,z4,z62,z6]),(1,[z0,z1,z2,z5,z95,z6]),(0,[z0,z78,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z606,z6]),(0,[z0,z1,z2,z104,z5,z14,z6]),(0,[z77,z0,z12,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z629]),(1,[z341,z0,z19,z2,z4,z6])],[(0,[z9,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z630,z2,z4,z5,z6]),(0,[z10,z10,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z47,z6,z22]),(0,[z506,z0,z19,z1,z2,z4,z6])],[(0,[z0,z631,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z632]),(0,[z8,z0,z1,z2,z4,z6,z27])]],
   [[(0,[z0,z1,z2,z4,z16,z16,z6]),(0,[z0,z1,z2,z4,z16,z6,z111])],[(1,[z399,z0,z1,z2,z4,z6]),(0,[z77,z11,z0,z1,z2,z4,z6]),(0,[z89,z0,z1,z2,z4,z5,z114]),(0,[z0,z1,z2,z4,z5,z633,z6]),(1,[z0,z395,z1,z2,z4,z6]),(1,[z0,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z634,z5,z6]),(0,[z635,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z62,z6,z382]),(0,[z0,z1,z2,z4,z5,z636,z6]),(1,[z0,z19,z1,z171,z2,z4])],[(0,[z399,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z637]),(0,[z34,z0,z1,z2,z4,z5,z6]),(0,[z34,z0,z1,z2,z76,z5,z6]),(0,[z0,z1,z2,z49,z5,z14,z6])],[(0,[z11,z0,z1,z2,z4,z104,z6]),(0,[z0,z1,z17,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z60,z16,z6]),(0,[z0,z1,z2,z4,z47,z40,z6]),(0,[z0,z12,z1,z2,z4,z6,z22]),(0,[z0,z1,z595,z2,z4,z5,z6]),(0,[z0,z19,z19,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z283,z5,z6]),(0,[z0,z1,z638,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z320,z6]),(1,[z11,z10,z1,z2,z4,z6]),(0,[z124,z0,z1,z2,z4,z6,z27]),(0,[z0,z1,z2,z4,z47,z6,z408]),(1,[z0,z12,z1,z17,z4,z6]),(0,[z277,z0,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z24,z2,z4,z6]),(1,[z0,z454,z1,z2,z4,z6])],[(0,[z0,z1,z2,z639,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z70,z6])],[(0,[z10,z0,z1,z2,z4,z187,z6]),(0,[z640,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z641,z5,z6]),(0,[z0,z1,z2,z5,z250,z6,z168]),(0,[z614,z0,z1,z17,z2,z4,z6]),(0,[z1,z2,z4,z5,z6,z300,z22])],[(0,[z0,z1,z31,z2,z4,z16,z6]),(0,[z0,z117,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z416,z6,z22]),(0,[z0,z19,z1,z2,z4,z6,z6])],[(0,[z0,z1,z2,z4,z5,z489,z6]),(0,[z366,z0,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z2,z4,z40,z6])],[(0,[z129,z0,z1,z2,z342,z5,z6]),(0,[z0,z117,z1,z2,z4,z5,z85]),(0,[z437,z0,z1,z17,z2,z4,z6]),(0,[z0,z98,z1,z83,z2,z4,z6]),(0,[z0,z1,z171,z2,z4,z40,z5]),(0,[z0,z1,z466,z2,z4,z6,z27])],[(0,[z129,z0,z12,z1,z2,z4,z6])],[(0,[z642,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z5,z14,z6])],[(0,[z0,z374,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z14,z6,z312])],[(0,[z0,z36,z1,z2,z4,z47,z6])],[(0,[z274,z124,z0,z1,z2,z4,z6]),(0,[z0,z1,z17,z2,z4,z85,z6]),(0,[z99,z0,z1,z2,z4,z5,z62]),(0,[z643,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z102,z2,z4,z63,z6]),(0,[z0,z13,z1,z2,z4,z47,z6]),(0,[z8,z0,z1,z2,z47,z5,z6]),(1,[z0,z117,z2,z4,z5,z85]),(0,[z0,z216,z1,z2,z4,z5,z6])]],
   [[(0,[z10,z0,z1,z417,z2,z4,z6]),(1,[z0,z1,z2,z4,z598,z6]),(0,[z186,z8,z0,z1,z2,z5,z6]),(0,[z0,z1,z644,z2,z4,z5,z6])],[(0,[z11,z0,z1,z2,z4,z6,z22]),(0,[z645,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z423,z5,z6])],[(0,[z7,z10,z0,z1,z2,z4,z6]),(0,[z0,z1,z646,z2,z4,z5,z6]),(0,[z0,z1,z24,z2,z4,z6,z27]),(0,[z0,z1,z2,z4,z5,z6,z111]),(0,[z0,z1,z2,z5,z14,z6,z27]),(0,[z0,z1,z2,z4,z6,z27,z612])],[(0,[z0,z1,z37,z2,z4,z6,z27]),(0,[z0,z1,z17,z2,z4,z14,z6])],[(0,[z11,z33,z0,z1,z2,z4,z6]),(0,[z11,z0,z1,z2,z438,z4,z6]),(0,[z0,z1,z398,z17,z2,z4,z6]),(0,[z0,z647,z1,z2,z4,z5,z6]),(0,[z532,z8,z0,z1,z2,z5,z6]),(0,[z8,z0,z1,z2,z5,z6,z27])],[(1,[z0,z1,z2,z4,z51,z6]),(0,[z0,z12,z1,z2,z164,z4,z6]),(0,[z618,z0,z1,z2,z4,z5,z6]),(0,[z0,z138,z1,z59,z2,z5,z6]),(0,[z8,z0,z13,z1,z2,z5,z6]),(0,[z648,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z649])],[(0,[z11,z0,z1,z2,z4,z40,z6]),(0,[z0,z1,z2,z650,z4,z5,z6]),(0,[z0,z1,z2,z651,z4,z5,z6])],[(0,[z115,z0,z1,z2,z4,z369,z6]),(0,[z8,z0,z96,z1,z2,z5,z6])],[(0,[z0,z1,z2,z73,z4,z5,z6]),(0,[z10,z0,z1,z2,z4,z6,z203]),(0,[z0,z96,z19,z1,z2,z4,z6]),(0,[z0,z12,z1,z171,z2,z4,z6]),(0,[z0,z318,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z652,z5,z6])],[(0,[z0,z36,z1,z2,z4,z16,z6]),(0,[z10,z0,z1,z2,z4,z497,z6]),(0,[z8,z124,z0,z1,z2,z5,z6]),(0,[z0,z1,z17,z2,z4,z47,z6]),(0,[z0,z653,z1,z2,z4,z5,z6])],[(1,[z286,z0,z1,z2,z4,z6])],[(0,[z0,z1,z247,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z598,z5,z6]),(0,[z0,z13,z1,z2,z4,z16,z6]),(0,[z0,z1,z83,z2,z4,z47,z6]),(0,[z77,z0,z15,z1,z2,z5,z6])],[(0,[z129,z0,z36,z2,z4,z5,z6]),(0,[z0,z19,z1,z2,z4,z41,z6]),(0,[z0,z1,z2,z20,z5,z14,z6])],[(0,[z0,z1,z2,z4,z5,z6,z654]),(0,[z124,z0,z1,z2,z4,z5,z29]),(0,[z0,z1,z2,z4,z292,z5,z6]),(0,[z8,z0,z1,z31,z2,z5,z6])],[(0,[z0,z1,z2,z4,z187,z6,z27]),(0,[z0,z1,z2,z655,z4,z5,z6]),(0,[z341,z0,z19,z1,z2,z4,z6])],[(0,[z458,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z104,z76,z5,z6]),(0,[z0,z1,z17,z83,z2,z4,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z656]),(1,[z188,z0,z1,z2,z4,z6]),(0,[z0,z1,z17,z2,z4,z6,z90]),(0,[z0,z1,z417,z2,z4,z165,z6]),(0,[z0,z1,z2,z4,z40,z6,z27])],[(1,[z372,z0,z1,z4,z5,z6]),(0,[z372,z0,z1,z4,z5,z6,z114]),(0,[z0,z12,z1,z2,z4,z76,z6]),(0,[z0,z1,z2,z4,z5,z533,z6])],[(0,[z0,z1,z2,z4,z5,z657,z6]),(1,[z0,z96,z69,z4,z5,z6])],[(0,[z11,z0,z1,z2,z164,z4,z6]),(0,[z0,z1,z658,z2,z4,z5,z6]),(0,[z89,z0,z1,z2,z4,z47,z6]),(0,[z0,z15,z12,z1,z2,z4,z6]),(0,[z0,z1,z417,z24,z2,z5,z6]),(0,[z481,z8,z0,z1,z2,z5,z6])],[(0,[z28,z115,z1,z2,z4,z5,z6]),(0,[z0,z96,z2,z4,z5,z85,z6]),(0,[z0,z30,z1,z2,z4,z439,z6]),(0,[z0,z1,z2,z4,z5,z439,z6]),(0,[z0,z1,z2,z4,z659,z5,z6])],[(0,[z7,z0,z19,z1,z2,z4,z6]),(1,[z0,z195,z1,z2,z4,z6]),(0,[z0,z1,z17,z2,z4,z16,z6])],[(0,[z0,z1,z2,z4,z5,z6,z660]),(0,[z502,z0,z1,z2,z4,z5,z6]),(0,[z8,z10,z0,z1,z2,z4,z6]),(0,[z11,z0,z1,z171,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z661]),(0,[z0,z628,z1,z2,z4,z5,z6])],[(1,[z0,z1,z163,z2,z4,z6]),(0,[z0,z152,z1,z2,z4,z16,z6]),(0,[z0,z1,z83,z2,z4,z16,z6]),(0,[z0,z19,z1,z2,z4,z6,z72])],[(0,[z0,z1,z2,z4,z5,z662,z6]),(0,[z0,z30,z1,z31,z4,z5,z6]),(0,[z0,z138,z1,z2,z4,z451,z6]),(1,[z8,z0,z1,z2,z47,z6]),(0,[z8,z0,z1,z2,z165,z5,z6]),(0,[z146,z0,z1,z2,z5,z14,z6])],[(0,[z0,z1,z2,z663,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z664,z6]),(0,[z505,z0,z1,z2,z4,z5,z6]),(0,[z0,z179,z1,z2,z4,z5,z6]),(0,[z0,z1,z83,z2,z5,z14,z6])],[(0,[z0,z1,z665,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z666]),(1,[z0,z1,z17,z4,z44,z6]),(0,[z0,z667,z1,z2,z4,z5,z6])],[(1,[z10,z1,z2,z4,z41,z6]),(0,[z0,z1,z2,z125,z4,z5,z6]),(0,[z0,z138,z2,z4,z76,z5,z6]),(0,[z34,z0,z1,z2,z4,z166,z6]),(0,[z0,z12,z13,z1,z2,z4,z6])],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z668,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z6,z27])],[(1,[z0,z2,z4,z5,z278,z6]),(0,[z0,z1,z17,z2,z4,z6,z114]),(0,[z669,z0,z1,z2,z4,z5,z6])],[(0,[z11,z0,z1,z2,z4,z76,z6]),(0,[z89,z0,z1,z2,z4,z16,z6]),(0,[z0,z1,z158,z2,z4,z16,z6])]],
   [[(0,[z188,z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z670,z2,z4,z5,z6])],[(0,[z434,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z16,z14,z6]),(0,[z0,z19,z1,z2,z4,z62,z6])],[(0,[z0,z1,z2,z4,z671,z5,z6]),(0,[z8,z8,z0,z1,z2,z5,z6]),(0,[z0,z19,z1,z2,z265,z5,z6])],[(0,[z10,z0,z1,z2,z4,z230,z6]),(0,[z0,z1,z2,z4,z5,z29,z6]),(0,[z0,z31,z2,z4,z5,z85,z6])],[(0,[z127,z1,z2,z73,z4,z5,z6]),(0,[z0,z12,z1,z31,z2,z4,z6]),(0,[z0,z1,z2,z4,z76,z47,z6]),(0,[z0,z1,z2,z4,z672,z5,z6]),(1,[z8,z0,z1,z2,z16,z6])],[(0,[z673,z0,z1,z2,z4,z5,z6]),(0,[z437,z0,z1,z2,z4,z5,z6]),(0,[z89,z1,z102,z2,z4,z5,z6]),(0,[z10,z0,z1,z2,z4,z6,z72]),(1,[z0,z13,z2,z4,z16,z6]),(0,[z0,z1,z417,z2,z4,z6,z27])],[(0,[z11,z0,z1,z2,z4,z608,z6])],[],[(0,[z514,z10,z0,z1,z2,z4,z6])],[(0,[z674,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z17,z2,z4,z6,z168]),(0,[z675,z0,z1,z2,z4,z5,z6]),(0,[z8,z0,z19,z1,z2,z4,z6])],[(0,[z11,z0,z13,z1,z2,z4,z6]),(0,[z186,z0,z2,z4,z5,z16,z6])],[(0,[z0,z1,z24,z2,z165,z5,z6]),(0,[z0,z1,z2,z4,z676,z5,z6])],[(0,[z129,z0,z1,z2,z4,z47,z6]),(0,[z11,z0,z96,z1,z2,z4,z6]),(0,[z8,z0,z12,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z553,z6])],[],[(0,[z11,z124,z0,z1,z2,z4,z6]),(0,[z124,z0,z19,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z527,z6]),(0,[z34,z0,z1,z2,z4,z6,z27]),(0,[z0,z195,z1,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z5,z85,z6]),(1,[z0,z1,z580,z2,z5,z6]),(0,[z0,z1,z2,z20,z4,z5,z6]),(0,[z0,z1,z2,z20,z4,z5,z14]),(0,[z399,z0,z1,z2,z4,z6,z27])],[(0,[z0,z1,z2,z677,z4,z5,z6])]],
   [[(0,[z0,z1,z398,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z76,z16,z6]),(0,[z0,z1,z2,z4,z582,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z678]),(0,[z0,z1,z24,z2,z4,z165,z6])],[(0,[z329,z28,z0,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z164,z5,z6]),(0,[z64,z0,z1,z17,z2,z4,z6])],[(0,[z0,z1,z679,z2,z4,z5,z6]),(0,[z11,z0,z1,z31,z2,z4,z6]),(1,[z0,z1,z2,z47,z14,z6]),(0,[z0,z1,z2,z4,z6,z27,z654]),(0,[z452,z0,z19,z1,z2,z4,z6])],[(1,[z0,z1,z251,z2,z4,z6]),(0,[z0,z1,z2,z4,z680,z5,z6]),(0,[z0,z1,z17,z59,z2,z4,z6]),(0,[z0,z117,z1,z2,z4,z6,z27]),(0,[z0,z386,z12,z1,z2,z4,z6]),(1,[z0,z1,z2,z4,z6,z267]),(0,[z0,z1,z2,z4,z5,z6,z681]),(0,[z0,z682,z1,z2,z4,z5,z6])],[(0,[z8,z0,z1,z171,z2,z5,z6]),(0,[z0,z1,z683,z2,z4,z5,z6])],[(0,[z0,z150,z1,z2,z4,z5,z6]),(1,[z0,z2,z4,z5,z6,z282]),(0,[z0,z19,z1,z417,z2,z4,z6])],[(0,[z0,z19,z1,z2,z4,z104,z6]),(0,[z0,z1,z2,z4,z5,z100,z6]),(0,[z0,z1,z2,z4,z684,z5,z6])],[(0,[z0,z685,z1,z2,z4,z5,z6]),(0,[z686,z0,z1,z2,z4,z5,z6])],[(0,[z129,z0,z1,z2,z4,z16,z6]),(0,[z0,z117,z1,z2,z67,z5,z6]),(0,[z99,z0,z12,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z244,z5,z6]),(0,[z687,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z571,z5,z6]),(0,[z688,z0,z1,z2,z4,z5,z6])],[(0,[z689,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z103,z47,z6])],[(0,[z99,z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z16,z6,z114]),(0,[z0,z1,z118,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z5,z305,z6])],[(0,[z0,z1,z31,z2,z5,z14,z6]),(1,[z0,z1,z2,z5,z250,z6])],[(0,[z186,z0,z2,z4,z5,z6,z168])],[(0,[z0,z1,z690,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z393]),(0,[z0,z192,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z691,z1,z2,z4,z5,z6]),(0,[z0,z1,z692,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z90]),(0,[z0,z1,z2,z5,z14,z6,z6])],[(0,[z217,z0,z1,z2,z4,z5,z6]),(0,[z218,z0,z1,z2,z4,z5,z6]),(0,[z11,z34,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z693,z4,z5,z6]),(1,[z0,z12,z1,z4,z6,z72]),(0,[z694,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z695,z5,z6])],[(0,[z0,z1,z2,z4,z696,z5,z6]),(0,[z0,z1,z410,z2,z4,z5,z6]),(0,[z0,z1,z2,z697,z4,z5,z6]),(0,[z0,z698,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z5,z6,z6])],[(0,[z0,z117,z1,z2,z4,z106,z6]),(0,[z0,z12,z12,z1,z2,z4,z6]),(0,[z699,z0,z1,z2,z4,z5,z6])],[(0,[z129,z0,z1,z2,z4,z571,z6]),(0,[z10,z0,z1,z2,z4,z104,z6]),(0,[z186,z0,z31,z2,z4,z5,z6]),(0,[z0,z19,z1,z2,z4,z6,z22])],[(0,[z0,z1,z2,z4,z584,z5,z6]),(0,[z0,z36,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z16,z6]),(0,[z0,z15,z1,z2,z4,z47,z6]),(0,[z8,z0,z1,z2,z44,z5,z6]),(0,[z0,z19,z1,z24,z2,z4,z6])],[],[(0,[z0,z1,z2,z4,z103,z16,z6]),(0,[z0,z1,z410,z2,z4,z103,z6]),(0,[z11,z8,z0,z1,z2,z4,z6]),(0,[z0,z1,z479,z2,z4,z5,z6]),(0,[z0,z13,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z16,z6,z168]),(1,[z0,z1,z375,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z700,z6]),(0,[z8,z0,z1,z2,z69,z5,z6]),(0,[z0,z1,z118,z2,z4,z16,z6]),(0,[z0,z1,z443,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z701]),(0,[z484,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z702]),(1,[z0,z113,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z442,z5,z6]),(1,[z99,z0,z1,z4,z5,z22]),(0,[z0,z19,z1,z2,z4,z40,z6])],[(0,[z0,z30,z12,z1,z2,z4,z6])],[(0,[z329,z0,z1,z2,z4,z5,z6]),(0,[z238,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z73,z76,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z190]),(0,[z0,z1,z140,z2,z4,z5,z6]),(0,[z703,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z259,z47,z6]),(0,[z0,z1,z118,z2,z5,z14,z6])],[(0,[z11,z0,z1,z2,z4,z6,z111])],[(0,[z129,z0,z1,z2,z584,z5,z6]),(0,[z0,z1,z704,z2,z4,z5,z6]),(0,[z0,z1,z17,z2,z2,z4,z6]),(0,[z0,z1,z2,z4,z705,z5,z6]),(0,[z286,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z706]),(1,[z7,z36,z2,z4,z5,z6]),(1,[z33,z1,z2,z103,z5,z6]),(1,[z274,z0,z1,z2,z4,z6]),(1,[z8,z10,z0,z1,z2,z6]),(0,[z0,z1,z2,z4,z5,z6,z114])],[(0,[z0,z36,z1,z2,z5,z14,z6]),(0,[z0,z1,z59,z2,z4,z47,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z8,z0,z1,z2,z5,z577]),(0,[z0,z1,z24,z2,z147,z6]),(0,[z0,z1,z2,z165,z6,z120])],[(0,[z115,z1,z102,z4,z5,z6]),(0,[z0,z1,z417,z2,z222,z6]),(0,[z0,z19,z1,z162,z2,z4]),(0,[z0,z215,z176,z2,z4,z6])],[(0,[z0,z1,z2,z584,z571,z6]),(0,[z0,z1,z2,z4,z707,z6]),(0,[z186,z0,z398,z2,z4,z6])],[(0,[z11,z286,z1,z2,z4,z6]),(0,[z9,z1,z2,z4,z411,z6]),(0,[z186,z0,z2,z4,z168,z27])],[(0,[z708,z0,z1,z2,z5,z6]),(0,[z0,z12,z1,z2,z377,z6])],[(0,[z89,z396,z1,z2,z4,z6]),(0,[z0,z1,z2,z709,z5,z6]),(0,[z710,z0,z1,z2,z5,z6]),(0,[z77,z0,z15,z1,z172,z6]),(0,[z0,z12,z1,z2,z711,z6]),(0,[z0,z1,z2,z20,z5,z712]),(0,[z0,z1,z2,z713,z6,z27])],[(0,[z0,z1,z2,z714,z4,z6]),(0,[z0,z1,z715,z2,z4,z6]),(0,[z186,z0,z2,z5,z250,z168])],[(0,[z1,z102,z4,z5,z6,z269]),(0,[z89,z1,z2,z4,z5,z716]),(0,[z396,z1,z2,z4,z606,z6]),(0,[z0,z98,z717,z2,z4,z6]),(0,[z506,z8,z0,z1,z2,z6])],[(0,[z399,z8,z0,z1,z2,z6]),(0,[z11,z0,z1,z2,z377,z6]),(0,[z0,z718,z1,z2,z4,z6]),(0,[z0,z117,z2,z4,z5,z719]),(0,[z0,z19,z1,z370,z2,z4]),(0,[z0,z19,z1,z2,z553,z6])],[(0,[z0,z1,z2,z4,z6,z720]),(0,[z186,z0,z2,z4,z168,z214])],[(0,[z7,z188,z1,z2,z4,z6])],[(0,[z11,z186,z0,z2,z4,z168]),(0,[z721,z0,z1,z2,z4,z6]),(0,[z0,z1,z479,z2,z47,z6]),(0,[z722,z1,z2,z4,z5,z6]),(0,[z0,z1,z362,z2,z47,z6])],[(0,[z253,z10,z1,z2,z4,z6]),(0,[z0,z1,z723,z2,z4,z6]),(0,[z0,z215,z724,z2,z4,z6])],[(0,[z274,z0,z1,z2,z14,z6]),(0,[z8,z0,z1,z2,z47,z111]),(0,[z0,z1,z2,z4,z6,z725]),(0,[z0,z82,z1,z466,z2,z6])],[(0,[z0,z2,z4,z268,z16,z85]),(0,[z0,z412,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z726,z6]),(0,[z8,z0,z727,z1,z2,z6])],[(0,[z0,z37,z215,z2,z4,z6]),(0,[z0,z1,z2,z45,z5,z6]),(0,[z0,z1,z2,z728,z4,z6]),(0,[z0,z1,z729,z2,z4,z6])],[(0,[z0,z1,z2,z400,z4,z6]),(0,[z0,z730,z1,z2,z4,z6]),(0,[z253,z8,z1,z2,z5,z6]),(0,[z0,z1,z101,z2,z6,z27])],[(0,[z0,z1,z2,z4,z731,z6])],[(0,[z732,z0,z1,z2,z5,z6]),(0,[z11,z253,z1,z2,z4,z6]),(0,[z0,z1,z362,z2,z6,z90]),(0,[z8,z0,z1,z2,z733,z6])],[(0,[z0,z1,z2,z4,z6,z734])],[(0,[z0,z1,z2,z4,z6,z735]),(0,[z0,z1,z4,z5,z736,z22]),(0,[z0,z737,z1,z2,z4,z6])],[(0,[z9,z7,z36,z2,z4,z6])],[(0,[z10,z1,z2,z4,z634,z6]),(0,[z11,z1,z2,z4,z738,z6]),(0,[z0,z1,z17,z4,z582,z6])],[(0,[z0,z1,z479,z2,z16,z6]),(0,[z0,z1,z2,z4,z739,z6]),(0,[z0,z1,z362,z2,z16,z6]),(0,[z0,z1,z17,z2,z20,z14]),(0,[z0,z19,z1,z2,z740,z6]),(0,[z0,z215,z362,z2,z5,z6])],[(0,[z0,z1,z2,z4,z439,z6]),(1,[z0,z741,z2,z5,z6]),(0,[z0,z1,z2,z4,z742,z6])],[(0,[z8,z0,z1,z2,z16,z111])],[(0,[z0,z1,z17,z2,z283,z6]),(0,[z452,z186,z0,z2,z4,z168]),(0,[z458,z0,z157,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z743]),(0,[z0,z1,z2,z244,z14,z6])],[(0,[z0,z744,z1,z2,z4,z6]),(0,[z10,z0,z745,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z746])],[(0,[z1,z17,z2,z4,z6,z300])],[(0,[z0,z1,z2,z489,z14,z6]),(0,[z0,z215,z83,z2,z4,z6])],[(0,[z9,z0,z291,z2,z4,z6]),(0,[z0,z117,z2,z4,z47,z85]),(0,[z8,z0,z1,z2,z747,z6]),(0,[z0,z1,z2,z4,z6,z453])]],
   [[(0,[z0,z1,z2,z4,z6,z748])],[(0,[z0,z1,z94,z2,z4,z6]),(0,[z0,z1,z2,z4,z749,z6]),(0,[z0,z750,z1,z2,z5,z6]),(0,[z0,z1,z2,z677,z5,z14]),(0,[z0,z1,z2,z4,z751,z6])],[(0,[z0,z441,z2,z4,z16,z6]),(0,[z0,z1,z2,z125,z752,z6]),(0,[z0,z1,z2,z47,z147,z6]),(0,[z0,z1,z753,z2,z4,z6]),(0,[z0,z1,z83,z2,z4,z267])],[(0,[z754,z0,z1,z2,z4,z6]),(0,[z755,z8,z0,z1,z2,z6])],[(0,[z0,z1,z2,z5,z756,z6]),(1,[z0,z1,z4,z5,z736])],[(0,[z0,z1,z757,z2,z4,z6]),(0,[z758,z8,z0,z1,z2,z6]),(0,[z0,z1,z2,z4,z759,z6]),(0,[z0,z2,z447,z4,z16,z6])],[],[(0,[z10,z0,z1,z362,z2,z6]),(0,[z77,z11,z0,z15,z1,z6]),(0,[z0,z96,z334,z69,z4,z6]),(0,[z0,z1,z2,z377,z6,z27])],[(0,[z0,z1,z2,z4,z5,z719])],[(0,[z0,z1,z17,z112,z4,z6])],[(0,[z0,z1,z2,z305,z14,z6]),(0,[z0,z12,z1,z101,z2,z6])],[(0,[z0,z1,z2,z4,z760,z6]),(0,[z0,z117,z2,z4,z16,z85]),(0,[z0,z195,z2,z4,z5,z85]),(0,[z0,z597,z2,z4,z47,z6]),(0,[z0,z1,z2,z67,z323,z6])],[(0,[z538,z0,z2,z4,z16,z6]),(0,[z253,z1,z2,z4,z47,z6])],[(0,[z0,z1,z2,z584,z47,z6]),(0,[z761,z0,z1,z2,z5,z6]),(0,[z484,z0,z1,z2,z4,z190]),(0,[z0,z215,z2,z4,z6,z114])],[(0,[z11,z0,z1,z101,z2,z6]),(0,[z762,z1,z2,z4,z6,z27])],[(0,[z0,z1,z2,z591,z4,z27]),(0,[z341,z0,z2,z265,z5,z6])],[(0,[z0,z763,z1,z2,z4,z6]),(0,[z0,z764,z1,z2,z4,z6]),(0,[z10,z0,z1,z2,z95,z6]),(0,[z0,z1,z2,z166,z14,z6])],[(0,[z372,z0,z1,z4,z47,z6]),(0,[z765,z1,z2,z4,z5,z6]),(0,[z0,z386,z1,z2,z587,z6])],[(0,[z0,z1,z2,z4,z766,z6]),(0,[z0,z1,z2,z292,z14,z6]),(0,[z458,z8,z0,z1,z2,z6])],[(0,[z25,z186,z0,z2,z4,z6]),(0,[z0,z1,z767,z2,z4,z6]),(0,[z0,z1,z768,z2,z5,z6])],[(0,[z762,z1,z2,z4,z6,z214]),(0,[z253,z1,z2,z5,z553,z6]),(0,[z8,z0,z1,z134,z2,z14]),(0,[z0,z1,z134,z2,z14,z6]),(0,[z8,z0,z1,z2,z40,z27])],[(0,[z0,z333,z2,z4,z47,z6])],[(0,[z0,z1,z769,z2,z4,z6]),(0,[z0,z1,z362,z2,z265,z6])],[],[(0,[z253,z1,z2,z4,z16,z6])],[(0,[z0,z1,z2,z584,z16,z6]),(0,[z0,z1,z2,z4,z770,z6]),(0,[z0,z771,z1,z2,z4,z6]),(0,[z0,z1,z2,z100,z14,z6])],[(0,[z0,z1,z772,z2,z4,z6]),(0,[z0,z19,z1,z362,z2,z6]),(0,[z0,z773,z215,z2,z4,z6])],[(0,[z0,z1,z2,z4,z774,z6]),(0,[z1,z2,z4,z16,z6,z300]),(0,[z99,z0,z1,z45,z5,z22])],[(0,[z0,z775,z1,z2,z4,z6]),(0,[z0,z1,z2,z776,z4,z6]),(0,[z11,z372,z0,z1,z4,z6]),(0,[z0,z1,z2,z4,z777,z6])],[(0,[z0,z1,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z778,z6]),(0,[z372,z0,z1,z4,z16,z6]),(0,[z396,z1,z2,z4,z29,z6]),(0,[z0,z779,z1,z2,z4,z6]),(0,[z780,z0,z1,z2,z4,z6]),(0,[z0,z781,z1,z2,z4,z6])],[(0,[z0,z782,z1,z2,z4,z6]),(0,[z0,z150,z1,z2,z14,z6]),(0,[z33,z0,z215,z2,z4,z6]),(0,[z10,z0,z1,z479,z2,z6]),(0,[z11,z0,z1,z2,z783,z6]),(0,[z0,z1,z2,z4,z6,z784]),(0,[z8,z0,z1,z2,z5,z111])],[(0,[z10,z0,z1,z2,z14,z6]),(0,[z99,z0,z1,z2,z4,z267])]],
   [[(0,[z8,z0,z1,z334,z2,z6]),(0,[z0,z1,z2,z4,z305,z6]),(0,[z0,z1,z2,z4,z785,z6])],[(0,[z0,z1,z4,z6,z786,z72])],[(0,[z0,z1,z2,z4,z787,z6]),(0,[z788,z0,z1,z2,z4,z6])],[(0,[z0,z19,z1,z2,z95,z6]),(0,[z0,z789,z1,z2,z4,z6]),(0,[z790,z1,z2,z4,z5,z6]),(0,[z0,z215,z2,z4,z265,z6])],[(0,[z0,z1,z2,z791,z5,z6]),(0,[z0,z1,z201,z2,z4,z6]),(0,[z0,z1,z792,z2,z4,z6]),(0,[z8,z0,z1,z2,z793,z6]),(0,[z0,z1,z101,z466,z2,z6])],[(0,[z9,z8,z0,z1,z2,z6]),(0,[z0,z1,z794,z2,z4,z6]),(0,[z0,z19,z1,z2,z265,z27])],[(0,[z0,z1,z2,z342,z6,z27]),(0,[z0,z1,z795,z2,z53,z6]),(0,[z0,z1,z2,z4,z796,z6])],[(0,[z0,z1,z2,z4,z797,z6])],[(0,[z0,z1,z2,z4,z6,z798]),(0,[z0,z12,z2,z4,z278,z6])],[(0,[z0,z215,z2,z4,z5,z6])],[(0,[z11,z33,z1,z2,z103,z6]),(0,[z8,z0,z1,z2,z6,z359]),(0,[z0,z195,z1,z171,z2,z4]),(0,[z0,z1,z171,z799,z2,z4])],[(0,[z800,z0,z1,z2,z4,z6]),(0,[z0,z1,z801,z2,z4,z6]),(0,[z0,z375,z2,z4,z76,z6]),(0,[z0,z1,z2,z4,z802,z6])],[(0,[z10,z0,z117,z2,z4,z85]),(0,[z11,z0,z2,z4,z278,z6]),(0,[z0,z803,z1,z2,z4,z6]),(0,[z0,z17,z2,z4,z6,z804])],[(0,[z0,z1,z2,z711,z5,z6]),(0,[z10,z271,z1,z2,z4,z6]),(0,[z0,z1,z805,z2,z16,z6]),(0,[z8,z0,z1,z2,z6,z120]),(0,[z341,z0,z98,z2,z4,z6])],[(0,[z0,z1,z2,z4,z806,z6]),(0,[z0,z1,z2,z4,z807,z6])],[(0,[z0,z138,z17,z2,z76,z6]),(0,[z0,z12,z1,z2,z147,z6]),(0,[z8,z0,z1,z2,z400,z6])],[(0,[z0,z1,z2,z4,z808,z6]),(0,[z809,z0,z1,z2,z4,z6]),(0,[z0,z1,z176,z4,z44,z6])],[(0,[z0,z1,z2,z5,z810,z6]),(0,[z811,z0,z1,z2,z4,z6]),(0,[z0,z19,z1,z479,z2,z6]),(0,[z812,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z813,z6]),(0,[z0,z19,z1,z2,z14,z6]),(0,[z8,z0,z19,z1,z171,z2])],[(0,[z11,z0,z1,z2,z147,z6]),(0,[z8,z0,z2,z5,z278,z6])],[(0,[z0,z1,z2,z4,z6,z786])],[(0,[z0,z1,z795,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z814]),(0,[z0,z1,z2,z4,z815,z6]),(0,[z0,z19,z1,z2,z816,z6])],[(0,[z0,z30,z12,z31,z4,z6]),(0,[z0,z1,z2,z4,z40,z408]),(0,[z0,z817,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z222,z6]),(0,[z0,z1,z4,z6,z818,z27])],[(0,[z0,z19,z1,z2,z14,z27])],[(0,[z0,z1,z819,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z820])],[(0,[z8,z0,z1,z2,z323,z6])],[(0,[z0,z1,z2,z4,z194,z6]),(1,[z0,z821,z1,z5,z6])],[(0,[z0,z1,z2,z4,z822,z6]),(0,[z0,z1,z2,z4,z823,z6]),(0,[z11,z341,z0,z2,z4,z6]),(0,[z0,z824,z1,z2,z4,z6])],[(0,[z0,z1,z2,z5,z825,z6]),(0,[z0,z2,z16,z14,z85,z6]),(0,[z826,z0,z1,z2,z14,z6])],[(0,[z64,z1,z102,z2,z4,z6]),(0,[z0,z1,z827,z2,z4,z6]),(0,[z0,z1,z2,z5,z828,z6]),(0,[z0,z135,z2,z4,z143,z6]),(0,[z0,z1,z829,z2,z4,z6]),(0,[z8,z286,z0,z1,z2,z6])],[(0,[z0,z375,z31,z2,z4,z6]),(0,[z0,z1,z2,z5,z6,z712])],[(0,[z188,z1,z2,z4,z187,z6]),(0,[z0,z12,z2,z4,z6,z282]),(0,[z0,z19,z830,z2,z4,z6])]],
   [[(0,[z0,z1,z2,z831,z5,z6]),(0,[z0,z832,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z833,z6]),(0,[z452,z0,z1,z2,z834,z6])],[(0,[z0,z195,z1,z2,z4,z168]),(0,[z0,z835,z1,z2,z14,z6]),(0,[z0,z836,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z736])],[(0,[z0,z1,z247,z2,z4,z6])],[(0,[z11,z0,z2,z4,z6,z282]),(1,[z0,z215,z2,z265,z6])],[(0,[z11,z1,z191,z2,z4,z6]),(0,[z0,z1,z2,z4,z837,z6])],[(0,[z838,z0,z1,z2,z4,z6])],[(0,[z0,z1,z839,z2,z4,z6]),(0,[z0,z1,z840,z2,z4,z6]),(0,[z0,z1,z17,z2,z45,z6])],[(0,[z372,z0,z135,z4,z5,z6])],[(0,[z0,z841,z1,z2,z4,z6])],[(0,[z0,z1,z842,z2,z283,z6]),(0,[z0,z1,z2,z4,z71,z27]),(0,[z0,z843,z1,z2,z4,z6])],[(0,[z25,z0,z2,z4,z85,z6]),(0,[z0,z98,z1,z2,z844,z6]),(0,[z8,z0,z2,z5,z6,z282]),(0,[z452,z341,z0,z2,z4,z6])],[(0,[z8,z10,z1,z2,z41,z6]),(0,[z0,z1,z845,z17,z2,z6])],[(0,[z846,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z847,z6]),(0,[z0,z1,z580,z2,z848,z6]),(0,[z0,z1,z118,z104,z5,z6])],[(0,[z849,z0,z2,z4,z5,z6]),(0,[z274,z0,z850,z2,z4,z6]),(0,[z0,z1,z595,z104,z5,z6])],[(0,[z0,z1,z2,z851,z5,z6]),(0,[z0,z1,z2,z4,z6,z852])],[(0,[z0,z1,z2,z853,z5,z6]),(0,[z481,z0,z1,z239,z5,z6]),(0,[z0,z1,z466,z2,z147,z6])],[(0,[z0,z1,z2,z358,z14,z6]),(0,[z0,z1,z2,z5,z854,z6]),(0,[z0,z855,z2,z4,z5,z6]),(0,[z0,z1,z2,z95,z6,z27]),(0,[z0,z138,z2,z76,z6,z27]),(0,[z0,z856,z1,z2,z4,z6])],[(0,[z0,z117,z2,z5,z14,z85]),(0,[z0,z1,z2,z4,z6,z857])],[(0,[z0,z1,z858,z2,z5,z6])],[(0,[z0,z1,z2,z4,z576,z6]),(0,[z89,z135,z2,z4,z5,z114]),(0,[z0,z1,z2,z859,z4,z6]),(0,[z0,z1,z2,z4,z860,z6])],[(0,[z127,z1,z2,z861,z5,z6]),(0,[z372,z0,z1,z5,z95,z6]),(0,[z699,z0,z2,z4,z16,z6])],[(0,[z0,z862,z1,z2,z5,z6]),(0,[z392,z0,z15,z1,z5,z6]),(0,[z863,z0,z1,z2,z4,z6]),(0,[z11,z0,z1,z2,z864,z6]),(0,[z0,z96,z69,z4,z47,z6]),(0,[z0,z1,z2,z4,z865,z6]),(0,[z0,z1,z2,z4,z866,z6]),(0,[z0,z1,z560,z2,z423,z6]),(0,[z0,z1,z17,z4,z6,z121])],[(0,[z399,z0,z1,z2,z53,z6]),(0,[z867,z0,z1,z2,z5,z6]),(0,[z34,z0,z59,z2,z598,z6]),(0,[z0,z19,z1,z2,z20,z14])],[(0,[z186,z0,z2,z4,z5,z407]),(0,[z8,z0,z12,z1,z6,z72]),(0,[z0,z1,z2,z4,z868,z6])],[(0,[z11,z115,z1,z102,z4,z6]),(0,[z0,z1,z2,z4,z869,z6]),(0,[z0,z1,z2,z4,z870,z6]),(0,[z8,z0,z817,z1,z2,z6])],[(0,[z129,z12,z37,z2,z4,z6]),(0,[z0,z19,z1,z2,z283,z6]),(0,[z871,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z872,z6]),(0,[z0,z1,z2,z873,z4,z6]),(0,[z127,z1,z2,z5,z6,z65]),(0,[z10,z0,z1,z2,z874,z6]),(0,[z875,z0,z215,z2,z4,z6])],[(0,[z0,z247,z2,z4,z76,z6]),(0,[z11,z1,z2,z4,z420,z6])],[(0,[z0,z12,z1,z2,z342,z6])],[(0,[z286,z1,z2,z4,z41,z6]),(0,[z0,z876,z1,z2,z5,z6]),(0,[z0,z1,z109,z69,z4,z6]),(0,[z0,z152,z1,z4,z6,z178])],[(0,[z10,z0,z1,z2,z877,z6]),(0,[z0,z1,z17,z2,z377,z6]),(0,[z253,z1,z2,z5,z14,z6]),(0,[z0,z1,z2,z671,z5,z14])],[(0,[z0,z1,z878,z4,z5,z6])]],
   [[(0,[z0,z879,z1,z2,z4,z6]),(0,[z115,z1,z102,z4,z6,z27])],[(0,[z10,z0,z1,z2,z250,z6]),(0,[z0,z96,z69,z4,z16,z6]),(0,[z0,z1,z2,z4,z880,z6]),(0,[z0,z1,z2,z4,z6,z881]),(0,[z8,z0,z1,z2,z5,z712]),(0,[z341,z0,z19,z2,z4,z6])],[(0,[z0,z1,z2,z882,z5,z6]),(0,[z0,z1,z2,z63,z14,z6]),(0,[z0,z1,z2,z4,z883,z6]),(0,[z8,z0,z1,z884,z2,z6])],[(0,[z0,z885,z2,z4,z5,z6]),(0,[z10,z0,z1,z118,z104,z6]),(0,[z372,z0,z1,z5,z14,z6]),(0,[z345,z0,z215,z2,z4,z6])],[(0,[z0,z1,z2,z4,z886,z6]),(0,[z506,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z887]),(0,[z399,z0,z1,z2,z4,z6]),(0,[z0,z395,z1,z2,z4,z6]),(0,[z11,z888,z0,z2,z4,z6]),(0,[z0,z2,z4,z47,z592,z6])],[(0,[z129,z37,z2,z4,z358,z6]),(0,[z8,z0,z1,z2,z63,z6]),(0,[z0,z821,z1,z104,z5,z6]),(0,[z341,z0,z19,z2,z4,z27])],[(0,[z0,z1,z17,z4,z6,z151]),(0,[z0,z1,z189,z2,z323,z6])],[(0,[z0,z12,z1,z17,z4,z6])],[(0,[z0,z1,z889,z4,z5,z6]),(0,[z0,z1,z2,z4,z890,z6]),(0,[z0,z1,z2,z14,z6,z267])],[(0,[z0,z1,z2,z891,z5,z6]),(0,[z8,z0,z1,z251,z2,z6]),(0,[z0,z1,z2,z4,z892,z6]),(0,[z0,z2,z47,z16,z14,z6]),(0,[z452,z0,z1,z2,z893,z6]),(0,[z0,z894,z1,z2,z4,z6])],[(0,[z28,z286,z1,z2,z4,z6]),(0,[z0,z1,z895,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z896])],[(0,[z0,z1,z897,z2,z4,z6]),(0,[z0,z1,z2,z283,z6,z27]),(0,[z0,z1,z2,z4,z898,z6]),(0,[z0,z192,z215,z2,z4,z6])],[(0,[z115,z1,z17,z102,z4,z6]),(0,[z0,z2,z4,z50,z6,z168]),(0,[z506,z341,z0,z2,z4,z6])],[(0,[z8,z0,z1,z2,z451,z6])],[(0,[z0,z1,z2,z5,z14,z6])],[(0,[z1,z2,z4,z5,z6,z300]),(0,[z0,z1,z2,z4,z6,z899]),(0,[z0,z1,z417,z2,z6,z130])],[(0,[z0,z1,z2,z4,z6,z900]),(0,[z0,z1,z2,z40,z147,z27])],[],[(0,[z0,z1,z2,z901,z5,z6]),(0,[z0,z902,z2,z4,z5,z6]),(0,[z0,z1,z903,z2,z4,z6]),(0,[z34,z0,z59,z2,z5,z6]),(0,[z0,z1,z904,z2,z4,z6]),(0,[z99,z253,z1,z4,z5,z6])],[(0,[z25,z0,z1,z2,z14,z6]),(0,[z11,z687,z1,z2,z4,z6]),(0,[z0,z12,z1,z580,z2,z6]),(0,[z0,z19,z1,z2,z250,z6])],[(0,[z0,z1,z142,z2,z4,z6]),(0,[z0,z1,z2,z4,z905,z6]),(0,[z0,z1,z2,z906,z5,z6]),(0,[z0,z1,z17,z251,z4,z6]),(0,[z0,z1,z2,z4,z907,z6])],[(0,[z0,z1,z2,z4,z6,z908]),(0,[z909,z0,z1,z2,z5,z6]),(0,[z0,z19,z1,z118,z104,z6])],[(0,[z0,z1,z2,z4,z6,z910]),(0,[z0,z1,z2,z4,z911,z6]),(0,[z0,z1,z2,z478,z165,z6]),(0,[z0,z96,z479,z69,z5,z6]),(0,[z0,z1,z2,z4,z6,z912]),(0,[z8,z0,z1,z2,z4,z408])],[(0,[z11,z0,z1,z580,z2,z6]),(0,[z0,z1,z2,z4,z6,z913])],[(0,[z0,z1,z914,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z915]),(0,[z127,z1,z2,z73,z6,z27]),(0,[z0,z1,z580,z17,z2,z6]),(0,[z0,z1,z2,z144,z14,z6])],[(0,[z0,z15,z821,z1,z5,z6])],[(0,[z186,z0,z375,z2,z4,z6])],[(0,[z0,z916,z1,z2,z4,z6]),(0,[z0,z1,z2,z917,z4,z6])],[(0,[z11,z0,z1,z2,z38,z6]),(0,[z0,z1,z2,z4,z6,z918]),(0,[z0,z1,z2,z4,z919,z6]),(0,[z0,z96,z17,z69,z4,z6]),(0,[z920,z0,z1,z2,z4,z6]),(0,[z921,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z922,z6]),(0,[z0,z1,z2,z4,z6,z923])],[(0,[z0,z1,z2,z5,z924,z6]),(0,[z0,z1,z2,z925,z5,z6]),(0,[z926,z0,z1,z2,z14,z6]),(0,[z0,z1,z2,z4,z848,z6])],[(0,[z437,z0,z1,z2,z927,z6]),(0,[z1,z2,z861,z4,z5,z6]),(0,[z10,z0,z850,z2,z4,z6])]],
   [[(0,[z277,z1,z102,z2,z4,z6]),(0,[z0,z1,z2,z4,z928,z6]),(0,[z1,z2,z5,z553,z6,z300])],[(0,[z0,z1,z2,z929,z5,z6]),(0,[z930,z0,z1,z2,z4,z6]),(0,[z0,z135,z4,z5,z6,z151]),(0,[z253,z1,z4,z5,z62,z6])],[(0,[z758,z0,z1,z2,z4,z6])],[(0,[z129,z258,z2,z4,z5,z6]),(0,[z8,z0,z931,z1,z2,z6]),(0,[z0,z1,z367,z2,z165,z6]),(0,[z437,z1,z191,z2,z4,z6]),(0,[z0,z1,z932,z2,z4,z6])],[(0,[z188,z0,z1,z2,z4,z6]),(0,[z0,z375,z2,z4,z85,z6])],[(0,[z8,z0,z19,z1,z2,z111])],[],[(0,[z28,z0,z1,z251,z4,z6]),(0,[z28,z1,z163,z164,z4,z6]),(0,[z0,z933,z1,z2,z5,z6]),(0,[z452,z0,z1,z580,z2,z6]),(0,[z0,z454,z1,z101,z2,z6])],[(0,[z0,z1,z2,z4,z6,z934])],[(0,[z0,z1,z935,z2,z4,z6]),(0,[z8,z0,z1,z2,z100,z6]),(0,[z0,z1,z2,z4,z936,z6]),(0,[z0,z436,z215,z2,z4,z6])],[(0,[z0,z2,z4,z937,z278,z6]),(0,[z0,z1,z2,z5,z6,z938]),(0,[z0,z117,z17,z2,z4,z85])],[(0,[z0,z1,z163,z2,z4,z6]),(0,[z0,z1,z2,z4,z939,z6]),(0,[z0,z940,z1,z2,z4,z6]),(0,[z0,z12,z1,z455,z4,z6]),(0,[z0,z19,z1,z2,z4,z227])],[(0,[z0,z135,z19,z2,z4,z6])],[(0,[z0,z1,z2,z4,z941,z6]),(0,[z0,z1,z2,z5,z942,z6]),(0,[z0,z943,z1,z2,z4,z6]),(0,[z0,z1,z2,z5,z6,z913]),(0,[z0,z944,z215,z2,z4,z6])],[(0,[z129,z286,z1,z2,z4,z6]),(0,[z0,z945,z1,z2,z4,z6]),(0,[z122,z8,z0,z1,z2,z5]),(0,[z8,z0,z1,z2,z489,z6]),(0,[z0,z195,z1,z2,z4,z27]),(0,[z946,z0,z1,z2,z4,z6])],[(0,[z0,z195,z1,z167,z2,z4]),(0,[z642,z0,z2,z4,z47,z6]),(0,[z0,z12,z1,z4,z6,z394]),(0,[z0,z1,z2,z14,z6,z27])],[(0,[z0,z1,z2,z5,z947,z6]),(0,[z0,z1,z2,z4,z948,z6]),(0,[z10,z1,z2,z4,z41,z6]),(0,[z11,z8,z0,z1,z2,z111]),(0,[z0,z1,z2,z740,z5,z6])],[(0,[z0,z113,z12,z1,z2,z6])],[(0,[z0,z1,z2,z949,z5,z6]),(1,[z0,z950,z4,z5,z6]),(0,[z0,z19,z850,z2,z4,z6])],[(0,[z115,z1,z4,z5,z6,z110]),(0,[z0,z1,z2,z861,z5,z6]),(0,[z0,z1,z2,z4,z951,z6]),(0,[z0,z215,z2,z4,z165,z6])],[(0,[z0,z1,z952,z2,z4,z6]),(0,[z452,z0,z1,z2,z4,z408]),(0,[z0,z1,z17,z2,z783,z6]),(0,[z8,z765,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z953,z6]),(0,[z0,z1,z2,z53,z5,z6]),(0,[z0,z954,z1,z2,z4,z6]),(0,[z0,z1,z2,z14,z6,z214]),(0,[z0,z1,z955,z2,z4,z6]),(0,[z0,z1,z2,z20,z14,z27])],[(0,[z0,z1,z2,z20,z47,z14])],[(0,[z0,z1,z2,z4,z956,z6]),(0,[z0,z30,z31,z4,z47,z6]),(0,[z0,z1,z2,z4,z6,z957]),(0,[z8,z0,z1,z958,z5,z6]),(0,[z0,z1,z959,z2,z4,z6])],[(0,[z0,z950,z69,z4,z5,z6]),(0,[z0,z1,z2,z4,z960,z6]),(0,[z0,z1,z2,z448,z4,z27]),(0,[z253,z2,z4,z5,z6,z282])],[(0,[z0,z1,z2,z4,z961,z6]),(0,[z0,z1,z17,z2,z53,z6]),(0,[z0,z13,z2,z4,z16,z6])],[(0,[z0,z1,z962,z2,z4,z6]),(0,[z0,z19,z215,z362,z2,z6])],[(0,[z28,z11,z1,z164,z4,z6]),(0,[z10,z643,z1,z2,z4,z6]),(0,[z396,z0,z2,z4,z85,z6]),(0,[z0,z1,z2,z4,z963,z6]),(0,[z0,z1,z2,z4,z964,z6]),(0,[z0,z1,z362,z2,z6,z27])],[(0,[z0,z1,z2,z4,z965,z6])],[(0,[z0,z1,z966,z2,z4,z6]),(0,[z8,z0,z1,z176,z2,z6])],[(0,[z8,z0,z1,z2,z6,z190]),(0,[z34,z0,z215,z2,z4,z6]),(0,[z0,z1,z2,z967,z14,z6])],[(0,[z0,z968,z1,z2,z4,z6]),(0,[z0,z1,z969,z2,z4,z6]),(0,[z0,z1,z2,z4,z970,z6]),(0,[z0,z1,z2,z47,z553,z6]),(0,[z0,z2,z4,z5,z6,z804])]],
   [[(0,[z0,z1,z2,z868,z14,z6])],[(0,[z0,z1,z2,z971,z5,z6]),(0,[z0,z972,z1,z2,z4,z6]),(0,[z973,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z67,z47,z6]),(0,[z0,z1,z845,z466,z2,z6]),(0,[z0,z1,z362,z2,z70,z6]),(0,[z341,z274,z0,z2,z4,z6])],[(0,[z9,z0,z1,z2,z4,z6]),(0,[z0,z1,z580,z2,z5,z6]),(0,[z0,z1,z741,z2,z5,z6]),(0,[z8,z0,z2,z16,z85,z6]),(0,[z0,z1,z2,z20,z16,z14]),(0,[z0,z1,z2,z4,z144,z6]),(0,[z0,z1,z974,z2,z4,z6])],[(0,[z0,z30,z31,z4,z16,z6]),(0,[z8,z0,z1,z2,z70,z111]),(0,[z0,z215,z2,z4,z6,z6])],[(0,[z0,z1,z2,z4,z6,z975]),(0,[z28,z1,z17,z164,z4,z6]),(0,[z0,z215,z102,z2,z4,z6]),(0,[z0,z1,z976,z4,z5,z6]),(0,[z0,z1,z171,z2,z4,z453]),(0,[z977,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z978,z6]),(0,[z0,z1,z417,z2,z265,z6])],[],[(0,[z0,z1,z251,z2,z4,z6]),(0,[z0,z384,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z979,z6]),(0,[z0,z185,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z6,z267])],[(0,[z0,z1,z17,z2,z4,z6]),(0,[z0,z1,z2,z4,z85,z408]),(0,[z0,z1,z2,z4,z980,z6]),(0,[z0,z1,z2,z416,z553,z6]),(0,[z0,z1,z2,z4,z981,z6]),(0,[z0,z19,z1,z171,z2,z4]),(0,[z0,z215,z2,z4,z6,z27])],[(0,[z982,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z983,z6]),(0,[z984,z0,z1,z2,z4,z6]),(0,[z985,z0,z1,z2,z4,z6]),(0,[z89,z12,z1,z2,z4,z114]),(0,[z0,z2,z4,z5,z6,z282]),(0,[z986,z0,z1,z2,z4,z6]),(0,[z0,z821,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z408,z168])],[(0,[z0,z987,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z320,z6]),(0,[z0,z1,z2,z4,z988,z6]),(0,[z0,z454,z1,z2,z4,z6]),(0,[z800,z0,z215,z2,z4,z6])],[(0,[z12,z1,z2,z4,z6,z300]),(0,[z0,z1,z2,z989,z5,z6]),(0,[z0,z454,z1,z2,z147,z6])],[(0,[z0,z990,z1,z2,z4,z6]),(0,[z28,z506,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z391,z27]),(0,[z11,z1,z2,z4,z6,z68]),(0,[z0,z1,z2,z67,z16,z6]),(0,[z341,z0,z215,z2,z4,z6])],[(0,[z129,z10,z37,z2,z4,z6]),(0,[z0,z1,z2,z991,z4,z6]),(0,[z0,z2,z4,z5,z6,z992]),(0,[z0,z215,z2,z4,z6,z214])],[(0,[z0,z1,z2,z4,z6,z993]),(0,[z0,z994,z1,z2,z4,z6]),(0,[z0,z1,z2,z995,z6,z267])],[(0,[z11,z0,z82,z1,z2,z6]),(0,[z0,z996,z1,z2,z4,z6])],[(0,[z0,z1,z2,z5,z250,z6]),(0,[z186,z396,z0,z2,z4,z6]),(0,[z0,z1,z2,z4,z997,z6])],[(0,[z0,z13,z247,z2,z4,z6]),(0,[z272,z0,z1,z2,z4,z453]),(0,[z0,z1,z17,z243,z4,z6]),(0,[z0,z19,z215,z2,z14,z6])],[(0,[z277,z1,z2,z4,z187,z6]),(0,[z274,z0,z1,z2,z53,z6]),(0,[z0,z1,z998,z2,z4,z6]),(0,[z8,z0,z1,z2,z183,z6]),(0,[z345,z0,z1,z362,z2,z6])],[(0,[z0,z247,z2,z4,z85,z6]),(0,[z11,z0,z2,z4,z770,z6])],[(0,[z0,z152,z1,z17,z4,z6]),(0,[z0,z12,z1,z4,z6,z72]),(0,[z0,z1,z24,z2,z265,z6])],[(0,[z0,z1,z2,z4,z999,z6]),(0,[z0,z1,z2,z442,z182,z6]),(0,[z0,z2,z4,z244,z16,z6]),(0,[z0,z1000,z2,z4,z5,z6]),(0,[z0,z1,z162,z2,z5,z14]),(0,[z0,z1001,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z598,z6])],[(0,[z0,z215,z2,z4,z41,z6]),(0,[z124,z1,z2,z4,z29,z359])],[(0,[z28,z1,z164,z283,z5,z6]),(0,[z0,z1,z1002,z2,z4,z6]),(0,[z1,z2,z4,z738,z5,z6]),(0,[z0,z1,z2,z4,z1003,z6]),(0,[z0,z2,z5,z553,z6,z282])],[(0,[z0,z1,z2,z4,z1004,z6])],[(0,[z0,z607,z2,z76,z5,z6]),(0,[z10,z1,z2,z4,z411,z6]),(0,[z124,z395,z1,z2,z4,z29])],[(0,[z0,z12,z1,z2,z125,z6]),(0,[z0,z1,z466,z2,z4,z453]),(0,[z253,z1,z2,z4,z6,z27])],[(0,[z0,z1,z2,z584,z6,z27]),(0,[z372,z10,z0,z1,z4,z6]),(0,[z186,z0,z19,z2,z4,z168])],[(0,[z8,z0,z1,z163,z2,z6]),(0,[z505,z0,z1,z2,z438,z6]),(0,[z354,z0,z1,z2,z70,z6])],[(0,[z11,z0,z1,z2,z1005,z6]),(0,[z0,z117,z2,z4,z106,z85])]],
   [[(0,[z0,z1006,z2,z4,z5,z6]),(0,[z0,z836,z2,z4,z6,z27])],[(0,[z286,z0,z1,z2,z4,z6]),(0,[z372,z8,z0,z1,z5,z6])],[(0,[z7,z36,z2,z4,z5,z6]),(0,[z33,z1,z2,z103,z5,z6]),(0,[z274,z0,z1,z2,z4,z6]),(0,[z10,z0,z1,z2,z925,z6]),(0,[z8,z10,z0,z1,z2,z14]),(0,[z0,z1,z2,z4,z1007,z6])],[(0,[z0,z1,z2,z4,z1008,z6]),(0,[z0,z1,z134,z24,z2,z6])],[(0,[z0,z1,z2,z1009,z5,z6])],[(0,[z0,z1,z2,z4,z6,z1010]),(0,[z124,z1,z2,z5,z14,z29]),(0,[z396,z0,z1,z2,z14,z6]),(0,[z0,z215,z118,z2,z4,z6])],[(0,[z0,z19,z1,z2,z4,z313]),(0,[z0,z19,z1,z4,z6,z151]),(0,[z0,z1011,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1012])],[],[(0,[z10,z0,z138,z2,z76,z6]),(0,[z0,z1,z2,z4,z6,z1013])],[(0,[z0,z1,z2,z4,z6,z1014]),(0,[z0,z1,z1015,z2,z4,z6]),(0,[z34,z0,z247,z2,z4,z6]),(0,[z0,z2,z4,z47,z695,z6]),(0,[z0,z1016,z1,z2,z4,z6])],[(0,[z0,z349,z2,z76,z5,z6]),(0,[z77,z0,z15,z1,z17,z6]),(0,[z0,z1,z2,z4,z1017,z6])],[(0,[z0,z1,z2,z4,z1018,z6]),(0,[z0,z1,z2,z1019,z4,z6])],[(0,[z115,z19,z1,z102,z4,z6]),(0,[z0,z1,z2,z4,z225,z408]),(0,[z0,z12,z1,z2,z553,z6])],[(0,[z0,z1020,z1,z2,z4,z6]),(0,[z1021,z0,z1,z2,z5,z6]),(0,[z1022,z0,z1,z2,z4,z6]),(0,[z0,z215,z2,z4,z62,z6])],[(0,[z8,z0,z12,z1,z17,z6]),(0,[z0,z1,z2,z1023,z14,z6])],[(0,[z372,z0,z12,z1,z4,z6]),(0,[z8,z0,z1,z2,z47,z6])],[(0,[z0,z1,z2,z14,z6,z203]),(0,[z11,z0,z1,z2,z553,z6]),(0,[z0,z1,z1024,z2,z4,z6]),(0,[z1025,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z342,z358,z6]),(0,[z0,z1,z2,z4,z1026,z6]),(0,[z1027,z0,z1,z2,z4,z6])],[(0,[z0,z1,z1028,z4,z5,z6])],[(0,[z0,z1,z2,z5,z14,z552]),(0,[z0,z1,z2,z125,z47,z6]),(0,[z0,z1,z479,z2,z182,z6])],[(0,[z0,z1029,z2,z4,z5,z6]),(0,[z8,z0,z12,z1,z2,z14])],[(0,[z0,z1,z2,z4,z1030,z6]),(0,[z0,z1031,z1,z2,z4,z6]),(0,[z0,z19,z1,z2,z925,z6])],[(0,[z0,z1,z1032,z2,z4,z6]),(0,[z0,z37,z375,z2,z4,z6]),(0,[z186,z0,z2,z4,z6,z214])],[(0,[z0,z1,z2,z4,z1033,z6]),(0,[z0,z215,z2,z4,z187,z6]),(0,[z0,z113,z1,z17,z2,z6]),(0,[z0,z1,z4,z6,z151,z1034]),(0,[z0,z1035,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1036,z6]),(0,[z0,z19,z1,z1037,z2,z6])],[(0,[z129,z37,z2,z342,z5,z6]),(0,[z0,z1,z2,z1038,z4,z6]),(0,[z372,z0,z113,z1,z5,z6]),(0,[z0,z1,z2,z5,z6,z1039]),(0,[z0,z1,z2,z400,z14,z6]),(0,[z8,z0,z1,z2,z5,z491]),(0,[z0,z19,z1,z2,z1040,z6])],[(0,[z0,z2,z663,z4,z16,z6])],[(0,[z0,z1,z2,z47,z95,z6]),(0,[z1041,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z5,z1042,z6]),(0,[z8,z0,z1,z2,z16,z6])],[(0,[z0,z2,z4,z16,z6,z581])],[(0,[z1043,z0,z1,z2,z5,z6]),(0,[z0,z1044,z1,z2,z4,z6]),(0,[z0,z1045,z1,z2,z4,z6]),(0,[z506,z10,z1,z2,z4,z6]),(0,[z89,z1,z2,z4,z489,z114]),(0,[z0,z1,z2,z4,z1046,z6]),(0,[z0,z1,z2,z4,z106,z6]),(0,[z0,z1,z2,z165,z6,z913]),(0,[z8,z1047,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z6,z108]),(0,[z0,z1,z17,z83,z4,z62])],[(0,[z0,z1,z850,z2,z4,z6]),(0,[z0,z1,z2,z125,z16,z6]),(0,[z0,z1,z2,z1048,z6,z27])]],
   [[(0,[z0,z1,z1049,z4,z5,z6]),(0,[z1050,z0,z1,z2,z4,z6]),(0,[z34,z0,z59,z2,z166,z6])],[(0,[z1051,z0,z1,z2,z4,z6]),(0,[z0,z215,z417,z2,z4,z6])],[(0,[z0,z1,z1052,z2,z4,z6]),(0,[z209,z0,z247,z2,z4,z6])],[(0,[z0,z1,z1053,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1054,z6]),(0,[z0,z1,z2,z5,z1055,z6]),(0,[z0,z1,z2,z864,z6,z27]),(0,[z506,z0,z215,z2,z4,z6])],[(0,[z614,z0,z1,z522,z2,z6])],[(0,[z8,z0,z1,z94,z2,z6]),(0,[z0,z653,z2,z4,z16,z6]),(0,[z0,z19,z1,z2,z4,z267]),(0,[z0,z1,z2,z1056,z5,z6])],[(1,[z0,z1,z2,z5,z712]),(0,[z0,z1,z215,z362,z2,z6])],[(0,[z0,z19,z1,z2,z6,z1057])],[(0,[z28,z1,z164,z4,z47,z6]),(0,[z0,z30,z31,z5,z14,z6]),(0,[z8,z0,z195,z1,z2,z6])],[(0,[z0,z1,z17,z2,z67,z6])],[(0,[z0,z1,z2,z4,z1058,z6]),(0,[z10,z0,z1,z2,z584,z6]),(0,[z124,z1,z2,z53,z5,z29]),(0,[z0,z1,z2,z4,z6,z1059])],[(0,[z0,z1060,z1,z2,z5,z6]),(0,[z123,z8,z0,z1,z2,z5]),(0,[z124,z0,z1,z2,z4,z190]),(0,[z8,z0,z1,z2,z194,z6])],[(0,[z7,z36,z2,z4,z51,z6]),(0,[z77,z0,z821,z1,z5,z6]),(0,[z0,z1,z1061,z2,z4,z6])],[(0,[z0,z741,z2,z76,z5,z6]),(0,[z0,z741,z2,z4,z5,z6]),(0,[z1062,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z1063,z6,z282])],[],[(0,[z186,z0,z2,z4,z1064,z6]),(0,[z0,z1,z1065,z2,z4,z6]),(0,[z0,z1,z2,z4,z27,z453]),(0,[z0,z1,z2,z1066,z5,z6]),(0,[z0,z1,z2,z5,z14,z548])],[(0,[z1067,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z268,z27]),(0,[z35,z0,z2,z400,z4,z6])],[(0,[z0,z679,z2,z4,z16,z6]),(0,[z0,z1,z2,z416,z14,z6])],[(0,[z0,z1,z17,z2,z38,z6]),(0,[z89,z372,z1,z4,z5,z114]),(0,[z0,z98,z1,z2,z265,z6])],[(0,[z694,z10,z1,z2,z4,z6])],[(0,[z1068,z0,z1,z2,z4,z6]),(0,[z28,z1,z164,z4,z16,z6]),(0,[z99,z10,z0,z1,z4,z22]),(0,[z1069,z0,z1,z2,z4,z6])],[(0,[z1070,z0,z1,z2,z4,z6]),(0,[z253,z19,z1,z2,z4,z6])],[(0,[z0,z1,z842,z2,z4,z6]),(0,[z0,z1,z2,z4,z268,z214]),(0,[z0,z426,z2,z5,z527,z6])],[(0,[z0,z1,z1071,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z1072]),(0,[z1073,z0,z1,z2,z4,z6]),(0,[z10,z0,z135,z2,z4,z6]),(0,[z0,z1,z234,z2,z95,z6]),(0,[z35,z0,z2,z4,z742,z6]),(0,[z99,z8,z0,z1,z5,z22])],[(0,[z0,z1,z2,z4,z6,z1074]),(0,[z0,z1,z2,z14,z6,z120])],[(1,[z1067,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z14,z308]),(0,[z1075,z0,z1,z2,z4,z6])],[(0,[z329,z28,z1,z164,z4,z6]),(0,[z0,z1,z2,z4,z1076,z6]),(0,[z8,z0,z1,z2,z5,z136]),(0,[z0,z1,z1077,z2,z14,z6]),(0,[z0,z1078,z1,z2,z4,z6]),(0,[z0,z1,z17,z170,z4,z6])],[(0,[z188,z10,z1,z2,z4,z6]),(0,[z1079,z0,z1,z2,z14,z6]),(0,[z99,z0,z152,z1,z4,z6]),(0,[z0,z1,z189,z2,z47,z6]),(0,[z0,z1080,z1,z2,z4,z6])],[(0,[z0,z19,z1,z2,z584,z6]),(0,[z89,z10,z1,z2,z4,z114]),(0,[z0,z1081,z2,z4,z5,z6]),(0,[z0,z1,z375,z2,z4,z6]),(0,[z0,z1,z17,z180,z4,z6])],[(0,[z0,z559,z1,z17,z4,z6]),(0,[z0,z1,z215,z2,z14,z6])]],
   [[(0,[z0,z113,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z172,z6]),(0,[z99,z0,z1,z4,z5,z22]),(0,[z0,z1,z2,z222,z14,z6]),(0,[z0,z1,z2,z20,z14,z120])],[(0,[z0,z1,z2,z4,z6,z1082]),(0,[z0,z1,z2,z5,z14,z561]),(0,[z0,z1,z2,z4,z1083,z6]),(0,[z0,z2,z4,z16,z85,z6]),(0,[z224,z0,z1,z2,z6,z130])],[(0,[z11,z0,z1,z362,z2,z6]),(0,[z89,z8,z1,z2,z5,z114]),(0,[z8,z124,z1,z2,z5,z29]),(0,[z0,z152,z1,z4,z6,z72])],[(0,[z0,z1,z2,z4,z1084,z6]),(0,[z1085,z0,z1,z2,z4,z6])],[(0,[z1086,z0,z1,z2,z4,z6]),(0,[z0,z1,z1087,z2,z4,z6]),(0,[z0,z12,z1,z2,z265,z6])],[(0,[z8,z0,z135,z2,z5,z6]),(0,[z0,z1,z2,z4,z182,z6]),(0,[z0,z96,z69,z4,z6,z27]),(0,[z253,z1,z2,z4,z204,z6])],[(0,[z0,z1,z2,z4,z1088,z6]),(0,[z11,z0,z30,z31,z4,z6]),(0,[z0,z96,z140,z69,z4,z6]),(0,[z0,z1,z2,z4,z6,z1089]),(0,[z0,z1,z2,z1090,z5,z6]),(0,[z0,z1091,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z1092,z6])],[(0,[z0,z1,z2,z4,z1093,z6]),(0,[z0,z12,z1,z2,z95,z6]),(0,[z0,z1,z2,z4,z6,z1094]),(0,[z0,z1,z1095,z2,z4,z6]),(0,[z99,z0,z12,z1,z4,z22]),(0,[z0,z12,z1,z107,z4,z6]),(0,[z99,z0,z280,z4,z5,z22])],[(0,[z274,z0,z1,z2,z4,z203]),(0,[z0,z1,z234,z2,z14,z6]),(0,[z0,z1,z2,z810,z6,z27])],[(0,[z0,z1,z21,z2,z4,z6]),(0,[z0,z1,z2,z4,z1096,z6]),(0,[z1097,z0,z1,z2,z4,z6]),(0,[z0,z1,z189,z2,z16,z6])],[(0,[z0,z1,z2,z4,z1098,z6]),(0,[z0,z117,z2,z4,z85,z393]),(0,[z0,z1,z2,z14,z6,z382])],[(0,[z11,z0,z1,z2,z95,z6]),(1,[z0,z2,z4,z742,z6]),(0,[z0,z1,z2,z16,z1099,z6])],[(0,[z0,z2,z4,z47,z278,z6]),(0,[z0,z19,z1,z2,z4,z27]),(0,[z0,z1100,z19,z2,z4,z6])],[(0,[z0,z1,z1101,z2,z4,z6]),(0,[z0,z1,z2,z38,z5,z6]),(0,[z0,z1,z2,z4,z660,z27]),(0,[z0,z1,z2,z4,z1102,z6]),(0,[z0,z96,z12,z69,z4,z6]),(0,[z0,z1,z1103,z2,z4,z6]),(0,[z0,z1,z1104,z2,z6,z453])],[(0,[z10,z0,z855,z2,z4,z6]),(0,[z8,z0,z13,z2,z16,z6]),(0,[z0,z1,z17,z189,z2,z6])],[(0,[z0,z138,z19,z2,z76,z6])],[(0,[z0,z1,z2,z4,z1105,z6]),(0,[z0,z1,z4,z6,z1106,z214]),(0,[z1107,z0,z2,z4,z6,z453]),(0,[z1,z2,z45,z5,z6,z300]),(0,[z0,z1,z2,z4,z6,z1057]),(0,[z0,z1,z2,z1108,z14,z6])],[(0,[z0,z1109,z1,z2,z4,z6]),(0,[z11,z0,z1,z2,z1048,z6])],[(0,[z0,z1110,z1,z2,z5,z6]),(0,[z506,z1,z2,z4,z6,z114]),(0,[z0,z1,z1111,z2,z4,z6]),(0,[z186,z0,z2,z4,z305,z168]),(0,[z0,z1,z2,z4,z1112,z6]),(0,[z0,z1,z1113,z2,z14,z6])],[],[(0,[z0,z2,z4,z5,z6,z1114]),(0,[z0,z12,z1,z1115,z2,z6])],[(0,[z0,z1,z2,z1116,z4,z6]),(0,[z10,z0,z1,z2,z4,z1117]),(0,[z372,z0,z1,z17,z4,z6]),(0,[z0,z950,z2,z4,z5,z6]),(0,[z0,z215,z2,z107,z4,z6])],[(0,[z0,z2,z4,z770,z6,z190]),(0,[z0,z1,z2,z4,z6,z1118]),(0,[z0,z1,z2,z4,z1119,z6]),(0,[z0,z1,z2,z1120,z5,z6])],[(0,[z10,z0,z96,z69,z4,z6]),(0,[z1121,z0,z1,z2,z4,z6]),(0,[z0,z1,z83,z2,z4,z453]),(0,[z452,z0,z1,z2,z265,z6])],[(0,[z0,z1,z2,z4,z1122,z6]),(0,[z115,z1,z102,z4,z369,z6]),(0,[z0,z1,z2,z4,z1123,z6]),(0,[z35,z0,z215,z2,z4,z6]),(0,[z0,z1,z2,z5,z1124,z6])],[],[(0,[z11,z0,z1,z2,z14,z6]),(0,[z0,z1,z2,z4,z1125,z6]),(0,[z0,z1,z334,z2,z14,z6]),(0,[z0,z1000,z12,z2,z4,z6]),(0,[z0,z1,z2,z844,z5,z6]),(0,[z8,z0,z1,z17,z2,z14])],[(0,[z0,z1,z2,z1126,z5,z6]),(0,[z0,z1,z2,z4,z86,z6]),(0,[z0,z12,z1,z2,z442,z6]),(0,[z0,z1,z1127,z2,z4,z6])],[(0,[z0,z1,z2,z5,z1128,z6]),(0,[z0,z405,z2,z4,z16,z6]),(0,[z0,z19,z1,z210,z2,z4])],[(0,[z0,z1,z2,z4,z1129,z6]),(0,[z0,z1,z884,z2,z14,z6])],[(0,[z0,z1,z2,z4,z1130,z6]),(0,[z89,z1,z2,z4,z47,z114]),(0,[z0,z1,z2,z5,z1131,z6])],[(0,[z0,z1,z958,z4,z5,z6])]],
   [[(0,[z0,z1,z1132,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1133])],[],[(0,[z0,z1,z2,z5,z995,z6]),(0,[z0,z1,z1134,z2,z4,z6]),(0,[z341,z0,z176,z2,z4,z6])],[(0,[z129,z37,z2,z4,z571,z6]),(0,[z33,z1,z410,z2,z103,z6]),(0,[z8,z0,z96,z69,z5,z6]),(0,[z1135,z1,z2,z4,z5,z6]),(0,[z1136,z0,z1,z2,z4,z6]),(0,[z0,z12,z117,z2,z4,z85]),(0,[z0,z1,z2,z4,z6,z1137])],[],[(0,[z0,z215,z2,z4,z104,z6]),(0,[z0,z1,z2,z45,z416,z6]),(0,[z0,z1,z2,z5,z6,z1057]),(0,[z0,z1,z1138,z2,z4,z6])],[],[(0,[z11,z0,z117,z2,z4,z85]),(0,[z0,z1,z580,z2,z6,z214])],[(0,[z0,z19,z215,z171,z2,z4])],[(0,[z11,z1,z2,z4,z6,z300]),(0,[z1139,z0,z19,z2,z4,z6]),(0,[z0,z19,z1,z171,z2,z265])],[(0,[z0,z1,z1140,z2,z4,z6]),(0,[z0,z1,z247,z2,z14,z6]),(0,[z10,z0,z1,z83,z4,z62]),(0,[z124,z1,z2,z4,z5,z29]),(0,[z89,z1,z2,z4,z16,z114]),(1,[z0,z215,z2,z4,z6])],[(0,[z8,z0,z1,z2,z51,z6]),(0,[z0,z1141,z1,z2,z4,z6]),(0,[z0,z1,z1142,z2,z4,z6]),(0,[z0,z2,z4,z16,z50,z6]),(0,[z0,z1,z2,z4,z1143,z6])],[(0,[z0,z1,z1144,z2,z4,z6]),(0,[z0,z2,z4,z416,z6,z282])],[(0,[z0,z1145,z1,z2,z4,z6]),(0,[z0,z4,z5,z278,z6,z151])],[(0,[z0,z1,z2,z4,z6,z1146]),(0,[z0,z1,z2,z4,z1147,z6]),(0,[z0,z1,z1148,z2,z4,z6]),(0,[z286,z1,z2,z4,z6,z654])],[(0,[z0,z1,z2,z183,z14,z6])],[(0,[z0,z1,z1149,z2,z5,z6]),(0,[z502,z0,z1,z251,z4,z6]),(0,[z0,z135,z2,z5,z14,z6]),(0,[z8,z1,z2,z5,z6,z300])],[(0,[z0,z1,z140,z2,z4,z6])],[(0,[z0,z1,z332,z2,z14,z6])],[(0,[z0,z1,z2,z4,z6,z1150]),(0,[z8,z0,z98,z1,z2,z6]),(0,[z0,z19,z1,z1151,z2,z6])],[(0,[z0,z234,z2,z4,z278,z6]),(0,[z99,z0,z1,z2,z4,z453]),(0,[z506,z0,z1,z362,z2,z6])],[(0,[z10,z1,z583,z2,z4,z6]),(0,[z1,z2,z4,z5,z29,z716]),(0,[z0,z19,z1,z171,z2,z14])],[(0,[z0,z1,z1152,z2,z4,z6]),(0,[z396,z1,z2,z4,z41,z6]),(0,[z1153,z0,z1,z2,z6,z408]),(0,[z0,z1,z2,z265,z5,z6]),(0,[z0,z1,z2,z70,z14,z6])],[(0,[z0,z2,z4,z358,z85,z6]),(0,[z0,z1,z1154,z2,z4,z6]),(0,[z0,z1,z2,z1155,z5,z6]),(0,[z0,z1,z1156,z2,z4,z6])],[(0,[z0,z1157,z1,z2,z4,z6]),(0,[z341,z0,z362,z2,z5,z6])],[(0,[z7,z0,z94,z2,z4,z6]),(0,[z0,z1,z1158,z2,z4,z6]),(0,[z1159,z1,z2,z4,z5,z6])],[(0,[z0,z12,z1,z2,z20,z14]),(0,[z0,z1,z2,z4,z1160,z6])],[(0,[z28,z1,z164,z5,z14,z6]),(0,[z11,z75,z1,z2,z4,z6]),(0,[z1161,z0,z1,z2,z4,z6]),(0,[z301,z0,z2,z5,z6,z312]),(0,[z0,z19,z1,z858,z2,z6])],[(0,[z1162,z0,z1,z2,z4,z6]),(0,[z0,z1,z950,z4,z5,z6]),(0,[z0,z1,z17,z2,z927,z6])],[(0,[z0,z12,z1,z2,z283,z6]),(0,[z329,z0,z1,z2,z283,z6]),(0,[z0,z1,z2,z4,z1163,z6]),(0,[z0,z19,z1,z83,z4,z62]),(0,[z0,z19,z1164,z2,z4,z6])],[(0,[z10,z1,z2,z4,z738,z6]),(0,[z11,z0,z1,z2,z20,z14]),(0,[z0,z1,z2,z4,z6,z1165])],[(0,[z437,z28,z1,z164,z4,z6]),(0,[z0,z318,z59,z2,z5,z6]),(0,[z0,z1,z2,z834,z47,z6])]],
   [[(0,[z0,z1166,z1,z2,z4,z6]),(0,[z0,z1,z1167,z2,z4,z6]),(0,[z19,z1,z2,z4,z6,z300]),(0,[z0,z1,z176,z4,z6,z22]),(0,[z0,z1,z24,z2,z70,z6]),(0,[z8,z977,z0,z1,z2,z6]),(0,[z0,z215,z2,z20,z4,z6])],[(0,[z7,z36,z2,z4,z6,z27]),(0,[z11,z0,z1,z2,z283,z6]),(0,[z0,z1,z2,z14,z6,z1168]),(0,[z0,z1,z2,z1169,z14,z6])],[],[(0,[z0,z1,z1170,z2,z250,z6]),(0,[z8,z0,z1,z2,z5,z14])],[(0,[z0,z1,z2,z4,z1171,z6]),(0,[z0,z1,z2,z4,z1172,z6])],[(0,[z8,z0,z2,z47,z16,z6]),(0,[z77,z0,z15,z1,z47,z6])],[(0,[z0,z1,z2,z97,z14,z6]),(0,[z1,z2,z5,z14,z6,z300])],[(0,[z129,z0,z94,z2,z4,z6]),(0,[z0,z933,z1,z2,z6,z203]),(0,[z0,z1,z1151,z2,z5,z6]),(0,[z0,z30,z31,z4,z6,z27])],[(0,[z28,z1,z4,z5,z376,z6]),(0,[z1,z2,z4,z738,z41,z6]),(0,[z0,z1,z2,z4,z292,z6]),(0,[z0,z1,z2,z1173,z5,z6]),(0,[z0,z1,z2,z4,z1174,z6])],[(0,[z25,z0,z1,z2,z4,z6])],[(0,[z1175,z0,z1,z2,z4,z6]),(0,[z0,z1176,z1,z2,z4,z6]),(0,[z8,z0,z1,z375,z2,z6])],[(0,[z36,z1067,z2,z4,z5,z6]),(0,[z0,z1,z2,z540,z5,z14]),(0,[z35,z0,z332,z2,z4,z6]),(0,[z0,z1,z2,z250,z6,z1177]),(0,[z8,z0,z216,z1,z2,z6])],[(0,[z0,z82,z1,z2,z47,z6]),(0,[z0,z1178,z1,z2,z4,z6]),(0,[z506,z0,z1,z2,z14,z6])],[(0,[z9,z0,z247,z2,z4,z6]),(0,[z0,z19,z1,z2,z4,z203]),(0,[z0,z1,z2,z1179,z5,z6]),(0,[z399,z0,z1,z2,z14,z6]),(0,[z0,z830,z2,z4,z5,z6]),(0,[z0,z395,z1,z2,z14,z6]),(0,[z0,z1,z398,z2,z14,z6]),(0,[z0,z1,z2,z4,z6,z1180])],[(0,[z8,z0,z1,z2,z965,z6]),(0,[z0,z1,z2,z4,z6,z1181]),(0,[z618,z1,z2,z5,z6,z65])],[(0,[z0,z1182,z1,z2,z4,z6]),(0,[z0,z2,z4,z742,z16,z6])],[(0,[z0,z1,z17,z1104,z2,z6])],[(0,[z77,z0,z15,z1,z16,z6]),(0,[z0,z280,z2,z4,z47,z6]),(0,[z0,z1,z2,z67,z6,z27])],[(0,[z8,z0,z1,z2,z5,z572])],[(0,[z0,z1,z1183,z2,z4,z6]),(0,[z124,z0,z850,z2,z4,z6]),(0,[z0,z1,z2,z1184,z16,z6])],[(0,[z0,z1,z2,z4,z1185,z6]),(0,[z0,z1,z2,z1186,z5,z6]),(0,[z1,z2,z4,z204,z6,z300])],[(0,[z0,z1,z2,z4,z6,z1187]),(0,[z0,z1188,z2,z4,z5,z6]),(0,[z1189,z0,z1,z2,z4,z6])],[],[(0,[z0,z2,z4,z196,z16,z6]),(0,[z1190,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z182,z14,z6]),(0,[z326,z139,z1,z2,z5,z6]),(0,[z0,z19,z717,z2,z4,z6])],[(0,[z8,z0,z1,z247,z2,z6]),(0,[z11,z64,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1191]),(0,[z0,z1,z1192,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1193]),(0,[z0,z82,z1,z2,z16,z6]),(0,[z341,z8,z0,z19,z2,z6]),(0,[z0,z1,z2,z40,z14,z27])],[(0,[z0,z1,z2,z4,z6,z1194]),(0,[z8,z0,z1,z2,z6,z267]),(0,[z0,z280,z2,z5,z553,z6]),(0,[z0,z1,z1195,z2,z4,z6])],[(0,[z0,z1196,z1,z2,z5,z6]),(0,[z8,z0,z152,z1,z2,z6]),(0,[z8,z0,z1,z2,z981,z6]),(0,[z0,z2,z4,z6,z27,z1197])],[(0,[z0,z1,z2,z4,z6,z804])],[(0,[z10,z192,z1,z2,z4,z6]),(0,[z11,z0,z1,z2,z250,z6]),(0,[z0,z1,z2,z5,z1198,z6])],[(0,[z0,z1,z142,z2,z14,z6]),(0,[z0,z1,z2,z4,z1199,z6]),(0,[z1,z2,z73,z861,z5,z6]),(0,[z0,z1,z2,z4,z1200,z6]),(0,[z0,z138,z2,z76,z47,z6]),(0,[z0,z1,z2,z4,z1201,z6]),(0,[z0,z280,z2,z4,z16,z6]),(0,[z0,z1,z2,z1202,z4,z6]),(0,[z0,z1,z2,z323,z14,z6])],[(0,[z0,z1,z1203,z2,z4,z6]),(0,[z11,z0,z1,z118,z104,z6]),(0,[z0,z1,z2,z4,z6,z1204])],[(0,[z0,z1,z4,z5,z6,z818]),(0,[z0,z1,z2,z4,z6,z1205]),(0,[z0,z1,z1206,z2,z5,z6]),(0,[z0,z1,z101,z2,z50,z6])]],
   [[(0,[z127,z1,z2,z73,z6,z402]),(0,[z0,z1,z2,z4,z6,z1207]),(0,[z0,z1,z2,z5,z1099,z6]),(0,[z459,z0,z2,z4,z50,z6])],[(0,[z0,z1,z2,z4,z1208,z6]),(0,[z0,z1,z2,z783,z5,z6]),(0,[z89,z1,z2,z5,z95,z114]),(0,[z0,z1,z1209,z2,z4,z6])],[(0,[z0,z1,z176,z2,z265,z6])],[(0,[z1210,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z6,z1211]),(0,[z458,z0,z30,z31,z4,z6]),(0,[z1212,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1213,z6]),(0,[z1214,z0,z1,z2,z4,z6])],[(0,[z0,z220,z2,z4,z16,z6]),(0,[z0,z1215,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1216,z6]),(0,[z0,z2,z4,z106,z85,z6])],[(0,[z0,z1,z1217,z2,z4,z6]),(0,[z0,z12,z1,z2,z4,z1218]),(0,[z8,z0,z19,z1,z2,z6])],[],[(0,[z0,z1,z1219,z2,z5,z6]),(0,[z0,z1,z2,z4,z1220,z6]),(0,[z0,z1,z1221,z2,z4,z6]),(0,[z0,z135,z17,z2,z4,z6]),(0,[z0,z1222,z1,z2,z4,z6]),(0,[z0,z1,z1115,z2,z5,z6]),(0,[z200,z8,z0,z1,z2,z5]),(0,[z0,z138,z2,z76,z16,z6]),(0,[z0,z1,z2,z4,z6,z1223])],[(0,[z0,z1,z1224,z2,z4,z6]),(0,[z8,z0,z1,z21,z2,z6]),(0,[z341,z0,z2,z4,z5,z6]),(0,[z0,z117,z19,z2,z4,z85])],[(0,[z452,z0,z1,z2,z250,z6]),(0,[z0,z1,z1225,z2,z4,z6])],[(0,[z0,z1,z1226,z2,z5,z6]),(0,[z0,z1227,z1,z2,z4,z6]),(0,[z0,z2,z233,z4,z16,z6]),(0,[z8,z0,z19,z1,z2,z27])],[(0,[z115,z1,z102,z4,z47,z6]),(0,[z0,z850,z2,z4,z5,z6]),(0,[z1,z2,z4,z6,z300,z1228]),(0,[z1062,z1,z2,z4,z6,z27])],[(0,[z0,z1,z855,z2,z4,z6]),(0,[z329,z8,z0,z1,z2,z6]),(0,[z0,z1,z1229,z2,z4,z6]),(0,[z0,z13,z375,z2,z4,z6])],[(0,[z129,z37,z2,z584,z5,z6]),(0,[z11,z129,z37,z2,z4,z6]),(0,[z11,z34,z0,z59,z2,z6]),(0,[z286,z1,z2,z4,z6,z114])],[(0,[z89,z1,z2,z5,z14,z114]),(0,[z0,z1,z398,z4,z582,z6])],[(0,[z0,z1,z2,z4,z6,z1230]),(0,[z11,z594,z1,z2,z4,z6]),(0,[z253,z280,z2,z4,z5,z6]),(0,[z8,z0,z454,z1,z2,z6]),(0,[z8,z0,z19,z215,z2,z6])],[(0,[z0,z1,z2,z4,z5,z1231]),(0,[z0,z1232,z1,z2,z4,z6]),(0,[z10,z33,z1,z2,z103,z6]),(0,[z11,z8,z0,z1,z2,z6]),(0,[z0,z1,z2,z1233,z14,z6])],[(0,[z0,z1,z2,z14,z6,z735]),(0,[z10,z1,z2,z41,z14,z6]),(0,[z0,z1,z2,z4,z1064,z6]),(0,[z0,z1,z83,z4,z5,z62])],[(0,[z10,z0,z2,z4,z278,z6])],[(0,[z0,z1,z2,z439,z14,z6]),(0,[z0,z1,z2,z4,z1234,z6])],[(0,[z0,z1,z2,z16,z147,z6])],[(0,[z0,z1,z2,z1235,z5,z6]),(0,[z458,z0,z1,z2,z14,z6]),(0,[z0,z1,z2,z4,z1236,z6]),(0,[z0,z1237,z1,z2,z4,z6]),(0,[z0,z821,z1,z4,z5,z6])],[(0,[z0,z1,z2,z4,z358,z6]),(0,[z217,z0,z1,z21,z4,z6]),(0,[z0,z1,z2,z1238,z5,z6]),(0,[z0,z717,z2,z4,z5,z6]),(0,[z0,z1,z17,z362,z2,z6])],[(0,[z0,z1,z1239,z2,z4,z6]),(0,[z115,z1,z102,z4,z16,z6]),(0,[z0,z1,z2,z4,z6,z1240])],[(0,[z0,z2,z1241,z4,z5,z6]),(0,[z0,z1,z2,z4,z1242,z6]),(0,[z0,z138,z2,z76,z194,z6]),(0,[z0,z195,z1,z2,z1184,z6]),(0,[z0,z2,z4,z47,z184,z6]),(0,[z0,z1,z2,z893,z5,z6]),(0,[z0,z1243,z1,z2,z5,z6])],[(0,[z8,z0,z1,z201,z2,z6]),(0,[z10,z1,z2,z4,z676,z6]),(0,[z10,z0,z1,z2,z147,z6]),(0,[z0,z1,z2,z5,z1244,z6]),(0,[z0,z1245,z1,z2,z4,z6]),(0,[z0,z1,z2,z45,z47,z6]),(0,[z0,z1,z2,z14,z6,z746]),(0,[z1075,z0,z215,z2,z4,z6])],[(0,[z0,z1246,z2,z4,z5,z6]),(0,[z0,z1,z1247,z2,z4,z6]),(0,[z0,z215,z1248,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1249,z6]),(0,[z0,z82,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z6,z1250]),(0,[z0,z1,z1251,z2,z5,z6]),(0,[z762,z1,z2,z4,z6,z168]),(0,[z0,z1,z2,z14,z6,z453])],[(0,[z129,z37,z2,z4,z5,z6]),(0,[z506,z274,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z6,z27]),(0,[z0,z1252,z1,z2,z4,z6])]],
   [[(0,[z0,z1,z2,z5,z6,z1253]),(0,[z35,z0,z2,z4,z50,z6])],[(0,[z0,z1,z2,z4,z1254,z6]),(0,[z0,z1,z17,z2,z95,z6]),(0,[z0,z1,z2,z4,z534,z27]),(0,[z452,z8,z0,z1,z2,z6]),(0,[z0,z19,z1,z799,z2,z4])],[(0,[z0,z1,z2,z4,z1255,z6]),(0,[z0,z1,z2,z4,z1256,z6]),(0,[z1257,z0,z1,z2,z4,z6]),(0,[z0,z1258,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z5,z623])],[(0,[z0,z1,z17,z4,z290,z6]),(0,[z11,z1,z2,z4,z6,z421]),(0,[z2,z4,z5,z6,z282,z300])],[],[(0,[z0,z1259,z1,z2,z4,z6]),(0,[z34,z0,z375,z2,z4,z6]),(0,[z8,z0,z1,z2,z6,z214]),(0,[z0,z1260,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1261,z6]),(0,[z0,z1,z2,z1262,z5,z6]),(0,[z99,z1,z4,z5,z300,z22]),(0,[z8,z0,z1,z2,z70,z6]),(0,[z0,z1,z2,z1090,z6,z27])],[(0,[z0,z1,z2,z576,z14,z6]),(0,[z1263,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z553,z6,z27])],[(0,[z274,z0,z745,z2,z4,z6]),(0,[z0,z1264,z1,z2,z4,z6]),(0,[z0,z19,z2,z4,z278,z6]),(0,[z0,z1,z1265,z2,z4,z6]),(0,[z0,z1,z2,z45,z16,z6]),(0,[z0,z1,z17,z2,z1155,z6])],[(0,[z129,z0,z247,z2,z4,z6]),(0,[z0,z1,z1266,z2,z4,z6]),(0,[z0,z19,z1,z2,z4,z548])],[(0,[z0,z1,z2,z5,z1267,z6]),(0,[z1268,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z1269,z6]),(0,[z11,z0,z113,z1,z2,z6]),(0,[z89,z372,z1,z4,z5,z6]),(0,[z0,z1,z2,z1213,z14,z6])],[(0,[z0,z1270,z1,z2,z4,z6]),(0,[z9,z0,z1,z2,z14,z6]),(0,[z0,z1,z2,z4,z1271,z6]),(0,[z0,z1,z2,z4,z1272,z6])],[(0,[z0,z647,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z6,z1177]),(0,[z0,z1,z2,z5,z14,z264]),(0,[z0,z1,z101,z17,z2,z6]),(0,[z0,z1,z2,z1273,z14,z6])],[(0,[z0,z1,z1274,z2,z4,z6]),(0,[z280,z2,z4,z5,z6,z300]),(0,[z0,z1,z1275,z2,z4,z6]),(0,[z0,z1,z1276,z2,z4,z6]),(0,[z0,z19,z215,z2,z4,z27]),(0,[z0,z19,z1,z2,z834,z6])],[(0,[z0,z1,z2,z4,z1277,z6]),(0,[z0,z1,z417,z2,z587,z6]),(0,[z0,z1,z417,z2,z147,z6]),(0,[z0,z1,z2,z5,z14,z712])],[(0,[z0,z1,z2,z342,z571,z6]),(0,[z0,z1,z2,z38,z6,z1187])],[(0,[z437,z0,z1,z112,z4,z6]),(0,[z0,z1,z2,z4,z1278,z6]),(0,[z0,z1,z17,z479,z2,z6]),(0,[z8,z0,z1,z2,z106,z6])],[(0,[z8,z0,z1,z2,z6,z108]),(0,[z1279,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z747,z6]),(0,[z0,z1280,z1,z2,z4,z6]),(0,[z0,z1,z17,z2,z14,z6]),(0,[z0,z98,z1,z2,z377,z6])],[(0,[z0,z1,z4,z5,z6,z786]),(0,[z425,z0,z2,z400,z4,z6])],[(0,[z1281,z0,z1,z2,z4,z6]),(0,[z0,z1,z24,z2,z60,z6]),(0,[z8,z0,z737,z1,z2,z6])],[(0,[z0,z1282,z1,z2,z4,z6]),(0,[z0,z2,z1283,z4,z5,z6]),(0,[z11,z10,z1,z2,z14,z6]),(0,[z89,z2,z4,z5,z278,z114]),(0,[z0,z454,z1,z2,z14,z6])],[(0,[z0,z1,z1284,z2,z283,z6]),(0,[z0,z1,z2,z4,z1169,z6])],[(0,[z0,z135,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1285,z6]),(0,[z0,z1286,z1,z2,z4,z6]),(0,[z0,z1,z417,z2,z6,z120]),(0,[z0,z1,z2,z1120,z6,z27])],[(0,[z11,z1,z683,z2,z4,z6])],[(0,[z437,z64,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1287]),(0,[z0,z291,z2,z4,z47,z6]),(0,[z0,z1,z1288,z2,z4,z6])],[],[(0,[z0,z2,z4,z5,z85,z492]),(0,[z28,z1,z164,z4,z6,z27])],[(0,[z0,z1289,z1,z2,z4,z6]),(0,[z186,z0,z17,z2,z4,z168])],[(0,[z253,z1,z2,z45,z5,z6]),(0,[z468,z0,z1,z536,z5,z6])],[(0,[z0,z1,z234,z4,z6,z151]),(0,[z1290,z0,z1,z2,z4,z6]),(0,[z1291,z0,z1,z2,z4,z6])],[(0,[z1292,z0,z1,z2,z4,z6])],[(0,[z0,z1293,z1,z2,z4,z6]),(0,[z0,z96,z69,z4,z97,z6]),(0,[z0,z1,z2,z5,z1294,z6]),(0,[z0,z1,z1295,z2,z4,z6]),(0,[z0,z1,z1296,z2,z4,z5]),(0,[z0,z1001,z1,z2,z14,z6])],[(0,[z8,z0,z1,z140,z2,z6]),(0,[z0,z215,z2,z69,z4,z6])]],
   [[],[(0,[z0,z1,z2,z4,z6,z408])],[(0,[z329,z0,z1,z2,z711,z6]),(0,[z0,z1,z2,z1297,z4,z6]),(0,[z0,z1,z2,z4,z6,z1298])],[(0,[z0,z1,z2,z1299,z5,z6]),(0,[z0,z1,z2,z4,z1300,z6]),(0,[z0,z1,z2,z4,z1301,z6]),(0,[z0,z1,z1302,z2,z4,z6]),(0,[z0,z195,z2,z4,z16,z85]),(0,[z0,z280,z2,z5,z14,z6])],[(0,[z0,z2,z4,z47,z16,z6]),(0,[z0,z1,z717,z2,z4,z6]),(0,[z1303,z0,z1,z2,z4,z6])],[(0,[z33,z1,z201,z2,z103,z6]),(0,[z0,z1,z158,z2,z6,z363]),(0,[z0,z1,z2,z4,z40,z27])],[(0,[z0,z1,z2,z4,z6,z1304]),(0,[z0,z1,z2,z5,z14,z666]),(0,[z0,z1305,z1,z2,z4,z6])],[(0,[z8,z274,z0,z1,z2,z6]),(0,[z1306,z0,z1,z2,z4,z6]),(0,[z0,z1,z1307,z2,z4,z6]),(0,[z0,z19,z1,z878,z4,z6])],[(0,[z10,z0,z1,z2,z342,z6]),(0,[z0,z1,z2,z4,z6,z1308]),(0,[z77,z10,z0,z15,z1,z6])],[(0,[z0,z1309,z2,z4,z5,z6]),(0,[z506,z1,z102,z2,z4,z6]),(0,[z0,z1310,z1,z2,z4,z6]),(0,[z286,z0,z1,z2,z14,z6])],[(0,[z10,z0,z1,z2,z828,z6]),(0,[z0,z1,z1311,z2,z4,z6]),(0,[z0,z12,z1,z4,z6,z151])],[],[(0,[z188,z1,z37,z2,z4,z6]),(0,[z0,z117,z2,z4,z323,z85])],[(0,[z8,z0,z1,z142,z2,z6]),(0,[z0,z1,z189,z2,z6,z27])],[(0,[z11,z0,z1,z4,z6,z151]),(0,[z0,z1,z2,z4,z937,z6])],[(0,[z218,z0,z1,z2,z478,z6]),(0,[z0,z2,z5,z95,z278,z6]),(0,[z1312,z1,z2,z4,z5,z6]),(0,[z0,z1,z1313,z2,z4,z6])],[(0,[z115,z12,z1,z102,z4,z6]),(0,[z0,z82,z98,z1,z2,z6]),(1,[z0,z1,z2,z6,z913]),(0,[z0,z19,z1,z2,z1066,z6])],[(0,[z437,z8,z0,z1,z2,z6])],[(0,[z0,z1,z2,z4,z1314,z6]),(0,[z0,z1,z1315,z2,z4,z6]),(0,[z1316,z0,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z172,z6]),(0,[z8,z64,z0,z1,z2,z6])],[(0,[z8,z0,z1,z466,z2,z6]),(0,[z0,z82,z1,z83,z5,z62])],[(0,[z0,z1,z2,z4,z6,z402]),(0,[z0,z117,z215,z2,z4,z6]),(0,[z0,z1,z101,z2,z5,z6])],[(0,[z11,z8,z0,z1,z2,z14]),(0,[z8,z0,z1,z5,z6,z151]),(0,[z0,z1,z31,z109,z4,z6]),(0,[z0,z215,z2,z4,z47,z6]),(0,[z0,z1,z2,z5,z1317,z6]),(0,[z8,z0,z1,z2,z1318,z6]),(0,[z0,z1,z2,z4,z793,z6]),(0,[z0,z1,z2,z265,z6,z27])],[(0,[z7,z36,z2,z4,z288,z6]),(0,[z0,z1,z2,z4,z6,z1319]),(0,[z0,z1,z24,z2,z423,z6]),(0,[z0,z19,z1,z2,z893,z6])],[(0,[z8,z0,z1,z2,z182,z6]),(0,[z8,z0,z1,z2,z1320,z6])],[(0,[z0,z1,z466,z4,z6,z121])],[(0,[z0,z1188,z12,z2,z4,z6]),(0,[z1107,z0,z17,z2,z4,z6]),(0,[z0,z1,z2,z1099,z6,z27])],[(0,[z286,z36,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1321,z6]),(0,[z115,z1,z1028,z4,z5,z6]),(0,[z0,z2,z1322,z4,z5,z6]),(0,[z0,z1,z2,z4,z1323,z6]),(0,[z0,z821,z1,z118,z5,z6]),(0,[z0,z1,z2,z4,z1324,z6]),(0,[z0,z19,z1,z2,z844,z6])],[(0,[z0,z19,z1,z2,z342,z6]),(0,[z0,z1,z2,z4,z6,z359])],[(0,[z127,z1,z2,z73,z576,z6]),(0,[z341,z10,z0,z2,z4,z6]),(0,[z0,z157,z2,z4,z47,z6]),(0,[z0,z215,z2,z4,z6,z90])],[(0,[z0,z1,z2,z4,z1325,z6]),(0,[z399,z1,z2,z4,z6,z128]),(0,[z0,z19,z1,z895,z4,z6]),(0,[z0,z215,z2,z4,z1326,z6]),(0,[z341,z0,z19,z2,z265,z6])],[(0,[z0,z1327,z1,z2,z4,z6])],[(0,[z115,z1,z102,z5,z14,z6]),(0,[z10,z0,z1,z2,z1328,z6]),(0,[z0,z1329,z1,z2,z4,z6]),(0,[z0,z1,z2,z1099,z6,z214]),(0,[z1330,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1331,z6]),(0,[z341,z0,z19,z171,z2,z4])]],
   [[(0,[z1332,z0,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z6,z203]),(0,[z10,z0,z1,z580,z2,z6]),(0,[z0,z1333,z1,z2,z4,z6]),(0,[z0,z1,z83,z4,z5,z736]),(0,[z341,z8,z0,z2,z5,z6])],[(0,[z0,z931,z1,z2,z4,z6]),(0,[z0,z215,z2,z4,z16,z6]),(0,[z0,z454,z1,z466,z4,z6]),(0,[z0,z1,z466,z2,z377,z6]),(0,[z0,z454,z1,z83,z4,z6])],[(0,[z0,z30,z31,z4,z292,z6]),(0,[z8,z0,z1,z2,z1105,z6])],[],[(0,[z0,z1,z2,z4,z1334,z6]),(0,[z8,z0,z1,z2,z1112,z6])],[(0,[z0,z1,z2,z4,z608,z27])],[(0,[z0,z1,z2,z4,z1335,z6]),(0,[z186,z0,z2,z4,z5,z168]),(0,[z0,z1,z2,z4,z1336,z6])],[(0,[z0,z1337,z2,z4,z5,z6]),(0,[z89,z1,z2,z4,z114,z27]),(0,[z0,z1,z2,z4,z114,z267]),(0,[z0,z1,z2,z4,z222,z6])],[(0,[z0,z1,z1338,z2,z4,z6]),(0,[z186,z0,z2,z4,z5,z719]),(0,[z8,z0,z1,z2,z204,z6])],[(0,[z0,z1339,z1,z2,z4,z6])],[(0,[z0,z1,z2,z1340,z5,z6]),(0,[z0,z1,z2,z4,z323,z6]),(0,[z0,z1341,z1,z4,z5,z6])],[(0,[z0,z1,z2,z377,z5,z6]),(0,[z0,z1,z2,z5,z147,z6]),(0,[z0,z19,z1,z884,z2,z6])],[],[(0,[z1342,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z598,z14,z6])],[(0,[z0,z1,z2,z4,z6,z1343]),(0,[z506,z124,z1,z2,z4,z6]),(0,[z0,z1,z2,z1344,z5,z6]),(0,[z341,z0,z12,z2,z4,z6])],[],[(0,[z25,z396,z1,z2,z4,z6])],[(0,[z8,z0,z1,z234,z2,z6]),(0,[z1345,z0,z1,z2,z4,z6]),(0,[z0,z1,z1077,z2,z4,z6]),(0,[z8,z0,z1346,z2,z5,z6])],[(0,[z1079,z0,z1,z2,z4,z6]),(0,[z762,z1,z2,z4,z5,z6]),(0,[z0,z1,z17,z2,z250,z6]),(0,[z0,z1,z2,z4,z1347,z6])],[(0,[z1348,z0,z1,z2,z4,z6])],[(0,[z8,z0,z1,z2,z383,z5]),(0,[z0,z1349,z1,z4,z6,z151]),(0,[z0,z1,z215,z2,z4,z6]),(0,[z0,z12,z1,z109,z4,z6]),(0,[z0,z1,z17,z118,z104,z6]),(0,[z0,z1,z1350,z2,z4,z6]),(0,[z0,z1,z2,z816,z5,z6])],[(0,[z0,z1,z2,z4,z6,z1351]),(0,[z0,z628,z398,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1352,z6]),(0,[z0,z1,z2,z1353,z4,z6]),(0,[z274,z0,z1,z2,z125,z6]),(0,[z0,z1,z1170,z2,z4,z6])],[(0,[z0,z1,z1354,z2,z4,z6]),(0,[z1355,z0,z1,z2,z14,z6]),(0,[z0,z19,z1356,z2,z4,z6])],[(0,[z0,z1,z2,z1357,z5,z6]),(0,[z11,z0,z1,z2,z1358,z6]),(0,[z0,z1,z118,z104,z47,z6]),(0,[z0,z1359,z1,z2,z4,z6])],[(0,[z1360,z0,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z5,z408]),(0,[z0,z1,z2,z4,z27,z263])],[(0,[z186,z0,z2,z16,z14,z6]),(0,[z506,z179,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1361,z6]),(0,[z0,z1,z109,z4,z55,z6])],[(0,[z506,z1,z2,z4,z187,z6]),(0,[z0,z12,z1,z2,z53,z6]),(0,[z0,z1362,z1,z2,z4,z6]),(0,[z0,z19,z1,z362,z2,z27])],[(0,[z0,z1,z234,z2,z4,z6]),(0,[z0,z1341,z1,z2,z4,z6]),(0,[z77,z0,z215,z2,z4,z6]),(0,[z99,z0,z1,z4,z5,z736]),(0,[z99,z0,z19,z1,z4,z22])],[(0,[z0,z1,z2,z4,z1363,z6]),(0,[z0,z2,z4,z5,z719,z168]),(0,[z8,z0,z1364,z2,z5,z6])],[(0,[z0,z1,z2,z1365,z5,z6]),(0,[z0,z215,z59,z2,z4,z6])]],
   [[(0,[z28,z64,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1366,z6]),(0,[z8,z10,z0,z1,z2,z111]),(0,[z11,z0,z1,z2,z53,z6]),(0,[z0,z1367,z1,z2,z4,z6]),(0,[z124,z1,z2,z125,z5,z29]),(0,[z1,z2,z4,z5,z6,z1368]),(0,[z0,z19,z1,z2,z4,z408]),(0,[z0,z1369,z1,z2,z4,z6])],[(0,[z11,z435,z1,z2,z4,z6])],[(0,[z0,z1370,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1371,z6]),(0,[z0,z1,z1104,z2,z5,z6])],[(1,[z0,z1,z2,z4,z1218]),(0,[z0,z1,z2,z1372,z4,z6])],[(0,[z0,z1,z2,z4,z1373,z6]),(0,[z0,z1,z118,z104,z16,z6]),(0,[z0,z1,z2,z4,z1374,z6]),(0,[z0,z82,z19,z1,z2,z6])],[(0,[z0,z1,z410,z2,z4,z6]),(0,[z0,z1375,z1,z2,z4,z6]),(0,[z0,z94,z2,z4,z16,z6]),(0,[z1376,z0,z1,z2,z5,z6]),(0,[z0,z1377,z1,z2,z4,z6]),(0,[z1107,z0,z2,z4,z5,z6])],[(0,[z11,z0,z1,z2,z584,z6]),(0,[z0,z1,z2,z4,z1378,z6]),(0,[z127,z11,z1,z2,z73,z6]),(0,[z0,z1,z2,z4,z40,z203]),(0,[z0,z1,z2,z4,z29,z267]),(0,[z0,z1,z375,z2,z14,z6])],[(0,[z28,z12,z1,z164,z4,z6]),(0,[z0,z1,z1113,z2,z4,z6]),(0,[z0,z1,z2,z1379,z5,z6]),(0,[z8,z0,z1,z1380,z5,z6])],[(0,[z1381,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1382,z6])],[(0,[z186,z0,z2,z4,z16,z6]),(0,[z0,z2,z400,z4,z16,z6]),(0,[z0,z117,z332,z2,z4,z85]),(0,[z341,z0,z2,z4,z6,z27])],[(0,[z0,z1,z2,z342,z5,z6]),(0,[z0,z1,z2,z4,z6,z1383]),(0,[z35,z0,z2,z47,z14,z6]),(0,[z0,z1,z2,z14,z6,z896])],[(0,[z0,z12,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z1384]),(0,[z329,z0,z1,z2,z4,z6]),(0,[z11,z1376,z0,z1,z2,z6]),(0,[z8,z0,z1,z2,z143,z6]),(0,[z186,z0,z2,z4,z16,z85]),(0,[z0,z12,z1,z176,z4,z6])],[(0,[z0,z1385,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1386])],[(0,[z0,z1,z2,z5,z1387,z6]),(0,[z0,z1388,z1,z4,z5,z6]),(0,[z0,z1,z4,z143,z6,z151]),(0,[z0,z1,z2,z4,z6,z1389]),(0,[z8,z0,z1,z210,z2,z47])],[(0,[z0,z1,z2,z4,z6,z1390]),(0,[z0,z12,z1,z205,z4,z6]),(0,[z0,z1,z17,z2,z1262,z6])],[(0,[z11,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z877,z5,z6]),(0,[z127,z1,z17,z2,z73,z6]),(0,[z0,z1,z334,z2,z4,z6])],[(0,[z0,z1391,z1,z2,z4,z6]),(0,[z0,z113,z2,z5,z278,z6]),(0,[z0,z1,z2,z4,z1392,z6])],[(0,[z0,z1,z21,z2,z14,z6]),(0,[z1,z2,z4,z6,z27,z1393])],[(1,[z0,z850,z2,z4,z6]),(0,[z1394,z0,z1,z2,z4,z6]),(0,[z0,z12,z280,z2,z4,z6]),(0,[z8,z0,z12,z1,z2,z111]),(0,[z8,z0,z1395,z2,z5,z6]),(0,[z0,z1,z884,z2,z4,z6]),(0,[z0,z215,z2,z4,z14,z6])],[(0,[z0,z1,z1396,z2,z4,z6]),(0,[z8,z0,z381,z1,z2,z5]),(0,[z28,z0,z1,z2,z4,z1218]),(0,[z888,z0,z2,z4,z6,z190])],[(0,[z0,z1,z1397,z2,z4,z6]),(0,[z8,z0,z1,z2,z288,z6]),(1,[z8,z0,z215,z2,z6]),(0,[z0,z19,z1398,z2,z4,z6])],[(0,[z0,z1,z2,z1399,z4,z6]),(0,[z77,z0,z15,z1,z6,z27])],[(0,[z11,z0,z280,z2,z4,z6]),(0,[z199,z0,z2,z4,z47,z6]),(0,[z458,z0,z375,z2,z4,z6]),(0,[z1400,z0,z1,z2,z4,z6]),(0,[z0,z19,z1,z2,z4,z567]),(0,[z0,z1,z2,z6,z913,z90])],[(0,[z0,z1,z2,z4,z63,z6]),(0,[z0,z1,z4,z47,z6,z151]),(0,[z495,z0,z1,z2,z4,z27]),(0,[z0,z117,z2,z4,z85,z27])],[(0,[z0,z1,z1401,z4,z5,z6]),(0,[z0,z1402,z1,z2,z4,z6])],[(0,[z1403,z0,z1,z2,z4,z6]),(0,[z253,z1,z2,z4,z416,z6])],[(0,[z0,z1,z2,z4,z1404,z6]),(0,[z8,z0,z1,z2,z292,z6]),(0,[z8,z0,z1,z2,z6,z382]),(1,[z0,z215,z362,z2,z6])],[(0,[z0,z1,z2,z1405,z5,z6]),(0,[z437,z0,z1,z251,z4,z6]),(0,[z0,z449,z2,z4,z47,z6])],[(0,[z0,z1,z2,z571,z14,z6]),(0,[z0,z1,z2,z5,z1406,z6]),(0,[z0,z1,z2,z4,z6,z1407]),(0,[z0,z59,z741,z2,z5,z6]),(0,[z0,z82,z1,z2,z6,z27]),(0,[z0,z1408,z215,z2,z4,z6])],[(0,[z0,z1,z2,z5,z1409,z6])],[(0,[z129,z37,z2,z4,z6,z27]),(0,[z452,z0,z1,z2,z4,z6])],[(0,[z11,z1,z2,z187,z14,z6]),(0,[z0,z1,z2,z4,z451,z6]),(0,[z34,z0,z59,z2,z47,z6]),(0,[z0,z1410,z1,z2,z5,z6])]],
   [[(0,[z9,z188,z1,z2,z4,z6]),(0,[z0,z1,z2,z1411,z4,z6]),(0,[z1,z2,z4,z5,z716,z114]),(0,[z0,z1,z1412,z2,z4,z6]),(0,[z341,z0,z2,z4,z244,z6]),(0,[z0,z82,z1,z2,z1413,z6]),(0,[z0,z1,z2,z4,z1414,z6])],[(0,[z0,z1,z2,z4,z1415,z6]),(0,[z0,z280,z2,z4,z6,z27])],[(0,[z328,z129,z37,z2,z4,z6])],[(0,[z33,z206,z1,z2,z5,z6])],[(0,[z0,z1416,z1,z2,z4,z6]),(0,[z0,z1417,z1,z2,z4,z6]),(0,[z1418,z0,z1,z2,z4,z6]),(0,[z8,z973,z1,z2,z5,z6])],[(0,[z328,z8,z0,z1,z2,z6]),(0,[z0,z12,z855,z2,z4,z6])],[(0,[z286,z1,z102,z2,z4,z6]),(0,[z0,z1,z1419,z2,z14,z6])],[(0,[z0,z1,z2,z1420,z4,z6]),(0,[z1421,z0,z1,z2,z4,z6]),(0,[z0,z1,z332,z2,z4,z6]),(0,[z0,z215,z2,z5,z14,z6])],[(0,[z0,z1,z1422,z2,z4,z6]),(0,[z127,z0,z215,z2,z4,z6]),(0,[z10,z0,z1,z2,z125,z6]),(0,[z89,z19,z1,z2,z4,z114])],[(0,[z0,z1,z2,z1131,z6,z408]),(0,[z0,z1,z443,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1423,z6]),(0,[z0,z1424,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z416,z6])],[(0,[z0,z1,z2,z4,z1425,z6]),(0,[z34,z0,z59,z2,z16,z6]),(0,[z0,z1,z466,z2,z4,z6])],[(0,[z0,z1,z1426,z2,z5,z6]),(0,[z0,z1427,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z5,z1218]),(0,[z0,z1,z2,z4,z1428,z6])],[(0,[z329,z277,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1429]),(0,[z124,z0,z1,z2,z4,z203])],[(0,[z0,z1,z2,z4,z1430,z6]),(0,[z0,z2,z4,z6,z804,z453])],[(0,[z686,z10,z1,z2,z4,z6]),(0,[z0,z152,z1,z398,z4,z6])],[(0,[z0,z1,z2,z4,z1431,z6]),(0,[z0,z1432,z1,z2,z4,z6]),(0,[z0,z195,z1,z1251,z2,z6])],[(0,[z0,z1,z1433,z2,z4,z6]),(1,[z0,z215,z2,z14,z6]),(0,[z1434,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z1435,z4,z6])],[(0,[z0,z1,z2,z369,z14,z6]),(0,[z0,z1,z2,z4,z1436,z6]),(0,[z0,z1,z2,z16,z553,z6]),(0,[z452,z0,z1,z210,z2,z4])],[(0,[z0,z1,z1437,z2,z5,z6]),(0,[z0,z1,z17,z4,z126,z6])],[(0,[z0,z1,z2,z4,z1438,z6]),(0,[z0,z1349,z1,z2,z4,z6]),(0,[z0,z1100,z2,z4,z5,z6])],[(0,[z25,z0,z361,z2,z4,z6]),(0,[z0,z1,z1439,z2,z4,z6])],[(0,[z1,z2,z1440,z4,z5,z6])],[(0,[z0,z1067,z2,z4,z5,z6]),(0,[z186,z10,z0,z2,z4,z168]),(0,[z10,z0,z1,z2,z553,z6]),(0,[z8,z0,z1,z2,z97,z6]),(0,[z0,z215,z2,z4,z6,z168]),(0,[z0,z1,z4,z5,z6,z736])],[(0,[z0,z1441,z1,z2,z4,z6]),(0,[z0,z1,z2,z125,z6,z1211]),(0,[z0,z1,z140,z2,z14,z6])],[(0,[z437,z0,z1,z2,z783,z6]),(0,[z0,z2,z4,z5,z6,z1442]),(0,[z0,z1,z2,z4,z100,z6])],[(0,[z0,z19,z1,z2,z125,z6]),(0,[z0,z1443,z1,z2,z4,z6])],[(0,[z186,z8,z0,z2,z5,z168]),(0,[z0,z117,z2,z4,z50,z6])],[(0,[z131,z0,z1,z2,z5,z14])],[(0,[z0,z135,z2,z4,z1200,z6]),(0,[z0,z1,z101,z2,z165,z6]),(0,[z274,z0,z1,z2,z265,z6])],[(0,[z0,z1,z2,z4,z6,z1444]),(1,[z0,z195,z2,z4,z85]),(0,[z1445,z0,z1,z2,z4,z6]),(0,[z146,z1,z2,z5,z254,z6]),(0,[z0,z1446,z19,z2,z4,z6])]],
   [[(0,[z0,z1,z2,z1447,z5,z6])],[(0,[z0,z1,z2,z1448,z5,z6]),(0,[z0,z1,z2,z53,z47,z6]),(0,[z0,z1,z2,z4,z1449,z6]),(0,[z0,z12,z1,z83,z4,z62]),(0,[z0,z1,z134,z2,z6,z90])],[(0,[z0,z1,z2,z4,z1450,z6]),(0,[z0,z1,z398,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z393]),(0,[z1451,z0,z1,z2,z5,z6]),(0,[z64,z0,z1,z2,z14,z6]),(0,[z0,z215,z2,z4,z44,z6])],[],[(0,[z11,z0,z1,z83,z4,z62]),(0,[z0,z13,z2,z4,z742,z6]),(0,[z0,z1,z109,z2,z14,z6])],[(0,[z0,z1452,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1453,z6]),(0,[z1153,z0,z1,z2,z5,z6])],[(0,[z329,z0,z902,z2,z4,z6]),(0,[z0,z152,z1,z31,z4,z6]),(0,[z188,z1,z2,z4,z259,z6]),(0,[z0,z12,z902,z2,z4,z6])],[(0,[z0,z1454,z1,z2,z5,z6]),(0,[z1455,z1,z2,z4,z5,z6]),(0,[z0,z1,z1456,z2,z4,z6])],[(0,[z0,z1,z2,z1457,z4,z6]),(0,[z33,z1,z17,z2,z103,z6]),(0,[z0,z1,z2,z4,z6,z1458]),(0,[z0,z727,z1,z2,z4,z6])],[(0,[z8,z0,z1,z2,z358,z6]),(0,[z186,z0,z12,z2,z4,z168])],[(0,[z286,z124,z1,z2,z4,z6]),(0,[z0,z1,z1459,z2,z4,z6]),(0,[z8,z0,z117,z1,z2,z27]),(0,[z0,z1,z2,z45,z6,z27])],[(0,[z0,z1,z2,z165,z222,z6])],[(0,[z1460,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z53,z16,z6]),(0,[z0,z12,z1,z2,z67,z6])],[(0,[z437,z0,z1,z2,z4,z6]),(0,[z115,z1,z102,z4,z6,z108]),(0,[z0,z1,z2,z4,z5,z1461]),(0,[z0,z1,z580,z2,z47,z6])],[(0,[z0,z1,z2,z4,z6,z190]),(0,[z0,z1,z2,z4,z1462,z6]),(0,[z0,z30,z31,z4,z439,z6]),(0,[z0,z1,z2,z4,z6,z1463]),(0,[z0,z1,z2,z1317,z6,z453])],[(0,[z0,z1,z2,z283,z5,z6]),(0,[z0,z1,z1464,z2,z4,z6])],[(0,[z11,z0,z1,z2,z67,z6]),(0,[z0,z332,z2,z4,z16,z6]),(0,[z0,z1,z845,z2,z5,z6])],[(0,[z372,z0,z4,z5,z278,z6]),(0,[z8,z0,z395,z1,z2,z6]),(0,[z0,z31,z950,z4,z5,z6]),(0,[z8,z0,z1,z398,z2,z6]),(0,[z0,z1,z2,z4,z6,z1465]),(0,[z1139,z0,z2,z4,z5,z6]),(0,[z0,z306,z215,z2,z4,z6])],[],[(0,[z1466,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1467,z6]),(0,[z1468,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z14,z6,z72])],[(0,[z0,z1,z2,z4,z571,z6]),(0,[z458,z0,z1,z109,z4,z6]),(0,[z0,z1,z486,z104,z5,z6]),(0,[z8,z0,z1,z1061,z2,z6])],[(0,[z0,z1,z1469,z4,z5,z6]),(0,[z0,z12,z1,z2,z38,z6]),(0,[z329,z0,z1,z2,z38,z6]),(0,[z0,z1,z2,z4,z1063,z6]),(0,[z99,z0,z1,z4,z416,z22]),(0,[z8,z0,z1,z2,z222,z14])],[(0,[z8,z0,z1,z2,z369,z6]),(0,[z0,z1,z2,z5,z1470,z6]),(0,[z0,z1,z2,z4,z1471,z6])],[(0,[z0,z1,z2,z1472,z5,z6]),(0,[z0,z152,z1,z2,z4,z6]),(0,[z1473,z0,z1,z2,z4,z6]),(0,[z8,z0,z1,z17,z2,z111]),(0,[z0,z1,z17,z4,z6,z786])],[(0,[z25,z0,z94,z2,z4,z6]),(0,[z1,z2,z4,z5,z6,z716]),(0,[z0,z1,z101,z2,z6,z214])],[(0,[z89,z1,z2,z4,z143,z114]),(0,[z0,z1,z580,z2,z16,z6]),(0,[z0,z1474,z1,z2,z4,z6]),(1,[z0,z1,z4,z6,z786])],[(0,[z0,z289,z2,z4,z16,z6]),(0,[z0,z12,z717,z2,z4,z6])],[(0,[z28,z10,z1,z164,z4,z6]),(0,[z0,z1,z2,z4,z50,z6]),(0,[z0,z98,z1,z2,z4,z198]),(0,[z8,z0,z1,z2,z1271,z6])],[(0,[z127,z1,z2,z73,z5,z6]),(0,[z755,z0,z1,z2,z4,z6])],[(0,[z0,z1,z1475,z2,z4,z6]),(0,[z0,z2,z4,z182,z85,z6]),(0,[z0,z1,z2,z20,z4,z408]),(0,[z0,z1,z417,z2,z6,z90])],[(0,[z186,z8,z0,z2,z16,z6]),(0,[z0,z1,z2,z1476,z5,z6])]],
   [[(0,[z28,z8,z1,z164,z5,z6]),(0,[z0,z215,z17,z2,z4,z6])],[(0,[z0,z1,z1477,z4,z5,z6]),(0,[z1478,z0,z1,z2,z4,z6]),(0,[z0,z1,z466,z83,z4,z62]),(0,[z0,z1,z1195,z2,z14,z6])],[(0,[z0,z1,z1284,z2,z4,z6]),(0,[z0,z1,z2,z442,z5,z6]),(0,[z0,z1,z2,z4,z1479,z6]),(0,[z0,z1,z4,z5,z62,z736])],[(0,[z0,z1,z2,z1480,z5,z6]),(0,[z1,z1028,z164,z4,z5,z6]),(0,[z0,z1,z1481,z2,z4,z6]),(0,[z8,z0,z1,z109,z2,z6]),(0,[z77,z0,z15,z12,z1,z6])],[(0,[z0,z13,z215,z2,z4,z6]),(0,[z0,z1,z2,z4,z183,z6]),(0,[z0,z1,z2,z1482,z5,z6]),(0,[z8,z0,z1,z2,z1483,z6])],[(0,[z0,z1484,z1,z2,z5,z6]),(0,[z0,z1485,z1,z2,z4,z6]),(0,[z0,z1,z1486,z4,z5,z6]),(0,[z0,z2,z4,z16,z6,z500]),(0,[z0,z1,z134,z2,z265,z6])],[(0,[z0,z1,z2,z4,z6,z1487]),(0,[z186,z0,z2,z4,z5,z385]),(0,[z1488,z0,z1,z2,z4,z6]),(0,[z99,z0,z1,z4,z100,z22])],[(0,[z0,z1489,z1,z2,z4,z6])],[(0,[z124,z0,z215,z2,z4,z6]),(0,[z0,z1,z2,z4,z1490,z6]),(1,[z0,z1,z2,z6,z1057]),(0,[z0,z1,z2,z1450,z14,z6])],[(0,[z0,z1,z2,z4,z1491,z6]),(0,[z0,z1,z176,z2,z4,z6]),(0,[z0,z1341,z1,z4,z6,z27])],[(0,[z0,z1,z1492,z2,z4,z6]),(1,[z762,z1,z2,z4,z6]),(0,[z0,z280,z2,z4,z204,z6])],[(0,[z0,z1,z2,z5,z1493,z6]),(0,[z0,z1,z1494,z2,z4,z6])],[(0,[z0,z1,z1495,z2,z4,z6]),(0,[z0,z1,z2,z4,z1496,z6]),(0,[z458,z0,z1,z2,z4,z6])],[(0,[z274,z0,z1,z2,z925,z6]),(0,[z0,z1164,z2,z4,z5,z6])],[(0,[z7,z36,z2,z4,z47,z6]),(0,[z33,z1,z2,z103,z47,z6]),(0,[z127,z19,z1,z2,z73,z6]),(0,[z10,z0,z30,z31,z4,z6]),(0,[z0,z1,z2,z16,z95,z6]),(0,[z0,z1,z2,z1497,z5,z6])],[(0,[z0,z1,z2,z4,z6,z1498]),(0,[z0,z1341,z1,z4,z6,z214]),(0,[z0,z148,z2,z4,z47,z6]),(0,[z846,z253,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z1499]),(0,[z10,z0,z1,z2,z265,z6]),(0,[z0,z1,z2,z4,z5,z716]),(0,[z0,z1500,z2,z4,z5,z6])],[(0,[z124,z1,z2,z4,z5,z716]),(0,[z0,z12,z1,z189,z2,z6]),(0,[z0,z1,z4,z44,z6,z786])],[(0,[z10,z1,z2,z4,z474,z6])],[(0,[z8,z0,z1,z2,z6,z408]),(0,[z0,z1,z261,z2,z4,z6]),(0,[z1501,z0,z1,z2,z4,z6])],[(0,[z1502,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z190,z27]),(0,[z0,z1,z1503,z2,z4,z6]),(0,[z253,z1,z17,z2,z4,z6])],[(0,[z0,z1,z1504,z4,z5,z6]),(0,[z0,z1,z1380,z4,z5,z6]),(0,[z11,z0,z1,z189,z2,z6]),(0,[z888,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z232,z58,z6])],[(0,[z0,z1505,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z1506])],[(0,[z1507,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z1508,z6])],[(0,[z1509,z0,z1,z2,z4,z6]),(0,[z399,z286,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1510,z6])],[(0,[z7,z36,z2,z4,z16,z6]),(0,[z33,z1,z2,z103,z16,z6]),(0,[z8,z0,z30,z31,z5,z6]),(0,[z0,z1,z2,z4,z1511,z6]),(0,[z0,z98,z215,z2,z4,z6])],[(0,[z1512,z0,z1,z2,z4,z6])],[(0,[z0,z1,z17,z2,z584,z6]),(0,[z0,z1,z2,z1513,z4,z6]),(0,[z186,z0,z2,z4,z244,z168])],[(0,[z0,z1,z2,z14,z6,z108]),(0,[z0,z615,z59,z2,z5,z6]),(0,[z0,z1,z1514,z2,z4,z6]),(0,[z0,z1,z2,z16,z14,z6]),(0,[z0,z1,z17,z4,z422,z6]),(0,[z390,z0,z318,z2,z5,z6])],[(0,[z0,z361,z2,z4,z16,z6]),(0,[z0,z524,z2,z4,z16,z6])],[(0,[z0,z1,z479,z2,z5,z6]),(0,[z0,z1,z362,z2,z5,z6])]],
   [[(0,[z0,z1,z2,z147,z50,z6])],[(0,[z1515,z0,z1,z2,z4,z6]),(0,[z8,z0,z215,z2,z4,z6])],[(0,[z1,z2,z4,z187,z738,z6]),(0,[z0,z17,z2,z4,z278,z6]),(0,[z0,z96,z2,z400,z4,z6])],[(0,[z0,z19,z1,z2,z265,z6])],[(0,[z0,z96,z69,z5,z14,z6]),(0,[z0,z1516,z1,z2,z4,z6]),(0,[z1517,z0,z1,z2,z4,z6])],[(0,[z1518,z0,z1,z2,z4,z6])],[(0,[z8,z0,z1,z2,z6,z402]),(0,[z8,z0,z1,z2,z739,z6]),(0,[z277,z0,z1,z2,z14,z6]),(0,[z0,z19,z1,z171,z362,z2])],[(0,[z10,z0,z1,z2,z442,z6]),(0,[z8,z0,z1,z2,z439,z6]),(0,[z0,z1519,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1520,z6])],[(0,[z11,z10,z1,z2,z4,z6]),(0,[z34,z0,z19,z59,z2,z6]),(0,[z0,z698,z59,z2,z5,z6]),(0,[z0,z1,z2,z5,z553,z6]),(0,[z0,z1,z1521,z2,z4,z6])],[],[(0,[z0,z36,z375,z2,z4,z6]),(0,[z33,z1,z2,z861,z5,z6]),(0,[z0,z1522,z1,z2,z4,z6]),(0,[z0,z1,z83,z377,z5,z62])],[(0,[z35,z0,z2,z4,z244,z6]),(0,[z0,z12,z215,z2,z4,z6]),(0,[z8,z0,z1,z932,z2,z6]),(0,[z99,z0,z1,z4,z27,z22])],[(0,[z0,z1,z2,z4,z16,z6]),(0,[z274,z0,z1,z2,z4,z497]),(0,[z8,z277,z0,z1,z2,z6]),(0,[z0,z1388,z1,z4,z6,z27])],[(0,[z8,z1523,z0,z1,z2,z6]),(0,[z8,z0,z1,z210,z2,z5])],[(1,[z0,z2,z4,z6,z804]),(0,[z8,z0,z1,z2,z6,z453])],[(0,[z11,z0,z215,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1524,z6]),(0,[z1,z102,z1028,z4,z5,z6]),(0,[z10,z0,z1337,z2,z4,z6]),(0,[z99,z0,z1,z4,z183,z22])],[(0,[z0,z1,z1525,z2,z4,z6]),(0,[z0,z1,z2,z4,z1526,z6]),(0,[z0,z215,z2,z4,z103,z6]),(0,[z10,z1,z2,z4,z6,z300])],[(0,[z0,z1,z2,z232,z165,z6])],[(0,[z0,z1,z1527,z2,z4,z6]),(0,[z89,z1,z4,z5,z151,z114]),(0,[z1528,z1,z2,z4,z5,z6]),(0,[z0,z117,z2,z4,z5,z85])],[(0,[z0,z398,z2,z400,z4,z6]),(0,[z0,z352,z2,z4,z16,z6]),(0,[z0,z1,z2,z45,z204,z6]),(0,[z0,z1,z1274,z2,z14,z6])],[],[(0,[z0,z1,z2,z4,z1529,z6]),(0,[z11,z396,z1,z2,z4,z6]),(0,[z0,z19,z1,z2,z4,z26])],[(0,[z28,z0,z1,z176,z4,z6]),(0,[z0,z1,z2,z4,z1530,z6])],[(0,[z372,z1,z4,z5,z29,z6]),(0,[z0,z1,z1531,z2,z4,z6])],[(0,[z437,z0,z1,z2,z38,z6]),(0,[z8,z1532,z0,z1,z2,z6]),(0,[z0,z1,z1533,z2,z4,z6]),(0,[z0,z17,z2,z4,z6,z282])],[(0,[z1534,z0,z1,z2,z4,z6]),(0,[z0,z19,z1,z2,z442,z6]),(0,[z0,z96,z69,z442,z5,z6]),(0,[z0,z1,z2,z4,z1535,z6])],[(0,[z0,z1536,z2,z4,z5,z6]),(0,[z8,z0,z117,z2,z5,z85]),(0,[z91,z0,z1,z2,z222,z6]),(0,[z0,z1,z134,z2,z20,z14])],[(0,[z0,z1,z2,z288,z14,z6]),(0,[z115,z0,z1,z251,z4,z6])],[(0,[z0,z19,z1,z665,z2,z4]),(0,[z0,z1,z2,z4,z6,z1537])],[(0,[z0,z1,z2,z4,z6,z1538]),(0,[z0,z1,z1539,z2,z4,z6]),(0,[z452,z0,z215,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1540,z6]),(0,[z0,z387,z2,z4,z16,z6]),(0,[z0,z12,z1,z2,z1365,z6])]],
   [[(0,[z253,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z16,z278,z6])],[(0,[z0,z1,z2,z584,z5,z6]),(0,[z0,z1,z2,z5,z1541,z6]),(1,[z0,z855,z2,z4,z6]),(0,[z0,z1,z1542,z2,z4,z6]),(0,[z0,z1,z2,z4,z1543,z6]),(0,[z0,z1,z2,z4,z6,z1544]),(0,[z0,z1,z1545,z2,z4,z6])],[(0,[z328,z0,z1,z2,z4,z6]),(0,[z89,z0,z1,z2,z4,z190]),(0,[z0,z1,z799,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z1546]),(0,[z11,z0,z1,z2,z927,z6]),(0,[z1547,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z5,z14,z344])],[(0,[z8,z0,z1,z2,z1347,z6]),(0,[z399,z0,z1,z101,z2,z6])],[(0,[z372,z0,z1,z4,z5,z6]),(0,[z0,z1,z101,z2,z40,z27])],[(0,[z0,z1548,z2,z4,z5,z6]),(0,[z1549,z0,z1,z2,z4,z6]),(0,[z10,z0,z1,z2,z20,z14]),(0,[z1550,z0,z1,z2,z4,z6]),(0,[z0,z1,z466,z2,z4,z498]),(0,[z0,z216,z1,z2,z14,z6]),(0,[z0,z1,z134,z208,z2,z6])],[(0,[z0,z1,z2,z4,z6,z1218]),(0,[z8,z0,z150,z1,z2,z6]),(0,[z0,z1,z799,z2,z4,z27])],[(0,[z33,z19,z1,z2,z103,z6]),(0,[z0,z1,z118,z104,z6,z27]),(0,[z0,z1,z1551,z2,z4,z6]),(0,[z0,z78,z1,z176,z4,z6])],[(0,[z10,z0,z1,z2,z283,z6]),(0,[z404,z1,z2,z73,z5,z6]),(0,[z0,z1,z2,z4,z6,z1552]),(0,[z0,z96,z215,z2,z4,z6])],[(0,[z0,z1,z1553,z2,z4,z6]),(0,[z0,z1,z2,z4,z1554,z6])],[(0,[z1555,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1556,z6]),(0,[z0,z113,z1,z2,z47,z6]),(0,[z99,z0,z1,z4,z47,z22]),(0,[z8,z0,z1,z2,z778,z6])],[(0,[z0,z1,z2,z143,z95,z6])],[(0,[z0,z1,z2,z4,z6,z1557]),(0,[z0,z1,z1558,z2,z4,z6]),(0,[z0,z30,z950,z4,z5,z6]),(0,[z0,z1,z2,z1559,z5,z6]),(0,[z0,z1,z1560,z2,z14,z6])],[(0,[z0,z375,z2,z4,z47,z6]),(0,[z8,z0,z1,z2,z305,z6]),(0,[z0,z1,z17,z4,z44,z6]),(0,[z0,z1,z2,z14,z6,z1057])],[(0,[z0,z2,z4,z16,z567,z6])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z1561]),(0,[z28,z0,z855,z2,z4,z6]),(0,[z0,z2,z4,z5,z1562,z6])],[(0,[z0,z1,z417,z2,z6,z913])],[(0,[z0,z1,z4,z5,z6,z1563]),(0,[z0,z1,z2,z438,z6,z90])],[(0,[z64,z1,z2,z4,z41,z6]),(0,[z99,z0,z1,z5,z553,z22])],[(0,[z0,z1,z2,z4,z6,z1564]),(0,[z0,z2,z599,z4,z16,z6]),(0,[z0,z1,z805,z2,z5,z6]),(0,[z1,z2,z4,z6,z27,z300]),(0,[z0,z215,z362,z2,z4,z6])],[(0,[z0,z1565,z2,z4,z5,z6]),(0,[z1,z2,z861,z103,z5,z6]),(0,[z0,z1,z101,z2,z147,z6])],[(0,[z0,z1,z2,z4,z1092,z6]),(0,[z0,z2,z4,z16,z6,z282]),(0,[z0,z1566,z1,z2,z5,z6])],[(0,[z0,z113,z1,z2,z16,z6]),(0,[z0,z138,z141,z2,z5,z6]),(0,[z1567,z0,z1,z2,z4,z6]),(0,[z99,z0,z1,z4,z16,z22]),(0,[z0,z1,z2,z4,z671,z27])],[(0,[z0,z1,z2,z38,z47,z6]),(0,[z8,z0,z1568,z2,z5,z6]),(0,[z0,z1,z2,z6,z1057,z27]),(0,[z790,z19,z1,z2,z4,z6])],[(0,[z28,z277,z1,z2,z4,z6]),(0,[z0,z1,z2,z86,z14,z6]),(0,[z0,z1,z5,z95,z6,z151]),(0,[z0,z745,z19,z2,z4,z6])],[(0,[z0,z1569,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1570,z6]),(0,[z1571,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z143,z14,z6]),(0,[z186,z8,z0,z1,z2,z27]),(0,[z0,z19,z1,z2,z4,z491]),(0,[z0,z1,z2,z4,z1572,z6])],[(0,[z0,z1,z2,z1573,z4,z5]),(0,[z186,z0,z2,z4,z106,z6])],[(0,[z0,z135,z234,z2,z4,z6]),(0,[z0,z12,z1,z2,z844,z6])],[(0,[z0,z1,z2,z4,z1574,z6]),(0,[z0,z1,z2,z16,z250,z6])]],
   [[(0,[z7,z36,z2,z5,z14,z6]),(0,[z0,z1,z658,z104,z5,z6]),(0,[z1575,z0,z1,z2,z4,z6])],[],[(0,[z0,z1,z1576,z4,z5,z6]),(0,[z0,z1,z2,z4,z1577,z6]),(0,[z0,z1,z2,z14,z6,z1137]),(0,[z0,z1,z24,z2,z6,z913])],[(0,[z11,z0,z1,z2,z342,z6]),(0,[z0,z1,z2,z5,z95,z6]),(0,[z0,z1,z2,z1048,z5,z6]),(0,[z0,z31,z2,z400,z4,z6]),(0,[z1578,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z70,z222,z6])],[(0,[z0,z1,z1579,z4,z5,z6]),(0,[z0,z1,z1580,z2,z4,z6]),(0,[z0,z1,z2,z1581,z5,z6])],[(0,[z0,z1,z2,z38,z16,z6]),(0,[z0,z1,z2,z1582,z5,z6]),(0,[z0,z1364,z2,z4,z5,z6]),(0,[z0,z1583,z1,z2,z4,z6])],[(0,[z0,z1,z2,z47,z14,z6]),(0,[z137,z206,z1,z2,z5,z6])],[(0,[z1,z2,z4,z47,z6,z300]),(0,[z0,z1,z101,z2,z222,z6])],[(0,[z0,z1,z2,z864,z5,z6]),(0,[z0,z1,z2,z4,z1584,z6]),(0,[z77,z0,z1,z5,z6,z285]),(0,[z0,z12,z1,z418,z4,z6])],[(0,[z0,z247,z2,z69,z4,z6]),(0,[z0,z1,z2,z4,z1585,z6]),(0,[z399,z0,z1,z2,z147,z6])],[(0,[z0,z1586,z2,z4,z5,z6]),(0,[z0,z31,z4,z5,z6,z678]),(0,[z0,z15,z512,z1,z5,z6]),(0,[z0,z1,z799,z2,z4,z40]),(0,[z0,z98,z1,z362,z2,z6])],[(0,[z0,z1,z4,z6,z151,z27]),(0,[z0,z12,z1,z350,z4,z6])],[(0,[z1355,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z1587]),(0,[z0,z12,z1,z4,z6,z515])],[(0,[z0,z2,z4,z47,z680,z6])],[(0,[z115,z0,z1,z176,z4,z6]),(0,[z34,z0,z59,z2,z6,z27]),(0,[z0,z12,z1,z4,z6,z517]),(0,[z0,z1,z799,z2,z4,z5])],[(0,[z0,z1,z1588,z2,z5,z6]),(0,[z1,z2,z4,z416,z6,z300]),(0,[z0,z1356,z2,z4,z5,z6]),(0,[z0,z1,z845,z2,z6,z27])],[(0,[z0,z19,z1,z2,z4,z497]),(1,[z1,z2,z4,z738,z6])],[(0,[z0,z1,z2,z4,z5,z1117]),(0,[z0,z215,z2,z73,z4,z6]),(0,[z74,z0,z94,z2,z4,z6]),(0,[z0,z1,z1589,z2,z4,z6]),(0,[z8,z0,z1,z261,z2,z6])],[(0,[z10,z0,z1,z2,z4,z1218]),(0,[z0,z98,z1,z107,z4,z6])],[(0,[z274,z0,z1,z2,z1238,z6]),(0,[z0,z1,z1590,z2,z5,z6])],[],[],[(0,[z0,z1,z2,z4,z1591,z6]),(1,[z0,z717,z2,z4,z6])],[(0,[z329,z0,z1,z21,z4,z6]),(0,[z0,z12,z1,z21,z4,z6])],[(0,[z366,z0,z1,z367,z2,z6])],[],[(0,[z0,z12,z1,z362,z2,z6])],[(0,[z0,z1,z2,z4,z51,z6]),(0,[z0,z1,z2,z451,z14,z6]),(0,[z0,z1,z1592,z2,z4,z6]),(0,[z0,z280,z19,z2,z4,z6]),(0,[z8,z0,z1,z2,z416,z6])],[(0,[z0,z1,z2,z828,z6,z203]),(0,[z0,z1,z1593,z2,z4,z6])],[(0,[z0,z1,z1594,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1595,z6]),(0,[z0,z247,z2,z4,z47,z6]),(0,[z0,z2,z4,z143,z278,z6]),(0,[z0,z1,z2,z4,z6,z1596])]],
   [[(0,[z0,z1,z2,z1597,z5,z6]),(0,[z1598,z372,z0,z1,z4,z6]),(0,[z0,z1,z2,z4,z1599,z6]),(0,[z0,z2,z4,z16,z6,z629])],[(0,[z0,z1,z2,z4,z6,z1600]),(0,[z0,z1,z2,z1601,z4,z6]),(0,[z0,z1,z2,z442,z6,z27]),(0,[z1602,z0,z1,z2,z4,z6])],[(0,[z396,z1,z37,z2,z4,z6]),(0,[z1603,z0,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z576,z6]),(0,[z8,z10,z0,z1,z2,z6]),(0,[z0,z12,z1,z231,z4,z6]),(0,[z0,z1,z2,z265,z47,z6]),(0,[z0,z1,z2,z106,z14,z6]),(0,[z0,z98,z1,z2,z14,z6])],[(0,[z8,z129,z37,z2,z5,z6]),(1,[z8,z0,z1,z2,z408])],[],[(0,[z186,z0,z2,z4,z182,z6]),(0,[z762,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1023,z6])],[(0,[z0,z1,z2,z4,z1604,z6]),(0,[z0,z1,z24,z2,z46,z6]),(0,[z1605,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z1606]),(0,[z0,z1,z2,z320,z14,z6]),(0,[z0,z1,z2,z4,z6,z1607]),(0,[z8,z0,z1,z2,z5,z227]),(0,[z0,z1,z4,z6,z1106,z27])],[(0,[z0,z1,z2,z1608,z5,z6]),(0,[z0,z1609,z1,z2,z4,z6]),(1,[z0,z1341,z1,z4,z6]),(0,[z0,z1,z158,z2,z6,z90]),(0,[z0,z1610,z1,z2,z4,z6]),(0,[z0,z1,z2,z5,z712,z111])],[(0,[z0,z96,z69,z4,z5,z6]),(0,[z0,z1,z2,z4,z1611,z6]),(0,[z0,z30,z19,z31,z4,z6]),(0,[z0,z152,z1,z4,z62,z6]),(0,[z0,z1,z2,z4,z1612,z6]),(0,[z0,z1,z362,z2,z165,z6])],[(0,[z186,z0,z195,z2,z4,z6]),(0,[z0,z1,z580,z2,z1003,z6])],[(0,[z0,z1,z2,z219,z5,z14]),(0,[z0,z1,z1613,z2,z5,z6]),(0,[z399,z0,z1,z2,z864,z6])],[(0,[z0,z1,z1614,z2,z4,z6]),(0,[z0,z1615,z1,z2,z4,z6]),(0,[z0,z195,z1,z2,z4,z6]),(0,[z1549,z253,z1,z2,z4,z6])],[(0,[z0,z1,z410,z2,z14,z6]),(0,[z0,z1,z2,z4,z1616,z6]),(0,[z0,z13,z2,z16,z14,z6]),(0,[z0,z1,z2,z4,z6,z1617]),(0,[z0,z2,z4,z5,z85,z719])],[(0,[z0,z195,z1,z2,z4,z85]),(0,[z0,z1,z2,z265,z16,z6]),(0,[z0,z1,z2,z4,z6,z1618]),(0,[z0,z1,z2,z1619,z4,z6]),(0,[z0,z2,z4,z6,z27,z282]),(0,[z8,z0,z1,z2,z14,z27]),(0,[z452,z0,z1,z362,z2,z6]),(0,[z0,z215,z2,z265,z5,z6])],[(0,[z8,z0,z1,z2,z47,z14])],[(0,[z0,z1620,z1,z2,z4,z6]),(0,[z0,z96,z299,z4,z5,z6]),(0,[z8,z396,z0,z1,z2,z6]),(0,[z0,z1,z2,z250,z6,z27])],[(0,[z10,z0,z113,z1,z2,z6]),(0,[z0,z1,z2,z53,z6,z27])],[(0,[z0,z1,z2,z4,z6,z1621]),(0,[z0,z12,z1,z479,z2,z6]),(0,[z1622,z0,z1,z2,z4,z6]),(0,[z0,z1,z1623,z2,z14,z6])],[(0,[z329,z0,z1,z2,z14,z6]),(0,[z0,z1,z2,z4,z6,z1624]),(0,[z1625,z0,z1,z2,z4,z6]),(0,[z1626,z0,z1,z2,z4,z6]),(0,[z0,z12,z1,z2,z14,z6]),(0,[z1,z2,z4,z6,z1627,z27])],[(0,[z129,z142,z37,z2,z4,z6]),(0,[z0,z1,z171,z2,z4,z190]),(0,[z8,z0,z12,z1,z2,z6])],[(0,[z0,z2,z4,z5,z278,z6]),(0,[z10,z0,z1,z2,z45,z6]),(0,[z0,z1,z2,z5,z1628,z6]),(0,[z0,z1629,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z6,z393]),(0,[z0,z1,z1630,z2,z4,z6])],[(0,[z0,z1,z2,z5,z1631,z6]),(0,[z11,z0,z1,z479,z2,z6]),(0,[z1598,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z250,z6,z214]),(0,[z0,z1,z17,z2,z1317,z6]),(0,[z1522,z1,z2,z4,z6,z300])],[(0,[z0,z195,z1,z2,z4,z214]),(0,[z0,z1,z2,z4,z1632,z6]),(0,[z0,z1,z595,z5,z533,z6]),(0,[z0,z1,z518,z2,z147,z6])],[],[(0,[z7,z36,z17,z2,z4,z6]),(0,[z544,z1,z2,z73,z5,z6]),(0,[z0,z1,z5,z14,z6,z151]),(0,[z0,z398,z2,z4,z85,z6]),(0,[z1,z2,z4,z6,z1627,z214]),(0,[z8,z0,z1,z1477,z5,z6])],[(0,[z7,z12,z36,z2,z4,z6]),(0,[z0,z1,z1633,z2,z4,z6]),(0,[z0,z1634,z1,z2,z4,z6])],[(0,[z434,z0,z1,z2,z46,z6]),(0,[z8,z0,z1,z2,z16,z14]),(0,[z0,z1,z1419,z2,z4,z6])],[(0,[z0,z1,z1635,z2,z4,z6]),(0,[z0,z440,z2,z4,z16,z6])],[(0,[z7,z1067,z2,z4,z5,z6]),(0,[z0,z96,z454,z1,z4,z6]),(0,[z0,z1,z2,z14,z6,z1204]),(0,[z1636,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1637,z5,z6]),(0,[z8,z0,z1,z2,z5,z263])],[(0,[z89,z1,z234,z2,z4,z114]),(0,[z0,z1,z479,z2,z6,z27]),(0,[z0,z1,z580,z2,z6,z27]),(0,[z99,z0,z1,z5,z14,z22]),(0,[z0,z1,z2,z4,z1638,z6])],[(0,[z0,z1,z2,z5,z1639,z6]),(0,[z25,z7,z36,z2,z4,z6]),(0,[z0,z1640,z1,z2,z4,z6])]],
   [[(0,[z0,z2,z4,z47,z6,z282]),(0,[z0,z280,z2,z45,z5,z6]),(0,[z286,z0,z1,z101,z2,z6])],[(0,[z329,z271,z1,z2,z4,z6]),(1,[z0,z1,z799,z2,z4])],[(0,[z0,z1,z2,z4,z6,z1641]),(0,[z1642,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1643,z6])],[(0,[z0,z1,z1644,z2,z5,z6]),(0,[z0,z1,z2,z4,z6,z1645]),(0,[z0,z1,z1646,z2,z4,z6]),(0,[z0,z19,z215,z2,z265,z6])],[(0,[z0,z1,z2,z4,z6,z1647]),(0,[z1,z2,z1028,z4,z5,z6])],[(0,[z1648,z0,z1,z2,z4,z6]),(0,[z1649,z0,z1,z2,z4,z6])],[(0,[z10,z0,z1,z2,z1238,z6]),(0,[z452,z0,z1,z2,z14,z6])],[(0,[z8,z0,z1,z2,z571,z6]),(0,[z8,z0,z1,z976,z5,z6]),(0,[z274,z192,z1,z2,z4,z6])],[(0,[z0,z1,z2,z47,z250,z6]),(0,[z0,z19,z1,z2,z45,z6]),(0,[z0,z1,z2,z989,z6,z27])],[],[(0,[z0,z1,z2,z1650,z4,z6])],[(0,[z129,z1067,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z433,z27])],[(0,[z0,z1,z2,z4,z1651,z6]),(0,[z0,z1,z17,z2,z147,z6])],[(0,[z10,z0,z1,z2,z377,z6]),(0,[z0,z82,z1,z2,z751,z6])],[(0,[z10,z0,z1,z2,z711,z6]),(0,[z1652,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z1653,z5,z6]),(0,[z8,z0,z1,z2,z50,z6]),(0,[z0,z1654,z1,z2,z4,z6])],[(0,[z0,z1,z1655,z2,z4,z6]),(0,[z0,z1,z1656,z2,z4,z6])],[(0,[z0,z1,z21,z4,z44,z6]),(1,[z1,z2,z4,z5,z716]),(0,[z0,z1657,z1,z2,z4,z6])],[(0,[z0,z96,z2,z4,z50,z6]),(0,[z0,z1,z2,z4,z1658,z6]),(0,[z0,z1,z443,z2,z14,z6])],[(0,[z0,z1659,z1,z2,z5,z6]),(0,[z1660,z0,z1,z2,z4,z6]),(0,[z0,z1,z1661,z2,z4,z6])],[(0,[z0,z1662,z2,z4,z5,z6]),(0,[z0,z1663,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1664]),(0,[z0,z1,z466,z2,z14,z6])],[(0,[z1665,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1666,z6])],[(0,[z0,z1667,z1,z2,z4,z6]),(0,[z10,z0,z1,z4,z6,z151]),(0,[z0,z152,z2,z4,z85,z6]),(0,[z341,z0,z2,z4,z47,z6])],[(0,[z28,z0,z215,z2,z4,z6]),(0,[z0,z117,z2,z67,z5,z85]),(0,[z0,z1,z2,z4,z1668,z6])],[(0,[z64,z0,z1,z2,z4,z6]),(0,[z0,z1669,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z1034]),(0,[z0,z2,z4,z85,z6,z214]),(0,[z0,z1,z2,z4,z6,z1670]),(0,[z0,z1,z2,z4,z6,z1228]),(0,[z8,z0,z1369,z1,z2,z6]),(0,[z0,z19,z1,z2,z1238,z6])],[(0,[z0,z1,z2,z4,z6,z1671]),(0,[z0,z1,z2,z1672,z4,z6]),(0,[z0,z96,z69,z4,z182,z6]),(0,[z0,z1,z109,z2,z4,z6]),(0,[z99,z0,z4,z5,z282,z22]),(0,[z8,z0,z1,z215,z2,z6])],[],[(0,[z0,z1,z4,z16,z6,z1106]),(0,[z0,z1,z83,z4,z62,z27]),(0,[z8,z0,z1,z1275,z2,z6])],[],[(0,[z33,z1,z2,z103,z6,z27]),(0,[z0,z1,z2,z4,z166,z6])],[(0,[z1673,z0,z1,z2,z4,z6]),(0,[z11,z675,z1,z2,z4,z6]),(0,[z0,z1,z83,z4,z47,z62]),(0,[z0,z1,z2,z172,z14,z6]),(0,[z0,z1,z1037,z2,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z1674,z6]),(0,[z0,z19,z1,z2,z377,z6])],[(0,[z8,z0,z1,z2,z279,z5])],[(0,[z1675,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1676,z6]),(0,[z341,z0,z2,z4,z16,z6])],[(0,[z11,z0,z1,z2,z125,z6]),(0,[z0,z2,z4,z50,z6,z214]),(0,[z99,z253,z1,z4,z5,z22]),(0,[z99,z0,z215,z2,z4,z6])],[(0,[z1523,z0,z1,z2,z4,z6]),(0,[z372,z0,z1,z4,z6,z27]),(0,[z8,z0,z1,z2,z5,z556])],[(0,[z0,z1,z1677,z2,z5,z6]),(0,[z286,z0,z1,z2,z147,z6])],[(0,[z0,z1,z2,z893,z47,z6]),(0,[z0,z12,z1,z4,z509,z6]),(0,[z0,z215,z2,z4,z6,z72])],[(0,[z1678,z0,z1,z2,z4,z6]),(0,[z532,z0,z141,z2,z5,z6])],[(0,[z0,z1,z2,z4,z6,z1679]),(0,[z0,z1,z2,z4,z1680,z6]),(0,[z0,z78,z215,z2,z4,z6])],[(0,[z0,z2,z4,z1064,z16,z6])],[(0,[z0,z717,z83,z2,z4,z6]),(0,[z0,z1,z2,z20,z5,z14])],[(0,[z129,z37,z2,z4,z47,z6]),(0,[z0,z1,z2,z4,z6,z1681]),(0,[z1682,z372,z0,z1,z4,z6]),(0,[z0,z30,z31,z4,z5,z6]),(0,[z0,z1,z83,z4,z16,z62])],[(0,[z1067,z37,z2,z4,z5,z6]),(0,[z7,z0,z215,z2,z4,z6]),(0,[z0,z1683,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z1511,z6])],[(0,[z0,z1,z4,z5,z62,z476]),(0,[z0,z1,z2,z4,z1684,z6])],[(0,[z329,z0,z1,z2,z874,z6]),(0,[z0,z12,z1,z2,z874,z6]),(0,[z0,z2,z4,z1147,z6,z282])],[(0,[z25,z8,z0,z1,z2,z6]),(0,[z0,z1,z2,z4,z1685,z6])],[(0,[z0,z1,z2,z4,z6,z27]),(0,[z0,z1,z2,z4,z6,z1686]),(0,[z399,z0,z1,z2,z4,z608]),(0,[z0,z1,z2,z4,z1687,z6])],[(0,[z8,z0,z1,z2,z144,z6]),(0,[z0,z1,z2,z5,z713,z6])],[(0,[z0,z1,z2,z1688,z5,z6]),(0,[z0,z1,z2,z4,z6,z1689])],[(0,[z7,z396,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1690,z6]),(0,[z28,z1,z307,z4,z5,z6]),(0,[z0,z1,z2,z4,z1691,z6]),(0,[z10,z0,z1,z101,z2,z6]),(0,[z0,z1,z17,z2,z853,z6])],[(0,[z1692,z0,z1,z2,z4,z6]),(0,[z0,z138,z215,z2,z4,z6]),(0,[z0,z1,z2,z4,z1413,z6]),(0,[z0,z1,z805,z2,z6,z27]),(0,[z0,z215,z1247,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1693,z6]),(0,[z0,z1,z2,z67,z5,z6]),(0,[z0,z12,z1,z2,z250,z6])],[(0,[z437,z0,z1,z2,z14,z6]),(0,[z0,z1,z1694,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z214]),(0,[z0,z1,z1251,z2,z16,z6]),(0,[z0,z1,z2,z4,z70,z6])],[(0,[z129,z37,z2,z4,z16,z6]),(0,[z1,z2,z4,z5,z29,z156]),(0,[z0,z12,z1,z118,z104,z6]),(0,[z0,z15,z1,z536,z5,z6])],[(0,[z0,z154,z1,z2,z4,z27]),(0,[z0,z1,z1695,z2,z53,z6]),(0,[z0,z1,z1464,z2,z14,z6]),(0,[z211,z0,z1,z5,z6,z285])],[(0,[z0,z1,z17,z2,z342,z6]),(0,[z0,z1,z2,z4,z1696,z6]),(0,[z0,z1,z2,z4,z407,z27]),(0,[z0,z1,z176,z362,z2,z6])],[(0,[z129,z0,z215,z2,z4,z6]),(0,[z8,z0,z1,z2,z320,z6]),(0,[z11,z8,z1,z2,z187,z6]),(0,[z0,z1,z805,z2,z6,z214]),(0,[z8,z0,z1,z17,z2,z6])],[],[(0,[z11,z105,z1,z2,z4,z6]),(0,[z0,z1,z2,z1697,z5,z6])],[(0,[z0,z1698,z1,z2,z4,z6])],[(0,[z10,z1,z2,z4,z6,z585]),(0,[z0,z1,z2,z4,z6,z1699]),(0,[z0,z1,z2,z67,z106,z6])],[(0,[z1700,z0,z1,z2,z4,z6])]],
   [[(0,[z28,z477,z1,z4,z5,z6]),(0,[z570,z10,z1,z2,z4,z6]),(0,[z0,z152,z1,z2,z14,z6]),(0,[z0,z1,z2,z14,z6,z408])],[(0,[z0,z1,z1701,z2,z4,z6]),(0,[z0,z135,z2,z4,z47,z6]),(0,[z1682,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z14,z6,z1298])],[(0,[z0,z1702,z2,z4,z5,z6]),(0,[z0,z436,z1,z2,z265,z6])],[(0,[z0,z1,z2,z1005,z5,z6]),(0,[z0,z374,z375,z2,z4,z6])],[(0,[z329,z0,z1,z2,z4,z1218]),(0,[z0,z113,z19,z1,z2,z6]),(0,[z0,z1,z109,z4,z44,z6]),(0,[z8,z0,z1,z443,z2,z6])],[(0,[z0,z1,z2,z584,z358,z6]),(0,[z1703,z0,z1,z2,z5,z6])],[(0,[z0,z30,z215,z2,z4,z6]),(0,[z8,z0,z1,z2,z598,z6]),(0,[z0,z19,z1,z101,z2,z6])],[(0,[z0,z1,z2,z4,z6,z1704]),(0,[z0,z1,z1695,z2,z4,z6]),(0,[z0,z1,z2,z4,z244,z6]),(0,[z0,z15,z215,z2,z4,z6])],[(0,[z10,z0,z1,z2,z53,z6]),(0,[z0,z1446,z2,z4,z5,z6]),(0,[z0,z454,z1,z17,z4,z6])],[(0,[z0,z1,z2,z4,z1705,z6])],[(0,[z0,z1,z2,z4,z6,z1706]),(0,[z1214,z8,z0,z1,z2,z6])],[(1,[z0,z1,z884,z2,z6]),(0,[z0,z19,z1,z101,z2,z27])],[(0,[z0,z1,z1707,z2,z4,z6]),(0,[z0,z1,z94,z2,z14,z6]),(0,[z0,z1708,z1,z2,z4,z6]),(0,[z0,z1,z134,z2,z4,z6])],[(0,[z0,z135,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z1709,z6]),(0,[z0,z296,z1,z17,z4,z6]),(0,[z0,z894,z215,z2,z4,z6])],[],[(0,[z7,z10,z36,z2,z4,z6]),(0,[z115,z0,z215,z2,z4,z6])],[(0,[z1710,z0,z1,z2,z4,z6]),(0,[z0,z2,z4,z47,z742,z6]),(0,[z0,z1,z215,z2,z265,z6])],[(0,[z123,z28,z1,z4,z5,z6]),(0,[z0,z1711,z1,z2,z4,z6]),(0,[z0,z1,z176,z2,z14,z6])],[(0,[z28,z150,z1,z164,z4,z6]),(0,[z127,z12,z1,z2,z73,z6]),(0,[z0,z31,z2,z4,z50,z6]),(0,[z0,z1712,z1,z2,z4,z6])],[(0,[z7,z8,z36,z2,z5,z6]),(0,[z0,z1,z2,z14,z6,z402]),(0,[z0,z1,z2,z4,z6,z1713]),(0,[z0,z1,z17,z44,z14,z6]),(0,[z0,z215,z2,z4,z6,z22])],[(0,[z8,z0,z1,z2,z5,z535]),(0,[z1714,z0,z1,z2,z4,z6]),(0,[z0,z215,z24,z2,z4,z6]),(0,[z0,z1,z2,z147,z6,z27])],[(0,[z1715,z0,z1,z2,z4,z6]),(0,[z0,z1,z443,z118,z104,z6]),(0,[z0,z2,z4,z5,z6,z1197]),(0,[z0,z1,z134,z2,z6,z120])],[(0,[z0,z150,z1,z2,z4,z6]),(0,[z399,z0,z1,z2,z125,z6])],[(0,[z10,z0,z1,z2,z4,z6]),(0,[z7,z0,z247,z2,z4,z6]),(0,[z0,z1716,z2,z4,z278,z6]),(0,[z0,z667,z2,z4,z16,z6])],[(0,[z186,z0,z2,z4,z358,z6]),(0,[z0,z215,z2,z4,z40,z6])],[(0,[z8,z0,z1,z2,z14,z120])],[(0,[z0,z1,z2,z4,z6,z1717]),(0,[z0,z1,z2,z14,z6,z359]),(0,[z0,z1,z2,z4,z6,z1718]),(0,[z0,z1081,z2,z4,z6,z27]),(0,[z0,z1,z2,z147,z6,z214])],[(0,[z277,z0,z1,z2,z4,z6]),(0,[z0,z1719,z2,z4,z5,z6]),(0,[z0,z19,z1,z2,z53,z6]),(0,[z186,z0,z152,z2,z4,z6]),(0,[z0,z1,z261,z2,z14,z6]),(0,[z0,z12,z1424,z2,z4,z6])],[(0,[z0,z2,z4,z278,z6,z27]),(0,[z0,z113,z1,z2,z6,z27]),(0,[z0,z1,z2,z4,z40,z267])],[(0,[z437,z0,z1,z2,z283,z6]),(0,[z10,z0,z933,z1,z2,z6])],[(0,[z270,z1,z2,z103,z5,z6]),(0,[z10,z0,z280,z2,z4,z6]),(0,[z1720,z0,z1,z2,z4,z6]),(0,[z0,z280,z2,z4,z416,z6])],[(0,[z0,z1,z2,z4,z1721,z6]),(0,[z0,z138,z2,z76,z451,z6])]],
   [[(0,[z0,z36,z215,z2,z4,z6]),(0,[z0,z1,z2,z4,z733,z6]),(0,[z1376,z0,z1,z2,z6,z190]),(0,[z1722,z1,z2,z4,z5,z6]),(0,[z0,z1,z101,z2,z47,z6])],[(0,[z0,z1,z1723,z2,z4,z6])],[(0,[z0,z1,z2,z1358,z5,z6]),(0,[z1724,z0,z1,z2,z4,z6])],[(0,[z8,z0,z1,z2,z5,z6]),(0,[z0,z1725,z1,z2,z4,z6]),(0,[z1,z2,z4,z5,z6,z1726]),(0,[z0,z1,z2,z4,z1233,z6]),(0,[z0,z1,z2,z70,z6,z90])],[(0,[z0,z1,z2,z4,z1727,z6]),(0,[z28,z0,z1,z21,z4,z6]),(0,[z0,z1,z2,z5,z6,z1728]),(0,[z1729,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1730,z4,z6]),(0,[z35,z0,z94,z2,z4,z6]),(0,[z34,z0,z17,z59,z2,z6])],[(0,[z28,z19,z1,z164,z4,z6]),(0,[z0,z1,z2,z4,z1318,z6])],[(0,[z0,z1,z1731,z2,z4,z6]),(0,[z115,z1,z102,z4,z63,z6]),(0,[z0,z1,z2,z125,z5,z6]),(0,[z11,z1,z2,z4,z6,z128]),(0,[z0,z1,z1732,z2,z377,z6]),(0,[z0,z1,z101,z2,z6,z90])],[(0,[z0,z1,z2,z1733,z5,z6]),(0,[z10,z0,z2,z4,z6,z282]),(0,[z0,z1,z2,z4,z1320,z6]),(0,[z341,z0,z2,z5,z14,z6])],[(0,[z0,z1,z2,z38,z6,z27]),(0,[z0,z1,z1734,z2,z4,z6]),(0,[z0,z1,z2,z1040,z5,z6])],[(0,[z0,z19,z1,z2,z4,z6]),(0,[z0,z1735,z1,z4,z5,z6]),(0,[z8,z0,z280,z2,z5,z6])],[(0,[z28,z0,z454,z1,z4,z6]),(0,[z11,z0,z1,z2,z265,z6]),(0,[z0,z1,z260,z2,z60,z6]),(0,[z0,z19,z1,z2,z147,z6])],[(0,[z0,z81,z2,z4,z16,z6]),(0,[z0,z1,z2,z4,z752,z6]),(0,[z0,z195,z215,z2,z4,z6]),(0,[z0,z1,z101,z2,z16,z6]),(0,[z0,z12,z1,z4,z6,z48]),(0,[z0,z1,z2,z204,z553,z6])],[(0,[z0,z1,z2,z4,z6,z1736]),(0,[z0,z1,z2,z4,z1737,z6])],[(0,[z0,z1,z2,z4,z1738,z6]),(0,[z0,z1739,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1740]),(0,[z0,z1,z1741,z2,z377,z6]),(0,[z8,z0,z1,z2,z1572,z6])],[(0,[z0,z1742,z1,z2,z4,z6]),(0,[z0,z1743,z1,z2,z4,z6]),(0,[z0,z1,z201,z2,z14,z6]),(0,[z8,z0,z1,z332,z2,z6])],[(0,[z0,z19,z1,z2,z147,z27])],[(0,[z0,z1,z2,z4,z6,z1744]),(0,[z0,z1,z2,z4,z6,z203]),(0,[z0,z30,z247,z2,z4,z6]),(0,[z0,z215,z2,z4,z76,z6]),(0,[z0,z1,z4,z5,z6,z1106]),(0,[z0,z82,z12,z1,z2,z6]),(0,[z0,z1,z466,z2,z1262,z6])],[(0,[z186,z0,z2,z4,z47,z168])],[(0,[z0,z1,z1745,z2,z5,z6]),(0,[z1746,z0,z1,z2,z4,z6]),(0,[z0,z117,z189,z2,z5,z85])],[(0,[z99,z11,z0,z1,z4,z22]),(0,[z0,z1,z884,z2,z5,z6]),(0,[z8,z0,z1,z2,z222,z111]),(0,[z0,z1,z2,z14,z6,z1351]),(0,[z826,z0,z1,z2,z4,z6])],[(0,[z1747,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z47,z1131,z6])],[(0,[z0,z1748,z1,z2,z5,z6]),(0,[z0,z1,z1749,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z1750]),(0,[z139,z1,z2,z73,z5,z6]),(0,[z0,z1,z2,z377,z47,z6]),(0,[z0,z1,z2,z4,z1751,z6]),(0,[z8,z1722,z1,z2,z5,z6])],[(0,[z0,z1,z1752,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1753])],[(0,[z0,z835,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z204,z6])],[(0,[z89,z1,z2,z4,z5,z660]),(0,[z10,z277,z1,z2,z4,z6]),(0,[z0,z1,z2,z442,z97,z6]),(0,[z8,z0,z1,z2,z1584,z6])],[(0,[z0,z1,z2,z4,z6,z1754]),(0,[z1047,z1,z2,z4,z5,z6]),(0,[z0,z216,z1,z2,z4,z6]),(0,[z0,z19,z2,z4,z6,z282])],[(0,[z0,z1,z2,z4,z1755,z6]),(0,[z0,z1,z2,z51,z14,z6]),(0,[z0,z1,z2,z1756,z4,z6]),(0,[z0,z1,z2,z4,z1757,z6])],[(0,[z129,z37,z2,z5,z14,z6]),(0,[z28,z1,z164,z4,z5,z6]),(0,[z10,z115,z1,z102,z4,z6]),(0,[z89,z11,z1,z2,z4,z114]),(0,[z0,z2,z4,z5,z770,z6]),(0,[z8,z0,z1,z1758,z2,z6])],[(0,[z186,z0,z2,z4,z16,z168]),(1,[z0,z2,z4,z5,z719])],[(0,[z99,z0,z1,z4,z5,z660]),(0,[z0,z1,z176,z83,z4,z6])]],
   [[(0,[z0,z1,z2,z4,z1759,z6]),(0,[z0,z1,z2,z874,z5,z6]),(0,[z0,z1760,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z1761]),(0,[z0,z426,z2,z76,z5,z6]),(0,[z35,z0,z2,z4,z47,z6]),(0,[z1,z2,z4,z16,z6,z1627]),(0,[z0,z1,z1296,z2,z4,z47])],[(0,[z1762,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z1763,z6]),(0,[z0,z1,z2,z4,z1764,z6]),(0,[z1534,z0,z1,z2,z14,z6]),(0,[z11,z0,z1,z2,z442,z6]),(0,[z372,z0,z19,z1,z4,z6]),(0,[z0,z1341,z1,z4,z16,z6]),(0,[z0,z1568,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1765,z4,z5]),(0,[z0,z1,z2,z1766,z4,z6]),(0,[z0,z30,z398,z31,z4,z6]),(0,[z0,z1,z2,z377,z16,z6]),(0,[z0,z1,z1560,z2,z4,z6])],[(0,[z0,z135,z2,z5,z95,z6]),(0,[z0,z1,z2,z1767,z5,z6]),(0,[z0,z215,z31,z2,z4,z6]),(0,[z0,z1,z1768,z2,z4,z6])],[(0,[z10,z0,z1565,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1769]),(0,[z8,z0,z1,z2,z47,z408]),(0,[z0,z1,z2,z4,z6,z1770])],[(0,[z1771,z0,z1,z4,z5,z6]),(0,[z0,z1772,z1,z2,z4,z6]),(0,[z89,z1,z17,z2,z4,z114]),(0,[z1773,z0,z1,z2,z4,z6])],[(0,[z11,z1,z2,z4,z187,z6]),(0,[z1774,z0,z1,z2,z4,z6]),(0,[z0,z1,z118,z239,z5,z6]),(0,[z0,z98,z1,z1037,z2,z6]),(0,[z8,z0,z19,z1,z2,z14])],[(0,[z0,z1,z24,z2,z165,z6])],[(0,[z8,z115,z1,z102,z5,z6]),(0,[z0,z1,z2,z4,z1273,z6])],[(0,[z0,z1,z1775,z4,z5,z6]),(0,[z328,z0,z1,z2,z14,z6]),(0,[z762,z1,z2,z4,z16,z6]),(0,[z0,z1,z2,z1776,z14,z6])],[(0,[z0,z1777,z1,z2,z4,z6]),(0,[z0,z1,z4,z16,z6,z151]),(0,[z0,z1,z17,z197,z4,z6])],[(0,[z33,z12,z1,z2,z103,z6]),(0,[z34,z0,z741,z2,z5,z6]),(0,[z0,z1,z2,z591,z5,z14]),(0,[z0,z215,z215,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z1778]),(0,[z1779,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1780,z6])],[(0,[z0,z1,z2,z4,z6,z1781]),(1,[z0,z2,z4,z770,z6]),(0,[z0,z1398,z2,z4,z5,z6])],[(0,[z372,z0,z1,z4,z143,z6]),(0,[z0,z1,z2,z4,z1782,z6]),(0,[z0,z96,z375,z2,z4,z6]),(0,[z0,z685,z12,z1,z4,z6]),(0,[z0,z19,z1,z2,z4,z464])],[(0,[z0,z1,z2,z927,z5,z6]),(0,[z0,z1,z251,z4,z6,z72]),(0,[z0,z1,z189,z2,z5,z6])],[(0,[z0,z113,z1,z5,z6,z151])],[(0,[z0,z1,z4,z5,z6,z1783]),(0,[z10,z0,z902,z2,z4,z6])],[(0,[z7,z0,z2,z4,z50,z6]),(0,[z1784,z0,z1,z2,z4,z6]),(0,[z341,z0,z19,z362,z2,z6])],[(0,[z129,z19,z37,z2,z4,z6]),(0,[z0,z1,z2,z4,z1785,z6]),(0,[z0,z1,z1786,z2,z4,z6]),(0,[z0,z454,z1,z4,z6,z72])],[(0,[z0,z1,z2,z342,z47,z6]),(1,[z1,z2,z861,z5,z6]),(0,[z0,z98,z1,z2,z4,z267])],[(0,[z0,z1,z2,z4,z203,z22]),(0,[z0,z1,z479,z2,z97,z6]),(0,[z0,z1,z83,z4,z62,z382])],[(0,[z0,z1787,z1,z2,z4,z6]),(0,[z186,z0,z2,z4,z5,z706]),(0,[z0,z12,z1,z1037,z2,z6])],[(0,[z10,z0,z1,z2,z67,z6]),(0,[z0,z1,z17,z2,z125,z6]),(0,[z0,z1,z1788,z2,z4,z6]),(0,[z0,z1000,z98,z2,z4,z6]),(0,[z8,z0,z1,z83,z5,z62])],[(0,[z1789,z0,z1,z2,z4,z6]),(0,[z0,z1,z1716,z2,z4,z6]),(0,[z0,z1,z2,z1790,z5,z6]),(0,[z1791,z0,z1,z2,z4,z5]),(0,[z0,z30,z454,z1,z4,z6]),(0,[z0,z1,z189,z2,z106,z6]),(0,[z8,z0,z1252,z1,z2,z6]),(0,[z0,z19,z1792,z2,z4,z6])],[(0,[z1793,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z62,z203]),(0,[z0,z12,z1,z4,z6,z786]),(0,[z0,z1,z2,z4,z6,z120])],[(0,[z0,z1,z2,z1328,z5,z6]),(0,[z0,z1,z1794,z2,z4,z6]),(0,[z0,z1,z2,z4,z1795,z6]),(0,[z115,z0,z1,z21,z4,z6]),(0,[z0,z1,z2,z4,z143,z6]),(0,[z0,z12,z138,z2,z76,z6])],[(0,[z0,z1,z2,z38,z1727,z6]),(0,[z506,z0,z1,z2,z265,z6])],[(0,[z0,z1,z2,z49,z6,z120])],[(0,[z0,z1,z1796,z2,z4,z6]),(0,[z0,z1,z261,z118,z104,z6]),(0,[z8,z0,z1,z2,z6,z1057]),(0,[z0,z1,z2,z14,z1414,z6])]],
   [[(0,[z11,z0,z1,z2,z1628,z6]),(0,[z11,z0,z138,z2,z76,z6])],[(0,[z0,z1,z2,z4,z1797,z6]),(0,[z0,z1,z2,z4,z6,z1798]),(0,[z8,z0,z1,z2,z5,z485]),(0,[z341,z0,z17,z2,z4,z6])],[(0,[z0,z1,z2,z342,z16,z6]),(0,[z129,z0,z2,z4,z50,z6]),(0,[z10,z0,z1,z2,z38,z6]),(0,[z1799,z0,z1,z2,z4,z6]),(0,[z277,z212,z1,z2,z4,z6])],[(0,[z115,z0,z454,z1,z4,z6]),(0,[z8,z0,z1,z410,z2,z6])],[(0,[z0,z1,z1677,z2,z6,z27])],[(0,[z0,z1,z2,z4,z288,z6]),(0,[z11,z7,z36,z2,z4,z6]),(0,[z0,z1,z1800,z2,z4,z6]),(0,[z0,z1792,z2,z4,z5,z6]),(0,[z99,z0,z1,z4,z204,z22]),(0,[z8,z0,z1,z2,z70,z14]),(0,[z274,z0,z215,z2,z4,z6])],[(0,[z0,z1,z417,z2,z230,z6]),(0,[z0,z12,z1,z2,z995,z6])],[(0,[z0,z1,z1801,z2,z4,z6]),(0,[z127,z10,z1,z2,z73,z6]),(0,[z0,z2,z4,z5,z1802,z6]),(0,[z399,z0,z1,z2,z1048,z6]),(0,[z77,z0,z15,z1,z144,z6]),(0,[z0,z1,z2,z4,z498,z27]),(0,[z8,z0,z1,z2,z1123,z6])],[(0,[z0,z215,z2,z164,z4,z6])],[(0,[z8,z0,z1,z2,z5,z496]),(0,[z399,z0,z1,z2,z4,z190]),(0,[z0,z1,z17,z2,z553,z6]),(0,[z0,z1,z2,z1803,z5,z6]),(0,[z0,z1,z2,z4,z1108,z6])],[(0,[z1804,z0,z1,z2,z4,z6]),(0,[z1805,z0,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z86,z6]),(0,[z8,z0,z1,z2,z5,z397]),(0,[z0,z195,z2,z4,z85,z6]),(0,[z0,z1,z101,z2,z6,z155])],[(0,[z0,z1,z2,z1806,z4,z5]),(0,[z0,z1,z2,z4,z1807,z6]),(0,[z0,z1,z2,z4,z6,z1808]),(0,[z0,z1,z2,z194,z14,z6]),(0,[z0,z1,z2,z4,z6,z382]),(0,[z0,z215,z171,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1809,z6]),(0,[z0,z19,z1,z2,z67,z6]),(0,[z0,z2,z45,z5,z6,z282]),(0,[z341,z0,z19,z2,z14,z6])],[(0,[z0,z1,z2,z4,z1810,z6])],[(0,[z0,z113,z1,z234,z2,z6]),(0,[z0,z1,z1758,z2,z4,z6])],[],[(0,[z0,z1811,z1,z2,z4,z6]),(0,[z0,z19,z1,z580,z2,z6]),(0,[z0,z1243,z1,z2,z6,z267]),(0,[z99,z0,z1,z17,z4,z22])],[(0,[z0,z1,z1732,z2,z4,z6]),(0,[z0,z216,z1,z83,z4,z62])],[(0,[z11,z8,z10,z1,z2,z6]),(0,[z89,z1,z2,z4,z5,z114])],[(0,[z0,z1812,z1,z2,z4,z6]),(0,[z329,z0,z1,z356,z4,z6]),(0,[z0,z12,z1,z356,z4,z6]),(0,[z0,z12,z1,z17,z14,z6])],[(0,[z0,z1813,z1,z2,z4,z6]),(0,[z186,z0,z215,z2,z4,z6]),(0,[z1814,z0,z1,z2,z4,z6]),(0,[z0,z185,z2,z4,z6,z214])],[(0,[z0,z19,z1,z2,z38,z6]),(0,[z0,z1,z1815,z2,z4,z6])],[(0,[z129,z37,z17,z2,z4,z6]),(0,[z28,z1,z164,z38,z5,z6]),(0,[z0,z1,z1816,z2,z4,z6]),(0,[z926,z0,z1,z2,z4,z6]),(0,[z1817,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z204,z14,z6])],[(0,[z495,z0,z1,z2,z5,z14]),(0,[z0,z98,z1,z2,z4,z6]),(0,[z0,z98,z1,z176,z4,z6]),(0,[z253,z12,z1,z2,z4,z6]),(0,[z0,z82,z1,z17,z2,z6])],[(0,[z0,z1,z2,z4,z967,z6]),(0,[z0,z1,z2,z4,z6,z1818]),(0,[z0,z1,z1741,z2,z4,z6])],[(0,[z1819,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1820]),(0,[z0,z280,z17,z2,z4,z6]),(0,[z0,z280,z2,z4,z980,z6])],[],[(0,[z0,z12,z1,z57,z4,z6]),(0,[z0,z152,z1,z69,z4,z6]),(0,[z0,z12,z1243,z1,z2,z6])],[(0,[z0,z1,z2,z1821,z5,z6]),(0,[z0,z1,z2,z4,z1822,z6])],[(0,[z10,z0,z1,z189,z2,z6])],[],[(0,[z0,z12,z1,z2,z584,z6]),(0,[z7,z2,z4,z5,z6,z554]),(0,[z0,z215,z2,z4,z29,z6]),(0,[z0,z138,z741,z2,z5,z6]),(0,[z0,z1,z522,z2,z6,z90]),(0,[z0,z1,z2,z147,z6,z120])]],
   [[(0,[z0,z1,z2,z4,z1823,z6]),(0,[z1824,z0,z1,z2,z4,z6]),(0,[z124,z19,z1,z2,z4,z29]),(0,[z0,z96,z19,z69,z4,z6]),(0,[z0,z1825,z1,z2,z4,z6])],[(0,[z0,z1,z1826,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1827,z6]),(0,[z0,z1,z2,z14,z6,z393]),(0,[z8,z0,z1,z2,z5,z521]),(0,[z0,z454,z1,z4,z6,z22])],[(0,[z0,z745,z2,z4,z5,z6]),(0,[z1828,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z6,z1829]),(0,[z89,z0,z1,z2,z4,z203]),(0,[z1830,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z14,z707,z6]),(0,[z186,z0,z2,z5,z14,z168])],[(0,[z0,z1,z2,z5,z1831,z6]),(0,[z1832,z0,z1,z2,z4,z6])],[(0,[z0,z30,z17,z31,z4,z6]),(0,[z0,z1,z2,z4,z1833,z6]),(0,[z34,z0,z2,z5,z6,z312]),(0,[z0,z1,z2,z4,z1834,z6])],[(0,[z0,z1,z1623,z2,z4,z6]),(0,[z8,z188,z0,z1,z2,z6])],[(0,[z0,z113,z1,z2,z143,z6]),(0,[z0,z1,z2,z4,z1776,z6])],[(0,[z0,z1,z2,z4,z1835,z6]),(0,[z0,z1,z2,z4,z97,z6])],[(0,[z0,z215,z2,z4,z85,z6])],[(0,[z541,z10,z1,z2,z4,z6]),(0,[z0,z2,z5,z14,z278,z6]),(0,[z0,z1,z2,z540,z4,z27]),(0,[z0,z1346,z2,z4,z5,z6])],[(0,[z0,z1836,z2,z4,z5,z6]),(0,[z0,z1837,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1838]),(0,[z0,z19,z1,z2,z4,z198])],[(0,[z0,z1,z2,z4,z1839,z6]),(0,[z458,z0,z1,z4,z6,z48]),(0,[z0,z1000,z19,z2,z4,z6])],[(0,[z0,z1,z2,z14,z6,z190]),(0,[z11,z124,z1,z2,z4,z29]),(0,[z0,z96,z950,z4,z5,z6]),(0,[z0,z2,z4,z5,z85,z511]),(0,[z8,z0,z1,z2,z5,z636])],[(0,[z0,z1395,z2,z4,z5,z6]),(0,[z188,z0,z1,z2,z14,z6]),(0,[z0,z1,z2,z4,z5,z712]),(0,[z1159,z19,z1,z2,z4,z6])],[(0,[z8,z0,z1,z2,z166,z6]),(0,[z0,z19,z1,z189,z2,z6]),(0,[z0,z1,z2,z5,z6,z1840])],[(0,[z338,z1,z2,z103,z5,z6]),(0,[z11,z0,z135,z2,z4,z6]),(0,[z415,z0,z1,z2,z5,z14])],[(0,[z1153,z0,z1,z2,z47,z6])],[(0,[z0,z1,z1841,z2,z4,z6]),(0,[z0,z1,z2,z4,z1842,z6]),(0,[z0,z1,z2,z834,z5,z6])],[(0,[z0,z195,z1,z2,z14,z6]),(0,[z0,z1,z1843,z2,z4,z6]),(0,[z0,z215,z2,z1844,z4,z6])],[(1,[z1,z1028,z4,z5,z6]),(0,[z10,z0,z82,z1,z2,z6]),(0,[z25,z1,z2,z4,z420,z6]),(0,[z0,z1,z2,z4,z1845,z6])],[(0,[z0,z1,z163,z2,z14,z6]),(0,[z0,z135,z12,z2,z4,z6]),(0,[z1,z2,z4,z5,z6,z1627])],[(0,[z10,z0,z215,z2,z4,z6]),(0,[z0,z12,z1,z4,z6,z702]),(0,[z0,z2,z4,z742,z5,z6]),(0,[z35,z8,z0,z2,z47,z6])],[(0,[z115,z1,z102,z4,z320,z6])],[(0,[z7,z36,z19,z2,z4,z6]),(0,[z0,z1341,z1,z4,z6,z168]),(0,[z77,z0,z15,z1,z5,z6])],[(0,[z0,z1,z2,z4,z47,z1461]),(0,[z8,z0,z1,z17,z44,z6])],[(0,[z0,z1,z2,z1184,z5,z6]),(0,[z0,z1,z2,z14,z50,z6])],[(0,[z0,z1,z2,z283,z47,z6]),(0,[z0,z1,z2,z4,z1846,z6]),(0,[z0,z1,z1847,z2,z5,z6])],[(0,[z0,z179,z215,z2,z4,z6])],[(0,[z89,z113,z1,z2,z5,z114]),(0,[z0,z2,z4,z1802,z6,z27])],[(0,[z186,z0,z247,z2,z4,z6]),(0,[z0,z135,z113,z2,z5,z6]),(0,[z8,z0,z1,z2,z5,z543])]],
   [[(0,[z0,z1,z4,z5,z6,z151]),(0,[z0,z1,z2,z1848,z4,z6]),(0,[z0,z1,z1849,z2,z4,z6]),(0,[z0,z1,z17,z357,z4,z6]),(0,[z132,z0,z1,z2,z4,z267])],[(0,[z0,z1,z2,z4,z1850,z6]),(0,[z0,z1,z1851,z2,z5,z6]),(0,[z0,z1,z17,z2,z265,z6]),(0,[z0,z215,z2,z4,z6,z111]),(0,[z0,z1,z2,z1262,z6,z27])],[(0,[z329,z0,z855,z2,z4,z6]),(0,[z1532,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1168]),(0,[z0,z2,z5,z14,z6,z282]),(0,[z8,z0,z1,z2,z1687,z6])],[(0,[z0,z1852,z2,z4,z5,z6]),(0,[z34,z10,z0,z59,z2,z6]),(0,[z8,z0,z215,z2,z5,z6])],[],[(0,[z28,z1,z1028,z4,z5,z6]),(0,[z10,z1,z646,z2,z4,z6]),(0,[z0,z1,z2,z1628,z6,z190]),(0,[z0,z280,z2,z4,z5,z6])],[(0,[z0,z1,z1853,z2,z4,z6]),(0,[z1854,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z125,z6,z27]),(0,[z0,z2,z4,z5,z6,z719])],[(0,[z0,z135,z2,z4,z1008,z6])],[(0,[z0,z1,z2,z4,z369,z6]),(0,[z0,z1,z2,z283,z16,z6]),(0,[z0,z454,z1,z4,z6,z612])],[(0,[z329,z0,z1,z2,z4,z1117]),(0,[z127,z1,z2,z73,z47,z6]),(0,[z0,z1,z2,z4,z6,z1855]),(0,[z0,z12,z1,z2,z4,z1117])],[(0,[z0,z19,z215,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1856,z6])],[(0,[z0,z1857,z1,z4,z5,z6]),(0,[z238,z0,z1,z2,z230,z6]),(0,[z372,z0,z1,z234,z4,z6]),(0,[z0,z12,z1,z2,z45,z6]),(0,[z1,z2,z4,z5,z6,z1393]),(0,[z8,z0,z1,z2,z27,z111])],[(0,[z0,z98,z1,z83,z4,z62])],[(0,[z0,z1858,z1,z2,z4,z6]),(0,[z146,z1,z2,z103,z5,z6]),(0,[z0,z1,z2,z4,z738,z6]),(0,[z0,z1,z2,z442,z47,z6]),(0,[z0,z1,z2,z4,z1859,z6]),(0,[z0,z1,z2,z1860,z5,z6]),(0,[z0,z215,z2,z4,z225,z6])],[(0,[z0,z1,z2,z4,z1861,z6]),(0,[z11,z0,z96,z69,z4,z6]),(0,[z0,z1,z2,z1810,z14,z6])],[(0,[z11,z0,z1,z2,z45,z6]),(0,[z0,z1862,z1,z2,z4,z6]),(0,[z0,z1,z2,z1863,z4,z5]),(0,[z0,z2,z4,z204,z6,z282])],[(0,[z0,z1,z2,z4,z1864,z6]),(0,[z1865,z0,z1,z2,z4,z6]),(0,[z0,z135,z2,z4,z6,z27]),(0,[z0,z138,z2,z76,z5,z6]),(0,[z8,z0,z1,z134,z2,z6])],[(0,[z1866,z0,z1,z2,z4,z5]),(0,[z0,z1,z1867,z2,z4,z6]),(0,[z0,z1,z251,z2,z14,z6]),(0,[z0,z210,z2,z4,z16,z6])],[(0,[z0,z1,z2,z4,z6,z1868]),(0,[z0,z1,z884,z2,z6,z27])],[(0,[z0,z1,z2,z4,z1869,z6])],[(0,[z0,z1,z1870,z2,z4,z6]),(0,[z127,z1,z2,z73,z16,z6]),(0,[z0,z1,z1871,z2,z4,z6]),(0,[z34,z0,z12,z59,z2,z6]),(0,[z0,z1,z2,z4,z1483,z6]),(0,[z274,z0,z1,z362,z2,z6])],[],[(0,[z514,z0,z1,z2,z4,z203]),(0,[z1872,z0,z1,z2,z5,z6]),(0,[z186,z0,z580,z2,z5,z168])],[(0,[z8,z0,z1,z2,z5,z565]),(0,[z0,z1,z17,z2,z442,z6]),(0,[z0,z1,z2,z1873,z5,z6])],[(0,[z10,z256,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1874]),(0,[z89,z1,z2,z4,z86,z114]),(0,[z8,z0,z1,z2,z244,z6])],[(0,[z0,z1,z2,z442,z16,z6]),(0,[z0,z1,z2,z4,z636,z27])],[(0,[z0,z1,z2,z1875,z5,z6])],[(0,[z0,z1,z2,z1876,z5,z6]),(0,[z0,z1,z2,z4,z489,z6]),(0,[z1877,z0,z1,z2,z4,z6]),(0,[z0,z628,z2,z4,z16,z6]),(0,[z0,z332,z215,z2,z4,z6]),(0,[z77,z0,z15,z19,z1,z6]),(0,[z64,z1,z564,z2,z4,z6])],[(0,[z396,z0,z1,z2,z4,z6]),(0,[z11,z1,z573,z2,z4,z6]),(0,[z1878,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z225,z16,z6]),(0,[z0,z280,z2,z4,z1585,z6])],[(0,[z89,z0,z215,z2,z4,z6])],[(0,[z0,z1,z2,z1879,z4,z6]),(0,[z61,z0,z215,z2,z4,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 458) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 458).take 457) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 915).take 450) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1365).take 455) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb4 : chunkB SB 1 ((bkA.flatten.flatten.drop 1820).take 61) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1881)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [458, 457, 450, 455, 61] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_cons pb4 (windowsG_nil pbend)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 145).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 145).take 134).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 279).take 133).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 412).take 132).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 544).take 137).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 681).take 151).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 832).take 139).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc7 : chunkOK 5 ((bkB.flatten.drop 971).take 53).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 1024)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [145, 134, 133, 132, 137, 151, 139, 53] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_cons pc7 (windowsF_nil pcend))))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 32) (nb2 := 1024) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_81649

theorem PEqualNP.Outside.L_meta_81649 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132480 * 2 ^ 32 + 3936938112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132480 * 2 ^ 32 + 3936938112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_81649.solve