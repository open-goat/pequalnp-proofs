import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87745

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
  Nat.testBit (3941132936 * 2 ^ 32 + 3939024896) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x2087435b635e1f08#64 ++ 0x01043a1adb1af0f8#64 ++ 0xe78fc7ffe7fe3f1d#64 ++ 0xef3c7e3fff3ff1f8#64 : BitVec 256),
   (0x8a3098c5a8c2eb64#64 ++ 0x045184c62d46175b#64 ++ 0xfa70f8c7f8c7fffe#64 ++ 0xffd387c63fc63fff#64 : BitVec 256),
   (0x745b2f07170745a2#64 ++ 0x2ba2d97838b83a2d#64 ++ 0xfc7f3f071f07c7f7#64 ++ 0x5fe3f9f838f83e3f#64 : BitVec 256),
   (0x5f0035e81de806c1#64 ++ 0x02f801af40ef4036#64 ++ 0x7f803ff81ff807e7#64 ++ 0x9bfc01ffc0ffc03f#64 : BitVec 256),
   (0x9fedc0001eb5b000#64 ++ 0x9cff6e0000f5ad80#64 ++ 0xbfffc0001ffff807#64 ++ 0xedfffe0000ffffc0#64 : BitVec 256),
   (0x1ffefeb6c0000000#64 ++ 0x70fff7f5b6000000#64 ++ 0xdfffffffe0000018#64 ++ 0x0effffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x2087435b635e1f08 0x01043a1adb1af0f8 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z1 : W := mkw 0x5f0035e81de806c1 0x02f801af40ef4036 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z2 : W := mkw 0x60010149375f5faa 0x0b00080a49bafafd 0x200000001fffffe7 0xf100000000ffffff

def z3 : W := mkw 0x745b2f07170745a2 0x2ba2d97838b83a2d 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z4 : W := mkw 0x74df6f5f775f5faa 0x2ba6fb7afbbafafd 0xffffffffffffffff 0xffffffffffffffff

def z5 : W := mkw 0x8a3098c5a8c2eb64 0x045184c62d46175b 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z6 : W := mkw 0x9fedc0001eb5b000 0x9cff6e0000f5ad80 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z7 : W := mkw 0x0086421240000000 0x0004321092000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z8 : W := mkw 0x1f0000001ca00000 0x00f8000000e50000 0x3f8000001ff80007 0x89fc000000ffc000

def z9 : W := mkw 0x1ffefeb6c0000000 0x70fff7f5b6000000 0xdfffffffe0000018 0x0effffffff000000

def z10 : W := mkw 0x745b2f4f375f5faa 0x2ba2d97a79bafafd 0xfc7f3f071ffffff7 0xffe3f9f838ffffff

def z11 : W := mkw 0x0000014801480600 0x0000000a400a4030 0x678007f807f80705 0x8b3c003fc03fc038

def z12 : W := mkw 0x0084405860581a08 0x00042202c302c0d0 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z13 : W := mkw 0x2003030303060500 0x0100181818183028 0xe40f070707060715 0x4f20783838383038

def z14 : W := mkw 0x1fecc00000000000 0x10ff660000000000 0x9fffc00000000000 0x0cfffe0000000000

def z15 : W := mkw 0x1500242000000000 0x00a8012100000000 0x0580073800000000 0x002c0039c0000000

def z16 : W := mkw 0x9fecc0000880a000 0x14ff660000440500 0xbfffc00018c7f806 0xedfffe0000c63fc0

def z17 : W := mkw 0x7ffffffffffe1fc9 0x73fffffffffff0fe 0xfffffffffffe3fff 0xfffffffffffff1ff

def z18 : W := mkw 0x4000010815280481 0x0200000840a94024 0x0000000007380001 0x000000000039c000

def z19 : W := mkw 0xdf0135e81ffdb6c1 0x8ef809af40ffedb6 0x7f803ff81fffffe7 0xfbfc01ffc0ffffff

def z20 : W := mkw 0x0000004020400a00 0x0000000201020050 0x0200c0c0e0c03808 0xa0100606070601c0

def z21 : W := mkw 0x0085400002141000 0x00042a000010a080 0x058f000007380001 0x002c78000039c000

def z22 : W := mkw 0x0b0010e808e80241 0x0058008740474012 0x038000f800f80000 0x801c0007c007c000

def z23 : W := mkw 0x205b0a0702074122 0x2902d85038103a09 0x807f00070007c010 0x4403f80038003e00

def z24 : W := mkw 0x15ce663240000000 0x70ae733192000000 0x058f073800000000 0x002c7839c0000000

def z25 : W := mkw 0x400000001ca000c1 0x0200000000e50006 0x00000000180000e2 0x1000000000c00007

def z26 : W := mkw 0x8a3098848880e064 0x045184c424440703 0x187038001801c0e2 0x10c381c000c00e07

def z27 : W := mkw 0xaab7dbdfebdeff6c 0x0555bedeff5ef7fb 0xffffffffffffffff 0xffffffffffffffff

def z28 : W := mkw 0x4a0035e809c806c1 0x025001af404e4036 0x7a003ff818c007e6 0x9bd001ffc0c6003f

def z29 : W := mkw 0x2087435b635e1f08 0x01043a1adb1af0f8 0xa00fc007e7fe3f1d 0xe5007e003f3ff1f8

def z30 : W := mkw 0x8bedc0000ab5b000 0x9c5f6e000055ad80 0x83ffc00000fff800 0xe41ffe000007ffc0

def z31 : W := mkw 0x8b2090e8a8e8aa45 0x0459048745474552 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z32 : W := mkw 0xbfefc35b7fffbf08 0x9dff7e1adbfffdf8 0xffffc7ffffffff1f 0xeffffe3ffffffff8

def z33 : W := mkw 0x15cd400016351000 0x98ae6a0000b1a880 0x058f000007380001 0x002c78000039c000

def z34 : W := mkw 0x745b2f4f1fef47e3 0x2ba2d97a78ff7a3f 0xfc7f3f071fffc7f7 0xdfe3f9f838fffe3f

def z35 : W := mkw 0x1f7abea680000000 0x70fbd5f534000000 0xdc7f3f0700000010 0x0ee3f9f838000000

def z36 : W := mkw 0x0bb6feb6c0000000 0x705db7f5b6000000 0x4380ffffe0000018 0x021c07ffff000000

def z37 : W := mkw 0x2087430303161500 0x01043a181818b0a8 0xe78fc70707fe3f15 0xef3c7e38383ff1f8

def z38 : W := mkw 0x8000004128c2eb64 0x040000020946175b 0x2000000018c7ffe6 0xf100000000c63fff

def z39 : W := mkw 0x34df6f5f635e1f08 0x21a6fb7afb1af0f8 0xffffffffe7fe3f1d 0xefffffffff3ff1f8

def z40 : W := mkw 0x800000000880a000 0x0400000000440500 0x2000000018c7f806 0xe100000000c63fc0

def z41 : W := mkw 0x14de6e1640000000 0x20a6f370b2000000 0xdfffffffe0000018 0x0effffffff000000

def z42 : W := mkw 0xdf30bdedbdeaefe5 0x06f985ef6def577f 0xfff0ffffffffffff 0xffff87ffffffffff

def z43 : W := mkw 0xdfedf5e81ffdb6c1 0x9eff6faf40ffedb6 0xfffffff81fffffe7 0xffffffffc0ffffff

def z44 : W := mkw 0x00123eb6c0000000 0x600091f5b6000000 0x40003fffe0000018 0x020001ffff000000

def z45 : W := mkw 0x60122f5f614a4faa 0x2300917afb0a527d 0x40003fffe00007f8 0x120001ffff00003f

def z46 : W := mkw 0x0049000002050000 0x0802480000102800 0x807f00000007c000 0x4403f80000003e00

def z47 : W := mkw 0x0085400002141000 0x00042a000010a080 0xa78fc00007fe3805 0xed3c7e00003ff1c0

def z48 : W := mkw 0x3f8777fb635e1f08 0x01fc3bbfdb1af0f8 0xff8fffffe7fe3f1d 0xeffc7fffff3ff1f8

def z49 : W := mkw 0x20ffcb5fe35e1f08 0x7107fe5aff1af0f8 0xe7ffc7ffe7fe3f1d 0xef3ffe3fff3ff1f8

def z50 : W := mkw 0x0a20800000000000 0x0051040000000000 0x9a70c00000000000 0x0cd3860000000000

def z51 : W := mkw 0x745b3fb7d70745a2 0x6ba2d9fdbeb83a2d 0xfc7f3fffff07c7ff 0x5fe3f9fffff83e3f

def z52 : W := mkw 0x2087421362161908 0x01043a109b10b0c8 0x800fc007e0063818 0x64007e003f0031c0

def z53 : W := mkw 0x5f0034a01ca000c1 0x02f801a500e50006 0x18003800180000e2 0x10c001c000c00007

def z54 : W := mkw 0x80308805a002e924 0x040184402d001749 0x8070c007e007f818 0x640386003f003fc0

def z55 : W := mkw 0x205b0b0703074522 0x2902d85838183a29 0xe47f07070707c715 0x4f23f83838383e38

def z56 : W := mkw 0x0b2090a080000000 0x5059048504000000 0x0000000000000000 0x0000000000000000

def z57 : W := mkw 0x145a2e0600000000 0x20a2d17030000000 0xdc7f3f0700000010 0x0ee3f9f838000000

def z58 : W := mkw 0x20010149235e1f08 0x0100080a491af0f8 0x2000000007fe3f05 0xe1000000003ff1f8

def z59 : W := mkw 0xbfffdbdfffffff6c 0x9dfffedefffffffb 0xffffffffffffffff 0xffffffffffffffff

def z60 : W := mkw 0x8a3098848880e064 0x045184c424440703 0xda70f8c7f801c0fa 0x1ed387c63fc00e07

def z61 : W := mkw 0x1f0034a000000000 0x00f801a500000000 0x5f803ff800000000 0x0afc01ffc0000000

def z62 : W := mkw 0x5ffefffedde806c1 0x72fff7fff6ef4036 0xfffffffffff807ff 0x9fffffffffffc03f

def z63 : W := mkw 0x744b270217050482 0x2ba2593810b82824 0x040f070007000001 0x0020783800380000

def z64 : W := mkw 0x20854159635e1f08 0x01042a0acb1af0f8 0x2380c0f8e7fe3f0d 0xe11c0607c73ff1f8

def z65 : W := mkw 0x9f78bca48880e064 0x74fbc5e524440703 0x187038001801c0e2 0x10c381c000c00e07

def z66 : W := mkw 0x7f8777fb7ffe1fc9 0x03fc3bbfdbfff0fe 0xff8ffffffffe3fff 0xfffc7ffffffff1ff

def z67 : W := mkw 0x5500252815280481 0x02a8012940a94024 0x7d803f381f3807e7 0x1bec01f9c0f9c03f

def z68 : W := mkw 0x2087431a431c1408 0x01043a18d218e0a0 0xa78fc73807fe3805 0xed3c7e39c03ff1c0

def z69 : W := mkw 0x0000000000000000 0x0000000000000000 0xc200c0c7e0000018 0x0e1006063f000000

def z70 : W := mkw 0xfe7bbfc7bfc7efe6 0x2ff3ddfe3dfe3f7f 0xfe7fffc7ffc7ffff 0xfff3fffe3ffe3fff

def z71 : W := mkw 0x5f78bdec9de806c1 0x72fbc5ef64ef4036 0x7ff03ff81ff807e7 0x9bff81ffc0ffc03f

def z72 : W := mkw 0x0078880480000000 0x7003c44024000000 0x0070000000000000 0x0003800000000000

def z73 : W := mkw 0x7587673a573c1489 0x03ac3b39d2b9e0a4 0x058f073807380001 0x002c7839c039c000

def z74 : W := mkw 0x60122f07010245a2 0x230091783808122d 0x40003f07000007f0 0x120001f83800003f

def z75 : W := mkw 0x0086421240000000 0x0004321092000000 0x058f073800000000 0x002c7839c0000000

def z76 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z77 : W := mkw 0x0030880480000000 0x0001844024000000 0x8070c007e0000018 0x040386003f000000

def z78 : W := mkw 0x7fffffb7d70745a2 0x7bfffffdbeb83a2d 0xffffffffff07c7ff 0x5ffffffffff83e3f

def z79 : W := mkw 0x0a30988580024120 0x005184c42c001209 0xfa70f8c7f807c7fe 0x5fd387c63fc03e3f

def z80 : W := mkw 0x74df6f1777175daa 0x2ba6fb78bbb8baed 0xfc7fff07ff07ffff 0x7fe3fff83ff83fff

def z81 : W := mkw 0x8afdd8c5aad7fb64 0x9c57eec62d56bfdb 0xfa7ff8c7f8c7fffe 0xffd3ffc63fc63fff

def z82 : W := mkw 0x1449000016050000 0x08a2480000b02800 0xbc7f00001f07c007 0x4de3f80000f83e00

def z83 : W := mkw 0x9ffefef7e8c2eb64 0x74fff7f7bf46175b 0xfffffffff8c7fffe 0xffffffffffc63fff

def z84 : W := mkw 0xff7baf071fa7e5a2 0xbffbdd7838fd3f2d 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z85 : W := mkw 0x400035e8014806c1 0x020001af400a4036 0x40003ff8000007e0 0x120001ffc000003f

def z86 : W := mkw 0x80edc0000215b000 0x9c076e000010ad80 0x807fc0000007f800 0x6403fe0000003fc0

def z87 : W := mkw 0x745b3fc7b7474fe6 0x2ba2d9fe3dba3a7f 0xfc7f3fc7ff07c7ff 0x5fe3f9fe3ff83e3f

def z88 : W := mkw 0x005a0a0600000000 0x2002d05030000000 0x807f000700000010 0x0403f80038000000

def z89 : W := mkw 0x0a30988480000000 0x005184c424000000 0xda70f8c7e0000018 0x0ed387c63f000000

def z90 : W := mkw 0x54582d04150144a2 0x2aa2c16820a80a25 0x7c703f001f01c7e7 0x1be381f800f80e3f

def z91 : W := mkw 0x755b2f2f172f45a3 0x2baad97978b97a2d 0xfdff3f3f1f3fc7f7 0x5feff9f9f8f9fe3f

def z92 : W := mkw 0xdf20b5e8bde8aec5 0x06f905af45ef4576 0x7f80fff8fff83fef 0xbbfc07ffc7ffc1ff

def z93 : W := mkw 0x5f0035e81de806c1 0x02f801af40ef4036 0x58003ff8180007e2 0x12c001ffc0c0003f

def z94 : W := mkw 0x5500252815280481 0x02a8012940a94024 0x0580073807380001 0x002c0039c039c000

def z95 : W := mkw 0x0bb4d8b4c0000000 0x505da6c5a6000000 0xdbf0f8ffe0000018 0x0edf87c7ff000000

def z96 : W := mkw 0x0087421242141000 0x00043a109210a080 0xe78fc7ffe7fe381d 0xef3c7e3fff3ff1c0

def z97 : W := mkw 0x9ffffeb6deb5b000 0xfcfffff5b6f5ad80 0xfffffffffffff81f 0xefffffffffffffc0

def z98 : W := mkw 0x60976f5f635e5faa 0x2304bb7afb1af2fd 0xe78fffffe7fe3ffd 0xff3c7fffff3ff1ff

def z99 : W := mkw 0x9ffefeb6c880a000 0x74fff7f5b6440500 0xfffffffff8c7f81e 0xefffffffffc63fc0

def z100 : W := mkw 0x0ba4d0b0c0000000 0x505d268586000000 0x0380c0f8e0000008 0x001c0607c7000000

def z101 : W := mkw 0x20854149235e1f08 0x01042a0a491af0f8 0xa78fc00007fe3f05 0xed3c7e00003ff1f8

def z102 : W := mkw 0xaa329bdfe9caef6c 0x055194deff4e577b 0xfa70fffff8c7fffe 0xffd387ffffc63fff

def z103 : W := mkw 0x000010e800480241 0x0000008740024012 0x000000f800000000 0x00000007c0000000

def z104 : W := mkw 0x74122f07150245a2 0x23a0917838a8122d 0x7c003f071f0007f7 0x1be001f838f8003f

def z105 : W := mkw 0x60123fc7a1424fe6 0x230091fe3d0a127f 0x40003fc7e00007f8 0x120001fe3f00003f

def z106 : W := mkw 0x0010080500024120 0x0000804028001209 0xf87038071807c7f6 0x5fc381c038c03e3f

def z107 : W := mkw 0x80308845a042eb24 0x040184422d021759 0xe270c0c7e0c7ff1c 0xef1386063f063ff8

def z108 : W := mkw 0x2002035b614a0f08 0x0100101adb0a5078 0x400007ffe0000718 0x0200003fff000038

def z109 : W := mkw 0x5f8677fa5de806c1 0x02fc33bfd2ef4036 0xff8ffffffff807ff 0x9ffc7fffffffc03f

def z110 : W := mkw 0x54102d05150245a0 0x02a0816828a8122d 0xfc703f071f07c7f7 0x5fe381f838f83e3f

def z111 : W := mkw 0x9fedd0b0deb5b000 0xdcff6e8586f5ad80 0xbfffc0f8fffff80f 0xedfffe07c7ffffc0

def z112 : W := mkw 0x9f30bce5a8c2eb64 0x04f985e72d46175b 0xfff0fffff8c7fffe 0xffff87ffffc63fff

def z113 : W := mkw 0x60010101170745a2 0x0b00080808b83a2d 0x200000001f07c7e7 0x5100000000f83e3f

def z114 : W := mkw 0x745b2e07160741a2 0x2ba2d97038b03a0d 0x987f38071807c0f2 0x54c3f9c038c03e07

def z115 : W := mkw 0xffefe7021fb5b482 0xbfff7f3810fdada4 0xbfffc7001ffff807 0xedfffe3800ffffc0

def z116 : W := mkw 0x8ba4d0c0a8f0ba44 0x945d2686054785d2 0x0380c0c0e0f83808 0xa01c06060707c1c0

def z117 : W := mkw 0x600101493ffe1fc9 0x0300080a49fff0fe 0x200000001ffe3fe7 0xf100000000fff1ff

def z118 : W := mkw 0xdf78ac041ca1e0a2 0xbefbc56020e50f05 0x187038001801c0e2 0x10c381c000c00e07

def z119 : W := mkw 0x74df6f1f571f55aa 0x2ba6fb78fab8faad 0xfdff3f3f1f3fc7f7 0x5feff9f9f8f9fe3f

def z120 : W := mkw 0x1f4900001ea50000 0x08fa480000f52800 0xbfff00001fffc007 0xcdfff80000fffe00

def z121 : W := mkw 0x9f7898849ca1e064 0x9cfbc4c424e50f03 0x187038001801c0e2 0x10c381c000c00e07

def z122 : W := mkw 0x9f6880001ca1a000 0x9cfb440000e50d00 0x187000001801c002 0x00c3800000c00e00

def z123 : W := mkw 0x9fefc2125eb5b000 0x9cff7e1092f5ad80 0xffffc7fffffff81f 0xeffffe3fffffffc0

def z124 : W := mkw 0x8a3098848880e064 0x045184c424440703 0xba70f80018c7f8e6 0xfdd387c000c63fc7

def z125 : W := mkw 0x5449250017050480 0x0aa2492800b82824 0xfc7f3f001f07c7e7 0x5fe3f9f800f83e3f

def z126 : W := mkw 0x1ffcd88480000000 0x10ffe6c424000000 0xdffff8c7e0000018 0x0effffc63f000000

def z127 : W := mkw 0x20121bdfe14a4f6c 0x010090deff0a527b 0x40003fffe00007f8 0x120001ffff00003f

def z128 : W := mkw 0xaaa7d3dbebdebf4c 0x05553e9edf5ef5fa 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z129 : W := mkw 0xa0efc2136217b908 0x9d077e109b10bdc8 0x807fc007e007f818 0x6403fe003f003fc0

def z130 : W := mkw 0x5ffeffb6d5000480 0x72fff7fdb6a80024 0xffffffffff0007ff 0x1ffffffffff8003f

def z131 : W := mkw 0x7487675b775e1f88 0x03a43b3adbbaf0fc 0xff8ffffffffe3fff 0xfffc7ffffffff1ff

def z132 : W := mkw 0xdfede5001fb5b480 0x9eff6f2800fdada4 0xffffff001fffffe7 0xfffffff800ffffff

def z133 : W := mkw 0x802080000000a000 0x0401040000000500 0x8070c0000007f800 0x6403860000003fc0

def z134 : W := mkw 0x2087435b635e1f08 0x01043a1adb1af0f8 0xc00fc7ffe0063f18 0x66007e3fff0031f8

def z135 : W := mkw 0x605b2f07030745a2 0x2b02d97838183a2d 0xc07f3f070007c7f0 0x5603f9f838003e3f

def z136 : W := mkw 0x9fedd0c0bef5ba44 0x9cff6e8605f7add2 0xbfffc0c0fffff80f 0xedfffe0607ffffc0

def z137 : W := mkw 0x2086435b615a1f08 0x0104321adb0ad0f8 0x4380c7ffe0f83f18 0xa21c063fff07c1f8

def z138 : W := mkw 0x1fecd0b0c0000000 0x50ff668586000000 0x9fffc0f8e0000008 0x0cfffe07c7000000

def z139 : W := mkw 0x800100001eb5b000 0x8c00080000f5ad80 0x200000001ffff807 0xe100000000ffffc0

def z140 : W := mkw 0x9fedc0001eb5b000 0x9cff6e0000f5ad80 0x1dff00001f39c003 0x00eff80000f9ce00

def z141 : W := mkw 0x0085404122561b00 0x00042a020912b0d8 0xe78fc0c7e7fe3f1d 0xef3c7e063f3ff1f8

def z142 : W := mkw 0xde30bdc5bdc2efe4 0x06f185ee2dee177f 0xfe70ffc7ffc7ffff 0xfff387fe3ffe3fff

def z143 : W := mkw 0x1459080516074120 0x08a2c84028b03a09 0xfc7f38071f07c7f7 0x5fe3f9c038f83e3f

def z144 : W := mkw 0x5448240014010082 0x2aa2412000a00804 0x0000000000000000 0x0000000000000000

def z145 : W := mkw 0x4000250001000480 0x0200012800080024 0x40003f00000007e0 0x120001f80000003f

def z146 : W := mkw 0x745b2f07170745a2 0x2ba2d97838b83a2d 0x847f07070707c011 0x4423f83838383e00

def z147 : W := mkw 0x0a1018c5a8c24b64 0x005080c62d46125b 0x7a0038c7f8c007fe 0x9bd001c63fc6003f

def z148 : W := mkw 0x00844059605a1b08 0x00042202cb02d0d8 0xe380c0ffe0fe3f1c 0xef1c0607ff07f1f8

def z149 : W := mkw 0x1449000016050000 0x08a2480000b02800 0x040f000007000001 0x0020780000380000

def z150 : W := mkw 0xbfefc31a5fbdb408 0x9dff7e18d2fdeda0 0xbfffc7381ffff807 0xedfffe39c0ffffc0

def z151 : W := mkw 0x5400250015000480 0x02a0012800a80024 0x7c003f001f0007e7 0x1be001f800f8003f

def z152 : W := mkw 0x7f5b3fef1fef47e3 0x2bfad9ff78ff7a3f 0xffff3fff1fffc7f7 0xdffff9fff8fffe3f

def z153 : W := mkw 0x5e0035c01dc006c0 0x02f001ae00ee0036 0x7e003fc01fc007e7 0x9bf001fe00fe003f

def z154 : W := mkw 0x8bb4d8c5a8f2fb64 0x945da6c62d4797db 0xfbf0f8c7f8fffffe 0xffdf87c63fc7ffff

def z155 : W := mkw 0x400001481de806c1 0x0200000a40ef4036 0x200000001ff807e7 0x9100000000ffc03f

def z156 : W := mkw 0x7ffeffb7c10245a2 0x73fff7fdbe08122d 0xdfffffffe00007f8 0x1effffffff00003f

def z157 : W := mkw 0x540035e8154806c1 0x02a001af40aa4036 0x7c003ff81f0007e7 0x1be001ffc0f8003f

def z158 : W := mkw 0x9ffdd8c5bef7fb64 0x9cffeec62df7bfdb 0xfffff8c7ffffffff 0xffffffc63fffffff

def z159 : W := mkw 0x80edc0001eb5b000 0x9c076e0000f5ad80 0xa07fc0001ffff807 0xe503fe0000ffffc0

def z160 : W := mkw 0x0000004008c00240 0x0000000200460012 0x2000000018c007e6 0x9100000000c6003f

def z161 : W := mkw 0x2003035b635e1f08 0x0100181adb1af0f8 0x600007ffe7fe3f1d 0xe300003fff3ff1f8

def z162 : W := mkw 0x94edc0001615b000 0x9ca76e0000b0ad80 0xbc7fc0001f07f807 0x6de3fe0000f83fc0

def z163 : W := mkw 0x8a2080000880a000 0x0451040000440500 0xba70c00018c7f806 0xedd3860000c63fc0

def z164 : W := mkw 0xa087435b7fffbf08 0x8d043a1adbfffdf8 0xe78fc7ffffffff1f 0xef3c7e3ffffffff8

def z165 : W := mkw 0x1f8676b240000000 0x00fc33b592000000 0xdf8fffffe0000018 0x0efc7fffff000000

def z166 : W := mkw 0x0a0010c128c20b40 0x005000860946105a 0xfa00f8c7f8c63ffe 0xffd007c63fc631ff

def z167 : W := mkw 0xaa339bc7abc6ef64 0x05519cde3d5e377b 0xfe7fffc7ffc7ffff 0xfff3fffe3ffe3fff

def z168 : W := mkw 0x5f0035a01da004c1 0x02f801ad00ed0026 0x7c003f001f0007e7 0x1be001f800f8003f

def z169 : W := mkw 0x1f0010e81ce80241 0x00f8008740e74012 0x3f8000f81ff80007 0x89fc0007c0ffc000

def z170 : W := mkw 0x5ffefeb6dca000c1 0x72fff7f5b6e50006 0xdffffffff80000fa 0x1effffffffc00007

def z171 : W := mkw 0x75cf670217351482 0xbbae7b3810b9a8a4 0x058f070007380001 0x002c78380039c000

def z172 : W := mkw 0x8a3098c488c0e264 0x045184c624460713 0x7a7038c018c1c7e6 0x9bd381c600c60e3f

def z173 : W := mkw 0x2a8753db6bde1f48 0x01543a9edb5ef0fa 0xff8ffffffffe3fff 0xfffc7ffffffff1ff

def z174 : W := mkw 0x1f78bca480000000 0x70fbc5e524000000 0x1870380000000000 0x00c381c000000000

def z175 : W := mkw 0x5f78bca4940140a2 0x7afbc5e524a00a05 0x187038001801c0e2 0x10c381c000c00e07

def z176 : W := mkw 0x9ffdd8849eb5b000 0x9cffeec424f5ad80 0xfffff8c7fffff81f 0xefffffc63fffffc0

def z177 : W := mkw 0x35cf677b635e1f08 0x71ae7b3bdb1af0f8 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z178 : W := mkw 0x3fffffffe35e1f08 0x71ffffffff1af0f8 0xffffffffe7fe3f1d 0xefffffffff3ff1f8

def z179 : W := mkw 0x8a20804128c2eb64 0x045104020946175b 0xba70c00018c7ffe6 0xfdd3860000c63fff

def z180 : W := mkw 0x9fedc0587efdba08 0x9cff6e02c3f7edd0 0xbfffc0f8fffff80f 0xedfffe07c7ffffc0

def z181 : W := mkw 0x0086425360420b00 0x000432129b021058 0xe78fc7ffe0c63f1c 0xef3c7e3fff0631f8

def z182 : W := mkw 0x1ffefeb6c0000000 0x70fff7f5b6000000 0x1dff3f3800000000 0x00eff9f9c0000000

def z183 : W := mkw 0x545a2e06140140a2 0x2aa2d17030a00a05 0xdc7f3f071801c0f2 0x1ee3f9f838c00e07

def z184 : W := mkw 0x2ab7dbdfe35e1f08 0x0155bedeff1af0f8 0xffffffffe7fe3f1d 0xefffffffff3ff1f8

def z185 : W := mkw 0x74cf671a571d148a 0x2ba67b38d2b8e8a4 0x058f073807380001 0x002c7839c039c000

def z186 : W := mkw 0x14cd400016151000 0x08a66a0000b0a880 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z187 : W := mkw 0x744b270217050482 0x2ba2593810b82824 0x7c0f3f001f0007e7 0x1be079f800f8003f

def z188 : W := mkw 0x0a3098c5a0420b00 0x005184c62d021058 0xfa70f8c7e0c63f1c 0xefd387c63f0631f8

def z189 : W := mkw 0x8000004128c2eb64 0x040000020946175b 0xe200c0c7f8c7fffe 0xff1006063fc63fff

def z190 : W := mkw 0x000000001ca00000 0x0000000000e50000 0x200000001ff80007 0x8100000000ffc000

def z191 : W := mkw 0x00122e0600000000 0x2000917030000000 0x40003f0700000010 0x020001f838000000

def z192 : W := mkw 0x2003034b235e1f08 0x0100181a591af0f8 0xe40f070707fe3f15 0xef207838383ff1f8

def z193 : W := mkw 0x3fffffb7c3060500 0x71fffffdbe183028 0xffffffffe706071d 0x4fffffffff383038

def z194 : W := mkw 0x5f8475f87df81ec9 0x02fc23afc3efc0f6 0x7f80fff8fff83fef 0xbbfc07ffc7ffc1ff

def z195 : W := mkw 0x2087425b625e1b08 0x01043a12db12f0d8 0x838fc0ffe0fe3818 0xe41c7e07ff07f1c0

def z196 : W := mkw 0x7fffef07170745a2 0x3bffff7838b83a2d 0xffffff071f07c7f7 0x5ffffff838f83e3f

def z197 : W := mkw 0x0085400002141000 0x00042a000010a080 0x800fc00000063800 0x64007e00000031c0

def z198 : W := mkw 0xfe7bbf879f87e5e6 0x2ff3ddfc3cfc3f2f 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z199 : W := mkw 0x8ba4c00008b0b000 0x945d260000458580 0x0380c00000f83800 0xa01c06000007c1c0

def z200 : W := mkw 0x0002263240000000 0x6000113192000000 0x0000073800000000 0x00000039c0000000

def z201 : W := mkw 0xa087435b6bdeff6c 0x05043a1adb5ef7fb 0xe78fc7ffffffffff 0xff3c7e3fffffffff

def z202 : W := mkw 0x80308805a002e924 0x040184402d001749 0xf870f807f807fffe 0x7fc387c03fc03fff

def z203 : W := mkw 0x8a2090c0a8c0aa44 0x0451048605460552 0x0200c0c0e0c03808 0xa0100606070601c0

def z204 : W := mkw 0x9ffefeb6c8b0b000 0xf4fff7f5b6458580 0xdfffffffe0f83818 0xaeffffffff07c1c0

def z205 : W := mkw 0x4000010015000480 0x0200000800a80024 0x200000001f0007e7 0x1100000000f8003f

def z206 : W := mkw 0x0084401060101808 0x00042200830080c0 0x0000c000e0003808 0x20000600070001c0

def z207 : W := mkw 0x8aa5c0000a94b000 0x04552e000054a580 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z208 : W := mkw 0x205b0a0702074122 0x2902d85038103a09 0xf87f38071807c7f6 0x5fc3f9c038c03e3f

def z209 : W := mkw 0x4b0035e809e806c1 0x025801af404f4036 0x43803ff800f807e0 0x921c01ffc007c03f

def z210 : W := mkw 0x7ffffffff75f5faa 0x7bffffffffbafafd 0xffffffffffffffff 0xffffffffffffffff

def z211 : W := mkw 0x8a2090c1a8c2ab44 0x045104860d46155a 0xe200c0c7e0c63f1c 0xef1006063f0631f8

def z212 : W := mkw 0x0084401040000000 0x0004220082000000 0x0380c0f8e0000008 0x001c0607c7000000

def z213 : W := mkw 0x75cf673257050482 0x7bae7b3992b82824 0x058f073807000001 0x002c7839c0380000

def z214 : W := mkw 0x8a32bef7e8c2eb64 0x645195f7bf46175b 0xfa70fffff8c7fffe 0xffd387ffffc63fff

def z215 : W := mkw 0x00feca16c0000000 0x7007f650b6000000 0xc7ffc7ffe0000018 0x0e3ffe3fff000000

def z216 : W := mkw 0x8a20804128c2ab00 0x0451040209461558 0xfa70c0c7f8c7ff1e 0xefd386063fc63ff8

def z217 : W := mkw 0xffffef071fb7f5a2 0xbfffff7838fdbfad 0xffffff071ffffff7 0xfffffff838ffffff

def z218 : W := mkw 0x9fedf4a01eb5b000 0x9cff6fa500f5ad80 0xfffffff81ffff807 0xefffffffc0ffffc0

def z219 : W := mkw 0x9fecc0001ca1a000 0x9cff660000e50d00 0x9fffc0001801c002 0x0cfffe0000c00e00

def z220 : W := mkw 0x2003034323460f00 0x0100181a191a3078 0xe60fc7c7e7c63f1d 0xef307e3e3f3e31f8

def z221 : W := mkw 0x1ffefeb7c0024120 0x70fff7f5be001209 0xfffffffff807c7fe 0x5fffffffffc03e3f

def z222 : W := mkw 0x7fffffffdfef47e3 0x7bfffffffeff7a3f 0xffffffffffffc7ff 0xdffffffffffffe3f

def z223 : W := mkw 0x1ffefef7e0420b00 0x70fff7f7bf021058 0xffffffffe0c63f1c 0xefffffffff0631f8

def z224 : W := mkw 0x745b2f06170544a2 0x2ba2d97830b82a25 0x1c7f3f001f01c0e3 0x10e3f9f800f80e07

def z225 : W := mkw 0x7e5b3fc71fc747e2 0x2bf2d9fe38fe3a3f 0xfe7f3fc71fc7c7f7 0xdff3f9fe38fe3e3f

def z226 : W := mkw 0xa00101493fffbf08 0x8d00080a49fffdf8 0x200000001fffff07 0xe100000000fffff8

def z227 : W := mkw 0x5f583ca41ca140e3 0x2afac1e520e50a07 0x187038001801c0e2 0x10c381c000c00e07

def z228 : W := mkw 0xde78bc849c81e0e6 0x2ef3c5e424e40f07 0x187038001801c0e2 0x10c381c000c00e07

def z229 : W := mkw 0x144a260200000000 0x20a2513010000000 0x040f070000000000 0x0020783800000000

def z230 : W := mkw 0x9fffee061eb5b000 0xbcffff7030f5ad80 0xffffff071ffff817 0xeffffff838ffffc0

def z231 : W := mkw 0xdf68b5e81de9a6c1 0x9efb45af40ef4d36 0x7ff03ff81ff9c7e7 0x9bff81ffc0ffce3f

def z232 : W := mkw 0xdf20b5e81de8a6c1 0x06f905af40ef4536 0xfff0fff81fffffe7 0xffff87ffc0ffffff

def z233 : W := mkw 0x1fa4f4b0c0000000 0x50fd27a586000000 0x5f80fff8e0000008 0x0afc07ffc7000000

def z234 : W := mkw 0x345b2f0703060500 0x21a2d97838183028 0xfc7f3f0707060715 0x4fe3f9f838383038

def z235 : W := mkw 0xdf30bce5bce2ebe5 0x06f985e72de7175f 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z236 : W := mkw 0x1f78bca480000000 0x70fbc5e524000000 0xda70f8c7e0000018 0x0ed387c63f000000

def z237 : W := mkw 0x1fce76b240000000 0x70fe73b592000000 0x5f8f3ff800000000 0x0afc79ffc0000000

def z238 : W := mkw 0x20ffca17c2074122 0x7907fe50be103a09 0x807fc007e007c018 0x4403fe003f003e00

def z239 : W := mkw 0x80ffca16c215b000 0xfc07fe50b610ad80 0x807fc007e007f818 0x6403fe003f003fc0

def z240 : W := mkw 0x9fedc1481ffdb600 0x9cff6e0a40ffedb0 0xffffc7f81fffff07 0xeffffe3fc0fffff8

def z241 : W := mkw 0x9e7998c5bec7eb64 0x0cf3ccc62df63f5b 0xfe7ff8c7ffc7ffff 0xfff3ffc63ffe3fff

def z242 : W := mkw 0xaaa7c35b6bdebf08 0x05553e1adb5ef5f8 0xffffc7ffffffff1f 0xeffffe3ffffffff8

def z243 : W := mkw 0x1f8540001eb41000 0x00fc2a0000f5a080 0xbf8fc0001ffe3807 0xedfc7e0000fff1c0

def z244 : W := mkw 0xbfefc2137eb7b908 0x9dff7e109bf5bdc8 0xbfffc007fffff81f 0xedfffe003fffffc0

def z245 : W := mkw 0x54582c04140140a2 0x2aa2c16020a00a05 0x187038001801c0e2 0x10c381c000c00e07

def z246 : W := mkw 0xa00101492bdeff6c 0x0500080a495ef7fb 0x200000001fffffe7 0xf100000000ffffff

def z247 : W := mkw 0x1ffffeb6d6351000 0xf8fffff5b6b1a880 0xdfffffffe7380019 0x0effffffff39c000

def z248 : W := mkw 0x9ffefeb6dca1a000 0xfcfff7f5b6e50d00 0xdffffffff801c01a 0x0effffffffc00e00

def z249 : W := mkw 0x00fefeb6c0000000 0x7007f7f5b6000000 0xc07fffffe0000018 0x0603ffffff000000

def z250 : W := mkw 0x8a2180001eb5b000 0x8c510c0000f5ad80 0xba70c0001ffff807 0xedd3860000ffffc0

def z251 : W := mkw 0x0ab6da96c0000000 0x0055b6d4b6000000 0xdfffffffe0000018 0x0effffffff000000

def z252 : W := mkw 0x9ffdd8849eb5f064 0x9cffeec424f5af83 0xbffff8001ffff8e7 0xfdffffc000ffffc7

def z253 : W := mkw 0x400035e8014806c1 0x020001af400a4036 0x67803ff807f807e5 0x9b3c01ffc03fc03f

def z254 : W := mkw 0xffffffc7bff7ffe6 0xbffffffe3dffbfff 0xffffffc7ffffffff 0xfffffffe3fffffff

def z255 : W := mkw 0x15de7eb6c0000000 0x70aef3f5b6000000 0x458f3fffe0000018 0x022c79ffff000000

def z256 : W := mkw 0x2001010103060500 0x0100080808183028 0x2000000007060705 0x4100000000383038

def z257 : W := mkw 0x2087431a431c1408 0x01043a18d218e0a0 0x058f073807380001 0x002c7839c039c000

def z258 : W := mkw 0x8a3098c5a8c2eb64 0x045184c62d46175b 0x8270c0c7e0c7f818 0xe41386063f063fc0

def z259 : W := mkw 0x1448000000000000 0x00a2400000000000 0x9c7f000000000000 0x0ce3f80000000000

def z260 : W := mkw 0x8ba4d0e808f8b241 0x945d26874047c592 0x0380c0f800f83800 0xa01c0607c007c1c0

def z261 : W := mkw 0x1f0034e808e80241 0x00f801a740474012 0x5f803ff800f80000 0x8afc01ffc007c000

def z262 : W := mkw 0xdfedf4a01eb5b0c1 0x9eff6fa500f5ad86 0xbffff8001ffff8e7 0xfdffffc000ffffc7

def z263 : W := mkw 0x0b00000008a00000 0x0058000000450000 0x0380000000f80000 0x801c00000007c000

def z264 : W := mkw 0x0001000002141000 0x000008000010a080 0x2000000007fe3805 0xe1000000003ff1c0

def z265 : W := mkw 0x4000252801080481 0x0200012940084024 0x0000073800000000 0x00000039c0000000

def z266 : W := mkw 0x9fedc0001eb5b000 0x9cff6e0000f5ad80 0x078fc00007f83801 0xa03c7e00003fc1c0

def z267 : W := mkw 0x74592d05170745a2 0x2ba2c96828b83a2d 0x387038001f07c7e7 0x51c381c000f83e3f

def z268 : W := mkw 0x0afeda96c0000000 0x7057f6d4b6000000 0xda7ff8c7e0000018 0x0ed3ffc63f000000

def z269 : W := mkw 0x5f0035a81da804c1 0x02f801ad40ed4026 0x1d803f381f3800e3 0x10ec01f9c0f9c007

def z270 : W := mkw 0x9ffefeb6c880e064 0x74fff7f5b6440703 0xdffffffff801c0fa 0x1effffffffc00e07

def z271 : W := mkw 0x0b0010e808e80241 0x0058008740474012 0x7b8038f818f807e6 0x9bdc01c7c0c7c03f

def z272 : W := mkw 0x400034a0000000c1 0x020001a500000006 0x00003800000000e0 0x100001c000000007

def z273 : W := mkw 0x9fedd0c01ef5b240 0x9cff6e8600f7ad92 0xfffff8c01fffffe7 0xffffffc600ffffff

def z274 : W := mkw 0x7587677b777e1f89 0x03ac3b3bdbbbf0fc 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z275 : W := mkw 0x0002021240000000 0x0000101092000000 0x400007ffe0000018 0x0200003fff000000

def z276 : W := mkw 0x1f0035e801480600 0x00f801af400a4030 0x7f803ff807f80705 0x8bfc01ffc03fc038

def z277 : W := mkw 0x8ab4d8dde8dafb6c 0x0455a6c6ef46d7db 0xfbf0f8fff8fffffe 0xffdf87c7ffc7ffff

def z278 : W := mkw 0xea32bfc7a9c2efe6 0x275195fe3d4e177f 0xfa70ffc7f8c7fffe 0xffd387fe3fc63fff

def z279 : W := mkw 0x1ffefffec1480600 0x70fff7fff60a4030 0xffffffffe7f8071d 0x8fffffffff3fc038

def z280 : W := mkw 0x00854058625c1a08 0x00042a02c312e0d0 0xa78fc0f8e7fe380d 0xed3c7e07c73ff1c0

def z281 : W := mkw 0x8000000008b0b000 0x8400000000458580 0x0000000000f83800 0xa00000000007c1c0

def z282 : W := mkw 0x2ba7d3fbe35e1f08 0x515d3e9fdf1af0f8 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z283 : W := mkw 0x0001000016351000 0x8800080000b1a880 0x0000000007380001 0x000000000039c000

def z284 : W := mkw 0xffffef5f7fffffaa 0xbfffff7afbfffffd 0xffffffffffffffff 0xffffffffffffffff

def z285 : W := mkw 0x9ffefeb7e002e924 0x74fff7f5bf001749 0xdfffffffe007f818 0x6effffffff003fc0

def z286 : W := mkw 0x7fffffb6d7050482 0x7bfffffdb6b82824 0xdfffffffe7000019 0x0effffffff380000

def z287 : W := mkw 0x20010108031c1408 0x010008084018e0a0 0x0000000007380001 0x000000000039c000

def z288 : W := mkw 0x8ba4d0f0e8c0aa44 0x545d268787460552 0x0380c0f8e0c03808 0xa01c0607c70601c0

def z289 : W := mkw 0x1ffffeb6c2141000 0x70fffff5b610a080 0xffffffffe7fe381d 0xefffffffff3ff1c0

def z290 : W := mkw 0x550035e8156806c1 0x02a801af40ab4036 0x45803ff8073807e1 0x122c01ffc039c03f

def z291 : W := mkw 0x808540001eb5b000 0x8c042a0000f5ad80 0xa78fc0001ffff807 0xed3c7e0000ffffc0

def z292 : W := mkw 0x7e7bbf87970745a2 0x2bf3ddfc3cb83a2d 0xfe7fffc7ff07c7ff 0x5ff3fffe3ff83e3f

def z293 : W := mkw 0x000010c0a0400a44 0x0000008605020052 0x000000c0e0000008 0x0000000607000000

def z294 : W := mkw 0x74012501170745a2 0x0ba0092808b83a2d 0x7c003f001f07c7e7 0x5be001f800f83e3f

def z295 : W := mkw 0x8aa4d0d8e8d8ba4c 0x04552686c746c5d2 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z296 : W := mkw 0x60030303170745a2 0x0b00181818b83a2d 0xe40f07071f07c7f7 0x5f20783838f83e3f

def z297 : W := mkw 0x00ecc00000000000 0x1007660000000000 0x807fc00000000000 0x0403fe0000000000

def z298 : W := mkw 0x0a0010c008c00240 0x0050008600460012 0x7a0038c018c007e6 0x9bd001c600c6003f

def z299 : W := mkw 0x35cf673a431c1408 0x71ae7b39d218e0a0 0x058f073807380001 0x002c7839c039c000

def z300 : W := mkw 0x74490101170745a2 0x0ba2480808b83a2d 0xbc7f00001f07c7e7 0x5de3f80000f83e3f

def z301 : W := mkw 0xaab7dad7ead6fb6c 0x0555bed6bf56b7db 0xfa7ff8c7f8c7fffe 0xffd3ffc63fc63fff

def z302 : W := mkw 0xbfefc3031fb7b500 0x9dff7e1818fdbda8 0xffffc7071fffff17 0xeffffe3838fffff8

def z303 : W := mkw 0x0000000000000000 0x0000000000000000 0xa200c00000c63804 0xed100600000631c0

def z304 : W := mkw 0x9f3098c5bce2eb64 0x04f984c62de7175b 0xfff0f8c7ffffffff 0xffff87c63fffffff

def z305 : W := mkw 0x20ffca17e2161908 0x7107fe50bf10b0c8 0x807fc007e0063818 0x6403fe003f0031c0

def z306 : W := mkw 0xaa3199cdabdeff6c 0x05518cce6d5ef7fb 0xfa70f8c7ffffffff 0xffd387c63fffffff

def z307 : W := mkw 0x9ffffef7fef7fb64 0xfcfffff7bff7bfdb 0xffffffffffffffff 0xffffffffffffffff

def z308 : W := mkw 0x745b2f5f774f4faa 0x2ba2d97afbba7a7d 0xfc7f3fffff07c7ff 0x5fe3f9fffff83e3f

def z309 : W := mkw 0x1feef6b2c0000000 0x70ff77b596000000 0x078fc7f8e0000008 0x003c7e3fc7000000

def z310 : W := mkw 0x0086435a41480600 0x0004321ad20a4030 0xe78fc7ffe7f8071d 0x8f3c7e3fff3fc038

def z311 : W := mkw 0x0000014801480600 0x0000000a400a4030 0x400007f800000700 0x0200003fc0000038

def z312 : W := mkw 0x8010084528c2eb64 0x040080422946175b 0xf870380718c7fff6 0xffc381c038c63fff

def z313 : W := mkw 0x0b8450f868f81a49 0x005c2287c347c0d2 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z314 : W := mkw 0x3fffffbec31c1408 0x71fffffdf618e0a0 0xdfffffffe7380019 0x0effffffff39c000

def z315 : W := mkw 0x5f0034a01ca000c1 0x02f801a500e50006 0x5f803ff8180000e2 0x1afc01ffc0c00007

def z316 : W := mkw 0x0000004120424b64 0x000000020902125b 0x00000000000007e0 0x100000000000003f

def z317 : W := mkw 0x0084400000101000 0x0004220000008080 0x0380c00000f83800 0xa01c06000007c1c0

def z318 : W := mkw 0x00967eb6c0000000 0x6004b3f5b6000000 0xc78fffffe0000018 0x0e3c7fffff000000

def z319 : W := mkw 0xff7bbfefbfefefe7 0x2ffbddff7dff7f7f 0xffffffffffffffff 0xffffffffffffffff

def z320 : W := mkw 0xc00001493deaefe5 0x0600000a49ef577f 0x200000001fffffe7 0xf100000000ffffff

def z321 : W := mkw 0x8a3098c5a8c2eb64 0x045184c62d46175b 0x4200f8c7e0c03ff8 0xb21007c63f0601ff

def z322 : W := mkw 0x0000000000000000 0x0000000000000000 0x478007f800000000 0x0a3c003fc0000000

def z323 : W := mkw 0x1f00000000000000 0x00f8000000000000 0x1f80000000000000 0x08fc000000000000

def z324 : W := mkw 0x8bb4d8f5e8c2eb64 0x545da6c7af46175b 0xfbf0f8fff8c7fffe 0xffdf87c7ffc63fff

def z325 : W := mkw 0x0a00000008800000 0x0050000000440000 0x3a00000018c00006 0x89d0000000c60000

def z326 : W := mkw 0xe00101413fc7efe6 0x0f00080a09fe3f7f 0x200000001fc7ffe7 0xf100000000fe3fff

def z327 : W := mkw 0x9fedc0000215b000 0x9cff6e000010ad80 0x9fffc0000007f800 0x6cfffe0000003fc0

def z328 : W := mkw 0x9ffcd8c5a8c2eb64 0x14ffe6c62d46175b 0xfffff8c7f8c7fffe 0xffffffc63fc63fff

def z329 : W := mkw 0x5f0035e81de806c1 0x02f801af40ef4036 0x380038001ff807e7 0x91c001c000ffc03f

def z330 : W := mkw 0x8a3098c5a8c2eb64 0x045184c62d46175b 0x3870380018c7ffe6 0xf1c381c000c63fff

def z331 : W := mkw 0x8afedad7e8c2eb64 0x7457f6d6bf46175b 0xfa7ff8c7f8c7fffe 0xffd3ffc63fc63fff

def z332 : W := mkw 0x9e7abec7a8c2eb64 0x24f3d5f63d46175b 0xfe7fffc7f8c7fffe 0xfff3fffe3fc63fff

def z333 : W := mkw 0x0010084520424b20 0x0000804229021259 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z334 : W := mkw 0x754b272a172d0483 0x2baa593950b96824 0x058f073807380001 0x002c7839c039c000

def z335 : W := mkw 0x7f8777fa5ffc16c9 0x03fc3bbfd2ffe0b6 0x7f8f3ff81ff807e7 0x9bfc79ffc0ffc03f

def z336 : W := mkw 0x00000149214a0f00 0x0000000a490a5078 0xe780c7ffe7fe3f1d 0xef3c063fff3ff1f8

def z337 : W := mkw 0x145a3eb6c0000000 0x60a2d1f5b6000000 0xdc7f3fffe0000018 0x0ee3f9ffff000000

def z338 : W := mkw 0x00feca16c0000000 0x7007f650b6000000 0x807fc007e0000018 0x0403fe003f000000

def z339 : W := mkw 0x7f7bbfa7970745a2 0x7bfbddfd3cb83a2d 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z340 : W := mkw 0x40000148014806c1 0x0200000a400a4036 0x00000000000007e0 0x100000000000003f

def z341 : W := mkw 0x8000004028c0aa44 0x0400000201460552 0x0000000000c03800 0xa0000000000601c0

def z342 : W := mkw 0x55cd6528173d1481 0x9aae6b2940b9e8a4 0x058f073807380001 0x002c7839c039c000

def z343 : W := mkw 0x1400240000000000 0x00a0012000000000 0x5c003f0000000000 0x0ae001f800000000

def z344 : W := mkw 0x8ba5c0000ab4b000 0x945d2e000055a580 0xa78fc00007fe3805 0xed3c7e00003ff1c0

def z345 : W := mkw 0x15cd400016351000 0x98ae6a0000b1a880 0xbdff00001f3fc007 0x4deff80000f9fe00

def z346 : W := mkw 0x9fedc0001eb5b000 0x9cff6e0000f5ad80 0x987fc0001807f802 0x64c3fe0000c03fc0

def z347 : W := mkw 0x1ffcfcb4c0000000 0x70ffe7e5a6000000 0x1bf0f8f8e0000008 0x00df87c7c7000000

def z348 : W := mkw 0x2087435b635e1f08 0x01043a1adb1af0f8 0x458f07ffe7380719 0x022c783fff39c038

def z349 : W := mkw 0x9fffca16deb5b000 0xfcfffe50b6f5ad80 0xbfffc007fffff81f 0xedfffe003fffffc0

def z350 : W := mkw 0x0000010001000400 0x0000000800080020 0x6400070007000705 0x0b20003800380038

def z351 : W := mkw 0x1fecc0001ca00000 0x10ff660000e50000 0xbfffc0001ff80007 0x8dfffe0000ffc000

def z352 : W := mkw 0x60132f07170745a2 0x2b00997838b83a2d 0x60003f071f07c7f7 0x530001f838f83e3f

def z353 : W := mkw 0x1feec21240000000 0x10ff761092000000 0xdfffc7ffe0000018 0x0efffe3fff000000

def z354 : W := mkw 0x0000000000000000 0x0000000000000000 0x78003800180007e6 0x1bc001c000c0003f

def z355 : W := mkw 0x1ffeee0600000000 0x30fff77030000000 0xdfffff0700000010 0x0efffff838000000

def z356 : W := mkw 0x6087435b7ffe1fc9 0x03043a1adbfff0fe 0xe78fc7fffffe3fff 0xff3c7e3ffffff1ff

def z357 : W := mkw 0x8a3098848880a000 0x045184c424440500 0xfa70f8c7f8c7f81e 0xefd387c63fc63fc0

def z358 : W := mkw 0x605b0b07170745a2 0x2b02d85838b83a2d 0xa07f00071f07c7f7 0x5503f80038f83e3f

def z359 : W := mkw 0xdffefffffdeaefe5 0x76fff7ffffef577f 0xffffffffffffffff 0xffffffffffffffff

def z360 : W := mkw 0x9fecc00008b0b000 0x94ff660000458580 0x9fffc00000f83800 0xacfffe000007c1c0

def z361 : W := mkw 0x5400250015000480 0x02a0012800a80024 0x0400070007000001 0x0020003800380000

def z362 : W := mkw 0x1feee63240000000 0x70ff773192000000 0x9fffc73800000000 0x0cfffe39c0000000

def z363 : W := mkw 0x2001000122161908 0x010008000910b0c8 0x0000000000063800 0x60000000000031c0

def z364 : W := mkw 0xfffffff7ffc7efe6 0x7fffffffbffe3f7f 0xffffffffffc7ffff 0xfffffffffffe3fff

def z365 : W := mkw 0x1f0001481de80600 0x00f8000a40ef4030 0x7f8007f81ff80707 0x8bfc003fc0ffc038

def z366 : W := mkw 0x0ba4c00000000000 0x105d260000000000 0x0380c00000000000 0x001c060000000000

def z367 : W := mkw 0x9f6880001ca1a000 0x9cfb440000e50d00 0xba70c00018c7f806 0xedd3860000c63fc0

def z368 : W := mkw 0x001018c5a0424b64 0x000080c62d02125b 0x400038c7e00007f8 0x120001c63f00003f

def z369 : W := mkw 0x545a2f0615000480 0x22a2d17830a80024 0xfc7f3f071f0007f7 0x1fe3f9f838f8003f

def z370 : W := mkw 0x5400254815480680 0x02a0012a40aa4034 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z371 : W := mkw 0x0000004120420b00 0x0000000209021058 0xe200c0c7e0c63f1c 0xef1006063f0631f8

def z372 : W := mkw 0x0010080500024120 0x0000804028001209 0x807000070007c010 0x4403800038003e00

def z373 : W := mkw 0x0000005860480a08 0x00000002c3024050 0x000000f8e0000008 0x00000007c7000000

def z374 : W := mkw 0x15feee36c0000000 0x70aff771b6000000 0x85ffc73fe0000018 0x042ffe39ff000000

def z375 : W := mkw 0xfeffffdfffdfffee 0x2ff7fffefffeffff 0xffffffffffffffff 0xffffffffffffffff

def z376 : W := mkw 0x9fefe6325eb5b000 0xfcff7f3192f5ad80 0xbfffc7381ffff807 0xedfffe39c0ffffc0

def z377 : W := mkw 0x5f0035a815280481 0x02f801ad40a94024 0x5f803ff807380001 0x0afc01ffc039c000

def z378 : W := mkw 0x1ffefefee0581a08 0x70fff7f7f702c0d0 0xdfffffffe0f83818 0xaeffffffff07c1c0

def z379 : W := mkw 0x40102c04000040a2 0x2200816020000205 0x00003800000000e0 0x100001c000000007

def z380 : W := mkw 0x745b2f07170745a2 0x2ba2d97838b83a2d 0x440f3f07070007f1 0x122079f83838003f

def z381 : W := mkw 0x8ba4c05868f8ba08 0x945d2602c347c5d0 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z382 : W := mkw 0x20975bdfe35e5f6c 0x0104badeff1af2fb 0xe78fffffe7fe3ffd 0xff3c7fffff3ff1ff

def z383 : W := mkw 0x0058080400014022 0x2802c04020000a01 0x007000000001c000 0x0003800000000e00

def z384 : W := mkw 0x80edc0000215b000 0x9c076e000010ad80 0xa7ffc00007fff805 0xed3ffe00003fffc0

def z385 : W := mkw 0x9fedc0413ef7fb64 0x9cff6e0209f7bfdb 0xbfffc0001fffffe7 0xfdfffe0000ffffff

def z386 : W := mkw 0x5400240014000080 0x02a0012000a00004 0x18003800180000e2 0x10c001c000c00007

def z387 : W := mkw 0x20010149235e1f08 0x0100080a491af0f8 0xe200c0c7e7fe3f1d 0xef1006063f3ff1f8

def z388 : W := mkw 0x20130b0703064520 0x0100985838183229 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z389 : W := mkw 0x8ab5d8c5aad6fb64 0x0455aec62d56b7db 0xfffff8c7ffffffff 0xffffffc63fffffff

def z390 : W := mkw 0xf4ffef071717f5a2 0xbfa7ff7838b8bfad 0xfc7fff071f07fff7 0x7fe3fff838f83fff

def z391 : W := mkw 0xe00101011fb7f5a2 0x8f00080808fdbfad 0x200000001fffffe7 0xf100000000ffffff

def z392 : W := mkw 0x800000012002e924 0x0400000009001749 0x000000000007f800 0x6000000000003fc0

def z393 : W := mkw 0x8a3099cda9caef64 0x045184ce6d4e577b 0xfff0ffffffffffff 0xffff87ffffffffff

def z394 : W := mkw 0x0010188480004064 0x000080c424000203 0x00003800000000e0 0x100001c000000007

def z395 : W := mkw 0x8ab6dad7e8c2eb64 0x0455b6d6bf46175b 0xfffffffff8c7fffe 0xffffffffffc63fff

def z396 : W := mkw 0x60110905170745a2 0x0b00884828b83a2d 0xf87038071f07c7f7 0x5fc381c038f83e3f

def z397 : W := mkw 0x1f30bca480000000 0x00f985e524000000 0xdff0ffffe0000018 0x0eff87ffff000000

def z398 : W := mkw 0x600237fb614a0fc9 0x030011bfdb0a507e 0x40003fffe00007f8 0x120001ffff00003f

def z399 : W := mkw 0x7f0135e93ffe1fc9 0x03f809af49fff0fe 0x7f803ff81ffe3fe7 0xfbfc01ffc0fff1ff

def z400 : W := mkw 0x0086425a60581a08 0x00043212d302c0d0 0xc78fc7ffe0f83818 0xae3c7e3fff07c1c0

def z401 : W := mkw 0x80208000a000a804 0x0401040005000540 0x0000c000e0003808 0x20000600070001c0

def z402 : W := mkw 0x2087425362561b08 0x01043a129b12b0d8 0xe20fc0c7e0c63f1c 0xef107e063f0631f8

def z403 : W := mkw 0x9ffdfca49eb5b000 0xfcffefe524f5ad80 0xbffff8001ffff807 0xedffffc000ffffc0

def z404 : W := mkw 0x9f0100001eb5b000 0x8cf8080000f5ad80 0x3f8000001ffff807 0xe9fc000000ffffc0

def z405 : W := mkw 0x2003030203040400 0x0100181810182020 0x040f070007000001 0x0020783800380000

def z406 : W := mkw 0x6001010017050482 0x0b00080800b82824 0x0000000007000001 0x0000000000380000

def z407 : W := mkw 0x5fcd75e81ffd16c1 0x9afe6baf40ffe8b6 0x7f8f3ff81ff807e7 0x9bfc79ffc0ffc03f

def z408 : W := mkw 0x5f30bdec9de806c1 0x02f985ef64ef4036 0xfff0fffffff807ff 0x9fff87ffffffc03f

def z409 : W := mkw 0x15ce663240000000 0x70ae733192000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z410 : W := mkw 0xdf68b4a01ca1a0c1 0x9efb45a500e50d06 0x187038001801c0e2 0x10c381c000c00e07

def z411 : W := mkw 0x944900001eb5b000 0x8ca2480000f5ad80 0xbc7f00001ffff807 0xede3f80000ffffc0

def z412 : W := mkw 0x60000101010245a2 0x030000080808122d 0x00000000000007e0 0x100000000000003f

def z413 : W := mkw 0x8ba5c0001eb5b000 0x9c5d2e0000f5ad80 0x2380c0001ffff807 0xe11c060000ffffc0

def z414 : W := mkw 0xa0b7ca17e216f92c 0x0505be50bf10b7c9 0x807fc007e007f818 0x6403fe003f003fc0

def z415 : W := mkw 0x5f5a3fee1de806c1 0x22fad1ff70ef4036 0xffff3fff1ff807f7 0x9ffff9fff8ffc03f

def z416 : W := mkw 0x4b0011e81de806c1 0x0258008f40ef4036 0x238000f81ff807e7 0x911c0007c0ffc03f

def z417 : W := mkw 0x2087435b635e1f08 0x01043a1adb1af0f8 0x258f073807fe3f05 0xe12c7839c03ff1f8

def z418 : W := mkw 0xdfa4f5e81df8b6c1 0x96fd27af40efc5b6 0x7f80fff81ff83fe7 0xbbfc07ffc0ffc1ff

def z419 : W := mkw 0xffffffb7dfb7f5a2 0xfffffffdbefdbfad 0xffffffffffffffff 0xffffffffffffffff

def z420 : W := mkw 0x0000004120420b00 0x0000000209021058 0x400000c7e0000718 0x020000063f000038

def z421 : W := mkw 0x1ffeca16c0000000 0x70fff650b6000000 0x9fffc007e0000018 0x0cfffe003f000000

def z422 : W := mkw 0x744b2703170745a2 0x2ba2593818b83a2d 0x240f07001f07c7e7 0x5120783800f83e3f

def z423 : W := mkw 0x204b020202050002 0x2902581010102800 0x000f000000000000 0x0000780000000000

def z424 : W := mkw 0x7f5b3fa7170745a2 0x2bfad9fd38b83a2d 0xffff3fff1f07c7f7 0x5ffff9fff8f83e3f

def z425 : W := mkw 0x20df4b5f635f5f2a 0x2906fa5afb1afaf9 0xe7ffc7ffe7ffff1d 0xef3ffe3fff3ffff8

def z426 : W := mkw 0x608777fb635e1fc9 0x03043bbfdb1af0fe 0xe78fffffe7fe3ffd 0xff3c7fffff3ff1ff

def z427 : W := mkw 0x1f0034a000000000 0x00f801a500000000 0x1800380000000000 0x00c001c000000000

def z428 : W := mkw 0x1fedc00016351000 0x98ff6e0000b1a880 0x9fffc00007380001 0x0cfffe000039c000

def z429 : W := mkw 0x9fecc0001cb1b000 0x9cff660000e58d80 0x1bf0c00018f9f802 0xa0df860000c7cfc0

def z430 : W := mkw 0xdffdec041eb5f0a2 0xbeffef6020f5af85 0xbffff8001ffff8e7 0xfdffffc000ffffc7

def z431 : W := mkw 0x1ffefefec8e80241 0x70fff7f7f6474012 0xdfffffffe0f80018 0x8effffffff07c000

def z432 : W := mkw 0xbfffffffffffbf08 0xfdfffffffffffdf8 0xffffffffffffff1f 0xeffffffffffffff8

def z433 : W := mkw 0xca3099cdbdeaefe5 0x065184ce6def577f 0xfa70f8c7ffffffff 0xffd387c63fffffff

def z434 : W := mkw 0x400035e81de806c1 0x020001af40ef4036 0x60003ff81ff807e7 0x930001ffc0ffc03f

def z435 : W := mkw 0xc00101481ffdb6c1 0x8e00080a40ffedb6 0x200000001fffffe7 0xf100000000ffffff

def z436 : W := mkw 0x34cf435b775f1f08 0x09a67a1adbbaf8f8 0xffffc7ffffffff1f 0xeffffe3ffffffff8

def z437 : W := mkw 0xea3199c5bfc7efe6 0x0f518cce2dfe3f7f 0xfa70f8c7ffc7ffff 0xffd387c63ffe3fff

def z438 : W := mkw 0x5f123ffedde806c1 0x62f891fff6ef4036 0x7f803ffffff807ff 0x9bfc01ffffffc03f

def z439 : W := mkw 0x7403270317060580 0x03a0193818b8302c 0xfc0f3f071f0607f7 0x5fe079f838f8303f

def z440 : W := mkw 0x14feee16c0000000 0x70a7f770b6000000 0xdc7fff07e0000018 0x0ee3fff83f000000

def z441 : W := mkw 0x14582c0400000000 0x20a2c16020000000 0x1870380000000000 0x00c381c000000000

def z442 : W := mkw 0x0000004120420b00 0x0000000209021058 0x2000000000c63f04 0xe1000000000631f8

def z443 : W := mkw 0x8aedc0000a95b000 0x9c576e000054ad80 0xba7fc00018c7f806 0xedd3fe0000c63fc0

def z444 : W := mkw 0x00a4c010c0000000 0x5005260086000000 0x0000c000e0000008 0x0000060007000000

def z445 : W := mkw 0x0b0011e809e80641 0x0058008f404f4032 0x678007f807f80705 0x8b3c003fc03fc038

def z446 : W := mkw 0x00120a16c0000000 0x60009050b6000000 0x00000007e0000018 0x000000003f000000

def z447 : W := mkw 0x0a3098c5a0424b64 0x005184c62d02125b 0xda70f8c7e00007f8 0x1ed387c63f00003f

def z448 : W := mkw 0x20df4a176217592a 0x2906fa50bb10bac9 0x807fc007e007f818 0x6403fe003f003fc0

def z449 : W := mkw 0x60132f07030645a2 0x230099783818322d 0xe40f3f07070607f5 0x5f2079f83838303f

def z450 : W := mkw 0xbfedc1493fffbf08 0x9dff6e0a49fffdf8 0xbfffc0001fffff07 0xedfffe0000fffff8

def z451 : W := mkw 0x5f583dec1de946e3 0x2afac1ef60ef4a37 0x7ff03ff81ff9c7e7 0x9bff81ffc0ffce3f

def z452 : W := mkw 0x1448000014010000 0x08a2400000a00800 0x187000001801c002 0x00c3800000c00e00

def z453 : W := mkw 0x15cd400016351000 0x98ae6a0000b1a880 0xa78fc00007fe3805 0xed3c7e00003ff1c0

def z454 : W := mkw 0x0184400000301000 0x900c220000018080 0x0180000000380000 0x000c00000001c000

def z455 : W := mkw 0x800000001ca1a000 0x8c00000000e50d00 0x000000001801c002 0x0000000000c00e00

def z456 : W := mkw 0x2002021360020908 0x010010109b001048 0x00000007e0000018 0x000000003f000000

def z457 : W := mkw 0x5f8575e81ffc16c1 0x02fc2baf40ffe0b6 0xff8ffff81ffe3fe7 0xfffc7fffc0fff1ff

def z458 : W := mkw 0x0086421240000000 0x0004321092000000 0x800fc007e0000018 0x04007e003f000000

def z459 : W := mkw 0xbfffffffebdeff6c 0x75ffffffff5ef7fb 0xffffffffffffffff 0xffffffffffffffff

def z460 : W := mkw 0x1f0034e008c00240 0x00f801a700460012 0x7f803ff818c007e6 0x9bfc01ffc0c6003f

def z461 : W := mkw 0x0000000100020100 0x0000000008001008 0xe000000700060714 0x4f00000038003038

def z462 : W := mkw 0x8b3098eda8eaeb65 0x045984c76d47575b 0xfbf0f8fff8fffffe 0xffdf87c7ffc7ffff

def z463 : W := mkw 0x20000149214a0f08 0x0100000a490a5078 0x0000000000000700 0x0000000000000038

def z464 : W := mkw 0x7fdf7fff7fff5feb 0x2bfefbfffbfffaff 0xffffffffffffffff 0xffffffffffffffff

def z465 : W := mkw 0x5ffefffec14806c1 0x72fff7fff60a4036 0xdfffffffe00007f8 0x1effffffff00003f

def z466 : W := mkw 0x8a309885a002e924 0x045184c42d001749 0xda70f8c7e007f818 0x6ed387c63f003fc0

def z467 : W := mkw 0x8a2090c1a8c2eb64 0x045104860d46175b 0x2200c0c0f8c7ffee 0xf110060607c63fff

def z468 : W := mkw 0x145a2e0700024120 0x20a2d17038001209 0xfc7f3f071807c7f6 0x5fe3f9f838c03e3f

def z469 : W := mkw 0xdf0035e93deaefe5 0x06f801af49ef577f 0x7f803ff81fffffe7 0xfbfc01ffc0ffffff

def z470 : W := mkw 0x20123fffe14a0f08 0x610091ffff0a5078 0x40003fffe0000718 0x020001ffff000038

def z471 : W := mkw 0x40123ffec14806c1 0x620091fff60a4036 0x40003fffe00007f8 0x120001ffff00003f

def z472 : W := mkw 0x803088048000e024 0x0401844024000701 0x007000000001c000 0x0003800000000e00

def z473 : W := mkw 0x0ba6d2b2c0000000 0x505d369596000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z474 : W := mkw 0x00100805a0024924 0x000080402d001249 0x00000007e0000018 0x000000003f000000

def z475 : W := mkw 0x9ffdc805beb7f924 0x9cffee402df5bfc9 0xbfffc007fffff81f 0xedfffe003fffffc0

def z476 : W := mkw 0x0000004820581a08 0x000000024102c0d0 0x0000000000f83800 0xa00000000007c1c0

def z477 : W := mkw 0x2002035b614a0f08 0x0100101adb0a5078 0xe200c7ffe0c63f1c 0xef10063fff0631f8

def z478 : W := mkw 0x0000000100024120 0x0000000008001209 0x200000001807c7e6 0x5100000000c03e3f

def z479 : W := mkw 0x54592c04160540a2 0x2aa2c96020b02a05 0xbc7f38001f07c0e7 0x5de3f9c000f83e07

def z480 : W := mkw 0x9ffefef6e8c0aa44 0x74fff7f7b7460552 0xdfffffffe0c03818 0xaeffffffff0601c0

def z481 : W := mkw 0x15de6e3640000000 0x70aef371b2000000 0xddff3f3f00000010 0x0eeff9f9f8000000

def z482 : W := mkw 0x0000000120020900 0x0000000009001048 0x8000c007e0063818 0x640006003f0031c0

def z483 : W := mkw 0xaa7b9ac7aac7eb66 0x2d53dcd63d563f5b 0xfa7ff8c7f8c7fffe 0xffd3ffc63fc63fff

def z484 : W := mkw 0x745b3fef174f47e3 0x2ba2d9ff78ba7a3f 0xfc7f3fff1f07c7f7 0x5fe3f9fff8f83e3f

def z485 : W := mkw 0x8a3088050882e120 0x0451844028441709 0xfa70f80718c7fff6 0xffd387c038c63fff

def z486 : W := mkw 0x2b8753fb6bfe1f49 0x015c3a9fdb5ff0fa 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z487 : W := mkw 0x5ffefeb6d40140a2 0x7afff7f5b6a00a05 0xdffffffff801c0fa 0x1effffffffc00e07

def z488 : W := mkw 0xa0ffca070217f122 0xbd07fe503810bf89 0x807fc0070007f810 0x6403fe0038003fc0

def z489 : W := mkw 0x0184403040000000 0x500c220182000000 0x0180003800000000 0x000c0001c0000000

def z490 : W := mkw 0x5fecf5e81de806c1 0x12ff67af40ef4036 0xfffffff81ff807e7 0x9fffffffc0ffc03f

def z491 : W := mkw 0xdfede5281fbdb481 0x9eff6f2940fdeda4 0xbfffc7381ffff807 0xedfffe39c0ffffc0

def z492 : W := mkw 0x8a308805a882e924 0x045184402d441749 0xba70c007f8c7f81e 0xedd386003fc63fc0

def z493 : W := mkw 0x0ba4d0f8e0581a08 0x505d2687c702c0d0 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z494 : W := mkw 0x0a3098c488c00240 0x005184c624460012 0xfa70f8c7f8c007fe 0x9fd387c63fc6003f

def z495 : W := mkw 0x800100413ef7fb64 0x8c00080209f7bfdb 0x200000001fffffe7 0xf100000000ffffff

def z496 : W := mkw 0x5f0035a015000480 0x02f801ad00a80024 0x7f803ff81f0007e7 0x1bfc01ffc0f8003f

def z497 : W := mkw 0xdf30bca49ca0e0e5 0x06f985e524e50707 0x187038001801c0e2 0x10c381c000c00e07

def z498 : W := mkw 0x9fedc0413ef7bb00 0x9cff6e0209f7bdd8 0xffffc0c7ffffff1f 0xeffffe063ffffff8

def z499 : W := mkw 0x0084400000000000 0x0004220000000000 0x878fc00000000000 0x0c3c7e0000000000

def z500 : W := mkw 0x0a0010c008c00240 0x0050008600460012 0x020000c000c00000 0x8010000600060000

def z501 : W := mkw 0x8ba4c00008b0b000 0x945d260000458580 0xbbf0c00018fff806 0xeddf860000c7ffc0

def z502 : W := mkw 0x8a309885a882e964 0x045184c42d44174b 0x9870f807f807f8fa 0x74c387c03fc03fc7

def z503 : W := mkw 0xffedc1011fb7f5a2 0x9fff6e0808fdbfad 0xbfffc0001fffffe7 0xfdfffe0000ffffff

def z504 : W := mkw 0x5f0034e01ce002c1 0x02f801a700e70016 0x7a0038c018c007e6 0x9bd001c600c6003f

def z505 : W := mkw 0x8a2080000880a000 0x0451040000440500 0x0200c00000c03800 0xa0100600000601c0

def z506 : W := mkw 0x5fa4f5f8dde806c1 0x52fd27afc6ef4036 0x7f80fff8fff807ef 0x9bfc07ffc7ffc03f

def z507 : W := mkw 0x3fefc35b635e1f08 0x11ff7e1adb1af0f8 0xffffc7ffe7fe3f1d 0xeffffe3fff3ff1f8

def z508 : W := mkw 0x1f0000001ca00000 0x00f8000000e50000 0x1800000018000002 0x00c0000000c00000

def z509 : W := mkw 0x2087431b631e1d08 0x01043a18db18f0e8 0x858fc73fe73e3819 0x642c7e39ff39f1c0

def z510 : W := mkw 0x80feca17e002e924 0x7407f650bf001749 0x807fc007e007f818 0x6403fe003f003fc0

def z511 : W := mkw 0x74cf675b775f1f8a 0x2ba67b3adbbaf8fc 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z512 : W := mkw 0x5fce77fa5de806c1 0x72fe73bfd2ef4036 0x7f8f3ff81ff807e7 0x9bfc79ffc0ffc03f

def z513 : W := mkw 0x15cc400000000000 0x10ae620000000000 0x058f000000000000 0x002c780000000000

def z514 : W := mkw 0x1ffefef7e0424b64 0x70fff7f7bf02125b 0xdfffffffe00007f8 0x1effffffff00003f

def z515 : W := mkw 0x0a32beb6c0000000 0x605195f5b6000000 0xda70ffffe0000018 0x0ed387ffff000000

def z516 : W := mkw 0x8a3098858882e164 0x045184c42c44170b 0xf87038071807c7f6 0x5fc381c038c03e3f

def z517 : W := mkw 0x600101491fef47e3 0x0b00080a48ff7a3f 0x200000001fffc7e7 0xd100000000fffe3f

def z518 : W := mkw 0x000010c000400240 0x0000008600020012 0x400038c0000007e0 0x120001c60000003f

def z519 : W := mkw 0x0010080500024120 0x0000804028001209 0x40003807000007f0 0x120001c03800003f

def z520 : W := mkw 0xfe7baf071f87e5a2 0x2ff3dd7838fc3f2d 0xfe7fff071fc7fff7 0xfff3fff838fe3fff

def z521 : W := mkw 0x5f0001481de806c1 0x02f8000a40ef4036 0x3f8000001ff807e7 0x99fc000000ffc03f

def z522 : W := mkw 0x60123fef014a47e3 0x230091ff780a523f 0x40003fff000007f0 0x120001fff800003f

def z523 : W := mkw 0x3ffffeb7c2074122 0x79fffff5be103a09 0xdfffffffe007c018 0x4effffffff003e00

def z524 : W := mkw 0x001018c5a0424b64 0x000080c62d02125b 0xf87038c7f807c7fe 0x5fc381c63fc03e3f

def z525 : W := mkw 0x15cf663256351000 0xf8ae7b3192b1a880 0x058f073807380001 0x002c7839c039c000

def z526 : W := mkw 0x1f7abeb6c0000000 0x70fbd5f5b6000000 0x58703fffe0000018 0x02c381ffff000000

def z527 : W := mkw 0x2087431b431e1508 0x01043a18da18f0a8 0xe58f073f073e0715 0x4f2c7839f839f038

def z528 : W := mkw 0x1fedc00002141000 0x10ff6e000010a080 0xbfffc00007fe3805 0xedfffe00003ff1c0

def z529 : W := mkw 0x8a3098c5a8c2eb64 0x045184c62d46175b 0x587038c7f801c7fa 0x12c381c63fc00e3f

def z530 : W := mkw 0x2087431363161d08 0x01043a189b18b0e8 0xe40fc707e7063f1d 0x6f207e383f3831f8

def z531 : W := mkw 0x1ffefeb6dca00000 0x70fff7f5b6e50000 0xfffffffffff8001f 0x8fffffffffffc000

def z532 : W := mkw 0x1e7abe8680000000 0x20f3d5f434000000 0xde7fffc7e0000018 0x0ef3fffe3f000000

def z533 : W := mkw 0x5f0025001da00480 0x02f8012800ed0024 0x7f803f001ff807e7 0x9bfc01f800ffc03f

def z534 : W := mkw 0x9f78bca49ca1a000 0xfcfbc5e524e50d00 0x187038001801c002 0x00c381c000c00e00

def z535 : W := mkw 0x3ffeffffe14a0f08 0x71fff7ffff0a5078 0xdfffffffe0000718 0x0effffffff000038

def z536 : W := mkw 0x8a2090c008c0a240 0x0451048600460512 0xfa70f8c018c7ffe6 0xffd387c600c63fff

def z537 : W := mkw 0x74ffef17d70745a2 0x7ba7ff78beb83a2d 0xfc7fff07ff07c7ff 0x5fe3fff83ff83e3f

def z538 : W := mkw 0x2087431343060500 0x01043a189a183028 0xe78fc7ffe706071d 0x4f3c7e3fff383038

def z539 : W := mkw 0x20977fffe35e1f08 0x6104bbffff1af0f8 0xe78fffffe7fe3f1d 0xef3c7fffff3ff1f8

def z540 : W := mkw 0xffeff7fb7fffbfc9 0x9fff7fbfdbfffdfe 0xffffffffffffffff 0xffffffffffffffff

def z541 : W := mkw 0x0000014801480600 0x0000000a400a4030 0x2000000007f80705 0x81000000003fc038

def z542 : W := mkw 0x0ba4d0f8c8e80241 0x505d2687c6474012 0x0380c0f8e0f80008 0x801c0607c707c000

def z543 : W := mkw 0x0a20908080000000 0x0051048404000000 0x0200c0c0e0000008 0x0010060607000000

def z544 : W := mkw 0x8a2090c0a8c0aa44 0x0451048605460552 0xba70c0c0f8c7f80e 0xedd3860607c63fc0

def z545 : W := mkw 0x5f78bca49ca000c1 0x72fbc5e524e50006 0x18703800180000e2 0x10c381c000c00007

def z546 : W := mkw 0x550025681de806c1 0x02a8012b40ef4036 0x258007381ff807e7 0x912c0039c0ffc03f

def z547 : W := mkw 0xa0efc35b635fbf08 0x9d077e1adb1afdf8 0xe7ffc7ffe7ffff1d 0xef3ffe3fff3ffff8

def z548 : W := mkw 0x7f0237fb7dea0fc9 0x03f811bfdbef507e 0x7f803ffffff807ff 0x9bfc01ffffffc03f

def z549 : W := mkw 0x5f0035e81de806c1 0x02f801af40ef4036 0x078007f807f80001 0x803c003fc03fc000

def z550 : W := mkw 0x345b2e0702074122 0x29a2d97038103a09 0xdc7f3f070007c010 0x4ee3f9f838003e00

def z551 : W := mkw 0x74df6f17570745a2 0x2ba6fb78bab83a2d 0xffffffffff07c7ff 0x5ffffffffff83e3f

def z552 : W := mkw 0x0a0011c809c80640 0x0050008e404e4032 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z553 : W := mkw 0x1f78bca480000000 0x70fbc5e524000000 0x5ff03ff800000000 0x0aff81ffc0000000

def z554 : W := mkw 0x0001000002040000 0x0000080000102000 0xa40f000007060005 0x4d20780000383000

def z555 : W := mkw 0x344b030317070500 0x09a2581818b83828 0xfc7f07071f07c717 0x4fe3f83838f83e38

def z556 : W := mkw 0x9e6980001e85a000 0x0cf34c0000f42d00 0xbe7fc0001fc7f807 0xedf3fe0000fe3fc0

def z557 : W := mkw 0x1f0010c01ce00240 0x00f8008600e70012 0x7f8038c01ff807e7 0x9bfc01c600ffc03f

def z558 : W := mkw 0x0100002800280001 0x0008000140014000 0x0180003800380000 0x000c0001c001c000

def z559 : W := mkw 0xbfffca071eb7f122 0xbdfffe5038f5bf89 0xbfffc0071ffff817 0xedfffe0038ffffc0

def z560 : W := mkw 0x145b2e0616050000 0x28a2d97030b02800 0xfc7f3f071f07c017 0x4fe3f9f838f83e00

def z561 : W := mkw 0x2087421362161908 0x01043a109b10b0c8 0xa78fc007e7fe381d 0xed3c7e003f3ff1c0

def z562 : W := mkw 0x745b2f4737474fa2 0x2ba2d97a39ba3a7d 0xfe7fffc7ffc7ffff 0xfff3fffe3ffe3fff

def z563 : W := mkw 0x1fecf4a000000000 0x10ff67a500000000 0xdffffff800000000 0x0effffffc0000000

def z564 : W := mkw 0x9ffffeb6c215b000 0xfcfffff5b610ad80 0xdfffffffe007f818 0x6effffffff003fc0

def z565 : W := mkw 0x8a3098c4a8c0aa44 0x045184c625460552 0xda70f8c7e0c03818 0xaed387c63f0601c0

def z566 : W := mkw 0x4a0011c81de806c1 0x0250008e40ef4036 0x7a0038c01ff807e7 0x9bd001c600ffc03f

def z567 : W := mkw 0x9f6980001ea5a000 0x9cfb4c0000f52d00 0xbc7f00001f07c007 0x4de3f80000f83e00

def z568 : W := mkw 0x5f0035e93dea0fc1 0x02f801af49ef507e 0xff80fffffffe3fff 0xfffc07fffffff1ff

def z569 : W := mkw 0x1f5a3ea600000000 0x20fad1f530000000 0xdfff3fff00000010 0x0efff9fff8000000

def z570 : W := mkw 0x5f4935e81fed06c1 0x0afa49af40ff6836 0xffff3ff81fffc7e7 0xdffff9ffc0fffe3f

def z571 : W := mkw 0x801018c5a8c2eb64 0x040080c62d46175b 0x600038c7f8c7fffe 0xf30001c63fc63fff

def z572 : W := mkw 0x7f5b3fa71fa745e3 0x2bfad9fd38fd3a2f 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z573 : W := mkw 0x0001000016050000 0x0800080000b02800 0x200000001f07c007 0x4100000000f83e00

def z574 : W := mkw 0x60122f07010245a2 0x230091783808122d 0xf8703f071807c7f6 0x5fc381f838c03e3f

def z575 : W := mkw 0x3ffffeb7e2161908 0x71fffff5bf10b0c8 0xdfffffffe0063818 0x6effffffff0031c0

def z576 : W := mkw 0x0084401840181008 0x00042200c200c080 0x0180003800380000 0x000c0001c001c000

def z577 : W := mkw 0x3f87435b7ffe1f08 0x01fc3a1adbfff0f8 0xff8fc7fffffe3f1f 0xeffc7e3ffffff1f8

def z578 : W := mkw 0x2087435a635c1e08 0x01043a1ad31ae0f0 0x078fc7f8e7f83809 0xa03c7e3fc73fc1c0

def z579 : W := mkw 0x9ffdc8051eb7f120 0x9cffee4028f5bf89 0xfffff8071ffffff7 0xffffffc038ffffff

def z580 : W := mkw 0x0b0010a000000000 0x0058008500000000 0x038000f800000000 0x001c0007c0000000

def z581 : W := mkw 0x2087421242141008 0x01043a109210a080 0x000f000000000000 0x0000780000000000

def z582 : W := mkw 0xa07b8a07a207e926 0x2d03dc503d103f49 0x807fc007e007f818 0x6403fe003f003fc0

def z583 : W := mkw 0x5f0034e81ce802c1 0x02f801a740e74016 0x1b8038f818f800e2 0x90dc01c7c0c7c007

def z584 : W := mkw 0xdffdfdedbfffffe5 0x9effefef6dffffff 0xffffffffffffffff 0xffffffffffffffff

def z585 : W := mkw 0x6002270201000482 0x2300113810080024 0x0000070000000000 0x0000003800000000

def z586 : W := mkw 0x1548242000000000 0x70aa412100000000 0x0000000000000000 0x0000000000000000

def z587 : W := mkw 0x7f0135e91fef47e3 0x0bf809af48ff7a3f 0x7f803ff81fffc7e7 0xdbfc01ffc0fffe3f

def z588 : W := mkw 0x0b0010a008a00041 0x0058008500450002 0x0000000000000000 0x0000000000000000

def z589 : W := mkw 0x0a00108008800040 0x0050008400440002 0x18003800180000e2 0x10c001c000c00007

def z590 : W := mkw 0x74df6f07171755a2 0x2ba6fb7838b8baad 0xffffff071ffffff7 0xfffffff838ffffff

def z591 : W := mkw 0x00cd400002151000 0x98066a000010a880 0x000f000000000000 0x0000780000000000

def z592 : W := mkw 0x00103ca480000000 0x600081e524000000 0x0000380000000000 0x000001c000000000

def z593 : W := mkw 0x345b0a0716074122 0x29a2d85038b03a09 0xbc7f00071f07c017 0x4de3f80038f83e00

def z594 : W := mkw 0x8a0010c128c2eb64 0x045000860946175b 0x7a0038c018c7ffe6 0xfbd001c600c63fff

def z595 : W := mkw 0x9fedd0e81efdb241 0x9cff6e8740f7ed92 0xbfffc0f81ffff807 0xedfffe07c0ffffc0

def z596 : W := mkw 0x000034a000000000 0x000001a500000000 0x40003ff800000000 0x020001ffc0000000

def z597 : W := mkw 0x8ba4d0b0c8b0b000 0xd45d268586458580 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z598 : W := mkw 0x745b2f4f174f47a2 0x2ba2d97a78ba7a3d 0xffff3fff1fffc7f7 0xdffff9fff8fffe3f

def z599 : W := mkw 0x745b2f0617050482 0x2ba2d97830b82824 0xdc7f3f0707000011 0x0ee3f9f838380000

def z600 : W := mkw 0x2087435a435c1608 0x01043a1ad21ae0b0 0x678f07f807f80705 0x8b3c783fc03fc038

def z601 : W := mkw 0x1f68800000000000 0x10fb440000000000 0x1870000000000000 0x00c3800000000000

def z602 : W := mkw 0x8a2090c0a8c0aa44 0x0451048605460552 0x7a00f8c0f8c03fee 0xbbd007c607c601ff

def z603 : W := mkw 0x0a30988480000000 0x005184c424000000 0x1870380000000000 0x00c381c000000000

def z604 : W := mkw 0x5f0035e8014806c1 0x02f801af400a4036 0x5f803ff8000007e0 0x1afc01ffc000003f

def z605 : W := mkw 0x745a2f07010245a2 0x23a2d1783808122d 0xdc7f3f07000007f0 0x1ee3f9f83800003f

def z606 : W := mkw 0x806880000001a000 0x9c03440000000d00 0x007000000001c000 0x0003800000000e00

def z607 : W := mkw 0x80a4c0000010b000 0x9405260000008580 0x0000c00000003800 0x20000600000001c0

def z608 : W := mkw 0x800100000215b000 0x8c0008000010ad80 0x000000000007f800 0x6000000000003fc0

def z609 : W := mkw 0xca30bdeda9caefe5 0x065185ef6d4e577f 0xfa70fffff8c7fffe 0xffd387ffffc63fff

def z610 : W := mkw 0xf45b2f473fc7efe6 0x2fa2d97a39fe3f7f 0xfc7f3f071fc7fff7 0xffe3f9f838fe3fff

def z611 : W := mkw 0x7f0337eb1fee07c1 0x03f819bf58ff703e 0xff8f3fff1ffe07f7 0xdffc79fff8fff03f

def z612 : W := mkw 0x9f2080001ca0a000 0x04f9040000e50500 0xbff0c0001ffff807 0xedff860000ffffc0

def z613 : W := mkw 0x54582c05140341a2 0x2aa2c16028a01a0d 0xf87038071807c7f6 0x5fc381c038c03e3f

def z614 : W := mkw 0x00ce421240000000 0x7006721092000000 0x000f000000000000 0x0000780000000000

def z615 : W := mkw 0xffb7fffffffeffed 0x07fdbffffffff7ff 0xffffffffffffffff 0xffffffffffffffff

def z616 : W := mkw 0x5f103dedbdea4fe5 0x02f881ef6def527f 0x7f803ffffff807ff 0x9bfc01ffffffc03f

def z617 : W := mkw 0x2086435b614a0f08 0x0104321adb0a5078 0xc78fc7ffe0000718 0x0e3c7e3fff000038

def z618 : W := mkw 0x35cf435b777f1f08 0x99ae7a1adbbbf8f8 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z619 : W := mkw 0x744b270317070582 0x2ba2593818b8382c 0xe40f070707060715 0x4f20783838383038

def z620 : W := mkw 0xa0b7cb5fe35eff2c 0x0505be5aff1af7f9 0xe7ffc7ffe7ffff1d 0xef3ffe3fff3ffff8

def z621 : W := mkw 0x0002020200000000 0x0000101010000000 0xc40f070700000010 0x0e20783838000000

def z622 : W := mkw 0x2087421362161908 0x01043a109b10b0c8 0xc78fc7ffe0063818 0x6e3c7e3fff0031c0

def z623 : W := mkw 0xde78bcc5bcc3ebe6 0x2ef3c5e62de61f5f 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z624 : W := mkw 0x20974b5f635e5f28 0x0104ba5afb1af2f9 0xffffffffffffffff 0xffffffffffffffff

def z625 : W := mkw 0x5f0025281da80481 0x02f8012940ed4024 0x3f8007381ff80007 0x89fc0039c0ffc000

def z626 : W := mkw 0xdffffffedffdb6c1 0xfefffffff6ffedb6 0xffffffffffffffff 0xffffffffffffffff

def z627 : W := mkw 0x20120a0700024122 0x2100905038001209 0x0000000700000010 0x0000000038000000

def z628 : W := mkw 0x803098c5a042eb64 0x040184c62d02175b 0xc070f8c7e007fff8 0x760387c63f003fff

def z629 : W := mkw 0x0000004800480200 0x0000000240024010 0x038000f800f80000 0x801c0007c007c000

def z630 : W := mkw 0x2002030301020500 0x0100101818081028 0x4000070700000710 0x0200003838000038

def z631 : W := mkw 0x001018c5a0424b64 0x000080c62d02125b 0xe200f8c7e0c63ffc 0xff1007c63f0631ff

def z632 : W := mkw 0x1fcd40001eb51000 0x98fe6a0000f5a880 0x3f8f00001ff80007 0x89fc780000ffc000

def z633 : W := mkw 0x6087435b775f5faa 0x0b043a1adbbafafd 0xe78fc7ffffffffff 0xff3c7e3fffffffff

def z634 : W := mkw 0x5f0034a01ca000c1 0x02f801a500e50006 0x3f8038001ff800e7 0x99fc01c000ffc007

def z635 : W := mkw 0x40103deda14a4fe5 0x020081ef6d0a527f 0x40003fffe00007f8 0x120001ffff00003f

def z636 : W := mkw 0x2002035b614a0f08 0x0100101adb0a5078 0x678007ffe7f8071d 0x8b3c003fff3fc038

def z637 : W := mkw 0x2003035b634e0f08 0x0100181adb1a7078 0xe40f07ffe706071d 0x4f20783fff383038

def z638 : W := mkw 0x0000004808e80241 0x0000000240474012 0x0000000000f80000 0x800000000007c000

def z639 : W := mkw 0x1f0034a01ca00000 0x00f801a500e50000 0x7f803ff81ff80007 0x8bfc01ffc0ffc000

def z640 : W := mkw 0x75df6f07173755a2 0xbbaefb7838b9baad 0xfdff3f071f3fc7f7 0x5feff9f838f9fe3f

def z641 : W := mkw 0x9f6980001eb5b000 0x9cfb4c0000f5ad80 0x387000001ffff807 0xe1c3800000ffffc0

def z642 : W := mkw 0x8a3198c5bef7fb64 0x8c518cc62df7bfdb 0xfa70f8c7ffffffff 0xffd387c63fffffff

def z643 : W := mkw 0x5500256815680681 0x02a8012b40ab4034 0x678007f807f80705 0x8b3c003fc03fc038

def z644 : W := mkw 0x7f123fef1dea47e3 0x23f891ff78ef523f 0x7f803fff1ff807f7 0x9bfc01fff8ffc03f

def z645 : W := mkw 0x744b270217050482 0x2ba2593810b82824 0xbc7f07001f07c007 0x4de3f83800f83e00

def z646 : W := mkw 0x8a3098c4a8c0ea64 0x045184c625460753 0x1a70f8c0f8c1f8ea 0xb0d387c607c60fc7

def z647 : W := mkw 0x2002031a41080408 0x01001018d2084020 0x0000073800000000 0x00000039c0000000

def z648 : W := mkw 0x9f78bce5a8c2eb64 0x74fbc5e72d46175b 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z649 : W := mkw 0x0a00108000000000 0x0050008400000000 0x5a0038c000000000 0x0ad001c600000000

def z650 : W := mkw 0x80308845a8c2eb64 0x040184422d46175b 0xa070c007f8c7fffe 0xf50386003fc63fff

def z651 : W := mkw 0x1ffffeb6d6050000 0x78fffff5b6b02800 0xffffffffff07c01f 0x4ffffffffff83e00

def z652 : W := mkw 0x9fa4c0001cb0b000 0x94fd260000e58580 0x3f80c0001ff83807 0xa9fc060000ffc1c0

def z653 : W := mkw 0xf47baf07b707eda6 0x2fa3dd783db83f6d 0xfc7fff07ff07ffff 0x7fe3fff83ff83fff

def z654 : W := mkw 0x9f6880001ca1a000 0x9cfb440000e50d00 0x3ff000001ff9c007 0x89ff800000ffce00

def z655 : W := mkw 0x95edc0001635b000 0x9caf6e0000b1ad80 0x85ffc000073ff801 0x642ffe000039ffc0

def z656 : W := mkw 0x80fdc805a217f924 0x9c07ee402d10bfc9 0x807fc007e007f818 0x6403fe003f003fc0

def z657 : W := mkw 0x0010188480000000 0x000080c424000000 0x400038c7e0000018 0x020001c63f000000

def z658 : W := mkw 0x0000000000000000 0x0000000000000000 0xb87000001807c006 0x4dc3800000c03e00

def z659 : W := mkw 0x5500242014200081 0x02a8012100a10004 0x0000000000000000 0x0000000000000000

def z660 : W := mkw 0x000010b0c0000000 0x4000008586000000 0x000000f8e0000008 0x00000007c7000000

def z661 : W := mkw 0x75df6f37570745a2 0x7baefb79bab83a2d 0xfdff3f3f1f07c7f7 0x5feff9f9f8f83e3f

def z662 : W := mkw 0x0000000000000000 0x0000000000000000 0x2780000007f80005 0x893c0000003fc000

def z663 : W := mkw 0x1ffefef6c8c00240 0x70fff7f7b6460012 0xfffffffff8c007fe 0x9fffffffffc6003f

def z664 : W := mkw 0x2003020302060100 0x0100181018103008 0x800f000700060010 0x4400780038003000

def z665 : W := mkw 0x745a2f07150345a2 0x2ba2d17838a81a2d 0x58703f071801c7f2 0x12c381f838c00e3f

def z666 : W := mkw 0x2001000102074122 0x0900080008103a09 0x000000000007c000 0x4000000000003e00

def z667 : W := mkw 0x55ce673a55280481 0x72ae7339d2a94024 0x058f073807380001 0x002c7839c039c000

def z668 : W := mkw 0xf45b2f071fb7f5a2 0xafa2d97838fdbfad 0xfc7f3f071ffffff7 0xffe3f9f838ffffff

def z669 : W := mkw 0x0bfedab6c0000000 0x705ff6d5b6000000 0x83ffc0ffe0000018 0x041ffe07ff000000

def z670 : W := mkw 0x1500000014200000 0x00a8000000a10000 0x0580000007380001 0x002c00000039c000

def z671 : W := mkw 0x5f103ded1dea47e1 0x02f881ef68ef523f 0xfff03fff1fffc7f7 0xdfff81fff8fffe3f

def z672 : W := mkw 0x5ffeffbed5280481 0x72fff7fdf6a94024 0xdfffffffe7380019 0x0effffffff39c000

def z673 : W := mkw 0xffffffef1ffff7e3 0xbfffffff78ffffbf 0xffffffff1ffffff7 0xfffffffff8ffffff

def z674 : W := mkw 0x2087431a431c1408 0x01043a18d218e0a0 0xc78fc7ffe7380019 0x0e3c7e3fff39c000

def z675 : W := mkw 0x9f7898c5bce3eb64 0x9cfbc4c62de71f5b 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z676 : W := mkw 0x800000000880e064 0x0400000000440703 0x000000001801c0e2 0x1000000000c00e07

def z677 : W := mkw 0x2003034b034e0700 0x0100181a581a7038 0xe78f07ff07fe0715 0xcf3c783ff83ff038

def z678 : W := mkw 0x1ffefeb6c0000000 0x70fff7f5b6000000 0x987ff807e0000018 0x04c3ffc03f000000

def z679 : W := mkw 0x8b20800008a0a000 0x9459040000450500 0x0000000000000000 0x0000000000000000

def z680 : W := mkw 0x1548000014210000 0x98aa400000a10800 0x0000000000000000 0x0000000000000000

def z681 : W := mkw 0x40000000140140a2 0x0a00000000a00a05 0x000000001801c0e2 0x1000000000c00e07

def z682 : W := mkw 0x20010149235e1f08 0x0100080a491af0f8 0x678007f807fe3f05 0xeb3c003fc03ff1f8

def z683 : W := mkw 0x7f4b37ea1fed06c3 0x2bfa59bf50ff6836 0x7f8f3ff81ff807e7 0x9bfc79ffc0ffc03f

def z684 : W := mkw 0x95cd40001eb5b000 0x9cae6a0000f5ad80 0x258f00001ffff807 0xe12c780000ffffc0

def z685 : W := mkw 0xdf30bdec9de8e6e5 0x06f985ef64ef4737 0x7ff03ff81ff9c7e7 0x9bff81ffc0ffce3f

def z686 : W := mkw 0x7f5b2f071fa745a2 0x2bfad97838fd3a2d 0xffff3f071fffc7f7 0xdffff9f838fffe3f

def z687 : W := mkw 0x8a2090808880a044 0x0451048404440502 0x0000000000000000 0x0000000000000000

def z688 : W := mkw 0x540025481de806c1 0x02a0012a40ef4036 0x7c003f001ff807e7 0x9be001f800ffc03f

def z689 : W := mkw 0x8a2080000880a000 0x0451040000440500 0x187000001801c002 0x00c3800000c00e00

def z690 : W := mkw 0x00854148035c1600 0x00042a0a401ae0b0 0xe78fc7f807fe3f05 0xef3c7e3fc03ff1f8

def z691 : W := mkw 0xdfedc1481ffdb6c1 0x9eff6e0a40ffedb6 0xbfffc0001fffffe7 0xfdfffe0000ffffff

def z692 : W := mkw 0x0010080400000000 0x0000804020000000 0xd870380700000010 0x0ec381c038000000

def z693 : W := mkw 0x00123ef7e0424b64 0x600091f7bf02125b 0x40003fffe00007f8 0x120001ffff00003f

def z694 : W := mkw 0x0084415861581e08 0x0004220ac30ac0f0 0x6780c7f8e7f83f0d 0xab3c063fc73fc1f8

def z695 : W := mkw 0x60123fb7c10245a2 0x630091fdbe08122d 0x40003fffe00007f8 0x120001ffff00003f

def z696 : W := mkw 0x1f123eb6c0000000 0x60f891f5b6000000 0x5f803fffe0000018 0x0afc01ffff000000

def z697 : W := mkw 0x1fedc00016050000 0x18ff6e0000b02800 0xbfffc0001f07c007 0x4dfffe0000f83e00

def z698 : W := mkw 0x0a1018c508c24360 0x005080c62846121b 0xfa7038c718c7c7f6 0xdfd381c638c63e3f

def z699 : W := mkw 0x400001481de806c1 0x0200000a40ef4036 0x678007f81ff807e7 0x9b3c003fc0ffc03f

def z700 : W := mkw 0x0000004000400200 0x0000000200020010 0x620000c000c00704 0x8b10000600060038

def z701 : W := mkw 0x0010080400004020 0x0000804020000201 0x187038001801c0e2 0x10c381c000c00e07

def z702 : W := mkw 0x0000010801080400 0x0000000840084020 0x0580073807380001 0x002c0039c039c000

def z703 : W := mkw 0x1400000014000000 0x00a0000000a00000 0x3c0000001f000007 0x09e0000000f80000

def z704 : W := mkw 0xaba7c35b6bfebf08 0x955d3e1adb5ff5f8 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z705 : W := mkw 0x35cf431a573d1408 0x99ae7a18d2b9e8a0 0x058f073807380001 0x002c7839c039c000

def z706 : W := mkw 0x1ffcfca480000000 0x70ffe7e524000000 0x9ffff80000000000 0x0cffffc000000000

def z707 : W := mkw 0x1ffefeb6d4210000 0xf8fff7f5b6a10800 0xdfffffffe0000018 0x0effffffff000000

def z708 : W := mkw 0x0a86529240000000 0x0054329492000000 0xdf8fffffe0000018 0x0efc7fffff000000

def z709 : W := mkw 0xa00101492bfebf08 0x8500080a495ff5f8 0x2000000007fe3f05 0xe1000000003ff1f8

def z710 : W := mkw 0x8aa6c2124880a000 0x0455361092440500 0xffffc7fff8c7f81e 0xeffffe3fffc63fc0

def z711 : W := mkw 0x9fedc0000a94b000 0x14ff6e000054a580 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z712 : W := mkw 0x94cd40001eb5b000 0x8ca66a0000f5ad80 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z713 : W := mkw 0x545a2f06150144a2 0x2aa2d17830a80a25 0xfc7f3f071f01c7f7 0x1fe3f9f838f80e3f

def z714 : W := mkw 0x745b2f0737074da2 0x2ba2d97839b83a6d 0xfc7fff07ff07ffff 0x7fe3fff83ff83fff

def z715 : W := mkw 0x5f0035e81de806c1 0x02f801af40ef4036 0x5d803ff81f3807e3 0x12ec01ffc0f9c03f

def z716 : W := mkw 0x1ffefeb6c0000000 0x70fff7f5b6000000 0xfffffffff80007fe 0x1fffffffffc0003f

def z717 : W := mkw 0x0afefeb6c0000000 0x7057f7f5b6000000 0xda7fffffe0000018 0x0ed3ffffff000000

def z718 : W := mkw 0x5e0035c81dc806c0 0x02f001ae40ee4036 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z719 : W := mkw 0x2087435b635e1f08 0x01043a1adb1af0f8 0x478fc7ffe7f83f19 0xa23c7e3fff3fc1f8

def z720 : W := mkw 0xfe6bb7c2bfc5aec6 0x2ff35dbe15fe2d76 0x060fc7c0e7c03809 0xa0307e3e073e01c0

def z721 : W := mkw 0x9fedc0105eb5b000 0x9cff6e0082f5ad80 0xbfffc0f8fffff80f 0xedfffe07c7ffffc0

def z722 : W := mkw 0x1f8642125ca00000 0x00fc321092e50000 0xff8fc7fffff8001f 0x8ffc7e3fffffc000

def z723 : W := mkw 0x8a3098c5a8c2eb64 0x045184c62d46175b 0xb870f807f8c7fffe 0xf5c387c03fc63fff

def z724 : W := mkw 0x8a3098858882e120 0x045184c42c441709 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z725 : W := mkw 0x9feec2125ca1a000 0x9cff761092e50d00 0xdfffc7fff801c01a 0x0efffe3fffc00e00

def z726 : W := mkw 0x745b2f07170745a2 0x2ba2d97838b83a2d 0xffff3f071fffc7f7 0xdffff9f838fffe3f

def z727 : W := mkw 0xdf0035e81de8a6c1 0x06f801af40ef4536 0x7f803ff81fffffe7 0xfbfc01ffc0ffffff

def z728 : W := mkw 0x8b3098c5a8e2eb64 0x945984c62d47175b 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z729 : W := mkw 0x0bb6dab6c0000000 0x505db6d5b6000000 0xdfffffffe0000018 0x0effffffff000000

def z730 : W := mkw 0x00eec21240000000 0x1007761092000000 0xc7ffc7ffe0000018 0x0e3ffe3fff000000

def z731 : W := mkw 0x755b2f07172745a2 0x2baad97838b93a2d 0xfdff3f071f3fc7f7 0x5feff9f838f9fe3f

def z732 : W := mkw 0x3f79bdeda35e1f08 0x71fbcdef6d1af0f8 0x3870380007fe3f05 0xe1c381c0003ff1f8

def z733 : W := mkw 0x00123eb6c0000000 0x600091f5b6000000 0xc40f3fffe0000018 0x0e2079ffff000000

def z734 : W := mkw 0xdf20b5e89de8a6c5 0x06f905af44ef4536 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z735 : W := mkw 0x008676b240000000 0x000433b592000000 0xc78fffffe0000018 0x0e3c7fffff000000

def z736 : W := mkw 0x745a2f07150345a2 0x2ba2d17838a81a2d 0xdc7f3f071801c7f2 0x1ee3f9f838c00e3f

def z737 : W := mkw 0x5f0035e81de806c1 0x02f801af40ef4036 0x3d803f381ff807e7 0x91ec01f9c0ffc03f

def z738 : W := mkw 0x1fcd40001eb51000 0x08fe6a0000f5a880 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z739 : W := mkw 0x1ffefeb6c0000000 0x70fff7f5b6000000 0xffffffffe0c6381c 0xefffffffff0631c0

def z740 : W := mkw 0x745b2f37570745a2 0x6ba2d979bab83a2d 0xfc7f3f3f1f07c7f7 0x5fe3f9f9f8f83e3f

def z741 : W := mkw 0x1ffefeb6c0000000 0x70fff7f5b6000000 0x87ffc7ffe0000018 0x043ffe3fff000000

def z742 : W := mkw 0x745b2f07b7074da6 0x2ba2d9783db83a6d 0xfc7f3f07ff07c7ff 0x5fe3f9f83ff83e3f

def z743 : W := mkw 0x6ba5d1b1d70745a2 0x5b5d2e8d8eb83a2d 0x2380c0f8ff07c7ef 0x511c0607c7f83e3f

def z744 : W := mkw 0x80edc0000215b000 0x9c076e000010ad80 0xa07fc00007fff805 0xe503fe00003fffc0

def z745 : W := mkw 0x8ba4d0f0e8f0ba44 0xd45d2687874785d2 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z746 : W := mkw 0x6087435b635e5faa 0x03043a1adb1af2fd 0xe78fc7ffe7fe3ffd 0xff3c7e3fff3ff1ff

def z747 : W := mkw 0x008652b2c0000000 0x4004329596000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z748 : W := mkw 0x14feee16c0000000 0x70a7f770b6000000 0xdfffffffe0000018 0x0effffffff000000

def z749 : W := mkw 0x14fefeb6c0000000 0x70a7f7f5b6000000 0xdc7fffffe0000018 0x0ee3ffffff000000

def z750 : W := mkw 0x745b2f0f172f45a3 0x2ba2d97878b97a2d 0xfc7f3f071f3fc7f7 0x5fe3f9f838f9fe3f

def z751 : W := mkw 0x2b5b1aef0aef4363 0x295ad8d778577a1b 0x83ff00ff00ffc010 0xc41ff807f807fe00

def z752 : W := mkw 0x60122f4f214a4faa 0x2300917a790a527d 0x40003f07000007f0 0x120001f83800003f

def z753 : W := mkw 0x74592d05170745a2 0x2ba2c96828b83a2d 0xbc7f38001f07c7e7 0x5de3f9c000f83e3f

def z754 : W := mkw 0x345b2e0702074122 0x29a2d97038103a09 0xfc7f3f071807c7f6 0x5fe3f9f838c03e3f

def z755 : W := mkw 0x54dc6c5c74595aaa 0x2aa6e362e3a2cad5 0x1bf0f8f8f8f9f8ea 0xb0df87c7c7c7cfc7

def z756 : W := mkw 0x40123fffe14a4fe5 0x620091ffff0a527f 0x40003fffe00007f8 0x120001ffff00003f

def z757 : W := mkw 0x20854149235e1f08 0x01042a0a491af0f8 0x2380c00007fe3f05 0xe11c0600003ff1f8

def z758 : W := mkw 0x75cf673a573d1489 0x9bae7b39d2b9e8a4 0x058f073807380001 0x002c7839c039c000

def z759 : W := mkw 0x5ffefeb6c00040a2 0x72fff7f5b6000205 0xdfffffffe00000f8 0x1effffffff000007

def z760 : W := mkw 0x745b2f17d70745a2 0x6ba2d978beb83a2d 0xfc7f3f07ff07c7ff 0x5fe3f9f83ff83e3f

def z761 : W := mkw 0x600101493fff5feb 0x0b00080a49fffaff 0x200000001fffffe7 0xf100000000ffffff

def z762 : W := mkw 0x5f4835e81de906c3 0x2afa41af40ef4836 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z763 : W := mkw 0x0085400002141000 0x00042a000010a080 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z764 : W := mkw 0x345b0b0717074520 0x09a2d85838b83a29 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z765 : W := mkw 0x54592c05160741a2 0x2aa2c96028b03a0d 0xfc7f38071f07c7f7 0x5fe3f9c038f83e3f

def z766 : W := mkw 0xbf6a835b7debaf08 0x9dfb541adbef5d78 0x587007fff801c71a 0x02c3803fffc00e38

def z767 : W := mkw 0x80ffca17e217f924 0xfc07fe50bf10bfc9 0x807fc007e007f818 0x6403fe003f003fc0

def z768 : W := mkw 0x8a3098cda8caeb64 0x045184c66d46575b 0xfbf0f8fff8fffffe 0xffdf87c7ffc7ffff

def z769 : W := mkw 0xdf0035e81de9a6c1 0x8ef801af40ef4d36 0x7f803ff81ff9c7e7 0x9bfc01ffc0ffce3f

def z770 : W := mkw 0xdfedf4a01eb5b0c1 0x9eff6fa500f5ad86 0xfffffff81ffff8e7 0xffffffffc0ffffc7

def z771 : W := mkw 0x9fede4201eb5b000 0x9cff6f2100f5ad80 0xbfffc7381ffff807 0xedfffe39c0ffffc0

def z772 : W := mkw 0x60123fdfe14a4fee 0x230091feff0a527f 0x40003fffe00007f8 0x120001ffff00003f

def z773 : W := mkw 0x804900001eb5b000 0x8c02480000f5ad80 0xa07f00001ffff807 0xe503f80000ffffc0

def z774 : W := mkw 0x8a3098cda8eaeb65 0x045184c66d47575b 0xfa70f8c7f8fffffe 0xffd387c63fc7ffff

def z775 : W := mkw 0x74cf67125715148a 0x2ba67b3892b8a8a4 0x040f070007000001 0x0020783800380000

def z776 : W := mkw 0x9fedd0a01eb5b041 0x9cff6e8500f5ad82 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z777 : W := mkw 0x0ab6feb6c0000000 0x6055b7f5b6000000 0xdfffffffe0000018 0x0effffffff000000

def z778 : W := mkw 0xaab7db9ecb9cf46c 0x0555bedcf65ce7a3 0x1dff3f381f39c0e3 0x10eff9f9c0f9ce07

def z779 : W := mkw 0x1486661240000000 0x00a4333092000000 0xdf8fffffe0000018 0x0efc7fffff000000

def z780 : W := mkw 0x60123fffe14a4faa 0x630091ffff0a527d 0x40003fffe00007f8 0x120001ffff00003f

def z781 : W := mkw 0x8aa4d0d0e8c0aa44 0x5455268687460552 0x0200c0c0e0c03808 0xa0100606070601c0

def z782 : W := mkw 0x20130a0702064120 0x0100985038103209 0xf87f38071807c7f6 0x5fc3f9c038c03e3f

def z783 : W := mkw 0xa00101492bdebf08 0x0500080a495ef5f8 0x200000001fffff07 0xe100000000fffff8

def z784 : W := mkw 0x200101493ffe1f08 0x0100080a49fff0f8 0x200000001ffe3f07 0xe100000000fff1f8

def z785 : W := mkw 0x40fecb5edde806c1 0x7207f65af6ef4036 0xa07fc007fff807ff 0x9503fe003fffc03f

def z786 : W := mkw 0x5f4835e81de806c1 0x02fa41af40ef4036 0xffff3ff81ff807e7 0x9ffff9ffc0ffc03f

def z787 : W := mkw 0x95ce667368c2eb64 0x74ae73339b46175b 0x258f073818c7ffe6 0xf12c7839c0c63fff

def z788 : W := mkw 0x95cd40001eb5b000 0x9cae6a0000f5ad80 0xbdff00001ffff807 0xedeff80000ffffc0

def z789 : W := mkw 0x20010149235e1f08 0x0100080a491af0f8 0xa200c00007fe3f05 0xed100600003ff1f8

def z790 : W := mkw 0x9fede4001eb5b000 0x9cff6f2000f5ad80 0xffffff001ffff807 0xeffffff800ffffc0

def z791 : W := mkw 0x00966e1640000000 0x2004b370b2000000 0xc78fffffe0000018 0x0e3c7fffff000000

def z792 : W := mkw 0x9fedc0001eb5b000 0x9cff6e0000f5ad80 0x3dff00001ffff807 0xe1eff80000ffffc0

def z793 : W := mkw 0x1feef6b240000000 0x10ff77b592000000 0xdfffffffe0000018 0x0effffffff000000

def z794 : W := mkw 0x1f7abeb6c0000000 0x70fbd5f5b6000000 0xdc7f3fffe0000018 0x0ee3f9ffff000000

def z795 : W := mkw 0x00de4a1640000000 0x2006f250b2000000 0xc7ffc7ffe0000018 0x0e3ffe3fff000000

def z796 : W := mkw 0x7f8776b37eb619c9 0x03fc3bb59bf5b0ce 0x980ff807f80638fa 0x74c07fc03fc031c7

def z797 : W := mkw 0x95edc0001635b000 0x9caf6e0000b1ad80 0xa7ffc00007fff805 0xed3ffe00003fffc0

def z798 : W := mkw 0x6087435b635e1fc9 0x03043a1adb1af0fe 0xe78fc7ffe7fe3ffd 0xff3c7e3fff3ff1ff

def z799 : W := mkw 0x8bedc0001eb5b000 0x9c5f6e0000f5ad80 0xa3ffc0001ffff807 0xe51ffe0000ffffc0

def z800 : W := mkw 0xa0ffca176217f92a 0xbd07fe50bb10bfc9 0x807fc007e007f818 0x6403fe003f003fc0

def z801 : W := mkw 0xd530ad2db52aeda5 0x06a985696da9576d 0x85f0c73fe73ff819 0x642f8639ff39ffc0

def z802 : W := mkw 0x000011c801480640 0x0000008e400a4032 0x67803ff807f807e5 0x9b3c01ffc03fc03f

def z803 : W := mkw 0x95edc0001eb5b000 0x9caf6e0000f5ad80 0xa5ffc0001ffff807 0xe52ffe0000ffffc0

def z804 : W := mkw 0x9f78bca49ca1e064 0xfcfbc5e524e50f03 0x187038001801c0e2 0x10c381c000c00e07

def z805 : W := mkw 0x5f0025481de80680 0x02f8012a40ef4034 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z806 : W := mkw 0x2087431343161500 0x01043a189a18b0a8 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z807 : W := mkw 0x8ba6c21248b0b000 0x945d361092458580 0xc78fc7ffe0f83818 0xae3c7e3fff07c1c0

def z808 : W := mkw 0x1fa6f6b2c0000000 0x50fd37b596000000 0xdf8fffffe0000018 0x0efc7fffff000000

def z809 : W := mkw 0x2003034b234e0f00 0x0100181a591a7078 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z810 : W := mkw 0x00964a16c0000000 0x6004b250b6000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z811 : W := mkw 0x5f8676b25ca000c1 0x02fc33b592e50006 0xdf8ffffff80000fa 0x1efc7fffffc00007

def z812 : W := mkw 0x8aa4d0d0e8c0aa44 0x0455268687460552 0x0380c0f8e0c03808 0xa01c0607c70601c0

def z813 : W := mkw 0x1feed2b2c0000000 0x50ff769596000000 0xdfffc7ffe0000018 0x0efffe3fff000000

def z814 : W := mkw 0x8ba4d0d8e8f8ba4c 0x945d2686c747c5d2 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z815 : W := mkw 0x745b2f07170745a2 0x2ba2d97838b83a2d 0xfe7fff071fc7fff7 0xfff3fff838fe3fff

def z816 : W := mkw 0x5f4835e81de906c1 0x9afa41af40ef4836 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z817 : W := mkw 0x0aa6d292c0000000 0x0055369496000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z818 : W := mkw 0x20010149235e1f08 0x0100080a491af0f8 0x0000000007380701 0x000000000039c038

def z819 : W := mkw 0x540025481de806c1 0x02a0012a40ef4036 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z820 : W := mkw 0x1449000016151000 0x08a2480000b0a880 0xbc7f00001ffff807 0xede3f80000ffffc0

def z821 : W := mkw 0xc0edf5e8035db6c1 0x9e076faf401aedb6 0xc07ffff80007ffe0 0x7603ffffc0003fff

def z822 : W := mkw 0x15ce421240000000 0x10ae721092000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z823 : W := mkw 0x1ffefeb6c0004064 0x70fff7f5b6000203 0xdfffffffe00000f8 0x1effffffff000007

def z824 : W := mkw 0xebb6ef0709b2f5a2 0xb75db778384d97ad 0x4380ff0700f83ff0 0xb21c07f83807c1ff

def z825 : W := mkw 0x005a3eb6c0000000 0x6002d1f5b6000000 0xc07f3fffe0000018 0x0603f9ffff000000

def z826 : W := mkw 0x345b0a0716074122 0x29a2d85038b03a09 0xfc7f38071f07c7f7 0x5fe3f9c038f83e3f

def z827 : W := mkw 0x400035e81de806c1 0x020001af40ef4036 0x67803ff81ff807e7 0x9b3c01ffc0ffc03f

def z828 : W := mkw 0x9ffefeb6dca1a000 0xfcfff7f5b6e50d00 0xfffffffffff9c01f 0x8fffffffffffce00

def z829 : W := mkw 0xdfede4001eb5b082 0xbeff6f2000f5ad84 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z830 : W := mkw 0x8aa4d0c0a8d0ba44 0x94552686054685d2 0x0200c0c0e0c03808 0xa0100606070601c0

def z831 : W := mkw 0x60130b07170745a2 0x0b00985838b83a2d 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z832 : W := mkw 0x9f4900001eb5b000 0x8cfa480000f5ad80 0xbfff00001ffff807 0xedfff80000ffffc0

def z833 : W := mkw 0x745b2e07160741a2 0x2ba2d97038b03a0d 0xf87f38071807c7f6 0x5fc3f9c038c03e3f

def z834 : W := mkw 0x744b270217050482 0x2ba2593810b82824 0xfc7f3f001f07c7e7 0x5fe3f9f800f83e3f

def z835 : W := mkw 0x0086421240000000 0x0004321092000000 0xe78fc7ffe0c6381c 0xef3c7e3fff0631c0

def z836 : W := mkw 0x5f4835e81de906c1 0x0afa41af40ef4836 0x7ff03ff81ff9c7e7 0x9bff81ffc0ffce3f

def z837 : W := mkw 0xdfede4201eb5b081 0x9eff6f2100f5ad84 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z838 : W := mkw 0x145a3eb6c0000000 0x60a2d1f5b6000000 0x440f3fffe0000018 0x022079ffff000000

def z839 : W := mkw 0xa0ffca17c217f122 0xfd07fe50be10bf89 0x807fc007e007f818 0x6403fe003f003fc0

def z840 : W := mkw 0x1ffefeb6c8a00041 0x70fff7f5b6450002 0xdfffffffe0000018 0x0effffffff000000

def z841 : W := mkw 0x1ffefeb6c8a00000 0x70fff7f5b6450000 0xdfffffffe0f80018 0x8effffffff07c000

def z842 : W := mkw 0x20010149235f5f2a 0x0900080a491afaf9 0x2000000007ffff05 0xe1000000003ffff8

def z843 : W := mkw 0x1449000016050000 0x08a2480000b02800 0xfc7f38001f07c7e7 0x5fe3f9c000f83e3f

def z844 : W := mkw 0x15dd58c5b6775b64 0x98aeeac62db3badb 0x458f38c7e73807f9 0x122c79c63f39c03f

def z845 : W := mkw 0x8010084528c2eb64 0x040080422946175b 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z846 : W := mkw 0x0087425362561b00 0x00043a129b12b0d8 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z847 : W := mkw 0x74590905170745a2 0x0ba2c84828b83a2d 0xfc7f38071f07c7f7 0x5fe3f9c038f83e3f

def z848 : W := mkw 0xdf78bca49ca1e0e5 0x9efbc5e524e50f07 0x187038001801c0e2 0x10c381c000c00e07

def z849 : W := mkw 0x5ffefeb6d4010082 0x7afff7f5b6a00804 0xdfffffffe0000018 0x0effffffff000000

def z850 : W := mkw 0x745b2f07173755a2 0xaba2d97838b9baad 0xfc7f3f071f3fc7f7 0x5fe3f9f838f9fe3f

def z851 : W := mkw 0x8a30884528c2eb20 0x0451844229461759 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z852 : W := mkw 0x755b2f27170745a2 0x2baad97938b83a2d 0xfdff3f3f1f07c7f7 0x5feff9f9f8f83e3f

def z853 : W := mkw 0x745b2f07170745a2 0x2ba2d97838b83a2d 0xb87f38071f07c7f7 0x55c3f9c038f83e3f

def z854 : W := mkw 0x755b2f07172745a2 0xbbaad97838b93a2d 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z855 : W := mkw 0x20df4a174217512a 0x2906fa50ba10ba89 0x807f00070007c010 0x4403f80038003e00

def z856 : W := mkw 0x0086421240000000 0x0004321092000000 0x458f07ffe0000018 0x022c783fff000000

def z857 : W := mkw 0xdfedc0001eb5b0c1 0x9eff6e0000f5ad86 0xbfffc0001ffff8e7 0xfdfffe0000ffffc7

def z858 : W := mkw 0x8aa5c0001eb5b000 0x8c552e0000f5ad80 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z859 : W := mkw 0xa0ffca17e217f92c 0x9d07fe50bf10bfc9 0x807fc007e007f818 0x6403fe003f003fc0

def z860 : W := mkw 0x55cf673a573d1481 0xfaae7b39d2b9e8a4 0x058f073807380001 0x002c7839c039c000

def z861 : W := mkw 0x8a2090c128c2ab40 0x045104860946155a 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z862 : W := mkw 0x5f0035e8156806c1 0x02f801af40ab4036 0x5f803ff8073807e1 0x1afc01ffc039c03f

def z863 : W := mkw 0x75cf673a571d148a 0x7bae7b39d2b8e8a4 0x058f073807380001 0x002c7839c039c000

def z864 : W := mkw 0x60010149375e1f88 0x0300080a49baf0fc 0x200000001ffe3fe7 0xf100000000fff1ff

def z865 : W := mkw 0x5f0035e81de806c1 0x02f801af40ef4036 0xff80fffffff807ff 0x9ffc07ffffffc03f

def z866 : W := mkw 0x605b0b07170745a2 0x2b02d85838b83a2d 0xf87f38071f07c7f7 0x5fc3f9c038f83e3f

def z867 : W := mkw 0x1fde7eb640000000 0x20fef3f5b2000000 0xdfffffffe0000018 0x0effffffff000000

def z868 : W := mkw 0x00a6c212c0000000 0x5005361096000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z869 : W := mkw 0x20010149235e5f6c 0x0100080a491af2fb 0x2000000007fe3fe5 0xf1000000003ff1ff

def z870 : W := mkw 0x0086421240101000 0x0004321092008080 0xc78fc7ffe0f83818 0xae3c7e3fff07c1c0

def z871 : W := mkw 0x5f0025281da80481 0x02f8012940ed4024 0x7f803f381ff807e7 0x9bfc01f9c0ffc03f

def z872 : W := mkw 0x1ffefeb6dca00000 0x70fff7f5b6e50000 0xdffffffff800001a 0x0effffffffc00000

def z873 : W := mkw 0xdf0035e83de8aec5 0x06f801af41ef4576 0x7f803ff81ff83fe7 0xbbfc01ffc0ffc1ff

def z874 : W := mkw 0x1f967eb6c0000000 0x60fcb3f5b6000000 0xdf8fffffe0000018 0x0efc7fffff000000

def z875 : W := mkw 0x200101492bfe1f49 0x0100080a495ff0fa 0x2000000007fe3f05 0xe1000000003ff1f8

def z876 : W := mkw 0x14ce661240000000 0x20a6733092000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z877 : W := mkw 0x4a0011c81de806c1 0x0250008e40ef4036 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z878 : W := mkw 0xe00101493fdfffee 0x0f00080a49feffff 0x200000001fffffe7 0xf100000000ffffff

def z879 : W := mkw 0x94edc0001615b000 0x9ca76e0000b0ad80 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z880 : W := mkw 0x5f0035e8bde80ec5 0x02f801af45ef4076 0x7f803ff8fff807ef 0x9bfc01ffc7ffc03f

def z881 : W := mkw 0x0002021240000000 0x0000101092000000 0xc40f07ffe0000018 0x0e20783fff000000

def z882 : W := mkw 0x2087435a635c1e08 0x01043a1ad31ae0f0 0xc78fc7ffe7f83819 0xae3c7e3fff3fc1c0

def z883 : W := mkw 0x1ffefeb6c0000000 0x70fff7f5b6000000 0xfffffffff807c01e 0x4fffffffffc03e00

def z884 : W := mkw 0xdf20b5e8bde8aec5 0x06f905af45ef4576 0xfff0fff8ffffffef 0xffff87ffc7ffffff

def z885 : W := mkw 0x1ffefeb6c0000000 0x70fff7f5b6000000 0x5dff3fffe0000018 0x02eff9ffff000000

def z886 : W := mkw 0xdffefeb6dca0e0e5 0x76fff7f5b6e50707 0xdffffffff801c0fa 0x1effffffffc00e07

def z887 : W := mkw 0x745b2f07170745a2 0x2ba2d97838b83a2d 0x5c7f3f071f01c7f3 0x12e3f9f838f80e3f

def z888 : W := mkw 0x9fedc0001eb5b000 0x9cff6e0000f5ad80 0x87ffc00007fff801 0xe43ffe00003fffc0

def z889 : W := mkw 0xaa3199cdabdeff6c 0x05518cce6d5ef7fb 0x387038001fffffe7 0xf1c381c000ffffff

def z890 : W := mkw 0x8ba4d0f8e8e8aa45 0x545d2687c7474552 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z891 : W := mkw 0x15feee36c0000000 0x70aff771b6000000 0xc7ffc7ffe0000018 0x0e3ffe3fff000000

def z892 : W := mkw 0x9ffefeb6c000a000 0x74fff7f5b6000500 0xdfffffffe007f818 0x6effffffff003fc0

def z893 : W := mkw 0x74592d4d375f5faa 0x2ba2c96a69bafafd 0x387038001fffffe7 0xf1c381c000ffffff

def z894 : W := mkw 0x2087421362161908 0x01043a109b10b0c8 0xe78fc7ffe7fe381d 0xef3c7e3fff3ff1c0

def z895 : W := mkw 0xdffefeb6dc81e0e6 0x7efff7f5b6e40f07 0xdffffffff801c0fa 0x1effffffffc00e07

def z896 : W := mkw 0x9f6980001ea5a000 0x0cfb4c0000f52d00 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z897 : W := mkw 0x1ffefeb6c0101000 0x70fff7f5b6008080 0xdfffffffe0f83818 0xaeffffffff07c1c0

def z898 : W := mkw 0x8a309885a882e964 0x045184c42d44174b 0xf870f807f807fffe 0x7fc387c03fc03fff

def z899 : W := mkw 0x745b2f07170745a2 0x2ba2d97838b83a2d 0xffff3fff1f07c7f7 0x5ffff9fff8f83e3f

def z900 : W := mkw 0x80308845a8c2eb64 0x040184422d46175b 0xf870f807f8c7fffe 0xffc387c03fc63fff

def z901 : W := mkw 0x80a5c0000214b000 0x04052e000010a580 0xa7ffc00007fff805 0xed3ffe00003fffc0

def z902 : W := mkw 0x8bedc0000ab5b000 0x9c5f6e000055ad80 0xa7ffc00007fff805 0xed3ffe00003fffc0

def z903 : W := mkw 0x4b0035e81de806c1 0x025801af40ef4036 0x63803ff81ff807e7 0x931c01ffc0ffc03f

def z904 : W := mkw 0x5f0035e815480680 0x02f801af40aa4034 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z905 : W := mkw 0x9ffefeb6c010b000 0xf4fff7f5b6008580 0xdfffffffe0003818 0x2effffffff0001c0

def z906 : W := mkw 0xdf78bca49ca0e0e5 0x76fbc5e524e50707 0x187038001801c0e2 0x10c381c000c00e07

def z907 : W := mkw 0x0087435a435c1600 0x00043a1ad21ae0b0 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z908 : W := mkw 0x2087435b635e5f6c 0x01043a1adb1af2fb 0xe78fc7ffe7fe3ffd 0xff3c7e3fff3ff1ff

def z909 : W := mkw 0x545a2f07150245a0 0x22a2d17838a8122d 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z910 : W := mkw 0x15de6e3640000000 0x70aef371b2000000 0xdfffffffe0000018 0x0effffffff000000

def z911 : W := mkw 0x1e7abeb6c0000000 0x60f3d5f5b6000000 0xde7fffffe0000018 0x0ef3ffffff000000

def z912 : W := mkw 0x60123fffe14a4fed 0x030091ffff0a527f 0x40003fffe00007f8 0x120001ffff00003f

def z913 : W := mkw 0x1ffefeb6c0014022 0x78fff7f5b6000a01 0xdfffffffe001c018 0x0effffffff000e00

def z914 : W := mkw 0x8aa4d0c0a8d0ba44 0x04552686054685d2 0x0380c0c0e0f83808 0xa01c06060707c1c0

def z915 : W := mkw 0x60123fff614a4feb 0x230091fffb0a527f 0x40003fffe00007f8 0x120001ffff00003f

def z916 : W := mkw 0x540035e8154806c1 0x02a001af40aa4036 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z917 : W := mkw 0xa0ffca17e216f92c 0x7507fe50bf10b7c9 0x807fc007e007f818 0x6403fe003f003fc0

def z918 : W := mkw 0x9fedf4b0deb5b000 0xdcff6fa586f5ad80 0xfffffff8fffff80f 0xefffffffc7ffffc0

def z919 : W := mkw 0xe00101493fffbfc9 0x8f00080a49fffdfe 0x200000001fffffe7 0xf100000000ffffff

def z920 : W := mkw 0x1586663240000000 0x00ac333192000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z921 : W := mkw 0x5f0035e81de806c1 0x02f801af40ef4036 0xfff03ff81fffc7e7 0xdfff81ffc0fffe3f

def z922 : W := mkw 0x8ba4d0f8c8f8b241 0xd45d2687c647c592 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z923 : W := mkw 0x9fedf4a01eb5b000 0x9cff6fa500f5ad80 0xbffff8001ffff807 0xedffffc000ffffc0

def z924 : W := mkw 0x8ba4d0f868f8ba49 0x945d2687c347c5d2 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z925 : W := mkw 0x9ffefeb6dca1a000 0xfcfff7f5b6e50d00 0xfffffffff8c7f81e 0xefffffffffc63fc0

def z926 : W := mkw 0x1ffcfca480000000 0x10ffe7e524000000 0xdfffffffe0000018 0x0effffffff000000

def z927 : W := mkw 0x00965a96c0000000 0x0004b2d4b6000000 0xc78fffffe0000018 0x0e3c7fffff000000

def z928 : W := mkw 0x005a0a0700024120 0x2002d05038001209 0xf87f38071807c7f6 0x5fc3f9c038c03e3f

def z929 : W := mkw 0x0aa6c21240000000 0x0055361092000000 0xdfffc7ffe0000018 0x0efffe3fff000000

def z930 : W := mkw 0x744b270317070580 0x0ba2593818b8382c 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z931 : W := mkw 0x60010149374f4faa 0x0b00080a49ba7a7d 0x200000001f07c7e7 0x5100000000f83e3f

def z932 : W := mkw 0x8b3098e5a8c2eb64 0x545984c72d46175b 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z933 : W := mkw 0x8ab6da96c880e064 0x0455b6d4b6440703 0xdffffffff801c0fa 0x1effffffffc00e07

def z934 : W := mkw 0x5f20b5e89de806c1 0x02f905af44ef4036 0x7f80fff8fff807ef 0x9bfc07ffc7ffc03f

def z935 : W := mkw 0x0bb6feb6c0000000 0x705db7f5b6000000 0xc78fffffe0000018 0x0e3c7fffff000000

def z936 : W := mkw 0x0bfedab6c0000000 0x705ff6d5b6000000 0xc7ffc7ffe0000018 0x0e3ffe3fff000000

def z937 : W := mkw 0xdffefeb6dca1a0c1 0xfefff7f5b6e50d06 0xdffffffff801c0fa 0x1effffffffc00e07

def z938 : W := mkw 0x8aa4d0d0e8d0ba4c 0x04552686874685d2 0x0200c0c0e0c03808 0xa0100606070601c0

def z939 : W := mkw 0x60010149235e1fc9 0x0300080a491af0fe 0x2000000007fe3fe5 0xf1000000003ff1ff

def z940 : W := mkw 0x9fedd0801eb5b040 0x9cff6e8400f5ad82 0xbffff8001ffff8e7 0xfdffffc000ffffc7

def z941 : W := mkw 0x9ffefeb6dcb1b000 0xfcfff7f5b6e58d80 0xdffffffff8f9f81a 0xaeffffffffc7cfc0

def z942 : W := mkw 0x20010149235e1f08 0x0100080a491af0f8 0x2780000007fe3f05 0xe93c0000003ff1f8

def z943 : W := mkw 0x2087435b635e1f08 0x01043a1adb1af0f8 0x878fc7ffe7fe3819 0xe43c7e3fff3ff1c0

def z944 : W := mkw 0xdf20b5e81de8a6c1 0x96f905af40ef4536 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z945 : W := mkw 0x205b0b0703074522 0x2902d85838183a29 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z946 : W := mkw 0xaa2181492bdebf08 0x05510c0a495ef5f8 0xba70c0001fffff07 0xedd3860000fffff8

def z947 : W := mkw 0x74132f07170645a0 0x03a0997838b8322d 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z948 : W := mkw 0x1ffefeb6c8800000 0x70fff7f5b6440000 0xfffffffff8c0001e 0x8fffffffffc60000

def z949 : W := mkw 0x5f68b5e81de806c1 0x12fb45af40ef4036 0x7ff03ff81ff807e7 0x9bff81ffc0ffc03f

def z950 : W := mkw 0x8b3098e5a8c2eb64 0x045984c72d46175b 0xfbf0f8fff8c7fffe 0xffdf87c7ffc63fff

def z951 : W := mkw 0x550035e81de806c1 0x02a801af40ef4036 0x65803ff81ff807e7 0x932c01ffc0ffc03f

def z952 : W := mkw 0xa00101492bdebf4c 0x0500080a495ef5fa 0x2000000007fe3f05 0xe1000000003ff1f8

def z953 : W := mkw 0x4a0035e809c806c1 0x025001af404e4036 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z954 : W := mkw 0x20010149235e1f08 0x0100080a491af0f8 0x0000000000063f00 0x60000000000031f8

def z955 : W := mkw 0x550025681de806c1 0x02a8012b40ef4036 0x7d803f381ff807e7 0x9bec01f9c0ffc03f

def z956 : W := mkw 0x8b3098e5a8e2eb65 0x045984c72d47175b 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z957 : W := mkw 0x745b2f1f570f45aa 0x2ba2d978fab87a2d 0xfc7f3f3f1f07c7f7 0x5fe3f9f9f8f83e3f

def z958 : W := mkw 0x1fde7eb6c0000000 0x70fef3f5b6000000 0x5f8f3fffe0000018 0x0afc79ffff000000

def z959 : W := mkw 0xdf78bca49ca1a0c1 0xfefbc5e524e50d06 0x187038001801c0e2 0x10c381c000c00e07

def z960 : W := mkw 0x5f0035a81da804c1 0x02f801ad40ed4026 0x7d803f381f3807e7 0x1bec01f9c0f9c03f

def z961 : W := mkw 0x5f0035e81de806c1 0x02f801af40ef4036 0xff80fff81ffe3fe7 0xfffc07ffc0fff1ff

def z962 : W := mkw 0x145b2e0716074120 0x28a2d97038b03a09 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z963 : W := mkw 0x1ffefeb6d4200000 0x70fff7f5b6a10000 0xdfffffffe7380019 0x0effffffff39c000

def z964 : W := mkw 0x9ffefeb6c8b0b000 0xf4fff7f5b6458580 0xfffffffff8fff81e 0xefffffffffc7ffc0

def z965 : W := mkw 0x9ffefeb6c880a000 0x74fff7f5b6440500 0xdfffffffe0c03818 0xaeffffffff0601c0

def z966 : W := mkw 0x1f0011c81de80640 0x00f8008e40ef4032 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z967 : W := mkw 0x745b2f07171755a2 0x2ba2d97838b8baad 0xfc7f3f071ffffff7 0xffe3f9f838ffffff

def z968 : W := mkw 0x0b8652b240000000 0x005c329592000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z969 : W := mkw 0x745b2f07170745a2 0x2ba2d97838b83a2d 0xfe7fffc7ff07c7ff 0x5ff3fffe3ff83e3f

def z970 : W := mkw 0x5f0035a01da00480 0x02f801ad00ed0024 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z971 : W := mkw 0x80133eb6deb5b000 0xec0099f5b6f5ad80 0x60003ffffffff81f 0xe30001ffffffffc0

def z972 : W := mkw 0x1ffeee1640000000 0x30fff770b2000000 0xdfffffffe0000018 0x0effffffff000000

def z973 : W := mkw 0x550035e8156806c1 0x02a801af40ab4036 0x67803ff807f807e5 0x9b3c01ffc03fc03f

def z974 : W := mkw 0x00ce421240000000 0x7006721092000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z975 : W := mkw 0x745b2f1777074daa 0x2ba2d978bbb83a6d 0xfc7f3f07ff07c7ff 0x5fe3f9f83ff83e3f

def z976 : W := mkw 0x9ffefeb6c880a044 0x74fff7f5b6440502 0xdfffffffe0000018 0x0effffffff000000

def z977 : W := mkw 0x0000014801480600 0x0000000a400a4030 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z978 : W := mkw 0x9fedc0001eb5b000 0x9cff6e0000f5ad80 0xffffc0c7fffff81f 0xeffffe063fffffc0

def z979 : W := mkw 0x0011080502064120 0x0000884028103209 0xfc7f38071f07c7f7 0x5fe3f9c038f83e3f

def z980 : W := mkw 0x5ffefeb6dca140e3 0x7afff7f5b6e50a07 0xdffffffff801c0fa 0x1effffffffc00e07

def z981 : W := mkw 0x54592d04170544a2 0x2aa2c96820b82a25 0xfc7f3f001f07c7e7 0x5fe3f9f800f83e3f

def z982 : W := mkw 0x755b2f27172745a3 0x2baad97938b93a2d 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z983 : W := mkw 0x14de7eb6c0000000 0x60a6f3f5b6000000 0xdfffffffe0000018 0x0effffffff000000

def z984 : W := mkw 0x5ffefeb6dca000c1 0x72fff7f5b6e50006 0xfffffffffff800ff 0x9fffffffffffc007

def z985 : W := mkw 0xaba5c1492bfebf08 0x955d2e0a495ff5f8 0x2380c00007fe3f05 0xe11c0600003ff1f8

def z986 : W := mkw 0x8aedc0000a95b000 0x9c576e000054ad80 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z987 : W := mkw 0x15de7eb6c0000000 0x70aef3f5b6000000 0xddff3fffe0000018 0x0eeff9ffff000000

def z988 : W := mkw 0x1ffeda96c0000000 0x10fff6d4b6000000 0xdfffffffe0000018 0x0effffffff000000

def z989 : W := mkw 0xe00101493ffeffed 0x0700080a49fff7ff 0x200000001fffffe7 0xf100000000ffffff

def z990 : W := mkw 0x1ffeca16c0000000 0x70fff650b6000000 0xdfffc7ffe0000018 0x0efffe3fff000000

def z991 : W := mkw 0x8a309885a002e924 0x045184c42d001749 0xfa70f8c7f807fffe 0x7fd387c63fc03fff

def z992 : W := mkw 0x9eedc0001e95b000 0x0cf76e0000f4ad80 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z993 : W := mkw 0xdf20b5e81de8a6c1 0x06f905af40ef4536 0x7ff03ff81ff9c7e7 0x9bff81ffc0ffce3f

def z994 : W := mkw 0x745b2f2f170f45a3 0x2ba2d97978b87a2d 0xfc7f3f3f1f07c7f7 0x5fe3f9f9f8f83e3f

def z995 : W := mkw 0xdffefeb6dca1e0a2 0xfefff7f5b6e50f05 0xdffffffff801c0fa 0x1effffffffc00e07

def z996 : W := mkw 0x745b2f07170745a2 0x2ba2d97838b83a2d 0x3c7f3f001f07c7e7 0x51e3f9f800f83e3f

def z997 : W := mkw 0x20ffca17e217592a 0x7907fe50bf10bac9 0x807fc007e007f818 0x6403fe003f003fc0

def z998 : W := mkw 0x9fedc010deb5b000 0xdcff6e0086f5ad80 0xbfffc000fffff80f 0xedfffe0007ffffc0

def z999 : W := mkw 0x1458080500024120 0x00a2c04028001209 0xfc7f38071807c7f6 0x5fe3f9c038c03e3f

def z1000 : W := mkw 0x80308845a042eb24 0x040184422d021759 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z1001 : W := mkw 0xdfede4001eb5b080 0x9eff6f2000f5ad84 0xbffff8001ffff8e7 0xfdffffc000ffffc7

def z1002 : W := mkw 0x8aedc0001eb5b000 0x9c576e0000f5ad80 0xba7fc0001ffff807 0xedd3fe0000ffffc0

def z1003 : W := mkw 0x545b2f0617050480 0x2aa2d97830b82824 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z1004 : W := mkw 0x5500256815680681 0x02a8012b40ab4034 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z1005 : W := mkw 0x94edc0001eb5b000 0x9ca76e0000f5ad80 0xbc7fc0001ffff807 0xede3fe0000ffffc0

def z1006 : W := mkw 0x5f0035a815280481 0x02f801ad40a94024 0x7f803ff81f3807e7 0x1bfc01ffc0f9c03f

def z1007 : W := mkw 0xdf68b5e81de9a6c1 0x9efb45af40ef4d36 0xfff0fff81fffffe7 0xffff87ffc0ffffff

def z1008 : W := mkw 0x7f0135e93ffe1fc9 0x03f809af49fff0fe 0x380038001ffe3fe7 0xf1c001c000fff1ff

def z1009 : W := mkw 0x20974a17e216592c 0x0104ba50bf10b2c9 0x800fc007e0063818 0x64007e003f0031c0

def z1010 : W := mkw 0xbf6981493fffbf08 0x9dfb4c0a49fffdf8 0x387000001fffff07 0xe1c3800000fffff8

def z1011 : W := mkw 0x9fedd0a09eb5b000 0xdcff6e8504f5ad80 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z1012 : W := mkw 0x8ba4d0c0a8c0aa44 0x145d268605460552 0x0380c0c0e0c03808 0xa01c0606070601c0

def z1013 : W := mkw 0x75cf673a573d148b 0x2bae7b39d2b9e8a4 0x058f073807380001 0x002c7839c039c000

def z1014 : W := mkw 0x9ffefeb6c000e024 0x74fff7f5b6000701 0xdfffffffe001c018 0x0effffffff000e00

def z1015 : W := mkw 0xa00101493fffff6c 0x8d00080a49fffffb 0x200000001fffffe7 0xf100000000ffffff

def z1016 : W := mkw 0x00feca16c0000000 0x7007f650b6000000 0xc07fc7ffe0000018 0x0603fe3fff000000

def z1017 : W := mkw 0x605b2f07030745a2 0x2b02d97838183a2d 0xf87f3f071807c7f6 0x5fc3f9f838c03e3f

def z1018 : W := mkw 0x60010149235e5faa 0x0300080a491af2fd 0x2000000007fe3fe5 0xf1000000003ff1ff

def z1019 : W := mkw 0xdf78bca49ca1e0a2 0xfefbc5e524e50f05 0x187038001801c0e2 0x10c381c000c00e07

def z1020 : W := mkw 0x00967eb6c0000000 0x6004b3f5b6000000 0xc00fffffe0000018 0x06007fffff000000

def z1021 : W := mkw 0x20120b5f614a4f2a 0x2100905afb0a5279 0x400007ffe0000718 0x0200003fff000038

def z1022 : W := mkw 0x8ba4d0f8e8d8ba4c 0x545d2687c746c5d2 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z1023 : W := mkw 0x745b2f06170544a2 0x2ba2d97830b82a25 0x7c7f3f001f01c7e7 0x1be3f9f800f80e3f

def z1024 : W := mkw 0x1ffefeb6c0004020 0x70fff7f5b6000201 0xdffffffff801c0fa 0x1effffffffc00e07

def z1025 : W := mkw 0x1feef6b2c0000000 0x70ff77b596000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z1026 : W := mkw 0x4b0035e809e806c1 0x025801af404f4036 0x67803ff807f807e5 0x9b3c01ffc03fc03f

def z1027 : W := mkw 0x400035e8014806c1 0x020001af400a4036 0x45803ff8073807e1 0x122c01ffc039c03f

def z1028 : W := mkw 0x9fedc0001eb5b000 0x9cff6e0000f5ad80 0xfffff8001fffffe7 0xffffffc000ffffff

def z1029 : W := mkw 0x0086421240000000 0x0004321092000000 0xe78fc7ffe7f8001d 0x8f3c7e3fff3fc000

def z1030 : W := mkw 0x1f86421240000000 0x00fc321092000000 0xdf8fc7ffe0000018 0x0efc7e3fff000000

def z1031 : W := mkw 0x0186423240000000 0x500c321192000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z1032 : W := mkw 0x0bfefeb6c0000000 0x705ff7f5b6000000 0xc3ffffffe0000018 0x061fffffff000000

def z1033 : W := mkw 0x9ffefeb6dca1e064 0xfcfff7f5b6e50f03 0xdffffffff801c0fa 0x1effffffffc00e07

def z1034 : W := mkw 0x345b2f0703064520 0x21a2d97838183229 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z1035 : W := mkw 0x9fedc0305eb5b000 0xdcff6e0182f5ad80 0xbfffc0381ffff807 0xedfffe01c0ffffc0

def z1036 : W := mkw 0xe00101493fefefe7 0x0f00080a49ff7f7f 0x200000001fffffe7 0xf100000000ffffff

def z1037 : W := mkw 0x755b2f27170745a2 0x7baad97938b83a2d 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z1038 : W := mkw 0x1ffefeb6c0000000 0x70fff7f5b6000000 0x478fffffe0000018 0x023c7fffff000000

def z1039 : W := mkw 0x9fecc0001ca0a000 0x14ff660000e50500 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z1040 : W := mkw 0xdf78bca49ca1e0e7 0x2efbc5e524e50f07 0x187038001801c0e2 0x10c381c000c00e07

def z1041 : W := mkw 0x9e6980001eb5b000 0x8cf34c0000f5ad80 0xbe7fc0001ffff807 0xedf3fe0000ffffc0

def z1042 : W := mkw 0x8ba5c0000ab4b000 0x945d2e000055a580 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z1043 : W := mkw 0x00cd400002151000 0x08066a000010a880 0xa7ffc00007fff805 0xed3ffe00003fffc0

def z1044 : W := mkw 0x0086421240000000 0x0004321092000000 0xc00fc7ffe0000018 0x06007e3fff000000

def z1045 : W := mkw 0x745b2f0737175daa 0x2ba2d97839b8baed 0xfc7f3f071f07fff7 0x7fe3f9f838f83fff

def z1046 : W := mkw 0x9fede4201eb5b000 0xfcff6f2100f5ad80 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z1047 : W := mkw 0x1fce76b240000000 0x70fe73b592000000 0xdf8fffffe0000018 0x0efc7fffff000000

def z1048 : W := mkw 0x8a3098eda8caeb65 0x045184c76d46575b 0xfa70f8fff8c7fffe 0xffd387c7ffc63fff

def z1049 : W := mkw 0x20123fffe14a4f6c 0x610091ffff0a527b 0x40003fffe00007f8 0x120001ffff00003f

def z1050 : W := mkw 0x9fa5c0001eb4b000 0x04fd2e0000f5a580 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z1051 : W := mkw 0x5500252815280481 0x02a8012940a94024 0x45803f38073807e1 0x122c01f9c039c03f

def z1052 : W := mkw 0xa0ffca17e217f92e 0x2d07fe50bf10bfc9 0x807fc007e007f818 0x6403fe003f003fc0

def z1053 : W := mkw 0x00964a1640000000 0x0004b250b2000000 0xdfffffffe0000018 0x0effffffff000000

def z1054 : W := mkw 0x745b2f0f171f55aa 0x2ba2d97878b8faad 0xfc7f3f071f3fc7f7 0x5fe3f9f838f9fe3f

def z1055 : W := mkw 0x5400250815080480 0x02a0012840a84024 0x7d803f381f3807e7 0x1bec01f9c0f9c03f

def z1056 : W := mkw 0x2087435b635e1f08 0x01043a1adb1af0f8 0xff8ffffffffe3fff 0xfffc7ffffffff1ff

def z1057 : W := mkw 0x8ba4d0e8a8f8ba45 0x945d26874547c5d2 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z1058 : W := mkw 0x20120b5f614a4f28 0x0100905afb0a5279 0x40003fffe00007f8 0x120001ffff00003f

def z1059 : W := mkw 0x75cf673257351482 0xfbae7b3992b9a8a4 0x058f073807380001 0x002c7839c039c000

def z1060 : W := mkw 0x00854149235e1f00 0x00042a0a491af0f8 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z1061 : W := mkw 0x0a3098c5a0424b20 0x005184c62d021259 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z1062 : W := mkw 0x1ffefeb6c0000000 0x70fff7f5b6000000 0xffffffffe7f8001d 0x8fffffffff3fc000

def z1063 : W := mkw 0x1ffefeb6c0301000 0xf0fff7f5b6018080 0xdfffffffe0380018 0x0effffffff01c000

def z1064 : W := mkw 0x1f7abea680000000 0x20fbd5f534000000 0xdfffffffe0000018 0x0effffffff000000

def z1065 : W := mkw 0x15fefeb6c0000000 0x70aff7f5b6000000 0xc5ffffffe0000018 0x062fffffff000000

def z1066 : W := mkw 0x54592d05170745a0 0x0aa2c96828b83a2d 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z1067 : W := mkw 0x20010149235e5f28 0x0100080a491af2f9 0x200000001fffffe7 0xf100000000ffffff

def z1068 : W := mkw 0x15ce663240000000 0x70ae733192000000 0x458f07ffe0000018 0x022c783fff000000

def z1069 : W := mkw 0x5f0035e81de806c1 0x02f801af40ef4036 0x47803ff807f807e1 0x923c01ffc03fc03f

def z1070 : W := mkw 0x9ffefeb6c001a000 0xfcfff7f5b6000d00 0xdfffffffe001c018 0x0effffffff000e00

def z1071 : W := mkw 0x0b0011e809e80641 0x0058008f404f4032 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z1072 : W := mkw 0x00120a0700024120 0x0000905038001209 0xfc7f3f071807c7f6 0x5fe3f9f838c03e3f

def z1073 : W := mkw 0x803098c5a042eb64 0x040184c62d02175b 0xf870f8c7f807fffe 0x7fc387c63fc03fff

def z1074 : W := mkw 0x9ffefeb6c880e064 0x74fff7f5b6440703 0xfffffffff8c7f8fe 0xffffffffffc63fc7

def z1075 : W := mkw 0x9fedc0001eb5b000 0x9cff6e0000f5ad80 0xffffc7f81ffff807 0xeffffe3fc0ffffc0

def z1076 : W := mkw 0x5ffefeb6d4000080 0x72fff7f5b6a00004 0xdffffffff80000fa 0x1effffffffc00007

def z1077 : W := mkw 0x001018c5a0424b64 0x000080c62d02125b 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z1078 : W := mkw 0x9ffefeb6c8a0a000 0xf4fff7f5b6450500 0xdfffffffe0000018 0x0effffffff000000

def z1079 : W := mkw 0x9fedd0809eb5b000 0x9cff6e8404f5ad80 0xbfffc0c0fffff80f 0xedfffe0607ffffc0

def z1080 : W := mkw 0x1ffefeb6c0000000 0x70fff7f5b6000000 0xd87fffffe0000018 0x06c3ffffff000000

def z1081 : W := mkw 0x0010080520024920 0x0000804029001249 0xf870f807f807fffe 0x7fc387c03fc03fff

def z1082 : W := mkw 0x5f0035e83de80ec1 0x02f801af41ef4076 0x7f80fff8fff83fef 0xbbfc07ffc7ffc1ff

def z1083 : W := mkw 0xc00101493fffffe5 0x8e00080a49ffffff 0x200000001fffffe7 0xf100000000ffffff

def z1084 : W := mkw 0x60010149377e1f89 0x0300080a49bbf0fc 0x2000000007fe3f05 0xe1000000003ff1f8

def z1085 : W := mkw 0x20010149375f1f08 0x0900080a49baf8f8 0x200000001fffff07 0xe100000000fffff8

def z1086 : W := mkw 0x54de6e16540140a2 0x2aa6f370b2a00a05 0xdffffffff801c0fa 0x1effffffffc00e07

def z1087 : W := mkw 0x0086663240000000 0x6004333192000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z1088 : W := mkw 0x9fedc0001eb5b000 0x9cff6e0000f5ad80 0xb87fc0001ffff807 0xe5c3fe0000ffffc0

def z1089 : W := mkw 0x9f6980001eb5b000 0x9cfb4c0000f5ad80 0xbc7f00001ffff807 0xede3f80000ffffc0

def z1090 : W := mkw 0x745b2f17570745a2 0x2ba2d978bab83a2d 0xfc7f3fffff07c7ff 0x5fe3f9fffff83e3f

def z1091 : W := mkw 0x745b2f0f170f45a2 0x2ba2d97878b87a2d 0xfdff3f3f1f3fc7f7 0x5feff9f9f8f9fe3f

def z1092 : W := mkw 0x745b2f07170745a2 0x2ba2d97838b83a2d 0xd87f3f071807c7f2 0x56c3f9f838c03e3f

def z1093 : W := mkw 0x0ba6c21240000000 0x105d361092000000 0xc78fc7ffe0000018 0x0e3c7e3fff000000

def z1094 : W := mkw 0x1fb6feb6c0000000 0x00fdb7f5b6000000 0xdfffffffe0000018 0x0effffffff000000

def z1095 : W := mkw 0x1ffefeb6d4000000 0x70fff7f5b6a00000 0xffffffffff00001f 0x0ffffffffff80000

def z1096 : W := mkw 0x20120b5fe14a4f2c 0x0100905aff0a5279 0x400007ffe0000718 0x0200003fff000038

def z1097 : W := mkw 0x2087435b635f5f2a 0x09043a1adb1afaf9 0xe78fc7ffe7ffff1d 0xef3c7e3fff3ffff8

def z1098 : W := mkw 0x745a2f07010245a2 0x23a2d1783808122d 0xfc7f3f071807c7f6 0x5fe3f9f838c03e3f

def z1099 : W := mkw 0x9fedc0000215b000 0x9cff6e000010ad80 0xbfffc00007fff805 0xedfffe00003fffc0

def z1100 : W := mkw 0xe00101493fffffaa 0x8f00080a49fffffd 0x200000001fffffe7 0xf100000000ffffff

def z1101 : W := mkw 0x20974a176216592a 0x2104ba50bb10b2c9 0x800fc007e0063818 0x64007e003f0031c0

def z1102 : W := mkw 0x60010149375f1f8a 0x0b00080a49baf8fc 0x2000000007fe3f05 0xe1000000003ff1f8

def z1103 : W := mkw 0x20010149377f1f08 0x8900080a49bbf8f8 0x2000000007fe3f05 0xe1000000003ff1f8

def z1104 : W := mkw 0x1ffefeb6c8800040 0x70fff7f5b6440002 0xdffffffff80000fa 0x1effffffffc00007

def z1105 : W := mkw 0x550035e8156806c1 0x02a801af40ab4036 0x7d803ff81f3807e7 0x1bec01ffc0f9c03f

def z1106 : W := mkw 0x8a3098c5a8c2eb64 0x045184c62d46175b 0xfff0fffff8c7fffe 0xffff87ffffc63fff

def z1107 : W := mkw 0x545a2e07140341a2 0x2aa2d17038a01a0d 0xfc7f3f071807c7f6 0x5fe3f9f838c03e3f

def z1108 : W := mkw 0x8a3098c488c0a240 0x045184c624460512 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z1109 : W := mkw 0x00de7eb6c0000000 0x7006f3f5b6000000 0x400f3fffe0000018 0x020079ffff000000

def z1110 : W := mkw 0x4000254801480680 0x0200012a400a4034 0x67803ff807f807e5 0x9b3c01ffc03fc03f

def z1111 : W := mkw 0xa0010149235eff2c 0x0500080a491af7f9 0x2000000007ffff05 0xe1000000003ffff8

def z1112 : W := mkw 0x5f0035e8014806c1 0x02f801af400a4036 0x7f803ff807f807e5 0x9bfc01ffc03fc03f

def z1113 : W := mkw 0x60132f07030645a2 0x230099783818322d 0xfc7f3f071f07c7f7 0x5fe3f9f838f83e3f

def z1114 : W := mkw 0x9fedd0a01eb5b000 0x9cff6e8500f5ad80 0xbfffc0f81ffff807 0xedfffe07c0ffffc0

def z1115 : W := mkw 0x0086435b614a0f00 0x0004321adb0a5078 0xe78fc7ffe7fe3f1d 0xef3c7e3fff3ff1f8

def z1116 : W := mkw 0x75cf671a573d148a 0xbbae7b38d2b9e8a4 0x058f073807380001 0x002c7839c039c000

def z1117 : W := mkw 0x145a2e1640000000 0x20a2d170b2000000 0xdc7f3fffe0000018 0x0ee3f9ffff000000

def z1118 : W := mkw 0x8ba4d0c008f0b240 0x945d268600478592 0x0380c0c000f83800 0xa01c06060007c1c0

def z1119 : W := mkw 0x9ffefeb6dca0a000 0x74fff7f5b6e50500 0xfffffffffffff81f 0xefffffffffffffc0

def z1120 : W := mkw 0x5f4835e81de806c1 0x72fa41af40ef4036 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z1121 : W := mkw 0x3f0101493ffe1f08 0x01f8080a49fff0f8 0x3f8000001ffe3f07 0xe9fc000000fff1f8

def z1122 : W := mkw 0x20010149234e0f08 0x0100080a491a7078 0x2000000007060705 0x4100000000383038

def z1123 : W := mkw 0x2087435b635e1f08 0x01043a1adb1af0f8 0xffffc7ffffffff1f 0xeffffe3ffffffff8

def z1124 : W := mkw 0x9fedd0801eb5b000 0x9cff6e8400f5ad80 0xfffff8c01ffff807 0xefffffc600ffffc0

def z1125 : W := mkw 0x14ce421240000000 0x00a6721092000000 0xdfffc7ffe0000018 0x0efffe3fff000000

def z1126 : W := mkw 0x0086435a61581e08 0x0004321ad30ac0f0 0xe78fc7ffe7f83f1d 0xaf3c7e3fff3fc1f8

def z1127 : W := mkw 0x0087425a625c1a08 0x00043a12d312e0d0 0xe78fc7ffe7fe381d 0xef3c7e3fff3ff1c0

def z1128 : W := mkw 0x2087431a431c1408 0x01043a18d218e0a0 0xe78fc7ffe7fe381d 0xef3c7e3fff3ff1c0

def z1129 : W := mkw 0x1f0035e809c80640 0x00f801af404e4032 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z1130 : W := mkw 0x80edc0001eb5b000 0x9c076e0000f5ad80 0xa7ffc0001ffff807 0xed3ffe0000ffffc0

def z1131 : W := mkw 0x15de7eb6c0000000 0x70aef3f5b6000000 0xc78fffffe0000018 0x0e3c7fffff000000

def z1132 : W := mkw 0x9ffefeb6dcb0b000 0xf4fff7f5b6e58580 0xfffffffffff8381f 0xafffffffffffc1c0

def z1133 : W := mkw 0x200101492bde1f48 0x0100080a495ef0fa 0x200000001ffe3fe7 0xf100000000fff1ff

def z1134 : W := mkw 0x1feee63240000000 0x70ff773192000000 0xdfffc7ffe0000018 0x0efffe3fff000000

def z1135 : W := mkw 0x8a3098c5a8c2eb64 0x045184c62d46175b 0xfff0f8c7ffffffff 0xffff87c63fffffff

def z1136 : W := mkw 0x5f20b5e81de806c1 0x02f905af40ef4036 0xfff0fff81ff807e7 0x9fff87ffc0ffc03f

def z1137 : W := mkw 0x0afeda96c0000000 0x7057f6d4b6000000 0xdfffffffe0000018 0x0effffffff000000

def z1138 : W := mkw 0x00b6ca16c0000000 0x0005b650b6000000 0xc7ffc7ffe0000018 0x0e3ffe3fff000000

def z1139 : W := mkw 0x9ffefeb6c880a000 0x74fff7f5b6440500 0xdffffffff801c01a 0x0effffffffc00e00

def z1140 : W := mkw 0x1f5a3eb6c0000000 0x60fad1f5b6000000 0xdfff3fffe0000018 0x0efff9ffff000000

def z1141 : W := mkw 0x60123fefa14a4fe7 0x230091ff7d0a527f 0x40003fffe00007f8 0x120001ffff00003f

def z1142 : W := mkw 0x0059080502074120 0x0802c84028103a09 0xf87f38071807c7f6 0x5fc3f9c038c03e3f

def z1143 : W := mkw 0x74492501170745a2 0x0ba2492808b83a2d 0xfc7f3f001f07c7e7 0x5fe3f9f800f83e3f

def z1144 : W := mkw 0x1fedc00016151000 0x18ff6e0000b0a880 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z1145 : W := mkw 0x8a3098c5a8c2eb64 0x045184c62d46175b 0xd870f8c7f807fffa 0x76c387c63fc03fff

def z1146 : W := mkw 0x5ffefeb6c00000c1 0x72fff7f5b6000006 0xdfffffffe00000f8 0x1effffffff000007

def z1147 : W := mkw 0x2087435b635e5f28 0x01043a1adb1af2f9 0xe78fc7ffffffffff 0xff3c7e3fffffffff

def z1148 : W := mkw 0x20974a1762165928 0x0104ba50bb10b2c9 0x807fc007e007f818 0x6403fe003f003fc0

def z1149 : W := mkw 0xdf20b5e81de8a6c1 0x06f905af40ef4536 0x7f80fff81ff83fe7 0xbbfc07ffc0ffc1ff

def z1150 : W := mkw 0x1ffefeb6d4010000 0x78fff7f5b6a00800 0xdffffffff801c01a 0x0effffffffc00e00

def z1151 : W := mkw 0x1f0034e01ce00240 0x00f801a700e70012 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z1152 : W := mkw 0x15cd400016351000 0x98ae6a0000b1a880 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z1153 : W := mkw 0x8b3098c5a8e2eb64 0x045984c62d47175b 0xfbf0f8c7f8fffffe 0xffdf87c63fc7ffff

def z1154 : W := mkw 0x1efefe96c0000000 0x20f7f7f4b6000000 0xdfffffffe0000018 0x0effffffff000000

def z1155 : W := mkw 0xa0010149235fbf08 0x8d00080a491afdf8 0x2000000007ffff05 0xe1000000003ffff8

def z1156 : W := mkw 0x8ba4d0f8e8f8ba4d 0x045d2687c747c5d2 0x0380c0f8e0f83808 0xa01c0607c707c1c0

def z1157 : W := mkw 0x5ffefeb6d4200081 0x72fff7f5b6a10004 0xdfffffffe0000018 0x0effffffff000000

def z1158 : W := mkw 0x00fefeb6c0000000 0x7007f7f5b6000000 0xc7ffffffe0000018 0x0e3fffffff000000

def z1159 : W := mkw 0x9fedd0809eb5b044 0x9cff6e8404f5ad82 0xbfffc0001ffff807 0xedfffe0000ffffc0

def z1160 : W := mkw 0x5f20b5e89de806c1 0x52f905af44ef4036 0x7f803ff81ff807e7 0x9bfc01ffc0ffc03f

def z1161 : W := mkw 0x0a1018c528c24b60 0x005080c62946125b 0xfa70f8c7f8c7fffe 0xffd387c63fc63fff

def z1162 : W := mkw 0x00967eb6c0000000 0x6004b3f5b6000000 0x458f3fffe0000018 0x022c79ffff000000

def z1163 : W := mkw 0x8a308805a882e924 0x045184402d441749 0xfa70f807f8c7fffe 0xffd387c03fc63fff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6])],[(0,[z7,z8,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z10,z5,z6]),(0,[z11,z9,z0,z1,z3,z5,z6]),(0,[z12,z9,z13,z1,z3,z5,z6])],[(0,[z7,z14,z0,z1,z3,z5,z6]),(0,[z15,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z16,z6])],[(0,[z9,z0,z1,z3,z17,z5,z6]),(0,[z9,z0,z18,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z19]),(0,[z20,z9,z0,z1,z3,z5,z6]),(0,[z21,z9,z0,z1,z3,z5,z6]),(1,[z22,z9,z23,z0,z5,z6]),(0,[z22,z9,z23,z0,z1,z5,z6])],[(0,[z7,z24,z0,z1,z3,z5,z6]),(0,[z9,z0,z25,z1,z3,z5,z6]),(0,[z9,z1,z3,z26,z5,z6,z27]),(0,[z9,z0,z28,z1,z3,z5,z6])],[(0,[z9,z29,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z30,z6]),(0,[z9,z0,z1,z3,z5,z31,z6])],[(0,[z7,z0,z1,z3,z5,z6,z32]),(0,[z7,z33,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z34,z5,z6]),(0,[z35,z9,z0,z1,z3,z5,z6]),(0,[z36,z9,z0,z1,z3,z5,z6]),(0,[z9,z37,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z38,z5,z6]),(0,[z9,z0,z39,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z40,z5,z6]),(1,[z41,z0,z1,z3,z5,z6]),(0,[z9,z0,z3,z5,z6,z42,z43])]],
   [[(0,[z44,z7,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z45,z3,z5,z6]),(0,[z46,z9,z0,z1,z3,z5,z6])],[(0,[z47,z7,z0,z1,z3,z5,z6]),(0,[z9,z0,z48,z1,z3,z5,z6]),(0,[z9,z0,z49,z1,z3,z5,z6]),(0,[z50,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z51,z5,z6]),(1,[z9,z52,z53,z3,z5,z6]),(0,[z9,z52,z0,z3,z54,z5,z6]),(0,[z9,z55,z0,z1,z3,z5,z6])],[(0,[z56,z9,z0,z1,z3,z5,z6]),(0,[z57,z58,z0,z1,z3,z5,z6]),(0,[z11,z9,z52,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z59])],[(0,[z9,z0,z1,z3,z60,z5,z6]),(0,[z61,z0,z1,z62,z3,z5,z6])],[(0,[z7,z0,z1,z63,z3,z5,z6]),(0,[z58,z0,z1,z3,z38,z5,z6]),(0,[z9,z64,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z65,z6]),(0,[z11,z9,z0,z3,z66,z5,z6]),(1,[z9,z0,z67,z3,z5,z6]),(0,[z9,z68,z0,z1,z3,z5,z6])],[(0,[z69,z7,z0,z1,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z6,z70]),(0,[z9,z0,z1,z71,z3,z5,z6]),(0,[z72,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z73,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z42]),(0,[z9,z0,z1,z74,z3,z5,z6])],[(0,[z75,z9,z0,z1,z3,z5,z6]),(0,[z76,z58,z0,z1,z3,z5,z6]),(0,[z58,z0,z1,z3,z5,z6,z27]),(0,[z77,z9,z0,z1,z3,z5,z6]),(1,[z57,z0,z1,z78,z5,z6]),(0,[z79,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z80,z5,z6]),(0,[z9,z0,z1,z3,z5,z81,z6]),(0,[z82,z9,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z6,z83]),(0,[z9,z0,z1,z3,z5,z6,z84]),(0,[z9,z0,z1,z63,z3,z54,z6])]],
   [[(0,[z9,z9,z0,z1,z3,z5,z6]),(1,[z9,z0,z85,z3,z86,z5]),(0,[z9,z0,z1,z3,z87,z5,z6])],[(0,[z58,z0,z1,z63,z3,z5,z6]),(0,[z88,z9,z0,z1,z3,z5,z6]),(0,[z89,z0,z1,z3,z5,z6,z83]),(0,[z9,z0,z90,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z91,z5,z6]),(1,[z9,z0,z3,z5,z6,z92])],[(0,[z9,z0,z93,z1,z3,z5,z6]),(0,[z9,z0,z94,z3,z5,z6,z43]),(0,[z9,z0,z1,z3,z86,z5,z6]),(0,[z95,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z0,z1,z3,z5,z6]),(0,[z96,z9,z1,z3,z5,z6,z97]),(0,[z9,z0,z1,z63,z3,z6,z70]),(0,[z9,z0,z1,z98,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z99])],[(1,[z9,z0,z1,z3,z5,z6]),(0,[z100,z9,z0,z1,z3,z5,z6]),(0,[z9,z101,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z102]),(0,[z103,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z104,z3,z5,z6]),(0,[z9,z0,z1,z105,z3,z5,z6])],[(0,[z7,z0,z1,z62,z3,z5,z6]),(0,[z106,z57,z9,z0,z1,z5,z6]),(0,[z9,z0,z1,z3,z107,z5,z6]),(0,[z9,z108,z0,z1,z3,z5,z43])],[(0,[z9,z0,z1,z109,z3,z5,z6]),(0,[z9,z0,z110,z1,z3,z5,z6])],[(0,[z100,z9,z0,z1,z3,z5,z111])]],
   [[(0,[z7,z0,z94,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z112,z6]),(0,[z57,z9,z0,z1,z113,z5,z6]),(0,[z9,z0,z1,z114,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z115]),(1,[z9,z0,z1,z5,z116,z6])],[(0,[z0,z1,z117,z3,z66,z5,z6]),(1,[z9,z13,z1,z4,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z118])],[(0,[z58,z0,z1,z62,z3,z5,z6]),(0,[z9,z0,z1,z3,z119,z5,z6]),(0,[z120,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z121,z6])],[(1,[z7,z1,z3,z5,z122,z6]),(0,[z9,z0,z1,z3,z5,z6,z123]),(0,[z9,z0,z1,z3,z124,z5,z6]),(0,[z9,z0,z94,z1,z3,z54,z6]),(1,[z9,z0,z125,z1,z5,z6])],[(0,[z126,z9,z0,z1,z3,z5,z6])],[(0,[z58,z0,z94,z1,z3,z5,z6]),(1,[z9,z127,z0,z1,z3,z5]),(0,[z9,z0,z1,z3,z5,z6,z128])],[(0,[z9,z0,z1,z3,z5,z6,z129]),(0,[z9,z0,z1,z130,z3,z5,z6]),(0,[z9,z0,z1,z3,z131,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z132]),(0,[z9,z0,z1,z3,z133,z5,z6]),(0,[z9,z134,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z135,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z136]),(0,[z9,z137,z0,z1,z3,z5,z6]),(0,[z138,z9,z0,z1,z3,z5,z6])],[(0,[z7,z82,z0,z1,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z6,z97]),(0,[z7,z0,z1,z3,z139,z5,z6]),(0,[z0,z1,z3,z5,z6,z83,z97]),(0,[z9,z0,z1,z3,z5,z140,z6]),(0,[z106,z9,z0,z1,z3,z6,z42])]],
   [[(0,[z69,z9,z0,z1,z3,z5,z6]),(0,[z8,z58,z0,z1,z3,z5,z6]),(0,[z141,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z5,z6,z142]),(1,[z143,z9,z0,z1,z5,z6])],[(0,[z9,z0,z144,z1,z3,z5,z6]),(0,[z9,z0,z145,z1,z3,z5,z6]),(0,[z9,z0,z1,z146,z3,z5,z6]),(0,[z147,z9,z0,z1,z3,z5,z6]),(0,[z148,z9,z0,z1,z3,z5,z6]),(0,[z149,z9,z0,z1,z3,z5,z6])],[(0,[z0,z1,z62,z3,z5,z6,z97]),(0,[z9,z0,z1,z3,z5,z6,z150]),(0,[z9,z23,z0,z1,z3,z5,z6]),(0,[z9,z0,z151,z1,z152,z5,z6]),(0,[z9,z0,z153,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z154,z6])],[(0,[z7,z0,z155,z1,z3,z5,z6]),(0,[z58,z0,z1,z3,z5,z6,z97]),(0,[z58,z0,z1,z3,z139,z5,z6]),(0,[z9,z0,z1,z3,z38,z5,z6]),(0,[z9,z0,z1,z3,z156,z5,z6]),(0,[z9,z0,z157,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z6,z158]),(0,[z61,z9,z0,z1,z3,z159,z5]),(0,[z160,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z3,z5,z6]),(0,[z9,z161,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z162,z6]),(0,[z33,z9,z0,z1,z3,z163,z5])],[(0,[z9,z0,z1,z3,z5,z6,z164]),(1,[z165,z0,z1,z3,z5,z6]),(0,[z166,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z167]),(0,[z9,z0,z168,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z27]),(0,[z169,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z170,z3,z5,z6]),(0,[z9,z0,z1,z3,z171,z5,z6])]],
   [[(0,[z76,z7,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z172,z5,z6]),(0,[z9,z0,z173,z1,z3,z5,z6]),(0,[z9,z0,z3,z86,z5,z6,z43])],[(0,[z7,z100,z0,z1,z3,z5,z6]),(1,[z174,z58,z1,z3,z5,z6]),(0,[z9,z0,z1,z175,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z176]),(0,[z9,z0,z177,z1,z3,z5,z6]),(0,[z9,z0,z1,z63,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z116,z6])],[(1,[z58,z0,z1,z3,z5,z6]),(0,[z58,z0,z178,z1,z3,z5,z6]),(0,[z61,z9,z0,z62,z3,z5,z6]),(0,[z9,z0,z1,z3,z179,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z180]),(0,[z8,z9,z0,z3,z5,z6,z43])],[(0,[z181,z9,z0,z1,z3,z5,z6]),(0,[z182,z9,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z163,z5,z6,z99])],[(0,[z9,z0,z183,z1,z3,z5,z6]),(0,[z9,z0,z184,z1,z3,z5,z6]),(1,[z9,z0,z1,z3,z185,z6]),(0,[z186,z9,z0,z1,z3,z5,z6]),(0,[z47,z9,z1,z3,z5,z6,z32]),(0,[z9,z0,z1,z187,z3,z5,z6])],[(0,[z188,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z189,z5,z6]),(0,[z190,z9,z0,z1,z3,z5,z6]),(0,[z191,z9,z0,z1,z3,z5,z6]),(0,[z9,z192,z0,z1,z3,z5,z6]),(0,[z96,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z193,z1,z3,z5,z6]),(0,[z9,z0,z1,z194,z3,z5,z6]),(0,[z9,z195,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z196,z5,z6]),(0,[z197,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z198]),(0,[z9,z0,z1,z74,z3,z5,z199])],[(0,[z200,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z201]),(0,[z9,z0,z1,z3,z202,z5,z6]),(0,[z9,z0,z1,z63,z3,z203,z6]),(0,[z0,z1,z3,z5,z199,z6,z204])]],
   [[(0,[z9,z0,z205,z1,z3,z5,z6]),(0,[z206,z9,z0,z1,z3,z5,z6]),(1,[z9,z0,z1,z3,z5,z207]),(1,[z9,z208,z0,z1,z5,z6]),(0,[z9,z0,z209,z1,z3,z5,z6])],[(0,[z11,z7,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z210,z5,z6]),(0,[z0,z1,z113,z3,z5,z6,z97]),(0,[z9,z0,z1,z74,z3,z5,z97]),(0,[z9,z0,z1,z3,z211,z5,z6])],[(0,[z212,z7,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z62,z3,z5,z6]),(0,[z9,z0,z1,z3,z213,z5,z6]),(0,[z9,z0,z1,z3,z5,z214,z6]),(1,[z215,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z216,z5,z6]),(0,[z82,z9,z0,z1,z3,z5,z217])],[(0,[z9,z0,z1,z3,z5,z6,z218]),(0,[z106,z9,z13,z0,z1,z5,z6])],[(0,[z58,z0,z1,z3,z5,z219,z6]),(0,[z9,z220,z0,z1,z3,z5,z6])],[(0,[z106,z9,z23,z0,z1,z5,z6]),(0,[z9,z0,z94,z1,z3,z5,z6]),(0,[z9,z221,z0,z1,z3,z5,z6])],[(0,[z22,z58,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z222,z5,z6]),(0,[z9,z223,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z224,z3,z5,z6]),(0,[z9,z127,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z225,z5,z6])],[(0,[z57,z9,z0,z1,z3,z5,z6]),(0,[z44,z0,z1,z3,z5,z6,z83]),(0,[z9,z0,z1,z3,z5,z6,z226]),(0,[z0,z1,z3,z5,z6,z226,z32]),(0,[z9,z0,z1,z227,z3,z5,z6])]],
   [[(0,[z100,z9,z0,z1,z113,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z228])],[(0,[z229,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z230]),(0,[z57,z0,z1,z3,z78,z5,z6]),(1,[z9,z0,z3,z5,z6,z231]),(1,[z9,z0,z3,z5,z6,z232])],[(0,[z233,z9,z0,z1,z3,z5,z6])],[(0,[z76,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z234,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z235])],[(0,[z9,z0,z1,z3,z139,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z97]),(0,[z106,z9,z0,z1,z3,z6,z70])],[(0,[z236,z9,z0,z1,z3,z5,z6]),(0,[z237,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z238,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z239,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z240]),(0,[z165,z9,z0,z1,z3,z5,z6])],[(0,[z9,z23,z0,z3,z5,z6,z42]),(0,[z9,z0,z1,z3,z5,z241,z6]),(0,[z9,z0,z1,z3,z5,z6,z242])]],
   [[(0,[z243,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z244]),(0,[z9,z245,z1,z3,z4,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z246]),(0,[z9,z247,z0,z1,z3,z5,z6])],[(0,[z41,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z248]),(0,[z249,z8,z0,z1,z3,z5,z6])],[(0,[z9,z0,z178,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z250,z5,z6]),(0,[z11,z9,z0,z3,z54,z5,z6]),(0,[z251,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z252]),(0,[z9,z0,z253,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z254]),(0,[z255,z9,z0,z1,z3,z5,z6])],[(0,[z256,z58,z0,z1,z3,z5,z6]),(0,[z58,z257,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z258,z5,z6]),(1,[z9,z0,z1,z91,z5,z6])],[(1,[z7,z0,z1,z3,z5,z6]),(0,[z100,z9,z0,z1,z78,z5,z6]),(0,[z9,z52,z0,z85,z3,z5,z6])],[(0,[z212,z9,z0,z1,z3,z5,z6]),(0,[z259,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z26,z5,z6]),(0,[z47,z9,z0,z1,z74,z3,z5]),(1,[z0,z1,z3,z5,z6,z248]),(0,[z9,z0,z1,z3,z5,z260,z6])],[(1,[z7,z58,z1,z3,z5,z6]),(0,[z7,z0,z85,z1,z3,z5,z6]),(0,[z14,z58,z0,z1,z3,z5,z6]),(0,[z261,z9,z0,z1,z3,z5,z6]),(0,[z0,z53,z1,z170,z3,z5,z6])],[(1,[z14,z0,z1,z3,z5,z97]),(0,[z44,z0,z1,z3,z139,z5,z6]),(0,[z9,z0,z53,z1,z3,z5,z262]),(0,[z263,z9,z0,z1,z3,z5,z6]),(1,[z106,z9,z0,z1,z6,z70])]],
   [[(0,[z7,z0,z1,z3,z152,z5,z6]),(0,[z264,z58,z0,z1,z3,z5,z6]),(0,[z22,z9,z0,z151,z3,z5,z6]),(0,[z9,z0,z265,z1,z3,z5,z6]),(0,[z9,z0,z125,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z266,z6])],[(0,[z7,z0,z1,z267,z3,z5,z6]),(0,[z268,z9,z0,z1,z3,z5,z6])],[(0,[z0,z1,z113,z3,z78,z5,z6]),(0,[z9,z0,z269,z1,z3,z5,z6]),(0,[z9,z257,z1,z3,z26,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z270]),(0,[z9,z0,z151,z1,z5,z199,z6]),(0,[z271,z9,z0,z1,z3,z5,z6])],[(0,[z58,z0,z85,z1,z3,z5,z6]),(0,[z9,z0,z272,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z273]),(0,[z9,z0,z1,z3,z274,z5,z6])],[(0,[z275,z9,z0,z1,z3,z5,z6]),(0,[z276,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z219,z6]),(0,[z9,z0,z1,z3,z5,z277,z6]),(0,[z47,z9,z0,z1,z3,z5,z43]),(0,[z9,z0,z1,z5,z260,z6,z43]),(0,[z9,z0,z67,z3,z203,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z278])],[(0,[z58,z0,z1,z3,z152,z5,z6]),(0,[z9,z279,z0,z1,z3,z5,z6]),(0,[z8,z9,z0,z1,z3,z5,z6]),(0,[z280,z9,z0,z1,z3,z5,z6])],[(0,[z58,z0,z1,z3,z5,z6,z32]),(0,[z9,z0,z1,z3,z281,z5,z6]),(0,[z9,z0,z282,z1,z3,z5,z6]),(0,[z283,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z284]),(1,[z0,z1,z3,z5,z6,z270]),(0,[z9,z0,z1,z3,z5,z6,z285]),(0,[z9,z0,z1,z3,z286,z5,z6])],[]],
   [[(0,[z287,z58,z0,z1,z3,z5,z6]),(1,[z9,z0,z1,z5,z288,z6]),(0,[z9,z289,z0,z1,z3,z5,z6]),(0,[z9,z1,z3,z5,z122,z6,z32]),(0,[z9,z0,z290,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z291,z5,z6]),(0,[z9,z0,z1,z3,z292,z5,z6]),(0,[z0,z1,z3,z5,z6,z246,z27]),(0,[z9,z108,z0,z1,z74,z3,z5]),(0,[z293,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z294,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z295,z6])],[(0,[z9,z0,z1,z296,z3,z5,z6]),(0,[z297,z9,z0,z1,z3,z5,z6]),(0,[z9,z13,z0,z245,z1,z5,z6]),(0,[z12,z9,z0,z245,z1,z5,z6]),(0,[z298,z9,z0,z1,z3,z6,z42])],[(0,[z9,z0,z299,z1,z3,z5,z6]),(0,[z14,z9,z0,z1,z3,z5,z97]),(0,[z9,z0,z1,z300,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z301]),(0,[z9,z0,z1,z3,z5,z6,z302]),(0,[z303,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z304,z6])],[(0,[z47,z7,z9,z1,z3,z5,z6]),(0,[z9,z0,z305,z1,z3,z5,z6]),(0,[z58,z0,z1,z3,z5,z6,z306]),(0,[z58,z0,z1,z3,z5,z6,z70]),(0,[z9,z0,z1,z3,z78,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z307]),(0,[z9,z0,z1,z3,z308,z5,z6]),(0,[z309,z9,z0,z1,z3,z5,z6])],[(0,[z310,z9,z0,z1,z3,z5,z6]),(0,[z311,z9,z0,z1,z3,z5,z6])],[(0,[z58,z0,z1,z3,z5,z6,z83]),(0,[z9,z0,z1,z3,z312,z5,z6]),(0,[z9,z0,z151,z3,z152,z5,z6])]],
   [[(0,[z174,z9,z0,z1,z3,z5,z6]),(0,[z313,z9,z0,z1,z3,z5,z6]),(0,[z251,z0,z1,z3,z5,z6,z27]),(0,[z9,z0,z314,z1,z3,z5,z6]),(0,[z9,z0,z85,z94,z3,z5,z6])],[(0,[z58,z0,z315,z1,z3,z5,z6]),(0,[z316,z9,z0,z1,z3,z5,z6]),(0,[z317,z9,z0,z1,z3,z5,z6]),(0,[z47,z9,z0,z1,z3,z86,z5]),(0,[z318,z0,z1,z3,z5,z122,z6]),(0,[z9,z0,z1,z3,z5,z6,z319])],[(1,[z9,z0,z1,z3,z5,z111]),(0,[z9,z0,z1,z3,z5,z6,z320]),(0,[z9,z0,z1,z3,z321,z5,z6]),(1,[z0,z1,z3,z5,z6,z99])],[(0,[z322,z9,z0,z1,z3,z5,z6]),(0,[z323,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z324,z6]),(0,[z9,z0,z1,z3,z5,z6,z6]),(0,[z9,z257,z0,z1,z3,z5,z6]),(0,[z325,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z326])],[(0,[z9,z0,z1,z3,z5,z327,z6]),(0,[z9,z0,z1,z3,z5,z6,z328]),(0,[z12,z9,z245,z1,z3,z5,z6])],[(0,[z7,z0,z329,z1,z3,z5,z6]),(0,[z7,z0,z1,z3,z330,z5,z6]),(0,[z9,z0,z1,z3,z5,z331,z6]),(0,[z9,z0,z1,z3,z5,z332,z6]),(0,[z333,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z334,z5,z6]),(1,[z82,z9,z0,z1,z5,z217])],[(0,[z9,z0,z1,z3,z5,z6,z111]),(0,[z9,z0,z1,z3,z335,z5,z6]),(0,[z336,z9,z0,z1,z3,z5,z6]),(0,[z337,z0,z1,z3,z5,z199,z6])],[(1,[z338,z0,z155,z3,z5,z6])]],
   [[(0,[z9,z0,z1,z3,z339,z5,z6]),(0,[z9,z0,z340,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z341,z5,z6]),(0,[z9,z0,z342,z1,z3,z5,z6])],[(0,[z343,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z288,z6]),(0,[z9,z0,z1,z3,z5,z344,z6]),(0,[z345,z9,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z6,z217]),(1,[z44,z0,z1,z3,z139,z5]),(0,[z9,z0,z1,z3,z5,z346,z6]),(0,[z347,z9,z0,z1,z3,z5,z6]),(1,[z249,z0,z1,z3,z5,z6]),(0,[z9,z348,z0,z1,z3,z5,z6])],[(0,[z57,z0,z1,z3,z5,z6,z97]),(0,[z22,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z85,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z5,z6,z349]),(0,[z350,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z94,z1,z91,z5,z6])],[(0,[z351,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z352,z3,z5,z6]),(1,[z353,z0,z1,z3,z5,z6]),(0,[z9,z108,z0,z1,z3,z86,z5]),(0,[z354,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z152,z5,z6]),(0,[z355,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z356,z3,z5,z6]),(0,[z9,z0,z1,z3,z357,z5,z6]),(0,[z9,z0,z1,z3,z185,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z32]),(1,[z9,z0,z1,z63,z203,z6])],[(0,[z58,z0,z1,z3,z5,z6,z217]),(0,[z9,z0,z1,z358,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z359]),(0,[z57,z9,z0,z1,z78,z5,z6]),(0,[z9,z0,z1,z3,z5,z360,z6]),(0,[z9,z0,z361,z1,z3,z5,z6]),(0,[z362,z9,z0,z1,z3,z5,z6])]],
   [[(0,[z363,z58,z0,z1,z3,z5,z6]),(0,[z106,z58,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z364]),(0,[z9,z0,z1,z2,z3,z5,z6]),(0,[z365,z9,z0,z1,z3,z5,z6]),(0,[z82,z9,z0,z1,z5,z6,z217])],[(0,[z366,z9,z0,z1,z3,z5,z6]),(1,[z186,z9,z0,z1,z3,z5]),(0,[z9,z0,z1,z3,z5,z367,z6]),(0,[z368,z9,z108,z0,z1,z3,z5])],[(0,[z9,z257,z0,z1,z63,z3,z6])],[(0,[z9,z0,z369,z1,z3,z5,z6]),(0,[z82,z9,z0,z1,z3,z139,z5]),(0,[z9,z0,z370,z1,z3,z5,z6]),(0,[z371,z9,z1,z3,z5,z6,z27]),(0,[z372,z9,z0,z1,z3,z5,z6])],[(0,[z58,z0,z155,z1,z3,z5,z6]),(0,[z24,z58,z0,z1,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z6]),(0,[z373,z9,z0,z1,z3,z5,z6]),(1,[z9,z257,z1,z3,z26,z6]),(0,[z374,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z290,z3,z163,z5,z6])],[(0,[z7,z13,z0,z1,z3,z5,z6]),(0,[z58,z0,z1,z3,z5,z6,z158]),(0,[z9,z13,z1,z3,z4,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z375]),(0,[z9,z0,z1,z3,z5,z6,z70])],[(0,[z7,z0,z1,z3,z5,z6,z43]),(0,[z174,z58,z0,z1,z3,z5,z6]),(0,[z371,z58,z0,z1,z3,z5,z6]),(1,[z100,z0,z1,z113,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z376]),(0,[z298,z9,z52,z0,z3,z5,z6]),(1,[z0,z1,z170,z3,z5,z6]),(0,[z9,z0,z67,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z203,z5,z6]),(0,[z7,z0,z1,z3,z5,z199,z6]),(0,[z9,z0,z1,z3,z5,z6,z83]),(1,[z12,z9,z245,z1,z5,z6])]],
   [[(0,[z9,z0,z377,z1,z3,z5,z6]),(0,[z9,z0,z370,z3,z4,z5,z6]),(0,[z9,z378,z0,z1,z3,z5,z6])],[(0,[z9,z0,z315,z1,z3,z5,z6]),(0,[z9,z52,z0,z53,z3,z5,z6]),(0,[z9,z0,z379,z1,z3,z5,z6]),(0,[z9,z0,z1,z380,z3,z5,z6])],[(0,[z174,z9,z1,z3,z5,z122,z6]),(0,[z9,z0,z1,z3,z5,z381,z6]),(0,[z9,z0,z382,z1,z3,z5,z6])],[(1,[z7,z178,z1,z3,z5,z6]),(0,[z58,z0,z1,z3,z5,z6,z43]),(0,[z14,z9,z0,z1,z3,z5,z6]),(0,[z383,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z53,z1,z3,z384,z5])],[(0,[z58,z0,z1,z3,z203,z5,z6]),(0,[z58,z0,z1,z3,z5,z199,z6]),(0,[z9,z0,z1,z3,z5,z6,z385]),(0,[z9,z0,z386,z1,z3,z5,z6]),(0,[z9,z0,z1,z74,z3,z5,z217])],[(0,[z264,z9,z0,z1,z3,z5,z6]),(0,[z9,z387,z0,z1,z3,z5,z6]),(1,[z9,z388,z0,z1,z5,z6]),(0,[z9,z0,z1,z3,z5,z389,z6]),(0,[z82,z9,z108,z0,z1,z3,z5]),(0,[z9,z0,z1,z3,z5,z6,z390]),(0,[z82,z9,z0,z1,z203,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z391])],[(0,[z9,z0,z94,z3,z54,z5,z6])],[(0,[z7,z0,z1,z113,z3,z5,z6]),(0,[z9,z0,z1,z3,z392,z5,z6]),(0,[z9,z0,z1,z3,z5,z393,z6]),(0,[z9,z13,z0,z1,z203,z5,z6]),(0,[z12,z9,z0,z1,z203,z5,z6]),(1,[z9,z0,z1,z5,z260,z6]),(0,[z106,z82,z9,z0,z1,z5,z6]),(1,[z9,z0,z290,z3,z5,z6]),(0,[z33,z9,z0,z1,z3,z6,z158])]],
   [[(0,[z338,z58,z0,z1,z3,z5,z6]),(0,[z44,z9,z0,z1,z3,z139,z5]),(0,[z394,z9,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z395,z6]),(0,[z9,z0,z1,z396,z3,z5,z6]),(0,[z397,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z329,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z330,z5,z6]),(0,[z7,z57,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z398,z3,z5,z6])],[(0,[z58,z0,z1,z3,z399,z5,z6]),(0,[z400,z9,z0,z1,z3,z5,z6]),(0,[z9,z53,z1,z3,z66,z5,z6]),(0,[z9,z0,z1,z3,z401,z5,z6]),(0,[z9,z402,z0,z1,z3,z5,z6]),(0,[z106,z9,z0,z1,z3,z54,z6])],[(0,[z275,z7,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z403]),(0,[z9,z0,z1,z3,z5,z404,z6]),(0,[z9,z405,z0,z1,z3,z5,z6]),(1,[z9,z0,z151,z152,z5,z6]),(0,[z143,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z406,z3,z5,z6]),(0,[z11,z9,z0,z85,z3,z5,z6]),(1,[z8,z9,z0,z3,z5,z43]),(0,[z9,z0,z1,z407,z3,z5,z6])],[(0,[z61,z9,z0,z1,z3,z5,z218]),(0,[z9,z0,z1,z408,z3,z5,z6]),(0,[z409,z9,z0,z1,z3,z5,z6]),(1,[z0,z1,z3,z5,z6,z226]),(0,[z9,z0,z253,z3,z5,z122,z6]),(0,[z9,z0,z1,z3,z5,z6,z410]),(0,[z368,z9,z0,z1,z3,z163,z6])],[(1,[z9,z0,z1,z3,z5,z411]),(0,[z100,z9,z0,z1,z3,z5,z411]),(0,[z9,z0,z1,z412,z3,z5,z6]),(0,[z318,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z85,z3,z5,z6,z42]),(0,[z9,z0,z1,z3,z5,z6,z217])]],
   [[(0,[z9,z0,z1,z3,z159,z5,z6]),(0,[z9,z0,z1,z3,z5,z413,z6]),(0,[z9,z0,z1,z3,z5,z6,z414])],[(0,[z9,z0,z1,z415,z3,z5,z6]),(0,[z9,z0,z416,z1,z3,z5,z6]),(0,[z106,z100,z9,z0,z1,z5,z6]),(0,[z9,z417,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z45,z3,z4,z5]),(0,[z9,z0,z1,z3,z5,z6,z418])],[(0,[z106,z7,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z419]),(0,[z420,z9,z0,z1,z3,z5,z6]),(0,[z421,z9,z0,z1,z3,z5,z6])],[(0,[z7,z0,z151,z1,z3,z5,z6]),(0,[z9,z0,z1,z422,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z5,z6]),(0,[z371,z9,z257,z1,z3,z5,z6]),(0,[z9,z423,z0,z1,z3,z5,z6]),(0,[z82,z9,z0,z1,z74,z5,z6])],[(0,[z9,z0,z155,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z424,z5,z6]),(1,[z9,z0,z1,z5,z295,z6]),(0,[z353,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z425,z1,z3,z5,z6]),(0,[z9,z0,z85,z3,z86,z5,z6])],[(0,[z7,z0,z245,z1,z3,z5,z6]),(0,[z7,z108,z0,z1,z3,z5,z6]),(0,[z89,z58,z0,z1,z3,z5,z6]),(0,[z24,z9,z0,z1,z3,z6,z83]),(0,[z9,z23,z52,z0,z3,z5,z6]),(0,[z0,z1,z3,z26,z5,z6,z270]),(0,[z9,z0,z1,z426,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z158])],[(0,[z7,z22,z0,z1,z3,z5,z6]),(0,[z427,z9,z0,z1,z3,z5,z6]),(0,[z428,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z429,z6]),(1,[z9,z0,z370,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z430]),(0,[z9,z431,z0,z1,z3,z5,z6])],[(0,[z174,z9,z178,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z432]),(0,[z9,z0,z1,z3,z5,z6,z433]),(0,[z9,z0,z434,z1,z3,z5,z6]),(1,[z0,z1,z3,z5,z6,z246]),(0,[z9,z0,z1,z3,z5,z6,z435]),(0,[z9,z0,z436,z1,z3,z5,z6])]],
   [[(0,[z371,z7,z0,z1,z3,z5,z6]),(0,[z58,z0,z151,z1,z3,z5,z6]),(1,[z61,z0,z62,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z437]),(0,[z9,z0,z1,z438,z3,z5,z6]),(0,[z9,z0,z1,z439,z3,z5,z6]),(0,[z9,z257,z0,z1,z3,z26,z6]),(0,[z0,z1,z3,z5,z122,z6,z248]),(0,[z440,z9,z0,z1,z3,z5,z6]),(0,[z22,z82,z9,z0,z1,z5,z6])],[(0,[z441,z9,z0,z1,z3,z5,z6]),(0,[z442,z58,z0,z1,z3,z5,z6]),(0,[z47,z9,z0,z1,z3,z163,z5])],[(0,[z9,z23,z0,z1,z203,z5,z6]),(0,[z9,z0,z1,z3,z5,z443,z6])],[(0,[z322,z7,z0,z1,z3,z5,z6]),(0,[z33,z58,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z43])],[(0,[z444,z9,z0,z1,z3,z5,z6]),(0,[z445,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z203,z5,z6]),(0,[z9,z0,z1,z3,z5,z199,z6])],[(0,[z446,z9,z0,z1,z3,z5,z6]),(0,[z447,z9,z0,z1,z3,z5,z6]),(1,[z9,z0,z1,z3,z384,z5]),(0,[z9,z0,z448,z1,z3,z5,z6]),(0,[z9,z0,z1,z449,z3,z5,z6])],[(0,[z58,z0,z1,z3,z5,z6,z450]),(0,[z9,z0,z1,z451,z3,z5,z6]),(0,[z452,z9,z0,z1,z3,z5,z6]),(0,[z453,z9,z0,z1,z3,z5,z6]),(0,[z454,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z455,z5,z6]),(0,[z9,z456,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z384,z5,z6]),(0,[z9,z0,z1,z457,z3,z5,z6])]],
   [[(0,[z458,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z459]),(0,[z460,z9,z0,z1,z3,z5,z6]),(0,[z11,z9,z23,z0,z3,z5,z6]),(0,[z461,z9,z0,z1,z3,z5,z6]),(1,[z9,z0,z1,z3,z462,z6])],[(0,[z463,z58,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z464,z5,z6]),(0,[z106,z12,z9,z0,z1,z5,z6]),(0,[z9,z0,z1,z465,z3,z5,z6])],[(0,[z9,z0,z448,z3,z4,z5,z6])],[(0,[z9,z0,z1,z3,z399,z5,z6]),(1,[z9,z0,z1,z3,z159,z5]),(0,[z9,z0,z1,z3,z466,z5,z6]),(0,[z9,z0,z1,z3,z467,z5,z6]),(0,[z468,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z469]),(0,[z9,z0,z1,z3,z5,z97,z43])],[(0,[z9,z470,z0,z1,z3,z5,z6]),(0,[z9,z0,z471,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z472,z5,z6]),(1,[z473,z0,z1,z3,z5,z6]),(0,[z474,z9,z0,z1,z3,z5,z6])],[(0,[z338,z61,z0,z1,z3,z5,z6]),(0,[z9,z108,z0,z1,z3,z163,z5]),(0,[z9,z0,z151,z94,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z475]),(0,[z106,z9,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z4,z5,z6]),(0,[z476,z58,z0,z1,z3,z5,z6]),(0,[z9,z477,z0,z1,z3,z5,z6])],[(0,[z478,z9,z0,z1,z3,z5,z6]),(0,[z473,z0,z245,z1,z3,z5,z6]),(0,[z9,z0,z479,z1,z3,z5,z6]),(0,[z9,z23,z0,z3,z152,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z480]),(0,[z481,z9,z0,z1,z3,z5,z6])]],
   [[(0,[z482,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z483]),(0,[z9,z0,z1,z3,z484,z5,z6]),(0,[z9,z0,z1,z3,z485,z5,z6])],[(0,[z24,z9,z0,z1,z3,z5,z6]),(1,[z47,z9,z1,z3,z5,z32]),(0,[z9,z0,z486,z1,z3,z5,z6])],[(0,[z9,z0,z1,z487,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z488])],[(0,[z489,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z490,z3,z5,z6]),(0,[z371,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z491]),(0,[z9,z0,z1,z3,z492,z5,z6]),(0,[z106,z9,z0,z1,z3,z203,z6])],[(0,[z7,z0,z1,z3,z66,z5,z6]),(0,[z493,z9,z0,z1,z3,z5,z6]),(0,[z298,z58,z0,z1,z3,z5,z6]),(0,[z494,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z495,z5,z6])],[(0,[z174,z9,z58,z1,z3,z5,z6]),(0,[z338,z9,z0,z155,z3,z5,z6]),(0,[z9,z0,z496,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z497])],[(0,[z89,z9,z0,z1,z3,z6,z83]),(0,[z9,z13,z0,z1,z4,z5,z6]),(0,[z12,z9,z0,z1,z4,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z498]),(0,[z9,z0,z1,z5,z295,z6,z27]),(0,[z106,z9,z0,z1,z63,z5,z6])],[(0,[z499,z9,z0,z1,z3,z5,z6]),(0,[z7,z89,z0,z1,z3,z5,z6]),(0,[z44,z0,z1,z113,z3,z5,z6]),(0,[z14,z0,z1,z3,z5,z6,z97]),(0,[z500,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z501,z6])]],
   [[(0,[z12,z58,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z502,z5,z6]),(0,[z9,z0,z151,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z5,z6,z503]),(1,[z251,z0,z1,z3,z5,z6]),(0,[z9,z0,z504,z1,z3,z5,z6]),(1,[z9,z0,z1,z3,z202,z6]),(0,[z9,z0,z1,z3,z505,z5,z6])],[(1,[z47,z7,z1,z3,z5,z6]),(0,[z44,z57,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z506,z3,z5,z6]),(0,[z9,z0,z507,z1,z3,z5,z6]),(0,[z508,z9,z0,z1,z3,z5,z6]),(0,[z333,z9,z0,z1,z3,z4,z6])],[(0,[z9,z463,z0,z1,z3,z5,z6]),(1,[z9,z0,z3,z5,z6,z414]),(0,[z22,z9,z0,z1,z152,z5,z6]),(0,[z9,z509,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z510,z5,z6]),(1,[z9,z0,z1,z3,z5,z262]),(0,[z9,z0,z1,z3,z511,z5,z6]),(1,[z337,z0,z1,z3,z5,z6])],[(0,[z338,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z512,z3,z5,z6]),(0,[z513,z9,z0,z1,z3,z5,z6]),(0,[z9,z52,z0,z3,z5,z6,z43]),(0,[z186,z9,z0,z1,z3,z4,z5]),(0,[z9,z514,z0,z1,z3,z5,z6])],[(0,[z9,z363,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z450]),(0,[z61,z9,z0,z1,z3,z5,z6]),(0,[z515,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z516,z5,z6]),(0,[z371,z106,z9,z0,z1,z3,z6])]],
   [[(0,[z9,z0,z1,z3,z5,z6,z262]),(0,[z9,z0,z1,z517,z3,z5,z6]),(0,[z9,z0,z1,z203,z5,z6,z70])],[(0,[z9,z0,z1,z267,z3,z5,z6]),(0,[z518,z9,z0,z1,z3,z5,z6]),(0,[z519,z9,z0,z1,z3,z5,z6])],[(0,[z11,z9,z0,z53,z3,z5,z6]),(0,[z371,z9,z0,z1,z63,z3,z6]),(1,[z9,z0,z1,z74,z5,z199]),(0,[z9,z0,z1,z3,z5,z6,z520])],[(0,[z7,z52,z0,z1,z3,z5,z6]),(0,[z9,z0,z521,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z185,z4,z6]),(0,[z9,z0,z1,z522,z3,z5,z6]),(0,[z9,z0,z523,z1,z3,z5,z6]),(0,[z524,z9,z0,z1,z3,z5,z6])],[(0,[z47,z58,z0,z1,z3,z5,z6]),(0,[z0,z155,z1,z62,z3,z5,z6]),(0,[z525,z9,z0,z1,z3,z5,z6]),(0,[z526,z9,z0,z1,z3,z5,z6]),(1,[z298,z9,z0,z3,z6,z42]),(0,[z9,z527,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z163,z5,z6]),(0,[z528,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z74,z3,z139,z5]),(0,[z9,z52,z0,z151,z3,z5,z6]),(0,[z9,z0,z1,z3,z529,z5,z6]),(0,[z22,z9,z0,z1,z3,z202,z6])],[(0,[z9,z530,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z139,z5,z43]),(0,[z9,z52,z53,z1,z3,z5,z6]),(0,[z215,z0,z53,z1,z3,z5,z6]),(0,[z47,z9,z0,z1,z3,z5,z122]),(0,[z298,z9,z0,z1,z3,z54,z6]),(0,[z9,z531,z0,z1,z3,z5,z6])]],
   [[(0,[z58,z52,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z306]),(0,[z532,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z533,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z5,z6,z204])],[(0,[z58,z0,z1,z3,z163,z5,z6]),(0,[z89,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z534,z6]),(0,[z9,z0,z535,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z536,z5,z6])],[(0,[z9,z0,z1,z3,z537,z5,z6]),(0,[z9,z538,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z5,z288,z6,z83]),(0,[z9,z0,z539,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z540]),(0,[z409,z0,z1,z3,z26,z5,z6]),(0,[z9,z0,z1,z63,z3,z6,z42]),(1,[z531,z0,z1,z3,z5,z6])],[(0,[z541,z58,z0,z1,z3,z5,z6]),(0,[z542,z9,z0,z1,z3,z5,z6]),(0,[z543,z9,z0,z1,z3,z5,z6])],[(0,[z58,z13,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z544,z5,z6])],[(0,[z7,z0,z1,z109,z3,z5,z6]),(0,[z442,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z545,z3,z5,z6]),(0,[z9,z0,z546,z1,z3,z5,z6]),(1,[z11,z9,z3,z66,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z547])],[(1,[z409,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z548,z5,z6]),(0,[z9,z0,z1,z74,z5,z199,z6])]],
   [[(0,[z9,z0,z549,z1,z3,z5,z6]),(0,[z33,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z550,z1,z3,z5,z6]),(0,[z44,z9,z0,z1,z3,z5,z97])],[(0,[z7,z0,z1,z3,z551,z5,z6]),(0,[z12,z7,z0,z1,z3,z5,z6]),(1,[z552,z9,z0,z3,z5,z6]),(1,[z9,z0,z253,z3,z5,z6]),(1,[z9,z0,z1,z3,z163,z158])],[(0,[z7,z0,z1,z3,z5,z6,z123]),(0,[z553,z9,z0,z1,z3,z5,z6]),(0,[z554,z9,z0,z1,z3,z5,z6]),(1,[z371,z9,z1,z3,z6,z27]),(0,[z9,z257,z0,z1,z3,z6,z27]),(0,[z9,z0,z555,z1,z3,z5,z6]),(0,[z9,z108,z0,z1,z3,z5,z122]),(0,[z9,z0,z1,z3,z5,z556,z6]),(0,[z557,z9,z0,z1,z3,z5,z6])],[(0,[z61,z58,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z139,z86,z5]),(0,[z9,z0,z1,z3,z5,z207,z27]),(0,[z9,z108,z1,z3,z5,z122,z6]),(0,[z558,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z559])],[(0,[z9,z287,z0,z1,z3,z5,z6]),(0,[z560,z9,z0,z1,z3,z5,z6]),(0,[z9,z561,z0,z1,z3,z5,z6])],[(0,[z100,z9,z0,z1,z203,z5,z6]),(0,[z9,z0,z1,z3,z562,z5,z6]),(0,[z9,z127,z0,z1,z3,z5,z27]),(0,[z298,z9,z0,z94,z3,z5,z6]),(0,[z563,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z564]),(0,[z9,z0,z1,z5,z116,z6,z158])],[(0,[z58,z0,z1,z113,z3,z5,z6]),(0,[z9,z0,z1,z3,z565,z5,z6]),(0,[z9,z0,z566,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z567,z6]),(0,[z9,z0,z1,z568,z3,z5,z6]),(0,[z569,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z94,z1,z3,z6,z42]),(0,[z9,z0,z1,z570,z3,z5,z6]),(0,[z368,z9,z0,z1,z3,z5,z6])]],
   [[(0,[z458,z7,z0,z1,z3,z5,z6]),(0,[z7,z338,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z571,z5,z6]),(0,[z9,z0,z1,z3,z572,z5,z6]),(0,[z8,z9,z0,z1,z3,z5,z43])],[(0,[z573,z9,z0,z1,z3,z5,z6]),(0,[z552,z9,z0,z3,z5,z6,z27]),(0,[z82,z9,z0,z151,z1,z5,z6]),(0,[z9,z0,z1,z574,z3,z5,z6])],[(0,[z9,z0,z575,z1,z3,z5,z6]),(0,[z576,z9,z0,z1,z3,z5,z6]),(0,[z473,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z577,z1,z3,z5,z6]),(0,[z9,z578,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z579]),(0,[z368,z33,z9,z0,z1,z3,z5])],[(0,[z7,z23,z0,z1,z3,z5,z6]),(0,[z7,z174,z0,z1,z3,z5,z6]),(0,[z476,z9,z0,z1,z3,z5,z6]),(0,[z580,z9,z0,z1,z3,z5,z6]),(0,[z89,z24,z0,z1,z3,z5,z6]),(0,[z9,z581,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z5,z6,z582]),(0,[z9,z0,z3,z163,z5,z6,z232])],[(0,[z24,z0,z1,z3,z5,z6,z97]),(0,[z215,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z583,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z584]),(0,[z9,z0,z1,z585,z3,z5,z6])],[(0,[z7,z58,z0,z1,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z6,z27]),(0,[z586,z9,z0,z1,z3,z5,z6]),(0,[z9,z256,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z587,z5,z6]),(0,[z588,z9,z0,z1,z3,z5,z6]),(0,[z589,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z590,z5,z6]),(0,[z591,z9,z0,z1,z3,z5,z6])],[(0,[z592,z9,z0,z1,z3,z5,z6]),(0,[z0,z245,z1,z487,z3,z5,z6]),(0,[z9,z0,z593,z1,z3,z5,z6]),(0,[z9,z0,z1,z203,z5,z199,z6])]],
   [[(0,[z58,z23,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z594,z5,z6]),(0,[z9,z52,z0,z1,z3,z5,z6]),(0,[z371,z9,z0,z1,z3,z26,z6]),(0,[z9,z0,z1,z3,z5,z6,z595])],[(0,[z596,z9,z0,z1,z3,z5,z6]),(0,[z298,z9,z0,z1,z3,z5,z6]),(0,[z8,z9,z0,z85,z3,z5,z6])],[(0,[z7,z9,z1,z3,z5,z122,z6]),(0,[z9,z0,z1,z3,z5,z411,z6]),(0,[z9,z0,z1,z3,z5,z597,z6]),(0,[z9,z0,z1,z3,z598,z5,z6]),(1,[z333,z9,z0,z1,z3,z6]),(0,[z22,z9,z0,z1,z5,z199,z6]),(0,[z9,z0,z1,z3,z163,z5,z6])],[(0,[z58,z58,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z599,z3,z5,z6]),(0,[z9,z600,z0,z1,z3,z5,z6])],[(0,[z601,z9,z0,z1,z3,z5,z6]),(0,[z11,z298,z9,z0,z3,z5,z6]),(0,[z9,z388,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z602,z5,z6]),(0,[z9,z0,z1,z3,z163,z6,z158])],[(0,[z7,z0,z1,z3,z5,z122,z6]),(0,[z603,z9,z0,z1,z3,z5,z6]),(0,[z58,z0,z245,z1,z3,z5,z6]),(0,[z58,z108,z0,z1,z3,z5,z6]),(0,[z9,z0,z604,z1,z3,z5,z6]),(0,[z9,z0,z1,z605,z3,z5,z6]),(0,[z9,z0,z1,z3,z606,z5,z6]),(0,[z9,z13,z0,z1,z3,z5,z6]),(0,[z12,z9,z0,z1,z3,z5,z6]),(0,[z9,z388,z0,z1,z5,z6,z27]),(0,[z9,z0,z1,z3,z607,z5,z6]),(0,[z8,z9,z0,z1,z3,z86,z5]),(0,[z9,z0,z1,z5,z199,z6,z217])],[(0,[z9,z0,z1,z3,z608,z5,z6])],[(0,[z499,z7,z0,z1,z3,z5,z6]),(0,[z552,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z609])]],
   [[(0,[z9,z0,z1,z3,z5,z6,z610]),(0,[z14,z9,z0,z1,z3,z139,z5]),(1,[z96,z9,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z611,z5,z6]),(0,[z9,z0,z1,z3,z5,z612,z6])],[(0,[z58,z0,z183,z1,z3,z5,z6]),(0,[z338,z0,z1,z3,z5,z6,z97]),(0,[z9,z0,z613,z1,z3,z5,z6]),(0,[z368,z33,z9,z0,z1,z3,z6])],[(0,[z7,z0,z1,z3,z54,z5,z6]),(0,[z58,z0,z1,z3,z5,z122,z6]),(0,[z614,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z615]),(0,[z9,z0,z1,z616,z3,z5,z6])],[(0,[z9,z617,z0,z1,z3,z5,z6]),(0,[z9,z52,z0,z3,z66,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z231]),(0,[z9,z208,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z63,z203,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z232])],[(0,[z11,z58,z0,z1,z3,z5,z6]),(0,[z9,z0,z618,z1,z3,z5,z6])],[(0,[z368,z58,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z619,z3,z5,z6]),(0,[z106,z9,z0,z1,z152,z5,z6]),(0,[z9,z23,z0,z94,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z620])],[(0,[z621,z7,z0,z1,z3,z5,z6]),(0,[z7,z298,z0,z1,z3,z5,z6]),(0,[z338,z0,z155,z1,z3,z5,z6]),(0,[z9,z622,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z623]),(0,[z9,z23,z0,z151,z1,z5,z6]),(0,[z9,z0,z85,z1,z3,z5,z43]),(0,[z9,z0,z624,z1,z3,z5,z6]),(0,[z9,z0,z625,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z551,z5,z6]),(0,[z58,z0,z1,z3,z54,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z626]),(0,[z9,z0,z1,z113,z3,z5,z6]),(0,[z24,z9,z0,z1,z3,z38,z6]),(0,[z9,z627,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z628,z5,z6])]],
   [[(0,[z44,z9,z0,z1,z3,z5,z6]),(0,[z9,z1,z3,z5,z534,z6,z97]),(0,[z629,z9,z0,z1,z3,z5,z6]),(0,[z9,z630,z0,z1,z3,z5,z6]),(0,[z631,z9,z0,z1,z3,z5,z6]),(0,[z632,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z5,z395,z6]),(0,[z9,z0,z1,z633,z3,z5,z6]),(0,[z47,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z634,z1,z3,z5,z6]),(0,[z9,z0,z635,z1,z3,z5,z6]),(0,[z9,z208,z0,z94,z1,z5,z6])],[(0,[z353,z0,z1,z3,z5,z6,z32]),(0,[z9,z636,z0,z1,z3,z5,z6]),(0,[z9,z637,z0,z1,z3,z5,z6])],[(0,[z638,z9,z0,z1,z3,z5,z6]),(0,[z100,z0,z1,z113,z3,z5,z6]),(0,[z639,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z640,z5,z6])],[(0,[z7,z0,z1,z3,z5,z641,z6]),(0,[z9,z0,z1,z3,z5,z642,z6]),(0,[z9,z0,z643,z1,z3,z5,z6]),(0,[z143,z9,z0,z1,z5,z6,z158]),(1,[z368,z33,z9,z0,z1,z3])],[(0,[z7,z0,z53,z1,z3,z5,z6]),(0,[z468,z9,z0,z1,z5,z6,z83]),(0,[z368,z47,z9,z0,z1,z3,z5]),(0,[z106,z9,z0,z1,z5,z6,z70]),(0,[z9,z0,z1,z3,z644,z5,z6]),(0,[z9,z0,z1,z645,z3,z5,z6])],[(0,[z58,z0,z1,z3,z4,z5,z6]),(0,[z100,z57,z0,z1,z3,z5,z6]),(0,[z11,z9,z0,z3,z5,z6,z43]),(0,[z9,z0,z1,z3,z646,z5,z6]),(0,[z9,z647,z0,z1,z3,z5,z6])],[(0,[z7,z9,z178,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z648,z6]),(0,[z649,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z650,z5,z6]),(0,[z47,z9,z108,z1,z3,z5,z6]),(0,[z22,z9,z0,z1,z3,z462,z6])]],
   [[(0,[z7,z7,z0,z1,z3,z5,z6]),(0,[z9,z651,z0,z1,z3,z5,z6])],[(0,[z82,z58,z0,z1,z3,z5,z6]),(0,[z541,z9,z0,z1,z3,z5,z6]),(0,[z61,z9,z0,z155,z3,z5,z6]),(0,[z57,z9,z0,z1,z203,z5,z6]),(1,[z0,z1,z487,z3,z5,z6])],[(0,[z7,z0,z178,z1,z3,z5,z6]),(0,[z58,z0,z53,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z652,z6]),(0,[z9,z0,z1,z3,z5,z6,z653]),(0,[z337,z9,z0,z1,z3,z5,z6])],[(0,[z9,z58,z0,z1,z3,z5,z6]),(0,[z7,z61,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z654,z6]),(0,[z9,z0,z1,z3,z5,z655,z6]),(0,[z9,z0,z85,z1,z3,z86,z5]),(0,[z9,z0,z1,z3,z656,z5,z6])],[(0,[z58,z0,z1,z3,z66,z5,z6]),(0,[z657,z9,z0,z1,z3,z5,z6]),(0,[z41,z0,z1,z3,z4,z5,z6]),(0,[z47,z9,z0,z1,z3,z5,z32]),(0,[z658,z9,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z26,z5,z6]),(0,[z9,z0,z659,z1,z3,z5,z6]),(0,[z9,z0,z245,z1,z3,z5,z6]),(0,[z9,z108,z0,z1,z3,z5,z6]),(0,[z298,z9,z0,z3,z5,z6,z42])],[(0,[z338,z9,z0,z62,z3,z5,z6]),(0,[z660,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z661,z5,z6]),(0,[z662,z9,z0,z1,z3,z5,z6]),(0,[z11,z9,z0,z151,z3,z5,z6]),(0,[z9,z663,z0,z1,z3,z5,z6])],[(0,[z100,z58,z0,z1,z3,z5,z6]),(0,[z44,z14,z0,z1,z3,z5,z6]),(0,[z165,z0,z1,z3,z66,z5,z6]),(0,[z9,z664,z0,z1,z3,z5,z6])]],
   [[(0,[z44,z338,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z665,z3,z5,z6]),(1,[z255,z0,z1,z3,z5,z6])],[(0,[z621,z9,z0,z1,z3,z5,z6]),(0,[z58,z0,z1,z3,z10,z5,z6]),(0,[z9,z666,z0,z1,z3,z5,z6]),(0,[z9,z0,z667,z1,z3,z5,z6]),(0,[z44,z24,z0,z1,z3,z5,z6]),(0,[z368,z9,z0,z1,z3,z5,z158])],[(0,[z58,z0,z1,z3,z26,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z668]),(0,[z11,z9,z1,z3,z66,z5,z6]),(0,[z9,z0,z1,z3,z5,z122,z6]),(0,[z669,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z152,z203,z5,z6]),(0,[z670,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z671,z3,z5,z6])],[(0,[z9,z0,z1,z672,z3,z5,z6])],[(1,[z9,z0,z1,z3,z5,z218]),(0,[z9,z0,z1,z3,z5,z6,z673]),(0,[z8,z531,z0,z1,z3,z5,z6]),(0,[z82,z9,z0,z1,z3,z5,z199])],[(0,[z9,z674,z0,z1,z3,z5,z6]),(0,[z106,z9,z257,z0,z1,z3,z6]),(0,[z9,z0,z1,z3,z5,z675,z6])],[(0,[z44,z58,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z92])],[(0,[z368,z7,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z676,z5,z6]),(1,[z89,z0,z1,z3,z6,z83]),(0,[z82,z9,z0,z1,z3,z5,z97]),(0,[z9,z677,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z54,z5,z6]),(1,[z9,z0,z94,z3,z54,z6]),(0,[z9,z0,z3,z203,z5,z6,z92])]],
   [[(0,[z7,z0,z1,z3,z5,z6,z42]),(0,[z7,z0,z1,z74,z3,z5,z6]),(0,[z89,z9,z0,z1,z3,z38,z6]),(0,[z24,z0,z1,z3,z38,z5,z6]),(0,[z678,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z679,z6]),(0,[z680,z9,z0,z1,z3,z5,z6]),(0,[z9,z108,z0,z1,z3,z5,z32]),(1,[z9,z108,z1,z3,z5,z122]),(0,[z249,z9,z0,z1,z3,z5,z6])],[(0,[z9,z0,z681,z1,z3,z5,z6]),(0,[z9,z0,z1,z1,z3,z5,z6]),(0,[z9,z682,z0,z1,z3,z5,z6]),(0,[z9,z0,z3,z5,z6,z414,z27]),(0,[z9,z0,z1,z3,z5,z207,z6]),(0,[z9,z0,z125,z1,z5,z6,z43]),(0,[z9,z0,z1,z3,z683,z5,z6])],[(0,[z9,z0,z1,z3,z5,z684,z6]),(0,[z9,z0,z1,z3,z5,z6,z685]),(0,[z22,z9,z23,z0,z3,z5,z6]),(0,[z9,z0,z1,z3,z686,z5,z6])],[(0,[z7,z9,z0,z1,z3,z5,z6]),(0,[z58,z0,z1,z3,z60,z5,z6]),(0,[z9,z0,z1,z3,z86,z5,z97]),(0,[z9,z0,z1,z3,z687,z5,z6]),(1,[z9,z0,z1,z45,z3,z5]),(1,[z318,z0,z1,z3,z5,z6]),(0,[z9,z0,z3,z5,z122,z6,z231])],[(0,[z9,z0,z688,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z689,z5,z6]),(0,[z690,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z163,z5,z158])],[(0,[z7,z0,z1,z3,z86,z5,z6]),(0,[z7,z9,z58,z1,z3,z5,z6]),(0,[z7,z0,z1,z3,z78,z5,z6]),(0,[z47,z174,z9,z1,z3,z5,z6]),(0,[z58,z0,z1,z3,z5,z6,z42]),(0,[z58,z0,z1,z74,z3,z5,z6]),(0,[z9,z0,z1,z117,z3,z5,z6]),(0,[z47,z82,z9,z0,z1,z3,z5])],[(0,[z7,z0,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z691]),(0,[z692,z9,z0,z1,z3,z5,z6]),(0,[z693,z9,z0,z1,z3,z5,z6]),(1,[z9,z1,z3,z5,z534,z6]),(0,[z9,z0,z1,z3,z4,z5,z6]),(1,[z9,z0,z448,z3,z5,z6]),(0,[z694,z9,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z139,z5,z6,z97])]],
   [[(0,[z9,z0,z1,z695,z3,z5,z6]),(0,[z696,z9,z0,z1,z3,z5,z6]),(1,[z0,z1,z3,z5,z6,z204])],[(0,[z9,z0,z1,z3,z5,z641,z6]),(0,[z697,z9,z0,z1,z3,z5,z6]),(1,[z0,z1,z117,z3,z5,z6]),(0,[z698,z9,z0,z1,z3,z5,z6])],[(0,[z58,z0,z1,z3,z86,z5,z6]),(0,[z58,z0,z1,z3,z78,z5,z6]),(0,[z44,z0,z1,z62,z3,z5,z6]),(0,[z9,z0,z53,z1,z3,z5,z6])],[(0,[z75,z7,z0,z1,z3,z5,z6]),(0,[z7,z257,z0,z1,z3,z5,z6]),(0,[z9,z0,z699,z1,z3,z5,z6]),(0,[z58,z0,z0,z1,z3,z5,z6]),(0,[z700,z9,z0,z1,z3,z5,z6]),(0,[z371,z9,z0,z1,z3,z6,z27])],[(1,[z468,z9,z0,z1,z5,z6]),(0,[z9,z0,z1,z3,z66,z5,z6]),(0,[z106,z9,z0,z1,z5,z199,z6]),(0,[z255,z0,z1,z3,z163,z5,z6])],[(0,[z701,z9,z0,z1,z3,z5,z6])],[(0,[z702,z9,z0,z1,z3,z5,z6]),(0,[z703,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z704])],[(0,[z0,z1,z3,z38,z5,z6,z83]),(0,[z9,z0,z705,z1,z3,z5,z6]),(0,[z706,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z151,z3,z5,z6,z42]),(0,[z9,z0,z1,z3,z5,z462,z6]),(0,[z9,z0,z3,z54,z5,z6,z42])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z7,z0,z1,z3,z5,z218]),(0,[z82,z0,z1,z3,z5,z204])],[(0,[z9,z127,z0,z1,z3,z5]),(0,[z707,z0,z1,z3,z5,z6]),(0,[z708,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z709]),(0,[z9,z0,z290,z3,z163,z158])],[(0,[z0,z1,z3,z5,z710,z6]),(0,[z9,z0,z1,z3,z5,z711]),(0,[z9,z0,z1,z3,z5,z712]),(0,[z9,z0,z94,z91,z54,z6]),(0,[z249,z8,z0,z3,z5,z43])],[(0,[z7,z0,z94,z3,z54,z6]),(0,[z58,z52,z53,z3,z5,z6]),(0,[z9,z0,z713,z1,z5,z6]),(0,[z41,z0,z1,z3,z185,z6])],[(0,[z7,z108,z1,z3,z5,z122]),(0,[z7,z289,z1,z3,z5,z6]),(0,[z9,z0,z1,z714,z5,z6]),(0,[z9,z0,z715,z3,z5,z6])],[(0,[z96,z57,z1,z3,z5,z6]),(0,[z0,z1,z113,z3,z5,z111]),(0,[z716,z0,z1,z3,z5,z6]),(0,[z717,z0,z1,z3,z5,z6]),(0,[z143,z9,z0,z1,z5,z6])],[(0,[z47,z7,z1,z3,z86,z5]),(0,[z9,z0,z370,z45,z3,z5]),(0,[z9,z0,z718,z3,z5,z6]),(0,[z9,z719,z1,z3,z5,z6]),(0,[z106,z9,z0,z1,z6,z720])],[(0,[z7,z0,z1,z3,z5,z721]),(0,[z7,z0,z1,z45,z3,z5]),(0,[z722,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z723,z6]),(0,[z58,z1,z3,z5,z65,z6]),(0,[z9,z0,z1,z3,z724,z6])]],
   [[(0,[z7,z3,z5,z122,z6,z231]),(0,[z0,z1,z3,z5,z6,z725]),(0,[z57,z0,z1,z3,z5,z111]),(0,[z9,z0,z1,z726,z5,z6]),(0,[z368,z9,z0,z1,z3,z102]),(0,[z9,z0,z1,z152,z202,z6])],[(0,[z9,z0,z3,z5,z6,z727]),(0,[z9,z0,z1,z3,z728,z6]),(0,[z729,z0,z1,z3,z5,z6]),(0,[z730,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z63,z6,z720]),(0,[z0,z1,z3,z163,z158,z99])],[(0,[z7,z0,z448,z3,z5,z6]),(0,[z14,z0,z1,z3,z5,z123]),(0,[z7,z1,z3,z5,z534,z6]),(0,[z58,z0,z85,z3,z86,z5]),(0,[z9,z0,z3,z54,z6,z301]),(0,[z531,z0,z1,z3,z5,z43])],[(0,[z275,z0,z1,z3,z5,z641]),(0,[z7,z539,z1,z3,z5,z6]),(0,[z58,z0,z3,z5,z6,z92]),(0,[z639,z0,z62,z3,z5,z6]),(0,[z215,z52,z53,z3,z5,z6]),(0,[z9,z0,z1,z731,z5,z6])],[(0,[z9,z0,z151,z91,z5,z6]),(0,[z82,z9,z0,z67,z5,z6])],[(0,[z174,z58,z1,z3,z5,z6]),(0,[z732,z178,z1,z3,z5,z6]),(0,[z733,z0,z1,z3,z5,z6]),(0,[z0,z370,z2,z3,z5,z6]),(0,[z9,z0,z3,z5,z6,z734]),(0,[z735,z0,z1,z3,z5,z6])],[(0,[z58,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z16,z97]),(0,[z552,z9,z0,z5,z295,z6]),(0,[z9,z257,z1,z3,z511,z6])],[(0,[z9,z0,z1,z736,z5,z6]),(0,[z255,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z5,z199,z595])]],
   [[(0,[z9,z0,z737,z3,z5,z6]),(0,[z9,z0,z1,z3,z185,z6]),(0,[z47,z9,z1,z3,z5,z547])],[(0,[z458,z0,z329,z3,z5,z6]),(0,[z738,z9,z0,z1,z3,z5]),(0,[z739,z0,z1,z3,z5,z6])],[(0,[z58,z0,z1,z5,z116,z6]),(0,[z9,z0,z1,z740,z5,z6]),(0,[z9,z108,z0,z3,z5,z231]),(0,[z741,z0,z1,z3,z5,z6]),(0,[z22,z9,z0,z5,z6,z418]),(0,[z9,z0,z1,z742,z5,z6])],[(0,[z58,z13,z1,z4,z5,z6]),(0,[z9,z0,z1,z3,z5,z218]),(0,[z0,z1,z113,z743,z5,z6]),(0,[z333,z9,z0,z370,z3,z6]),(0,[z9,z0,z1,z63,z119,z6])],[(0,[z58,z0,z1,z3,z744,z5]),(0,[z9,z0,z1,z5,z745,z6]),(0,[z9,z0,z1,z3,z5,z207]),(0,[z9,z208,z0,z1,z5,z6])],[(0,[z58,z0,z125,z1,z5,z6]),(0,[z9,z1,z746,z3,z5,z6]),(0,[z47,z353,z1,z3,z5,z6]),(0,[z747,z0,z1,z3,z5,z6])],[(0,[z215,z0,z1,z3,z5,z6]),(0,[z57,z0,z1,z743,z5,z6]),(0,[z748,z0,z1,z3,z5,z6]),(0,[z749,z0,z1,z3,z5,z6]),(0,[z9,z0,z94,z3,z54,z6]),(0,[z9,z0,z1,z6,z720,z70])],[(0,[z58,z127,z0,z1,z3,z5]),(0,[z9,z0,z1,z750,z5,z6]),(0,[z9,z108,z1,z3,z5,z122]),(0,[z106,z9,z0,z1,z6,z319]),(0,[z22,z9,z0,z751,z5,z6])]],
   [[(0,[z58,z0,z1,z752,z3,z5])],[(0,[z9,z0,z1,z753,z5,z6]),(0,[z9,z0,z754,z1,z5,z6]),(0,[z9,z245,z755,z1,z5,z6]),(0,[z9,z0,z125,z5,z6,z42])],[(0,[z318,z0,z1,z3,z5,z6]),(0,[z541,z0,z3,z399,z5,z6]),(0,[z9,z0,z604,z3,z86,z5]),(0,[z41,z0,z370,z3,z5,z6]),(0,[z371,z9,z127,z1,z3,z27])],[(0,[z9,z0,z756,z1,z3,z5]),(0,[z9,z0,z1,z45,z3,z185]),(0,[z9,z0,z1,z5,z6,z720]),(0,[z757,z0,z1,z3,z5,z6])],[(0,[z7,z39,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z758,z6]),(0,[z0,z1,z759,z3,z5,z6])],[(0,[z7,z52,z53,z3,z5,z6]),(0,[z9,z0,z3,z5,z6,z231])],[(0,[z9,z0,z1,z760,z5,z6]),(0,[z9,z127,z0,z3,z5,z414]),(0,[z337,z0,z1,z74,z5,z199])],[(0,[z0,z1,z761,z3,z5,z6]),(0,[z9,z0,z762,z3,z5,z6]),(0,[z9,z0,z67,z91,z5,z6]),(0,[z763,z9,z0,z1,z3,z5])]],
   [[(0,[z7,z0,z67,z3,z5,z6]),(0,[z0,z1,z117,z3,z5,z6]),(0,[z9,z0,z764,z1,z5,z6]),(0,[z9,z0,z765,z1,z5,z6])],[(0,[z58,z1,z3,z5,z6,z164]),(0,[z9,z1,z3,z5,z6,z766])],[(0,[z0,z1,z3,z60,z6,z83]),(0,[z11,z117,z3,z66,z5,z6]),(0,[z9,z108,z1,z3,z5,z766])],[(0,[z9,z0,z3,z767,z5,z6]),(0,[z82,z9,z0,z1,z5,z132])],[(0,[z7,z64,z1,z3,z5,z6]),(0,[z12,z7,z245,z1,z5,z6]),(0,[z7,z0,z85,z3,z86,z5]),(0,[z106,z58,z0,z1,z6,z70]),(0,[z58,z1,z175,z3,z5,z6]),(0,[z9,z0,z1,z3,z768,z6])],[(0,[z7,z0,z3,z5,z6,z92]),(0,[z9,z0,z3,z5,z6,z769]),(0,[z9,z0,z1,z3,z5,z770]),(0,[z9,z0,z1,z3,z5,z771]),(0,[z9,z0,z1,z772,z3,z5]),(0,[z552,z9,z127,z0,z3,z5]),(0,[z9,z0,z1,z3,z773,z5])],[(0,[z9,z0,z1,z3,z774,z6]),(0,[z106,z9,z220,z0,z1,z6])],[(0,[z96,z9,z1,z3,z5,z43]),(0,[z9,z0,z1,z3,z775,z6]),(0,[z9,z0,z1,z3,z5,z776])]],
   [[(0,[z7,z0,z1,z3,z5,z6]),(0,[z7,z1,z98,z3,z5,z6]),(0,[z264,z96,z1,z3,z5,z6]),(0,[z9,z52,z3,z5,z6,z620]),(0,[z777,z0,z1,z3,z5,z6]),(0,[z9,z257,z1,z3,z6,z778]),(0,[z779,z0,z1,z3,z5,z6]),(0,[z9,z134,z0,z3,z5,z43])],[(0,[z7,z298,z0,z3,z6,z42]),(0,[z9,z0,z1,z780,z3,z5]),(0,[z0,z1,z3,z5,z6,z248]),(0,[z9,z0,z1,z5,z781,z6]),(0,[z9,z782,z0,z1,z5,z6]),(0,[z106,z576,z9,z0,z1,z6]),(0,[z0,z1,z3,z5,z6,z783])],[(0,[z58,z208,z0,z1,z5,z6]),(0,[z58,z1,z3,z5,z6,z201]),(0,[z22,z9,z23,z0,z5,z6]),(0,[z784,z0,z1,z3,z5,z6])],[(0,[z0,z155,z785,z3,z5,z6]),(0,[z9,z0,z786,z3,z5,z6]),(0,[z0,z1,z3,z787,z6,z83]),(0,[z14,z0,z1,z3,z5,z97]),(0,[z106,z9,z0,z1,z6,z70]),(0,[z9,z0,z3,z163,z158,z232])],[(0,[z7,z0,z1,z5,z116,z6]),(0,[z0,z785,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z788]),(0,[z96,z1,z113,z3,z5,z6]),(0,[z789,z0,z1,z3,z5,z6])],[(0,[z7,z13,z1,z4,z5,z6]),(0,[z9,z0,z1,z3,z5,z790]),(0,[z9,z52,z0,z3,z5,z262]),(0,[z333,z9,z0,z448,z3,z6]),(0,[z47,z9,z0,z125,z1,z5]),(0,[z791,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z3,z5,z792]),(0,[z793,z0,z1,z3,z5,z6]),(0,[z794,z0,z1,z3,z5,z6]),(0,[z795,z0,z1,z3,z5,z6])],[(0,[z7,z0,z125,z1,z5,z6]),(0,[z7,z1,z3,z5,z121,z6]),(0,[z9,z1,z3,z796,z5,z6]),(0,[z9,z0,z1,z3,z5,z797]),(0,[z0,z448,z2,z3,z5,z6]),(0,[z0,z1,z2,z45,z3,z5]),(0,[z9,z1,z3,z26,z6,z778])]],
   [[(0,[z9,z1,z798,z3,z5,z6]),(0,[z9,z0,z67,z152,z5,z6])],[(0,[z7,z127,z0,z1,z3,z5])],[(0,[z0,z1,z3,z5,z6,z270]),(0,[z9,z0,z1,z3,z5,z799]),(0,[z9,z0,z3,z5,z6,z800]),(0,[z9,z0,z3,z54,z6,z801]),(0,[z337,z0,z1,z203,z5,z6]),(0,[z802,z9,z0,z3,z5,z6])],[(0,[z9,z1,z3,z5,z122,z403]),(0,[z58,z0,z151,z152,z5,z6]),(0,[z58,z0,z3,z5,z6,z232]),(0,[z9,z0,z1,z3,z5,z803]),(0,[z9,z1,z3,z5,z804,z6]),(0,[z9,z0,z805,z3,z5,z6])],[(0,[z9,z806,z1,z3,z5,z6]),(0,[z96,z9,z1,z3,z86,z5]),(0,[z255,z0,z3,z5,z6,z232])],[(0,[z47,z7,z1,z74,z3,z5]),(0,[z7,z1,z3,z5,z6,z725]),(0,[z0,z1,z3,z5,z807,z6]),(0,[z0,z1,z62,z3,z5,z218]),(0,[z57,z0,z1,z78,z5,z6]),(0,[z808,z0,z1,z3,z5,z6]),(0,[z9,z809,z1,z3,z5,z6]),(0,[z810,z0,z1,z3,z5,z6])],[(0,[z0,z1,z811,z3,z5,z6]),(0,[z47,z7,z1,z3,z163,z5]),(0,[z9,z0,z1,z5,z812,z6]),(0,[z813,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z5,z814,z6])],[(0,[z7,z0,z1,z3,z723,z6]),(0,[z9,z0,z1,z815,z5,z6]),(0,[z9,z0,z816,z3,z5,z6]),(0,[z9,z0,z85,z3,z86,z5]),(0,[z817,z0,z1,z3,z5,z6])]],
   [[(0,[z818,z0,z1,z3,z5,z6]),(0,[z9,z0,z3,z5,z6,z92]),(0,[z0,z1,z74,z5,z199,z204])],[(0,[z368,z47,z7,z1,z3,z5]),(0,[z9,z0,z819,z3,z5,z6]),(0,[z174,z1,z3,z5,z6,z248]),(0,[z820,z58,z0,z1,z3,z5]),(1,[z9,z0,z3,z5,z821])],[(0,[z82,z58,z0,z1,z5,z217]),(0,[z0,z1,z3,z357,z6,z83]),(0,[z9,z52,z425,z3,z5,z6])],[(0,[z9,z0,z1,z3,z5,z6]),(0,[z696,z0,z1,z3,z139,z5]),(0,[z822,z0,z1,z3,z5,z6])],[(0,[z7,z578,z1,z3,z5,z6]),(0,[z174,z732,z1,z3,z5,z6]),(0,[z257,z1,z3,z26,z6,z270]),(0,[z9,z0,z751,z152,z5,z6])],[(0,[z89,z0,z1,z3,z395,z6]),(0,[z58,z0,z370,z3,z5,z6]),(0,[z58,z0,z1,z91,z5,z6]),(0,[z823,z0,z1,z3,z5,z6]),(0,[z9,z208,z0,z1,z54,z6]),(0,[z9,z0,z1,z3,z5,z824])],[(0,[z9,z0,z1,z3,z5,z111]),(0,[z0,z1,z3,z5,z6,z99]),(0,[z825,z0,z1,z3,z5,z6]),(0,[z9,z0,z826,z1,z5,z6]),(1,[z9,z0,z1,z5,z824])],[(0,[z106,z7,z0,z1,z6,z70]),(0,[z9,z0,z827,z3,z5,z6]),(0,[z58,z732,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z828]),(0,[z9,z0,z370,z3,z185,z6]),(0,[z9,z0,z1,z3,z5,z829]),(0,[z9,z0,z1,z5,z830,z6]),(0,[z9,z0,z1,z5,z116,z6])]],
   [[(0,[z7,z0,z1,z3,z185,z6]),(0,[z9,z0,z1,z831,z5,z6]),(0,[z9,z13,z1,z4,z5,z6]),(0,[z9,z0,z1,z3,z6,z778]),(0,[z106,z9,z0,z1,z241,z6])],[(0,[z7,z184,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z744,z5]),(0,[z9,z0,z1,z3,z5,z832]),(0,[z468,z0,z1,z5,z6,z97]),(0,[z9,z0,z1,z833,z5,z6]),(0,[z11,z9,z0,z125,z5,z6]),(0,[z9,z0,z1,z834,z5,z6]),(0,[z835,z0,z1,z3,z5,z6])],[(0,[z7,z1,z3,z5,z122,z6]),(0,[z9,z0,z836,z3,z5,z6]),(0,[z371,z9,z3,z6,z414,z27]),(0,[z9,z0,z5,z295,z6,z414]),(0,[z9,z0,z67,z63,z203,z6]),(0,[z9,z0,z1,z203,z154,z6])],[(0,[z338,z0,z155,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z837]),(0,[z838,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z207]),(0,[z7,z208,z0,z1,z5,z6]),(0,[z0,z183,z1,z78,z5,z6]),(0,[z61,z0,z62,z3,z5,z218]),(0,[z9,z0,z3,z5,z6,z839]),(0,[z840,z0,z1,z3,z5,z6]),(0,[z371,z9,z1,z3,z6,z778]),(0,[z0,z1,z3,z5,z207,z246]),(0,[z841,z0,z1,z3,z5,z6]),(0,[z842,z0,z1,z3,z5,z6]),(0,[z843,z9,z0,z1,z5,z6]),(1,[z844,z9,z0,z1,z3])],[(0,[z9,z0,z1,z752,z3,z5]),(0,[z9,z0,z85,z3,z5,z346])],[(0,[z47,z7,z1,z3,z5,z123]),(0,[z186,z58,z0,z1,z3,z5]),(0,[z298,z58,z0,z3,z6,z42]),(0,[z127,z0,z1,z3,z5,z246]),(0,[z9,z23,z0,z3,z462,z6])],[(0,[z9,z0,z1,z3,z845,z6]),(0,[z96,z338,z1,z3,z5,z6]),(0,[z846,z9,z1,z3,z5,z6]),(0,[z9,z0,z755,z1,z5,z6])]],
   [[(0,[z9,z0,z1,z847,z5,z6]),(0,[z662,z9,z0,z3,z5,z43]),(0,[z552,z0,z3,z5,z6,z246]),(0,[z9,z1,z3,z5,z6,z848])],[(0,[z7,z0,z1,z753,z5,z6]),(0,[z186,z9,z13,z1,z4,z5]),(0,[z0,z1,z849,z3,z5,z6])],[(0,[z58,z0,z1,z5,z288,z6]),(0,[z9,z0,z1,z850,z5,z6]),(0,[z9,z13,z1,z45,z4,z5]),(0,[z9,z0,z1,z3,z851,z6])],[(0,[z9,z0,z1,z852,z5,z6])],[(0,[z9,z0,z1,z853,z5,z6]),(0,[z9,z0,z1,z743,z5,z6]),(0,[z9,z0,z1,z854,z5,z6]),(0,[z9,z0,z855,z3,z5,z6])],[(0,[z7,z0,z3,z5,z6,z231]),(0,[z856,z0,z1,z3,z5,z6]),(0,[z7,z0,z3,z5,z6,z232]),(0,[z165,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z857]),(0,[z9,z0,z1,z3,z5,z858]),(0,[z9,z3,z796,z66,z5,z6]),(0,[z9,z0,z3,z5,z6,z859])],[(0,[z9,z0,z860,z1,z3,z6]),(0,[z9,z0,z1,z3,z861,z6])],[(0,[z33,z844,z9,z0,z1,z3])]],
   [[(0,[z61,z0,z109,z3,z5,z6]),(0,[z9,z0,z1,z203,z5,z411]),(0,[z9,z0,z862,z3,z5,z6]),(0,[z333,z9,z13,z0,z1,z6])],[(0,[z9,z0,z1,z3,z863,z6]),(0,[z0,z155,z3,z399,z5,z6]),(0,[z0,z1,z864,z3,z5,z6]),(0,[z368,z844,z9,z0,z1,z3])],[(0,[z9,z0,z865,z3,z5,z6]),(0,[z0,z1,z170,z3,z5,z6]),(0,[z100,z0,z1,z113,z5,z6]),(0,[z44,z0,z1,z3,z5,z413]),(0,[z57,z221,z0,z1,z5,z6])],[(0,[z7,z561,z1,z3,z5,z6]),(0,[z9,z0,z1,z866,z5,z6]),(0,[z867,z0,z1,z3,z5,z6]),(0,[z52,z53,z170,z3,z5,z6]),(0,[z12,z9,z245,z1,z5,z6]),(0,[z47,z9,z1,z3,z5,z766]),(0,[z868,z0,z1,z3,z5,z6]),(0,[z869,z0,z1,z3,z5,z6])],[(0,[z552,z58,z0,z3,z5,z6]),(0,[z58,z0,z1,z3,z5,z111]),(1,[z0,z1,z743,z5,z6]),(0,[z870,z0,z1,z3,z5,z6])],[(0,[z96,z82,z9,z1,z3,z5]),(0,[z186,z41,z0,z1,z3,z5]),(0,[z388,z0,z1,z5,z6,z246]),(0,[z9,z108,z0,z3,z5,z232]),(0,[z9,z0,z871,z3,z5,z6])],[(0,[z7,z1,z3,z5,z6,z248])],[(0,[z47,z7,z1,z3,z5,z641]),(0,[z7,z0,z1,z91,z5,z6]),(0,[z7,z178,z1,z3,z5,z6]),(0,[z872,z0,z1,z3,z5,z6]),(0,[z9,z1,z3,z6,z778,z27]),(0,[z251,z0,z3,z5,z6,z414]),(0,[z9,z0,z67,z5,z199,z6])]],
   [[(0,[z0,z1,z3,z5,z219,z97])],[(0,[z7,z186,z0,z1,z3,z5]),(0,[z7,z732,z1,z3,z5,z6])],[(0,[z8,z58,z0,z3,z5,z43]),(0,[z9,z0,z3,z5,z6,z873]),(0,[z874,z0,z1,z3,z5,z6]),(0,[z875,z0,z1,z3,z5,z6]),(0,[z531,z0,z1,z3,z86,z5]),(0,[z876,z0,z1,z3,z5,z6])],[(0,[z9,z0,z877,z3,z5,z6]),(0,[z58,z0,z1,z3,z5,z262]),(0,[z0,z1,z3,z5,z787,z6]),(0,[z0,z1,z3,z5,z6,z878]),(0,[z9,z0,z1,z5,z260,z6])],[(0,[z47,z7,z1,z3,z5,z122]),(0,[z9,z0,z1,z3,z5,z879]),(0,[z9,z0,z880,z3,z5,z6])],[(0,[z354,z9,z0,z3,z6,z42])],[(0,[z7,z0,z1,z3,z5,z792]),(0,[z881,z0,z1,z3,z5,z6]),(0,[z106,z9,z0,z1,z332,z6]),(0,[z9,z882,z1,z3,z5,z6]),(0,[z11,z9,z173,z3,z5,z6]),(0,[z883,z0,z1,z3,z5,z6])],[(0,[z12,z473,z245,z1,z5,z6]),(0,[z9,z0,z3,z5,z6,z884])]],
   [[(0,[z58,z0,z1,z63,z203,z6]),(0,[z885,z0,z1,z3,z5,z6]),(0,[z9,z0,z3,z5,z207,z414]),(0,[z9,z0,z151,z152,z5,z6]),(0,[z0,z1,z3,z5,z6,z886]),(0,[z9,z0,z3,z5,z6,z232])],[(0,[z7,z48,z1,z3,z5,z6]),(0,[z7,z49,z1,z3,z5,z6]),(0,[z287,z0,z1,z3,z60,z6]),(0,[z58,z0,z1,z74,z5,z199]),(0,[z58,z1,z356,z3,z5,z6]),(0,[z44,z0,z1,z3,z5,z404]),(0,[z9,z0,z1,z887,z5,z6]),(0,[z9,z0,z1,z3,z5,z888]),(0,[z9,z0,z549,z3,z54,z6])],[(0,[z0,z1,z3,z5,z6,z889]),(0,[z0,z1,z3,z5,z6,z226]),(0,[z9,z0,z1,z5,z890,z6]),(0,[z891,z0,z1,z3,z5,z6]),(0,[z333,z9,z0,z1,z45,z3]),(0,[z0,z1,z3,z5,z6,z892]),(0,[z82,z9,z0,z1,z5,z824]),(0,[z844,z9,z0,z1,z3,z6])],[(0,[z7,z282,z1,z3,z5,z6]),(0,[z96,z9,z1,z74,z3,z5]),(0,[z353,z1,z3,z5,z122,z6]),(0,[z22,z9,z23,z0,z462,z6])],[(0,[z7,z0,z1,z5,z288,z6]),(0,[z0,z1,z113,z5,z597,z6]),(0,[z9,z108,z1,z3,z5,z410])],[(0,[z0,z1,z893,z3,z5,z6]),(0,[z9,z894,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z895]),(0,[z9,z0,z1,z5,z199,z136])],[(0,[z7,z0,z1,z5,z812,z6]),(0,[z11,z9,z426,z3,z5,z6]),(0,[z9,z52,z53,z3,z384,z5]),(0,[z9,z0,z1,z3,z5,z896])],[(0,[z58,z674,z1,z3,z5,z6]),(0,[z897,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z203,z6,z720])]],
   [[(0,[z9,z0,z1,z3,z898,z6]),(0,[z0,z1,z2,z3,z185,z6]),(0,[z9,z23,z0,z1,z202,z6])],[(0,[z9,z0,z1,z899,z5,z6]),(0,[z9,z0,z1,z3,z900,z6]),(0,[z338,z0,z521,z3,z5,z6]),(0,[z563,z0,z1,z3,z5,z97]),(0,[z9,z0,z1,z3,z901,z5])],[(0,[z9,z0,z370,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z902]),(0,[z9,z0,z1,z91,z5,z6])],[(0,[z0,z1,z3,z5,z6,z246]),(0,[z9,z0,z903,z3,z5,z6])],[(0,[z9,z732,z1,z3,z5,z6]),(0,[z9,z0,z904,z3,z5,z6]),(0,[z61,z0,z62,z3,z5,z6]),(0,[z0,z3,z5,z6,z246,z414]),(0,[z844,z9,z0,z1,z3,z163])],[(0,[z7,z58,z1,z3,z5,z6]),(0,[z12,z245,z1,z487,z5,z6]),(0,[z0,z1,z3,z5,z6,z905])],[(0,[z322,z0,z109,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z111]),(0,[z9,z1,z3,z5,z6,z906]),(0,[z907,z9,z1,z3,z5,z6]),(0,[z9,z908,z1,z3,z5,z6]),(0,[z9,z23,z0,z751,z5,z6])],[(0,[z0,z732,z1,z3,z5,z6]),(0,[z58,z388,z0,z1,z5,z6]),(0,[z9,z0,z909,z1,z5,z6]),(0,[z9,z13,z370,z4,z5,z6]),(0,[z910,z0,z1,z3,z5,z6]),(0,[z911,z0,z1,z3,z5,z6])]],
   [[(0,[z9,z0,z1,z912,z3,z5]),(1,[z9,z1,z3,z5,z766])],[(0,[z7,z192,z1,z3,z5,z6]),(0,[z7,z1,z3,z5,z6,z118]),(0,[z58,z0,z1,z5,z260,z6]),(0,[z58,z0,z290,z3,z5,z6]),(0,[z89,z468,z0,z1,z6,z83]),(0,[z0,z1,z352,z3,z5,z97]),(0,[z9,z0,z1,z3,z384,z5]),(0,[z913,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z5,z914,z6]),(0,[z106,z9,z23,z0,z6,z42])],[(0,[z9,z0,z1,z915,z3,z5]),(0,[z9,z0,z916,z3,z5,z6]),(0,[z255,z0,z290,z3,z5,z6])],[(0,[z9,z0,z3,z5,z6,z917]),(0,[z0,z1,z3,z5,z360,z97]),(0,[z9,z0,z1,z3,z5,z918]),(0,[z9,z0,z1,z5,z6,z824])],[(1,[z732,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z919]),(0,[z22,z9,z23,z0,z202,z6]),(0,[z920,z0,z1,z3,z5,z6]),(0,[z9,z0,z921,z3,z5,z6])],[(0,[z47,z9,z1,z3,z5,z123]),(0,[z9,z0,z1,z5,z922,z6]),(0,[z9,z388,z0,z1,z5,z207])],[(0,[z9,z0,z1,z3,z5,z923]),(0,[z47,z58,z1,z3,z5,z32]),(0,[z9,z0,z448,z45,z3,z5]),(0,[z9,z0,z151,z570,z5,z6])],[(0,[z9,z0,z1,z3,z159,z5]),(0,[z9,z0,z1,z5,z288,z6]),(0,[z9,z0,z1,z5,z924,z6]),(0,[z552,z9,z0,z3,z5,z207]),(0,[z0,z1,z3,z5,z6,z925]),(0,[z926,z0,z1,z3,z5,z6]),(0,[z927,z0,z1,z3,z5,z6])]],
   [[(0,[z473,z0,z1,z3,z5,z6]),(0,[z11,z9,z0,z3,z5,z262]),(0,[z371,z9,z1,z3,z207,z27])],[(0,[z58,z0,z1,z3,z5,z411]),(0,[z928,z9,z0,z1,z5,z6]),(0,[z297,z0,z1,z3,z5,z97]),(0,[z9,z0,z1,z334,z203,z6]),(0,[z9,z0,z3,z6,z801,z42]),(0,[z9,z0,z85,z3,z5,z443]),(0,[z929,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z63,z203,z6]),(0,[z9,z0,z1,z203,z324,z6]),(0,[z9,z0,z1,z930,z5,z6]),(0,[z0,z1,z931,z3,z5,z6])],[(0,[z9,z53,z3,z796,z5,z6]),(0,[z9,z13,z755,z1,z5,z6])],[(0,[z7,z0,z1,z853,z5,z6]),(0,[z9,z0,z1,z3,z932,z6])],[(0,[z0,z1,z3,z5,z933,z6]),(0,[z9,z0,z934,z3,z5,z6]),(0,[z9,z52,z53,z3,z5,z262]),(0,[z935,z0,z1,z3,z5,z6])],[(0,[z58,z0,z1,z5,z295,z6]),(0,[z936,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z937])],[(0,[z9,z0,z1,z5,z938,z6]),(0,[z0,z1,z939,z3,z5,z6])]],
   [[(0,[z7,z257,z1,z3,z26,z6]),(0,[z9,z0,z1,z3,z5,z940]),(0,[z0,z1,z3,z5,z6,z941]),(0,[z942,z0,z1,z3,z5,z6])],[(0,[z7,z82,z0,z1,z5,z217]),(0,[z7,z177,z1,z3,z5,z6]),(0,[z89,z0,z1,z288,z6,z83]),(0,[z371,z9,z1,z295,z6,z27]),(0,[z9,z0,z634,z3,z5,z43])],[(0,[z7,z0,z865,z3,z5,z6]),(0,[z100,z0,z1,z743,z5,z6]),(0,[z9,z943,z1,z3,z5,z6]),(0,[z8,z9,z0,z3,z5,z821])],[(0,[z264,z0,z1,z3,z5,z450]),(0,[z820,z9,z0,z1,z3,z5]),(0,[z9,z0,z3,z5,z6,z801])],[(0,[z9,z0,z1,z5,z295,z207]),(0,[z47,z1,z3,z5,z226,z32]),(0,[z82,z9,z0,z1,z5,z217])],[],[(0,[z47,z7,z1,z3,z5,z6]),(0,[z9,z0,z3,z5,z6,z944]),(0,[z47,z9,z0,z3,z5,z231]),(0,[z9,z0,z3,z536,z6,z42])],[(0,[z7,z382,z1,z3,z5,z6]),(0,[z58,z0,z1,z3,z384,z5]),(0,[z96,z1,z62,z3,z5,z6]),(0,[z44,z468,z0,z1,z5,z6]),(0,[z9,z945,z0,z1,z5,z6]),(0,[z41,z0,z1,z45,z3,z5])]],
   [[(0,[z0,z1,z3,z5,z6,z946]),(0,[z9,z0,z1,z3,z5,z262]),(0,[z9,z0,z1,z947,z5,z6]),(0,[z552,z251,z0,z3,z5,z6]),(0,[z948,z0,z1,z3,z5,z6]),(0,[z9,z0,z63,z203,z6,z92])],[(0,[z7,z388,z0,z1,z5,z6]),(0,[z9,z0,z949,z3,z5,z6]),(0,[z9,z0,z1,z3,z950,z6]),(0,[z249,z0,z1,z3,z5,z6]),(0,[z9,z0,z951,z3,z5,z6]),(0,[z44,z0,z1,z3,z139,z5]),(0,[z9,z0,z94,z3,z258,z6]),(0,[z0,z1,z3,z5,z6,z952])],[(0,[z400,z58,z1,z3,z5,z6]),(0,[z58,z0,z1,z3,z462,z6]),(0,[z9,z0,z953,z3,z5,z6]),(0,[z9,z0,z751,z151,z5,z6])],[(0,[z7,z0,z1,z5,z260,z6]),(0,[z7,z0,z290,z3,z5,z6]),(0,[z954,z0,z1,z3,z5,z6]),(0,[z9,z0,z955,z3,z5,z6]),(0,[z9,z0,z1,z3,z956,z6]),(0,[z9,z0,z1,z957,z5,z6]),(0,[z958,z0,z1,z3,z5,z6])],[(0,[z353,z0,z1,z3,z5,z6]),(0,[z9,z1,z3,z5,z6,z959]),(0,[z9,z0,z960,z3,z5,z6]),(0,[z9,z0,z961,z3,z5,z6]),(1,[z9,z0,z751,z5,z6]),(0,[z9,z0,z3,z5,z821,z43]),(0,[z9,z0,z1,z3,z5,z821]),(0,[z844,z9,z0,z1,z3,z158])],[(0,[z141,z7,z1,z3,z5,z6]),(0,[z58,z0,z1,z3,z159,z5]),(0,[z962,z9,z0,z1,z5,z6]),(0,[z9,z0,z1,z74,z308,z5]),(0,[z9,z0,z3,z5,z612,z43]),(0,[z963,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z63,z203,z6]),(0,[z0,z1,z3,z5,z6,z964]),(0,[z0,z1,z3,z5,z6,z965])],[(0,[z58,z622,z1,z3,z5,z6]),(0,[z368,z33,z58,z0,z1,z3]),(0,[z251,z127,z0,z1,z3,z5]),(0,[z966,z9,z0,z3,z5,z6]),(0,[z9,z0,z94,z3,z492,z6]),(0,[z9,z0,z1,z74,z5,z199])],[(0,[z58,z0,z1,z967,z5,z6]),(0,[z215,z0,z1,z3,z384,z5]),(0,[z0,z3,z5,z6,z99,z232])]],
   [[(0,[z212,z0,z1,z267,z5,z6]),(0,[z7,z0,z151,z152,z5,z6]),(0,[z186,z9,z0,z1,z3,z5]),(0,[z9,z108,z382,z1,z3,z5]),(0,[z968,z0,z1,z3,z5,z6]),(0,[z298,z9,z0,z3,z6,z42])],[(0,[z7,z0,z1,z969,z5,z6]),(0,[z47,z7,z1,z3,z5,z32]),(0,[z9,z0,z970,z3,z5,z6]),(0,[z9,z0,z1,z74,z5,z597]),(0,[z44,z0,z1,z3,z971,z5]),(0,[z972,z0,z1,z3,z5,z6]),(0,[z9,z0,z93,z3,z86,z5]),(0,[z9,z1,z3,z5,z766,z32]),(0,[z9,z0,z1,z202,z199,z6])],[(0,[z9,z0,z973,z3,z5,z6]),(0,[z974,z0,z1,z3,z5,z6])],[(0,[z7,z253,z3,z5,z122,z6]),(0,[z7,z1,z3,z5,z6,z410]),(0,[z7,z0,z1,z3,z5,z411]),(0,[z0,z1,z2,z3,z5,z6]),(0,[z181,z58,z1,z3,z5,z6]),(0,[z11,z58,z3,z66,z5,z6]),(0,[z9,z0,z1,z975,z5,z6]),(0,[z0,z1,z3,z5,z6,z976]),(0,[z9,z257,z1,z3,z26,z6]),(0,[z977,z9,z0,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z978]),(0,[z9,z0,z3,z796,z5,z6]),(1,[z9,z1,z3,z6,z778]),(0,[z979,z9,z0,z1,z5,z6]),(0,[z0,z1,z980,z3,z5,z6])],[(0,[z9,z0,z981,z1,z5,z6]),(0,[z9,z0,z1,z982,z5,z6]),(0,[z983,z0,z1,z3,z5,z6]),(0,[z0,z1,z984,z3,z5,z6])],[(0,[z0,z1,z3,z5,z6,z985]),(0,[z0,z3,z5,z6,z248,z231]),(0,[z844,z9,z0,z1,z3,z5])],[(0,[z9,z0,z1,z3,z5,z986]),(0,[z987,z0,z1,z3,z5,z6])]],
   [[(0,[z264,z7,z1,z3,z5,z6]),(0,[z7,z0,z1,z5,z295,z6]),(0,[z371,z58,z1,z3,z6,z27]),(0,[z100,z0,z1,z113,z5,z111]),(0,[z988,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z899,z5,z6]),(0,[z7,z425,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z989]),(0,[z990,z0,z1,z3,z5,z6]),(0,[z47,z9,z1,z3,z5,z242]),(0,[z106,z9,z0,z1,z6,z483])],[(0,[z7,z0,z370,z3,z5,z6]),(0,[z7,z1,z426,z3,z5,z6]),(0,[z9,z0,z1,z3,z991,z6]),(0,[z11,z9,z3,z66,z5,z6]),(0,[z9,z0,z1,z3,z5,z992]),(0,[z9,z0,z3,z5,z6,z993]),(0,[z9,z0,z1,z994,z5,z6]),(0,[z0,z1,z3,z5,z6,z995])],[(0,[z7,z387,z1,z3,z5,z6]),(0,[z9,z0,z1,z996,z5,z6]),(0,[z9,z0,z997,z3,z5,z6]),(0,[z58,z0,z1,z3,z202,z6]),(0,[z9,z0,z1,z3,z5,z998]),(0,[z999,z9,z0,z1,z5,z6]),(0,[z9,z0,z1,z3,z1000,z6]),(1,[z9,z755,z1,z5,z6]),(0,[z9,z23,z0,z549,z5,z6]),(0,[z106,z9,z0,z3,z6,z92])],[(0,[z9,z0,z1,z3,z5,z1001]),(0,[z9,z388,z0,z1,z5,z6]),(0,[z9,z0,z151,z3,z462,z6])],[(0,[z100,z0,z1,z267,z5,z6]),(0,[z476,z0,z183,z1,z5,z6]),(0,[z58,z0,z3,z5,z6,z414]),(0,[z9,z52,z3,z796,z5,z6])],[(0,[z552,z9,z0,z3,z5,z6]),(0,[z9,z388,z257,z0,z1,z6]),(0,[z9,z0,z290,z3,z5,z6]),(0,[z9,z208,z0,z1,z6,z42])],[(0,[z9,z0,z1,z3,z5,z1002]),(0,[z9,z0,z1003,z1,z5,z6]),(0,[z9,z0,z125,z1,z139,z5]),(0,[z0,z1,z170,z3,z5,z262]),(0,[z9,z0,z1004,z3,z5,z6]),(0,[z9,z108,z1,z98,z3,z5])]],
   [[(0,[z9,z0,z1,z3,z5,z1005]),(0,[z9,z0,z1006,z3,z5,z6]),(0,[z9,z0,z1,z3,z971,z5]),(0,[z9,z0,z3,z5,z654,z43]),(0,[z9,z0,z3,z5,z6,z1007]),(0,[z106,z9,z0,z1,z6,z653])],[(0,[z7,z682,z1,z3,z5,z6]),(0,[z0,z1,z3,z1008,z5,z6]),(0,[z7,z0,z1,z3,z384,z5]),(0,[z371,z9,z388,z0,z1,z6]),(0,[z251,z0,z1,z3,z5,z207]),(0,[z9,z0,z1009,z3,z5,z6])],[(0,[z0,z1,z3,z5,z6,z1010]),(0,[z9,z0,z1,z3,z5,z1011]),(0,[z9,z0,z1,z5,z1012,z6])],[(0,[z9,z0,z1,z3,z1013,z6]),(0,[z0,z1,z3,z5,z6,z1014])],[(0,[z7,z1,z3,z5,z219,z6]),(0,[z7,z0,z1,z3,z462,z6]),(0,[z7,z37,z1,z3,z5,z6]),(0,[z9,z0,z1,z969,z5,z6]),(0,[z96,z14,z1,z3,z5,z97]),(0,[z11,z165,z3,z66,z5,z6]),(0,[z0,z1,z3,z5,z6,z1015]),(0,[z1016,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z1017,z5,z6]),(0,[z8,z9,z0,z3,z5,z43])],[],[(0,[z9,z0,z1,z3,z5,z411]),(0,[z215,z0,z1,z3,z5,z262])],[(0,[z9,z0,z1,z3,z5,z978]),(0,[z7,z0,z1,z3,z159,z5]),(0,[z333,z58,z0,z1,z3,z6]),(0,[z61,z0,z785,z3,z5,z6]),(0,[z0,z1,z490,z3,z5,z97]),(0,[z0,z1,z1018,z3,z5,z6])]],
   [[(0,[z7,z22,z23,z0,z5,z6]),(0,[z9,z1,z3,z5,z6,z1019]),(1,[z0,z1,z3,z971,z5]),(0,[z1020,z0,z1,z3,z5,z6]),(0,[z9,z1021,z0,z1,z3,z5])],[(0,[z9,z0,z1,z5,z1022,z6]),(0,[z9,z0,z1,z1023,z5,z6]),(0,[z1024,z0,z1,z3,z5,z6]),(0,[z9,z208,z0,z94,z54,z6])],[(0,[z310,z58,z1,z3,z5,z6]),(0,[z58,z0,z1,z45,z3,z5]),(0,[z9,z755,z1,z4,z5,z6]),(0,[z333,z9,z13,z1,z4,z6]),(0,[z1025,z0,z1,z3,z5,z6]),(0,[z9,z0,z1026,z3,z5,z6]),(0,[z9,z0,z1027,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z1028]),(0,[z82,z9,z0,z1,z202,z6]),(0,[z9,z23,z0,z5,z31,z6])],[(0,[z9,z0,z1,z5,z295,z6]),(0,[z1029,z0,z1,z3,z5,z6]),(0,[z1030,z0,z1,z3,z5,z6]),(0,[z143,z9,z0,z1,z163,z158])],[(0,[z106,z9,z0,z1,z5,z411]),(0,[z1031,z0,z1,z3,z5,z6])],[(0,[z96,z58,z1,z3,z5,z6]),(0,[z9,z0,z3,z86,z5,z821])],[(0,[z11,z7,z3,z66,z5,z6]),(0,[z0,z1,z3,z971,z5,z97]),(0,[z333,z9,z0,z1,z3,z6]),(0,[z9,z0,z1,z203,z277,z6]),(0,[z1032,z0,z1,z3,z5,z6]),(0,[z9,z0,z125,z94,z5,z6]),(0,[z0,z1,z3,z5,z6,z1033])],[(0,[z14,z0,z1,z3,z971,z5]),(0,[z9,z0,z448,z3,z185,z6])]],
   [[(0,[z9,z0,z1034,z1,z5,z6]),(0,[z0,z785,z62,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z1035]),(0,[z96,z24,z1,z3,z5,z6]),(0,[z9,z1,z3,z5,z6,z778]),(0,[z0,z1,z3,z5,z6,z1036]),(0,[z9,z0,z1,z163,z116,z158])],[(0,[z58,z1,z545,z3,z5,z6])],[(0,[z0,z1,z3,z139,z5,z450]),(0,[z9,z0,z1,z74,z5,z824])],[(0,[z371,z7,z1,z3,z6,z27]),(0,[z9,z0,z1,z1037,z5,z6]),(0,[z1038,z0,z1,z3,z5,z6])],[(0,[z96,z9,z1,z3,z5,z6]),(0,[z58,z0,z253,z3,z5,z6]),(0,[z58,z0,z1,z3,z163,z158]),(0,[z9,z0,z1,z3,z5,z1039]),(0,[z9,z1,z3,z5,z6,z1040]),(0,[z9,z0,z1,z5,z824,z217])],[(0,[z7,z0,z1,z3,z202,z6]),(0,[z9,z0,z1,z3,z5,z1041]),(0,[z9,z0,z1,z3,z5,z1042]),(0,[z1043,z9,z0,z1,z3,z5]),(0,[z255,z0,z1,z3,z163,z158])],[(0,[z1044,z0,z1,z3,z5,z6]),(0,[z58,z0,z1,z1045,z5,z6]),(0,[z333,z41,z0,z1,z3,z6])],[(0,[z7,z0,z3,z5,z6,z414]),(0,[z57,z0,z1,z551,z5,z6]),(0,[z7,z507,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z1046]),(0,[z9,z0,z785,z3,z5,z6]),(0,[z1047,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z462,z6]),(0,[z9,z0,z1,z3,z1048,z6])]],
   [[(0,[z7,z0,z1,z3,z5,z262]),(0,[z9,z1049,z0,z1,z3,z5]),(0,[z9,z0,z1,z3,z5,z1050]),(0,[z333,z186,z9,z0,z1,z3]),(0,[z9,z0,z1051,z3,z5,z6])],[(0,[z9,z0,z3,z5,z6,z1052]),(0,[z9,z108,z0,z125,z1,z5]),(0,[z9,z0,z751,z3,z5,z6]),(0,[z1053,z0,z1,z3,z5,z6])],[(0,[z47,z7,z82,z1,z3,z5]),(0,[z58,z0,z1,z1054,z5,z6]),(0,[z0,z1,z743,z3,z5,z6]),(0,[z9,z0,z1,z3,z163,z389]),(0,[z8,z9,z0,z125,z5,z43])],[(0,[z143,z58,z0,z1,z5,z6]),(0,[z259,z0,z1,z3,z5,z97]),(0,[z9,z0,z1055,z3,z5,z6]),(0,[z9,z1056,z1,z3,z5,z6]),(0,[z9,z0,z1,z5,z1057,z6]),(0,[z9,z1058,z0,z1,z3,z5])],[(0,[z9,z0,z1,z967,z5,z6]),(0,[z9,z0,z1,z3,z1059,z6]),(0,[z333,z12,z9,z0,z1,z6]),(0,[z298,z9,z0,z3,z6,z801]),(0,[z1060,z9,z1,z3,z5,z6])],[(0,[z1061,z9,z0,z1,z3,z6]),(0,[z100,z0,z1,z113,z5,z411]),(0,[z106,z9,z0,z1,z562,z6]),(0,[z9,z108,z253,z3,z5,z122]),(0,[z0,z253,z3,z5,z6,z248]),(0,[z9,z0,z1,z3,z6,z720])],[(0,[z7,z161,z1,z3,z5,z6]),(0,[z7,z0,z1,z74,z5,z199]),(0,[z1062,z0,z1,z3,z5,z6]),(1,[z9,z0,z1,z6,z720]),(0,[z1063,z0,z1,z3,z5,z6])],[(1,[z0,z785,z3,z5,z6]),(0,[z1064,z0,z1,z3,z5,z6]),(0,[z1065,z0,z1,z3,z5,z6]),(0,[z9,z0,z1066,z1,z5,z6]),(0,[z1067,z0,z1,z3,z5,z6])]],
   [[(0,[z47,z9,z1,z3,z5,z32]),(0,[z1068,z0,z1,z3,z5,z6]),(0,[z318,z0,z253,z3,z5,z6]),(0,[z9,z0,z1069,z3,z5,z6]),(0,[z368,z33,z9,z0,z1,z3])],[(0,[z58,z617,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z1070]),(0,[z1071,z9,z0,z3,z5,z6])],[(0,[z1072,z7,z0,z1,z5,z6]),(0,[z333,z7,z0,z1,z3,z6]),(0,[z9,z0,z1,z3,z1073,z6])],[(0,[z58,z0,z67,z3,z5,z6]),(0,[z96,z14,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z1074])],[(0,[z96,z1,z3,z5,z6,z83]),(0,[z8,z9,z0,z5,z260,z43])],[(0,[z7,z0,z1,z3,z5,z1075]),(0,[z0,z1,z487,z3,z5,z6]),(0,[z1,z3,z5,z534,z6,z248]),(0,[z9,z0,z151,z598,z5,z6]),(0,[z12,z9,z1,z5,z6,z128]),(0,[z9,z0,z85,z3,z5,z821]),(0,[z106,z9,z0,z1,z6,z582])],[(0,[z7,z468,z0,z1,z5,z6]),(0,[z363,z0,z315,z3,z5,z6]),(0,[z0,z1,z1076,z3,z5,z6]),(0,[z1077,z9,z0,z1,z3,z6]),(0,[z9,z0,z1,z63,z31,z6])],[(0,[z694,z7,z1,z3,z5,z6]),(0,[z338,z0,z785,z3,z5,z6]),(0,[z82,z9,z0,z1,z5,z579])]],
   [[(0,[z251,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z1078]),(0,[z9,z0,z1,z3,z202,z6]),(0,[z8,z531,z0,z3,z5,z43])],[(0,[z9,z0,z1,z3,z5,z1079]),(0,[z1080,z0,z1,z3,z5,z6]),(0,[z1081,z9,z0,z1,z3,z6]),(0,[z9,z0,z1082,z3,z5,z6]),(0,[z47,z9,z0,z3,z5,z232]),(0,[z0,z1,z3,z5,z6,z1083]),(0,[z0,z1,z1084,z3,z5,z6])],[(0,[z351,z0,z1,z3,z5,z97]),(0,[z14,z1,z3,z5,z534,z97]),(0,[z9,z0,z3,z5,z6,z414]),(0,[z371,z1,z3,z6,z246,z27]),(0,[z9,z0,z751,z1,z5,z6]),(0,[z9,z23,z0,z67,z5,z6]),(0,[z1085,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z996,z5,z6]),(0,[z0,z1086,z1,z3,z5,z6]),(0,[z337,z0,z1,z3,z5,z6]),(0,[z0,z1,z170,z3,z384,z5]),(0,[z1087,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z1088]),(0,[z7,z0,z1,z3,z5,z1089]),(0,[z0,z1,z3,z139,z971,z5]),(0,[z186,z9,z0,z448,z3,z5]),(0,[z371,z251,z1,z3,z6,z27])],[(0,[z9,z0,z1,z1090,z5,z6]),(0,[z256,z0,z1,z10,z5,z6]),(0,[z0,z1,z3,z971,z5,z6]),(0,[z9,z0,z1,z1091,z5,z6]),(0,[z41,z0,z448,z3,z5,z6]),(0,[z108,z1,z3,z5,z122,z248])],[(0,[z7,z0,z253,z3,z5,z6]),(0,[z7,z0,z1,z3,z163,z158]),(0,[z9,z0,z1,z1092,z5,z6]),(0,[z1093,z0,z1,z3,z5,z6])],[]],
   [[(0,[z368,z7,z33,z0,z1,z3]),(0,[z7,z528,z1,z3,z5,z6])],[(0,[z1094,z0,z1,z3,z5,z6]),(0,[z9,z52,z3,z5,z6,z410]),(0,[z1095,z0,z1,z3,z5,z6]),(0,[z9,z1096,z0,z1,z3,z5]),(0,[z0,z1,z74,z3,z5,z204])],[(0,[z9,z1097,z1,z3,z5,z6]),(0,[z9,z0,z1,z1098,z5,z6]),(0,[z552,z9,z388,z0,z5,z6])],[(0,[z9,z0,z1,z3,z5,z1099]),(0,[z463,z0,z1,z3,z5,z219]),(0,[z89,z0,z1,z3,z6,z83]),(0,[z0,z1,z3,z5,z6,z1100]),(0,[z371,z9,z388,z1,z6,z27]),(0,[z9,z0,z1101,z3,z5,z6])],[(0,[z58,z1,z633,z3,z5,z6]),(0,[z96,z1,z3,z139,z5,z6]),(0,[z186,z9,z0,z1,z3,z185]),(0,[z0,z1,z1102,z3,z5,z6]),(0,[z1103,z0,z1,z3,z5,z6])],[(0,[z7,z96,z1,z3,z5,z6]),(0,[z1104,z0,z1,z3,z5,z6])],[(0,[z280,z7,z1,z3,z5,z6]),(0,[z58,z0,z713,z1,z5,z6]),(0,[z9,z127,z0,z1,z5,z295]),(0,[z9,z0,z1105,z3,z5,z6])],[(0,[z7,z101,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z721]),(0,[z89,z0,z1,z3,z787,z6]),(0,[z9,z0,z1,z45,z3,z5])]],
   [[(0,[z7,z0,z1,z3,z1106,z6]),(0,[z9,z0,z1,z3,z5,z1075]),(0,[z9,z0,z1107,z1,z5,z6])],[(0,[z468,z58,z0,z1,z5,z6]),(0,[z9,z0,z1,z3,z1108,z6]),(0,[z9,z755,z1,z3,z5,z6]),(0,[z12,z9,z755,z1,z5,z6]),(0,[z9,z0,z1,z3,z5,z766]),(0,[z1109,z0,z1,z3,z5,z6]),(0,[z9,z0,z1110,z3,z5,z6])],[(0,[z9,z1,z3,z5,z534,z6]),(0,[z531,z0,z1,z3,z5,z6]),(0,[z9,z0,z448,z3,z5,z6]),(0,[z186,z0,z1,z2,z3,z5])],[(0,[z13,z1,z2,z4,z5,z6]),(0,[z371,z552,z9,z3,z6,z27])],[(0,[z690,z7,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z204]),(0,[z0,z1,z3,z5,z6,z1111])],[(0,[z9,z0,z1112,z3,z5,z6]),(0,[z0,z315,z62,z3,z5,z6]),(0,[z9,z0,z1,z1113,z5,z6]),(0,[z47,z353,z1,z3,z5,z32])],[(0,[z409,z0,z1,z3,z5,z6]),(0,[z0,z1,z113,z10,z5,z6]),(0,[z9,z0,z1,z3,z5,z1114]),(0,[z1115,z9,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z1116,z6]),(0,[z1117,z0,z1,z3,z5,z6]),(0,[z9,z0,z63,z3,z6,z92])],[(0,[z9,z0,z1,z3,z5,z1088]),(0,[z9,z0,z1,z3,z5,z1089]),(0,[z9,z13,z448,z4,z5,z6]),(0,[z9,z0,z1,z5,z1118,z6])]],
   [[(0,[z69,z0,z1,z3,z395,z6]),(0,[z22,z58,z23,z0,z5,z6]),(0,[z338,z0,z1,z3,z5,z218]),(0,[z468,z9,z0,z1,z5,z6]),(0,[z9,z0,z125,z1,z5,z97]),(0,[z0,z1,z3,z5,z6,z1119]),(0,[z0,z290,z3,z5,z6,z99])],[(0,[z9,z0,z1120,z3,z5,z6]),(0,[z0,z1121,z1,z3,z5,z6]),(0,[z9,z0,z253,z3,z5,z6]),(1,[z9,z0,z3,z6,z801]),(0,[z9,z0,z1,z3,z163,z158])],[(0,[z58,z0,z1,z736,z5,z6]),(0,[z1122,z0,z1,z3,z5,z6]),(0,[z639,z9,z0,z3,z5,z43]),(0,[z371,z9,z1,z3,z6,z27])],[(0,[z58,z0,z1,z3,z185,z6]),(0,[z9,z0,z1,z1045,z5,z6]),(0,[z100,z0,z1,z5,z6,z480]),(0,[z0,z1,z5,z295,z6,z246]),(0,[z9,z0,z3,z602,z6,z42])],[(0,[z7,z8,z0,z3,z5,z43]),(0,[z106,z9,z0,z1,z6,z167])],[(0,[z9,z1123,z1,z3,z5,z6])],[(0,[z58,z0,z1,z3,z5,z218]),(0,[z9,z0,z1,z3,z5,z1124]),(0,[z9,z13,z624,z1,z5,z6]),(0,[z251,z388,z0,z1,z5,z6]),(0,[z9,z388,z0,z5,z6,z414]),(0,[z9,z0,z94,z3,z6,z801]),(0,[z1125,z0,z1,z3,z5,z6])],[(0,[z7,z1,z3,z455,z5,z6]),(0,[z58,z0,z1,z3,z5,z207]),(0,[z9,z0,z1,z1054,z5,z6]),(0,[z1126,z9,z1,z3,z5,z6]),(0,[z9,z0,z1,z5,z199,z824])]],
   [[(0,[z1127,z9,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z787,z6]),(1,[z9,z3,z796,z5,z6]),(0,[z11,z9,z3,z796,z5,z6])],[(0,[z499,z0,z1,z3,z5,z123]),(0,[z58,z0,z94,z3,z54,z6]),(0,[z57,z0,z1,z51,z5,z6]),(0,[z9,z1128,z1,z3,z5,z6])],[(0,[z7,z143,z0,z1,z5,z6]),(0,[z1129,z9,z0,z3,z5,z6]),(0,[z9,z0,z1,z3,z1130,z5]),(0,[z58,z108,z1,z3,z5,z122]),(0,[z0,z1,z743,z78,z5,z6]),(0,[z1131,z0,z1,z3,z5,z6])],[(0,[z336,z7,z1,z3,z5,z6]),(0,[z7,z624,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z1106,z6]),(0,[z41,z0,z1,z3,z5,z6]),(0,[z61,z0,z62,z3,z159,z5]),(0,[z0,z1,z3,z5,z6,z1132]),(0,[z1133,z0,z1,z3,z5,z6])],[(0,[z1134,z0,z1,z3,z5,z6])],[(0,[z9,z52,z53,z3,z5,z6]),(0,[z9,z0,z1,z3,z1135,z6])],[(0,[z58,z0,z1107,z1,z5,z6])],[(0,[z7,z552,z0,z3,z5,z6]),(0,[z9,z0,z1136,z3,z5,z6]),(0,[z82,z9,z0,z1,z5,z668]),(0,[z1137,z0,z1,z3,z5,z6]),(0,[z1138,z0,z1,z3,z5,z6])]],
   [[(0,[z58,z0,z448,z3,z5,z6]),(0,[z58,z0,z3,z5,z6,z231]),(0,[z58,z1,z3,z5,z534,z6]),(0,[z41,z13,z1,z4,z5,z6]),(0,[z0,z1,z3,z5,z6,z1139]),(0,[z9,z0,z67,z3,z5,z6]),(0,[z1140,z0,z1,z3,z5,z6]),(0,[z271,z9,z0,z3,z6,z42])],[(0,[z1072,z9,z0,z1,z5,z6]),(0,[z138,z0,z1,z3,z5,z97]),(0,[z47,z9,z436,z1,z3,z5]),(0,[z9,z0,z1,z1141,z3,z5]),(0,[z9,z0,z1,z3,z6,z801]),(0,[z1142,z9,z0,z1,z5,z6])],[(0,[z1,z3,z5,z122,z6,z725]),(0,[z9,z0,z1,z1143,z5,z6]),(0,[z44,z0,z1,z3,z250,z5])],[(0,[z1144,z9,z0,z1,z3,z5]),(0,[z9,z127,z388,z0,z1,z5]),(0,[z409,z257,z1,z3,z26,z6]),(0,[z82,z9,z0,z1,z590,z5]),(0,[z9,z1,z3,z5,z122,z766])],[(0,[z7,z29,z1,z3,z5,z6]),(0,[z621,z0,z1,z551,z5,z6]),(0,[z9,z0,z1,z3,z1145,z6]),(0,[z0,z1,z1146,z3,z5,z6])],[(0,[z7,z1,z3,z5,z6,z497]),(0,[z9,z1147,z1,z3,z5,z6]),(0,[z9,z13,z1,z185,z4,z6]),(0,[z186,z9,z0,z370,z3,z5]),(0,[z251,z0,z1,z5,z295,z6]),(0,[z9,z108,z3,z5,z122,z231])],[(0,[z7,z68,z1,z3,z5,z6]),(0,[z9,z23,z0,z80,z5,z6]),(0,[z9,z52,z0,z125,z5,z6]),(0,[z318,z108,z1,z3,z5,z122]),(0,[z9,z0,z146,z3,z6,z42]),(0,[z9,z0,z3,z5,z6,z821]),(0,[z9,z0,z1148,z3,z5,z6]),(0,[z106,z337,z0,z1,z5,z6]),(0,[z9,z0,z3,z5,z6,z1149])],[(0,[z1150,z0,z1,z3,z5,z6])]],
   [[(0,[z58,z0,z1,z3,z5,z770]),(0,[z1151,z9,z0,z3,z5,z6]),(0,[z333,z0,z1,z2,z3,z6]),(0,[z1152,z9,z0,z1,z3,z5]),(0,[z9,z0,z1,z3,z1153,z6])],[(0,[z47,z7,z1,z3,z5,z43]),(0,[z58,z538,z1,z3,z5,z6]),(0,[z36,z0,z1,z3,z139,z5]),(0,[z9,z23,z0,z91,z5,z6])],[(0,[z7,z417,z1,z3,z5,z6]),(0,[z298,z9,z0,z3,z393,z6]),(0,[z1154,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z1155])],[(0,[z9,z0,z1,z5,z1156,z6]),(0,[z0,z1,z1157,z3,z5,z6]),(0,[z1158,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z1159])],[(0,[z9,z0,z1160,z3,z5,z6]),(0,[z1161,z9,z0,z1,z3,z6]),(0,[z1162,z0,z1,z3,z5,z6]),(0,[z318,z0,z3,z5,z6,z231])],[(0,[z7,z0,z737,z3,z5,z6]),(0,[z7,z0,z1,z1090,z5,z6]),(0,[z44,z0,z1,z3,z5,z641])],[(0,[z9,z0,z1,z3,z1163,z6])],[(0,[z338,z0,z329,z3,z5,z6]),(0,[z11,z9,z3,z131,z5,z6]),(0,[z371,z9,z624,z1,z3,z6]),(0,[z9,z0,z125,z1,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 531) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 531).take 532) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1063).take 150) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1213)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [531, 532, 150] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 122).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 122).take 120).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 242).take 14).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [122, 120, 14] = true :=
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

end PEqualNP.Outside.L_meta_87745

theorem PEqualNP.Outside.L_meta_87745 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3939024896) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3939024896) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87745.solve