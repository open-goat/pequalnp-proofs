import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123241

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
  Nat.testBit (4007717024 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0xc43861b6ce1f1868#64 ++ 0x0621c30db670f8c3#64 ++ 0xec78e3ffde3f18fb#64 ++ 0x4f63c71ffef1f8c7#64 : BitVec 256),
   (0x058b0c5e02c36ba4#64 ++ 0x202c5862f0161b5d#64 ++ 0xf78f1c7e23c7ffed#64 ++ 0xffbc78e3f11e3fff#64 : BitVec 256),
   (0x3805b68b7c05bd02#64 ++ 0x01c02db45be02de8#64 ++ 0xf80fff8ffc07ff1e#64 ++ 0x77c07ffc7fe03ff8#64 : BitVec 256),
   (0x3ad01be0356816c1#64 ++ 0x11d680df01ab40b6#64 ++ 0xfff01ff03ff81fef#64 ++ 0x9fff80ff81ffc0ff#64 : BitVec 256),
   (0x9f6ee0003bb6c000#64 ++ 0x8cfb770001ddb600#64 ++ 0xbfffe0003fffe00f#64 ++ 0xe5ffff0001ffff00#64 : BitVec 256),
   (0x5fffdf7d80000000#64 ++ 0x7afffefbec000000#64 ++ 0xdfffffffc0000010#64 ++ 0x06fffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [10, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x058b0c5c00000000 0x202c5862e0000000 0xd78f1c7e00000000 0x06bc78e3f0000000

def z1 : W := mkw 0x058b0c5e02c36ba4 0x202c5862f0161b5d 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z2 : W := mkw 0x200020827c05bd02 0x0100010413e02de8 0x200000003c07ff0e 0x7100000001e03ff8

def z3 : W := mkw 0x3805b68b7c05bd02 0x01c02db45be02de8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z4 : W := mkw 0x3ad01be0356816c1 0x11d680df01ab40b6 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z5 : W := mkw 0x9f6ee0003bb6c000 0x8cfb770001ddb600 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z6 : W := mkw 0xc43861b6ce1f1868 0x0621c30db670f8c3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z7 : W := mkw 0x5e7cd33580000000 0x5af3e699ac000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z8 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0xdfffffffc0000010 0x06fffffffe000000

def z9 : W := mkw 0x3800128034001400 0x01c0009401a000a0 0xf8001f803c001f0e 0x17c000fc01e000f8

def z10 : W := mkw 0x3ad5bfeb7d6dbfc3 0x11d6adff5beb6dfe 0xffffffffffffffff 0xffffffffffffffff

def z11 : W := mkw 0x1a40000031200000 0x00d2000001890000 0xbff000003ff8000f 0x85ff800001ffc000

def z12 : W := mkw 0x852ee0000a96c000 0x8c2977000054b600 0x000fe0000007e000 0x60007f0000003f00

def z13 : W := mkw 0x40911f7d80000000 0x720488fbec000000 0x40001fffc0000010 0x020000fffe000000

def z14 : W := mkw 0x852fe41e0a97e924 0xac297f20f054bf49 0x000fe00e0007e000 0x60007f0070003f00

def z15 : W := mkw 0x058a085402c242a4 0x202c5042a0161215 0xf7801c7023c01fed 0x9fbc00e3811e00ff

def z16 : W := mkw 0x9f6ec00003b24000 0x8cfb7600001d9200 0x9fffe00003f80001 0x84ffff00001fc000

def z17 : W := mkw 0xc43861b6ce1f1868 0x0621c30db670f8c3 0x4008e3ffc00718f0 0x4a00471ffe0038c7

def z18 : W := mkw 0x058b0c5c02824000 0x202c5862e0141200 0xf78f1c7e23c7e00d 0xe7bc78e3f11e3f00

def z19 : W := mkw 0x4438413480000000 0x0221c209a4000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z20 : W := mkw 0x1b46800031a0c000 0x88da3400018d0600 0x1387000021c0e004 0xa09c3800010e0700

def z21 : W := mkw 0xbffefbe03ffed6c1 0x9dfff7df01fff6b6 0xfffffff03fffffef 0xffffffff81ffffff

def z22 : W := mkw 0x1804a00038048000 0x00c0250001c02400 0xb80fe0003c07e00e 0x65c07f0001e03f00

def z23 : W := mkw 0x876a400003b24000 0x8c3b5200001d9200 0x07f0000003f80001 0x803f8000001fc000

def z24 : W := mkw 0xdfffdf7d83b24000 0xfefffefbec1d9200 0xdfffffffc3f80011 0x86fffffffe1fc000

def z25 : W := mkw 0xc4286016ca170828 0x06214300b650b841 0x0008e00fc0070010 0x400047007e003800

def z26 : W := mkw 0x0428400000000000 0x0021420000000000 0x8c78e00000000000 0x0463c70000000000

def z27 : W := mkw 0x5fffdfffc4091868 0x7afffefffe2048c3 0xdfffffffc00018f0 0x0efffffffe0000c7

def z28 : W := mkw 0x058a085402c242a4 0x202c5042a0161215 0x0780007003c000e1 0x883c0003801e0007

def z29 : W := mkw 0xc4384134821a0068 0x0621c209a410d003 0x04700070023800e1 0x082380038011c007

def z30 : W := mkw 0x0000000202c36ba4 0x0000000010161b5d 0x2000000023c7ffed 0xf9000000011e3fff

def z31 : W := mkw 0x3ac01a4031600681 0x11d600d2018b0034 0x13801c0021c00704 0x909c00e0010e0038

def z32 : W := mkw 0x8260400001300000 0x8c13020000098000 0x0070000000380000 0x000380000001c000

def z33 : W := mkw 0x5af4db6180000000 0x5ad7a6db0c000000 0xdff0fff1c0000010 0x06ff87ff8e000000

def z34 : W := mkw 0x050a000002824000 0x0028500000141200 0xb78f000023c7e00d 0xe5bc7800011e3f00

def z35 : W := mkw 0x058b0c5e00012900 0x202c5862f0000948 0xf78f1c7e2007ff0c 0x77bc78e3f1003ff8

def z36 : W := mkw 0x1f6fd60900000000 0x08fb7eb048000000 0xdfffff8fc0000010 0x06fffffc7e000000

def z37 : W := mkw 0xbf6ff68b7fb7fd02 0x8dfb7fb45bfdbfe8 0xffffff8fffffff1f 0xf7fffffc7ffffff8

def z38 : W := mkw 0x7ad11ffdb56816c1 0x73d688ffedab40b6 0xfff01ffffff81fff 0x9fff80ffffffc0ff

def z39 : W := mkw 0x1bc79e4900000000 0x78de3cf248000000 0x13871c0000000000 0x009c38e000000000

def z40 : W := mkw 0xdfffffffce1f1868 0x7efffffffe70f8c3 0xffffffffde3f18fb 0x4ffffffffef1f8c7

def z41 : W := mkw 0x40911fffc4091868 0x720488fffe2048c3 0x40001fffc00018f0 0x0a0000fffe0000c7

def z42 : W := mkw 0x3fdfbfff7fefffe7 0x31fefdfffbff7fff 0xffffffffffffffff 0xffffffffffffffff

def z43 : W := mkw 0x5a74d32180000000 0x5ad3a6990c000000 0x0870e381c0000010 0x0043871c0e000000

def z44 : W := mkw 0x800020824e1f1868 0x040001041270f8c3 0x200000001e3f18eb 0x4900000000f1f8c7

def z45 : W := mkw 0x200020827d6dbfc3 0x0100010413eb6dfe 0x200000003fffffef 0xf900000001ffffff

def z46 : W := mkw 0x1805960900000000 0x00c02cb048000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z47 : W := mkw 0xfc3df7bffe1fbd6a 0x07e1efbdfff0fdeb 0xfc7ffffffe3fffff 0x7fe3fffffff1ffff

def z48 : W := mkw 0xbffa5be037fa56c1 0x9dffd2df01bfd2b6 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z49 : W := mkw 0x443841b6c4091868 0x0221c20db62048c3 0xcc78e3ffc00018f0 0x0e63c71ffe0000c7

def z50 : W := mkw 0x452fc41d80000000 0x6a297e20ec000000 0x000fe00fc0000010 0x00007f007e000000

def z51 : W := mkw 0xc52b641eca97692c 0x26295b20f654bb49 0x000fe00fc007e010 0x60007f007e003f00

def z52 : W := mkw 0xc5bb6dfecedf7bec 0x262ddb6ff676fbdf 0xffffffffffffffff 0xffffffffffffffff

def z53 : W := mkw 0xfef87bf6ff7f1ee9 0x17f7c3dfb7fbf8f7 0xfff8ffffffff1fff 0xdfffc7fffffff8ff

def z54 : W := mkw 0x3c0db69f7e07bd22 0x01e06db4fbf03de9 0xfc0ffffffe07ffff 0x7fe07ffffff03fff

def z55 : W := mkw 0x00810c4a00412b80 0x000408625002095c 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z56 : W := mkw 0x842860824e171800 0x042143041270b8c0 0xec78e38fde3f181b 0x4763c71c7ef1f8c0

def z57 : W := mkw 0x9f6ee0003bb6c000 0x8cfb770001ddb600 0x138fe00021c7e004 0xe09c7f00010e3f00

def z58 : W := mkw 0x47fa497480000000 0x7a3fd24ba4000000 0x07f0007000000000 0x003f800380000000

def z59 : W := mkw 0x443841b484081040 0x0221c20da4204082 0xec78e3ffde3818fb 0x0f63c71ffef1c0c7

def z60 : W := mkw 0x3a45b68b7d25bd02 0x01d22db45be92de8 0xffffff8fffffff1f 0xf7fffffc7ffffff8

def z61 : W := mkw 0x9f6ee00039348000 0x8cfb770001c9a400 0x9fffe0001c380002 0x04ffff0000e1c000

def z62 : W := mkw 0x01830c4800c06384 0x200c18624006031c 0x13871c0021c0e704 0xb09c38e0010e0738

def z63 : W := mkw 0xc03061a0cc1c1048 0x0601830d0660e082 0x0870e381dc380012 0x0043871c0ee1c000

def z64 : W := mkw 0x5fffff7fc805a902 0x7afffffbfe402d48 0xdfffffffc007e010 0x66fffffffe003f00

def z65 : W := mkw 0x0001160900000000 0x000008b048000000 0x40001f8fc0000010 0x020000fc7e000000

def z66 : W := mkw 0xdfffffffffbfd868 0xfefffffffffdfec3 0xfffffffffffff8ff 0xefffffffffffffc7

def z67 : W := mkw 0xdf7ee134bbb6c000 0x8efbf709a5ddb600 0xffffe3ffffffe01f 0xe7ffff1fffffff00

def z68 : W := mkw 0x0000000002c242a4 0x0000000000161215 0x0000000003c000e1 0x88000000001e0007

def z69 : W := mkw 0x47fa497482c242a4 0x7a3fd24ba4161215 0x07f0007003c000e1 0x883f8003801e0007

def z70 : W := mkw 0x3805b6897c049402 0x01c02db44be024a0 0xd80fff8fdc000012 0x06c07ffc7ee00000

def z71 : W := mkw 0xdf7ee1a0ffbed048 0x8efbf70d07fdf682 0xbfffe381ffffe01f 0xe5ffff1c0fffff00

def z72 : W := mkw 0xc52ee016ca97c828 0x8e297700b654be41 0x000fe00fc007e010 0x60007f007e003f00

def z73 : W := mkw 0x459b0dfec6cb7bec 0x222cd86ff6365bdf 0xf78f1fffe3c7fffd 0xffbc78ffff1e3fff

def z74 : W := mkw 0x0001040a00012900 0x0000082050000948 0xf00f1c0e2007ff0c 0x778078e071003ff8

def z75 : W := mkw 0x0080084000400280 0x0004004200020014 0xf7801c7023c01fed 0x9fbc00e3811e00ff

def z76 : W := mkw 0x3804b2817c049402 0x01c025940be024a0 0x0800e381dc000012 0x0040071c0ee00000

def z77 : W := mkw 0x3a5013a035281441 0x11d2809d01a940a2 0x087003801c380002 0x0043801c00e1c000

def z78 : W := mkw 0x3a40120031200401 0x11d2009001890020 0x0000000000000000 0x0000000000000000

def z79 : W := mkw 0x9f6ee0023bf7eba4 0x8cfb770011dfbf5d 0xbfffe0003fffffef 0xfdffff0001ffffff

def z80 : W := mkw 0xdfffedfefffffbec 0xaeffff6ff7ffffdf 0xffffffffffffffff 0xffffffffffffffff

def z81 : W := mkw 0x0408001602030820 0x00204000b0101841 0xe408007e020718e9 0x4f204003f01038c7

def z82 : W := mkw 0x5fffdf7d80c06384 0x7afffefbec06031c 0xdfffffffe1c0e714 0xb6ffffffff0e0738

def z83 : W := mkw 0x000020024805a902 0x0000010012402d48 0x000000000007e000 0x6000000000003f00

def z84 : W := mkw 0x3805b68b7c05bd02 0x01c02db45be02de8 0x30071c003c07ff0e 0x718038e001e03ff8

def z85 : W := mkw 0x9804a0003bb6c000 0x84c0250001ddb600 0xb80fe0003fffe00f 0xe5c07f0001ffff00

def z86 : W := mkw 0x0001040a00012900 0x0000082050000948 0x000f000e0007e000 0x6000780070003f00

def z87 : W := mkw 0x5fffdf7d82c242a4 0x7afffefbec161215 0xdfffffffc3c000f1 0x8efffffffe1e0007

def z88 : W := mkw 0xc5ba69f6cedf5aec 0x262dd34fb676fad7 0xeff8e3ffdfff18fb 0xcf7fc71ffefff8c7

def z89 : W := mkw 0x0000000200412ba4 0x000000001002095d 0x0000000000001fe0 0x18000000000000ff

def z90 : W := mkw 0xdf7ee1b6ffbfd868 0x8efbf70db7fdfec3 0xffffe3fffffff8ff 0xefffff1fffffffc7

def z91 : W := mkw 0x1ad01b6000000000 0x10d680db00000000 0xdff01ff000000000 0x06ff80ff80000000

def z92 : W := mkw 0x380596093000a502 0x01c02cb049800528 0xd80fff8fe000e714 0x36c07ffc7f000738

def z93 : W := mkw 0x050a000000000000 0x0028500000000000 0x978f000000000000 0x04bc780000000000

def z94 : W := mkw 0xc5ba497482da42ec 0x262dd24ba416d217 0x07f0007003f800e1 0x883f8003801fc007

def z95 : W := mkw 0x1f4e800033a2c000 0x88fa7400019d1600 0xb78f000023c7e00d 0xe5bc7800011e3f00

def z96 : W := mkw 0x0005840900000000 0x00002c2048000000 0x000fe00fc0000010 0x00007f007e000000

def z97 : W := mkw 0xdfffdf7d821a0068 0x7efffefbec10d003 0xdfffffffc23800f1 0x0efffffffe11c007

def z98 : W := mkw 0x7fffdffdb56816c1 0x7bfffeffedab40b6 0xfffffffffff81fff 0x9fffffffffffc0ff

def z99 : W := mkw 0x20000080356816c1 0x0100000401ab40b6 0x200000003ff81fef 0x9900000001ffc0ff

def z100 : W := mkw 0x200020827ec7ffa6 0x0100010413f63ffd 0x200000003fc7ffef 0xf900000001fe3fff

def z101 : W := mkw 0x9b66e00039b4c000 0x8cdb370001cda600 0x1bf7e0003df8e006 0xa0dfbf0001efc700

def z102 : W := mkw 0x001021a24c0d1840 0x0000810d126068c2 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z103 : W := mkw 0x800020000a96c000 0x840001000054b600 0x000000000007e000 0x6000000000003f00

def z104 : W := mkw 0x001001a004081040 0x0000800d00204082 0xec7003f01e3818eb 0x0f63801f80f1c0c7

def z105 : W := mkw 0x800020024a170828 0x040001001250b841 0x0000000000070000 0x4000000000003800

def z106 : W := mkw 0x3d8fbedf7ec7ffa6 0x21ec7df6fbf63ffd 0xff8fffffffc7ffff 0xfffc7ffffffe3fff

def z107 : W := mkw 0x1d8f9e5d00000000 0x20ec7cf2e8000000 0xdf8fffffc0000010 0x06fc7ffffe000000

def z108 : W := mkw 0x0080084000400280 0x0004004200020014 0x0780007003c000e1 0x883c0003801e0007

def z109 : W := mkw 0x0408001602030820 0x00204000b0101841 0x0008000e00070000 0x4000400070003800

def z110 : W := mkw 0x1b46a00039a4c000 0x88da350001cd2600 0xbb8fe0003dc7e00e 0xe5dc7f0001ee3f00

def z111 : W := mkw 0xbfeefa403bf6c681 0x9dff77d201dfb634 0xbffffc003fffe70f 0xf5ffffe001ffff38

def z112 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z113 : W := mkw 0x842860000a160000 0x042143000050b000 0xac78e0001e3f000b 0x4563c70000f1f800

def z114 : W := mkw 0x3805b68b7c05bd02 0x01c02db45be02de8 0x4800ff8fdc001f12 0x124007fc7ee000f8

def z115 : W := mkw 0x9fefec5e3bf7eba4 0xacff7f62f1dfbf5d 0xfffffc7e3fffffef 0xffffffe3f1ffffff

def z116 : W := mkw 0x20901be0044816c1 0x110480df002240b6 0x40001ff000001fe0 0x1a0000ff800000ff

def z117 : W := mkw 0x1fdb1f7c00000000 0x30fed8fbe0000000 0xdfff1ffe00000000 0x06fff8fff0000000

def z118 : W := mkw 0xbffffffe3fffffe5 0xbdfffffff1ffffff 0xfffffffe3fffffef 0xfffffffff1ffffff

def z119 : W := mkw 0x4030412080000000 0x0201820904000000 0x0870e381c0000010 0x0043871c0e000000

def z120 : W := mkw 0x22d01be0056816c1 0x111680df002b40b6 0x47f01ff003f81fe1 0x9a3f80ff801fc0ff

def z121 : W := mkw 0x059b0dfe06cb7be4 0x202cd86ff0365bdf 0xffff1ffe3fffffef 0xfffff8fff1ffffff

def z122 : W := mkw 0x9b46a0003bb6c000 0x8cda350001ddb600 0x338700003fffe00f 0xe19c380001ffff00

def z123 : W := mkw 0x1bc78c4831e0e384 0xa8de3c62418f071c 0x13871c0021c0e704 0xb09c38e0010e0738

def z124 : W := mkw 0x00810c5e00412ba4 0x20040862f002095d 0x40001c7e00001fe0 0x1a0000e3f00000ff

def z125 : W := mkw 0x9a64e00039348000 0x8cd3270001c9a400 0x0870e0001c380002 0x0043870000e1c000

def z126 : W := mkw 0x5c3dd73d80000000 0x02e1eeb9ec000000 0xdc7fffffc0000010 0x06e3fffffe000000

def z127 : W := mkw 0x1fdb1f7e02c36ba4 0x30fed8fbf0161b5d 0xffff1ffe23c7ffed 0xfffff8fff11e3fff

def z128 : W := mkw 0x380596893400b502 0x01c02cb449a005a8 0xf8071f803c00ff0e 0x37c038fc01e007f8

def z129 : W := mkw 0x0000000000c06384 0x000000000006031c 0x0000000021c0e704 0xb0000000010e0738

def z130 : W := mkw 0x3987becb7cc5ff86 0x21cc3df65be62ffc 0xfb8fff8ffdc7ff1e 0xf7dc7ffc7fee3ff8

def z131 : W := mkw 0x850a20003bb6c000 0x8428510001ddb600 0xb78f00003fffe00f 0xe5bc780001ffff00

def z132 : W := mkw 0x0001040800000000 0x0000082040000000 0xd00f1c0e00000000 0x068078e070000000

def z133 : W := mkw 0x3ad4bbe03d6c96c1 0x11d6a5df01eb64b6 0xfffffff03fffffef 0xffffffff81ffffff

def z134 : W := mkw 0xc4286016ca170828 0x06214300b650b841 0xac78e00fde3f001b 0x4563c7007ef1f800

def z135 : W := mkw 0x3fdb1ffe37eb7fe5 0x31fed8fff1bf5bff 0xffff1ffe3fffffef 0xfffff8fff1ffffff

def z136 : W := mkw 0x0000000200012900 0x0000000010000948 0x200000002007ff0c 0x7100000001003ff8

def z137 : W := mkw 0x47fb4d7e82c36ba4 0x7a3fda6bf4161b5d 0xf7ff1c7e23c7ffed 0xffbff8e3f11e3fff

def z138 : W := mkw 0x3ac01ac035601681 0x11d600d601ab00b4 0xfb801f803dc01f0e 0x97dc00fc01ee00f8

def z139 : W := mkw 0x1800000030000000 0x00c0000001800000 0xb80000003c00000e 0x05c0000001e00000

def z140 : W := mkw 0x3a54b3a17d2c9443 0x11d2a59d0be964a2 0x0870e381dc380012 0x0043871c0ee1c000

def z141 : W := mkw 0x601117bfc4093d6a 0x030088bdfe2049eb 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z142 : W := mkw 0x1804800000000000 0x00c0240000000000 0x980fe00000000000 0x04c07f0000000000

def z143 : W := mkw 0xdfffff7dbbb6c000 0xfefffffbedddb600 0xffffffffffffe01f 0xe7ffffffffffff00

def z144 : W := mkw 0x5f6fc41d80000000 0x6afb7e20ec000000 0x9fffe00fc0000010 0x04ffff007e000000

def z145 : W := mkw 0x1805960900000000 0x00c02cb048000000 0x10071c0000000000 0x008038e000000000

def z146 : W := mkw 0x258b2cde7ec7ffa6 0x212c5966f3f63ffd 0xf78f1c7e3fc7ffef 0xffbc78e3f1fe3fff

def z147 : W := mkw 0x876a60000bb64000 0x8c3b5300005db200 0xaff8e0001fff000b 0xc57fc70000fff800

def z148 : W := mkw 0x5fffdf7db1200000 0x7afffefbed890000 0xfffffffffff8001f 0x87ffffffffffc000

def z149 : W := mkw 0x60901bf6c4491ee9 0x130480dfb62248f7 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z150 : W := mkw 0x800020003bb6c000 0x8400010001ddb600 0x200000003fffe00f 0xe100000001ffff00

def z151 : W := mkw 0x0000000000000000 0x0000000000000000 0xb780000023c0000d 0x85bc0000011e0000

def z152 : W := mkw 0x050b041c00000000 0x20285820e0000000 0x000f000e00000000 0x0000780070000000

def z153 : W := mkw 0x3801168a34013d00 0x01c008b451a009e8 0xf80f1f8e3c07ff0e 0x77c078fc71e03ff8

def z154 : W := mkw 0x050b041e02836924 0x20285820f0141b49 0x000f000e0007e000 0x6000780070003f00

def z155 : W := mkw 0x7af4dbe1b56816c1 0x5bd7a6df0dab40b6 0xfff0fff1fff81fff 0x9fff87ff8fffc0ff

def z156 : W := mkw 0x0000001600010820 0x00000000b0000841 0x4000007e000018e0 0x0a000003f00000c7

def z157 : W := mkw 0x45bb4d7c80000000 0x222dda6be4000000 0xdfffffffc0000010 0x06fffffffe000000

def z158 : W := mkw 0x8428400002120000 0x0421420000109000 0x0470000002380001 0x002380000011c000

def z159 : W := mkw 0x000020824c051800 0x00000104126028c0 0xe808e38fdc07181a 0x4740471c7ee038c0

def z160 : W := mkw 0x3f6ff68b7c05bd02 0x09fb7fb45be02de8 0xffffff8ffc07ff1e 0x77fffffc7fe03ff8

def z161 : W := mkw 0x5f7ec13480000000 0x0afbf609a4000000 0xdfffe3ffc0000010 0x06ffff1ffe000000

def z162 : W := mkw 0x5fffdf7f82c36ba4 0x7afffefbfc161b5d 0xffffffffe3c7fffd 0xffffffffff1e3fff

def z163 : W := mkw 0x0005a40b4805a902 0x00002d205a402d48 0x000fe00fc007e010 0x60007f007e003f00

def z164 : W := mkw 0x02d00960016802c1 0x1016804b000b4016 0x07f0007003f800e1 0x883f8003801fc007

def z165 : W := mkw 0x0000000031200000 0x0000000001890000 0x200000003ff8000f 0x8100000001ffc000

def z166 : W := mkw 0x5ffedb7580000000 0x7afff6dbac000000 0x0ff0e3f1c0000010 0x007f871f8e000000

def z167 : W := mkw 0x1805960b00012900 0x00c02cb058000948 0xf80fff8fe007ff1c 0x77c07ffc7f003ff8

def z168 : W := mkw 0x7d2ff69ffc05bd02 0x6be97fb4ffe02de8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z169 : W := mkw 0xdc3df7bfce1f1868 0x06e1efbdfe70f8c3 0xfc7fffffde3f18fb 0x4fe3fffffef1f8c7

def z170 : W := mkw 0x7ffffffffc05bd02 0x7bffffffffe02de8 0xfffffffffc07ff1e 0x77ffffffffe03ff8

def z171 : W := mkw 0x3ad03be27d6dbfc3 0x11d681df13eb6dfe 0xfff01ff03fffffef 0xffff80ff81ffffff

def z172 : W := mkw 0x2001248a7c05bd02 0x0100092453e02de8 0xf00f1c0e3c07ff0e 0x778078e071e03ff8

def z173 : W := mkw 0x459b1f7d80000000 0x722cd8fbec000000 0xd78f1fffc0000010 0x06bc78fffe000000

def z174 : W := mkw 0x02d009e0056812c1 0x1016804f002b4096 0xeff003f01ff818eb 0x8f7f801f80ffc0c7

def z175 : W := mkw 0x7fffdf7db000a502 0x7bfffefbed800528 0xdfffffffe000e714 0x36ffffffff000738

def z176 : W := mkw 0x7ffffffdfc049402 0x7bffffffefe024a0 0xdfffffffdc000012 0x06fffffffee00000

def z177 : W := mkw 0x0000000000000000 0x0000000000000000 0xc808e38fc0000010 0x0640471c7e000000

def z178 : W := mkw 0x45bfdf7d80000000 0x7a2dfefbec000000 0x400fffffc0000010 0x02007ffffe000000

def z179 : W := mkw 0x5fffdf7d80400280 0x7afffefbec020014 0xffffffffe3c01ffd 0x9fffffffff1e00ff

def z180 : W := mkw 0xc43965bece1f3968 0x0621cb2df670f9cb 0xfc7ffffffe3fffff 0x7fe3fffffff1ffff

def z181 : W := mkw 0xc03061b6cc1d1868 0x0601830db660e8c3 0x4870e3ffdc3818f2 0x0a43871ffee1c0c7

def z182 : W := mkw 0x401001b6c4091868 0x0200800db62048c3 0x400003ffc00018f0 0x0a00001ffe0000c7

def z183 : W := mkw 0x381013a034081440 0x01c0809d01a040a2 0xfc701ff03e381fef 0x1fe380ff81f1c0ff

def z184 : W := mkw 0x0005a48b4c05b902 0x00002d245a602dc8 0xe80fe38fdc07f81a 0x67407f1c7ee03fc0

def z185 : W := mkw 0x0000008004081040 0x0000000400204082 0x200000001e3818eb 0x0900000000f1c0c7

def z186 : W := mkw 0x9f6fe40a3bb7e900 0x8cfb7f2051ddbf48 0xfffffc0e3fffff0f 0xf7ffffe071fffff8

def z187 : W := mkw 0x20911ffe04493fe5 0x310488fff02249ff 0x40001ffe00001fe0 0x1a0000fff00000ff

def z188 : W := mkw 0x04890c5e02432ba4 0x20244862f012195d 0xe4081c7e02071fe9 0x5f2040e3f01038ff

def z189 : W := mkw 0x3800128034001400 0x01c0009401a000a0 0x080003801c000002 0x0040001c00e00000

def z190 : W := mkw 0x000584090000a102 0x00002c2048000508 0x000700000000e000 0x2000380000000700

def z191 : W := mkw 0x9fefec5c3bb6c000 0xacff7f62e1ddb600 0xfffffc7e3fffe00f 0xe7ffffe3f1ffff00

def z192 : W := mkw 0x058fac5f4ac7eba6 0x202c7d62fa563f5d 0xf78ffc7fe3c7fffd 0xffbc7fe3ff1e3fff

def z193 : W := mkw 0x5fffdf7d816802c1 0x7afffefbec0b4016 0xdfffffffc3f800f1 0x8efffffffe1fc007

def z194 : W := mkw 0x2001168b44013d02 0x010008b45a2009e8 0x40001f8fc0001f10 0x120000fc7e0000f8

def z195 : W := mkw 0x58959f7d80000000 0x72c4acfbec000000 0xd80fffffc0000010 0x06c07ffffe000000

def z196 : W := mkw 0x7fffdf7db1600681 0x7bfffefbed8b0034 0xdfffffffe1c00714 0x96ffffffff0e0038

def z197 : W := mkw 0xc42de41fca17a92a 0x06216f20fe50bd49 0x000fe00fc007e010 0x60007f007e003f00

def z198 : W := mkw 0x200020807c049402 0x0100010403e024a0 0x000000001c000002 0x0000000000e00000

def z199 : W := mkw 0x058a084002c24280 0x002c504200161214 0xf78f1c7023c7ffed 0xffbc78e3811e3fff

def z200 : W := mkw 0x000020824c051800 0x00000104126028c0 0x200000001c07180a 0x4100000000e038c0

def z201 : W := mkw 0x85ab6c5e0ad76ba4 0x242d5b62f056bb5d 0xfffffc7e3fffffef 0xffffffe3f1ffffff

def z202 : W := mkw 0x3800120030000400 0x01c0009001800020 0x10001c0020000704 0x108000e001000038

def z203 : W := mkw 0xba74f3a03d3c9441 0x9dd3a79d01e9e4a2 0x0870e3801c380002 0x0043871c00e1c000

def z204 : W := mkw 0x3a5013a035281441 0x11d2809d01a940a2 0xbff003803ff8000f 0x85ff801c01ffc000

def z205 : W := mkw 0x47fb5f7d80000000 0x7a3fdafbec000000 0x47f01fffc0000010 0x023f80fffe000000

def z206 : W := mkw 0xbfeffedf7ff7ffa6 0xadff7ff6fbffbffd 0xffffffffffffffff 0xffffffffffffffff

def z207 : W := mkw 0x258b0cde37eb7fe5 0x212c5866f1bf5bff 0xf78f1c7e3fffffef 0xffbc78e3f1ffffff

def z208 : W := mkw 0xdf6fe41dbbb6c000 0xeefb7f20edddb600 0xbfffe00fffffe01f 0xe5ffff007fffff00

def z209 : W := mkw 0xdf7ee1b6ce1f1868 0x0efbf70db670f8c3 0xffffe3ffde3f18fb 0x4fffff1ffef1f8c7

def z210 : W := mkw 0x45bb4d7e82c36ba4 0x222dda6bf4161b5d 0xffffffffe3c7fffd 0xffffffffff1e3fff

def z211 : W := mkw 0xc43861348a1e0068 0x0621c309a450f003 0xac78e0701e3f00eb 0x4d63c70380f1f807

def z212 : W := mkw 0x380596093000a502 0x01c02cb049800528 0x10071c002000e704 0x308038e001000738

def z213 : W := mkw 0xc5ab6c5ecad76bac 0x262d5b62f656bb5d 0xf78ffc7fe3c7fffd 0xffbc7fe3ff1e3fff

def z214 : W := mkw 0xc6f869f6cf7f1ae9 0x1637c34fb67bf8d7 0xeff8e3ffdfff18fb 0xcf7fc71ffefff8c7

def z215 : W := mkw 0x20801a4000400681 0x110400d200020034 0x00001c0000000700 0x100000e000000038

def z216 : W := mkw 0x1a40000031200000 0x00d2000001890000 0x087000001c380002 0x0043800000e1c000

def z217 : W := mkw 0x1a64c00000000000 0x08d3260000000000 0x0870e00000000000 0x0043870000000000

def z218 : W := mkw 0x9ffee9603bfec2c1 0x9cfff74b01dff616 0xbfffe0703fffe0ef 0xedffff0381ffff07

def z219 : W := mkw 0x443861b6cc051800 0x0221c30db66028c0 0xec78e3ffdc07181a 0x4763c71ffee038c0

def z220 : W := mkw 0x4024c00180000000 0x4a0126000c000000 0x0000e001c0000010 0x000007000e000000

def z221 : W := mkw 0x8024e00008148000 0x8c0127000040a400 0x0000e00000000000 0x0000070000000000

def z222 : W := mkw 0x5bd79f7d80000000 0x7adebcfbec000000 0x53871fffc0000010 0x029c38fffe000000

def z223 : W := mkw 0x050a000002824000 0x0028500000141200 0x0780000003c00001 0x803c0000001e0000

def z224 : W := mkw 0xc03061a2cc1d1848 0x0601830d1660e8c2 0xe878e38fdc3f181a 0x4743c71c7ee1f8c0

def z225 : W := mkw 0x87eb4c5e03f36ba4 0xac3f5a62f01f9b5d 0xf7ff1c7e23ffffed 0xffbff8e3f11fffff

def z226 : W := mkw 0x9f6ec00033b2c000 0x8cfb7600019d9600 0x17f7000023f8e005 0xa0bfb800011fc700

def z227 : W := mkw 0x0409041e02032920 0x00204820f0101949 0xf40f1c7e2207ffed 0x7fa078e3f1103fff

def z228 : W := mkw 0x842860000a160000 0x042143000050b000 0x0008e00000070000 0x4000470000003800

def z229 : W := mkw 0x5f7ed32180000000 0x5afbf6990c000000 0x9fffe381c0000010 0x04ffff1c0e000000

def z230 : W := mkw 0x47fa497480000000 0x7a3fd24ba4000000 0xcff8e3ffc0000010 0x067fc71ffe000000

def z231 : W := mkw 0x38001280356816c1 0x01c0009401ab40b6 0xf8001f803ff81fef 0x9fc000fc01ffc0ff

def z232 : W := mkw 0xbc2df68b7e17bd02 0x05e16fb45bf0bde8 0xfc7fff8ffe3fff1f 0x77e3fffc7ff1fff8

def z233 : W := mkw 0x3ad01be0356816c1 0x11d680df01ab40b6 0x1bf01f803df80706 0x90df80fc01efc038

def z234 : W := mkw 0xffffffffffb7fd02 0xfffffffffffdbfe8 0xffffffffffffff1f 0xf7fffffffffffff8

def z235 : W := mkw 0x9feee8403bf6c280 0x8cff774201dfb614 0xfffffc703fffffef 0xffffffe381ffffff

def z236 : W := mkw 0x1fcf8c5e33e3eba4 0xa8fe7c62f19f1f5d 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z237 : W := mkw 0x9ffefb603bb6c000 0x9cfff7db01ddb600 0xfffffff03fffe00f 0xe7ffffff81ffff00

def z238 : W := mkw 0xda74e1a0fd3c9048 0x8ed3a70d07e9e482 0x0870e381dc380012 0x0043871c0ee1c000

def z239 : W := mkw 0x2001368b4c053d02 0x010009b45a6029e8 0xe808ff8fdc071f1a 0x574047fc7ee038f8

def z240 : W := mkw 0x000020804c041000 0x0000010402602080 0x0800e381dc000012 0x0040071c0ee00000

def z241 : W := mkw 0x9e6ce0003b368000 0x8cf3670001d9b400 0xac78e0001e3f000b 0x4563c70000f1f800

def z242 : W := mkw 0x1f6ec00000000000 0x08fb760000000000 0x9fffe00000000000 0x04ffff0000000000

def z243 : W := mkw 0x200000003000a502 0x0100000001800528 0x000000002000e704 0x3000000001000738

def z244 : W := mkw 0x03c2084000000000 0x781e104200000000 0x0380000000000000 0x001c000000000000

def z245 : W := mkw 0x1bc79e4900000000 0x78de3cf248000000 0xdb8fff8fc0000010 0x06dc7ffc7e000000

def z246 : W := mkw 0x3ac59e493160a783 0x11d62cf2498b053c 0x13871c0021c0e704 0xb09c38e0010e0738

def z247 : W := mkw 0xdef87bf6ce1f1868 0x16f7c3dfb670f8c3 0xfff8ffffde3f18fb 0x4fffc7fffef1f8c7

def z248 : W := mkw 0x87ea485403f242a4 0xac3f5242a01f9215 0x07f0007003f800e1 0x883f8003801fc007

def z249 : W := mkw 0x20901be0044816c1 0x110480df002240b6 0xf7801ff023c01fed 0x9fbc00ff811e00ff

def z250 : W := mkw 0x8020600008140000 0x040103000040a000 0x0870e0001c380002 0x0043870000e1c000

def z251 : W := mkw 0x3ac01a4031600681 0x11d600d2018b0034 0xf7801c7023c01fed 0x9fbc00e3811e00ff

def z252 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0x17f71c7000000000 0x00bfb8e380000000

def z253 : W := mkw 0xc01021b6ce1f1868 0x0600810db670f8c3 0x600003ffde3f18fb 0x4b00001ffef1f8c7

def z254 : W := mkw 0x2005b68b4c05bd02 0x01002db45a602de8 0x400fff8fc007ff10 0x72007ffc7e003ff8

def z255 : W := mkw 0x00800854004002a4 0x20040042a0020015 0x00000070000000e0 0x0800000380000007

def z256 : W := mkw 0x201013a004081441 0x1100809d002040a2 0x0000038000000000 0x0000001c00000000

def z257 : W := mkw 0x1a44920100000000 0x58d2249008000000 0x0000000000000000 0x0000000000000000

def z258 : W := mkw 0x800020824edf7bec 0x040001041276fbdf 0x200000003fffffef 0xf900000001ffffff

def z259 : W := mkw 0x1ad59f6900000000 0x10d6acfb48000000 0xdfffffffc0000010 0x06fffffffe000000

def z260 : W := mkw 0x9d2ee0003a96c000 0x8ce9770001d4b600 0xb80fe0003c07e00e 0x65c07f0001e03f00

def z261 : W := mkw 0x052ec00000000000 0x0829760000000000 0x000fe00000000000 0x00007f0000000000

def z262 : W := mkw 0x050b041e02836924 0x20285820f0141b49 0xe40f007e0207f8e9 0x6f207803f0103fc7

def z263 : W := mkw 0x800020000a160000 0x040001000050b000 0x200000001e3f000b 0x4100000000f1f800

def z264 : W := mkw 0xfffb7ffeffff7fed 0x37ffdbfff7fffbff 0xffffffffffffffff 0xffffffffffffffff

def z265 : W := mkw 0x058b0c5e02c36ba4 0x202c5862f0161b5d 0x138f1c0e21c7e704 0xf09c78e0710e3f38

def z266 : W := mkw 0x441801b6c60b1868 0x0220c00db63058c3 0xe40803ffc20718f9 0x4f20401ffe1038c7

def z267 : W := mkw 0x3d8b1ede36c37fa4 0x21ec58f6f1b61bfd 0xff8f1ffe3fc7ffef 0xfffc78fff1fe3fff

def z268 : W := mkw 0x058b0c5e02c36ba4 0x202c5862f0161b5d 0x078f007e03c7e0e1 0xe83c7803f01e3f07

def z269 : W := mkw 0x800020804c1c1048 0x040001040260e082 0x000000001c380002 0x0000000000e1c000

def z270 : W := mkw 0x5f7fd73d80000000 0x7afbfeb9ec000000 0x087fe38fc0000010 0x0043ff1c7e000000

def z271 : W := mkw 0x9a64e0003bb6c000 0x8cd3270001ddb600 0x2870e0003fffe00f 0xe143870001ffff00

def z272 : W := mkw 0x5af5df7d80000000 0x7ad7aefbec000000 0x4870ffffc0000010 0x024387fffe000000

def z273 : W := mkw 0x2000008244013d02 0x01000004122009e8 0x0000000000001f00 0x10000000000000f8

def z274 : W := mkw 0x20901be0356816c1 0x110480df01ab40b6 0x60001ff03ff81fef 0x9b0000ff81ffc0ff

def z275 : W := mkw 0x3bc7becb7c05bd02 0x79de3df65be02de8 0xfb8fff8ffc07ff1e 0x77dc7ffc7fe03ff8

def z276 : W := mkw 0x0000000200010800 0x0000000010000840 0xe008000e00071808 0x47004000700038c0

def z277 : W := mkw 0xc43861b6ce1f1868 0x0621c30db670f8c3 0x247000701e3f18eb 0x4923800380f1f8c7

def z278 : W := mkw 0x3ad01be034001400 0x11d680df01a000a0 0xfff01ff03c001f0e 0x17ff80ff81e000f8

def z279 : W := mkw 0x3a5013a035281441 0x11d2809d01a940a2 0xf8701f803c381f0e 0x17c380fc01e1c0f8

def z280 : W := mkw 0x0080084000000000 0x0004004200000000 0xd7801c7000000000 0x06bc00e380000000

def z281 : W := mkw 0xba64f2817d349402 0x8dd327940be9a4a0 0x0870e381dc380012 0x0043871c0ee1c000

def z282 : W := mkw 0x7fffdffd844816c1 0x7bfffeffec2240b6 0xdfffffffc0001ff0 0x1efffffffe0000ff

def z283 : W := mkw 0x3ad01be035281441 0x11d680df01a940a2 0xdff01ff01c380002 0x06ff80ff80e1c000

def z284 : W := mkw 0x840820964e1f1868 0x04204104b270f8c3 0xe408007e1e3f18eb 0x4f204003f0f1f8c7

def z285 : W := mkw 0xa00020803ffed6c1 0x8500010401fff6b6 0x200000003fffffef 0xf900000001ffffff

def z286 : W := mkw 0x842860003bb6c000 0x8421430001ddb600 0xac78e0003fffe00f 0xe563c70001ffff00

def z287 : W := mkw 0x3805968b7401bd02 0x01c02cb45ba00de8 0x50071f8fe000ff14 0x328038fc7f0007f8

def z288 : W := mkw 0xde7ce1b6ff3f9868 0x8ef3e70db7f9fcc3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z289 : W := mkw 0xc5bb6dfece1f1868 0x262ddb6ff670f8c3 0xffffffffde3f18fb 0x4ffffffffef1f8c7

def z290 : W := mkw 0x3885bedf7c45bfa6 0x21c42df6fbe22dfd 0xf80ffffffc07fffe 0x7fc07fffffe03fff

def z291 : W := mkw 0xc4384134821a0068 0x0621c209a410d003 0xcc78e3ffc23800f1 0x0e63c71ffe11c007

def z292 : W := mkw 0x0250012001280041 0x1012800900094002 0x0070000000380000 0x000380000001c000

def z293 : W := mkw 0xffffffffff7f1ee9 0x7ffffffffffbf8f7 0xffffffffffff1fff 0xdffffffffffff8ff

def z294 : W := mkw 0xc43861b4ce1e1068 0x0621c30da670f083 0x0c70e3f1de3800f3 0x0863871f8ef1c007

def z295 : W := mkw 0x0408001400000000 0x00204000a0000000 0xc408007e00000000 0x06204003f0000000

def z296 : W := mkw 0x3ad11feb75693fc3 0x11d688ff5bab49fe 0xfff01ffffff81fff 0x9fff80ffffffc0ff

def z297 : W := mkw 0xdf7ee134bbbec068 0x8efbf709a5ddf603 0xbfffe0703fffe0ef 0xedffff0381ffff07

def z298 : W := mkw 0x45afcc5f82c36ba4 0x6a2d7e62fc161b5d 0xf78ffc7fe3c7fffd 0xffbc7fe3ff1e3fff

def z299 : W := mkw 0x5fffdf7f80012900 0x7afffefbfc000948 0xffffffffe007ff1c 0x77ffffffff003ff8

def z300 : W := mkw 0x876a60003bb6c000 0x8c3b530001ddb600 0x27f000003fffe00f 0xe13f800001ffff00

def z301 : W := mkw 0x1ad00960316802c1 0x10d6804b018b4016 0xbff000703ff800ef 0x8dff800381ffc007

def z302 : W := mkw 0x050b041e02836924 0x20285820f0141b49 0xb78f000e23c7e00d 0xe5bc7800711e3f00

def z303 : W := mkw 0x01830c5e00c16ba4 0x200c1862f0060b5d 0x53871c7e21c0ffe4 0xba9c38e3f10e07ff

def z304 : W := mkw 0x3fda1bf437ea56e5 0x31fed0dfa1bf52b7 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z305 : W := mkw 0x3ad01be0356816c1 0x11d680df01ab40b6 0x48701ff01c381fe2 0x1a4380ff80e1c0ff

def z306 : W := mkw 0x1ad01b60016802c1 0x10d680db000b4016 0xdff01ff003f800e1 0x8eff80ff801fc007

def z307 : W := mkw 0x800020827fbfd868 0x8400010413fdfec3 0x200000003ffff8ef 0xe900000001ffffc7

def z308 : W := mkw 0x1ac0084031600280 0x00d60042018b0014 0xfff01c703ff81fef 0x9fff80e381ffc0ff

def z309 : W := mkw 0x1d8f9e5f02c36ba4 0x20ec7cf2f8161b5d 0xff8fffffe3c7fffd 0xfffc7fffff1e3fff

def z310 : W := mkw 0xc43861b4cc1c1048 0x0621c30da660e082 0xcc78e3ffdc380012 0x0663c71ffee1c000

def z311 : W := mkw 0x3805960b3001ad02 0x01c02cb059800d68 0xf00f1c0e2007ff0c 0x778078e071003ff8

def z312 : W := mkw 0x852ee0000a96c000 0x8c2977000054b600 0xac7fe0001e3fe00b 0x6563ff0000f1ff00

def z313 : W := mkw 0x0000000202836924 0x0000000010141b49 0x000000000007e000 0x6000000000003f00

def z314 : W := mkw 0x00810c5c00000000 0x20040862e0000000 0x40001c7e00000000 0x020000e3f0000000

def z315 : W := mkw 0x1a40000031200000 0x00d2000001890000 0x1380000021c00004 0x809c0000010e0000

def z316 : W := mkw 0x44b95f7d80000000 0x7225cafbec000000 0xcc78ffffc0000010 0x0663c7fffe000000

def z317 : W := mkw 0x0000000000400280 0x0000000000020014 0x2000000023c01fed 0x99000000011e00ff

def z318 : W := mkw 0xc4286016ca170828 0x06214300b650b841 0xe408e07fc20718f9 0x4f204703fe1038c7

def z319 : W := mkw 0xc43861a0ce1e1048 0x0621c30d0670f082 0xac78e381de3f001b 0x4563c71c0ef1f800

def z320 : W := mkw 0x87fa496003fa42c1 0x9c3fd24b001fd216 0x07f0007003f800e1 0x883f8003801fc007

def z321 : W := mkw 0xb805b68b7fb7fd02 0x85c02db45bfdbfe8 0xf80fff8fffffff1f 0xf7c07ffc7ffffff8

def z322 : W := mkw 0x1ad01be004081040 0x10d680df00204082 0xfff01ff01e3818eb 0x0fff80ff80f1c0c7

def z323 : W := mkw 0x001001a004081040 0x0000800d00204082 0x400003f0000018e0 0x0a00001f800000c7

def z324 : W := mkw 0x010680000080c000 0x8808340000040600 0x000700000000e000 0x2000380000000700

def z325 : W := mkw 0xc4b869f6ce5f1ae8 0x0625c34fb672f8d7 0xfff8ffffffff1fff 0xdfffc7fffffff8ff

def z326 : W := mkw 0xdfffffffcedf7bec 0x7efffffffe76fbdf 0xffffffffffffffff 0xffffffffffffffff

def z327 : W := mkw 0x0000000002824000 0x0000000000141200 0x2000000023c7e00d 0xe1000000011e3f00

def z328 : W := mkw 0x2000008034001400 0x0100000401a000a0 0x200000003c001f0e 0x1100000001e000f8

def z329 : W := mkw 0x7c3df7bffc05bd02 0x03e1efbdffe02de8 0xfc7ffffffc07ff1e 0x77e3ffffffe03ff8

def z330 : W := mkw 0xfaf07be0fd7c16c9 0x17d783df07ebe0b6 0xfff0fff1fff81fff 0x9fff87ff8fffc0ff

def z331 : W := mkw 0x0000200038048000 0x0000010001c02400 0x200000003c07e00e 0x6100000001e03f00

def z332 : W := mkw 0xc7fa69f6ce1f1868 0x7e3fd34fb670f8c3 0xeff8e3ffde3f18fb 0x4f7fc71ffef1f8c7

def z333 : W := mkw 0x3a40128035201400 0x01d2009401a900a0 0xfff01f803ff81f0f 0x97ff80fc01ffc0f8

def z334 : W := mkw 0xc43861b6ffbfd868 0x8621c30db7fdfec3 0xec78e3fffffff8ff 0xef63c71fffffffc7

def z335 : W := mkw 0x3fdb1ffc356816c1 0x31fed8ffe1ab40b6 0xffff1ffe3ff81fef 0x9ffff8fff1ffc0ff

def z336 : W := mkw 0x01830c4800000000 0x200c186240000000 0x13871c0000000000 0x009c38e000000000

def z337 : W := mkw 0xfffffffdbffed6c1 0xffffffffedfff6b6 0xffffffffffffffff 0xffffffffffffffff

def z338 : W := mkw 0x60911fffc4013d02 0x730488fffe2009e8 0x40001fffc0001f10 0x120000fffe0000f8

def z339 : W := mkw 0x3bd69be035e8d6c1 0x99deb4df01af46b6 0xfff71ff03ff8ffef 0xbfffb8ff81ffc7ff

def z340 : W := mkw 0x3804920130008402 0x01c0249009800420 0x0000000000000000 0x0000000000000000

def z341 : W := mkw 0x876ee0000bb6c000 0x8c3b7700005db600 0x07ffe00003ffe001 0xe03fff00001fff00

def z342 : W := mkw 0x3ad11ffe35693fe5 0x31d688fff1ab49ff 0xfff01ffe3ff81fef 0x9fff80fff1ffc0ff

def z343 : W := mkw 0x0001248a4c053900 0x00000924526029c8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z344 : W := mkw 0xa00020827fb7fd02 0x8500010413fdbfe8 0x200000003fffff0f 0xf100000001fffff8

def z345 : W := mkw 0xa00020827e1fbd6a 0x0500010413f0fdeb 0x200000003e3fffef 0x7900000001f1ffff

def z346 : W := mkw 0xc4386136ca170828 0x0621c309b650b841 0xcc78e3ffc0070010 0x4663c71ffe003800

def z347 : W := mkw 0xc53ee1b6ce9fd868 0x8e29f70db674fec3 0xec7fe3ffde3ff8fb 0x6f63ff1ffef1ffc7

def z348 : W := mkw 0x5fffdf7db1a0c000 0xfafffefbed8d0600 0xdfffffffe1c0e014 0xa6ffffffff0e0700

def z349 : W := mkw 0xdffffffdcc1c1048 0x7effffffee60e082 0xdfffffffdc380012 0x06fffffffee1c000

def z350 : W := mkw 0x3ad01b60316806c1 0x11d680db018b4036 0x17f01c7023f807e5 0x98bf80e3811fc03f

def z351 : W := mkw 0x842860824e1f1868 0x042143041270f8c3 0xac78e0001e3f18eb 0x4d63c70000f1f8c7

def z352 : W := mkw 0x40910dfec4493bec 0x2204886ff62249df 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z353 : W := mkw 0x7ffffffffec7ffa6 0x7bfffffffff63ffd 0xffffffffffc7ffff 0xfffffffffffe3fff

def z354 : W := mkw 0xfdbffffffedfffee 0x27edfffffff6ffff 0xffffffffffffffff 0xffffffffffffffff

def z355 : W := mkw 0x401001b6c4091868 0x0200800db62048c3 0xec7003ffde3818fb 0x0f63801ffef1c0c7

def z356 : W := mkw 0x1804800030008000 0x00c0240001800400 0x100700002000e004 0x2080380001000700

def z357 : W := mkw 0x9f6ee0003bb6c000 0x8cfb770001ddb600 0x0ff0e0001ff80003 0x807f870000ffc000

def z358 : W := mkw 0x050a001402824024 0x20285000a0141201 0x0000000000000000 0x0000000000000000

def z359 : W := mkw 0x3804b2817c049402 0x01c025940be024a0 0xb80fe381fc07e01e 0x65c07f1c0fe03f00

def z360 : W := mkw 0x3bd31fe835e877c5 0x31de98ff41af43be 0xfff71ff03ff8ffef 0xbfffb8ff81ffc7ff

def z361 : W := mkw 0x85afec5e0ad7eba4 0xac2d7f62f056bf5d 0xf78ffc7e23c7ffed 0xffbc7fe3f11e3fff

def z362 : W := mkw 0x0001040a00012900 0x0000082050000948 0x40001c0e00001f00 0x120000e0700000f8

def z363 : W := mkw 0x009009e0044812c0 0x0004804f00224096 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z364 : W := mkw 0x5ad11f7d80000000 0x72d688fbec000000 0xdff01fffc0000010 0x06ff80fffe000000

def z365 : W := mkw 0x041801b6060b1860 0x0020c00db03058c3 0xec7803fe1e3f18eb 0x4f63c01ff0f1f8c7

def z366 : W := mkw 0xc0206000c8140008 0x060103000640a000 0x0000e001c0000010 0x000007000e000000

def z367 : W := mkw 0xc53a61b6ce9f5868 0x0629d30db674fac3 0xffffe3fffffff8ff 0xefffff1fffffffc7

def z368 : W := mkw 0x0001040b40012902 0x000008205a000948 0x0000000fc0000010 0x000000007e000000

def z369 : W := mkw 0xbf6ee0827fb7fd02 0x8dfb770413fdbfe8 0xbfffe0003fffff0f 0xf5ffff0001fffff8

def z370 : W := mkw 0x5ffec97480000000 0x7afff64ba4000000 0x9fffe07000000000 0x04ffff0380000000

def z371 : W := mkw 0x9f6ee0000a96c000 0x8cfb77000054b600 0x9fffe0000007e000 0x64ffff0000003f00

def z372 : W := mkw 0x4438413682030820 0x0221c209b4101841 0xec78e3ffc20718f9 0x4f63c71ffe1038c7

def z373 : W := mkw 0x9a4020003bb6c000 0x84d2010001ddb600 0xbff000003fffe00f 0xe5ff800001ffff00

def z374 : W := mkw 0x1ad01b6000400280 0x10d680db00020014 0xfff01ff023c01fed 0x9fff80ff811e00ff

def z375 : W := mkw 0x7fffdffdb4001400 0x7bfffeffeda000a0 0xfffffffffc001f1e 0x17ffffffffe000f8

def z376 : W := mkw 0xa00020827f7f1ee9 0x0500010413fbf8f7 0x200000003fff1fef 0xd900000001fff8ff

def z377 : W := mkw 0x1805a40a3805a900 0x00c02d2051c02d48 0xf80ffc0e3c07ff0e 0x77c07fe071e03ff8

def z378 : W := mkw 0x0000008244091868 0x00000004122048c3 0x00000000000018e0 0x08000000000000c7

def z379 : W := mkw 0x7a75f7abfc05bd02 0x5bd3afbd5fe02de8 0xf87fff8ffc07ff1e 0x77c3fffc7fe03ff8

def z380 : W := mkw 0xe4b87bf6ce5f1ee9 0x1725c3dfb672f8f7 0xec78ffffde3f1ffb 0x5f63c7fffef1f8ff

def z381 : W := mkw 0x058a085400000000 0x202c5042a0000000 0x0780007000000000 0x003c000380000000

def z382 : W := mkw 0x8000000003b24000 0x84000000001d9200 0x0000000003f80001 0x80000000001fc000

def z383 : W := mkw 0x4010013480000000 0x02008009a4000000 0x400003ffc0000010 0x0200001ffe000000

def z384 : W := mkw 0x3ad01b6031600681 0x11d680db018b0034 0xdff01ff021c00704 0x96ff80ff810e0038

def z385 : W := mkw 0x3804b2837c05bd02 0x01c025941be02de8 0x2800e381fc07ff1e 0x7140071c0fe03ff8

def z386 : W := mkw 0x20911feb44493fc3 0x110488ff5a2249fe 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z387 : W := mkw 0x800020824e1f1868 0x040001041270f8c3 0xe808e38fde3f18fb 0x4f40471c7ef1f8c7

def z388 : W := mkw 0xde7861b6ff3f1868 0x06f3c30db7f9f8c3 0xfff8e3ffffff18ff 0xcfffc71ffffff8c7

def z389 : W := mkw 0x0488085602430aa0 0x00244042b0121855 0xf7881c7e23c71fed 0xdfbc40e3f11e38ff

def z390 : W := mkw 0x2001168b44013d02 0x010008b45a2009e8 0xf00f1f8fe007ff1c 0x778078fc7f003ff8

def z391 : W := mkw 0x058b0c5c00c06384 0x202c5862e006031c 0xd78f1c7e21c0e704 0xb6bc78e3f10e0738

def z392 : W := mkw 0x7ef85bf4b56816c1 0x13f7c2dfa5ab40b6 0xfff8fffffff81fff 0x9fffc7ffffffc0ff

def z393 : W := mkw 0xbad03be27f7f1ee9 0x15d681df13fbf8f7 0xfff01ff03fff1fef 0xdfff80ff81fff8ff

def z394 : W := mkw 0xfa7073a0fd3c1449 0x17d3839d07e9e0a2 0x0870e381dc380012 0x0043871c0ee1c000

def z395 : W := mkw 0x1804a00038048000 0x00c0250001c02400 0x0800e0001c000002 0x0040070000e00000

def z396 : W := mkw 0x1f4a000033a24000 0x00fa5000019d1200 0xbfff00003fffe00f 0xe5fff80001ffff00

def z397 : W := mkw 0x1f6ec00002824000 0x08fb760000141200 0xbfffe00023c7e00d 0xe5ffff00011e3f00

def z398 : W := mkw 0x058b0c5c02c242a4 0x202c5862e0161215 0xd78f1c7e03c000e1 0x8ebc78e3f01e0007

def z399 : W := mkw 0x1ffedb6000000000 0x18fff6db00000000 0xdffffff000000000 0x06ffffff80000000

def z400 : W := mkw 0xbd2ff68b7e97fd02 0x8de97fb45bf4bfe8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z401 : W := mkw 0x7ad01bf6f5691ee9 0x13d680dfb7ab48f7 0xfff01ffffff81fff 0x9fff80ffffffc0ff

def z402 : W := mkw 0x47fb4d7c80000000 0x7a3fda6be4000000 0xd7ff1c7e00000000 0x06bff8e3f0000000

def z403 : W := mkw 0x5d2fd61d80000000 0x6ae97eb0ec000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z404 : W := mkw 0x22d009e0356816c1 0x1116804f01ab40b6 0x27f000703ff81fef 0x993f800381ffc0ff

def z405 : W := mkw 0x7a74f3a1fc049402 0x5bd3a79d0fe024a0 0x0870e381dc000012 0x0043871c0ee00000

def z406 : W := mkw 0xbf6ff6093bb6e502 0x8dfb7fb049ddb728 0xbffffc003fffe70f 0xf5ffffe001ffff38

def z407 : W := mkw 0x058b0c5e00412ba4 0x202c5862f002095d 0xd78f1c7e00001fe0 0x1ebc78e3f00000ff

def z408 : W := mkw 0x4438413480000000 0x0221c209a4000000 0x0470007000000000 0x0023800380000000

def z409 : W := mkw 0x01830c4a00c16b84 0x200c186250060b5c 0xf38f1c0e21c7ff0c 0xf79c78e0710e3ff8

def z410 : W := mkw 0x1ad01b6031200000 0x10d680db01890000 0xfff01ff03ff8000f 0x87ff80ff81ffc000

def z411 : W := mkw 0x0000000000000000 0x0000000000000000 0xb00f00002007e00c 0x6580780001003f00

def z412 : W := mkw 0x2000128144001402 0x010000940a2000a0 0x00000381c0000010 0x0000001c0e000000

def z413 : W := mkw 0x5fffdf7d82824000 0x7afffefbec141200 0xffffffffe3c7e01d 0xe7ffffffff1e3f00

def z414 : W := mkw 0x80000000021a0068 0x040000000010d003 0x00000000023800e1 0x080000000011c007

def z415 : W := mkw 0x3a5013a0356816c1 0x11d2809d01ab40b6 0x287003803ff81fef 0x9943801c01ffc0ff

def z416 : W := mkw 0xc4286096ce1f1868 0x06214304b670f8c3 0x2008e00fde3f18fb 0x490047007ef1f8c7

def z417 : W := mkw 0x3ad01be0356816c1 0x11d680df01ab40b6 0x0ff003f01ff800e3 0x887f801f80ffc007

def z418 : W := mkw 0x0342000001a04000 0x881a1000000d0200 0x0380000001c00000 0x801c0000000e0000

def z419 : W := mkw 0x5a75d72980000000 0x5ad3aeb94c000000 0xd87fff8fc0000010 0x06c3fffc7e000000

def z420 : W := mkw 0x1804920100000000 0x00c0249008000000 0x0800e381c0000010 0x0040071c0e000000

def z421 : W := mkw 0x058a085602c34aa4 0x202c5042b0161a55 0xe788007e03c718e9 0xcf3c4003f01e38c7

def z422 : W := mkw 0xba65f68b7d35bd02 0x8dd32fb45be9ade8 0xf87fff8ffc3fff1e 0x77c3fffc7fe1fff8

def z423 : W := mkw 0x9fefec483bf6e384 0xacff7f6241dfb71c 0xbffffc003fffe70f 0xf5ffffe001ffff38

def z424 : W := mkw 0x0000200248050800 0x0000010012402840 0x0008e00fc0070010 0x400047007e003800

def z425 : W := mkw 0x453fc53d80000000 0x6a29fe29ec000000 0xcc7fe3ffc0000010 0x0663ff1ffe000000

def z426 : W := mkw 0x9f6fe40b7bb7e902 0x8cfb7f205bddbf48 0xbfffe00fffffe01f 0xe5ffff007fffff00

def z427 : W := mkw 0xc43861348a160000 0x0621c309a450b000 0xec78e3ffde3f001b 0x4763c71ffef1f800

def z428 : W := mkw 0x9f6ff6093bb6c000 0x8cfb7fb049ddb600 0xffffff8fffffe01f 0xe7fffffc7fffff00

def z429 : W := mkw 0x3d8f9e5f32c3efa6 0x21ec7cf2f9961f7d 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z430 : W := mkw 0x3bc69a4031e0c681 0x99de34d2018f0634 0x13871c0021c0e704 0xb09c38e0010e0738

def z431 : W := mkw 0xfe7873b6ff3f1c69 0x17f3c39db7f9f8e3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z432 : W := mkw 0x1f6ee00038048000 0x08fb770001c02400 0xbfffe0003c07e00e 0x65ffff0001e03f00

def z433 : W := mkw 0x858b2cde4edf7bec 0x242c5966f276fbdf 0xf78f1c7e3fffffef 0xffbc78e3f1ffffff

def z434 : W := mkw 0xc43861b6ce1f1868 0x0621c30db670f8c3 0x0878e38fdc3f0012 0x4043c71c7ee1f800

def z435 : W := mkw 0xe43977bfce1f3d6a 0x0721cbbdfe70f9eb 0xec78ffffde3f1ffb 0x5f63c7fffef1f8ff

def z436 : W := mkw 0x47fa4974816802c1 0x7a3fd24ba40b4016 0x07f0007003f800e1 0x883f8003801fc007

def z437 : W := mkw 0x0000000000000000 0x0000000000000000 0xac7000001e38000b 0x0563800000f1c000

def z438 : W := mkw 0x201001a0356816c1 0x0100800d01ab40b6 0xec7003f03ff81fef 0x9f63801f81ffc0ff

def z439 : W := mkw 0x9f6ee0003bb6c000 0x8cfb770001ddb600 0x087fe0001c3fe002 0x6043ff0000e1ff00

def z440 : W := mkw 0xfefdffffff7fbfeb 0x17f7effffffbfdff 0xffffffffffffffff 0xffffffffffffffff

def z441 : W := mkw 0x00810c5e00412ba4 0x20040862f002095d 0xf7801c7e23c01fed 0x9fbc00e3f11e00ff

def z442 : W := mkw 0x3bc79e4931600681 0x79de3cf2498b0034 0x13871c0021c00704 0x909c38e0010e0038

def z443 : W := mkw 0x40000016c0010828 0x02000000b6000841 0x0000000fc0000010 0x000000007e000000

def z444 : W := mkw 0x5fefde5d80000000 0x7aff7ef2ec000000 0x138ffc0fc0000010 0x009c7fe07e000000

def z445 : W := mkw 0x3ad01be237eb7fe5 0x11d680df11bf5bff 0xfff01ff03fffffef 0xffff80ff81ffffff

def z446 : W := mkw 0xb805b68b7e1fbd6a 0x05c02db45bf0fdeb 0xf80fff8ffe3fffff 0x7fc07ffc7ff1ffff

def z447 : W := mkw 0x3bc31e4831e06785 0x31de18f2418f033c 0x13871c0021c0e704 0xb09c38e0010e0738

def z448 : W := mkw 0x1bc79e4900c06384 0x78de3cf24806031c 0x13871c0021c0e704 0xb09c38e0010e0738

def z449 : W := mkw 0x02d0096000000000 0x1016804b00000000 0x07f0007000000000 0x003f800380000000

def z450 : W := mkw 0x0000000202030820 0x0000000010101841 0x20000000020718e9 0x49000000001038c7

def z451 : W := mkw 0xda74f3a1cc1c1048 0x5ed3a79d0e60e082 0x0870e381dc380012 0x0043871c0ee1c000

def z452 : W := mkw 0x00810c4800402384 0x200408624002011c 0x00001c0000000700 0x100000e000000038

def z453 : W := mkw 0x3a5013a035281441 0x11d2809d01a940a2 0xec7003f01e3818eb 0x0f63801f80f1c0c7

def z454 : W := mkw 0x3bc79e493000a502 0x79de3cf249800528 0x13871c002000e704 0x309c38e001000738

def z455 : W := mkw 0x1805b60b4805a902 0x00c02db05a402d48 0xd80fff8fc007e010 0x66c07ffc7e003f00

def z456 : W := mkw 0x050a001602834820 0x00285000b0141a41 0xf78f007e23c7f8ed 0xefbc7803f11e3fc7

def z457 : W := mkw 0x0000000000000000 0x0000000000000000 0xf0001c0020001f0c 0x178000e0010000f8

def z458 : W := mkw 0x852a60000a964000 0x042953000054b200 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z459 : W := mkw 0xc77a61b6cfbf5868 0x8e3bd30db67dfac3 0xeff8e3ffdfff18fb 0xcf7fc71ffefff8c7

def z460 : W := mkw 0x3ad03be27d6d1ec1 0x11d681df13eb68f6 0xfff8ffffffff1fff 0xdfffc7fffffff8ff

def z461 : W := mkw 0x9e6860003b360000 0x04f3430001d9b000 0xbff8e0003fff000f 0xc5ffc70001fff800

def z462 : W := mkw 0x02c0084001600281 0x10160042000b0014 0x0380000001c00000 0x801c0000000e0000

def z463 : W := mkw 0x050a000002824000 0x0028500000141200 0x000f00000007e000 0x6000780000003f00

def z464 : W := mkw 0x00811e4900000000 0x700408f248000000 0x00001c0000000000 0x000000e000000000

def z465 : W := mkw 0xf834f3a1fc1c944a 0x07c1a79d0fe0e4a2 0x0870e381dc380012 0x0043871c0ee1c000

def z466 : W := mkw 0x3ad11fea35693fc1 0x11d688ff51ab49fe 0xffff1ffe3fffffef 0xfffff8fff1ffffff

def z467 : W := mkw 0x3bd79fe9356816c1 0x79debcff49ab40b6 0xfff71ff03ff81fef 0x9fffb8ff81ffc0ff

def z468 : W := mkw 0xc52fe41fca170828 0x6e297f20fe50b841 0x000fe00fc0070010 0x40007f007e003800

def z469 : W := mkw 0x3ad4bbe17d6c96c3 0x11d6a5df0beb64b6 0xfff0fff1fff81fff 0x9fff87ff8fffc0ff

def z470 : W := mkw 0x3805b6897c04b502 0x01c02db44be025a8 0x1807ff81fc00e716 0x30c03ffc0fe00738

def z471 : W := mkw 0x3ad59fe9356816c1 0x11d6acff49ab40b6 0xfffffffffff81fff 0x9fffffffffffc0ff

def z472 : W := mkw 0x7ffa5bf4b56816c1 0x7bffd2dfa5ab40b6 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z473 : W := mkw 0xfef85bf4b77a16e9 0x17f7c2dfa5bbd0b7 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z474 : W := mkw 0x4001041d80000000 0x62000820ec000000 0x0000000fc0000010 0x000000007e000000

def z475 : W := mkw 0x3895bfeb7c4dbfc3 0x11c4adff5be26dfe 0xf80ffffffc07fffe 0x7fc07fffffe03fff

def z476 : W := mkw 0x9f6ee0827fbfd868 0x8cfb770413fdfec3 0xbfffe0003ffff8ef 0xedffff0001ffffc7

def z477 : W := mkw 0x0004a00148048002 0x000025000a402400 0x0000e001c0000010 0x000007000e000000

def z478 : W := mkw 0xde7cf3b7ce1f1868 0x5ef3e79dbe70f8c3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z479 : W := mkw 0xbfffffeb7fffffc3 0x9dffffff5bfffffe 0xffffffffffffffff 0xffffffffffffffff

def z480 : W := mkw 0x0001040800002100 0x0000082040000108 0x10071c002000e704 0x308038e001000738

def z481 : W := mkw 0x3b47960931a0e502 0x89da3cb0498d0728 0x13871c0021c0e704 0xb09c38e0010e0738

def z482 : W := mkw 0x9f6ee0000a160000 0x0cfb77000050b000 0xbfffe0001e3f000b 0x45ffff0000f1f800

def z483 : W := mkw 0x3b47b68b7da5fd02 0x89da3db45bed2fe8 0xfb8fff8ffdc7ff1e 0xf7dc7ffc7fee3ff8

def z484 : W := mkw 0xc7fa497483b24000 0xfe3fd24ba41d9200 0x07f0007003f80001 0x803f8003801fc000

def z485 : W := mkw 0xc53b65bece9f796c 0x2629db2df674fbcb 0xec7fe3ffde3ff8fb 0x6f63ff1ffef1ffc7

def z486 : W := mkw 0x1f6ec00031a0c000 0x88fb7600018d0600 0x9fffe00021c0e004 0xa4ffff00010e0700

def z487 : W := mkw 0x058b0c5e02c36ba4 0x202c5862f0161b5d 0x47801c7e03c01fe1 0x9a3c00e3f01e00ff

def z488 : W := mkw 0xe43861b6ff7f1ee9 0x0721c30db7fbf8f7 0xec78e3ffffff1fff 0xdf63c71ffffff8ff

def z489 : W := mkw 0x0408001402020020 0x00204000a0101001 0x04000070020000e1 0x0820000380100007

def z490 : W := mkw 0x5bf7df6980000000 0x7adfbefb4c000000 0x1bf7ff81c0000010 0x00dfbffc0e000000

def z491 : W := mkw 0x47ffcd7d80000000 0x7a3ffe6bec000000 0x07ffe07fc0000010 0x003fff03fe000000

def z492 : W := mkw 0x452fe41fc805a902 0x6a297f20fe402d48 0x000fe00fc007e010 0x60007f007e003f00

def z493 : W := mkw 0x1fcb0c5e33e36ba4 0x20fe5862f19f1b5d 0xffff1c7e3fffffef 0xfffff8e3f1ffffff

def z494 : W := mkw 0x1fefcc5e02c36ba4 0x28ff7e62f0161b5d 0xfffffc7e23c7ffed 0xffffffe3f11e3fff

def z495 : W := mkw 0xc428401482120028 0x06214200a4109001 0x0000000000000000 0x0000000000000000

def z496 : W := mkw 0x4090097480000000 0x7204804ba4000000 0x0000007000000000 0x0000000380000000

def z497 : W := mkw 0x1805b60938048000 0x00c02db049c02400 0xf80fff8ffc07e01e 0x67c07ffc7fe03f00

def z498 : W := mkw 0xfc3cf3b7fe1f9c6a 0x07e1e79dbff0fce3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z499 : W := mkw 0x0000200008040000 0x0000010000402000 0xa808e0001c07000a 0x4540470000e03800

def z500 : W := mkw 0x852a400002924000 0x8c29520000149200 0x0000000000000000 0x0000000000000000

def z501 : W := mkw 0xc6f84974837a02e9 0x1637c24ba41bd017 0x07f0007003f800e1 0x883f8003801fc007

def z502 : W := mkw 0x3805b6093804a502 0x01c02db049c02528 0xb80ffc003c07e70e 0x75c07fe001e03f38

def z503 : W := mkw 0x00900960004802c1 0x1004804b00024016 0x00000070000000e0 0x0800000380000007

def z504 : W := mkw 0x0000000031a0c000 0x80000000018d0600 0x0000000021c0e004 0xa0000000010e0700

def z505 : W := mkw 0x20811edf44413fa6 0x210408f6fa2209fd 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z506 : W := mkw 0xc53fe5bfce1f1868 0x6e29ff2dfe70f8c3 0xec7fe3ffde3f18fb 0x4f63ff1ffef1f8c7

def z507 : W := mkw 0x2001368b7c05bd02 0x010009b45be02de8 0x60001f8ffc07ff1e 0x730000fc7fe03ff8

def z508 : W := mkw 0xbaf4fbe03d7c96c1 0x9dd7a7df01ebe4b6 0xfff0fff03ff81fef 0x9fff87ff81ffc0ff

def z509 : W := mkw 0xc52fe41d8a96c000 0xee297f20ec54b600 0x000fe00fc007e010 0x60007f007e003f00

def z510 : W := mkw 0x3ad01be0044816c1 0x11d680df002240b6 0xdff01ff000001fe0 0x1eff80ff800000ff

def z511 : W := mkw 0x0103040800806104 0x2008182040040308 0x000700000000e000 0x2000380000000700

def z512 : W := mkw 0x858b2c5e3bf7eba4 0xa42c5962f1dfbf5d 0xf78f1c7e3fffffef 0xffbc78e3f1ffffff

def z513 : W := mkw 0x0010012000000000 0x0000800900000000 0xcc7003f000000000 0x0663801f80000000

def z514 : W := mkw 0x1805b68b4c051800 0x00c02db45a6028c0 0xf80fff8fdc07181a 0x47c07ffc7ee038c0

def z515 : W := mkw 0x1a44a00039248000 0x00d2250001c92400 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z516 : W := mkw 0x0001040a02c36ba4 0x0000082050161b5d 0xf00f1c0e23c7ffed 0xff8078e0711e3fff

def z517 : W := mkw 0x452fc41f82836924 0x6a297e20fc141b49 0x000fe00fc007e010 0x60007f007e003f00

def z518 : W := mkw 0xfc3873b6fe1f1c68 0x07e1c39db7f0f8e3 0xfc78fffffe3f1fff 0x5fe3c7fffff1f8ff

def z519 : W := mkw 0x1b46800000000000 0x08da340000000000 0x1387000000000000 0x009c380000000000

def z520 : W := mkw 0x3ad01be0356816c1 0x11d680df01ab40b6 0x53801ff021c01fe4 0x9a9c00ff810e00ff

def z521 : W := mkw 0x9a64e00039348000 0x8cd3270001c9a400 0xb87fe0003c3fe00e 0x65c3ff0001e1ff00

def z522 : W := mkw 0xc43861b6cedf7bec 0x0621c30db676fbdf 0xec78e3ffffffffff 0xff63c71fffffffff

def z523 : W := mkw 0x00901b6000000000 0x100480db00000000 0x40001ff000000000 0x020000ff80000000

def z524 : W := mkw 0x876a400003b24000 0x8c3b5200001d9200 0xb7ff000023ffe00d 0xe5bff800011fff00

def z525 : W := mkw 0x259b1ffe06cb7fe5 0x312cd8fff0365bff 0xf78f1ffe23c7ffed 0xffbc78fff11e3fff

def z526 : W := mkw 0x1fcf9e5f02c36ba4 0x78fe7cf2f8161b5d 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z527 : W := mkw 0xdffee974bbb6c000 0xfefff74ba5ddb600 0xbfffe0703fffe00f 0xe5ffff0381ffff00

def z528 : W := mkw 0xc43841b6c61b1868 0x0621c20db630d8c3 0x447003ffc23818f1 0x0a23801ffe11c0c7

def z529 : W := mkw 0x3804b2817c049402 0x01c025940be024a0 0xf800ff81fc001f1e 0x17c007fc0fe000f8

def z530 : W := mkw 0xfffffffffe1fbd6a 0x7ffffffffff0fdeb 0xfffffffffe3fffff 0x7ffffffffff1ffff

def z531 : W := mkw 0x058a085402c242a4 0x202c5042a0161215 0xb78f007023c7e0ed 0xedbc7803811e3f07

def z532 : W := mkw 0x3d0fb69f7e87fd26 0x21e87db4fbf43fe9 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z533 : W := mkw 0x1ac01a4000000000 0x10d600d200000000 0x13801c0000000000 0x009c00e000000000

def z534 : W := mkw 0x1a50132000000000 0x10d2809900000000 0x0870038000000000 0x0043801c00000000

def z535 : W := mkw 0x4010132180000000 0x520080990c000000 0x00000381c0000010 0x0000001c0e000000

def z536 : W := mkw 0x1bc79e4931a0c000 0xf8de3cf2498d0600 0x13871c0021c0e004 0xa09c38e0010e0700

def z537 : W := mkw 0x7fffdffdb5281441 0x7bfffeffeda940a2 0xdfffffffdc380012 0x06fffffffee1c000

def z538 : W := mkw 0x3d0fb68b7e87fd02 0x01e87db45bf43fe8 0xff8fff8fffc7ff1f 0xf7fc7ffc7ffe3ff8

def z539 : W := mkw 0x7fffdfffc4013d02 0x7bfffefffe2009e8 0xdfffffffc0001f10 0x16fffffffe0000f8

def z540 : W := mkw 0x60911ffd844816c1 0x730488ffec2240b6 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z541 : W := mkw 0x0080084202c36ba4 0x0004004210161b5d 0xf7801c7023c7ffed 0xffbc00e3811e3fff

def z542 : W := mkw 0xc4b97fffce1f1868 0x7625cbfffe70f8c3 0xec78ffffde3f18fb 0x4f63c7fffef1f8c7

def z543 : W := mkw 0x1d0ea0003a86c000 0x00e8750001d43600 0xbf8fe0003fc7e00f 0xe5fc7f0001fe3f00

def z544 : W := mkw 0xc4b96dfece5f3bec 0x2625cb6ff672f9df 0xec78ffffde3f1ffb 0x5f63c7fffef1f8ff

def z545 : W := mkw 0x5fffdf7f82030820 0x7afffefbfc101841 0xffffffffc20718f9 0x4ffffffffe1038c7

def z546 : W := mkw 0x058b2cde4ec77ba4 0x202c5966f2763bdd 0xff8fffffffc7ffff 0xfffc7ffffffe3fff

def z547 : W := mkw 0x1f6ec00031200000 0x08fb760001890000 0xbfffe0003ff8000f 0x85ffff0001ffc000

def z548 : W := mkw 0x2001160900002502 0x010008b048000128 0x00001c0000000700 0x100000e000000038

def z549 : W := mkw 0x07db0d7e03eb6be5 0x303ed86bf01f5b5f 0xf7ff1c7e23ffffed 0xffbff8e3f11fffff

def z550 : W := mkw 0x380032827c051c00 0x01c0019413e028e0 0xf808ff8ffc071f1e 0x57c047fc7fe038f8

def z551 : W := mkw 0x8000200039348000 0x8400010001c9a400 0x000000001c380002 0x0000000000e1c000

def z552 : W := mkw 0x0408001602c36ba4 0x00204000b0161b5d 0xe408007e23c7ffed 0xff204003f11e3fff

def z553 : W := mkw 0xdf7ef321bbb6c000 0xdefbf7990dddb600 0xbfffe381ffffe01f 0xe5ffff1c0fffff00

def z554 : W := mkw 0x1bd79f6900000000 0x78debcfb48000000 0xdff71ff000000000 0x06ffb8ff80000000

def z555 : W := mkw 0xdfffff7fbbf7eba4 0xfefffffbfddfbf5d 0xffffffffffffffff 0xffffffffffffffff

def z556 : W := mkw 0x20000080044816c1 0x01000004002240b6 0x0000000000001fe0 0x18000000000000ff

def z557 : W := mkw 0xdfffff7fca170828 0x7efffffbfe50b841 0xdfffffffc0070010 0x46fffffffe003800

def z558 : W := mkw 0x9f6ee0163bb7c820 0x8cfb7700b1ddbe41 0xffffe07e3ffff8ef 0xefffff03f1ffffc7

def z559 : W := mkw 0x058b0c5e02836924 0x202c5862f0141b49 0xd78f1c7e0007e000 0x66bc78e3f0003f00

def z560 : W := mkw 0x4270412080000000 0x5a13820904000000 0x0070000000000000 0x0003800000000000

def z561 : W := mkw 0x058b0c5c00400280 0x202c5862e0020014 0xf78f1c7e23c01fed 0x9fbc78e3f11e00ff

def z562 : W := mkw 0x3801168b74013d02 0x01c008b45ba009e8 0xf8001f8ffc001f1e 0x17c000fc7fe000f8

def z563 : W := mkw 0x050a000202c36ba4 0x0028500010161b5d 0xb78f000023c7ffed 0xfdbc7800011e3fff

def z564 : W := mkw 0xc03061a0cc1c1048 0x0601830d0660e082 0xec70e3f1de3818fb 0x0f63871f8ef1c0c7

def z565 : W := mkw 0x7a74d3a1b5281441 0x5bd3a69d0da940a2 0x0870e381dc380012 0x0043871c0ee1c000

def z566 : W := mkw 0x3a400080356816c1 0x01d2000401ab40b6 0xbff000003ff81fef 0x9dff800001ffc0ff

def z567 : W := mkw 0x7815b7bffc0dbd6a 0x03c0adbdffe06deb 0xf80ffffffc07fffe 0x7fc07fffffe03fff

def z568 : W := mkw 0x07da097403ea42e5 0x303ed04ba01f5217 0x07f0007003f800e1 0x883f8003801fc007

def z569 : W := mkw 0xdfffff7db9348000 0xfefffffbedc9a400 0xdfffffffdc380012 0x06fffffffee1c000

def z570 : W := mkw 0x0240000001200000 0x0012000000090000 0x07f0000003f80001 0x803f8000001fc000

def z571 : W := mkw 0x1805a40b7805a902 0x00c02d205bc02d48 0xb80fe00ffc07e01e 0x65c07f007fe03f00

def z572 : W := mkw 0xfc2df69ffe17bd2a 0x07e16fb4fff0bde9 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z573 : W := mkw 0x00810c5e02c36ba4 0x20040862f0161b5d 0x60001c7e23c7ffed 0xfb0000e3f11e3fff

def z574 : W := mkw 0x3ed81bf6376b1ee1 0x11f6c0dfb1bb58f7 0xfff81ffe3fff1fef 0xdfffc0fff1fff8ff

def z575 : W := mkw 0x1800120000000000 0x00c0009000000000 0xd8001f8000000000 0x06c000fc00000000

def z576 : W := mkw 0x0080084000400280 0x0004004200020014 0x40001c7000001fe0 0x1a0000e3800000ff

def z577 : W := mkw 0x0408000002020000 0x0020400000101000 0xa408000002070009 0x4520400000103800

def z578 : W := mkw 0x5fffffffcc051800 0x7afffffffe6028c0 0xffffffffdc07181a 0x47fffffffee038c0

def z579 : W := mkw 0x9c2ce0003a168000 0x04e1670001d0b400 0xbc7fe0003e3fe00f 0x65e3ff0001f1ff00

def z580 : W := mkw 0x5fffff7db8048000 0x7afffffbedc02400 0xfffffffffc07e01e 0x67ffffffffe03f00

def z581 : W := mkw 0x208008c0356816c1 0x0104004601ab40b6 0xf7801c703ff81fef 0x9fbc00e381ffc0ff

def z582 : W := mkw 0x0000008004001000 0x0000000400200080 0xe80003801c00180a 0x0740001c00e000c0

def z583 : W := mkw 0x01830c4a02c36ba4 0x200c186250161b5d 0x33871c0023c7ffed 0xf99c38e0011e3fff

def z584 : W := mkw 0x3fda1be037ea56c1 0x11fed0df01bf52b6 0xffff1ff03fffffef 0xfffff8ff81ffffff

def z585 : W := mkw 0x843861a00e1e1040 0x0421c30d0070f082 0xec78e3f01e3f18eb 0x4f63c71f80f1f8c7

def z586 : W := mkw 0xfffefbf6ffffdee9 0x9ffff7dfb7fffef7 0xffffffffffffffff 0xffffffffffffffff

def z587 : W := mkw 0x5ef85b7480000000 0x12f7c2dba4000000 0xdff8ffffc0000010 0x06ffc7fffe000000

def z588 : W := mkw 0x200020827c05bd02 0x0100010413e02de8 0xe808e38ffc07ff1e 0x7740471c7fe03ff8

def z589 : W := mkw 0x050fa41f4a87e926 0x20287d20fa543f49 0x000fe00fc007e010 0x60007f007e003f00

def z590 : W := mkw 0x2000008035281441 0x0100000401a940a2 0x000000001c380002 0x0000000000e1c000

def z591 : W := mkw 0x001001a004081040 0x0000800d00204082 0x087003801c380002 0x0043801c00e1c000

def z592 : W := mkw 0x801021a24e1f1868 0x0400810d1270f8c3 0xec7003f01e3f18eb 0x4f63801f80f1f8c7

def z593 : W := mkw 0x2000008237eb7fe5 0x0100000411bf5bff 0x200000003fffffef 0xf900000001ffffff

def z594 : W := mkw 0x3ac5becb7d65bf83 0x11d62df65beb2dfc 0xfb8fff8ffdc7ff1e 0xf7dc7ffc7fee3ff8

def z595 : W := mkw 0xc7fa4974821a0068 0x7e3fd24ba410d003 0x07f00070023800e1 0x083f80038011c007

def z596 : W := mkw 0xdfffff7d8a96c000 0xfefffffbec54b600 0xdfffffffc007e010 0x66fffffffe003f00

def z597 : W := mkw 0x459b1f7f82c36ba4 0x722cd8fbfc161b5d 0xf78f1fffe3c7fffd 0xffbc78ffff1e3fff

def z598 : W := mkw 0x050b041e02c36ba4 0x20285820f0161b5d 0x200f000e23c7ffed 0xf9007800711e3fff

def z599 : W := mkw 0x3ac01ac0356816c1 0x11d600d601ab40b6 0x33801c003ff81fef 0x999c00e001ffc0ff

def z600 : W := mkw 0x058b0c5c02c263a4 0x202c5862e016131d 0x17871c7023c0e7e5 0xb8bc38e3811e073f

def z601 : W := mkw 0x5fffdffd84081040 0x7afffeffec204082 0xffffffffde3818fb 0x0ffffffffef1c0c7

def z602 : W := mkw 0x3805b68b7c05bd02 0x01c02db45be02de8 0x080fe38fdc07e012 0x60407f1c7ee03f00

def z603 : W := mkw 0x9a64e00039348000 0x8cd3270001c9a400 0xbff0e0003ff8000f 0x85ff870001ffc000

def z604 : W := mkw 0x3804b2803c049400 0x01c0259401e024a0 0xf80fff803c07ff0e 0x77c07ffc01e03ff8

def z605 : W := mkw 0x9feee8543bf6c2a4 0xacff7742a1dfb615 0xbfffe0703fffe0ef 0xedffff0381ffff07

def z606 : W := mkw 0x0000000000000000 0x0000000000000000 0xe4000070020018e9 0x0f200003801000c7

def z607 : W := mkw 0x0080084000400280 0x0004004200020014 0x13801c0021c00704 0x909c00e0010e0038

def z608 : W := mkw 0x050b040a02836900 0x0028582050141b48 0xf78f1c0e23c7ff0d 0xf7bc78e0711e3ff8

def z609 : W := mkw 0x0010012000080040 0x0000800900004002 0x04700070023800e1 0x082380038011c007

def z610 : W := mkw 0xbf6ee0803ffed6c1 0x8dfb770401fff6b6 0xbfffe0003fffffef 0xfdffff0001ffffff

def z611 : W := mkw 0x3805b60b7805ad02 0x01c02db05bc02d68 0x100ffc0fe007e714 0x70807fe07f003f38

def z612 : W := mkw 0x3ac01a4031600681 0x11d600d2018b0034 0xbff01c003ff8070f 0x95ff80e001ffc038

def z613 : W := mkw 0xc4384136821b0868 0x0621c209b410d843 0xe478007e023f18e9 0x4f23c003f011f8c7

def z614 : W := mkw 0xbf7ef3a03fbed441 0x9dfbf79d01fdf6a2 0xbfffe3803fffe00f 0xe5ffff1c01ffff00

def z615 : W := mkw 0x1a44800031208000 0x88d2240001890400 0x0000000000000000 0x0000000000000000

def z616 : W := mkw 0x4428401480000000 0x02214200a4000000 0x0008e00fc0000010 0x000047007e000000

def z617 : W := mkw 0x058a085602c36ba4 0x202c5042b0161b5d 0x2780007023c7ffed 0xf93c0003811e3fff

def z618 : W := mkw 0x5fffdf7f80412ba4 0x7afffefbfc02095d 0xdfffffffc0001ff0 0x1efffffffe0000ff

def z619 : W := mkw 0x380032827c05bd02 0x01c0019413e02de8 0xf8001f803c07ff0e 0x77c000fc01e03ff8

def z620 : W := mkw 0x3815b7ab7c0dbd42 0x01c0adbd5be06dea 0xfc7ffffffe3fffff 0x7fe3fffffff1ffff

def z621 : W := mkw 0x3ad5bfeb7c05bd02 0x11d6adff5be02de8 0xfffffffffc07ff1e 0x77ffffffffe03ff8

def z622 : W := mkw 0xbad03be03ffed6c1 0x95d681df01fff6b6 0xfff01ff03fffffef 0xffff80ff81ffffff

def z623 : W := mkw 0x076a400000000000 0x083b520000000000 0x07f0000000000000 0x003f800000000000

def z624 : W := mkw 0x7ffffffffd6dbfc3 0x7bffffffffeb6dfe 0xffffffffffffffff 0xffffffffffffffff

def z625 : W := mkw 0x00000000016802c1 0x00000000000b4016 0x0000000003f800e1 0x88000000001fc007

def z626 : W := mkw 0x3fcb1e5e33e36fa5 0x31fe58f2f19f1b7d 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z627 : W := mkw 0x852ee0000a96c000 0x8c2977000054b600 0xb78fe00023c7e00d 0xe5bc7f00011e3f00

def z628 : W := mkw 0xbf6ef2803fb6d400 0x8dfb779401fdb6a0 0xffffff803fffff0f 0xf7fffffc01fffff8

def z629 : W := mkw 0xc43de5bfce1fb96a 0x0621ef2dfe70fdcb 0xec7fe3ffde3ff8fb 0x6f63ff1ffef1ffc7

def z630 : W := mkw 0x2000000031600681 0x01000000018b0034 0x0000000021c00704 0x90000000010e0038

def z631 : W := mkw 0x40911f7f80412ba4 0x720488fbfc02095d 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z632 : W := mkw 0x1d8fac5e3ac7eba4 0x20ec7d62f1d63f5d 0xff8ffc7e3fc7ffef 0xfffc7fe3f1fe3fff

def z633 : W := mkw 0x20901be0044816c1 0x110480df002240b6 0xec701ff01e381feb 0x1f6380ff80f1c0ff

def z634 : W := mkw 0x040820964e071820 0x00204104b27038c1 0xec08e3ffde0718fb 0x4f60471ffef038c7

def z635 : W := mkw 0x0182084000c04284 0x200c104200060214 0x0380000001c00000 0x801c0000000e0000

def z636 : W := mkw 0xff7ff7bfffbffd6a 0x8ffbffbdfffdffeb 0xffffffffffffffff 0xffffffffffffffff

def z637 : W := mkw 0x00810c5e00412ba4 0x20040862f002095d 0xf00f1c7e2007ffec 0x7f8078e3f1003fff

def z638 : W := mkw 0x3ad59fe93568b7c3 0x11d6acff49ab45be 0xfff71ff03ff8ffef 0xbfffb8ff81ffc7ff

def z639 : W := mkw 0xdf6ee016fbb7c828 0x8efb7700b7ddbe41 0xbfffe00fffffe01f 0xe5ffff007fffff00

def z640 : W := mkw 0x5fffdf7f82836924 0x7afffefbfc141b49 0xdfffffffc007e010 0x66fffffffe003f00

def z641 : W := mkw 0x1fefcc5c00000000 0x28ff7e62e0000000 0xdffffc7e00000000 0x06ffffe3f0000000

def z642 : W := mkw 0x2000128004001400 0x01000094002000a0 0x40001f8000001f00 0x120000fc000000f8

def z643 : W := mkw 0x258b1edf46c37fa6 0x212c58f6fa361bfd 0xf78f1fffe3c7fffd 0xffbc78ffff1e3fff

def z644 : W := mkw 0x0107840900000000 0x68083c2048000000 0x0007000000000000 0x0000380000000000

def z645 : W := mkw 0xbef87be03f7e16c1 0x15f7c3df01fbf0b6 0xfff8fff03fff1fef 0xdfffc7ff81fff8ff

def z646 : W := mkw 0x9f6ee0827fb7d800 0x8cfb770413fdbec0 0xffffe38ffffff81f 0xe7ffff1c7fffffc0

def z647 : W := mkw 0xc030412080180048 0x060182090400c002 0x0070000000380000 0x000380000001c000

def z648 : W := mkw 0x3805968b44013d02 0x01c02cb45a2009e8 0xd80fff8fc0001f10 0x16c07ffc7e0000f8

def z649 : W := mkw 0x852fe40b4a97e902 0x8c297f205a54bf48 0x000fe00fc007e010 0x60007f007e003f00

def z650 : W := mkw 0x39879e4930c0e786 0x21cc3cf24986073c 0x13871c0021c0e704 0xb09c38e0010e0738

def z651 : W := mkw 0x0001041e00012924 0x20000820f0000949 0x0000000e00000000 0x0000000070000000

def z652 : W := mkw 0x3804b2837c059c02 0x01c025941be02ce0 0xe808e38fdc07181a 0x4740471c7ee038c0

def z653 : W := mkw 0x452a401480000000 0x6a295200a4000000 0x0000000000000000 0x0000000000000000

def z654 : W := mkw 0x0000008244011800 0x00000004122008c0 0x4000038fc0001810 0x0200001c7e0000c0

def z655 : W := mkw 0x38901be0344816c1 0x11c480df01a240b6 0xf8001ff03c001fee 0x1fc000ff81e000ff

def z656 : W := mkw 0xda74f321b9348000 0xded3a7990dc9a400 0x0870e381dc380012 0x0043871c0ee1c000

def z657 : W := mkw 0xdfffff7d8a160000 0x7efffffbec50b000 0xffffffffde3f001b 0x47fffffffef1f800

def z658 : W := mkw 0xc4386136ca1f0868 0x0621c309b650f843 0x0478e07fc23f00f1 0x4823c703fe11f807

def z659 : W := mkw 0x4010013480080068 0x02008009a4004003 0x00000070000000e0 0x0800000380000007

def z660 : W := mkw 0x401021b6cc0d1868 0x0200810db66068c3 0xe808e3ffdc0718fa 0x4f40471ffee038c7

def z661 : W := mkw 0x02d00960016802c1 0x1016804b000b4016 0xf7f01c7023f81fed 0x9fbf80e3811fc0ff

def z662 : W := mkw 0x3885becb7c45bf82 0x01c42df65be22dfc 0xff8fffffffc7ffff 0xfffc7ffffffe3fff

def z663 : W := mkw 0xc03061a2ce1f1868 0x0601830d1670f8c3 0x2870e381de3f18fb 0x4943871c0ef1f8c7

def z664 : W := mkw 0x0102000000804000 0x0008100000040200 0x1387000021c0e004 0xa09c3800010e0700

def z665 : W := mkw 0x1a40000000000000 0x00d2000000000000 0x9ff0000000000000 0x04ff800000000000

def z666 : W := mkw 0x45afcc5d80000000 0x6a2d7e62ec000000 0xd78ffc7fc0000010 0x06bc7fe3fe000000

def z667 : W := mkw 0x3805b68b7d6dbfc3 0x01c02db45beb6dfe 0xf80fff8fffffffff 0xffc07ffc7fffffff

def z668 : W := mkw 0x1804a0827c059800 0x00c0250413e02cc0 0xf80fe38ffc07f81e 0x67c07f1c7fe03fc0

def z669 : W := mkw 0xbf6ef2817fb6d402 0x8dfb77940bfdb6a0 0xbfffe381ffffe01f 0xe5ffff1c0fffff00

def z670 : W := mkw 0x0005a40b4805a902 0x00002d205a402d48 0xf00ffc0fe007ff1c 0x77807fe07f003ff8

def z671 : W := mkw 0x1fcf9e5d00000000 0x78fe7cf2e8000000 0xd78f1c7e00000000 0x06bc78e3f0000000

def z672 : W := mkw 0xe43861b6fe1fbd6a 0x0721c30db7f0fdeb 0xec78e3fffe3fffff 0x7f63c71ffff1ffff

def z673 : W := mkw 0xc5bb4d7e82db6bec 0x262dda6bf416db5f 0xf7ff1c7e23ffffed 0xffbff8e3f11fffff

def z674 : W := mkw 0x7fffdfffb7eb7fe5 0x7bfffefffdbf5bff 0xffffffffffffffff 0xffffffffffffffff

def z675 : W := mkw 0x3804a0827c05bd02 0x01c0250413e02de8 0xb80fe0003c07ff0e 0x75c07f0001e03ff8

def z676 : W := mkw 0xc4286096ce171828 0x06214304b670b8c1 0xe808e38fdc07181a 0x4740471c7ee038c0

def z677 : W := mkw 0x401001a0c4081048 0x0200800d06204082 0x00000381c0000010 0x0000001c0e000000

def z678 : W := mkw 0x058b0c4802c26384 0x202c58624016131c 0xb78f1c0023c7e70d 0xf5bc78e0011e3f38

def z679 : W := mkw 0x800020023bf7eba4 0x8400010011dfbf5d 0x200000003fffffef 0xf900000001ffffff

def z680 : W := mkw 0xc43841b4861a1068 0x0621c20da430d083 0xec7003f01e3818eb 0x0f63801f80f1c0c7

def z681 : W := mkw 0x058b0c5e02c36ba4 0x202c5862f0161b5d 0x400f1c7e0007ffe0 0x7a0078e3f0003fff

def z682 : W := mkw 0x842860160a170820 0x04214300b050b841 0xec78e07e1e3f18eb 0x4f63c703f0f1f8c7

def z683 : W := mkw 0x9f6a400033b24000 0x8cfb5200019d9200 0xbff000003ff8000f 0x85ff800001ffc000

def z684 : W := mkw 0x3a55b7ab7d2dbd43 0x11d2adbd5be96dea 0xf87fff8ffc3fff1e 0x77c3fffc7fe1fff8

def z685 : W := mkw 0x852ee0003bb6c000 0x8c29770001ddb600 0x200fe0003fffe00f 0xe1007f0001ffff00

def z686 : W := mkw 0x3805968934001400 0x01c02cb449a000a0 0xf80fff8ffc001f1e 0x17c07ffc7fe000f8

def z687 : W := mkw 0x3805b68b7ec7ffa6 0x01c02db45bf63ffd 0xf80fff8fffc7ffff 0xffc07ffc7ffe3fff

def z688 : W := mkw 0x38801ac034401680 0x01c400d601a200b4 0xff801ff03fc01fef 0x9ffc00ff81fe00ff

def z689 : W := mkw 0xc77a413483ba4068 0x8e3bd209a41dd203 0x07f0007003f800e1 0x883f8003801fc007

def z690 : W := mkw 0x5ffa5b7480000000 0x7affd2dba4000000 0xdff01ff000000000 0x06ff80ff80000000

def z691 : W := mkw 0x9f7ee1a03fbed040 0x8cfbf70d01fdf682 0xffffe3f03ffff8ef 0xefffff1f81ffffc7

def z692 : W := mkw 0x1fefde4900000000 0x78ff7ef248000000 0x9ffffc0000000000 0x04ffffe000000000

def z693 : W := mkw 0x058b0c5e02030820 0x202c5862f0101841 0xf78f1c7e020718e9 0x4fbc78e3f01038c7

def z694 : W := mkw 0x0004a00008048000 0x0000250000402400 0x000fe0000007e000 0x60007f0000003f00

def z695 : W := mkw 0x3ffedbe0356816c1 0x19fff6df01ab40b6 0xfffffff03ff81fef 0x9fffffff81ffc0ff

def z696 : W := mkw 0x9feffe493bb6c000 0xfcff7ff249ddb600 0xbffffc003fffe00f 0xe5ffffe001ffff00

def z697 : W := mkw 0x9f6fe41e3bb7e924 0xacfb7f20f1ddbf49 0xbfffe00e3fffe00f 0xe5ffff0071ffff00

def z698 : W := mkw 0x2005a48b7c05bd02 0x01002d245be02de8 0x200fe00ffc07ff1e 0x71007f007fe03ff8

def z699 : W := mkw 0x1b46800031a0c000 0x88da3400018d0600 0xbff700003ff8e00f 0xa5ffb80001ffc700

def z700 : W := mkw 0xf835f7abfc1dbd4a 0x07c1afbd5fe0edea 0xf87fff8ffc3fff1e 0x77c3fffc7fe1fff8

def z701 : W := mkw 0x050b041e02836924 0x20285820f0141b49 0xf00f1c0e2007ff0c 0x778078e071003ff8

def z702 : W := mkw 0x01830c4800c06384 0x200c18624006031c 0xf7871c7023c0ffed 0xbfbc38e3811e07ff

def z703 : W := mkw 0x1a5001a035281040 0x00d2800d01a94082 0xfff003f03ff818ef 0x8fff801f81ffc0c7

def z704 : W := mkw 0x3d8fbedf7c05bd02 0x21ec7df6fbe02de8 0xff8ffffffc07ff1e 0x77fc7fffffe03ff8

def z705 : W := mkw 0xdc3ce1b6fe1f9868 0x06e1e70db7f0fcc3 0xfc7fe3fffe3ff8ff 0x6fe3ff1ffff1ffc7

def z706 : W := mkw 0x7895bffffc05bd02 0x73c4adffffe02de8 0xf80ffffffc07ff1e 0x77c07fffffe03ff8

def z707 : W := mkw 0x44b8497480000000 0x0225c24ba4000000 0xdff8ffffc0000010 0x06ffc7fffe000000

def z708 : W := mkw 0x5fffdf7d82020000 0x7afffefbec101000 0xffffffffc2070019 0x47fffffffe103800

def z709 : W := mkw 0x250a20827e87fd02 0x0128510413f43fe8 0xb78f00003fc7ff0f 0xf5bc780001fe3ff8

def z710 : W := mkw 0x000020827c059800 0x0000010413e02cc0 0x200000003c07f80e 0x6100000001e03fc0

def z711 : W := mkw 0x800020827e1f9868 0x0400010413f0fcc3 0x200000003e3ff8ef 0x6900000001f1ffc7

def z712 : W := mkw 0x652fc49db56816c1 0x6b297e24edab40b6 0x200fe00ffff81fff 0x99007f007fffc0ff

def z713 : W := mkw 0x5b5681b6f5a9d868 0x8adab40db7ad4ec3 0x538703ffe1c0f8f4 0xaa9c381fff0e07c7

def z714 : W := mkw 0x3987becb7ec7ffa6 0x21cc3df65bf63ffd 0x33871c003fc7ffef 0xf99c38e001fe3fff

def z715 : W := mkw 0xdfffdf7d82da42ec 0x7efffefbec16d217 0xdfffffffc3f800f1 0x8efffffffe1fc007

def z716 : W := mkw 0x3ac03ac27d65bf83 0x11d601d613eb2dfc 0x33801c003dc7ff0e 0xf19c00e001ee3ff8

def z717 : W := mkw 0x443841b6860b1860 0x0221c20db43058c3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z718 : W := mkw 0x5a74d32382c36ba4 0x5ad3a6991c161b5d 0x2870e381e3c7fffd 0xf943871c0f1e3fff

def z719 : W := mkw 0x67fa69f6fc05bd02 0x7b3fd34fb7e02de8 0x27f000703c07ff0e 0x713f800381e03ff8

def z720 : W := mkw 0x443cc13580000000 0x4a21e609ac000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z721 : W := mkw 0xc5ba69f6cedf7bec 0x262dd34fb676fbdf 0x27f000703fffffef 0xf93f800381ffffff

def z722 : W := mkw 0xba74f3a17d3c9443 0x9dd3a79d0be9e4a2 0x0870e381dc380012 0x0043871c0ee1c000

def z723 : W := mkw 0x458b0c5ec2c36bac 0x222c5862f6161b5d 0xf78f1c7fe3c7fffd 0xffbc78e3ff1e3fff

def z724 : W := mkw 0x453fc53d80000000 0x6a29fe29ec000000 0x400fe3ffc0000010 0x02007f1ffe000000

def z725 : W := mkw 0x3d8ebad57ec6d6a6 0x21ec75d6abf636b5 0x0f80e3f1dfc000f3 0x887c071f8efe0007

def z726 : W := mkw 0x058b0c5e02c36ba4 0x202c5862f0161b5d 0xff8fffffe3c7fffd 0xfffc7fffff1e3fff

def z727 : W := mkw 0xfee87a56fb770ea9 0x17f743d2b7dbb875 0x1388fc0fe1c70714 0xd09c47e07f0e3838

def z728 : W := mkw 0x0080084000400280 0x0004004200020014 0xf78f1c7023c7ffed 0xffbc78e3811e3fff

def z729 : W := mkw 0x44b8497480000000 0x7225c24ba4000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z730 : W := mkw 0x7fffdf7db0008402 0x7bfffefbed800420 0xdfffffffc0000010 0x06fffffffe000000

def z731 : W := mkw 0x2005a48b7c05bd02 0x01002d245be02de8 0x200700003c07ff0e 0x7100380001e03ff8

def z732 : W := mkw 0xc43861b6ce1f3968 0x0621c30db670f9cb 0xec78e3fffe3fffff 0x7f63c71ffff1ffff

def z733 : W := mkw 0x02d5ad6b496dabc3 0x1016ad6b5a4b6d5e 0x07ffe07fc3ffe0f1 0xe83fff03fe1fff07

def z734 : W := mkw 0xe43861b6fe1fbd6a 0x0721c30db7f0fdeb 0x247000703e3fffef 0x7923800381f1ffff

def z735 : W := mkw 0x3a54b3a03d2c9441 0x11d2a59d01e964a2 0x0870e3801c380002 0x0043871c00e1c000

def z736 : W := mkw 0x3805b60b7805ad02 0x01c02db05bc02d68 0xd80fff8fe007e714 0x76c07ffc7f003f38

def z737 : W := mkw 0x1a45960900000000 0x00d22cb048000000 0xdfffff8fc0000010 0x06fffffc7e000000

def z738 : W := mkw 0x5f7fc53d80000000 0x6afbfe29ec000000 0xdfffe3ffc0000010 0x06ffff1ffe000000

def z739 : W := mkw 0xc7fa497483f242a4 0xfe3fd24ba41f9215 0x07f0007003f800e1 0x883f8003801fc007

def z740 : W := mkw 0x200020827c05bd02 0x0100010413e02de8 0x000000001c001f02 0x1000000000e000f8

def z741 : W := mkw 0x3ad49be0356816c1 0x11d6a4df01ab40b6 0xfffffff03ff81fef 0x9fffffff81ffc0ff

def z742 : W := mkw 0x3805960b3001ad02 0x01c02cb059800d68 0xf80fff8fe007ff1c 0x77c07ffc7f003ff8

def z743 : W := mkw 0xdf6ee000fbb6c008 0x8efb770007ddb600 0xbfffe001ffffe01f 0xe5ffff000fffff00

def z744 : W := mkw 0x3805968b44013d02 0x01c02cb45a2009e8 0xf80fff8fe007ff1c 0x77c07ffc7f003ff8

def z745 : W := mkw 0x200020824c053d02 0x01000104126029e8 0x200000001c071f0a 0x5100000000e038f8

def z746 : W := mkw 0x5f7ec134b1a0c000 0x8afbf609a58d0600 0xdfffe3ffe1c0e014 0xa6ffff1fff0e0700

def z747 : W := mkw 0x22d029e27d6dbfc3 0x1116814f13eb6dfe 0x27f000703fffffef 0xf93f800381ffffff

def z748 : W := mkw 0x9d2ee0003a96c000 0x04e9770001d4b600 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z749 : W := mkw 0x5fffdf7d8000a102 0x7afffefbec000508 0xdfffffffc000e010 0x26fffffffe000700

def z750 : W := mkw 0x3805b6093804a502 0x01c02db049c02528 0xf80fff8ffc07e71e 0x77c07ffc7fe03f38

def z751 : W := mkw 0x4010013480000000 0x02008009a4000000 0xc808e3ffc0000010 0x0640471ffe000000

def z752 : W := mkw 0xfa74f3a0fd3c9449 0x9fd3a79d07e9e4a2 0x0870e381dc380012 0x0043871c0ee1c000

def z753 : W := mkw 0x45ab4c5e82c36ba4 0x222d5a62f4161b5d 0xf78ffc7fe3c7fffd 0xffbc7fe3ff1e3fff

def z754 : W := mkw 0x01830c4a02c36ba4 0x200c186250161b5d 0xf7871c7023c7ffed 0xffbc38e3811e3fff

def z755 : W := mkw 0x5fffdf7db0008000 0x7afffefbed800400 0xdfffffffe000e014 0x26ffffffff000700

def z756 : W := mkw 0xa76b568b47b37d02 0x8d3b5ab45a3d9be8 0x47f01f8fc3f81f11 0x923f80fc7e1fc0f8

def z757 : W := mkw 0x800020827f3f1868 0x0400010413f9f8c3 0x200000003fff18ef 0xc900000001fff8c7

def z758 : W := mkw 0x9ae5ec5e3975aba4 0xacd72f62f1cbad5d 0x4870fc7e1c381fe2 0x1a4387e3f0e1c0ff

def z759 : W := mkw 0x3ad49be1356816c1 0x11d6a4df09ab40b6 0xfff0fff1fff81fff 0x9fff87ff8fffc0ff

def z760 : W := mkw 0x1d2fd60900000000 0x08e97eb048000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z761 : W := mkw 0x876a60003bb6c000 0x8c3b530001ddb600 0xb7ff00003fffe00f 0xe5bff80001ffff00

def z762 : W := mkw 0x050a000002824000 0x0028500000141200 0xbfff00003fffe00f 0xe5fff80001ffff00

def z763 : W := mkw 0xc7fa497483fa42ed 0x363fd24ba41fd217 0x07f0007003f800e1 0x883f8003801fc007

def z764 : W := mkw 0xfc3dd73db21aa56a 0x07e1eeb9ed90d52b 0x14771c702238e7e5 0x38a3b8e38111c73f

def z765 : W := mkw 0x9a4020827f3f1868 0x04d2010413f9f8c3 0xbff000003fff18ef 0xcdff800001fff8c7

def z766 : W := mkw 0x3804b2827c059c00 0x01c0259413e02ce0 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z767 : W := mkw 0x44b95f7d80000000 0x7225cafbec000000 0x4008ffffc0000010 0x020047fffe000000

def z768 : W := mkw 0xfa74f3a1fd3c944a 0x8fd3a79d0fe9e4a2 0x0870e381dc380012 0x0043871c0ee1c000

def z769 : W := mkw 0x5805961d80000000 0x62c02cb0ec000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z770 : W := mkw 0xa00020824e5f1ee9 0x050001041272f8f7 0x200000001e3f1feb 0x5900000000f1f8ff

def z771 : W := mkw 0x45ba497482c242a4 0x222dd24ba4161215 0x07f0007003c000e1 0x883f8003801e0007

def z772 : W := mkw 0x5fffdf7d82c26384 0x7afffefbec16131c 0xffffffffe3c7e71d 0xf7ffffffff1e3f38

def z773 : W := mkw 0x3ac59e4931600681 0x11d62cf2498b0034 0xdb8fff8fe1c00714 0x96dc7ffc7f0e0038

def z774 : W := mkw 0x1805b60b4805a902 0x00c02db05a402d48 0xf80fff8fe007ff1c 0x77c07ffc7f003ff8

def z775 : W := mkw 0x1a45960900000000 0x58d22cb048000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z776 : W := mkw 0xdc3dd73d821a0068 0x06e1eeb9ec10d003 0xdc7fffffc23800f1 0x0ee3fffffe11c007

def z777 : W := mkw 0x9f6ee0003bb6c000 0x8cfb770001ddb600 0x37f700003fffe00f 0xe1bfb80001ffff00

def z778 : W := mkw 0xb805b68b7d35bd02 0x85c02db45be9ade8 0xf80fff8ffc3fff1e 0x77c07ffc7fe1fff8

def z779 : W := mkw 0x1805a48a7c05b900 0x00c02d2453e02dc8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z780 : W := mkw 0xdf6ee014bbb6c000 0x8efb7700a5ddb600 0xbfffe00fffffe01f 0xe5ffff007fffff00

def z781 : W := mkw 0x200020827d25bd02 0x0100010413e92de8 0x200000003fffff0f 0xf100000001fffff8

def z782 : W := mkw 0x5ef95f7d80000000 0x72f7cafbec000000 0xdff8ffffc0000010 0x06ffc7fffe000000

def z783 : W := mkw 0x7fffdf7db1200401 0x7bfffefbed890020 0xdfffffffc0000010 0x06fffffffe000000

def z784 : W := mkw 0x4438413482020000 0x0221c209a4101000 0xec78e3ffc2070019 0x4763c71ffe103800

def z785 : W := mkw 0x9b46a0003bb6c000 0x8cda350001ddb600 0xbff700003fffe00f 0xe5ffb80001ffff00

def z786 : W := mkw 0xa5befbe00eded6c1 0x9d2df7df0076f6b6 0x400ffff00007ffe0 0x7a007fff80003fff

def z787 : W := mkw 0x840820824e1f1868 0x042041041270f8c3 0xa40800001e3f18eb 0x4d20400000f1f8c7

def z788 : W := mkw 0x5bf7df7d80000000 0x7adfbefbec000000 0x5bf7ffffc0000010 0x02dfbffffe000000

def z789 : W := mkw 0xc1b36de8ccdc73cc 0x260d9b6f4666e39e 0x1bf7ff81fdf8e716 0xb0dfbffc0fefc738

def z790 : W := mkw 0xc0913f7dbbb6c000 0xf60489fbedddb600 0x60001fffffffe01f 0xe30000ffffffff00

def z791 : W := mkw 0x7fffdf7db0c0e786 0x7bfffefbed86073c 0xdfffffffe1c0e714 0xb6ffffffff0e0738

def z792 : W := mkw 0x3a45b68b7d25bd03 0x11d22db45be92de8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z793 : W := mkw 0x7fffdf7db0000400 0x7bfffefbed800020 0xdfffffffe0000714 0x16ffffffff000038

def z794 : W := mkw 0x200020827c0dbd6a 0x0100010413e06deb 0x200000003c07ffee 0x7900000001e03fff

def z795 : W := mkw 0x9f6ee0143bb6c000 0x8cfb7700a1ddb600 0xffffe07e3fffe00f 0xe7ffff03f1ffff00

def z796 : W := mkw 0x22d009e0356816c1 0x1116804f01ab40b6 0xf7f01c703ff81fef 0x9fbf80e381ffc0ff

def z797 : W := mkw 0x5fffcd7c80000000 0x2afffe6be4000000 0xdfffffffc0000010 0x06fffffffe000000

def z798 : W := mkw 0x5a75d72980000000 0x5ad3aeb94c000000 0x087fe38fc0000010 0x0043ff1c7e000000

def z799 : W := mkw 0x9f6ee0003bb6c000 0x8cfb770001ddb600 0xffffe38fffffe01f 0xe7ffff1c7fffff00

def z800 : W := mkw 0x5fffdf7db1200000 0x7afffefbed890000 0xdfffffffe1c00014 0x86ffffffff0e0000

def z801 : W := mkw 0x808028c24e5f1ae8 0x040401461272f8d7 0xf7801c703fff1fef 0xdfbc00e381fff8ff

def z802 : W := mkw 0x85ab4c5e02d36ba4 0xac2d5a62f0169b5d 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z803 : W := mkw 0x5fffdf7d82c242a4 0x7afffefbec161215 0xffffffffe3c01ffd 0x9fffffffff1e00ff

def z804 : W := mkw 0xa00020827edfffee 0x0500010413f6ffff 0x200000003fffffef 0xf900000001ffffff

def z805 : W := mkw 0x058b0c5e02c36ba4 0x202c5862f0161b5d 0xffff1c7e3fffffef 0xfffff8e3f1ffffff

def z806 : W := mkw 0x5fffdf7db0000000 0x7afffefbed800000 0xfffffffffc00001e 0x07ffffffffe00000

def z807 : W := mkw 0x3805b68b7c05bd02 0x01c02db45be02de8 0x480fff8fdc07ff12 0x72407ffc7ee03ff8

def z808 : W := mkw 0x800020824e9f5868 0x040001041274fac3 0x200000003ffff8ef 0xe900000001ffffc7

def z809 : W := mkw 0x200020827c059c02 0x0100010413e02ce0 0x200000001c07180a 0x4100000000e038c0

def z810 : W := mkw 0x200020824c05bd02 0x0100010412602de8 0x000000000007ff00 0x7000000000003ff8

def z811 : W := mkw 0x058a085602c34aa0 0x002c5042b0161a55 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z812 : W := mkw 0x2005b68b4c05bd02 0x01002db45a602de8 0xf00fff8fe007ff1c 0x77807ffc7f003ff8

def z813 : W := mkw 0x1d0f960900000000 0x00e87cb048000000 0xdf8fff8fc0000010 0x06fc7ffc7e000000

def z814 : W := mkw 0x5fffdf7db1600280 0x7afffefbed8b0014 0xfffffffffff81fff 0x9fffffffffffc0ff

def z815 : W := mkw 0x000020824ec77ba4 0x0000010412763bdd 0x200000003fc7ffef 0xf900000001fe3fff

def z816 : W := mkw 0x5fffdf7d80402384 0x7afffefbec02011c 0xdfffffffc0000710 0x16fffffffe000038

def z817 : W := mkw 0xa00020824e1f3d6a 0x050001041270f9eb 0x200000001e3f1feb 0x5900000000f1f8ff

def z818 : W := mkw 0x5ffedb7580000000 0x7afff6dbac000000 0xcff8e3ffc0000010 0x067fc71ffe000000

def z819 : W := mkw 0x1804920100000000 0x00c0249008000000 0xc808e38fc0000010 0x0640471c7e000000

def z820 : W := mkw 0xa00020827e97fd02 0x8500010413f4bfe8 0x200000003c07ff0e 0x7100000001e03ff8

def z821 : W := mkw 0x5c3cc13480000000 0x02e1e609a4000000 0xdc7fe3ffc0000010 0x06e3ff1ffe000000

def z822 : W := mkw 0x5f7fd73d80000000 0x7afbfeb9ec000000 0xd87fff8fc0000010 0x06c3fffc7e000000

def z823 : W := mkw 0x200020827c45bf82 0x0100010413e22dfc 0x200000003fc7ffef 0xf900000001fe3fff

def z824 : W := mkw 0x5fffdf7db3a24000 0x7afffefbed9d1200 0xffffffffffffe01f 0xe7ffffffffffff00

def z825 : W := mkw 0x453a413480000000 0x6a29d209a4000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z826 : W := mkw 0x3ad01be0356816c1 0x11d680df01ab40b6 0xfff8fffffff81fff 0x9fffc7ffffffc0ff

def z827 : W := mkw 0xdfffdf7db3b2c000 0xfefffefbed9d9600 0xdfffffffe3f8e015 0xa6ffffffff1fc700

def z828 : W := mkw 0x9b46a0827fbfd868 0x8cda350413fdfec3 0x338700003ffff8ef 0xe99c380001ffffc7

def z829 : W := mkw 0x45bfcd7d80000000 0x6a2dfe6bec000000 0xdfffffffc0000010 0x06fffffffe000000

def z830 : W := mkw 0x058b0c5e00412b80 0x202c5862f002095c 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z831 : W := mkw 0xc43861b6ce1fb96a 0x0621c30db670fdcb 0xec78e3ffde3ff8fb 0x6f63c71ffef1ffc7

def z832 : W := mkw 0x58959f7d80000000 0x72c4acfbec000000 0x4800ffffc0000010 0x024007fffe000000

def z833 : W := mkw 0xc43861b6ce1f1868 0x0621c30db670f8c3 0x4878e3ffdc3f18f2 0x4a43c71ffee1f8c7

def z834 : W := mkw 0x0001040a00012900 0x0000082050000948 0xf80fff8fe007ff1c 0x77c07ffc7f003ff8

def z835 : W := mkw 0x7fffdf7db1e06785 0x7bfffefbed8f033c 0xdfffffffe1c0e714 0xb6ffffffff0e0738

def z836 : W := mkw 0x3805960900002502 0x01c02cb048000128 0xd80fff8fc0000710 0x16c07ffc7e000038

def z837 : W := mkw 0x3a45b68b7d25bd02 0x89d22db45be92de8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z838 : W := mkw 0x5efddf7d80000000 0x12f7eefbec000000 0xdfffffffc0000010 0x06fffffffe000000

def z839 : W := mkw 0x800020827fb7d800 0x8400010413fdbec0 0x200000003ffff80f 0xe100000001ffffc0

def z840 : W := mkw 0x852fe41f4a97e926 0xac297f20fa54bf49 0x000fe00fc007e010 0x60007f007e003f00

def z841 : W := mkw 0xc03061a2cc1d1848 0x0601830d1660e8c2 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z842 : W := mkw 0x2001248a7c05bd02 0x0100092453e02de8 0x30071c003c07ff0e 0x718038e001e03ff8

def z843 : W := mkw 0x01830c5e00c16ba4 0x200c1862f0060b5d 0xf38f1c7e21c7ffec 0xff9c78e3f10e3fff

def z844 : W := mkw 0x5e78533480000000 0x12f3c299a4000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z845 : W := mkw 0x21832cca7cc5ff86 0x210c196653e62ffc 0x33871c003dc7ff0e 0xf19c38e001ee3ff8

def z846 : W := mkw 0x3ad49be0356896c1 0x11d6a4df01ab44b6 0xfff71ff03ff8ffef 0xbfffb8ff81ffc7ff

def z847 : W := mkw 0x5efddf7d80000000 0x7af7eefbec000000 0xcc78ffffc0000010 0x0663c7fffe000000

def z848 : W := mkw 0x3805b6893c049400 0x01c02db449e024a0 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z849 : W := mkw 0x5a75d73d80000000 0x7ad3aeb9ec000000 0x0870e38fc0000010 0x0043871c7e000000

def z850 : W := mkw 0xc03061a2ce1f1868 0x0601830d1670f8c3 0x207000001e3f18eb 0x4903800000f1f8c7

def z851 : W := mkw 0x4030413480000000 0x02018209a4000000 0x4870e3ffc0000010 0x0243871ffe000000

def z852 : W := mkw 0x18859e5d00000000 0x20c42cf2e8000000 0xd80fffffc0000010 0x06c07ffffe000000

def z853 : W := mkw 0x800020824c1d1868 0x040001041260e8c3 0x000000001c3818e2 0x0800000000e1c0c7

def z854 : W := mkw 0x1805960900002100 0x00c02cb048000108 0xd80fff8fe000e714 0x36c07ffc7f000738

def z855 : W := mkw 0x7a74f3a1fd2c9443 0x5bd3a79d0fe964a2 0x0870e381dc380012 0x0043871c0ee1c000

def z856 : W := mkw 0x47fb5f7d80000000 0x7a3fdafbec000000 0xcff8ffffc0000010 0x067fc7fffe000000

def z857 : W := mkw 0x5e784134b1200000 0x02f3c209a5890000 0xfff8e3fffff8001f 0x87ffc71fffffc000

def z858 : W := mkw 0x4439453c80000000 0x0221ca29e4000000 0xdc7fffffc0000010 0x06e3fffffe000000

def z859 : W := mkw 0x19879e4900c06384 0x20cc3cf24806031c 0xdb8fff8fe1c0e714 0xb6dc7ffc7f0e0738

def z860 : W := mkw 0x20911fea04493fc1 0x110488ff502249fe 0x40001ffe00001fe0 0x1a0000fff00000ff

def z861 : W := mkw 0x1fdf9f7d00000000 0x30fefcfbe8000000 0xdfffffffc0000010 0x06fffffffe000000

def z862 : W := mkw 0x452fc41d80000000 0x6a297e20ec000000 0xc80fe38fc0000010 0x06407f1c7e000000

def z863 : W := mkw 0x3a45b68b7d25bd02 0x01d22db45be92de8 0xfb8fff8ffdc7ff1e 0xf7dc7ffc7fee3ff8

def z864 : W := mkw 0xa00020827e1f9c6a 0x0500010413f0fce3 0x200000001e3f18eb 0x4900000000f1f8c7

def z865 : W := mkw 0x60911fffc4493fc3 0x730488fffe2249fe 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z866 : W := mkw 0xfa74f3a1bd3c9441 0xdfd3a79d0de9e4a2 0x0870e381dc380012 0x0043871c0ee1c000

def z867 : W := mkw 0xc43861b48e1e1040 0x0621c30da470f082 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z868 : W := mkw 0x5fffdf7d82824024 0x7afffefbec141201 0xdfffffffc0000010 0x06fffffffe000000

def z869 : W := mkw 0x7ad01be0f56816c9 0x13d680df07ab40b6 0xfff01ff1fff81fff 0x9fff80ff8fffc0ff

def z870 : W := mkw 0x3ad01be0356816c1 0x11d680df01ab40b6 0x37f01c703ff81fef 0x99bf80e381ffc0ff

def z871 : W := mkw 0xc03061b6cc1d1868 0x0601830db660e8c3 0xe878e3ffdc3f18fa 0x4f43c71ffee1f8c7

def z872 : W := mkw 0x9f6ee0003bb6c000 0x8cfb770001ddb600 0x1bffe0003dffe006 0xe0dfff0001efff00

def z873 : W := mkw 0x1ad01b6031600280 0x10d680db018b0014 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z874 : W := mkw 0x3ad59f693160a783 0x11d6acfb498b053c 0xdfffffffe1c0e714 0xb6ffffffff0e0738

def z875 : W := mkw 0x5fffdf7db1200000 0x7afffefbed890000 0xdfffffffdc380012 0x06fffffffee1c000

def z876 : W := mkw 0x9e6ce0003b368000 0x04f3670001d9b400 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z877 : W := mkw 0x200020827e87fd02 0x0100010413f43fe8 0x200000003fc7ff0f 0xf100000001fe3ff8

def z878 : W := mkw 0x876ee0003bb6c000 0x8c3b770001ddb600 0x27ffe0003fffe00f 0xe13fff0001ffff00

def z879 : W := mkw 0x1d8f9e5d02c242a4 0x20ec7cf2e8161215 0xdf8fffffc3c000f1 0x8efc7ffffe1e0007

def z880 : W := mkw 0x200020827c05bd02 0x0100010413e02de8 0xb00f00003c07ff0e 0x7580780001e03ff8

def z881 : W := mkw 0xa00020827d35bd02 0x8500010413e9ade8 0x200000003c3fff0e 0x7100000001e1fff8

def z882 : W := mkw 0x842860824e1f1868 0x042143041270f8c3 0x247000001e3f18eb 0x4923800000f1f8c7

def z883 : W := mkw 0xbac03ac27f7f1ee9 0x15d601d613fbf8f7 0x33801c003fff1fef 0xd99c00e001fff8ff

def z884 : W := mkw 0x18859e4900000000 0x70c42cf248000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z885 : W := mkw 0x3bc79e4931e0e783 0x99de3cf2498f073c 0x13871c0021c0e704 0xb09c38e0010e0738

def z886 : W := mkw 0xe43861b6ce1f3d6a 0x0721c30db670f9eb 0xec78e3ffde3f1ffb 0x5f63c71ffef1f8ff

def z887 : W := mkw 0x3bc79e4931e0c681 0xf9de3cf2498f0634 0x13871c0021c0e704 0xb09c38e0010e0738

def z888 : W := mkw 0xc53a61b6ce9f5868 0x0629d30db674fac3 0xeff8e3ffdfff18fb 0xcf7fc71ffefff8c7

def z889 : W := mkw 0x801021a24e1f1868 0x0400810d1270f8c3 0x247000701e3f18eb 0x4923800380f1f8c7

def z890 : W := mkw 0xc52fe41eca97e92c 0xae297f20f654bf49 0x000fe00fc007e010 0x60007f007e003f00

def z891 : W := mkw 0xdef85b74837a02e9 0x16f7c2dba41bd017 0xdff8ffffc3f800f1 0x8effc7fffe1fc007

def z892 : W := mkw 0x453ec13480000000 0x0a29f609a4000000 0xcc7fe3ffc0000010 0x0663ff1ffe000000

def z893 : W := mkw 0x20901be0044816c1 0x110480df002240b6 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z894 : W := mkw 0x1804800000000000 0x00c0240000000000 0xd80fe38fc0000010 0x06c07f1c7e000000

def z895 : W := mkw 0x7fffdf7db1600681 0x7bfffefbed8b0034 0xfffffffffff8071f 0x97ffffffffffc038

def z896 : W := mkw 0x3ad49be1356816c1 0x59d6a4df09ab40b6 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z897 : W := mkw 0x3805960930008402 0x01c02cb049800420 0xd80fff8fc0000010 0x06c07ffc7e000000

def z898 : W := mkw 0x3a5013a035281440 0x01d2809d01a940a2 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z899 : W := mkw 0xdfffdf7d83fa42c1 0xfefffefbec1fd216 0xdfffffffc3f800f1 0x8efffffffe1fc007

def z900 : W := mkw 0x7fffdf7db1600681 0x7bfffefbed8b0034 0xffffffffe3c01ffd 0x9fffffffff1e00ff

def z901 : W := mkw 0x9f6ee0000a964000 0x0cfb77000054b200 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z902 : W := mkw 0x40911f7d80000000 0x720488fbec000000 0xc808ffffc0000010 0x064047fffe000000

def z903 : W := mkw 0x3ad49be1356896c3 0x11d6a4df09ab44b6 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z904 : W := mkw 0x3ac5becb7d6dbfc3 0x11d62df65beb6dfe 0x33871c003fffffef 0xf99c38e001ffffff

def z905 : W := mkw 0xa76a60827fb7fd02 0x8d3b530413fdbfe8 0x27f000003fffff0f 0xf13f800001fffff8

def z906 : W := mkw 0x852a60003bb6c000 0x8429530001ddb600 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z907 : W := mkw 0xa00020827fffdee9 0x8500010413fffef7 0x200000003fffffef 0xf900000001ffffff

def z908 : W := mkw 0x5f7fd72980000000 0x5afbfeb94c000000 0xdfffff8fc0000010 0x06fffffc7e000000

def z909 : W := mkw 0xa00020827fff7fed 0x0500010413fffbff 0x200000003fffffef 0xf900000001ffffff

def z910 : W := mkw 0x81832cca4edf7bec 0x240c19665276fbdf 0x33871c003fffffef 0xf99c38e001ffffff

def z911 : W := mkw 0x058a085402c242a4 0x202c5042a0161215 0xf78f1c7023c7ffed 0xffbc78e3811e3fff

def z912 : W := mkw 0x9f6ef2013bb6c000 0x8cfb779009ddb600 0xbfffe381ffffe01f 0xe5ffff1c0fffff00

def z913 : W := mkw 0x7fffdf7db16806c1 0x7bfffefbed8b4036 0xdfffffffe3f807f5 0x9effffffff1fc03f

def z914 : W := mkw 0x7ef85b74b1600681 0x13f7c2dba58b0034 0xdff8ffffe1c00714 0x96ffc7ffff0e0038

def z915 : W := mkw 0x18859e4900400280 0x00c42cf248020014 0xff8fffffe3c01ffd 0x9ffc7fffff1e00ff

def z916 : W := mkw 0xfa74f3a1fd3c944b 0x17d3a79d0fe9e4a2 0x0870e381dc380012 0x0043871c0ee1c000

def z917 : W := mkw 0x5e7cd33580000000 0x5af3e699ac000000 0x0878e38fc0000010 0x0043c71c7e000000

def z918 : W := mkw 0x47fa497483ea42e5 0x7a3fd24ba41f5217 0x07f0007003f800e1 0x883f8003801fc007

def z919 : W := mkw 0x5dafde5d80000000 0x6aed7ef2ec000000 0xdf8fffffc0000010 0x06fc7ffffe000000

def z920 : W := mkw 0x0408001400000000 0x00204000a0000000 0xcc08e3ffc0000010 0x0660471ffe000000

def z921 : W := mkw 0xc43841b4861a1068 0x0621c20da430d083 0xec78e3ffde3818fb 0x0f63c71ffef1c0c7

def z922 : W := mkw 0x44b85b7480000000 0x1225c2dba4000000 0xcc78ffffc0000010 0x0663c7fffe000000

def z923 : W := mkw 0xe6f869f6ff7f1ee9 0x1737c34fb7fbf8f7 0x27f000703fff1fef 0xd93f800381fff8ff

def z924 : W := mkw 0x5fffdf7db16802c1 0x7afffefbed8b4016 0xfffffffffff800ff 0x8fffffffffffc007

def z925 : W := mkw 0x258a28d67ec7ffa6 0x212c5146b3f63ffd 0x278000703fc7ffef 0xf93c000381fe3fff

def z926 : W := mkw 0x453a413480000000 0x0229d209a4000000 0xdfffe3ffc0000010 0x06ffff1ffe000000

def z927 : W := mkw 0x001001a004081040 0x0000800d00204082 0xec78e3ffde3818fb 0x0f63c71ffef1c0c7

def z928 : W := mkw 0x5f7fd73d80000000 0x0afbfeb9ec000000 0xdfffffffc0000010 0x06fffffffe000000

def z929 : W := mkw 0x1d0f960902824000 0x00e87cb048141200 0xff8fff8fe3c7e01d 0xe7fc7ffc7f1e3f00

def z930 : W := mkw 0x5ffb5f7c80000000 0x32ffdafbe4000000 0xdfffffffc0000010 0x06fffffffe000000

def z931 : W := mkw 0x800020824e1f3968 0x040001041270f9cb 0x200000003e3fffef 0x7900000001f1ffff

def z932 : W := mkw 0x1d0f961d00000000 0x20e87cb0e8000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z933 : W := mkw 0x7fffdf7db1e0c681 0xfbfffefbed8f0634 0xdfffffffe1c0e714 0xb6ffffffff0e0738

def z934 : W := mkw 0x2001368b7c05bd02 0x010009b45be02de8 0x20001c003c07ff0e 0x710000e001e03ff8

def z935 : W := mkw 0x04890c5e02432ba0 0x00244862f012195d 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z936 : W := mkw 0x1ad00960316802c1 0x10d6804b018b4016 0xfff01c703ff81fef 0x9fff80e381ffc0ff

def z937 : W := mkw 0x5f7fd73d80000000 0x7afbfeb9ec000000 0xcc7fe3ffc0000010 0x0663ff1ffe000000

def z938 : W := mkw 0x4439453d80000000 0x6221ca29ec000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z939 : W := mkw 0x3ac01ac035601680 0x01d600d601ab00b4 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z940 : W := mkw 0x3bc79e4931e06785 0x79de3cf2498f033c 0x13871c0021c0e704 0xb09c38e0010e0738

def z941 : W := mkw 0x050b041e02836920 0x00285820f0141b49 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z942 : W := mkw 0xdfffdf7db3b24000 0xfefffefbed9d9200 0xfffffffffff8001f 0x87ffffffffffc000

def z943 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0xffffffffe3c0001d 0x87ffffffff1e0000

def z944 : W := mkw 0x800020824e5f3bec 0x040001041272f9df 0x200000001e3f1feb 0x5900000000f1f8ff

def z945 : W := mkw 0xc52fe41fca97e92a 0x8e297f20fe54bf49 0x000fe00fc007e010 0x60007f007e003f00

def z946 : W := mkw 0xa00020827fbffd6a 0x8500010413fdffeb 0x200000003fffffef 0xf900000001ffffff

def z947 : W := mkw 0x3805b68b7c05bd02 0x01c02db45be02de8 0x180fff8ffc07e716 0x70c07ffc7fe03f38

def z948 : W := mkw 0x45bfdf7d80000000 0x7a2dfefbec000000 0xd78fffffc0000010 0x06bc7ffffe000000

def z949 : W := mkw 0x1805960900000000 0x00c02cb048000000 0x4800ff8fc0000010 0x024007fc7e000000

def z950 : W := mkw 0x5c38533480000000 0x02e1c299a4000000 0xdc78ffffc0000010 0x06e3c7fffe000000

def z951 : W := mkw 0x058b0c5e02c36ba4 0x202c5862f0161b5d 0x37871c7023c7ffed 0xf9bc38e3811e3fff

def z952 : W := mkw 0x3a4020827d25bd02 0x01d2010413e92de8 0xbff000003fffff0f 0xf5ff800001fffff8

def z953 : W := mkw 0x7fffdf7d80002502 0x7bfffefbec000128 0xdfffffffc0000710 0x16fffffffe000038

def z954 : W := mkw 0xdfffdf7d83ba4068 0xfefffefbec1dd203 0xdfffffffc3f800f1 0x8efffffffe1fc007

def z955 : W := mkw 0x3801368a7c053d00 0x01c009b453e029e8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z956 : W := mkw 0x9f6a60003bb64000 0x04fb530001ddb200 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z957 : W := mkw 0x200020827d2dbd43 0x0100010413e96dea 0x200000003c3fff0e 0x7100000001e1fff8

def z958 : W := mkw 0x000020824c0d1840 0x00000104126068c2 0x200000001e3f18eb 0x4900000000f1f8c7

def z959 : W := mkw 0x4678413480000000 0x5a33c209a4000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z960 : W := mkw 0xdfffdf7d83b24000 0xfefffefbec1d9200 0xffffffffe3ffe01d 0xe7ffffffff1fff00

def z961 : W := mkw 0x1805960900000000 0x00c02cb048000000 0x080fe38fc0000010 0x00407f1c7e000000

def z962 : W := mkw 0x5cbddf7d80000000 0x72e5eefbec000000 0xdc7fffffc0000010 0x06e3fffffe000000

def z963 : W := mkw 0x5fffdf7d80806104 0x7afffefbec040308 0xdfffffffc000e010 0x26fffffffe000700

def z964 : W := mkw 0x5815972980000000 0x52c0acb94c000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z965 : W := mkw 0x1a65d60900000000 0x08d32eb048000000 0xd87fff8fc0000010 0x06c3fffc7e000000

def z966 : W := mkw 0x45bb5f7d80000000 0x722ddafbec000000 0xdfffffffc0000010 0x06fffffffe000000

def z967 : W := mkw 0xa00020827f3f1c69 0x0500010413f9f8e3 0x200000001e3f18eb 0x4900000000f1f8c7

def z968 : W := mkw 0xc43861b6cc1d1868 0x0621c30db660e8c3 0xcc78e3ffdc3818f2 0x0e63c71ffee1c0c7

def z969 : W := mkw 0x0001040800000000 0x0000082040000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z970 : W := mkw 0x85ab4c5e02d36ba4 0x242d5a62f0169b5d 0xf7ff1c7e23ffffed 0xffbff8e3f11fffff

def z971 : W := mkw 0x058b0c5c00000000 0x202c5862e0000000 0xdf8fffffc0000010 0x06fc7ffffe000000

def z972 : W := mkw 0x200020827d6d1ec1 0x0100010413eb68f6 0x200000003fff1fef 0xd900000001fff8ff

def z973 : W := mkw 0x45ba497480000000 0x222dd24ba4000000 0xcff8e3ffc0000010 0x067fc71ffe000000

def z974 : W := mkw 0x5fffdf7d80002100 0x7afffefbec000108 0xdfffffffe000e714 0x36ffffffff000738

def z975 : W := mkw 0xdfffdf7d80180048 0x7efffefbec00c002 0xdfffffffc0380010 0x06fffffffe01c000

def z976 : W := mkw 0x5c2dd61d80000000 0x02e16eb0ec000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z977 : W := mkw 0x842860964e171820 0x04214304b270b8c1 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z978 : W := mkw 0x858a28d64edf5aec 0x242c5146b276fad7 0x278000701fff18eb 0xc93c000380fff8c7

def z979 : W := mkw 0x1a45960931200000 0x00d22cb049890000 0xffffff8ffff8001f 0x87fffffc7fffc000

def z980 : W := mkw 0xc77a413483b24000 0x8e3bd209a41d9200 0xcff8e3ffc3f80011 0x867fc71ffe1fc000

def z981 : W := mkw 0x18959f6900000000 0x10c4acfb48000000 0xd80fffffc0000010 0x06c07ffffe000000

def z982 : W := mkw 0x5fffdf7db3a2c000 0xfafffefbed9d1600 0xffffffffe3c7e01d 0xe7ffffffff1e3f00

def z983 : W := mkw 0xa00020827e1f1c68 0x0500010413f0f8e3 0x200000003e3f1fef 0x5900000001f1f8ff

def z984 : W := mkw 0x876ee0000bb6c000 0x8c3b7700005db600 0xafffe0001fffe00b 0xe57fff0000ffff00

def z985 : W := mkw 0x0428400000000000 0x0021420000000000 0xcc78e38fc0000010 0x0663c71c7e000000

def z986 : W := mkw 0x1815972900000000 0x00c0acb948000000 0xdc7fffffc0000010 0x06e3fffffe000000

def z987 : W := mkw 0x5815973d80000000 0x02c0acb9ec000000 0xd80fffffc0000010 0x06c07ffffe000000

def z988 : W := mkw 0x5fffdf7d83ea42e5 0x7afffefbec1f5217 0xdfffffffc3f800f1 0x8efffffffe1fc007

def z989 : W := mkw 0x5af5df7d80000000 0x7ad7aefbec000000 0xdff0ffffc0000010 0x06ff87fffe000000

def z990 : W := mkw 0xc52fe41f8a97e924 0xee297f20fc54bf49 0x000fe00fc007e010 0x60007f007e003f00

def z991 : W := mkw 0x200020827e87fd26 0x0100010413f43fe9 0x200000003c07ff0e 0x7100000001e03ff8

def z992 : W := mkw 0x800020827f3f9868 0x8400010413f9fcc3 0x200000001e3f18eb 0x4900000000f1f8c7

def z993 : W := mkw 0xc53a61b6ce9f5868 0x8e29d30db674fac3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z994 : W := mkw 0xc7fa69f6ce1f1868 0x7e3fd34fb670f8c3 0x27f000701e3f18eb 0x493f800380f1f8c7

def z995 : W := mkw 0x058b0c5e02c36ba4 0x202c5862f0161b5d 0x538f1c7e21c7ffe4 0xfa9c78e3f10e3fff

def z996 : W := mkw 0x3805b68b7c0dbd42 0x01c02db45be06dea 0xf80fff8ffe3fffff 0x7fc07ffc7ff1ffff

def z997 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0xffffffffe007e01c 0x67ffffffff003f00

def z998 : W := mkw 0x840820964e1f1868 0x04204104b270f8c3 0x240000701e3f18eb 0x4920000380f1f8c7

def z999 : W := mkw 0xa00020827f7fbfeb 0x0500010413fbfdff 0x200000003fffffef 0xf900000001ffffff

def z1000 : W := mkw 0x5fffdf7d80080068 0x7afffefbec004003 0xdfffffffc00000f0 0x0efffffffe000007

def z1001 : W := mkw 0x44b94d7c80000000 0x2225ca6be4000000 0xcc78ffffc0000010 0x0663c7fffe000000

def z1002 : W := mkw 0x443dc53d80000000 0x0221ee29ec000000 0xcc7fe3ffc0000010 0x0663ff1ffe000000

def z1003 : W := mkw 0x1ad59f69016802c1 0x10d6acfb480b4016 0xdfffffffc3f800f1 0x8efffffffe1fc007

def z1004 : W := mkw 0x82d029e24f7f1ae9 0x1416814f127bf8d7 0x27f000701fff18eb 0xc93f800380fff8c7

def z1005 : W := mkw 0xa00020827e17bd02 0x0500010413f0bde8 0x200000003e3fff0f 0x7100000001f1fff8

def z1006 : W := mkw 0x800020824c1d1848 0x040001041260e8c2 0x200000001c3f180a 0x4100000000e1f8c0

def z1007 : W := mkw 0x1ad01be0044812c0 0x10d680df00224096 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z1008 : W := mkw 0x1ad01b6000000000 0x10d680db00000000 0xdff8ffffc0000010 0x06ffc7fffe000000

def z1009 : W := mkw 0x800020824e1f1868 0x040001041270f8c3 0xac7000001e3f18eb 0x4d63800000f1f8c7

def z1010 : W := mkw 0xc43861b6ce1f1868 0x0621c30db670f8c3 0xfc7fe3fffe3ff8ff 0x6fe3ff1ffff1ffc7

def z1011 : W := mkw 0x000020824c053900 0x00000104126029c8 0x200000003c07ff0e 0x7100000001e03ff8

def z1012 : W := mkw 0x45bb4d7c80c06384 0x222dda6be406031c 0xdfffffffe1c0e714 0xb6ffffffff0e0738

def z1013 : W := mkw 0x01830c5e02c36ba4 0x200c1862f0161b5d 0x73871c7e23c7ffed 0xfb9c38e3f11e3fff

def z1014 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0x1bffff8fc0000010 0x00dffffc7e000000

def z1015 : W := mkw 0x1ac59e4900000000 0x10d62cf248000000 0xdb8fff8fc0000010 0x06dc7ffc7e000000

def z1016 : W := mkw 0x5fffdf7d81200000 0x7afffefbec090000 0xdfffffffc3f80011 0x86fffffffe1fc000

def z1017 : W := mkw 0x1805960930000000 0x00c02cb049800000 0xf80fff8ffc00001e 0x07c07ffc7fe00000

def z1018 : W := mkw 0xc01021b6ce1f1868 0x0600810db670f8c3 0x200000701e3f18eb 0x4900000380f1f8c7

def z1019 : W := mkw 0x876a60824fbf5868 0x8c3b5304127dfac3 0x27f000001fff18eb 0xc93f800000fff8c7

def z1020 : W := mkw 0xdf6ee014bbb6c028 0x8efb7700a5ddb601 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1021 : W := mkw 0x5af5df7d80000000 0x7ad7aefbec000000 0xd87fffffc0000010 0x06c3fffffe000000

def z1022 : W := mkw 0x9f6ee0143bb6c020 0x8cfb7700a1ddb601 0xbfffe0703fffe0ef 0xedffff0381ffff07

def z1023 : W := mkw 0x852ee0000a96c000 0x8c2977000054b600 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1024 : W := mkw 0x5fffdf7db1208000 0xfafffefbed890400 0xdfffffffc0000010 0x06fffffffe000000

def z1025 : W := mkw 0x5ffec97480000000 0x7afff64ba4000000 0xdfffe3ffc0000010 0x06ffff1ffe000000

def z1026 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0xffffffffc20018f9 0x0ffffffffe1000c7

def z1027 : W := mkw 0x9f4a20003bb6c000 0x84fa510001ddb600 0xbfff00003fffe00f 0xe5fff80001ffff00

def z1028 : W := mkw 0x5fffdf7d82c24280 0x7afffefbec161214 0xffffffffe3c7fffd 0xffffffffff1e3fff

def z1029 : W := mkw 0xc43861b6ce1f1868 0x0621c30db670f8c3 0x0c78e3ffde3f00f3 0x4863c71ffef1f807

def z1030 : W := mkw 0xb805b68b7c1dbd4a 0x05c02db45be0edea 0xf80fff8ffc3fff1e 0x77c07ffc7fe1fff8

def z1031 : W := mkw 0xc53a61b6ce1f1868 0x6e29d30db670f8c3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z1032 : W := mkw 0x45bfdf7d80000000 0x7a2dfefbec000000 0xcc7fffffc0000010 0x0663fffffe000000

def z1033 : W := mkw 0x401021b6cc0d1868 0x0200810db66068c3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z1034 : W := mkw 0x45ab4c5e82c36ba4 0x6a2d5a62f4161b5d 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z1035 : W := mkw 0x800020824e9fd868 0x840001041274fec3 0x200000001e3ff8eb 0x6900000000f1ffc7

def z1036 : W := mkw 0x800020827ffffbec 0x8400010413ffffdf 0x200000003fffffef 0xf900000001ffffff

def z1037 : W := mkw 0x5835d72980000000 0x02c1aeb94c000000 0xd87fff8fc0000010 0x06c3fffc7e000000

def z1038 : W := mkw 0xbf6ef2003bb6c400 0x8dfb779001ddb620 0xbffffc003fffe70f 0xf5ffffe001ffff38

def z1039 : W := mkw 0xc03061b6ce1f1868 0x0601830db670f8c3 0x6870e3ffde3f18fb 0x4b43871ffef1f8c7

def z1040 : W := mkw 0xc7fa497482da42ec 0x7e3fd24ba416d217 0x07f0007003f800e1 0x883f8003801fc007

def z1041 : W := mkw 0x7fffdf7db1a0e502 0xfbfffefbed8d0728 0xdfffffffe1c0e714 0xb6ffffffff0e0738

def z1042 : W := mkw 0x800020824e1f1868 0x040001041270f8c3 0x00000000000718e0 0x48000000000038c7

def z1043 : W := mkw 0xc52fe41fca97e92e 0x26297f20fe54bf49 0x000fe00fc007e010 0x60007f007e003f00

def z1044 : W := mkw 0x5fffdf7d80080040 0x7afffefbec004002 0xdfffffffc23800f1 0x0efffffffe11c007

def z1045 : W := mkw 0xdfffdf7d82120028 0x7efffefbec109001 0xdfffffffc0000010 0x06fffffffe000000

def z1046 : W := mkw 0x5fffdf7d80400280 0x7afffefbec020014 0xdfffffffc3c000f1 0x8efffffffe1e0007

def z1047 : W := mkw 0x801021a24e1f1868 0x0400810d1270f8c3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z1048 : W := mkw 0x47fb4d7c80000000 0x7a3fda6be4000000 0xdfffffffc0000010 0x06fffffffe000000

def z1049 : W := mkw 0x876a60000bb64000 0x8c3b5300005db200 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1050 : W := mkw 0x3ac59e4931600681 0x11d62cf2498b0034 0x13871c0021c00704 0x909c38e0010e0038

def z1051 : W := mkw 0x4438413480080068 0x0221c209a4004003 0xcc78e3ffc00000f0 0x0e63c71ffe000007

def z1052 : W := mkw 0x5d3fd73d80000000 0x6ae9feb9ec000000 0xdc7fffffc0000010 0x06e3fffffe000000

def z1053 : W := mkw 0x3804b2837c05bd02 0x01c025941be02de8 0x200000003c07ff0e 0x7100000001e03ff8

def z1054 : W := mkw 0x9f6ef2003bb6c000 0x8cfb779001ddb600 0xffffff803fffe00f 0xe7fffffc01ffff00

def z1055 : W := mkw 0x47ffdf7d80000000 0x7a3ffefbec000000 0x47ffffffc0000010 0x023ffffffe000000

def z1056 : W := mkw 0x443861b6cc0d1840 0x0221c30db66068c2 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z1057 : W := mkw 0xc5bb4d7c82da42ec 0x262dda6be416d217 0xdfffffffc3f800f1 0x8efffffffe1fc007

def z1058 : W := mkw 0x3a45b68b7c05bd02 0x59d22db45be02de8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z1059 : W := mkw 0x4438413480000000 0x0221c209a4000000 0x0878e38fc0000010 0x0043c71c7e000000

def z1060 : W := mkw 0x0001160900000000 0x000008b048000000 0xc808ff8fc0000010 0x064047fc7e000000

def z1061 : W := mkw 0xc438413482120000 0x0621c209a4109000 0xcc78e3ffc2380011 0x0663c71ffe11c000

def z1062 : W := mkw 0x800020824fbf5868 0x84000104127dfac3 0x200000001fff18eb 0xc900000000fff8c7

def z1063 : W := mkw 0x5fffdf7d8080c000 0xfafffefbec040600 0xdfffffffc000e010 0x26fffffffe000700

def z1064 : W := mkw 0x5fffdf7db1e0e384 0xfafffefbed8f071c 0xdfffffffe1c0e714 0xb6ffffffff0e0738

def z1065 : W := mkw 0x843861a24e1f1840 0x0421c30d1270f8c2 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z1066 : W := mkw 0x5fffdf7d80c06384 0x7afffefbec06031c 0xffffffffe3c0fffd 0xbfffffffff1e07ff

def z1067 : W := mkw 0x9f6ee0143bb6c024 0xacfb7700a1ddb601 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1068 : W := mkw 0xc53a61b6ce9f586c 0x2629d30db674fac3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z1069 : W := mkw 0x9f6ee0003bb6c000 0x8cfb770001ddb600 0xffffe0703ffff8ef 0xefffff0381ffffc7

def z1070 : W := mkw 0x3a45b68b7d25bd02 0x01d22db45be92de8 0xf87fff8ffc3fff1e 0x77c3fffc7fe1fff8

def z1071 : W := mkw 0x1bd79f6900000000 0x78debcfb48000000 0xdfffffffc0000010 0x06fffffffe000000

def z1072 : W := mkw 0x9f6fd60903b24000 0x8cfb7eb0481d9200 0xdfffff8fc3f80011 0x86fffffc7e1fc000

def z1073 : W := mkw 0x4438413480000000 0x0221c209a4000000 0xec78e3ffde38001b 0x0763c71ffef1c000

def z1074 : W := mkw 0x1805960930008000 0x00c02cb049800400 0xd80fff8fe000e014 0x26c07ffc7f000700

def z1075 : W := mkw 0x1805960900000000 0x00c02cb048000000 0xf80fff8fe007e01c 0x67c07ffc7f003f00

def z1076 : W := mkw 0x3805b68b7c05bd02 0x01c02db45be02de8 0x500fff8fe007ff14 0x72807ffc7f003ff8

def z1077 : W := mkw 0x4438413480000000 0x0221c209a4000000 0xec78e3ffc20018f9 0x0f63c71ffe1000c7

def z1078 : W := mkw 0x7ad01be1b56816c1 0x53d680df0dab40b6 0xfff01ff1fff81fff 0x9fff80ff8fffc0ff

def z1079 : W := mkw 0x1800120000000000 0x00c0009000000000 0xd808ff8fc0000010 0x06c047fc7e000000

def z1080 : W := mkw 0x02d009e0056812c1 0x1016804f002b4096 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z1081 : W := mkw 0xdfffdf7d83f242a4 0xfefffefbec1f9215 0xdfffffffc3f800f1 0x8efffffffe1fc007

def z1082 : W := mkw 0x22d01be0356816c1 0x111680df01ab40b6 0x67f01ff03ff81fef 0x9b3f80ff81ffc0ff

def z1083 : W := mkw 0x3f5b17be37ab7d65 0x31fad8bdf1bd5beb 0x087f038e1c3fe002 0x6043f81c70e1ff00

def z1084 : W := mkw 0x3ad49be0356896c1 0x99d6a4df01ab44b6 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z1085 : W := mkw 0x453b453c80000000 0x2229da29e4000000 0xcc7fe3ffc0000010 0x0663ff1ffe000000

def z1086 : W := mkw 0x00810c5e00412ba4 0x20040862f002095d 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z1087 : W := mkw 0x46f8497480000000 0x1237c24ba4000000 0xcff8e3ffc0000010 0x067fc71ffe000000

def z1088 : W := mkw 0x9b66e00039b4c000 0x8cdb370001cda600 0xbbffe0003dffe00e 0xe5dfff0001efff00

def z1089 : W := mkw 0x5c3cd33580000000 0x02e1e699ac000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z1090 : W := mkw 0x800020824e9f796c 0x040001041274fbcb 0x200000001e3ff8eb 0x6900000000f1ffc7

def z1091 : W := mkw 0x22d01be0056816c1 0x111680df002b40b6 0xeff01ff01ff81feb 0x9f7f80ff80ffc0ff

def z1092 : W := mkw 0x058b0c4802c26384 0x202c58624016131c 0xf78f1c7023c7ffed 0xffbc78e3811e3fff

def z1093 : W := mkw 0x058b0c5f42c36ba6 0x202c5862fa161b5d 0xf78f1c7fe3c7fffd 0xffbc78e3ff1e3fff

def z1094 : W := mkw 0x4438413480080040 0x0221c209a4004002 0xcc78e3ffc23800f1 0x0e63c71ffe11c007

def z1095 : W := mkw 0x9bc7becb4e1f1868 0x7cde3df65a70f8c3 0x33871c001e3f18eb 0x499c38e000f1f8c7

def z1096 : W := mkw 0x5a75d72980000000 0x5ad3aeb94c000000 0x4870ff8fc0000010 0x024387fc7e000000

def z1097 : W := mkw 0x5fffdf7d81a04000 0xfafffefbec0d0200 0xdfffffffc1c00010 0x86fffffffe0e0000

def z1098 : W := mkw 0x9a64e00039348000 0x8cd3270001c9a400 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1099 : W := mkw 0xc77a61b6ffbfd868 0x8e3bd30db7fdfec3 0x27f000703ffff8ef 0xe93f800381ffffc7

def z1100 : W := mkw 0x3a45b68b7c05bd02 0x01d22db45be02de8 0xffffff8ffc07ff1e 0x77fffffc7fe03ff8

def z1101 : W := mkw 0x5af5df6980000000 0x5ad7aefb4c000000 0xdfffffffc0000010 0x06fffffffe000000

def z1102 : W := mkw 0xbf6ef2013bb6c402 0x8dfb779009ddb620 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1103 : W := mkw 0x1c0d961d00000000 0x00e06cb0e8000000 0xdc0fffffc0000010 0x06e07ffffe000000

def z1104 : W := mkw 0x200020827c45bfa6 0x0100010413e22dfd 0x200000003c07ffee 0x7900000001e03fff

def z1105 : W := mkw 0x1a40000031200000 0x00d2000001890000 0xbfff00003fffe00f 0xe5fff80001ffff00

def z1106 : W := mkw 0xa00020827c1dbd4a 0x0500010413e0edea 0x200000003c3fff0e 0x7100000001e1fff8

def z1107 : W := mkw 0x5ad59f7d80000000 0x72d6acfbec000000 0xdfffffffc0000010 0x06fffffffe000000

def z1108 : W := mkw 0x380020827c05bd02 0x01c0010413e02de8 0xb80000003c07ff0e 0x75c0000001e03ff8

def z1109 : W := mkw 0xc53a61b6ce1f1868 0x0629d30db670f8c3 0xffffe3ffde3f18fb 0x4fffff1ffef1f8c7

def z1110 : W := mkw 0x3805b68b7d25bd02 0x01c02db45be92de8 0xf80fff8fffffff1f 0xf7c07ffc7ffffff8

def z1111 : W := mkw 0x5e78413480000000 0x02f3c209a4000000 0xdff8e3ffc0000010 0x06ffc71ffe000000

def z1112 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0x0fffe3ffc0000010 0x007fff1ffe000000

def z1113 : W := mkw 0x0080084000400280 0x0004004200020014 0xfff01c703ff81fef 0x9fff80e381ffc0ff

def z1114 : W := mkw 0x38901be0344816c0 0x01c480df01a240b6 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z1115 : W := mkw 0x4439573d80000000 0x0221cab9ec000000 0xcc78ffffc0000010 0x0663c7fffe000000

def z1116 : W := mkw 0x3804a0827c05bd02 0x01c0250413e02de8 0x300700003c07ff0e 0x7180380001e03ff8

def z1117 : W := mkw 0x3bc79e4931e0e786 0xa9de3cf2498f073c 0x13871c0021c0e704 0xb09c38e0010e0738

def z1118 : W := mkw 0x453fd73d80000000 0x7a29feb9ec000000 0x000fe38fc0000010 0x00007f1c7e000000

def z1119 : W := mkw 0x000020824c05b902 0x0000010412602dc8 0x200000001c07f80a 0x6100000000e03fc0

def z1120 : W := mkw 0x3805b68b7c0dbd6a 0x01c02db45be06deb 0xf80fff8ffc07fffe 0x7fc07ffc7fe03fff

def z1121 : W := mkw 0x1c2dd60900000000 0x00e16eb048000000 0xdc7fff8fc0000010 0x06e3fffc7e000000

def z1122 : W := mkw 0x7fffdf7db160a783 0x7bfffefbed8b053c 0xdfffffffe1c0e714 0xb6ffffffff0e0738

def z1123 : W := mkw 0xc43861b6ce1f1868 0x0621c30db670f8c3 0x4c70e3ffde3818f3 0x0a63871ffef1c0c7

def z1124 : W := mkw 0x5a74d32180000000 0x5ad3a6990c000000 0xc878e38fc0000010 0x0643c71c7e000000

def z1125 : W := mkw 0x40b5df7d80000000 0x7a05aefbec000000 0x4000ffffc0000010 0x020007fffe000000

def z1126 : W := mkw 0x3ac01a4031600681 0x11d600d2018b0034 0xfff01c703ff81fef 0x9fff80e381ffc0ff

def z1127 : W := mkw 0x458b0c5f82c36ba4 0x622c5862fc161b5d 0xf78f1c7fe3c7fffd 0xffbc78e3ff1e3fff

def z1128 : W := mkw 0xbf6ef2003bb6c401 0x9dfb779001ddb620 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1129 : W := mkw 0x0010012000000000 0x0000800900000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z1130 : W := mkw 0x01830c4a00c16b84 0x200c186250060b5c 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z1131 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0xffffffffe0001f1c 0x17ffffffff0000f8

def z1132 : W := mkw 0x3ad01be1756816c3 0x11d680df0bab40b6 0xfff01ff1fff81fff 0x9fff80ff8fffc0ff

def z1133 : W := mkw 0x3805b68b7c05bd02 0x01c02db45be02de8 0xff8fff8fffc7ff1f 0xf7fc7ffc7ffe3ff8

def z1134 : W := mkw 0x5f7ed33580000000 0x5afbf699ac000000 0xdfffe3ffc0000010 0x06ffff1ffe000000

def z1135 : W := mkw 0xc43861b4cc1c1048 0x0621c30da660e082 0xec78e3ffde3818fb 0x0f63c71ffef1c0c7

def z1136 : W := mkw 0x40b15f7d80000000 0x72058afbec000000 0x4870ffffc0000010 0x024387fffe000000

def z1137 : W := mkw 0x3805b68b4c05bd02 0x01c02db45a602de8 0xd80fff8fc007ff10 0x76c07ffc7e003ff8

def z1138 : W := mkw 0x9b66e0003bb6c000 0x8cdb370001ddb600 0x3bf7e0003fffe00f 0xe1dfbf0001ffff00

def z1139 : W := mkw 0xb805b68b7e1fbd6a 0x05c02db45bf0fdeb 0x30071c003e3fffef 0x798038e001f1ffff

def z1140 : W := mkw 0x1907960900000000 0x68c83cb048000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z1141 : W := mkw 0x5fffdf7d81280041 0x7afffefbec094002 0xdfffffffc0380010 0x06fffffffe01c000

def z1142 : W := mkw 0x058b0c4a02c36b80 0x002c586250161b5c 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z1143 : W := mkw 0xc43861b4ce1e1068 0x0621c30da670f083 0xcc78e3ffde3800f3 0x0e63c71ffef1c007

def z1144 : W := mkw 0x60911fffc4493fee 0x230488fffe2249ff 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z1145 : W := mkw 0x453fc53d80000000 0x6a29fe29ec000000 0x087fe38fc0000010 0x0043ff1c7e000000

def z1146 : W := mkw 0x200020827c4dbfc3 0x0100010413e26dfe 0x200000003c07ffee 0x7900000001e03fff

def z1147 : W := mkw 0x5fffdf7d81600281 0x7afffefbec0b0014 0xdfffffffc1c00010 0x86fffffffe0e0000

def z1148 : W := mkw 0xa00020827e17bd2a 0x0500010413f0bde9 0x200000003c07ff0e 0x7100000001e03ff8

def z1149 : W := mkw 0xc03061b6cc1d1868 0x0601830db660e8c3 0xec70e3ffde3818fb 0x0f63871ffef1c0c7

def z1150 : W := mkw 0x1b47960931a0c000 0x88da3cb0498d0600 0xdb8fff8fe1c0e014 0xa6dc7ffc7f0e0700

def z1151 : W := mkw 0xc43861b6ce1f1868 0x0621c30db670f8c3 0xfff8e3ffffff18ff 0xcfffc71ffffff8c7

def z1152 : W := mkw 0x5fffdf7d80400280 0x7afffefbec020014 0xdfffffffe1c00714 0x96ffffffff0e0038

def z1153 : W := mkw 0x3b46a0827da5fd02 0x89da350413ed2fe8 0x338700003dc7ff0e 0xf19c380001ee3ff8

def z1154 : W := mkw 0x20911fff44493fe7 0x310488fffa2249ff 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z1155 : W := mkw 0xc43861348a1e0068 0x0621c309a450f003 0xec78e3ffde3f00fb 0x4f63c71ffef1f807

def z1156 : W := mkw 0x9f6ee0003bb6c000 0x8cfb770001ddb600 0xfffffc003fffff0f 0xf7ffffe001fffff8

def z1157 : W := mkw 0x000020824c0d1868 0x00000104126068c3 0x200000001c0718ea 0x4900000000e038c7

def z1158 : W := mkw 0x800020824e171828 0x040001041270b8c1 0x200000001c07180a 0x4100000000e038c0

def z1159 : W := mkw 0xc438413480180048 0x0621c209a400c002 0xcc78e3ffc0380010 0x0663c71ffe01c000

def z1160 : W := mkw 0xc52fe41fca97692c 0x6e297f20fe54bb49 0x000fe00fc007e010 0x60007f007e003f00

def z1161 : W := mkw 0x2001368b4c053d02 0x010009b45a6029e8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z1162 : W := mkw 0xc53a61b6ce9f5868 0x0629d30db674fac3 0xec7fe3ffde3ff8fb 0x6f63ff1ffef1ffc7

def z1163 : W := mkw 0x3bc7becb7c05bd02 0x79de3df65be02de8 0x33871c003c07ff0e 0x719c38e001e03ff8

def z1164 : W := mkw 0xbb47b68b7fb7fd02 0x8dda3db45bfdbfe8 0x33871c003fffff0f 0xf19c38e001fffff8

def z1165 : W := mkw 0x7c3dd73db000a502 0x03e1eeb9ed800528 0xdc7fffffe000e714 0x36e3ffffff000738

def z1166 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0xffffffffde38001b 0x07fffffffef1c000

def z1167 : W := mkw 0x2005b68b4c05bd02 0x01002db45a602de8 0xe80fff8fdc07ff1a 0x77407ffc7ee03ff8

def z1168 : W := mkw 0x5dbfdf7d80000000 0x22edfefbec000000 0xdfffffffc0000010 0x06fffffffe000000

def z1169 : W := mkw 0x5dbfdf7d80000000 0x7aedfefbec000000 0xd80fffffc0000010 0x06c07ffffe000000

def z1170 : W := mkw 0x452fd61d80000000 0x6a297eb0ec000000 0x400fff8fc0000010 0x02007ffc7e000000

def z1171 : W := mkw 0x3ad01be0356816c1 0x11d680df01ab40b6 0x4ff01ff01ff81fe3 0x9a7f80ff80ffc0ff

def z1172 : W := mkw 0x1805960900000000 0x00c02cb048000000 0xf80fff8fe0001f1c 0x17c07ffc7f0000f8

def z1173 : W := mkw 0x19879e4900000000 0x20cc3cf248000000 0xdb8fff8fc0000010 0x06dc7ffc7e000000

def z1174 : W := mkw 0x1fefde5d00000000 0x28ff7ef2e8000000 0xdfffffffc0000010 0x06fffffffe000000

def z1175 : W := mkw 0x0005960900000000 0x00002cb048000000 0x400fff8fc0000010 0x02007ffc7e000000

def z1176 : W := mkw 0xc7fa497483fa42c1 0xfe3fd24ba41fd216 0x07f0007003f800e1 0x883f8003801fc007

def z1177 : W := mkw 0x443841b6c4091868 0x0221c20db62048c3 0xec78e3ffde3818fb 0x0f63c71ffef1c0c7

def z1178 : W := mkw 0x800020824e1f1868 0x040001041270f8c3 0x000000001c3f0002 0x4000000000e1f800

def z1179 : W := mkw 0x1fcf9e5d00000000 0x78fe7cf2e8000000 0xdf8fffffc0000010 0x06fc7ffffe000000

def z1180 : W := mkw 0x60911ffec4493fed 0x330488fff62249ff 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z1181 : W := mkw 0x5f6fd61d80000000 0x6afb7eb0ec000000 0xdfffff8fc0000010 0x06fffffc7e000000

def z1182 : W := mkw 0x3805b68b7c05bd02 0x01c02db45be02de8 0xfc7fff8ffe3fff1f 0x77e3fffc7ff1fff8

def z1183 : W := mkw 0x5ffedb7480000000 0x1afff6dba4000000 0xdfffffffc0000010 0x06fffffffe000000

def z1184 : W := mkw 0xa00020827ff7ffa6 0x8500010413ffbffd 0x200000003fffffef 0xf900000001ffffff

def z1185 : W := mkw 0x60911fff84493fe5 0x730488fffc2249ff 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z1186 : W := mkw 0xdf7ec13483ba4068 0x8efbf609a41dd203 0xdfffe3ffc3f800f1 0x8effff1ffe1fc007

def z1187 : W := mkw 0x800020824e1f1868 0x040001041270f8c3 0xe40000701e3f18eb 0x4f20000380f1f8c7

def z1188 : W := mkw 0x3bc79e493160a783 0x79de3cf2498b053c 0x13871c0021c0e704 0xb09c38e0010e0738

def z1189 : W := mkw 0x46f84974816802c1 0x1237c24ba40b4016 0xcff8e3ffc3f800f1 0x8e7fc71ffe1fc007

def z1190 : W := mkw 0x5fffdf7d82020020 0x7afffefbec101001 0xdfffffffc20000f1 0x0efffffffe100007

def z1191 : W := mkw 0x5efcdb7580000000 0x5af7e6dbac000000 0xdff8ffffc0000010 0x06ffc7fffe000000

def z1192 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0x538fffffc0000010 0x029c7ffffe000000

def z1193 : W := mkw 0x1f4ea0003ba6c000 0x00fa750001dd3600 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1194 : W := mkw 0x1fefde4900000000 0x78ff7ef248000000 0xdfffff8fc0000010 0x06fffffc7e000000

def z1195 : W := mkw 0x5fffdf7d82824000 0x7afffefbec141200 0xdfffffffc3c00011 0x86fffffffe1e0000

def z1196 : W := mkw 0x9f6ee0017bb6c002 0x8cfb77000bddb600 0xbfffe001ffffe01f 0xe5ffff000fffff00

def z1197 : W := mkw 0x180596090000a102 0x00c02cb048000508 0xd80fff8fc000e010 0x26c07ffc7e000700

def z1198 : W := mkw 0x4428401480000000 0x02214200a4000000 0xc808e38fc0000010 0x0640471c7e000000

def z1199 : W := mkw 0x800020824e171800 0x040001041270b8c0 0x200000001e3f180b 0x4100000000f1f8c0

def z1200 : W := mkw 0x5bf7df6980000000 0x7adfbefb4c000000 0xdbffff8fc0000010 0x06dffffc7e000000

def z1201 : W := mkw 0x208028c27c45bf82 0x0104014613e22dfc 0xf7801c703fc7ffef 0xffbc00e381fe3fff

def z1202 : W := mkw 0x058a084202c36ba4 0x002c504210161b5d 0xf78f1c7023c7ffed 0xffbc78e3811e3fff

def z1203 : W := mkw 0xdfffdf7d837a02e9 0x7efffefbec1bd017 0xdfffffffc3f800f1 0x8efffffffe1fc007

def z1204 : W := mkw 0x3bc79e4931e0e787 0x31de3cf2498f073c 0x13871c0021c0e704 0xb09c38e0010e0738

def z1205 : W := mkw 0xc438413482120028 0x0621c209a4109001 0xcc78e3ffc0000010 0x0663c71ffe000000

def z1206 : W := mkw 0xc43861b6ce9f5868 0x0621c30db674fac3 0xec78e3fffffff8ff 0xef63c71fffffffc7

def z1207 : W := mkw 0x3ac008c0356816c1 0x01d6004601ab40b6 0xfff01c703ff81fef 0x9fff80e381ffc0ff

def z1208 : W := mkw 0x1ad009e0356812c0 0x00d6804f01ab4096 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z1209 : W := mkw 0x1f6ec00000000000 0x08fb760000000000 0xdfffe38fc0000010 0x06ffff1c7e000000

def z1210 : W := mkw 0x5825d60980000000 0x4ac12eb04c000000 0xd80fff8fc0000010 0x06c07ffc7e000000

def z1211 : W := mkw 0x200020827c051c00 0x0100010413e028e0 0x200000003c071f0e 0x5100000001e038f8

def z1212 : W := mkw 0x5fffdf7d80400280 0x7afffefbec020014 0xdfffffffc0001ff0 0x1efffffffe0000ff

def z1213 : W := mkw 0x40911fffc4493bec 0x720488fffe2249df 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z1214 : W := mkw 0x05ab4c5e02c36ba4 0x202d5a62f0161b5d 0xfffffc7e23c7ffed 0xffffffe3f11e3fff

def z1215 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0x4ff0ffffc0000010 0x027f87fffe000000

def z1216 : W := mkw 0x00810c4a02c36ba4 0x0004086250161b5d 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z1217 : W := mkw 0xc43861b6ce1f1868 0x0621c30db670f8c3 0xfc78fffffe3f1fff 0x5fe3c7fffff1f8ff

def z1218 : W := mkw 0x5d2fd61d80000000 0x6ae97eb0ec000000 0x080fe38fc0000010 0x00407f1c7e000000

def z1219 : W := mkw 0x1f4e800033a2c000 0x88fa7400019d1600 0xbfff00003fffe00f 0xe5fff80001ffff00

def z1220 : W := mkw 0x453a413482824000 0x0229d209a4141200 0xffffe3ffe3c7e01d 0xe7ffff1fff1e3f00

def z1221 : W := mkw 0xc4286096ce1f1868 0x06214304b670f8c3 0x200000001e3f18eb 0x4900000000f1f8c7

def z1222 : W := mkw 0x850a20824e9f5868 0x042851041274fac3 0xb78f00003ffff8ef 0xedbc780001ffffc7

def z1223 : W := mkw 0x45ba497482c242a4 0x222dd24ba4161215 0xcff8e3ffc3c000f1 0x8e7fc71ffe1e0007

def z1224 : W := mkw 0x5fffdf7d82824000 0x7afffefbec141200 0xdfffffffc007e010 0x66fffffffe003f00

def z1225 : W := mkw 0x1a55972900000000 0x10d2acb948000000 0xd87fff8fc0000010 0x06c3fffc7e000000

def z1226 : W := mkw 0x200020827d65bf83 0x0100010413eb2dfc 0x200000003dc7ff0e 0xf100000001ee3ff8

def z1227 : W := mkw 0x5fffdf7d816802c1 0x7afffefbec0b4016 0xffffffffe3f81ffd 0x9fffffffff1fc0ff

def z1228 : W := mkw 0x5fffdf7d82c263a4 0x7afffefbec16131d 0xdfffffffe3c0e7f5 0xbeffffffff1e073f

def z1229 : W := mkw 0xc43861b6ce9fd868 0x8621c30db674fec3 0xec78e3ffde3ff8fb 0x6f63c71ffef1ffc7

def z1230 : W := mkw 0x5fffdf7db1a0c000 0xfafffefbed8d0600 0xfffffffffff8e01f 0xa7ffffffffffc700

def z1231 : W := mkw 0x1805b68b4c053900 0x00c02db45a6029c8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z1232 : W := mkw 0x3805968b34013d00 0x01c02cb459a009e8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z1233 : W := mkw 0x40959f7d80000000 0x7204acfbec000000 0x400fffffc0000010 0x02007ffffe000000

def z1234 : W := mkw 0x200020827c05bd02 0x0100010413e02de8 0x000000001c07e002 0x6000000000e03f00

def z1235 : W := mkw 0x200020827da5fd02 0x8100010413ed2fe8 0x200000003dc7ff0e 0xf100000001ee3ff8

def z1236 : W := mkw 0x4438413482020020 0x0221c209a4101001 0xcc78e3ffc20000f1 0x0e63c71ffe100007

def z1237 : W := mkw 0xc7fa497483fa42ec 0xae3fd24ba41fd217 0x07f0007003f800e1 0x883f8003801fc007

def z1238 : W := mkw 0x200020827cc5ff86 0x0100010413e62ffc 0x200000003dc7ff0e 0xf100000001ee3ff8

def z1239 : W := mkw 0x2005b68b7c05bd02 0x01002db45be02de8 0x600fff8ffc07ff1e 0x73007ffc7fe03ff8

def z1240 : W := mkw 0x4438413480000000 0x0221c209a4000000 0x4008e3ffc0000010 0x0200471ffe000000

def z1241 : W := mkw 0x852b641e0a976924 0x24295b20f054bb49 0x000fe00e0007e000 0x60007f0070003f00

def z1242 : W := mkw 0x5d9f9f7d80000000 0x72ecfcfbec000000 0xdf8fffffc0000010 0x06fc7ffffe000000

def z1243 : W := mkw 0xa00020827fffffc3 0x8500010413fffffe 0x200000003fffffef 0xf900000001ffffff

def z1244 : W := mkw 0x1b46a00039a4c000 0x88da350001cd2600 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1245 : W := mkw 0x5fffdf7d82c242a4 0x7afffefbec161215 0xffffffffe3c7e0fd 0xefffffffff1e3f07

def z1246 : W := mkw 0x00910dfe04493be4 0x2004886ff02249df 0x40001ffe00001fe0 0x1a0000fff00000ff

def z1247 : W := mkw 0x4030412080000000 0x0201820904000000 0xc878e38fc0000010 0x0643c71c7e000000

def z1248 : W := mkw 0x1b47960900000000 0x08da3cb048000000 0xdb8fff8fc0000010 0x06dc7ffc7e000000

def z1249 : W := mkw 0x3805b68b7d2dbd43 0x01c02db45be96dea 0xf80fff8ffc3fff1e 0x77c07ffc7fe1fff8

def z1250 : W := mkw 0x1f6ee00039248000 0x08fb770001c92400 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1251 : W := mkw 0x041821b64e0f1860 0x0020c10db27078c3 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z1252 : W := mkw 0x5fffdf7d80000000 0x7afffefbec000000 0x487fffffc0000010 0x0243fffffe000000

def z1253 : W := mkw 0x800020824edf5aec 0x040001041276fad7 0x200000001fff18eb 0xc900000000fff8c7

def z1254 : W := mkw 0x209009e0356816c1 0x0104804f01ab40b6 0xfff01ff03ff81fef 0x9fff80ff81ffc0ff

def z1255 : W := mkw 0x5f7fd73d80000000 0x7afbfeb9ec000000 0x9fffe38fc0000010 0x04ffff1c7e000000

def z1256 : W := mkw 0x0005a48b4c05b902 0x00002d245a602dc8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z1257 : W := mkw 0x800020824f7f1ae9 0x04000104127bf8d7 0x200000001fff18eb 0xc900000000fff8c7

def z1258 : W := mkw 0x0005840900000000 0x00002c2048000000 0xc80fe38fc0000010 0x06407f1c7e000000

def z1259 : W := mkw 0xdfffdf7d82120000 0x7efffefbec109000 0xdfffffffc2380011 0x06fffffffe11c000

def z1260 : W := mkw 0x1805b60b3805a900 0x00c02db059c02d48 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z1261 : W := mkw 0x800020824e5f1ae8 0x040001041272f8d7 0x200000003fff1fef 0xd900000001fff8ff

def z1262 : W := mkw 0xc43861368a170820 0x0621c309b450b841 0xec78e3ffde3f18fb 0x4f63c71ffef1f8c7

def z1263 : W := mkw 0x9a44a0003bb6c000 0x84d2250001ddb600 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1264 : W := mkw 0x44b8497480400280 0x0225c24ba4020014 0xfff8ffffe3c01ffd 0x9fffc7ffff1e00ff

def z1265 : W := mkw 0xc5ab4c5e82d36bac 0x262d5a62f4169b5d 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z1266 : W := mkw 0x058b0c5c02c24280 0x202c5862e0161214 0xf78f1c7e23c7ffed 0xffbc78e3f11e3fff

def z1267 : W := mkw 0x3ad01be0356816c1 0x11d680df01ab40b6 0xffff1ff03fffffef 0xfffff8ff81ffffff

def z1268 : W := mkw 0x3d8f9e5d30c0e786 0x21ec7cf2e986073c 0xdf8fffffe1c0e714 0xb6fc7fffff0e0738

def z1269 : W := mkw 0x9f6ef2013bb6c000 0xdcfb779009ddb600 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1270 : W := mkw 0x5fffdf7d80804000 0x7afffefbec040200 0xdfffffffe1c0e014 0xa6ffffffff0e0700

def z1271 : W := mkw 0x5ffa5b7480000000 0x7affd2dba4000000 0xdff8ffffc0000010 0x06ffc7fffe000000

def z1272 : W := mkw 0x380032827c05bd02 0x01c0019413e02de8 0x30001c003c07ff0e 0x718000e001e03ff8

def z1273 : W := mkw 0xdf6ee001bbb6c000 0xcefb77000dddb600 0xbfffe001ffffe01f 0xe5ffff000fffff00

def z1274 : W := mkw 0x5fffdf7d804002a4 0x7afffefbec020015 0xdfffffffc00000f0 0x0efffffffe000007

def z1275 : W := mkw 0x1fffdf6900000000 0x18fffefb48000000 0xdfffffffc0000010 0x06fffffffe000000

def z1276 : W := mkw 0x60911fffc4493feb 0x130488fffe2249ff 0x40001fffc0001ff0 0x1a0000fffe0000ff

def z1277 : W := mkw 0x200020827c0dbd42 0x0100010413e06dea 0x200000003e3fffef 0x7900000001f1ffff

def z1278 : W := mkw 0x3805960930000400 0x01c02cb049800020 0xd80fff8fe0000714 0x16c07ffc7f000038

def z1279 : W := mkw 0xdfffdf7d81300000 0xfefffefbec098000 0xdfffffffc0380010 0x06fffffffe01c000

def z1280 : W := mkw 0xc7fa497483fa42e9 0x9e3fd24ba41fd217 0x07f0007003f800e1 0x883f8003801fc007

def z1281 : W := mkw 0x7fffdf7d80400681 0x7bfffefbec020034 0xdfffffffc0000710 0x16fffffffe000038

def z1282 : W := mkw 0x000020824e071820 0x00000104127038c1 0x200000001e0718eb 0x4900000000f038c7

def z1283 : W := mkw 0x5fffdf7d80c04284 0x7afffefbec060214 0xdfffffffc1c00010 0x86fffffffe0e0000

def z1284 : W := mkw 0x1f6ec00033a24000 0x08fb7600019d1200 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1285 : W := mkw 0x2001248a7c05bd02 0x0100092453e02de8 0xf80fff8ffc07ff1e 0x77c07ffc7fe03ff8

def z1286 : W := mkw 0x5fefde5d80000000 0x7aff7ef2ec000000 0xdb8fff8fc0000010 0x06dc7ffc7e000000

def z1287 : W := mkw 0x5a74d33580000000 0x5ad3a699ac000000 0x4870e3ffc0000010 0x0243871ffe000000

def z1288 : W := mkw 0x1bc79e4931e0e384 0xf8de3cf2498f071c 0x13871c0021c0e704 0xb09c38e0010e0738

def z1289 : W := mkw 0x5e7dd73d80000000 0x5af3eeb9ec000000 0xdc7fffffc0000010 0x06e3fffffe000000

def z1290 : W := mkw 0x200020827c05bd02 0x0100010413e02de8 0xf0001c003c07ff0e 0x778000e001e03ff8

def z1291 : W := mkw 0x200020827e07bd22 0x0100010413f03de9 0x200000003e07ffef 0x7900000001f03fff

def z1292 : W := mkw 0x4438533580000000 0x5221c299ac000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z1293 : W := mkw 0xdfffdf7d82924000 0xfefffefbec149200 0xdfffffffc0000010 0x06fffffffe000000

def z1294 : W := mkw 0x5bd79f7d80000000 0x7adebcfbec000000 0xdb8fffffc0000010 0x06dc7ffffe000000

def z1295 : W := mkw 0x5e7cc13480000000 0x0af3e609a4000000 0xcc78e3ffc0000010 0x0663c71ffe000000

def z1296 : W := mkw 0x200020827fefffe7 0x0100010413ff7fff 0x200000003fffffef 0xf900000001ffffff

def z1297 : W := mkw 0x3805b68b7c05bd02 0x01c02db45be02de8 0xfc0ffffffe07ffff 0x7fe07ffffff03fff

def z1298 : W := mkw 0x9f6a400033b24000 0x8cfb5200019d9200 0xbfff00003fffe00f 0xe5fff80001ffff00

def z1299 : W := mkw 0x477a413480000000 0x0a3bd209a4000000 0xcff8e3ffc0000010 0x067fc71ffe000000

def z1300 : W := mkw 0x3f6fd60931a0e502 0x89fb7eb0498d0728 0xdfffff8fe1c0e714 0xb6fffffc7f0e0738

def z1301 : W := mkw 0xc43861b6ce9f796c 0x0621c30db674fbcb 0xec78e3ffde3ff8fb 0x6f63c71ffef1ffc7

def z1302 : W := mkw 0xdf6ee014bbb6c000 0xeefb7700a5ddb600 0xbfffe0003fffe00f 0xe5ffff0001ffff00

def z1303 : W := mkw 0x47ffcd7d80000000 0x7a3ffe6bec000000 0xcfffe3ffc0000010 0x067fff1ffe000000

def z1304 : W := mkw 0x9f6ee0003bb6c000 0x8cfb770001ddb600 0x0fffe0001fffe003 0xe07fff0000ffff00

def z1305 : W := mkw 0x18859e4900000000 0x00c42cf248000000 0xdf8fffffc0000010 0x06fc7ffffe000000

def z1306 : W := mkw 0x800020824e1fb96a 0x040001041270fdcb 0x200000001e3ff8eb 0x6900000000f1ffc7

def z1307 : W := mkw 0x5fffdf7d804802c1 0x7afffefbec024016 0xdfffffffc00000f0 0x0efffffffe000007

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z7,z8,z5,z6]),(1,[z1,z9,z10,z8,z5,z6]),(0,[z1,z11,z3,z4,z8,z12,z6]),(0,[z1,z3,z4,z13,z8,z5,z6])],[(0,[z1,z3,z4,z8,z14,z5,z6]),(0,[z15,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z16,z5,z6]),(0,[z1,z3,z4,z8,z5,z17,z6]),(0,[z18,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z8,z5,z6]),(0,[z1,z20,z3,z4,z8,z5,z6])],[(0,[z1,z2,z3,z4,z5,z21,z6]),(0,[z1,z22,z3,z4,z8,z23,z6]),(1,[z1,z3,z4,z5,z6,z24]),(0,[z1,z3,z4,z8,z5,z25,z6]),(0,[z26,z1,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z8,z27,z5,z6])],[(0,[z28,z1,z4,z8,z5,z29,z6]),(0,[z30,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z31,z4,z5,z6])],[(0,[z1,z3,z4,z8,z32,z5,z6]),(0,[z1,z3,z4,z33,z8,z5,z6]),(0,[z34,z1,z2,z3,z4,z5,z6]),(0,[z35,z1,z3,z4,z8,z5,z6]),(0,[z1,z36,z3,z4,z5,z37,z6]),(0,[z1,z3,z4,z8,z38,z5,z6]),(0,[z1,z39,z3,z4,z8,z5,z40]),(0,[z1,z3,z4,z41,z8,z5,z6])],[(0,[z1,z3,z4,z42,z8,z5,z6]),(0,[z1,z3,z4,z43,z44,z5,z6]),(1,[z1,z45,z3,z4,z5,z6]),(0,[z1,z46,z3,z4,z5,z6,z47]),(0,[z1,z3,z4,z8,z5,z48,z6]),(0,[z1,z3,z4,z49,z8,z5,z6])],[(0,[z1,z3,z4,z50,z43,z5,z6]),(0,[z1,z3,z8,z5,z6,z51,z52]),(0,[z1,z3,z31,z4,z8,z5,z53])],[(0,[z1,z3,z4,z54,z8,z5,z6]),(0,[z55,z3,z4,z10,z8,z5,z6]),(0,[z1,z3,z4,z8,z56,z5,z6]),(0,[z1,z3,z4,z8,z57,z5,z6])]],
   [[(0,[z28,z1,z4,z58,z8,z5,z6]),(1,[z1,z3,z4,z59,z8,z5]),(0,[z1,z3,z60,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z61,z5,z6]),(0,[z1,z3,z4,z44,z5,z6,z52]),(0,[z1,z2,z9,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z37,z6])],[(1,[z62,z3,z4,z8,z5,z63]),(0,[z1,z3,z4,z8,z64,z5,z6]),(0,[z65,z1,z46,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z66]),(0,[z1,z3,z4,z19,z5,z6,z67])],[(0,[z68,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z69,z8,z5,z6]),(0,[z1,z70,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z71]),(0,[z1,z3,z4,z8,z5,z6,z72]),(0,[z1,z3,z4,z73,z8,z5,z6])],[(0,[z74,z75,z3,z4,z8,z5,z6]),(0,[z76,z3,z77,z4,z8,z5,z6]),(0,[z1,z3,z78,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z79,z6]),(0,[z1,z3,z4,z8,z5,z6,z80]),(0,[z62,z81,z3,z4,z8,z5,z6]),(1,[z1,z3,z4,z82,z5,z6]),(0,[z83,z1,z2,z3,z4,z5,z6]),(0,[z1,z84,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z13,z43,z5,z6]),(0,[z1,z3,z4,z8,z85,z5,z6])],[(0,[z86,z1,z3,z4,z8,z5,z6]),(1,[z74,z1,z46,z4,z5,z6]),(0,[z28,z1,z3,z4,z87,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z88]),(0,[z89,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z43,z5,z6]),(0,[z1,z46,z3,z4,z5,z6,z90]),(0,[z1,z46,z91,z3,z4,z5,z6]),(0,[z1,z92,z3,z4,z44,z5,z6])],[(0,[z93,z1,z3,z4,z8,z5,z6]),(0,[z1,z91,z3,z4,z8,z5,z6])]],
   [[(0,[z1,z4,z8,z5,z6,z94,z52]),(0,[z1,z95,z3,z4,z8,z5,z6]),(0,[z96,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z5,z29,z6,z97]),(0,[z1,z3,z4,z13,z98,z5,z6]),(0,[z1,z99,z3,z4,z50,z5,z6]),(0,[z1,z99,z3,z4,z44,z5,z6]),(1,[z1,z3,z4,z19,z5,z6])],[(1,[z1,z100,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z101,z5,z6]),(0,[z102,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z98,z5,z6]),(0,[z1,z3,z4,z8,z103,z5,z6]),(0,[z1,z3,z4,z8,z5,z21,z6]),(1,[z104,z1,z3,z8,z5,z53]),(0,[z1,z3,z4,z105,z44,z5,z6])],[(0,[z74,z1,z46,z4,z8,z5,z6]),(0,[z1,z46,z3,z4,z106,z5,z6]),(0,[z1,z107,z3,z4,z106,z5,z6]),(0,[z108,z1,z3,z4,z8,z5,z6]),(0,[z109,z1,z3,z4,z8,z5,z6]),(0,[z1,z110,z3,z4,z8,z5,z6]),(0,[z1,z91,z3,z8,z98,z5,z6]),(0,[z1,z3,z4,z8,z5,z111,z6]),(0,[z112,z1,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z44,z113,z5,z6])],[(0,[z1,z3,z4,z43,z8,z5,z6]),(0,[z1,z114,z3,z4,z8,z5,z6]),(1,[z34,z3,z4,z8,z115,z6]),(0,[z1,z116,z3,z4,z44,z5,z6])],[(0,[z1,z117,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z118,z6]),(0,[z1,z3,z4,z119,z8,z5,z6]),(0,[z1,z120,z3,z4,z8,z5,z6]),(0,[z1,z121,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z122,z5,z6])],[(0,[z1,z3,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z106,z19,z5,z6]),(0,[z1,z123,z3,z4,z8,z5,z6]),(1,[z124,z3,z4,z8,z125,z6]),(0,[z1,z3,z4,z126,z5,z6,z47]),(0,[z1,z127,z3,z4,z8,z5,z6]),(0,[z1,z128,z3,z4,z8,z5,z6])],[(0,[z129,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z6]),(0,[z1,z3,z130,z4,z8,z5,z6]),(0,[z1,z91,z99,z3,z8,z5,z6])],[(0,[z1,z3,z4,z8,z131,z5,z6]),(0,[z1,z2,z3,z4,z5,z63,z6]),(0,[z132,z1,z46,z3,z4,z5,z6]),(1,[z1,z46,z3,z4,z5,z6]),(0,[z1,z3,z4,z133,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z134,z6]),(0,[z1,z3,z4,z13,z19,z5,z6])]],
   [[(0,[z1,z46,z3,z4,z135,z5,z6]),(0,[z136,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z137,z8,z5,z6]),(0,[z1,z3,z138,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z19,z5,z6]),(0,[z1,z20,z3,z4,z19,z5,z6])],[(0,[z1,z139,z3,z4,z8,z5,z6]),(0,[z3,z140,z4,z10,z8,z5,z6]),(0,[z1,z3,z4,z8,z141,z5,z6])],[(0,[z1,z142,z46,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z143]),(0,[z1,z3,z4,z98,z44,z5,z6]),(0,[z1,z3,z4,z144,z8,z5,z6])],[(0,[z1,z46,z2,z4,z8,z5,z6]),(0,[z1,z145,z3,z4,z8,z5,z6]),(0,[z1,z2,z146,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z147,z5,z6]),(0,[z1,z3,z4,z8,z148,z5,z6]),(0,[z1,z20,z3,z4,z8,z113,z6])],[(1,[z1,z116,z3,z8,z12,z6]),(0,[z1,z3,z4,z8,z149,z5,z6]),(1,[z1,z3,z4,z13,z150,z6])],[(0,[z151,z1,z3,z4,z8,z5,z6]),(0,[z152,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z52]),(0,[z1,z46,z39,z3,z4,z5,z6])],[(0,[z1,z153,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z135,z19,z5,z6]),(0,[z154,z1,z3,z8,z12,z5,z6]),(0,[z1,z3,z4,z8,z155,z5,z6]),(0,[z156,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z157,z5,z6,z52]),(0,[z1,z46,z3,z4,z58,z5,z6]),(0,[z1,z3,z4,z8,z158,z5,z6]),(0,[z159,z1,z3,z4,z8,z5,z6]),(0,[z1,z99,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z160,z8,z5,z6]),(0,[z1,z3,z4,z161,z5,z6,z90])],[(0,[z1,z3,z4,z162,z44,z5,z6]),(0,[z163,z164,z1,z4,z8,z5,z6]),(0,[z1,z91,z3,z4,z98,z5,z6]),(0,[z165,z1,z3,z4,z8,z5,z6])]],
   [[(0,[z112,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z166,z8,z5,z6]),(0,[z1,z46,z76,z3,z4,z5,z6]),(0,[z1,z167,z4,z8,z162,z5,z6]),(0,[z1,z3,z4,z8,z168,z5,z6])],[(0,[z1,z46,z3,z4,z5,z6,z169]),(0,[z1,z3,z4,z19,z170,z5,z6]),(0,[z1,z2,z3,z4,z171,z5,z6]),(0,[z1,z116,z3,z4,z8,z5,z6]),(0,[z104,z1,z39,z3,z4,z8,z5])],[(0,[z76,z3,z4,z106,z8,z5,z6]),(0,[z1,z172,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z173,z8,z5,z6]),(0,[z174,z1,z3,z4,z8,z5,z6]),(1,[z1,z3,z4,z175,z5,z6])],[(0,[z1,z3,z4,z8,z176,z5,z6]),(1,[z1,z3,z8,z14,z5,z6]),(1,[z163,z164,z1,z8,z5,z6]),(0,[z177,z1,z46,z3,z4,z5,z6]),(0,[z1,z3,z4,z178,z8,z5,z6]),(0,[z1,z11,z3,z4,z19,z5,z6])],[(0,[z1,z107,z3,z4,z8,z5,z6]),(1,[z1,z3,z4,z179,z5,z6]),(0,[z1,z46,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z13,z5,z6])],[(0,[z1,z3,z4,z8,z5,z6,z180]),(0,[z34,z1,z3,z4,z8,z5,z181]),(0,[z1,z2,z3,z4,z182,z5,z6]),(0,[z1,z3,z183,z4,z8,z5,z6]),(0,[z184,z1,z3,z4,z8,z5,z6]),(0,[z185,z1,z3,z4,z44,z5,z6])],[(0,[z1,z3,z4,z8,z5,z186,z6]),(0,[z1,z187,z3,z4,z135,z8,z6]),(0,[z1,z3,z4,z8,z5,z63,z6]),(0,[z1,z2,z3,z4,z10,z5,z6]),(0,[z1,z91,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z59,z8,z98,z5]),(0,[z1,z3,z4,z8,z113,z5,z6]),(0,[z188,z1,z3,z4,z8,z5,z6])],[(0,[z1,z189,z3,z4,z8,z5,z6]),(0,[z1,z9,z3,z10,z8,z5,z6]),(0,[z190,z1,z3,z4,z8,z5,z6])]],
   [[(0,[z1,z3,z4,z44,z5,z115,z6]),(0,[z1,z3,z31,z4,z19,z8,z5])],[(0,[z1,z3,z4,z8,z5,z191,z6]),(0,[z1,z192,z3,z4,z8,z5,z6]),(1,[z1,z3,z4,z193,z5,z6]),(0,[z1,z194,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z195,z23,z5,z6]),(0,[z1,z3,z31,z4,z196,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z143]),(0,[z1,z3,z4,z182,z8,z6,z90])],[(0,[z1,z3,z4,z8,z5,z197,z6])],[(0,[z1,z198,z3,z4,z8,z5,z6]),(0,[z62,z1,z3,z4,z7,z5,z6]),(0,[z62,z1,z46,z3,z4,z5,z6]),(0,[z1,z2,z4,z58,z8,z5,z6]),(0,[z199,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z119,z19,z5,z6]),(0,[z200,z1,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z8,z201,z5,z6])],[(0,[z1,z100,z3,z4,z8,z5,z6]),(0,[z1,z202,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z203,z6])],[(0,[z1,z3,z204,z4,z8,z5,z6]),(0,[z1,z3,z4,z205,z8,z5,z6])],[(0,[z1,z3,z4,z8,z5,z206,z6]),(0,[z1,z99,z3,z4,z98,z5,z6]),(0,[z1,z207,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z208]),(0,[z1,z3,z4,z8,z5,z6,z209]),(1,[z1,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z210,z8,z5,z6])],[(0,[z65,z1,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z58,z5,z6]),(0,[z1,z3,z4,z8,z5,z211,z6]),(0,[z159,z1,z212,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z213])]],
   [[(1,[z1,z107,z3,z4,z5,z6]),(0,[z28,z1,z46,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z214]),(0,[z1,z215,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z13,z8,z6,z143])],[],[(0,[z1,z216,z3,z4,z8,z5,z6]),(0,[z1,z217,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z218,z6]),(0,[z1,z3,z4,z219,z8,z5,z6]),(1,[z1,z3,z4,z5,z6,z97])],[(0,[z1,z3,z4,z106,z44,z5,z6]),(0,[z1,z3,z4,z220,z8,z5,z6]),(0,[z1,z3,z4,z8,z221,z5,z6]),(0,[z185,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z222,z8,z5,z6])],[(0,[z74,z1,z2,z3,z4,z5,z6]),(0,[z223,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z224,z6]),(0,[z3,z4,z8,z125,z5,z115,z6]),(0,[z1,z46,z3,z4,z98,z5,z6]),(0,[z1,z3,z4,z8,z225,z5,z6]),(0,[z1,z3,z4,z8,z226,z5,z6]),(0,[z227,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z126,z8,z5,z6]),(0,[z1,z3,z4,z8,z228,z5,z6]),(0,[z1,z3,z4,z161,z8,z5,z6])],[(0,[z1,z76,z3,z4,z19,z5,z6]),(0,[z104,z75,z1,z3,z8,z5,z6]),(0,[z1,z3,z4,z229,z8,z5,z6]),(1,[z1,z3,z4,z157,z5,z6]),(0,[z159,z1,z3,z4,z19,z5,z6]),(0,[z1,z99,z3,z4,z19,z5,z6])],[(0,[z1,z212,z3,z4,z230,z5,z6]),(1,[z3,z4,z8,z5,z203,z6]),(0,[z1,z20,z3,z4,z44,z5,z6])],[(0,[z1,z231,z3,z4,z8,z5,z6]),(0,[z1,z4,z8,z5,z29,z6,z47]),(0,[z112,z1,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z8,z5,z232,z6])]],
   [[(1,[z1,z187,z3,z4,z8,z6]),(0,[z1,z3,z233,z4,z8,z5,z6]),(0,[z163,z1,z3,z10,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z234]),(0,[z1,z11,z194,z3,z4,z8,z6]),(1,[z1,z3,z4,z178,z5,z6])],[(0,[z1,z3,z4,z8,z5,z235,z6]),(0,[z81,z1,z2,z3,z4,z5,z6]),(0,[z1,z116,z3,z4,z8,z21,z6]),(0,[z1,z3,z4,z19,z5,z25,z6]),(0,[z1,z236,z3,z4,z8,z5,z6])],[(0,[z159,z28,z1,z4,z8,z5,z6]),(0,[z1,z3,z4,z23,z5,z6,z24]),(0,[z1,z3,z4,z8,z5,z237,z6]),(0,[z1,z3,z4,z8,z5,z6,z238]),(0,[z1,z239,z3,z4,z8,z5,z6])],[(0,[z1,z46,z3,z4,z19,z5,z6]),(0,[z1,z212,z4,z8,z5,z29,z6]),(0,[z1,z11,z116,z3,z8,z5,z6])],[(0,[z240,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z135,z44,z5,z6]),(0,[z1,z3,z4,z8,z5,z115,z6]),(0,[z1,z3,z4,z8,z241,z5,z6]),(0,[z164,z1,z3,z4,z8,z5,z6]),(0,[z159,z1,z46,z3,z4,z5,z6]),(0,[z1,z46,z242,z3,z4,z5,z6]),(0,[z1,z243,z3,z4,z8,z5,z6]),(0,[z244,z1,z3,z4,z8,z5,z6]),(1,[z1,z245,z3,z4,z5,z6])],[(0,[z1,z3,z4,z162,z98,z5,z6]),(0,[z1,z3,z4,z13,z162,z5,z6]),(1,[z1,z3,z246,z4,z8,z5]),(0,[z1,z3,z4,z19,z5,z29,z6]),(0,[z1,z3,z4,z8,z5,z6,z247]),(0,[z1,z242,z3,z4,z44,z5,z6])],[(0,[z28,z1,z4,z106,z8,z5,z6]),(0,[z1,z3,z4,z19,z162,z5,z6]),(0,[z1,z3,z4,z8,z248,z5,z6]),(0,[z1,z249,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z250,z5,z6]),(0,[z1,z3,z251,z4,z8,z5,z6]),(0,[z1,z45,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z252,z8,z5,z6]),(0,[z1,z212,z3,z4,z8,z5,z29]),(0,[z1,z3,z4,z8,z5,z253,z6])],[(1,[z1,z254,z4,z8,z5,z6])]],
   [[(0,[z1,z3,z4,z8,z87,z5,z6]),(0,[z1,z194,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z44,z5,z21,z6])],[(0,[z1,z3,z4,z106,z8,z5,z6]),(0,[z255,z1,z3,z4,z8,z5,z6]),(0,[z1,z256,z3,z4,z8,z5,z6]),(0,[z1,z257,z3,z4,z8,z5,z6]),(1,[z1,z3,z4,z258,z5,z6]),(0,[z1,z259,z3,z4,z10,z5,z6]),(0,[z1,z3,z4,z8,z260,z5,z6]),(0,[z1,z46,z3,z4,z12,z5,z6]),(0,[z261,z1,z3,z4,z8,z5,z6]),(0,[z1,z11,z3,z4,z44,z5,z6]),(0,[z262,z1,z3,z4,z8,z5,z6]),(1,[z1,z242,z3,z4,z6,z143]),(0,[z1,z3,z4,z8,z263,z5,z6]),(0,[z1,z3,z4,z19,z5,z6,z40])],[(0,[z1,z3,z4,z8,z5,z6,z264]),(0,[z62,z1,z3,z4,z44,z5,z6]),(0,[z1,z46,z46,z3,z4,z5,z6]),(0,[z1,z46,z3,z4,z150,z5,z6]),(0,[z1,z11,z60,z4,z8,z5,z6]),(0,[z265,z1,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z266,z8,z5,z6]),(0,[z1,z3,z4,z267,z8,z5,z6]),(0,[z268,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z269,z44,z5,z6])],[(0,[z75,z1,z3,z4,z270,z5,z6]),(0,[z1,z3,z4,z8,z271,z5,z6]),(1,[z1,z3,z4,z272,z5,z6]),(0,[z1,z273,z3,z4,z8,z5,z6]),(0,[z1,z91,z3,z4,z50,z5,z6]),(0,[z1,z91,z3,z4,z44,z5,z6]),(0,[z1,z274,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z275,z8,z5,z6])],[(0,[z276,z1,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z125,z5,z6]),(1,[z1,z3,z4,z5,z277,z6]),(0,[z1,z3,z278,z4,z8,z5,z6]),(0,[z1,z3,z4,z44,z5,z6,z6])],[(0,[z1,z3,z279,z4,z8,z5,z6]),(0,[z280,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z281,z6]),(0,[z1,z194,z116,z3,z4,z8,z6]),(0,[z1,z3,z4,z8,z282,z5,z6])],[(0,[z28,z1,z3,z4,z44,z5,z6]),(0,[z1,z3,z283,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z284,z5,z6]),(0,[z1,z2,z3,z4,z23,z5,z6]),(0,[z1,z3,z4,z44,z5,z37,z6]),(0,[z1,z3,z4,z8,z5,z285,z6]),(0,[z1,z3,z4,z8,z286,z5,z6]),(0,[z1,z287,z3,z4,z8,z5,z6])]],
   [[(0,[z75,z1,z3,z8,z12,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z288]),(0,[z177,z1,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z5,z6,z289]),(0,[z1,z3,z290,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z291,z6])],[(0,[z292,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z135,z8,z5,z6]),(0,[z154,z3,z77,z4,z8,z5,z6]),(0,[z1,z3,z4,z258,z5,z6,z52]),(0,[z1,z3,z4,z8,z5,z6,z293])],[(0,[z1,z3,z4,z8,z5,z294,z6]),(0,[z1,z11,z3,z4,z178,z5,z6]),(0,[z1,z242,z3,z4,z8,z5,z6])],[(0,[z295,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z150,z5,z6,z143])],[(0,[z1,z3,z4,z296,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z297]),(0,[z1,z3,z4,z298,z8,z5,z6]),(0,[z199,z3,z4,z8,z5,z21,z6]),(0,[z1,z3,z4,z19,z5,z6,z6])],[(0,[z1,z3,z4,z8,z299,z5,z6]),(0,[z1,z22,z46,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z300,z5,z6]),(0,[z1,z301,z3,z4,z8,z5,z6]),(0,[z302,z1,z3,z4,z8,z5,z6]),(0,[z303,z1,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z304,z8,z5,z6]),(0,[z1,z3,z4,z8,z269,z5,z6]),(0,[z1,z3,z305,z4,z8,z5,z6]),(0,[z1,z306,z2,z3,z4,z5,z6]),(0,[z1,z11,z3,z4,z8,z5,z6]),(1,[z1,z3,z31,z8,z5,z25]),(1,[z1,z3,z4,z307,z5,z6])]],
   [[(0,[z62,z1,z3,z4,z8,z5,z6]),(1,[z1,z3,z4,z195,z5,z6])],[(0,[z154,z1,z3,z4,z8,z5,z6]),(0,[z1,z308,z3,z8,z5,z115,z6]),(0,[z1,z46,z309,z3,z4,z5,z6])],[(0,[z1,z11,z254,z4,z8,z5,z6]),(0,[z1,z3,z8,z12,z5,z21,z6])],[(0,[z1,z76,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z8,z5,z310,z6]),(0,[z1,z311,z3,z4,z8,z5,z6]),(0,[z164,z1,z3,z4,z19,z5,z6]),(0,[z1,z2,z3,z4,z150,z5,z6]),(0,[z159,z1,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z8,z312,z5,z6]),(0,[z1,z39,z3,z4,z8,z5,z6])],[(0,[z313,z1,z3,z4,z8,z5,z6]),(0,[z314,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z125,z5,z6]),(0,[z1,z3,z4,z19,z5,z6,z52]),(0,[z1,z22,z194,z4,z8,z5,z6]),(0,[z1,z3,z4,z230,z8,z5,z6]),(0,[z1,z315,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z196,z5,z6]),(0,[z1,z3,z4,z316,z8,z5,z6])],[(0,[z28,z1,z3,z4,z8,z5,z6]),(0,[z317,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z318,z6]),(0,[z1,z3,z4,z8,z5,z319,z6]),(0,[z1,z3,z4,z44,z5,z63,z6]),(0,[z1,z3,z4,z8,z320,z5,z6]),(0,[z1,z3,z4,z8,z5,z321,z6]),(0,[z1,z322,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z23,z5,z6]),(0,[z323,z1,z3,z4,z8,z5,z6]),(0,[z324,z1,z3,z4,z8,z5,z6])],[(0,[z62,z1,z3,z4,z8,z5,z52]),(0,[z1,z3,z8,z5,z25,z6,z53])]],
   [[(0,[z1,z3,z4,z8,z5,z6,z325]),(0,[z1,z3,z4,z8,z5,z6,z326]),(0,[z327,z1,z3,z4,z8,z5,z6]),(0,[z3,z4,z8,z5,z63,z6,z52]),(0,[z1,z328,z3,z4,z8,z5,z6]),(1,[z1,z46,z2,z4,z5,z6]),(0,[z1,z3,z4,z50,z5,z6,z143]),(0,[z1,z3,z4,z44,z5,z6,z143]),(0,[z1,z3,z4,z8,z329,z5,z6])],[(0,[z1,z3,z4,z8,z5,z6,z330]),(0,[z1,z46,z3,z4,z50,z5,z6]),(0,[z1,z46,z3,z4,z44,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z47]),(0,[z331,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z332]),(0,[z1,z3,z333,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z334])],[(0,[z1,z3,z4,z335,z8,z5,z6]),(0,[z336,z1,z3,z4,z8,z5,z6]),(0,[z164,z1,z46,z3,z4,z5,z6]),(0,[z1,z3,z4,z195,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z337])],[(0,[z0,z3,z4,z8,z162,z5,z6]),(0,[z1,z3,z4,z8,z338,z5,z6]),(0,[z1,z3,z4,z8,z5,z37,z6]),(0,[z1,z3,z4,z339,z8,z5,z6])],[(0,[z1,z340,z3,z4,z8,z5,z6]),(0,[z124,z34,z3,z4,z8,z5,z6]),(0,[z124,z1,z3,z4,z8,z113,z6]),(0,[z1,z3,z4,z8,z341,z5,z6])],[(0,[z1,z3,z4,z342,z8,z5,z6]),(1,[z343,z1,z4,z8,z5,z6]),(0,[z163,z1,z46,z3,z4,z5,z6]),(0,[z1,z46,z3,z4,z5,z6,z53]),(1,[z1,z3,z4,z5,z344,z6]),(1,[z1,z3,z4,z5,z345,z6]),(0,[z1,z3,z4,z8,z5,z346,z6]),(0,[z1,z3,z4,z8,z5,z6,z347]),(0,[z1,z3,z4,z19,z113,z5,z6]),(1,[z1,z3,z4,z348,z5,z6])],[(0,[z1,z3,z4,z8,z5,z6,z349]),(0,[z1,z194,z3,z4,z44,z5,z6]),(0,[z1,z3,z350,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z351,z5,z6])],[(0,[z124,z1,z116,z3,z4,z8,z6]),(0,[z1,z3,z4,z352,z8,z5,z6]),(0,[z177,z1,z3,z4,z19,z5,z6]),(0,[z1,z39,z3,z4,z8,z44,z5])]],
   [[(0,[z1,z3,z4,z8,z353,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z354]),(0,[z124,z1,z46,z3,z4,z5,z6]),(1,[z1,z4,z8,z5,z6,z94]),(0,[z1,z46,z3,z4,z5,z29,z6]),(0,[z1,z4,z58,z8,z170,z5,z6]),(0,[z104,z1,z3,z4,z8,z5,z53])],[(0,[z1,z76,z3,z4,z8,z5,z6]),(0,[z0,z1,z46,z3,z4,z5,z6]),(0,[z1,z46,z3,z4,z162,z5,z6]),(0,[z34,z1,z3,z4,z8,z113,z6]),(0,[z1,z3,z4,z10,z19,z5,z6]),(0,[z1,z3,z4,z355,z8,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z90]),(0,[z1,z356,z3,z4,z8,z5,z6]),(0,[z1,z242,z3,z4,z19,z5,z6])],[(0,[z1,z3,z4,z8,z357,z5,z6]),(0,[z358,z1,z3,z4,z8,z5,z6]),(0,[z1,z359,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z360,z8,z5,z6]),(0,[z62,z1,z3,z4,z82,z5,z6]),(0,[z163,z1,z194,z4,z8,z5,z6]),(1,[z200,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z361,z5,z6]),(0,[z295,z1,z3,z4,z19,z5,z6]),(0,[z1,z20,z3,z4,z182,z8,z5])],[(0,[z362,z1,z3,z4,z8,z5,z6]),(0,[z30,z1,z46,z3,z4,z5,z6]),(0,[z363,z1,z3,z4,z8,z5,z6]),(0,[z1,z46,z3,z4,z5,z6,z40]),(0,[z1,z3,z4,z364,z8,z5,z6])],[(0,[z365,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z366,z6]),(0,[z1,z3,z4,z272,z8,z5,z6]),(1,[z1,z3,z4,z8,z5,z367]),(0,[z34,z1,z46,z3,z4,z5,z6]),(0,[z368,z1,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z5,z369,z6]),(0,[z1,z22,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z370,z8,z5,z6]),(0,[z1,z3,z4,z8,z371,z5,z6]),(0,[z1,z20,z3,z4,z348,z5,z6])],[(0,[z1,z2,z3,z4,z106,z5,z6]),(0,[z1,z3,z4,z372,z8,z5,z6]),(0,[z1,z3,z4,z8,z373,z5,z6])],[(0,[z1,z374,z3,z4,z8,z5,z6]),(0,[z62,z1,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z8,z375,z5,z6]),(0,[z1,z11,z3,z4,z8,z21,z6]),(1,[z1,z3,z4,z5,z376,z6])]],
   [[(0,[z74,z1,z4,z8,z5,z29,z6]),(0,[z154,z1,z3,z4,z19,z5,z6]),(0,[z1,z377,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z47]),(0,[z378,z1,z3,z4,z44,z5,z6])],[(0,[z1,z3,z4,z8,z379,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z380])],[(0,[z381,z1,z3,z4,z8,z5,z6]),(0,[z1,z187,z3,z4,z8,z5,z6]),(0,[z30,z3,z4,z43,z8,z5,z6]),(0,[z1,z3,z4,z8,z382,z5,z6]),(0,[z1,z2,z3,z4,z50,z5,z6]),(0,[z1,z2,z3,z4,z44,z5,z6]),(0,[z1,z194,z4,z8,z23,z5,z6]),(0,[z1,z3,z4,z383,z8,z5,z6]),(0,[z1,z39,z3,z4,z19,z5,z6]),(0,[z1,z3,z384,z4,z8,z5,z6])],[(0,[z1,z385,z3,z4,z8,z5,z6]),(0,[z1,z386,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z387,z5,z6])],[(0,[z28,z1,z3,z4,z19,z5,z6]),(0,[z1,z2,z3,z4,z135,z5,z6]),(0,[z164,z1,z3,z4,z193,z5,z6])],[(0,[z74,z1,z4,z58,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z388]),(0,[z389,z1,z3,z4,z8,z5,z6])],[(0,[z1,z390,z3,z4,z8,z5,z6]),(0,[z1,z3,z140,z4,z8,z5,z6]),(0,[z391,z1,z3,z4,z44,z5,z6]),(1,[z1,z3,z4,z8,z113,z90])],[(0,[z154,z1,z46,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z392,z5,z6]),(0,[z1,z3,z4,z44,z5,z393,z6])]],
   [[(0,[z1,z46,z3,z4,z5,z277,z6]),(0,[z200,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z394])],[(1,[z74,z4,z106,z8,z5,z6]),(0,[z1,z395,z3,z4,z8,z5,z6]),(0,[z1,z396,z3,z4,z8,z5,z6]),(0,[z1,z167,z3,z4,z8,z5,z6]),(0,[z1,z397,z3,z4,z8,z5,z6]),(0,[z1,z9,z3,z4,z8,z5,z6]),(0,[z164,z1,z3,z4,z44,z5,z6]),(0,[z398,z1,z3,z4,z8,z5,z6]),(0,[z159,z1,z4,z8,z5,z6,z47]),(0,[z1,z399,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z400,z6]),(0,[z1,z3,z4,z8,z5,z6,z90]),(0,[z1,z3,z4,z8,z401,z5,z6])],[(0,[z1,z3,z4,z402,z8,z5,z6]),(0,[z1,z3,z4,z43,z5,z6,z143]),(1,[z1,z3,z4,z403,z5,z6]),(0,[z164,z1,z3,z4,z403,z5,z6])],[(0,[z1,z3,z4,z19,z5,z115,z6]),(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z46,z404,z3,z4,z5,z6]),(1,[z177,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z405,z5,z6]),(0,[z1,z22,z3,z4,z8,z5,z6]),(0,[z1,z36,z3,z4,z8,z5,z6]),(0,[z1,z3,z31,z4,z19,z5,z6])],[(0,[z1,z2,z76,z3,z4,z5,z6]),(0,[z1,z46,z3,z4,z43,z5,z6]),(0,[z102,z1,z3,z4,z10,z8,z5]),(0,[z163,z1,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z8,z5,z369,z6]),(0,[z1,z3,z4,z8,z5,z406,z6]),(0,[z407,z1,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z182,z8,z5,z52]),(0,[z1,z46,z212,z3,z4,z5,z6]),(0,[z1,z3,z4,z408,z8,z5,z6]),(0,[z409,z1,z3,z4,z8,z5,z6]),(0,[z1,z410,z3,z4,z8,z5,z6]),(1,[z1,z84,z3,z4,z5,z6]),(0,[z1,z3,z4,z182,z8,z113,z5])],[(0,[z411,z1,z3,z4,z8,z5,z6]),(0,[z3,z4,z43,z8,z162,z5,z6]),(0,[z1,z22,z4,z8,z5,z37,z6]),(0,[z378,z1,z3,z4,z8,z5,z6]),(0,[z1,z20,z3,z4,z182,z8,z6])],[(0,[z1,z412,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z413,z5,z6]),(0,[z124,z1,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z13,z8,z150,z6]),(0,[z1,z3,z4,z414,z44,z5,z6])]],
   [[(0,[z1,z3,z415,z4,z8,z5,z6]),(1,[z0,z3,z4,z162,z5,z6]),(0,[z0,z1,z3,z4,z44,z5,z6]),(1,[z3,z140,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z8,z5,z6]),(1,[z1,z212,z4,z8,z5,z29]),(0,[z1,z3,z4,z8,z5,z416,z6])],[(0,[z1,z3,z417,z4,z8,z5,z6]),(0,[z418,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z105,z5,z6])],[(0,[z1,z3,z4,z419,z8,z5,z6]),(0,[z1,z420,z3,z4,z8,z5,z6]),(0,[z34,z1,z3,z4,z413,z5,z6]),(0,[z421,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z210,z5,z6])],[(1,[z28,z76,z4,z8,z5,z6]),(0,[z75,z1,z3,z4,z8,z5,z6]),(0,[z30,z1,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z8,z5,z422,z6]),(0,[z1,z3,z4,z8,z5,z423,z6]),(0,[z424,z1,z3,z4,z8,z5,z6]),(0,[z1,z273,z2,z3,z4,z5,z6]),(0,[z1,z20,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z425,z5,z6]),(0,[z1,z242,z3,z4,z8,z6,z143])],[(0,[z154,z1,z3,z8,z5,z25,z6]),(0,[z34,z1,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z94]),(0,[z1,z3,z4,z8,z5,z426,z6]),(0,[z163,z164,z1,z3,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z427,z6]),(0,[z391,z1,z3,z4,z8,z5,z6])],[(0,[z1,z46,z3,z4,z5,z428,z6]),(0,[z1,z3,z4,z429,z8,z5,z6]),(0,[z1,z3,z4,z430,z8,z5,z6])],[(0,[z1,z3,z4,z8,z5,z6,z431]),(1,[z159,z1,z4,z8,z5,z47])],[(0,[z1,z3,z4,z10,z44,z5,z6]),(0,[z1,z432,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z433,z5,z6])]],
   [[(0,[z1,z3,z4,z8,z5,z434,z6]),(0,[z1,z3,z4,z8,z5,z6,z435]),(0,[z1,z3,z4,z436,z8,z5,z6]),(0,[z437,z1,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z383,z19,z5,z6]),(0,[z1,z438,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z113,z5,z90])],[(0,[z1,z3,z4,z8,z439,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z367]),(0,[z163,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z440]),(0,[z1,z3,z4,z8,z414,z5,z6]),(0,[z441,z1,z3,z4,z8,z5,z6]),(0,[z104,z1,z3,z4,z19,z8,z5])],[(0,[z34,z3,z77,z4,z8,z5,z6]),(0,[z1,z3,z4,z44,z125,z5,z6]),(0,[z1,z3,z4,z352,z8,z6,z52]),(0,[z1,z3,z4,z442,z8,z98,z5]),(0,[z1,z254,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z443,z8,z5,z6]),(0,[z1,z3,z4,z444,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z393,z6])],[(0,[z1,z3,z4,z445,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z169]),(0,[z1,z4,z8,z23,z5,z37,z6]),(0,[z1,z3,z4,z44,z5,z446,z6])],[(0,[z1,z3,z4,z447,z8,z5,z6]),(0,[z1,z448,z3,z4,z8,z5,z6]),(0,[z124,z1,z3,z4,z8,z5,z6]),(0,[z62,z1,z3,z4,z8,z5,z63]),(1,[z102,z1,z3,z4,z8,z5]),(0,[z163,z1,z4,z8,z5,z37,z6]),(0,[z449,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z44,z23,z5,z6]),(0,[z1,z3,z4,z182,z19,z5,z6]),(0,[z450,z1,z3,z4,z44,z5,z6])],[(0,[z154,z1,z3,z4,z44,z5,z6]),(0,[z0,z1,z3,z4,z8,z5,z6]),(0,[z1,z11,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z451])],[(0,[z1,z3,z4,z8,z8,z5,z6]),(0,[z452,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z453,z4,z8,z5,z6]),(0,[z62,z3,z4,z8,z5,z63,z6]),(0,[z1,z46,z3,z4,z170,z5,z6]),(0,[z1,z3,z4,z454,z8,z5,z6]),(0,[z1,z455,z3,z4,z8,z5,z6]),(0,[z1,z3,z31,z8,z5,z25,z6]),(1,[z1,z3,z31,z4,z19,z5])]],
   [[(0,[z30,z0,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z157,z8,z5,z6]),(0,[z1,z9,z3,z4,z19,z5,z6]),(0,[z1,z46,z194,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z98,z5,z6]),(0,[z1,z39,z3,z4,z44,z5,z6]),(0,[z456,z1,z3,z4,z8,z5,z6])],[(0,[z457,z1,z3,z4,z8,z5,z6]),(0,[z30,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z51]),(1,[z1,z3,z4,z8,z458,z6]),(0,[z1,z3,z4,z170,z44,z5,z6]),(0,[z1,z91,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z459]),(0,[z1,z3,z4,z460,z8,z5,z6]),(0,[z1,z11,z3,z8,z5,z21,z6]),(0,[z1,z3,z4,z8,z461,z5,z6])],[(0,[z34,z1,z3,z4,z8,z5,z6]),(0,[z1,z22,z3,z4,z19,z5,z6]),(1,[z1,z91,z3,z98,z5,z6]),(1,[z1,z3,z4,z316,z5,z6])],[(0,[z1,z194,z3,z4,z8,z37,z6]),(0,[z1,z3,z4,z19,z5,z21,z6])],[(0,[z1,z3,z4,z8,z258,z5,z6]),(0,[z462,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z408,z19,z5,z6])],[(0,[z463,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z10,z8,z5,z6]),(0,[z1,z404,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z23,z5,z6]),(0,[z1,z212,z3,z4,z8,z5,z6]),(1,[z1,z3,z4,z148,z5,z6]),(0,[z464,z1,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z5,z6,z465]),(0,[z1,z3,z4,z19,z122,z5,z6])],[(0,[z1,z3,z4,z466,z8,z5,z6]),(0,[z1,z2,z3,z4,z19,z5,z6])]],
   [[(0,[z163,z1,z9,z4,z8,z5,z6]),(0,[z1,z22,z116,z3,z4,z8,z6]),(0,[z1,z3,z4,z8,z5,z6,z24]),(0,[z1,z3,z4,z44,z12,z5,z6]),(1,[z104,z1,z3,z4,z19,z5]),(0,[z1,z3,z31,z4,z8,z5,z25]),(0,[z1,z3,z4,z8,z5,z6,z67]),(0,[z1,z3,z4,z467,z8,z5,z6])],[(0,[z104,z1,z46,z3,z4,z5,z6]),(0,[z1,z3,z31,z4,z44,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z468])],[(0,[z1,z3,z4,z469,z8,z5,z6]),(0,[z75,z1,z3,z4,z19,z5,z6]),(0,[z1,z470,z3,z4,z8,z5,z6]),(0,[z83,z1,z3,z4,z8,z5,z6]),(0,[z1,z46,z3,z4,z471,z5,z6]),(0,[z1,z3,z4,z8,z472,z5,z6]),(0,[z1,z3,z4,z19,z5,z37,z6]),(0,[z1,z3,z4,z8,z5,z6,z473]),(0,[z1,z20,z3,z4,z316,z5,z6])],[(0,[z450,z1,z3,z4,z8,z5,z6]),(0,[z343,z1,z3,z4,z8,z5,z6]),(0,[z1,z259,z3,z4,z8,z5,z6]),(0,[z1,z146,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z474,z8,z5,z6]),(0,[z1,z3,z475,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z476,z6])],[(0,[z477,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z478]),(1,[z1,z3,z4,z8,z5,z181]),(0,[z1,z3,z4,z8,z5,z479,z6]),(0,[z1,z46,z99,z3,z4,z5,z6]),(1,[z1,z92,z3,z4,z5,z6])],[(0,[z480,z1,z3,z4,z8,z5,z6]),(0,[z74,z1,z46,z3,z4,z5,z6]),(0,[z75,z34,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z12,z5,z6]),(0,[z1,z3,z4,z481,z8,z5,z6]),(0,[z1,z3,z4,z8,z482,z5,z6]),(0,[z1,z3,z4,z483,z8,z5,z6])],[(0,[z1,z3,z4,z270,z8,z5,z6]),(0,[z30,z1,z3,z4,z43,z5,z6])],[(0,[z1,z3,z4,z44,z5,z6,z47]),(0,[z1,z3,z4,z8,z98,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z484])]],
   [[(0,[z1,z3,z4,z8,z5,z6,z485]),(0,[z1,z420,z46,z3,z4,z5,z6]),(0,[z159,z1,z2,z3,z4,z5,z6]),(0,[z1,z99,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z59,z8,z5,z6]),(0,[z1,z486,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z8,z5,z446,z6]),(0,[z1,z3,z4,z307,z5,z6,z90])],[(0,[z75,z1,z46,z3,z4,z5,z6]),(0,[z163,z1,z3,z4,z19,z5,z6]),(0,[z487,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z488])],[(0,[z489,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z490,z8,z5,z6]),(0,[z81,z1,z46,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z82,z5,z6]),(0,[z1,z3,z4,z491,z8,z5,z6]),(0,[z1,z3,z4,z492,z8,z5,z6]),(0,[z112,z1,z2,z3,z4,z5,z6]),(0,[z1,z493,z3,z4,z8,z5,z6]),(0,[z1,z494,z3,z4,z8,z5,z6])],[(0,[z343,z1,z4,z8,z5,z6,z52]),(0,[z1,z4,z10,z8,z5,z37,z6]),(0,[z1,z3,z4,z8,z5,z495,z6]),(0,[z1,z3,z4,z496,z8,z5,z6]),(0,[z1,z497,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z5,z6,z498]),(0,[z3,z77,z4,z135,z8,z5,z6]),(0,[z124,z1,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z150,z44,z5,z6])],[(0,[z0,z1,z3,z4,z19,z5,z6]),(0,[z124,z1,z3,z4,z8,z125,z6]),(1,[z363,z1,z3,z8,z5,z6]),(0,[z499,z1,z3,z4,z8,z5,z6])],[(0,[z136,z1,z3,z4,z8,z5,z6]),(0,[z1,z386,z3,z4,z10,z8,z6]),(0,[z1,z3,z4,z8,z500,z5,z6]),(0,[z1,z46,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z501]),(0,[z1,z3,z4,z8,z113,z6,z90]),(0,[z1,z502,z3,z4,z8,z5,z6])],[(1,[z30,z3,z4,z43,z5,z6]),(0,[z503,z1,z3,z4,z8,z5,z6]),(0,[z1,z46,z3,z4,z5,z25,z6]),(0,[z1,z245,z3,z4,z8,z5,z6]),(0,[z1,z3,z31,z4,z8,z5,z6]),(0,[z104,z1,z3,z8,z5,z6,z53]),(0,[z504,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z384,z4,z44,z5,z6]),(0,[z1,z20,z3,z4,z8,z5,z90])]],
   [[(0,[z1,z505,z3,z4,z8,z5,z6]),(0,[z30,z1,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z8,z458,z5,z6]),(0,[z1,z3,z4,z19,z5,z63,z6]),(0,[z1,z3,z4,z8,z5,z6,z506]),(0,[z1,z11,z3,z4,z148,z5,z6]),(0,[z1,z507,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z44,z5,z6,z90])],[(0,[z34,z1,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z8,z5,z508,z6]),(0,[z1,z194,z4,z10,z8,z5,z6]),(0,[z159,z1,z3,z31,z4,z8,z5]),(0,[z1,z3,z4,z8,z5,z6,z509]),(0,[z1,z3,z510,z4,z8,z5,z6])],[(0,[z511,z1,z3,z4,z8,z5,z6]),(1,[z1,z36,z3,z4,z5,z6]),(1,[z1,z3,z4,z230,z5,z6]),(0,[z1,z3,z4,z8,z512,z5,z6])],[(0,[z74,z1,z4,z106,z8,z5,z6]),(0,[z1,z46,z3,z77,z4,z5,z6]),(0,[z1,z3,z4,z182,z8,z5,z63]),(1,[z1,z386,z3,z4,z8,z6]),(0,[z1,z3,z4,z403,z8,z5,z6]),(0,[z513,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z5,z6,z143]),(0,[z1,z514,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z182,z44,z5,z6])],[(0,[z1,z212,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z8,z12,z5,z6]),(0,[z1,z3,z4,z263,z44,z5,z6])],[(1,[z1,z515,z3,z4,z8,z6]),(0,[z1,z198,z2,z3,z4,z5,z6]),(0,[z516,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z150,z5,z6])],[(0,[z75,z1,z3,z4,z179,z5,z6]),(0,[z75,z1,z3,z8,z5,z25,z6]),(0,[z3,z77,z4,z8,z125,z5,z6]),(0,[z1,z3,z4,z517,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z518]),(0,[z1,z9,z3,z4,z44,z5,z6]),(0,[z1,z519,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z392,z5,z6]),(0,[z1,z486,z3,z4,z8,z5,z6]),(0,[z1,z3,z520,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z521,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z522]),(0,[z34,z1,z116,z3,z4,z8,z6]),(0,[z164,z1,z9,z3,z8,z5,z6]),(0,[z1,z46,z3,z3,z4,z5,z6]),(0,[z523,z1,z3,z4,z8,z5,z6]),(0,[z104,z1,z3,z4,z8,z5,z25])]],
   [[(0,[z398,z1,z2,z3,z4,z5,z6]),(0,[z104,z1,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z44,z44,z5,z6])],[(0,[z1,z3,z4,z8,z524,z5,z6]),(1,[z1,z167,z4,z8,z5,z6]),(0,[z1,z515,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z471,z8,z5,z6]),(0,[z1,z525,z3,z4,z8,z5,z6]),(0,[z1,z526,z3,z4,z8,z5,z6])],[(0,[z154,z1,z3,z77,z8,z5,z6]),(0,[z154,z1,z11,z3,z8,z5,z6]),(0,[z363,z1,z3,z8,z5,z6,z52]),(0,[z1,z3,z4,z8,z5,z6,z527]),(0,[z1,z3,z4,z8,z5,z528,z6]),(0,[z159,z104,z1,z3,z4,z8,z5]),(1,[z1,z3,z4,z126,z5,z6])],[(0,[z1,z529,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z530]),(0,[z531,z1,z3,z4,z8,z5,z6]),(0,[z1,z116,z3,z8,z12,z5,z6])],[(0,[z74,z1,z3,z4,z44,z5,z6]),(0,[z1,z3,z4,z532,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z52,z90]),(0,[z55,z1,z3,z4,z8,z5,z6]),(1,[z1,z194,z4,z8,z23,z6]),(0,[z200,z159,z1,z3,z4,z5,z6]),(0,[z1,z533,z3,z4,z8,z5,z6])],[(0,[z28,z1,z46,z4,z8,z5,z6]),(0,[z1,z534,z3,z4,z8,z5,z6]),(1,[z1,z11,z3,z8,z21,z6])],[(0,[z1,z3,z4,z535,z8,z5,z6]),(0,[z1,z46,z3,z4,z5,z21,z6]),(0,[z1,z536,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z44,z433,z5,z6])],[(0,[z1,z3,z4,z8,z537,z5,z6]),(0,[z1,z3,z4,z538,z8,z5,z6]),(0,[z1,z46,z3,z31,z4,z5,z6]),(0,[z1,z2,z3,z4,z16,z5,z6]),(0,[z1,z3,z4,z8,z539,z5,z6]),(0,[z1,z3,z4,z8,z540,z5,z6]),(0,[z541,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z542])]],
   [[(0,[z1,z543,z3,z4,z8,z5,z6]),(0,[z75,z1,z3,z4,z44,z5,z6]),(1,[z1,z396,z3,z4,z8,z6]),(0,[z1,z2,z3,z4,z5,z25,z6]),(0,[z1,z3,z4,z8,z175,z5,z6]),(0,[z1,z3,z50,z8,z98,z5,z6]),(1,[z199,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z5,z6,z544]),(0,[z1,z3,z4,z8,z545,z5,z6]),(0,[z81,z1,z3,z4,z44,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z53]),(0,[z1,z546,z3,z4,z8,z5,z6]),(0,[z1,z547,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z182,z8,z5,z6])],[(1,[z1,z3,z4,z87,z5,z6]),(0,[z1,z3,z4,z8,z179,z5,z6]),(0,[z1,z548,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z8,z5,z40])],[(0,[z74,z3,z77,z4,z8,z5,z6]),(1,[z1,z259,z3,z4,z5,z6]),(0,[z159,z1,z3,z4,z8,z5,z47])],[(0,[z164,z1,z4,z10,z8,z5,z6]),(0,[z1,z549,z3,z4,z8,z5,z6]),(1,[z1,z46,z4,z170,z5,z6]),(0,[z1,z2,z3,z4,z5,z29,z6]),(0,[z1,z550,z3,z4,z8,z5,z6])],[(0,[z1,z2,z3,z4,z162,z5,z6]),(0,[z1,z3,z4,z8,z551,z5,z6]),(0,[z552,z1,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z5,z6,z553]),(0,[z164,z1,z2,z3,z4,z5,z6]),(0,[z1,z243,z2,z3,z4,z5,z6]),(0,[z1,z212,z3,z4,z175,z5,z6]),(0,[z1,z3,z4,z50,z8,z5,z6]),(0,[z104,z1,z3,z4,z8,z5,z6]),(0,[z1,z554,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z5,z6,z555]),(0,[z124,z1,z3,z4,z182,z8,z6]),(0,[z1,z3,z4,z8,z193,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z40]),(0,[z1,z3,z4,z19,z58,z5,z6]),(0,[z1,z556,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z557])],[],[(0,[z74,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z558,z6]),(0,[z1,z46,z3,z4,z5,z6,z52]),(0,[z1,z22,z11,z3,z4,z8,z6]),(0,[z559,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z425,z8,z5,z6]),(0,[z513,z1,z3,z4,z19,z5,z6])],[(0,[z1,z3,z4,z560,z8,z5,z6]),(1,[z1,z3,z4,z419,z5,z6]),(1,[z1,z3,z4,z5,z291,z6]),(0,[z1,z3,z4,z171,z8,z5,z6]),(0,[z177,z159,z1,z3,z4,z5,z6]),(0,[z561,z1,z3,z4,z8,z5,z6]),(0,[z1,z562,z3,z4,z8,z5,z6]),(0,[z563,z1,z3,z4,z8,z5,z6]),(1,[z1,z39,z3,z4,z44,z5])],[(0,[z1,z3,z4,z8,z5,z564,z6]),(0,[z34,z1,z3,z4,z182,z8,z6]),(1,[z81,z3,z4,z8,z5,z52]),(0,[z1,z46,z116,z3,z4,z5,z6]),(0,[z104,z1,z212,z3,z4,z8,z5]),(0,[z1,z3,z4,z8,z565,z5,z6]),(0,[z1,z3,z566,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z44,z5,z6]),(0,[z1,z3,z4,z8,z567,z5,z6])],[(0,[z1,z568,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z569]),(0,[z570,z1,z3,z4,z8,z5,z6]),(0,[z1,z571,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z572]),(0,[z573,z1,z3,z4,z8,z5,z6])],[(1,[z75,z3,z135,z8,z5,z6]),(0,[z1,z3,z4,z574,z8,z5,z6]),(0,[z1,z575,z46,z3,z4,z5,z6])],[(0,[z81,z1,z3,z4,z8,z5,z6])]],
   [[(0,[z159,z74,z1,z4,z8,z5,z6]),(0,[z1,z3,z8,z14,z5,z115,z6]),(0,[z1,z3,z4,z8,z5,z6,z97]),(0,[z1,z3,z4,z8,z5,z6,z53])],[(0,[z75,z154,z3,z4,z8,z5,z6]),(0,[z576,z1,z3,z4,z8,z5,z6]),(0,[z577,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z578,z5,z6]),(0,[z1,z3,z4,z8,z579,z5,z6]),(1,[z1,z3,z4,z19,z5,z40])],[(1,[z1,z3,z4,z270,z5,z6]),(0,[z1,z3,z4,z8,z580,z5,z6]),(0,[z1,z212,z3,z4,z44,z5,z6]),(0,[z1,z242,z3,z4,z8,z150,z6]),(0,[z1,z3,z4,z44,z5,z476,z6]),(1,[z1,z3,z4,z161,z5,z6])],[(0,[z74,z28,z3,z4,z8,z5,z6]),(0,[z0,z1,z3,z4,z162,z5,z6]),(0,[z1,z581,z3,z4,z8,z5,z6]),(0,[z1,z46,z3,z4,z5,z63,z6]),(0,[z582,z1,z3,z4,z8,z5,z6]),(0,[z1,z46,z3,z4,z113,z5,z6]),(0,[z1,z3,z4,z8,z5,z29,z6]),(0,[z583,z1,z3,z4,z8,z5,z6])],[(0,[z154,z1,z3,z135,z8,z5,z6]),(0,[z1,z3,z4,z8,z162,z5,z6]),(0,[z1,z3,z4,z584,z8,z5,z6]),(0,[z1,z3,z4,z8,z458,z6,z52]),(0,[z1,z3,z4,z8,z5,z63,z90]),(0,[z1,z3,z4,z8,z585,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z586]),(0,[z1,z3,z4,z587,z5,z6,z53]),(0,[z1,z588,z3,z4,z8,z5,z6])],[(0,[z589,z1,z3,z4,z8,z5,z6]),(0,[z1,z242,z2,z3,z4,z5,z6])],[(0,[z1,z590,z3,z4,z8,z5,z6]),(0,[z591,z1,z3,z4,z8,z5,z6]),(0,[z30,z1,z3,z4,z162,z5,z6]),(0,[z81,z1,z3,z4,z8,z5,z52]),(0,[z1,z46,z3,z4,z5,z6,z143]),(0,[z1,z3,z4,z8,z592,z5,z6]),(1,[z1,z3,z4,z196,z5,z6])],[(0,[z28,z76,z3,z4,z8,z5,z6]),(0,[z1,z593,z3,z4,z8,z5,z6]),(0,[z1,z3,z594,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z595]),(0,[z1,z3,z4,z8,z5,z6,z40])]],
   [[(0,[z1,z2,z3,z4,z43,z5,z6]),(0,[z124,z1,z3,z4,z8,z115,z6]),(0,[z1,z3,z4,z58,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z596]),(0,[z1,z3,z4,z597,z8,z5,z6])],[(0,[z74,z3,z4,z106,z8,z5,z6]),(0,[z1,z2,z212,z3,z4,z5,z6]),(1,[z1,z22,z4,z8,z37,z6]),(0,[z598,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z599,z4,z8,z5,z6])],[(0,[z62,z1,z2,z3,z4,z5,z6]),(0,[z600,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z98,z5,z6,z143]),(0,[z1,z3,z4,z8,z601,z5,z6]),(0,[z1,z3,z4,z19,z8,z44,z5])],[(1,[z28,z1,z46,z4,z5,z6]),(0,[z1,z602,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z603,z5,z6]),(0,[z154,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z52]),(0,[z1,z604,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z5,z605,z6]),(0,[z124,z1,z11,z3,z4,z8,z6])],[(0,[z606,z1,z3,z4,z8,z5,z6]),(0,[z34,z1,z3,z4,z8,z115,z6]),(0,[z1,z2,z116,z3,z4,z5,z6]),(0,[z1,z39,z2,z3,z4,z5,z6]),(0,[z1,z212,z3,z31,z4,z8,z5]),(0,[z104,z1,z3,z4,z19,z5,z6])],[(0,[z28,z1,z76,z4,z8,z5,z6]),(0,[z607,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z125,z5,z6]),(0,[z608,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z587,z8,z5,z6])],[(0,[z28,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z162,z5,z6,z143]),(0,[z159,z1,z3,z4,z8,z5,z29])]],
   [[(0,[z609,z1,z3,z4,z8,z5,z6]),(0,[z1,z46,z3,z4,z13,z5,z6]),(0,[z1,z3,z4,z8,z5,z610,z6]),(0,[z1,z611,z3,z4,z8,z5,z6]),(0,[z1,z3,z612,z4,z8,z5,z6])],[(0,[z74,z1,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z8,z5,z613,z6]),(0,[z1,z3,z4,z8,z5,z614,z6]),(0,[z34,z1,z11,z3,z4,z8,z6]),(0,[z1,z615,z3,z4,z8,z5,z6]),(0,[z1,z46,z3,z4,z182,z5,z6]),(1,[z1,z3,z4,z587,z5,z6]),(0,[z1,z3,z4,z616,z19,z5,z6])],[(0,[z1,z46,z3,z4,z10,z5,z6]),(0,[z1,z328,z2,z3,z4,z5,z6]),(0,[z1,z116,z3,z4,z8,z12,z6]),(0,[z1,z3,z4,z19,z329,z5,z6])],[(0,[z617,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z277,z6]),(0,[z331,z1,z2,z3,z4,z5,z6])],[(0,[z28,z1,z3,z4,z419,z5,z6]),(0,[z75,z1,z3,z77,z8,z5,z6]),(0,[z75,z1,z11,z3,z8,z5,z6]),(0,[z1,z3,z4,z8,z618,z5,z6]),(1,[z1,z3,z4,z7,z5,z6]),(0,[z1,z2,z3,z4,z113,z5,z6]),(0,[z1,z619,z3,z4,z8,z5,z6]),(0,[z1,z3,z620,z4,z8,z5,z6])],[(0,[z34,z1,z3,z4,z272,z5,z6]),(0,[z1,z306,z3,z4,z8,z5,z6]),(0,[z1,z22,z3,z4,z8,z37,z6]),(0,[z1,z3,z4,z621,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z622,z6])],[(0,[z75,z3,z4,z135,z8,z5,z6]),(0,[z0,z1,z3,z4,z43,z5,z6]),(0,[z81,z1,z3,z4,z19,z5,z6]),(0,[z1,z623,z3,z4,z8,z5,z6]),(0,[z1,z39,z3,z31,z4,z8,z5])],[(0,[z1,z100,z3,z4,z106,z5,z6]),(0,[z1,z3,z4,z4,z8,z5,z6]),(0,[z34,z3,z4,z8,z5,z115,z6]),(0,[z1,z3,z4,z8,z624,z5,z6]),(0,[z625,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z626,z8,z5,z6])]],
   [[(0,[z1,z3,z4,z8,z627,z5,z6]),(0,[z1,z4,z69,z8,z162,z5,z6]),(0,[z1,z3,z4,z8,z5,z628,z6]),(0,[z1,z3,z246,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z629]),(0,[z1,z630,z3,z4,z8,z5,z6]),(0,[z104,z1,z3,z31,z8,z5,z6])],[(0,[z1,z3,z4,z631,z8,z5,z6]),(0,[z1,z46,z3,z4,z5,z115,z6]),(0,[z1,z632,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z5,z344,z37,z6]),(1,[z1,z3,z4,z19,z44,z5]),(0,[z1,z92,z3,z4,z8,z5,z6]),(0,[z1,z633,z3,z4,z8,z5,z6])],[(0,[z1,z3,z77,z4,z44,z5,z6]),(0,[z583,z1,z3,z4,z19,z5,z6])],[(0,[z634,z1,z3,z4,z8,z5,z6]),(0,[z635,z1,z3,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z170,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z636]),(0,[z637,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z638,z8,z5,z6]),(0,[z1,z245,z3,z4,z5,z29,z6]),(0,[z1,z3,z4,z19,z12,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z639]),(0,[z1,z3,z4,z13,z150,z5,z6])],[(0,[z1,z3,z4,z8,z640,z5,z6]),(0,[z1,z641,z3,z4,z8,z5,z6]),(0,[z1,z515,z3,z4,z10,z8,z6]),(0,[z1,z2,z194,z3,z4,z5,z6]),(0,[z1,z3,z4,z19,z150,z5,z6])],[(0,[z1,z3,z4,z8,z307,z5,z6])],[(0,[z1,z3,z31,z4,z425,z5,z6])],[(0,[z1,z642,z3,z4,z8,z5,z6]),(0,[z1,z643,z3,z4,z8,z5,z6]),(0,[z1,z212,z3,z4,z8,z5,z47]),(0,[z644,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z645,z6])]],
   [[(0,[z75,z3,z4,z8,z125,z5,z6]),(0,[z1,z3,z4,z43,z98,z5,z6]),(0,[z1,z3,z4,z8,z5,z428,z6]),(0,[z1,z3,z4,z8,z5,z646,z6]),(0,[z1,z84,z3,z4,z19,z5,z6]),(0,[z1,z3,z599,z4,z19,z5,z6])],[(0,[z1,z3,z4,z8,z5,z647,z6]),(0,[z1,z648,z3,z4,z8,z5,z6])],[(0,[z1,z309,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z5,z6,z47])],[(0,[z1,z575,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z649,z5,z6])],[(0,[z1,z3,z650,z4,z8,z5,z6]),(0,[z651,z1,z3,z4,z8,z5,z6]),(0,[z1,z652,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z653,z8,z5,z6]),(0,[z654,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z655,z4,z8,z5,z6])],[(0,[z34,z1,z3,z4,z8,z125,z6]),(0,[z1,z3,z4,z8,z5,z6,z656])],[(0,[z104,z154,z1,z3,z8,z5,z6]),(0,[z1,z46,z11,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z657])],[(0,[z1,z3,z4,z8,z5,z181,z6]),(0,[z1,z3,z4,z8,z5,z658,z6]),(0,[z1,z3,z4,z659,z8,z5,z6]),(0,[z1,z3,z4,z660,z8,z5,z6])]],
   [[(0,[z661,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z77,z4,z8,z5,z6])],[(0,[z1,z3,z662,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z663,z6]),(1,[z1,z3,z4,z413,z5,z6]),(0,[z664,z1,z3,z4,z8,z5,z6]),(1,[z1,z3,z4,z352,z8,z6]),(0,[z1,z9,z4,z10,z8,z5,z6]),(0,[z1,z665,z3,z4,z8,z5,z6])],[(0,[z1,z396,z3,z4,z135,z8,z6]),(0,[z1,z3,z4,z666,z8,z5,z6]),(0,[z1,z2,z3,z4,z5,z115,z6]),(0,[z124,z3,z4,z8,z125,z5,z6]),(0,[z1,z3,z4,z8,z170,z5,z6]),(1,[z1,z2,z4,z58,z5,z6]),(0,[z1,z3,z667,z4,z8,z5,z6]),(0,[z1,z668,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z5,z669,z6]),(0,[z670,z1,z3,z4,z8,z5,z6]),(0,[z1,z671,z3,z4,z8,z5,z6]),(0,[z96,z1,z46,z3,z4,z5,z6]),(0,[z1,z46,z3,z4,z300,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z672]),(0,[z1,z3,z4,z8,z5,z344,z6]),(0,[z1,z3,z4,z8,z5,z345,z6]),(0,[z1,z3,z4,z8,z5,z6,z673]),(0,[z1,z3,z4,z50,z44,z5,z6]),(0,[z26,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z19,z5,z6,z90]),(0,[z1,z3,z4,z8,z348,z5,z6])],[(0,[z1,z3,z4,z8,z674,z5,z6]),(0,[z1,z308,z3,z4,z8,z5,z6]),(0,[z1,z45,z3,z4,z10,z5,z6]),(1,[z1,z60,z4,z8,z5,z6])],[(0,[z75,z76,z3,z4,z8,z5,z6]),(0,[z81,z3,z4,z8,z5,z6,z52]),(0,[z1,z22,z2,z3,z4,z5,z6]),(0,[z104,z1,z2,z3,z4,z5,z6]),(0,[z1,z242,z3,z4,z5,z6,z143]),(0,[z1,z675,z3,z4,z8,z5,z6])],[(0,[z75,z1,z3,z135,z8,z5,z6]),(1,[z1,z3,z8,z5,z6,z51]),(0,[z1,z3,z4,z8,z5,z676,z6]),(0,[z3,z4,z8,z5,z203,z21,z6]),(0,[z1,z3,z4,z44,z5,z25,z6])],[(0,[z1,z1,z3,z4,z8,z5,z6]),(1,[z1,z4,z69,z8,z5,z6]),(0,[z1,z3,z4,z44,z5,z6,z53])]],
   [[(0,[z74,z1,z76,z4,z8,z5,z6])],[(0,[z1,z3,z4,z677,z8,z5,z6]),(0,[z1,z46,z3,z4,z125,z5,z6]),(0,[z617,z1,z46,z3,z4,z5,z6]),(0,[z678,z1,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z679,z5,z6]),(0,[z1,z3,z4,z8,z5,z680,z6]),(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z44,z5,z29,z6]),(1,[z1,z3,z4,z442,z8,z5]),(1,[z1,z99,z3,z50,z5,z6]),(0,[z1,z3,z4,z13,z50,z5,z6]),(0,[z681,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z13,z44,z5,z6])],[(0,[z1,z3,z4,z50,z162,z5,z6]),(0,[z1,z3,z4,z8,z682,z5,z6]),(0,[z1,z3,z4,z8,z683,z5,z6]),(0,[z1,z46,z3,z4,z23,z5,z6]),(0,[z1,z3,z4,z19,z50,z5,z6]),(0,[z1,z3,z4,z19,z44,z5,z6])],[(0,[z81,z1,z3,z4,z8,z5,z63]),(0,[z1,z46,z20,z3,z4,z5,z6]),(1,[z1,z20,z3,z4,z182,z8])],[(0,[z75,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z684,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z685,z5,z6]),(0,[z1,z686,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z442,z8,z5,z6]),(0,[z1,z116,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z8,z5,z376,z6])],[(0,[z1,z3,z687,z4,z8,z5,z6]),(0,[z34,z1,z3,z4,z8,z5,z367]),(0,[z1,z145,z46,z3,z4,z5,z6]),(0,[z200,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z44,z5,z6,z40])],[(0,[z1,z3,z688,z4,z8,z5,z6]),(0,[z1,z2,z3,z77,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z291,z6]),(0,[z1,z3,z4,z19,z5,z6,z53]),(0,[z1,z242,z3,z4,z13,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z689])]],
   [[(0,[z1,z46,z9,z3,z4,z5,z6]),(1,[z55,z3,z4,z8,z5,z6]),(0,[z1,z3,z246,z4,z10,z8,z5]),(0,[z1,z3,z4,z690,z8,z5,z6]),(0,[z1,z46,z3,z4,z5,z37,z6]),(0,[z1,z3,z4,z8,z5,z691,z6]),(0,[z1,z692,z3,z4,z8,z5,z6])],[(1,[z1,z3,z4,z8,z5,z6]),(0,[z132,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z5,z6]),(0,[z1,z46,z4,z8,z170,z5,z6]),(0,[z693,z1,z3,z4,z8,z5,z6])],[(0,[z694,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z672]),(0,[z1,z3,z4,z5,z376,z6,z53]),(0,[z1,z3,z4,z695,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z696,z6])],[(0,[z112,z1,z46,z3,z4,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z194,z3,z4,z8,z23,z6])],[(0,[z1,z3,z4,z8,z5,z697,z6]),(1,[z1,z308,z3,z8,z5,z6]),(0,[z163,z1,z2,z3,z4,z5,z6]),(0,[z1,z142,z3,z4,z8,z5,z6]),(0,[z1,z698,z3,z4,z8,z5,z6]),(0,[z1,z699,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z5,z6,z700]),(0,[z701,z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z58,z44,z5,z6]),(0,[z1,z99,z3,z50,z8,z5,z6]),(0,[z1,z3,z4,z616,z8,z5,z6]),(0,[z702,z1,z3,z4,z8,z5,z6]),(0,[z1,z703,z3,z4,z8,z5,z6])],[(0,[z1,z3,z4,z704,z8,z5,z6]),(0,[z1,z3,z4,z8,z5,z6,z705]),(0,[z1,z3,z4,z5,z345,z6,z47]),(0,[z1,z3,z4,z8,z706,z5,z6])],[(0,[z1,z3,z77,z4,z19,z5,z6]),(0,[z124,z1,z2,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z363,z1,z3,z157,z5,z6]),(0,[z1,z116,z3,z8,z12,z6]),(0,[z1,z3,z31,z196,z5,z25]),(0,[z1,z3,z4,z19,z44,z5])],[(0,[z1,z3,z4,z707,z5,z6]),(0,[z1,z3,z4,z708,z5,z6]),(0,[z1,z709,z3,z4,z5,z6]),(0,[z1,z3,z44,z5,z6,z51]),(0,[z62,z3,z4,z82,z5,z63]),(0,[z710,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z711,z5,z6]),(0,[z1,z3,z50,z712,z5,z6]),(0,[z1,z20,z3,z4,z713,z8])],[(0,[z1,z3,z714,z4,z5,z6]),(0,[z28,z1,z245,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z715]),(0,[z1,z3,z716,z4,z5,z6])],[(0,[z1,z3,z4,z19,z5,z180]),(0,[z1,z3,z4,z717,z8,z5]),(0,[z30,z3,z4,z718,z5,z6]),(0,[z1,z4,z719,z170,z5,z6]),(0,[z1,z3,z4,z44,z5,z346])],[(0,[z1,z3,z4,z720,z5,z6]),(0,[z1,z3,z4,z5,z6,z721]),(0,[z3,z4,z8,z5,z722,z6]),(0,[z3,z4,z723,z8,z5,z6]),(0,[z1,z3,z4,z724,z5,z6])],[(0,[z28,z4,z725,z8,z5,z6]),(0,[z62,z3,z4,z19,z5,z63]),(0,[z177,z726,z3,z4,z5,z6]),(0,[z1,z212,z4,z230,z5,z29]),(0,[z1,z60,z4,z44,z5,z6]),(0,[z1,z3,z8,z5,z727,z53])],[(0,[z1,z3,z4,z272,z5,z181]),(0,[z1,z3,z4,z13,z300,z6]),(0,[z728,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z729,z5,z6])],[(0,[z1,z3,z4,z730,z5,z6]),(0,[z163,z164,z1,z8,z5,z6]),(0,[z1,z22,z4,z19,z37,z6]),(0,[z1,z731,z3,z4,z5,z6])]],
   [[(0,[z1,z3,z4,z8,z5,z732]),(0,[z1,z3,z4,z179,z5,z6]),(0,[z1,z4,z69,z44,z5,z6]),(0,[z733,z1,z9,z8,z5,z6]),(0,[z159,z1,z3,z4,z5,z277]),(0,[z1,z3,z4,z5,z6,z734]),(0,[z3,z735,z4,z8,z5,z6]),(0,[z1,z736,z4,z8,z5,z6]),(0,[z1,z737,z60,z4,z5,z6]),(0,[z199,z1,z11,z3,z8,z6]),(0,[z1,z3,z4,z738,z5,z6])],[(0,[z1,z4,z8,z5,z6,z739]),(0,[z1,z740,z3,z4,z5,z6]),(0,[z1,z46,z3,z741,z5,z6]),(0,[z159,z1,z4,z5,z345,z47]),(0,[z1,z99,z3,z4,z59,z5]),(0,[z1,z742,z4,z44,z5,z6])],[(0,[z1,z3,z4,z8,z6,z743]),(0,[z1,z744,z4,z8,z5,z6]),(0,[z1,z745,z3,z4,z5,z6]),(0,[z1,z3,z4,z746,z5,z6])],[(0,[z1,z3,z4,z8,z458,z90]),(0,[z1,z747,z3,z4,z5,z6]),(0,[z1,z3,z4,z44,z5,z291])],[(0,[z1,z3,z4,z8,z748,z6]),(0,[z1,z46,z3,z14,z5,z6]),(0,[z1,z2,z4,z5,z6,z94]),(0,[z62,z46,z3,z4,z5,z63]),(0,[z1,z3,z4,z749,z5,z6]),(0,[z104,z1,z3,z19,z5,z53]),(0,[z1,z3,z4,z19,z196,z5]),(0,[z1,z750,z4,z8,z5,z6])],[],[(0,[z1,z46,z698,z4,z5,z6]),(0,[z177,z1,z84,z4,z5,z6]),(0,[z199,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z751,z5,z6]),(0,[z1,z3,z599,z50,z5,z6]),(0,[z3,z4,z8,z5,z6,z752]),(0,[z3,z4,z19,z753,z5,z6]),(0,[z754,z3,z4,z19,z5,z6])],[(0,[z1,z2,z667,z4,z5,z6]),(0,[z1,z3,z4,z755,z5,z6]),(0,[z1,z4,z8,z23,z756,z6]),(0,[z1,z60,z4,z178,z5,z6]),(0,[z1,z3,z4,z757,z5,z6])]],
   [[(0,[z398,z3,z4,z162,z5,z6]),(0,[z1,z3,z4,z413,z5,z6]),(0,[z3,z4,z8,z758,z115,z6]),(0,[z124,z3,z4,z19,z125,z6]),(0,[z1,z2,z3,z246,z4,z5]),(0,[z1,z46,z3,z759,z5,z6]),(0,[z177,z104,z1,z3,z4,z5]),(0,[z1,z760,z3,z4,z5,z6])],[(0,[z1,z3,z4,z8,z761,z6]),(0,[z75,z3,z8,z221,z5,z6]),(0,[z1,z46,z187,z3,z4,z6]),(0,[z55,z3,z4,z44,z5,z6]),(0,[z1,z46,z4,z168,z5,z6]),(0,[z1,z3,z4,z8,z756,z6]),(0,[z762,z1,z3,z4,z8,z6])],[(0,[z1,z3,z4,z44,z5,z6]),(0,[z1,z84,z4,z5,z29,z6])],[(0,[z1,z4,z8,z5,z6,z763]),(0,[z456,z3,z4,z8,z5,z52]),(0,[z1,z60,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z59,z5]),(0,[z159,z1,z4,z8,z5,z764]),(0,[z159,z1,z4,z126,z5,z47]),(0,[z1,z3,z4,z765,z5,z6]),(0,[z1,z766,z4,z8,z5,z6]),(0,[z1,z3,z4,z767,z5,z6])],[(0,[z3,z4,z8,z5,z6,z768]),(0,[z1,z3,z4,z769,z5,z6]),(0,[z1,z3,z4,z5,z770,z6]),(0,[z1,z4,z19,z771,z5,z6]),(0,[z583,z3,z4,z119,z5,z6]),(0,[z1,z3,z4,z772,z5,z6])],[(0,[z34,z46,z3,z4,z115,z6]),(0,[z1,z3,z773,z4,z5,z6])],[(0,[z1,z774,z4,z8,z5,z6]),(0,[z1,z775,z4,z5,z6,z94]),(0,[z163,z1,z301,z8,z5,z6]),(0,[z96,z1,z404,z3,z5,z6]),(0,[z1,z3,z4,z5,z6,z776]),(0,[z200,z1,z92,z4,z5,z6]),(0,[z1,z3,z4,z19,z777,z6])],[(0,[z1,z4,z8,z5,z778,z6]),(0,[z1,z742,z4,z8,z5,z6]),(0,[z1,z779,z4,z8,z5,z6]),(0,[z124,z46,z3,z4,z125,z6]),(0,[z733,z1,z10,z8,z5,z6]),(0,[z1,z3,z4,z8,z6,z780]),(0,[z1,z781,z3,z4,z5,z6]),(0,[z1,z116,z3,z19,z12,z6]),(0,[z1,z3,z4,z782,z5,z6]),(0,[z104,z1,z3,z8,z392,z5])]],
   [[(0,[z28,z76,z4,z87,z5,z6]),(0,[z1,z3,z4,z783,z5,z6]),(0,[z1,z3,z4,z784,z5,z6]),(0,[z1,z308,z2,z3,z5,z6]),(0,[z159,z1,z46,z4,z5,z47]),(0,[z1,z46,z4,z160,z5,z6]),(0,[z1,z3,z4,z8,z785,z6]),(0,[z1,z116,z3,z8,z786,z6])],[(0,[z1,z3,z4,z787,z5,z6]),(0,[z1,z3,z4,z788,z5,z6]),(0,[z1,z3,z4,z8,z5,z789]),(0,[z1,z99,z3,z50,z5,z6]),(0,[z1,z242,z3,z4,z790,z6]),(0,[z391,z3,z4,z269,z5,z6])],[(0,[z1,z3,z4,z791,z5,z6]),(0,[z1,z792,z4,z8,z5,z6]),(0,[z81,z2,z3,z4,z5,z52]),(0,[z1,z3,z4,z793,z5,z6]),(0,[z1,z794,z3,z4,z5,z6])],[(0,[z75,z46,z3,z135,z5,z6]),(0,[z1,z3,z4,z8,z795,z6]),(0,[z1,z3,z4,z352,z19,z6]),(0,[z1,z455,z2,z4,z5,z6]),(0,[z200,z159,z1,z4,z5,z47]),(0,[z159,z1,z620,z4,z8,z5]),(0,[z1,z3,z4,z161,z113,z90]),(0,[z1,z20,z3,z4,z182,z348])],[(0,[z1,z187,z3,z4,z8,z6]),(0,[z1,z46,z796,z3,z5,z6]),(0,[z1,z3,z4,z178,z5,z6])],[(0,[z1,z3,z4,z797,z5,z6]),(0,[z1,z3,z4,z798,z5,z6]),(0,[z1,z46,z3,z4,z799,z6]),(0,[z1,z3,z4,z800,z5,z6])],[(0,[z1,z3,z4,z801,z5,z6]),(0,[z3,z4,z8,z802,z5,z6]),(0,[z1,z3,z4,z803,z5,z6]),(0,[z163,z164,z1,z19,z5,z6])],[(0,[z159,z1,z4,z8,z5,z180]),(0,[z1,z3,z4,z5,z804,z6]),(0,[z81,z4,z8,z5,z94,z52]),(0,[z81,z3,z4,z157,z5,z52]),(0,[z805,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z150,z790,z6])]],
   [[(0,[z1,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z806,z5,z6]),(0,[z55,z3,z246,z4,z8,z5]),(0,[z1,z245,z3,z4,z5,z6])],[(0,[z28,z76,z4,z419,z5,z6]),(0,[z1,z807,z4,z8,z5,z6]),(0,[z1,z3,z4,z808,z5,z6]),(0,[z1,z809,z3,z4,z5,z6]),(0,[z102,z1,z45,z3,z4,z5]),(0,[z1,z810,z254,z4,z5,z6]),(0,[z811,z3,z4,z8,z5,z6])],[(0,[z1,z812,z4,z8,z5,z6]),(0,[z1,z813,z3,z4,z5,z6]),(0,[z1,z3,z4,z712,z5,z6])],[(0,[z1,z308,z3,z814,z5,z6]),(0,[z62,z3,z4,z44,z5,z63]),(0,[z815,z1,z3,z4,z5,z6])],[(0,[z1,z3,z4,z816,z5,z6]),(0,[z1,z3,z4,z5,z817,z6]),(0,[z1,z194,z4,z23,z6,z24]),(0,[z1,z3,z4,z442,z19,z5])],[(0,[z1,z3,z4,z818,z5,z6]),(0,[z1,z3,z759,z8,z5,z6]),(0,[z1,z396,z3,z4,z19,z6]),(0,[z1,z3,z4,z258,z5,z6]),(0,[z1,z819,z3,z4,z5,z6]),(0,[z1,z2,z116,z3,z12,z6]),(0,[z1,z3,z4,z5,z820,z6])],[(0,[z1,z2,z92,z4,z5,z6]),(0,[z1,z3,z4,z821,z5,z6])],[(0,[z81,z3,z8,z5,z51,z52]),(0,[z104,z1,z3,z31,z19,z5]),(0,[z1,z20,z3,z4,z182,z19])]],
   [[(0,[z1,z3,z4,z822,z5,z6]),(0,[z1,z823,z3,z4,z5,z6]),(0,[z1,z3,z4,z824,z5,z6]),(0,[z1,z3,z246,z4,z825,z5]),(0,[z177,z1,z3,z826,z5,z6]),(0,[z1,z3,z4,z5,z6,z827]),(0,[z1,z11,z60,z8,z21,z6]),(0,[z1,z3,z4,z828,z5,z6]),(0,[z1,z4,z771,z8,z5,z6])],[(0,[z75,z396,z3,z4,z8,z6]),(0,[z1,z3,z4,z829,z5,z6]),(0,[z1,z2,z9,z10,z5,z6]),(0,[z830,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z5,z277,z6]),(0,[z1,z46,z619,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z831]),(0,[z1,z2,z194,z4,z23,z6]),(0,[z1,z99,z3,z712,z5,z6]),(0,[z1,z3,z4,z430,z19,z5])],[(0,[z1,z3,z4,z832,z5,z6]),(0,[z1,z3,z4,z8,z5,z833]),(0,[z1,z3,z4,z372,z44,z5]),(0,[z34,z3,z4,z413,z115,z6]),(0,[z1,z2,z3,z4,z458,z6]),(0,[z1,z60,z4,z19,z5,z6]),(0,[z104,z1,z3,z44,z5,z53]),(0,[z834,z1,z4,z8,z5,z6])],[(0,[z1,z3,z4,z835,z5,z6]),(0,[z1,z3,z4,z825,z5,z6]),(0,[z200,z1,z3,z4,z5,z672]),(0,[z1,z836,z3,z4,z5,z6])],[(0,[z34,z3,z4,z44,z115,z6]),(0,[z1,z46,z390,z4,z5,z6]),(0,[z1,z837,z4,z8,z5,z6]),(0,[z1,z45,z3,z4,z5,z6]),(0,[z1,z3,z4,z838,z5,z6]),(0,[z1,z3,z4,z839,z5,z6]),(0,[z1,z3,z4,z8,z786,z6])],[(0,[z1,z3,z8,z840,z5,z6]),(0,[z1,z3,z4,z8,z5,z841]),(0,[z1,z3,z4,z19,z284,z5]),(0,[z1,z842,z3,z4,z5,z6]),(0,[z104,z1,z2,z3,z5,z53]),(0,[z843,z3,z4,z8,z5,z6])],[(0,[z177,z74,z1,z4,z5,z6]),(0,[z1,z3,z4,z844,z5,z6]),(0,[z124,z3,z4,z44,z125,z6]),(0,[z1,z4,z8,z458,z6,z94]),(0,[z1,z845,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z442,z5]),(0,[z1,z3,z846,z8,z5,z6]),(0,[z104,z1,z3,z19,z392,z5]),(0,[z1,z3,z4,z19,z6,z780])],[(0,[z76,z684,z4,z8,z5,z6]),(0,[z1,z3,z4,z847,z5,z6]),(0,[z1,z46,z4,z248,z5,z6]),(0,[z1,z46,z3,z4,z761,z6]),(0,[z1,z3,z4,z59,z8,z5]),(0,[z1,z848,z4,z8,z5,z6]),(0,[z1,z3,z4,z849,z5,z6])]],
   [[(0,[z1,z3,z4,z5,z850,z6]),(0,[z1,z187,z3,z4,z44,z6]),(0,[z1,z3,z4,z851,z5,z6]),(0,[z1,z852,z3,z4,z5,z6]),(0,[z1,z91,z3,z442,z98,z5])],[(0,[z1,z46,z4,z87,z5,z6]),(0,[z1,z3,z4,z853,z5,z6]),(0,[z62,z3,z4,z8,z5,z63]),(0,[z343,z1,z4,z352,z8,z6]),(0,[z1,z854,z3,z4,z5,z6]),(0,[z3,z4,z8,z855,z5,z6]),(0,[z1,z2,z60,z4,z5,z6]),(0,[z1,z2,z4,z719,z5,z6]),(0,[z1,z3,z4,z856,z5,z6]),(0,[z1,z3,z4,z857,z5,z6]),(0,[z1,z3,z4,z44,z5,z427])],[(0,[z1,z3,z4,z858,z5,z6]),(0,[z74,z100,z4,z106,z5,z6]),(0,[z1,z859,z3,z4,z5,z6]),(0,[z1,z45,z386,z3,z4,z6])],[(0,[z1,z860,z3,z4,z8,z6]),(0,[z1,z861,z3,z4,z5,z6]),(0,[z1,z3,z4,z82,z5,z6]),(0,[z124,z3,z4,z73,z8,z6]),(0,[z1,z2,z3,z5,z6,z51]),(0,[z343,z363,z1,z8,z5,z6]),(0,[z1,z3,z4,z862,z5,z6]),(0,[z1,z863,z4,z8,z5,z6]),(0,[z1,z3,z31,z8,z5,z25])],[(0,[z1,z3,z4,z195,z5,z6])],[(0,[z74,z1,z46,z4,z5,z6]),(0,[z1,z3,z4,z5,z864,z6]),(0,[z1,z2,z3,z4,z5,z181]),(0,[z1,z3,z4,z8,z865,z6]),(0,[z3,z4,z8,z5,z6,z866]),(0,[z1,z3,z4,z8,z5,z867])],[(0,[z74,z546,z4,z8,z5,z6]),(0,[z1,z3,z4,z868,z5,z6]),(0,[z1,z3,z44,z14,z5,z6]),(0,[z1,z3,z8,z869,z5,z6]),(0,[z343,z1,z8,z5,z6,z51]),(0,[z177,z1,z3,z870,z5,z6]),(0,[z177,z1,z3,z4,z777,z6])],[(0,[z1,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z8,z5,z871]),(0,[z34,z3,z4,z8,z235,z6]),(0,[z1,z3,z4,z8,z872,z6]),(0,[z1,z873,z3,z8,z5,z6]),(0,[z34,z493,z3,z4,z8,z6]),(0,[z1,z3,z4,z874,z5,z6]),(0,[z163,z164,z1,z193,z5,z6]),(0,[z1,z3,z4,z19,z5,z332]),(1,[z1,z3,z4,z790,z6])]],
   [[(0,[z1,z100,z3,z4,z5,z6]),(0,[z75,z121,z3,z8,z5,z6]),(0,[z1,z3,z4,z875,z5,z6]),(0,[z1,z3,z352,z8,z6,z51]),(0,[z1,z3,z4,z8,z876,z6]),(0,[z1,z3,z4,z49,z44,z5]),(0,[z1,z3,z384,z105,z5,z6])],[(0,[z1,z4,z19,z69,z5,z6]),(0,[z1,z877,z3,z4,z5,z6]),(0,[z1,z3,z4,z413,z5,z367]),(0,[z1,z46,z3,z4,z878,z6]),(0,[z1,z3,z31,z4,z230,z5]),(0,[z1,z3,z4,z442,z196,z5]),(0,[z1,z486,z3,z4,z6,z143])],[(0,[z1,z46,z396,z3,z4,z6]),(0,[z34,z3,z4,z8,z115,z6]),(0,[z1,z3,z4,z719,z5,z6]),(0,[z1,z3,z4,z219,z44,z5])],[(0,[z1,z46,z879,z4,z5,z6]),(0,[z75,z396,z3,z8,z5,z6]),(0,[z1,z880,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z881,z6]),(0,[z343,z81,z4,z8,z5,z52]),(0,[z102,z1,z9,z10,z8,z5]),(0,[z1,z46,z254,z4,z5,z6]),(0,[z1,z3,z4,z882,z5,z6]),(0,[z1,z3,z4,z19,z5,z347]),(0,[z1,z3,z4,z5,z883,z6]),(0,[z1,z884,z3,z4,z5,z6])],[(0,[z75,z187,z3,z135,z8,z6]),(0,[z1,z46,z308,z3,z5,z6]),(0,[z124,z3,z4,z8,z758,z6]),(0,[z1,z3,z4,z885,z8,z5]),(0,[z1,z46,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z886]),(0,[z450,z3,z4,z433,z5,z6])],[(0,[z124,z1,z308,z3,z8,z6]),(0,[z163,z164,z1,z403,z5,z6]),(0,[z1,z3,z4,z887,z8,z5]),(0,[z1,z3,z4,z19,z585,z5]),(0,[z1,z736,z4,z44,z5,z6])],[(0,[z1,z3,z4,z8,z5,z888]),(0,[z1,z3,z4,z889,z5,z6]),(0,[z1,z84,z4,z408,z5,z6])],[(0,[z1,z46,z4,z299,z5,z6]),(0,[z1,z3,z8,z5,z6,z890]),(0,[z102,z1,z259,z3,z4,z5])]],
   [[(0,[z74,z662,z4,z8,z5,z6]),(0,[z1,z46,z153,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z891]),(0,[z1,z91,z3,z4,z59,z5]),(0,[z1,z3,z4,z892,z5,z6])],[(0,[z104,z75,z1,z3,z19,z5]),(0,[z1,z893,z3,z8,z5,z6]),(0,[z1,z515,z45,z3,z4,z6]),(0,[z1,z894,z3,z4,z5,z6]),(0,[z1,z3,z4,z348,z5,z6]),(0,[z834,z1,z4,z19,z5,z6]),(0,[z1,z750,z4,z44,z5,z6]),(0,[z1,z3,z4,z895,z5,z6])],[(0,[z74,z1,z107,z4,z5,z6]),(0,[z1,z3,z896,z8,z5,z6]),(0,[z1,z3,z258,z5,z6,z51]),(0,[z1,z897,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z799,z6]),(0,[z1,z3,z898,z8,z5,z6]),(0,[z104,z1,z3,z4,z230,z5]),(0,[z1,z3,z4,z5,z6,z899])],[(0,[z1,z3,z4,z900,z5,z6]),(0,[z102,z55,z3,z4,z8,z5]),(0,[z1,z306,z3,z98,z5,z6]),(0,[z1,z3,z4,z19,z387,z5]),(0,[z1,z3,z4,z59,z44,z5]),(0,[z1,z3,z4,z13,z150,z6])],[(0,[z1,z46,z386,z3,z4,z6]),(0,[z1,z3,z4,z8,z790,z6])],[(0,[z28,z1,z4,z5,z277,z6]),(0,[z1,z3,z4,z8,z901,z6]),(0,[z1,z3,z870,z8,z5,z6]),(0,[z1,z3,z4,z902,z5,z6]),(0,[z1,z3,z4,z13,z59,z5])],[(0,[z1,z46,z4,z320,z5,z6]),(0,[z1,z3,z4,z454,z44,z5]),(0,[z1,z4,z8,z756,z37,z6]),(0,[z1,z91,z3,z59,z98,z5]),(0,[z1,z91,z3,z392,z5,z6])],[(0,[z1,z3,z903,z8,z5,z6]),(0,[z1,z3,z904,z4,z5,z6]),(0,[z164,z733,z1,z8,z5,z6]),(0,[z200,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z905,z6]),(0,[z26,z1,z3,z4,z6,z67])]],
   [[(0,[z1,z3,z4,z8,z906,z6]),(0,[z343,z1,z2,z4,z5,z6]),(0,[z1,z273,z3,z4,z16,z6]),(0,[z199,z11,z3,z8,z21,z6])],[(0,[z1,z46,z4,z329,z5,z6]),(0,[z1,z3,z4,z175,z5,z6]),(0,[z1,z3,z4,z5,z907,z6])],[(0,[z1,z3,z4,z908,z5,z6]),(0,[z1,z3,z8,z14,z5,z6]),(0,[z1,z3,z4,z5,z909,z6]),(0,[z1,z3,z4,z808,z5,z367]),(0,[z1,z3,z4,z910,z5,z6]),(0,[z1,z46,z515,z3,z4,z6]),(0,[z911,z3,z4,z8,z5,z6]),(0,[z1,z46,z3,z4,z912,z6]),(0,[z1,z3,z4,z913,z5,z6]),(0,[z159,z1,z84,z4,z5,z6]),(0,[z1,z3,z31,z19,z5,z25]),(0,[z1,z3,z4,z19,z914,z5])],[(0,[z28,z1,z92,z4,z5,z6]),(0,[z1,z915,z3,z4,z5,z6]),(0,[z0,z1,z167,z4,z5,z6]),(0,[z1,z46,z377,z4,z5,z6]),(0,[z3,z4,z8,z5,z6,z916]),(0,[z1,z3,z4,z917,z5,z6])],[(0,[z0,z309,z3,z4,z5,z6]),(0,[z1,z3,z19,z5,z6,z51])],[(0,[z1,z4,z918,z8,z5,z6]),(1,[z3,z4,z718,z5,z6]),(0,[z1,z3,z4,z13,z373,z6])],[(0,[z1,z3,z4,z919,z5,z6]),(0,[z920,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z5,z921]),(0,[z2,z3,z4,z5,z203,z6]),(0,[z1,z3,z8,z5,z786,z6])],[(0,[z0,z167,z4,z162,z5,z6]),(0,[z363,z1,z8,z5,z6,z94]),(0,[z1,z3,z4,z922,z5,z6]),(0,[z1,z3,z4,z19,z5,z209])]],
   [[(0,[z1,z3,z4,z182,z8,z458]),(0,[z3,z4,z8,z5,z63,z789]),(0,[z1,z3,z4,z193,z5,z6]),(0,[z102,z3,z140,z4,z8,z5]),(0,[z1,z259,z3,z246,z4,z5]),(0,[z102,z1,z386,z3,z4,z8]),(0,[z1,z3,z4,z5,z6,z923]),(0,[z1,z3,z4,z5,z291,z40]),(0,[z1,z3,z4,z924,z5,z6])],[(0,[z74,z107,z4,z106,z5,z6]),(0,[z74,z2,z4,z106,z5,z6]),(0,[z1,z925,z3,z4,z5,z6]),(0,[z1,z3,z4,z926,z5,z367]),(0,[z34,z3,z4,z19,z115,z6]),(0,[z927,z1,z46,z3,z4,z5]),(0,[z1,z142,z3,z4,z428,z6]),(0,[z1,z3,z4,z928,z5,z6])],[(0,[z0,z4,z69,z162,z5,z6]),(0,[z34,z3,z4,z8,z758,z6]),(0,[z1,z929,z3,z4,z5,z6])],[(0,[z1,z3,z4,z930,z5,z6]),(0,[z34,z1,z308,z3,z8,z6])],[(0,[z1,z3,z4,z931,z5,z6]),(0,[z1,z932,z3,z4,z5,z6]),(0,[z363,z1,z3,z8,z458,z6]),(0,[z185,z1,z3,z4,z19,z5]),(0,[z1,z3,z4,z933,z5,z6]),(0,[z1,z934,z3,z4,z5,z6])],[(0,[z1,z397,z3,z4,z6,z143]),(0,[z1,z46,z3,z4,z352,z6]),(0,[z935,z3,z4,z8,z5,z6]),(1,[z199,z11,z3,z8,z6]),(0,[z1,z3,z4,z44,z5,z334]),(0,[z1,z3,z4,z713,z8,z5])],[(0,[z1,z936,z3,z8,z5,z6]),(0,[z1,z3,z4,z937,z5,z6]),(0,[z3,z4,z8,z5,z789,z52]),(0,[z1,z3,z4,z403,z5,z6]),(0,[z55,z2,z3,z4,z5,z6]),(0,[z1,z3,z384,z98,z5,z6]),(0,[z1,z3,z4,z938,z5,z6])],[(0,[z1,z107,z3,z4,z5,z6]),(0,[z1,z3,z939,z8,z5,z6]),(0,[z1,z3,z4,z940,z8,z5]),(0,[z365,z1,z3,z4,z19,z5]),(0,[z177,z1,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z595]),(0,[z941,z3,z4,z8,z5,z6])]],
   [[(0,[z343,z1,z4,z19,z5,z6]),(0,[z1,z3,z4,z5,z6,z942]),(0,[z1,z92,z4,z170,z5,z6]),(0,[z1,z254,z4,z44,z5,z6])],[(0,[z74,z309,z4,z8,z5,z6]),(0,[z1,z3,z4,z943,z5,z6]),(0,[z1,z3,z4,z944,z5,z6]),(0,[z1,z386,z9,z10,z8,z6]),(0,[z398,z1,z46,z4,z5,z6]),(0,[z1,z84,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z97]),(0,[z1,z3,z8,z5,z6,z945]),(0,[z1,z3,z4,z5,z946,z6]),(0,[z1,z3,z4,z19,z799,z6])],[(0,[z1,z947,z4,z8,z5,z6]),(0,[z1,z3,z4,z948,z5,z6]),(0,[z1,z448,z3,z4,z44,z5]),(0,[z1,z46,z4,z379,z5,z6]),(0,[z1,z949,z3,z4,z5,z6]),(0,[z1,z3,z4,z950,z5,z6]),(0,[z951,z46,z3,z4,z5,z6]),(0,[z1,z3,z952,z4,z5,z6]),(0,[z1,z3,z4,z953,z5,z6]),(0,[z1,z3,z4,z5,z6,z954])],[(0,[z1,z955,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z956,z6]),(0,[z1,z957,z3,z4,z5,z6]),(0,[z1,z515,z9,z10,z8,z6]),(0,[z102,z1,z46,z3,z4,z5]),(0,[z958,z1,z3,z4,z5,z6]),(0,[z1,z547,z3,z4,z6,z143]),(0,[z1,z3,z31,z4,z587,z5])],[(0,[z1,z3,z4,z959,z5,z6]),(0,[z1,z3,z4,z5,z6,z960]),(0,[z1,z961,z3,z4,z5,z6]),(0,[z0,z3,z4,z162,z5,z6]),(0,[z1,z3,z4,z157,z5,z6]),(0,[z30,z146,z3,z4,z5,z6]),(0,[z1,z46,z3,z31,z5,z25]),(0,[z1,z212,z4,z8,z5,z29]),(0,[z3,z4,z753,z8,z5,z6]),(0,[z1,z3,z870,z19,z5,z6])],[(0,[z75,z34,z11,z3,z8,z6]),(0,[z3,z4,z8,z5,z203,z6]),(0,[z3,z4,z8,z125,z614,z6]),(1,[z733,z1,z8,z5,z6]),(0,[z1,z3,z4,z962,z5,z6])],[(0,[z177,z28,z1,z4,z5,z6]),(0,[z1,z3,z4,z963,z5,z6]),(1,[z3,z4,z8,z758,z6]),(0,[z1,z3,z4,z964,z5,z6]),(0,[z1,z3,z4,z8,z878,z6]),(0,[z1,z3,z4,z19,z5,z435]),(0,[z1,z3,z4,z19,z5,z247])],[(0,[z75,z3,z584,z8,z5,z6]),(0,[z1,z965,z3,z4,z5,z6]),(0,[z1,z3,z4,z966,z5,z6]),(0,[z1,z515,z259,z3,z4,z6]),(0,[z927,z1,z3,z4,z8,z5]),(0,[z1,z3,z4,z425,z5,z6])]],
   [[(0,[z1,z3,z4,z5,z967,z6]),(0,[z1,z3,z4,z8,z5,z968]),(0,[z1,z3,z4,z19,z5,z367]),(0,[z969,z1,z3,z4,z5,z6]),(0,[z3,z4,z8,z970,z5,z6]),(0,[z971,z1,z3,z4,z5,z6]),(0,[z1,z972,z3,z4,z5,z6])],[(0,[z1,z3,z4,z973,z5,z6]),(0,[z1,z775,z3,z4,z5,z6]),(0,[z733,z1,z4,z8,z5,z6]),(0,[z199,z3,z8,z12,z5,z6])],[(0,[z1,z3,z4,z974,z5,z6]),(0,[z1,z3,z4,z5,z6,z975]),(0,[z1,z796,z3,z8,z5,z6]),(0,[z159,z1,z92,z4,z5,z6]),(0,[z1,z254,z4,z178,z5,z6]),(0,[z1,z3,z4,z19,z601,z5]),(0,[z1,z3,z4,z976,z5,z6])],[(0,[z1,z3,z4,z8,z977,z5]),(0,[z1,z3,z4,z8,z113,z367]),(0,[z1,z3,z4,z814,z5,z6]),(0,[z1,z515,z60,z4,z8,z6]),(0,[z1,z22,z46,z4,z37,z6]),(0,[z104,z1,z3,z5,z376,z53])],[(0,[z1,z3,z4,z978,z5,z6]),(0,[z34,z3,z8,z14,z115,z6]),(0,[z1,z3,z246,z4,z8,z5]),(0,[z1,z979,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z980]),(0,[z1,z60,z4,z148,z5,z6]),(0,[z1,z981,z3,z4,z5,z6]),(0,[z104,z1,z3,z4,z587,z5])],[(0,[z3,z4,z725,z8,z5,z6]),(0,[z1,z3,z4,z982,z5,z6]),(0,[z1,z3,z4,z5,z983,z6]),(0,[z1,z3,z4,z8,z984,z6]),(0,[z985,z1,z3,z4,z5,z6]),(0,[z1,z986,z3,z4,z5,z6]),(0,[z1,z3,z4,z987,z5,z6])],[(0,[z1,z3,z4,z988,z5,z6]),(0,[z1,z3,z4,z989,z5,z6]),(0,[z1,z3,z8,z5,z6,z990]),(0,[z1,z254,z4,z8,z5,z6])],[(0,[z1,z991,z3,z4,z5,z6]),(0,[z1,z46,z3,z4,z5,z367]),(0,[z1,z3,z4,z992,z5,z6]),(0,[z1,z3,z4,z8,z5,z993]),(0,[z1,z3,z4,z5,z6,z994]),(0,[z1,z514,z2,z4,z5,z6]),(0,[z995,z3,z4,z8,z5,z6]),(0,[z1,z996,z4,z44,z5,z6]),(1,[z1,z3,z4,z713,z8])]],
   [[(0,[z62,z2,z3,z4,z5,z63]),(0,[z1,z243,z3,z4,z5,z291]),(0,[z1,z3,z31,z44,z5,z25]),(0,[z1,z242,z3,z4,z6,z143]),(0,[z1,z3,z4,z713,z8,z6])],[(0,[z1,z3,z4,z997,z5,z6]),(0,[z1,z3,z4,z998,z5,z6]),(0,[z1,z259,z9,z10,z5,z6]),(0,[z102,z1,z3,z4,z8,z5]),(0,[z102,z1,z2,z3,z4,z5]),(0,[z1,z145,z3,z4,z5,z277]),(0,[z1,z4,z8,z719,z5,z6]),(0,[z159,z1,z2,z4,z5,z47]),(0,[z1,z3,z4,z19,z113,z90])],[(0,[z1,z187,z3,z4,z19,z6]),(0,[z34,z256,z3,z4,z8,z6]),(0,[z1,z3,z4,z19,z5,z289]),(0,[z1,z3,z4,z718,z5,z6]),(0,[z1,z3,z4,z5,z999,z6]),(0,[z1,z212,z3,z4,z5,z291]),(0,[z1,z3,z4,z1000,z5,z6]),(0,[z104,z1,z3,z599,z19,z5])],[(0,[z75,z3,z135,z270,z5,z6]),(0,[z1,z3,z4,z272,z5,z6]),(0,[z541,z3,z4,z43,z5,z6]),(0,[z1,z3,z4,z1001,z5,z6]),(0,[z1,z3,z4,z1002,z5,z6])],[(0,[z1,z46,z4,z5,z422,z6]),(0,[z1,z3,z4,z352,z157,z6]),(0,[z1,z1003,z3,z4,z5,z6]),(0,[z1,z3,z4,z1004,z5,z6]),(0,[z1,z3,z4,z5,z1005,z6])],[(0,[z75,z3,z466,z8,z5,z6]),(0,[z1,z3,z4,z1006,z5,z6]),(0,[z1,z1007,z3,z8,z5,z6]),(0,[z1,z46,z4,z5,z6,z94]),(0,[z65,z1,z3,z4,z300,z6]),(0,[z1,z11,z3,z133,z8,z6]),(0,[z1,z1008,z3,z4,z5,z6]),(0,[z1,z3,z4,z1009,z5,z6]),(0,[z1,z3,z4,z19,z5,z253])],[(0,[z1,z3,z4,z8,z5,z1010]),(0,[z76,z4,z725,z8,z5,z6]),(0,[z30,z3,z4,z433,z5,z6]),(0,[z9,z140,z10,z8,z5,z6]),(0,[z1,z91,z3,z98,z5,z6]),(0,[z1,z3,z4,z316,z5,z6])],[(0,[z1,z3,z4,z8,z912,z6]),(0,[z670,z1,z46,z4,z5,z6]),(0,[z1011,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z1012,z5,z6]),(0,[z1013,z3,z4,z8,z5,z6])]],
   [[(0,[z74,z46,z309,z4,z5,z6]),(0,[z1,z3,z4,z1014,z5,z6]),(0,[z1,z8,z5,z6,z51,z94]),(0,[z1,z46,z3,z4,z113,z90]),(0,[z1,z22,z60,z4,z8,z6]),(0,[z1,z1015,z3,z4,z5,z6])],[(0,[z4,z725,z106,z8,z5,z6]),(0,[z363,z1,z3,z352,z8,z6]),(0,[z1,z3,z4,z1016,z5,z6]),(0,[z1,z20,z2,z3,z4,z182]),(0,[z1,z3,z4,z148,z5,z6]),(0,[z1,z737,z3,z4,z5,z6]),(0,[z1,z1017,z3,z4,z5,z6]),(0,[z1,z20,z3,z4,z182,z44])],[(0,[z1,z167,z4,z5,z6,z143]),(0,[z1,z3,z4,z19,z5,z478]),(0,[z1,z3,z4,z5,z1018,z6]),(0,[z1,z3,z31,z425,z5,z25])],[(0,[z124,z2,z3,z4,z125,z6]),(0,[z81,z3,z4,z8,z458,z52]),(0,[z3,z140,z4,z19,z5,z6]),(0,[z1,z3,z4,z1019,z5,z6]),(0,[z1,z212,z4,z19,z5,z29]),(0,[z1,z3,z4,z5,z790,z6])],[(0,[z1,z3,z4,z8,z6,z1020]),(0,[z1,z46,z502,z4,z5,z6]),(0,[z1,z46,z3,z4,z59,z5]),(0,[z1,z92,z4,z5,z29,z6]),(0,[z1,z3,z4,z263,z476,z6])],[(0,[z1,z3,z4,z1021,z5,z6]),(0,[z1,z3,z4,z8,z1022,z6]),(0,[z651,z1,z11,z3,z8,z6]),(0,[z1,z3,z4,z8,z1023,z6]),(0,[z1,z3,z4,z1024,z5,z6]),(0,[z1,z3,z4,z113,z5,z291]),(0,[z1,z3,z4,z1025,z5,z6]),(0,[z1,z996,z4,z8,z5,z6])],[(0,[z1,z11,z3,z8,z235,z6]),(0,[z1,z3,z4,z1026,z5,z6]),(0,[z1,z3,z4,z8,z1027,z6]),(0,[z343,z1,z4,z44,z5,z6]),(0,[z1,z3,z4,z150,z369,z6]),(0,[z199,z3,z4,z1028,z5,z6]),(0,[z1,z3,z4,z307,z5,z6])],[(0,[z1,z3,z4,z8,z5,z1029]),(0,[z75,z2,z3,z135,z5,z6]),(0,[z1,z4,z8,z5,z1030,z6]),(0,[z1,z3,z4,z8,z5,z1031]),(0,[z1,z3,z4,z1032,z5,z6])]],
   [[(0,[z1,z581,z3,z50,z5,z6]),(0,[z1,z123,z3,z4,z19,z5]),(0,[z1,z3,z4,z1033,z8,z5]),(0,[z1,z3,z246,z4,z44,z5]),(0,[z1,z92,z3,z4,z5,z6])],[(0,[z3,z4,z1034,z8,z5,z6]),(0,[z177,z1,z3,z4,z799,z6]),(0,[z159,z1,z4,z19,z5,z47]),(0,[z1,z3,z4,z1035,z5,z6])],[(0,[z1,z3,z4,z1036,z5,z6]),(0,[z1,z46,z311,z4,z5,z6]),(0,[z1,z3,z4,z1037,z5,z6]),(0,[z1,z3,z4,z8,z1038,z6]),(0,[z1,z3,z4,z383,z122,z6])],[(0,[z1,z3,z4,z8,z5,z1039]),(0,[z1,z4,z8,z5,z6,z1040]),(0,[z1,z3,z4,z8,z758,z6]),(0,[z1,z3,z4,z1041,z5,z6]),(0,[z1,z3,z4,z1042,z5,z6])],[(0,[z1,z3,z8,z5,z6,z1043]),(0,[z1,z167,z4,z13,z5,z6]),(0,[z1,z116,z3,z296,z8,z6])],[(0,[z343,z1,z4,z157,z5,z6]),(0,[z102,z1,z3,z4,z44,z5]),(0,[z1,z3,z4,z1044,z5,z6]),(0,[z1,z254,z4,z19,z5,z6])],[(0,[z1,z3,z4,z44,z5,z367]),(0,[z163,z1,z92,z4,z5,z6])],[(0,[z1,z3,z4,z5,z6,z1045]),(0,[z951,z3,z4,z8,z5,z6]),(0,[z1,z22,z4,z8,z756,z6]),(0,[z1,z3,z4,z355,z19,z5])]],
   [[(0,[z1,z3,z4,z1046,z5,z6]),(0,[z1,z3,z4,z8,z1047,z5]),(0,[z1,z3,z31,z638,z8,z5])],[(0,[z1,z3,z4,z1048,z5,z6]),(0,[z1,z3,z4,z8,z1049,z6]),(0,[z1,z3,z19,z14,z5,z6]),(0,[z1,z3,z1050,z4,z8,z5]),(0,[z1,z3,z4,z1051,z5,z6])],[(0,[z1,z3,z4,z1052,z5,z6]),(0,[z1,z2,z3,z4,z5,z732]),(0,[z1,z3,z4,z914,z5,z6])],[(0,[z617,z3,z4,z43,z5,z6]),(0,[z1,z1053,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z1054,z6]),(0,[z1,z3,z4,z1055,z5,z6]),(0,[z1,z3,z4,z1056,z8,z5]),(0,[z200,z1,z3,z4,z5,z291]),(0,[z1,z11,z3,z44,z21,z6])],[(0,[z343,z1,z4,z8,z5,z6]),(0,[z1,z3,z4,z5,z6,z1057]),(0,[z1,z3,z4,z5,z344,z6]),(0,[z1,z3,z4,z5,z345,z6])],[(0,[z34,z3,z4,z272,z115,z6]),(0,[z1,z46,z604,z4,z5,z6]),(0,[z1,z212,z4,z175,z5,z29]),(0,[z1,z11,z3,z8,z786,z6])],[(0,[z74,z46,z77,z4,z5,z6]),(0,[z1,z1058,z4,z8,z5,z6]),(0,[z55,z386,z3,z4,z8,z6]),(0,[z1,z36,z3,z4,z5,z6]),(0,[z1,z3,z4,z230,z5,z6]),(0,[z295,z3,z4,z210,z5,z6]),(0,[z1013,z3,z4,z19,z5,z6])],[(0,[z1,z4,z8,z5,z6,z94]),(0,[z1,z3,z4,z1059,z5,z6]),(0,[z1,z2,z4,z69,z5,z6]),(0,[z1,z386,z3,z4,z8,z6]),(0,[z1060,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z16,z6,z143]),(0,[z1,z3,z4,z5,z1061,z6]),(0,[z1,z3,z4,z1062,z5,z6]),(0,[z1,z3,z4,z1063,z5,z6]),(0,[z1,z3,z4,z44,z113,z90])]],
   [[(0,[z74,z1,z245,z4,z5,z6]),(0,[z1,z3,z4,z1064,z5,z6]),(0,[z1,z4,z157,z5,z6,z94]),(0,[z55,z515,z3,z4,z8,z6]),(0,[z1,z3,z4,z8,z1065,z5]),(1,[z1,z3,z8,z5,z727]),(0,[z1,z3,z31,z467,z8,z5])],[(0,[z343,z1,z4,z258,z5,z6]),(0,[z1,z515,z3,z4,z8,z6]),(0,[z1,z515,z2,z3,z4,z6]),(0,[z1,z3,z4,z1066,z5,z6])],[(0,[z74,z4,z106,z44,z5,z6]),(0,[z1,z3,z4,z8,z1067,z6]),(0,[z1,z3,z4,z8,z5,z1068]),(0,[z1,z3,z4,z8,z1069,z6]),(0,[z1,z1070,z4,z8,z5,z6]),(0,[z1,z1071,z3,z4,z5,z6])],[(0,[z136,z1,z46,z4,z5,z6]),(0,[z74,z4,z725,z8,z5,z6]),(0,[z1,z46,z3,z4,z458,z6]),(0,[z1,z95,z3,z4,z182,z8]),(0,[z1,z3,z4,z5,z1072,z6]),(0,[z1,z46,z620,z4,z5,z6]),(0,[z1,z3,z4,z1073,z5,z6]),(0,[z1,z3,z8,z786,z21,z6]),(0,[z1,z1074,z3,z4,z5,z6])],[(0,[z1,z4,z69,z87,z5,z6]),(0,[z1,z4,z58,z87,z5,z6]),(0,[z1,z3,z4,z8,z5,z367]),(0,[z1,z1075,z3,z4,z5,z6]),(0,[z159,z1,z3,z4,z5,z291]),(0,[z1,z1076,z4,z8,z5,z6]),(0,[z3,z4,z44,z5,z203,z6]),(0,[z1,z3,z4,z790,z6,z143])],[(0,[z1,z3,z4,z1077,z5,z6]),(0,[z1,z3,z4,z19,z5,z564]),(0,[z1,z3,z4,z59,z5,z143]),(0,[z1,z11,z3,z178,z21,z6])],[(0,[z74,z1,z92,z4,z5,z6]),(0,[z391,z3,z4,z162,z5,z6]),(0,[z3,z4,z43,z718,z5,z6]),(0,[z1,z3,z8,z1078,z5,z6]),(0,[z1,z1079,z3,z4,z5,z6]),(0,[z1,z3,z4,z126,z5,z6]),(0,[z1,z39,z3,z4,z5,z277]),(0,[z104,z1,z3,z460,z8,z5]),(0,[z1,z4,z8,z5,z29,z764]),(0,[z1,z3,z4,z5,z376,z6])],[(1,[z75,z396,z3,z8,z6]),(0,[z132,z309,z3,z4,z5,z6]),(0,[z1,z46,z3,z4,z442,z5])]],
   [[(0,[z1080,z1,z3,z8,z5,z6]),(0,[z1,z3,z4,z5,z6,z1081]),(0,[z81,z3,z4,z352,z8,z52]),(0,[z1,z46,z1082,z3,z5,z6]),(0,[z1,z194,z4,z8,z23,z6])],[(0,[z1,z46,z167,z4,z5,z6]),(0,[z3,z4,z1083,z8,z5,z6]),(0,[z1,z3,z4,z13,z131,z6]),(0,[z1,z3,z1084,z8,z5,z6]),(0,[z3,z140,z4,z44,z5,z6]),(0,[z1,z11,z3,z8,z21,z6])],[(0,[z1,z3,z4,z1085,z5,z6]),(0,[z1,z3,z4,z19,z5,z663]),(0,[z3,z4,z8,z5,z789,z6]),(0,[z1086,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z1087,z5,z6]),(0,[z1,z46,z4,z719,z5,z6])],[(0,[z1,z3,z4,z8,z1088,z6]),(0,[z1,z3,z4,z1089,z5,z6]),(0,[z1,z3,z4,z1090,z5,z6]),(1,[z34,z308,z3,z8,z6]),(0,[z1,z1091,z3,z8,z5,z6]),(1,[z1,z4,z8,z5,z764]),(0,[z1092,z3,z4,z8,z5,z6])],[(0,[z199,z3,z4,z8,z5,z6]),(0,[z1,z46,z385,z4,z5,z6]),(0,[z1,z167,z2,z4,z5,z6]),(0,[z1093,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z1094,z5,z6]),(0,[z3,z4,z19,z5,z203,z6]),(0,[z1,z39,z3,z4,z1095,z5])],[(0,[z1,z3,z4,z447,z19,z5]),(0,[z1,z11,z3,z584,z8,z6]),(0,[z1,z3,z4,z1096,z5,z6]),(0,[z1,z3,z4,z1097,z5,z6]),(0,[z1,z3,z4,z44,z5,z488]),(0,[z1,z3,z4,z150,z476,z6]),(0,[z1,z3,z4,z8,z113,z90])],[(0,[z1,z3,z4,z87,z5,z6]),(0,[z1,z3,z4,z8,z1098,z6]),(0,[z28,z2,z76,z4,z5,z6]),(0,[z1,z46,z3,z4,z5,z181]),(0,[z1,z3,z4,z5,z6,z1099]),(0,[z1,z1100,z4,z8,z5,z6]),(0,[z951,z3,z4,z19,z5,z6])],[(0,[z1,z3,z4,z1101,z5,z6]),(0,[z1,z3,z4,z8,z1102,z6]),(0,[z159,z1,z4,z44,z5,z47])]],
   [[(0,[z74,z4,z106,z8,z5,z6]),(0,[z0,z3,z4,z210,z5,z6]),(0,[z1,z1103,z3,z4,z5,z6])],[(0,[z1,z3,z4,z59,z162,z5]),(0,[z1,z1104,z3,z4,z5,z6]),(0,[z515,z3,z140,z4,z8,z6]),(0,[z102,z1,z515,z3,z4,z8])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z1105,z3,z4,z8,z6]),(0,[z1,z2,z687,z4,z5,z6]),(0,[z308,z3,z8,z125,z5,z6]),(0,[z1,z116,z3,z342,z8,z6])],[(0,[z1,z3,z4,z5,z1106,z6]),(0,[z1,z3,z4,z1107,z5,z6]),(0,[z163,z164,z1,z46,z5,z6]),(0,[z1,z3,z741,z8,z5,z6]),(0,[z1,z1108,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z1095,z5])],[(0,[z104,z1,z84,z3,z4,z5])],[(0,[z1,z3,z4,z8,z5,z1109]),(0,[z1,z22,z92,z4,z5,z6]),(0,[z1,z1110,z4,z8,z5,z6]),(0,[z1,z3,z4,z1111,z5,z6])],[(0,[z1,z3,z4,z1112,z5,z6]),(0,[z386,z3,z140,z4,z8,z6]),(0,[z1,z3,z4,z19,z592,z5]),(0,[z1113,z1,z3,z8,z5,z6])],[(0,[z1,z3,z4,z419,z5,z6]),(0,[z3,z140,z4,z8,z5,z6]),(0,[z1,z3,z1114,z8,z5,z6]),(0,[z1,z3,z4,z5,z291,z6]),(0,[z1,z3,z4,z1115,z5,z6]),(0,[z1,z1116,z3,z4,z5,z6])]],
   [[(0,[z1,z3,z4,z1117,z8,z5]),(0,[z1,z308,z3,z1118,z5,z6]),(0,[z1,z2,z386,z3,z4,z6]),(0,[z1119,z1,z3,z4,z5,z6]),(0,[z1,z4,z8,z5,z764,z47]),(0,[z1,z1120,z4,z8,z5,z6])],[(0,[z1,z46,z3,z4,z1054,z6]),(0,[z1,z46,z507,z4,z5,z6]),(0,[z1,z1121,z3,z4,z5,z6])],[(0,[z28,z76,z4,z8,z5,z6]),(0,[z30,z1,z167,z4,z5,z6]),(0,[z1,z3,z4,z44,z458,z6]),(0,[z1,z45,z3,z246,z4,z5])],[(0,[z74,z75,z46,z4,z5,z6]),(0,[z1,z3,z4,z44,z5,z522]),(0,[z1,z3,z246,z4,z1122,z5]),(0,[z1,z92,z4,z10,z5,z6]),(0,[z1,z91,z3,z712,z5,z6]),(0,[z199,z3,z4,z849,z5,z6]),(0,[z1,z3,z8,z5,z25,z727])],[(0,[z1,z3,z4,z8,z5,z1123]),(0,[z1,z3,z31,z4,z5,z291]),(0,[z1,z3,z4,z1124,z5,z6]),(0,[z1,z410,z3,z98,z5,z6])],[(0,[z1,z3,z4,z1125,z5,z6]),(0,[z34,z308,z3,z4,z8,z6]),(0,[z1,z3,z1126,z8,z5,z6]),(0,[z1,z3,z4,z19,z5,z169]),(0,[z159,z1,z4,z8,z5,z47]),(0,[z3,z4,z1127,z8,z5,z6]),(0,[z1,z3,z566,z50,z5,z6]),(0,[z177,z1,z4,z329,z5,z6])],[(0,[z1,z3,z4,z270,z5,z6]),(0,[z396,z3,z77,z4,z8,z6]),(0,[z1,z3,z4,z8,z1128,z6]),(0,[z34,z3,z4,z8,z115,z367]),(0,[z1,z3,z4,z5,z291,z52]),(0,[z726,z46,z3,z4,z5,z6]),(0,[z1,z20,z3,z4,z5,z291]),(0,[z1,z3,z4,z161,z5,z6]),(0,[z1,z4,z44,z5,z1030,z6])],[(0,[z3,z4,z718,z8,z5,z6]),(0,[z1129,z1,z3,z4,z5,z6]),(0,[z1130,z3,z4,z8,z5,z6])]],
   [[(0,[z1,z3,z4,z1131,z5,z6]),(0,[z136,z146,z3,z4,z5,z6]),(0,[z1,z11,z3,z19,z21,z6])],[(0,[z1,z3,z1132,z8,z5,z6]),(0,[z1,z1133,z4,z8,z5,z6]),(0,[z1,z3,z1083,z8,z5,z6]),(0,[z1,z3,z4,z44,z5,z310]),(0,[z1,z3,z4,z1134,z5,z6]),(0,[z45,z3,z140,z4,z5,z6])],[(0,[z1,z3,z4,z8,z5,z1135]),(0,[z1,z3,z4,z1136,z5,z6]),(1,[z1,z4,z719,z5,z6]),(0,[z1,z1137,z4,z8,z5,z6])],[(0,[z1,z3,z4,z8,z1138,z6]),(0,[z1,z3,z4,z413,z5,z181]),(0,[z1,z2,z3,z14,z5,z6]),(0,[z363,z1,z46,z3,z5,z6]),(0,[z969,z343,z1,z4,z5,z6]),(0,[z1,z3,z4,z5,z1139,z6]),(0,[z199,z3,z4,z19,z5,z6]),(0,[z1,z1140,z3,z4,z5,z6])],[(0,[z0,z3,z4,z718,z5,z6]),(0,[z1,z46,z212,z4,z5,z29]),(0,[z1,z3,z4,z19,z5,z277]),(0,[z1,z3,z4,z1095,z5,z40])],[(0,[z1,z3,z4,z1141,z5,z6]),(0,[z1,z46,z4,z704,z5,z6]),(0,[z1,z3,z4,z44,z5,z181]),(0,[z1142,z3,z4,z8,z5,z6]),(0,[z177,z1,z3,z31,z4,z5]),(0,[z1,z46,z4,z567,z5,z6]),(0,[z104,z1,z3,z4,z5,z291]),(0,[z1,z3,z4,z13,z790,z6])],[(0,[z74,z28,z46,z4,z5,z6]),(0,[z1,z3,z4,z8,z5,z1143]),(0,[z1,z3,z4,z8,z1144,z6]),(0,[z1,z212,z4,z8,z5,z764]),(0,[z1,z781,z60,z4,z5,z6]),(0,[z1,z3,z31,z4,z19,z5])],[(0,[z28,z1,z46,z4,z5,z6]),(0,[z74,z4,z106,z19,z5,z6]),(0,[z1,z3,z4,z1145,z5,z6]),(0,[z1,z46,z11,z3,z21,z6]),(0,[z1,z1146,z3,z4,z5,z6]),(0,[z1,z84,z3,z31,z4,z5])]],
   [[(0,[z1,z2,z187,z3,z4,z6]),(0,[z1,z3,z4,z8,z458,z6]),(0,[z1,z3,z4,z1147,z5,z6]),(0,[z1,z3,z712,z98,z5,z6]),(0,[z1,z3,z4,z19,z59,z5]),(0,[z11,z3,z8,z203,z21,z6]),(0,[z1,z3,z4,z5,z1148,z6])],[(0,[z1,z3,z4,z8,z5,z1149]),(0,[z1,z3,z4,z59,z43,z5]),(0,[z1,z2,z3,z4,z352,z6]),(0,[z1,z1150,z3,z4,z5,z6]),(0,[z199,z116,z3,z4,z8,z6])],[(0,[z1,z3,z4,z8,z5,z1151]),(0,[z1,z3,z4,z1152,z5,z6]),(0,[z1,z3,z246,z4,z19,z5]),(0,[z1,z46,z84,z4,z5,z6]),(0,[z199,z46,z3,z4,z5,z6]),(0,[z1,z3,z4,z1153,z5,z6]),(0,[z1,z4,z8,z5,z756,z6]),(0,[z1,z3,z384,z4,z19,z5]),(0,[z1,z3,z4,z19,z1095,z5])],[(0,[z1,z1154,z3,z4,z8,z6]),(0,[z1,z3,z4,z8,z5,z1155]),(0,[z1,z536,z3,z4,z44,z5])],[(0,[z1,z3,z4,z8,z1156,z6]),(0,[z561,z3,z4,z162,z5,z6]),(0,[z34,z2,z3,z4,z115,z6]),(0,[z1,z4,z258,z5,z6,z94]),(0,[z1,z46,z3,z246,z4,z5]),(0,[z1,z22,z2,z4,z37,z6]),(0,[z1157,z1,z3,z4,z5,z6]),(0,[z378,z1,z486,z3,z4,z6])],[(0,[z1,z3,z4,z258,z458,z6]),(0,[z163,z164,z1,z2,z5,z6]),(0,[z1,z3,z4,z1158,z5,z6]),(0,[z1,z3,z4,z587,z5,z6])],[(0,[z1,z3,z4,z5,z1159,z6]),(0,[z1,z3,z8,z5,z6,z1160]),(0,[z1,z1161,z4,z8,z5,z6]),(0,[z1,z4,z44,z5,z6,z94]),(0,[z363,z1,z3,z44,z5,z6]),(0,[z1,z2,z686,z4,z5,z6]),(0,[z83,z1,z306,z3,z5,z6])],[(0,[z1,z396,z3,z4,z824,z6]),(0,[z1,z3,z4,z8,z5,z1162]),(0,[z34,z308,z3,z8,z5,z6]),(0,[z81,z3,z4,z19,z5,z52]),(0,[z102,z1,z3,z4,z19,z5]),(0,[z1,z3,z4,z1163,z5,z6]),(0,[z1,z3,z4,z5,z1164,z6]),(0,[z1,z3,z4,z1165,z5,z6]),(0,[z1,z254,z4,z148,z5,z6]),(0,[z1,z3,z4,z1166,z5,z6]),(0,[z1,z1167,z4,z8,z5,z6]),(0,[z104,z1,z3,z4,z19,z5])]],
   [[(0,[z1,z3,z4,z1168,z5,z6]),(0,[z1,z3,z4,z5,z63,z291]),(0,[z1,z1082,z3,z8,z5,z6])],[(0,[z1,z3,z4,z19,z5,z485]),(0,[z363,z1,z2,z3,z5,z6]),(0,[z1,z3,z4,z1169,z5,z6]),(0,[z1,z3,z4,z1170,z5,z6])],[(0,[z1,z3,z1171,z8,z5,z6]),(0,[z1,z1172,z3,z4,z5,z6]),(0,[z1011,z343,z1,z4,z5,z6]),(0,[z1,z1173,z3,z4,z5,z6])],[(0,[z1,z1174,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z5,z181]),(0,[z1,z45,z9,z10,z5,z6]),(0,[z177,z951,z3,z4,z5,z6]),(0,[z1175,z1,z3,z4,z5,z6]),(0,[z1,z4,z8,z5,z6,z1176]),(0,[z1,z3,z4,z1177,z8,z5]),(0,[z1,z3,z4,z8,z5,z727])],[(0,[z28,z1,z107,z4,z5,z6]),(0,[z28,z1,z879,z4,z5,z6]),(0,[z28,z4,z8,z5,z6,z673]),(0,[z1,z3,z4,z1178,z5,z6]),(0,[z1,z568,z46,z4,z5,z6]),(0,[z1,z3,z4,z19,z682,z5]),(0,[z1,z3,z8,z458,z6,z51])],[(0,[z1,z1179,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z1180,z6]),(0,[z1,z3,z4,z1181,z5,z6]),(0,[z1,z1182,z4,z8,z5,z6])],[(0,[z154,z3,z8,z5,z6,z213]),(0,[z1,z3,z4,z182,z8,z367]),(0,[z81,z46,z3,z4,z5,z52]),(0,[z363,z81,z3,z8,z5,z52]),(0,[z1,z4,z19,z5,z6,z94]),(0,[z733,z1,z3,z8,z5,z6]),(0,[z1,z46,z4,z275,z5,z6]),(0,[z1,z3,z4,z1183,z5,z6]),(0,[z1,z3,z31,z4,z914,z5])],[(0,[z1,z3,z4,z5,z1184,z6]),(0,[z1,z46,z684,z4,z5,z6]),(0,[z1,z3,z4,z1028,z5,z6])]],
   [[(0,[z1,z3,z4,z8,z1185,z6]),(0,[z1,z20,z3,z4,z182,z316])],[(0,[z1,z3,z4,z5,z6,z1186]),(0,[z1,z3,z4,z19,z5,z506])],[(0,[z1,z3,z4,z1187,z5,z6]),(0,[z1,z167,z4,z50,z5,z6]),(0,[z1,z167,z4,z44,z5,z6]),(0,[z1,z3,z4,z1188,z8,z5]),(0,[z1,z3,z4,z1189,z5,z6]),(0,[z1,z3,z4,z8,z5,z886]),(0,[z1,z3,z4,z19,z1138,z6])],[(0,[z74,z617,z46,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z367]),(0,[z1,z3,z4,z713,z8,z90])],[(0,[z363,z1,z3,z8,z5,z6]),(0,[z75,z493,z3,z8,z5,z6]),(1,[z1,z4,z8,z756,z6]),(0,[z1,z92,z4,z23,z5,z6])],[(0,[z1,z3,z4,z1190,z5,z6]),(0,[z1,z3,z4,z1191,z5,z6]),(0,[z18,z3,z4,z162,z5,z6]),(0,[z177,z1,z3,z4,z5,z169]),(0,[z1,z3,z4,z1192,z5,z6])],[(0,[z1,z1193,z3,z4,z8,z6]),(0,[z1,z4,z8,z5,z29,z88]),(0,[z30,z3,z4,z43,z5,z6]),(0,[z1,z3,z4,z19,z5,z680]),(0,[z1,z1194,z3,z4,z5,z6])],[(0,[z1,z3,z4,z1195,z5,z6]),(0,[z1,z3,z4,z8,z1196,z6]),(0,[z154,z1,z396,z3,z8,z6]),(0,[z1,z3,z4,z19,z458,z6]),(0,[z1,z1197,z3,z4,z5,z6])]],
   [[(0,[z1,z3,z4,z1198,z5,z6]),(0,[z1,z46,z3,z1050,z4,z5]),(0,[z1,z46,z588,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z921]),(0,[z1,z3,z4,z1199,z5,z6])],[(0,[z1,z3,z4,z1200,z5,z6]),(0,[z363,z1,z3,z258,z5,z6]),(0,[z62,z3,z4,z7,z5,z63]),(0,[z1,z46,z116,z3,z12,z6]),(0,[z1,z11,z2,z3,z21,z6]),(0,[z199,z3,z4,z44,z5,z6])],[(0,[z1,z1201,z3,z4,z5,z6]),(0,[z34,z3,z4,z8,z201,z6]),(0,[z185,z1,z3,z4,z59,z5]),(0,[z1202,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z5,z6,z1203])],[(0,[z74,z1,z4,z5,z277,z6]),(0,[z1,z3,z4,z1204,z8,z5]),(0,[z1,z3,z4,z851,z5,z181]),(0,[z1,z3,z4,z352,z258,z6]),(0,[z1,z3,z4,z5,z1205,z6]),(0,[z726,z3,z4,z8,z5,z6]),(0,[z1,z194,z475,z4,z8,z6])],[(0,[z1,z3,z4,z8,z5,z1206]),(0,[z1,z3,z1207,z8,z5,z6]),(0,[z1,z3,z4,z853,z5,z181]),(0,[z1,z1208,z3,z8,z5,z6]),(0,[z1,z515,z194,z4,z8,z6]),(0,[z177,z1,z3,z4,z5,z277]),(0,[z1,z46,z3,z826,z5,z6]),(0,[z1,z91,z3,z471,z5,z6]),(0,[z1,z2,z3,z4,z113,z90]),(0,[z1,z1209,z3,z4,z5,z6])],[(0,[z75,z3,z135,z179,z5,z6]),(0,[z1,z3,z4,z1210,z5,z6]),(0,[z1,z3,z8,z5,z25,z485]),(0,[z3,z4,z8,z758,z5,z6]),(0,[z1,z3,z4,z352,z8,z6]),(0,[z1,z46,z9,z10,z5,z6]),(0,[z958,z102,z1,z3,z4,z5]),(0,[z104,z1,z3,z587,z5,z53])],[(0,[z1,z2,z4,z58,z5,z6]),(0,[z1,z1211,z3,z4,z5,z6])],[(0,[z1,z3,z4,z1212,z5,z6]),(0,[z1,z242,z3,z4,z6,z67])]],
   [[(0,[z1,z167,z4,z8,z5,z6]),(0,[z104,z1,z3,z8,z5,z325]),(0,[z1,z3,z4,z1213,z8,z6]),(0,[z1,z99,z3,z171,z5,z6]),(0,[z1,z84,z4,z58,z5,z6]),(0,[z1,z3,z4,z19,z5,z211]),(0,[z1,z3,z4,z19,z5,z542]),(0,[z1,z3,z4,z44,z1095,z5])],[(0,[z343,z1,z4,z8,z458,z6]),(0,[z1,z3,z826,z8,z5,z6]),(0,[z1,z245,z212,z4,z5,z29]),(0,[z1,z11,z254,z8,z21,z6]),(0,[z1214,z3,z4,z8,z5,z6]),(1,[z1,z3,z4,z1095,z5])],[(0,[z1,z3,z8,z5,z6,z51]),(0,[z1,z3,z4,z19,z5,z181]),(0,[z1,z308,z3,z44,z5,z6]),(0,[z46,z3,z140,z4,z5,z6]),(0,[z1,z3,z8,z712,z5,z6])],[(0,[z1,z3,z4,z1215,z5,z6]),(0,[z1,z4,z69,z8,z5,z6]),(0,[z75,z1,z396,z3,z8,z6]),(0,[z1,z3,z157,z5,z6,z51]),(0,[z1216,z3,z4,z8,z5,z6]),(0,[z1,z22,z36,z4,z37,z6])],[(0,[z1,z3,z4,z8,z5,z1217]),(0,[z3,z77,z469,z8,z5,z6]),(0,[z1,z3,z4,z1218,z5,z6]),(0,[z1,z212,z4,z5,z29,z97])],[(0,[z1,z1219,z3,z4,z8,z6]),(0,[z34,z3,z4,z8,z115,z181]),(0,[z1,z3,z4,z1220,z5,z6]),(0,[z124,z525,z3,z4,z8,z6]),(0,[z81,z3,z4,z8,z5,z789]),(0,[z81,z3,z4,z44,z5,z52]),(0,[z1,z3,z4,z5,z1221,z6]),(0,[z1,z386,z3,z4,z19,z6]),(0,[z1,z46,z60,z4,z5,z6]),(0,[z200,z1,z4,z5,z446,z6]),(0,[z1,z1120,z4,z44,z5,z6])],[(0,[z1,z3,z4,z1222,z5,z6]),(0,[z1,z9,z10,z44,z5,z6]),(0,[z1129,z102,z1,z3,z4,z5]),(0,[z1,z3,z4,z442,z8,z5])],[(0,[z1,z3,z4,z19,z5,z294]),(0,[z1,z3,z4,z1223,z5,z6]),(0,[z75,z3,z135,z44,z5,z6]),(0,[z1,z396,z3,z4,z8,z6]),(0,[z1,z396,z2,z3,z4,z6]),(0,[z1,z3,z4,z1224,z5,z6]),(0,[z1,z1225,z3,z4,z5,z6]),(0,[z1,z3,z4,z272,z5,z367]),(0,[z1,z46,z3,z5,z6,z51]),(0,[z1,z333,z10,z8,z5,z6]),(0,[z1,z515,z3,z4,z19,z6]),(0,[z1,z1226,z3,z4,z5,z6])]],
   [[(0,[z1,z3,z4,z1227,z5,z6]),(0,[z583,z3,z4,z43,z5,z6]),(0,[z1,z3,z4,z1228,z5,z6]),(0,[z1,z3,z4,z8,z5,z1229]),(0,[z1,z3,z4,z1230,z5,z6]),(0,[z1,z3,z4,z19,z351,z5]),(0,[z1,z20,z3,z4,z182,z8])],[(0,[z1,z1231,z4,z8,z5,z6]),(0,[z1,z3,z4,z8,z458,z367]),(0,[z55,z259,z3,z4,z5,z6]),(0,[z1,z3,z4,z1122,z5,z6]),(0,[z1,z46,z675,z4,z5,z6])],[(0,[z1,z1232,z4,z8,z5,z6]),(0,[z1,z259,z3,z4,z5,z6]),(0,[z1,z3,z4,z1233,z5,z6]),(0,[z1,z46,z3,z870,z5,z6]),(0,[z1,z46,z3,z4,z777,z6]),(0,[z1,z46,z20,z3,z4,z182]),(0,[z1,z2,z254,z4,z5,z6])],[(0,[z1,z1234,z3,z4,z5,z6]),(0,[z3,z1083,z135,z8,z5,z6]),(0,[z363,z1,z3,z19,z5,z6]),(0,[z1,z46,z4,z170,z5,z6]),(0,[z199,z11,z3,z4,z8,z6]),(0,[z1,z1235,z3,z4,z5,z6])],[(0,[z55,z3,z4,z8,z5,z6]),(0,[z1,z3,z4,z1236,z5,z6]),(0,[z1,z4,z8,z5,z6,z1237]),(0,[z1,z1238,z3,z4,z5,z6]),(0,[z104,z1,z46,z3,z5,z53]),(0,[z1,z242,z3,z4,z428,z6]),(0,[z1,z1239,z4,z8,z5,z6]),(0,[z1,z3,z4,z1240,z5,z6])],[(0,[z1,z3,z31,z8,z5,z727]),(0,[z1,z3,z8,z1241,z5,z6])],[(0,[z1,z386,z3,z4,z44,z6]),(0,[z1,z386,z3,z246,z4,z8]),(0,[z1,z3,z4,z182,z713,z8])],[(1,[z4,z725,z8,z5,z6]),(0,[z1,z3,z4,z1242,z5,z6]),(0,[z563,z3,z4,z43,z5,z6]),(0,[z1,z3,z4,z5,z1243,z6]),(0,[z1,z1244,z3,z4,z8,z6]),(0,[z617,z420,z3,z4,z5,z6]),(0,[z1,z3,z4,z1245,z5,z6]),(0,[z1246,z1,z3,z4,z8,z6])]],
   [[(0,[z1,z3,z4,z1247,z5,z6]),(0,[z1,z308,z3,z8,z5,z6]),(0,[z1,z167,z4,z98,z5,z6]),(0,[z1,z3,z4,z1118,z5,z6]),(0,[z3,z4,z8,z125,z758,z6]),(0,[z1,z259,z386,z3,z4,z6]),(0,[z1,z515,z3,z4,z44,z6]),(0,[z1,z515,z3,z246,z4,z8]),(0,[z1,z3,z4,z8,z5,z764]),(0,[z1,z99,z3,z5,z393,z6]),(0,[z1,z1248,z3,z4,z5,z6])],[(0,[z1,z1249,z4,z8,z5,z6]),(0,[z1,z3,z4,z352,z44,z6]),(0,[z1,z1250,z3,z4,z8,z6]),(0,[z1,z810,z3,z4,z5,z6]),(0,[z1,z4,z8,z5,z6,z764])],[(0,[z1251,z1,z3,z4,z8,z5]),(0,[z1,z3,z4,z1252,z5,z6]),(0,[z1,z22,z4,z44,z37,z6]),(0,[z1,z11,z3,z148,z21,z6]),(0,[z726,z3,z4,z19,z5,z6]),(0,[z1,z39,z3,z4,z44,z5])],[(0,[z1,z3,z4,z1253,z5,z6]),(0,[z1,z1254,z3,z8,z5,z6]),(0,[z81,z3,z4,z8,z5,z52]),(0,[z55,z9,z10,z8,z5,z6]),(0,[z2,z3,z140,z4,z5,z6]),(0,[z3,z140,z246,z4,z8,z5]),(0,[z1,z515,z4,z8,z37,z6]),(0,[z1,z497,z2,z4,z5,z6]),(0,[z1,z194,z60,z4,z8,z6]),(0,[z1,z630,z3,z4,z19,z5])],[(0,[z1,z3,z4,z1255,z5,z6]),(0,[z104,z154,z1,z3,z19,z5]),(0,[z3,z4,z718,z162,z5,z6]),(0,[z1,z9,z10,z8,z5,z6]),(0,[z1,z2,z4,z5,z6,z484]),(0,[z185,z1,z3,z5,z393,z6])],[(0,[z75,z3,z135,z8,z5,z6]),(0,[z1256,z1,z4,z8,z5,z6]),(0,[z1,z3,z4,z926,z5,z6]),(0,[z1,z3,z4,z1257,z5,z6]),(0,[z1258,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1143]),(0,[z1,z2,z4,z5,z321,z6]),(0,[z1,z2,z4,z5,z446,z6]),(0,[z1,z3,z4,z5,z6,z1259])],[(0,[z1,z1260,z4,z8,z5,z6]),(0,[z1,z46,z172,z4,z5,z6]),(0,[z1,z212,z3,z4,z5,z277]),(0,[z1,z3,z4,z5,z6,z24]),(0,[z104,z1,z3,z8,z5,z727]),(0,[z1,z3,z599,z616,z5,z6])],[(0,[z1,z3,z4,z1261,z5,z6]),(0,[z1,z167,z4,z19,z5,z6]),(0,[z1,z194,z4,z195,z23,z6])]],
   [[(0,[z1,z46,z4,z69,z5,z6]),(0,[z1,z3,z4,z8,z5,z1262]),(0,[z81,z3,z4,z258,z5,z52]),(0,[z1,z4,z5,z6,z94,z715]),(0,[z55,z45,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z1263,z6]),(0,[z177,z159,z1,z4,z5,z47]),(0,[z1,z3,z826,z19,z5,z6]),(0,[z1214,z3,z4,z19,z5,z6]),(0,[z1,z3,z4,z19,z5,z40])],[(0,[z28,z4,z137,z8,z5,z6]),(0,[z1,z3,z4,z1264,z5,z6]),(0,[z3,z4,z8,z5,z6,z1265])],[(0,[z1,z2,z3,z4,z5,z1155]),(0,[z1,z3,z4,z442,z44,z5]),(0,[z1266,z3,z4,z8,z5,z6])],[(0,[z1,z3,z1267,z8,z5,z6]),(0,[z1,z396,z3,z4,z44,z6]),(0,[z1,z3,z4,z307,z113,z90])],[(0,[z1,z3,z4,z1268,z5,z6]),(0,[z1,z3,z4,z8,z1269,z6]),(0,[z1,z3,z4,z1270,z5,z6]),(0,[z1,z3,z4,z157,z458,z6]),(0,[z1,z3,z4,z1271,z5,z6]),(0,[z1,z1272,z3,z4,z5,z6]),(0,[z1,z3,z4,z19,z785,z6])],[(0,[z1,z3,z4,z182,z8,z544]),(0,[z1,z4,z352,z8,z6,z94]),(0,[z1,z575,z3,z471,z5,z6]),(0,[z1,z4,z58,z719,z5,z6]),(0,[z1,z3,z4,z196,z5,z6]),(0,[z199,z11,z3,z8,z5,z6]),(0,[z513,z1,z3,z392,z5,z6])],[(0,[z1,z3,z4,z8,z6,z1273]),(0,[z136,z1,z167,z4,z5,z6]),(0,[z1,z46,z4,z5,z6,z700]),(0,[z1,z39,z3,z4,z196,z5])],[(0,[z1,z3,z4,z1274,z5,z6]),(0,[z1,z1275,z3,z4,z5,z6]),(0,[z1,z3,z4,z8,z1276,z6]),(0,[z1,z46,z4,z706,z5,z6]),(0,[z1,z212,z594,z4,z8,z5]),(1,[z1,z3,z712,z5,z6]),(0,[z1,z1277,z3,z4,z5,z6]),(0,[z1,z1278,z3,z4,z5,z6]),(0,[z1,z3,z4,z19,z795,z6])]],
   [[(0,[z1,z3,z4,z5,z6,z1279]),(0,[z1,z3,z8,z12,z697,z6]),(0,[z1,z46,z611,z4,z5,z6]),(0,[z1,z22,z4,z8,z37,z6]),(0,[z1,z4,z8,z5,z6,z1280]),(0,[z1,z3,z4,z1281,z5,z6]),(0,[z1,z92,z4,z414,z5,z6])],[(0,[z1282,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z1283,z5,z6])],[(0,[z68,z1,z46,z4,z5,z6]),(0,[z1,z3,z4,z8,z5,z831]),(0,[z35,z1,z46,z4,z5,z6]),(0,[z1,z194,z4,z8,z756,z6]),(0,[z1,z116,z3,z44,z12,z6])],[(0,[z1,z1284,z3,z4,z8,z6]),(0,[z55,z3,z4,z19,z5,z6]),(0,[z1,z22,z4,z344,z37,z6])],[(0,[z1,z2,z70,z4,z5,z6]),(0,[z1,z1285,z4,z8,z5,z6]),(0,[z1,z3,z4,z1286,z5,z6]),(0,[z1,z2,z648,z4,z5,z6]),(0,[z1,z3,z4,z19,z5,z416]),(0,[z1,z3,z4,z13,z122,z6]),(0,[z1,z322,z3,z4,z19,z5]),(0,[z1,z3,z4,z1287,z5,z6])],[(0,[z74,z46,z4,z106,z5,z6]),(0,[z1,z879,z3,z4,z5,z6]),(0,[z1,z1288,z3,z4,z8,z5]),(0,[z62,z3,z4,z8,z5,z789]),(0,[z1,z194,z4,z8,z683,z6]),(0,[z398,z198,z3,z4,z5,z6]),(0,[z104,z1,z3,z8,z5,z53])],[(0,[z1,z3,z4,z1289,z5,z6]),(0,[z1,z1290,z3,z4,z5,z6]),(0,[z1,z1291,z3,z4,z5,z6]),(0,[z1,z46,z4,z621,z5,z6]),(0,[z1,z3,z4,z44,z5,z672])],[(0,[z75,z396,z3,z135,z8,z6]),(0,[z1,z308,z3,z19,z5,z6]),(0,[z1,z3,z4,z1292,z5,z6]),(0,[z343,z1,z46,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1293]),(0,[z1,z3,z4,z1294,z5,z6]),(0,[z754,z3,z4,z8,z5,z6])]],
   [[(0,[z1,z396,z3,z4,z1125,z6]),(0,[z1,z3,z4,z1295,z5,z6]),(0,[z1,z404,z3,z50,z5,z6])],[(0,[z1,z1296,z3,z4,z5,z6]),(0,[z1,z1297,z4,z8,z5,z6]),(0,[z124,z3,z4,z8,z125,z6]),(0,[z1,z3,z4,z19,z5,z629]),(0,[z163,z733,z1,z8,z5,z6]),(0,[z163,z164,z1,z44,z5,z6]),(1,[z1,z3,z8,z786,z6]),(0,[z1,z3,z8,z12,z786,z6])],[(0,[z1,z3,z4,z8,z1298,z6]),(0,[z34,z308,z3,z8,z115,z6]),(0,[z1,z9,z246,z10,z8,z5]),(0,[z55,z46,z3,z4,z5,z6]),(0,[z46,z3,z4,z5,z203,z6]),(0,[z1,z3,z4,z1299,z5,z6]),(0,[z1,z3,z8,z5,z6,z727]),(0,[z1,z3,z4,z713,z8,z113])],[(0,[z1,z46,z3,z4,z5,z6]),(0,[z75,z3,z1083,z8,z5,z6]),(0,[z1,z3,z4,z7,z5,z6]),(0,[z1,z9,z10,z19,z5,z6]),(0,[z1,z328,z3,z171,z5,z6]),(0,[z1,z2,z3,z31,z5,z25]),(0,[z1,z3,z4,z1300,z5,z6]),(0,[z1175,z1,z254,z4,z5,z6]),(0,[z1,z3,z4,z1095,z5,z6])],[(0,[z1,z4,z725,z8,z5,z6]),(0,[z75,z3,z135,z19,z5,z6]),(0,[z1,z3,z4,z8,z5,z1301]),(1,[z3,z4,z8,z5,z789]),(0,[z1,z3,z4,z8,z6,z1302])],[(0,[z678,z3,z4,z8,z5,z63]),(0,[z1,z3,z4,z1303,z5,z6]),(0,[z331,z1,z3,z4,z369,z6])],[(0,[z1,z3,z4,z8,z1304,z6]),(0,[z1,z1305,z3,z4,z5,z6]),(0,[z1,z374,z3,z98,z5,z6]),(0,[z259,z3,z140,z4,z5,z6]),(0,[z1,z3,z4,z1306,z5,z6]),(0,[z1,z2,z4,z436,z5,z6])],[(0,[z1,z3,z4,z1307,z5,z6]),(0,[z1,z3,z4,z8,z777,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 511) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 511).take 511) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1022).take 339) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1361)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [511, 511, 339] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 86).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 86).take 87).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 173).take 83).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [86, 87, 83] = true :=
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

end PEqualNP.Outside.L_meta_123241

theorem PEqualNP.Outside.L_meta_123241 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_123241.solve