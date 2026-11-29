import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84087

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
  Nat.testBit (3936921768 * 2 ^ 32 + 3934292096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x000066cd360d6d6d#64 ++ 0x000019b34d835b5b#64 ++ 0xffc3fffffe1fffff#64 ++ 0xfff0ffffff87ffff#64 : BitVec 256),
   (0x10dd11628ae316b4#64 ++ 0x84374458a2b8c5ad#64 ++ 0x5bfd11e38fe31ffe#64 ++ 0xd6ff4478e3f8c7ff#64 : BitVec 256),
   (0x486e1a34d17c1b18#64 ++ 0x521b868d345f06c6#64 ++ 0xeffe1e3cf1fc1f1f#64 ++ 0x7bff878f3c7f07c7#64 : BitVec 256),
   (0xc237a03f01b6a3c0#64 ++ 0x308de80fc06da8f0#64 ++ 0x8dffe03f01ffe3e0#64 ++ 0x637ff80fc07ff8f8#64 : BitVec 256),
   (0x39bbdfc001dbdc00#64 ++ 0x0e6ef7f00076f700#64 ++ 0x0effffc001fffc03#64 ++ 0x83bffff0007fff00#64 : BitVec 256),
   (0x07bffdbbec000000#64 ++ 0x01efff6efb000000#64 ++ 0xf0bffffffe000003#64 ++ 0xfc2fffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [14, 11]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00000204100c0908 0x0000008104030242 0xefc21e3cf01c1f1f 0x7bf0878f3c0707c7

def z1 : W := mkw 0x0000648924000000 0x0000192249000000 0xf083fffffe000003 0xfc20ffffff800000

def z2 : W := mkw 0x000066cd360d6d6d 0x000019b34d835b5b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z3 : W := mkw 0x10dd11628ae316b4 0x84374458a2b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z4 : W := mkw 0x39bbdfc001dbdc00 0x0e6ef7f00076f700 0x0effffc001fffc03 0x83bffff0007fff00

def z5 : W := mkw 0x486e1a34d17c1b18 0x521b868d345f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z6 : W := mkw 0xc237a03f01b6a3c0 0x308de80fc06da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z7 : W := mkw 0xd2ffb17f8bf7b7f4 0xb4bfec5fe2fdedfd 0xdffff1ff8ffffffe 0xf7fffc7fe3ffffff

def z8 : W := mkw 0x00000244120d6d6d 0x0000009104835b5b 0x0f400000001ffffc 0x03d000000007ffff

def z9 : W := mkw 0x05885d80ec000000 0x016217603b000000 0x70001fc0fe000003 0x9c0007f03f800000

def z10 : W := mkw 0x009d112288000000 0x00274448a2000000 0x003c000000000000 0x000f000000000000

def z11 : W := mkw 0x07bffdbbec000000 0x01efff6efb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z12 : W := mkw 0x009d75abac000000 0x00275d6aeb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z13 : W := mkw 0x0044002288200290 0x80110008a20800a4 0x0000000000000000 0x0000000000000000

def z14 : W := mkw 0x39bb990001d29000 0x0e6ee6400074a400 0x0cffe00001ffe000 0x033ff800007ff800

def z15 : W := mkw 0x486a1a04117c1b18 0x521a8681045f06c6 0x0ffe1e0001fc1f1f 0x03ff8780007f07c7

def z16 : W := mkw 0x0033800001928000 0x000ce0000064a000 0x0cffe00001ffe000 0x033ff800007ff800

def z17 : W := mkw 0xc7bffdbfedb6a3c0 0x31efff6ffb6da8f0 0xfdffffffffffe3e3 0xff7ffffffffff8f8

def z18 : W := mkw 0x40440034d0240318 0x5011000d340900c6 0xe100003cf000031c 0x7840000f3c0000c7

def z19 : W := mkw 0x8233a00b0192a0c0 0x208ce802c064a830 0x0cffe00301ffe0e0 0x033ff800c07ff838

def z20 : W := mkw 0x0000668d340c6949 0x000019a34d031a52 0xefc2fe3cf01cff1f 0x7bf0bf8f3c073fc7

def z21 : W := mkw 0x109101420a8304a4 0x8424405082a0c129 0x100101c30e0300e0 0x84004070c380c038

def z22 : W := mkw 0x48220a14511c0908 0x5208828514470242 0xa4020e1c701c0001 0x290083871c070000

def z23 : W := mkw 0x08481a00d0481818 0x4212068034120606 0x62001e00f0001c1f 0x188007803c000707

def z24 : W := mkw 0xc237803601b6a3c0 0x308de00d806da8f0 0x0d7c000001ffe3e0 0x035f0000007ff8f8

def z25 : W := mkw 0x0000004002010424 0x0000001000804109 0x0b40000000031ffc 0x02d000000000c7ff

def z26 : W := mkw 0x004c102080601210 0x0013040820180484 0x003c000001e00000 0x000f000000780000

def z27 : W := mkw 0x48000204111c0908 0x5200008104470242 0x04000000001c0000 0x0100000000070000

def z28 : W := mkw 0x48481a04d17c1b18 0x52120681345f06c6 0x6f401e00f1fc1f1f 0x1bd007803c7f07c7

def z29 : W := mkw 0x0237a03b00000000 0x008de80ec0000000 0x80bfe03f00000000 0x602ff80fc0000000

def z30 : W := mkw 0x39bb990001d29000 0x0e6ee6400074a400 0x003c000001e00000 0x000f000000780000

def z31 : W := mkw 0x79ffdff4d1ffdf18 0x5e7ff7fd347ff7c6 0xeffffffcf1ffff1f 0xfbffffff3c7fffc7

def z32 : W := mkw 0x0000004002010424 0x0000001000804109 0x5bc111e38e031ffe 0xd6f04478e380c7ff

def z33 : W := mkw 0x48226e9d751c6949 0x52089ba75d471a52 0xa402ee1c701ce001 0x2900bb871c073800

def z34 : W := mkw 0x1791e5cb2e8304a4 0x85e47972cba0c129 0x1001e1c30e0300e0 0x84007870c380c038

def z35 : W := mkw 0x0033800000000000 0x000ce00000000000 0x00bfe00000000000 0x002ff80000000000

def z36 : W := mkw 0x002e1830c0000000 0x000b860c30000000 0xe0be1e3cf0000003 0x782f878f3c000000

def z37 : W := mkw 0x0791e58b2c000000 0x01e47962cb000000 0x1001e1c30e000000 0x84007870c3800000

def z38 : W := mkw 0x0015002200a20280 0x00054008802880a0 0x09fd002301e303e0 0x427f4008c078c0f8

def z39 : W := mkw 0xf3b7e5ff01b7e7c0 0x3cedf97fc06df9f0 0x8dffe1ff01ffe3e0 0xe37ff87fc07ff8f8

def z40 : W := mkw 0x000000020a0000a4 0x8000000082800029 0x100000030e0000e0 0x04000000c3800038

def z41 : W := mkw 0xca7fba3fd1febbd8 0x729fee8ff47faef6 0xeffffe3ff1ffffff 0x7bffff8ffc7fffff

def z42 : W := mkw 0x082a1a0001581800 0x020a868000560600 0x0efe1e0001fc1c03 0x03bf8780007f0700

def z43 : W := mkw 0x000046c4120d6d6d 0x000011b104835b5b 0x0fc3ffc0001fffff 0x83f0fff00007ffff

def z44 : W := mkw 0x000064c926016465 0x0000193249805919 0xf083fffffe03e0e3 0xfc20ffffff80f838

def z45 : W := mkw 0x486e1a36db7c1bbc 0xd21b868db6df06ef 0xfffe1e3ffffc1fff 0x7fff878fffff07ff

def z46 : W := mkw 0xc204203f002423c0 0x3081080fc00908f0 0x8100003f000003e0 0x6040000fc00000f8

def z47 : W := mkw 0x3191c5c00083c400 0x0c6471700020f100 0x0001e1c00003e000 0x800078700000f800

def z48 : W := mkw 0x0000200d00042140 0x0000080340010850 0x8dc3e03f001fe3e0 0x6370f80fc007f8f8

def z49 : W := mkw 0x0000200900000000 0x0000080240000000 0x8083e03f00000000 0x6020f80fc0000000

def z50 : W := mkw 0x3fbffdbbedd29000 0x0fefff6efb74a400 0xf0bfffffffe00003 0xfc2ffffffff80000

def z51 : W := mkw 0x10dd11628ae316b4 0x84374458a2b8c5ad 0x523c11c08fe01c1e 0x948f047023f80707

def z52 : W := mkw 0xc000024413bfefed 0x3000009104effbfb 0x0f40000001fffffc 0x03d00000007fffff

def z53 : W := mkw 0xc033800401b6a3c0 0x300ce001006da8f0 0x0dffe00001ffe3e0 0x037ff800007ff8f8

def z54 : W := mkw 0xc233a01f0196a1c0 0x308ce807c065a870 0x8403e01f001fe0e0 0x2100f807c007f838

def z55 : W := mkw 0x10c811408a411434 0x843204502290450d 0x520011c08e001c1e 0x9480047023800707

def z56 : W := mkw 0xc222a01d0114a140 0x3088a80740452850 0x8402e01c001ce000 0x2100b80700073800

def z57 : W := mkw 0xca6e3a3fd17c3bd8 0x729b8e8ff45f0ef6 0xeffe1e3ff1fc1fff 0x7bff878ffc7f07ff

def z58 : W := mkw 0x004c1224906c1b18 0x00130489241b06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z59 : W := mkw 0xf9bbdfc401ffffc0 0x3e6ef7f1007ffff0 0x0fffffc001ffffe3 0x83fffff0007ffff8

def z60 : W := mkw 0x4026003401340300 0x1009800d004d00c0 0x8dfe003c01fc0300 0x637f800f007f00c0

def z61 : W := mkw 0x000046c036094c2d 0x000011b00d82530b 0x72001fc0fe001c1f 0x9c8007f03f800707

def z62 : W := mkw 0x05887d89ec000000 0x01621f627b000000 0xf083fffffe000003 0xfc20ffffff800000

def z63 : W := mkw 0x0000668d340c6949 0x000019a34d031a52 0xa402ee1c701ce001 0x2900bb871c073800

def z64 : W := mkw 0x109957c000cb5c00 0x042655f00032d700 0x0effffc001fffc03 0x83bffff0007fff00

def z65 : W := mkw 0x486e7efdf77d7f7d 0x521b9fbf7ddf5fdf 0xffffffffffffffff 0xffffffffffffffff

def z66 : W := mkw 0x39885fc000495c00 0x0e6217f000125700 0x02001fc000001c03 0x808007f000000700

def z67 : W := mkw 0x3800024000495c00 0x0e00009000125700 0x0200000000001c00 0x0080000000000700

def z68 : W := mkw 0x39995fc000cb5c00 0x0e6657f00032d700 0x0afd1fc001e31c03 0x82bf47f00078c700

def z69 : W := mkw 0x2922ce800118c800 0x0a48b3a000463200 0x0402ee00001ce001 0x0100bb8000073800

def z70 : W := mkw 0x39bbffcd37dffd6d 0x0e6efff34df7ff5b 0xffffffffffffffff 0xffffffffffffffff

def z71 : W := mkw 0x8211e4cb2683e4e5 0x20847932c9a0f939 0x1001e1c30e03e0e0 0x84007870c380f838

def z72 : W := mkw 0x0604203bec000000 0x0181080efb000000 0xf000003ffe000000 0x7c00000fff800000

def z73 : W := mkw 0xc637a03fedb6a3c0 0x318de80ffb6da8f0 0xfdffe03fffffe3e0 0x7f7ff80ffffff8f8

def z74 : W := mkw 0x004c102080601210 0x0013040820180484 0x4bfc102081e01f1e 0x52ff0408207807c7

def z75 : W := mkw 0x07b3ed9b6c000000 0x01ecfb66db000000 0xb003efdf7e000001 0xac00fbf7df800000

def z76 : W := mkw 0x79ee5ff4d17d5f18 0x5e7b97fd345f57c6 0xeffe1ffcf1fc1f1f 0xfbff87ff3c7f07c7

def z77 : W := mkw 0x01bbdd8000000000 0x006ef76000000000 0x00bfffc000000003 0x802ffff000000000

def z78 : W := mkw 0x05bbdd80ec000000 0x016ef7603b000000 0x70bfffc0fe000003 0x9c2ffff03f800000

def z79 : W := mkw 0x10dd77efbeef7ffd 0x84375dfbefbbdfff 0xffffffffffffffff 0xffffffffffffffff

def z80 : W := mkw 0x2922ee8d351ce949 0x0a48bba34d473a52 0xa402ee1c701ce001 0x2900bb871c073800

def z81 : W := mkw 0xc86e1a34d1febbd8 0x721b868d347faef6 0xeffe1e3cf1ffffff 0x7bff878f3c7fffff

def z82 : W := mkw 0x0037802201b28280 0x000de008806ca0a0 0x0dffe02301ffe3e0 0x437ff808c07ff8f8

def z83 : W := mkw 0x39ffdfe28bfbdeb4 0x8e7ff7f8a2fef7ad 0x5fffffe38fffffff 0xd7fffff8e3ffffff

def z84 : W := mkw 0x023fb83bc0000000 0x008fee0ef0000000 0xe0bffe3ff0000003 0x782fff8ffc000000

def z85 : W := mkw 0x000046c000094c00 0x000011b000025300 0x0ec3ffc0001ffc03 0x83b0fff00007ff00

def z86 : W := mkw 0x000044c026014425 0x0000113009805109 0x100001c00e000000 0x8400007003800000

def z87 : W := mkw 0x17ff9932c8e21290 0x85ffe64cb23884a4 0x003c000001e00000 0x000f000000780000

def z88 : W := mkw 0x3833824001dbdc00 0x0e0ce0900076f700 0x0effe00001fffc00 0x03bff800007fff00

def z89 : W := mkw 0xc277a03f8bb6a3f4 0xb09de80fe2eda8fd 0xddffe03f8fffe3fc 0x777ff80fe3fff8ff

def z90 : W := mkw 0x39885fc036495c2d 0x0e6217f00d92570b 0x72001fc0fe001c1f 0x9c8007f03f800707

def z91 : W := mkw 0x4237a03f01340300 0x108de80fc04d00c0 0x8dffe03f01fc0300 0x637ff80fc07f00c0

def z92 : W := mkw 0x05887fcdfe0d6d6d 0x01621ff37f835b5b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z93 : W := mkw 0x10c857c0be495c3d 0x843215f02f92570f 0x72001fc0fe001c1f 0x9c8007f03f800707

def z94 : W := mkw 0xc222e6dd371ded6d 0x3088b9b74dc77b5b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z95 : W := mkw 0x078c7dbbec000000 0x01e31f6efb000000 0xf0001ffffe000003 0xfc0007ffff800000

def z96 : W := mkw 0x47bffdbfed340300 0x11efff6ffb4d00c0 0xfdfffffffffc0303 0xff7fffffffff00c0

def z97 : W := mkw 0xc7bfb93fc9b6a3c0 0x31efee4ff26da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z98 : W := mkw 0xd7fffdffeff7b7f4 0xb5ffff7ffbfdedfd 0xffffffffffffffff 0xffffffffffffffff

def z99 : W := mkw 0x3191c5c20a83c4a4 0x8c64717082a0f129 0x1001e1c30e03e0e0 0x84007870c380f838

def z100 : W := mkw 0x004400228a2002b4 0x80110008a28800ad 0x510000238e0003fc 0x54400008e38000ff

def z101 : W := mkw 0x0000200d3604216d 0x000008034d81085b 0xf100003ffe0003fc 0x7c40000fff8000ff

def z102 : W := mkw 0x486e1830c1701210 0x521b860c305c0484 0x003c000001e00000 0x000f000000780000

def z103 : W := mkw 0x10dd112288e21290 0x84374448a23884a4 0x003c000001e00000 0x000f000000780000

def z104 : W := mkw 0x058045802c000000 0x016011600b000000 0x100001c00e000000 0x8400007003800000

def z105 : W := mkw 0x8211a00b0082a0c0 0x20846802c020a830 0x0001e0030003e0e0 0x00007800c000f838

def z106 : W := mkw 0x39dd5fe28aeb5eb4 0x8e7757f8a2bad7ad 0x5bfd1fe38fe31fff 0xd6ff47f8e3f8c7ff

def z107 : W := mkw 0x0000648924000000 0x0000192249000000 0xa002ee1c70000001 0x2800bb871c000000

def z108 : W := mkw 0x0204203b00000000 0x0081080ec0000000 0x8000003f00000000 0x6000000fc0000000

def z109 : W := mkw 0xc000000401b6a3c0 0x30000001006da8f0 0x0d40000001ffe3e0 0x03500000007ff8f8

def z110 : W := mkw 0x0011000000820000 0x0004400000208000 0x08fd000001e30000 0x023f40000078c000

def z111 : W := mkw 0x1099114000c31400 0x042644500030c500 0x0afd11c001e31c02 0x82bf44700078c700

def z112 : W := mkw 0x486a1a14d15c1918 0x521a868534570646 0xe6021e1cf01c1c1f 0x398087873c070707

def z113 : W := mkw 0x0000668d340c6949 0x000019a34d031a52 0xadc3ee3f701fe3e1 0x6b70fb8fdc07f8f8

def z114 : W := mkw 0x07bffdbbed928000 0x01efff6efb64a000 0xfcffffffffffe003 0xff3ffffffffff800

def z115 : W := mkw 0x3191e5c92683e465 0x0c64797249a0f919 0x1001e1c30e03e0e0 0x84007870c380f838

def z116 : W := mkw 0xc237a23f11beabc8 0x308de88fc46faaf2 0xeffffe3ff1ffffff 0x7bffff8ffc7fffff

def z117 : W := mkw 0x17fffdfbeee316b4 0x85ffff7efbb8c5ad 0xfbffffffffe31fff 0xfefffffffff8c7ff

def z118 : W := mkw 0x0000200900002040 0x0000080240000810 0x0001e0030003e0e0 0x00007800c000f838

def z119 : W := mkw 0x0722ec9964000000 0x01c8bb2659000000 0xa002ee1c70000001 0x2800bb871c000000

def z120 : W := mkw 0x0237a03b00a20280 0x008de80ec02880a0 0x89ffe03f01e303e0 0x627ff80fc078c0f8

def z121 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z122 : W := mkw 0x0237803200000000 0x008de00c80000000 0x003c000000000000 0x000f000000000000

def z123 : W := mkw 0x8211a00f0086a1c0 0x20846803c021a870 0x8dc3e03f001fe3e0 0x6370f80fc007f8f8

def z124 : W := mkw 0x0644203bee2002b4 0x8191080efb8800ad 0xf100003ffe0003fc 0x7c40000fff8000ff

def z125 : W := mkw 0x4037003601b60380 0x100dc00d806d80e0 0x8dff003f01ff03e0 0x637fc00fc07fc0f8

def z126 : W := mkw 0x0000220d360c296d 0x000008834d830a5b 0xffc21e3ffe1c1fff 0x7ff0878fff8707ff

def z127 : W := mkw 0x08487ecdf64d7d7d 0x42121fb37d935f5f 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z128 : W := mkw 0x10dd13669aef7ffd 0x843744d9a6bbdfff 0x5ffd11e38ffffffe 0xd7ff4478e3ffffff

def z129 : W := mkw 0x39ffdfe289fbde90 0x8e7ff7f8a27ef7a4 0x0effffc001fffc03 0x83bffff0007fff00

def z130 : W := mkw 0x082a5ec001595c00 0x020a97b000565700 0x0effffc001fffc03 0x83bffff0007fff00

def z131 : W := mkw 0x48400204117c1b18 0x52100081045f06c6 0x0f40000001fc1f1c 0x03d00000007f07c7

def z132 : W := mkw 0x12ffb17b8ae316b4 0x84bfec5ee2b8c5ad 0xdbfff1ff8fe31ffe 0xf6fffc7fe3f8c7ff

def z133 : W := mkw 0xc215a03f00a6a3c0 0x3085680fc029a8f0 0x8101e03f0003e3e0 0x6040780fc000f8f8

def z134 : W := mkw 0x3800024413dffd6d 0x0e00009104f7ff5b 0x0f40000001fffffc 0x03d00000007fffff

def z135 : W := mkw 0x380066cd37dffd6d 0x0e0019b34df7ff5b 0xffc3ffffffffffff 0xfff0ffffffffffff

def z136 : W := mkw 0x3fbbffcb2ddbdc00 0x0feefff2cb76f700 0x1effffc30ffffc03 0x87bffff0c3ffff00

def z137 : W := mkw 0x40660034d1340318 0x5019800d344d00c6 0xedfe003cf1fc031c 0x7b7f800f3c7f00c7

def z138 : W := mkw 0x0000000400040100 0x0000000100010040 0x8dc2003c001c0300 0x6370800f000700c0

def z139 : W := mkw 0x000064c926016465 0x0000193249805919 0x1001e1c30e03e0e0 0x84007870c380f838

def z140 : W := mkw 0x49ffdfb4d17c1b18 0x527ff7ed345f06c6 0xeffffffcf1fc1f1f 0xfbffffff3c7f07c7

def z141 : W := mkw 0x17fffdbbece21290 0x85ffff6efb3884a4 0xf0bfffffffe00003 0xfc2ffffffff80000

def z142 : W := mkw 0x3fbffffbeddbdc00 0x0feffffefb76f700 0xfefffffffffffc03 0xffbfffffffffff00

def z143 : W := mkw 0x07bffffffe0d6d6d 0x01efffffff835b5b 0xfffffffffe1fffff 0xffffffffff87ffff

def z144 : W := mkw 0x4000000401340300 0x10000001004d00c0 0x0d40000001fc0300 0x03500000007f00c0

def z145 : W := mkw 0x39fbdfc08bdbdc34 0x8e7ef7f022f6f70d 0x5effffc08ffffc1f 0x97bffff023ffff07

def z146 : W := mkw 0x0000020000080800 0x0000008000020200 0x0ec21e00001c1c03 0x03b0878000070700

def z147 : W := mkw 0x3dbbdfc0eddbdc00 0x0f6ef7f03b76f700 0x7effffc0fffffc03 0x9fbffff03fffff00

def z148 : W := mkw 0x0000204d3605256d 0x000008134d81495b 0xfbc111fffe031ffe 0xfef0447fff80c7ff

def z149 : W := mkw 0x07fffdbbec601210 0x01ffff6efb180484 0xfbffffffffe01f1f 0xfefffffffff807c7

def z150 : W := mkw 0x3800024001dbdc00 0x0e0000900076f700 0x0e40000001fffc00 0x03900000007fff00

def z151 : W := mkw 0x08220a0001180800 0x0208828000460200 0x04020e00001c0001 0x0100838000070000

def z152 : W := mkw 0x0033e6cd379fed6d 0x000cf9b34de7fb5b 0xffffffffffffffff 0xffffffffffffffff

def z153 : W := mkw 0x0722ec9964000000 0x01c8bb2659000000 0xf083fffffe000003 0xfc20ffffff800000

def z154 : W := mkw 0x104400628ae316b4 0x84110018a2b8c5ad 0x5b4000238fe31ffc 0x56d00008e3f8c7ff

def z155 : W := mkw 0x58ff1b76dbff1fbc 0xd63fc6ddb6ffc7ef 0xffff1fffffff1fff 0xffffc7ffffffc7ff

def z156 : W := mkw 0xc237e6ff37bfefed 0x308df9bfcdeffbfb 0xffffffffffffffff 0xffffffffffffffff

def z157 : W := mkw 0x58dd13669bff1fbc 0xd63744d9a6ffc7ef 0x5ffd11e38fff1ffe 0xd7ff4478e3ffc7ff

def z158 : W := mkw 0xc244203fd02423d8 0x7091080ff40908f6 0xe100003ff00003fc 0x7840000ffc0000ff

def z159 : W := mkw 0x07bfddb2ec000000 0x01eff76cbb000000 0x703c1fc0fe000003 0x9c0f07f03f800000

def z160 : W := mkw 0x0fffffbbfc481818 0x43ffffeeff120606 0xf2bffffffe001c1f 0xfcafffffff800707

def z161 : W := mkw 0x062e383bec000000 0x018b8e0efb000000 0xf0be1e3ffe000003 0x7c2f878fff800000

def z162 : W := mkw 0xc7bffdbfec2423c0 0x31efff6ffb0908f0 0xf1bffffffe0003e3 0xfc6fffffff8000f8

def z163 : W := mkw 0x0000004000010400 0x0000001000004100 0x0ac111c000031c02 0x82b044700000c700

def z164 : W := mkw 0xc237a03b01b2a2c0 0x308de80ec06ca8b0 0x003de00301e3e0e0 0x000f7800c078f838

def z165 : W := mkw 0x07bffffbfe094c2d 0x01effffeff82530b 0xf2bffffffe001c1f 0xfcafffffff800707

def z166 : W := mkw 0x07bfb93bc8000000 0x01efee4ef2000000 0x80bfe03f00000000 0x602ff80fc0000000

def z167 : W := mkw 0xc244203f8a2423f4 0xb091080fe28908fd 0xd100003f8e0003fc 0x7440000fe38000ff

def z168 : W := mkw 0xc840020411febbd8 0x72100081047faef6 0x0f40000001fffffc 0x03d00000007fffff

def z169 : W := mkw 0xc237803201b28280 0x308de00c806ca0a0 0x003c000001e00000 0x000f000000780000

def z170 : W := mkw 0x1091014000830400 0x042440500020c100 0x000101c000030000 0x800040700000c000

def z171 : W := mkw 0x486e1a74d37d7f7d 0x521b869d34df5fdf 0xeffe1e3cf1ffffff 0x7bff878f3c7fffff

def z172 : W := mkw 0x0004002288000000 0x00010008a2000000 0x500000238e000000 0x54000008e3800000

def z173 : W := mkw 0x00dd11228a2002b4 0x80374448a28800ad 0x51bd11e38e0003fe 0xd46f4478e38000ff

def z174 : W := mkw 0xc20466ff362d6fed 0x308119bfcd8b5bfb 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z175 : W := mkw 0x0000000000000000 0x0000000000000000 0x4bc0102080001f1e 0x52f00408200007c7

def z176 : W := mkw 0x0722eedd760d6d6d 0x01c8bbb75d835b5b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z177 : W := mkw 0xfa37a27f01ffffc0 0x3e8de89fc07ffff0 0x8fffe03f01ffffe0 0x63fff80fc07ffff8

def z178 : W := mkw 0xc7bffdbfed14a140 0x31efff6ffb452850 0xf4bffffffe1ce003 0xfd2fffffff873800

def z179 : W := mkw 0x1091010208820080 0x8424404082208020 0x0000000000000000 0x0000000000000000

def z180 : W := mkw 0xca7ffefff7fffffd 0x729fffbffdffffff 0xffffffffffffffff 0xffffffffffffffff

def z181 : W := mkw 0x0091010208000000 0x0024404082000000 0x100101c30e000000 0x84004070c3800000

def z182 : W := mkw 0x11bbddc000c31400 0x046ef7700030c500 0x0affffc001e31c03 0x82bffff00078c700

def z183 : W := mkw 0x4fffffbffd7c1b18 0x53ffffefff5f06c6 0xfffffffffffc1f1f 0xffffffffffff07c7

def z184 : W := mkw 0x39c85fc08a495c34 0x8e7217f02292570d 0x52001fc08e001c1f 0x948007f023800707

def z185 : W := mkw 0x39fbdfc0d1dbdc18 0x4e7ef7f03476f706 0x6effffc0f1fffc1f 0x9bbffff03c7fff07

def z186 : W := mkw 0x0000000000000000 0x0000000000000000 0xe0821e3cf0000003 0x7820878f3c000000

def z187 : W := mkw 0x486e7ebdf57c7b59 0x521b9faf7d5f1ed6 0xeffefe3cf1fcff1f 0x7bffbf8f3c7f3fc7

def z188 : W := mkw 0x000066cd360d6d6d 0x000019b34d835b5b 0xf602ffdcfe1cfc1f 0xbd80bff73f873f07

def z189 : W := mkw 0x39bbdfc411dfdd08 0x0e6ef7f10477f742 0xeffffffcf1ffff1f 0xfbffffff3c7fffc7

def z190 : W := mkw 0x0791e58b2c000000 0x01e47962cb000000 0xf083fffffe000003 0xfc20ffffff800000

def z191 : W := mkw 0x0000000000a20280 0x00000000002880a0 0x0940000001e303e0 0x025000000078c0f8

def z192 : W := mkw 0x03bffdbb00000000 0x00efff6ec0000000 0x80bfffff00000003 0xe02fffffc0000000

def z193 : W := mkw 0x0000024000094c00 0x0000009000025300 0x0e400000001ffc00 0x039000000007ff00

def z194 : W := mkw 0x00000204100c0908 0x0000008104030242 0xa4020e1c701c0001 0x290083871c070000

def z195 : W := mkw 0x3899134001dbdc00 0x0e2644d00076f700 0x0efd11c001fffc02 0x83bf4470007fff00

def z196 : W := mkw 0x082a7ecd375d7d6d 0x020a9fb34dd75f5b 0xffffffffffffffff 0xffffffffffffffff

def z197 : W := mkw 0x380046c001dbdc00 0x0e0011b00076f700 0x0ec3ffc001fffc03 0x83b0fff0007fff00

def z198 : W := mkw 0x10dd57e28aeb5eb4 0x843755f8a2bad7ad 0x5fffffe38fffffff 0xd7fffff8e3ffffff

def z199 : W := mkw 0x10c877cdbe4d7d7d 0x84321df36f935f5f 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z200 : W := mkw 0x000064cd26056565 0x0000193349815959 0x9dc3e1ff0e1fe3e0 0xe770f87fc387f8f8

def z201 : W := mkw 0x4044203df624237d 0x5011080f7d8908df 0xf100003ffe0003fc 0x7c40000fff8000ff

def z202 : W := mkw 0xc27fb03f81f6b3d0 0x309fec0fe07dacf4 0xcffff03f81fffffe 0x73fffc0fe07fffff

def z203 : W := mkw 0x0022000001100000 0x0008800000440000 0x0cfe000001fc0000 0x033f8000007f0000

def z204 : W := mkw 0x0044202fbe2423fd 0x8011080bef8908ff 0xf100003ffe0003fc 0x7c40000fff8000ff

def z205 : W := mkw 0x082a1a04115c1908 0x020a868104570642 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z206 : W := mkw 0xc237a03f37b6a3ed 0x308de80fcdeda8fb 0xfdffe03fffffe3fc 0x7f7ff80ffffff8ff

def z207 : W := mkw 0x486e1a30d1781a18 0x521b868c345e0686 0x623c1e00f1e01c1f 0x188f07803c780707

def z208 : W := mkw 0x4644203ffc240318 0x5191080fff0900c6 0xf100003ffe00031c 0x7c40000fff8000c7

def z209 : W := mkw 0x07aafd99ec000000 0x01eabf667b000000 0xf002ffdcfe000003 0xbc00bff73f800000

def z210 : W := mkw 0x002e7cb9e4000000 0x000b9f2e79000000 0xf0bffffffe000003 0xfc2fffffff800000

def z211 : W := mkw 0x482a1a14515c1908 0x520a868514570642 0xaefe1e1c71fc1c03 0x2bbf87871c7f0700

def z212 : W := mkw 0x4022001401140100 0x1008800500450040 0x8402001c001c0000 0x2100800700070000

def z213 : W := mkw 0x000066c926096c65 0x000019b249825b19 0x1ec3ffc30e1ffce3 0x87b0fff0c387ff38

def z214 : W := mkw 0x10dd13669aef1fbc 0x843744d9a6bbc7ef 0xffff1fffffff1fff 0xffffc7ffffffc7ff

def z215 : W := mkw 0x10dd75ebaee376f5 0x84375d7aebb8ddbd 0x5bfdf1e38fe3fffe 0xd6ff7c78e3f8ffff

def z216 : W := mkw 0x10d101420ae316b4 0x8434405082b8c5ad 0x1b4101c30fe31ffc 0x86d04070c3f8c7ff

def z217 : W := mkw 0x01bbfd8924000000 0x006eff6249000000 0xf0bffffffe000003 0xfc2fffffff800000

def z218 : W := mkw 0x8215a02b00a2a2c0 0x2085680ac028a8b0 0x09fde02301e3e3e0 0x427f7808c078f8f8

def z219 : W := mkw 0x39bbddc001d3d400 0x0e6ef7700074f500 0x003de1c001e3e000 0x800f78700078f800

def z220 : W := mkw 0xc200201d00042140 0x3080080740010850 0x8000001c00000000 0x2000000700000000

def z221 : W := mkw 0x0000000410040108 0x0000000104010042 0xe100003cf000031c 0x7840000f3c0000c7

def z222 : W := mkw 0x009d112288000000 0x00274448a2000000 0x50bd11e38e000002 0xd42f4478e3800000

def z223 : W := mkw 0x002e7efdf60d6d6d 0x000b9fbf7d835b5b 0xfffffffffe1fffff 0xffffffffff87ffff

def z224 : W := mkw 0x486e1a34d17c1b18 0x521b868d345f06c6 0xa43e0e1c71fc0001 0x290f83871c7f0000

def z225 : W := mkw 0x10dd316fbee737fd 0x84374c5befb9cdff 0xfbfd11ffffe31ffe 0xfeff447ffff8c7ff

def z226 : W := mkw 0x486e1a74d37d1f3c 0x521b869d34df47cf 0xffff1fffffff1fff 0xffffc7ffffffc7ff

def z227 : W := mkw 0x39c85fc0d0495c18 0x4e7217f034125706 0x62001fc0f0001c1f 0x988007f03c000707

def z228 : W := mkw 0x07bf9932c8000000 0x01efe64cb2000000 0x003c000000000000 0x000f000000000000

def z229 : W := mkw 0x0000020010080808 0x0000008004020202 0x62001e00f0001c1f 0x188007803c000707

def z230 : W := mkw 0x3fbf9932c9d29000 0x0fefe64cb274a400 0x003c000001e00000 0x000f000000780000

def z231 : W := mkw 0x10d911428ac314b4 0x84364450a2b0c52d 0x520111c38e031cfe 0x94804470e380c73f

def z232 : W := mkw 0x0015002200a20280 0x00054008802880a0 0x003c000001e00000 0x000f000000780000

def z233 : W := mkw 0x0000648d3604216d 0x000019234d81085b 0xf183fffffe0003ff 0xfc60ffffff8000ff

def z234 : W := mkw 0x000064c926016465 0x0000193249805919 0x5bc1f1e38e03fffe 0xd6f07c78e380ffff

def z235 : W := mkw 0x05ae5db0ec000000 0x016b976c3b000000 0xf0be1ffcfe000003 0xfc2f87ff3f800000

def z236 : W := mkw 0x01bbdd8001928000 0x006ef7600064a000 0x0cffffc001ffe003 0x833ffff0007ff800

def z237 : W := mkw 0x000000041204216d 0x000000010481085b 0x01000000000003fc 0x00400000000000ff

def z238 : W := mkw 0x0000000000000000 0x0000000000000000 0x09c10023000303e0 0x42704008c000c0f8

def z239 : W := mkw 0x0022081040000000 0x0008820410000000 0xa0020e1c70000001 0x280083871c000000

def z240 : W := mkw 0x01bfdda288000000 0x006ff768a2000000 0x50bfffe38e000003 0xd42ffff8e3800000

def z241 : W := mkw 0x1040004002e316b4 0x8410001000b8c5ad 0x0b40000001e31ffc 0x02d000000078c7ff

def z242 : W := mkw 0xc722ec9d6514a140 0x31c8bb2759452850 0xa402ee1c701ce001 0x2900bb871c073800

def z243 : W := mkw 0x004000008a000034 0x801000002280000d 0x500000008e00001c 0x1400000023800007

def z244 : W := mkw 0x0000024012094c2d 0x000000900482530b 0x0200000000001c1c 0x0080000000000707

def z245 : W := mkw 0xc237803201b28280 0x308de00c806ca0a0 0x09fd002301e303e0 0x427f4008c078c0f8

def z246 : W := mkw 0x000066cd360d6d6d 0x000019b34d835b5b 0xb403efdf7e1fe0e1 0xad00fbf7df87f838

def z247 : W := mkw 0x3988190000401000 0x0e62064000100400 0x0000000000000000 0x0000000000000000

def z248 : W := mkw 0x2f22ee996518c800 0x0bc8bba659463200 0xa402ee1c701ce001 0x2900bb871c073800

def z249 : W := mkw 0x3199d5c000c3d400 0x0c6675700030f500 0x0afdf1c001e3fc02 0x82bf7c700078ff00

def z250 : W := mkw 0x0015006202a306a4 0x0005401880a8c1a9 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z251 : W := mkw 0x5fffffffffff1fbc 0xd7ffffffffffc7ef 0xffffffffffff1fff 0xffffffffffffc7ff

def z252 : W := mkw 0x10cc11628a6116b4 0x84330458a29845ad 0x530011e38e001ffe 0xd4c00478e38007ff

def z253 : W := mkw 0xfbbfffff01ffffc0 0x3eefffffc07ffff0 0x8fffffff01ffffe3 0xe3ffffffc07ffff8

def z254 : W := mkw 0x1040024412ef7ffd 0x8410009104bbdfff 0x0f40000001fffffc 0x03d00000007fffff

def z255 : W := mkw 0x060464bbec000000 0x0181192efb000000 0xf083fffffe000003 0xfc20ffffff800000

def z256 : W := mkw 0xc204203f01b6a3c0 0x3081080fc06da8f0 0x8d40003f01ffe3e0 0x6350000fc07ff8f8

def z257 : W := mkw 0x39ffdfe081fbde10 0x0e7ff7f8207ef784 0x4fffffe081ffff1f 0xd3fffff8207fffc7

def z258 : W := mkw 0x39bbffcd35dffd49 0x0e6efff34d77ff52 0xaeffffdc71fffc03 0xabbffff71c7fff00

def z259 : W := mkw 0x1099114002c31424 0x0426445000b0c509 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z260 : W := mkw 0x3fbbffd965dbdc00 0x0feefff65976f700 0xaeffffdc71fffc03 0xabbffff71c7fff00

def z261 : W := mkw 0xc23fb83fc1b6a3c0 0x308fee0ff06da8f0 0xedfffe3ff1ffe3e3 0x7b7fff8ffc7ff8f8

def z262 : W := mkw 0x0000668d360c696d 0x000019a34d831a5b 0xf502ee3ffe1ce3fd 0x7d40bb8fff8738ff

def z263 : W := mkw 0x1099110000c21000 0x0426444000308400 0x003c000001e00000 0x000f000000780000

def z264 : W := mkw 0xd2ff91728bf396b4 0xb4bfe45ca2fce5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z265 : W := mkw 0xc215203f00a623c0 0x3085480fc02988f0 0x89fd003f01e303e0 0x627f400fc078c0f8

def z266 : W := mkw 0x18ff1b628bfb1eb4 0x863fc6d8a2fec7ad 0x5fff1fe38fff1fff 0xd7ffc7f8e3ffc7ff

def z267 : W := mkw 0x58ff1972cbf316b4 0xd63fc65cb2fcc5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z268 : W := mkw 0x006e1830c0601210 0x001b860c30180484 0xebfe1e3cf1e01f1f 0x7aff878f3c7807c7

def z269 : W := mkw 0x082e1a30c1581800 0x020b868c30560600 0xeefe1e3cf1fc1c03 0x7bbf878f3c7f0700

def z270 : W := mkw 0x000046c036094c2d 0x000011b00d82530b 0x7ec3ffc0fe1ffc1f 0x9fb0fff03f87ff07

def z271 : W := mkw 0xc237e6ff01bfefc0 0x308df9bfc06ffbf0 0x8fffffff01ffffe3 0xe3ffffffc07ffff8

def z272 : W := mkw 0x0033a00d0196a140 0x000ce8034065a850 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z273 : W := mkw 0x0237e4bb24000000 0x008df92ec9000000 0xf0bffffffe000003 0xfc2fffffff800000

def z274 : W := mkw 0x0600200b2c000000 0x01800802cb000000 0x100000030e000000 0x04000000c3800000

def z275 : W := mkw 0x486e1a30c1781a10 0x521b868c305e0684 0x0efe1e0001fc1c03 0x03bf8780007f0700

def z276 : W := mkw 0x10dd11628ae316b4 0x84374458a2b8c5ad 0x103d01c30fe300e0 0x840f4070c3f8c038

def z277 : W := mkw 0x10dd112288e21290 0x84374448a23884a4 0x09fd002301e303e0 0x427f4008c078c0f8

def z278 : W := mkw 0x00081800c0000000 0x0002060030000000 0x60001e00f0000003 0x180007803c000000

def z279 : W := mkw 0xc277a03fd1b6a3d8 0x709de80ff46da8f6 0xedffe03ff1ffe3fc 0x7b7ff80ffc7ff8ff

def z280 : W := mkw 0x0015202f00a623c0 0x0005480bc02988f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z281 : W := mkw 0x07bffdfbee016465 0x01efff7efb805919 0xf0bffffffe03e0e3 0xfc2fffffff80f838

def z282 : W := mkw 0x060466fffe0d6d6d 0x018119bfff835b5b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z283 : W := mkw 0x0000468000084800 0x000011a000021200 0x0402ee00001ce001 0x0100bb8000073800

def z284 : W := mkw 0x3ffffffbeffbdeb4 0x8ffffffefbfef7ad 0xffffffffffffffff 0xffffffffffffffff

def z285 : W := mkw 0x000064cd3605656d 0x000019334d81595b 0xf101e1fffe03e3fc 0xfc40787fff80f8ff

def z286 : W := mkw 0x37bffdfbec83c400 0x0defff7efb20f100 0xf0bffffffe03e003 0xfc2fffffff80f800

def z287 : W := mkw 0x109911420ac314a4 0x8426445082b0c529 0x1afd11c30fe31ce2 0x86bf4470c3f8c738

def z288 : W := mkw 0x482e1a34017c1b00 0x120b868d005f06c0 0x8ffe1e3c01fc1f03 0x63ff878f007f07c0

def z289 : W := mkw 0x39bfdfe289dbdc00 0x0e6ff7f8a276f700 0x5effffe38ffffc03 0xd7bffff8e3ffff00

def z290 : W := mkw 0x4840000001701210 0x52100000005c0484 0x0000000001e00000 0x0000000000780000

def z291 : W := mkw 0x07bffdbbec000000 0x01efff6efb000000 0xa03eee1c70000001 0x280fbb871c000000

def z292 : W := mkw 0x082a180001501000 0x020a860000540400 0x003c000001e00000 0x000f000000780000

def z293 : W := mkw 0x4026003001300200 0x1009800c004c0080 0x003c000001e00000 0x000f000000780000

def z294 : W := mkw 0x2fbfffbbed18c800 0x0befffeefb463200 0xf4bffffffe1ce003 0xfd2fffffff873800

def z295 : W := mkw 0x10dd75ebaee316b4 0x84375d7aebb8c5ad 0xfbffffffffe31fff 0xfefffffffff8c7ff

def z296 : W := mkw 0x0000004002016465 0x0000001000805919 0x000000000003e0e0 0x000000000000f838

def z297 : W := mkw 0x10c8110088401010 0x8432044022100404 0x0000000000000000 0x0000000000000000

def z298 : W := mkw 0x8200a0090000a040 0x2080280240002810 0x0000e0000000e000 0x0000380000003800

def z299 : W := mkw 0x000066c936096c6d 0x000019b24d825b1b 0x7201ffc3fe03fcff 0x9c807ff0ff80ff3f

def z300 : W := mkw 0x8211e6cf368feded 0x208479b3cda3fb7b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z301 : W := mkw 0xc237a03b01b28280 0x308de80ec06ca0a0 0x80bfe03f01e00000 0x602ff80fc0780000

def z302 : W := mkw 0x58ff1b36d9fe1b98 0xd63fc6cdb67f86e6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z303 : W := mkw 0x382a1a4001dbdc00 0x0e0a86900076f700 0x0efe1e0001fffc03 0x03bf8780007fff00

def z304 : W := mkw 0x00bf1932c8000000 0x002fc64cb2000000 0xf0bf1ffffe000003 0xfc2fc7ffff800000

def z305 : W := mkw 0x000044c000014400 0x0000113000005100 0x0001e1c00003e000 0x800078700000f800

def z306 : W := mkw 0x0015002200000000 0x0005400880000000 0x00bd002300000000 0x402f4008c0000000

def z307 : W := mkw 0x086a1a00d1581818 0x421a868034560606 0x6efe1e00f1fc1c1f 0x1bbf87803c7f0707

def z308 : W := mkw 0x000046c4360d4d2d 0x000011b10d83534b 0xffc21ffcfe1c1f1f 0xfff087ff3f8707c7

def z309 : W := mkw 0x482e1a34d11c0908 0x520b868d34470242 0xe4be1e3cf01c0003 0x792f878f3c070000

def z310 : W := mkw 0x3791e5cb2c83c400 0x0de47972cb20f100 0x1001e1c30e03e000 0x84007870c380f800

def z311 : W := mkw 0x0000000001928000 0x000000000064a000 0x0c40000001ffe000 0x03100000007ff800

def z312 : W := mkw 0x0000004002010424 0x0000001000804109 0x520011c08e001c1e 0x9480047023800707

def z313 : W := mkw 0x00000244120d6d6d 0x0000009104835b5b 0x5fc111e38e1ffffe 0xd7f04478e387ffff

def z314 : W := mkw 0x48400244137d7f7d 0x5210009104df5fdf 0x0f40000001fffffc 0x03d00000007fffff

def z315 : W := mkw 0x4e6e3a3ffd7c1b18 0x539b8e8fff5f06c6 0xfffe1e3ffffc1f1f 0x7fff878fffff07c7

def z316 : W := mkw 0x02bfb13b88000000 0x00afec4ee2000000 0xd0bff1ff8e000002 0xf42ffc7fe3800000

def z317 : W := mkw 0x406e103481741310 0x101b840d205d04c4 0xcffe103c81fc1f1e 0x73ff840f207f07c7

def z318 : W := mkw 0x39aa5fc001595c00 0x0e6a97f000565700 0x0efe1fc001fc1c03 0x83bf87f0007f0700

def z319 : W := mkw 0x0237a03b01928000 0x008de80ec064a000 0x8cffe03f01ffe000 0x633ff80fc07ff800

def z320 : W := mkw 0x07bfffbffc0c6949 0x01efffefff031a52 0xf4bffffffe1ce003 0xfd2fffffff873800

def z321 : W := mkw 0xfbffffff8bfffff4 0xbeffffffe2fffffd 0xdfffffff8fffffff 0xf7ffffffe3ffffff

def z322 : W := mkw 0xc222801001108000 0x3088a00400442000 0x0000000000000000 0x0000000000000000

def z323 : W := mkw 0x39bb994001d39400 0x0e6ee6500074e500 0x0afd11c001e31c02 0x82bf44700078c700

def z324 : W := mkw 0x08485ec0f6495c3d 0x421217b03d92570f 0x72001fc0fe001c1f 0x9c8007f03f800707

def z325 : W := mkw 0x39bbffc925dbdc00 0x0e6efff24976f700 0xfefffffffffffc03 0xffbfffffffffff00

def z326 : W := mkw 0xc204003200200280 0x3081000c800800a0 0x0000000000000000 0x0000000000000000

def z327 : W := mkw 0x104066cd36ef7ffd 0x841019b34dbbdfff 0xffc3ffffffffffff 0xfff0ffffffffffff

def z328 : W := mkw 0x11ffdde28ae316b4 0x847ff778a2b8c5ad 0x5bffffe38fe31fff 0xd6fffff8e3f8c7ff

def z329 : W := mkw 0xc237a03f002423c0 0x308de80fc00908f0 0x81bfe03f000003e0 0x606ff80fc00000f8

def z330 : W := mkw 0x0000220d100c2948 0x0000088344030a52 0xefc3fe3ff01fffff 0x7bf0ff8ffc07ffff

def z331 : W := mkw 0x059d5da2ec000000 0x01675768bb000000 0x70bd1fe3fe000003 0xdc2f47f8ff800000

def z332 : W := mkw 0xc0000004002423c0 0x30000001000908f0 0x01000000000003e0 0x00400000000000f8

def z333 : W := mkw 0x0604203ffe04216d 0x0181080fff81085b 0xf100003ffe0003fc 0x7c40000fff8000ff

def z334 : W := mkw 0xd2fff7ffbffffffd 0xb4bffdffefffffff 0xffffffffffffffff 0xffffffffffffffff

def z335 : W := mkw 0x0033c6c0019bcc00 0x000cf1b00066f300 0x0effffc001fffc03 0x83bffff0007fff00

def z336 : W := mkw 0x38dd13628bfbdeb4 0x8e3744d8a2fef7ad 0x5ffd11e38ffffffe 0xd7ff4478e3ffffff

def z337 : W := mkw 0xd2dd317f8ae737f4 0xb4b74c5fe2b9cdfd 0xdbfd11ff8fe31ffe 0xf6ff447fe3f8c7ff

def z338 : W := mkw 0x07bfb93bec000000 0x01efee4efb000000 0xf03c003ffe000000 0x7c0f000fff800000

def z339 : W := mkw 0x39ff99628bf396b4 0x8e7fe658a2fce5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z340 : W := mkw 0x07bbfd8b2c000000 0x01eeff62cb000000 0x10bfffc30e000003 0x842ffff0c3800000

def z341 : W := mkw 0x083b9a0001da9800 0x020ee6800076a600 0x0efffe0001fffc03 0x03bfff80007fff00

def z342 : W := mkw 0x05881900c8000000 0x0162064032000000 0x0000000000000000 0x0000000000000000

def z343 : W := mkw 0x31bbddc00083c400 0x0c6ef7700020f100 0x00bfffc00003e003 0x802ffff00000f800

def z344 : W := mkw 0xdaffbb7fdbffbffc 0xf6bfeedff6ffefff 0xffffffffffffffff 0xffffffffffffffff

def z345 : W := mkw 0x17fffdfbee411434 0x85ffff7efb90450d 0xf2bffffffe001c1f 0xfcafffffff800707

def z346 : W := mkw 0xc237e4ff27b7e7e5 0x308df93fc9edf9f9 0x9dffe1ff0fffe3e0 0xe77ff87fc3fff8f8

def z347 : W := mkw 0x79ffdff0c1fbde10 0x5e7ff7fc307ef784 0x0effffc001fffc03 0x83bffff0007fff00

def z348 : W := mkw 0x0700e48924000000 0x01c0392249000000 0x0000e00000000000 0x0000380000000000

def z349 : W := mkw 0x29bbdf800118c800 0x0a6ef7e000463200 0x04bfffc0001ce003 0x812ffff000073800

def z350 : W := mkw 0x000046c4360d6d6d 0x000011b10d835b5b 0x7f401fc0fe1fffff 0x9fd007f03f87ffff

def z351 : W := mkw 0x31b3c5c00193c400 0x0c6cf1700064f100 0x0cffe1c001ffe000 0x833ff870007ff800

def z352 : W := mkw 0x39bbdfc003dbdc24 0x0e6ef7f000f6f709 0x5fffffe38fffffff 0xd7fffff8e3ffffff

def z353 : W := mkw 0x5840024413ff1fbc 0xd610009104ffc7ef 0x0f40000001ff1ffc 0x03d00000007fc7ff

def z354 : W := mkw 0x00000204100c0908 0x0000008104030242 0x0f400000001c1f1c 0x03d00000000707c7

def z355 : W := mkw 0xc000200d01b6a3c0 0x30000803406da8f0 0x8dc3e03f01ffe3e0 0x6370f80fc07ff8f8

def z356 : W := mkw 0x4026203d01342340 0x1009880f404d08d0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z357 : W := mkw 0x39ff992289f29290 0x8e7fe648a27ca4a4 0x003c000001e00000 0x000f000000780000

def z358 : W := mkw 0x0011800000828000 0x000460000020a000 0x0001e0000003e000 0x000078000000f800

def z359 : W := mkw 0x104c106082e316b4 0x8413041820b8c5ad 0x4bfc102081e31ffe 0x52ff04082078c7ff

def z360 : W := mkw 0x39bbffcd01dffd40 0x0e6efff34077ff50 0x8fffffff01ffffe3 0xe3ffffffc07ffff8

def z361 : W := mkw 0x292ade800158d800 0x0a4ab7a000563600 0x0efefe0001fcfc03 0x03bfbf80007f3f00

def z362 : W := mkw 0x01885d8000000000 0x0062176000000000 0x00001fc000000003 0x800007f000000000

def z363 : W := mkw 0x87bffdbbec82a0c0 0x21efff6efb20a830 0xf0bffffffe03e0e3 0xfc2fffffff80f838

def z364 : W := mkw 0x0722ee9d740c6949 0x01c8bba75d031a52 0xa402ee1c701ce001 0x2900bb871c073800

def z365 : W := mkw 0x3fbfffffffdffd6d 0x0feffffffff7ff5b 0xffffffffffffffff 0xffffffffffffffff

def z366 : W := mkw 0x0000668d340c6949 0x000019a34d031a52 0xf483fffffe1ce003 0xfd20ffffff873800

def z367 : W := mkw 0xc604203fec2423c0 0x3181080ffb0908f0 0xf100003ffe0003e0 0x7c40000fff8000f8

def z368 : W := mkw 0x79bbdfd451dfdd08 0x5e6ef7f51477f742 0xaeffffdc71fffc03 0xabbffff71c7fff00

def z369 : W := mkw 0x39bbdf8001dad800 0x0e6ef7e00076b600 0x043eee0001fce001 0x010fbb80007f3800

def z370 : W := mkw 0x0000004002010424 0x0000001000804109 0x100101c30e0300e0 0x84004070c380c038

def z371 : W := mkw 0x4004003400240300 0x1001000d000900c0 0x8100003c00000300 0x6040000f000000c0

def z372 : W := mkw 0x00000204100c6949 0x0000008104031a52 0x04000000001ce000 0x0100000000073800

def z373 : W := mkw 0xfbbf993201f29280 0x3eefe64c807ca4a0 0x003c000001e00000 0x000f000000780000

def z374 : W := mkw 0x109165cb2e8364e5 0x84245972cba0d939 0x1001e1c30e03e0e0 0x84007870c380f838

def z375 : W := mkw 0x484c1224917c1b18 0x52130489245f06c6 0x4ffc102081fc1f1e 0x53ff0408207f07c7

def z376 : W := mkw 0x002a180000000000 0x000a860000000000 0x00be1e0000000003 0x002f878000000000

def z377 : W := mkw 0x58ff7fffffff7ffd 0xd63fdfffffffdfff 0xffffffffffffffff 0xffffffffffffffff

def z378 : W := mkw 0x3922cec001dbdc00 0x0e48b3b00076f700 0x0e42ee0001fffc01 0x0390bb80007fff00

def z379 : W := mkw 0x0000224d360d6d6d 0x000008934d835b5b 0xff40003ffe1ffffc 0x7fd0000fff87ffff

def z380 : W := mkw 0x3800000001d29000 0x0e0000000074a400 0x0000000001e00000 0x0000000000780000

def z381 : W := mkw 0x0033800001928000 0x000ce0000064a000 0x003c000001e00000 0x000f000000780000

def z382 : W := mkw 0xd277a07f03f7b7f4 0xb49de81fc0fdedfd 0x8fffe03f01fffffc 0x63fff80fc07fffff

def z383 : W := mkw 0x402e1834c1340300 0x100b860d304d00c0 0xedfe1e3cf1fc0303 0x7b7f878f3c7f00c0

def z384 : W := mkw 0x0008100000401000 0x0002040000100400 0x0afc100001e01c02 0x02bf040000780700

def z385 : W := mkw 0x0000000400042140 0x0000000100010850 0x0d400000001fe3e0 0x035000000007f8f8

def z386 : W := mkw 0xcfffffbffdfebbd8 0x73ffffefff7faef6 0xffffffffffffffff 0xffffffffffffffff

def z387 : W := mkw 0x79ffdff6dbffdfbc 0xde7ff7fdb6fff7ef 0xffffffffffffffff 0xffffffffffffffff

def z388 : W := mkw 0x069d313bec000000 0x01a74c4efb000000 0xf0bd11fffe000002 0xfc2f447fff800000

def z389 : W := mkw 0x0000204d02052564 0x0000081340814959 0xdfc3f1ff8e1ffffe 0xf7f0fc7fe387ffff

def z390 : W := mkw 0x10bb914001d39400 0x042ee4500074e500 0x0efff1c001fffc02 0x83bffc70007fff00

def z391 : W := mkw 0x0726ecbbec000000 0x01c9bb2efb000000 0xf002ee3ffe000001 0x7c00bb8fff800000

def z392 : W := mkw 0x000046c036094c2d 0x000011b00d82530b 0x7bc11fe3fe031fff 0xdef047f8ff80c7ff

def z393 : W := mkw 0x39bfdff0c1dbdc00 0x0e6ff7fc3076f700 0xeefffffcf1fffc03 0xfbbfffff3c7fff00

def z394 : W := mkw 0x10d911408ac31434 0x8436445022b0c50d 0x5afd11c08fe31c1e 0x96bf447023f8c707

def z395 : W := mkw 0x39bbdd8001d29000 0x0e6ef7600074a400 0x00bfffc001e00003 0x802ffff000780000

def z396 : W := mkw 0x4ffffdbbed701210 0x53ffff6efb5c0484 0xf0bfffffffe00003 0xfc2ffffffff80000

def z397 : W := mkw 0x000066cd360d6d6d 0x000019b34d835b5b 0x1f41e1c30e1ffffc 0x87d07870c387ffff

def z398 : W := mkw 0x2922eecd371ded6d 0x0a48bbb34dc77b5b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z399 : W := mkw 0x48400204117c1b18 0x52100081045f06c6 0xefc21e3cf1fc1f1f 0x7bf0878f3c7f07c7

def z400 : W := mkw 0x40260234113c0b08 0x1009808d044f02c2 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z401 : W := mkw 0x10d9114002e316b4 0x8436445000b8c5ad 0x0bfd11c001e31ffe 0x82ff44700078c7ff

def z402 : W := mkw 0x0211a00b00000000 0x00846802c0000000 0x0001e00300000000 0x00007800c0000000

def z403 : W := mkw 0x1040000000e21290 0x84100000003884a4 0x0000000001e00000 0x0000000000780000

def z404 : W := mkw 0x39bbdfc413dffd6d 0x0e6ef7f104f7ff5b 0x0fffffc001ffffff 0x83fffff0007fffff

def z405 : W := mkw 0x0722881040000000 0x01c8a20410000000 0x0000000000000000 0x0000000000000000

def z406 : W := mkw 0x17ddf5ebaee316b4 0x85f77d7aebb8c5ad 0x5bfdf1e38fe31ffe 0xd6ff7c78e3f8c7ff

def z407 : W := mkw 0x484066cd377d7f7d 0x521019b34ddf5fdf 0xffc3ffffffffffff 0xfff0ffffffffffff

def z408 : W := mkw 0x7840024411ffdf18 0x5e100091047ff7c6 0x0f40000001ffff1c 0x03d00000007fffc7

def z409 : W := mkw 0x402666fd373d6f6d 0x100999bf4dcf5bdb 0xffffffffffffffff 0xffffffffffffffff

def z410 : W := mkw 0x0000448000000000 0x0000112000000000 0x0083ffc000000003 0x8020fff000000000

def z411 : W := mkw 0x07bffdbbec000000 0x01efff6efb000000 0x103de1c30e000000 0x840f7870c3800000

def z412 : W := mkw 0x18c81b40da491c3c 0xc63206d03692470f 0x72001fc0fe001c1f 0x9c8007f03f800707

def z413 : W := mkw 0x47fffdbffc240318 0x51ffff6fff0900c6 0xf1bffffffe00031f 0xfc6fffffff8000c7

def z414 : W := mkw 0x10ff91628bf396b4 0x843fe458a2fce5ad 0x5ffff1e38ffffffe 0xd7fffc78e3ffffff

def z415 : W := mkw 0xc237a03f01b6a3c0 0x308de80fc06da8f0 0x843ee01c01fce000 0x210fb807007f3800

def z416 : W := mkw 0x4037803401b68300 0x100de00d006da0c0 0x8dffe03c01ffe300 0x637ff80f007ff8c0

def z417 : W := mkw 0x10cc11608a611634 0x843304582298458d 0x5bfc11e08fe01f1e 0xd6ff047823f807c7

def z418 : W := mkw 0x07bffffbec094c00 0x01effffefb025300 0xfefffffffe1ffc03 0xffbfffffff87ff00

def z419 : W := mkw 0x486e5ef4d17d5f18 0x521b97bd345f57c6 0xeffffffcf1ffff1f 0xfbffffff3c7fffc7

def z420 : W := mkw 0x79ff9b34d1fe9b18 0x5e7fe6cd347fa6c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z421 : W := mkw 0x08481800c0401010 0x4212060030100404 0x0000000000000000 0x0000000000000000

def z422 : W := mkw 0xc222e69d351ce949 0x3088b9a74d473a52 0xa402ee1c701ce001 0x2900bb871c073800

def z423 : W := mkw 0x0022800001108000 0x0008a00000442000 0x0402e000001ce000 0x0100b80000073800

def z424 : W := mkw 0x8200200b000020c0 0x20800802c0000830 0x00000003000000e0 0x00000000c0000038

def z425 : W := mkw 0x1000004000c31400 0x040000100030c500 0x0a40000001e31c00 0x029000000078c700

def z426 : W := mkw 0x79fbdfc411ffdf18 0x5e7ef7f1047ff7c6 0x0fffffc001ffff1f 0x83fffff0007fffc7

def z427 : W := mkw 0x2933ce80019ac800 0x0a4cf3a00066b200 0x0cffee0001ffe001 0x033ffb80007ff800

def z428 : W := mkw 0x0799fd8bec000000 0x01e67f62fb000000 0x7001ffc3fe000003 0x9c007ff0ff800000

def z429 : W := mkw 0x0237a03f00042140 0x008de80fc0010850 0x8dffe03f001fe3e0 0x637ff80fc007f8f8

def z430 : W := mkw 0x07bffdbbeca20280 0x01efff6efb2880a0 0xf9ffffffffe303e3 0xfe7ffffffff8c0f8

def z431 : W := mkw 0xc226203f013423c0 0x3089880fc04d08f0 0x8dfe003f01fc03e0 0x637f800fc07f00f8

def z432 : W := mkw 0x086e1a30d0481818 0x421b868c34120606 0xe2be1e3cf0001c1f 0x78af878f3c000707

def z433 : W := mkw 0xeb22ee9d011ce940 0x3ac8bba740473a50 0x8402ee1c001ce001 0x2100bb8700073800

def z434 : W := mkw 0xfbbfb93f01f6b3c0 0x3eefee4fc07dacf0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z435 : W := mkw 0x002e1830c0000000 0x000b860c30000000 0x003c000000000000 0x000f000000000000

def z436 : W := mkw 0x4822081041100000 0x5208820410440000 0x0000000000000000 0x0000000000000000

def z437 : W := mkw 0xc7bffdbbedb28280 0x31efff6efb6ca0a0 0xf0bfffffffe00003 0xfc2ffffffff80000

def z438 : W := mkw 0x4040000410240318 0x50100001040900c6 0x010000000000031c 0x00400000000000c7

def z439 : W := mkw 0x0048100080401010 0x0012040020100404 0x4200100080001c1e 0x1080040020000707

def z440 : W := mkw 0x00040030c0000000 0x0001000c30000000 0xe000003cf0000000 0x7800000f3c000000

def z441 : W := mkw 0x0800020001581800 0x0200008000560600 0x0e40000001fc1c00 0x03900000007f0700

def z442 : W := mkw 0x39bfdfe201fbde80 0x0e6ff7f8807ef7a0 0x0fffffe301ffffe3 0xc3fffff8c07ffff8

def z443 : W := mkw 0x2922cec00119cc00 0x0a48b3b000467300 0x0ec3ffc0001ffc03 0x83b0fff00007ff00

def z444 : W := mkw 0x40440030c0200210 0x5011000c30080084 0x0000000000000000 0x0000000000000000

def z445 : W := mkw 0x10d501628aa306b4 0x84354058a2a8c1ad 0x510101e38e0303fc 0xd4404078e380c0ff

def z446 : W := mkw 0xf800024401ffffc0 0x3e000091007ffff0 0x0f40000001ffffe0 0x03d00000007ffff8

def z447 : W := mkw 0x486e1a34d17c1b18 0x521b868d345f06c6 0x0f7c000001fc1f1c 0x03df0000007f07c7

def z448 : W := mkw 0x109101420a8304a4 0x8424405082a0c129 0x5bc111e38e031ffe 0xd6f04478e380c7ff

def z449 : W := mkw 0x0004002200200280 0x00010008800800a0 0x01000023000003e0 0x40400008c00000f8

def z450 : W := mkw 0x3999dfc000cbdc00 0x0e6677f00032f700 0x0201ffc00003fc03 0x80807ff00000ff00

def z451 : W := mkw 0xca22aa1d511ca948 0x7288aa8754472a52 0xa402ee1c701ce001 0x2900bb871c073800

def z452 : W := mkw 0x002e1a34d00c0908 0x000b868d34030242 0xeffe1e3cf01c1f1f 0x7bff878f3c0707c7

def z453 : W := mkw 0x10dd316f8ae737f4 0x84374c5be2b9cdfd 0xdffff1ff8ffffffe 0xf7fffc7fe3ffffff

def z454 : W := mkw 0x08081a0000481800 0x0202068000120600 0x02001e0000001c03 0x0080078000000700

def z455 : W := mkw 0x0088110088000000 0x0022044022000000 0x500011c08e000002 0x9400047023800000

def z456 : W := mkw 0x3991c7c001dbdc00 0x0e6471f00076f700 0x0e41e1c001fffc00 0x83907870007fff00

def z457 : W := mkw 0x005500228aa202b4 0x80154008a2a880ad 0x59fd00238fe303fc 0x567f4008e3f8c0ff

def z458 : W := mkw 0x0000000000000000 0x0000000000000000 0x508111e38e000002 0xd4204478e3800000

def z459 : W := mkw 0xc7bfffffffbfefed 0x31efffffffeffbfb 0xffffffffffffffff 0xffffffffffffffff

def z460 : W := mkw 0x39ffffefbffffffd 0x8e7ffffbefffffff 0xffffffffffffffff 0xffffffffffffffff

def z461 : W := mkw 0xc204203f362423ed 0x3081080fcd8908fb 0xf100003ffe0003fc 0x7c40000fff8000ff

def z462 : W := mkw 0x17bffdfbee8304a4 0x85efff7efba0c129 0xf0bffffffe0300e3 0xfc2fffffff80c038

def z463 : W := mkw 0x39aadfc00159dc00 0x0e6ab7f000567700 0x0602ffc0001cfc03 0x8180bff000073f00

def z464 : W := mkw 0x10dd112288e21290 0x84374448a23884a4 0x50bd11e38fe00002 0xd42f4478e3f80000

def z465 : W := mkw 0x004c106082611634 0x001304182098458d 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z466 : W := mkw 0x000064c926010424 0x0000193249804109 0xfbc3fffffe031fff 0xfef0ffffff80c7ff

def z467 : W := mkw 0x000046c4100d4d08 0x000011b104035342 0xefc3fffcf01fff1f 0xfbf0ffff3c07ffc7

def z468 : W := mkw 0xbbbbffcb01dbfcc0 0x2eeefff2c076ff30 0x0effffc301fffce3 0x83bffff0c07fff38

def z469 : W := mkw 0x8211800200828080 0x208460008020a020 0x0000000000000000 0x0000000000000000

def z470 : W := mkw 0x486e5ef4f77d5f3d 0x521b97bd3ddf57cf 0xfffe1ffcfffc1f1f 0xffff87ff3fff07c7

def z471 : W := mkw 0xc737ecbf65b6a3c0 0x31cdfb2fd96da8f0 0xadffee3f71ffe3e1 0x6b7ffb8fdc7ff8f8

def z472 : W := mkw 0xc226a03d0134a340 0x3089a80f404d28d0 0x8dfee03c01fce300 0x637fb80f007f38c0

def z473 : W := mkw 0x8237a03b0082a0c0 0x208de80ec020a830 0x80bfe03f0003e0e0 0x602ff80fc000f838

def z474 : W := mkw 0x3840024003fbdeb4 0x8e10009000fef7ad 0x0f40000001fffffc 0x03d00000007fffff

def z475 : W := mkw 0x486e7ebdf57c1b18 0x521b9faf7d5f06c6 0xfffffffffffc1f1f 0xffffffffffff07c7

def z476 : W := mkw 0xc237803601b68380 0x308de00d806da0e0 0x8dfe003c01fc0300 0x637f800f007f00c0

def z477 : W := mkw 0x48620a14517c1b18 0x52188285145f06c6 0xaf420e1c71fc1f1d 0x2bd083871c7f07c7

def z478 : W := mkw 0x79bfdff401ffdf00 0x1e6ff7fd007ff7c0 0x8ffffffc01ffff03 0xe3ffffff007fffc0

def z479 : W := mkw 0x06040032c8000000 0x0181000cb2000000 0x0000000000000000 0x0000000000000000

def z480 : W := mkw 0x0004002000200200 0x0001000800080080 0x09fc002001e00300 0x427f0008007800c0

def z481 : W := mkw 0xc237e6bf35beebc9 0x308df9afcd6fbaf2 0xadffee3f71ffe3e1 0x6b7ffb8fdc7ff8f8

def z482 : W := mkw 0x79fffffdf7ffff7d 0x5e7fffff7dffffdf 0xffffffffffffffff 0xffffffffffffffff

def z483 : W := mkw 0x08481a04d04c1918 0x4212068134130646 0xefc21e3cf01c1f1f 0x7bf0878f3c0707c7

def z484 : W := mkw 0xc222a01d01b6a3c0 0x3088a807406da8f0 0x8d42e01c01ffe3e0 0x2350b807007ff8f8

def z485 : W := mkw 0x786e1a74d1ffdf18 0x5e1b869d347ff7c6 0xeffe1e3cf1ffff1f 0x7bff878f3c7fffc7

def z486 : W := mkw 0x4f22ee9d751c0908 0x53c8bba75d470242 0xa402ee1c701c0001 0x2900bb871c070000

def z487 : W := mkw 0x109501620aa306a4 0x8425405882a8c1a9 0x19fd01e30fe303e0 0xc67f4078c3f8c0f8

def z488 : W := mkw 0x01bbffcd360d6d6d 0x006efff34d835b5b 0xfffffffffe1fffff 0xffffffffff87ffff

def z489 : W := mkw 0x79ff9930c1f29210 0x5e7fe64c307ca484 0x003c000001e00000 0x000f000000780000

def z490 : W := mkw 0x109d116288c31400 0x04274458a230c500 0x5afd11e38fe31c02 0xd6bf4478e3f8c700

def z491 : W := mkw 0xc226a03f0134a3c0 0x3089a80fc04d28f0 0x8502e03f001ce3e0 0x6140b80fc00738f8

def z492 : W := mkw 0x0000448024000000 0x0000112009000000 0x70001fc0fe000003 0x9c0007f03f800000

def z493 : W := mkw 0x486e1830c1701210 0x521b860c305c0484 0xe0be1e3cf1e00003 0x782f878f3c780000

def z494 : W := mkw 0xc2bfb13f89b6a3c0 0x30afec4fe26da8f0 0xddfff1ff8fffe3e2 0xf77ffc7fe3fff8f8

def z495 : W := mkw 0x300000400083c400 0x0c0000100020f100 0x000000000003e000 0x000000000000f800

def z496 : W := mkw 0x0737ecbb64000000 0x01cdfb2ed9000000 0xa0bfee3f70000001 0x682ffb8fdc000000

def z497 : W := mkw 0x109d116200e31680 0x042744588038c5a0 0x0bfd11e301e31fe2 0xc2ff4478c078c7f8

def z498 : W := mkw 0x108001400a010424 0x8420005002804109 0x100001c00e000000 0x8400007003800000

def z499 : W := mkw 0x280002000118c800 0x0a00008000463200 0x04000000001ce000 0x0100000000073800

def z500 : W := mkw 0x39fbdfc003fbdeb4 0x8e7ef7f000fef7ad 0x0fffffc001ffffff 0x83fffff0007fffff

def z501 : W := mkw 0x109d11628a8304a4 0x84274458a2a0c129 0x50bd11e38e0300e2 0xd42f4478e380c038

def z502 : W := mkw 0x1088114000411400 0x0422045000104500 0x020011c000001c02 0x8080047000000700

def z503 : W := mkw 0x004c10228a6012b4 0x80130408a29804ad 0x5bfc10238fe01ffe 0x56ff0408e3f807ff

def z504 : W := mkw 0x318045c000014400 0x0c60117000005100 0x000001c000000000 0x8000007000000000

def z505 : W := mkw 0x07bffdbffe04216d 0x01efff6fff81085b 0xf1bffffffe0003ff 0xfc6fffffff8000ff

def z506 : W := mkw 0xc3bffdbf01b6a3c0 0x30efff6fc06da8f0 0x8dffffff01ffe3e3 0xe37fffffc07ff8f8

def z507 : W := mkw 0x3191e7cd368fed6d 0x0c6479f34da3fb5b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z508 : W := mkw 0x0791e5cb2e016465 0x01e47972cb805919 0x1001e1c30e03e0e0 0x84007870c380f838

def z509 : W := mkw 0x39bbffc927dbfc65 0x0e6efff249f6ff19 0x1effffc30ffffce3 0x87bffff0c3ffff38

def z510 : W := mkw 0x00400000022002b4 0x80100000008800ad 0x01000000000003fc 0x00400000000000ff

def z511 : W := mkw 0x000000003600002d 0x000000000d80000b 0x70000000fe00001c 0x1c0000003f800007

def z512 : W := mkw 0xc237a27f13bfefed 0x308de89fc4effbfb 0x8fffe03f01fffffc 0x63fff80fc07fffff

def z513 : W := mkw 0x000066cd360d6d6d 0x000019b34d835b5b 0xf3001ffffe001fff 0xfcc007ffff8007ff

def z514 : W := mkw 0x0000200924000000 0x0000080249000000 0xf000003ffe000000 0x7c00000fff800000

def z515 : W := mkw 0x10dd11228ae212b4 0x84374448a2b884ad 0x513c00238fe003fc 0x544f0008e3f800ff

def z516 : W := mkw 0x39bbdfc20bdbdca4 0x8e6ef7f082f6f729 0x1effffc30ffffce3 0x87bffff0c3ffff38

def z517 : W := mkw 0x487f9a34d1fe9b18 0x521fe68d347fa6c6 0xeffffe3cf1ffff1f 0x7bffff8f3c7fffc7

def z518 : W := mkw 0x39bb9b0001da9800 0x0e6ee6c00076a600 0x0efe1e0001fc1c03 0x03bf8780007f0700

def z519 : W := mkw 0x3bbffffb01dbdc00 0x0eeffffec076f700 0x8effffff01fffc03 0xe3bfffffc07fff00

def z520 : W := mkw 0x0000200d34042149 0x000008034d010852 0xa000001c70000000 0x280000071c000000

def z521 : W := mkw 0x0026003000000000 0x0009800c00000000 0x80be003c00000000 0x602f800f00000000

def z522 : W := mkw 0x00000244120d0d2c 0x000000910483434b 0xffc31ffffe1f1fff 0xfff0c7ffff87c7ff

def z523 : W := mkw 0x484c1a34d06c1b18 0x5213068d341b06c6 0xe3001e3cf0001f1f 0x78c0078f3c0007c7

def z524 : W := mkw 0x3fbffffbec495c00 0x0feffffefb125700 0xf2bffffffe001c03 0xfcafffffff800700

def z525 : W := mkw 0x39b3cfc0019bcc00 0x0e6cf3f00066f300 0x0403efc0001fe001 0x8100fbf00007f800

def z526 : W := mkw 0x000046c000094c00 0x000011b000025300 0x02001fc000001c03 0x808007f000000700

def z527 : W := mkw 0x10c811408a411434 0x843204502290450d 0x5bc111e38e031ffe 0xd6f04478e380c7ff

def z528 : W := mkw 0x0040000000601210 0x0010000000180484 0x0b40000001e01f1c 0x02d00000007807c7

def z529 : W := mkw 0x39bb9b4001dbdc00 0x0e6ee6d00076f700 0x0e7c000001fffc00 0x039f0000007fff00

def z530 : W := mkw 0x05885fc0fe094c2d 0x016217f03f82530b 0x72001fc0fe001c1f 0x9c8007f03f800707

def z531 : W := mkw 0x48220a14511c0908 0x5208828514470242 0xefc21e3cf01c1f1f 0x7bf0878f3c0707c7

def z532 : W := mkw 0x10dd116288e31690 0x84374458a238c5a4 0x0afd11c001e31c02 0x82bf44700078c700

def z533 : W := mkw 0x39bbdfc037dbdc2d 0x0e6ef7f00df6f70b 0x7effffc0fffffc1f 0x9fbffff03fffff07

def z534 : W := mkw 0xc211a00f01b6a3c0 0x30846803c06da8f0 0x0d41e00301ffe3e0 0x03507800c07ff8f8

def z535 : W := mkw 0x39887fcd364d7d6d 0x0e621ff34d935f5b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z536 : W := mkw 0x0000648924000000 0x0000192249000000 0x1001e1c30e000000 0x84007870c3800000

def z537 : W := mkw 0x0000000002000024 0x0000000000800009 0x510000238e0003fc 0x54400008e38000ff

def z538 : W := mkw 0x58ff1932c9f21290 0xd63fc64cb27c84a4 0x003c000001e00000 0x000f000000780000

def z539 : W := mkw 0x15c85dc0ee411434 0x857217703b90450d 0x72001fc0fe001c1f 0x9c8007f03f800707

def z540 : W := mkw 0x4a7fba3fd17c1b18 0x529fee8ff45f06c6 0xeffffe3ff1fc1f1f 0x7bffff8ffc7f07c7

def z541 : W := mkw 0x2100c4800000c000 0x0840312000003000 0x0000e0000000e000 0x0000380000003800

def z542 : W := mkw 0x48226edd771d6d6d 0x52089bb75dc75b5b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z543 : W := mkw 0x40440234d02c0b18 0x5011008d340b02c6 0xefc21e3cf01c1f1f 0x7bf0878f3c0707c7

def z544 : W := mkw 0x48ff1b36d97c1b18 0x523fc6cdb65f06c6 0xffff1ffffffc1f1f 0xffffc7ffffff07c7

def z545 : W := mkw 0x000c102080000000 0x0003040820000000 0x40bc102080000002 0x502f040820000000

def z546 : W := mkw 0x31ddd5e28ae3d6b4 0x8c777578a2b8f5ad 0x5bfdf1e38fe3fffe 0xd6ff7c78e3f8ffff

def z547 : W := mkw 0x404466fdf62d6f7d 0x501119bf7d8b5bdf 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z548 : W := mkw 0x0000200d00042140 0x0000080340010850 0x8100003f000003e0 0x6040000fc00000f8

def z549 : W := mkw 0x3191c7c0008bcc00 0x0c6471f00022f300 0x0ec3ffc0001ffc03 0x83b0fff00007ff00

def z550 : W := mkw 0x0099110000000000 0x0026444000000000 0x00bd11c000000002 0x802f447000000000

def z551 : W := mkw 0x48660a34d13c0b18 0x5219828d344f02c6 0xe5020e3cf01c031d 0x7940838f3c0700c7

def z552 : W := mkw 0x4000001450040108 0x5000000514010042 0xa000001c70000000 0x280000071c000000

def z553 : W := mkw 0x3d885fc0ec495c00 0x0f6217f03b125700 0x72001fc0fe001c03 0x9c8007f03f800700

def z554 : W := mkw 0xd0dd11668bf7b7f4 0xb4374459a2fdedfd 0x5ffd11e38ffffffe 0xd7ff4478e3ffffff

def z555 : W := mkw 0x009d77efbe0d6d6d 0x00275dfbef835b5b 0xfffffffffe1fffff 0xffffffffff87ffff

def z556 : W := mkw 0x0122cc8000000000 0x0048b32000000000 0x0002ee0000000001 0x0000bb8000000000

def z557 : W := mkw 0x1055006202e316b4 0x8415401880b8c5ad 0x0bfd002301e31ffc 0x42ff4008c078c7ff

def z558 : W := mkw 0x004466efbe2d6ffd 0x801119bbef8b5bff 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z559 : W := mkw 0xfbbbffdd01dffd40 0x3eeefff74077ff50 0x8effffdc01fffc03 0xa3bffff7007fff00

def z560 : W := mkw 0x800000000082a0c0 0x200000000020a830 0x000000000003e0e0 0x000000000000f838

def z561 : W := mkw 0x0000648d24042140 0x0000192349010850 0xfdc3fffffe1fe3e3 0xff70ffffff87f8f8

def z562 : W := mkw 0x004c76edb66d7f7d 0x00131dbb6d9b5fdf 0xffffffffffffffff 0xffffffffffffffff

def z563 : W := mkw 0xfbbfffff37ffffed 0x3eefffffcdfffffb 0xffffffffffffffff 0xffffffffffffffff

def z564 : W := mkw 0xc026003401b6a3c0 0x3009800d006da8f0 0x8dfe003c01ffe3e0 0x637f800f007ff8f8

def z565 : W := mkw 0x000066c924094c00 0x000019b249025300 0xfec3fffffe1ffc03 0xffb0ffffff87ff00

def z566 : W := mkw 0x16dd317beee316b4 0x85b74c5efbb8c5ad 0xfbfd11ffffe31ffe 0xfeff447ffff8c7ff

def z567 : W := mkw 0x40440036da2403bc 0xd011000db68900ef 0xf100003ffe0003fc 0x7c40000fff8000ff

def z568 : W := mkw 0x084c1a20d0681a18 0x42130688341a0686 0x6bfc1e20f1e01f1f 0x5aff07883c7807c7

def z569 : W := mkw 0xc237a03f01b6a3c0 0x308de80fc06da8f0 0x813c003f01e003e0 0x604f000fc07800f8

def z570 : W := mkw 0x7ffffffffdffdf18 0x5fffffffff7ff7c6 0xffffffffffffff1f 0xffffffffffffffc7

def z571 : W := mkw 0x00000244120d6d6d 0x0000009104835b5b 0xefc21e3cf01fffff 0x7bf0878f3c07ffff

def z572 : W := mkw 0x07fffdbbee2002b4 0x81ffff6efb8800ad 0xf1bffffffe0003ff 0xfc6fffffff8000ff

def z573 : W := mkw 0x4fbfffbffd1c0908 0x53efffefff470242 0xf4bffffffe1c0003 0xfd2fffffff870000

def z574 : W := mkw 0x086e1a2081781a10 0x021b8688205e0684 0x4ffe1e2081fc1f1f 0x53ff8788207f07c7

def z575 : W := mkw 0x0795e5bbec000000 0x01e5796efb000000 0xf001e1fffe000000 0xfc00787fff800000

def z576 : W := mkw 0x29004e8000084800 0x0a4013a000021200 0x00000e0000000001 0x0000038000000000

def z577 : W := mkw 0x17fffffffeef7ffd 0x85ffffffffbbdfff 0xffffffffffffffff 0xffffffffffffffff

def z578 : W := mkw 0x39885fc000495c00 0x0e6217f000125700 0x0ec3ffc0001ffc03 0x83b0fff00007ff00

def z579 : W := mkw 0xc233a01d0196a140 0x308ce8074065a850 0x8cffe01c01ffe000 0x233ff807007ff800

def z580 : W := mkw 0x0000200d3604216d 0x000008034d81085b 0xfdc3e03ffe1fe3fc 0x7f70f80fff87f8ff

def z581 : W := mkw 0x18dd1b62daeb1ebc 0xc63746d8b6bac7af 0x7bfd1fe3ffe31fff 0xdeff47f8fff8c7ff

def z582 : W := mkw 0x4f6efebdf57c1b18 0x53dbbfaf7d5f06c6 0xeffefe3cf1fc1f1f 0x7bffbf8f3c7f07c7

def z583 : W := mkw 0x0840020010481818 0x4210008004120606 0x0200000000001c1c 0x0080000000000707

def z584 : W := mkw 0x0637a03bec000000 0x018de80efb000000 0xf0bfe03ffe000000 0x7c2ff80fff800000

def z585 : W := mkw 0x4dee5fb4fd7c1b18 0x537b97ed3f5f06c6 0xfffe1ffcfffc1f1f 0xffff87ff3fff07c7

def z586 : W := mkw 0x10dd11628ae316b4 0x84374458a2b8c5ad 0x0b7c000001e31ffc 0x02df00000078c7ff

def z587 : W := mkw 0x0000648924006041 0x0000192249001810 0x0000e0000000e000 0x0000380000003800

def z588 : W := mkw 0xc237a03f0114a140 0x308de80fc0452850 0x84bfe03f001ce000 0x612ff80fc0073800

def z589 : W := mkw 0x000046c002094c24 0x000011b000825309 0x5fc3ffe38e1fffff 0xd7f0fff8e387ffff

def z590 : W := mkw 0x10dd116080e31610 0x043744582038c584 0x4bfd11e081e31f1e 0xd2ff44782078c7c7

def z591 : W := mkw 0x58ff1b74d1ff1f18 0x563fc6dd347fc7c6 0xefff1ffcf1ff1f1f 0xfbffc7ff3c7fc7c7

def z592 : W := mkw 0x6922ce94511cc908 0x5a48b3a514473242 0xa402ee1c701ce001 0x2900bb871c073800

def z593 : W := mkw 0x17ff9972cae316b4 0x85ffe65cb2b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z594 : W := mkw 0x07bffdfbee010424 0x01efff7efb804109 0xfbfffffffe031fff 0xfeffffffff80c7ff

def z595 : W := mkw 0x2922880001108000 0x0a48a20000442000 0x0000000000000000 0x0000000000000000

def z596 : W := mkw 0xca3fba3f01febbc0 0x328fee8fc07faef0 0x8ffffe3f01ffffe3 0x63ffff8fc07ffff8

def z597 : W := mkw 0x009d11628a010424 0x00274458a2804109 0x5bfd11e38e031ffe 0xd6ff4478e380c7ff

def z598 : W := mkw 0x0000000000000000 0x0000000000000000 0x0cc3e000001fe000 0x0330f8000007f800

def z599 : W := mkw 0x004400628a2106b4 0x80110018a28841ad 0x5bc111e38e031ffe 0xd6f04478e380c7ff

def z600 : W := mkw 0x10dd112288e21290 0x84374448a23884a4 0x4bfc102081e01f1e 0x52ff0408207807c7

def z601 : W := mkw 0x10000040028304a4 0x8400001000a0c129 0x00000000000300e0 0x000000000000c038

def z602 : W := mkw 0xd2ff913289f29290 0xb4bfe44ca27ca4a4 0x003c000001e00000 0x000f000000780000

def z603 : W := mkw 0x000066cd000d6d40 0x000019b340035b50 0x8fc3ffff001fffe3 0xe3f0ffffc007fff8

def z604 : W := mkw 0xca77a23f11febbd8 0x729de88fc47faef6 0x8fffe03f01fffffc 0x63fff80fc07fffff

def z605 : W := mkw 0x0011000200820080 0x0004400080208020 0x00010003000300e0 0x00004000c000c038

def z606 : W := mkw 0x39885fc001dbdc00 0x0e6217f00076f700 0x0e401fc001fffc03 0x839007f0007fff00

def z607 : W := mkw 0x109167cf3e8f6ded 0x842459f3cfa3db7b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z608 : W := mkw 0xd040004403f7b7f4 0xb410001100fdedfd 0x0f40000001fffffc 0x03d00000007fffff

def z609 : W := mkw 0x0222a01900000000 0x0088a80640000000 0x8002e01c00000000 0x2000b80700000000

def z610 : W := mkw 0x0237e6ff360d6d6d 0x008df9bfcd835b5b 0xfffffffffe1fffff 0xffffffffff87ffff

def z611 : W := mkw 0x9291a14b0a83a4e4 0xa4a46852c2a0e939 0x1001e1c30e03e0e0 0x84007870c380f838

def z612 : W := mkw 0x48260a34513c0b08 0x5209828d144f02c2 0xadfe0e3c71fc0301 0x6b7f838f1c7f00c0

def z613 : W := mkw 0xc015002601b6a3c0 0x30054009806da8f0 0x0dfd002301ffe3e0 0x437f4008c07ff8f8

def z614 : W := mkw 0x0000224d120d6d6d 0x0000089344835b5b 0x8fc3e03f001ffffc 0x63f0f80fc007ffff

def z615 : W := mkw 0xfbffffffd1ffffd8 0x7efffffff47ffff6 0xeffffffff1ffffff 0xfbfffffffc7fffff

def z616 : W := mkw 0x01bbdfc000094c00 0x006ef7f000025300 0x0effffc0001ffc03 0x83bffff00007ff00

def z617 : W := mkw 0xffbfffffedffffc0 0x3feffffffb7ffff0 0xffffffffffffffe3 0xfffffffffffffff8

def z618 : W := mkw 0x39bbdfc000495c00 0x0e6ef7f000125700 0x02bfffc000001c03 0x80affff000000700

def z619 : W := mkw 0xca6eba3dd17cbb58 0x729bae8f745f2ed6 0xeffefe3cf1fcff1f 0x7bffbf8f3c7f3fc7

def z620 : W := mkw 0x005d102280e21290 0x00174408a03884a4 0x4bfd102381e31ffe 0x52ff4408e078c7ff

def z621 : W := mkw 0x07bfffbffc0c0908 0x01efffefff030242 0xfffffffffe1c1f1f 0xffffffffff8707c7

def z622 : W := mkw 0x07bf9932c8000000 0x01efe64cb2000000 0xe0be1e3cf0000003 0x782f878f3c000000

def z623 : W := mkw 0x05004c8064000000 0x0140132019000000 0x20000e0070000001 0x080003801c000000

def z624 : W := mkw 0x406e1834d0240318 0x501b860d340900c6 0xe1be1e3cf000031f 0x786f878f3c0000c7

def z625 : W := mkw 0x1040004002e316b4 0x8410001000b8c5ad 0x5bc111e38fe31ffe 0xd6f04478e3f8c7ff

def z626 : W := mkw 0x486e3a3dd17c3b58 0x521b8e8f745f0ed6 0xeffffe3ff1ffffff 0x7bffff8ffc7fffff

def z627 : W := mkw 0x0dc85f80fc481818 0x437217e03f120606 0x72001fc0fe001c1f 0x9c8007f03f800707

def z628 : W := mkw 0x10dd11628a411434 0x84374458a290450d 0x52bd11e38e001c1e 0xd4af4478e3800707

def z629 : W := mkw 0x17bffdfbecc31400 0x05efff7efb30c500 0xfaffffffffe31c03 0xfebffffffff8c700

def z630 : W := mkw 0xeb37eebf01beebc0 0x3acdfbafc06fbaf0 0x8dffee3f01ffe3e1 0x637ffb8fc07ff8f8

def z631 : W := mkw 0xc237e4bf25b6a3c0 0x308df92fc96da8f0 0xfdffffffffffe3e3 0xff7ffffffffff8f8

def z632 : W := mkw 0x18bb1b4001db1c00 0x062ec6d00076c700 0x0eff1fc001ff1c03 0x83bfc7f0007fc700

def z633 : W := mkw 0x404c1034d0641318 0x5013040d341904c6 0xebfc103cf1e01f1e 0x7aff040f3c7807c7

def z634 : W := mkw 0x487f1a36d1fe1b98 0x521fc68db47f86e6 0xefff1e3ff1ff1fff 0x7bffc78ffc7fc7ff

def z635 : W := mkw 0xd2b7a17f0bb7a7e4 0xb4ade85fc2ede9f9 0x9dffe1ff0fffe3e0 0xe77ff87fc3fff8f8

def z636 : W := mkw 0x586e1a74d3ff1fbc 0xd61b869d34ffc7ef 0xeffe1e3cf1ff1fff 0x7bff878f3c7fc7ff

def z637 : W := mkw 0x009d112288a20280 0x00274448a22880a0 0x59fd11e38fe303e2 0xd67f4478e3f8c0f8

def z638 : W := mkw 0xc00066cd37bfefed 0x300019b34deffbfb 0xffc3ffffffffffff 0xfff0ffffffffffff

def z639 : W := mkw 0x50ff11768bf717b4 0x943fc45da2fdc5ed 0xdfff11ff8fff1ffe 0xf7ffc47fe3ffc7ff

def z640 : W := mkw 0xc000000001b28280 0x30000000006ca0a0 0x0000000001e00000 0x0000000000780000

def z641 : W := mkw 0x486e1834d1741318 0x521b860d345d04c6 0xe13c003cf1e0031c 0x784f000f3c7800c7

def z642 : W := mkw 0x0000200926002065 0x0000080249800819 0x100000030e0000e0 0x04000000c3800038

def z643 : W := mkw 0xca7f9832c1f29290 0x729fe60cb07ca4a4 0x003c000001e00000 0x000f000000780000

def z644 : W := mkw 0x39bbdfc001dbdc00 0x0e6ef7f00076f700 0x023c1fc001e01c03 0x808f07f000780700

def z645 : W := mkw 0x08000a0050080808 0x4200028014020202 0x20000e0070000001 0x080003801c000000

def z646 : W := mkw 0x4fff9b36d97c1b18 0x53ffe6cdb65f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z647 : W := mkw 0x10dd57e2beeb5ebd 0x843755f8afbad7af 0x7bfd1fe3ffe31fff 0xdeff47f8fff8c7ff

def z648 : W := mkw 0xfbbfdff201fbde80 0x3eeff7fc807ef7a0 0x0effffc001fffc03 0x83bffff0007fff00

def z649 : W := mkw 0x000066cd360d6d6d 0x000019b34d835b5b 0xaf42ee1c701ffffd 0x2bd0bb871c07ffff

def z650 : W := mkw 0x8791e58b2c82a0c0 0x21e47962cb20a830 0x1001e1c30e03e0e0 0x84007870c380f838

def z651 : W := mkw 0xca37aa3f51beabc8 0x728dea8fd46faaf2 0xadffee3f71ffe3e1 0x6b7ffb8fdc7ff8f8

def z652 : W := mkw 0x07b7e5bb2c000000 0x01edf96ecb000000 0x90bfe1ff0e000000 0xe42ff87fc3800000

def z653 : W := mkw 0xc222a01d0114a140 0x3088a80740452850 0x8dc3e03f001fe3e0 0x6370f80fc007f8f8

def z654 : W := mkw 0x10ff1972cae316b4 0x843fc65cb2b8c5ad 0xfbff1fffffe31fff 0xfeffc7fffff8c7ff

def z655 : W := mkw 0x01bfddb0c0000000 0x006ff76c30000000 0xe0bffffcf0000003 0xf82fffff3c000000

def z656 : W := mkw 0xc204203f002423c0 0x3081080fc00908f0 0x8dc3e03f001fe3e0 0x6370f80fc007f8f8

def z657 : W := mkw 0x09bbdf8001581800 0x026ef7e000560600 0x0effffc001fc1c03 0x83bffff0007f0700

def z658 : W := mkw 0x10c811408ae316b4 0x8432045022b8c5ad 0x5b4011c08fe31ffe 0x96d0047023f8c7ff

def z659 : W := mkw 0xc237a07f03b7a7e4 0x308de81fc0ede9f9 0xdffff1ff8ffffffe 0xf7fffc7fe3ffffff

def z660 : W := mkw 0xd2ffb13f89f6b3d0 0xb4bfec4fe27dacf4 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z661 : W := mkw 0x01bb990000000000 0x006ee64000000000 0x003c000000000000 0x000f000000000000

def z662 : W := mkw 0x109977cd36cf7d6d 0x04265df34db3df5b 0xffffffffffffffff 0xffffffffffffffff

def z663 : W := mkw 0xb391e5cb0083e4c0 0x2ce47972c020f930 0x0001e1c30003e0e0 0x80007870c000f838

def z664 : W := mkw 0xc00000040114a140 0x3000000100452850 0x04000000001ce000 0x0100000000073800

def z665 : W := mkw 0x0600201964000000 0x0180080659000000 0xa000001c70000000 0x280000071c000000

def z666 : W := mkw 0xc7b7e5bf2db6a3c0 0x31edf96fcb6da8f0 0x9dffe1ff0fffe3e0 0xe77ff87fc3fff8f8

def z667 : W := mkw 0x079df5abac000000 0x01e77d6aeb000000 0x50bdf1e38e000002 0xd42f7c78e3800000

def z668 : W := mkw 0x486e1830c1701210 0x521b860c305c0484 0x4bfc102081e01f1e 0x52ff0408207807c7

def z669 : W := mkw 0x0fbfffbbed581800 0x03efffeefb560600 0xfefffffffffc1c03 0xffbfffffffff0700

def z670 : W := mkw 0x486e3a3df77c3b7d 0x521b8e8f7ddf0edf 0xfffe1e3ffffc1fff 0x7fff878fffff07ff

def z671 : W := mkw 0xca7f9a36d1fe9b98 0x729fe68db47fa6e6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z672 : W := mkw 0x0791e7cf3e0d6d6d 0x01e479f3cf835b5b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z673 : W := mkw 0x07bfddb2c8000000 0x01eff76cb2000000 0x00bfffc000000003 0x802ffff000000000

def z674 : W := mkw 0x0000668d340c0908 0x000019a34d030242 0xffc3fffffe1c1f1f 0xfff0ffffff8707c7

def z675 : W := mkw 0x0044002080200210 0x0011000820080084 0x410000208000031c 0x50400008200000c7

def z676 : W := mkw 0x696edeb4d17cdb18 0x5a5bb7ad345f36c6 0xeffefe3cf1fcff1f 0x7bffbf8f3c7f3fc7

def z677 : W := mkw 0x00dd112288601210 0x00374448a2180484 0x5bfd11e38fe01f1e 0xd6ff4478e3f807c7

def z678 : W := mkw 0x001566ef36af6fed 0x000559bbcdabdbfb 0xffffffffffffffff 0xffffffffffffffff

def z679 : W := mkw 0x3191810000828000 0x0c6460400020a000 0x0000000000000000 0x0000000000000000

def z680 : W := mkw 0x486e1834c1741310 0x521b860d305d04c4 0x8dfe003c01fc0300 0x637f800f007f00c0

def z681 : W := mkw 0x3fbfdff2c9dbdc00 0x0feff7fcb276f700 0x0effffc001fffc03 0x83bffff0007fff00

def z682 : W := mkw 0x0791810208000000 0x01e4604082000000 0x0000000000000000 0x0000000000000000

def z683 : W := mkw 0xca7fb83fc1f6b3d0 0x729fee0ff07dacf4 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z684 : W := mkw 0x07bffdbfec042140 0x01efff6ffb010850 0xfdfffffffe1fe3e3 0xff7fffffff87f8f8

def z685 : W := mkw 0xd2bfb17f01f7b7c0 0x34afec5fc07dedf0 0x8ffff1ff01ffffe2 0xe3fffc7fc07ffff8

def z686 : W := mkw 0x58ee1b74db7d1f3c 0xd63b86dd36df47cf 0xfffe1ffcfffc1f1f 0xffff87ff3fff07c7

def z687 : W := mkw 0x15dd5de2eee316b4 0x85775778bbb8c5ad 0x7bfd1fe3ffe31fff 0xdeff47f8fff8c7ff

def z688 : W := mkw 0x4fffffffff7d7f7d 0x53ffffffffdf5fdf 0xffffffffffffffff 0xffffffffffffffff

def z689 : W := mkw 0x0000200d00042140 0x0000080340010850 0x8402e01c001ce000 0x2100b80700073800

def z690 : W := mkw 0x0000468034084809 0x000011a00d021202 0x20000e0070000001 0x080003801c000000

def z691 : W := mkw 0x04000000ec000000 0x010000003b000000 0x70000000fe000000 0x1c0000003f800000

def z692 : W := mkw 0x4fff9932c9701210 0x53ffe64cb25c0484 0x003c000001e00000 0x000f000000780000

def z693 : W := mkw 0xc7bf9932c9b28280 0x31efe64cb26ca0a0 0x003c000001e00000 0x000f000000780000

def z694 : W := mkw 0x48660234117c1b18 0x5219808d045f06c6 0x8ffe003c01fc1f1c 0x63ff800f007f07c7

def z695 : W := mkw 0x92ddb16b8ae3b6f4 0xa4b76c5ae2b8edbd 0x5bfdf1e38fe3fffe 0xd6ff7c78e3f8ffff

def z696 : W := mkw 0x48440234d17c1b18 0x5211008d345f06c6 0xef40003cf1fc1f1c 0x7bd0000f3c7f07c7

def z697 : W := mkw 0x000066c936094c2d 0x000019b24d82530b 0xf283fffffe001c1f 0xfca0ffffff800707

def z698 : W := mkw 0x072efcb9e4000000 0x01cbbf2e79000000 0xe0befe3cf0000003 0x782fbf8f3c000000

def z699 : W := mkw 0x00400000d0000018 0x4010000034000006 0x60000000f000001c 0x180000003c000007

def z700 : W := mkw 0x07bf9932c8000000 0x01efe64cb2000000 0x50bd11e38e000002 0xd42f4478e3800000

def z701 : W := mkw 0x1040004002411434 0x841000100090450d 0x0200000000001c1c 0x0080000000000707

def z702 : W := mkw 0x07bbfd9964000000 0x01eeff6659000000 0xa0bfffdc70000003 0xa82ffff71c000000

def z703 : W := mkw 0xc237803201b28280 0x308de00c806ca0a0 0x0cffe00001ffe000 0x033ff800007ff800

def z704 : W := mkw 0x000066cd340d6d49 0x000019b34d035b52 0xaec3ffdc701ffc03 0xabb0fff71c07ff00

def z705 : W := mkw 0x50dd1176dae717bc 0xd437445db6b9c5ef 0xfbfd11ffffe31ffe 0xfeff447ffff8c7ff

def z706 : W := mkw 0x0191c58000000000 0x0064716000000000 0x0001e1c000000000 0x8000787000000000

def z707 : W := mkw 0xc604203fc82423c0 0x3181080ff20908f0 0x8100003f000003e0 0x6040000fc00000f8

def z708 : W := mkw 0x486e7cf9e7717675 0x521b9f3e79dc5d9d 0x103de1c30fe3e0e0 0x840f7870c3f8f838

def z709 : W := mkw 0xc237a03b01b2a2c0 0x308de80ec06ca8b0 0x0cffe00301ffe0e0 0x033ff800c07ff838

def z710 : W := mkw 0x50dd1172cae316b4 0xd437445cb2b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z711 : W := mkw 0x3dfbdfc0efdbdc34 0x8f7ef7f03bf6f70d 0x7effffc0fffffc1f 0x9fbffff03fffff07

def z712 : W := mkw 0xc637a03f65b6a3c0 0x318de80fd96da8f0 0xadffe03f71ffe3e0 0x6b7ff80fdc7ff8f8

def z713 : W := mkw 0x0000448024000000 0x0000112009000000 0xf0821ffcfe000003 0xfc2087ff3f800000

def z714 : W := mkw 0x39b3c7c001dbdc00 0x0e6cf1f00076f700 0x0effe1c001fffc00 0x83bff870007fff00

def z715 : W := mkw 0x004c74a9a4601210 0x00131d2a69180484 0xfbffffffffe01f1f 0xfefffffffff807c7

def z716 : W := mkw 0x8211a24f128feded 0x20846893c4a3fb7b 0x0f41e003001ffffc 0x03d07800c007ffff

def z717 : W := mkw 0x0033804001938400 0x000ce0100064e100 0x0efff1c001fffc02 0x83bffc70007fff00

def z718 : W := mkw 0x0737ecbb64000000 0x01cdfb2ed9000000 0xf0bffffffe000003 0xfc2fffffff800000

def z719 : W := mkw 0x28000244131ded6d 0x0a00009104c77b5b 0x0f400000001ffffc 0x03d000000007ffff

def z720 : W := mkw 0x0000648924000000 0x0000192249000000 0xfcc3fffffe1fe003 0xff30ffffff87f800

def z721 : W := mkw 0x10dd77afbcee7bd9 0x84375debef3b9ef6 0xa43eee1c71fce001 0x290fbb871c7f3800

def z722 : W := mkw 0x009d112288000000 0x00274448a2000000 0xf0bf1ffffe000003 0xfc2fc7ffff800000

def z723 : W := mkw 0x39c85fc0f6495c3d 0x4e7217f03d92570f 0x72001fc0fe001c1f 0x9c8007f03f800707

def z724 : W := mkw 0xc604203f642423c0 0x3181080fd90908f0 0xa100003f700003e0 0x6840000fdc0000f8

def z725 : W := mkw 0x3ffffdbbedf29290 0x8fffff6efb7ca4a4 0xf0bfffffffe00003 0xfc2ffffffff80000

def z726 : W := mkw 0x07bffdbbec000000 0x01efff6efb000000 0xb03fefdf7e000001 0xac0ffbf7df800000

def z727 : W := mkw 0xfb8c7fff006d7fc0 0x3ee31fffc01b5ff0 0x83001fff00001fe3 0xe0c007ffc00007f8

def z728 : W := mkw 0x48660234117c1b18 0x5219808d045f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z729 : W := mkw 0x17fffdbbece21290 0x85ffff6efb3884a4 0xf9ffffffffe303e3 0xfe7ffffffff8c0f8

def z730 : W := mkw 0x10fb91408bd39434 0x843ee45022f4e50d 0x5efff1c08ffffc1e 0x97bffc7023ffff07

def z731 : W := mkw 0x01bffdabac000000 0x006fff6aeb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z732 : W := mkw 0x39bbdfc001dbdc00 0x0e6ef7f00076f700 0x0e7de1c001fffc00 0x839f7870007fff00

def z733 : W := mkw 0x39bbb90d37d6b16d 0x0e6eee434df5ac5b 0xf13c003fffe003fc 0x7c4f000ffff800ff

def z734 : W := mkw 0x3dbbdfc065dbdc00 0x0f6ef7f01976f700 0x2effffc071fffc03 0x8bbffff01c7fff00

def z735 : W := mkw 0x39c85fc0da495c3c 0xce7217f03692570f 0x72001fc0fe001c1f 0x9c8007f03f800707

def z736 : W := mkw 0x0644203ffe2423fd 0x8191080fff8908ff 0xf100003ffe0003fc 0x7c40000fff8000ff

def z737 : W := mkw 0x083bdec001dbdc00 0x020ef7b00076f700 0x0effffc001fffc03 0x83bffff0007fff00

def z738 : W := mkw 0x07bffdbbedb28280 0x01efff6efb6ca0a0 0xfdffffffffffe3e3 0xff7ffffffffff8f8

def z739 : W := mkw 0x10d501620ae316b4 0x8435405882b8c5ad 0x1bfd01e30fe31ffc 0xc6ff4078c3f8c7ff

def z740 : W := mkw 0x0015002200a20280 0x00054008802880a0 0x0dffe02301ffe3e0 0x437ff808c07ff8f8

def z741 : W := mkw 0x31b3810001928000 0x0c6ce0400064a000 0x0cffe00001ffe000 0x033ff800007ff800

def z742 : W := mkw 0x486e1a34d17c1b18 0x521b868d345f06c6 0xffff1ffffffc1f1f 0xffffc7ffffff07c7

def z743 : W := mkw 0x10d911408ac31434 0x8436445022b0c50d 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z744 : W := mkw 0x47fffdbbec200210 0x51ffff6efb080084 0xf0bffffffe000003 0xfc2fffffff800000

def z745 : W := mkw 0xc204203f022423e4 0x3081080fc08908f9 0xd100003f8e0003fc 0x7440000fe38000ff

def z746 : W := mkw 0x07bffdbbed928000 0x01efff6efb64a000 0xf0bfffffffe00003 0xfc2ffffffff80000

def z747 : W := mkw 0x00ae1930c8000000 0x002b864c32000000 0xf0be1ffcfe000003 0xfc2f87ff3f800000

def z748 : W := mkw 0x006e1a34d06c1b18 0x001b868d341b06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z749 : W := mkw 0x3fbbdfc209dbdc00 0x0feef7f08276f700 0x0effffc001fffc03 0x83bffff0007fff00

def z750 : W := mkw 0x292adec00159dc00 0x0a4ab7b000567700 0x0effffc001fffc03 0x83bffff0007fff00

def z751 : W := mkw 0x58b30b565b9f0dac 0xd62cc2d596e7c36b 0xb4030fdf7e1f00e1 0xad00c3f7df87c038

def z752 : W := mkw 0xd2eab15d8b55b574 0xb4baac5762d56d5d 0xd602f1dc8e1cfc1e 0xb580bc7723873f07

def z753 : W := mkw 0x0000648924002040 0x0000192249000810 0xf083fffffe03e0e3 0xfc20ffffff80f838

def z754 : W := mkw 0x0033800001928000 0x000ce0000064a000 0x0dffe02301ffe3e0 0x437ff808c07ff8f8

def z755 : W := mkw 0x07fffdbbec401010 0x01ffff6efb100404 0xf2bffffffe001c1f 0xfcafffffff800707

def z756 : W := mkw 0x078c7dbbec000000 0x01e31f6efb000000 0xf083fffffe000003 0xfc20ffffff800000

def z757 : W := mkw 0x07bf9b76da0d6d6d 0x01efe6ddb6835b5b 0x0f7c0000001ffffc 0x03df00000007ffff

def z758 : W := mkw 0x3833c6c001dbdc00 0x0e0cf1b00076f700 0x0effffc001fffc03 0x83bffff0007fff00

def z759 : W := mkw 0x0033e48925928000 0x000cf9224964a000 0xfcffffffffffe003 0xff3ffffffffff800

def z760 : W := mkw 0x2fbffdbbed108000 0x0befff6efb442000 0xf0bffffffe000003 0xfc2fffffff800000

def z761 : W := mkw 0x39bbdfc003dbdca4 0x8e6ef7f000f6f729 0x0effffc001fffce3 0x83bffff0007fff38

def z762 : W := mkw 0x0033c680019ac800 0x000cf1a00066b200 0x0cffee0001ffe001 0x033ffb80007ff800

def z763 : W := mkw 0x05aa5d90ec000000 0x016a97643b000000 0xf0021fdcfe000003 0xbc0087f73f800000

def z764 : W := mkw 0xc237a03fc1b6a3c0 0x308de80ff06da8f0 0xedffe03ff1ffe3e0 0x7b7ff80ffc7ff8f8

def z765 : W := mkw 0x486e1a34d17c1b18 0x521b868d345f06c6 0xaf7e0e1c71fc1f1d 0x2bdf83871c7f07c7

def z766 : W := mkw 0x39bbdfc035dbdc09 0x0e6ef7f00d76f702 0x2effffc071fffc03 0x8bbffff01c7fff00

def z767 : W := mkw 0x00338240019bcc00 0x000ce0900066f300 0x0effe00001fffc00 0x03bff800007fff00

def z768 : W := mkw 0x087b9a00d1da9818 0x421ee6803476a606 0x6efffe00f1fffc1f 0x1bbfff803c7fff07

def z769 : W := mkw 0x07b7e5bb2c000000 0x01edf96ecb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z770 : W := mkw 0x402e1a34d13c0b08 0x100b868d344f02c2 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z771 : W := mkw 0x39aa5fc001595c00 0x0e6a97f000565700 0x0effffc001fffc03 0x83bffff0007fff00

def z772 : W := mkw 0x4fd1e78f3d7c1b18 0x53f479e3cf5f06c6 0x1f41e1c30ffc1f1c 0x87d07870c3ff07c7

def z773 : W := mkw 0x06bf393bec000000 0x01afce4efb000000 0xf0bf1ffffe000003 0xfc2fc7ffff800000

def z774 : W := mkw 0x0044202db624237d 0x0011080b6d8908df 0xf100003ffe0003fc 0x7c40000fff8000ff

def z775 : W := mkw 0x079d7dbbec000000 0x01e75f6efb000000 0xf0bd1ffffe000003 0xfc2f47ffff800000

def z776 : W := mkw 0x389957c001dbdc00 0x0e2655f00076f700 0x0effffc001fffc03 0x83bffff0007fff00

def z777 : W := mkw 0x109911420ac314a4 0x8426445082b0c529 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z778 : W := mkw 0x71d5c5f4d0a7c718 0x5c75717d3429f1c6 0xe101e1fcf003e31c 0xf840787f3c00f8c7

def z779 : W := mkw 0x39885fc012495c2d 0x0e6217f00492570b 0x02001fc000001c1f 0x808007f000000707

def z780 : W := mkw 0x39bbdfc001dbdc00 0x0e6ef7f00076f700 0x063effc001fcfc03 0x818fbff0007f3f00

def z781 : W := mkw 0x3e04227beddbdc00 0x0f81089efb76f700 0xfe40003ffffffc00 0x7f90000fffffff00

def z782 : W := mkw 0x004446e28a294eb4 0x801111b8a28a53ad 0x5fc3ffe38e1fffff 0xd7f0fff8e387ffff

def z783 : W := mkw 0x01bfddb2c8000000 0x006ff76cb2000000 0xf0bffffffe000003 0xfc2fffffff800000

def z784 : W := mkw 0xca6e1a36d17c1b98 0x729b868db45f06e6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z785 : W := mkw 0x084c1a24d06c1b18 0x42130689341b06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z786 : W := mkw 0x39bbdfc00bdbdc24 0x8e6ef7f002f6f709 0x1effffc00ffffc03 0x87bffff003ffff00

def z787 : W := mkw 0x0011e4c92683e465 0x0004793249a0f919 0x1001e1c30e03e0e0 0x84007870c380f838

def z788 : W := mkw 0x002246c001194c00 0x000891b000465300 0x0effffc001fffc03 0x83bffff0007fff00

def z789 : W := mkw 0x4004203d00242340 0x1001080f400908d0 0x8100003f000003e0 0x6040000fc00000f8

def z790 : W := mkw 0x1762ecd966e316b4 0x85d8bb3659b8c5ad 0xab42ee1c71e31ffd 0x2ad0bb871c78c7ff

def z791 : W := mkw 0x000066c926094c24 0x000019b249825309 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z792 : W := mkw 0xd295217f0aa727e4 0xb4a5485fc2a9c9f9 0x910101ff0e0303e0 0xe440407fc380c0f8

def z793 : W := mkw 0xc277a03fc1b6a3d0 0x709de80ff06da8f4 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z794 : W := mkw 0x000066cd360d6d6d 0x000019b34d835b5b 0x0f40e000001ffffc 0x03d038000007ffff

def z795 : W := mkw 0x0033800201928080 0x000ce0008064a020 0x0cffe00301ffe0e0 0x033ff800c07ff838

def z796 : W := mkw 0x39bbdf8001dad800 0x0e6ef7e00076b600 0x04bfffc001fce003 0x812ffff0007f3800

def z797 : W := mkw 0x086a1a04d15c1918 0x421a868134570646 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z798 : W := mkw 0xc237c6f237bbcead 0x308df1bc8deef3ab 0x723c1fc0ffe01c1f 0x9c8f07f03ff80707

def z799 : W := mkw 0x10dd13669aef7ffd 0x843744d9a6bbdfff 0x0f7c000001fffffc 0x03df0000007fffff

def z800 : W := mkw 0xc677a03ffdb6a3d8 0x719de80fff6da8f6 0xfdffe03fffffe3fc 0x7f7ff80ffffff8ff

def z801 : W := mkw 0x1791e5cb2e8364e5 0x85e47972cba0d939 0x1001e1c30e03e0e0 0x84007870c380f838

def z802 : W := mkw 0x00338200019a8800 0x000ce0800066a200 0x0efffe0001fffc03 0x03bfff80007fff00

def z803 : W := mkw 0xc86e1a34d17c3bd8 0x721b868d345f0ef6 0xeffe1e3cf1fc1fff 0x7bff878f3c7f07ff

def z804 : W := mkw 0x00081204104c1908 0x0002048104130642 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z805 : W := mkw 0x2966cea28b38cab4 0x8a59b3a8a2ce32ad 0x5502ee238e1ce3fd 0x5540bb88e38738ff

def z806 : W := mkw 0x406e1834c1741310 0x101b860d305d04c4 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z807 : W := mkw 0xc237a03f01b6a3c0 0x308de80fc06da8f0 0x0d7de00301ffe3e0 0x035f7800c07ff8f8

def z808 : W := mkw 0xc204203f242423c0 0x3081080fc90908f0 0xf100003ffe0003e0 0x7c40000fff8000f8

def z809 : W := mkw 0xd840024413ffbffc 0xf610009104ffefff 0x0f40000001fffffc 0x03d00000007fffff

def z810 : W := mkw 0x0000224d120d2d6c 0x0000089344834b5b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z811 : W := mkw 0xc737a83f41b6a3c0 0x31cdea0fd06da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z812 : W := mkw 0x05885d80ec000000 0x016217603b000000 0xf0821ffcfe000003 0xfc2087ff3f800000

def z813 : W := mkw 0x0022000001100000 0x0008800000440000 0x0cffe00001ffe000 0x033ff800007ff800

def z814 : W := mkw 0x486e1a34d17c3b58 0x521b868d345f0ed6 0xeffe1e3cf1ffffff 0x7bff878f3c7fffff

def z815 : W := mkw 0xc215a02f01b6a3c0 0x3085680bc06da8f0 0x0dfde02301ffe3e0 0x437f7808c07ff8f8

def z816 : W := mkw 0x10dd11628ae316b4 0x84374458a2b8c5ad 0x533c11e38fe01ffe 0xd4cf0478e3f807ff

def z817 : W := mkw 0x39885fc00a495c24 0x8e6217f002925709 0x12001fc00e001c03 0x848007f003800700

def z818 : W := mkw 0x486a1a14d15c1918 0x521a868534570646 0xeefe1e1cf1fc1c1f 0x3bbf87873c7f0707

def z819 : W := mkw 0x486e1a36d97c1b98 0xd21b868db65f06e6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z820 : W := mkw 0x39995fc000cb5c00 0x0e6657f00032d700 0x0effffc001fffc03 0x83bffff0007fff00

def z821 : W := mkw 0x004856c0b6495c3d 0x001215b02d92570f 0x72001fc0fe001c1f 0x9c8007f03f800707

def z822 : W := mkw 0x40000244133d6f6d 0x1000009104cf5bdb 0x0f40000001fffffc 0x03d00000007fffff

def z823 : W := mkw 0x39bbdfd041dbdc00 0x0e6ef7f41076f700 0xaeffffdc71fffc03 0xabbffff71c7fff00

def z824 : W := mkw 0x29bbdf80019ac800 0x0a6ef7e00066b200 0x0cffffc001ffe003 0x833ffff0007ff800

def z825 : W := mkw 0xc20466ff362d6fed 0x308119bfcd8b5bfb 0xf3001ffffe001fff 0xfcc007ffff8007ff

def z826 : W := mkw 0xc037803401b6a3c0 0x300de00d006da8f0 0x8dffe03c01ffe3e0 0x637ff80f007ff8f8

def z827 : W := mkw 0x10d9114002e316b4 0x8436445000b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z828 : W := mkw 0x10b3814001938400 0x042ce0500064e100 0x0cffe1c001ffe000 0x833ff870007ff800

def z829 : W := mkw 0x79bbdfd041dbdc00 0x5e6ef7f41076f700 0x0effffc001fffc03 0x83bffff0007fff00

def z830 : W := mkw 0xc237a03f01b6a3c0 0x308de80fc06da8f0 0xedfffe3ff1ffe3e3 0x7b7fff8ffc7ff8f8

def z831 : W := mkw 0xc204203fc02423c0 0x3081080ff00908f0 0xe100003ff00003e0 0x7840000ffc0000f8

def z832 : W := mkw 0x4022669d351c6949 0x100899a74d471a52 0xa402ee1c701ce001 0x2900bb871c073800

def z833 : W := mkw 0x486e1a34d17c1b18 0x521b868d345f06c6 0xe33c1e3cf1e01f1f 0x78cf078f3c7807c7

def z834 : W := mkw 0x000856c000495c00 0x000215b000125700 0x0effffc001fffc03 0x83bffff0007fff00

def z835 : W := mkw 0xd2cc317f8a6537f4 0xb4b30c5fe2994dfd 0xd30011ff8e001ffe 0xf4c0047fe38007ff

def z836 : W := mkw 0xd040024413fffffd 0xb410009104ffffff 0x0f40000001fffffc 0x03d00000007fffff

def z837 : W := mkw 0xc637a03f2db6a3c0 0x318de80fcb6da8f0 0x9dffe03f0fffe3e0 0x677ff80fc3fff8f8

def z838 : W := mkw 0x0000648924000000 0x0000192249000000 0xb003efdf7e000001 0xac00fbf7df800000

def z839 : W := mkw 0xcf22ee9d751ca948 0x73c8bba75d472a52 0xa402ee1c701ce001 0x2900bb871c073800

def z840 : W := mkw 0x16dd1172cae316b4 0x85b7445cb2b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z841 : W := mkw 0x4dee1b34d97c1b18 0x537b86cd365f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z842 : W := mkw 0x39bbdfc209dbdc80 0x8e6ef7f08276f720 0x0effffc001fffc03 0x83bffff0007fff00

def z843 : W := mkw 0x058c5db0ec000000 0x0163176c3b000000 0xf0001ffcfe000003 0xfc0007ff3f800000

def z844 : W := mkw 0x2922ce800118c800 0x0a48b3a000463200 0x0cfeee0001fce001 0x033fbb80007f3800

def z845 : W := mkw 0x069d75bbec000000 0x01a75d6efb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z846 : W := mkw 0x0637e4bbec000000 0x018df92efb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z847 : W := mkw 0xc204203f102423c8 0x3081080fc40908f2 0xe100003ff00003fc 0x7840000ffc0000ff

def z848 : W := mkw 0x87bffdbbec828080 0x21efff6efb20a020 0xf0bffffffe000003 0xfc2fffffff800000

def z849 : W := mkw 0xc604203f2c2423c0 0x3181080fcb0908f0 0x9100003f0e0003e0 0x6440000fc38000f8

def z850 : W := mkw 0xdaff9932c9f29290 0xf6bfe64cb27ca4a4 0x003c000001e00000 0x000f000000780000

def z851 : W := mkw 0x0726ecbbec000000 0x01c9bb2efb000000 0xf083fffffe000003 0xfc20ffffff800000

def z852 : W := mkw 0x482a1a14515c1908 0x520a868514570642 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z853 : W := mkw 0x009d11628aa306a4 0x00274458a2a8c1a9 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z854 : W := mkw 0xd2b7a13f09b6a3c0 0xb4ade84fc26da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z855 : W := mkw 0x003380040196a140 0x000ce0010065a850 0x0dffe00001ffe3e0 0x037ff800007ff8f8

def z856 : W := mkw 0x0237a03f0196a140 0x008de80fc065a850 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z857 : W := mkw 0xc037802601b6a3c0 0x300de009806da8f0 0x0dffe02301ffe3e0 0x437ff808c07ff8f8

def z858 : W := mkw 0x002a7c8924000000 0x000a9f2249000000 0xf0bffffffe000003 0xfc2fffffff800000

def z859 : W := mkw 0x10dd91628ae396b4 0x84376458a2b8e5ad 0x5bfdf1e38fe3fffe 0xd6ff7c78e3f8ffff

def z860 : W := mkw 0x10c857c08a495c34 0x843215f02292570d 0x52001fc08e001c1f 0x948007f023800707

def z861 : W := mkw 0x004c10628a6116b4 0x80130418a29845ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z862 : W := mkw 0x10dd1172cae316b4 0x8437445cb2b8c5ad 0xfbfd11ffffe31ffe 0xfeff447ffff8c7ff

def z863 : W := mkw 0x486e1a34d17c7b59 0x521b868d345f1ed6 0xeffe1e3cf1fcff1f 0x7bff878f3c7f3fc7

def z864 : W := mkw 0x07bf9932c8000000 0x01efe64cb2000000 0xf0bf1ffffe000003 0xfc2fc7ffff800000

def z865 : W := mkw 0x3999d7c001dbdc00 0x0e6675f00076f700 0x0efdf1c001fffc02 0x83bf7c70007fff00

def z866 : W := mkw 0x0000648924000000 0x0000192249000000 0xf9c3fffffe0303e3 0xfe70ffffff80c0f8

def z867 : W := mkw 0x08338a00019a8800 0x020ce2800066a200 0x0cffee0001ffe001 0x033ffb80007ff800

def z868 : W := mkw 0x39bbdfc001dbdc00 0x0e6ef7f00076f700 0x0e7eee0001fffc01 0x039fbb80007fff00

def z869 : W := mkw 0xc237a03f01b6a3c0 0x308de80fc06da8f0 0xcffff03f81fffffe 0x73fffc0fe07fffff

def z870 : W := mkw 0xc7bffdbbec200280 0x31efff6efb0800a0 0xf0bffffffe000003 0xfc2fffffff800000

def z871 : W := mkw 0xc722ee9d751ce949 0x31c8bba75d473a52 0xa402ee1c701ce001 0x2900bb871c073800

def z872 : W := mkw 0x0022200d01142140 0x0008880340450850 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z873 : W := mkw 0x7ffffdbbedf29210 0x5fffff6efb7ca484 0xf0bfffffffe00003 0xfc2ffffffff80000

def z874 : W := mkw 0x39bbdfc013dbdc2d 0x0e6ef7f004f6f70b 0x0effffc001fffc1f 0x83bffff0007fff07

def z875 : W := mkw 0x109501620aa306a4 0x8425405882a8c1a9 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z876 : W := mkw 0x0033c6c0379bcc2d 0x000cf1b00de6f30b 0x7effffc0fffffc1f 0x9fbffff03fffff07

def z877 : W := mkw 0xc033a00d01b6a3c0 0x300ce803406da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z878 : W := mkw 0xd2dd11728ae316b4 0xb4b7445ca2b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z879 : W := mkw 0x4004203d3624236d 0x1001080f4d8908db 0xf100003ffe0003fc 0x7c40000fff8000ff

def z880 : W := mkw 0x00226c9964000000 0x00089b2659000000 0xf083fffffe000003 0xfc20ffffff800000

def z881 : W := mkw 0x000064cd26052564 0x0000193349814959 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z882 : W := mkw 0xc237803601b6a3c0 0x308de00d806da8f0 0x0dffe00001ffe3e0 0x037ff800007ff8f8

def z883 : W := mkw 0x47bffdbbed300200 0x11efff6efb4c0080 0xf0bfffffffe00003 0xfc2ffffffff80000

def z884 : W := mkw 0x39bbdfc089dbdc00 0x0e6ef7f02276f700 0x5effffc08ffffc03 0x97bffff023ffff00

def z885 : W := mkw 0x3dfbdfc0fddbdc18 0x4f7ef7f03f76f706 0x7effffc0fffffc1f 0x9fbffff03fffff07

def z886 : W := mkw 0x08000244135d7d6d 0x0200009104d75f5b 0x0f40000001fffffc 0x03d00000007fffff

def z887 : W := mkw 0xc237a03f89b6a3c0 0x308de80fe26da8f0 0xddffe03f8fffe3e0 0x777ff80fe3fff8f8

def z888 : W := mkw 0xc78c7dbfec2423c0 0x31e31f6ffb0908f0 0xf1001ffffe0003e3 0xfc4007ffff8000f8

def z889 : W := mkw 0x07ae7dbbec000000 0x01eb9f6efb000000 0xf0be1ffffe000003 0xfc2f87ffff800000

def z890 : W := mkw 0x109165cb2e8304a4 0x84245972cba0c129 0x1001e1c30e0300e0 0x84007870c380c038

def z891 : W := mkw 0x292ade800158d800 0x0a4ab7a000563600 0x043eee0001fce001 0x010fbb80007f3800

def z892 : W := mkw 0x002664b924000000 0x0009992e49000000 0xf0bffffffe000003 0xfc2fffffff800000

def z893 : W := mkw 0xc5885d84edb6a3c0 0x316217613b6da8f0 0x7d401fc0ffffe3e3 0x9f5007f03ffff8f8

def z894 : W := mkw 0x3d885fc0fe495c2d 0x0f6217f03f92570b 0x72001fc0fe001c1f 0x9c8007f03f800707

def z895 : W := mkw 0x3fbbdfd041dbdc00 0x0feef7f41076f700 0x0effffc001fffc03 0x83bffff0007fff00

def z896 : W := mkw 0x086e1a30d0681a18 0x421b868c341a0686 0xebfe1e3cf1e01f1f 0x7aff878f3c7807c7

def z897 : W := mkw 0x39fbdfc0f7dbdc3d 0x4e7ef7f03df6f70f 0x7effffc0fffffc1f 0x9fbffff03fffff07

def z898 : W := mkw 0x486a1a04117c1b18 0x521a8681045f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z899 : W := mkw 0x18c85fc0fe495c3d 0xc63217f03f92570f 0x72001fc0fe001c1f 0x9c8007f03f800707

def z900 : W := mkw 0x406e1234917c1b18 0x101b848d245f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z901 : W := mkw 0xc244203fc02423d0 0x7091080ff00908f4 0x8100003f000003e0 0x6040000fc00000f8

def z902 : W := mkw 0x000046c4120d4d2c 0x000011b10483534b 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z903 : W := mkw 0xc237a03f25b6a3c0 0x308de80fc96da8f0 0xfdffe03fffffe3e0 0x7f7ff80ffffff8f8

def z904 : W := mkw 0x02bfb93bc8000000 0x00afee4ef2000000 0xf0bffffffe000003 0xfc2fffffff800000

def z905 : W := mkw 0xc644203ffc2423d8 0x7191080fff0908f6 0xf100003ffe0003fc 0x7c40000fff8000ff

def z906 : W := mkw 0x0722ec9964000000 0x01c8bb2659000000 0xb003efdf7e000001 0xac00fbf7df800000

def z907 : W := mkw 0x30dd11628ae3d6b4 0x8c374458a2b8f5ad 0x5bfd11e38fe3fffe 0xd6ff4478e3f8ffff

def z908 : W := mkw 0x39bb9b4413dffd6d 0x0e6ee6d104f7ff5b 0x0f7c000001fffffc 0x03df0000007fffff

def z909 : W := mkw 0x48400244137d1f3c 0x5210009104df47cf 0x0f40000001ff1ffc 0x03d00000007fc7ff

def z910 : W := mkw 0x39fbdfc003dbdc34 0x8e7ef7f000f6f70d 0x0effffc001fffc1f 0x83bffff0007fff07

def z911 : W := mkw 0x086a5ec0f7595c3d 0x421a97b03dd6570f 0x7effffc0fffffc1f 0x9fbffff03fffff07

def z912 : W := mkw 0xc237a03f01b6a3c0 0x308de80fc06da8f0 0x8d7ee01c01ffe3e0 0x235fb807007ff8f8

def z913 : W := mkw 0x8233a00f0196a1c0 0x208ce803c065a870 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z914 : W := mkw 0x0722ec9964000000 0x01c8bb2659000000 0xf002ffdcfe000003 0xbc00bff73f800000

def z915 : W := mkw 0xc244203f022423f4 0xb091080fc08908fd 0x8100003f000003fc 0x6040000fc00000ff

def z916 : W := mkw 0x108857c036495c2d 0x042215f00d92570b 0x72001fc0fe001c1f 0x9c8007f03f800707

def z917 : W := mkw 0xc244203dd0242358 0x7091080f740908d6 0xe100003cf000031c 0x7840000f3c0000c7

def z918 : W := mkw 0x07bbfd9bec000000 0x01eeff66fb000000 0xf003ffdffe000003 0xbc00fff7ff800000

def z919 : W := mkw 0x0033c48001928000 0x000cf1200064a000 0x0cffffc001ffe003 0x833ffff0007ff800

def z920 : W := mkw 0xbbbbdfc201dbdc80 0x2eeef7f08076f720 0x0effffc001fffc03 0x83bffff0007fff00

def z921 : W := mkw 0x10dd75abace21290 0x84375d6aeb3884a4 0xf0bfffffffe00003 0xfc2ffffffff80000

def z922 : W := mkw 0xc226203f013423c0 0x3089880fc04d08f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z923 : W := mkw 0x39bbddc001d3d400 0x0e6ef7700074f500 0x0cffe1c001ffe000 0x833ff870007ff800

def z924 : W := mkw 0x27bffdbbec00c000 0x09efff6efb003000 0xf0bffffffe00e003 0xfc2fffffff803800

def z925 : W := mkw 0x31bbd5c001d3d400 0x0c6ef5700074f500 0x0efff1c001fffc02 0x83bffc70007fff00

def z926 : W := mkw 0x004c1264926d7f7d 0x00130499249b5fdf 0x4ffc102081fffffe 0x53ff0408207fffff

def z927 : W := mkw 0x2933880001928000 0x0a4ce2000064a000 0x0cffe00001ffe000 0x033ff800007ff800

def z928 : W := mkw 0x10dd11628ae316b4 0x84374458a2b8c5ad 0x1b7d01c30fe31ffc 0x86df4070c3f8c7ff

def z929 : W := mkw 0x39bbdfc003dbdc24 0x0e6ef7f000f6f709 0x0fffffc001ffffff 0x83fffff0007fffff

def z930 : W := mkw 0x0004202f002423c0 0x0001080bc00908f0 0x8100003f000003e0 0x6040000fc00000f8

def z931 : W := mkw 0x31b3c7c0019bcc00 0x0c6cf1f00066f300 0x0effffc001fffc03 0x83bffff0007fff00

def z932 : W := mkw 0x39b3cfc0019bcc00 0x0e6cf3f00066f300 0x0cffefc001ffe001 0x833ffbf0007ff800

def z933 : W := mkw 0x39bbdfc001dbdc00 0x0e6ef7f00076f700 0xeefffffcf1fffc03 0xfbbfffff3c7fff00

def z934 : W := mkw 0x3dc85fc0ee495c34 0x8f7217f03b92570d 0x72001fc0fe001c1f 0x9c8007f03f800707

def z935 : W := mkw 0xc0000244122d6fed 0x30000091048b5bfb 0x0f400000001ffffc 0x03d000000007ffff

def z936 : W := mkw 0x80000244128feded 0x2000009104a3fb7b 0x0f400000001ffffc 0x03d000000007ffff

def z937 : W := mkw 0x39bb9b4001dbdc00 0x0e6ee6d00076f700 0x0effe00001fffc00 0x03bff800007fff00

def z938 : W := mkw 0x486e1a36d17c1b98 0x521b868db45f06e6 0xeffe1e3ff1fc1fff 0x7bff878ffc7f07ff

def z939 : W := mkw 0x4644203ffe24237d 0x5191080fff8908df 0xf100003ffe0003fc 0x7c40000fff8000ff

def z940 : W := mkw 0x083b980001d29000 0x020ee6000074a400 0x0cffe00001ffe000 0x033ff800007ff800

def z941 : W := mkw 0x39bbdfc027dbdc25 0x0e6ef7f009f6f709 0x1effffc00ffffc03 0x87bffff003ffff00

def z942 : W := mkw 0x0000668d340c2948 0x000019a34d030a52 0xffc3fffffe1fffff 0xfff0ffffff87ffff

def z943 : W := mkw 0xcffffdbbedf29290 0x73ffff6efb7ca4a4 0xf0bfffffffe00003 0xfc2ffffffff80000

def z944 : W := mkw 0x07887d99ec000000 0x01e21f667b000000 0xf0001fdcfe000003 0xbc0007f73f800000

def z945 : W := mkw 0x00040224102c0b08 0x00010089040b02c2 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z946 : W := mkw 0x484c1a34d06c1b18 0x5213068d341b06c6 0xebfc1e3cf1e01f1f 0x7aff078f3c7807c7

def z947 : W := mkw 0x18bb5fc001db5c00 0x062ed7f00076d700 0x0effffc001fffc03 0x83bffff0007fff00

def z948 : W := mkw 0x00000244120d6d6d 0x0000009104835b5b 0x06000000001cfc1c 0x0180000000073f07

def z949 : W := mkw 0x0011000000820000 0x0004400000208000 0x0cffe00001ffe000 0x033ff800007ff800

def z950 : W := mkw 0x0799fd8bec000000 0x01e67f62fb000000 0xf083fffffe000003 0xfc20ffffff800000

def z951 : W := mkw 0x0237a03b01b28280 0x008de80ec06ca0a0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z952 : W := mkw 0x05bbdd80ed928000 0x016ef7603b64a000 0x7cffffc0ffffe003 0x9f3ffff03ffff800

def z953 : W := mkw 0x0033804003938424 0x000ce01000e4e109 0x5ffff1e38ffffffe 0xd7fffc78e3ffffff

def z954 : W := mkw 0x0222e49924000000 0x0088b92649000000 0xf083fffffe000003 0xfc20ffffff800000

def z955 : W := mkw 0x05bfddb0ec000000 0x016ff76c3b000000 0xf0bffffcfe000003 0xfc2fffff3f800000

def z956 : W := mkw 0x07fffdbbec601210 0x01ffff6efb180484 0xf0bfffffffe00003 0xfc2ffffffff80000

def z957 : W := mkw 0x17fffdbbec401010 0x85ffff6efb100404 0xf0bffffffe000003 0xfc2fffffff800000

def z958 : W := mkw 0xc2b7a13f09b6a3c0 0x30ade84fc26da8f0 0x9dffe1ff0fffe3e0 0xe77ff87fc3fff8f8

def z959 : W := mkw 0x00000244139fed6d 0x0000009104e7fb5b 0x0f40000001fffffc 0x03d00000007fffff

def z960 : W := mkw 0x0008104002411424 0x0002041000904509 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z961 : W := mkw 0xfbbbdfd001dbdc00 0x3eeef7f40076f700 0x0effffc001fffc03 0x83bffff0007fff00

def z962 : W := mkw 0x00000244120d4d2d 0x000000910483534b 0x0f400000001c1f1c 0x03d00000000707c7

def z963 : W := mkw 0x39bbdfc001dbdc00 0x0e6ef7f00076f700 0x043fefc001ffe001 0x810ffbf0007ff800

def z964 : W := mkw 0x1099114000c31400 0x042644500030c500 0x0efff1c001fffc02 0x83bffc70007fff00

def z965 : W := mkw 0x39bbdf8001dad800 0x0e6ef7e00076b600 0x0efefe0001fcfc03 0x03bfbf80007f3f00

def z966 : W := mkw 0xc237a03f11b6a3c8 0x308de80fc46da8f2 0xedffe03ff1ffe3fc 0x7b7ff80ffc7ff8ff

def z967 : W := mkw 0x48400244137d5f3d 0x5210009104df57cf 0x0f40000001fc1f1c 0x03d00000007f07c7

def z968 : W := mkw 0x10dd11628ae316b4 0x84374458a2b8c5ad 0x5ffff1e38ffffffe 0xd7fffc78e3ffffff

def z969 : W := mkw 0x082a1a0001581800 0x020a868000560600 0x0efffe0001fffc03 0x03bfff80007fff00

def z970 : W := mkw 0xca4c3a3fd06c3bd8 0x72930e8ff41b0ef6 0xe3001e3ff0001fff 0x78c0078ffc0007ff

def z971 : W := mkw 0x059d7dabec000000 0x01675f6afb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z972 : W := mkw 0x00000244120d6d6d 0x0000009104835b5b 0x4fc01020801ffffe 0x53f004082007ffff

def z973 : W := mkw 0x8791e5cb2e83e4e5 0x21e47972cba0f939 0x1001e1c30e03e0e0 0x84007870c380f838

def z974 : W := mkw 0x07bffdbbec000000 0x01efff6efb000000 0xfcfffffffe1fe003 0xff3fffffff87f800

def z975 : W := mkw 0x2f22ee9d751ce949 0x0bc8bba75d473a52 0xa402ee1c701ce001 0x2900bb871c073800

def z976 : W := mkw 0x28338200019ac800 0x0a0ce0800066b200 0x0cffe00001ffe000 0x033ff800007ff800

def z977 : W := mkw 0x07bffdbbec820000 0x01efff6efb208000 0xf8ffffffffe30003 0xfe3ffffffff8c000

def z978 : W := mkw 0x87bffdbbec0020c0 0x21efff6efb000830 0xf0bffffffe0000e3 0xfc2fffffff800038

def z979 : W := mkw 0x1055006202e316b4 0x8415401880b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z980 : W := mkw 0x0033e48924000000 0x000cf92249000000 0xf0bffffffe000003 0xfc2fffffff800000

def z981 : W := mkw 0x01bb990001928000 0x006ee6400064a000 0x0cffe00001ffe000 0x033ff800007ff800

def z982 : W := mkw 0x082a5e8001585800 0x020a97a000561600 0x0efefe0001fcfc03 0x03bfbf80007f3f00

def z983 : W := mkw 0x079dfdbbec000000 0x01e77f6efb000000 0xf001fffffe000003 0xfc007fffff800000

def z984 : W := mkw 0xc237a03f01b6a3c0 0x308de80fc06da8f0 0xddfff1ff8fffe3e2 0xf77ffc7fe3fff8f8

def z985 : W := mkw 0xf3b7a13f01b6a3c0 0x3cede84fc06da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z986 : W := mkw 0x01b3c58001928000 0x006cf1600064a000 0x0cffe1c001ffe000 0x833ff870007ff800

def z987 : W := mkw 0xc237a03f01b6a3c0 0x308de80fc06da8f0 0x843fe01f01ffe0e0 0x210ff807c07ff838

def z988 : W := mkw 0x4ffffdbbed701210 0x53ffff6efb5c0484 0xfbffffffffe01f1f 0xfefffffffff807c7

def z989 : W := mkw 0x0099758924000000 0x00265d6249000000 0xf0bffffffe000003 0xfc2fffffff800000

def z990 : W := mkw 0x0ffffdbbec401010 0x43ffff6efb100404 0xf0bffffffe000003 0xfc2fffffff800000

def z991 : W := mkw 0x39fbdfc081dbdc10 0x0e7ef7f02076f704 0x4effffc081fffc1f 0x93bffff0207fff07

def z992 : W := mkw 0x0122ec8924000000 0x0048bb2249000000 0xf083fffffe000003 0xfc20ffffff800000

def z993 : W := mkw 0x01887d8924000000 0x00621f6249000000 0xf083fffffe000003 0xfc20ffffff800000

def z994 : W := mkw 0x106e1870c2e316b4 0x841b861c30b8c5ad 0xebfe1e3cf1e31fff 0x7aff878f3c78c7ff

def z995 : W := mkw 0x8237a02b01b2a2c0 0x208de80ac06ca8b0 0x0dffe02301ffe3e0 0x437ff808c07ff8f8

def z996 : W := mkw 0x18bb9b4001db9c00 0x062ee6d00076e700 0x0effffc001fffc03 0x83bffff0007fff00

def z997 : W := mkw 0xc840024413fffffd 0x7210009104ffffff 0x0f40000001fffffc 0x03d00000007fffff

def z998 : W := mkw 0xc204207f022527e4 0x3081081fc08949f9 0xdbc111ff8e031ffe 0xf6f0447fe380c7ff

def z999 : W := mkw 0x020464bb24000000 0x0081192ec9000000 0xf083fffffe000003 0xfc20ffffff800000

def z1000 : W := mkw 0xc244203fbe2423fd 0xb091080fef8908ff 0xf100003ffe0003fc 0x7c40000fff8000ff

def z1001 : W := mkw 0xc233801001928000 0x308ce0040064a000 0x0cffe00001ffe000 0x033ff800007ff800

def z1002 : W := mkw 0xeb37a83f01b6a3c0 0x3acdea0fc06da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1003 : W := mkw 0x382a5ec001dbdc00 0x0e0a97b00076f700 0x0effffc001fffc03 0x83bffff0007fff00

def z1004 : W := mkw 0x39885fc002495c24 0x0e6217f000925709 0x52001fc08e001c1f 0x948007f023800707

def z1005 : W := mkw 0x07bffdbbec000000 0x01efff6efb000000 0xfbfffffffe001f1f 0xfeffffffff8007c7

def z1006 : W := mkw 0xc204203f502423c8 0x7081080fd40908f2 0xa100003f700003e0 0x6840000fdc0000f8

def z1007 : W := mkw 0xc237a03f35b6a3c9 0x308de80fcd6da8f2 0xadffe03f71ffe3e0 0x6b7ff80fdc7ff8f8

def z1008 : W := mkw 0x00dd11228a6012b4 0x80374448a29804ad 0x5bfd11e38fe01ffe 0xd6ff4478e3f807ff

def z1009 : W := mkw 0x58ff1b76dbff1fbc 0xd63fc6ddb6ffc7ef 0x0f7c000001ff1ffc 0x03df0000007fc7ff

def z1010 : W := mkw 0x3dbbdfc0c9dbdc00 0x0f6ef7f03276f700 0x0effffc001fffc03 0x83bffff0007fff00

def z1011 : W := mkw 0x0000000000000000 0x0000000000000000 0xf0831ffffe000003 0xfc20c7ffff800000

def z1012 : W := mkw 0x10bbd7c001dbdc00 0x042ef5f00076f700 0x0effffc001fffc03 0x83bffff0007fff00

def z1013 : W := mkw 0x39bbdfc025dbdc00 0x0e6ef7f00976f700 0x7effffc0fffffc03 0x9fbffff03fffff00

def z1014 : W := mkw 0x001564ab24a20280 0x0005592ac92880a0 0xf9ffffffffe303e3 0xfe7ffffffff8c0f8

def z1015 : W := mkw 0x686e1a34d17cdb18 0x5a1b868d345f36c6 0xeffe1e3cf1fcff1f 0x7bff878f3c7f3fc7

def z1016 : W := mkw 0x8a59ba0bd0cab8d8 0x62966e82f432ae36 0x6201fe03f003fcff 0x18807f80fc00ff3f

def z1017 : W := mkw 0x39bbdfc011dbdc08 0x0e6ef7f00476f702 0x6effffc0f1fffc1f 0x9bbffff03c7fff07

def z1018 : W := mkw 0x07bffdbbec820080 0x01efff6efb208020 0xf0bffffffe0300e3 0xfc2fffffff80c038

def z1019 : W := mkw 0x39bbdfc003dbdc24 0x0e6ef7f000f6f709 0x1effffc30ffffce3 0x87bffff0c3ffff38

def z1020 : W := mkw 0x104c106082e316b4 0x8413041820b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1021 : W := mkw 0x0833820001da9800 0x020ce0800076a600 0x0effe00001fffc00 0x03bff800007fff00

def z1022 : W := mkw 0x0022e68d351ce949 0x0008b9a34d473a52 0xa402ee1c701ce001 0x2900bb871c073800

def z1023 : W := mkw 0x4044203df4242359 0x5011080f7d0908d6 0xe100003cf000031c 0x7840000f3c0000c7

def z1024 : W := mkw 0x7840024413ffff7d 0x5e10009104ffffdf 0x0f40000001fffffc 0x03d00000007fffff

def z1025 : W := mkw 0x4037a03d01b6a340 0x100de80f406da8d0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1026 : W := mkw 0x39fbdfc08bdbdc34 0x8e7ef7f022f6f70d 0x5fffffe38fffffff 0xd7fffff8e3ffffff

def z1027 : W := mkw 0xc204203f002423c0 0x3081080fc00908f0 0x8000001c00000000 0x2000000700000000

def z1028 : W := mkw 0xc204203f122423ed 0x3081080fc48908fb 0x8100003f000003fc 0x6040000fc00000ff

def z1029 : W := mkw 0x079df5abac000000 0x01e77d6aeb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1030 : W := mkw 0xc7bffdbbedb2a2c0 0x31efff6efb6ca8b0 0xf0bfffffffe3e0e3 0xfc2ffffffff8f838

def z1031 : W := mkw 0x002e1830c0000000 0x000b860c30000000 0xf0bf1ffffe000003 0xfc2fc7ffff800000

def z1032 : W := mkw 0xffbffdbbedf29280 0x3fefff6efb7ca4a0 0xf0bfffffffe00003 0xfc2ffffffff80000

def z1033 : W := mkw 0x39fbdfc28bdbdcb4 0x8e7ef7f0a2f6f72d 0x5effffc38ffffcff 0x97bffff0e3ffff3f

def z1034 : W := mkw 0x39fbdfc011dbdc18 0x4e7ef7f00476f706 0x0effffc001fffc1f 0x83bffff0007fff07

def z1035 : W := mkw 0x40660234d13c0b18 0x5019808d344f02c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1036 : W := mkw 0x79ff9932c9f29290 0xde7fe64cb27ca4a4 0x003c000001e00000 0x000f000000780000

def z1037 : W := mkw 0x004c102080601210 0x0013040820180484 0xebfe1e3cf1e01f1f 0x7aff878f3c7807c7

def z1038 : W := mkw 0x39bbdfc001dbdc00 0x0e6ef7f00076f700 0x0fffffe301ffffe3 0xc3fffff8c07ffff8

def z1039 : W := mkw 0x3fff9932c9f29290 0x8fffe64cb27ca4a4 0x003c000001e00000 0x000f000000780000

def z1040 : W := mkw 0x10d957c0becb5c3d 0x843655f02fb2d70f 0x7effffc0fffffc1f 0x9fbffff03fffff07

def z1041 : W := mkw 0xeb22ee9d351ce949 0x3ac8bba74d473a52 0xa402ee1c701ce001 0x2900bb871c073800

def z1042 : W := mkw 0x0795e5bbec000000 0x01e5796efb000000 0xf083fffffe000003 0xfc20ffffff800000

def z1043 : W := mkw 0x07bbfd9b6c000000 0x01eeff66db000000 0xb0bfffdf7e000003 0xac2ffff7df800000

def z1044 : W := mkw 0x07bfddb2ec000000 0x01eff76cbb000000 0xf0be1ffcfe000003 0xfc2f87ff3f800000

def z1045 : W := mkw 0x07aefdb9ec000000 0x01ebbf6e7b000000 0xf0befffcfe000003 0xfc2fbfff3f800000

def z1046 : W := mkw 0x39bbdfc001dbdc00 0x0e6ef7f00076f700 0x5effffe38ffffc03 0xd7bffff8e3ffff00

def z1047 : W := mkw 0x39bbdfc0c1dbdc00 0x0e6ef7f03076f700 0x6effffc0f1fffc03 0x9bbffff03c7fff00

def z1048 : W := mkw 0xc604203ffe2423ed 0x3181080fff8908fb 0xf100003ffe0003fc 0x7c40000fff8000ff

def z1049 : W := mkw 0xca6e9a34d17c9b18 0x729ba68d345f26c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1050 : W := mkw 0x87bffdbbec00a040 0x21efff6efb002810 0xf0bffffffe00e003 0xfc2fffffff803800

def z1051 : W := mkw 0xc7bffdbbedb28280 0x31efff6efb6ca0a0 0xfcffffffffffe003 0xff3ffffffffff800

def z1052 : W := mkw 0x0044202f8a2423f4 0x8011080be28908fd 0xd100003f8e0003fc 0x7440000fe38000ff

def z1053 : W := mkw 0xc226a03f0134a3c0 0x3089a80fc04d28f0 0x8100003f000003e0 0x6040000fc00000f8

def z1054 : W := mkw 0x404c1234d06c1b18 0x5013048d341b06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1055 : W := mkw 0x060464bbec000000 0x0181192efb000000 0xf0001ffffe000003 0xfc0007ffff800000

def z1056 : W := mkw 0xc277a03f11b6a3d8 0x709de80fc46da8f6 0x8dffe03f01ffe3fc 0x637ff80fc07ff8ff

def z1057 : W := mkw 0x0000224d120d6d6d 0x0000089344835b5b 0x0f41e003001ffffc 0x03d07800c007ffff

def z1058 : W := mkw 0x00338244139fed6d 0x000ce09104e7fb5b 0x0fffe00001fffffc 0x03fff800007fffff

def z1059 : W := mkw 0x2933cec0019bcc00 0x0a4cf3b00066f300 0x0effffc001fffc03 0x83bffff0007fff00

def z1060 : W := mkw 0x4fbffdbbed100000 0x53efff6efb440000 0xf0bffffffe000003 0xfc2fffffff800000

def z1061 : W := mkw 0x07bffdbbed108000 0x01efff6efb442000 0xf4bffffffe1ce003 0xfd2fffffff873800

def z1062 : W := mkw 0x17bffdbbecc21000 0x05efff6efb308400 0xf0bfffffffe00003 0xfc2ffffffff80000

def z1063 : W := mkw 0x30000244128fed6d 0x0c00009104a3fb5b 0x0f400000001ffffc 0x03d000000007ffff

def z1064 : W := mkw 0x07bffdbbec000000 0x01efff6efb000000 0xf9fffffffe0303e3 0xfe7fffffff80c0f8

def z1065 : W := mkw 0x0600649964000000 0x0180192659000000 0xf083fffffe000003 0xfc20ffffff800000

def z1066 : W := mkw 0x086e1a30d1581818 0x421b868c34560606 0xeefe1e3cf1fc1c1f 0x7bbf878f3c7f0707

def z1067 : W := mkw 0x39c85fc0be495c3d 0x8e7217f02f92570f 0x72001fc0fe001c1f 0x9c8007f03f800707

def z1068 : W := mkw 0x07bffdbbec200280 0x01efff6efb0800a0 0xf1bffffffe0003e3 0xfc6fffffff8000f8

def z1069 : W := mkw 0x0004006002210624 0x0001001800884189 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1070 : W := mkw 0x406e1834d0641318 0x501b860d341904c6 0xebfe1e3cf1e01f1f 0x7aff878f3c7807c7

def z1071 : W := mkw 0x05887d89ec000000 0x01621f627b000000 0xf0001ffffe000003 0xfc0007ffff800000

def z1072 : W := mkw 0x00000244120d0d2c 0x000000910483434b 0x0f400000001f1ffc 0x03d000000007c7ff

def z1073 : W := mkw 0x92dd91628ae396b4 0xa4b76458a2b8e5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1074 : W := mkw 0x39bbdfc209dbdc00 0x0e6ef7f08276f700 0x1effffc30ffffc03 0x87bffff0c3ffff00

def z1075 : W := mkw 0x10dd11628ae316b4 0x84374458a2b8c5ad 0xfbff1fffffe31fff 0xfeffc7fffff8c7ff

def z1076 : W := mkw 0x07fffdbbec200290 0x81ffff6efb0800a4 0xf0bffffffe000003 0xfc2fffffff800000

def z1077 : W := mkw 0x0022800001108000 0x0008a00000442000 0x0cfee00001fce000 0x033fb800007f3800

def z1078 : W := mkw 0x4044203ffe2423fd 0xd011080fff8908ff 0xf100003ffe0003fc 0x7c40000fff8000ff

def z1079 : W := mkw 0x39fbdfc0c1dbdc10 0x4e7ef7f03076f704 0x0effffc001fffc03 0x83bffff0007fff00

def z1080 : W := mkw 0xf800024413ffffed 0x3e00009104fffffb 0x0f40000001fffffc 0x03d00000007fffff

def z1081 : W := mkw 0x31bbddc00193c400 0x0c6ef7700064f100 0x0cffffc001ffe003 0x833ffff0007ff800

def z1082 : W := mkw 0x486e7cb9e5701210 0x521b9f2e795c0484 0xf0bfffffffe00003 0xfc2ffffffff80000

def z1083 : W := mkw 0x39bbdd8001d29000 0x0e6ef7600074a400 0x0cffffc001ffe003 0x833ffff0007ff800

def z1084 : W := mkw 0xc233a00f01b6a3c0 0x308ce803c06da8f0 0x0dffe00301ffe3e0 0x037ff800c07ff8f8

def z1085 : W := mkw 0xd7ff9932c9f29290 0xb5ffe64cb27ca4a4 0x003c000001e00000 0x000f000000780000

def z1086 : W := mkw 0x07b7edbbec000000 0x01edfb6efb000000 0xf003effffe000001 0xfc00fbffff800000

def z1087 : W := mkw 0x00220204111c0908 0x0008808104470242 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1088 : W := mkw 0x5ffffdbbedf21290 0xd7ffff6efb7c84a4 0xf0bfffffffe00003 0xfc2ffffffff80000

def z1089 : W := mkw 0x87bffdbbeca2a2c0 0x21efff6efb28a8b0 0xf9ffffffffe3e3e3 0xfe7ffffffff8f8f8

def z1090 : W := mkw 0x07bbfd9964000000 0x01eeff6659000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1091 : W := mkw 0x0191e58924000000 0x0064796249000000 0xf083fffffe000003 0xfc20ffffff800000

def z1092 : W := mkw 0x696e9a34d17c9b18 0x5a5ba68d345f26c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1093 : W := mkw 0xca37a83f41b6a3c0 0x728dea0fd06da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1094 : W := mkw 0x39fbdfc0dbdbdc3c 0xce7ef7f036f6f70f 0x7effffc0fffffc1f 0x9fbffff03fffff07

def z1095 : W := mkw 0x05bbfd89ec000000 0x016eff627b000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1096 : W := mkw 0x086e1a24917c1b18 0x021b8689245f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1097 : W := mkw 0x4044203dd0242358 0x5011080f740908d6 0xe100003ff00003fc 0x7840000ffc0000ff

def z1098 : W := mkw 0x484c1224917c1b18 0x52130489245f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1099 : W := mkw 0x87bffdbbed92a0c0 0x21efff6efb64a830 0xfcffffffffffe0e3 0xff3ffffffffff838

def z1100 : W := mkw 0x07bffdbbeca20280 0x01efff6efb2880a0 0xf0bfffffffe00003 0xfc2ffffffff80000

def z1101 : W := mkw 0x39885fc026495c25 0x0e6217f009925709 0x12001fc00e001c03 0x848007f003800700

def z1102 : W := mkw 0x482e1a34117c1b08 0x120b868d045f06c2 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1103 : W := mkw 0x05006c8964000000 0x01401b2259000000 0xf083fffffe000003 0xfc20ffffff800000

def z1104 : W := mkw 0x07bbfd99ec000000 0x01eeff667b000000 0xf0bfffdcfe000003 0xbc2ffff73f800000

def z1105 : W := mkw 0x0004202d00242340 0x0001080b400908d0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1106 : W := mkw 0x07bffdbbed100000 0x01efff6efb440000 0xfcfffffffffc0003 0xff3fffffffff0000

def z1107 : W := mkw 0x48660a34517c1b18 0x5219828d145f06c6 0xaffe0e3c71fc1f1d 0x6bff838f1c7f07c7

def z1108 : W := mkw 0x4f6e9a34d17c1b18 0x53dba68d345f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1109 : W := mkw 0x39bbdf8001dad800 0x0e6ef7e00076b600 0x0cffee0001ffe001 0x033ffb80007ff800

def z1110 : W := mkw 0xc204203f882423c0 0x3081080fe20908f0 0xd100003f8e0003e0 0x7440000fe38000f8

def z1111 : W := mkw 0x00087c89e4000000 0x00021f2279000000 0xf083fffffe000003 0xfc20ffffff800000

def z1112 : W := mkw 0x48000244131d6d6d 0x5200009104c75b5b 0x0f400000001ffffc 0x03d000000007ffff

def z1113 : W := mkw 0x39bbdfc051dbdc08 0x4e6ef7f01476f702 0x2effffc071fffc03 0x8bbffff01c7fff00

def z1114 : W := mkw 0xc215a03f00a6a3c0 0x3085680fc029a8f0 0x8100003f000003e0 0x6040000fc00000f8

def z1115 : W := mkw 0xc7bffdbbed108000 0x31efff6efb442000 0xf0bffffffe000003 0xfc2fffffff800000

def z1116 : W := mkw 0x003b980001928000 0x000ee6000064a000 0x0cfffe0001ffe003 0x033fff80007ff800

def z1117 : W := mkw 0x05887d89ec000000 0x01621f627b000000 0xf002ffdcfe000003 0xbc00bff73f800000

def z1118 : W := mkw 0x000c74a9a4000000 0x00031d2a69000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1119 : W := mkw 0xc0000244131ded6d 0x3000009104c77b5b 0x0f400000001ffffc 0x03d000000007ffff

def z1120 : W := mkw 0x486e1a30d1781a18 0x521b868c345e0686 0xe2be1e3cf1e01c1f 0x78af878f3c780707

def z1121 : W := mkw 0xc233a01d0196a140 0x308ce8074065a850 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1122 : W := mkw 0x3fbffdbbedd29000 0x0fefff6efb74a400 0xfcffffffffffe003 0xff3ffffffffff800

def z1123 : W := mkw 0x00000244120d6d6d 0x0000009104835b5b 0x0fc3e000001ffffc 0x03f0f8000007ffff

def z1124 : W := mkw 0x10cc11628a6116b4 0x84330458a29845ad 0x5bfc11e38fe01ffe 0xd6ff0478e3f807ff

def z1125 : W := mkw 0x39bb994001d39400 0x0e6ee6500074e500 0x0efff1c001fffc02 0x83bffc70007fff00

def z1126 : W := mkw 0x39dd19628ae316b4 0x8e774658a2b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1127 : W := mkw 0x79ee1b34d17c1b18 0x5e7b86cd345f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1128 : W := mkw 0x00000244120d6d6d 0x0000009104835b5b 0x04000000001fe0e0 0x010000000007f838

def z1129 : W := mkw 0x00000244120d6d6d 0x0000009104835b5b 0x0300000000001ffc 0x00c00000000007ff

def z1130 : W := mkw 0xc233a01d01b6a3c0 0x308ce807406da8f0 0x8dffe01c01ffe3e0 0x237ff807007ff8f8

def z1131 : W := mkw 0x09bbdf8001da9800 0x026ef7e00076a600 0x0effffc001fffc03 0x83bffff0007fff00

def z1132 : W := mkw 0x0033800001928000 0x000ce0000064a000 0x043ee00001fce000 0x010fb800007f3800

def z1133 : W := mkw 0x1040024412ef1fbc 0x8410009104bbc7ef 0x0f40000001ff1ffc 0x03d00000007fc7ff

def z1134 : W := mkw 0x39bbdfc201dbdc80 0x0e6ef7f08076f720 0x0effffc301fffce3 0x83bffff0c07fff38

def z1135 : W := mkw 0x082a9a0001589800 0x020aa68000562600 0x0efefe0001fcfc03 0x03bfbf80007f3f00

def z1136 : W := mkw 0x38000244124d7d6d 0x0e00009104935f5b 0x0f400000001ffffc 0x03d000000007ffff

def z1137 : W := mkw 0x58400244137d1f3c 0xd610009104df47cf 0x0f40000001fc1f1c 0x03d00000007f07c7

def z1138 : W := mkw 0x07bffdbbec828000 0x01efff6efb20a000 0xf0bffffffe03e003 0xfc2fffffff80f800

def z1139 : W := mkw 0x10d911420ae316b4 0x8436445082b8c5ad 0x1bfd11c30fe31ffe 0x86ff4470c3f8c7ff

def z1140 : W := mkw 0x39aadfc00159dc00 0x0e6ab7f000567700 0x0efeffc001fcfc03 0x83bfbff0007f3f00

def z1141 : W := mkw 0x000464b9e4000000 0x0001192e79000000 0xf083fffffe000003 0xfc20ffffff800000

def z1142 : W := mkw 0x486e1830c1701210 0x521b860c305c0484 0xebfe1e3cf1e01f1f 0x7aff878f3c7807c7

def z1143 : W := mkw 0xc026203d01b6a3c0 0x3009880f406da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1144 : W := mkw 0x002e5cb0e4000000 0x000b972c39000000 0xf0be1ffcfe000003 0xfc2f87ff3f800000

def z1145 : W := mkw 0xc237a83f41b6a3c0 0x308dea0fd06da8f0 0xadffee3f71ffe3e1 0x6b7ffb8fdc7ff8f8

def z1146 : W := mkw 0x3dbbdfc0ffdbdc2d 0x0f6ef7f03ff6f70b 0x7effffc0fffffc1f 0x9fbffff03fffff07

def z1147 : W := mkw 0x001164cb268364e5 0x00045932c9a0d939 0x1001e1c30e03e0e0 0x84007870c380f838

def z1148 : W := mkw 0x07b7edbb6c000000 0x01edfb6edb000000 0xb0bfefff7e000001 0xec2ffbffdf800000

def z1149 : W := mkw 0x001564ab24000000 0x0005592ac9000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1150 : W := mkw 0xc244203f102423d8 0x7091080fc40908f6 0x8100003f000003fc 0x6040000fc00000ff

def z1151 : W := mkw 0x3791e5cb2e83e465 0x0de47972cba0f919 0x1001e1c30e03e0e0 0x84007870c380f838

def z1152 : W := mkw 0xc204203f262423e5 0x3081080fc98908f9 0x9100003f0e0003e0 0x6440000fc38000f8

def z1153 : W := mkw 0x07fffdbbece21290 0x01ffff6efb3884a4 0xfbffffffffe31fff 0xfefffffffff8c7ff

def z1154 : W := mkw 0xca22ee9d751ce949 0x7288bba75d473a52 0xa402ee1c701ce001 0x2900bb871c073800

def z1155 : W := mkw 0x058065892c000000 0x016019624b000000 0xf083fffffe000003 0xfc20ffffff800000

def z1156 : W := mkw 0x29bbdf800158d800 0x0a6ef7e000563600 0x0effffc001fcfc03 0x83bffff0007f3f00

def z1157 : W := mkw 0x8237a03b0192a0c0 0x208de80ec064a830 0x8cffe03f01ffe0e0 0x633ff80fc07ff838

def z1158 : W := mkw 0x0033800001b28280 0x000ce000006ca0a0 0x0dffe00001ffe3e0 0x037ff800007ff8f8

def z1159 : W := mkw 0x39bbfd8925d29000 0x0e6eff624974a400 0xf0bfffffffe00003 0xfc2ffffffff80000

def z1160 : W := mkw 0x486e1a34d17c1b18 0x521b868d345f06c6 0xe63e1e1cf1fc1c1f 0x398f87873c7f0707

def z1161 : W := mkw 0x39bbdfc003dbdc24 0x0e6ef7f000f6f709 0x5effffc08ffffc1f 0x97bffff023ffff07

def z1162 : W := mkw 0x00887589ac000000 0x00221d626b000000 0xf083fffffe000003 0xfc20ffffff800000

def z1163 : W := mkw 0x5840024413ff7ffd 0xd610009104ffdfff 0x0f40000001fffffc 0x03d00000007fffff

def z1164 : W := mkw 0xc226a03d0134a340 0x3089a80f404d28d0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1165 : W := mkw 0xc86e1a34d17cbb58 0x721b868d345f2ed6 0xeffe1e3cf1fcff1f 0x7bff878f3c7f3fc7

def z1166 : W := mkw 0x0015026612af6fed 0x0005409984abdbfb 0x0ffd002301fffffc 0x43ff4008c07fffff

def z1167 : W := mkw 0x07bffdbbec000000 0x01efff6efb000000 0xf03c1ffffe000003 0xfc0f07ffff800000

def z1168 : W := mkw 0x58ff1932c9f21290 0xd63fc64cb27c84a4 0xf0bf1fffffe00003 0xfc2fc7fffff80000

def z1169 : W := mkw 0x3840024413fffffd 0x8e10009104ffffff 0x0f40000001fffffc 0x03d00000007fffff

def z1170 : W := mkw 0x10cc77efbe6d7ffd 0x84331dfbef9b5fff 0xf3001ffffe001fff 0xfcc007ffff8007ff

def z1171 : W := mkw 0xc237803201b28280 0x308de00c806ca0a0 0x0dffe02301ffe3e0 0x437ff808c07ff8f8

def z1172 : W := mkw 0x00400244126d7f7d 0x00100091049b5fdf 0x0f40000001fffffc 0x03d00000007fffff

def z1173 : W := mkw 0xc237e4bb25b28280 0x308df92ec96ca0a0 0xf0bfffffffe00003 0xfc2ffffffff80000

def z1174 : W := mkw 0x392adec001dbdc00 0x0e4ab7b00076f700 0x0efefe0001fffc03 0x03bfbf80007fff00

def z1175 : W := mkw 0x486e1a74d37d7f7d 0x521b869d34df5fdf 0x0f7c000001fffffc 0x03df0000007fffff

def z1176 : W := mkw 0x0700e48924000000 0x01c0392249000000 0xf083fffffe000003 0xfc20ffffff800000

def z1177 : W := mkw 0x0000648924000000 0x0000192249000000 0xf002ffdcfe000003 0xbc00bff73f800000

def z1178 : W := mkw 0x10400244124d7d7d 0x8410009104935f5f 0x0f400000001ffffc 0x03d000000007ffff

def z1179 : W := mkw 0xc215203f00a623c0 0x3085480fc02988f0 0x8101003f000303e0 0x6040400fc000c0f8

def z1180 : W := mkw 0xc277a03f89b6a3d0 0xb09de80fe26da8f4 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1181 : W := mkw 0x2933ce80019ac800 0x0a4cf3a00066b200 0x043eee0001fce001 0x010fbb80007f3800

def z1182 : W := mkw 0x086e1a30c1781a10 0x021b868c305e0684 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1183 : W := mkw 0x37bffdbbec828000 0x0defff6efb20a000 0xf0bffffffe000003 0xfc2fffffff800000

def z1184 : W := mkw 0x3dbbdfc02ddbdc00 0x0f6ef7f00b76f700 0x1effffc00ffffc03 0x87bffff003ffff00

def z1185 : W := mkw 0x10dd116082e31634 0x0437445820b8c58d 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1186 : W := mkw 0x005d106282e316b4 0x00174418a0b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1187 : W := mkw 0x08085ec036495c2d 0x020217b00d92570b 0x72001fc0fe001c1f 0x9c8007f03f800707

def z1188 : W := mkw 0x0091658b2c000000 0x00245962cb000000 0xf083fffffe000003 0xfc20ffffff800000

def z1189 : W := mkw 0x1099314d36c7356d 0x04264c534db1cd5b 0xfbfd11ffffe31ffe 0xfeff447ffff8c7ff

def z1190 : W := mkw 0xc244203f882423d0 0xb091080fe20908f4 0x8100003f000003e0 0x6040000fc00000f8

def z1191 : W := mkw 0x8211e48b2482a0c0 0x20847922c920a830 0xf083fffffe03e0e3 0xfc20ffffff80f838

def z1192 : W := mkw 0x39bbdfc001dbdc00 0x0e6ef7f00076f700 0x4fffffe081ffff1f 0xd3fffff8207fffc7

def z1193 : W := mkw 0x39bbdfc037dbdc2d 0x0e6ef7f00df6f70b 0x7fffffe3ffffffff 0xdffffff8ffffffff

def z1194 : W := mkw 0x4037803601b68380 0x100de00d806da0e0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1195 : W := mkw 0x383b9a4001dbdc00 0x0e0ee6900076f700 0x0efffe0001fffc03 0x03bfff80007fff00

def z1196 : W := mkw 0x486e9a34d17c9b18 0x521ba68d345f26c6 0xeffefe3cf1fcff1f 0x7bffbf8f3c7f3fc7

def z1197 : W := mkw 0xc015202f01b6a3c0 0x3005480bc06da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1198 : W := mkw 0xc215203f00a623c0 0x3085480fc02988f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1199 : W := mkw 0x0000648924000000 0x0000192249000000 0xfbc3fffffe001f1f 0xfef0ffffff8007c7

def z1200 : W := mkw 0x58ee1b34d97c1b18 0xd63b86cd365f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1201 : W := mkw 0x109165c926836465 0x0424597249a0d919 0x1001e1c30e03e0e0 0x84007870c380f838

def z1202 : W := mkw 0x08400244124d7d7d 0x4210009104935f5f 0x0f400000001ffffc 0x03d000000007ffff

def z1203 : W := mkw 0x0000648924000000 0x0000192249000000 0xf0001ffffe000003 0xfc0007ffff800000

def z1204 : W := mkw 0x4237a03f01342340 0x108de80fc04d08d0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1205 : W := mkw 0x31dd91628ae396b4 0x8c776458a2b8e5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1206 : W := mkw 0x0000024412af6fed 0x0000009104abdbfb 0x0f40000001fffffc 0x03d00000007fffff

def z1207 : W := mkw 0x0211e48b24000000 0x00847922c9000000 0xf083fffffe000003 0xfc20ffffff800000

def z1208 : W := mkw 0x04006489ec000000 0x010019227b000000 0xf083fffffe000003 0xfc20ffffff800000

def z1209 : W := mkw 0xc244203ff62423fd 0x7091080ffd8908ff 0xf100003ffe0003fc 0x7c40000fff8000ff

def z1210 : W := mkw 0xc244203fda2423fc 0xf091080ff68908ff 0xf100003ffe0003fc 0x7c40000fff8000ff

def z1211 : W := mkw 0x03bffdbb24000000 0x00efff6ec9000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1212 : W := mkw 0xc226a03d01b6a3c0 0x3089a80f406da8f0 0x8dfee03c01ffe3e0 0x637fb80f007ff8f8

def z1213 : W := mkw 0x2133c4800192c000 0x084cf1200064b000 0x0cffe00001ffe000 0x033ff800007ff800

def z1214 : W := mkw 0x39fbdfc089dbdc10 0x8e7ef7f02276f704 0x0effffc001fffc03 0x83bffff0007fff00

def z1215 : W := mkw 0x17bffdbbec820080 0x85efff6efb208020 0xf0bffffffe000003 0xfc2fffffff800000

def z1216 : W := mkw 0x05ae7db9ec000000 0x016b9f6e7b000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1217 : W := mkw 0xc277a03f81b6a3d0 0x309de80fe06da8f4 0xcdffe03f81ffe3fc 0x737ff80fe07ff8ff

def z1218 : W := mkw 0x05bf5db2ec000000 0x016fd76cbb000000 0xf0bf1ffffe000003 0xfc2fc7ffff800000

def z1219 : W := mkw 0xc204203f002423c0 0x3081080fc00908f0 0x89c1003f000303e0 0x6270400fc000c0f8

def z1220 : W := mkw 0x303380400193c400 0x0c0ce0100064f100 0x0cffe00001ffe000 0x033ff800007ff800

def z1221 : W := mkw 0xc237a03f51b6a3c8 0x708de80fd46da8f2 0xadffe03f71ffe3e0 0x6b7ff80fdc7ff8f8

def z1222 : W := mkw 0x3833800001d29000 0x0e0ce0000074a400 0x0cffe00001ffe000 0x033ff800007ff800

def z1223 : W := mkw 0x4e6e1a36d97c1b18 0x539b868db65f06c6 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1224 : W := mkw 0x07bffdbbec006041 0x01efff6efb001810 0xf0bffffffe00e003 0xfc2fffffff803800

def z1225 : W := mkw 0x001146c0008b4c00 0x000451b00022d300 0x0effffc001fffc03 0x83bffff0007fff00

def z1226 : W := mkw 0x3191e5cb2e83e4e5 0x8c647972cba0f939 0x1001e1c30e03e0e0 0x84007870c380f838

def z1227 : W := mkw 0x3791e5cb2e83c4a4 0x8de47972cba0f129 0x1001e1c30e03e0e0 0x84007870c380f838

def z1228 : W := mkw 0x07aefdbbec000000 0x01ebbf6efb000000 0xf002fffffe000003 0xfc00bfffff800000

def z1229 : W := mkw 0x8215a02f00a6a3c0 0x2085680bc029a8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1230 : W := mkw 0xc244203f802423d0 0x3091080fe00908f4 0xc100003f800003fc 0x7040000fe00000ff

def z1231 : W := mkw 0x109d11628ac31424 0x04274458a2b0c509 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1232 : W := mkw 0x00000244120d6d6d 0x0000009104835b5b 0x0fc10023001ffffc 0x43f04008c007ffff

def z1233 : W := mkw 0x11bbddc001d39400 0x046ef7700074e500 0x0effffc001fffc03 0x83bffff0007fff00

def z1234 : W := mkw 0x0037a02f01b6a3c0 0x000de80bc06da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1235 : W := mkw 0xc204203d00242340 0x3081080f400908d0 0x8100003c00000300 0x6040000f000000c0

def z1236 : W := mkw 0x4f22ee9d751c6949 0x53c8bba75d471a52 0xa402ee1c701ce001 0x2900bb871c073800

def z1237 : W := mkw 0xc237827613bfefed 0x308de09d84effbfb 0x0f7c000001fffffc 0x03df0000007fffff

def z1238 : W := mkw 0x0011004002830424 0x0004401000a0c109 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1239 : W := mkw 0x01bffdb9e4000000 0x006fff6e79000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1240 : W := mkw 0xc204203f0a2423e4 0xb081080fc28908f9 0x9100003f0e0003e0 0x6440000fc38000f8

def z1241 : W := mkw 0x072efcb9e4000000 0x01cbbf2e79000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1242 : W := mkw 0x07bffdbbec200200 0x01efff6efb080080 0xf9ffffffffe00303 0xfe7ffffffff800c0

def z1243 : W := mkw 0x486e1a36d97c1b18 0x521b868db65f06c6 0xfffe1e3ffffc1f1f 0x7fff878fffff07c7

def z1244 : W := mkw 0x39bb990001d29000 0x0e6ee6400074a400 0x043ee00001fce000 0x010fb800007f3800

def z1245 : W := mkw 0x005500628aa306b4 0x80154018a2a8c1ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1246 : W := mkw 0xc637a03fc9b6a3c0 0x318de80ff26da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1247 : W := mkw 0x3199d7c000cbdc00 0x0c6675f00032f700 0x0effffc001fffc03 0x83bffff0007fff00

def z1248 : W := mkw 0xb391e5cb2683e4e5 0x2ce47972c9a0f939 0x1001e1c30e03e0e0 0x84007870c380f838

def z1249 : W := mkw 0x10cc11608a611634 0x843304582298458d 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1250 : W := mkw 0x10bb910001d29000 0x042ee4400074a400 0x0cffe00001ffe000 0x033ff800007ff800

def z1251 : W := mkw 0x082e1a34d15c1908 0x020b868d34570642 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1252 : W := mkw 0x39fbdfc0bfdbdc3d 0x8e7ef7f02ff6f70f 0x7effffc0fffffc1f 0x9fbffff03fffff07

def z1253 : W := mkw 0x48260a34513c0b08 0x5209828d144f02c2 0xeffe1e3cf1fc1f1f 0x7bff878f3c7f07c7

def z1254 : W := mkw 0x00bf7dbbec000000 0x002fdf6efb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1255 : W := mkw 0x39bbdfc20bdbdca4 0x8e6ef7f082f6f729 0x5fffffe38fffffff 0xd7fffff8e3ffffff

def z1256 : W := mkw 0x01bbdfc0019bcc00 0x006ef7f00066f300 0x0effffc001fffc03 0x83bffff0007fff00

def z1257 : W := mkw 0x0fbffdbbed501000 0x03efff6efb540400 0xf0bfffffffe00003 0xfc2ffffffff80000

def z1258 : W := mkw 0x07bffdbbec401000 0x01efff6efb100400 0xfaffffffffe01c03 0xfebffffffff80700

def z1259 : W := mkw 0x15dd1962cae316b4 0x85774658b2b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1260 : W := mkw 0x486e1a34d17c1b18 0x521b868d345f06c6 0xeffffe3cf1ffff1f 0x7bffff8f3c7fffc7

def z1261 : W := mkw 0x38bb934001dbdc00 0x0e2ee4d00076f700 0x0efff1c001fffc02 0x83bffc70007fff00

def z1262 : W := mkw 0x9791e5cb2e83a4e4 0xa5e47972cba0e939 0x1001e1c30e03e0e0 0x84007870c380f838

def z1263 : W := mkw 0xc233a01f0196a1c0 0x308ce807c065a870 0x8cffe01f01ffe0e0 0x233ff807c07ff838

def z1264 : W := mkw 0x293bde8001dad800 0x0a4ef7a00076b600 0x0efffe0001fffc03 0x03bfff80007fff00

def z1265 : W := mkw 0x0600648b2c000000 0x01801922cb000000 0xf083fffffe000003 0xfc20ffffff800000

def z1266 : W := mkw 0x0004202f362423ed 0x0001080bcd8908fb 0xf100003ffe0003fc 0x7c40000fff8000ff

def z1267 : W := mkw 0x00dd112288e21290 0x00374448a23884a4 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1268 : W := mkw 0x17fffdbbece21290 0x85ffff6efb3884a4 0xfbffffffffe01f1f 0xfefffffffff807c7

def z1269 : W := mkw 0x0237a03f00a623c0 0x008de80fc02988f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1270 : W := mkw 0x023ffcbbe4000000 0x008fff2ef9000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1271 : W := mkw 0x803380000192a0c0 0x200ce0000064a830 0x0cffe00001ffe0e0 0x033ff800007ff838

def z1272 : W := mkw 0x484c7efdf66d7f7d 0x52131fbf7d9b5fdf 0xf3001ffffe001fff 0xfcc007ffff8007ff

def z1273 : W := mkw 0x486e1a34d17c1b18 0x521b868d345f06c6 0xefff1e3ff1ff1fff 0x7bffc78ffc7fc7ff

def z1274 : W := mkw 0x3933cec001dbdc00 0x0e4cf3b00076f700 0x0effee0001fffc01 0x03bffb80007fff00

def z1275 : W := mkw 0x003b900001d29000 0x000ee4000074a400 0x0efff00001fffc02 0x03bffc00007fff00

def z1276 : W := mkw 0x07aafd99ec000000 0x01eabf667b000000 0xf083fffffe000003 0xfc20ffffff800000

def z1277 : W := mkw 0x1000024412cf7d6d 0x0400009104b3df5b 0x0f40000001fffffc 0x03d00000007fffff

def z1278 : W := mkw 0x07bffdbbec000000 0x01efff6efb000000 0xf03effdcfe000003 0xbc0fbff73f800000

def z1279 : W := mkw 0x15c85fc0fe495c3d 0x857217f03f92570f 0x72001fc0fe001c1f 0x9c8007f03f800707

def z1280 : W := mkw 0x0033a0090192a040 0x000ce8024064a810 0x0cffe00301ffe0e0 0x033ff800c07ff838

def z1281 : W := mkw 0x07fffdbbec200210 0x01ffff6efb080084 0xf1bffffffe00031f 0xfc6fffffff8000c7

def z1282 : W := mkw 0x4037203f01b623c0 0x100dc80fc06d88f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1283 : W := mkw 0x0791e58b2c000000 0x01e47962cb000000 0xb003efdf7e000001 0xac00fbf7df800000

def z1284 : W := mkw 0x07bbfd8b2c000000 0x01eeff62cb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1285 : W := mkw 0x3fbffdbbec401000 0x0fefff6efb100400 0xf0bffffffe000003 0xfc2fffffff800000

def z1286 : W := mkw 0x17dd91628ae316b4 0x85f76458a2b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1287 : W := mkw 0x07bffdbbec002040 0x01efff6efb000810 0xf0bffffffe03e0e3 0xfc2fffffff80f838

def z1288 : W := mkw 0x0133cc8001928000 0x004cf3200064a000 0x0cffee0001ffe001 0x033ffb80007ff800

def z1289 : W := mkw 0x0011200d00862140 0x0004480340218850 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1290 : W := mkw 0x6922ee9d751ce949 0x5a48bba75d473a52 0xa402ee1c701ce001 0x2900bb871c073800

def z1291 : W := mkw 0x48ee1b34d97c1b18 0x523b86cd365f06c6 0xfffe1ffcfffc1f1f 0xffff87ff3fff07c7

def z1292 : W := mkw 0x48dd1326997c1b18 0x523744c9a65f06c6 0x5ffd11e38ffc1f1e 0xd7ff4478e3ff07c7

def z1293 : W := mkw 0x109d116202e316a4 0x0427445880b8c5a9 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1294 : W := mkw 0x00dd11628a611634 0x00374458a298458d 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1295 : W := mkw 0x486a1a14517c1b18 0x521a8685145f06c6 0xaffe1e1c71fc1f1f 0x2bff87871c7f07c7

def z1296 : W := mkw 0x0dc85fc0fe495c3d 0x437217f03f92570f 0x72001fc0fe001c1f 0x9c8007f03f800707

def z1297 : W := mkw 0x07b3ed9b6c000000 0x01ecfb66db000000 0xf083fffffe000003 0xfc20ffffff800000

def z1298 : W := mkw 0x8233800201928080 0x208ce0008064a020 0x0cffe00001ffe000 0x033ff800007ff800

def z1299 : W := mkw 0x39c85fc002495c34 0x8e7217f00092570d 0x02001fc000001c1f 0x808007f000000707

def z1300 : W := mkw 0xc7bffdbbedb28280 0x31efff6efb6ca0a0 0xf9ffffffffe303e3 0xfe7ffffffff8c0f8

def z1301 : W := mkw 0x7840024413ffdfbc 0xde10009104fff7ef 0x0f40000001fffffc 0x03d00000007fffff

def z1302 : W := mkw 0x00400244122d6ffd 0x80100091048b5bff 0x0f400000001ffffc 0x03d000000007ffff

def z1303 : W := mkw 0x10dd1962cae316b4 0x84374658b2b8c5ad 0x7bfd1fe3ffe31fff 0xdeff47f8fff8c7ff

def z1304 : W := mkw 0xcfff9932c9f29290 0x73ffe64cb27ca4a4 0x003c000001e00000 0x000f000000780000

def z1305 : W := mkw 0x07a2ed996c000000 0x01e8bb665b000000 0xb002efdc7e000001 0xac00bbf71f800000

def z1306 : W := mkw 0x40400244122d6f7d 0x50100091048b5bdf 0x0f400000001ffffc 0x03d000000007ffff

def z1307 : W := mkw 0xc204203f342423c9 0x3081080fcd0908f2 0xa100003f700003e0 0x6840000fdc0000f8

def z1308 : W := mkw 0x1033804001d39400 0x040ce0100074e500 0x0effe00001fffc00 0x03bff800007fff00

def z1309 : W := mkw 0x10b381420b9384a4 0x842ce05082e4e129 0x1cffe1c30fffe0e0 0x873ff870c3fff838

def z1310 : W := mkw 0x11bbdfc000cb5c00 0x046ef7f00032d700 0x0effffc001fffc03 0x83bffff0007fff00

def z1311 : W := mkw 0xc7b7a13f09b6a3c0 0x31ede84fc26da8f0 0x8dffe03f01ffe3e0 0x637ff80fc07ff8f8

def z1312 : W := mkw 0x0033c4c00193c400 0x000cf1300064f100 0x0cffe1c001ffe000 0x833ff870007ff800

def z1313 : W := mkw 0x08226e8d351c6949 0x02089ba34d471a52 0xa402ee1c701ce001 0x2900bb871c073800

def z1314 : W := mkw 0xd7fffdbbedf29290 0xb5ffff6efb7ca4a4 0xf0bfffffffe00003 0xfc2ffffffff80000

def z1315 : W := mkw 0x9291e5cb2e83e4e5 0xa4a47972cba0f939 0x1001e1c30e03e0e0 0x84007870c380f838

def z1316 : W := mkw 0x02bff5bbac000000 0x00affd6eeb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1317 : W := mkw 0x09bbdfc001595c00 0x026ef7f000565700 0x0effffc001fffc03 0x83bffff0007fff00

def z1318 : W := mkw 0x18dd1962cae316b4 0xc6374658b2b8c5ad 0x5bfd11e38fe31ffe 0xd6ff4478e3f8c7ff

def z1319 : W := mkw 0x00bb910001928000 0x002ee4400064a000 0x0cfff1c001ffe002 0x833ffc70007ff800

def z1320 : W := mkw 0x0000648924006041 0x0000192249001810 0xf083fffffe00e003 0xfc20ffffff803800

def z1321 : W := mkw 0xc644203fee2423f4 0xb191080ffb8908fd 0xf100003ffe0003fc 0x7c40000fff8000ff

def z1322 : W := mkw 0x062e7cbbec000000 0x018b9f2efb000000 0xf0bffffffe000003 0xfc2fffffff800000

def z1323 : W := mkw 0x39bb9b0001da9800 0x0e6ee6c00076a600 0x0efffe0001fffc03 0x03bfff80007fff00

def z1324 : W := mkw 0x000464abac000000 0x0001192aeb000000 0xf083fffffe000003 0xfc20ffffff800000

def z1325 : W := mkw 0x10000244128f6ded 0x8400009104a3db7b 0x0f400000001ffffc 0x03d000000007ffff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z7]),(0,[z8,z2,z9,z3,z4,z5,z6]),(0,[z2,z10,z11,z3,z4,z5,z6]),(1,[z2,z12,z3,z4,z5,z6]),(0,[z2,z13,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z14,z4,z5,z6]),(0,[z2,z11,z3,z4,z15,z5,z6]),(0,[z2,z16,z11,z3,z5,z6,z17]),(0,[z2,z11,z3,z4,z18,z5,z19])],[(0,[z20,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z21,z4,z22,z5,z6]),(0,[z2,z16,z11,z21,z3,z5,z6]),(0,[z2,z16,z11,z23,z3,z5,z6])],[(0,[z2,z11,z3,z4,z5,z24,z6]),(0,[z25,z2,z11,z3,z4,z5,z6]),(0,[z2,z26,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z27,z5,z6]),(0,[z2,z11,z3,z4,z28,z5,z6])],[(0,[z1,z2,z29,z3,z4,z5,z6]),(0,[z8,z2,z3,z30,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z31,z6]),(0,[z32,z2,z11,z3,z4,z5,z6]),(1,[z2,z11,z4,z33,z5,z6]),(1,[z2,z11,z3,z34,z4,z6]),(0,[z2,z35,z11,z3,z4,z5,z6]),(0,[z2,z36,z37,z3,z4,z5,z6]),(0,[z2,z38,z11,z4,z5,z6,z7]),(0,[z2,z11,z3,z4,z5,z6,z39])],[],[(0,[z40,z2,z11,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z41]),(0,[z0,z2,z11,z42,z3,z4,z6]),(0,[z43,z2,z11,z3,z4,z5,z6]),(0,[z44,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z45,z6]),(0,[z2,z11,z21,z3,z5,z46,z6]),(0,[z2,z11,z3,z47,z5,z46,z6])],[(0,[z48,z2,z11,z23,z3,z4,z5])]],
   [[(0,[z49,z2,z11,z3,z4,z5,z6]),(1,[z2,z3,z4,z50,z5,z6]),(0,[z2,z11,z51,z3,z4,z5,z6]),(1,[z48,z2,z16,z11,z3,z5]),(1,[z2,z3,z4,z5,z52,z6]),(1,[z2,z11,z3,z4,z5,z53]),(0,[z2,z11,z3,z4,z5,z54,z6]),(0,[z2,z11,z55,z3,z4,z5,z56]),(0,[z2,z11,z3,z5,z46,z56,z6]),(0,[z2,z11,z3,z5,z46,z6,z57])],[(0,[z2,z58,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z59])],[(0,[z0,z2,z11,z3,z4,z60,z6]),(0,[z61,z2,z11,z3,z5,z46,z6]),(0,[z2,z62,z11,z3,z4,z5,z6])],[(0,[z8,z63,z2,z3,z4,z5,z6]),(0,[z2,z11,z64,z3,z4,z5,z6]),(0,[z0,z11,z3,z4,z5,z65,z6]),(0,[z61,z2,z11,z3,z66,z4,z5]),(0,[z2,z11,z3,z67,z4,z5,z6]),(1,[z2,z11,z55,z4,z5,z56]),(0,[z2,z11,z3,z68,z4,z5,z6])],[(0,[z1,z2,z42,z3,z4,z5,z6]),(0,[z2,z11,z3,z69,z70,z5,z6]),(1,[z2,z11,z3,z4,z71,z6]),(0,[z2,z72,z11,z3,z4,z5,z73]),(0,[z2,z74,z75,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z76,z6])],[(0,[z1,z2,z77,z3,z4,z5,z6]),(0,[z2,z78,z11,z3,z4,z5,z6])],[(0,[z2,z11,z3,z79,z4,z5,z6]),(1,[z2,z11,z80,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z81]),(0,[z2,z82,z11,z3,z4,z83,z5]),(0,[z2,z84,z11,z3,z4,z5,z6])],[(1,[z85,z11,z3,z70,z5,z6]),(0,[z86,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z87,z4,z5,z6]),(0,[z2,z11,z3,z88,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z89])]],
   [[(0,[z8,z2,z3,z47,z4,z5,z6]),(0,[z2,z11,z3,z90,z4,z70,z5]),(0,[z2,z11,z3,z4,z91,z5,z6]),(0,[z2,z92,z11,z3,z4,z5,z6]),(1,[z2,z16,z11,z3,z5,z46])],[(1,[z8,z1,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z46,z6]),(0,[z2,z11,z93,z3,z79,z4,z5]),(0,[z85,z2,z11,z3,z70,z5,z6]),(0,[z2,z11,z3,z4,z5,z94,z6]),(1,[z2,z16,z95,z3,z5,z6]),(0,[z2,z11,z3,z4,z96,z5,z6])],[(0,[z2,z11,z3,z4,z5,z6,z97]),(0,[z2,z11,z3,z4,z5,z6,z98]),(0,[z2,z11,z3,z66,z4,z5,z17]),(0,[z2,z11,z3,z99,z4,z5,z6]),(0,[z2,z100,z11,z3,z69,z5,z6])],[(0,[z1,z2,z100,z3,z4,z5,z6]),(0,[z101,z2,z11,z3,z5,z46,z6]),(0,[z2,z16,z11,z3,z102,z5,z6])],[(0,[z1,z2,z103,z3,z4,z5,z6]),(1,[z0,z11,z3,z4,z65,z6]),(0,[z2,z104,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z105,z6]),(0,[z2,z11,z3,z4,z106,z5,z6])],[(0,[z107,z2,z11,z3,z4,z5,z6]),(0,[z32,z2,z16,z11,z3,z5,z6]),(0,[z2,z108,z11,z3,z4,z5,z6]),(1,[z2,z16,z11,z3,z5,z109]),(0,[z2,z110,z11,z3,z4,z5,z6]),(0,[z2,z11,z111,z4,z83,z5,z6]),(0,[z2,z11,z3,z4,z112,z5,z6]),(0,[z113,z2,z11,z3,z4,z5,z6]),(0,[z2,z35,z16,z11,z3,z5,z6]),(1,[z2,z16,z114,z3,z5,z6])],[(1,[z1,z2,z16,z3,z5,z6]),(0,[z1,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z115,z4,z70,z6]),(0,[z2,z11,z3,z4,z5,z6,z116]),(0,[z0,z2,z11,z3,z5,z46,z6])],[(0,[z1,z2,z3,z117,z4,z5,z6]),(0,[z118,z2,z11,z3,z4,z5,z6]),(0,[z2,z119,z11,z117,z4,z5,z6]),(0,[z2,z120,z11,z3,z4,z5,z6])]],
   [[(0,[z85,z1,z2,z3,z4,z5,z6]),(0,[z121,z8,z2,z3,z4,z5,z6]),(0,[z2,z122,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z123,z6]),(0,[z48,z2,z11,z3,z4,z60,z5]),(0,[z2,z124,z11,z3,z4,z5,z6]),(0,[z2,z36,z16,z11,z3,z5,z6]),(0,[z2,z11,z3,z4,z125,z5,z6]),(0,[z126,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z127,z3,z4,z5,z6])],[(0,[z2,z11,z3,z128,z4,z5,z6]),(0,[z2,z11,z3,z4,z129,z5,z6]),(1,[z2,z11,z130,z3,z5,z6]),(0,[z48,z2,z11,z55,z3,z4,z5]),(0,[z2,z37,z3,z4,z131,z5,z6]),(0,[z2,z11,z3,z132,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z133,z6])],[(0,[z2,z3,z134,z4,z70,z5,z6]),(0,[z2,z11,z3,z135,z4,z5,z6]),(0,[z2,z11,z3,z4,z136,z5,z6]),(0,[z2,z16,z11,z3,z22,z5,z6]),(0,[z2,z11,z3,z4,z137,z5,z6]),(1,[z2,z11,z23,z3,z4,z105])],[(0,[z63,z2,z11,z79,z4,z5,z6]),(0,[z138,z2,z11,z3,z4,z5,z6]),(0,[z139,z2,z11,z42,z3,z4,z6]),(0,[z2,z11,z3,z4,z5,z140,z6])],[(1,[z2,z3,z141,z4,z5,z6]),(0,[z2,z3,z117,z4,z5,z6,z17]),(0,[z2,z11,z3,z4,z142,z5,z6]),(0,[z2,z9,z11,z3,z4,z5,z17])],[(0,[z2,z11,z143,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z65,z6]),(0,[z2,z37,z3,z117,z4,z5,z6]),(0,[z2,z11,z3,z4,z144,z5,z6]),(0,[z2,z11,z3,z4,z145,z5,z6]),(0,[z2,z11,z3,z4,z60,z5,z6]),(0,[z2,z11,z3,z4,z5,z105,z6])],[(0,[z1,z2,z3,z4,z5,z24,z6]),(0,[z146,z2,z11,z3,z4,z5,z6]),(1,[z2,z11,z3,z147,z5,z6]),(0,[z148,z2,z11,z3,z4,z5,z6]),(1,[z2,z149,z3,z4,z5,z6])],[(0,[z139,z2,z11,z3,z4,z60,z6]),(0,[z2,z11,z3,z4,z5,z6,z6]),(0,[z2,z16,z11,z3,z150,z5,z6]),(0,[z2,z11,z151,z3,z4,z5,z6]),(0,[z2,z152,z11,z3,z4,z5,z6]),(0,[z2,z95,z11,z3,z4,z5,z6])]],
   [[(0,[z2,z153,z103,z3,z4,z5,z6]),(0,[z2,z11,z154,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z155,z46,z6]),(0,[z2,z11,z55,z3,z4,z5,z7])],[(0,[z48,z1,z2,z3,z4,z5,z6]),(0,[z8,z8,z2,z3,z4,z5,z6]),(0,[z48,z2,z11,z3,z4,z5,z156]),(0,[z2,z11,z3,z4,z5,z157,z6]),(0,[z2,z11,z3,z5,z6,z158,z41])],[(1,[z2,z153,z3,z4,z5,z6]),(0,[z2,z153,z11,z3,z4,z5,z6]),(0,[z2,z159,z11,z3,z4,z5,z6]),(0,[z2,z38,z11,z3,z4,z5,z56]),(0,[z2,z11,z3,z47,z4,z31,z6]),(1,[z2,z11,z3,z4,z5,z19]),(0,[z2,z11,z160,z3,z4,z5,z6])],[(0,[z2,z161,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z162]),(0,[z2,z11,z23,z3,z4,z5,z105])],[(0,[z163,z2,z11,z3,z4,z5,z6]),(0,[z11,z3,z30,z4,z70,z5,z6]),(0,[z2,z11,z3,z4,z5,z164,z6]),(0,[z2,z11,z165,z3,z4,z5,z6]),(0,[z2,z166,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z167]),(0,[z2,z11,z3,z4,z5,z6,z168])],[(1,[z61,z11,z3,z4,z5,z169]),(0,[z2,z11,z170,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z171,z6]),(0,[z32,z2,z11,z4,z5,z56,z6]),(0,[z2,z172,z11,z3,z4,z5,z6])],[(0,[z2,z173,z11,z3,z4,z5,z6]),(0,[z2,z110,z16,z11,z3,z5,z6]),(0,[z2,z11,z3,z5,z46,z174,z6])]],
   [[(1,[z1,z2,z3,z5,z46,z6]),(0,[z1,z2,z16,z11,z3,z5,z6]),(0,[z175,z2,z11,z3,z4,z5,z6]),(0,[z2,z176,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z177]),(0,[z2,z11,z111,z3,z69,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z178])],[(0,[z2,z11,z179,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z180]),(0,[z2,z181,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z182,z4,z5,z6]),(1,[z2,z36,z3,z4,z183,z6]),(1,[z2,z11,z3,z4,z184,z5]),(0,[z2,z11,z3,z69,z5,z46,z6]),(0,[z2,z11,z3,z4,z185,z5,z6])],[(0,[z186,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z79,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z187,z6]),(0,[z188,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z105,z6,z41])],[(0,[z2,z11,z3,z4,z189,z5,z6]),(0,[z139,z2,z11,z3,z5,z46,z6]),(1,[z2,z190,z3,z4,z5,z6]),(0,[z191,z2,z11,z3,z4,z5,z6]),(0,[z2,z192,z11,z3,z4,z5,z6])],[(0,[z193,z2,z11,z3,z4,z5,z6]),(0,[z194,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z4,z5,z6]),(0,[z2,z11,z3,z195,z4,z5,z6]),(0,[z2,z36,z11,z3,z4,z183,z6]),(0,[z2,z11,z3,z4,z184,z5,z6]),(0,[z2,z11,z196,z3,z4,z5,z6])],[(0,[z2,z11,z3,z197,z4,z5,z6]),(0,[z32,z2,z74,z11,z4,z5,z6]),(0,[z2,z11,z3,z198,z4,z5,z6]),(0,[z2,z100,z11,z111,z4,z5,z6]),(0,[z2,z38,z11,z55,z4,z5,z6]),(0,[z2,z11,z199,z3,z4,z5,z6]),(0,[z200,z2,z11,z3,z4,z5,z6])],[(0,[z85,z2,z11,z3,z5,z46,z6]),(1,[z2,z11,z3,z201,z5,z6]),(0,[z2,z77,z11,z3,z142,z5,z6]),(0,[z2,z16,z11,z111,z3,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z202]),(0,[z2,z203,z11,z3,z4,z5,z6]),(0,[z2,z11,z42,z3,z5,z31,z6])],[(0,[z8,z2,z3,z4,z102,z5,z6]),(0,[z11,z103,z3,z79,z4,z5,z6]),(0,[z2,z204,z11,z3,z79,z5,z6]),(0,[z2,z11,z205,z3,z4,z70,z6]),(0,[z2,z11,z3,z4,z5,z6,z206]),(0,[z2,z11,z3,z4,z207,z5,z6]),(0,[z2,z11,z3,z4,z208,z5,z6]),(0,[z2,z9,z3,z4,z131,z5,z6]),(1,[z2,z209,z3,z4,z5,z6]),(0,[z2,z11,z42,z3,z47,z5,z6]),(0,[z2,z16,z114,z3,z4,z5,z6])]],
   [[(0,[z2,z210,z11,z3,z4,z5,z6]),(0,[z2,z72,z11,z3,z5,z46,z6]),(0,[z2,z11,z3,z4,z211,z5,z6]),(0,[z2,z74,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z212,z5,z6]),(0,[z213,z2,z11,z3,z4,z5,z6])],[(0,[z2,z16,z11,z3,z4,z5,z41])],[(0,[z2,z103,z3,z141,z4,z5,z6]),(0,[z2,z11,z3,z214,z4,z5,z6]),(0,[z2,z11,z3,z215,z4,z5,z6]),(0,[z2,z11,z216,z3,z4,z5,z6]),(0,[z2,z9,z11,z3,z4,z5,z6])],[(0,[z8,z2,z3,z69,z4,z5,z6]),(0,[z2,z217,z3,z4,z70,z5,z6]),(1,[z61,z2,z16,z11,z3,z5]),(0,[z2,z9,z3,z117,z4,z5,z6])],[(1,[z8,z2,z3,z4,z5,z6]),(0,[z2,z36,z3,z4,z5,z183,z6]),(0,[z2,z11,z3,z4,z5,z218,z6]),(0,[z2,z11,z3,z5,z105,z46,z6])],[(0,[z32,z11,z3,z79,z4,z5,z6]),(0,[z2,z11,z3,z219,z4,z5,z6]),(0,[z2,z11,z3,z5,z220,z46,z6])],[(0,[z8,z2,z3,z4,z22,z5,z6]),(0,[z221,z2,z11,z3,z4,z5,z6]),(0,[z2,z36,z222,z3,z4,z5,z6]),(0,[z2,z223,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z56,z6]),(0,[z2,z11,z3,z66,z4,z5,z41]),(0,[z2,z11,z3,z4,z5,z6,z57])],[(0,[z2,z11,z3,z4,z224,z5,z6]),(0,[z2,z11,z3,z225,z4,z5,z6]),(0,[z48,z2,z11,z3,z5,z46,z6])]],
   [[(0,[z1,z2,z3,z4,z142,z5,z6]),(0,[z2,z11,z3,z4,z5,z226,z6]),(0,[z48,z2,z11,z3,z66,z4,z5]),(0,[z2,z11,z3,z4,z227,z5,z6]),(0,[z2,z11,z3,z5,z46,z6,z162])],[(0,[z32,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z65,z6]),(0,[z1,z2,z3,z4,z60,z5,z6]),(0,[z1,z2,z3,z4,z5,z105,z6]),(0,[z1,z2,z143,z3,z4,z5,z6]),(1,[z8,z228,z3,z4,z5,z6]),(0,[z229,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z230,z5,z6]),(0,[z2,z16,z29,z11,z3,z5,z6]),(0,[z2,z11,z231,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z7]),(0,[z2,z232,z11,z3,z4,z5,z6]),(0,[z0,z2,z74,z11,z3,z4,z6]),(0,[z233,z2,z11,z3,z4,z5,z6]),(1,[z2,z29,z3,z4,z5,z17]),(0,[z2,z16,z11,z3,z5,z109,z6]),(0,[z234,z2,z11,z3,z4,z5,z6]),(1,[z2,z11,z3,z47,z18,z6]),(1,[z2,z235,z3,z4,z5,z6])],[(0,[z48,z2,z16,z11,z3,z4,z5]),(0,[z61,z2,z11,z3,z14,z5,z6]),(0,[z2,z236,z11,z3,z5,z6,z17]),(0,[z2,z11,z55,z4,z5,z56,z6])],[(0,[z237,z8,z2,z3,z4,z5,z6]),(0,[z238,z2,z11,z3,z4,z5,z6]),(0,[z2,z239,z11,z3,z4,z5,z6]),(0,[z2,z29,z11,z3,z5,z46,z6]),(0,[z2,z240,z11,z3,z4,z5,z6]),(0,[z2,z11,z42,z3,z5,z46,z6])],[(0,[z8,z2,z29,z3,z4,z5,z6]),(0,[z2,z11,z241,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z242]),(0,[z2,z243,z11,z3,z4,z5,z6])],[(0,[z49,z1,z2,z3,z4,z5,z6]),(0,[z244,z8,z2,z3,z4,z5,z6]),(0,[z8,z48,z2,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z245,z6]),(0,[z2,z77,z11,z3,z4,z5,z6]),(0,[z246,z2,z11,z3,z4,z5,z6])],[(0,[z32,z63,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z247,z4,z5,z6]),(0,[z2,z11,z3,z248,z4,z5,z6]),(0,[z2,z11,z3,z249,z4,z5,z6])]],
   [[(0,[z1,z2,z119,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z41]),(0,[z2,z250,z11,z4,z5,z6,z156]),(0,[z2,z11,z3,z4,z5,z251,z6]),(0,[z2,z37,z11,z3,z4,z131,z6]),(0,[z2,z203,z16,z11,z3,z5,z6]),(1,[z2,z16,z11,z3,z5,z41]),(1,[z2,z16,z11,z3,z5,z105]),(0,[z2,z11,z252,z3,z4,z5,z6]),(1,[z2,z16,z11,z3,z5,z253])],[(0,[z2,z254,z3,z79,z4,z5,z6]),(0,[z2,z255,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z256,z6]),(0,[z2,z11,z3,z4,z257,z5,z6]),(0,[z2,z16,z152,z11,z3,z5,z6])],[(0,[z1,z2,z16,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z258,z5,z6]),(1,[z2,z11,z259,z4,z5,z6]),(0,[z2,z11,z3,z4,z260,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z261]),(0,[z262,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z111,z3,z5,z46,z6])],[(1,[z2,z254,z3,z4,z5,z6]),(0,[z63,z2,z11,z4,z5,z56,z6]),(0,[z2,z11,z263,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z264]),(0,[z2,z16,z77,z11,z3,z5,z6]),(0,[z2,z11,z3,z4,z5,z109,z6]),(0,[z2,z11,z3,z4,z5,z265,z6]),(0,[z2,z11,z3,z266,z4,z5,z6])],[(0,[z2,z11,z103,z3,z5,z46,z6]),(0,[z2,z11,z3,z4,z5,z267,z6]),(0,[z2,z268,z11,z3,z4,z5,z6]),(0,[z2,z11,z269,z3,z4,z5,z6]),(0,[z270,z2,z11,z3,z5,z46,z6])],[(1,[z2,z11,z64,z3,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z271]),(0,[z2,z272,z11,z3,z4,z70,z5]),(0,[z2,z11,z3,z4,z5,z5,z6]),(1,[z2,z273,z3,z4,z5,z6]),(0,[z2,z274,z11,z3,z4,z5,z6]),(0,[z2,z11,z42,z3,z4,z18,z6])],[(0,[z8,z2,z42,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z275,z5,z6]),(0,[z2,z11,z276,z3,z4,z5,z6]),(0,[z2,z11,z130,z3,z5,z65,z6]),(0,[z2,z11,z277,z3,z4,z5,z6]),(0,[z2,z72,z11,z3,z4,z5,z53]),(0,[z2,z278,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z279])],[(0,[z8,z2,z77,z3,z4,z5,z6]),(0,[z2,z280,z11,z3,z79,z4,z5]),(0,[z2,z11,z281,z3,z4,z5,z6]),(0,[z2,z11,z3,z117,z5,z46,z6]),(0,[z2,z282,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z73])]],
   [[(0,[z283,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z284,z5,z6]),(0,[z285,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z286,z4,z5,z6]),(0,[z2,z11,z287,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z288,z5,z6])],[(0,[z32,z2,z38,z11,z4,z5,z6]),(0,[z2,z11,z3,z4,z289,z5,z6]),(0,[z2,z36,z241,z3,z4,z5,z6]),(0,[z2,z16,z100,z11,z3,z5,z6])],[(0,[z8,z1,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z290,z5,z6]),(0,[z2,z291,z11,z3,z4,z5,z6]),(0,[z63,z2,z74,z11,z4,z5,z6]),(0,[z2,z11,z292,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z293,z5,z6]),(1,[z2,z77,z3,z142,z5,z6]),(0,[z2,z11,z3,z294,z4,z5,z6])],[(0,[z107,z1,z2,z3,z4,z5,z6]),(0,[z1,z139,z2,z3,z4,z5,z6]),(0,[z2,z11,z3,z295,z4,z5,z6]),(0,[z296,z8,z2,z3,z4,z5,z6]),(0,[z2,z11,z297,z3,z4,z5,z6]),(1,[z48,z11,z3,z4,z5,z156]),(0,[z2,z37,z11,z21,z3,z4,z6]),(0,[z2,z11,z3,z4,z5,z298,z6]),(0,[z299,z2,z11,z3,z4,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z2,z228,z11,z3,z4,z5,z6]),(0,[z8,z2,z111,z3,z4,z5,z6]),(0,[z101,z2,z11,z111,z3,z5,z6]),(1,[z2,z236,z11,z3,z5,z6]),(0,[z2,z11,z21,z3,z4,z22,z6]),(0,[z2,z11,z55,z3,z145,z5,z6]),(0,[z2,z11,z3,z60,z5,z46,z6]),(0,[z2,z11,z3,z4,z5,z300,z6])],[(0,[z8,z2,z3,z4,z5,z301,z6]),(0,[z8,z2,z100,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z131,z5,z6]),(0,[z2,z11,z3,z4,z5,z302,z6]),(0,[z2,z11,z3,z303,z4,z5,z6]),(0,[z2,z29,z11,z3,z4,z5,z109]),(0,[z2,z304,z3,z4,z5,z155,z6])],[(0,[z8,z2,z103,z3,z4,z5,z6]),(0,[z305,z2,z11,z3,z4,z5,z6]),(0,[z2,z306,z11,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z109,z6,z17]),(0,[z2,z11,z307,z3,z5,z46,z6])],[(0,[z1,z2,z74,z3,z4,z5,z6]),(0,[z32,z2,z11,z103,z4,z5,z6]),(0,[z139,z2,z74,z11,z3,z4,z6]),(0,[z308,z2,z11,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z309,z5,z6]),(0,[z2,z11,z3,z310,z4,z5,z6]),(0,[z311,z2,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z4,z5,z17])],[(0,[z8,z2,z3,z117,z4,z5,z6]),(0,[z312,z2,z11,z3,z4,z5,z6]),(0,[z61,z2,z16,z11,z3,z4,z5]),(0,[z313,z2,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z42,z3,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z56,z6]),(1,[z2,z255,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z314,z5,z6]),(0,[z2,z11,z3,z4,z5,z315,z6]),(0,[z2,z72,z3,z150,z4,z5,z6]),(0,[z2,z36,z11,z3,z5,z46,z6]),(0,[z2,z316,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z317,z5,z6]),(0,[z2,z11,z3,z318,z4,z5,z6])],[(0,[z2,z210,z3,z4,z5,z65,z6]),(0,[z2,z319,z11,z3,z4,z5,z6])],[(0,[z2,z11,z320,z3,z4,z5,z6]),(0,[z2,z9,z3,z4,z142,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z321]),(1,[z2,z11,z3,z145,z5,z6])],[(0,[z2,z11,z3,z4,z5,z322,z6]),(0,[z2,z11,z3,z323,z4,z5,z6]),(0,[z101,z11,z3,z30,z4,z5,z6]),(0,[z2,z11,z130,z3,z4,z5,z6]),(0,[z2,z11,z324,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z156]),(0,[z2,z222,z11,z117,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z174,z6])],[(0,[z2,z11,z3,z4,z325,z5,z6]),(0,[z1,z2,z37,z3,z4,z5,z6]),(0,[z2,z11,z3,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z326,z6]),(0,[z2,z11,z327,z3,z4,z5,z6]),(0,[z2,z11,z3,z328,z4,z5,z6]),(0,[z2,z16,z11,z3,z142,z5,z6]),(0,[z2,z11,z3,z4,z5,z329,z6]),(0,[z2,z16,z11,z55,z3,z5,z6])],[(0,[z1,z2,z228,z3,z4,z5,z6]),(0,[z1,z11,z143,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z65,z6]),(0,[z2,z3,z4,z5,z52,z6,z156]),(0,[z2,z11,z3,z22,z5,z46,z6]),(0,[z2,z16,z11,z3,z60,z5,z6]),(0,[z330,z2,z11,z3,z4,z5,z6])]],
   [[(0,[z0,z8,z2,z3,z4,z5,z6]),(0,[z2,z331,z11,z3,z4,z5,z6]),(0,[z2,z11,z42,z3,z4,z31,z6]),(0,[z2,z11,z3,z5,z332,z46,z6])],[(0,[z1,z2,z241,z3,z4,z5,z6]),(0,[z2,z333,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z334]),(1,[z2,z11,z93,z3,z4,z5]),(0,[z2,z11,z3,z90,z4,z5,z6]),(0,[z2,z335,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z336,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z6,z6]),(0,[z2,z78,z11,z3,z5,z46,z6]),(0,[z2,z11,z3,z4,z5,z6,z337])],[(0,[z2,z338,z11,z3,z4,z5,z6]),(0,[z2,z11,z80,z4,z70,z5,z6]),(0,[z2,z11,z3,z4,z339,z5,z6]),(0,[z0,z2,z11,z3,z47,z4,z6]),(0,[z2,z11,z3,z4,z5,z220,z6])],[(0,[z2,z11,z55,z3,z4,z5,z6]),(0,[z2,z340,z11,z3,z4,z5,z6]),(0,[z2,z11,z341,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z158])],[(0,[z2,z342,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z50,z5,z6]),(0,[z2,z11,z3,z4,z5,z52,z6]),(0,[z2,z9,z119,z3,z4,z5,z6]),(0,[z2,z11,z3,z343,z4,z5,z6])],[(0,[z2,z280,z11,z3,z4,z5,z6]),(0,[z2,z74,z11,z4,z5,z155,z6]),(0,[z2,z11,z3,z4,z5,z6,z344]),(0,[z2,z11,z3,z345,z4,z5,z6])],[(0,[z2,z11,z259,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z346]),(0,[z2,z11,z3,z4,z5,z347,z6]),(0,[z2,z348,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z349,z4,z5,z6]),(0,[z350,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z351,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z109,z6]),(0,[z8,z2,z3,z4,z5,z6,z17]),(0,[z32,z2,z11,z3,z352,z5,z6]),(0,[z2,z37,z11,z3,z4,z5,z6]),(1,[z2,z16,z11,z3,z5,z17]),(0,[z2,z3,z4,z5,z353,z155,z6])]],
   [[(0,[z354,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z355,z6]),(1,[z2,z11,z3,z4,z356,z5]),(0,[z2,z77,z3,z4,z142,z5,z6]),(0,[z2,z11,z3,z4,z357,z5,z6]),(0,[z2,z358,z11,z3,z4,z5,z6]),(1,[z2,z11,z3,z185,z5,z6])],[(0,[z2,z11,z359,z3,z4,z5,z6]),(0,[z2,z108,z11,z3,z5,z46,z6])],[(0,[z1,z2,z11,z3,z5,z46,z6]),(0,[z8,z2,z16,z11,z3,z5,z6]),(0,[z2,z11,z3,z70,z83,z5,z6]),(0,[z2,z11,z3,z4,z360,z5,z6]),(0,[z2,z16,z11,z3,z5,z183,z6]),(0,[z2,z11,z3,z361,z4,z5,z6]),(0,[z311,z2,z16,z11,z3,z5,z6])],[(0,[z63,z2,z11,z3,z4,z5,z6]),(0,[z2,z362,z11,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z363,z6])],[(0,[z2,z364,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z365,z5,z6]),(0,[z8,z2,z3,z79,z4,z5,z6]),(1,[z2,z58,z11,z3,z4,z6]),(0,[z48,z11,z3,z4,z5,z6,z156]),(0,[z2,z273,z3,z4,z5,z6,z156]),(0,[z366,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z142,z5,z46,z6]),(0,[z2,z11,z3,z5,z6,z367,z17]),(0,[z2,z11,z3,z4,z5,z368,z6])],[(0,[z32,z2,z11,z3,z369,z5,z6]),(0,[z370,z2,z11,z3,z4,z5,z6]),(1,[z2,z3,z134,z4,z5,z6]),(0,[z2,z11,z42,z3,z69,z5,z6]),(0,[z2,z11,z3,z371,z5,z46,z6])],[(0,[z372,z8,z2,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z373]),(0,[z2,z11,z23,z3,z4,z5,z41])],[(0,[z1,z2,z3,z295,z4,z5,z6]),(0,[z2,z11,z374,z3,z79,z4,z6]),(0,[z101,z2,z100,z11,z3,z5,z6]),(1,[z2,z335,z11,z3,z5,z6]),(0,[z2,z11,z3,z4,z375,z5,z6]),(0,[z2,z376,z11,z3,z4,z5,z6])]],
   [[(0,[z2,z11,z3,z4,z5,z377,z6]),(0,[z2,z11,z3,z378,z4,z5,z6]),(0,[z2,z11,z3,z150,z4,z5,z6])],[(0,[z2,z11,z143,z3,z5,z46,z6]),(0,[z8,z61,z2,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z46,z169,z6]),(0,[z379,z2,z11,z3,z4,z5,z6])],[(0,[z2,z11,z93,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z46,z6,z156]),(0,[z2,z222,z3,z4,z131,z5,z6])],[(0,[z1,z2,z38,z3,z4,z5,z6]),(0,[z2,z11,z3,z380,z4,z5,z6]),(0,[z2,z381,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z382]),(0,[z2,z11,z3,z4,z5,z183,z6]),(0,[z2,z11,z3,z4,z383,z5,z6]),(0,[z2,z384,z11,z3,z4,z5,z6]),(1,[z2,z11,z3,z361,z5,z6]),(0,[z2,z11,z4,z5,z56,z6,z7]),(0,[z2,z11,z3,z66,z4,z5,z6]),(1,[z2,z11,z341,z3,z5,z6])],[],[(0,[z385,z2,z11,z3,z4,z5,z6])],[(1,[z8,z2,z16,z3,z5,z6]),(1,[z32,z11,z79,z4,z5,z6]),(1,[z2,z11,z374,z3,z4,z6]),(0,[z2,z11,z3,z4,z5,z6,z386]),(0,[z2,z11,z3,z4,z5,z387,z6]),(0,[z2,z388,z11,z3,z4,z5,z6]),(0,[z2,z74,z11,z3,z4,z155,z6]),(1,[z2,z38,z11,z4,z5,z7]),(0,[z2,z11,z3,z5,z46,z6,z337])],[(0,[z8,z2,z3,z128,z4,z5,z6]),(0,[z101,z2,z11,z42,z3,z5,z6]),(0,[z139,z2,z11,z3,z47,z4,z6]),(1,[z2,z38,z16,z11,z3,z5]),(0,[z389,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z390,z3,z4,z5,z6]),(1,[z2,z114,z3,z4,z5,z6])]],
   [[(0,[z2,z11,z3,z141,z4,z5,z6]),(0,[z2,z391,z11,z3,z4,z5,z6]),(0,[z392,z2,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z56,z6]),(0,[z2,z11,z23,z3,z351,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z156]),(0,[z2,z11,z3,z4,z393,z5,z6]),(0,[z2,z11,z394,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z325,z5,z6]),(0,[z2,z11,z3,z395,z4,z5,z6]),(0,[z8,z2,z3,z4,z142,z5,z6]),(1,[z2,z11,z3,z90,z4,z5]),(0,[z2,z11,z3,z4,z5,z396,z6]),(0,[z2,z119,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z117,z5,z6]),(0,[z397,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z398,z4,z5,z6]),(0,[z2,z358,z16,z11,z3,z5,z6])],[(0,[z1,z2,z36,z3,z4,z5,z6]),(0,[z8,z2,z143,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z60,z5,z6]),(0,[z8,z2,z3,z4,z5,z105,z6]),(0,[z2,z11,z3,z4,z399,z5,z6]),(0,[z2,z11,z3,z4,z356,z5,z6]),(0,[z2,z11,z3,z4,z400,z5,z6]),(0,[z2,z11,z401,z3,z4,z5,z6]),(0,[z2,z36,z9,z3,z4,z5,z6]),(0,[z2,z402,z11,z3,z4,z5,z6]),(0,[z2,z75,z11,z3,z4,z5,z6]),(0,[z2,z11,z23,z3,z4,z105,z6])],[(0,[z2,z11,z403,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z404,z5,z6]),(0,[z2,z405,z11,z3,z4,z5,z6]),(0,[z2,z11,z64,z3,z79,z5,z6]),(0,[z2,z11,z3,z406,z4,z5,z6]),(0,[z2,z11,z3,z4,z184,z83,z5])],[(0,[z63,z2,z16,z11,z3,z5,z6]),(0,[z2,z11,z3,z4,z407,z5,z6]),(0,[z2,z11,z3,z4,z83,z5,z6]),(0,[z2,z38,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z408,z6]),(0,[z2,z16,z11,z3,z66,z5,z6]),(0,[z2,z11,z3,z4,z409,z5,z6])],[(0,[z410,z1,z2,z3,z4,z5,z6]),(0,[z2,z411,z11,z3,z4,z5,z6]),(0,[z2,z16,z119,z11,z3,z5,z6]),(0,[z2,z36,z74,z11,z3,z4,z6]),(0,[z2,z11,z3,z412,z4,z5,z6]),(0,[z2,z11,z3,z4,z413,z5,z6])],[(0,[z1,z2,z55,z3,z4,z5,z6]),(0,[z2,z11,z3,z34,z117,z4,z6]),(0,[z2,z11,z21,z3,z4,z5,z6]),(0,[z2,z11,z3,z414,z4,z5,z6])]],
   [[(0,[z2,z11,z3,z4,z5,z415,z6]),(0,[z2,z11,z3,z4,z416,z5,z6]),(0,[z2,z16,z16,z11,z3,z5,z6]),(0,[z2,z11,z417,z3,z4,z5,z6])],[(0,[z1,z2,z72,z3,z4,z5,z6]),(0,[z2,z11,z418,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z419,z6]),(0,[z2,z11,z3,z4,z5,z420,z6]),(0,[z2,z11,z421,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z422,z6]),(0,[z61,z11,z3,z4,z5,z169,z6]),(0,[z2,z423,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z46,z6,z253])],[(0,[z296,z2,z11,z3,z4,z5,z6]),(0,[z8,z2,z119,z3,z4,z5,z6]),(0,[z61,z2,z38,z11,z3,z4,z5]),(0,[z2,z11,z3,z4,z5,z332,z6])],[(0,[z2,z9,z3,z4,z5,z109,z6]),(1,[z2,z11,z3,z351,z5,z6])],[(0,[z8,z2,z16,z3,z4,z5,z6]),(0,[z2,z3,z4,z131,z5,z6,z17]),(0,[z2,z74,z11,z3,z5,z46,z6]),(0,[z2,z11,z3,z4,z5,z424,z6])],[(0,[z2,z11,z425,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z426,z6]),(0,[z2,z11,z3,z427,z4,z5,z6]),(0,[z2,z381,z16,z11,z3,z5,z6]),(0,[z2,z428,z11,z3,z4,z5,z6])],[(0,[z2,z429,z11,z3,z4,z5,z6]),(0,[z2,z3,z117,z4,z5,z183,z6]),(0,[z2,z9,z11,z3,z5,z46,z6]),(0,[z2,z11,z430,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z431,z6])],[(0,[z63,z11,z103,z3,z4,z5,z6]),(0,[z2,z11,z432,z3,z4,z5,z6]),(1,[z2,z11,z111,z83,z5,z6]),(0,[z2,z11,z21,z3,z361,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z433])]],
   [[(1,[z1,z143,z3,z4,z5,z6]),(1,[z8,z2,z3,z5,z46,z6]),(0,[z0,z139,z11,z3,z4,z5,z6]),(0,[z11,z3,z4,z5,z169,z6,z156])],[(0,[z2,z11,z3,z4,z5,z6,z434]),(0,[z2,z119,z3,z4,z5,z6,z17])],[(0,[z2,z435,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z436,z5,z6]),(0,[z2,z335,z11,z3,z5,z6,z156]),(1,[z2,z3,z4,z5,z6,z437]),(0,[z2,z11,z3,z4,z438,z5,z6]),(1,[z2,z75,z3,z4,z5,z6]),(0,[z2,z439,z11,z3,z4,z5,z6])],[(0,[z2,z11,z3,z4,z5,z155,z6])],[(0,[z1,z2,z3,z150,z4,z5,z6]),(0,[z2,z11,z3,z369,z4,z5,z6]),(0,[z101,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z4,z33,z5,z65,z6]),(0,[z2,z11,z3,z4,z71,z6,z156]),(0,[z2,z440,z11,z3,z4,z5,z6]),(0,[z2,z11,z441,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z442,z5,z6]),(0,[z2,z11,z3,z4,z18,z5,z6])],[(0,[z8,z139,z2,z3,z4,z5,z6]),(0,[z2,z11,z3,z443,z4,z5,z6]),(0,[z2,z11,z3,z4,z444,z5,z6]),(0,[z48,z61,z11,z3,z4,z5,z6]),(0,[z2,z37,z11,z3,z4,z183,z6]),(0,[z2,z16,z74,z11,z3,z5,z6]),(0,[z2,z11,z445,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z446])],[(0,[z8,z1,z2,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z447,z5,z6]),(0,[z2,z16,z95,z11,z3,z5,z6])],[(0,[z1,z2,z3,z66,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z183,z6]),(0,[z2,z11,z448,z3,z4,z5,z6]),(0,[z2,z38,z16,z11,z3,z5,z6]),(0,[z2,z11,z3,z4,z371,z5,z6])]],
   [[(0,[z2,z11,z3,z4,z352,z5,z6]),(0,[z2,z449,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z450,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z451])],[(0,[z1,z2,z222,z3,z4,z5,z6]),(0,[z2,z452,z11,z3,z4,z5,z6]),(0,[z8,z2,z74,z3,z4,z5,z6]),(0,[z2,z11,z3,z453,z4,z5,z6]),(0,[z2,z11,z454,z3,z4,z5,z6])],[(0,[z121,z2,z11,z3,z4,z5,z6]),(0,[z32,z2,z11,z69,z4,z5,z6]),(0,[z2,z455,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z456,z4,z5,z6]),(1,[z2,z11,z3,z4,z5,z279]),(0,[z2,z457,z11,z3,z4,z5,z6])],[(0,[z458,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z459]),(0,[z2,z11,z3,z4,z460,z5,z6]),(0,[z2,z11,z3,z5,z109,z46,z6]),(0,[z2,z423,z16,z11,z3,z5,z6])],[(0,[z8,z2,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z56,z6]),(0,[z2,z11,z3,z4,z5,z461,z6]),(1,[z2,z11,z3,z4,z400,z6]),(0,[z2,z16,z37,z11,z3,z5,z6]),(0,[z2,z11,z3,z462,z4,z5,z6]),(0,[z2,z11,z3,z463,z4,z5,z6])],[(0,[z2,z11,z464,z3,z4,z5,z6]),(0,[z2,z16,z228,z11,z3,z5,z6]),(0,[z32,z2,z11,z4,z22,z5,z6]),(0,[z2,z465,z11,z4,z5,z65,z6]),(0,[z48,z2,z11,z3,z4,z5,z169]),(0,[z2,z11,z3,z5,z46,z46,z6])],[(0,[z1,z63,z2,z3,z4,z5,z6]),(0,[z2,z272,z11,z3,z4,z5,z6]),(0,[z466,z2,z11,z3,z4,z5,z6]),(0,[z467,z2,z11,z3,z4,z5,z6])],[(0,[z2,z217,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z115,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z6,z156]),(0,[z2,z9,z11,z3,z4,z5,z109]),(1,[z2,z11,z390,z3,z5,z6]),(0,[z2,z11,z3,z4,z5,z468,z6])]],
   [[(0,[z8,z2,z37,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z469,z6]),(0,[z2,z11,z3,z4,z5,z470,z6]),(0,[z2,z11,z3,z4,z5,z6,z471]),(0,[z2,z11,z3,z4,z5,z472,z6])],[(0,[z1,z2,z3,z4,z83,z5,z6]),(0,[z2,z72,z11,z3,z142,z5,z6]),(0,[z2,z11,z3,z4,z5,z473,z6]),(0,[z2,z11,z3,z474,z4,z5,z6])],[(0,[z2,z11,z3,z4,z5,z475,z6]),(0,[z32,z2,z11,z3,z5,z46,z6]),(0,[z2,z11,z3,z4,z5,z476,z6]),(0,[z2,z11,z3,z4,z477,z5,z6]),(0,[z2,z11,z3,z4,z5,z478,z6])],[(0,[z1,z2,z21,z3,z4,z5,z6]),(0,[z2,z479,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z241,z3,z5,z6]),(0,[z2,z74,z11,z21,z4,z5,z6]),(0,[z2,z480,z11,z3,z4,z5,z6])],[(0,[z2,z11,z3,z4,z5,z6,z481]),(0,[z2,z11,z3,z4,z5,z482,z6]),(0,[z2,z11,z483,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z484,z6]),(0,[z2,z11,z3,z4,z5,z485,z6]),(0,[z2,z11,z3,z4,z5,z486,z6]),(0,[z2,z16,z11,z55,z3,z4,z5]),(0,[z2,z11,z487,z3,z4,z5,z6])],[(0,[z2,z488,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z489,z6])],[(0,[z101,z2,z16,z11,z3,z5,z6]),(0,[z2,z11,z490,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z424,z46,z6])],[(0,[z2,z11,z254,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z169,z6]),(0,[z2,z29,z11,z3,z4,z5,z17]),(0,[z2,z11,z3,z4,z5,z491,z6])]],
   [[(0,[z492,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z493,z5,z6]),(0,[z2,z228,z11,z3,z5,z46,z6]),(0,[z2,z11,z3,z4,z5,z6,z494]),(0,[z2,z11,z3,z495,z4,z5,z6]),(0,[z2,z496,z11,z3,z4,z5,z6]),(0,[z2,z11,z497,z3,z4,z5,z6]),(0,[z2,z11,z23,z3,z185,z5,z6])],[(0,[z8,z2,z3,z4,z5,z109,z6]),(0,[z2,z11,z498,z3,z4,z5,z6])],[(0,[z2,z16,z11,z143,z3,z5,z6]),(0,[z2,z11,z3,z499,z4,z5,z6]),(0,[z2,z11,z3,z5,z183,z46,z6]),(0,[z2,z11,z3,z5,z326,z46,z6])],[(0,[z2,z11,z3,z4,z500,z5,z6]),(0,[z2,z11,z501,z3,z4,z5,z6]),(1,[z2,z11,z21,z4,z22,z6]),(0,[z2,z11,z23,z3,z4,z5,z6])],[(0,[z139,z2,z11,z3,z4,z5,z6]),(0,[z121,z2,z16,z11,z3,z5,z6])],[(0,[z2,z11,z3,z79,z5,z46,z6]),(0,[z2,z72,z11,z3,z150,z5,z6]),(0,[z2,z100,z11,z3,z4,z5,z6]),(0,[z2,z11,z502,z3,z4,z5,z6]),(0,[z2,z503,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z504,z4,z5,z6]),(1,[z2,z95,z3,z4,z5,z6])],[(0,[z8,z101,z2,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z70,z5,z6]),(0,[z2,z11,z505,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z506]),(1,[z2,z11,z3,z5,z6,z167]),(0,[z2,z11,z3,z507,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z6,z253])],[(0,[z1,z2,z3,z4,z5,z155,z6]),(0,[z2,z508,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z509,z5,z6]),(0,[z2,z510,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z367])]],
   [[(0,[z1,z2,z3,z4,z18,z5,z6]),(0,[z511,z2,z11,z3,z4,z5,z6]),(0,[z2,z190,z11,z3,z4,z5,z6]),(0,[z2,z29,z9,z3,z4,z5,z6]),(0,[z2,z16,z95,z3,z4,z5,z6])],[(0,[z2,z11,z3,z4,z5,z6,z512]),(0,[z2,z236,z11,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z447,z5,z6]),(0,[z0,z2,z11,z3,z4,z105,z6]),(0,[z513,z2,z11,z3,z4,z5,z6])],[(0,[z514,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z515,z3,z4,z5,z6]),(0,[z61,z2,z11,z3,z4,z5,z169]),(0,[z2,z100,z11,z3,z83,z5,z6]),(0,[z2,z11,z3,z4,z516,z5,z6]),(0,[z2,z11,z55,z3,z427,z5,z6]),(0,[z2,z11,z3,z4,z5,z517,z6])],[(0,[z85,z11,z3,z4,z70,z5,z6]),(0,[z2,z11,z3,z518,z4,z5,z6]),(0,[z2,z11,z3,z4,z519,z5,z6]),(0,[z2,z16,z11,z3,z5,z31,z6])],[(0,[z520,z2,z11,z3,z4,z5,z6]),(0,[z2,z521,z11,z3,z4,z5,z6]),(0,[z522,z2,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z47,z5,z6]),(0,[z2,z11,z3,z4,z60,z5,z105]),(0,[z2,z3,z4,z5,z105,z363,z6])],[(1,[z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z461,z6,z156]),(0,[z2,z16,z11,z3,z523,z5,z6]),(0,[z2,z11,z3,z4,z524,z5,z6])],[(0,[z2,z16,z11,z103,z3,z5,z6]),(0,[z48,z2,z38,z11,z3,z4,z5]),(0,[z2,z62,z3,z4,z5,z169,z6]),(0,[z2,z74,z37,z11,z3,z4,z6]),(0,[z2,z11,z3,z525,z4,z5,z6]),(1,[z2,z3,z4,z5,z353,z6]),(1,[z2,z16,z11,z55,z3,z5]),(0,[z2,z11,z55,z3,z5,z46,z6]),(0,[z2,z11,z3,z4,z5,z6,z253])]],
   [[(0,[z526,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z70,z5,z46,z6]),(0,[z2,z11,z205,z3,z4,z5,z6]),(0,[z48,z2,z11,z3,z4,z5,z6]),(0,[z2,z74,z149,z3,z4,z5,z6])],[(0,[z63,z2,z38,z11,z4,z5,z6]),(1,[z2,z11,z3,z115,z4,z6]),(0,[z2,z11,z527,z3,z4,z5,z6]),(0,[z2,z528,z11,z3,z4,z5,z6]),(0,[z2,z9,z11,z3,z88,z5,z6]),(0,[z2,z16,z11,z114,z3,z5,z6])],[(0,[z2,z11,z3,z529,z4,z5,z6]),(0,[z2,z530,z11,z3,z4,z5,z6]),(0,[z85,z2,z11,z111,z3,z5,z6]),(0,[z2,z119,z11,z241,z4,z5,z6]),(0,[z2,z9,z11,z3,z147,z5,z6])],[(0,[z2,z11,z3,z4,z531,z5,z6]),(0,[z2,z11,z532,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z71,z6]),(0,[z2,z11,z3,z4,z533,z5,z6]),(0,[z2,z11,z3,z4,z5,z534,z6]),(0,[z2,z37,z11,z3,z5,z46,z6]),(0,[z2,z11,z21,z3,z516,z5,z6]),(1,[z2,z11,z3,z427,z5,z6]),(0,[z2,z11,z3,z4,z18,z5,z279]),(0,[z2,z11,z3,z535,z4,z5,z6])],[(0,[z536,z2,z11,z3,z4,z5,z6]),(0,[z537,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z538,z6])],[(0,[z228,z11,z143,z3,z4,z5,z6]),(0,[z8,z2,z36,z3,z4,z5,z6]),(0,[z2,z11,z374,z3,z4,z5,z6]),(0,[z2,z11,z3,z30,z4,z5,z6]),(0,[z2,z16,z11,z3,z30,z5,z6]),(0,[z2,z11,z3,z539,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z540,z6]),(0,[z2,z11,z3,z541,z4,z5,z6]),(0,[z2,z11,z3,z4,z542,z5,z6]),(0,[z2,z11,z3,z4,z5,z31,z6])],[(0,[z1,z2,z3,z4,z5,z475,z6]),(0,[z237,z2,z11,z3,z4,z5,z6]),(0,[z2,z12,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z543,z5,z6]),(0,[z139,z2,z16,z11,z3,z5,z6]),(0,[z2,z11,z3,z4,z5,z544,z6])],[(0,[z63,z2,z11,z103,z4,z5,z6]),(0,[z63,z2,z11,z3,z5,z46,z6]),(0,[z2,z545,z11,z3,z4,z5,z6]),(0,[z2,z16,z72,z11,z3,z5,z6]),(0,[z2,z16,z11,z3,z83,z5,z6]),(0,[z2,z11,z3,z546,z4,z5,z6]),(0,[z2,z11,z3,z4,z523,z5,z6]),(0,[z2,z235,z11,z3,z4,z5,z6])]],
   [[(0,[z244,z2,z11,z3,z4,z5,z6]),(0,[z2,z222,z11,z3,z4,z5,z6]),(0,[z2,z72,z3,z4,z5,z6,z17]),(0,[z2,z11,z3,z4,z547,z5,z6])],[(0,[z8,z2,z55,z3,z4,z5,z6]),(0,[z548,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z549,z4,z5,z6]),(0,[z2,z222,z3,z117,z4,z5,z6]),(0,[z2,z11,z3,z83,z18,z5,z6]),(1,[z2,z11,z3,z4,z60,z41])],[(0,[z2,z550,z11,z3,z4,z5,z6]),(1,[z2,z268,z11,z3,z4,z6]),(0,[z2,z119,z37,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z551,z5,z6]),(0,[z2,z11,z3,z4,z552,z5,z6]),(0,[z2,z16,z11,z3,z5,z46,z6])],[(0,[z1,z2,z3,z4,z5,z169,z6]),(0,[z2,z11,z3,z4,z33,z5,z6]),(0,[z2,z11,z3,z5,z65,z46,z6]),(0,[z2,z11,z3,z4,z553,z5,z6]),(1,[z2,z9,z3,z4,z5,z109]),(0,[z2,z11,z3,z4,z5,z6,z554]),(0,[z2,z11,z111,z3,z4,z5,z6])],[(0,[z2,z11,z3,z4,z5,z301,z6]),(0,[z2,z555,z11,z3,z4,z5,z6]),(0,[z2,z556,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z150,z5,z46,z6]),(0,[z2,z11,z3,z4,z131,z5,z6]),(0,[z2,z11,z557,z3,z4,z5,z6]),(0,[z2,z558,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z559]),(0,[z513,z2,z16,z11,z3,z5,z6])],[(1,[z2,z204,z11,z3,z5,z6]),(0,[z2,z119,z241,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z560,z6]),(0,[z2,z11,z149,z3,z4,z5,z6]),(1,[z2,z304,z3,z4,z5,z6])],[(0,[z1,z2,z3,z69,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z65,z6]),(0,[z0,z2,z11,z21,z3,z4,z6]),(0,[z2,z11,z4,z5,z422,z6,z156]),(0,[z561,z2,z11,z3,z4,z5,z6]),(0,[z2,z562,z11,z3,z4,z5,z6]),(0,[z2,z38,z430,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z46,z6,z7])],[(0,[z1,z2,z23,z3,z4,z5,z6]),(1,[z2,z11,z205,z3,z4,z6]),(0,[z2,z11,z3,z4,z5,z6,z563]),(0,[z139,z2,z11,z3,z4,z65,z6]),(0,[z139,z2,z11,z3,z4,z105,z6]),(0,[z2,z11,z3,z4,z5,z564,z6]),(0,[z2,z11,z3,z66,z5,z46,z6]),(0,[z2,z11,z3,z4,z5,z363,z6])]],
   [[(0,[z565,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z566,z4,z5,z6]),(0,[z2,z11,z3,z4,z567,z5,z6]),(0,[z2,z11,z568,z3,z4,z5,z6]),(1,[z2,z16,z11,z3,z5,z6])],[(0,[z2,z11,z3,z4,z5,z569,z6]),(0,[z2,z11,z3,z134,z4,z5,z6]),(0,[z2,z11,z3,z201,z5,z65,z6]),(1,[z2,z250,z11,z4,z5,z6])],[(0,[z1,z2,z3,z4,z70,z5,z6]),(0,[z2,z11,z3,z4,z5,z570,z6]),(0,[z571,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z572,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z573,z6]),(0,[z2,z11,z3,z47,z4,z5,z6])],[(1,[z2,z3,z4,z314,z5,z6]),(1,[z139,z11,z3,z4,z102,z6]),(0,[z2,z11,z574,z3,z4,z5,z6]),(0,[z2,z575,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z252,z3,z5,z6]),(0,[z2,z11,z3,z4,z5,z46,z6])],[(1,[z101,z11,z3,z30,z5,z6]),(0,[z2,z29,z3,z4,z5,z6,z17]),(0,[z2,z11,z3,z576,z4,z5,z6]),(0,[z2,z16,z11,z3,z414,z5,z6]),(0,[z2,z11,z3,z5,z46,z6,z41])],[(0,[z2,z16,z11,z3,z5,z155,z6]),(0,[z2,z11,z394,z3,z5,z46,z6])],[(0,[z2,z11,z3,z577,z4,z5,z6]),(0,[z8,z2,z3,z150,z4,z5,z6]),(0,[z101,z85,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z80,z4,z5,z6]),(0,[z61,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z578,z4,z5,z6]),(1,[z2,z222,z117,z4,z5,z6]),(0,[z2,z119,z11,z3,z5,z46,z6]),(0,[z2,z11,z3,z4,z5,z579,z6]),(0,[z2,z16,z11,z3,z18,z5,z6]),(0,[z2,z16,z11,z3,z4,z5,z46]),(0,[z580,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z581,z4,z5,z6])],[(1,[z2,z11,z3,z352,z5,z6]),(0,[z2,z16,z222,z11,z3,z5,z6]),(0,[z2,z11,z3,z4,z5,z582,z6]),(0,[z2,z11,z583,z3,z4,z5,z6]),(0,[z2,z584,z11,z3,z4,z5,z6]),(0,[z2,z11,z307,z3,z4,z5,z6])]],
   [[(0,[z121,z1,z2,z3,z4,z5,z6]),(0,[z8,z228,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z585,z6])],[(0,[z458,z1,z2,z3,z4,z5,z6]),(0,[z2,z11,z586,z3,z4,z5,z6]),(0,[z8,z2,z3,z66,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z183,z6]),(0,[z587,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z588,z6]),(0,[z589,z2,z11,z3,z4,z5,z6]),(0,[z2,z38,z11,z3,z5,z46,z6]),(0,[z2,z11,z590,z3,z4,z5,z6])],[(0,[z2,z12,z3,z79,z4,z5,z6]),(0,[z2,z190,z3,z4,z102,z5,z6]),(1,[z2,z72,z3,z150,z5,z6]),(0,[z2,z11,z3,z4,z5,z591,z6]),(0,[z2,z11,z69,z4,z83,z5,z6]),(0,[z2,z74,z11,z3,z4,z22,z6]),(0,[z2,z38,z11,z3,z66,z4,z5]),(0,[z2,z11,z3,z4,z5,z592,z6]),(0,[z2,z11,z3,z4,z60,z6,z41])],[(0,[z1,z2,z3,z4,z5,z6,z253]),(0,[z8,z2,z222,z3,z4,z5,z6]),(0,[z2,z11,z3,z593,z4,z5,z6]),(0,[z2,z11,z594,z3,z4,z5,z6]),(0,[z2,z11,z3,z595,z4,z5,z6]),(0,[z2,z58,z11,z3,z79,z4,z6]),(1,[z2,z11,z3,z5,z461,z6]),(0,[z2,z36,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z4,z5,z109]),(0,[z2,z11,z3,z4,z5,z6,z596]),(0,[z2,z11,z114,z3,z4,z5,z6]),(0,[z2,z11,z3,z66,z4,z5,z46])],[(0,[z2,z597,z11,z3,z4,z5,z6]),(0,[z598,z2,z11,z3,z4,z5,z6]),(0,[z2,z599,z11,z3,z4,z5,z6]),(0,[z2,z304,z11,z3,z4,z5,z6])],[(1,[z2,z11,z3,z369,z5,z6]),(0,[z85,z2,z100,z11,z3,z5,z6]),(0,[z2,z11,z324,z3,z4,z5,z65]),(0,[z2,z11,z600,z3,z4,z5,z6]),(1,[z2,z119,z241,z4,z5,z6]),(0,[z2,z11,z601,z3,z4,z5,z6]),(0,[z2,z38,z16,z11,z3,z4,z5]),(0,[z2,z11,z3,z4,z5,z6,z602])],[(0,[z1,z2,z3,z529,z4,z5,z6]),(0,[z1,z2,z9,z3,z4,z5,z6]),(0,[z8,z85,z2,z3,z4,z5,z6]),(0,[z2,z204,z11,z3,z4,z5,z6]),(0,[z2,z3,z30,z4,z50,z5,z6]),(0,[z2,z465,z11,z3,z4,z5,z6]),(0,[z2,z273,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z400,z6,z156]),(0,[z2,z11,z3,z4,z5,z6,z17]),(0,[z2,z82,z11,z3,z4,z5,z6]),(1,[z2,z100,z11,z69,z5,z6]),(0,[z603,z2,z11,z3,z4,z5,z6])],[(1,[z2,z37,z3,z4,z131,z6]),(0,[z2,z11,z3,z4,z5,z6,z604]),(0,[z2,z605,z11,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z395,z4,z5,z6]),(0,[z2,z11,z3,z606,z4,z5,z6]),(0,[z2,z11,z3,z66,z4,z5,z109]),(0,[z2,z11,z607,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z608])],[(0,[z1,z2,z3,z30,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z31,z6]),(1,[z2,z11,z4,z5,z422,z6])],[(0,[z8,z2,z3,z4,z404,z5,z6]),(0,[z0,z2,z11,z3,z4,z5,z6]),(0,[z2,z609,z11,z3,z4,z5,z6]),(1,[z2,z11,z3,z66,z5,z46])],[(0,[z8,z2,z3,z4,z83,z5,z6]),(0,[z101,z2,z11,z3,z30,z5,z6]),(0,[z139,z2,z11,z21,z3,z4,z6]),(1,[z2,z74,z11,z4,z155,z6]),(0,[z2,z11,z4,z22,z5,z155,z6])],[(0,[z2,z11,z241,z3,z5,z46,z6]),(0,[z2,z610,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z611,z6]),(0,[z2,z11,z3,z47,z4,z18,z6])],[(0,[z8,z2,z21,z3,z4,z5,z6]),(0,[z85,z2,z11,z42,z3,z5,z6]),(0,[z2,z77,z11,z3,z5,z46,z6]),(0,[z2,z11,z3,z4,z612,z5,z6])],[(0,[z492,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z102,z5,z396,z6]),(0,[z2,z11,z3,z4,z5,z613,z6]),(1,[z2,z11,z3,z4,z5,z73]),(0,[z614,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z615])],[(0,[z1,z2,z111,z3,z4,z5,z6]),(0,[z2,z616,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z79,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z617]),(0,[z2,z11,z3,z618,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z619]),(0,[z2,z11,z3,z5,z31,z46,z6]),(0,[z2,z11,z3,z47,z18,z5,z6]),(0,[z2,z620,z11,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z131,z5,z6]),(0,[z2,z11,z3,z4,z5,z171,z6]),(1,[z2,z217,z3,z4,z5,z6]),(0,[z2,z11,z621,z3,z4,z5,z6]),(0,[z2,z622,z11,z3,z4,z5,z6]),(0,[z61,z2,z16,z11,z3,z5,z6]),(0,[z2,z623,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z624,z5,z6])],[(0,[z2,z16,z11,z3,z5,z169,z6])],[(0,[z2,z11,z625,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z626,z6]),(0,[z2,z36,z3,z4,z5,z6,z17]),(0,[z2,z11,z627,z3,z4,z5,z6]),(0,[z2,z11,z628,z3,z4,z5,z6]),(0,[z2,z11,z3,z629,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z630]),(0,[z2,z235,z3,z4,z5,z105,z6])],[(0,[z2,z11,z3,z4,z5,z6,z631]),(0,[z25,z8,z2,z3,z4,z5,z6]),(0,[z2,z11,z3,z632,z4,z5,z6])],[(0,[z32,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z228,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z633,z5,z6]),(0,[z2,z209,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z634,z6]),(0,[z2,z449,z11,z3,z5,z46,z6])],[(0,[z2,z11,z3,z4,z5,z6,z635]),(1,[z2,z11,z3,z5,z6,z158])],[(0,[z1,z2,z3,z47,z4,z5,z6]),(0,[z8,z2,z241,z3,z4,z5,z6]),(0,[z32,z2,z11,z111,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z437]),(1,[z2,z11,z3,z5,z6,z367]),(0,[z598,z2,z16,z11,z3,z5,z6]),(0,[z121,z2,z11,z3,z5,z46,z6]),(0,[z2,z11,z341,z3,z5,z6,z41])],[(0,[z1,z2,z3,z4,z5,z46,z6]),(1,[z2,z280,z11,z3,z4,z5]),(0,[z2,z11,z3,z34,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z636,z6]),(0,[z2,z637,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z638,z6]),(0,[z2,z11,z3,z4,z5,z639,z6])]],
   [[(0,[z2,z11,z3,z4,z5,z640,z6]),(0,[z372,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z641,z5,z6]),(0,[z2,z16,z11,z3,z70,z5,z6]),(0,[z642,z2,z11,z3,z4,z5,z6]),(0,[z11,z3,z4,z102,z5,z65,z6]),(0,[z2,z9,z72,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z643])],[(0,[z514,z1,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z155,z6]),(0,[z2,z11,z3,z4,z102,z5,z6]),(0,[z2,z11,z3,z644,z4,z5,z6]),(0,[z2,z11,z645,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z18,z5,z6]),(0,[z61,z2,z11,z23,z3,z4,z5]),(0,[z2,z222,z119,z3,z4,z5,z6]),(1,[z2,z11,z3,z88,z5,z6]),(1,[z2,z11,z3,z516,z5,z6])],[(0,[z2,z11,z3,z4,z5,z646,z6]),(1,[z2,z465,z11,z4,z5,z6]),(1,[z2,z3,z4,z5,z396,z6]),(0,[z2,z11,z3,z647,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z648]),(0,[z649,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z46,z6,z17]),(0,[z2,z11,z3,z4,z5,z650,z6]),(1,[z2,z82,z11,z3,z4,z5]),(0,[z2,z16,z11,z3,z69,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z651]),(0,[z2,z16,z11,z3,z5,z6,z7]),(0,[z2,z11,z23,z3,z4,z60,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z2,z2,z11,z3,z4,z5,z6]),(0,[z101,z2,z11,z3,z18,z5,z6]),(0,[z0,z2,z16,z11,z3,z5,z6]),(0,[z139,z11,z3,z4,z102,z5,z6]),(0,[z2,z652,z11,z3,z4,z5,z6])],[(0,[z1,z2,z586,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z653,z6]),(1,[z2,z62,z3,z4,z5,z6]),(0,[z2,z11,z3,z654,z4,z5,z6]),(0,[z2,z11,z3,z69,z4,z5,z6]),(0,[z2,z655,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z517,z6])],[(0,[z2,z11,z3,z4,z5,z656,z6]),(0,[z2,z11,z3,z4,z5,z53,z6]),(0,[z2,z3,z4,z131,z5,z183,z6]),(0,[z2,z11,z657,z3,z4,z5,z6])],[(0,[z8,z2,z11,z3,z5,z46,z6]),(0,[z2,z11,z658,z3,z4,z5,z6])]],
   [[(0,[z2,z11,z3,z4,z5,z6,z659]),(0,[z2,z11,z3,z4,z5,z6,z660]),(1,[z2,z11,z3,z14,z5,z6]),(0,[z2,z11,z3,z4,z22,z5,z6]),(0,[z2,z11,z3,z4,z5,z19,z6])],[(0,[z2,z661,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z69,z30,z5,z6]),(0,[z2,z100,z11,z69,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z6,z41])],[(0,[z536,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z17]),(0,[z85,z2,z11,z3,z4,z5,z6]),(1,[z2,z11,z3,z533,z5,z6]),(0,[z2,z11,z662,z3,z4,z5,z6])],[(0,[z8,z2,z464,z3,z4,z5,z6]),(1,[z2,z272,z11,z3,z4,z5]),(0,[z2,z11,z3,z4,z356,z5,z65]),(0,[z2,z119,z3,z4,z5,z183,z6])],[(0,[z2,z3,z4,z314,z5,z65,z6]),(0,[z2,z268,z11,z3,z117,z4,z6]),(0,[z2,z77,z72,z3,z4,z5,z6]),(0,[z2,z72,z11,z3,z4,z5,z6]),(0,[z2,z3,z4,z142,z5,z6,z17]),(0,[z2,z11,z3,z4,z5,z6,z7]),(0,[z2,z11,z390,z3,z5,z6,z7]),(0,[z2,z11,z3,z4,z5,z663,z6])],[(0,[z0,z2,z11,z3,z4,z65,z6]),(0,[z2,z11,z3,z102,z5,z46,z6]),(0,[z2,z3,z4,z5,z169,z6,z437]),(0,[z2,z11,z3,z4,z5,z664,z6])],[(0,[z85,z2,z11,z3,z30,z5,z6]),(0,[z0,z2,z11,z3,z4,z102,z6]),(0,[z2,z665,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z666]),(0,[z2,z667,z11,z3,z4,z5,z6])],[(0,[z2,z11,z3,z4,z668,z5,z6]),(0,[z2,z36,z11,z3,z4,z131,z6]),(0,[z2,z11,z3,z4,z147,z5,z6]),(1,[z2,z430,z3,z4,z5,z6]),(0,[z2,z11,z669,z3,z4,z5,z6]),(0,[z2,z11,z23,z3,z5,z46,z6])]],
   [[(0,[z8,z2,z38,z3,z4,z5,z6]),(0,[z2,z222,z11,z241,z4,z5,z6]),(0,[z2,z11,z3,z83,z5,z46,z6]),(0,[z2,z11,z3,z4,z60,z5,z41])],[(0,[z2,z11,z259,z4,z70,z5,z6]),(0,[z2,z11,z3,z4,z5,z670,z6]),(0,[z2,z11,z3,z4,z5,z6,z671]),(0,[z2,z672,z11,z3,z4,z5,z6]),(0,[z2,z100,z11,z3,z5,z46,z6])],[(0,[z63,z2,z11,z69,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z41])],[(1,[z63,z11,z103,z4,z5,z6]),(0,[z61,z2,z11,z3,z4,z60,z5]),(0,[z2,z11,z55,z3,z66,z4,z5])],[(0,[z2,z673,z11,z3,z4,z5,z6]),(0,[z61,z2,z11,z55,z3,z4,z5]),(0,[z674,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z6,z167,z7])],[(0,[z8,z2,z3,z4,z5,z169,z6]),(0,[z63,z2,z11,z4,z22,z5,z6]),(0,[z2,z675,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z676,z6])],[(0,[z354,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z493,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z156]),(0,[z2,z677,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z131,z5,z6]),(0,[z2,z678,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z18,z5,z31,z6]),(0,[z2,z16,z11,z3,z4,z5,z253]),(0,[z2,z16,z11,z3,z4,z5,z105])],[(0,[z1,z2,z3,z4,z5,z6,z631]),(0,[z2,z11,z3,z679,z4,z5,z6]),(0,[z2,z11,z3,z4,z680,z5,z6])]],
   [[(0,[z2,z29,z11,z3,z4,z5,z6]),(0,[z2,z11,z42,z3,z4,z5,z6])],[(0,[z8,z2,z23,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z46,z6,z6])],[(0,[z2,z11,z3,z4,z681,z5,z6]),(0,[z2,z682,z11,z3,z4,z5,z6]),(0,[z2,z36,z11,z21,z3,z4,z6]),(0,[z2,z11,z3,z69,z18,z5,z6]),(1,[z2,z11,z3,z5,z46,z6])],[(0,[z63,z2,z11,z111,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z683]),(0,[z2,z11,z684,z3,z4,z5,z6]),(0,[z2,z11,z3,z66,z4,z5,z253]),(0,[z2,z11,z3,z66,z4,z5,z105])],[(0,[z61,z1,z2,z3,z4,z5,z6]),(0,[z186,z2,z11,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z70,z5,z6]),(0,[z85,z2,z16,z11,z3,z5,z6]),(0,[z2,z255,z3,z30,z4,z5,z6]),(0,[z61,z2,z11,z3,z4,z5,z156]),(0,[z2,z3,z150,z4,z142,z5,z6]),(0,[z2,z11,z3,z4,z5,z6,z685]),(0,[z2,z11,z3,z4,z5,z686,z6])],[(0,[z1,z2,z3,z4,z102,z5,z6]),(0,[z2,z241,z3,z4,z131,z5,z6]),(0,[z2,z11,z3,z687,z4,z5,z6])],[(0,[z2,z11,z3,z4,z5,z688,z6]),(0,[z8,z2,z72,z3,z4,z5,z6]),(0,[z689,z2,z11,z3,z4,z5,z6]),(0,[z101,z2,z11,z3,z70,z5,z6]),(0,[z2,z11,z3,z30,z83,z5,z6]),(0,[z2,z11,z42,z3,z83,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z512]),(0,[z690,z2,z11,z3,z4,z5,z6]),(0,[z85,z2,z11,z3,z18,z5,z6]),(1,[z2,z210,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z201,z5,z6]),(0,[z2,z77,z11,z3,z150,z5,z6]),(0,[z2,z691,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z692,z6]),(0,[z2,z11,z3,z4,z5,z6,z693]),(0,[z2,z11,z3,z4,z694,z5,z6]),(0,[z2,z38,z11,z3,z4,z5,z7]),(0,[z2,z11,z3,z4,z5,z695,z6])]],
   [[(0,[z2,z11,z103,z3,z4,z5,z6]),(1,[z2,z11,z324,z3,z4,z5]),(0,[z2,z11,z21,z3,z4,z155,z6]),(0,[z270,z2,z11,z3,z4,z5,z6])],[(0,[z2,z11,z3,z30,z5,z46,z6]),(0,[z2,z241,z3,z117,z4,z5,z6]),(0,[z2,z11,z3,z4,z696,z5,z6]),(0,[z697,z2,z11,z3,z4,z5,z6]),(0,[z2,z698,z11,z3,z4,z5,z6]),(1,[z2,z11,z42,z3,z31,z6])],[(0,[z2,z11,z11,z3,z4,z5,z6]),(0,[z61,z2,z11,z3,z533,z5,z6])],[(0,[z385,z8,z2,z3,z4,z5,z6]),(0,[z139,z2,z11,z3,z4,z102,z6]),(0,[z2,z11,z3,z117,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z353,z6]),(0,[z2,z699,z11,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z22,z5,z6]),(0,[z2,z700,z11,z3,z4,z5,z6]),(0,[z2,z222,z11,z3,z5,z46,z6]),(0,[z2,z11,z701,z3,z4,z5,z6]),(0,[z2,z11,z3,z131,z5,z46,z6]),(0,[z2,z16,z9,z11,z3,z5,z6]),(0,[z2,z11,z111,z3,z83,z5,z6]),(0,[z2,z702,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z18,z5,z46,z6])],[(0,[z101,z1,z2,z3,z4,z5,z6]),(0,[z410,z2,z11,z3,z4,z5,z6]),(0,[z193,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z253]),(0,[z2,z11,z3,z4,z5,z703,z6]),(0,[z48,z2,z16,z11,z3,z5,z6]),(0,[z704,z2,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z705,z6]),(0,[z548,z2,z11,z3,z5,z46,z6])],[(0,[z32,z2,z11,z79,z4,z5,z6]),(0,[z2,z250,z11,z3,z4,z5,z6]),(0,[z2,z38,z209,z3,z4,z5,z6])],[(0,[z2,z706,z11,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z492,z2,z3,z4,z5,z24]),(0,[z2,z3,z141,z4,z5,z6]),(0,[z2,z11,z3,z5,z6,z707])],[(0,[z11,z3,z4,z102,z708,z6])],[(0,[z2,z11,z3,z4,z5,z709]),(0,[z2,z11,z3,z147,z5,z6]),(0,[z2,z82,z11,z3,z4,z5]),(0,[z2,z16,z11,z3,z5,z446])],[(0,[z1,z2,z58,z3,z4,z6]),(0,[z2,z11,z205,z3,z46,z6]),(0,[z2,z11,z4,z5,z710,z6]),(0,[z2,z11,z3,z711,z5,z6]),(0,[z2,z11,z3,z4,z5,z712]),(0,[z2,z16,z11,z3,z5,z564])],[(0,[z713,z2,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z708,z6]),(0,[z2,z11,z3,z714,z5,z6])],[(0,[z2,z715,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z716,z6]),(0,[z2,z717,z11,z3,z5,z6]),(0,[z2,z718,z3,z4,z5,z6]),(0,[z2,z80,z134,z4,z5,z6]),(0,[z2,z11,z3,z71,z46,z6]),(0,[z2,z3,z719,z4,z5,z6]),(0,[z720,z2,z16,z3,z5,z6])],[(0,[z2,z16,z11,z3,z5,z653]),(0,[z2,z11,z3,z4,z5,z19])],[(0,[z2,z11,z3,z14,z5,z6]),(0,[z2,z16,z11,z3,z5,z73]),(0,[z2,z95,z114,z3,z5,z6])],[(0,[z11,z3,z721,z4,z5,z6]),(0,[z2,z722,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z663])],[(0,[z2,z9,z3,z4,z5,z613])],[(0,[z237,z2,z3,z395,z5,z6]),(0,[z148,z11,z3,z30,z5,z6]),(0,[z0,z16,z11,z3,z65,z6])],[(0,[z2,z11,z3,z4,z723,z5]),(0,[z2,z11,z3,z5,z6,z724]),(0,[z2,z3,z4,z725,z5,z6]),(0,[z2,z38,z16,z430,z3,z5])],[(0,[z2,z11,z3,z4,z523,z105])],[(0,[z2,z726,z3,z4,z5,z6]),(0,[z63,z11,z721,z4,z5,z6]),(0,[z2,z11,z3,z5,z727,z253])],[(0,[z350,z1,z3,z4,z5,z6]),(0,[z8,z2,z93,z3,z4,z5]),(0,[z2,z11,z3,z4,z728,z6]),(0,[z2,z3,z729,z4,z5,z6]),(0,[z2,z430,z3,z4,z5,z6]),(0,[z2,z38,z16,z11,z252,z5])],[(0,[z2,z9,z3,z147,z5,z109]),(0,[z2,z11,z55,z3,z730,z5])]],
   [[(0,[z2,z731,z3,z4,z5,z6])],[(0,[z2,z16,z11,z3,z5,z481])],[(0,[z1,z2,z3,z732,z5,z6]),(0,[z32,z8,z79,z4,z5,z6]),(0,[z2,z3,z4,z131,z171,z6]),(0,[z63,z11,z103,z4,z5,z6]),(0,[z101,z11,z3,z733,z5,z6]),(0,[z2,z11,z3,z734,z5,z6]),(0,[z2,z11,z3,z4,z735,z5])],[(0,[z2,z736,z11,z3,z5,z6]),(0,[z2,z11,z737,z3,z5,z6]),(0,[z2,z82,z738,z3,z4,z5]),(0,[z330,z2,z11,z3,z4,z60])],[(0,[z1,z2,z205,z3,z4,z6]),(0,[z1,z488,z3,z4,z5,z6]),(0,[z2,z11,z739,z4,z5,z6])],[(0,[z8,z2,z3,z4,z356,z5]),(0,[z8,z2,z3,z185,z5,z6]),(0,[z2,z740,z11,z3,z4,z5]),(0,[z2,z11,z42,z3,z189,z6]),(0,[z2,z11,z3,z741,z5,z6]),(0,[z2,z16,z11,z3,z5,z494])],[(0,[z2,z11,z3,z4,z742,z6]),(0,[z2,z16,z429,z11,z3,z5]),(0,[z2,z11,z743,z4,z5,z6]),(0,[z0,z2,z11,z3,z361,z6]),(0,[z2,z11,z42,z3,z517,z6])],[(0,[z61,z2,z16,z11,z3,z5]),(0,[z2,z11,z21,z22,z46,z6])],[(0,[z2,z3,z4,z744,z5,z6]),(0,[z86,z2,z16,z11,z3,z5]),(0,[z2,z16,z11,z3,z5,z19])],[(0,[z2,z11,z3,z5,z745,z6]),(0,[z2,z3,z4,z131,z636,z6]),(0,[z2,z11,z3,z66,z5,z367]),(0,[z2,z11,z23,z3,z185,z105])],[(0,[z2,z272,z11,z80,z4,z5]),(0,[z2,z11,z3,z5,z6,z727])],[(0,[z2,z746,z3,z4,z5,z6]),(0,[z2,z3,z4,z71,z52,z6]),(0,[z2,z747,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z158])],[(0,[z2,z748,z11,z3,z4,z6]),(0,[z2,z11,z3,z749,z5,z6]),(0,[z2,z11,z3,z750,z5,z6]),(0,[z2,z36,z3,z183,z46,z6])],[(0,[z8,z2,z16,z3,z5,z41]),(0,[z63,z11,z4,z542,z5,z6]),(0,[z2,z3,z4,z131,z650,z6])],[(0,[z2,z222,z34,z117,z4,z6]),(0,[z2,z235,z3,z4,z5,z6]),(0,[z2,z74,z149,z4,z155,z6]),(1,[z2,z11,z4,z751,z6]),(0,[z2,z11,z3,z47,z18,z6])],[(0,[z2,z11,z4,z5,z56,z752]),(0,[z753,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z268,z241,z3,z4,z6])],[(0,[z1,z2,z250,z4,z5,z6]),(0,[z2,z754,z11,z3,z4,z5]),(0,[z2,z16,z11,z701,z3,z5]),(0,[z2,z95,z3,z4,z5,z109]),(0,[z2,z755,z3,z4,z5,z6])],[(0,[z1,z2,z3,z369,z5,z6]),(0,[z2,z11,z4,z5,z56,z481]),(0,[z61,z2,z11,z3,z351,z5]),(0,[z2,z16,z756,z3,z5,z6])],[(0,[z757,z143,z3,z4,z5,z6]),(0,[z1,z176,z3,z4,z5,z6]),(0,[z2,z11,z3,z758,z5,z6])],[(0,[z2,z16,z759,z3,z5,z6]),(0,[z2,z16,z11,z3,z5,z355]),(0,[z2,z3,z760,z4,z5,z6]),(0,[z2,z11,z3,z761,z5,z6]),(0,[z2,z16,z11,z3,z5,z253])],[(1,[z11,z721,z4,z5,z6]),(0,[z2,z762,z11,z3,z5,z6]),(0,[z63,z11,z398,z4,z5,z6]),(0,[z2,z763,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z71,z6]),(0,[z2,z11,z3,z4,z5,z764]),(0,[z2,z95,z3,z4,z5,z53])],[(0,[z1,z2,z3,z4,z765,z6]),(0,[z1,z2,z3,z66,z5,z46]),(0,[z2,z12,z3,z4,z5,z6]),(0,[z2,z11,z4,z22,z751,z6]),(0,[z548,z11,z3,z5,z174,z6])],[(0,[z2,z11,z3,z766,z5,z6]),(0,[z2,z11,z23,z3,z4,z470])],[(0,[z8,z2,z767,z3,z5,z6]),(0,[z2,z16,z11,z3,z115,z6]),(0,[z2,z11,z3,z356,z5,z46]),(0,[z48,z61,z16,z11,z3,z5]),(0,[z2,z11,z768,z3,z5,z6])],[(0,[z11,z3,z4,z5,z708,z6])],[(0,[z0,z11,z3,z65,z46,z6]),(0,[z2,z11,z394,z83,z5,z6])],[(0,[z2,z204,z12,z3,z5,z6])],[(0,[z2,z769,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z301,z17]),(0,[z48,z2,z16,z95,z3,z5]),(0,[z330,z2,z16,z11,z3,z5])],[(0,[z8,z1,z16,z3,z5,z6]),(0,[z2,z11,z3,z4,z770,z6])]],
   [[],[(0,[z8,z561,z3,z4,z5,z6]),(0,[z32,z11,z662,z4,z5,z6]),(0,[z2,z11,z3,z771,z5,z6]),(0,[z2,z36,z3,z4,z772,z6]),(0,[z2,z773,z3,z4,z5,z6]),(0,[z2,z774,z11,z3,z5,z6]),(0,[z2,z16,z11,z3,z730,z5]),(0,[z2,z16,z775,z3,z5,z6])],[(0,[z2,z11,z3,z776,z5,z6]),(0,[z2,z254,z374,z3,z4,z6]),(0,[z2,z11,z777,z4,z5,z6]),(0,[z2,z11,z42,z3,z778,z6])],[(0,[z2,z11,z3,z779,z4,z5]),(0,[z2,z11,z3,z780,z5,z6]),(0,[z2,z11,z3,z781,z5,z6])],[(0,[z8,z2,z74,z4,z155,z6]),(0,[z2,z204,z11,z374,z3,z6]),(0,[z2,z3,z66,z4,z5,z363])],[(0,[z2,z222,z295,z4,z5,z6]),(0,[z2,z782,z11,z3,z5,z6]),(0,[z2,z783,z3,z4,z5,z6])],[(0,[z85,z11,z3,z70,z5,z6])],[(0,[z1,z2,z3,z88,z5,z6]),(0,[z2,z11,z3,z4,z6,z784]),(0,[z2,z11,z445,z69,z5,z6])],[(0,[z8,z327,z3,z4,z5,z6]),(0,[z2,z11,z785,z3,z4,z6]),(0,[z2,z11,z80,z115,z4,z6]),(0,[z2,z119,z241,z5,z46,z6]),(0,[z2,z11,z3,z786,z5,z6]),(0,[z2,z787,z11,z3,z4,z6]),(0,[z2,z788,z11,z3,z5,z6])],[(0,[z2,z272,z11,z205,z3,z4]),(0,[z2,z82,z11,z3,z30,z5]),(0,[z2,z11,z3,z789,z5,z6])],[(0,[z8,z61,z3,z4,z5,z169]),(1,[z2,z790,z4,z5,z6]),(0,[z791,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z6,z792]),(0,[z2,z16,z430,z3,z5,z6])],[(0,[z2,z11,z3,z4,z5,z793]),(0,[z2,z3,z201,z314,z5,z6]),(0,[z2,z95,z3,z88,z5,z6]),(0,[z794,z2,z3,z4,z5,z6]),(1,[z2,z795,z11,z3,z5])],[(0,[z2,z11,z3,z796,z5,z6]),(0,[z2,z11,z797,z3,z4,z6]),(1,[z11,z3,z4,z5,z798])],[(0,[z2,z3,z799,z4,z5,z6]),(0,[z2,z11,z3,z5,z367,z73]),(0,[z2,z11,z3,z4,z5,z800])],[(0,[z2,z11,z3,z801,z4,z6]),(0,[z8,z2,z100,z69,z5,z6]),(0,[z2,z802,z11,z3,z5,z6]),(0,[z2,z16,z11,z3,z5,z123]),(0,[z2,z11,z3,z4,z6,z803]),(0,[z2,z804,z11,z3,z4,z6]),(0,[z2,z11,z805,z4,z5,z6])],[(0,[z1,z2,z3,z533,z5,z6]),(0,[z2,z16,z11,z3,z5,z686])]],
   [[(0,[z2,z11,z130,z3,z5,z6]),(0,[z2,z11,z3,z4,z806,z6])],[(0,[z1,z2,z3,z4,z5,z807]),(0,[z1,z2,z3,z5,z808,z6]),(0,[z8,z2,z3,z4,z400,z6]),(0,[z244,z2,z16,z11,z3,z5]),(0,[z2,z3,z4,z5,z6,z809]),(0,[z2,z110,z11,z414,z5,z6]),(0,[z2,z11,z23,z3,z4,z105])],[(0,[z810,z11,z3,z4,z5,z6]),(0,[z188,z2,z16,z11,z3,z5])],[(0,[z2,z11,z3,z4,z5,z811]),(0,[z2,z217,z3,z5,z46,z6]),(0,[z2,z16,z11,z3,z5,z656]),(0,[z2,z812,z3,z4,z5,z6]),(0,[z2,z813,z11,z3,z356,z5])],[(0,[z8,z2,z3,z4,z814,z6]),(0,[z2,z11,z3,z4,z5,z815]),(0,[z2,z11,z3,z5,z31,z19])],[(0,[z2,z11,z3,z47,z18,z279]),(0,[z2,z16,z11,z816,z5,z6])],[(0,[z379,z1,z3,z4,z5,z6]),(0,[z2,z250,z11,z4,z71,z6]),(0,[z2,z795,z11,z3,z516,z5]),(0,[z2,z11,z3,z817,z516,z5])],[(0,[z2,z11,z3,z818,z46,z6])],[(0,[z11,z3,z733,z4,z5,z6])],[(0,[z2,z3,z134,z4,z5,z6]),(0,[z48,z678,z11,z3,z4,z5])],[(0,[z2,z11,z3,z4,z819,z6])],[(0,[z2,z11,z3,z820,z5,z6]),(0,[z2,z72,z3,z150,z5,z53]),(0,[z2,z821,z11,z3,z4,z5]),(0,[z2,z16,z11,z3,z5,z615]),(0,[z2,z3,z4,z822,z5,z6])],[(0,[z61,z11,z3,z4,z5,z169]),(0,[z2,z11,z3,z823,z5,z6]),(0,[z2,z11,z3,z824,z5,z6]),(0,[z2,z3,z88,z142,z5,z6])],[(0,[z2,z16,z11,z3,z5,z569]),(0,[z2,z11,z3,z5,z825,z6]),(0,[z2,z16,z3,z142,z5,z17]),(0,[z2,z11,z3,z4,z5,z826])],[(0,[z2,z11,z827,z4,z5,z6]),(0,[z2,z280,z12,z3,z4,z5]),(0,[z85,z11,z205,z3,z70,z6]),(0,[z2,z465,z11,z5,z46,z6]),(0,[z61,z11,z127,z3,z4,z5])],[(0,[z85,z1,z3,z70,z5,z6]),(0,[z1,z3,z4,z5,z6,z602]),(0,[z8,z366,z3,z4,z5,z6]),(0,[z2,z11,z3,z361,z5,z6]),(0,[z2,z11,z3,z83,z5,z19]),(0,[z2,z16,z11,z3,z5,z630])]],
   [[(0,[z8,z2,z21,z4,z22,z6]),(0,[z0,z3,z4,z314,z65,z6]),(0,[z2,z11,z828,z3,z5,z6])],[(0,[z2,z11,z3,z5,z829,z6])],[(0,[z1,z2,z3,z4,z5,z830]),(0,[z2,z190,z3,z4,z5,z6])],[(0,[z2,z11,z3,z5,z831,z6]),(0,[z2,z11,z4,z832,z5,z6])],[(0,[z0,z1,z3,z4,z65,z6]),(0,[z48,z273,z3,z4,z5,z156])],[(0,[z1,z2,z324,z3,z4,z5]),(0,[z2,z3,z4,z5,z109,z512]),(0,[z48,z152,z11,z3,z4,z5]),(0,[z270,z2,z16,z11,z3,z5])],[(0,[z2,z11,z3,z4,z833,z6]),(0,[z2,z16,z11,z3,z5,z332]),(0,[z2,z16,z11,z498,z3,z5])],[(0,[z1,z2,z16,z3,z5,z109]),(0,[z8,z3,z4,z407,z5,z6]),(0,[z0,z11,z3,z4,z708,z6]),(0,[z48,z11,z3,z4,z5,z798]),(0,[z2,z11,z3,z4,z818,z6]),(0,[z2,z834,z11,z3,z5,z6]),(0,[z2,z11,z3,z5,z6,z835])],[(0,[z2,z3,z4,z5,z6,z836]),(0,[z2,z74,z11,z214,z4,z6]),(1,[z11,z3,z4,z708,z6]),(0,[z2,z16,z11,z3,z5,z651])],[(0,[z2,z11,z3,z4,z5,z837])],[(0,[z838,z2,z3,z4,z5,z6]),(0,[z1,z2,z236,z3,z5,z6]),(0,[z2,z3,z314,z5,z46,z6]),(0,[z139,z11,z607,z3,z4,z6]),(0,[z2,z11,z4,z5,z6,z839])],[(0,[z2,z11,z840,z4,z5,z6]),(0,[z2,z430,z3,z66,z4,z5])],[(0,[z2,z11,z3,z4,z841,z6]),(0,[z2,z11,z3,z842,z5,z6]),(0,[z139,z2,z11,z3,z4,z356]),(0,[z2,z16,z11,z3,z5,z218]),(0,[z2,z843,z3,z4,z5,z6])],[(0,[z2,z599,z11,z69,z5,z6]),(0,[z2,z677,z117,z4,z5,z6]),(0,[z2,z11,z3,z844,z5,z6])],[(0,[z8,z2,z3,z115,z4,z6]),(0,[z2,z845,z3,z4,z5,z6]),(0,[z2,z846,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z847,z6]),(0,[z2,z3,z4,z5,z848,z6]),(0,[z61,z16,z11,z3,z5,z169])],[(0,[z2,z209,z3,z5,z46,z6]),(0,[z2,z11,z3,z351,z5,z6])]],
   [[(0,[z1,z2,z4,z33,z5,z6]),(0,[z8,z2,z3,z427,z5,z6]),(0,[z85,z217,z3,z70,z5,z6]),(0,[z2,z16,z3,z5,z6,z437]),(0,[z2,z11,z42,z3,z676,z6])],[(0,[z2,z11,z3,z5,z6,z849]),(0,[z2,z29,z3,z4,z5,z17]),(0,[z11,z3,z4,z5,z6,z850]),(0,[z2,z16,z11,z3,z523,z105])],[(0,[z2,z204,z11,z93,z3,z5]),(0,[z2,z851,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z852,z6]),(0,[z85,z2,z11,z3,z5,z19]),(0,[z0,z562,z11,z3,z4,z6]),(0,[z2,z11,z111,z184,z83,z5]),(0,[z2,z100,z11,z5,z6,z337]),(0,[z2,z11,z390,z55,z3,z5]),(0,[z2,z16,z11,z23,z3,z105])],[(0,[z2,z16,z11,z3,z5,z666]),(0,[z389,z2,z38,z11,z4,z5])],[],[(0,[z61,z1,z3,z4,z5,z169]),(0,[z1,z2,z3,z4,z5,z53]),(0,[z2,z853,z11,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z854])],[(0,[z2,z3,z4,z5,z6,z437]),(0,[z8,z2,z38,z4,z5,z7]),(0,[z2,z268,z3,z4,z6,z17]),(0,[z2,z9,z3,z5,z109,z46])],[(0,[z8,z2,z855,z3,z4,z5]),(0,[z32,z2,z38,z16,z11,z5]),(0,[z85,z11,z196,z3,z5,z6]),(0,[z2,z11,z790,z4,z5,z6])],[(0,[z2,z856,z11,z3,z4,z5]),(0,[z2,z11,z205,z3,z90,z4]),(0,[z2,z16,z11,z3,z833,z6])],[(0,[z2,z280,z11,z64,z3,z5]),(0,[z2,z11,z3,z4,z5,z857]),(0,[z2,z11,z3,z553,z5,z46]),(0,[z2,z858,z3,z4,z5,z6]),(0,[z2,z11,z859,z4,z5,z6])],[(0,[z2,z254,z3,z4,z5,z6]),(0,[z2,z11,z860,z3,z4,z5]),(0,[z2,z861,z11,z4,z5,z6]),(0,[z2,z210,z3,z5,z46,z6]),(0,[z2,z11,z862,z4,z5,z6])],[(0,[z1,z2,z80,z4,z5,z6]),(0,[z2,z11,z3,z4,z863,z6]),(0,[z2,z864,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z613])],[(0,[z2,z11,z259,z115,z4,z6]),(0,[z2,z16,z272,z11,z3,z5]),(0,[z61,z11,z199,z3,z4,z5])],[(0,[z244,z8,z2,z16,z3,z5]),(0,[z2,z11,z69,z352,z5,z6]),(0,[z2,z11,z111,z198,z5,z6]),(0,[z48,z11,z3,z4,z409,z5]),(0,[z2,z11,z3,z4,z137,z41])],[(0,[z2,z11,z3,z865,z5,z6]),(0,[z2,z16,z75,z3,z5,z6]),(0,[z866,z2,z3,z4,z5,z6])],[(0,[z48,z2,z250,z11,z4,z5]),(0,[z2,z74,z11,z155,z46,z6]),(0,[z2,z11,z867,z3,z5,z6])]],
   [[(0,[z1,z2,z3,z868,z5,z6]),(0,[z2,z11,z3,z4,z5,z869]),(0,[z2,z3,z4,z5,z6,z870]),(0,[z0,z465,z11,z4,z65,z6]),(0,[z2,z16,z11,z3,z5,z683])],[(0,[z2,z11,z4,z5,z6,z871]),(0,[z2,z77,z3,z142,z5,z6]),(0,[z2,z95,z3,z142,z5,z6]),(0,[z2,z16,z11,z3,z5,z685]),(0,[z2,z872,z11,z3,z4,z5])],[(0,[z2,z358,z11,z3,z523,z6])],[(0,[z2,z465,z11,z130,z5,z6]),(0,[z2,z11,z390,z3,z5,z6]),(0,[z2,z3,z4,z5,z873,z6])],[(0,[z8,z2,z3,z874,z5,z6]),(0,[z8,z2,z3,z352,z5,z6]),(0,[z2,z11,z875,z4,z5,z6]),(0,[z61,z2,z876,z11,z3,z5]),(0,[z2,z16,z3,z5,z109,z17])],[(0,[z2,z11,z3,z4,z5,z877]),(0,[z2,z11,z4,z5,z6,z878]),(0,[z2,z11,z3,z879,z5,z6])],[(0,[z2,z11,z111,z352,z5,z6]),(0,[z48,z335,z11,z3,z5,z156])],[(0,[z2,z880,z3,z4,z5,z6])],[(0,[z8,z2,z3,z5,z461,z6]),(0,[z2,z465,z11,z324,z4,z5]),(0,[z881,z11,z3,z4,z5,z6])],[(0,[z2,z255,z3,z4,z5,z6]),(0,[z139,z2,z11,z3,z361,z6]),(0,[z2,z16,z11,z3,z412,z5]),(0,[z2,z11,z3,z66,z5,z727])],[(0,[z1,z2,z3,z4,z5,z882]),(0,[z1,z2,z272,z3,z4,z5]),(0,[z2,z3,z4,z883,z5,z6]),(0,[z2,z11,z3,z884,z5,z6]),(0,[z2,z11,z3,z885,z5,z6]),(0,[z2,z886,z3,z4,z5,z6])],[(0,[z2,z16,z119,z3,z5,z17]),(0,[z2,z11,z3,z145,z5,z6]),(0,[z2,z11,z3,z69,z5,z19])],[(0,[z2,z11,z3,z4,z5,z887]),(0,[z2,z11,z3,z5,z6,z888]),(0,[z2,z16,z889,z3,z5,z6])],[(0,[z2,z210,z465,z4,z5,z6]),(0,[z2,z3,z5,z396,z46,z6]),(0,[z2,z95,z3,z150,z5,z6]),(1,[z2,z11,z4,z5,z752])],[(0,[z1,z2,z890,z3,z4,z6]),(0,[z8,z2,z4,z5,z422,z6]),(0,[z32,z2,z754,z11,z3,z5]),(0,[z2,z11,z3,z891,z5,z6]),(0,[z2,z16,z304,z3,z5,z6]),(0,[z2,z16,z11,z3,z442,z5]),(0,[z2,z892,z3,z4,z5,z6])],[(0,[z101,z3,z30,z50,z5,z6]),(0,[z2,z16,z72,z3,z5,z17])]],
   [[],[(0,[z2,z11,z80,z5,z46,z6]),(0,[z2,z9,z3,z4,z5,z893]),(0,[z2,z16,z114,z3,z5,z105])],[(0,[z1,z2,z16,z3,z5,z105]),(0,[z2,z11,z3,z4,z894,z5]),(0,[z2,z11,z3,z895,z5,z6]),(0,[z2,z11,z259,z352,z5,z6]),(0,[z101,z11,z3,z5,z174,z6]),(0,[z48,z2,z11,z3,z427,z5]),(0,[z61,z11,z3,z4,z5,z798]),(0,[z2,z11,z896,z3,z4,z6]),(0,[z2,z11,z3,z5,z6,z167])],[(0,[z8,z757,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z73]),(0,[z2,z11,z201,z33,z5,z6]),(0,[z2,z11,z324,z3,z897,z5])],[],[(0,[z2,z11,z3,z4,z898,z6]),(0,[z48,z250,z11,z4,z5,z156]),(0,[z2,z795,z11,z3,z4,z5]),(0,[z2,z11,z3,z817,z4,z5])],[(0,[z1,z2,z3,z4,z184,z5]),(0,[z2,z11,z3,z899,z4,z5]),(0,[z2,z11,z3,z4,z900,z6]),(0,[z2,z11,z3,z5,z6,z901]),(0,[z2,z16,z29,z3,z5,z17]),(0,[z2,z16,z11,z3,z5,z17]),(0,[z2,z16,z11,z3,z5,z59]),(0,[z902,z11,z3,z4,z5,z6]),(0,[z2,z11,z3,z47,z778,z6]),(0,[z2,z11,z307,z3,z424,z6])],[(0,[z2,z11,z3,z4,z5,z903]),(0,[z2,z11,z805,z83,z5,z6]),(0,[z2,z904,z3,z4,z5,z6])],[(0,[z61,z11,z3,z533,z5,z169]),(0,[z2,z11,z3,z5,z6,z905]),(0,[z2,z82,z11,z42,z3,z5]),(0,[z2,z11,z3,z730,z5,z6]),(0,[z513,z381,z11,z3,z5,z6])],[(0,[z1,z610,z3,z4,z5,z6]),(0,[z2,z906,z3,z4,z5,z6])],[(0,[z1,z2,z204,z3,z5,z6]),(0,[z2,z11,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z90,z5]),(0,[z2,z11,z907,z4,z5,z6])],[(0,[z2,z3,z908,z4,z5,z6]),(0,[z1,z2,z3,z201,z5,z6]),(0,[z8,z2,z3,z5,z6,z367]),(0,[z2,z3,z4,z909,z5,z6]),(0,[z2,z58,z11,z3,z4,z6]),(0,[z2,z11,z3,z910,z5,z6]),(0,[z2,z16,z11,z3,z5,z560]),(0,[z2,z16,z11,z55,z3,z5])],[(0,[z1,z2,z3,z90,z4,z5]),(0,[z0,z210,z3,z4,z65,z6]),(0,[z2,z11,z911,z3,z5,z6]),(0,[z2,z11,z21,z215,z4,z6])],[(0,[z8,z2,z280,z3,z4,z5]),(0,[z2,z36,z149,z3,z4,z6]),(0,[z2,z236,z114,z3,z5,z6])],[(0,[z2,z11,z3,z4,z5,z912]),(0,[z63,z153,z103,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z913]),(0,[z2,z914,z3,z4,z5,z6]),(0,[z2,z3,z4,z131,z772,z6])],[(0,[z2,z16,z217,z3,z5,z6]),(0,[z101,z255,z3,z30,z5,z6]),(0,[z2,z11,z130,z33,z5,z6]),(0,[z2,z273,z4,z5,z422,z6])]],
   [[(0,[z589,z11,z3,z70,z5,z6]),(0,[z2,z11,z3,z5,z6,z915]),(0,[z2,z11,z916,z3,z4,z5]),(0,[z2,z11,z3,z5,z6,z917]),(0,[z2,z16,z95,z3,z5,z46])],[(0,[z2,z38,z11,z4,z5,z659]),(0,[z2,z210,z130,z3,z5,z6]),(0,[z2,z11,z4,z356,z33,z5]),(0,[z2,z119,z790,z4,z5,z6]),(0,[z2,z3,z781,z142,z5,z6]),(0,[z2,z149,z3,z5,z46,z6]),(0,[z2,z918,z3,z4,z5,z6])],[(0,[z1,z2,z919,z3,z5,z6]),(0,[z2,z11,z3,z5,z920,z6]),(0,[z2,z11,z55,z647,z4,z5]),(0,[z2,z11,z341,z3,z5,z6])],[(0,[z2,z3,z921,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z922]),(0,[z2,z16,z11,z165,z3,z5])],[(0,[z8,z2,z3,z4,z5,z19]),(0,[z101,z2,z11,z205,z3,z6]),(0,[z2,z259,z134,z4,z5,z6]),(0,[z2,z11,z3,z923,z5,z6]),(0,[z2,z3,z924,z4,z5,z6]),(0,[z2,z11,z3,z925,z5,z6])],[(0,[z43,z1,z3,z4,z5,z6]),(0,[z8,z2,z3,z14,z5,z6]),(0,[z2,z11,z374,z3,z4,z6]),(0,[z2,z153,z3,z5,z46,z6]),(0,[z48,z11,z4,z5,z422,z156]),(0,[z2,z273,z3,z4,z400,z6]),(0,[z2,z11,z3,z99,z18,z6]),(0,[z2,z11,z3,z4,z60,z41])],[(0,[z2,z926,z3,z4,z5,z6]),(0,[z32,z562,z11,z4,z5,z6]),(0,[z2,z11,z3,z927,z5,z6]),(0,[z2,z72,z3,z781,z5,z6]),(0,[z2,z38,z16,z11,z3,z5]),(0,[z2,z11,z3,z5,z19,z46])],[(0,[z1,z2,z928,z4,z5,z6]),(0,[z2,z11,z3,z929,z5,z6]),(0,[z2,z16,z11,z3,z5,z256]),(0,[z2,z9,z3,z4,z5,z109])],[(0,[z2,z930,z11,z3,z5,z6]),(0,[z0,z11,z4,z33,z65,z6]),(0,[z2,z11,z3,z931,z5,z6]),(0,[z2,z11,z3,z932,z5,z6]),(0,[z2,z11,z23,z3,z105,z46])],[(0,[z1,z2,z111,z83,z5,z6]),(0,[z2,z16,z3,z314,z5,z6]),(0,[z2,z16,z114,z3,z5,z109])],[(0,[z244,z2,z3,z4,z5,z301]),(0,[z2,z335,z273,z3,z5,z6])],[(0,[z2,z11,z3,z933,z5,z6]),(0,[z48,z11,z3,z4,z400,z156]),(0,[z2,z16,z11,z3,z125,z5])],[(0,[z2,z16,z11,z3,z5,z6]),(0,[z296,z2,z3,z4,z493,z6]),(0,[z61,z2,z16,z95,z3,z5]),(0,[z2,z11,z3,z4,z934,z5]),(0,[z2,z9,z3,z4,z5,z53]),(0,[z2,z3,z4,z5,z935,z6])],[(0,[z2,z16,z255,z3,z5,z6]),(0,[z2,z11,z341,z3,z60,z41]),(0,[z2,z3,z4,z5,z936,z6])],[(0,[z49,z2,z3,z4,z5,z631]),(0,[z1,z2,z3,z937,z5,z6]),(0,[z32,z11,z721,z4,z5,z6]),(0,[z85,z11,z80,z70,z5,z6]),(0,[z2,z738,z3,z4,z5,z6])],[(0,[z1,z2,z259,z4,z5,z6]),(0,[z2,z11,z816,z4,z5,z6]),(0,[z85,z152,z11,z3,z5,z6]),(0,[z2,z3,z4,z356,z314,z5]),(0,[z2,z11,z3,z184,z5,z46]),(0,[z2,z11,z3,z18,z778,z6]),(0,[z2,z114,z3,z5,z46,z6]),(0,[z2,z11,z3,z938,z46,z6])]],
   [[(0,[z2,z754,z11,z3,z5,z6])],[(0,[z2,z775,z3,z4,z5,z6])],[(0,[z1,z2,z64,z3,z5,z6])],[(0,[z1,z2,z100,z69,z5,z6]),(0,[z2,z335,z11,z5,z422,z6]),(0,[z11,z3,z4,z5,z169,z798])],[(0,[z2,z11,z3,z939,z5,z6]),(0,[z2,z11,z940,z3,z5,z6]),(1,[z2,z3,z4,z5,z893]),(0,[z2,z16,z11,z3,z5,z634])],[(0,[z2,z756,z3,z4,z5,z6]),(0,[z2,z36,z677,z3,z4,z6])],[(0,[z139,z11,z3,z102,z46,z6])],[(0,[z8,z2,z3,z5,z46,z6]),(0,[z2,z74,z11,z4,z226,z6]),(0,[z0,z2,z465,z11,z4,z6]),(0,[z2,z16,z11,z3,z60,z41])],[(0,[z193,z2,z3,z404,z5,z6]),(0,[z63,z2,z58,z11,z4,z6]),(0,[z0,z2,z11,z130,z3,z6]),(0,[z2,z11,z3,z88,z5,z17]),(0,[z2,z38,z209,z4,z5,z7])],[(0,[z2,z11,z3,z941,z5,z6]),(0,[z2,z250,z273,z4,z5,z6]),(0,[z2,z119,z241,z4,z5,z6]),(0,[z942,z11,z3,z4,z5,z6]),(0,[z2,z29,z3,z5,z367,z17]),(0,[z2,z3,z4,z5,z6,z943])],[(0,[z8,z2,z16,z3,z5,z46]),(0,[z11,z103,z721,z4,z5,z6]),(0,[z2,z82,z944,z3,z4,z5]),(0,[z2,z945,z11,z3,z4,z6])],[(0,[z2,z37,z3,z4,z131,z6]),(0,[z2,z11,z3,z4,z946,z6])],[(0,[z2,z11,z3,z947,z5,z6])],[(0,[z948,z2,z3,z4,z5,z6]),(0,[z61,z2,z11,z3,z427,z5])],[(0,[z1,z2,z16,z3,z5,z631]),(0,[z8,z2,z42,z3,z31,z6]),(0,[z32,z11,z79,z352,z5,z6]),(0,[z32,z2,z280,z11,z4,z5]),(0,[z2,z16,z620,z11,z3,z5])],[(0,[z2,z949,z11,z3,z5,z6]),(0,[z139,z11,z3,z507,z4,z6]),(0,[z2,z950,z3,z4,z5,z6]),(0,[z2,z951,z11,z3,z4,z5]),(0,[z2,z11,z21,z406,z4,z6]),(0,[z2,z952,z11,z3,z5,z6])]],
   [[(0,[z2,z953,z11,z3,z5,z6]),(0,[z2,z280,z58,z11,z3,z4]),(0,[z587,z2,z74,z11,z4,z6]),(0,[z2,z954,z3,z4,z5,z6])],[(0,[z113,z2,z16,z11,z3,z5]),(0,[z2,z11,z3,z4,z5,z279]),(0,[z2,z955,z3,z5,z46,z6])],[(0,[z2,z956,z3,z4,z5,z6]),(0,[z2,z11,z3,z115,z46,z6]),(0,[z0,z11,z324,z3,z4,z65])],[(0,[z2,z3,z957,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z958]),(0,[z959,z2,z3,z4,z5,z6])],[(0,[z2,z16,z119,z241,z5,z6])],[(0,[z2,z11,z259,z5,z46,z6]),(0,[z2,z960,z11,z4,z5,z6])],[(0,[z1,z2,z93,z3,z4,z5]),(0,[z85,z2,z272,z11,z3,z5]),(0,[z2,z11,z3,z5,z46,z727])],[(0,[z2,z11,z374,z93,z3,z4]),(0,[z2,z11,z3,z5,z6,z961]),(0,[z2,z335,z11,z3,z400,z6])],[(0,[z0,z8,z3,z4,z65,z6]),(0,[z8,z2,z3,z34,z4,z6]),(0,[z2,z273,z3,z5,z46,z6]),(0,[z2,z250,z335,z11,z5,z6]),(0,[z2,z11,z3,z4,z938,z6])],[(0,[z962,z2,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z638,z6]),(0,[z2,z11,z3,z963,z5,z6]),(0,[z2,z795,z11,z21,z3,z5]),(0,[z2,z11,z3,z5,z6,z158])],[(0,[z8,z2,z465,z4,z5,z6]),(0,[z139,z11,z3,z4,z708,z6]),(0,[z2,z11,z964,z3,z5,z6])],[(0,[z2,z876,z11,z3,z5,z6]),(0,[z61,z3,z4,z5,z169,z437])],[],[(0,[z1,z2,z3,z4,z356,z5]),(0,[z1,z2,z3,z185,z5,z6]),(0,[z2,z11,z3,z965,z5,z6]),(0,[z2,z11,z3,z4,z5,z966]),(0,[z2,z16,z11,z3,z946,z6])],[(0,[z8,z466,z3,z4,z5,z6]),(0,[z48,z11,z3,z5,z46,z156]),(0,[z2,z3,z4,z967,z5,z6]),(0,[z2,z29,z3,z4,z5,z893]),(0,[z2,z11,z3,z516,z5,z6]),(0,[z2,z16,z11,z968,z5,z6])],[(0,[z2,z11,z969,z3,z5,z6]),(0,[z2,z16,z11,z3,z5,z261]),(0,[z2,z16,z11,z3,z5,z970])]],
   [[(0,[z8,z2,z55,z4,z5,z56]),(0,[z2,z971,z3,z4,z5,z6]),(0,[z2,z16,z95,z3,z5,z253])],[(0,[z8,z2,z335,z3,z5,z6]),(0,[z2,z11,z3,z4,z60,z116]),(0,[z972,z2,z3,z4,z5,z6]),(0,[z2,z3,z5,z935,z46,z6])],[(0,[z2,z11,z3,z4,z973,z6]),(0,[z2,z464,z117,z4,z5,z6]),(0,[z2,z11,z5,z46,z422,z6]),(0,[z2,z16,z974,z3,z5,z6])],[(0,[z2,z11,z975,z4,z5,z6]),(0,[z0,z11,z3,z201,z65,z6]),(0,[z2,z11,z3,z976,z5,z6]),(0,[z2,z977,z3,z4,z5,z6]),(0,[z2,z82,z11,z111,z83,z5]),(0,[z2,z3,z4,z5,z978,z6]),(0,[z2,z16,z11,z3,z5,z279])],[(0,[z2,z16,z114,z3,z5,z41])],[(0,[z1,z2,z16,z3,z5,z41]),(0,[z2,z11,z4,z5,z6,z752]),(0,[z2,z3,z5,z363,z46,z6])],[(0,[z2,z12,z64,z3,z5,z6]),(0,[z85,z11,z3,z90,z70,z5]),(0,[z2,z11,z3,z533,z5,z6]),(0,[z2,z250,z11,z4,z400,z6]),(0,[z2,z16,z11,z3,z145,z5])],[(0,[z2,z11,z979,z4,z5,z6]),(0,[z2,z16,z980,z3,z5,z6])],[(0,[z2,z981,z11,z3,z5,z6]),(0,[z2,z11,z982,z3,z5,z6]),(0,[z2,z130,z3,z314,z5,z6]),(0,[z2,z36,z16,z3,z5,z17]),(0,[z2,z983,z3,z4,z5,z6])],[(0,[z2,z11,z3,z4,z5,z984]),(0,[z2,z11,z3,z18,z670,z6]),(0,[z2,z11,z3,z4,z5,z985]),(0,[z2,z986,z11,z3,z5,z6])],[(0,[z8,z2,z3,z796,z5,z6]),(0,[z2,z11,z3,z4,z5,z987])],[(0,[z2,z3,z4,z5,z988,z6]),(0,[z2,z989,z3,z4,z5,z6]),(0,[z2,z980,z3,z4,z5,z6])],[(0,[z32,z58,z11,z79,z4,z6]),(0,[z2,z990,z3,z4,z5,z6]),(0,[z2,z273,z3,z5,z461,z6])],[(0,[z614,z1,z3,z4,z5,z6]),(0,[z2,z11,z3,z991,z5,z6]),(0,[z2,z16,z235,z3,z5,z6])],[(0,[z8,z2,z130,z3,z5,z6]),(0,[z2,z16,z11,z3,z5,z81])],[(0,[z1,z2,z16,z3,z5,z24]),(0,[z8,z2,z23,z3,z4,z105]),(0,[z2,z992,z3,z4,z5,z6]),(0,[z2,z993,z3,z4,z5,z6])]],
   [[(0,[z2,z994,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z995]),(0,[z2,z11,z3,z996,z5,z6])],[(0,[z32,z2,z11,z64,z5,z6]),(0,[z101,z2,z11,z259,z5,z6]),(0,[z2,z272,z11,z3,z83,z5]),(0,[z11,z3,z30,z733,z5,z6]),(0,[z2,z3,z4,z5,z6,z997]),(0,[z2,z37,z3,z4,z772,z6]),(0,[z2,z11,z3,z4,z5,z893])],[(0,[z2,z11,z3,z5,z998,z6]),(0,[z85,z11,z259,z70,z5,z6]),(0,[z48,z11,z3,z5,z461,z156]),(0,[z2,z203,z11,z3,z517,z6])],[(0,[z8,z2,z3,z147,z5,z6]),(0,[z2,z999,z3,z5,z46,z6])],[(0,[z270,z11,z3,z70,z5,z6]),(0,[z48,z3,z4,z5,z52,z156])],[(0,[z2,z11,z3,z66,z5,z158])],[(0,[z32,z11,z374,z79,z4,z6]),(0,[z2,z11,z3,z5,z6,z1000]),(0,[z2,z11,z3,z371,z6,z57])],[],[(0,[z2,z3,z5,z52,z46,z6]),(0,[z2,z335,z3,z5,z52,z6]),(0,[z2,z74,z11,z654,z4,z6]),(0,[z2,z38,z16,z95,z3,z5])],[(0,[z2,z11,z3,z4,z5,z830]),(0,[z8,z3,z4,z5,z692,z6]),(0,[z2,z11,z3,z5,z1001,z6]),(0,[z2,z11,z3,z4,z5,z1002]),(0,[z2,z268,z11,z3,z4,z6])],[(0,[z8,z2,z16,z3,z5,z253]),(0,[z2,z11,z3,z1003,z5,z6]),(0,[z2,z11,z3,z1004,z352,z5]),(0,[z2,z1005,z3,z4,z5,z6]),(0,[z2,z12,z93,z3,z4,z5]),(0,[z2,z272,z11,z259,z4,z5])],[(0,[z2,z210,z3,z4,z5,z6]),(0,[z2,z58,z12,z3,z4,z6]),(0,[z2,z241,z4,z5,z157,z6]),(0,[z2,z11,z3,z5,z1006,z6])],[(0,[z1,z2,z74,z4,z155,z6]),(0,[z2,z11,z3,z732,z5,z6]),(0,[z2,z3,z4,z5,z772,z6]),(0,[z2,z74,z304,z3,z4,z6])],[(0,[z32,z16,z11,z79,z5,z6]),(0,[z61,z2,z250,z11,z4,z5])],[(0,[z1,z92,z3,z4,z5,z6]),(0,[z2,z855,z11,z3,z4,z5]),(0,[z2,z11,z3,z4,z5,z1007]),(0,[z63,z103,z141,z4,z5,z6]),(0,[z2,z11,z205,z3,z4,z6]),(0,[z2,z1008,z11,z4,z5,z6])],[(0,[z2,z3,z4,z5,z1009,z6]),(0,[z2,z37,z3,z4,z447,z6]),(0,[z2,z11,z3,z1010,z5,z6]),(0,[z2,z16,z95,z3,z5,z17]),(0,[z603,z2,z16,z11,z3,z5])]],
   [[(0,[z1011,z2,z3,z4,z5,z6]),(0,[z2,z16,z3,z5,z105,z363])],[(0,[z32,z11,z79,z5,z46,z6]),(0,[z2,z38,z11,z5,z46,z7])],[(0,[z2,z3,z4,z314,z5,z6]),(0,[z2,z11,z1012,z3,z5,z6]),(0,[z2,z272,z3,z134,z4,z5])],[(0,[z1,z2,z3,z1013,z5,z6]),(0,[z2,z1014,z3,z4,z5,z6]),(0,[z101,z11,z3,z30,z5,z6]),(0,[z2,z38,z11,z3,z14,z5]),(0,[z2,z11,z3,z4,z1015,z6])],[(0,[z118,z2,z16,z11,z3,z5]),(0,[z2,z16,z11,z51,z3,z5]),(0,[z2,z72,z3,z5,z6,z162])],[],[(0,[z2,z204,z254,z3,z5,z6]),(0,[z2,z11,z3,z5,z888,z17])],[(0,[z107,z2,z586,z4,z5,z6]),(0,[z2,z11,z4,z33,z5,z6]),(1,[z2,z11,z3,z4,z1016])],[(0,[z11,z3,z4,z5,z6,z798]),(0,[z2,z16,z11,z3,z5,z431])],[(0,[z1,z2,z3,z4,z400,z6]),(0,[z25,z2,z128,z4,z5,z6]),(0,[z2,z11,z3,z46,z6,z784])],[(0,[z2,z11,z3,z1017,z5,z6]),(0,[z2,z1018,z3,z4,z5,z6])],[(0,[z2,z16,z11,z33,z5,z6]),(0,[z2,z11,z3,z66,z533,z5]),(0,[z2,z16,z11,z3,z5,z650])],[(0,[z2,z11,z3,z369,z5,z6]),(0,[z2,z11,z3,z1019,z5,z6]),(0,[z2,z3,z5,z52,z461,z6]),(0,[z2,z11,z3,z4,z5,z53])],[(0,[z959,z2,z16,z3,z5,z6])],[],[(0,[z8,z2,z3,z47,z18,z6]),(0,[z32,z12,z79,z4,z5,z6]),(0,[z2,z16,z11,z80,z5,z6]),(0,[z697,z2,z16,z11,z3,z5]),(0,[z2,z16,z3,z4,z5,z363])]],
   [[(0,[z2,z11,z1020,z4,z5,z6]),(0,[z2,z58,z11,z93,z3,z4]),(0,[z2,z272,z11,z3,z115,z4]),(0,[z548,z2,z272,z11,z3,z5]),(0,[z2,z11,z3,z4,z71,z6]),(0,[z2,z38,z430,z4,z5,z7]),(0,[z2,z11,z3,z46,z6,z803])],[(0,[z2,z11,z3,z4,z765,z6]),(0,[z2,z11,z1021,z3,z5,z6]),(0,[z2,z11,z3,z66,z5,z46])],[(0,[z2,z11,z80,z4,z5,z6]),(0,[z2,z204,z58,z11,z3,z6]),(0,[z2,z11,z4,z5,z752,z7]),(0,[z2,z1022,z16,z11,z5,z6])],[(0,[z1,z143,z3,z5,z46,z6]),(0,[z2,z11,z3,z1023,z5,z6]),(0,[z2,z11,z3,z789,z356,z5])],[(0,[z2,z72,z3,z529,z5,z6])],[(0,[z2,z82,z11,z3,z70,z5]),(0,[z2,z3,z4,z5,z1024,z6]),(0,[z2,z75,z3,z5,z46,z6])],[(0,[z2,z58,z11,z64,z3,z6]),(0,[z2,z11,z3,z4,z1025,z5]),(0,[z2,z11,z324,z3,z5,z46]),(0,[z2,z11,z3,z1026,z5,z6]),(0,[z2,z3,z4,z5,z6,z893]),(0,[z2,z423,z11,z252,z5,z6])],[(0,[z2,z217,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z1027,z6]),(0,[z2,z38,z11,z390,z3,z5])],[(0,[z1,z2,z21,z4,z22,z6]),(0,[z2,z11,z3,z5,z1028,z6])],[(0,[z2,z1029,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z109])],[(0,[z458,z2,z295,z4,z5,z6]),(0,[z2,z11,z130,z3,z356,z5]),(0,[z2,z11,z3,z356,z201,z5])],[(0,[z2,z16,z11,z3,z5,z245]),(0,[z2,z11,z3,z4,z60,z626])],[(0,[z101,z1,z3,z30,z5,z6]),(0,[z8,z3,z135,z4,z5,z6]),(0,[z2,z16,z3,z5,z396,z6])],[(0,[z85,z11,z3,z115,z70,z6]),(0,[z2,z250,z11,z5,z461,z6])],[(0,[z2,z16,z11,z3,z5,z434]),(0,[z2,z3,z4,z5,z6,z1030]),(0,[z2,z11,z5,z461,z422,z6]),(0,[z2,z11,z287,z83,z5,z6])],[(0,[z2,z1031,z3,z4,z5,z6])]],
   [[(0,[z757,z11,z3,z4,z5,z6]),(0,[z2,z754,z11,z3,z352,z5]),(0,[z2,z11,z374,z64,z3,z6]),(0,[z2,z11,z3,z733,z5,z6]),(0,[z2,z11,z21,z4,z751,z6]),(0,[z2,z3,z4,z5,z6,z1032])],[(0,[z2,z11,z3,z4,z5,z882]),(0,[z2,z11,z3,z88,z5,z6]),(0,[z2,z11,z3,z1033,z5,z6])],[(0,[z2,z3,z4,z5,z396,z6]),(0,[z2,z465,z11,z4,z5,z6]),(0,[z2,z16,z11,z3,z71,z6]),(0,[z2,z11,z3,z1034,z5,z6])],[(0,[z2,z11,z3,z4,z1035,z6]),(0,[z11,z3,z4,z5,z1036,z6])],[(0,[z2,z919,z11,z3,z5,z6]),(0,[z8,z2,z3,z779,z4,z5]),(0,[z2,z11,z4,z751,z155,z6]),(0,[z2,z795,z11,z3,z5,z6])],[(0,[z2,z1037,z11,z3,z4,z6]),(0,[z2,z11,z3,z1038,z5,z6]),(0,[z2,z268,z149,z3,z4,z6])],[(0,[z1,z2,z3,z115,z4,z6]),(0,[z2,z153,z3,z4,z5,z6]),(0,[z8,z2,z268,z3,z4,z6]),(0,[z2,z4,z33,z314,z5,z6]),(0,[z11,z3,z4,z1039,z5,z6]),(0,[z2,z11,z3,z47,z523,z6])],[(0,[z2,z11,z1040,z3,z5,z6]),(0,[z2,z11,z4,z5,z6,z1041]),(0,[z2,z1042,z3,z4,z5,z6]),(0,[z2,z1043,z3,z4,z5,z6])],[(0,[z1,z2,z3,z427,z5,z6]),(0,[z2,z280,z254,z3,z4,z5]),(0,[z2,z268,z222,z117,z4,z6])],[(0,[z8,z2,z3,z145,z5,z6]),(0,[z2,z254,z64,z3,z5,z6])],[(0,[z139,z2,z465,z11,z4,z6])],[(0,[z2,z11,z3,z4,z5,z807]),(0,[z2,z11,z3,z5,z808,z6]),(0,[z2,z280,z16,z11,z3,z5]),(0,[z139,z2,z11,z130,z3,z6]),(0,[z48,z2,z11,z3,z4,z400]),(0,[z2,z16,z11,z3,z5,z470]),(0,[z2,z16,z149,z3,z5,z6])],[(0,[z2,z1044,z3,z4,z5,z6]),(0,[z2,z11,z3,z34,z46,z6]),(0,[z2,z1045,z3,z4,z5,z6]),(0,[z2,z16,z11,z21,z22,z6]),(0,[z2,z11,z23,z3,z4,z1016])],[(0,[z2,z465,z4,z314,z5,z6]),(0,[z2,z16,z11,z3,z5,z471]),(0,[z2,z36,z3,z4,z183,z6])],[(0,[z1,z2,z38,z4,z5,z7]),(0,[z2,z16,z222,z117,z5,z6]),(0,[z2,z9,z3,z88,z5,z109])],[(0,[z1,z2,z3,z1046,z5,z6]),(0,[z2,z9,z3,z4,z5,z24]),(0,[z2,z11,z3,z1047,z5,z6])]],
   [[(0,[z2,z11,z3,z5,z6,z1048]),(0,[z8,z2,z38,z16,z3,z5]),(0,[z8,z2,z3,z5,z6,z167]),(0,[z2,z11,z3,z4,z6,z1049]),(0,[z2,z95,z3,z5,z46,z6]),(0,[z2,z11,z394,z5,z220,z6])],[(0,[z2,z72,z3,z150,z5,z73])],[(0,[z2,z11,z3,z201,z5,z6]),(0,[z2,z3,z4,z5,z1050,z6])],[(0,[z1,z2,z42,z3,z31,z6]),(0,[z2,z3,z4,z5,z6,z1051]),(0,[z2,z1052,z11,z3,z5,z6]),(0,[z2,z209,z3,z4,z5,z6])],[(0,[z385,z2,z16,z11,z3,z5]),(0,[z2,z11,z3,z5,z1053,z6]),(0,[z2,z11,z93,z3,z5,z46]),(0,[z0,z11,z196,z3,z4,z6])],[(0,[z2,z11,z3,z4,z1054,z6]),(0,[z2,z3,z134,z90,z4,z5]),(0,[z2,z210,z16,z3,z5,z6]),(0,[z2,z1055,z3,z14,z5,z6]),(0,[z2,z11,z3,z4,z5,z1056])],[],[(0,[z2,z11,z130,z324,z3,z5]),(0,[z1057,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6]),(0,[z2,z16,z1058,z3,z5,z6]),(0,[z48,z2,z335,z11,z3,z5]),(0,[z2,z11,z3,z400,z461,z6])],[(0,[z2,z11,z3,z1059,z5,z6])],[(0,[z2,z3,z4,z5,z1060,z6]),(0,[z2,z119,z359,z4,z5,z6]),(0,[z2,z236,z29,z3,z5,z17]),(0,[z2,z3,z4,z5,z109,z893]),(0,[z2,z1061,z3,z4,z5,z6])],[(0,[z8,z3,z4,z230,z5,z6]),(0,[z520,z2,z11,z111,z5,z6]),(0,[z2,z3,z1062,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z506]),(0,[z2,z3,z1063,z4,z5,z6])],[(0,[z1,z2,z3,z352,z5,z6]),(0,[z2,z16,z11,z3,z5,z367]),(0,[z2,z11,z252,z69,z5,z6])],[(0,[z1,z2,z3,z34,z4,z6]),(0,[z2,z1064,z3,z4,z5,z6]),(0,[z2,z254,z93,z3,z4,z5]),(0,[z2,z1065,z3,z4,z5,z6]),(0,[z467,z2,z11,z42,z3,z6]),(0,[z2,z11,z3,z5,z778,z6]),(0,[z2,z11,z3,z4,z60,z1016])],[(0,[z2,z11,z4,z400,z422,z6])],[(0,[z8,z697,z3,z4,z5,z6]),(0,[z2,z11,z324,z3,z4,z5]),(0,[z308,z2,z16,z11,z3,z5]),(0,[z2,z11,z1066,z3,z46,z6])]],
   [[(0,[z1,z2,z3,z5,z461,z6]),(0,[z8,z2,z3,z361,z5,z6]),(0,[z8,z2,z341,z3,z5,z6]),(0,[z101,z11,z3,z547,z5,z6])],[(0,[z2,z11,z3,z4,z1067,z5]),(0,[z0,z11,z3,z4,z409,z6]),(0,[z2,z16,z11,z684,z3,z5]),(0,[z2,z1068,z3,z5,z46,z6]),(0,[z2,z1069,z11,z4,z5,z6])],[(0,[z385,z2,z3,z4,z5,z512]),(0,[z2,z11,z3,z4,z1070,z6]),(0,[z2,z955,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z1016,z6])],[(0,[z8,z2,z374,z3,z4,z6]),(0,[z8,z2,z3,z4,z60,z41]),(0,[z2,z930,z280,z11,z3,z5]),(0,[z2,z1071,z3,z4,z5,z6]),(0,[z2,z38,z16,z209,z3,z5])],[(0,[z1072,z2,z3,z4,z5,z6]),(0,[z2,z11,z4,z5,z1073,z6]),(0,[z2,z11,z3,z1074,z5,z6]),(0,[z2,z268,z37,z3,z4,z6]),(0,[z2,z16,z11,z3,z5,z105])],[(0,[z8,z2,z3,z929,z5,z6]),(0,[z2,z272,z11,z3,z69,z5]),(0,[z2,z11,z3,z778,z31,z6])],[(0,[z1,z2,z1075,z4,z5,z6]),(0,[z186,z2,z3,z4,z475,z6]),(0,[z1,z2,z4,z5,z422,z6]),(0,[z1,z2,z335,z3,z5,z6]),(0,[z2,z767,z11,z3,z5,z6]),(0,[z2,z11,z259,z4,z5,z6]),(0,[z2,z1076,z3,z4,z5,z6]),(0,[z2,z637,z117,z4,z5,z6]),(0,[z2,z11,z3,z5,z46,z579]),(0,[z2,z1077,z11,z3,z5,z6])],[(0,[z514,z2,z3,z529,z5,z6]),(0,[z2,z11,z3,z1078,z5,z6]),(0,[z2,z11,z69,z258,z5,z6]),(0,[z2,z11,z3,z1079,z5,z6]),(0,[z2,z16,z95,z55,z3,z5])],[(0,[z2,z3,z4,z5,z6,z1080]),(0,[z2,z16,z3,z131,z5,z17]),(0,[z2,z11,z3,z1081,z5,z6]),(0,[z2,z304,z3,z5,z46,z6])],[(0,[z2,z3,z4,z5,z1082,z6]),(0,[z2,z11,z3,z1083,z5,z6]),(0,[z2,z11,z64,z3,z5,z6]),(0,[z2,z11,z3,z5,z46,z206]),(0,[z2,z268,z9,z3,z4,z6]),(0,[z2,z11,z3,z4,z5,z1084])],[(0,[z2,z16,z11,z3,z5,z484]),(0,[z2,z77,z3,z781,z5,z6]),(0,[z2,z319,z3,z4,z5,z17]),(0,[z2,z944,z3,z4,z5,z6]),(0,[z2,z11,z3,z351,z5,z41]),(0,[z2,z11,z3,z351,z5,z105])],[(0,[z2,z29,z3,z4,z5,z631]),(0,[z1,z757,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z73])],[(0,[z2,z250,z11,z5,z46,z6]),(0,[z11,z3,z4,z5,z6,z1085]),(0,[z2,z1086,z3,z4,z5,z6]),(0,[z2,z1087,z16,z11,z3,z6])],[(0,[z2,z11,z3,z90,z5,z46]),(0,[z2,z37,z149,z3,z4,z6]),(0,[z2,z3,z4,z5,z1088,z6]),(0,[z2,z3,z4,z5,z1089,z6])],[(0,[z2,z1090,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z386]),(0,[z2,z11,z3,z416,z5,z46])],[(0,[z2,z16,z12,z3,z5,z6])]],
   [[(0,[z8,z2,z3,z351,z5,z6]),(0,[z2,z236,z11,z3,z5,z6]),(0,[z2,z72,z114,z3,z5,z6]),(0,[z2,z9,z3,z4,z5,z534]),(0,[z2,z35,z114,z3,z5,z6])],[(0,[z2,z757,z3,z4,z5,z6]),(0,[z32,z678,z11,z4,z5,z6]),(0,[z2,z11,z205,z80,z4,z6]),(0,[z2,z222,z117,z5,z46,z6]),(0,[z2,z16,z243,z11,z3,z5]),(0,[z2,z1091,z3,z4,z5,z6])],[(0,[z32,z254,z79,z4,z5,z6])],[(0,[z1,z2,z3,z5,z6,z367]),(0,[z2,z11,z3,z4,z1092,z6])],[(0,[z2,z268,z222,z3,z4,z6])],[(0,[z1,z2,z280,z3,z4,z5]),(0,[z2,z11,z3,z4,z5,z1093]),(0,[z642,z2,z11,z42,z3,z6]),(0,[z2,z11,z324,z3,z741,z5]),(0,[z2,z11,z3,z1094,z5,z6]),(0,[z2,z1095,z3,z5,z46,z6])],[(0,[z2,z11,z1096,z3,z4,z6]),(0,[z2,z11,z3,z1097,z5,z6]),(0,[z61,z2,z11,z3,z4,z400])],[(0,[z2,z11,z3,z4,z1098,z6]),(0,[z2,z16,z11,z374,z3,z6]),(0,[z85,z272,z11,z3,z70,z5]),(0,[z2,z11,z55,z427,z5,z56]),(0,[z2,z3,z4,z5,z19,z1099])],[(0,[z1,z397,z3,z4,z5,z6]),(0,[z1,z2,z3,z147,z5,z6]),(0,[z2,z1100,z3,z4,z5,z6]),(0,[z48,z16,z152,z11,z3,z5]),(0,[z2,z250,z4,z5,z52,z6]),(0,[z2,z16,z95,z3,z5,z6])],[(0,[z690,z2,z38,z11,z4,z5]),(0,[z2,z11,z3,z1101,z4,z5]),(0,[z2,z36,z601,z3,z4,z6])],[(0,[z2,z11,z3,z868,z5,z6]),(0,[z2,z949,z280,z11,z3,z5]),(0,[z85,z11,z3,z733,z5,z6]),(0,[z2,z11,z3,z4,z1102,z6]),(0,[z101,z2,z11,z3,z5,z19]),(0,[z2,z236,z3,z142,z5,z6]),(0,[z2,z11,z3,z5,z332,z53]),(0,[z589,z2,z11,z111,z5,z6])],[],[(0,[z1,z2,z3,z4,z5,z19]),(0,[z8,z2,z3,z4,z863,z6]),(0,[z8,z2,z16,z3,z5,z17]),(0,[z2,z16,z11,z3,z5,z491]),(0,[z2,z1103,z3,z4,z5,z6]),(0,[z2,z1104,z3,z5,z46,z6]),(0,[z2,z23,z3,z4,z105,z363])],[(0,[z1,z2,z3,z14,z5,z6]),(0,[z2,z11,z93,z3,z4,z5])],[],[(0,[z8,z2,z3,z4,z5,z279]),(0,[z2,z16,z11,z3,z360,z5]),(0,[z2,z1105,z11,z3,z4,z5]),(0,[z2,z16,z1106,z3,z5,z6]),(0,[z2,z16,z11,z3,z105,z41])]],
   [[(0,[z385,z8,z2,z16,z3,z5]),(0,[z2,z3,z150,z404,z5,z6]),(0,[z2,z16,z11,z3,z5,z596])],[(0,[z8,z2,z16,z55,z3,z5]),(0,[z2,z11,z3,z4,z1107,z6]),(0,[z2,z11,z3,z5,z46,z73]),(0,[z2,z16,z11,z3,z5,z53]),(0,[z2,z38,z16,z11,z5,z7]),(0,[z2,z16,z3,z5,z363,z6])],[(0,[z2,z38,z11,z4,z5,z752])],[(0,[z2,z11,z3,z4,z1108,z6]),(0,[z2,z11,z3,z1109,z5,z6]),(0,[z2,z11,z3,z5,z1110,z6]),(0,[z2,z16,z977,z3,z5,z6]),(0,[z2,z1111,z3,z4,z5,z6])],[(0,[z1,z555,z3,z4,z5,z6]),(0,[z8,z2,z390,z3,z5,z6]),(0,[z2,z11,z3,z47,z509,z6]),(0,[z2,z16,z11,z3,z5,z604]),(0,[z2,z3,z4,z1112,z5,z6]),(0,[z2,z11,z3,z1113,z5,z6]),(0,[z2,z999,z3,z4,z5,z6])],[(0,[z2,z11,z3,z5,z1114,z6]),(0,[z2,z149,z3,z4,z5,z6]),(0,[z2,z11,z3,z47,z5,z19]),(0,[z2,z787,z16,z11,z3,z6])],[(0,[z2,z3,z4,z5,z6,z1115]),(0,[z2,z813,z11,z3,z5,z6]),(0,[z2,z1116,z11,z3,z5,z6]),(0,[z2,z1022,z11,z4,z5,z6])],[(0,[z2,z11,z3,z400,z46,z6]),(0,[z2,z36,z16,z3,z183,z6]),(0,[z2,z3,z4,z5,z363,z6]),(0,[z2,z11,z3,z4,z778,z6])],[(0,[z2,z11,z890,z3,z4,z6]),(0,[z2,z119,z586,z4,z5,z6]),(0,[z2,z11,z3,z805,z5,z6])],[(0,[z8,z63,z103,z4,z5,z6]),(0,[z2,z1117,z3,z4,z5,z6]),(0,[z2,z16,z9,z3,z5,z109]),(0,[z2,z3,z4,z5,z1099,z6])],[(0,[z1,z2,z1037,z3,z4,z6]),(0,[z2,z1118,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1119,z6])],[(0,[z2,z11,z3,z4,z1120,z6]),(0,[z2,z11,z3,z4,z5,z1121]),(0,[z2,z217,z205,z3,z4,z6]),(0,[z2,z3,z4,z1122,z5,z6]),(0,[z1123,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z742,z6]),(0,[z2,z3,z141,z5,z46,z6]),(0,[z2,z16,z11,z3,z5,z617]),(0,[z2,z11,z1124,z4,z5,z6])],[(0,[z2,z11,z3,z5,z46,z703])],[(0,[z2,z3,z4,z493,z183,z6]),(0,[z2,z11,z3,z1125,z5,z6]),(0,[z2,z78,z3,z5,z332,z6])],[(0,[z1,z2,z3,z5,z46,z6]),(0,[z2,z11,z4,z1126,z5,z6]),(0,[z2,z11,z3,z4,z1127,z6])]],
   [[(0,[z2,z16,z11,z3,z5,z631]),(0,[z1128,z2,z3,z4,z5,z6]),(0,[z1129,z2,z3,z4,z5,z6]),(0,[z2,z11,z324,z4,z33,z5]),(0,[z2,z62,z3,z5,z46,z6]),(0,[z2,z11,z3,z4,z5,z1130]),(0,[z2,z11,z3,z4,z184,z5])],[(0,[z2,z11,z1131,z3,z5,z6]),(0,[z2,z16,z114,z3,z5,z46])],[(0,[z8,z2,z16,z3,z5,z6]),(0,[z1,z2,z16,z3,z5,z46]),(0,[z2,z1132,z11,z3,z5,z6]),(0,[z312,z2,z16,z11,z3,z5]),(0,[z2,z82,z11,z111,z3,z5]),(0,[z2,z38,z11,z4,z5,z7]),(0,[z2,z16,z1061,z3,z5,z6])],[(0,[z2,z1133,z3,z4,z5,z6]),(0,[z2,z114,z3,z4,z5,z6]),(0,[z2,z3,z4,z772,z183,z6]),(0,[z2,z11,z3,z1134,z5,z6])],[(0,[z330,z1,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z265]),(0,[z2,z11,z1135,z3,z5,z6])],[(0,[z2,z11,z55,z3,z14,z5]),(0,[z2,z16,z235,z3,z5,z105]),(0,[z2,z3,z1136,z4,z5,z6])],[(0,[z2,z11,z3,z90,z4,z5]),(0,[z2,z3,z4,z5,z1137,z6]),(0,[z2,z11,z3,z5,z424,z19]),(0,[z2,z16,z1138,z3,z5,z6])],[(0,[z2,z11,z1139,z4,z5,z6])],[(0,[z8,z48,z2,z16,z3,z5]),(0,[z2,z280,z204,z11,z3,z5]),(0,[z2,z3,z4,z5,z53,z17]),(0,[z2,z11,z3,z1140,z5,z6]),(0,[z2,z1141,z3,z4,z5,z6]),(0,[z2,z16,z983,z3,z5,z6])],[(0,[z2,z11,z23,z3,z351,z105])],[(0,[z2,z11,z3,z4,z1142,z6]),(0,[z2,z11,z3,z4,z5,z1143]),(0,[z2,z11,z3,z115,z90,z4]),(0,[z2,z430,z3,z5,z46,z6])],[(0,[z8,z2,z58,z3,z4,z6])],[(0,[z61,z11,z3,z535,z4,z5])],[(0,[z0,z11,z3,z4,z356,z65]),(0,[z2,z3,z4,z400,z52,z6]),(0,[z2,z1144,z3,z4,z5,z6]),(0,[z2,z16,z268,z11,z3,z6]),(0,[z2,z11,z3,z4,z5,z1145]),(0,[z2,z11,z3,z5,z6,z970])],[(0,[z2,z11,z3,z1146,z5,z6]),(0,[z63,z11,z103,z5,z46,z6]),(0,[z2,z11,z3,z88,z5,z109]),(0,[z2,z1147,z11,z3,z4,z6]),(0,[z2,z16,z11,z394,z3,z5])],[(0,[z2,z217,z80,z4,z5,z6]),(0,[z2,z1148,z3,z4,z5,z6]),(0,[z2,z1149,z3,z4,z5,z6])]],
   [[(0,[z8,z228,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z6,z1150])],[(0,[z2,z11,z928,z4,z5,z6]),(0,[z2,z16,z11,z55,z5,z56]),(0,[z2,z11,z3,z5,z970,z41]),(0,[z2,z11,z797,z3,z46,z6])],[(0,[z1,z2,z465,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z643]),(0,[z2,z11,z3,z1151,z4,z6]),(0,[z2,z11,z3,z5,z1152,z6]),(0,[z48,z2,z16,z114,z3,z5]),(0,[z2,z16,z11,z3,z184,z5]),(0,[z2,z11,z743,z5,z46,z6]),(0,[z2,z3,z5,z978,z46,z6]),(0,[z2,z1153,z3,z4,z5,z6])],[(0,[z354,z2,z3,z4,z171,z6]),(0,[z2,z11,z4,z5,z6,z1154]),(0,[z2,z11,z111,z83,z5,z6])],[(0,[z2,z72,z3,z88,z5,z6]),(1,[z2,z3,z4,z772,z6]),(0,[z2,z16,z11,z3,z5,z54]),(0,[z2,z1155,z3,z4,z5,z6])],[(0,[z2,z16,z11,z93,z3,z5]),(0,[z2,z11,z3,z1156,z5,z6]),(0,[z2,z3,z4,z781,z5,z6])],[(0,[z2,z75,z3,z4,z5,z6])],[(0,[z2,z16,z3,z141,z5,z6]),(0,[z511,z2,z16,z11,z3,z5]),(0,[z2,z11,z33,z5,z46,z6]),(0,[z139,z190,z3,z4,z102,z6]),(0,[z2,z11,z3,z4,z5,z1157]),(0,[z2,z16,z11,z3,z5,z41])],[(0,[z1,z2,z55,z4,z5,z56]),(0,[z2,z11,z3,z937,z5,z6]),(0,[z2,z37,z3,z4,z375,z6]),(0,[z2,z1158,z11,z3,z4,z5])],[(0,[z2,z3,z4,z1159,z5,z6]),(0,[z2,z11,z3,z4,z1160,z6])],[(0,[z32,z11,z64,z79,z5,z6]),(0,[z2,z11,z3,z90,z533,z5]),(0,[z2,z16,z11,z1124,z5,z6]),(0,[z2,z11,z3,z4,z5,z727]),(0,[z2,z235,z3,z5,z46,z6])],[(0,[z1,z2,z268,z3,z4,z6]),(0,[z2,z11,z3,z1161,z5,z6]),(0,[z0,z2,z16,z11,z3,z105]),(0,[z2,z95,z3,z4,z5,z17]),(0,[z2,z1162,z3,z4,z5,z6])],[(0,[z2,z273,z3,z4,z5,z6]),(0,[z8,z2,z205,z3,z4,z6]),(0,[z2,z3,z4,z5,z1163,z6]),(0,[z2,z11,z3,z4,z5,z1164]),(0,[z2,z11,z3,z4,z6,z1165]),(0,[z2,z236,z72,z3,z5,z6])],[(0,[z2,z16,z74,z11,z155,z6])],[(0,[z1,z649,z3,z4,z5,z6])],[(0,[z1,z672,z3,z4,z5,z6]),(0,[z2,z1166,z3,z4,z5,z6]),(0,[z2,z11,z259,z83,z5,z6]),(0,[z2,z16,z1167,z3,z5,z6])]],
   [[(0,[z2,z3,z4,z5,z1168,z6]),(0,[z2,z210,z324,z3,z4,z5]),(0,[z2,z16,z11,z3,z5,z424])],[(0,[z48,z1,z2,z16,z3,z5]),(0,[z2,z16,z11,z3,z5,z24]),(0,[z2,z3,z1169,z4,z5,z6]),(0,[z2,z11,z3,z184,z145,z5])],[(0,[z8,z48,z3,z4,z5,z156]),(0,[z2,z11,z1170,z3,z5,z6]),(0,[z2,z11,z3,z4,z5,z1171]),(0,[z2,z16,z11,z205,z3,z6]),(0,[z48,z11,z3,z4,z5,z156]),(0,[z2,z1172,z3,z4,z5,z6]),(0,[z2,z38,z16,z11,z414,z5])],[(0,[z2,z3,z4,z5,z6,z1173]),(0,[z2,z11,z3,z4,z814,z6]),(0,[z2,z12,z3,z5,z46,z6]),(0,[z2,z16,z11,z324,z3,z5])],[(0,[z2,z11,z3,z1174,z5,z6]),(0,[z2,z11,z307,z3,z31,z6])],[(0,[z2,z3,z4,z5,z1175,z6]),(0,[z2,z37,z3,z462,z4,z6]),(0,[z2,z1176,z3,z4,z5,z6])],[(0,[z1,z2,z130,z3,z5,z6]),(0,[z1177,z2,z3,z4,z5,z6]),(0,[z2,z16,z190,z3,z5,z6])],[(0,[z1,z2,z23,z3,z4,z105]),(0,[z2,z36,z3,z4,z475,z6]),(0,[z2,z11,z374,z3,z46,z6]),(0,[z2,z16,z11,z3,z345,z5])],[],[(0,[z571,z1,z3,z4,z5,z6]),(0,[z372,z2,z464,z4,z5,z6]),(0,[z8,z2,z250,z4,z5,z6]),(0,[z522,z2,z74,z11,z4,z6]),(0,[z2,z605,z16,z11,z3,z5]),(0,[z2,z1178,z3,z4,z5,z6])],[(0,[z589,z1,z3,z4,z5,z6]),(0,[z8,z2,z3,z369,z5,z6]),(0,[z2,z11,z3,z5,z1179,z6])],[(0,[z8,z2,z82,z3,z4,z5]),(0,[z2,z11,z3,z4,z5,z1180]),(0,[z2,z210,z4,z33,z5,z6]),(0,[z2,z3,z5,z46,z6,z437]),(0,[z2,z11,z3,z1181,z5,z6]),(0,[z2,z11,z1182,z3,z4,z6]),(0,[z2,z82,z100,z11,z3,z5])],[(0,[z32,z2,z58,z11,z4,z6]),(0,[z2,z16,z11,z3,z5,z727])],[(0,[z2,z3,z1183,z4,z5,z6]),(0,[z2,z11,z3,z1184,z5,z6])],[(0,[z32,z11,z93,z79,z4,z5]),(0,[z2,z11,z1185,z4,z5,z6]),(0,[z2,z1186,z11,z4,z5,z6]),(0,[z2,z319,z11,z3,z5,z46]),(0,[z2,z11,z55,z5,z46,z56]),(0,[z2,z11,z1187,z3,z4,z5])],[(0,[z8,z2,z3,z66,z5,z46])]],
   [[(0,[z2,z449,z16,z11,z3,z5]),(0,[z2,z1188,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z39])],[(0,[z2,z324,z3,z4,z314,z5]),(0,[z2,z16,z114,z3,z5,z253])],[(0,[z1,z2,z16,z3,z5,z253]),(0,[z2,z11,z1189,z3,z5,z6]),(0,[z2,z16,z11,z3,z5,z164])],[(0,[z2,z11,z3,z5,z6,z1190]),(0,[z2,z100,z11,z225,z5,z6]),(0,[z61,z62,z3,z4,z5,z169])],[(0,[z8,z1,z3,z5,z46,z6]),(0,[z2,z3,z4,z5,z1191,z6]),(0,[z2,z11,z3,z1192,z5,z6]),(0,[z48,z16,z11,z3,z5,z156]),(0,[z2,z16,z62,z3,z5,z6]),(0,[z2,z222,z654,z4,z5,z6]),(0,[z2,z74,z11,z4,z751,z6]),(0,[z2,z11,z3,z1193,z5,z6])],[(0,[z1,z2,z3,z361,z5,z6]),(1,[z757,z3,z4,z5,z6]),(0,[z8,z44,z3,z4,z5,z6]),(0,[z2,z4,z5,z52,z422,z6]),(0,[z2,z16,z3,z5,z353,z6]),(0,[z1123,z2,z16,z3,z5,z6]),(0,[z2,z3,z5,z46,z6,z870])],[(0,[z8,z2,z3,z5,z1028,z6]),(0,[z61,z2,z335,z11,z3,z5]),(0,[z61,z11,z3,z14,z5,z169]),(1,[z2,z11,z805,z5,z6]),(0,[z2,z11,z3,z4,z1194,z5]),(0,[z2,z889,z3,z4,z5,z6])],[(0,[z2,z11,z3,z4,z356,z5]),(0,[z2,z16,z876,z11,z3,z5]),(0,[z2,z11,z3,z1195,z5,z6]),(0,[z2,z11,z3,z4,z1196,z6]),(0,[z2,z11,z21,z361,z22,z6]),(0,[z2,z11,z3,z185,z5,z6])],[(0,[z2,z11,z3,z4,z5,z1197]),(0,[z2,z11,z3,z4,z5,z1198]),(0,[z1199,z2,z3,z4,z5,z6])],[(0,[z2,z11,z3,z4,z1200,z6]),(0,[z2,z11,z1201,z3,z4,z6]),(1,[z2,z16,z430,z3,z5])],[(0,[z1129,z2,z16,z3,z5,z6]),(0,[z8,z2,z3,z5,z6,z158]),(0,[z2,z205,z3,z134,z4,z6]),(0,[z2,z465,z11,z201,z5,z6]),(0,[z139,z11,z3,z4,z300,z6]),(0,[z2,z16,z11,z3,z5,z626]),(0,[z2,z38,z11,z5,z167,z7]),(0,[z2,z11,z5,z46,z6,z878])],[(0,[z48,z1,z3,z4,z5,z156]),(0,[z2,z3,z4,z5,z353,z6])],[(0,[z2,z250,z16,z11,z5,z6]),(0,[z2,z11,z4,z5,z751,z6]),(0,[z270,z11,z3,z5,z326,z6]),(0,[z2,z1202,z3,z4,z5,z6])],[(0,[z1203,z2,z3,z4,z5,z6]),(0,[z61,z2,z16,z114,z3,z5]),(1,[z2,z16,z3,z5,z363])],[(0,[z2,z11,z3,z4,z1204,z5]),(0,[z2,z11,z721,z4,z5,z6]),(0,[z2,z335,z11,z3,z5,z6]),(0,[z101,z2,z272,z11,z3,z5]),(0,[z2,z16,z11,z277,z3,z5]),(0,[z2,z16,z11,z430,z3,z5])],[(0,[z8,z2,z3,z516,z5,z6]),(0,[z8,z2,z3,z88,z5,z6]),(0,[z2,z16,z11,z3,z5,z97]),(0,[z139,z3,z4,z102,z396,z6])]],
   [[(0,[z2,z241,z128,z4,z5,z6]),(0,[z2,z11,z1205,z4,z5,z6])],[(0,[z1206,z2,z3,z4,z5,z6]),(0,[z2,z1207,z3,z4,z5,z6])],[(0,[z2,z280,z11,z3,z5,z46])],[(0,[z63,z2,z38,z16,z11,z5]),(0,[z85,z11,z662,z3,z5,z6]),(0,[z2,z217,z259,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z116]),(0,[z2,z36,z3,z4,z544,z6])],[(0,[z536,z2,z3,z4,z447,z6]),(0,[z2,z759,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z53,z46]),(0,[z2,z11,z3,z60,z158,z41])],[(0,[z32,z11,z79,z4,z5,z6]),(0,[z2,z58,z254,z3,z4,z6]),(0,[z2,z16,z95,z3,z5,z109]),(0,[z2,z1208,z3,z4,z5,z6])],[(0,[z1,z282,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z6,z1209]),(0,[z2,z119,z557,z4,z5,z6])],[(0,[z1,z2,z3,z47,z18,z6]),(0,[z8,z2,z3,z533,z5,z6]),(1,[z11,z3,z733,z5,z6]),(0,[z2,z11,z3,z5,z6,z1210])],[(0,[z2,z1211,z3,z4,z5,z6]),(0,[z2,z1055,z3,z4,z5,z6])],[(0,[z8,z233,z3,z4,z5,z6]),(0,[z2,z204,z11,z3,z5,z6]),(0,[z2,z16,z11,z3,z356,z5]),(0,[z2,z11,z3,z4,z5,z1212]),(0,[z2,z11,z3,z1213,z5,z6]),(0,[z2,z16,z11,z3,z1196,z6])],[(0,[z2,z11,z3,z1214,z5,z6]),(0,[z2,z11,z3,z47,z18,z19]),(0,[z2,z16,z95,z3,z5,z53])],[(0,[z2,z3,z1215,z4,z5,z6]),(0,[z2,z11,z259,z69,z5,z6]),(0,[z2,z16,z11,z3,z539,z5])],[(0,[z61,z1,z2,z16,z3,z5]),(0,[z2,z1216,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z1217]),(0,[z2,z1218,z3,z4,z5,z6])],[(0,[z2,z250,z11,z4,z5,z6]),(0,[z2,z584,z3,z4,z5,z17]),(0,[z2,z11,z3,z4,z751,z6])],[(0,[z2,z11,z3,z5,z1219,z6]),(0,[z2,z272,z11,z3,z5,z46]),(0,[z2,z190,z3,z5,z46,z6])],[(0,[z139,z11,z3,z4,z102,z6]),(0,[z2,z11,z3,z1220,z5,z6]),(0,[z2,z11,z3,z4,z5,z1221])]],
   [[(0,[z2,z11,z3,z1222,z5,z6]),(0,[z2,z11,z3,z4,z1223,z6]),(0,[z2,z16,z11,z3,z5,z660]),(0,[z2,z16,z11,z3,z5,z468])],[(0,[z2,z1058,z3,z4,z5,z6]),(0,[z228,z757,z3,z4,z5,z6]),(0,[z2,z1224,z3,z4,z5,z6]),(0,[z2,z3,z150,z781,z5,z6]),(0,[z2,z1225,z11,z3,z5,z6]),(0,[z2,z16,z11,z3,z5,z168])],[(0,[z2,z11,z3,z1226,z4,z6]),(0,[z2,z222,z117,z4,z5,z6]),(0,[z2,z120,z3,z4,z5,z17]),(0,[z2,z11,z3,z1227,z4,z6]),(0,[z2,z38,z11,z390,z5,z7])],[(0,[z2,z16,z1228,z3,z5,z6])],[(0,[z2,z11,z3,z4,z5,z1229]),(0,[z11,z3,z4,z708,z65,z6]),(0,[z2,z11,z3,z5,z6,z1230]),(0,[z2,z74,z4,z353,z155,z6])],[(0,[z313,z1,z3,z4,z5,z6]),(0,[z2,z11,z1231,z4,z5,z6]),(0,[z2,z11,z205,z3,z83,z6]),(0,[z2,z11,z3,z4,z5,z798]),(0,[z2,z16,z11,z3,z5,z177]),(0,[z2,z36,z3,z4,z585,z6]),(0,[z1232,z2,z3,z4,z5,z6])],[(0,[z2,z210,z3,z201,z5,z6]),(0,[z2,z11,z3,z897,z5,z6]),(0,[z2,z11,z3,z1233,z5,z6])],[(0,[z1,z143,z3,z4,z5,z6]),(0,[z2,z38,z11,z414,z4,z5])],[(0,[z2,z1234,z11,z3,z4,z5]),(0,[z2,z16,z273,z3,z5,z6]),(0,[z2,z11,z3,z5,z1235,z6]),(0,[z2,z16,z11,z3,z5,z133]),(0,[z2,z108,z3,z5,z6,z162])],[(0,[z1,z2,z390,z3,z5,z6]),(0,[z2,z11,z4,z5,z1236,z6]),(0,[z2,z11,z42,z3,z419,z6]),(0,[z2,z1167,z3,z4,z5,z6])],[(0,[z2,z241,z790,z4,z5,z6]),(0,[z2,z100,z11,z69,z5,z6])],[(0,[z2,z3,z4,z5,z1237,z6]),(0,[z2,z77,z3,z325,z5,z6]),(0,[z2,z16,z11,z3,z5,z202]),(0,[z2,z1238,z16,z11,z5,z6])],[(0,[z2,z1239,z3,z4,z5,z6]),(0,[z2,z16,z3,z117,z5,z17]),(0,[z2,z11,z3,z5,z1240,z6]),(0,[z598,z152,z11,z3,z5,z6])],[(0,[z2,z11,z3,z1013,z5,z6]),(0,[z8,z2,z324,z3,z4,z5]),(0,[z2,z11,z4,z5,z422,z6]),(0,[z2,z1241,z3,z4,z5,z6]),(0,[z191,z2,z16,z11,z3,z5]),(0,[z2,z29,z3,z5,z46,z17]),(0,[z2,z1228,z3,z4,z5,z6]),(0,[z2,z38,z16,z11,z55,z5])],[(0,[z32,z1,z79,z4,z5,z6]),(0,[z1,z63,z103,z4,z5,z6]),(0,[z0,z11,z130,z3,z65,z6]),(0,[z2,z1242,z3,z4,z5,z6]),(0,[z2,z11,z55,z4,z106,z5])],[(0,[z2,z3,z395,z142,z5,z6]),(0,[z2,z16,z11,z259,z5,z6]),(0,[z2,z11,z3,z4,z1243,z6])]],
   [[(0,[z2,z58,z11,z3,z46,z6]),(0,[z2,z16,z465,z11,z5,z6]),(0,[z2,z11,z3,z1244,z5,z6])],[(0,[z1,z2,z3,z145,z5,z6]),(0,[z2,z11,z93,z3,z927,z5]),(0,[z139,z16,z11,z3,z102,z6]),(0,[z2,z16,z11,z5,z422,z6])],[(0,[z8,z2,z236,z3,z5,z6]),(0,[z2,z11,z3,z4,z5,z73])],[(0,[z2,z11,z3,z4,z400,z6]),(0,[z2,z11,z111,z414,z5,z6]),(0,[z2,z16,z114,z3,z5,z332]),(0,[z2,z16,z11,z3,z5,z57])],[(0,[z8,z61,z2,z16,z3,z5]),(0,[z2,z3,z115,z134,z4,z6]),(0,[z2,z1245,z11,z4,z5,z6]),(0,[z2,z11,z55,z4,z5,z752])],[(0,[z2,z11,z3,z4,z5,z1246]),(0,[z2,z11,z3,z1247,z5,z6]),(0,[z2,z11,z3,z4,z1248,z6]),(0,[z2,z11,z1249,z4,z5,z6]),(0,[z2,z11,z3,z4,z105,z1016])],[(0,[z2,z254,z3,z5,z46,z6]),(0,[z2,z11,z1250,z3,z5,z6]),(0,[z101,z558,z11,z3,z5,z6]),(0,[z0,z2,z11,z3,z4,z356])],[(0,[z2,z11,z1251,z3,z4,z6]),(0,[z8,z565,z3,z4,z5,z6]),(0,[z8,z2,z3,z1083,z5,z6]),(0,[z2,z11,z93,z3,z1252,z5]),(0,[z2,z11,z3,z4,z1253,z6]),(0,[z2,z16,z3,z134,z5,z6]),(0,[z2,z16,z120,z11,z3,z5])],[(0,[z1,z2,z38,z16,z3,z5]),(0,[z1,z2,z3,z5,z6,z167]),(0,[z8,z2,z4,z33,z5,z6]),(0,[z2,z11,z3,z1004,z4,z5]),(0,[z2,z1254,z3,z4,z5,z6]),(0,[z2,z11,z3,z1255,z5,z6])],[],[(0,[z2,z1256,z11,z3,z5,z6]),(0,[z2,z16,z530,z11,z3,z5]),(0,[z11,z3,z733,z70,z5,z6]),(0,[z2,z272,z217,z3,z4,z5]),(0,[z2,z1257,z3,z4,z5,z6]),(0,[z2,z1258,z3,z4,z5,z6])],[(0,[z2,z11,z1259,z4,z5,z6]),(0,[z2,z280,z11,z3,z4,z5]),(0,[z2,z16,z430,z3,z4,z5]),(0,[z2,z16,z11,z417,z3,z5])],[(0,[z2,z11,z3,z4,z1260,z6]),(0,[z85,z2,z11,z205,z3,z6]),(0,[z2,z1238,z11,z4,z5,z6]),(0,[z2,z11,z3,z60,z46,z41])],[(0,[z1,z2,z3,z4,z5,z903]),(0,[z8,z2,z3,z4,z5,z53]),(1,[z2,z11,z3,z778,z6])],[(0,[z2,z11,z80,z90,z4,z5]),(0,[z2,z11,z3,z1261,z5,z6])],[]],
   [[(0,[z1,z2,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z1262,z6]),(0,[z2,z11,z3,z4,z5,z1263]),(0,[z2,z16,z95,z3,z5,z41]),(0,[z2,z16,z95,z3,z5,z105])],[(0,[z1,z139,z3,z4,z102,z6]),(0,[z2,z62,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z71,z6]),(0,[z238,z2,z16,z11,z3,z5])],[(1,[z2,z754,z11,z3,z5]),(0,[z2,z974,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z5,z271]),(0,[z561,z2,z16,z11,z3,z5]),(0,[z2,z11,z21,z4,z22,z6])],[(0,[z8,z2,z80,z4,z5,z6]),(0,[z2,z217,z3,z90,z4,z5]),(0,[z2,z3,z790,z4,z5,z6]),(1,[z2,z3,z781,z5,z6]),(0,[z2,z82,z11,z3,z18,z5]),(0,[z2,z11,z3,z66,z145,z5])],[(0,[z1,z2,z3,z4,z5,z912]),(0,[z63,z11,z4,z5,z94,z6]),(0,[z2,z95,z3,z4,z5,z6]),(0,[z2,z77,z114,z3,z5,z6]),(0,[z2,z74,z75,z4,z155,z6]),(0,[z2,z11,z3,z1264,z5,z6]),(0,[z2,z1265,z3,z4,z5,z6])],[(0,[z2,z255,z3,z5,z46,z6]),(0,[z2,z16,z11,z3,z400,z6]),(0,[z2,z1266,z11,z3,z5,z6]),(0,[z2,z16,z11,z3,z517,z105]),(0,[z2,z16,z11,z859,z5,z6]),(0,[z2,z16,z11,z497,z3,z5])],[(0,[z2,z1267,z11,z4,z5,z6]),(0,[z2,z11,z3,z5,z46,z89])],[(0,[z1203,z2,z16,z3,z5,z6]),(0,[z2,z272,z11,z3,z4,z5]),(0,[z2,z11,z324,z3,z201,z5]),(0,[z2,z3,z1268,z4,z5,z6])],[(0,[z1,z2,z341,z3,z5,z6]),(0,[z2,z1269,z11,z3,z4,z5]),(0,[z2,z268,z3,z4,z183,z6]),(0,[z2,z3,z4,z5,z473,z17]),(0,[z2,z304,z21,z3,z4,z6])],[(0,[z2,z1270,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z1271]),(0,[z2,z38,z16,z114,z3,z5])],[(0,[z2,z11,z3,z1272,z5,z6])],[(0,[z1,z2,z374,z3,z4,z6]),(0,[z1,z2,z3,z4,z60,z41]),(0,[z8,z674,z3,z4,z5,z6]),(0,[z720,z2,z3,z4,z5,z6])],[],[(0,[z2,z11,z3,z4,z1273,z6]),(0,[z2,z11,z3,z1274,z5,z6]),(0,[z2,z1275,z11,z3,z5,z6])],[(0,[z2,z1276,z3,z4,z5,z6]),(0,[z139,z2,z16,z11,z3,z105]),(0,[z2,z1277,z3,z4,z5,z6]),(0,[z2,z16,z11,z3,z1260,z6])],[(0,[z2,z1278,z3,z4,z5,z6]),(0,[z2,z16,z637,z11,z3,z5]),(0,[z2,z11,z69,z805,z5,z6])]],
   [[(0,[z2,z11,z3,z1279,z4,z5]),(0,[z2,z11,z3,z115,z4,z6])],[(0,[z1,z2,z3,z933,z5,z6])],[(0,[z8,z2,z272,z3,z4,z5]),(0,[z2,z1280,z11,z3,z4,z5]),(0,[z2,z273,z3,z4,z71,z6]),(0,[z2,z11,z3,z427,z5,z6]),(0,[z2,z16,z82,z11,z3,z5]),(0,[z2,z1281,z3,z4,z5,z6])],[(0,[z2,z11,z3,z4,z1282,z5]),(0,[z48,z513,z16,z11,z3,z5]),(0,[z2,z11,z3,z18,z6,z57]),(0,[z2,z16,z746,z3,z5,z6])],[(0,[z2,z11,z3,z4,z772,z6]),(0,[z2,z74,z304,z4,z155,z6])],[(0,[z2,z1283,z3,z4,z5,z6]),(0,[z2,z1284,z3,z4,z5,z6]),(0,[z2,z3,z4,z1285,z5,z6]),(0,[z2,z16,z11,z3,z34,z6]),(0,[z2,z16,z11,z3,z5,z534]),(0,[z2,z1068,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z158,z279]),(0,[z2,z16,z11,z3,z5,z363]),(0,[z2,z235,z23,z3,z4,z105])],[(0,[z2,z11,z3,z5,z46,z6]),(0,[z2,z11,z1286,z4,z5,z6]),(0,[z2,z11,z3,z1252,z5,z6]),(0,[z513,z11,z3,z30,z5,z6]),(0,[z2,z1287,z3,z4,z5,z6]),(0,[z2,z11,z3,z71,z461,z6])],[(0,[z2,z1288,z11,z3,z5,z6])],[(0,[z1,z2,z3,z351,z5,z6]),(0,[z2,z3,z134,z5,z46,z6]),(0,[z2,z210,z3,z4,z356,z5]),(0,[z48,z11,z3,z4,z71,z156]),(0,[z2,z11,z111,z805,z5,z6]),(0,[z2,z843,z3,z4,z5,z19])],[(0,[z2,z11,z3,z1046,z5,z6]),(0,[z8,z2,z3,z4,z1120,z6]),(0,[z8,z3,z4,z5,z6,z693]),(0,[z2,z82,z11,z3,z5,z46])],[(0,[z8,z2,z16,z3,z5,z105]),(0,[z32,z204,z11,z79,z5,z6]),(0,[z63,z2,z280,z11,z4,z5]),(0,[z2,z222,z790,z4,z5,z6]),(0,[z2,z1289,z11,z3,z4,z5])],[],[(0,[z410,z2,z3,z325,z5,z6]),(0,[z2,z11,z4,z5,z1290,z6]),(0,[z2,z11,z4,z71,z422,z6]),(0,[z2,z3,z14,z1122,z5,z6]),(0,[z2,z304,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z1291,z6]),(0,[z2,z3,z4,z5,z1292,z6]),(0,[z2,z11,z3,z142,z5,z53]),(0,[z2,z1087,z11,z3,z4,z6])],[(0,[z2,z11,z1293,z4,z5,z6]),(0,[z2,z11,z42,z3,z31,z6]),(0,[z2,z11,z3,z4,z5,z1016])],[(0,[z389,z1,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z184,z5]),(0,[z63,z16,z11,z103,z5,z6]),(0,[z2,z16,z11,z3,z5,z888])],[(0,[z2,z1294,z11,z4,z5,z6])]],
   [[(0,[z1,z2,z82,z3,z4,z5]),(0,[z2,z38,z11,z453,z4,z5]),(0,[z2,z11,z55,z145,z5,z56]),(1,[z2,z11,z3,z5,z727])],[(0,[z2,z11,z3,z4,z1295,z6])],[(0,[z2,z11,z1296,z3,z4,z5]),(0,[z8,z2,z204,z3,z5,z6]),(0,[z11,z721,z79,z4,z5,z6])],[(0,[z8,z2,z3,z201,z5,z6]),(0,[z2,z1297,z3,z4,z5,z6]),(0,[z2,z11,z3,z5,z1298,z6]),(0,[z2,z11,z3,z4,z1299,z5]),(0,[z2,z3,z4,z5,z893,z17]),(0,[z2,z16,z114,z3,z5,z17]),(0,[z2,z16,z11,z3,z5,z162])],[(0,[z1,z16,z143,z3,z5,z6]),(0,[z1,z2,z16,z3,z5,z17]),(0,[z8,z2,z3,z90,z4,z5]),(0,[z2,z3,z4,z5,z6,z1300]),(0,[z2,z11,z3,z4,z105,z346]),(0,[z2,z3,z4,z5,z1301,z6])],[(0,[z2,z449,z82,z11,z3,z5])],[(0,[z2,z11,z3,z874,z5,z6]),(0,[z2,z11,z3,z352,z5,z6]),(0,[z2,z16,z3,z50,z5,z6]),(0,[z2,z16,z3,z5,z52,z6]),(0,[z2,z1302,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z279]),(0,[z2,z11,z3,z34,z4,z6]),(0,[z2,z449,z11,z5,z6,z337])],[(0,[z8,z2,z3,z4,z1142,z6]),(0,[z2,z11,z3,z150,z5,z53]),(0,[z2,z11,z1303,z4,z5,z6]),(0,[z11,z3,z4,z5,z6,z1304]),(0,[z2,z16,z114,z55,z3,z5]),(0,[z2,z1305,z3,z4,z5,z6])],[(0,[z1,z2,z16,z55,z3,z5]),(0,[z2,z16,z254,z3,z5,z6]),(0,[z2,z1095,z3,z4,z5,z6]),(0,[z2,z72,z3,z150,z5,z6]),(0,[z2,z3,z4,z1306,z5,z6])],[(0,[z1,z3,z4,z357,z5,z6]),(0,[z2,z11,z3,z5,z1307,z6]),(0,[z2,z11,z3,z5,z461,z6])],[(0,[z2,z11,z1308,z3,z5,z6]),(0,[z2,z16,z11,z3,z5,z473]),(0,[z2,z11,z1309,z3,z5,z6])],[(0,[z2,z11,z3,z1310,z5,z6]),(0,[z2,z3,z4,z50,z5,z6]),(0,[z2,z3,z4,z5,z52,z6]),(0,[z2,z11,z3,z4,z5,z1311]),(0,[z2,z1312,z11,z3,z5,z6]),(0,[z48,z2,z16,z11,z3,z5]),(0,[z2,z11,z1313,z4,z5,z6]),(0,[z2,z1106,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1314]),(0,[z2,z11,z3,z4,z1016,z41])],[(0,[z2,z16,z11,z3,z533,z5]),(0,[z2,z11,z3,z227,z5,z46])],[(0,[z1,z2,z3,z5,z6,z158]),(0,[z2,z12,z374,z3,z4,z6]),(0,[z2,z11,z3,z4,z1315,z6]),(0,[z2,z11,z55,z4,z5,z56])]],
   [[(0,[z2,z11,z1075,z4,z5,z6]),(0,[z2,z78,z3,z142,z5,z6]),(0,[z2,z1104,z3,z4,z5,z6])],[(0,[z8,z2,z111,z83,z5,z6]),(0,[z8,z3,z87,z4,z5,z6]),(0,[z2,z1316,z3,z4,z5,z6]),(0,[z2,z11,z205,z259,z4,z6]),(0,[z548,z2,z16,z11,z3,z5]),(0,[z2,z1138,z3,z4,z5,z6])],[(0,[z2,z11,z1317,z3,z5,z6]),(0,[z8,z2,z16,z3,z5,z109]),(0,[z2,z11,z64,z93,z3,z5]),(0,[z2,z280,z11,z374,z3,z4]),(0,[z2,z11,z968,z4,z5,z6]),(0,[z2,z11,z259,z90,z4,z5]),(0,[z11,z3,z4,z5,z798,z156]),(0,[z2,z74,z11,z4,z155,z6]),(0,[z2,z16,z209,z3,z5,z6])],[(0,[z2,z100,z11,z805,z5,z6])],[(0,[z1,z2,z3,z516,z5,z6]),(0,[z2,z335,z11,z3,z71,z6]),(0,[z2,z16,z11,z3,z5,z46])],[(0,[z8,z1,z3,z4,z5,z6]),(0,[z2,z16,z58,z11,z3,z6]),(0,[z85,z3,z134,z70,z5,z6]),(0,[z2,z11,z1318,z4,z5,z6]),(0,[z2,z1319,z11,z3,z5,z6]),(0,[z2,z3,z5,z353,z46,z6])],[(0,[z2,z11,z21,z516,z22,z6])],[(0,[z8,z2,z259,z4,z5,z6]),(0,[z32,z11,z79,z369,z5,z6]),(0,[z2,z3,z50,z5,z46,z6]),(0,[z48,z2,z11,z3,z351,z5]),(0,[z1320,z2,z3,z4,z5,z6]),(0,[z311,z2,z95,z3,z5,z6])],[(0,[z1,z223,z3,z4,z5,z6]),(0,[z0,z11,z3,z4,z65,z6])],[(0,[z2,z11,z4,z22,z187,z6]),(0,[z85,z2,z11,z259,z5,z6]),(0,[z2,z11,z205,z3,z69,z6]),(0,[z2,z16,z11,z3,z5,z329]),(0,[z2,z16,z114,z3,z5,z6])],[(0,[z1,z2,z16,z3,z5,z6]),(0,[z8,z2,z64,z3,z5,z6]),(0,[z2,z217,z3,z115,z4,z6]),(0,[z2,z11,z1066,z3,z4,z6])],[(0,[z2,z11,z3,z5,z6,z1321])],[(0,[z32,z280,z11,z79,z4,z5]),(0,[z2,z1322,z3,z4,z5,z6]),(0,[z2,z11,z3,z4,z5,z752])],[(0,[z63,z2,z11,z64,z5,z6]),(0,[z2,z16,z153,z3,z5,z6]),(0,[z2,z11,z3,z1323,z5,z6]),(0,[z86,z2,z11,z3,z4,z60]),(0,[z2,z11,z3,z5,z6,z367]),(0,[z2,z11,z3,z5,z46,z279])],[(0,[z2,z268,z11,z3,z46,z6]),(0,[z2,z16,z11,z628,z3,z5])],[(0,[z1,z2,z3,z4,z5,z984]),(0,[z2,z465,z11,z4,z356,z5]),(0,[z2,z790,z117,z4,z5,z6]),(0,[z2,z1324,z3,z4,z5,z6]),(0,[z2,z1325,z3,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 496) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 496).take 495) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 991).take 429) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1420)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [496, 495, 429] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 146).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 146).take 144).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 290).take 137).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 427).take 85).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [146, 144, 137, 85] = true :=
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

end PEqualNP.Outside.L_meta_84087

theorem PEqualNP.Outside.L_meta_84087 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936921768 * 2 ^ 32 + 3934292096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936921768 * 2 ^ 32 + 3934292096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84087.solve