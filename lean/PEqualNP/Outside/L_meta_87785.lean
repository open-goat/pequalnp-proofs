import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87785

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
  Nat.testBit (3941132968 * 2 ^ 32 + 3936929792) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0041426b6135bc34#64 ++ 0x00041426b6135bc3#64 ++ 0xf3c3c7ffe3fffc7f#64 ++ 0xdf3c3c7ffe3fffc7#64 : BitVec 256),
   (0x251c9918ac8c55d2#64 ++ 0x0251c9918ac8c55d#64 ++ 0xfd3cf918fc8c7ffa#64 ++ 0xffd3cf918fc8c7ff#64 : BitVec 256),
   (0x5a2e2e1d170e8e81#64 ++ 0x05a2e2e1d170e8e8#64 ++ 0xfe3f3e1f1f0f8f83#64 ++ 0x6fe3f3e1f1f0f8f8#64 : BitVec 256),
   (0x8f8037a01bd00b60#64 ++ 0x88f8037a01bd00b6#64 ++ 0xbfc03fe01ff00ffc#64 ++ 0x7bfc03fe01ff00ff#64 : BitVec 256),
   (0x1ff7c0001eeb6000#64 ++ 0x51ff7c0001eeb600#64 ++ 0xdfffc0001ffff00f#64 ++ 0x8dfffc0001ffff00#64 : BitVec 256),
   (0xeffbfdd6c0000000#64 ++ 0x3effbfdd6c000000#64 ++ 0xefffffffe0000000#64 ++ 0x0efffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [14, 8]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0041426b6135bc34 0x00041426b6135bc3 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z1 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z2 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z3 : W := mkw 0x5a22260513028a01 0x05a22260513028a0 0x0203060703038001 0x0020306070303800

def z4 : W := mkw 0x5a2e2c14160a0281 0x05a2e2c14160a028 0x0c3c38001c000380 0x20c3c38001c00038

def z5 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z6 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0xefffffffe0000000 0x0efffffffe000000

def z7 : W := mkw 0x200c1918a40c15d2 0x0200c1918a40c15d 0xfc3c3918fc0c0ff2 0x7fc3c3918fc0c0ff

def z8 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z9 : W := mkw 0x201c8818a40c5492 0x0201c8818a40c549 0x403cc018e00c7002 0x8403cc018e00c700

def z10 : W := mkw 0x0000020901048c00 0x00000020901048c0 0xf203061f030f8c03 0x4f203061f030f8c0

def z11 : W := mkw 0x000c0818040c0480 0x0000c0818040c048 0xfc3c38181c0c0f82 0x6fc3c38181c0c0f8

def z12 : W := mkw 0x6ffbc856c0000000 0x36ffbc856c000000 0xcfffc01fe0000000 0x0cfffc01fe000000

def z13 : W := mkw 0x05d1c00008e16000 0x505d1c00008e1600 0x01c0c00000f0700c 0x801c0c00000f0700

def z14 : W := mkw 0xeffbfdd6c8e16000 0x7effbfdd6c8e1600 0xefffffffe0f0700c 0x8efffffffe0f0700

def z15 : W := mkw 0xdfa237a51bd28b61 0x8dfa237a51bd28b6 0xbfc33fe71ff38ffd 0x7bfc33fe71ff38ff

def z16 : W := mkw 0x8ac166eb7375be34 0x88ac166eb7375be3 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z17 : W := mkw 0x8f80358000000000 0x08f8035800000000 0x0c00380000000000 0x00c0038000000000

def z18 : W := mkw 0x7a2e3f1db70e9fd3 0x07a2e3f1db70e9fd 0xfe3f3f1fff0f8ff3 0x7fe3f3f1fff0f8ff

def z19 : W := mkw 0x200c1918ac8c55d2 0x0200c1918ac8c55d 0x30003918fc8c7ffa 0xf30003918fc8c7ff

def z20 : W := mkw 0x1a2e0818160e0480 0x01a2e0818160e048 0xfe3f38181f0f8f83 0x6fe3f38181f0f8f8

def z21 : W := mkw 0x0000110000000140 0x0000011000000014 0x2000390000000ff0 0x72000390000000ff

def z22 : W := mkw 0xea2a3dd6c0000000 0x2ea2a3dd6c000000 0xee3f3fffe0000000 0x0ee3f3fffe000000

def z23 : W := mkw 0x100402093f8edfd3 0x0100402093f8edfd 0x100000001f8ffffb 0xf100000001f8ffff

def z24 : W := mkw 0x0500110008800140 0x0050011000880014 0xbd0039001c800ff8 0x7bd0039001c800ff

def z25 : W := mkw 0xaf9cbfb8bfdc5ff2 0x8af9cbfb8bfdc5ff 0xfffcfff8fffc7ffe 0xffffcfff8fffc7ff

def z26 : W := mkw 0x8a8026a013500a20 0x88a8026a013500a2 0x02c006e003700004 0x002c006e00370000

def z27 : W := mkw 0xcae364c640000000 0x3cae364c64000000 0x02c306e700000000 0x002c306e70000000

def z28 : W := mkw 0x15f7c0000ceb6000 0x515f7c0000ceb600 0x41ffc00000fff00f 0x841ffc00000fff00

def z29 : W := mkw 0xcfaa3d9400000000 0x0cfaa3d940000000 0xefff3fff00000000 0x0efff3fff0000000

def z30 : W := mkw 0x1ff7c2091fefec00 0x51ff7c2091fefec0 0xffffc61f1ffffc0f 0xcffffc61f1ffffc0

def z31 : W := mkw 0xffffffdfff8edfd3 0x3ffffffdfff8edfd 0xffffffffff8ffffb 0xfffffffffff8ffff

def z32 : W := mkw 0x0041426b7bf5bf74 0x80041426b7bf5bf7 0xf3c3c7ffffffffff 0xff3c3c7fffffffff

def z33 : W := mkw 0x100400001eeb6000 0x4100400001eeb600 0x100000001ffff00f 0x8100000001ffff00

def z34 : W := mkw 0x1ff7c26b7ffffc34 0x51ff7c26b7ffffc3 0xffffc7fffffffc7f 0xdffffc7fffffffc7

def z35 : W := mkw 0x0000026341108824 0x0000002634110882 0x000006e700000000 0x0000006e70000000

def z36 : W := mkw 0x0000020101008800 0x0000002010100880 0x0203060703038001 0x0020306070303800

def z37 : W := mkw 0x0008081800040480 0x0000808180004048 0x2000381800000f80 0x62000381800000f8

def z38 : W := mkw 0x804177eb6135bf74 0x8804177eb6135bf7 0xf3c3ffffe3ffffff 0xff3c3ffffe3fffff

def z39 : W := mkw 0x0041400000212000 0x0004140000021200 0xd3c3c00003fff00f 0x8d3c3c00003fff00

def z40 : W := mkw 0xe0083dd6c0000000 0x2e0083dd6c000000 0x20003fffe0000000 0x020003fffe000000

def z41 : W := mkw 0x251c99108c8841c2 0x0251c99108c8841c 0xdd3cf8001c8c738a 0xadd3cf8001c8c738

def z42 : W := mkw 0x0000002000100020 0x0000000200010002 0x01c001e000f0007c 0x101c001e000f0007

def z43 : W := mkw 0xfffffdd6d60a0281 0x3fffffdd6d60a028 0xeffffffffc000380 0x2effffffffc00038

def z44 : W := mkw 0x0041404b6025b414 0x00041404b6025b41 0x4003c01fe00ff003 0x84003c01fe00ff00

def z45 : W := mkw 0x8f8035801ac00340 0x88f8035801ac0034 0x0c0038001c000380 0x20c0038001c00038

def z46 : W := mkw 0x00040008240c5492 0x000040008240c549 0x00000000000c7002 0x800000000000c700

def z47 : W := mkw 0x8f8035801ac00340 0x88f8035801ac0034 0xafc03fe01c000380 0x2afc03fe01c00038

def z48 : W := mkw 0x703e881da40ed493 0x0703e881da40ed49 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z49 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0x423f061f030f8003 0x0423f061f030f800

def z50 : W := mkw 0xcfe377e65bd00b60 0xbcfe377e65bd00b6 0xbfc33fe71ff00ffc 0x7bfc33fe71ff00ff

def z51 : W := mkw 0xe5fbd9d6c0000000 0x3e5fbd9d6c000000 0x41ffc1ffe0000000 0x041ffc1ffe000000

def z52 : W := mkw 0x60080856c0000000 0x260080856c000000 0x0000001fe0000000 0x00000001fe000000

def z53 : W := mkw 0x0041426b6135bc34 0x00041426b6135bc3 0x42c3c6ffe37ff007 0x842c3c6ffe37ff00

def z54 : W := mkw 0x2551d162e8b17176 0x02551d162e8b1717 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z55 : W := mkw 0x8580118008c00140 0x88580118008c0014 0x0000000000000000 0x0000000000000000

def z56 : W := mkw 0x9ff7f5801eeb6340 0xd9ff7f5801eeb634 0xdffff8001ffff38f 0xadffff8001ffff38

def z57 : W := mkw 0x000400082c8c55d2 0x0000400082c8c55d 0xf100c118fc8c7ffa 0xff100c118fc8c7ff

def z58 : W := mkw 0x2510910080000000 0x0251091008000000 0x0100c100e0000000 0x00100c100e000000

def z59 : W := mkw 0x1a2600001eeb6000 0x41a2600001eeb600 0xde3f00001ffff00f 0x8de3f00001ffff00

def z60 : W := mkw 0x0555c0000ca96000 0x00555c0000ca9600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z61 : W := mkw 0x255ddb7bedbdfdf6 0x0255ddb7bedbdfdf 0xffffffffffffffff 0xffffffffffffffff

def z62 : W := mkw 0xfffffffff73fbeb5 0x3fffffffff73fbeb 0xffffffffffffffff 0xffffffffffffffff

def z63 : W := mkw 0x858011a008d00160 0x8858011a008d0016 0xbdc039e01cf00ffc 0x7bdc039e01cf00ff

def z64 : W := mkw 0x1ff7d1001eeb6140 0x51ff7d1001eeb614 0xfffff9001fffffff 0xffffff9001ffffff

def z65 : W := mkw 0x8f80358000000000 0x08f8035800000000 0xafc03fe000000000 0x0afc03fe00000000

def z66 : W := mkw 0xeffbfff6dbd00b60 0xbeffbfff6dbd00b6 0xfffffffffff00ffc 0x7fffffffffff00ff

def z67 : W := mkw 0x0000026b61149c34 0x00000026b61149c3 0x200007ffe0000c70 0x5200007ffe0000c7

def z68 : W := mkw 0x8fc177eb7bf5bf74 0x88fc177eb7bf5bf7 0xffc3ffffffffffff 0xfffc3fffffffffff

def z69 : W := mkw 0xe518bdd6c0000000 0x2e518bdd6c000000 0xed3cffffe0000000 0x0ed3cffffe000000

def z70 : W := mkw 0x0041426b6135bc34 0x00041426b6135bc3 0x12c306e703fffc7f 0xd12c306e703fffc7

def z71 : W := mkw 0x3fffd9109eeb6000 0x53fffd9109eeb600 0xfffff918fffff00f 0x8fffff918fffff00

def z72 : W := mkw 0xcae366e653500a20 0xbcae366e653500a2 0x02c306e703700004 0x002c306e70370000

def z73 : W := mkw 0x0000000000000000 0x0000000000000000 0x93c0000003f0000c 0x093c0000003f0000

def z74 : W := mkw 0x502e0814040a0081 0x0502e0814040a008 0x003c000000000000 0x0003c00000000000

def z75 : W := mkw 0x5a2e2e14170a0a81 0x05a2e2e14170a0a8 0xbe3c3e001f000f80 0x6be3c3e001f000f8

def z76 : W := mkw 0x000002292135bc34 0x0000002292135bc3 0x1000000003fffc7f 0xd1000000003fffc7

def z77 : W := mkw 0xeffbffffe135bc34 0x3effbffffe135bc3 0xffffffffe3fffc7f 0xdffffffffe3fffc7

def z78 : W := mkw 0x0fc1426b7bf5bc34 0x00fc1426b7bf5bc3 0xffc3c7fffffffc7f 0xdffc3c7fffffffc7

def z79 : W := mkw 0x5a2e081d160e8481 0x05a2e081d160e848 0xde3f001f1f0f8003 0x0de3f001f1f0f800

def z80 : W := mkw 0x4a22240400000000 0x04a2224040000000 0x0203060700000000 0x0020306070000000

def z81 : W := mkw 0x502e081d040e8481 0x0502e081d040e848 0x403f001f000f8003 0x0403f001f000f800

def z82 : W := mkw 0xefbabdd6c0000000 0x3efbabdd6c000000 0x2c3c3fffe0000000 0x02c3c3fffe000000

def z83 : W := mkw 0x104540001eeb6000 0x4104540001eeb600 0xd3c3c0001ffff00f 0x8d3c3c0001ffff00

def z84 : W := mkw 0x2ffbd91080000000 0x12ffbd9108000000 0xeffff918e0000000 0x0effff918e000000

def z85 : W := mkw 0x9fa637a01fda0b60 0x89fa637a01fda0b6 0xffff3fe01fff8fff 0x7ffff3fe01fff8ff

def z86 : W := mkw 0x2f1cbf18bf8c5fd2 0x02f1cbf18bf8c5fd 0xff3cff18ff8c7ffa 0xfff3cff18ff8c7ff

def z87 : W := mkw 0x0f8000001ac00000 0x00f8000001ac0000 0x0c0000001c000000 0x00c0000001c00000

def z88 : W := mkw 0x0000002020313034 0x0000000202031303 0x0000000000f0707c 0x90000000000f0707

def z89 : W := mkw 0xeffbfddfe025b414 0x3effbfddfe025b41 0xefffffffe00ff003 0x8efffffffe00ff00

def z90 : W := mkw 0x1af7c000166b6000 0x51af7c000166b600 0x42ffc000037ff007 0x842ffc000037ff00

def z91 : W := mkw 0x2518991088800140 0x0251899108880014 0xfd3cf918fc800ff8 0x7fd3cf918fc800ff

def z92 : W := mkw 0x5a6f6e7f773fbeb5 0x05a6f6e7f773fbeb 0xffffffffffffffff 0xffffffffffffffff

def z93 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0x4c3fc0001c0ff003 0x84c3fc0001c0ff00

def z94 : W := mkw 0x1077c26b653ffc34 0x51077c26b653ffc3 0xf3ffc7ffe3fffc7f 0xdf3ffc7ffe3fffc7

def z95 : W := mkw 0x7f3ebf1dbf8edfd3 0x07f3ebf1dbf8edfd 0xff3fff1fff8ffffb 0xfff3fff1fff8ffff

def z96 : W := mkw 0x0000000820041410 0x0000000082004141 0xf100c118e08c7c7a 0xdf100c118e08c7c7

def z97 : W := mkw 0x850037a009900b60 0x8850037a009900b6 0xbd003fe01c800ff8 0x7bd003fe01c800ff

def z98 : W := mkw 0x1045426b773fbeb5 0x01045426b773fbeb 0xf3c3c7ffffffffff 0xff3c3c7fffffffff

def z99 : W := mkw 0x0ae3400000000000 0x10ae340000000000 0x02c3000000000000 0x002c300000000000

def z100 : W := mkw 0xfffbfdd6d2632000 0x7fffbfdd6d263200 0xefffffffe3738005 0x0efffffffe373800

def z101 : W := mkw 0xdaae2ebd175e8ea1 0x8daae2ebd175e8ea 0xfeff3eff1f7f8f87 0x6feff3eff1f7f8f8

def z102 : W := mkw 0x7fffc856deeb6000 0x77fffc856deeb600 0xdfffc01ffffff00f 0x8dfffc01ffffff00

def z103 : W := mkw 0x0041404240000000 0x0004140424000000 0xe3c3c7ffe0000000 0x0e3c3c7ffe000000

def z104 : W := mkw 0x10040000042b6000 0x410040000042b600 0x00000000000ff003 0x800000000000ff00

def z105 : W := mkw 0xa5d9d9d2c0000000 0x3a5d9d9d2c000000 0xedfcf9f8e0000000 0x0edfcf9f8e000000

def z106 : W := mkw 0x8f8035a008d00160 0x88f8035a008d0016 0xafc03fe000f0007c 0x1afc03fe000f0007

def z107 : W := mkw 0xa5ddd9daec8c55d2 0x3a5ddd9daec8c55d 0xfdfcf9f8fc8c7ffa 0xffdfcf9f8fc8c7ff

def z108 : W := mkw 0x050411082c8c55d2 0x0050411082c8c55d 0xbd0039001c8c7ffa 0xfbd0039001c8c7ff

def z109 : W := mkw 0x1077c000042b6000 0x51077c000042b600 0x403fc000000ff003 0x8403fc000000ff00

def z110 : W := mkw 0x1ae3400012632000 0x51ae340001263200 0x02c3000003738005 0x002c300000373800

def z111 : W := mkw 0x201c9918a40c55d2 0x0201c9918a40c55d 0x603cf918e00c7ff2 0xf603cf918e00c7ff

def z112 : W := mkw 0x051491000c884140 0x0051491000c88414 0xfd3cf9001c8c7ffa 0xffd3cf9001c8c7ff

def z113 : W := mkw 0x0a00260013000a00 0x00a00260013000a0 0xbe003e001f000f80 0x6be003e001f000f8

def z114 : W := mkw 0x8f94b7a01fd84b60 0x88f94b7a01fd84b6 0xfffcffe01ffc7ffe 0xffffcffe01ffc7ff

def z115 : W := mkw 0x800037a001100b60 0x8800037a001100b6 0x20003fe000000ff0 0x720003fe000000ff

def z116 : W := mkw 0x9ff7f7a01ffb6b60 0xd9ff7f7a01ffb6b6 0xffffffe01fffffff 0xfffffffe01ffffff

def z117 : W := mkw 0xdfae3fbd1fde8fe1 0x8dfae3fbd1fde8fe 0xffff3fff1fff8fff 0x7ffff3fff1fff8ff

def z118 : W := mkw 0x0ff3c00008e16000 0x50ff3c00008e1600 0xcfffc00000f0700c 0x8cfffc00000f0700

def z119 : W := mkw 0x000002201bd00b60 0x8000002201bd00b6 0xb3c007e01ff00ffc 0x7b3c007e01ff00ff

def z120 : W := mkw 0x0041422001312820 0x0004142200131282 0xf3c3c7e003fffc7f 0xdf3c3c7e003fffc7

def z121 : W := mkw 0xaf98bd9080000000 0x0af98bd908000000 0xeffcfff8e0000000 0x0effcfff8e000000

def z122 : W := mkw 0xdfae3d941eca03c1 0x8dfae3d941eca03c 0x0c3c38001c000380 0x20c3c38001c00038

def z123 : W := mkw 0xaf9cbd98ac8c55d2 0x0af9cbd98ac8c55d 0xfffcfff8fc8c7ffa 0xffffcfff8fc8c7ff

def z124 : W := mkw 0xeffbfff6c1100820 0x3effbfff6c110082 0xffffffffe3f00c7c 0x5ffffffffe3f00c7

def z125 : W := mkw 0x1000000012632000 0x4100000001263200 0x0000000003738005 0x0000000000373800

def z126 : W := mkw 0x100402291fde8fe1 0x8100402291fde8fe 0x100000001fff8fff 0x7100000001fff8ff

def z127 : W := mkw 0x0041400000212000 0x0004140000021200 0x01c0c00000f0700c 0x801c0c00000f0700

def z128 : W := mkw 0x25109108a8845552 0x025109108a884555 0xf100c118e08c7c7a 0xdf100c118e08c7c7

def z129 : W := mkw 0xfffffdd6deeb6000 0x7fffffdd6deeb600 0xfffffffffffff00f 0x8fffffffffffff00

def z130 : W := mkw 0xeffffddeec8c55d2 0x3effffddeec8c55d 0xfffffffffc8c7ffa 0xffffffffffc8c7ff

def z131 : W := mkw 0x858011a008d00160 0x8858011a008d0016 0x01c001e000f0007c 0x101c001e000f0007

def z132 : W := mkw 0x25109100a8805152 0x025109100a880515 0xbd00f900fc807ff8 0xfbd00f900fc807ff

def z133 : W := mkw 0x402a081400000000 0x0402a08140000000 0x403f001f00000000 0x0403f001f0000000

def z134 : W := mkw 0x4a2a2e1413000a00 0x04a2a2e1413000a0 0xfe3f3e1f1f000f80 0x6fe3f3e1f1f000f8

def z135 : W := mkw 0x4a6b6c5640000000 0x04a6b6c564000000 0xefffffffe0000000 0x0efffffffe000000

def z136 : W := mkw 0x0000000000000000 0x0000000000000000 0xd2030000030f8003 0x0d2030000030f800

def z137 : W := mkw 0x8f8037eb7bd49f74 0x88f8037eb7bd49f7 0xbfc03ffffff00ffc 0x7bfc03ffffff00ff

def z138 : W := mkw 0x5a6366675333aa25 0x05a6366675333aa2 0x02c306e703738005 0x002c306e70373800

def z139 : W := mkw 0x0000022001100820 0x0000002200110082 0xb3c007e003f00c7c 0x5b3c007e003f00c7

def z140 : W := mkw 0x1ff7c0425eeb6000 0x51ff7c0425eeb600 0xffffc7fffffff00f 0x8ffffc7fffffff00

def z141 : W := mkw 0xe07bfdd6c0000000 0x3e07bfdd6c000000 0x603fffffe0000000 0x0603fffffe000000

def z142 : W := mkw 0x0041426b61149c34 0x00041426b61149c3 0xe3c3c7ffe0000c70 0x5e3c3c7ffe0000c7

def z143 : W := mkw 0xafd1f7e2dbd00b60 0xbafd1f7e2dbd00b6 0xbfc0ffe0fff00ffc 0x7bfc0ffe0fff00ff

def z144 : W := mkw 0x0000022001100820 0x0000002200110082 0x1000000003f00c7c 0x51000000003f00c7

def z145 : W := mkw 0x0f8000001ac00000 0x00f8000001ac0000 0x9fc000001ff0000c 0x09fc000001ff0000

def z146 : W := mkw 0x100402293ffffc34 0x4100402293ffffc3 0x100000001ffffc7f 0xd100000001ffffc7

def z147 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0x03c007e003f0007c 0x103c007e003f0007

def z148 : W := mkw 0x0ff7c0000c884000 0x10ff7c0000c88400 0xdfffc0001c8c700a 0x8dfffc0001c8c700

def z149 : W := mkw 0x0000006260101034 0x0000000626010103 0x000001e0e0000070 0x1000001e0e000007

def z150 : W := mkw 0xfffffdd6deca4000 0x7fffffdd6deca400 0xeffffffffc000000 0x0effffffffc00000

def z151 : W := mkw 0x0500132009900960 0x0050013200990096 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z152 : W := mkw 0x506f485f642fb495 0x0506f485f642fb49 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z153 : W := mkw 0x10040209170e8e81 0x010040209170e8e8 0x100000001f0f8f83 0x6100000001f0f8f8

def z154 : W := mkw 0x051480000c884000 0x0051480000c88400 0xdd3cc0001c8c700a 0x8dd3cc0001c8c700

def z155 : W := mkw 0x1077c0001eeb6000 0x51077c0001eeb600 0x503fc0001ffff00f 0x8503fc0001ffff00

def z156 : W := mkw 0x1fb680001eca4000 0x51fb680001eca400 0x0c3c00001c000000 0x00c3c00001c00000

def z157 : W := mkw 0x25109100a8805152 0x025109100a880515 0x0100c100e0807078 0x90100c100e080707

def z158 : W := mkw 0xdff7e4c65eeb6000 0x7dff7e4c65eeb600 0xdfffc6e71ffff00f 0x8dfffc6e71ffff00

def z159 : W := mkw 0x201c881084084082 0x0201c88108408408 0x003c000000000000 0x0003c00000000000

def z160 : W := mkw 0xa5d1d1c2c0000000 0x3a5d1d1c2c000000 0xe3c3c7ffe0000000 0x0e3c3c7ffe000000

def z161 : W := mkw 0x5a2e2c1d160e8681 0x05a2e2c1d160e868 0x4c3f381f1c0f8383 0x24c3f381f1c0f838

def z162 : W := mkw 0x1fb680001eeb6000 0x51fb680001eeb600 0x1c3c00001ffff00f 0x81c3c00001ffff00

def z163 : W := mkw 0x1a262600170a0a00 0x01a262600170a0a0 0xfe3f3e001f0f8f83 0x6fe3f3e001f0f8f8

def z164 : W := mkw 0x004142634131a824 0x0004142634131a82 0xe3c3c7ffe3738005 0x0e3c3c7ffe373800

def z165 : W := mkw 0x0041426261313834 0x0004142626131383 0xb3c0c7e0e3f07c7c 0xdb3c0c7e0e3f07c7

def z166 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0x2c003fe01c000ff0 0x72c003fe01c000ff

def z167 : W := mkw 0x3fbe9918bece55d2 0x53fbe9918bece55d 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z168 : W := mkw 0x251c9910ac8851d2 0x0251c9910ac8851d 0x0d3cf900fc8073f8 0xb0d3cf900fc8073f

def z169 : W := mkw 0x251c9b39adbdfdf6 0x0251c9b39adbdfdf 0xfd3cf918ffffffff 0xffd3cf918fffffff

def z170 : W := mkw 0x0f8002201bd00b60 0x80f8002201bd00b6 0x9fc000001ff00ffc 0x79fc000001ff00ff

def z171 : W := mkw 0x000c0818040c0480 0x0000c0818040c048 0x403c0018000c0002 0x0403c0018000c000

def z172 : W := mkw 0x1ff7c0083eef75d2 0x51ff7c0083eef75d 0xdfffc0001fffffff 0xfdfffc0001ffffff

def z173 : W := mkw 0xcff3e4c640000000 0x3cff3e4c64000000 0xcfffc6e700000000 0x0cfffc6e70000000

def z174 : W := mkw 0x000400082c8c55d2 0x0000400082c8c55d 0x100000001c8c7ffa 0xf100000001c8c7ff

def z175 : W := mkw 0x004142634131a824 0x0004142634131a82 0xb3c307e703f38c7d 0x5b3c307e703f38c7

def z176 : W := mkw 0x000002292135bc34 0x0000002292135bc3 0xf100c118e3fffc7f 0xdf100c118e3fffc7

def z177 : W := mkw 0x20081918a00415d2 0x020081918a00415d 0x20003918e0000ff0 0x720003918e0000ff

def z178 : W := mkw 0x000002201bd00b60 0x8000002201bd00b6 0x100000001ff00ffc 0x7100000001ff00ff

def z179 : W := mkw 0x607bc856c0000000 0x3607bc856c000000 0x403fc01fe0000000 0x0403fc01fe000000

def z180 : W := mkw 0x9fe377a01bf32b60 0xd9fe377a01bf32b6 0xbfc33fe01ff38ffd 0x7bfc33fe01ff38ff

def z181 : W := mkw 0xffbebd94960a0281 0x3ffbebd94960a028 0x0c3c38001c000380 0x20c3c38001c00038

def z182 : W := mkw 0x0000260001000a00 0x00000260001000a0 0x20003e0000000f80 0x620003e0000000f8

def z183 : W := mkw 0xeafbecd6c0000000 0x3eafbecd6c000000 0x42ffc6ffe0000000 0x042ffc6ffe000000

def z184 : W := mkw 0x000000001ac00340 0x8000000001ac0034 0x000000001c000380 0x2000000001c00038

def z185 : W := mkw 0xefbebd9cac8c55d2 0x3efbebd9cac8c55d 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z186 : W := mkw 0x1ae3426b7377bc34 0x51ae3426b7377bc3 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z187 : W := mkw 0x0041400000212000 0x0004140000021200 0x4003c000000ff003 0x84003c000000ff00

def z188 : W := mkw 0x0fb2800000000000 0x10fb280000000000 0x0c3c000000000000 0x00c3c00000000000

def z189 : W := mkw 0xefbabd9480000000 0x3efbabd948000000 0x0c3c380000000000 0x00c3c38000000000

def z190 : W := mkw 0x5fffc81d1eefe481 0x55fffc81d1eefe48 0xdfffc01f1ffff00f 0x8dfffc01f1ffff00

def z191 : W := mkw 0x0041404240000000 0x0004140424000000 0x01c0c1e0e0000000 0x001c0c1e0e000000

def z192 : W := mkw 0x9ae366a013732a20 0xd9ae366a013732a2 0x02c306e003738005 0x002c306e00373800

def z193 : W := mkw 0x5a2e2c14160a0281 0x05a2e2c14160a028 0xde3f38001f0f8383 0x2de3f38001f0f838

def z194 : W := mkw 0x5a2e2e1d370e9e91 0x05a2e2e1d370e9e9 0xff3fff1fff8ffffb 0xfff3fff1fff8ffff

def z195 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0x0eff3ee700000000 0x00eff3ee70000000

def z196 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0x4c3cf818fc0c7382 0xa4c3cf818fc0c738

def z197 : W := mkw 0x0014800004084000 0x0001480000408400 0x403cc000000c7002 0x8403cc000000c700

def z198 : W := mkw 0x657fd95eec8c55d2 0x3657fd95eec8c55d 0xfd3ff91ffc8c7ffa 0xffd3ff91ffc8c7ff

def z199 : W := mkw 0x000400000c8841c2 0x0000400000c8841c 0x000000001c000380 0x2000000001c00038

def z200 : W := mkw 0x2008191080000000 0x0200819108000000 0x20003918e0000000 0x020003918e000000

def z201 : W := mkw 0x5fbeac141eca4281 0x55fbeac141eca428 0x0c3c38001c000380 0x20c3c38001c00038

def z202 : W := mkw 0xaff3d1c2c0000000 0x3aff3d1c2c000000 0xcfffc1e0e0000000 0x0cfffc1e0e000000

def z203 : W := mkw 0x1a67426b773fbc34 0x01a67426b773fbc3 0xffffc7fffffffc7f 0xdffffc7fffffffc7

def z204 : W := mkw 0x8fd1f7a01bf16b60 0xd8fd1f7a01bf16b6 0xbfc0ffe01ff07ffc 0xfbfc0ffe01ff07ff

def z205 : W := mkw 0x607bc856c0000000 0x3607bc856c000000 0xe3ffc7ffe0000000 0x0e3ffc7ffe000000

def z206 : W := mkw 0x2518991080000000 0x0251899108000000 0xed3cf918e0000000 0x0ed3cf918e000000

def z207 : W := mkw 0xeffbfdd6c0212000 0x3effbfdd6c021200 0xffffffffe3fff00f 0x8ffffffffe3fff00

def z208 : W := mkw 0x0041406260313034 0x0004140626031303 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z209 : W := mkw 0x0000000000000000 0x0000000000000000 0xa3c007e000000000 0x0a3c007e00000000

def z210 : W := mkw 0x000402283fdc5ff2 0x8000402283fdc5ff 0x100000001ffc7ffe 0xf100000001ffc7ff

def z211 : W := mkw 0x1ff7c2091fefee81 0x51ff7c2091fefee8 0xdfffc0001fffff8f 0xedfffc0001fffff8

def z212 : W := mkw 0x0041404260213014 0x0004140426021301 0x0000c000e0007000 0x80000c000e000700

def z213 : W := mkw 0xefbabfb49bd00b60 0xbefbabfb49bd00b6 0xbffc3fe01ff00ffc 0x7bffc3fe01ff00ff

def z214 : W := mkw 0x15d5c0001eeb6000 0x515d5c0001eeb600 0x11c0c0001ffff00f 0x811c0c0001ffff00

def z215 : W := mkw 0x0500110008800140 0x0050011000880014 0x0c0038001c000380 0x20c0038001c00038

def z216 : W := mkw 0xe0083fffe1149c34 0x2e0083fffe1149c3 0x20003fffe0000c70 0x520003fffe0000c7

def z217 : W := mkw 0x5a2e2c14160a0000 0x05a2e2c14160a000 0xfe3f3e1f1f0f8003 0x0fe3f3e1f1f0f800

def z218 : W := mkw 0xe51cbddeec8c55d2 0x2e51cbddeec8c55d 0xfd3cfffffc8c7ffa 0xffd3cfffffc8c7ff

def z219 : W := mkw 0x251c99108c8841c2 0x0251c99108c8841c 0x0c3c38001c000380 0x20c3c38001c00038

def z220 : W := mkw 0x8f8037a91bd48f60 0x88f8037a91bd48f6 0xffc33fff1fff8fff 0x7ffc33fff1fff8ff

def z221 : W := mkw 0x80c140c240000000 0x380c140c24000000 0x00c000e000000000 0x000c000e00000000

def z222 : W := mkw 0x1fe340001ae32000 0x51fe340001ae3200 0x9fc300001ff3800d 0x09fc300001ff3800

def z223 : W := mkw 0x151480001eeb6000 0x4151480001eeb600 0xdd3cc0001ffff00f 0x8dd3cc0001ffff00

def z224 : W := mkw 0x8a80248012400200 0x88a8024801240020 0x0000000000000000 0x0000000000000000

def z225 : W := mkw 0x004140434021a004 0x0004140434021a00 0x0003000700038001 0x0000300070003800

def z226 : W := mkw 0x607bc85fe025b414 0x3607bc85fe025b41 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z227 : W := mkw 0x10040209170e8e81 0x010040209170e8e8 0xf203061f1f0f8f83 0x6f203061f1f0f8f8

def z228 : W := mkw 0x100400083eef75d2 0x4100400083eef75d 0x100000001fffffff 0xf100000001ffffff

def z229 : W := mkw 0x1fb680001eca4000 0x51fb680001eca400 0xdd3cc0001c8c700a 0x8dd3cc0001c8c700

def z230 : W := mkw 0x000c0818240c1490 0x0000c0818240c149 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z231 : W := mkw 0x004d4a7b653dbcb4 0x0004d4a7b653dbcb 0xffffffffffffffff 0xffffffffffffffff

def z232 : W := mkw 0x4a6b6e7f6135bc34 0x04a6b6e7f6135bc3 0xffffffffe3fffc7f 0xdffffffffe3fffc7

def z233 : W := mkw 0xeffffdd6cc8841c2 0x3effffdd6cc8841c 0xeffffffffc000380 0x2effffffffc00038

def z234 : W := mkw 0x1fffc8181eef6480 0x51fffc8181eef648 0xfffff8181fffff8f 0xefffff8181fffff8

def z235 : W := mkw 0x2559d952c0000000 0x02559d952c000000 0xefffffffe0000000 0x0efffffffe000000

def z236 : W := mkw 0x0041406260313034 0x0004140626031303 0xd3c3c1e0e3fff07f 0x9d3c3c1e0e3fff07

def z237 : W := mkw 0x0008081000000000 0x0000808100000000 0xec3c381800000000 0x0ec3c38180000000

def z238 : W := mkw 0x5a26260d170e8e81 0x05a26260d170e8e8 0x120306071f0f8f83 0x6120306071f0f8f8

def z239 : W := mkw 0x0045426b6dbdfdf6 0x00045426b6dbdfdf 0xf3c3c7ffffffffff 0xff3c3c7fffffffff

def z240 : W := mkw 0x5a2e2e7f771e9eb5 0x05a2e2e7f771e9eb 0xfe3f3fffff0f8ff3 0x7fe3f3fffff0f8ff

def z241 : W := mkw 0x7f3ebd149e8a43c3 0x07f3ebd149e8a43c 0x0c3c38001c000380 0x20c3c38001c00038

def z242 : W := mkw 0xa5d1d1c2c0000000 0x3a5d1d1c2c000000 0x01c0c1e0e0000000 0x001c0c1e0e000000

def z243 : W := mkw 0xeffffdd6cc884000 0x3effffdd6cc88400 0xfffffffffc8c700a 0x8fffffffffc8c700

def z244 : W := mkw 0x808000a000500020 0x8808000a00050002 0x00c000e000700004 0x000c000e00070000

def z245 : W := mkw 0xa5d1d1e2c8d00160 0xba5d1d1e2c8d0016 0x01c0c1e0e0f0007c 0x101c0c1e0e0f0007

def z246 : W := mkw 0xeffbfff7c131a824 0x3effbfff7c131a82 0xefffffffe3738005 0x0efffffffe373800

def z247 : W := mkw 0x9ff7d1a01efb6160 0xd9ff7d1a01efb616 0xdfffc1e01ffff07f 0x9dfffc1e01ffff07

def z248 : W := mkw 0x8580118000000000 0x0858011800000000 0x01c001e000000000 0x001c001e00000000

def z249 : W := mkw 0x251c9b19ad8cddd2 0x0251c9b19ad8cddd 0xff3fff1fff8ffffb 0xfff3fff1fff8ffff

def z250 : W := mkw 0x357fd918acaf75d2 0x5357fd918acaf75d 0xfd3ff918fc8ffffb 0xffd3ff918fc8ffff

def z251 : W := mkw 0x2018881080000000 0x0201888108000000 0x403cc018e0000000 0x0403cc018e000000

def z252 : W := mkw 0x0000022001100820 0x0000002200110082 0x200007e000000c70 0x5200007e000000c7

def z253 : W := mkw 0x8ff3f58000000000 0x18ff3f5800000000 0xefffffe000000000 0x0efffffe00000000

def z254 : W := mkw 0xeffbffd6d3000a00 0x3effbffd6d3000a0 0xffffffffff000f80 0x6ffffffffff000f8

def z255 : W := mkw 0xffffffdfdfefee81 0x7ffffffdfdfefee8 0xffffffffffffff8f 0xeffffffffffffff8

def z256 : W := mkw 0x051480082c8c5410 0x0051480082c8c541 0xfd3cc118fc8c7c7a 0xdfd3cc118fc8c7c7

def z257 : W := mkw 0x1a674000162b2000 0x01a674000162b200 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z258 : W := mkw 0x251c99108c884000 0x0251c99108c88400 0xfd3cf918fc8c700a 0x8fd3cf918fc8c700

def z259 : W := mkw 0xeffffffeffdc5ff2 0xbeffffffeffdc5ff 0xfffffffffffc7ffe 0xffffffffffffc7ff

def z260 : W := mkw 0x20081b7be1149df6 0x020081b7be1149df 0x20003fffe0000ff0 0x720003fffe0000ff

def z261 : W := mkw 0x5a6f6e7f573faea5 0x05a6f6e7f573faea 0xfeff3eff1f7f8f87 0x6feff3eff1f7f8f8

def z262 : W := mkw 0x0000000000000000 0x0000000000000000 0xd100c000008c700a 0x8d100c000008c700

def z263 : W := mkw 0x8fc177e25bd00b60 0x88fc177e25bd00b6 0xffc3fffffff00ffc 0x7ffc3fffffff00ff

def z264 : W := mkw 0x800037a01bd00b60 0x8800037a01bd00b6 0x30003fe01ff00ffc 0x730003fe01ff00ff

def z265 : W := mkw 0xeffbfff6d3500a20 0xbeffbfff6d3500a2 0xefffffffe3700004 0x0efffffffe370000

def z266 : W := mkw 0x0fd1c0001ae16000 0x50fd1c0001ae1600 0x9fc0c0001ff0700c 0x89fc0c0001ff0700

def z267 : W := mkw 0xefbabd949ac00340 0xbefbabd949ac0034 0x0c3c38001c000380 0x20c3c38001c00038

def z268 : W := mkw 0xfffffddfc40e8481 0x3fffffddfc40e848 0xefffffffe00f8003 0x0efffffffe00f800

def z269 : W := mkw 0x0000020001000800 0x0000002000100080 0xb200060003000c00 0x4b200060003000c0

def z270 : W := mkw 0x10040229373fbeb5 0x010040229373fbeb 0x100000001fffffff 0xf100000001ffffff

def z271 : W := mkw 0x8f8037a013500a20 0x88f8037a013500a2 0xafc03fe003700004 0x0afc03fe00370000

def z272 : W := mkw 0x205dc85be42df496 0x0205dc85be42df49 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z273 : W := mkw 0x0a22000000000000 0x00a2200000000000 0xce3f000000000000 0x0ce3f00000000000

def z274 : W := mkw 0x40082e1d01048e81 0x040082e1d01048e8 0x20003e1f00000f80 0x620003e1f00000f8

def z275 : W := mkw 0x4063404640000000 0x3406340464000000 0x0003000700000000 0x0000300070000000

def z276 : W := mkw 0x1ff3c00012632000 0x51ff3c0001263200 0xcfffc00003738005 0x0cfffc0000373800

def z277 : W := mkw 0x502e0a1d170e8e81 0x0502e0a1d170e8e8 0x503f001f1f0f8f83 0x6503f001f1f0f8f8

def z278 : W := mkw 0x004142634131a824 0x0004142634131a82 0x02c306e703738005 0x002c306e70373800

def z279 : W := mkw 0x5fffec141eeb6281 0x55fffec141eeb628 0xdffff8001ffff38f 0xadffff8001ffff38

def z280 : W := mkw 0x5a262605170a8a01 0x05a262605170a8a0 0xde3f06071f0f8003 0x0de3f06071f0f800

def z281 : W := mkw 0x800026a001100a20 0x8800026a001100a2 0x000006e000000000 0x0000006e00000000

def z282 : W := mkw 0x20108000a0005012 0x020108000a000501 0x0000c000e0007000 0x80000c000e000700

def z283 : W := mkw 0xfffbffd7d3028a01 0x3fffbffd7d3028a0 0xefffffffe3038001 0x0efffffffe303800

def z284 : W := mkw 0x707fc85fc40e8481 0x3707fc85fc40e848 0x403fc01fe00f8003 0x0403fc01fe00f800

def z285 : W := mkw 0x7f7fff7fffbffff7 0x07f7fff7fffbffff 0xffffffffffffffff 0xffffffffffffffff

def z286 : W := mkw 0x3fffd9109eeb61c2 0x53fffd9109eeb61c 0xdffff8001ffff38f 0xadffff8001ffff38

def z287 : W := mkw 0x3fffd918beef75d2 0x53fffd918beef75d 0xfffff918ffffffff 0xffffff918fffffff

def z288 : W := mkw 0x0041426b4135ac24 0x00041426b4135ac2 0xf2c306ff037f8c07 0x4f2c306ff037f8c0

def z289 : W := mkw 0x1ff7e6001feb6a00 0x51ff7e6001feb6a0 0xfffffe001fffff8f 0xefffffe001fffff8

def z290 : W := mkw 0x000c0a19050c8c80 0x0000c0a19050c8c8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z291 : W := mkw 0x0a00262013100a20 0x00a00262013100a2 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z292 : W := mkw 0x5fffee1d1fefee81 0x55fffee1d1fefee8 0xfffffe1f1fffff8f 0xefffffe1f1fffff8

def z293 : W := mkw 0x4a2a2c1400000000 0x04a2a2c140000000 0xee3f3e1f00000000 0x0ee3f3e1f0000000

def z294 : W := mkw 0x0041404a60041410 0x00041404a6004141 0xf3c3c7ffe08c7c7a 0xdf3c3c7ffe08c7c7

def z295 : W := mkw 0x351c9918beef75d2 0x4351c9918beef75d 0xfd3cf918ffffffff 0xffd3cf918fffffff

def z296 : W := mkw 0x0041426b6135bc34 0x00041426b6135bc3 0x22c307ffe3738c75 0x522c307ffe3738c7

def z297 : W := mkw 0xeffbffdfc1048e81 0x3effbffdfc1048e8 0xefffffffe0000f80 0x6efffffffe0000f8

def z298 : W := mkw 0xa590918080000000 0x3a59091808000000 0x0000000000000000 0x0000000000000000

def z299 : W := mkw 0x1ff7c000160a0000 0x11ff7c000160a000 0xdfffc0001f0f8003 0x0dfffc0001f0f800

def z300 : W := mkw 0x1a260209170e8c00 0x01a260209170e8c0 0xfe3f061f1f0f8c03 0x4fe3f061f1f0f8c0

def z301 : W := mkw 0x8f8026a01bd00a20 0x88f8026a01bd00a2 0x9fc006e01ff0000c 0x09fc006e01ff0000

def z302 : W := mkw 0x0041404240212000 0x0004140424021200 0xf3c3c7ffe3fff00f 0x8f3c3c7ffe3fff00

def z303 : W := mkw 0x858013a01bd00b60 0x8858013a01bd00b6 0x11c001e01ff00ffc 0x711c001e01ff00ff

def z304 : W := mkw 0x2510910088804142 0x0251091008880414 0x0000000000000000 0x0000000000000000

def z305 : W := mkw 0x0041404b6025b414 0x00041404b6025b41 0xd3c3c01fe3fff00f 0x8d3c3c01fe3fff00

def z306 : W := mkw 0xa5d1d1c2c8e16000 0x7a5d1d1c2c8e1600 0x01c0c1e0e0f0700c 0x801c0c1e0e0f0700

def z307 : W := mkw 0x0a00260013000a00 0x00a00260013000a0 0x0200060003000000 0x0020006000300000

def z308 : W := mkw 0x1ff7c2201ffb6b60 0xd1ff7c2201ffb6b6 0xdfffc0001fffffff 0xfdfffc0001ffffff

def z309 : W := mkw 0x1a260000160a0000 0x01a260000160a000 0xde3f00001f0f8003 0x0de3f00001f0f800

def z310 : W := mkw 0xeffbfd9480000000 0x3effbfd948000000 0xcffff80000000000 0x0cffff8000000000

def z311 : W := mkw 0xfffffdd6c42b6000 0x7fffffdd6c42b600 0xefffffffe00ff003 0x8efffffffe00ff00

def z312 : W := mkw 0xffffffdfd70e8e81 0x3ffffffdfd70e8e8 0xffffffffff0f8f83 0x6ffffffffff0f8f8

def z313 : W := mkw 0xa5d1d3ebe135bc34 0x3a5d1d3ebe135bc3 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z314 : W := mkw 0xaf883fb8bbd41ff2 0x8af883fb8bbd41ff 0xbfc03ff8fff00ffc 0x7bfc03ff8fff00ff

def z315 : W := mkw 0xe0497fffe135bc34 0x2e0497fffe135bc3 0xf3c3ffffe3fffc7f 0xdf3c3ffffe3fffc7

def z316 : W := mkw 0x1ff3c0001ae36000 0x51ff3c0001ae3600 0x03c3c00003f3f00d 0x803c3c00003f3f00

def z317 : W := mkw 0x3ff7d100beeb7152 0x53ff7d100beeb715 0xdfffc100fffff07f 0x9dfffc100fffff07

def z318 : W := mkw 0x5fffee1d170e8e81 0x15fffee1d170e8e8 0xfffffe1f1f0f8f83 0x6fffffe1f1f0f8f8

def z319 : W := mkw 0x9ff7f5801eeb6000 0x59ff7f5801eeb600 0xffffffe01ffff00f 0x8ffffffe01ffff00

def z320 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0x2c3c3918fc000ff0 0x72c3c3918fc000ff

def z321 : W := mkw 0x0f8002201bd00820 0x00f8002201bd0082 0xbfc007e01ff00c7c 0x5bfc007e01ff00c7

def z322 : W := mkw 0x000402292dbdfdf6 0x0000402292dbdfdf 0x100000001fffffff 0xf100000001ffffff

def z323 : W := mkw 0xfa2e3fdfd70e8e81 0x2fa2e3fdfd70e8e8 0xfe3f3fffff0f8f83 0x6fe3f3fffff0f8f8

def z324 : W := mkw 0x20001100a0001152 0x020001100a000115 0x00000100e0000070 0x100000100e000007

def z325 : W := mkw 0x2fffd918ac8c55d2 0x12fffd918ac8c55d 0xfffff918fc8c7ffa 0xffffff918fc8c7ff

def z326 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0x1c0038001ff00ffc 0x71c0038001ff00ff

def z327 : W := mkw 0x8a0037a013100b60 0x88a0037a013100b6 0xbe003fe01f000ff0 0x7be003fe01f000ff

def z328 : W := mkw 0x5fffec141eeb6000 0x55fffec141eeb600 0xfffffe1f1ffff00f 0x8fffffe1f1ffff00

def z329 : W := mkw 0xcfaa3fb41bd00b60 0x8cfaa3fb41bd00b6 0xffff3fff1ff00ffc 0x7ffff3fff1ff00ff

def z330 : W := mkw 0x5a2e2e1d3f8edfd3 0x05a2e2e1d3f8edfd 0xfe3f3e1f1f8ffffb 0xffe3f3e1f1f8ffff

def z331 : W := mkw 0x25189910a8805152 0x025189910a880515 0xed3cf918e0807078 0x9ed3cf918e080707

def z332 : W := mkw 0x004142292135bc34 0x0004142292135bc3 0xd3c3c00003fffc7f 0xdd3c3c00003fffc7

def z333 : W := mkw 0xcae366ef6135bc34 0x3cae366ef6135bc3 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z334 : W := mkw 0xdaa226a513528a21 0x8daa226a513528a2 0x02c306e703738005 0x002c306e70373800

def z335 : W := mkw 0x1ff7c2293ffffc34 0x51ff7c2293ffffc3 0xdfffc0001ffffc7f 0xddfffc0001ffffc7

def z336 : W := mkw 0x0000022821141c30 0x00000022821141c3 0xf3c0c7f8e3fc7c7e 0xdf3c0c7f8e3fc7c7

def z337 : W := mkw 0xa5d1d1c2e8805152 0x3a5d1d1c2e880515 0x01c0c1e0e0807078 0x901c0c1e0e080707

def z338 : W := mkw 0x050013201bd00b60 0x8050013201bd00b6 0xbd0039001ff00ffc 0x7bd0039001ff00ff

def z339 : W := mkw 0x4a2a2c1400000000 0x04a2a2c140000000 0x0c3c380000000000 0x00c3c38000000000

def z340 : W := mkw 0xfffffd949eeb6000 0x7fffffd949eeb600 0xdffff8001ffff00f 0x8dffff8001ffff00

def z341 : W := mkw 0x3f3e9918be8e55d2 0x03f3e9918be8e55d 0xff3ff918ff8ffffb 0xfff3ff918ff8ffff

def z342 : W := mkw 0x0a80000012400000 0x00a8000001240000 0x02c0000003700004 0x002c000000370000

def z343 : W := mkw 0x40496e7f6135beb5 0x040496e7f6135beb 0xf3c3ffffe3ffffff 0xff3c3ffffe3fffff

def z344 : W := mkw 0x0000022901148c20 0x00000022901148c2 0xf3c307ff03ff8c7f 0x5f3c307ff03ff8c7

def z345 : W := mkw 0x5fbeae1d1fcece81 0x55fbeae1d1fcece8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z346 : W := mkw 0x25189918a0041410 0x025189918a004141 0xfd3cf918e08c7c7a 0xdfd3cf918e08c7c7

def z347 : W := mkw 0x0041426b6135bc34 0x00041426b6135bc3 0x5003c01fe3fffc7f 0xd5003c01fe3fffc7

def z348 : W := mkw 0x10040000160a0000 0x010040000160a000 0x100000001f0f8003 0x0100000001f0f800

def z349 : W := mkw 0x0f0037001b800b40 0x00f0037001b800b4 0xbf003f001f800ff8 0x7bf003f001f800ff

def z350 : W := mkw 0x607fc85ee40c5492 0x3607fc85ee40c549 0x403fc01fe00c7002 0x8403fc01fe00c700

def z351 : W := mkw 0x100c0a19170e8e81 0x0100c0a19170e8e8 0xfc3c38181f0f8f83 0x6fc3c38181f0f8f8

def z352 : W := mkw 0xe0497dd6c0000000 0x2e0497dd6c000000 0xe3c3ffffe0000000 0x0e3c3ffffe000000

def z353 : W := mkw 0x5a2e2e15170a8a81 0x05a2e2e15170a8a8 0x0e3f3e071f038381 0x20e3f3e071f03838

def z354 : W := mkw 0x251c9b38bfdc5ff2 0x8251c9b38bfdc5ff 0xfd3cf918fffc7ffe 0xffd3cf918fffc7ff

def z355 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0x0ec03ee01f700384 0x20ec03ee01f70038

def z356 : W := mkw 0x4ffbec1400000000 0x14ffbec140000000 0xeffffe1f00000000 0x0effffe1f0000000

def z357 : W := mkw 0x0ff3c0001ac00000 0x10ff3c0001ac0000 0xdfffc0001ff0000c 0x0dfffc0001ff0000

def z358 : W := mkw 0x8f8037a93bf5bf74 0x88f8037a93bf5bf7 0xbfc03fe01fffffff 0xfbfc03fe01ffffff

def z359 : W := mkw 0x000002292135bc34 0x0000002292135bc3 0xf203061f03fffc7f 0xdf203061f03fffc7

def z360 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0x0dfcf9e0e0000000 0x00dfcf9e0e000000

def z361 : W := mkw 0x0000026b61149c34 0x00000026b61149c3 0xb3c007ffe3f00c7c 0x5b3c007ffe3f00c7

def z362 : W := mkw 0x0ff3c26b6135bc34 0x10ff3c26b6135bc3 0xffffc7ffe3fffc7f 0xdffffc7ffe3fffc7

def z363 : W := mkw 0xe0083ff6c1100b60 0xae0083ff6c1100b6 0x20003fffe0000ff0 0x720003fffe0000ff

def z364 : W := mkw 0xefbabd9480000000 0x3efbabd948000000 0xed3cf918e0000000 0x0ed3cf918e000000

def z365 : W := mkw 0xcae364c640000000 0x3cae364c64000000 0xe3c3c7ffe0000000 0x0e3c3c7ffe000000

def z366 : W := mkw 0x1077c000042b6000 0x51077c000042b600 0xd3ffc00003fff00f 0x8d3ffc00003fff00

def z367 : W := mkw 0xa00011c2c0000000 0x2a00011c2c000000 0x000001e0e0000000 0x0000001e0e000000

def z368 : W := mkw 0x00040008040c0480 0x000040008040c048 0x100000001c0c0f82 0x6100000001c0c0f8

def z369 : W := mkw 0xeffbfdd6c8800140 0x3effbfdd6c880014 0xfffffffffc800ff8 0x7fffffffffc800ff

def z370 : W := mkw 0xa5d1d1e2e0313034 0x3a5d1d1e2e031303 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z371 : W := mkw 0xaf98bfb09bd00b60 0x8af98bfb09bd00b6 0xfffcfff8fff00ffc 0x7fffcfff8fff00ff

def z372 : W := mkw 0x0000000820041410 0x0000000082004141 0x4000c018e00c7002 0x84000c018e00c700

def z373 : W := mkw 0x0041404240000000 0x0004140424000000 0x02c306e700000000 0x002c306e70000000

def z374 : W := mkw 0x25149100ac885152 0x025149100ac88515 0xdd3cc100fc8c707a 0x9dd3cc100fc8c707

def z375 : W := mkw 0xcfe375c640000000 0x3cfe375c64000000 0xafc33fe700000000 0x0afc33fe70000000

def z376 : W := mkw 0x05d1c00000000000 0x105d1c0000000000 0x01c0c00000000000 0x001c0c0000000000

def z377 : W := mkw 0xeffbfdf6c8d00160 0xbeffbfdf6c8d0016 0xefffffffe0f0007c 0x1efffffffe0f0007

def z378 : W := mkw 0x100400001eca4000 0x4100400001eca400 0x000000001c000000 0x0000000001c00000

def z379 : W := mkw 0x0000000820041410 0x0000000082004141 0x10000000008c7c7a 0xd10000000008c7c7

def z380 : W := mkw 0x0000000900048400 0x0000000090004840 0x4003001f000f8003 0x04003001f000f800

def z381 : W := mkw 0x0f8011001ac00140 0x00f8011001ac0014 0xbfc039001ff00ffc 0x7bfc039001ff00ff

def z382 : W := mkw 0x7f3ebf1d9f8ecfc3 0x07f3ebf1d9f8ecfc 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z383 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0x1c3c38001c8c7ffa 0xf1c3c38001c8c7ff

def z384 : W := mkw 0xeaeb7dd6c0000000 0x3eaeb7dd6c000000 0x22c33fffe0000000 0x022c33fffe000000

def z385 : W := mkw 0x051c88180c8c4480 0x0051c88180c8c448 0xfd3cf8181c8c7f8a 0xefd3cf8181c8c7f8

def z386 : W := mkw 0xc0083fbd01148fe1 0x8c0083fbd01148fe 0x20003fff00000ff0 0x720003fff00000ff

def z387 : W := mkw 0x5a6f6e1d172fae81 0x05a6f6e1d172fae8 0xfffffe1f1fffff8f 0xefffffe1f1fffff8

def z388 : W := mkw 0x004142090125ac00 0x0004142090125ac0 0xf3c3c61f03fffc0f 0xcf3c3c61f03fffc0

def z389 : W := mkw 0x0541536b69b5bd74 0x00541536b69b5bd7 0xffc3ffffffffffff 0xfffc3fffffffffff

def z390 : W := mkw 0x8a80248000000000 0x08a8024800000000 0x02c006e000000000 0x002c006e00000000

def z391 : W := mkw 0x20081918a00415d2 0x020081918a00415d 0xf100f918e08c7ffa 0xff100f918e08c7ff

def z392 : W := mkw 0x4a2a2e1d01048c00 0x04a2a2e1d01048c0 0xfe3f3e1f030f8c03 0x4fe3f3e1f030f8c0

def z393 : W := mkw 0x5a2e2c14160a0281 0x05a2e2c14160a028 0xee3f3e1f1c000380 0x2ee3f3e1f1c00038

def z394 : W := mkw 0xffbebf9d970e8e81 0x3ffbebf9d970e8e8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z395 : W := mkw 0x0a00000012000000 0x00a0000001200000 0x9e0000001f000000 0x09e0000001f00000

def z396 : W := mkw 0x25081918a88415d2 0x025081918a88415d 0xbd003918fc800ff8 0x7bd003918fc800ff

def z397 : W := mkw 0x4a2a2e1d01048e81 0x04a2a2e1d01048e8 0xee3f3e1f00000f80 0x6ee3f3e1f00000f8

def z398 : W := mkw 0x0000000028805152 0x0000000002880515 0x0000000000807078 0x9000000000080707

def z399 : W := mkw 0x0041404b6025b414 0x00041404b6025b41 0xe3c3c7ffe00ff003 0x8e3c3c7ffe00ff00

def z400 : W := mkw 0x0000000000212000 0x0000000000021200 0x1000000003fff00f 0x81000000003fff00

def z401 : W := mkw 0x0041426b6135bc34 0x00041426b6135bc3 0x21c0c7ffe0f07c7c 0xd21c0c7ffe0f07c7

def z402 : W := mkw 0x000000001ac00000 0x0000000001ac0000 0x100000001ff0000c 0x0100000001ff0000

def z403 : W := mkw 0x858037a009d00b60 0x8858037a009d00b6 0x21c03fe000f00ffc 0x721c03fe000f00ff

def z404 : W := mkw 0x8fc177e27bf13b74 0x88fc177e27bf13b7 0xbfc0ffe0fff07ffc 0xfbfc0ffe0fff07ff

def z405 : W := mkw 0xfffffdd6d60a0000 0x3fffffdd6d60a000 0xffffffffff0f8003 0x0ffffffffff0f800

def z406 : W := mkw 0x0000026b61149c34 0x00000026b61149c3 0xf20307ffe30f8c73 0x5f20307ffe30f8c7

def z407 : W := mkw 0x0500110008800140 0x0050011000880014 0x0100010000800078 0x1010001000080007

def z408 : W := mkw 0x0000004240000000 0x0000000424000000 0x200007ffe0000000 0x0200007ffe000000

def z409 : W := mkw 0x8f8037a001100820 0x08f8037a00110082 0xbfc03fe003f00c7c 0x5bfc03fe003f00c7

def z410 : W := mkw 0x100402201ffb6b60 0xc100402201ffb6b6 0x100000001fffffff 0xf100000001ffffff

def z411 : W := mkw 0x657bd956c0000000 0x3657bd956c000000 0xed3ff91fe0000000 0x0ed3ff91fe000000

def z412 : W := mkw 0xbff7d1c2deeb6000 0x7bff7d1c2deeb600 0xdfffc1e0fffff00f 0x8dfffc1e0fffff00

def z413 : W := mkw 0x0000004b60049414 0x00000004b6004941 0x0000001fe0000000 0x00000001fe000000

def z414 : W := mkw 0x100402091fefee81 0x4100402091fefee8 0x100000001fffff8f 0xe100000001fffff8

def z415 : W := mkw 0x1fb680001eca4000 0x51fb680001eca400 0x9ffc00001ff0000c 0x09ffc00001ff0000

def z416 : W := mkw 0x7a3eae1db70ede93 0x07a3eae1db70ede9 0xfe3ffe1fff0fff83 0xefe3ffe1fff0fff8

def z417 : W := mkw 0x400c2e1d050c8e81 0x0400c2e1d050c8e8 0xfc3c3e1f1c0c0f82 0x6fc3c3e1f1c0c0f8

def z418 : W := mkw 0x9ff7f7eb7fffff74 0xd9ff7f7eb7fffff7 0xffffffffffffffff 0xffffffffffffffff

def z419 : W := mkw 0x0ff3c04240000000 0x10ff3c0424000000 0xefffc7ffe0000000 0x0efffc7ffe000000

def z420 : W := mkw 0xeffbffdfc1048c00 0x3effbffdfc1048c0 0xffffffffe30f8c03 0x4ffffffffe30f8c0

def z421 : W := mkw 0x8f8037801bc00b40 0x88f8037801bc00b4 0xbe003e001f000f80 0x6be003e001f000f8

def z422 : W := mkw 0x0500110828841550 0x0050011082884155 0xfd00f918fc8c7ffa 0xffd00f918fc8c7ff

def z423 : W := mkw 0x8a8037a013500b60 0x88a8037a013500b6 0x22c03fe003700ff4 0x722c03fe003700ff

def z424 : W := mkw 0xeffffddec40c0480 0x3effffddec40c048 0xfffffffffc0c0f82 0x6fffffffffc0c0f8

def z425 : W := mkw 0x8f80358008800140 0x08f8035800880014 0xbfc03fe01c800ff8 0x7bfc03fe01c800ff

def z426 : W := mkw 0x5a2e2e1d1fefee81 0x45a2e2e1d1fefee8 0xfe3f3e1f1fffff8f 0xefe3f3e1f1fffff8

def z427 : W := mkw 0x0000002008d00160 0x80000002008d0016 0x0000000000f0007c 0x10000000000f0007

def z428 : W := mkw 0x0ff3c00000000000 0x10ff3c0000000000 0xcfffc00000000000 0x0cfffc0000000000

def z429 : W := mkw 0x1ff7c0627efb7034 0x51ff7c0627efb703 0xdfffc1e0fffff07f 0x9dfffc1e0fffff07

def z430 : W := mkw 0x858013a009d00960 0x8858013a009d0096 0xb3c007e003f00c7c 0x5b3c007e003f00c7

def z431 : W := mkw 0xdaef6edf570e8e81 0x3daef6edf570e8e8 0xfeff3eff1f0f8f83 0x6feff3eff1f0f8f8

def z432 : W := mkw 0x1ae3400012632000 0x51ae340001263200 0xd3c3c00003fff00f 0x8d3c3c00003fff00

def z433 : W := mkw 0x0000000000000000 0x0000000000000000 0xbc0038001c000f80 0x6bc0038001c000f8

def z434 : W := mkw 0x1ae74000166b2000 0x51ae74000166b200 0xdeff00001f7f8007 0x0deff00001f7f800

def z435 : W := mkw 0x1077c04b642ff414 0x51077c04b642ff41 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z436 : W := mkw 0x0000022921149c34 0x00000022921149c3 0x0000000000000c70 0x50000000000000c7

def z437 : W := mkw 0xa51cbfb8ad9c5ff2 0x8a51cbfb8ad9c5ff 0xfd3cfff8fc8c7ffa 0xffd3cfff8fc8c7ff

def z438 : W := mkw 0x502e081d040e8481 0x0502e081d040e848 0xfc3f381f1c0f8f83 0x6fc3f381f1c0f8f8

def z439 : W := mkw 0x0041424b41048c00 0x00041424b41048c0 0xf3c3c7ffe30f8c03 0x4f3c3c7ffe30f8c0

def z440 : W := mkw 0x255dd918acad75d2 0x0255dd918acad75d 0xfffff918ffffffff 0xffffff918fffffff

def z441 : W := mkw 0x251c9b38ad9c5df2 0x0251c9b38ad9c5df 0xfffcfff8fffc7ffe 0xffffcfff8fffc7ff

def z442 : W := mkw 0x0000000000000000 0x0000000000000000 0xe100c118e0000000 0x0e100c118e000000

def z443 : W := mkw 0x1a22000012020000 0x01a2200001202000 0x0203000003038001 0x0020300000303800

def z444 : W := mkw 0x40082c1400000281 0x040082c140000028 0x0000380000000380 0x2000038000000038

def z445 : W := mkw 0x000002210131a824 0x0000002210131a82 0x0000000003738005 0x0000000000373800

def z446 : W := mkw 0x0000000020001010 0x0000000002000101 0x0100c100e0807078 0x90100c100e080707

def z447 : W := mkw 0x0000000000000000 0x0000000000000000 0xb100010000800c78 0x5b100010000800c7

def z448 : W := mkw 0x25ddd918aced75d2 0x525ddd918aced75d 0xfdfcf918fcfc7ffe 0xffdfcf918fcfc7ff

def z449 : W := mkw 0xef883dd6c0000000 0x2ef883dd6c000000 0xafc03fffe0000000 0x0afc03fffe000000

def z450 : W := mkw 0x0a41666b7335be34 0x00a41666b7335be3 0xffc3ffffffffffff 0xfffc3fffffffffff

def z451 : W := mkw 0x2559db7be135bc34 0x02559db7be135bc3 0xffffffffe3fffc7f 0xdffffffffe3fffc7

def z452 : W := mkw 0x0a00240012000200 0x00a0024001200020 0x0c0038001c000380 0x20c0038001c00038

def z453 : W := mkw 0x0041424b6125bc14 0x00041424b6125bc1 0xf203c61fe30ffc03 0xcf203c61fe30ffc0

def z454 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0x1c3c38001f0f8f83 0x61c3c38001f0f8f8

def z455 : W := mkw 0x0041406a60353434 0x00041406a6035343 0xf1c0c1f8e0fc7c7e 0xdf1c0c1f8e0fc7c7

def z456 : W := mkw 0x05d1c00008e16000 0x505d1c00008e1600 0xd3c3c00003fff00f 0x8d3c3c00003fff00

def z457 : W := mkw 0xdfffffbd1fffefe1 0xddfffffbd1fffefe 0xffffffff1fffffff 0xfffffffff1ffffff

def z458 : W := mkw 0x8f8037a001100b60 0x88f8037a001100b6 0xafc03fe000000ff0 0x7afc03fe000000ff

def z459 : W := mkw 0xe0083ddee00415d2 0x2e0083ddee00415d 0x20003fffe0000ff0 0x720003fffe0000ff

def z460 : W := mkw 0x0a00240000000000 0x00a0024000000000 0xae003e0000000000 0x0ae003e000000000

def z461 : W := mkw 0x5a2e2c1d040e8481 0x05a2e2c1d040e848 0xee3f3e1f000f8003 0x0ee3f3e1f000f800

def z462 : W := mkw 0xcae366e74131a824 0x3cae366e74131a82 0x02c306e703738005 0x002c306e70373800

def z463 : W := mkw 0x0041406b6035b434 0x00041406b6035b43 0x41c3c1ffe0fff07f 0x941c3c1ffe0fff07

def z464 : W := mkw 0x8fc177a01bf12b60 0x88fc177a01bf12b6 0xffc3ffe01fffffff 0xfffc3ffe01ffffff

def z465 : W := mkw 0x40082c1400000000 0x040082c140000000 0x20003e1f00000000 0x020003e1f0000000

def z466 : W := mkw 0x205dca7be53dfcb6 0x0205dca7be53dfcb 0xf3ffc7ffe3fffc7f 0xdf3ffc7ffe3fffc7

def z467 : W := mkw 0xe0083d9480000000 0x2e0083d948000000 0x0000380000000000 0x0000038000000000

def z468 : W := mkw 0x7f3ebd1cbe8e57d3 0x07f3ebd1cbe8e57d 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z469 : W := mkw 0x5a7fee1d172fee81 0x55a7fee1d172fee8 0xfe3ffe1f1f0fff83 0xefe3ffe1f1f0fff8

def z470 : W := mkw 0x8ff3f7a01bd00b60 0x98ff3f7a01bd00b6 0xffffffe01ff00ffc 0x7ffffffe01ff00ff

def z471 : W := mkw 0x0000000008800140 0x0000000000880014 0x100000001c800ff8 0x7100000001c800ff

def z472 : W := mkw 0x5a2e2e3d171e8ea1 0x05a2e2e3d171e8ea 0xffff3fff1fff8fff 0x7ffff3fff1fff8ff

def z473 : W := mkw 0xeffbfdd6dac00340 0xbeffbfdd6dac0034 0xeffffffffc000380 0x2effffffffc00038

def z474 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0x0eff00001f738005 0x00eff00001f73800

def z475 : W := mkw 0x40082e7f61149eb5 0x040082e7f61149eb 0x20003fffe0000ff0 0x720003fffe0000ff

def z476 : W := mkw 0xefbabd9480000000 0x3efbabd948000000 0xaffc3fe000000000 0x0affc3fe00000000

def z477 : W := mkw 0x1a260209170e8e81 0x01a260209170e8e8 0xde3f00001f0f8f83 0x6de3f00001f0f8f8

def z478 : W := mkw 0x1ae342635373a824 0x51ae342635373a82 0x02c306e703738005 0x002c306e70373800

def z479 : W := mkw 0x251c9b7bed9cddf6 0x0251c9b7bed9cddf 0xfd3cfffffc8c7ffa 0xffd3cfffffc8c7ff

def z480 : W := mkw 0xcaa2248400000000 0x3caa224840000000 0x0000000000000000 0x0000000000000000

def z481 : W := mkw 0x255dd95becadf5d6 0x0255dd95becadf5d 0xfd3ff91ffc8ffffb 0xffd3ff91ffc8ffff

def z482 : W := mkw 0x0000020901048c00 0x00000020901048c0 0x2000061f00000c00 0x42000061f00000c0

def z483 : W := mkw 0x5a22260d13068e01 0x05a22260d13068e0 0xf203061f030f8c03 0x4f203061f030f8c0

def z484 : W := mkw 0xeffbfffffbf5bf74 0xbeffbfffffbf5bf7 0xffffffffffffffff 0xffffffffffffffff

def z485 : W := mkw 0x507fc81d042fe481 0x5507fc81d042fe48 0x403fc01f000ff003 0x8403fc01f000ff00

def z486 : W := mkw 0x9f8437a91fde8fe1 0x89f8437a91fde8fe 0xbfc03fe01fff8fff 0x7bfc03fe01fff8ff

def z487 : W := mkw 0x5a2e2c1c160e0681 0x05a2e2c1c160e068 0xfc3c38181c0c0f82 0x6fc3c38181c0c0f8

def z488 : W := mkw 0x8f8c3fb81fdc0fe0 0x88f8c3fb81fdc0fe 0xfffc3ff81ffc0ffe 0x7fffc3ff81ffc0ff

def z489 : W := mkw 0x0004000004080000 0x0000400000408000 0xdc3c00001c0c0002 0x0dc3c00001c0c000

def z490 : W := mkw 0xefbebd948c8841c2 0x3efbebd948c8841c 0x0c3c38001c000380 0x20c3c38001c00038

def z491 : W := mkw 0x40082e1d01048e81 0x040082e1d01048e8 0xf2033e1f030f8f83 0x6f2033e1f030f8f8

def z492 : W := mkw 0x1ff7c0083eef7410 0x51ff7c0083eef741 0xffffc118fffffc7f 0xdffffc118fffffc7

def z493 : W := mkw 0x1fa600001eca0000 0x01fa600001eca000 0xdfff00001fff800f 0x0dfff00001fff800

def z494 : W := mkw 0x3fffdb7bfffffdf6 0x53fffdb7bfffffdf 0xffffffffffffffff 0xffffffffffffffff

def z495 : W := mkw 0xafddfffbfffdfff6 0x8afddfffbfffdfff 0xffffffffffffffff 0xffffffffffffffff

def z496 : W := mkw 0x1ff7c0001eca4000 0x51ff7c0001eca400 0xcfffc0001c000000 0x0cfffc0001c00000

def z497 : W := mkw 0x0000026b61149c34 0x00000026b61149c3 0xf100c7ffe08c7c7a 0xdf100c7ffe08c7c7

def z498 : W := mkw 0x2051c042c0000000 0x32051c042c000000 0x0000c000e0000000 0x00000c000e000000

def z499 : W := mkw 0xe5d9fdd6c0000000 0x3e5d9fdd6c000000 0x21c0ffffe0000000 0x021c0ffffe000000

def z500 : W := mkw 0x506f4a7f653fbcb5 0x0506f4a7f653fbcb 0xf3ffc7ffe3fffc7f 0xdf3ffc7ffe3fffc7

def z501 : W := mkw 0x00c1400000612000 0x500c140000061200 0x00c0000000700004 0x000c000000070000

def z502 : W := mkw 0x00000008200415d2 0x000000008200415d 0x0000000000000ff0 0x70000000000000ff

def z503 : W := mkw 0x85d1d1a008f16160 0xd85d1d1a008f1616 0x01c0c1e000f0707c 0x901c0c1e000f0707

def z504 : W := mkw 0xa59c99b8acdc55f2 0x8a59c99b8acdc55f 0xfdfcf9f8fcfc7ffe 0xffdfcf9f8fcfc7ff

def z505 : W := mkw 0xeffbfdd6e8805152 0x3effbfdd6e880515 0xefffffffe0807078 0x9efffffffe080707

def z506 : W := mkw 0x201c8818a40c5492 0x0201c8818a40c549 0xf13cc118e08c7c7a 0xdf13cc118e08c7c7

def z507 : W := mkw 0xc00024c640000000 0x2c00024c64000000 0x000006e700000000 0x0000006e70000000

def z508 : W := mkw 0x9f8437a01ffb6b60 0xc9f8437a01ffb6b6 0xbfc03fe01fffffff 0xfbfc03fe01ffffff

def z509 : W := mkw 0x0510800000000000 0x0051080000000000 0xcd3cc00000000000 0x0cd3cc0000000000

def z510 : W := mkw 0x20495b7be135bdf6 0x020495b7be135bdf 0xf3c3ffffe3ffffff 0xff3c3ffffe3fffff

def z511 : W := mkw 0x20080818a0041492 0x020080818a004149 0x00000018e0000000 0x000000018e000000

def z512 : W := mkw 0xda2e3fbd171e8fe1 0x8da2e3fbd171e8fe 0xfe3f3fff1f0f8ff3 0x7fe3f3fff1f0f8ff

def z513 : W := mkw 0x5a2e2e3d1fde8fe1 0x85a2e2e3d1fde8fe 0xfe3f3e1f1fff8fff 0x7fe3f3e1f1fff8ff

def z514 : W := mkw 0x4000260501008a01 0x04000260501008a0 0x0000060700000000 0x0000006070000000

def z515 : W := mkw 0x5f2e3f1d1f8e8fc1 0x05f2e3f1d1f8e8fc 0xff3f3f1f1f8f8ffb 0x7ff3f3f1f1f8f8ff

def z516 : W := mkw 0x0000020901048c00 0x00000020901048c0 0x10000000030f8c03 0x410000000030f8c0

def z517 : W := mkw 0x8ac166e35371aa24 0x88ac166e35371aa2 0x02c306e703738005 0x002c306e70373800

def z518 : W := mkw 0x251c99108c8841c2 0x0251c99108c8841c 0xed3cf918fc000380 0x2ed3cf918fc00038

def z519 : W := mkw 0x9fb6b7a01fda4b60 0xd9fb6b7a01fda4b6 0xbffc3fe01ff00ffc 0x7bffc3fe01ff00ff

def z520 : W := mkw 0xeffbfdf6e0313034 0x3effbfdf6e031303 0xefffffffe0f0707c 0x9efffffffe0f0707

def z521 : W := mkw 0x0ff3c00000212000 0x10ff3c0000021200 0xdfffc00003fff00f 0x8dfffc00003fff00

def z522 : W := mkw 0x0fc140001ae12000 0x00fc140001ae1200 0xdfc3c0001ffff00f 0x8dfc3c0001ffff00

def z523 : W := mkw 0xaf9cbd98becc57d2 0x8af9cbd98becc57d 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z524 : W := mkw 0x2f9c9918becc55d2 0x02f9c9918becc55d 0xfffcf918fffc7ffe 0xffffcf918fffc7ff

def z525 : W := mkw 0xdfae3f9d170e8e81 0x0dfae3f9d170e8e8 0xffff3fff1f0f8f83 0x6ffff3fff1f0f8f8

def z526 : W := mkw 0x8a8026a013500a20 0x88a8026a013500a2 0xb3c007e003f00c7c 0x5b3c007e003f00c7

def z527 : W := mkw 0x4008081d00048481 0x04008081d0004848 0x0000001f00000000 0x00000001f0000000

def z528 : W := mkw 0x4a082e1d13048e81 0x04a082e1d13048e8 0xbe003e1f1f000f80 0x6be003e1f1f000f8

def z529 : W := mkw 0x0000022013500a20 0x80000022013500a2 0x0000000003700004 0x0000000000370000

def z530 : W := mkw 0x6f3ebd1cac8c55d2 0x06f3ebd1cac8c55d 0xff3fff1ffc8c7ffa 0xfff3fff1ffc8c7ff

def z531 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z532 : W := mkw 0x800037a001100b60 0x8800037a001100b6 0xb3c03fe003f00ffc 0x7b3c03fe003f00ff

def z533 : W := mkw 0x0f9480001ec84000 0x00f9480001ec8400 0xdffcc0001ffc700e 0x8dffcc0001ffc700

def z534 : W := mkw 0x3fffc818beef7492 0x53fffc818beef749 0xdfffc018fffff00f 0x8dfffc018fffff00

def z535 : W := mkw 0x8a8026a013500a20 0x88a8026a013500a2 0xbec03ee01f700f84 0x6bec03ee01f700f8

def z536 : W := mkw 0x251c9918840c0480 0x0251c9918840c048 0xfd3cf918fc0c0f82 0x6fd3cf918fc0c0f8

def z537 : W := mkw 0x0000000800040400 0x0000000080004040 0xf0000018000c0c02 0x4f0000018000c0c0

def z538 : W := mkw 0x10040009040e8481 0x010040009040e848 0x00000000000f8003 0x000000000000f800

def z539 : W := mkw 0x8f80378013000a00 0x08f80378013000a0 0xbfc03fe01f000f80 0x6bfc03fe01f000f8

def z540 : W := mkw 0x1045426b7ffffc34 0x41045426b7ffffc3 0xf3c3c7fffffffc7f 0xdf3c3c7fffffffc7

def z541 : W := mkw 0x25d1d100a8e17152 0x525d1d100a8e1715 0x01c0c100e0f0707c 0x901c0c100e0f0707

def z542 : W := mkw 0xeffffddee40c5492 0x3effffddee40c549 0xefffffffe00c7002 0x8efffffffe00c700

def z543 : W := mkw 0x5aef6e1d176fae81 0x55aef6e1d176fae8 0xfeff3e1f1f7f8f87 0x6feff3e1f1f7f8f8

def z544 : W := mkw 0x60083f1da1049fd3 0x060083f1da1049fd 0x20003f1fe0000ff0 0x720003f1fe0000ff

def z545 : W := mkw 0x5a2a2e1d13068e81 0x05a2a2e1d13068e8 0x22033e1f03038f81 0x622033e1f03038f8

def z546 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0x4c3ff81fe0000000 0x04c3ff81fe000000

def z547 : W := mkw 0x0073c00000000000 0x10073c0000000000 0x403fc00000000000 0x0403fc0000000000

def z548 : W := mkw 0x1a77c000162b6000 0x51a77c000162b600 0xde3fc0001f0ff003 0x8de3fc0001f0ff00

def z549 : W := mkw 0xeff3f5c6c0000000 0x3eff3f5c6c000000 0x03c3c7e7e0000000 0x003c3c7e7e000000

def z550 : W := mkw 0xffbebfbdbfdedff3 0x8ffbebfbdbfdedff 0xffffffffffffffff 0xffffffffffffffff

def z551 : W := mkw 0xe0083fdfc1048e81 0x2e0083fdfc1048e8 0x20003fffe0000f80 0x620003fffe0000f8

def z552 : W := mkw 0xdfae3f9d1fce8fc1 0x8dfae3f9d1fce8fc 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z553 : W := mkw 0x9fb6b5801eca4340 0xd9fb6b5801eca434 0x0c3c38001c000380 0x20c3c38001c00038

def z554 : W := mkw 0x251c8818ac8c5492 0x0251c8818ac8c549 0xdd3cc018fc8c700a 0x8dd3cc018fc8c700

def z555 : W := mkw 0x5a63666f7337be35 0x05a63666f7337be3 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z556 : W := mkw 0x000c08182c8c55d2 0x0000c08182c8c55d 0xfc3c38181c8c7ffa 0xffc3c38181c8c7ff

def z557 : W := mkw 0x7a7fee5fd70e8e81 0x37a7fee5fd70e8e8 0xfe3ffe1fff0f8f83 0x6fe3ffe1fff0f8f8

def z558 : W := mkw 0x0041400000000000 0x0004140000000000 0xc3c3c00000000000 0x0c3c3c0000000000

def z559 : W := mkw 0x500c2e1d170e8e81 0x0500c2e1d170e8e8 0x30003e1f1f0f8f83 0x630003e1f1f0f8f8

def z560 : W := mkw 0x7fffff1dbfefffd3 0x57fffff1dbfefffd 0xffffff1fffffffff 0xfffffff1ffffffff

def z561 : W := mkw 0x0580000008c00000 0x00580000008c0000 0x01c0000000f0000c 0x001c0000000f0000

def z562 : W := mkw 0x1f8400001eeb6000 0x41f8400001eeb600 0x9fc000001ffff00f 0x89fc000001ffff00

def z563 : W := mkw 0xeffbfdd6dac00000 0x3effbfdd6dac0000 0xfffffffffff0000c 0x0fffffffffff0000

def z564 : W := mkw 0x0000020901048e81 0x00000020901048e8 0x0000000000000f80 0x60000000000000f8

def z565 : W := mkw 0x051480082c8c55d2 0x0051480082c8c55d 0xdd3cc0001c8c7ffa 0xfdd3cc0001c8c7ff

def z566 : W := mkw 0x0000022001100820 0x0000002200110082 0x02c006e003700004 0x002c006e00370000

def z567 : W := mkw 0xdfae3fb41fda0be1 0x8dfae3fb41fda0be 0xbffc3fe01ff00ffc 0x7bffc3fe01ff00ff

def z568 : W := mkw 0x000002293bf5bf74 0x8000002293bf5bf7 0x100000001fffffff 0xf100000001ffffff

def z569 : W := mkw 0x0000020013000a00 0x00000020013000a0 0x100000001f000f80 0x6100000001f000f8

def z570 : W := mkw 0x0041404240000000 0x0004140424000000 0x4003c01fe0000000 0x04003c01fe000000

def z571 : W := mkw 0x5a2a2e1513028a01 0x05a2a2e1513028a0 0xee3f3e1f03038001 0x0ee3f3e1f0303800

def z572 : W := mkw 0xafd1f5c2c0000000 0x3afd1f5c2c000000 0xafc0ffe0e0000000 0x0afc0ffe0e000000

def z573 : W := mkw 0x5a6f6e5f570e8e81 0x05a6f6e5f570e8e8 0xffffffffff0f8f83 0x6ffffffffff0f8f8

def z574 : W := mkw 0x0041426b6135bc34 0x00041426b6135bc3 0x11c0c1e0e3fffc7f 0xd11c0c1e0e3fffc7

def z575 : W := mkw 0x5a22240412020201 0x05a2224041202020 0x0000000000000000 0x0000000000000000

def z576 : W := mkw 0x707fc856c42b6000 0x7707fc856c42b600 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z577 : W := mkw 0x7f3ebf1d970e8e81 0x07f3ebf1d970e8e8 0xff3fff1fff0f8f83 0x6ff3fff1fff0f8f8

def z578 : W := mkw 0x3fbe99109eca41c2 0x53fbe99109eca41c 0x0c3c38001c000380 0x20c3c38001c00038

def z579 : W := mkw 0x0041426b6135bc34 0x00041426b6135bc3 0x6003c7ffe00ffc73 0xd6003c7ffe00ffc7

def z580 : W := mkw 0x1ff7c04b7eeff414 0x51ff7c04b7eeff41 0xdfffc01ffffff00f 0x8dfffc01ffffff00

def z581 : W := mkw 0x1063400000232000 0x5106340000023200 0x0003000000038001 0x0000300000003800

def z582 : W := mkw 0x502e2e1d050e8e81 0x0502e2e1d050e8e8 0x603f3e1f000f8f83 0x6603f3e1f000f8f8

def z583 : W := mkw 0x25189918a00415d2 0x025189918a00415d 0xed3cf918e0000ff0 0x7ed3cf918e0000ff

def z584 : W := mkw 0x307fc818a42f7492 0x5307fc818a42f749 0x403fc018e00ff003 0x8403fc018e00ff00

def z585 : W := mkw 0x8a8026a01bd00b60 0x88a8026a01bd00b6 0x12c006e01ff00ffc 0x712c006e01ff00ff

def z586 : W := mkw 0x8fc177e35bf1ab64 0x88fc177e35bf1ab6 0xbfc33fe71ff38ffd 0x7bfc33fe71ff38ff

def z587 : W := mkw 0x0000000000000000 0x0000000000000000 0xe203061f00000000 0x0e203061f0000000

def z588 : W := mkw 0xaf9cbfb09fd84be2 0x8af9cbfb09fd84be 0xbffc3fe01ff00ffc 0x7bffc3fe01ff00ff

def z589 : W := mkw 0x25189918a88455d2 0x025189918a88455d 0x2100f918e0807ff8 0xf2100f918e0807ff

def z590 : W := mkw 0xaf90b7a0bbd05b72 0x8af90b7a0bbd05b7 0xbfc0ffe0fff07ffc 0xfbfc0ffe0fff07ff

def z591 : W := mkw 0xdae366c753028a01 0x3dae366c753028a0 0x02c306e703038001 0x002c306e70303800

def z592 : W := mkw 0x000002292135bc34 0x0000002292135bc3 0xb3c007e003fffc7f 0xdb3c007e003fffc7

def z593 : W := mkw 0x05d1c06268f17034 0x505d1c06268f1703 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z594 : W := mkw 0x0000022001100b60 0x80000022001100b6 0x0000000000000ff0 0x70000000000000ff

def z595 : W := mkw 0x9ff7e6a01ffb6a20 0xd9ff7e6a01ffb6a2 0xdfffc6e01ffff00f 0x8dfffc6e01ffff00

def z596 : W := mkw 0x10368000040a4000 0x510368000040a400 0x003c000000000000 0x0003c00000000000

def z597 : W := mkw 0x0a0c2e18170c0e80 0x00a0c2e18170c0e8 0xfe3c3e181f0c0f82 0x6fe3c3e181f0c0f8

def z598 : W := mkw 0x753e991dac8ed5d3 0x0753e991dac8ed5d 0xfd3ff91ffc8ffffb 0xffd3ff91ffc8ffff

def z599 : W := mkw 0x10040000160a0281 0x010040000160a028 0x000000001c000380 0x2000000001c00038

def z600 : W := mkw 0x0041400820253410 0x0004140082025341 0xf3c3c118e3fffc7f 0xdf3c3c118e3fffc7

def z601 : W := mkw 0x0041404b6025b414 0x00041404b6025b41 0xf103c11fe08ffc7b 0xdf103c11fe08ffc7

def z602 : W := mkw 0x1fb680001eca4000 0x51fb680001eca400 0xde3f00001f0f8003 0x0de3f00001f0f800

def z603 : W := mkw 0xffffffffdfde8fe1 0xbffffffffdfde8fe 0xffffffffffff8fff 0x7ffffffffffff8ff

def z604 : W := mkw 0x201c8818ac8c55d2 0x0201c8818ac8c55d 0x503cc018fc8c7ffa 0xf503cc018fc8c7ff

def z605 : W := mkw 0x0000026b6135bc34 0x00000026b6135bc3 0x300007ffe3fffc7f 0xd300007ffe3fffc7

def z606 : W := mkw 0x1ae740001eeb6000 0x51ae740001eeb600 0x12c300001ffff00f 0x812c300001ffff00

def z607 : W := mkw 0x0500000008800000 0x0050000000880000 0x9d0000001c800008 0x09d0000001c80000

def z608 : W := mkw 0x5a6f6e5f772fbe95 0x05a6f6e5f772fbe9 0xfe3ffe1fff0fff83 0xefe3ffe1fff0fff8

def z609 : W := mkw 0x651cbf1dad8cdfd3 0x0651cbf1dad8cdfd 0xfd3cff1ffc8c7ffa 0xffd3cff1ffc8c7ff

def z610 : W := mkw 0x1577c0000cab6000 0x51577c0000cab600 0xdd3fc0001c8ff00b 0x8dd3fc0001c8ff00

def z611 : W := mkw 0xfffffddefeef75d2 0x7fffffddefeef75d 0xffffffffffffffff 0xffffffffffffffff

def z612 : W := mkw 0x1f3680001e8a4000 0x01f3680001e8a400 0xdf3fc0001f8ff00b 0x8df3fc0001f8ff00

def z613 : W := mkw 0x85c153eb69f5bd74 0x885c153eb69f5bd7 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z614 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0x2c3c3e1f1c000f80 0x62c3c3e1f1c000f8

def z615 : W := mkw 0x5ae366051363aa01 0x55ae366051363aa0 0x02c3060703738005 0x002c306070373800

def z616 : W := mkw 0xdae364c652632000 0x7dae364c65263200 0x02c306e703738005 0x002c306e70373800

def z617 : W := mkw 0xdfef7fff7fffbff5 0x8dfef7fff7fffbff 0xffffffffffffffff 0xffffffffffffffff

def z618 : W := mkw 0x0051c00000216000 0x50051c0000021600 0x0000c00000007000 0x80000c0000000700

def z619 : W := mkw 0xcaeb6cd640000000 0x3caeb6cd64000000 0xeeff3eff00000000 0x0eeff3eff0000000

def z620 : W := mkw 0x5f3eae1d1f8ece81 0x05f3eae1d1f8ece8 0xff3ffe1f1f8fff8b 0xeff3ffe1f1f8fff8

def z621 : W := mkw 0x000000092025b414 0x0000000092025b41 0x00000000000ff003 0x800000000000ff00

def z622 : W := mkw 0x004142634131a824 0x0004142634131a82 0xd3c3c6e703fff00f 0x8d3c3c6e703fff00

def z623 : W := mkw 0x2551d36be9b5fd76 0x02551d36be9b5fd7 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z624 : W := mkw 0x2518991080000000 0x0251899108000000 0x0c3c380000000000 0x00c3c38000000000

def z625 : W := mkw 0x603a881480000000 0x3603a88148000000 0x003c000000000000 0x0003c00000000000

def z626 : W := mkw 0xaf9cbd909ec843c2 0x8af9cbd909ec843c 0x0c3c38001c000380 0x20c3c38001c00038

def z627 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0x413cc118e08c707a 0x9413cc118e08c707

def z628 : W := mkw 0x8fc177eb6135bc34 0x08fc177eb6135bc3 0xffc3ffffe3fffc7f 0xdffc3ffffe3fffc7

def z629 : W := mkw 0xfffffffffffffc34 0x7fffffffffffffc3 0xfffffffffffffc7f 0xdfffffffffffffc7

def z630 : W := mkw 0x255dd97aecbd75f6 0x0255dd97aecbd75f 0xfdfcf9f8fcfc7ffe 0xffdfcf9f8fcfc7ff

def z631 : W := mkw 0xef883ff6dbd00b60 0xaef883ff6dbd00b6 0xbfc03ffffff00ffc 0x7bfc03ffffff00ff

def z632 : W := mkw 0xa0083fb8a1141ff2 0x8a0083fb8a1141ff 0x20003ff8e0000ff0 0x720003ff8e0000ff

def z633 : W := mkw 0x1a042609170e8e81 0x01a042609170e8e8 0xbe003e001f0f8f83 0x6be003e001f0f8f8

def z634 : W := mkw 0x8f8037a83bd41f70 0x88f8037a83bd41f7 0xffc0fff8fffc7ffe 0xfffc0fff8fffc7ff

def z635 : W := mkw 0x502e0a1d050e8c81 0x0502e0a1d050e8c8 0xf23f061f030f8c03 0x4f23f061f030f8c0

def z636 : W := mkw 0x004142636131b834 0x0004142636131b83 0x03c3c7e7e3f3f07d 0x903c3c7e7e3f3f07

def z637 : W := mkw 0x25149108ac8c55d2 0x025149108ac8c55d 0x1100c100fc8c7ffa 0xf1100c100fc8c7ff

def z638 : W := mkw 0xfffffff6dffb6b60 0xffffffff6dffb6b6 0xffffffffffffffff 0xffffffffffffffff

def z639 : W := mkw 0x85c151e268f13174 0x885c151e268f1317 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z640 : W := mkw 0x4a2e2c1c040c0480 0x04a2e2c1c040c048 0xfe3f3e1f1c0c0f82 0x6fe3f3e1f1c0c0f8

def z641 : W := mkw 0x8f8035a01ad00360 0x88f8035a01ad0036 0x0dc039e01cf003fc 0x30dc039e01cf003f

def z642 : W := mkw 0x0000020921049c10 0x00000020921049c1 0xf303c71fe38ffc7b 0xdf303c71fe38ffc7

def z643 : W := mkw 0xeffbfddee00415d2 0x3effbfddee00415d 0xefffffffe0000ff0 0x7efffffffe0000ff

def z644 : W := mkw 0x1ff7c2635ffbe824 0x51ff7c2635ffbe82 0xdfffc6e71ffff00f 0x8dfffc6e71ffff00

def z645 : W := mkw 0x800011a000100160 0x8800011a00010016 0x000001e000000070 0x1000001e00000007

def z646 : W := mkw 0x1aa2000012420000 0x51aa200001242000 0x0000000000000000 0x0000000000000000

def z647 : W := mkw 0x1000020113028a01 0x01000020113028a0 0x0000000003038001 0x0000000000303800

def z648 : W := mkw 0xefbabd9480000000 0x3efbabd948000000 0xee3f3e1f00000000 0x0ee3f3e1f0000000

def z649 : W := mkw 0x800037eb61149f74 0x8800037eb61149f7 0x20003fffe0000ff0 0x720003fffe0000ff

def z650 : W := mkw 0x5a2e2e3d373fbeb5 0x05a2e2e3d373fbeb 0xfe3f3e1f1fffffff 0xffe3f3e1f1ffffff

def z651 : W := mkw 0xcf883fbd1bd48fe1 0x8cf883fbd1bd48fe 0xbfc03fff1ff00ffc 0x7bfc03fff1ff00ff

def z652 : W := mkw 0xeffbfddee0041410 0x3effbfddee004141 0xffffffffe08c7c7a 0xdffffffffe08c7c7

def z653 : W := mkw 0x0041406260313034 0x0004140626031303 0xe3c3c7ffe0f0707c 0x9e3c3c7ffe0f0707

def z654 : W := mkw 0x1a260000160a0000 0x01a260000160a000 0x0c3c00001c000000 0x00c3c00001c00000

def z655 : W := mkw 0x8f8011a01ad00160 0x88f8011a01ad0016 0x9fc001e01ff0007c 0x19fc001e01ff0007

def z656 : W := mkw 0x8000358000000000 0x0800035800000000 0x20003fe000000000 0x020003fe00000000

def z657 : W := mkw 0xeffbffffe1149c34 0x3effbffffe1149c3 0xefffffffe0000c70 0x5efffffffe0000c7

def z658 : W := mkw 0x8fc175c240000000 0x08fc175c24000000 0xefc3ffffe0000000 0x0efc3ffffe000000

def z659 : W := mkw 0x0f8026001bc00a00 0x00f8026001bc00a0 0xbfc03e001ff00f8c 0x6bfc03e001ff00f8

def z660 : W := mkw 0xa59091a0a8d05172 0x8a59091a0a8d0517 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z661 : W := mkw 0x607bca7fe135bc34 0x3607bca7fe135bc3 0xf3ffc7ffe3fffc7f 0xdf3ffc7ffe3fffc7

def z662 : W := mkw 0x05d1c26b69f5fc34 0x505d1c26b69f5fc3 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z663 : W := mkw 0xeffbfff6c1100b60 0xbeffbfff6c1100b6 0xefffffffe0000ff0 0x7efffffffe0000ff

def z664 : W := mkw 0x20081910800001c2 0x020081910800001c 0x0000380000000380 0x2000038000000038

def z665 : W := mkw 0x0a00260913048e00 0x00a00260913048e0 0xfe033e1f1f0f8f83 0x6fe033e1f1f0f8f8

def z666 : W := mkw 0x251c99108c8841c2 0x0251c99108c8841c 0xbd3c39001c800ff8 0x7bd3c39001c800ff

def z667 : W := mkw 0x201c8818a40c5492 0x0201c8818a40c549 0xfc3cf818fc0c7f82 0xefc3cf818fc0c7f8

def z668 : W := mkw 0x0041400000212000 0x0004140000021200 0x02c3000003738005 0x002c300000373800

def z669 : W := mkw 0x0590800008c04000 0x50590800008c0400 0x0000000000000000 0x0000000000000000

def z670 : W := mkw 0x0041406240312024 0x0004140624031202 0x00c000e000700004 0x000c000e00070000

def z671 : W := mkw 0x05d5c0000ce96000 0x505d5c0000ce9600 0xddfcc0001cfc700e 0x8ddfcc0001cfc700

def z672 : W := mkw 0x000c081004080080 0x0000c08100408008 0x0c3c38001c000380 0x20c3c38001c00038

def z673 : W := mkw 0x10260000040a0000 0x010260000040a000 0x403f0000000f8003 0x0403f0000000f800

def z674 : W := mkw 0x6a7bec56c0000000 0x36a7bec56c000000 0xee3ffe1fe0000000 0x0ee3ffe1fe000000

def z675 : W := mkw 0x8f8035801ac00000 0x08f8035801ac0000 0xbfc03fe01ff0000c 0x0bfc03fe01ff0000

def z676 : W := mkw 0x0555c26b6dbdfc34 0x00555c26b6dbdfc3 0xffffc7fffffffc7f 0xdffffc7fffffffc7

def z677 : W := mkw 0x050c19180c8c05c0 0x0050c19180c8c05c 0xfd3c39181c8c0ffa 0x7fd3c39181c8c0ff

def z678 : W := mkw 0x8000358000000340 0x8800035800000034 0x0000380000000380 0x2000038000000038

def z679 : W := mkw 0x0a0026201bd00b60 0x80a0026201bd00b6 0xbe003e001ff00ffc 0x7be003e001ff00ff

def z680 : W := mkw 0x051480000c884000 0x0051480000c88400 0x0c3c00001c000000 0x00c3c00001c00000

def z681 : W := mkw 0x0510800008804000 0x0051080000880400 0x0100c00000807008 0x80100c0000080700

def z682 : W := mkw 0x0000000008e16000 0x40000000008e1600 0x0000000000f0700c 0x80000000000f0700

def z683 : W := mkw 0x5ff7e6051febea01 0x55ff7e6051febea0 0xdfffc6071ffff00f 0x8dfffc6071ffff00

def z684 : W := mkw 0x0500110000000000 0x0050011000000000 0xad00390000000000 0x0ad0039000000000

def z685 : W := mkw 0x0000000820041410 0x0000000082004141 0x20000118e0000c70 0x520000118e0000c7

def z686 : W := mkw 0x0041426241100820 0x0004142624110082 0xf3c3c7ffe3f00c7c 0x5f3c3c7ffe3f00c7

def z687 : W := mkw 0x5fffee7f7ffffeb5 0x55fffee7f7ffffeb 0xffffffffffffffff 0xffffffffffffffff

def z688 : W := mkw 0xefffffffedbdfdf6 0x3efffffffedbdfdf 0xffffffffffffffff 0xffffffffffffffff

def z689 : W := mkw 0x5022000500028001 0x0502200050002800 0x0003000700038001 0x0000300070003800

def z690 : W := mkw 0x5a22260513028a01 0x05a22260513028a0 0xbe033e071f038f81 0x6be033e071f038f8

def z691 : W := mkw 0x251c99188c8c45c2 0x0251c99188c8c45c 0xfc3c38181c0c0f82 0x6fc3c38181c0c0f8

def z692 : W := mkw 0x351c9b19bf8edfd3 0x0351c9b19bf8edfd 0xfd3cf918ff8ffffb 0xffd3cf918ff8ffff

def z693 : W := mkw 0x000400000c884000 0x0000400000c88400 0x100000001c8c700a 0x8100000001c8c700

def z694 : W := mkw 0xbfffffb8bfff7ff2 0xdbfffffb8bfff7ff 0xfffffff8ffffffff 0xffffffff8fffffff

def z695 : W := mkw 0xffbebd949eca4000 0x7ffbebd949eca400 0x0c3c38001c000000 0x00c3c38001c00000

def z696 : W := mkw 0x8f8035801ac00340 0x88f8035801ac0034 0xbd0039001c800ff8 0x7bd0039001c800ff

def z697 : W := mkw 0x8f8035801ac00340 0x88f8035801ac0034 0x9fc038001ff0038c 0x29fc038001ff0038

def z698 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0x0dfcc0001cf0700c 0x80dfcc0001cf0700

def z699 : W := mkw 0x255dd95aec8c55d2 0x0255dd95aec8c55d 0xfffffffffc8c7ffa 0xffffffffffc8c7ff

def z700 : W := mkw 0x6f3abd1480000000 0x06f3abd148000000 0xef3fff1fe0000000 0x0ef3fff1fe000000

def z701 : W := mkw 0x8f8437a83fdc5ff2 0x88f8437a83fdc5ff 0xbfc03fe01ffc7ffe 0xfbfc03fe01ffc7ff

def z702 : W := mkw 0x251c9918a40c5492 0x0251c9918a40c549 0xed3cf918e00c7002 0x8ed3cf918e00c700

def z703 : W := mkw 0x5fae2e1d1fce8e81 0x05fae2e1d1fce8e8 0xffff3e1f1fff8f8f 0x6ffff3e1f1fff8f8

def z704 : W := mkw 0x0f80000000000000 0x00f8000000000000 0x8fc0000000000000 0x08fc000000000000

def z705 : W := mkw 0x1ff7c2201ffb6820 0x51ff7c2201ffb682 0xffffc7e01ffffc7f 0xdffffc7e01ffffc7

def z706 : W := mkw 0x1ff7c000042b6000 0x51ff7c000042b600 0xcfffc000000ff003 0x8cfffc000000ff00

def z707 : W := mkw 0x004d487a643d34b4 0x0004d487a643d34b 0xfdfcf9f8fcfc7ffe 0xffdfcf9f8fcfc7ff

def z708 : W := mkw 0x10040229373fbc34 0x010040229373fbc3 0x100000001ffffc7f 0xd100000001ffffc7

def z709 : W := mkw 0x0045400004292000 0x0004540000429200 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z710 : W := mkw 0x1ff7c000042b6000 0x51ff7c000042b600 0xdfffc00003fff00f 0x8dfffc00003fff00

def z711 : W := mkw 0x7f32b705bb82db53 0x07f32b705bb82db5 0x0303c707e383f079 0x90303c707e383f07

def z712 : W := mkw 0xaa9caeb8b75c5eb2 0x8aa9caeb8b75c5eb 0x42fcc6f8e37c7006 0x842fcc6f8e37c700

def z713 : W := mkw 0x1a2600001eeb6000 0x41a2600001eeb600 0x1c3c00001ffff00f 0x81c3c00001ffff00

def z714 : W := mkw 0x1a260000162b2000 0x01a260000162b200 0xde3f00001ffff00f 0x8de3f00001ffff00

def z715 : W := mkw 0x5a2e2e3d175e8ea1 0x85a2e2e3d175e8ea 0xfe3f3e1f1f7f8f87 0x6fe3f3e1f1f7f8f8

def z716 : W := mkw 0x8f8037a013100a20 0x08f8037a013100a2 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z717 : W := mkw 0xe07becd6c0000000 0x3e07becd6c000000 0x403fc6ffe0000000 0x0403fc6ffe000000

def z718 : W := mkw 0x000c0819040c8480 0x0000c0819040c848 0xfc3f381f1c0f8f83 0x6fc3f381f1c0f8f8

def z719 : W := mkw 0xefaa3dd6c0000000 0x2efaa3dd6c000000 0xefff3fffe0000000 0x0efff3fffe000000

def z720 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0x43ffc7ffe0000000 0x043ffc7ffe000000

def z721 : W := mkw 0xaff3d1c2c0000000 0x3aff3d1c2c000000 0xefffc7ffe0000000 0x0efffc7ffe000000

def z722 : W := mkw 0x25189918a8841550 0x025189918a884155 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z723 : W := mkw 0x8ff3f5c240000000 0x18ff3f5c24000000 0xefffffffe0000000 0x0efffffffe000000

def z724 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0x1eff00001ffff00f 0x81eff00001ffff00

def z725 : W := mkw 0x707fc85fe42ff497 0x0707fc85fe42ff49 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z726 : W := mkw 0xfff7f5c6deeb6000 0x7fff7f5c6deeb600 0xdfffc7e7fffff00f 0x8dfffc7e7fffff00

def z727 : W := mkw 0x8fc175cb7ae5b754 0x88fc175cb7ae5b75 0x4c03f81ffc0ff383 0xa4c03f81ffc0ff38

def z728 : W := mkw 0xdff7f5c65eeb6000 0x7dff7f5c65eeb600 0xffffffe71ffff00f 0x8ffffffe71ffff00

def z729 : W := mkw 0xeffbfdd6d2400200 0xbeffbfdd6d240020 0xefffffffe0000000 0x0efffffffe000000

def z730 : W := mkw 0x5a2a2e1513028a01 0x05a2a2e1513028a0 0xfe3f3e1f1f038f81 0x6fe3f3e1f1f038f8

def z731 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0x5c3f381f1f0f8f83 0x65c3f381f1f0f8f8

def z732 : W := mkw 0x0049485240000000 0x0004948524000000 0xefffffffe0000000 0x0efffffffe000000

def z733 : W := mkw 0x607bca76dbd00b60 0xb607bca76dbd00b6 0x503fc01ffff00ffc 0x7503fc01ffff00ff

def z734 : W := mkw 0x201c8818a40c5492 0x0201c8818a40c549 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z735 : W := mkw 0x3aeb5918b26735d2 0x53aeb5918b26735d 0x22c33918e3738ff5 0x722c33918e3738ff

def z736 : W := mkw 0x9ff7f5801eeb6340 0xd9ff7f5801eeb634 0xffffffe01ffff38f 0xaffffffe01ffff38

def z737 : W := mkw 0x8a8026a013500a20 0x88a8026a013500a2 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z738 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0xffffc7e01ffff00f 0x8ffffc7e01ffff00

def z739 : W := mkw 0xeafbfdd6c0000000 0x3eafbfdd6c000000 0x62ffffffe0000000 0x062ffffffe000000

def z740 : W := mkw 0xcae764ce6c8c55d2 0x3cae764ce6c8c55d 0x12c306e71c8c7ffa 0xf12c306e71c8c7ff

def z741 : W := mkw 0xeffbfdd6c0216000 0x7effbfdd6c021600 0xefffffffe0007000 0x8efffffffe000700

def z742 : W := mkw 0xeffbfdd6c00001c2 0x3effbfdd6c00001c 0xefffffffe0000380 0x2efffffffe000038

def z743 : W := mkw 0x85d1d1e268f17174 0xd85d1d1e268f1717 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z744 : W := mkw 0x0551c04240000000 0x00551c0424000000 0xefffc7ffe0000000 0x0efffc7ffe000000

def z745 : W := mkw 0x1fa600001eeb6000 0x41fa600001eeb600 0xdfff00001ffff00f 0x8dfff00001ffff00

def z746 : W := mkw 0x1577c0000cab6000 0x51577c0000cab600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z747 : W := mkw 0x5a2e2e14170a0a00 0x05a2e2e14170a0a0 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z748 : W := mkw 0x0ff3c00008e16000 0x50ff3c00008e1600 0xdfffc00003fff00f 0x8dfffc00003fff00

def z749 : W := mkw 0x5a2e2e3d371e9eb5 0x05a2e2e3d371e9eb 0xfe3f3e1f1f0f8ff3 0x7fe3f3e1f1f0f8ff

def z750 : W := mkw 0x9077f7a0053b6b60 0xd9077f7a0053b6b6 0x603fffe0000ffff3 0xf603fffe0000ffff

def z751 : W := mkw 0xe0083dd6c0000000 0x2e0083dd6c000000 0xec3c3fffe0000000 0x0ec3c3fffe000000

def z752 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0xffffffffe08c700a 0x8ffffffffe08c700

def z753 : W := mkw 0x502e081d040e8481 0x0502e081d040e848 0x4c3f381f1c0f8383 0x24c3f381f1c0f838

def z754 : W := mkw 0x100402293fffbff5 0x8100402293fffbff 0x100000001fffffff 0xf100000001ffffff

def z755 : W := mkw 0x1ff7c0001eeb6281 0x51ff7c0001eeb628 0xdfffc0001ffff38f 0xadfffc0001ffff38

def z756 : W := mkw 0x858037a009d00b60 0x8858037a009d00b6 0xbdc03fe01cf00ffc 0x7bdc03fe01cf00ff

def z757 : W := mkw 0x850037a009900b60 0x8850037a009900b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z758 : W := mkw 0xefbabd9480000000 0x0efbabd948000000 0xefffffffe0000000 0x0efffffffe000000

def z759 : W := mkw 0x10674000042b2000 0x010674000042b200 0xd3ffc00003fff00f 0x8d3ffc00003fff00

def z760 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0x4e3f3e1f1f0f8383 0x24e3f3e1f1f0f838

def z761 : W := mkw 0xa59c9998ac8c55d2 0x3a59c9998ac8c55d 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z762 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0x43ffc00003fff00f 0x843ffc00003fff00

def z763 : W := mkw 0xeffbfdd6c8c04000 0x7effbfdd6c8c0400 0xefffffffe0000000 0x0efffffffe000000

def z764 : W := mkw 0xcfa237a41bd00b60 0xbcfa237a41bd00b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z765 : W := mkw 0x607bc856c0000000 0x3607bc856c000000 0x42ffc6ffe0000000 0x042ffc6ffe000000

def z766 : W := mkw 0xcae366e75371aa24 0xbcae366e75371aa2 0x02c306e703738005 0x002c306e70373800

def z767 : W := mkw 0x45d9ee1d09e5ee81 0x545d9ee1d09e5ee8 0x21c0fe1f00f07f8c 0xe21c0fe1f00f07f8

def z768 : W := mkw 0x9ff7f5801eeb6140 0x59ff7f5801eeb614 0xffffffe01fffffff 0xfffffffe01ffffff

def z769 : W := mkw 0x502e0a1d170e8e81 0x0502e0a1d170e8e8 0xfc3f381f1f0f8f83 0x6fc3f381f1f0f8f8

def z770 : W := mkw 0x051491082c8c5550 0x0051491082c8c555 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z771 : W := mkw 0x607bc856c0000000 0x3607bc856c000000 0x603fc7ffe0000000 0x0603fc7ffe000000

def z772 : W := mkw 0x6a7bec56c0000000 0x36a7bec56c000000 0xefffffffe0000000 0x0efffffffe000000

def z773 : W := mkw 0xfffbfdd6dae32000 0x7fffbfdd6dae3200 0xfffffffffff3800d 0x0fffffffffff3800

def z774 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0x4effc0001f7ff007 0x84effc0001f7ff00

def z775 : W := mkw 0x9ae366e35373aa24 0xd9ae366e35373aa2 0x02c306e703738005 0x002c306e70373800

def z776 : W := mkw 0x9fa237a01bd20b60 0xd9fa237a01bd20b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z777 : W := mkw 0xe0083fffe1149df6 0x2e0083fffe1149df 0x20003fffe0000ff0 0x720003fffe0000ff

def z778 : W := mkw 0x3ff7d1009eeb6142 0x53ff7d1009eeb614 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z779 : W := mkw 0x0041406260313034 0x0004140626031303 0xf3c3c7ffe3fff07f 0x9f3c3c7ffe3fff07

def z780 : W := mkw 0xdaae2e9d170e8e81 0x0daae2e9d170e8e8 0xfeff3eff1f0f8f83 0x6feff3eff1f0f8f8

def z781 : W := mkw 0x5a2e2e3d171e8ea1 0x05a2e2e3d171e8ea 0xfeff3eff1f7f8f87 0x6feff3eff1f7f8f8

def z782 : W := mkw 0x103680001eeb6000 0x5103680001eeb600 0x103c00001ffff00f 0x8103c00001ffff00

def z783 : W := mkw 0x9ff7d1801eeb6000 0x59ff7d1801eeb600 0xdfffc1e01ffff00f 0x8dfffc1e01ffff00

def z784 : W := mkw 0xeffbfdd6dac00000 0x3effbfdd6dac0000 0xeffffffffc000000 0x0effffffffc00000

def z785 : W := mkw 0x0041404a60253410 0x00041404a6025341 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z786 : W := mkw 0x9ff7c0c25eeb6000 0x79ff7c0c25eeb600 0xdfffc0e01ffff00f 0x8dfffc0e01ffff00

def z787 : W := mkw 0x1a2e0a19170e8c80 0x01a2e0a19170e8c8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z788 : W := mkw 0xffbebd949eca41c2 0x7ffbebd949eca41c 0x0c3c38001c000380 0x20c3c38001c00038

def z789 : W := mkw 0x25189952c0000000 0x025189952c000000 0xed3cffffe0000000 0x0ed3cffffe000000

def z790 : W := mkw 0x60083f7fe1149ff7 0x060083f7fe1149ff 0x20003fffe0000ff0 0x720003fffe0000ff

def z791 : W := mkw 0xaf90b7a09bd00b60 0xbaf90b7a09bd00b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z792 : W := mkw 0x5a2e2e3d171e8ea1 0x05a2e2e3d171e8ea 0xfe3f3e1f1fff8fff 0x7fe3f3e1f1fff8ff

def z793 : W := mkw 0xcfa237a41bd00b60 0x8cfa237a41bd00b6 0xbfc33fe71ff00ffc 0x7bfc33fe71ff00ff

def z794 : W := mkw 0x8f8035a01ad00360 0x88f8035a01ad0036 0xbdc039e01cf00ffc 0x7bdc039e01cf00ff

def z795 : W := mkw 0x1ff7c0001eeb61c2 0x51ff7c0001eeb61c 0xdfffc0001ffff38f 0xadfffc0001ffff38

def z796 : W := mkw 0x4ffbec5640000000 0x14ffbec564000000 0xefffffffe0000000 0x0efffffffe000000

def z797 : W := mkw 0x1a77c000162b6000 0x51a77c000162b600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z798 : W := mkw 0xeffbecd6c0000000 0x3effbecd6c000000 0xcfffc6ffe0000000 0x0cfffc6ffe000000

def z799 : W := mkw 0x800037a01bd00b60 0x8800037a01bd00b6 0xb3c03fe01ff00ffc 0x7b3c03fe01ff00ff

def z800 : W := mkw 0x5ff7e4041eeb6201 0x55ff7e4041eeb620 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z801 : W := mkw 0xa5d1d1e2e8f17176 0x8a5d1d1e2e8f1717 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z802 : W := mkw 0x7a2e2e1db70e9e93 0x07a2e2e1db70e9e9 0xfe3f3e1fff0f8f83 0x6fe3f3e1fff0f8f8

def z803 : W := mkw 0x8f8035a008d00160 0x88f8035a008d0016 0xbfc03fe01cf00ffc 0x7bfc03fe01cf00ff

def z804 : W := mkw 0xefbabdd6c0000000 0x3efbabdd6c000000 0xaffc3fffe0000000 0x0affc3fffe000000

def z805 : W := mkw 0x5ff7c0465eeb6000 0x75ff7c0465eeb600 0xdfffc0071ffff00f 0x8dfffc0071ffff00

def z806 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0xff3fff1fff0f8f83 0x6ff3fff1fff0f8f8

def z807 : W := mkw 0x5a6f6c76763b32b5 0x05a6f6c76763b32b 0x0dfcf9e0fcf073fc 0xb0dfcf9e0fcf073f

def z808 : W := mkw 0x050013201bd00b60 0x8050013201bd00b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z809 : W := mkw 0xeafbecd6c0000000 0x3eafbecd6c000000 0xeefffeffe0000000 0x0eefffeffe000000

def z810 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0xff3ffe1f1f8fff8b 0xeff3ffe1f1f8fff8

def z811 : W := mkw 0xeffbfdd6c0000340 0xbeffbfdd6c000034 0xefffffffe0000380 0x2efffffffe000038

def z812 : W := mkw 0x9ff7e4801eeb6200 0xd9ff7e4801eeb620 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z813 : W := mkw 0x2551d142e8a17156 0x02551d142e8a1715 0x0100c100e0807078 0x90100c100e080707

def z814 : W := mkw 0xfffbfdd6dae36000 0x7fffbfdd6dae3600 0xefffffffe3f3f00d 0x8efffffffe3f3f00

def z815 : W := mkw 0x4a2e2e1d050c8c80 0x04a2e2e1d050c8c8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z816 : W := mkw 0x1ae74000166b2000 0x51ae74000166b200 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z817 : W := mkw 0x205dc85ae42d7496 0x0205dc85ae42d749 0x403cc018e00c7002 0x8403cc018e00c700

def z818 : W := mkw 0x1fb680001eeb6000 0x51fb680001eeb600 0x9ffc00001ffff00f 0x89ffc00001ffff00

def z819 : W := mkw 0xefbabfbda135bc34 0x3efbabfbda135bc3 0x1c3c380003fffc7f 0xd1c3c380003fffc7

def z820 : W := mkw 0x100402293fffff74 0xc100402293fffff7 0x100000001fffffff 0xf100000001ffffff

def z821 : W := mkw 0x251c99108c884140 0x0251c99108c88414 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z822 : W := mkw 0x0055c00004296000 0x00055c0000429600 0xd3ffc00003fff00f 0x8d3ffc00003fff00

def z823 : W := mkw 0x8f90b7a01bd04b60 0xd8f90b7a01bd04b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z824 : W := mkw 0xaf90b7a09bd00b60 0x8af90b7a09bd00b6 0xbfc0ffe0fff00ffc 0x7bfc0ffe0fff00ff

def z825 : W := mkw 0x9f8037a11bd28b61 0x89f8037a11bd28b6 0xbfc03fe01ff38ffd 0x7bfc03fe01ff38ff

def z826 : W := mkw 0x0551c00000212000 0x00551c0000021200 0xdfffc00003fff00f 0x8dfffc00003fff00

def z827 : W := mkw 0x1ae740001eeb6000 0x51ae740001eeb600 0xdeff00001ffff00f 0x8deff00001ffff00

def z828 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0x1d3cf900fc8c7ffa 0xf1d3cf900fc8c7ff

def z829 : W := mkw 0xeffbfdd6dae16000 0x7effbfdd6dae1600 0xfffffffffff0700c 0x8fffffffffff0700

def z830 : W := mkw 0xb5d5d3cbd70e8e81 0x3b5d5d3cbd70e8e8 0x11c0c1e0ff0f8f83 0x611c0c1e0ff0f8f8

def z831 : W := mkw 0xa5d9d9d2c0000000 0x3a5d9d9d2c000000 0xefffffffe0000000 0x0efffffffe000000

def z832 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0x5c3cf818fc8c7ffa 0xf5c3cf818fc8c7ff

def z833 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0xff3f3f1f1f8f8ffb 0x7ff3f3f1f1f8f8ff

def z834 : W := mkw 0xeffbfdd6c8800140 0x3effbfdd6c880014 0xefffffffe0800078 0x1efffffffe080007

def z835 : W := mkw 0x5a2e2c1d160e8681 0x05a2e2c1d160e868 0xde3f381f1f0f8383 0x2de3f381f1f0f838

def z836 : W := mkw 0x5a2e2e15170a8a81 0x05a2e2e15170a8a8 0xbe3f3e071f038f81 0x6be3f3e071f038f8

def z837 : W := mkw 0x05d5c0000ce96000 0x505d5c0000ce9600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z838 : W := mkw 0x1ff7c0425eeb6000 0x51ff7c0425eeb600 0xdfffc6e71ffff00f 0x8dfffc6e71ffff00

def z839 : W := mkw 0x255ddb73cdb9e9e6 0x0255ddb73cdb9e9e 0x0eff3ee71f738385 0x20eff3ee71f73838

def z840 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0x2eff3fffe0000000 0x02eff3fffe000000

def z841 : W := mkw 0xdff7e4841eeb6000 0x7dff7e4841eeb600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z842 : W := mkw 0xbff7d1809eeb6000 0x7bff7d1809eeb600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z843 : W := mkw 0xeffbfdd6c0000281 0x3effbfdd6c000028 0xefffffffe0000380 0x2efffffffe000038

def z844 : W := mkw 0x1fb680001eeb6000 0x51fb680001eeb600 0xde3f00001ffff00f 0x8de3f00001ffff00

def z845 : W := mkw 0xffbebd949eca43c3 0x8ffbebd949eca43c 0x0c3c38001c000380 0x20c3c38001c00038

def z846 : W := mkw 0xa59c9998accc55d2 0x8a59c9998accc55d 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z847 : W := mkw 0x607fc85fe42df496 0x3607fc85fe42df49 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z848 : W := mkw 0xf00c3dd6deeb6000 0x6f00c3dd6deeb600 0x30003ffffffff00f 0x830003ffffffff00

def z849 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0xfffff8001fffff8f 0xefffff8001fffff8

def z850 : W := mkw 0x15d5c0001eeb6000 0x515d5c0001eeb600 0xddfcc0001ffff00f 0x8ddfcc0001ffff00

def z851 : W := mkw 0x400c2e1d050c8e81 0x0400c2e1d050c8e8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z852 : W := mkw 0x1fb6826b7fdedc34 0x51fb6826b7fdedc3 0x2c3c07fffc000c70 0x52c3c07fffc000c7

def z853 : W := mkw 0xeffbfdd6c8800140 0x3effbfdd6c880014 0xeffffffffc000380 0x2effffffffc00038

def z854 : W := mkw 0x004d485b642db494 0x0004d485b642db49 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z855 : W := mkw 0xefbabdd6c0000000 0x3efbabdd6c000000 0xed3cffffe0000000 0x0ed3cffffe000000

def z856 : W := mkw 0xea2a3dd6c0000000 0x2ea2a3dd6c000000 0x2c3c3fffe0000000 0x02c3c3fffe000000

def z857 : W := mkw 0x307fc85be42ff496 0x5307fc85be42ff49 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z858 : W := mkw 0x25109309a984dd52 0x025109309a984dd5 0xf303c71fe38ffc7b 0xdf303c71fe38ffc7

def z859 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0xffc0fff8fff00ffc 0x7ffc0fff8fff00ff

def z860 : W := mkw 0xa0083ffbe1149ff6 0x8a0083ffbe1149ff 0x20003fffe0000ff0 0x720003fffe0000ff

def z861 : W := mkw 0x9ff7f5801eeb6340 0xd9ff7f5801eeb634 0xfffff9001fffffff 0xffffff9001ffffff

def z862 : W := mkw 0xeffbfdd6c0212000 0x3effbfdd6c021200 0xefffffffe00ff003 0x8efffffffe00ff00

def z863 : W := mkw 0x10040229371e9eb5 0x010040229371e9eb 0x100000001f0f8ff3 0x7100000001f0f8ff

def z864 : W := mkw 0x8fb2b7a01bd00b60 0x98fb2b7a01bd00b6 0xbffc3fe01ff00ffc 0x7bffc3fe01ff00ff

def z865 : W := mkw 0x8fa237a01bd00b60 0x88fa237a01bd00b6 0xffff3fe01ff00ffc 0x7ffff3fe01ff00ff

def z866 : W := mkw 0x0500112008900160 0x0050011200890016 0xbdc039e01cf00ffc 0x7bdc039e01cf00ff

def z867 : W := mkw 0x5a2e2c1c160e0480 0x05a2e2c1c160e048 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z868 : W := mkw 0xdae366e653732a20 0xfdae366e653732a2 0x02c306e703738005 0x002c306e70373800

def z869 : W := mkw 0x1555c0001eeb6000 0x41555c0001eeb600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z870 : W := mkw 0x0a63404240000000 0x00a6340424000000 0xefffc7ffe0000000 0x0efffc7ffe000000

def z871 : W := mkw 0x15f7c0000ceb6000 0x515f7c0000ceb600 0xd3ffc00003fff00f 0x8d3ffc00003fff00

def z872 : W := mkw 0x1ff7d1001eeb6140 0x51ff7d1001eeb614 0xdfffc1001ffff07f 0x9dfffc1001ffff07

def z873 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0xffffffffe3f0000c 0x0ffffffffe3f0000

def z874 : W := mkw 0x0f8026201bd00a20 0x00f8026201bd00a2 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z875 : W := mkw 0x5a262605170a8a01 0x05a262605170a8a0 0xfe3f3e071f0f8f83 0x6fe3f3e071f0f8f8

def z876 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0xffffc118fffff00f 0x8ffffc118fffff00

def z877 : W := mkw 0xa5d1d1e2c8f16160 0xfa5d1d1e2c8f1616 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z878 : W := mkw 0x1ff7c000162b2000 0x11ff7c000162b200 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z879 : W := mkw 0xc0083fff61149ff5 0x8c0083fff61149ff 0x20003fffe0000ff0 0x720003fffe0000ff

def z880 : W := mkw 0x051480000ca96000 0x0051480000ca9600 0xdd3cc0001ffff00f 0x8dd3cc0001ffff00

def z881 : W := mkw 0xdae366e75333aa25 0x3dae366e75333aa2 0x02c306e703738005 0x002c306e70373800

def z882 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0x1dc039e01ff00ffc 0x71dc039e01ff00ff

def z883 : W := mkw 0x1ff7e4001eeb6200 0x51ff7e4001eeb620 0xdffff8001ffff38f 0xadffff8001ffff38

def z884 : W := mkw 0x858037a01bd00b60 0x8858037a01bd00b6 0x31c03fe01ff00ffc 0x731c03fe01ff00ff

def z885 : W := mkw 0xd5ae19bd0cde85e1 0x8d5ae19bd0cde85e 0x41ff01ff00ff807f 0x141ff01ff00ff807

def z886 : W := mkw 0x0a0c2e19170c8e80 0x00a0c2e19170c8e8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z887 : W := mkw 0x20080a7be1149cb6 0x020080a7be1149cb 0x200007ffe0000c70 0x5200007ffe0000c7

def z888 : W := mkw 0x40080a7f61149cb5 0x040080a7f61149cb 0x200007ffe0000c70 0x5200007ffe0000c7

def z889 : W := mkw 0x1577c0001eeb6000 0x51577c0001eeb600 0xdd3fc0001ffff00f 0x8dd3fc0001ffff00

def z890 : W := mkw 0xcaeb6cd640000000 0x3caeb6cd64000000 0xefffffffe0000000 0x0efffffffe000000

def z891 : W := mkw 0x8a8037a01bd00b60 0x88a8037a01bd00b6 0x32c03fe01ff00ffc 0x732c03fe01ff00ff

def z892 : W := mkw 0x00040229253dfcb6 0x000040229253dfcb 0x1000000003fffc7f 0xd1000000003fffc7

def z893 : W := mkw 0x10040229253fbcb5 0x010040229253fbcb 0x1000000003fffc7f 0xd1000000003fffc7

def z894 : W := mkw 0x104540425eeb6000 0x4104540425eeb600 0xf3c3c7fffffff00f 0x8f3c3c7fffffff00

def z895 : W := mkw 0x5a2e2e1d370ede93 0x05a2e2e1d370ede9 0xfe3f3e1f1f0fff83 0xefe3f3e1f1f0fff8

def z896 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0xffffffffe30f8003 0x0ffffffffe30f800

def z897 : W := mkw 0x100c0a19170e8e81 0x0100c0a19170e8e8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z898 : W := mkw 0xcf8037a51bd08b61 0x8cf8037a51bd08b6 0xbfc03fe71ff00ffc 0x7bfc03fe71ff00ff

def z899 : W := mkw 0xe5fbfdd6c0000000 0x3e5fbfdd6c000000 0x61ffffffe0000000 0x061ffffffe000000

def z900 : W := mkw 0x1af7c000166b6000 0x51af7c000166b600 0xd3ffc00003fff00f 0x8d3ffc00003fff00

def z901 : W := mkw 0x5aae2e1d174e8e81 0x55aae2e1d174e8e8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z902 : W := mkw 0x251c9919ac8cd5d2 0x0251c9919ac8cd5d 0xfd3ff91ffc8ffffb 0xffd3ff91ffc8ffff

def z903 : W := mkw 0x251c9910ac8851d2 0x0251c9910ac8851d 0xbd3cf900fc807ff8 0xfbd3cf900fc807ff

def z904 : W := mkw 0x0ff3c0001ae12000 0x10ff3c0001ae1200 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z905 : W := mkw 0x4a2a2e1d13048e00 0x04a2a2e1d13048e0 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z906 : W := mkw 0x0041426b6135bc34 0x00041426b6135bc3 0xffc3ffffffffffff 0xfffc3fffffffffff

def z907 : W := mkw 0x406b485640000000 0x0406b48564000000 0xe3ffc7ffe0000000 0x0e3ffc7ffe000000

def z908 : W := mkw 0x5a2e2c14160a0281 0x05a2e2c14160a028 0xfe3f3e1f1f0f8383 0x2fe3f3e1f1f0f838

def z909 : W := mkw 0x502e2e1d050e8e81 0x0502e2e1d050e8e8 0xfc3f3e1f1c0f8f83 0x6fc3f3e1f1c0f8f8

def z910 : W := mkw 0x101480001eeb6000 0x4101480001eeb600 0x503cc0001ffff00f 0x8503cc0001ffff00

def z911 : W := mkw 0x502e0a1d050e8c81 0x0502e0a1d050e8c8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z912 : W := mkw 0x0ff3c26b61149c34 0x10ff3c26b61149c3 0xefffc7ffe0000c70 0x5efffc7ffe0000c7

def z913 : W := mkw 0x25d1d162e8f17176 0x525d1d162e8f1717 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z914 : W := mkw 0x8f8011a01ad00160 0x88f8011a01ad0016 0xbfc039e01ff00ffc 0x7bfc039e01ff00ff

def z915 : W := mkw 0x1af7c000166b6000 0x51af7c000166b600 0xdeffc0001f7ff007 0x8deffc0001f7ff00

def z916 : W := mkw 0xe07bfdd6c0000000 0x3e07bfdd6c000000 0xe3ffffffe0000000 0x0e3ffffffe000000

def z917 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0xfffcfff8fc8c7ffa 0xffffcfff8fc8c7ff

def z918 : W := mkw 0x0073c04240000000 0x10073c0424000000 0xe3ffc7ffe0000000 0x0e3ffc7ffe000000

def z919 : W := mkw 0x5a2e2e1d370e9e91 0x05a2e2e1d370e9e9 0xfe3f3e1f1f8ffffb 0xffe3f3e1f1f8ffff

def z920 : W := mkw 0x0ff3c2292135bc34 0x10ff3c2292135bc3 0xdfffc00003fffc7f 0xddfffc00003fffc7

def z921 : W := mkw 0xe0497dd6c0212000 0x2e0497dd6c021200 0xf3c3ffffe3fff00f 0x8f3c3ffffe3fff00

def z922 : W := mkw 0xe559fdd6c0000000 0x2e559fdd6c000000 0xefffffffe0000000 0x0efffffffe000000

def z923 : W := mkw 0x6f7bfd56c0000000 0x06f7bfd56c000000 0xefffffffe0000000 0x0efffffffe000000

def z924 : W := mkw 0x8a8026a01bd00b60 0x88a8026a01bd00b6 0xbec03ee01ff00ffc 0x7bec03ee01ff00ff

def z925 : W := mkw 0x100402293fbffff7 0x0100402293fbffff 0x100000001fffffff 0xf100000001ffffff

def z926 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0x2d3cf918fc807ff8 0xf2d3cf918fc807ff

def z927 : W := mkw 0xeffbfdd6c0212000 0x3effbfdd6c021200 0xefffffffe0f0700c 0x8efffffffe0f0700

def z928 : W := mkw 0x0a63400000212000 0x00a6340000021200 0xdfffc00003fff00f 0x8dfffc00003fff00

def z929 : W := mkw 0x8f8037a11bd08b60 0x88f8037a11bd08b6 0xbfc33fe71ff38ffd 0x7bfc33fe71ff38ff

def z930 : W := mkw 0xeffbfdd6dae12000 0x3effbfdd6dae1200 0xfffffffffffff00f 0x8fffffffffffff00

def z931 : W := mkw 0x0041426241312820 0x0004142624131282 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z932 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0xffc0ffe01ffc7ffe 0xfffc0ffe01ffc7ff

def z933 : W := mkw 0x707fc85fe42fb495 0x3707fc85fe42fb49 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z934 : W := mkw 0xdaae2e9d170e8e81 0x3daae2e9d170e8e8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z935 : W := mkw 0x0a0026201bd00b60 0x80a0026201bd00b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z936 : W := mkw 0x9ff7f5801eeb6000 0x59ff7f5801eeb600 0xdffff8001ffff00f 0x8dffff8001ffff00

def z937 : W := mkw 0x5a2e2e3d171e8ea1 0x05a2e2e3d171e8ea 0xfe3f3fff1f0f8ff3 0x7fe3f3fff1f0f8ff

def z938 : W := mkw 0xffbebd949eca4340 0xfffbebd949eca434 0x0c3c38001c000380 0x20c3c38001c00038

def z939 : W := mkw 0x000402293ffdfff6 0x8000402293ffdfff 0x100000001fffffff 0xf100000001ffffff

def z940 : W := mkw 0x5a2e2c1d160e8681 0x05a2e2c1d160e868 0xfc3f381f1c0f8f83 0x6fc3f381f1c0f8f8

def z941 : W := mkw 0xe5fbd9d6c0000000 0x3e5fbd9d6c000000 0xe3ffc7ffe0000000 0x0e3ffc7ffe000000

def z942 : W := mkw 0xa5d1d1c2e8e17152 0x7a5d1d1c2e8e1715 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z943 : W := mkw 0x259c9918accc55d2 0x0259c9918accc55d 0xfdfcf918fcfc7ffe 0xffdfcf918fcfc7ff

def z944 : W := mkw 0x1f9480001eeb6000 0x41f9480001eeb600 0xdffcc0001ffff00f 0x8dffcc0001ffff00

def z945 : W := mkw 0xe018bdd6c0000000 0x2e018bdd6c000000 0x603cffffe0000000 0x0603cffffe000000

def z946 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0xffc33fff1ff00ffc 0x7ffc33fff1ff00ff

def z947 : W := mkw 0x050c19182c8c15d0 0x0050c19182c8c15d 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z948 : W := mkw 0x5a2e081d160e8481 0x05a2e081d160e848 0xfe3f381f1f0f8f83 0x6fe3f381f1f0f8f8

def z949 : W := mkw 0xeafbecd6c0000000 0x3eafbecd6c000000 0xe3ffc7ffe0000000 0x0e3ffc7ffe000000

def z950 : W := mkw 0x10040229253ffc34 0x410040229253ffc3 0x1000000003fffc7f 0xd1000000003fffc7

def z951 : W := mkw 0xeffbfdd6c8804142 0x3effbfdd6c880414 0xefffffffe0000000 0x0efffffffe000000

def z952 : W := mkw 0xeffbfdd6c8c00000 0x3effbfdd6c8c0000 0xefffffffe0f0000c 0x0efffffffe0f0000

def z953 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0x2e3f3e1f1f038f81 0x62e3f3e1f1f038f8

def z954 : W := mkw 0x6ffbc856c0000000 0x36ffbc856c000000 0xefffc7ffe0000000 0x0efffc7ffe000000

def z955 : W := mkw 0x100402293fdedff3 0x8100402293fdedff 0x100000001fffffff 0xf100000001ffffff

def z956 : W := mkw 0xdfa237a41bd20b61 0x8dfa237a41bd20b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z957 : W := mkw 0xdae366e75373aa25 0x8dae366e75373aa2 0x02c306e703738005 0x002c306e70373800

def z958 : W := mkw 0xeffbfdd6c8800000 0x3effbfdd6c880000 0xfffffffffc800008 0x0fffffffffc80000

def z959 : W := mkw 0x2ffbd952c0000000 0x12ffbd952c000000 0xefffffffe0000000 0x0efffffffe000000

def z960 : W := mkw 0x1077c000042b6000 0x51077c000042b600 0x42ffc000037ff007 0x842ffc000037ff00

def z961 : W := mkw 0x0f8013201bd00960 0x00f8013201bd0096 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z962 : W := mkw 0x1ff7c0425eeb6000 0x51ff7c0425eeb600 0xdfffc01ffffff00f 0x8dfffc01ffffff00

def z963 : W := mkw 0x651c991dac8cd5d3 0x0651c991dac8cd5d 0xfd3cf91ffc8c7ffa 0xffd3cf91ffc8c7ff

def z964 : W := mkw 0x200c1918a40c15d2 0x0200c1918a40c15d 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z965 : W := mkw 0xeffbfdd6c0000140 0x3effbfdd6c000014 0xefffffffe0000ff0 0x7efffffffe0000ff

def z966 : W := mkw 0x0000022001100820 0x0000002200110082 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z967 : W := mkw 0x3ff7d1009eeb6000 0x53ff7d1009eeb600 0xdfffc100fffff00f 0x8dfffc100fffff00

def z968 : W := mkw 0xeffbfdd6c8c00140 0xbeffbfdd6c8c0014 0xefffffffe0000000 0x0efffffffe000000

def z969 : W := mkw 0x25149100ac885152 0x025149100ac88515 0xfd3cf900fc8c7ffa 0xffd3cf900fc8c7ff

def z970 : W := mkw 0x351c9919ac8ed5d3 0x0351c9919ac8ed5d 0xfd3cf918fc8ffffb 0xffd3cf918fc8ffff

def z971 : W := mkw 0xfffbfdd6d2632000 0x7fffbfdd6d263200 0xffffffffe3fff00f 0x8ffffffffe3fff00

def z972 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0xffc33fe01fff8fff 0x7ffc33fe01fff8ff

def z973 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0x2ec03fe01f700ff4 0x72ec03fe01f700ff

def z974 : W := mkw 0xaf90b7a09bd04b62 0x8af90b7a09bd04b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z975 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0x1e3f3e071f0f8f83 0x61e3f3e071f0f8f8

def z976 : W := mkw 0x00040229253dbcb4 0x000040229253dbcb 0x100000001fffffff 0xf100000001ffffff

def z977 : W := mkw 0x15f7c0001eeb6000 0x515f7c0001eeb600 0x51ffc0001ffff00f 0x851ffc0001ffff00

def z978 : W := mkw 0x1ff7d1001eeb6140 0x51ff7d1001eeb614 0xdffff8001ffff38f 0xadffff8001ffff38

def z979 : W := mkw 0x1fb680001eeb6000 0x51fb680001eeb600 0xdd3cc0001ffff00f 0x8dd3cc0001ffff00

def z980 : W := mkw 0x1ff7c0001eeb6340 0xd1ff7c0001eeb634 0xdfffc0001ffff38f 0xadfffc0001ffff38

def z981 : W := mkw 0xeffbfdd6c0212000 0x3effbfdd6c021200 0xefffffffe3738005 0x0efffffffe373800

def z982 : W := mkw 0x507fc85f642ff495 0x5507fc85f642ff49 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z983 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0x4efffeffe0000000 0x04efffeffe000000

def z984 : W := mkw 0xfffbfdd6d2020201 0x3fffbfdd6d202020 0xefffffffe0000000 0x0efffffffe000000

def z985 : W := mkw 0xda2e2ebd171e8ea1 0x8da2e2ebd171e8ea 0xfe3f3eff1f0f8f83 0x6fe3f3eff1f0f8f8

def z986 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0x1dfcc0001ffff00f 0x81dfcc0001ffff00

def z987 : W := mkw 0xeffbfdd6dac00340 0xbeffbfdd6dac0034 0xfffffffffff0038c 0x2fffffffffff0038

def z988 : W := mkw 0x858013a01bd00b60 0x8858013a01bd00b6 0xbdc039e01ff00ffc 0x7bdc039e01ff00ff

def z989 : W := mkw 0x1a6740001eeb6000 0x41a6740001eeb600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z990 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0x6c3f3e1f1c0f8f83 0x66c3f3e1f1c0f8f8

def z991 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0x6c3fffffe0000000 0x06c3fffffe000000

def z992 : W := mkw 0xdaae2ebd175e8ea1 0x8daae2ebd175e8ea 0xffff3fff1fff8fff 0x7ffff3fff1fff8ff

def z993 : W := mkw 0xeffbfdd6c8804000 0x3effbfdd6c880400 0xefffffffe0807008 0x8efffffffe080700

def z994 : W := mkw 0x201c8818ac8c55d2 0x0201c8818ac8c55d 0xfc3cf818fc8c7ffa 0xffc3cf818fc8c7ff

def z995 : W := mkw 0x0073c00000212000 0x10073c0000021200 0xd3ffc00003fff00f 0x8d3ffc00003fff00

def z996 : W := mkw 0x100402293ffffeb5 0x4100402293ffffeb 0x100000001fffffff 0xf100000001ffffff

def z997 : W := mkw 0x0f0037201b900b60 0x00f0037201b900b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z998 : W := mkw 0x8a8037a013500b60 0x88a8037a013500b6 0xbec03fe01f700ff4 0x7bec03fe01f700ff

def z999 : W := mkw 0xa59c9998ac8c55d2 0x0a59c9998ac8c55d 0xfdfcf9f8fc8c7ffa 0xffdfcf9f8fc8c7ff

def z1000 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0x6c3cf918fc0c7ff2 0xf6c3cf918fc0c7ff

def z1001 : W := mkw 0x858013a009d00960 0x8858013a009d0096 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z1002 : W := mkw 0xafd9fdd2c0000000 0x0afd9fdd2c000000 0xefffffffe0000000 0x0efffffffe000000

def z1003 : W := mkw 0xe0083fffe1149f74 0xae0083fffe1149f7 0x20003fffe0000ff0 0x720003fffe0000ff

def z1004 : W := mkw 0x151480001eeb6000 0x4151480001eeb600 0x1c3c00001ffff00f 0x81c3c00001ffff00

def z1005 : W := mkw 0x1f3680001eeb6000 0x41f3680001eeb600 0xdf3fc0001ffff00f 0x8df3fc0001ffff00

def z1006 : W := mkw 0x1077c000166b6000 0x51077c000166b600 0x403fc000037ff007 0x8403fc000037ff00

def z1007 : W := mkw 0x9ff7d1801eeb6140 0xd9ff7d1801eeb614 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z1008 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0x5c3fc0001ffff00f 0x85c3fc0001ffff00

def z1009 : W := mkw 0x5aae2e1d174e8e81 0x05aae2e1d174e8e8 0xfeff3e1f1f7f8f87 0x6feff3e1f1f7f8f8

def z1010 : W := mkw 0x5a2e2e1d370e9e91 0x05a2e2e1d370e9e9 0xfe3ffe1fff0fff83 0xefe3ffe1fff0fff8

def z1011 : W := mkw 0xea7bfdd6c0000000 0x3ea7bfdd6c000000 0xee3fffffe0000000 0x0ee3fffffe000000

def z1012 : W := mkw 0x0041426b6135bc34 0x00041426b6135bc3 0x43c3c7ffe3fff07f 0x943c3c7ffe3fff07

def z1013 : W := mkw 0x5a2e2e15170a8a81 0x05a2e2e15170a8a8 0xee3f3e1f1f038381 0x2ee3f3e1f1f03838

def z1014 : W := mkw 0x1ff7c0425eeb6000 0x51ff7c0425eeb600 0xdfffc1e0fffff00f 0x8dfffc1e0fffff00

def z1015 : W := mkw 0xef98bdd6c0000000 0x2ef98bdd6c000000 0xeffcffffe0000000 0x0effcffffe000000

def z1016 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0xff3ff918ff8ffffb 0xfff3ff918ff8ffff

def z1017 : W := mkw 0x0ff7c0000ca96000 0x10ff7c0000ca9600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z1018 : W := mkw 0x1ff3c00012632000 0x51ff3c0001263200 0xdfffc00003fff00f 0x8dfffc00003fff00

def z1019 : W := mkw 0xdaae2e9d174e8e81 0x8daae2e9d174e8e8 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z1020 : W := mkw 0xa5d1d1e2e8b17176 0x3a5d1d1e2e8b1717 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z1021 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0xff3fff1ffc8c7ffa 0xfff3fff1ffc8c7ff

def z1022 : W := mkw 0x251c9918ac8c55d2 0x0251c9918ac8c55d 0xfffcf918fffc7ffe 0xffffcf918fffc7ff

def z1023 : W := mkw 0x100402293ffffdf6 0x4100402293ffffdf 0x100000001fffffff 0xf100000001ffffff

def z1024 : W := mkw 0x000402292d9cddf6 0x0000402292d9cddf 0x100000001c8c7ffa 0xf100000001c8c7ff

def z1025 : W := mkw 0xeffbfdd6d2000200 0x3effbfdd6d200020 0xeffffffffc000380 0x2effffffffc00038

def z1026 : W := mkw 0x5ff7e4041eeb6000 0x55ff7e4041eeb600 0xdfffc6071ffff00f 0x8dfffc6071ffff00

def z1027 : W := mkw 0x8f8035801ac00140 0x08f8035801ac0014 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z1028 : W := mkw 0x259c9918accc55d2 0x5259c9918accc55d 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z1029 : W := mkw 0xe0083fbda1149ff3 0x8e0083fbda1149ff 0x20003fffe0000ff0 0x720003fffe0000ff

def z1030 : W := mkw 0x5a2e2e1d370e9e91 0x05a2e2e1d370e9e9 0xfe3f3f1fff0f8ff3 0x7fe3f3f1fff0f8ff

def z1031 : W := mkw 0xeffbfdd6c8e16000 0x7effbfdd6c8e1600 0xffffffffe3fff00f 0x8ffffffffe3fff00

def z1032 : W := mkw 0x0fd5c0001ee96000 0x00fd5c0001ee9600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z1033 : W := mkw 0xdff7e4c65eeb6000 0x7dff7e4c65eeb600 0xffffc7fffffff00f 0x8ffffc7fffffff00

def z1034 : W := mkw 0xbff7d1c2deeb6000 0x7bff7d1c2deeb600 0xffffc7fffffff00f 0x8ffffc7fffffff00

def z1035 : W := mkw 0xe03abdd6c0000000 0x3e03abdd6c000000 0x203c3fffe0000000 0x0203c3fffe000000

def z1036 : W := mkw 0x3ff7c042deeb6000 0x73ff7c042deeb600 0xdfffc000fffff00f 0x8dfffc000fffff00

def z1037 : W := mkw 0x5a2e2e15170a8a81 0x05a2e2e15170a8a8 0xde3f3e071f0f8383 0x2de3f3e071f0f838

def z1038 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0xffffc1001ffffc7f 0xdffffc1001ffffc7

def z1039 : W := mkw 0x5a2e2e3d371e9eb1 0x05a2e2e3d371e9eb 0xffffffffffffffff 0xffffffffffffffff

def z1040 : W := mkw 0xe518bdd6c0000000 0x2e518bdd6c000000 0x2c3c3fffe0000000 0x02c3c3fffe000000

def z1041 : W := mkw 0xeffbfdd6dac00140 0x3effbfdd6dac0014 0xfffffffffff00ffc 0x7fffffffffff00ff

def z1042 : W := mkw 0x5ae366675373aa25 0x55ae366675373aa2 0x02c306e703738005 0x002c306e70373800

def z1043 : W := mkw 0x657bd956c0000000 0x3657bd956c000000 0xefffffffe0000000 0x0efffffffe000000

def z1044 : W := mkw 0x1ff7c000166b6000 0x51ff7c000166b600 0xcfffc000037ff007 0x8cfffc000037ff00

def z1045 : W := mkw 0x9ff7f5c25eeb6000 0x59ff7f5c25eeb600 0xfffffffffffff00f 0x8fffffffffffff00

def z1046 : W := mkw 0x707fc85ee42f7492 0x7707fc85ee42f749 0x403fc01fe00ff003 0x8403fc01fe00ff00

def z1047 : W := mkw 0x1ff7d1001eeb6000 0x51ff7d1001eeb600 0xfffff9001ffff00f 0x8fffff9001ffff00

def z1048 : W := mkw 0xea6b7dd6c0000000 0x2ea6b7dd6c000000 0xefffffffe0000000 0x0efffffffe000000

def z1049 : W := mkw 0x1077c0001eeb6000 0x51077c0001eeb600 0xd3ffc0001ffff00f 0x8d3ffc0001ffff00

def z1050 : W := mkw 0x20081b39a1149df6 0x020081b39a1149df 0x20003918e0000ff0 0x720003918e0000ff

def z1051 : W := mkw 0x1af7c0001eeb6000 0x51af7c0001eeb600 0x52ffc0001ffff00f 0x852ffc0001ffff00

def z1052 : W := mkw 0xeaeb7dd6c0000000 0x3eaeb7dd6c000000 0xeeff3fffe0000000 0x0eeff3fffe000000

def z1053 : W := mkw 0x8f90b7a01bd00b60 0x88f90b7a01bd00b6 0xfffcffe01ff00ffc 0x7fffcffe01ff00ff

def z1054 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0xffff3e1f1fff8f8f 0x6ffff3e1f1fff8f8

def z1055 : W := mkw 0x1f77c0001eab6000 0x01f77c0001eab600 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z1056 : W := mkw 0x40082e3d21149eb5 0x040082e3d21149eb 0x20003e1f00000ff0 0x720003e1f00000ff

def z1057 : W := mkw 0x1a262609170e8e00 0x01a262609170e8e0 0xfe3f3e1f1f0f8f83 0x6fe3f3e1f1f0f8f8

def z1058 : W := mkw 0xe02a3dd6c0000000 0x2e02a3dd6c000000 0x603f3fffe0000000 0x0603f3fffe000000

def z1059 : W := mkw 0xe57bfdd6c0000000 0x3e57bfdd6c000000 0xed3fffffe0000000 0x0ed3fffffe000000

def z1060 : W := mkw 0x5a2e2c15160a8281 0x05a2e2c15160a828 0x0c3f38071c038381 0x20c3f38071c03838

def z1061 : W := mkw 0x60080a7fe1149c34 0x260080a7fe1149c3 0x200007ffe0000c70 0x5200007ffe0000c7

def z1062 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0xffffffffe0800c78 0x5ffffffffe0800c7

def z1063 : W := mkw 0x0000022921149c30 0x00000022921149c3 0xf3c3c7ffe3fffc7f 0xdf3c3c7ffe3fffc7

def z1064 : W := mkw 0x2059c852c0000000 0x02059c852c000000 0xe3ffc7ffe0000000 0x0e3ffc7ffe000000

def z1065 : W := mkw 0x4a2a2c5640000000 0x04a2a2c564000000 0xee3f3fffe0000000 0x0ee3f3fffe000000

def z1066 : W := mkw 0xcfeb7dd640000000 0x0cfeb7dd64000000 0xefffffffe0000000 0x0efffffffe000000

def z1067 : W := mkw 0x1ff7c0001eeb6140 0x51ff7c0001eeb614 0xdfffc0001fffffff 0xfdfffc0001ffffff

def z1068 : W := mkw 0x1a77c0001eeb6000 0x51a77c0001eeb600 0xde3fc0001ffff00f 0x8de3fc0001ffff00

def z1069 : W := mkw 0xeffbfdd6dac00340 0xbeffbfdd6dac0034 0xfffffffffc800ff8 0x7fffffffffc800ff

def z1070 : W := mkw 0x5a2e2c1d160e8681 0x05a2e2c1d160e868 0xee3f3e1f1c0f8383 0x2ee3f3e1f1c0f838

def z1071 : W := mkw 0x1fe740001eeb2000 0x01fe740001eeb200 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z1072 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0x2dc03fe01cf00ffc 0x72dc03fe01cf00ff

def z1073 : W := mkw 0xbff7f5c2deeb6000 0x7bff7f5c2deeb600 0xffffffe0fffff00f 0x8ffffffe0fffff00

def z1074 : W := mkw 0x1077c000042b6000 0x51077c000042b600 0x503fc00003fff00f 0x8503fc00003fff00

def z1075 : W := mkw 0xef3abdd6c0000000 0x2ef3abdd6c000000 0xef3fffffe0000000 0x0ef3fffffe000000

def z1076 : W := mkw 0x20081b7be1149c34 0x020081b7be1149c3 0x20003fffe0000c70 0x520003fffe0000c7

def z1077 : W := mkw 0xfffbfdd6d2020000 0x3fffbfdd6d202000 0xefffffffe3038001 0x0efffffffe303800

def z1078 : W := mkw 0x100400001eeb6000 0x4100400001eeb600 0xdc3c00001ffff00f 0x8dc3c00001ffff00

def z1079 : W := mkw 0x40082e7f61149c34 0x040082e7f61149c3 0x20003fffe0000c70 0x520003fffe0000c7

def z1080 : W := mkw 0x1ff7c0001eeb6000 0x51ff7c0001eeb600 0xffffc61f1ffff00f 0x8ffffc61f1ffff00

def z1081 : W := mkw 0xefbabdd6c0000000 0x3efbabdd6c000000 0xee3f3fffe0000000 0x0ee3f3fffe000000

def z1082 : W := mkw 0xcff3e4c640000000 0x3cff3e4c64000000 0xefffc7ffe0000000 0x0efffc7ffe000000

def z1083 : W := mkw 0x9fa237a01bd20b60 0x89fa237a01bd20b6 0xbfc33fe01ff38ffd 0x7bfc33fe01ff38ff

def z1084 : W := mkw 0xeffbfdd6d2400000 0x3effbfdd6d240000 0xefffffffe3700004 0x0efffffffe370000

def z1085 : W := mkw 0x25189910a8805152 0x025189910a880515 0xfd3cf918fc807ff8 0xffd3cf918fc807ff

def z1086 : W := mkw 0x000c08182c8c55d2 0x0000c08182c8c55d 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z1087 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0xfffffffffc000f80 0x6fffffffffc000f8

def z1088 : W := mkw 0xeffbfdd6c0000000 0x3effbfdd6c000000 0x2dfcffffe0000000 0x02dfcffffe000000

def z1089 : W := mkw 0xeffbfdd6d2000000 0x3effbfdd6d200000 0xffffffffff000000 0x0ffffffffff00000

def z1090 : W := mkw 0x201c9918a40c55d2 0x0201c9918a40c55d 0xfc3cf918fc0c7ff2 0xffc3cf918fc0c7ff

def z1091 : W := mkw 0x00080a7b61149cb4 0x000080a7b61149cb 0x20003fffe0000ff0 0x720003fffe0000ff

def z1092 : W := mkw 0x8f8037a01bd00b60 0x88f8037a01bd00b6 0x1ec03ee01ff00ffc 0x71ec03ee01ff00ff

def z1093 : W := mkw 0x5a2e2c1d040e8481 0x05a2e2c1d040e848 0xfe3f3e1f1c0f8f83 0x6fe3f3e1f1c0f8f8

def z1094 : W := mkw 0xe5d9fdd6c0000000 0x3e5d9fdd6c000000 0xedfcffffe0000000 0x0edfcffffe000000

def z1095 : W := mkw 0xfffbfdd6c0232000 0x7fffbfdd6c023200 0xefffffffe0038001 0x0efffffffe003800

def z1096 : W := mkw 0x1ff7e4001eeb6000 0x51ff7e4001eeb600 0xfffffe001ffff00f 0x8fffffe001ffff00

def z1097 : W := mkw 0x051c88182c8c5490 0x0051c88182c8c549 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z1098 : W := mkw 0x251c9918a40c1490 0x0251c9918a40c149 0xfd3cf918fc8c7ffa 0xffd3cf918fc8c7ff

def z1099 : W := mkw 0x1fb680001eca4000 0x01fb680001eca400 0xdfffc0001ffff00f 0x8dfffc0001ffff00

def z1100 : W := mkw 0x8a0037a013100b60 0x88a0037a013100b6 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z1101 : W := mkw 0x8f90b7a01bd04b60 0x88f90b7a01bd04b6 0xbfc0ffe01ff07ffc 0xfbfc0ffe01ff07ff

def z1102 : W := mkw 0x000402292dbdfc34 0x0000402292dbdfc3 0x100000001ffffc7f 0xd100000001ffffc7

def z1103 : W := mkw 0x0041426b6135beb5 0x00041426b6135beb 0xf3c3c7ffe3ffffff 0xff3c3c7ffe3fffff

def z1104 : W := mkw 0xfffbfdd6d2420000 0x7fffbfdd6d242000 0xefffffffe0000000 0x0efffffffe000000

def z1105 : W := mkw 0xe0083fffe1149eb5 0x2e0083fffe1149eb 0x20003fffe0000ff0 0x720003fffe0000ff

def z1106 : W := mkw 0xeffbfdd6c0612000 0x7effbfdd6c061200 0xefffffffe0700004 0x0efffffffe070000

def z1107 : W := mkw 0xa5d1d1e2e8f13174 0xba5d1d1e2e8f1317 0x01c0c1e0e0f0707c 0x901c0c1e0e0f0707

def z1108 : W := mkw 0x8f8037a009900960 0x08f8037a00990096 0xbfc03fe01ff00ffc 0x7bfc03fe01ff00ff

def z1109 : W := mkw 0x9ff7e4801eeb6000 0x59ff7e4801eeb600 0xdfffc6e01ffff00f 0x8dfffc6e01ffff00

def z1110 : W := mkw 0x102600001eeb6000 0x4102600001eeb600 0x503f00001ffff00f 0x8503f00001ffff00

def z1111 : W := mkw 0x5a2e2e1d170e8e81 0x05a2e2e1d170e8e8 0xffff3fff1f0f8f83 0x6ffff3fff1f0f8f8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z7,z2,z8,z5,z6]),(0,[z0,z1,z9,z2,z8,z5,z6])],[(0,[z10,z11,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z8,z12,z5,z6])],[(0,[z0,z13,z1,z2,z8,z5,z14]),(0,[z0,z1,z2,z3,z8,z15,z6]),(0,[z0,z1,z2,z8,z16,z5,z6])],[(0,[z0,z1,z2,z8,z17,z5,z6]),(0,[z0,z1,z2,z8,z18,z5,z6]),(0,[z0,z1,z19,z2,z8,z5,z6])],[(0,[z0,z20,z1,z2,z8,z5,z6]),(0,[z21,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z22,z6]),(0,[z0,z23,z1,z2,z8,z5,z6]),(0,[z0,z24,z1,z8,z5,z25,z6]),(0,[z0,z1,z9,z2,z8,z26,z6]),(0,[z0,z1,z2,z8,z5,z27,z6]),(0,[z0,z28,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z29,z6])],[(0,[z0,z1,z30,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z31]),(0,[z0,z32,z1,z2,z8,z5,z6])],[(0,[z0,z33,z34,z2,z8,z5,z6]),(0,[z35,z0,z1,z2,z8,z5,z6]),(0,[z36,z0,z1,z2,z8,z5,z6]),(0,[z37,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z38,z5,z6])],[(0,[z39,z0,z2,z8,z5,z40,z6]),(0,[z0,z1,z41,z2,z8,z5,z6]),(0,[z42,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z43]),(0,[z44,z0,z1,z2,z8,z45,z6]),(0,[z46,z0,z1,z2,z8,z5,z6])]],
   [[(0,[z0,z1,z2,z8,z47,z5,z6]),(0,[z0,z1,z2,z8,z48,z5,z6]),(0,[z0,z1,z2,z49,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z50,z6]),(0,[z0,z1,z2,z8,z5,z51,z6])],[(0,[z10,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z52,z5,z6]),(0,[z53,z0,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z54,z8,z5,z6]),(0,[z0,z1,z2,z8,z55,z5,z6]),(1,[z0,z2,z8,z5,z56,z6]),(0,[z57,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z58,z2,z8,z5,z6]),(0,[z0,z59,z1,z2,z8,z5,z6])],[(0,[z0,z60,z2,z61,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z62]),(1,[z0,z1,z2,z8,z63,z6]),(0,[z0,z24,z64,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z65,z6,z66])],[(0,[z67,z0,z1,z2,z8,z5,z6]),(0,[z44,z0,z1,z2,z8,z68,z6]),(1,[z0,z1,z2,z8,z5,z69]),(0,[z70,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z71,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z72,z6])],[(0,[z73,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z8,z5,z6]),(0,[z0,z1,z2,z74,z8,z5,z6]),(0,[z0,z1,z2,z75,z8,z5,z6]),(0,[z76,z0,z1,z2,z8,z5,z77]),(0,[z0,z78,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z79,z8,z5,z6]),(0,[z0,z1,z2,z80,z8,z5,z6]),(0,[z0,z1,z2,z81,z8,z5,z6])],[(0,[z39,z0,z1,z2,z8,z5,z82]),(0,[z0,z83,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z84,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z85,z6]),(0,[z0,z1,z2,z86,z8,z5,z6])],[(1,[z0,z1,z2,z8,z5,z82]),(0,[z0,z87,z1,z2,z8,z5,z6]),(0,[z88,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z89]),(1,[z0,z90,z2,z8,z5,z6]),(0,[z0,z1,z91,z2,z8,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z92,z5,z6]),(0,[z0,z93,z1,z2,z8,z5,z6]),(0,[z0,z94,z1,z2,z8,z5,z6]),(0,[z0,z1,z3,z8,z95,z5,z6])],[(1,[z96,z1,z61,z8,z5,z6]),(0,[z0,z1,z2,z8,z97,z5,z6]),(0,[z0,z98,z1,z2,z8,z5,z6])],[(0,[z0,z99,z1,z2,z8,z5,z6]),(1,[z0,z1,z2,z8,z5,z100]),(0,[z0,z1,z2,z8,z5,z101,z6]),(0,[z0,z1,z2,z8,z102,z5,z6])],[(0,[z103,z0,z33,z1,z2,z8,z5]),(0,[z0,z104,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z105,z6]),(0,[z0,z1,z2,z8,z106,z5,z6]),(0,[z0,z1,z2,z8,z5,z107,z6]),(0,[z0,z108,z1,z2,z8,z5,z6])],[(0,[z0,z109,z110,z2,z8,z5,z6]),(0,[z0,z1,z111,z2,z8,z5,z6]),(0,[z0,z112,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z40,z6]),(0,[z0,z113,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z114,z6]),(0,[z0,z2,z8,z115,z5,z116,z6]),(0,[z0,z24,z1,z2,z8,z117,z6])],[(0,[z0,z1,z2,z8,z5,z56,z6]),(0,[z0,z33,z1,z2,z8,z5,z40]),(0,[z0,z1,z2,z8,z95,z5,z6]),(0,[z0,z118,z1,z2,z8,z5,z6])],[(0,[z119,z0,z1,z2,z8,z5,z6]),(0,[z11,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z76,z0,z33,z1,z2,z8,z5]),(0,[z120,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z121,z6]),(0,[z0,z1,z2,z8,z5,z122,z6]),(0,[z0,z1,z2,z8,z5,z123,z6])],[(0,[z0,z1,z2,z8,z5,z6,z124]),(0,[z0,z125,z1,z2,z8,z5,z6]),(0,[z0,z13,z1,z2,z8,z5,z22]),(0,[z0,z126,z1,z2,z8,z5,z6])],[(0,[z127,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z128,z2,z8,z5,z6]),(0,[z0,z109,z2,z8,z5,z6,z129]),(0,[z0,z1,z8,z5,z27,z6,z130]),(0,[z0,z1,z2,z8,z131,z5,z6]),(0,[z0,z1,z132,z2,z8,z5,z6]),(0,[z0,z1,z2,z133,z8,z5,z6]),(0,[z0,z1,z2,z134,z8,z5,z6])],[(0,[z39,z0,z109,z2,z8,z5,z6]),(0,[z0,z1,z2,z135,z8,z5,z6])],[(0,[z136,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z137,z6]),(1,[z0,z1,z8,z138,z5,z6]),(0,[z139,z1,z2,z8,z5,z68,z6]),(1,[z0,z140,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z100]),(0,[z0,z1,z2,z8,z5,z141,z6]),(0,[z142,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z143,z6])],[(0,[z144,z0,z1,z2,z8,z5,z6]),(0,[z0,z145,z1,z2,z8,z115,z6]),(0,[z0,z1,z2,z8,z5,z66,z129])],[(1,[z0,z146,z1,z2,z8,z5]),(0,[z0,z1,z2,z8,z147,z5,z6]),(1,[z11,z0,z1,z95,z5,z6]),(0,[z0,z1,z9,z2,z8,z117,z6]),(0,[z0,z148,z1,z2,z8,z5,z6])],[(0,[z149,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z150]),(1,[z0,z151,z1,z2,z8,z6]),(0,[z0,z1,z2,z152,z8,z92,z6]),(0,[z76,z0,z153,z1,z2,z8,z5]),(0,[z0,z154,z110,z2,z8,z5,z6]),(0,[z0,z155,z2,z8,z65,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z66])]],
   [[(0,[z67,z156,z1,z2,z8,z5,z6]),(0,[z11,z0,z1,z157,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z25,z6]),(0,[z0,z2,z8,z5,z27,z158,z6])],[(0,[z0,z1,z159,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z138,z5,z6]),(0,[z0,z1,z2,z8,z5,z160,z6]),(1,[z0,z1,z2,z161,z5,z6]),(1,[z0,z162,z2,z8,z5,z6]),(0,[z0,z163,z1,z2,z8,z5,z6]),(0,[z164,z0,z1,z2,z8,z5,z6]),(0,[z165,z0,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z166,z5,z6]),(0,[z0,z1,z2,z167,z8,z5,z6]),(0,[z0,z1,z168,z2,z8,z5,z6]),(0,[z0,z1,z2,z169,z8,z5,z6]),(0,[z0,z170,z1,z2,z8,z5,z6]),(0,[z171,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z172,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z173,z6]),(0,[z174,z0,z1,z8,z5,z27,z6]),(1,[z0,z59,z2,z8,z5,z6])],[(0,[z174,z0,z1,z2,z8,z5,z129]),(0,[z175,z0,z1,z2,z8,z5,z6]),(0,[z176,z0,z1,z2,z8,z5,z6])],[(0,[z0,z2,z8,z45,z5,z56,z6]),(0,[z0,z154,z1,z177,z8,z5,z6]),(0,[z0,z154,z2,z8,z5,z6,z129]),(0,[z174,z0,z1,z2,z8,z5,z27]),(1,[z178,z0,z1,z2,z8,z179])],[(0,[z0,z1,z2,z8,z5,z180,z6]),(0,[z0,z1,z2,z8,z5,z6,z181])],[(0,[z44,z0,z24,z1,z2,z8,z6]),(0,[z182,z0,z1,z2,z8,z5,z6]),(0,[z0,z145,z109,z2,z8,z5,z6]),(0,[z0,z145,z1,z2,z8,z5,z141]),(0,[z0,z1,z2,z8,z5,z183,z6])]],
   [[(0,[z184,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z140,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z185,z6]),(0,[z0,z186,z1,z2,z8,z5,z6])],[(0,[z187,z0,z1,z2,z8,z5,z6]),(0,[z0,z34,z2,z8,z5,z6,z129]),(0,[z0,z188,z1,z2,z8,z5,z6]),(0,[z76,z1,z2,z8,z5,z189,z6]),(0,[z0,z153,z1,z2,z8,z5,z129]),(0,[z0,z1,z157,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z190,z5,z6])],[(0,[z191,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z192,z6])],[(0,[z0,z1,z2,z193,z8,z5,z6]),(0,[z0,z156,z2,z8,z5,z6,z129]),(1,[z0,z1,z2,z194,z5,z6]),(0,[z0,z1,z2,z8,z5,z195,z6]),(0,[z0,z1,z196,z2,z8,z5,z6]),(0,[z197,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z81,z8,z117,z6]),(0,[z0,z1,z2,z8,z198,z5,z6])],[(0,[z0,z1,z2,z54,z61,z5,z6]),(0,[z199,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z200,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z201,z5,z6]),(0,[z0,z1,z2,z8,z5,z202,z6]),(0,[z178,z0,z1,z2,z8,z179,z5])],[(0,[z0,z203,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z204,z6])],[(0,[z0,z1,z2,z8,z205,z5,z6]),(0,[z0,z1,z206,z2,z8,z5,z129])],[(0,[z39,z0,z1,z2,z8,z5,z207]),(0,[z0,z1,z2,z135,z8,z92,z5]),(1,[z208,z1,z2,z4,z5,z6]),(0,[z0,z1,z206,z2,z8,z5,z27])]],
   [[(0,[z39,z0,z156,z2,z8,z5,z6]),(1,[z0,z1,z2,z8,z5,z207]),(0,[z209,z0,z1,z2,z8,z5,z6])],[(0,[z210,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z211,z2,z8,z5,z6])],[(0,[z212,z0,z1,z2,z8,z5,z6]),(0,[z139,z0,z1,z9,z2,z8,z6]),(0,[z0,z1,z2,z8,z5,z213,z6]),(0,[z0,z113,z1,z2,z8,z117,z6]),(0,[z0,z214,z1,z2,z8,z5,z6])],[(0,[z67,z0,z154,z2,z8,z5,z6]),(0,[z0,z215,z1,z2,z8,z5,z6]),(1,[z0,z2,z8,z5,z216,z6]),(0,[z0,z1,z2,z8,z5,z40,z189]),(0,[z0,z1,z2,z8,z5,z69,z6]),(0,[z0,z1,z2,z217,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z218,z6])],[(0,[z96,z0,z1,z219,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z220,z6]),(0,[z0,z1,z2,z8,z221,z5,z6]),(0,[z0,z222,z1,z2,z8,z5,z6]),(1,[z0,z223,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z224,z5,z6]),(0,[z225,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z226,z5,z6]),(0,[z0,z227,z1,z2,z8,z5,z6]),(0,[z0,z228,z1,z2,z8,z5,z6]),(1,[z0,z1,z2,z81,z131,z6])],[(0,[z0,z229,z1,z2,z8,z5,z6]),(1,[z230,z0,z1,z8,z5,z6]),(0,[z0,z231,z1,z2,z8,z5,z6])],[(1,[z0,z1,z2,z152,z8,z6]),(0,[z139,z0,z1,z2,z161,z5,z6]),(0,[z0,z1,z2,z3,z8,z5,z6]),(0,[z0,z1,z2,z232,z8,z5,z6]),(0,[z0,z153,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z65,z5,z6])]],
   [[(0,[z0,z1,z2,z8,z5,z6,z233]),(0,[z0,z1,z234,z2,z8,z5,z6])],[(1,[z0,z1,z2,z235,z8,z5])],[(0,[z0,z1,z2,z8,z5,z6,z207]),(0,[z236,z0,z1,z2,z8,z5,z6]),(0,[z237,z0,z1,z2,z8,z5,z6])],[(0,[z0,z24,z90,z2,z8,z5,z6]),(0,[z0,z1,z2,z238,z8,z5,z6]),(0,[z0,z239,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z240,z5,z6]),(0,[z0,z33,z109,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z241,z5,z6]),(0,[z0,z1,z206,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z242,z6])],[(0,[z0,z1,z2,z8,z5,z6,z243]),(0,[z0,z1,z2,z8,z244,z5,z6]),(0,[z0,z1,z2,z8,z5,z245,z6])],[(0,[z0,z1,z2,z8,z5,z6,z246]),(0,[z0,z1,z2,z8,z5,z247,z6]),(0,[z0,z1,z2,z8,z248,z5,z6])],[(0,[z0,z1,z2,z249,z8,z5,z6]),(0,[z0,z1,z2,z250,z8,z5,z6]),(0,[z0,z1,z251,z2,z8,z5,z6])]],
   [[(0,[z252,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z253,z6]),(0,[z0,z1,z2,z8,z5,z6,z254]),(0,[z178,z0,z1,z2,z8,z65,z6])],[(0,[z0,z1,z2,z8,z5,z82,z6]),(0,[z0,z1,z2,z8,z5,z6,z255])],[(0,[z0,z256,z1,z2,z8,z5,z6]),(1,[z0,z257,z2,z8,z5,z6]),(0,[z0,z1,z258,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z259])],[(1,[z0,z260,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z261,z5,z6])],[(0,[z262,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z263,z6]),(0,[z0,z1,z2,z8,z115,z5,z6]),(0,[z0,z1,z2,z8,z264,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z265]),(0,[z0,z266,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z267,z6])],[(0,[z0,z110,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z268])],[(0,[z269,z0,z1,z2,z8,z5,z6]),(1,[z0,z270,z1,z2,z8,z5])],[(0,[z103,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z63,z5,z6]),(0,[z0,z1,z2,z8,z271,z5,z6])]],
   [[(0,[z0,z1,z272,z2,z61,z8,z6]),(0,[z0,z273,z1,z2,z8,z5,z6]),(1,[z0,z13,z2,z274,z5,z6]),(0,[z0,z1,z2,z275,z8,z5,z6]),(0,[z0,z276,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z277,z8,z5,z6])],[(0,[z278,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z279,z5,z6]),(0,[z0,z1,z2,z280,z8,z5,z6])],[(0,[z0,z1,z2,z8,z281,z5,z6]),(0,[z0,z2,z274,z8,z5,z6,z129]),(0,[z0,z1,z282,z2,z8,z5,z6]),(0,[z0,z1,z157,z2,z3,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z283]),(0,[z0,z1,z2,z8,z284,z5,z6])],[(1,[z0,z60,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z5,z6]),(0,[z103,z0,z1,z2,z8,z5,z77])],[(0,[z0,z1,z219,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z285,z5,z6]),(0,[z0,z1,z2,z286,z8,z5,z6]),(0,[z76,z0,z1,z2,z8,z5,z6]),(0,[z0,z110,z1,z287,z8,z5,z6]),(0,[z288,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z289,z2,z8,z5,z6])],[(0,[z290,z0,z1,z2,z8,z5,z6]),(0,[z0,z291,z1,z2,z8,z92,z6]),(0,[z0,z2,z274,z8,z292,z5,z6]),(0,[z0,z1,z2,z293,z8,z5,z40]),(0,[z294,z0,z1,z2,z8,z5,z6])],[(0,[z11,z208,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z295,z8,z5,z6])],[(0,[z0,z1,z2,z61,z8,z5,z6]),(0,[z0,z1,z260,z2,z8,z5,z6]),(0,[z296,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z297])]],
   [[(0,[z0,z1,z2,z8,z5,z298,z6]),(0,[z0,z145,z1,z2,z8,z5,z6]),(0,[z0,z299,z1,z2,z8,z5,z6])],[(0,[z0,z300,z1,z2,z8,z5,z6]),(0,[z0,z33,z156,z2,z8,z5,z6]),(1,[z44,z1,z2,z8,z45,z6]),(0,[z0,z1,z2,z8,z301,z5,z6])],[(0,[z156,z1,z34,z2,z8,z5,z6]),(0,[z302,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z303,z5,z6])],[(0,[z0,z1,z304,z2,z8,z5,z6]),(0,[z305,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z306,z6]),(0,[z0,z307,z1,z2,z8,z5,z6]),(0,[z0,z1,z308,z2,z8,z5,z6])],[(0,[z67,z0,z309,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z310,z6]),(0,[z1,z219,z2,z61,z8,z5,z6]),(0,[z139,z44,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z311]),(0,[z0,z153,z1,z2,z8,z5,z312]),(0,[z0,z1,z2,z8,z5,z313,z6])],[(0,[z0,z1,z2,z8,z5,z314,z6]),(0,[z0,z1,z2,z8,z5,z315,z6]),(0,[z0,z316,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z317,z8,z5,z6])],[(0,[z0,z1,z2,z8,z318,z5,z6]),(0,[z0,z1,z2,z8,z5,z319,z6])]],
   [[(0,[z0,z1,z320,z2,z8,z5,z6]),(0,[z0,z321,z1,z2,z8,z5,z6]),(1,[z322,z0,z1,z2,z8,z5]),(0,[z0,z1,z2,z8,z5,z6,z323])],[(0,[z0,z1,z324,z2,z8,z5,z6]),(0,[z0,z1,z2,z325,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z15,z6])],[(0,[z0,z1,z2,z8,z326,z5,z6]),(0,[z0,z1,z2,z8,z327,z5,z6]),(0,[z0,z1,z2,z8,z328,z5,z6]),(0,[z0,z1,z2,z8,z5,z329,z6])],[(1,[z0,z1,z9,z8,z26,z6]),(0,[z0,z1,z2,z8,z330,z5,z6]),(0,[z0,z1,z331,z2,z8,z5,z6])],[(0,[z332,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z333,z6])],[(0,[z103,z0,z1,z206,z2,z8,z5]),(0,[z103,z0,z153,z1,z2,z8,z5]),(0,[z0,z1,z2,z8,z5,z334,z6])],[(0,[z39,z0,z2,z274,z8,z5,z6]),(0,[z0,z1,z335,z2,z8,z5,z6]),(0,[z336,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z337,z6]),(0,[z0,z338,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z339,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z340]),(1,[z0,z1,z2,z8,z5,z141])]],
   [[(0,[z0,z1,z2,z341,z8,z5,z6])],[(0,[z0,z342,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z343,z8,z5,z6]),(0,[z344,z0,z1,z2,z8,z5,z6]),(1,[z0,z1,z2,z293,z5,z312])],[(0,[z208,z0,z1,z157,z2,z5,z6]),(0,[z0,z1,z2,z8,z5,z68,z6]),(0,[z76,z0,z1,z206,z2,z8,z5])],[(0,[z0,z1,z2,z8,z345,z5,z6]),(0,[z208,z0,z1,z2,z92,z5,z6]),(0,[z0,z1,z346,z2,z8,z5,z6]),(0,[z347,z0,z1,z2,z8,z5,z6])],[(0,[z0,z348,z1,z2,z8,z5,z6]),(0,[z0,z349,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z350,z5,z6]),(0,[z0,z351,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z352,z6]),(0,[z0,z1,z2,z353,z8,z5,z6]),(0,[z0,z1,z2,z354,z8,z5,z6])],[(0,[z0,z1,z2,z8,z355,z5,z6]),(0,[z103,z0,z1,z2,z8,z5,z189]),(0,[z0,z153,z1,z2,z5,z242,z6]),(0,[z178,z0,z1,z2,z8,z5,z66])],[(0,[z0,z1,z2,z356,z8,z5,z6]),(1,[z0,z145,z2,z8,z116,z6]),(0,[z0,z357,z1,z2,z8,z5,z6])]],
   [[(0,[z67,z0,z2,z8,z5,z116,z6]),(0,[z0,z13,z1,z2,z274,z5,z6]),(0,[z0,z1,z2,z8,z179,z5,z40]),(0,[z0,z223,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z358,z6]),(0,[z359,z0,z1,z2,z8,z5,z6])],[(0,[z67,z0,z34,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z360,z6]),(0,[z361,z0,z1,z2,z8,z5,z6]),(0,[z0,z362,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z363,z6])],[(0,[z0,z1,z2,z8,z5,z364,z6]),(0,[z0,z1,z2,z8,z5,z365,z6]),(0,[z0,z366,z1,z2,z8,z5,z6]),(0,[z76,z0,z1,z2,z8,z5,z189]),(0,[z0,z1,z2,z274,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z367,z6]),(0,[z368,z0,z1,z2,z8,z5,z6])],[(0,[z0,z153,z1,z2,z293,z5,z6])],[(0,[z0,z1,z2,z8,z194,z5,z6]),(0,[z278,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z2,z92,z5,z117,z6]),(1,[z76,z1,z2,z8,z5,z189]),(0,[z0,z109,z2,z287,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z369])],[(0,[z0,z260,z2,z61,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z370,z6]),(0,[z0,z1,z2,z8,z5,z371,z6])],[(0,[z372,z0,z1,z2,z8,z5,z6]),(0,[z290,z0,z1,z2,z61,z5,z6]),(0,[z0,z1,z2,z235,z8,z5,z6]),(0,[z373,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z374,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z375,z6]),(0,[z0,z59,z2,z8,z5,z242,z6])]],
   [[(0,[z0,z376,z1,z2,z8,z5,z6])],[(0,[z0,z13,z1,z2,z292,z5,z6]),(0,[z0,z109,z1,z2,z8,z115,z6]),(1,[z0,z2,z8,z5,z158,z6]),(0,[z0,z1,z2,z8,z5,z6,z377])],[(0,[z0,z378,z1,z2,z8,z5,z6]),(0,[z379,z0,z1,z2,z8,z5,z6]),(0,[z380,z0,z1,z2,z8,z5,z6]),(0,[z0,z381,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z382,z5,z6]),(0,[z0,z1,z383,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z384,z6]),(0,[z0,z385,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z386,z6])],[(0,[z0,z1,z2,z8,z387,z5,z6]),(0,[z388,z0,z1,z2,z8,z5,z6]),(0,[z0,z389,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z390,z5,z6])],[(0,[z67,z0,z177,z2,z8,z5,z6]),(0,[z0,z1,z391,z2,z8,z5,z6]),(0,[z0,z1,z157,z2,z95,z5,z6])],[(0,[z0,z1,z2,z392,z8,z5,z6]),(0,[z0,z1,z2,z393,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z394]),(0,[z0,z395,z1,z2,z8,z5,z6]),(0,[z0,z1,z396,z2,z8,z5,z6]),(0,[z0,z1,z2,z397,z8,z5,z6]),(0,[z398,z0,z1,z2,z8,z5,z6]),(0,[z399,z0,z1,z2,z8,z5,z6])],[(0,[z400,z0,z1,z2,z8,z5,z6]),(0,[z76,z0,z1,z2,z293,z8,z5]),(0,[z401,z0,z1,z2,z8,z5,z6]),(0,[z402,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z3,z8,z63,z6]),(1,[z0,z113,z1,z2,z117,z6])]],
   [[(0,[z0,z146,z1,z34,z2,z8,z5]),(0,[z0,z154,z2,z287,z8,z5,z6]),(0,[z0,z110,z1,z177,z8,z5,z6]),(0,[z0,z1,z2,z8,z403,z5,z6])],[(0,[z0,z146,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z404,z6]),(0,[z0,z1,z2,z8,z5,z6,z405]),(0,[z406,z0,z1,z2,z8,z5,z6]),(0,[z0,z407,z1,z2,z8,z5,z6])],[(0,[z408,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z409,z5,z6]),(0,[z0,z309,z1,z2,z274,z5,z6]),(0,[z0,z410,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z411,z5,z6]),(1,[z0,z2,z8,z5,z412,z6])],[(0,[z413,z0,z1,z2,z8,z5,z6]),(0,[z0,z414,z1,z2,z8,z5,z6])],[(0,[z0,z151,z1,z2,z8,z5,z6]),(0,[z0,z415,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z416,z5,z6]),(0,[z0,z155,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z417,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z158,z6])],[(0,[z0,z1,z2,z8,z5,z418,z6]),(1,[z0,z419,z1,z2,z8,z5]),(0,[z0,z1,z2,z8,z5,z6,z420]),(0,[z0,z1,z8,z138,z92,z5,z6]),(0,[z0,z1,z2,z8,z421,z5,z6]),(0,[z0,z422,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z423,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z424]),(0,[z0,z1,z2,z8,z425,z5,z6])],[(0,[z0,z33,z2,z274,z8,z5,z6])]],
   [[(0,[z0,z1,z2,z8,z426,z5,z6]),(0,[z427,z0,z1,z2,z8,z5,z6])],[(0,[z67,z0,z428,z2,z8,z5,z6]),(0,[z0,z1,z429,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z430,z5,z6])],[(0,[z11,z0,z1,z2,z81,z5,z6]),(0,[z0,z1,z2,z8,z5,z431,z6])],[(0,[z0,z432,z1,z2,z8,z5,z6]),(0,[z0,z309,z1,z2,z292,z5,z6]),(0,[z0,z428,z1,z2,z8,z5,z40]),(0,[z433,z0,z1,z2,z8,z5,z6]),(0,[z0,z434,z1,z2,z8,z5,z6]),(0,[z0,z24,z1,z9,z8,z5,z6])],[(1,[z39,z34,z2,z8,z5,z6]),(0,[z0,z435,z1,z2,z8,z5,z6]),(0,[z436,z0,z1,z2,z8,z5,z6]),(0,[z139,z0,z1,z2,z81,z8,z6]),(0,[z0,z1,z2,z8,z5,z437,z6]),(0,[z0,z1,z2,z8,z5,z6,z129]),(0,[z0,z1,z2,z8,z26,z5,z6]),(1,[z0,z1,z2,z438,z5,z6]),(0,[z439,z0,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z440,z8,z5,z6]),(0,[z278,z0,z1,z61,z8,z5,z6]),(1,[z10,z1,z2,z92,z5,z6]),(0,[z0,z1,z2,z441,z8,z5,z6]),(1,[z103,z1,z2,z8,z5,z77])],[(0,[z139,z0,z113,z1,z2,z8,z6]),(0,[z0,z1,z2,z8,z5,z412,z6])],[(0,[z39,z0,z1,z2,z8,z5,z6]),(0,[z442,z0,z1,z2,z8,z5,z6])]],
   [[(1,[z0,z1,z2,z8,z5,z6]),(0,[z0,z257,z1,z2,z8,z5,z6]),(0,[z76,z103,z1,z2,z8,z5,z6]),(0,[z0,z443,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z444,z8,z5,z6]),(0,[z445,z0,z1,z2,z8,z5,z6]),(0,[z44,z0,z1,z9,z2,z8,z6]),(0,[z0,z24,z1,z2,z8,z25,z6]),(0,[z0,z1,z2,z438,z26,z5,z6])],[(0,[z446,z0,z1,z2,z8,z5,z6]),(0,[z447,z0,z1,z2,z8,z5,z6]),(0,[z208,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z448,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z449,z6]),(0,[z0,z450,z1,z2,z8,z5,z6])],[(0,[z0,z13,z2,z274,z8,z5,z6]),(0,[z0,z1,z2,z451,z8,z5,z6])],[(0,[z67,z0,z2,z8,z5,z40,z6]),(0,[z0,z452,z1,z2,z8,z5,z6]),(0,[z0,z109,z1,z2,z8,z116,z6]),(0,[z453,z0,z1,z2,z8,z5,z6])],[(0,[z96,z0,z1,z2,z8,z5,z6]),(1,[z0,z1,z2,z54,z5,z6]),(0,[z0,z1,z2,z454,z8,z5,z6]),(0,[z455,z0,z1,z2,z8,z5,z6])],[(0,[z0,z456,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z457,z6]),(0,[z0,z1,z2,z8,z458,z5,z6]),(1,[z0,z2,z8,z5,z319,z6])],[(0,[z0,z1,z2,z8,z5,z459,z6]),(0,[z0,z460,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z461,z8,z5,z6])]],
   [[(0,[z0,z1,z2,z8,z5,z462,z6]),(0,[z0,z2,z8,z5,z116,z6,z129]),(0,[z0,z1,z157,z3,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z130]),(0,[z463,z0,z1,z2,z8,z5,z6]),(0,[z178,z0,z1,z2,z8,z179,z6])],[(0,[z0,z1,z2,z8,z5,z464,z6]),(0,[z0,z177,z2,z8,z5,z6,z129]),(0,[z0,z1,z2,z465,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z27,z66])],[(0,[z0,z1,z2,z8,z5,z6,z6]),(0,[z0,z1,z9,z2,z8,z25,z6])],[(0,[z0,z60,z1,z2,z8,z5,z6]),(0,[z0,z1,z466,z2,z8,z5,z6])],[(0,[z0,z1,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z467,z6]),(0,[z96,z0,z1,z2,z353,z5,z6])],[(0,[z39,z1,z34,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z468,z5,z6]),(0,[z0,z1,z2,z4,z5,z117,z6]),(0,[z11,z0,z1,z2,z5,z117,z6])],[(0,[z208,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z77]),(0,[z0,z1,z2,z8,z469,z5,z6]),(0,[z0,z1,z2,z8,z5,z470,z6]),(1,[z0,z1,z2,z8,z15,z6])],[(0,[z471,z0,z1,z2,z8,z5,z6])]],
   [[(1,[z0,z1,z2,z472,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z473])],[(0,[z0,z474,z1,z2,z8,z5,z6]),(0,[z0,z2,z475,z8,z92,z5,z6]),(0,[z0,z1,z2,z8,z5,z476,z6]),(0,[z0,z477,z1,z2,z8,z5,z6])],[(0,[z0,z478,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z479,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z480,z6]),(0,[z0,z1,z2,z481,z8,z5,z6]),(0,[z0,z33,z1,z2,z8,z5,z129]),(0,[z0,z1,z2,z293,z8,z5,z242])],[],[(0,[z482,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z483,z8,z5,z6]),(0,[z208,z1,z2,z4,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z484]),(0,[z1,z2,z8,z5,z189,z6,z77])],[(0,[z0,z1,z2,z485,z8,z5,z6]),(0,[z0,z1,z8,z26,z5,z25,z6]),(0,[z0,z1,z2,z8,z5,z486,z6])],[(0,[z0,z1,z2,z487,z8,z5,z6]),(0,[z139,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z488,z6])],[(0,[z76,z0,z1,z2,z8,z179,z5]),(0,[z489,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z490,z6])]],
   [[(0,[z0,z1,z2,z491,z8,z5,z6]),(0,[z0,z1,z492,z2,z8,z5,z6]),(0,[z174,z0,z1,z2,z8,z5,z40]),(0,[z0,z113,z1,z2,z81,z5,z6]),(0,[z0,z493,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z494,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z495,z6]),(0,[z0,z496,z1,z2,z8,z5,z6]),(0,[z497,z0,z1,z2,z8,z5,z6]),(0,[z0,z110,z2,z8,z5,z116,z6]),(0,[z0,z1,z2,z8,z5,z40,z66]),(0,[z0,z1,z498,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z499,z6]),(0,[z0,z1,z2,z500,z8,z5,z6])],[(0,[z0,z1,z2,z81,z92,z5,z6]),(0,[z0,z501,z1,z2,z8,z5,z6]),(0,[z502,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z503,z5,z6]),(0,[z0,z1,z2,z8,z5,z504,z6])],[(0,[z10,z208,z1,z2,z8,z5,z6]),(0,[z230,z0,z1,z8,z92,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z505]),(0,[z174,z0,z1,z206,z8,z5,z6]),(0,[z0,z1,z2,z5,z242,z6,z312])],[(0,[z0,z419,z1,z34,z2,z8,z5]),(0,[z0,z1,z506,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z507,z6]),(0,[z0,z1,z2,z8,z5,z508,z6]),(0,[z0,z153,z1,z2,z8,z5,z40]),(0,[z0,z90,z1,z2,z8,z5,z6])],[(0,[z0,z419,z1,z2,z8,z5,z6]),(0,[z0,z509,z1,z2,z8,z5,z6]),(0,[z0,z1,z510,z2,z8,z5,z6]),(0,[z0,z1,z511,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z512,z6]),(1,[z0,z1,z2,z8,z5,z369]),(1,[z0,z153,z1,z2,z5,z242]),(0,[z0,z1,z2,z8,z513,z5,z6])],[(0,[z0,z1,z2,z514,z8,z5,z6]),(0,[z0,z1,z2,z8,z515,z5,z6])]],
   [[(0,[z0,z270,z1,z2,z8,z92,z5]),(0,[z0,z33,z1,z2,z8,z5,z6]),(1,[z174,z0,z1,z8,z5,z27])],[(0,[z516,z0,z1,z2,z8,z5,z6]),(0,[z1,z2,z8,z45,z5,z68,z6]),(0,[z0,z1,z2,z8,z517,z5,z6]),(0,[z103,z0,z428,z1,z2,z8,z5]),(0,[z0,z1,z518,z2,z8,z5,z6]),(0,[z0,z2,z8,z5,z40,z6,z129])],[(0,[z67,z39,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z519,z6]),(0,[z0,z1,z2,z8,z5,z6,z520]),(1,[z0,z521,z2,z8,z5,z6]),(0,[z0,z1,z206,z2,z8,z5,z40])],[(0,[z0,z522,z1,z2,z8,z5,z6]),(0,[z0,z366,z2,z8,z45,z5,z6]),(0,[z0,z1,z2,z8,z5,z523,z6]),(0,[z0,z1,z2,z524,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z525,z6])],[(0,[z0,z1,z2,z8,z526,z5,z6]),(0,[z0,z145,z2,z8,z5,z116,z6]),(0,[z0,z1,z2,z8,z5,z117,z6])],[],[(0,[z39,z0,z154,z2,z8,z5,z6]),(0,[z139,z0,z1,z2,z472,z5,z6]),(0,[z76,z0,z428,z1,z2,z8,z5]),(0,[z0,z110,z177,z2,z8,z5,z6]),(0,[z0,z1,z2,z527,z8,z5,z6]),(0,[z0,z1,z2,z528,z8,z5,z6]),(0,[z529,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z530,z5,z6])],[(0,[z531,z0,z1,z2,z8,z5,z6]),(1,[z0,z1,z2,z8,z5,z183])]],
   [[(0,[z0,z1,z2,z8,z532,z5,z6]),(1,[z0,z1,z2,z135,z8,z5]),(0,[z139,z0,z1,z2,z8,z45,z6]),(0,[z0,z533,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z534,z8,z5,z6])],[(0,[z96,z0,z1,z3,z8,z5,z6]),(0,[z278,z1,z219,z2,z8,z5,z6]),(0,[z0,z428,z33,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z535,z5,z6]),(0,[z0,z1,z536,z2,z8,z5,z6])],[(0,[z537,z0,z1,z2,z8,z5,z6]),(0,[z0,z538,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z539,z5,z6])],[(0,[z0,z1,z2,z8,z5,z189,z129]),(0,[z0,z540,z1,z2,z8,z5,z6]),(0,[z0,z113,z1,z2,z5,z117,z6])],[(0,[z0,z1,z2,z541,z8,z5,z6]),(0,[z0,z13,z1,z2,z8,z5,z6]),(0,[z0,z1,z9,z8,z26,z5,z6])],[(0,[z96,z1,z2,z61,z8,z5,z6]),(0,[z139,z0,z1,z2,z8,z68,z6]),(0,[z103,z0,z1,z2,z293,z8,z5]),(0,[z0,z1,z157,z2,z81,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z542]),(0,[z0,z1,z2,z8,z179,z5,z130]),(1,[z0,z155,z2,z8,z5,z6])],[(1,[z0,z154,z287,z8,z5,z6]),(0,[z0,z309,z2,z8,z5,z6,z129])],[(0,[z0,z1,z2,z8,z543,z5,z6]),(0,[z0,z1,z2,z8,z544,z5,z6])]],
   [[(0,[z0,z1,z2,z8,z5,z77,z129]),(0,[z0,z1,z2,z545,z8,z5,z6])],[(0,[z39,z0,z428,z2,z8,z5,z6]),(0,[z0,z309,z2,z8,z292,z5,z6]),(0,[z0,z1,z206,z8,z5,z6,z130]),(0,[z0,z1,z2,z131,z5,z117,z6])],[(0,[z11,z278,z0,z1,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z546,z6]),(0,[z0,z547,z1,z2,z8,z5,z6]),(0,[z0,z548,z1,z2,z8,z5,z6])],[(1,[z290,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z8,z5,z549,z6]),(0,[z0,z1,z2,z8,z5,z6,z550]),(0,[z0,z1,z2,z8,z5,z551,z6])],[(0,[z0,z1,z2,z8,z5,z552,z6]),(0,[z0,z1,z2,z8,z5,z553,z6]),(0,[z0,z1,z554,z2,z8,z5,z6])],[(1,[z0,z291,z1,z2,z8,z6]),(0,[z0,z1,z2,z8,z555,z5,z6]),(0,[z556,z0,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z557,z5,z6])],[(0,[z558,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z559,z8,z5,z6]),(1,[z0,z1,z2,z8,z65,z66])]],
   [[(0,[z0,z1,z2,z8,z560,z5,z6]),(0,[z0,z561,z1,z2,z8,z5,z6]),(0,[z0,z562,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z189,z6]),(0,[z0,z1,z2,z8,z5,z6,z563]),(0,[z0,z33,z2,z8,z5,z116,z6])],[(0,[z564,z0,z1,z2,z8,z5,z6]),(0,[z0,z145,z1,z2,z8,z5,z563]),(0,[z0,z428,z2,z8,z5,z6,z129]),(0,[z0,z565,z1,z2,z8,z5,z6])],[(0,[z566,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z567,z6])],[(0,[z0,z428,z1,z2,z8,z5,z129]),(0,[z0,z1,z2,z8,z65,z5,z66])],[(0,[z1,z2,z4,z8,z92,z5,z6]),(0,[z568,z0,z1,z2,z8,z5,z6]),(0,[z0,z521,z1,z2,z8,z5,z6]),(0,[z569,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z293,z5,z6,z312])],[(0,[z570,z0,z1,z2,z8,z5,z6]),(0,[z0,z309,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z571,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z572,z6])],[(0,[z0,z1,z2,z8,z573,z5,z6]),(0,[z0,z521,z2,z8,z5,z6,z77]),(0,[z574,z0,z1,z2,z8,z5,z6])]],
   [[(0,[z0,z1,z2,z575,z8,z5,z6]),(0,[z10,z1,z2,z8,z92,z5,z6]),(0,[z0,z1,z2,z8,z576,z5,z6]),(0,[z0,z1,z157,z2,z5,z117,z6]),(0,[z0,z1,z2,z8,z577,z5,z6])],[(0,[z96,z0,z1,z61,z8,z5,z6]),(0,[z322,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z578,z8,z5,z6]),(0,[z0,z110,z1,z2,z8,z5,z69]),(0,[z579,z0,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z235,z61,z8,z5]),(0,[z0,z1,z580,z2,z8,z5,z6]),(0,[z0,z581,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z292,z5,z6]),(0,[z0,z1,z2,z582,z8,z5,z6]),(0,[z0,z1,z583,z2,z8,z5,z6]),(1,[z0,z24,z1,z8,z25,z6])],[(0,[z0,z1,z2,z584,z8,z5,z6]),(0,[z0,z1,z2,z8,z585,z5,z6])],[(0,[z0,z1,z272,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z586,z6]),(0,[z587,z0,z1,z2,z8,z5,z6]),(0,[z0,z2,z8,z5,z216,z6,z77])],[(0,[z0,z1,z2,z8,z5,z588,z6]),(0,[z0,z1,z589,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z590,z6]),(0,[z0,z1,z2,z8,z5,z591,z6]),(0,[z592,z0,z1,z2,z8,z5,z6])],[(0,[z0,z593,z1,z2,z8,z5,z6]),(0,[z0,z33,z177,z2,z8,z5,z6]),(0,[z594,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z595,z6]),(0,[z0,z1,z2,z8,z179,z6,z66])],[(0,[z39,z0,z309,z2,z8,z5,z6]),(0,[z0,z596,z1,z2,z8,z5,z6]),(0,[z0,z110,z1,z2,z8,z5,z100]),(0,[z0,z597,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z438,z8,z5,z6]),(0,[z0,z1,z2,z8,z598,z5,z6])]],
   [[(0,[z0,z1,z2,z2,z8,z5,z6]),(0,[z0,z599,z1,z2,z8,z5,z6]),(0,[z139,z0,z24,z1,z2,z8,z6]),(0,[z600,z0,z1,z2,z8,z5,z6]),(1,[z0,z309,z2,z292,z5,z6]),(0,[z601,z0,z1,z2,z8,z5,z6]),(1,[z0,z1,z2,z5,z101,z6])],[(0,[z230,z0,z1,z2,z8,z5,z6]),(1,[z0,z1,z2,z8,z5,z473]),(0,[z0,z154,z33,z2,z8,z5,z6]),(0,[z0,z1,z2,z293,z8,z5,z129]),(0,[z0,z2,z8,z65,z5,z319,z6])],[(1,[z0,z1,z2,z353,z5,z6]),(0,[z10,z0,z1,z2,z4,z5,z6]),(1,[z0,z2,z475,z8,z5,z6]),(0,[z0,z602,z1,z2,z8,z5,z6]),(0,[z0,z428,z1,z2,z8,z5,z6]),(0,[z0,z24,z1,z2,z8,z5,z369]),(0,[z0,z1,z2,z8,z5,z6,z603])],[(1,[z0,z1,z157,z3,z5,z6]),(0,[z0,z1,z604,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z45,z5,z6]),(0,[z103,z0,z1,z2,z8,z5,z66]),(0,[z605,z0,z1,z2,z8,z5,z6]),(0,[z0,z606,z1,z2,z8,z5,z6])],[(0,[z0,z291,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z40,z77]),(0,[z0,z607,z1,z2,z8,z5,z6]),(1,[z0,z33,z2,z8,z5,z40]),(0,[z0,z24,z1,z2,z8,z131,z6])],[(0,[z0,z1,z2,z81,z4,z5,z6]),(0,[z0,z1,z2,z8,z608,z5,z6]),(1,[z0,z1,z2,z8,z5,z14]),(0,[z0,z1,z2,z8,z609,z5,z6]),(0,[z0,z610,z1,z2,z8,z5,z6])],[(0,[z96,z11,z0,z1,z8,z5,z6]),(0,[z0,z1,z2,z92,z95,z5,z6]),(0,[z0,z270,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z287,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z611]),(0,[z0,z612,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z81,z131,z5,z6]),(0,[z0,z1,z2,z8,z613,z5,z6])]],
   [[(0,[z0,z1,z2,z614,z8,z5,z6]),(0,[z0,z1,z2,z8,z615,z5,z6]),(0,[z0,z223,z2,z8,z5,z27,z6])],[(0,[z76,z0,z1,z2,z8,z5,z66]),(0,[z0,z1,z2,z8,z5,z616,z6]),(0,[z178,z0,z1,z2,z8,z5,z6])],[(0,[z0,z257,z2,z8,z92,z5,z6]),(0,[z0,z1,z2,z8,z5,z617,z6]),(0,[z0,z1,z2,z8,z472,z5,z6]),(0,[z0,z1,z2,z8,z45,z5,z473]),(0,[z76,z174,z0,z1,z2,z8,z5]),(0,[z0,z618,z1,z2,z8,z5,z6]),(0,[z0,z109,z2,z8,z115,z5,z6])],[(0,[z44,z0,z1,z2,z81,z8,z6]),(0,[z103,z0,z140,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z619,z6]),(0,[z0,z24,z1,z2,z8,z5,z183])],[(0,[z0,z1,z2,z8,z205,z45,z5])],[(0,[z44,z0,z113,z1,z2,z8,z6]),(0,[z103,z0,z1,z2,z8,z179,z5]),(0,[z0,z1,z2,z8,z620,z5,z6])],[(0,[z0,z1,z2,z475,z8,z5,z6]),(0,[z621,z0,z1,z2,z8,z5,z6]),(0,[z174,z103,z0,z1,z2,z8,z5]),(0,[z622,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z623,z8,z5,z6]),(0,[z0,z1,z9,z2,z8,z131,z6])],[(0,[z0,z1,z624,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z625,z5,z6]),(1,[z0,z64,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z626,z6]),(0,[z0,z1,z627,z2,z8,z5,z6]),(0,[z0,z1,z2,z293,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z628,z6])]],
   [[(0,[z0,z1,z2,z8,z5,z6,z629]),(0,[z0,z1,z2,z630,z8,z5,z6]),(0,[z103,z0,z162,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z14]),(0,[z0,z1,z2,z8,z5,z631,z6]),(0,[z0,z1,z2,z8,z5,z632,z6]),(0,[z0,z633,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z634,z6]),(0,[z322,z0,z1,z2,z61,z8,z5]),(0,[z10,z0,z1,z157,z2,z5,z6]),(0,[z0,z1,z2,z635,z8,z5,z6]),(0,[z636,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z637,z2,z8,z5,z6])],[(0,[z10,z0,z1,z2,z92,z5,z6]),(0,[z0,z2,z287,z8,z5,z116,z6]),(0,[z0,z1,z2,z8,z5,z6,z638])],[(0,[z39,z0,z2,z8,z5,z116,z6]),(0,[z67,z0,z2,z274,z8,z5,z6]),(0,[z67,z0,z109,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z639,z5,z6]),(0,[z0,z1,z2,z640,z8,z5,z6])],[(0,[z0,z0,z1,z2,z8,z5,z6]),(1,[z278,z1,z219,z8,z5,z6]),(0,[z0,z1,z2,z8,z641,z5,z6]),(0,[z0,z177,z2,z287,z8,z5,z6]),(0,[z642,z0,z1,z2,z8,z5,z6])],[(0,[z39,z0,z34,z2,z8,z5,z6]),(0,[z44,z1,z2,z8,z45,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z643]),(0,[z0,z33,z2,z8,z5,z40,z6])],[(1,[z0,z1,z272,z2,z8,z6]),(0,[z0,z1,z644,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z92,z5,z6]),(0,[z0,z1,z2,z8,z645,z5,z6]),(0,[z0,z1,z2,z8,z5,z66,z130])],[(0,[z0,z646,z1,z2,z8,z5,z6]),(0,[z0,z109,z1,z2,z8,z5,z6])]],
   [[(1,[z0,z110,z177,z8,z5,z6]),(0,[z0,z647,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z648,z6]),(0,[z0,z1,z2,z8,z649,z5,z6]),(0,[z0,z1,z2,z8,z650,z5,z6]),(0,[z0,z1,z2,z8,z5,z651,z6])],[(0,[z0,z1,z2,z8,z5,z6,z652]),(0,[z0,z1,z2,z152,z8,z5,z6]),(1,[z139,z1,z2,z8,z68,z6]),(0,[z653,z0,z1,z2,z8,z5,z6])],[(0,[z0,z162,z1,z2,z8,z5,z6]),(0,[z0,z1,z64,z2,z8,z5,z6]),(0,[z0,z1,z2,z81,z8,z131,z6])],[(0,[z0,z654,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z179,z5,z129])],[(0,[z96,z0,z1,z2,z194,z5,z6]),(1,[z0,z1,z2,z8,z5,z22]),(0,[z0,z1,z2,z8,z655,z5,z6]),(0,[z0,z1,z2,z8,z656,z5,z6]),(0,[z174,z0,z1,z2,z8,z5,z130]),(0,[z0,z1,z2,z8,z179,z5,z27])],[(0,[z0,z1,z2,z8,z5,z6,z657]),(0,[z0,z1,z2,z8,z5,z658,z6]),(0,[z0,z659,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z660,z6]),(0,[z0,z1,z2,z26,z5,z101,z6])],[(1,[z0,z428,z2,z8,z5,z129]),(0,[z174,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z661,z5,z6])]],
   [[(0,[z39,z0,z177,z2,z8,z5,z6]),(0,[z278,z0,z1,z219,z8,z5,z6]),(0,[z0,z33,z309,z2,z8,z5,z6]),(0,[z0,z662,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z116,z6]),(0,[z0,z1,z2,z8,z5,z6,z663])],[(0,[z0,z1,z664,z2,z8,z5,z6]),(0,[z0,z665,z1,z2,z8,z5,z6]),(0,[z0,z1,z666,z2,z8,z5,z6]),(0,[z0,z1,z667,z2,z8,z5,z6]),(0,[z0,z2,z8,z5,z242,z412,z6])],[(0,[z668,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z34,z2,z8,z5,z6]),(0,[z0,z669,z1,z2,z8,z5,z6]),(0,[z670,z0,z1,z2,z8,z5,z6]),(0,[z0,z154,z1,z2,z8,z5,z6]),(0,[z0,z671,z1,z2,z8,z5,z6]),(0,[z0,z113,z1,z2,z8,z131,z6]),(0,[z0,z153,z1,z2,z8,z5,z242])],[(0,[z672,z0,z1,z2,z8,z5,z6]),(0,[z0,z673,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z674,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z312])],[(0,[z0,z1,z2,z8,z675,z5,z6])],[(0,[z44,z0,z1,z2,z8,z5,z6]),(0,[z0,z676,z1,z2,z8,z5,z6]),(0,[z0,z145,z1,z2,z8,z116,z6]),(0,[z0,z677,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z678,z5,z6]),(0,[z0,z1,z2,z4,z8,z5,z6]),(0,[z0,z1,z2,z161,z8,z5,z6]),(1,[z0,z1,z2,z8,z205,z5]),(0,[z11,z0,z1,z2,z8,z5,z6]),(0,[z0,z679,z1,z2,z8,z5,z6])],[(0,[z0,z680,z1,z2,z8,z5,z6]),(0,[z0,z681,z1,z2,z8,z5,z6]),(0,[z682,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z683,z5,z6]),(0,[z0,z24,z1,z2,z8,z5,z6]),(0,[z0,z684,z1,z2,z8,z5,z6]),(0,[z0,z1,z206,z2,z8,z5,z130])]],
   [[(0,[z0,z156,z1,z2,z8,z5,z6]),(0,[z685,z0,z1,z2,z8,z5,z6]),(0,[z67,z0,z156,z2,z8,z5,z6]),(0,[z0,z151,z1,z2,z61,z8,z6]),(1,[z0,z1,z206,z8,z5,z130]),(0,[z686,z0,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z687,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z688]),(0,[z103,z1,z2,z8,z5,z6,z77]),(0,[z0,z154,z1,z287,z8,z5,z6]),(0,[z11,z0,z1,z8,z95,z5,z6]),(0,[z0,z1,z2,z689,z8,z5,z6]),(0,[z0,z1,z2,z690,z8,z5,z6])],[(0,[z0,z1,z691,z2,z8,z5,z6]),(1,[z0,z1,z2,z8,z5,z563]),(0,[z0,z1,z2,z692,z8,z5,z6]),(0,[z0,z1,z2,z8,z179,z5,z6])],[(0,[z693,z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z694,z6]),(0,[z0,z1,z2,z8,z5,z6,z695]),(0,[z0,z24,z1,z2,z8,z26,z6])],[(0,[z0,z1,z2,z8,z696,z5,z6]),(0,[z0,z1,z2,z8,z5,z216,z6]),(0,[z0,z13,z309,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z697,z5,z6]),(0,[z0,z698,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z699,z8,z5,z6]),(0,[z0,z1,z177,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z700,z5,z6]),(0,[z0,z1,z2,z8,z5,z701,z6]),(0,[z0,z1,z2,z293,z8,z5,z312]),(0,[z0,z1,z2,z8,z179,z65,z5]),(0,[z0,z1,z702,z2,z8,z5,z6])],[(1,[z0,z366,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z703,z5,z6]),(0,[z0,z704,z1,z2,z8,z5,z6])],[(0,[z96,z278,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z4,z95,z5,z6]),(0,[z0,z1,z705,z2,z8,z5,z6]),(0,[z11,z0,z1,z2,z95,z5,z6]),(0,[z0,z706,z1,z2,z8,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z156,z2,z8,z5,z207]),(0,[z0,z1,z8,z138,z5,z6]),(0,[z0,z707,z1,z2,z5,z6]),(0,[z0,z708,z1,z2,z8,z5]),(0,[z0,z547,z2,z8,z5,z129])],[(0,[z0,z709,z2,z8,z5,z6])],[(0,[z0,z710,z2,z8,z5,z6]),(0,[z103,z162,z2,z8,z5,z77]),(0,[z0,z153,z59,z2,z5,z242])],[(0,[z0,z1,z157,z711,z5,z6]),(0,[z0,z1,z8,z5,z712,z6])],[(0,[z0,z713,z2,z8,z5,z6]),(0,[z0,z140,z2,z8,z5,z77])],[(0,[z0,z162,z2,z8,z5,z6]),(0,[z0,z714,z2,z8,z5,z6]),(0,[z0,z1,z2,z715,z5,z6])],[(0,[z322,z290,z0,z1,z2,z5]),(0,[z0,z1,z2,z8,z716,z6]),(0,[z76,z540,z1,z2,z8,z5]),(0,[z0,z64,z2,z8,z5,z6])],[(0,[z96,z151,z1,z61,z8,z6]),(0,[z103,z1,z2,z8,z661,z5]),(0,[z0,z1,z2,z8,z5,z717])]],
   [[(0,[z718,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z8,z5,z719])],[(0,[z0,z1,z3,z261,z5,z6]),(0,[z0,z1,z2,z8,z5,z720]),(0,[z178,z0,z1,z2,z8,z179])],[(0,[z0,z1,z2,z8,z5,z721]),(0,[z0,z1,z722,z8,z5,z6]),(0,[z433,z0,z1,z2,z117,z6])],[(0,[z0,z1,z2,z8,z5,z723]),(0,[z278,z1,z219,z8,z5,z6]),(0,[z0,z724,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z725,z6]),(0,[z0,z2,z8,z5,z6,z726])],[(0,[z1,z2,z8,z727,z68,z6]),(0,[z0,z2,z8,z5,z728,z6])],[(0,[z0,z1,z272,z2,z8,z6]),(0,[z0,z1,z2,z8,z5,z729]),(0,[z0,z1,z2,z730,z5,z6])],[(0,[z278,z1,z8,z555,z5,z6]),(0,[z0,z1,z2,z731,z5,z6]),(0,[z0,z732,z1,z2,z8,z5]),(0,[z0,z1,z2,z8,z733,z65])],[(0,[z0,z1,z734,z8,z5,z6]),(0,[z0,z177,z735,z8,z5,z6])]],
   [[(0,[z39,z34,z2,z8,z5,z207]),(0,[z230,z0,z291,z1,z8,z6]),(0,[z0,z2,z8,z5,z736,z6]),(0,[z0,z154,z735,z8,z5,z6]),(0,[z0,z19,z2,z8,z5,z129]),(0,[z0,z2,z8,z179,z5,z158])],[],[(0,[z39,z419,z34,z2,z8,z5]),(0,[z0,z1,z2,z8,z737,z6]),(0,[z0,z738,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z739]),(0,[z0,z562,z2,z8,z5,z40]),(0,[z0,z1,z206,z8,z5,z740])],[(0,[z0,z1,z2,z8,z5,z741]),(0,[z0,z108,z1,z8,z5,z27])],[(0,[z0,z1,z2,z8,z5,z742]),(0,[z0,z1,z2,z743,z5,z6]),(0,[z103,z2,z8,z5,z216,z77]),(0,[z0,z744,z1,z2,z8,z5]),(0,[z0,z1,z2,z8,z5,z22]),(0,[z0,z1,z9,z8,z712,z6]),(0,[z0,z745,z2,z8,z5,z6])],[(0,[z0,z746,z2,z8,z5,z6]),(0,[z103,z362,z1,z2,z8,z5]),(0,[z0,z1,z2,z747,z5,z6])],[(0,[z0,z291,z1,z8,z138,z6]),(0,[z0,z748,z2,z8,z5,z6]),(0,[z0,z428,z2,z8,z5,z129]),(0,[z174,z0,z1,z8,z5,z616])],[(0,[z0,z2,z8,z5,z216,z6]),(0,[z0,z1,z2,z749,z5,z6]),(0,[z0,z1,z2,z81,z430,z6])]],
   [[(0,[z0,z257,z2,z152,z8,z6]),(0,[z0,z145,z2,z8,z750,z6]),(0,[z0,z1,z2,z8,z5,z751]),(0,[z0,z24,z64,z8,z25,z6])],[(0,[z0,z1,z2,z8,z5,z752]),(0,[z10,z1,z2,z135,z92,z5]),(0,[z0,z1,z2,z135,z152,z8])],[(0,[z230,z0,z1,z8,z5,z6]),(0,[z0,z1,z2,z753,z5,z6]),(0,[z103,z1,z2,z451,z8,z5]),(0,[z0,z90,z2,z8,z5,z183])],[(0,[z0,z260,z2,z235,z8,z5]),(0,[z0,z1,z2,z690,z117,z6])],[(0,[z0,z754,z1,z2,z8,z5]),(0,[z0,z755,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z756,z6])],[(0,[z0,z1,z2,z8,z757,z6]),(0,[z0,z154,z2,z8,z5,z100]),(0,[z0,z1,z2,z8,z5,z758]),(0,[z0,z759,z2,z8,z5,z6])],[(0,[z0,z1,z2,z760,z5,z6]),(0,[z322,z0,z1,z272,z2,z8]),(0,[z0,z1,z8,z5,z761,z6]),(0,[z0,z762,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z763]),(0,[z0,z1,z206,z8,z5,z130])]],
   [[(0,[z0,z1,z2,z8,z764,z6]),(0,[z0,z1,z2,z8,z765,z5]),(0,[z0,z1,z8,z5,z766,z6]),(0,[z0,z1,z2,z767,z5,z6]),(0,[z0,z2,z8,z5,z768,z6])],[(0,[z0,z2,z475,z135,z8,z5]),(0,[z0,z362,z2,z8,z5,z129])],[(0,[z39,z203,z2,z8,z5,z6]),(0,[z0,z145,z2,z8,z116,z141]),(0,[z0,z1,z2,z769,z5,z6])],[(0,[z0,z770,z1,z8,z5,z6]),(0,[z230,z0,z1,z95,z5,z6])],[(0,[z0,z1,z2,z8,z771,z5]),(0,[z0,z1,z2,z8,z772,z5])],[(0,[z67,z510,z2,z8,z5,z6]),(0,[z0,z2,z735,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z773]),(0,[z0,z2,z8,z5,z158,z66])],[(0,[z0,z774,z2,z8,z5,z6]),(0,[z10,z291,z1,z2,z92,z6]),(0,[z0,z1,z2,z8,z47,z66])],[(0,[z0,z1,z8,z5,z775,z6]),(0,[z0,z1,z2,z8,z776,z6]),(0,[z0,z2,z8,z5,z777,z6]),(0,[z0,z2,z778,z8,z5,z6]),(0,[z779,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z5,z780,z6])]],
   [[(0,[z0,z1,z2,z781,z5,z6]),(0,[z11,z0,z1,z249,z5,z6]),(0,[z0,z782,z2,z8,z5,z6]),(0,[z0,z2,z8,z5,z783,z6])],[(0,[z0,z1,z2,z8,z5,z784]),(0,[z785,z1,z2,z8,z5,z6]),(0,[z0,z357,z2,z8,z5,z129]),(0,[z0,z1,z157,z5,z334,z6])],[(0,[z174,z0,z140,z2,z8,z5]),(0,[z0,z2,z8,z5,z786,z6])],[(0,[z39,z676,z2,z8,z5,z6]),(0,[z0,z787,z1,z2,z5,z6]),(0,[z0,z366,z2,z8,z5,z473]),(0,[z1,z2,z8,z5,z6,z788])],[(0,[z0,z1,z789,z2,z8,z5]),(0,[z0,z2,z8,z790,z5,z6]),(0,[z0,z1,z2,z8,z791,z6]),(0,[z0,z1,z2,z792,z5,z6]),(0,[z0,z13,z2,z274,z5,z6]),(0,[z0,z1,z2,z8,z793,z6])],[(0,[z0,z1,z2,z8,z794,z6]),(0,[z0,z795,z2,z8,z5,z6])],[(0,[z0,z2,z274,z8,z5,z207]),(0,[z0,z1,z2,z796,z8,z5]),(0,[z0,z797,z2,z8,z5,z6]),(0,[z76,z98,z1,z2,z8,z5])],[]],
   [[(0,[z0,z2,z8,z5,z173,z129]),(0,[z0,z1,z2,z8,z5,z798])],[(0,[z0,z2,z8,z5,z56,z6]),(0,[z0,z24,z1,z8,z504,z6])],[(0,[z0,z1,z2,z8,z799,z6]),(0,[z0,z2,z8,z800,z5,z6]),(0,[z0,z1,z2,z5,z801,z6]),(0,[z0,z1,z2,z8,z63,z6])],[(0,[z0,z1,z9,z2,z472,z6]),(0,[z0,z1,z2,z8,z5,z69])],[(0,[z0,z60,z2,z54,z5,z6]),(0,[z0,z1,z2,z802,z5,z6]),(0,[z0,z1,z2,z8,z803,z6]),(0,[z0,z1,z2,z8,z425,z66])],[(0,[z0,z1,z2,z8,z5,z804])],[(0,[z0,z1,z2,z8,z5,z82]),(0,[z0,z521,z2,z8,z5,z207]),(0,[z230,z0,z257,z8,z5,z6]),(0,[z174,z0,z1,z169,z8,z5]),(0,[z0,z2,z8,z805,z5,z6])],[(0,[z0,z1,z2,z806,z5,z6]),(0,[z1,z2,z8,z807,z5,z6]),(0,[z0,z2,z8,z5,z56,z473])]],
   [[(0,[z96,z1,z61,z8,z5,z6]),(0,[z0,z808,z1,z2,z8,z6])],[(0,[z0,z1,z2,z8,z5,z100]),(0,[z0,z2,z8,z5,z202,z129]),(0,[z0,z1,z2,z8,z5,z809]),(0,[z0,z153,z2,z8,z5,z412])],[(0,[z0,z1,z2,z810,z5,z6]),(0,[z10,z230,z0,z1,z5,z6]),(0,[z0,z2,z8,z5,z116,z563]),(0,[z0,z1,z157,z3,z63,z6])],[(0,[z0,z1,z2,z8,z5,z811]),(0,[z0,z1,z272,z2,z54,z6]),(0,[z0,z2,z8,z5,z812,z6]),(0,[z230,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z813,z5,z6]),(0,[z0,z1,z2,z8,z5,z814]),(0,[z0,z1,z9,z438,z26,z6])],[(0,[z302,z34,z2,z8,z5,z6]),(0,[z322,z0,z1,z2,z8,z5]),(0,[z0,z1,z2,z815,z5,z6]),(0,[z174,z0,z8,z5,z27,z158]),(0,[z0,z2,z8,z179,z5,z319])],[],[(0,[z0,z816,z2,z8,z5,z6]),(0,[z0,z1,z817,z2,z8,z6]),(0,[z0,z818,z2,z8,z5,z6]),(0,[z1,z2,z8,z5,z819,z77])],[(0,[z0,z820,z1,z2,z8,z5]),(0,[z1,z2,z8,z5,z727,z6]),(0,[z0,z521,z2,z8,z5,z40]),(0,[z0,z1,z821,z8,z5,z6]),(0,[z0,z822,z2,z8,z5,z6])]],
   [[(0,[z0,z1,z2,z8,z823,z6]),(0,[z103,z140,z2,z8,z5,z77]),(0,[z0,z1,z2,z8,z824,z6]),(0,[z0,z1,z2,z8,z825,z6]),(0,[z0,z826,z2,z8,z5,z6]),(0,[z0,z338,z1,z2,z8,z179])],[(0,[z0,z827,z2,z8,z5,z6])],[(0,[z0,z1,z828,z8,z5,z6]),(0,[z230,z0,z1,z135,z8,z5]),(0,[z0,z1,z2,z8,z5,z829])],[(0,[z0,z140,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z141]),(0,[z0,z1,z2,z293,z5,z830])],[(0,[z0,z1,z2,z8,z5,z831])],[(0,[z0,z146,z1,z2,z8,z5]),(0,[z0,z1,z832,z8,z5,z6]),(0,[z0,z309,z2,z8,z5,z14]),(0,[z11,z0,z1,z95,z5,z6]),(0,[z0,z1,z2,z8,z712,z6]),(0,[z0,z1,z2,z293,z5,z312])],[(0,[z0,z1,z2,z833,z5,z6]),(0,[z0,z151,z1,z2,z8,z6]),(0,[z0,z1,z2,z8,z5,z834]),(0,[z174,z0,z223,z8,z5,z27])],[(0,[z0,z1,z2,z835,z5,z6]),(0,[z0,z1,z2,z836,z5,z6]),(0,[z0,z837,z2,z8,z5,z6]),(0,[z0,z838,z2,z8,z5,z6]),(0,[z278,z1,z839,z8,z5,z6])]],
   [[(0,[z0,z2,z8,z5,z40,z657]),(0,[z0,z1,z2,z161,z5,z6])],[(0,[z0,z1,z2,z8,z5,z840]),(0,[z0,z2,z8,z5,z841,z6]),(0,[z0,z2,z8,z5,z842,z6])],[(0,[z0,z1,z2,z8,z5,z843]),(0,[z0,z59,z2,z8,z5,z6])],[(0,[z0,z844,z2,z8,z5,z6]),(0,[z1,z2,z8,z5,z6,z845]),(0,[z174,z0,z2,z8,z5,z158])],[(0,[z0,z1,z8,z5,z846,z6]),(0,[z44,z1,z2,z8,z727,z6])],[(0,[z290,z0,z60,z2,z5,z6]),(0,[z0,z1,z2,z8,z847,z6]),(0,[z0,z2,z8,z5,z253,z129]),(0,[z0,z1,z9,z8,z334,z6])],[(0,[z0,z24,z1,z2,z101,z6])],[]],
   [[(0,[z0,z366,z2,z8,z205,z5]),(0,[z0,z110,z177,z8,z5,z69]),(0,[z0,z2,z8,z5,z6,z848]),(0,[z0,z606,z2,z8,z5,z40])],[(0,[z0,z1,z2,z807,z5,z6])],[(0,[z0,z1,z2,z194,z5,z6]),(0,[z0,z2,z8,z5,z116,z100]),(0,[z0,z1,z2,z8,z5,z848]),(0,[z0,z849,z2,z8,z5,z6]),(0,[z0,z850,z2,z8,z5,z6]),(0,[z0,z206,z2,z8,z5,z158])],[(0,[z0,z1,z2,z851,z5,z6]),(0,[z290,z0,z260,z2,z5,z6]),(0,[z0,z1,z2,z8,z179,z733])],[(0,[z39,z852,z2,z8,z5,z6]),(0,[z103,z0,z521,z2,z8,z5]),(0,[z0,z154,z295,z8,z5,z6])],[(0,[z76,z1,z2,z8,z5,z819])],[(0,[z208,z1,z2,z4,z5,z6]),(0,[z0,z110,z177,z8,z5,z100])],[(0,[z0,z1,z2,z8,z5,z207]),(0,[z0,z1,z2,z8,z5,z853])]],
   [[(0,[z96,z1,z54,z61,z5,z6]),(0,[z0,z854,z1,z2,z8,z6])],[(0,[z0,z1,z2,z8,z5,z855]),(0,[z0,z1,z2,z8,z5,z856]),(0,[z0,z140,z206,z2,z8,z5]),(0,[z0,z170,z1,z2,z8,z179]),(0,[z0,z1,z8,z712,z25,z6])],[(0,[z0,z1,z2,z857,z8,z6])],[(1,[z1,z2,z807,z5,z6]),(0,[z1,z2,z807,z92,z5,z6]),(0,[z0,z1,z858,z2,z5,z6]),(0,[z0,z223,z2,z8,z5,z6]),(0,[z0,z1,z8,z5,z740,z130])],[(0,[z0,z1,z2,z8,z859,z6]),(0,[z0,z2,z8,z5,z860,z6]),(0,[z0,z1,z2,z81,z131,z6])],[(0,[z0,z2,z8,z5,z861,z6])],[(0,[z0,z309,z2,z387,z5,z6]),(0,[z0,z1,z2,z152,z8,z6]),(1,[z0,z1,z8,z712,z6])],[(0,[z0,z1,z2,z8,z5,z862]),(0,[z0,z863,z1,z2,z8,z5]),(0,[z0,z1,z2,z8,z864,z6]),(0,[z0,z1,z128,z3,z5,z6]),(0,[z0,z177,z2,z8,z5,z100]),(0,[z0,z1,z2,z8,z865,z6])]],
   [[(0,[z0,z1,z2,z235,z8,z5]),(0,[z0,z866,z1,z2,z8,z6]),(0,[z0,z1,z2,z867,z5,z6]),(0,[z0,z1,z8,z5,z868,z6]),(0,[z0,z1,z206,z8,z5,z218]),(0,[z0,z1,z2,z49,z131,z6])],[(0,[z0,z869,z2,z8,z5,z6]),(0,[z0,z870,z1,z2,z8,z5]),(0,[z0,z214,z2,z8,z5,z40])],[(0,[z0,z419,z1,z2,z8,z5]),(0,[z0,z1,z2,z54,z235,z5]),(0,[z0,z140,z2,z8,z5,z189])],[(0,[z1,z2,z4,z807,z5,z6]),(0,[z0,z871,z2,z8,z5,z6]),(0,[z0,z83,z2,z8,z5,z40]),(0,[z0,z872,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z873])],[(0,[z0,z874,z1,z2,z8,z6]),(0,[z0,z1,z2,z875,z5,z6])],[(0,[z10,z257,z2,z92,z5,z6]),(0,[z11,z0,z1,z711,z5,z6])],[(0,[z0,z419,z2,z8,z5,z129]),(0,[z139,z1,z2,z161,z68,z6])]],
   [[(0,[z39,z34,z2,z8,z5,z6]),(0,[z852,z1,z2,z8,z5,z6]),(0,[z0,z876,z2,z8,z5,z6]),(0,[z0,z1,z9,z481,z8,z6]),(0,[z0,z33,z140,z2,z8,z5]),(0,[z0,z309,z2,z767,z5,z6]),(0,[z0,z33,z2,z8,z5,z449]),(0,[z0,z1,z2,z438,z5,z6]),(0,[z0,z153,z2,z5,z242,z412])],[(0,[z0,z257,z2,z8,z5,z6]),(0,[z0,z1,z2,z5,z877,z6]),(0,[z0,z118,z2,z8,z5,z129])],[(0,[z0,z260,z2,z8,z5,z6]),(0,[z0,z878,z2,z8,z5,z6]),(0,[z0,z309,z2,z426,z5,z6])],[(0,[z0,z2,z8,z5,z879,z6])],[(0,[z0,z188,z2,z8,z5,z129]),(0,[z0,z880,z2,z8,z5,z6]),(0,[z1,z2,z8,z5,z189,z819])],[(0,[z0,z270,z1,z2,z8,z5]),(0,[z0,z1,z8,z5,z881,z6])],[(0,[z0,z140,z2,z293,z8,z5]),(0,[z0,z273,z2,z8,z5,z129])],[(0,[z0,z260,z2,z54,z5,z6]),(0,[z0,z1,z2,z8,z882,z6]),(0,[z0,z883,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z884,z6]),(0,[z0,z1,z2,z5,z885,z6])]],
   [[],[(0,[z44,z2,z8,z45,z56,z6])],[(0,[z0,z60,z2,z8,z5,z6]),(0,[z0,z886,z1,z2,z5,z6]),(0,[z0,z2,z8,z5,z319,z6]),(0,[z0,z887,z2,z8,z5,z6]),(0,[z0,z2,z888,z8,z5,z6])],[(0,[z0,z24,z1,z441,z8,z6])],[(0,[z0,z151,z1,z2,z54,z6]),(0,[z0,z889,z2,z8,z5,z6])],[(0,[z0,z33,z2,z8,z5,z352]),(0,[z0,z1,z2,z8,z5,z890]),(0,[z10,z1,z2,z807,z5,z6]),(0,[z0,z291,z1,z2,z135,z8]),(0,[z0,z1,z2,z8,z891,z6]),(0,[z892,z0,z1,z2,z8,z5]),(0,[z0,z893,z1,z2,z8,z5])],[(0,[z0,z1,z3,z194,z5,z6]),(0,[z0,z894,z1,z2,z8,z5]),(1,[z0,z735,z8,z5,z6])],[(0,[z0,z1,z2,z895,z5,z6])]],
   [[(0,[z44,z1,z2,z8,z45,z6]),(0,[z0,z33,z2,z8,z5,z384])],[(0,[z0,z1,z2,z8,z5,z896]),(0,[z0,z897,z1,z2,z5,z6])],[(0,[z290,z0,z151,z1,z2,z6]),(0,[z0,z1,z2,z8,z898,z6]),(0,[z0,z1,z2,z8,z5,z899]),(0,[z0,z13,z2,z274,z5,z14]),(0,[z0,z1,z2,z81,z885,z6]),(1,[z0,z1,z2,z8,z733])],[(0,[z230,z0,z270,z1,z8,z5]),(0,[z0,z2,z8,z5,z848,z129])],[(0,[z0,z900,z2,z8,z5,z6]),(0,[z44,z1,z466,z2,z8,z6]),(0,[z0,z113,z1,z2,z885,z6])],[(0,[z0,z177,z2,z8,z5,z207]),(0,[z0,z1,z2,z901,z5,z6]),(0,[z1,z2,z8,z5,z819,z6])],[(0,[z0,z154,z2,z8,z5,z207]),(0,[z1,z2,z839,z8,z5,z6]),(0,[z0,z1,z902,z8,z5,z6]),(0,[z0,z1,z903,z8,z5,z6]),(0,[z0,z904,z2,z8,z5,z6]),(0,[z0,z1,z2,z905,z5,z6]),(0,[z44,z1,z2,z8,z45,z473])],[(0,[z906,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z907,z8,z5])]],
   [[(0,[z0,z1,z2,z908,z5,z6]),(0,[z455,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z909,z5,z6]),(0,[z0,z910,z2,z8,z5,z6])],[(0,[z0,z1,z2,z911,z5,z6])],[(0,[z0,z912,z2,z8,z5,z6]),(0,[z0,z1,z2,z913,z5,z6]),(0,[z96,z1,z61,z353,z5,z6]),(0,[z0,z1,z2,z8,z914,z6]),(0,[z0,z1,z9,z8,z26,z6])],[(0,[z10,z230,z1,z92,z5,z6]),(0,[z0,z1,z206,z699,z8,z5]),(0,[z0,z1,z2,z293,z573,z5])],[(0,[z1,z839,z61,z8,z5,z6]),(0,[z96,z290,z1,z61,z5,z6]),(0,[z0,z428,z2,z8,z5,z848]),(0,[z0,z915,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z916]),(0,[z0,z1,z2,z81,z472,z6]),(0,[z0,z1,z917,z8,z5,z6]),(0,[z0,z918,z1,z2,z8,z5]),(0,[z642,z11,z0,z1,z5,z6]),(0,[z0,z1,z2,z5,z830,z6])],[(0,[z208,z1,z2,z623,z5,z6]),(0,[z0,z1,z2,z4,z15,z6])],[(0,[z0,z1,z2,z919,z5,z6]),(0,[z0,z113,z1,z2,z472,z6])]],
   [[(0,[z0,z920,z1,z2,z8,z5])],[(0,[z0,z428,z2,z8,z5,z207]),(0,[z0,z2,z8,z5,z921,z6]),(0,[z0,z1,z2,z8,z5,z922]),(0,[z0,z1,z2,z8,z923,z5]),(0,[z10,z231,z1,z2,z5,z6]),(0,[z0,z270,z257,z2,z8,z5]),(0,[z0,z1,z2,z8,z924,z6]),(0,[z0,z24,z1,z8,z25,z369])],[(0,[z39,z362,z2,z8,z5,z6]),(0,[z0,z925,z1,z2,z8,z5]),(0,[z0,z1,z2,z8,z5,z369]),(0,[z174,z0,z1,z8,z5,z740]),(0,[z0,z153,z1,z2,z5,z242])],[(0,[z0,z154,z440,z8,z5,z6]),(0,[z0,z1,z926,z8,z5,z6]),(0,[z103,z521,z2,z8,z5,z77])],[(0,[z0,z419,z33,z2,z8,z5]),(0,[z44,z1,z2,z500,z8,z6]),(0,[z0,z1,z2,z8,z733,z66])],[(0,[z0,z1,z2,z8,z5,z927]),(0,[z0,z60,z272,z2,z8,z6]),(0,[z0,z1,z135,z8,z138,z5]),(0,[z0,z928,z2,z8,z5,z6])],[(0,[z0,z521,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z929,z6]),(0,[z0,z1,z2,z8,z5,z930]),(0,[z0,z145,z2,z8,z116,z6]),(0,[z931,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z819]),(0,[z0,z2,z8,z5,z40,z848])]],
   [[(0,[z290,z0,z1,z2,z235,z5])],[(0,[z0,z257,z2,z135,z8,z5]),(0,[z103,z1,z2,z232,z8,z5]),(0,[z0,z13,z2,z274,z5,z22]),(0,[z0,z1,z711,z95,z5,z6]),(0,[z0,z1,z8,z5,z27,z740])],[(0,[z0,z1,z2,z8,z932,z6]),(0,[z0,z419,z140,z2,z8,z5]),(0,[z0,z1,z839,z8,z5,z6]),(0,[z0,z1,z2,z8,z933,z6]),(1,[z0,z1,z2,z5,z830])],[(0,[z0,z1,z2,z5,z934,z6]),(0,[z0,z935,z1,z2,z8,z6]),(0,[z0,z2,z8,z5,z936,z6]),(0,[z302,z0,z428,z2,z8,z5])],[(0,[z0,z2,z8,z5,z40,z207]),(0,[z76,z1,z2,z8,z5,z189])],[(0,[z0,z1,z2,z937,z5,z6]),(0,[z96,z322,z1,z61,z8,z5]),(0,[z76,z239,z1,z2,z8,z5]),(0,[z0,z2,z8,z5,z750,z6]),(0,[z1,z2,z8,z5,z6,z938]),(0,[z0,z1,z157,z2,z15,z6])],[(0,[z939,z0,z1,z2,z8,z5]),(0,[z0,z1,z2,z940,z5,z6]),(0,[z0,z1,z2,z92,z15,z6]),(0,[z0,z1,z2,z8,z5,z941]),(0,[z0,z140,z2,z8,z179,z5]),(0,[z0,z1,z2,z5,z942,z6]),(0,[z0,z1,z943,z8,z5,z6]),(0,[z0,z944,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z945]),(0,[z178,z0,z1,z2,z8,z733])],[(0,[z0,z1,z272,z2,z235,z8]),(0,[z0,z1,z2,z8,z946,z6]),(0,[z230,z208,z0,z1,z5,z6]),(0,[z0,z947,z1,z8,z5,z6]),(0,[z139,z450,z1,z2,z8,z6]),(0,[z0,z1,z2,z948,z5,z6]),(0,[z0,z33,z2,z8,z5,z499])]],
   [[(0,[z0,z1,z2,z8,z5,z949]),(0,[z0,z2,z8,z5,z158,z6]),(0,[z0,z950,z1,z2,z8,z5])],[(0,[z0,z1,z2,z8,z5,z951]),(1,[z1,z2,z8,z5,z819]),(0,[z0,z1,z2,z8,z5,z952]),(0,[z0,z155,z2,z8,z5,z6])],[(0,[z0,z1,z2,z953,z5,z6]),(0,[z0,z1,z2,z8,z954,z5]),(0,[z76,z1,z2,z8,z5,z267]),(0,[z0,z955,z1,z2,z8,z5])],[(0,[z0,z1,z2,z8,z956,z6]),(0,[z0,z1,z8,z5,z957,z6]),(0,[z165,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z8,z5,z958]),(0,[z0,z1,z2,z8,z750,z6]),(0,[z0,z276,z2,z8,z5,z129]),(0,[z0,z1,z2,z8,z733,z5])],[(0,[z0,z1,z2,z959,z8,z5]),(0,[z11,z0,z1,z194,z5,z6]),(1,[z1,z839,z8,z5,z6]),(0,[z0,z960,z2,z8,z5,z6]),(0,[z230,z0,z475,z8,z5,z6]),(0,[z0,z270,z2,z475,z8,z5])],[(0,[z0,z961,z1,z2,z8,z6]),(0,[z0,z962,z2,z8,z5,z6]),(0,[z0,z1,z8,z963,z5,z6])],[(0,[z0,z1,z964,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z965]),(0,[z966,z0,z1,z2,z8,z6]),(0,[z0,z113,z1,z2,z117,z6]),(0,[z0,z2,z293,z8,z5,z412])],[(0,[z0,z309,z2,z8,z5,z207]),(0,[z0,z177,z479,z8,z5,z6]),(0,[z290,z0,z1,z2,z5,z6]),(0,[z0,z270,z1,z8,z138,z5]),(0,[z302,z1,z2,z8,z5,z77])]],
   [[(0,[z11,z670,z0,z1,z5,z6]),(0,[z10,z1,z2,z152,z92,z6]),(0,[z0,z33,z335,z2,z8,z5]),(0,[z0,z2,z967,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z740]),(0,[z0,z1,z8,z5,z740,z6])],[(0,[z0,z1,z2,z8,z5,z968]),(0,[z0,z2,z8,z5,z412,z6]),(0,[z0,z1,z969,z8,z5,z6])],[(0,[z0,z1,z970,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z971]),(0,[z0,z2,z8,z5,z470,z129])],[(0,[z0,z1,z2,z8,z972,z6]),(0,[z0,z24,z90,z8,z25,z6])],[(0,[z0,z1,z2,z8,z973,z6]),(0,[z0,z1,z2,z8,z974,z6])],[(0,[z0,z1,z2,z975,z5,z6]),(0,[z230,z0,z1,z81,z5,z6]),(0,[z976,z0,z1,z2,z8,z5]),(0,[z0,z977,z2,z8,z5,z6])],[(0,[z0,z978,z2,z8,z5,z6])]],
   [[(0,[z0,z2,z475,z152,z8,z6]),(0,[z0,z291,z1,z2,z117,z6])],[(0,[z0,z979,z2,z8,z5,z6]),(0,[z0,z980,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z981]),(0,[z0,z1,z2,z982,z8,z6]),(0,[z0,z1,z2,z8,z5,z983]),(0,[z0,z1,z2,z293,z5,z323])],[(0,[z0,z1,z2,z8,z5,z984]),(0,[z44,z366,z2,z8,z45,z6]),(0,[z0,z1,z2,z5,z985,z6])],[(0,[z39,z0,z419,z2,z8,z5]),(0,[z10,z1,z2,z92,z5,z6]),(0,[z0,z986,z2,z8,z5,z6]),(0,[z103,z1,z2,z8,z5,z77])],[(0,[z0,z1,z2,z8,z5,z987]),(0,[z322,z0,z260,z2,z8,z5]),(0,[z322,z0,z1,z2,z54,z5]),(0,[z0,z1,z2,z8,z988,z6])],[(0,[z0,z989,z2,z8,z5,z6]),(0,[z0,z24,z1,z8,z25,z6])],[(0,[z0,z1,z2,z8,z5,z6]),(0,[z10,z270,z1,z2,z92,z5]),(0,[z0,z270,z1,z2,z152,z8])]],
   [[(0,[z0,z1,z2,z990,z5,z6]),(0,[z0,z1,z2,z8,z5,z991]),(0,[z344,z1,z2,z92,z5,z6]),(0,[z0,z1,z9,z2,z101,z6])],[(0,[z0,z1,z2,z5,z992,z6]),(0,[z0,z1,z2,z8,z5,z993]),(0,[z0,z1,z994,z8,z5,z6]),(0,[z0,z995,z2,z8,z5,z6])],[(0,[z0,z996,z1,z2,z8,z5]),(0,[z0,z997,z1,z2,z8,z6]),(0,[z0,z153,z140,z2,z8,z5]),(0,[z0,z1,z2,z8,z998,z6]),(0,[z0,z24,z1,z8,z712,z6]),(0,[z0,z1,z8,z5,z999,z6])],[(0,[z0,z2,z8,z5,z116,z207]),(0,[z96,z1,z235,z61,z8,z5])],[(0,[z0,z1,z1000,z8,z5,z6]),(0,[z0,z1,z2,z54,z5,z6]),(0,[z0,z1,z2,z8,z1001,z6]),(0,[z0,z309,z2,z292,z5,z6]),(0,[z0,z2,z8,z675,z116,z6]),(0,[z0,z1,z2,z5,z101,z6]),(0,[z0,z1,z2,z535,z117,z6])],[(0,[z0,z34,z2,z8,z5,z207]),(0,[z67,z0,z419,z2,z8,z5]),(0,[z0,z1,z2,z8,z5,z1002]),(0,[z0,z1,z2,z8,z5,z473]),(0,[z0,z2,z8,z5,z1003,z6]),(0,[z0,z109,z2,z8,z5,z563]),(0,[z11,z0,z1,z2,z15,z6]),(1,[z0,z1,z2,z885,z6])],[(0,[z0,z852,z2,z8,z5,z6])],[(0,[z0,z151,z260,z2,z8,z6]),(0,[z0,z1004,z2,z8,z5,z6])]],
   [[(0,[z0,z2,z767,z292,z5,z6]),(0,[z0,z2,z767,z8,z5,z6]),(0,[z0,z1005,z2,z8,z5,z6]),(0,[z0,z1006,z2,z8,z5,z6])],[(0,[z230,z0,z1,z5,z117,z6]),(0,[z0,z2,z8,z5,z1007,z6]),(0,[z0,z1008,z2,z8,z5,z6]),(1,[z0,z1,z8,z5,z740]),(0,[z0,z1,z627,z2,z117,z6])],[(0,[z0,z257,z8,z138,z5,z6]),(0,[z0,z1,z2,z1009,z5,z6])],[(0,[z0,z1,z2,z1010,z5,z6]),(0,[z0,z2,z8,z205,z5,z56]),(0,[z0,z1,z2,z8,z5,z1011])],[(0,[z0,z1,z9,z26,z101,z6]),(0,[z0,z1,z2,z8,z733,z6])],[(0,[z0,z2,z8,z697,z116,z6]),(0,[z230,z0,z1,z194,z5,z6]),(0,[z0,z291,z257,z2,z8,z6]),(0,[z0,z1,z157,z630,z5,z6]),(0,[z0,z145,z2,z8,z116,z563]),(0,[z0,z1,z2,z8,z15,z6])],[(0,[z1012,z1,z2,z8,z5,z6])],[(0,[z0,z1,z2,z1013,z5,z6]),(0,[z0,z1,z2,z472,z5,z6]),(0,[z0,z1014,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z1015])]],
   [[(0,[z0,z1,z1016,z8,z5,z6]),(0,[z0,z1017,z2,z8,z5,z6]),(0,[z0,z1018,z2,z8,z5,z6]),(0,[z0,z1,z152,z8,z138,z6])],[(0,[z96,z231,z1,z8,z5,z6]),(0,[z0,z1,z2,z5,z1019,z6]),(0,[z0,z1,z2,z5,z1020,z6]),(0,[z0,z291,z270,z1,z2,z8])],[(0,[z0,z1,z1021,z8,z5,z6]),(0,[z0,z291,z1,z2,z81,z6]),(0,[z0,z1,z2,z8,z179,z326]),(0,[z0,z509,z2,z8,z5,z129])],[(0,[z0,z1,z1022,z8,z5,z6]),(0,[z0,z1023,z1,z2,z8,z5]),(0,[z1024,z0,z1,z2,z8,z5]),(0,[z0,z1,z2,z8,z5,z1025]),(0,[z0,z1,z2,z81,z608,z6]),(0,[z0,z521,z2,z8,z5,z129]),(0,[z0,z2,z8,z750,z116,z6]),(0,[z0,z2,z8,z1026,z5,z6])],[(0,[z0,z1,z2,z8,z1027,z6])],[(0,[z0,z1,z1028,z8,z5,z6]),(0,[z0,z1,z157,z3,z15,z6])],[(0,[z852,z34,z2,z8,z5,z6]),(0,[z0,z2,z8,z5,z1029,z6])],[(0,[z0,z1,z2,z1030,z5,z6]),(0,[z0,z1,z2,z8,z5,z1031])]],
   [[(0,[z0,z260,z272,z2,z8,z6]),(0,[z1,z2,z8,z45,z727,z6])],[(0,[z0,z1032,z2,z8,z5,z6]),(0,[z0,z2,z8,z5,z1033,z6]),(0,[z230,z0,z1,z152,z8,z6]),(0,[z0,z2,z8,z5,z1034,z6]),(0,[z0,z1,z2,z8,z5,z1035]),(0,[z0,z2,z1036,z8,z5,z6])],[(0,[z44,z1,z2,z8,z205,z45])],[(0,[z0,z1,z2,z1037,z5,z6]),(0,[z0,z1038,z2,z8,z5,z6]),(0,[z103,z1,z2,z8,z5,z819]),(0,[z0,z1,z2,z1039,z5,z6]),(0,[z0,z1,z2,z8,z5,z830])],[(0,[z0,z110,z177,z8,z5,z6]),(0,[z0,z2,z274,z5,z306,z6]),(0,[z0,z2,z559,z8,z5,z129])],[(0,[z0,z1,z2,z8,z5,z1040]),(0,[z642,z1,z2,z92,z5,z6]),(0,[z0,z1,z2,z8,z5,z1041]),(0,[z0,z109,z2,z8,z5,z100])],[(0,[z0,z1,z8,z1042,z5,z6]),(0,[z96,z1,z272,z61,z8,z6]),(0,[z0,z1,z2,z8,z1043,z5]),(0,[z139,z1,z2,z8,z68,z6]),(0,[z0,z90,z2,z8,z5,z369]),(0,[z0,z1044,z2,z8,z5,z6])],[(0,[z174,z0,z1,z8,z5,z27])]],
   [[(0,[z0,z151,z1,z2,z235,z8]),(0,[z0,z291,z2,z475,z8,z6]),(0,[z0,z2,z8,z5,z1045,z6]),(0,[z0,z140,z2,z8,z5,z66]),(0,[z0,z1,z2,z8,z1046,z6]),(0,[z0,z155,z2,z8,z65,z66])],[(0,[z0,z24,z1,z2,z472,z6]),(0,[z0,z1047,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z1048]),(0,[z0,z1049,z2,z8,z5,z6]),(0,[z0,z1050,z2,z8,z5,z6])],[(0,[z0,z110,z735,z8,z5,z6]),(0,[z0,z1,z8,z711,z5,z6])],[(0,[z0,z291,z1,z2,z472,z6]),(0,[z0,z2,z274,z8,z5,z14]),(0,[z0,z1051,z2,z8,z5,z6])],[(0,[z67,z2,z8,z5,z315,z6]),(0,[z0,z24,z1,z8,z25,z183])],[(0,[z0,z475,z8,z138,z5,z6]),(0,[z0,z110,z396,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z183])],[(0,[z0,z1,z2,z135,z8,z5]),(0,[z0,z1,z2,z8,z5,z1052]),(0,[z0,z1,z2,z8,z1053,z6]),(0,[z0,z1,z91,z8,z5,z130])]],
   [[(0,[z0,z1,z2,z8,z727,z6]),(0,[z0,z153,z1,z2,z5,z306])],[(0,[z0,z1,z2,z1054,z5,z6]),(0,[z0,z1,z2,z81,z147,z6]),(0,[z0,z1,z2,z711,z5,z6])],[(0,[z0,z1055,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z205,z5])],[(0,[z96,z1,z61,z194,z5,z6]),(0,[z0,z2,z1056,z8,z5,z6])],[(0,[z0,z1057,z1,z2,z5,z6])],[(0,[z0,z154,z287,z8,z5,z6])],[(0,[z39,z94,z2,z8,z5,z6]),(0,[z139,z1,z2,z472,z68,z6]),(0,[z76,z0,z521,z2,z8,z5]),(0,[z0,z177,z8,z5,z616,z6]),(0,[z0,z1,z2,z8,z5,z563])],[(0,[z96,z1,z839,z8,z5,z6]),(1,[z0,z2,z8,z5,z848]),(0,[z0,z1,z2,z8,z5,z1058])]],
   [[(0,[z0,z60,z2,z235,z8,z5]),(0,[z10,z1,z138,z92,z5,z6]),(0,[z139,z1,z2,z8,z727,z6]),(0,[z0,z1,z2,z8,z5,z1059]),(0,[z0,z1,z2,z1060,z5,z6]),(0,[z0,z2,z8,z1061,z5,z6])],[(0,[z0,z64,z2,z8,z5,z369])],[(0,[z0,z366,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z1062]),(1,[z1,z2,z8,z727,z6]),(0,[z1063,z1,z2,z8,z5,z6])],[(0,[z0,z1,z1064,z2,z8,z5]),(0,[z0,z1,z2,z885,z117,z6])],[(0,[z0,z1,z2,z1065,z8,z5]),(0,[z0,z291,z1,z2,z8,z6]),(0,[z0,z1,z2,z8,z5,z1066]),(0,[z0,z1067,z2,z8,z5,z6])],[(0,[z0,z381,z2,z8,z116,z6]),(0,[z0,z1068,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z675,z66]),(0,[z0,z1,z2,z5,z830,z312]),(0,[z0,z1,z2,z8,z65,z66])],[]],
   [[(0,[z290,z0,z1,z272,z2,z6]),(0,[z0,z1,z2,z8,z5,z1069])],[(0,[z0,z1,z2,z1070,z5,z6]),(0,[z0,z1,z735,z8,z5,z6]),(0,[z0,z13,z2,z767,z5,z6])],[(0,[z322,z0,z60,z2,z8,z5]),(0,[z0,z1071,z2,z8,z5,z6]),(0,[z0,z64,z2,z8,z5,z183])],[(0,[z0,z1,z2,z8,z1072,z6]),(0,[z0,z109,z2,z8,z5,z207]),(0,[z0,z2,z8,z5,z1073,z6]),(0,[z0,z153,z1,z2,z5,z830]),(0,[z0,z2,z8,z65,z319,z66])],[(0,[z208,z1,z2,z807,z5,z6]),(0,[z0,z1074,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z1075]),(0,[z0,z1076,z2,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z1077]),(0,[z0,z1078,z2,z8,z5,z6])],[(0,[z0,z33,z2,z8,z5,z848]),(0,[z0,z1,z2,z8,z885,z6])],[(0,[z39,z34,z2,z8,z5,z82]),(0,[z0,z2,z1079,z8,z5,z6])]],
   [[(0,[z0,z1080,z2,z8,z5,z6]),(1,[z0,z2,z767,z5,z6])],[(0,[z0,z1,z2,z8,z5,z1081]),(0,[z0,z112,z287,z8,z5,z6])],[(0,[z0,z1,z2,z8,z5,z1082]),(0,[z96,z290,z0,z1,z5,z6]),(0,[z0,z1,z2,z8,z1083,z6]),(0,[z0,z1,z2,z8,z5,z1084]),(1,[z0,z1,z711,z5,z6]),(0,[z0,z1,z1085,z8,z5,z6])],[(0,[z96,z260,z61,z8,z5,z6]),(0,[z322,z0,z151,z1,z2,z8]),(0,[z1086,z0,z1,z8,z5,z6]),(0,[z0,z90,z2,z8,z5,z6]),(0,[z0,z1,z2,z8,z5,z1087])],[(0,[z0,z1,z2,z8,z5,z1088]),(0,[z436,z0,z428,z2,z8,z5]),(0,[z0,z151,z60,z2,z8,z6]),(0,[z0,z1,z2,z8,z5,z1089]),(0,[z0,z1,z1090,z8,z5,z6]),(0,[z1091,z0,z2,z8,z5,z6])],[(0,[z39,z146,z34,z2,z8,z5]),(0,[z0,z1,z2,z8,z1092,z6]),(0,[z0,z1,z2,z1093,z5,z6])],[(0,[z10,z2,z475,z92,z5,z6]),(0,[z0,z1,z2,z8,z5,z1094]),(0,[z0,z1,z2,z8,z5,z1095]),(0,[z0,z1096,z2,z8,z5,z6])],[(0,[z0,z1097,z1,z8,z5,z6]),(0,[z0,z1,z1098,z8,z5,z6]),(0,[z0,z153,z1,z2,z650,z5]),(0,[z0,z2,z274,z767,z5,z6]),(0,[z0,z1099,z2,z8,z5,z6])]],
   [[(0,[z0,z2,z274,z240,z5,z6]),(0,[z0,z735,z287,z8,z5,z6])],[(0,[z0,z2,z475,z8,z5,z6]),(0,[z0,z1,z2,z8,z1100,z6]),(0,[z0,z1,z2,z353,z5,z6]),(0,[z139,z389,z1,z2,z8,z6]),(0,[z0,z1,z2,z8,z1101,z6]),(0,[z0,z1,z8,z26,z712,z6])],[(0,[z1,z219,z839,z8,z5,z6]),(0,[z332,z1,z2,z8,z5,z189]),(0,[z1102,z0,z1,z2,z8,z5]),(0,[z1103,z1,z2,z8,z5,z6]),(0,[z0,z1,z157,z3,z5,z6]),(0,[z0,z1,z2,z5,z242,z830])],[(0,[z0,z1,z2,z8,z5,z1104]),(0,[z96,z60,z61,z8,z5,z6]),(0,[z0,z2,z8,z5,z1105,z6]),(0,[z0,z1,z2,z8,z5,z1106]),(0,[z0,z1,z2,z131,z885,z6])],[(0,[z0,z1,z2,z5,z1107,z6]),(0,[z0,z33,z2,z8,z5,z40])],[(0,[z290,z278,z0,z1,z5,z6]),(0,[z0,z1,z2,z8,z5,z14]),(0,[z0,z1,z3,z711,z5,z6])],[(0,[z0,z1,z2,z8,z1108,z6]),(0,[z0,z428,z140,z2,z8,z5]),(0,[z11,z0,z1,z598,z5,z6]),(0,[z0,z2,z8,z5,z1109,z6]),(0,[z0,z1110,z2,z8,z5,z6])],[(0,[z0,z1,z2,z1111,z5,z6]),(0,[z0,z2,z8,z5,z319,z66])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 556) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 556).take 508) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1064)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [556, 508] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_nil pbend))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 170).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 170).take 86).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [170, 86] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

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

end PEqualNP.Outside.L_meta_87785

theorem PEqualNP.Outside.L_meta_87785 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132968 * 2 ^ 32 + 3936929792) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132968 * 2 ^ 32 + 3936929792) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87785.solve