import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93593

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
  Nat.testBit (4008241888 * 2 ^ 32 + 3974676672) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x06062c5b8cf03798#64 ++ 0x0303162dc6781bcc#64 ++ 0xbe8e7cff9df07f99#64 ++ 0x5f473e7fcef83fcc#64 : BitVec 256),
   (0x00309538a0168aaa#64 ++ 0x00184a9c500b4555#64 ++ 0xff719f38e23f8fff#64 ++ 0xffb8cf9c711fc7ff#64 : BitVec 256),
   (0x218142c057415154#64 ++ 0x10c0a1602ba0a8aa#64 ++ 0xef81e3c0ffc1f1ff#64 ++ 0xf7c0f1e07fe0f8ff#64 : BitVec 256),
   (0x51da03ed03fa01e0#64 ++ 0x28ed01f681fd00f0#64 ++ 0xf5fe03ff03fe01e0#64 ++ 0x7aff01ff81ff00f0#64 : BitVec 256),
   (0x89eff80003adec00#64 ++ 0x44f7fc0001d6f600#64 ++ 0xfbfffc0003fffe00#64 ++ 0x7dfffe0001ffff00#64 : BitVec 256),
   (0x1dfdffb6f8000000#64 ++ 0x8efeffdb7c000000#64 ++ 0xddfffffffc000000#64 ++ 0x6efffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0xff719f38e23f8fff 0xffb8cf9c711fc7ff

def z1 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0xbe8e7cff9df07f99 0x5f473e7fcef83fcc

def z2 : W := mkw 0x1dfdffb6f8068822 0x8efeffdb7c034411 0xddfffffffe0f8066 0xeeffffffff07c033

def z3 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z4 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z5 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z6 : W := mkw 0x0030912020068822 0x0018489010034411 0x41718300620f8066 0xa0b8c1803107c033

def z7 : W := mkw 0x04042c1288000000 0x0202160944000000 0x9c8e7cff9c000000 0x4e473e7fce000000

def z8 : W := mkw 0x060628430ce03510 0x0303142186701a88 0x008e60c71dc07000 0x004730638ee03800

def z9 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xddfffffffc000000 0x6efffffffe000000

def z10 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0xffffe3fffffff1ff 0xfffff1fffffff8ff

def z11 : W := mkw 0x09cd680000000000 0x04e6b40000000000 0x008e600000000000 0x0047300000000000

def z12 : W := mkw 0x2000004004401154 0x10000020022008aa 0x00000000000001ff 0x80000000000000ff

def z13 : W := mkw 0x2181400057015014 0x10c0a0002b80a80a 0xeb81e000ffc1f01f 0xf5c0f0007fe0f80f

def z14 : W := mkw 0x0202004904f03798 0x0101002482781bcc 0x2200000001f07f99 0x1100000000f83fcc

def z15 : W := mkw 0x51da03e503e80140 0x28ed01f281f400a0 0xd5fe03ff01c00000 0x6aff01ff80e00000

def z16 : W := mkw 0x0000000800168aaa 0x00000004000b4555 0x22000000023f8fff 0x91000000011fc7ff

def z17 : W := mkw 0x1dcd6a8658000000 0x8ee6b5432c000000 0x008e60c71c000000 0x004730638e000000

def z18 : W := mkw 0x1fcf6edfdcf03798 0x8fe7b76fee781bcc 0xbe8e7cff9df07f99 0x5f473e7fcef83fcc

def z19 : W := mkw 0x00100128001200a0 0x0008009400090050 0xf5700338023e01e0 0x7ab8019c011f00f0

def z20 : W := mkw 0x06042c128c003618 0x0302160946001b0c 0x0a007c009c007e19 0x05003e004e003f0c

def z21 : W := mkw 0x8825f8000005ec00 0x4412fc000002f600 0x0a01fc000001fe00 0x0500fe000000ff00

def z22 : W := mkw 0x9dfdffb6f805ec00 0xcefeffdb7c02f600 0xdffffffffc01fe00 0x6ffffffffe00ff00

def z23 : W := mkw 0x9dffffbefbbfeeaa 0xceffffdf7ddff755 0xffffffffffffffff 0xffffffffffffffff

def z24 : W := mkw 0x0400041288000000 0x0200020944000000 0x040000ff9c000000 0x0200007fce000000

def z25 : W := mkw 0x19f9d3a470000000 0x8cfce9d238000000 0x4171830060000000 0x20b8c18030000000

def z26 : W := mkw 0x2181428053014044 0x10c0a1402980a022 0x4101830062018066 0xa080c1803100c033

def z27 : W := mkw 0x0002004900f00180 0x00010024807800c0 0xb48e00ff01f00180 0x5a47007f80f800c0

def z28 : W := mkw 0x5dfdffb6fb0a0060 0xaefeffdb7d850030 0xddfffffffe0e0060 0x6effffffff070030

def z29 : W := mkw 0x2000004007415154 0x1000002003a0a8aa 0x2200000003c1f1ff 0x9100000001e0f8ff

def z30 : W := mkw 0x51da03ad00ba00a0 0x28ed01d6805d0050 0xd5fe03ff003e0000 0x6aff01ff801f0000

def z31 : W := mkw 0x01cb400003a94000 0x00e5a00001d4a000 0xfbffe00003fff000 0x7dfff00001fff800

def z32 : W := mkw 0x0181400003014000 0x00c0a0000180a000 0xeb81e00003c1f000 0x75c0f00001e0f800

def z33 : W := mkw 0xa9effac057edfd54 0x54f7fd602bf6feaa 0xffffffc0ffffffff 0xffffffe07fffffff

def z34 : W := mkw 0x51da03ed03fe8bea 0x28ed01f681ff45f5 0xf7fe03ff03ff8fff 0xfbff01ff81ffc7ff

def z35 : W := mkw 0x886eb80000acac00 0x44375c0000565600 0x107e1c00003e0e00 0x083f0e00001f0700

def z36 : W := mkw 0x57de2bef0ffa35f0 0x2bef15f787fd1af8 0xf5fe63ff1ffe71e0 0x7aff31ff8fff38f0

def z37 : W := mkw 0x0c25fc12f8048a0a 0x8612fe097c024505 0x0a01fc00fc018e1f 0x8500fe007e00c70f

def z38 : W := mkw 0x1dfdffbef8168aaa 0x8efeffdf7c0b4555 0xfffffffffe3f8fff 0xffffffffff1fc7ff

def z39 : W := mkw 0x0181428050000000 0x00c0a14028000000 0x4101830060000000 0x2080c18030000000

def z40 : W := mkw 0x05856e92d8000000 0x02c2b7496c000000 0xdd8ffffffc000000 0x6ec7fffffe000000

def z41 : W := mkw 0x0002000900b00080 0x0001000480580040 0x100e003f00300000 0x0807001f80180000

def z42 : W := mkw 0x0181428050000000 0x00c0a14028000000 0xcd81e3c0fc000000 0x66c0f1e07e000000

def z43 : W := mkw 0x46062c5b8ffa37f8 0x2303162dc7fd1bfc 0xbe8e7cff9ffe7ff9 0x5f473e7fcfff3ffc

def z44 : W := mkw 0x141007b6f8000000 0x8a0803db7c000000 0x040003fffc000000 0x020001fffe000000

def z45 : W := mkw 0x9dffffb6fbadec00 0xceffffdb7dd6f600 0xfffffffffffffe00 0x7fffffffffffff00

def z46 : W := mkw 0x01b097f8a3568bea 0x00d84bfc51ab45f5 0xfff19ff8e3ff8fff 0xfff8cffc71ffc7ff

def z47 : W := mkw 0x507a953da0be8aaa 0x283d4a9ed05f4555 0xff7f9f3fe23f8fff 0xffbfcf9ff11fc7ff

def z48 : W := mkw 0x501003ed005201e0 0x280801f6802900f0 0x040003ff000001e0 0x020001ff800000f0

def z49 : W := mkw 0x505a012d00ba00a0 0x282d0096805d0050 0x107e003f003e0000 0x083f001f801f0000

def z50 : W := mkw 0x0dedfc12f8000000 0x86f6fe097c000000 0xd9fffc00fc000000 0x6cfffe007e000000

def z51 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0x41ffe00003cff000 0x20fff00001e7f800

def z52 : W := mkw 0x0000000000000000 0x0000000000000000 0xef018300e20181ff 0xf780c1807100c0ff

def z53 : W := mkw 0x00100538a01202aa 0x0008029c50090155 0x04000338e00001ff 0x8200019c700000ff

def z54 : W := mkw 0x89cf680003a96400 0x44e7b40001d4b200 0x008e600001c07000 0x0047300000e03800

def z55 : W := mkw 0x89fffd38a3bfeeaa 0x44fffe9c51dff755 0xffffff38e3ffffff 0xffffff9c71ffffff

def z56 : W := mkw 0x8002000003adec00 0x4001000001d6f600 0x2200000003fffe00 0x1100000001ffff00

def z57 : W := mkw 0x200002c054401154 0x100001602a2008aa 0x040003c0fc0001ff 0x820001e07e0000ff

def z58 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0x6170030003fe01e0 0x30b8018001ff00f0

def z59 : W := mkw 0x4002004903fa01e0 0x2001002481fd00f0 0x2000000003fe01e0 0x1000000001ff00f0

def z60 : W := mkw 0x0c25fc12f8000000 0x8612fe097c000000 0x0801fc00fc000000 0x0400fe007e000000

def z61 : W := mkw 0x51d803a4030a0060 0x28ec01d201850030 0x41700300020e0060 0x20b8018001070030

def z62 : W := mkw 0x9dcf6a865ba96400 0xcee7b5432dd4b200 0x008e60c71dc07000 0x004730638ee03800

def z63 : W := mkw 0x21a1d6d0f745db5e 0x10d0eb687ba2edaf 0xef81ffc0ffc1ffff 0xf7c0ffe07fe0ffff

def z64 : W := mkw 0x0187680003a16400 0x00c3b40001d0b200 0xfb8ffc0003f1fe00 0x7dc7fe0001f8ff00

def z65 : W := mkw 0x11d943a450000000 0x08eca1d228000000 0xddffe3fffc000000 0x6efff1fffe000000

def z66 : W := mkw 0x0000004004401110 0x0000002002200888 0xae8060c09dc07199 0x574030604ee038cc

def z67 : W := mkw 0x27876edbdff177dc 0x13c3b76deff8bbee 0xff8ffffffff1ffff 0xffc7fffffff8ffff

def z68 : W := mkw 0x0e25fc12fc003618 0x8712fe097e001b0c 0x0a01fc00fc007e19 0x0500fe007e003f0c

def z69 : W := mkw 0x0000000800100288 0x0000000400080144 0x2200000000300f99 0x11000000001807cc

def z70 : W := mkw 0x29edfac057415154 0x14f6fd602ba0a8aa 0xffffffc0ffc1f1ff 0xffffffe07fe0f8ff

def z71 : W := mkw 0x11d803a400000000 0x08ec01d200000000 0xd5fe03ff00000000 0x6aff01ff80000000

def z72 : W := mkw 0x0404280208000000 0x0202140104000000 0x008e60c71c000000 0x004730638e000000

def z73 : W := mkw 0x0000000000000000 0x0000000000000000 0x948e00ff00000000 0x4a47007f80000000

def z74 : W := mkw 0x8deffc128badec00 0x46f7fe0945d6f600 0xfffffcff9ffffe00 0x7ffffe7fcfffff00

def z75 : W := mkw 0x0006280000a02400 0x0003140000501200 0xba8e7c0001f07e00 0x5d473e0000f83f00

def z76 : W := mkw 0x2181404007415154 0x10c0a02003a0a8aa 0xeb81e00003c1f1ff 0xf5c0f00001e0f8ff

def z77 : W := mkw 0x1e7ebd7facf03798 0x8f3f5ebfd6781bcc 0xbefe7cff9df07f99 0x5f7f3e7fcef83fcc

def z78 : W := mkw 0x0181400003014000 0x00c0a0000180a000 0x4101800002018000 0x2080c0000100c000

def z79 : W := mkw 0x09edf80000000000 0x04f6fc0000000000 0xd9fffc0000000000 0x6cfffe0000000000

def z80 : W := mkw 0x15d807b6f8000000 0x8aec03db7c000000 0xd5fe03fffc000000 0x6aff01fffe000000

def z81 : W := mkw 0x1dcd6e96d8000000 0x8ee6b74b6c000000 0x9c8e7cff9c000000 0x4e473e7fce000000

def z82 : W := mkw 0x51ca02cd03fa01e0 0x28e5016681fd00f0 0x208e00c703fe01e0 0x1047006381ff00f0

def z83 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0x10701c38003e0e00 0x08380e1c001f0700

def z84 : W := mkw 0x0002004900f00180 0x00010024807800c0 0x2000000001f00180 0x1000000000f800c0

def z85 : W := mkw 0x1dfcbfb6a8000000 0x8efe5fdb54000000 0xd5fe1fff00000000 0x6aff0fff80000000

def z86 : W := mkw 0x2181428053014044 0x10c0a1402980a022 0xef018300e20181ff 0xf780c1807100c0ff

def z87 : W := mkw 0x8beff84907fdff98 0x45f7fc2483feffcc 0xfbfffc0003ffff99 0x7dfffe0001ffffcc

def z88 : W := mkw 0x060004128c001218 0x030002094600090c 0x000000009c000019 0x000000004e00000c

def z89 : W := mkw 0x8e25fc128c05fe18 0x4712fe094602ff0c 0x0a01fc009c01fe19 0x0500fe004e00ff0c

def z90 : W := mkw 0x86062c5b8ffdff98 0x4303162dc7feffcc 0xbe8e7cff9fffff99 0x5f473e7fcfffffcc

def z91 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0x140e1cff9c300f99 0x0a070e7fce1807cc

def z92 : W := mkw 0x01ca000003a80000 0x00e5000001d40000 0xf1fe000003fe0000 0x78ff000001ff0000

def z93 : W := mkw 0xd9fffbed03ffede0 0x6cfffdf681fff6f0 0xffffffff03ffffe0 0x7fffffff81fffff0

def z94 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0xf5fe63ff1ffe71e0 0x7aff31ff8fff38f0

def z95 : W := mkw 0x51ca02c503e80140 0x28e5016281f400a0 0xf1fe00c703fe0000 0x78ff006381ff0000

def z96 : W := mkw 0x25856ed2df415154 0x12c2b7696fa0a8aa 0xff8fffffffc1f1ff 0xffc7ffffffe0f8ff

def z97 : W := mkw 0x886eb80003adec00 0x44375c0001d6f600 0x327e1c0003fffe00 0x193f0e0001ffff00

def z98 : W := mkw 0x0000041880100288 0x0000020c40080144 0xbe001c3880300f99 0x5f000e1c401807cc

def z99 : W := mkw 0x8ffffd7bafffffba 0x47fffebdd7ffffdd 0xffffffffffffffff 0xffffffffffffffff

def z100 : W := mkw 0x0610057bac5213ba 0x030802bdd62909dd 0x040003fffc0001ff 0x820001fffe0000ff

def z101 : W := mkw 0x51fa97fda3fa01e0 0x28fd4bfed1fd00f0 0xfdff9fffe3fe01e0 0x7effcffff1ff00f0

def z102 : W := mkw 0x00209410a0048a0a 0x00104a0850024505 0x00001c0000000e00 0x00000e0000000700

def z103 : W := mkw 0x1ffffffffcf03798 0x8ffffffffe781bcc 0xfffffffffdf07f99 0x7ffffffffef83fcc

def z104 : W := mkw 0x1058012400000000 0x082c009200000000 0x107e003f00000000 0x083f001f80000000

def z105 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0xdd719f38e03e0e00 0x6eb8cf9c701f0700

def z106 : W := mkw 0x2001400054015014 0x1000a0002a00a80a 0x0a01e000fc01f01f 0x8500f0007e00f80f

def z107 : W := mkw 0x9dffffb6f8acac00 0xceffffdb7c565600 0xddfffffffc3e0e00 0x6efffffffe1f0700

def z108 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0x10fe7cff1c000000 0x087f3e7f8e000000

def z109 : W := mkw 0x0200000004003618 0x0100000002001b0c 0x0200000000007e19 0x0100000000003f0c

def z110 : W := mkw 0x0202000900b02688 0x0101000480581344 0x0000000000300e00 0x0000000000180700

def z111 : W := mkw 0x0002000000a02400 0x0001000000501200 0x2200000001f07e00 0x1100000000f83f00

def z112 : W := mkw 0x8e6ebc1b88bcae88 0x47375e0dc45e5744 0x107e1c3f003e0e00 0x083f0e1f801f0700

def z113 : W := mkw 0x06062c1b88b02688 0x0303160dc4581344 0x9c8e7cff9c300e00 0x4e473e7fce180700

def z114 : W := mkw 0x21b1d3e07747d976 0x10d8e9f03ba3ecbb 0xeff1e3c0ffcff1ff 0xf7f8f1e07fe7f8ff

def z115 : W := mkw 0x71fbd7fdf7ffdbfe 0x38fdebfefbffedff 0xffffffffffffffff 0xffffffffffffffff

def z116 : W := mkw 0x51d803a4030a0060 0x28ec01d201850030 0xd5fe03ff020e0060 0x6aff01ff81070030

def z117 : W := mkw 0x8fcf68430fe97510 0x47e7b42187f4ba88 0x008e60c71dc07000 0x004730638ee03800

def z118 : W := mkw 0xa9eff84007edfd54 0x54f7fc2003f6feaa 0xfbfffc0003ffffff 0xfdfffe0001ffffff

def z119 : W := mkw 0x8824b8000004ac00 0x44125c0000025600 0x00001c0000000e00 0x00000e0000000700

def z120 : W := mkw 0xa002004007edfd54 0x5001002003f6feaa 0x2200000003ffffff 0x9100000001ffffff

def z121 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0x008060c01dc07000 0x004030600ee03800

def z122 : W := mkw 0x0000000000000000 0x0000000000000000 0xf1700000023e0000 0x78b80000011f0000

def z123 : W := mkw 0x018002c003400140 0x00c0016001a000a0 0xe58003c003c001e0 0x72c001e001e000f0

def z124 : W := mkw 0x00209418a0148a8a 0x00104a0c500a4545 0xbe019c38e0318f9f 0xdf00ce1c7018c7cf

def z125 : W := mkw 0x541007fff85201e0 0xaa0803fffc2900f0 0x040003fffc0001e0 0x020001fffe0000f0

def z126 : W := mkw 0x00100538a01202aa 0x0008029c50090155 0x0000003800000000 0x0000001c00000000

def z127 : W := mkw 0x501007fda05203ea 0x280803fed02901f5 0x040003ffe00001ff 0x820001fff00000ff

def z128 : W := mkw 0x50580124000a0020 0x282c009200050010 0x00700000000e0000 0x0038000000070000

def z129 : W := mkw 0x0434bd32a8000000 0x021a5e9954000000 0xddfffffffc000000 0x6efffffffe000000

def z130 : W := mkw 0x06062c1b88b02688 0x0303160dc4581344 0x100e1c3f00300e00 0x08070e1f80180700

def z131 : W := mkw 0x886eb80000acac00 0x44375c0000565600 0xbafe7c0001fe7e00 0x5d7f3e0000ff3f00

def z132 : W := mkw 0x1c7cbfb6f8000000 0x8e3e5fdb7c000000 0x147e1ffffc000000 0x0a3f0ffffe000000

def z133 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0xfb719c38023f8e00 0x7db8ce1c011fc700

def z134 : W := mkw 0x19fdfba400000000 0x0cfefdd200000000 0xddffffff00000000 0x6effffff80000000

def z135 : W := mkw 0x0000000000000000 0x0000000000000000 0xe5000300020001e0 0x72800180010000f0

def z136 : W := mkw 0x2001400054015014 0x1000a0002a00a80a 0xef01e300fe01f1ff 0xf780f1807f00f8ff

def z137 : W := mkw 0x2001400050014004 0x1000a0002800a002 0x0001800060018006 0x8000c0003000c003

def z138 : W := mkw 0x0181400003014000 0x00c0a0000180a000 0x0080600001c07000 0x0040300000e03800

def z139 : W := mkw 0x51f893a4230e8862 0x28fc49d211874431 0x41718300620f8066 0xa0b8c1803107c033

def z140 : W := mkw 0x1dfdffb6f8048800 0x8efeffdb7c024400 0xfffffffffe3f8e00 0x7fffffffff1fc700

def z141 : W := mkw 0x8feffc5b8ffdff98 0x47f7fe2dc7feffcc 0xfffffcff9fffff99 0x7ffffe7fcfffffcc

def z142 : W := mkw 0x0636bd7bacf6bfba 0x031b5ebdd67b5fdd 0xffffffffffffffff 0xffffffffffffffff

def z143 : W := mkw 0x00309530a0000000 0x00184a9850000000 0x10701c3800000000 0x08380e1c00000000

def z144 : W := mkw 0x0020900000048800 0x0010480000024400 0xfb719c00023f8e00 0x7db8ce00011fc700

def z145 : W := mkw 0x2000028050000044 0x1000014028000022 0x0000030060000066 0x8000018030000033

def z146 : W := mkw 0x2202004907f177dc 0x1101002483f8bbee 0x2200000003f1ffff 0x9100000001f8ffff

def z147 : W := mkw 0x505a016d00fa01a0 0x282d00b6807d00d0 0xb4fe00ff01fe0180 0x5a7f007f80ff00c0

def z148 : W := mkw 0x501003a400020060 0x280801d200010030 0x0000030000000060 0x0000018000000030

def z149 : W := mkw 0x14100536a8000000 0x8a08029b54000000 0x0000003f00000000 0x0000001f80000000

def z150 : W := mkw 0x51ca02c503e80140 0x28e5016281f400a0 0x008e00c701c00000 0x0047006380e00000

def z151 : W := mkw 0x09e9d00000000000 0x04f4e80000000000 0x4171800000000000 0x20b8c00000000000

def z152 : W := mkw 0x200000480757dbfe 0x1000002403abedff 0x2200000003ffffff 0x9100000001ffffff

def z153 : W := mkw 0x71db43ed53fb41e4 0x38eda1f6a9fda0f2 0xf5ff83ff63ff81e6 0xfaffc1ffb1ffc0f3

def z154 : W := mkw 0x0dedfc1288000000 0x06f6fe0944000000 0xddfffcff9c000000 0x6efffe7fce000000

def z155 : W := mkw 0x5010012d001200a0 0x2808009680090050 0x0000003f00000000 0x0000001f80000000

def z156 : W := mkw 0x21b1d3a07307c866 0x10d8e9d03983e433 0x41718300620f8066 0xa0b8c1803107c033

def z157 : W := mkw 0x59fbd3ed73fa01e0 0xacfde9f6b9fd00f0 0xf5ff83ff63fe01e0 0x7affc1ffb1ff00f0

def z158 : W := mkw 0x57de2fff8ffa37f8 0x2bef17ffc7fd1bfc 0xfffe7fff9ffe7ff9 0x7fff3fffcfff3ffc

def z159 : W := mkw 0x00309538a01202aa 0x00184a9c50090155 0xdd719f38e00001ff 0xeeb8cf9c700000ff

def z160 : W := mkw 0x1c7cbd36a8000000 0x8e3e5e9b54000000 0x107e1c3f00000000 0x083f0e1f80000000

def z161 : W := mkw 0x1dedfe96f8000000 0x8ef6ff4b7c000000 0x088ffcc7fc000000 0x0447fe63fe000000

def z162 : W := mkw 0x0feffc5b8cf03798 0x07f7fe2dc6781bcc 0xfffffcff9df07f99 0x7ffffe7fcef83fcc

def z163 : W := mkw 0x1dfdffb6fb014000 0x8efeffdb7d80a000 0xffffffffffc1f000 0x7fffffffffe0f800

def z164 : W := mkw 0x00209410a0048a0a 0x00104a0850024505 0x0a019c00e0018e1f 0x8500ce007000c70f

def z165 : W := mkw 0x1dfdffb6f8048a0a 0x8efeffdb7c024505 0xdffffffffc018e1f 0xeffffffffe00c70f

def z166 : W := mkw 0x57da07ff8ffa13f8 0x2bed03ffc7fd09fc 0xf5fe03ff9ffe01f9 0x7aff01ffcfff00fc

def z167 : W := mkw 0x0020900000048800 0x0010480000024400 0xff719f00e23f8fff 0xffb8cf80711fc7ff

def z168 : W := mkw 0x00309538a0100288 0x00184a9c50080144 0xff719f38e0300f99 0x7fb8cf9c701807cc

def z169 : W := mkw 0x218342c957f151d4 0x10c1a164abf8a8ea 0xff8fe3fffff1f1ff 0xffc7f1fffff8f8ff

def z170 : W := mkw 0x503097fda0568bea 0x28184bfed02b45f5 0xff719fffe23f8fff 0xffb8cffff11fc7ff

def z171 : W := mkw 0x505a03ed00fa01e0 0x282d01f6807d00f0 0x147e03ff003e01e0 0x0a3f01ff801f00f0

def z172 : W := mkw 0x21b1d7f8f757dbfe 0x10d8ebfc7babedff 0xfff1fff8ffffffff 0xfff8fffc7fffffff

def z173 : W := mkw 0x51fa97fda3fe8bea 0x28fd4bfed1ff45f5 0xffff9fffe3ff8fff 0xffffcffff1ffc7ff

def z174 : W := mkw 0x3dfdfff6ff415154 0x9efefffb7fa0a8aa 0xffffffffffc1f1ff 0xffffffffffe0f8ff

def z175 : W := mkw 0x8002000803bfeeaa 0x4001000401dff755 0x2200000003ffffff 0x9100000001ffffff

def z176 : W := mkw 0x53da03ed07fa37f8 0x29ed01f683fd1bfc 0xf7fe03ff03fe7ff9 0x7bff01ff81ff3ffc

def z177 : W := mkw 0x06042c1288002608 0x0302160944001304 0x00001c0000000e00 0x00000e0000000700

def z178 : W := mkw 0x159147b6f8000000 0x8ac8a3db7c000000 0xcd81e3fffc000000 0x66c0f1fffe000000

def z179 : W := mkw 0x00000410a000020a 0x0000020850000105 0x00000000e000001f 0x800000007000000f

def z180 : W := mkw 0x5dfffff7fbe80140 0xaefffffbfdf400a0 0xddfffffffdc00000 0x6efffffffee00000

def z181 : W := mkw 0x8feffc1b8bbdee88 0x47f7fe0dc5def744 0xfbfffc3f03fffe00 0x7dfffe1f81ffff00

def z182 : W := mkw 0x89eeb80003acac00 0x44f75c0001d65600 0xf1fe1c0003fe0e00 0x78ff0e0001ff0700

def z183 : W := mkw 0x00309578a4569bba 0x00184abc522b4ddd 0xfff1fff8ffffffff 0xfff8fffc7fffffff

def z184 : W := mkw 0x00309128001688a0 0x00184894000b4450 0xff719f38023f8fe0 0x7fb8cf9c011fc7f0

def z185 : W := mkw 0x51ca02cd03f801c0 0x28e5016681fc00e0 0xb48e00ff01f00180 0x5a47007f80f800c0

def z186 : W := mkw 0x89fffd30a3adec00 0x44fffe9851d6f600 0xffffff38e3fffe00 0x7fffff9c71ffff00

def z187 : W := mkw 0x51db43ed53fa01e0 0x28eda1f6a9fd00f0 0xfdffe3fffffe01e0 0x7efff1ffffff00f0

def z188 : W := mkw 0x0020900800168aaa 0x00104804000b4555 0xfb719c00023f8fff 0xfdb8ce00011fc7ff

def z189 : W := mkw 0x80329538a3bfeeaa 0x40194a9c51dff755 0xff719f38e3ffffff 0xffb8cf9c71ffffff

def z190 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0x048e60ff9dc07199 0x0247307fcee038cc

def z191 : W := mkw 0x0004280000000000 0x0002140000000000 0x988e7c0000000000 0x4c473e0000000000

def z192 : W := mkw 0x1c7cbd36a8000000 0x8e3e5e9b54000000 0x9cfe7cff9c000000 0x4e7f3e7fce000000

def z193 : W := mkw 0x89effa8053adec00 0x44f7fd4029d6f600 0xffffffc0fffffe00 0x7fffffe07fffff00

def z194 : W := mkw 0x71da03ed07fb51f4 0x38ed01f683fda8fa 0xf7fe03ff03fff1ff 0xfbff01ff81fff8ff

def z195 : W := mkw 0x0000000000068822 0x0000000000034411 0x00000000020f8066 0x800000000107c033

def z196 : W := mkw 0x51fa93ed03fe89e0 0x28fd49f681ff44f0 0xffff9fff03ff8fe0 0x7fffcfff81ffc7f0

def z197 : W := mkw 0x9ffffffffffdff98 0xcffffffffffeffcc 0xffffffffffffff99 0x7fffffffffffffcc

def z198 : W := mkw 0x0c25fc12f8000000 0x8612fe097c000000 0x9c8ffcfffc000000 0x4e47fe7ffe000000

def z199 : W := mkw 0x00000008001200a0 0x0000000400090050 0x20000000023e01e0 0x10000000011f00f0

def z200 : W := mkw 0x01a1d0000305c800 0x00d0e8000182e400 0xfbf1fc0003fffe00 0x7df8fe0001ffff00

def z201 : W := mkw 0x20309578a757dbfe 0x10184abc53abedff 0xff719f38e3ffffff 0xffb8cf9c71ffffff

def z202 : W := mkw 0x203097f8f4569bfe 0x10184bfc7a2b4dff 0xff719ff8fe3f8fff 0xffb8cffc7f1fc7ff

def z203 : W := mkw 0x0181428050000000 0x00c0a14028000000 0xef81e3c0fe0181ff 0xf7c0f1e07f00c0ff

def z204 : W := mkw 0x0000041080000000 0x0000020840000000 0x9c001c3880000000 0x4e000e1c40000000

def z205 : W := mkw 0x0000000000048800 0x0000000000024400 0x22000000023f8e00 0x11000000011fc700

def z206 : W := mkw 0x1ddd6fb6f8000000 0x8eeeb7db7c000000 0x048e63fffc000000 0x024731fffe000000

def z207 : W := mkw 0x77df6fffdffb77fc 0x3befb7ffeffdbbfe 0xffffffffffffffff 0xffffffffffffffff

def z208 : W := mkw 0x507a953da0be8aaa 0x283d4a9ed05f4555 0x107e1c3f003e0e00 0x083f0e1f801f0700

def z209 : W := mkw 0x02329579a4f6bfba 0x01194abcd27b5fdd 0xff719f38e3ffffff 0xffb8cf9c71ffffff

def z210 : W := mkw 0x00100538a0168aaa 0x0008029c500b4555 0x26000338e23f8fff 0x9300019c711fc7ff

def z211 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0x10fe00ff01fe0000 0x087f007f80ff0000

def z212 : W := mkw 0x0434bd3aa8168aaa 0x021a5e9d540b4555 0xfffffffffe3f8fff 0xffffffffff1fc7ff

def z213 : W := mkw 0x04042c1288000000 0x0202160944000000 0x100e1c3f00000000 0x08070e1f80000000

def z214 : W := mkw 0x1dfdffbef81202aa 0x8efeffdf7c090155 0xddfffffffc0001ff 0xeefffffffe0000ff

def z215 : W := mkw 0x89fff92023afec22 0x44fffc9011d7f611 0xfbffff0063fffe66 0xfdffff8031ffff33

def z216 : W := mkw 0x80000000030dc800 0x400000000186e400 0x00000000020f8000 0x000000000107c000

def z217 : W := mkw 0x89edf800030dec00 0x44f6fc000186f600 0x4b71fc00020ffe00 0x25b8fe000107ff00

def z218 : W := mkw 0x2001404057415154 0x1000a0202ba0a8aa 0x2a01e000ffc1f1ff 0x9500f0007fe0f8ff

def z219 : W := mkw 0x1c7dfd36f8000000 0x8e3efe9b7c000000 0x187ffc3ffc000000 0x0c3ffe1ffe000000

def z220 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0xae8060c09dc07199 0x574030604ee038cc

def z221 : W := mkw 0x0821d00070000000 0x8410e80038000000 0x0001800060000000 0x0000c00030000000

def z222 : W := mkw 0x8827f80003adec00 0x4413fc0001d6f600 0x2a01fc0003fffe00 0x1500fe0001ffff00

def z223 : W := mkw 0x1c7cbd3ea8168aaa 0x8e3e5e9f540b4555 0x107e1c3f003e0e00 0x083f0e1f801f0700

def z224 : W := mkw 0x99fffba403adec00 0x4cfffdd201d6f600 0xffffffff03fffe00 0x7fffffff81ffff00

def z225 : W := mkw 0x0030912020068822 0x0018489010034411 0x00700000000e0000 0x0038000000070000

def z226 : W := mkw 0x71d943e4574b5174 0x38eca1f22ba5a8ba 0xeff1e3c0ffcff1ff 0xf7f8f1e07fe7f8ff

def z227 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0x1a719c38e03f8e1f 0x8d38ce1c701fc70f

def z228 : W := mkw 0x51db43ed03fb41e0 0x28eda1f681fda0f0 0xffffe3ff03fff1e0 0x7ffff1ff81fff8f0

def z229 : W := mkw 0x0000041080000208 0x0000020840000104 0x0a001c0080000e19 0x05000e004000070c

def z230 : W := mkw 0x0000000000000000 0x0000000000000000 0x04000300e00001ff 0x82000180700000ff

def z231 : W := mkw 0x5dfebfffabfa01e0 0xaeff5fffd5fd00f0 0xf5fe1fff03fe01e0 0x7aff0fff81ff00f0

def z232 : W := mkw 0x0e27fc5bfcf03798 0x8713fe2dfe781bcc 0xbe8ffcfffdf07f99 0x5f47fe7ffef83fcc

def z233 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0x320e1c3f01f07f99 0x19070e1f80f83fcc

def z234 : W := mkw 0x01ca02c003e80140 0x00e5016001f400a0 0xf5fe03c003fe01e0 0x7aff01e001ff00f0

def z235 : W := mkw 0x0010012000020020 0x0008009000010010 0x41700300020e0060 0x20b8018001070030

def z236 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0x108e7cff1df07e00 0x08473e7f8ef83f00

def z237 : W := mkw 0x0606284b0cf03590 0x0303142586781ac8 0xb48e60ff1df07180 0x5a47307f8ef838c0

def z238 : W := mkw 0x5dfdfffff85201e0 0xaefefffffc2900f0 0xddfffffffc0001e0 0x6efffffffe0000f0

def z239 : W := mkw 0x0000000000000000 0x0000000000000000 0xae00000080000199 0x57000000400000cc

def z240 : W := mkw 0x11da03a403a80000 0x08ed01d201d40000 0xf5fe03ff03fe0000 0x7aff01ff81ff0000

def z241 : W := mkw 0x8feff8430fedfd10 0x47f7fc2187f6fe88 0xfbfffcc71ffffe00 0x7dfffe638fffff00

def z242 : W := mkw 0x0000000000000000 0x0000000000000000 0x22000000020181ff 0x910000000100c0ff

def z243 : W := mkw 0x018002c003400140 0x00c0016001a000a0 0xef8183c0e3c181ff 0xf7c0c1e071e0c0ff

def z244 : W := mkw 0x40000000030a0060 0x2000000001850030 0x00000000020e0060 0x0000000001070030

def z245 : W := mkw 0x561007ff8c5213f8 0x2b0803ffc62909fc 0x040003ff9c0001f9 0x020001ffce0000fc

def z246 : W := mkw 0x0600045b8c501398 0x0300022dc62809cc 0x040000ff9c000199 0x0200007fce0000cc

def z247 : W := mkw 0x2181428054015014 0x10c0a1402a00a80a 0xcf81e3c0fc01f01f 0xe7c0f1e07e00f80f

def z248 : W := mkw 0x00100128001200a0 0x0008009400090050 0xff718338e23f81ff 0xffb8c19c711fc0ff

def z249 : W := mkw 0x06062c1b88b02688 0x0303160dc4581344 0xba8e7c3f01f07e00 0x5d473e1f80f83f00

def z250 : W := mkw 0x39f9d3e477415154 0x9cfce9f23ba0a8aa 0xeff1e3c0ffc1f1ff 0xf7f8f1e07fe0f8ff

def z251 : W := mkw 0xc002004903ffede0 0x6001002481fff6f0 0x2200000003ffffe0 0x1100000001fffff0

def z252 : W := mkw 0x0624bc12ac04be1a 0x03125e0956025f0d 0x0a01fc00fc01fe1f 0x8500fe007e00ff0f

def z253 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0x517f9c00023f8e00 0x28bfce00011fc700

def z254 : W := mkw 0x71cb42c557e95154 0x38e5a162abf4a8aa 0x008e60c71dc07000 0x004730638ee03800

def z255 : W := mkw 0x3dfdffb6fc015014 0x9efeffdb7e00a80a 0xdffffffffc01f01f 0xeffffffffe00f80f

def z256 : W := mkw 0x89cf680003a96400 0x44e7b40001d4b200 0xba8e7c0001f07e00 0x5d473e0000f83f00

def z257 : W := mkw 0x06062c5b8cf6bfba 0x0303162dc67b5fdd 0xbe8e7cff9fffffff 0xdf473e7fcfffffff

def z258 : W := mkw 0x14142fb6f8000000 0x8a0a17db7c000000 0x9c8e7ffffc000000 0x4e473ffffe000000

def z259 : W := mkw 0x89e9d000030dc800 0x44f4e8000186e400 0x41718000020f8000 0x20b8c0000107c000

def z260 : W := mkw 0x6002004907fb51f4 0x3001002483fda8fa 0x2200000003fff1ff 0x9100000001fff8ff

def z261 : W := mkw 0x89f9d120230fc822 0x44fce8901187e411 0x41718300620f8066 0xa0b8c1803107c033

def z262 : W := mkw 0x55de2fff8bfa01e0 0x2aef17ffc5fd00f0 0xfdfe7fff9ffe01e0 0x7eff3fffcfff00f0

def z263 : W := mkw 0x1ffdfffffc501398 0x8ffefffffe2809cc 0xddfffffffc000199 0x6efffffffe0000cc

def z264 : W := mkw 0x56162fff8cf237f8 0x2b0b17ffc6791bfc 0xbe8e7fff9df07ff9 0x5f473fffcef83ffc

def z265 : W := mkw 0x0202004904f6bfba 0x01010024827b5fdd 0x2200000003ffffff 0x9100000001ffffff

def z266 : W := mkw 0x0202004104e03510 0x0101002082701a88 0x0000000001c07000 0x0000000000e03800

def z267 : W := mkw 0x0200004904501398 0x01000024822809cc 0x0000000000000199 0x00000000000000cc

def z268 : W := mkw 0x0600041b88100288 0x0300020dc4080144 0x0000003f00000000 0x0000001f80000000

def z269 : W := mkw 0x06042c5b8c501398 0x0302162dc62809cc 0x9c8e7cff9c000199 0x4e473e7fce0000cc

def z270 : W := mkw 0x0006280000a02400 0x0003140000501200 0x008e600001c07000 0x0047300000e03800

def z271 : W := mkw 0x0da5fe92f8000000 0x86d2ff497c000000 0xcd81ffc0fc000000 0x66c0ffe07e000000

def z272 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0xeb81e0c01fc1f000 0x75c0f0600fe0f800

def z273 : W := mkw 0x51de2bed03fa25e0 0x28ef15f681fd12f0 0xfffe7fff03fe7fe0 0x7fff3fff81ff3ff0

def z274 : W := mkw 0x9dfdffb6fb0dc800 0xcefeffdb7d86e400 0xddfffffffe0f8000 0x6effffffff07c000

def z275 : W := mkw 0x26062c5b8ff177dc 0x1303162dc7f8bbee 0xbe8e7cff9ff1ffff 0xdf473e7fcff8ffff

def z276 : W := mkw 0x89eff80000acac00 0x44f7fc0000565600 0xd9fffc00003e0e00 0x6cfffe00001f0700

def z277 : W := mkw 0x359147f6ff415154 0x9ac8a3fb7fa0a8aa 0xef81e3ffffc1f1ff 0xf7c0f1ffffe0f8ff

def z278 : W := mkw 0x27856ed2df41775c 0x13c2b7696fa0bbae 0xef81ffc0ffc1ffff 0xf7c0ffe07fe0ffff

def z279 : W := mkw 0x11d803e403400140 0x08ec01f201a000a0 0xf5fe03ff03c001e0 0x7aff01ff81e000f0

def z280 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z281 : W := mkw 0x0636bd7bacf03798 0x031b5ebdd6781bcc 0xfffffffffdf07f99 0x7ffffffffef83fcc

def z282 : W := mkw 0x219143e8575351f4 0x10c8a1f42ba9a8fa 0xfff1e3f8fffff1ff 0xfff8f1fc7ffff8ff

def z283 : W := mkw 0x618342c957fb51f4 0x30c1a164abfda8fa 0xef81e3c0fffff1ff 0xf7c0f1e07ffff8ff

def z284 : W := mkw 0x1dfdffbef8100288 0x8efeffdf7c080144 0xfffffffffc300f99 0x7ffffffffe1807cc

def z285 : W := mkw 0x2181428053014044 0x10c0a1402980a022 0xcd81e3c0fe018066 0xe6c0f1e07f00c033

def z286 : W := mkw 0x01b1d538a317caaa 0x00d8ea9c518be555 0xfff1ff38e3ffffff 0xfff8ff9c71ffffff

def z287 : W := mkw 0x018142c003414140 0x00c0a16001a0a0a0 0xef81e3c003c1f1e0 0x77c0f1e001e0f8f0

def z288 : W := mkw 0x1df9d7b6f8000000 0x8efcebdb7c000000 0x457183fffc000000 0x22b8c1fffe000000

def z289 : W := mkw 0x19f9d7bcf0168aaa 0x8cfcebde780b4555 0xff719f38e23f8fff 0xffb8cf9c711fc7ff

def z290 : W := mkw 0x99fffba473adec00 0xccfffdd239d6f600 0xfbffff0063fffe00 0x7dffff8031ffff00

def z291 : W := mkw 0x11d803a400000000 0x08ec01d200000000 0x4170030000000000 0x20b8018000000000

def z292 : W := mkw 0x00309530a0000000 0x00184a9850000000 0xdd719f38e0000000 0x6eb8cf9c70000000

def z293 : W := mkw 0x5ddf6bef5bfa01e0 0xaeefb5f7adfd00f0 0xf5fe63ff1ffe01e0 0x7aff31ff8fff00f0

def z294 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xfffffffffe0181ff 0xffffffffff00c0ff

def z295 : W := mkw 0x15dc2fb688000000 0x0aee17db44000000 0xddfe7fff9c000000 0x6eff3fffce000000

def z296 : W := mkw 0x5dfffffffbfa01e0 0xaefffffffdfd00f0 0xfdfffffffffe01e0 0x7effffffffff00f0

def z297 : W := mkw 0x0202004904f03798 0x0101002482781bcc 0xb68e00ff01f07f99 0x5b47007f80f83fcc

def z298 : W := mkw 0x501203ed03fa01e0 0x280901f681fd00f0 0x240003ff03fe01e0 0x120001ff81ff00f0

def z299 : W := mkw 0x04062c1288a02400 0x0203160944501200 0xbe8e7cff9df07e00 0x5f473e7fcef83f00

def z300 : W := mkw 0x0001400050000000 0x0000a00028000000 0x0801e000fc000000 0x0400f0007e000000

def z301 : W := mkw 0x17de2fff8cf03798 0x0bef17ffc6781bcc 0xfffe7fff9df07f99 0x7fff3fffcef83fcc

def z302 : W := mkw 0x89a5f8000305ec00 0x44d2fc000182f600 0xeb81fc0003c1fe00 0x75c0fe0001e0ff00

def z303 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0x10fe7c0001fe7e00 0x087f3e0000ff3f00

def z304 : W := mkw 0x500002c500400140 0x28000162802000a0 0x000000c700000000 0x0000006380000000

def z305 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0x45718338e20f81ff 0xa2b8c19c7107c0ff

def z306 : W := mkw 0x11f897bca0168aaa 0x08fc4bde500b4555 0xffff9fffe23f8fff 0xffffcffff11fc7ff

def z307 : W := mkw 0xa9cf6ac057e97554 0x54e7b5602bf4baaa 0xef8fe3c0ffc1f1ff 0xf7c7f1e07fe0f8ff

def z308 : W := mkw 0x3ffffffffff177dc 0x9ffffffffff8bbee 0xfffffffffff1ffff 0xfffffffffff8ffff

def z309 : W := mkw 0x09fdfd38a0168aaa 0x04fefe9c500b4555 0xffffff38e23f8fff 0xffffff9c711fc7ff

def z310 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0x0a81e0c0fdc1f01f 0x8540f0607ee0f80f

def z311 : W := mkw 0x89edf800030dc800 0x44f6fc000186e400 0xd9fffc00020f8000 0x6cfffe000107c000

def z312 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0x51719f38623f8e66 0xa8b8cf9c311fc733

def z313 : W := mkw 0x1dffffb6f8a02400 0x8effffdb7c501200 0xfffffffffdf07e00 0x7ffffffffef83f00

def z314 : W := mkw 0x89cf680003adec00 0x44e7b40001d6f600 0x228e600003fffe00 0x1147300001ffff00

def z315 : W := mkw 0x018202c903f001c0 0x00c1016481f800e0 0xf58e03ff03f001e0 0x7ac701ff81f800f0

def z316 : W := mkw 0x04042c1a88100288 0x0202160d44080144 0xbe8e7cff9c300f99 0x5f473e7fce1807cc

def z317 : W := mkw 0x238342c957f177dc 0x11c1a164abf8bbee 0xef81e3c0fff1ffff 0xf7c0f1e07ff8ffff

def z318 : W := mkw 0x3dfdfffeff57dbfe 0x9efeffff7fabedff 0xffffffffffffffff 0xffffffffffffffff

def z319 : W := mkw 0x0626bc5b8cf4bf98 0x03135e2dc67a5fcc 0xfffffcff9fffff99 0x7ffffe7fcfffffcc

def z320 : W := mkw 0xa9effa8053adec44 0x54f7fd4029d6f622 0xfbffff0063fffe66 0xfdffff8031ffff33

def z321 : W := mkw 0xdfffffff8ffffff8 0x6fffffffc7fffffc 0xffffffff9ffffff9 0x7fffffffcffffffc

def z322 : W := mkw 0x00309128201688a2 0x00184894100b4451 0xf5718338623f81e6 0xfab8c19c311fc0f3

def z323 : W := mkw 0x99f9d3a4730dc800 0xccfce9d23986e400 0x41718300620f8000 0x20b8c1803107c000

def z324 : W := mkw 0xa9eff80057adfc14 0x54f7fc002bd6fe0a 0xfbfffc00fffffe1f 0xfdfffe007fffff0f

def z325 : W := mkw 0x51da03ad03ba00e0 0x28ed01d681dd0070 0x517e033f023e0060 0x28bf019f811f0030

def z326 : W := mkw 0x0000041880100288 0x0000020c40080144 0xff019f38e2318fff 0xff80cf9c7118c7ff

def z327 : W := mkw 0x0000000000000000 0x0000000000000000 0x8c8060c09c000000 0x464030604e000000

def z328 : W := mkw 0x086cb80000000000 0x04365c0000000000 0x107e1c0000000000 0x083f0e0000000000

def z329 : W := mkw 0x89effc1883bdee88 0x44f7fe0c41def744 0xfffffc3883ffff99 0x7ffffe1c41ffffcc

def z330 : W := mkw 0x06162d7b8cf237b8 0x030b16bdc6791bdc 0xfffe7fff9ffe7ff9 0x7fff3fffcfff3ffc

def z331 : W := mkw 0xd9df6bed03fb65e0 0x6cefb5f681fdb2f0 0xf5fe63ff03fe71e0 0x7aff31ff81ff38f0

def z332 : W := mkw 0x2000004007415154 0x1000002003a0a8aa 0xae8060c09fc1f1ff 0xd74030604fe0f8ff

def z333 : W := mkw 0x07876c5b8ff17798 0x03c3b62dc7f8bbcc 0xff8ffcff9ff1ff99 0x7fc7fe7fcff8ffcc

def z334 : W := mkw 0xa9cf6ac057e97554 0x54e7b5602bf4baaa 0x008e60c01dc07000 0x004730600ee03800

def z335 : W := mkw 0x21cb42c057e95154 0x10e5a1602bf4a8aa 0xffffe3c0fffff1ff 0xfffff1e07ffff8ff

def z336 : W := mkw 0x3dcd6ac65f415154 0x9ee6b5632fa0a8aa 0xef8fe3c7ffc1f1ff 0xf7c7f1e3ffe0f8ff

def z337 : W := mkw 0x0000004004401110 0x0000002002200888 0x2200000001c07199 0x1100000000e038cc

def z338 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0x517f9f3f60000000 0x28bfcf9fb0000000

def z339 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0x228060c01fc1f1ff 0x914030600fe0f8ff

def z340 : W := mkw 0x06062c1b88b02688 0x0303160dc4581344 0xbe0e1c3f80300f99 0x5f070e1fc01807cc

def z341 : W := mkw 0x3dfdfff6ff415154 0x9efefffb7fa0a8aa 0xddfffffffdc07000 0x6efffffffee03800

def z342 : W := mkw 0x0180028000000000 0x00c0014000000000 0xc58003c000000000 0x62c001e000000000

def z343 : W := mkw 0xd9fff92d03bfeca0 0x6cfffc9681dff650 0xfbfffc3f03fffe00 0x7dfffe1f81ffff00

def z344 : W := mkw 0x887ebd38a0beaeaa 0x443f5e9c505f5755 0xff7f9f38e23f8fff 0xffbfcf9c711fc7ff

def z345 : W := mkw 0x51da07fd83fa03e8 0x28ed03fec1fd01f4 0xfffe1fff83fe0ff9 0x7fff0fffc1ff07fc

def z346 : W := mkw 0x0020900000000000 0x0010480000000000 0xd9719c0000000000 0x6cb8ce0000000000

def z347 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0xff8ffffffff1ffff 0xffc7fffffff8ffff

def z348 : W := mkw 0x1ddd6ba658000000 0x8eeeb5d32c000000 0xd5fe63ff1c000000 0x6aff31ff8e000000

def z349 : W := mkw 0x8e27fc5b8cf5ff98 0x4713fe2dc67affcc 0xbe8ffcff9df1ff99 0x5f47fe7fcef8ffcc

def z350 : W := mkw 0x101003a470000000 0x880801d238000000 0x0000030060000000 0x0000018030000000

def z351 : W := mkw 0x81ca000003adec00 0x40e5000001d6f600 0xf3fe000003fffe00 0x79ff000001ffff00

def z352 : W := mkw 0x8deffc12fbadec00 0xc6f7fe097dd6f600 0xfbfffc00fffffe00 0x7dfffe007fffff00

def z353 : W := mkw 0x00309530a0048a0a 0x00184a9850024505 0xdf719f38e0018e1f 0xefb8cf9c7000c70f

def z354 : W := mkw 0x0002004904f01190 0x00010024827808c8 0xbe8e60ff9df07199 0x5f47307fcef838cc

def z355 : W := mkw 0x89ebd00003adec00 0x44f5e80001d6f600 0x6371800003fffe00 0x31b8c00001ffff00

def z356 : W := mkw 0x00309530a0068822 0x00184a9850034411 0xdd719f38e20f8066 0xeeb8cf9c7107c033

def z357 : W := mkw 0x26056c12dc01761c 0x1302b6096e00bb0e 0x0a01fc00fc01fe1f 0x8500fe007e00ff0f

def z358 : W := mkw 0x51f897bca31e8aea 0x28fc4bde518f4575 0xff719f38e23f8fff 0xffb8cf9c711fc7ff

def z359 : W := mkw 0x8835fd38a017eeaa 0x441afe9c500bf755 0xff71ff38e23fffff 0xffb8ff9c711fffff

def z360 : W := mkw 0x1dfdfba678000000 0x8efefdd33c000000 0x41ffe3c77c000000 0x20fff1e3be000000

def z361 : W := mkw 0x0000045884501398 0x0000022c422809cc 0xbe807cf89df07f99 0x5f403e7c4ef83fcc

def z362 : W := mkw 0x0000000004001010 0x0000000002000808 0x0a0060009c007019 0x050030004e00380c

def z363 : W := mkw 0x2181428053014044 0x10c0a1402980a022 0xeb81e30063c1f066 0xf5c0f18031e0f833

def z364 : W := mkw 0x0c24bc12a8000000 0x86125e0954000000 0x00001c0000000000 0x00000e0000000000

def z365 : W := mkw 0x00309538a01200a0 0x00184a9c50090050 0xfd719f38e23e01e0 0x7eb8cf9c711f00f0

def z366 : W := mkw 0x16162ffffcf03798 0x8b0b17fffe781bcc 0xbe8e7ffffdf07f99 0x5f473ffffef83fcc

def z367 : W := mkw 0x09edfa8050000000 0x04f6fd4028000000 0xddffffc0fc000000 0x6effffe07e000000

def z368 : W := mkw 0x00100530a0000000 0x0008029850000000 0x04000338e0000000 0x0200019c70000000

def z369 : W := mkw 0x060628430ce03510 0x0303142186701a88 0xae8e60c79dc07199 0x57473063cee038cc

def z370 : W := mkw 0xa9e9d280530dc844 0x54f4e9402986e422 0x41718300620f8066 0xa0b8c1803107c033

def z371 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xffff83ffe3ff81ff 0xffffc1fff1ffc0ff

def z372 : W := mkw 0x0006284004e03510 0x0003142002701a88 0xbe8e7cc09df07f99 0x5f473e604ef83fcc

def z373 : W := mkw 0x0602045b8cf01398 0x0301022dc67809cc 0xb48e00ff9df00199 0x5a47007fcef800cc

def z374 : W := mkw 0x9dffffb6fba96400 0xceffffdb7dd4b200 0xddfffffffdc07000 0x6efffffffee03800

def z375 : W := mkw 0x59fffbed03fa01e0 0x2cfffdf681fd00f0 0xfdffffff03fe01e0 0x7effffff81ff00f0

def z376 : W := mkw 0x00209410a0048a0a 0x00104a0850024505 0xfb719c00e23f8e1f 0xfdb8ce00711fc70f

def z377 : W := mkw 0x4012016903fa01e0 0x200900b481fd00f0 0xf570033803fe01e0 0x7ab8019c01ff00f0

def z378 : W := mkw 0x2000004007415154 0x1000002003a0a8aa 0xef018300e3c1f1ff 0xf780c18071e0f8ff

def z379 : W := mkw 0x0626bc5bacf4bf9a 0x03135e2dd67a5fcd 0xbe8ffcfffdf1ff9f 0xdf47fe7ffef8ffcf

def z380 : W := mkw 0x200002c054401154 0x100001602a2008aa 0xef0183c0fe0181ff 0xf780c1e07f00c0ff

def z381 : W := mkw 0xbdfffff6ffedfd54 0xdefffffb7ff6feaa 0xffffffffffffffff 0xffffffffffffffff

def z382 : W := mkw 0x41ca004903fa01e0 0x20e5002481fd00f0 0xf1fe000003fe01e0 0x78ff000001ff00f0

def z383 : W := mkw 0x06042c528c403718 0x0302162946201b8c 0xae807cc09dc07f99 0x57403e604ee03fcc

def z384 : W := mkw 0x51d803ac031a00e0 0x28ec01d6018d0070 0xf5700338023e01e0 0x7ab8019c011f00f0

def z385 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0x6301830063c1f1ff 0xb180c18031e0f8ff

def z386 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0x4971ff00fc000000 0x24b8ff807e000000

def z387 : W := mkw 0x004a000000a80000 0x0025000000540000 0x107e0000003e0000 0x083f0000001f0000

def z388 : W := mkw 0x200142c054415154 0x1000a1602a20a8aa 0x0e01e3c0fc01f1ff 0x8700f1e07e00f8ff

def z389 : W := mkw 0x06162d7bacf237ba 0x030b16bdd6791bdd 0xbe8e7ffffdf07fff 0xdf473ffffef83fff

def z390 : W := mkw 0x00100128001200a0 0x0008009400090050 0x10700038003e0000 0x0838001c001f0000

def z391 : W := mkw 0x9deffa865badec00 0xcef7fd432dd6f600 0xfbfffcc71ffffe00 0x7dfffe638fffff00

def z392 : W := mkw 0x1e7ebd3fa8b02688 0x8f3f5e9fd4581344 0x107e1c3f00300e00 0x083f0e1f80180700

def z393 : W := mkw 0x0825f80000000000 0x0412fc0000000000 0x0801fc0000000000 0x0400fe0000000000

def z394 : W := mkw 0x565e2d7f8cfa37b8 0x2b2f16bfc67d1bdc 0xbefe7cff9dfe7f99 0x5f7f3e7fceff3fcc

def z395 : W := mkw 0x143097bef8168aaa 0x8a184bdf7c0b4555 0xff719ffffe3f8fff 0xffb8cfffff1fc7ff

def z396 : W := mkw 0x8e6ebc5b8cfcbf98 0x47375e2dc67e5fcc 0xbefe7cff9dfe7f99 0x5f7f3e7fceff3fcc

def z397 : W := mkw 0x0c35fd3af8168aaa 0x861afe9d7c0b4555 0xff71ff38fe3f8fff 0xffb8ff9c7f1fc7ff

def z398 : W := mkw 0x0000004004401110 0x0000002002200888 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z399 : W := mkw 0x89eff84007edfd10 0x44f7fc2003f6fe88 0xfffffcc09fffff99 0x7ffffe604fffffcc

def z400 : W := mkw 0x01ce280003a82400 0x00e7140001d41200 0xfbfe7c0003fe7e00 0x7dff3e0001ff3f00

def z401 : W := mkw 0x89effac003eded40 0x44f7fd6001f6f6a0 0xffffffc003ffffe0 0x7fffffe001fffff0

def z402 : W := mkw 0x8006280003adec00 0x4003140001d6f600 0xba8e7c0003fffe00 0x5d473e0001ffff00

def z403 : W := mkw 0x8c25fc12f805ec00 0xc612fe097c02f600 0x0a01fc00fc01fe00 0x0500fe007e00ff00

def z404 : W := mkw 0x719143ed575351f4 0x38c8a1f6aba9a8fa 0xef81e3ffffc1f1ff 0xf7c0f1ffffe0f8ff

def z405 : W := mkw 0x1dedfa8658000000 0x8ef6fd432c000000 0xd9fffcc71c000000 0x6cfffe638e000000

def z406 : W := mkw 0x000002c000400140 0x00000160002000a0 0x040003c0000001e0 0x020001e0000000f0

def z407 : W := mkw 0x505a012d00ba00a0 0x282d0096805d0050 0xf57e033f023e01e0 0x7abf019f811f00f0

def z408 : W := mkw 0x886eb80000acac00 0x44375c0000565600 0xfb7f9c00023f8e00 0x7dbfce00011fc700

def z409 : W := mkw 0x8fcf6c5b8ff97798 0x47e7b62dc7fcbbcc 0xbe8e7cff9df07f99 0x5f473e7fcef83fcc

def z410 : W := mkw 0x0000000800168aaa 0x00000004000b4555 0xef018300e23f8fff 0xf780c180711fc7ff

def z411 : W := mkw 0x01b1d7b0f0000000 0x00d8ebd878000000 0xddf1fff8fc000000 0x6ef8fffc7e000000

def z412 : W := mkw 0x0000004004401110 0x0000002002200888 0x040000c09c000199 0x020000604e0000cc

def z413 : W := mkw 0x7dfffffffffb51f4 0xbefffffffffda8fa 0xfffffffffffff1ff 0xfffffffffffff8ff

def z414 : W := mkw 0x51da03ed07fa11f0 0x28ed01f683fd08f8 0xfffe63ff9ffe71f9 0x7fff31ffcfff38fc

def z415 : W := mkw 0x51d803ed035a01e0 0x28ec01f681ad00f0 0x457003ff020e01e0 0x22b801ff810700f0

def z416 : W := mkw 0x0020900000048800 0x0010480000024400 0x0a019c0000018e00 0x0500ce000000c700

def z417 : W := mkw 0x8825f8000005ec00 0x4412fc000002f600 0xfb71fc00023ffe00 0x7db8fe00011fff00

def z418 : W := mkw 0x11da03ed00f00180 0x08ed01f6807800c0 0xf5fe03ff01f00180 0x7aff01ff80f800c0

def z419 : W := mkw 0xd9fffba403afec60 0x6cfffdd201d7f630 0xfbffff0003fffe60 0x7dffff8001ffff30

def z420 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0x0e019f38e0018fff 0x8700cf9c7000c7ff

def z421 : W := mkw 0x218146d8d75153dc 0x10c0a36c6ba8a9ee 0xff81fff8fff1ffff 0xffc0fffc7ff8ffff

def z422 : W := mkw 0x0006280000a02400 0x0003140000501200 0x100e1c0000300e00 0x08070e0000180700

def z423 : W := mkw 0x8022900003adec00 0x4011480001d6f600 0xfb719c0003fffe00 0x7db8ce0001ffff00

def z424 : W := mkw 0x89e9d000030dc800 0x44f4e8000186e400 0xebf1e00003cff000 0x75f8f00001e7f800

def z425 : W := mkw 0x101003a400000000 0x080801d200000000 0x040003ff00000000 0x020001ff80000000

def z426 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0xcd81e3c0fdc07000 0x66c0f1e07ee03800

def z427 : W := mkw 0x0002045980f00388 0x0001022cc07801c4 0xbe8e1cff81f00f99 0x5f470e7fc0f807cc

def z428 : W := mkw 0x1dfdffbef8168aaa 0x8efeffdf7c0b4555 0xddfffffffc3e0e00 0x6efffffffe1f0700

def z429 : W := mkw 0x0012016900f201a0 0x000900b4807900d0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z430 : W := mkw 0x11d803ac001200a0 0x08ec01d600090050 0xf5fe03ff023e01e0 0x7aff01ff811f00f0

def z431 : W := mkw 0xc9eff84903ffede0 0x64f7fc2481fff6f0 0xfbfffc0003ffffe0 0x7dfffe0001fffff0

def z432 : W := mkw 0x06062c5b88f02788 0x0303162dc47813c4 0xb48e1cff01f00f80 0x5a470e7f80f807c0

def z433 : W := mkw 0x143097b6f8000000 0x8a184bdb7c000000 0xdd719ffffc000000 0x6eb8cffffe000000

def z434 : W := mkw 0x1fcf6ac75ce03510 0x8fe7b563ae701a88 0x008e60c71dc07000 0x004730638ee03800

def z435 : W := mkw 0x701003ed545211f4 0x380801f6aa2908fa 0x040003fffc0001ff 0x820001fffe0000ff

def z436 : W := mkw 0x5dfffffffbfe8bea 0xaefffffffdff45f5 0xffffffffffff8fff 0xffffffffffffc7ff

def z437 : W := mkw 0x0c35fd32f8000000 0x861afe997c000000 0xdd71ff38fc000000 0x6eb8ff9c7e000000

def z438 : W := mkw 0x0181400003014000 0x00c0a0000180a000 0xef81e300e3c1f1ff 0xf7c0f18071e0f8ff

def z439 : W := mkw 0x0030912820168aaa 0x00184894100b4555 0x63718300623f8fff 0xb1b8c180311fc7ff

def z440 : W := mkw 0x00209410a0048a0a 0x00104a0850024505 0xef019f00e2018fff 0xf780cf807100c7ff

def z441 : W := mkw 0x800000000005ec00 0x400000000002f600 0x020000000001fe00 0x010000000000ff00

def z442 : W := mkw 0x26062edbdcf037dc 0x1303176dee781bee 0xbe8e7ffffdf07fff 0xdf473ffffef83fff

def z443 : W := mkw 0x71d943a4530b4064 0x38eca1d22985a032 0x41718300620f8066 0xa0b8c1803107c033

def z444 : W := mkw 0x59f9d3a4730a0060 0xacfce9d239850030 0x41718300620e0060 0x20b8c18031070030

def z445 : W := mkw 0x0636bd3ba8b6aeaa 0x031b5e9dd45b5755 0x107e1c3f003e0e00 0x083f0e1f801f0700

def z446 : W := mkw 0x0026b80000a4ac00 0x00135c0000525600 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z447 : W := mkw 0x1c4c280608000000 0x8e26140304000000 0x000e000700000000 0x0007000380000000

def z448 : W := mkw 0x04042c528c401110 0x0202162946200888 0xbe8e7cff9dc07199 0x5f473e7fcee038cc

def z449 : W := mkw 0x341007f6fc401154 0x9a0803fb7e2008aa 0x040003fffc0001ff 0x820001fffe0000ff

def z450 : W := mkw 0x1dffffb6fba80000 0x8effffdb7dd40000 0xfdfffffffffe0000 0x7effffffffff0000

def z451 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0xe58063c01fc071e0 0x72c031e00fe038f0

def z452 : W := mkw 0x218142c054401154 0x10c0a1602a2008aa 0xcd81e3c0fc0001ff 0xe6c0f1e07e0000ff

def z453 : W := mkw 0x01c8000003080000 0x00e4000001840000 0x41700000020e0000 0x20b8000001070000

def z454 : W := mkw 0x0636bd3ba8b6aeaa 0x031b5e9dd45b5755 0xff7f9f3fe23f8fff 0xffbfcf9ff11fc7ff

def z455 : W := mkw 0x89ebd00003adc800 0x44f5e80001d6e400 0xf1ff800003ff8000 0x78ffc00001ffc000

def z456 : W := mkw 0x3dcd6ac65f415154 0x9ee6b5632fa0a8aa 0x008e60c71dc07000 0x004730638ee03800

def z457 : W := mkw 0x9c7ebd36a8acac00 0xce3f5e9b54565600 0x107e1c3f003e0e00 0x083f0e1f801f0700

def z458 : W := mkw 0xd9f9d3a4030fc860 0x6cfce9d20187e430 0x41718300020f8060 0x20b8c1800107c030

def z459 : W := mkw 0x39f9d3a473014044 0x9cfce9d23980a022 0x4171830062018066 0xa0b8c1803100c033

def z460 : W := mkw 0x04042c1288000000 0x0202160944000000 0x08007c009c000000 0x04003e004e000000

def z461 : W := mkw 0x1ffffff7fce03510 0x8ffffffbfe701a88 0xddfffffffdc07000 0x6efffffffee03800

def z462 : W := mkw 0x06042c1a8c103698 0x0302160d46081b4c 0xbe007c389c307f99 0x5f003e1c4e183fcc

def z463 : W := mkw 0x0000004000400100 0x0000002000200080 0xa48000c001c00180 0x5240006000e000c0

def z464 : W := mkw 0x1dcd6a8658000000 0x8ee6b5432c000000 0xcd8fe3c7fc000000 0x66c7f1e3fe000000

def z465 : W := mkw 0x0004280000002400 0x0002140000001200 0x0a007c0000007e00 0x05003e0000003f00

def z466 : W := mkw 0xd9fffffda3ffefea 0x6cfffffed1fff7f5 0xffffffffe3ffffff 0xfffffffff1ffffff

def z467 : W := mkw 0x505a016d03fa01e0 0x282d00b681fd00f0 0x307e003f03fe01e0 0x183f001f81ff00f0

def z468 : W := mkw 0x0000041880168aaa 0x0000020c400b4555 0xbe001c38823f8fff 0xdf000e1c411fc7ff

def z469 : W := mkw 0x278146dbdf5153dc 0x13c0a36defa8a9ee 0xef81e3ffffc1f1ff 0xf7c0f1ffffe0f8ff

def z470 : W := mkw 0x0020900000048800 0x0010480000024400 0x41718000020f8000 0x20b8c0000107c000

def z471 : W := mkw 0x0010012020020022 0x0008009010010011 0x0000030060000066 0x8000018030000033

def z472 : W := mkw 0x0010012800168aaa 0x00080094000b4555 0xf7700338023f8fff 0xfbb8019c011fc7ff

def z473 : W := mkw 0x57ce2ac70fe83550 0x2be7156387f41aa8 0x008e60c71dc07000 0x004730638ee03800

def z474 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0x450183c0fe0181ff 0xa280c1e07f00c0ff

def z475 : W := mkw 0x0030912020068822 0x0018489010034411 0xfb719f00623f8e66 0xfdb8cf80311fc733

def z476 : W := mkw 0xd9cf6ac503e96540 0x6ce7b56281f4b2a0 0x008e60c701c07000 0x0047306380e03800

def z477 : W := mkw 0x0000028050000000 0x0000014028000000 0x040003c0fc000000 0x020001e07e000000

def z478 : W := mkw 0x31d943e457415154 0x18eca1f22ba0a8aa 0xffffe3ffffc1f1ff 0xfffff1ffffe0f8ff

def z479 : W := mkw 0x218002c057401154 0x10c001602ba008aa 0xe58003c0ffc001ff 0xf2c001e07fe000ff

def z480 : W := mkw 0x2181428053014044 0x10c0a1402980a022 0x0000000000000000 0x0000000000000000

def z481 : W := mkw 0x218002c007415154 0x10c0016003a0a8aa 0xe78003c003c1f1ff 0xf3c001e001e0f8ff

def z482 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0x14701f38e03e0fff 0x8a380f9c701f07ff

def z483 : W := mkw 0x27876edbdff177dc 0x13c3b76deff8bbee 0xbe8e7cff9df07f99 0x5f473e7fcef83fcc

def z484 : W := mkw 0x0630957bac569bba 0x03184abdd62b4ddd 0xff719ffffe3f8fff 0xffb8cfffff1fc7ff

def z485 : W := mkw 0x9dfffd36abadec00 0xcefffe9b55d6f600 0xfbfffc3f03fffe00 0x7dfffe1f81ffff00

def z486 : W := mkw 0xf9fffbed57fffdf4 0x7cfffdf6abfffefa 0xffffffffffffffff 0xffffffffffffffff

def z487 : W := mkw 0x1878912420000000 0x8c3c489210000000 0x0070000000000000 0x0038000000000000

def z488 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0xbe701c38803e0f99 0x5f380e1c401f07cc

def z489 : W := mkw 0xa18342c057edfd54 0x50c1a1602bf6feaa 0xef81e3c0ffffffff 0xf7c0f1e07fffffff

def z490 : W := mkw 0x07ce2c5b8ff83798 0x03e7162dc7fc1bcc 0xfffe7cff9ffe7f99 0x7fff3e7fcfff3fcc

def z491 : W := mkw 0x06042c5b8c503798 0x0302162dc6281bcc 0x0e007cff9c007f99 0x07003e7fce003fcc

def z492 : W := mkw 0x1c35ffb6f8000000 0x8e1affdb7c000000 0x0c01fffffc000000 0x0600fffffe000000

def z493 : W := mkw 0x19f9d7b4f0000000 0x8cfcebda78000000 0xdd719f38e0000000 0x6eb8cf9c70000000

def z494 : W := mkw 0x201007f8f45213fe 0x100803fc7a2909ff 0x040003f8fc0001ff 0x820001fc7e0000ff

def z495 : W := mkw 0x00100538801202a8 0x0008029c40090154 0xff701f38823e0ff9 0x7fb80f9c411f07fc

def z496 : W := mkw 0x218142c85757dbfe 0x10c0a1642babedff 0xef81e3c0ffffffff 0xf7c0f1e07fffffff

def z497 : W := mkw 0x51fa97fda3fe8bea 0x28fd4bfed1ff45f5 0xf5fe1fff03fe0fe0 0x7aff0fff81ff07f0

def z498 : W := mkw 0x018142c053400140 0x00c0a16029a000a0 0xed81e3c0ffc001e0 0x76c0f1e07fe000f0

def z499 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0x0a8ffc0001c1fe00 0x0547fe0000e0ff00

def z500 : W := mkw 0x89f9d538a31fcaaa 0x44fcea9c518fe555 0xff719f38e23f8fff 0xffb8cf9c711fc7ff

def z501 : W := mkw 0x2001400054015014 0x1000a0002a00a80a 0x000060001c007000 0x000030000e003800

def z502 : W := mkw 0x8feffc128fadfe18 0x47f7fe0947d6ff0c 0xfbfffc009ffffe19 0x7dfffe004fffff0c

def z503 : W := mkw 0x5ffffffffffa37f8 0xaffffffffffd1bfc 0xfffffffffffe7ff9 0x7fffffffffff3ffc

def z504 : W := mkw 0x1dfdffbef81200a0 0x8efeffdf7c090050 0xfdfffffffe3e01e0 0x7effffffff1f00f0

def z505 : W := mkw 0x11f897b4a0000000 0x08fc4bda50000000 0xddff9fffe0000000 0x6effcffff0000000

def z506 : W := mkw 0x2021d410f405da1e 0x1010ea087a02ed0f 0x0a01fc00fc01fe1f 0x8500fe007e00ff0f

def z507 : W := mkw 0x09fdfd30a0000000 0x04fefe9850000000 0xddffff38e0000000 0x6effff9c70000000

def z508 : W := mkw 0x09eff80003a80000 0x04f7fc0001d40000 0xf9fffc0003fe0000 0x7cfffe0001ff0000

def z509 : W := mkw 0x19f9d3a470000000 0x8cfce9d238000000 0xcdf1e3c0fc000000 0x66f8f1e07e000000

def z510 : W := mkw 0x89edf8000005ec00 0x44f6fc000002f600 0xdbfffc000001fe00 0x6dfffe000000ff00

def z511 : W := mkw 0x89cf680003a96400 0x44e7b40001d4b200 0xeb8fe00003c1f000 0x75c7f00001e0f800

def z512 : W := mkw 0x219147f8f75353fe 0x10c8a3fc7ba9a9ff 0xef81e3f8ffc1f1ff 0xf7c0f1fc7fe0f8ff

def z513 : W := mkw 0x4202004907fa37f8 0x2101002483fd1bfc 0x2200000003fe7ff9 0x1100000001ff3ffc

def z514 : W := mkw 0x8821d0000005c800 0x4410e8000002e400 0x0001800000018000 0x0000c0000000c000

def z515 : W := mkw 0x1ffdffb6fc003618 0x8ffeffdb7e001b0c 0xdffffffffc007e19 0x6ffffffffe003f0c

def z516 : W := mkw 0x501203ed00f201e0 0x280901f6807900f0 0xb48e03ff01f001e0 0x5a4701ff80f800f0

def z517 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0x4181e3c07fc1f066 0xa0c0f1e03fe0f833

def z518 : W := mkw 0x89eff80803bfeeaa 0x44f7fc0401dff755 0xfbfffc0003ffffff 0xfdfffe0001ffffff

def z519 : W := mkw 0x00062c1880b02688 0x0003160c40581344 0xbe8e7c3881f07f99 0x5f473e1c40f83fcc

def z520 : W := mkw 0x09eff80000a02400 0x04f7fc0000501200 0xfbfffc0001f07e00 0x7dfffe0000f83f00

def z521 : W := mkw 0x40329579a3fe8bea 0x20194abcd1ff45f5 0xff719f38e3ff8fff 0xffb8cf9c71ffc7ff

def z522 : W := mkw 0x00309530a0048800 0x00184a9850024400 0xff719f38e23f8e00 0x7fb8cf9c711fc700

def z523 : W := mkw 0x3dfdfff6fc401154 0x9efefffb7e2008aa 0xddfffffffc0001ff 0xeefffffffe0000ff

def z524 : W := mkw 0x01da012803ba00a0 0x00ed009401dd0050 0xf5fe033803fe01e0 0x7aff019c01ff00f0

def z525 : W := mkw 0x0002000000a00000 0x0001000000500000 0xb08e000001f00000 0x5847000000f80000

def z526 : W := mkw 0x71da03ed57fa11f4 0x38ed01f6abfd08fa 0xf5fe03fffffe01ff 0xfaff01ffffff00ff

def z527 : W := mkw 0x0020900020048802 0x0010480010024401 0x0001800060018006 0x8000c0003000c003

def z528 : W := mkw 0x0000000000000000 0x0000000000000000 0xcd018300e0000000 0x6680c18070000000

def z529 : W := mkw 0xa9fffff8f7fffffe 0x54fffffc7bffffff 0xfffffff8ffffffff 0xfffffffc7fffffff

def z530 : W := mkw 0x01c8000000000000 0x00e4000000000000 0xd1fe000000000000 0x68ff000000000000

def z531 : W := mkw 0x40000049005201e0 0x20000024802900f0 0x00000000000001e0 0x00000000000000f0

def z532 : W := mkw 0x0606280308a02400 0x0303140184501200 0x000e000700000000 0x0007000380000000

def z533 : W := mkw 0x0000000000000000 0x0000000000000000 0x4101830062018066 0xa080c1803100c033

def z534 : W := mkw 0x06042c128c003618 0x0302160946001b0c 0x9e8e7cff9c007e19 0x4f473e7fce003f0c

def z535 : W := mkw 0x0000000003014000 0x000000000180a000 0x2200000003c1f000 0x1100000001e0f800

def z536 : W := mkw 0x2001404054415114 0x1000a0202a20a88a 0xae81e0c0fdc1f19f 0xd740f0607ee0f8cf

def z537 : W := mkw 0x51fa93ed23fe89e2 0x28fd49f691ff44f1 0xf5ff83ff63ff81e6 0xfaffc1ffb1ffc0f3

def z538 : W := mkw 0x0000000000000000 0x0000000000000000 0xeb01800002018000 0x7580c0000100c000

def z539 : W := mkw 0x89fff92803bfeca0 0x44fffc9401dff650 0xffffff3803ffffe0 0x7fffff9c01fffff0

def z540 : W := mkw 0x1fffffbff8b02688 0x8fffffdffc581344 0xddfffffffc300e00 0x6efffffffe180700

def z541 : W := mkw 0x018002c007401150 0x00c0016003a008a8 0xef8063c09fc071f9 0x77c031e04fe038fc

def z542 : W := mkw 0x200002c054401154 0x100001602a2008aa 0xae8063c0fdc071ff 0xd74031e07ee038ff

def z543 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0x2a007c009df07f99 0x15003e004ef83fcc

def z544 : W := mkw 0x019003e8035201e0 0x00c801f401a900f0 0xf5f003f803fe01e0 0x7af801fc01ff00f0

def z545 : W := mkw 0x3dfdffb6fb014044 0x9efeffdb7d80a022 0xddfffffffe018066 0xeeffffffff00c033

def z546 : W := mkw 0x2000000004015014 0x100000000200a80a 0x020000000001f01f 0x810000000000f80f

def z547 : W := mkw 0x1dfdfd36a8000000 0x8efefe9b54000000 0xd9fffc3f00000000 0x6cfffe1f80000000

def z548 : W := mkw 0x00100538a01202aa 0x0008029c50090155 0xef018338e20181ff 0xf780c19c7100c0ff

def z549 : W := mkw 0x1ffffffffcf6bfba 0x8ffffffffe7b5fdd 0xffffffffffffffff 0xffffffffffffffff

def z550 : W := mkw 0x89e9d000030dc800 0x44f4e8000186e400 0xfb719c00023f8e00 0x7db8ce00011fc700

def z551 : W := mkw 0x2da5fed2ff415154 0x96d2ff697fa0a8aa 0xef81ffc0ffc1f1ff 0xf7c0ffe07fe0f8ff

def z552 : W := mkw 0x4002000900ba00a0 0x20010004805d0050 0x00000000003e0000 0x00000000001f0000

def z553 : W := mkw 0x0000041880100288 0x0000020c40080144 0x0400003880000199 0x0200001c400000cc

def z554 : W := mkw 0x141007bef81202aa 0x8a0803df7c090155 0x040003fffc0001ff 0x820001fffe0000ff

def z555 : W := mkw 0x09edf80000048800 0x04f6fc0000024400 0xfbfffc00023f8e00 0x7dfffe00011fc700

def z556 : W := mkw 0x218142c053414144 0x10c0a16029a0a0a2 0xe58183c063c181e6 0xf2c0c1e031e0c0f3

def z557 : W := mkw 0x00309530a0000000 0x00184a9850000000 0xff719f38e20181ff 0xffb8cf9c7100c0ff

def z558 : W := mkw 0x0030912020000000 0x0018489010000000 0x4171830060000000 0x20b8c18030000000

def z559 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xffffff00e3ffffff 0xffffff8071ffffff

def z560 : W := mkw 0x19fdfba470000000 0x8cfefdd238000000 0xd9ffff0060000000 0x6cffff8030000000

def z561 : W := mkw 0x0000041880100288 0x0000020c40080144 0x10001c3800300e00 0x08000e1c00180700

def z562 : W := mkw 0x018142c054401110 0x00c0a1602a200888 0xef81e3c0fdc07199 0x77c0f1e07ee038cc

def z563 : W := mkw 0x0002000003a80000 0x0001000001d40000 0x2000000003fe0000 0x1000000001ff0000

def z564 : W := mkw 0x884e280000a82400 0x4427140000541200 0x000e000000000000 0x0007000000000000

def z565 : W := mkw 0xd9effac503eded40 0x6cf7fd6281f6f6a0 0xfbfffcc703fffe00 0x7dfffe6381ffff00

def z566 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0xf5701f38023e0fe0 0x7ab80f9c011f07f0

def z567 : W := mkw 0x565e2d3f88ba26a8 0x2b2f169fc45d1354 0x107e1c3f003e0e00 0x083f0e1f801f0700

def z568 : W := mkw 0x0634bd3aac16beba 0x031a5e9d560b5f5d 0xff71ff38fe3fffff 0xffb8ff9c7f1fffff

def z569 : W := mkw 0xa9a5fac05745fd54 0x54d2fd602ba2feaa 0xef81ffc0ffc1ffff 0xf7c0ffe07fe0ffff

def z570 : W := mkw 0x0000000800100080 0x0000000400080040 0xb400003800300180 0x5a00001c001800c0

def z571 : W := mkw 0x19f9d3a470068822 0x8cfce9d238034411 0x41718300620f8066 0xa0b8c1803107c033

def z572 : W := mkw 0x0000000000000000 0x0000000000000000 0xaa80600001c07000 0x5540300000e03800

def z573 : W := mkw 0x8805680000016400 0x4402b4000000b200 0x0000600000007000 0x0000300000003800

def z574 : W := mkw 0x200002c057415154 0x100001602ba0a8aa 0x260003c0ffc1f1ff 0x930001e07fe0f8ff

def z575 : W := mkw 0x2000000003014044 0x100000000180a022 0x0000000002018066 0x800000000100c033

def z576 : W := mkw 0x0181404007415110 0x00c0a02003a0a888 0xef81e0c09fc1f199 0x77c0f0604fe0f8cc

def z577 : W := mkw 0x504a000500a80000 0x2825000280540000 0x000e000700000000 0x0007000380000000

def z578 : W := mkw 0x0181428050000000 0x00c0a14028000000 0x008060c01c000000 0x004030600e000000

def z579 : W := mkw 0x00209418a0168aaa 0x00104a0c500b4555 0x2a019c00e23f8fff 0x9500ce00711fc7ff

def z580 : W := mkw 0x418202c903fa01e0 0x20c1016481fd00f0 0xe58003c003fe01e0 0x72c001e001ff00f0

def z581 : W := mkw 0x5c7ebd3fa8ba00a0 0xae3f5e9fd45d0050 0x107e1c3f003e0000 0x083f0e1f801f0000

def z582 : W := mkw 0xa825f8005405fc14 0x5412fc002a02fe0a 0x0a01fc00fc01fe1f 0x8500fe007e00ff0f

def z583 : W := mkw 0xa9e9d2c0574dd954 0x54f4e9602ba6ecaa 0xeff1e3c0ffcff1ff 0xf7f8f1e07fe7f8ff

def z584 : W := mkw 0x0602045b8cf03798 0x0301022dc6781bcc 0x260000ff9df07f99 0x1300007fcef83fcc

def z585 : W := mkw 0x06062c128ca03618 0x0303160946501b0c 0xba8e7c009df07e19 0x5d473e004ef83f0c

def z586 : W := mkw 0x8002000003a96400 0x4001000001d4b200 0x0000000001c07000 0x0000000000e03800

def z587 : W := mkw 0x8183400003adec00 0x40c1a00001d6f600 0xeb81e00003fffe00 0x75c0f00001ffff00

def z588 : W := mkw 0x01ca000003a80000 0x00e5000001d40000 0x008e000001c00000 0x0047000000e00000

def z589 : W := mkw 0x4002004903fa01e0 0x2001002481fd00f0 0xb48e00ff03fe01e0 0x5a47007f81ff00f0

def z590 : W := mkw 0x06062c1b8cb03698 0x0303160dc6581b4c 0x1a0e7c3f9c307e19 0x0d073e1fce183f0c

def z591 : W := mkw 0x0202004904f03798 0x0101002482781bcc 0xae8060c09df07f99 0x574030604ef83fcc

def z592 : W := mkw 0x0010012000000000 0x0008009000000000 0xd570033800000000 0x6ab8019c00000000

def z593 : W := mkw 0x0606284b0cf03798 0x0303142586781bcc 0x228e60c71df07f99 0x114730638ef83fcc

def z594 : W := mkw 0x0636bd7bacf6bfba 0x031b5ebdd67b5fdd 0xbefe7cff9dfe7f99 0x5f7f3e7fceff3fcc

def z595 : W := mkw 0x5dffffbff8ba00a0 0xaeffffdffc5d0050 0xddfffffffc3e0000 0x6efffffffe1f0000

def z596 : W := mkw 0x00309530a0068a2a 0x00184a9850034515 0x4b719f00e20f8e7f 0xa5b8cf807107c73f

def z597 : W := mkw 0x0181428053014000 0x00c0a1402980a000 0xef81e3c0ffc1f000 0x77c0f1e07fe0f800

def z598 : W := mkw 0x0000000000000000 0x0000000000000000 0x0a018000e001801f 0x8500c0007000c00f

def z599 : W := mkw 0x51ca02c503e80140 0x28e5016281f400a0 0xe58e03c703c001e0 0x72c701e381e000f0

def z600 : W := mkw 0x0002004100e00100 0x0001002080700080 0x008e00c701c00000 0x0047006380e00000

def z601 : W := mkw 0x018002c003400140 0x00c0016001a000a0 0x008000c001c00000 0x0040006000e00000

def z602 : W := mkw 0x00100538a01202aa 0x0008029c50090155 0xf5700338e23e01ff 0xfab8019c711f00ff

def z603 : W := mkw 0x4002004903fe8bea 0x2001002481ff45f5 0x2200000003ff8fff 0x9100000001ffc7ff

def z604 : W := mkw 0x27876ac35fe17554 0x13c3b561aff0baaa 0x008e60c71dc07000 0x004730638ee03800

def z605 : W := mkw 0x260006dbdc5013dc 0x1300036dee2809ee 0x040003fffc0001ff 0x820001fffe0000ff

def z606 : W := mkw 0x0030912020068822 0x0018489010034411 0xef718300e20f81ff 0xf7b8c1807107c0ff

def z607 : W := mkw 0x8202004907fdff98 0x4101002483feffcc 0x2200000003ffff99 0x1100000001ffffcc

def z608 : W := mkw 0x51d803ed005201e0 0x28ec01f6802900f0 0xd5fe03ff000001e0 0x6aff01ff800000f0

def z609 : W := mkw 0x06062c538ce03718 0x03031629c6701b8c 0x0a8e7cc79dc07e19 0x05473e63cee03f0c

def z610 : W := mkw 0x88689000000c8800 0x4434480000064400 0x00700000000e0000 0x0038000000070000

def z611 : W := mkw 0x21876ac057e17554 0x10c3b5602bf0baaa 0xff8fffc0fff1ffff 0xffc7ffe07ff8ffff

def z612 : W := mkw 0x2c25fc12fc015014 0x9612fe097e00a80a 0x0a01fc00fc01f01f 0x8500fe007e00f80f

def z613 : W := mkw 0x0000000800168aaa 0x00000004000b4555 0x00000000003e0e00 0x00000000001f0700

def z614 : W := mkw 0x07862edb8ff037d8 0x03c3176dc7f81bec 0xff8e7fff9ff07ff9 0x7fc73fffcff83ffc

def z615 : W := mkw 0x161007fffc501398 0x8b0803fffe2809cc 0x040003fffc000199 0x020001fffe0000cc

def z616 : W := mkw 0xddfffffffbffede0 0xeefffffffdfff6f0 0xffffffffffffffe0 0x7ffffffffffffff0

def z617 : W := mkw 0x2031d538f417dabe 0x1018ea9c7a0bed5f 0xff71ff38fe3fffff 0xffb8ff9c7f1fffff

def z618 : W := mkw 0xa9effac057edfd54 0x54f7fd602bf6feaa 0xfbfffcc01ffffe00 0x7dfffe600fffff00

def z619 : W := mkw 0x51da03a403aa0060 0x28ed01d201d50030 0xf1fe030003fe0060 0x78ff018001ff0030

def z620 : W := mkw 0x1c7cbd3ea8168aaa 0x8e3e5e9f540b4555 0xff7f9f3fe23f8fff 0xffbfcf9ff11fc7ff

def z621 : W := mkw 0x0006284900f02580 0x00031424807812c0 0xbe8e7cff01f07f80 0x5f473e7f80f83fc0

def z622 : W := mkw 0x19f9d3a470000000 0x8cfce9d238000000 0xd5ff83ff60000000 0x6affc1ffb0000000

def z623 : W := mkw 0x09edf80003014000 0x04f6fc000180a000 0xfbfffc0003c1f000 0x7dfffe0001e0f800

def z624 : W := mkw 0x4002004103e80140 0x2001002081f400a0 0x0000000001c00000 0x0000000000e00000

def z625 : W := mkw 0x1400028658000000 0x8a0001432c000000 0x000000c71c000000 0x000000638e000000

def z626 : W := mkw 0x0020900000048800 0x0010480000024400 0x10701c00003e0e00 0x08380e00001f0700

def z627 : W := mkw 0x89effc10a3adee0a 0x44f7fe0851d6f705 0xfbfffc00e3fffe1f 0xfdfffe0071ffff0f

def z628 : W := mkw 0x0c05680258000000 0x8602b4012c000000 0x000060001c000000 0x000030000e000000

def z629 : W := mkw 0x51da012d03ba00a0 0x28ed009681dd0050 0xf1fe003f03fe0000 0x78ff001f81ff0000

def z630 : W := mkw 0x51c8028403080040 0x28e4014201840020 0x0000000000000000 0x0000000000000000

def z631 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0x048063c0fdc071ff 0x824031e07ee038ff

def z632 : W := mkw 0x0600045b8c501398 0x0300022dc62809cc 0xbe001cff9c300f99 0x5f000e7fce1807cc

def z633 : W := mkw 0xd9fbd3ed03ffc9e0 0x6cfde9f681ffe4f0 0xf5ff83ff03ff81e0 0x7affc1ff81ffc0f0

def z634 : W := mkw 0x060428020c003410 0x0302140106001a08 0x000060001c007000 0x000030000e003800

def z635 : W := mkw 0x89fffd38a3bfeeaa 0x44fffe9c51dff755 0xfbfffc3803fffe00 0x7dfffe1c01ffff00

def z636 : W := mkw 0x8002000000acac00 0x4001000000565600 0x00000000003e0e00 0x00000000001f0700

def z637 : W := mkw 0x5dcf6ac75be80140 0xaee7b563adf400a0 0x008e60c71dc00000 0x004730638ee00000

def z638 : W := mkw 0x57ce2edf8ff837d8 0x2be7176fc7fc1bec 0xbe8e7cff9df07f99 0x5f473e7fcef83fcc

def z639 : W := mkw 0x501003ed005201e0 0x280801f6802900f0 0xf57003ff023e01e0 0x7ab801ff811f00f0

def z640 : W := mkw 0x1dfdfff6fc401110 0x8efefffb7e200888 0xfffffffffdc07199 0x7ffffffffee038cc

def z641 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0x32701c38023f8fff 0x99380e1c011fc7ff

def z642 : W := mkw 0x00100128001200a0 0x0008009400090050 0x04000338000001e0 0x0200019c000000f0

def z643 : W := mkw 0x01ca004903f80180 0x00e5002481fc00c0 0xf5fe00ff03fe0180 0x7aff007f81ff00c0

def z644 : W := mkw 0x71cb42c557e95154 0x38e5a162abf4a8aa 0xef8fe3c7ffc1f1ff 0xf7c7f1e3ffe0f8ff

def z645 : W := mkw 0x060628430ce03510 0x0303142186701a88 0xba8e7cc71df07e00 0x5d473e638ef83f00

def z646 : W := mkw 0x51da03e503ea0160 0x28ed01f281f500b0 0x41fe03c703ce0060 0x20ff01e381e70030

def z647 : W := mkw 0x00000008001202aa 0x0000000400090155 0x00000000000001ff 0x80000000000000ff

def z648 : W := mkw 0x89cf680003a96400 0x44e7b40001d4b200 0xf1fe600003fe7000 0x78ff300001ff3800

def z649 : W := mkw 0x21b1d7b8f317caee 0x10d8ebdc798be577 0xff719f38e23f8fff 0xffb8cf9c711fc7ff

def z650 : W := mkw 0xd9febbed03feade0 0x6cff5df681ff56f0 0xf5fe1fff03fe0fe0 0x7aff0fff81ff07f0

def z651 : W := mkw 0x07876edbdcf03798 0x03c3b76dee781bcc 0xff8ffffffdf07f99 0x7fc7fffffef83fcc

def z652 : W := mkw 0x27b7fffbfff7fffe 0x13dbfffdfffbffff 0xffffffffffffffff 0xffffffffffffffff

def z653 : W := mkw 0x0000000000048a0a 0x0000000000024505 0x0200000000018e1f 0x810000000000c70f

def z654 : W := mkw 0x0000004900500180 0x00000024802800c0 0x040000ff00000180 0x0200007f800000c0

def z655 : W := mkw 0x0180000003000000 0x00c0000001800000 0xe180000003c00000 0x70c0000001e00000

def z656 : W := mkw 0x21a1d2c05745d954 0x10d0e9602ba2ecaa 0xfff1ffc0ffffffff 0xfff8ffe07fffffff

def z657 : W := mkw 0x04000412f8000000 0x820002097c000000 0x00000000fc000000 0x000000007e000000

def z658 : W := mkw 0x060000430c401110 0x0300002186200888 0x000000c71c000000 0x000000638e000000

def z659 : W := mkw 0x1c7cbd36a8000000 0x8e3e5e9b54000000 0xdd7f9f3fe0000000 0x6ebfcf9ff0000000

def z660 : W := mkw 0x51da07fda3fa03ea 0x28ed03fed1fd01f5 0xf5fe03ffe3fe01ff 0xfaff01fff1ff00ff

def z661 : W := mkw 0x04062c5b88f00180 0x0203162dc47800c0 0xbc8e7cff9df00180 0x5e473e7fcef800c0

def z662 : W := mkw 0x8827f80000a5ec00 0x4413fc000052f600 0xba8ffc0001f1fe00 0x5d47fe0000f8ff00

def z663 : W := mkw 0xd87eb92d00beaca0 0x6c3f5c96805f5650 0x107e1c3f003e0e00 0x083f0e1f801f0700

def z664 : W := mkw 0x27876ac35fe17554 0x13c3b561aff0baaa 0xef8fe3c7ffc1f1ff 0xf7c7f1e3ffe0f8ff

def z665 : W := mkw 0x886ff80000adec00 0x4437fc000056f600 0x1a7ffc00003ffe00 0x0d3ffe00001fff00

def z666 : W := mkw 0x89eff80003a96400 0x44f7fc0001d4b200 0xd9fffc0001c07000 0x6cfffe0000e03800

def z667 : W := mkw 0x887ebd38a0beaeaa 0x443f5e9c505f5755 0x107e1c38003e0e00 0x083f0e1c001f0700

def z668 : W := mkw 0x57de2fff8bfa27e8 0x2bef17ffc5fd13f4 0xf5fe1fff03fe0fe0 0x7aff0fff81ff07f0

def z669 : W := mkw 0x1dfffffff8f00180 0x8efffffffc7800c0 0xfdfffffffdf00180 0x7efffffffef800c0

def z670 : W := mkw 0x0036bd38a0b6aeaa 0x001b5e9c505b5755 0xffffff38e3ffffff 0xffffff9c71ffffff

def z671 : W := mkw 0x0000004003400140 0x0000002001a000a0 0x2000000003c001e0 0x1000000001e000f0

def z672 : W := mkw 0x01ea900003ac8800 0x00f5480001d64400 0xfbff9c0003ff8e00 0x7dffce0001ffc700

def z673 : W := mkw 0x21b1d7f0f7415154 0x10d8ebf87ba0a8aa 0xfff1fff8ffc1f1ff 0xfff8fffc7fe0f8ff

def z674 : W := mkw 0x1dfdfff6fb400140 0x8efefffb7da000a0 0xfdffffffffc001e0 0x7effffffffe000f0

def z675 : W := mkw 0x0202045984f03798 0x0101022cc2781bcc 0xbe001c3881f07f99 0x5f000e1c40f83fcc

def z676 : W := mkw 0xd1da03ed03ffede0 0x68ed01f681fff6f0 0xf7fe03ff03ffffe0 0x7bff01ff81fffff0

def z677 : W := mkw 0x0001400000014000 0x0000a0000000a000 0x0a01e0000001f000 0x0500f0000000f800

def z678 : W := mkw 0x26076c5bdcf1779c 0x1303b62dee78bbce 0xbe8ffcfffdf1ff9f 0xdf47fe7ffef8ffcf

def z679 : W := mkw 0x57febfffaffebffa 0x2bff5fffd7ff5ffd 0xffffffffffffffff 0xffffffffffffffff

def z680 : W := mkw 0x01b1d7b8f0168aaa 0x00d8ebdc780b4555 0xfff1fff8fe3f8fff 0xfff8fffc7f1fc7ff

def z681 : W := mkw 0x55da07fffbfa01e0 0xaaed03fffdfd00f0 0xf5fe03fffffe01e0 0x7aff01ffffff00f0

def z682 : W := mkw 0x8825fc10a005ee0a 0x4412fe085002f705 0x0a01fc00e001fe1f 0x8500fe007000ff0f

def z683 : W := mkw 0xafeffedbdffdffdc 0x57f7ff6deffeffee 0xffffffffffffffff 0xffffffffffffffff

def z684 : W := mkw 0x89eff84903fded80 0x44f7fc2481fef6c0 0xfffffcff03ffff80 0x7ffffe7f81ffffc0

def z685 : W := mkw 0x2000004007415154 0x1000002003a0a8aa 0x0000000001c07000 0x0000000000e03800

def z686 : W := mkw 0x200002c054401154 0x100001602a2008aa 0x000000c01c000000 0x000000600e000000

def z687 : W := mkw 0x51d803e4034a0160 0x28ec01f201a500b0 0xe5f003c003ce01e0 0x72f801e001e700f0

def z688 : W := mkw 0x2000000054001014 0x100000002a00080a 0x00000000fc00001f 0x800000007e00000f

def z689 : W := mkw 0x00329579a0f68baa 0x00194abcd07b45d5 0xffff9fffe3ff8fff 0xffffcffff1ffc7ff

def z690 : W := mkw 0x19c9428450000000 0x8ce4a14228000000 0x0000000000000000 0x0000000000000000

def z691 : W := mkw 0x0206284904f03798 0x0103142482781bcc 0xba8e7c0001f07f99 0x5d473e0000f83fcc

def z692 : W := mkw 0x0600045b8c501398 0x0300022dc62809cc 0xae8060ff9dc07199 0x5740307fcee038cc

def z693 : W := mkw 0x0000000000000000 0x0000000000000000 0xba001c0000300e00 0x5d000e0000180700

def z694 : W := mkw 0x0181400000000000 0x00c0a00000000000 0xc981e00000000000 0x64c0f00000000000

def z695 : W := mkw 0x01fa9538a3be8aaa 0x00fd4a9c51df4555 0xffff9f38e3ff8fff 0xffffcf9c71ffc7ff

def z696 : W := mkw 0x00209410a0000000 0x00104a0850000000 0x08019c00e0000000 0x0400ce0070000000

def z697 : W := mkw 0x0180028003000040 0x00c0014001800020 0x4100030002000060 0x2080018001000030

def z698 : W := mkw 0x0020941880148a88 0x00104a0c400a4544 0xff719c38823f8f99 0x7fb8ce1c411fc7cc

def z699 : W := mkw 0x00100538a01202aa 0x0008029c50090155 0xbe001f38e0300fff 0xdf000f9c701807ff

def z700 : W := mkw 0x89c9400003094000 0x44e4a0000184a000 0x0000000000000000 0x0000000000000000

def z701 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0x048e03ff01c001e0 0x024701ff80e000f0

def z702 : W := mkw 0x0000004004401110 0x0000002002200888 0x008060c01dc07000 0x004030600ee03800

def z703 : W := mkw 0x06062c538ce03510 0x03031629c6701a88 0x9c8e7cff9dc07000 0x4e473e7fcee03800

def z704 : W := mkw 0x11c8028400000000 0x08e4014200000000 0x008e00c700000000 0x0047006380000000

def z705 : W := mkw 0x2181428057015054 0x10c0a1402b80a82a 0x4b01e300fe01f07f 0xa580f1807f00f83f

def z706 : W := mkw 0x519003ed035201e0 0x28c801f681a900f0 0xe58003ff03c001e0 0x72c001ff81e000f0

def z707 : W := mkw 0x200002c054401154 0x100001602a2008aa 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z708 : W := mkw 0x8022900003adec00 0x4011480001d6f600 0x32701c0003fffe00 0x19380e0001ffff00

def z709 : W := mkw 0x51da03ed53fa01e0 0x28ed01f6a9fd00f0 0xf5fe03fffffe01e0 0x7aff01ffffff00f0

def z710 : W := mkw 0x0c24bc12a8000000 0x86125e0954000000 0x9c8e7cff9c000000 0x4e473e7fce000000

def z711 : W := mkw 0x21b1d7f8f757dbfe 0x10d8ebfc7babedff 0x10f07cf81dfe7e00 0x08783e7c0eff3f00

def z712 : W := mkw 0x2181400057015014 0x10c0a0002b80a80a 0xef81e300ffc1f1ff 0xf7c0f1807fe0f8ff

def z713 : W := mkw 0x14142fb6f8000000 0x8a0a17db7c000000 0x140e1ffffc000000 0x0a070ffffe000000

def z714 : W := mkw 0x11f9d7b4f0000000 0x08fcebda78000000 0xddfffffffc000000 0x6efffffffe000000

def z715 : W := mkw 0x4c27fc5bfbfa01e0 0xa613fe2dfdfd00f0 0x2801fc00fffe01e0 0x1400fe007fff00f0

def z716 : W := mkw 0x8deff8025badec00 0xc6f7fc012dd6f600 0xfbfffc001ffffe00 0x7dfffe000fffff00

def z717 : W := mkw 0x2202004907f177dc 0x1101002483f8bbee 0x2200000001f07f99 0x1100000000f83fcc

def z718 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0x737f9c0003fffe00 0x39bfce0001ffff00

def z719 : W := mkw 0x06042c1288002608 0x0302160944001304 0x9c8e7cff9c000e00 0x4e473e7fce000700

def z720 : W := mkw 0x145c2d3688000000 0x0a2e169b44000000 0x9cfe7cff9c000000 0x4e7f3e7fce000000

def z721 : W := mkw 0x6002004907fa11f4 0x3001002483fd08fa 0x2000000003fe01ff 0x9000000001ff00ff

def z722 : W := mkw 0x01914538a31342aa 0x00c8a29c5189a155 0xef81e338e3c1f1ff 0xf7c0f19c71e0f8ff

def z723 : W := mkw 0x1c5c2fb6f8000000 0x8e2e17db7c000000 0x040e03fffc000000 0x020701fffe000000

def z724 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xfffffcc09ffffe00 0x7ffffe604fffff00

def z725 : W := mkw 0x1c7cbfb6f8000000 0x8e3e5fdb7c000000 0xdd7f9ffffc000000 0x6ebfcffffe000000

def z726 : W := mkw 0x3c7cbd76af415154 0x9e3e5ebb57a0a8aa 0x327e1c3f03c1f1ff 0x993f0e1f81e0f8ff

def z727 : W := mkw 0x2625fc12fc05fe1e 0x1312fe097e02ff0f 0x0a01fc00fc01fe1f 0x8500fe007e00ff0f

def z728 : W := mkw 0x51ea96d5a3ec8b4a 0x28f54b6ad1f645a5 0x0a8f9cc7e1c18e1f 0x8547ce63f0e0c70f

def z729 : W := mkw 0x11da012403a80000 0x08ed009201d40000 0xf1fe003f03fe0000 0x78ff001f81ff0000

def z730 : W := mkw 0xf9cf6ac557e97554 0x7ce7b562abf4baaa 0x008e60c71dc07000 0x004730638ee03800

def z731 : W := mkw 0x51da03ad00ba00a0 0x28ed01d6805d0050 0xf5fe03ff023e01e0 0x7aff01ff811f00f0

def z732 : W := mkw 0x1bfbd3ed74f03798 0x8dfde9f6ba781bcc 0x6371830061f07f99 0x31b8c18030f83fcc

def z733 : W := mkw 0x59db43ed53fa01e0 0xaceda1f6a9fd00f0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z734 : W := mkw 0x505a016d03fa01e0 0x282d00b681fd00f0 0x107e003f01fe0000 0x083f001f80ff0000

def z735 : W := mkw 0x01eeb80003acac00 0x00f75c0001d65600 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z736 : W := mkw 0x51db43ed57fa11f0 0x28eda1f6abfd08f8 0xffffe3fffffe71f9 0x7ffff1ffffff38fc

def z737 : W := mkw 0x8827f80000a5ec00 0x4413fc000052f600 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z738 : W := mkw 0x04062c1a88b02688 0x0203160d44581344 0xbe8e7cff9df07f99 0x5f473e7fcef83fcc

def z739 : W := mkw 0x2202004904f1779c 0x110100248278bbce 0x2200000001f1ff9f 0x9100000000f8ffcf

def z740 : W := mkw 0x0020900000048800 0x0010480000024400 0xfbf1fc0003fffe00 0x7df8fe0001ffff00

def z741 : W := mkw 0x09eff80003a82400 0x04f7fc0001d41200 0xfbfffc0003fe7e00 0x7dfffe0001ff3f00

def z742 : W := mkw 0x71db43ed53fb41e4 0x38eda1f6a9fda0f2 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z743 : W := mkw 0x238342c957f177dc 0x11c1a164abf8bbee 0x6301830063f1ffff 0xb180c18031f8ffff

def z744 : W := mkw 0x31d943ec575351f4 0x18eca1f62ba9a8fa 0xffffe3fffffff1ff 0xfffff1fffffff8ff

def z745 : W := mkw 0x50580124000a0020 0x282c009200050010 0x107e003f000e0000 0x083f001f80070000

def z746 : W := mkw 0x21cb42c957f951d4 0x10e5a164abfca8ea 0xffffe3fffffff1ff 0xfffff1fffffff8ff

def z747 : W := mkw 0x04062c528ce03510 0x0203162946701a88 0xbe8e7cff9df07f99 0x5f473e7fcef83fcc

def z748 : W := mkw 0x00100538801202a8 0x0008029c40090154 0xff719f38e23f8fff 0xffb8cf9c711fc7ff

def z749 : W := mkw 0xa86ebac054ecbd54 0x54375d602a765eaa 0x147e1fc0fc3e0fff 0x8a3f0fe07e1f07ff

def z750 : W := mkw 0x1ddd6fb6f8000000 0x8eeeb7db7c000000 0xd5fe63fffc000000 0x6aff31fffe000000

def z751 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xfffe63ff03fe71e0 0x7fff31ff81ff38f0

def z752 : W := mkw 0x1dfdffb6fb014000 0x8efeffdb7d80a000 0xddfffffffe018000 0x6effffffff00c000

def z753 : W := mkw 0x00209410a0048a0a 0x00104a0850024505 0xff719f00e23f8fff 0xffb8cf80711fc7ff

def z754 : W := mkw 0x00100128001200a0 0x0008009400090050 0xf5fe03ff023e01e0 0x7aff01ff811f00f0

def z755 : W := mkw 0x71d943e4574b5174 0x38eca1f22ba5a8ba 0xffffe3ffffcff1ff 0xfffff1ffffe7f8ff

def z756 : W := mkw 0x9c7ebd3ea8beaeaa 0xce3f5e9f545f5755 0x107e1c3f003e0e00 0x083f0e1f801f0700

def z757 : W := mkw 0x51d803a4030a0060 0x28ec01d201850030 0x517e033f020e0060 0x28bf019f81070030

def z758 : W := mkw 0x1dfcbfb6f8000000 0x8efe5fdb7c000000 0xd5fe1ffffc000000 0x6aff0ffffe000000

def z759 : W := mkw 0x0012016904f211b0 0x000900b4827908d8 0xffffe3fffffff1ff 0xfffff1fffffff8ff

def z760 : W := mkw 0x8fe9d45b8f5ddb98 0x47f4ea2dc7aeedcc 0x457180ff9e0f8199 0x22b8c07fcf07c0cc

def z761 : W := mkw 0x004e280000a82400 0x0027140000541200 0xbafe7c0001fe7e00 0x5d7f3e0000ff3f00

def z762 : W := mkw 0x0624bc12ac04be1a 0x03125e0956025f0d 0x0a007c009c007e19 0x05003e004e003f0c

def z763 : W := mkw 0x0404280208000000 0x0202140104000000 0x948e60ff1c000000 0x4a47307f8e000000

def z764 : W := mkw 0x5030953da0168aaa 0x28184a9ed00b4555 0xff719f3fe23f8fff 0xffb8cf9ff11fc7ff

def z765 : W := mkw 0x00100578a45213ba 0x000802bc522909dd 0x040003f8fc0001ff 0x820001fc7e0000ff

def z766 : W := mkw 0xb9f9d3a4730dc844 0xdcfce9d23986e422 0x41718300620f8066 0xa0b8c1803107c033

def z767 : W := mkw 0x51da03ad03ba00e0 0x28ed01d681dd0070 0x107e003f003e0000 0x083f001f801f0000

def z768 : W := mkw 0x505a03ed00fa01e0 0x282d01f6807d00f0 0xb4fe03ff01fe01e0 0x5a7f01ff80ff00f0

def z769 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0xfffe7cff9ffe7f99 0x7fff3e7fcfff3fcc

def z770 : W := mkw 0x89cf680003a96400 0x44e7b40001d4b200 0xfbfe7c0003fe7e00 0x7dff3e0001ff3f00

def z771 : W := mkw 0x99f9d3a4730fc822 0xccfce9d23987e411 0x41718300620f8066 0xa0b8c1803107c033

def z772 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xfffffffffe018000 0x7fffffffff00c000

def z773 : W := mkw 0x1c35ffb6f8000000 0x8e1affdb7c000000 0x9c8ffffffc000000 0x4e47fffffe000000

def z774 : W := mkw 0x761007ffdc5213fc 0x3b0803ffee2909fe 0x040003fffc0001ff 0x820001fffe0000ff

def z775 : W := mkw 0x141007b6f8000000 0x8a0803db7c000000 0x948e03fffc000000 0x4a4701fffe000000

def z776 : W := mkw 0x1dfdffb688000000 0x0efeffdb44000000 0xddffffff9c000000 0x6effffffce000000

def z777 : W := mkw 0x1e7ebd3fa8b6aeaa 0x8f3f5e9fd45b5755 0x107e1c3f003e0e00 0x083f0e1f801f0700

def z778 : W := mkw 0x51da03e503ea0160 0x28ed01f281f500b0 0xd5fe03ff03ce0060 0x6aff01ff81e70030

def z779 : W := mkw 0x01ca000903b80080 0x00e5000481dc0040 0xf1fe003f03fe0000 0x78ff001f81ff0000

def z780 : W := mkw 0x1ddd6ba658000000 0x8eeeb5d32c000000 0xddffe3fffc000000 0x6efff1fffe000000

def z781 : W := mkw 0x01cb404907f95190 0x00e5a02483fca8c8 0xffffe0ff9ffff199 0x7ffff07fcffff8cc

def z782 : W := mkw 0x0002004904f01190 0x00010024827808c8 0x2200000001f07199 0x1100000000f838cc

def z783 : W := mkw 0x0dedfc12f8000000 0x86f6fe097c000000 0xddfffcfffc000000 0x6efffe7ffe000000

def z784 : W := mkw 0x15d807b688000000 0x0aec03db44000000 0xd5fe03ff9c000000 0x6aff01ffce000000

def z785 : W := mkw 0x5dfdffb6f80a0020 0xaefeffdb7c050010 0xddfffffffc0e0000 0x6efffffffe070000

def z786 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0x0c8ffffffc000000 0x0647fffffe000000

def z787 : W := mkw 0x21c942c057495154 0x10e4a1602ba4a8aa 0xeff1e3c0ffcff1ff 0xf7f8f1e07fe7f8ff

def z788 : W := mkw 0x505a016d00fa01a0 0x282d00b6807d00d0 0x147e00ff003e0180 0x0a3f007f801f00c0

def z789 : W := mkw 0x886ff80003adec00 0x4437fc0001d6f600 0x3a7ffc0003fffe00 0x1d3ffe0001ffff00

def z790 : W := mkw 0x04042e92d8000000 0x020217496c000000 0x9c8e7ffffc000000 0x4e473ffffe000000

def z791 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0xff8e7fff9ff07ff9 0x7fc73fffcff83ffc

def z792 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xffff83ff03ff81e0 0x7fffc1ff81ffc0f0

def z793 : W := mkw 0x11d803a400000000 0x08ec01d200000000 0xf5fe03ff023e0000 0x7aff01ff811f0000

def z794 : W := mkw 0x505a016d03fa01e0 0x282d00b681fd00f0 0xb4fe00ff03fe01e0 0x5a7f007f81ff00f0

def z795 : W := mkw 0x15d807b6f8000000 0x8aec03db7c000000 0x048e03fffc000000 0x024701fffe000000

def z796 : W := mkw 0x9dfdffb6fb0dc800 0xcefeffdb7d86e400 0xffffffffffcff000 0x7fffffffffe7f800

def z797 : W := mkw 0x11da03e403e80140 0x08ed01f201f400a0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z798 : W := mkw 0x15f897b6f8000000 0x8afc4bdb7c000000 0xddff9ffffc000000 0x6effcffffe000000

def z799 : W := mkw 0x0c25fc1288000000 0x0612fe0944000000 0x9c8ffcff9c000000 0x4e47fe7fce000000

def z800 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xfdfffffffe3e0000 0x7effffffff1f0000

def z801 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0x557e03ff023e01e0 0x2abf01ff811f00f0

def z802 : W := mkw 0x46062c5b8cf237f8 0x2303162dc6791bfc 0xbe8e7cff9df07ff9 0x5f473e7fcef83ffc

def z803 : W := mkw 0x0424bc1288048800 0x02125e0944024400 0xfffffcff9e3f8e00 0x7ffffe7fcf1fc700

def z804 : W := mkw 0x9dfdffb6fb0dec00 0xcefeffdb7d86f600 0xdffffffffe0ffe00 0x6fffffffff07ff00

def z805 : W := mkw 0x01a7f80003a5ec00 0x00d3fc0001d2f600 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z806 : W := mkw 0x27a5fed2ff45ff5e 0x13d2ff697fa2ffaf 0xef81ffc0ffc1ffff 0xf7c0ffe07fe0ffff

def z807 : W := mkw 0x02100579a45213ba 0x010802bcd22909dd 0x04000338e00001ff 0x8200019c700000ff

def z808 : W := mkw 0x53da03ed07fa37f8 0x29ed01f683fd1bfc 0x6370030003fe7ff9 0x31b8018001ff3ffc

def z809 : W := mkw 0x71da03ed57fb51f4 0x38ed01f6abfda8fa 0xf7fe03fffffff1ff 0xfbff01fffffff8ff

def z810 : W := mkw 0x8dedfc128b0dc800 0x46f6fe094586e400 0xddfffcff9e0f8000 0x6efffe7fcf07c000

def z811 : W := mkw 0x11d803a400000000 0x08ec01d200000000 0xddfe63ff9c000000 0x6eff31ffce000000

def z812 : W := mkw 0x0dedfe92d8000000 0x06f6ff496c000000 0xddfffffffc000000 0x6efffffffe000000

def z813 : W := mkw 0x51da03ed07fa11f0 0x28ed01f683fd08f8 0xffffe3fffffff1ff 0xfffff1fffffff8ff

def z814 : W := mkw 0x71db43ed57fa11f4 0x38eda1f6abfd08fa 0xfdffe3fffffe01ff 0xfefff1ffffff00ff

def z815 : W := mkw 0x0624bc52ac44bf1a 0x03125e2956225f8d 0xef81ffc0ffc1ffff 0xf7c0ffe07fe0ffff

def z816 : W := mkw 0x51da03e503e80140 0x28ed01f281f400a0 0xf5fe03ff03fe0000 0x7aff01ff81ff0000

def z817 : W := mkw 0x0434bd32a8000000 0x021a5e9954000000 0x9cfe7cff9c000000 0x4e7f3e7fce000000

def z818 : W := mkw 0x14042e96d8000000 0x8a02174b6c000000 0x9c8e7cff9c000000 0x4e473e7fce000000

def z819 : W := mkw 0x89eeb80003acac00 0x44f75c0001d65600 0xfbfe7c0003fe7e00 0x7dff3e0001ff3f00

def z820 : W := mkw 0x05856c1288000000 0x02c2b60944000000 0xdd8ffcff9c000000 0x6ec7fe7fce000000

def z821 : W := mkw 0x8c25fc12a805ec00 0xc612fe095402f600 0x0a01fc000001fe00 0x0500fe000000ff00

def z822 : W := mkw 0x51d803e4034a0160 0x28ec01f201a500b0 0xf5fe03ff03ce01e0 0x7aff01ff81e700f0

def z823 : W := mkw 0x15dd6fb6d8000000 0x0aeeb7db6c000000 0xddfffffffc000000 0x6efffffffe000000

def z824 : W := mkw 0x15dc2ba608000000 0x0aee15d304000000 0xd5fe63ff1c000000 0x6aff31ff8e000000

def z825 : W := mkw 0x71db43ed53fb41e4 0x38eda1f6a9fda0f2 0xffffe3ff63fff1e6 0xfffff1ffb1fff8f3

def z826 : W := mkw 0x21c942c057415154 0x10e4a1602ba0a8aa 0xffffe3c0ffc1f1ff 0xfffff1e07fe0f8ff

def z827 : W := mkw 0x0202004904f03798 0x0101002482781bcc 0xaa80600001f07f99 0x5540300000f83fcc

def z828 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xfdff83ffe3fe01e0 0x7effc1fff1ff00f0

def z829 : W := mkw 0xa9eff80003adec44 0x54f7fc0001d6f622 0xfbfffc0003fffe66 0xfdfffe0001ffff33

def z830 : W := mkw 0x71d943a4530b4064 0x38eca1d22985a032 0xddffe3fffe0f8066 0xeefff1ffff07c033

def z831 : W := mkw 0x19fdfba450000000 0x0cfefdd228000000 0xddfffffffc000000 0x6efffffffe000000

def z832 : W := mkw 0x11da03a400a80000 0x08ed01d200540000 0xd5fe03ff003e0000 0x6aff01ff801f0000

def z833 : W := mkw 0x0e25fc12fc04be1a 0x8712fe097e025f0d 0x0a01fc00fc01fe1f 0x8500fe007e00ff0f

def z834 : W := mkw 0x505a012d00ba00a0 0x282d0096805d0050 0xff7f833fe23f81ff 0xffbfc19ff11fc0ff

def z835 : W := mkw 0x0181428053014000 0x00c0a1402980a000 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z836 : W := mkw 0x04042c1288000000 0x0202160944000000 0xff8ffffffe0181ff 0xffc7ffffff00c0ff

def z837 : W := mkw 0x0012016900f201a0 0x000900b4807900d0 0xb4fe00ff01fe0180 0x5a7f007f80ff00c0

def z838 : W := mkw 0x1dfdffb6f8048a0a 0x8efeffdb7c024505 0xddfffffffc000e00 0x6efffffffe000700

def z839 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xb4fe00ff01fe0180 0x5a7f007f80ff00c0

def z840 : W := mkw 0x51da03a403aa0060 0x28ed01d201d50030 0xf5fe03ff03fe0060 0x7aff01ff81ff0030

def z841 : W := mkw 0x1ffdffb6f8002608 0x8ffeffdb7c001304 0xddfffffffc000e00 0x6efffffffe000700

def z842 : W := mkw 0x11d803a450000000 0x08ec01d228000000 0xd5fe03fffc000000 0x6aff01fffe000000

def z843 : W := mkw 0x0c25fc12f8048800 0x8612fe097c024400 0x0a01fc00fc018e00 0x0500fe007e00c700

def z844 : W := mkw 0x46062c5b8cfa37b8 0x2303162dc67d1bdc 0xbe8e7cff9dfe7f99 0x5f473e7fceff3fcc

def z845 : W := mkw 0x01ca000003a80000 0x00e5000001d40000 0xf5fe00ff03fe0000 0x7aff007f81ff0000

def z846 : W := mkw 0x06062c5b8cf237b8 0x0303162dc6791bdc 0xbe8e7cff9ffe7ff9 0x5f473e7fcfff3ffc

def z847 : W := mkw 0x0424bc1288000000 0x02125e0944000000 0xddfffcff9c000000 0x6efffe7fce000000

def z848 : W := mkw 0x51da03ed00fa01a0 0x28ed01f6807d00d0 0xf5fe03ff01fe0180 0x7aff01ff80ff00c0

def z849 : W := mkw 0x941207b6fbadec00 0xca0903db7dd6f600 0x260003fffffffe00 0x130001ffffffff00

def z850 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0xfff1e3c0fffff1ff 0xfff8f1e07ffff8ff

def z851 : W := mkw 0x51da03ad03ba00e0 0x28ed01d681dd0070 0xd5fe03ff023e0060 0x6aff01ff811f0030

def z852 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xd5fe7fff1c000000 0x6aff3fff8e000000

def z853 : W := mkw 0xd9f9d3a4730fc860 0xecfce9d23987e430 0x41718300620f8060 0x20b8c1803107c030

def z854 : W := mkw 0x0002045984f01398 0x0001022cc27809cc 0xbe8e7cff9df07f99 0x5f473e7fcef83fcc

def z855 : W := mkw 0x0430953aa8168aaa 0x02184a9d540b4555 0xff719ffffe3f8fff 0xffb8cfffff1fc7ff

def z856 : W := mkw 0x0181428050000000 0x00c0a14028000000 0xdd8fe3fffc000000 0x6ec7f1fffe000000

def z857 : W := mkw 0x04042c1288002400 0x0202160944001200 0x9e8e7cff9c007e00 0x4f473e7fce003f00

def z858 : W := mkw 0x161007fffc5213ba 0x8b0803fffe2909dd 0x040003fffc0001ff 0x820001fffe0000ff

def z859 : W := mkw 0x04042c1288000000 0x0202160944000000 0xbe8e7cff9c300e00 0x5f473e7fce180700

def z860 : W := mkw 0x8e24bc128c04be18 0x47125e0946025f0c 0x0a007c009c007e19 0x05003e004e003f0c

def z861 : W := mkw 0x1dcd6a8e58168aaa 0x8ee6b5472c0b4555 0x228e60c71e3f8fff 0x914730638f1fc7ff

def z862 : W := mkw 0x9dfdffb6fb094000 0xcefeffdb7d84a000 0xddfffffffc000000 0x6efffffffe000000

def z863 : W := mkw 0x200142c057415154 0x1000a1602ba0a8aa 0x2e01e3c0ffc1f1ff 0x9700f1e07fe0f8ff

def z864 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xf5ff83ff63ff81e6 0xfaffc1ffb1ffc0f3

def z865 : W := mkw 0x0c25fc12f8048802 0x8612fe097c024401 0x0801fc00fc018006 0x8400fe007e00c003

def z866 : W := mkw 0x51da016d03fa01a0 0x28ed00b681fd00d0 0xf5fe00ff03fe0180 0x7aff007f81ff00c0

def z867 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xf1fe00ff03fe0000 0x78ff007f81ff0000

def z868 : W := mkw 0x8202004907f97798 0x4101002483fcbbcc 0x2200000001f07f99 0x1100000000f83fcc

def z869 : W := mkw 0x04042c1288000000 0x0202160944000000 0x108e7cff1c000000 0x08473e7f8e000000

def z870 : W := mkw 0x9dfdffb6f805ec00 0xcefeffdb7c02f600 0xfffffffffe3ffe00 0x7fffffffff1fff00

def z871 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xfffe03ff83fe01f9 0x7fff01ffc1ff00fc

def z872 : W := mkw 0x51da03ed23fa01e2 0x28ed01f691fd00f1 0xf5fe03ff63fe01e6 0xfaff01ffb1ff00f3

def z873 : W := mkw 0x04042c1288000000 0x0202160944000000 0xbe8e7cff9dc07000 0x5f473e7fcee03800

def z874 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0xff81ffc0fff1ffff 0xffc0ffe07ff8ffff

def z875 : W := mkw 0x1c7cbd36a8000000 0x8e3e5e9b54000000 0xddfffffffc000000 0x6efffffffe000000

def z876 : W := mkw 0x71da03ed57fa11f4 0x38ed01f6abfd08fa 0xf5fe03ff1ffe01e0 0x7aff01ff8fff00f0

def z877 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0x51ffffff7c000000 0x28ffffffbe000000

def z878 : W := mkw 0x705b412d54bb50b4 0x382da096aa5da85a 0x1a7fe03ffc3ff01f 0x8d3ff01ffe1ff80f

def z879 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0x4581e3c0ffc1f1ff 0xa2c0f1e07fe0f8ff

def z880 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0x1a8e7cff9df07e19 0x0d473e7fcef83f0c

def z881 : W := mkw 0x8c25fc128805ec00 0x4612fe094402f600 0x9e8ffcff9c01fe00 0x4f47fe7fce00ff00

def z882 : W := mkw 0x0202004904f01398 0x01010024827809cc 0x2000000001f00199 0x1000000000f800cc

def z883 : W := mkw 0x1dfdffb6f8002400 0x8efeffdb7c001200 0xdffffffffc007e00 0x6ffffffffe003f00

def z884 : W := mkw 0x51db43ed07fb51f0 0x28eda1f683fda8f8 0xffffe3ff9ffff1f9 0x7ffff1ffcffff8fc

def z885 : W := mkw 0x1c7cbd36a8000000 0x8e3e5e9b54000000 0x147e1cff9c000000 0x0a3f0e7fce000000

def z886 : W := mkw 0x0202004904f237b8 0x0101002482791bdc 0x2200000003fe7ff9 0x1100000001ff3ffc

def z887 : W := mkw 0x06042c528c403718 0x0302162946201b8c 0xbe8e7cff9dc07f99 0x5f473e7fcee03fcc

def z888 : W := mkw 0x27876e9bdbb166cc 0x13c3b74dedd8b366 0x510f9f3f62318e66 0xa887cf9fb118c733

def z889 : W := mkw 0x15d947b6f8000000 0x8aeca3db7c000000 0xddffe3fffc000000 0x6efff1fffe000000

def z890 : W := mkw 0x505a03ed00fa01e0 0x282d01f6807d00f0 0x107e00ff003e0000 0x083f007f801f0000

def z891 : W := mkw 0x71c942c457495154 0x38e4a1622ba4a8aa 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z892 : W := mkw 0x8deff8020badec00 0x46f7fc0105d6f600 0xfbfffcc71ffffe00 0x7dfffe638fffff00

def z893 : W := mkw 0x8fa5fc528f45ff18 0x47d2fe2947a2ff8c 0xef81fcc09fc1ff99 0x77c0fe604fe0ffcc

def z894 : W := mkw 0xada5fed2ff45fd54 0xd6d2ff697fa2feaa 0xef81ffc0ffc1ffff 0xf7c0ffe07fe0ffff

def z895 : W := mkw 0x505a012d03ba00a0 0x282d009681dd0050 0x307e003f03fe0000 0x183f001f81ff0000

def z896 : W := mkw 0x9deff8060badec00 0xcef7fc0305d6f600 0xfbfffc0703fffe00 0x7dfffe0381ffff00

def z897 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xfffffc0083ffff99 0x7ffffe0041ffffcc

def z898 : W := mkw 0x7dfdffb6fb0b4064 0xbefeffdb7d85a032 0xddfffffffe0f8066 0xeeffffffff07c033

def z899 : W := mkw 0x71f9d3a4730fc866 0x38fce9d23987e433 0x41718300620f8066 0xa0b8c1803107c033

def z900 : W := mkw 0x0202004904f03798 0x0101002482781bcc 0x0000000001f07e00 0x0000000000f83f00

def z901 : W := mkw 0x9dfdffb6f804ac00 0xcefeffdb7c025600 0xddfffffffc000e00 0x6efffffffe000700

def z902 : W := mkw 0x0606284b0cf03590 0x0303142586781ac8 0xbe8e7cff1df07f80 0x5f473e7f8ef83fc0

def z903 : W := mkw 0x1dfcbfb6a8000000 0x8efe5fdb54000000 0xddfe7fff9c000000 0x6eff3fffce000000

def z904 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xf7fe03ff03ff81ff 0xfbff01ff81ffc0ff

def z905 : W := mkw 0x505a016d04fa11b0 0x282d00b6827d08d8 0xbefe60ff9dfe7199 0x5f7f307fceff38cc

def z906 : W := mkw 0x11da03ed03f80180 0x08ed01f681fc00c0 0xf5fe03ff03fe0180 0x7aff01ff81ff00c0

def z907 : W := mkw 0x51db43ed53fa01e0 0x28eda1f6a9fd00f0 0xf5ff83ff63fe01e0 0x7affc1ffb1ff00f0

def z908 : W := mkw 0x004a004900f80180 0x00250024807c00c0 0xb4fe00ff01fe0180 0x5a7f007f80ff00c0

def z909 : W := mkw 0x3dfdffb6f8000044 0x9efeffdb7c000022 0xddfffffffc000066 0xeefffffffe000033

def z910 : W := mkw 0x4202004904f237f8 0x2101002482791bfc 0x2200000001f07ff9 0x1100000000f83ffc

def z911 : W := mkw 0x89df6d38a3bb66aa 0x44efb69c51ddb355 0x048e6338e1c071ff 0x8247319c70e038ff

def z912 : W := mkw 0x06062c128ca03618 0x0303160946501b0c 0xbe8e7cff9df07e19 0x5f473e7fcef83f0c

def z913 : W := mkw 0x0636b9632ce6bd32 0x031b5cb196735e99 0x41ffe3c77fcff066 0xa0fff1e3bfe7f833

def z914 : W := mkw 0xa202004907fdffdc 0x5101002483feffee 0x2200000003ffffff 0x9100000001ffffff

def z915 : W := mkw 0x04062c5b88f02580 0x0203162dc47812c0 0xbe8e7cff9df07f80 0x5f473e7fcef83fc0

def z916 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0xbe8e7cff9ff1ffff 0xdf473e7fcff8ffff

def z917 : W := mkw 0x51d803ed035a01e0 0x28ec01f681ad00f0 0xd5fe03ff020e01e0 0x6aff01ff810700f0

def z918 : W := mkw 0x505a012d00ba00a0 0x282d0096805d0050 0x94fe00ff003e0000 0x4a7f007f801f0000

def z919 : W := mkw 0x8c25fc12f805c800 0xc612fe097c02e400 0x0801fc00fc018000 0x0400fe007e00c000

def z920 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xd9fffc0001fe7e00 0x6cfffe0000ff3f00

def z921 : W := mkw 0x0202004904f4bf98 0x01010024827a5fcc 0x2200000003ffff99 0x1100000001ffffcc

def z922 : W := mkw 0x8c24bc12a804ac00 0xc6125e0954025600 0x00001c0000000e00 0x00000e0000000700

def z923 : W := mkw 0x1c4c2c1688000000 0x8e26160b44000000 0x9c8e7cff9c000000 0x4e473e7fce000000

def z924 : W := mkw 0x71db43ed53fb41e4 0x38eda1f6a9fda0f2 0xffff83ffe3ff81ff 0xffffc1fff1ffc0ff

def z925 : W := mkw 0x1dcd6e96d8000000 0x8ee6b74b6c000000 0x108e7cff1c000000 0x08473e7f8e000000

def z926 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xf5fe03ffe3fe01ff 0xfaff01fff1ff00ff

def z927 : W := mkw 0xa9eff80053adec04 0x54f7fc0029d6f602 0xfbfffc0063fffe06 0xfdfffe0031ffff03

def z928 : W := mkw 0x05856e92d8000000 0x02c2b7496c000000 0x9c8e7cff9c000000 0x4e473e7fce000000

def z929 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xd5fe03ff01fe0000 0x6aff01ff80ff0000

def z930 : W := mkw 0x701007fdf45213fe 0x380803fefa2909ff 0x040003fffc0001ff 0x820001fffe0000ff

def z931 : W := mkw 0x145807b6f8000000 0x8a2c03db7c000000 0x147e03fffc000000 0x0a3f01fffe000000

def z932 : W := mkw 0x14142d36a8000000 0x8a0a169b54000000 0x9c8e7cff9c000000 0x4e473e7fce000000

def z933 : W := mkw 0x3dfdffb6fb014044 0x9efeffdb7d80a022 0xddfffffffc000000 0x6efffffffe000000

def z934 : W := mkw 0x0424bc12a8000000 0x02125e0954000000 0x9c8ffcfffc000000 0x4e47fe7ffe000000

def z935 : W := mkw 0x25856e92db014044 0x12c2b7496d80a022 0xdd8ffffffe018066 0xeec7ffffff00c033

def z936 : W := mkw 0x4202004904fa37b8 0x21010024827d1bdc 0x2200000001fe7f99 0x1100000000ff3fcc

def z937 : W := mkw 0x0202004904f03798 0x0101002482781bcc 0xef018300e3f1ffff 0xf780c18071f8ffff

def z938 : W := mkw 0x4202004907f837d8 0x2101002483fc1bec 0x2200000001f07f99 0x1100000000f83fcc

def z939 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xfbffff0063fffe66 0xfdffff8031ffff33

def z940 : W := mkw 0x0202004904f03798 0x0101002482781bcc 0x0000000000300f99 0x00000000001807cc

def z941 : W := mkw 0x51d803a4000a0020 0x28ec01d200050010 0xd5fe03ff000e0000 0x6aff01ff80070000

def z942 : W := mkw 0x1ddd6fb6f8000000 0x8eeeb7db7c000000 0x008e60ff1c000000 0x0047307f8e000000

def z943 : W := mkw 0x2001404057415154 0x1000a0202ba0a8aa 0xef01e300ffc1f1ff 0xf780f1807fe0f8ff

def z944 : W := mkw 0x0202004904f03798 0x0101002482781bcc 0x2200000003f1ffff 0x9100000001f8ffff

def z945 : W := mkw 0x3dfdffb6f8014004 0x9efeffdb7c00a002 0xddfffffffc018006 0xeefffffffe00c003

def z946 : W := mkw 0x004a000900b80080 0x00250004805c0040 0x107e003f003e0000 0x083f001f801f0000

def z947 : W := mkw 0x57dc2fb68f0a3678 0x2bee17db47851b3c 0x4b707f009e0e7e79 0x25b83f804f073f3c

def z948 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0x55719f38e23f8fff 0xaab8cf9c711fc7ff

def z949 : W := mkw 0x705a016d07fb51f4 0x382d00b683fda8fa 0x327e003f03fff1ff 0x993f001f81fff8ff

def z950 : W := mkw 0x0202004904f03798 0x0101002482781bcc 0x0000000001c07199 0x0000000000e038cc

def z951 : W := mkw 0x1ddd6ba658000000 0x8eeeb5d32c000000 0x048e63ff1c000000 0x024731ff8e000000

def z952 : W := mkw 0x505a03ed03fa01e0 0x282d01f681fd00f0 0x347e03ff03fe01e0 0x1a3f01ff81ff00f0

def z953 : W := mkw 0x51da012d03ba00a0 0x28ed009681dd0050 0x10fe003f01fe0000 0x087f001f80ff0000

def z954 : W := mkw 0xae25fc12dc05fe1c 0x5712fe096e02ff0e 0x0a01fc00fc01fe1f 0x8500fe007e00ff0f

def z955 : W := mkw 0x9dfdffb6f805c800 0xcefeffdb7c02e400 0xddfffffffc018000 0x6efffffffe00c000

def z956 : W := mkw 0x00309530a0048800 0x00184a9850024400 0xff719f38e23f8fff 0xffb8cf9c711fc7ff

def z957 : W := mkw 0x51db43ed53fb41e0 0x28eda1f6a9fda0f0 0xffffe3fffffff1e0 0x7ffff1fffffff8f0

def z958 : W := mkw 0x39f9d3a47307c866 0x9cfce9d23983e433 0x41718300620f8066 0xa0b8c1803107c033

def z959 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0xff8ffcff9ff1ff99 0x7fc7fe7fcff8ffcc

def z960 : W := mkw 0x886eb80000acac00 0x44375c0000565600 0x327e1c0001fe7e00 0x193f0e0000ff3f00

def z961 : W := mkw 0x1dfdffb6f8048a0a 0x8efeffdb7c024505 0xfffffffffe3f8e1f 0xffffffffff1fc70f

def z962 : W := mkw 0x0da5fe92f8048a0a 0x86d2ff497c024505 0xef81ffc0fe018fff 0xf7c0ffe07f00c7ff

def z963 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0x73719f38623f8fff 0xb9b8cf9c311fc7ff

def z964 : W := mkw 0x11db43a453a94000 0x08eda1d229d4a000 0xffffe3fffffff000 0x7ffff1fffffff800

def z965 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0x30fe00ff03fe01e0 0x187f007f81ff00f0

def z966 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xf1fe7c0003fe7e00 0x78ff3e0001ff3f00

def z967 : W := mkw 0x886ff80000adec00 0x4437fc000056f600 0xbafffc0001fffe00 0x5d7ffe0000ffff00

def z968 : W := mkw 0x3dfdffb6fb014044 0x9efeffdb7d80a022 0xffffffffffc1f066 0xffffffffffe0f833

def z969 : W := mkw 0x0610057b8c5213b8 0x030802bdc62909dc 0x040003ff9c0001f9 0x020001ffce0000fc

def z970 : W := mkw 0x53da03ed07fa35f0 0x29ed01f683fd1af8 0xf5fe03ff03fe71e0 0x7aff01ff81ff38f0

def z971 : W := mkw 0x71da03ed07fb51f4 0x38ed01f683fda8fa 0xffff83ffe3fff1ff 0xffffc1fff1fff8ff

def z972 : W := mkw 0x01da016903fa01a0 0x00ed00b481fd00d0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z973 : W := mkw 0x1c7dffb6f8000000 0x8e3effdb7c000000 0x1c7ffffffc000000 0x0e3ffffffe000000

def z974 : W := mkw 0x2202004907f7fffe 0x1101002483fbffff 0x2200000003ffffff 0x9100000001ffffff

def z975 : W := mkw 0x0026b80000a4ac00 0x00135c0000525600 0xbafe7c0001fe7e00 0x5d7f3e0000ff3f00

def z976 : W := mkw 0x04042c1288000000 0x0202160944000000 0x140e1cff9c000000 0x0a070e7fce000000

def z977 : W := mkw 0xc202004907fffff8 0x6101002483fffffc 0x2200000003fffff9 0x1100000001fffffc

def z978 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0x45ffe3fffc000000 0x22fff1fffe000000

def z979 : W := mkw 0x11d943a450000000 0x08eca1d228000000 0xd5fe63ff1c000000 0x6aff31ff8e000000

def z980 : W := mkw 0x06062c538ce03510 0x03031629c6701a88 0xbe8e7cff9df07e00 0x5f473e7fcef83f00

def z981 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0x0e8e7cff9dc07f99 0x07473e7fcee03fcc

def z982 : W := mkw 0x0020900800168aaa 0x00104804000b4555 0xff719f00e23f8fff 0xffb8cf80711fc7ff

def z983 : W := mkw 0x51db43ed03fb41e0 0x28eda1f681fda0f0 0xf5fe63ff03fe71e0 0x7aff31ff81ff38f0

def z984 : W := mkw 0x04042c1288000000 0x0202160944000000 0xbe8e7cff9c000199 0x5f473e7fce0000cc

def z985 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0x6b719f00e23f8fff 0xb5b8cf80711fc7ff

def z986 : W := mkw 0x9dfdffb6f80c8800 0xcefeffdb7c064400 0xddfffffffc0e0000 0x6efffffffe070000

def z987 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xddfffffffc0001ff 0xeefffffffe0000ff

def z988 : W := mkw 0x51d803ac031a00e0 0x28ec01d6018d0070 0xf5fe03ff023e01e0 0x7aff01ff811f00f0

def z989 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xfffffffffdc07000 0x7ffffffffee03800

def z990 : W := mkw 0x0030912820168aaa 0x00184894100b4555 0xfb719f00623f8fff 0xfdb8cf80311fc7ff

def z991 : W := mkw 0x71da03ed57fa11f4 0x38ed01f6abfd08fa 0xfffe63fffffe71ff 0xffff31ffffff38ff

def z992 : W := mkw 0x06062c5b8cf237ba 0x0303162dc6791bdd 0xbe8e7cff9df07fff 0xdf473e7fcef83fff

def z993 : W := mkw 0x51da03ed07fa11f0 0x28ed01f683fd08f8 0xf7fe03ff03fe71f9 0x7bff01ff81ff38fc

def z994 : W := mkw 0x0202004904f6bfba 0x01010024827b5fdd 0x2200000001fe7f99 0x1100000000ff3fcc

def z995 : W := mkw 0x11d803ec035201e0 0x08ec01f601a900f0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z996 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0x14fe7ffffc000000 0x0a7f3ffffe000000

def z997 : W := mkw 0x8c25fc128805ec00 0x4612fe094402f600 0x0a01fc009c01fe00 0x0500fe004e00ff00

def z998 : W := mkw 0x0630953ba8168aaa 0x03184a9dd40b4555 0xff719f3fe23f8fff 0xffb8cf9ff11fc7ff

def z999 : W := mkw 0x6002004907fb51f4 0x3001002483fda8fa 0x2000000003fe71e0 0x1000000001ff38f0

def z1000 : W := mkw 0x01cf680003a96400 0x00e7b40001d4b200 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z1001 : W := mkw 0x0dfdfd32a8000000 0x06fefe9954000000 0xddfffffffc000000 0x6efffffffe000000

def z1002 : W := mkw 0x01ca02c903f801c0 0x00e5016481fc00e0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z1003 : W := mkw 0x51db43ad50ba00a0 0x28eda1d6a85d0050 0xddffe3fffc3e0000 0x6efff1fffe1f0000

def z1004 : W := mkw 0xa9effa8053adec44 0x54f7fd4029d6f622 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z1005 : W := mkw 0x219343e957f351f4 0x10c9a1f4abf9a8fa 0xffffe3fffffff1ff 0xfffff1fffffff8ff

def z1006 : W := mkw 0xa9effa8053adec44 0x54f7fd4029d6f622 0xffffffc0fffffe66 0xffffffe07fffff33

def z1007 : W := mkw 0xbdcf6ac65fe97554 0xdee7b5632ff4baaa 0x008e60c71dc07000 0x004730638ee03800

def z1008 : W := mkw 0x04056c12d8000000 0x0202b6096c000000 0x9c8ffcfffc000000 0x4e47fe7ffe000000

def z1009 : W := mkw 0x6202004907fb77fc 0x3101002483fdbbfe 0x2200000003ffffff 0x9100000001ffffff

def z1010 : W := mkw 0x8e7ebd3ba8beaeaa 0x473f5e9dd45f5755 0x107e1c3f003e0e00 0x083f0e1f801f0700

def z1011 : W := mkw 0x1dfdffb6f8020022 0x8efeffdb7c010011 0xddfffffffc000066 0xeefffffffe000033

def z1012 : W := mkw 0x71db43ed53fb41e4 0x38eda1f6a9fda0f2 0xfdffe3ffffff81e6 0xfefff1ffffffc0f3

def z1013 : W := mkw 0x4002004907fa11f0 0x2001002483fd08f8 0x2200000003fe71f9 0x1100000001ff38fc

def z1014 : W := mkw 0x261007fbfc5213fe 0x130803fdfe2909ff 0x040003fffc0001ff 0x820001fffe0000ff

def z1015 : W := mkw 0x0400041288000000 0x0200020944000000 0x948e00ff9c000000 0x4a47007fce000000

def z1016 : W := mkw 0x51db43ed03fb41e0 0x28eda1f681fda0f0 0xf5ff83ff03ff81e0 0x7affc1ff81ffc0f0

def z1017 : W := mkw 0x15dc2fb6f8000000 0x8aee17db7c000000 0xddfe7ffffc000000 0x6eff3ffffe000000

def z1018 : W := mkw 0x04042c12f8000000 0x820216097c000000 0x9c8e7cfffc000000 0x4e473e7ffe000000

def z1019 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xd9fffcff1c000000 0x6cfffe7f8e000000

def z1020 : W := mkw 0xe002004907fffdf4 0x7001002483fffefa 0x2200000003ffffff 0x9100000001ffffff

def z1021 : W := mkw 0x8202004904fcbf98 0x41010024827e5fcc 0x2200000001fe7f99 0x1100000000ff3fcc

def z1022 : W := mkw 0x89effa8003adec40 0x44f7fd4001d6f620 0xfbffff0003fffe60 0x7dffff8001ffff30

def z1023 : W := mkw 0x0da5fe92f8000000 0x86d2ff497c000000 0xdd8ffffffc000000 0x6ec7fffffe000000

def z1024 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0x6371830063fff1ff 0xb1b8c18031fff8ff

def z1025 : W := mkw 0x11d803ac001200a0 0x08ec01d600090050 0xd5fe03ff003e0000 0x6aff01ff801f0000

def z1026 : W := mkw 0x0202045984f03798 0x0101022cc2781bcc 0x2a001c0081f07f99 0x15000e0040f83fcc

def z1027 : W := mkw 0x71da03ed57fa11f4 0x38ed01f6abfd08fa 0xffff83ffffff81ff 0xffffc1ffffffc0ff

def z1028 : W := mkw 0x8bebd04907fdff98 0x45f5e82483feffcc 0x6371800003ffff99 0x31b8c00001ffffcc

def z1029 : W := mkw 0x14142fb688000000 0x0a0a17db44000000 0x9c8e7fff9c000000 0x4e473fffce000000

def z1030 : W := mkw 0x81a3d00003adec00 0x40d1e80001d6f600 0xfbf1fc0003fffe00 0x7df8fe0001ffff00

def z1031 : W := mkw 0x019203e903f201e0 0x00c901f481f900f0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z1032 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0x14fe03ff01fe01e0 0x0a7f01ff80ff00f0

def z1033 : W := mkw 0x5dfdffb6fb080040 0xaefeffdb7d840020 0xddfffffffc000000 0x6efffffffe000000

def z1034 : W := mkw 0x51ca02cd03f801c0 0x28e5016681fc00e0 0xf5fe00ff03fe0180 0x7aff007f81ff00c0

def z1035 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0xb48e7cff1df07f80 0x5a473e7f8ef83fc0

def z1036 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xfffffcff03fffe00 0x7ffffe7f81ffff00

def z1037 : W := mkw 0x81ea900003adec00 0x40f5480001d6f600 0xfbff9c0003fffe00 0x7dffce0001ffff00

def z1038 : W := mkw 0x1dfdfba658000000 0x8efefdd32c000000 0xddffffff1c000000 0x6effffff8e000000

def z1039 : W := mkw 0xd835fbed0057ede0 0x6c1afdf6802bf6f0 0x0e01ffff0001ffe0 0x0700ffff8000fff0

def z1040 : W := mkw 0x01ebd00003adc800 0x00f5e80001d6e400 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z1041 : W := mkw 0x15d803a658000000 0x8aec01d32c000000 0xd5fe03ff1c000000 0x6aff01ff8e000000

def z1042 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xfdfe63ff9ffe01e0 0x7eff31ffcfff00f0

def z1043 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xfdfffffffe0001e0 0x7effffffff0000f0

def z1044 : W := mkw 0x9dfdffb6f805ee0a 0xcefeffdb7c02f705 0xdffffffffc01fe1f 0xeffffffffe00ff0f

def z1045 : W := mkw 0x505a016d03fa01e0 0x282d00b681fd00f0 0xf57e033f03fe01e0 0x7abf019f81ff00f0

def z1046 : W := mkw 0x1dfdffb6f8048800 0x8efeffdb7c024400 0xfffffffffe3f8fff 0xffffffffff1fc7ff

def z1047 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0xf7ff83ff63fff1ff 0xfbffc1ffb1fff8ff

def z1048 : W := mkw 0x71da03ed07fa11f4 0x38ed01f683fd08fa 0xf5fe03ff03fe01ff 0xfaff01ff81ff00ff

def z1049 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0x51fffc0003fffe00 0x28fffe0001ffff00

def z1050 : W := mkw 0x51da03ad03ba00a0 0x28ed01d681dd0050 0xf5fe03ff03fe0000 0x7aff01ff81ff0000

def z1051 : W := mkw 0x04042c1288000208 0x0202160944000104 0x9e8e7cff9c000e19 0x4f473e7fce00070c

def z1052 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0xfff1fff8fe3f8fff 0xfff8fffc7f1fc7ff

def z1053 : W := mkw 0x51da016d03fa01e0 0x28ed00b681fd00f0 0xf1fe003f03fe01e0 0x78ff001f81ff00f0

def z1054 : W := mkw 0x06062c1b88b02688 0x0303160dc4581344 0xbe8e7cff9df07e00 0x5f473e7fcef83f00

def z1055 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xddfffffffe018066 0xeeffffffff00c033

def z1056 : W := mkw 0x71db43ad53bb40e4 0x38eda1d6a9dda072 0x517f833f623f8066 0xa8bfc19fb11fc033

def z1057 : W := mkw 0x1dfdffb6fb014000 0x8efeffdb7d80a000 0xddfffffffdc07000 0x6efffffffee03800

def z1058 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0x45fe03ff03ce01e0 0x22ff01ff81e700f0

def z1059 : W := mkw 0x505a016d00fa01a0 0x282d00b6807d00d0 0x10fe00ff01fe0000 0x087f007f80ff0000

def z1060 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0xbe8e7ffffdf07fff 0xdf473ffffef83fff

def z1061 : W := mkw 0x11d803a400020020 0x08ec01d200010010 0xd5fe03ff020e0060 0x6aff01ff81070030

def z1062 : W := mkw 0x505a012d00ba00a0 0x282d0096805d0050 0xb47e003f003e0180 0x5a3f001f801f00c0

def z1063 : W := mkw 0x1dfdffb6f8048800 0x8efeffdb7c024400 0xdffffffffc018e00 0x6ffffffffe00c700

def z1064 : W := mkw 0x89eff80073adec00 0xc4f7fc0039d6f600 0xfbfffc0063fffe00 0x7dfffe0031ffff00

def z1065 : W := mkw 0x1dfdffb6f8020020 0x8efeffdb7c010010 0xddfffffffe0e0060 0x6effffffff070030

def z1066 : W := mkw 0x8c25fc12f804ac00 0xc612fe097c025600 0x0801fc00fc000e00 0x0400fe007e000700

def z1067 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0x51fe03ff03fe0060 0x28ff01ff81ff0030

def z1068 : W := mkw 0xd9db43ed03fb41e0 0x6ceda1f681fda0f0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z1069 : W := mkw 0x51da03ad03ba00e0 0x28ed01d681dd0070 0xf57e033f023e01e0 0x7abf019f811f00f0

def z1070 : W := mkw 0x6002004907ffdbfe 0x3001002483ffedff 0x2200000003ffffff 0x9100000001ffffff

def z1071 : W := mkw 0x8202004907ffffba 0x4101002483ffffdd 0x2200000003ffffff 0x9100000001ffffff

def z1072 : W := mkw 0x505a03ad00ba00a0 0x282d01d6805d0050 0x147e03ff003e0000 0x0a3f01ff801f0000

def z1073 : W := mkw 0x505a016d00fa01e0 0x282d00b6807d00f0 0x107e003f003e01e0 0x083f001f801f00f0

def z1074 : W := mkw 0x0006280000a02400 0x0003140000501200 0xfbfe7c0003fe7e00 0x7dff3e0001ff3f00

def z1075 : W := mkw 0x0202004904f4bf9a 0x01010024827a5fcd 0x2200000001f1ff9f 0x9100000000f8ffcf

def z1076 : W := mkw 0x51da03ed03fa25e0 0x28ed01f681fd12f0 0xf7fe03ff03fe7fe0 0x7bff01ff81ff3ff0

def z1077 : W := mkw 0x20100578a45213fe 0x100802bc522909ff 0x04000338e00001ff 0x8200019c700000ff

def z1078 : W := mkw 0x0424bc12a8048a0a 0x02125e0954024505 0x0a01fc00fc018e1f 0x8500fe007e00c70f

def z1079 : W := mkw 0x73db43ed57fb77fc 0x39eda1f6abfdbbfe 0xffffe3ffffffffff 0xfffff1ffffffffff

def z1080 : W := mkw 0x39c942c457415154 0x9ce4a1622ba0a8aa 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z1081 : W := mkw 0x51da03ad00ba00a0 0x28ed01d6805d0050 0x10fe00ff003e0000 0x087f007f801f0000

def z1082 : W := mkw 0x1dfdffb6f8048800 0x8efeffdb7c024400 0xddfffffffc3e0e00 0x6efffffffe1f0700

def z1083 : W := mkw 0xd1da03ed03fb65e0 0x68ed01f681fdb2f0 0xf5fe03ff03fe71e0 0x7aff01ff81ff38f0

def z1084 : W := mkw 0x3dfdffb6fb014044 0x9efeffdb7d80a022 0xfffffffffe0181ff 0xffffffffff00c0ff

def z1085 : W := mkw 0x89effa8053adec00 0x44f7fd4029d6f600 0xfbfffcc01ffffe00 0x7dfffe600fffff00

def z1086 : W := mkw 0x00309128001688a0 0x00184894000b4450 0xff719f38e23f8fff 0xffb8cf9c711fc7ff

def z1087 : W := mkw 0x1dfdffb6f8068822 0x8efeffdb7c034411 0xddfffffffc0e0000 0x6efffffffe070000

def z1088 : W := mkw 0x99effa8453adec00 0xccf7fd4229d6f600 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z1089 : W := mkw 0x0383404907f17798 0x01c1a02483f8bbcc 0xeb81e00003f1ff99 0x75c0f00001f8ffcc

def z1090 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0xfff1ff38e3ffffff 0xfff8ff9c71ffffff

def z1091 : W := mkw 0x505a03ed00fa01e0 0x282d01f6807d00f0 0xf57e03ff023e01e0 0x7abf01ff811f00f0

def z1092 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0xffffe3ff1ffff1e0 0x7ffff1ff8ffff8f0

def z1093 : W := mkw 0x1dedfe96f8000000 0x8ef6ff4b7c000000 0x9c8ffcfffc000000 0x4e47fe7ffe000000

def z1094 : W := mkw 0x11d943ac501200a0 0x08eca1d628090050 0xffffe3fffe3f81ff 0xfffff1ffff1fc0ff

def z1095 : W := mkw 0x0202004904f03798 0x0101002482781bcc 0xae00000081f07f99 0x5700000040f83fcc

def z1096 : W := mkw 0x561007fffc5213f8 0xab0803fffe2909fc 0x040003fffc0001f9 0x020001fffe0000fc

def z1097 : W := mkw 0x0022900000a4ac00 0x0011480000525600 0xfb719c0003fffe00 0x7db8ce0001ffff00

def z1098 : W := mkw 0x89eeb80003adec00 0x44f75c0001d6f600 0xf3fe1c0003fffe00 0x79ff0e0001ffff00

def z1099 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0x18fffcfffc000000 0x0c7ffe7ffe000000

def z1100 : W := mkw 0x505a012d00ba00a0 0x282d0096805d0050 0xf17e003f023e0000 0x78bf001f811f0000

def z1101 : W := mkw 0x8e25fc12fc05fe18 0xc712fe097e02ff0c 0x0a01fc00fc01fe19 0x0500fe007e00ff0c

def z1102 : W := mkw 0x0232916924f6bfba 0x011948b4927b5fdd 0x6371830063ffffff 0xb1b8c18031ffffff

def z1103 : W := mkw 0x0c35fd32f8000000 0x861afe997c000000 0xddfffffffc000000 0x6efffffffe000000

def z1104 : W := mkw 0x77cf6ac75fe97554 0x3be7b563aff4baaa 0x008e60c71dc07000 0x004730638ee03800

def z1105 : W := mkw 0x53da03ed07fa37f8 0x29ed01f683fd1bfc 0xfffe63ff9ffe7ff9 0x7fff31ffcfff3ffc

def z1106 : W := mkw 0x0000000000000000 0x0000000000000000 0x9c8e60ff9c000000 0x4e47307fce000000

def z1107 : W := mkw 0x11da03ac03ba00a0 0x08ed01d601dd0050 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z1108 : W := mkw 0x06062c5bacf0379a 0x0303162dd6781bcd 0xbe8e7cfffdf07f9f 0xdf473e7ffef83fcf

def z1109 : W := mkw 0x71da03ed07fb51f4 0x38ed01f683fda8fa 0xfffe63ff9ffff1ff 0xffff31ffcffff8ff

def z1110 : W := mkw 0x9dfdffb6fb05ec00 0xcefeffdb7d82f600 0xffffffffffc1fe00 0x7fffffffffe0ff00

def z1111 : W := mkw 0x1dfdffb6fb05c800 0x8efeffdb7d82e400 0xfffffffffffffe00 0x7fffffffffffff00

def z1112 : W := mkw 0x1dcd6e96d8000000 0x8ee6b74b6c000000 0x048e60ff9c000000 0x0247307fce000000

def z1113 : W := mkw 0x1dedfe96d8000000 0x8ef6ff4b6c000000 0xddfffcff9c000000 0x6efffe7fce000000

def z1114 : W := mkw 0x0202004904f237ba 0x0101002482791bdd 0x2200000001f07fff 0x9100000000f83fff

def z1115 : W := mkw 0x51da03ed73fa01e0 0xa8ed01f6b9fd00f0 0xf5fe03ff63fe01e0 0x7aff01ffb1ff00f0

def z1116 : W := mkw 0x341007fefc5213fe 0x9a0803ff7e2909ff 0x040003fffc0001ff 0x820001fffe0000ff

def z1117 : W := mkw 0x51db43ed53fa01e0 0x28eda1f6a9fd00f0 0xf5fe63ff1ffe01e0 0x7aff31ff8fff00f0

def z1118 : W := mkw 0x1ddd6fb6f8000000 0x8eeeb7db7c000000 0x9c8e7ffffc000000 0x4e473ffffe000000

def z1119 : W := mkw 0x718142c557415154 0x38c0a162aba0a8aa 0xef81e3c7ffc1f1ff 0xf7c0f1e3ffe0f8ff

def z1120 : W := mkw 0x1c7dfd36f8000000 0x8e3efe9b7c000000 0x9cfffcfffc000000 0x4e7ffe7ffe000000

def z1121 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0x557f9ffffc000000 0x2abfcffffe000000

def z1122 : W := mkw 0x89ebd00003adec00 0x44f5e80001d6f600 0xfb719c0003fffe00 0x7db8ce0001ffff00

def z1123 : W := mkw 0x89effa8003adec00 0x44f7fd4001d6f600 0xffffffc003fffe00 0x7fffffe001ffff00

def z1124 : W := mkw 0x2001404054415114 0x1000a0202a20a88a 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z1125 : W := mkw 0x8feff8030badec00 0x47f7fc0185d6f600 0xfbfffc0703fffe00 0x7dfffe0381ffff00

def z1126 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0x10fe60ff1dfe7000 0x087f307f8eff3800

def z1127 : W := mkw 0x05856c128b014000 0x02c2b6094580a000 0xff8ffcff9fc1f000 0x7fc7fe7fcfe0f800

def z1128 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0xff8fe3ffffc1f1ff 0xffc7f1ffffe0f8ff

def z1129 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0x6b01e300ffc1f1ff 0xb580f1807fe0f8ff

def z1130 : W := mkw 0x0dcd6c1288000000 0x06e6b60944000000 0x9c8e7cff9c000000 0x4e473e7fce000000

def z1131 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0x6b71fc0003fffe00 0x35b8fe0001ffff00

def z1132 : W := mkw 0x71da03ed53fa01e4 0x38ed01f6a9fd00f2 0xf5fe03ff63fe01e6 0xfaff01ffb1ff00f3

def z1133 : W := mkw 0x5610057f8c5213b8 0x2b0802bfc62909dc 0x040000ff9c000199 0x0200007fce0000cc

def z1134 : W := mkw 0x2002004907f151d4 0x1001002483f8a8ea 0x2200000003f1f1ff 0x9100000001f8f8ff

def z1135 : W := mkw 0x51db43ed03fb41e0 0x28eda1f681fda0f0 0xffffe3ffe3fff1ff 0xfffff1fff1fff8ff

def z1136 : W := mkw 0x105a012400a80000 0x082d009200540000 0x107e003f003e0000 0x083f001f801f0000

def z1137 : W := mkw 0x89a5f8000305ec00 0x44d2fc000182f600 0xfbf1fc0003fffe00 0x7df8fe0001ffff00

def z1138 : W := mkw 0x51d803ed005201e0 0x28ec01f6802900f0 0xf5fe03ff023e01e0 0x7aff01ff811f00f0

def z1139 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0xf5ffe3ff7ffff1e6 0xfafff1ffbffff8f3

def z1140 : W := mkw 0x202092c054449954 0x101049602a224caa 0xff719fc0fe3f8fff 0xffb8cfe07f1fc7ff

def z1141 : W := mkw 0x8202004904f5ff98 0x41010024827affcc 0x2200000001f1ff99 0x1100000000f8ffcc

def z1142 : W := mkw 0x501203ed00f201e0 0x280901f6807900f0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z1143 : W := mkw 0x1dfdffb6f8048a0a 0x8efeffdb7c024505 0xfffffffffe018fff 0xffffffffff00c7ff

def z1144 : W := mkw 0x886eb80003adec00 0x44375c0001d6f600 0xbafe7c0003fffe00 0x5d7f3e0001ffff00

def z1145 : W := mkw 0x2000004007415154 0x1000002003a0a8aa 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z1146 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0x9cfe7cff9c000000 0x4e7f3e7fce000000

def z1147 : W := mkw 0x9deffa865badec00 0xcef7fd432dd6f600 0xffffffc7fffffe00 0x7fffffe3ffffff00

def z1148 : W := mkw 0x00309538a0168aaa 0x00184a9c500b4555 0xffff9fffe23f8fff 0xffffcffff11fc7ff

def z1149 : W := mkw 0x0202004907f83798 0x0101002483fc1bcc 0x2200000003fe7f99 0x1100000001ff3fcc

def z1150 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0xfffe63ff9ffe71f9 0x7fff31ffcfff38fc

def z1151 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xffffff0003ffffe0 0x7fffff8001fffff0

def z1152 : W := mkw 0x0c056c12d8000000 0x8602b6096c000000 0x9c8e7cff9c000000 0x4e473e7fce000000

def z1153 : W := mkw 0x4202004907fa35f0 0x2101002483fd1af8 0x2000000003fe71e0 0x1000000001ff38f0

def z1154 : W := mkw 0x8c25fc12f805ee0a 0xc612fe097c02f705 0x0a01fc00fc01fe1f 0x8500fe007e00ff0f

def z1155 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xfbfffc0003ffffff 0xfdfffe0001ffffff

def z1156 : W := mkw 0x9dfdffb6f8016400 0xcefeffdb7c00b200 0xddfffffffc007000 0x6efffffffe003800

def z1157 : W := mkw 0x0c25fc12f8048a0a 0x8612fe097c024505 0x0801fc00fc000e00 0x0400fe007e000700

def z1158 : W := mkw 0x1dfdffb6f8048802 0x8efeffdb7c024401 0xddfffffffc018006 0xeefffffffe00c003

def z1159 : W := mkw 0x505a012d00ba00a0 0x282d0096805d0050 0xd57e033f003e0000 0x6abf019f801f0000

def z1160 : W := mkw 0x5dfdffb6fb0e8862 0xaefeffdb7d874431 0xddfffffffe0f8066 0xeeffffffff07c033

def z1161 : W := mkw 0x1dcd6e96d8000000 0x8ee6b74b6c000000 0xdd8ffffffc000000 0x6ec7fffffe000000

def z1162 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0x148e7cff9df07f99 0x0a473e7fcef83fcc

def z1163 : W := mkw 0x3dfdffb6fb07c866 0x9efeffdb7d83e433 0xddfffffffe0f8066 0xeeffffffff07c033

def z1164 : W := mkw 0x218142c057415154 0x10c0a1602ba0a8aa 0x0e81e3c0fdc1f1ff 0x8740f1e07ee0f8ff

def z1165 : W := mkw 0x4202004907febffa 0x2101002483ff5ffd 0x2200000003ffffff 0x9100000001ffffff

def z1166 : W := mkw 0x0610057bac5213ba 0x030802bdd62909dd 0x040000ff9c000199 0x0200007fce0000cc

def z1167 : W := mkw 0x53da03ed07fa13f8 0x29ed01f683fd09fc 0xf5fe03ff03fe01f9 0x7aff01ff81ff00fc

def z1168 : W := mkw 0x1df9d7b6f8000000 0x8efcebdb7c000000 0xd5ff83fffc000000 0x6affc1fffe000000

def z1169 : W := mkw 0x0202004907f17798 0x0101002483f8bbcc 0x2200000003f1ff99 0x1100000001f8ffcc

def z1170 : W := mkw 0x8026b80003adec00 0x40135c0001d6f600 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z1171 : W := mkw 0x51da03ed07fa11f0 0x28ed01f683fd08f8 0xf5fe63ff1ffe71e0 0x7aff31ff8fff38f0

def z1172 : W := mkw 0x51da03ed03fa03ea 0x28ed01f681fd01f5 0xf5fe03ff03fe01ff 0xfaff01ff81ff00ff

def z1173 : W := mkw 0x51da012d00ba00a0 0x28ed0096805d0050 0xd1fe003f003e0000 0x68ff001f801f0000

def z1174 : W := mkw 0x0222904904f4bf98 0x01114824827a5fcc 0xfb719c0003ffff99 0x7db8ce0001ffffcc

def z1175 : W := mkw 0x15956fb6f8000000 0x8acab7db7c000000 0xdd8ffffffc000000 0x6ec7fffffe000000

def z1176 : W := mkw 0xbdfdffb6fb0dc844 0xdefeffdb7d86e422 0xddfffffffe0f8066 0xeeffffffff07c033

def z1177 : W := mkw 0x0434bd32a8068822 0x021a5e9954034411 0xddfffffffe0f8066 0xeeffffffff07c033

def z1178 : W := mkw 0x9dfdffb6fb0dc800 0xcefeffdb7d86e400 0xfffffffffe3f8e00 0x7fffffffff1fc700

def z1179 : W := mkw 0x1ddd6fb6f8000000 0x8eeeb7db7c000000 0xcd8fe3fffc000000 0x66c7f1fffe000000

def z1180 : W := mkw 0x9dfdffb6fb0fc822 0xcefeffdb7d87e411 0xddfffffffe0f8066 0xeeffffffff07c033

def z1181 : W := mkw 0x0c24bc12a8048a0a 0x86125e0954024505 0x0a019c00e0018e1f 0x8500ce007000c70f

def z1182 : W := mkw 0x1dfdffb6f8000208 0x8efeffdb7c000104 0xdffffffffc000e19 0x6ffffffffe00070c

def z1183 : W := mkw 0x886eb80003adec00 0x44375c0001d6f600 0xfb7f9c0003fffe00 0x7dbfce0001ffff00

def z1184 : W := mkw 0x0012012900b200a0 0x0009009480590050 0xf57e033f023e01e0 0x7abf019f811f00f0

def z1185 : W := mkw 0x89eff80023adec02 0x44f7fc0011d6f601 0xfbfffc0063fffe06 0xfdfffe0031ffff03

def z1186 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0xff8ffffffdf07f99 0x7fc7fffffef83fcc

def z1187 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0xf7fe63ff1ffff1ff 0xfbff31ff8ffff8ff

def z1188 : W := mkw 0x0181404007415110 0x00c0a02003a0a888 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z1189 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xbafe7c0001fe7e00 0x5d7f3e0000ff3f00

def z1190 : W := mkw 0xd9eff80503adec00 0x6cf7fc0281d6f600 0xfbfffc0703fffe00 0x7dfffe0381ffff00

def z1191 : W := mkw 0x04142d3288000000 0x020a169944000000 0xddfe7fff9c000000 0x6eff3fffce000000

def z1192 : W := mkw 0x018002c007401150 0x00c0016003a008a8 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z1193 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0xfdffe3fffffe71e0 0x7efff1ffffff38f0

def z1194 : W := mkw 0x525a012d00ba26a8 0x292d0096805d1354 0x107e003f003e0e00 0x083f001f801f0700

def z1195 : W := mkw 0x002090000305c800 0x001048000182e400 0xfb719c0003fffe00 0x7db8ce0001ffff00

def z1196 : W := mkw 0x1dfdfba678000000 0x8efefdd33c000000 0xd5ffe3ff7c000000 0x6afff1ffbe000000

def z1197 : W := mkw 0x8e25fc128805ee08 0x4712fe094402f704 0x0a01fc000001fe00 0x0500fe000000ff00

def z1198 : W := mkw 0xac25fc12fc05fc14 0xd612fe097e02fe0a 0x0a01fc00fc01fe1f 0x8500fe007e00ff0f

def z1199 : W := mkw 0x04042c1288000000 0x0202160944000000 0x048e60ff9c000000 0x0247307fce000000

def z1200 : W := mkw 0x505a012d00ba00a0 0x282d0096805d0050 0x307e003f023e01e0 0x183f001f811f00f0

def z1201 : W := mkw 0x8a27f84904f5ff98 0x4513fc24827affcc 0x2a01fc0001f1ff99 0x1500fe0000f8ffcc

def z1202 : W := mkw 0x89effa8053adec00 0x44f7fd4029d6f600 0xfbffff0063fffe00 0x7dffff8031ffff00

def z1203 : W := mkw 0x51da03ed03fb41e0 0x28ed01f681fda0f0 0xf7fe03ff03fff1e0 0x7bff01ff81fff8f0

def z1204 : W := mkw 0x15fcbfb6a8000000 0x0afe5fdb54000000 0xddfffffffc000000 0x6efffffffe000000

def z1205 : W := mkw 0x2c25fc12fc05da1e 0x9612fe097e02ed0f 0x0a01fc00fc01fe1f 0x8500fe007e00ff0f

def z1206 : W := mkw 0x5dfdffb6f8020060 0xaefeffdb7c010030 0xddfffffffc000060 0x6efffffffe000030

def z1207 : W := mkw 0x51db43ed03fa01e0 0x28eda1f681fd00f0 0xfdffe3ff03fe01e0 0x7efff1ff81ff00f0

def z1208 : W := mkw 0x1c7cbfb6f8000000 0x8e3e5fdb7c000000 0x107e1cff1c000000 0x083f0e7f8e000000

def z1209 : W := mkw 0x1dfdffb6fb000000 0x8efeffdb7d800000 0xfdffffffffc00000 0x7effffffffe00000

def z1210 : W := mkw 0x505a016d00fa01a0 0x282d00b6807d00d0 0x307e003f01fe0180 0x183f001f80ff00c0

def z1211 : W := mkw 0x8da5fe92fb05ec00 0xc6d2ff497d82f600 0xef81ffc0ffc1fe00 0x77c0ffe07fe0ff00

def z1212 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0x328e7cff1df07f99 0x19473e7f8ef83fcc

def z1213 : W := mkw 0x018142c054401110 0x00c0a1602a200888 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z1214 : W := mkw 0x1dfdffb6f8048800 0x8efeffdb7c024400 0xddfffffffe0f8000 0x6effffffff07c000

def z1215 : W := mkw 0x886eb80000acac00 0x44375c0000565600 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z1216 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0x717e033f03fe01e0 0x38bf019f81ff00f0

def z1217 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0xf5fe63fffffe71ff 0xfaff31ffffff38ff

def z1218 : W := mkw 0x04042c1288000000 0x0202160944000000 0xdd8ffffffc000000 0x6ec7fffffe000000

def z1219 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0x22001c0001f07f99 0x11000e0000f83fcc

def z1220 : W := mkw 0x14142fb6f8000000 0x8a0a17db7c000000 0x048e63fffc000000 0x024731fffe000000

def z1221 : W := mkw 0x81ce280003adec00 0x40e7140001d6f600 0xfbfe7c0003fffe00 0x7dff3e0001ffff00

def z1222 : W := mkw 0x05842e9288000000 0x02c2174944000000 0xdd8e7fff9c000000 0x6ec73fffce000000

def z1223 : W := mkw 0x05cc2c1288000000 0x02e6160944000000 0xddfe7cff9c000000 0x6eff3e7fce000000

def z1224 : W := mkw 0x561007ffac5213fa 0x2b0803ffd62909fd 0x040003fffc0001ff 0x820001fffe0000ff

def z1225 : W := mkw 0x0202004904f03798 0x0101002482781bcc 0xba001c0001f07f99 0x5d000e0000f83fcc

def z1226 : W := mkw 0x8e25fc12ac05fe1a 0x4712fe095602ff0d 0x0a01fc00fc01fe1f 0x8500fe007e00ff0f

def z1227 : W := mkw 0x1ddd6fb6d8000000 0x8eeeb7db6c000000 0xddfe7fff9c000000 0x6eff3fffce000000

def z1228 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0xbe8ffcfffdf1ff9f 0xdf47fe7ffef8ffcf

def z1229 : W := mkw 0x0202004907f037d8 0x0101002483f81bec 0x2200000003f07ff9 0x1100000001f83ffc

def z1230 : W := mkw 0x0624bc128c04be18 0x03125e0946025f0c 0x0a01fc009c01fe19 0x0500fe004e00ff0c

def z1231 : W := mkw 0x0624bc12a804ae0a 0x03125e0954025705 0x0a019c00e0018e1f 0x8500ce007000c70f

def z1232 : W := mkw 0x1dfdffb6f8068a2a 0x8efeffdb7c034515 0xdffffffffe0f8e7f 0xefffffffff07c73f

def z1233 : W := mkw 0x0020941880148a88 0x00104a0c400a4544 0xff719f38e23f8fff 0xffb8cf9c711fc7ff

def z1234 : W := mkw 0x26062c5b8cf037dc 0x1303162dc6781bee 0xbe8e7cff9df07fff 0xdf473e7fcef83fff

def z1235 : W := mkw 0x11d803a403080000 0x08ec01d201840000 0xd5fe03ff020e0000 0x6aff01ff81070000

def z1236 : W := mkw 0x1dfdffb6fb080000 0x8efeffdb7d840000 0xddfffffffe0e0000 0x6effffffff070000

def z1237 : W := mkw 0x0006284904f03590 0x0003142482781ac8 0xbe8e7cff9df07f99 0x5f473e7fcef83fcc

def z1238 : W := mkw 0x1c7cbd36a8000000 0x8e3e5e9b54000000 0x10fe7cff1c000000 0x087f3e7f8e000000

def z1239 : W := mkw 0x19f9d3a470000000 0x8cfce9d238000000 0xddffe3fffc000000 0x6efff1fffe000000

def z1240 : W := mkw 0x89eff80053adec00 0x44f7fc0029d6f600 0xfbfffc00fffffe00 0x7dfffe007fffff00

def z1241 : W := mkw 0xddfdffb6fb0fc860 0xeefeffdb7d87e430 0xddfffffffe0f8060 0x6effffffff07c030

def z1242 : W := mkw 0x05b5ffb2f8000000 0x02daffd97c000000 0xddfffffffc000000 0x6efffffffe000000

def z1243 : W := mkw 0x886eb80003adec00 0x44375c0001d6f600 0x107e1c0001fe7e00 0x083f0e0000ff3f00

def z1244 : W := mkw 0x1c7cbfb6f8000000 0x8e3e5fdb7c000000 0x9cfe7ffffc000000 0x4e7f3ffffe000000

def z1245 : W := mkw 0x51da03ed00fa01e0 0x28ed01f6807d00f0 0xd5fe03ff003e01e0 0x6aff01ff801f00f0

def z1246 : W := mkw 0x51da012d03ba00a0 0x28ed009681dd0050 0xf5fe033f03fe01e0 0x7aff019f81ff00f0

def z1247 : W := mkw 0x53da03ed03fa27e8 0x29ed01f681fd13f4 0xf5fe03ff03fe0fe0 0x7aff01ff81ff07f0

def z1248 : W := mkw 0x89eff80000acac00 0x44f7fc0000565600 0xfbfffc0001fe7e00 0x7dfffe0000ff3f00

def z1249 : W := mkw 0xafcf6ac35fe97554 0x57e7b561aff4baaa 0x008e60c71dc07000 0x004730638ee03800

def z1250 : W := mkw 0x1dfdffb6f8014000 0x8efeffdb7c00a000 0xdffffffffc01f000 0x6ffffffffe00f800

def z1251 : W := mkw 0x71da03ed03fb41e4 0x38ed01f681fda0f2 0xf5fe03ff03ff81e6 0xfaff01ff81ffc0f3

def z1252 : W := mkw 0x2da5fed2ff45db5e 0x96d2ff697fa2edaf 0xef81ffc0ffc1ffff 0xf7c0ffe07fe0ffff

def z1253 : W := mkw 0x8827f80003adec00 0x4413fc0001d6f600 0xfb71fc0003fffe00 0x7db8fe0001ffff00

def z1254 : W := mkw 0xafa5fed2df45ff5c 0x57d2ff696fa2ffae 0xef81ffc0ffc1ffff 0xf7c0ffe07fe0ffff

def z1255 : W := mkw 0xf9f9d3a4530fc864 0x7cfce9d22987e432 0x41718300620f8066 0xa0b8c1803107c033

def z1256 : W := mkw 0x1dfdffb6fb000040 0x8efeffdb7d800020 0xddfffffffe000060 0x6effffffff000030

def z1257 : W := mkw 0x0c6cbc1288000000 0x06365e0944000000 0x9cfe7cff9c000000 0x4e7f3e7fce000000

def z1258 : W := mkw 0xa9effa8053adec44 0x54f7fd4029d6f622 0xffffff00e3ffffff 0xffffff8071ffffff

def z1259 : W := mkw 0x1dfdffb6fb014000 0x8efeffdb7d80a000 0xffffffffffc1f1ff 0xffffffffffe0f8ff

def z1260 : W := mkw 0x505a012d00ba00a0 0x282d0096805d0050 0x147e033f003e01e0 0x0a3f019f801f00f0

def z1261 : W := mkw 0x06062c538ce03718 0x03031629c6701b8c 0x9e8e7cff9dc07e19 0x4f473e7fcee03f0c

def z1262 : W := mkw 0x505a03ad00ba00e0 0x282d01d6805d0070 0x107e033f003e0060 0x083f019f801f0030

def z1263 : W := mkw 0x73da03ed07fb77fc 0x39ed01f683fdbbfe 0xf7fe03ff03ffffff 0xfbff01ff81ffffff

def z1264 : W := mkw 0x525a016d04fa37b8 0x292d00b6827d1bdc 0x327e003f01fe7f99 0x193f001f80ff3fcc

def z1265 : W := mkw 0x51da03ed07fa11f0 0x28ed01f683fd08f8 0xf5fe03ff9ffe01f9 0x7aff01ffcfff00fc

def z1266 : W := mkw 0x51da03ed03fa03e8 0x28ed01f681fd01f4 0xf7fe03ff03fe0ff9 0x7bff01ff81ff07fc

def z1267 : W := mkw 0x886eb80000acac00 0x44375c0000565600 0x10fe7c0001fe7e00 0x087f3e0000ff3f00

def z1268 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xfffffffffc300e00 0x7ffffffffe180700

def z1269 : W := mkw 0x71db43ed07fb51f4 0x38eda1f683fda8fa 0xffffe3ff03fff1ff 0xfffff1ff81fff8ff

def z1270 : W := mkw 0xd9effa8403adec40 0x6cf7fd4201d6f620 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z1271 : W := mkw 0x89e9d000030dc800 0x44f4e8000186e400 0xfbf1fc0003fffe00 0x7df8fe0001ffff00

def z1272 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0xba8e7cff1df07e00 0x5d473e7f8ef83f00

def z1273 : W := mkw 0x51db43ed53fa01e0 0x28eda1f6a9fd00f0 0xffffe3ffffff81ff 0xfffff1ffffffc0ff

def z1274 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0x1afffc0001fffe00 0x0d7ffe0000ffff00

def z1275 : W := mkw 0x51db412d03bb40a0 0x28eda09681dda050 0xfbffe03f03fff000 0x7dfff01f81fff800

def z1276 : W := mkw 0x1ddd6ba658000000 0x8eeeb5d32c000000 0x10fe60ff1c000000 0x087f307f8e000000

def z1277 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xffffff00e3fffe00 0x7fffff8071ffff00

def z1278 : W := mkw 0x1dfdffb6f800020a 0x8efeffdb7c000105 0xddfffffffc00001f 0xeefffffffe00000f

def z1279 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0xfbfffc00e3fffe1f 0xfdfffe0071ffff0f

def z1280 : W := mkw 0x04142d32a8000000 0x020a169954000000 0x9c8e7ffffc000000 0x4e473ffffe000000

def z1281 : W := mkw 0x0202004904f03590 0x0101002482781ac8 0x2000000001f07180 0x1000000000f838c0

def z1282 : W := mkw 0x505a012d03ba00e0 0x282d009681dd0070 0x107e003f023e0060 0x083f001f811f0030

def z1283 : W := mkw 0x1058012c001200a0 0x082c009600090050 0xf57e033f023e01e0 0x7abf019f811f00f0

def z1284 : W := mkw 0x31db43e457e95154 0x18eda1f22bf4a8aa 0xffffe3fffffff1ff 0xfffff1fffffff8ff

def z1285 : W := mkw 0x4012016903fa01e0 0x200900b481fd00f0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z1286 : W := mkw 0x04042c5a8c501398 0x0202162d462809cc 0xbe8e7cff9df07f99 0x5f473e7fcef83fcc

def z1287 : W := mkw 0x1dfdffb6f8068822 0x8efeffdb7c034411 0xfffffffffe0f81ff 0xffffffffff07c0ff

def z1288 : W := mkw 0x0c24bc12a8048a0a 0x86125e0954024505 0x00001c0000000e00 0x00000e0000000700

def z1289 : W := mkw 0x8e24bc128804ae08 0x47125e0944025704 0x00001c0000000e00 0x00000e0000000700

def z1290 : W := mkw 0x705a03ed54fa11f4 0x382d01f6aa7d08fa 0x147e03fffc3e01ff 0x8a3f01fffe1f00ff

def z1291 : W := mkw 0x0002004900f00180 0x00010024807800c0 0xf5fe00ff03fe0180 0x7aff007f81ff00c0

def z1292 : W := mkw 0x505a012d00ba00a0 0x282d0096805d0050 0x517e033f023e0060 0x28bf019f811f0030

def z1293 : W := mkw 0x1434bfb6f8000000 0x8a1a5fdb7c000000 0xddfffffffc000000 0x6efffffffe000000

def z1294 : W := mkw 0x55dc2fb68b0a0060 0x2aee17db45850030 0xddfe7fff9e0e0060 0x6eff3fffcf070030

def z1295 : W := mkw 0x0012012900b200a0 0x0009009480590050 0x107e003f003e0000 0x083f001f801f0000

def z1296 : W := mkw 0x99effa8403adec00 0x4cf7fd4201d6f600 0xfbfffcc703fffe00 0x7dfffe6381ffff00

def z1297 : W := mkw 0x1dfdfd36a8000000 0x8efefe9b54000000 0xddfffcff9c000000 0x6efffe7fce000000

def z1298 : W := mkw 0x02229459a4f4bf9a 0x01114a2cd27a5fcd 0x2a019c00e1f1ff9f 0x9500ce0070f8ffcf

def z1299 : W := mkw 0x06062c5b8cf03798 0x0303162dc6781bcc 0x9c8e7cff9df07e00 0x4e473e7fcef83f00

def z1300 : W := mkw 0x1430953ea8168aaa 0x8a184a9f540b4555 0xff719f3fe23f8fff 0xffb8cf9ff11fc7ff

def z1301 : W := mkw 0x09edf8000305c800 0x04f6fc000182e400 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z1302 : W := mkw 0x1dfdffb6f8068822 0x8efeffdb7c034411 0xfffffffffe3f8e66 0xffffffffff1fc733

def z1303 : W := mkw 0x51da03ed03fa01e0 0x28ed01f681fd00f0 0xfffe1fff03fe0fe0 0x7fff0fff81ff07f0

def z1304 : W := mkw 0x0206284904f03798 0x0103142482781bcc 0x2a007c0001f07f99 0x15003e0000f83fcc

def z1305 : W := mkw 0x505a012d00ba00a0 0x282d0096805d0050 0xb0fe003f01fe0000 0x587f001f80ff0000

def z1306 : W := mkw 0x4202004907fa13f8 0x2101002483fd09fc 0x2000000003fe01f9 0x1000000001ff00fc

def z1307 : W := mkw 0xa9c942c057495154 0x54e4a1602ba4a8aa 0xef81e3c0ffc1f1ff 0xf7c0f1e07fe0f8ff

def z1308 : W := mkw 0x89eff80003adec00 0x44f7fc0001d6f600 0x32fe7c0003fffe00 0x197f3e0001ffff00

def z1309 : W := mkw 0x71db43ed57fb51f4 0x38eda1f6abfda8fa 0xf5ff83ffffff81ff 0xfaffc1ffffffc0ff

def z1310 : W := mkw 0x31c942c457415154 0x18e4a1622ba0a8aa 0xef8fe3c7ffc1f1ff 0xf7c7f1e3ffe0f8ff

def z1311 : W := mkw 0x51da03ad00ba00a0 0x28ed01d6805d0050 0x517e033f003e0000 0x28bf019f801f0000

def z1312 : W := mkw 0x51da03ad03ba00e0 0x28ed01d681dd0070 0xf1fe033f03fe0060 0x78ff019f81ff0030

def z1313 : W := mkw 0x1dcd6a8658000000 0x8ee6b5432c000000 0x948e60ff1c000000 0x4a47307f8e000000

def z1314 : W := mkw 0x200142c054415154 0x1000a1602a20a8aa 0xae81e3c0fdc1f1ff 0xd740f1e07ee0f8ff

def z1315 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xfffffffffc000199 0x7ffffffffe0000cc

def z1316 : W := mkw 0x0030912020068822 0x0018489010034411 0xff719f00e23f8fff 0xffb8cf80711fc7ff

def z1317 : W := mkw 0x15cc2e9688000000 0x0ae6174b44000000 0x9c8e7cff9c000000 0x4e473e7fce000000

def z1318 : W := mkw 0x2202004904f037dc 0x1101002482781bee 0x2200000001f07fff 0x9100000000f83fff

def z1319 : W := mkw 0x0624bc12a804ae0a 0x03125e0954025705 0x00001c0000000e00 0x00000e0000000700

def z1320 : W := mkw 0x0424bc12a8048a0a 0x02125e0954024505 0x9e8ffcfffc018e1f 0xcf47fe7ffe00c70f

def z1321 : W := mkw 0x89effa8053adec00 0x44f7fd4029d6f600 0xffffffc0ffffffff 0xffffffe07fffffff

def z1322 : W := mkw 0x11da03ed00f201a0 0x08ed01f6807900d0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z1323 : W := mkw 0x1058012c001200a0 0x082c009600090050 0x107e003f003e0000 0x083f001f801f0000

def z1324 : W := mkw 0x1dfdffb6f8000000 0x8efeffdb7c000000 0xdffffffffc01801f 0xeffffffffe00c00f

def z1325 : W := mkw 0x41ca004903fa01e0 0x20e5002481fd00f0 0xf5fe00ff03fe01e0 0x7aff007f81ff00f0

def z1326 : W := mkw 0x09eff80000a4ac00 0x04f7fc0000525600 0xfbfffc0003fffe00 0x7dfffe0001ffff00

def z1327 : W := mkw 0x51da012d03ba00a0 0x28ed009681dd0050 0x517e003f023e0000 0x28bf001f811f0000

def z1328 : W := mkw 0x505a016d00fa01a0 0x282d00b6807d00d0 0xf5fe03ff03fe01e0 0x7aff01ff81ff00f0

def z1329 : W := mkw 0x567ebd3fa8beaeaa 0x2b3f5e9fd45f5755 0x107e1c3f003e0e00 0x083f0e1f801f0700

def z1330 : W := mkw 0x71da03ed07fb51f4 0x38ed01f683fda8fa 0xf5fe03ff03fe71e0 0x7aff01ff81ff38f0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(1,[z0,z1,z2,z3,z4,z5]),(0,[z6,z0,z7,z1,z3,z4,z5]),(0,[z0,z8,z1,z9,z3,z10,z5]),(0,[z0,z1,z11,z9,z3,z4,z5]),(0,[z0,z1,z9,z12,z3,z4,z5]),(0,[z0,z1,z9,z13,z3,z4,z5])],[(0,[z6,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z15,z4,z5]),(0,[z16,z0,z1,z17,z3,z4,z5]),(0,[z0,z1,z9,z18,z3,z4,z5]),(0,[z19,z0,z20,z1,z9,z3,z5]),(0,[z0,z1,z3,z4,z21,z5,z22])],[(0,[z0,z1,z9,z3,z4,z5,z23]),(0,[z0,z24,z7,z1,z3,z4,z5]),(0,[z0,z1,z25,z9,z3,z4,z5]),(0,[z0,z14,z25,z9,z3,z4,z5]),(0,[z0,z1,z9,z26,z3,z10,z5]),(0,[z27,z0,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z4,z28,z5]),(0,[z0,z1,z9,z29,z3,z30,z5]),(0,[z0,z31,z1,z9,z3,z4,z5]),(0,[z0,z32,z1,z9,z4,z5,z33])],[(0,[z0,z1,z9,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z34,z5]),(0,[z0,z1,z9,z3,z10,z35,z5])],[(0,[z0,z1,z9,z3,z4,z36,z5]),(0,[z0,z1,z37,z9,z38,z3,z5]),(0,[z0,z39,z1,z9,z3,z4,z5]),(0,[z0,z40,z1,z9,z3,z4,z5]),(0,[z41,z0,z1,z9,z3,z4,z5]),(0,[z0,z42,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z43,z4,z5]),(0,[z0,z1,z44,z9,z3,z4,z45]),(0,[z0,z46,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z47,z4,z5]),(0,[z0,z1,z9,z3,z48,z49,z5]),(0,[z0,z1,z50,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z4,z51,z5]),(0,[z52,z0,z7,z1,z3,z4,z5]),(0,[z53,z0,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z54,z5,z55]),(0,[z53,z0,z1,z9,z3,z4,z56]),(0,[z53,z0,z1,z9,z57,z3,z4]),(0,[z0,z7,z1,z3,z58,z4,z5]),(0,[z0,z14,z1,z3,z59,z4,z5]),(0,[z0,z1,z60,z9,z3,z61,z5]),(0,[z0,z1,z9,z3,z4,z5,z62]),(0,[z0,z1,z9,z3,z49,z47,z5])],[(0,[z52,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z63,z4,z5]),(0,[z0,z64,z1,z9,z3,z4,z5]),(0,[z0,z1,z3,z59,z4,z5,z45]),(1,[z0,z1,z65,z3,z10,z5])],[(0,[z66,z0,z1,z9,z67,z4,z5]),(0,[z0,z20,z9,z3,z61,z4,z5])]],
   [[(0,[z0,z1,z68,z9,z3,z4,z5]),(0,[z69,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z70,z4,z5])],[(0,[z0,z1,z71,z38,z3,z4,z5]),(0,[z0,z72,z7,z1,z3,z4,z5]),(0,[z73,z0,z7,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z74]),(0,[z75,z0,z1,z9,z3,z4,z33]),(0,[z0,z1,z9,z76,z3,z4,z5])],[(0,[z0,z7,z1,z17,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z35,z55]),(0,[z0,z1,z9,z77,z3,z4,z5])],[(0,[z0,z78,z1,z9,z3,z4,z5]),(0,[z0,z1,z79,z44,z3,z4,z5]),(0,[z0,z1,z80,z3,z4,z21,z5])],[(0,[z6,z0,z1,z81,z3,z4,z5]),(0,[z0,z1,z9,z3,z82,z4,z5]),(0,[z83,z0,z7,z1,z3,z4,z5]),(0,[z84,z0,z14,z1,z3,z4,z5])],[(0,[z0,z1,z9,z3,z4,z35,z54]),(0,[z0,z14,z1,z26,z3,z4,z5]),(1,[z66,z0,z9,z67,z4,z5]),(0,[z0,z1,z85,z9,z3,z4,z5])],[(0,[z0,z1,z9,z86,z3,z4,z5]),(0,[z27,z19,z0,z1,z9,z3,z5]),(1,[z75,z0,z7,z3,z4,z5]),(0,[z0,z14,z1,z3,z4,z5,z87]),(0,[z0,z88,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z89]),(0,[z0,z1,z9,z3,z4,z90,z5]),(0,[z0,z91,z1,z9,z3,z4,z5])],[(0,[z16,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z4,z5]),(0,[z0,z1,z9,z3,z49,z5,z33]),(0,[z0,z92,z1,z9,z3,z5,z93])]],
   [[(1,[z0,z1,z9,z3,z94,z5]),(0,[z0,z1,z9,z3,z95,z4,z5]),(0,[z0,z1,z9,z3,z96,z4,z5]),(0,[z0,z1,z9,z3,z4,z97,z5])],[(0,[z98,z0,z7,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z99]),(1,[z0,z1,z100,z9,z3,z4]),(0,[z0,z1,z9,z3,z4,z101,z5]),(0,[z102,z0,z1,z9,z3,z4,z5]),(0,[z75,z53,z0,z1,z9,z3,z4]),(0,[z0,z7,z1,z3,z67,z4,z5]),(0,[z0,z14,z1,z103,z3,z4,z5]),(0,[z66,z0,z14,z1,z3,z4,z5]),(0,[z0,z42,z1,z9,z29,z4,z5]),(0,[z0,z1,z104,z9,z3,z4,z5]),(0,[z105,z0,z1,z9,z3,z4,z5]),(1,[z0,z1,z9,z106,z49,z5]),(0,[z0,z1,z80,z9,z3,z4,z5])],[(0,[z0,z7,z1,z3,z4,z21,z5]),(1,[z0,z14,z1,z3,z49,z5]),(0,[z0,z14,z1,z3,z4,z5,z93]),(0,[z0,z1,z60,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z4,z5,z107])],[(0,[z0,z1,z17,z9,z3,z10,z5]),(0,[z0,z1,z108,z9,z3,z4,z5]),(0,[z19,z0,z7,z1,z3,z4,z5]),(0,[z0,z109,z14,z1,z3,z4,z5]),(0,[z0,z110,z1,z9,z3,z4,z5]),(0,[z111,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z112]),(0,[z0,z113,z1,z9,z3,z4,z5]),(1,[z0,z1,z44,z3,z4,z56])],[(0,[z0,z1,z9,z3,z114,z4,z5]),(0,[z0,z1,z9,z3,z4,z115,z5]),(0,[z0,z14,z1,z9,z3,z116,z5]),(0,[z0,z1,z9,z3,z4,z5,z117]),(0,[z0,z1,z9,z3,z4,z5,z118]),(0,[z0,z1,z9,z3,z10,z119,z5]),(0,[z0,z1,z9,z3,z4,z5,z120])],[(0,[z83,z1,z9,z121,z3,z4,z5]),(0,[z122,z0,z1,z9,z3,z4,z5]),(0,[z0,z123,z7,z1,z3,z4,z5]),(0,[z124,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z125,z5])],[(0,[z126,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z127,z4,z5]),(0,[z0,z1,z9,z3,z128,z4,z5])],[(0,[z0,z129,z1,z9,z3,z4,z5]),(0,[z0,z130,z1,z9,z26,z4,z5]),(0,[z0,z1,z9,z3,z4,z131,z5]),(0,[z0,z1,z9,z106,z3,z49,z5]),(0,[z0,z32,z1,z132,z3,z4,z5]),(0,[z133,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z134,z9,z3,z4,z5])]],
   [[(0,[z135,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z136,z3,z4,z5]),(0,[z0,z7,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z137,z3,z4,z5]),(0,[z0,z1,z9,z3,z61,z10,z5]),(0,[z0,z1,z71,z44,z3,z4,z5])],[(0,[z0,z138,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z139,z5]),(1,[z0,z1,z140,z3,z4,z5]),(1,[z75,z0,z9,z3,z4,z141])],[(0,[z0,z1,z142,z9,z3,z49,z5]),(0,[z143,z0,z1,z9,z3,z4,z5]),(0,[z144,z0,z1,z9,z3,z49,z5]),(0,[z0,z1,z9,z145,z3,z4,z5])],[(0,[z0,z1,z9,z3,z146,z4,z5]),(1,[z0,z1,z9,z3,z147,z5]),(0,[z0,z1,z9,z3,z148,z4,z5]),(0,[z0,z1,z149,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z56,z5]),(0,[z0,z1,z65,z9,z3,z4,z5])],[(0,[z52,z0,z1,z108,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z21,z5])],[(0,[z83,z0,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z150,z4,z5]),(0,[z144,z0,z1,z9,z3,z4,z55]),(0,[z0,z1,z151,z9,z3,z4,z5])],[(0,[z0,z1,z9,z152,z3,z4,z5]),(0,[z0,z7,z1,z3,z4,z5,z74]),(0,[z0,z1,z9,z3,z4,z153,z5]),(0,[z27,z0,z20,z9,z3,z4,z5]),(0,[z27,z0,z1,z9,z3,z49,z5]),(0,[z0,z1,z154,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z155,z4,z5])],[(0,[z0,z1,z9,z3,z156,z4,z5]),(0,[z0,z1,z9,z3,z4,z157,z5]),(1,[z27,z0,z9,z3,z158,z5]),(0,[z0,z1,z44,z9,z3,z10,z5]),(0,[z159,z0,z1,z9,z3,z4,z5])]],
   [[(1,[z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z160,z38,z3,z4,z5]),(0,[z0,z1,z161,z9,z3,z4,z5]),(0,[z144,z0,z1,z9,z3,z4,z54]),(0,[z0,z14,z1,z29,z3,z4,z5]),(0,[z0,z42,z1,z9,z3,z49,z5]),(0,[z0,z1,z162,z9,z3,z4,z5]),(0,[z0,z32,z1,z163,z3,z4,z5]),(0,[z0,z1,z9,z57,z3,z4,z5])],[(0,[z164,z0,z1,z165,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z166,z5]),(0,[z0,z92,z1,z9,z3,z10,z5]),(0,[z167,z1,z9,z3,z4,z5,z33])],[(0,[z98,z0,z1,z9,z3,z10,z5]),(0,[z168,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z169,z4,z5]),(0,[z0,z92,z1,z9,z3,z4,z93]),(0,[z0,z1,z9,z3,z170,z4,z5])],[(0,[z98,z0,z8,z9,z3,z4,z5]),(0,[z16,z1,z17,z9,z3,z4,z5]),(0,[z164,z0,z1,z60,z9,z3,z5]),(0,[z53,z1,z9,z3,z4,z54,z5]),(0,[z0,z14,z1,z3,z116,z4,z5]),(0,[z0,z1,z60,z3,z59,z4,z5]),(0,[z0,z1,z9,z3,z171,z4,z5])],[(0,[z0,z1,z17,z3,z59,z4,z5]),(0,[z0,z1,z9,z3,z172,z4,z5]),(0,[z19,z0,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z4,z173,z5]),(0,[z0,z7,z1,z3,z49,z4,z5]),(0,[z0,z1,z9,z3,z174,z4,z5]),(1,[z0,z1,z80,z3,z4,z5])],[(0,[z6,z8,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z175,z5]),(0,[z53,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z176,z5]),(0,[z0,z177,z1,z9,z3,z4,z5]),(0,[z0,z1,z44,z160,z3,z4,z5]),(0,[z0,z1,z178,z9,z3,z4,z5])],[(0,[z0,z1,z9,z2,z3,z4,z5]),(0,[z179,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z180,z5]),(0,[z0,z1,z9,z3,z4,z5,z181]),(0,[z0,z20,z1,z9,z3,z4,z5]),(0,[z0,z123,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z4,z182,z5])],[(0,[z0,z183,z1,z9,z3,z4,z5]),(0,[z184,z0,z1,z9,z3,z4,z5])]],
   [[(0,[z0,z1,z9,z3,z185,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z186]),(0,[z75,z144,z0,z1,z9,z3,z4]),(0,[z0,z32,z1,z9,z3,z4,z35])],[(0,[z0,z1,z9,z3,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z187,z5]),(0,[z188,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z189,z5])],[(0,[z0,z1,z9,z38,z3,z4,z5]),(0,[z0,z190,z1,z9,z3,z4,z5]),(0,[z191,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z192,z26,z3,z4,z5]),(0,[z0,z42,z1,z9,z3,z4,z193]),(0,[z0,z1,z9,z3,z4,z194,z5])],[(0,[z195,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z196,z5]),(0,[z0,z1,z9,z3,z4,z5,z197]),(0,[z0,z14,z1,z3,z4,z5,z33]),(1,[z0,z1,z198,z3,z4,z5])],[(0,[z199,z0,z1,z9,z3,z4,z5]),(0,[z0,z200,z1,z9,z3,z172,z4]),(0,[z53,z0,z32,z1,z9,z3,z4]),(0,[z0,z1,z9,z201,z3,z4,z5]),(0,[z0,z1,z9,z202,z3,z4,z5]),(0,[z0,z1,z9,z57,z4,z35,z5])],[(0,[z0,z203,z1,z9,z3,z4,z5]),(0,[z204,z0,z7,z1,z3,z4,z5]),(0,[z0,z1,z79,z9,z3,z4,z45])],[(0,[z205,z0,z1,z9,z3,z4,z5]),(0,[z16,z0,z7,z1,z3,z4,z5]),(0,[z0,z1,z206,z9,z3,z4,z5]),(0,[z0,z1,z60,z9,z3,z49,z5]),(0,[z0,z1,z9,z3,z10,z207,z5])],[(0,[z16,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z17,z9,z3,z49,z5]),(0,[z0,z1,z9,z3,z208,z4,z5]),(0,[z0,z209,z1,z9,z3,z4,z5]),(0,[z210,z0,z1,z9,z3,z4,z5]),(1,[z0,z1,z9,z3,z171,z5])]],
   [[(0,[z0,z129,z1,z142,z3,z4,z5]),(1,[z0,z1,z9,z3,z211,z5]),(0,[z0,z14,z1,z3,z4,z5,z55]),(0,[z0,z7,z212,z1,z3,z4,z5]),(0,[z0,z213,z7,z1,z3,z4,z5]),(1,[z0,z1,z9,z3,z4,z97]),(0,[z0,z1,z44,z3,z59,z4,z5])],[(0,[z0,z1,z9,z214,z3,z4,z5]),(0,[z0,z42,z1,z71,z3,z4,z5]),(0,[z0,z1,z9,z3,z10,z10,z5])],[(0,[z0,z1,z9,z3,z4,z5,z215]),(0,[z0,z14,z1,z121,z3,z4,z5]),(0,[z0,z7,z1,z3,z150,z4,z5]),(0,[z0,z1,z9,z3,z4,z216,z5]),(0,[z0,z1,z9,z3,z4,z217,z5]),(0,[z0,z1,z9,z218,z3,z4,z5]),(0,[z0,z1,z219,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z48,z4,z5])],[(0,[z0,z1,z9,z220,z3,z4,z5]),(0,[z111,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z221,z9,z3,z4,z5]),(0,[z0,z20,z1,z9,z3,z21,z5]),(0,[z0,z1,z9,z3,z4,z222,z5])],[(0,[z0,z1,z223,z9,z3,z4,z5]),(0,[z0,z1,z198,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z224])],[(0,[z225,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z10,z54,z5]),(0,[z0,z7,z1,z57,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z226,z5]),(0,[z227,z0,z1,z9,z3,z4,z5]),(0,[z0,z32,z1,z9,z3,z228,z5]),(0,[z0,z1,z9,z3,z4,z35,z5])],[(0,[z229,z0,z1,z9,z3,z4,z5]),(0,[z230,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z231,z5]),(0,[z0,z1,z232,z9,z3,z4,z5])],[(0,[z1,z9,z3,z150,z4,z173,z5]),(0,[z0,z1,z9,z3,z4,z54,z33]),(0,[z75,z0,z7,z9,z3,z4,z5]),(0,[z0,z14,z1,z3,z4,z56,z5]),(0,[z0,z233,z1,z9,z3,z4,z5]),(0,[z0,z234,z1,z9,z3,z4,z5])]],
   [[(0,[z235,z0,z1,z9,z3,z4,z5]),(0,[z19,z0,z1,z60,z9,z3,z5]),(1,[z0,z1,z3,z146,z4,z5])],[(1,[z0,z236,z9,z3,z4,z5]),(0,[z0,z7,z1,z3,z172,z4,z5]),(0,[z0,z7,z1,z3,z4,z173,z5]),(0,[z0,z237,z1,z9,z3,z4,z5]),(0,[z75,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z238,z5])],[(0,[z239,z0,z1,z9,z3,z4,z5]),(0,[z0,z14,z1,z3,z4,z5,z141]),(0,[z0,z1,z3,z146,z67,z4,z5])],[(0,[z0,z1,z9,z3,z211,z4,z5]),(0,[z0,z1,z240,z9,z3,z5,z45])],[(0,[z0,z1,z9,z3,z4,z5,z241]),(0,[z242,z0,z1,z9,z3,z4,z5]),(0,[z0,z243,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z244,z4,z5]),(0,[z0,z130,z1,z9,z3,z10,z5]),(1,[z0,z1,z9,z3,z4,z245]),(0,[z0,z246,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z247,z3,z4,z5]),(0,[z248,z0,z1,z9,z3,z4,z5]),(0,[z0,z249,z1,z9,z3,z4,z5])],[(0,[z0,z200,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z250,z4,z5]),(0,[z0,z1,z9,z3,z59,z10,z5]),(0,[z0,z92,z1,z9,z3,z49,z5]),(0,[z0,z1,z9,z3,z4,z5,z251])],[(0,[z0,z1,z252,z9,z3,z4,z5]),(0,[z0,z25,z9,z103,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z253,z5]),(1,[z0,z1,z9,z3,z5,z89]),(0,[z0,z1,z9,z3,z254,z10,z5]),(0,[z0,z1,z9,z3,z255,z4,z5])],[(0,[z0,z1,z9,z3,z4,z256,z5]),(0,[z0,z7,z1,z38,z3,z4,z5]),(0,[z0,z1,z257,z9,z3,z4,z5]),(0,[z66,z0,z1,z9,z26,z4,z5]),(0,[z0,z1,z9,z3,z67,z4,z5]),(0,[z0,z1,z258,z3,z4,z259,z5]),(0,[z0,z1,z60,z71,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z260,z5]),(0,[z0,z1,z9,z3,z48,z21,z5])]],
   [[(0,[z0,z1,z9,z3,z4,z5,z261]),(1,[z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z262,z5]),(0,[z27,z0,z9,z3,z4,z158,z5]),(0,[z27,z0,z92,z1,z9,z3,z5]),(0,[z0,z1,z9,z263,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z264,z5])],[(1,[z0,z265,z1,z3,z4,z5]),(0,[z0,z266,z1,z9,z3,z4,z5]),(0,[z144,z0,z1,z140,z3,z4,z5]),(0,[z0,z267,z1,z9,z3,z4,z5]),(0,[z0,z268,z1,z9,z3,z4,z5]),(0,[z0,z269,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z22])],[(0,[z270,z0,z1,z9,z3,z4,z5]),(0,[z19,z0,z1,z9,z3,z150,z5]),(0,[z0,z7,z1,z60,z3,z4,z5]),(0,[z0,z1,z271,z9,z3,z49,z5])],[(0,[z0,z1,z9,z3,z49,z173,z5]),(0,[z0,z1,z9,z272,z3,z4,z5]),(1,[z0,z42,z1,z174,z4,z5])],[(0,[z0,z1,z9,z26,z3,z4,z131]),(0,[z0,z1,z9,z3,z4,z273,z5]),(0,[z75,z0,z1,z9,z3,z48,z4]),(1,[z0,z1,z3,z4,z5,z274])],[(0,[z0,z1,z9,z3,z275,z4,z5]),(0,[z0,z1,z9,z3,z4,z276,z5]),(0,[z0,z1,z9,z3,z277,z4,z5])],[(0,[z0,z25,z9,z3,z4,z259,z5]),(0,[z0,z1,z9,z3,z278,z4,z5]),(0,[z0,z1,z279,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z10,z5,z45]),(0,[z0,z1,z9,z3,z4,z119,z5])],[(0,[z280,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z281,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z282,z4,z5]),(0,[z144,z0,z1,z206,z3,z4,z5]),(0,[z0,z7,z1,z3,z48,z4,z5]),(0,[z75,z0,z1,z9,z3,z4,z259])]],
   [[(0,[z0,z1,z142,z9,z3,z4,z5]),(1,[z19,z1,z9,z3,z173,z5]),(0,[z144,z0,z1,z9,z3,z4,z5]),(0,[z144,z0,z1,z9,z3,z4,z56]),(0,[z144,z0,z1,z9,z57,z3,z4]),(0,[z0,z14,z209,z1,z3,z4,z5])],[(0,[z0,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z103,z3,z10,z5]),(0,[z0,z42,z1,z9,z174,z4,z5]),(0,[z0,z1,z9,z3,z4,z283,z5])],[(0,[z0,z1,z9,z284,z3,z4,z5]),(0,[z0,z7,z1,z3,z4,z35,z5]),(0,[z0,z1,z9,z285,z3,z4,z5]),(0,[z0,z1,z79,z3,z4,z5,z45]),(0,[z0,z286,z1,z9,z3,z4,z5]),(0,[z0,z32,z1,z9,z3,z171,z5]),(0,[z0,z287,z1,z9,z3,z4,z5])],[(0,[z0,z8,z9,z3,z67,z4,z5]),(0,[z66,z0,z130,z9,z3,z4,z5]),(0,[z0,z1,z288,z9,z3,z4,z5])],[(0,[z0,z1,z289,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z290]),(0,[z27,z0,z1,z9,z3,z4,z5])],[(0,[z0,z1,z291,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z30,z4,z5])],[(0,[z16,z292,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z293,z5]),(0,[z52,z0,z1,z294,z3,z4,z5]),(0,[z0,z7,z20,z1,z3,z4,z5]),(0,[z0,z7,z1,z44,z3,z4,z5]),(1,[z0,z1,z9,z3,z153,z5]),(0,[z0,z1,z295,z9,z3,z4,z5]),(0,[z0,z42,z1,z9,z3,z4,z5]),(0,[z0,z1,z71,z3,z4,z296,z5]),(0,[z0,z297,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z298,z4,z5]),(0,[z0,z32,z1,z9,z3,z4,z33]),(1,[z0,z1,z9,z57,z4,z35])],[(1,[z0,z1,z79,z3,z4,z45]),(0,[z0,z299,z9,z3,z4,z5,z45])]],
   [[(0,[z300,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z301,z9,z3,z4,z5]),(0,[z0,z32,z1,z9,z3,z49,z5]),(0,[z0,z1,z9,z3,z49,z302,z5])],[(0,[z0,z7,z1,z25,z3,z4,z5])],[(1,[z0,z1,z9,z3,z4,z303]),(0,[z164,z0,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z304,z4,z5]),(0,[z305,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z306,z9,z3,z4,z5])],[(0,[z292,z0,z1,z9,z3,z49,z5]),(0,[z0,z1,z9,z3,z4,z5,z307]),(0,[z66,z0,z7,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z308,z4,z5]),(0,[z0,z14,z1,z9,z3,z49,z5]),(0,[z0,z1,z309,z9,z3,z4,z5])],[(0,[z6,z0,z1,z9,z3,z10,z5]),(1,[z0,z7,z1,z3,z49,z5]),(1,[z0,z1,z192,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z35,z5])],[(0,[z6,z0,z8,z9,z3,z4,z5]),(0,[z0,z7,z1,z3,z4,z262,z5]),(1,[z0,z1,z9,z3,z176,z5]),(0,[z0,z1,z9,z49,z4,z10,z5])],[(1,[z0,z1,z108,z3,z4,z5]),(0,[z0,z1,z9,z310,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z311,z5]),(0,[z312,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z313,z3,z4,z5]),(0,[z0,z246,z1,z9,z3,z4,z33])],[(0,[z0,z14,z1,z142,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z314,z5]),(0,[z0,z14,z246,z1,z3,z4,z5]),(0,[z0,z315,z1,z9,z3,z4,z5]),(0,[z0,z1,z71,z3,z4,z5,z45])]],
   [[(0,[z0,z316,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z317,z4,z5]),(1,[z0,z14,z25,z3,z4,z5]),(0,[z0,z14,z1,z79,z3,z4,z5]),(1,[z0,z20,z9,z3,z61,z5]),(0,[z0,z246,z1,z9,z3,z49,z5]),(0,[z0,z1,z9,z29,z3,z10,z5]),(0,[z0,z299,z1,z9,z3,z4,z5]),(1,[z0,z32,z1,z9,z4,z33])],[(0,[z8,z1,z142,z9,z3,z4,z5]),(0,[z0,z14,z8,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z318,z4,z5]),(0,[z52,z0,z1,z9,z3,z10,z5]),(0,[z75,z0,z14,z1,z3,z4,z5]),(1,[z0,z1,z9,z3,z187,z5]),(0,[z0,z1,z9,z3,z59,z49,z5])],[(0,[z0,z1,z319,z9,z3,z4,z5]),(0,[z0,z7,z1,z106,z3,z4,z5]),(1,[z0,z1,z9,z3,z4,z320]),(0,[z0,z1,z9,z3,z4,z5,z320]),(0,[z0,z1,z9,z3,z4,z5,z321]),(0,[z322,z0,z1,z9,z3,z4,z5]),(1,[z0,z1,z9,z3,z194,z5]),(0,[z0,z1,z9,z3,z4,z5,z323]),(0,[z0,z1,z9,z3,z4,z5,z324]),(1,[z167,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z325,z4,z5]),(0,[z326,z0,z1,z9,z3,z4,z5])],[(0,[z327,z0,z7,z1,z3,z4,z5]),(0,[z0,z14,z1,z3,z4,z259,z5]),(0,[z0,z1,z328,z9,z3,z4,z5]),(1,[z0,z1,z160,z29,z4,z5]),(1,[z0,z1,z3,z4,z260,z5])],[(0,[z0,z1,z9,z3,z4,z5,z329]),(0,[z0,z1,z330,z9,z3,z4,z5]),(0,[z53,z0,z1,z9,z3,z4,z45]),(0,[z0,z1,z9,z3,z4,z5,z331]),(0,[z0,z1,z9,z332,z3,z4,z5]),(0,[z0,z1,z333,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z334,z33]),(0,[z0,z1,z9,z3,z335,z4,z5])],[(0,[z0,z1,z9,z3,z336,z4,z5]),(0,[z337,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z338,z9,z3,z4,z5]),(0,[z0,z42,z1,z9,z3,z4,z97]),(1,[z0,z1,z3,z4,z5,z22])],[(0,[z0,z8,z1,z9,z3,z49,z5]),(0,[z0,z1,z9,z339,z3,z4,z5]),(0,[z0,z14,z1,z3,z174,z4,z5]),(1,[z0,z1,z60,z3,z59,z5])]],
   [[(0,[z0,z340,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z341,z4,z5]),(0,[z0,z1,z9,z3,z4,z207,z5]),(0,[z0,z342,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z5,z343]),(0,[z0,z1,z9,z3,z4,z344,z5])],[(0,[z0,z1,z9,z3,z4,z345,z5]),(0,[z346,z0,z1,z9,z3,z4,z5]),(0,[z52,z0,z347,z9,z3,z4,z5]),(0,[z164,z0,z1,z348,z3,z4,z5]),(0,[z0,z266,z14,z1,z3,z4,z5]),(0,[z0,z267,z14,z1,z3,z4,z5]),(0,[z0,z1,z9,z26,z3,z49,z5]),(0,[z0,z1,z71,z9,z3,z296,z5])],[(0,[z292,z1,z9,z38,z3,z4,z5]),(0,[z0,z1,z9,z3,z61,z4,z5]),(0,[z0,z1,z44,z3,z4,z56,z5]),(0,[z0,z1,z9,z3,z10,z5,z93]),(0,[z0,z1,z9,z3,z4,z5,z349])],[(0,[z0,z1,z350,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z351,z5]),(0,[z0,z1,z9,z3,z4,z10,z5])],[(0,[z0,z14,z1,z71,z3,z4,z5]),(0,[z66,z0,z1,z9,z3,z10,z5]),(0,[z0,z1,z258,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z352]),(0,[z353,z0,z1,z9,z3,z4,z5]),(0,[z354,z0,z1,z9,z3,z10,z5])],[(0,[z0,z1,z9,z3,z4,z355,z5]),(0,[z0,z1,z9,z103,z3,z49,z5]),(0,[z356,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z357,z4,z5]),(0,[z0,z1,z9,z3,z4,z358,z5]),(0,[z0,z246,z1,z9,z3,z4,z141]),(0,[z0,z1,z9,z3,z4,z359,z5])],[(0,[z0,z1,z360,z9,z3,z4,z5]),(0,[z361,z0,z1,z9,z3,z4,z5]),(0,[z144,z0,z246,z1,z9,z3,z4]),(0,[z280,z0,z7,z1,z3,z4,z5]),(0,[z362,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z245,z158]),(0,[z0,z1,z9,z363,z3,z4,z5]),(0,[z0,z1,z364,z9,z3,z4,z5]),(0,[z365,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z366,z9,z3,z4,z5]),(0,[z0,z1,z367,z9,z3,z4,z5])],[(0,[z368,z0,z1,z9,z3,z4,z5]),(0,[z0,z369,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z54,z5]),(0,[z53,z0,z7,z1,z3,z4,z5]),(0,[z280,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z71,z9,z3,z158,z5])]],
   [[(0,[z0,z1,z38,z3,z4,z5,z45]),(0,[z0,z20,z1,z9,z3,z158,z5]),(0,[z0,z92,z1,z71,z9,z3,z5]),(0,[z0,z1,z9,z3,z4,z5,z370]),(1,[z0,z1,z9,z3,z48,z21])],[(0,[z52,z0,z1,z9,z3,z371,z5]),(0,[z0,z1,z44,z9,z3,z4,z56]),(0,[z372,z0,z1,z9,z3,z4,z5]),(0,[z0,z373,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z121,z3,z10,z5]),(0,[z0,z1,z9,z3,z4,z5,z374]),(0,[z0,z1,z9,z3,z4,z5,z274]),(0,[z0,z1,z9,z3,z4,z375,z5]),(0,[z376,z0,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z377,z4,z5]),(0,[z0,z92,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z378,z3,z4,z5]),(0,[z0,z1,z379,z9,z3,z4,z5]),(0,[z0,z1,z9,z380,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z381]),(0,[z0,z1,z9,z3,z382,z4,z5]),(0,[z0,z383,z1,z9,z3,z49,z5])],[(0,[z0,z1,z9,z3,z384,z4,z5]),(0,[z0,z7,z9,z103,z3,z4,z5])],[(0,[z164,z0,z1,z9,z3,z49,z5]),(0,[z0,z1,z9,z385,z3,z4,z5]),(0,[z0,z1,z386,z9,z3,z4,z5]),(0,[z0,z1,z160,z3,z4,z5,z45]),(0,[z0,z1,z9,z106,z49,z4,z5]),(0,[z0,z387,z1,z9,z3,z49,z5]),(0,[z0,z1,z9,z388,z3,z4,z5])],[(0,[z144,z0,z32,z1,z9,z3,z4]),(0,[z0,z1,z389,z9,z3,z4,z5]),(0,[z0,z42,z1,z3,z174,z4,z5]),(0,[z0,z1,z9,z3,z4,z296,z5]),(0,[z390,z0,z1,z9,z3,z49,z5])]],
   [[(0,[z6,z0,z1,z9,z3,z49,z5]),(1,[z0,z1,z9,z3,z4,z391]),(0,[z0,z1,z9,z3,z4,z5,z391]),(0,[z164,z0,z1,z9,z3,z150,z5]),(0,[z0,z1,z9,z392,z3,z4,z5]),(0,[z0,z1,z393,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z394,z5]),(0,[z0,z1,z271,z9,z3,z4,z5])],[(0,[z0,z1,z252,z142,z9,z3,z5]),(0,[z0,z1,z395,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z396])],[(0,[z0,z1,z397,z9,z3,z4,z5])],[(1,[z398,z0,z1,z9,z4,z5]),(0,[z292,z0,z1,z17,z3,z4,z5]),(0,[z0,z14,z1,z17,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z371,z5]),(0,[z0,z1,z9,z3,z4,z5,z399]),(1,[z0,z400,z1,z9,z3,z4]),(0,[z0,z246,z1,z9,z3,z4,z35]),(0,[z0,z1,z9,z3,z4,z5,z401])],[(0,[z1,z9,z121,z3,z172,z4,z5]),(0,[z1,z9,z121,z3,z4,z54,z5]),(0,[z0,z1,z9,z3,z4,z402,z5]),(0,[z75,z0,z9,z3,z4,z5,z141]),(0,[z0,z1,z9,z29,z3,z49,z5]),(0,[z0,z1,z9,z3,z5,z403,z45]),(0,[z0,z1,z9,z3,z4,z404,z5])],[(0,[z52,z0,z1,z9,z3,z49,z5]),(0,[z0,z1,z405,z9,z3,z4,z5]),(0,[z0,z7,z9,z3,z4,z259,z5]),(1,[z0,z14,z1,z3,z176,z5]),(0,[z0,z1,z25,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z4,z158,z5]),(0,[z0,z1,z9,z3,z296,z10,z5]),(0,[z406,z0,z1,z9,z3,z4,z5]),(0,[z0,z31,z1,z9,z3,z10,z5])],[(0,[z98,z0,z142,z9,z3,z4,z5]),(0,[z0,z1,z9,z121,z3,z407,z5]),(0,[z0,z1,z9,z3,z4,z408,z5]),(0,[z0,z1,z9,z3,z4,z5,z409]),(0,[z0,z110,z14,z1,z3,z4,z5]),(0,[z0,z9,z3,z61,z4,z158,z5]),(0,[z410,z0,z1,z9,z3,z4,z5])],[(0,[z0,z1,z38,z3,z59,z4,z5]),(0,[z0,z411,z1,z9,z3,z4,z5]),(0,[z0,z7,z1,z3,z61,z4,z5]),(0,[z412,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z10,z413,z5])]],
   [[(0,[z53,z0,z1,z9,z3,z10,z5]),(0,[z0,z7,z1,z3,z4,z10,z5]),(0,[z0,z1,z9,z3,z4,z414,z5]),(0,[z0,z1,z9,z3,z4,z5,z45])],[(0,[z66,z0,z1,z9,z3,z414,z5]),(0,[z0,z1,z9,z3,z415,z4,z5])],[(0,[z416,z0,z1,z9,z3,z4,z5]),(0,[z0,z7,z7,z1,z3,z4,z5]),(0,[z0,z7,z1,z3,z4,z355,z5]),(0,[z167,z0,z1,z9,z3,z4,z5])],[(0,[z27,z164,z0,z1,z9,z3,z5]),(0,[z0,z1,z9,z3,z4,z417,z5]),(0,[z0,z1,z418,z9,z3,z4,z5]),(0,[z0,z14,z1,z3,z4,z21,z5]),(0,[z0,z1,z9,z3,z4,z5,z419]),(0,[z0,z1,z65,z3,z4,z10,z5]),(0,[z420,z0,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z421,z4,z5]),(0,[z0,z142,z9,z3,z67,z4,z5]),(0,[z83,z0,z1,z9,z3,z49,z5]),(0,[z0,z7,z1,z3,z4,z54,z5]),(0,[z0,z7,z1,z1,z3,z4,z5]),(0,[z422,z0,z1,z9,z3,z4,z5])],[(1,[z0,z1,z9,z3,z4,z423]),(0,[z52,z83,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z424,z5]),(0,[z0,z1,z295,z3,z4,z158,z5]),(0,[z0,z1,z425,z9,z3,z4,z5])],[(0,[z0,z1,z9,z426,z3,z4,z5]),(0,[z0,z1,z17,z3,z174,z4,z5]),(0,[z427,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z44,z9,z3,z49,z5]),(0,[z0,z32,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z428,z3,z4,z5]),(0,[z0,z14,z7,z9,z3,z4,z5])]],
   [[(0,[z429,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z430,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z10,z5,z55]),(1,[z0,z1,z9,z3,z30,z5]),(0,[z0,z1,z9,z3,z4,z5,z431]),(0,[z0,z432,z1,z9,z3,z4,z5])],[(0,[z0,z1,z1,z9,z3,z4,z5]),(0,[z98,z0,z1,z9,z3,z49,z5]),(0,[z292,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z433,z9,z3,z4,z5]),(0,[z0,z14,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z434,z3,z4,z5]),(0,[z0,z1,z71,z29,z3,z4,z5]),(0,[z0,z1,z9,z3,z435,z10,z5])],[(0,[z0,z1,z9,z3,z4,z436,z5]),(0,[z16,z0,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z4,z423,z5]),(0,[z0,z1,z437,z9,z3,z4,z5]),(0,[z0,z438,z1,z9,z3,z4,z5]),(1,[z0,z7,z1,z3,z4,z5]),(0,[z439,z0,z1,z9,z3,z4,z5]),(1,[z0,z1,z71,z3,z296,z5]),(0,[z440,z0,z1,z9,z3,z49,z5])],[(0,[z19,z0,z1,z9,z3,z49,z5]),(0,[z0,z1,z348,z9,z3,z4,z5]),(0,[z0,z7,z1,z385,z3,z4,z5]),(0,[z0,z400,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z441,z5]),(0,[z0,z1,z9,z3,z442,z4,z5])],[(0,[z0,z7,z1,z3,z4,z296,z5]),(0,[z102,z0,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z4,z443,z5])],[(0,[z0,z1,z9,z3,z4,z444,z5]),(0,[z0,z123,z1,z9,z3,z49,z5])],[(0,[z0,z1,z445,z142,z9,z4,z5]),(0,[z446,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z447,z9,z3,z4,z5]),(0,[z0,z1,z9,z121,z3,z49,z5]),(0,[z0,z1,z9,z3,z49,z54,z5]),(0,[z0,z246,z1,z9,z3,z4,z5]),(0,[z0,z448,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z449,z4,z5]),(0,[z0,z1,z9,z3,z443,z10,z5]),(0,[z0,z1,z9,z450,z3,z4,z5])],[(0,[z0,z1,z9,z451,z3,z4,z5]),(0,[z0,z1,z9,z3,z59,z4,z5]),(0,[z0,z1,z9,z3,z10,z56,z5]),(0,[z0,z1,z9,z452,z3,z4,z5])]],
   [[(0,[z0,z1,z9,z165,z3,z4,z5]),(0,[z0,z453,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z106,z3,z4,z5]),(1,[z1,z9,z3,z4,z5,z334]),(1,[z0,z92,z1,z9,z3,z93])],[(0,[z0,z1,z454,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z455,z5]),(0,[z0,z92,z246,z1,z9,z3,z4]),(0,[z0,z1,z9,z3,z456,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z457]),(0,[z0,z1,z9,z3,z4,z56,z33]),(0,[z0,z1,z9,z3,z4,z5,z458])],[(0,[z0,z7,z1,z3,z4,z158,z5]),(0,[z0,z1,z9,z26,z3,z147,z5]),(0,[z0,z1,z9,z3,z10,z5,z141]),(0,[z0,z1,z44,z3,z174,z4,z5]),(0,[z0,z1,z132,z9,z3,z4,z5])],[(1,[z0,z129,z1,z3,z4,z5]),(0,[z0,z7,z1,z9,z3,z10,z5]),(0,[z0,z1,z71,z9,z3,z61,z5]),(0,[z0,z1,z9,z3,z459,z4,z5]),(0,[z0,z1,z79,z9,z3,z10,z5]),(0,[z0,z92,z1,z9,z3,z48,z5])],[(0,[z19,z1,z9,z3,z4,z173,z5]),(0,[z191,z0,z7,z1,z3,z4,z5]),(0,[z0,z20,z1,z9,z3,z61,z5]),(0,[z0,z1,z9,z3,z4,z5,z403])],[(0,[z0,z8,z1,z9,z3,z4,z5]),(0,[z0,z7,z1,z3,z4,z5,z45]),(0,[z0,z14,z1,z3,z49,z4,z5]),(0,[z0,z1,z9,z3,z4,z35,z45])],[(1,[z0,z1,z81,z3,z4,z5]),(0,[z0,z460,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z296,z5]),(0,[z0,z1,z3,z4,z56,z5,z45]),(0,[z0,z1,z65,z9,z3,z10,z5])],[(0,[z0,z1,z9,z461,z3,z4,z5]),(0,[z0,z462,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z26,z3,z4,z5]),(0,[z463,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z394,z5])]],
   [[(0,[z0,z130,z142,z9,z3,z4,z5]),(0,[z0,z1,z464,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z87])],[(1,[z429,z0,z1,z9,z3,z5]),(0,[z0,z7,z1,z160,z3,z4,z5]),(0,[z465,z0,z1,z9,z3,z4,z5]),(0,[z0,z246,z1,z9,z3,z48,z4]),(0,[z0,z1,z29,z3,z59,z4,z5])],[(0,[z83,z0,z1,z9,z121,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z466]),(1,[z0,z1,z9,z3,z467,z5])],[(0,[z0,z7,z130,z1,z3,z4,z5]),(0,[z0,z1,z9,z103,z3,z4,z5]),(0,[z468,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z198,z3,z61,z4,z5]),(0,[z0,z1,z9,z3,z469,z4,z5]),(1,[z0,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z57,z3,z10,z5]),(1,[z0,z1,z65,z3,z4,z5])],[(0,[z470,z0,z1,z9,z3,z4,z5]),(0,[z471,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z158,z5]),(0,[z0,z246,z1,z9,z3,z4,z259]),(0,[z472,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z93])],[(0,[z0,z265,z1,z142,z3,z4,z5]),(0,[z0,z212,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z473,z5]),(0,[z0,z1,z9,z474,z3,z4,z5]),(0,[z475,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z476])],[(1,[z52,z1,z9,z172,z4,z5])],[(0,[z0,z1,z9,z3,z4,z55,z33]),(0,[z477,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z174,z10,z5]),(0,[z0,z1,z9,z3,z478,z4,z5]),(0,[z0,z1,z9,z3,z49,z5,z45])]],
   [[(0,[z0,z1,z160,z29,z3,z4,z5]),(0,[z0,z1,z71,z9,z3,z10,z5]),(0,[z0,z177,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z479,z3,z4,z5])],[(0,[z0,z1,z9,z480,z3,z4,z5]),(0,[z0,z20,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z481,z3,z4,z5]),(0,[z482,z0,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z483,z4,z5]),(0,[z0,z1,z484,z9,z3,z4,z5]),(0,[z0,z383,z1,z9,z3,z4,z5])],[(0,[z1,z17,z9,z38,z3,z4,z5]),(1,[z0,z347,z9,z3,z4,z5]),(0,[z0,z14,z1,z3,z150,z4,z5]),(0,[z75,z0,z7,z1,z3,z4,z5]),(0,[z0,z130,z1,z9,z3,z49,z5]),(0,[z0,z1,z3,z61,z4,z28,z5]),(0,[z0,z1,z9,z4,z35,z5,z33])],[(0,[z164,z0,z1,z9,z3,z4,z5]),(0,[z0,z7,z1,z3,z59,z4,z5]),(0,[z27,z0,z1,z9,z3,z21,z5]),(0,[z0,z1,z9,z3,z4,z5,z485]),(0,[z0,z1,z9,z3,z3,z10,z5]),(0,[z0,z1,z9,z3,z10,z5,z486])],[(0,[z398,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z38,z3,z10,z5]),(0,[z390,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z487,z9,z3,z4,z5]),(0,[z488,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z158,z10,z5]),(0,[z0,z1,z9,z3,z4,z5,z489]),(0,[z0,z1,z490,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z48,z4,z21])],[(0,[z16,z0,z1,z9,z3,z49,z5]),(0,[z0,z1,z44,z17,z3,z4,z5]),(0,[z0,z32,z14,z1,z3,z4,z5]),(0,[z0,z14,z1,z57,z3,z4,z5]),(0,[z0,z1,z192,z9,z3,z4,z5]),(0,[z0,z491,z1,z9,z3,z4,z5]),(0,[z0,z1,z492,z9,z3,z4,z5])],[(1,[z0,z1,z252,z9,z3,z5]),(0,[z0,z1,z493,z9,z3,z4,z5]),(1,[z0,z1,z9,z494,z3,z4]),(0,[z0,z1,z60,z9,z3,z4,z5])]],
   [[(1,[z6,z8,z9,z3,z4,z5]),(0,[z0,z1,z17,z9,z3,z4,z5]),(0,[z0,z24,z1,z9,z3,z4,z5]),(0,[z495,z0,z1,z9,z3,z4,z5]),(1,[z0,z246,z9,z3,z4,z259]),(0,[z0,z9,z3,z4,z5,z323,z45]),(1,[z0,z1,z240,z9,z3,z5])],[(0,[z292,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z496,z4,z5]),(0,[z0,z1,z9,z3,z4,z497,z5]),(0,[z0,z14,z14,z1,z3,z4,z5]),(0,[z0,z498,z1,z9,z3,z4,z5])],[(1,[z16,z1,z17,z3,z4,z5]),(0,[z0,z14,z1,z3,z172,z4,z5]),(0,[z0,z1,z9,z3,z4,z499,z5]),(0,[z0,z14,z1,z3,z4,z173,z5]),(0,[z0,z1,z9,z3,z4,z5,z500]),(0,[z0,z1,z9,z29,z3,z4,z5])],[(1,[z0,z1,z9,z3,z371,z5]),(0,[z0,z1,z9,z501,z3,z4,z5]),(0,[z0,z1,z9,z3,z173,z10,z5]),(0,[z0,z14,z1,z3,z4,z176,z5]),(0,[z0,z1,z9,z3,z4,z5,z502]),(1,[z0,z1,z3,z260,z10,z5])],[(0,[z446,z0,z1,z142,z9,z3,z4]),(0,[z0,z1,z9,z121,z3,z94,z5]),(0,[z0,z7,z1,z26,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z503,z5]),(0,[z0,z1,z9,z3,z147,z4,z5])],[(0,[z83,z0,z1,z9,z172,z4,z5]),(0,[z0,z1,z9,z504,z3,z4,z5]),(0,[z0,z1,z505,z9,z3,z4,z5]),(1,[z0,z1,z165,z3,z4,z5]),(0,[z0,z1,z9,z3,z116,z4,z5]),(0,[z0,z1,z9,z3,z48,z10,z5])],[(0,[z0,z1,z9,z506,z3,z4,z5]),(0,[z0,z1,z507,z9,z3,z4,z5]),(0,[z0,z1,z508,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z56,z35]),(0,[z0,z1,z9,z3,z48,z4,z93])],[(0,[z0,z72,z1,z9,z3,z4,z5]),(0,[z0,z236,z1,z9,z3,z4,z5]),(0,[z73,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z509,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z510,z5]),(0,[z0,z1,z79,z9,z3,z49,z5]),(0,[z0,z1,z9,z3,z4,z228,z5])]],
   [[(0,[z6,z0,z142,z9,z3,z4,z5]),(0,[z292,z0,z1,z38,z3,z4,z5]),(0,[z0,z14,z1,z38,z3,z4,z5]),(1,[z0,z200,z1,z9,z3,z4]),(0,[z0,z1,z9,z3,z4,z511,z5]),(0,[z0,z1,z9,z3,z512,z4,z5]),(0,[z0,z7,z1,z103,z3,z4,z5]),(1,[z0,z1,z9,z3,z414,z5])],[(0,[z0,z7,z1,z3,z4,z5,z93]),(0,[z0,z1,z3,z513,z4,z158,z5]),(0,[z0,z1,z9,z3,z4,z514,z5]),(0,[z0,z1,z9,z515,z3,z4,z5]),(0,[z0,z1,z9,z3,z516,z4,z5]),(0,[z0,z1,z9,z3,z4,z413,z5])],[(0,[z0,z1,z9,z517,z3,z4,z5]),(1,[z98,z142,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z518]),(0,[z83,z0,z1,z9,z3,z4,z5]),(0,[z52,z66,z0,z1,z9,z4,z5]),(0,[z144,z0,z7,z1,z3,z4,z5]),(0,[z519,z0,z1,z9,z3,z4,z5])],[(0,[z144,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z520,z9,z3,z4,z5]),(0,[z0,z14,z1,z60,z3,z4,z5]),(0,[z75,z0,z246,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z521,z4,z5]),(0,[z522,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z523,z4,z5])],[(0,[z0,z524,z1,z9,z3,z4,z5]),(0,[z525,z0,z1,z9,z3,z4,z5]),(0,[z75,z0,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z10,z259,z5]),(0,[z0,z1,z60,z9,z3,z21,z5]),(0,[z0,z1,z44,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z526,z5])],[(0,[z527,z0,z1,z9,z3,z4,z5]),(0,[z0,z460,z7,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z21,z5,z93])],[(0,[z98,z1,z142,z9,z3,z4,z5]),(0,[z528,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z294,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z529]),(0,[z83,z0,z130,z1,z9,z4,z5]),(0,[z19,z0,z1,z71,z9,z3,z5]),(0,[z27,z0,z7,z1,z3,z4,z5]),(1,[z0,z7,z103,z3,z4,z5]),(0,[z0,z530,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z531,z4,z5]),(0,[z354,z0,z1,z9,z3,z4,z5])],[(0,[z98,z0,z1,z9,z3,z4,z5]),(0,[z0,z532,z1,z9,z3,z4,z5]),(0,[z27,z0,z14,z1,z3,z4,z5]),(0,[z66,z0,z9,z3,z67,z4,z5]),(0,[z0,z1,z160,z9,z3,z10,z5])]],
   [[(0,[z533,z0,z1,z9,z3,z4,z5]),(1,[z0,z14,z7,z3,z4,z5]),(0,[z0,z7,z1,z3,z4,z259,z5]),(0,[z0,z42,z7,z1,z3,z4,z5]),(0,[z0,z14,z1,z3,z48,z4,z5]),(0,[z0,z534,z1,z9,z3,z4,z5]),(0,[z440,z0,z1,z9,z3,z4,z5])],[(0,[z19,z0,z1,z9,z3,z4,z5]),(0,[z0,z42,z14,z1,z3,z4,z5]),(0,[z535,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z334])],[(0,[z0,z1,z9,z3,z4,z5,z55]),(0,[z0,z1,z9,z3,z67,z10,z5]),(0,[z0,z1,z9,z536,z3,z4,z5]),(1,[z0,z123,z1,z9,z10,z5])],[(0,[z429,z0,z1,z142,z9,z3,z5]),(1,[z446,z0,z1,z9,z3,z4]),(0,[z0,z1,z9,z3,z4,z537,z5]),(0,[z164,z1,z9,z3,z150,z4,z5]),(0,[z0,z14,z1,z3,z4,z35,z5]),(1,[z0,z1,z9,z3,z116,z5]),(0,[z0,z1,z9,z3,z174,z49,z5]),(0,[z0,z1,z240,z9,z3,z4,z5]),(0,[z0,z123,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z5,z93])],[(0,[z0,z1,z9,z121,z3,z4,z5]),(0,[z538,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z539]),(0,[z0,z1,z9,z540,z3,z4,z5]),(0,[z0,z541,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z542,z3,z4,z5]),(0,[z0,z543,z1,z9,z3,z4,z5]),(0,[z0,z1,z71,z9,z3,z49,z5]),(0,[z0,z1,z60,z9,z3,z59,z5]),(0,[z0,z1,z9,z3,z4,z254,z5])],[(0,[z0,z544,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z545,z4,z5]),(0,[z0,z1,z3,z174,z4,z5,z45]),(0,[z0,z1,z9,z546,z3,z4,z5]),(0,[z0,z1,z547,z9,z3,z4,z5]),(0,[z548,z0,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z549,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z550,z5]),(0,[z0,z14,z1,z9,z3,z176,z5]),(0,[z0,z1,z9,z3,z551,z4,z5]),(0,[z0,z1,z9,z3,z552,z49,z5])],[(0,[z0,z7,z1,z29,z3,z4,z5]),(0,[z0,z14,z20,z1,z3,z4,z5]),(0,[z0,z14,z1,z44,z3,z4,z5])]],
   [[(0,[z553,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z554,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z61,z5])],[(0,[z0,z1,z555,z9,z3,z4,z5]),(0,[z0,z1,z9,z556,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z193]),(0,[z557,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z56,z5]),(1,[z0,z1,z132,z3,z4,z5])],[(0,[z558,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z17,z9,z3,z4,z423]),(0,[z52,z0,z1,z9,z3,z4,z559]),(0,[z0,z14,z1,z25,z3,z4,z5]),(0,[z75,z0,z25,z9,z3,z4,z5]),(0,[z0,z1,z560,z9,z3,z4,z5]),(0,[z280,z0,z1,z9,z3,z10,z5])],[(0,[z98,z6,z1,z9,z3,z4,z5]),(0,[z0,z1,z142,z9,z3,z10,z5]),(0,[z0,z92,z20,z1,z9,z3,z5])],[(0,[z561,z0,z1,z9,z3,z4,z5]),(0,[z52,z0,z236,z9,z3,z4,z5]),(0,[z0,z562,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z141]),(0,[z0,z1,z160,z9,z29,z4,z5]),(0,[z563,z0,z1,z9,z3,z4,z5]),(1,[z0,z1,z9,z3,z5,z403]),(1,[z0,z1,z9,z49,z10,z5])],[(0,[z0,z1,z9,z3,z4,z564,z5]),(0,[z0,z1,z9,z3,z4,z5,z565]),(0,[z0,z14,z1,z3,z67,z4,z5]),(0,[z0,z1,z9,z26,z3,z153,z5])],[(0,[z0,z1,z9,z3,z10,z5,z33]),(0,[z566,z0,z1,z9,z3,z4,z5])],[(0,[z0,z265,z1,z9,z3,z4,z5]),(1,[z0,z1,z430,z9,z3,z5]),(0,[z0,z1,z9,z3,z4,z567,z5]),(0,[z0,z1,z568,z9,z3,z4,z5]),(0,[z0,z32,z1,z9,z57,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z569])]],
   [[(0,[z570,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z571,z9,z3,z4,z5]),(0,[z0,z42,z1,z9,z3,z467,z5])],[(0,[z6,z0,z1,z2,z3,z4,z5]),(0,[z52,z1,z9,z3,z172,z4,z5]),(0,[z52,z1,z9,z3,z4,z54,z5]),(0,[z572,z0,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z4,z573,z5]),(0,[z0,z7,z1,z3,z4,z5,z33]),(0,[z0,z1,z9,z574,z3,z4,z5]),(1,[z0,z1,z163,z3,z4,z5])],[(0,[z0,z1,z9,z575,z3,z4,z5]),(0,[z0,z14,z1,z106,z3,z4,z5]),(0,[z66,z0,z1,z9,z3,z49,z5]),(0,[z0,z576,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z577,z49,z5])],[(0,[z0,z578,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z407,z4,z5]),(0,[z579,z0,z1,z9,z3,z4,z5])],[(0,[z66,z83,z0,z1,z9,z4,z5]),(0,[z0,z1,z9,z3,z580,z4,z5]),(0,[z0,z1,z9,z3,z4,z581,z5]),(0,[z0,z1,z9,z3,z49,z10,z5]),(0,[z0,z1,z9,z3,z4,z5,z582])],[(0,[z0,z1,z9,z3,z4,z5,z583]),(0,[z0,z584,z1,z9,z3,z4,z5]),(0,[z0,z585,z1,z9,z3,z4,z5])],[(0,[z0,z7,z1,z3,z4,z5,z55]),(0,[z0,z42,z1,z160,z3,z4,z5])]],
   [[(0,[z356,z0,z14,z1,z3,z4,z5]),(0,[z0,z14,z1,z285,z3,z4,z5]),(0,[z66,z0,z1,z9,z3,z325,z5]),(1,[z0,z130,z9,z26,z4,z5]),(0,[z75,z0,z1,z9,z3,z49,z5])],[(1,[z292,z1,z38,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z586,z5]),(0,[z0,z7,z1,z121,z3,z4,z5]),(0,[z0,z130,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z26,z3,z4,z320]),(0,[z0,z1,z9,z3,z4,z587,z5]),(0,[z0,z1,z9,z3,z260,z10,z5])],[(0,[z83,z0,z14,z1,z3,z4,z5]),(0,[z0,z588,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z589,z4,z5]),(0,[z0,z42,z1,z9,z3,z187,z5]),(0,[z0,z590,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z57,z3,z4,z35])],[(0,[z204,z0,z1,z9,z3,z4,z5]),(1,[z0,z1,z294,z3,z4,z5]),(0,[z0,z591,z1,z9,z3,z4,z5]),(0,[z0,z1,z160,z9,z3,z49,z5]),(0,[z0,z1,z9,z3,z10,z21,z5])],[(0,[z592,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z435,z5])],[(0,[z0,z593,z1,z9,z3,z4,z5]),(0,[z0,z1,z594,z9,z3,z4,z5]),(0,[z0,z92,z7,z1,z3,z4,z5])],[(0,[z52,z0,z1,z9,z121,z4,z5]),(0,[z0,z213,z1,z9,z3,z4,z5]),(0,[z0,z7,z1,z3,z4,z56,z5]),(0,[z0,z92,z14,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z67,z49,z5]),(0,[z0,z1,z9,z3,z4,z5,z486])],[(0,[z98,z0,z14,z1,z3,z4,z5]),(0,[z19,z164,z1,z9,z3,z4,z5]),(1,[z164,z1,z9,z3,z150,z5]),(0,[z0,z1,z9,z3,z4,z595,z5])]],
   [[(0,[z164,z0,z1,z9,z3,z173,z5]),(0,[z596,z0,z1,z9,z3,z4,z5])],[(0,[z0,z1,z38,z3,z174,z4,z5]),(0,[z19,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z5,z55]),(0,[z0,z7,z1,z3,z4,z5,z141]),(0,[z27,z0,z1,z9,z3,z158,z5]),(0,[z0,z597,z1,z9,z3,z4,z5])],[(0,[z0,z1,z17,z3,z4,z5,z45]),(0,[z598,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z599,z4,z5]),(0,[z0,z9,z26,z3,z67,z4,z5]),(1,[z0,z1,z3,z545,z4,z5]),(0,[z0,z42,z1,z3,z59,z4,z5]),(0,[z0,z123,z1,z9,z106,z4,z5])],[(0,[z600,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z44,z38,z3,z4,z5]),(0,[z0,z601,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z150,z10,z5]),(1,[z0,z14,z1,z3,z116,z5]),(0,[z0,z123,z14,z1,z3,z4,z5]),(0,[z602,z0,z1,z9,z3,z4,z5])],[(0,[z0,z1,z71,z17,z3,z4,z5]),(0,[z0,z1,z9,z3,z603,z4,z5]),(1,[z53,z1,z9,z3,z4,z54]),(0,[z0,z14,z1,z3,z4,z311,z5]),(0,[z0,z1,z25,z9,z3,z49,z5]),(0,[z0,z1,z9,z3,z604,z4,z5]),(0,[z0,z1,z9,z3,z605,z4,z5]),(0,[z606,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z607,z5]),(0,[z0,z1,z9,z3,z608,z4,z5])],[(0,[z52,z0,z1,z9,z3,z4,z303]),(0,[z0,z609,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z610,z5]),(1,[z0,z1,z9,z3,z4,z131]),(0,[z0,z1,z9,z3,z611,z4,z5]),(0,[z75,z0,z1,z9,z3,z4,z141]),(0,[z75,z0,z92,z1,z9,z3,z4]),(0,[z0,z1,z9,z3,z612,z4,z5]),(0,[z0,z1,z79,z9,z3,z4,z5]),(0,[z0,z1,z79,z9,z3,z4,z56])],[(0,[z0,z1,z430,z9,z38,z3,z5]),(0,[z0,z14,z1,z3,z317,z4,z5]),(0,[z41,z0,z1,z9,z3,z49,z5]),(0,[z280,z0,z1,z9,z3,z49,z5]),(0,[z0,z92,z1,z9,z3,z4,z21])],[(0,[z613,z0,z1,z9,z3,z4,z5]),(0,[z53,z0,z1,z9,z3,z49,z5]),(0,[z0,z130,z9,z26,z3,z4,z5]),(0,[z0,z1,z154,z3,z4,z5,z141]),(0,[z0,z1,z614,z9,z3,z4,z5]),(1,[z0,z1,z9,z3,z228,z5])]],
   [[(0,[z0,z1,z615,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z616]),(0,[z0,z1,z9,z617,z3,z4,z5])],[(0,[z52,z144,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z618]),(0,[z0,z1,z9,z3,z619,z4,z5]),(0,[z0,z1,z620,z9,z3,z4,z5]),(0,[z0,z1,z364,z9,z3,z10,z5]),(0,[z621,z0,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z172,z10,z5]),(0,[z53,z0,z1,z9,z3,z4,z55]),(0,[z0,z1,z9,z3,z513,z4,z5]),(0,[z0,z1,z622,z9,z3,z4,z5]),(0,[z0,z1,z623,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z624,z4,z5]),(0,[z0,z1,z625,z9,z3,z4,z5]),(0,[z626,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z627]),(0,[z0,z1,z9,z3,z49,z5,z141]),(0,[z0,z1,z60,z9,z3,z296,z5])],[(0,[z0,z1,z628,z9,z3,z4,z5]),(0,[z164,z0,z1,z71,z9,z3,z5]),(1,[z0,z1,z206,z3,z4,z5]),(1,[z0,z1,z3,z4,z28,z5]),(0,[z0,z1,z9,z29,z3,z194,z5]),(1,[z0,z1,z9,z3,z526,z5]),(0,[z0,z1,z9,z57,z3,z526,z5]),(0,[z0,z1,z9,z3,z629,z4,z5])],[(0,[z0,z1,z9,z3,z630,z4,z5]),(0,[z0,z1,z9,z631,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z5]),(0,[z53,z0,z1,z9,z3,z4,z54]),(0,[z0,z632,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z633])],[(0,[z0,z634,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z494,z3,z172,z4]),(0,[z0,z1,z9,z3,z4,z5,z635]),(0,[z0,z1,z9,z3,z4,z259,z5]),(0,[z0,z1,z9,z3,z4,z636,z5])],[(0,[z0,z1,z9,z3,z4,z303,z5]),(0,[z0,z130,z1,z9,z67,z4,z5]),(0,[z0,z1,z9,z3,z4,z637,z5]),(0,[z0,z387,z1,z9,z3,z4,z5])]],
   [[(0,[z0,z1,z9,z3,z4,z94,z5]),(0,[z53,z0,z246,z1,z9,z3,z4]),(0,[z0,z32,z7,z1,z3,z4,z5]),(0,[z0,z14,z1,z3,z61,z4,z5]),(0,[z0,z1,z26,z3,z545,z4,z5])],[(0,[z6,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z100,z9,z3,z4,z5]),(0,[z52,z0,z1,z9,z172,z4,z5]),(0,[z0,z1,z9,z3,z4,z638,z5]),(0,[z0,z14,z1,z3,z4,z10,z5]),(0,[z0,z1,z60,z9,z3,z158,z5]),(0,[z0,z1,z9,z3,z49,z49,z5])],[(1,[z83,z1,z9,z121,z4,z5]),(1,[z0,z1,z9,z3,z407,z5]),(0,[z0,z1,z9,z3,z639,z4,z5]),(0,[z0,z7,z1,z3,z96,z4,z5]),(0,[z0,z1,z9,z640,z3,z4,z5]),(0,[z641,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z71,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z10,z115,z5])],[(0,[z292,z0,z7,z1,z3,z4,z5]),(0,[z642,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z150,z5]),(0,[z144,z0,z1,z9,z3,z4,z45]),(0,[z0,z14,z7,z1,z3,z4,z5]),(0,[z75,z0,z1,z9,z3,z4,z35]),(0,[z0,z643,z1,z9,z3,z4,z5]),(0,[z0,z246,z9,z3,z4,z259,z5]),(0,[z0,z1,z104,z9,z3,z49,z5]),(1,[z0,z1,z9,z3,z629,z5]),(0,[z0,z1,z9,z57,z3,z629,z5])],[(0,[z0,z1,z445,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z644,z5]),(0,[z0,z645,z1,z9,z3,z4,z5]),(0,[z439,z0,z7,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z5,z89,z141]),(0,[z0,z1,z9,z3,z552,z4,z5])],[(0,[z0,z1,z9,z3,z646,z4,z5]),(0,[z647,z0,z1,z9,z3,z4,z5]),(0,[z19,z0,z1,z9,z3,z173,z5]),(1,[z0,z1,z348,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z648,z5]),(0,[z0,z14,z1,z3,z4,z54,z5]),(0,[z0,z14,z1,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z649,z4,z5]),(1,[z0,z643,z1,z9,z3,z5]),(1,[z0,z1,z258,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z650])],[(0,[z52,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z651,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z652,z4,z5]),(0,[z0,z8,z130,z9,z3,z4,z5]),(0,[z653,z0,z1,z9,z3,z4,z5]),(1,[z0,z40,z1,z3,z4,z5]),(0,[z654,z0,z1,z9,z3,z4,z5]),(0,[z0,z655,z1,z9,z3,z4,z5])]],
   [[(0,[z69,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z656,z4,z5]),(1,[z144,z1,z9,z3,z4,z55]),(0,[z0,z657,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z128,z49,z5]),(0,[z0,z1,z9,z163,z3,z4,z5])],[(0,[z0,z658,z1,z9,z3,z4,z5]),(1,[z0,z1,z37,z9,z3,z5]),(0,[z0,z1,z659,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z660,z5]),(1,[z0,z1,z295,z3,z4,z5]),(0,[z0,z661,z1,z9,z3,z4,z5])],[(0,[z52,z0,z130,z1,z9,z4,z5]),(0,[z0,z7,z1,z9,z3,z49,z5]),(0,[z0,z1,z3,z4,z260,z10,z5])],[(0,[z0,z1,z160,z17,z3,z4,z5]),(0,[z0,z400,z1,z9,z3,z4,z158]),(0,[z0,z1,z9,z3,z4,z662,z5]),(0,[z0,z1,z29,z3,z174,z4,z5]),(0,[z0,z1,z9,z3,z4,z5,z663])],[(0,[z0,z1,z9,z3,z664,z4,z5]),(0,[z164,z0,z20,z1,z9,z3,z5]),(0,[z84,z0,z1,z9,z3,z4,z5]),(1,[z0,z1,z154,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z665,z5])],[(0,[z0,z1,z9,z3,z4,z666,z5]),(0,[z0,z1,z9,z3,z4,z667,z5]),(0,[z0,z14,z1,z3,z4,z296,z5]),(0,[z0,z1,z9,z3,z4,z668,z5]),(0,[z0,z1,z9,z669,z3,z4,z5]),(0,[z0,z670,z1,z9,z3,z4,z5]),(0,[z671,z0,z1,z9,z3,z4,z5]),(0,[z0,z123,z1,z9,z4,z10,z5])],[(0,[z0,z7,z1,z142,z3,z4,z5]),(0,[z0,z672,z1,z9,z3,z4,z5]),(0,[z0,z7,z246,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z595,z5]),(0,[z0,z1,z9,z3,z4,z302,z5])],[(1,[z0,z1,z445,z9,z4,z5]),(0,[z0,z1,z9,z3,z673,z4,z5]),(0,[z0,z1,z9,z494,z3,z4,z5]),(0,[z0,z7,z1,z79,z3,z4,z5]),(0,[z0,z1,z71,z9,z3,z21,z5])]],
   [[(0,[z0,z7,z8,z1,z3,z4,z5]),(0,[z0,z1,z17,z9,z3,z4,z391]),(0,[z0,z1,z9,z3,z4,z4,z5]),(0,[z0,z1,z9,z3,z58,z4,z5]),(0,[z0,z1,z9,z674,z3,z4,z5]),(0,[z0,z1,z9,z3,z155,z49,z5]),(0,[z0,z1,z9,z57,z3,z4,z33]),(0,[z0,z1,z9,z3,z4,z5,z33])],[(0,[z0,z1,z37,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z577,z4,z5]),(0,[z66,z0,z1,z9,z3,z4,z5]),(1,[z0,z1,z3,z4,z607,z5]),(0,[z0,z32,z1,z9,z3,z10,z5])],[(0,[z0,z675,z1,z9,z3,z4,z5]),(0,[z0,z643,z1,z9,z3,z5,z141]),(0,[z0,z92,z1,z60,z9,z3,z5]),(0,[z0,z1,z9,z3,z4,z5,z676]),(1,[z0,z1,z9,z3,z49,z5]),(0,[z248,z0,z1,z9,z3,z10,z5]),(0,[z677,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z57,z3,z49,z5])],[(0,[z16,z0,z1,z38,z3,z4,z5]),(0,[z0,z14,z1,z3,z4,z158,z5]),(0,[z0,z109,z1,z9,z3,z4,z5]),(0,[z0,z9,z3,z4,z259,z5,z141]),(0,[z0,z1,z3,z4,z607,z5,z141]),(0,[z0,z1,z9,z3,z4,z45,z33]),(0,[z0,z1,z9,z3,z678,z4,z5])],[(0,[z292,z0,z1,z9,z3,z10,z5]),(1,[z0,z1,z9,z3,z4,z559]),(0,[z0,z1,z9,z3,z4,z5,z559]),(0,[z144,z1,z9,z3,z4,z5,z55]),(0,[z0,z14,z1,z9,z3,z10,z5]),(0,[z0,z1,z160,z9,z174,z4,z5]),(1,[z0,z299,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z4,z679,z5]),(1,[z0,z7,z1,z3,z10,z5]),(0,[z27,z0,z1,z9,z3,z61,z5]),(0,[z0,z680,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z467,z4,z5]),(0,[z0,z1,z9,z3,z4,z681,z5])],[(0,[z52,z0,z1,z9,z3,z211,z5]),(0,[z0,z1,z9,z3,z172,z49,z5]),(0,[z144,z1,z9,z121,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z682,z5]),(0,[z0,z7,z1,z3,z174,z4,z5]),(1,[z0,z14,z1,z3,z10,z5]),(0,[z0,z14,z1,z3,z4,z5,z45]),(0,[z0,z1,z9,z3,z4,z5,z683]),(0,[z0,z1,z9,z3,z4,z5,z684]),(0,[z0,z1,z3,z4,z259,z5,z274])],[(0,[z0,z1,z9,z685,z3,z4,z5]),(0,[z0,z1,z9,z686,z3,z4,z5]),(1,[z0,z1,z9,z3,z325,z5]),(0,[z0,z1,z9,z3,z687,z4,z5]),(1,[z0,z1,z3,z513,z4,z5]),(0,[z0,z1,z71,z9,z3,z59,z5]),(0,[z0,z1,z9,z688,z3,z4,z5])]],
   [[(0,[z53,z144,z1,z9,z3,z4,z5]),(0,[z0,z689,z1,z9,z3,z4,z5]),(0,[z0,z20,z1,z9,z3,z49,z5])],[(0,[z0,z1,z690,z9,z3,z4,z5]),(1,[z0,z7,z3,z4,z259,z5]),(0,[z0,z1,z160,z9,z3,z4,z5]),(1,[z0,z9,z3,z4,z5,z323]),(0,[z0,z691,z1,z9,z3,z4,z5]),(0,[z0,z692,z1,z9,z3,z4,z5])],[(0,[z0,z1,z81,z9,z3,z4,z5]),(0,[z327,z0,z1,z9,z3,z4,z5]),(0,[z0,z14,z1,z160,z3,z4,z5])],[(0,[z693,z0,z1,z9,z3,z4,z5]),(0,[z0,z7,z1,z71,z3,z4,z5]),(0,[z337,z0,z1,z9,z3,z4,z5]),(0,[z0,z694,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z106,z3,z10,z5]),(0,[z0,z1,z9,z3,z3,z49,z5]),(0,[z0,z695,z1,z9,z3,z4,z5])],[(0,[z398,z0,z1,z142,z9,z4,z5]),(0,[z696,z0,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z38,z3,z49,z5]),(0,[z0,z1,z347,z9,z3,z4,z5]),(0,[z0,z1,z9,z140,z3,z4,z5]),(0,[z0,z14,z130,z1,z3,z4,z5]),(0,[z0,z697,z1,z9,z3,z4,z5]),(0,[z698,z0,z1,z9,z3,z4,z5]),(0,[z699,z0,z1,z9,z3,z4,z5]),(1,[z0,z1,z9,z3,z4,z193])],[(0,[z0,z1,z9,z3,z4,z700,z5]),(0,[z0,z1,z9,z3,z701,z4,z5]),(0,[z0,z40,z1,z3,z67,z4,z5]),(0,[z0,z1,z9,z3,z49,z259,z5]),(0,[z0,z1,z3,z59,z4,z296,z5]),(0,[z0,z1,z9,z3,z4,z21,z5])],[(0,[z702,z0,z1,z9,z3,z4,z5]),(0,[z0,z703,z1,z9,z3,z4,z5]),(0,[z164,z0,z7,z1,z3,z4,z5]),(0,[z144,z0,z1,z9,z3,z10,z5]),(0,[z0,z1,z9,z3,z4,z245,z5]),(0,[z0,z1,z9,z3,z4,z5,z343])],[(0,[z0,z1,z100,z142,z9,z3,z4]),(0,[z0,z1,z704,z9,z3,z4,z5]),(0,[z164,z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z9,z705,z3,z4,z5]),(0,[z0,z1,z9,z3,z706,z4,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z9,z707,z4,z5]),(0,[z75,z144,z0,z7,z3,z4]),(0,[z75,z0,z7,z3,z4,z259]),(0,[z0,z14,z1,z3,z4,z193])],[],[(0,[z0,z1,z9,z3,z4,z708]),(0,[z0,z1,z9,z3,z709,z5])],[(0,[z0,z1,z206,z3,z4,z56]),(0,[z0,z1,z3,z4,z28,z5]),(0,[z0,z42,z1,z174,z4,z193]),(0,[z0,z1,z710,z3,z10,z5]),(0,[z0,z1,z9,z3,z526,z5])],[(0,[z83,z1,z9,z711,z4,z5]),(0,[z0,z1,z9,z712,z4,z5]),(0,[z0,z1,z713,z3,z4,z5])],[(0,[z0,z1,z714,z3,z4,z5]),(0,[z0,z1,z3,z59,z194,z5]),(0,[z0,z1,z60,z3,z715,z5])],[(0,[z0,z1,z9,z3,z4,z716]),(0,[z0,z1,z3,z717,z4,z5]),(0,[z0,z1,z9,z3,z4,z718]),(0,[z0,z719,z1,z3,z4,z5]),(0,[z0,z1,z720,z3,z4,z5])],[(0,[z0,z1,z79,z3,z4,z74]),(0,[z0,z1,z3,z4,z721,z5])],[(0,[z0,z14,z1,z252,z3,z5]),(0,[z0,z722,z1,z9,z3,z4]),(0,[z0,z7,z383,z3,z4,z5])],[(0,[z0,z1,z723,z3,z4,z5]),(0,[z0,z7,z1,z3,z4,z724]),(0,[z0,z7,z77,z3,z4,z5])],[(0,[z0,z1,z9,z3,z10,z391]),(0,[z0,z1,z725,z3,z4,z5]),(0,[z0,z1,z726,z174,z4,z5])],[(0,[z0,z1,z9,z3,z727,z5]),(0,[z0,z1,z37,z3,z59,z5])],[(0,[z0,z1,z108,z3,z49,z5]),(0,[z0,z1,z9,z3,z728,z5]),(0,[z0,z1,z258,z3,z4,z5]),(0,[z75,z0,z154,z3,z4,z141]),(0,[z0,z1,z729,z9,z3,z5]),(0,[z0,z92,z1,z9,z3,z224])],[(0,[z1,z9,z3,z4,z5,z730])],[(0,[z0,z1,z9,z3,z731,z5]),(0,[z144,z1,z9,z3,z4,z559]),(0,[z0,z7,z732,z3,z4,z5]),(0,[z0,z14,z25,z3,z49,z5]),(0,[z390,z1,z9,z3,z47,z5]),(0,[z0,z32,z1,z9,z49,z33])],[(0,[z0,z1,z9,z3,z733,z5]),(0,[z0,z1,z9,z3,z734,z5]),(0,[z0,z14,z732,z3,z4,z5]),(0,[z27,z0,z295,z3,z158,z5]),(0,[z0,z79,z3,z4,z323,z45])]],
   [[(0,[z0,z735,z1,z9,z3,z4]),(0,[z0,z1,z37,z9,z3,z5]),(0,[z0,z1,z160,z3,z4,z391]),(0,[z410,z1,z17,z3,z4,z5]),(0,[z0,z1,z732,z3,z4,z5]),(0,[z0,z1,z9,z3,z736,z5]),(0,[z0,z1,z3,z513,z176,z5]),(0,[z167,z1,z9,z3,z49,z5])],[(0,[z0,z1,z9,z3,z4,z737]),(0,[z0,z1,z430,z3,z5,z45]),(0,[z0,z738,z9,z3,z4,z5]),(0,[z0,z1,z3,z739,z4,z5])],[(0,[z740,z0,z1,z9,z3,z4]),(0,[z0,z1,z160,z29,z49,z5])],[(0,[z167,z1,z9,z3,z4,z55]),(0,[z0,z1,z741,z9,z3,z4])],[],[(0,[z75,z0,z319,z9,z3,z4])],[(0,[z0,z1,z9,z3,z742,z5]),(0,[z164,z14,z1,z3,z150,z5]),(0,[z167,z1,z9,z3,z4,z54]),(0,[z0,z1,z3,z743,z4,z5])],[(0,[z0,z1,z9,z3,z744,z5]),(0,[z0,z1,z9,z3,z745,z5]),(0,[z0,z1,z9,z3,z746,z5]),(0,[z0,z747,z9,z3,z4,z5]),(0,[z748,z1,z9,z3,z10,z5])],[(1,[z0,z1,z9,z4,z749])],[(0,[z0,z1,z750,z3,z4,z5]),(0,[z0,z1,z9,z3,z751,z5]),(0,[z0,z1,z3,z715,z296,z5]),(0,[z0,z92,z1,z9,z3,z343])],[(0,[z0,z1,z37,z165,z3,z5]),(0,[z0,z7,z130,z26,z4,z5]),(0,[z0,z1,z752,z3,z4,z5]),(0,[z753,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z4,z559]),(0,[z754,z0,z7,z1,z3,z5]),(0,[z0,z14,z1,z3,z755,z5]),(0,[z0,z14,z130,z26,z4,z5])],[(0,[z0,z1,z9,z4,z5,z756]),(0,[z0,z14,z1,z3,z4,z131]),(0,[z0,z1,z71,z3,z176,z5]),(0,[z0,z1,z9,z3,z757,z5]),(0,[z0,z1,z758,z3,z4,z5]),(0,[z0,z1,z9,z4,z749,z33])],[(0,[z0,z236,z9,z3,z4,z5]),(0,[z759,z0,z1,z9,z3,z5]),(0,[z0,z7,z609,z3,z4,z5]),(0,[z548,z1,z9,z3,z4,z54]),(0,[z69,z209,z1,z3,z4,z5]),(0,[z27,z0,z3,z513,z158,z5]),(0,[z0,z9,z3,z4,z760,z141]),(0,[z0,z1,z71,z450,z3,z5])],[(0,[z398,z446,z0,z1,z9,z4]),(0,[z1,z9,z3,z4,z54,z618]),(0,[z0,z14,z1,z3,z228,z5]),(0,[z0,z761,z1,z9,z3,z49])],[(0,[z0,z1,z100,z252,z9,z3]),(0,[z0,z130,z9,z86,z4,z5]),(0,[z0,z1,z762,z9,z3,z5])]],
   [[(0,[z0,z20,z379,z9,z3,z5]),(0,[z0,z763,z1,z3,z4,z5]),(0,[z1,z9,z3,z764,z4,z5])],[(0,[z765,z0,z1,z9,z3,z4]),(0,[z0,z9,z3,z4,z5,z766]),(0,[z0,z1,z71,z3,z194,z5])],[(0,[z0,z1,z9,z3,z767,z5]),(0,[z83,z1,z454,z9,z4,z5])],[(0,[z0,z14,z1,z3,z526,z5]),(0,[z0,z1,z9,z3,z768,z5])],[(0,[z0,z769,z9,z3,z4,z5])],[(0,[z0,z265,z1,z3,z4,z5]),(0,[z0,z129,z1,z3,z10,z5]),(0,[z0,z1,z9,z3,z4,z770]),(0,[z0,z9,z3,z4,z5,z771]),(0,[z52,z1,z294,z172,z4,z5]),(0,[z0,z1,z9,z363,z4,z33])],[(0,[z0,z1,z772,z3,z4,z5])],[(0,[z0,z14,z7,z3,z116,z5]),(0,[z0,z1,z773,z3,z4,z5])],[(0,[z0,z7,z1,z3,z407,z5]),(0,[z27,z0,z330,z9,z3,z5])],[(0,[z446,z0,z129,z1,z3,z4]),(0,[z0,z7,z299,z3,z4,z5]),(0,[z0,z1,z9,z3,z10,z774]),(0,[z0,z32,z1,z9,z4,z749])],[(0,[z0,z1,z9,z711,z4,z5]),(0,[z0,z14,z299,z3,z4,z5]),(0,[z0,z1,z44,z3,z4,z587]),(0,[z0,z1,z65,z3,z207,z5])],[(0,[z0,z1,z775,z3,z4,z5]),(0,[z0,z1,z776,z3,z4,z5]),(0,[z0,z1,z3,z28,z10,z5])],[(0,[z398,z0,z129,z1,z4,z5]),(0,[z0,z1,z9,z777,z4,z5]),(0,[z0,z14,z1,z3,z778,z5]),(0,[z0,z779,z1,z9,z3,z5]),(0,[z0,z597,z1,z174,z4,z5]),(0,[z0,z1,z780,z3,z10,z5])],[(0,[z0,z7,z593,z3,z4,z5]),(0,[z14,z1,z3,z4,z5,z334]),(0,[z75,z0,z154,z3,z4,z5]),(0,[z0,z781,z1,z9,z3,z5]),(0,[z0,z1,z9,z581,z10,z5])],[(0,[z782,z0,z1,z3,z4,z5])],[(0,[z0,z1,z783,z3,z4,z5]),(0,[z0,z1,z784,z3,z4,z5])]],
   [[(0,[z0,z1,z65,z3,z413,z5]),(0,[z0,z1,z364,z3,z260,z5]),(0,[z0,z1,z3,z49,z785,z5])],[(0,[z0,z675,z7,z3,z4,z5]),(0,[z0,z1,z786,z3,z4,z5]),(0,[z0,z7,z3,z4,z216,z5]),(0,[z0,z1,z9,z57,z526,z35])],[(0,[z0,z7,z651,z3,z4,z5]),(0,[z0,z1,z9,z787,z4,z5]),(0,[z0,z1,z9,z3,z788,z5]),(0,[z0,z1,z9,z3,z4,z789]),(0,[z0,z790,z1,z3,z4,z5])],[(0,[z0,z791,z9,z3,z4,z5]),(0,[z0,z1,z71,z504,z3,z5]),(0,[z0,z1,z9,z247,z49,z5])],[(0,[z0,z1,z9,z3,z792,z5]),(0,[z0,z1,z793,z9,z3,z5]),(0,[z0,z1,z9,z3,z794,z5])],[(0,[z6,z8,z81,z3,z4,z5]),(0,[z6,z7,z8,z3,z4,z5]),(0,[z0,z347,z9,z3,z10,z5]),(0,[z0,z1,z795,z3,z4,z5]),(0,[z0,z92,z14,z1,z3,z93]),(0,[z0,z1,z3,z4,z5,z796]),(0,[z0,z1,z797,z9,z3,z5])],[(0,[z0,z1,z798,z3,z4,z5]),(0,[z0,z1,z9,z656,z10,z5]),(0,[z0,z1,z29,z3,z116,z5]),(0,[z0,z1,z799,z3,z4,z5])],[(0,[z0,z1,z9,z3,z94,z5]),(0,[z0,z1,z800,z3,z4,z5]),(0,[z0,z1,z71,z3,z262,z5]),(0,[z0,z14,z1,z3,z745,z5]),(0,[z0,z1,z9,z3,z801,z5]),(0,[z27,z0,z9,z3,z245,z158]),(0,[z0,z42,z1,z174,z4,z97]),(0,[z0,z9,z3,z802,z4,z5])],[(0,[z0,z1,z100,z9,z3,z4]),(0,[z0,z803,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z804]),(0,[z0,z1,z9,z106,z49,z5])],[(0,[z0,z805,z1,z9,z3,z4]),(0,[z0,z1,z9,z3,z806,z5]),(0,[z0,z1,z3,z10,z5,z274])],[(0,[z0,z7,z1,z3,z4,z559]),(0,[z0,z807,z1,z9,z3,z4]),(0,[z0,z1,z271,z3,z59,z5]),(0,[z0,z123,z1,z260,z10,z5])],[(0,[z0,z14,z1,z3,z4,z559])],[(0,[z16,z1,z17,z3,z10,z5]),(0,[z0,z1,z3,z4,z808,z5]),(0,[z0,z14,z25,z3,z4,z5]),(0,[z0,z1,z9,z3,z809,z5])],[(0,[z0,z7,z3,z4,z5,z810]),(0,[z0,z1,z811,z3,z414,z5]),(0,[z0,z1,z812,z3,z4,z5])],[(0,[z398,z0,z1,z9,z813,z5]),(0,[z167,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z814,z5])],[(0,[z0,z1,z815,z9,z3,z5]),(0,[z0,z1,z9,z3,z816,z5]),(0,[z0,z9,z3,z49,z5,z323])]],
   [[(0,[z0,z817,z1,z3,z4,z5]),(0,[z0,z92,z88,z1,z9,z3]),(0,[z0,z1,z160,z29,z4,z5])],[(0,[z0,z129,z1,z3,z49,z5]),(0,[z0,z1,z37,z71,z3,z5]),(0,[z0,z1,z818,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z819])],[(0,[z0,z7,z1,z3,z4,z193]),(0,[z0,z820,z1,z3,z4,z5])],[(0,[z0,z1,z3,z4,z510,z45]),(0,[z0,z1,z9,z49,z283,z5])],[(0,[z98,z142,z9,z3,z10,z5]),(0,[z0,z1,z100,z445,z9,z4]),(0,[z0,z1,z9,z3,z5,z821]),(0,[z0,z1,z9,z478,z49,z5])],[(0,[z0,z1,z9,z3,z822,z5]),(0,[z0,z14,z3,z275,z4,z5]),(0,[z0,z1,z823,z3,z10,z5])],[(0,[z0,z1,z824,z3,z4,z5]),(0,[z0,z1,z3,z116,z5,z87]),(0,[z0,z1,z285,z174,z4,z5])],[(0,[z0,z20,z198,z3,z61,z5]),(0,[z0,z1,z9,z3,z825,z5]),(0,[z0,z1,z9,z826,z4,z5]),(0,[z0,z1,z9,z551,z10,z5]),(0,[z0,z827,z1,z3,z4,z5])],[(0,[z0,z1,z9,z3,z828,z5]),(0,[z0,z7,z103,z3,z10,z5]),(0,[z0,z1,z9,z3,z4,z829]),(1,[z0,z1,z3,z830,z5]),(0,[z0,z32,z14,z1,z4,z33]),(0,[z0,z1,z79,z3,z49,z45]),(0,[z0,z1,z831,z3,z4,z5]),(0,[z0,z1,z832,z9,z3,z5])],[(0,[z0,z1,z833,z9,z3,z5]),(0,[z0,z1,z9,z3,z834,z5])],[(0,[z0,z7,z1,z252,z3,z5]),(0,[z0,z835,z1,z9,z4,z5]),(0,[z0,z836,z1,z3,z4,z5]),(0,[z837,z0,z1,z9,z3,z5]),(0,[z0,z1,z838,z3,z10,z5])],[(0,[z0,z1,z9,z3,z839,z5]),(0,[z53,z1,z9,z3,z4,z62]),(0,[z0,z1,z9,z3,z840,z5]),(0,[z0,z1,z841,z3,z4,z5]),(0,[z0,z32,z1,z9,z171,z33])],[(0,[z0,z123,z1,z65,z10,z5]),(0,[z0,z1,z9,z388,z49,z5]),(0,[z0,z1,z842,z3,z4,z5])],[(0,[z0,z1,z192,z3,z49,z5]),(1,[z0,z1,z726,z4,z5]),(0,[z0,z1,z710,z3,z4,z5])],[(0,[z52,z1,z9,z172,z4,z559]),(0,[z0,z1,z843,z140,z3,z5]),(0,[z0,z400,z1,z60,z9,z3]),(0,[z0,z9,z3,z4,z259,z760]),(0,[z0,z9,z3,z844,z49,z5])],[(0,[z0,z236,z9,z3,z4,z303])]],
   [[(0,[z0,z14,z246,z3,z4,z259])],[],[(0,[z0,z845,z1,z9,z3,z5])],[(0,[z0,z1,z3,z830,z10,z5]),(0,[z0,z1,z9,z3,z49,z320]),(0,[z0,z1,z3,z10,z5,z22])],[(0,[z0,z846,z9,z3,z4,z5]),(0,[z0,z847,z1,z3,z4,z5])],[(0,[z0,z200,z14,z1,z3,z4]),(0,[z53,z0,z1,z163,z3,z4]),(0,[z0,z1,z9,z3,z848,z5]),(0,[z0,z1,z3,z4,z56,z849]),(0,[z440,z1,z9,z3,z577,z5]),(0,[z0,z387,z1,z9,z3,z343])],[(0,[z0,z1,z9,z850,z4,z5]),(0,[z0,z42,z1,z96,z4,z5]),(0,[z0,z1,z9,z3,z851,z5])],[(0,[z0,z1,z9,z3,z211,z5]),(0,[z0,z1,z852,z3,z4,z5]),(0,[z0,z14,z1,z3,z94,z5]),(0,[z0,z1,z9,z451,z10,z5]),(0,[z0,z400,z7,z1,z3,z4]),(0,[z0,z1,z9,z3,z4,z97])],[(0,[z16,z1,z17,z3,z49,z5]),(0,[z164,z7,z1,z3,z150,z5]),(0,[z0,z14,z1,z106,z49,z5]),(0,[z0,z9,z3,z4,z5,z853]),(0,[z854,z0,z9,z3,z10,z5])],[(0,[z0,z383,z9,z3,z128,z5])],[(0,[z0,z14,z3,z4,z5,z323])],[(0,[z16,z209,z1,z3,z4,z5]),(1,[z0,z9,z3,z4,z760])],[(0,[z855,z1,z9,z3,z4,z5]),(0,[z0,z299,z3,z59,z4,z5]),(0,[z0,z1,z9,z3,z4,z849])],[(0,[z0,z856,z1,z3,z4,z5]),(0,[z0,z400,z1,z9,z3,z49]),(0,[z102,z1,z9,z3,z254,z5]),(0,[z0,z857,z1,z3,z4,z5])],[(0,[z0,z1,z858,z9,z3,z4]),(0,[z606,z8,z9,z3,z4,z5]),(0,[z0,z7,z1,z3,z4,z131]),(0,[z0,z1,z9,z96,z10,z5]),(0,[z0,z209,z1,z3,z116,z5]),(0,[z0,z383,z9,z3,z61,z5])],[(0,[z0,z14,z571,z3,z4,z5]),(0,[z0,z859,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z5,z860])]],
   [[(0,[z326,z142,z9,z3,z4,z5]),(0,[z0,z1,z861,z3,z4,z5]),(0,[z164,z1,z397,z9,z3,z5]),(0,[z0,z7,z1,z3,z228,z5])],[(0,[z429,z0,z265,z1,z3,z5]),(0,[z0,z7,z3,z156,z4,z5]),(0,[z0,z130,z9,z26,z4,z131]),(0,[z0,z1,z29,z726,z4,z5]),(0,[z0,z1,z3,z70,z4,z45])],[(0,[z0,z1,z3,z4,z5,z862]),(0,[z27,z0,z400,z1,z9,z3]),(0,[z0,z1,z9,z863,z4,z5])],[(0,[z0,z1,z9,z3,z864,z5]),(0,[z292,z1,z38,z3,z10,z5])],[(0,[z0,z1,z9,z310,z49,z5]),(0,[z0,z1,z3,z59,z4,z193])],[(0,[z0,z7,z1,z3,z526,z5]),(0,[z167,z32,z1,z9,z3,z4])],[(0,[z0,z1,z865,z2,z3,z5]),(0,[z0,z1,z192,z3,z153,z5]),(0,[z0,z1,z9,z3,z866,z5]),(0,[z0,z1,z71,z3,z296,z5])],[(0,[z337,z0,z1,z317,z4,z5])],[(0,[z0,z1,z9,z3,z867,z5]),(0,[z0,z1,z3,z4,z868,z5]),(0,[z0,z7,z1,z3,z4,z718])],[(0,[z0,z1,z9,z3,z49,z391]),(0,[z0,z869,z236,z3,z4,z5]),(0,[z0,z7,z3,z4,z5,z274]),(0,[z75,z0,z643,z9,z3,z141])],[(0,[z0,z1,z3,z4,z5,z870]),(0,[z0,z20,z9,z3,z443,z5])],[(0,[z0,z1,z9,z3,z871,z5]),(0,[z0,z1,z9,z3,z872,z5]),(0,[z144,z438,z1,z9,z3,z4]),(0,[z0,z1,z3,z4,z5,z274]),(0,[z0,z1,z3,z545,z4,z131]),(0,[z0,z92,z1,z65,z3,z5]),(0,[z0,z873,z1,z3,z4,z5])],[(0,[z0,z1,z9,z874,z4,z5]),(0,[z0,z1,z875,z3,z4,z5]),(0,[z0,z1,z108,z3,z4,z303]),(0,[z144,z0,z1,z163,z3,z4]),(0,[z0,z92,z1,z9,z3,z93])],[(0,[z1,z9,z711,z172,z4,z5]),(0,[z0,z1,z9,z3,z876,z5]),(0,[z0,z1,z3,z4,z56,z87])],[(0,[z0,z1,z877,z3,z4,z5]),(0,[z53,z1,z9,z3,z10,z54]),(0,[z191,z0,z1,z3,z4,z74]),(0,[z0,z1,z9,z878,z10,z5])],[(0,[z0,z1,z9,z879,z4,z5]),(0,[z0,z129,z1,z3,z4,z5]),(0,[z0,z880,z9,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z881]),(0,[z0,z7,z520,z3,z4,z5]),(0,[z0,z400,z1,z295,z3,z4])]],
   [[(0,[z0,z882,z1,z3,z4,z5])],[(0,[z0,z14,z25,z3,z176,z5]),(0,[z0,z1,z883,z3,z4,z5]),(0,[z0,z1,z9,z3,z884,z5])],[(0,[z0,z1,z9,z49,z226,z5]),(0,[z0,z1,z9,z49,z878,z5])],[(0,[z0,z1,z885,z3,z4,z5])],[(0,[z1,z17,z861,z3,z4,z5]),(0,[z0,z886,z1,z3,z4,z5])],[(0,[z398,z0,z1,z9,z767,z5]),(0,[z0,z1,z3,z174,z4,z391]),(0,[z0,z1,z294,z3,z371,z5]),(0,[z0,z887,z9,z3,z49,z5])],[(0,[z0,z14,z1,z445,z4,z5]),(0,[z0,z1,z206,z3,z10,z5]),(0,[z0,z7,z1,z3,z4,z97]),(0,[z0,z9,z26,z888,z4,z5]),(0,[z0,z130,z26,z545,z4,z5]),(0,[z0,z1,z192,z3,z147,z5]),(0,[z0,z1,z9,z3,z467,z5]),(0,[z0,z1,z79,z3,z4,z45]),(0,[z0,z1,z889,z3,z4,z5])],[(0,[z0,z14,z1,z3,z211,z5]),(0,[z0,z243,z1,z9,z10,z5]),(0,[z0,z1,z9,z3,z890,z5]),(0,[z0,z14,z1,z3,z4,z97])],[(0,[z0,z1,z9,z4,z891,z5]),(0,[z0,z1,z9,z3,z4,z892]),(0,[z164,z1,z348,z3,z150,z5]),(0,[z0,z1,z9,z3,z5,z893]),(0,[z0,z1,z9,z481,z10,z5]),(0,[z0,z1,z9,z3,z5,z894]),(0,[z0,z1,z9,z3,z895,z5])],[(0,[z0,z1,z3,z4,z5,z849])],[(0,[z0,z1,z9,z3,z4,z896]),(1,[z0,z732,z3,z4,z5]),(0,[z0,z1,z160,z29,z194,z5])],[(0,[z0,z1,z9,z3,z4,z897]),(0,[z164,z1,z165,z3,z150,z5]),(0,[z0,z1,z192,z3,z4,z5]),(0,[z0,z1,z3,z10,z898,z5])],[(0,[z0,z1,z9,z3,z147,z320]),(0,[z0,z400,z20,z1,z9,z3]),(0,[z0,z154,z3,z4,z259,z5]),(0,[z0,z9,z3,z844,z4,z5]),(0,[z0,z9,z3,z10,z899,z5])],[(0,[z0,z1,z108,z3,z4,z5]),(0,[z0,z1,z9,z208,z10,z5]),(0,[z0,z14,z534,z3,z4,z5]),(0,[z75,z167,z1,z9,z3,z4])],[(0,[z0,z213,z1,z385,z4,z5])],[(0,[z292,z1,z38,z3,z49,z5]),(0,[z0,z900,z236,z3,z4,z5]),(0,[z0,z20,z9,z3,z61,z5]),(0,[z0,z1,z3,z10,z5,z901]),(0,[z0,z32,z1,z9,z4,z33])]],
   [[(0,[z0,z1,z9,z3,z187,z5])],[(0,[z429,z0,z14,z1,z3,z5]),(0,[z0,z1,z9,z3,z4,z320]),(0,[z0,z40,z1,z3,z10,z5]),(0,[z0,z1,z3,z5,z403,z22])],[(0,[z0,z902,z9,z3,z4,z5]),(0,[z144,z1,z9,z3,z10,z55]),(0,[z0,z7,z3,z4,z264,z5]),(0,[z0,z1,z198,z3,z10,z5])],[(0,[z0,z1,z9,z494,z3,z4]),(0,[z0,z400,z1,z9,z3,z10]),(0,[z0,z1,z3,z4,z260,z5])],[],[(0,[z439,z1,z17,z3,z4,z5]),(0,[z0,z14,z3,z4,z444,z5]),(0,[z0,z1,z903,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z22])],[(0,[z16,z1,z17,z3,z4,z5]),(0,[z0,z1,z9,z3,z904,z5]),(0,[z0,z1,z154,z3,z10,z5])],[(0,[z0,z1,z9,z3,z905,z5])],[(0,[z83,z1,z9,z121,z407,z5]),(0,[z0,z1,z906,z9,z3,z5]),(0,[z0,z14,z113,z3,z4,z5]),(0,[z0,z1,z9,z3,z907,z5])],[(0,[z0,z1,z445,z9,z10,z5]),(0,[z0,z1,z17,z3,z116,z5]),(0,[z0,z1,z9,z3,z211,z303])],[(0,[z52,z1,z9,z172,z211,z5]),(0,[z53,z1,z9,z3,z49,z54]),(0,[z41,z0,z9,z3,z394,z5]),(0,[z0,z908,z1,z9,z3,z5])],[(0,[z0,z14,z1,z100,z3,z4]),(0,[z292,z1,z37,z38,z3,z5]),(0,[z0,z14,z3,z459,z4,z5]),(0,[z0,z1,z3,z909,z4,z5]),(0,[z0,z1,z3,z910,z4,z5])],[(0,[z98,z446,z142,z9,z3,z4]),(0,[z0,z200,z1,z9,z3,z4]),(0,[z0,z1,z9,z3,z414,z5]),(0,[z0,z246,z258,z3,z4,z259]),(0,[z0,z1,z65,z3,z59,z5]),(0,[z0,z1,z9,z3,z878,z5])],[(0,[z53,z1,z9,z3,z4,z911]),(0,[z75,z0,z9,z3,z4,z74]),(0,[z84,z0,z1,z3,z176,z5]),(0,[z0,z912,z9,z3,z4,z5])],[(0,[z0,z14,z807,z1,z3,z4])],[(0,[z913,z142,z9,z3,z4,z5]),(0,[z519,z0,z7,z3,z4,z5]),(0,[z0,z1,z3,z146,z10,z5]),(0,[z0,z1,z823,z3,z4,z5]),(0,[z0,z1,z9,z3,z48,z21])]],
   [[(0,[z0,z9,z3,z4,z5,z760])],[(0,[z0,z25,z732,z3,z4,z5])],[(0,[z19,z689,z1,z9,z3,z5]),(0,[z0,z7,z246,z3,z4,z259]),(0,[z0,z1,z3,z4,z5,z914]),(0,[z0,z915,z9,z3,z4,z5])],[(0,[z0,z916,z9,z3,z4,z5]),(0,[z52,z236,z9,z172,z4,z5]),(0,[z0,z1,z9,z3,z917,z5]),(0,[z0,z643,z1,z3,z607,z5]),(0,[z0,z1,z80,z3,z48,z21])],[(0,[z0,z347,z9,z3,z49,z5]),(0,[z0,z1,z9,z3,z918,z5]),(0,[z0,z1,z9,z278,z10,z5]),(0,[z0,z1,z3,z5,z919,z274])],[(0,[z0,z1,z9,z3,z4,z920]),(0,[z0,z921,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z5,z922])],[(0,[z0,z1,z9,z10,z667,z5])],[(0,[z446,z0,z7,z1,z3,z4]),(0,[z0,z1,z9,z3,z4,z391]),(0,[z0,z1,z44,z3,z4,z423]),(0,[z0,z1,z923,z3,z4,z5]),(0,[z0,z1,z9,z63,z10,z5]),(0,[z0,z1,z132,z3,z228,z5])],[(0,[z0,z7,z3,z4,z311,z5]),(0,[z0,z1,z9,z3,z715,z5])],[(0,[z0,z1,z9,z3,z924,z5]),(0,[z0,z7,z1,z3,z94,z5]),(0,[z0,z1,z44,z3,z4,z355]),(0,[z0,z1,z925,z3,z4,z5]),(0,[z0,z42,z1,z174,z467,z5]),(0,[z0,z1,z44,z3,z4,z222]),(0,[z0,z1,z9,z70,z10,z5])],[(0,[z398,z0,z7,z1,z4,z5]),(0,[z0,z1,z2,z3,z10,z5]),(0,[z0,z1,z9,z3,z926,z5]),(0,[z0,z7,z1,z106,z49,z5]),(0,[z0,z1,z9,z3,z4,z927]),(0,[z0,z1,z271,z3,z552,z5])],[(0,[z0,z1,z3,z4,z849,z45])],[(1,[z913,z9,z3,z4,z5]),(0,[z0,z928,z1,z3,z4,z5]),(0,[z0,z7,z3,z4,z5,z323])],[(0,[z446,z0,z1,z9,z3,z49]),(0,[z0,z1,z9,z3,z929,z5]),(0,[z0,z40,z1,z3,z49,z5]),(0,[z0,z1,z9,z3,z930,z10])],[(0,[z0,z1,z9,z3,z371,z559]),(0,[z144,z1,z9,z3,z49,z55]),(0,[z0,z1,z931,z3,z49,z5])],[(0,[z53,z0,z299,z9,z3,z4]),(0,[z0,z1,z932,z3,z4,z5])]],
   [[(0,[z0,z1,z3,z933,z4,z5]),(0,[z0,z236,z9,z3,z371,z5]),(0,[z0,z934,z1,z3,z4,z5]),(0,[z167,z7,z1,z3,z4,z5]),(0,[z0,z14,z1,z3,z187,z5]),(0,[z0,z541,z1,z9,z10,z5]),(0,[z0,z1,z160,z29,z30,z5]),(0,[z0,z1,z9,z49,z10,z5]),(0,[z0,z1,z163,z3,z228,z5])],[(0,[z0,z7,z162,z3,z4,z5]),(0,[z0,z14,z1,z3,z4,z320]),(0,[z167,z14,z1,z3,z4,z5]),(0,[z0,z1,z178,z3,z4,z56])],[(0,[z0,z1,z3,z935,z4,z5]),(0,[z0,z1,z3,z936,z49,z5])],[(0,[z98,z142,z9,z3,z49,z5]),(0,[z0,z937,z1,z3,z4,z5]),(0,[z0,z1,z3,z938,z4,z5]),(0,[z0,z7,z249,z3,z4,z5]),(0,[z0,z42,z1,z174,z187,z5]),(0,[z0,z31,z1,z9,z3,z486])],[(0,[z0,z1,z9,z3,z4,z939]),(0,[z579,z1,z17,z3,z4,z5]),(0,[z144,z1,z9,z3,z4,z911]),(0,[z0,z460,z1,z3,z58,z5]),(0,[z748,z1,z9,z3,z4,z5])],[(0,[z52,z1,z9,z711,z4,z5]),(0,[z0,z940,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z941,z5]),(0,[z0,z1,z3,z726,z4,z5]),(0,[z248,z1,z9,z3,z115,z5])],[(0,[z0,z1,z942,z3,z4,z5])],[(0,[z0,z1,z9,z943,z4,z5]),(0,[z0,z7,z103,z3,z49,z5])],[(0,[z75,z0,z7,z3,z10,z5]),(0,[z0,z14,z1,z3,z822,z5])],[(0,[z0,z944,z347,z3,z4,z5])],[(0,[z0,z1,z9,z136,z49,z5])],[(0,[z0,z7,z3,z10,z259,z5]),(0,[z0,z1,z3,z945,z4,z5]),(0,[z0,z946,z1,z9,z3,z5])],[(0,[z27,z0,z9,z3,z947,z5])],[(0,[z292,z1,z38,z3,z4,z5]),(0,[z16,z1,z861,z3,z4,z5]),(0,[z0,z1,z240,z17,z3,z5]),(0,[z0,z1,z44,z3,z10,z56]),(0,[z0,z1,z3,z4,z898,z5])],[(0,[z0,z9,z3,z4,z899,z5]),(0,[z0,z14,z1,z3,z840,z5])],[(0,[z0,z14,z1,z3,z48,z21]),(0,[z0,z1,z9,z3,z153,z320]),(0,[z0,z299,z79,z3,z4,z5])]],
   [[(0,[z52,z1,z108,z172,z4,z5]),(0,[z948,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z949,z5])],[(0,[z0,z950,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z911]),(0,[z0,z1,z3,z4,z5,z901]),(0,[z0,z1,z9,z49,z404,z5])],[(0,[z144,z1,z9,z686,z3,z4]),(0,[z75,z0,z9,z3,z4,z396])],[(0,[z0,z944,z1,z3,z4,z5]),(0,[z0,z14,z1,z3,z917,z5]),(0,[z0,z1,z951,z3,z4,z5])],[],[(0,[z0,z1,z811,z3,z4,z5]),(0,[z0,z1,z9,z3,z952,z5]),(0,[z0,z32,z1,z163,z4,z33])],[(0,[z144,z0,z299,z9,z3,z4]),(0,[z0,z1,z9,z3,z953,z5]),(0,[z0,z14,z448,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z774]),(0,[z0,z1,z9,z3,z155,z302])],[(0,[z98,z252,z142,z9,z3,z5]),(0,[z0,z14,z1,z3,z4,z391])],[(0,[z429,z0,z1,z9,z3,z5]),(0,[z0,z7,z1,z445,z4,z5]),(0,[z53,z1,z9,z3,z4,z54]),(0,[z327,z0,z1,z96,z4,z5]),(0,[z0,z1,z9,z3,z5,z954]),(0,[z0,z1,z3,z4,z5,z955]),(0,[z956,z1,z9,z3,z4,z5])],[(0,[z0,z7,z1,z3,z211,z5]),(0,[z0,z1,z780,z3,z4,z5]),(0,[z0,z14,z1,z3,z851,z5]),(0,[z0,z1,z9,z3,z957,z5])],[(0,[z0,z1,z9,z3,z10,z5]),(0,[z1,z913,z9,z3,z4,z5])],[(0,[z0,z9,z3,z958,z4,z5]),(0,[z0,z959,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z960]),(0,[z0,z299,z71,z3,z4,z5]),(0,[z0,z1,z9,z452,z4,z35])],[(0,[z0,z1,z961,z3,z4,z5])],[(0,[z0,z1,z962,z9,z3,z5]),(0,[z19,z1,z9,z3,z728,z5]),(0,[z963,z1,z9,z3,z4,z5]),(0,[z111,z0,z1,z3,z4,z87]),(0,[z0,z1,z3,z146,z941,z5]),(0,[z0,z1,z9,z567,z10,z5]),(0,[z0,z1,z964,z9,z3,z5])],[(0,[z0,z1,z9,z3,z965,z5]),(0,[z0,z1,z9,z3,z4,z966]),(0,[z0,z1,z80,z3,z10,z5])],[(0,[z0,z1,z9,z3,z4,z967])]],
   [[(0,[z0,z7,z1,z96,z10,z5]),(0,[z0,z14,z1,z49,z10,z5])],[(0,[z0,z14,z661,z3,z4,z5]),(0,[z0,z1,z60,z3,z116,z5]),(0,[z0,z20,z9,z3,z947,z5]),(0,[z0,z1,z3,z968,z4,z5]),(0,[z0,z1,z9,z3,z4,z749])],[(0,[z0,z347,z9,z3,z4,z5]),(0,[z0,z1,z9,z380,z4,z35]),(0,[z75,z0,z7,z3,z4,z33]),(0,[z0,z130,z9,z888,z4,z5]),(0,[z0,z1,z9,z13,z49,z5])],[(0,[z446,z0,z1,z9,z3,z10]),(0,[z0,z1,z969,z9,z3,z4]),(0,[z0,z1,z71,z3,z4,z193])],[(0,[z429,z0,z1,z445,z9,z5]),(0,[z52,z200,z1,z9,z3,z4]),(0,[z75,z0,z7,z3,z49,z5]),(0,[z7,z1,z3,z4,z5,z334])],[(0,[z0,z1,z9,z3,z970,z5]),(0,[z0,z1,z9,z3,z971,z5]),(0,[z66,z0,z7,z67,z4,z5])],[(0,[z0,z1,z252,z9,z3,z5]),(0,[z8,z913,z9,z3,z4,z5]),(0,[z0,z1,z294,z3,z4,z559]),(0,[z0,z1,z71,z3,z595,z5]),(0,[z0,z1,z65,z3,z260,z5])],[(0,[z0,z1,z240,z9,z3,z5])],[(0,[z0,z972,z1,z9,z3,z5]),(0,[z0,z236,z294,z3,z4,z5]),(0,[z0,z7,z543,z3,z4,z5]),(0,[z0,z266,z1,z3,z116,z5]),(0,[z0,z1,z973,z3,z4,z5])],[(0,[z0,z1,z3,z974,z4,z5]),(0,[z975,z0,z1,z9,z3,z4]),(0,[z0,z976,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z977])],[(0,[z0,z1,z978,z3,z4,z5]),(0,[z0,z299,z17,z3,z4,z5]),(0,[z0,z1,z979,z3,z4,z5]),(0,[z0,z1,z3,z260,z10,z5])],[(0,[z0,z980,z9,z3,z4,z5]),(0,[z144,z1,z206,z3,z4,z55]),(0,[z0,z40,z1,z3,z4,z5])],[(0,[z0,z981,z9,z3,z4,z5]),(0,[z144,z1,z9,z3,z4,z55])],[(0,[z0,z7,z1,z100,z3,z4]),(0,[z0,z1,z44,z3,z116,z5]),(0,[z982,z1,z9,z3,z4,z5]),(0,[z0,z1,z65,z3,z119,z5]),(0,[z0,z1,z9,z4,z35,z749])],[(0,[z0,z1,z9,z3,z983,z5]),(0,[z0,z92,z1,z9,z3,z684]),(0,[z75,z0,z3,z4,z607,z141]),(0,[z1,z9,z3,z49,z5,z334])],[(0,[z0,z984,z1,z3,z4,z5]),(0,[z1,z9,z3,z4,z54,z911]),(0,[z985,z1,z9,z3,z4,z5]),(0,[z0,z14,z25,z3,z116,z5]),(0,[z0,z1,z3,z4,z5,z986]),(0,[z0,z498,z1,z9,z10,z5])]],
   [[(0,[z0,z1,z987,z3,z4,z5]),(0,[z0,z1,z3,z936,z4,z5])],[(0,[z98,z142,z9,z3,z4,z5]),(0,[z0,z1,z9,z378,z10,z5]),(0,[z75,z0,z7,z3,z4,z141]),(0,[z0,z7,z3,z49,z394,z5])],[(0,[z0,z1,z252,z445,z9,z5]),(0,[z0,z1,z9,z3,z988,z5])],[(0,[z0,z1,z989,z3,z4,z5])],[(0,[z990,z1,z9,z3,z4,z5])],[(0,[z0,z1,z206,z3,z49,z5]),(0,[z0,z1,z405,z3,z4,z45]),(0,[z0,z7,z103,z3,z4,z5]),(0,[z0,z643,z14,z1,z3,z5]),(0,[z0,z543,z9,z3,z61,z5]),(0,[z0,z1,z9,z3,z991,z5])],[(0,[z0,z1,z9,z3,z49,z5]),(0,[z398,z429,z0,z1,z9,z5]),(0,[z0,z287,z1,z9,z10,z5])],[(0,[z0,z992,z9,z3,z4,z5]),(0,[z0,z1,z160,z378,z4,z5]),(0,[z0,z1,z838,z3,z4,z5]),(0,[z0,z1,z9,z3,z993,z5])],[(0,[z0,z7,z645,z3,z4,z5]),(0,[z0,z7,z1,z3,z467,z5])],[(0,[z0,z994,z1,z3,z4,z5]),(0,[z0,z123,z7,z1,z10,z5]),(0,[z0,z14,z1,z3,z467,z5]),(0,[z167,z1,z9,z3,z4,z45])],[(0,[z0,z1,z995,z9,z3,z5]),(0,[z0,z1,z996,z3,z4,z5]),(0,[z0,z7,z1,z3,z4,z892]),(0,[z0,z14,z1,z3,z10,z5]),(0,[z0,z1,z9,z3,z5,z997]),(0,[z1,z998,z9,z3,z4,z5])],[(0,[z0,z14,z1,z3,z4,z960]),(0,[z0,z1,z3,z116,z176,z5]),(0,[z0,z1,z9,z3,z325,z5]),(0,[z0,z1,z9,z218,z49,z5])],[(0,[z1,z9,z121,z4,z5,z307])],[(0,[z0,z1,z3,z999,z94,z5]),(0,[z0,z7,z3,z4,z259,z5]),(0,[z0,z42,z1,z174,z10,z5]),(0,[z0,z1,z79,z240,z3,z45]),(0,[z0,z1000,z1,z9,z3,z10])],[(0,[z98,z7,z142,z3,z4,z5]),(0,[z0,z1,z1001,z3,z4,z5])],[(0,[z98,z14,z142,z3,z4,z5]),(0,[z75,z0,z7,z3,z4,z35])]],
   [[(0,[z1,z9,z3,z150,z728,z5]),(0,[z0,z7,z232,z3,z4,z5]),(0,[z0,z1002,z1,z9,z3,z5]),(0,[z0,z130,z192,z26,z4,z5]),(0,[z0,z1,z9,z3,z1003,z5])],[(0,[z0,z1,z9,z3,z4,z1004]),(0,[z0,z1,z9,z3,z1005,z5]),(0,[z1,z9,z3,z4,z911,z55]),(0,[z0,z1,z9,z3,z4,z1006]),(0,[z0,z1,z198,z3,z49,z5])],[(0,[z0,z7,z1,z3,z187,z5]),(0,[z1,z9,z3,z4,z5,z1007])],[(0,[z16,z1,z17,z3,z4,z423]),(0,[z0,z7,z1,z3,z4,z320]),(0,[z27,z0,z14,z3,z158,z5]),(0,[z0,z1,z9,z3,z5,z403])],[(0,[z0,z1008,z1,z3,z4,z5])],[(0,[z0,z7,z1,z494,z3,z4]),(0,[z854,z0,z9,z3,z4,z5]),(0,[z0,z14,z1,z3,z970,z5]),(0,[z0,z9,z888,z67,z4,z5]),(0,[z0,z1,z3,z4,z1009,z5]),(0,[z0,z1,z154,z3,z49,z5])],[(0,[z0,z1,z9,z4,z5,z1010]),(0,[z0,z1,z1011,z3,z4,z5]),(0,[z0,z1,z430,z9,z3,z5]),(0,[z0,z14,z1,z494,z3,z4]),(0,[z164,z1,z9,z3,z254,z5]),(0,[z0,z130,z9,z26,z4,z320]),(0,[z0,z887,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z1012,z5]),(0,[z0,z1,z3,z1013,z414,z5]),(0,[z0,z9,z3,z947,z158,z5])],[(0,[z0,z1,z445,z9,z49,z5]),(0,[z0,z1,z9,z57,z10,z35])],[(0,[z0,z1,z9,z3,z1014,z4]),(0,[z0,z1015,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z1016,z5]),(0,[z0,z1,z1017,z3,z4,z5]),(0,[z0,z1018,z1,z3,z4,z5])],[(0,[z0,z1,z1019,z3,z4,z5]),(0,[z0,z42,z1,z726,z4,z5]),(0,[z0,z1,z3,z10,z5,z1020]),(0,[z0,z1,z3,z4,z1021,z5])],[(0,[z356,z1,z38,z3,z4,z5]),(0,[z52,z1,z9,z494,z172,z4]),(0,[z0,z1,z9,z3,z4,z1022]),(0,[z0,z1,z1023,z3,z49,z5])],[(0,[z0,z1,z9,z3,z10,z303]),(0,[z0,z1,z3,z1024,z10,z5]),(0,[z0,z25,z3,z4,z5,z274]),(0,[z0,z1,z71,z3,z681,z5])],[(0,[z52,z1,z9,z172,z10,z5]),(0,[z0,z1,z1025,z9,z3,z5])],[(0,[z985,z7,z1,z3,z4,z5]),(0,[z0,z7,z1,z3,z414,z5]),(0,[z0,z1,z3,z146,z49,z5]),(0,[z0,z1,z9,z474,z4,z35]),(0,[z0,z9,z3,z10,z5,z323])],[(0,[z0,z14,z1,z3,z414,z5]),(0,[z0,z1,z9,z3,z947,z5])]],
   [[(0,[z0,z1026,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z1027,z5]),(0,[z0,z1,z3,z4,z5,z1028]),(0,[z0,z1,z3,z545,z4,z320]),(0,[z0,z1,z1029,z3,z4,z5])],[(0,[z0,z236,z9,z3,z4,z559]),(0,[z0,z7,z1,z3,z48,z21])],[(0,[z0,z1,z9,z3,z4,z1030]),(0,[z75,z0,z7,z3,z4,z5]),(0,[z0,z1,z3,z4,z311,z45]),(0,[z0,z1,z9,z3,z49,z245])],[(0,[z0,z1031,z1,z9,z3,z5]),(0,[z0,z1,z9,z3,z1032,z5]),(0,[z0,z1,z65,z3,z187,z5]),(0,[z0,z1,z9,z3,z48,z302])],[(0,[z0,z347,z9,z3,z4,z303]),(0,[z52,z200,z1,z9,z172,z4]),(0,[z0,z1,z9,z282,z49,z5])],[(0,[z0,z1,z3,z4,z1033,z5]),(0,[z0,z1,z9,z3,z1034,z5]),(0,[z52,z347,z9,z172,z4,z5]),(0,[z0,z1035,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z1036])],[(0,[z0,z1,z9,z3,z4,z1037]),(0,[z0,z7,z1,z3,z918,z5]),(0,[z0,z32,z1,z132,z4,z33])],[(0,[z0,z1,z1038,z3,z4,z5]),(0,[z0,z14,z1,z3,z993,z5]),(0,[z0,z110,z1,z285,z4,z5])],[(0,[z0,z7,z585,z3,z4,z5]),(0,[z0,z1,z9,z3,z1039,z93])],[(0,[z0,z1,z2,z3,z49,z5]),(0,[z0,z7,z1,z3,z4,z391]),(0,[z83,z1,z9,z121,z94,z5]),(0,[z0,z1,z71,z3,z28,z5]),(0,[z0,z42,z1,z174,z49,z5])],[(0,[z0,z1040,z1,z9,z3,z10])],[(0,[z52,z1,z9,z656,z4,z5]),(0,[z0,z1,z1041,z3,z4,z5])],[(0,[z0,z1,z9,z3,z1042,z5])],[(0,[z0,z1,z1043,z3,z4,z5]),(0,[z75,z0,z7,z3,z48,z4])],[(0,[z0,z1,z3,z4,z5,z1044]),(0,[z0,z1,z9,z542,z10,z5])],[(0,[z0,z1,z9,z3,z1045,z5])]],
   [[(0,[z398,z0,z130,z9,z4,z5]),(0,[z0,z1,z108,z3,z371,z5])],[(0,[z0,z1,z3,z4,z999,z5]),(0,[z0,z246,z9,z3,z4,z370])],[(0,[z0,z1,z294,z3,z211,z5]),(0,[z0,z7,z1,z49,z10,z5]),(0,[z0,z42,z1,z3,z116,z5])],[(0,[z0,z1,z206,z3,z4,z5]),(0,[z0,z14,z1,z3,z5,z403]),(0,[z167,z1,z1046,z3,z4,z5]),(0,[z0,z1,z9,z3,z48,z1039])],[(0,[z0,z14,z3,z43,z4,z5]),(0,[z0,z1,z3,z59,z187,z5]),(0,[z0,z1,z9,z57,z49,z35])],[(0,[z0,z1,z9,z3,z1047,z5]),(0,[z0,z1,z9,z3,z1048,z5])],[(0,[z0,z1,z9,z3,z4,z1049]),(0,[z0,z1,z9,z3,z1050,z5])],[(0,[z0,z1051,z1,z3,z4,z5]),(0,[z1052,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z49,z303]),(0,[z0,z1,z9,z3,z1053,z5]),(0,[z0,z1054,z9,z3,z4,z5])],[(0,[z0,z265,z1,z252,z3,z5]),(0,[z0,z1,z1055,z3,z4,z5]),(0,[z0,z1,z9,z3,z1056,z5])],[(0,[z0,z130,z594,z9,z4,z5]),(0,[z0,z1,z1057,z3,z4,z5]),(0,[z0,z1,z9,z3,z629,z5]),(0,[z0,z1,z9,z335,z49,z5])],[(0,[z0,z1,z9,z3,z1058,z5]),(0,[z0,z1,z9,z3,z1059,z5]),(0,[z0,z1060,z9,z3,z4,z5]),(0,[z75,z0,z9,z3,z4,z760]),(0,[z0,z1,z65,z3,z443,z5])],[(0,[z0,z1,z1061,z9,z3,z5]),(0,[z361,z0,z7,z3,z4,z5]),(0,[z1,z9,z3,z4,z911,z5]),(0,[z0,z643,z1,z9,z3,z5]),(0,[z0,z1,z44,z3,z49,z56])],[(0,[z0,z1,z9,z3,z1062,z5]),(0,[z398,z0,z1,z9,z10,z5]),(0,[z0,z1,z1063,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z1064])],[(0,[z0,z14,z3,z4,z90,z5]),(0,[z32,z1,z9,z4,z334,z33]),(1,[z0,z1,z9,z3,z1039])],[(0,[z98,z445,z142,z9,z4,z5]),(0,[z0,z1,z1065,z3,z4,z5]),(0,[z0,z1,z198,z3,z4,z5]),(0,[z0,z1,z328,z3,z4,z45]),(0,[z0,z1,z931,z3,z4,z5]),(0,[z0,z1,z9,z3,z5,z1066])]],
   [[(0,[z0,z1,z9,z3,z1067,z5]),(0,[z0,z9,z3,z888,z4,z5])],[(0,[z0,z1,z3,z4,z785,z5])],[(0,[z0,z1,z9,z3,z5,z1068]),(0,[z0,z1,z9,z3,z1069,z5]),(0,[z167,z1,z9,z3,z4,z559])],[(0,[z0,z7,z389,z3,z4,z5]),(0,[z0,z1,z154,z3,z4,z5]),(0,[z0,z9,z3,z61,z947,z5]),(0,[z0,z1,z9,z3,z171,z5]),(0,[z0,z1,z65,z49,z10,z5]),(0,[z0,z1,z9,z3,z5,z1039])],[(0,[z0,z1,z3,z4,z1070,z5]),(0,[z0,z14,z269,z3,z4,z5])],[(0,[z0,z1,z3,z4,z1071,z5]),(0,[z0,z1,z29,z317,z4,z5]),(0,[z0,z1,z9,z3,z1072,z5])],[(0,[z0,z1,z445,z9,z4,z5]),(0,[z164,z1,z568,z9,z3,z5]),(0,[z0,z1,z9,z3,z5,z919])],[(0,[z0,z1,z9,z3,z10,z423]),(0,[z0,z1,z9,z3,z1073,z5])],[(0,[z1074,z0,z1,z9,z3,z4]),(0,[z0,z1075,z1,z3,z4,z5]),(0,[z0,z1,z623,z3,z4,z45]),(0,[z0,z761,z1,z9,z3,z4])],[(0,[z0,z1,z1023,z3,z4,z5]),(0,[z0,z1,z9,z3,z187,z193])],[(0,[z53,z7,z1,z3,z4,z54]),(0,[z0,z1,z9,z3,z1076,z5]),(0,[z0,z1,z9,z1077,z3,z4])],[(0,[z0,z1,z3,z59,z4,z391]),(0,[z53,z14,z1,z3,z4,z54]),(0,[z0,z7,z1078,z1,z3,z5]),(0,[z754,z0,z1,z9,z3,z5])],[(0,[z0,z7,z1,z3,z10,z5]),(0,[z0,z1,z3,z146,z4,z5]),(0,[z0,z1,z9,z3,z1079,z5]),(0,[z0,z9,z3,z5,z403,z323]),(0,[z0,z1,z3,z4,z5,z1020])],[(0,[z0,z1,z9,z1080,z4,z5]),(0,[z102,z0,z1,z65,z3,z5]),(0,[z0,z1,z80,z3,z49,z5])],[(0,[z0,z1,z9,z3,z1081,z5]),(0,[z0,z1,z1082,z3,z4,z5]),(0,[z75,z0,z7,z3,z4,z74])],[(0,[z963,z7,z1,z3,z4,z5]),(0,[z0,z130,z9,z26,z10,z5])]],
   [[(0,[z0,z1,z9,z3,z5,z1083]),(0,[z0,z14,z703,z3,z4,z5]),(0,[z0,z9,z3,z4,z5,z323]),(0,[z0,z400,z14,z1,z3,z4]),(0,[z0,z1,z9,z3,z4,z245]),(0,[z0,z1,z65,z3,z61,z5]),(0,[z0,z1,z71,z3,z187,z5])],[(0,[z0,z1,z100,z9,z3,z10]),(0,[z0,z1,z3,z1084,z4,z5]),(0,[z0,z1,z9,z3,z4,z1085]),(0,[z0,z1,z9,z49,z644,z5]),(0,[z1086,z1,z9,z3,z10,z5])],[(0,[z429,z0,z1,z100,z9,z3]),(0,[z0,z1,z1087,z3,z4,z5]),(0,[z0,z1,z3,z49,z28,z5])],[(0,[z0,z1,z9,z3,z4,z1088]),(0,[z0,z1089,z1,z3,z4,z5]),(0,[z1090,z1,z9,z3,z4,z5])],[(0,[z0,z1,z9,z3,z1091,z5]),(0,[z0,z1,z9,z3,z1092,z5]),(0,[z0,z7,z1,z3,z1047,z5]),(0,[z0,z267,z1,z3,z116,z5])],[(0,[z0,z1,z3,z116,z296,z5])],[(0,[z0,z1,z1093,z3,z4,z5]),(1,[z1,z9,z3,z728,z5]),(0,[z0,z1,z9,z3,z4,z1039])],[(0,[z0,z1,z2,z3,z4,z5]),(0,[z0,z42,z1,z174,z4,z5])],[(0,[z0,z1,z81,z3,z10,z5]),(0,[z0,z1,z1094,z9,z3,z5]),(0,[z0,z1095,z1,z3,z4,z5])],[(0,[z144,z1,z9,z3,z4,z189]),(0,[z0,z1,z9,z3,z4,z1096]),(0,[z1097,z0,z14,z1,z3,z4]),(0,[z0,z1,z3,z545,z10,z5]),(0,[z0,z1,z9,z3,z4,z1098])],[(0,[z0,z1,z1099,z3,z4,z5]),(0,[z164,z1,z9,z3,z728,z5]),(0,[z0,z1,z9,z3,z1100,z5]),(0,[z0,z1,z9,z631,z10,z5]),(0,[z0,z14,z1,z3,z629,z5]),(1,[z0,z1,z3,z4,z849])],[(0,[z0,z1,z9,z3,z211,z559]),(0,[z0,z1,z9,z3,z5,z1101])],[(0,[z19,z1,z9,z3,z173,z5])],[(0,[z0,z236,z9,z3,z211,z5]),(0,[z0,z1,z65,z3,z10,z5])],[(0,[z0,z1102,z1,z3,z4,z5]),(0,[z144,z7,z1,z3,z4,z55]),(0,[z0,z1,z3,z116,z5,z45])],[(0,[z144,z14,z1,z3,z4,z55])]],
   [[(0,[z0,z1,z1103,z3,z4,z5]),(0,[z0,z1,z192,z3,z4,z131]),(0,[z1,z9,z3,z10,z1104,z5])],[(0,[z0,z1,z793,z140,z3,z5]),(0,[z0,z1,z71,z3,z513,z5]),(0,[z0,z1,z154,z3,z5,z89]),(0,[z0,z1,z9,z3,z1105,z5]),(0,[z0,z1,z9,z574,z10,z5])],[(0,[z0,z1,z9,z3,z153,z5]),(0,[z0,z1,z9,z57,z4,z35])],[(0,[z0,z1,z9,z3,z49,z423]),(0,[z0,z1,z9,z3,z21,z1039])],[(0,[z0,z643,z1,z154,z3,z5])],[(0,[z1106,z0,z1,z3,z10,z5]),(0,[z0,z14,z1,z3,z988,z5])],[(0,[z0,z1,z1107,z9,z3,z5]),(0,[z0,z1,z9,z3,z4,z303]),(0,[z0,z1108,z9,z3,z4,z5]),(0,[z990,z7,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z1109,z5]),(0,[z0,z1,z71,z3,z260,z5]),(0,[z0,z1,z3,z49,z5,z1110]),(0,[z0,z32,z1,z9,z228,z33])],[(1,[z1,z861,z3,z4,z5]),(0,[z0,z1,z71,z3,z4,z391]),(0,[z372,z0,z7,z3,z4,z5]),(0,[z0,z1,z3,z49,z607,z5])],[(0,[z0,z200,z1,z1111,z3,z4]),(0,[z0,z7,z1,z3,z49,z5]),(0,[z0,z1,z1112,z3,z4,z5]),(0,[z0,z1,z71,z3,z5,z22]),(0,[z0,z1,z9,z57,z629,z35])],[(0,[z0,z1,z1113,z3,z4,z5]),(0,[z0,z14,z1,z3,z49,z5]),(0,[z0,z1,z9,z3,z176,z5])],[(0,[z6,z8,z9,z3,z10,z5]),(0,[z0,z1114,z1,z3,z4,z5]),(0,[z0,z1,z160,z385,z4,z5]),(0,[z0,z14,z1,z3,z1076,z5]),(0,[z0,z1,z9,z3,z1115,z5]),(0,[z0,z246,z9,z3,z10,z259]),(0,[z0,z1,z44,z3,z4,z56])],[(0,[z0,z7,z281,z3,z4,z5]),(0,[z75,z0,z9,z3,z89,z141]),(0,[z0,z1,z160,z726,z4,z5])],[(0,[z0,z1,z9,z3,z1116,z4]),(0,[z0,z1,z9,z3,z1117,z5]),(0,[z0,z7,z1,z3,z5,z997]),(0,[z0,z32,z7,z1,z4,z33])],[(0,[z0,z1,z1118,z3,z4,z5]),(0,[z0,z1,z9,z4,z1119,z5]),(0,[z0,z7,z1,z3,z325,z5]),(0,[z0,z1,z1120,z3,z4,z5])],[(0,[z0,z1,z100,z9,z3,z49]),(0,[z0,z14,z1,z3,z325,z5]),(0,[z167,z1,z9,z3,z4,z56]),(0,[z167,z1,z9,z57,z3,z4])],[(0,[z0,z1,z165,z3,z10,z5]),(0,[z0,z1,z1121,z3,z4,z5]),(0,[z66,z0,z9,z888,z4,z5])]],
   [[(0,[z0,z1,z9,z3,z4,z1122]),(0,[z0,z1,z60,z3,z28,z5])],[(0,[z0,z130,z347,z9,z4,z5]),(0,[z27,z0,z9,z3,z394,z5]),(0,[z0,z1,z9,z3,z4,z1123])],[(0,[z0,z1,z9,z3,z147,z5])],[(0,[z398,z0,z265,z1,z4,z5]),(0,[z0,z1,z9,z1124,z4,z5]),(0,[z0,z7,z18,z3,z4,z5])],[(0,[z98,z429,z142,z9,z3,z5]),(0,[z0,z1,z81,z3,z49,z5]),(0,[z0,z1,z9,z3,z4,z1125]),(1,[z1,z9,z711,z4,z5]),(0,[z0,z7,z20,z3,z61,z5]),(0,[z0,z1,z60,z3,z58,z5]),(0,[z0,z14,z1,z3,z4,z1006]),(0,[z0,z400,z1,z3,z513,z4]),(0,[z75,z0,z490,z9,z3,z4])],[(0,[z98,z913,z9,z3,z4,z5]),(0,[z398,z98,z142,z9,z4,z5]),(0,[z0,z1,z71,z3,z293,z5]),(0,[z0,z347,z9,z3,z371,z5]),(0,[z0,z7,z1,z3,z5,z403]),(0,[z0,z14,z20,z3,z61,z5]),(0,[z0,z1,z9,z57,z4,z749])],[(0,[z27,z0,z9,z3,z158,z5]),(0,[z0,z1,z3,z1009,z10,z5])],[(0,[z0,z1,z9,z3,z4,z5]),(0,[z0,z14,z257,z3,z4,z5]),(0,[z0,z1,z9,z3,z1126,z5]),(0,[z0,z1127,z1,z3,z4,z5]),(0,[z354,z0,z9,z3,z158,z5]),(0,[z0,z20,z3,z61,z28,z5])],[(0,[z0,z20,z9,z3,z5,z349])],[(0,[z0,z1,z65,z3,z49,z5])],[(0,[z429,z0,z129,z1,z3,z5]),(0,[z0,z14,z7,z3,z10,z5]),(0,[z0,z1,z9,z1128,z4,z5]),(0,[z0,z1,z9,z1129,z4,z5]),(0,[z0,z14,z1,z3,z1012,z5]),(0,[z0,z299,z79,z3,z4,z45])],[(0,[z1,z861,z9,z3,z4,z5]),(0,[z0,z1,z80,z3,z4,z5]),(0,[z0,z1,z9,z3,z435,z21]),(0,[z0,z1,z842,z3,z526,z5])],[(0,[z52,z1,z9,z172,z49,z5]),(0,[z19,z14,z1,z3,z173,z5]),(0,[z0,z1,z1130,z3,z4,z5])],[(0,[z1,z9,z3,z711,z4,z5]),(0,[z0,z1,z9,z3,z4,z1131]),(0,[z0,z1,z9,z3,z1132,z5])],[(0,[z0,z1,z71,z165,z3,z5]),(0,[z0,z1,z9,z3,z49,z1133])],[(0,[z0,z7,z330,z3,z4,z5])]],
   [[(0,[z0,z1,z1134,z3,z4,z5])],[(0,[z0,z1,z108,z3,z4,z559]),(0,[z0,z1,z9,z3,z1135,z5]),(0,[z53,z1,z484,z9,z3,z4]),(0,[z75,z0,z7,z3,z4,z355]),(0,[z0,z299,z160,z3,z4,z5]),(0,[z0,z1,z1136,z9,z3,z5]),(0,[z0,z1,z9,z3,z49,z1137])],[(0,[z0,z1,z9,z3,z1138,z5]),(0,[z0,z845,z7,z1,z3,z5]),(0,[z0,z14,z1,z3,z153,z5]),(0,[z0,z1,z9,z3,z467,z193])],[(0,[z0,z1,z9,z3,z1139,z5]),(0,[z0,z129,z1,z252,z3,z5]),(0,[z0,z236,z108,z3,z4,z5]),(0,[z0,z1,z9,z1140,z3,z4]),(0,[z0,z1,z9,z3,z10,z193]),(0,[z0,z1,z9,z4,z878,z5]),(0,[z0,z1,z132,z3,z10,z5]),(0,[z0,z1,z3,z4,z1141,z5])],[(0,[z0,z1,z9,z3,z1142,z5]),(0,[z0,z1,z1143,z3,z49,z5])],[(0,[z0,z1,z9,z3,z4,z1144])],[(0,[z0,z1,z9,z1145,z4,z5]),(0,[z0,z1,z1146,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z1147]),(0,[z0,z246,z9,z3,z49,z259])],[(0,[z0,z7,z1,z3,z4,z1036]),(0,[z0,z400,z1,z9,z3,z4])],[(0,[z0,z1,z9,z3,z4,z930]),(0,[z439,z72,z1,z3,z4,z5]),(0,[z0,z299,z240,z9,z3,z5])],[(0,[z1148,z1,z9,z3,z4,z5]),(0,[z0,z1,z160,z3,z4,z193]),(0,[z0,z1149,z1,z3,z4,z5])],[(0,[z0,z732,z103,z3,z4,z5]),(0,[z0,z1,z9,z556,z10,z5])],[(0,[z0,z1,z9,z3,z1150,z5]),(0,[z0,z1,z9,z3,z4,z1151]),(0,[z0,z1,z1152,z3,z4,z5]),(0,[z0,z1,z165,z3,z49,z5]),(0,[z0,z1,z206,z3,z4,z45])],[(0,[z0,z1,z3,z1153,z4,z5]),(0,[z0,z1,z9,z3,z5,z1154]),(0,[z0,z1,z9,z3,z4,z1155]),(0,[z0,z7,z347,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1156]),(0,[z144,z286,z1,z9,z3,z4]),(0,[z167,z246,z1,z9,z3,z4]),(0,[z0,z1,z163,z3,z10,z5])],[(0,[z0,z14,z347,z3,z4,z5]),(0,[z7,z855,z1,z3,z4,z5])],[(0,[z0,z1,z1157,z9,z3,z5]),(0,[z0,z7,z1,z3,z1042,z5])],[(0,[z0,z1,z1158,z3,z4,z5]),(0,[z0,z1,z9,z3,z1159,z5]),(0,[z0,z1,z3,z4,z1160,z5]),(0,[z0,z1,z3,z1013,z4,z5]),(0,[z0,z1,z3,z59,z715,z5])]],
   [[(0,[z446,z0,z14,z1,z3,z4]),(0,[z0,z1,z206,z3,z4,z423]),(0,[z1097,z0,z1,z9,z3,z4]),(0,[z0,z297,z9,z3,z158,z5])],[(0,[z0,z1,z9,z3,z4,z423]),(0,[z292,z1,z430,z38,z3,z5]),(0,[z0,z109,z1,z3,z116,z5])],[(0,[z0,z14,z1,z3,z147,z5]),(0,[z1,z9,z3,z4,z1104,z5])],[(0,[z398,z0,z14,z1,z4,z5]),(0,[z0,z1,z1161,z3,z4,z5]),(0,[z0,z1162,z9,z3,z4,z5]),(0,[z0,z1,z3,z1163,z4,z5]),(0,[z0,z1,z9,z1164,z4,z5]),(0,[z0,z246,z9,z3,z4,z760])],[(0,[z0,z7,z1,z37,z3,z5]),(0,[z0,z1,z9,z3,z30,z5])],[(0,[z0,z14,z1,z37,z3,z5]),(0,[z0,z1,z294,z3,z10,z5]),(0,[z0,z1,z9,z3,z5,z89]),(0,[z75,z0,z643,z1,z9,z3])],[(0,[z0,z7,z1,z3,z4,z5]),(0,[z0,z1,z3,z1165,z4,z5]),(0,[z0,z1,z1166,z9,z3,z4]),(0,[z0,z1,z9,z3,z1167,z5]),(0,[z0,z1,z1168,z3,z4,z5]),(1,[z0,z1,z3,z715,z5])],[(0,[z0,z14,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z830,z5]),(0,[z0,z1,z3,z59,z5,z403]),(0,[z0,z1169,z1,z3,z4,z5])],[(0,[z0,z1,z9,z3,z4,z1170]),(0,[z0,z1,z9,z3,z1171,z5]),(0,[z0,z1,z9,z3,z1172,z5]),(0,[z0,z1,z9,z888,z4,z5]),(0,[z0,z1,z9,z3,z1173,z5]),(0,[z0,z31,z1,z65,z3,z5]),(0,[z0,z1,z9,z10,z5,z569])],[(0,[z1052,z7,z1,z3,z4,z5]),(0,[z0,z31,z1,z9,z3,z93])],[(0,[z0,z1174,z1,z3,z4,z5]),(0,[z621,z0,z7,z3,z4,z5]),(0,[z0,z1,z3,z1070,z10,z5])],[(0,[z0,z1,z1175,z3,z4,z5]),(0,[z1086,z1,z9,z3,z4,z5])],[(0,[z398,z0,z1,z9,z49,z5]),(0,[z0,z297,z7,z3,z4,z5]),(0,[z0,z7,z1,z3,z629,z5]),(0,[z0,z92,z7,z1,z3,z93]),(0,[z0,z1,z9,z3,z245,z10]),(0,[z0,z1,z3,z4,z5,z1176])],[(0,[z0,z347,z294,z3,z4,z5])],[],[(0,[z0,z1,z555,z3,z4,z45]),(0,[z0,z438,z1,z9,z10,z5]),(0,[z0,z7,z3,z4,z394,z5]),(0,[z0,z1,z9,z3,z10,z131]),(0,[z0,z1,z132,z3,z49,z5]),(0,[z621,z0,z92,z1,z9,z3])]],
   [[(0,[z0,z1177,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1178]),(0,[z0,z1,z1179,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1180]),(0,[z0,z1,z1181,z9,z3,z5])],[(0,[z0,z1,z1182,z3,z4,z5])],[(0,[z0,z1,z81,z3,z4,z5]),(0,[z1,z861,z38,z3,z4,z5])],[(0,[z0,z1,z9,z3,z4,z1183]),(0,[z1184,z0,z1,z9,z3,z5])],[],[(0,[z0,z1,z9,z3,z4,z1185]),(0,[z0,z7,z1,z3,z171,z5]),(0,[z354,z0,z9,z3,z207,z5])],[(0,[z0,z1186,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z1187,z5]),(0,[z0,z14,z1,z3,z171,z5]),(0,[z0,z1,z79,z3,z4,z849]),(0,[z167,z32,z1,z9,z4,z33])],[(0,[z0,z265,z1,z445,z4,z5]),(0,[z0,z1188,z1,z9,z4,z5]),(0,[z0,z1,z9,z3,z4,z1189]),(0,[z0,z1078,z1,z9,z3,z5]),(0,[z0,z1,z9,z385,z10,z5]),(0,[z0,z1,z65,z3,z4,z5]),(0,[z0,z1,z9,z3,z49,z1190])],[(0,[z0,z1191,z1,z3,z4,z5]),(0,[z0,z1,z60,z3,z513,z5]),(0,[z0,z1,z714,z3,z10,z5])],[(0,[z0,z1192,z1,z9,z4,z5]),(0,[z66,z0,z9,z67,z414,z5]),(0,[z0,z719,z1,z3,z10,z5]),(0,[z0,z1,z49,z260,z10,z5])],[(0,[z52,z1,z9,z172,z4,z5]),(0,[z111,z0,z7,z3,z4,z5]),(0,[z0,z1,z9,z3,z830,z5])],[(0,[z398,z0,z1,z252,z9,z5]),(0,[z0,z1,z9,z3,z1193,z5]),(0,[z52,z183,z1,z9,z4,z5]),(0,[z0,z1,z9,z3,z1194,z5]),(0,[z0,z1,z71,z3,z715,z5])],[(0,[z83,z1,z9,z121,z10,z5]),(0,[z19,z0,z1,z65,z3,z5]),(0,[z0,z591,z7,z3,z4,z5]),(0,[z1195,z0,z1,z9,z3,z4]),(0,[z0,z1,z9,z3,z4,z1133])],[(0,[z0,z1,z1196,z3,z4,z5]),(0,[z1,z9,z3,z10,z5,z334])],[(0,[z0,z129,z1,z445,z4,z5]),(0,[z446,z0,z1,z252,z9,z3]),(0,[z0,z1,z9,z3,z5,z1197]),(0,[z0,z130,z9,z26,z49,z5]),(0,[z0,z1,z9,z3,z5,z1198])],[(0,[z0,z1,z9,z3,z4,z1137]),(0,[z0,z1,z348,z3,z10,z5]),(0,[z0,z1199,z1,z3,z4,z5]),(0,[z0,z14,z1,z3,z1079,z5]),(0,[z0,z1,z258,z3,z10,z5])]],
   [[(0,[z0,z1,z9,z3,z1200,z5]),(0,[z0,z1,z3,z4,z5,z1201]),(0,[z0,z1,z9,z3,z4,z1202]),(0,[z0,z1,z9,z3,z1203,z5])],[(0,[z0,z1,z1204,z3,z4,z5]),(0,[z0,z1,z9,z3,z1205,z5]),(0,[z0,z14,z1,z3,z4,z423]),(0,[z0,z1,z294,z3,z49,z5]),(0,[z0,z1,z3,z4,z1206,z5]),(0,[z0,z1,z9,z3,z194,z5])],[(0,[z0,z913,z9,z3,z4,z5]),(0,[z0,z7,z3,z4,z5,z261]),(0,[z0,z7,z1,z3,z4,z245]),(0,[z0,z7,z3,z442,z4,z5]),(0,[z0,z1,z9,z3,z1207,z5]),(0,[z0,z1,z1143,z3,z4,z5])],[(0,[z446,z0,z265,z1,z3,z4]),(0,[z0,z1,z1208,z3,z4,z5]),(0,[z0,z267,z1,z3,z4,z311]),(0,[z0,z14,z1,z3,z4,z245]),(0,[z0,z1,z295,z3,z10,z5]),(0,[z0,z1,z71,z3,z5,z403]),(0,[z0,z1,z1209,z3,z4,z5])],[(0,[z0,z7,z1,z3,z5,z89]),(0,[z0,z1,z9,z3,z1210,z5]),(0,[z66,z0,z146,z67,z4,z5]),(0,[z0,z1,z9,z705,z49,z5]),(0,[z0,z246,z9,z3,z4,z264]),(0,[z0,z1,z9,z3,z5,z1211]),(0,[z0,z1,z65,z3,z21,z5])],[(0,[z429,z446,z0,z1,z9,z3]),(0,[z0,z14,z1,z3,z5,z89])],[(0,[z0,z1212,z9,z3,z4,z5]),(0,[z0,z14,z1,z3,z1167,z5]),(0,[z0,z1,z9,z3,z467,z97]),(0,[z0,z1,z60,z3,z59,z5])],[(0,[z0,z732,z9,z3,z4,z5])],[(0,[z98,z100,z142,z9,z3,z4]),(0,[z0,z1213,z1,z9,z4,z5]),(0,[z0,z1,z1214,z3,z4,z5]),(0,[z337,z0,z1,z3,z116,z5]),(0,[z0,z1,z3,z545,z49,z5]),(0,[z0,z1,z79,z3,z403,z45])],[(0,[z0,z1,z9,z3,z4,z1215]),(0,[z0,z1,z165,z3,z4,z5]),(0,[z0,z438,z1,z9,z4,z33]),(0,[z0,z1,z9,z3,z1216,z5])],[(0,[z0,z1,z9,z3,z1217,z5]),(0,[z0,z1,z9,z536,z49,z5]),(0,[z0,z1,z3,z49,z5,z274])],[(0,[z0,z1218,z347,z3,z4,z5]),(0,[z0,z1219,z1,z3,z10,z5])],[(0,[z0,z265,z1,z100,z3,z4]),(0,[z557,z1,z38,z3,z4,z5]),(0,[z0,z200,z7,z1,z3,z4]),(0,[z0,z246,z389,z9,z3,z4])],[(0,[z0,z1,z108,z3,z211,z5])],[(0,[z6,z913,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z10,z559]),(0,[z19,z7,z1,z3,z173,z5]),(0,[z66,z0,z14,z67,z4,z5]),(0,[z0,z299,z3,z4,z56,z5]),(0,[z0,z299,z9,z3,z10,z5])],[(0,[z0,z1,z1220,z3,z4,z5]),(0,[z1,z9,z3,z728,z173,z5]),(0,[z0,z691,z7,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z1221])]],
   [[(0,[z398,z0,z347,z9,z4,z5]),(0,[z0,z3,z4,z259,z5,z810]),(0,[z0,z1,z9,z3,z187,z97]),(0,[z0,z1222,z1,z3,z4,z5]),(0,[z0,z1223,z1,z3,z4,z5])],[(0,[z0,z1,z9,z3,z4,z1224]),(0,[z0,z1225,z1,z3,z4,z5]),(0,[z66,z0,z40,z67,z4,z5]),(0,[z0,z1,z3,z513,z10,z5]),(0,[z0,z1,z3,z260,z194,z5])],[(0,[z0,z1,z44,z3,z4,z849])],[(0,[z0,z1,z9,z3,z5,z1226]),(0,[z0,z1,z1227,z3,z4,z5]),(0,[z0,z1228,z9,z3,z4,z5]),(0,[z0,z1229,z1,z3,z4,z5])],[(0,[z0,z1,z1230,z9,z3,z5]),(0,[z0,z1,z843,z9,z3,z5]),(0,[z0,z7,z1,z3,z153,z5]),(0,[z0,z7,z1,z57,z4,z35]),(0,[z0,z1,z1231,z9,z3,z5]),(0,[z0,z1,z1232,z3,z4,z5]),(0,[z0,z1,z9,z10,z5,z663])],[(0,[z0,z1,z60,z165,z3,z5]),(0,[z0,z14,z1,z57,z4,z35]),(0,[z0,z1,z720,z3,z49,z5])],[(0,[z0,z347,z9,z3,z4,z559]),(0,[z0,z7,z1,z385,z10,z5]),(0,[z0,z1,z367,z3,z4,z45])],[(0,[z446,z0,z1,z9,z3,z4]),(0,[z0,z1,z9,z3,z116,z5])],[(0,[z0,z7,z1,z3,z4,z303]),(0,[z0,z7,z313,z3,z4,z5]),(0,[z1233,z1,z9,z3,z4,z5]),(0,[z0,z1,z9,z3,z21,z352])],[(0,[z6,z8,z9,z3,z49,z5]),(0,[z0,z14,z1,z3,z4,z303])],[(0,[z398,z0,z1,z9,z4,z5]),(0,[z52,z14,z1,z172,z4,z5]),(0,[z19,z1,z306,z9,z3,z5]),(0,[z0,z7,z366,z3,z4,z5]),(0,[z75,z0,z14,z3,z4,z141]),(0,[z0,z92,z1,z9,z3,z273]),(0,[z0,z1,z3,z715,z4,z5])],[(0,[z0,z1,z348,z3,z49,z5]),(0,[z0,z7,z1,z3,z176,z5]),(0,[z0,z14,z1,z3,z1194,z5]),(0,[z0,z246,z3,z4,z259,z274]),(0,[z0,z1,z258,z3,z49,z5])],[(0,[z0,z14,z1,z3,z176,z5]),(1,[z0,z9,z3,z947,z5]),(0,[z0,z1,z9,z3,z435,z119])],[(0,[z98,z265,z142,z3,z4,z5]),(0,[z0,z9,z3,z1234,z4,z5])],[(0,[z0,z7,z301,z3,z4,z5]),(0,[z0,z1,z1235,z9,z3,z5])],[(0,[z292,z1,z861,z3,z4,z5]),(0,[z0,z1,z295,z3,z49,z5])]],
   [[(0,[z188,z1,z17,z3,z4,z5]),(0,[z0,z7,z1,z3,z194,z5])],[(0,[z0,z14,z1,z430,z3,z5]),(0,[z0,z14,z1,z3,z194,z5]),(0,[z0,z9,z3,z4,z947,z5]),(0,[z0,z1,z1236,z3,z4,z5]),(0,[z1237,z0,z9,z3,z10,z5])],[(0,[z0,z1,z1238,z3,z4,z5]),(0,[z0,z7,z1,z3,z4,z1122]),(0,[z0,z123,z14,z1,z10,z5]),(0,[z0,z1,z1239,z3,z10,z5]),(0,[z0,z1,z3,z49,z260,z5])],[(0,[z446,z0,z1,z445,z9,z4]),(0,[z0,z1,z865,z9,z3,z5]),(0,[z0,z32,z1,z9,z656,z4]),(0,[z0,z1,z3,z10,z607,z5]),(0,[z0,z1,z9,z3,z4,z1240]),(0,[z0,z1,z3,z4,z5,z1241])],[(0,[z73,z0,z1,z3,z262,z5]),(0,[z0,z7,z1,z3,z147,z5]),(0,[z0,z1,z3,z49,z5,z22]),(0,[z0,z1,z3,z48,z21,z22])],[(0,[z0,z1242,z1,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z1243]),(0,[z0,z1,z9,z3,z4,z1190]),(0,[z0,z1,z1244,z3,z4,z5]),(0,[z0,z1,z9,z3,z1245,z5])],[(0,[z0,z1,z9,z3,z1246,z5]),(0,[z164,z0,z1,z65,z3,z5])],[(0,[z6,z8,z2,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z724]),(0,[z66,z0,z9,z67,z10,z5]),(0,[z0,z130,z9,z26,z147,z5])],[(0,[z0,z299,z9,z3,z4,z33])],[(0,[z0,z14,z7,z3,z49,z5]),(0,[z0,z1,z9,z3,z1247,z5]),(0,[z753,z1,z9,z3,z49,z5])],[(0,[z0,z1,z9,z3,z49,z559]),(0,[z0,z7,z3,z4,z5,z370]),(0,[z0,z299,z9,z3,z49,z5])],[(0,[z0,z7,z233,z3,z4,z5]),(0,[z0,z1,z9,z3,z4,z1248]),(0,[z0,z123,z1,z9,z878,z5]),(0,[z0,z1,z9,z106,z878,z5])],[(0,[z52,z1,z9,z172,z4,z303]),(0,[z0,z7,z1,z1128,z4,z5]),(0,[z0,z7,z1,z1129,z4,z5]),(0,[z0,z130,z9,z26,z4,z5]),(0,[z1,z9,z3,z4,z5,z1249]),(0,[z0,z1,z132,z3,z171,z5])],[(0,[z0,z1,z3,z513,z49,z5]),(0,[z0,z3,z4,z5,z323,z274]),(0,[z0,z1,z1250,z3,z4,z5])],[(0,[z53,z1,z9,z202,z3,z4]),(0,[z0,z1,z9,z3,z1251,z5])],[(0,[z0,z1,z9,z3,z1252,z5]),(0,[z0,z1,z9,z494,z3,z10]),(0,[z1,z9,z3,z4,z5,z334]),(0,[z0,z7,z1,z3,z4,z1131])]],
   [[],[(0,[z0,z1,z3,z545,z147,z5])],[(0,[z0,z1,z9,z3,z4,z1253]),(0,[z0,z1,z9,z3,z5,z1254]),(0,[z0,z1,z9,z10,z5,z583]),(0,[z0,z1,z9,z3,z49,z193])],[(0,[z1,z9,z3,z4,z728,z5]),(0,[z0,z1,z140,z3,z10,z5]),(0,[z75,z0,z9,z3,z10,z141]),(0,[z0,z9,z3,z10,z5,z1255])],[(0,[z0,z1,z1256,z3,z4,z5]),(0,[z0,z1,z1257,z3,z4,z5])],[(0,[z0,z1,z9,z3,z4,z1258]),(0,[z248,z1,z9,z3,z173,z5]),(0,[z0,z1,z1259,z3,z4,z5]),(0,[z0,z1,z9,z3,z1260,z5]),(0,[z0,z1,z192,z3,z4,z320])],[(0,[z0,z1261,z9,z3,z4,z5]),(0,[z0,z1,z3,z545,z4,z5])],[(0,[z522,z1,z38,z3,z4,z5]),(0,[z0,z1,z9,z3,z1262,z5]),(0,[z0,z299,z9,z3,z5,z403])],[(0,[z429,z0,z7,z1,z3,z5]),(0,[z0,z200,z1,z9,z3,z10]),(0,[z0,z1,z3,z116,z28,z5]),(0,[z0,z1,z3,z146,z1263,z5]),(0,[z0,z1,z9,z4,z5,z749])],[(0,[z0,z1,z9,z3,z371,z303]),(0,[z0,z1,z9,z3,z1264,z5]),(0,[z27,z0,z490,z9,z3,z5]),(0,[z0,z1,z163,z3,z4,z33])],[(0,[z0,z1,z979,z3,z94,z5]),(0,[z0,z1,z9,z3,z1265,z5])],[(0,[z0,z1,z9,z3,z1266,z5]),(0,[z0,z1,z9,z3,z4,z1267]),(0,[z1148,z7,z1,z3,z4,z5]),(0,[z0,z1,z1235,z3,z5,z274]),(0,[z0,z1,z163,z3,z49,z5])],[(0,[z0,z1,z1268,z3,z4,z5]),(0,[z0,z1,z9,z57,z512,z4]),(0,[z0,z1,z9,z3,z1269,z5])],[(0,[z0,z1,z3,z59,z176,z5])],[(0,[z0,z1,z9,z3,z4,z1270]),(0,[z0,z1,z9,z3,z4,z1271]),(0,[z0,z1,z38,z3,z116,z5]),(0,[z66,z0,z347,z9,z4,z5]),(0,[z0,z1272,z9,z3,z4,z5]),(0,[z0,z1,z3,z174,z4,z193]),(0,[z0,z1,z841,z3,z10,z5])],[(0,[z0,z1,z9,z3,z1273,z5]),(0,[z0,z1,z9,z3,z4,z1274])]],
   [[(0,[z0,z1,z240,z38,z3,z5]),(0,[z0,z1,z1111,z3,z4,z5]),(0,[z0,z1,z60,z3,z260,z5])],[(0,[z0,z1,z430,z44,z3,z5]),(0,[z0,z1,z9,z3,z1275,z5]),(0,[z0,z1,z1276,z3,z49,z5])],[(0,[z1106,z0,z1,z3,z4,z5]),(0,[z0,z643,z246,z1,z9,z3]),(0,[z0,z1,z9,z726,z4,z5]),(0,[z0,z1,z60,z3,z5,z22]),(0,[z248,z0,z1,z65,z3,z5])],[(0,[z398,z0,z9,z67,z4,z5]),(0,[z0,z1,z9,z3,z4,z1277]),(0,[z0,z7,z1,z3,z4,z423]),(0,[z0,z1,z1278,z3,z4,z5]),(0,[z66,z0,z9,z67,z49,z5]),(0,[z0,z1,z29,z4,z283,z5])],[(0,[z0,z1,z9,z3,z4,z1279]),(0,[z0,z1280,z1,z3,z4,z5])],[(0,[z144,z1,z140,z3,z4,z55]),(0,[z0,z1,z3,z4,z1024,z5]),(0,[z0,z299,z9,z3,z4,z35]),(0,[z0,z1,z3,z721,z526,z5])],[(0,[z83,z1,z9,z121,z4,z5]),(0,[z0,z1,z9,z3,z407,z5]),(0,[z0,z1281,z1,z3,z4,z5]),(0,[z0,z7,z1,z3,z30,z5])],[(0,[z6,z8,z9,z3,z4,z5]),(0,[z0,z14,z1,z3,z30,z5]),(0,[z0,z246,z9,z3,z4,z259])],[(0,[z0,z1,z9,z3,z1282,z5]),(0,[z66,z0,z9,z67,z325,z5]),(0,[z0,z1,z9,z479,z10,z5])],[(0,[z0,z1,z9,z3,z778,z5]),(0,[z0,z1,z348,z3,z4,z5]),(0,[z0,z14,z7,z3,z176,z5]),(0,[z0,z643,z7,z1,z3,z5]),(0,[z0,z14,z1,z3,z1247,z5]),(0,[z0,z1,z1283,z9,z3,z5]),(0,[z0,z1,z160,z76,z4,z5]),(0,[z0,z1,z9,z3,z1284,z5]),(0,[z0,z1,z1046,z3,z4,z5])],[(0,[z0,z1,z9,z3,z371,z5]),(0,[z0,z24,z1,z3,z4,z355]),(0,[z0,z1,z9,z3,z10,z97])],[(1,[z1,z9,z3,z4,z911]),(0,[z0,z7,z3,z4,z5,z458])],[(0,[z0,z1,z9,z3,z1285,z5]),(0,[z0,z1286,z9,z3,z4,z5]),(0,[z0,z1,z9,z494,z3,z49])],[(0,[z0,z1,z295,z3,z4,z5]),(0,[z0,z7,z1,z240,z3,z5]),(0,[z0,z1,z1287,z3,z4,z5]),(0,[z111,z0,z299,z3,z4,z5]),(0,[z0,z597,z1,z9,z4,z33])],[(0,[z0,z1,z1288,z9,z3,z5]),(0,[z0,z1040,z1,z9,z3,z4]),(0,[z0,z14,z1,z240,z3,z5]),(0,[z0,z1,z9,z3,z49,z131])],[(0,[z0,z1,z1061,z2,z3,z5]),(0,[z0,z1,z140,z3,z49,z5]),(0,[z0,z1,z9,z169,z49,z5]),(0,[z75,z0,z9,z3,z49,z141]),(0,[z0,z1,z9,z3,z5,z1289]),(0,[z0,z1,z9,z3,z1290,z5]),(0,[z0,z1,z104,z3,z595,z5])]],
   [[(0,[z1291,z0,z1,z9,z3,z5]),(0,[z0,z9,z3,z4,z259,z290])],[],[(0,[z0,z1,z9,z3,z1292,z5]),(0,[z0,z347,z9,z3,z211,z5]),(1,[z0,z9,z888,z4,z5])],[(0,[z0,z1,z1293,z3,z4,z5]),(0,[z0,z236,z9,z3,z10,z5])],[(0,[z0,z1,z3,z4,z1294,z5]),(0,[z0,z1,z3,z4,z5,z1110])],[(0,[z0,z200,z1,z9,z3,z49]),(0,[z0,z1,z3,z4,z607,z5]),(0,[z0,z1,z9,z3,z48,z166]),(0,[z0,z1219,z1,z3,z4,z5])],[(0,[z0,z129,z1,z100,z3,z4]),(0,[z1295,z0,z1,z9,z3,z5]),(0,[z16,z1,z17,z3,z4,z391]),(0,[z440,z1,z9,z3,z150,z5]),(0,[z0,z1,z163,z3,z4,z35])],[(0,[z0,z14,z7,z3,z4,z5]),(0,[z0,z7,z584,z3,z4,z5]),(0,[z27,z0,z7,z3,z158,z5]),(0,[z0,z1,z9,z3,z21,z502]),(0,[z0,z92,z1,z9,z3,z1039])],[(0,[z0,z1,z9,z3,z4,z1296]),(0,[z0,z1218,z1,z3,z4,z5]),(0,[z1,z9,z121,z711,z4,z5]),(0,[z0,z299,z9,z3,z4,z5])],[(0,[z0,z14,z1,z3,z1264,z5]),(0,[z0,z123,z1,z9,z10,z5])],[(0,[z0,z7,z383,z3,z49,z5]),(0,[z0,z130,z9,z26,z153,z5]),(0,[z0,z1,z1297,z3,z4,z5])],[(0,[z0,z265,z1,z3,z10,z5]),(0,[z0,z14,z316,z3,z4,z5]),(0,[z0,z1,z3,z4,z423,z45]),(0,[z0,z1298,z1,z3,z4,z5]),(0,[z0,z1,z3,z513,z4,z5]),(0,[z0,z14,z1,z3,z1266,z5]),(0,[z1,z9,z3,z10,z5,z730])],[(0,[z0,z203,z1,z174,z4,z5]),(0,[z52,z7,z1,z172,z4,z5])],[(0,[z0,z14,z1,z3,z830,z5]),(0,[z0,z42,z1,z478,z4,z5])],[(0,[z353,z1,z38,z3,z4,z5]),(0,[z0,z1299,z9,z3,z4,z5]),(0,[z0,z1,z285,z3,z116,z5]),(0,[z1,z1300,z9,z3,z4,z5])],[(0,[z0,z1,z1301,z9,z3,z4]),(0,[z0,z1,z1302,z3,z4,z5])]],
   [[(0,[z0,z1,z9,z3,z4,z193]),(0,[z0,z1,z132,z3,z4,z5]),(0,[z167,z1,z942,z3,z4,z5])],[(0,[z292,z212,z1,z3,z4,z5]),(0,[z0,z1,z294,z3,z4,z303]),(0,[z75,z53,z0,z7,z3,z4])],[(0,[z1295,z0,z1,z445,z9,z5]),(0,[z200,z1,z9,z121,z3,z4]),(0,[z204,z212,z1,z3,z4,z5]),(0,[z0,z1,z3,z607,z5,z89])],[(0,[z0,z1,z9,z3,z1303,z5]),(0,[z0,z7,z1,z430,z3,z5]),(0,[z0,z1,z9,z3,z1263,z5]),(0,[z0,z240,z9,z3,z5,z323]),(1,[z0,z1,z9,z878,z5])],[(0,[z144,z670,z1,z9,z3,z4]),(0,[z782,z0,z1,z3,z10,z5]),(0,[z0,z1,z3,z545,z153,z5]),(0,[z0,z1304,z1,z3,z4,z5])],[(0,[z0,z9,z3,z4,z5,z1255])],[(0,[z0,z14,z1,z3,z407,z5]),(0,[z0,z1,z9,z3,z1305,z5]),(0,[z0,z1,z9,z3,z49,z97]),(0,[z0,z177,z9,z3,z443,z5])],[(0,[z98,z129,z142,z3,z4,z5]),(0,[z0,z7,z236,z3,z4,z5]),(0,[z0,z14,z1,z3,z1210,z5]),(0,[z0,z1,z9,z3,z153,z131]),(0,[z0,z1,z3,z1306,z4,z5])],[(0,[z0,z1,z9,z4,z5,z1307]),(0,[z0,z1,z9,z3,z4,z1308]),(0,[z0,z869,z1,z3,z4,z5]),(0,[z0,z14,z236,z3,z4,z5]),(0,[z0,z400,z1,z71,z9,z3]),(0,[z0,z1,z9,z3,z1309,z5])],[(0,[z0,z1,z9,z1310,z4,z5]),(0,[z0,z7,z1,z3,z371,z5]),(0,[z0,z1,z9,z3,z1311,z5]),(0,[z0,z1,z295,z3,z4,z245]),(0,[z0,z1,z163,z3,z4,z5]),(0,[z0,z1,z79,z3,z10,z45]),(0,[z0,z1,z889,z3,z10,z5])],[(0,[z0,z14,z1,z3,z371,z5])],[(0,[z0,z1,z9,z3,z813,z5]),(0,[z0,z7,z1,z3,z1216,z5]),(0,[z0,z1,z9,z3,z1312,z5]),(0,[z0,z1,z1313,z3,z4,z5]),(0,[z0,z1,z9,z1314,z4,z5]),(0,[z1237,z0,z9,z3,z4,z5])],[(0,[z0,z1,z1239,z3,z4,z5])],[(0,[z0,z1,z1315,z3,z4,z5]),(0,[z1316,z1,z9,z3,z4,z5])],[(0,[z19,z1,z9,z3,z47,z5]),(0,[z0,z1,z192,z3,z10,z5])],[(0,[z0,z1,z9,z336,z10,z5]),(0,[z0,z236,z9,z3,z49,z5]),(0,[z0,z1,z1317,z3,z4,z5]),(0,[z27,z0,z400,z9,z3,z158]),(0,[z0,z1,z1276,z3,z4,z5])]],
   [[(0,[z0,z1,z108,z3,z10,z5])],[(0,[z66,z0,z9,z67,z4,z5]),(0,[z0,z1,z9,z3,z4,z760]),(0,[z0,z1,z3,z1318,z4,z5])],[(0,[z0,z1,z1319,z9,z3,z5]),(0,[z0,z1,z294,z3,z4,z5]),(0,[z0,z1320,z1,z3,z4,z5]),(0,[z0,z14,z25,z3,z10,z5]),(0,[z0,z32,z1,z9,z10,z33]),(0,[z1,z9,z3,z764,z49,z5])],[(0,[z6,z14,z8,z3,z4,z5])],[(0,[z0,z1000,z1,z9,z3,z4]),(0,[z0,z1,z9,z3,z10,z320]),(0,[z167,z1,z9,z3,z10,z5])],[(0,[z0,z1,z9,z3,z4,z1321]),(0,[z356,z266,z1,z3,z4,z5])],[(0,[z0,z1,z1322,z9,z3,z5]),(0,[z0,z1,z1323,z9,z3,z5]),(0,[z1,z9,z3,z4,z54,z559]),(0,[z164,z1,z9,z3,z150,z5]),(0,[z0,z1,z160,z29,z10,z5]),(0,[z0,z1,z65,z3,z296,z5])],[(0,[z0,z265,z1,z3,z49,z5]),(0,[z0,z1,z9,z3,z147,z131]),(0,[z0,z1,z3,z513,z4,z245])],[(0,[z0,z347,z108,z3,z4,z5]),(0,[z0,z1,z163,z3,z171,z5])],[(0,[z0,z1,z1324,z3,z4,z5]),(0,[z0,z7,z1,z3,z116,z5]),(0,[z75,z0,z92,z7,z3,z4]),(0,[z0,z1,z9,z3,z1325,z5]),(0,[z0,z299,z3,z174,z4,z5])],[(0,[z0,z1,z1326,z9,z3,z4]),(0,[z0,z14,z1,z3,z116,z5]),(0,[z0,z1,z9,z3,z1327,z5])],[(0,[z0,z1,z9,z3,z1328,z5]),(0,[z0,z1,z9,z3,z755,z5])],[(0,[z0,z7,z3,z49,z259,z5]),(0,[z0,z1,z3,z4,z5,z810]),(0,[z0,z1,z9,z3,z4,z131]),(0,[z0,z1,z65,z3,z158,z5])],[(0,[z0,z1,z140,z3,z4,z5]),(0,[z52,z1,z9,z172,z371,z5]),(0,[z0,z200,z1,z723,z3,z4]),(0,[z75,z0,z9,z3,z4,z141])],[(0,[z398,z0,z1,z100,z9,z4]),(0,[z0,z1,z1319,z445,z9,z5]),(0,[z0,z1,z9,z4,z1329,z5]),(0,[z0,z900,z1,z3,z4,z5]),(0,[z0,z1,z831,z3,z10,z5]),(0,[z0,z1,z9,z3,z228,z5])],[(0,[z0,z299,z38,z3,z4,z5]),(0,[z0,z1,z9,z3,z1330,z5])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 504) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 504).take 507) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1011).take 405) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1416)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [504, 507, 405] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 152).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 152).take 160).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 312).take 155).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 467).take 45).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [152, 160, 155, 45] = true :=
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

end PEqualNP.Outside.L_meta_93593

theorem PEqualNP.Outside.L_meta_93593 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241888 * 2 ^ 32 + 3974676672) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241888 * 2 ^ 32 + 3974676672) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93593.solve