import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81935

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
  Nat.testBit (3941264008 * 2 ^ 32 + 3940606080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x20015856b0dc386c#64 ++ 0x08005615ac370e1b#64 ++ 0xfce3f8fff3fc78fd#64 ++ 0xbf38fe3ffcff1e3f#64 : BitVec 256),
   (0x014cc33155c58b15#64 ++ 0x005330cc557162c5#64 ++ 0x7f5cc731fdc78f1e#64 ++ 0xdfd731cc7f71e3c7#64 : BitVec 256),
   (0x0a9705c18a02d5b8#64 ++ 0x82a5c1706280b56e#64 ++ 0xff9f07c18e07ffff#64 ++ 0xffe7c1f06381ffff#64 : BitVec 256),
   (0x07e006ba0f680ec0#64 ++ 0x41f801ae83da03b0#64 ++ 0xafe007fe0ff80fe0#64 ++ 0xebf801ff83fe03f8#64 : BitVec 256),
   (0x97fae8000fb76000#64 ++ 0x25feba0003edd800#64 ++ 0x37fff8000ffff003#64 ++ 0x0dfffe0003fffc00#64 : BitVec 256),
   (0x5bffb7ede0000000#64 ++ 0x16ffedfb78000000#64 ++ 0x3bfffffff0000000#64 ++ 0x0efffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [13, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0004033150408b15 0x000100cc541022c5 0x48000731f0000f1c 0xd20001cc7c0003c7

def z1 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z2 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z3 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z4 : W := mkw 0x214ddb77f5ddbb7d 0x085376ddfd776edf 0xffffffffffffffff 0xffffffffffffffff

def z5 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x3bfffffff0000000 0x0efffffffc000000

def z6 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z7 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z8 : W := mkw 0x27e11efeaf783ee8 0x49f847bfabde0fba 0xafe33ffe0ff87fe1 0xebf8cfff83fe1ff8

def z9 : W := mkw 0x0000001200480840 0x0000000480120210 0xace000fe03f808e0 0xab38003f80fe0238

def z10 : W := mkw 0x040000000f200000 0x0100000003c80000 0x040000000ff80000 0x0100000003fe0000

def z11 : W := mkw 0x0001004080001028 0x000040102000040a 0xfc8300c1820478fd 0xbf20c03060811e3f

def z12 : W := mkw 0x0a9605810a02c590 0x82a581604280b164 0x031c07000c038702 0x40c701c00300e1c0

def z13 : W := mkw 0x2000581630dc2844 0x080016058c370a11 0x0060f83e71f80000 0x00183e0f9c7e0000

def z14 : W := mkw 0x0000480000942000 0x0000120000250800 0x34e3f80003fc7001 0x0d38fe0000ff1c00

def z15 : W := mkw 0x20011056b048186c 0x08004415ac12061b 0xc80000fff00008fc 0xb200003ffc00023f

def z16 : W := mkw 0x000cc10150858115 0x0003304054216045 0x501cc001f007801e 0x140730007c01e007

def z17 : W := mkw 0x5bfbb6ece0000000 0x16feedbb38000000 0x00e3f8fe70000000 0x0038fe3f9c000000

def z18 : W := mkw 0x9fffeff1dff7ffbd 0xa7fffbfc77fdffef 0xfffffff1ffffffff 0xfffffffc7fffffff

def z19 : W := mkw 0x97faea305ff76a05 0x25feba8c17fdda81 0x37fff8307ffff003 0x0dfffe0c1ffffc00

def z20 : W := mkw 0x00011044a0000000 0x0000441128000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z21 : W := mkw 0x96b22c8a0a3a64c0 0x65ac8b22828e9930 0x80a338ce023870e1 0x2028ce33808e1c38

def z22 : W := mkw 0x901ae80000976000 0x2406ba000025d800 0x101ff8000007f003 0x0407fe000001fc00

def z23 : W := mkw 0x0001004080000000 0x0000401020000000 0x388300c180000000 0x0e20c03060000000

def z24 : W := mkw 0x5bffb7ede0001028 0x16ffedfb7800040a 0xfffffffff20478fd 0xbffffffffc811e3f

def z25 : W := mkw 0x2001485290dc386c 0x08005214a4370e1b 0xfc8300c183fc78fd 0xbf20c03060ff1e3f

def z26 : W := mkw 0x5168b22c60000000 0x145a2c8b18000000 0x0060f83e70000000 0x00183e0f9c000000

def z27 : W := mkw 0x0000000000000000 0x0000000000000000 0x371c00000c078002 0x0dc700000301e000

def z28 : W := mkw 0x20011846a0183068 0x08004611a8060c1a 0x80a338ce023870e1 0x2028ce33808e1c38

def z29 : W := mkw 0x5bffb7ede5018311 0x16ffedfb794060c4 0x3bfffffffc038702 0x4effffffff00e1c0

def z30 : W := mkw 0x014c832145018311 0x005320c8514060c4 0x7f1c07018c078f1e 0xdfc701c06301e3c7

def z31 : W := mkw 0x97fbf844afb76000 0x25fefe112bedd800 0x3ffff8fffffff003 0x0ffffe3ffffffc00

def z32 : W := mkw 0x2a9715d7ba4addfc 0x8aa5c575ee92b77f 0xff9f07fffe07ffff 0xffe7c1ffff81ffff

def z33 : W := mkw 0x494d97ede0000000 0x125365fb78000000 0x3b5cc7fff0000000 0x0ed731fffc000000

def z34 : W := mkw 0x0560023a05680a40 0x4158008e815a0290 0x0060003e01f80000 0x0018000f807e0000

def z35 : W := mkw 0x28175945b096f13c 0x8a05d6516c25bc4f 0x501ff801f007f01f 0x1407fe007c01fc07

def z36 : W := mkw 0x2a975dd7badefdfc 0x8aa5d775eeb7bf7f 0xffffffffffffffff 0xffffffffffffffff

def z37 : W := mkw 0x200048121adefdfc 0x8800120486b7bf7f 0xc40000000fffffff 0xf100000003ffffff

def z38 : W := mkw 0x0000401015c50a05 0x0000100405714281 0x0000000001c00000 0x0000000000700000

def z39 : W := mkw 0x5bffb7edea02d5b8 0x96ffedfb7a80b56e 0xfffffffffe07ffff 0xffffffffff81ffff

def z40 : W := mkw 0x9eb32cc08a3274a8 0xa7accb30228c9d2a 0x80a338c0023870e1 0x2028ce30008e1c38

def z41 : W := mkw 0x014c832145018311 0x005320c8514060c4 0x3b5cc731fc038702 0x4ed731cc7f00e1c0

def z42 : W := mkw 0x13faa00000000000 0x04fea80000000000 0x031c000000000000 0x00c7000000000000

def z43 : W := mkw 0x20015844b094302c 0x080056112c250c0b 0x5003f801f004701d 0x1400fe007c011c07

def z44 : W := mkw 0x0000000200080040 0x0000000080020010 0x80a000ce023800e0 0x20280033808e0038

def z45 : W := mkw 0x0560023a05680a40 0x4158008e815a0290 0x2f60073e0df80f00 0xcbd801cf837e03c0

def z46 : W := mkw 0x97fae0000fa74000 0x25feb80003e9d000 0x375cc0000dc78002 0x0dd730000371e000

def z47 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0x0360073e0df80700 0x40d801cf837e01c0

def z48 : W := mkw 0x97faa0000f234000 0x25fea80003c8d000 0x031c00000c038002 0x00c700000300e000

def z49 : W := mkw 0x97fee9015fb7e115 0x25ffba4057edf845 0x77fff801fffff01f 0x1dfffe007ffffc07

def z50 : W := mkw 0xb7fffb77fffffb7d 0x2dfffeddfffffedf 0xffffffffffffffff 0xffffffffffffffff

def z51 : W := mkw 0x028004800a000480 0x00a0012002800120 0xaf8007c00e000fe0 0xebe001f0038003f8

def z52 : W := mkw 0x9008e80000952000 0x24023a0000254800 0x0000f80000000000 0x00003e0000000000

def z53 : W := mkw 0x0148c23055c50a05 0x0052308c15714281 0x0040c03071c00000 0x0010300c1c700000

def z54 : W := mkw 0x0bdfc7f1dfc7dfbd 0x82f7f1fc77f1f7ef 0xffdfc7f1ffc7ffff 0xfff7f1fc7ff1ffff

def z55 : W := mkw 0x901ee9015097e115 0x2407ba405425f845 0x501ff801f007f01f 0x1407fe007c01fc07

def z56 : W := mkw 0x081701418002d138 0x8205c0506000b44e 0x501f00018007f01f 0x1407c0006001fc07

def z57 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0xc400000003fc78fd 0xb100000000ff1e3f

def z58 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x131ff8000c07f003 0x04c7fe000301fc00

def z59 : W := mkw 0x03e006a800000000 0x00f801aa00000000 0x2be007fe00000000 0x0af801ff80000000

def z60 : W := mkw 0x040000120f680ec0 0x4100000483da03b0 0x840000000ff80fe0 0xe100000003fe03f8

def z61 : W := mkw 0x1168a00000000000 0x045a280000000000 0x0060f80000000000 0x00183e0000000000

def z62 : W := mkw 0xb7fbf856bfff786c 0x2dfefe15afffde1b 0xfffff8fffffff8ff 0xbffffe3ffffffe3f

def z63 : W := mkw 0x0140022000000000 0x0050008800000000 0x2b40073000000000 0x0ad001cc00000000

def z64 : W := mkw 0x0000000000000000 0x0000000000000000 0x28e000fe00000000 0x0a38003f80000000

def z65 : W := mkw 0x03ecc7b955c58b15 0x00fb31ee557162c5 0x7ffcc7fffdc78f1e 0xdfff31ffff71e3c7

def z66 : W := mkw 0x028006ba0a480ec0 0x40a001ae829203b0 0xaf8007fe0e000fe0 0xebe001ff838003f8

def z67 : W := mkw 0xb6b33846aa3a7068 0x2dacce11aa8e9c1a 0x80a338ce023870e1 0x2028ce33808e1c38

def z68 : W := mkw 0x014c832145018311 0x005320c8514060c4 0x031c07000c038702 0x40c701c00300e1c0

def z69 : W := mkw 0x5ab334cca0000000 0x16accd3328000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z70 : W := mkw 0x5ab334cca0000000 0x16accd3328000000 0x00a338ce00000000 0x0028ce3380000000

def z71 : W := mkw 0x97feeb315ff7eb15 0x25ffbacc57fdfac5 0x7fffff31ffffff1f 0xdfffffcc7fffffc7

def z72 : W := mkw 0x96b228000a326000 0x25ac8a00028c9800 0x00a3380002387001 0x0028ce00008e1c00

def z73 : W := mkw 0x957ae80005b76000 0x255eba00016dd800 0x107ff80001fff003 0x041ffe00007ffc00

def z74 : W := mkw 0x0ff707fb8f6adff8 0xc3fdc1fee3dab7fe 0xffff07ff8fffffff 0xffffc1ffe3ffffff

def z75 : W := mkw 0x8400480005b52000 0x21001200016d4800 0x0000000001f80000 0x00000000007e0000

def z76 : W := mkw 0x080505c1800095b8 0x820141706000256e 0xc80007c180000ffc 0xf20001f0600003ff

def z77 : W := mkw 0x981fe9418097f138 0xa607fa506025fc4e 0x501ff8018007f01f 0x1407fe006001fc07

def z78 : W := mkw 0x0148c00005850000 0x0052300001614000 0x375cc0000dc78002 0x0dd730000371e000

def z79 : W := mkw 0x5bfea7a940000000 0x16ffa9ea50000000 0x031c070000000000 0x00c701c000000000

def z80 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x071c00000ffff003 0x01c7000003fffc00

def z81 : W := mkw 0x07e000120f680ec0 0x41f8000483da03b0 0xa7e000000ff80fe0 0xe9f8000003fe03f8

def z82 : W := mkw 0x06a0048a0a2804c0 0x41a80122828a0130 0x80a000ce023800e0 0x20280033808e0038

def z83 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0x80e3f8fe73f870e1 0x2038fe3f9cfe1c38

def z84 : W := mkw 0x014c832140000000 0x005320c850000000 0x3b5cc731f0000000 0x0ed731cc7c000000

def z85 : W := mkw 0x000006ba00480ec0 0x400001ae801203b0 0x880007fe00000fe0 0xe20001ff800003f8

def z86 : W := mkw 0x5fffb7ffef680ec0 0x57ffedfffbda03b0 0xbffffffffff80fe0 0xeffffffffffe03f8

def z87 : W := mkw 0x0148c23055c50a05 0x0052308c15714281 0x7c40c031f1c4081c 0x9f10300c7c710207

def z88 : W := mkw 0x06a0048a0a2804c0 0x41a80122828a0130 0xafa007ce0e380fe0 0xebe801f3838e03f8

def z89 : W := mkw 0x03e0000000000000 0x00f8000000000000 0x23e0000000000000 0x08f8000000000000

def z90 : W := mkw 0x080505c18a02d5b8 0x820141706280b56e 0xcc0007c18e07ffff 0xf30001f06381ffff

def z91 : W := mkw 0x07ecc7bb5fed8fd5 0x41fb31eed7fb63f5 0xfffcc7ffffff8ffe 0xffff31ffffffe3ff

def z92 : W := mkw 0x0000001200480840 0x0000000480120210 0x0060003e01f80000 0x0018000f807e0000

def z93 : W := mkw 0x9568e80005b52000 0x255a3a00016d4800 0x0060f80001f80000 0x00183e00007e0000

def z94 : W := mkw 0x97faeeba0fff6ec0 0x65febbae83ffdbb0 0xbffffffe0fffffe3 0xefffffff83fffff8

def z95 : W := mkw 0x5bfea7a94a02c590 0x96ffa9ea5280b164 0x031c07000c038702 0x40c701c00300e1c0

def z96 : W := mkw 0x0004033150408b15 0x000100cc541022c5 0x7f1c0731fc078f1e 0xdfc701cc7f01e3c7

def z97 : W := mkw 0x014c833150408b15 0x005320cc541022c5 0x7b5cc731f0000f1c 0xded731cc7c0003c7

def z98 : W := mkw 0x27e04eba1ffc3eec 0x49f813ae87ff0fbb 0xefe007fe0ffc7ffd 0xfbf801ff83ff1fff

def z99 : W := mkw 0x0eb705cb8a2ad5f8 0xc3adc172e28ab57e 0xffbf07cf8e3fffff 0xffefc1f3e38fffff

def z100 : W := mkw 0x040000020a2804c0 0x41000000828a0130 0x80000000023800e0 0x20000000008e0038

def z101 : W := mkw 0x0a9745d19fc7dfbd 0x82a5d17467f1f7ef 0xff9f07c18fc7ffff 0xffe7c1f063f1ffff

def z102 : W := mkw 0x0000480000942000 0x0000120000250800 0x1003f80000047001 0x0400fe0000011c00

def z103 : W := mkw 0x5168a22840000000 0x145a288a10000000 0x0000000000000000 0x0000000000000000

def z104 : W := mkw 0x000000000a02d5b8 0x800000000280b56e 0xc40000000e07ffff 0xf10000000381ffff

def z105 : W := mkw 0x0a9705c180000000 0x02a5c17060000000 0x3b9f07c180000000 0x0ee7c1f060000000

def z106 : W := mkw 0x20055957b0dcb97c 0x08015655ec372e5f 0xffffffffffffffff 0xffffffffffffffff

def z107 : W := mkw 0x014cc32155858315 0x005330c8556160c5 0x531cc701fc07871e 0x54c731c07f01e1c7

def z108 : W := mkw 0x27e15efebffc3eec 0x49f857bfafff0fbb 0xffe3fffffffc7ffd 0xfff8ffffffff1fff

def z109 : W := mkw 0x97fae80005b52000 0x25feba00016d4800 0x33fff80001f80000 0x0cfffe00007e0000

def z110 : W := mkw 0x0a9304c08a0254a8 0x82a4c1302280952a 0x808300c0020070e1 0x2020c03000801c38

def z111 : W := mkw 0x5bfea7a945018311 0x16ffa9ea514060c4 0x031c07000c038702 0x40c701c00300e1c0

def z112 : W := mkw 0x25605a3e35fc2a44 0x4958168f8d7f0a91 0x0060f83e71f80000 0x00183e0f9c7e0000

def z113 : W := mkw 0x0ff705c18f22d5b8 0x83fdc17063c8b56e 0xffff07c18fffffff 0xffffc1f063ffffff

def z114 : W := mkw 0x029200000a024000 0x00a4800002809000 0x379f00000e07f003 0x0de7c0000381fc00

def z115 : W := mkw 0x07f206ba0f6a4ec0 0x41fc81ae83da93b0 0xbfff07fe0fffffe3 0xefffc1ff83fffff8

def z116 : W := mkw 0x53e8b6ac60000000 0x14fa2dab18000000 0x2be0fffe70000000 0x0af83fff9c000000

def z117 : W := mkw 0x07e006a80f200680 0x41f801aa03c801a0 0x030007000c000700 0x40c001c0030001c0

def z118 : W := mkw 0x014cc33150c40804 0x005330cc54310201 0x7f5cc731f1c4081c 0x9fd731cc7c710207

def z119 : W := mkw 0x280515d7b0489dfc 0x8a014575ec12277f 0xc80007fff0000ffc 0xf20001fffc0003ff

def z120 : W := mkw 0x12b2200000000000 0x04ac880000000000 0x00a3380000000000 0x0028ce0000000000

def z121 : W := mkw 0x080507fb80489ff8 0xc20141fee01227fe 0xc80007ff80000ffc 0xf20001ffe00003ff

def z122 : W := mkw 0x095fc371d5c7db3d 0x8257f0dc7571f6cf 0x7f5fc731fdc7ff1f 0xdfd7f1cc7f71ffc7

def z123 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xcb1c07c18c038ffe 0xf2c701f06300e3ff

def z124 : W := mkw 0x97faa6ba0f6b4ec0 0x65fea9ae83dad3b0 0xaffc07fe0ffb8fe2 0xebff01ff83fee3f8

def z125 : W := mkw 0xdffff945efb76000 0x37fffe517bedd800 0x37fff801fffff003 0x0dfffe007ffffc00

def z126 : W := mkw 0x000cc33150c58b15 0x000330cc543162c5 0x581cc731f0078f1e 0xd60731cc7c01e3c7

def z127 : W := mkw 0x014c832140008110 0x005320c850002044 0x7f5cc731fc078f1e 0xdfd731cc7f01e3c7

def z128 : W := mkw 0x5020300c20000000 0x14080c0308000000 0x0020380e00000000 0x00080e0380000000

def z129 : W := mkw 0x840048000fb7f5b8 0xa100120003edfd6e 0xc40000000fffffff 0xf100000003ffffff

def z130 : W := mkw 0x7bfffffff0dc386c 0x1efffffffc370e1b 0xfffffffff3fc78fd 0xbffffffffcff1e3f

def z131 : W := mkw 0x97fae8120fff6840 0x25feba0483ffda10 0xbffff8fe0ffff8e3 0xaffffe3f83fffe38

def z132 : W := mkw 0x214dd377f5cd9b7d 0x085374ddfd7366df 0xff5cc7fffdc78ffe 0xffd731ffff71e3ff

def z133 : W := mkw 0x2000481215ddbb7d 0x0800120485776edf 0xc40000000fffffff 0xf100000003ffffff

def z134 : W := mkw 0x5fffb7edef200680 0x57ffedfb7bc801a0 0x3bfffffffc000700 0x4effffffff0001c0

def z135 : W := mkw 0x0560023a0f680ec0 0x4158008e83da03b0 0x8460003e0ff80fe0 0xe118000f83fe03f8

def z136 : W := mkw 0x06a0049a0a680cc0 0x41a80126829a0330 0xace000fe03f808e0 0xab38003f80fe0238

def z137 : W := mkw 0x0eb304ca8a2a54e8 0xc3acc132a28a953a 0x80a300ce023870e1 0x2028c033808e1c38

def z138 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x131fff01f0000000 0x04c7ffc07c000000

def z139 : W := mkw 0x07e000000f200000 0x01f8000003c80000 0x27e000000ff80000 0x09f8000003fe0000

def z140 : W := mkw 0x5fffb7edef200000 0x17ffedfb7bc80000 0x3ffffffffff80000 0x0ffffffffffe0000

def z141 : W := mkw 0x07e000120f680840 0x01f8000483da0210 0xafe000fe0ff808e0 0xabf8003f83fe0238

def z142 : W := mkw 0x97feefbb5fffefd5 0x65ffbbeed7fffbf5 0xffffffffffffffff 0xffffffffffffffff

def z143 : W := mkw 0x5bfff7fdf5c58b15 0x16fffdff7d7162c5 0x7ffffffffdc78f1e 0xdfffffffff71e3c7

def z144 : W := mkw 0x0804058100008590 0x8201016040002164 0x0000070000000700 0x400001c0000001c0

def z145 : W := mkw 0x13faa00000000000 0x04fea80000000000 0x33fff80000000000 0x0cfffe0000000000

def z146 : W := mkw 0x00011044a0000000 0x0000441128000000 0x080000fff0000000 0x0200003ffc000000

def z147 : W := mkw 0xb7fae8121fff786c 0x2dfeba0487ffde1b 0xf7fff8000ffff8ff 0xbdfffe0003fffe3f

def z148 : W := mkw 0x33fbf856b0dc386c 0x0cfefe15ac370e1b 0xfffff8fff3fc78fd 0xbffffe3ffcff1e3f

def z149 : W := mkw 0x597fb36de0000000 0x165fecdb78000000 0x107ff83ff0000000 0x041ffe0ffc000000

def z150 : W := mkw 0x0000480000942000 0x0000120000250800 0x0060f80001f80000 0x00183e00007e0000

def z151 : W := mkw 0x07e006ba05680a40 0x41f801ae815a0290 0x2be007fe01f80000 0x0af801ff807e0000

def z152 : W := mkw 0x000100408a02d5b8 0x800040102280b56e 0xfc8300c18e07ffff 0xff20c0306381ffff

def z153 : W := mkw 0x0000000000000000 0x0000000000000000 0xac8000c0020008e0 0xab20003000800238

def z154 : W := mkw 0x96bae8000ab76000 0x25aeba0002add800 0x10bff800023ff003 0x042ffe00008ffc00

def z155 : W := mkw 0xb01bf856b0df786c 0x2c06fe15ac37de1b 0xfcfff8fff3fff8ff 0xbf3ffe3ffcfffe3f

def z156 : W := mkw 0x5bfeb7ad60000000 0x16ffadeb58000000 0x037cff3e70000000 0x00df3fcf9c000000

def z157 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z158 : W := mkw 0x4a9717ede0000000 0x12a5c5fb78000000 0x3b9f07fff0000000 0x0ee7c1fffc000000

def z159 : W := mkw 0xdffea7a94f234000 0x37ffa9ea53c8d000 0x031c07000c038002 0x00c701c00300e000

def z160 : W := mkw 0x0140000005000000 0x0050000001400000 0x274000000dc00000 0x09d0000003700000

def z161 : W := mkw 0x0420000a00280040 0x41080002800a0010 0x0020000e00380000 0x00080003800e0000

def z162 : W := mkw 0x5bffb7edea000480 0x16ffedfb7a800120 0xbffffffffe000fe0 0xefffffffff8003f8

def z163 : W := mkw 0x0148c23055c50a05 0x0052308c15714281 0x2f40c7307dc00f00 0xcbd031cc1f7003c0

def z164 : W := mkw 0x080505c1800095b8 0x820141706000256e 0xfc8307c182047ffd 0xff20c1f060811fff

def z165 : W := mkw 0x0004010100008110 0x0001004040002044 0x7f1c07018c078f1e 0xdfc701c06301e3c7

def z166 : W := mkw 0x0005014180009138 0x000140506000244e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z167 : W := mkw 0x0ff707e98f22d7b8 0xc3fdc1fa63c8b5ee 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z168 : W := mkw 0x07ec87bb4f698fd1 0x41fb21eed3da63f4 0xaffc07fe0ffb8fe2 0xebff01ff83fee3f8

def z169 : W := mkw 0x0000000005018311 0x00000000014060c4 0x000000000c038702 0x400000000300e1c0

def z170 : W := mkw 0x20055b77f0dcbb7d 0x080156ddfc372edf 0xfce3fffff3fc7ffd 0xff38fffffcff1fff

def z171 : W := mkw 0x0000001200480840 0x0000000480120210 0x8400000003f808e0 0xa100000000fe0238

def z172 : W := mkw 0x0a9707fb8a4adff8 0xc2a5c1fee292b7fe 0xff9f07ff8e07ffff 0xffe7c1ffe381ffff

def z173 : W := mkw 0x5bffb7edea02c590 0x96ffedfb7a80b164 0x3bfffffffc038702 0x4effffffff00e1c0

def z174 : W := mkw 0x480517ede0000000 0x120145fb78000000 0x38e3fffff0000000 0x0e38fffffc000000

def z175 : W := mkw 0x014cc10155858115 0x0053304055616045 0x775cc001fdc7801e 0x1dd730007f71e007

def z176 : W := mkw 0x0ff707fb8f680ec0 0x43fdc1fee3da03b0 0xbfff07ff8ff80fe0 0xefffc1ffe3fe03f8

def z177 : W := mkw 0xdbffffede0976000 0x36fffffb7825d800 0x3bfffffff007f003 0x0efffffffc01fc00

def z178 : W := mkw 0x97fae8000fb7f5b8 0xa5feba0003edfd6e 0xf7fff8000fffffff 0xfdfffe0003ffffff

def z179 : W := mkw 0x2000581630dc2844 0x080016058c370a11 0x34e3f83e73fc7001 0x0d38fe0f9cff1c00

def z180 : W := mkw 0x029300408a025028 0x00a4c0102280940a 0xff9f00c18e07f8ff 0xbfe7c0306381fe3f

def z181 : W := mkw 0x0bd707f18f42dfb8 0x82f5c1fc63d0b7ee 0xffdf07f18fc7ffff 0xfff7c1fc63f1ffff

def z182 : W := mkw 0x0000001000400800 0x0000000400100200 0x2c40003001c00800 0x8b10000c00700200

def z183 : W := mkw 0x5bffb7ede0008110 0x16ffedfb78002044 0x7ffffffffc078f1e 0xdfffffffff01e3c7

def z184 : W := mkw 0x581fb145e0000000 0x1607ec5178000000 0x101ff801f0000000 0x0407fe007c000000

def z185 : W := mkw 0x000000000a0254a8 0x800000000280952a 0x80000000020070e1 0x2000000000801c38

def z186 : W := mkw 0x7bfffffff0dc2844 0x1efffffffc370a11 0x3bfffffff1f80000 0x0efffffffc7e0000

def z187 : W := mkw 0x480407a940000000 0x120101ea50000000 0x0000070000000000 0x000001c000000000

def z188 : W := mkw 0x0140023005400a00 0x0050008c01500280 0x2f4007300dc00f00 0xcbd001cc037003c0

def z189 : W := mkw 0x0000401010c40804 0x0000100404310201 0x7c40c031f1c4081c 0x9f10300c7c710207

def z190 : W := mkw 0x97f228000f326000 0x25fc8a0003cc9800 0x27e338000ff87001 0x09f8ce0003fe1c00

def z191 : W := mkw 0x7169fa7ef0dc386c 0x1c5a7e9fbc370e1b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z192 : W := mkw 0x5bfea7a940000000 0x16ffa9ea50000000 0x33ffff0000000000 0x0cffffc000000000

def z193 : W := mkw 0x029200000a02d5b8 0x80a480000280b56e 0xf79f00000e07ffff 0xfde7c0000381ffff

def z194 : W := mkw 0x68055ffff0dc386c 0x1a0157fffc370e1b 0xfce3fffff3fc78fd 0xbf38fffffcff1e3f

def z195 : W := mkw 0x0a9705c1800095b8 0x82a5c1706000256e 0xfb9f07c180000ffc 0xfee7c1f0600003ff

def z196 : W := mkw 0x97faa0000f234000 0x25fea80003c8d000 0x379f00000e07f003 0x0de7c0000381fc00

def z197 : W := mkw 0x014ccb3155d5ab15 0x005332cc55756ac5 0x7fffff31ffffff1f 0xdfffffcc7fffffc7

def z198 : W := mkw 0x07e8c0000fa50000 0x01fa300003e94000 0x37fcc0000fff8002 0x0dff300003ffe000

def z199 : W := mkw 0x0004010100008110 0x0001004040002044 0x031c07000c038702 0x40c701c00300e1c0

def z200 : W := mkw 0x0000401015c58b15 0x00001004057162c5 0x440000000dc78f1e 0xd10000000371e3c7

def z201 : W := mkw 0x0bdf87e1ca02d5b8 0x82f7e1f87280b56e 0xffdfc7f1fe07ffff 0xfff7f1fc7f81ffff

def z202 : W := mkw 0x5a9fb5c5e0000000 0x16a7ed7178000000 0x3b9fffc1f0000000 0x0ee7fff07c000000

def z203 : W := mkw 0x48051145e0000000 0x1201445178000000 0x00000001f0000000 0x000000007c000000

def z204 : W := mkw 0x5bffb7ffe0480ec0 0x56ffedfff81203b0 0xbbfffffff0000fe0 0xeefffffffc0003f8

def z205 : W := mkw 0x97feeb214fb7e311 0x25ffbac853edf8c4 0x37ffff000ffff703 0x4dffffc003fffdc0

def z206 : W := mkw 0x20011046a0081068 0x08004411a802041a 0x800000ce000000e0 0x2000003380000038

def z207 : W := mkw 0x5bffb145e0000000 0x16ffec5178000000 0x33fff801f0000000 0x0cfffe007c000000

def z208 : W := mkw 0xdfffffedefb7f5b8 0xb7fffffb7bedfd6e 0xffffffffffffffff 0xffffffffffffffff

def z209 : W := mkw 0xd7fafa2c6fb76000 0x35febe8b1bedd800 0x37fff83e7ffff003 0x0dfffe0f9ffffc00

def z210 : W := mkw 0x0a9605810a02d5b8 0x82a581604280b56e 0xc71c07000e07ffff 0xf1c701c00381ffff

def z211 : W := mkw 0x000cc11155c58b15 0x00033044557162c5 0x541cc001fdc78f1e 0xd50730007f71e3c7

def z212 : W := mkw 0x480517ede0000000 0x120145fb78000000 0x080007fff0000000 0x020001fffc000000

def z213 : W := mkw 0x680517fff048186c 0x1a0145fffc12061b 0xc80007fff00008fc 0xb20001fffc00023f

def z214 : W := mkw 0x03dec3315fc7cb15 0x00f7b0cc57f1f2c5 0x7fdfc731ffc7ff1f 0xdff7f1cc7ff1ffc7

def z215 : W := mkw 0x9fffa5c18f23d5b8 0xa7ffe97063c8f56e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z216 : W := mkw 0x13fee33155c58b15 0x04ffb8cc557162c5 0x7fffff31fdc78f1e 0xdfffffcc7f71e3c7

def z217 : W := mkw 0xdfffffedefb76000 0x37fffffb7bedd800 0x3ffffffffffff003 0x0ffffffffffffc00

def z218 : W := mkw 0x20011844a0103028 0x0800461128040c0a 0x0003380000007001 0x0000ce0000001c00

def z219 : W := mkw 0x97faeea80fb76680 0x65febbaa03edd9a0 0x37ffff000ffff703 0x4dffffc003fffdc0

def z220 : W := mkw 0x17faa0000f200000 0x05fea80003c80000 0x37fff8000ff80000 0x0dfffe0003fe0000

def z221 : W := mkw 0x014cc7bb55cd8fd5 0x405331eed57363f5 0xff5cc7fffdc78ffe 0xffd731ffff71e3ff

def z222 : W := mkw 0x068004920f680ec0 0x41a0012483da03b0 0xaf8007c00ff80fe0 0xebe001f003fe03f8

def z223 : W := mkw 0xa40048121fff786c 0x2900120487ffde1b 0xc40000000ffff8ff 0xb100000003fffe3f

def z224 : W := mkw 0x03ec87a940000000 0x00fb21ea50000000 0x3bfcc7fff0000000 0x0eff31fffc000000

def z225 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0x80e000fe03f800e0 0x2038003f80fe0038

def z226 : W := mkw 0x20011846a0183068 0x08004611a8060c1a 0xfca338cf823c78fd 0xbf28ce33e08f1e3f

def z227 : W := mkw 0x93fae80000976000 0x24feba000025d800 0x33fff8000007f003 0x0cfffe000001fc00

def z228 : W := mkw 0x581fb7ede0000000 0x1607edfb78000000 0x181ffffff0000000 0x0607fffffc000000

def z229 : W := mkw 0x0560023a05680a40 0x4158008e815a0290 0xace000fe03f808e0 0xab38003f80fe0238

def z230 : W := mkw 0x056006ba05680ec0 0x415801ae815a03b0 0x886007fe01f80fe0 0xe21801ff807e03f8

def z231 : W := mkw 0x0a9715c5aa02d5b8 0x82a5c5716a80b56e 0xfffffffffe07ffff 0xffffffffff81ffff

def z232 : W := mkw 0x214ccb3355ddbb7d 0x085332ccd5776edf 0xff5cc731ffffffff 0xffd731cc7fffffff

def z233 : W := mkw 0x0000401010c40804 0x0000100404310201 0x4400000001c4081c 0x9100000000710207

def z234 : W := mkw 0x0148c80005952000 0x0052320001654800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z235 : W := mkw 0x00015844a0942000 0x0000561128250800 0x3ce3f8fff3fc7001 0x0f38fe3ffcff1c00

def z236 : W := mkw 0x081701418002d138 0x8205c0506000b44e 0x7f1f07018c07ff1f 0xdfc7c1c06301ffc7

def z237 : W := mkw 0x2a975dd7b0dc386c 0x0aa5d775ec370e1b 0xfffffffff3fc78fd 0xbffffffffcff1e3f

def z238 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x4840c731f1c00f1c 0xd21031cc7c7003c7

def z239 : W := mkw 0x0fffc7fbdfefdffd 0xc3fff1fef7fbf7ff 0xffffc7ffffffffff 0xfffff1ffffffffff

def z240 : W := mkw 0x0a9745d19ac6ddbc 0x82a5d17466b1b76f 0xffdfc7f1ffc7ffff 0xfff7f1fc7ff1ffff

def z241 : W := mkw 0xb569f856b5fd386c 0x2d5a7e15ad7f4e1b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z242 : W := mkw 0x0000023050400a05 0x0000008c14100281 0x0000003070000000 0x0000000c1c000000

def z243 : W := mkw 0x20015856b0dc2844 0x08005615ac370a11 0x38e3f8fff1f80000 0x0e38fe3ffc7e0000

def z244 : W := mkw 0xdfffffede5b52000 0x37fffffb796d4800 0x3bfffffff1f80000 0x0efffffffc7e0000

def z245 : W := mkw 0x0000401210cc0844 0x0000100484330211 0xfce0c0fff3fc08fc 0xbf38303ffcff023f

def z246 : W := mkw 0x0004010100000000 0x0001004040000000 0x3b1c070180000000 0x0ec701c060000000

def z247 : W := mkw 0x9eb72dc18a32f5b8 0xa7adcb70628cbd6e 0xffbf3fc18e3fffff 0xffefcff0638fffff

def z248 : W := mkw 0x014cc3315fc7dfbd 0x805330cc57f1f7ef 0xff5cc731ffc7ffff 0xffd731cc7ff1ffff

def z249 : W := mkw 0x0004010100008110 0x0001004040002044 0x4800070180000f1c 0xd20001c0600003c7

def z250 : W := mkw 0x13fae00005850000 0x04feb80001614000 0x37fff8000dc78002 0x0dfffe000371e000

def z251 : W := mkw 0x2ff75fffbffefffc 0xcbfdd7ffefffbfff 0xffffffffffffffff 0xffffffffffffffff

def z252 : W := mkw 0x000c810140018111 0x0003204050006044 0x001c000000038002 0x000700000000e000

def z253 : W := mkw 0x014006ba05480ec0 0x405001ae815203b0 0xaf4007fe0dc00fe0 0xebd001ff837003f8

def z254 : W := mkw 0xb7fbf844bfb7702c 0x2dfefe112feddc0b 0x77fff801fffff01f 0x1dfffe007ffffc07

def z255 : W := mkw 0x0000100420000000 0x0000040108000000 0x0060f83e70000000 0x00183e0f9c000000

def z256 : W := mkw 0x0004411115c58b15 0x00011044457162c5 0x7f1c07018dc78f1e 0xdfc701c06371e3c7

def z257 : W := mkw 0x028004800a000480 0x00a0012002800120 0x030007000c000700 0x40c001c0030001c0

def z258 : W := mkw 0x07e04eba0ffc2ec0 0x41f813ae83ff0bb0 0xbfe3fffe0ffc7fe1 0xeff8ffff83ff1ff8

def z259 : W := mkw 0x0144033155408b15 0x005100cc555022c5 0x6f400731fdc00f1c 0xdbd001cc7f7003c7

def z260 : W := mkw 0x13faa0000a024000 0x04fea80002809000 0x37fff8000e07f003 0x0dfffe000381fc00

def z261 : W := mkw 0x840048000fb76000 0x2100120003edd800 0x040000000ffff003 0x0100000003fffc00

def z262 : W := mkw 0xdfffb7edef234000 0x37ffedfb7bc8d000 0x3bfffffffc038002 0x0effffffff00e000

def z263 : W := mkw 0x07e006ba0f6adff8 0xc1f801ae83dab7fe 0xefe007fe0fffffff 0xfbf801ff83ffffff

def z264 : W := mkw 0x20015856badefdfc 0x88005615aeb7bf7f 0xfce3f8ffffffffff 0xff38fe3fffffffff

def z265 : W := mkw 0x5bffb7edea024000 0x16ffedfb7a809000 0x3ffffffffe07f003 0x0fffffffff81fc00

def z266 : W := mkw 0x2148da3675dd2a45 0x0852368d9d774a91 0x0060f83e71f80000 0x00183e0f9c7e0000

def z267 : W := mkw 0x97faec800fb76480 0x25febb2003edd920 0xbfffffc00fffffe3 0xeffffff003fffff8

def z268 : W := mkw 0x0fe507fb8f689ff8 0xc3f941fee3da27fe 0xefe007ff8ff80ffc 0xfbf801ffe3fe03ff

def z269 : W := mkw 0x00011044a0001028 0x000044112800040a 0xfce3f8fff20478fd 0xbf38fe3ffc811e3f

def z270 : W := mkw 0x014dd375f5c58b15 0x005374dd7d7162c5 0x7ffffffffdc78f1e 0xdfffffffff71e3c7

def z271 : W := mkw 0x9012280000126000 0x24048a0000049800 0x0003380000007001 0x0000ce0000001c00

def z272 : W := mkw 0x20015856b5ddbb7d 0x08005615ad776edf 0xfce3f8ffffffffff 0xff38fe3fffffffff

def z273 : W := mkw 0x014d9365e0000000 0x005364d978000000 0x3bfffffff0000000 0x0efffffffc000000

def z274 : W := mkw 0x581fb145e0000000 0x1607ec5178000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z275 : W := mkw 0x0004433155c58b15 0x000110cc557162c5 0x4c000731fdc78f1e 0xd30001cc7f71e3c7

def z276 : W := mkw 0xdffbfcccafb76000 0x37feff332bedd800 0x37fff8ce0ffff003 0x0dfffe3383fffc00

def z277 : W := mkw 0x0000000000008110 0x0000000000002044 0x440000000c078f1e 0xd10000000301e3c7

def z278 : W := mkw 0x06a006ba0a680ec0 0x41a801ae829a03b0 0x88a007fe02380fe0 0xe22801ff808e03f8

def z279 : W := mkw 0x97faa6a80f234680 0x65fea9aa03c8d1a0 0x031c07000c038702 0x40c701c00300e1c0

def z280 : W := mkw 0x480114cca0000000 0x1200453328000000 0x000000ce00000000 0x0000003380000000

def z281 : W := mkw 0x4a9717edea02d5b8 0x92a5c5fb7a80b56e 0xff9f07fffe07ffff 0xffe7c1ffff81ffff

def z282 : W := mkw 0x0bdf87e1cf03d7b9 0x82f7e1f873c0f5ee 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z283 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0xece000fe03fc78fd 0xbb38003f80ff1e3f

def z284 : W := mkw 0x9568ea3a05fd2a40 0x655a3a8e817f4a90 0x0060f83e01f80000 0x00183e0f807e0000

def z285 : W := mkw 0x00011044a0000000 0x0000441128000000 0x00a338ce00000000 0x0028ce3380000000

def z286 : W := mkw 0x5bfbb4cca0000000 0x16feed3328000000 0x33fff8ce00000000 0x0cfffe3380000000

def z287 : W := mkw 0x7ffffffffffc3eec 0x5fffffffffff0fbb 0xfffffffffffc7ffd 0xffffffffffff1fff

def z288 : W := mkw 0x9fffedc18fb7f5b8 0xa7fffb7063edfd6e 0xffffffc18fffffff 0xfffffff063ffffff

def z289 : W := mkw 0x9ffea5810f23c590 0xa7ffa96043c8f164 0x031c07000c038702 0x40c701c00300e1c0

def z290 : W := mkw 0x03c006b00f400e80 0x00f001ac03d003a0 0xafc007f00fc00fe0 0xebf001fc03f003f8

def z291 : W := mkw 0x0140423015c58b15 0x0050108c057162c5 0x6f4007300dc78f1e 0xdbd001cc0371e3c7

def z292 : W := mkw 0x014cc32150858115 0x005330c854216045 0x7b5cc731f007801e 0x1ed731cc7c01e007

def z293 : W := mkw 0x0000000000000000 0x0000000000000000 0x3483000002047001 0x0d20c00000811c00

def z294 : W := mkw 0x0a9304c08a0254a8 0x82a4c1302280952a 0xaf8307c00e007fe1 0xebe0c1f003801ff8

def z295 : W := mkw 0x5fffb7ffef6adff8 0xd7ffedfffbdab7fe 0xffffffffffffffff 0xffffffffffffffff

def z296 : W := mkw 0xb7fbfefebfff7eec 0x6dfeffbfafffdfbb 0xffffffffffffffff 0xffffffffffffffff

def z297 : W := mkw 0x5bffa7e9c0000000 0x16ffe9fa70000000 0x3b9f07c180000000 0x0ee7c1f060000000

def z298 : W := mkw 0x480517ede00095b8 0x920145fb7800256e 0xc80007fff0000ffc 0xf20001fffc0003ff

def z299 : W := mkw 0x5bffb7ede00095b8 0x96ffedfb7800256e 0xfbfffffff0000ffc 0xfefffffffc0003ff

def z300 : W := mkw 0x781ff957f0dc386c 0x1e07fe55fc370e1b 0xfcfff8fff3fc78fd 0xbf3ffe3ffcff1e3f

def z301 : W := mkw 0x07e004800f200480 0x01f8012003c80120 0xafe007c00ff80fe0 0xebf801f003fe03f8

def z302 : W := mkw 0x20015844b094302c 0x080056112c250c0b 0xfc83f8c1f20478fd 0xbf20fe307c811e3f

def z303 : W := mkw 0x029204800a024480 0x00a4812002809120 0xbf9f07c00e07ffe3 0xefe7c1f00381fff8

def z304 : W := mkw 0xb568f81635fd2844 0x2d5a3e058d7f4a11 0x0060f83e71f80000 0x00183e0f9c7e0000

def z305 : W := mkw 0xa4015856bfff786c 0x29005615afffde1b 0xfce3f8fffffff8ff 0xbf38fe3ffffffe3f

def z306 : W := mkw 0x0568c23a55ed0a45 0x415a308e957b4291 0x0060c03e71f80000 0x0018300f9c7e0000

def z307 : W := mkw 0x0000000000000000 0x0000000000000000 0x7c0000018004081c 0x9f00000060010207

def z308 : W := mkw 0x96b228000a326000 0x25ac8a00028c9800 0x37bf38000e3ff003 0x0defce00038ffc00

def z309 : W := mkw 0x000401010a02d5b8 0x800100404280b56e 0xff1c07018e07ffff 0xffc701c06381ffff

def z310 : W := mkw 0x0280048000000000 0x00a0012000000000 0x2b8007c000000000 0x0ae001f000000000

def z311 : W := mkw 0x28175957b0def97c 0x8a05d655ec37be5f 0xfcfff8fff3fff8ff 0xbf3ffe3ffcfffe3f

def z312 : W := mkw 0x0000000000000000 0x0000000000000000 0x3840c031f0000000 0x0e10300c7c000000

def z313 : W := mkw 0x00011044a0000000 0x0000441128000000 0x1003f801f0000000 0x0400fe007c000000

def z314 : W := mkw 0x4be517ede0000000 0x12f945fb78000000 0x2be007fff0000000 0x0af801fffc000000

def z315 : W := mkw 0x516cf33d75c58b15 0x145b3ccf5d7162c5 0x7f7cff3ffdc78f1e 0xdfdf3fcfff71e3c7

def z316 : W := mkw 0x040006ba0f680ec0 0x410001ae83da03b0 0x8c0007fe0ff80fe0 0xe30001ff83fe03f8

def z317 : W := mkw 0x20011846a0183068 0x08004611a8060c1a 0xb8e3f8fff23870e1 0x2e38fe3ffc8e1c38

def z318 : W := mkw 0x5a9fb5c5ea02d5b8 0x96a7ed717a80b56e 0xff9fffc1fe07ffff 0xffe7fff07f81ffff

def z319 : W := mkw 0x28055dd7b0dcbdfc 0x8a015775ec372f7f 0xfce3fffff3fc7ffd 0xff38fffffcff1fff

def z320 : W := mkw 0x0000401015c58b15 0x00001004057162c5 0x7c40c031fdc78f1e 0xdf10300c7f71e3c7

def z321 : W := mkw 0x5fffb7efea2804c0 0x57ffedfbfa8a0130 0xbbfffffff23800e0 0x2efffffffc8e0038

def z322 : W := mkw 0x96b268000fb76000 0x25ac9a0003edd800 0x04a338000ffff003 0x0128ce0003fffc00

def z323 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0xd803f8fff00478fd 0xb600fe3ffc011e3f

def z324 : W := mkw 0x2a931cc6aa1a74e8 0x8aa4c731aa869d3a 0x80a338ce023870e1 0x2028ce33808e1c38

def z325 : W := mkw 0x27e116febf681eec 0x49f845bfafda07bb 0xefe007fffff80ffc 0xfbf801fffffe03ff

def z326 : W := mkw 0x0a9fc5c1da87d5bd 0x82a7f17076a1f56f 0xff9fc7c1fe07ffff 0xffe7f1f07f81ffff

def z327 : W := mkw 0x7bffffedf094302c 0x1efffffb7c250c0b 0x7bfffffff004701d 0x1efffffffc011c07

def z328 : W := mkw 0x0bdfc7f1d5c58b15 0x02f7f1fc757162c5 0x7fdfc7f1fdc78f1e 0xdff7f1fc7f71e3c7

def z329 : W := mkw 0xffffffffffff786c 0x3fffffffffffde1b 0xfffffffffffff8ff 0xbffffffffffffe3f

def z330 : W := mkw 0x58133044a0000000 0x1604cc1128000000 0x0003380000000000 0x0000ce0000000000

def z331 : W := mkw 0x2000180620182040 0x0800060188060810 0x0020380e00380000 0x00080e03800e0000

def z332 : W := mkw 0x03e116eca0000000 0x00f845bb28000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z333 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0xcc0000fff3fc78fd 0xb300003ffcff1e3f

def z334 : W := mkw 0x5fffb7ffe5680a40 0x57ffedfff95a0290 0x3bfffffff1f80000 0x0efffffffc7e0000

def z335 : W := mkw 0x0000000000000000 0x0000000000000000 0x24e0000003f80000 0x0938000000fe0000

def z336 : W := mkw 0xd81ff945e0976000 0x3607fe517825d800 0x101ff801f007f003 0x0407fe007c01fc00

def z337 : W := mkw 0x03e006b805400a00 0x00f801ae01500280 0x2fe007fe0dc00f00 0xcbf801ff837003c0

def z338 : W := mkw 0x57e8b6be6f680ec0 0x55fa2daf9bda03b0 0xafe0fffe7ff80fe0 0xebf83fff9ffe03f8

def z339 : W := mkw 0x7ab33ccea0183068 0x1eaccf33a8060c1a 0x80a338ce023870e1 0x2028ce33808e1c38

def z340 : W := mkw 0x014cc32145858311 0x005330c8516160c4 0x375cc7000dc78702 0x4dd731c00371e1c0

def z341 : W := mkw 0x0813004080025028 0x8204c0102000940a 0x0003000000007001 0x0000c00000001c00

def z342 : W := mkw 0x0e9705d38f6adff8 0xc3a5c174e3dab7fe 0xff9f07c18fffffff 0xffe7c1f063ffffff

def z343 : W := mkw 0x97fae8101ff7eb15 0x25feba0407fdfac5 0x77fff8000fffff1f 0xddfffe0003ffffc7

def z344 : W := mkw 0x07e000000f200000 0x01f8000003c80000 0x030000000c000000 0x00c0000003000000

def z345 : W := mkw 0x0004411110c48914 0x0001104444312245 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z346 : W := mkw 0x07e006a80f200680 0x41f801aa03c801a0 0x2be007fe0c000700 0x4af801ff830001c0

def z347 : W := mkw 0x17faa6ba0f680ec0 0x45fea9ae83da03b0 0xbffffffe0ff80fe0 0xefffffff83fe03f8

def z348 : W := mkw 0x2a935cd6bade7cec 0x8aa4d735aeb79f3b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z349 : W := mkw 0x0bf707e980000000 0x02fdc1fa60000000 0x3bff07ff80000000 0x0effc1ffe0000000

def z350 : W := mkw 0x941ae8000fb76000 0x2506ba0003edd800 0x141ff8000ffff003 0x0507fe0003fffc00

def z351 : W := mkw 0x7bfffffffadefdfc 0x9efffffffeb7bf7f 0xffffffffffffffff 0xffffffffffffffff

def z352 : W := mkw 0x9568e80005b52000 0x255a3a00016d4800 0x34e3f80003fc7001 0x0d38fe0000ff1c00

def z353 : W := mkw 0x0000400010840004 0x0000100004210001 0x5000c001f004001c 0x140030007c010007

def z354 : W := mkw 0x1bffa5c180000000 0x06ffe97060000000 0x3bffffc180000000 0x0efffff060000000

def z355 : W := mkw 0x7bffb7fff048186c 0x1effedfffc12061b 0xfbfffffff00008fc 0xbefffffffc00023f

def z356 : W := mkw 0x029248000a966000 0x00a4920002a59800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z357 : W := mkw 0x20015056b0cc186c 0x08005415ac33061b 0xfc40c0fff1c408fc 0xbf10303ffc71023f

def z358 : W := mkw 0x0560000005200000 0x0158000001480000 0x0060000001f80000 0x00180000007e0000

def z359 : W := mkw 0x9568a00005210000 0x255a280001484000 0x0000000000000000 0x0000000000000000

def z360 : W := mkw 0x2000581630dc386c 0x080016058c370e1b 0xc460f83e73fc78fd 0xb1183e0f9cff1e3f

def z361 : W := mkw 0x080505c180000000 0x0201417060000000 0x080007c180000000 0x020001f060000000

def z362 : W := mkw 0x869248000fb76000 0x21a4920003edd800 0x379f00000ffff003 0x0de7c00003fffc00

def z363 : W := mkw 0x20015846a09c3068 0x08005611a8270c1a 0xb4e3f8ce03fc70e1 0x2d38fe3380ff1c38

def z364 : W := mkw 0x596db7ede0000000 0x165b6dfb78000000 0x0860fffff0000000 0x02183ffffc000000

def z365 : W := mkw 0x0000000000000000 0x0000000000000000 0x2f0007000c000f00 0xcbc001c0030003c0

def z366 : W := mkw 0x028004800a000480 0x00a0012002800120 0x808000c0020000e0 0x2020003000800038

def z367 : W := mkw 0x20015854b0d4382c 0x080056152c350e0b 0x7c43f831f1c4781d 0x9f10fe0c7c711e07

def z368 : W := mkw 0xdffffffdfff7eb15 0x37ffffff7ffdfac5 0x7fffffffffffff1f 0xdfffffffffffffc7

def z369 : W := mkw 0x240048121ffc3eec 0x4900120487ff0fbb 0xc40000000ffc7ffd 0xf100000003ff1fff

def z370 : W := mkw 0x0000400000840000 0x0000100000210000 0x3440c00001c40000 0x0d10300000710000

def z371 : W := mkw 0x014cc33355cd8b55 0x005330ccd57362d5 0xfffcc7ffffff8ffe 0xffff31ffffffe3ff

def z372 : W := mkw 0x2a974dd39adefdfc 0x8aa5d374e6b7bf7f 0xff9f07c18fffffff 0xffe7c1f063ffffff

def z373 : W := mkw 0xdeb33cccaa326000 0x37accf332a8c9800 0x00a338ce02387001 0x0028ce33808e1c00

def z374 : W := mkw 0x014c833155418b15 0x005320cc555062c5 0x4b1c0731fc038f1e 0xd2c701cc7f00e3c7

def z375 : W := mkw 0x03e006ba00480ec0 0x40f801ae801203b0 0xabe007fe00000fe0 0xeaf801ff800003f8

def z376 : W := mkw 0x000040101fc7dfbd 0x8000100407f1f7ef 0xc40000000fc7ffff 0xf100000003f1ffff

def z377 : W := mkw 0x0001004080001028 0x000040102000040a 0x808300c0020070e1 0x2020c03000801c38

def z378 : W := mkw 0x000cc11150c58915 0x0003304454316245 0x7c5cc031f1c7881e 0x9f17300c7c71e207

def z379 : W := mkw 0x27eddffffffdbffd 0x49fb77ffffff6fff 0xffffffffffffffff 0xffffffffffffffff

def z380 : W := mkw 0x0000400010858115 0x0000100004216045 0x400000000007801e 0x100000000001e007

def z381 : W := mkw 0x0148800005010000 0x0052200001404000 0x031c00000c038002 0x00c700000300e000

def z382 : W := mkw 0x056cc33b55ed8b55 0x415b30ced57b62d5 0x7f7cc73ffdff8f1e 0xdfdf31cfff7fe3c7

def z383 : W := mkw 0x00011056a0480840 0x00004415a8120210 0xbce3f8fff3f808e0 0xaf38fe3ffcfe0238

def z384 : W := mkw 0x07e106fa8f681ee8 0x41f841bea3da07ba 0xffe307ff8ffc7ffd 0xfff8c1ffe3ff1fff

def z385 : W := mkw 0x0000001010408b15 0x00000004041022c5 0x4000000000000f1c 0xd0000000000003c7

def z386 : W := mkw 0x20011044b000102c 0x080044112c00040b 0x40000001f000001c 0x100000007c000007

def z387 : W := mkw 0x07ecc3315fe58b15 0x01fb30cc57f962c5 0x7ffcc731ffff8f1e 0xdfff31cc7fffe3c7

def z388 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0xf4e3f80003fc78fd 0xbd38fe0000ff1e3f

def z389 : W := mkw 0x9568ea3055f52a05 0x255a3a8c157d4a81 0x0060f83071f80000 0x00183e0c1c7e0000

def z390 : W := mkw 0x0000048000000480 0x0000012000000120 0x880007c000000fe0 0xe20001f0000003f8

def z391 : W := mkw 0x0bde87a14f03c791 0x82f7a1e853c0f1e4 0x031c07000c038702 0x40c701c00300e1c0

def z392 : W := mkw 0x07e0023a0f680a40 0x41f8008e83da0290 0x27e0003e0ff80000 0x09f8000f83fe0000

def z393 : W := mkw 0x915ae80005976000 0x2456ba000165d800 0x375ff8000dc7f003 0x0dd7fe000371fc00

def z394 : W := mkw 0x5bfff7fdf0c40804 0x16fffdff7c310201 0x7ffffffff1c4081c 0x9ffffffffc710207

def z395 : W := mkw 0x0a9304c08a02d5b8 0x82a4c1302280b56e 0xc48300c00e07ffff 0xf120c0300381ffff

def z396 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x471c07000dc78f1e 0xd1c701c00371e3c7

def z397 : W := mkw 0x06a0049a0f680ec0 0x41a8012683da03b0 0x84a000ce0ff80fe0 0xe128003383fe03f8

def z398 : W := mkw 0x0805014180009138 0x820140506000244e 0x400000018000001c 0x1000000060000007

def z399 : W := mkw 0x0160022800000000 0x0058008a00000000 0x0060003e00000000 0x0018000f80000000

def z400 : W := mkw 0x5ffea7bb4f680ec0 0x57ffa9eed3da03b0 0xaffc07fe0ff80fe0 0xebff01ff83fe03f8

def z401 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0xc860f8fff1f808fc 0xb2183e3ffc7e023f

def z402 : W := mkw 0x02a0048800000000 0x00a8012200000000 0x00a000ce00000000 0x0028003380000000

def z403 : W := mkw 0x0a9304c08a0254a8 0x82a4c1302280952a 0xb79f00c00e07f0e3 0x2de7c0300381fc38

def z404 : W := mkw 0x97faa0000f234000 0x25fea80003c8d000 0x27fc00000ffb8002 0x09ff000003fee000

def z405 : W := mkw 0x2000080200183068 0x0800020080060c1a 0x80000000023870e1 0x20000000008e1c38

def z406 : W := mkw 0x0140023205480a40 0x0050008c81520290 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z407 : W := mkw 0x0001005280481868 0x00004014a012061a 0xfce300ff83fc78fd 0xbf38c03fe0ff1e3f

def z408 : W := mkw 0x21415a76b5dc3a6c 0x0850569dad770e9b 0xffe3fffffffc7ffd 0xfff8ffffffff1fff

def z409 : W := mkw 0x2000580430942004 0x080016010c250801 0x0000f80070000000 0x00003e001c000000

def z410 : W := mkw 0x081601010002c110 0x820580404000b044 0x001c000000038002 0x000700000000e000

def z411 : W := mkw 0x5bffa7e9ca02d5b8 0x96ffe9fa7280b56e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z412 : W := mkw 0x8e974dc18fb7f5b8 0xa3a5d37063edfd6e 0xff9f07c18fffffff 0xffe7c1f063ffffff

def z413 : W := mkw 0x0bdfc5c18f87d5b8 0x82f7f17063e1f56e 0xffdfc7c18fc7ffff 0xfff7f1f063f1ffff

def z414 : W := mkw 0x2a975dc5ba96f5bc 0x8aa5d7716ea5bd6f 0xff9fffc1fe07ffff 0xffe7fff07f81ffff

def z415 : W := mkw 0x5ab334ccaa0254a8 0x96accd332a80952a 0x80a338ce020070e1 0x2028ce3380801c38

def z416 : W := mkw 0x4000122c60000000 0x1000048b18000000 0x0000003e70000000 0x0000000f9c000000

def z417 : W := mkw 0x840008000a326000 0x21000200028c9800 0x0000000002387001 0x00000000008e1c00

def z418 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0x870007000ff80fe0 0xe1c001c003fe03f8

def z419 : W := mkw 0x00015054b0c40804 0x000054152c310201 0x7ce3f8fff1c4081c 0x9f38fe3ffc710207

def z420 : W := mkw 0x081701418002d138 0x8205c0506000b44e 0xfc9f00c18207f8ff 0xbf27c0306081fe3f

def z421 : W := mkw 0x25615a7eb5fc3a6c 0x4958569fad7f0e9b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z422 : W := mkw 0xb01bf844b097702c 0x2c06fe112c25dc0b 0x501ff801f007f01f 0x1407fe007c01fc07

def z423 : W := mkw 0x97feeb214fb76000 0x25ffbac853edd800 0x3fffff31fffff003 0x0fffffcc7ffffc00

def z424 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0xd403f801f3fc78fd 0xb500fe007cff1e3f

def z425 : W := mkw 0x20011056b048186c 0x08004415ac12061b 0xfc8300fff20478fd 0xbf20c03ffc811e3f

def z426 : W := mkw 0xdffeefa94fb76000 0x37ffbbea53edd800 0x37ffff000ffff003 0x0dffffc003fffc00

def z427 : W := mkw 0x13fbb044a0000000 0x04feec1128000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z428 : W := mkw 0x07e046ba1fec0ec4 0x41f811ae87fb03b1 0xffe0c7fffffc0ffc 0xfff831ffffff03ff

def z429 : W := mkw 0x5ff336feaf680ec0 0x57fccdbfabda03b0 0xafe33ffe0ff80fe0 0xebf8cfff83fe03f8

def z430 : W := mkw 0x20015844b094302c 0x080056112c250c0b 0x78e3f8fff004701d 0x1e38fe3ffc011c07

def z431 : W := mkw 0x13fae80000942000 0x04feba0000250800 0x37fff80003fc7001 0x0dfffe0000ff1c00

def z432 : W := mkw 0x840048000fb76000 0x2100120003edd800 0x34e3f8000ffff003 0x0d38fe0003fffc00

def z433 : W := mkw 0x5bf336eca0000000 0x16fccdbb28000000 0x2be33ffe00000000 0x0af8cfff80000000

def z434 : W := mkw 0x0008c00050850005 0x0002300014214001 0x0000c00070000000 0x000030001c000000

def z435 : W := mkw 0x5ab2248800000000 0x16ac892200000000 0x0000000000000000 0x0000000000000000

def z436 : W := mkw 0x20051377f0489b7d 0x080144ddfc1226df 0xc80007fff0000ffc 0xf20001fffc0003ff

def z437 : W := mkw 0x0000000000000000 0x0000000000000000 0x30e3f80000000000 0x0c38fe0000000000

def z438 : W := mkw 0x97faa0000f234000 0x25fea80003c8d000 0x33fff8000c038002 0x0cfffe000300e000

def z439 : W := mkw 0x07e006aa0a2804c0 0x41f801aa828a0130 0xabe007fe023800e0 0x2af801ff808e0038

def z440 : W := mkw 0x97f22eba0f7a6ec0 0x65fc8bae83de9bb0 0xafe33ffe0ff87fe1 0xebf8cfff83fe1ff8

def z441 : W := mkw 0x03dac0000f874000 0x00f6b00003e1d000 0x37dfc0000fc7f003 0x0df7f00003f1fc00

def z442 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xc88307c182007ffd 0xf220c1f060801fff

def z443 : W := mkw 0xbffffdd7bffffdfc 0xafffff75efffff7f 0xffffffffffffffff 0xffffffffffffffff

def z444 : W := mkw 0xb7faf8163fff6844 0x2dfebe058fffda11 0x37fff83e7ffff003 0x0dfffe0f9ffffc00

def z445 : W := mkw 0x840000000f234000 0x2100000003c8d000 0x000000000c038002 0x000000000300e000

def z446 : W := mkw 0x87e04eba0fff6ec0 0x61f813ae83ffdbb0 0xafe007fe0fffffe3 0xebf801ff83fffff8

def z447 : W := mkw 0x07e006b80f600e80 0x41f801ae03d803a0 0x2f4007300dc00f00 0xcbd001cc037003c0

def z448 : W := mkw 0x0140023005400a00 0x0050008c01500280 0x0040003001c00000 0x0010000c00700000

def z449 : W := mkw 0x200dd957f0ddb97d 0x08037655fc376e5f 0xfcfff8fff3fff8ff 0xbf3ffe3ffcfffe3f

def z450 : W := mkw 0x5bfff7fdffc7dfbd 0x96fffdff7ff1f7ef 0xffffffffffc7ffff 0xfffffffffff1ffff

def z451 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0x839f07c00e03f7e3 0x60e7c1f00380fdf8

def z452 : W := mkw 0x5ffff7ffffed8fd5 0x57fffdfffffb63f5 0xffffffffffff8ffe 0xffffffffffffe3ff

def z453 : W := mkw 0x0a9715c5a0000000 0x02a5c57168000000 0x3bfffffff0000000 0x0efffffffc000000

def z454 : W := mkw 0x5008b00460000000 0x14022c0118000000 0x0000f80070000000 0x00003e001c000000

def z455 : W := mkw 0x0a9705c18a02c590 0x82a5c1706280b164 0x3b9f07c18c038702 0x4ee7c1f06300e1c0

def z456 : W := mkw 0x0a9705c18a024000 0x02a5c17062809000 0x3f9f07c18e07f003 0x0fe7c1f06381fc00

def z457 : W := mkw 0x915eeb3155d7eb15 0x2457bacc5575fac5 0x7f5fff31fdc7ff1f 0xdfd7ffcc7f71ffc7

def z458 : W := mkw 0x0a9605810a02c590 0x82a581604280b164 0x7f1c07018c078f1e 0xdfc701c06301e3c7

def z459 : W := mkw 0x581ea10140000000 0x1607a84050000000 0x001c000000000000 0x0007000000000000

def z460 : W := mkw 0x200116feb0481eec 0x480045bfac1207bb 0xc80007fff0000ffc 0xf20001fffc0003ff

def z461 : W := mkw 0x901ae80000976000 0x2406ba000025d800 0x34fff80003fff003 0x0d3ffe0000fffc00

def z462 : W := mkw 0x081705c18002d5b8 0x8205c1706000b56e 0xd81f07c18007ffff 0xf607c1f06001ffff

def z463 : W := mkw 0x000006ba00480ec0 0x400001ae801203b0 0xace007fe03f80fe0 0xeb3801ff80fe03f8

def z464 : W := mkw 0x96b268000ab66000 0x25ac9a0002ad9800 0x34e3f80003fc7001 0x0d38fe0000ff1c00

def z465 : W := mkw 0x0ff607a90f22c790 0xc3fd81ea43c8b1e4 0x031c07000c038702 0x40c701c00300e1c0

def z466 : W := mkw 0x97e8eeba0ffd2ec0 0x65fa3bae83ff4bb0 0xafe0fffe0ff80fe0 0xebf83fff83fe03f8

def z467 : W := mkw 0x9420280000302000 0x25080a00000c0800 0x0020380000380000 0x00080e00000e0000

def z468 : W := mkw 0x5abfb5cde0000000 0x16afed7378000000 0x10bff8cff0000000 0x042ffe33fc000000

def z469 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x03bf3fce00000000 0x00efcff380000000

def z470 : W := mkw 0x0292000000000000 0x00a4800000000000 0x339f000000000000 0x0ce7c00000000000

def z471 : W := mkw 0x901aa00000034000 0x2406a8000000d000 0x001c000000038002 0x000700000000e000

def z472 : W := mkw 0x0a9705c18002d138 0x82a5c1706000b44e 0x7b9f07c18007f01f 0x1ee7c1f06001fc07

def z473 : W := mkw 0x2000581630dc2844 0x080016058c370a11 0x7c60f83ff1fc081c 0x9f183e0ffc7f0207

def z474 : W := mkw 0x96b220000a224000 0x25ac880002889000 0x0000000000000000 0x0000000000000000

def z475 : W := mkw 0x094dc7f1d5c59fbd 0x825371fc757167ef 0xff5cc7f1fdc78ffe 0xffd731fc7f71e3ff

def z476 : W := mkw 0x03e006ba00480840 0x00f801ae80120210 0xafe007fe03f808e0 0xabf801ff80fe0238

def z477 : W := mkw 0x5bfff7fdf5c50a05 0x16fffdff7d714281 0x3bfffffff1c00000 0x0efffffffc700000

def z478 : W := mkw 0x20011856b058386c 0x08004615ac160e1b 0xc8a338fff23878fd 0xb228ce3ffc8e1e3f

def z479 : W := mkw 0x7ab37cdeb0dc386c 0x1eacdf37ac370e1b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z480 : W := mkw 0x081701418a02d5b8 0x8205c0506280b56e 0xd41f00018e07ffff 0xf507c0006381ffff

def z481 : W := mkw 0x97faea300ff76a00 0x25feba8c03fdda80 0x3fffff300fffff03 0xcfffffcc03ffffc0

def z482 : W := mkw 0x5bfff7edf0858115 0x16fffdfb7c216045 0x7bfffffff007801e 0x1efffffffc01e007

def z483 : W := mkw 0x0004032140008311 0x000100c8500020c4 0x0000070000000700 0x400001c0000001c0

def z484 : W := mkw 0x080104c0800014a8 0x820041302000052a 0x800000c0000000e0 0x2000003000000038

def z485 : W := mkw 0x0148c23005c50a00 0x0052308c01714280 0x3f5cc7300dc78f02 0xcfd731cc0371e3c0

def z486 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x037cf8000dfb8002 0x00df3e00037ee000

def z487 : W := mkw 0x040000120f680ec0 0x4100000483da03b0 0xace000fe0ff80fe0 0xeb38003f83fe03f8

def z488 : W := mkw 0x07ec87bb4f680ec0 0x41fb21eed3da03b0 0xbffcc7fffff80fe0 0xefff31fffffe03f8

def z489 : W := mkw 0x9fffedc18fb76000 0x27fffb7063edd800 0x3fffffc18ffff003 0x0ffffff063fffc00

def z490 : W := mkw 0x20015846b09c306c 0x08005611ac270c1b 0xd0a3f8cff23c70fd 0x3428fe33fc8f1c3f

def z491 : W := mkw 0x5bffb7edea0254a8 0x96ffedfb7a80952a 0xbbfffffff20070e1 0x2efffffffc801c38

def z492 : W := mkw 0x5ab735cdaa02d5b8 0x96adcd736a80b56e 0xffbf3fcf8e07ffff 0xffefcff3e381ffff

def z493 : W := mkw 0x0a9701418a02d138 0x82a5c0506280b44e 0x779f00018e07f01f 0x1de7c0006381fc07

def z494 : W := mkw 0x0148822040000000 0x0052208810000000 0x0040c03070000000 0x0010300c1c000000

def z495 : W := mkw 0x081fc141d087d13d 0x8207f0507421f44f 0x501fc001f007f01f 0x1407f0007c01fc07

def z496 : W := mkw 0x07e048000fb42000 0x01f8120003ed0800 0x37e3f8000ffc7001 0x0df8fe0003ff1c00

def z497 : W := mkw 0x2149d856b5dd386c 0x08527615ad774e1b 0xfffff8fffffff8ff 0xbffffe3ffffffe3f

def z498 : W := mkw 0x2000481210dc2844 0x0800120484370a11 0x0000000001f80000 0x00000000007e0000

def z499 : W := mkw 0x9ffbecc08fb774a8 0xa7fefb3023eddd2a 0xb7fff8c00ffff0e3 0x2dfffe3003fffc38

def z500 : W := mkw 0x0400001205680a40 0x41000004815a0290 0x0000000001f80000 0x00000000007e0000

def z501 : W := mkw 0x20011056b048186c 0x08004415ac12061b 0xf8e3f8fff00008fc 0xbe38fe3ffc00023f

def z502 : W := mkw 0x0000048a000804c0 0x4000012280020130 0x800000ce000000e0 0x2000003380000038

def z503 : W := mkw 0x07e116feaf680ec0 0x41f845bfabda03b0 0xbfe3fffffff80fe0 0xeff8fffffffe03f8

def z504 : W := mkw 0x480517fdf0408b15 0x120145ff7c1022c5 0x480007fff0000f1c 0xd20001fffc0003c7

def z505 : W := mkw 0x000006a800000680 0x400001aa000001a0 0x0000070000000700 0x400001c0000001c0

def z506 : W := mkw 0x0004010150008115 0x0001004054002045 0x40000001f000001c 0x100000007c000007

def z507 : W := mkw 0x0001405090c4182c 0x000050142431060b 0xfcc3c0f1f3c478fd 0xbf30f03c7cf11e3f

def z508 : W := mkw 0x029200000a024000 0x00a4800002809000 0x0083000002007001 0x0020c00000801c00

def z509 : W := mkw 0x5bffb7ede002d138 0x96ffedfb7800b44e 0x7bfffffff007f01f 0x1efffffffc01fc07

def z510 : W := mkw 0x054cc3335fed8fd5 0x415330ccd7fb63f5 0xff5cc731ffff8ffe 0xffd731cc7fffe3ff

def z511 : W := mkw 0x20011056b048186c 0x08004415ac12061b 0xece000fff3f808fc 0xbb38003ffcfe023f

def z512 : W := mkw 0x516cb32d60000000 0x145b2ccb58000000 0x3b7cff3ff0000000 0x0edf3fcffc000000

def z513 : W := mkw 0xb7fbf846afbf7068 0x2dfefe11abefdc1a 0xb7fff8ce0ffff0e3 0x2dfffe3383fffc38

def z514 : W := mkw 0x24015856bffc3eec 0x49005615afff0fbb 0xfce3f8fffffc7ffd 0xff38fe3fffff1fff

def z515 : W := mkw 0x0148c01015c50804 0x0052300405714201 0x7f5cc031fdc7881e 0x9fd7300c7f71e207

def z516 : W := mkw 0x06a004880a200480 0x41a8012202880120 0x0000000000000000 0x0000000000000000

def z517 : W := mkw 0x0001004080001028 0x000040102000040a 0x500300018004701d 0x1400c00060011c07

def z518 : W := mkw 0x581fb145e002d138 0x9607ec517800b44e 0x501ff801f007f01f 0x1407fe007c01fc07

def z519 : W := mkw 0x9568e8000fb76000 0x255a3a0003edd800 0x0460f8000ffff003 0x01183e0003fffc00

def z520 : W := mkw 0x200048001094302c 0x0800120004250c0b 0x400000000004701d 0x1000000000011c07

def z521 : W := mkw 0x20011856a0583868 0x08004615a8160e1a 0xace338fe03f878e1 0xab38ce3f80fe1e38

def z522 : W := mkw 0x595ff375f5c58b15 0x1657fcdd7d7162c5 0x7f5fff31fdc78f1e 0xdfd7ffcc7f71e3c7

def z523 : W := mkw 0x0a974dc18a96f5b8 0x82a5d37062a5bd6e 0xffffffc18fffffff 0xfffffff063ffffff

def z524 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x0b1c07fff0000000 0x02c701fffc000000

def z525 : W := mkw 0x5bffb7fdf0408b15 0x16ffedff7c1022c5 0x7bfffffff0000f1c 0xdefffffffc0003c7

def z526 : W := mkw 0x07e006a80f200680 0x41f801aa03c801a0 0xaf8007c00e000fe0 0xebe001f0038003f8

def z527 : W := mkw 0x0000480000942000 0x0000120000250800 0x0400000003fc7001 0x0100000000ff1c00

def z528 : W := mkw 0x000cc10150858115 0x0003304054216045 0x7f1cc701fc078f1e 0xdfc731c07f01e3c7

def z529 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0x531f07018c07f71f 0x54c7c1c06301fdc7

def z530 : W := mkw 0x028000000a000000 0x00a0000002800000 0x278000000e000000 0x09e0000003800000

def z531 : W := mkw 0x07e006a80f200680 0x41f801aa03c801a0 0x27e007000ff80700 0x49f801c003fe01c0

def z532 : W := mkw 0x0bdec7b15fc7cf95 0x82f7b1ec57f1f3e5 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z533 : W := mkw 0x20015844b094302c 0x080056112c250c0b 0x74e3f801f3fc701d 0x1d38fe007cff1c07

def z534 : W := mkw 0x5169b26ce0000000 0x145a6c9b38000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z535 : W := mkw 0x028104c08a0014a8 0x00a041302280052a 0xff8307c18e047ffd 0xffe0c1f063811fff

def z536 : W := mkw 0x20015efeb0dc3eec 0x480057bfac370fbb 0xfce3fffff3fc7ffd 0xff38fffffcff1fff

def z537 : W := mkw 0x0a8505c18a0095b8 0x82a141706280256e 0xef8007c18e000ffc 0xfbe001f0638003ff

def z538 : W := mkw 0x000000000a024000 0x0000000002809000 0x040000000e07f003 0x010000000381fc00

def z539 : W := mkw 0x000000000002d138 0x800000000000b44e 0x400000000007f01f 0x100000000001fc07

def z540 : W := mkw 0x9ffeed810fb7e590 0xa7ffbb6043edf964 0x37ffff000ffff703 0x4dffffc003fffdc0

def z541 : W := mkw 0x000006a800000000 0x000001aa00000000 0x080007fe00000000 0x020001ff80000000

def z542 : W := mkw 0x97faa8000a326000 0x25feaa00028c9800 0x33fff80002387001 0x0cfffe00008e1c00

def z543 : W := mkw 0x840048101ff7eb15 0x2100120407fdfac5 0x440000000fffff1f 0xd100000003ffffc7

def z544 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0x5063f83ff1fc701d 0x1418fe0ffc7f1c07

def z545 : W := mkw 0x0a9605810a02c590 0x82a581604280b164 0xaf9c07c00e038fe2 0xebe701f00380e3f8

def z546 : W := mkw 0x97faeea80fb76000 0x25febbaa03edd800 0x3ffffffe0ffff003 0x0fffffff83fffc00

def z547 : W := mkw 0x27e15856bffc386c 0x09f85615afff0e1b 0xffe3f8fffffc78fd 0xbff8fe3fffff1e3f

def z548 : W := mkw 0x080505c1800095b8 0x820141706000256e 0xff1c07c18c078ffe 0xffc701f06301e3ff

def z549 : W := mkw 0x0012000000024000 0x0004800000009000 0x101f00000007f003 0x0407c0000001fc00

def z550 : W := mkw 0x480517ffe0480ec0 0x520145fff81203b0 0x880007fff0000fe0 0xe20001fffc0003f8

def z551 : W := mkw 0x000000000a02c590 0x800000000280b164 0x000000000c038702 0x400000000300e1c0

def z552 : W := mkw 0x97fae8101ff76804 0x25feba0407fdda01 0x7ffff831fffff81f 0x9ffffe0c7ffffe07

def z553 : W := mkw 0x0ff306fa8f6a5ee8 0xc3fcc1bea3da97ba 0xafe307fe0ff87fe1 0xebf8c1ff83fe1ff8

def z554 : W := mkw 0x0144033105408b10 0x005100cc415022c4 0x7f5c07318dc78f1e 0xdfd701cc6371e3c7

def z555 : W := mkw 0x5bfea7a940000000 0x16ffa9ea50000000 0x2bfc07fe00000000 0x0aff01ff80000000

def z556 : W := mkw 0x2a971dc7aa1af5f8 0x8aa5c771ea86bd7e 0xffbf3fcf8e3fffff 0xffefcff3e38fffff

def z557 : W := mkw 0x5168f23c75c50a05 0x145a3c8f1d714281 0x0060f83e71c00000 0x00183e0f9c700000

def z558 : W := mkw 0x0001004080001028 0x000040102000040a 0xc80000c1800008fc 0xb20000306000023f

def z559 : W := mkw 0x028004920a480cc0 0x00a0012482920330 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z560 : W := mkw 0x0a9204800a024480 0x82a4812002809120 0x0000000000000000 0x0000000000000000

def z561 : W := mkw 0x7bffbfefe0183068 0x1effeffbf8060c1a 0xbbfffffff23870e1 0x2efffffffc8e1c38

def z562 : W := mkw 0x0a9304c08a0254a8 0x82a4c1302280952a 0xfc8300c1820478fd 0xbf20c03060811e3f

def z563 : W := mkw 0x0560022805200200 0x4158008a01480080 0x0000000000000000 0x0000000000000000

def z564 : W := mkw 0x23e15efeb0dc386c 0x08f857bfac370e1b 0xffe3fffff3fc78fd 0xbff8fffffcff1e3f

def z565 : W := mkw 0x07e006a80f200000 0x01f801aa03c80000 0x2fe007fe0ff80000 0x0bf801ff83fe0000

def z566 : W := mkw 0x000407bb50488fd5 0x400101eed41223f5 0xc80007fff0000ffc 0xf20001fffc0003ff

def z567 : W := mkw 0x5ab735cda0000000 0x16adcd7368000000 0x3bbf3fcf80000000 0x0eefcff3e0000000

def z568 : W := mkw 0x029601010a02c110 0x00a580404280b044 0x7f9f07018e07ff1f 0xdfe7c1c06381ffc7

def z569 : W := mkw 0x53fab22c60000000 0x14feac8b18000000 0x33fff83e70000000 0x0cfffe0f9c000000

def z570 : W := mkw 0x0148c23055c50a05 0x0052308c15714281 0x375cc0307dc78002 0x0dd7300c1f71e000

def z571 : W := mkw 0x0ff607bb0f6acfd0 0xc3fd81eec3dab3f4 0xaffc07fe0ffb8fe2 0xebff01ff83fee3f8

def z572 : W := mkw 0x97faa8000f336000 0x25feaa0003ccd800 0x03bf38000e3bf003 0x00efce00038efc00

def z573 : W := mkw 0x9568e80005b52000 0x255a3a00016d4800 0x377cf8000dff8002 0x0ddf3e00037fe000

def z574 : W := mkw 0x0000000000001028 0x000000000000040a 0xc4000000020478fd 0xb100000000811e3f

def z575 : W := mkw 0x0000080000102000 0x0000020000040800 0x00a3380002387001 0x0028ce00008e1c00

def z576 : W := mkw 0x200000121048186c 0x080000048412061b 0xc0000000000008fc 0xb00000000000023f

def z577 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0x8b0007fe0c000fe0 0xe2c001ff830003f8

def z578 : W := mkw 0x214ddb77f0dc386c 0x085376ddfc370e1b 0xfffffffff3fc78fd 0xbffffffffcff1e3f

def z579 : W := mkw 0x0a9707f1da42dfbd 0x82a5c1fc7690b7ef 0xff9f07f1fe07ffff 0xffe7c1fc7f81ffff

def z580 : W := mkw 0x0000001200480ec0 0x40000004801203b0 0x8000000000000fe0 0xe0000000000003f8

def z581 : W := mkw 0xdfffbfedea326000 0x37ffeffb7a8c9800 0x3bfffffff2387001 0x0efffffffc8e1c00

def z582 : W := mkw 0x000000000a000480 0x0000000002800120 0x840000000e000fe0 0xe1000000038003f8

def z583 : W := mkw 0x97fee3315fe7cb15 0x25ffb8cc57f9f2c5 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z584 : W := mkw 0x9fffe9418fb7f138 0xa7fffa5063edfc4e 0x77fff8018ffff01f 0x1dfffe0063fffc07

def z585 : W := mkw 0x00000000000095b8 0x800000000000256e 0xc000000000000ffc 0xf0000000000003ff

def z586 : W := mkw 0x028405810a008590 0x00a1016042802164 0xff9c07c18e078ffe 0xffe701f06381e3ff

def z587 : W := mkw 0x5ab737ede0000000 0x16adcdfb78000000 0x08a33ffff0000000 0x0228cffffc000000

def z588 : W := mkw 0x03e006a80a000480 0x00f801aa02800120 0xafe007fe0e000fe0 0xebf801ff838003f8

def z589 : W := mkw 0x7168fa3e70dc2844 0x1c5a3e8f9c370a11 0x0060f83e71f80000 0x00183e0f9c7e0000

def z590 : W := mkw 0x854ccb315ff7eb15 0x215332cc57fdfac5 0x7f5cc731ffffff1f 0xdfd731cc7fffffc7

def z591 : W := mkw 0x27e05ebe3ffc2ec4 0x49f817af8fff0bb1 0xafe0fffe7ff80fe0 0xebf83fff9ffe03f8

def z592 : W := mkw 0x781ff945f094302c 0x1e07fe517c250c0b 0x501ff801f004701d 0x1407fe007c011c07

def z593 : W := mkw 0x581ff145f0858115 0x1607fc517c216045 0x501ff801f007801e 0x1407fe007c01e007

def z594 : W := mkw 0x014cc32145850000 0x005330c851614000 0x3f5cc731fdc78002 0x0fd731cc7f71e000

def z595 : W := mkw 0x07e046ba1fed8fd5 0x41f811ae87fb63f5 0xefe007fe0fff8ffe 0xfbf801ff83ffe3ff

def z596 : W := mkw 0x014c833145400a00 0x005320cc51500280 0x3f5cc731fdc00f00 0xcfd731cc7f7003c0

def z597 : W := mkw 0x5bffffede0942000 0x16fffffb78250800 0x3ffffffff3fc7001 0x0ffffffffcff1c00

def z598 : W := mkw 0x0004433150c48b15 0x000110cc543122c5 0x7c40c731f1c40f1c 0xdf1031cc7c7103c7

def z599 : W := mkw 0x0140022005000200 0x0050008801400080 0x030007000c000700 0x40c001c0030001c0

def z600 : W := mkw 0x07ecc7b95fe58f95 0x41fb31ee57f963e5 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z601 : W := mkw 0x13faa6a800000000 0x04fea9aa00000000 0x3bfffffe00000000 0x0effffff80000000

def z602 : W := mkw 0x956ceb3155f5ab15 0x255b3acc557d6ac5 0x7f7cff31fdff8f1e 0xdfdf3fcc7f7fe3c7

def z603 : W := mkw 0x0a9705c18a0254a8 0x82a5c1706280952a 0xbb9f07c1820070e1 0x2ee7c1f060801c38

def z604 : W := mkw 0x07e8c6ba0fed0ec0 0x41fa31ae83fb43b0 0xbffcc7fe0fff8fe2 0xefff31ff83ffe3f8

def z605 : W := mkw 0x07e002300f600a00 0x01f8008c03d80280 0x2fe007300ff80f00 0xcbf801cc03fe03c0

def z606 : W := mkw 0x97fea3214f23c311 0x25ffa8c853c8f0c4 0x031c07000c038702 0x40c701c00300e1c0

def z607 : W := mkw 0x929ae8000a976000 0x24a6ba0002a5d800 0x379ff8000e07f003 0x0de7fe000381fc00

def z608 : W := mkw 0x0001484080943028 0x0000521020250c0a 0xfce3f8c183fc78fd 0xbf38fe3060ff1e3f

def z609 : W := mkw 0x07e407bb0f688fd0 0x41f901eec3da23f4 0xfffc07ff8fff8ffe 0xffff01ffe3ffe3ff

def z610 : W := mkw 0x200dd945f095b13d 0x080376517c256c4f 0x501ff801f007f01f 0x1407fe007c01fc07

def z611 : W := mkw 0x97fbe8408fb77028 0x25fefa1023eddc0a 0xfffff8c18ffff8ff 0xbffffe3063fffe3f

def z612 : W := mkw 0x0a9304c080000000 0x02a4c13020000000 0x008300c000000000 0x0020c03000000000

def z613 : W := mkw 0x13fea32140000000 0x04ffa8c850000000 0x3bffff31f0000000 0x0effffcc7c000000

def z614 : W := mkw 0x5bfee7b955c58b15 0x16ffb9ee557162c5 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z615 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x505cc031f1c7801e 0x1417300c7c71e007

def z616 : W := mkw 0x0000001200480840 0x0000000480120210 0x880000fe000008e0 0xa200003f80000238

def z617 : W := mkw 0x0000023000400a00 0x0000008c00100280 0x0800073000000f00 0xc20001cc000003c0

def z618 : W := mkw 0x5bffb7ffe0480840 0x16ffedfff8120210 0xbffffffff3f808e0 0xaffffffffcfe0238

def z619 : W := mkw 0x595fb365e0000000 0x1657ecd978000000 0x3b5fff31f0000000 0x0ed7ffcc7c000000

def z620 : W := mkw 0x5bfff7ede5850000 0x16fffdfb79614000 0x3ffffffffdc78002 0x0fffffffff71e000

def z621 : W := mkw 0x07f200000f224000 0x01fc800003c89000 0x37ff00000ffff003 0x0dffc00003fffc00

def z622 : W := mkw 0x0a9705d38a4addf8 0x82a5c174e292b77e 0xffff07ff8fffffff 0xffffc1ffe3ffffff

def z623 : W := mkw 0x07ec87a94f218791 0x41fb21ea53c861e4 0x031c07000c038702 0x40c701c00300e1c0

def z624 : W := mkw 0x0004010100008110 0x0001004040002044 0x501c00018007801e 0x140700006001e007

def z625 : W := mkw 0x0148c00005850000 0x0052300001614000 0x0040c00001c00000 0x0010300000700000

def z626 : W := mkw 0x07e8c6ba5fed0ec5 0x41fa31ae97fb43b1 0xafe0c7fe7ff80fe0 0xebf831ff9ffe03f8

def z627 : W := mkw 0x03e006a800000000 0x00f801aa00000000 0x0300070000000000 0x00c001c000000000

def z628 : W := mkw 0x014c833145418b11 0x005320cc515062c4 0x2f5c07300dc38f02 0xcbd701cc0370e3c0

def z629 : W := mkw 0x494dd7fdf5c58b15 0x125375ff7d7162c5 0x7f5cc7fffdc78f1e 0xdfd731ffff71e3c7

def z630 : W := mkw 0x07e407bb5f688fd5 0x41f901eed7da23f5 0xefe007fffff80ffc 0xfbf801fffffe03ff

def z631 : W := mkw 0x214cdb3775ddab55 0x085336cddd776ad5 0x7f7cff3ffdff8f1e 0xdfdf3fcfff7fe3c7

def z632 : W := mkw 0x0148822045010201 0x0052208811404080 0x0000000000000000 0x0000000000000000

def z633 : W := mkw 0x0bf707e98a02d5b8 0x82fdc1fa6280b56e 0xffff07ff8e07ffff 0xffffc1ffe381ffff

def z634 : W := mkw 0x22935856bade786c 0x08a4d615aeb79e1b 0xfffff8fffffff8ff 0xbffffe3ffffffe3f

def z635 : W := mkw 0x1bffa5c18a02d5b8 0x86ffe9706280b56e 0xffffffc18e07ffff 0xfffffff06381ffff

def z636 : W := mkw 0x0000001010400804 0x0000000404100201 0x48000031f000081c 0x9200000c7c000207

def z637 : W := mkw 0x9fffeffb8ffffff8 0xe7fffbfee3fffffe 0xffffffff8fffffff 0xffffffffe3ffffff

def z638 : W := mkw 0x97faea3a0fff6a40 0x65feba8e83ffda90 0x37fff83e0ffff003 0x0dfffe0f83fffc00

def z639 : W := mkw 0x214ddb75f5d5bb3d 0x085376dd7d756ecf 0x7f5fff31fdc7ff1f 0xdfd7ffcc7f71ffc7

def z640 : W := mkw 0x080507f1d0409fbd 0x820141fc741027ef 0xc80007f1f0000ffc 0xf20001fc7c0003ff

def z641 : W := mkw 0x22815cd6badc3cec 0x08a05735aeb70f3b 0xffe3fffffffc7ffd 0xfff8ffffffff1fff

def z642 : W := mkw 0x040000000f200680 0x4100000003c801a0 0x000000000c000700 0x40000000030001c0

def z643 : W := mkw 0x97fee9010fb7e110 0x25ffba4043edf844 0x7fffff018fffff1f 0xdfffffc063ffffc7

def z644 : W := mkw 0x014dc371d5c59b3d 0x005370dc757166cf 0xffdfc7f1ffc7ffff 0xfff7f1fc7ff1ffff

def z645 : W := mkw 0x26a15cdebafc3cec 0x49a85737aebf0f3b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z646 : W := mkw 0x07e006aa0f2806c0 0x41f801aa83ca01b0 0x83a007ce0e3807e0 0x60e801f3838e01f8

def z647 : W := mkw 0x0a9705c18a000480 0x02a5c17062800120 0xbf9f07c18e000fe0 0xefe7c1f0638003f8

def z648 : W := mkw 0x4fe517ffef680ec0 0x53f945fffbda03b0 0xafe007fffff80fe0 0xebf801fffffe03f8

def z649 : W := mkw 0x5bffb7fde5400a00 0x16ffedff79500280 0x3ffffffffdc00f00 0xcfffffffff7003c0

def z650 : W := mkw 0x014c832140000000 0x005320c850000000 0x031c070000000000 0x00c701c000000000

def z651 : W := mkw 0x26a11cceaa3834e8 0x49a84733aa8e0d3a 0x80a338ce023870e1 0x2028ce33808e1c38

def z652 : W := mkw 0x97fae8120fff6ec0 0x65feba0483ffdbb0 0xb7fff8000fffffe3 0xedfffe0003fffff8

def z653 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0xfc40c031f3fc78fd 0xbf10300c7cff1e3f

def z654 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x035cc7307dc38702 0x40d731cc1f70e1c0

def z655 : W := mkw 0x040040121fed8fd5 0x4100100487fb63f5 0xc40000000fff8ffe 0xf100000003ffe3ff

def z656 : W := mkw 0x0000400005850000 0x0000100001614000 0x040000000dc78002 0x010000000371e000

def z657 : W := mkw 0x06a000000a200000 0x01a8000002880000 0x00a0000002380000 0x00280000008e0000

def z658 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0xc4a338ce03fc78fd 0xb128ce3380ff1e3f

def z659 : W := mkw 0x0a9705c180008110 0x02a5c17060002044 0x7f9f07c18c078f1e 0xdfe7c1f06301e3c7

def z660 : W := mkw 0x0000481200dc2840 0x0000120480370a10 0xbce3f8fe03fc78e1 0xaf38fe3f80ff1e38

def z661 : W := mkw 0x0000001005400a00 0x0000000401500280 0x040000000dc00f00 0xc1000000037003c0

def z662 : W := mkw 0x7bfffffff5ddbb7d 0x1efffffffd776edf 0xffffffffffffffff 0xffffffffffffffff

def z663 : W := mkw 0x87e048000fb76000 0x21f8120003edd800 0x27e000000ffff003 0x09f8000003fffc00

def z664 : W := mkw 0x000c810140000000 0x0003204050000000 0x101cc001f0000000 0x040730007c000000

def z665 : W := mkw 0xdfffffffefff6ec0 0x77fffffffbffdbb0 0xbfffffffffffffe3 0xeffffffffffffff8

def z666 : W := mkw 0x5ffea7a94f200680 0x57ffa9ea53c801a0 0x031c07000c000700 0x40c701c0030001c0

def z667 : W := mkw 0x2000101630480844 0x080004058c120211 0x0000003e70000000 0x0000000f9c000000

def z668 : W := mkw 0x5568b23e65680a40 0x555a2c8f995a0290 0x0060f83e71f80000 0x00183e0f9c7e0000

def z669 : W := mkw 0x2000581630dc2844 0x080016058c370a11 0xace0f8fe73f808e0 0xab383e3f9cfe0238

def z670 : W := mkw 0x2bdfdff7ffdffffd 0x8af7f7fdfff7ffff 0xffffffffffffffff 0xffffffffffffffff

def z671 : W := mkw 0x0817014180000000 0x0205c05060000000 0x101f000180000000 0x0407c00060000000

def z672 : W := mkw 0x97e8e8000fb52000 0x25fa3a0003ed4800 0x27e0f8000ff80000 0x09f83e0003fe0000

def z673 : W := mkw 0x028004800a02d5b8 0x80a001200280b56e 0xef8007c00e07ffff 0xfbe001f00381ffff

def z674 : W := mkw 0x014cc33155c50a05 0x005330cc55714281 0x3b5cc731f1c00000 0x0ed731cc7c700000

def z675 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xd09f00c18207f0ff 0x3427c0306081fc3f

def z676 : W := mkw 0x0000401010c40804 0x0000100404310201 0x0040c03071c00000 0x0010300c1c700000

def z677 : W := mkw 0x2149da76f5dd3a6d 0x0852769dbd774e9b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z678 : W := mkw 0x8548c8000fb76000 0x2152320003edd800 0x375cc0000ffff003 0x0dd7300003fffc00

def z679 : W := mkw 0x0148800000000000 0x0052200000000000 0x335cc00000000000 0x0cd7300000000000

def z680 : W := mkw 0x0000481010d42804 0x0000120404350a01 0x7ce3f831f3fc781d 0x9f38fe0c7cff1e07

def z681 : W := mkw 0x0a96058100000000 0x02a5816040000000 0x031c070000000000 0x00c701c000000000

def z682 : W := mkw 0x840048120fff6ec0 0x6100120483ffdbb0 0x840000000fffffe3 0xe100000003fffff8

def z683 : W := mkw 0x0148c01015c58b15 0x00523004057162c5 0x775cc0000dc78f1e 0xddd730000371e3c7

def z684 : W := mkw 0x054002320f680ec0 0x4150008c83da03b0 0xaf4007300ff80fe0 0xebd001cc03fe03f8

def z685 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x00e3f80003f87001 0x0038fe0000fe1c00

def z686 : W := mkw 0x0a9705c180001028 0x02a5c1706000040a 0xff9f07c1820478fd 0xbfe7c1f060811e3f

def z687 : W := mkw 0x0bdf87e1c0000000 0x02f7e1f870000000 0x3bdfc7f1f0000000 0x0ef7f1fc7c000000

def z688 : W := mkw 0x07e0048a0f2804c0 0x41f8012283ca0130 0xa7e000ce0ff800e0 0x29f8003383fe0038

def z689 : W := mkw 0x03ccc7b15fc58f95 0x00f331ec57f163e5 0xffdcc7f1ffc78ffe 0xfff731fc7ff1e3ff

def z690 : W := mkw 0x029200000a024000 0x00a4800002809000 0x031c00000c038002 0x00c700000300e000

def z691 : W := mkw 0x97faec8a0fbf64c0 0x65febb2283efd930 0xb7fff8ce0ffff0e3 0x2dfffe3383fffc38

def z692 : W := mkw 0xd568fa2c65b52000 0x355a3e8b196d4800 0x0060f83e71f80000 0x00183e0f9c7e0000

def z693 : W := mkw 0x0008c00000850000 0x0002300000214000 0x101cc00000078002 0x040730000001e000

def z694 : W := mkw 0x5bfea7a940000000 0x16ffa9ea50000000 0x3b5cc731f0000000 0x0ed731cc7c000000

def z695 : W := mkw 0x9a9fedc18a97f5b8 0xa6a7fb7062a5fd6e 0xff9fffc18e07ffff 0xffe7fff06381ffff

def z696 : W := mkw 0x0000023a00480a40 0x4000008e80120290 0x0000003e00000000 0x0000000f80000000

def z697 : W := mkw 0x0140423015c40a04 0x0050108c05710281 0x7f40c731fdc40f1c 0xdfd031cc7f7103c7

def z698 : W := mkw 0x0a9605810a02c590 0x82a581604280b164 0x379f07000e07f703 0x4de7c1c00381fdc0

def z699 : W := mkw 0x5eb334ceaa2804c0 0x57accd33aa8a0130 0x80a338ce023800e0 0x2028ce33808e0038

def z700 : W := mkw 0xb6b37856bafe786c 0x2dacde15aebf9e1b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z701 : W := mkw 0x101aa00000000000 0x0406a80000000000 0x101ff80000000000 0x0407fe0000000000

def z702 : W := mkw 0x0148c23055c58b15 0x0052308c157162c5 0x4440c0307dc78f1e 0xd110300c1f71e3c7

def z703 : W := mkw 0x0004032140000000 0x000100c850000000 0x08000731f0000000 0x020001cc7c000000

def z704 : W := mkw 0x040000120f6adff8 0xc100000483dab7fe 0xc40000000fffffff 0xf100000003ffffff

def z705 : W := mkw 0x8000480000976000 0x200012000025d800 0x000000000007f003 0x000000000001fc00

def z706 : W := mkw 0x014cc10105858110 0x0053304041616044 0x7f5cc7018dc78f1e 0xdfd731c06371e3c7

def z707 : W := mkw 0x2000481210dc2844 0x0800120484370a11 0x4400000001fc081c 0x91000000007f0207

def z708 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x07bf38000ffff003 0x01efce0003fffc00

def z709 : W := mkw 0x2000481215dd2a45 0x0800120485774a91 0x0000000001f80000 0x00000000007e0000

def z710 : W := mkw 0xdfffb7edef234000 0x37ffedfb7bc8d000 0x3ffffffffffb8002 0x0ffffffffffee000

def z711 : W := mkw 0x0a9715c5aa02c590 0x82a5c5716a80b164 0x3bfffffffc038702 0x4effffffff00e1c0

def z712 : W := mkw 0x9d6dedc185b5b5b8 0xa75b7b70616d6d6e 0xc860ffc181f80ffc 0xf2183ff0607e03ff

def z713 : W := mkw 0x27e15eecbfb436ac 0x49f857bb2fed0dab 0x5303ff01fc04771d 0x54c0ffc07f011dc7

def z714 : W := mkw 0x200048121ade786c 0x0800120486b79e1b 0xc40000000ffff8ff 0xb100000003fffe3f

def z715 : W := mkw 0x5bffb7ede00095b8 0x96ffedfb7800256e 0xfffffffff2047ffd 0xfffffffffc811fff

def z716 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xdb1f07c18c07ffff 0xf6c7c1f06301ffff

def z717 : W := mkw 0x5021304ca0000000 0x14084c1328000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z718 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0xbffffffff20008e0 0xaffffffffc800238

def z719 : W := mkw 0x516ce33955c58b15 0x145b38ce557162c5 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z720 : W := mkw 0x06acc58b5aad85d5 0x41ab3162d6ab6175 0xd0bcc0cff23f80fe 0x342f3033fc8fe03f

def z721 : W := mkw 0x96b62b315a72eb15 0x25ad8acc569cbac5 0x48a33f31f2387f1d 0xd228cfcc7c8e1fc7

def z722 : W := mkw 0x53e8b6ac6a000480 0x14fa2dab1a800120 0xafe0fffe7e000fe0 0xebf83fff9f8003f8

def z723 : W := mkw 0x2000481215ddab55 0x0800120485776ad5 0x440000000dff8f1e 0xd1000000037fe3c7

def z724 : W := mkw 0x0a9715c5aa02d5b8 0x82a5c5716a80b56e 0xff9f07fffe07ffff 0xffe7c1ffff81ffff

def z725 : W := mkw 0x97fea7a94f23c791 0x65ffa9ea53c8f1e4 0x031c07000c038702 0x40c701c00300e1c0

def z726 : W := mkw 0x97fae80005b76000 0x25feba00016dd800 0x33fff80001fff003 0x0cfffe00007ffc00

def z727 : W := mkw 0x596db36de0000000 0x165b6cdb78000000 0x0060f83ff0000000 0x00183e0ffc000000

def z728 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xd71f07018e07ffff 0xf5c7c1c06381ffff

def z729 : W := mkw 0x0bdfd7f5ffc7dfbd 0x82f7f5fd7ff1f7ef 0xffffffffffc7ffff 0xfffffffffff1ffff

def z730 : W := mkw 0x7bfeefbb50dc386c 0x1effbbeed4370e1b 0xc71c070003fc78fd 0xb1c701c000ff1e3f

def z731 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x03fff8000ffbf003 0x00fffe0003fefc00

def z732 : W := mkw 0x06a0049a0a680cc0 0x41a80126829a0330 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z733 : W := mkw 0x240048121ffc386c 0x0900120487ff0e1b 0xc40000000ffc78fd 0xb100000003ff1e3f

def z734 : W := mkw 0x000116eca0000000 0x000045bb28000000 0x38e3fffff0000000 0x0e38fffffc000000

def z735 : W := mkw 0x97faa6ba0f6b4ec0 0x65fea9ae83dad3b0 0xbfff07fe0fffffe3 0xefffc1ff83fffff8

def z736 : W := mkw 0x00015844a0943028 0x0000561128250c0a 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z737 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0x8f0007fe0ff80fe0 0xe3c001ff83fe03f8

def z738 : W := mkw 0x581fb145e0000000 0x1607ec5178000000 0x181ff8fff0000000 0x0607fe3ffc000000

def z739 : W := mkw 0x13ffb365e0000000 0x04ffecd978000000 0x3bfffffff0000000 0x0efffffffc000000

def z740 : W := mkw 0x5169b26ce0001028 0x145a6c9b3800040a 0xfce3f8fff20478fd 0xbf38fe3ffc811e3f

def z741 : W := mkw 0xcc055fedefb76000 0x330157fb7bedd800 0x0c0007fffffff003 0x030001fffffffc00

def z742 : W := mkw 0x5bffb7ede5000200 0x16ffedfb79400080 0x3bfffffffc000700 0x4effffffff0001c0

def z743 : W := mkw 0x0004411115c58b15 0x00011044457162c5 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z744 : W := mkw 0x07e006ba5f680ec5 0x41f801ae97da03b1 0xafe007fe7ff80fe0 0xebf801ff9ffe03f8

def z745 : W := mkw 0x781ff945f095b13d 0x1e07fe517c256c4f 0x501ff801f007f01f 0x1407fe007c01fc07

def z746 : W := mkw 0x680517fff0489b7d 0x1a0145fffc1226df 0xc80007fff0000ffc 0xf20001fffc0003ff

def z747 : W := mkw 0x08171145a0000000 0x0205c45168000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z748 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x7ffffffff004081c 0x9ffffffffc010207

def z749 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0xec8000c003fc78fd 0xbb20003000ff1e3f

def z750 : W := mkw 0x0a9715c5aa02d5b8 0x82a5c5716a80b56e 0xff9fffc1fe07ffff 0xffe7fff07f81ffff

def z751 : W := mkw 0x0000481210dc2844 0x0000120484370a11 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z752 : W := mkw 0x5bfbb4cca0000000 0x16feed3328000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z753 : W := mkw 0x014c932560000000 0x005324c958000000 0x3b7cff3ff0000000 0x0edf3fcffc000000

def z754 : W := mkw 0x5bffb7edea024000 0x16ffedfb7a809000 0x3bfffffff2007001 0x0efffffffc801c00

def z755 : W := mkw 0x2a934cd29ade7cec 0x8aa4d334a6b79f3b 0xc48300c003fc78fd 0xb120c03000ff1e3f

def z756 : W := mkw 0x5969b6ece0000000 0x165a6dbb38000000 0x0060f8fe70000000 0x00183e3f9c000000

def z757 : W := mkw 0x596db7ede0000000 0x165b6dfb78000000 0x3b7cfffff0000000 0x0edf3ffffc000000

def z758 : W := mkw 0x5bfab6ac60000000 0x16feadab18000000 0x0060f83e70000000 0x00183e0f9c000000

def z759 : W := mkw 0x5ab334ccaa0254a8 0x96accd332a80952a 0xfce3f8fff20478fd 0xbf38fe3ffc811e3f

def z760 : W := mkw 0x5bfeb7ad60000000 0x16ffadeb58000000 0x3b7cff3ff0000000 0x0edf3fcffc000000

def z761 : W := mkw 0x5bffb7edea024480 0x16ffedfb7a809120 0xbffffffffe07ffe3 0xefffffffff81fff8

def z762 : W := mkw 0x2a965d973adeedd4 0x8aa59765ceb7bb75 0x037cff3e7dfb8702 0x40df3fcf9f7ee1c0

def z763 : W := mkw 0xb568fa3e35fd2a44 0x6d5a3e8f8d7f4a91 0x0060f83e71f80000 0x00183e0f9c7e0000

def z764 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0xfffff8fffffff8ff 0xbffffe3ffffffe3f

def z765 : W := mkw 0x214ccb3355ddab55 0x085332ccd5776ad5 0x7f5cc731fdff8f1e 0xdfd731cc7f7fe3c7

def z766 : W := mkw 0x014c833155418b15 0x005320cc555062c5 0x7f1c0731fc078f1e 0xdfc701cc7f01e3c7

def z767 : W := mkw 0x028505c18a0095b8 0x00a141706280256e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z768 : W := mkw 0x28051157b048997c 0x8a014455ec12265f 0xc80000fff00008fc 0xb200003ffc00023f

def z769 : W := mkw 0x5bffb7edea0254a8 0x96ffedfb7a80952a 0xbffffffffe007fe1 0xefffffffff801ff8

def z770 : W := mkw 0x5fffb7edef218791 0x57ffedfb7bc861e4 0x3bfffffffc038702 0x4effffffff00e1c0

def z771 : W := mkw 0x014c833150408b15 0x005320cc541022c5 0x7f5cc731fc078f1e 0xdfd731cc7f01e3c7

def z772 : W := mkw 0x4a9717edea02d5b8 0x92a5c5fb7a80b56e 0xfffffffffe07ffff 0xffffffffff81ffff

def z773 : W := mkw 0x5bffb7ede0008110 0x16ffedfb78002044 0x7bfffffff007801e 0x1efffffffc01e007

def z774 : W := mkw 0xa40048121ffffdfc 0xa900120487ffff7f 0xc40000000fffffff 0xf100000003ffffff

def z775 : W := mkw 0x901aeeba00df6ec0 0x6406bbae8037dbb0 0x981ffffe0007ffe3 0xe607ffff8001fff8

def z776 : W := mkw 0x941ae80005b76000 0x2506ba00016dd800 0x101ff80001fff003 0x0407fe00007ffc00

def z777 : W := mkw 0x87e006ba0f6b4ec0 0x61f801ae83dad3b0 0xafe007fe0ffb8fe2 0xebf801ff83fee3f8

def z778 : W := mkw 0x96bae8000fb76000 0x25aeba0003edd800 0x14bff8000ffff003 0x052ffe0003fffc00

def z779 : W := mkw 0x5bffb7edef03d7b9 0x96ffedfb7bc0f5ee 0xfffffffffe07ffff 0xffffffffff81ffff

def z780 : W := mkw 0x016cc33955c58b15 0x005b30ce557162c5 0x7f7cc73ffdc78f1e 0xdfdf31cfff71e3c7

def z781 : W := mkw 0x5bffb7ede0009138 0x96ffedfb7800244e 0x7bfffffff000001c 0x1efffffffc000007

def z782 : W := mkw 0x2000481210dcbdfc 0x8800120484372f7f 0xc400000003fc7ffd 0xf100000000ff1fff

def z783 : W := mkw 0x480517ffe0489ff8 0xd20145fff81227fe 0xc80007fff0000ffc 0xf20001fffc0003ff

def z784 : W := mkw 0xa400481215fd2844 0x29001204857f4a11 0x0000000001f80000 0x00000000007e0000

def z785 : W := mkw 0x116ce33155c58b15 0x045b38cc557162c5 0x7f7cff31fdc78f1e 0xdfdf3fcc7f71e3c7

def z786 : W := mkw 0x0a9605810a02d5b8 0x82a581604280b56e 0xff1c07018e07ffff 0xffc701c06381ffff

def z787 : W := mkw 0x5bffb7ede00095b8 0x96ffedfb7800256e 0xfffffffffc078ffe 0xffffffffff01e3ff

def z788 : W := mkw 0x956ceb3b55fdab55 0x655b3aced57f6ad5 0x7f7cff3ffdff8f1e 0xdfdf3fcfff7fe3c7

def z789 : W := mkw 0x4a9717ede0000000 0x12a5c5fb78000000 0x3bfffffff0000000 0x0efffffffc000000

def z790 : W := mkw 0x214d9b67e519b379 0x085366d9f9466cde 0x83bf3fce0e3bf7e3 0x60efcff3838efdf8

def z791 : W := mkw 0x2000481215dc3a6c 0x0800120485770e9b 0xc40000000ffc7ffd 0xf100000003ff1fff

def z792 : W := mkw 0x97faea200fb76000 0x25feba8803edd800 0x3fffff300ffff003 0x0fffffcc03fffc00

def z793 : W := mkw 0x57e8b22c6f200000 0x15fa2c8b1bc80000 0x27e0f83e7ff80000 0x09f83e0f9ffe0000

def z794 : W := mkw 0x5bffb7edea02d5b8 0x96ffedfb7a80b56e 0xbbfffffffe03f7e3 0x6effffffff80fdf8

def z795 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x10fff80003fff003 0x043ffe0000fffc00

def z796 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x7ffcc731ffff8f1e 0xdfff31cc7fffe3c7

def z797 : W := mkw 0x97faeea80fb76680 0x65febbaa03edd9a0 0x3ffffffe0ffff703 0x4fffffff83fffdc0

def z798 : W := mkw 0x595fb365e0000000 0x1657ecd978000000 0x3bfffffff0000000 0x0efffffffc000000

def z799 : W := mkw 0x5bffb7ede5010201 0x16ffedfb79404080 0x3bfffffff0000000 0x0efffffffc000000

def z800 : W := mkw 0x0148c23055c50a05 0x0052308c15714281 0x0000000001c00000 0x0000000000700000

def z801 : W := mkw 0x0bdbc6f0dfc75ead 0x82f6f1bc37f1d7ab 0x80c3c0f073c070e1 0x2030f03c1cf01c38

def z802 : W := mkw 0x029701418a02d138 0x00a5c0506280b44e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z803 : W := mkw 0x5568b22c65200000 0x155a2c8b19480000 0x0060f83e71f80000 0x00183e0f9c7e0000

def z804 : W := mkw 0x5168b22c6a02d5b8 0x945a2c8b1a80b56e 0xc460f83e7e07ffff 0xf1183e0f9f81ffff

def z805 : W := mkw 0x5ffea7a94f22c790 0xd7ffa9ea53c8b1e4 0x031c07000c038702 0x40c701c00300e1c0

def z806 : W := mkw 0x915ae80005976000 0x2456ba000165d800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z807 : W := mkw 0x03dac8000f976000 0x00f6b20003e5d800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z808 : W := mkw 0x2000481215dd386c 0x0800120485774e1b 0xc40000000ffff8ff 0xb100000003fffe3f

def z809 : W := mkw 0x97e8a6ba0f690ec0 0x65fa29ae83da43b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z810 : W := mkw 0x014ccb3155d5ab15 0x005332cc55756ac5 0x7f7cff31fdff8f1e 0xdfdf3fcc7f7fe3c7

def z811 : W := mkw 0x4a9314ccaa0254a8 0x92a4c5332a80952a 0x808300ce020070e1 0x2020c03380801c38

def z812 : W := mkw 0x2000481210dc3eec 0x4800120484370fbb 0xc400000003fc7ffd 0xf100000000ff1fff

def z813 : W := mkw 0x5ab334cca0000000 0x16accd3328000000 0x00e3f8fe70000000 0x0038fe3f9c000000

def z814 : W := mkw 0x5ab735cda0000000 0x16adcd7368000000 0x3bfffffff0000000 0x0efffffffc000000

def z815 : W := mkw 0x97fae8000fb76680 0x65feba0003edd9a0 0x37fff8000ffff703 0x4dfffe0003fffdc0

def z816 : W := mkw 0x5bffb7edea02d5b8 0x96ffedfb7a80b56e 0x7bfffffffc07f71f 0x5effffffff01fdc7

def z817 : W := mkw 0x214ccb3355ddbb7d 0x085332ccd5776edf 0xc71c07000fffffff 0xf1c701c003ffffff

def z818 : W := mkw 0xd81ff945e097f138 0xb607fe517825fc4e 0x501ff801f007f01f 0x1407fe007c01fc07

def z819 : W := mkw 0x5bffb7edea024000 0x16ffedfb7a809000 0x3bfffffffc038002 0x0effffffff00e000

def z820 : W := mkw 0x0a9314c4aa0254a8 0x82a4c5312a80952a 0x80a338ce020070e1 0x2028ce3380801c38

def z821 : W := mkw 0x07f206ba0f6a4ec0 0x41fc81ae83da93b0 0xafe307fe0ff87fe1 0xebf8c1ff83fe1ff8

def z822 : W := mkw 0x5c1fb157ef680ec0 0x5707ec55fbda03b0 0x941ff801fff80fe0 0xe507fe007ffe03f8

def z823 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0xffe007ff8ffc0ffc 0xfff801ffe3ff03ff

def z824 : W := mkw 0x957ae80005b76000 0x255eba00016dd800 0x34fff80003fff003 0x0d3ffe0000fffc00

def z825 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xffffffc18e07ffff 0xfffffff06381ffff

def z826 : W := mkw 0x5fffb7edef224000 0x17ffedfb7bc89000 0x3ffffffffffff003 0x0ffffffffffffc00

def z827 : W := mkw 0x101bb044a0000000 0x0406ec1128000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z828 : W := mkw 0x5fffb7ede5200200 0x57ffedfb79480080 0x3bfffffff0000000 0x0efffffffc000000

def z829 : W := mkw 0x96b268000fb76000 0x25ac9a0003edd800 0x37bf38000ffff003 0x0defce0003fffc00

def z830 : W := mkw 0x0144033155408b15 0x005100cc555022c5 0x7f5c0731fdc78f1e 0xdfd701cc7f71e3c7

def z831 : W := mkw 0x07e006a80f200480 0x01f801aa03c80120 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z832 : W := mkw 0x957ae8000fb76000 0x255eba0003edd800 0x147ff8000ffff003 0x051ffe0003fffc00

def z833 : W := mkw 0x97faeea80fb76480 0x25febbaa03edd920 0xbffffffe0fffffe3 0xefffffff83fffff8

def z834 : W := mkw 0x240048121ffefffc 0xc900120487ffbfff 0xc40000000fffffff 0xf100000003ffffff

def z835 : W := mkw 0x8548c8000fb76000 0x2152320003edd800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z836 : W := mkw 0x929ae8000a976000 0x24a6ba0002a5d800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z837 : W := mkw 0x0ab705c98a02d5b8 0x82adc1726280b56e 0xffbf07cf8e07ffff 0xffefc1f3e381ffff

def z838 : W := mkw 0x07f206ba0f6a4ec0 0x41fc81ae83da93b0 0xaffc07fe0ffb8fe2 0xebff01ff83fee3f8

def z839 : W := mkw 0x597fb36de0000000 0x165fecdb78000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z840 : W := mkw 0x00011044a0000000 0x0000441128000000 0x1803f8fff0000000 0x0600fe3ffc000000

def z841 : W := mkw 0x0004010100009138 0x000100404000244e 0xff1c07018e07ffff 0xffc701c06381ffff

def z842 : W := mkw 0x0a9705c180009138 0x02a5c1706000244e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z843 : W := mkw 0x97faea280fb76000 0x25feba8a03edd800 0x37fff83e0ffff003 0x0dfffe0f83fffc00

def z844 : W := mkw 0x901ae80000976000 0x2406ba000025d800 0x107ff80001fff003 0x041ffe00007ffc00

def z845 : W := mkw 0x96bae8000ab76000 0x25aeba0002add800 0x34fff80003fff003 0x0d3ffe0000fffc00

def z846 : W := mkw 0x2400481215fc2a44 0x49001204857f0a91 0x0000000001f80000 0x00000000007e0000

def z847 : W := mkw 0x28054dd390dcbdfc 0x8a015374e4372f7f 0xcc0007c183fc7ffd 0xf30001f060ff1fff

def z848 : W := mkw 0x20055945b094b13c 0x080156516c252c4f 0x501ff801f007f01f 0x1407fe007c01fc07

def z849 : W := mkw 0x00011044a0000000 0x0000441128000000 0xbce3f8fff20008e0 0xaf38fe3ffc800238

def z850 : W := mkw 0x97fae8000fb76480 0x25feba0003edd920 0xb7fff8000fffffe3 0xedfffe0003fffff8

def z851 : W := mkw 0x2eb31cceaa3a74e8 0xcbacc733aa8e9d3a 0x80a338ce023870e1 0x2028ce33808e1c38

def z852 : W := mkw 0xb7fbb056bf6b586c 0x2dfeec15afdad61b 0xcb1c00fffc0388fe 0xb2c7003fff00e23f

def z853 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x4b5cc731fdc38f1e 0xd2d731cc7f70e3c7

def z854 : W := mkw 0xae974dd39ffffdfc 0xaba5d374e7ffff7f 0xff9f07c18fffffff 0xffe7c1f063ffffff

def z855 : W := mkw 0x0160122c20000000 0x0058048b08000000 0x0060f83e70000000 0x00183e0f9c000000

def z856 : W := mkw 0x03e11044a0000000 0x00f8441128000000 0x3be3f8fff0000000 0x0ef8fe3ffc000000

def z857 : W := mkw 0x2004491310dcb97c 0x08011244c4372e5f 0xff1c07018fffffff 0xffc701c063ffffff

def z858 : W := mkw 0x229248121ade786c 0x08a4920486b79e1b 0xf79f00000ffff8ff 0xbde7c00003fffe3f

def z859 : W := mkw 0x014d9365e0009138 0x005364d97800244e 0xfffffffffe07ffff 0xffffffffff81ffff

def z860 : W := mkw 0x200048121adc3cec 0x0800120486b70f3b 0xc40000000ffc7ffd 0xf100000003ff1fff

def z861 : W := mkw 0x0004010150008115 0x0001004054002045 0x7f1c0701fc078f1e 0xdfc701c07f01e3c7

def z862 : W := mkw 0x27e048121ffc386c 0x09f8120487ff0e1b 0xe7e000000ffc78fd 0xb9f8000003ff1e3f

def z863 : W := mkw 0x5009b044e0000000 0x14026c1138000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z864 : W := mkw 0x5bffb145e0000000 0x16ffec5178000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z865 : W := mkw 0x014cc32155858315 0x005330c8556160c5 0x7f1cc701fc078f1e 0xdfc731c07f01e3c7

def z866 : W := mkw 0x0a9605810a02d5b8 0x82a581604280b56e 0xf79f07000e07ffff 0xfde7c1c00381ffff

def z867 : W := mkw 0xa40048121afe786c 0x2900120486bf9e1b 0xc400000003fc78fd 0xb100000000ff1e3f

def z868 : W := mkw 0xdfffb7edef23c590 0xb7ffedfb7bc8f164 0x3bfffffffc038702 0x4effffffff00e1c0

def z869 : W := mkw 0x0560023a05680a40 0x4158008e815a0290 0x0000000001f80000 0x00000000007e0000

def z870 : W := mkw 0x000006ba00480ec0 0x400001ae801203b0 0x886007fe01f80fe0 0xe21801ff807e03f8

def z871 : W := mkw 0x4a9715cdaa02d5b8 0x92a5c5736a80b56e 0xff9f07cf8e07ffff 0xffe7c1f3e381ffff

def z872 : W := mkw 0xb6b33cceaa3a74e8 0x6daccf33aa8e9d3a 0x80a338ce023870e1 0x2028ce33808e1c38

def z873 : W := mkw 0xa69348529fff786c 0x29a4d214a7ffde1b 0xff9f00c18ffff8ff 0xbfe7c03063fffe3f

def z874 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0x87a007ce0ff80fe0 0xe1e801f383fe03f8

def z875 : W := mkw 0x0a9605810a02d5b8 0x82a581604280b56e 0xef9c07c00e07ffff 0xfbe701f00381ffff

def z876 : W := mkw 0x5bf336eca0000000 0x16fccdbb28000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z877 : W := mkw 0x5ab735cdaa02d5b8 0x96adcd736a80b56e 0xfffffffffe07ffff 0xffffffffff81ffff

def z878 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x3ffff8fe0ffff003 0x0ffffe3f83fffc00

def z879 : W := mkw 0x17faa6ba0f6a4ec0 0x45fea9ae83da93b0 0xbffffffe0fffffe3 0xefffffff83fffff8

def z880 : W := mkw 0x5fffb7edef200680 0x57ffedfb7bc801a0 0x3ffffffffff80700 0x4ffffffffffe01c0

def z881 : W := mkw 0x5bffb7edea008590 0x16ffedfb7a802164 0xfffffffffe078ffe 0xffffffffff81e3ff

def z882 : W := mkw 0x028114c4aa000480 0x00a045312a800120 0xbfe3fffffe000fe0 0xeff8ffffff8003f8

def z883 : W := mkw 0x07e004920f680cc0 0x01f8012483da0330 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z884 : W := mkw 0x2005495395ddbb7d 0x08015254e5776edf 0xff9f07c18fffffff 0xffe7c1f063ffffff

def z885 : W := mkw 0x5fffb7edef22d7b8 0xd7ffedfb7bc8b5ee 0xfffffffffe07ffff 0xffffffffff81ffff

def z886 : W := mkw 0x969ae8000fb76000 0x25a6ba0003edd800 0x379ff8000ffff003 0x0de7fe0003fffc00

def z887 : W := mkw 0x20055945f094b13d 0x080156517c252c4f 0x5003f801f004701d 0x1400fe007c011c07

def z888 : W := mkw 0x07e116ecaf200680 0x41f845bb2bc801a0 0x3be3fffffc000700 0x4ef8ffffff0001c0

def z889 : W := mkw 0x014cc33355cd8b55 0x005330ccd57362d5 0xff5cc7fffdc78ffe 0xffd731ffff71e3ff

def z890 : W := mkw 0x02931044aa024000 0x00a4c4112a809000 0x3ffff8fffe07f003 0x0ffffe3fff81fc00

def z891 : W := mkw 0x080515c5a00095b8 0x820145716800256e 0xc80007fff0000ffc 0xf20001fffc0003ff

def z892 : W := mkw 0x0004010100008110 0x0001004040002044 0x7f5cc731fc078f1e 0xdfd731cc7f01e3c7

def z893 : W := mkw 0x5bffb7edea0095b8 0x96ffedfb7a80256e 0xfffffffffe000ffc 0xffffffffff8003ff

def z894 : W := mkw 0x00011044a0000000 0x0000441128000000 0x0860f8fff0000000 0x02183e3ffc000000

def z895 : W := mkw 0x280517f7f0489ffd 0x8a0145fdfc1227ff 0xc80007fff0000ffc 0xf20001fffc0003ff

def z896 : W := mkw 0x5bffb7ede0008110 0x16ffedfb78002044 0x7bfffffff0000f1c 0xdefffffffc0003c7

def z897 : W := mkw 0x00011044a0000000 0x0000441128000000 0x7ce3f8fff004081c 0x9f38fe3ffc010207

def z898 : W := mkw 0x014006ba05480ec0 0x405001ae815203b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z899 : W := mkw 0x5169b26ce0000000 0x145a6c9b38000000 0x00e3f8fe70000000 0x0038fe3f9c000000

def z900 : W := mkw 0x53fab22c60000000 0x14feac8b18000000 0x00e3f83e70000000 0x0038fe0f9c000000

def z901 : W := mkw 0x5bffb7ede0001028 0x16ffedfb7800040a 0xfbfffffff00008fc 0xbefffffffc00023f

def z902 : W := mkw 0x2000481210dc2844 0x0800120484370a11 0x0400000003fc7001 0x0100000000ff1c00

def z903 : W := mkw 0x5bffb7ede0009138 0x16ffedfb7800244e 0xfffffffffe07ffff 0xffffffffff81ffff

def z904 : W := mkw 0xb7fae8121fff786c 0x2dfeba0487ffde1b 0xc71c00000ffff8ff 0xb1c7000003fffe3f

def z905 : W := mkw 0x07e886ba4f690ec1 0x41fa21ae93da43b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z906 : W := mkw 0x5bffb7ede5010000 0x16ffedfb79404000 0x3bfffffffc038002 0x0effffffff00e000

def z907 : W := mkw 0x0d77037b856adb78 0xc35dc0dee15ab6de 0x507f003f81fff01f 0x141fc00fe07ffc07

def z908 : W := mkw 0x53e8b6ac60000000 0x14fa2dab18000000 0x0360ff3e70000000 0x00d83fcf9c000000

def z909 : W := mkw 0xd7fab22c6f234000 0x35feac8b1bc8d000 0x037cf83e7c038002 0x00df3e0f9f00e000

def z910 : W := mkw 0xb568fa3675fd2a45 0x2d5a3e8d9d7f4a91 0x0060f83e71f80000 0x00183e0f9c7e0000

def z911 : W := mkw 0x0000480000942000 0x0000120000250800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z912 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xcf1c07c18e07ffff 0xf3c701f06381ffff

def z913 : W := mkw 0x081701418a02d5b8 0x8205c0506280b56e 0xff1f07018e07ffff 0xffc7c1c06381ffff

def z914 : W := mkw 0x5bffb7ede002c110 0x96ffedfb7800b044 0x3bfffffff0038002 0x0efffffffc00e000

def z915 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0x88e007fe03f80fe0 0xe23801ff80fe03f8

def z916 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xffff07c18fffffff 0xffffc1f063ffffff

def z917 : W := mkw 0x480517ede0000000 0x120145fb78000000 0x1803fffff0000000 0x0600fffffc000000

def z918 : W := mkw 0x029200000a024000 0x00a4800002809000 0x37fff8000e07f003 0x0dfffe000381fc00

def z919 : W := mkw 0x1ab725c18a02d5b8 0x86adc9706280b56e 0xffbf3fc18e07ffff 0xffefcff06381ffff

def z920 : W := mkw 0x2000481210dcb97c 0x0800120484372e5f 0xc40000000fffffff 0xf100000003ffffff

def z921 : W := mkw 0x5fffb7edef200680 0x57ffedfb7bc801a0 0xbffffffffe000fe0 0xefffffffff8003f8

def z922 : W := mkw 0x5bffb7edea000480 0x16ffedfb7a800120 0x3bfffffffc000700 0x4effffffff0001c0

def z923 : W := mkw 0x00011044a0001028 0x000044112800040a 0xf8e3f8fff00008fc 0xbe38fe3ffc00023f

def z924 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0xbfe0c7fffff80fe0 0xeff831fffffe03f8

def z925 : W := mkw 0x494d97ede0000000 0x125365fb78000000 0x3bfffffff0000000 0x0efffffffc000000

def z926 : W := mkw 0x57e8a6ba4f680ec0 0x55fa29ae93da03b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z927 : W := mkw 0x5a9fb7ede0000000 0x16a7edfb78000000 0x3b9ffffff0000000 0x0ee7fffffc000000

def z928 : W := mkw 0x97faea204fb76000 0x25feba8813edd800 0x37fff8307ffff003 0x0dfffe0c1ffffc00

def z929 : W := mkw 0x0ff206ba0f6a4ec0 0xc3fc81ae83da93b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z930 : W := mkw 0x941ae8000fb76000 0x2506ba0003edd800 0x34fff8000ffff003 0x0d3ffe0003fffc00

def z931 : W := mkw 0xbeb33cc6aa3a74e8 0xafaccf31aa8e9d3a 0x80a338ce023870e1 0x2028ce33808e1c38

def z932 : W := mkw 0x014cc32145858110 0x005330c851616044 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z933 : W := mkw 0x056cc33155e58b15 0x015b30cc557962c5 0x7f7cc731fdff8f1e 0xdfdf31cc7f7fe3c7

def z934 : W := mkw 0x03ed97ede0000000 0x00fb65fb78000000 0x3bfffffff0000000 0x0efffffffc000000

def z935 : W := mkw 0x240048121ffc2ec4 0x4900120487ff0bb1 0x840000000ff80fe0 0xe100000003fe03f8

def z936 : W := mkw 0xdfffb7edea224000 0x37ffedfb7a889000 0x3bfffffff0000000 0x0efffffffc000000

def z937 : W := mkw 0x0004011110408914 0x0001004444102245 0x7f1c0731fc078f1e 0xdfc701cc7f01e3c7

def z938 : W := mkw 0x97faec880fb76480 0x65febb2203edd920 0x37fff8000ffff003 0x0dfffe0003fffc00

def z939 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x3ffffffff2047001 0x0ffffffffc811c00

def z940 : W := mkw 0x5ab374dcb5c58b15 0x16acdd372d7162c5 0x44a338ce0dc78f1e 0xd128ce338371e3c7

def z941 : W := mkw 0x517ab22c60000000 0x145eac8b18000000 0x107ff83e70000000 0x041ffe0f9c000000

def z942 : W := mkw 0x03e006ba0a480cc0 0x00f801ae82920330 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z943 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0xffdcc7f1ffc78ffe 0xfff731fc7ff1e3ff

def z944 : W := mkw 0x596cb7ad60000000 0x165b2deb58000000 0x0060ff3e70000000 0x00183fcf9c000000

def z945 : W := mkw 0x081701418002d138 0x8205c0506000b44e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z946 : W := mkw 0x2000481210dc2844 0x0800120484370a11 0x8400000003f808e0 0xa100000000fe0238

def z947 : W := mkw 0x581fb145e0000000 0x1607ec5178000000 0x107ff83ff0000000 0x041ffe0ffc000000

def z948 : W := mkw 0x0008c80000952000 0x0002320000254800 0x34fff80003fff003 0x0d3ffe0000fffc00

def z949 : W := mkw 0x20051157b048997c 0x08014455ec12265f 0xc80007fff0000ffc 0xf20001fffc0003ff

def z950 : W := mkw 0x5abfb5cde0000000 0x16afed7378000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z951 : W := mkw 0x06a0049a0f680ec0 0x41a8012683da03b0 0xafa007ce0ff80fe0 0xebe801f383fe03f8

def z952 : W := mkw 0x581fb36de0000000 0x1607ecdb78000000 0x101ff83ff0000000 0x0407fe0ffc000000

def z953 : W := mkw 0x5abfb7ede0000000 0x16afedfb78000000 0x18bffffff0000000 0x062ffffffc000000

def z954 : W := mkw 0x13fbb6eca0000000 0x04feedbb28000000 0x3bfffffff0000000 0x0efffffffc000000

def z955 : W := mkw 0xd7faea284fb76000 0x35feba8a13edd800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z956 : W := mkw 0x1bffb5c5a0000000 0x06ffed7168000000 0x3bfffffff0000000 0x0efffffffc000000

def z957 : W := mkw 0x040006ba0f680ec0 0x410001ae83da03b0 0xace007fe0ff80fe0 0xeb3801ff83fe03f8

def z958 : W := mkw 0x581fb145e002d138 0x9607ec517800b44e 0xfcfff8fff207f8ff 0xbf3ffe3ffc81fe3f

def z959 : W := mkw 0x4000122c60000000 0x1000048b18000000 0x0060f83e70000000 0x00183e0f9c000000

def z960 : W := mkw 0x000cc33150c58b15 0x000330cc543162c5 0x7f1cc731fc078f1e 0xdfc731cc7f01e3c7

def z961 : W := mkw 0x07f248000fb66000 0x01fc920003ed9800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z962 : W := mkw 0x081705c18002d5b8 0x8205c1706000b56e 0xff1f07c18c07ffff 0xffc7c1f06301ffff

def z963 : W := mkw 0x5168b22c65010201 0x145a2c8b19404080 0x0060f83e70000000 0x00183e0f9c000000

def z964 : W := mkw 0x581fb7ede0000000 0x1607edfb78000000 0x38fffffff0000000 0x0e3ffffffc000000

def z965 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xffdfc7f1fe07ffff 0xfff7f1fc7f81ffff

def z966 : W := mkw 0x5169b26ce0000000 0x145a6c9b38000000 0x0860f8fff0000000 0x02183e3ffc000000

def z967 : W := mkw 0x97faec800fb76480 0x25febb2003edd920 0x37ffff000ffff703 0x4dffffc003fffdc0

def z968 : W := mkw 0x26814cd29ffc3eec 0x49a05334a7ff0fbb 0xff8307c18ffc7ffd 0xffe0c1f063ff1fff

def z969 : W := mkw 0x03e116ecaa0014a8 0x00f845bb2a80052a 0xffe3fffffe047ffd 0xfff8ffffff811fff

def z970 : W := mkw 0x516db36de0000000 0x145b6cdb78000000 0x3bfffffff0000000 0x0efffffffc000000

def z971 : W := mkw 0x5168b22c60000000 0x145a2c8b18000000 0x28e0f8fe70000000 0x0a383e3f9c000000

def z972 : W := mkw 0x17faa6ba0f680ec0 0x45fea9ae83da03b0 0xaffc07fe0ff80fe0 0xebff01ff83fe03f8

def z973 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x10fff8fff0000000 0x043ffe3ffc000000

def z974 : W := mkw 0x53feb32d60000000 0x14ffaccb58000000 0x3bffff3ff0000000 0x0effffcffc000000

def z975 : W := mkw 0x5bffb7edea02d138 0x96ffedfb7a80b44e 0x7ffffffffe07f01f 0x1fffffffff81fc07

def z976 : W := mkw 0x13fbb044aa025028 0x04feec112a80940a 0xfffff8fffe07f8ff 0xbffffe3fff81fe3f

def z977 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0xbfe3fffe0ff80fe0 0xeff8ffff83fe03f8

def z978 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x4f1c0731fdc78f1e 0xd3c701cc7f71e3c7

def z979 : W := mkw 0x028405810a02d5b8 0x80a101604280b56e 0xff9c07c18e07ffff 0xffe701f06381ffff

def z980 : W := mkw 0x97f228000f326000 0x25fc8a0003cc9800 0x37ff38000ffff003 0x0dffce0003fffc00

def z981 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x08e3fffff0000000 0x0238fffffc000000

def z982 : W := mkw 0x000401010a02d5b8 0x800100404280b56e 0xc71c07000e07ffff 0xf1c701c00381ffff

def z983 : W := mkw 0x597fb36de002d138 0x965fecdb7800b44e 0x507ff83ff007f01f 0x141ffe0ffc01fc07

def z984 : W := mkw 0x07e006ba05680ec0 0x41f801ae815a03b0 0xabe007fe01f80fe0 0xeaf801ff807e03f8

def z985 : W := mkw 0x5020300c20000000 0x14080c0308000000 0x0060f83e70000000 0x00183e0f9c000000

def z986 : W := mkw 0x97fbb044af234000 0x25feec112bc8d000 0x3bfff8fffc038002 0x0efffe3fff00e000

def z987 : W := mkw 0x01499264e0000000 0x0052649938000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z988 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x571cc701fdc78f1e 0xd5c731c07f71e3c7

def z989 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xc79f07c00e07ffff 0xf1e7c1f00381ffff

def z990 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x1b1ffffff0000000 0x06c7fffffc000000

def z991 : W := mkw 0x5eb334ceaa2a54e8 0xd7accd33aa8a953a 0x80a338ce023870e1 0x2028ce33808e1c38

def z992 : W := mkw 0x080505c1800095b8 0x820141706000256e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z993 : W := mkw 0x07e886ba4f680ec0 0x41fa21ae93da03b0 0xafe0c7fe7ff80fe0 0xebf831ff9ffe03f8

def z994 : W := mkw 0x5fffb7edea200480 0x57ffedfb7a880120 0x3bfffffff0000000 0x0efffffffc000000

def z995 : W := mkw 0x028114c4a0000000 0x00a0453128000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z996 : W := mkw 0x5a9fb7edea02d5b8 0x96a7edfb7a80b56e 0xff9ffffffe07ffff 0xffe7ffffff81ffff

def z997 : W := mkw 0x2a931cc4aa1274a8 0x8aa4c7312a849d2a 0x808338c0020070e1 0x2020ce3000801c38

def z998 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x3fffff000fffff03 0xcfffffc003ffffc0

def z999 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x7ffff8018ffff81f 0x9ffffe0063fffe07

def z1000 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x3ffffffffc078002 0x0fffffffff01e000

def z1001 : W := mkw 0x53fab6ac60000000 0x14feadab18000000 0x3bfffffe70000000 0x0effffff9c000000

def z1002 : W := mkw 0x0eb705c98a22d5b8 0xc3adc1726288b56e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z1003 : W := mkw 0x0148922460000000 0x0052248918000000 0x0060f83e70000000 0x00183e0f9c000000

def z1004 : W := mkw 0x2817495390def97c 0x8a05d254e437be5f 0xd41f000183fff8ff 0xb507c00060fffe3f

def z1005 : W := mkw 0x13fab00420000000 0x04feac0108000000 0x33fff83e70000000 0x0cfffe0f9c000000

def z1006 : W := mkw 0x0000049200480cc0 0x0000012480120330 0xace007fe03f80fe0 0xeb3801ff80fe03f8

def z1007 : W := mkw 0x5568b22c65200200 0x555a2c8b19480080 0x0060f83e70000000 0x00183e0f9c000000

def z1008 : W := mkw 0x200517fff0489ffd 0x480145fffc1227ff 0xc80007fff0000ffc 0xf20001fffc0003ff

def z1009 : W := mkw 0x5bffb7edea0254a8 0x96ffedfb7a80952a 0xfffffffff20478fd 0xbffffffffc811e3f

def z1010 : W := mkw 0x5a9fb5c5e0000000 0x16a7ed7178000000 0x3bfffffff0000000 0x0efffffffc000000

def z1011 : W := mkw 0x595fb7ede0000000 0x1657edfb78000000 0x3b5ffffff0000000 0x0ed7fffffc000000

def z1012 : W := mkw 0x014cc32155858315 0x005330c8556160c5 0x7b5cc731fc07871e 0x5ed731cc7f01e1c7

def z1013 : W := mkw 0x0144433115c48b14 0x005110cc457122c5 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z1014 : W := mkw 0x581fb7ede002d5b8 0x9607edfb7800b56e 0xd81ffffff007ffff 0xf607fffffc01ffff

def z1015 : W := mkw 0x9568ea3a55fd2a45 0x655a3a8e957f4a91 0x0060f83e71f80000 0x00183e0f9c7e0000

def z1016 : W := mkw 0x000cc11155c58b15 0x00033044557162c5 0x7f1cc701fdc78f1e 0xdfc731c07f71e3c7

def z1017 : W := mkw 0x00011044a0000000 0x0000441128000000 0x00e3f8fe70000000 0x0038fe3f9c000000

def z1018 : W := mkw 0x854ccb3155f5ab15 0x215332cc557d6ac5 0x7f5cc731fdff8f1e 0xdfd731cc7f7fe3c7

def z1019 : W := mkw 0x029601010a02d5b8 0x80a580404280b56e 0xff9f07018e07ffff 0xffe7c1c06381ffff

def z1020 : W := mkw 0x5bffb7ede0008311 0x16ffedfb780020c4 0x3bfffffff0000700 0x4efffffffc0001c0

def z1021 : W := mkw 0x17e8a6ba0f680ec0 0x45fa29ae83da03b0 0xafe0fffe0ff80fe0 0xebf83fff83fe03f8

def z1022 : W := mkw 0x1bffb5c5aa02d5b8 0x86ffed716a80b56e 0xfffffffffe07ffff 0xffffffffff81ffff

def z1023 : W := mkw 0x97faea280fb76200 0x65feba8a03edd880 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1024 : W := mkw 0x0a9715c5aa02d5b8 0x82a5c5716a80b56e 0xffbf3fcf8e07ffff 0xffefcff3e381ffff

def z1025 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x7fdfc731ffc7ff1f 0xdff7f1cc7ff1ffc7

def z1026 : W := mkw 0x9ffaec800fb76480 0xa7febb2003edd920 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1027 : W := mkw 0x5bffb7edea02d5b8 0x96ffedfb7a80b56e 0xfbfffffff207f0ff 0x3efffffffc81fc3f

def z1028 : W := mkw 0x056cc33955e58b15 0x415b30ce557962c5 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z1029 : W := mkw 0x014cc32150858115 0x005330c854216045 0x7f5cc731fc078f1e 0xdfd731cc7f01e3c7

def z1030 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x7ffcc7fffdc78f1e 0xdfff31ffff71e3c7

def z1031 : W := mkw 0x014c832145018311 0x005320c8514060c4 0x7f5cc731fc078f1e 0xdfd731cc7f01e3c7

def z1032 : W := mkw 0x5bfeb7ad6a02c590 0x96ffadeb5a80b164 0x037cff3e7c038702 0x40df3fcf9f00e1c0

def z1033 : W := mkw 0x7ab33cceaa1a74e8 0x9eaccf33aa869d3a 0x80a338ce023870e1 0x2028ce33808e1c38

def z1034 : W := mkw 0x5bfbb6ece0000000 0x16feedbb38000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1035 : W := mkw 0x5bffb7edea000000 0x16ffedfb7a800000 0x3ffffffffe000000 0x0fffffffff800000

def z1036 : W := mkw 0x014cc32155858315 0x005330c8556160c5 0x775cc701fdc7871e 0x5dd731c07f71e1c7

def z1037 : W := mkw 0x5ff226ba0f680ec0 0x57fc89ae83da03b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z1038 : W := mkw 0x5bffb7edea02c590 0x96ffedfb7a80b164 0xbffffffffe038fe2 0xefffffffff80e3f8

def z1039 : W := mkw 0x680517fff0489dfc 0x9a0145fffc12277f 0xc80007fff0000ffc 0xf20001fffc0003ff

def z1040 : W := mkw 0x956ce33155e58b15 0x255b38cc557962c5 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z1041 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x5b1cc731fc078f1e 0xd6c731cc7f01e3c7

def z1042 : W := mkw 0x4be517ede0000000 0x12f945fb78000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z1043 : W := mkw 0x00011056a0481868 0x00004415a812061a 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z1044 : W := mkw 0x5fffb7edef200000 0x17ffedfb7bc80000 0x3bfffffffc000000 0x0effffffff000000

def z1045 : W := mkw 0x014ccb3155d5ab15 0x005332cc55756ac5 0x7f5fff31fdc7ff1f 0xdfd7ffcc7f71ffc7

def z1046 : W := mkw 0x13fae8000a966000 0x04feba0002a59800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1047 : W := mkw 0x597fb7ede0000000 0x165fedfb78000000 0x187ffffff0000000 0x061ffffffc000000

def z1048 : W := mkw 0x068006ba0f680ec0 0x41a001ae83da03b0 0xaf8007fe0ff80fe0 0xebe001ff83fe03f8

def z1049 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x7fffff31fdc78f1e 0xdfffffcc7f71e3c7

def z1050 : W := mkw 0x0000023200480a40 0x0000008c80120290 0xace007fe03f80fe0 0xeb3801ff80fe03f8

def z1051 : W := mkw 0x5bffb7ede0008590 0x96ffedfb78002164 0x3bfffffff0000700 0x4efffffffc0001c0

def z1052 : W := mkw 0x53fab22c60000000 0x14feac8b18000000 0x037cf83e70000000 0x00df3e0f9c000000

def z1053 : W := mkw 0x0004410110848114 0x0001104044212045 0x7f1cc701fc078f1e 0xdfc731c07f01e3c7

def z1054 : W := mkw 0xdfffb7edef234000 0x37ffedfb7bc8d000 0x3ffffffffe07f003 0x0fffffffff81fc00

def z1055 : W := mkw 0x014d9365e5018311 0x005364d9794060c4 0x3bfffffffc038702 0x4effffffff00e1c0

def z1056 : W := mkw 0x080505c18a02d5b8 0x820141706280b56e 0xff1c07c18e07ffff 0xffc701f06381ffff

def z1057 : W := mkw 0x054006ba0f680ec0 0x415001ae83da03b0 0xaf4007fe0ff80fe0 0xebd001ff83fe03f8

def z1058 : W := mkw 0x597bb26ce0000000 0x165eec9b38000000 0x0063f83e70000000 0x0018fe0f9c000000

def z1059 : W := mkw 0x597fb36de0000000 0x165fecdb78000000 0x3b7fff3ff0000000 0x0edfffcffc000000

def z1060 : W := mkw 0x5bffb7ede00014a8 0x96ffedfb7800052a 0xbbfffffff00000e0 0x2efffffffc000038

def z1061 : W := mkw 0x5bffb7edea02c590 0x96ffedfb7a80b164 0x7ffffffffc078f1e 0xdfffffffff01e3c7

def z1062 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x03fffffe70000000 0x00ffffff9c000000

def z1063 : W := mkw 0x01499044a0000000 0x0052641128000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z1064 : W := mkw 0x9568e80005b52000 0x255a3a00016d4800 0x0000000001f80000 0x00000000007e0000

def z1065 : W := mkw 0x5ab725c98a02d5b8 0x96adc9726280b56e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z1066 : W := mkw 0x1169b044a0000000 0x045a6c1128000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1067 : W := mkw 0xa000481210df786c 0x280012048437de1b 0xc400000003fff8ff 0xb100000000fffe3f

def z1068 : W := mkw 0x480517ede0000000 0x120145fb78000000 0x0860fffff0000000 0x02183ffffc000000

def z1069 : W := mkw 0x07e8c8000fb52000 0x01fa320003ed4800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1070 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x3ffff831fffff003 0x0ffffe0c7ffffc00

def z1071 : W := mkw 0x03e006ba05480a40 0x00f801ae81520290 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z1072 : W := mkw 0xdffaec880fb76000 0x37febb2203edd800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1073 : W := mkw 0x06a006ba0a680ec0 0x41a801ae829a03b0 0xace007fe03f80fe0 0xeb3801ff80fe03f8

def z1074 : W := mkw 0x2001485290dc386c 0x08005214a4370e1b 0xd403000183fc78fd 0xb500c00060ff1e3f

def z1075 : W := mkw 0x5bffb7edea000480 0x16ffedfb7a800120 0xbbfffffff20000e0 0x2efffffffc800038

def z1076 : W := mkw 0x0bdf97e5e0000000 0x02f7e5f978000000 0x3bfffffff0000000 0x0efffffffc000000

def z1077 : W := mkw 0x869248000fb76000 0x21a4920003edd800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1078 : W := mkw 0x029605810a02c590 0x00a581604280b164 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z1079 : W := mkw 0x000d9145e0000000 0x0003645178000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z1080 : W := mkw 0x5a9fb5c5ea02d5b8 0x96a7ed717a80b56e 0xfffffffffe07ffff 0xffffffffff81ffff

def z1081 : W := mkw 0x5bffb36de0000000 0x16ffecdb78000000 0x33fff83ff0000000 0x0cfffe0ffc000000

def z1082 : W := mkw 0x00011044a0000000 0x0000441128000000 0x3ce3f8fff2047001 0x0f38fe3ffc811c00

def z1083 : W := mkw 0x014c832155018315 0x005320c8554060c5 0x431c0701fc03871e 0x50c701c07f00e1c7

def z1084 : W := mkw 0x5ab737ede0000000 0x16adcdfb78000000 0x38e3fffff0000000 0x0e38fffffc000000

def z1085 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0x8b6007fe0df80fe0 0xe2d801ff837e03f8

def z1086 : W := mkw 0x5bffb7ede002d138 0x96ffedfb7800b44e 0x7ffffffffc07ff1f 0xdfffffffff01ffc7

def z1087 : W := mkw 0x17f226ba0f680ec0 0x45fc89ae83da03b0 0xafe33ffe0ff80fe0 0xebf8cfff83fe03f8

def z1088 : W := mkw 0x516cb32d60008110 0x145b2ccb58002044 0x7f7cff3ffc078f1e 0xdfdf3fcfff01e3c7

def z1089 : W := mkw 0x97fae8001fb76004 0x25feba0007edd801 0x77fff801fffff01f 0x1dfffe007ffffc07

def z1090 : W := mkw 0x597eb32d60000000 0x165faccb58000000 0x007cf83e70000000 0x001f3e0f9c000000

def z1091 : W := mkw 0x240048121ffdbffd 0x4900120487ff6fff 0xc40000000fffffff 0xf100000003ffffff

def z1092 : W := mkw 0x0000100420000000 0x0000040108000000 0x28e0f8fe70000000 0x0a383e3f9c000000

def z1093 : W := mkw 0x5bffb7edef03c791 0x96ffedfb7bc0f1e4 0x3bfffffffc038702 0x4effffffff00e1c0

def z1094 : W := mkw 0x0004433155c58b15 0x000110cc557162c5 0x7f1c0731fdc78f1e 0xdfc701cc7f71e3c7

def z1095 : W := mkw 0xa400481215fd386c 0x29001204857f4e1b 0xc400000003fc78fd 0xb100000000ff1e3f

def z1096 : W := mkw 0x516cb32d65018311 0x145b2ccb594060c4 0x037cff3e7c038702 0x40df3fcf9f00e1c0

def z1097 : W := mkw 0x02a114cca0000000 0x00a8453328000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1098 : W := mkw 0x5bfbb6ece0000000 0x16feedbb38000000 0x33fff8fe70000000 0x0cfffe3f9c000000

def z1099 : W := mkw 0x97faeea80fb76680 0x65febbaa03edd9a0 0xbfffffc00fffffe3 0xeffffff003fffff8

def z1100 : W := mkw 0x5fffb7edea200000 0x17ffedfb7a880000 0x3bfffffff2380000 0x0efffffffc8e0000

def z1101 : W := mkw 0x781ff945f096f13c 0x9e07fe517c25bc4f 0x501ff801f007f01f 0x1407fe007c01fc07

def z1102 : W := mkw 0x5bfbb6ece0000000 0x16feedbb38000000 0x2be3fffe70000000 0x0af8ffff9c000000

def z1103 : W := mkw 0x014cc33150c48914 0x005330cc54312245 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z1104 : W := mkw 0x5bffb7ede0001028 0x16ffedfb7800040a 0xbbfffffff20070e1 0x2efffffffc801c38

def z1105 : W := mkw 0x5bffb7edea02c110 0x16ffedfb7a80b044 0x7ffffffffe07ff1f 0xdfffffffff81ffc7

def z1106 : W := mkw 0xa40048121ffffb7d 0x2900120487fffedf 0xc40000000fffffff 0xf100000003ffffff

def z1107 : W := mkw 0x068004920f680ec0 0x41a0012483da03b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z1108 : W := mkw 0x00011044a0001028 0x000044112800040a 0xb8e3f8fff20070e1 0x2e38fe3ffc801c38

def z1109 : W := mkw 0x914ceb3155d5ab15 0x24533acc55756ac5 0x7f5cff31fdc78f1e 0xdfd73fcc7f71e3c7

def z1110 : W := mkw 0xd568b22c65210000 0x355a2c8b19484000 0x0060f83e70000000 0x00183e0f9c000000

def z1111 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0xfc00000183fc78fd 0xbf00000060ff1e3f

def z1112 : W := mkw 0x57e8b6ac6f200680 0x55fa2dab1bc801a0 0x0360ff3e7c000700 0x40d83fcf9f0001c0

def z1113 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0xbfe307fe0ffc7fe1 0xeff8c1ff83ff1ff8

def z1114 : W := mkw 0x5bffb7edea025028 0x16ffedfb7a80940a 0xfffffffffe07f8ff 0xbfffffffff81fe3f

def z1115 : W := mkw 0x0004433150c48b15 0x000110cc543122c5 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z1116 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x171ff8000ffff003 0x05c7fe0003fffc00

def z1117 : W := mkw 0x200048121ade7cec 0x8800120486b79f3b 0xc400000003fc78fd 0xb100000000ff1e3f

def z1118 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0x4000000001fc701d 0x10000000007f1c07

def z1119 : W := mkw 0x000c810140008110 0x0003204050002044 0x7f1cc701fc078f1e 0xdfc731c07f01e3c7

def z1120 : W := mkw 0x5fffb7edef22c790 0xd7ffedfb7bc8b1e4 0x3bfffffffc038702 0x4effffffff00e1c0

def z1121 : W := mkw 0x13fae80005952000 0x04feba0001654800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1122 : W := mkw 0x028004800a000480 0x00a0012002800120 0xafe007fe0e000fe0 0xebf801ff838003f8

def z1123 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0xffe3fffffffc7ffd 0xfff8ffffffff1fff

def z1124 : W := mkw 0x0bdf97e5ea02d5b8 0x82f7e5f97a80b56e 0xfffffffffe07ffff 0xffffffffff81ffff

def z1125 : W := mkw 0x5bffb7ede0001028 0x16ffedfb7800040a 0x7bfffffff004701d 0x1efffffffc011c07

def z1126 : W := mkw 0x5008b22c60000000 0x14022c8b18000000 0x0000f83e70000000 0x00003e0f9c000000

def z1127 : W := mkw 0x2000481215dd3a6d 0x0800120485774e9b 0xc400000003fc78fd 0xb100000000ff1e3f

def z1128 : W := mkw 0x5bffb7ede002d5b8 0x96ffedfb7800b56e 0xfbfffffff007ffff 0xfefffffffc01ffff

def z1129 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0xbffc07fe0fff8fe2 0xefff01ff83ffe3f8

def z1130 : W := mkw 0x5bfbb6ecea0254a8 0x96feedbb3a80952a 0x80e3f8fe720070e1 0x2038fe3f9c801c38

def z1131 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x3ffffffffc000f00 0xcfffffffff0003c0

def z1132 : W := mkw 0x200048121fdffffd 0x8800120487f7ffff 0xc40000000fffffff 0xf100000003ffffff

def z1133 : W := mkw 0x00051145a0008110 0x0001445168002044 0x7ffffffffc078f1e 0xdfffffffff01e3c7

def z1134 : W := mkw 0x07e886ba0f690ec0 0x41fa21ae83da43b0 0xaffc07fe0ffb8fe2 0xebff01ff83fee3f8

def z1135 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x0b7cfffff0000000 0x02df3ffffc000000

def z1136 : W := mkw 0x97faea200fb76200 0x25feba8803edd880 0x37ffff000ffff703 0x4dffffc003fffdc0

def z1137 : W := mkw 0x97fae8005fb76005 0x25feba0017edd801 0x37fff8007ffff003 0x0dfffe001ffffc00

def z1138 : W := mkw 0x281fd945f097f13d 0x8a07f6517c25fc4f 0x501ff801f007f01f 0x1407fe007c01fc07

def z1139 : W := mkw 0x5bffb7ede5018311 0x16ffedfb794060c4 0x7ffffffffc078f1e 0xdfffffffff01e3c7

def z1140 : W := mkw 0x5bfeb7ad60000000 0x16ffadeb58000000 0x2bfcfffe70000000 0x0aff3fff9c000000

def z1141 : W := mkw 0x2400481215fc3a6c 0x49001204857f0e9b 0xc400000003fc78fd 0xb100000000ff1e3f

def z1142 : W := mkw 0x5a9334c4aa0254a8 0x96a4cd312a80952a 0x808338c0020070e1 0x2020ce3000801c38

def z1143 : W := mkw 0x840048121fffefd5 0x6100120487fffbf5 0xc40000000fffffff 0xf100000003ffffff

def z1144 : W := mkw 0x596db7ede00095b8 0x965b6dfb7800256e 0xc860fffff0000ffc 0xf2183ffffc0003ff

def z1145 : W := mkw 0x5168b22c60000000 0x145a2c8b18000000 0x30e3f83e70000000 0x0c38fe0f9c000000

def z1146 : W := mkw 0x5bffb7ede0008110 0x16ffedfb78002044 0x3bfffffffc038702 0x4effffffff00e1c0

def z1147 : W := mkw 0x054cc33355ed8b55 0x415330ccd57b62d5 0x7f5cc731fdff8f1e 0xdfd731cc7f7fe3c7

def z1148 : W := mkw 0x014cc10155858115 0x0053304055616045 0x7f5cc701fdc78f1e 0xdfd731c07f71e3c7

def z1149 : W := mkw 0xdbffb7ede0034000 0x36ffedfb7800d000 0x3bfffffff0038002 0x0efffffffc00e000

def z1150 : W := mkw 0x17faa0000f224000 0x05fea80003c89000 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1151 : W := mkw 0x5bffb7edea02d5b8 0x96ffedfb7a80b56e 0xfbfffffff2007ffd 0xfefffffffc801fff

def z1152 : W := mkw 0x0000001200480840 0x0000000480120210 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z1153 : W := mkw 0x000501418a02d5b8 0x800140506280b56e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z1154 : W := mkw 0x58133044a0000000 0x1604cc1128000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1155 : W := mkw 0x056cc33b55ed8b55 0x415b30ced57b62d5 0xfffcc7ffffff8ffe 0xffff31ffffffe3ff

def z1156 : W := mkw 0x20051157f048997d 0x08014455fc12265f 0xc80000fff00008fc 0xb200003ffc00023f

def z1157 : W := mkw 0x280517ffb0489ffc 0xca0145ffec1227ff 0xc80007fff0000ffc 0xf20001fffc0003ff

def z1158 : W := mkw 0x97faec800fb76480 0x25febb2003edd920 0xb7fff8c00ffff0e3 0x2dfffe3003fffc38

def z1159 : W := mkw 0x07e886ba0f680ec0 0x41fa21ae83da03b0 0xbffcc7fe0ff80fe0 0xefff31ff83fe03f8

def z1160 : W := mkw 0x014ccb3155d5ab15 0x005332cc55756ac5 0x7f5cc731ffffff1f 0xdfd731cc7fffffc7

def z1161 : W := mkw 0x2a9314c6aa0a54e8 0x8aa4c531aa82953a 0x808300ce020070e1 0x2020c03380801c38

def z1162 : W := mkw 0x4a9715c5ea02d5b8 0x92a5c5717a80b56e 0xff9f07c1fe07ffff 0xffe7c1f07f81ffff

def z1163 : W := mkw 0x2a964d931adefdfc 0x8aa59364c6b7bf7f 0xc71c07000fffffff 0xf1c701c003ffffff

def z1164 : W := mkw 0x0000100420000000 0x0000040108000000 0x3860f83ff0000000 0x0e183e0ffc000000

def z1165 : W := mkw 0x0004033150408b15 0x000100cc541022c5 0x4b1c0731fc038f1e 0xd2c701cc7f00e3c7

def z1166 : W := mkw 0x0148c23015c50a04 0x0052308c05714281 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z1167 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0xd0e3f8fff3fc70fd 0x3438fe3ffcff1c3f

def z1168 : W := mkw 0x014c833145408b10 0x005320cc515022c4 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z1169 : W := mkw 0x5bffb7ede0000480 0x16ffedfb78000120 0xbbfffffff0000fe0 0xeefffffffc0003f8

def z1170 : W := mkw 0x00011044a0001028 0x000044112800040a 0x78e3f8fff004701d 0x1e38fe3ffc011c07

def z1171 : W := mkw 0xa40048121fff7eec 0x6900120487ffdfbb 0xc40000000fffffff 0xf100000003ffffff

def z1172 : W := mkw 0x014c833155418b15 0x005320cc555062c5 0x7b5cc731fc038f1e 0xded731cc7f00e3c7

def z1173 : W := mkw 0x20015856b0dc386c 0x08005615ac370e1b 0xc8e3f8fff3f878fd 0xb238fe3ffcfe1e3f

def z1174 : W := mkw 0xdfffb7edef23d5b8 0xb7ffedfb7bc8f56e 0xfffffffffe07ffff 0xffffffffff81ffff

def z1175 : W := mkw 0x0560023a05680a40 0x4158008e815a0290 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z1176 : W := mkw 0x00011044a0000000 0x0000441128000000 0x1063f83ff0000000 0x0418fe0ffc000000

def z1177 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0xc000000001f808fc 0xb0000000007e023f

def z1178 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0xc0000000000478fd 0xb000000000011e3f

def z1179 : W := mkw 0x516cb32d60000000 0x145b2ccb58000000 0x107cf83ff0000000 0x041f3e0ffc000000

def z1180 : W := mkw 0x028006ba0a480ec0 0x40a001ae829203b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z1181 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0xbffff8c00ffff8e3 0xaffffe3003fffe38

def z1182 : W := mkw 0x97faea204fb76201 0x25feba8813edd880 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1183 : W := mkw 0x07e002320f680a40 0x01f8008c83da0290 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z1184 : W := mkw 0x014c833155418b15 0x005320cc555062c5 0x6f5c0731fdc38f1e 0xdbd701cc7f70e3c7

def z1185 : W := mkw 0xdfffb7ede5210000 0x37ffedfb79484000 0x3bfffffff0000000 0x0efffffffc000000

def z1186 : W := mkw 0x0a9705c18a02d5b8 0x82a5c1706280b56e 0xffff07ff8e07ffff 0xffffc1ffe381ffff

def z1187 : W := mkw 0x014cc33355cd8b55 0x005330ccd57362d5 0xff5cc731ffff8ffe 0xffd731cc7fffe3ff

def z1188 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0xf483000003fc78fd 0xbd20c00000ff1e3f

def z1189 : W := mkw 0x5bffb7ede0018111 0x16ffedfb78006044 0x3bfffffff0038002 0x0efffffffc00e000

def z1190 : W := mkw 0x53e9b6ece0000000 0x14fa6dbb38000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z1191 : W := mkw 0x00011044aa02d5b8 0x800044112a80b56e 0xfce3f8fffe07ffff 0xff38fe3fff81ffff

def z1192 : W := mkw 0x07e0048a0f2804c0 0x41f8012283ca0130 0xafe007ce0ff80fe0 0xebf801f383fe03f8

def z1193 : W := mkw 0xdfffb7edef23c311 0x37ffedfb7bc8f0c4 0x3bfffffffc038702 0x4effffffff00e1c0

def z1194 : W := mkw 0x00011044a0000000 0x0000441128000000 0x3ce3f8fff3f80000 0x0f38fe3ffcfe0000

def z1195 : W := mkw 0x9ffffdc5afb7f5b8 0xa7ffff716bedfd6e 0xffffffffffffffff 0xffffffffffffffff

def z1196 : W := mkw 0x02931044a0000000 0x00a4c41128000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z1197 : W := mkw 0x97faa8000f336000 0x25feaa0003ccd800 0x27ff38000ffbf003 0x09ffce0003fefc00

def z1198 : W := mkw 0x5008b00460000000 0x14022c0118000000 0x0060f83e70000000 0x00183e0f9c000000

def z1199 : W := mkw 0x97faeea80fb76000 0x25febbaa03edd800 0x37ffff000ffff003 0x0dffffc003fffc00

def z1200 : W := mkw 0x056006ba05680ec0 0x415801ae815a03b0 0xace007fe03f80fe0 0xeb3801ff80fe03f8

def z1201 : W := mkw 0x12b33044a0000000 0x04accc1128000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1202 : W := mkw 0x1168b00420000000 0x045a2c0108000000 0x0060f83e70000000 0x00183e0f9c000000

def z1203 : W := mkw 0x53fab22c6a024000 0x14feac8b1a809000 0x37fff83e7e07f003 0x0dfffe0f9f81fc00

def z1204 : W := mkw 0x5bffb7edea02d5b8 0x96ffedfb7a80b56e 0xfbfffffffc038ffe 0xfeffffffff00e3ff

def z1205 : W := mkw 0x07e006aa0f2806c0 0x41f801aa83ca01b0 0xa7e007ce0ff807e0 0x69f801f383fe01f8

def z1206 : W := mkw 0x014cc33155c58b15 0x005330cc557162c5 0x535cc731fdc7871e 0x54d731cc7f71e1c7

def z1207 : W := mkw 0x580db7ede0000000 0x16036dfb78000000 0x0800fffff0000000 0x02003ffffc000000

def z1208 : W := mkw 0x2a974dd390dc386c 0x0aa5d374e4370e1b 0xff9f07c183fc78fd 0xbfe7c1f060ff1e3f

def z1209 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x3ffffffff3f80000 0x0ffffffffcfe0000

def z1210 : W := mkw 0x22804c921adc3cec 0x08a0132486b70f3b 0xef8007c00ffc7ffd 0xfbe001f003ff1fff

def z1211 : W := mkw 0x901ae80000976000 0x2406ba000025d800 0x141ff80003fff003 0x0507fe0000fffc00

def z1212 : W := mkw 0x5169b26ce0000000 0x145a6c9b38000000 0x1063f83ff0000000 0x0418fe0ffc000000

def z1213 : W := mkw 0x5168b22c60000000 0x145a2c8b18000000 0x3860f83ff0000000 0x0e183e0ffc000000

def z1214 : W := mkw 0x2a974dd39fdffffd 0x8aa5d374e7f7ffff 0xff9f07c18fffffff 0xffe7c1f063ffffff

def z1215 : W := mkw 0x01411264a0000000 0x0050449928000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z1216 : W := mkw 0x53e8b6ac60000000 0x14fa2dab18000000 0x00e0f8fe70000000 0x00383e3f9c000000

def z1217 : W := mkw 0x5fffb7ede5200000 0x17ffedfb79480000 0x3bfffffff1f80000 0x0efffffffc7e0000

def z1218 : W := mkw 0x040006ba05680ec0 0x410001ae815a03b0 0x880007fe01f80fe0 0xe20001ff807e03f8

def z1219 : W := mkw 0x53ecb7ad60000000 0x14fb2deb58000000 0x3bfcfffff0000000 0x0eff3ffffc000000

def z1220 : W := mkw 0x5bffb7ede002d138 0x96ffedfb7800b44e 0xfffffffff207f8ff 0xbffffffffc81fe3f

def z1221 : W := mkw 0x07e006ba0f680ec0 0x41f801ae83da03b0 0x83e007fe0ff807e0 0x60f801ff83fe01f8

def z1222 : W := mkw 0x0a9314c4aa0254a8 0x82a4c5312a80952a 0xb8e3f8fff20070e1 0x2e38fe3ffc801c38

def z1223 : W := mkw 0x2568da3e75fd2a45 0x495a368f9d7f4a91 0x0060f83e71f80000 0x00183e0f9c7e0000

def z1224 : W := mkw 0x5bffb7edea0014a8 0x16ffedfb7a80052a 0xfffffffffe047ffd 0xffffffffff811fff

def z1225 : W := mkw 0x596db7ede0000000 0x165b6dfb78000000 0x38e3fffff0000000 0x0e38fffffc000000

def z1226 : W := mkw 0x53e8b22c60000000 0x14fa2c8b18000000 0x23e0f83e70000000 0x08f83e0f9c000000

def z1227 : W := mkw 0x5bffb7ede5000000 0x16ffedfb79400000 0x3ffffffffdc00000 0x0fffffffff700000

def z1228 : W := mkw 0x97faec800fb76000 0x25febb2003edd800 0x3fffffc00ffff003 0x0ffffff003fffc00

def z1229 : W := mkw 0x5bffb7edea024480 0x96ffedfb7a809120 0x3bfffffff0000000 0x0efffffffc000000

def z1230 : W := mkw 0x00051365e0000000 0x000144d978000000 0x38e3fffff0000000 0x0e38fffffc000000

def z1231 : W := mkw 0x07e11044af200000 0x01f844112bc80000 0x3fe3f8fffff80000 0x0ff8fe3ffffe0000

def z1232 : W := mkw 0x014cc11115c58914 0x0053304445716245 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z1233 : W := mkw 0x000cc10150858115 0x0003304054216045 0x531cc701fc07871e 0x54c731c07f01e1c7

def z1234 : W := mkw 0x516cb32d60000000 0x145b2ccb58000000 0x037cff3e70000000 0x00df3fcf9c000000

def z1235 : W := mkw 0x014ccb3355ddab55 0x005332ccd5776ad5 0xffffffffffffffff 0xffffffffffffffff

def z1236 : W := mkw 0x4001126ce0000000 0x1000449b38000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1237 : W := mkw 0x07f206ba0f680ec0 0x41fc81ae83da03b0 0xbfff07fe0ff80fe0 0xefffc1ff83fe03f8

def z1238 : W := mkw 0x2001485290dc386c 0x08005214a4370e1b 0xcc0000c183fc78fd 0xb300003060ff1e3f

def z1239 : W := mkw 0x080515c5a00095b8 0x820145716800256e 0xf8e3fffff0000ffc 0xfe38fffffc0003ff

def z1240 : W := mkw 0x2e974dd39ffefffc 0xcba5d374e7ffbfff 0xff9f07c18fffffff 0xffe7c1f063ffffff

def z1241 : W := mkw 0x5bffb7edea02c590 0x96ffedfb7a80b164 0x3ffffffffe07f703 0x4fffffffff81fdc0

def z1242 : W := mkw 0x2000481210dcbb7d 0x0800120484372edf 0xc400000003fc7ffd 0xf100000000ff1fff

def z1243 : W := mkw 0x956ceb3155f5ab15 0x255b3acc557d6ac5 0x7fffff31ffffff1f 0xdfffffcc7fffffc7

def z1244 : W := mkw 0xdfffb7edef234680 0x77ffedfb7bc8d1a0 0x3bfffffffc038702 0x4effffffff00e1c0

def z1245 : W := mkw 0x5bffb7edea0254a8 0x96ffedfb7a80952a 0xbffffffffe07f0e3 0x2fffffffff81fc38

def z1246 : W := mkw 0xb81ff945b097f13c 0xae07fe516c25fc4f 0x501ff801f007f01f 0x1407fe007c01fc07

def z1247 : W := mkw 0x2148ca3255dd2a45 0x0852328c95774a91 0x0040c03071f80000 0x0010300c1c7e0000

def z1248 : W := mkw 0xb01ff945f097f13d 0x2c07fe517c25fc4f 0x501ff801f007f01f 0x1407fe007c01fc07

def z1249 : W := mkw 0x516cb32d60000000 0x145b2ccb58000000 0x0860ff3ff0000000 0x02183fcffc000000

def z1250 : W := mkw 0xa40048121fff6844 0x2900120487ffda11 0x040000000ffff003 0x0100000003fffc00

def z1251 : W := mkw 0x000cc11150c58915 0x0003304454316245 0x7f5cc731fdc78f1e 0xdfd731cc7f71e3c7

def z1252 : W := mkw 0x5bffb7ede0024000 0x16ffedfb78009000 0x3bfffffff007f003 0x0efffffffc01fc00

def z1253 : W := mkw 0x9568e80005b52000 0x255a3a00016d4800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1254 : W := mkw 0x2000481210ddb97d 0x0800120484376e5f 0xc400000003fff8ff 0xb100000000fffe3f

def z1255 : W := mkw 0x07e006ba1f680ec4 0x41f801ae87da03b1 0xefe007fffff80ffc 0xfbf801fffffe03ff

def z1256 : W := mkw 0x000006ba00480ec0 0x400001ae801203b0 0x8c0007fe03f80fe0 0xe30001ff80fe03f8

def z1257 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0x8000000003f870e1 0x2000000000fe1c38

def z1258 : W := mkw 0xdffea7a94f23c590 0xb7ffa9ea53c8f164 0x031c07000c038702 0x40c701c00300e1c0

def z1259 : W := mkw 0x5bffb7ede0025028 0x96ffedfb7800940a 0x3bfffffff0007001 0x0efffffffc001c00

def z1260 : W := mkw 0x0eb705c18a22d5b8 0x83adc1706288b56e 0xffbf07c18e3fffff 0xffefc1f0638fffff

def z1261 : W := mkw 0x2000481210def97c 0x880012048437be5f 0xc400000003fff8ff 0xb100000000fffe3f

def z1262 : W := mkw 0x480517ede00095b8 0x920145fb7800256e 0xfce3fffff2047ffd 0xff38fffffc811fff

def z1263 : W := mkw 0x0004032140008110 0x000100c850002044 0x7f1c0731fc078f1e 0xdfc701cc7f01e3c7

def z1264 : W := mkw 0x056006ba05680ec0 0x415801ae815a03b0 0xaf6007fe0df80fe0 0xebd801ff837e03f8

def z1265 : W := mkw 0x97faa6ba0f6b4ec0 0x65fea9ae83dad3b0 0xbffffffe0ffb8fe2 0xefffffff83fee3f8

def z1266 : W := mkw 0xdeb33cccaa3274a8 0xb7accf332a8c9d2a 0x80a338ce023870e1 0x2028ce33808e1c38

def z1267 : W := mkw 0x0bf717eda0000000 0x02fdc5fb68000000 0x3bfffffff0000000 0x0efffffffc000000

def z1268 : W := mkw 0x5a9735c5aa02d5b8 0x96a5cd716a80b56e 0xff9f3fc18e07ffff 0xffe7cff06381ffff

def z1269 : W := mkw 0x955ae8000fb76000 0x2556ba0003edd800 0x375ff8000ffff003 0x0dd7fe0003fffc00

def z1270 : W := mkw 0x96b268000ab66000 0x25ac9a0002ad9800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1271 : W := mkw 0x7168fa3e75dd2a45 0x1c5a3e8f9d774a91 0x0060f83e71f80000 0x00183e0f9c7e0000

def z1272 : W := mkw 0x5168b6ac60000000 0x145a2dab18000000 0x0860fffe70000000 0x02183fff9c000000

def z1273 : W := mkw 0x06a006ba0f680ec0 0x41a801ae83da03b0 0x8ca007fe0ff80fe0 0xe32801ff83fe03f8

def z1274 : W := mkw 0x97fae8000fb76000 0x25feba0003edd800 0x137ff8000dfff003 0x04dffe00037ffc00

def z1275 : W := mkw 0x029304c08a0254a8 0x00a4c1302280952a 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z1276 : W := mkw 0x9eb725c18a22d5b8 0xa7adc9706288b56e 0xff9f07c18e07ffff 0xffe7c1f06381ffff

def z1277 : W := mkw 0x97faec880fb76000 0x25febb2203edd800 0x37fff8ce0ffff003 0x0dfffe3383fffc00

def z1278 : W := mkw 0x5168b22c60000000 0x145a2c8b18000000 0x337cf83e70000000 0x0cdf3e0f9c000000

def z1279 : W := mkw 0x0000100420000000 0x0000040108000000 0x30e3f83e70000000 0x0c38fe0f9c000000

def z1280 : W := mkw 0x056006ba0f680ec0 0x415801ae83da03b0 0x8c6007fe0ff80fe0 0xe31801ff83fe03f8

def z1281 : W := mkw 0x13fea7a940000000 0x04ffa9ea50000000 0x3bfffffff0000000 0x0efffffffc000000

def z1282 : W := mkw 0x080515c5a0000000 0x0201457168000000 0x38e3fffff0000000 0x0e38fffffc000000

def z1283 : W := mkw 0x5168b22c60000000 0x145a2c8b18000000 0x2b60ff3e70000000 0x0ad83fcf9c000000

def z1284 : W := mkw 0x5fffb7edef22d5b8 0x97ffedfb7bc8b56e 0xffffffffffffffff 0xffffffffffffffff

def z1285 : W := mkw 0x5bffb7ede0000000 0x16ffedfb78000000 0x137fff3ff0000000 0x04dfffcffc000000

def z1286 : W := mkw 0x480114cca0000000 0x1200453328000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1287 : W := mkw 0x5bfeb7ad60000000 0x16ffadeb58000000 0x33ffff3e70000000 0x0cffffcf9c000000

def z1288 : W := mkw 0x00051145a0000000 0x0001445168000000 0x3bfffffff0000000 0x0efffffffc000000

def z1289 : W := mkw 0x97f226ba0f6a4ec0 0x65fc89ae83da93b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z1290 : W := mkw 0x07e006ba0f6a4ec0 0x41f801ae83da93b0 0xafe007fe0fffffe3 0xebf801ff83fffff8

def z1291 : W := mkw 0x957ae80005b76000 0x255eba00016dd800 0x377ff8000dfff003 0x0ddffe00037ffc00

def z1292 : W := mkw 0x0012480000966000 0x0004920000259800 0x34fff80003fff003 0x0d3ffe0000fffc00

def z1293 : W := mkw 0x93fae80000976000 0x24feba000025d800 0x37fff80003fff003 0x0dfffe0000fffc00

def z1294 : W := mkw 0x03c006b20f480ec0 0x00f001ac83d203b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

def z1295 : W := mkw 0x27e04eba1ffc3eec 0x49f813ae87ff0fbb 0xc70007000ffc7ffd 0xf1c001c003ff1fff

def z1296 : W := mkw 0x2000481210dc386c 0x0800120484370e1b 0xe4e0000003fc78fd 0xb938000000ff1e3f

def z1297 : W := mkw 0x28055945b094b13c 0x8a0156516c252c4f 0x5003f801f004701d 0x1400fe007c011c07

def z1298 : W := mkw 0x53fbb26ce0000000 0x14feec9b38000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z1299 : W := mkw 0x0a9314c4a0000000 0x02a4c53128000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1300 : W := mkw 0x48051145e0000000 0x1201445178000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1301 : W := mkw 0x240048121afc3cec 0x4900120486bf0f3b 0xc400000003fc78fd 0xb100000000ff1e3f

def z1302 : W := mkw 0x5bedb7ede0000000 0x16fb6dfb78000000 0x2be0fffff0000000 0x0af83ffffc000000

def z1303 : W := mkw 0x0ff717ffaf6adff8 0xc3fdc5ffebdab7fe 0xffffffffffffffff 0xffffffffffffffff

def z1304 : W := mkw 0x2001485290dc386c 0x08005214a4370e1b 0xc48300c003fc78fd 0xb120c03000ff1e3f

def z1305 : W := mkw 0x03e006ba00480ec0 0x40f801ae801203b0 0xafe007fe03f80fe0 0xebf801ff80fe03f8

def z1306 : W := mkw 0x5bffb7ede0000680 0x56ffedfb780001a0 0x3bfffffff0000700 0x4efffffffc0001c0

def z1307 : W := mkw 0x0bf717edaa02d5b8 0x82fdc5fb6a80b56e 0xfffffffffe07ffff 0xffffffffff81ffff

def z1308 : W := mkw 0x08171145a002d138 0x8205c4516800b44e 0x501ff801f007f01f 0x1407fe007c01fc07

def z1309 : W := mkw 0x0161126ca0000000 0x0058449b28000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1310 : W := mkw 0x08171145a002d138 0x8205c4516800b44e 0x78fff8fff007f01f 0x1e3ffe3ffc01fc07

def z1311 : W := mkw 0x5fffb7edef200480 0x17ffedfb7bc80120 0xbffffffffff80fe0 0xeffffffffffe03f8

def z1312 : W := mkw 0x014cc33355cd8b55 0x005330ccd57362d5 0x7f7cc73ffdff8f1e 0xdfdf31cfff7fe3c7

def z1313 : W := mkw 0x029204800a02d5b8 0x80a481200280b56e 0xff9f07c00e07ffff 0xffe7c1f00381ffff

def z1314 : W := mkw 0x03e016ac20000000 0x00f805ab08000000 0x2be0fffe70000000 0x0af83fff9c000000

def z1315 : W := mkw 0x014cc33b55cd8b55 0x405330ced57362d5 0x7f5cc73ffdc78f1e 0xdfd731cfff71e3c7

def z1316 : W := mkw 0x054002320f680ec0 0x4150008c83da03b0 0xafe007fe0ff80fe0 0xebf801ff83fe03f8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z8,z5,z6]),(0,[z9,z7,z1,z2,z3,z5,z6]),(0,[z7,z10,z1,z2,z3,z5,z6]),(0,[z11,z7,z1,z12,z3,z5,z6]),(1,[z7,z1,z12,z13,z5,z6]),(0,[z14,z7,z1,z2,z15,z5,z6])],[(0,[z9,z16,z7,z2,z3,z5,z6]),(1,[z7,z1,z2,z3,z17,z6]),(0,[z7,z1,z2,z3,z5,z6,z18]),(0,[z7,z1,z2,z3,z5,z6,z19]),(0,[z9,z20,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z21,z6]),(0,[z7,z1,z2,z15,z3,z5,z22]),(0,[z23,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z24,z6]),(0,[z7,z1,z2,z25,z3,z26,z6])],[(1,[z7,z1,z2,z3,z5,z6]),(0,[z27,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z28,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z29,z6]),(0,[z30,z7,z1,z2,z3,z5,z6]),(0,[z23,z20,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z6,z31]),(0,[z7,z1,z2,z3,z32,z5,z6])],[(0,[z7,z1,z2,z3,z33,z5,z6]),(0,[z7,z34,z1,z2,z3,z5,z6]),(0,[z7,z2,z3,z35,z36,z5,z6]),(0,[z7,z1,z2,z37,z3,z36,z6]),(0,[z38,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z5,z6,z40]),(1,[z20,z7,z1,z2,z3,z6]),(0,[z41,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z42,z3,z5,z6])],[(0,[z16,z7,z2,z43,z3,z5,z6]),(0,[z44,z7,z1,z2,z3,z5,z6]),(0,[z7,z45,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z46,z6]),(0,[z7,z47,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z37,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z48,z6])],[(0,[z7,z1,z2,z3,z5,z6,z49]),(0,[z7,z1,z2,z3,z5,z6,z50]),(0,[z7,z51,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z5,z52,z6])],[(0,[z53,z7,z1,z54,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z55,z6]),(0,[z7,z1,z56,z2,z57,z3,z6]),(0,[z7,z1,z2,z3,z5,z58,z6]),(0,[z7,z59,z60,z2,z3,z5,z6]),(0,[z7,z1,z2,z61,z3,z26,z6]),(0,[z7,z1,z2,z5,z48,z6,z62])],[(0,[z63,z7,z1,z2,z3,z5,z6]),(0,[z64,z7,z1,z2,z3,z5,z6]),(0,[z7,z65,z1,z2,z3,z5,z6]),(0,[z7,z66,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z67])]],
   [[(0,[z68,z7,z1,z2,z3,z69,z6]),(0,[z7,z1,z2,z3,z70,z5,z6]),(0,[z7,z1,z2,z3,z39,z6,z71]),(0,[z7,z1,z2,z3,z26,z72,z6]),(1,[z7,z1,z2,z3,z5,z73]),(0,[z7,z1,z2,z74,z3,z5,z6]),(0,[z9,z7,z56,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z39,z75,z6]),(0,[z7,z1,z76,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z77]),(0,[z64,z20,z7,z1,z2,z3,z6])],[(0,[z78,z7,z1,z2,z15,z3,z5]),(0,[z7,z1,z2,z3,z79,z5,z6]),(0,[z7,z1,z2,z3,z5,z80,z6]),(0,[z7,z81,z1,z2,z3,z5,z6])],[(0,[z7,z82,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z83,z3,z5,z6]),(0,[z84,z7,z1,z2,z3,z5,z6]),(0,[z85,z7,z2,z3,z5,z86,z6]),(0,[z87,z7,z1,z2,z3,z5,z6])],[(0,[z7,z88,z1,z2,z3,z5,z6]),(0,[z7,z34,z56,z2,z3,z5,z6]),(0,[z7,z89,z1,z2,z3,z5,z6]),(0,[z7,z1,z90,z2,z3,z5,z6])],[(0,[z7,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z91,z2,z3,z26,z6]),(0,[z92,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z93,z94]),(0,[z7,z1,z2,z3,z95,z5,z6])],[(1,[z96,z1,z2,z3,z5,z6]),(0,[z14,z7,z1,z2,z57,z3,z6]),(0,[z97,z7,z1,z2,z3,z5,z6])],[(0,[z38,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z98,z5,z6])],[(0,[z7,z1,z2,z99,z3,z5,z6]),(0,[z7,z100,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z101,z3,z5,z6]),(0,[z102,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z103,z5,z6]),(0,[z104,z7,z1,z105,z3,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z106,z5,z6]),(0,[z7,z2,z74,z3,z5,z6,z94]),(0,[z107,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z3,z108,z6]),(0,[z7,z1,z2,z3,z5,z109,z6])],[(0,[z84,z1,z110,z2,z3,z5,z6]),(0,[z68,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z111,z5,z6]),(0,[z7,z1,z2,z3,z112,z5,z6]),(0,[z20,z7,z1,z2,z3,z26,z6])],[(0,[z20,z68,z7,z1,z2,z3,z6]),(0,[z78,z7,z1,z2,z3,z5,z71]),(0,[z7,z34,z1,z2,z57,z3,z6]),(0,[z7,z2,z43,z3,z5,z6,z94]),(0,[z7,z1,z2,z113,z3,z5,z6]),(0,[z7,z114,z115,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z3,z98,z6])],[(0,[z7,z1,z110,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z116,z5,z6]),(0,[z7,z117,z1,z2,z3,z26,z6]),(0,[z118,z7,z1,z2,z3,z5,z6])],[(0,[z78,z7,z1,z2,z3,z5,z72]),(0,[z7,z1,z2,z57,z3,z72,z6]),(1,[z7,z1,z2,z37,z3,z6]),(0,[z7,z1,z2,z3,z119,z5,z6])],[(0,[z7,z1,z2,z120,z3,z5,z6]),(0,[z7,z1,z121,z2,z3,z5,z6]),(0,[z7,z1,z122,z2,z3,z5,z6]),(0,[z7,z1,z76,z3,z5,z93,z6]),(0,[z7,z1,z123,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z124,z6]),(0,[z7,z2,z3,z5,z48,z124,z6])],[(0,[z53,z7,z1,z13,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z125]),(0,[z126,z7,z1,z2,z3,z5,z6]),(0,[z127,z1,z2,z3,z5,z39,z6]),(0,[z7,z1,z2,z3,z128,z26,z6]),(0,[z7,z1,z2,z3,z5,z129,z6]),(0,[z20,z7,z1,z2,z3,z130,z6])],[(0,[z7,z1,z2,z74,z57,z3,z6]),(0,[z7,z60,z1,z2,z3,z26,z6]),(0,[z7,z1,z76,z2,z57,z3,z6])]],
   [[(0,[z1,z110,z2,z3,z70,z5,z6]),(0,[z68,z7,z1,z2,z3,z29,z6]),(0,[z7,z1,z2,z3,z5,z6,z131]),(0,[z7,z1,z2,z3,z132,z5,z6])],[(1,[z7,z1,z2,z133,z3,z6]),(0,[z7,z117,z1,z2,z3,z134,z6]),(0,[z7,z135,z1,z2,z3,z5,z6])],[(0,[z7,z136,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z137,z3,z5,z6]),(0,[z7,z1,z2,z3,z138,z5,z6]),(0,[z85,z7,z2,z43,z3,z5,z6]),(0,[z7,z60,z2,z3,z5,z6,z94]),(0,[z7,z139,z1,z2,z3,z140,z6]),(0,[z14,z7,z1,z2,z3,z5,z62]),(0,[z7,z141,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6,z142]),(1,[z84,z1,z2,z3,z143,z6]),(0,[z20,z7,z1,z2,z3,z70,z6]),(0,[z7,z1,z144,z2,z3,z5,z6]),(0,[z7,z1,z2,z145,z3,z39,z6]),(0,[z146,z20,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z57,z3,z6,z147]),(0,[z7,z1,z2,z3,z148,z5,z6])],[(1,[z7,z1,z2,z3,z149,z6]),(0,[z150,z7,z1,z2,z3,z5,z6]),(0,[z7,z151,z1,z2,z3,z5,z6]),(0,[z152,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z54,z57,z3,z6]),(0,[z153,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z12,z2,z3,z39,z6]),(1,[z7,z1,z2,z15,z5,z48])],[(0,[z7,z1,z2,z3,z5,z154,z6]),(0,[z7,z1,z2,z3,z5,z6,z155]),(1,[z7,z1,z2,z3,z156,z6]),(0,[z157,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z158,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z159])],[(0,[z160,z7,z1,z2,z3,z5,z6]),(0,[z7,z161,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z162,z6]),(0,[z163,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z108,z5,z6]),(1,[z20,z7,z1,z2,z130,z6]),(0,[z7,z1,z164,z2,z3,z5,z6])]],
   [[(0,[z20,z7,z82,z1,z2,z3,z6]),(0,[z165,z7,z1,z2,z57,z3,z6]),(1,[z166,z7,z1,z3,z5,z6]),(0,[z9,z7,z51,z2,z3,z5,z6]),(0,[z7,z1,z2,z167,z3,z5,z6]),(0,[z7,z1,z2,z3,z39,z93,z6]),(0,[z7,z1,z2,z3,z26,z26,z6])],[(0,[z7,z1,z168,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z71]),(0,[z7,z1,z2,z2,z3,z39,z6])],[(0,[z169,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z170,z5,z6]),(0,[z7,z34,z1,z74,z3,z5,z6]),(0,[z171,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z172,z3,z5,z6]),(0,[z7,z1,z12,z2,z3,z173,z6]),(0,[z7,z1,z105,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z174,z48,z6])],[(0,[z165,z7,z1,z3,z5,z39,z6]),(0,[z175,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z176,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6,z177]),(0,[z7,z1,z2,z3,z5,z6,z178]),(0,[z7,z1,z2,z179,z3,z5,z6]),(0,[z7,z180,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z181,z3,z5,z6]),(0,[z182,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z12,z2,z36,z5,z6]),(0,[z7,z1,z2,z3,z26,z130,z6])],[(0,[z7,z1,z2,z3,z5,z183,z6]),(0,[z11,z165,z7,z1,z3,z5,z6]),(0,[z7,z60,z2,z3,z184,z5,z6])],[(0,[z185,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z186,z6]),(0,[z127,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z187,z5,z6])]],
   [[(0,[z188,z1,z91,z2,z3,z5,z6]),(0,[z189,z7,z1,z2,z57,z3,z6]),(1,[z7,z117,z2,z43,z5,z6]),(0,[z85,z7,z2,z3,z5,z22,z6]),(0,[z7,z1,z12,z2,z3,z5,z6]),(1,[z7,z2,z3,z5,z124,z6])],[(0,[z157,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z190,z6]),(0,[z7,z1,z2,z133,z3,z4,z6]),(0,[z7,z59,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z5,z191,z6]),(0,[z7,z1,z2,z3,z192,z5,z6]),(0,[z7,z193,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z194,z6]),(0,[z7,z1,z195,z2,z3,z5,z6])],[(0,[z1,z2,z28,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z26,z70,z6]),(0,[z7,z60,z1,z2,z3,z86,z6]),(0,[z7,z1,z2,z3,z5,z196,z6]),(0,[z157,z20,z7,z1,z2,z3,z6]),(1,[z197,z1,z2,z3,z5,z6])],[(0,[z7,z1,z198,z2,z3,z5,z6]),(0,[z16,z82,z1,z2,z3,z5,z6]),(0,[z199,z7,z1,z2,z3,z5,z6]),(0,[z200,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z201,z3,z5,z6]),(0,[z7,z1,z2,z3,z202,z5,z6]),(0,[z7,z1,z2,z3,z203,z5,z6]),(0,[z7,z1,z2,z3,z5,z204,z6]),(0,[z7,z1,z2,z3,z36,z39,z6])],[(0,[z7,z1,z2,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z205]),(0,[z7,z1,z2,z206,z3,z5,z6]),(0,[z200,z20,z7,z1,z2,z3,z6]),(0,[z7,z139,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z57,z3,z26,z6])],[(0,[z16,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z207,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z208]),(0,[z7,z114,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z5,z6,z209]),(1,[z7,z1,z210,z3,z5,z6])],[(0,[z211,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z212,z184,z6]),(0,[z7,z1,z3,z26,z5,z39,z6]),(0,[z7,z1,z2,z3,z5,z213,z6])],[(0,[z7,z1,z56,z2,z3,z39,z6]),(0,[z7,z214,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z215]),(0,[z7,z1,z2,z216,z3,z5,z6]),(1,[z7,z1,z2,z145,z3,z217])]],
   [[(0,[z7,z1,z2,z218,z3,z5,z6]),(0,[z9,z7,z2,z3,z108,z5,z6]),(0,[z7,z117,z1,z2,z3,z5,z219]),(0,[z7,z1,z2,z220,z3,z5,z6]),(0,[z7,z221,z1,z2,z3,z5,z6]),(0,[z7,z222,z1,z2,z3,z26,z6]),(1,[z7,z1,z2,z3,z6,z223])],[(0,[z7,z224,z1,z2,z3,z5,z6]),(0,[z7,z225,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z226,z3,z5,z6]),(1,[z7,z1,z2,z3,z69,z6]),(0,[z7,z1,z2,z3,z5,z227,z6]),(0,[z7,z1,z2,z3,z228,z5,z6]),(0,[z7,z229,z1,z2,z3,z5,z6]),(0,[z7,z114,z230,z2,z3,z5,z6]),(0,[z20,z7,z1,z2,z231,z3,z6]),(0,[z7,z1,z2,z57,z3,z130,z6]),(0,[z7,z1,z2,z57,z3,z232,z6])],[(0,[z233,z7,z1,z2,z3,z5,z6]),(0,[z234,z7,z1,z2,z3,z4,z5]),(0,[z7,z139,z1,z2,z3,z228,z6]),(0,[z11,z7,z1,z2,z3,z26,z6]),(0,[z235,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z236,z2,z3,z5,z6]),(0,[z7,z51,z34,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z149,z5,z6]),(0,[z7,z1,z2,z3,z237,z5,z6]),(0,[z238,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z239,z3,z5,z6]),(0,[z16,z1,z110,z2,z3,z5,z6]),(0,[z7,z1,z2,z240,z3,z5,z6]),(0,[z7,z51,z1,z2,z57,z3,z6]),(0,[z7,z197,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6,z241])],[(0,[z242,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z3,z70,z6]),(0,[z7,z1,z2,z3,z36,z5,z6]),(0,[z7,z1,z2,z243,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z244])],[(0,[z245,z7,z1,z2,z3,z5,z6]),(0,[z246,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z247]),(0,[z7,z248,z1,z2,z3,z5,z6])]],
   [[(0,[z249,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z250,z3,z5,z6]),(0,[z7,z1,z2,z3,z251,z5,z6]),(0,[z7,z56,z2,z43,z3,z5,z6]),(0,[z9,z7,z1,z2,z3,z39,z6])],[(0,[z252,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z3,z5,z6]),(0,[z253,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z254]),(0,[z255,z7,z1,z2,z3,z26,z6]),(0,[z256,z7,z1,z2,z3,z5,z6])],[(0,[z7,z257,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z258,z2,z3,z5,z6])],[(0,[z9,z188,z7,z2,z3,z5,z6]),(0,[z7,z1,z91,z2,z57,z3,z6]),(0,[z7,z34,z1,z2,z3,z39,z6]),(0,[z259,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z260,z3,z5,z6]),(0,[z20,z7,z1,z2,z3,z261,z6]),(0,[z7,z1,z2,z3,z5,z6,z262])],[(0,[z68,z1,z91,z2,z3,z5,z6]),(0,[z16,z7,z1,z2,z57,z3,z6]),(0,[z14,z0,z7,z1,z2,z3,z5]),(0,[z7,z1,z263,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z264,z5,z6]),(0,[z7,z114,z1,z2,z3,z265,z6])],[(0,[z7,z1,z3,z266,z4,z5,z6]),(0,[z7,z1,z2,z3,z69,z5,z6]),(0,[z20,z7,z1,z2,z3,z3,z6])],[(0,[z20,z7,z1,z2,z28,z3,z6]),(1,[z7,z1,z2,z3,z5,z267]),(0,[z7,z51,z2,z74,z3,z5,z6])],[(0,[z11,z53,z7,z1,z3,z5,z6]),(0,[z7,z51,z1,z2,z3,z149,z6]),(0,[z7,z1,z2,z268,z3,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z70,z39,z6]),(1,[z0,z1,z2,z3,z5,z72]),(0,[z7,z1,z2,z74,z3,z39,z6]),(1,[z7,z1,z2,z3,z24,z6]),(0,[z7,z1,z76,z2,z3,z39,z6]),(0,[z269,z7,z1,z2,z3,z39,z6]),(0,[z20,z7,z1,z2,z57,z3,z6]),(0,[z7,z270,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z271,z6]),(0,[z7,z1,z2,z3,z272,z5,z6]),(0,[z20,z7,z270,z1,z2,z3,z6]),(0,[z14,z7,z1,z2,z3,z5,z6])],[(0,[z7,z82,z1,z2,z3,z39,z6]),(0,[z7,z117,z1,z2,z57,z3,z6]),(0,[z14,z20,z7,z1,z2,z3,z6]),(0,[z20,z7,z1,z2,z3,z212,z6])],[(0,[z7,z273,z1,z2,z3,z4,z6]),(0,[z85,z7,z1,z2,z3,z5,z6])],[(0,[z7,z51,z1,z74,z3,z5,z6]),(0,[z7,z1,z2,z3,z274,z5,z6]),(0,[z85,z20,z7,z1,z2,z3,z6]),(1,[z7,z1,z3,z36,z39,z6]),(0,[z104,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z95,z39,z6]),(0,[z275,z7,z1,z2,z3,z5,z6])],[(0,[z188,z7,z91,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z276]),(0,[z0,z7,z1,z2,z3,z5,z6]),(0,[z20,z7,z1,z105,z2,z3,z6])],[(0,[z277,z7,z1,z2,z3,z5,z6]),(0,[z7,z278,z1,z2,z3,z5,z6]),(0,[z7,z60,z1,z2,z57,z3,z6]),(0,[z20,z7,z1,z2,z3,z6,z62])],[(0,[z7,z1,z2,z3,z5,z279,z6])]],
   [[(0,[z7,z1,z2,z3,z280,z5,z6]),(0,[z7,z1,z2,z3,z5,z72,z6]),(0,[z7,z1,z2,z3,z281,z5,z6])],[(0,[z7,z1,z2,z282,z3,z5,z6]),(0,[z7,z1,z2,z283,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z284,z6]),(0,[z20,z7,z1,z231,z3,z5,z6])],[(0,[z188,z7,z82,z2,z3,z5,z6]),(0,[z165,z1,z2,z28,z3,z5,z6]),(0,[z285,z7,z1,z2,z3,z5,z6]),(0,[z78,z7,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z286,z5,z6]),(0,[z7,z1,z2,z3,z26,z261,z6])],[(0,[z7,z1,z110,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z5,z287,z6]),(0,[z269,z7,z1,z2,z3,z5,z6]),(0,[z14,z7,z114,z1,z2,z3,z5]),(0,[z7,z1,z76,z2,z3,z5,z288]),(0,[z7,z1,z2,z3,z5,z6,z289]),(0,[z96,z1,z2,z3,z5,z93,z6]),(0,[z285,z20,z7,z1,z2,z3,z6])],[(0,[z7,z290,z1,z2,z3,z5,z6]),(0,[z0,z1,z110,z2,z3,z5,z6]),(0,[z20,z7,z1,z56,z2,z3,z6]),(0,[z291,z7,z1,z2,z3,z5,z6])],[(0,[z20,z7,z1,z2,z3,z4,z6]),(0,[z7,z117,z2,z43,z3,z5,z6])],[(0,[z20,z165,z7,z1,z2,z3,z6]),(0,[z292,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z140,z6]),(0,[z293,z7,z1,z2,z3,z5,z6]),(1,[z255,z7,z1,z2,z3,z6])],[(0,[z7,z1,z294,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z295,z6]),(0,[z7,z1,z2,z3,z5,z6,z296]),(0,[z7,z1,z2,z3,z297,z5,z6]),(0,[z7,z1,z2,z3,z298,z39,z6]),(0,[z7,z1,z2,z3,z5,z299,z6]),(0,[z7,z1,z2,z3,z5,z6,z147])]],
   [[(0,[z165,z1,z2,z3,z70,z5,z6]),(0,[z7,z1,z2,z133,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z300,z6]),(0,[z7,z301,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z54,z3,z5,z6]),(0,[z189,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z302,z3,z5,z6]),(0,[z85,z7,z34,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z86,z6,z217]),(0,[z7,z303,z1,z2,z3,z5,z6]),(0,[z7,z1,z105,z2,z57,z3,z6]),(0,[z7,z1,z2,z3,z5,z6,z304]),(0,[z7,z1,z2,z3,z5,z6,z305])],[(0,[z7,z306,z1,z2,z3,z5,z6]),(0,[z307,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z308,z6]),(0,[z309,z7,z1,z2,z3,z5,z6]),(0,[z7,z310,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z311,z5,z6]),(0,[z85,z7,z1,z2,z57,z3,z6])],[(0,[z165,z7,z1,z2,z3,z17,z6]),(0,[z312,z7,z1,z2,z3,z5,z6]),(0,[z313,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z314,z5,z6]),(0,[z104,z7,z1,z2,z57,z3,z6]),(0,[z7,z1,z2,z3,z26,z315,z6])],[(0,[z165,z7,z1,z2,z3,z5,z6]),(0,[z0,z7,z1,z2,z57,z3,z6]),(0,[z7,z1,z105,z3,z5,z39,z6]),(0,[z312,z20,z7,z1,z2,z3,z6]),(0,[z7,z316,z2,z145,z3,z5,z6])],[(0,[z7,z1,z2,z3,z17,z5,z6]),(0,[z200,z84,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z317,z3,z5,z6]),(0,[z7,z1,z2,z3,z318,z5,z6]),(0,[z7,z1,z2,z3,z26,z6,z62]),(0,[z7,z1,z2,z3,z319,z5,z6]),(0,[z7,z1,z210,z2,z3,z5,z6]),(0,[z20,z7,z1,z2,z145,z3,z6]),(0,[z320,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z321,z6]),(0,[z7,z1,z2,z3,z5,z322,z6]),(0,[z7,z1,z2,z323,z3,z5,z6]),(1,[z1,z2,z3,z324,z5,z6]),(0,[z7,z1,z2,z57,z3,z261,z6]),(0,[z7,z1,z2,z3,z325,z5,z6])],[(0,[z7,z1,z2,z3,z108,z39,z6]),(0,[z14,z7,z1,z2,z3,z5,z94]),(0,[z7,z1,z2,z3,z39,z6,z208]),(1,[z7,z1,z2,z25,z3,z6])]],
   [[(0,[z7,z1,z2,z326,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z327,z6]),(0,[z85,z7,z60,z2,z3,z5,z6]),(0,[z7,z1,z2,z328,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z329]),(0,[z7,z1,z2,z57,z3,z3,z6])],[(0,[z7,z1,z2,z3,z330,z5,z6]),(0,[z7,z1,z2,z331,z3,z5,z6]),(0,[z7,z1,z2,z57,z28,z3,z6]),(0,[z7,z332,z1,z2,z3,z5,z6]),(0,[z85,z7,z1,z2,z3,z5,z94]),(1,[z127,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z15,z3,z26,z6]),(0,[z7,z1,z2,z333,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z334,z6]),(0,[z7,z1,z2,z3,z5,z94,z288]),(0,[z7,z1,z2,z3,z298,z5,z6])],[(0,[z335,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z57,z3,z6]),(0,[z7,z1,z2,z15,z3,z5,z48]),(0,[z7,z1,z2,z3,z5,z6,z336])],[(0,[z189,z7,z1,z2,z3,z5,z6]),(0,[z7,z337,z1,z2,z3,z5,z6]),(0,[z85,z7,z2,z74,z3,z5,z6]),(0,[z7,z117,z1,z2,z108,z5,z6]),(0,[z7,z1,z2,z3,z338,z5,z6]),(0,[z7,z114,z1,z2,z3,z5,z93]),(0,[z7,z114,z1,z2,z57,z3,z6]),(0,[z7,z1,z2,z3,z5,z339,z6]),(0,[z340,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z341,z2,z3,z5,z6]),(0,[z189,z7,z1,z2,z28,z5,z6]),(0,[z189,z20,z7,z1,z2,z3,z6]),(0,[z200,z7,z1,z2,z3,z143,z6]),(0,[z7,z51,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z342,z3,z5,z6]),(0,[z7,z1,z12,z13,z3,z5,z6]),(0,[z7,z1,z2,z57,z3,z212,z6])],[(0,[z7,z1,z2,z3,z5,z6,z343]),(1,[z7,z1,z2,z3,z162,z6]),(0,[z7,z344,z1,z2,z3,z5,z6]),(0,[z7,z59,z1,z2,z3,z184,z6]),(0,[z345,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z212,z26,z6]),(0,[z7,z346,z1,z2,z57,z3,z6]),(1,[z7,z2,z347,z3,z5,z6])],[(0,[z165,z7,z1,z110,z3,z5,z6]),(0,[z7,z1,z2,z3,z348,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z71]),(0,[z7,z1,z2,z349,z3,z5,z6]),(0,[z7,z2,z43,z3,z108,z5,z6]),(0,[z7,z1,z2,z3,z5,z350,z6]),(0,[z7,z1,z2,z3,z5,z351,z6]),(0,[z7,z1,z2,z3,z5,z352,z6]),(0,[z127,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z57,z79,z5,z6])]],
   [[(0,[z20,z7,z1,z91,z2,z3,z6]),(0,[z353,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z324,z5,z6]),(0,[z7,z1,z2,z354,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z355,z6]),(0,[z7,z316,z1,z2,z3,z5,z6])],[(0,[z1,z110,z2,z54,z3,z5,z6]),(0,[z7,z51,z1,z2,z3,z5,z267]),(0,[z7,z117,z1,z2,z3,z274,z6]),(0,[z7,z1,z2,z13,z3,z5,z6]),(0,[z96,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z3,z6,z62])],[(0,[z188,z7,z1,z2,z3,z26,z6]),(1,[z7,z356,z1,z2,z3,z5]),(1,[z7,z1,z12,z3,z39,z6])],[(0,[z189,z1,z110,z2,z3,z5,z6]),(0,[z20,z7,z1,z2,z3,z143,z6]),(0,[z200,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z357,z3,z5,z6]),(0,[z7,z1,z2,z43,z3,z26,z6]),(0,[z7,z1,z2,z3,z5,z94,z217]),(0,[z7,z1,z13,z3,z36,z5,z6]),(0,[z7,z114,z1,z3,z5,z6,z288])],[(0,[z7,z1,z2,z3,z4,z26,z6]),(0,[z7,z358,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z359,z6]),(0,[z7,z1,z2,z360,z3,z5,z6]),(0,[z7,z1,z361,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z26,z362,z6]),(0,[z7,z1,z2,z25,z3,z5,z6]),(0,[z7,z1,z76,z2,z15,z3,z5])],[(0,[z16,z7,z1,z2,z3,z39,z6]),(1,[z7,z1,z2,z3,z183,z6]),(0,[z7,z1,z2,z3,z5,z130,z6])],[(0,[z7,z1,z2,z363,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z134,z6]),(0,[z7,z1,z2,z3,z364,z5,z6])],[(0,[z365,z7,z1,z2,z3,z5,z6]),(0,[z7,z366,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z367,z3,z5,z6]),(0,[z20,z53,z7,z1,z2,z3,z6]),(0,[z68,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z368]),(0,[z7,z1,z2,z3,z369,z108,z6]),(0,[z20,z7,z1,z2,z3,z86,z6])]],
   [[(0,[z7,z1,z2,z57,z3,z4,z6]),(0,[z7,z51,z1,z2,z3,z5,z6])],[(0,[z165,z1,z2,z3,z5,z6,z71]),(0,[z370,z7,z1,z2,z3,z5,z6]),(0,[z9,z371,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z61,z3,z5,z6]),(1,[z7,z1,z2,z3,z372,z6]),(0,[z14,z197,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z373])],[(0,[z7,z273,z1,z2,z3,z5,z6]),(0,[z200,z1,z2,z3,z70,z5,z6])],[(0,[z7,z117,z1,z2,z3,z39,z6]),(0,[z11,z7,z1,z2,z13,z5,z6]),(0,[z14,z374,z1,z2,z3,z5,z6]),(0,[z7,z375,z1,z2,z3,z5,z6])],[(0,[z376,z7,z1,z2,z3,z5,z6]),(0,[z377,z7,z1,z2,z3,z5,z6]),(0,[z378,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z379,z5,z6]),(0,[z380,z7,z1,z2,z3,z5,z6]),(0,[z381,z7,z1,z2,z3,z5,z6]),(0,[z34,z382,z1,z2,z3,z5,z6]),(0,[z383,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z384,z2,z3,z5,z6]),(0,[z20,z7,z1,z2,z3,z6,z288]),(2,[z7,z1,z231,z3,z6])],[(0,[z165,z0,z1,z2,z3,z5,z6]),(0,[z7,z51,z1,z2,z3,z5,z73]),(0,[z1,z2,z3,z324,z36,z5,z6]),(1,[z104,z7,z1,z3,z26,z6])],[(0,[z7,z1,z91,z2,z3,z5,z6]),(0,[z165,z16,z1,z2,z3,z5,z6]),(1,[z189,z1,z2,z4,z5,z6]),(0,[z385,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z386,z3,z5,z6]),(0,[z20,z7,z1,z2,z43,z3,z6]),(0,[z7,z60,z1,z2,z3,z39,z6]),(0,[z7,z1,z387,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z265,z6]),(1,[z374,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z388,z3,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z5,z389,z6]),(0,[z390,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z48,z6,z262])],[(0,[z7,z1,z2,z391,z3,z5,z6]),(0,[z309,z7,z1,z3,z70,z5,z6]),(0,[z7,z1,z115,z2,z3,z5,z6]),(0,[z7,z392,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z393,z6]),(0,[z7,z1,z2,z3,z26,z143,z6]),(0,[z7,z1,z2,z3,z39,z72,z6]),(0,[z7,z2,z3,z184,z5,z86,z6]),(0,[z7,z139,z2,z3,z5,z6,z94]),(0,[z20,z7,z1,z2,z3,z48,z6])],[(0,[z7,z1,z2,z3,z5,z394,z6]),(0,[z20,z7,z1,z2,z3,z36,z6]),(0,[z7,z1,z2,z260,z3,z39,z6])],[(0,[z7,z1,z395,z2,z3,z5,z6]),(0,[z20,z396,z7,z1,z2,z3,z6]),(0,[z20,z7,z1,z2,z3,z5,z6])],[(0,[z166,z7,z1,z3,z4,z5,z6]),(0,[z7,z397,z1,z2,z3,z5,z6]),(0,[z7,z1,z398,z2,z3,z5,z6]),(0,[z9,z7,z1,z2,z43,z5,z6]),(0,[z7,z59,z2,z3,z5,z86,z6]),(0,[z7,z399,z1,z2,z3,z26,z6]),(0,[z20,z20,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z400,z6])],[(0,[z68,z7,z1,z2,z3,z26,z6]),(0,[z7,z117,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z219]),(0,[z7,z1,z2,z3,z26,z86,z6]),(0,[z7,z1,z2,z401,z3,z5,z6]),(0,[z7,z114,z1,z2,z3,z364,z6]),(0,[z20,z7,z1,z2,z3,z6,z217]),(0,[z7,z1,z2,z3,z6,z223,z62])],[(0,[z7,z402,z1,z2,z3,z5,z6]),(0,[z7,z1,z403,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z404,z6]),(1,[z20,z7,z1,z231,z3,z6]),(0,[z7,z1,z2,z405,z57,z3,z6])]],
   [[(0,[z406,z7,z2,z3,z4,z5,z6]),(0,[z407,z7,z1,z2,z3,z5,z6]),(1,[z7,z139,z2,z3,z5,z94])],[(0,[z7,z1,z2,z3,z408,z5,z6]),(0,[z165,z7,z1,z54,z3,z5,z6]),(0,[z7,z1,z2,z3,z128,z5,z6]),(0,[z7,z1,z2,z409,z3,z5,z6]),(0,[z7,z1,z410,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z39,z295,z6]),(0,[z14,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z411,z5,z6]),(0,[z7,z1,z2,z3,z5,z412,z6])],[(0,[z7,z56,z2,z74,z3,z5,z6]),(0,[z7,z60,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z3,z6,z262])],[(0,[z7,z1,z2,z413,z3,z5,z6]),(0,[z7,z1,z2,z3,z414,z5,z6]),(0,[z85,z7,z1,z2,z3,z39,z6]),(1,[z1,z2,z3,z415,z39,z6]),(0,[z7,z1,z2,z3,z416,z26,z6]),(0,[z7,z114,z1,z76,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z417,z6]),(0,[z7,z1,z2,z3,z39,z6,z62]),(0,[z104,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z26,z6,z288]),(0,[z20,z7,z418,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z261,z6,z217])],[(0,[z419,z7,z1,z2,z3,z5,z6]),(0,[z0,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z420,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z156,z5,z6])],[(0,[z165,z84,z1,z2,z3,z5,z6]),(0,[z53,z7,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z57,z3,z143,z6]),(0,[z7,z1,z2,z3,z421,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z422])],[(0,[z7,z1,z2,z3,z5,z6,z423]),(0,[z7,z1,z2,z424,z3,z5,z6]),(0,[z7,z1,z2,z425,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z426]),(0,[z7,z1,z2,z427,z3,z6,z62])]],
   [[(0,[z7,z1,z428,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z429,z6]),(0,[z7,z1,z2,z430,z3,z5,z6]),(0,[z7,z1,z2,z145,z3,z26,z6]),(0,[z7,z1,z2,z431,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z432,z6])],[(0,[z1,z91,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z433,z5,z6])],[(0,[z16,z188,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z3,z86,z6])],[(0,[z434,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z266,z5,z6]),(0,[z7,z1,z2,z3,z435,z5,z6]),(1,[z7,z1,z2,z3,z436,z5]),(0,[z20,z7,z1,z2,z3,z6,z94]),(0,[z7,z1,z2,z3,z26,z5,z6]),(0,[z437,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z3,z438,z6])],[(1,[z7,z1,z2,z3,z29,z6]),(0,[z7,z439,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z440,z6]),(1,[z7,z60,z2,z3,z184,z6]),(1,[z7,z115,z2,z3,z5,z6]),(0,[z437,z20,z7,z1,z2,z3,z6])],[(0,[z7,z441,z1,z2,z3,z5,z6]),(0,[z234,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z442,z2,z3,z5,z6]),(0,[z20,z7,z1,z2,z3,z22,z6]),(0,[z7,z1,z2,z3,z5,z6,z443]),(0,[z7,z1,z2,z3,z5,z6,z444]),(0,[z7,z1,z105,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z415,z39,z6]),(0,[z7,z1,z2,z3,z26,z6,z217]),(0,[z7,z1,z2,z3,z5,z445,z6]),(0,[z7,z1,z2,z145,z3,z5,z261]),(0,[z7,z1,z2,z3,z5,z446,z6])],[(0,[z7,z447,z1,z2,z3,z5,z6]),(0,[z14,z7,z1,z2,z3,z5,z22]),(1,[z1,z2,z3,z415,z5,z6])],[(0,[z448,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z449,z5,z6]),(0,[z7,z1,z2,z3,z5,z450,z6]),(0,[z7,z1,z451,z2,z3,z5,z6]),(1,[z20,z7,z1,z2,z57,z6]),(0,[z7,z1,z2,z15,z5,z48,z6])]],
   [[(0,[z7,z1,z2,z3,z5,z452,z6]),(1,[z165,z7,z1,z3,z39,z6]),(0,[z85,z7,z1,z2,z3,z5,z22]),(0,[z345,z1,z2,z3,z36,z5,z6]),(0,[z7,z1,z2,z453,z3,z36,z6]),(0,[z104,z20,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z454,z26,z6]),(0,[z7,z1,z2,z57,z3,z6,z288]),(0,[z7,z1,z455,z2,z57,z3,z6]),(0,[z7,z1,z456,z2,z3,z5,z6])],[(0,[z7,z1,z2,z54,z3,z39,z6]),(0,[z7,z1,z2,z3,z5,z457,z6]),(0,[z7,z1,z2,z453,z3,z5,z6]),(0,[z7,z1,z2,z3,z39,z351,z6]),(1,[z7,z1,z2,z57,z79,z6]),(0,[z374,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z458,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z459,z5,z6]),(0,[z7,z1,z2,z460,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z461,z6]),(0,[z7,z1,z2,z57,z43,z3,z6]),(0,[z7,z1,z462,z2,z3,z5,z6]),(0,[z463,z7,z2,z3,z5,z48,z6]),(0,[z7,z1,z2,z3,z5,z261,z6])],[(0,[z7,z1,z2,z3,z5,z464,z6]),(0,[z7,z1,z2,z465,z3,z5,z6]),(1,[z7,z1,z2,z3,z5,z461]),(0,[z7,z1,z2,z3,z5,z466,z6])],[(0,[z165,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z5,z467,z6]),(0,[z14,z7,z1,z76,z2,z3,z5])],[(0,[z7,z1,z2,z3,z468,z5,z6]),(1,[z7,z1,z2,z3,z140,z6]),(1,[z14,z7,z1,z2,z5,z62])],[(0,[z7,z1,z2,z3,z469,z5,z6]),(0,[z7,z1,z2,z3,z436,z4,z5]),(0,[z7,z59,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z57,z3,z36,z6]),(0,[z7,z470,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z3,z299,z6]),(0,[z7,z1,z2,z347,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z471,z6]),(0,[z20,z7,z117,z1,z2,z3,z6]),(0,[z7,z1,z472,z2,z3,z5,z6]),(0,[z7,z139,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z39,z130,z6]),(0,[z7,z1,z2,z57,z3,z5,z6])]],
   [[(0,[z7,z1,z2,z473,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z474,z6]),(0,[z7,z1,z2,z3,z415,z5,z6]),(0,[z7,z114,z1,z2,z3,z5,z6]),(0,[z7,z114,z1,z2,z3,z5,z288])],[(0,[z104,z7,z1,z3,z36,z5,z6]),(1,[z127,z1,z2,z3,z39,z6]),(1,[z7,z1,z3,z26,z39,z6]),(0,[z7,z1,z475,z2,z3,z5,z6]),(0,[z7,z476,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z3,z6,z217])],[(0,[z7,z1,z2,z3,z5,z477,z6]),(0,[z7,z1,z2,z478,z3,z5,z6]),(0,[z7,z34,z1,z56,z3,z5,z6]),(0,[z7,z1,z2,z3,z26,z6,z94]),(0,[z11,z7,z1,z2,z36,z5,z6]),(0,[z7,z346,z1,z2,z3,z5,z6])],[(0,[z7,z222,z1,z2,z3,z5,z6])],[(1,[z68,z1,z2,z28,z5,z6]),(0,[z7,z1,z2,z3,z5,z479,z6]),(0,[z7,z1,z56,z2,z3,z26,z6]),(0,[z7,z1,z480,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z26,z22,z6]),(0,[z7,z1,z76,z2,z3,z299,z6])],[(0,[z7,z1,z2,z3,z5,z6,z481]),(0,[z7,z1,z2,z3,z5,z482,z6]),(0,[z483,z7,z1,z2,z3,z5,z6]),(0,[z11,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z15,z3,z5,z62]),(0,[z7,z1,z2,z3,z5,z6,z62])],[(0,[z7,z1,z484,z2,z3,z5,z6]),(0,[z485,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z486,z6]),(0,[z7,z487,z1,z2,z3,z5,z6])],[(0,[z166,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z488,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z489]),(0,[z313,z20,z7,z1,z2,z3,z6])]],
   [[(0,[z7,z1,z2,z490,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z491,z6]),(0,[z7,z1,z3,z70,z492,z5,z6])],[(0,[z165,z1,z2,z54,z3,z5,z6]),(0,[z7,z1,z493,z2,z3,z5,z6]),(0,[z7,z1,z2,z13,z3,z39,z6]),(0,[z494,z7,z1,z2,z3,z26,z6])],[(0,[z7,z1,z495,z2,z3,z5,z6]),(0,[z7,z1,z496,z2,z3,z5,z6])],[(0,[z0,z78,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z497,z5,z6]),(0,[z20,z0,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z184,z5,z6]),(0,[z7,z1,z2,z498,z57,z3,z6])],[(0,[z188,z7,z2,z43,z3,z5,z6]),(0,[z20,z16,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z6,z499]),(1,[z7,z1,z3,z266,z5,z6]),(0,[z255,z7,z1,z2,z3,z5,z6]),(0,[z7,z500,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z501,z3,z5,z6])],[(0,[z502,z7,z1,z2,z3,z5,z6]),(0,[z9,z7,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z39,z86,z6]),(0,[z7,z1,z2,z3,z184,z6,z217]),(0,[z255,z20,z7,z1,z2,z3,z6]),(0,[z7,z1,z503,z2,z3,z5,z6]),(0,[z14,z7,z1,z2,z3,z5,z48]),(0,[z14,z7,z1,z2,z5,z6,z62])],[(0,[z7,z1,z2,z3,z504,z5,z6]),(0,[z505,z7,z1,z2,z3,z5,z6]),(0,[z7,z139,z1,z2,z57,z3,z6]),(0,[z7,z1,z2,z57,z3,z6,z94]),(1,[z345,z1,z2,z3,z5,z6])],[(0,[z82,z1,z91,z2,z3,z5,z6]),(0,[z506,z7,z1,z2,z3,z5,z6]),(0,[z507,z7,z1,z2,z3,z5,z6]),(0,[z7,z508,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z28,z3,z26,z6]),(1,[z7,z34,z56,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z509,z6]),(0,[z7,z510,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z511,z3,z5,z6]),(1,[z7,z1,z2,z3,z26,z6]),(0,[z20,z7,z1,z210,z3,z5,z6])]],
   [[(1,[z7,z1,z2,z3,z512,z6]),(0,[z7,z1,z2,z3,z5,z6,z513]),(0,[z7,z34,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z514,z5,z6]),(0,[z7,z1,z2,z3,z5,z261,z94]),(0,[z7,z1,z2,z3,z5,z22,z93]),(0,[z7,z1,z2,z57,z3,z22,z6]),(0,[z20,z7,z1,z2,z5,z130,z6]),(0,[z515,z7,z1,z2,z3,z5,z6])],[(0,[z7,z516,z1,z2,z3,z5,z6]),(1,[z53,z7,z1,z3,z39,z6]),(0,[z0,z7,z1,z2,z15,z3,z5]),(0,[z517,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z518,z5,z6])],[(1,[z16,z82,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z519,z6]),(0,[z7,z1,z2,z520,z57,z3,z6])],[(0,[z7,z1,z2,z521,z3,z5,z6]),(0,[z7,z1,z2,z3,z522,z5,z6]),(0,[z85,z7,z139,z2,z3,z5,z6]),(1,[z11,z7,z1,z36,z5,z6]),(1,[z7,z230,z2,z3,z5,z6]),(0,[z7,z1,z2,z523,z3,z5,z6]),(0,[z7,z1,z2,z3,z524,z5,z6])],[(1,[z234,z7,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z5,z525,z6]),(0,[z11,z7,z1,z2,z57,z3,z6]),(0,[z7,z526,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z362,z6]),(0,[z527,z7,z1,z2,z3,z5,z6])],[(0,[z68,z7,z1,z2,z57,z3,z6]),(0,[z7,z1,z2,z74,z3,z26,z6]),(1,[z382,z1,z2,z3,z5,z6]),(0,[z528,z34,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z3,z228,z6]),(0,[z7,z139,z1,z2,z3,z5,z94]),(0,[z7,z1,z76,z2,z3,z26,z6])],[(1,[z406,z7,z2,z3,z5,z6]),(0,[z7,z1,z529,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z212,z5,z261])],[(0,[z7,z1,z91,z2,z3,z39,z6]),(0,[z7,z82,z1,z2,z3,z26,z6]),(0,[z84,z7,z1,z2,z3,z26,z6]),(0,[z7,z530,z1,z2,z3,z5,z6]),(0,[z7,z500,z1,z2,z3,z5,z6]),(0,[z20,z7,z1,z2,z3,z93,z6]),(0,[z7,z531,z1,z2,z3,z5,z6])]],
   [[(0,[z7,z117,z1,z2,z43,z5,z6]),(0,[z7,z1,z2,z532,z3,z5,z6])],[(1,[z7,z273,z1,z2,z3,z6]),(0,[z20,z7,z34,z1,z2,z3,z6]),(0,[z7,z1,z2,z533,z3,z5,z6]),(0,[z7,z1,z12,z2,z3,z534,z6])],[(0,[z189,z68,z1,z2,z3,z5,z6]),(0,[z0,z7,z1,z2,z3,z5,z71]),(0,[z7,z535,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z536,z5,z6]),(0,[z7,z1,z537,z2,z3,z5,z6]),(0,[z538,z7,z1,z2,z3,z5,z6]),(0,[z20,z7,z114,z1,z2,z3,z6])],[(0,[z7,z1,z2,z405,z3,z5,z6]),(0,[z20,z84,z7,z1,z2,z3,z6]),(0,[z539,z7,z1,z2,z3,z5,z6])],[(0,[z0,z7,z1,z2,z3,z5,z72]),(0,[z7,z1,z2,z3,z5,z6,z540]),(0,[z20,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z103,z26,z6])],[(0,[z16,z7,z91,z2,z3,z5,z6]),(0,[z53,z7,z1,z2,z57,z3,z6]),(0,[z541,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z427,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z542,z6]),(0,[z7,z1,z2,z3,z5,z543,z6]),(0,[z7,z1,z2,z544,z3,z5,z6]),(0,[z528,z7,z1,z2,z3,z5,z6]),(1,[z371,z1,z2,z3,z5,z6]),(0,[z7,z1,z545,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z546]),(0,[z7,z1,z2,z3,z547,z5,z6]),(1,[z7,z1,z2,z3,z265,z6])],[(0,[z7,z1,z548,z2,z3,z5,z6]),(0,[z7,z382,z1,z2,z3,z5,z6]),(0,[z549,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z550,z5,z6]),(0,[z104,z7,z1,z12,z3,z5,z6]),(0,[z7,z1,z2,z145,z57,z3,z6])]],
   [[(0,[z53,z7,z1,z3,z5,z39,z6]),(0,[z7,z1,z110,z2,z3,z26,z6]),(0,[z84,z1,z2,z3,z5,z143,z6]),(0,[z20,z7,z60,z1,z2,z3,z6]),(0,[z551,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z110,z2,z3,z512,z6]),(0,[z7,z1,z2,z3,z5,z6,z552]),(0,[z84,z7,z1,z2,z3,z70,z6]),(0,[z9,z7,z117,z2,z3,z5,z6]),(0,[z11,z7,z1,z2,z3,z156,z6]),(0,[z7,z1,z2,z3,z39,z450,z6]),(0,[z7,z1,z2,z145,z3,z212,z6])],[(0,[z16,z7,z82,z2,z3,z5,z6]),(0,[z7,z1,z2,z553,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z143,z6]),(0,[z554,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z555,z5,z6]),(0,[z7,z356,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z556,z5,z6]),(0,[z7,z1,z2,z3,z557,z5,z6]),(0,[z558,z7,z1,z2,z3,z5,z6]),(0,[z7,z559,z1,z2,z3,z5,z6]),(0,[z20,z7,z1,z2,z3,z6,z31]),(0,[z527,z7,z1,z2,z57,z3,z6])],[(0,[z7,z1,z560,z2,z3,z5,z6]),(0,[z20,z7,z59,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z212,z86,z6]),(0,[z7,z1,z2,z3,z39,z261,z6])],[(0,[z7,z1,z2,z3,z5,z561,z6]),(0,[z20,z7,z1,z2,z3,z79,z6]),(1,[z7,z1,z2,z3,z212,z261])],[(0,[z9,z85,z7,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z86,z6]),(0,[z7,z1,z2,z3,z26,z93,z6])],[(0,[z165,z1,z91,z2,z3,z5,z6]),(0,[z165,z7,z1,z2,z3,z183,z6]),(1,[z9,z7,z2,z108,z5,z6]),(0,[z7,z1,z2,z3,z5,z438,z6])]],
   [[(0,[z7,z1,z562,z2,z3,z5,z6]),(0,[z7,z563,z1,z2,z3,z5,z6]),(0,[z7,z371,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z564,z5,z6]),(0,[z463,z7,z1,z2,z3,z5,z6]),(0,[z7,z565,z1,z2,z3,z5,z6])],[(0,[z566,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z567,z5,z6]),(1,[z7,z1,z3,z492,z5,z6]),(0,[z7,z568,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z3,z569,z6]),(0,[z20,z7,z1,z2,z15,z3,z6])],[(0,[z570,z7,z1,z2,z3,z5,z6]),(0,[z20,z7,z1,z2,z3,z80,z6]),(0,[z20,z7,z1,z2,z57,z5,z6])],[(0,[z14,z78,z7,z1,z2,z3,z5]),(0,[z20,z7,z51,z1,z2,z3,z6]),(0,[z7,z1,z2,z571,z3,z5,z6]),(0,[z7,z1,z12,z2,z13,z5,z6]),(0,[z7,z1,z2,z3,z26,z39,z6])],[(0,[z7,z1,z2,z3,z5,z572,z6]),(0,[z7,z1,z2,z3,z4,z39,z6]),(0,[z7,z1,z2,z3,z5,z6,z6]),(0,[z78,z7,z1,z2,z57,z3,z6]),(0,[z7,z1,z2,z3,z108,z26,z6]),(1,[z7,z1,z2,z3,z5,z219]),(0,[z7,z1,z2,z3,z5,z6,z288]),(0,[z7,z1,z455,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z573,z6]),(1,[z78,z1,z2,z3,z5,z71]),(0,[z20,z7,z1,z2,z74,z3,z6]),(0,[z7,z1,z56,z2,z3,z116,z6]),(0,[z7,z59,z1,z2,z57,z3,z6]),(0,[z574,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z173,z6]),(0,[z7,z1,z105,z2,z3,z39,z6]),(1,[z20,z7,z1,z210,z3,z6])],[(0,[z16,z68,z1,z2,z3,z5,z6]),(0,[z575,z7,z1,z2,z3,z5,z6]),(1,[z309,z7,z1,z3,z5,z6]),(1,[z269,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z231,z3,z5,z6]),(0,[z7,z1,z2,z576,z57,z3,z6]),(0,[z7,z577,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z578,z5,z6]),(0,[z7,z1,z2,z579,z3,z5,z6]),(0,[z580,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z76,z2,z3,z569,z6]),(1,[z7,z1,z2,z231,z3,z6])]],
   [[(1,[z7,z1,z2,z3,z119,z5]),(1,[z7,z1,z2,z427,z3,z6])],[(0,[z7,z1,z2,z3,z5,z6,z581]),(0,[z7,z1,z2,z3,z212,z5,z6])],[(0,[z78,z1,z2,z3,z5,z6,z71]),(0,[z582,z7,z1,z2,z3,z5,z6]),(1,[z7,z1,z105,z3,z39,z6]),(0,[z7,z1,z2,z57,z3,z93,z6]),(0,[z7,z1,z2,z3,z372,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z583])],[(0,[z7,z1,z2,z3,z5,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z584]),(0,[z7,z1,z3,z36,z5,z39,z6]),(0,[z585,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z315,z5,z6])],[(0,[z7,z586,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z587,z5,z6]),(0,[z0,z1,z2,z3,z5,z72,z6]),(0,[z7,z51,z1,z2,z3,z162,z6]),(0,[z7,z1,z2,z498,z3,z39,z6]),(0,[z7,z588,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z26,z48,z6]),(0,[z7,z1,z2,z3,z26,z79,z6]),(0,[z7,z230,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z589,z6]),(0,[z7,z1,z2,z3,z5,z590,z6])],[(0,[z188,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z73,z6]),(0,[z7,z1,z12,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z591,z5,z6]),(0,[z7,z1,z2,z3,z5,z592,z6]),(0,[z7,z1,z2,z3,z5,z6,z217])],[(0,[z7,z1,z2,z3,z593,z5,z6]),(0,[z7,z1,z2,z43,z3,z5,z6]),(1,[z7,z1,z2,z3,z534,z6]),(0,[z157,z7,z1,z2,z3,z26,z6]),(1,[z7,z1,z2,z3,z174,z6]),(0,[z594,z7,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z595,z2,z3,z5,z6]),(0,[z7,z139,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z35,z5,z6]),(0,[z7,z1,z2,z57,z3,z39,z6])]],
   [[(0,[z20,z7,z1,z110,z2,z3,z6]),(0,[z200,z7,z1,z2,z3,z26,z6]),(1,[z7,z1,z2,z3,z116,z6]),(0,[z596,z7,z1,z2,z3,z5,z6]),(0,[z7,z356,z1,z2,z3,z36,z5]),(0,[z7,z114,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z5,z597,z6]),(0,[z598,z7,z1,z2,z3,z5,z6])],[(0,[z599,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z534,z5,z6]),(0,[z7,z1,z2,z2,z3,z26,z6])],[(0,[z16,z7,z1,z2,z3,z26,z6]),(0,[z7,z1,z600,z2,z3,z5,z6]),(0,[z7,z1,z2,z601,z3,z5,z6]),(1,[z1,z2,z3,z5,z602,z6]),(0,[z7,z1,z2,z3,z212,z5,z217])],[(0,[z7,z1,z603,z2,z3,z5,z6]),(0,[z7,z1,z604,z2,z3,z5,z6]),(0,[z7,z605,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z606]),(0,[z7,z1,z2,z3,z5,z607,z6]),(1,[z7,z59,z2,z3,z86,z6]),(0,[z608,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z212,z261,z6])],[(0,[z7,z1,z609,z2,z3,z5,z6]),(0,[z165,z7,z1,z13,z3,z5,z6]),(1,[z7,z2,z3,z610,z5,z6]),(0,[z9,z7,z1,z2,z57,z3,z6]),(0,[z7,z1,z2,z3,z5,z6,z611]),(0,[z574,z7,z1,z2,z57,z3,z6])],[(0,[z1,z91,z110,z2,z3,z5,z6]),(0,[z7,z1,z612,z2,z3,z5,z6]),(0,[z7,z1,z2,z613,z3,z5,z6]),(0,[z11,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z614,z5,z6]),(1,[z7,z316,z2,z3,z5,z6])],[(0,[z615,z7,z1,z2,z3,z5,z6]),(0,[z616,z7,z1,z2,z3,z5,z6]),(0,[z20,z7,z1,z503,z2,z3,z6]),(1,[z7,z1,z2,z57,z3,z6])],[(0,[z617,z7,z1,z2,z3,z5,z6]),(0,[z1,z110,z2,z28,z3,z5,z6]),(0,[z7,z2,z3,z610,z4,z5,z6]),(0,[z68,z1,z2,z28,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z261,z22]),(0,[z7,z1,z2,z498,z3,z5,z6]),(0,[z41,z7,z1,z2,z57,z3,z6])]],
   [[(0,[z7,z1,z2,z3,z5,z618,z6]),(0,[z20,z7,z1,z2,z13,z3,z6]),(0,[z7,z1,z2,z57,z3,z48,z6]),(0,[z7,z1,z2,z57,z3,z79,z6])],[(0,[z7,z1,z2,z3,z619,z5,z6]),(0,[z7,z1,z2,z3,z5,z620,z6]),(0,[z7,z1,z621,z2,z3,z5,z6]),(0,[z7,z1,z2,z622,z3,z5,z6])],[(0,[z7,z1,z623,z2,z3,z5,z6]),(0,[z200,z7,z1,z2,z3,z70,z6]),(0,[z20,z7,z1,z2,z3,z6,z71]),(0,[z7,z1,z2,z3,z5,z6,z94]),(0,[z7,z1,z2,z15,z3,z5,z94])],[(0,[z624,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z56,z2,z3,z509,z6]),(0,[z7,z1,z2,z3,z184,z39,z6]),(0,[z11,z7,z1,z2,z3,z24,z6]),(0,[z7,z1,z2,z3,z36,z26,z6]),(0,[z1,z2,z3,z415,z5,z39,z6]),(0,[z7,z418,z1,z2,z3,z5,z6])],[(0,[z188,z7,z1,z2,z57,z3,z6]),(0,[z625,z7,z1,z2,z3,z5,z6]),(0,[z189,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z70,z5,z143,z6]),(0,[z7,z139,z1,z2,z3,z5,z22]),(0,[z7,z1,z2,z3,z5,z22,z6]),(0,[z7,z1,z2,z3,z5,z22,z288]),(0,[z7,z1,z76,z2,z3,z5,z93]),(0,[z7,z1,z2,z3,z5,z602,z6]),(0,[z7,z1,z2,z57,z15,z3,z6])],[(0,[z104,z165,z7,z1,z3,z5,z6]),(0,[z7,z1,z626,z2,z3,z5,z6]),(0,[z7,z627,z1,z2,z3,z5,z6]),(0,[z628,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z629,z5,z6])],[(0,[z20,z188,z7,z1,z2,z3,z6]),(0,[z7,z82,z1,z2,z57,z3,z6]),(0,[z53,z7,z1,z2,z3,z39,z6]),(0,[z0,z68,z1,z2,z3,z5,z6]),(0,[z84,z7,z1,z2,z57,z3,z6]),(0,[z7,z1,z630,z2,z3,z5,z6]),(0,[z7,z1,z2,z520,z3,z5,z6]),(0,[z7,z1,z2,z3,z631,z5,z6]),(0,[z256,z7,z1,z2,z3,z26,z6])],[(1,[z188,z91,z2,z3,z5,z6]),(0,[z632,z7,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z3,z491,z6]),(0,[z20,z78,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z633,z3,z5,z6]),(0,[z7,z59,z1,z2,z3,z5,z350]),(0,[z7,z1,z2,z3,z634,z5,z6]),(1,[z7,z1,z231,z3,z5,z6]),(0,[z146,z7,z1,z2,z3,z5,z6])]],
   [[(0,[z7,z399,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z453,z3,z6]),(0,[z7,z1,z2,z635,z3,z5,z6])],[(0,[z68,z7,z1,z2,z3,z5,z6]),(0,[z636,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z637]),(0,[z7,z1,z2,z3,z5,z6,z638]),(0,[z7,z1,z2,z3,z639,z5,z6]),(0,[z11,z20,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z518,z39,z6])],[(0,[z7,z1,z640,z2,z3,z5,z6]),(0,[z68,z7,z1,z2,z28,z5,z6]),(0,[z7,z1,z2,z3,z641,z5,z6]),(0,[z7,z332,z1,z2,z3,z108,z6]),(0,[z7,z642,z1,z2,z3,z5,z6]),(1,[z7,z2,z3,z35,z5,z6])],[(1,[z528,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z6,z643]),(0,[z7,z1,z2,z3,z39,z143,z6]),(0,[z7,z644,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z22,z217])],[(1,[z7,z1,z2,z3,z509,z6]),(0,[z7,z1,z2,z3,z5,z75,z6]),(0,[z104,z7,z1,z3,z26,z5,z6]),(0,[z14,z7,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z416,z5,z6])],[(0,[z7,z1,z2,z3,z645,z5,z6]),(0,[z7,z1,z110,z2,z57,z3,z6]),(0,[z7,z646,z1,z2,z3,z5,z6]),(0,[z7,z1,z647,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z648,z5,z6])]],
   [[(0,[z7,z1,z2,z3,z5,z649,z6]),(0,[z650,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z651,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z652]),(0,[z85,z7,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z569,z5,z6])],[(0,[z53,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z436,z5,z6]),(0,[z7,z1,z2,z3,z26,z6,z71]),(0,[z20,z7,z1,z2,z3,z184,z6]),(0,[z104,z7,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z174,z5,z6])],[(0,[z7,z1,z2,z653,z3,z5,z6]),(0,[z0,z7,z1,z2,z3,z26,z6]),(0,[z11,z7,z1,z3,z36,z5,z6]),(0,[z7,z1,z2,z3,z39,z39,z6]),(0,[z396,z7,z1,z2,z3,z5,z6])],[(0,[z406,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z492,z5,z6]),(0,[z9,z7,z2,z3,z5,z6,z94]),(0,[z7,z59,z1,z2,z3,z5,z546]),(0,[z7,z2,z3,z5,z22,z6,z94]),(0,[z654,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z145,z3,z5,z6])],[(0,[z7,z59,z1,z2,z3,z86,z6])],[(0,[z7,z655,z1,z2,z3,z5,z6]),(0,[z656,z7,z1,z2,z3,z5,z6]),(0,[z78,z7,z1,z2,z3,z39,z6]),(0,[z20,z7,z1,z12,z2,z3,z6]),(0,[z7,z1,z2,z145,z3,z6,z217])],[(0,[z7,z657,z1,z2,z3,z5,z6]),(0,[z189,z165,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z658,z3,z5,z6]),(0,[z7,z1,z659,z2,z3,z5,z6]),(0,[z7,z34,z2,z3,z5,z6,z94]),(0,[z9,z7,z1,z2,z108,z5,z6]),(0,[z7,z1,z2,z3,z369,z5,z6]),(0,[z7,z2,z3,z5,z86,z6,z94]),(0,[z660,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z39,z6,z288])],[(0,[z661,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z662,z6]),(0,[z7,z60,z1,z2,z3,z184,z6]),(0,[z7,z1,z2,z3,z5,z663,z6]),(0,[z7,z1,z2,z3,z119,z36,z5])]],
   [[(0,[z16,z1,z2,z3,z4,z5,z6]),(0,[z53,z1,z110,z2,z3,z5,z6]),(0,[z7,z1,z110,z2,z3,z491,z6]),(1,[z7,z1,z2,z3,z134,z6]),(1,[z7,z1,z2,z3,z5,z350]),(0,[z7,z1,z2,z498,z13,z3,z6]),(1,[z7,z1,z2,z3,z364,z6]),(0,[z20,z7,z1,z210,z2,z3,z6])],[(0,[z664,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z665]),(0,[z7,z1,z2,z3,z26,z191,z6]),(1,[z463,z7,z2,z3,z5,z6])],[(0,[z189,z7,z1,z2,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z666,z6]),(1,[z7,z1,z2,z498,z3,z6]),(0,[z7,z1,z2,z667,z3,z5,z6]),(0,[z7,z2,z145,z347,z3,z5,z6])],[(0,[z7,z1,z2,z3,z454,z5,z6]),(0,[z7,z1,z2,z3,z668,z5,z6]),(1,[z7,z559,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z13,z3,z6]),(0,[z7,z1,z2,z3,z39,z48,z6]),(0,[z20,z7,z1,z76,z2,z3,z6])],[(0,[z53,z7,z1,z110,z3,z5,z6]),(0,[z7,z1,z2,z669,z3,z5,z6]),(0,[z7,z114,z1,z2,z15,z3,z5]),(0,[z7,z1,z2,z145,z3,z5,z217])],[(0,[z7,z1,z2,z3,z670,z5,z6]),(0,[z7,z1,z2,z57,z3,z6,z71]),(0,[z7,z1,z671,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z672,z6]),(1,[z7,z1,z2,z3,z274,z6]),(0,[z7,z673,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z26,z6,z209])],[(0,[z7,z1,z2,z54,z3,z26,z6]),(0,[z104,z53,z7,z1,z3,z5,z6]),(0,[z1,z110,z2,z3,z5,z6,z71]),(0,[z68,z1,z2,z3,z5,z6,z71]),(0,[z171,z7,z1,z2,z57,z3,z6])],[(0,[z7,z1,z1,z2,z3,z5,z6]),(1,[z200,z1,z2,z3,z70,z6]),(0,[z7,z1,z2,z3,z39,z6,z217]),(0,[z674,z7,z1,z2,z3,z5,z6]),(1,[z7,z114,z1,z3,z5,z288])]],
   [[(0,[z7,z1,z675,z2,z3,z5,z6]),(0,[z676,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z677,z5,z6]),(0,[z7,z1,z2,z3,z5,z678,z6]),(0,[z78,z7,z1,z2,z3,z5,z6]),(0,[z9,z107,z1,z2,z3,z5,z6]),(1,[z7,z332,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z26,z184,z6])],[(0,[z165,z7,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z512,z5,z6]),(0,[z679,z7,z1,z2,z3,z5,z6]),(0,[z680,z7,z1,z2,z3,z5,z6]),(0,[z7,z59,z1,z2,z3,z5,z6]),(0,[z7,z1,z681,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z6,z223])],[(1,[z107,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z3,z369,z6]),(0,[z7,z1,z2,z3,z5,z682,z6]),(0,[z7,z1,z2,z576,z3,z5,z6])],[(0,[z1,z2,z3,z5,z93,z602,z6]),(0,[z683,z7,z1,z2,z3,z5,z6])],[(1,[z165,z1,z54,z3,z5,z6]),(0,[z7,z684,z1,z2,z3,z5,z6]),(1,[z7,z1,z2,z3,z5,z546]),(0,[z7,z1,z12,z2,z57,z3,z6]),(0,[z7,z1,z2,z15,z3,z39,z6]),(0,[z7,z1,z3,z5,z93,z6,z288])],[(0,[z7,z1,z2,z3,z5,z685,z6]),(0,[z20,z7,z1,z2,z3,z108,z6]),(0,[z7,z1,z686,z2,z3,z5,z6]),(0,[z157,z7,z1,z2,z57,z3,z6])],[(0,[z7,z1,z2,z687,z3,z5,z6]),(0,[z7,z688,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z93,z6]),(0,[z7,z1,z2,z57,z3,z372,z6])],[(0,[z165,z53,z1,z2,z3,z5,z6]),(0,[z20,z7,z1,z2,z54,z3,z6]),(0,[z7,z1,z2,z28,z3,z39,z6]),(0,[z200,z7,z1,z2,z57,z3,z6]),(0,[z1,z2,z3,z5,z72,z6,z71]),(0,[z7,z689,z1,z2,z3,z5,z6]),(0,[z7,z51,z1,z56,z3,z5,z6]),(0,[z7,z1,z56,z2,z3,z5,z6]),(0,[z7,z690,z1,z2,z3,z5,z6]),(0,[z7,z1,z12,z3,z5,z39,z6]),(0,[z7,z1,z2,z79,z5,z130,z6])]],
   [[(0,[z7,z1,z2,z3,z5,z6,z267]),(0,[z255,z7,z1,z2,z13,z3,z6])],[(0,[z7,z1,z2,z3,z5,z6,z691]),(0,[z189,z7,z1,z2,z3,z26,z6]),(0,[z84,z7,z1,z2,z3,z143,z6]),(0,[z20,z7,z1,z2,z3,z72,z6]),(0,[z7,z1,z2,z3,z212,z39,z6]),(0,[z7,z1,z2,z3,z26,z338,z6]),(0,[z7,z1,z2,z3,z5,z6,z692])],[(0,[z693,z7,z1,z2,z3,z5,z6]),(0,[z7,z559,z2,z3,z36,z5,z6])],[(0,[z7,z1,z2,z3,z694,z5,z6]),(0,[z20,z7,z139,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z6,z695]),(0,[z7,z1,z2,z3,z5,z39,z6])],[(0,[z494,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z610,z5,z6]),(0,[z7,z51,z2,z43,z3,z5,z6]),(0,[z696,z7,z1,z2,z3,z5,z6]),(0,[z697,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z3,z184,z6]),(0,[z7,z1,z2,z3,z39,z6,z94]),(1,[z7,z1,z2,z3,z173,z6]),(0,[z7,z588,z1,z2,z3,z39,z6]),(1,[z7,z1,z76,z3,z5,z93]),(0,[z7,z1,z698,z2,z3,z5,z6])],[(0,[z188,z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z5,z699,z6]),(1,[z85,z7,z2,z3,z5,z22])],[(0,[z7,z1,z2,z3,z5,z6,z700]),(1,[z7,z51,z74,z3,z5,z6]),(0,[z7,z1,z2,z43,z3,z39,z6]),(0,[z7,z1,z2,z701,z3,z5,z6]),(0,[z7,z1,z2,z3,z39,z22,z6]),(0,[z7,z1,z2,z13,z3,z26,z6]),(0,[z702,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z79,z39,z6]),(0,[z233,z7,z1,z2,z57,z3,z6])],[(0,[z703,z7,z1,z2,z3,z5,z6]),(0,[z84,z7,z1,z2,z3,z39,z6]),(0,[z7,z704,z1,z2,z3,z5,z6]),(0,[z7,z117,z1,z2,z3,z5,z461]),(0,[z7,z1,z2,z3,z5,z705,z6]),(0,[z706,z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z232,z5,z6]),(0,[z7,z1,z2,z15,z3,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z7,z1,z2,z707,z3,z6]),(0,[z7,z1,z2,z3,z5,z708]),(0,[z7,z1,z709,z3,z266,z6]),(0,[z78,z7,z1,z231,z3,z6]),(0,[z7,z1,z2,z3,z6,z710]),(0,[z96,z1,z2,z57,z3,z6])],[(0,[z20,z7,z1,z2,z3,z708])],[(0,[z1,z2,z28,z348,z5,z6]),(0,[z7,z1,z2,z3,z156,z6]),(0,[z7,z1,z2,z711,z3,z6]),(0,[z7,z1,z3,z5,z93,z712])],[(0,[z7,z2,z713,z108,z5,z6]),(0,[z20,z7,z1,z2,z360,z6]),(0,[z7,z1,z2,z714,z3,z6]),(0,[z20,z7,z1,z2,z130,z6]),(0,[z7,z1,z2,z3,z715,z6])],[(0,[z0,z1,z2,z3,z26,z72]),(0,[z7,z1,z716,z3,z5,z6])],[(0,[z7,z1,z2,z3,z717,z6]),(0,[z7,z1,z2,z3,z718,z6]),(0,[z1,z2,z3,z26,z719,z6])],[(0,[z16,z720,z2,z3,z5,z6]),(0,[z7,z1,z622,z3,z39,z6])],[(0,[z78,z197,z1,z2,z3,z5])],[(0,[z78,z1,z2,z3,z5,z721]),(0,[z7,z1,z2,z3,z722,z6]),(0,[z7,z60,z2,z3,z207,z6]),(0,[z7,z1,z2,z723,z3,z6]),(0,[z20,z7,z1,z724,z3,z6])],[(0,[z7,z1,z2,z5,z6,z725]),(0,[z7,z1,z2,z3,z5,z726]),(0,[z7,z117,z2,z43,z5,z219]),(0,[z7,z1,z2,z3,z727,z6]),(0,[z7,z1,z90,z3,z26,z6])],[(0,[z356,z1,z2,z3,z324,z5]),(0,[z20,z7,z1,z728,z3,z6]),(0,[z7,z1,z231,z729,z3,z6])],[(0,[z68,z1,z2,z57,z28,z6]),(0,[z20,z7,z51,z74,z3,z6]),(0,[z383,z7,z1,z2,z57,z6]),(0,[z7,z1,z3,z26,z318,z6]),(1,[z7,z1,z2,z730,z6])],[(0,[z7,z1,z2,z3,z5,z731]),(0,[z7,z2,z3,z5,z124,z6])],[(0,[z7,z732,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z733,z6]),(0,[z1,z2,z453,z3,z324,z6])],[(0,[z734,z7,z1,z2,z3,z6]),(0,[z7,z1,z12,z231,z3,z6]),(0,[z7,z2,z3,z5,z735,z6])],[(0,[z720,z91,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z364,z6]),(0,[z736,z7,z1,z2,z39,z6]),(0,[z7,z737,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z738,z6])]],
   [[(0,[z7,z1,z2,z739,z3,z6]),(0,[z9,z7,z2,z713,z5,z6]),(0,[z7,z1,z12,z3,z740,z6]),(0,[z7,z1,z2,z3,z6,z741])],[(0,[z7,z1,z2,z3,z742,z6]),(0,[z743,z1,z2,z3,z26,z6]),(0,[z7,z1,z210,z231,z3,z6])],[(0,[z7,z744,z2,z3,z5,z6])],[(0,[z166,z7,z1,z57,z3,z6]),(0,[z7,z2,z3,z5,z745,z6]),(0,[z200,z7,z1,z3,z492,z6]),(0,[z7,z1,z2,z145,z3,z217])],[(0,[z7,z1,z2,z3,z5,z746]),(0,[z7,z1,z747,z2,z3,z6]),(0,[z7,z1,z2,z3,z274,z6]),(0,[z1,z2,z3,z719,z5,z6]),(0,[z7,z193,z1,z3,z26,z6])],[(0,[z7,z1,z2,z3,z748,z6]),(0,[z7,z1,z2,z749,z3,z6]),(0,[z20,z7,z1,z750,z3,z6])],[(0,[z751,z7,z1,z2,z5,z6]),(0,[z166,z7,z273,z1,z3,z6]),(0,[z7,z1,z2,z3,z752,z6]),(0,[z200,z1,z2,z3,z70,z6]),(0,[z269,z7,z1,z231,z3,z6])],[(0,[z20,z16,z82,z2,z3,z6]),(0,[z165,z1,z3,z415,z5,z6]),(0,[z7,z3,z35,z36,z39,z6]),(0,[z753,z7,z1,z2,z3,z6]),(0,[z7,z1,z231,z13,z3,z6])],[(0,[z7,z1,z2,z3,z754,z6]),(0,[z7,z1,z2,z3,z755,z6]),(0,[z7,z1,z2,z3,z756,z6]),(0,[z14,z7,z1,z2,z223,z62])],[(0,[z7,z1,z2,z3,z757,z6]),(0,[z7,z1,z2,z3,z758,z6]),(0,[z7,z1,z2,z3,z759,z6]),(0,[z7,z1,z231,z3,z6,z71])],[(0,[z7,z1,z2,z3,z760,z6]),(0,[z7,z1,z2,z3,z761,z6]),(0,[z11,z7,z1,z762,z5,z6]),(0,[z269,z7,z1,z2,z48,z6]),(0,[z14,z20,z7,z1,z2,z62])],[(0,[z166,z7,z1,z133,z3,z6]),(0,[z7,z1,z3,z5,z6,z763]),(0,[z269,z7,z1,z2,z36,z6])],[(0,[z7,z1,z2,z764,z5,z6]),(0,[z7,z1,z12,z13,z39,z6]),(0,[z1,z2,z3,z26,z415,z6]),(0,[z1,z2,z3,z765,z39,z6]),(0,[z104,z7,z1,z3,z372,z6])],[(0,[z7,z1,z3,z266,z26,z6]),(0,[z766,z1,z2,z3,z5,z6]),(0,[z127,z1,z2,z3,z26,z6]),(0,[z197,z1,z2,z57,z3,z6])],[(0,[z7,z51,z74,z3,z5,z267]),(0,[z7,z1,z3,z119,z36,z39])],[(0,[z7,z2,z113,z3,z5,z94]),(0,[z345,z1,z2,z3,z26,z6])]],
   [[(0,[z84,z270,z1,z2,z3,z6]),(0,[z7,z1,z3,z39,z6,z692]),(0,[z7,z1,z3,z26,z411,z6])],[(0,[z7,z767,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z768,z5])],[(0,[z7,z1,z2,z3,z769,z6]),(1,[z7,z1,z231,z3,z6])],[(0,[z7,z1,z2,z3,z770,z6]),(0,[z16,z82,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z173,z6])],[(0,[z7,z1,z2,z3,z24,z6]),(0,[z11,z7,z1,z36,z26,z6]),(0,[z771,z1,z2,z3,z39,z6]),(0,[z7,z230,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z772,z6])],[(0,[z7,z1,z2,z3,z773,z6]),(0,[z7,z51,z74,z3,z5,z6]),(0,[z7,z1,z2,z3,z6,z774]),(0,[z7,z1,z3,z740,z39,z6]),(0,[z20,z7,z1,z210,z57,z6])],[(0,[z9,z7,z2,z536,z5,z6]),(0,[z7,z2,z3,z5,z22,z775])],[(0,[z127,z1,z2,z3,z70,z6]),(0,[z7,z10,z2,z3,z5,z94]),(0,[z85,z7,z2,z3,z140,z6]),(0,[z1,z2,z3,z765,z5,z6]),(0,[z7,z1,z2,z3,z39,z776])],[(0,[z7,z1,z231,z3,z184,z6]),(0,[z7,z2,z3,z5,z777,z6])],[(0,[z7,z1,z2,z3,z5,z778]),(0,[z7,z1,z2,z3,z779,z6]),(1,[z7,z2,z3,z86,z546]),(0,[z96,z1,z2,z3,z39,z6])],[(1,[z1,z2,z3,z5,z721]),(0,[z7,z139,z2,z3,z140,z94]),(0,[z780,z1,z2,z3,z26,z6])],[(0,[z7,z2,z3,z610,z39,z6]),(0,[z200,z1,z3,z70,z492,z6]),(0,[z7,z51,z74,z3,z5,z73])],[(0,[z20,z7,z117,z2,z43,z6])],[(0,[z7,z1,z2,z3,z781,z6]),(0,[z7,z1,z2,z782,z3,z6])],[(0,[z7,z1,z2,z3,z783,z39]),(0,[z7,z1,z2,z3,z6,z784]),(0,[z1,z2,z785,z3,z5,z6]),(0,[z20,z7,z1,z786,z3,z6])],[(0,[z7,z1,z2,z3,z787,z6]),(0,[z371,z1,z2,z3,z26,z6]),(0,[z1,z2,z3,z5,z788,z6]),(0,[z7,z1,z2,z3,z789,z6])]],
   [[(0,[z16,z136,z2,z3,z5,z6]),(1,[z1,z2,z790,z5,z6]),(0,[z7,z34,z2,z3,z5,z267])],[(0,[z7,z1,z2,z791,z3,z6]),(0,[z7,z1,z2,z3,z5,z792]),(0,[z7,z1,z2,z3,z793,z6]),(0,[z7,z1,z13,z762,z5,z6])],[(0,[z7,z1,z2,z3,z794,z6])],[(0,[z7,z1,z2,z3,z5,z795]),(0,[z189,z1,z2,z4,z26,z6]),(0,[z796,z1,z2,z3,z5,z6]),(0,[z7,z230,z2,z3,z265,z6]),(0,[z7,z1,z2,z3,z5,z797])],[(0,[z165,z16,z1,z3,z39,z6]),(0,[z7,z1,z2,z3,z798,z6]),(0,[z96,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z799,z6]),(0,[z7,z1,z2,z57,z272,z6]),(0,[z7,z418,z2,z3,z184,z6])],[(0,[z7,z117,z2,z713,z5,z6]),(0,[z7,z1,z762,z36,z5,z6]),(0,[z7,z1,z2,z453,z3,z119]),(0,[z800,z7,z1,z231,z3,z6])],[(0,[z7,z2,z3,z39,z124,z6])],[(0,[z1,z801,z54,z3,z5,z6]),(0,[z7,z1,z2,z3,z783,z5])],[(0,[z9,z7,z2,z408,z5,z6]),(0,[z20,z7,z1,z3,z266,z6])],[],[(0,[z189,z20,z1,z2,z4,z6]),(0,[z7,z802,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z803,z6]),(1,[z7,z1,z3,z804,z6])],[(0,[z165,z1,z54,z3,z183,z6]),(0,[z7,z1,z2,z25,z3,z6]),(0,[z7,z1,z2,z39,z805,z6])],[(0,[z166,z7,z1,z3,z39,z6]),(0,[z7,z139,z2,z3,z26,z94])],[(0,[z7,z1,z2,z3,z5,z806]),(0,[z7,z807,z1,z2,z3,z5]),(0,[z7,z1,z2,z808,z3,z6]),(0,[z7,z2,z220,z3,z5,z94])],[(0,[z7,z1,z231,z54,z3,z6]),(0,[z200,z309,z1,z3,z70,z6]),(0,[z7,z1,z2,z3,z212,z362])],[(0,[z309,z7,z1,z3,z26,z6]),(0,[z20,z7,z1,z2,z564,z6]),(0,[z7,z2,z3,z5,z809,z6]),(0,[z810,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z811,z5,z6])]],
   [[(0,[z7,z1,z2,z812,z3,z6]),(0,[z345,z1,z2,z3,z119,z5]),(0,[z7,z1,z2,z3,z813,z6])],[(0,[z7,z1,z2,z3,z814,z6]),(0,[z7,z1,z2,z3,z5,z815]),(0,[z7,z1,z2,z3,z5,z775])],[(0,[z7,z1,z2,z3,z816,z6])],[(0,[z7,z1,z2,z3,z817,z6]),(0,[z7,z2,z3,z5,z6,z818])],[(0,[z7,z1,z99,z3,z39,z6]),(0,[z7,z1,z101,z3,z39,z6]),(0,[z7,z117,z2,z43,z39,z6]),(0,[z7,z1,z2,z3,z819,z6]),(0,[z20,z1,z820,z2,z3,z6])],[(0,[z7,z1,z3,z106,z39,z6]),(0,[z7,z1,z2,z3,z184,z546]),(0,[z7,z1,z2,z730,z130,z6]),(0,[z20,z7,z316,z2,z3,z6]),(0,[z463,z7,z2,z3,z6,z262])],[(0,[z7,z821,z2,z3,z5,z6]),(0,[z9,z7,z332,z2,z108,z6]),(0,[z7,z1,z2,z3,z822,z6]),(0,[z197,z1,z2,z3,z39,z6])],[(0,[z7,z823,z2,z3,z5,z6]),(0,[z166,z7,z1,z3,z5,z6]),(0,[z7,z1,z3,z17,z39,z6]),(0,[z7,z1,z2,z3,z5,z824]),(0,[z11,z7,z1,z231,z3,z6]),(0,[z7,z1,z825,z3,z5,z6])],[],[(0,[z7,z82,z1,z231,z3,z6]),(0,[z7,z1,z2,z3,z183,z6]),(0,[z189,z166,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z826,z6])],[(0,[z7,z2,z133,z3,z610,z6]),(0,[z2,z3,z35,z324,z5,z6])],[(0,[z234,z7,z1,z2,z3,z26]),(0,[z7,z1,z2,z827,z3,z6])],[(0,[z7,z1,z2,z3,z828,z6])],[(0,[z7,z1,z2,z3,z5,z829]),(0,[z830,z1,z2,z3,z5,z6]),(0,[z7,z831,z2,z3,z5,z6])],[(0,[z7,z316,z2,z3,z26,z6])],[(0,[z165,z1,z3,z415,z39,z6]),(0,[z7,z1,z2,z3,z5,z832]),(0,[z7,z117,z2,z43,z5,z6]),(0,[z7,z1,z2,z3,z26,z461]),(0,[z7,z1,z2,z3,z5,z833])]],
   [[(0,[z7,z1,z395,z3,z26,z6]),(0,[z7,z1,z2,z3,z834,z6]),(0,[z11,z7,z559,z36,z5,z6]),(0,[z7,z1,z2,z145,z3,z31]),(1,[z7,z2,z347,z3,z217])],[(0,[z197,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z835]),(0,[z7,z1,z2,z3,z5,z836]),(0,[z7,z2,z347,z57,z3,z6])],[(0,[z7,z1,z837,z3,z5,z6]),(0,[z7,z838,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z730,z6])],[(0,[z7,z1,z2,z3,z839,z6]),(0,[z840,z7,z1,z2,z3,z6]),(0,[z841,z7,z1,z57,z3,z6]),(0,[z7,z2,z347,z3,z212,z6])],[(0,[z7,z1,z2,z5,z805,z6])],[(0,[z7,z1,z842,z3,z5,z6]),(0,[z7,z1,z2,z3,z134,z461])],[(0,[z7,z1,z2,z3,z5,z843]),(0,[z1,z3,z324,z36,z39,z6])],[(0,[z7,z1,z2,z3,z5,z844]),(0,[z7,z1,z2,z3,z6,z223])],[(0,[z188,z91,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z69,z6]),(0,[z85,z7,z2,z3,z5,z58]),(0,[z345,z1,z2,z453,z3,z6]),(0,[z256,z7,z1,z3,z39,z6])],[(0,[z189,z2,z610,z4,z5,z6]),(0,[z166,z1,z28,z3,z5,z6]),(0,[z7,z59,z503,z2,z3,z6])],[(0,[z345,z2,z3,z35,z5,z6]),(0,[z396,z7,z1,z231,z3,z6])],[(0,[z7,z1,z2,z3,z5,z845]),(0,[z7,z1,z2,z3,z846,z6]),(0,[z7,z2,z3,z5,z140,z94]),(0,[z7,z2,z3,z35,z26,z6]),(0,[z7,z1,z2,z3,z847,z6])],[(0,[z189,z234,z1,z2,z4,z5])],[(0,[z7,z2,z3,z848,z5,z6]),(0,[z849,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z850]),(0,[z7,z51,z74,z3,z39,z6])],[(0,[z45,z91,z2,z3,z5,z6]),(0,[z234,z7,z273,z1,z2,z3]),(0,[z7,z1,z3,z39,z6,z247]),(0,[z1,z2,z3,z851,z5,z6]),(0,[z7,z1,z2,z3,z5,z852])],[(0,[z165,z7,z1,z498,z3,z6]),(0,[z7,z34,z56,z3,z509,z6]),(0,[z853,z1,z2,z3,z5,z6]),(0,[z171,z7,z2,z3,z98,z6])]],
   [[],[(0,[z11,z7,z1,z106,z5,z6])],[(0,[z20,z309,z7,z1,z3,z6]),(0,[z7,z1,z2,z3,z6,z854])],[(0,[z7,z2,z323,z3,z5,z94])],[(0,[z7,z855,z1,z2,z3,z6])],[(0,[z7,z1,z2,z15,z48,z262])],[(0,[z7,z856,z1,z2,z3,z6]),(0,[z11,z7,z356,z1,z36,z5])],[(0,[z406,z91,z2,z3,z5,z6]),(0,[z7,z3,z610,z266,z5,z6])],[(0,[z7,z1,z2,z3,z857,z6]),(0,[z53,z1,z3,z415,z39,z6]),(0,[z7,z1,z2,z3,z29,z6]),(0,[z7,z115,z2,z3,z5,z6]),(0,[z87,z7,z1,z3,z39,z6]),(0,[z7,z1,z2,z3,z858,z6])],[(0,[z7,z273,z2,z3,z610,z6]),(0,[z7,z859,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z464]),(0,[z7,z1,z2,z860,z3,z6]),(0,[z382,z1,z2,z3,z26,z6]),(0,[z7,z2,z3,z5,z775,z6]),(0,[z861,z1,z2,z3,z5,z6]),(0,[z104,z345,z1,z3,z5,z6])],[(0,[z165,z1,z3,z492,z5,z6]),(0,[z1,z2,z3,z415,z5,z6]),(0,[z7,z1,z2,z3,z862,z6]),(0,[z312,z7,z1,z231,z3,z6]),(0,[z7,z270,z1,z231,z3,z6])],[(0,[z7,z1,z2,z3,z863,z6])],[(0,[z7,z1,z57,z3,z492,z6]),(0,[z7,z1,z2,z3,z864,z6]),(0,[z7,z1,z76,z3,z299,z93])],[(0,[z78,z1,z2,z57,z3,z71]),(0,[z865,z1,z2,z3,z5,z6]),(0,[z7,z2,z3,z39,z6,z818]),(0,[z7,z230,z2,z3,z364,z6]),(0,[z7,z2,z3,z174,z124,z6])],[(0,[z1,z2,z3,z26,z602,z6]),(0,[z20,z7,z1,z866,z3,z6])],[(0,[z20,z188,z91,z2,z3,z6]),(0,[z127,z1,z2,z3,z143,z6]),(0,[z7,z1,z2,z3,z6,z867]),(0,[z7,z1,z2,z3,z6,z868]),(0,[z7,z869,z1,z231,z3,z6])]],
   [[(0,[z870,z7,z2,z3,z5,z6])],[(0,[z7,z1,z633,z3,z26,z6]),(0,[z7,z1,z3,z36,z24,z6]),(0,[z14,z7,z1,z2,z5,z62])],[(0,[z7,z1,z3,z871,z5,z6]),(0,[z1,z2,z3,z5,z6,z872]),(0,[z1,z2,z3,z324,z39,z6]),(0,[z7,z1,z2,z3,z299,z6]),(0,[z7,z1,z2,z3,z6,z873]),(0,[z20,z7,z874,z2,z3,z6])],[],[],[(0,[z7,z1,z56,z231,z3,z6]),(0,[z7,z59,z2,z3,z338,z6])],[(0,[z9,z20,z7,z2,z108,z6])],[(0,[z7,z1,z875,z3,z5,z6]),(0,[z7,z115,z2,z3,z5,z93]),(0,[z7,z115,z2,z57,z3,z6])],[(0,[z7,z1,z2,z3,z876,z6]),(0,[z53,z7,z1,z498,z3,z6]),(0,[z68,z1,z2,z28,z5,z6]),(0,[z166,z1,z3,z5,z6,z71])],[(0,[z7,z1,z2,z3,z877,z6]),(0,[z7,z1,z2,z3,z5,z878]),(0,[z104,z7,z1,z3,z534,z6])],[(0,[z20,z7,z1,z2,z3,z878])],[(0,[z9,z7,z2,z108,z26,z6]),(0,[z11,z7,z1,z119,z36,z5]),(0,[z7,z2,z879,z3,z5,z6]),(0,[z7,z1,z2,z145,z3,z209])],[],[(0,[z1,z2,z3,z324,z5,z6]),(0,[z7,z1,z2,z3,z880,z6])],[(0,[z7,z60,z2,z3,z98,z6])],[(0,[z7,z2,z3,z5,z775,z94])]],
   [[(0,[z396,z1,z2,z3,z70,z6]),(0,[z20,z107,z1,z2,z3,z6]),(0,[z269,z7,z1,z2,z13,z6])],[(0,[z7,z1,z2,z3,z881,z6]),(0,[z7,z51,z74,z3,z162,z6]),(0,[z7,z882,z1,z2,z3,z6]),(0,[z7,z883,z2,z3,z5,z6]),(0,[z7,z1,z12,z13,z26,z6])],[(0,[z7,z1,z2,z3,z884,z6]),(0,[z313,z7,z1,z231,z3,z6])],[(0,[z7,z1,z231,z3,z72,z6]),(0,[z7,z34,z56,z3,z5,z6]),(0,[z9,z371,z2,z108,z5,z6]),(0,[z335,z7,z2,z3,z5,z94])],[(0,[z7,z1,z2,z3,z885,z6])],[(0,[z7,z2,z347,z3,z5,z6]),(0,[z7,z831,z2,z3,z39,z6])],[(0,[z7,z273,z1,z2,z3,z436]),(0,[z7,z1,z2,z3,z26,z886])],[(0,[z7,z2,z3,z887,z5,z6]),(0,[z7,z1,z888,z2,z3,z6]),(0,[z7,z1,z2,z3,z39,z833]),(0,[z20,z7,z1,z2,z730,z6]),(0,[z841,z7,z1,z3,z5,z6]),(0,[z7,z1,z2,z57,z6,z159]),(0,[z7,z2,z347,z3,z6,z217])],[(0,[z1,z2,z3,z70,z183,z6]),(0,[z234,z7,z1,z2,z3,z5]),(0,[z7,z1,z3,z877,z5,z6]),(0,[z0,z197,z1,z2,z3,z5]),(0,[z889,z1,z2,z3,z5,z6]),(0,[z7,z890,z1,z2,z3,z6]),(0,[z7,z1,z891,z231,z3,z6]),(0,[z892,z1,z2,z231,z3,z6])],[(0,[z7,z1,z91,z231,z3,z6]),(0,[z165,z1,z579,z3,z5,z6]),(0,[z7,z2,z57,z3,z610,z6]),(0,[z0,z1,z2,z3,z5,z721]),(0,[z7,z1,z2,z3,z893,z6])],[(0,[z894,z7,z1,z2,z3,z6])],[(0,[z7,z1,z2,z3,z895,z5])],[(0,[z7,z1,z2,z3,z896,z6])],[],[(0,[z7,z2,z347,z3,z5,z217])],[(0,[z7,z1,z12,z3,z24,z6]),(0,[z892,z7,z1,z231,z3,z6])]],
   [[(0,[z7,z2,z3,z610,z26,z6]),(0,[z7,z1,z2,z3,z372,z6])],[(0,[z463,z7,z2,z3,z174,z6])],[(0,[z897,z7,z1,z2,z3,z6]),(0,[z898,z7,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z899,z6]),(0,[z7,z34,z56,z57,z3,z6]),(0,[z7,z1,z342,z3,z39,z6]),(0,[z20,z7,z1,z2,z25,z6])],[(0,[z7,z1,z2,z3,z900,z6]),(0,[z7,z1,z2,z3,z901,z6])],[(0,[z345,z1,z3,z5,z39,z6]),(0,[z20,z7,z356,z1,z2,z3]),(0,[z7,z1,z2,z902,z3,z6])],[(0,[z7,z117,z2,z43,z5,z461])],[],[(0,[z7,z1,z3,z39,z389,z6]),(0,[z20,z0,z1,z2,z3,z72]),(0,[z7,z1,z76,z3,z569,z93])],[],[(0,[z406,z7,z2,z57,z3,z6]),(0,[z463,z7,z2,z57,z3,z6])],[(0,[z255,z7,z1,z2,z25,z6]),(0,[z269,z127,z1,z2,z3,z6])],[(0,[z7,z1,z2,z3,z903,z6]),(0,[z166,z234,z7,z1,z3,z5]),(0,[z7,z273,z1,z3,z266,z6]),(0,[z20,z345,z1,z2,z3,z6]),(0,[z7,z559,z2,z57,z3,z6]),(0,[z7,z1,z2,z3,z6,z904])],[(0,[z7,z905,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z906,z6]),(0,[z7,z56,z907,z3,z5,z6]),(0,[z7,z1,z2,z3,z908,z6])],[(0,[z7,z1,z2,z3,z274,z461]),(0,[z7,z356,z1,z2,z57,z3]),(0,[z7,z1,z2,z3,z6,z909]),(1,[z892,z1,z231,z3,z6])],[(0,[z7,z1,z3,z5,z6,z910]),(0,[z1,z2,z3,z5,z721,z71]),(0,[z7,z303,z1,z3,z39,z6]),(0,[z1,z12,z3,z415,z39,z6]),(0,[z20,z7,z1,z231,z3,z6]),(0,[z1,z820,z231,z3,z5,z6])],[(0,[z911,z7,z1,z2,z3,z5]),(0,[z7,z1,z603,z3,z39,z6]),(0,[z528,z34,z56,z3,z5,z6]),(1,[z7,z2,z713,z5,z6]),(0,[z7,z1,z3,z804,z39,z6])]],
   [[(0,[z269,z53,z7,z1,z3,z6]),(0,[z7,z115,z2,z3,z39,z6]),(0,[z7,z1,z3,z39,z412,z6]),(0,[z20,z7,z1,z912,z3,z6]),(0,[z7,z1,z231,z3,z130,z6])],[(0,[z189,z406,z2,z4,z5,z6]),(0,[z406,z7,z2,z133,z3,z6]),(0,[z78,z1,z2,z3,z5,z71]),(0,[z7,z139,z2,z3,z5,z775]),(0,[z7,z1,z2,z3,z6,z262])],[(0,[z7,z1,z913,z3,z5,z6]),(0,[z20,z7,z1,z2,z658,z6]),(0,[z7,z34,z907,z3,z5,z6]),(0,[z269,z7,z1,z2,z3,z6]),(0,[z1,z2,z3,z415,z39,z6])],[(0,[z7,z1,z2,z3,z914,z6]),(0,[z11,z7,z1,z36,z156,z6]),(0,[z7,z1,z231,z498,z3,z6])],[(0,[z7,z915,z2,z3,z5,z6]),(0,[z20,z7,z1,z2,z465,z6]),(0,[z7,z1,z916,z3,z5,z6]),(0,[z7,z2,z57,z3,z35,z6]),(0,[z7,z1,z2,z260,z3,z217])],[(0,[z7,z1,z786,z3,z5,z6]),(0,[z7,z1,z2,z3,z917,z6]),(0,[z7,z1,z480,z3,z26,z6]),(0,[z7,z418,z1,z231,z3,z6]),(0,[z7,z918,z1,z231,z3,z6])],[(0,[z7,z1,z919,z3,z5,z6]),(0,[z255,z7,z1,z231,z3,z6])],[(0,[z165,z127,z1,z3,z39,z6])],[(0,[z7,z1,z2,z920,z3,z6]),(0,[z200,z1,z2,z3,z415,z6]),(0,[z7,z1,z2,z3,z921,z6])],[(0,[z14,z7,z1,z2,z497,z5]),(0,[z7,z1,z2,z3,z922,z6]),(0,[z7,z303,z1,z3,z5,z288]),(0,[z14,z7,z1,z2,z39,z62]),(0,[z7,z1,z686,z3,z39,z6]),(0,[z923,z7,z1,z2,z3,z6])],[(0,[z7,z1,z750,z3,z5,z6]),(0,[z7,z1,z2,z3,z534,z6]),(0,[z7,z1,z3,z804,z5,z6]),(0,[z7,z1,z2,z3,z174,z6])],[(0,[z7,z924,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z925,z6]),(0,[z7,z2,z3,z926,z5,z6]),(0,[z7,z115,z2,z3,z5,z288])],[(0,[z7,z1,z2,z3,z927,z6]),(0,[z7,z1,z76,z57,z3,z93]),(0,[z7,z2,z15,z3,z5,z124])],[(0,[z7,z1,z2,z3,z5,z928]),(0,[z7,z2,z929,z3,z5,z6]),(0,[z85,z7,z2,z57,z3,z22]),(0,[z11,z1,z324,z36,z5,z6])],[(0,[z7,z1,z231,z3,z86,z6])],[(0,[z165,z7,z1,z3,z39,z6]),(0,[z7,z1,z2,z57,z3,z219])]],
   [[(0,[z68,z1,z2,z28,z39,z6]),(0,[z7,z1,z3,z414,z39,z6]),(0,[z437,z7,z1,z2,z3,z31]),(0,[z7,z1,z2,z57,z79,z6])],[(0,[z7,z1,z2,z3,z5,z930]),(0,[z1,z2,z3,z5,z6,z931])],[(0,[z932,z1,z2,z3,z39,z6])],[(0,[z269,z7,z117,z1,z2,z6]),(0,[z7,z2,z879,z3,z39,z6])],[(0,[z104,z7,z1,z3,z17,z6]),(0,[z7,z51,z907,z3,z5,z6]),(0,[z7,z2,z601,z3,z86,z6])],[(1,[z7,z1,z3,z877,z6]),(0,[z933,z1,z2,z3,z5,z6])],[(0,[z41,z1,z2,z3,z143,z6])],[(0,[z7,z934,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z935,z6])],[(0,[z7,z1,z3,z26,z39,z6]),(0,[z269,z7,z1,z2,z351,z6])],[(0,[z7,z1,z2,z3,z6,z936]),(0,[z937,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z5,z938]),(0,[z507,z165,z1,z3,z5,z6]),(0,[z7,z2,z43,z3,z5,z219]),(0,[z7,z1,z2,z3,z939,z6]),(0,[z7,z1,z2,z57,z6,z305])],[(0,[z165,z1,z240,z3,z5,z6]),(0,[z1,z2,z3,z70,z940,z6]),(0,[z7,z34,z56,z3,z39,z6]),(0,[z7,z1,z231,z3,z5,z6])],[],[(0,[z165,z248,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z941,z6]),(0,[z7,z2,z347,z3,z39,z6]),(0,[z932,z1,z2,z3,z5,z6]),(0,[z20,z7,z1,z210,z130,z6])],[(0,[z680,z1,z2,z4,z5,z6]),(0,[z7,z1,z453,z3,z39,z6])],[(0,[z7,z1,z2,z3,z940,z6]),(0,[z7,z942,z2,z3,z5,z6])]],
   [[(0,[z53,z127,z1,z3,z39,z6]),(0,[z943,z1,z2,z3,z5,z6]),(0,[z7,z1,z231,z3,z103,z6]),(0,[z7,z1,z2,z3,z944,z6])],[(0,[z7,z1,z945,z3,z5,z6]),(0,[z165,z1,z28,z3,z39,z6]),(0,[z20,z7,z1,z3,z492,z6]),(0,[z7,z1,z2,z946,z3,z6]),(0,[z7,z1,z2,z3,z947,z6])],[(0,[z234,z7,z1,z2,z3,z39]),(0,[z7,z1,z2,z3,z509,z6]),(0,[z7,z51,z74,z3,z26,z6])],[(0,[z948,z7,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z949,z5]),(0,[z20,z7,z2,z347,z3,z6])],[(0,[z0,z7,z1,z231,z3,z6]),(0,[z7,z1,z820,z231,z3,z6])],[(0,[z16,z7,z1,z231,z3,z6]),(0,[z7,z1,z201,z3,z26,z6]),(0,[z11,z7,z1,z36,z24,z6]),(0,[z7,z1,z13,z3,z372,z6]),(0,[z20,z7,z924,z2,z3,z6]),(0,[z7,z1,z231,z3,z261,z6]),(0,[z7,z1,z2,z15,z174,z48])],[(0,[z7,z1,z2,z3,z950,z6]),(0,[z188,z371,z2,z3,z5,z6]),(0,[z7,z951,z2,z3,z5,z6]),(0,[z7,z1,z195,z3,z39,z6]),(0,[z7,z2,z3,z26,z926,z6]),(0,[z7,z1,z2,z3,z952,z6])],[(0,[z7,z1,z2,z3,z953,z6]),(0,[z165,z1,z3,z70,z39,z6]),(0,[z7,z2,z3,z5,z404,z94])],[(0,[z53,z7,z1,z3,z39,z6]),(0,[z166,z7,z1,z3,z436,z5])],[(0,[z1,z820,z2,z3,z5,z6])],[(0,[z7,z1,z2,z954,z3,z6]),(0,[z7,z1,z231,z3,z6,z94]),(0,[z7,z1,z2,z3,z5,z955]),(0,[z7,z114,z230,z3,z5,z288]),(0,[z7,z1,z231,z57,z3,z6])],[(0,[z7,z1,z2,z3,z86,z546]),(0,[z7,z1,z2,z956,z3,z6]),(0,[z1,z2,z785,z3,z26,z6]),(0,[z7,z957,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z958,z6]),(0,[z7,z1,z2,z3,z228,z6]),(0,[z7,z2,z3,z26,z124,z6]),(0,[z7,z1,z2,z3,z959,z6]),(0,[z7,z1,z231,z3,z212,z6])],[(0,[z406,z7,z2,z3,z5,z6]),(0,[z7,z1,z3,z69,z877,z6]),(0,[z419,z7,z1,z2,z57,z6]),(0,[z960,z1,z2,z3,z5,z6]),(0,[z463,z7,z2,z3,z5,z6])],[(0,[z7,z1,z961,z2,z3,z5]),(0,[z528,z1,z2,z57,z3,z6]),(0,[z7,z1,z472,z3,z39,z6])],[(0,[z7,z559,z2,z3,z5,z6]),(0,[z7,z34,z493,z3,z5,z6]),(0,[z7,z531,z2,z3,z5,z94]),(0,[z11,z7,z1,z57,z36,z6]),(0,[z23,z7,z1,z231,z3,z6])]],
   [[(0,[z7,z1,z962,z3,z5,z6])],[(0,[z7,z1,z2,z3,z963,z6]),(0,[z7,z1,z2,z3,z964,z6]),(0,[z96,z1,z2,z3,z26,z6])],[(0,[z165,z1,z3,z39,z6,z71]),(0,[z11,z7,z1,z37,z36,z6]),(0,[z20,z7,z1,z965,z3,z6]),(0,[z7,z1,z2,z3,z966,z6])],[(0,[z7,z1,z2,z3,z5,z967]),(0,[z7,z1,z2,z3,z968,z6]),(0,[z7,z1,z866,z3,z5,z6])],[(0,[z84,z7,z1,z231,z3,z6]),(0,[z7,z332,z1,z2,z3,z6]),(0,[z7,z969,z1,z2,z3,z6])],[(0,[z7,z1,z3,z492,z39,z6]),(0,[z7,z1,z210,z3,z534,z6]),(0,[z14,z197,z1,z2,z5,z62])],[(0,[z7,z1,z2,z3,z970,z6]),(0,[z7,z1,z2,z3,z971,z6]),(0,[z7,z1,z2,z3,z369,z6]),(0,[z7,z2,z972,z3,z5,z6])],[(0,[z7,z1,z2,z3,z973,z6]),(0,[z165,z1,z54,z3,z17,z6]),(0,[z7,z1,z2,z3,z974,z6]),(0,[z189,z166,z1,z4,z5,z6])],[(0,[z165,z1,z54,z3,z5,z6]),(0,[z7,z1,z2,z3,z39,z219]),(0,[z7,z1,z2,z3,z5,z546])],[(0,[z78,z1,z2,z3,z39,z71]),(0,[z7,z1,z2,z3,z975,z6]),(0,[z7,z1,z2,z976,z3,z6]),(0,[z20,z7,z977,z2,z3,z6]),(0,[z978,z1,z2,z3,z5,z6])],[],[(0,[z85,z7,z2,z3,z5,z607]),(0,[z7,z1,z2,z57,z3,z350])],[(0,[z7,z979,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z980]),(0,[z7,z1,z2,z3,z981,z6]),(0,[z982,z7,z1,z3,z69,z6]),(0,[z7,z1,z2,z3,z983,z6]),(0,[z7,z1,z2,z79,z730,z6])],[(0,[z7,z1,z548,z3,z39,z6]),(0,[z7,z1,z3,z668,z39,z6]),(0,[z7,z984,z2,z3,z5,z6]),(0,[z7,z399,z2,z3,z338,z6])],[(0,[z7,z1,z2,z3,z985,z6]),(0,[z7,z621,z2,z3,z5,z94]),(0,[z7,z1,z12,z13,z173,z6]),(0,[z20,z7,z230,z2,z3,z6]),(0,[z7,z1,z2,z3,z6,z986]),(0,[z7,z316,z2,z145,z3,z217])],[(0,[z987,z7,z1,z2,z3,z6]),(0,[z988,z1,z2,z3,z5,z6]),(0,[z7,z114,z115,z3,z5,z288]),(0,[z20,z7,z1,z231,z57,z6])]],
   [[(0,[z165,z1,z331,z3,z5,z6]),(0,[z7,z1,z3,z492,z5,z6]),(0,[z7,z81,z2,z3,z184,z6]),(0,[z7,z1,z2,z3,z569,z6]),(0,[z7,z1,z76,z3,z5,z93]),(0,[z7,z1,z76,z3,z5,z712]),(0,[z20,z7,z1,z989,z3,z6])],[(0,[z7,z874,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z990,z6]),(0,[z85,z7,z2,z3,z5,z22]),(0,[z7,z559,z2,z37,z3,z6]),(0,[z1,z2,z3,z39,z991,z6]),(0,[z7,z1,z2,z5,z6,z852])],[(0,[z7,z1,z992,z3,z5,z6]),(0,[z20,z7,z139,z2,z3,z94]),(0,[z7,z1,z3,z281,z26,z6]),(0,[z7,z114,z1,z3,z5,z712]),(0,[z7,z114,z1,z57,z3,z288]),(0,[z20,z988,z1,z2,z3,z6])],[(0,[z166,z1,z91,z3,z5,z6]),(0,[z127,z1,z2,z3,z183,z6]),(0,[z165,z1,z801,z3,z5,z6]),(0,[z7,z993,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z219]),(0,[z9,z7,z2,z369,z108,z6]),(0,[z269,z7,z1,z2,z57,z6])],[(0,[z7,z1,z2,z3,z994,z6]),(0,[z189,z1,z2,z57,z4,z6]),(0,[z166,z7,z1,z3,z26,z6]),(0,[z7,z995,z1,z2,z3,z6]),(0,[z20,z7,z1,z2,z3,z219]),(0,[z7,z1,z2,z3,z996,z6])],[(0,[z7,z1,z2,z3,z17,z6]),(0,[z84,z1,z2,z3,z491,z6]),(0,[z107,z1,z2,z57,z3,z6]),(0,[z1,z2,z3,z997,z5,z6]),(1,[z7,z2,z3,z140,z94])],[(0,[z7,z1,z2,z3,z5,z998]),(0,[z7,z1,z2,z3,z5,z999]),(0,[z7,z1,z2,z3,z1000,z6]),(0,[z7,z1,z2,z3,z1001,z6]),(0,[z7,z2,z3,z86,z94,z217]),(0,[z7,z1,z2,z5,z48,z852])],[(0,[z7,z1,z1002,z3,z5,z6]),(0,[z165,z1,z54,z57,z3,z6]),(0,[z1003,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z1004,z6]),(0,[z7,z1,z2,z57,z3,z546])],[(0,[z7,z1,z3,z556,z39,z6]),(0,[z7,z1,z2,z1005,z3,z6]),(0,[z1006,z7,z2,z3,z5,z6]),(0,[z463,z7,z2,z15,z5,z48])],[(0,[z7,z1,z2,z3,z1007,z6]),(0,[z7,z1,z105,z3,z39,z6]),(0,[z20,z7,z1,z2,z6,z289])],[(0,[z7,z1,z2,z3,z1008,z5]),(0,[z7,z1,z2,z3,z1009,z6]),(0,[z7,z1,z2,z3,z1010,z6]),(0,[z7,z1,z2,z3,z26,z829])],[(0,[z7,z720,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1011,z6]),(0,[z20,z528,z1,z2,z3,z6]),(0,[z7,z1,z3,z39,z589,z6])],[(0,[z0,z1,z2,z3,z5,z685]),(0,[z189,z1,z2,z133,z4,z6]),(0,[z7,z117,z2,z43,z26,z6]),(0,[z1012,z1,z2,z57,z3,z6])],[(0,[z1013,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1014,z6])],[(0,[z7,z1,z3,z5,z1015,z6]),(0,[z7,z1,z3,z567,z39,z6]),(0,[z7,z1,z2,z57,z3,z267]),(0,[z7,z51,z622,z3,z5,z6]),(0,[z1016,z1,z2,z3,z5,z6]),(0,[z197,z1,z2,z3,z26,z6]),(0,[z14,z374,z1,z2,z5,z62])],[(0,[z7,z1,z451,z3,z39,z6]),(0,[z7,z565,z2,z3,z86,z6]),(0,[z7,z301,z2,z3,z5,z94])]],
   [[(0,[z7,z306,z1,z3,z39,z6]),(0,[z7,z1,z2,z57,z501,z6])],[(0,[z11,z7,z1,z3,z372,z6])],[(0,[z1017,z7,z1,z2,z3,z6]),(1,[z7,z907,z3,z5,z6]),(0,[z7,z117,z2,z43,z134,z6]),(0,[z7,z2,z3,z184,z822,z6]),(0,[z11,z20,z7,z1,z36,z6]),(0,[z1,z2,z3,z5,z1018,z6])],[(0,[z7,z1019,z1,z3,z5,z6]),(0,[z7,z1,z231,z3,z39,z6]),(0,[z494,z1,z2,z3,z315,z6]),(0,[z7,z1,z2,z3,z26,z843]),(0,[z20,z7,z115,z2,z3,z6])],[],[(0,[z7,z1,z2,z57,z3,z6]),(0,[z7,z1,z2,z3,z1020,z6]),(0,[z0,z1,z2,z3,z132,z5]),(0,[z7,z2,z1021,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z712]),(0,[z7,z1,z2,z1022,z3,z6])],[(0,[z166,z406,z7,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z1023]),(0,[z7,z356,z1,z2,z453,z3]),(0,[z20,z7,z1,z1024,z3,z6])],[(0,[z84,z7,z1,z3,z492,z6]),(0,[z1,z2,z3,z940,z5,z6]),(0,[z85,z7,z2,z3,z5,z775]),(0,[z7,z942,z2,z3,z39,z6]),(0,[z7,z1,z231,z3,z6,z288]),(0,[z7,z1,z503,z231,z3,z6])],[(0,[z165,z0,z1,z3,z39,z6]),(0,[z1025,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z37,z3,z6]),(0,[z7,z1,z2,z145,z3,z741])],[(0,[z7,z1,z2,z3,z5,z1026]),(0,[z7,z1,z2,z3,z149,z267]),(0,[z7,z2,z43,z3,z5,z267]),(0,[z7,z1,z2,z3,z140,z22])],[(0,[z7,z1,z2,z3,z1027,z6]),(0,[z20,z68,z1,z2,z28,z6]),(0,[z1,z2,z3,z5,z991,z6]),(0,[z1028,z1,z2,z3,z5,z6]),(0,[z1029,z1,z2,z3,z5,z6]),(0,[z14,z7,z1,z2,z5,z155])],[(0,[z7,z1,z2,z57,z3,z73]),(0,[z1030,z1,z2,z3,z5,z6]),(0,[z85,z7,z2,z3,z5,z227]),(0,[z7,z1,z12,z57,z13,z6]),(0,[z1,z105,z3,z415,z39,z6]),(0,[z1031,z1,z2,z57,z3,z6])],[(0,[z7,z1,z2,z3,z1032,z6]),(0,[z1,z2,z3,z5,z1033,z6]),(0,[z127,z1,z2,z3,z415,z6]),(0,[z7,z1,z231,z3,z48,z6]),(0,[z1,z2,z57,z3,z765,z6])],[(0,[z7,z1,z2,z3,z1034,z6]),(0,[z7,z1,z2,z133,z3,z6]),(0,[z7,z1,z2,z3,z1035,z6]),(0,[z1036,z1,z2,z3,z5,z6]),(0,[z7,z2,z3,z119,z35,z5]),(0,[z7,z1,z231,z3,z36,z6])],[(0,[z7,z2,z3,z5,z1037,z6]),(0,[z7,z1,z2,z15,z5,z279]),(0,[z14,z7,z115,z2,z3,z5])],[(0,[z7,z1,z2,z3,z1038,z6]),(0,[z7,z139,z2,z3,z228,z94])]],
   [[(0,[z7,z1,z2,z3,z149,z6]),(0,[z7,z222,z2,z3,z184,z6]),(0,[z7,z1,z2,z3,z5,z1039]),(0,[z1,z2,z3,z5,z1040,z6]),(0,[z7,z1,z231,z3,z6,z217])],[(0,[z20,z1030,z1,z2,z3,z6]),(0,[z7,z1,z231,z3,z80,z6])],[(0,[z528,z1,z2,z3,z5,z6]),(0,[z1041,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1042,z6])],[(0,[z256,z1,z2,z3,z70,z6]),(0,[z1043,z7,z1,z2,z5,z6]),(0,[z7,z1,z2,z3,z1044,z6])],[(0,[z7,z1,z231,z74,z3,z6]),(0,[z1045,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z39,z350]),(0,[z7,z1,z2,z1046,z3,z39]),(0,[z20,z7,z1,z875,z3,z6])],[(0,[z406,z7,z2,z3,z39,z6]),(0,[z200,z1,z2,z3,z940,z6]),(0,[z20,z7,z34,z56,z3,z6]),(0,[z463,z7,z2,z3,z39,z6]),(0,[z7,z115,z2,z3,z26,z6])],[(0,[z68,z1,z2,z790,z5,z6]),(0,[z7,z1,z2,z3,z149,z73]),(0,[z7,z1,z2,z3,z1047,z6])],[(0,[z7,z559,z2,z3,z39,z6]),(0,[z7,z1048,z2,z3,z5,z6]),(0,[z20,z1049,z1,z2,z3,z6]),(0,[z7,z1,z2,z576,z3,z438])],[(0,[z1050,z7,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1051,z6]),(0,[z20,z7,z1,z76,z3,z93]),(0,[z7,z1,z2,z3,z1052,z6])],[(0,[z7,z1,z3,z436,z266,z5]),(0,[z1053,z1,z2,z3,z5,z6]),(0,[z7,z559,z356,z2,z3,z5]),(0,[z7,z356,z1,z2,z3,z26]),(0,[z7,z1,z2,z3,z6,z1054])],[],[(0,[z7,z1055,z1,z2,z3,z6]),(0,[z7,z1,z1056,z3,z5,z6]),(0,[z7,z114,z1,z3,z39,z288])],[(0,[z16,z406,z2,z3,z5,z6]),(0,[z7,z1057,z2,z3,z5,z6]),(0,[z7,z1,z2,z260,z3,z208]),(0,[z7,z1,z2,z3,z730,z6])],[(0,[z7,z1,z2,z1046,z3,z5]),(0,[z7,z1,z3,z39,z191,z6])],[(0,[z7,z1,z2,z3,z1058,z6]),(0,[z107,z1,z2,z3,z39,z6]),(0,[z7,z2,z43,z5,z279,z6]),(1,[z345,z1,z3,z39,z6]),(0,[z14,z7,z1,z2,z26,z62]),(0,[z7,z1,z455,z498,z3,z6])],[(0,[z7,z1,z2,z3,z1059,z6]),(0,[z199,z7,z1,z3,z39,z6]),(0,[z53,z1,z110,z3,z39,z6]),(0,[z7,z1,z2,z3,z1060,z6]),(0,[z7,z1,z2,z3,z1061,z6]),(0,[z7,z1,z2,z3,z5,z350]),(0,[z127,z1,z3,z26,z39,z6])]],
   [[(0,[z165,z1,z54,z3,z39,z6]),(0,[z7,z1,z2,z3,z39,z546]),(0,[z20,z7,z1,z2,z3,z350]),(0,[z14,z7,z1,z2,z5,z852])],[(0,[z7,z1,z2,z3,z1062,z6]),(0,[z200,z1,z2,z3,z232,z6]),(0,[z7,z2,z3,z822,z86,z6]),(0,[z7,z1,z2,z498,z3,z6]),(0,[z7,z559,z3,z36,z39,z6]),(0,[z269,z1,z2,z3,z415,z6])],[(0,[z1063,z7,z1,z2,z3,z6]),(0,[z7,z565,z2,z3,z5,z94]),(0,[z20,z7,z2,z3,z124,z6])],[(0,[z1,z2,z57,z3,z324,z6]),(0,[z7,z1,z231,z3,z1064,z6])],[(0,[z7,z1,z3,z1065,z5,z6]),(0,[z7,z1,z545,z3,z39,z6]),(0,[z7,z1,z681,z3,z39,z6]),(0,[z7,z115,z2,z3,z265,z6]),(0,[z7,z1,z2,z1066,z3,z6])],[(0,[z7,z1,z13,z677,z5,z6]),(0,[z68,z1,z2,z28,z26,z6]),(0,[z541,z7,z2,z3,z86,z6]),(0,[z7,z1,z2,z3,z6,z1067]),(0,[z7,z1,z2,z3,z1068,z6])],[(0,[z7,z114,z1,z3,z5,z288])],[(0,[z7,z1,z12,z498,z13,z6]),(0,[z1031,z1,z2,z498,z3,z6]),(0,[z494,z127,z1,z3,z39,z6])],[(0,[z7,z2,z43,z713,z5,z6]),(0,[z7,z1,z76,z3,z39,z93])],[(0,[z107,z1,z2,z3,z5,z6]),(0,[z7,z1,z1069,z2,z3,z5]),(0,[z7,z2,z43,z311,z5,z6]),(0,[z85,z7,z2,z3,z39,z22]),(0,[z7,z2,z37,z3,z35,z6]),(0,[z20,z892,z1,z231,z3,z6])],[(0,[z7,z2,z3,z5,z822,z6]),(0,[z1,z2,z3,z324,z26,z6]),(0,[z157,z7,z1,z231,z3,z6]),(1,[z7,z1,z2,z5,z852])],[(0,[z7,z1,z2,z3,z5,z1070]),(0,[z7,z1071,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z1072]),(0,[z7,z1073,z2,z3,z5,z6]),(0,[z7,z1,z2,z1074,z3,z6]),(0,[z7,z117,z2,z57,z43,z6])],[(0,[z20,z7,z1,z2,z3,z546]),(0,[z7,z59,z2,z3,z822,z6]),(0,[z1,z2,z3,z39,z1018,z6]),(0,[z20,z7,z1,z2,z3,z1070])],[],[(0,[z7,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z1075,z6]),(0,[z7,z1,z2,z1076,z3,z6]),(0,[z7,z1,z2,z3,z5,z1077]),(0,[z7,z1,z2,z61,z3,z209])],[(0,[z494,z7,z1,z3,z39,z6]),(0,[z374,z1,z2,z57,z3,z6])]],
   [[(0,[z7,z34,z56,z3,z26,z6]),(0,[z1012,z1,z2,z3,z5,z6]),(0,[z7,z1,z210,z57,z3,z6])],[(0,[z7,z1078,z1,z3,z5,z6]),(0,[z1079,z7,z1,z2,z3,z6]),(0,[z234,z7,z2,z3,z610,z5]),(0,[z7,z1,z2,z15,z170,z5])],[(0,[z189,z165,z1,z3,z39,z6]),(0,[z7,z1,z2,z3,z5,z267]),(0,[z7,z1,z2,z3,z1080,z6]),(0,[z20,z127,z1,z2,z3,z6]),(0,[z7,z2,z347,z3,z26,z6])],[(0,[z20,z7,z1,z2,z3,z267]),(0,[z7,z1,z2,z3,z1081,z6]),(0,[z1082,z7,z1,z2,z3,z6])],[(0,[z406,z7,z3,z266,z5,z6]),(0,[z7,z1,z2,z3,z39,z73]),(0,[z7,z139,z1,z231,z3,z6])],[(0,[z7,z1,z3,z677,z39,z6]),(0,[z7,z1,z3,z237,z39,z6]),(0,[z1,z2,z498,z3,z415,z6]),(0,[z7,z1,z2,z3,z298,z261])],[(0,[z1,z2,z3,z39,z1033,z6]),(0,[z7,z1,z2,z3,z438,z217])],[(0,[z1083,z1,z2,z3,z5,z6]),(0,[z7,z2,z347,z3,z5,z261])],[(0,[z7,z1,z2,z3,z1084,z6]),(0,[z7,z1085,z2,z3,z5,z6]),(0,[z7,z588,z2,z3,z295,z6]),(0,[z1,z2,z57,z3,z415,z6])],[(0,[z7,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1086,z6]),(0,[z7,z2,z1087,z3,z5,z6])],[(0,[z20,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z1088,z6])],[(0,[z7,z1,z2,z3,z5,z1089]),(0,[z7,z1,z2,z57,z3,z119])],[(0,[z7,z1,z2,z3,z1090,z6]),(0,[z20,z7,z1,z2,z283,z6]),(0,[z7,z1,z537,z3,z5,z93])],[(0,[z7,z1,z2,z3,z1091,z6]),(0,[z1092,z7,z1,z2,z3,z6]),(0,[z7,z1,z3,z39,z284,z6])],[(0,[z7,z1,z2,z3,z1093,z6]),(0,[z7,z375,z2,z3,z5,z22]),(0,[z1094,z1,z2,z3,z5,z6])],[(0,[z234,z197,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z5,z73]),(0,[z1031,z1,z2,z3,z5,z6])]],
   [[(0,[z20,z7,z1,z2,z3,z73]),(0,[z7,z907,z74,z3,z5,z6]),(0,[z7,z1,z2,z3,z6,z1095])],[(0,[z7,z1,z2,z3,z1096,z6]),(0,[z7,z2,z3,z86,z6,z546]),(0,[z20,z7,z1,z2,z300,z6]),(1,[z7,z1,z3,z5,z712]),(0,[z7,z1,z231,z3,z93,z6])],[(0,[z7,z1097,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z1098,z6]),(0,[z20,z7,z1,z2,z479,z6]),(0,[z255,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z1099]),(0,[z1029,z1,z2,z3,z39,z6])],[(0,[z0,z1,z2,z57,z3,z72]),(0,[z7,z1,z498,z3,z372,z6])],[(0,[z9,z107,z2,z108,z5,z6]),(0,[z20,z7,z1,z2,z333,z6])],[(0,[z7,z1,z2,z3,z1100,z6]),(0,[z269,z7,z1,z12,z3,z6]),(0,[z7,z1,z2,z347,z3,z217])],[(0,[z34,z382,z56,z3,z5,z6]),(0,[z7,z2,z3,z5,z1101,z6]),(0,[z64,z7,z1,z231,z3,z6])],[(0,[z7,z1,z2,z3,z1102,z6]),(0,[z166,z7,z1,z3,z758,z6]),(1,[z1,z2,z3,z940,z6]),(0,[z11,z7,z35,z36,z5,z6]),(0,[z1103,z1,z2,z3,z5,z6]),(0,[z7,z1,z3,z32,z39,z6])],[(0,[z7,z1,z2,z3,z1104,z6]),(0,[z7,z1,z2,z3,z1105,z6]),(0,[z7,z1,z2,z3,z39,z1039])],[(0,[z7,z1,z2,z3,z6,z1106]),(0,[z1,z2,z3,z5,z721,z6]),(0,[z7,z1,z647,z3,z39,z6]),(0,[z7,z1107,z2,z3,z5,z6]),(0,[z7,z1,z12,z498,z3,z6]),(0,[z7,z1,z2,z15,z39,z48])],[(0,[z1108,z7,z1,z2,z3,z6]),(0,[z528,z1,z2,z3,z39,z6]),(0,[z7,z117,z2,z43,z274,z6])],[(0,[z68,z7,z1,z231,z3,z6]),(0,[z7,z2,z74,z3,z5,z267]),(0,[z1,z2,z3,z5,z1109,z6]),(0,[z11,z345,z1,z36,z5,z6]),(0,[z1043,z7,z1,z2,z39,z6])],[(0,[z7,z1,z231,z3,z108,z6]),(0,[z1,z2,z498,z3,z765,z6]),(1,[z1,z820,z231,z3,z6]),(0,[z574,z7,z1,z3,z372,z6])],[(1,[z269,z7,z1,z36,z6]),(0,[z7,z356,z1,z2,z3,z39]),(0,[z7,z1,z231,z3,z6,z31]),(0,[z7,z1,z2,z3,z6,z1110])],[(0,[z78,z1,z2,z3,z26,z71]),(0,[z11,z345,z1,z3,z5,z6])],[(0,[z246,z7,z1,z3,z39,z6]),(0,[z7,z1,z2,z1111,z3,z6]),(0,[z20,z165,z1,z54,z3,z6]),(0,[z1,z2,z3,z5,z573,z71]),(0,[z1,z2,z3,z415,z491,z6]),(0,[z7,z1,z2,z3,z1112,z6]),(0,[z7,z1113,z2,z3,z5,z6]),(0,[z7,z1,z231,z3,z79,z6]),(0,[z7,z1,z2,z3,z1114,z6])]],
   [[(0,[z188,z720,z2,z3,z5,z6]),(0,[z1115,z1,z2,z3,z5,z6]),(0,[z127,z1,z105,z3,z39,z6]),(0,[z7,z1,z2,z3,z261,z147])],[(0,[z0,z166,z1,z3,z5,z6]),(0,[z407,z20,z7,z1,z2,z6]),(0,[z7,z1,z2,z713,z5,z6]),(0,[z559,z2,z3,z324,z5,z6]),(0,[z7,z1,z456,z3,z39,z6])],[(0,[z20,z234,z7,z1,z2,z3]),(0,[z84,z1,z2,z3,z143,z6])],[(0,[z7,z1,z453,z231,z3,z6]),(0,[z7,z1,z231,z15,z3,z6])],[(0,[z0,z234,z1,z2,z3,z5]),(0,[z7,z1,z2,z3,z5,z1116]),(0,[z7,z60,z2,z3,z518,z6]),(0,[z7,z1,z3,z103,z39,z6]),(0,[z127,z1,z2,z3,z450,z6]),(0,[z7,z1,z2,z15,z5,z48])],[(0,[z7,z1,z2,z1117,z3,z6]),(0,[z7,z1,z2,z57,z317,z6]),(0,[z7,z1,z2,z1118,z3,z6]),(0,[z1119,z1,z2,z3,z5,z6]),(0,[z20,z7,z1,z2,z3,z1116])],[(0,[z165,z84,z1,z3,z39,z6]),(0,[z7,z1,z2,z3,z1120,z6]),(0,[z7,z356,z1,z2,z3,z5])],[(0,[z7,z1,z2,z1121,z3,z5]),(0,[z7,z1122,z1,z231,z3,z6])],[(0,[z7,z1,z2,z1123,z5,z6]),(0,[z7,z1,z2,z1124,z3,z6]),(0,[z7,z1,z2,z3,z1125,z6])],[(0,[z7,z34,z56,z3,z116,z6]),(0,[z7,z1,z2,z3,z1126,z6]),(0,[z7,z1,z210,z3,z39,z6])],[(0,[z7,z1,z2,z1127,z3,z6]),(0,[z7,z1,z2,z3,z1128,z6]),(0,[z7,z1,z2,z3,z26,z928]),(0,[z152,z7,z1,z3,z26,z6])],[(0,[z7,z1129,z2,z3,z5,z6]),(0,[z165,z7,z1,z3,z1130,z6]),(0,[z20,z78,z1,z2,z3,z71]),(0,[z269,z7,z1,z36,z39,z6])],[(0,[z7,z1,z236,z3,z39,z6]),(0,[z165,z7,z1,z3,z491,z6]),(0,[z7,z588,z2,z3,z86,z6]),(0,[z7,z577,z2,z3,z5,z22]),(0,[z7,z1,z698,z3,z39,z6]),(0,[z127,z1,z2,z57,z3,z6]),(0,[z146,z7,z1,z2,z3,z80])],[(0,[z7,z1,z2,z3,z1131,z6]),(0,[z7,z1,z2,z1132,z3,z6]),(0,[z1,z2,z790,z4,z5,z6]),(0,[z68,z1,z2,z363,z5,z6])],[(0,[z7,z2,z43,z449,z5,z6]),(0,[z406,z7,z2,z3,z436,z5]),(0,[z285,z7,z1,z231,z3,z6])],[(0,[z1133,z7,z1,z2,z3,z6]),(0,[z7,z1134,z2,z3,z5,z6])]],
   [[],[(0,[z7,z1,z2,z3,z1135,z6])],[(0,[z7,z1,z2,z3,z5,z1136]),(0,[z7,z1,z2,z3,z5,z1137]),(0,[z104,z7,z1,z3,z26,z6])],[(0,[z374,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z666,z6]),(0,[z7,z230,z2,z57,z3,z6])],[(0,[z7,z2,z3,z1138,z5,z6]),(0,[z7,z1,z210,z3,z5,z6]),(0,[z7,z1,z2,z3,z1139,z6]),(0,[z20,z608,z7,z1,z2,z6]),(0,[z313,z7,z418,z2,z3,z6])],[(0,[z7,z1,z2,z3,z1140,z6]),(0,[z7,z1,z3,z26,z804,z6])],[(0,[z7,z1,z2,z3,z1141,z6]),(0,[z1,z2,z3,z1142,z5,z6]),(0,[z269,z7,z1,z36,z5,z6]),(0,[z20,z1,z2,z3,z415,z6])],[],[(0,[z7,z1,z2,z3,z1143,z6]),(0,[z68,z1,z2,z521,z5,z6]),(0,[z7,z66,z2,z3,z5,z22]),(0,[z269,z7,z1,z3,z36,z6]),(0,[z7,z1,z2,z3,z1144,z6]),(0,[z7,z1,z231,z3,z26,z6])],[(0,[z7,z1,z801,z3,z5,z6])],[(0,[z7,z1,z2,z3,z39,z267]),(0,[z233,z1,z2,z3,z232,z6])],[(0,[z7,z60,z2,z3,z822,z6]),(0,[z7,z1,z123,z3,z39,z6]),(0,[z7,z1,z2,z3,z1145,z6])],[(0,[z0,z1,z2,z3,z39,z72])],[(0,[z7,z1,z2,z3,z1146,z6]),(0,[z189,z1,z2,z436,z4,z5]),(0,[z1147,z1,z2,z3,z39,z6])],[(0,[z1148,z1,z2,z3,z5,z6]),(0,[z371,z1,z2,z57,z3,z6]),(0,[z7,z1,z455,z3,z39,z6]),(0,[z7,z1,z2,z15,z319,z5])],[(0,[z7,z1,z2,z3,z6,z1149]),(0,[z7,z1,z2,z1150,z3,z39]),(0,[z7,z1,z2,z3,z741,z217])]],
   [[(0,[z7,z1,z3,z26,z492,z6]),(0,[z20,z7,z1,z2,z3,z119]),(0,[z7,z2,z3,z39,z1101,z6])],[(0,[z234,z7,z1,z2,z133,z3]),(0,[z7,z1,z2,z3,z1151,z6]),(0,[z20,z7,z1,z2,z388,z6])],[(0,[z1152,z7,z2,z3,z5,z6]),(0,[z1153,z7,z1,z3,z5,z6]),(0,[z235,z7,z1,z2,z57,z6])],[(1,[z720,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1154,z6]),(0,[z1155,z1,z2,z3,z5,z6]),(0,[z7,z951,z2,z3,z26,z6]),(0,[z7,z2,z3,z124,z6,z262])],[(0,[z7,z1,z2,z3,z1156,z5]),(0,[z7,z1,z2,z3,z1157,z5]),(0,[z20,z374,z1,z2,z3,z6])],[(0,[z7,z1,z2,z3,z5,z1158]),(0,[z53,z7,z1,z3,z491,z6]),(0,[z7,z1159,z2,z3,z5,z6])],[(0,[z7,z1,z2,z709,z3,z6]),(0,[z20,z7,z1,z2,z237,z6]),(0,[z20,z7,z1,z2,z148,z6]),(0,[z1160,z1,z2,z57,z3,z6]),(0,[z1,z2,z3,z1161,z5,z6])],[(0,[z0,z1,z2,z3,z5,z72]),(0,[z7,z2,z3,z140,z6,z94]),(0,[z7,z1,z2,z3,z119,z26]),(0,[z1031,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z26,z955]),(0,[z7,z114,z1,z523,z3,z5])],[(0,[z7,z1,z659,z3,z39,z6]),(0,[z7,z1,z2,z1150,z3,z5]),(0,[z1147,z1,z2,z3,z5,z6]),(0,[z7,z60,z2,z3,z184,z6]),(0,[z127,z1,z2,z498,z3,z6])],[(0,[z7,z1,z240,z3,z39,z6]),(0,[z20,z7,z1,z2,z424,z6]),(0,[z7,z1,z3,z1162,z5,z6]),(0,[z7,z1,z2,z3,z1163,z6])],[(0,[z1164,z7,z1,z2,z3,z6]),(0,[z406,z7,z2,z3,z26,z6]),(0,[z1165,z1,z2,z3,z5,z6]),(0,[z463,z7,z2,z3,z26,z6])],[(0,[z1,z3,z415,z492,z5,z6]),(0,[z1166,z1,z2,z3,z5,z6]),(0,[z7,z139,z2,z57,z3,z94]),(0,[z345,z559,z2,z3,z5,z6]),(0,[z7,z1,z3,z36,z39,z6]),(0,[z20,z7,z1,z2,z57,z6])],[(0,[z7,z1,z2,z1167,z5,z6]),(0,[z1168,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z119,z324,z5]),(0,[z7,z559,z2,z3,z26,z6])],[(0,[z7,z1,z2,z3,z436,z26]),(0,[z7,z1,z12,z243,z5,z6])],[(0,[z7,z1,z2,z3,z1169,z6]),(0,[z7,z1,z105,z231,z3,z6])],[(0,[z1170,z7,z1,z2,z3,z6]),(0,[z9,z269,z7,z1,z2,z6]),(0,[z7,z1,z2,z3,z6,z1171]),(0,[z1103,z1,z2,z3,z39,z6]),(0,[z1172,z1,z2,z57,z3,z6])]],
   [[],[(0,[z7,z1,z2,z1173,z5,z6]),(0,[z7,z1,z2,z37,z3,z119]),(0,[z7,z1,z2,z3,z6,z1174])],[(0,[z7,z1175,z2,z3,z5,z6]),(0,[z406,z371,z2,z3,z5,z6]),(0,[z1176,z7,z1,z2,z3,z6]),(0,[z104,z7,z1,z231,z3,z6]),(0,[z7,z1,z635,z3,z26,z6]),(0,[z7,z1,z2,z1177,z3,z6])],[(0,[z84,z1,z2,z3,z183,z6]),(0,[z406,z7,z273,z2,z3,z6]),(0,[z7,z1,z2,z1178,z3,z6])],[(0,[z743,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z1179,z6]),(0,[z165,z1,z54,z3,z26,z6]),(0,[z7,z1,z2,z3,z26,z546])],[(0,[z53,z1,z3,z631,z5,z6])],[(0,[z165,z7,z1,z231,z3,z6]),(0,[z7,z1180,z2,z3,z5,z6]),(0,[z7,z1,z2,z25,z103,z6]),(0,[z1,z76,z3,z5,z93,z602]),(0,[z20,z7,z1,z231,z130,z6]),(0,[z7,z2,z15,z5,z48,z124])],[(0,[z7,z1,z2,z3,z5,z1181])],[(0,[z1,z2,z801,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z1182]),(0,[z7,z1183,z2,z3,z5,z6])],[(0,[z306,z1,z110,z3,z5,z6]),(0,[z1184,z1,z2,z3,z5,z6]),(0,[z85,z7,z1,z231,z3,z6]),(0,[z7,z1,z2,z3,z6,z1185]),(0,[z1,z2,z57,z3,z602,z6])],[(0,[z20,z166,z7,z1,z3,z6]),(0,[z38,z1,z2,z3,z415,z6]),(0,[z14,z7,z1,z2,z57,z62])],[(0,[z9,z7,z2,z57,z108,z6])],[(0,[z7,z568,z1,z3,z39,z6]),(0,[z7,z1,z1186,z3,z5,z6]),(0,[z1187,z1,z2,z3,z5,z6]),(0,[z7,z1,z76,z3,z26,z93])],[(0,[z7,z1,z2,z3,z162,z267]),(0,[z7,z1,z2,z57,z3,z461]),(0,[z85,z7,z2,z3,z26,z22])],[(0,[z7,z1,z2,z1188,z3,z6])]],
   [[(0,[z7,z1,z2,z3,z1189,z6]),(0,[z127,z1,z2,z3,z5,z6]),(0,[z7,z1,z3,z266,z5,z6]),(0,[z7,z56,z3,z414,z5,z6]),(0,[z7,z1,z2,z3,z1190,z6]),(0,[z7,z1,z2,z3,z26,z219]),(0,[z7,z993,z2,z3,z26,z6])],[(0,[z7,z1,z2,z701,z3,z217])],[(0,[z345,z1,z2,z3,z5,z6]),(0,[z1191,z7,z1,z2,z3,z6])],[(0,[z7,z1192,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z6,z1193]),(0,[z7,z1,z2,z498,z95,z6])],[(0,[z1194,z7,z1,z2,z3,z6]),(0,[z20,z1,z2,z3,z324,z6]),(0,[z7,z1,z231,z3,z6,z1195]),(0,[z7,z1,z231,z3,z3,z6])],[(0,[z7,z1,z2,z3,z162,z6]),(0,[z7,z1196,z1,z2,z3,z6]),(0,[z7,z977,z2,z3,z5,z6])],[(0,[z16,z82,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z134,z219]),(0,[z7,z1,z12,z36,z39,z6]),(0,[z7,z1,z105,z3,z804,z6]),(0,[z1,z820,z2,z231,z3,z6])],[(0,[z7,z1,z2,z3,z5,z1197]),(0,[z7,z230,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1198,z6]),(0,[z11,z7,z1,z36,z5,z6])],[(0,[z7,z1,z2,z3,z5,z1199]),(0,[z1,z2,z37,z3,z324,z6]),(0,[z7,z1200,z2,z3,z5,z6])],[(0,[z189,z7,z1,z231,z3,z6]),(0,[z7,z1,z12,z3,z39,z6])],[(0,[z7,z1,z2,z1201,z3,z6]),(0,[z104,z7,z1,z3,z804,z6])],[(0,[z189,z1,z2,z4,z39,z6]),(0,[z7,z1,z2,z3,z162,z73]),(0,[z7,z2,z3,z713,z5,z6]),(0,[z104,z7,z1,z453,z3,z6]),(0,[z374,z1,z2,z3,z39,z6]),(0,[z1016,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z1202,z3,z6])],[(0,[z16,z371,z2,z3,z5,z6]),(0,[z84,z1,z2,z3,z415,z6]),(0,[z7,z1,z2,z3,z1203,z6]),(0,[z1187,z1,z2,z57,z3,z6])],[(0,[z7,z273,z1,z2,z3,z6]),(0,[z780,z1,z2,z3,z5,z6]),(0,[z7,z559,z2,z3,z119,z5]),(0,[z7,z1,z231,z3,z6,z62]),(0,[z7,z1,z2,z3,z1204,z6])],[(0,[z165,z1,z91,z3,z39,z6]),(0,[z20,z197,z1,z2,z3,z6])],[(0,[z7,z1205,z2,z3,z5,z6])]],
   [[(0,[z53,z7,z1,z231,z3,z6])],[(0,[z345,z1,z2,z57,z3,z6]),(0,[z7,z115,z2,z3,z364,z6]),(0,[z20,z978,z1,z2,z3,z6])],[(0,[z371,z1,z2,z3,z5,z6]),(0,[z1206,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1207,z6]),(0,[z7,z2,z1021,z3,z26,z6])],[(0,[z9,z7,z1,z231,z3,z6]),(0,[z463,z20,z7,z2,z3,z6])],[(0,[z269,z165,z7,z1,z3,z6]),(0,[z7,z1,z231,z3,z4,z6]),(0,[z7,z1,z907,z3,z5,z6]),(0,[z7,z139,z2,z3,z39,z94]),(0,[z345,z1,z2,z37,z3,z6])],[(0,[z16,z82,z2,z57,z3,z6]),(0,[z7,z1,z989,z3,z5,z6])],[(0,[z165,z53,z1,z3,z39,z6]),(0,[z189,z1,z2,z4,z5,z6]),(0,[z234,z7,z1,z3,z266,z5]),(0,[z11,z7,z1,z453,z36,z6]),(0,[z7,z1,z2,z3,z1208,z6]),(0,[z7,z1,z2,z3,z298,z75]),(0,[z7,z1,z2,z5,z730,z6])],[(0,[z189,z1,z2,z790,z5,z6]),(0,[z7,z1,z2,z3,z1209,z6]),(0,[z7,z356,z1,z2,z37,z3])],[(0,[z382,z1,z2,z57,z3,z6]),(0,[z7,z1,z2,z57,z514,z6]),(0,[z7,z1,z76,z3,z32,z5])],[(0,[z9,z7,z2,z641,z5,z6]),(0,[z7,z1,z2,z3,z1210,z6]),(0,[z7,z1,z2,z57,z3,z1211]),(0,[z7,z1,z2,z57,z15,z48]),(0,[z7,z1,z2,z3,z212,z261])],[(0,[z7,z1,z2,z3,z1212,z6]),(0,[z1160,z1,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z1213,z6]),(0,[z7,z1,z2,z3,z1214,z6]),(0,[z7,z1,z2,z3,z119,z39]),(0,[z20,z7,z1,z12,z13,z6])],[(1,[z7,z1,z2,z3,z741])],[(0,[z1215,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z1216,z6]),(0,[z7,z1,z2,z3,z1217,z6]),(0,[z7,z1218,z2,z3,z39,z6]),(0,[z1049,z1,z2,z3,z5,z6]),(0,[z7,z1,z724,z3,z5,z6])],[(0,[z7,z1,z2,z3,z1219,z6]),(0,[z7,z1,z2,z3,z1220,z6]),(0,[z7,z2,z453,z3,z35,z6])],[(0,[z528,z1,z2,z3,z26,z6]),(0,[z7,z2,z3,z5,z86,z546]),(0,[z7,z139,z2,z3,z5,z94]),(1,[z7,z2,z3,z5,z775])]],
   [[(0,[z892,z1,z231,z3,z5,z6])],[(0,[z309,z7,z1,z3,z17,z6]),(0,[z7,z1,z2,z3,z436,z39]),(0,[z7,z59,z2,z3,z86,z546]),(0,[z256,z1,z2,z3,z128,z6])],[(0,[z7,z1221,z2,z3,z5,z6]),(0,[z309,z7,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z212,z741])],[(0,[z7,z1,z1222,z2,z3,z6]),(0,[z1,z3,z415,z492,z39,z6]),(0,[z1172,z1,z2,z3,z5,z6])],[(0,[z7,z1,z3,z1223,z5,z6]),(0,[z1,z110,z3,z492,z5,z6]),(0,[z7,z1,z133,z3,z266,z6]),(0,[z7,z1,z2,z3,z1224,z6]),(1,[z7,z2,z3,z822,z6]),(0,[z7,z1,z2,z3,z119,z5]),(0,[z7,z1,z2,z3,z1225,z6]),(0,[z1168,z1,z2,z3,z39,z6]),(0,[z7,z1048,z2,z3,z26,z6]),(0,[z7,z1,z2,z427,z3,z6])],[(0,[z7,z1,z3,z557,z39,z6]),(0,[z7,z1,z231,z3,z70,z6]),(0,[z7,z559,z2,z453,z3,z6]),(0,[z20,z892,z1,z2,z3,z6])],[(0,[z7,z1,z2,z3,z1226,z6])],[(0,[z7,z303,z74,z3,z5,z6]),(0,[z7,z1,z2,z3,z39,z461]),(0,[z85,z20,z7,z2,z3,z22])],[(0,[z7,z1,z2,z3,z1227,z6]),(0,[z7,z1,z12,z13,z534,z6]),(0,[z7,z1218,z2,z3,z5,z6])],[(0,[z7,z1,z2,z601,z3,z217])],[(0,[z7,z1,z2,z3,z436,z5]),(0,[z7,z1,z2,z13,z25,z6]),(0,[z7,z1,z2,z57,z95,z6]),(0,[z7,z1,z912,z3,z5,z6])],[(0,[z7,z1,z2,z57,z3,z436]),(0,[z7,z1,z2,z3,z5,z1228])],[(0,[z7,z1,z2,z3,z1229,z6]),(0,[z1230,z7,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z116,z6]),(0,[z7,z1,z2,z3,z26,z350])],[(0,[z982,z7,z1,z3,z5,z6]),(0,[z1,z3,z36,z415,z39,z6])],[(0,[z1,z2,z3,z5,z602,z6]),(0,[z1,z2,z28,z790,z5,z6]),(0,[z7,z1,z1231,z2,z3,z6]),(0,[z1232,z1,z2,z3,z5,z6]),(0,[z1233,z1,z2,z3,z5,z6])],[(0,[z7,z2,z3,z436,z610,z5]),(0,[z7,z1,z2,z3,z1234,z6])]],
   [[(0,[z1235,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1236,z6])],[(0,[z309,z7,z1,z57,z3,z6]),(0,[z7,z316,z2,z3,z5,z6]),(0,[z7,z1,z2,z220,z3,z217]),(0,[z7,z1237,z2,z3,z5,z6]),(0,[z14,z269,z7,z1,z2,z6]),(0,[z7,z1,z2,z1238,z3,z6]),(0,[z7,z1,z1239,z2,z3,z6])],[(0,[z165,z1,z201,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z721]),(0,[z9,z7,z2,z3,z5,z219]),(0,[z7,z1,z2,z3,z5,z461]),(0,[z64,z7,z503,z2,z3,z6])],[(0,[z7,z1,z2,z133,z3,z436]),(0,[z7,z1,z2,z3,z1240,z6]),(0,[z20,z7,z1,z2,z3,z461]),(0,[z7,z1,z2,z3,z212,z663]),(0,[z7,z114,z1,z3,z26,z288]),(0,[z20,z7,z1,z1186,z3,z6])],[(0,[z7,z1,z2,z3,z140,z6]),(0,[z7,z1,z2,z25,z36,z6]),(0,[z7,z1,z3,z372,z39,z6]),(0,[z7,z1,z2,z3,z1241,z6])],[(0,[z165,z7,z1,z3,z24,z6]),(0,[z7,z1,z2,z1242,z3,z6])],[(0,[z632,z7,z1,z3,z39,z6]),(0,[z107,z1,z2,z3,z26,z6]),(0,[z312,z270,z1,z2,z3,z6])],[(0,[z1,z110,z3,z556,z5,z6]),(0,[z7,z1,z2,z57,z243,z6])],[(0,[z7,z1,z2,z790,z5,z6]),(0,[z7,z1,z3,z266,z39,z6]),(0,[z7,z1,z458,z3,z39,z6]),(0,[z7,z117,z1,z231,z3,z6]),(0,[z1,z2,z3,z5,z1243,z6]),(0,[z127,z1,z2,z3,z39,z6]),(0,[z20,z1,z820,z231,z3,z6])],[(0,[z166,z7,z1,z3,z903,z6]),(0,[z7,z1,z2,z3,z6,z1244]),(0,[z7,z1,z2,z762,z5,z6])],[(0,[z7,z1,z2,z3,z1130,z6]),(0,[z345,z1,z2,z3,z39,z6])],[(0,[z188,z91,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1245,z6]),(0,[z7,z2,z3,z5,z6,z1246]),(0,[z7,z1,z2,z3,z804,z6]),(0,[z7,z1,z2,z3,z26,z1077]),(0,[z7,z1,z231,z231,z3,z6]),(0,[z7,z1,z57,z3,z1247,z6])],[(0,[z7,z2,z3,z5,z6,z1248]),(0,[z7,z1,z2,z453,z3,z6])],[(0,[z7,z1,z2,z3,z1249,z6]),(0,[z7,z1,z2,z3,z6,z1250])],[(0,[z16,z82,z2,z3,z39,z6]),(0,[z7,z2,z3,z35,z5,z6]),(0,[z1251,z1,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1252,z6]),(0,[z269,z7,z1,z2,z130,z6])],[(0,[z189,z273,z1,z2,z4,z6]),(0,[z7,z1,z2,z3,z26,z267]),(0,[z11,z7,z1,z36,z39,z6]),(0,[z7,z230,z2,z3,z39,z6])]],
   [[(0,[z7,z1,z2,z3,z5,z1253]),(0,[z20,z7,z1,z825,z3,z6]),(0,[z7,z316,z2,z57,z3,z6])],[(0,[z7,z1,z2,z1254,z3,z6]),(0,[z7,z1255,z2,z3,z5,z6]),(0,[z382,z1,z2,z3,z39,z6]),(0,[z345,z7,z1,z3,z39,z6])],[(0,[z127,z1,z3,z36,z39,z6]),(0,[z7,z114,z1,z3,z265,z288]),(0,[z1256,z7,z2,z57,z3,z6])],[(0,[z7,z1,z2,z1257,z3,z6]),(0,[z20,z7,z2,z3,z610,z6]),(0,[z7,z1,z728,z3,z5,z6]),(0,[z7,z1,z2,z39,z6,z1258])],[(0,[z345,z1,z3,z36,z39,z6]),(0,[z7,z115,z2,z15,z3,z5])],[(0,[z16,z225,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z26,z6]),(0,[z7,z1,z2,z3,z1259,z6]),(0,[z7,z1,z1260,z3,z5,z6]),(0,[z7,z1,z3,z762,z5,z6]),(0,[z7,z222,z2,z3,z454,z6])],[(0,[z7,z1,z2,z3,z512,z6]),(0,[z494,z7,z1,z3,z492,z6]),(0,[z7,z1,z2,z1261,z3,z6]),(0,[z7,z1,z2,z3,z1262,z6]),(0,[z20,z7,z1,z2,z191,z6]),(0,[z20,z7,z1,z2,z194,z6])],[(0,[z7,z1,z231,z28,z3,z6]),(0,[z7,z1,z3,z5,z712,z288]),(0,[z7,z1,z3,z5,z6,z712]),(0,[z1263,z1,z2,z3,z5,z6])],[(0,[z7,z1264,z2,z3,z5,z6]),(0,[z234,z1,z2,z3,z5,z71]),(0,[z41,z1,z2,z405,z3,z6]),(0,[z7,z2,z57,z3,z1265,z6])],[(0,[z188,z91,z2,z57,z3,z6]),(0,[z371,z1,z2,z3,z39,z6]),(0,[z7,z1,z2,z3,z140,z94]),(0,[z1,z2,z3,z5,z6,z1266])],[(0,[z7,z1,z2,z1267,z3,z6]),(0,[z20,z382,z1,z2,z3,z6]),(0,[z7,z1,z498,z3,z36,z6]),(0,[z1094,z1,z2,z3,z26,z6]),(0,[z892,z1,z2,z3,z5,z6])],[(0,[z382,z1,z2,z3,z5,z6]),(0,[z7,z1,z3,z1268,z5,z6]),(0,[z166,z16,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z1269]),(0,[z7,z1,z2,z3,z5,z1270]),(0,[z7,z1,z3,z5,z1271,z6]),(0,[z7,z1,z2,z3,z26,z73]),(0,[z7,z1,z2,z3,z134,z6]),(0,[z7,z1,z2,z3,z1272,z6]),(0,[z7,z1,z231,z3,z22,z6])],[(0,[z285,z396,z1,z2,z3,z6]),(0,[z7,z1,z2,z3,z5,z1211])],[(0,[z53,z7,z1,z3,z24,z6]),(0,[z68,z7,z1,z3,z877,z6]),(0,[z7,z1273,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z5,z1274]),(0,[z7,z1275,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z274,z219]),(0,[z7,z673,z1,z3,z26,z6]),(0,[z20,z7,z1,z2,z15,z48])],[(0,[z7,z1,z3,z1130,z39,z6]),(0,[z7,z1,z3,z5,z6,z1276]),(0,[z20,z371,z1,z2,z3,z6]),(0,[z255,z7,z1,z2,z191,z6])]],
   [[(0,[z7,z1,z2,z3,z5,z1277]),(0,[z7,z1,z2,z3,z1278,z6])],[(0,[z7,z2,z907,z3,z5,z6]),(0,[z7,z1,z76,z231,z3,z6])],[(0,[z720,z1,z2,z3,z5,z6]),(0,[z7,z34,z1,z231,z3,z6]),(0,[z1279,z7,z1,z2,z3,z6])],[(0,[z9,z7,z2,z108,z39,z6]),(0,[z7,z1280,z2,z3,z5,z6]),(0,[z7,z114,z1,z231,z3,z6])],[(0,[z7,z1,z2,z1281,z3,z6]),(0,[z7,z1,z1282,z2,z3,z6]),(0,[z14,z7,z1,z2,z427,z62]),(0,[z7,z1,z2,z3,z5,z741])],[(0,[z7,z1,z2,z3,z1283,z6]),(0,[z7,z1,z2,z3,z1284,z6]),(0,[z1,z3,z26,z415,z39,z6]),(0,[z7,z1,z2,z3,z265,z6]),(0,[z14,z7,z1,z2,z634,z5]),(0,[z14,z7,z1,z231,z3,z6])],[(0,[z165,z644,z1,z3,z5,z6]),(0,[z7,z1,z2,z3,z1285,z6]),(0,[z7,z1,z529,z3,z39,z6]),(0,[z7,z1107,z2,z3,z26,z6])],[(0,[z736,z7,z1,z2,z5,z6]),(0,[z20,z96,z1,z2,z3,z6])],[(0,[z7,z59,z2,z3,z86,z350]),(0,[z7,z1,z36,z95,z39,z6]),(0,[z1,z2,z3,z39,z602,z6]),(0,[z7,z1,z523,z3,z39,z6]),(0,[z7,z2,z57,z3,z124,z6])],[(0,[z20,z406,z7,z2,z3,z6]),(0,[z7,z60,z1,z231,z3,z6])],[(0,[z309,z7,z1,z3,z39,z6]),(0,[z7,z1,z2,z3,z1286,z6]),(0,[z7,z1,z2,z3,z1287,z6]),(0,[z146,z7,z1,z231,z3,z6]),(0,[z7,z1,z2,z15,z5,z852])],[],[(0,[z7,z1,z2,z5,z6,z1258])],[(0,[z7,z59,z1,z231,z3,z6]),(0,[z7,z1,z2,z3,z212,z80])],[(0,[z9,z7,z2,z108,z5,z6]),(0,[z20,z7,z2,z3,z35,z6]),(0,[z437,z7,z1,z231,z3,z6]),(0,[z7,z1,z2,z3,z261,z741])],[(0,[z165,z1,z326,z3,z5,z6]),(0,[z189,z1,z2,z106,z5,z6]),(0,[z1288,z7,z1,z2,z3,z6]),(0,[z234,z7,z1,z2,z57,z3]),(0,[z7,z1,z231,z145,z3,z6])]],
   [[(0,[z20,z7,z1,z2,z3,z436]),(0,[z7,z2,z3,z5,z1289,z6]),(0,[z84,z1,z2,z3,z315,z6]),(0,[z127,z1,z12,z3,z39,z6]),(0,[z7,z1290,z2,z3,z5,z6])],[(0,[z7,z1,z12,z762,z5,z6]),(0,[z7,z1,z2,z15,z26,z48])],[(0,[z7,z1,z2,z3,z5,z1291]),(0,[z1292,z7,z1,z2,z3,z5]),(0,[z345,z356,z1,z2,z3,z5])],[(0,[z7,z1,z57,z3,z266,z6]),(0,[z7,z346,z2,z520,z3,z6])],[(0,[z7,z51,z1,z231,z3,z6]),(0,[z7,z1,z12,z13,z5,z6]),(0,[z20,z7,z1,z210,z3,z6])],[(0,[z1,z2,z3,z790,z5,z6])],[(0,[z1,z2,z3,z940,z143,z6]),(0,[z7,z1,z2,z231,z3,z6]),(0,[z255,z7,z1,z12,z13,z6]),(0,[z7,z2,z145,z347,z3,z217])],[(0,[z7,z1,z2,z3,z5,z1293])],[(0,[z7,z1,z965,z3,z5,z6]),(0,[z189,z1,z266,z4,z5,z6]),(0,[z7,z1,z2,z57,z430,z6]),(0,[z7,z1,z2,z3,z740,z6]),(0,[z269,z7,z1,z2,z498,z6])],[(0,[z82,z720,z2,z3,z5,z6]),(0,[z84,z1,z2,z3,z940,z6]),(0,[z7,z1,z2,z3,z5,z886]),(0,[z7,z316,z2,z3,z39,z6])],[(0,[z68,z1,z2,z28,z69,z6]),(0,[z7,z500,z2,z3,z518,z6])],[(0,[z16,z2,z3,z639,z5,z6]),(0,[z7,z1294,z2,z3,z5,z6]),(0,[z7,z1,z2,z3,z1295,z6]),(0,[z7,z1,z2,z1296,z3,z6]),(0,[z7,z2,z3,z1297,z5,z6]),(0,[z96,z1,z76,z3,z5,z93]),(0,[z20,z1,z2,z3,z602,z6])],[(0,[z7,z346,z2,z3,z86,z6]),(0,[z7,z1,z2,z3,z1298,z6]),(0,[z771,z1,z2,z3,z5,z6]),(0,[z255,z7,z1,z210,z3,z6])],[(0,[z7,z1,z1299,z2,z3,z6]),(0,[z7,z1,z231,z3,z143,z6]),(0,[z7,z60,z2,z3,z5,z546]),(0,[z7,z1,z2,z3,z1300,z6]),(0,[z527,z7,z1,z2,z3,z147])],[(0,[z7,z1,z2,z3,z1301,z6]),(0,[z1,z2,z3,z5,z72,z721])],[(0,[z7,z1,z2,z57,z111,z6]),(0,[z7,z1,z2,z3,z1302,z6]),(0,[z7,z1,z2,z3,z5,z776]),(0,[z7,z1,z2,z57,z264,z6]),(0,[z7,z1,z231,z1303,z3,z6])]],
   [[(0,[z200,z7,z1,z231,z3,z6]),(0,[z374,z1,z2,z3,z26,z6]),(0,[z14,z7,z2,z3,z5,z124]),(0,[z7,z1,z2,z5,z852,z62])],[(0,[z7,z1,z2,z1304,z3,z6]),(0,[z7,z1,z110,z231,z3,z6]),(0,[z9,z7,z2,z3,z5,z267]),(0,[z7,z51,z74,z57,z3,z6]),(0,[z7,z1,z210,z3,z26,z6]),(0,[z7,z1305,z2,z3,z5,z6])],[(0,[z7,z1,z2,z3,z1306,z6]),(0,[z7,z59,z2,z3,z86,z6])],[(0,[z188,z91,z2,z3,z39,z6]),(0,[z7,z2,z3,z610,z5,z6]),(0,[z20,z7,z1,z2,z653,z6]),(0,[z20,z7,z559,z2,z3,z6]),(0,[z7,z356,z1,z3,z36,z39])],[(0,[z1,z2,z3,z39,z6,z1266])],[(0,[z1003,z7,z1,z3,z266,z6]),(0,[z7,z1,z2,z1307,z3,z6]),(1,[z7,z1,z762,z5,z6]),(0,[z702,z7,z1,z3,z39,z6]),(0,[z7,z1,z2,z3,z416,z362])],[(0,[z166,z7,z3,z610,z5,z6]),(0,[z7,z1,z2,z3,z314,z261]),(0,[z7,z2,z3,z35,z39,z6]),(0,[z7,z1,z2,z25,z79,z6]),(0,[z7,z1,z1308,z231,z3,z6]),(0,[z1256,z7,z2,z3,z5,z6])],[(0,[z7,z1,z3,z1247,z5,z6])],[(0,[z406,z234,z7,z2,z3,z5]),(0,[z7,z1309,z1,z2,z3,z6])],[(0,[z7,z586,z1,z3,z39,z6]),(0,[z7,z1,z1310,z2,z3,z6]),(0,[z7,z1,z231,z43,z3,z6]),(0,[z20,z7,z114,z1,z3,z288]),(0,[z7,z1,z2,z3,z1311,z6]),(0,[z20,z7,z737,z2,z3,z6])],[(0,[z1,z2,z3,z70,z491,z6]),(0,[z68,z1,z2,z28,z29,z6]),(0,[z345,z1,z13,z3,z5,z6]),(0,[z7,z356,z2,z3,z35,z5])],[(0,[z20,z7,z1,z2,z578,z6]),(0,[z1312,z1,z2,z3,z5,z6])],[(0,[z7,z1,z1024,z3,z5,z6]),(0,[z7,z51,z74,z3,z149,z6]),(0,[z7,z1313,z1,z3,z5,z6]),(0,[z7,z1314,z1,z2,z3,z6]),(0,[z7,z114,z1,z3,z364,z288])],[(0,[z7,z358,z2,z3,z5,z94]),(0,[z1315,z1,z2,z3,z5,z6]),(0,[z7,z2,z3,z5,z1265,z6])],[(0,[z7,z1,z2,z3,z491,z6]),(0,[z7,z1,z3,z534,z39,z6])],[(0,[z188,z7,z1,z231,z3,z6]),(0,[z245,z1,z2,z4,z5,z6]),(0,[z7,z1316,z2,z3,z5,z6]),(0,[z7,z1,z2,z57,z3,z797])]]]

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
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 504).take 495) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 999).take 399) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1398)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [504, 495, 399] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 137).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 137).take 118).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 255).take 120).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 375).take 113).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 488).take 24).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [137, 118, 120, 113, 24] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_nil pcend)))))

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

end PEqualNP.Outside.L_meta_81935

theorem PEqualNP.Outside.L_meta_81935 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264008 * 2 ^ 32 + 3940606080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3940606080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_81935.solve