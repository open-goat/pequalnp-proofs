import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_82243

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
  Nat.testBit (3900737664 * 2 ^ 32 + 3900702720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x8410076dbbc1ddd5#64 ++ 0x2210401db6ef0777#64 ++ 0xb7fb0fffffc3ffdf#64 ++ 0xdedfec3fffff0fff#64 : BitVec 256),
   (0x420970b6dddc2ecc#64 ++ 0x910825c2db7770bb#64 ++ 0xdb7df0fffffc3fef#64 ++ 0xef6df7c3fffff0ff#64 : BitVec 256),
   (0x2145bb1b86eec343#64 ++ 0x888516ec6e1bbb0d#64 ++ 0xfddfff1f87ffc3f6#64 ++ 0xf7f77ffc7e1fff0f#64 : BitVec 256),
   (0x10c2ddc3e8777400#64 ++ 0x78430b770fa1ddd0#64 ++ 0xfeefffe3f87ffc3b#64 ++ 0x7bfbbfff8fe1fff0#64 : BitVec 256),
   (0xf03feefc003bbb80#64 ++ 0x07c0ffbbf000eeee#64 ++ 0xef8ffffc007ffffc#64 ++ 0x7fbe3ffff001ffff#64 : BitVec 256),
   (0x0fffffff77000000#64 ++ 0x003ffffffddc0000#64 ++ 0xf0f1ffffff80003f#64 ++ 0x83c3c7fffffe0000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [13, 8]⟩, ⟨.and, [14, 11]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0fffffff77000000 0x003ffffffddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1 : W := mkw 0x10c2ddc3e0777000 0x08430b770f81ddc0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z2 : W := mkw 0x2145bb1b86eec343 0x888516ec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z3 : W := mkw 0x420970b6dddc2ecc 0x910825c2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z4 : W := mkw 0x8410076dbbc1ddd5 0x2210401db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z5 : W := mkw 0xf03feefc003bbb80 0x07c0ffbbf000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z6 : W := mkw 0x0f3ffefe57000000 0x003cfffbf95c0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z7 : W := mkw 0x10c2ddc3e8777400 0x78430b770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z8 : W := mkw 0x00000541a8415400 0x2000001506a10550 0xb6eb0fe3f843fc1b 0x5adbac3f8fe10ff0

def z9 : W := mkw 0x04c01103fbc44455 0x781300440fef1111 0x10700003ff800003 0x8041c0000ffe0000

def z10 : W := mkw 0x94d2dfeffbf7fdd5 0x7a534b7fbfefdff7 0xffffffffffffffff 0xffffffffffffffff

def z11 : W := mkw 0x2000000080eec343 0x888000000203bb0d 0x0d0e0000007fc3c0 0x743438000001ff0f

def z12 : W := mkw 0x8410076d33019980 0x0210401db4cc0666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z13 : W := mkw 0x4000000088dc2ecc 0x91000000022370bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z14 : W := mkw 0xc01966fc0019bb80 0x0300659bf00066ee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z15 : W := mkw 0x3007eed8003bb300 0x00c01fbb6000eecc 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z16 : W := mkw 0x8000000088c1ddd5 0x2200000002230777 0x070a00000043ffc0 0x5c1c280000010fff

def z17 : W := mkw 0x0fc0110377000000 0x003f00440ddc0000 0x10700003ff800003 0x8041c0000ffe0000

def z18 : W := mkw 0xe43d223c13888bd5 0x0790f488f04e222f 0x0110001c078003c4 0x84044000701e000f

def z19 : W := mkw 0x0ffffbbf77000000 0x003fffeefddc0000 0x5070f01fff800027 0x8141c3c07ffe0000

def z20 : W := mkw 0x50eaddc3e8777400 0x7d43ab770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z21 : W := mkw 0x01c2ddc366000000 0x00070b770d980000 0xf0f1ffe3ff80003b 0x83c3c7ff8ffe0000

def z22 : W := mkw 0xf43feefc313bbb80 0x07d0ffbbf0c4eeee 0xefaffffc787ffffd 0x7fbebffff1e1ffff

def z23 : W := mkw 0xee3d223c11088b80 0x07b8f488f044222e 0x0100001c000003c4 0x040400007000000f

def z24 : W := mkw 0x020970b655000000 0x000825c2d9540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z25 : W := mkw 0x04000101bbc04455 0x2010000406ef0111 0x10700003ff800003 0x8041c0000ffe0000

def z26 : W := mkw 0x400960b400182a80 0x01002582d00060aa 0xcb0df0fc007c3fec 0x6f2c37c3f001f0ff

def z27 : W := mkw 0x420970b655982acc 0x810825c2d95660ab 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z28 : W := mkw 0xffffffff773bbb80 0x07fffffffddceeee 0xffffffffffffffff 0xffffffffffffffff

def z29 : W := mkw 0x00000565b9c15cc4 0x2000001596e70573 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z30 : W := mkw 0x10c28d4120235000 0x68430a3504808d40 0x24820f000003c010 0x1092083c00000f00

def z31 : W := mkw 0xe43d223c11088b94 0x0790f488f044222e 0x0100001c000003c4 0x040400007000000f

def z32 : W := mkw 0x3167bb1b86eec343 0x8cc59eec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z33 : W := mkw 0xf03d223c003bbb80 0x07c0f488f000eeee 0x0f0e001c007fffc4 0x7c3c38007001ffff

def z34 : W := mkw 0x4aab70b6dddc2ecc 0x912aadc2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z35 : W := mkw 0x0000000088c04455 0x2000000002230111 0x0000000000000000 0x0000000000000000

def z36 : W := mkw 0x10c2ddc360373000 0x58430b770d80dcc0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z37 : W := mkw 0x8410076db3c1d9c1 0x0210401db6cf0767 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z38 : W := mkw 0x01c01103eec44443 0xf80700440fbb1111 0x10700003ff800003 0x8041c0000ffe0000

def z39 : W := mkw 0x01c7ffdb66000000 0x00071fff6d980000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z40 : W := mkw 0xefffffff772a8b80 0x07bffffffddcaa2e 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z41 : W := mkw 0xc000000088dd3edc 0xb3000000022374fb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z42 : W := mkw 0x06001103ffc4445d 0xb01800440fff1111 0x10700003ff800003 0x8041c0000ffe0000

def z43 : W := mkw 0x1002ccc000333000 0x00400b330000ccc0 0xee8fffe0007ffc38 0x7bba3fff8001fff0

def z44 : W := mkw 0x10c2ddc360333000 0x00430b770d80ccc0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z45 : W := mkw 0x2005bb1b86eec341 0x808016ec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z46 : W := mkw 0x8000000088c0cdd5 0x2200000002230337 0x01000000000003c0 0x040400000000000f

def z47 : W := mkw 0x108244c068113400 0x7042091301a044d0 0x022000e078003c09 0x0808800381e000f0

def z48 : W := mkw 0x2145331b86ccc343 0x888514cc6e1b330d 0x1150001f878003c6 0x844540007e1e000f

def z49 : W := mkw 0xffffffff772b9b80 0x07fffffffddcae6e 0xf5f3ffffff83c3ff 0x97d7cffffffe0f0f

def z50 : W := mkw 0xa015ae7c002b9b80 0x028056b9f000ae6e 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z51 : W := mkw 0xc2097092ccddffdd 0xb30825c24b3377ff 0x4f0ef000007fffe0 0x7d3c3bc00001ffff

def z52 : W := mkw 0x0410076d33000000 0x0010401db4cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z53 : W := mkw 0x2005ba1a84ee8340 0x808016e86a13ba0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z54 : W := mkw 0x2145bb1b062a8300 0x008516ec6c18aa0c 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z55 : W := mkw 0x420970b655182a80 0x010825c2d95460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z56 : W := mkw 0x2005aa18002a8300 0x008016a86000aa0c 0xed8fff1c007fc3f4 0x77b63ffc7001ff0f

def z57 : W := mkw 0xf17fffff86fffbc3 0x8fc5fffffe1bffef 0xffdfffff87fffffe 0xffff7ffffe1fffff

def z58 : W := mkw 0x00008d41a8635400 0x2000023506a18d50 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z59 : W := mkw 0x80108e6c00239980 0x02004239b0008e66 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z60 : W := mkw 0xd03a44e400113880 0x0740e913900044e2 0x020000e000003c08 0x08080003800000f0

def z61 : W := mkw 0x00005082c8542400 0x100001420b215090 0xda6df0e3f87c3c2b 0x6b69b7c38fe1f0f0

def z62 : W := mkw 0x528a44e479113c8c 0x714a291391e444f2 0x022000e078003c09 0x0808800381e000f0

def z63 : W := mkw 0x52cbfdf7fdff7ecc 0xf94b2ff7dff7fdfb 0xffffffffffffffff 0xffffffffffffffff

def z64 : W := mkw 0xc619223c17888bdd 0x83186488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z65 : W := mkw 0x0000002499c00cc4 0x0000000092670033 0x937900ffffc03fcf 0xce4de403ffff00ff

def z66 : W := mkw 0x8010066c00019980 0x02004019b0000666 0xa78b0ffc0043ffdc 0x5e9e2c3ff0010fff

def z67 : W := mkw 0x8010066c99c19dc4 0x02004019b2670677 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z68 : W := mkw 0x00c2ddc360000000 0x00030b770d800000 0xf0e1ffe3f800003b 0x03c387ff8fe00000

def z69 : W := mkw 0xff3feefc173bbb80 0x07fcffbbf05ceeee 0xef9ffffc07fffffc 0xffbe7ffff01fffff

def z70 : W := mkw 0x4000000088cc0ecc 0x910000000223303b 0x01000000000003c0 0x040400000000000f

def z71 : W := mkw 0x8410074922019100 0x0210401d24880644 0x24820f000003c010 0x1092083c00000f00

def z72 : W := mkw 0x0041b91384ee4240 0x880106e44e13b909 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z73 : W := mkw 0x02cbf8b655000000 0x000b2fe2d9540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z74 : W := mkw 0x420973bfdfdcefcd 0x910825ceff7f73bf 0xffffffffffffffff 0xffffffffffffffff

def z75 : W := mkw 0x02001103dfc4444d 0x900800440f7f1111 0x10700003ff800003 0x8041c0000ffe0000

def z76 : W := mkw 0xfd3feefc023bbb80 0x07f4ffbbf008eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z77 : W := mkw 0xf005aa18003bbb80 0x07c016a86000eeee 0xef8fff1c007ffff4 0x7fbe3ffc7001ffff

def z78 : W := mkw 0x2005ab19022a8300 0x008016ac6408aa0c 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z79 : W := mkw 0xf43feffd333bbb80 0x07d0ffbff4cceeee 0xffffffffffffffff 0xffffffffffffffff

def z80 : W := mkw 0x9012ceec0033b980 0x02404b3bb000cee6 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z81 : W := mkw 0x1002dcc2c8773400 0x10400b730b21dcd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z82 : W := mkw 0x05401103bfc44457 0xa81500440eff1111 0x10700003ff800003 0x8041c0000ffe0000

def z83 : W := mkw 0x400960b499d82ec4 0x01002582d26760bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z84 : W := mkw 0x000055c3e8557400 0x300001570fa155d0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z85 : W := mkw 0x003feefc00000000 0x0000ffbbf0000000 0xe081fffc0000003c 0x038207fff0000000

def z86 : W := mkw 0xffffffff773bb300 0x07fffffffddceecc 0xfcf7ffffffbfc03f 0xb3f3dffffffeff00

def z87 : W := mkw 0x0000508240102000 0x0000014209004080 0xda6df0e3f87c3c2b 0x6b69b7c38fe1f0f0

def z88 : W := mkw 0x2145ab1906aac343 0x888516ac641aab0d 0xed9fff1c07ffc3f4 0xf7b67ffc701fff0f

def z89 : W := mkw 0x0df68f4922000000 0x0037da3d24880000 0x20800f0000000010 0x0082003c00000000

def z90 : W := mkw 0x4df68f49aadc2ecc 0x9137da3d26ab70bb 0x2b8c0f00007c3fd0 0x6cae303c0001f0ff

def z91 : W := mkw 0x0000030982c0c141 0x0000000c260b0305 0xb5db0f1f87c3c3d6 0xd6d76c3c7e1f0f0f

def z92 : W := mkw 0xa555bf7fbfefdfd7 0xaa9556fdfeffbf7f 0xffffffffffffffff 0xffffffffffffffff

def z93 : W := mkw 0x0140110386c44043 0x880500440e1b1101 0x1050000387800002 0x804140000e1e0000

def z94 : W := mkw 0x10c2d88240362000 0x58430b620900d880 0x4804f000003c0020 0x212013c00000f000

def z95 : W := mkw 0x8410022c138089d5 0x02104008b04e0227 0x0110001c078003c4 0x84044000701e000f

def z96 : W := mkw 0x2fffffff77088300 0x00bffffffddc220c 0xf1f1ffffff8003ff 0x87c7c7fffffe000f

def z97 : W := mkw 0x420840a459102c8c 0x11082102916440b2 0x022000e078003c09 0x0808800381e000f0

def z98 : W := mkw 0xd23b74f6dddd3ecc 0x9748edd3db7774fb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z99 : W := mkw 0x0001331b86ccc341 0x800004cc6e1b330d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z100 : W := mkw 0xc61977ffffddffdd 0xb31865dfffff77ff 0xffffffffffffffff 0xffffffffffffffff

def z101 : W := mkw 0xf43feefc133bbb80 0x07d0ffbbf04ceeee 0xef9ffffc07fffffc 0xffbe7ffff01fffff

def z102 : W := mkw 0x5000000088ff7ecc 0xf94000000223fdfb 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z103 : W := mkw 0x1cf2ddc3e8777400 0x7873cb770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z104 : W := mkw 0xbdf68f4922239100 0x06f7da3d24888e44 0x24820f000003c010 0x1092083c00000f00

def z105 : W := mkw 0x400960b488dc2ecc 0x91002582d22370bb 0xcb0df0fc007c3fec 0x6f2c37c3f001f0ff

def z106 : W := mkw 0x841007492201d111 0x2210401d24880744 0x24820f000003c010 0x1092083c00000f00

def z107 : W := mkw 0x3000000088fff743 0xf8c000000223ffdd 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z108 : W := mkw 0x00c01103e8444400 0x780300440fa11110 0x10600003f8000003 0x004180000fe00000

def z109 : W := mkw 0x0040990388664400 0x080102640e219910 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z110 : W := mkw 0xe03d223c88c9dfd5 0x2780f488f223277f 0x070a001c0043ffc4 0x5c1c280070010fff

def z111 : W := mkw 0x014011039fc44447 0x880500440e7f1111 0x10700003ff800003 0x8041c0000ffe0000

def z112 : W := mkw 0x0fc971b777000000 0x003f25c6dddc0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z113 : W := mkw 0x000130369dcc0ec4 0x800004c0da77303b 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z114 : W := mkw 0x4fffffffffdc2ecc 0x913fffffffff70bb 0xfbfdfffffffc3fff 0xefeff7fffffff0ff

def z115 : W := mkw 0xd23a44e459113c8c 0x1748e913916444f2 0x022000e078003c09 0x0808800381e000f0

def z116 : W := mkw 0x03401103dfc4444f 0x980d00440f7f1111 0x10700003ff800003 0x8041c0000ffe0000

def z117 : W := mkw 0x034dfbbf57000000 0x000d37eefd5c0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z118 : W := mkw 0xd17a55e786d578c3 0x8f45e9579e1b55e3 0x125000e387803c0a 0x884940038e1e00f0

def z119 : W := mkw 0xa555bf7fb7efdbc3 0x8a9556fdfedfbf6f 0xffffffffffffffff 0xffffffffffffffff

def z120 : W := mkw 0x61448b098afeefcf 0x9985122c262bfbbf 0x2f8e0f00007fffd0 0x7cbe383c0001ffff

def z121 : W := mkw 0x722ff892443e2208 0x95c8bfe24910f888 0x4804f000003c0020 0x212013c00000f000

def z122 : W := mkw 0x8dd0076dbbc1ddd5 0x2237401db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z123 : W := mkw 0x02ffffff75000000 0x000bfffffdd40000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z124 : W := mkw 0x10c2ddc368377400 0x78430b770da0ddd0 0x6ea6ffe0783ffc39 0x39ba9bff81e0fff0

def z125 : W := mkw 0x043feffd33000000 0x0010ffbff4cc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z126 : W := mkw 0x1002cdc1a8737400 0x20400b3706a1cdd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z127 : W := mkw 0x0400010133000000 0x0010000404cc0000 0x10700003ff800003 0x8041c0000ffe0000

def z128 : W := mkw 0x702fe890003a2200 0x05c0bfa24000e888 0x4804f000003c0020 0x212013c00000f000

def z129 : W := mkw 0x0000032d9bc0cdc5 0x0000000cb66f0337 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z130 : W := mkw 0x630d223c17888bcf 0x818c3488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z131 : W := mkw 0x7beff892443a2200 0x05efbfe24910e888 0x4804f000003c0020 0x212013c00000f000

def z132 : W := mkw 0x000050a6d9d42cc4 0x100001429b6750b3 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z133 : W := mkw 0x0001301284cc0240 0x800004c04a133009 0xd95df01f87fc03e6 0xe76577c07e1ff00f

def z134 : W := mkw 0x634dfbbfdffeefcf 0x998d37eeff7ffbbf 0xffffffffffffffff 0xffffffffffffffff

def z135 : W := mkw 0x420970b65d182e8c 0x110825c2d97460ba 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z136 : W := mkw 0x8df68f492201d111 0x2237da3d24880744 0x24820f000003c010 0x1092083c00000f00

def z137 : W := mkw 0xffc01103773bbb80 0x07ff00440ddceeee 0x1f7e0003ffffffc3 0xfc7df8000fffffff

def z138 : W := mkw 0x4000000088dc6ecc 0xf9000000022371bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z139 : W := mkw 0x0000000088c4444f 0x9800000002231111 0x0000000000000000 0x0000000000000000

def z140 : W := mkw 0x2041b91384eec343 0x888106e44e13bb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z141 : W := mkw 0x31c7ffdbeefff743 0xf8c71fff6fbbffdd 0xffffffffffffffff 0xffffffffffffffff

def z142 : W := mkw 0xf03f66fc0019bb80 0x07c0fd9bf00066ee 0x030000fc00003fcc 0x0c0c0003f00000ff

def z143 : W := mkw 0x2145bb1b06aa8343 0x808516ec6c1aaa0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z144 : W := mkw 0x0ff69f4b77000000 0x003fda7d2ddc0000 0x30f00f03ff800013 0x80c3c03c0ffe0000

def z145 : W := mkw 0xf23ffefeddffbfcc 0x97c8fffbfb77feff 0xffffffffffffffff 0xffffffffffffffff

def z146 : W := mkw 0xbfffffff77239100 0x06fffffffddc8e44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z147 : W := mkw 0x702fecd0003b3200 0x05c0bfb34000ecc8 0xee8fffe0007ffc38 0x7bba3fff8001fff0

def z148 : W := mkw 0xef3d223c17088b80 0x07bcf488f05c222e 0x0110001c078003c4 0x84044000701e000f

def z149 : W := mkw 0x2105aa1806aa8343 0x808416a8601aaa0d 0xed9fff1c07ffc3f4 0xf7b67ffc701fff0f

def z150 : W := mkw 0xdeba44e471113880 0x077ae91391c444e2 0x022000e078003c09 0x0808800381e000f0

def z151 : W := mkw 0xef3d223c17888bd5 0x07bcf488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z152 : W := mkw 0x0000880000220000 0x0000022000008800 0xec8fff00007fc030 0x73b23ffc0001ff00

def z153 : W := mkw 0xe000000088dcafcc 0x97800000022372bf 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z154 : W := mkw 0x420970b6ddd82ec4 0x010825c2db7760bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z155 : W := mkw 0x528b70b6dddc2ecc 0xd14a2dc2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z156 : W := mkw 0xfebffefe753bbb80 0x07fafffbf9d4eeee 0xffffffffffffffff 0xffffffffffffffff

def z157 : W := mkw 0x0ff7bf5b77000000 0x003fdefd6ddc0000 0xf0f1ff1fff800037 0x83c3c7fc7ffe0000

def z158 : W := mkw 0x841044e479113c94 0x3210411391e444f2 0x022000e078003c09 0x0808800381e000f0

def z159 : W := mkw 0x05548f6d33000000 0x0015523db4cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z160 : W := mkw 0x21c5bb1beeeec743 0xf88716ec6fbbbb1d 0xfdffff1fffffc3f7 0xf7f7fffc7fffff0f

def z161 : W := mkw 0x2145b812042e0202 0x888516e04810b808 0x4804f000003c0020 0x212013c00000f000

def z162 : W := mkw 0xa555bc763d2f1e96 0xaa9556f1d8f4bc7a 0x4a24f0e0783c3c29 0x292893c381e0f0f0

def z163 : W := mkw 0x4001201088dc2ecc 0x91000480422370bb 0xcb0df01c007c3fe4 0x6f2c37c07001f0ff

def z164 : W := mkw 0xb0368e4800239100 0x06c0da3920008e44 0x24820f000003c010 0x1092083c00000f00

def z165 : W := mkw 0x0beff89244000000 0x002fbfe249100000 0x4000f00000000020 0x010003c000000000

def z166 : W := mkw 0x8fffffff77019980 0x023ffffffddc0666 0xf7fbffffffc3ffff 0xdfdfefffffff0fff

def z167 : W := mkw 0x8000000088c15cd5 0x2200000002230573 0x0200000000003c00 0x08080000000000f0

def z168 : W := mkw 0xf0bfeefc203bbb80 0x67c2ffbbf080eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z169 : W := mkw 0x0249f9b755000000 0x000927e6dd540000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z170 : W := mkw 0xe03d223c00088b80 0x0780f488f000222e 0x0100001c000003c4 0x040400007000000f

def z171 : W := mkw 0x73cff892443e220a 0xd9cf3fe24910f888 0x4804f000003c0020 0x212013c00000f000

def z172 : W := mkw 0x00409d43a8675400 0x280102750ea19d50 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z173 : W := mkw 0xa5548f492223d113 0x2a95523d24888f44 0x24820f000003c010 0x1092083c00000f00

def z174 : W := mkw 0xdfffffff77113880 0x077ffffffddc44e2 0xf2f1ffffff803c3f 0x8bcbc7fffffe00f0

def z175 : W := mkw 0x108244e479113c84 0x7042091391e444f2 0x022000e078003c09 0x0808800381e000f0

def z176 : W := mkw 0xf23ffefe553bbb80 0x07c8fffbf954eeee 0xffffffffffffffff 0xffffffffffffffff

def z177 : W := mkw 0x21448f492223d103 0x2885123d24888f44 0x24820f000003c010 0x1092083c00000f00

def z178 : W := mkw 0x0200100255000000 0x0008004009540000 0x10700003ff800003 0x8041c0000ffe0000

def z179 : W := mkw 0x02001002ddc4044c 0x900800400b771011 0x10700003ff800003 0x8041c0000ffe0000

def z180 : W := mkw 0x2105221806888343 0x80841488601a220d 0x0110001c078003c4 0x84044000701e000f

def z181 : W := mkw 0x04c0110373000000 0x001300440dcc0000 0x10700003ff800003 0x8041c0000ffe0000

def z182 : W := mkw 0xf000000088ffffd5 0x7fc000000223ffff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z183 : W := mkw 0x40005082c8dc2ecc 0x910001420b2370bb 0xdb6df0e3f87c3feb 0x6f6db7c38fe1f0ff

def z184 : W := mkw 0x0fffaf7d37000000 0x003ffebdf4dc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z185 : W := mkw 0xd2ba44e479113c8c 0x774ae91391e444f2 0x022000e078003c09 0x0808800381e000f0

def z186 : W := mkw 0x0eba44e471000000 0x003ae91391c40000 0x002000e078000009 0x0000800381e00000

def z187 : W := mkw 0x420970b6551c2a88 0x910825c2d95470aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z188 : W := mkw 0x00c0110360000000 0x000300440d800000 0x10600003f8000003 0x004180000fe00000

def z189 : W := mkw 0x9412cfedbbf3fdd5 0x22504b3fb6efcff7 0xffffffffffffffff 0xffffffffffffffff

def z190 : W := mkw 0x6fffffff773e220a 0x99bffffffddcf888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z191 : W := mkw 0x0040990380664000 0x080102640e019900 0xfccfff03807fc032 0x73f33ffc0e01ff00

def z192 : W := mkw 0x0dc0010133000000 0x0037000404cc0000 0x10700003ff800003 0x8041c0000ffe0000

def z193 : W := mkw 0xe03feefc00088b80 0x0780ffbbf000222e 0xe181fffc000003fc 0x078607fff000000f

def z194 : W := mkw 0x420970b6551c2208 0x910825c2d9547088 0xd875f0ffffbc002f 0xa361d7c3fffef000

def z195 : W := mkw 0x800000000001d111 0x2200000000000744 0x040200000003c000 0x1010080000000f00

def z196 : W := mkw 0x1082ccc068333400 0x70420b3301a0ccd0 0xeeafffe0787ffc39 0x7bbabfff81e1fff0

def z197 : W := mkw 0x8fffffff77019100 0x023ffffffddc0644 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z198 : W := mkw 0x420920349ddc2ecc 0x91082480d27770bb 0x0b1c001c07fc3fc4 0xec2c7000701ff0ff

def z199 : W := mkw 0x0000030902008100 0x0000000c24080204 0xb5db0f1f87c3c3d6 0xd6d76c3c7e1f0f0f

def z200 : W := mkw 0x0fc01103ffc44457 0xa83f00440fff1111 0x10700003ff800003 0x8041c0000ffe0000

def z201 : W := mkw 0x94d2dfef7323d111 0x6a534b7fbdcc8f44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z202 : W := mkw 0x00017092ccdc2640 0x900005c24b337099 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z203 : W := mkw 0x2145bb1b0622c103 0x088516ec6c188b04 0xf4d3ff1f8783c036 0x93d34ffc7e1e0f00

def z204 : W := mkw 0x2ffffffff7eec343 0x88bfffffffdfbb0d 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z205 : W := mkw 0x94d28f492223d111 0x6a534a3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z206 : W := mkw 0x0619277d37000000 0x0018649df4dc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z207 : W := mkw 0x2fffffff77080202 0x80bffffffddc2008 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z208 : W := mkw 0x0141b91386ee4243 0x880506e44e1bb909 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z209 : W := mkw 0x42097092441c2208 0x910825c249107088 0x4804f000003c0020 0x212013c00000f000

def z210 : W := mkw 0x441967fd33182a80 0x0110659ff4cc60aa 0xfbfdfffffffc3fff 0xefeff7fffffff0ff

def z211 : W := mkw 0x2105aa1886eec343 0x888416a8621bbb0d 0xed9fff1c07ffc3f4 0xf7b67ffc701fff0f

def z212 : W := mkw 0x80000541a8c1ddd5 0x2200001506a30777 0x278a0f000043ffd0 0x5c9e283c00010fff

def z213 : W := mkw 0xf002ccc0003bbb80 0x07c00b330000eeee 0xef8fffe0007ffff8 0x7fbe3fff8001ffff

def z214 : W := mkw 0x4fffffff77182a80 0x013ffffffddc60aa 0xfbfdfffffffc3fff 0xefeff7fffffff0ff

def z215 : W := mkw 0x8000000000019980 0x0200000000000666 0x070a00000043ffc0 0x5c1c280000010fff

def z216 : W := mkw 0x50c28d41a8ff7ecc 0xf9430a3506a3fdfb 0x2f8e0f00007fffd0 0x7cbe383c0001ffff

def z217 : W := mkw 0x0fc0110377004000 0x683f00440ddc0100 0x10700003ff800003 0x8041c0000ffe0000

def z218 : W := mkw 0x2005ab1982eac341 0x008016ac660bab0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z219 : W := mkw 0xb4368f492223d111 0x26d0da3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z220 : W := mkw 0x0140110306000000 0x000500440c180000 0x1050000387800002 0x804140000e1e0000

def z221 : W := mkw 0x2fc5bb1bf7eec343 0x88bf16ec6fdfbb0d 0xfdffff1fffffc3f7 0xf7f7fffc7fffff0f

def z222 : W := mkw 0x4000000088d82ec4 0x01000000022360bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z223 : W := mkw 0xf0368e48003bbb80 0x07c0da392000eeee 0x2f8e0f00007fffd0 0x7cbe383c0001ffff

def z224 : W := mkw 0x2145bb1b8eeec74f 0x988516ec6e3bbb1d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z225 : W := mkw 0x21448b090222c103 0x0885122c24088b04 0x24820f000003c010 0x1092083c00000f00

def z226 : W := mkw 0x31c7bf5ba6efd343 0xe8c71efd6e9bbf4d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z227 : W := mkw 0x0fffffff77011000 0x003ffffffddc0440 0xf6fbffffffc3fc3f 0xdbdbefffffff0ff0

def z228 : W := mkw 0x90d2dfefe877fd80 0x7a434b7fbfa1dff6 0xffeffffff87fffff 0x7fffbfffffe1ffff

def z229 : W := mkw 0x0ffd333f77000000 0x003ff4ccfddc0000 0x1070001fff800007 0x8041c0007ffe0000

def z230 : W := mkw 0x0f3d223c17000000 0x003cf488f05c0000 0x0010001c07800004 0x80004000701e0000

def z231 : W := mkw 0x0000000088c1d541 0x2000000002230755 0x070a00000043ffc0 0x5c1c280000010fff

def z232 : W := mkw 0x00000749aac1d541 0x2000001d26ab0755 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z233 : W := mkw 0xb000000088ffffd7 0xfac000000223ffff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z234 : W := mkw 0xd43a44e439113c94 0x2750e91390e444f2 0x022000e078003c09 0x0808800381e000f0

def z235 : W := mkw 0xa515223c17888bd7 0x82945488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z236 : W := mkw 0x841007493301d111 0x2210401d24cc0744 0x34f20f03ff83c013 0x90d3c83c0ffe0f00

def z237 : W := mkw 0x614dfbbf86feebc3 0x898537eefe1bfbaf 0xffdfffff87fffffe 0xffff7ffffe1fffff

def z238 : W := mkw 0xc000000088ddffdd 0xb3000000022377ff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z239 : W := mkw 0x10c2d882c8766400 0x78430b620b21d990 0x4804f000003c0020 0x212013c00000f000

def z240 : W := mkw 0x7fffffff773a2200 0x05fffffffddce888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z241 : W := mkw 0x4fc97193771c2208 0x913f25c64ddc7088 0x5874f003ffbc0023 0xa161d3c00ffef000

def z242 : W := mkw 0x4000000088dd7ecc 0xb1000000022375fb 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z243 : W := mkw 0xa000000088efdfd7 0xaa8000000223bf7f 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z244 : W := mkw 0x8410076dbb41dd80 0x2210401db6ed0776 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z245 : W := mkw 0xf0ffffffe87fff80 0x7fc3ffffffa1fffe 0xffeffffff87fffff 0x7fffbfffffe1ffff

def z246 : W := mkw 0x0df68f6d33000000 0x0037da3db4cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z247 : W := mkw 0xfffffffff7fffbc3 0x8fffffffffdfffef 0xffffffffffffffff 0xffffffffffffffff

def z248 : W := mkw 0xb5d68f492223d113 0x6ad75a3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z249 : W := mkw 0xc438076dbbc1ddd5 0x2710e01db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z250 : W := mkw 0x420970b655102880 0x010825c2d95440a2 0xd271f0ffff803c2f 0x8b49c7c3fffe00f0

def z251 : W := mkw 0xf43feffdbbfbffd5 0x27d0ffbff6efefff 0xffffffffffffffff 0xffffffffffffffff

def z252 : W := mkw 0x4fc971b7ffdc2ecc 0x913f25c6dfff70bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z253 : W := mkw 0xb4368f4922239100 0x06d0da3d24888e44 0x24820f000003c010 0x1092083c00000f00

def z254 : W := mkw 0xf000000088fbbfc4 0x07c000000223eeff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z255 : W := mkw 0x8410046439011c94 0x2210401190e40472 0x022000e078003c09 0x0808800381e000f0

def z256 : W := mkw 0xe23d223c15888bcc 0x8788f488f056222f 0x0110001c078003c4 0x84044000701e000f

def z257 : W := mkw 0x3beff892443e2202 0xd8efbfe24910f888 0x4804f000003c0020 0x212013c00000f000

def z258 : W := mkw 0x020970b6ddcc0ec4 0x800825c2db77303b 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z259 : W := mkw 0x8fffffff77008980 0x023ffffffddc0226 0xf1f1ffffff8003ff 0x87c7c7fffffe000f

def z260 : W := mkw 0x80000749aac1ddd5 0x2200001d26ab0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z261 : W := mkw 0x318766d86e99b743 0xf0c61d9b61ba66dd 0x033000fc7f803fcd 0x8c0cc003f1fe00ff

def z262 : W := mkw 0x0e38076d33000000 0x0038e01db4cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z263 : W := mkw 0xfebfeefc713bbb80 0x07faffbbf1c4eeee 0xefaffffc787ffffd 0x7fbebffff1e1ffff

def z264 : W := mkw 0xf037ae58003bbb80 0x07c0deb96000eeee 0xef8fff1c007ffff4 0x7fbe3ffc7001ffff

def z265 : W := mkw 0x52cbad7535ab5acc 0xe94b2eb5d4d6ad6b 0x25920f1c0783c3d4 0x9496483c701e0f0f

def z266 : W := mkw 0x0fed311377000000 0x003fb4c44ddc0000 0x10700003ff800003 0x8041c0000ffe0000

def z267 : W := mkw 0x2000000088eecfc7 0x888000000223bb3f 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z268 : W := mkw 0x2145bb1b8eeec743 0x888516ec6e3bbb1d 0xffffffffffffffff 0xffffffffffffffff

def z269 : W := mkw 0x0415af7d33000000 0x001056bdf4cc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z270 : W := mkw 0x400960b411182a80 0x01002582d04460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z271 : W := mkw 0x020973bf57000000 0x000825cefd5c0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z272 : W := mkw 0x1082ccc060333000 0x00420b330180ccc0 0xeeafffe0787ffc39 0x7bbabfff81e1fff0

def z273 : W := mkw 0x0000000088c40ccc 0x9000000002231033 0x0308000000403fc0 0x4c0c2000000100ff

def z274 : W := mkw 0x10c2dfcbeaf7f541 0x78430b7f2fabdfd5 0xffffffffffffffff 0xffffffffffffffff

def z275 : W := mkw 0x0000002411000000 0x0000000090440000 0x907100ffff80000f 0x8241c403fffe0000

def z276 : W := mkw 0x84100749aac1ddd5 0x2210401d26ab0777 0x278a0f000043ffd0 0x5c9e283c00010fff

def z277 : W := mkw 0x0000032d13000000 0x0000000cb44c0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z278 : W := mkw 0x0145bb1b06000000 0x000516ec6c180000 0xf0d1ff1f87800036 0x83c347fc7e1e0000

def z279 : W := mkw 0x8beff892ccc1ddd5 0x222fbfe24b330777 0x470af0000043ffe0 0x5d1c2bc000010fff

def z280 : W := mkw 0x600deabc003aab80 0x018037aaf000eaae 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z281 : W := mkw 0x94d2daae53b6a9d5 0x5a534b6ab94edaa7 0x4914f01c07bc03e4 0xa52453c0701ef00f

def z282 : W := mkw 0x1000000088f77455 0x784000000223ddd1 0x0e0e0000007ffc00 0x783838000001fff0

def z283 : W := mkw 0x0209709255000000 0x000825c249540000 0x5070f003ff800023 0x8141c3c00ffe0000

def z284 : W := mkw 0xf03feefc88ffffd7 0xafc0ffbbf223ffff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z285 : W := mkw 0x620df892443e2208 0x918837e24910f888 0x4804f000003c0020 0x212013c00000f000

def z286 : W := mkw 0x014011038ec44443 0xf80500440e3b1111 0x1050000387800002 0x804140000e1e0000

def z287 : W := mkw 0x2bc5bb1bc6eec343 0x88af16ec6f1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z288 : W := mkw 0x9002ccc088f3fdd5 0x22400b330223cff7 0xef8fffe0007ffff8 0x7fbe3fff8001ffff

def z289 : W := mkw 0x4209203415880acc 0x81082480d056202b 0x0110001c078003c4 0x84044000701e000f

def z290 : W := mkw 0xf02fea98003bbb80 0x07c0bfaa6000eeee 0xef8fff1c007ffff4 0x7fbe3ffc7001ffff

def z291 : W := mkw 0x0040d983c8766400 0x180103660f21d990 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z292 : W := mkw 0x6000000088feefcf 0x998000000223fbbf 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z293 : W := mkw 0x420975f7fddd7ecc 0xb10825d7dff775fb 0xffffffffffffffff 0xffffffffffffffff

def z294 : W := mkw 0x04d0176f73000000 0x0013405dbdcc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z295 : W := mkw 0x8010022c88c1ddd5 0x22004008b2230777 0x070a001c0043ffc4 0x5c1c280070010fff

def z296 : W := mkw 0x634df892443e220a 0x998d37e24910f888 0x4804f000003c0020 0x212013c00000f000

def z297 : W := mkw 0xb0f68f492023d100 0x6ec3da3d24808f44 0x24820f000003c010 0x1092083c00000f00

def z298 : W := mkw 0xf1ffffff663bbb80 0x07c7fffffd98eeee 0xffffffffffffffff 0xffffffffffffffff

def z299 : W := mkw 0x0041bb1b86eec341 0x880106ec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z300 : W := mkw 0x0fc0110377040000 0x583f00440ddc1000 0x10700003ff800003 0x8041c0000ffe0000

def z301 : W := mkw 0x0001321a84cc8340 0x800004c86a13320d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z302 : W := mkw 0x29e7bb1b86eec343 0x88a79eec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z303 : W := mkw 0x40005082c8dc2ecc 0x910001420b2370bb 0x4b0cf000007c3fe0 0x6d2c33c00001f0ff

def z304 : W := mkw 0x4009203488dc2ecc 0x91002480d22370bb 0x0b0c001c007c3fc4 0x6c2c30007001f0ff

def z305 : W := mkw 0x84100440a8c1ddd5 0x2210401102a30777 0x070a00000043ffc0 0x5c1c280000010fff

def z306 : W := mkw 0x0dd0076d33000000 0x0037401db4cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z307 : W := mkw 0x8fd0174b7701d111 0x223f405d2ddc0744 0x34f20f03ff83c013 0x90d3c83c0ffe0f00

def z308 : W := mkw 0x000003098ac0c541 0x0000000c262b0315 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z309 : W := mkw 0x0000000088542400 0x1000000002215090 0x0a0c0000007c3c00 0x682830000001f0f0

def z310 : W := mkw 0x50c2ddc3e8ff7ecc 0xf9430b770fa3fdfb 0xffefffe3f87ffffb 0x7fffbfff8fe1ffff

def z311 : W := mkw 0x8410076d3301d111 0x2210401db4cc0744 0xb4f30fffff83c01f 0x92d3cc3ffffe0f00

def z312 : W := mkw 0x8fffffffffc1ddd5 0x223fffffffff0777 0xf7fbffffffc3ffff 0xdfdfefffffff0fff

def z313 : W := mkw 0x02001103fdc4444c 0xb00800440ff71111 0x10700003ff800003 0x8041c0000ffe0000

def z314 : W := mkw 0x400960b499dc2ecc 0x91002582d26770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z315 : W := mkw 0x949244e479113c94 0x7252491391e444f2 0x022000e078003c09 0x0808800381e000f0

def z316 : W := mkw 0xfebfeffd733bbb80 0x07faffbff5cceeee 0xffffffffffffffff 0xffffffffffffffff

def z317 : W := mkw 0x061977ff77000000 0x001865dffddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z318 : W := mkw 0xc61844e479113c9c 0x3318611391e444f2 0x022000e078003c09 0x0808800381e000f0

def z319 : W := mkw 0x600deabc88feefcf 0x998037aaf223fbbf 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z320 : W := mkw 0x8000000088c5ddd7 0xaa00000002231777 0x070a00000043ffc0 0x5c1c280000010fff

def z321 : W := mkw 0x1000000088777400 0x784000000221ddd0 0x0e0e0000007ffc00 0x783838000001fff0

def z322 : W := mkw 0x90c2ddc3e8f7fdd5 0x7a430b770fa3dff7 0xffefffe3f87ffffb 0x7fffbfff8fe1ffff

def z323 : W := mkw 0x00c2dde771000000 0x00030b779dc40000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z324 : W := mkw 0xbdf68f492223d111 0x26f7da3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z325 : W := mkw 0xffffffff773aab80 0x07fffffffddceaae 0xf9f5ffffffbc03ff 0xa7e7d7fffffef00f

def z326 : W := mkw 0xf000000088ffbfcc 0x97c000000223feff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z327 : W := mkw 0x1fffffff77337000 0x687ffffffddccdc0 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z328 : W := mkw 0x0000000088c00cc4 0x0000000002230033 0x0308000000403fc0 0x4c0c2000000100ff

def z329 : W := mkw 0x0000000088c4044c 0x9000000002231011 0x0000000000000000 0x0000000000000000

def z330 : W := mkw 0x0beff8b655000000 0x002fbfe2d9540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z331 : W := mkw 0x0410076dbbc15cc4 0x2010401db6ef0573 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z332 : W := mkw 0x8410076dbbc5ddd7 0xaa10401db6ef1777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z333 : W := mkw 0xe000000088c9dfd5 0x278000000223277f 0x070a00000043ffc0 0x5c1c280000010fff

def z334 : W := mkw 0x400970b6d9dc2ec4 0x110025c2db6770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z335 : W := mkw 0x00c0d983e8766400 0x780303660fa1d990 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z336 : W := mkw 0xf03feed8003bbb80 0x07c0ffbb6000eeee 0x6f8eff00007ffff0 0x7dbe3bfc0001ffff

def z337 : W := mkw 0x11c2ddc3eef77443 0xf8470b770fbbddd1 0xfeffffe3fffffc3b 0xfbfbffff8ffffff0

def z338 : W := mkw 0x4fffffff7700088c 0x013ffffffddc0022 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z339 : W := mkw 0x0fc2d98377000000 0x003f0b660ddc0000 0x5070f003ff800023 0x8141c3c00ffe0000

def z340 : W := mkw 0x2005ea98003aa300 0x008017aa6000ea8c 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z341 : W := mkw 0x1fffffff77333000 0x007ffffffddcccc0 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z342 : W := mkw 0x1002ccc088777400 0x78400b330221ddd0 0xee8fffe0007ffc38 0x7bba3fff8001fff0

def z343 : W := mkw 0xfabfeefc403bbb80 0x07eaffbbf100eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z344 : W := mkw 0x31c68f492223d103 0x68c71a3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z345 : W := mkw 0x736ff892443e220a 0x9dcdbfe24910f888 0x4804f000003c0020 0x212013c00000f000

def z346 : W := mkw 0xb000000000239100 0x06c0000000008e44 0x040200000003c000 0x1010080000000f00

def z347 : W := mkw 0x10c2ddc368333400 0x70430b770da0ccd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z348 : W := mkw 0x420960b459182e8c 0x11082582d16460ba 0xcb2df0fc787c3fed 0x6f2cb7c3f1e1f0ff

def z349 : W := mkw 0x84000101aac1ddd5 0x2210000406ab0777 0x070a00000043ffc0 0x5c1c280000010fff

def z350 : W := mkw 0x00409b0b82e6c141 0x0801026c2e0b9b05 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z351 : W := mkw 0xa415af7dbbebdfd5 0x229056bdf6efaf7f 0xffffffffffffffff 0xffffffffffffffff

def z352 : W := mkw 0x7beff892443e2202 0x8defbfe24910f888 0x4804f000003c0020 0x212013c00000f000

def z353 : W := mkw 0x0145bb1b86ee4240 0x880516ec6e1bb909 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z354 : W := mkw 0xbdf68f492223d100 0x6ef7da3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z355 : W := mkw 0x0fc9313777000000 0x003f24c4dddc0000 0x1070001fff800007 0x8041c0007ffe0000

def z356 : W := mkw 0xe0fd333fe84ccf80 0x7f83f4ccffa1333e 0x1160001ff80003c7 0x044580007fe0000f

def z357 : W := mkw 0x722ff8b6ddfe2ecc 0x95c8bfe2db77f8bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z358 : W := mkw 0x234df8b6552e0202 0x888d37e2d954b808 0xd875f0ffffbc002f 0xa361d7c3fffef000

def z359 : W := mkw 0xcfffffff7719bb80 0x033ffffffddc66ee 0xffffffffffffffff 0xffffffffffffffff

def z360 : W := mkw 0x400130128cdc2ecc 0x910004c04a3370bb 0xdb5df01f87fc3fe6 0xef6d77c07e1ff0ff

def z361 : W := mkw 0x0fffffff77080200 0x003ffffffddc2008 0xf9fdfffffffc03ff 0xe7e7f7fffffff00f

def z362 : W := mkw 0x2145bb1b86eac341 0x008516ec6e1bab0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z363 : W := mkw 0xa005aa1888ebdfd5 0x228016a86223af7f 0xef8fff1c007ffff4 0x7fbe3ffc7001ffff

def z364 : W := mkw 0x2eba44e4f1eec343 0x88bae91393c7bb0d 0x0d2e00e0787fc3c9 0x7434b80381e1ff0f

def z365 : W := mkw 0x703feefc003a2200 0x05c0ffbbf000e888 0xe885fffc003c003c 0x23a217fff000f000

def z366 : W := mkw 0xdeba44e479113c80 0x777ae91391e444f2 0x022000e078003c09 0x0808800381e000f0

def z367 : W := mkw 0x10c2ddc3e8f7744c 0xf8430b770fa3ddd1 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z368 : W := mkw 0x0000000088c44455 0x7800000002231111 0x0000000000000000 0x0000000000000000

def z369 : W := mkw 0x04001103bfc44455 0xa01000440eff1111 0x10700003ff800003 0x8041c0000ffe0000

def z370 : W := mkw 0x6145b8128cfe2ece 0x998516e04a33f8bb 0x4b0cf000007c3fe0 0x6d2c33c00001f0ff

def z371 : W := mkw 0x2145bb1b062e0202 0x888516ec6c18b808 0xf8d5ff1f87bc0036 0xa3e357fc7e1ef000

def z372 : W := mkw 0xc41844e439113c94 0x2310611390e444f2 0x022000e078003c09 0x0808800381e000f0

def z373 : W := mkw 0xf03ffefec87fbf80 0x17c0fffbfb21fefe 0xffeffffff87fffff 0x7fffbfffffe1ffff

def z374 : W := mkw 0xf00deabc003bbb80 0x07c037aaf000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z375 : W := mkw 0x2fffffff772e0202 0x88bffffffddcb808 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z376 : W := mkw 0x11c2ddc3ee777400 0x78470b770fb9ddd0 0xfeffffe3fffffc3b 0xfbfbffff8ffffff0

def z377 : W := mkw 0xf17fffff063bbb80 0x07c5fffffc18eeee 0xffdfffff87fffffe 0xffff7ffffe1fffff

def z378 : W := mkw 0xffffffff7719bb80 0x07fffffffddc66ee 0xf3f1ffffff803fff 0x8fcfc7fffffe00ff

def z379 : W := mkw 0x0bfffefe55000000 0x002ffffbf9540000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z380 : W := mkw 0x2000000088eec757 0xa88000000223bb1d 0x0d0e0000007fc3c0 0x743438000001ff0f

def z381 : W := mkw 0xa000000088c9dfd7 0xa28000000223277f 0x070a00000043ffc0 0x5c1c280000010fff

def z382 : W := mkw 0x9fffffff77011000 0x067ffffffddc0440 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z383 : W := mkw 0xb000000088e3ddd5 0x26c0000002238f77 0x070a00000043ffc0 0x5c1c280000010fff

def z384 : W := mkw 0x0eba44e471000000 0x003ae91391c40000 0x907100ffff80000f 0x8241c403fffe0000

def z385 : W := mkw 0x9df68f492223d111 0x6a77da3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z386 : W := mkw 0x10c2d882c8777400 0x78430b620b21ddd0 0x4e0ef000007ffc20 0x79383bc00001fff0

def z387 : W := mkw 0x52cbf892443e2208 0xd94b2fe24910f888 0x4804f000003c0020 0x212013c00000f000

def z388 : W := mkw 0x10c29d43a8675400 0x68430a750ea19d50 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z389 : W := mkw 0x10c2dcc2c8773400 0x58430b730b21dcd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z390 : W := mkw 0x2fffffff772a8300 0x00bffffffddcaa0c 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z391 : W := mkw 0x0000508240000000 0x0000014209000000 0xd061f0e3f800002b 0x034187c38fe00000

def z392 : W := mkw 0x12cbfdf7fd777400 0x784b2ff7dff5ddd0 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z393 : W := mkw 0x0400030933000000 0x0010000c24cc0000 0xb0f10f1fff800017 0x82c3c43c7ffe0000

def z394 : W := mkw 0x9002ccc00033b980 0x02400b330000cee6 0xef8fffe0007ffff8 0x7fbe3fff8001ffff

def z395 : W := mkw 0x0555bf7f37000000 0x001556fdfcdc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z396 : W := mkw 0x1f3d223c9f777400 0x787cf488f27dddd0 0x0e1e001c07fffc04 0xf8387800701ffff0

def z397 : W := mkw 0x716ff892043e2202 0x8dc5bfe24810f888 0x4804f000003c0020 0x212013c00000f000

def z398 : W := mkw 0x2fffffff7722c103 0x08bffffffddc8b04 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z399 : W := mkw 0x8000000088c5dddd 0xb200000002231777 0x070a00000043ffc0 0x5c1c280000010fff

def z400 : W := mkw 0x31c7f892443e2202 0xd8c71fe24910f888 0x4804f000003c0020 0x212013c00000f000

def z401 : W := mkw 0xf23feefc15bbbbcc 0x87c8ffbbf056eeef 0xef9ffffc07fffffc 0xffbe7ffff01fffff

def z402 : W := mkw 0x84000101bbc1ddd5 0x2210000406ef0777 0x177a0003ffc3ffc3 0xdc5de8000fff0fff

def z403 : W := mkw 0x84d2dfeffbc1ddd5 0x22134b7fbfef0777 0xf7fbffffffc3ffff 0xdfdfefffffff0fff

def z404 : W := mkw 0x2005ba1a042a8300 0x008016e86810aa0c 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z405 : W := mkw 0x4000408088dc2ecc 0x91000102022370bb 0xcb0df0e0007c3fe8 0x6f2c37c38001f0ff

def z406 : W := mkw 0x043a47ed33000000 0x0010e91fb4cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z407 : W := mkw 0xf010066c003bbb80 0x07c04019b000eeee 0xaf8f0ffc007fffdc 0x7ebe3c3ff001ffff

def z408 : W := mkw 0x420970b6dddc6edd 0xb10825c2db7771bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z409 : W := mkw 0xe71d223c17888bdf 0x839c7488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z410 : W := mkw 0x021976fe55000000 0x000865dbf9540000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z411 : W := mkw 0xf03feefc113bbb80 0x07c0ffbbf044eeee 0xffffffffffffffff 0xffffffffffffffff

def z412 : W := mkw 0x02c2ddc375000000 0x000b0b770dd40000 0xf0f1ffe3ff80003b 0x83c3c7ff8ffe0000

def z413 : W := mkw 0x9fffffff7733b980 0x027ffffffddccee6 0xffffffffffffffff 0xffffffffffffffff

def z414 : W := mkw 0x2df68f492222c103 0x08b7da3d24888b04 0x24820f000003c010 0x1092083c00000f00

def z415 : W := mkw 0x4000000088dc6edd 0xb1000000022371bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z416 : W := mkw 0x0feff99377000000 0x003fbfe64ddc0000 0x5070f003ff800023 0x8141c3c00ffe0000

def z417 : W := mkw 0x4fffffff77102880 0x013ffffffddc40a2 0xf2f1ffffff803c3f 0x8bcbc7fffffe00f0

def z418 : W := mkw 0x0fc0110377004003 0x083f00440ddc0100 0x10700003ff800003 0x8041c0000ffe0000

def z419 : W := mkw 0xf000000088fbffd5 0x27c000000223efff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z420 : W := mkw 0x10c2ddc360362000 0x58430b770d80d880 0xf8e5ffe3f83c003b 0x23e397ff8fe0f000

def z421 : W := mkw 0x1fffffffff777400 0x787ffffffffdddd0 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z422 : W := mkw 0x2d75bb1b86eec343 0x88b5d6ec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z423 : W := mkw 0x0145bb1b86ccc341 0x800516ec6e1b330d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z424 : W := mkw 0xeffd333f77088b80 0x07bff4ccfddc222e 0x1170001fff8003c7 0x8445c0007ffe000f

def z425 : W := mkw 0xe23d72bedddcafcc 0x9788f5cafb7772bf 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z426 : W := mkw 0x0feffb9b77000000 0x003fbfee6ddc0000 0xf0f1ff1fff800037 0x83c3c7fc7ffe0000

def z427 : W := mkw 0x2005ab1982eec343 0x888016ac660bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z428 : W := mkw 0x634dbb3f97eecbcf 0x898d36ecfe5fbb2f 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z429 : W := mkw 0xb4368f6dbbe3ddd5 0x26d0da3db6ef8f77 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z430 : W := mkw 0x14d28f6d33235000 0x68534a3db4cc8d40 0xb4f30fffff83c01f 0x92d3cc3ffffe0f00

def z431 : W := mkw 0xf03feed8003bb300 0x07c0ffbb6000eecc 0x6c86ff00003fc030 0x31b21bfc0000ff00

def z432 : W := mkw 0x2545bb1ba6eec353 0xa89516ec6e9bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z433 : W := mkw 0x02c01103fdc4444c 0xf80b00440ff71111 0x10700003ff800003 0x8041c0000ffe0000

def z434 : W := mkw 0x04d28f6d33000000 0x00134a3db4cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z435 : W := mkw 0x400962bc0018ab80 0x0100258af00062ae 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z436 : W := mkw 0x2145bb1b8eeec743 0xf88516ec6e3bbb1d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z437 : W := mkw 0x400970b684dc2ac0 0x810025c2da1370ab 0xdb5df0ff87fc3fee 0xef6d77c3fe1ff0ff

def z438 : W := mkw 0xe43d223c13088b80 0x0790f488f04c222e 0x0110001c078003c4 0x84044000701e000f

def z439 : W := mkw 0xf13feefc023bbb83 0x07c4ffbbf008eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z440 : W := mkw 0x02cbfdf775000000 0x000b2ff7ddd40000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z441 : W := mkw 0x2555bf7f372e0202 0x889556fdfcdcb808 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z442 : W := mkw 0x0410076dbbc0cdc5 0x0010401db6ef0337 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z443 : W := mkw 0x000960b411000000 0x00002582d0440000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z444 : W := mkw 0x1000000088ff7640 0xf84000000223fdd9 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z445 : W := mkw 0x061974f675000000 0x001865d3d9d40000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z446 : W := mkw 0x0fd2dfef77000000 0x003f4b7fbddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z447 : W := mkw 0x020bfcf655000000 0x00082ff3d9540000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z448 : W := mkw 0x0345bb1b57000000 0x000d16ec6d5c0000 0xf0f1ff1fff800037 0x83c3c7fc7ffe0000

def z449 : W := mkw 0x0fc5bb1b77000000 0x003f16ec6ddc0000 0xf0f1ff1fff800037 0x83c3c7fc7ffe0000

def z450 : W := mkw 0x0e80010173000000 0x003a000405cc0000 0x10700003ff800003 0x8041c0000ffe0000

def z451 : W := mkw 0xf0000000003bbb80 0x07c000000000eeee 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z452 : W := mkw 0x0fbf67fd77000000 0x003efd9ff5dc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z453 : W := mkw 0x1bc2ddc3ec777400 0x786f0b770fb1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z454 : W := mkw 0x8410076d3301d991 0x2210401db4cc0766 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z455 : W := mkw 0x100055c3e8777400 0x784001570fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z456 : W := mkw 0x10c2880000220000 0x48430a2000008800 0x0000000000000000 0x0000000000000000

def z457 : W := mkw 0x10c2dde7f9f77cc4 0x78430b779fe7ddf3 0xffffffffffffffff 0xffffffffffffffff

def z458 : W := mkw 0x037fffff57000000 0x000dfffffd5c0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z459 : W := mkw 0x103feefc00333000 0x0040ffbbf000ccc0 0xee8ffffc007ffc3c 0x7bba3ffff001fff0

def z460 : W := mkw 0x634ccbad5b32ed8f 0x198d332eb56ccbb6 0x26a20fe07803fc19 0x189a883f81e00ff0

def z461 : W := mkw 0xd000000088ffffdd 0xfb4000000223ffff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z462 : W := mkw 0x0010066c11000000 0x00004019b0440000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z463 : W := mkw 0x0000030902000000 0x0000000c24080000 0xb0d10f1f87800016 0x82c3443c7e1e0000

def z464 : W := mkw 0x2555bf7fb7eec343 0x889556fdfedfbb0d 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z465 : W := mkw 0x42cbfdf7fddc2ecc 0x910b2ff7dff770bb 0xfbfdfffffffc3fff 0xefeff7fffffff0ff

def z466 : W := mkw 0x1fffffff77102000 0x507ffffffddc4080 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z467 : W := mkw 0x0b2d70b655000000 0x002cb5c2d9540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z468 : W := mkw 0x0eba45e573000000 0x003ae91795cc0000 0x107000e3ff80000b 0x8041c0038ffe0000

def z469 : W := mkw 0x8410022c9bc1ddd5 0x22104008b26f0777 0x071a001c07c3ffc4 0xdc1c6800701f0fff

def z470 : W := mkw 0x234dfbbfd7eec343 0x888d37eeff5fbb0d 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z471 : W := mkw 0x4b2d70b6dddc2ecc 0x912cb5c2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z472 : W := mkw 0xf13feefc063bbb80 0x07c4ffbbf018eeee 0xef9ffffc07fffffc 0xffbe7ffff01fffff

def z473 : W := mkw 0x500becf4003b3a80 0x01402fb3d000ecea 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z474 : W := mkw 0x0fffffff77040008 0x903ffffffddc1000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z475 : W := mkw 0x742fe991bbfa6655 0x25d0bfa646efe999 0x5874f003ffbc0023 0xa161d3c00ffef000

def z476 : W := mkw 0x2145bb1b062e8302 0x888516ec6c18ba0c 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z477 : W := mkw 0x0ff2154377000000 0x003fc8550ddc0000 0x10700003ff800003 0x8041c0000ffe0000

def z478 : W := mkw 0x108255c3e8557400 0x704209570fa155d0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z479 : W := mkw 0x7fffffff773e2202 0x8dfffffffddcf888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z480 : W := mkw 0x4beff892441c2208 0x912fbfe249107088 0x4804f000003c0020 0x212013c00000f000

def z481 : W := mkw 0x743feffd333a2200 0x05d0ffbff4cce888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z482 : W := mkw 0x9000000088f7fdd5 0x7a4000000223dff7 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z483 : W := mkw 0x42097092ccdc264c 0x910825c24b337099 0x4804f000003c0020 0x212013c00000f000

def z484 : W := mkw 0x8010066c11019980 0x02004019b0440666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z485 : W := mkw 0x84d0176ffbc5ddd5 0x7a13405dbfef1777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z486 : W := mkw 0x2005aa3c002a8b80 0x008016a8f000aa2e 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z487 : W := mkw 0x8fffffff7701d991 0x223ffffffddc0766 0xf7fbffffffc3ffff 0xdfdfefffffff0fff

def z488 : W := mkw 0x4009e8b4003a2a80 0x010027a2d000e8aa 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z489 : W := mkw 0x0eba47ed73000000 0x003ae91fb5cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z490 : W := mkw 0xa434076dbbc1ddd5 0x2690d01db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z491 : W := mkw 0x0209203415000000 0x00082480d0540000 0x0010001c07800004 0x80004000701e0000

def z492 : W := mkw 0x10c28d41a8777400 0x78430a3506a1ddd0 0x2e8e0f00007ffc10 0x78ba383c0001fff0

def z493 : W := mkw 0x0000000088c15cc4 0x2000000002230573 0x070a00000043ffc0 0x5c1c280000010fff

def z494 : W := mkw 0x420970b6dddc6ecf 0x990825c2db7771bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z495 : W := mkw 0x0141331b86ccc343 0x880504cc6e1b330d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z496 : W := mkw 0xefffffff77088b80 0x07bffffffddc222e 0xf1f1ffffff8003ff 0x87c7c7fffffe000f

def z497 : W := mkw 0x4beff8b6dddc2ecc 0x912fbfe2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z498 : W := mkw 0x42097092ccdc2ecc 0x910825c24b3370bb 0x4b0cf000007c3fe0 0x6d2c33c00001f0ff

def z499 : W := mkw 0x702fea98003aa300 0x05c0bfaa6000ea8c 0xed8fff1c007fc3f4 0x77b63ffc7001ff0f

def z500 : W := mkw 0x520a44e459113c8c 0x11482913916444f2 0x022000e078003c09 0x0808800381e000f0

def z501 : W := mkw 0x21c5bb1bc6eec343 0xd88716ec6f1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z502 : W := mkw 0x700feefc003bbb80 0x01c03fbbf000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z503 : W := mkw 0xd63a44e479113c9c 0x3758e91391e444f2 0x022000e078003c09 0x0808800381e000f0

def z504 : W := mkw 0x821976fe55019980 0x020865dbf9540666 0xf7fbffffffc3ffff 0xdfdfefffffff0fff

def z505 : W := mkw 0x0dc0010122000000 0x0037000404880000 0x0000000000000000 0x0000000000000000

def z506 : W := mkw 0xceba44e479113c9c 0x333ae91391e444f2 0x022000e078003c09 0x0808800381e000f0

def z507 : W := mkw 0x2fc5bb1b772a8300 0x00bf16ec6ddcaa0c 0xfdffff1fffffc3f7 0xf7f7fffc7fffff0f

def z508 : W := mkw 0xc20970b6ddddffdd 0xb30825c2db7777ff 0xdf7ff0ffffffffef 0xff7dffc3ffffffff

def z509 : W := mkw 0x8410076d33008111 0x0210401db4cc0204 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z510 : W := mkw 0x8410066c39019d94 0x22104019b0e40676 0xa7ab0ffc7843ffdd 0x5e9eac3ff1e10fff

def z511 : W := mkw 0xffffffff773bfb80 0x6ffffffffddcefee 0xffffffffffffffff 0xffffffffffffffff

def z512 : W := mkw 0xf0008800003bbb80 0x07c002200000eeee 0xef8fff00007ffff0 0x7fbe3ffc0001ffff

def z513 : W := mkw 0x020850a655000000 0x0008214299540000 0x107000e3ff80000b 0x8041c0038ffe0000

def z514 : W := mkw 0x0000074922000000 0x0000001d24880000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z515 : W := mkw 0x0145bb3f17000000 0x000516ecfc5c0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z516 : W := mkw 0xf20970b6ddffbfcc 0x97c825c2db77feff 0xdf7ff0ffffffffef 0xff7dffc3ffffffff

def z517 : W := mkw 0x4209223c17888bcd 0x81082488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z518 : W := mkw 0x0410074922000000 0x0010401d24880000 0x20800f0000000010 0x0082003c00000000

def z519 : W := mkw 0x0400012533000000 0x0010000494cc0000 0x907100ffff80000f 0x8241c403fffe0000

def z520 : W := mkw 0x04000565bbc15cd5 0x2010001596ef0573 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z521 : W := mkw 0x634dbb1b86eec34b 0x898d36ec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z522 : W := mkw 0xf57fffff373bbb80 0x07d5fffffcdceeee 0xffffffffffffffff 0xffffffffffffffff

def z523 : W := mkw 0xf43feefc023bbb91 0x07d0ffbbf008eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z524 : W := mkw 0x10c2ddc360337000 0x68430b770d80cdc0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z525 : W := mkw 0x0fffffff77102000 0x003ffffffddc4080 0xfafdfffffffc3c3f 0xebebf7fffffff0f0

def z526 : W := mkw 0xf03feefc88ffbfcc 0x97c0ffbbf223feff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z527 : W := mkw 0x400840a488dc2ecc 0x91002102922370bb 0x0b0c00e0007c3fc8 0x6c2c30038001f0ff

def z528 : W := mkw 0x403feefc00182a80 0x0100ffbbf00060aa 0xeb8dfffc007c3ffc 0x6fae37fff001f0ff

def z529 : W := mkw 0x023ffefe55000000 0x0008fffbf9540000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z530 : W := mkw 0x0000000088444400 0x7800000002211110 0x0000000000000000 0x0000000000000000

def z531 : W := mkw 0x500becf488ff7ecc 0xf9402fb3d223fdfb 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z532 : W := mkw 0x420920108cdc2ecc 0x91082480423370bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z533 : W := mkw 0x6000000088dcafcf 0x91800000022372bf 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z534 : W := mkw 0x0efadfef73000000 0x003beb7fbdcc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z535 : W := mkw 0x8000000088c5ddd5 0x7a00000002231777 0x070a00000043ffc0 0x5c1c280000010fff

def z536 : W := mkw 0x023d72be55000000 0x0008f5caf9540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z537 : W := mkw 0x8e38076dbbc1ddd5 0x2238e01db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z538 : W := mkw 0x04001103fbc44455 0x301000440fef1111 0x10700003ff800003 0x8041c0000ffe0000

def z539 : W := mkw 0x2045bb1b84eec340 0x888116ec6e13bb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z540 : W := mkw 0x0000000080c44043 0x8800000002031101 0x0000000000000000 0x0000000000000000

def z541 : W := mkw 0x2fffffff772e8302 0x88bffffffddcba0c 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z542 : W := mkw 0x0fc01103ffc04455 0x203f00440fff0111 0x10700003ff800003 0x8041c0000ffe0000

def z543 : W := mkw 0x0fc5331b77000000 0x003f14cc6ddc0000 0x1070001fff800007 0x8041c0007ffe0000

def z544 : W := mkw 0x7fffffff773e2208 0x95fffffffddcf888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z545 : W := mkw 0x94d2dfcbea77f511 0x7a534b7f2fa9dfd4 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z546 : W := mkw 0xa555bf5ba6efd353 0xaa9556fd6e9bbf4d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z547 : W := mkw 0xafffffff77008100 0x06bffffffddc0204 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z548 : W := mkw 0x5eba44e479113c8c 0x717ae91391e444f2 0x022000e078003c09 0x0808800381e000f0

def z549 : W := mkw 0x702feed8003bb300 0x05c0bfbb6000eecc 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z550 : W := mkw 0x043d277d33000000 0x0010f49df4cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z551 : W := mkw 0x9000000088e3ddd5 0x6a40000002238f77 0x070a00000043ffc0 0x5c1c280000010fff

def z552 : W := mkw 0xf000000088ffffd7 0xafc000000223ffff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z553 : W := mkw 0xfe3feefc113bbb80 0x07f8ffbbf044eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z554 : W := mkw 0xbdf68f492223d103 0x0ef7da3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z555 : W := mkw 0x0fff77ff77000000 0x003ffddffddc0000 0x107000ffff80000f 0x8041c003fffe0000

def z556 : W := mkw 0x8411377fbfcddfd5 0xa21044ddfeff377f 0xffffffffffffffff 0xffffffffffffffff

def z557 : W := mkw 0xf036cec8003bbb80 0x07c0db3b2000eeee 0xef8fffe0007ffff8 0x7fbe3fff8001ffff

def z558 : W := mkw 0x0e90076d73000000 0x003a401db5cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z559 : W := mkw 0x5fffffff773e2208 0xd97ffffffddcf888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z560 : W := mkw 0x020970b6550c0200 0x800825c2d9543008 0xd875f0ffffbc002f 0xa361d7c3fffef000

def z561 : W := mkw 0x0df68f4933000000 0x0037da3d24cc0000 0x30f00f03ff800013 0x80c3c03c0ffe0000

def z562 : W := mkw 0xdfffffff77333880 0x077ffffffddccce2 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z563 : W := mkw 0x801046ec0011b980 0x0200411bb00046e6 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z564 : W := mkw 0x0f3d223c17000000 0x003cf488f05c0000 0x907100ffff80000f 0x8241c403fffe0000

def z565 : W := mkw 0x1002dcc240333000 0x00400b730900ccc0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z566 : W := mkw 0x7beff892443e2200 0x5defbfe24910f888 0x4804f000003c0020 0x212013c00000f000

def z567 : W := mkw 0xd23a44e41111388c 0x0748e913904444e2 0x020000e000003c08 0x08080003800000f0

def z568 : W := mkw 0x4000000008102c8c 0x11000000002040b2 0x0200000000003c00 0x08080000000000f0

def z569 : W := mkw 0x014011038ec44457 0xa80500440e3b1111 0x1050000387800002 0x804140000e1e0000

def z570 : W := mkw 0x0000056531000000 0x0000001594c40000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z571 : W := mkw 0x420844e479113c8c 0x3108211391e444f2 0x022000e078003c09 0x0808800381e000f0

def z572 : W := mkw 0x84100464b9c1ddd5 0x2210401192e70777 0x072a00e07843ffc9 0x5c1ca80381e10fff

def z573 : W := mkw 0x10c3fdd3ecff7640 0xf8430ff74fb3fdd9 0xffffffffffffffff 0xffffffffffffffff

def z574 : W := mkw 0x1dc2ddc3ea777400 0x78770b770fa9ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z575 : W := mkw 0xd03b66fc0019bb80 0x0740ed9bf00066ee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z576 : W := mkw 0x4fffffff771c2a88 0x913ffffffddc70aa 0xfbfdfffffffc3fff 0xefeff7fffffff0ff

def z577 : W := mkw 0x8410076daac1ddd5 0x2210401db6ab0777 0xa78b0ffc0043ffdc 0x5e9e2c3ff0010fff

def z578 : W := mkw 0xe23d223c15088b80 0x0788f488f054222e 0x0110001c078003c4 0x84044000701e000f

def z579 : W := mkw 0x8555bf7fbfc1ddd5 0x221556fdfeff0777 0xf7fbffffffc3ffff 0xdfdfefffffff0fff

def z580 : W := mkw 0x8410076dbbc5ddd5 0x7a10401db6ef1777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z581 : W := mkw 0xe23d223c11088b8c 0x0788f488f044222e 0x0100001c000003c4 0x040400007000000f

def z582 : W := mkw 0x022ff8b655000000 0x0008bfe2d9540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z583 : W := mkw 0x2145bb1baeeec743 0xa88516ec6ebbbb1d 0xfdffff1fffffc3f7 0xf7f7fffc7fffff0f

def z584 : W := mkw 0x2fc49b0b7722c103 0x08bf126c2ddc8b04 0x34f20f03ff83c013 0x90d3c83c0ffe0f00

def z585 : W := mkw 0xffffffff773bfb91 0x27fffffffddcefee 0xffffffffffffffff 0xffffffffffffffff

def z586 : W := mkw 0x0000000088dc2640 0x9000000002237099 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z587 : W := mkw 0x4000000088dc6ecf 0x99000000022371bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z588 : W := mkw 0x634dfbbf573e220a 0x998d37eefd5cf888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z589 : W := mkw 0x014011038ec4444f 0x980500440e3b1111 0x1050000387800002 0x804140000e1e0000

def z590 : W := mkw 0x94128f492223d111 0x22504a3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z591 : W := mkw 0x0fffffff77220000 0x003ffffffddc8800 0xfcffffffffffc03f 0xf3f3ffffffffff00

def z592 : W := mkw 0x434dfbbfdfdc2ecc 0x910d37eeff7f70bb 0xfbfdfffffffc3fff 0xefeff7fffffff0ff

def z593 : W := mkw 0x1002cdc1a8777400 0x78400b3706a1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z594 : W := mkw 0xc000000088c9dfdd 0xa30000000223277f 0x070a00000043ffc0 0x5c1c280000010fff

def z595 : W := mkw 0xf0ffffff603bbb80 0x07c3fffffd80eeee 0xffeffffff87fffff 0x7fffbfffffe1ffff

def z596 : W := mkw 0xb23ffefe55239100 0x06c8fffbf9548e44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z597 : W := mkw 0x1002cdc120333000 0x00400b370480ccc0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z598 : W := mkw 0x8410076d2201d991 0x2210401db4880766 0xa78b0ffc0043ffdc 0x5e9e2c3ff0010fff

def z599 : W := mkw 0xa555bb3f97eecbd7 0x8a9556ecfe5fbb2f 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z600 : W := mkw 0x42001002ccdc2ecc 0x910800400b3370bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z601 : W := mkw 0x0ffa55e777000000 0x003fe9579ddc0000 0x107000e3ff80000b 0x8041c0038ffe0000

def z602 : W := mkw 0x1df68f4922235000 0x6877da3d24888d40 0x24820f000003c010 0x1092083c00000f00

def z603 : W := mkw 0x0410022c13000000 0x00104008b04c0000 0x0010001c07800004 0x80004000701e0000

def z604 : W := mkw 0x203feefc002a8300 0x0080ffbbf000aa0c 0xed8ffffc007fc3fc 0x77b63ffff001ff0f

def z605 : W := mkw 0x0df7ffdb66000000 0x0037dfff6d980000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z606 : W := mkw 0x528b74f6fddd3ecc 0xf14a2dd3dbf774fb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z607 : W := mkw 0x400964f400193a80 0x01002593d00064ea 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z608 : W := mkw 0x620970b6ddfeefcf 0x998825c2db77fbbf 0xdf7ff0ffffffffef 0xff7dffc3ffffffff

def z609 : W := mkw 0xafffffff772b9b80 0x02bffffffddcae6e 0xffffffffffffffff 0xffffffffffffffff

def z610 : W := mkw 0xbfffffff7723d111 0x26fffffffddc8f44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z611 : W := mkw 0xc618076dbbc1dddd 0x2318601db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z612 : W := mkw 0x0000130b82c4c141 0x0000004c2e0b1305 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z613 : W := mkw 0x0ffb75f777000000 0x003fedd7dddc0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z614 : W := mkw 0x5fffffff773b3a80 0x017ffffffddcecea 0xffffffffffffffff 0xffffffffffffffff

def z615 : W := mkw 0x0cb2076d33000000 0x0032c81db4cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z616 : W := mkw 0xffffffff773fbb82 0x8ffffffffddcfeee 0xffffffffffffffff 0xffffffffffffffff

def z617 : W := mkw 0xf000000088ffffcf 0x9fc000000223ffff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z618 : W := mkw 0xc41967fdbbd9ffd5 0x2310659ff6ef67ff 0xffffffffffffffff 0xffffffffffffffff

def z619 : W := mkw 0x0000002411000880 0x0000000090440022 0x937900ffffc03fcf 0xce4de403ffff00ff

def z620 : W := mkw 0xf015ae7c003bbb80 0x07c056b9f000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z621 : W := mkw 0xf01966fc003bbb80 0x07c0659bf000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z622 : W := mkw 0x420960b49dd82ecc 0x81082582d27760bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z623 : W := mkw 0x1002ccc028333400 0x20400b3300a0ccd0 0xeeafffe0787ffc39 0x7bbabfff81e1fff0

def z624 : W := mkw 0x50cbfdf7e87f7e80 0x79432ff7dfa1fdfa 0xffeffffff87fffff 0x7fffbfffffe1ffff

def z625 : W := mkw 0x0000000088c0cdc5 0x0000000002230337 0x070a00000043ffc0 0x5c1c280000010fff

def z626 : W := mkw 0x702fecf4003b3a80 0x05c0bfb3d000ecea 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z627 : W := mkw 0x2145bb3f9feecfc7 0x888516ecfe7fbb3f 0xffffffffffffffff 0xffffffffffffffff

def z628 : W := mkw 0x21c5bb1be6eec343 0x888716ec6f9bbb0d 0xfdffff1fffffc3f7 0xf7f7fffc7fffff0f

def z629 : W := mkw 0x52caddc3e8777408 0x794b2b770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z630 : W := mkw 0x4209709244182200 0x010825c249106088 0x4804f000003c0020 0x212013c00000f000

def z631 : W := mkw 0xa175bb1b86eec343 0x8e85d6ec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z632 : W := mkw 0x03cfffff77000000 0x000f3ffffddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z633 : W := mkw 0x3fffffff773e2202 0xd8fffffffddcf888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z634 : W := mkw 0x01c5bb1b66000000 0x000716ec6d980000 0xf0f1ff1fff800037 0x83c3c7fc7ffe0000

def z635 : W := mkw 0x10c2cdc168337400 0x78430b3705a0cdd0 0xeeafffe0787ffc39 0x7bbabfff81e1fff0

def z636 : W := mkw 0x31c7fb9bc6fee343 0xd8c71fee6f1bfb8d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z637 : W := mkw 0x04000749bbc1d555 0x2010001d26ef0755 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z638 : W := mkw 0xa015ae7c88efdfd7 0xaa8056b9f223bf7f 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z639 : W := mkw 0x0fffffff77260000 0x083ffffffddc9800 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z640 : W := mkw 0xc23970b6dddc2ecc 0x9708e5c2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z641 : W := mkw 0x52cbf892ccff7ecc 0xf94b2fe24b33fdfb 0x4f0ef000007fffe0 0x7d3c3bc00001ffff

def z642 : W := mkw 0x8610176fffc5dddd 0xb218405dbfff1777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z643 : W := mkw 0x1fffffff77011000 0x607ffffffddc0440 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z644 : W := mkw 0x01ffffff66000000 0x0007fffffd980000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z645 : W := mkw 0x2145bb1b866ec300 0x088516ec6e19bb0c 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z646 : W := mkw 0xb1768f490223d103 0x0ec5da3d24088f44 0x24820f000003c010 0x1092083c00000f00

def z647 : W := mkw 0x1042ddc3a8777400 0x28410b770ea1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z648 : W := mkw 0x460971b7ffdc6edd 0xb11825c6dfff71bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z649 : W := mkw 0xf03feefc88fbffd5 0x27c0ffbbf223efff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z650 : W := mkw 0xf000000088ffffcc 0xffc000000223ffff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z651 : W := mkw 0x5000000088fe2ecc 0xd94000000223f8bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z652 : W := mkw 0xbfffffff7733b100 0x06fffffffddccec4 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z653 : W := mkw 0x10c2ddc3ecf77440 0xf8430b770fb3ddd1 0xfeffffe3fffffc3b 0xfbfbffff8ffffff0

def z654 : W := mkw 0xe03dae7c002b9b80 0x0780f6b9f000ae6e 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z655 : W := mkw 0x4208408040102008 0x1108210201004080 0x0000000000000000 0x0000000000000000

def z656 : W := mkw 0x2005aa1880eec343 0x888016a86203bb0d 0xed8fff1c007fc3f4 0x77b63ffc7001ff0f

def z657 : W := mkw 0x0001709244000000 0x000005c249100000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z658 : W := mkw 0x000050a651000000 0x0000014299440000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z659 : W := mkw 0xf0bfeefc603bbb80 0x07c2ffbbf180eeee 0xefaffffc787ffffd 0x7fbebffff1e1ffff

def z660 : W := mkw 0x0000102699c40cc4 0x000000409a671033 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z661 : W := mkw 0x4209201004080208 0x8108248040102008 0x0000000000000000 0x0000000000000000

def z662 : W := mkw 0xc21976feddddbfcc 0x930865dbfb7776ff 0xffffffffffffffff 0xffffffffffffffff

def z663 : W := mkw 0xf22ff892ccffbfcc 0x97c8bfe24b33feff 0x4f0ef000007fffe0 0x7d3c3bc00001ffff

def z664 : W := mkw 0x520bfcf6ddff3ecc 0x91482ff3db77fcfb 0xffffffffffffffff 0xffffffffffffffff

def z665 : W := mkw 0x0fc0130b77000000 0x003f004c2ddc0000 0xb0f10f1fff800017 0x82c3c43c7ffe0000

def z666 : W := mkw 0xd23b74f655113880 0x0748edd3d95444e2 0xd271f0ffff803c2f 0x8b49c7c3fffe00f0

def z667 : W := mkw 0x2105ab1986eac343 0x808416ac661bab0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z668 : W := mkw 0x0aab70b655000000 0x002aadc2d9540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z669 : W := mkw 0x4bc970b6dddc2ecc 0x912f25c2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z670 : W := mkw 0x2145fb9bcefee743 0x988517ee6f3bfb9d 0xffffffffffffffff 0xffffffffffffffff

def z671 : W := mkw 0x1000000088f7744c 0xf84000000223ddd1 0x0e0e0000007ffc00 0x783838000001fff0

def z672 : W := mkw 0x0000000088c15455 0x2000000002230551 0x060a00000043fc00 0x5818280000010ff0

def z673 : W := mkw 0x0fffbf7f77000000 0x003ffefdfddc0000 0x30f00f1fff800017 0x80c3c03c7ffe0000

def z674 : W := mkw 0x0ffa57ef77000000 0x003fe95fbddc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z675 : W := mkw 0xc4100749aaddffdd 0xb310401d26ab77ff 0x2f8e0f00007fffd0 0x7cbe383c0001ffff

def z676 : W := mkw 0xdeba47ed7311b980 0x077ae91fb5cc46e6 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z677 : W := mkw 0x3fffffff773bb300 0x00fffffffddceecc 0xffffffffffffffff 0xffffffffffffffff

def z678 : W := mkw 0x0efbfdf775000000 0x003beff7ddd40000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z679 : W := mkw 0x5002ccc0003b3a80 0x01400b330000ecea 0xef8fffe0007ffff8 0x7fbe3fff8001ffff

def z680 : W := mkw 0x05d7ffff77000000 0x00175ffffddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z681 : W := mkw 0xf2ffffff753bbb80 0x07cbfffffdd4eeee 0xffffffffffffffff 0xffffffffffffffff

def z682 : W := mkw 0xf23ffefe443fbb88 0x97c8fffbf910feee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z683 : W := mkw 0x1fc2d98377362000 0x587f0b660ddcd880 0x5874f003ffbc0023 0xa161d3c00ffef000

def z684 : W := mkw 0x5000000088dd3ecc 0xf1400000022374fb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z685 : W := mkw 0x2005aa1802aa8341 0x008016a8600aaa0d 0xed9fff1c07ffc3f4 0xf7b67ffc701fff0f

def z686 : W := mkw 0x40000000001c2208 0x9100000000007088 0x08040000003c0000 0x202010000000f000

def z687 : W := mkw 0xf17feefc003bbb82 0x0fc5ffbbf000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z688 : W := mkw 0xf43feffd333bfb91 0x27d0ffbff4ccefee 0xffffffffffffffff 0xffffffffffffffff

def z689 : W := mkw 0x803feefc00019980 0x0200ffbbf0000666 0xe78bfffc0043fffc 0x5f9e2ffff0010fff

def z690 : W := mkw 0x0fc0518377000000 0x003f01460ddc0000 0xd071f0e3ff80002b 0x8341c7c38ffe0000

def z691 : W := mkw 0x0fc01103ffc4445d 0xb03f00440fff1111 0x10700003ff800003 0x8041c0000ffe0000

def z692 : W := mkw 0x0410076dbbc04455 0x2010401db6ef0111 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z693 : W := mkw 0x00c2ddc3e8557400 0x30030b770fa155d0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z694 : W := mkw 0x04d2dfef73000000 0x00134b7fbdcc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z695 : W := mkw 0x3145bb1b8efff743 0xf8c516ec6e3bffdd 0xffdfff1f87fffff6 0xffff7ffc7e1fffff

def z696 : W := mkw 0x90c28d41a8e3ddd5 0x6a430a3506a38f77 0x278a0f000043ffd0 0x5c9e283c00010fff

def z697 : W := mkw 0x0000000088415400 0x2000000002210550 0x060a00000043fc00 0x5818280000010ff0

def z698 : W := mkw 0x400970b6ccdc2ec0 0x910025c2db3370bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z699 : W := mkw 0xf410076dbbfbffd5 0x27d0401db6efefff 0xbfff0fffffffffdf 0xfefffc3fffffffff

def z700 : W := mkw 0x10c2ddc3eaf77441 0x78430b770fabddd1 0xfeffffe3fffffc3b 0xfbfbffff8ffffff0

def z701 : W := mkw 0xef3d223c17888bcc 0x87bcf488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z702 : W := mkw 0xf03feefc88ffffcc 0xffc0ffbbf223ffff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z703 : W := mkw 0xffffffff773b3a80 0x07fffffffddcecea 0xfaf5ffffffbc3c3f 0xabebd7fffffef0f0

def z704 : W := mkw 0x94d28f49aaf7fdd5 0x7a534a3d26abdff7 0x2f8e0f00007fffd0 0x7cbe383c0001ffff

def z705 : W := mkw 0xfdffeffd333bbb80 0x07f7ffbff4cceeee 0xffffffffffffffff 0xffffffffffffffff

def z706 : W := mkw 0x0fc01103ffc4444f 0x983f00440fff1111 0x10700003ff800003 0x8041c0000ffe0000

def z707 : W := mkw 0xf000000088ffffc3 0xffc000000223ffff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z708 : W := mkw 0x52cadde7f9777c8c 0x794b2b779fe5ddf2 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z709 : W := mkw 0x0d34076d33000000 0x0034d01db4cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z710 : W := mkw 0xc419223c13888bd5 0x03106488f04e222f 0x0110001c078003c4 0x84044000701e000f

def z711 : W := mkw 0x420970b6dd5c2e80 0x110825c2db7570ba 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z712 : W := mkw 0xa145bb1b8eefdfd7 0xaa8516ec6e3bbf7f 0xffdfff1f87fffff6 0xffff7ffc7e1fffff

def z713 : W := mkw 0x3fffffff77220000 0x04fffffffddc8800 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z714 : W := mkw 0xd4ba44e479113c94 0x7752e91391e444f2 0x022000e078003c09 0x0808800381e000f0

def z715 : W := mkw 0xf23feefc513bbb80 0x07c8ffbbf144eeee 0xefaffffc787ffffd 0x7fbebffff1e1ffff

def z716 : W := mkw 0x420930369dcc0ecc 0x810824c0da77303b 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z717 : W := mkw 0x616dbb1b86eec343 0x8d85b6ec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z718 : W := mkw 0x5000000088ff3ecc 0x914000000223fcfb 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z719 : W := mkw 0x1000000088f77443 0xf84000000223ddd1 0x0e0e0000007ffc00 0x783838000001fff0

def z720 : W := mkw 0x4fffffff771c2208 0x913ffffffddc7088 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z721 : W := mkw 0x8fd0176fffc1ddd5 0x223f405dbfff0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z722 : W := mkw 0x0fc01103f7c44043 0x883f00440fdf1101 0x10700003ff800003 0x8041c0000ffe0000

def z723 : W := mkw 0xc000000088d9ffd5 0x23000000022367ff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z724 : W := mkw 0x0200508255000000 0x0008014209540000 0xd071f0e3ff80002b 0x8341c7c38ffe0000

def z725 : W := mkw 0x2145bb1b062ac303 0x088516ec6c18ab0c 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z726 : W := mkw 0x4000000088dc264c 0x9100000002237099 0x08040000003c0000 0x202010000000f000

def z727 : W := mkw 0x8011267c00099b80 0x02004499f000266e 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z728 : W := mkw 0x8fd0176f77019980 0x023f405dbddc0666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z729 : W := mkw 0xc61977db661df319 0xb31865df6d9877cc 0x6c86ff00003fc030 0x31b21bfc0000ff00

def z730 : W := mkw 0x12cbf8b655362000 0x584b2fe2d954d880 0xd875f0ffffbc002f 0xa361d7c3fffef000

def z731 : W := mkw 0x0fc255c377000000 0x003f09570ddc0000 0x107000e3ff80000b 0x8041c0038ffe0000

def z732 : W := mkw 0xd43a47ed33113880 0x0750e91fb4cc44e2 0xb2f10fffff803c1f 0x8acbc43ffffe00f0

def z733 : W := mkw 0x1fffffff77322000 0x007ffffffddcc880 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z734 : W := mkw 0x2000000088eec74f 0x988000000223bb1d 0x0d0e0000007fc3c0 0x743438000001ff0f

def z735 : W := mkw 0xf03feefc88fbbfc4 0x07c0ffbbf223eeff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z736 : W := mkw 0x0410022c13000000 0x00104008b04c0000 0x907100ffff80000f 0x8241c403fffe0000

def z737 : W := mkw 0xffffffffff7fff80 0x7ffffffffffdfffe 0xffffffffffffffff 0xffffffffffffffff

def z738 : W := mkw 0x7fffffff773aa300 0x05fffffffddcea8c 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z739 : W := mkw 0x400130369ddc2ecc 0x910004c0da7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z740 : W := mkw 0xc61977ffffd9ffd5 0x231865dfffff67ff 0xffffffffffffffff 0xffffffffffffffff

def z741 : W := mkw 0x041057ef73000000 0x0010415fbdcc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z742 : W := mkw 0xc61972bedfdcafdd 0x931865cafb7f72bf 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z743 : W := mkw 0x8010076da841dd80 0x2200401db6a10776 0xb7eb0ffff843ffdf 0x5edfac3fffe10fff

def z744 : W := mkw 0x3005aa18003bb300 0x00c016a86000eecc 0xef8fff1c007ffff4 0x7fbe3ffc7001ffff

def z745 : W := mkw 0x10c2ddc3e8f77443 0xf8430b770fa3ddd1 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z746 : W := mkw 0x8411223c17888bd5 0x82104488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z747 : W := mkw 0xdeba44e479113c94 0x277ae91391e444f2 0x022000e078003c09 0x0808800381e000f0

def z748 : W := mkw 0x0ebb74f675000000 0x003aedd3d9d40000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z749 : W := mkw 0x14c2ddc3ea777411 0x78530b770fa9ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z750 : W := mkw 0xb03feefc00239100 0x06c0ffbbf0008e44 0xe483fffc0003c03c 0x13920ffff0000f00

def z751 : W := mkw 0x12c2ddc3fdf7744c 0xf84b0b770ff7ddd1 0xfeffffe3fffffc3b 0xfbfbffff8ffffff0

def z752 : W := mkw 0x04ffffff73000000 0x0013fffffdcc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z753 : W := mkw 0x2fffffff772ec303 0x88bffffffddcbb0c 0xfcf7ffffffbfc03f 0xb3f3dffffffeff00

def z754 : W := mkw 0x0ebb77ff77000000 0x003aeddffddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z755 : W := mkw 0x0001231982c8c341 0x0000048c660b230d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z756 : W := mkw 0x520970b6ddff7ecc 0xf94825c2db77fdfb 0xdf7ff0ffffffffef 0xff7dffc3ffffffff

def z757 : W := mkw 0xf43feffdaafbffd5 0x27d0ffbff6abefff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z758 : W := mkw 0x94d2dfef7333b980 0x02534b7fbdcccee6 0xffffffffffffffff 0xffffffffffffffff

def z759 : W := mkw 0x0dffeffd33000000 0x0037ffbff4cc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z760 : W := mkw 0xef3d223c17888bc3 0x87bcf488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z761 : W := mkw 0xc61847edfbd1fddd 0x3318611fb7ef47f7 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z762 : W := mkw 0x30e6ddc3e8777400 0x7cc39b770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z763 : W := mkw 0x0ffffabe57000000 0x003fffeaf95c0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z764 : W := mkw 0x420970b65d102c8c 0x110825c2d97440b2 0xd271f0ffff803c2f 0x8b49c7c3fffe00f0

def z765 : W := mkw 0x42097092ccdc2648 0x910825c24b337099 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z766 : W := mkw 0x0000000088c44443 0xf800000002231111 0x0000000000000000 0x0000000000000000

def z767 : W := mkw 0x20409b0b82eec343 0x8881026c2e0bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z768 : W := mkw 0x620dfabeddfeafcc 0x918837eafb77fabf 0xffffffffffffffff 0xffffffffffffffff

def z769 : W := mkw 0x0fc0112777000000 0x003f00449ddc0000 0x907100ffff80000f 0x8241c403fffe0000

def z770 : W := mkw 0xf03feefc88ffffdd 0xb7c0ffbbf223ffff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z771 : W := mkw 0x0001b81284ee0240 0x800006e04a13b809 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z772 : W := mkw 0x4ebb74f6fddc2ecc 0x913aedd3dbf770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z773 : W := mkw 0x0000000088d42cc4 0x10000000022350b3 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z774 : W := mkw 0x00000541a8c15440 0x2000001506a30551 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z775 : W := mkw 0x00001543a8455400 0x200000550ea11550 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z776 : W := mkw 0x020970b6dd542400 0x100825c2db755090 0xda7df0fffffc3c2f 0xeb69f7c3fffff0f0

def z777 : W := mkw 0x434970b6dddc2ece 0x990d25c2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z778 : W := mkw 0x2fffffff77220002 0x08bffffffddc8800 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z779 : W := mkw 0xc03feefc0019bb80 0x0300ffbbf00066ee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z780 : W := mkw 0x2145bb1b8eeec757 0xa88516ec6e3bbb1d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z781 : W := mkw 0xf03feffd82fbfbc1 0x07c0ffbff60befef 0xffdfffff87fffffe 0xffff7ffffe1fffff

def z782 : W := mkw 0x702fe89088fe2ecc 0x95c0bfa24223f8bb 0x4b0cf000007c3fe0 0x6d2c33c00001f0ff

def z783 : W := mkw 0x80000000008089d5 0x0200000000020227 0x01000000000003c0 0x040400000000000f

def z784 : W := mkw 0x3fffffff7723d103 0x68fffffffddc8f44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z785 : W := mkw 0x52cbfdf7753e2208 0xd94b2ff7ddd4f888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z786 : W := mkw 0x0fffffff77004000 0x683ffffffddc0100 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z787 : W := mkw 0x0ff8112777000000 0x003fe0449ddc0000 0x10700003ff800003 0x8041c0000ffe0000

def z788 : W := mkw 0x8410044020011010 0x2210401100800440 0x0000000000000000 0x0000000000000000

def z789 : W := mkw 0x05c01103ffc44457 0xf81700440fff1111 0x10700003ff800003 0x8041c0000ffe0000

def z790 : W := mkw 0x0540110337000000 0x001500440cdc0000 0x10700003ff800003 0x8041c0000ffe0000

def z791 : W := mkw 0x10c01103e8777400 0x784300440fa1ddd0 0x1e6e0003f87ffc03 0x7879b8000fe1fff0

def z792 : W := mkw 0xf145bb1b86fffbc3 0x8fc516ec6e1bffef 0xffdfff1f87fffff6 0xffff7ffc7e1fffff

def z793 : W := mkw 0x8000000088cddfd5 0xa20000000223377f 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z794 : W := mkw 0x0000000088cc0ec4 0x800000000223303b 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z795 : W := mkw 0xf03feefc80fffbc3 0x8fc0ffbbf203ffef 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z796 : W := mkw 0x2105223c17888bc7 0x80841488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z797 : W := mkw 0x8000002488c1ddd5 0x2200000092230777 0x870b00fc0043ffcc 0x5e1c2c03f0010fff

def z798 : W := mkw 0x7fffffff773b3200 0x05fffffffddcecc8 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z799 : W := mkw 0xa145b8128cefdfd7 0xaa8516e04a33bf7f 0x4f0ef000007fffe0 0x7d3c3bc00001ffff

def z800 : W := mkw 0x020000005900040c 0x1008000001640010 0x0020000078000001 0x0000800001e00000

def z801 : W := mkw 0x0400010133004011 0x2010000404cc0100 0x10700003ff800003 0x8041c0000ffe0000

def z802 : W := mkw 0x0340110357000000 0x000d00440d5c0000 0x10700003ff800003 0x8041c0000ffe0000

def z803 : W := mkw 0x8000002499c1ddd5 0x2200000092670777 0x977b00ffffc3ffcf 0xde5dec03ffff0fff

def z804 : W := mkw 0xe63d223c17888bdd 0x8798f488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z805 : W := mkw 0x0f3d233d37000000 0x003cf48cf4dc0000 0x1070001fff800007 0x8041c0007ffe0000

def z806 : W := mkw 0x0f3d72be57000000 0x003cf5caf95c0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z807 : W := mkw 0xd03a44e488d1fdd5 0x2740e913922347f7 0x070a00e00043ffc8 0x5c1c280380010fff

def z808 : W := mkw 0x8410066c138199d5 0x02104019b04e0667 0xa79b0ffc07c3ffdc 0xde9e6c3ff01f0fff

def z809 : W := mkw 0x0fc2ddc377000000 0x003f0b770ddc0000 0xf0f1ffe3ff80003b 0x83c3c7ff8ffe0000

def z810 : W := mkw 0xc21844e459113c8c 0x13086113916444f2 0x022000e078003c09 0x0808800381e000f0

def z811 : W := mkw 0xf23feefc153bbb80 0x07c8ffbbf054eeee 0xef9ffffc07fffffc 0xffbe7ffff01fffff

def z812 : W := mkw 0x14d2dfef73362000 0x58534b7fbdccd880 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z813 : W := mkw 0x400960b488d82ec4 0x01002582d22360bb 0xcb0df0fc007c3fec 0x6f2c37c3f001f0ff

def z814 : W := mkw 0xf03feefc88ffffc3 0xffc0ffbbf223ffff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z815 : W := mkw 0x630d72bedfdcafcf 0x918c35cafb7f72bf 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z816 : W := mkw 0x8000000088c19dc4 0x0200000002230677 0x070a00000043ffc0 0x5c1c280000010fff

def z817 : W := mkw 0x0fc0990377000000 0x003f02640ddc0000 0xf0f1ff03ff800033 0x83c3c7fc0ffe0000

def z818 : W := mkw 0x0001301204080200 0x000004c048102008 0xd95df01f87fc03e6 0xe76577c07e1ff00f

def z819 : W := mkw 0x2005ae58002b9300 0x008016b96000ae4c 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z820 : W := mkw 0xc61977ff7719bb80 0x031865dffddc66ee 0xffffffffffffffff 0xffffffffffffffff

def z821 : W := mkw 0x4249f892443e2208 0x990927e24910f888 0x4804f000003c0020 0x212013c00000f000

def z822 : W := mkw 0x84509f6fbbe7ddd5 0x2a11427dbeef9f77 0xffffffffffffffff 0xffffffffffffffff

def z823 : W := mkw 0x8000020888c1ddd5 0x2200000822230777 0xa78b0f1c0043ffd4 0x5e9e2c3c70010fff

def z824 : W := mkw 0x0fd0174b77000000 0x003f405d2ddc0000 0x30f00f03ff800013 0x80c3c03c0ffe0000

def z825 : W := mkw 0x0209203415000000 0x00082480d0540000 0x907100ffff80000f 0x8241c403fffe0000

def z826 : W := mkw 0x9fffffff7723d111 0x6a7ffffffddc8f44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z827 : W := mkw 0xe01deefc003bbb80 0x038077bbf000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z828 : W := mkw 0x0000046499c11cc4 0x0000001192670473 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z829 : W := mkw 0xafffffff7723d113 0x2abffffffddc8f44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z830 : W := mkw 0x2000000088eec743 0xf88000000223bb1d 0x0d0e0000007fc3c0 0x743438000001ff0f

def z831 : W := mkw 0x10c2d983c8766400 0x58430b660f21d990 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z832 : W := mkw 0x8eba47edfbc1ddd5 0x223ae91fb7ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z833 : W := mkw 0x020975f775000000 0x000825d7ddd40000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z834 : W := mkw 0x31c6ddc3e8777402 0x78c71b770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z835 : W := mkw 0x0fffffff77040000 0x583ffffffddc1000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z836 : W := mkw 0x2005aa1880ea8340 0x008016a86203aa0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z837 : W := mkw 0x0412cfed33000000 0x00104b3fb4cc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z838 : W := mkw 0xd03a44e419113c84 0x0740e913906444f2 0x022000e078003c09 0x0808800381e000f0

def z839 : W := mkw 0x8d34076dbbc1ddd5 0x2234d01db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z840 : W := mkw 0x0200100255040008 0x9008004009541000 0x10700003ff800003 0x8041c0000ffe0000

def z841 : W := mkw 0x034df8b655000000 0x000d37e2d9540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z842 : W := mkw 0x7beff892443e2208 0x95efbfe24910f888 0x4804f000003c0020 0x212013c00000f000

def z843 : W := mkw 0x8410076dbbc19dc4 0x0210401db6ef0677 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z844 : W := mkw 0x722ff892443a2200 0x05c8bfe24910e888 0x4804f000003c0020 0x212013c00000f000

def z845 : W := mkw 0x461977ffffdc2ecc 0x911865dfffff70bb 0xfbfdfffffffc3fff 0xefeff7fffffff0ff

def z846 : W := mkw 0x2104020802008103 0x0084100820080204 0x0000000000000000 0x0000000000000000

def z847 : W := mkw 0xd03a44e488dd3ecc 0x9740e913922374fb 0x0b0c00e0007c3fc8 0x6c2c30038001f0ff

def z848 : W := mkw 0xe03daa3c002a8b80 0x0780f6a8f000aa2e 0xed8fff1c007fc3f4 0x77b63ffc7001ff0f

def z849 : W := mkw 0x00008b0982e2c141 0x0000022c260b8b05 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z850 : W := mkw 0x0fc29d4377000000 0x003f0a750ddc0000 0x30f00f03ff800013 0x80c3c03c0ffe0000

def z851 : W := mkw 0x2105aa18062a8300 0x008416a86018aa0c 0xed9fff1c07ffc3f4 0xf7b67ffc701fff0f

def z852 : W := mkw 0x120bfcf655333000 0x00482ff3d954ccc0 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z853 : W := mkw 0x0000000088c4445d 0xb000000002231111 0x0000000000000000 0x0000000000000000

def z854 : W := mkw 0x00c3fdd364000000 0x00030ff74d900000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z855 : W := mkw 0xa000000088ebdfd5 0x228000000223af7f 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z856 : W := mkw 0x8010046488c1ddd5 0x2200401192230777 0x070a00e00043ffc8 0x5c1c280380010fff

def z857 : W := mkw 0x31c7ffdb663e2202 0xd8c71fff6d98f888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z858 : W := mkw 0xefffffff77099b80 0x07bffffffddc266e 0xf7fbffffffc3ffff 0xdfdfefffffff0fff

def z859 : W := mkw 0x722ff8b6553a2200 0x05c8bfe2d954e888 0xd875f0ffffbc002f 0xa361d7c3fffef000

def z860 : W := mkw 0xfbfffefe443bbb80 0x07effffbf910eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z861 : W := mkw 0xbdf68f6d33239980 0x06f7da3db4cc8e66 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z862 : W := mkw 0x0e3970b655000000 0x0038e5c2d9540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z863 : W := mkw 0x0550176f37000000 0x0015405dbcdc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z864 : W := mkw 0x420850a6d9d42ccc 0x110821429b6750b3 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z865 : W := mkw 0xf43feefc393bbf94 0x27d0ffbbf0e4eefe 0xefaffffc787ffffd 0x7fbebffff1e1ffff

def z866 : W := mkw 0x4f3d72bedfdc2ecc 0x913cf5cafb7f70bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z867 : W := mkw 0x2145f892443e2202 0x988517e24910f888 0x4804f000003c0020 0x212013c00000f000

def z868 : W := mkw 0x84508f492223d111 0x2a11423d24888f44 0x24820f000003c010 0x1092083c00000f00

def z869 : W := mkw 0x21449b0b82e6c143 0x0885126c2e0b9b05 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z870 : W := mkw 0x8df68f6dbbc1ddd5 0x2237da3db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z871 : W := mkw 0x0ffecfed73000000 0x003ffb3fb5cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z872 : W := mkw 0x10c2ddc3e8737400 0x20430b770fa1cdd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z873 : W := mkw 0x0001311384cc4240 0x800004c44e133109 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z874 : W := mkw 0xe43d277d33088b80 0x0790f49df4cc222e 0xb1f10fffff8003df 0x86c7c43ffffe000f

def z875 : W := mkw 0x803feefc88c1ddd5 0x2200ffbbf2230777 0xe78bfffc0043fffc 0x5f9e2ffff0010fff

def z876 : W := mkw 0x11c7ffdbee777400 0x78471fff6fb9ddd0 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z877 : W := mkw 0x90c2d882c8f7fdd5 0x7a430b620b23dff7 0x4f0ef000007fffe0 0x7d3c3bc00001ffff

def z878 : W := mkw 0x1fffffff77231000 0x007ffffffddc8c40 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z879 : W := mkw 0xa415223c13888bd5 0x02905488f04e222f 0x0110001c078003c4 0x84044000701e000f

def z880 : W := mkw 0xf410076d333bbb80 0x07d0401db4cceeee 0xbfff0fffffffffdf 0xfefffc3fffffffff

def z881 : W := mkw 0xd000000088d1fdd5 0x27400000022347f7 0x070a00000043ffc0 0x5c1c280000010fff

def z882 : W := mkw 0x861977ff7701d111 0x221865dffddc0744 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z883 : W := mkw 0x8010064888c1ddd5 0x2200401922230777 0x278a0f000043ffd0 0x5c9e283c00010fff

def z884 : W := mkw 0x000054c2c8553400 0x100001530b2154d0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z885 : W := mkw 0xbfffffff7723d103 0x0efffffffddc8f44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z886 : W := mkw 0x020840a451000000 0x0008210291440000 0x002000e078000009 0x0000800381e00000

def z887 : W := mkw 0x21448b0982eec343 0x8885122c260bbb0d 0x2d8e0f00007fc3d0 0x74b6383c0001ff0f

def z888 : W := mkw 0x14d2dfeffb777400 0x78534b7fbfedddd0 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z889 : W := mkw 0x8000032d9bc1ddd5 0x2200000cb66f0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z890 : W := mkw 0x2145b81284eec343 0x888516e04a13bb0d 0x4d0ef000007fc3e0 0x75343bc00001ff0f

def z891 : W := mkw 0x31c7f892ccfff743 0xf8c71fe24b33ffdd 0x4f0ef000007fffe0 0x7d3c3bc00001ffff

def z892 : W := mkw 0x31c68f49aafff743 0xf8c71a3d26abffdd 0x2f8e0f00007fffd0 0x7cbe383c0001ffff

def z893 : W := mkw 0x31c7ffdb663bb300 0x00c71fff6d98eecc 0xffffffffffffffff 0xffffffffffffffff

def z894 : W := mkw 0x030d72be57000000 0x000c35caf95c0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z895 : W := mkw 0x0fffffff77142000 0x103ffffffddc5080 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z896 : W := mkw 0x21c7ffdbe6eec343 0x88871fff6f9bbb0d 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z897 : W := mkw 0x80000565b9c1ddd5 0x2200001596e70777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z898 : W := mkw 0x10c2ddc3e8f77455 0x78430b770fa3ddd1 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z899 : W := mkw 0xffffffffffffbfcc 0x97fffffffffffeff 0xffffffffffffffff 0xffffffffffffffff

def z900 : W := mkw 0x4009609088dc2ecc 0x91002582422370bb 0x4b0cf000007c3fe0 0x6d2c33c00001f0ff

def z901 : W := mkw 0x0e80100275000000 0x003a004009d40000 0x10700003ff800003 0x8041c0000ffe0000

def z902 : W := mkw 0x2145bf5baeefd743 0xa88516fd6ebbbf5d 0xffffffffffffffff 0xffffffffffffffff

def z903 : W := mkw 0x0000054120011000 0x0000001504800440 0xb6eb0fe3f843fc1b 0x5adbac3f8fe10ff0

def z904 : W := mkw 0xfffffffffffbffd5 0x27ffffffffffefff 0xffffffffffffffff 0xffffffffffffffff

def z905 : W := mkw 0x1082044020011000 0x6042081100800440 0x0000000000000000 0x0000000000000000

def z906 : W := mkw 0x0fd0156777000000 0x003f40559ddc0000 0x107000e3ff80000b 0x8041c0038ffe0000

def z907 : W := mkw 0x0fc01103ffc4044c 0x903f00440fff1011 0x10700003ff800003 0x8041c0000ffe0000

def z908 : W := mkw 0xe03d223c88dcafcc 0x9780f488f22372bf 0x0b0c001c007c3fc4 0x6c2c30007001f0ff

def z909 : W := mkw 0x075dffff77000000 0x001d77fffddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z910 : W := mkw 0x800003098ac1ddd5 0x2200000c262b0777 0x278a0f000043ffd0 0x5c9e283c00010fff

def z911 : W := mkw 0xd23a44e451113880 0x0748e913914444e2 0x022000e078003c09 0x0808800381e000f0

def z912 : W := mkw 0xf13feefc043bbb82 0x87c4ffbbf010eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z913 : W := mkw 0x8410076dbbc5dddd 0xb210401db6ef1777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z914 : W := mkw 0x0ff4130b77000000 0x003fd04c2ddc0000 0x10700003ff800003 0x8041c0000ffe0000

def z915 : W := mkw 0x0df7bf7f37000000 0x0037defdfcdc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z916 : W := mkw 0x0eba54e675000000 0x003ae95399d40000 0x107000e3ff80000b 0x8041c0038ffe0000

def z917 : W := mkw 0x9eba44e479113c94 0x727ae91391e444f2 0x022000e078003c09 0x0808800381e000f0

def z918 : W := mkw 0xef3d277d37099b80 0x07bcf49df4dc266e 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z919 : W := mkw 0x8410046431011880 0x0210401190c40462 0x022000e078003c09 0x0808800381e000f0

def z920 : W := mkw 0xf007eed8003bbb80 0x07c01fbb6000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z921 : W := mkw 0xd000000088dd3ecc 0x97400000022374fb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z922 : W := mkw 0x04c2ddc373000000 0x00130b770dcc0000 0xf0f1ffe3ff80003b 0x83c3c7ff8ffe0000

def z923 : W := mkw 0x02c0110375000000 0x000b00440dd40000 0x10700003ff800003 0x8041c0000ffe0000

def z924 : W := mkw 0xbfffffff7723d100 0x6efffffffddc8f44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z925 : W := mkw 0x420970b655080a80 0x010825c2d954202a 0xd171f0ffff8003ef 0x8745c7c3fffe000f

def z926 : W := mkw 0x0fc9719377000000 0x003f25c64ddc0000 0x5070f003ff800023 0x8141c3c00ffe0000

def z927 : W := mkw 0xf13feefc06bbbbc3 0x87c4ffbbf01aeeef 0xef9ffffc07fffffc 0xffbe7ffff01fffff

def z928 : W := mkw 0x70000000003a2200 0x05c000000000e888 0x08040000003c0000 0x202010000000f000

def z929 : W := mkw 0x0411377f37000000 0x001044ddfcdc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z930 : W := mkw 0x1082ccc0e8777400 0x78420b3303a1ddd0 0xeeafffe0787ffc39 0x7bbabfff81e1fff0

def z931 : W := mkw 0x1002ddc3e8777400 0x30400b770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z932 : W := mkw 0x10c28f492223d101 0x68430a3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z933 : W := mkw 0x020970b655080200 0x000825c2d9542008 0xd97df0fffffc03ef 0xe765f7c3fffff00f

def z934 : W := mkw 0x0ebfeffd73000000 0x003affbff5cc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z935 : W := mkw 0x4249f9b7ddfe6ecc 0x990927e6df77f9bb 0xffffffffffffffff 0xffffffffffffffff

def z936 : W := mkw 0x1002ccc048333400 0x10400b330120ccd0 0xeeafffe0787ffc39 0x7bbabfff81e1fff0

def z937 : W := mkw 0x0000000088c44457 0xa800000002231111 0x0000000000000000 0x0000000000000000

def z938 : W := mkw 0xf02fecd0003bbb80 0x07c0bfb34000eeee 0xef8fffe0007ffff8 0x7fbe3fff8001ffff

def z939 : W := mkw 0x2145bb1b06aec343 0x888516ec6c1abb0d 0x6d96ff1c07bfc3f4 0xb5b65bfc701eff0f

def z940 : W := mkw 0xf23feefc593bbf8c 0x17c8ffbbf164eefe 0xefaffffc787ffffd 0x7fbebffff1e1ffff

def z941 : W := mkw 0x10c3f892443e2200 0xd8430fe24910f888 0x4804f000003c0020 0x212013c00000f000

def z942 : W := mkw 0xf000000088ffffdd 0xb7c000000223ffff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z943 : W := mkw 0x0f3d323e57000000 0x003cf4c8f95c0000 0x1070001fff800007 0x8041c0007ffe0000

def z944 : W := mkw 0x0fe6990377000000 0x003f9a640ddc0000 0x10700003ff800003 0x8041c0000ffe0000

def z945 : W := mkw 0x020970b6ddc00cc4 0x000825c2db770033 0xd379f0ffffc03fef 0xcf4de7c3ffff00ff

def z946 : W := mkw 0x1fc2ddc3ff777400 0x787f0b770ffdddd0 0xfeffffe3fffffc3b 0xfbfbffff8ffffff0

def z947 : W := mkw 0x8410032d9bc0cdd5 0x0210400cb66f0337 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z948 : W := mkw 0x21c5bb1ba6eec343 0xe88716ec6e9bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z949 : W := mkw 0x6000000088fe2ece 0x998000000223f8bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z950 : W := mkw 0x01401103aec44443 0xa80500440ebb1111 0x10700003ff800003 0x8041c0000ffe0000

def z951 : W := mkw 0x2005ba1a84eec343 0x888016e86a13bb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z952 : W := mkw 0x0ff6dfcb77000000 0x003fdb7f2ddc0000 0xf0f1ffe3ff80003b 0x83c3c7ff8ffe0000

def z953 : W := mkw 0x8f3d277dbfc1ddd5 0x223cf49df6ff0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z954 : W := mkw 0x0ebfeefc71000000 0x003affbbf1c40000 0xe0a1fffc7800003d 0x038287fff1e00000

def z955 : W := mkw 0x420960b415982acc 0x81082582d05660ab 0xcb1df0fc07fc3fec 0xef2c77c3f01ff0ff

def z956 : W := mkw 0xaf3d223c17888bd7 0x82bcf488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z957 : W := mkw 0x0400000039000414 0x2010000000e40010 0x0020000078000001 0x0000800001e00000

def z958 : W := mkw 0x0600110377000000 0x001800440ddc0000 0x10700003ff800003 0x8041c0000ffe0000

def z959 : W := mkw 0x2fffffff77008103 0x00bffffffddc0204 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z960 : W := mkw 0x8410076d33011010 0x2210401db4cc0440 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z961 : W := mkw 0x1042ddc3c8777400 0x18410b770f21ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z962 : W := mkw 0x0410076d33000880 0x0010401db4cc0022 0xb3f90fffffc03fdf 0xcecfe43fffff00ff

def z963 : W := mkw 0xf63fffff773bbb80 0x07d8fffffddceeee 0xffffffffffffffff 0xffffffffffffffff

def z964 : W := mkw 0x5beff892443e2208 0xd96fbfe24910f888 0x4804f000003c0020 0x212013c00000f000

def z965 : W := mkw 0x0001303615000000 0x000004c0d8540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z966 : W := mkw 0x020dfabe55000000 0x000837eaf9540000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z967 : W := mkw 0x0f00010137000000 0x003c000404dc0000 0x10700003ff800003 0x8041c0000ffe0000

def z968 : W := mkw 0x841002088ac1ddd5 0x22104008222b0777 0x070a00000043ffc0 0x5c1c280000010fff

def z969 : W := mkw 0xf03ffefe84ffbbc0 0x87c0fffbfa13feef 0xffdfffff87fffffe 0xffff7ffffe1fffff

def z970 : W := mkw 0x403feefc88dc2ecc 0x9100ffbbf22370bb 0xeb8dfffc007c3ffc 0x6fae37fff001f0ff

def z971 : W := mkw 0x2145b81284ee4243 0x888516e04a13b909 0x4804f000003c0020 0x212013c00000f000

def z972 : W := mkw 0x9012ceec88f7fdd5 0x7a404b3bb223dff7 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z973 : W := mkw 0x8010066c88c19dc4 0x02004019b2230677 0xa78b0ffc0043ffdc 0x5e9e2c3ff0010fff

def z974 : W := mkw 0xf23ffefe553fbb88 0x97c8fffbf954feee 0xffffffffffffffff 0xffffffffffffffff

def z975 : W := mkw 0x8fffffff77008111 0x023ffffffddc0204 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z976 : W := mkw 0xde3a44e411113880 0x0778e913904444e2 0x020000e000003c08 0x08080003800000f0

def z977 : W := mkw 0x4000000000182a80 0x01000000000060aa 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z978 : W := mkw 0xd69a44e479113c9c 0x735a691391e444f2 0x022000e078003c09 0x0808800381e000f0

def z979 : W := mkw 0x04000101aac04455 0x2010000406ab0111 0x0000000000000000 0x0000000000000000

def z980 : W := mkw 0xd43a44e411113894 0x0750e913904444e2 0x020000e000003c08 0x08080003800000f0

def z981 : W := mkw 0x2dc5bb1ba6eec343 0x88b716ec6e9bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z982 : W := mkw 0x00c09d43e8675400 0x780302750fa19d50 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z983 : W := mkw 0xb037ae58002b9300 0x06c0deb96000ae4c 0xed8fff1c007fc3f4 0x77b63ffc7001ff0f

def z984 : W := mkw 0x0fffffff77000880 0x003ffffffddc0022 0xf3f9ffffffc03fff 0xcfcfe7ffffff00ff

def z985 : W := mkw 0xa555bf7f372b9b80 0x029556fdfcdcae6e 0xffffffffffffffff 0xffffffffffffffff

def z986 : W := mkw 0x1002dcc2c8777400 0x78400b730b21ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z987 : W := mkw 0x3147ffdb86fff343 0x88c51fff6e1bffcd 0xffdfffff87fffffe 0xffff7ffffe1fffff

def z988 : W := mkw 0x1002cec80033b100 0x00400b3b2000cec4 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z989 : W := mkw 0x31c7ffdb6623d103 0x68c71fff6d988f44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z990 : W := mkw 0xb1f68f492223d103 0x6ec7da3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z991 : W := mkw 0x30c2ddc3e8fff743 0xf8c30b770fa3ffdd 0xffefffe3f87ffffb 0x7fffbfff8fe1ffff

def z992 : W := mkw 0xf4368f49aafbffd5 0x27d0da3d26abefff 0x2f8e0f00007fffd0 0x7cbe383c0001ffff

def z993 : W := mkw 0x00c01103e8c4444c 0xf80300440fa31111 0x10600003f8000003 0x004180000fe00000

def z994 : W := mkw 0x1fffffff77220000 0x487ffffffddc8800 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z995 : W := mkw 0x0fc0110377040002 0x883f00440ddc1000 0x10700003ff800003 0x8041c0000ffe0000

def z996 : W := mkw 0x0fd977ff77000000 0x003f65dffddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z997 : W := mkw 0x000960b400000000 0x00002582d0000000 0xc001f0fc0000002c 0x030007c3f0000000

def z998 : W := mkw 0x4000000088d42ccc 0x91000000022350b3 0x0200000000003c00 0x08080000000000f0

def z999 : W := mkw 0x400970b69ddc2ec4 0x810025c2da7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1000 : W := mkw 0x12cbfdf775235000 0x684b2ff7ddd48d40 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z1001 : W := mkw 0xb43feffd3323d111 0x26d0ffbff4cc8f44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z1002 : W := mkw 0x0000000080c0c141 0x0000000002030305 0x050a00000043c3c0 0x5414280000010f0f

def z1003 : W := mkw 0xffffffff773fbb88 0x97fffffffddcfeee 0xffffffffffffffff 0xffffffffffffffff

def z1004 : W := mkw 0x2105ba1a86ee8343 0x808416e86a1bba0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1005 : W := mkw 0x423ffefedddc2ecc 0x9108fffbfb7770bb 0xfbfdfffffffc3fff 0xefeff7fffffff0ff

def z1006 : W := mkw 0xc000000088d1fddd 0x33000000022347f7 0x070a00000043ffc0 0x5c1c280000010fff

def z1007 : W := mkw 0xb0368e4888e3ddd5 0x26c0da3922238f77 0x278a0f000043ffd0 0x5c9e283c00010fff

def z1008 : W := mkw 0xdebb74f675193a80 0x077aedd3d9d464ea 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1009 : W := mkw 0x020970b655040008 0x900825c2d9541000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1010 : W := mkw 0x30c7ffdbe87ff700 0x78c31fff6fa1ffdc 0xffeffffff87fffff 0x7fffbfffffe1ffff

def z1011 : W := mkw 0x02001002ccc4044c 0x900800400b331011 0x0000000000000000 0x0000000000000000

def z1012 : W := mkw 0x0fc01103ffc44455 0x783f00440fff1111 0x10700003ff800003 0x8041c0000ffe0000

def z1013 : W := mkw 0x10c2ddc3e8f77440 0x78430b770fa3ddd1 0xffffffffffffffff 0xffffffffffffffff

def z1014 : W := mkw 0x0410076d33008100 0x0010401db4cc0204 0xb5fb0fffffc3c3df 0xd6d7ec3fffff0f0f

def z1015 : W := mkw 0x0ff69f6f77000000 0x003fda7dbddc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1016 : W := mkw 0x9410076dbbf7fdd5 0x7a50401db6efdff7 0xbfff0fffffffffdf 0xfefffc3fffffffff

def z1017 : W := mkw 0x0fc0110377004011 0x203f00440ddc0100 0x10700003ff800003 0x8041c0000ffe0000

def z1018 : W := mkw 0xfcbfeefc203bbb80 0x07f2ffbbf080eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1019 : W := mkw 0x1fffffff77235000 0x687ffffffddc8d40 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z1020 : W := mkw 0x00c09903e8664400 0x780302640fa19910 0xfcefff03f87fc033 0x73f3bffc0fe1ff00

def z1021 : W := mkw 0x0400032dbbc0cdd5 0x2010000cb6ef0337 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1022 : W := mkw 0x3df68f492223d103 0x68f7da3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z1023 : W := mkw 0x0010066c00000000 0x00004019b0000000 0xa0810ffc0000001c 0x0282043ff0000000

def z1024 : W := mkw 0x8010076db9c1ddc4 0x2200401db6e70777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1025 : W := mkw 0x1fffffff77113000 0x007ffffffddc44c0 0xf2f1ffffff803c3f 0x8bcbc7fffffe00f0

def z1026 : W := mkw 0x0fcbfdf777000000 0x003f2ff7dddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1027 : W := mkw 0xf23ffefeccffbfcc 0x97c8fffbfb33feff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1028 : W := mkw 0x420970b6ccdc2ecc 0x910825c2db3370bb 0xcb0df0fc007c3fec 0x6f2c37c3f001f0ff

def z1029 : W := mkw 0xa1448b098ae3ddd7 0x2a85122c262b8f77 0x278a0f000043ffd0 0x5c9e283c00010fff

def z1030 : W := mkw 0x861977ffffc1ddd5 0x221865dfffff0777 0xf7fbffffffc3ffff 0xdfdfefffffff0fff

def z1031 : W := mkw 0x0610176f77000000 0x0018405dbddc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1032 : W := mkw 0x1412cfed33333000 0x00504b3fb4ccccc0 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z1033 : W := mkw 0x841057effbd5fdd5 0x3210415fbfef57f7 0xffffffffffffffff 0xffffffffffffffff

def z1034 : W := mkw 0x8000000088d5fdd5 0x32000000022357f7 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1035 : W := mkw 0x0f10076d37000000 0x003c401db4dc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1036 : W := mkw 0xf02fe890003bbb80 0x07c0bfa24000eeee 0x4f0ef000007fffe0 0x7d3c3bc00001ffff

def z1037 : W := mkw 0x52cbfdf7fd7f7e80 0x794b2ff7dff5fdfa 0xffffffffffffffff 0xffffffffffffffff

def z1038 : W := mkw 0x020970b655102000 0x000825c2d9544080 0xda7df0fffffc3c2f 0xeb69f7c3fffff0f0

def z1039 : W := mkw 0x0fffffff77008100 0x003ffffffddc0204 0xf5fbffffffc3c3ff 0xd7d7efffffff0f0f

def z1040 : W := mkw 0x4000000088c80ecc 0x810000000223203b 0x0308000000403fc0 0x4c0c2000000100ff

def z1041 : W := mkw 0x11c2ddc3ec777402 0xf8470b770fb1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1042 : W := mkw 0x0145bb1b86e6c141 0x080516ec6e1b9b05 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1043 : W := mkw 0x8410002499c1ddd5 0x2210400092670777 0x070a00000043ffc0 0x5c1c280000010fff

def z1044 : W := mkw 0x10c255c3e8557400 0x784309570fa155d0 0x126000e3f8003c0b 0x084980038fe000f0

def z1045 : W := mkw 0xdffa55e777113880 0x077fe9579ddc44e2 0x127000e3ff803c0b 0x8849c0038ffe00f0

def z1046 : W := mkw 0x84100749aac1d555 0x2210401d26ab0755 0x24820f000003c010 0x1092083c00000f00

def z1047 : W := mkw 0x4fffffff77102008 0x113ffffffddc4080 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1048 : W := mkw 0x0410076d33011000 0x0010401db4cc0440 0xb6fb0fffffc3fc1f 0xdadbec3fffff0ff0

def z1049 : W := mkw 0x400970b6c85c2e80 0x110025c2db2170ba 0xdb6df0fff87c3fef 0x6f6db7c3ffe1f0ff

def z1050 : W := mkw 0x2fc5b913772e0202 0x88bf16e44ddcb808 0x5874f003ffbc0023 0xa161d3c00ffef000

def z1051 : W := mkw 0xb2369e4adde7954c 0x96c8da792b779e55 0x34f20f03ff83c013 0x90d3c83c0ffe0f00

def z1052 : W := mkw 0x6f3d223c17888bcf 0x81bcf488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z1053 : W := mkw 0xf0bfeefc683bbf80 0x77c2ffbbf1a0eefe 0xefaffffc787ffffd 0x7fbebffff1e1ffff

def z1054 : W := mkw 0x0fea518377000000 0x003fa9460ddc0000 0x10700003ff800003 0x8041c0000ffe0000

def z1055 : W := mkw 0xf03feefc99fbbfc4 0x07c0ffbbf267eeff 0xffffffffffffffff 0xffffffffffffffff

def z1056 : W := mkw 0x7feff993773a2200 0x05ffbfe64ddce888 0x5874f003ffbc0023 0xa161d3c00ffef000

def z1057 : W := mkw 0xf43feefc13bbbbd5 0x07d0ffbbf04eeeef 0xef9ffffc07fffffc 0xffbe7ffff01fffff

def z1058 : W := mkw 0x420970b655102008 0x110825c2d9544080 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1059 : W := mkw 0x8410002411000894 0x0210400090440022 0x0000000000000000 0x0000000000000000

def z1060 : W := mkw 0x0410046431000000 0x0010401190c40000 0x002000e078000009 0x0000800381e00000

def z1061 : W := mkw 0x84100565b9c15cd4 0x2210401596e70573 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1062 : W := mkw 0x00c01103e8c44455 0x780300440fa31111 0x10600003f8000003 0x004180000fe00000

def z1063 : W := mkw 0x2145b91384ee4242 0x888516e44e13b909 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1064 : W := mkw 0xf03feefc88ffffcf 0x9fc0ffbbf223ffff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1065 : W := mkw 0x0000002488c00cc4 0x0000000092230033 0x830900fc00403fcc 0x4e0c2403f00100ff

def z1066 : W := mkw 0x020000001580004c 0x8008000000560001 0x0010000007800000 0x80004000001e0000

def z1067 : W := mkw 0x0fc851a777000000 0x003f21469ddc0000 0x107000e3ff80000b 0x8041c0038ffe0000

def z1068 : W := mkw 0x020050a6ddd42ccc 0x900801429b7750b3 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1069 : W := mkw 0x0000000011000000 0x0000000000440000 0x10700003ff800003 0x8041c0000ffe0000

def z1070 : W := mkw 0x02401103ddc4444c 0x980900440f771111 0x10700003ff800003 0x8041c0000ffe0000

def z1071 : W := mkw 0x06dbffff77000000 0x001b6ffffddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1072 : W := mkw 0x4208002499dc2ecc 0x91082000926770bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z1073 : W := mkw 0x8fffffff77011010 0x223ffffffddc0440 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1074 : W := mkw 0x50c2d882c8fe2ecc 0xd9430b620b23f8bb 0x4b0cf000007c3fe0 0x6d2c33c00001f0ff

def z1075 : W := mkw 0x2145ab1982eac343 0x088516ac660bab0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1076 : W := mkw 0x4beff892ccdc2ecc 0x912fbfe24b3370bb 0x4b0cf000007c3fe0 0x6d2c33c00001f0ff

def z1077 : W := mkw 0x2105201004080202 0x8084148040102008 0x0000000000000000 0x0000000000000000

def z1078 : W := mkw 0x0e8970b675000000 0x003a25c2d9d40000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1079 : W := mkw 0x11c2ddc3ea777403 0x78470b770fa9ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1080 : W := mkw 0x0f3d277d37000000 0x003cf49df4dc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1081 : W := mkw 0x2fffffff772a0200 0x00bffffffddca808 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z1082 : W := mkw 0x8010066c99c1ddd5 0x22004019b2670777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1083 : W := mkw 0x622d70b6dddc2ecc 0x9588b5c2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1084 : W := mkw 0x0ffd73bf77000000 0x003ff5cefddc0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1085 : W := mkw 0xe33d223c17888bcf 0x878cf488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z1086 : W := mkw 0x0beffbbf57000000 0x002fbfeefd5c0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1087 : W := mkw 0x7fffffff773a2a80 0x05fffffffddce8aa 0xfbfdfffffffc3fff 0xefeff7fffffff0ff

def z1088 : W := mkw 0x8df68f49aac1ddd5 0x2237da3d26ab0777 0x278a0f000043ffd0 0x5c9e283c00010fff

def z1089 : W := mkw 0x0410076dbb415400 0x2010401db6ed0550 0xb6fb0fffffc3fc1f 0xdadbec3fffff0ff0

def z1090 : W := mkw 0x0beff89255000000 0x002fbfe249540000 0x5070f003ff800023 0x8141c3c00ffe0000

def z1091 : W := mkw 0x0f00100257000000 0x003c0040095c0000 0x10700003ff800003 0x8041c0000ffe0000

def z1092 : W := mkw 0x1000000088f7f541 0x784000000223dfd5 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1093 : W := mkw 0x520bf892443e2208 0x91482fe24910f888 0x4804f000003c0020 0x212013c00000f000

def z1094 : W := mkw 0x2fffffff772ac303 0x08bffffffddcab0c 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z1095 : W := mkw 0x6145bb1b8efeefcf 0x998516ec6e3bfbbf 0xffdfff1f87fffff6 0xffff7ffc7e1fffff

def z1096 : W := mkw 0xcf3d223c17888bdd 0x833cf488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z1097 : W := mkw 0x94d2ddc3e8777410 0x7a534b770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1098 : W := mkw 0x4e3970b6dddc2ecc 0x9138e5c2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1099 : W := mkw 0x0000000088cc064c 0x9000000002233019 0x090c0000007c03c0 0x642430000001f00f

def z1100 : W := mkw 0x02013036ddcc0ecc 0x900804c0db77303b 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1101 : W := mkw 0x10c2ddc3e8773400 0x10430b770fa1dcd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1102 : W := mkw 0x0befffdb66000000 0x002fbfff6d980000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1103 : W := mkw 0x94d2dde7f9777c94 0x7a534b779fe5ddf2 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1104 : W := mkw 0x0feff9b777000000 0x003fbfe6dddc0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1105 : W := mkw 0x1082408040102000 0x5042090201004080 0x0000000000000000 0x0000000000000000

def z1106 : W := mkw 0x0fc0154377000000 0x003f00550ddc0000 0xb0f10fe3ff80001b 0x82c3c43f8ffe0000

def z1107 : W := mkw 0x6005aa1888feafcc 0x918016a86223fabf 0xef8fff1c007ffff4 0x7fbe3ffc7001ffff

def z1108 : W := mkw 0x0f7dbf7f37000000 0x003df6fdfcdc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1109 : W := mkw 0x00c01103ecc44440 0xf80300440fb31111 0x10700003ff800003 0x8041c0000ffe0000

def z1110 : W := mkw 0x9492076dbbc1ddd5 0x6252481db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1111 : W := mkw 0x620d223c15888bcc 0x81883488f056222f 0x0110001c078003c4 0x84044000701e000f

def z1112 : W := mkw 0x21448b0982e6c143 0x8885122c260b9b05 0x24820f000003c010 0x1092083c00000f00

def z1113 : W := mkw 0x1082cdc1e8737400 0x70420b3707a1cdd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1114 : W := mkw 0xfbfffefe553bbb80 0x07effffbf954eeee 0xffffffffffffffff 0xffffffffffffffff

def z1115 : W := mkw 0xb036ceec0033b980 0x06c0db3bb000cee6 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1116 : W := mkw 0x060971b777000000 0x001825c6dddc0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1117 : W := mkw 0x4209203415080a80 0x01082480d054202a 0x0110001c078003c4 0x84044000701e000f

def z1118 : W := mkw 0x1082dcc2e8773400 0x70420b730ba1dcd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1119 : W := mkw 0x4000000088fe6ecc 0x990000000223f9bb 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1120 : W := mkw 0x0410074933000000 0x0010401d24cc0000 0x30f00f03ff800013 0x80c3c03c0ffe0000

def z1121 : W := mkw 0xf43feefc113bbb94 0x07d0ffbbf044eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1122 : W := mkw 0x6beff892443e220a 0x99afbfe24910f888 0x4804f000003c0020 0x212013c00000f000

def z1123 : W := mkw 0xf00960b4003bbb80 0x07c02582d000eeee 0xcf0ff0fc007fffec 0x7f3c3fc3f001ffff

def z1124 : W := mkw 0x0f3feefc17000000 0x003cffbbf05c0000 0xe091fffc0780003c 0x838247fff01e0000

def z1125 : W := mkw 0x1002ccc088733400 0x00400b330221ccd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1126 : W := mkw 0xdeba44e479113c8c 0x177ae91391e444f2 0x022000e078003c09 0x0808800381e000f0

def z1127 : W := mkw 0xd03aceec0033b980 0x0740eb3bb000cee6 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1128 : W := mkw 0x0fc7ffdb77000000 0x003f1fff6ddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1129 : W := mkw 0xa4148f492223d111 0x2290523d24888f44 0x24820f000003c010 0x1092083c00000f00

def z1130 : W := mkw 0x2145ba1a06ae8343 0x888516e8681aba0d 0xed9fff1c07ffc3f4 0xf7b67ffc701fff0f

def z1131 : W := mkw 0x42c970b6dddc2ecc 0xd90b25c2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1132 : W := mkw 0x503feefc003b3a80 0x0140ffbbf000ecea 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1133 : W := mkw 0x8550076dbbc1ddd7 0x2a15401db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1134 : W := mkw 0x00c01103eac44441 0x780300440fab1111 0x10700003ff800003 0x8041c0000ffe0000

def z1135 : W := mkw 0x420970b65500088c 0x010825c2d9540022 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1136 : W := mkw 0x2145bb1b86ee8340 0x808516ec6e1bba0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1137 : W := mkw 0xc01966fc88ddffdd 0xb300659bf22377ff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1138 : W := mkw 0xe03d223c11888bc4 0x0780f488f046222f 0x0110001c078003c4 0x84044000701e000f

def z1139 : W := mkw 0x8410076d33019100 0x0210401db4cc0644 0xb4f30fffff83c01f 0x92d3cc3ffffe0f00

def z1140 : W := mkw 0x2545bb1bbfeec757 0xa89516ec6effbb1d 0xfdffff1fffffc3f7 0xf7f7fffc7fffff0f

def z1141 : W := mkw 0x0fffffdb77000000 0x003fffff6ddc0000 0x70f0ff03ff800033 0x81c3c3fc0ffe0000

def z1142 : W := mkw 0x8410076d338199d5 0x0210401db4ce0667 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1143 : W := mkw 0x00c2ddc3e8675400 0x28030b770fa19d50 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1144 : W := mkw 0x0040ddc3e8777400 0x380103770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1145 : W := mkw 0x0000d882c8762400 0x100003620b21d890 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1146 : W := mkw 0x0410046431000000 0x0010401190c40000 0x907100ffff80000f 0x8241c403fffe0000

def z1147 : W := mkw 0xc61974f6fddd3edc 0xb31865d3dbf774fb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1148 : W := mkw 0x0209303655000000 0x000824c0d9540000 0x1070001fff800007 0x8041c0007ffe0000

def z1149 : W := mkw 0x0fd0132f77000000 0x003f404cbddc0000 0x1070001fff800007 0x8041c0007ffe0000

def z1150 : W := mkw 0x90f2ddc3e8777400 0x7e43cb770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1151 : W := mkw 0x020970b6ddd42cc4 0x100825c2db7750b3 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1152 : W := mkw 0x3002ccc0003bb300 0x00c00b330000eecc 0xef8fffe0007ffff8 0x7fbe3fff8001ffff

def z1153 : W := mkw 0x2105331b86ccc343 0x808414cc6e1b330d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1154 : W := mkw 0x7000000088fe2ecc 0x95c000000223f8bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z1155 : W := mkw 0x420970b6441c2a88 0x910825c2d91070aa 0xcb0df0fc007c3fec 0x6f2c37c3f001f0ff

def z1156 : W := mkw 0x400050a6d9dc2ecc 0x910001429b6770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1157 : W := mkw 0x10c28d41a8675400 0x78430a3506a19d50 0x24820f000003c010 0x1092083c00000f00

def z1158 : W := mkw 0x1040d983c8777400 0x784103660f21ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1159 : W := mkw 0x0410076db3c0c141 0x0010401db6cf0305 0xb5fb0fffffc3c3df 0xd6d7ec3fffff0f0f

def z1160 : W := mkw 0x1fc2ddc377333000 0x007f0b770ddcccc0 0xfeffffe3fffffc3b 0xfbfbffff8ffffff0

def z1161 : W := mkw 0xb5768f492223d113 0x2ed5da3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z1162 : W := mkw 0x020970b6ddc4044c 0x900825c2db771011 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1163 : W := mkw 0x2000000088fee743 0x988000000223fb9d 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1164 : W := mkw 0xadf68f492223d113 0x2ab7da3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z1165 : W := mkw 0x0ffdbb3f77000000 0x003ff6ecfddc0000 0xf0f1ff1fff800037 0x83c3c7fc7ffe0000

def z1166 : W := mkw 0x0ffffcf675000000 0x003ffff3d9d40000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1167 : W := mkw 0x0545bb1b37000000 0x001516ec6cdc0000 0xf0f1ff1fff800037 0x83c3c7fc7ffe0000

def z1168 : W := mkw 0xcfffffff77000880 0x073ffffffddc0022 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1169 : W := mkw 0x8410076d338089d5 0x0210401db4ce0227 0xb1f10fffff8003df 0x86c7c43ffffe000f

def z1170 : W := mkw 0x0fd0176f77000000 0x003f405dbddc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1171 : W := mkw 0xa555bf7f3723d113 0x2a9556fdfcdc8f44 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z1172 : W := mkw 0x10c2dcc268373400 0x78430b7309a0dcd0 0xeeafffe0787ffc39 0x7bbabfff81e1fff0

def z1173 : W := mkw 0x0000012599c04cc4 0x0000000496670133 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1174 : W := mkw 0x0200100244040008 0x9008004009101000 0x0000000000000000 0x0000000000000000

def z1175 : W := mkw 0x057fffff37000000 0x0015fffffcdc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1176 : W := mkw 0xd03acce400333880 0x0740eb339000cce2 0xee8fffe0007ffc38 0x7bba3fff8001fff0

def z1177 : W := mkw 0x049247ed73000000 0x0012491fb5cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1178 : W := mkw 0x2345bb1bdfeec74f 0x988d16ec6f7fbb1d 0xfdffff1fffffc3f7 0xf7f7fffc7fffff0f

def z1179 : W := mkw 0x8410076d3b011c94 0x2210401db4ec0472 0xb2f10fffff803c1f 0x8acbc43ffffe00f0

def z1180 : W := mkw 0xf23feefc043bbb88 0x87c8ffbbf010eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1181 : W := mkw 0x8fffffff7701d111 0x223ffffffddc0744 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z1182 : W := mkw 0x2045bb1b82eec341 0x088116ec6e0bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1183 : W := mkw 0x0000000088d4244c 0x9000000002235091 0x0a0c0000007c3c00 0x682830000001f0f0

def z1184 : W := mkw 0x0000076dbbc1ddc5 0x2000001db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1185 : W := mkw 0x0000000088c4444c 0xf800000002231111 0x0000000000000000 0x0000000000000000

def z1186 : W := mkw 0xc61977ffffddbfcc 0x931865dfffff76ff 0xffffffffffffffff 0xffffffffffffffff

def z1187 : W := mkw 0xf37fffff573bbb80 0x07cdfffffd5ceeee 0xffffffffffffffff 0xffffffffffffffff

def z1188 : W := mkw 0x0400000013800055 0x00100000004e0001 0x0010000007800000 0x80004000001e0000

def z1189 : W := mkw 0x8010076d82c1d9c1 0x0200401db60b0767 0xb7db0fff87c3ffde 0xdedf6c3ffe1f0fff

def z1190 : W := mkw 0x0515277d37000000 0x0014549df4dc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1191 : W := mkw 0x0140990386e64043 0x880502640e1b9901 0xfcdfff0387ffc032 0xf3f37ffc0e1fff00

def z1192 : W := mkw 0xf43feffd223bfb91 0x27d0ffbff488efee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1193 : W := mkw 0x461977ff771c2208 0x911865dffddc7088 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z1194 : W := mkw 0x42c971b7fddc6ecc 0xf90b25c6dff771bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1195 : W := mkw 0x12c2ddc3ec777408 0xf84b0b770fb1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1196 : W := mkw 0x0040990380e64040 0x080102640e039901 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1197 : W := mkw 0x5fffffff77102000 0x057ffffffddc4080 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1198 : W := mkw 0x10409d43a8777400 0x784102750ea1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1199 : W := mkw 0x0410056533000000 0x0010401594cc0000 0x107000e3ff80000b 0x8041c0038ffe0000

def z1200 : W := mkw 0xe03d66fc0019bb80 0x0780f59bf00066ee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1201 : W := mkw 0x723ffefe553e2208 0x95c8fffbf954f888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z1202 : W := mkw 0x9432076dbbc1ddd5 0x2650c81db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1203 : W := mkw 0x4000002488dc2ecc 0x91000000922370bb 0x8b0d00fc007c3fcc 0x6e2c3403f001f0ff

def z1204 : W := mkw 0x8010066c88c1ddd5 0x22004019b2230777 0xa78b0ffc0043ffdc 0x5e9e2c3ff0010fff

def z1205 : W := mkw 0x1003ecd0003b3200 0x00400fb34000ecc8 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1206 : W := mkw 0x70eff892403e2200 0x5dc3bfe24900f888 0x4804f000003c0020 0x212013c00000f000

def z1207 : W := mkw 0x25548f6d3322c103 0x0895523db4cc8b04 0xb4f30fffff83c01f 0x92d3cc3ffffe0f00

def z1208 : W := mkw 0x8cb2076dbbc1ddd5 0x2232c81db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1209 : W := mkw 0xfdffeffd223bbb80 0x07f7ffbff488eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1210 : W := mkw 0xb4368f6d33239100 0x06d0da3db4cc8e44 0xb4f30fffff83c01f 0x92d3cc3ffffe0f00

def z1211 : W := mkw 0x8000000088c1d555 0x2200000002230755 0x040200000003c000 0x1010080000000f00

def z1212 : W := mkw 0x1fffffff77362000 0x587ffffffddcd880 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z1213 : W := mkw 0x843feffdbbc1ddd5 0x2210ffbff6ef0777 0xf7fbffffffc3ffff 0xdfdfefffffff0fff

def z1214 : W := mkw 0xf03feefc88ffffd5 0x7fc0ffbbf223ffff 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1215 : W := mkw 0x42001002dddc2ecc 0x910800400b7770bb 0x1b7c0003fffc3fc3 0xec6df0000ffff0ff

def z1216 : W := mkw 0x0fc5b91377000000 0x003f16e44ddc0000 0x5070f003ff800023 0x8141c3c00ffe0000

def z1217 : W := mkw 0x0400010122004011 0x2010000404880100 0x0000000000000000 0x0000000000000000

def z1218 : W := mkw 0xf012ceec003bbb80 0x07c04b3bb000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1219 : W := mkw 0x420970b6d5dc2ac0 0x810825c2db5770ab 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1220 : W := mkw 0x0000000088c00444 0x0000000002230011 0x0000000000000000 0x0000000000000000

def z1221 : W := mkw 0x94d2dfeffb77fd80 0x7a534b7fbfeddff6 0xffffffffffffffff 0xffffffffffffffff

def z1222 : W := mkw 0xe000000088ffffdf 0xbb8000000223ffff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1223 : W := mkw 0x6fffffff773aab80 0x01bffffffddceaae 0xffffffffffffffff 0xffffffffffffffff

def z1224 : W := mkw 0x4fffffff77080a80 0x013ffffffddc202a 0xf1f1ffffff8003ff 0x87c7c7fffffe000f

def z1225 : W := mkw 0xef3d72be5718ab80 0x07bcf5caf95c62ae 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1226 : W := mkw 0xf0c2ddc3e87fff80 0x7fc30b770fa1fffe 0xffefffe3f87ffffb 0x7fffbfff8fe1ffff

def z1227 : W := mkw 0x0ffffdf777000000 0x003ffff7dddc0000 0x5070f0e3ff80002b 0x8141c3c38ffe0000

def z1228 : W := mkw 0x020970b6d5cc0240 0x800825c2db573009 0xd97df0fffffc03ef 0xe765f7c3fffff00f

def z1229 : W := mkw 0x8000000088e7ddd5 0x2a00000002239f77 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1230 : W := mkw 0x949247edfbd1fdd5 0x7252491fb7ef47f7 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1231 : W := mkw 0xa005aa18002b9b80 0x028016a86000ae6e 0xef8fff1c007ffff4 0x7fbe3ffc7001ffff

def z1232 : W := mkw 0x0fbf76fe77000000 0x003efddbf9dc0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1233 : W := mkw 0x0005aa1800000000 0x000016a860000000 0xe081ff1c00000034 0x038207fc70000000

def z1234 : W := mkw 0x8000044088c1ddd5 0x2200001102230777 0xa78b0fe00043ffd8 0x5e9e2c3f80010fff

def z1235 : W := mkw 0xa155bf7f86efdbc3 0x8a8556fdfe1bbf6f 0xffdfffff87fffffe 0xffff7ffffe1fffff

def z1236 : W := mkw 0x04401103bbc44455 0x281100440eef1111 0x10700003ff800003 0x8041c0000ffe0000

def z1237 : W := mkw 0xb037ae7c002b9b80 0x06c0deb9f000ae6e 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1238 : W := mkw 0x00005183c8546400 0x100001460f215190 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1239 : W := mkw 0x1fffffff77377000 0x787ffffffddcddc0 0xfcf7ffffffbfc03f 0xb3f3dffffffeff00

def z1240 : W := mkw 0xdfffffff77193a80 0x077ffffffddc64ea 0xfbfdfffffffc3fff 0xefeff7fffffff0ff

def z1241 : W := mkw 0x00c2dfcb62000000 0x00030b7f2d880000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1242 : W := mkw 0x603feefc003aab80 0x0180ffbbf000eaae 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1243 : W := mkw 0x4fc971b777182a80 0x013f25c6dddc60aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1244 : W := mkw 0x0f0970b657000000 0x003c25c2d95c0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1245 : W := mkw 0x8550176fbfc5ddd7 0xaa15405dbeff1777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1246 : W := mkw 0xf9ffeefc003bbb80 0x07e7ffbbf000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1247 : W := mkw 0x04509f6f33000000 0x0011427dbccc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1248 : W := mkw 0x7beff8b6553a2a80 0x05efbfe2d954e8aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1249 : W := mkw 0x0145bf5b26000000 0x000516fd6c980000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1250 : W := mkw 0xa555bb1b86eec353 0x8a9556ec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1251 : W := mkw 0x0410076dbbc1d541 0x2010401db6ef0755 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1252 : W := mkw 0x2145ba1a84ee8342 0x888516e86a13ba0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1253 : W := mkw 0x0bc0100255000000 0x002f004009540000 0x10700003ff800003 0x8041c0000ffe0000

def z1254 : W := mkw 0xf03acce4003bbb80 0x07c0eb339000eeee 0xef8fffe0007ffff8 0x7fbe3fff8001ffff

def z1255 : W := mkw 0x0000022c99c08dc4 0x00000008b2670237 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1256 : W := mkw 0xc61970b6dddc2edc 0x931865c2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1257 : W := mkw 0x2345bb1bc6eec34b 0x988d16ec6f1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1258 : W := mkw 0x2beff892442e0202 0x88afbfe24910b808 0x4804f000003c0020 0x212013c00000f000

def z1259 : W := mkw 0x420970b655080208 0x810825c2d9542008 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1260 : W := mkw 0xc219223c15888bcc 0x83086488f056222f 0x0110001c078003c4 0x84044000701e000f

def z1261 : W := mkw 0xb036cec80033b100 0x06c0db3b2000cec4 0xee8fffe0007ffc38 0x7bba3fff8001fff0

def z1262 : W := mkw 0x0fc01103ffc4444c 0xf83f00440fff1111 0x10700003ff800003 0x8041c0000ffe0000

def z1263 : W := mkw 0x6005aa18003aab80 0x018016a86000eaae 0xef8fff1c007ffff4 0x7fbe3ffc7001ffff

def z1264 : W := mkw 0x0f3d77ff77000000 0x003cf5dffddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1265 : W := mkw 0x0000000080cc0240 0x8000000002033009 0x090c0000007c03c0 0x642430000001f00f

def z1266 : W := mkw 0x9000000088f3fdd5 0x224000000223cff7 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1267 : W := mkw 0x702feabc003aab80 0x05c0bfaaf000eaae 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1268 : W := mkw 0x2005aa1804aa8340 0x808016a86012aa0d 0xed9fff1c07ffc3f4 0xf7b67ffc701fff0f

def z1269 : W := mkw 0xdfffffff7711b980 0x077ffffffddc46e6 0xf7fbffffffc3ffff 0xdfdfefffffff0fff

def z1270 : W := mkw 0x0f00000017000000 0x003c0000005c0000 0x0010000007800000 0x80004000001e0000

def z1271 : W := mkw 0x0fc49b0b77000000 0x003f126c2ddc0000 0x30f00f03ff800013 0x80c3c03c0ffe0000

def z1272 : W := mkw 0xe03deabc003aab80 0x0780f7aaf000eaae 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1273 : W := mkw 0x000040a499d02cc4 0x00000102926740b3 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1274 : W := mkw 0x634df892ccfeefcf 0x998d37e24b33fbbf 0x4f0ef000007fffe0 0x7d3c3bc00001ffff

def z1275 : W := mkw 0x0000000088c04cd5 0x2000000002230133 0x0308000000403fc0 0x4c0c2000000100ff

def z1276 : W := mkw 0x941244e439113c94 0x2250491390e444f2 0x022000e078003c09 0x0808800381e000f0

def z1277 : W := mkw 0xa000000088e3ddd7 0x2a80000002238f77 0x070a00000043ffc0 0x5c1c280000010fff

def z1278 : W := mkw 0x8000000088c11cd4 0x2200000002230473 0x0308000000403fc0 0x4c0c2000000100ff

def z1279 : W := mkw 0x0ffedfef77000000 0x003ffb7fbddc0000 0x30f00fe3ff80001b 0x80c3c03f8ffe0000

def z1280 : W := mkw 0xffffffff7733b980 0x07fffffffddccee6 0xf6f3ffffff83fc3f 0x9bdbcffffffe0ff0

def z1281 : W := mkw 0x0fd5bf7f77000000 0x003f56fdfddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1282 : W := mkw 0x0040110380444000 0x080100440e011100 0x1040000380000002 0x004100000e000000

def z1283 : W := mkw 0x02c971b775000000 0x000b25c6ddd40000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1284 : W := mkw 0x041967fd33000000 0x0010659ff4cc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1285 : W := mkw 0x903feefc0033b980 0x0240ffbbf000cee6 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1286 : W := mkw 0x8410076d3b019d94 0x2210401db4ec0676 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1287 : W := mkw 0x8000000008011c94 0x2200000000200472 0x0200000000003c00 0x08080000000000f0

def z1288 : W := mkw 0xb037eed8003bb300 0x06c0dfbb6000eecc 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1289 : W := mkw 0xd43a44e431113880 0x0750e91390c444e2 0x022000e078003c09 0x0808800381e000f0

def z1290 : W := mkw 0x420960b4d9d82ecc 0x11082582d36760bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1291 : W := mkw 0xf0368e4888ffbfcc 0x97c0da392223feff 0x2f8e0f00007fffd0 0x7cbe383c0001ffff

def z1292 : W := mkw 0x061972be57000000 0x001865caf95c0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1293 : W := mkw 0x0ebffefe75000000 0x003afffbf9d40000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1294 : W := mkw 0x8410020802008111 0x0210400820080204 0x0000000000000000 0x0000000000000000

def z1295 : W := mkw 0x4000000088dcefcd 0x91000000022373bf 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1296 : W := mkw 0x71eff892443e2202 0xddc7bfe24910f888 0x4804f000003c0020 0x212013c00000f000

def z1297 : W := mkw 0x0fc1311377000000 0x003f04c44ddc0000 0xd071f01fff800027 0x8341c7c07ffe0000

def z1298 : W := mkw 0x2000000088efd743 0xa88000000223bf5d 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1299 : W := mkw 0x01409b0b86e6c143 0x8805026c2e1b9b05 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1300 : W := mkw 0x0fc01103ffc44443 0xf83f00440fff1111 0x10700003ff800003 0x8041c0000ffe0000

def z1301 : W := mkw 0x8410076d33000894 0x0210401db4cc0022 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1302 : W := mkw 0x04368f6d33000000 0x0010da3db4cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1303 : W := mkw 0x0410076d33015000 0x2010401db4cc0540 0xb4f30fffff83c01f 0x92d3cc3ffffe0f00

def z1304 : W := mkw 0x42084080c8dc2ecc 0x91082102032370bb 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z1305 : W := mkw 0x6000000088feafcc 0x918000000223fabf 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1306 : W := mkw 0xc000000088ddbfcc 0x93000000022376ff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1307 : W := mkw 0x4000000088d02ccc 0x11000000022340b3 0x0308000000403fc0 0x4c0c2000000100ff

def z1308 : W := mkw 0xbff69f4b77239100 0x06ffda7d2ddc8e44 0x34f20f03ff83c013 0x90d3c83c0ffe0f00

def z1309 : W := mkw 0x4fffffff77080208 0x813ffffffddc2008 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1310 : W := mkw 0x0f7dfbbf57000000 0x003df7eefd5c0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1311 : W := mkw 0x0001203499c80ec4 0x00000480d267203b 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1312 : W := mkw 0x00c01103f9c44444 0x780300440fe71111 0x10700003ff800003 0x8041c0000ffe0000

def z1313 : W := mkw 0x020840a451000000 0x0008210291440000 0x907100ffff80000f 0x8241c403fffe0000

def z1314 : W := mkw 0x52cbfdf7753b3a80 0x014b2ff7ddd4ecea 0xffffffffffffffff 0xffffffffffffffff

def z1315 : W := mkw 0x0fffffff770c0200 0x803ffffffddc3008 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z1316 : W := mkw 0x0fc0110377040008 0x903f00440ddc1000 0x10700003ff800003 0x8041c0000ffe0000

def z1317 : W := mkw 0x0201301255000000 0x000804c049540000 0xd071f01fff800027 0x8341c7c07ffe0000

def z1318 : W := mkw 0xd03feefc00113880 0x0740ffbbf00044e2 0xe281fffc00003c3c 0x0b8a07fff00000f0

def z1319 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z1320 : W := mkw 0xa5548f49aaefdfd7 0xaa95523d26abbf7f 0x2f8e0f00007fffd0 0x7cbe383c0001ffff

def z1321 : W := mkw 0x2b6dbb1b86eec343 0x88adb6ec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1322 : W := mkw 0x3007eed888fff743 0xf8c01fbb6223ffdd 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1323 : W := mkw 0x420970b655182200 0x010825c2d9546088 0xd875f0ffffbc002f 0xa361d7c3fffef000

def z1324 : W := mkw 0x023b74f655000000 0x0008edd3d9540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1325 : W := mkw 0x7000000088ffffcf 0xf9c000000223ffff 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1326 : W := mkw 0x0ffadde777000000 0x003feb779ddc0000 0xf0f1ffe3ff80003b 0x83c3c7ff8ffe0000

def z1327 : W := mkw 0x72eff892443e2208 0xddcbbfe24910f888 0x4804f000003c0020 0x212013c00000f000

def z1328 : W := mkw 0x0fffffff77015000 0x203ffffffddc0540 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z1329 : W := mkw 0x0000000088c0c555 0x2000000002230315 0x050a00000043c3c0 0x5414280000010f0f

def z1330 : W := mkw 0x0001301204000000 0x000004c048100000 0xd051f01f87800026 0x834147c07e1e0000

def z1331 : W := mkw 0x4fffffff77182200 0x013ffffffddc6088 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z1332 : W := mkw 0x000130128ccc0640 0x800004c04a333019 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1333 : W := mkw 0x9000000088d1fdd5 0x72400000022347f7 0x070a00000043ffc0 0x5c1c280000010fff

def z1334 : W := mkw 0x07401103ffc4445f 0xb81d00440fff1111 0x10700003ff800003 0x8041c0000ffe0000

def z1335 : W := mkw 0x03c01103ffc4444f 0xf80f00440fff1111 0x10700003ff800003 0x8041c0000ffe0000

def z1336 : W := mkw 0x84100749aac1d551 0x2210401d26ab0755 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1337 : W := mkw 0x434971b7dfdc6ecf 0x990d25c6df7f71bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1338 : W := mkw 0xffbfeefc773bbb80 0x07feffbbf1dceeee 0xefbffffc7ffffffd 0xffbefffff1ffffff

def z1339 : W := mkw 0x7fffffff773e2200 0x5dfffffffddcf888 0xf8f5ffffffbc003f 0xa3e3d7fffffef000

def z1340 : W := mkw 0x063fffff77000000 0x0018fffffddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1341 : W := mkw 0x2415af7d332a8300 0x009056bdf4ccaa0c 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z1342 : W := mkw 0x2140110386eec343 0x888500440e1bbb0d 0x1d5e000387ffc3c2 0xf47578000e1fff0f

def z1343 : W := mkw 0xd03becf4003b3a80 0x0740efb3d000ecea 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1344 : W := mkw 0x84d0076dbbc1ddd5 0x6a13401db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1345 : W := mkw 0xefffffff7718ab80 0x07bffffffddc62ae 0xfbfdfffffffc3fff 0xefeff7fffffff0ff

def z1346 : W := mkw 0x020970b655142000 0x100825c2d9545080 0xd875f0ffffbc002f 0xa361d7c3fffef000

def z1347 : W := mkw 0x0f3feffd37000000 0x003cffbff4dc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1348 : W := mkw 0x800003098ac1ddd5 0x2200000c262b0777 0xb7db0f1f87c3ffd6 0xdedf6c3c7e1f0fff

def z1349 : W := mkw 0x634dfb9bc6fee34b 0x998d37ee6f1bfb8d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1350 : W := mkw 0x630d70b6dddc2ece 0x918c35c2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1351 : W := mkw 0x220dfabe552a8300 0x008837eaf954aa0c 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z1352 : W := mkw 0x0fffffff77224000 0x083ffffffddc8900 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z1353 : W := mkw 0xf23feefc113bbb8c 0x07c8ffbbf044eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1354 : W := mkw 0x8fffffff77000894 0x023ffffffddc0022 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1355 : W := mkw 0x00c055c3e8557400 0x780301570fa155d0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1356 : W := mkw 0xff3ffefe573bbb80 0x07fcfffbf95ceeee 0xffffffffffffffff 0xffffffffffffffff

def z1357 : W := mkw 0xf03feffda87bff80 0x27c0ffbff6a1effe 0xffeffffff87fffff 0x7fffbfffffe1ffff

def z1358 : W := mkw 0xf43feefc203bbb90 0x27d0ffbbf080eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1359 : W := mkw 0xf00becf4003bbb80 0x07c02fb3d000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1360 : W := mkw 0xc010066c88ddbfcc 0x93004019b22376ff 0xaf8f0ffc007fffdc 0x7ebe3c3ff001ffff

def z1361 : W := mkw 0x8010076daac1ddc1 0x2200401db6ab0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1362 : W := mkw 0x000045c1a8517400 0x2000011706a145d0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1363 : W := mkw 0xf03daa3c003bbb80 0x07c0f6a8f000eeee 0xef8fff1c007ffff4 0x7fbe3ffc7001ffff

def z1364 : W := mkw 0xf03feefc887fff80 0x7fc0ffbbf221fffe 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1365 : W := mkw 0x31c6dfcbea77f503 0x78c71b7f2fa9dfd4 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1366 : W := mkw 0x10c2cdc1a8737400 0x68430b3706a1cdd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1367 : W := mkw 0xb4f68f492223d111 0x6ed3da3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z1368 : W := mkw 0xf0bfeefc403bbb80 0x57c2ffbbf100eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1369 : W := mkw 0x6fffffff77080200 0x05bffffffddc2008 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1370 : W := mkw 0x0410076d3300c101 0x0010401db4cc0304 0xb4f30fffff83c01f 0x92d3cc3ffffe0f00

def z1371 : W := mkw 0x8410066c9bc19dd5 0x02104019b26f0677 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1372 : W := mkw 0x0fffffff77040002 0x883ffffffddc1000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1373 : W := mkw 0x0410076d33004011 0x2010401db4cc0100 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1374 : W := mkw 0x420970b6dddc6ecc 0xf90825c2db7771bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1375 : W := mkw 0xf03a44e4003bbb80 0x07c0e9139000eeee 0x0f0e00e0007fffc8 0x7c3c38038001ffff

def z1376 : W := mkw 0xb017eefc003bbb80 0x02c05fbbf000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1377 : W := mkw 0xf02fe89088fbffd5 0x27c0bfa24223efff 0x4f0ef000007fffe0 0x7d3c3bc00001ffff

def z1378 : W := mkw 0x000170b6dddc2ec4 0x900005c2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1379 : W := mkw 0x0000054120000000 0x0000001504800000 0xb0e10fe3f800001b 0x02c3843f8fe00000

def z1380 : W := mkw 0x234dfbbf5722c103 0x088d37eefd5c8b04 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z1381 : W := mkw 0xf20970b6553bbb80 0x07c825c2d954eeee 0xdf7ff0ffffffffef 0xff7dffc3ffffffff

def z1382 : W := mkw 0x061847ed73000000 0x0018611fb5cc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1383 : W := mkw 0x0fc01103ff444400 0x783f00440ffd1110 0x10700003ff800003 0x8041c0000ffe0000

def z1384 : W := mkw 0x8410022c13008980 0x02104008b04c0226 0x0110001c078003c4 0x84044000701e000f

def z1385 : W := mkw 0xc000000088dcafdd 0x93000000022372bf 0x0b0c0000007c3fc0 0x6c2c30000001f0ff

def z1386 : W := mkw 0x400130128cdc2ecc 0x910004c04a3370bb 0x4b0cf000007c3fe0 0x6d2c33c00001f0ff

def z1387 : W := mkw 0x522b70b6dddc2ecc 0x9548adc2db7770bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1388 : W := mkw 0xbfffffff77239980 0x06fffffffddc8e66 0xf7fbffffffc3ffff 0xdfdfefffffff0fff

def z1389 : W := mkw 0x40017092ccdc2ecc 0x910005c24b3370bb 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1390 : W := mkw 0x0002ccc000000000 0x00000b3300000000 0xe081ffe000000038 0x038207ff80000000

def z1391 : W := mkw 0x303feefc003bb300 0x00c0ffbbf000eecc 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1392 : W := mkw 0xd01beefc003bbb80 0x03406fbbf000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1393 : W := mkw 0x0fffffff7700c101 0x003ffffffddc0304 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z1394 : W := mkw 0x0fffffff77004011 0x203ffffffddc0100 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1395 : W := mkw 0xffffffff773bfb83 0x0ffffffffddcefee 0xffffffffffffffff 0xffffffffffffffff

def z1396 : W := mkw 0x020970b6dddc2640 0x900825c2db777099 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1397 : W := mkw 0x0df6dfef73000000 0x0037db7fbdcc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1398 : W := mkw 0x00c2ddc3e8766400 0x18030b770fa1d990 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1399 : W := mkw 0x14c2ddc3fbf77455 0x78530b770fefddd1 0xfeffffe3fffffc3b 0xfbfbffff8ffffff0

def z1400 : W := mkw 0x8000000088c08dd5 0x0200000002230237 0x0308000000403fc0 0x4c0c2000000100ff

def z1401 : W := mkw 0x02017092dddc264c 0x900805c24b777099 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1402 : W := mkw 0x2145bb1bceeec743 0x988516ec6f3bbb1d 0xfdffff1fffffc3f7 0xf7f7fffc7fffff0f

def z1403 : W := mkw 0x0400054133000000 0x0010001504cc0000 0xb0f10fe3ff80001b 0x82c3c43f8ffe0000

def z1404 : W := mkw 0x00005082c8d42440 0x100001420b235091 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1405 : W := mkw 0xa03feefc002b9b80 0x0280ffbbf000ae6e 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1406 : W := mkw 0x01401103cec44443 0x980500440f3b1111 0x10700003ff800003 0x8041c0000ffe0000

def z1407 : W := mkw 0x0fffffff77004003 0x083ffffffddc0100 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1408 : W := mkw 0x42097092551c2208 0x910825c249547088 0x5874f003ffbc0023 0xa161d3c00ffef000

def z1409 : W := mkw 0xa514076dbbc1ddd7 0x2294501db6ef0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1410 : W := mkw 0x00c01103e8c44443 0xf80300440fa31111 0x10600003f8000003 0x004180000fe00000

def z1411 : W := mkw 0x0e80000071000000 0x003a000001c40000 0x0020000078000001 0x0000800001e00000

def z1412 : W := mkw 0x80000541a8c1ddd5 0x2200001506a30777 0xb7eb0fe3f843ffdb 0x5edfac3f8fe10fff

def z1413 : W := mkw 0x8410076d33008980 0x0210401db4cc0226 0xb1f10fffff8003df 0x86c7c43ffffe000f

def z1414 : W := mkw 0xf4ffffff733bbb80 0x07d3fffffdcceeee 0xffffffffffffffff 0xffffffffffffffff

def z1415 : W := mkw 0x31c7bb1b86eec343 0xc8c71eec6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1416 : W := mkw 0x0bc970b655000000 0x002f25c2d9540000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1417 : W := mkw 0xff3feffd373bbb80 0x07fcffbff4dceeee 0xffffffffffffffff 0xffffffffffffffff

def z1418 : W := mkw 0xe23d72be55088b80 0x0788f5caf954222e 0xd171f0ffff8003ef 0x8745c7c3fffe000f

def z1419 : W := mkw 0x020970b655000880 0x000825c2d9540022 0xd379f0ffffc03fef 0xcf4de7c3ffff00ff

def z1420 : W := mkw 0x0feffdd377000000 0x003fbff74ddc0000 0xf0f1ffe3ff80003b 0x83c3c7ff8ffe0000

def z1421 : W := mkw 0x06c01103ffc4445d 0xf81b00440fff1111 0x10700003ff800003 0x8041c0000ffe0000

def z1422 : W := mkw 0xe53d223c17888bd7 0x8794f488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z1423 : W := mkw 0x5002ccc088ff3ecc 0x91400b330223fcfb 0xef8fffe0007ffff8 0x7fbe3fff8001ffff

def z1424 : W := mkw 0xffffffff773fbb80 0x5ffffffffddcfeee 0xffffffffffffffff 0xffffffffffffffff

def z1425 : W := mkw 0xf23feefc403bbb88 0x17c8ffbbf100eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1426 : W := mkw 0x420840a451102880 0x01082102914440a2 0x022000e078003c09 0x0808800381e000f0

def z1427 : W := mkw 0x8410066cb9c19dd4 0x22104019b2e70677 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1428 : W := mkw 0x19e6ddc3e8777400 0x78679b770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1429 : W := mkw 0x01c0110366000000 0x000700440d980000 0x10700003ff800003 0x8041c0000ffe0000

def z1430 : W := mkw 0x0fcdfbbf77000000 0x003f37eefddc0000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1431 : W := mkw 0xf0ffeefc003bbb80 0x4fc3ffbbf000eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1432 : W := mkw 0x1fffffff77373000 0x587ffffffddcdcc0 0xfefffffffffffc3f 0xfbfbfffffffffff0

def z1433 : W := mkw 0xfb3feefc043bbb80 0x07ecffbbf010eeee 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1434 : W := mkw 0x420840a4d9dc2ecc 0x91082102936770bb 0x0b2c00e0787c3fc9 0x6c2cb00381e1f0ff

def z1435 : W := mkw 0x8fffffff77011880 0x023ffffffddc0462 0xf2f1ffffff803c3f 0x8bcbc7fffffe00f0

def z1436 : W := mkw 0x1000000088f77cc4 0x784000000223ddf3 0x0f0e0000007fffc0 0x7c3c38000001ffff

def z1437 : W := mkw 0x003feefc11000000 0x0000ffbbf0440000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1438 : W := mkw 0xd43a47edbbd1fdd5 0x2750e91fb6ef47f7 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1439 : W := mkw 0x028b74f675000000 0x000a2dd3d9d40000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1440 : W := mkw 0x10c2ddc360235000 0x68430b770d808d40 0xf4e3ffe3f803c03b 0x13d38fff8fe00f00

def z1441 : W := mkw 0x4000002499dc2ecc 0x91000000926770bb 0x9b7d00fffffc3fcf 0xee6df403fffff0ff

def z1442 : W := mkw 0xc00960b488d9ffd5 0x23002582d22367ff 0xcf0ff0fc007fffec 0x7f3c3fc3f001ffff

def z1443 : W := mkw 0x2fffffff77228100 0x00bffffffddc8a04 0xf4f3ffffff83c03f 0x93d3cffffffe0f00

def z1444 : W := mkw 0xbfffffff772b9300 0x06fffffffddcae4c 0xfdffffffffffc3ff 0xf7f7ffffffffff0f

def z1445 : W := mkw 0x0200102655000000 0x0008004099540000 0x907100ffff80000f 0x8241c403fffe0000

def z1446 : W := mkw 0x0410076dbbc00cc4 0x0010401db6ef0033 0xb3f90fffffc03fdf 0xcecfe43fffff00ff

def z1447 : W := mkw 0x4000000000880acc 0x810000000002202b 0x01000000000003c0 0x040400000000000f

def z1448 : W := mkw 0x420800241100088c 0x0108200090440022 0x0000000000000000 0x0000000000000000

def z1449 : W := mkw 0x0410032d33000000 0x0010400cb4cc0000 0x1070001fff800007 0x8041c0007ffe0000

def z1450 : W := mkw 0x0ffd377f77000000 0x003ff4ddfddc0000 0xb0f10fffff80001f 0x82c3c43ffffe0000

def z1451 : W := mkw 0x8010076d9bc1ddc5 0x0200401db66f0777 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1452 : W := mkw 0x1aeaddc3e8777400 0x786bab770fa1ddd0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1453 : W := mkw 0x2001331b86eec343 0x888004cc6e1bbb0d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1454 : W := mkw 0x8410076d33011880 0x0210401db4cc0462 0xb2f10fffff803c1f 0x8acbc43ffffe00f0

def z1455 : W := mkw 0x0145fb9b46000000 0x000517ee6d180000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1456 : W := mkw 0x1002cce400333880 0x00400b339000cce2 0xef8ffffc007ffffc 0x7fbe3ffff001ffff

def z1457 : W := mkw 0x634dfbbf573aab80 0x018d37eefd5ceaae 0xffffffffffffffff 0xffffffffffffffff

def z1458 : W := mkw 0x1fc29d4377235000 0x687f0a750ddc8d40 0x34f20f03ff83c013 0x90d3c83c0ffe0f00

def z1459 : W := mkw 0x0beffdf775000000 0x002fbff7ddd40000 0xf0f1ffffff80003f 0x83c3c7fffffe0000

def z1460 : W := mkw 0x2144880000220002 0x0885122000008800 0x0000000000000000 0x0000000000000000

def z1461 : W := mkw 0x034971b757000000 0x000d25c6dd5c0000 0xd071f0ffff80002f 0x8341c7c3fffe0000

def z1462 : W := mkw 0x3026880000220000 0x04c09a2000008800 0x0000000000000000 0x0000000000000000

def z1463 : W := mkw 0x420970b655880acc 0x810825c2d956202b 0xd171f0ffff8003ef 0x8745c7c3fffe000f

def z1464 : W := mkw 0x634dfbbfd7feebc3 0x898d37eeff5ffbaf 0xffffffffffffffff 0xffffffffffffffff

def z1465 : W := mkw 0x000055c3e8517400 0x200001570fa145d0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1466 : W := mkw 0xa5548f492223d103 0x0a95523d24888f44 0x24820f000003c010 0x1092083c00000f00

def z1467 : W := mkw 0x634df892ccfe664f 0x998d37e24b33f999 0x4804f000003c0020 0x212013c00000f000

def z1468 : W := mkw 0x00409d43a0675000 0x080102750e819d40 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1469 : W := mkw 0xc61977dbeeddffdd 0xb31865df6fbb77ff 0x6f8eff00007ffff0 0x7dbe3bfc0001ffff

def z1470 : W := mkw 0xef7d333f17088b80 0x07bdf4ccfc5c222e 0x1150001f878003c6 0x844540007e1e000f

def z1471 : W := mkw 0xdefa55e7f9557c80 0x7f7be9579fe555f2 0x126000e3f8003c0b 0x084980038fe000f0

def z1472 : W := mkw 0x0041b913846e4200 0x080106e44e11b908 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1473 : W := mkw 0x234ccbadd3eec343 0x888d332eb74fbb0d 0x2dae0fe0787fc3d9 0x74b6b83f81e1ff0f

def z1474 : W := mkw 0x94d28f49aae7d555 0x7a534a3d26ab9f55 0x24820f000003c010 0x1092083c00000f00

def z1475 : W := mkw 0x000055c3e8553400 0x100001570fa154d0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1476 : W := mkw 0x042fe99133000000 0x0010bfa644cc0000 0x5070f003ff800023 0x8141c3c00ffe0000

def z1477 : W := mkw 0xb2369e4a55239100 0x06c8da7929548e44 0x34f20f03ff83c013 0x90d3c83c0ffe0f00

def z1478 : W := mkw 0xfffd333f773bbb80 0x07fff4ccfddceeee 0x1f7e001fffffffc7 0xfc7df8007fffffff

def z1479 : W := mkw 0xce3970b655182a80 0x0738e5c2d95460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1480 : W := mkw 0x8010076d31019980 0x0200401db4c40666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1481 : W := mkw 0x8450992791664894 0x0a1142649e459922 0xfccfff03807fc032 0x73f33ffc0e01ff00

def z1482 : W := mkw 0x703feefc88fa6655 0x25c0ffbbf223e999 0xe885fffc003c003c 0x23a217fff000f000

def z1483 : W := mkw 0x7beff892ccfe264c 0x95efbfe24b33f899 0x4804f000003c0020 0x212013c00000f000

def z1484 : W := mkw 0x9cb2076d33019980 0x0672c81db4cc0666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1485 : W := mkw 0x84113452a4cd1250 0xa21044d14a933449 0xd95df01f87fc03e6 0xe76577c07e1ff00f

def z1486 : W := mkw 0x528a44e479113c80 0x714a291391e444f2 0x022000e078003c09 0x0808800381e000f0

def z1487 : W := mkw 0x722ff892ccfe264c 0x95c8bfe24b33f899 0x4804f000003c0020 0x212013c00000f000

def z1488 : W := mkw 0x0001331b86c8c341 0x000004cc6e1b230d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1489 : W := mkw 0x2205aa18592a870c 0x108816a86164aa1c 0xedafff1c787fc3f5 0x77b6bffc71e1ff0f

def z1490 : W := mkw 0x702fe89088fa6655 0x25c0bfa24223e999 0x4804f000003c0020 0x212013c00000f000

def z1491 : W := mkw 0x8410076d33019994 0x0210401db4cc0666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1492 : W := mkw 0xef7d333f97cccbc3 0x8fbdf4ccfe5f332f 0x1150001f878003c6 0x844540007e1e000f

def z1493 : W := mkw 0x0410076d33019100 0x0010401db4cc0644 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1494 : W := mkw 0xb20970b655239100 0x06c825c2d9548e44 0xd473f0ffff83c02f 0x9351cfc3fffe0f00

def z1495 : W := mkw 0x6b2d70b655182a80 0x05acb5c2d95460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1496 : W := mkw 0x020970b655182200 0x000825c2d9546088 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1497 : W := mkw 0x742fe991333a2200 0x05d0bfa644cce888 0x5874f003ffbc0023 0xa161d3c00ffef000

def z1498 : W := mkw 0x04c01103fb444400 0x781300440fed1110 0x10700003ff800003 0x8041c0000ffe0000

def z1499 : W := mkw 0xc61844e479113c94 0x2318611391e444f2 0x022000e078003c09 0x0808800381e000f0

def z1500 : W := mkw 0xa5548f49aae7d557 0xaa95523d26ab9f55 0x24820f000003c010 0x1092083c00000f00

def z1501 : W := mkw 0x42084389c2d0e149 0x1108210e270b4385 0xb5db0f1f87c3c3d6 0xd6d76c3c7e1f0f0f

def z1502 : W := mkw 0x21c5bb1b662a8300 0x008716ec6d98aa0c 0xfdffff1fffffc3f7 0xf7f7fffc7fffff0f

def z1503 : W := mkw 0x8410076d33019991 0x0210401db4cc0666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1504 : W := mkw 0x2555bc76b5eec343 0x889556f1dad7bb0d 0x4d2ef0e0787fc3e9 0x7534bbc381e1ff0f

def z1505 : W := mkw 0x02c01103fd444400 0x780b00440ff51110 0x10700003ff800003 0x8041c0000ffe0000

def z1506 : W := mkw 0x420960b451182a80 0x01082582d14460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1507 : W := mkw 0xf2369e4a553bbb80 0x07c8da792954eeee 0x3ffe0f03ffffffd3 0xfcfff83c0fffffff

def z1508 : W := mkw 0x5aab70b655182a80 0x056aadc2d95460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1509 : W := mkw 0xb4368f49aae3d555 0x26d0da3d26ab8f55 0x24820f000003c010 0x1092083c00000f00

def z1510 : W := mkw 0x420970b655182a8c 0x010825c2d95460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1511 : W := mkw 0x52cbf892ccfe664c 0xf94b2fe24b33f999 0x4804f000003c0020 0x212013c00000f000

def z1512 : W := mkw 0x440961b522186a91 0x21102586d48861aa 0xcb0df0fc007c3fec 0x6f2c37c3f001f0ff

def z1513 : W := mkw 0x420970b655182a88 0x110825c2d95460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1514 : W := mkw 0x2e85aa18f1eec343 0x88ba16a863c7bb0d 0xedafff1c787fc3f5 0x77b6bffc71e1ff0f

def z1515 : W := mkw 0x11c2ddc366333000 0x00470b770d98ccc0 0xfeffffe3fffffc3b 0xfbfbffff8ffffff0

def z1516 : W := mkw 0xc619223c17888bcc 0x83186488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z1517 : W := mkw 0x4bc970b655182a80 0x012f25c2d95460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1518 : W := mkw 0xf43feefc313bbb80 0x07d0ffbbf0c4eeee 0xffffffffffffffff 0xffffffffffffffff

def z1519 : W := mkw 0x420970b655182a88 0x810825c2d95460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1520 : W := mkw 0x10824389c2d0e141 0x5042090e270b4385 0xb5db0f1f87c3c3d6 0xd6d76c3c7e1f0f0f

def z1521 : W := mkw 0x020970b655102880 0x000825c2d95440a2 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1522 : W := mkw 0x8410076d33019990 0x2210401db4cc0666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1523 : W := mkw 0xd03a44e411113880 0x0740e913904444e2 0x022000e078003c09 0x0808800381e000f0

def z1524 : W := mkw 0x0000032d13008980 0x0000000cb44c0226 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1525 : W := mkw 0x630d223c17888bc3 0x818c3488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z1526 : W := mkw 0x00000565b9415c80 0x2000001596e50572 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1527 : W := mkw 0x0410076d33011880 0x0010401db4cc0462 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1528 : W := mkw 0x3026882499e20cc4 0x04c09a2092678833 0x937900ffffc03fcf 0xce4de403ffff00ff

def z1529 : W := mkw 0x0040d983c0766000 0x080103660f01d980 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1530 : W := mkw 0x020970b655080a80 0x000825c2d954202a 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1531 : W := mkw 0x8410066c13019980 0x02104019b04c0666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1532 : W := mkw 0x0001331b86cc8340 0x800004cc6e1b320d 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1533 : W := mkw 0x06001103ffc4044c 0x901800440fff1011 0x10700003ff800003 0x8041c0000ffe0000

def z1534 : W := mkw 0x634df892443e2202 0x898d37e24910f888 0x4804f000003c0020 0x212013c00000f000

def z1535 : W := mkw 0x0001303615080a80 0x000004c0d854202a 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1536 : W := mkw 0xc619223c17888bd5 0x03186488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z1537 : W := mkw 0x8dd0076d33019980 0x0237401db4cc0666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1538 : W := mkw 0xbdf68f49aae7954c 0x96f7da3d26ab9e55 0x24820f000003c010 0x1092083c00000f00

def z1539 : W := mkw 0x1002ccc000333000 0x00400b330000ccc0 0xfeefffe3f87ffc3b 0x7bfbbfff8fe1fff0

def z1540 : W := mkw 0xf23feefc513bbb80 0x07c8ffbbf144eeee 0xffffffffffffffff 0xffffffffffffffff

def z1541 : W := mkw 0xad34076d33019980 0x06b4d01db4cc0666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1542 : W := mkw 0xbdf68f49aae3d555 0x26f7da3d26ab8f55 0x24820f000003c010 0x1092083c00000f00

def z1543 : W := mkw 0xa145bb1b0e2f1e96 0xaa8516ec6c38bc7a 0xfad5ff1f87bc3c36 0xabeb57fc7e1ef0f0

def z1544 : W := mkw 0xef3d223c9f4ccf80 0x7fbcf488f27d333e 0x0110001c078003c4 0x84044000701e000f

def z1545 : W := mkw 0x0000056531011880 0x0000001594c40462 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1546 : W := mkw 0x52cbf892443e2200 0x594b2fe24910f888 0x4804f000003c0020 0x212013c00000f000

def z1547 : W := mkw 0x0000074922019100 0x0000001d24880644 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1548 : W := mkw 0x7000000088fa6655 0x25c000000223e999 0x08040000003c0000 0x202010000000f000

def z1549 : W := mkw 0x0001303695cc0ac0 0x800004c0da57302b 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1550 : W := mkw 0x06001103ffc04455 0x201800440fff0111 0x10700003ff800003 0x8041c0000ffe0000

def z1551 : W := mkw 0x0000032d93c0c9c1 0x0000000cb64f0327 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1552 : W := mkw 0x1202ccc015b3304c 0x80480b330056ccc1 0xee9fffe007fffc38 0xfbba7fff801ffff0

def z1553 : W := mkw 0xc61977ff771df319 0xb31865dffddc77cc 0xfcf7ffffffbfc03f 0xb3f3dffffffeff00

def z1554 : W := mkw 0x2005aa18002a8300 0x008016a86000aa0c 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1555 : W := mkw 0x8410076d3301d981 0x0210401db4cc0766 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1556 : W := mkw 0x8410076d3301d980 0x2210401db4cc0766 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1557 : W := mkw 0x31c777dbeeddf743 0xf8c71ddf6fbb77dd 0x137000ffff803fcf 0x8c4dc003fffe00ff

def z1558 : W := mkw 0x000050a651102880 0x00000142994440a2 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1559 : W := mkw 0x0410076d33008980 0x0010401db4cc0226 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1560 : W := mkw 0x2104528aca54a503 0x1084114a2b295294 0xda6df0e3f87c3c2b 0x6b69b7c38fe1f0f0

def z1561 : W := mkw 0x10833452a4cd1240 0xe0420cd14a933449 0xd95df01f87fc03e6 0xe76577c07e1ff00f

def z1562 : W := mkw 0x7410076d333a2200 0x05d0401db4cce888 0xb8f50fffffbc001f 0xa2e3d43ffffef000

def z1563 : W := mkw 0x424899279166488c 0x090922649e459922 0xfccfff03807fc032 0x73f33ffc0e01ff00

def z1564 : W := mkw 0x400970b651182a80 0x010025c2d94460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1565 : W := mkw 0x8210166e44059988 0x92084059b9101666 0xa78b0ffc0043ffdc 0x5e9e2c3ff0010fff

def z1566 : W := mkw 0x0001709244182200 0x000005c249106088 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1567 : W := mkw 0x400970b615182a80 0x010025c2d85460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1568 : W := mkw 0xb0368e4888e7954c 0x96c0da3922239e55 0x24820f000003c010 0x1092083c00000f00

def z1569 : W := mkw 0x14d2daaedb777400 0x78534b6abb6dddd0 0x4e1ef01c07fffc24 0xf9387bc0701ffff0

def z1570 : W := mkw 0xce38076d33019980 0x0738e01db4cc0666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1571 : W := mkw 0xfffa55e7773bbb80 0x07ffe9579ddceeee 0x1f7e00e3ffffffcb 0xfc7df8038fffffff

def z1572 : W := mkw 0xdeba44e4f1d578c3 0x8f7ae91393c755e3 0x022000e078003c09 0x0808800381e000f0

def z1573 : W := mkw 0x8410528aca54a511 0x1210414a2b295294 0xda6df0e3f87c3c2b 0x6b69b7c38fe1f0f0

def z1574 : W := mkw 0x02369e4a55000000 0x0008da7929540000 0x30f00f03ff800013 0x80c3c03c0ffe0000

def z1575 : W := mkw 0x400970b644182a80 0x010025c2d91060aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1576 : W := mkw 0x420970b6551c2a80 0x810825c2d95470aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1577 : W := mkw 0x1402ccc013b33055 0x00500b33004eccc1 0xee9fffe007fffc38 0xfbba7fff801ffff0

def z1578 : W := mkw 0x31c7f892ccfe6643 0xf8c71fe24b33f999 0x4804f000003c0020 0x212013c00000f000

def z1579 : W := mkw 0x461977dbeedc2ecc 0x911865df6fbb70bb 0x6b8cff00007c3ff0 0x6dae33fc0001f0ff

def z1580 : W := mkw 0xf23feefc153bbb80 0x07c8ffbbf054eeee 0xffffffffffffffff 0xffffffffffffffff

def z1581 : W := mkw 0xf42fe991333bbb80 0x07d0bfa644cceeee 0x5f7ef003ffffffe3 0xfd7dfbc00fffffff

def z1582 : W := mkw 0x50c2ddc360ab5acc 0xe9430b770d82ad6b 0xf5e3ffe3f803c3fb 0x17d78fff8fe00f0f

def z1583 : W := mkw 0xc20970b6551df319 0xb30825c2d95477cc 0xdc77f0ffffbfc02f 0xb371dfc3fffeff00

def z1584 : W := mkw 0x4dc961b5aadc2ecc 0x91372586d6ab70bb 0xcb0df0fc007c3fec 0x6f2c37c3f001f0ff

def z1585 : W := mkw 0x8410066c31019980 0x02104019b0c40666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1586 : W := mkw 0x949244e479113c80 0x7252491391e444f2 0x022000e078003c09 0x0808800381e000f0

def z1587 : W := mkw 0x000050a6d9542c80 0x100001429b6550b2 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1588 : W := mkw 0x90c2ddc360b6a9d5 0x5a430b770d82daa7 0xf9e5ffe3f83c03fb 0x27e797ff8fe0f00f

def z1589 : W := mkw 0x03401103d7c44043 0x880d00440f5f1101 0x10700003ff800003 0x8041c0000ffe0000

def z1590 : W := mkw 0xe03d223c11088b80 0x0780f488f044222e 0x0110001c078003c4 0x84044000701e000f

def z1591 : W := mkw 0x31c68f49aae7d543 0xf8c71a3d26ab9f55 0x24820f000003c010 0x1092083c00000f00

def z1592 : W := mkw 0x8010076d13019980 0x0200401db44c0666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1593 : W := mkw 0x1f02ccc09f777400 0x787c0b33027dddd0 0xee9fffe007fffc38 0xfbba7fff801ffff0

def z1594 : W := mkw 0xb03feefc88e7954c 0x96c0ffbbf2239e55 0xe483fffc0003c03c 0x13920ffff0000f00

def z1595 : W := mkw 0xdefa55e771113880 0x077be9579dc444e2 0x126000e3f8003c0b 0x084980038fe000f0

def z1596 : W := mkw 0xc61844e479113c8c 0x1318611391e444f2 0x022000e078003c09 0x0808800381e000f0

def z1597 : W := mkw 0x00409b0b8266c100 0x0801026c2e099b04 0xfddfff1f87ffc3f6 0xf7f77ffc7e1fff0f

def z1598 : W := mkw 0xfebfeefc713bbb80 0x07faffbbf1c4eeee 0xffffffffffffffff 0xffffffffffffffff

def z1599 : W := mkw 0x6145bb1b0e32ed8f 0x198516ec6c38cbb6 0xf6d3ff1f8783fc36 0x9bdb4ffc7e1e0ff0

def z1600 : W := mkw 0x420970b6551c2a80 0x110825c2d95470aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1601 : W := mkw 0x05401103b7c44043 0x881500440edf1101 0x10700003ff800003 0x8041c0000ffe0000

def z1602 : W := mkw 0xff3feefc173bbb80 0x07fcffbbf05ceeee 0xffffffffffffffff 0xffffffffffffffff

def z1603 : W := mkw 0xa515223c17888bc3 0x82945488f05e222f 0x0110001c078003c4 0x84044000701e000f

def z1604 : W := mkw 0x8010076d22019980 0x0200401db4880666 0xb7fb0fffffc3ffdf 0xdedfec3fffff0fff

def z1605 : W := mkw 0x420960b415182a80 0x01082582d05460aa 0xdb7df0fffffc3fef 0xef6df7c3fffff0ff

def z1606 : W := mkw 0x2405aa18392a8714 0x209016a860e4aa1c 0xedafff1c787fc3f5 0x77b6bffc71e1ff0f

def z1607 : W := mkw 0xb000000088e7954c 0x96c0000002239e55 0x040200000003c000 0x1010080000000f00

def z1608 : W := mkw 0xf43feefc133bbb80 0x07d0ffbbf04ceeee 0xffffffffffffffff 0xffffffffffffffff

def z1609 : W := mkw 0x94d28f492223d100 0x6a534a3d24888f44 0x24820f000003c010 0x1092083c00000f00

def z1610 : W := mkw 0x12cbad75bd777400 0x784b2eb5d6f5ddd0 0x2e9e0f1c07fffc14 0xf8ba783c701ffff0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[],[(0,[z0,z1,z2,z3,z4,z5]),(0,[z6,z7,z2,z3,z4,z5]),(0,[z8,z9,z0,z2,z3,z10])],[(0,[z7,z11,z2,z3,z12,z5]),(0,[z7,z2,z13,z3,z4,z14]),(0,[z7,z2,z15,z3,z16,z4]),(0,[z17,z2,z3,z4,z18,z5]),(0,[z19,z7,z2,z3,z4,z5]),(0,[z0,z2,z3,z20,z4,z5]),(0,[z21,z7,z2,z3,z4,z5])],[(0,[z0,z7,z2,z3,z4,z22])],[(0,[z0,z2,z3,z4,z23,z5]),(0,[z24,z25,z7,z2,z26,z4]),(0,[z7,z2,z27,z4,z5,z28]),(0,[z29,z0,z30,z7,z2,z5]),(0,[z0,z2,z3,z4,z31,z5]),(0,[z0,z7,z32,z3,z4,z5])],[],[(0,[z17,z7,z2,z3,z4,z33]),(0,[z0,z7,z2,z34,z4,z5]),(0,[z35,z36,z2,z3,z4,z5]),(0,[z7,z2,z3,z37,z5,z28]),(0,[z38,z17,z7,z2,z3,z4])],[(0,[z38,z39,z7,z2,z3,z4]),(0,[z7,z2,z3,z4,z40,z5]),(0,[z7,z2,z3,z4,z41,z5]),(0,[z42,z0,z7,z2,z3,z4])],[(0,[z43,z44,z2,z3,z4,z28]),(0,[z0,z7,z45,z3,z4,z5])],[(0,[z7,z2,z3,z46,z4,z5]),(0,[z0,z47,z48,z3,z4,z5])],[(0,[z0,z7,z2,z3,z12,z5]),(0,[z7,z2,z3,z4,z5,z49]),(0,[z0,z7,z2,z3,z4,z50])],[(0,[z7,z2,z3,z4,z51,z5]),(0,[z52,z7,z53,z3,z4,z5]),(0,[z7,z54,z55,z3,z4,z5]),(0,[z0,z7,z56,z3,z4,z57]),(0,[z58,z0,z2,z3,z4,z5])],[(0,[z0,z7,z2,z3,z59,z4]),(0,[z38,z0,z7,z3,z4,z60]),(0,[z61,z0,z62,z63,z4,z5])],[(0,[z2,z3,z4,z64,z5,z28]),(0,[z65,z0,z7,z2,z26,z66])],[(0,[z0,z7,z2,z26,z3,z67])],[(0,[z68,z7,z2,z3,z4,z69]),(0,[z7,z2,z70,z3,z4,z5])],[(0,[z7,z2,z3,z71,z12,z5])],[(0,[z72,z7,z3,z4,z5,z28]),(0,[z73,z7,z2,z3,z4,z5]),(0,[z65,z0,z7,z2,z74,z5]),(0,[z75,z0,z7,z2,z3,z4])],[(0,[z0,z7,z2,z3,z4,z76]),(0,[z24,z7,z2,z3,z4,z77]),(0,[z7,z78,z3,z4,z5,z79]),(0,[z7,z2,z3,z4,z80,z28]),(0,[z0,z81,z2,z3,z4,z5]),(0,[z82,z0,z7,z2,z3,z4])],[(0,[z24,z7,z2,z83,z4,z5]),(0,[z84,z17,z2,z3,z4,z5])],[(0,[z7,z11,z2,z55,z4,z5]),(0,[z85,z7,z2,z3,z12,z28]),(0,[z7,z2,z3,z4,z5,z86])],[(0,[z87,z7,z2,z55,z4,z5]),(0,[z0,z7,z88,z3,z4,z5])],[(0,[z7,z48,z2,z3,z4,z28])],[(0,[z89,z7,z2,z90,z4,z5]),(0,[z91,z7,z13,z3,z92,z5]),(0,[z93,z7,z2,z3,z12,z5])],[(0,[z24,z7,z2,z15,z3,z4]),(0,[z52,z94,z2,z3,z95,z5]),(0,[z7,z2,z96,z3,z4,z5]),(0,[z0,z7,z97,z4,z98,z5]),(0,[z65,z99,z0,z7,z100,z5])],[(0,[z52,z7,z2,z3,z4,z101]),(0,[z43,z2,z3,z95,z4,z28]),(0,[z61,z2,z102,z63,z4,z5])],[(0,[z0,z103,z2,z3,z4,z5]),(1,[z7,z2,z12,z104,z5]),(0,[z7,z2,z105,z106,z4,z5]),(0,[z7,z2,z107,z15,z3,z4])],[(0,[z108,z7,z2,z4,z104,z28]),(0,[z109,z0,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z110,z5]),(0,[z111,z0,z7,z2,z3,z4])],[(0,[z112,z7,z2,z3,z4,z5]),(0,[z113,z7,z2,z13,z4,z5]),(0,[z17,z7,z3,z62,z4,z5])],[(0,[z91,z7,z2,z3,z12,z5]),(0,[z0,z7,z53,z3,z4,z5])],[(0,[z7,z2,z90,z114,z4,z5]),(0,[z7,z13,z3,z4,z115,z5])]],
   [[(0,[z116,z117,z7,z2,z3,z4])],[(1,[z0,z7,z3,z4,z118])],[(0,[z7,z2,z3,z12,z119,z5])],[(0,[z7,z2,z3,z120,z4,z5])],[(0,[z24,z7,z2,z3,z121,z5]),(0,[z0,z7,z2,z3,z122,z5]),(0,[z123,z7,z2,z3,z4,z5]),(0,[z0,z124,z2,z3,z4,z5]),(0,[z125,z126,z2,z3,z4,z5])],[(0,[z127,z7,z2,z3,z128,z5]),(0,[z129,z0,z2,z3,z130,z5])],[(0,[z44,z2,z3,z131,z5,z28]),(0,[z132,z0,z7,z2,z4,z80]),(0,[z133,z117,z7,z134,z4,z5])],[(0,[z0,z7,z2,z135,z4,z5]),(0,[z7,z2,z13,z4,z136,z5]),(0,[z0,z7,z2,z3,z4,z137]),(0,[z7,z2,z55,z12,z5,z28]),(0,[z7,z2,z138,z3,z4,z5]),(0,[z139,z116,z7,z2,z3,z4])],[(0,[z0,z7,z140,z3,z4,z5]),(0,[z0,z141,z3,z4,z142,z5])],[(0,[z108,z52,z7,z2,z3,z66]),(0,[z7,z143,z3,z4,z5,z28]),(0,[z144,z7,z2,z26,z4,z145])],[(0,[z7,z2,z3,z4,z146,z5]),(0,[z7,z2,z3,z147,z4,z28]),(0,[z17,z2,z3,z4,z148,z5]),(0,[z17,z7,z149,z3,z4,z5])],[(0,[z7,z54,z3,z4,z150,z5]),(0,[z7,z2,z55,z3,z12,z5]),(0,[z2,z3,z4,z151,z5,z28]),(0,[z152,z0,z141,z3,z4,z5]),(0,[z7,z2,z3,z4,z153,z5])],[(0,[z0,z7,z2,z3,z4,z101]),(0,[z7,z2,z154,z4,z5,z28]),(0,[z0,z7,z2,z155,z4,z5]),(0,[z8,z132,z0,z2,z10,z5]),(0,[z7,z2,z3,z4,z5,z156]),(0,[z157,z7,z2,z3,z4,z5])],[(0,[z44,z2,z3,z4,z5,z28]),(0,[z7,z2,z55,z4,z5,z5]),(0,[z0,z7,z3,z4,z158,z5]),(0,[z159,z7,z2,z3,z4,z5])],[(0,[z108,z7,z160,z3,z4,z28]),(0,[z0,z7,z161,z3,z162,z5]),(0,[z7,z2,z163,z3,z4,z5]),(0,[z0,z7,z2,z67,z164,z5])],[(0,[z165,z7,z2,z3,z166,z5]),(0,[z7,z2,z3,z167,z4,z5]),(0,[z0,z7,z2,z3,z4,z168])],[(0,[z2,z3,z130,z16,z4,z5]),(1,[z108,z7,z2,z55,z4]),(0,[z91,z7,z2,z55,z4,z5]),(0,[z169,z7,z2,z3,z4,z5]),(0,[z38,z0,z2,z3,z4,z170]),(0,[z0,z7,z2,z3,z171,z5]),(1,[z91,z172,z0,z3,z5]),(0,[z0,z7,z2,z4,z50,z173]),(0,[z93,z7,z2,z3,z4,z174]),(0,[z0,z175,z7,z3,z4,z5])],[(0,[z7,z56,z2,z3,z4,z176]),(0,[z0,z7,z177,z2,z4,z5])],[(0,[z52,z42,z7,z2,z3,z4]),(0,[z35,z7,z56,z2,z3,z4]),(0,[z65,z99,z0,z7,z3,z5]),(0,[z178,z179,z7,z2,z4,z164])],[],[(0,[z7,z56,z180,z3,z4,z28]),(0,[z179,z7,z2,z4,z164,z28]),(0,[z181,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z182,z5])],[(0,[z24,z7,z2,z183,z4,z5]),(0,[z125,z7,z2,z3,z4,z5]),(0,[z184,z7,z2,z3,z4,z5]),(0,[z0,z7,z3,z4,z185,z5])],[(0,[z186,z7,z2,z3,z12,z5]),(0,[z24,z9,z7,z2,z3,z4]),(0,[z7,z2,z187,z16,z4,z5]),(0,[z188,z44,z2,z3,z4,z28]),(0,[z0,z7,z2,z3,z66,z189])],[(0,[z24,z7,z2,z26,z4,z176]),(0,[z17,z7,z2,z3,z12,z28]),(0,[z7,z2,z3,z190,z4,z5]),(0,[z125,z7,z2,z3,z66,z5])],[(0,[z191,z17,z141,z3,z4,z5]),(0,[z192,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z193,z28]),(0,[z7,z2,z194,z195,z4,z5]),(0,[z191,z39,z141,z3,z4,z5])],[(0,[z24,z7,z2,z114,z4,z5]),(0,[z0,z196,z2,z3,z66,z4])],[(0,[z9,z7,z2,z3,z4,z28]),(0,[z17,z7,z2,z3,z4,z80]),(0,[z7,z2,z3,z4,z197,z5])],[(0,[z24,z7,z2,z198,z4,z5]),(0,[z199,z7,z2,z3,z12,z5])],[(0,[z200,z0,z7,z2,z3,z4]),(0,[z7,z2,z3,z4,z201,z5]),(0,[z7,z56,z2,z55,z4,z5]),(0,[z35,z7,z2,z4,z104,z5])],[(0,[z202,z17,z7,z2,z4,z5]),(0,[z0,z126,z2,z3,z66,z4])],[(0,[z7,z203,z204,z3,z4,z5]),(0,[z133,z7,z134,z16,z4,z5]),(0,[z202,z39,z7,z2,z4,z5])]],
   [[(0,[z7,z2,z16,z4,z205,z5]),(0,[z7,z54,z3,z12,z5,z28])],[(0,[z206,z7,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z14,z64])],[(0,[z93,z7,z3,z4,z60,z174])],[(0,[z7,z2,z207,z3,z4,z5]),(0,[z208,z0,z7,z3,z4,z5])],[(0,[z24,z7,z2,z209,z106,z5]),(0,[z7,z2,z3,z210,z4,z5]),(0,[z17,z7,z211,z3,z4,z5]),(0,[z7,z2,z3,z212,z4,z5])],[],[(0,[z7,z2,z13,z3,z4,z213]),(0,[z7,z2,z55,z214,z4,z5]),(0,[z7,z2,z3,z215,z12,z5])],[(0,[z0,z7,z2,z55,z131,z5])],[(0,[z7,z2,z3,z216,z4,z5]),(0,[z217,z7,z2,z3,z4,z5]),(0,[z25,z0,z7,z218,z3,z4])],[(0,[z24,z7,z2,z4,z219,z5]),(0,[z220,z7,z221,z3,z4,z5]),(0,[z7,z2,z222,z83,z4,z5])],[(0,[z17,z7,z2,z3,z4,z223]),(0,[z0,z7,z224,z3,z4,z5]),(0,[z0,z7,z225,z226,z4,z5]),(0,[z227,z7,z2,z3,z4,z5])],[(0,[z7,z56,z2,z3,z4,z28]),(0,[z0,z7,z54,z3,z12,z5])],[(0,[z72,z7,z13,z3,z4,z5]),(0,[z0,z43,z2,z3,z4,z228])],[(0,[z229,z7,z2,z3,z4,z213]),(0,[z230,z7,z2,z3,z12,z5]),(0,[z7,z2,z3,z16,z4,z77]),(0,[z7,z3,z16,z4,z150,z5]),(0,[z35,z2,z3,z4,z148,z5])],[(0,[z231,z232,z7,z2,z3,z5]),(0,[z7,z2,z3,z4,z233,z5])],[(0,[z24,z7,z3,z4,z234,z5]),(0,[z202,z7,z2,z13,z4,z5]),(0,[z0,z7,z56,z2,z55,z4])],[(0,[z99,z7,z3,z16,z4,z5]),(0,[z0,z7,z2,z187,z4,z5]),(0,[z129,z7,z2,z3,z5,z28]),(0,[z2,z3,z4,z235,z5,z28]),(0,[z7,z2,z187,z4,z5,z28]),(0,[z7,z2,z3,z236,z4,z5]),(0,[z0,z7,z56,z3,z237,z4]),(0,[z2,z3,z4,z238,z64,z5])],[(0,[z7,z2,z55,z4,z5,z57]),(0,[z239,z7,z2,z3,z12,z5])],[(0,[z52,z7,z2,z3,z240,z5]),(0,[z42,z17,z7,z2,z3,z4]),(0,[z7,z2,z3,z241,z4,z5]),(0,[z7,z2,z242,z3,z4,z5]),(0,[z7,z2,z4,z243,z173,z5])],[(0,[z68,z7,z54,z3,z4,z5]),(0,[z7,z2,z13,z90,z4,z5]),(1,[z7,z3,z12,z150,z5]),(0,[z129,z0,z7,z97,z3,z5])],[(0,[z0,z7,z2,z3,z244,z5]),(0,[z52,z2,z3,z4,z235,z5]),(0,[z7,z2,z3,z12,z5,z245]),(0,[z108,z7,z3,z4,z150,z28]),(0,[z38,z0,z7,z160,z3,z4]),(0,[z246,z7,z2,z3,z128,z5])],[(0,[z7,z2,z3,z12,z5,z247]),(0,[z0,z7,z2,z4,z248,z5])],[(0,[z108,z7,z54,z3,z4,z28]),(0,[z0,z7,z2,z3,z249,z5]),(0,[z7,z2,z250,z3,z4,z5]),(0,[z0,z7,z218,z3,z66,z251])],[(0,[z24,z7,z2,z252,z4,z5]),(0,[z7,z2,z4,z253,z5,z79]),(0,[z8,z2,z3,z10,z5,z28]),(0,[z7,z2,z3,z4,z254,z5])],[(0,[z144,z7,z2,z3,z4,z5]),(0,[z7,z161,z3,z16,z255,z5]),(0,[z0,z3,z4,z115,z256,z5])],[(0,[z0,z7,z2,z257,z3,z5]),(0,[z52,z7,z2,z3,z4,z213]),(0,[z258,z0,z7,z2,z4,z5]),(0,[z133,z7,z134,z4,z5,z28]),(0,[z91,z172,z0,z7,z3,z5])],[(0,[z172,z2,z13,z3,z4,z5])],[(0,[z186,z7,z11,z3,z4,z5]),(0,[z7,z2,z3,z4,z259,z5])],[(0,[z24,z7,z2,z3,z131,z5])],[(0,[z82,z17,z7,z2,z3,z4])],[(0,[z178,z7,z2,z3,z4,z223])],[(0,[z0,z7,z2,z3,z260,z5]),(0,[z0,z2,z261,z3,z4,z5])]],
   [[(0,[z52,z7,z2,z3,z128,z5]),(0,[z262,z7,z2,z3,z4,z5])],[(0,[z0,z7,z56,z3,z4,z263]),(0,[z24,z7,z2,z3,z4,z264]),(0,[z24,z7,z225,z97,z4,z5]),(1,[z0,z2,z265,z4,z5])],[(0,[z108,z2,z3,z16,z4,z170]),(0,[z266,z7,z2,z3,z4,z80]),(0,[z7,z267,z2,z3,z4,z5])],[(0,[z42,z7,z2,z13,z3,z4]),(0,[z0,z7,z268,z3,z4,z5]),(0,[z25,z0,z7,z2,z83,z4])],[(0,[z269,z7,z2,z3,z4,z5]),(0,[z0,z2,z3,z67,z256,z5])],[(1,[z7,z2,z270,z4,z5]),(0,[z271,z7,z2,z3,z4,z5])],[(0,[z0,z272,z2,z3,z4,z263]),(0,[z273,z7,z2,z3,z4,z5]),(0,[z108,z7,z2,z3,z4,z79]),(0,[z7,z2,z3,z12,z164,z5]),(0,[z191,z0,z274,z3,z4,z5]),(0,[z65,z0,z2,z64,z100,z5])],[(0,[z275,z7,z2,z3,z276,z5]),(0,[z7,z2,z222,z3,z4,z5]),(0,[z277,z129,z7,z2,z3,z5])],[(0,[z278,z7,z3,z4,z150,z5]),(0,[z52,z7,z2,z3,z279,z5])],[(0,[z24,z7,z2,z3,z280,z4])],[(0,[z65,z8,z61,z0,z2,z5]),(0,[z0,z2,z3,z4,z281,z5]),(0,[z282,z7,z2,z3,z4,z5])],[(0,[z283,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z284]),(0,[z0,z7,z2,z3,z285,z5])],[(0,[z0,z7,z2,z3,z4,z213]),(0,[z286,z0,z7,z2,z3,z4]),(0,[z278,z7,z3,z4,z174,z5]),(0,[z7,z2,z3,z4,z5,z176]),(0,[z275,z7,z2,z4,z164,z5]),(0,[z17,z7,z287,z3,z4,z5])],[(0,[z7,z2,z3,z4,z288,z5]),(0,[z0,z2,z55,z4,z148,z5]),(0,[z17,z2,z3,z4,z64,z5]),(0,[z0,z2,z289,z265,z4,z5])],[(0,[z52,z7,z2,z3,z4,z290]),(0,[z43,z7,z2,z3,z12,z28]),(0,[z132,z9,z0,z7,z2,z4]),(0,[z291,z2,z3,z292,z4,z5])],[(0,[z7,z55,z4,z150,z5,z28]),(0,[z65,z0,z7,z2,z293,z5]),(0,[z294,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z295,z4,z5]),(0,[z133,z0,z7,z296,z134,z5])],[(0,[z24,z7,z2,z4,z297,z5]),(0,[z7,z225,z2,z3,z12,z5]),(0,[z7,z2,z3,z4,z5,z298]),(0,[z299,z0,z7,z3,z4,z5]),(0,[z300,z7,z2,z3,z4,z5]),(0,[z301,z0,z7,z3,z4,z5])],[(0,[z0,z7,z302,z3,z4,z5]),(0,[z7,z149,z3,z4,z5,z28])],[(0,[z52,z7,z56,z2,z3,z66]),(0,[z7,z2,z303,z3,z4,z5])],[(0,[z24,z7,z2,z3,z67,z5]),(0,[z17,z7,z2,z3,z66,z251]),(0,[z7,z2,z304,z3,z4,z5]),(0,[z7,z2,z3,z305,z4,z5]),(0,[z306,z7,z2,z3,z4,z5])],[(0,[z179,z52,z7,z2,z3,z66]),(0,[z7,z2,z3,z4,z307,z5]),(0,[z308,z0,z7,z2,z3,z5])],[(0,[z309,z2,z3,z310,z4,z5]),(0,[z7,z2,z3,z311,z312,z5]),(0,[z7,z2,z3,z296,z16,z5]),(0,[z126,z2,z3,z16,z4,z5]),(0,[z313,z0,z7,z2,z3,z4])],[(0,[z24,z25,z7,z2,z3,z128])],[(0,[z0,z7,z2,z314,z4,z5]),(0,[z8,z0,z3,z315,z10,z5])],[(0,[z7,z2,z3,z4,z5,z316]),(0,[z317,z7,z3,z4,z318,z5])],[(0,[z0,z7,z2,z90,z4,z5]),(0,[z7,z2,z13,z3,z296,z5]),(0,[z7,z2,z3,z319,z4,z5]),(0,[z7,z2,z3,z320,z4,z5])],[(0,[z321,z2,z3,z4,z322,z5]),(0,[z93,z0,z7,z2,z3,z12])],[(0,[z0,z7,z2,z3,z279,z5])],[(0,[z7,z2,z13,z55,z4,z5]),(0,[z2,z13,z3,z4,z18,z5]),(0,[z323,z7,z2,z3,z4,z5])],[(0,[z7,z2,z4,z324,z5,z28])],[(0,[z0,z2,z3,z4,z23,z263]),(0,[z108,z24,z7,z2,z26,z4]),(0,[z7,z2,z3,z4,z5,z325]),(0,[z7,z2,z26,z4,z326,z145]),(0,[z7,z327,z2,z3,z4,z5])],[(0,[z328,z7,z2,z3,z4,z5]),(0,[z7,z13,z3,z4,z315,z5]),(0,[z329,z7,z2,z55,z4,z5]),(0,[z7,z160,z3,z16,z4,z5]),(0,[z7,z2,z3,z131,z5,z28]),(0,[z330,z7,z2,z4,z164,z5])]],
   [[(0,[z331,z0,z7,z2,z3,z5]),(0,[z0,z7,z2,z3,z332,z5]),(0,[z52,z82,z7,z2,z3,z4])],[(0,[z0,z7,z2,z3,z4,z290]),(0,[z7,z2,z3,z4,z333,z5])],[(0,[z321,z7,z2,z3,z4,z69]),(0,[z0,z7,z2,z334,z4,z5]),(0,[z335,z0,z2,z3,z4,z5])],[(0,[z275,z7,z2,z3,z4,z336]),(0,[z24,z337,z2,z3,z4,z5]),(1,[z7,z2,z187,z4,z5]),(0,[z7,z3,z12,z4,z150,z5])],[(0,[z0,z44,z2,z3,z12,z5]),(0,[z0,z7,z3,z4,z80,z315])],[(0,[z9,z7,z2,z3,z16,z4]),(0,[z3,z4,z150,z148,z5,z28]),(0,[z0,z2,z4,z104,z148,z5]),(0,[z7,z2,z3,z338,z4,z5]),(0,[z72,z0,z289,z3,z4,z5]),(0,[z339,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z28]),(0,[z0,z7,z340,z2,z3,z4]),(0,[z7,z341,z56,z2,z3,z4])],[(0,[z232,z191,z0,z3,z4,z5]),(0,[z91,z82,z0,z7,z3,z92])],[(0,[z230,z342,z2,z3,z4,z5]),(0,[z0,z7,z2,z3,z4,z343]),(0,[z7,z2,z344,z13,z4,z5]),(0,[z0,z7,z2,z3,z345,z5])],[(0,[z24,z7,z2,z4,z346,z5]),(0,[z29,z0,z2,z289,z3,z5]),(1,[z8,z132,z0,z2,z5])],[(0,[z0,z347,z2,z3,z4,z5]),(0,[z24,z7,z2,z348,z4,z5]),(0,[z7,z56,z3,z4,z150,z28]),(0,[z7,z2,z3,z349,z4,z5])],[(0,[z24,z7,z2,z4,z164,z5]),(0,[z7,z2,z55,z4,z100,z5]),(0,[z350,z9,z0,z7,z3,z4]),(0,[z91,z0,z7,z3,z351,z5])],[(0,[z52,z7,z2,z3,z296,z5]),(0,[z93,z7,z3,z16,z4,z60]),(0,[z7,z56,z54,z3,z4,z28]),(0,[z7,z2,z3,z352,z5,z28]),(0,[z17,z7,z2,z3,z4,z14]),(0,[z7,z2,z3,z67,z326,z5])],[(0,[z353,z0,z7,z3,z4,z5]),(0,[z52,z7,z2,z344,z4,z5]),(0,[z7,z2,z4,z354,z5,z28]),(0,[z0,z7,z2,z265,z4,z5]),(0,[z355,z7,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z356,z5]),(0,[z0,z7,z2,z209,z357,z5])],[(0,[z7,z2,z358,z3,z4,z5]),(0,[z7,z2,z3,z4,z359,z5])],[(0,[z24,z7,z2,z360,z4,z5]),(0,[z291,z24,z2,z3,z4,z5]),(0,[z108,z44,z2,z3,z4,z28]),(0,[z126,z2,z3,z4,z5,z28]),(0,[z361,z7,z2,z3,z4,z5])],[(0,[z0,z7,z362,z3,z4,z5]),(0,[z7,z2,z3,z4,z363,z5]),(0,[z133,z291,z0,z7,z4,z5])],[(0,[z7,z364,z204,z3,z4,z5]),(0,[z65,z7,z2,z3,z276,z5]),(0,[z24,z7,z56,z2,z26,z4]),(0,[z229,z7,z2,z3,z4,z28]),(0,[z132,z0,z94,z7,z2,z5])],[(0,[z52,z7,z2,z3,z365,z5]),(0,[z7,z3,z4,z366,z5,z28]),(0,[z65,z84,z0,z2,z100,z5])],[(0,[z7,z2,z13,z194,z4,z5]),(0,[z329,z367,z2,z3,z4,z5]),(0,[z368,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z332,z5,z28]),(0,[z369,z0,z7,z2,z3,z4])],[(0,[z291,z0,z225,z2,z4,z5])],[(0,[z7,z2,z3,z370,z4,z5]),(0,[z29,z72,z0,z7,z3,z5]),(0,[z93,z7,z341,z2,z3,z4]),(0,[z0,z7,z3,z162,z92,z5])],[(0,[z7,z371,z204,z3,z4,z5]),(0,[z7,z362,z3,z4,z5,z28]),(0,[z0,z7,z3,z4,z372,z5])],[(0,[z0,z43,z2,z3,z4,z373])],[(0,[z0,z7,z2,z3,z4,z374]),(0,[z275,z7,z2,z3,z4,z5]),(0,[z7,z2,z55,z255,z4,z5]),(0,[z7,z2,z3,z12,z104,z5]),(0,[z7,z2,z3,z4,z243,z50]),(0,[z7,z161,z375,z3,z255,z5])],[(0,[z0,z376,z2,z3,z4,z5]),(0,[z7,z160,z3,z4,z5,z28])],[(0,[z17,z7,z2,z3,z4,z377]),(0,[z275,z7,z2,z3,z66,z5]),(0,[z7,z2,z3,z4,z5,z378]),(0,[z379,z7,z2,z3,z4,z5]),(0,[z7,z380,z2,z3,z4,z5])],[(0,[z7,z53,z3,z16,z4,z5]),(0,[z232,z0,z47,z7,z3,z5]),(0,[z7,z2,z3,z4,z381,z5]),(0,[z7,z2,z3,z4,z382,z5]),(0,[z7,z2,z3,z4,z383,z5])],[(0,[z7,z56,z2,z3,z4,z79]),(0,[z384,z7,z2,z3,z4,z5])],[(0,[z0,z7,z2,z4,z385,z5]),(0,[z230,z386,z2,z3,z4,z5]),(0,[z328,z7,z2,z3,z311,z5]),(0,[z129,z52,z7,z2,z3,z5]),(0,[z7,z2,z3,z102,z387,z5]),(0,[z0,z388,z2,z3,z4,z5]),(0,[z0,z389,z2,z3,z4,z5])],[(0,[z7,z2,z390,z3,z4,z5]),(0,[z391,z392,z2,z3,z4,z5]),(0,[z7,z2,z13,z4,z173,z5]),(0,[z393,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z3,z4,z394]),(0,[z220,z7,z54,z3,z4,z28]),(0,[z113,z395,z7,z2,z4,z5])],[(0,[z68,z396,z2,z3,z4,z5]),(0,[z52,z7,z2,z3,z397,z5]),(0,[z7,z2,z4,z173,z5,z28]),(0,[z7,z225,z398,z97,z4,z5])]],
   [[(0,[z133,z7,z13,z134,z4,z5]),(0,[z0,z7,z2,z344,z4,z5]),(0,[z7,z2,z3,z399,z4,z5])],[(0,[z262,z7,z2,z400,z3,z5]),(0,[z0,z2,z3,z4,z170,z401]),(0,[z113,z0,z7,z2,z4,z50])],[(0,[z7,z2,z13,z3,z4,z77]),(0,[z52,z7,z2,z3,z402,z5])],[(0,[z278,z7,z2,z3,z4,z263]),(0,[z278,z44,z2,z3,z4,z5]),(0,[z52,z7,z2,z3,z276,z5]),(0,[z7,z2,z13,z83,z4,z5])],[(0,[z52,z7,z2,z3,z403,z5]),(0,[z7,z404,z3,z4,z5,z176]),(0,[z52,z7,z2,z3,z215,z5]),(0,[z7,z2,z405,z3,z4,z5])],[(0,[z99,z7,z13,z3,z4,z5]),(0,[z52,z7,z2,z26,z4,z145]),(0,[z406,z7,z2,z3,z4,z5])],[(0,[z17,z7,z2,z3,z4,z407]),(0,[z35,z7,z2,z408,z4,z5]),(0,[z61,z72,z0,z3,z4,z5]),(0,[z0,z2,z3,z4,z409,z5]),(0,[z410,z7,z2,z3,z4,z5])],[(0,[z275,z7,z2,z3,z4,z411]),(0,[z52,z2,z3,z130,z4,z5]),(0,[z412,z7,z2,z3,z4,z5])],[(0,[z17,z7,z3,z4,z315,z5]),(0,[z8,z132,z0,z2,z3,z5]),(0,[z7,z2,z3,z4,z413,z5]),(0,[z0,z2,z83,z4,z18,z5])],[(0,[z8,z132,z0,z2,z4,z5]),(0,[z129,z291,z0,z2,z3,z5]),(0,[z125,z2,z3,z4,z18,z5])],[(0,[z7,z2,z414,z13,z4,z5]),(0,[z7,z2,z415,z3,z4,z5])],[(0,[z7,z2,z3,z121,z5,z28])],[(0,[z7,z2,z26,z3,z4,z176]),(1,[z7,z2,z90,z4,z5]),(0,[z416,z7,z2,z3,z4,z5])],[(0,[z7,z2,z55,z128,z4,z5]),(1,[z133,z291,z0,z4,z5])],[(0,[z0,z7,z404,z3,z4,z5]),(0,[z7,z2,z3,z16,z67,z5]),(0,[z7,z2,z3,z417,z4,z5])],[(0,[z7,z2,z270,z3,z4,z5]),(0,[z350,z52,z7,z3,z4,z5]),(0,[z7,z56,z3,z16,z4,z57]),(0,[z44,z3,z4,z150,z5,z28]),(0,[z44,z2,z55,z3,z4,z5]),(0,[z418,z7,z2,z3,z4,z5]),(0,[z113,z0,z7,z255,z4,z5])],[(0,[z7,z2,z83,z4,z419,z5])],[(0,[z420,z421,z2,z3,z4,z5]),(0,[z0,z7,z422,z3,z4,z5]),(0,[z423,z0,z7,z3,z4,z5]),(0,[z52,z7,z2,z4,z173,z5]),(0,[z43,z7,z2,z3,z4,z424]),(0,[z0,z2,z289,z4,z425,z5]),(0,[z426,z7,z2,z3,z4,z5]),(0,[z84,z317,z2,z3,z4,z5])],[(0,[z17,z7,z427,z3,z4,z5]),(0,[z0,z180,z3,z428,z4,z5]),(0,[z0,z7,z2,z106,z429,z5])],[(0,[z127,z7,z2,z3,z4,z79]),(0,[z7,z430,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z431,z28]),(0,[z172,z0,z2,z3,z4,z5]),(0,[z0,z7,z432,z3,z4,z5])],[(0,[z7,z2,z13,z3,z121,z5]),(0,[z433,z52,z7,z2,z3,z4]),(0,[z202,z0,z7,z4,z60,z5]),(0,[z434,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z435,z3,z4])],[(0,[z0,z7,z436,z3,z4,z5]),(0,[z52,z7,z2,z3,z4,z77]),(0,[z24,z7,z2,z437,z4,z5]),(0,[z52,z2,z3,z4,z438,z5]),(0,[z7,z53,z3,z4,z5,z28])],[(0,[z129,z24,z7,z2,z3,z5]),(0,[z24,z116,z7,z2,z3,z4]),(0,[z52,z7,z2,z83,z4,z5]),(0,[z7,z54,z55,z4,z5,z28])],[(0,[z108,z2,z13,z3,z4,z170]),(0,[z0,z7,z2,z3,z4,z439])],[(0,[z7,z2,z26,z55,z4,z5]),(0,[z433,z440,z7,z2,z3,z4]),(0,[z0,z7,z2,z26,z4,z145])],[(0,[z7,z2,z441,z3,z4,z5]),(0,[z61,z433,z0,z2,z63,z4]),(0,[z0,z7,z149,z26,z3,z4])],[(0,[z442,z0,z7,z2,z3,z5]),(0,[z202,z0,z7,z2,z400,z5]),(0,[z0,z2,z3,z130,z4,z5])],[(0,[z2,z3,z16,z4,z256,z5]),(0,[z38,z0,z7,z56,z3,z4])],[],[(0,[z24,z7,z2,z4,z104,z5]),(0,[z35,z43,z7,z2,z3,z4]),(0,[z443,z7,z2,z83,z4,z5])],[(0,[z47,z180,z13,z3,z4,z5])],[(0,[z52,z7,z2,z3,z4,z336]),(0,[z7,z2,z3,z66,z5,z79]),(0,[z444,z7,z2,z3,z4,z5]),(0,[z445,z7,z2,z3,z4,z5])]],
   [[(0,[z7,z2,z3,z4,z77,z28]),(0,[z24,z7,z3,z62,z4,z5]),(0,[z446,z7,z2,z3,z4,z5]),(0,[z447,z7,z2,z3,z4,z5]),(0,[z448,z7,z2,z3,z4,z5])],[(0,[z24,z2,z3,z4,z256,z5]),(0,[z9,z0,z7,z2,z3,z4]),(0,[z42,z7,z2,z3,z4,z238])],[(0,[z93,z449,z7,z3,z4,z60]),(0,[z179,z0,z7,z2,z4,z164])],[(0,[z7,z2,z141,z55,z4,z5]),(0,[z91,z7,z3,z92,z5,z28]),(0,[z93,z7,z2,z4,z104,z28])],[(0,[z178,z7,z2,z105,z4,z5]),(0,[z7,z2,z3,z114,z12,z5]),(0,[z450,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z4,z173,z5])],[(0,[z229,z7,z2,z3,z4,z451]),(0,[z452,z7,z2,z3,z4,z5]),(0,[z191,z0,z400,z141,z3,z5]),(1,[z29,z61,z0,z2,z5]),(0,[z72,z0,z30,z7,z4,z5])],[(0,[z321,z7,z54,z3,z4,z5]),(0,[z17,z453,z2,z3,z4,z5]),(0,[z84,z0,z2,z3,z4,z14]),(0,[z179,z7,z2,z3,z454,z5])],[(0,[z0,z455,z2,z3,z4,z5]),(0,[z52,z7,z2,z3,z121,z5]),(0,[z7,z2,z3,z66,z12,z5]),(0,[z116,z7,z2,z3,z4,z28]),(0,[z65,z0,z456,z7,z2,z5]),(0,[z8,z0,z457,z2,z3,z5]),(0,[z458,z7,z2,z3,z4,z5])],[(0,[z459,z7,z2,z3,z4,z28]),(0,[z186,z7,z390,z3,z4,z5]),(0,[z0,z2,z3,z4,z438,z5]),(0,[z7,z3,z16,z4,z115,z5]),(0,[z129,z133,z0,z7,z134,z5]),(0,[z0,z7,z97,z460,z4,z5])],[(0,[z44,z7,z2,z3,z12,z5]),(1,[z7,z55,z4,z150,z5]),(0,[z7,z2,z3,z4,z461,z5]),(0,[z462,z7,z2,z3,z67,z5])],[(0,[z126,z2,z13,z3,z4,z5]),(0,[z463,z7,z464,z3,z4,z5]),(0,[z91,z0,z7,z3,z92,z5])],[(0,[z24,z7,z2,z465,z4,z5]),(0,[z230,z43,z2,z3,z4,z28]),(0,[z39,z7,z2,z15,z3,z4]),(0,[z38,z0,z7,z2,z344,z4]),(0,[z7,z466,z2,z3,z4,z5]),(0,[z467,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z83,z66,z5]),(0,[z468,z7,z2,z3,z4,z5])],[(0,[z52,z7,z2,z3,z469,z5]),(0,[z278,z7,z470,z3,z4,z5]),(0,[z56,z2,z3,z4,z148,z28]),(0,[z7,z2,z55,z106,z4,z5]),(0,[z133,z0,z7,z3,z280,z4]),(0,[z0,z81,z3,z4,z115,z5])],[(0,[z0,z7,z2,z471,z4,z5]),(0,[z0,z7,z143,z3,z4,z5]),(0,[z24,z7,z149,z3,z4,z5]),(0,[z24,z2,z3,z4,z148,z5])],[(0,[z0,z7,z2,z3,z4,z472]),(1,[z196,z2,z3,z4,z28]),(0,[z7,z54,z4,z104,z5,z28]),(0,[z7,z218,z3,z4,z5,z28]),(0,[z0,z7,z3,z473,z62,z4]),(0,[z0,z3,z4,z318,z64,z5]),(0,[z474,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z3,z475,z251])],[(0,[z7,z396,z2,z3,z4,z5]),(0,[z35,z7,z476,z3,z4,z5]),(0,[z477,z7,z2,z3,z280,z4]),(0,[z0,z478,z2,z3,z4,z5]),(0,[z7,z2,z3,z479,z4,z5])],[(0,[z7,z2,z3,z480,z16,z5]),(0,[z7,z2,z3,z481,z4,z5]),(0,[z232,z7,z2,z3,z16,z5]),(0,[z132,z7,z2,z4,z482,z5])],[(0,[z93,z52,z7,z2,z3,z66]),(0,[z7,z2,z483,z3,z4,z5]),(0,[z65,z7,z2,z3,z4,z411])],[(0,[z0,z7,z2,z3,z4,z336]),(0,[z0,z7,z2,z3,z484,z5]),(1,[z7,z56,z2,z3,z12]),(0,[z0,z196,z2,z3,z4,z5]),(0,[z25,z0,z7,z2,z3,z485]),(0,[z0,z7,z486,z2,z3,z4]),(0,[z7,z2,z3,z4,z487,z5])],[(0,[z0,z7,z2,z488,z3,z4]),(0,[z489,z7,z161,z3,z255,z5])],[(0,[z52,z7,z2,z3,z4,z5]),(0,[z89,z7,z2,z4,z146,z5]),(0,[z0,z7,z2,z3,z490,z5])],[(0,[z186,z7,z11,z3,z4,z263]),(0,[z491,z492,z2,z3,z4,z5]),(1,[z7,z2,z55,z4,z5]),(0,[z493,z7,z2,z3,z4,z5]),(0,[z7,z2,z494,z4,z5,z28])],[(0,[z7,z56,z3,z4,z57,z28]),(0,[z291,z17,z2,z3,z4,z5]),(0,[z0,z126,z2,z3,z4,z5])],[(0,[z85,z7,z2,z3,z4,z176]),(0,[z7,z2,z3,z4,z5,z79]),(0,[z495,z0,z7,z3,z4,z5])],[(0,[z7,z2,z3,z131,z12,z5]),(0,[z108,z2,z3,z4,z170,z496])],[(0,[z24,z7,z2,z497,z4,z5]),(0,[z89,z7,z2,z498,z4,z5]),(0,[z7,z2,z13,z4,z219,z5]),(0,[z7,z2,z3,z499,z4,z28]),(0,[z0,z7,z3,z500,z4,z5])],[(0,[z43,z2,z141,z3,z4,z28]),(0,[z94,z7,z2,z3,z12,z5]),(0,[z0,z43,z7,z54,z3,z4]),(0,[z0,z43,z7,z2,z55,z4]),(0,[z0,z7,z501,z3,z4,z5]),(0,[z129,z133,z0,z7,z4,z5])],[(0,[z0,z7,z2,z3,z502,z4]),(0,[z91,z0,z7,z173,z92,z5]),(0,[z91,z172,z0,z3,z4,z5]),(0,[z0,z7,z3,z4,z503,z5])],[(0,[z7,z2,z55,z4,z164,z5])],[(0,[z7,z2,z3,z504,z4,z5]),(0,[z2,z55,z3,z4,z148,z5]),(0,[z505,z7,z2,z105,z4,z5])],[(0,[z202,z38,z0,z7,z2,z4]),(0,[z127,z25,z7,z2,z3,z128])],[(0,[z0,z7,z3,z4,z506,z5]),(0,[z7,z2,z507,z3,z4,z5]),(0,[z291,z116,z0,z2,z3,z4])]],
   [[(0,[z449,z7,z2,z3,z4,z5]),(0,[z328,z7,z2,z4,z508,z5]),(0,[z7,z3,z131,z150,z5,z28])],[(0,[z93,z7,z13,z3,z4,z60]),(0,[z7,z2,z3,z509,z4,z5])],[(0,[z52,z7,z2,z3,z510,z5]),(0,[z7,z2,z3,z4,z5,z511]),(0,[z0,z7,z2,z3,z4,z512])],[(0,[z513,z7,z2,z3,z4,z5]),(0,[z514,z7,z2,z3,z4,z5]),(0,[z85,z7,z2,z55,z4,z5]),(0,[z515,z7,z2,z3,z4,z5])],[(0,[z0,z7,z2,z3,z4,z69]),(0,[z7,z2,z13,z4,z5,z516]),(0,[z7,z54,z3,z4,z5,z247]),(0,[z0,z2,z517,z3,z4,z5]),(0,[z65,z0,z7,z318,z100,z5])],[(0,[z518,z7,z2,z498,z4,z5]),(0,[z519,z7,z2,z3,z4,z5]),(0,[z520,z0,z7,z2,z3,z5]),(0,[z0,z7,z3,z521,z4,z5]),(0,[z7,z2,z3,z4,z5,z522])],[(0,[z0,z7,z2,z3,z4,z523]),(0,[z350,z7,z3,z4,z482,z5])],[(0,[z0,z7,z2,z3,z4,z5]),(0,[z2,z13,z3,z4,z64,z5]),(0,[z52,z7,z2,z209,z106,z5]),(0,[z7,z2,z3,z387,z5,z28]),(0,[z524,z2,z3,z4,z5,z28]),(0,[z525,z7,z2,z3,z4,z5])],[(0,[z179,z7,z2,z3,z4,z526])],[(0,[z133,z7,z2,z3,z12,z5]),(0,[z7,z3,z12,z150,z5,z28]),(0,[z7,z2,z527,z3,z4,z5])],[],[(0,[z7,z2,z3,z4,z213,z28]),(0,[z7,z2,z97,z3,z12,z5]),(0,[z350,z0,z7,z3,z4,z80]),(0,[z0,z7,z149,z3,z66,z4])],[(0,[z7,z2,z3,z128,z4,z176]),(0,[z7,z2,z13,z3,z131,z5]),(0,[z52,z7,z2,z4,z219,z5]),(0,[z94,z7,z2,z55,z4,z5])],[(0,[z7,z2,z528,z3,z4,z28]),(0,[z65,z0,z7,z2,z4,z14])],[(0,[z529,z7,z2,z3,z121,z5]),(0,[z0,z126,z2,z4,z219,z5])],[(0,[z530,z7,z54,z3,z4,z5]),(0,[z329,z7,z2,z3,z131,z5]),(0,[z7,z2,z3,z531,z4,z5]),(0,[z7,z2,z532,z3,z4,z5]),(0,[z0,z7,z2,z3,z66,z351])],[(0,[z7,z2,z13,z3,z454,z5]),(0,[z52,z7,z2,z3,z66,z79]),(0,[z91,z0,z3,z235,z92,z5]),(0,[z42,z317,z7,z2,z3,z4])],[(0,[z85,z7,z2,z3,z4,z28]),(0,[z84,z2,z3,z4,z5,z28]),(0,[z7,z2,z3,z533,z4,z5])],[(0,[z68,z7,z2,z3,z12,z5]),(0,[z38,z7,z2,z3,z4,z28]),(0,[z534,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z535,z4,z5]),(0,[z536,z7,z2,z3,z4,z5]),(0,[z0,z7,z3,z255,z162,z5])],[(0,[z0,z7,z2,z3,z537,z5]),(0,[z317,z7,z2,z3,z4,z5]),(0,[z329,z7,z2,z3,z454,z5]),(0,[z202,z0,z7,z56,z4,z5]),(0,[z538,z0,z7,z2,z3,z4]),(0,[z61,z440,z2,z63,z4,z5]),(0,[z0,z7,z539,z3,z4,z5])],[(0,[z540,z7,z3,z4,z150,z5]),(0,[z2,z3,z4,z243,z235,z5]),(0,[z0,z7,z4,z219,z234,z5])],[(0,[z36,z2,z3,z16,z4,z5]),(0,[z108,z7,z2,z3,z12,z28]),(0,[z7,z2,z541,z3,z4,z5])],[(0,[z0,z7,z2,z3,z4,z411]),(0,[z542,z7,z2,z3,z4,z28]),(0,[z543,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z544,z4,z5])],[(0,[z0,z30,z2,z4,z545,z5]),(0,[z99,z0,z7,z209,z3,z5])],[(0,[z30,z7,z2,z3,z12,z5]),(0,[z29,z61,z0,z2,z3,z5]),(0,[z0,z7,z225,z4,z546,z5])],[(0,[z7,z2,z13,z3,z280,z4]),(0,[z7,z2,z3,z4,z547,z5]),(0,[z43,z7,z2,z3,z4,z166])],[(0,[z0,z7,z3,z548,z4,z5]),(0,[z17,z7,z2,z3,z4,z176]),(0,[z0,z7,z149,z3,z4,z451])],[(0,[z0,z7,z2,z3,z549,z4]),(0,[z550,z7,z2,z3,z4,z5])],[(0,[z93,z7,z3,z4,z150,z28]),(0,[z39,z2,z3,z4,z170,z5]),(0,[z0,z43,z56,z141,z3,z4]),(0,[z7,z2,z3,z4,z551,z5]),(0,[z0,z7,z4,z315,z205,z5]),(0,[z7,z2,z3,z4,z552,z5])],[(0,[z0,z7,z2,z3,z4,z553]),(0,[z0,z7,z2,z4,z554,z5]),(0,[z52,z43,z7,z2,z3,z66]),(0,[z555,z7,z2,z3,z4,z5])],[(0,[z24,z7,z218,z3,z4,z5]),(0,[z7,z2,z3,z4,z401,z28]),(0,[z93,z7,z54,z3,z4,z28]),(0,[z172,z17,z2,z3,z4,z5]),(0,[z91,z0,z7,z3,z556,z5]),(0,[z99,z42,z0,z7,z3,z4])],[(0,[z24,z7,z2,z3,z4,z557]),(0,[z52,z7,z2,z3,z131,z5]),(0,[z72,z0,z7,z3,z4,z5]),(0,[z558,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z4,z219,z5])]],
   [[(0,[z7,z225,z97,z16,z4,z5]),(0,[z0,z7,z160,z3,z4,z5])],[(0,[z7,z2,z55,z4,z170,z5]),(0,[z7,z2,z3,z387,z559,z5])],[(0,[z0,z2,z3,z4,z170,z356]),(0,[z560,z7,z2,z3,z4,z5]),(0,[z561,z7,z2,z3,z4,z5])],[(0,[z7,z421,z2,z55,z4,z5]),(0,[z7,z2,z13,z3,z67,z5]),(0,[z0,z7,z2,z3,z66,z79]),(0,[z7,z2,z3,z4,z562,z5]),(0,[z0,z7,z2,z3,z563,z4]),(0,[z7,z2,z3,z296,z190,z5]),(0,[z564,z7,z2,z3,z4,z5])],[(0,[z7,z56,z13,z3,z4,z57]),(0,[z52,z7,z225,z97,z4,z5])],[(0,[z7,z2,z3,z484,z5,z176]),(0,[z0,z565,z2,z3,z4,z5]),(0,[z7,z2,z3,z566,z5,z28]),(0,[z61,z72,z0,z2,z4,z5])],[(0,[z321,z2,z3,z310,z4,z5]),(0,[z17,z7,z2,z55,z4,z5]),(0,[z0,z7,z3,z4,z567,z5])],[(0,[z7,z203,z568,z3,z4,z5]),(0,[z569,z7,z2,z3,z16,z4]),(0,[z570,z29,z7,z2,z3,z5]),(0,[z0,z7,z571,z3,z4,z5])],[(0,[z52,z7,z2,z3,z572,z5]),(0,[z7,z2,z55,z3,z4,z5]),(0,[z61,z24,z2,z63,z4,z5]),(0,[z7,z3,z4,z150,z5,z28]),(0,[z191,z0,z573,z3,z4,z5]),(0,[z0,z7,z2,z83,z3,z66])],[(0,[z278,z7,z2,z3,z12,z5])],[(0,[z0,z574,z2,z3,z4,z5]),(0,[z30,z7,z2,z55,z4,z5]),(0,[z0,z7,z2,z3,z4,z575]),(0,[z7,z2,z3,z576,z4,z5])],[(0,[z7,z2,z3,z577,z4,z5]),(0,[z0,z2,z3,z4,z578,z5])],[(0,[z52,z7,z2,z3,z579,z5]),(0,[z52,z7,z2,z3,z280,z4]),(0,[z7,z2,z3,z580,z5,z28]),(0,[z232,z0,z7,z2,z3,z5]),(0,[z0,z2,z3,z4,z581,z5]),(0,[z582,z7,z2,z3,z4,z5])],[(0,[z191,z7,z2,z3,z12,z5]),(1,[z43,z7,z2,z55,z4]),(0,[z0,z7,z583,z3,z4,z5])],[(0,[z129,z7,z2,z13,z3,z5]),(0,[z93,z7,z2,z3,z4,z79])],[(0,[z81,z2,z3,z16,z4,z5]),(0,[z7,z2,z3,z12,z148,z5]),(0,[z36,z2,z3,z4,z5,z28]),(0,[z7,z2,z584,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z585]),(0,[z586,z202,z7,z2,z4,z5]),(0,[z108,z0,z2,z3,z4,z170]),(0,[z7,z2,z587,z3,z4,z5]),(0,[z0,z7,z218,z83,z4,z5])],[(0,[z7,z2,z3,z588,z4,z5]),(0,[z42,z0,z7,z3,z4,z318])],[(0,[z321,z396,z2,z3,z4,z5]),(0,[z589,z7,z2,z13,z3,z4]),(0,[z0,z7,z2,z4,z590,z5])],[(0,[z591,z7,z2,z3,z4,z5])],[(0,[z24,z7,z2,z592,z4,z5]),(0,[z17,z7,z2,z3,z4,z28]),(0,[z7,z2,z289,z55,z4,z5])],[(0,[z329,z7,z2,z3,z4,z526]),(0,[z52,z7,z2,z400,z3,z5]),(0,[z17,z593,z2,z3,z4,z5]),(0,[z91,z17,z7,z3,z92,z5])],[(0,[z65,z7,z2,z498,z4,z5]),(0,[z52,z7,z2,z3,z67,z5]),(0,[z7,z2,z400,z3,z5,z28]),(1,[z7,z54,z55,z4,z5]),(0,[z7,z2,z135,z4,z5,z28]),(0,[z7,z2,z3,z4,z594,z5]),(0,[z0,z2,z3,z121,z256,z5])],[(0,[z17,z7,z2,z3,z4,z595]),(0,[z7,z2,z4,z164,z596,z5]),(0,[z35,z7,z2,z3,z12,z5])],[(0,[z0,z7,z2,z4,z354,z5]),(0,[z52,z597,z2,z3,z4,z5]),(0,[z35,z7,z2,z3,z365,z4]),(1,[z202,z191,z0,z4,z5])],[(0,[z7,z2,z3,z16,z4,z80])],[(0,[z52,z7,z2,z3,z598,z5]),(0,[z7,z225,z97,z4,z5,z28]),(0,[z0,z180,z3,z4,z599,z5]),(0,[z7,z2,z600,z3,z4,z5])],[(0,[z601,z7,z2,z3,z4,z28]),(0,[z291,z117,z2,z3,z4,z5]),(0,[z25,z0,z7,z2,z3,z128])],[(0,[z7,z602,z2,z13,z4,z5]),(0,[z603,z386,z2,z3,z4,z5]),(0,[z85,z7,z2,z3,z131,z28])],[(0,[z7,z54,z204,z3,z4,z5]),(0,[z7,z604,z2,z3,z4,z28]),(0,[z605,z7,z2,z3,z4,z5])],[(0,[z7,z11,z3,z4,z150,z5])],[(0,[z0,z7,z3,z131,z150,z5]),(0,[z0,z7,z2,z3,z280,z4])]],
   [[(1,[z7,z2,z26,z4,z176]),(0,[z0,z7,z97,z606,z4,z5]),(0,[z0,z7,z2,z607,z3,z4]),(0,[z0,z53,z3,z4,z256,z5])],[],[],[(0,[z7,z2,z13,z608,z4,z5])],[(0,[z65,z0,z7,z2,z556,z5])],[(0,[z7,z2,z3,z454,z4,z5]),(0,[z113,z7,z2,z16,z4,z5]),(0,[z2,z3,z16,z4,z18,z5]),(0,[z7,z2,z3,z4,z50,z609]),(0,[z7,z2,z4,z219,z610,z5])],[(0,[z0,z7,z3,z4,z150,z5]),(0,[z93,z24,z7,z2,z26,z4]),(0,[z52,z337,z2,z3,z4,z5]),(0,[z0,z7,z2,z3,z611,z5]),(0,[z612,z0,z7,z3,z4,z5]),(0,[z613,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z614,z4,z5]),(0,[z615,z7,z2,z3,z296,z5])],[(0,[z0,z7,z54,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z616]),(0,[z0,z7,z2,z400,z3,z5])],[(0,[z108,z0,z160,z3,z4,z170]),(0,[z7,z2,z3,z4,z617,z5])],[(0,[z7,z2,z3,z90,z4,z5]),(0,[z7,z56,z97,z3,z4,z28]),(0,[z202,z191,z0,z3,z4,z5]),(0,[z65,z0,z7,z2,z618,z5])],[(0,[z0,z597,z2,z3,z4,z5]),(0,[z7,z2,z3,z473,z4,z28]),(0,[z43,z2,z289,z3,z4,z28])],[(0,[z24,z43,z2,z3,z4,z245]),(0,[z619,z7,z2,z55,z4,z5]),(0,[z65,z0,z7,z2,z14,z5])],[(0,[z7,z161,z2,z3,z12,z5]),(0,[z17,z7,z2,z83,z4,z5]),(1,[z0,z7,z460,z4,z5])],[(0,[z0,z7,z2,z3,z4,z620]),(0,[z7,z2,z3,z4,z176,z251]),(0,[z0,z7,z2,z3,z4,z621]),(0,[z0,z7,z2,z622,z4,z5]),(0,[z0,z623,z2,z3,z4,z5])],[(0,[z540,z44,z2,z3,z4,z5])],[(0,[z0,z43,z2,z3,z624,z4]),(0,[z625,z129,z7,z2,z3,z5])],[(0,[z43,z7,z2,z3,z4,z176]),(0,[z52,z7,z2,z3,z473,z4]),(0,[z0,z7,z2,z3,z626,z4]),(0,[z133,z0,z7,z627,z4,z5])],[(0,[z0,z7,z628,z3,z4,z5]),(0,[z17,z7,z2,z15,z3,z4]),(0,[z0,z2,z3,z629,z4,z5])],[(0,[z601,z7,z2,z3,z4,z77]),(0,[z179,z52,z7,z2,z4,z164]),(0,[z7,z2,z630,z55,z4,z5]),(0,[z7,z2,z3,z131,z240,z5]),(0,[z0,z7,z3,z4,z631,z5]),(0,[z117,z7,z2,z3,z296,z5]),(0,[z42,z0,z2,z3,z4,z64])],[(0,[z632,z7,z2,z3,z4,z5])],[(0,[z7,z3,z4,z150,z263,z28]),(0,[z7,z2,z633,z3,z4,z5]),(0,[z634,z7,z2,z3,z4,z5])],[(0,[z0,z635,z2,z3,z4,z5])],[(0,[z93,z44,z2,z3,z4,z28]),(0,[z0,z7,z161,z636,z3,z5])],[(0,[z65,z7,z2,z16,z100,z5]),(0,[z637,z0,z7,z2,z3,z5]),(0,[z43,z7,z2,z390,z3,z4]),(0,[z129,z0,z7,z2,z3,z280]),(0,[z84,z42,z0,z2,z3,z4])],[(0,[z7,z2,z3,z4,z638,z5]),(0,[z65,z99,z0,z7,z2,z5]),(1,[z0,z7,z2,z26,z67])],[(0,[z639,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z4,z640,z5])],[(0,[z7,z2,z3,z641,z4,z5]),(0,[z52,z7,z2,z3,z642,z5]),(0,[z7,z643,z2,z3,z4,z5])],[(0,[z644,z7,z2,z3,z4,z5])],[(0,[z7,z2,z204,z3,z12,z5]),(0,[z43,z7,z2,z55,z4,z5]),(0,[z7,z2,z3,z12,z5,z28]),(0,[z529,z7,z2,z3,z67,z5])],[(0,[z42,z7,z2,z3,z4,z28]),(0,[z17,z7,z2,z3,z121,z5])],[(0,[z113,z7,z2,z4,z5,z28]),(0,[z17,z7,z2,z3,z131,z28])]],
   [[(0,[z7,z13,z3,z4,z234,z5])],[],[(0,[z0,z7,z645,z3,z4,z5]),(0,[z39,z43,z2,z3,z4,z5]),(0,[z25,z0,z126,z2,z3,z4])],[(0,[z24,z7,z2,z4,z646,z5]),(0,[z569,z0,z7,z2,z3,z4]),(0,[z0,z647,z2,z3,z4,z5])],[(0,[z24,z7,z2,z26,z4,z223]),(0,[z24,z7,z2,z648,z4,z5]),(0,[z25,z7,z2,z3,z4,z649]),(0,[z0,z7,z2,z3,z473,z4]),(0,[z7,z2,z3,z4,z650,z5]),(0,[z7,z2,z3,z651,z4,z5]),(0,[z0,z7,z2,z66,z219,z251])],[(0,[z24,z7,z2,z4,z205,z5]),(0,[z329,z7,z56,z2,z3,z4]),(0,[z202,z191,z0,z141,z4,z5]),(0,[z232,z0,z7,z2,z15,z3])],[(0,[z7,z2,z3,z4,z652,z5]),(0,[z0,z653,z2,z3,z4,z5]),(0,[z116,z0,z2,z3,z130,z4])],[(0,[z0,z7,z2,z3,z4,z654]),(0,[z91,z0,z7,z655,z3,z5])],[(0,[z52,z2,z3,z4,z18,z5]),(0,[z165,z7,z2,z3,z12,z5]),(0,[z17,z7,z2,z3,z4,z451]),(0,[z7,z656,z2,z3,z4,z28]),(0,[z2,z3,z4,z256,z326,z5])],[(1,[z7,z2,z3,z454,z5]),(1,[z0,z261,z3,z4,z5]),(0,[z657,z202,z7,z2,z4,z5])],[(0,[z658,z7,z2,z3,z4,z5]),(0,[z47,z7,z2,z3,z12,z5]),(0,[z0,z7,z3,z66,z234,z251])],[(0,[z0,z7,z2,z3,z4,z659]),(0,[z43,z7,z2,z3,z4,z28])],[(0,[z7,z2,z16,z4,z173,z5]),(0,[z660,z0,z7,z2,z4,z5]),(0,[z8,z0,z2,z661,z3,z5]),(0,[z0,z43,z337,z2,z3,z4]),(0,[z0,z2,z4,z235,z173,z5])],[(0,[z7,z2,z13,z4,z104,z5]),(0,[z65,z0,z7,z2,z662,z5])],[(0,[z634,z7,z160,z3,z4,z5])],[(0,[z7,z2,z3,z4,z451,z649]),(1,[z44,z2,z55,z4,z5]),(0,[z601,z7,z2,z3,z4,z451])],[(0,[z7,z2,z3,z4,z5,z663]),(0,[z7,z2,z3,z4,z279,z5]),(0,[z329,z7,z2,z4,z104,z5]),(0,[z61,z0,z2,z664,z4,z5]),(0,[z133,z116,z0,z7,z134,z4]),(0,[z665,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z16,z66,z251]),(0,[z7,z2,z3,z4,z424,z5])],[(0,[z7,z2,z3,z4,z5,z411]),(0,[z7,z2,z3,z4,z666,z5]),(0,[z0,z7,z667,z3,z4,z5]),(0,[z91,z0,z7,z3,z162,z5]),(0,[z668,z7,z2,z3,z4,z5]),(0,[z529,z7,z2,z26,z4,z5])],[(0,[z24,z7,z2,z105,z4,z5]),(0,[z0,z7,z54,z3,z131,z5]),(0,[z17,z7,z2,z669,z4,z5]),(0,[z133,z0,z7,z134,z4,z5]),(0,[z113,z0,z2,z4,z235,z5])],[(0,[z329,z179,z7,z2,z4,z164])],[(0,[z133,z0,z7,z670,z4,z5]),(0,[z671,z7,z2,z3,z4,z5])],[(0,[z17,z7,z3,z4,z318,z5])],[(0,[z672,z7,z2,z3,z4,z5]),(0,[z232,z17,z7,z2,z3,z5]),(0,[z38,z0,z337,z2,z3,z4]),(0,[z673,z7,z2,z3,z4,z5]),(0,[z674,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z675,z5]),(0,[z7,z2,z3,z4,z676,z5]),(0,[z232,z39,z7,z2,z3,z5]),(0,[z7,z2,z677,z3,z4,z5]),(0,[z99,z0,z7,z3,z4,z5])],[(0,[z7,z11,z2,z3,z4,z263]),(0,[z191,z141,z3,z16,z4,z5]),(0,[z678,z7,z2,z3,z4,z5]),(0,[z65,z84,z0,z7,z2,z5])],[(0,[z7,z2,z13,z3,z679,z4]),(0,[z7,z2,z3,z12,z312,z5]),(0,[z44,z2,z55,z4,z5,z28])],[(0,[z2,z3,z4,z18,z5,z28]),(0,[z93,z0,z44,z2,z3,z4]),(0,[z680,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z681]),(0,[z0,z2,z3,z4,z18,z5])],[(0,[z72,z0,z7,z3,z473,z4]),(0,[z0,z7,z2,z3,z128,z682])],[(1,[z43,z7,z2,z3,z12]),(0,[z1,z2,z3,z4,z5,z28]),(0,[z7,z683,z2,z3,z4,z5])],[],[(0,[z7,z56,z2,z55,z3,z4]),(0,[z7,z2,z3,z684,z4,z5]),(0,[z0,z7,z685,z3,z4,z5])]],
   [[(0,[z0,z7,z364,z3,z4,z5]),(0,[z7,z2,z686,z3,z311,z5]),(0,[z329,z2,z3,z4,z148,z5]),(0,[z0,z7,z2,z3,z4,z687])],[(0,[z0,z44,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z688]),(0,[z52,z7,z2,z3,z689,z5]),(0,[z7,z2,z3,z280,z4,z28]),(0,[z690,z7,z2,z3,z4,z5])],[(0,[z7,z2,z187,z3,z4,z5])],[(0,[z691,z0,z7,z2,z3,z4]),(0,[z52,z7,z3,z62,z4,z5]),(0,[z7,z2,z3,z4,z419,z5]),(0,[z132,z7,z2,z16,z4,z5]),(0,[z692,z7,z2,z3,z16,z5]),(0,[z7,z2,z3,z4,z649,z28])],[(0,[z81,z2,z13,z3,z4,z5]),(0,[z7,z54,z2,z55,z4,z5]),(0,[z38,z7,z2,z107,z3,z4])],[(0,[z321,z7,z2,z3,z12,z5]),(0,[z693,z0,z2,z3,z4,z5])],[(0,[z694,z7,z2,z3,z4,z5]),(0,[z25,z17,z7,z2,z3,z128])],[(0,[z7,z11,z695,z3,z4,z5]),(0,[z7,z2,z3,z4,z696,z5]),(0,[z697,z2,z3,z4,z322,z5]),(0,[z0,z7,z2,z698,z4,z5])],[(0,[z7,z2,z3,z16,z5,z699]),(0,[z0,z700,z2,z3,z4,z5])],[(0,[z0,z2,z3,z4,z701,z5]),(0,[z17,z7,z3,z4,z234,z5])],[(0,[z7,z2,z3,z4,z5,z702]),(0,[z25,z0,z7,z149,z3,z4]),(0,[z7,z2,z3,z4,z5,z703])],[(0,[z7,z2,z3,z4,z704,z5])],[(0,[z2,z3,z4,z438,z5,z79]),(0,[z7,z436,z3,z4,z5,z28]),(0,[z7,z2,z3,z4,z5,z705])],[(0,[z706,z0,z7,z2,z3,z4])],[(0,[z7,z2,z13,z3,z4,z80]),(0,[z7,z2,z3,z4,z707,z5]),(0,[z0,z47,z3,z708,z4,z5]),(0,[z709,z7,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z710,z5])],[(0,[z0,z7,z2,z711,z4,z5]),(0,[z7,z11,z3,z4,z712,z5]),(0,[z0,z30,z2,z289,z4,z5]),(0,[z7,z2,z713,z3,z4,z5])],[(0,[z68,z43,z2,z3,z4,z28]),(0,[z72,z52,z7,z3,z4,z5]),(0,[z52,z7,z149,z3,z4,z5]),(0,[z52,z2,z3,z4,z148,z5]),(0,[z0,z7,z3,z4,z714,z5])],[(0,[z24,z7,z2,z3,z4,z715]),(0,[z202,z7,z2,z4,z5,z28])],[(0,[z44,z2,z4,z104,z5,z28]),(0,[z0,z7,z2,z716,z4,z5]),(0,[z0,z7,z3,z717,z4,z5]),(0,[z7,z2,z3,z718,z4,z5]),(0,[z719,z7,z2,z3,z4,z5])],[(0,[z230,z341,z2,z3,z4,z5]),(0,[z0,z7,z3,z4,z60,z263]),(0,[z7,z2,z3,z720,z4,z5]),(0,[z52,z7,z2,z3,z721,z5])],[(0,[z722,z7,z2,z3,z4,z28]),(0,[z7,z2,z3,z12,z5,z5]),(0,[z7,z2,z3,z4,z723,z5])],[(0,[z7,z2,z3,z4,z243,z5]),(0,[z7,z2,z26,z276,z4,z5]),(0,[z724,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z473,z16,z4]),(0,[z0,z7,z261,z3,z4,z5]),(0,[z82,z395,z7,z2,z3,z4])],[(0,[z43,z7,z2,z3,z131,z28]),(0,[z7,z54,z3,z12,z4,z5]),(0,[z0,z7,z3,z62,z4,z5]),(0,[z116,z7,z2,z3,z292,z4])],[(0,[z25,z7,z2,z13,z3,z128]),(0,[z0,z7,z725,z3,z4,z5]),(0,[z29,z7,z2,z3,z5,z28])],[(0,[z7,z2,z726,z3,z4,z5])],[(0,[z188,z7,z2,z3,z4,z28]),(0,[z0,z7,z2,z3,z727,z4])],[(0,[z93,z7,z56,z3,z4,z28])],[(0,[z7,z2,z209,z3,z12,z5]),(0,[z0,z7,z460,z134,z4,z5]),(0,[z133,z0,z130,z134,z4,z5])],[(0,[z72,z7,z3,z102,z4,z5])],[],[(0,[z7,z2,z3,z4,z728,z5]),(0,[z8,z0,z2,z3,z10,z5]),(0,[z113,z0,z7,z2,z4,z5]),(0,[z65,z0,z7,z2,z729,z5]),(0,[z125,z7,z2,z3,z128,z5])],[]],
   [[(0,[z0,z2,z3,z4,z148,z69]),(0,[z7,z730,z2,z3,z4,z5]),(0,[z731,z7,z2,z3,z4,z5]),(0,[z108,z7,z2,z3,z4,z166]),(0,[z91,z7,z3,z243,z92,z5])],[(0,[z52,z7,z2,z3,z16,z5]),(0,[z52,z7,z2,z3,z4,z80]),(0,[z108,z52,z2,z3,z4,z170]),(0,[z7,z2,z3,z4,z732,z5]),(0,[z7,z733,z2,z3,z4,z5]),(0,[z7,z734,z2,z3,z4,z5])],[(0,[z8,z24,z2,z3,z10,z5]),(0,[z7,z2,z3,z4,z5,z735]),(0,[z736,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z55,z12,z5])],[(0,[z7,z2,z3,z292,z4,z5]),(0,[z2,z3,z12,z4,z148,z5]),(0,[z61,z0,z2,z265,z4,z5])],[(0,[z44,z2,z3,z4,z5,z737]),(1,[z8,z350,z0,z3,z5]),(0,[z0,z7,z2,z209,z3,z14])],[(0,[z7,z2,z55,z4,z148,z5]),(0,[z7,z2,z3,z738,z4,z5])],[(0,[z0,z7,z2,z739,z4,z5]),(0,[z7,z2,z55,z4,z740,z5]),(0,[z741,z7,z2,z3,z4,z5]),(0,[z0,z2,z289,z4,z742,z5]),(0,[z0,z43,z2,z3,z743,z4]),(0,[z0,z7,z3,z4,z162,z5])],[(0,[z0,z7,z2,z744,z3,z4]),(0,[z0,z745,z2,z3,z4,z5]),(0,[z7,z2,z16,z4,z219,z5]),(0,[z7,z2,z3,z365,z4,z28]),(0,[z0,z2,z3,z4,z746,z5])],[(0,[z7,z3,z4,z747,z5,z28])],[(0,[z202,z191,z0,z2,z4,z5])],[(0,[z748,z7,z225,z97,z4,z5]),(0,[z0,z749,z2,z3,z4,z5])],[(0,[z232,z38,z0,z7,z2,z3])],[(0,[z186,z7,z364,z3,z4,z5]),(0,[z329,z7,z2,z3,z4,z750]),(0,[z0,z44,z2,z3,z131,z5]),(0,[z108,z0,z751,z2,z3,z4])],[(0,[z85,z2,z3,z4,z148,z28]),(0,[z25,z7,z2,z3,z128,z28]),(0,[z17,z7,z2,z3,z67,z5]),(0,[z752,z7,z2,z3,z4,z5]),(0,[z7,z2,z753,z3,z4,z5])],[(0,[z7,z2,z3,z311,z4,z5]),(0,[z7,z2,z3,z12,z5,z79]),(0,[z7,z2,z26,z16,z4,z145]),(0,[z754,z7,z2,z3,z4,z5])],[(0,[z755,z0,z7,z3,z4,z5])],[(0,[z2,z3,z16,z4,z64,z5])],[(0,[z7,z2,z13,z756,z4,z5]),(0,[z7,z2,z3,z4,z5,z757]),(0,[z7,z2,z3,z4,z758,z5]),(0,[z759,z7,z2,z3,z4,z5]),(0,[z416,z7,z2,z3,z66,z251])],[],[(1,[z7,z364,z3,z4,z5]),(0,[z0,z2,z3,z4,z760,z5]),(0,[z0,z7,z3,z255,z761,z5]),(0,[z0,z2,z762,z3,z4,z5])],[(0,[z0,z7,z2,z3,z4,z80]),(0,[z93,z0,z7,z3,z4,z60]),(0,[z0,z7,z2,z3,z475,z4])],[(0,[z0,z7,z2,z3,z37,z5]),(0,[z65,z24,z7,z2,z100,z5]),(0,[z2,z55,z4,z148,z5,z28]),(0,[z763,z7,z2,z3,z4,z5])],[(0,[z7,z2,z13,z764,z4,z5]),(0,[z7,z2,z3,z12,z12,z5]),(0,[z61,z133,z191,z0,z4,z5]),(0,[z0,z7,z2,z765,z4,z5]),(0,[z766,z38,z7,z2,z3,z4])],[(0,[z0,z7,z767,z3,z4,z5]),(0,[z24,z7,z2,z3,z4,z50]),(0,[z24,z7,z2,z3,z12,z5]),(0,[z0,z7,z2,z26,z768,z4]),(0,[z769,z7,z2,z3,z4,z5]),(0,[z0,z7,z53,z26,z3,z4])],[(0,[z24,z7,z56,z3,z4,z57]),(0,[z7,z2,z3,z4,z5,z770])],[(0,[z186,z7,z56,z3,z4,z28]),(0,[z7,z2,z55,z4,z5,z176]),(0,[z771,z0,z7,z3,z4,z5])],[(0,[z24,z7,z2,z772,z4,z5]),(0,[z773,z7,z2,z3,z4,z5]),(0,[z291,z2,z3,z16,z4,z5])],[(0,[z278,z7,z221,z3,z4,z5]),(0,[z278,z7,z390,z3,z4,z5]),(0,[z774,z0,z7,z2,z3,z5]),(0,[z775,z0,z2,z3,z4,z5])],[(0,[z776,z7,z2,z13,z4,z5]),(0,[z7,z2,z194,z114,z4,z5]),(0,[z30,z2,z13,z289,z4,z5]),(0,[z202,z7,z2,z107,z4,z5]),(0,[z514,z232,z7,z2,z3,z5]),(0,[z0,z7,z2,z777,z4,z5])],[(0,[z35,z108,z7,z2,z3,z4]),(0,[z93,z7,z2,z3,z12,z28]),(0,[z17,z337,z2,z3,z4,z5]),(0,[z7,z2,z778,z3,z4,z5])],[(0,[z68,z421,z2,z3,z4,z5]),(0,[z230,z2,z3,z4,z496,z5]),(0,[z0,z7,z2,z3,z4,z779]),(0,[z0,z7,z780,z3,z4,z5]),(0,[z7,z180,z2,z3,z12,z5]),(0,[z133,z17,z7,z134,z4,z5]),(0,[z0,z7,z56,z3,z4,z781])],[(0,[z24,z81,z2,z3,z4,z5]),(0,[z7,z2,z3,z782,z4,z5]),(0,[z7,z2,z3,z4,z526,z28])]],
   [[(0,[z0,z7,z2,z3,z566,z5]),(0,[z420,z2,z3,z783,z4,z5]),(0,[z7,z2,z784,z3,z4,z5]),(0,[z328,z65,z7,z2,z100,z5])],[(0,[z52,z7,z218,z3,z4,z5]),(0,[z7,z2,z3,z785,z4,z5]),(0,[z786,z7,z2,z3,z4,z5]),(0,[z0,z7,z3,z4,z115,z5])],[(0,[z7,z476,z3,z16,z4,z5])],[(0,[z165,z7,z2,z3,z240,z5]),(0,[z7,z2,z131,z104,z5,z28]),(0,[z99,z17,z7,z3,z4,z5]),(0,[z787,z7,z2,z3,z4,z5]),(0,[z29,z433,z0,z7,z2,z3]),(0,[z133,z0,z7,z788,z4,z5]),(0,[z0,z126,z218,z3,z4,z5]),(0,[z0,z218,z3,z4,z18,z5])],[(0,[z0,z7,z2,z12,z104,z5]),(0,[z789,z0,z7,z2,z3,z4])],[(1,[z61,z72,z0,z4,z5]),(0,[z29,z61,z0,z7,z2,z5])],[(0,[z440,z7,z2,z3,z4,z5]),(0,[z2,z3,z4,z701,z5,z28]),(0,[z790,z7,z2,z3,z4,z5])],[(0,[z89,z7,z2,z105,z4,z5])],[],[(0,[z791,z7,z2,z3,z4,z28]),(0,[z0,z7,z56,z3,z4,z792]),(0,[z7,z2,z3,z793,z4,z5]),(0,[z794,z113,z7,z2,z4,z5]),(0,[z0,z7,z2,z106,z4,z14])],[(0,[z7,z2,z3,z4,z795,z28]),(0,[z0,z796,z2,z3,z4,z5]),(0,[z7,z2,z3,z797,z4,z5])],[(0,[z24,z7,z53,z3,z4,z5]),(0,[z7,z225,z13,z97,z4,z5]),(0,[z7,z2,z3,z798,z4,z5]),(0,[z7,z218,z3,z4,z419,z5])],[(0,[z7,z2,z55,z131,z5,z28]),(0,[z7,z2,z12,z104,z5,z28]),(0,[z108,z0,z149,z3,z4,z170])],[(0,[z7,z2,z3,z4,z799,z5]),(0,[z7,z2,z3,z95,z12,z5])],[(0,[z191,z141,z13,z3,z4,z5]),(0,[z7,z3,z4,z150,z174,z5]),(0,[z800,z0,z7,z56,z3,z4])],[],[(0,[z801,z7,z2,z3,z4,z5]),(0,[z17,z2,z3,z4,z148,z28]),(0,[z802,z116,z7,z2,z3,z4])],[(0,[z7,z13,z3,z62,z4,z5])],[(0,[z24,z7,z2,z214,z4,z5]),(0,[z52,z7,z2,z3,z803,z5]),(0,[z7,z54,z3,z16,z4,z5])],[(0,[z52,z2,z3,z4,z64,z5]),(0,[z7,z2,z55,z4,z5,z28]),(0,[z7,z2,z55,z4,z451,z5]),(0,[z117,z7,z2,z3,z280,z4]),(0,[z0,z2,z3,z4,z804,z5]),(0,[z25,z0,z7,z2,z3,z642]),(0,[z805,z7,z2,z3,z4,z5])],[(0,[z291,z2,z3,z4,z5,z28])],[(0,[z806,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z596,z5])],[(0,[z7,z2,z3,z4,z807,z5]),(0,[z7,z2,z3,z67,z5,z28]),(0,[z0,z7,z2,z26,z4,z662])],[],[(0,[z108,z7,z2,z3,z4,z176]),(0,[z52,z7,z2,z3,z808,z5]),(0,[z108,z809,z2,z3,z4,z170]),(0,[z93,z0,z7,z3,z4,z118]),(0,[z0,z7,z3,z4,z810,z5])],[(0,[z0,z7,z2,z3,z4,z811]),(0,[z7,z812,z2,z3,z4,z5]),(0,[z52,z7,z2,z3,z66,z251]),(0,[z7,z2,z813,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z814]),(0,[z0,z2,z289,z815,z4,z5]),(0,[z61,z0,z573,z2,z4,z5]),(0,[z129,z0,z7,z225,z2,z5]),(0,[z275,z65,z7,z2,z100,z5])],[(0,[z24,z433,z7,z2,z3,z4]),(0,[z7,z2,z3,z816,z4,z5])],[(0,[z817,z7,z2,z3,z4,z5]),(0,[z0,z126,z2,z3,z66,z251])],[(0,[z818,z7,z2,z55,z4,z5]),(0,[z0,z7,z819,z2,z3,z4]),(0,[z0,z7,z2,z26,z664,z4]),(0,[z81,z2,z3,z4,z326,z5])],[],[(0,[z116,z52,z7,z2,z3,z4])],[(0,[z7,z2,z3,z4,z820,z5]),(0,[z0,z7,z2,z3,z821,z5]),(0,[z8,z0,z2,z3,z822,z5]),(0,[z108,z7,z2,z390,z3,z4]),(0,[z7,z2,z3,z823,z4,z5])]],
   [[(0,[z132,z24,z7,z2,z4,z5]),(0,[z17,z126,z2,z3,z4,z5]),(0,[z824,z7,z2,z3,z4,z5])],[],[(0,[z825,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z66,z311,z5]),(0,[z172,z2,z3,z16,z4,z5]),(0,[z7,z2,z4,z205,z826,z5]),(0,[z2,z3,z292,z130,z4,z5]),(0,[z0,z7,z2,z3,z4,z827]),(0,[z0,z81,z2,z3,z121,z5])],[(0,[z7,z56,z2,z55,z4,z28]),(0,[z229,z43,z2,z3,z4,z245])],[(0,[z29,z52,z7,z2,z3,z5]),(0,[z133,z52,z7,z134,z4,z5]),(0,[z108,z7,z2,z55,z4,z5]),(0,[z7,z2,z15,z677,z3,z4]),(0,[z828,z0,z7,z2,z3,z5]),(0,[z82,z7,z2,z3,z4,z243]),(0,[z7,z2,z4,z173,z829,z5])],[(0,[z108,z0,z7,z54,z3,z4]),(0,[z108,z0,z7,z2,z55,z4]),(0,[z7,z830,z2,z3,z4,z5]),(0,[z0,z831,z2,z3,z4,z5])],[(0,[z52,z7,z2,z3,z832,z5]),(0,[z0,z2,z3,z4,z64,z5]),(0,[z833,z7,z2,z3,z4,z5]),(0,[z0,z2,z834,z3,z4,z5]),(0,[z0,z7,z3,z121,z115,z5])],[(0,[z7,z2,z55,z134,z4,z5])],[(0,[z29,z440,z7,z2,z3,z5])],[(0,[z99,z52,z7,z3,z4,z5]),(0,[z8,z17,z2,z3,z10,z5]),(0,[z113,z17,z7,z2,z4,z5]),(0,[z835,z7,z2,z3,z4,z5])],[(0,[z0,z7,z836,z3,z4,z5])],[(0,[z7,z2,z4,z104,z5,z28]),(0,[z837,z7,z2,z3,z4,z5]),(0,[z0,z7,z3,z4,z838,z5]),(0,[z179,z112,z7,z2,z4,z164])],[(0,[z0,z7,z2,z3,z839,z5]),(0,[z840,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z3,z66,z251])],[(0,[z841,z7,z2,z3,z4,z5])],[(0,[z17,z7,z2,z3,z4,z69]),(0,[z191,z0,z15,z141,z3,z4]),(0,[z7,z3,z4,z482,z315,z5]),(0,[z0,z7,z53,z3,z121,z5])],[(0,[z52,z43,z2,z3,z4,z245]),(0,[z337,z2,z3,z16,z4,z5])],[(0,[z329,z43,z7,z2,z3,z4]),(0,[z7,z2,z55,z4,z312,z5]),(0,[z133,z291,z0,z134,z4,z5])],[],[(0,[z24,z42,z7,z2,z3,z4]),(0,[z52,z7,z2,z3,z4,z14]),(0,[z7,z2,z3,z16,z4,z50]),(0,[z7,z2,z3,z16,z12,z5]),(0,[z108,z7,z2,z3,z4,z28]),(0,[z7,z2,z3,z12,z100,z5]),(0,[z317,z2,z3,z4,z64,z5])],[],[(0,[z0,z7,z2,z3,z842,z5]),(0,[z7,z2,z400,z13,z3,z5]),(0,[z7,z2,z3,z843,z5,z28]),(0,[z125,z7,z2,z83,z4,z5])],[(0,[z0,z7,z2,z3,z844,z5]),(0,[z24,z7,z2,z845,z4,z5]),(0,[z7,z2,z13,z4,z205,z5]),(0,[z61,z0,z846,z2,z4,z5])],[(0,[z7,z2,z3,z4,z847,z5]),(0,[z0,z7,z225,z460,z4,z5])],[(0,[z0,z7,z2,z27,z4,z5]),(0,[z17,z7,z2,z4,z104,z5]),(0,[z709,z7,z2,z3,z387,z5])],[(0,[z2,z3,z4,z148,z496,z5])],[(0,[z7,z2,z3,z4,z848,z28]),(0,[z849,z0,z7,z3,z4,z5])],[(0,[z0,z524,z2,z3,z4,z5]),(0,[z850,z7,z2,z3,z4,z5])],[(0,[z0,z7,z851,z3,z4,z69]),(0,[z7,z852,z2,z3,z4,z5]),(0,[z853,z7,z2,z3,z4,z5]),(0,[z17,z2,z3,z4,z256,z5]),(0,[z8,z694,z2,z3,z10,z5]),(0,[z8,z350,z0,z7,z3,z5])],[(0,[z52,z7,z2,z270,z4,z5]),(0,[z35,z93,z7,z2,z3,z4]),(0,[z172,z2,z3,z4,z5,z28]),(0,[z65,z17,z7,z2,z100,z5]),(0,[z93,z0,z7,z160,z3,z4]),(0,[z854,z7,z2,z3,z4,z5]),(0,[z91,z172,z0,z3,z92,z5]),(0,[z7,z2,z3,z4,z855,z5])],[(0,[z29,z24,z7,z2,z3,z5]),(0,[z7,z2,z194,z106,z4,z5]),(0,[z61,z43,z2,z3,z4,z28]),(0,[z0,z7,z3,z12,z150,z5]),(0,[z7,z2,z3,z856,z4,z5]),(0,[z99,z0,z3,z4,z64,z5])],[(0,[z0,z7,z851,z3,z4,z5]),(0,[z7,z2,z857,z3,z4,z5]),(0,[z7,z2,z3,z4,z858,z5]),(0,[z7,z830,z160,z3,z4,z5])],[(0,[z7,z2,z3,z859,z4,z5]),(0,[z0,z7,z2,z3,z128,z860]),(0,[z2,z4,z104,z148,z5,z28]),(0,[z7,z2,z3,z12,z150,z5]),(0,[z0,z7,z3,z62,z387,z5])]],
   [[(0,[z7,z2,z3,z4,z861,z5]),(0,[z862,z7,z2,z344,z4,z5])],[(0,[z275,z7,z2,z3,z128,z5]),(0,[z7,z2,z3,z128,z311,z5]),(0,[z863,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z689,z4,z28]),(0,[z0,z7,z2,z864,z4,z5]),(0,[z0,z7,z3,z4,z60,z865])],[(0,[z24,z7,z2,z866,z4,z5]),(0,[z0,z7,z2,z867,z3,z5])],[(0,[z0,z7,z2,z4,z868,z5])],[(0,[z178,z7,z2,z3,z4,z5]),(0,[z139,z7,z2,z3,z4,z5]),(0,[z0,z7,z869,z3,z4,z5]),(0,[z0,z7,z2,z3,z4,z14])],[(0,[z52,z7,z2,z3,z870,z5]),(0,[z871,z7,z2,z3,z4,z5])],[(0,[z43,z2,z3,z4,z148,z28]),(0,[z44,z7,z54,z3,z4,z5]),(0,[z872,z2,z3,z4,z5,z28]),(0,[z873,z0,z7,z3,z4,z5])],[(0,[z7,z2,z3,z4,z874,z5]),(0,[z7,z2,z3,z875,z4,z5]),(0,[z7,z56,z2,z3,z12,z5])],[(0,[z38,z52,z7,z2,z3,z4])],[(0,[z68,z876,z2,z3,z4,z5])],[(0,[z89,z7,z2,z3,z12,z5])],[(0,[z7,z2,z3,z4,z877,z5]),(0,[z7,z2,z3,z215,z4,z649]),(0,[z7,z2,z55,z63,z4,z5]),(0,[z7,z878,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z879,z5])],[(0,[z65,z7,z2,z13,z100,z5]),(0,[z7,z2,z194,z4,z164,z5])],[(0,[z52,z7,z3,z4,z315,z5]),(0,[z2,z3,z16,z4,z235,z5]),(0,[z0,z7,z2,z83,z66,z4])],[(0,[z291,z2,z13,z3,z4,z5]),(0,[z0,z7,z2,z270,z4,z5]),(0,[z7,z2,z3,z4,z5,z880]),(0,[z44,z341,z2,z3,z4,z5]),(1,[z65,z99,z0,z7,z5])],[(0,[z7,z2,z3,z4,z750,z28]),(0,[z113,z0,z7,z161,z2,z5]),(0,[z7,z2,z3,z4,z881,z5])],[(0,[z7,z2,z3,z102,z4,z5]),(0,[z0,z180,z261,z3,z4,z5]),(0,[z317,z7,z2,z3,z4,z14])],[(0,[z7,z2,z3,z4,z882,z5]),(0,[z493,z29,z7,z2,z3,z5]),(0,[z7,z2,z3,z883,z4,z5])],[(0,[z65,z7,z2,z100,z5,z28]),(0,[z25,z7,z2,z55,z4,z5])],[(0,[z35,z7,z2,z3,z4,z5]),(0,[z694,z7,z2,z4,z205,z5])],[],[(0,[z84,z52,z2,z3,z4,z5]),(0,[z181,z9,z7,z2,z3,z4]),(0,[z0,z337,z56,z3,z4,z5]),(0,[z884,z0,z2,z3,z4,z5])],[(0,[z61,z7,z2,z55,z4,z5]),(0,[z619,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z885,z5])],[(0,[z7,z2,z398,z3,z4,z5]),(0,[z7,z2,z26,z214,z4,z145])],[(0,[z186,z7,z11,z3,z4,z77]),(0,[z886,z7,z887,z3,z4,z5]),(0,[z24,z7,z3,z4,z318,z5]),(0,[z0,z7,z2,z4,z324,z5])],[],[(0,[z68,z888,z2,z3,z4,z5]),(0,[z7,z2,z16,z4,z104,z5]),(0,[z8,z43,z2,z3,z4,z28]),(0,[z38,z0,z43,z2,z3,z4])],[(0,[z0,z7,z2,z3,z889,z5]),(0,[z186,z7,z890,z3,z4,z5]),(0,[z7,z2,z891,z3,z4,z5]),(0,[z7,z2,z83,z16,z4,z5]),(0,[z7,z2,z3,z816,z67,z5])],[(0,[z24,z7,z2,z13,z4,z5]),(0,[z89,z7,z2,z55,z4,z5]),(0,[z108,z7,z2,z3,z131,z28])],[],[(0,[z127,z7,z2,z3,z12,z5])]],
   [[(0,[z291,z0,z2,z3,z296,z5])],[(0,[z7,z2,z892,z3,z4,z5]),(0,[z7,z2,z893,z3,z4,z5]),(0,[z0,z7,z3,z4,z315,z5]),(0,[z7,z56,z2,z3,z4,z174])],[(0,[z38,z24,z7,z2,z3,z4]),(0,[z894,z7,z2,z3,z4,z5]),(0,[z895,z7,z2,z3,z4,z5])],[(0,[z278,z7,z896,z3,z4,z5]),(0,[z0,z7,z2,z3,z897,z5]),(0,[z179,z7,z2,z3,z4,z176])],[(0,[z0,z898,z2,z3,z4,z5]),(0,[z7,z2,z55,z4,z5,z899]),(0,[z7,z2,z900,z3,z4,z5])],[(0,[z901,z7,z2,z3,z4,z5]),(0,[z191,z0,z902,z3,z4,z5])],[(0,[z89,z7,z2,z214,z4,z5]),(0,[z2,z3,z131,z148,z5,z28]),(0,[z903,z7,z2,z3,z12,z5]),(0,[z7,z2,z3,z12,z5,z904]),(0,[z133,z0,z905,z7,z4,z5])],[(0,[z7,z54,z13,z3,z4,z5]),(0,[z2,z3,z130,z4,z5,z28]),(0,[z132,z17,z7,z2,z4,z5]),(0,[z906,z7,z2,z3,z4,z5])],[],[(0,[z907,z7,z2,z3,z4,z28]),(0,[z7,z2,z3,z4,z908,z5]),(0,[z909,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z910,z4,z5])],[(0,[z61,z0,z2,z473,z63,z4]),(0,[z125,z7,z2,z4,z219,z5])],[(0,[z7,z3,z4,z911,z5,z176]),(0,[z0,z7,z427,z3,z4,z5]),(0,[z0,z7,z2,z3,z4,z912])],[(0,[z329,z7,z2,z3,z913,z5]),(0,[z232,z0,z7,z56,z3,z5]),(0,[z914,z7,z2,z3,z4,z5]),(0,[z915,z7,z2,z3,z4,z5]),(0,[z916,z7,z2,z3,z4,z5])],[(0,[z0,z7,z3,z4,z917,z5])],[(0,[z328,z7,z2,z194,z4,z5]),(0,[z7,z2,z3,z4,z918,z5]),(0,[z7,z2,z3,z919,z12,z5]),(0,[z93,z0,z7,z3,z4,z150])],[(0,[z0,z7,z2,z3,z4,z920]),(0,[z84,z24,z2,z3,z4,z5]),(0,[z2,z3,z12,z148,z5,z28]),(0,[z179,z7,z2,z55,z4,z5]),(0,[z440,z7,z2,z3,z387,z5]),(0,[z0,z7,z83,z4,z234,z5])],[(0,[z7,z2,z3,z276,z4,z5]),(0,[z17,z7,z3,z4,z150,z5]),(0,[z7,z2,z3,z4,z921,z5]),(0,[z922,z7,z2,z3,z4,z5])],[(0,[z923,z433,z7,z2,z3,z4]),(0,[z132,z350,z0,z7,z4,z5]),(0,[z21,z337,z2,z3,z4,z5]),(0,[z0,z81,z2,z3,z67,z5])],[(0,[z7,z2,z408,z16,z4,z5]),(0,[z17,z7,z54,z3,z4,z5]),(0,[z7,z2,z3,z4,z924,z5]),(0,[z0,z7,z2,z83,z128,z5])],[(0,[z7,z2,z105,z3,z4,z5]),(0,[z7,z3,z62,z16,z4,z5]),(0,[z7,z2,z925,z3,z4,z5]),(0,[z0,z2,z26,z4,z256,z145])],[(0,[z926,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z927,z28]),(0,[z8,z7,z2,z55,z4,z5])],[(0,[z0,z2,z3,z4,z151,z5])],[(0,[z367,z2,z13,z3,z4,z5])],[(0,[z68,z341,z2,z3,z4,z5]),(0,[z132,z7,z2,z13,z4,z5]),(0,[z52,z7,z2,z3,z928,z5]),(0,[z17,z7,z218,z3,z4,z5]),(0,[z929,z7,z2,z3,z4,z5])],[(0,[z17,z930,z2,z3,z4,z5]),(0,[z132,z694,z7,z2,z4,z5]),(0,[z0,z931,z2,z3,z4,z5])],[(0,[z220,z7,z2,z3,z4,z28]),(0,[z113,z82,z0,z7,z2,z4])],[(0,[z191,z52,z141,z3,z4,z5])],[(0,[z7,z2,z3,z4,z482,z5]),(0,[z17,z7,z628,z3,z4,z5]),(0,[z232,z0,z7,z2,z344,z5]),(0,[z0,z932,z7,z2,z4,z5]),(0,[z933,z7,z2,z3,z4,z5])],[(0,[z202,z0,z2,z4,z170,z5]),(0,[z934,z7,z2,z3,z4,z5]),(0,[z0,z7,z53,z3,z67,z5])],[(0,[z0,z7,z2,z3,z843,z5]),(0,[z133,z0,z7,z935,z4,z5]),(0,[z116,z0,z7,z2,z3,z296]),(0,[z0,z936,z2,z3,z4,z5]),(0,[z937,z82,z7,z2,z3,z4])],[(0,[z0,z453,z2,z3,z4,z5]),(0,[z0,z2,z3,z95,z4,z80])]],
   [[(0,[z8,z0,z2,z3,z80,z10])],[(0,[z52,z7,z2,z3,z4,z938]),(0,[z7,z2,z498,z106,z4,z5]),(0,[z202,z52,z7,z2,z4,z5]),(0,[z0,z7,z939,z3,z4,z5]),(1,[z129,z133,z0,z7,z5]),(0,[z7,z2,z3,z121,z544,z5])],[(0,[z0,z7,z3,z4,z911,z5]),(0,[z0,z7,z3,z4,z60,z940]),(0,[z91,z0,z7,z627,z3,z5])],[(0,[z52,z7,z2,z4,z253,z5]),(0,[z0,z7,z941,z2,z3,z5]),(0,[z306,z7,z2,z3,z121,z5])],[(0,[z337,z2,z13,z3,z4,z5]),(0,[z0,z2,z3,z4,z235,z5])],[(0,[z7,z2,z3,z4,z942,z5]),(0,[z943,z7,z2,z3,z4,z5])],[(0,[z7,z3,z4,z315,z5,z28]),(0,[z530,z7,z2,z55,z4,z5]),(0,[z944,z7,z2,z3,z4,z5])],[(0,[z7,z2,z209,z3,z276,z5]),(0,[z7,z2,z13,z3,z4,z50]),(0,[z945,z7,z2,z13,z4,z5]),(0,[z7,z2,z13,z3,z12,z5]),(0,[z99,z7,z3,z4,z5,z28]),(0,[z188,z946,z2,z3,z4,z5]),(0,[z39,z7,z56,z3,z4,z5]),(0,[z862,z7,z2,z3,z4,z5])],[(0,[z7,z2,z55,z4,z60,z5]),(0,[z0,z7,z2,z3,z947,z5]),(0,[z0,z7,z948,z3,z4,z5]),(0,[z7,z2,z3,z949,z4,z5]),(0,[z93,z7,z2,z3,z4,z166])],[(0,[z7,z645,z3,z4,z5,z28]),(0,[z7,z2,z3,z66,z251,z28]),(0,[z950,z0,z7,z2,z3,z4])],[(0,[z0,z7,z951,z3,z4,z5]),(0,[z329,z7,z2,z3,z12,z5])],[(0,[z952,z7,z2,z3,z4,z5])],[(1,[z93,z7,z2,z55,z4]),(0,[z7,z2,z408,z4,z5,z28])],[(1,[z396,z2,z3,z4,z5]),(0,[z24,z7,z2,z344,z4,z5])],[(0,[z52,z7,z2,z3,z953,z5]),(0,[z954,z7,z2,z3,z4,z28]),(0,[z0,z7,z2,z3,z475,z5])],[(0,[z24,z7,z2,z955,z4,z5]),(0,[z7,z2,z107,z344,z4,z5]),(0,[z0,z2,z3,z130,z296,z5])],[(0,[z0,z2,z3,z4,z956,z5]),(0,[z232,z0,z7,z3,z60,z5]),(0,[z433,z0,z7,z3,z62,z4]),(0,[z957,z0,z7,z56,z3,z4])],[(0,[z7,z2,z12,z4,z104,z5])],[(0,[z958,z7,z2,z3,z4,z5]),(0,[z7,z2,z959,z3,z4,z5])],[(0,[z188,z7,z2,z3,z4,z69]),(0,[z24,z7,z2,z26,z66,z4]),(0,[z129,z7,z2,z3,z16,z5]),(0,[z7,z56,z2,z3,z131,z28]),(0,[z35,z7,z3,z4,z150,z5]),(0,[z0,z7,z56,z3,z4,z150]),(0,[z202,z0,z43,z2,z4,z5]),(0,[z7,z2,z3,z960,z4,z5]),(0,[z0,z961,z2,z3,z4,z5]),(0,[z962,z7,z2,z3,z4,z5])],[(0,[z0,z7,z2,z3,z4,z938]),(0,[z7,z2,z3,z4,z5,z963])],[(0,[z0,z7,z2,z3,z964,z5]),(0,[z52,z7,z2,z3,z743,z5]),(0,[z7,z2,z711,z4,z5,z28]),(0,[z35,z7,z54,z3,z4,z5]),(0,[z8,z350,z0,z2,z3,z5]),(0,[z965,z113,z7,z2,z4,z5]),(0,[z966,z7,z2,z3,z4,z5]),(1,[z65,z84,z0,z2,z5])],[(0,[z7,z2,z3,z4,z238,z5]),(0,[z967,z7,z2,z3,z4,z5])],[(0,[z108,z0,z337,z2,z3,z4])],[(0,[z7,z2,z3,z968,z4,z5]),(0,[z0,z7,z56,z3,z4,z969])],[(0,[z52,z7,z78,z3,z4,z5])],[(0,[z202,z24,z7,z2,z4,z5]),(0,[z7,z2,z970,z3,z4,z5]),(0,[z65,z7,z2,z55,z4,z5]),(0,[z7,z971,z2,z3,z12,z5]),(0,[z7,z2,z3,z12,z166,z5]),(0,[z17,z7,z2,z3,z387,z5]),(0,[z7,z2,z3,z4,z972,z5]),(0,[z61,z0,z2,z3,z473,z4])],[(0,[z24,z7,z404,z3,z4,z5]),(0,[z7,z2,z3,z973,z4,z5]),(0,[z7,z2,z3,z4,z5,z974]),(0,[z7,z2,z3,z4,z975,z5])],[(0,[z178,z7,z2,z26,z4,z5])],[(1,[z108,z7,z2,z3,z12]),(0,[z806,z30,z2,z289,z4,z5])],[(0,[z0,z7,z3,z4,z976,z69])],[(0,[z7,z2,z977,z3,z4,z526])]],
   [[(0,[z7,z2,z3,z4,z5,z137]),(0,[z0,z7,z3,z4,z978,z5])],[(0,[z0,z7,z3,z4,z976,z5]),(0,[z979,z7,z2,z3,z4,z5]),(0,[z0,z7,z3,z4,z980,z5]),(0,[z99,z317,z7,z3,z4,z5])],[(0,[z17,z7,z981,z3,z4,z5])],[(0,[z68,z2,z3,z4,z496,z5]),(0,[z44,z11,z2,z3,z4,z5]),(0,[z0,z54,z3,z4,z148,z5])],[],[(0,[z24,z7,z2,z26,z4,z145]),(0,[z43,z7,z2,z3,z214,z4]),(0,[z982,z0,z2,z3,z4,z5])],[(0,[z68,z946,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z983,z28]),(0,[z17,z43,z2,z3,z4,z245]),(0,[z984,z7,z2,z3,z4,z5])],[(0,[z24,z2,z3,z130,z4,z5]),(0,[z7,z2,z3,z4,z985,z5])],[(0,[z0,z43,z2,z3,z4,z595]),(0,[z7,z341,z2,z3,z4,z5]),(0,[z0,z986,z2,z3,z4,z5]),(0,[z7,z2,z3,z12,z170,z5]),(0,[z291,z0,z2,z3,z4,z5]),(0,[z232,z191,z0,z7,z3,z5]),(0,[z0,z7,z56,z987,z3,z4]),(0,[z0,z988,z7,z2,z3,z4])],[(0,[z7,z2,z989,z3,z4,z5]),(0,[z7,z2,z3,z4,z50,z28]),(0,[z172,z0,z161,z2,z3,z5])],[(0,[z433,z7,z2,z3,z16,z4]),(0,[z0,z7,z2,z4,z990,z5])],[(0,[z17,z7,z2,z3,z4,z263]),(0,[z17,z44,z2,z3,z4,z5]),(0,[z0,z196,z2,z26,z3,z4])],[(0,[z0,z7,z78,z3,z4,z5]),(0,[z52,z7,z2,z55,z4,z5]),(0,[z133,z7,z56,z3,z4,z28])],[(0,[z321,z2,z991,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z992]),(0,[z993,z7,z2,z13,z3,z4]),(0,[z172,z0,z2,z4,z173,z5])],[(0,[z43,z7,z2,z3,z12,z4]),(0,[z7,z2,z3,z102,z473,z4]),(0,[z7,z994,z2,z3,z4,z5]),(0,[z7,z2,z3,z66,z166,z251])],[(0,[z7,z2,z3,z4,z865,z28]),(0,[z7,z2,z26,z4,z145,z28]),(0,[z995,z7,z2,z3,z4,z5]),(0,[z996,z7,z2,z3,z4,z5])],[(0,[z997,z7,z2,z3,z4,z176])],[(0,[z24,z7,z2,z4,z173,z5]),(0,[z89,z7,z2,z13,z4,z5]),(0,[z65,z7,z2,z194,z4,z5]),(0,[z395,z7,z2,z3,z4,z50])],[(0,[z7,z2,z998,z3,z4,z5]),(0,[z25,z7,z2,z3,z4,z79])],[(0,[z0,z7,z55,z4,z150,z5]),(0,[z0,z30,z2,z265,z4,z5]),(0,[z0,z7,z2,z999,z4,z5]),(0,[z7,z3,z4,z238,z318,z5])],[(0,[z7,z1000,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z1001,z5]),(0,[z1002,z7,z3,z4,z712,z5])],[(0,[z7,z2,z3,z484,z4,z5]),(0,[z2,z13,z3,z4,z256,z5]),(0,[z7,z2,z55,z4,z150,z5]),(0,[z7,z2,z3,z4,z5,z1003]),(0,[z202,z0,z7,z2,z15,z4]),(0,[z0,z7,z1004,z3,z4,z5]),(0,[z368,z9,z7,z2,z3,z4])],[(0,[z44,z2,z3,z16,z4,z5]),(0,[z99,z0,z7,z3,z4,z14])],[(0,[z24,z7,z2,z1005,z4,z5]),(0,[z7,z2,z3,z12,z5,z251]),(0,[z7,z2,z3,z4,z1006,z5])],[(0,[z0,z196,z2,z3,z4,z28])],[(0,[z230,z492,z2,z3,z4,z5]),(0,[z38,z0,z7,z2,z400,z3])],[(0,[z38,z7,z2,z13,z3,z4]),(0,[z7,z2,z3,z4,z1007,z5]),(0,[z7,z149,z2,z3,z4,z28]),(0,[z0,z3,z4,z234,z18,z5])],[(1,[z44,z54,z3,z4,z5]),(0,[z7,z2,z3,z4,z1008,z5]),(0,[z1009,z7,z2,z3,z4,z5])],[(0,[z0,z7,z56,z2,z3,z12]),(0,[z0,z43,z2,z1010,z3,z4]),(0,[z0,z7,z2,z3,z296,z5]),(0,[z84,z99,z0,z3,z4,z5])],[(0,[z7,z2,z498,z3,z4,z5]),(0,[z7,z2,z276,z4,z164,z5]),(0,[z1011,z7,z2,z3,z4,z5]),(0,[z8,z350,z0,z3,z4,z5])],[(0,[z1012,z0,z7,z2,z3,z4]),(0,[z232,z191,z0,z141,z3,z5])],[(0,[z278,z7,z364,z3,z4,z5]),(0,[z24,z7,z2,z3,z4,z336]),(0,[z24,z7,z2,z3,z484,z5]),(0,[z24,z196,z2,z3,z4,z5]),(0,[z0,z7,z2,z55,z4,z5]),(0,[z7,z2,z498,z3,z66,z5]),(0,[z7,z2,z3,z128,z481,z5]),(0,[z43,z7,z2,z55,z3,z4]),(0,[z17,z7,z2,z4,z205,z5]),(0,[z25,z7,z2,z3,z128,z240])]],
   [[(0,[z93,z7,z2,z3,z4,z176]),(0,[z43,z2,z3,z4,z245,z28]),(0,[z0,z1013,z2,z3,z4,z5])],[(0,[z2,z13,z3,z4,z148,z5]),(0,[z1014,z7,z2,z3,z4,z5]),(0,[z1015,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z16,z1016,z5]),(0,[z0,z47,z180,z3,z4,z5]),(0,[z61,z0,z2,z293,z4,z5]),(0,[z1017,z7,z2,z3,z4,z5]),(1,[z0,z7,z2,z83,z66]),(0,[z7,z3,z4,z234,z419,z5])],[(0,[z24,z126,z2,z3,z4,z5]),(0,[z7,z2,z26,z3,z12,z5])],[(0,[z0,z7,z2,z3,z4,z1018])],[(0,[z7,z1019,z2,z3,z4,z5]),(0,[z93,z196,z2,z3,z4,z28]),(0,[z0,z43,z2,z3,z4,z148]),(0,[z1020,z0,z141,z3,z4,z5]),(0,[z1021,z0,z7,z2,z3,z5])],[(0,[z7,z2,z3,z16,z4,z394])],[(0,[z0,z7,z2,z1022,z4,z5]),(0,[z1023,z7,z2,z3,z4,z79])],[(0,[z0,z7,z2,z3,z352,z5]),(0,[z330,z7,z2,z3,z4,z5]),(0,[z61,z2,z13,z63,z4,z5]),(0,[z61,z72,z0,z7,z4,z5]),(0,[z0,z7,z2,z3,z1024,z5]),(0,[z0,z7,z2,z26,z121,z145])],[(0,[z85,z7,z2,z55,z4,z28]),(0,[z7,z1025,z2,z3,z4,z5]),(0,[z0,z2,z3,z265,z4,z5]),(0,[z914,z7,z2,z3,z473,z4]),(0,[z1026,z7,z2,z3,z4,z5]),(0,[z529,z81,z2,z3,z4,z5])],[(0,[z329,z7,z224,z3,z4,z5]),(0,[z7,z780,z3,z16,z4,z5]),(0,[z0,z7,z2,z3,z281,z5])],[(0,[z68,z2,z3,z4,z148,z5]),(0,[z230,z321,z2,z3,z4,z69]),(0,[z7,z2,z3,z4,z5,z1027]),(0,[z0,z7,z4,z104,z150,z5]),(0,[z350,z0,z94,z7,z3,z5])],[(0,[z278,z7,z56,z3,z4,z28]),(0,[z7,z2,z1028,z3,z4,z5]),(0,[z7,z2,z3,z4,z1029,z5]),(0,[z7,z2,z55,z4,z10,z5]),(0,[z93,z7,z2,z55,z4,z5]),(0,[z202,z0,z180,z2,z4,z5]),(0,[z433,z7,z2,z3,z102,z4])],[(0,[z275,z7,z2,z3,z1030,z5]),(0,[z7,z2,z3,z66,z4,z649]),(1,[z2,z3,z12,z148,z5]),(0,[z93,z0,z7,z2,z55,z4]),(0,[z1031,z7,z2,z3,z4,z5])],[(0,[z230,z321,z2,z3,z4,z5]),(0,[z0,z593,z2,z3,z4,z5]),(0,[z7,z2,z141,z3,z12,z5]),(0,[z108,z7,z149,z3,z4,z28]),(0,[z108,z2,z3,z4,z148,z28]),(0,[z35,z44,z2,z3,z4,z5])],[(0,[z7,z1032,z2,z3,z4,z5]),(0,[z65,z0,z7,z2,z1033,z5]),(0,[z129,z0,z7,z2,z3,z5])],[(0,[z7,z2,z3,z842,z5,z28]),(0,[z7,z2,z3,z1034,z4,z5]),(0,[z0,z7,z2,z3,z162,z5])],[(0,[z24,z7,z2,z3,z4,z69]),(0,[z586,z7,z2,z3,z4,z5]),(0,[z8,z2,z3,z482,z10,z5]),(0,[z1035,z7,z2,z3,z4,z5]),(0,[z172,z82,z0,z2,z3,z4])],[(0,[z937,z7,z2,z3,z4,z5]),(0,[z2,z3,z4,z256,z5,z28])],[(0,[z7,z2,z3,z4,z496,z5]),(0,[z589,z0,z7,z2,z3,z4]),(0,[z0,z367,z2,z3,z4,z5]),(0,[z7,z2,z3,z12,z4,z5]),(0,[z17,z7,z2,z3,z4,z1036])],[(0,[z24,z7,z2,z3,z4,z5]),(0,[z7,z2,z55,z1037,z4,z5]),(0,[z1038,z7,z2,z3,z4,z5]),(0,[z1039,z7,z2,z3,z4,z5])],[(0,[z7,z2,z1040,z3,z4,z5]),(0,[z0,z1041,z2,z3,z4,z5]),(0,[z529,z7,z53,z3,z4,z5]),(0,[z0,z126,z2,z83,z4,z5])],[(0,[z7,z2,z107,z3,z4,z5]),(0,[z1042,z0,z7,z3,z4,z5]),(0,[z7,z2,z209,z3,z311,z5]),(0,[z7,z2,z3,z1043,z4,z5]),(0,[z0,z7,z2,z3,z729,z5]),(0,[z65,z99,z0,z7,z4,z5])],[(0,[z7,z2,z3,z913,z5,z28]),(0,[z0,z1044,z180,z3,z4,z5])],[(0,[z52,z7,z2,z15,z3,z4]),(0,[z7,z2,z3,z4,z1045,z5])],[(0,[z7,z2,z3,z1046,z4,z5]),(0,[z7,z2,z3,z1047,z4,z5]),(0,[z82,z0,z2,z3,z4,z235])],[(0,[z93,z7,z2,z3,z4,z28]),(0,[z1048,z7,z2,z3,z4,z5]),(0,[z65,z317,z7,z2,z100,z5])],[],[(1,[z93,z7,z2,z3,z12]),(0,[z7,z2,z55,z4,z5,z904]),(0,[z29,z61,z0,z2,z63,z5]),(0,[z43,z7,z2,z3,z4,z496])],[(0,[z0,z43,z2,z1049,z3,z4])],[(0,[z7,z2,z1050,z3,z4,z5])],[(0,[z179,z0,z7,z2,z4,z1051])]],
   [[(1,[z7,z2,z3,z12,z5]),(0,[z7,z2,z55,z55,z4,z5]),(0,[z694,z7,z3,z4,z315,z5]),(0,[z133,z0,z7,z768,z4,z5]),(0,[z291,z0,z2,z3,z280,z4])],[(0,[z0,z2,z3,z1052,z4,z5]),(0,[z350,z0,z7,z3,z4,z5]),(0,[z0,z43,z2,z3,z4,z1053])],[(0,[z1054,z7,z2,z3,z4,z50])],[(0,[z24,z7,z2,z3,z4,z411]),(0,[z7,z2,z3,z279,z312,z5]),(0,[z7,z2,z3,z4,z1055,z28])],[(0,[z7,z2,z3,z1056,z4,z5]),(0,[z7,z780,z3,z4,z5,z28]),(0,[z0,z261,z141,z3,z4,z5]),(0,[z0,z2,z3,z4,z170,z1057]),(0,[z7,z2,z1058,z3,z4,z5])],[(0,[z0,z7,z2,z3,z4,z77]),(0,[z350,z24,z7,z3,z4,z5]),(0,[z191,z0,z3,z1059,z4,z5])],[(0,[z1060,z7,z890,z3,z4,z5]),(0,[z0,z7,z2,z3,z1061,z5]),(0,[z433,z0,z7,z2,z3,z4]),(0,[z0,z7,z2,z83,z4,z5])],[(0,[z1062,z7,z2,z3,z16,z4]),(0,[z0,z7,z1063,z3,z4,z5]),(0,[z7,z2,z3,z4,z80,z413]),(0,[z7,z2,z3,z4,z5,z1064])],[(0,[z1065,z7,z2,z3,z4,z5])],[(0,[z277,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z244,z5,z28])],[],[(0,[z186,z7,z2,z55,z4,z5]),(0,[z17,z7,z3,z4,z115,z5]),(0,[z0,z7,z2,z15,z3,z4])],[(0,[z93,z7,z3,z4,z60,z28]),(0,[z17,z7,z2,z55,z4,z28]),(0,[z0,z196,z2,z3,z4,z451]),(0,[z0,z7,z2,z3,z473,z387]),(0,[z1066,z0,z43,z2,z3,z4]),(0,[z133,z7,z292,z134,z4,z5]),(0,[z1067,z7,z2,z3,z4,z5]),(0,[z0,z7,z3,z255,z4,z50])],[(0,[z489,z7,z2,z3,z4,z5]),(0,[z24,z7,z160,z3,z4,z5]),(0,[z8,z2,z3,z16,z10,z5]),(0,[z1068,z0,z7,z2,z4,z5])],[(0,[z7,z2,z3,z121,z16,z5]),(0,[z85,z7,z2,z3,z12,z5]),(0,[z7,z2,z3,z255,z12,z5])],[(0,[z1069,z7,z2,z3,z4,z5]),(0,[z1070,z0,z7,z2,z3,z4])],[(0,[z1071,z7,z2,z3,z4,z5]),(0,[z113,z172,z0,z2,z4,z5])],[(0,[z24,z7,z2,z4,z596,z5]),(0,[z7,z2,z1072,z3,z4,z5])],[(0,[z24,z565,z2,z3,z4,z5]),(0,[z7,z2,z3,z296,z5,z28]),(0,[z7,z2,z3,z4,z1073,z5])],[(0,[z7,z2,z3,z1074,z4,z5]),(0,[z0,z7,z1075,z3,z4,z5])],[(0,[z7,z2,z3,z1076,z4,z5]),(0,[z7,z2,z3,z4,z451,z526]),(0,[z898,z2,z3,z16,z4,z5]),(0,[z7,z2,z3,z12,z5,z737]),(0,[z7,z56,z2,z4,z104,z28]),(0,[z8,z0,z1077,z2,z3,z5]),(0,[z1078,z7,z2,z3,z4,z5]),(0,[z179,z0,z7,z2,z3,z67])],[],[(0,[z52,z9,z7,z2,z3,z4]),(0,[z129,z133,z0,z7,z3,z5])],[(0,[z0,z1079,z2,z3,z4,z5]),(0,[z0,z7,z2,z3,z121,z5])],[(0,[z1080,z7,z2,z3,z4,z5]),(0,[z24,z2,z3,z4,z578,z5]),(0,[z129,z7,z2,z3,z292,z5]),(0,[z7,z2,z1081,z3,z4,z5])],[(0,[z17,z7,z2,z3,z1082,z5]),(0,[z0,z7,z2,z4,z1051,z145])],[(0,[z7,z149,z3,z16,z4,z5]),(0,[z0,z7,z2,z1083,z4,z5]),(0,[z0,z7,z2,z4,z729,z5])],[(0,[z7,z2,z3,z128,z5,z79]),(0,[z29,z0,z7,z2,z3,z473]),(0,[z1084,z7,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z1085,z5])],[(0,[z52,z7,z3,z4,z318,z5]),(0,[z132,z0,z2,z95,z4,z5]),(0,[z1086,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z1087,z4,z5])],[(0,[z7,z2,z3,z4,z1088,z5]),(1,[z7,z2,z3,z4,z137]),(1,[z0,z7,z2,z3,z475])],[(0,[z1089,z7,z2,z3,z16,z5]),(0,[z7,z56,z390,z3,z4,z57])],[]],
   [[(0,[z7,z2,z3,z844,z5,z176]),(0,[z0,z7,z54,z55,z4,z5])],[(0,[z44,z2,z3,z12,z5,z28]),(0,[z84,z2,z3,z4,z238,z5])],[(0,[z230,z7,z2,z55,z4,z5]),(0,[z232,z191,z0,z2,z3,z5]),(0,[z1090,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z128,z12,z5]),(0,[z0,z7,z2,z26,z67,z4])],[],[(0,[z93,z7,z2,z3,z131,z28])],[],[],[(0,[z1091,z7,z2,z3,z4,z5]),(0,[z8,z0,z2,z3,z4,z80]),(0,[z1092,z7,z2,z3,z4,z5])],[(0,[z275,z7,z2,z498,z4,z5]),(0,[z52,z7,z2,z3,z1030,z5]),(0,[z65,z0,z7,z2,z3,z14])],[(0,[z657,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z26,z4,z176]),(0,[z0,z7,z2,z3,z1093,z5]),(0,[z7,z2,z1094,z3,z4,z5])],[(0,[z7,z11,z3,z1095,z4,z5]),(0,[z0,z2,z3,z4,z1096,z5]),(0,[z44,z2,z13,z3,z4,z5]),(0,[z35,z7,z780,z3,z4,z5]),(0,[z85,z7,z2,z3,z4,z137])],[(0,[z7,z2,z3,z16,z4,z69]),(0,[z275,z7,z2,z26,z4,z5]),(0,[z0,z7,z2,z669,z4,z5]),(0,[z179,z7,z2,z16,z4,z164]),(0,[z0,z2,z3,z4,z1097,z5]),(0,[z91,z113,z0,z7,z3,z5])],[(0,[z7,z56,z141,z3,z4,z28]),(0,[z91,z113,z0,z7,z4,z5])],[(0,[z7,z421,z2,z3,z12,z5]),(0,[z0,z7,z2,z1098,z4,z5]),(0,[z24,z7,z2,z528,z4,z5]),(0,[z898,z2,z3,z4,z5,z28]),(0,[z395,z2,z3,z4,z235,z5])],[(0,[z7,z2,z3,z16,z4,z5]),(0,[z1099,z7,z2,z3,z4,z5]),(0,[z52,z7,z3,z4,z234,z5]),(0,[z0,z7,z3,z4,z318,z5]),(0,[z1100,z0,z7,z2,z4,z5])],[(0,[z0,z7,z56,z3,z4,z377]),(0,[z329,z108,z7,z2,z3,z4]),(0,[z65,z7,z2,z238,z100,z5])],[(0,[z0,z1101,z2,z3,z4,z5]),(0,[z82,z7,z2,z13,z3,z4]),(0,[z17,z7,z2,z3,z12,z5]),(0,[z17,z7,z2,z3,z4,z50]),(0,[z0,z126,z3,z4,z234,z5])],[(0,[z2,z3,z4,z148,z69,z28]),(0,[z17,z7,z56,z3,z4,z57]),(0,[z350,z0,z3,z95,z4,z5])],[(0,[z24,z7,z3,z4,z150,z5]),(0,[z1102,z7,z2,z3,z4,z5])],[(0,[z0,z47,z3,z4,z1103,z5])],[(0,[z24,z7,z2,z400,z3,z5]),(0,[z24,z7,z54,z3,z4,z5]),(0,[z232,z7,z2,z107,z3,z5]),(0,[z1104,z7,z2,z3,z4,z5])],[(0,[z91,z0,z1105,z7,z3,z5]),(0,[z1106,z7,z2,z3,z4,z5])],[(0,[z7,z2,z107,z400,z3,z5]),(0,[z0,z7,z2,z26,z67,z145])],[(0,[z7,z2,z3,z1107,z4,z5]),(0,[z7,z2,z4,z219,z5,z28])],[(0,[z0,z2,z3,z4,z170,z69]),(0,[z291,z52,z2,z3,z4,z5]),(0,[z17,z81,z2,z3,z4,z5]),(0,[z601,z7,z56,z3,z4,z57]),(0,[z179,z7,z2,z4,z164,z146])],[(0,[z129,z17,z7,z2,z3,z5]),(0,[z1108,z7,z2,z3,z4,z5]),(0,[z30,z1019,z2,z289,z4,z5]),(0,[z1109,z0,z7,z2,z3,z4])],[(0,[z0,z7,z3,z4,z747,z5]),(0,[z0,z7,z2,z3,z1110,z5]),(0,[z0,z2,z3,z1111,z4,z5])],[(0,[z2,z3,z4,z760,z5,z28]),(0,[z7,z1112,z2,z55,z4,z5])],[(0,[z35,z7,z2,z3,z4,z649]),(1,[z7,z2,z55,z131,z5]),(0,[z0,z1113,z2,z3,z4,z5])],[(0,[z8,z0,z2,z3,z1033,z5]),(0,[z7,z2,z3,z4,z5,z1114])],[(0,[z7,z2,z289,z3,z12,z5]),(0,[z330,z7,z2,z26,z4,z5]),(0,[z125,z7,z218,z3,z4,z5])]],
   [[(0,[z0,z2,z3,z4,z50,z235])],[(1,[z7,z54,z3,z12,z5]),(0,[z61,z0,z2,z63,z4,z5]),(0,[z0,z7,z2,z3,z4,z1115]),(0,[z1116,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z14,z28]),(0,[z7,z2,z3,z106,z12,z5]),(0,[z0,z7,z3,z4,z234,z5])],[(0,[z24,z7,z2,z4,z146,z5]),(0,[z1062,z0,z7,z2,z3,z4]),(0,[z43,z7,z2,z55,z4,z28]),(0,[z7,z2,z1117,z55,z4,z5]),(0,[z0,z7,z26,z4,z115,z145]),(0,[z7,z3,z4,z115,z326,z5])],[],[(0,[z7,z225,z2,z55,z4,z5]),(1,[z7,z56,z2,z55,z4]),(0,[z17,z7,z53,z3,z4,z5])],[(0,[z0,z1118,z2,z3,z4,z5])],[],[(0,[z24,z7,z2,z498,z4,z5])],[(0,[z8,z0,z2,z3,z189,z5]),(0,[z7,z2,z3,z4,z482,z80])],[(0,[z462,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z387,z16,z5]),(0,[z7,z2,z1119,z3,z4,z5]),(0,[z0,z7,z2,z3,z66,z618]),(0,[z0,z7,z2,z3,z128,z475])],[(0,[z24,z7,z2,z26,z4,z5]),(0,[z1120,z7,z2,z3,z4,z5]),(0,[z17,z7,z2,z3,z122,z5]),(0,[z923,z7,z2,z3,z4,z5]),(0,[z172,z2,z3,z4,z243,z5])],[(0,[z93,z337,z2,z3,z4,z28]),(0,[z350,z17,z7,z3,z4,z5]),(0,[z108,z7,z2,z3,z214,z4])],[(0,[z7,z2,z3,z16,z311,z5]),(0,[z7,z56,z3,z255,z4,z28]),(0,[z7,z2,z55,z4,z5,z251]),(0,[z0,z7,z2,z3,z4,z1121])],[(0,[z7,z2,z55,z114,z4,z5]),(0,[z17,z7,z2,z3,z4,z137]),(0,[z133,z291,z0,z3,z4,z5])],[(0,[z0,z7,z2,z3,z1122,z5]),(0,[z17,z7,z2,z3,z4,z1123]),(0,[z0,z7,z2,z3,z131,z5]),(0,[z1124,z7,z2,z3,z4,z28]),(0,[z0,z160,z3,z4,z170,z5]),(0,[z0,z1125,z2,z3,z4,z5])],[(0,[z7,z3,z4,z1126,z5,z28]),(0,[z72,z433,z0,z7,z3,z4]),(0,[z179,z0,z81,z2,z3,z4])],[(0,[z24,z7,z2,z3,z473,z4]),(0,[z7,z2,z55,z66,z4,z5]),(0,[z433,z17,z7,z2,z3,z4]),(0,[z0,z7,z2,z3,z4,z1127]),(0,[z0,z7,z3,z67,z115,z5])],[(0,[z7,z725,z3,z4,z5,z28]),(0,[z1128,z7,z2,z3,z4,z5])],[(0,[z0,z7,z2,z3,z454,z5]),(0,[z0,z7,z2,z4,z1129,z5]),(0,[z0,z7,z2,z729,z100,z5])],[(0,[z0,z7,z2,z3,z4,z264]),(0,[z0,z7,z225,z97,z4,z5])],[(0,[z7,z2,z13,z26,z4,z145]),(0,[z108,z7,z2,z3,z12,z4]),(0,[z0,z7,z1130,z3,z4,z5])],[(0,[z0,z7,z2,z1131,z4,z5])],[(0,[z7,z2,z3,z4,z424,z28]),(0,[z619,z7,z2,z3,z12,z5]),(0,[z125,z7,z2,z3,z66,z251])],[(0,[z0,z7,z2,z3,z1132,z4]),(0,[z0,z7,z2,z3,z1133,z5]),(0,[z1134,z0,z7,z2,z3,z4])],[(0,[z24,z43,z7,z2,z26,z4]),(0,[z0,z44,z2,z55,z4,z5]),(0,[z7,z2,z1135,z3,z4,z5]),(0,[z0,z7,z218,z3,z66,z4])],[(0,[z477,z7,z2,z3,z4,z5])],[(0,[z0,z7,z1136,z3,z4,z5]),(0,[z7,z2,z3,z4,z1137,z5]),(0,[z0,z7,z3,z460,z4,z5])],[(0,[z127,z7,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z1138,z5]),(0,[z7,z2,z3,z1139,z4,z5])],[(0,[z24,z7,z2,z3,z387,z5]),(0,[z7,z2,z15,z13,z3,z4]),(0,[z43,z47,z2,z3,z4,z28]),(0,[z0,z7,z2,z3,z4,z118]),(0,[z93,z0,z7,z1140,z3,z4])],[(0,[z321,z2,z3,z4,z148,z5]),(0,[z127,z7,z2,z3,z66,z5]),(0,[z52,z7,z2,z3,z166,z5]),(0,[z232,z202,z0,z7,z2,z5]),(0,[z350,z694,z7,z3,z4,z5]),(0,[z1141,z7,z2,z3,z4,z5])],[]],
   [[(0,[z0,z7,z2,z3,z1142,z5]),(0,[z1143,z0,z2,z3,z4,z5]),(0,[z2,z3,z4,z578,z5,z176]),(0,[z39,z7,z2,z344,z4,z5]),(0,[z1144,z0,z2,z3,z4,z5])],[(0,[z172,z52,z2,z3,z4,z5]),(0,[z0,z2,z289,z3,z473,z4])],[(0,[z433,z7,z2,z13,z3,z4]),(0,[z8,z2,z13,z3,z10,z5]),(0,[z7,z2,z55,z131,z4,z5]),(0,[z1145,z0,z2,z3,z4,z5])],[(0,[z1146,z7,z2,z3,z4,z5]),(0,[z52,z7,z2,z3,z128,z66]),(1,[z2,z55,z4,z148,z5]),(0,[z0,z7,z97,z4,z1147,z5])],[(0,[z1148,z7,z2,z3,z4,z5]),(0,[z1149,z7,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z1150,z5])],[(0,[z7,z3,z16,z4,z315,z5]),(0,[z65,z91,z133,z0,z7,z5])],[(0,[z396,z421,z2,z3,z4,z5]),(0,[z1151,z0,z7,z2,z4,z5]),(0,[z108,z7,z2,z55,z3,z4]),(0,[z81,z2,z3,z4,z5,z28]),(0,[z0,z7,z2,z15,z400,z3]),(0,[z91,z0,z7,z902,z3,z5]),(0,[z0,z7,z2,z3,z67,z5])],[(0,[z0,z7,z2,z1152,z3,z4]),(0,[z0,z43,z7,z2,z3,z12]),(0,[z0,z7,z1153,z3,z4,z5]),(0,[z179,z0,z7,z2,z648,z4]),(0,[z7,z2,z3,z1154,z4,z5])],[(0,[z24,z2,z3,z4,z18,z5]),(0,[z0,z7,z3,z4,z1126,z5]),(0,[z43,z7,z2,z3,z12,z5])],[(0,[z24,z7,z2,z1155,z4,z5])],[(0,[z7,z13,z3,z4,z318,z5])],[],[(0,[z0,z7,z2,z1156,z4,z5]),(0,[z1157,z7,z2,z55,z4,z5]),(0,[z202,z191,z0,z7,z4,z5]),(0,[z91,z0,z7,z3,z4,z50]),(0,[z668,z7,z2,z4,z173,z5])],[(0,[z0,z1158,z2,z3,z4,z5]),(0,[z196,z2,z3,z16,z4,z5]),(0,[z232,z7,z2,z3,z5,z28]),(0,[z0,z7,z56,z3,z4,z927]),(0,[z61,z0,z457,z2,z4,z5])],[(0,[z24,z7,z2,z3,z4,z263]),(0,[z24,z44,z2,z3,z4,z5]),(0,[z43,z341,z2,z3,z4,z245])],[(0,[z7,z2,z375,z3,z4,z5]),(0,[z7,z149,z13,z3,z4,z5]),(0,[z329,z93,z7,z2,z3,z4]),(1,[z91,z113,z0,z7,z5]),(0,[z0,z7,z3,z4,z60,z118]),(0,[z65,z84,z0,z2,z3,z5])],[(0,[z1159,z7,z2,z3,z16,z5]),(0,[z7,z1160,z2,z3,z4,z5]),(0,[z7,z2,z55,z3,z131,z5]),(0,[z0,z7,z2,z4,z1161,z5]),(0,[z65,z84,z0,z2,z4,z5])],[(0,[z8,z0,z274,z2,z3,z5])],[(0,[z1162,z7,z2,z13,z4,z5])],[(0,[z7,z1163,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z610,z5])],[(0,[z0,z7,z2,z4,z1164,z5]),(0,[z7,z2,z4,z205,z5,z28]),(0,[z0,z7,z2,z3,z475,z66])],[(0,[z7,z2,z105,z4,z5,z145]),(0,[z1165,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z263,z28]),(0,[z0,z7,z2,z154,z4,z5]),(0,[z0,z337,z2,z3,z4,z5]),(0,[z7,z2,z344,z784,z4,z5]),(0,[z0,z7,z2,z4,z80,z205]),(0,[z1166,z7,z2,z3,z4,z5]),(0,[z91,z172,z0,z2,z3,z5]),(0,[z853,z42,z7,z2,z3,z4])],[(0,[z7,z218,z3,z16,z4,z5])],[(0,[z91,z52,z7,z3,z92,z5]),(0,[z7,z2,z3,z292,z296,z5]),(0,[z1167,z7,z2,z3,z4,z5])],[(0,[z7,z2,z400,z3,z16,z5]),(0,[z0,z36,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z1168,z5])],[(0,[z7,z2,z3,z16,z1169,z5]),(0,[z172,z24,z2,z3,z4,z5]),(1,[z44,z2,z3,z12,z5]),(0,[z7,z2,z3,z12,z451,z5]),(0,[z25,z1170,z7,z2,z3,z128])],[],[(0,[z7,z2,z3,z4,z1171,z5]),(0,[z7,z4,z104,z150,z5,z28]),(0,[z0,z1172,z2,z3,z4,z5])],[(0,[z0,z7,z2,z494,z4,z5]),(0,[z9,z0,z7,z2,z4,z205])],[(0,[z1173,z0,z7,z2,z3,z5]),(0,[z1174,z0,z7,z2,z3,z66])],[(0,[z0,z43,z2,z3,z4,z69]),(0,[z129,z117,z7,z2,z3,z5]),(0,[z1175,z7,z2,z3,z4,z5])]],
   [[(0,[z7,z2,z3,z4,z1176,z28]),(0,[z91,z0,z7,z3,z50,z92])],[(0,[z7,z2,z13,z3,z4,z69]),(0,[z1177,z7,z2,z3,z4,z5]),(0,[z9,z7,z2,z3,z4,z482]),(1,[z0,z2,z3,z4,z356])],[(0,[z52,z196,z2,z3,z4,z5]),(0,[z7,z56,z2,z3,z214,z4]),(0,[z93,z0,z7,z1178,z3,z4]),(1,[z0,z7,z2,z4,z1051])],[(0,[z7,z2,z3,z16,z1179,z5]),(0,[z24,z7,z2,z4,z750,z5]),(0,[z0,z7,z2,z3,z4,z1180]),(0,[z108,z7,z2,z3,z4,z496])],[(0,[z7,z2,z13,z3,z4,z5]),(0,[z7,z2,z3,z4,z1181,z5])],[(0,[z7,z2,z3,z240,z4,z5]),(0,[z0,z43,z2,z3,z4,z356])],[(0,[z52,z126,z2,z3,z4,z5]),(0,[z0,z7,z1182,z3,z4,z5])],[(0,[z329,z7,z2,z3,z4,z5]),(0,[z1183,z7,z2,z3,z4,z5]),(0,[z530,z2,z3,z4,z148,z5]),(0,[z196,z2,z3,z4,z5,z28]),(0,[z1184,z0,z7,z2,z3,z5]),(0,[z0,z47,z261,z3,z4,z5]),(0,[z1185,z433,z7,z2,z3,z4])],[(0,[z0,z337,z3,z4,z60,z5])],[(0,[z179,z24,z7,z2,z4,z164]),(0,[z7,z2,z3,z12,z1186,z5]),(0,[z0,z7,z149,z3,z4,z28]),(0,[z7,z2,z3,z4,z5,z1187])],[(0,[z2,z3,z16,z4,z148,z5]),(0,[z7,z2,z55,z4,z5,z737]),(0,[z1188,z0,z43,z2,z3,z4])],[(0,[z229,z7,z2,z3,z4,z5]),(0,[z246,z7,z2,z3,z4,z5]),(0,[z52,z7,z2,z3,z1189,z5]),(0,[z7,z56,z2,z3,z12,z4]),(0,[z395,z7,z2,z4,z173,z5])],[(0,[z61,z17,z2,z63,z4,z5]),(0,[z1190,z7,z2,z3,z4,z5])],[(0,[z794,z7,z2,z3,z4,z5]),(0,[z7,z725,z13,z3,z4,z5]),(0,[z7,z2,z55,z4,z5,z245]),(0,[z1191,z0,z141,z3,z4,z5]),(0,[z246,z7,z2,z3,z66,z5]),(0,[z0,z7,z2,z4,z164,z1192])],[(0,[z7,z2,z3,z1193,z4,z5]),(0,[z7,z2,z55,z4,z5,z247]),(0,[z17,z2,z3,z4,z235,z5]),(0,[z7,z2,z400,z633,z3,z5]),(0,[z179,z0,z7,z2,z1194,z4]),(0,[z0,z1195,z2,z3,z4,z5])],[(0,[z7,z54,z2,z3,z12,z5]),(0,[z350,z0,z7,z4,z205,z5]),(0,[z790,z82,z7,z2,z3,z4]),(0,[z529,z7,z2,z26,z4,z145])],[(0,[z24,z7,z2,z1049,z4,z5]),(0,[z1196,z0,z7,z3,z4,z5])],[(0,[z91,z24,z7,z3,z92,z5]),(0,[z35,z898,z2,z3,z4,z5]),(0,[z7,z2,z3,z1197,z4,z5])],[(0,[z0,z1198,z2,z3,z4,z5]),(0,[z1199,z7,z2,z3,z4,z5]),(0,[z7,z2,z26,z194,z4,z5]),(0,[z0,z7,z2,z3,z4,z1200]),(0,[z8,z132,z0,z7,z2,z5]),(0,[z529,z7,z2,z4,z164,z5])],[(0,[z17,z7,z2,z3,z4,z213]),(0,[z7,z2,z3,z1201,z4,z5]),(0,[z7,z2,z3,z473,z614,z4]),(0,[z0,z7,z2,z3,z1202,z5]),(0,[z7,z2,z1203,z3,z4,z5])],[(0,[z52,z7,z2,z3,z4,z69]),(0,[z17,z7,z951,z3,z4,z5]),(0,[z7,z2,z3,z1204,z5,z251]),(0,[z0,z1205,z7,z2,z3,z4])],[(0,[z7,z11,z364,z3,z4,z5]),(0,[z52,z7,z2,z3,z1206,z5]),(0,[z7,z2,z1207,z3,z4,z5])],[(0,[z93,z2,z3,z4,z148,z28])],[(0,[z278,z7,z204,z3,z4,z5]),(0,[z0,z7,z2,z3,z1208,z5]),(0,[z7,z160,z13,z3,z4,z5])],[(0,[z0,z7,z2,z4,z164,z1209]),(0,[z7,z2,z3,z4,z1210,z5]),(0,[z7,z2,z3,z1211,z4,z5])],[(0,[z7,z1212,z2,z3,z4,z5]),(0,[z7,z2,z3,z214,z4,z5]),(0,[z52,z7,z2,z3,z66,z5])],[(0,[z84,z2,z3,z16,z4,z5]),(0,[z35,z7,z2,z187,z4,z5])],[(0,[z0,z43,z160,z3,z4,z5])],[(0,[z52,z7,z2,z3,z1213,z5])],[(0,[z52,z7,z2,z4,z104,z5]),(0,[z7,z2,z3,z4,z5,z1214])],[(0,[z24,z7,z2,z1215,z4,z5]),(0,[z443,z7,z2,z3,z4,z5]),(0,[z44,z7,z2,z55,z4,z5]),(0,[z17,z7,z2,z314,z4,z5]),(0,[z191,z107,z141,z3,z4,z5]),(0,[z1216,z7,z2,z3,z4,z5]),(0,[z1217,z0,z7,z2,z26,z4])],[(0,[z0,z7,z2,z3,z4,z1218]),(0,[z7,z2,z364,z3,z4,z5]),(0,[z0,z7,z2,z1219,z4,z5]),(0,[z0,z7,z2,z4,z1051,z5])]],
   [[(0,[z1220,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z12,z1221,z5]),(0,[z7,z2,z3,z4,z1222,z5])],[(0,[z24,z7,z2,z3,z4,z80]),(0,[z52,z2,z3,z4,z256,z5])],[(0,[z186,z7,z887,z3,z4,z5]),(0,[z7,z2,z3,z1223,z4,z5])],[(0,[z65,z7,z2,z3,z311,z5]),(0,[z7,z2,z3,z1224,z4,z5]),(0,[z25,z0,z196,z2,z3,z4])],[(0,[z278,z7,z464,z3,z4,z5]),(0,[z7,z2,z3,z4,z1225,z5]),(0,[z0,z43,z2,z3,z4,z1226]),(0,[z944,z7,z2,z3,z4,z14])],[(0,[z7,z2,z3,z4,z1057,z28]),(0,[z1227,z7,z2,z3,z4,z5])],[(0,[z52,z7,z2,z3,z4,z411]),(0,[z597,z2,z3,z4,z5,z79])],[(0,[z39,z7,z2,z3,z4,z5]),(0,[z1228,z7,z2,z13,z4,z5]),(0,[z291,z0,z97,z3,z4,z5])],[(0,[z7,z2,z3,z1229,z4,z5]),(0,[z0,z7,z3,z255,z1230,z5])],[(0,[z7,z2,z3,z16,z4,z263]),(0,[z7,z2,z3,z16,z4,z1231]),(0,[z0,z7,z2,z131,z104,z5]),(0,[z7,z2,z4,z482,z205,z5]),(0,[z126,z2,z3,z4,z419,z5])],[],[(0,[z1232,z7,z2,z3,z4,z5])],[(0,[z7,z2,z4,z104,z146,z5])],[(0,[z0,z7,z3,z4,z366,z5]),(0,[z1233,z7,z2,z3,z4,z28]),(0,[z565,z2,z3,z4,z5,z176]),(0,[z7,z2,z3,z1234,z4,z5]),(0,[z0,z7,z2,z3,z4,z356]),(0,[z133,z291,z0,z2,z4,z5]),(0,[z0,z7,z161,z3,z255,z5])],[(0,[z395,z7,z2,z3,z4,z5]),(0,[z24,z7,z3,z4,z115,z5]),(0,[z0,z7,z56,z3,z4,z1235])],[(0,[z1236,z0,z7,z2,z3,z4]),(0,[z0,z7,z2,z3,z4,z1237])],[(0,[z0,z7,z2,z4,z104,z5]),(0,[z7,z2,z3,z1204,z4,z5]),(0,[z52,z7,z160,z3,z4,z5]),(0,[z191,z141,z3,z4,z5,z28]),(0,[z44,z54,z3,z4,z5,z28]),(0,[z1238,z0,z2,z3,z4,z5]),(0,[z93,z0,z337,z3,z4,z60]),(0,[z7,z1239,z2,z3,z4,z5])],[(0,[z7,z2,z3,z12,z5,z145]),(0,[z72,z440,z7,z3,z4,z5]),(0,[z7,z2,z3,z4,z1240,z5])],[(0,[z44,z421,z2,z3,z4,z5]),(0,[z61,z52,z2,z63,z4,z5]),(0,[z17,z986,z2,z3,z4,z5]),(1,[z232,z191,z0,z3,z5]),(0,[z1241,z7,z2,z3,z4,z5])],[(0,[z7,z53,z13,z3,z4,z5])],[(0,[z0,z2,z3,z4,z256,z5]),(0,[z7,z2,z3,z4,z238,z14])],[(0,[z172,z0,z3,z255,z4,z5])],[(0,[z0,z7,z2,z3,z1242,z4]),(0,[z350,z7,z3,z16,z4,z5]),(0,[z7,z2,z3,z1243,z4,z5])],[(0,[z7,z2,z209,z3,z1204,z5]),(0,[z1244,z7,z2,z3,z4,z5]),(0,[z25,z0,z7,z2,z3,z1245])],[],[(0,[z0,z7,z2,z3,z4,z1246]),(0,[z0,z2,z3,z131,z148,z5]),(0,[z1247,z7,z2,z3,z4,z5]),(0,[z39,z7,z3,z4,z60,z5]),(0,[z7,z2,z3,z4,z609,z5])],[(0,[z232,z52,z7,z2,z3,z5]),(0,[z85,z7,z2,z4,z104,z28]),(0,[z132,z7,z2,z4,z5,z28]),(0,[z7,z2,z3,z1142,z5,z28])],[(0,[z7,z2,z3,z4,z145,z79]),(0,[z7,z2,z3,z1248,z4,z5])],[(1,[z7,z149,z3,z4,z28]),(0,[z29,z61,z0,z2,z4,z5])],[(0,[z0,z7,z2,z3,z679,z4]),(0,[z17,z7,z2,z3,z4,z860]),(0,[z1249,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z26,z67,z5])],[(0,[z529,z7,z2,z3,z4,z5]),(0,[z133,z7,z2,z55,z4,z5]),(0,[z91,z7,z56,z3,z4,z28]),(0,[z0,z7,z3,z4,z1250,z5])],[(0,[z179,z0,z196,z2,z3,z4])]],
   [[(0,[z1251,z0,z7,z2,z3,z5]),(0,[z0,z2,z3,z4,z148,z5]),(0,[z7,z2,z97,z55,z4,z5]),(0,[z17,z376,z2,z3,z4,z5]),(0,[z0,z7,z149,z3,z4,z5]),(0,[z29,z0,z7,z3,z62,z5]),(0,[z0,z7,z1252,z3,z4,z5])],[(0,[z1253,z7,z2,z3,z4,z5]),(0,[z0,z7,z56,z3,z1189,z4])],[(0,[z196,z2,z13,z3,z4,z5])],[],[(0,[z0,z7,z2,z3,z4,z1254]),(0,[z1255,z0,z7,z2,z3,z5])],[(0,[z0,z7,z2,z4,z1256,z5])],[(0,[z24,z7,z2,z3,z4,z811]),(0,[z72,z24,z7,z3,z4,z5]),(0,[z329,z7,z3,z4,z150,z5]),(0,[z17,z7,z2,z3,z296,z5]),(0,[z0,z7,z1257,z3,z4,z5])],[(0,[z68,z7,z2,z55,z4,z5]),(0,[z7,z2,z1258,z3,z16,z5]),(0,[z17,z7,z2,z344,z4,z5]),(0,[z787,z7,z2,z15,z3,z4]),(0,[z7,z2,z1259,z3,z4,z5]),(0,[z0,z2,z3,z4,z1260,z5])],[(1,[z7,z2,z3,z484,z5]),(0,[z7,z2,z3,z4,z1261,z28]),(0,[z329,z7,z54,z3,z4,z5]),(0,[z0,z81,z2,z26,z3,z4]),(0,[z529,z2,z3,z4,z256,z5])],[(0,[z1262,z0,z7,z2,z3,z4]),(0,[z25,z52,z7,z2,z3,z128]),(0,[z133,z0,z7,z74,z4,z5]),(0,[z0,z81,z53,z3,z4,z5])],[(0,[z7,z2,z13,z3,z1263,z4]),(0,[z108,z7,z2,z55,z4,z28]),(0,[z1264,z7,z2,z3,z4,z5]),(0,[z0,z7,z56,z437,z3,z4])],[(0,[z1265,z7,z3,z1095,z4,z5]),(0,[z7,z2,z3,z12,z5,z899]),(0,[z7,z2,z3,z4,z1266,z5]),(0,[z0,z7,z2,z3,z1267,z4])],[(0,[z7,z218,z13,z3,z4,z5]),(0,[z232,z0,z43,z2,z3,z5]),(0,[z0,z7,z1268,z3,z4,z5])],[(0,[z7,z2,z3,z4,z69,z28]),(0,[z7,z2,z3,z4,z1269,z5]),(0,[z84,z0,z3,z4,z318,z5]),(0,[z958,z42,z7,z2,z3,z4])],[(0,[z1270,z342,z2,z3,z4,z5]),(0,[z65,z0,z7,z2,z100,z5])],[(0,[z0,z872,z2,z3,z4,z5]),(0,[z9,z17,z7,z2,z3,z4]),(0,[z1271,z7,z2,z3,z4,z5])],[(0,[z350,z7,z3,z4,z5,z28]),(0,[z108,z0,z2,z3,z4,z148]),(0,[z179,z17,z7,z2,z4,z164]),(0,[z0,z7,z2,z3,z4,z1272]),(0,[z1273,z0,z7,z2,z4,z5])],[(0,[z220,z7,z2,z3,z4,z263]),(0,[z7,z2,z3,z4,z5,z526]),(0,[z178,z7,z2,z3,z4,z176]),(0,[z7,z2,z3,z1274,z4,z5]),(0,[z7,z2,z55,z4,z104,z5])],[(0,[z625,z7,z2,z3,z4,z5])],[(0,[z232,z24,z7,z2,z3,z5]),(0,[z24,z2,z3,z4,z64,z5]),(0,[z1275,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z559,z4,z5]),(0,[z0,z7,z3,z4,z1276,z5]),(0,[z7,z2,z3,z4,z1277,z5])],[(0,[z116,z7,z2,z3,z16,z4]),(0,[z7,z2,z3,z1278,z4,z5]),(0,[z191,z38,z0,z141,z3,z4]),(0,[z7,z2,z3,z4,z826,z5])],[(0,[z43,z2,z3,z16,z4,z245])],[(0,[z52,z7,z2,z3,z1245,z5]),(0,[z52,z7,z3,z4,z150,z5]),(0,[z347,z2,z3,z4,z5,z28]),(0,[z1279,z7,z2,z3,z4,z5])],[(0,[z108,z24,z2,z3,z4,z170])],[(0,[z52,z7,z54,z3,z4,z5])],[(0,[z24,z7,z2,z3,z66,z251]),(0,[z7,z2,z3,z4,z5,z1280]),(0,[z1281,z7,z2,z3,z4,z5])],[(0,[z0,z7,z211,z3,z4,z5]),(0,[z29,z7,z2,z3,z16,z5]),(0,[z1282,z7,z2,z3,z4,z28]),(0,[z1283,z7,z2,z3,z4,z5]),(0,[z1284,z7,z2,z3,z4,z5])],[],[(0,[z0,z7,z2,z3,z4,z1285]),(0,[z0,z7,z2,z3,z1286,z5]),(0,[z7,z2,z3,z4,z326,z5]),(0,[z7,z371,z3,z1287,z4,z5]),(0,[z0,z7,z2,z3,z4,z1288])],[(0,[z52,z7,z3,z4,z1289,z5]),(0,[z178,z7,z2,z55,z4,z5]),(0,[z17,z7,z2,z4,z104,z28]),(0,[z7,z3,z102,z62,z4,z5]),(0,[z0,z7,z2,z1290,z4,z5])],[(0,[z278,z7,z2,z55,z4,z5]),(0,[z7,z2,z3,z4,z1291,z5]),(0,[z1292,z7,z2,z3,z4,z5]),(0,[z1293,z7,z2,z3,z4,z5])],[(0,[z17,z7,z2,z26,z4,z145]),(0,[z61,z0,z2,z387,z63,z5]),(0,[z61,z0,z2,z1294,z4,z5]),(0,[z7,z2,z1295,z3,z4,z5]),(0,[z1054,z7,z2,z3,z4,z5]),(0,[z99,z0,z7,z106,z4,z5])]],
   [[(0,[z9,z7,z2,z13,z3,z4]),(0,[z0,z7,z2,z3,z1296,z5])],[(0,[z7,z2,z13,z3,z473,z4]),(0,[z179,z7,z2,z13,z4,z164]),(0,[z17,z2,z3,z130,z4,z5]),(0,[z9,z694,z7,z2,z3,z4])],[(0,[z24,z7,z2,z3,z844,z5]),(0,[z191,z7,z2,z55,z4,z5]),(0,[z1297,z7,z2,z3,z4,z5])],[(0,[z7,z1298,z2,z3,z4,z5])],[(0,[z1299,z0,z7,z3,z4,z5])],[(0,[z524,z2,z13,z3,z4,z5]),(0,[z7,z2,z13,z4,z508,z5])],[(0,[z1300,z0,z7,z2,z3,z4]),(0,[z7,z2,z1219,z4,z5,z28]),(0,[z7,z2,z977,z55,z4,z5])],[(0,[z61,z0,z2,z935,z4,z5]),(0,[z84,z0,z2,z209,z3,z5])],[(0,[z39,z7,z2,z400,z3,z5])],[(0,[z61,z2,z63,z16,z4,z5])],[(0,[z0,z2,z3,z280,z130,z4])],[(0,[z7,z224,z3,z4,z5,z28]),(0,[z17,z7,z2,z4,z173,z5]),(0,[z0,z7,z2,z83,z66,z251])],[(1,[z7,z2,z3,z4,z411]),(0,[z35,z7,z2,z55,z4,z5]),(0,[z7,z2,z3,z1301,z4,z5]),(0,[z1302,z7,z2,z3,z4,z5])],[(0,[z7,z2,z13,z3,z387,z5]),(0,[z1303,z7,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z356,z245]),(0,[z7,z2,z1304,z3,z4,z5]),(0,[z7,z2,z3,z1305,z4,z5]),(0,[z0,z7,z3,z4,z118,z5]),(0,[z7,z2,z3,z4,z1306,z5])],[(0,[z7,z56,z2,z3,z12,z28]),(0,[z802,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z174,z5]),(0,[z17,z7,z2,z3,z4,z77]),(0,[z7,z2,z1307,z3,z4,z5]),(0,[z84,z2,z13,z3,z4,z5]),(0,[z108,z7,z2,z3,z12,z5]),(0,[z1044,z7,z2,z3,z4,z28]),(0,[z7,z2,z3,z12,z60,z5]),(0,[z7,z2,z3,z4,z1308,z5]),(0,[z7,z2,z3,z1309,z4,z5])],[(0,[z0,z7,z2,z3,z1263,z4]),(0,[z0,z7,z3,z4,z1289,z5])],[(0,[z7,z2,z3,z4,z940,z28]),(0,[z0,z7,z54,z4,z104,z5]),(0,[z1310,z7,z2,z3,z4,z5]),(0,[z0,z7,z218,z3,z4,z5])],[(0,[z0,z7,z2,z3,z4,z557]),(0,[z0,z930,z2,z3,z4,z5]),(0,[z24,z7,z2,z3,z4,z14]),(0,[z1311,z0,z7,z2,z4,z5]),(0,[z1312,z0,z7,z2,z3,z4])],[(0,[z1313,z7,z2,z3,z4,z5]),(0,[z85,z7,z3,z4,z150,z28])],[(0,[z7,z2,z3,z12,z92,z5]),(0,[z91,z8,z191,z0,z3,z5]),(0,[z93,z7,z2,z3,z214,z4])],[(0,[z24,z7,z2,z977,z4,z5]),(0,[z85,z7,z54,z3,z4,z28]),(0,[z7,z2,z3,z1314,z4,z5]),(0,[z1315,z7,z2,z3,z4,z5]),(0,[z1316,z7,z2,z3,z4,z5])],[(0,[z1317,z7,z2,z3,z4,z5]),(0,[z179,z7,z2,z105,z4,z5]),(0,[z0,z7,z2,z4,z164,z1051])],[],[(0,[z7,z2,z3,z4,z1318,z28]),(0,[z1319,z7,z2,z3,z12,z5]),(0,[z7,z2,z3,z292,z280,z4]),(0,[z129,z116,z0,z7,z2,z3])],[(0,[z7,z2,z3,z4,z1320,z5]),(1,[z7,z2,z3,z66,z79]),(0,[z7,z476,z3,z4,z5,z28]),(0,[z17,z196,z2,z3,z4,z5]),(0,[z191,z0,z344,z141,z4,z5]),(0,[z132,z0,z7,z2,z4,z5]),(0,[z7,z2,z3,z4,z14,z359])],[(0,[z7,z2,z3,z1286,z5,z28]),(0,[z0,z7,z2,z3,z66,z1055])],[(0,[z0,z7,z1321,z3,z4,z5]),(0,[z7,z2,z3,z66,z4,z79]),(0,[z127,z7,z2,z3,z721,z5])],[(0,[z7,z2,z1322,z3,z4,z5]),(0,[z29,z7,z2,z3,z102,z5]),(0,[z7,z2,z1323,z3,z4,z5])],[(0,[z93,z7,z2,z3,z12,z4]),(0,[z9,z0,z7,z3,z4,z315]),(0,[z1324,z7,z2,z3,z4,z5])],[(0,[z7,z2,z13,z3,z4,z263]),(0,[z127,z7,z2,z3,z4,z1036]),(0,[z7,z2,z3,z1325,z4,z5]),(0,[z8,z0,z2,z3,z281,z5])],[(0,[z38,z7,z2,z3,z16,z4]),(0,[z1326,z7,z2,z3,z4,z5])]],
   [[(0,[z52,z7,z2,z3,z387,z5]),(0,[z7,z1136,z3,z4,z5,z28]),(0,[z0,z7,z2,z3,z1327,z5]),(0,[z1328,z7,z2,z3,z4,z5])],[(0,[z1329,z7,z2,z3,z4,z5]),(0,[z329,z44,z2,z3,z4,z5]),(0,[z191,z0,z670,z3,z4,z5]),(0,[z719,z337,z2,z3,z4,z5]),(0,[z7,z2,z3,z121,z326,z5])],[(0,[z1330,z7,z470,z3,z4,z5]),(0,[z0,z7,z287,z3,z4,z5]),(0,[z7,z161,z2,z55,z4,z5]),(0,[z7,z54,z3,z131,z5,z28]),(0,[z202,z0,z47,z7,z4,z5]),(0,[z7,z2,z3,z1331,z4,z5])],[(0,[z61,z2,z63,z4,z5,z28]),(0,[z1332,z0,z7,z2,z4,z5])],[],[(0,[z85,z7,z2,z3,z4,z79]),(0,[z232,z0,z180,z2,z3,z5]),(0,[z7,z2,z3,z4,z1333,z5]),(0,[z132,z0,z7,z4,z315,z5])],[(0,[z1334,z0,z7,z2,z3,z4])],[(0,[z1335,z0,z7,z2,z3,z4]),(0,[z0,z7,z2,z3,z1336,z5])],[(0,[z2,z13,z3,z4,z235,z5])],[(0,[z52,z7,z2,z3,z485,z5]),(0,[z7,z2,z3,z4,z137,z28]),(0,[z7,z54,z3,z4,z5,z28]),(0,[z0,z7,z218,z4,z219,z5])],[(0,[z24,z7,z2,z1337,z4,z5]),(0,[z1319,z7,z2,z55,z4,z5])],[(0,[z350,z7,z13,z3,z4,z5]),(0,[z54,z3,z4,z148,z5,z28]),(0,[z0,z7,z2,z3,z4,z1338]),(0,[z7,z2,z3,z1339,z4,z5]),(0,[z1340,z7,z2,z3,z4,z5]),(0,[z7,z53,z3,z4,z326,z5])],[(0,[z7,z2,z1341,z3,z4,z5]),(0,[z7,z1342,z2,z3,z4,z28]),(0,[z82,z7,z2,z3,z4,z28]),(0,[z0,z7,z2,z3,z4,z1343]),(0,[z84,z0,z2,z106,z4,z5])],[(0,[z72,z17,z7,z3,z4,z5]),(0,[z91,z0,z7,z3,z822,z5]),(0,[z0,z7,z2,z3,z1344,z5]),(0,[z0,z2,z4,z219,z18,z5])],[(0,[z17,z7,z2,z3,z4,z5]),(0,[z24,z7,z3,z4,z315,z5]),(0,[z93,z7,z2,z55,z3,z4]),(0,[z7,z3,z4,z318,z5,z28])],[(0,[z7,z2,z3,z4,z1345,z5]),(0,[z1346,z7,z2,z3,z4,z5]),(0,[z1347,z7,z2,z3,z4,z5])],[(0,[z52,z7,z2,z3,z1348,z5]),(0,[z116,z0,z7,z2,z3,z4])],[(0,[z52,z7,z2,z3,z4,z263]),(0,[z7,z2,z26,z3,z4,z526]),(0,[z52,z44,z2,z3,z4,z5]),(0,[z117,z2,z3,z130,z4,z5]),(0,[z0,z7,z3,z4,z118,z57])],[(0,[z7,z2,z204,z55,z4,z5]),(0,[z0,z7,z161,z3,z1349,z5])],[(0,[z7,z3,z16,z4,z318,z5]),(0,[z44,z54,z2,z3,z4,z5]),(0,[z0,z7,z2,z3,z387,z5])],[(0,[z43,z7,z2,z4,z104,z28]),(0,[z0,z7,z2,z1350,z4,z5]),(0,[z82,z0,z7,z2,z4,z173])],[(0,[z601,z7,z2,z3,z4,z5]),(0,[z231,z7,z2,z3,z4,z5]),(0,[z7,z2,z4,z219,z419,z5])],[(0,[z7,z2,z1351,z3,z4,z5]),(0,[z17,z7,z3,z4,z150,z28]),(0,[z1352,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z3,z4,z1353]),(0,[z7,z2,z3,z4,z1354,z5]),(0,[z29,z0,z7,z2,z3,z5]),(0,[z133,z0,z7,z460,z4,z5]),(0,[z1355,z0,z2,z3,z4,z5])],[(0,[z186,z7,z54,z3,z4,z5]),(0,[z329,z7,z725,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1356]),(0,[z0,z43,z2,z3,z4,z1357])],[(0,[z17,z7,z54,z3,z4,z28])],[(0,[z186,z7,z3,z4,z174,z5]),(0,[z965,z7,z2,z3,z4,z5]),(0,[z7,z3,z4,z1289,z5,z79]),(0,[z0,z7,z2,z408,z4,z5]),(0,[z367,z2,z3,z4,z5,z28]),(0,[z232,z0,z2,z3,z170,z5])],[(0,[z133,z24,z7,z134,z4,z5]),(0,[z202,z7,z2,z16,z4,z5]),(0,[z0,z7,z56,z3,z4,z118])],[(0,[z0,z7,z981,z3,z4,z5]),(0,[z0,z7,z2,z15,z344,z4])],[(0,[z467,z7,z2,z4,z205,z5]),(0,[z0,z7,z2,z3,z4,z1358])],[(0,[z748,z7,z2,z3,z4,z5]),(0,[z165,z7,z2,z55,z4,z5]),(0,[z25,z7,z2,z3,z1204,z5]),(0,[z8,z350,z0,z3,z10,z5]),(0,[z129,z133,z0,z7,z2,z5])],[(0,[z0,z7,z2,z3,z4,z1359]),(0,[z25,z7,z2,z3,z12,z5]),(0,[z108,z17,z2,z3,z4,z170])],[(0,[z99,z24,z7,z3,z4,z5]),(0,[z7,z2,z3,z4,z1360,z5]),(0,[z47,z7,z2,z55,z4,z5]),(0,[z0,z44,z56,z2,z3,z4]),(0,[z0,z7,z2,z3,z1361,z5]),(0,[z0,z43,z2,z3,z4,z245]),(0,[z1362,z0,z2,z3,z4,z5])]],
   [[(0,[z0,z7,z2,z3,z4,z1363]),(0,[z7,z2,z55,z12,z4,z5])],[(0,[z7,z2,z3,z4,z1364,z28]),(0,[z7,z54,z390,z3,z4,z5]),(0,[z65,z7,z2,z105,z4,z5]),(0,[z65,z42,z0,z7,z2,z100])],[(0,[z61,z7,z2,z3,z12,z5]),(0,[z0,z7,z2,z3,z4,z1051])],[(0,[z658,z132,z7,z2,z4,z5])],[(0,[z0,z7,z2,z3,z4,z263]),(0,[z7,z13,z3,z4,z150,z5]),(0,[z0,z7,z2,z3,z4,z1231]),(0,[z0,z30,z2,z1365,z4,z5]),(0,[z0,z1366,z2,z3,z4,z5])],[(0,[z52,z7,z2,z4,z205,z5]),(0,[z0,z7,z2,z4,z1367,z5])],[(0,[z7,z224,z13,z3,z4,z5]),(0,[z7,z2,z498,z3,z128,z5]),(0,[z7,z3,z16,z4,z234,z5]),(0,[z337,z2,z3,z4,z5,z28]),(0,[z7,z2,z55,z1046,z4,z5]),(0,[z17,z7,z2,z4,z219,z5]),(0,[z0,z7,z2,z3,z4,z1368])],[(0,[z108,z2,z3,z4,z170,z28]),(0,[z7,z2,z55,z4,z5,z145]),(0,[z17,z7,z160,z3,z4,z5]),(0,[z7,z2,z3,z1369,z4,z5]),(0,[z7,z2,z3,z280,z1223,z4]),(0,[z1370,z7,z2,z3,z4,z5])],[(0,[z17,z7,z2,z3,z4,z1209]),(0,[z17,z7,z2,z3,z4,z79]),(0,[z0,z7,z2,z3,z1371,z5]),(0,[z1372,z7,z2,z3,z4,z5]),(0,[z1373,z7,z2,z3,z4,z5])],[(0,[z0,z7,z2,z1374,z4,z5])],[(0,[z17,z7,z2,z3,z4,z1375]),(0,[z43,z2,z13,z3,z4,z245]),(0,[z0,z44,z2,z4,z104,z5]),(0,[z0,z7,z2,z344,z400,z5]),(0,[z0,z7,z2,z3,z4,z1376])],[(0,[z232,z7,z2,z13,z3,z5]),(0,[z7,z2,z3,z4,z1377,z5]),(0,[z1378,z0,z7,z2,z4,z5]),(0,[z72,z0,z7,z3,z387,z5])],[(0,[z1379,z888,z2,z3,z4,z5]),(0,[z8,z52,z2,z3,z10,z5]),(0,[z113,z52,z7,z2,z4,z5])],[(0,[z809,z7,z2,z3,z4,z5]),(0,[z7,z2,z1380,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1381]),(0,[z52,z7,z2,z26,z3,z66]),(0,[z7,z2,z3,z16,z4,z14]),(0,[z0,z7,z2,z3,z280,z296])],[(0,[z993,z0,z7,z2,z3,z4]),(0,[z85,z44,z2,z3,z4,z28]),(0,[z152,z7,z2,z3,z4,z28]),(0,[z91,z113,z0,z7,z92,z5])],[(0,[z24,z7,z3,z4,z911,z5]),(0,[z1382,z7,z2,z3,z4,z5])],[(0,[z1383,z7,z2,z3,z4,z28]),(0,[z230,z321,z2,z3,z4,z213]),(0,[z7,z2,z3,z1384,z12,z5]),(0,[z7,z2,z3,z4,z1385,z5])],[(0,[z24,z2,z3,z4,z235,z5]),(0,[z17,z574,z2,z3,z4,z5]),(0,[z7,z2,z1386,z3,z4,z5])],[(0,[z615,z7,z2,z3,z4,z5])],[(0,[z52,z7,z2,z3,z481,z5]),(0,[z7,z2,z3,z12,z10,z5]),(0,[z91,z113,z0,z7,z2,z5])],[(1,[z0,z7,z3,z162,z5])],[(0,[z7,z2,z3,z4,z1053,z28]),(0,[z266,z7,z2,z3,z4,z5]),(0,[z0,z7,z2,z1387,z4,z5]),(0,[z7,z2,z3,z4,z1388,z5])],[(0,[z0,z7,z2,z1389,z4,z5]),(0,[z24,z7,z2,z3,z4,z213]),(0,[z745,z2,z3,z4,z5,z28])],[(0,[z1390,z7,z2,z3,z4,z28]),(0,[z0,z396,z2,z3,z4,z5]),(0,[z7,z2,z55,z95,z4,z5])],[(0,[z0,z7,z2,z1391,z3,z4]),(0,[z0,z7,z2,z3,z580,z5]),(0,[z7,z2,z15,z3,z4,z28]),(0,[z0,z7,z2,z4,z205,z5])],[(0,[z17,z7,z2,z3,z131,z5])],[(0,[z321,z7,z2,z55,z4,z5]),(0,[z179,z7,z2,z3,z12,z5]),(0,[z0,z7,z2,z3,z4,z1392]),(0,[z1393,z7,z2,z3,z4,z5])],[(0,[z127,z7,z2,z3,z1204,z5]),(0,[z52,z7,z2,z3,z66,z1036]),(0,[z52,z7,z2,z3,z312,z5]),(0,[z38,z0,z7,z2,z3,z4]),(0,[z0,z7,z97,z3,z280,z4]),(0,[z1394,z7,z2,z3,z4,z5]),(0,[z25,z0,z7,z2,z3,z475])],[(0,[z7,z2,z3,z4,z5,z1395])],[(0,[z1396,z0,z7,z2,z4,z5]),(0,[z433,z7,z2,z3,z4,z28]),(0,[z7,z2,z3,z134,z12,z5]),(0,[z1397,z7,z2,z3,z4,z5])],[(0,[z117,z7,z2,z3,z4,z5]),(0,[z1398,z0,z2,z3,z4,z5]),(0,[z17,z7,z225,z97,z4,z5]),(0,[z0,z7,z56,z160,z3,z4]),(0,[z108,z0,z1399,z2,z3,z4])],[(0,[z65,z52,z7,z2,z100,z5]),(0,[z7,z2,z3,z1400,z4,z5]),(0,[z1401,z0,z7,z2,z4,z5]),(0,[z0,z7,z1402,z3,z4,z5])]],
   [[(0,[z8,z7,z2,z3,z12,z5]),(0,[z440,z7,z2,z3,z473,z4])],[(0,[z1403,z7,z2,z3,z4,z5]),(0,[z1185,z7,z2,z3,z4,z5]),(0,[z1404,z0,z7,z2,z4,z5])],[(0,[z93,z52,z7,z3,z4,z60]),(0,[z91,z7,z3,z16,z92,z5]),(0,[z0,z7,z476,z3,z4,z5]),(0,[z0,z3,z4,z150,z148,z5])],[(0,[z0,z7,z2,z3,z4,z1405]),(0,[z24,z7,z2,z90,z4,z5]),(0,[z196,z7,z2,z3,z4,z28])],[(0,[z1406,z0,z7,z2,z3,z4])],[(0,[z113,z24,z7,z2,z4,z5]),(0,[z1407,z7,z2,z3,z4,z5]),(0,[z0,z7,z3,z4,z14,z318])],[(0,[z7,z2,z13,z3,z913,z5]),(0,[z7,z2,z3,z4,z166,z5]),(0,[z17,z7,z2,z3,z280,z4]),(0,[z7,z2,z3,z4,z451,z137])],[(0,[z7,z2,z1408,z3,z4,z5]),(0,[z0,z7,z2,z3,z1409,z5])],[(0,[z7,z3,z4,z234,z5,z28]),(0,[z178,z7,z2,z252,z4,z5]),(0,[z84,z0,z2,z3,z4,z5])],[(0,[z24,z7,z2,z26,z4,z164]),(0,[z7,z2,z3,z4,z5,z649]),(0,[z7,z2,z3,z4,z164,z79]),(0,[z1170,z7,z2,z3,z4,z5]),(0,[z179,z0,z7,z149,z3,z4])],[],[(0,[z1410,z0,z7,z2,z3,z4]),(0,[z42,z7,z2,z3,z16,z4]),(0,[z1411,z7,z656,z3,z4,z5])],[(0,[z52,z7,z2,z3,z1412,z5]),(0,[z1101,z2,z3,z4,z5,z28])],[(0,[z43,z7,z3,z4,z150,z28]),(0,[z61,z72,z0,z63,z4,z5]),(0,[z7,z2,z3,z1413,z4,z5]),(0,[z125,z7,z3,z4,z234,z5])],[(0,[z7,z2,z4,z164,z5,z176]),(0,[z433,z0,z7,z2,z3,z387]),(0,[z7,z2,z3,z4,z5,z1414])],[(0,[z43,z7,z54,z3,z4,z28]),(0,[z17,z7,z2,z400,z3,z5]),(0,[z0,z7,z1415,z3,z4,z5]),(0,[z0,z7,z2,z26,z4,z1055])],[(0,[z68,z392,z2,z3,z4,z5]),(0,[z7,z2,z209,z55,z4,z5]),(0,[z694,z7,z2,z3,z4,z80]),(0,[z179,z0,z7,z53,z3,z4]),(0,[z1416,z7,z2,z3,z4,z5])],[(0,[z7,z2,z26,z4,z5,z176]),(0,[z52,z7,z3,z4,z115,z5]),(0,[z17,z44,z2,z3,z4,z28]),(0,[z530,z7,z2,z3,z12,z5])],[(0,[z186,z7,z656,z3,z4,z5]),(0,[z108,z0,z7,z2,z3,z12]),(0,[z7,z2,z3,z4,z5,z1417])],[(0,[z7,z2,z3,z4,z1418,z5]),(0,[z7,z2,z344,z16,z4,z5]),(0,[z7,z2,z83,z4,z5,z28]),(0,[z172,z395,z2,z3,z4,z5]),(0,[z1419,z7,z2,z3,z4,z5])],[(0,[z1420,z7,z2,z3,z4,z5])],[(0,[z1421,z0,z7,z2,z3,z4])],[(0,[z7,z2,z194,z3,z4,z5]),(0,[z82,z7,z2,z3,z16,z4]),(0,[z191,z0,z261,z3,z4,z5]),(0,[z172,z0,z2,z3,z4,z50]),(0,[z0,z2,z3,z4,z1422,z5])],[(0,[z44,z2,z3,z12,z4,z5]),(0,[z99,z7,z3,z4,z238,z5])],[(0,[z540,z7,z2,z3,z12,z5])],[],[(0,[z7,z2,z3,z1423,z4,z5]),(0,[z7,z2,z3,z4,z5,z1424]),(0,[z7,z56,z2,z3,z4,z1045])],[(0,[z93,z24,z7,z3,z4,z60]),(0,[z2,z13,z3,z130,z4,z5]),(0,[z7,z2,z3,z12,z5,z57]),(0,[z116,z17,z7,z2,z3,z4])],[(0,[z7,z2,z55,z16,z4,z5]),(0,[z0,z7,z2,z3,z4,z1425])],[(0,[z24,z82,z7,z2,z3,z4]),(0,[z7,z55,z3,z4,z150,z5]),(0,[z7,z2,z1426,z55,z4,z5]),(0,[z0,z7,z2,z3,z1427,z5])],[(0,[z0,z1428,z2,z3,z4,z5]),(0,[z766,z7,z2,z3,z4,z5]),(0,[z1429,z38,z7,z2,z3,z4]),(0,[z1430,z7,z2,z3,z4,z5])],[(0,[z43,z7,z2,z3,z4,z79]),(0,[z0,z7,z2,z3,z4,z1431])]],
   [[(0,[z7,z1432,z2,z3,z4,z5])],[(0,[z7,z2,z4,z554,z5,z28]),(0,[z29,z17,z7,z2,z3,z5]),(0,[z179,z0,z7,z2,z1337,z4])],[(0,[z0,z7,z2,z3,z4,z1433]),(0,[z24,z7,z2,z1434,z4,z5]),(0,[z7,z2,z3,z63,z12,z5])],[(0,[z0,z7,z3,z4,z150,z263]),(0,[z0,z44,z3,z4,z150,z5]),(0,[z1429,z7,z2,z3,z4,z5]),(0,[z0,z81,z2,z26,z4,z145]),(0,[z0,z2,z3,z66,z18,z251])],[(0,[z0,z7,z2,z3,z4,z715]),(0,[z65,z7,z2,z3,z1204,z5]),(0,[z8,z0,z2,z205,z10,z5]),(0,[z25,z7,z2,z187,z4,z5])],[(0,[z24,z7,z2,z1194,z4,z5]),(0,[z65,z7,z2,z3,z12,z5]),(0,[z0,z44,z54,z3,z4,z5]),(0,[z0,z2,z265,z63,z4,z5]),(0,[z0,z2,z3,z281,z10,z5])],[],[(0,[z230,z44,z2,z3,z4,z5]),(0,[z342,z7,z2,z3,z4,z28])],[(0,[z133,z0,z7,z280,z134,z4]),(0,[z7,z2,z3,z4,z1435,z5]),(0,[z1436,z7,z2,z3,z4,z5]),(0,[z1437,z7,z2,z3,z4,z5]),(0,[z1416,z7,z2,z4,z219,z5])],[(0,[z24,z7,z2,z3,z296,z5]),(0,[z7,z2,z13,z3,z66,z251]),(0,[z0,z7,z2,z460,z4,z5]),(0,[z0,z7,z3,z255,z1438,z5])],[(0,[z570,z7,z2,z3,z4,z5]),(0,[z132,z52,z7,z2,z4,z5]),(0,[z7,z3,z62,z4,z5,z28]),(0,[z7,z2,z55,z4,z92,z5]),(0,[z540,z7,z2,z55,z4,z5]),(0,[z1439,z7,z2,z3,z4,z5]),(0,[z91,z395,z7,z3,z92,z5])],[(0,[z2,z3,z4,z148,z5,z28]),(0,[z17,z7,z2,z3,z473,z4]),(0,[z113,z7,z2,z4,z243,z5]),(0,[z7,z2,z3,z66,z419,z251])],[(0,[z1440,z421,z2,z3,z4,z5]),(0,[z0,z272,z2,z3,z4,z5]),(0,[z24,z7,z2,z1441,z4,z5]),(0,[z24,z7,z2,z55,z4,z5]),(0,[z116,z7,z2,z13,z3,z4]),(0,[z0,z7,z2,z3,z913,z5]),(0,[z7,z2,z3,z4,z1442,z5]),(0,[z7,z2,z1374,z4,z5,z28]),(0,[z7,z2,z1443,z3,z4,z5]),(0,[z7,z2,z3,z4,z1444,z5])],[(0,[z7,z2,z344,z4,z5,z28]),(0,[z108,z43,z2,z3,z4,z28]),(0,[z7,z3,z4,z115,z5,z28]),(0,[z191,z0,z141,z3,z4,z5]),(0,[z93,z0,z196,z3,z4,z60])],[(0,[z1445,z7,z2,z3,z4,z5]),(0,[z1446,z7,z2,z3,z16,z5]),(0,[z1440,z2,z1447,z3,z4,z5]),(0,[z7,z2,z270,z4,z5,z79]),(0,[z7,z2,z3,z280,z16,z4]),(0,[z191,z0,z1448,z3,z4,z5]),(0,[z7,z2,z3,z4,z829,z5])],[(0,[z24,z47,z180,z3,z4,z5]),(0,[z1449,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z454,z5,z28]),(0,[z0,z7,z53,z26,z4,z145])],[(0,[z52,z7,z2,z3,z4,z22]),(0,[z1450,z7,z2,z3,z4,z5]),(0,[z108,z0,z2,z3,z4,z356]),(0,[z0,z7,z2,z3,z1451,z5])],[(0,[z7,z2,z3,z16,z4,z213]),(0,[z191,z24,z141,z3,z4,z5])],[(0,[z0,z1452,z2,z3,z4,z5]),(0,[z0,z7,z2,z3,z1082,z5]),(0,[z29,z7,z2,z13,z3,z5]),(0,[z44,z56,z2,z3,z4,z28]),(0,[z93,z7,z2,z55,z4,z28]),(0,[z440,z7,z3,z62,z4,z5])],[(0,[z0,z7,z1453,z3,z4,z5]),(0,[z0,z7,z2,z4,z253,z5]),(0,[z7,z180,z2,z55,z4,z5]),(0,[z202,z0,z7,z2,z4,z5]),(0,[z773,z132,z7,z2,z4,z5]),(0,[z7,z2,z3,z1454,z4,z5])],[(0,[z7,z2,z483,z3,z12,z5]),(0,[z1455,z7,z2,z3,z4,z5])],[(0,[z25,z7,z2,z3,z128,z16]),(0,[z2,z3,z4,z18,z419,z5])],[(0,[z52,z7,z2,z3,z1204,z5]),(1,[z65,z0,z7,z2,z14]),(0,[z65,z0,z7,z2,z14,z100]),(0,[z35,z25,z7,z2,z3,z128])],[(0,[z52,z7,z2,z3,z12,z5]),(0,[z52,z7,z2,z3,z4,z50]),(0,[z72,z7,z3,z16,z4,z5]),(0,[z0,z2,z3,z12,z148,z5])],[(0,[z52,z7,z56,z3,z4,z57]),(1,[z7,z2,z55,z12,z5]),(0,[z529,z7,z3,z4,z115,z5])],[(0,[z275,z7,z2,z845,z4,z5]),(0,[z7,z56,z2,z3,z4,z166]),(0,[z0,z7,z2,z26,z4,z1051])],[(0,[z230,z396,z2,z3,z4,z5]),(0,[z329,z524,z2,z3,z4,z5]),(0,[z0,z1456,z7,z2,z3,z4])],[],[(0,[z178,z7,z2,z4,z164,z5]),(0,[z7,z2,z3,z1457,z4,z5]),(0,[z7,z1458,z2,z3,z4,z5])],[(0,[z1459,z7,z2,z3,z4,z5]),(0,[z65,z0,z7,z1460,z2,z5]),(0,[z1461,z7,z2,z3,z4,z5]),(0,[z65,z0,z7,z2,z1462,z5])],[(0,[z7,z2,z13,z1463,z4,z5]),(0,[z7,z2,z3,z4,z1045,z28])],[(0,[z52,z81,z2,z3,z4,z5]),(0,[z44,z2,z3,z4,z148,z5]),(0,[z7,z2,z55,z1464,z4,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z24,z7,z56,z437,z4]),(0,[z2,z13,z265,z4,z5]),(0,[z17,z7,z54,z55,z4]),(0,[z1465,z2,z55,z4,z5]),(0,[z7,z2,z12,z1466,z5]),(0,[z8,z350,z17,z3,z5]),(0,[z8,z350,z3,z482,z5]),(0,[z1145,z133,z0,z4,z5])],[(0,[z7,z2,z3,z1467,z5]),(0,[z1468,z2,z3,z12,z5]),(0,[z625,z129,z133,z7,z5])],[(0,[z7,z56,z2,z3,z484]),(0,[z7,z218,z3,z12,z5]),(0,[z65,z7,z2,z1469,z5])],[(0,[z7,z2,z26,z484,z176]),(0,[z29,z61,z2,z5,z28]),(0,[z7,z436,z3,z12,z5]),(0,[z7,z2,z55,z4,z431]),(0,[z112,z7,z2,z4,z1051]),(0,[z7,z2,z83,z4,z411])],[(0,[z7,z2,z3,z12,z1261]),(0,[z328,z65,z99,z7,z5])],[(0,[z43,z7,z2,z55,z4]),(0,[z43,z7,z2,z55,z131]),(0,[z2,z3,z4,z1470,z28]),(0,[z196,z3,z4,z150,z28]),(0,[z8,z132,z17,z2,z5]),(0,[z0,z2,z265,z387,z5]),(0,[z91,z172,z3,z243,z5])],[(0,[z7,z3,z4,z1471,z28]),(0,[z2,z3,z12,z235,z5]),(0,[z7,z2,z26,z12,z145]),(0,[z1472,z7,z55,z4,z5]),(0,[z61,z72,z0,z387,z5]),(0,[z129,z133,z116,z0,z7])],[(0,[z7,z1473,z3,z4,z5]),(0,[z7,z404,z3,z484,z5]),(0,[z52,z43,z2,z3,z743]),(0,[z202,z191,z16,z4,z5]),(0,[z196,z54,z3,z4,z28]),(0,[z7,z55,z4,z318,z5])]],
   [[(0,[z2,z3,z16,z4,z356]),(0,[z43,z2,z55,z4,z148]),(0,[z2,z3,z130,z12,z5]),(0,[z7,z3,z12,z150,z5]),(0,[z308,z191,z0,z3,z5]),(0,[z29,z61,z2,z102,z5]),(0,[z8,z1404,z0,z2,z5]),(0,[z329,z7,z2,z4,z1051]),(0,[z7,z2,z222,z83,z66])],[(0,[z202,z191,z107,z4,z5]),(0,[z202,z0,z43,z56,z4]),(0,[z1238,z133,z0,z4,z5]),(0,[z65,z7,z2,z238,z14])],[(0,[z278,z7,z56,z55,z4]),(0,[z43,z7,z2,z187,z4]),(0,[z1273,z0,z7,z2,z66]),(0,[z91,z113,z0,z7,z50])],[(0,[z7,z2,z3,z1204,z79]),(0,[z7,z2,z3,z12,z848]),(0,[z9,z7,z2,z3,z12]),(0,[z43,z2,z55,z95,z4]),(0,[z29,z61,z440,z2,z5]),(0,[z7,z2,z214,z4,z1051])],[(0,[z7,z1032,z2,z3,z66]),(0,[z7,z2,z4,z1474,z5]),(0,[z43,z7,z3,z12,z150]),(0,[z91,z113,z7,z5,z28]),(0,[z65,z99,z7,z5,z28]),(0,[z91,z113,z172,z0,z5])],[(0,[z17,z7,z54,z3,z12]),(0,[z17,z7,z2,z55,z12]),(0,[z1475,z2,z3,z12,z5]),(0,[z0,z126,z2,z3,z475]),(0,[z1476,z7,z2,z3,z475])],[(0,[z7,z54,z55,z4,z5]),(0,[z133,z0,z831,z4,z5]),(0,[z179,z7,z2,z4,z1477])],[(0,[z7,z2,z55,z4,z213]),(0,[z7,z2,z55,z4,z750]),(0,[z44,z2,z3,z4,z137]),(0,[z108,z7,z54,z55,z4]),(0,[z7,z3,z12,z366,z5]),(0,[z196,z2,z4,z104,z28])]],
   [[(0,[z7,z2,z3,z4,z1478]),(0,[z7,z54,z3,z4,z263]),(0,[z129,z133,z24,z7,z5]),(0,[z7,z476,z3,z12,z5]),(0,[z7,z2,z4,z1479,z5]),(0,[z44,z54,z3,z4,z5]),(0,[z202,z191,z0,z4,z5]),(0,[z7,z2,z3,z1480,z5]),(0,[z133,z117,z7,z280,z4])],[(0,[z7,z56,z2,z3,z454]),(0,[z3,z12,z150,z148,z5]),(0,[z0,z2,z26,z67,z256])],[(0,[z43,z7,z2,z3,z12]),(0,[z133,z7,z1457,z4,z5]),(0,[z2,z55,z130,z4,z5]),(0,[z936,z2,z3,z4,z28]),(0,[z7,z2,z12,z104,z5]),(0,[z0,z3,z4,z1481,z5]),(0,[z0,z160,z3,z4,z356]),(0,[z84,z0,z2,z729,z5])],[(0,[z7,z2,z3,z1482,z4]),(0,[z7,z2,z4,z1051,z28]),(0,[z7,z55,z4,z747,z5]),(0,[z7,z2,z3,z1483,z5]),(0,[z0,z7,z4,z1051,z115]),(0,[z0,z7,z218,z3,z475])],[(0,[z7,z56,z180,z55,z4]),(0,[z7,z2,z3,z1484,z5]),(0,[z113,z7,z2,z12,z5]),(0,[z65,z884,z0,z2,z5]),(0,[z0,z81,z53,z26,z4])],[(0,[z24,z7,z2,z729,z5]),(0,[z1282,z7,z2,z55,z4]),(0,[z0,z7,z4,z1485,z5]),(0,[z0,z126,z2,z83,z66])],[(0,[z7,z2,z3,z12,z77]),(0,[z7,z2,z26,z4,z1477]),(0,[z367,z2,z55,z4,z5]),(0,[z7,z149,z2,z55,z4]),(0,[z38,z0,z261,z3,z4])],[(0,[z278,z7,z56,z3,z12]),(0,[z196,z2,z3,z4,z79]),(0,[z202,z7,z2,z12,z5]),(0,[z108,z7,z2,z12,z104]),(0,[z7,z2,z3,z12,z983]),(0,[z7,z2,z83,z12,z5]),(0,[z232,z0,z261,z3,z5])]],
   [[(0,[z7,z56,z2,z270,z4]),(0,[z232,z191,z3,z5,z28]),(0,[z196,z7,z2,z55,z4]),(0,[z7,z55,z1486,z4,z5]),(0,[z202,z191,z39,z4,z5])],[(0,[z7,z2,z3,z1487,z5])],[(0,[z7,z2,z270,z4,z5]),(0,[z7,z149,z3,z4,z176]),(0,[z7,z725,z55,z4,z5]),(0,[z7,z2,z3,z12,z401]),(0,[z129,z7,z2,z55,z5]),(0,[z7,z55,z4,z234,z5]),(0,[z202,z191,z0,z400,z5]),(0,[z8,z132,z2,z482,z5]),(0,[z133,z291,z0,z296,z5])],[(0,[z191,z141,z3,z12,z5]),(0,[z7,z187,z4,z150,z5]),(0,[z7,z2,z55,z4,z1055]),(0,[z1488,z7,z55,z4,z5]),(0,[z8,z658,z132,z2,z5]),(0,[z0,z7,z53,z26,z67]),(0,[z0,z7,z218,z83,z66])],[(0,[z230,z43,z2,z3,z12]),(0,[z52,z7,z2,z26,z67]),(0,[z7,z149,z3,z131,z28]),(0,[z108,z7,z2,z55,z12]),(0,[z42,z0,z7,z2,z729])],[(0,[z24,z7,z3,z4,z118]),(0,[z7,z2,z55,z4,z848]),(0,[z43,z44,z54,z3,z4]),(0,[z43,z44,z2,z55,z4]),(0,[z586,z202,z191,z4,z5]),(0,[z8,z0,z869,z3,z5])],[(0,[z7,z3,z4,z118,z28])],[(0,[z149,z3,z4,z148,z28]),(0,[z272,z3,z4,z150,z28]),(0,[z7,z2,z3,z475,z419])]],
   [[(0,[z232,z191,z0,z15,z3]),(0,[z65,z0,z7,z2,z607]),(0,[z0,z7,z1489,z3,z4]),(0,[z25,z7,z2,z3,z1490])],[(0,[z232,z191,z24,z3,z5]),(0,[z129,z133,z7,z16,z5]),(0,[z202,z191,z4,z5,z28]),(1,[z7,z149,z55,z4]),(0,[z61,z72,z17,z4,z5])],[(0,[z396,z2,z3,z4,z69]),(0,[z1282,z7,z2,z3,z12]),(0,[z2,z3,z12,z148,z5]),(0,[z7,z2,z3,z475,z28])],[(0,[z930,z2,z3,z4,z28]),(0,[z7,z13,z3,z4,z118]),(0,[z202,z191,z52,z4,z5]),(0,[z7,z149,z2,z3,z12]),(0,[z7,z2,z55,z332,z5]),(0,[z232,z191,z107,z3,z5]),(0,[z65,z84,z2,z238,z5]),(0,[z65,z84,z99,z0,z5])],[(0,[z93,z7,z2,z55,z4]),(0,[z65,z84,z24,z2,z5]),(0,[z7,z2,z83,z16,z66]),(0,[z93,z7,z56,z55,z4]),(0,[z93,z7,z2,z55,z131]),(0,[z7,z135,z4,z150,z5]),(0,[z84,z2,z3,z12,z5]),(0,[z38,z7,z2,z3,z1491]),(0,[z0,z2,z473,z265,z4]),(0,[z91,z113,z395,z7,z5])],[(0,[z7,z2,z27,z12,z5]),(0,[z54,z3,z12,z148,z5]),(0,[z196,z7,z2,z3,z12]),(0,[z191,z0,z765,z4,z5]),(0,[z91,z172,z0,z173,z5])],[(0,[z7,z149,z55,z4,z5])],[(0,[z24,z7,z149,z26,z4]),(0,[z52,z2,z3,z4,z356]),(0,[z93,z2,z55,z4,z148]),(0,[z7,z2,z26,z4,z1114])]],
   [[(0,[z108,z7,z2,z55,z4]),(0,[z8,z350,z13,z3,z5]),(0,[z52,z7,z2,z4,z1051]),(0,[z7,z645,z55,z4,z5]),(0,[z524,z2,z3,z12,z5]),(0,[z91,z172,z0,z3,z5]),(0,[z91,z775,z0,z3,z5]),(0,[z0,z2,z3,z475,z18])],[(0,[z7,z364,z3,z4,z77]),(0,[z7,z2,z270,z4,z411]),(0,[z24,z7,z460,z4,z5]),(0,[z2,z3,z4,z1492,z28]),(0,[z7,z1136,z3,z12,z5]),(0,[z202,z1020,z0,z4,z5]),(0,[z1493,z7,z2,z15,z3])],[(0,[z129,z133,z7,z13,z5]),(0,[z7,z2,z26,z16,z67]),(0,[z7,z2,z408,z12,z5]),(0,[z44,z645,z3,z4,z5]),(0,[z745,z2,z55,z4,z5]),(0,[z232,z191,z0,z3,z5]),(0,[z29,z61,z433,z0,z2]),(0,[z8,z350,z0,z205,z5]),(0,[z65,z1355,z0,z2,z5]),(0,[z7,z2,z83,z66,z166])],[(0,[z7,z2,z3,z67,z79]),(0,[z93,z7,z3,z12,z150]),(0,[z0,z7,z149,z55,z4]),(0,[z65,z84,z0,z2,z14])],[(0,[z2,z27,z4,z148,z5]),(0,[z529,z7,z2,z26,z67])],[(0,[z7,z2,z4,z1494,z5]),(0,[z7,z2,z1495,z4,z5]),(0,[z347,z2,z55,z4,z5]),(0,[z7,z1112,z1426,z4,z5]),(0,[z1496,z7,z2,z4,z5]),(0,[z65,z84,z0,z2,z5]),(0,[z65,z775,z0,z2,z5]),(0,[z65,z317,z7,z2,z14])],[(0,[z7,z2,z3,z66,z79]),(1,[z7,z149,z3,z12]),(0,[z8,z694,z2,z3,z80]),(0,[z7,z149,z3,z214,z4]),(0,[z0,z7,z2,z83,z475]),(0,[z25,z7,z2,z3,z1497])],[(0,[z7,z13,z460,z4,z5]),(0,[z1011,z7,z2,z3,z66]),(0,[z7,z780,z3,z12,z5]),(0,[z43,z7,z54,z55,z4]),(0,[z44,z2,z55,z131,z5]),(0,[z1255,z0,z7,z2,z26]),(0,[z127,z7,z2,z3,z475])]],
   [[(0,[z43,z2,z3,z12,z245]),(0,[z39,z43,z56,z3,z4]),(0,[z277,z129,z133,z7,z5])],[(0,[z93,z7,z2,z3,z12]),(0,[z7,z2,z344,z12,z5]),(0,[z93,z7,z56,z3,z12]),(0,[z7,z54,z55,z12,z5]),(0,[z1498,z7,z2,z3,z12]),(0,[z202,z0,z4,z142,z5]),(0,[z0,z7,z26,z67,z115])],[(0,[z7,z780,z187,z4,z5])],[(0,[z44,z54,z3,z12,z5]),(0,[z7,z2,z3,z12,z14]),(0,[z7,z362,z55,z4,z5]),(0,[z7,z2,z105,z67,z5]),(0,[z1493,z7,z2,z3,z5])],[(0,[z524,z2,z3,z454,z5]),(0,[z7,z149,z3,z4,z28]),(0,[z7,z2,z3,z12,z1176]),(0,[z818,z7,z1464,z4,z5]),(0,[z7,z55,z4,z1499,z5]),(0,[z570,z29,z61,z2,z5])],[(0,[z24,z7,z2,z26,z67]),(0,[z108,z7,z2,z3,z12]),(0,[z2,z187,z4,z148,z5]),(0,[z172,z2,z3,z12,z5]),(0,[z7,z2,z4,z1500,z5]),(0,[z7,z55,z12,z150,z5]),(0,[z0,z7,z1501,z3,z5])],[(0,[z7,z2,z270,z66,z79]),(0,[z7,z2,z55,z387,z5]),(0,[z0,z2,z4,z1051,z256])],[(0,[z38,z7,z2,z55,z4]),(0,[z7,z2,z55,z4,z80]),(0,[z43,z7,z2,z12,z104]),(0,[z43,z2,z3,z1384,z12]),(0,[z108,z7,z1502,z3,z4]),(0,[z7,z149,z3,z12,z4]),(0,[z44,z56,z54,z3,z4]),(0,[z44,z56,z2,z55,z4]),(0,[z7,z56,z3,z255,z12])]],
   [[(0,[z7,z2,z4,z164,z411]),(0,[z7,z2,z55,z37,z5]),(0,[z433,z7,z2,z3,z1503]),(0,[z529,z7,z2,z4,z1051])],[(0,[z7,z604,z2,z55,z4]),(0,[z7,z2,z955,z4,z176]),(0,[z7,z1504,z3,z4,z5]),(0,[z1505,z7,z2,z55,z4]),(0,[z17,z7,z2,z26,z67]),(0,[z8,z350,z0,z3,z5]),(0,[z8,z612,z0,z3,z5]),(0,[z7,z2,z1506,z4,z5])],[(0,[z7,z2,z3,z4,z1507]),(0,[z7,z2,z55,z689,z4]),(0,[z35,z196,z2,z3,z4]),(0,[z232,z191,z0,z344,z5])],[(0,[z278,z44,z56,z3,z4]),(0,[z43,z2,z289,z55,z4]),(0,[z44,z54,z3,z131,z5]),(0,[z44,z55,z4,z150,z5]),(0,[z7,z55,z4,z150,z263])],[(0,[z91,z172,z3,z16,z5]),(0,[z43,z7,z54,z3,z12]),(0,[z43,z7,z2,z55,z12]),(0,[z93,z44,z54,z3,z4]),(0,[z93,z44,z2,z55,z4]),(0,[z7,z2,z1508,z4,z5]),(0,[z7,z55,z4,z115,z5]),(0,[z275,z65,z7,z2,z14])],[(0,[z7,z2,z270,z12,z5]),(0,[z93,z7,z55,z4,z150]),(0,[z2,z3,z12,z18,z5])],[(0,[z7,z2,z1351,z26,z4]),(0,[z232,z191,z3,z16,z5]),(0,[z43,z47,z2,z3,z12]),(0,[z17,z44,z2,z3,z12]),(0,[z129,z133,z7,z5,z28]),(0,[z7,z2,z4,z1509,z5]),(0,[z25,z7,z2,z55,z128]),(0,[z8,z132,z0,z2,z5])],[(0,[z68,z43,z54,z3,z4]),(0,[z68,z43,z2,z55,z4]),(0,[z52,z7,z2,z729,z5]),(0,[z220,z44,z54,z3,z4]),(0,[z0,z261,z400,z3,z5])]],
   [[(0,[z7,z2,z3,z484,z5]),(0,[z7,z2,z1510,z4,z5]),(0,[z7,z1268,z3,z4,z28]),(0,[z7,z2,z3,z12,z1057]),(0,[z108,z44,z54,z3,z4]),(0,[z108,z44,z2,z55,z4]),(0,[z7,z55,z4,z1126,z5]),(0,[z61,z0,z2,z1061,z5])],[(0,[z7,z2,z3,z454,z5]),(0,[z24,z7,z2,z4,z1051]),(0,[z7,z2,z3,z12,z649]),(0,[z72,z7,z55,z4,z5]),(0,[z7,z2,z3,z1511,z5]),(0,[z108,z7,z55,z4,z150]),(0,[z29,z61,z17,z2,z5]),(0,[z0,z7,z2,z1512,z4])],[(0,[z7,z2,z3,z1497,z66]),(0,[z36,z476,z3,z4,z5]),(0,[z350,z7,z3,z12,z5]),(0,[z7,z2,z55,z296,z5]),(0,[z7,z2,z1513,z4,z5])],[(0,[z7,z1514,z3,z4,z5]),(0,[z232,z1020,z0,z3,z5]),(0,[z129,z133,z7,z292,z5]),(0,[z25,z7,z2,z187,z128])],[(0,[z38,z7,z2,z3,z12]),(0,[z44,z56,z2,z3,z12]),(0,[z44,z2,z3,z1286,z5]),(0,[z7,z54,z3,z37,z5]),(0,[z17,z2,z3,z4,z356])],[(0,[z24,z261,z3,z4,z5]),(0,[z7,z2,z194,z311,z5]),(0,[z17,z7,z2,z4,z1051])],[(0,[z7,z604,z2,z3,z12]),(0,[z0,z7,z2,z270,z66])],[(0,[z7,z2,z55,z4,z263]),(0,[z52,z7,z3,z4,z118]),(0,[z44,z2,z55,z4,z5]),(0,[z774,z191,z0,z3,z5]),(0,[z449,z7,z3,z4,z118])]],
   [[(0,[z7,z364,z3,z4,z263]),(0,[z43,z2,z289,z3,z12]),(0,[z7,z149,z55,z3,z4])],[(0,[z133,z24,z7,z280,z4]),(0,[z61,z72,z13,z4,z5]),(0,[z93,z44,z2,z3,z12])],[(0,[z43,z7,z2,z3,z484]),(0,[z2,z26,z4,z578,z176]),(0,[z202,z191,z24,z4,z5]),(0,[z39,z261,z3,z4,z5])],[(0,[z7,z656,z3,z4,z263]),(0,[z7,z218,z3,z4,z176]),(0,[z7,z2,z494,z12,z5]),(0,[z2,z3,z12,z701,z5]),(0,[z91,z172,z0,z3,z50])],[(0,[z68,z43,z2,z3,z12]),(0,[z8,z350,z52,z3,z5]),(0,[z7,z2,z55,z4,z1053]),(0,[z7,z54,z3,z1142,z5]),(0,[z93,z1515,z2,z3,z4]),(0,[z1311,z0,z7,z2,z66])],[(0,[z8,z350,z3,z16,z5]),(0,[z7,z48,z2,z55,z4]),(0,[z108,z44,z2,z3,z12]),(0,[z0,z2,z3,z80,z281]),(0,[z0,z130,z460,z4,z5])],[(0,[z7,z211,z3,z4,z28]),(0,[z93,z7,z54,z55,z4]),(0,[z7,z2,z55,z352,z5]),(0,[z7,z3,z12,z318,z5]),(0,[z2,z3,z12,z1516,z5]),(0,[z91,z965,z113,z7,z5]),(0,[z65,z7,z2,z14,z359])],[(0,[z7,z2,z3,z484,z411]),(0,[z2,z55,z12,z148,z5]),(0,[z1,z2,z3,z12,z5]),(0,[z7,z2,z1517,z4,z5])]],
   [[(0,[z232,z202,z191,z0,z5]),(0,[z65,z0,z478,z2,z5]),(0,[z91,z1311,z0,z7,z5]),(0,[z65,z755,z0,z7,z5])],[(0,[z7,z404,z55,z4,z5]),(0,[z133,z291,z13,z4,z5]),(0,[z8,z132,z52,z2,z5]),(0,[z7,z2,z3,z4,z1518]),(0,[z61,z72,z16,z4,z5]),(0,[z43,z2,z141,z55,z4]),(0,[z220,z7,z54,z55,z4]),(0,[z7,z2,z3,z12,z22])],[(0,[z329,z7,z149,z3,z4]),(0,[z7,z3,z12,z1289,z5]),(0,[z898,z2,z3,z12,z5]),(0,[z7,z2,z1519,z4,z5]),(0,[z0,z1520,z7,z3,z5]),(0,[z1521,z7,z2,z4,z5]),(0,[z0,z149,z3,z4,z356]),(0,[z0,z7,z2,z3,z475])],[(0,[z52,z7,z460,z4,z5]),(0,[z7,z685,z3,z4,z28]),(0,[z7,z54,z12,z104,z5]),(0,[z116,z7,z2,z3,z1522])],[(0,[z1101,z2,z55,z4,z5])],[(0,[z773,z8,z132,z2,z5]),(0,[z116,z0,z7,z460,z4]),(0,[z275,z65,z99,z7,z5]),(0,[z7,z2,z4,z1051,z326])],[(0,[z65,z84,z2,z16,z5]),(0,[z7,z476,z187,z4,z5]),(0,[z93,z7,z2,z12,z104]),(0,[z202,z191,z38,z0,z4])],[(0,[z81,z2,z3,z4,z79]),(0,[z7,z149,z3,z12,z28]),(0,[z44,z2,z711,z4,z5]),(0,[z7,z218,z55,z4,z5])]],
   [[(0,[z7,z436,z55,z4,z5]),(0,[z1173,z61,z0,z2,z5]),(0,[z61,z1196,z0,z4,z5])],[(0,[z7,z3,z4,z1523,z411]),(0,[z7,z852,z2,z26,z4]),(0,[z152,z7,z2,z55,z4]),(0,[z29,z7,z2,z55,z5]),(0,[z7,z2,z55,z4,z1261]),(0,[z7,z55,z4,z315,z5]),(0,[z44,z54,z4,z104,z5]),(0,[z133,z7,z56,z55,z4]),(0,[z91,z172,z3,z5,z28]),(0,[z7,z56,z3,z12,z57]),(0,[z191,z0,z3,z1336,z5]),(0,[z0,z2,z265,z4,z5])],[(0,[z7,z2,z26,z4,z596]),(0,[z7,z3,z66,z1289,z79]),(0,[z7,z48,z2,z3,z12]),(0,[z1524,z7,z2,z3,z5]),(0,[z7,z3,z12,z747,z5]),(0,[z61,z72,z0,z4,z5]),(0,[z61,z873,z0,z4,z5]),(0,[z275,z7,z2,z729,z5]),(0,[z0,z7,z2,z83,z66])],[(0,[z7,z2,z270,z4,z164]),(0,[z7,z2,z55,z580,z5]),(0,[z93,z7,z54,z3,z12]),(0,[z93,z7,z2,z55,z12])],[(0,[z1383,z7,z2,z55,z4]),(0,[z2,z55,z1525,z4,z5]),(0,[z61,z0,z1063,z4,z5])],[(0,[z459,z7,z2,z55,z4]),(0,[z7,z2,z105,z4,z176]),(0,[z2,z13,z3,z4,z356]),(0,[z291,z2,z3,z12,z5])],[(0,[z565,z2,z3,z484,z5]),(0,[z597,z2,z270,z4,z5]),(0,[z7,z143,z3,z12,z5]),(0,[z7,z56,z97,z55,z4]),(0,[z7,z2,z3,z12,z940]),(0,[z220,z7,z54,z3,z12]),(0,[z1526,z7,z2,z55,z5]),(0,[z809,z2,z3,z4,z356]),(0,[z7,z292,z460,z4,z5])],[(0,[z65,z84,z2,z13,z5]),(0,[z7,z2,z270,z66,z5]),(0,[z108,z7,z54,z3,z12]),(0,[z44,z725,z3,z4,z5]),(0,[z291,z0,z460,z4,z5])]],
   [[(0,[z7,z2,z83,z4,z176]),(0,[z81,z2,z3,z12,z5]),(0,[z1527,z7,z2,z3,z5]),(0,[z0,z7,z2,z1528,z5])],[(0,[z7,z26,z4,z911,z176]),(0,[z7,z3,z16,z162,z5]),(0,[z43,z7,z55,z4,z150]),(0,[z7,z2,z3,z12,z865]),(0,[z2,z55,z4,z64,z5]),(0,[z1529,z2,z55,z4,z5]),(0,[z0,z62,z265,z4,z5]),(0,[z1019,z2,z265,z4,z5]),(0,[z7,z2,z26,z816,z67])],[(1,[z7,z2,z26,z484]),(0,[z91,z172,z24,z3,z5]),(0,[z2,z3,z1142,z148,z5]),(0,[z2,z3,z12,z148,z69]),(0,[z7,z3,z243,z162,z5])],[(0,[z7,z53,z3,z4,z79]),(0,[z7,z2,z12,z173,z5]),(0,[z196,z2,z3,z12,z5]),(0,[z7,z2,z3,z67,z411])],[(0,[z7,z2,z3,z4,z411]),(0,[z52,z2,z3,z281,z5]),(0,[z7,z56,z180,z3,z12]),(0,[z61,z72,z433,z0,z4]),(0,[z1530,z7,z2,z4,z5])],[(0,[z7,z225,z97,z12,z5]),(0,[z7,z476,z55,z4,z5]),(0,[z72,z0,z265,z4,z5]),(0,[z7,z2,z3,z1531,z5]),(0,[z91,z172,z395,z3,z5])],[(0,[z7,z2,z3,z66,z411]),(0,[z152,z7,z2,z3,z12]),(0,[z7,z398,z460,z4,z5])],[(0,[z396,z2,z3,z4,z213]),(0,[z2,z3,z12,z438,z5]),(0,[z126,z2,z3,z12,z5])]],
   [[(0,[z261,z13,z3,z4,z5]),(0,[z108,z43,z2,z55,z4]),(0,[z529,z81,z2,z26,z4]),(0,[z529,z7,z53,z26,z4])],[(0,[z1383,z7,z2,z3,z12]),(0,[z93,z7,z2,z3,z484]),(0,[z152,z141,z3,z4,z28]),(0,[z61,z2,z63,z12,z5])],[(0,[z8,z350,z3,z5,z28]),(0,[z44,z2,z55,z12,z5])],[(0,[z7,z2,z55,z4,z77]),(0,[z61,z72,z4,z5,z28]),(0,[z91,z113,z17,z7,z5]),(0,[z232,z0,z3,z142,z5])],[(0,[z7,z2,z55,z4,z983]),(0,[z133,z291,z17,z4,z5])],[(0,[z108,z7,z2,z3,z484]),(0,[z61,z72,z52,z4,z5]),(0,[z7,z2,z3,z365,z12]),(0,[z43,z44,z2,z3,z12]),(0,[z87,z43,z2,z55,z4]),(0,[z1532,z7,z3,z12,z5])],[(0,[z24,z7,z404,z26,z4]),(0,[z93,z7,z3,z12,z60]),(0,[z2,z55,z4,z151,z5]),(0,[z1533,z7,z2,z3,z12]),(0,[z2,z102,z265,z4,z5]),(0,[z806,z2,z265,z4,z5])],[(0,[z7,z2,z55,z4,z401]),(0,[z7,z2,z55,z1534,z5]),(0,[z7,z2,z55,z66,z251]),(0,[z2,z3,z4,z356,z496])]],
   [[(0,[z191,z141,z55,z4,z5]),(0,[z7,z143,z55,z4,z5]),(0,[z17,z7,z460,z4,z5]),(0,[z133,z291,z292,z4,z5])],[(0,[z24,z81,z2,z26,z4]),(0,[z24,z7,z53,z26,z4]),(0,[z7,z97,z4,z1008,z5]),(0,[z1535,z7,z2,z4,z5]),(0,[z2,z55,z4,z1536,z5])],[(0,[z597,z2,z3,z66,z79]),(0,[z7,z2,z3,z1537,z5]),(0,[z493,z29,z61,z2,z5]),(0,[z0,z337,z3,z4,z118]),(0,[z0,z196,z3,z4,z118])],[(0,[z7,z2,z3,z128,z484]),(0,[z8,z350,z24,z3,z5]),(0,[z133,z291,z4,z5,z28]),(0,[z65,z84,z2,z5,z28]),(0,[z828,z61,z0,z2,z5]),(0,[z144,z7,z2,z26,z67]),(0,[z7,z2,z26,z67,z326])],[(0,[z7,z2,z4,z1477,z5]),(0,[z7,z2,z3,z481,z66]),(0,[z7,z2,z4,z1538,z5]),(0,[z232,z0,z43,z56,z3]),(0,[z196,z2,z3,z4,z166]),(0,[z1170,z7,z2,z3,z475])],[(0,[z7,z2,z3,z12,z69]),(0,[z1539,z2,z3,z4,z411]),(0,[z7,z2,z3,z4,z1540]),(0,[z133,z291,z52,z4,z5]),(0,[z7,z2,z3,z1541,z5]),(0,[z108,z43,z2,z3,z12]),(0,[z196,z2,z55,z4,z5]),(0,[z2,z3,z12,z760,z5]),(0,[z7,z2,z135,z12,z5]),(0,[z61,z440,z2,z473,z4])],[(0,[z774,z61,z0,z2,z5])],[(0,[z7,z2,z55,z842,z5])]],
   [[(0,[z7,z2,z3,z12,z5]),(0,[z7,z2,z26,z4,z411]),(0,[z7,z2,z55,z844,z5]),(0,[z8,z132,z24,z2,z5]),(0,[z7,z56,z55,z255,z4]),(0,[z82,z7,z2,z1513,z4])],[(0,[z597,z2,z3,z12,z5]),(0,[z7,z56,z141,z55,z4]),(0,[z84,z2,z55,z4,z5]),(0,[z7,z2,z83,z66,z419])],[(0,[z7,z56,z2,z55,z4]),(0,[z7,z55,z4,z911,z5]),(0,[z202,z7,z56,z4,z28]),(0,[z7,z56,z2,z55,z131]),(0,[z7,z2,z3,z12,z101]),(0,[z29,z61,z0,z2,z5])],[(0,[z7,z2,z187,z4,z5]),(0,[z7,z836,z3,z4,z28]),(0,[z7,z2,z4,z1542,z5]),(0,[z0,z7,z149,z3,z12])],[(0,[z907,z7,z2,z3,z12]),(0,[z108,z7,z2,z3,z454]),(0,[z7,z3,z4,z1543,z5]),(0,[z7,z2,z83,z66,z28]),(0,[z29,z61,z0,z62,z5])],[(0,[z524,z2,z55,z4,z5]),(0,[z7,z2,z3,z131,z137]),(0,[z7,z2,z400,z55,z5]),(0,[z7,z149,z4,z104,z28]),(0,[z93,z196,z2,z55,z4]),(0,[z7,z2,z55,z121,z5]),(0,[z38,z7,z2,z1510,z4]),(0,[z8,z350,z9,z0,z3]),(0,[z196,z2,z3,z214,z4])],[(0,[z7,z2,z3,z210,z66]),(0,[z7,z2,z3,z12,z927]),(0,[z116,z7,z2,z55,z4]),(0,[z7,z2,z3,z499,z12]),(0,[z7,z1136,z55,z4,z5])],[(0,[z7,z78,z270,z4,z5]),(0,[z7,z56,z2,z187,z4]),(0,[z65,z7,z2,z16,z14]),(0,[z8,z132,z0,z315,z5]),(0,[z133,z291,z117,z4,z5]),(0,[z65,z99,z0,z64,z5]),(0,[z144,z7,z2,z4,z1051]),(0,[z0,z7,z83,z66,z234])]],
   [[(0,[z1125,z2,z3,z4,z28]),(0,[z7,z2,z3,z66,z705])],[(0,[z186,z7,z56,z55,z4]),(0,[z35,z7,z149,z3,z4]),(0,[z2,z3,z4,z356,z28]),(0,[z7,z2,z3,z280,z12]),(0,[z7,z56,z3,z12,z150]),(0,[z1515,z2,z3,z4,z5]),(0,[z8,z660,z0,z2,z5]),(0,[z828,z0,z7,z2,z26])],[(0,[z7,z2,z270,z66,z4]),(0,[z433,z7,z2,z55,z4]),(0,[z8,z43,z2,z55,z4]),(0,[z7,z54,z3,z454,z5]),(0,[z7,z56,z3,z4,z298]),(0,[z65,z99,z317,z7,z5])],[(0,[z108,z7,z2,z270,z4]),(0,[z7,z2,z55,z1142,z5]),(0,[z7,z3,z12,z115,z5]),(0,[z232,z152,z0,z3,z5]),(0,[z1404,z191,z0,z4,z5]),(0,[z232,z1191,z0,z3,z5]),(0,[z178,z7,z2,z4,z1051])],[(0,[z8,z132,z2,z5,z28]),(0,[z7,z780,z55,z4,z5])],[(0,[z7,z149,z3,z4,z79]),(0,[z7,z2,z3,z1491,z5]),(0,[z43,z2,z55,z4,z245]),(0,[z65,z0,z7,z2,z563]),(0,[z65,z7,z2,z100,z411])],[(0,[z7,z56,z141,z3,z12]),(0,[z2,z3,z4,z1544,z5]),(0,[z7,z2,z55,z566,z5]),(0,[z7,z54,z27,z4,z5]),(0,[z196,z2,z3,z12,z4])],[(0,[z337,z2,z3,z12,z5]),(0,[z7,z2,z55,z4,z715]),(0,[z7,z2,z3,z12,z411]),(0,[z7,z2,z154,z12,z5]),(0,[z65,z873,z0,z7,z5]),(0,[z1530,z7,z2,z4,z50])]],
   [[(0,[z65,z7,z2,z13,z14]),(0,[z52,z7,z2,z83,z66]),(0,[z44,z54,z55,z4,z5]),(0,[z7,z3,z1286,z150,z5]),(0,[z7,z2,z55,z4,z14]),(0,[z29,z61,z72,z0,z5]),(0,[z125,z126,z2,z3,z66])],[(0,[z7,z2,z55,z4,z1176]),(0,[z1545,z7,z2,z3,z5]),(0,[z524,z54,z3,z4,z5]),(0,[z7,z2,z55,z67,z5]),(0,[z7,z2,z55,z1546,z5])],[(0,[z7,z2,z55,z4,z5]),(0,[z367,z2,z3,z454,z5]),(0,[z36,z2,z3,z12,z5]),(0,[z1547,z7,z2,z3,z5]),(0,[z172,z2,z55,z4,z5]),(0,[z7,z2,z3,z1548,z475])],[(0,[z7,z364,z3,z4,z5]),(0,[z25,z7,z2,z270,z4]),(0,[z52,z196,z2,z3,z66]),(0,[z1549,z7,z2,z12,z5])],[(0,[z44,z2,z12,z104,z5]),(0,[z2,z55,z4,z256,z5]),(0,[z8,z132,z350,z0,z5])],[(0,[z7,z2,z13,z26,z67]),(0,[z29,z61,z52,z2,z5]),(0,[z36,z2,z187,z4,z5]),(0,[z129,z133,z0,z130,z5])],[(0,[z186,z7,z56,z3,z12]),(0,[z7,z725,z3,z454,z5]),(0,[z328,z65,z84,z2,z5]),(0,[z179,z7,z2,z454,z164])],[(0,[z7,z851,z3,z4,z28]),(0,[z7,z2,z26,z504,z4]),(0,[z7,z2,z55,z913,z5]),(0,[z8,z43,z2,z3,z12]),(0,[z0,z7,z3,z50,z162])]],
   [[(0,[z1550,z7,z2,z55,z4]),(0,[z0,z15,z261,z3,z4]),(0,[z113,z0,z7,z162,z5])],[(0,[z7,z160,z3,z12,z5]),(0,[z1551,z7,z2,z55,z5])],[(0,[z0,z1552,z2,z3,z4])],[(0,[z7,z78,z3,z66,z79]),(0,[z91,z58,z0,z3,z5])],[(0,[z7,z2,z348,z4,z176]),(0,[z61,z72,z24,z4,z5]),(0,[z232,z7,z56,z3,z28]),(0,[z65,z7,z2,z820,z5]),(0,[z8,z132,z9,z0,z2]),(0,[z65,z7,z2,z1553,z5])],[(0,[z524,z725,z3,z4,z5]),(0,[z7,z2,z3,z4,z137]),(0,[z7,z2,z55,z4,z1057]),(0,[z91,z395,z7,z3,z50])],[(0,[z7,z2,z3,z1497,z79]),(0,[z108,z2,z3,z12,z170])],[(0,[z7,z2,z26,z484,z5]),(0,[z350,z7,z55,z4,z5]),(0,[z55,z4,z150,z148,z5]),(1,[z196,z2,z55,z4]),(0,[z196,z2,z55,z3,z4]),(0,[z65,z7,z2,z14,z28]),(0,[z7,z2,z26,z214,z67])]],
   [[(0,[z898,z2,z187,z4,z5]),(0,[z7,z224,z3,z12,z5]),(0,[z350,z0,z3,z281,z5]),(0,[z99,z0,z7,z729,z5]),(0,[z7,z2,z4,z1051,z146])],[(0,[z65,z24,z7,z2,z14]),(0,[z24,z7,z2,z3,z475]),(0,[z7,z2,z13,z4,z1051]),(0,[z7,z2,z3,z147,z12]),(0,[z337,z2,z55,z4,z5]),(0,[z748,z7,z460,z4,z5]),(0,[z65,z0,z7,z2,z435])],[(0,[z7,z1554,z3,z4,z411]),(0,[z7,z2,z12,z205,z5]),(0,[z42,z7,z2,z55,z4]),(0,[z133,z291,z0,z280,z4])],[(0,[z7,z2,z4,z104,z137]),(0,[z7,z2,z3,z1555,z5]),(0,[z7,z2,z3,z12,z50]),(0,[z8,z350,z694,z3,z5])],[(0,[z7,z404,z26,z4,z176]),(0,[z133,z291,z24,z4,z5]),(0,[z43,z7,z2,z3,z454]),(0,[z7,z2,z270,z3,z66]),(0,[z133,z291,z16,z4,z5]),(0,[z85,z7,z54,z55,z4]),(0,[z229,z2,z3,z4,z356])],[(0,[z129,z133,z17,z7,z5]),(0,[z43,z2,z3,z4,z298])],[(0,[z542,z7,z2,z55,z4]),(0,[z7,z2,z187,z12,z5]),(0,[z7,z2,z12,z219,z5]),(0,[z129,z133,z291,z0,z5])],[(0,[z7,z2,z55,z4,z811]),(0,[z129,z133,z0,z7,z280])]],
   [[(0,[z8,z132,z694,z2,z5])],[(0,[z24,z7,z2,z83,z66]),(0,[z7,z2,z16,z4,z1051]),(0,[z43,z2,z141,z3,z12]),(0,[z903,z43,z2,z3,z12]),(0,[z56,z2,z3,z12,z148]),(0,[z152,z202,z0,z4,z5]),(0,[z341,z2,z3,z4,z356]),(0,[z125,z7,z2,z3,z475])],[(0,[z91,z660,z0,z7,z5]),(0,[z65,z1362,z0,z2,z5])],[(0,[z43,z7,z2,z270,z4]),(0,[z7,z160,z55,z4,z5])],[(0,[z7,z2,z90,z4,z5]),(0,[z7,z224,z3,z454,z5]),(0,[z52,z7,z78,z3,z66]),(0,[z7,z2,z26,z4,z974]),(0,[z7,z2,z3,z1556,z5]),(0,[z7,z56,z54,z55,z4]),(0,[z1,z2,z55,z4,z5]),(0,[z619,z7,z2,z100,z5]),(0,[z7,z3,z12,z234,z5])],[(0,[z82,z7,z2,z55,z4]),(0,[z818,z7,z56,z55,z4]),(0,[z17,z7,z2,z83,z66]),(0,[z133,z291,z0,z4,z5]),(0,[z0,z1557,z3,z4,z5]),(0,[z133,z109,z0,z4,z5])],[(0,[z2,z55,z4,z578,z5]),(0,[z7,z2,z270,z128,z5]),(0,[z52,z7,z56,z3,z1189]),(0,[z7,z2,z3,z473,z12]),(0,[z1558,z7,z2,z4,z5]),(0,[z1559,z7,z2,z3,z280])],[(0,[z337,z56,z3,z4,z28]),(0,[z930,z54,z3,z4,z28]),(0,[z42,z7,z2,z3,z12]),(0,[z898,z2,z55,z4,z5]),(0,[z133,z0,z7,z947,z5]),(0,[z0,z1560,z2,z4,z5])]],
   [[(0,[z565,z2,z55,z4,z5]),(0,[z36,z54,z3,z4,z5]),(0,[z2,z3,z12,z64,z5]),(0,[z0,z1561,z7,z4,z5]),(0,[z1527,z7,z2,z3,z473])],[(0,[z61,z24,z2,z473,z4]),(0,[z7,z2,z3,z1562,z5]),(0,[z133,z7,z56,z3,z12]),(0,[z0,z3,z1563,z4,z5]),(0,[z125,z7,z2,z83,z66])],[(0,[z52,z126,z2,z3,z66]),(0,[z8,z132,z2,z16,z5]),(0,[z44,z476,z3,z4,z5]),(0,[z29,z0,z2,z265,z5]),(0,[z7,z2,z1564,z4,z5]),(0,[z0,z7,z2,z3,z1565]),(0,[z0,z7,z2,z121,z1051])],[(0,[z7,z54,z3,z4,z1045]),(0,[z9,z7,z2,z1519,z4]),(0,[z65,z0,z7,z2,z14]),(0,[z462,z7,z2,z26,z67])],[(0,[z196,z2,z3,z4,z176]),(0,[z1566,z7,z2,z4,z5]),(0,[z7,z149,z55,z4,z28]),(0,[z7,z56,z2,z12,z104]),(0,[z202,z1191,z0,z4,z5]),(0,[z0,z7,z3,z162,z5])],[(0,[z459,z7,z2,z3,z12]),(0,[z7,z2,z3,z128,z411]),(0,[z91,z7,z55,z92,z5]),(0,[z7,z2,z55,z4,z50]),(0,[z7,z2,z55,z12,z5])],[(0,[z191,z893,z3,z4,z5]),(0,[z44,z149,z3,z4,z28]),(0,[z7,z56,z97,z3,z12]),(0,[z7,z56,z55,z4,z57]),(0,[z196,z2,z3,z131,z28]),(0,[z232,z191,z17,z3,z5]),(0,[z65,z99,z17,z7,z5]),(0,[z7,z2,z1567,z4,z5])],[(0,[z0,z7,z2,z26,z484]),(0,[z7,z53,z3,z12,z5]),(0,[z91,z113,z82,z0,z7])]],
   [[(0,[z342,z2,z3,z4,z69]),(0,[z126,z2,z3,z4,z176]),(0,[z52,z7,z218,z3,z66]),(0,[z1,z54,z3,z4,z5]),(0,[z7,z2,z1219,z12,z5]),(0,[z129,z133,z117,z7,z5]),(0,[z179,z7,z2,z4,z1568])],[(0,[z1569,z2,z3,z4,z5]),(0,[z7,z2,z3,z1570,z5]),(0,[z7,z56,z54,z3,z12]),(0,[z7,z56,z2,z55,z12]),(0,[z91,z1332,z0,z7,z5])],[(0,[z2,z3,z66,z438,z79]),(0,[z7,z270,z4,z1289,z5]),(0,[z291,z2,z55,z4,z5]),(0,[z65,z0,z7,z14,z318])],[(0,[z24,z43,z2,z1049,z4]),(0,[z8,z132,z2,z13,z5]),(0,[z43,z2,z3,z12,z148]),(0,[z56,z2,z55,z4,z148]),(0,[z7,z2,z55,z4,z940]),(0,[z8,z1273,z0,z2,z5])],[(0,[z7,z2,z3,z4,z1571]),(0,[z29,z61,z24,z2,z5])],[(0,[z81,z2,z55,z4,z5]),(0,[z7,z2,z55,z131,z5]),(0,[z202,z191,z0,z15,z4]),(0,[z117,z7,z460,z4,z5])],[(0,[z7,z2,z55,z4,z865]),(0,[z0,z2,z3,z4,z356])],[(0,[z52,z7,z2,z270,z66]),(0,[z91,z113,z52,z7,z5]),(0,[z65,z99,z52,z7,z5]),(0,[z99,z7,z3,z12,z5]),(0,[z0,z261,z344,z4,z5]),(0,[z61,z72,z0,z473,z4])]],
   [[(0,[z7,z2,z55,z484,z5]),(0,[z7,z2,z3,z66,z688]),(0,[z7,z2,z3,z12,z137]),(0,[z7,z3,z4,z1572,z5]),(0,[z65,z17,z7,z2,z14]),(0,[z91,z113,z7,z243,z5])],[(0,[z7,z2,z55,z454,z5]),(0,[z7,z54,z3,z12,z5])],[(0,[z7,z2,z3,z12,z213]),(0,[z7,z2,z26,z484,z4]),(0,[z202,z43,z2,z4,z28]),(0,[z188,z44,z54,z3,z4]),(0,[z188,z44,z2,z55,z4]),(0,[z7,z55,z131,z150,z5]),(0,[z7,z3,z454,z150,z5]),(0,[z7,z12,z104,z150,z5]),(0,[z489,z7,z3,z162,z5])],[(0,[z93,z7,z2,z3,z454]),(0,[z597,z78,z3,z4,z5]),(0,[z7,z460,z16,z4,z5]),(0,[z44,z2,z3,z4,z424]),(0,[z44,z2,z3,z454,z5])],[(0,[z202,z191,z13,z4,z5]),(0,[z126,z2,z55,z4,z5]),(0,[z0,z2,z4,z1573,z5]),(0,[z1255,z133,z0,z7,z5]),(0,[z65,z99,z7,z238,z5])],[(0,[z61,z43,z2,z55,z4]),(0,[z7,z2,z711,z12,z5]),(0,[z91,z0,z7,z716,z5]),(0,[z7,z390,z3,z4,z118]),(0,[z1574,z7,z2,z4,z1051])],[(0,[z172,z0,z3,z162,z5]),(0,[z416,z7,z2,z3,z475])],[(0,[z7,z2,z3,z1497,z5]),(0,[z91,z7,z3,z985,z5]),(0,[z2,z55,z4,z235,z5]),(0,[z7,z2,z55,z499,z4])]],
   [[(0,[z93,z337,z2,z55,z4]),(0,[z7,z2,z1575,z4,z5]),(0,[z91,z172,z82,z0,z3])],[(0,[z108,z7,z160,z55,z4]),(0,[z7,z55,z4,z150,z5]),(0,[z7,z53,z55,z4,z5]),(0,[z87,z2,z1037,z4,z5]),(0,[z2,z55,z4,z701,z5]),(0,[z7,z2,z55,z843,z5]),(0,[z367,z2,z3,z12,z5]),(0,[z232,z191,z38,z0,z3]),(0,[z65,z0,z7,z1153,z5])],[(0,[z7,z2,z484,z164,z5]),(0,[z93,z7,z2,z270,z4]),(0,[z851,z3,z4,z148,z28]),(0,[z7,z2,z55,z280,z4]),(0,[z657,z202,z191,z4,z5]),(0,[z29,z61,z0,z2,z473])],[(0,[z7,z2,z26,z844,z176]),(0,[z52,z7,z2,z3,z475]),(0,[z43,z2,z1117,z55,z4]),(0,[z7,z2,z1576,z4,z5]),(0,[z93,z7,z55,z4,z60]),(0,[z191,z39,z15,z3,z4])],[(0,[z7,z3,z62,z12,z5]),(0,[z7,z2,z454,z104,z5]),(0,[z0,z1577,z2,z3,z4])],[(0,[z44,z3,z12,z150,z5]),(0,[z7,z3,z12,z150,z263]),(0,[z179,z7,z2,z12,z164]),(0,[z7,z725,z3,z12,z5]),(0,[z8,z0,z2,z864,z5]),(0,[z0,z2,z83,z66,z18])],[(0,[z196,z2,z3,z4,z28]),(0,[z7,z2,z1578,z3,z5]),(0,[z7,z2,z3,z12,z1055]),(0,[z1332,z191,z0,z4,z5]),(0,[z65,z495,z0,z7,z5]),(0,[z416,z7,z2,z83,z66])],[(0,[z7,z2,z1579,z4,z5]),(0,[z2,z270,z4,z438,z5]),(0,[z43,z2,z893,z3,z4]),(0,[z188,z44,z2,z3,z12])]],
   [[(0,[z329,z196,z2,z3,z4]),(0,[z108,z7,z149,z55,z4]),(0,[z44,z211,z3,z4,z28]),(0,[z7,z55,z4,z366,z5]),(0,[z61,z771,z0,z4,z5]),(0,[z65,z84,z317,z2,z5])],[(0,[z99,z7,z55,z4,z5])],[(0,[z7,z2,z55,z4,z69]),(0,[z7,z56,z2,z3,z12]),(0,[z7,z2,z55,z4,z137]),(0,[z61,z43,z2,z3,z12]),(0,[z43,z2,z3,z95,z12]),(0,[z7,z3,z12,z1126,z5])],[],[(0,[z44,z2,z3,z4,z69]),(0,[z230,z43,z2,z55,z4]),(0,[z43,z160,z3,z4,z28]),(0,[z44,z2,z135,z4,z5])],[(0,[z7,z2,z3,z4,z1580]),(0,[z7,z2,z3,z808,z79]),(0,[z7,z2,z3,z475,z16]),(0,[z85,z44,z54,z3,z4]),(0,[z85,z44,z2,z55,z4]),(0,[z93,z337,z2,z3,z12]),(0,[z93,z196,z2,z3,z12])],[(0,[z7,z2,z3,z4,z1581]),(0,[z7,z3,z16,z4,z118]),(0,[z7,z55,z62,z4,z5]),(0,[z108,z7,z160,z3,z12]),(0,[z116,z7,z2,z3,z12]),(0,[z7,z54,z1219,z4,z5]),(0,[z133,z291,z116,z0,z4])],[(0,[z2,z3,z484,z578,z5])]],
   [[(0,[z2,z3,z1582,z4,z5]),(0,[z65,z0,z7,z2,z575]),(0,[z7,z2,z3,z475,z166])],[(0,[z132,z7,z2,z12,z5]),(0,[z7,z149,z3,z12,z5]),(0,[z65,z99,z42,z0,z7]),(0,[z125,z7,z218,z3,z66])],[(0,[z52,z7,z149,z3,z66]),(0,[z433,z7,z2,z3,z12]),(0,[z7,z2,z3,z1503,z5]),(0,[z93,z2,z3,z12,z148]),(0,[z1496,z7,z2,z15,z4]),(0,[z308,z133,z0,z7,z5]),(0,[z0,z3,z235,z162,z5]),(0,[z35,z7,z2,z3,z475])],[(0,[z722,z7,z2,z55,z4]),(0,[z7,z2,z55,z4,z927]),(0,[z7,z645,z3,z12,z5]),(0,[z133,z7,z134,z12,z5]),(0,[z2,z3,z12,z256,z5]),(0,[z7,z2,z83,z1204,z5]),(0,[z433,z0,z2,z265,z4])],[(0,[z91,z172,z13,z3,z5]),(0,[z65,z52,z7,z2,z14]),(0,[z7,z2,z4,z1583,z5]),(0,[z232,z43,z2,z3,z28]),(0,[z2,z55,z131,z148,z5]),(0,[z2,z3,z454,z148,z5]),(0,[z2,z12,z104,z148,z5]),(0,[z1044,z7,z2,z55,z4]),(0,[z7,z2,z1584,z4,z5]),(0,[z7,z2,z3,z1585,z5]),(0,[z7,z3,z4,z118,z174])],[(0,[z7,z2,z26,z4,z176]),(0,[z7,z2,z12,z253,z5]),(0,[z108,z7,z149,z3,z12]),(0,[z7,z460,z4,z5,z28]),(0,[z745,z2,z3,z12,z5]),(0,[z65,z944,z7,z2,z14])],[(0,[z232,z191,z13,z3,z5]),(0,[z7,z54,z3,z4,z137]),(0,[z108,z2,z3,z12,z148]),(0,[z7,z56,z55,z4,z150]),(0,[z7,z3,z12,z1586,z5]),(0,[z1587,z7,z2,z12,z5]),(0,[z199,z7,z3,z119,z5]),(0,[z61,z72,z102,z4,z5]),(0,[z694,z2,z3,z281,z5]),(0,[z129,z133,z0,z7,z5]),(0,[z0,z7,z3,z4,z118]),(0,[z0,z7,z2,z475,z219])],[(0,[z7,z2,z270,z4,z145]),(0,[z202,z191,z17,z4,z5])]],
   [[(0,[z2,z3,z4,z1588,z5]),(0,[z2,z55,z4,z148,z69]),(0,[z347,z2,z3,z12,z5]),(0,[z65,z0,z7,z2,z1200]),(0,[z0,z81,z2,z26,z67])],[(0,[z7,z56,z1426,z55,z4]),(0,[z8,z1196,z0,z3,z5]),(0,[z65,z84,z0,z318,z5])],[(0,[z85,z44,z2,z3,z12]),(0,[z7,z2,z55,z147,z4])],[(0,[z7,z2,z55,z4,z526]),(0,[z2,z55,z4,z148,z5]),(0,[z7,z2,z3,z1522,z5]),(0,[z619,z7,z2,z1186,z5]),(0,[z7,z2,z12,z324,z5])],[(0,[z1589,z7,z2,z55,z4]),(0,[z7,z2,z55,z4,z411])],[(0,[z2,z3,z4,z1590,z411]),(0,[z7,z78,z3,z12,z5]),(0,[z7,z2,z66,z253,z79]),(0,[z1559,z7,z2,z3,z5]),(0,[z91,z113,z0,z235,z5])],[(0,[z91,z113,z24,z7,z5]),(0,[z65,z99,z24,z7,z5]),(0,[z54,z55,z4,z148,z5]),(0,[z7,z362,z3,z12,z5])],[(0,[z8,z2,z55,z10,z5]),(0,[z91,z7,z56,z55,z4]),(0,[z623,z2,z3,z4,z28]),(0,[z199,z7,z56,z3,z12]),(0,[z7,z2,z12,z554,z5]),(0,[z36,z2,z55,z4,z5]),(0,[z275,z65,z84,z2,z5])]],
   [[(0,[z722,z7,z2,z3,z12]),(0,[z272,z2,z3,z4,z28]),(0,[z7,z2,z4,z1477,z176]),(0,[z7,z2,z3,z484,z251]),(0,[z24,z196,z2,z26,z4]),(0,[z7,z2,z15,z55,z4]),(0,[z7,z2,z1591,z4,z5]),(0,[z872,z2,z3,z12,z5]),(0,[z17,z7,z2,z3,z475])],[(0,[z7,z1502,z3,z4,z5]),(0,[z1044,z7,z2,z3,z12]),(0,[z65,z0,z2,z14,z64])],[(0,[z396,z2,z3,z4,z5]),(0,[z7,z2,z3,z12,z80]),(0,[z619,z7,z2,z740,z5]),(0,[z7,z149,z3,z4,z166]),(0,[z0,z7,z460,z4,z5])],[(0,[z7,z3,z12,z315,z5])],[(0,[z52,z597,z2,z3,z66]),(0,[z0,z196,z2,z55,z4]),(0,[z132,z0,z2,z281,z5]),(0,[z7,z2,z3,z1592,z5]),(0,[z794,z91,z113,z7,z5]),(0,[z7,z375,z3,z162,z5]),(0,[z0,z81,z2,z4,z1051]),(0,[z0,z7,z53,z4,z1051])],[(0,[z108,z7,z2,z55,z131]),(0,[z7,z56,z3,z919,z12]),(0,[z65,z612,z0,z7,z5]),(0,[z65,z99,z0,z7,z14])],[(0,[z7,z3,z484,z911,z5]),(0,[z29,z61,z2,z16,z5]),(0,[z93,z7,z2,z187,z4]),(0,[z903,z2,z3,z1221,z5]),(0,[z8,z350,z0,z3,z80])],[(0,[z7,z2,z55,z473,z4]),(1,[z196,z2,z3,z12]),(0,[z1593,z2,z3,z4,z5]),(0,[z8,z849,z0,z3,z5]),(0,[z91,z113,z0,z7,z5]),(0,[z65,z99,z0,z7,z5]),(0,[z91,z109,z0,z3,z5])]],
   [[(0,[z7,z2,z528,z3,z12]),(0,[z7,z2,z3,z4,z1594]),(0,[z108,z2,z55,z4,z148]),(0,[z231,z232,z191,z3,z5])],[(0,[z275,z7,z2,z26,z66]),(0,[z129,z133,z52,z7,z5]),(0,[z196,z2,z3,z12,z28])],[(0,[z108,z7,z2,z187,z4])],[(0,[z7,z3,z4,z1595,z28]),(0,[z108,z2,z55,z4,z170]),(0,[z2,z55,z4,z760,z5]),(0,[z7,z3,z12,z1596,z5]),(0,[z61,z72,z440,z4,z5]),(0,[z8,z132,z0,z2,z80]),(0,[z328,z65,z7,z2,z14])],[(0,[z85,z7,z54,z3,z12]),(0,[z85,z7,z2,z55,z12]),(0,[z72,z7,z3,z12,z5]),(0,[z108,z7,z3,z12,z150]),(0,[z91,z7,z56,z3,z12]),(0,[z65,z1238,z0,z2,z5])],[(0,[z7,z224,z55,z4,z5]),(0,[z7,z2,z15,z3,z12])],[(0,[z979,z7,z2,z26,z4]),(0,[z2,z3,z4,z148,z137]),(0,[z43,z47,z2,z55,z4]),(0,[z17,z44,z54,z3,z4]),(0,[z17,z44,z2,z55,z4]),(0,[z7,z2,z26,z67,z28]),(0,[z0,z7,z2,z26,z67])],[(0,[z24,z565,z2,z26,z4]),(0,[z29,z61,z2,z13,z5]),(0,[z91,z113,z7,z16,z5]),(0,[z65,z99,z7,z16,z5]),(0,[z7,z56,z893,z3,z4]),(0,[z1597,z7,z3,z12,z5]),(0,[z91,z172,z17,z3,z5]),(0,[z232,z191,z39,z3,z5])]],
   [[(0,[z7,z2,z1341,z3,z66]),(0,[z514,z232,z191,z3,z5]),(0,[z91,z0,z388,z3,z5])],[(0,[z7,z2,z13,z3,z475]),(0,[z7,z2,z3,z12,z431]),(0,[z0,z196,z2,z3,z12]),(0,[z129,z0,z7,z460,z5])],[(0,[z7,z2,z3,z12,z263]),(0,[z179,z7,z2,z3,z484]),(0,[z44,z2,z3,z12,z5]),(0,[z872,z2,z55,z4,z5]),(0,[z7,z2,z3,z4,z1598])],[(0,[z565,z2,z26,z4,z176]),(0,[z65,z7,z2,z1137,z5]),(0,[z1173,z133,z0,z7,z5]),(0,[z65,z0,z7,z2,z727])],[(0,[z91,z52,z7,z3,z50]),(0,[z65,z84,z17,z2,z5]),(0,[z7,z2,z3,z475,z240])],[(0,[z232,z7,z2,z55,z5]),(0,[z44,z2,z187,z4,z5]),(0,[z82,z7,z2,z3,z12])],[(0,[z24,z7,z2,z26,z484]),(0,[z7,z3,z1599,z4,z5]),(0,[z7,z2,z1600,z4,z5]),(0,[z7,z54,z55,z131,z5]),(0,[z2,z55,z4,z18,z5])],[(0,[z565,z404,z3,z4,z5]),(0,[z7,z2,z3,z510,z79]),(0,[z7,z2,z3,z12,z1053]),(0,[z7,z2,z55,z244,z5]),(0,[z7,z2,z1374,z12,z5]),(0,[z1601,z7,z2,z3,z12])]],
   [[(0,[z91,z113,z7,z13,z5]),(0,[z65,z99,z7,z13,z5]),(0,[z8,z52,z2,z3,z80]),(0,[z91,z172,z52,z3,z5]),(0,[z2,z3,z12,z151,z5]),(0,[z7,z2,z3,z4,z1602])],[(0,[z7,z2,z13,z83,z66]),(1,[z7,z2,z270,z66]),(0,[z108,z2,z3,z4,z424]),(0,[z44,z2,z3,z244,z5]),(0,[z2,z3,z12,z1603,z5]),(0,[z65,z84,z42,z0,z2]),(0,[z0,z7,z2,z67,z1051])],[(0,[z7,z2,z26,z3,z484]),(0,[z232,z191,z52,z3,z5]),(0,[z7,z2,z12,z354,z5]),(0,[z7,z2,z3,z1604,z5]),(0,[z7,z2,z1605,z4,z5]),(0,[z317,z7,z2,z729,z5]),(0,[z0,z7,z2,z4,z1051]),(0,[z0,z126,z218,z3,z66])],[(0,[z196,z2,z55,z4,z28]),(0,[z0,z7,z1606,z3,z4]),(0,[z7,z2,z4,z1607,z1051])],[(0,[z61,z2,z1314,z4,z5]),(0,[z8,z2,z3,z758,z5]),(0,[z7,z2,z105,z1082,z5])],[(0,[z24,z2,z3,z4,z356]),(0,[z7,z2,z3,z4,z1608]),(0,[z65,z84,z52,z2,z5]),(0,[z7,z2,z12,z1609,z5]),(0,[z202,z0,z261,z4,z5]),(0,[z65,z301,z0,z7,z5])],[(0,[z9,z7,z2,z55,z4]),(0,[z0,z261,z3,z4,z5]),(0,[z443,z7,z2,z83,z66])],[(0,[z1610,z2,z3,z4,z5]),(0,[z7,z54,z187,z4,z5]),(0,[z7,z2,z55,z1286,z5]),(0,[z1101,z2,z3,z12,z5]),(0,[z1521,z7,z2,z4,z80])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 32 1024 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 8 256 bkB c

def parents : List (ℕ × List W) := expandN 1 (level0 8 rows)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem gf : allGoalFree 1 (level0 8 rows) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa0 : chunkB SA 2 ((parents.drop 0).take 9) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa1 : chunkB SA 2 ((parents.drop 9).take 8) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa2 : chunkB SA 2 ((parents.drop 17).take 6) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa3 : chunkB SA 2 ((parents.drop 23).take 8) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa4 : chunkB SA 2 ((parents.drop 31).take 8) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa5 : chunkB SA 2 ((parents.drop 39).take 8) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa6 : chunkB SA 2 ((parents.drop 47).take 8) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa7 : chunkB SA 2 ((parents.drop 55).take 8) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa8 : chunkB SA 2 ((parents.drop 63).take 3) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paend : ((parents.drop 66)).isEmpty = true := by
  decide +kernel

theorem windowsA : windowsG (chunkB SA 2) parents 0 [9, 8, 6, 8, 8, 8, 8, 8, 3] = true :=
  windowsG_cons pa0 (windowsG_cons pa1 (windowsG_cons pa2 (windowsG_cons pa3 (windowsG_cons pa4 (windowsG_cons pa5 (windowsG_cons pa6 (windowsG_cons pa7 (windowsG_cons pa8 (windowsG_nil paend)))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 633) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 633).take 629) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1262).take 633) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1895).take 628) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb4 : chunkB SB 1 ((bkA.flatten.flatten.drop 2523).take 632) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb5 : chunkB SB 1 ((bkA.flatten.flatten.drop 3155).take 116) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 3271)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [633, 629, 633, 628, 632, 116] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_cons pb4 (windowsG_cons pb5 (windowsG_nil pbend))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 4 ((bkB.flatten.drop 0).take 94).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 4 ((bkB.flatten.drop 94).take 93).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 4 ((bkB.flatten.drop 187).take 69).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 4 bkB.flatten 0 [94, 93, 69] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_nil pcend)))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 1) (J := 4) (d := 2) (g1 := 32) (nb1 := 1024) (g2 := 8) (nb2 := 256) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_82243

theorem PEqualNP.Outside.L_meta_82243 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3900737664 * 2 ^ 32 + 3900702720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3900737664 * 2 ^ 32 + 3900702720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_82243.solve