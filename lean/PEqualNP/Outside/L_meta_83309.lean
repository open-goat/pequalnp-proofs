import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83309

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
  Nat.testBit (3903367336 * 2 ^ 32 + 3363866624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x02000d366adc1bb6#64 ++ 0x8100069b356e0ddb#64 ++ 0x7bf61ffffffc3fff#64 ++ 0xbdfb0ffffffe1fff#64 : BitVec 256),
   (0xa102e28b1629edda#64 ++ 0x508171458b14f6ed#64 ++ 0xfd9fe38f1e3fffff#64 ++ 0xfecff1c78f1fffff#64 : BitVec 256),
   (0x688374d1a746c6f0#64 ++ 0x3441ba68d3a36378#64 ++ 0xbeebfcf1e7c7c7f0#64 ++ 0xdf75fe78f3e3e3f8#64 : BitVec 256),
   (0x1855bf01f807706c#64 ++ 0x0c2adf80fc03b836#64 ++ 0xdf2fff01f807f87e#64 ++ 0xef97ff80fc03fc3f#64 : BitVec 256),
   (0x07cfdffe0007bf00#64 ++ 0x03e7efff0003df80#64 ++ 0xefcbfffe0007ff80#64 ++ 0xf7e5ffff0003ffc0#64 : BitVec 256),
   (0x003dfbedddb00000#64 ++ 0x001efdf6eed80000#64 ++ 0x0ff3fffffff80001#64 ++ 0x07f9fffffffc0000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 8]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0015fbc1dd000000 0x000afde0ee800000 0x0fe3fff1ffc00000 0x07f1fff8ffe00000

def z1 : W := mkw 0x003dfbedddb00000 0x001efdf6eed80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z2 : W := mkw 0x02000d366adc1bb6 0x8100069b356e0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z3 : W := mkw 0x07cfdffe0007bf00 0x03e7efff0003df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z4 : W := mkw 0x1855bf01f807706c 0x0c2adf80fc03b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z5 : W := mkw 0x688374d1a746c6f0 0x3441ba68d3a36378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z6 : W := mkw 0xa102e28b1629edda 0x508171458b14f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z7 : W := mkw 0x000ddbec00000000 0x0006edf600000000 0x0fc3fffe00000000 0x07e1ffff00000000

def z8 : W := mkw 0x07ffffffddb7bf00 0x03ffffffeedbdf80 0xeffbffffffffff81 0xf7fdffffffffffc0

def z9 : W := mkw 0x0000200114200000 0x000010008a100000 0x001000011e380001 0x000800008f1c0000

def z10 : W := mkw 0x07ffdffe58b7bf00 0x03ffefff2c5bdf80 0xefdbfffe183fff81 0xf7edffff0c1fffc0

def z11 : W := mkw 0x008354d000068600 0x0041aa6800034300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z12 : W := mkw 0x0200003602d80b92 0x8100001b016c05c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z13 : W := mkw 0xa3020412224dfffe 0xd18102091126ffff 0xf00c00000007fffe 0xf80600000003ffff

def z14 : W := mkw 0x200260810600c4d0 0x1001304083006268 0xbc8be0810607c7f0 0xde45f0408303e3f8

def z15 : W := mkw 0x68002001a74040f0 0x34001000d3a02078 0x10200001e7c00070 0x08100000f3e00038

def z16 : W := mkw 0x0102c28a0001ad00 0x008161450000d680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z17 : W := mkw 0x78d7ffd1ff47f6fc 0x3c6bffe8ffa3fb7e 0xffeffff1ffc7fffe 0xfff7fff8ffe3ffff

def z18 : W := mkw 0x0000000048900000 0x0000000024480000 0x00300001fff80001 0x00180000fffc0000

def z19 : W := mkw 0x003df2c995200000 0x001ef964ca900000 0x0401e00000000000 0x0200f00000000000

def z20 : W := mkw 0x02000412224c1bb6 0x8100020911260ddb 0x7004000000043ffe 0xb802000000021fff

def z21 : W := mkw 0x08002001a0004060 0x04001000d0002030 0x10200001e0000070 0x08100000f0000038

def z22 : W := mkw 0x0000000000000000 0x0000000000000000 0x0992038f1e380001 0x04c901c78f1c0000

def z23 : W := mkw 0xa0000000020840da 0x500000000104206d 0x100400000000007e 0x080200000000003f

def z24 : W := mkw 0x0800040020064060 0x0400020010032030 0x900800000007c070 0xc80400000003e038

def z25 : W := mkw 0x00000410224402b0 0x0000020811220158 0x3ae21cf1e7c407f0 0x9d710e78f3e203f8

def z26 : W := mkw 0x6a837df7efdedff6 0xb541befbf7ef6ffb 0xffffffffffffffff 0xffffffffffffffff

def z27 : W := mkw 0x074c8b2e00013900 0x03a6459700009c80 0x4100030e00003800 0x2080018700001c00

def z28 : W := mkw 0xe983f6dbb76feffa 0x74c1fb6ddbb7f7fd 0xffffffffffffffff 0xffffffffffffffff

def z29 : W := mkw 0x02000d126a4c1bb6 0x8100068935260ddb 0x7b261f01f8043ffe 0xbd930f80fc021fff

def z30 : W := mkw 0xa0002003162849da 0x500010018b1424ed 0x7996038f1e3c3fff 0xbccb01c78f1e1fff

def z31 : W := mkw 0x003c8b2c58b00000 0x001e45962c580000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z32 : W := mkw 0x688370c18502c440 0x3441b860c2816220 0x8409e0000003c000 0x4204f0000001e000

def z33 : W := mkw 0x0000200110004048 0x0000100088002024 0x100400011800007e 0x080200008c00003f

def z34 : W := mkw 0x0000a20110016048 0x000051008800b024 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z35 : W := mkw 0x0000820810200000 0x0000410408100000 0x0110030e18380001 0x008801870c1c0000

def z36 : W := mkw 0x0102c28a0209ad92 0x008161450104d6c9 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z37 : W := mkw 0x07bffbffddb08f00 0x03dffdffeed84780 0x2ff3fffffff80781 0x17f9fffffffc03c0

def z38 : W := mkw 0x0200092648981906 0x81000493244c0c83 0x4114030e1838380f 0x208a01870c1c1c07

def z39 : W := mkw 0x02000d36489c1b06 0x8100069b244e0d83 0x6bd61ffe183c3f8f 0xb5eb0fff0c1e1fc7

def z40 : W := mkw 0x0200041020441224 0x8100020810220912 0x0000000000000000 0x0000000000000000

def z41 : W := mkw 0x077c8b2e58b13900 0x03be45972c589c80 0x4110030e18383801 0x208801870c1c1c00

def z42 : W := mkw 0x184004002007706c 0x0c2002001003b836 0xd00c00000007f87e 0xe80600000003fc3f

def z43 : W := mkw 0x078a40fe00008f00 0x03c5207f00004780 0x20c000fe00000780 0x1060007f000003c0

def z44 : W := mkw 0x187dffedfdb7706c 0x0c3efff6fedbb836 0xdffffffffffff87f 0xeffffffffffffc3f

def z45 : W := mkw 0x0845bf01a0077060 0x0422df80d003b830 0xdf2bff01e007f870 0xef95ff80f003fc38

def z46 : W := mkw 0x1fdffffffadffffe 0x8feffffffd6fffff 0xffffffffffffffff 0xffffffffffffffff

def z47 : W := mkw 0x00000d0068041024 0x0000068034020812 0x5b261f01f804387e 0xad930f80fc021c3f

def z48 : W := mkw 0xa102408a06288d92 0x50812045031446c9 0x2090008e06380781 0x10480047031c03c0

def z49 : W := mkw 0x0000000002000090 0x0000000001000048 0x38820081060407f0 0x9c410040830203f8

def z50 : W := mkw 0x0000000202080992 0x00000001010404c9 0x7996038f1e3c3fff 0xbccb01c78f1e1fff

def z51 : W := mkw 0x008240d000008600 0x0041206800004300 0x20c000f000000780 0x10600078000003c0

def z52 : W := mkw 0x0000a20110016048 0x000051008800b024 0x8409e0000003c000 0x4204f0000001e000

def z53 : W := mkw 0xe98374dba76ecff2 0x74c1ba6dd3b767f9 0xbefbfcffe7ffc7f1 0xdf7dfe7ff3ffe3f8

def z54 : W := mkw 0x02000d3468d41224 0x8100069a346a0912 0x02601c70e1c00000 0x01300e3870e00000

def z55 : W := mkw 0x10559f005807300c 0x082acf802c039806 0xcf0fff001807f80e 0xe787ff800c03fc07

def z56 : W := mkw 0x08013401a0064060 0x04009a00d0032030 0x9e2bfc01e007c070 0xcf15fe00f003e038

def z57 : W := mkw 0x1855b20190036048 0x0c2ad900c801b024 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z58 : W := mkw 0x0000000000016048 0x000000000000b024 0xd00c00000007f87e 0xe80600000003fc3f

def z59 : W := mkw 0x02000d36224c1bb6 0x8100069b11260ddb 0x7bc61ffe00043ffe 0xbde30fff00021fff

def z60 : W := mkw 0x00302001ddb00000 0x00181000eed80000 0x00300001fff80001 0x00180000fffc0000

def z61 : W := mkw 0x18459f002007706c 0x0c22cf801003b836 0xdf0fff000007f87e 0xef87ff800003fc3f

def z62 : W := mkw 0x000000006ad800b6 0x80000000356c005b 0x10340001fff8007f 0x081a0000fffc003f

def z63 : W := mkw 0xa102e2891421e448 0x508171448a10f224 0x8409e0000003c000 0x4204f0000001e000

def z64 : W := mkw 0x6897ffd1ff46c6f0 0x344bffe8ffa36378 0xbfebfff1ffc7c7f0 0xdff5fff8ffe3e3f8

def z65 : W := mkw 0x002840ec05b00000 0x0014207602d80000 0x00d000fe07f80001 0x0068007f03fc0000

def z66 : W := mkw 0x18413401a007706c 0x0c209a00d003b836 0xde2ffc01e007f87e 0xef17fe00f003fc3f

def z67 : W := mkw 0x00000412224c0bb2 0x00000209112605d9 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z68 : W := mkw 0x02000d3600041b00 0x0100069b00020d80 0x6bc21ffe00043f80 0xb5e10fff00021fc0

def z69 : W := mkw 0x1fdffffff807ff6c 0x0feffffffc03ffb6 0xffeffffff807fffe 0xfff7fffffc03ffff

def z70 : W := mkw 0x008354d0224686b0 0x0041aa6811234358 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z71 : W := mkw 0x05cfd2c80003a400 0x02e7e9640001d200 0x8409e0000003c000 0x4204f0000001e000

def z72 : W := mkw 0xa0002001162840da 0x500010008b14206d 0x101400011e38007f 0x080a00008f1c003f

def z73 : W := mkw 0x003d79e5cd900000 0x001ebcf2e6c80000 0x0ee3fcf1e7c00000 0x0771fe78f3e00000

def z74 : W := mkw 0x0000092448900000 0x0000049224480000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z75 : W := mkw 0x05c200000003a400 0x02e100000001d200 0x800800000003c000 0x400400000001e000

def z76 : W := mkw 0x0000e28914200000 0x000071448a100000 0x0d93e38f1e380001 0x06c9f1c78f1c0000

def z77 : W := mkw 0x003d1964c9900000 0x001e8cb264c80000 0x02601c70e1c00000 0x01300e3870e00000

def z78 : W := mkw 0x003dfbedddb00000 0x001efdf6eed80000 0x0661fc70e1c00000 0x0330fe3870e00000

def z79 : W := mkw 0x8100820a1029290a 0x4080410508149485 0x4114030e1838380f 0x208a01870c1c1c07

def z80 : W := mkw 0x6fcfffffefdffff6 0xb7e7fffff7effffb 0xffffffffffffffff 0xffffffffffffffff

def z81 : W := mkw 0x0000ebad5cb00000 0x000075d6ae580000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z82 : W := mkw 0xa302efbf7efdfffe 0xd18177dfbf7effff 0xffffffffffffffff 0xffffffffffffffff

def z83 : W := mkw 0x07c204120007bf00 0x03e102090003df80 0xe00800000007ff80 0xf00400000003ffc0

def z84 : W := mkw 0x07cfdffe6adfbfb6 0x83e7efff356fdfdb 0xffffffffffffffff 0xffffffffffffffff

def z85 : W := mkw 0x1a55bf37fadf7bfe 0x8d2adf9bfd6fbdff 0xffffffffffffffff 0xffffffffffffffff

def z86 : W := mkw 0x0015bb01d8000000 0x000add80ec000000 0x0f23ff01f8000000 0x0791ff80fc000000

def z87 : W := mkw 0x07efdffe05b7bf00 0x03f7efff02dbdf80 0xefdbfffe07ffff81 0xf7edffff03ffffc0

def z88 : W := mkw 0xa302ebaf5eb9fdde 0xd18175d7af5cfeef 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z89 : W := mkw 0x8102c28a1029ad0a 0x408161450814d685 0xed9fe38e183fff8f 0xf6cff1c70c1fffc7

def z90 : W := mkw 0x02000d3468d41224 0x8100069a346a0912 0x5b661f71f9c4387e 0xadb30fb8fce21c3f

def z91 : W := mkw 0x023dfbffdff80b92 0x811efdffeffc05c9 0x2ff3fffffff80781 0x17f9fffffffc03c0

def z92 : W := mkw 0x1855b20190036048 0x0c2ad900c801b024 0x8409e0000003c000 0x4204f0000001e000

def z93 : W := mkw 0x68002001efd840f6 0xb4001000f7ec207b 0x10340001fff8007f 0x081a0000fffc003f

def z94 : W := mkw 0x688204102246c6f0 0x3441020811236378 0xbaea1cf1e7c7c7f0 0xdd750e78f3e3e3f8

def z95 : W := mkw 0x208374d10606c6d0 0x1041ba6883036368 0xbecbfcf10607c7f0 0xdf65fe788303e3f8

def z96 : W := mkw 0x002970ed85b00000 0x0014b876c2d80000 0x0ef3fcffe7f80001 0x0779fe7ff3fc0000

def z97 : W := mkw 0x18551d00e8061024 0x0c2a8e8074030812 0x02201c00e0000000 0x01100e0070000000

def z98 : W := mkw 0x07c20d366adfbfb6 0x83e1069b356fdfdb 0xfbfe1fffffffffff 0xfdff0fffffffffff

def z99 : W := mkw 0x78102001ff4040fc 0x3c081000ffa0207e 0x10240001ffc0007e 0x08120000ffe0003f

def z100 : W := mkw 0x608240d007408690 0x3041206803a04348 0x20c000f007c00780 0x1060007803e003c0

def z101 : W := mkw 0x874c8b2e1029390a 0x43a6459708149c85 0x4114030e1838380f 0x208a01870c1c1c07

def z102 : W := mkw 0x000040c005000000 0x0000206002800000 0x00c000f007c00000 0x0060007803e00000

def z103 : W := mkw 0x00000000224000b0 0x0000000011200058 0x10200001e7c00070 0x08100000f3e00038

def z104 : W := mkw 0xa13ffbefdfb88d92 0x509ffdf7efdc46c9 0x2ff3fffffff80781 0x17f9fffffffc03c0

def z105 : W := mkw 0x1855b601b007706c 0x0c2adb00d803b836 0xd40de0000007f87e 0xea06f0000003fc3f

def z106 : W := mkw 0x0000092448900000 0x0000049224480000 0x02601c70e1c00000 0x01300e3870e00000

def z107 : W := mkw 0x02284dfe6ffc1bb6 0x811426ff37fe0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z108 : W := mkw 0x003d3965ddb00000 0x001e9cb2eed80000 0x02701c71fff80001 0x01380e38fffc0000

def z109 : W := mkw 0x000170c185000000 0x0000b860c2800000 0x0ee3fcf1e7c00000 0x0771fe78f3e00000

def z110 : W := mkw 0x18102001f800406c 0x0c081000fc002036 0x10240001f800007e 0x08120000fc00003f

def z111 : W := mkw 0x003cab2dddb00000 0x001e5596eed80000 0x0130030ffff80001 0x00980187fffc0000

def z112 : W := mkw 0x1810a201f801606c 0x0c085100fc00b036 0xdd2fe301f807f87e 0xee97f180fc03fc3f

def z113 : W := mkw 0x688354d0a74686b0 0x3441aa6853a34358 0x22e01cf0e7c00780 0x11700e7873e003c0

def z114 : W := mkw 0x7ad7fff7ffdffffe 0xbd6bfffbffefffff 0xffffffffffffffff 0xffffffffffffffff

def z115 : W := mkw 0x07cfdffe68d7bf24 0x83e7efff346bdf92 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z116 : W := mkw 0x688204102246c6f0 0x3441020811236378 0xb00800000007c7f0 0xd80400000003e3f8

def z117 : W := mkw 0x02459f3600073b00 0x0122cf9b00039d80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z118 : W := mkw 0x488354d0a1468620 0x2441aa6850a34310 0xaeebfcf0e1c7c780 0xd775fe7870e3e3c0

def z119 : W := mkw 0x0000040020041024 0x0000020010020812 0x500400000004387e 0xa802000000021c3f

def z120 : W := mkw 0x00000410224402b0 0x0000020811220158 0x30000000000407f0 0x98000000000203f8

def z121 : W := mkw 0x07ffdffec997bf00 0x03ffefff64cbdf80 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z122 : W := mkw 0x05cfdfc80007b400 0x02e7efe40003da00 0xcf0bff000007f800 0xe785ff800003fc00

def z123 : W := mkw 0x08011400a0060020 0x04008a0050030010 0x02201c00e0000000 0x01100e0070000000

def z124 : W := mkw 0x00459f0000073000 0x0022cf8000039800 0xcf0bff000007f800 0xe785ff800003fc00

def z125 : W := mkw 0x003dfbc9dd200000 0x001efde4ee900000 0x0f23ff01f8000000 0x0791ff80fc000000

def z126 : W := mkw 0x6fcfffffa747fff0 0x37e7ffffd3a3fff8 0xffebffffe7c7fff0 0xfff5fffff3e3fff8

def z127 : W := mkw 0xa5cff2cb162bedda 0x52e7f9658b15f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z128 : W := mkw 0x7fdfffffff47fffc 0x3fefffffffa3fffe 0xffefffffffc7fffe 0xfff7ffffffe3ffff

def z129 : W := mkw 0x074c8f3e6add3bb6 0x83a6479f356e9ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z130 : W := mkw 0x02000d36020c1b92 0x0100069b01060dc9 0x7bd61fff1e3c3fff 0xbdeb0fff8f1e1fff

def z131 : W := mkw 0x68833411a246c6f0 0x34419a08d1236378 0xbe2bfc01e007c7f0 0xdf15fe00f003e3f8

def z132 : W := mkw 0x02000d3602dc1b92 0x8100069b016e0dc9 0x6bd21ffe07fc3f81 0xb5e90fff03fe1fc0

def z133 : W := mkw 0x06cf5df400069600 0x0367aefa00034b00 0xaecbfcf00007c780 0xd765fe780003e3c0

def z134 : W := mkw 0x187dfbedddb36048 0x0c3efdf6eed9b024 0x8ffbfffffffbc001 0x47fdfffffffde000

def z135 : W := mkw 0x4a811d76ebde1bb6 0xa5408ebb75ef0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z136 : W := mkw 0x68bffffdfff6c6f0 0x345ffffefffb6378 0xbffbffffffffc7f1 0xdffdffffffffe3f8

def z137 : W := mkw 0x200370c18700c4d0 0x1001b860c3806268 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z138 : W := mkw 0x18559f00e8073024 0x0c2acf8074039812 0xcf2bff00e007f800 0xe795ff807003fc00

def z139 : W := mkw 0xb957f2899423e448 0x5cabf944ca11f224 0x8409e0000003c000 0x4204f0000001e000

def z140 : W := mkw 0x02000412224c1bb6 0x8100020911260ddb 0x7996038f1e3c3fff 0xbccb01c78f1e1fff

def z141 : W := mkw 0x07cfdffe2247bfb0 0x03e7efff1123dfd8 0xffebffffe7c7fff0 0xfff5fffff3e3fff8

def z142 : W := mkw 0x003dfbedddb16048 0x001efdf6eed8b024 0xdffffffffffff87f 0xeffffffffffffc3f

def z143 : W := mkw 0x58d5bf51f947726c 0x2c6adfa8fca3b936 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z144 : W := mkw 0xa10200020209edda 0x508100010104f6ed 0xf00c00000007fffe 0xf80600000003ffff

def z145 : W := mkw 0x00000000224800b6 0x800000001124005b 0x100400000000007e 0x080200000000003f

def z146 : W := mkw 0x10548b005801300c 0x082a45802c009806 0x410403001800380e 0x208201800c001c07

def z147 : W := mkw 0x688260d1a740c6f0 0x34413068d3a06378 0x30e000f1e7c007f0 0x18700078f3e003f8

def z148 : W := mkw 0x0028e2ed15b00000 0x001471768ad80000 0x0dd3e3ff1ff80001 0x06e9f1ff8ffc0000

def z149 : W := mkw 0x0215bf37fadc1bb6 0x810adf9bfd6e0ddb 0x7ff7fffffffc3fff 0xbffbfffffffe1fff

def z150 : W := mkw 0x0000608104000000 0x0000304082000000 0x0c83e08106000000 0x0641f04083000000

def z151 : W := mkw 0xa7cfffff162fffda 0x53e7ffff8b17ffed 0xffdfffff1e3fffff 0xffefffff8f1fffff

def z152 : W := mkw 0x0000090048000000 0x0000048024000000 0x0b221f01f8000000 0x05910f80fc000000

def z153 : W := mkw 0x0000e28914200000 0x000071448a100000 0x0401e00000000000 0x0200f00000000000

def z154 : W := mkw 0x07cecbfe0001bf00 0x03e765ff0000df80 0x61c003fe00003f80 0x30e001ff00001fc0

def z155 : W := mkw 0xa102e28b7ef9edfe 0xd0817145bf7cf6ff 0xfdbfe38fffffffff 0xfedff1c7ffffffff

def z156 : W := mkw 0x07cfd2fe0003af00 0x03e7e97f0001d780 0xa4c9e0fe0003c780 0x5264f07f0001e3c0

def z157 : W := mkw 0x8100820a1229299a 0x40804105091494cd 0x7996038f1e3c3fff 0xbccb01c78f1e1fff

def z158 : W := mkw 0x003c8b2c58b00000 0x001e45962c580000 0x0110030e18380001 0x008801870c1c0000

def z159 : W := mkw 0x008350c000028400 0x0041a86000014200 0x8409e0000003c000 0x4204f0000001e000

def z160 : W := mkw 0xb8102001fe2840fe 0x5c081000ff14207f 0x10340001fe38007f 0x081a0000ff1c003f

def z161 : W := mkw 0xb957ff8bfe2ffdfe 0x5cabffc5ff17feff 0xffbfff8ffe3fffff 0xffdfffc7ff1fffff

def z162 : W := mkw 0x0000c28800000000 0x0000614400000000 0x0d83e38e00000000 0x06c1f1c700000000

def z163 : W := mkw 0xa13ffbefdfb9edda 0x509ffdf7efdcf6ed 0xffffffffffffffff 0xffffffffffffffff

def z164 : W := mkw 0x0708002e00000900 0x0384001700000480 0x0000000e00000000 0x0000000700000000

def z165 : W := mkw 0x107dfbedddb1300c 0x083efdf6eed89806 0x4ff7fffffff8380f 0x27fbfffffffc1c07

def z166 : W := mkw 0x078b54fe00068f00 0x03c5aa7f00034780 0xaecbfcfe0007c780 0xd765fe7f0003e3c0

def z167 : W := mkw 0x1855bf01fadf70fe 0x8c2adf80fd6fb87f 0xdf3fff01fffff87f 0xef9fff80fffffc3f

def z168 : W := mkw 0x68002411a74442f0 0x34001208d3a22178 0x3ae21cf1e7c407f0 0x9d710e78f3e203f8

def z169 : W := mkw 0xa102408804208400 0x5081204402104200 0x0000000000000000 0x0000000000000000

def z170 : W := mkw 0x0000af017805706c 0x00005780bc02b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z171 : W := mkw 0x200260830608cdd2 0x10013041830466e9 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z172 : W := mkw 0x187dffedfdb61024 0x0c3efff6fedb0812 0x0ff3fffffff80001 0x07f9fffffffc0000

def z173 : W := mkw 0x023d1d74e9d41224 0x811e8eba74ea0912 0x02601c70e1c00000 0x01300e3870e00000

def z174 : W := mkw 0x48811450a1460220 0x24408a2850a30110 0x02601c70e1c00000 0x01300e3870e00000

def z175 : W := mkw 0x010fdbee0001ad00 0x0087edf70000d680 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z176 : W := mkw 0x07cfdffe6807bf24 0x03e7efff3403df92 0xffeffffff807fffe 0xfff7fffffc03ffff

def z177 : W := mkw 0x000004106adc02b6 0x80000208356e015b 0x3af61cf1fffc07ff 0x9d7b0e78fffe03ff

def z178 : W := mkw 0x6fcfdffe2247fff0 0x37e7efff1123fff8 0xffcbfffe0007fff0 0xffe5ffff0003fff8

def z179 : W := mkw 0x0045920000032000 0x0022c90000019000 0x8409e0000003c000 0x4204f0000001e000

def z180 : W := mkw 0x08013d01e8065064 0x04009e80f4032832 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z181 : W := mkw 0x58d51d50e9461224 0x2c6a8ea874a30912 0x02601c70e1c00000 0x01300e3870e00000

def z182 : W := mkw 0x000009264a980992 0x00000493254c04c9 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z183 : W := mkw 0x00302925ddb00000 0x00181492eed80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z184 : W := mkw 0x48000000a1400020 0x2400000050a00010 0x00200000e1c00000 0x0010000070e00000

def z185 : W := mkw 0x002840c805200000 0x0014206402900000 0x0000000000000000 0x0000000000000000

def z186 : W := mkw 0x18113401f806406c 0x0c089a00fc032036 0x9e2ffc01f807c07e 0xcf17fe00fc03e03f

def z187 : W := mkw 0x68302001fff040f0 0x34181000fff82078 0x10300001fff80071 0x08180000fffc0038

def z188 : W := mkw 0x4a811d74e9d61224 0xa5408eba74eb0912 0x02601c70e1c00000 0x01300e3870e00000

def z189 : W := mkw 0x187dbf2df8b7706c 0x0c3edf96fc5bb836 0xdf3fff0ff83ff87f 0xef9fff87fc1ffc3f

def z190 : W := mkw 0x68bff6d9b766c6f0 0x345ffb6cdbb36378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z191 : W := mkw 0x68813451a74642f0 0x34409a28d3a32178 0x12601c71e7c00070 0x09300e38f3e00038

def z192 : W := mkw 0xa302e69b366dfffe 0xd181734d9b36ffff 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z193 : W := mkw 0x0782001200008f00 0x03c1000900004780 0x2000000000000780 0x10000000000003c0

def z194 : W := mkw 0x6a820412224edff6 0xb541020911276ffb 0xf00c00000007fffe 0xf80600000003ffff

def z195 : W := mkw 0x1054ab015801704c 0x082a5580ac00b826 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z196 : W := mkw 0x0200002600980902 0x81000013004c0481 0x0010000e00380001 0x00080007001c0000

def z197 : W := mkw 0x07cfdffc0007b600 0x03e7effe0003db00 0x8649fc700003c000 0x4324fe380001e000

def z198 : W := mkw 0x07cfdffe4897bf00 0x03e7efff244bdf80 0xeffbffffffffff81 0xf7fdffffffffffc0

def z199 : W := mkw 0x6fc374d3a747fff0 0x37e1ba69d3a3fff8 0xfeebfcf1e7c7fff0 0xff75fe78f3e3fff8

def z200 : W := mkw 0x1a551d34e8d61224 0x8d2a8e9a746b0912 0x02601c70e1c00000 0x01300e3870e00000

def z201 : W := mkw 0x608240c005008400 0x3041206002804200 0x0000000000000000 0x0000000000000000

def z202 : W := mkw 0xa78ae2ff1629efda 0x53c5717f8b14f7ed 0xfddfe3ff1e3fffff 0xfeeff1ff8f1fffff

def z203 : W := mkw 0x0fcfffffa007ff60 0x07e7ffffd003ffb0 0xffebffffe007fff0 0xfff5fffff003fff8

def z204 : W := mkw 0x0102408a00008d00 0x0081204500004680 0x2080008e00000780 0x10400047000003c0

def z205 : W := mkw 0x0000000202080992 0x00000001010404c9 0x2090008e06380781 0x10480047031c03c0

def z206 : W := mkw 0x0302cfbe6addbfb6 0x818167df356edfdb 0xffffffffffffffff 0xffffffffffffffff

def z207 : W := mkw 0xa302e2bf16f9efda 0xd181715f8b7cf7ed 0xfddfe3ff1fffffff 0xfeeff1ff8fffffff

def z208 : W := mkw 0x023dfbefddb81906 0x811efdf7eedc0c83 0x4ff7fffffff8380f 0x27fbfffffffc1c07

def z209 : W := mkw 0x05cfd2ca0003ad00 0x02e7e9650001d680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z210 : W := mkw 0x60aa40fc07f08690 0x3055207e03f84348 0x20d000fe07f80781 0x1068007f03fc03c0

def z211 : W := mkw 0x06cd9f7400073200 0x0366cfba00039900 0xcf4bff700007f800 0xe7a5ffb80003fc00

def z212 : W := mkw 0x17dfdffe5807bf0c 0x0befefff2c03df86 0xefcffffe1807ff8e 0xf7e7ffff0c03ffc7

def z213 : W := mkw 0x1855bf25f897706c 0x0c2adf92fc4bb836 0xdffffffffffff87f 0xeffffffffffffc3f

def z214 : W := mkw 0x0001f2c995200000 0x0000f964ca900000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z215 : W := mkw 0x06cd1d7468d61224 0x83668eba346b0912 0x02601c70e1c00000 0x01300e3870e00000

def z216 : W := mkw 0x08013411a24642f0 0x04009a08d1232178 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z217 : W := mkw 0x78c374d1a747f6fc 0x3c61ba68d3a3fb7e 0xfeeffcf1e7c7fffe 0xff77fe78f3e3ffff

def z218 : W := mkw 0x20002001060040d0 0x1000100083002068 0x1000000106000070 0x0800000083000038

def z219 : W := mkw 0xa78a40fe06288f92 0x53c5207f031447c9 0x20d000fe06380781 0x1068007f031c03c0

def z220 : W := mkw 0xa13ff2c99521e448 0x509ff964ca90f224 0x8409e0000003c000 0x4204f0000001e000

def z221 : W := mkw 0x0035bb01ddb00000 0x001add80eed80000 0x0f33ff01fff80001 0x0799ff80fffc0000

def z222 : W := mkw 0x18102001fad840fe 0x8c081000fd6c207f 0x10340001fff8007f 0x081a0000fffc003f

def z223 : W := mkw 0xa30240be06f88f92 0xd181205f037c47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z224 : W := mkw 0xa000000006280092 0x5000000003140049 0x0010000006380001 0x00080000031c0000

def z225 : W := mkw 0x18559f00f807302c 0x0c2acf807c039816 0x43241f00f800380e 0x21920f807c001c07

def z226 : W := mkw 0xa0302001dfb840da 0x50181000efdc206d 0x10340001fff8007f 0x081a0000fffc003f

def z227 : W := mkw 0x003d1964c9900000 0x001e8cb264c80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z228 : W := mkw 0x02000d366adc1bb6 0x8100069b356e0ddb 0x22f01cfee7f80781 0x11780e7f73fc03c0

def z229 : W := mkw 0xe8002001b76840fa 0x74001000dbb4207d 0x10340001fff8007f 0x081a0000fffc003f

def z230 : W := mkw 0x83008b2e58b9390e 0xc18045972c5c9c87 0x4114030e1838380f 0x208a01870c1c1c07

def z231 : W := mkw 0x2002408006008490 0x1001204003004248 0x2080008006000780 0x10400040030003c0

def z232 : W := mkw 0x12548b265899390e 0x892a45932c4c9c87 0x4114030e1838380f 0x208a01870c1c1c07

def z233 : W := mkw 0x003d104081000000 0x001e882040800000 0x0000000000000000 0x0000000000000000

def z234 : W := mkw 0x023dffffddb41b00 0x011effffeeda0d80 0x6ff3fffffffc3f81 0xb7f9fffffffe1fc0

def z235 : W := mkw 0x68bffbedddb2c440 0x345ffdf6eed96220 0x8ffbfffffffbc001 0x47fdfffffffde000

def z236 : W := mkw 0x06cd1d7600061b00 0x03668ebb00030d80 0x6bc21ffe00043f80 0xb5e10fff00021fc0

def z237 : W := mkw 0x1ddff2c99003e448 0x0eeff964c801f224 0x8409e0000003c000 0x4204f0000001e000

def z238 : W := mkw 0x810000020009290a 0x4080000100049485 0x400400000000380e 0x2002000000001c07

def z239 : W := mkw 0x054c820800012000 0x02a6410400009000 0x0000000000000000 0x0000000000000000

def z240 : W := mkw 0x1855bb01d803704c 0x0c2add80ec01b826 0xc50de3001803f80e 0x6286f1800c01fc07

def z241 : W := mkw 0x05cfd6d80007a600 0x02e7eb6c0003d300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z242 : W := mkw 0x06cd1d7400061200 0x03668eba00030900 0x02401c7000000000 0x01200e3800000000

def z243 : W := mkw 0xb9420402220ffdfe 0x5ca102011107feff 0xf00c00000007fffe 0xf80600000003ffff

def z244 : W := mkw 0xe88374d1b76ec6fa 0x7441ba68dbb7637d 0xbefffcf1ffffc7ff 0xdf7ffe78ffffe3ff

def z245 : W := mkw 0x000ddbec48900000 0x0006edf624480000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z246 : W := mkw 0x200264912644c6f0 0x1001324893226378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z247 : W := mkw 0x020009266ad819b6 0x81000493356c0cdb 0x5134030ffff8387f 0x289a0187fffc1c3f

def z248 : W := mkw 0x18302001fdb0406c 0x0c181000fed82036 0x10340001fff8007f 0x081a0000fffc003f

def z249 : W := mkw 0x074c8b2e48993906 0x83a64597244c9c83 0x4114030e1838380f 0x208a01870c1c1c07

def z250 : W := mkw 0x101000005800000c 0x080800002c000006 0x000400001800000e 0x000200000c000007

def z251 : W := mkw 0x87cfdffe102fbf0a 0x43e7efff0817df85 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z252 : W := mkw 0x023dfffffffc1bb6 0x811efffffffe0ddb 0x7ff7fffffffc3fff 0xbffbfffffffe1fff

def z253 : W := mkw 0x18400d006807706c 0x0c2006803403b836 0xdb2e1f01f807f87e 0xed970f80fc03fc3f

def z254 : W := mkw 0x1055bb01d801300c 0x082add80ec009806 0x4f27ff01f800380e 0x2793ff80fc001c07

def z255 : W := mkw 0x0000a20110000000 0x0000510088000000 0x0d03e30118000000 0x0681f1808c000000

def z256 : W := mkw 0x1fdfdffee807bf24 0x0fefefff7403df92 0xefebfffee007ff80 0xf7f5ffff7003ffc0

def z257 : W := mkw 0x78d7f6d1b747e6f8 0x3c6bfb68dba3f37c 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z258 : W := mkw 0x1edd1d74e8061224 0x0f6e8eba74030912 0x02601c70e0000000 0x01300e3870000000

def z259 : W := mkw 0x0000000000000000 0x0000000000000000 0x590603011804387e 0xac8301808c021c3f

def z260 : W := mkw 0x06fd1d74c9961200 0x037e8eba64cb0900 0x02601c70e1c00000 0x01300e3870e00000

def z261 : W := mkw 0x0200092448901004 0x8100049224480802 0x0000000000000000 0x0000000000000000

def z262 : W := mkw 0xe18240da07688f92 0x70c1206d03b447c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z263 : W := mkw 0x6a002d37efdc5bf6 0xb500169bf7ee2dfb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z264 : W := mkw 0xe9bfffffffffeffa 0x74dffffffffff7fd 0xffffffffffffffff 0xffffffffffffffff

def z265 : W := mkw 0x0000408804200000 0x0000204402100000 0x0090008e06380001 0x00480047031c0000

def z266 : W := mkw 0x0200efbf7efc1bb6 0x810077dfbf7e0ddb 0x7ff7fffffffc3fff 0xbffbfffffffe1fff

def z267 : W := mkw 0x688370d18742c6d0 0x3441b868c3a16368 0xa4c9e0f007c3c780 0x5264f07803e1e3c0

def z268 : W := mkw 0x0015bb25d8900000 0x000add92ec480000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z269 : W := mkw 0x000174d1a74402b0 0x0000ba68d3a20158 0x3ee3fcf1e7c407f0 0x9f71fe78f3e203f8

def z270 : W := mkw 0x003dfbedddb00000 0x001efdf6eed80000 0x0511e30e18380001 0x0288f1870c1c0000

def z271 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z272 : W := mkw 0x0000820000012000 0x0000410000009000 0xcd0be3000007f800 0xe685f1800003fc00

def z273 : W := mkw 0x1a400d366adf7bfe 0x8d20069b356fbdff 0xfbfe1fffffffffff 0xfdff0fffffffffff

def z274 : W := mkw 0x0001140000060000 0x00008a0000030000 0x8e0bfc000007c000 0xc705fe000003e000

def z275 : W := mkw 0x02302d37fffc1bb6 0x8118169bfffe0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z276 : W := mkw 0xa000200114204048 0x500010008a102024 0x0000000000000000 0x0000000000000000

def z277 : W := mkw 0x078a4dfe00049f00 0x03c526ff00024f80 0x6bc21ffe00043f80 0xb5e10fff00021fc0

def z278 : W := mkw 0x0200003602d80b92 0x8100001b016c05c9 0x79d603ff1ffc3fff 0xbceb01ff8ffe1fff

def z279 : W := mkw 0x18548f007807706c 0x0c2a47803c03b836 0xd10c03001807f87e 0xe88601800c03fc3f

def z280 : W := mkw 0xa3024dbe6efc9fb6 0xd18126df377e4fdb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z281 : W := mkw 0xa7cfdffe062fbf92 0x53e7efff0317dfc9 0xefdbfffe063fff81 0xf7edffff031fffc0

def z282 : W := mkw 0x0000000200000900 0x0000000100000480 0x6982038e00043f80 0xb4c101c700021fc0

def z283 : W := mkw 0x18102d01f804506c 0x0c081680fc022836 0x5b261f01f804387e 0xad930f80fc021c3f

def z284 : W := mkw 0x074ddbee00013900 0x03a6edf700009c80 0x4fc3fffe00003800 0x27e1ffff00001c00

def z285 : W := mkw 0x00bffffdddb68600 0x005ffffeeedb4300 0xaffbffffffffc781 0xd7fdffffffffe3c0

def z286 : W := mkw 0x07cd9f7e00073b00 0x03e6cfbf00039d80 0x43401f7e00003800 0x21a00fbf00001c00

def z287 : W := mkw 0xe983f2c99523e448 0x74c1f964ca91f224 0x8409e0000003c000 0x4204f0000001e000

def z288 : W := mkw 0x0815bf01f8064060 0x040adf80fc032030 0x9f2bff01f807c070 0xcf95ff80fc03e038

def z289 : W := mkw 0x003dfffdfff402b0 0x001efffefffa0158 0x3ff3fffffffc07f1 0x9ff9fffffffe03f8

def z290 : W := mkw 0x0000092448900000 0x0000049224480000 0x0110030e18380001 0x008801870c1c0000

def z291 : W := mkw 0xa183f6db162fefda 0x50c1fb6d8b17f7ed 0xffdfffff1e3fffff 0xffefffff8f1fffff

def z292 : W := mkw 0x688370c1a742c4f0 0x3441b860d3a16278 0x9429e001e7c3c070 0x4a14f000f3e1e038

def z293 : W := mkw 0xa7cfffff7efffffe 0xd3e7ffffbf7fffff 0xffffffffffffffff 0xffffffffffffffff

def z294 : W := mkw 0xa102e28b1429ed4a 0x508171458a14f6a5 0xc51de30e183bf80f 0x628ef1870c1dfc07

def z295 : W := mkw 0x10548f007805302c 0x082a47803c029816 0x5b261f01f804387e 0xad930f80fc021c3f

def z296 : W := mkw 0x683dfbedfff040f0 0x341efdf6fff82078 0x1ff3fffffff80071 0x0ff9fffffffc0038

def z297 : W := mkw 0x02835df600069f00 0x0141aefb00034f80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z298 : W := mkw 0x004ddfec00073000 0x0026eff600039800 0xcfcbfffe0007f800 0xe7e5ffff0003fc00

def z299 : W := mkw 0x02000412224c1bb6 0x8100020911260ddb 0x7ae61cf1e7c43ffe 0xbd730e78f3e21fff

def z300 : W := mkw 0x0183d6da0007af00 0x00c1eb6d0003d780 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z301 : W := mkw 0xe902e28bb769edfa 0x74817145dbb4f6fd 0xfdbfe38fffffffff 0xfedff1c7ffffffff

def z302 : W := mkw 0x0000000002080092 0x0000000001040049 0x101400011e38007f 0x080a00008f1c003f

def z303 : W := mkw 0x187d1d64e9961024 0x0c3e8eb274cb0812 0x02601c70e1c00000 0x01300e3870e00000

def z304 : W := mkw 0xa102e2891629e4da 0x508171448b14f26d 0x941de0011e3bc07f 0x4a0ef0008f1de03f

def z305 : W := mkw 0x07ffffff9527bf00 0x03ffffffca93df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z306 : W := mkw 0xa102e28b1629edda 0x508171458b14f6ed 0xa499e08e063bc781 0x524cf047031de3c0

def z307 : W := mkw 0xa132e28bdfb9edda 0x50997145efdcf6ed 0xfdbfe38fffffffff 0xfedff1c7ffffffff

def z308 : W := mkw 0x0102c2880001a400 0x008161440000d200 0x8409e0000003c000 0x4204f0000001e000

def z309 : W := mkw 0x68013401a74640f0 0x34009a00d3a32078 0x9e2bfc01e7c7c070 0xcf15fe00f3e3e038

def z310 : W := mkw 0x1855bf11fa4772fc 0x0c2adf88fd23b97e 0xffeffff1ffc7fffe 0xfff7fff8ffe3ffff

def z311 : W := mkw 0x688244d02746c6f0 0x3441226813a36378 0xb0c800f007c7c7f0 0xd864007803e3e3f8

def z312 : W := mkw 0x003ddbec58b00000 0x001eedf62c580000 0x0fd3fffe18380001 0x07e9ffff0c1c0000

def z313 : W := mkw 0x07aa40fe05b08f00 0x03d5207f02d84780 0x20d000fe07f80781 0x1068007f03fc03c0

def z314 : W := mkw 0x00000d006adc10b6 0x80000680356e085b 0x5b361f01fffc387f 0xad9b0f80fffe1c3f

def z315 : W := mkw 0x0000200185000000 0x00001000c2800000 0x00200001e7c00000 0x00100000f3e00000

def z316 : W := mkw 0x0200092600001900 0x0100049300000c80 0x4100030e00003800 0x2080018700001c00

def z317 : W := mkw 0xf9d7ffdbff6ffffe 0x7cebffedffb7ffff 0xffffffffffffffff 0xffffffffffffffff

def z318 : W := mkw 0x0015b20190000000 0x000ad900c8000000 0x0401e00000000000 0x0200f00000000000

def z319 : W := mkw 0xefcfffffb76ffffa 0x77e7ffffdbb7fffd 0xffffffffffffffff 0xffffffffffffffff

def z320 : W := mkw 0x60bffbfddff08690 0x305ffdfeeff84348 0x2ff3fffffff80781 0x17f9fffffffc03c0

def z321 : W := mkw 0x0030000058b00000 0x001800002c580000 0x0010000018380001 0x000800000c1c0000

def z322 : W := mkw 0x0000001002400290 0x0000000801200148 0x20c000f007c00780 0x1060007803e003c0

def z323 : W := mkw 0x07cfdffe224fbfb6 0x83e7efff1127dfdb 0xffcffffe0007fffe 0xffe7ffff0003ffff

def z324 : W := mkw 0xe983f2cb972bedda 0x74c1f965cb95f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z325 : W := mkw 0xa03dfbeddfb840da 0x501efdf6efdc206d 0x1ff7fffffff8007f 0x0ffbfffffffc003f

def z326 : W := mkw 0x00c7dfd00007b600 0x0063efe80003db00 0xefcbfff00007ff80 0xf7e5fff80003ffc0

def z327 : W := mkw 0x2002e2811601e4d8 0x100171408b00f26c 0xfd8fe3811e07fffe 0xfec7f1c08f03ffff

def z328 : W := mkw 0x003dffedfdb41024 0x001efff6feda0812 0x5ff7fffffffc387f 0xaffbfffffffe1c3f

def z329 : W := mkw 0xb855bf01fe2f70fe 0x5c2adf80ff17b87f 0xdf3fff01fe3ff87f 0xef9fff80ff1ffc3f

def z330 : W := mkw 0x0a013d37eade5bf6 0x85009e9bf56f2dfb 0xffffffffffffffff 0xffffffffffffffff

def z331 : W := mkw 0x6ffffffffff7fff0 0x37fffffffffbfff8 0xfffbfffffffffff1 0xfffdfffffffffff8

def z332 : W := mkw 0x07c2c69a0007bf00 0x03e1634d0003df80 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z333 : W := mkw 0x6983f6dba747eff0 0x34c1fb6dd3a3f7f8 0xffebffffe7c7fff0 0xfff5fffff3e3fff8

def z334 : W := mkw 0xa102608b0628cdd2 0x50813045831466e9 0xbc9be08f063fc7f1 0xde4df047831fe3f8

def z335 : W := mkw 0x78d7bf11fa47f6fc 0x3c6bdf88fd23fb7e 0xff2fff01f807fffe 0xff97ff80fc03ffff

def z336 : W := mkw 0x06cddffc00061200 0x0366effe00030900 0x0fc3fffe00000000 0x07e1ffff00000000

def z337 : W := mkw 0x0000a203120969da 0x000051018904b4ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z338 : W := mkw 0x1eddbf75f807726c 0x0f6edfbafc03b936 0xdf6fff71f807f87e 0xefb7ffb8fc03fc3f

def z339 : W := mkw 0x1840040020061024 0x0c20020010030812 0x0000000000000000 0x0000000000000000

def z340 : W := mkw 0x022840fe07f80b92 0x8114207f03fc05c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z341 : W := mkw 0x0000000202080992 0x00000001010404c9 0x7004000000043ffe 0xb802000000021fff

def z342 : W := mkw 0x6dcff6d9a747e6f0 0x36e7fb6cd3a3f378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z343 : W := mkw 0x0002408000008400 0x0001204000004200 0xac8be0800007c780 0xd645f0400003e3c0

def z344 : W := mkw 0x800000001028000a 0x4000000008140005 0x001400001838000f 0x000a00000c1c0007

def z345 : W := mkw 0x000d196400000000 0x00068cb200000000 0x02401c7000000000 0x01200e3800000000

def z346 : W := mkw 0x02000d366adc1bb6 0x8100069b356e0ddb 0x7114030e183c3fff 0xb88a01870c1e1fff

def z347 : W := mkw 0x1855b201f803606c 0x0c2ad900fc01b036 0x942de001f803c07e 0x4a16f000fc01e03f

def z348 : W := mkw 0xe9820412224feffa 0x74c102091127f7fd 0xf00c00000007fffe 0xf80600000003ffff

def z349 : W := mkw 0x78fffffdfff7f6fc 0x3c7ffffefffbfb7e 0xffffffffffffffff 0xffffffffffffffff

def z350 : W := mkw 0x088374d1a006c660 0x0441ba68d0036330 0xbeebfcf1e007c7f0 0xdf75fe78f003e3f8

def z351 : W := mkw 0x0081145000060200 0x00408a2800030100 0x02401c7000000000 0x01200e3800000000

def z352 : W := mkw 0x1a7dffffffff7bfe 0x8d3effffffffbdff 0xffffffffffffffff 0xffffffffffffffff

def z353 : W := mkw 0x003860edddb00000 0x001c3076eed80000 0x00f000fffff80001 0x0078007ffffc0000

def z354 : W := mkw 0x688374d1a746c6f0 0x3441ba68d3a36378 0xb409e0000007c7f0 0xda04f0000003e3f8

def z355 : W := mkw 0x0055bf01d8073000 0x002adf80ec039800 0xcf2bff01f807f800 0xe795ff80fc03fc00

def z356 : W := mkw 0x8100820810212008 0x4080410408109004 0x0000000000000000 0x0000000000000000

def z357 : W := mkw 0x078a4dfe6adc9fb6 0x83c526ff356e4fdb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z358 : W := mkw 0x020000366ad80bb6 0x8100001b356c05db 0x30f400fffff807ff 0x187a007ffffc03ff

def z359 : W := mkw 0x6a8374f7a7decff2 0xb541ba7bd3ef67f9 0xbefbfcffe7ffc7f1 0xdf7dfe7ff3ffe3f8

def z360 : W := mkw 0x6a820d366adedff6 0xb541069b356f6ffb 0xfbfe1fffffffffff 0xfdff0fffffffffff

def z361 : W := mkw 0x4fcfdffea147bf20 0x27e7efff50a3df90 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z362 : W := mkw 0x00459f0068073024 0x0022cf8034039812 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z363 : W := mkw 0x07cfffff1427bf00 0x03e7ffff8a13df80 0xefdbffff1e3fff81 0xf7edffff8f1fffc0

def z364 : W := mkw 0x1a55bf35f8d7726c 0x8d2adf9afc6bb936 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z365 : W := mkw 0x813c8b2e58b9290a 0x409e45972c5c9485 0x4114030e1838380f 0x208a01870c1c1c07

def z366 : W := mkw 0x07cfdffe489fbf06 0x83e7efff244fdf83 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z367 : W := mkw 0x002ddbec05b00000 0x0016edf602d80000 0x0fd3fffe07f80001 0x07e9ffff03fc0000

def z368 : W := mkw 0x0200af377add7bfe 0x8100579bbd6ebdff 0xffffffffffffffff 0xffffffffffffffff

def z369 : W := mkw 0x000150c000000000 0x0000a86000000000 0x0ec3fcf000000000 0x0761fe7800000000

def z370 : W := mkw 0x074ecbae0001bd00 0x03a765d70000de80 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z371 : W := mkw 0x6f8b74ffa746cff0 0x37c5ba7fd3a367f8 0xbeebfcffe7c7c7f0 0xdf75fe7ff3e3e3f8

def z372 : W := mkw 0x185dffedf807706c 0x0c2efff6fc03b836 0xdfeffffff807f87e 0xeff7fffffc03fc3f

def z373 : W := mkw 0xa3020d366addfffe 0xd181069b356effff 0xfbfe1fffffffffff 0xfdff0fffffffffff

def z374 : W := mkw 0xb957bf03fa0ffdfe 0x5cabdf81fd07feff 0xff2fff01f807fffe 0xff97ff80fc03ffff

def z375 : W := mkw 0x187dbf65f997706c 0x0c3edfb2fccbb836 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z376 : W := mkw 0x0082041000068600 0x0041020800034300 0xa00800000007c780 0xd00400000003e3c0

def z377 : W := mkw 0x013ffbefddb1ad00 0x009ffdf7eed8d680 0xeffbffffffffff81 0xf7fdffffffffffc0

def z378 : W := mkw 0x0020000005b00000 0x0010000002d80000 0x0010000007f80001 0x0008000003fc0000

def z379 : W := mkw 0x07c20412224fbfb6 0x83e102091127dfdb 0xf00c00000007fffe 0xf80600000003ffff

def z380 : W := mkw 0x688374d3a74ecff2 0x3441ba69d3a767f9 0xffffffffffffffff 0xffffffffffffffff

def z381 : W := mkw 0x02000d26689c1926 0x81000693344e0c93 0x5b361f0ff83c387f 0xad9b0f87fc1e1c3f

def z382 : W := mkw 0x0000820010012008 0x0000410008009004 0x410403001800380e 0x208201800c001c07

def z383 : W := mkw 0x78d77dd1ef46d6f4 0x3c6bbee8f7a36b7a 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z384 : W := mkw 0x07cfdffe020fbf92 0x03e7efff0107dfc9 0xffdfffff1e3fffff 0xffefffff8f1fffff

def z385 : W := mkw 0x688370c18702c4d0 0x3441b860c3816268 0xbc8be0810607c7f0 0xde45f0408303e3f8

def z386 : W := mkw 0xa102e28b16288d92 0x508171458b1446c9 0x2d93e38f1e380781 0x16c9f1c78f1c03c0

def z387 : W := mkw 0x003dbb65d9900000 0x001eddb2ecc80000 0x0f63ff71f9c00000 0x07b1ffb8fce00000

def z388 : W := mkw 0x48bdfffdfdf60220 0x245efffefefb0110 0x0ff3fffffff80001 0x07f9fffffffc0000

def z389 : W := mkw 0x688374d1efdec6f6 0xb441ba68f7ef637b 0xbefffcf1ffffc7ff 0xdf7ffe78ffffe3ff

def z390 : W := mkw 0x1840a6013007706c 0x0c2053009803b836 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z391 : W := mkw 0x183dfbedfdb0406c 0x0c1efdf6fed82036 0x1ff7fffffff8007f 0x0ffbfffffffc003f

def z392 : W := mkw 0x05cfdbec0003a400 0x02e7edf60001d200 0x8fcbfffe0003c000 0x47e5ffff0001e000

def z393 : W := mkw 0x4881104081020000 0x2440882040810000 0x0000000000000000 0x0000000000000000

def z394 : W := mkw 0x0000e28b16280992 0x000071458b1404c9 0x7d97e38f1e3c3fff 0xbecbf1c78f1e1fff

def z395 : W := mkw 0x008374d185068600 0x0041ba68c2834300 0xaeebfcf1e7c7c780 0xd775fe78f3e3e3c0

def z396 : W := mkw 0x003d59eccdb00000 0x001eacf666d80000 0x02f01cfee7f80001 0x01780e7f73fc0000

def z397 : W := mkw 0x04cd104000020000 0x0266882000010000 0x0000000000000000 0x0000000000000000

def z398 : W := mkw 0x0801b601b0076068 0x0400db00d803b034 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z399 : W := mkw 0x1855bf0190077048 0x0c2adf80c803b824 0xcf0bff000007f800 0xe785ff800003fc00

def z400 : W := mkw 0x003dfbefdfb80992 0x001efdf7efdc04c9 0x7ff7fffffffc3fff 0xbffbfffffffe1fff

def z401 : W := mkw 0x1a102d37fadc5bfe 0x8d08169bfd6e2dff 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z402 : W := mkw 0xa2002d377efc5bfe 0xd100169bbf7e2dff 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z403 : W := mkw 0x000179e5cd900000 0x0000bcf2e6c80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z404 : W := mkw 0x05fffbedddb3a400 0x02fffdf6eed9d200 0x8ffbfffffffbc001 0x47fdfffffffde000

def z405 : W := mkw 0x02000d3668d41b24 0x8100069b346a0d92 0x6be21ffee1c43f80 0xb5f10fff70e21fc0

def z406 : W := mkw 0xa903f68bb62fedfa 0x5481fb45db17f6fd 0xffbfff8ffe3fffff 0xffdfffc7ff1fffff

def z407 : W := mkw 0x1855bf03fa0f79fe 0x0c2adf81fd07bcff 0xffbfff8ffe3fffff 0xffdfffc7ff1fffff

def z408 : W := mkw 0x0200003600000b00 0x0100001b00000580 0x20c000fe00000780 0x1060007f000003c0

def z409 : W := mkw 0x0102e28b1001ed48 0x008171458800f6a4 0xfd8fe38f1807fffe 0xfec7f1c78c03ffff

def z410 : W := mkw 0x0001300180000000 0x00009800c0000000 0x0e23fc01e0000000 0x0711fe00f0000000

def z411 : W := mkw 0x07cfffff8507bf00 0x03e7ffffc283df80 0xefebffffe7c7ff80 0xf7f5fffff3e3ffc0

def z412 : W := mkw 0x06cd1d766ade1bb6 0x83668ebb356f0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z413 : W := mkw 0xa7ffffffdfbfffda 0x53ffffffefdfffed 0xffffffffffffffff 0xffffffffffffffff

def z414 : W := mkw 0x48813451a1464260 0x24409a28d0a32130 0x9e6bfc71e1c7c070 0xcf35fe38f0e3e038

def z415 : W := mkw 0x1840000000036048 0x0c2000000001b024 0x800800000003c000 0x400400000001e000

def z416 : W := mkw 0x1855bf01f8061024 0x0c2adf80fc030812 0x0f23ff01f8000000 0x0791ff80fc000000

def z417 : W := mkw 0x789374d1ff46c6fc 0x3c49ba68ffa3637e 0xbeeffcf1ffc7c7fe 0xdf77fe78ffe3e3ff

def z418 : W := mkw 0x0302cfbe0005bf00 0x018167df0002df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z419 : W := mkw 0x1854ab01f801706c 0x0c2a5580fc00b836 0x51240301f800387e 0x28920180fc001c3f

def z420 : W := mkw 0x003dfbedfff800b6 0x801efdf6fffc005b 0x1ff7fffffff8007f 0x0ffbfffffffc003f

def z421 : W := mkw 0xa13ffbedddb1e448 0x509ffdf6eed8f224 0x8ffbfffffffbc001 0x47fdfffffffde000

def z422 : W := mkw 0x0028006401900000 0x0014003200c80000 0x0040007001c00000 0x0020003800e00000

def z423 : W := mkw 0xa102e2891421e448 0x508171448a10f224 0x8d9be38f1e3bc001 0x46cdf1c78f1de000

def z424 : W := mkw 0x6883f6d1b747e6f8 0x3441fb68dba3f37c 0xffeffff1ffc7fffe 0xfff7fff8ffe3ffff

def z425 : W := mkw 0xa12ae2ef17b9edda 0x509571778bdcf6ed 0xfddfe3ff1fffffff 0xfeeff1ff8fffffff

def z426 : W := mkw 0x1957ff8bf807fd6c 0x0cabffc5fc03feb6 0xffafff8ff807fffe 0xffd7ffc7fc03ffff

def z427 : W := mkw 0x0200043622dc0bb2 0x8100021b116e05d9 0x3af21cffe7fc07f1 0x9d790e7ff3fe03f8

def z428 : W := mkw 0xa100a20b162969da 0x508051058b14b4ed 0x5114030f1e38387f 0x288a01878f1c1c3f

def z429 : W := mkw 0x003170c1ddb00000 0x0018b860eed80000 0x0ef3fcf1fff80001 0x0779fe78fffc0000

def z430 : W := mkw 0x688200000002c440 0x3441000000016220 0x800800000003c000 0x400400000001e000

def z431 : W := mkw 0x0102e28b1421ad00 0x008171458a10d680 0xed9be38f1e3fff81 0xf6cdf1c78f1fffc0

def z432 : W := mkw 0x058a40c800008400 0x02c5206400004200 0x0000000000000000 0x0000000000000000

def z433 : W := mkw 0x0000090048001004 0x0000048024000802 0x410403001800380e 0x208201800c001c07

def z434 : W := mkw 0x1a400412224f7bfe 0x8d2002091127bdff 0xf00c00000007fffe 0xf80600000003ffff

def z435 : W := mkw 0xa102608b1628cdda 0x508130458b1466ed 0x3094008f1e3807ff 0x184a00478f1c03ff

def z436 : W := mkw 0xa12a40ee07b88d92 0x5095207703dc46c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z437 : W := mkw 0x1810200190004048 0x0c081000c8002024 0x0000000000000000 0x0000000000000000

def z438 : W := mkw 0xb957f28b962bedda 0x5cabf945cb15f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z439 : W := mkw 0x22026db76edcdff6 0x910136dbb76e6ffb 0xffffffffffffffff 0xffffffffffffffff

def z440 : W := mkw 0xb942e68b362ffdfe 0x5ca173459b17feff 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z441 : W := mkw 0xeb83fffffffffffe 0xf5c1ffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z442 : W := mkw 0xa00020017ef840fe 0xd0001000bf7c207f 0x10340001fff8007f 0x081a0000fffc003f

def z443 : W := mkw 0x078ac2fe0001af00 0x03c5617f0000d780 0xedcbe3fe0007ff80 0xf6e5f1ff0003ffc0

def z444 : W := mkw 0x0000041000040200 0x0000020800020100 0x2ac21cf000040780 0x95610e78000203c0

def z445 : W := mkw 0x1054820010012008 0x082a410008009004 0x0000000000000000 0x0000000000000000

def z446 : W := mkw 0xa10260830609edda 0x508130418304f6ed 0xfc8fe0810607fffe 0xfe47f0408303ffff

def z447 : W := mkw 0x003ccbec5db00000 0x001e65f62ed80000 0x01d003fe1ff80001 0x00e801ff0ffc0000

def z448 : W := mkw 0x68837df5efd6c6f0 0x3441befaf7eb6378 0xbffbffffffffc7f1 0xdffdffffffffe3f8

def z449 : W := mkw 0xa000e289162840da 0x500071448b14206d 0x1d97e38f1e38007f 0x0ecbf1c78f1c003f

def z450 : W := mkw 0x023c8f3e7afc1bb6 0x811e479f3d7e0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z451 : W := mkw 0x02000d366adc1bb6 0x8100069b356e0ddb 0x72641c70e1c43ffe 0xb9320e3870e21fff

def z452 : W := mkw 0x02459f366adf3bb6 0x8122cf9b356f9ddb 0xffffffffffffffff 0xffffffffffffffff

def z453 : W := mkw 0x6fc204122247fff0 0x37e102091123fff8 0xf00800000007fff0 0xf80400000003fff8

def z454 : W := mkw 0x1ddfffc9f807f46c 0x0eefffe4fc03fa36 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z455 : W := mkw 0x000dd2c800000000 0x0006e96400000000 0x0401e00000000000 0x0200f00000000000

def z456 : W := mkw 0x078fdbfe00008f00 0x03c7edff00004780 0x2fc3fffe00000780 0x17e1ffff000003c0

def z457 : W := mkw 0x07c354d20007bf00 0x03e1aa690003df80 0xeecbfcf00007ff80 0xf765fe780003ffc0

def z458 : W := mkw 0x0100820a00012900 0x0080410500009480 0x4100030e00003800 0x2080018700001c00

def z459 : W := mkw 0x3857ff81fe07f4fc 0x1c2bffc0ff03fa7e 0xffafff81fe07fffe 0xffd7ffc0ff03ffff

def z460 : W := mkw 0x688374d1a546c660 0x3441ba68d2a36330 0x8669fc70e1c3c000 0x4334fe3870e1e000

def z461 : W := mkw 0x18553d01f806506c 0x0c2a9e80fc032836 0x12241c01f800007e 0x09120e00fc00003f

def z462 : W := mkw 0x0001104081000000 0x0000882040800000 0x02601c70e1c00000 0x01300e3870e00000

def z463 : W := mkw 0x1ffffffffdb7ff6c 0x0ffffffffedbffb6 0xffffffffffffffff 0xffffffffffffffff

def z464 : W := mkw 0x187df2c995236048 0x0c3ef964ca91b024 0x8409e0000003c000 0x4204f0000001e000

def z465 : W := mkw 0xa102000202088d92 0x50810001010446c9 0x2000000000000780 0x10000000000003c0

def z466 : W := mkw 0x020009264a981996 0x81000493254c0ccb 0x7996038f1e3c3fff 0xbccb01c78f1e1fff

def z467 : W := mkw 0x0045bf0110077048 0x0022df808803b824 0xdf0fff011807f87e 0xef87ff808c03fc3f

def z468 : W := mkw 0x8100a20b1029694a 0x408051058814b4a5 0xdd1fe30f183ff87f 0xee8ff1878c1ffc3f

def z469 : W := mkw 0xa102a2031209edda 0x508151018904f6ed 0xfd0fe3011807fffe 0xfe87f1808c03ffff

def z470 : W := mkw 0x6800200185004040 0x34001000c2802020 0x0000000000000000 0x0000000000000000

def z471 : W := mkw 0x02000d346ad412b4 0x8100069a356a095a 0x3ae21cf1e7c407f0 0x9d710e78f3e203f8

def z472 : W := mkw 0x003cebad5cb00000 0x001e75d6ae580000 0x0d93e38f1e380001 0x06c9f1c78f1c0000

def z473 : W := mkw 0x0000000068000024 0x0000000034000012 0x10240001f800007e 0x08120000fc00003f

def z474 : W := mkw 0x1855b601b0076068 0x0c2adb00d803b034 0x9e2bfc01e007c070 0xcf15fe00f003e038

def z475 : W := mkw 0x678a40fe07408f90 0x33c5207f03a047c8 0x20c000fe07c00780 0x1060007f03e003c0

def z476 : W := mkw 0x68000000224040f0 0x3400000011202078 0x1000000000000070 0x0800000000000038

def z477 : W := mkw 0x1855bb01d8036048 0x0c2add80ec01b024 0x8f2bff01f803c000 0x4795ff80fc01e000

def z478 : W := mkw 0xa13ff2cb9729edda 0x509ff965cb94f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z479 : W := mkw 0x008fdffc00068600 0x0047effe00034300 0xafcbfffe0007c780 0xd7e5ffff0003e3c0

def z480 : W := mkw 0x07cfdffe02dfbf92 0x83e7efff016fdfc9 0xefdbfffe07ffff81 0xf7edffff03ffffc0

def z481 : W := mkw 0x00000d2468941024 0x00000692344a0812 0x5bf61ffffffc387f 0xadfb0ffffffe1c3f

def z482 : W := mkw 0x608370d187408690 0x3041b868c3a04348 0x2ee3fcf1e7c00780 0x1771fe78f3e003c0

def z483 : W := mkw 0x020004126adc1bb6 0x81000209356e0ddb 0x70340001fffc3fff 0xb81a0000fffe1fff

def z484 : W := mkw 0x83008f3e7afd3bbe 0xc180479f3d7e9ddf 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z485 : W := mkw 0x9955bf0bf82f796e 0x4caadf85fc17bcb7 0xdf3fff0ff83ff87f 0xef9fff87fc1ffc3f

def z486 : W := mkw 0x688370c18502c440 0x3441b860c2816220 0x8eebfcf1e7c3c000 0x4775fe78f3e1e000

def z487 : W := mkw 0xa7c20412020fffda 0x53e102090107ffed 0xf00c00000007fffe 0xf80600000003ffff

def z488 : W := mkw 0x02000d3648941b00 0x0100069b244a0d80 0x6bf21ffffffc3f81 0xb5f90ffffffe1fc0

def z489 : W := mkw 0x07cfd6da0007bf00 0x03e7eb6d0003df80 0xe409e0000007ff80 0xf204f0000003ffc0

def z490 : W := mkw 0xa5cff2c91423e448 0x52e7f9648a11f224 0x8409e0000003c000 0x4204f0000001e000

def z491 : W := mkw 0xa103f2cb9729edda 0x5081f965cb94f6ed 0xffffffffffffffff 0xffffffffffffffff

def z492 : W := mkw 0xa102e28b1629edda 0x508171458b14f6ed 0xf40de0000007fffe 0xfa06f0000003ffff

def z493 : W := mkw 0x6082001002408690 0x3041000801204348 0x2000000000000780 0x10000000000003c0

def z494 : W := mkw 0x02000d346adc12b6 0x8100069a356e095b 0x12741c71fff8007f 0x093a0e38fffc003f

def z495 : W := mkw 0x023dfffdfdf41224 0x811efffefefa0912 0x0ff3fffffff80001 0x07f9fffffffc0000

def z496 : W := mkw 0x0030e289ddb00000 0x00187144eed80000 0x0db3e38ffff80001 0x06d9f1c7fffc0000

def z497 : W := mkw 0x0000040020040020 0x0000020010020010 0x1a221c01e0040070 0x8d110e00f0020038

def z498 : W := mkw 0x000c8b2c00000000 0x0006459600000000 0x0100030e00000000 0x0080018700000000

def z499 : W := mkw 0x02000d3622441bb0 0x0100069b11220dd8 0x7be21fffe7c43ff0 0xbdf10ffff3e21ff8

def z500 : W := mkw 0x00000d0068041024 0x0000068034020812 0x02201c00e0000000 0x01100e0070000000

def z501 : W := mkw 0x1855bf01f807706c 0x0c2adf80fc03b836 0x8629fc00e003c000 0x4314fe007001e000

def z502 : W := mkw 0x18551d00e8061024 0x0c2a8e8074030812 0x5b261f01f804387e 0xad930f80fc021c3f

def z503 : W := mkw 0x1fdfffff9007ff48 0x0fefffffc803ffa4 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z504 : W := mkw 0x0000000200080902 0x0000000100040481 0x4114030e1838380f 0x208a01870c1c1c07

def z505 : W := mkw 0x0015fb89dc200000 0x000afdc4ee100000 0x0fb3ff8ffe380001 0x07d9ffc7ff1c0000

def z506 : W := mkw 0x68ab74fda7f6c6f0 0x3455ba7ed3fb6378 0xbefbfcffe7ffc7f1 0xdf7dfe7ff3ffe3f8

def z507 : W := mkw 0x91548b0a5829390e 0x48aa45852c149c87 0x4114030e1838380f 0x208a01870c1c1c07

def z508 : W := mkw 0xb912e28bfe29edfe 0x5c897145ff14f6ff 0xfdbfe38ffe3fffff 0xfedff1c7ff1fffff

def z509 : W := mkw 0x07dfffffd807bf00 0x03efffffec03df80 0xefebfffff807ff80 0xf7f5fffffc03ffc0

def z510 : W := mkw 0x000dfbed85000000 0x0006fdf6c2800000 0x0fe3ffffe7c00000 0x07f1fffff3e00000

def z511 : W := mkw 0x023c8b2e58b81906 0x811e45972c5c0c83 0x4114030e1838380f 0x208a01870c1c1c07

def z512 : W := mkw 0x18551d00e807706c 0x0c2a8e807403b836 0xd22c1c00e007f87e 0xe9160e007003fc3f

def z513 : W := mkw 0x077dfbefddb13900 0x03befdf7eed89c80 0x4ff3fffffff83801 0x27f9fffffffc1c00

def z514 : W := mkw 0x1a55bf13fa4f7bfe 0x8d2adf89fd27bdff 0xff2fff01f807fffe 0xff97ff80fc03ffff

def z515 : W := mkw 0x003c820810200000 0x001e410408100000 0x0000000000000000 0x0000000000000000

def z516 : W := mkw 0x1a55bf27f89f796e 0x8d2adf93fc4fbcb7 0xdf3fff0ff83ff87f 0xef9fff87fc1ffc3f

def z517 : W := mkw 0x1875bf01fdb7706c 0x0c3adf80fedbb836 0xdf3fff01fffff87f 0xef9fff80fffffc3f

def z518 : W := mkw 0x688374d18506c640 0x3441ba68c2836320 0xaecbfcf00007c780 0xd765fe780003e3c0

def z519 : W := mkw 0x68bff2c99522c440 0x345ff964ca916220 0x8409e0000003c000 0x4204f0000001e000

def z520 : W := mkw 0x07cfffff1007ff48 0x03e7ffff8803ffa4 0xffcfffff1807fffe 0xffe7ffff8c03ffff

def z521 : W := mkw 0x00000d0000041000 0x0000068000020800 0x4b021f0000043800 0xa5810f8000021c00

def z522 : W := mkw 0x1f5dbf2ff807796c 0x0faedf97fc03bcb6 0xdf2fff0ff807f87e 0xef97ff87fc03fc3f

def z523 : W := mkw 0x0000200100004040 0x0000100080002020 0x9c0be0010007c070 0xce05f0008003e038

def z524 : W := mkw 0xbfdffffffe2ffffe 0x5fefffffff17ffff 0xfffffffffe3fffff 0xffffffffff1fffff

def z525 : W := mkw 0x7855bf01ff4770fc 0x3c2adf80ffa3b87e 0xdf2fff01ffc7f87e 0xef97ff80ffe3fc3f

def z526 : W := mkw 0x628240f607d88f92 0xb141207b03ec47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z527 : W := mkw 0xe982e69b366feffa 0x74c1734d9b37f7fd 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z528 : W := mkw 0xbb57ffbffefffffe 0xddabffdfff7fffff 0xffffffffffffffff 0xffffffffffffffff

def z529 : W := mkw 0xa102c28a0209edda 0x508161450104f6ed 0xfd8fe38e0007fffe 0xfec7f1c70003ffff

def z530 : W := mkw 0x07c79f120007bf00 0x03e3cf890003df80 0xef0bff000007ff80 0xf785ff800003ffc0

def z531 : W := mkw 0x02000d3668041b24 0x0100069b34020d92 0x7be61ffff8043ffe 0xbdf30ffffc021fff

def z532 : W := mkw 0x0200041200041b00 0x0100020900020d80 0x6000000000043f80 0xb000000000021fc0

def z533 : W := mkw 0x6883f6d9b766c6f0 0x3441fb6cdbb36378 0xbffbffffffffc7f1 0xdffdffffffffe3f8

def z534 : W := mkw 0x67cfdffe0747bf90 0x33e7efff03a3dfc8 0xefcbfffe07c7ff80 0xf7e5ffff03e3ffc0

def z535 : W := mkw 0x083dffedfdb64060 0x041efff6fedb2030 0x9ffbffffffffc071 0xcffdffffffffe038

def z536 : W := mkw 0xa10220031629edda 0x508110018b14f6ed 0xf01c00011e3fffff 0xf80e00008f1fffff

def z537 : W := mkw 0x003df2c995200000 0x001ef964ca900000 0x0ee3fcf1e7c00000 0x0771fe78f3e00000

def z538 : W := mkw 0x78c204102247f6fc 0x3c6102081123fb7e 0xf00c00000007fffe 0xf80600000003ffff

def z539 : W := mkw 0x688354d02246c6f0 0x3441aa6811236378 0xbecbfcf00007c7f0 0xdf65fe780003e3f8

def z540 : W := mkw 0x68b374d1fff6c6f0 0x3459ba68fffb6378 0xbefbfcf1ffffc7f1 0xdf7dfe78ffffe3f8

def z541 : W := mkw 0x18d7ffd1f807f66c 0x0c6bffe8fc03fb36 0xffeffff1f807fffe 0xfff7fff8fc03ffff

def z542 : W := mkw 0x02000d3400041200 0x0100069a00020900 0x02401c7000000000 0x01200e3800000000

def z543 : W := mkw 0x680170c1a74040f0 0x3400b860d3a02078 0x1ee3fcf1e7c00070 0x0f71fe78f3e00038

def z544 : W := mkw 0x02017df7efdc1bb6 0x8100befbf7ee0ddb 0x7ff7fffffffc3fff 0xbffbfffffffe1fff

def z545 : W := mkw 0x48bd1d74e9d60220 0x245e8eba74eb0110 0x02601c70e1c00000 0x01300e3870e00000

def z546 : W := mkw 0x001dfbedd8000000 0x000efdf6ec000000 0x0fe3fffff8000000 0x07f1fffffc000000

def z547 : W := mkw 0x4880041020460220 0x2440020810230110 0x0000000000000000 0x0000000000000000

def z548 : W := mkw 0x078a40fe02d88f92 0x83c5207f016c47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z549 : W := mkw 0x0000000000000000 0x0000000000000000 0x0ae21cf1e7c00000 0x05710e78f3e00000

def z550 : W := mkw 0x0200000200081906 0x8100000100040c83 0x400400000000380e 0x2002000000001c07

def z551 : W := mkw 0x05fff2c99523a400 0x02fff964ca91d200 0x8409e0000003c000 0x4204f0000001e000

def z552 : W := mkw 0xa102820a1229edda 0x508141050914f6ed 0xf11c030e183fffff 0xf88e01870c1fffff

def z553 : W := mkw 0x0000e28914216048 0x000071448a10b024 0xdd9fe38f1e3ff87f 0xeecff1c78f1ffc3f

def z554 : W := mkw 0x8100e28b1429290a 0x408071458a149485 0x4d97e38f1e38380f 0x26cbf1c78f1c1c07

def z555 : W := mkw 0x6000000007400090 0x3000000003a00048 0x0000000007c00000 0x0000000003e00000

def z556 : W := mkw 0x203ffbeddfb0c4d0 0x101ffdf6efd86268 0xbffbffffffffc7f1 0xdffdffffffffe3f8

def z557 : W := mkw 0x00102001d8000000 0x00081000ec000000 0x00200001f8000000 0x00100000fc000000

def z558 : W := mkw 0x00000d346ad402b0 0x0000069a356a0158 0x3bf21ffffffc07f1 0x9df90ffffffe03f8

def z559 : W := mkw 0x0000000002d80092 0x80000000016c0049 0x0010000007f80001 0x0008000003fc0000

def z560 : W := mkw 0xa102ebaf5eb9edda 0x508175d7af5cf6ed 0xffffffffffffffff 0xffffffffffffffff

def z561 : W := mkw 0xa102c28a0629ad92 0x508161450314d6c9 0xed9be38e063fff81 0xf6cdf1c7031fffc0

def z562 : W := mkw 0x107c8b2c58b1300c 0x083e45962c589806 0x4114030e1838380f 0x208a01870c1c1c07

def z563 : W := mkw 0x2002e2891620c4d0 0x100171448b106268 0xbd9be38f1e3fc7f1 0xdecdf1c78f1fe3f8

def z564 : W := mkw 0x00302001fff800b6 0x80181000fffc005b 0x10340001fff8007f 0x081a0000fffc003f

def z565 : W := mkw 0x02000d3668dc1b26 0x8100069b346e0d93 0x43741f7ef9f8380f 0x21ba0fbf7cfc1c07

def z566 : W := mkw 0x00059b0000000000 0x0002cd8000000000 0x0f03ff0000000000 0x0781ff8000000000

def z567 : W := mkw 0x68831450a346c6f0 0x34418a2851a36378 0xb2681c70e1c7c7f0 0xd9340e3870e3e3f8

def z568 : W := mkw 0x68026081a740c4f0 0x34013040d3a06278 0xbcabe081e7c7c7f0 0xde55f040f3e3e3f8

def z569 : W := mkw 0x68822411a746c6f0 0x34411208d3a36378 0xb0280001e7c7c7f0 0xd8140000f3e3e3f8

def z570 : W := mkw 0x2102e28b0601edd0 0x108171458300f6e8 0xfd8be38f0607fff0 0xfec5f1c78303fff8

def z571 : W := mkw 0x18502401f807706c 0x0c281200fc03b836 0xd02c0001f807f87e 0xe8160000fc03fc3f

def z572 : W := mkw 0x020009364ad80b92 0x8100049b256c05c9 0x2bf21ffffff80781 0x15f90ffffffc03c0

def z573 : W := mkw 0x000009246ad800b6 0x80000492356c005b 0x1bf61ffffff8007f 0x0dfb0ffffffc003f

def z574 : W := mkw 0x07ce8f3e0007bf00 0x03e7479f0003df80 0xe108030e0007ff80 0xf08401870003ffc0

def z575 : W := mkw 0xa10200020209edda 0x508100010104f6ed 0xf99e038f1e3fffff 0xfccf01c78f1fffff

def z576 : W := mkw 0x0200043622dc1bb6 0x8100021b116e0ddb 0x70d400fe07fc3fff 0xb86a007f03fe1fff

def z577 : W := mkw 0xe983f6d9b767e6f8 0x74c1fb6cdbb3f37c 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z578 : W := mkw 0x0147df8a0007bd00 0x00a3efc50003de80 0xef8bff8e0007ff80 0xf7c5ffc70003ffc0

def z579 : W := mkw 0xa33ffffffffdfffe 0xd19ffffffffeffff 0xffffffffffffffff 0xffffffffffffffff

def z580 : W := mkw 0x02000d3468d41224 0x8100069a346a0912 0x0bf21ffffff80001 0x05f90ffffffc0000

def z581 : W := mkw 0x18100000e8000024 0x0c08000074000012 0x00200000e0000000 0x0010000070000000

def z582 : W := mkw 0x1a551d36eade1bb6 0x8d2a8e9b756f0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z583 : W := mkw 0x000840ec00000000 0x0004207600000000 0x00c000fe00000000 0x0060007f00000000

def z584 : W := mkw 0x0000000068d00024 0x8000000034680012 0x00200000e1c00000 0x0010000070e00000

def z585 : W := mkw 0x0000041020440220 0x0000020810220110 0x02601c70e1c00000 0x01300e3870e00000

def z586 : W := mkw 0x1855ff89fc27706c 0x0c2affc4fe13b836 0xdfbfff8ffe3ff87f 0xefdfffc7ff1ffc3f

def z587 : W := mkw 0x608244d0274486b0 0x3041226813a24358 0x3ae21cf1e7c407f0 0x9d710e78f3e203f8

def z588 : W := mkw 0x180000002000406c 0x0c00000010002036 0x100400000000007e 0x080200000000003f

def z589 : W := mkw 0x07cf5dfe00069f00 0x03e7aeff00034f80 0x22c01cfe00000780 0x11600e7f000003c0

def z590 : W := mkw 0x0015bb01d8016048 0x000add80ec00b024 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z591 : W := mkw 0xa102e2891421e448 0x508171448a10f224 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z592 : W := mkw 0x8100000a00280902 0x4080000500140481 0x0010000e00380001 0x00080007001c0000

def z593 : W := mkw 0xa102e28b1421ed48 0x508171458a10f6a4 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z594 : W := mkw 0x002849ec4db00000 0x001424f626d80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z595 : W := mkw 0x07ffffffffffbfb6 0x83ffffffffffdfdb 0xffffffffffffffff 0xffffffffffffffff

def z596 : W := mkw 0x02835df66ade9fb6 0x8141aefb356f4fdb 0xffffffffffffffff 0xffffffffffffffff

def z597 : W := mkw 0xa102e2891621e4d8 0x508171448b10f26c 0xbc8be0810607c7f0 0xde45f0408303e3f8

def z598 : W := mkw 0x68c7ffd1a747f6f0 0x3463ffe8d3a3fb78 0xffebfff1e7c7fff0 0xfff5fff8f3e3fff8

def z599 : W := mkw 0xa102408a0629edda 0x508120450314f6ed 0xf09c008e063fffff 0xf84e0047031fffff

def z600 : W := mkw 0x200260810400c440 0x1001304082006220 0x8409e0000003c000 0x4204f0000001e000

def z601 : W := mkw 0x0200001202480b92 0x81000009012405c9 0x2000000000000780 0x10000000000003c0

def z602 : W := mkw 0x688374c1a506c460 0x3441ba60d2836230 0x9e2bfc01e007c070 0xcf15fe00f003e038

def z603 : W := mkw 0x1a55bf37f8077b6c 0x0d2adf9bfc03bdb6 0xffeffffff807fffe 0xfff7fffffc03ffff

def z604 : W := mkw 0xa147ff8b162ffdda 0x50a3ffc58b17feed 0xff9fff8f1e3fffff 0xffcfffc78f1fffff

def z605 : W := mkw 0x688264912646c6f0 0x3441324893236378 0xbc8be0810607c7f0 0xde45f0408303e3f8

def z606 : W := mkw 0x488174d1a5460220 0x2440ba68d2a30110 0x0ee3fcf1e7c00000 0x0771fe78f3e00000

def z607 : W := mkw 0xa13eebaf5eb9edda 0x509f75d7af5cf6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z608 : W := mkw 0x000170c185000000 0x0000b860c2800000 0x0401e00000000000 0x0200f00000000000

def z609 : W := mkw 0x1fc204122007ff6c 0x0fe102091003ffb6 0xf00c00000007fffe 0xf80600000003ffff

def z610 : W := mkw 0x6fcfffff8507ff40 0x37e7ffffc283ffa0 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z611 : W := mkw 0xe182e2db1769efda 0x70c1716d8bb4f7ed 0xfddfe3ff1fffffff 0xfeeff1ff8fffffff

def z612 : W := mkw 0xa102ef8b7e2dfdfe 0x508177c5bf16feff 0xffbfff8ffe3fffff 0xffdfffc7ff1fffff

def z613 : W := mkw 0x1855100080020000 0x0c2a880040010000 0x0000000000000000 0x0000000000000000

def z614 : W := mkw 0x6dcff2c98503e440 0x36e7f964c281f220 0x8409e0000003c000 0x4204f0000001e000

def z615 : W := mkw 0x1054090048001004 0x082a048024000802 0x0000000000000000 0x0000000000000000

def z616 : W := mkw 0x00151900c8000000 0x000a8c8064000000 0x02201c00e0000000 0x01100e0070000000

def z617 : W := mkw 0xa7cfdffe020fffda 0x53e7efff0107ffed 0xffcffffe0007fffe 0xffe7ffff0003ffff

def z618 : W := mkw 0x00451d0000061000 0x00228e8000030800 0x02001c0000000000 0x01000e0000000000

def z619 : W := mkw 0xa000a201162960da 0x500051008b14b06d 0xdd1fe3011e3ff87f 0xee8ff1808f1ffc3f

def z620 : W := mkw 0x06fdfffdddb61200 0x037efffeeedb0900 0x0ff3fffffff80001 0x07f9fffffffc0000

def z621 : W := mkw 0x003ddbecc9900000 0x001eedf664c80000 0x0fe3fffee1c00000 0x07f1ffff70e00000

def z622 : W := mkw 0x020ddffe00041b00 0x0106efff00020d80 0x6fc3fffe00043f80 0xb7e1ffff00021fc0

def z623 : W := mkw 0x07c20d360007bf00 0x03e1069b0003df80 0xebca1ffe0007ff80 0xf5e50fff0003ffc0

def z624 : W := mkw 0x0200003400d00200 0x8100001a00680100 0x0040007001c00000 0x0020003800e00000

def z625 : W := mkw 0x6ecf7df5a746d6f0 0x3767befad3a36b78 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z626 : W := mkw 0x187dffc9fd27706c 0x0c3effe4fe93b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z627 : W := mkw 0xa00260811628c4da 0x500130408b14626d 0xbc9fe0811e3fc7ff 0xde4ff0408f1fe3ff

def z628 : W := mkw 0x0000000048980006 0x80000000244c0003 0x001400001838000f 0x000a00000c1c0007

def z629 : W := mkw 0x4ecd1d74a1461220 0x27668eba50a30910 0x02601c70e1c00000 0x01300e3870e00000

def z630 : W := mkw 0x12548f367add3bbe 0x892a479b3d6e9ddf 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z631 : W := mkw 0x6a8374d3a74edff6 0xb541ba69d3a76ffb 0xfeeffcf1e7c7fffe 0xff77fe78f3e3ffff

def z632 : W := mkw 0x78d7ffc1fd07f46c 0x3c6bffe0fe83fa36 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z633 : W := mkw 0x00148b0058000000 0x000a45802c000000 0x0100030018000000 0x008001800c000000

def z634 : W := mkw 0x78d7f2c19503e448 0x3c6bf960ca81f224 0x8409e0000003c000 0x4204f0000001e000

def z635 : W := mkw 0x28037481a606c4f0 0x1401ba40d3036278 0xbeabfc81e607c7f0 0xdf55fe40f303e3f8

def z636 : W := mkw 0x07ca44fe0007bf00 0x03e5227f0003df80 0xe0c800fe0007ff80 0xf064007f0003ffc0

def z637 : W := mkw 0xa7c2e69b162fffda 0x53e1734d8b17ffed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z638 : W := mkw 0xa102c28a1629ad9a 0x508161450b14d6cd 0x6194038e1e383f8f 0x30ca01c70f1c1fc7

def z639 : W := mkw 0x1855ffc1fd07706c 0x0c2affe0fe83b836 0xdfeffff1ffc7f87e 0xeff7fff8ffe3fc3f

def z640 : W := mkw 0xb156eb8b5e29fdde 0x58ab75c5af14feef 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z641 : W := mkw 0xb957ff89fc27f46c 0x5cabffc4fe13fa36 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z642 : W := mkw 0x003dbb2dd8b00000 0x001edd96ec580000 0x0f33ff0ff8380001 0x0799ff87fc1c0000

def z643 : W := mkw 0x010200020001ad00 0x008100010000d680 0xe00800000007ff80 0xf00400000003ffc0

def z644 : W := mkw 0x1fcfdffe2007ff6c 0x0fe7efff1003ffb6 0xffcffffe0007fffe 0xffe7ffff0003ffff

def z645 : W := mkw 0xa74eebaf1629fdda 0x53a775d78b14feed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z646 : W := mkw 0x6abffffffffedff6 0xb55fffffffff6ffb 0xffffffffffffffff 0xffffffffffffffff

def z647 : W := mkw 0xa302efbf162dffda 0x518177df8b16ffed 0xffdfffff1e3fffff 0xffefffff8f1fffff

def z648 : W := mkw 0x074d9f2e00073900 0x03a6cf9700039c80 0xcf0bff0e0007f800 0xe785ff870003fc00

def z649 : W := mkw 0x1815bb01f800406c 0x0c0add80fc002036 0x1f27ff01f800007e 0x0f93ff80fc00003f

def z650 : W := mkw 0x18553d01e8065064 0x0c2a9e80f4032832 0x9e2bfc01e007c070 0xcf15fe00f003e038

def z651 : W := mkw 0x003c092448900000 0x001e049224480000 0x0000000000000000 0x0000000000000000

def z652 : W := mkw 0x813dfbefddb9290a 0x409efdf7eedc9485 0x4ff7fffffff8380f 0x27fbfffffffc1c07

def z653 : W := mkw 0x0000002400900000 0x0000001200480000 0x00d000fe07f80001 0x0068007f03fc0000

def z654 : W := mkw 0x007dffedddb73000 0x003efff6eedb9800 0xcffbfffffffff801 0xe7fdfffffffffc00

def z655 : W := mkw 0x608354d007468690 0x3041aa6803a34348 0xaecbfcf007c7c780 0xd765fe7803e3e3c0

def z656 : W := mkw 0xa102408a06288d92 0x50812045031446c9 0x7996038f1e3c3fff 0xbccb01c78f1e1fff

def z657 : W := mkw 0x0015bf01f8041024 0x000adf80fc020812 0x5f27ff01f804387e 0xaf93ff80fc021c3f

def z658 : W := mkw 0x00000d026a0c19b6 0x0000068135060cdb 0x7bb61f8ffe3c3fff 0xbddb0fc7ff1e1fff

def z659 : W := mkw 0x0740000200013900 0x03a0000100009c80 0x4000000000003800 0x2000000000001c00

def z660 : W := mkw 0x0200092648981906 0x81000493244c0c83 0x4bf61ffffff8380f 0x25fb0ffffffc1c07

def z661 : W := mkw 0x00000d106a4412b4 0x000006883522095a 0x7be61ff1ffc43ffe 0xbdf30ff8ffe21fff

def z662 : W := mkw 0x175c8b2e5801390c 0x0bae45972c009c86 0x4104030e1800380e 0x208201870c001c07

def z663 : W := mkw 0x000000026ad809b6 0x80000001356c04db 0x79b6038ffffc3fff 0xbcdb01c7fffe1fff

def z664 : W := mkw 0x07cf1d760007bf00 0x03e78ebb0003df80 0xe2481c700007ff80 0xf1240e380003ffc0

def z665 : W := mkw 0x00448b0000013000 0x0022458000009800 0x4100030000003800 0x2080018000001c00

def z666 : W := mkw 0x003dfbed95200000 0x001efdf6ca900000 0x0fc3fffe00000000 0x07e1ffff00000000

def z667 : W := mkw 0x608260d10740c6d0 0x3041306883a06368 0xbccbe0f107c7c7f0 0xde65f07883e3e3f8

def z668 : W := mkw 0x0028002c00b00000 0x0014001600580000 0x0010000e00380001 0x00080007001c0000

def z669 : W := mkw 0x020ddffe6adc1bb6 0x8106efff356e0ddb 0x7ff7fffffffc3fff 0xbffbfffffffe1fff

def z670 : W := mkw 0x0030200195200000 0x00181000ca900000 0x0000000000000000 0x0000000000000000

def z671 : W := mkw 0x080174c1a5064060 0x0400ba60d2832030 0x9eebfcf1e7c7c070 0xcf75fe78f3e3e038

def z672 : W := mkw 0xa102e69b366deffa 0x5081734d9b36f7fd 0xffffffffffffffff 0xffffffffffffffff

def z673 : W := mkw 0x00300000c9900000 0x0018000064c80000 0x00200000e1c00000 0x0010000070e00000

def z674 : W := mkw 0xb97fffefffbffdfe 0x5cbffff7ffdffeff 0xffffffffffffffff 0xffffffffffffffff

def z675 : W := mkw 0x4080005001400200 0x2040002800a00100 0x0040007001c00000 0x0020003800e00000

def z676 : W := mkw 0xa117fb8bde29edda 0x508bfdc5ef14f6ed 0xffbfff8ffe3fffff 0xffdfffc7ff1fffff

def z677 : W := mkw 0x1fd7bf13f807ff6c 0x0febdf89fc03ffb6 0xff2fff01f807fffe 0xff97ff80fc03ffff

def z678 : W := mkw 0x0000092400000000 0x0000049200000000 0x0bc21ffe00000000 0x05e10fff00000000

def z679 : W := mkw 0x023d1d76ebdc1bb6 0x811e8ebb75ee0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z680 : W := mkw 0x6a837df7a746dff0 0x3541befbd3a36ff8 0xffebffffe7c7fff0 0xfff5fffff3e3fff8

def z681 : W := mkw 0x003df2ed95b00000 0x001ef976cad80000 0x04d1e0fe07f80001 0x0268f07f03fc0000

def z682 : W := mkw 0x003d9b6cd9b00000 0x001ecdb66cd80000 0x03701f7ef9f80001 0x01b80fbf7cfc0000

def z683 : W := mkw 0x27cfffff0607ffd0 0x13e7ffff8303ffe8 0xffcbffff0607fff0 0xffe5ffff8303fff8

def z684 : W := mkw 0xa10200000001e448 0x508100000000f224 0x800800000003c000 0x400400000001e000

def z685 : W := mkw 0x06c0041000061200 0x0360020800030900 0x0000000000000000 0x0000000000000000

def z686 : W := mkw 0x6a837df5efd6d6f4 0xb541befaf7eb6b7a 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z687 : W := mkw 0x0801300180024040 0x04009800c0012020 0x8409e0000003c000 0x4204f0000001e000

def z688 : W := mkw 0x064c092400001000 0x0326049200000800 0x0000000000000000 0x0000000000000000

def z689 : W := mkw 0xa10ffbef1629edda 0x5087fdf78b14f6ed 0xffdfffff1e3fffff 0xffefffff8f1fffff

def z690 : W := mkw 0x104000000001300c 0x0820000000009806 0x400400000000380e 0x2002000000001c07

def z691 : W := mkw 0xa7cfffff1427ff48 0x53e7ffff8a13ffa4 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z692 : W := mkw 0x200200000200c4d0 0x1001000001006268 0xb00800000007c7f0 0xd80400000003e3f8

def z693 : W := mkw 0x020009364ad81b96 0x8100049b256c0dcb 0x61d403fe1ff83f8f 0x30ea01ff0ffc1fc7

def z694 : W := mkw 0x62824df66fdc9fb6 0xb14126fb37ee4fdb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z695 : W := mkw 0x688ffffda746c6f0 0x3447fffed3a36378 0xbfebffffe7c7c7f0 0xdff5fffff3e3e3f8

def z696 : W := mkw 0x003df2c9ddb00000 0x001ef964eed80000 0x0431e001fff80001 0x0218f000fffc0000

def z697 : W := mkw 0x0688007400000200 0x0344003a00000100 0x0040007000000000 0x0020003800000000

def z698 : W := mkw 0x07cfdbee0003bd00 0x03e7edf70001de80 0xc509e30e0003f800 0x6284f1870001fc00

def z699 : W := mkw 0x003df2c995200000 0x001ef964ca900000 0x0d93e38f1e380001 0x06c9f1c78f1c0000

def z700 : W := mkw 0x68837dd1ef46d6f4 0x3441bee8f7a36b7a 0xffeffff1ffc7fffe 0xfff7fff8ffe3ffff

def z701 : W := mkw 0x074c8f3e00053b00 0x03a6479f00029d80 0x6bc21ffe00043f80 0xb5e10fff00021fc0

def z702 : W := mkw 0x000dfbed14200000 0x0006fdf68a100000 0x0fd3ffff1e380001 0x07e9ffff8f1c0000

def z703 : W := mkw 0x48811450a34602b0 0x24408a2851a30158 0x3ae21cf1e7c407f0 0x9d710e78f3e203f8

def z704 : W := mkw 0x68bf7df5efd6c6f0 0x345fbefaf7eb6378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z705 : W := mkw 0x0040040000073000 0x0020020000039800 0xc00800000007f800 0xe00400000003fc00

def z706 : W := mkw 0xe98374d3a74feffa 0x74c1ba69d3a7f7fd 0xfeeffcf1e7c7fffe 0xff77fe78f3e3ffff

def z707 : W := mkw 0x688379e5cd92c440 0x3441bcf2e6c96220 0x8ffbfffffffbc001 0x47fdfffffffde000

def z708 : W := mkw 0xe902e28b9729edda 0x74817145cb94f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z709 : W := mkw 0x010fd2ca0001ad00 0x0087e9650000d680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z710 : W := mkw 0x07f22413ddb7bf00 0x03f91209eedbdf80 0xe0380001ffffff81 0xf01c0000ffffffc0

def z711 : W := mkw 0x00002d0168045064 0x00001680b4022832 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z712 : W := mkw 0x07c286120007bf00 0x03e143090003df80 0xed0be3000007ff80 0xf685f1800003ffc0

def z713 : W := mkw 0x07cfdffe4897bf00 0x03e7efff244bdf80 0xefdbfffe183fff81 0xf7edffff0c1fffc0

def z714 : W := mkw 0xa03dfbedddb04048 0x501efdf6eed82024 0x0ff3fffffff80001 0x07f9fffffffc0000

def z715 : W := mkw 0x68102001ff4040f0 0x34081000ffa02078 0x10200001ffc00070 0x08100000ffe00038

def z716 : W := mkw 0x008354d081068600 0x0041aa6840834300 0xaeebfcf0e1c7c780 0xd775fe7870e3e3c0

def z717 : W := mkw 0x003c092448900000 0x001e049224480000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z718 : W := mkw 0x008354d000068600 0x0041aa6800034300 0xaeebfcf1e7c7c780 0xd775fe78f3e3e3c0

def z719 : W := mkw 0x0102c28a1021ad00 0x008161450810d680 0xed9be38e183fff81 0xf6cdf1c70c1fffc0

def z720 : W := mkw 0x054ec28a0001ad00 0x02a761450000d680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z721 : W := mkw 0x000069a54c900000 0x000034d2a6480000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z722 : W := mkw 0x0102408a00008d00 0x0081204500004680 0xac8be08e0007c780 0xd645f0470003e3c0

def z723 : W := mkw 0x0000092448900000 0x0000049224480000 0x5bf61ffffffc387f 0xadfb0ffffffe1c3f

def z724 : W := mkw 0xa302efbd7cf5f66c 0xd18177debe7afb36 0x8669fc70e1c3c000 0x4334fe3870e1e000

def z725 : W := mkw 0x0302cfbe68d5bf24 0x818167df346adf92 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z726 : W := mkw 0x08011400a0060020 0x04008a0050030010 0x8e2bfc00e007c000 0xc715fe007003e000

def z727 : W := mkw 0xa13f1966cb99edda 0x509f8cb365ccf6ed 0xf26c1c70e1c7fffe 0xf9360e3870e3ffff

def z728 : W := mkw 0x003ddbecc9900000 0x001eedf664c80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z729 : W := mkw 0x1f9a60fff800cf6c 0x0fcd307ffc0067b6 0x30e400fff80007fe 0x1872007ffc0003ff

def z730 : W := mkw 0x1efd1d74e9961224 0x0f7e8eba74cb0912 0x02601c70e1c00000 0x01300e3870e00000

def z731 : W := mkw 0x07ffdffe8107bf00 0x03ffefff4083df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z732 : W := mkw 0xa0002001162840da 0x500010008b14206d 0x100400000000007e 0x080200000000003f

def z733 : W := mkw 0x6a8379e7cd9add46 0xb541bcf3e6cd6ea3 0xc51de30e183bf80f 0x628ef1870c1dfc07

def z734 : W := mkw 0x02835df6489e9f06 0x8141aefb244f4f83 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z735 : W := mkw 0x87cfdffe1027bf08 0x43e7efff0813df84 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z736 : W := mkw 0x078acffe0005bf00 0x03c567ff0002df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z737 : W := mkw 0xa18240da06288f92 0x50c1206d031447c9 0x20d000fe06380781 0x1068007f031c03c0

def z738 : W := mkw 0x83000412224d3bbe 0xc180020911269ddf 0x7004000000043ffe 0xb802000000021fff

def z739 : W := mkw 0x08013401a0065064 0x04009a00d0032832 0xde2ffc01e007f87e 0xef17fe00f003fc3f

def z740 : W := mkw 0x608370d18740c6d0 0x3041b868c3a06368 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z741 : W := mkw 0xa0002001060840da 0x500010008304206d 0x100400010600007e 0x080200008300003f

def z742 : W := mkw 0xa102c28a0421ad00 0x508161450210d680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z743 : W := mkw 0xa70a40ae06288d92 0x53852057031446c9 0x2090008e06380781 0x10480047031c03c0

def z744 : W := mkw 0x0102cbae0001ad00 0x008165d70000d680 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z745 : W := mkw 0x00cfdffc0007b600 0x0067effe0003db00 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z746 : W := mkw 0x08002001a24040f0 0x04001000d1202078 0x10200001e7c00070 0x08100000f3e00038

def z747 : W := mkw 0x58d7dfd0e947b624 0x2c6befe874a3db12 0xefebfff0e1c7ff80 0xf7f5fff870e3ffc0

def z748 : W := mkw 0x010ac2ee0001ad00 0x008561770000d680 0xedcbe3fe0007ff80 0xf6e5f1ff0003ffc0

def z749 : W := mkw 0x07cfdbee0003bd00 0x03e7edf70001de80 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z750 : W := mkw 0x07cfdffe1007bf08 0x03e7efff0803df84 0xefcffffe1807ff8e 0xf7e7ffff0c03ffc7

def z751 : W := mkw 0x07ffdffee9d7bf24 0x83ffefff74ebdf92 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z752 : W := mkw 0x077c8b2e48913900 0x03be459724489c80 0x4100030e00003800 0x2080018700001c00

def z753 : W := mkw 0x0200a613324d7bfe 0x810053099926bdff 0xfd0fe3011807fffe 0xfe87f1808c03ffff

def z754 : W := mkw 0x0000041020440220 0x0000020810220110 0x2ae21cf0e1c40780 0x95710e7870e203c0

def z755 : W := mkw 0x0815bf01f8065064 0x040adf80fc032832 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z756 : W := mkw 0x02811d7468d61224 0x81408eba346b0912 0x02601c70e1c00000 0x01300e3870e00000

def z757 : W := mkw 0x70d6cbd05f41b69c 0x386b65e82fa0db4e 0x61c403f01fc03f8e 0x30e201f80fe01fc7

def z758 : W := mkw 0x003dfbedddb04040 0x001efdf6eed82020 0x9ffbffffffffc071 0xcffdffffffffe038

def z759 : W := mkw 0x187dfbedddb36048 0x0c3efdf6eed9b024 0xdffffffffffff87f 0xeffffffffffffc3f

def z760 : W := mkw 0xa102408a02088d92 0x50812045010446c9 0x2080008e00000780 0x10400047000003c0

def z761 : W := mkw 0x074ecfbe0005bf00 0x03a767df0002df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z762 : W := mkw 0x0302c69a0005bf00 0x0181634d0002df80 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z763 : W := mkw 0x1855bf11f807726c 0x0c2adf88fc03b936 0xffeffff1f807fffe 0xfff7fff8fc03ffff

def z764 : W := mkw 0x688354d0a74686b0 0x3441aa6853a34358 0xaeebfcf0e7c7c780 0xd775fe7873e3e3c0

def z765 : W := mkw 0x1855bf11f847726c 0x0c2adf88fc23b936 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z766 : W := mkw 0x0000a6013005706c 0x000053009802b836 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z767 : W := mkw 0x008354d000068600 0x0041aa6800034300 0xa409e0000007c780 0xd204f0000003e3c0

def z768 : W := mkw 0x023df6dbb76c1bb6 0x811efb6ddbb60ddb 0x7405e00000043ffe 0xba02f00000021fff

def z769 : W := mkw 0x1fffdffee997bf24 0x0fffefff74cbdf92 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z770 : W := mkw 0xf8102001ff6840fe 0x7c081000ffb4207f 0x10340001fff8007f 0x081a0000fffc003f

def z771 : W := mkw 0x0000200100016048 0x000010008000b024 0xdc0fe0010007f87e 0xee07f0008003fc3f

def z772 : W := mkw 0xe900a20bb76969fa 0x74805105dbb4b4fd 0x5134030ffff8387f 0x289a0187fffc1c3f

def z773 : W := mkw 0x0083141000068600 0x00418a0800034300 0xae0bfc000007c780 0xd705fe000003e3c0

def z774 : W := mkw 0xa00020017e2840fe 0x50001000bf14207f 0x10340001fe38007f 0x081a0000ff1c003f

def z775 : W := mkw 0x1855bf01f897706c 0x0c2adf80fc4bb836 0xdf3fff01fffff87f 0xef9fff80fffffc3f

def z776 : W := mkw 0x024ddffe00073b00 0x0126efff00039d80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z777 : W := mkw 0xedcff2c99523e448 0x76e7f964ca91f224 0x8409e0000003c000 0x4204f0000001e000

def z778 : W := mkw 0x20002001870040d0 0x10001000c3802068 0x10200001e7c00070 0x08100000f3e00038

def z779 : W := mkw 0xa7cf5dfe062e9f92 0x53e7aeff03174fc9 0x22d01cfe06380781 0x11680e7f031c03c0

def z780 : W := mkw 0x002ddbec4db00000 0x0016edf626d80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z781 : W := mkw 0x07ffdffecdb7bf00 0x03ffefff66dbdf80 0xeffbfffee7ffff81 0xf7fdffff73ffffc0

def z782 : W := mkw 0x1a7d1d74e9d61224 0x8d3e8eba74eb0912 0x02601c70e1c00000 0x01300e3870e00000

def z783 : W := mkw 0x1855bf01f807706c 0x0c2adf80fc03b836 0xd62dfc00e007f87e 0xeb16fe007003fc3f

def z784 : W := mkw 0xa13ffbedddb08400 0x509ffdf6eed84200 0x0ff3fffffff80001 0x07f9fffffffc0000

def z785 : W := mkw 0x1855bb01d8036048 0x0c2add80ec01b024 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z786 : W := mkw 0x0087dfd000068600 0x0043efe800034300 0xafcbfff00007c780 0xd7e5fff80003e3c0

def z787 : W := mkw 0x05cfd2c86adba4b6 0x82e7e964356dd25b 0x943de001fffbc07f 0x4a1ef000fffde03f

def z788 : W := mkw 0x003dfbedddb00000 0x001efdf6eed80000 0x5ff7fffffffc387f 0xaffbfffffffe1c3f

def z789 : W := mkw 0x8102c28a1229ad9a 0x408161450914d6cd 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z790 : W := mkw 0x0002c28800008400 0x0001614400004200 0xad8be38e0007c780 0xd6c5f1c70003e3c0

def z791 : W := mkw 0x07cfdffe6897bf24 0x03e7efff344bdf92 0xffffffffffffffff 0xffffffffffffffff

def z792 : W := mkw 0xa3024dbe6efc9fb6 0xd18126df377e4fdb 0x22f01cfee7f80781 0x11780e7f73fc03c0

def z793 : W := mkw 0x688354d02246c6f0 0x3441aa6811236378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z794 : W := mkw 0x0102408a02088d92 0x00812045010446c9 0x2090008e06380781 0x10480047031c03c0

def z795 : W := mkw 0x7855bf01fd07706c 0x3c2adf80fe83b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z796 : W := mkw 0x0028096449900000 0x001404b224c80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z797 : W := mkw 0xa10249ae4eb88d92 0x508124d7275c46c9 0x2bf21ffffff80781 0x15f90ffffffc03c0

def z798 : W := mkw 0x6a8374d1a746d6f4 0xb541ba68d3a36b7a 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z799 : W := mkw 0xa54ee28b1629edda 0x52a771458b14f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z800 : W := mkw 0xb97ffbedddb3e448 0x5cbffdf6eed9f224 0x8ffbfffffffbc001 0x47fdfffffffde000

def z801 : W := mkw 0x00002001120840da 0x000010008904206d 0x101400011e38007f 0x080a00008f1c003f

def z802 : W := mkw 0x003ccbec5db00000 0x001e65f62ed80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z803 : W := mkw 0x4983d6daa147af20 0x24c1eb6d50a3d790 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z804 : W := mkw 0x0040a60110077048 0x002053008803b824 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z805 : W := mkw 0x08013401a0076068 0x04009a00d003b034 0xde2ffc01e007f87e 0xef17fe00f003fc3f

def z806 : W := mkw 0x013ecbae58b1ad00 0x009f65d72c58d680 0xed9be38e183fff81 0xf6cdf1c70c1fffc0

def z807 : W := mkw 0x488374d1a5468620 0x2441ba68d2a34310 0xaeebfcf1e7c7c780 0xd775fe78f3e3e3c0

def z808 : W := mkw 0x1054a20110016048 0x082a51008800b024 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z809 : W := mkw 0x10559f007807302c 0x082acf803c039816 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z810 : W := mkw 0x0083d6d800068600 0x0041eb6c00034300 0xafcbfffe0007c780 0xd7e5ffff0003e3c0

def z811 : W := mkw 0x1810a20190016048 0x0c085100c800b024 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z812 : W := mkw 0x07ffdffec997bf00 0x03ffefff64cbdf80 0xeffbffffffffff81 0xf7fdffffffffffc0

def z813 : W := mkw 0x07cfdffe00d7bf00 0x83e7efff006bdf80 0xefcbfffe01c7ff80 0xf7e5ffff00e3ffc0

def z814 : W := mkw 0xe88374d1b766c6f8 0x7441ba68dbb3637c 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z815 : W := mkw 0x000159e448900000 0x0000acf224480000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z816 : W := mkw 0x187dbf2df8b7706c 0x0c3edf96fc5bb836 0xdffffffffffff87f 0xeffffffffffffc3f

def z817 : W := mkw 0x00011d0068061024 0x00008e8034030812 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z818 : W := mkw 0xe98374d9a766c6f0 0x74c1ba6cd3b36378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z819 : W := mkw 0x07dfdffe5807bf00 0x03efefff2c03df80 0xefcbfffe1807ff80 0xf7e5ffff0c03ffc0

def z820 : W := mkw 0x1800a2013001606c 0x0c0051009800b036 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z821 : W := mkw 0x4fcfdffee9d7bf24 0xa7e7efff74ebdf92 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z822 : W := mkw 0x000849ec48900000 0x000424f624480000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z823 : W := mkw 0x184086002007706c 0x0c2043001003b836 0xdd0fe3000007f87e 0xee87f1800003fc3f

def z824 : W := mkw 0x0000ab2558916048 0x00005592ac48b024 0xdffffffffffff87f 0xeffffffffffffc3f

def z825 : W := mkw 0x0200043622dc0bb2 0x8100021b116e05d9 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z826 : W := mkw 0xe9820412224ecff2 0x74c10209112767f9 0xb00800000007c7f0 0xd80400000003e3f8

def z827 : W := mkw 0x68002925efd040f0 0x34001492f7e82078 0x1bf21ffffff80071 0x0df90ffffffc0038

def z828 : W := mkw 0x05c354d00007a600 0x02e1aa680003d300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z829 : W := mkw 0x68002001a74840f6 0xb4001000d3a4207b 0x10240001e7c0007e 0x08120000f3e0003f

def z830 : W := mkw 0x688374d1b766c6f0 0x3441ba68dbb36378 0xbefbfcf1ffffc7f1 0xdf7dfe78ffffe3f8

def z831 : W := mkw 0x6a002927efd859f6 0xb5001493f7ec2cfb 0x5134030ffff8387f 0x289a0187fffc1c3f

def z832 : W := mkw 0x0000002400900000 0x0000001200480000 0x0af21cffe7f80001 0x05790e7ff3fc0000

def z833 : W := mkw 0x02000412224c1bb6 0x8100020911260ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z834 : W := mkw 0x07cfdffe0097bf00 0x03e7efff004bdf80 0xefdbfffe07ffff81 0xf7edffff03ffffc0

def z835 : W := mkw 0x0103d68a0007ad00 0x0081eb450003d680 0xef8bff8e0007ff80 0xf7c5ffc70003ffc0

def z836 : W := mkw 0x07cfdffe6807bf24 0x03e7efff3403df92 0xefebfffee007ff80 0xf7f5ffff7003ffc0

def z837 : W := mkw 0x1855bf09f827706c 0x0c2adf84fc13b836 0xdf3fff0ff83ff87f 0xef9fff87fc1ffc3f

def z838 : W := mkw 0x68be8f3c7af6c6f0 0x345f479e3d7b6378 0xb118030e183fc7f1 0xd88c01870c1fe3f8

def z839 : W := mkw 0x58d5bf41f907706c 0x2c6adfa0fc83b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z840 : W := mkw 0x78d774d1a746c6f0 0x3c6bba68d3a36378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z841 : W := mkw 0x000d196448900000 0x00068cb224480000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z842 : W := mkw 0x62aa40fe07f88f92 0xb155207f03fc47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z843 : W := mkw 0xa00029255eb840da 0x50001492af5c206d 0x1bf61ffffff8007f 0x0dfb0ffffffc003f

def z844 : W := mkw 0x1efdbf75f997726c 0x0f7edfbafccbb936 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z845 : W := mkw 0x1855bf01fd07706c 0x0c2adf80fe83b836 0xdf2fff01ffc7f87e 0xef97ff80ffe3fc3f

def z846 : W := mkw 0xa03cab2d5eb840da 0x501e5596af5c206d 0x1114030f1e38007f 0x088a01878f1c003f

def z847 : W := mkw 0x07cfd6fe0007bf00 0x03e7eb7f0003df80 0xe4c9e0fe0007ff80 0xf264f07f0003ffc0

def z848 : W := mkw 0x18102001fa4840fe 0x8c081000fd24207f 0x10240001f800007e 0x08120000fc00003f

def z849 : W := mkw 0xa6cd3d75162e52da 0x53669eba8b17296d 0x12541c711e38007f 0x092a0e388f1c003f

def z850 : W := mkw 0x00c75dd000069600 0x0063aee800034b00 0xaecbfcf00007c780 0xd765fe780003e3c0

def z851 : W := mkw 0xa12a40ca07288d92 0x50952065039446c9 0x2090008e06380781 0x10480047031c03c0

def z852 : W := mkw 0xa0002003162849da 0x500010018b1424ed 0x5114030f1e38387f 0x288a01878f1c1c3f

def z853 : W := mkw 0x003dbb6dddb00000 0x001eddb6eed80000 0x03701f7ffff80001 0x01b80fbffffc0000

def z854 : W := mkw 0x003cab2d5cb00000 0x001e5596ae580000 0x0110030f1e380001 0x008801878f1c0000

def z855 : W := mkw 0x1845bf013007706c 0x0c22df809803b836 0xdf0fff011807f87e 0xef87ff808c03fc3f

def z856 : W := mkw 0x05cfd2c80003a400 0x02e7e9640001d200 0xac8be0800007c780 0xd645f0400003e3c0

def z857 : W := mkw 0x003cab2dddb00000 0x001e5596eed80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z858 : W := mkw 0xa2002d357efc52fe 0xd100169abf7e297f 0x12741c71fff8007f 0x093a0e38fffc003f

def z859 : W := mkw 0x078fdbfe0001af00 0x03c7edff0000d780 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z860 : W := mkw 0x0030a201ddb16048 0x00185100eed8b024 0xdd3fe301fffff87f 0xee9ff180fffffc3f

def z861 : W := mkw 0x1a102d37f8045b6c 0x0d08169bfc022db6 0x7be61ffff8043ffe 0xbdf30ffffc021fff

def z862 : W := mkw 0x0002449000048600 0x0001224800024300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z863 : W := mkw 0x05cfd6d80007a600 0x02e7eb6c0003d300 0xa409e0000007c780 0xd204f0000003e3c0

def z864 : W := mkw 0x488374d1a146c660 0x2441ba68d0a36330 0xbeebfcf1e1c7c7f0 0xdf75fe78f0e3e3f8

def z865 : W := mkw 0x187dbf25f897706c 0x0c3edf92fc4bb836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z866 : W := mkw 0x06cd9f7600073b00 0x0366cfbb00039d80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z867 : W := mkw 0x008b54fc00068600 0x0045aa7e00034300 0xaecbfcfe0007c780 0xd765fe7f0003e3c0

def z868 : W := mkw 0x4881b651b1476268 0x2440db28d8a3b134 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z869 : W := mkw 0x00000412224c0bb2 0x00000209112605d9 0x7004000000043ffe 0xb802000000021fff

def z870 : W := mkw 0x186844ec25b7706c 0x0c34227612dbb836 0xd0dc00fe07fff87f 0xe86e007f03fffc3f

def z871 : W := mkw 0x07cfdffe1027bf00 0x03e7efff0813df80 0xefdbfffe183fff81 0xf7edffff0c1fffc0

def z872 : W := mkw 0x07cf5dfe00069f00 0x03e7aeff00034f80 0xaecbfcfe0007c780 0xd765fe7f0003e3c0

def z873 : W := mkw 0x07cfd6da0007bf00 0x03e7eb6d0003df80 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z874 : W := mkw 0x0200af3578d5726c 0x8100579abc6ab936 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z875 : W := mkw 0x0000000000000000 0x0000000000000000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z876 : W := mkw 0x020009264a981996 0x81000493254c0ccb 0x5114030f1e38387f 0x288a01878f1c1c3f

def z877 : W := mkw 0x1055bb01d801704c 0x082add80ec00b826 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z878 : W := mkw 0x8302cfbe58bdbf0e 0xc18167df2c5edf87 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z879 : W := mkw 0x00835df400068600 0x0041aefa00034300 0xafcbfffe0007c780 0xd7e5ffff0003e3c0

def z880 : W := mkw 0xb9575d8aee2e9db6 0x5cabaec577174edb 0x22b01c8ee6380781 0x11580e47731c03c0

def z881 : W := mkw 0xa74cab2f162979da 0x53a655978b14bced 0x5114030f1e38387f 0x288a01878f1c1c3f

def z882 : W := mkw 0x0800a201b0016068 0x04005100d800b034 0xdd2fe301f807f87e 0xee97f180fc03fc3f

def z883 : W := mkw 0xe102408a07688d92 0x7081204503b446c9 0x2090008e07f80781 0x1048004703fc03c0

def z884 : W := mkw 0x4fcfdffe8107bf00 0x27e7efff4083df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z885 : W := mkw 0x68013401a74640f0 0x34009a00d3a32078 0x12201c01e7c00070 0x09100e00f3e00038

def z886 : W := mkw 0x00bf5df4c9968600 0x005faefa64cb4300 0xaeebfcf0e1c7c780 0xd775fe7870e3e3c0

def z887 : W := mkw 0x1a55b23792db6bda 0x8d2ad91bc96db5ed 0xa4d9e0fe07fbc781 0x526cf07f03fde3c0

def z888 : W := mkw 0x07ffdffe4897bf00 0x03ffefff244bdf80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z889 : W := mkw 0x0002408200008d00 0x0001204100004680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z890 : W := mkw 0x688374d1a74ec6f6 0xb441ba68d3a7637b 0xbeeffcf1e7c7c7fe 0xdf77fe78f3e3e3ff

def z891 : W := mkw 0x68833451a346c6f0 0x34419a28d1a36378 0xbe6bfc71e1c7c7f0 0xdf35fe38f0e3e3f8

def z892 : W := mkw 0x1855bf25f807706c 0x0c2adf92fc03b836 0xdfeffffff807f87e 0xeff7fffffc03fc3f

def z893 : W := mkw 0xa103f2c99521e448 0x5081f964ca90f224 0x8409e0000003c000 0x4204f0000001e000

def z894 : W := mkw 0xa000a203162969da 0x500051018b14b4ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z895 : W := mkw 0x0030ebadddb00000 0x001875d6eed80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z896 : W := mkw 0x4a835df6e9d69f24 0xa541aefb74eb4f92 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z897 : W := mkw 0xa102c28a1229edda 0x508161450914f6ed 0xfd9fe38e183fffff 0xfecff1c70c1fffff

def z898 : W := mkw 0x1854af017807706c 0x0c2a5780bc03b836 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z899 : W := mkw 0x023c0d366adc1bb6 0x811e069b356e0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z900 : W := mkw 0x003d79edddb00000 0x001ebcf6eed80000 0x02f01cfffff80001 0x01780e7ffffc0000

def z901 : W := mkw 0x68002d01ef4450f4 0x34001680f7a2287a 0x5b261f01ffc4387e 0xad930f80ffe21c3f

def z902 : W := mkw 0x18d5bf51f807726c 0x0c6adfa8fc03b936 0xdf6fff71f807f87e 0xefb7ffb8fc03fc3f

def z903 : W := mkw 0x018fdffe0007af00 0x00c7efff0003d780 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z904 : W := mkw 0x1855bf41f907706c 0x0c2adfa0fc83b836 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z905 : W := mkw 0x07cfdbfe0003af00 0x03e7edff0001d780 0xafcbfffe0003c780 0x57e5ffff0001e3c0

def z906 : W := mkw 0x68002001efd040f4 0xb4001000f7e8207a 0x10200001e7c00070 0x08100000f3e00038

def z907 : W := mkw 0x1840a6013007706c 0x0c2053009803b836 0xd40de0000007f87e 0xea06f0000003fc3f

def z908 : W := mkw 0x003dfbedddb12008 0x001efdf6eed89004 0x4ff7fffffff8380f 0x27fbfffffffc1c07

def z909 : W := mkw 0xa122408a07b88d92 0x5091204503dc46c9 0x2090008e07f80781 0x1048004703fc03c0

def z910 : W := mkw 0x003cebad5cb00000 0x001e75d6ae580000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z911 : W := mkw 0x200374d1a744c6f0 0x1001ba68d3a26378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z912 : W := mkw 0xa30240be06288f92 0x5181205f031447c9 0x20d000fe06380781 0x1068007f031c03c0

def z913 : W := mkw 0x678a40fe07d88f92 0xb3c5207f03ec47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z914 : W := mkw 0x07cfd6da224fbfb6 0x83e7eb6d1127dfdb 0xf40de0000007fffe 0xfa06f0000003ffff

def z915 : W := mkw 0x07c796120007bf00 0x03e3cb090003df80 0xe409e0000007ff80 0xf204f0000003ffc0

def z916 : W := mkw 0x0302cbae0001bd00 0x018165d70000de80 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z917 : W := mkw 0x688374d1a746d6f4 0x3441ba68d3a36b7a 0xfeeffcf1e7c7fffe 0xff77fe78f3e3ffff

def z918 : W := mkw 0x00000d366adc0bb2 0x0000069b356e05d9 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z919 : W := mkw 0x00459f1000073200 0x0022cf8800039900 0xefcbfff00007ff80 0xf7e5fff80003ffc0

def z920 : W := mkw 0x0000ab0158016048 0x00005580ac00b024 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z921 : W := mkw 0x02400412224f3bb6 0x8120020911279ddb 0xf00c00000007fffe 0xf80600000003ffff

def z922 : W := mkw 0x0000a20110016048 0x000051008800b024 0xd40de0000007f87e 0xea06f0000003fc3f

def z923 : W := mkw 0x07cf9f760007bf00 0x03e7cfbb0003df80 0xef4bff700007ff80 0xf7a5ffb80003ffc0

def z924 : W := mkw 0x18459f006807706c 0x0c22cf803403b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z925 : W := mkw 0xa102c28a1629ad9a 0x508161450b14d6cd 0x2090008e06380781 0x10480047031c03c0

def z926 : W := mkw 0x4a813d75e9d65264 0xa5409ebaf4eb2932 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z927 : W := mkw 0x00013925c8900000 0x00009c92e4480000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z928 : W := mkw 0x074fdbee0001bd00 0x03a7edf70000de80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z929 : W := mkw 0x02000d366adc1bb6 0x8100069b356e0ddb 0x7004000000043ffe 0xb802000000021fff

def z930 : W := mkw 0x0302c2be0001af00 0x0181615f0000d780 0xedcbe3fe0007ff80 0xf6e5f1ff0003ffc0

def z931 : W := mkw 0x0200092448901004 0x8100049224480802 0x0bf21ffffff80001 0x05f90ffffffc0000

def z932 : W := mkw 0xc981965ab16f2b2a 0x64c0cb2d58b79595 0x43741f7ef9f8380f 0x21ba0fbf7cfc1c07

def z933 : W := mkw 0x07cfdffe2047bf20 0x03e7efff1023df90 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z934 : W := mkw 0x877c8b2e58b9390a 0x43be45972c5c9c85 0x4114030e1838380f 0x208a01870c1c1c07

def z935 : W := mkw 0x488354d081068600 0x2441aa6840834300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z936 : W := mkw 0x1855bf01f807706c 0x0c2adf80fc03b836 0xd50de3001807f87e 0xea86f1800c03fc3f

def z937 : W := mkw 0x0000092448900000 0x0000049224480000 0x02f01cfee7f80001 0x01780e7f73fc0000

def z938 : W := mkw 0x013c8b2e58b12900 0x009e45972c589480 0x4110030e18383801 0x208801870c1c1c00

def z939 : W := mkw 0x1a54ab27fad979fe 0x8d2a5593fd6cbcff 0x5134030ffff8387f 0x289a0187fffc1c3f

def z940 : W := mkw 0x00102925d8900000 0x00081492ec480000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z941 : W := mkw 0x1855b601b007706c 0x0c2adb00d803b836 0xde2ffc01e007f87e 0xef17fe00f003fc3f

def z942 : W := mkw 0x078fdffe00068f00 0x03c7efff00034780 0xafcbfffe0007c780 0xd7e5ffff0003e3c0

def z943 : W := mkw 0xf9c20412224ffffe 0x7ce102091127ffff 0xf00c00000007fffe 0xf80600000003ffff

def z944 : W := mkw 0x07cfdffe0007bf00 0x03e7efff0003df80 0xffcfffff1807fffe 0xffe7ffff8c03ffff

def z945 : W := mkw 0x001dfbedd8900000 0x000efdf6ec480000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z946 : W := mkw 0x0001141000060200 0x00008a0800030100 0xaecbfcf00007c780 0xd765fe780003e3c0

def z947 : W := mkw 0x07cfdffe4807bf00 0x03e7efff2403df80 0xefebfffff807ff80 0xf7f5fffffc03ffc0

def z948 : W := mkw 0xe8002001a74840fa 0x74001000d3a4207d 0x10240001e7c0007e 0x08120000f3e0003f

def z949 : W := mkw 0x47cfdffe0147bf00 0x23e7efff00a3df80 0xefcbfffe01c7ff80 0xf7e5ffff00e3ffc0

def z950 : W := mkw 0x917c8b2e58b9390e 0x48be45972c5c9c87 0x4114030e1838380f 0x208a01870c1c1c07

def z951 : W := mkw 0xa100a209162960da 0x508051048b14b06d 0x101400011e38007f 0x080a00008f1c003f

def z952 : W := mkw 0x0028092c48b00000 0x0014049624580000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z953 : W := mkw 0x1a55bf35f807726c 0x0d2adf9afc03b936 0xdf6fff71f807f87e 0xefb7ffb8fc03fc3f

def z954 : W := mkw 0xa0002001366840fa 0x500010009b34207d 0x10340001fff8007f 0x081a0000fffc003f

def z955 : W := mkw 0x6a835df6efde9fb6 0xb541aefb77ef4fdb 0x22f01cfee7f80781 0x11780e7f73fc03c0

def z956 : W := mkw 0x5ad5bf75f9d7726c 0xad6adfbafcebb936 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z957 : W := mkw 0x00bfdffc58b68600 0x005feffe2c5b4300 0xafdbfffe183fc781 0xd7edffff0c1fe3c0

def z958 : W := mkw 0x00002411224442f0 0x0000120891222178 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z959 : W := mkw 0xe8302001fff840fa 0x74181000fffc207d 0x10340001fff8007f 0x081a0000fffc003f

def z960 : W := mkw 0x5fdfdffee947bf24 0x2fefefff74a3df92 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z961 : W := mkw 0x68002001ef4040f4 0x34001000f7a0207a 0x10240001ffc0007e 0x08120000ffe0003f

def z962 : W := mkw 0x057dfbedddb12000 0x02befdf6eed89000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z963 : W := mkw 0xa2000412224c5bfe 0xd100020911262dff 0x7004000000043ffe 0xb802000000021fff

def z964 : W := mkw 0xe38240fe07f88f92 0xf1c1207f03fc47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z965 : W := mkw 0x1a55b613b24f7bfe 0x8d2adb09d927bdff 0xf40de0000007fffe 0xfa06f0000003ffff

def z966 : W := mkw 0xa3020412224c9fb6 0xd181020911264fdb 0x7004000000043ffe 0xb802000000021fff

def z967 : W := mkw 0x18553d01e807706c 0x0c2a9e80f403b836 0xde2ffc01e007f87e 0xef17fe00f003fc3f

def z968 : W := mkw 0x0001fbedddb00000 0x0000fdf6eed80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z969 : W := mkw 0x18413d01e807706c 0x0c209e80f403b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z970 : W := mkw 0x58d7ffd1f947f66c 0x2c6bffe8fca3fb36 0xffeffff1f9c7fffe 0xfff7fff8fce3ffff

def z971 : W := mkw 0xa102e28b1629edda 0x508171458b14f6ed 0xffffffffffffffff 0xffffffffffffffff

def z972 : W := mkw 0x78553d01ef4650f4 0x3c2a9e80f7a3287a 0x12201c01e7c00070 0x09100e00f3e00038

def z973 : W := mkw 0x1a55bf25f897706c 0x8d2adf92fc4bb836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z974 : W := mkw 0x000029255cb00000 0x00001492ae580000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z975 : W := mkw 0x028fdffe00069f00 0x0147efff00034f80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z976 : W := mkw 0x02459f1200073b00 0x0122cf8900039d80 0xef0bff000007ff80 0xf785ff800003ffc0

def z977 : W := mkw 0x088374d1a246c6f0 0x0441ba68d1236378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z978 : W := mkw 0x07aa40fe07f88f92 0x83d5207f03fc47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z979 : W := mkw 0x6fc20412224ffff6 0xb7e102091127fffb 0xf00c00000007fffe 0xf80600000003ffff

def z980 : W := mkw 0x003d9b6cd9b00000 0x001ecdb66cd80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z981 : W := mkw 0x06c00412224e1bb6 0x8360020911270ddb 0x7004000000043ffe 0xb802000000021fff

def z982 : W := mkw 0x030fdffe0005bf00 0x0187efff0002df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z983 : W := mkw 0x078b5dfe00069f00 0x03c5aeff00034f80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z984 : W := mkw 0x070ac2ae0001ad00 0x038561570000d680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z985 : W := mkw 0x000dfbed5cb00000 0x0006fdf6ae580000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z986 : W := mkw 0x08013401a0064060 0x04009a00d0032030 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z987 : W := mkw 0x00835dd000069600 0x0041aee800034b00 0xefcbfff00007ff80 0xf7e5fff80003ffc0

def z988 : W := mkw 0x003dfbedddb00000 0x001efdf6eed80000 0x06f1fcfee7f80001 0x0378fe7f73fc0000

def z989 : W := mkw 0x078a40fe00008f00 0x03c5207f00004780 0xaccbe0fe0007c780 0xd665f07f0003e3c0

def z990 : W := mkw 0xe8002001366840fa 0x740010009b34207d 0x101400011e38007f 0x080a00008f1c003f

def z991 : W := mkw 0x0801b20190036048 0x0400d900c801b024 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z992 : W := mkw 0x06cfdff40007b600 0x0367effa0003db00 0xefcbfff00007ff80 0xf7e5fff80003ffc0

def z993 : W := mkw 0x688374d1b746c6f8 0x3441ba68dba3637c 0xbeeffcf1ffc7c7fe 0xdf77fe78ffe3e3ff

def z994 : W := mkw 0x07cfdffe2047bf24 0x83e7efff1023df92 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z995 : W := mkw 0x17ffdffe58b7bf0c 0x0bffefff2c5bdf86 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z996 : W := mkw 0x680060c1a74040f0 0x34003060d3a02078 0x10e000f1e7c00070 0x08700078f3e00038

def z997 : W := mkw 0x5855bf01f947706c 0x2c2adf80fca3b836 0xdf2fff01f9c7f87e 0xef97ff80fce3fc3f

def z998 : W := mkw 0x028240f602d88f92 0x8141207b016c47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z999 : W := mkw 0x0001b60110076048 0x0000db008803b024 0xdf0fff011807f87e 0xef87ff808c03fc3f

def z1000 : W := mkw 0x68002001b74040f8 0x34001000dba0207c 0x10240001ffc0007e 0x08120000ffe0003f

def z1001 : W := mkw 0x0000820000012000 0x0000410000009000 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1002 : W := mkw 0x6ecd3d75a74652f0 0x37669ebad3a32978 0x12601c71e7c00070 0x09300e38f3e00038

def z1003 : W := mkw 0xa10240ca07288d92 0x50812065039446c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z1004 : W := mkw 0x00008f0068053024 0x0000478034029812 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1005 : W := mkw 0x408354d001468600 0x2041aa6800a34300 0xaecbfcf001c7c780 0xd765fe7800e3e3c0

def z1006 : W := mkw 0x0845bf01e8077064 0x0422df80f403b832 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1007 : W := mkw 0x0000af0110057048 0x000057808802b824 0xdf0fff011807f87e 0xef87ff808c03fc3f

def z1008 : W := mkw 0x02000412224c0bb2 0x81000209112605d9 0x30000000000407f0 0x98000000000203f8

def z1009 : W := mkw 0x2002e2891621e4d8 0x100171448b10f26c 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1010 : W := mkw 0x1055bf015807704c 0x082adf80ac03b826 0xdf0fff011807f87e 0xef87ff808c03fc3f

def z1011 : W := mkw 0x97dfdffe582fbf0e 0x4befefff2c17df87 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z1012 : W := mkw 0x1855bf01f807706c 0x0c2adf80fc03b836 0xdfbfff8ffe3ff87f 0xefdfffc7ff1ffc3f

def z1013 : W := mkw 0x07ffdffe1027bf00 0x03ffefff0813df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1014 : W := mkw 0x0742c28a0001bd00 0x03a161450000de80 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1015 : W := mkw 0x003ffbedddb08400 0x001ffdf6eed84200 0xaffbffffffffc781 0xd7fdffffffffe3c0

def z1016 : W := mkw 0x688370c18702c4d0 0x3441b860c3816268 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1017 : W := mkw 0x0000820202092992 0x00004101010494c9 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1018 : W := mkw 0x07cfdffe0007bf00 0x03e7efff0003df80 0xe649fc700007ff80 0xf324fe380003ffc0

def z1019 : W := mkw 0x1855bb01f803706c 0x0c2add80fc01b836 0xd52de301f803f87e 0x6a96f180fc01fc3f

def z1020 : W := mkw 0x04fdfbedddb20000 0x027efdf6eed90000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1021 : W := mkw 0x003df2c995200000 0x001ef964ca900000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1022 : W := mkw 0x5eddbf75f947726c 0x2f6edfbafca3b936 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z1023 : W := mkw 0x05cfdbee0003ad00 0x02e7edf70001d680 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1024 : W := mkw 0xb912e28b9629edda 0x5c897145cb14f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1025 : W := mkw 0x68013411a74642f0 0x34009a08d3a32178 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1026 : W := mkw 0x688260c1a740c4f0 0x34413060d3a06278 0x10200001e7c00070 0x08100000f3e00038

def z1027 : W := mkw 0x0000092448901004 0x0000049224480802 0x4bf61ffffff8380f 0x25fb0ffffffc1c07

def z1028 : W := mkw 0xa000200116f840da 0xd00010008b7c206d 0x101400011ff8007f 0x080a00008ffc003f

def z1029 : W := mkw 0x000170c985200000 0x0000b864c2900000 0x0ef3fcffe7f80001 0x0779fe7ff3fc0000

def z1030 : W := mkw 0xa10a40ee06288d92 0x50852077031446c9 0x20d000fe06380781 0x1068007f031c03c0

def z1031 : W := mkw 0x0347dfbe0007bf00 0x01a3efdf0003df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1032 : W := mkw 0x000049ac4cb00000 0x000024d626580000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1033 : W := mkw 0x1a553d35fade52fe 0x8d2a9e9afd6f297f 0x12741c71fff8007f 0x093a0e38fffc003f

def z1034 : W := mkw 0x68002401a74440f0 0x34001200d3a22078 0x1a221c01e7c40070 0x8d110e00f3e20038

def z1035 : W := mkw 0x68002001a7d840f2 0xb4001000d3ec2079 0x10300001e7f80071 0x08180000f3fc0038

def z1036 : W := mkw 0x008354d020468620 0x0041aa6810234310 0xaeebfcf0e1c7c780 0xd775fe7870e3e3c0

def z1037 : W := mkw 0x0845bf01b0077068 0x0422df80d803b834 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1038 : W := mkw 0x00011410224602b0 0x00008a0811230158 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1039 : W := mkw 0x68802051a74042f0 0x34401028d3a02178 0x10600071e7c00070 0x08300038f3e00038

def z1040 : W := mkw 0x0fcfdffea007bf20 0x07e7efff5003df90 0xefebfffee007ff80 0xf7f5ffff7003ffc0

def z1041 : W := mkw 0x07cfdfda0007bf00 0x03e7efed0003df80 0xef0bff000007ff80 0xf785ff800003ffc0

def z1042 : W := mkw 0x003179e5ddb00000 0x0018bcf2eed80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1043 : W := mkw 0x184114002007706c 0x0c208a001003b836 0xde0ffc000007f87e 0xef07fe000003fc3f

def z1044 : W := mkw 0xa13cab2fdfb969da 0x509e5597efdcb4ed 0x5134030ffff8387f 0x289a0187fffc1c3f

def z1045 : W := mkw 0x6f4cab2fa74179f0 0x37a65597d3a0bcf8 0x5120030fe7c03870 0x28900187f3e01c38

def z1046 : W := mkw 0x000020017ad840fe 0x80001000bd6c207f 0x10340001fff8007f 0x081a0000fffc003f

def z1047 : W := mkw 0x00459f0000073000 0x0022cf8000039800 0xdf0fff011807f87e 0xef87ff808c03fc3f

def z1048 : W := mkw 0x07cfd2da0003af00 0x03e7e96d0001d780 0xa409e0000003c780 0x5204f0000001e3c0

def z1049 : W := mkw 0x0801bf01f807706c 0x0400df80fc03b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1050 : W := mkw 0x0000a20910216048 0x000051048810b024 0xdd1fe30f183ff87f 0xee8ff1878c1ffc3f

def z1051 : W := mkw 0x07cfdffe4897bf00 0x03e7efff244bdf80 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z1052 : W := mkw 0xa102a20b1229edda 0x508151058914f6ed 0xfd1fe30f183fffff 0xfe8ff1878c1fffff

def z1053 : W := mkw 0x68002001b76040f0 0x34001000dbb02078 0x10300001fff80071 0x08180000fffc0038

def z1054 : W := mkw 0x28002001a60040f0 0x14001000d3002078 0x10200001e6000070 0x08100000f3000038

def z1055 : W := mkw 0xe9bff2c99523e448 0x74dff964ca91f224 0x8409e0000003c000 0x4204f0000001e000

def z1056 : W := mkw 0x06cfdffc00069600 0x0367effe00034b00 0xafcbfffe0007c780 0xd7e5ffff0003e3c0

def z1057 : W := mkw 0x058ac2ca0001ad00 0x02c561650000d680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1058 : W := mkw 0x184596002007706c 0x0c22cb001003b836 0xd40de0000007f87e 0xea06f0000003fc3f

def z1059 : W := mkw 0x07dfdffec807bf00 0x03efefff6403df80 0xefebfffee007ff80 0xf7f5ffff7003ffc0

def z1060 : W := mkw 0x183dfbedddb04048 0x0c1efdf6eed82024 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1061 : W := mkw 0x0102c28a1001ad08 0x008161450800d684 0xed8fe38e1807ff8e 0xf6c7f1c70c03ffc7

def z1062 : W := mkw 0x07cecfbe0007bf00 0x03e767df0003df80 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1063 : W := mkw 0x17dfdffe4807bf04 0x0befefff2403df82 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1064 : W := mkw 0x058b54d800068600 0x02c5aa6c00034300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1065 : W := mkw 0x1855bf25f897706c 0x0c2adf92fc4bb836 0xdf3fff0ff83ff87f 0xef9fff87fc1ffc3f

def z1066 : W := mkw 0x688374d9a766c6f0 0x3441ba6cd3b36378 0xbefbfcffe7ffc7f1 0xdf7dfe7ff3ffe3f8

def z1067 : W := mkw 0xf9d7f2c99523e448 0x7cebf964ca91f224 0x8409e0000003c000 0x4204f0000001e000

def z1068 : W := mkw 0x60bffbedddb08400 0x305ffdf6eed84200 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1069 : W := mkw 0xa0002001162040d8 0x500010008b10206c 0x1000000106000070 0x0800000083000038

def z1070 : W := mkw 0x074c8b2e48913900 0x03a6459724489c80 0x4110030e18383801 0x208801870c1c1c00

def z1071 : W := mkw 0x628240d207488f92 0xb141206903a447c9 0x20c000f007c00780 0x1060007803e003c0

def z1072 : W := mkw 0x67cfdffe0507bf00 0x33e7efff0283df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1073 : W := mkw 0x003dfbedddb04048 0x001efdf6eed82024 0x1ff7fffffff8007f 0x0ffbfffffffc003f

def z1074 : W := mkw 0x78fffbedddb3e448 0x3c7ffdf6eed9f224 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1075 : W := mkw 0x008350d000028600 0x0041a86800014300 0xa4c9e0f00003c780 0x5264f0780001e3c0

def z1076 : W := mkw 0x0000820200012900 0x0000410100009480 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1077 : W := mkw 0x00c7d6d00007a600 0x0063eb680003d300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1078 : W := mkw 0x074fdfae0007bd00 0x03a7efd70003de80 0xef8bff8e0007ff80 0xf7c5ffc70003ffc0

def z1079 : W := mkw 0x688374d18506c640 0x3441ba68c2836320 0xaeebfcf1e7c7c780 0xd775fe78f3e3e3c0

def z1080 : W := mkw 0xa102608b1628cdda 0x508130458b1466ed 0x2090008e06380781 0x10480047031c03c0

def z1081 : W := mkw 0xe8002001972840da 0x74001000cb94206d 0x101400011e38007f 0x080a00008f1c003f

def z1082 : W := mkw 0x07cfdffe0007bf00 0x03e7efff0003df80 0xefebffffe7c7ff80 0xf7f5fffff3e3ffc0

def z1083 : W := mkw 0x0147d28a0003ad00 0x00a3e9450001d680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1084 : W := mkw 0x107dfbedddb12008 0x083efdf6eed89004 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1085 : W := mkw 0xb156e28b1629edda 0x58ab71458b14f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1086 : W := mkw 0x1a55bf11f847726c 0x8d2adf88fc23b936 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1087 : W := mkw 0x028354d200069f00 0x0141aa6900034f80 0xeecbfcf00007ff80 0xf765fe780003ffc0

def z1088 : W := mkw 0x68002001a74840f2 0x34001000d3a42079 0x10340001fff8007f 0x081a0000fffc003f

def z1089 : W := mkw 0x0000a20114216048 0x000051008a10b024 0xdd1fe3011e3ff87f 0xee8ff1808f1ffc3f

def z1090 : W := mkw 0x103dfbedddb0000c 0x081efdf6eed80006 0x0ff7fffffff8000f 0x07fbfffffffc0007

def z1091 : W := mkw 0x07cfdffe68d7bf24 0x83e7efff346bdf92 0xffeffffff9c7fffe 0xfff7fffffce3ffff

def z1092 : W := mkw 0x07c2c69a0007bf00 0x03e1634d0003df80 0xe409e0000007ff80 0xf204f0000003ffc0

def z1093 : W := mkw 0x187dbf41f907706c 0x0c3edfa0fc83b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1094 : W := mkw 0x078a40fe02088f92 0x03c5207f010447c9 0x20d000fe06380781 0x1068007f031c03c0

def z1095 : W := mkw 0x5ad51d74e9d61224 0xad6a8eba74eb0912 0x02601c70e1c00000 0x01300e3870e00000

def z1096 : W := mkw 0x05cfd2d80003a600 0x02e7e96c0001d300 0xa4c9e0f00003c780 0x5264f0780001e3c0

def z1097 : W := mkw 0x003ddbecddb00000 0x001eedf66ed80000 0x03f01ffefff80001 0x01f80fff7ffc0000

def z1098 : W := mkw 0x81008b2e58b9290a 0x408045972c5c9485 0x4114030e1838380f 0x208a01870c1c1c07

def z1099 : W := mkw 0x1a400412224e1bb6 0x8d20020911270ddb 0x7004000000043ffe 0xb802000000021fff

def z1100 : W := mkw 0xb8302001ffb840fe 0x5c181000ffdc207f 0x10340001fff8007f 0x081a0000fffc003f

def z1101 : W := mkw 0x688374d1a746c6f0 0x3441ba68d3a36378 0xbffbffffffffc7f1 0xdffdffffffffe3f8

def z1102 : W := mkw 0x608374d187468690 0x3041ba68c3a34348 0xaeebfcf1e7c7c780 0xd775fe78f3e3e3c0

def z1103 : W := mkw 0x1875bf25fdb7706c 0x0c3adf92fedbb836 0xdffffffffffff87f 0xeffffffffffffc3f

def z1104 : W := mkw 0x000049e44d900000 0x000024f226c80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1105 : W := mkw 0x05c2c28a0003ad00 0x02e161450001d680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1106 : W := mkw 0x0001b20190016048 0x0000d900c800b024 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1107 : W := mkw 0x003ddbec58b00000 0x001eedf62c580000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1108 : W := mkw 0x0a000412224e5bf6 0x8500020911272dfb 0xf00c00000007fffe 0xf80600000003ffff

def z1109 : W := mkw 0x07cfd6da0007bf00 0x03e7eb6d0003df80 0xeecbfcf00007ff80 0xf765fe780003ffc0

def z1110 : W := mkw 0x00459f0000077048 0x0022cf800003b824 0xdf0fff000007f87e 0xef87ff800003fc3f

def z1111 : W := mkw 0xb855bf01fc27706c 0x5c2adf80fe13b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1112 : W := mkw 0xa102ebad5cb1e448 0x508175d6ae58f224 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1113 : W := mkw 0x0002408202088d92 0x00012041010446c9 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1114 : W := mkw 0x18413401a007706c 0x0c209a00d003b836 0xd40de0000007f87e 0xea06f0000003fc3f

def z1115 : W := mkw 0xe18240ca07288d92 0x70c12065039446c9 0x2090008e06380781 0x10480047031c03c0

def z1116 : W := mkw 0x0815bf01f8076068 0x040adf80fc03b034 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1117 : W := mkw 0x6a000412224c5bf6 0xb500020911262dfb 0x7004000000043ffe 0xb802000000021fff

def z1118 : W := mkw 0x68002001efd040f0 0x34001000f7e82078 0x10300001fff80071 0x08180000fffc0038

def z1119 : W := mkw 0x07c7dfd20007bf00 0x03e3efe90003df80 0xefcbfff00007ff80 0xf7e5fff80003ffc0

def z1120 : W := mkw 0xa7cfdffe0427bf00 0x53e7efff0213df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1121 : W := mkw 0x00bffbedddb28400 0x005ffdf6eed94200 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1122 : W := mkw 0x03008b2e48993906 0x81804597244c9c83 0x4114030e1838380f 0x208a01870c1c1c07

def z1123 : W := mkw 0x8102c28a1021ad08 0x408161450810d684 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1124 : W := mkw 0x20002001264040f0 0x1000100093202078 0x10200001e7c00070 0x08100000f3e00038

def z1125 : W := mkw 0x07cfdffe000fbf06 0x83e7efff0007df83 0xefcffffe0007ff8e 0xf7e7ffff0003ffc7

def z1126 : W := mkw 0x003dfbedddb16048 0x001efdf6eed8b024 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1127 : W := mkw 0x28037491a646c6f0 0x1401ba48d3236378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1128 : W := mkw 0x87cfdffe58bfbf0e 0xc3e7efff2c5fdf87 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z1129 : W := mkw 0xb8002001362840fe 0x5c0010009b14207f 0x101400011e38007f 0x080a00008f1c003f

def z1130 : W := mkw 0xa102e28b9729edda 0x50817145cb94f6ed 0xfdbfe38fffffffff 0xfedff1c7ffffffff

def z1131 : W := mkw 0x008240d000008600 0x0041206800004300 0xaccbe0f00007c780 0xd665f0780003e3c0

def z1132 : W := mkw 0x107dfbedddb1704c 0x083efdf6eed8b826 0xdffffffffffff87f 0xeffffffffffffc3f

def z1133 : W := mkw 0x6a8374d3a74edff6 0xb541ba69d3a76ffb 0xf40de0000007fffe 0xfa06f0000003ffff

def z1134 : W := mkw 0x1840a20110036048 0x0c2051008801b024 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1135 : W := mkw 0x1fdfdffef807bf2c 0x0fefefff7c03df96 0xefeffffef807ff8e 0xf7f7ffff7c03ffc7

def z1136 : W := mkw 0x03020412224dbfb6 0x818102091126dfdb 0xf00c00000007fffe 0xf80600000003ffff

def z1137 : W := mkw 0x1855bf01b007706c 0x0c2adf80d803b836 0xdf0fff000007f87e 0xef87ff800003fc3f

def z1138 : W := mkw 0x0000ab015801704c 0x00005580ac00b826 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1139 : W := mkw 0x68002001a74040f0 0x34001000d3a02078 0x1ae21cf1e7c00070 0x0d710e78f3e00038

def z1140 : W := mkw 0x208374d18706c6d0 0x1041ba68c3836368 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1141 : W := mkw 0x1fdfdffee8d7bf24 0x8fefefff746bdf92 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z1142 : W := mkw 0x1855bb01d803704c 0x0c2add80ec01b826 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1143 : W := mkw 0xa00020015eb840da 0x50001000af5c206d 0x10340001fff8007f 0x081a0000fffc003f

def z1144 : W := mkw 0x4abd1d74e9d61224 0xa55e8eba74eb0912 0x02601c70e1c00000 0x01300e3870e00000

def z1145 : W := mkw 0xa102408a06288d92 0x50812045031446c9 0x2992038f1e380781 0x14c901c78f1c03c0

def z1146 : W := mkw 0x02000d3668941b24 0x0100069b344a0d92 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1147 : W := mkw 0x17dfdffe589fbf0e 0x8befefff2c4fdf87 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z1148 : W := mkw 0x06cf5df600069f00 0x0367aefb00034f80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1149 : W := mkw 0x074c8b2e48913904 0x83a6459724489c82 0x4100030e00003800 0x2080018700001c00

def z1150 : W := mkw 0x07cfdffe0427bf00 0x03e7efff0213df80 0xefdbfffe063fff81 0xf7edffff031fffc0

def z1151 : W := mkw 0x002dfbed85b00000 0x0016fdf6c2d80000 0x0ff3ffffe7f80001 0x07f9fffff3fc0000

def z1152 : W := mkw 0x0044ab0110017048 0x002255808800b824 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1153 : W := mkw 0x013ffbedddb1a400 0x009ffdf6eed8d200 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1154 : W := mkw 0x0000ab2558900000 0x00005592ac480000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1155 : W := mkw 0x0183d2ca0003ad00 0x00c1e9650001d680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1156 : W := mkw 0xa03d3965dfb840da 0x501e9cb2efdc206d 0x12741c71fff8007f 0x093a0e38fffc003f

def z1157 : W := mkw 0x05cfdfca0007bd00 0x02e7efe50003de80 0xef8bff8e0007ff80 0xf7c5ffc70003ffc0

def z1158 : W := mkw 0x1854ab01f801706c 0x0c2a5580fc00b836 0xdd2fe301f807f87e 0xee97f180fc03fc3f

def z1159 : W := mkw 0x0102c28a0001ad00 0x008161450000d680 0xe409e0000007ff80 0xf204f0000003ffc0

def z1160 : W := mkw 0x1875bf01fd27706c 0x0c3adf80fe93b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1161 : W := mkw 0x18559f00e807706c 0x0c2acf807403b836 0xdf2fff00e007f87e 0xef97ff807003fc3f

def z1162 : W := mkw 0xb8102001fa0840fe 0x5c081000fd04207f 0x10240001f800007e 0x08120000fc00003f

def z1163 : W := mkw 0x683d3965efd040f0 0x341e9cb2f7e82078 0x12601c71e7c00070 0x09300e38f3e00038

def z1164 : W := mkw 0x05cfd6da0007af00 0x02e7eb6d0003d780 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1165 : W := mkw 0x0102c28a0001ad00 0x008161450000d680 0xed9be38f1e3fff81 0xf6cdf1c78f1fffc0

def z1166 : W := mkw 0x000170e585900000 0x0000b872c2c80000 0x0ef3fcffe7f80001 0x0779fe7ff3fc0000

def z1167 : W := mkw 0x1a000412224c5bfe 0x8d00020911262dff 0x7004000000043ffe 0xb802000000021fff

def z1168 : W := mkw 0x0182c2da0001af00 0x00c1616d0000d780 0xedcbe3fe0007ff80 0xf6e5f1ff0003ffc0

def z1169 : W := mkw 0x2002408206088d92 0x10012041030446c9 0x2090008e06380781 0x10480047031c03c0

def z1170 : W := mkw 0x02000412224d7bfe 0x810002091126bdff 0xf00c00000007fffe 0xf80600000003ffff

def z1171 : W := mkw 0x07cfd6fe0007af00 0x03e7eb7f0003d780 0xaecbfcfe0007c780 0xd765fe7f0003e3c0

def z1172 : W := mkw 0x000fdbec00008400 0x0007edf600004200 0xafcbfffe0007c780 0xd7e5ffff0003e3c0

def z1173 : W := mkw 0x48bfdffce9d68620 0x245feffe74eb4310 0xafebfffee1c7c780 0xd7f5ffff70e3e3c0

def z1174 : W := mkw 0x0107db8a0001ad00 0x0083edc50000d680 0xef8bff8e0007ff80 0xf7c5ffc70003ffc0

def z1175 : W := mkw 0x023dfbedddb01004 0x811efdf6eed80802 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1176 : W := mkw 0x127c8b2e58b9390e 0x893e45972c5c9c87 0x4114030e1838380f 0x208a01870c1c1c07

def z1177 : W := mkw 0x6a002d35efd452f4 0xb500169af7ea297a 0x12601c71e7c00070 0x09300e38f3e00038

def z1178 : W := mkw 0x0102c28a0421ad00 0x008161450210d680 0xed9be38e063fff81 0xf6cdf1c7031fffc0

def z1179 : W := mkw 0x8183d6da102faf0a 0x40c1eb6d0817d785 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z1180 : W := mkw 0x4fcfdffe2047bf20 0x27e7efff1023df90 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1181 : W := mkw 0xa0002001162840da 0x500010008b14206d 0x1996038f1e38007f 0x0ccb01c78f1c003f

def z1182 : W := mkw 0x18113d01f806506c 0x0c089e80fc032836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1183 : W := mkw 0xb8102001962840da 0x5c081000cb14206d 0x101400011e38007f 0x080a00008f1c003f

def z1184 : W := mkw 0xa10260891628c4da 0x508130448b14626d 0x101400011e38007f 0x080a00008f1c003f

def z1185 : W := mkw 0x48813451a34642f0 0x24409a28d1a32178 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1186 : W := mkw 0x38102001fe0040fc 0x1c081000ff00207e 0x10240001fe00007e 0x08120000ff00003f

def z1187 : W := mkw 0x02820412224e9fb6 0x8141020911274fdb 0xf00c00000007fffe 0xf80600000003ffff

def z1188 : W := mkw 0x07cfdffe2007bf24 0x03e7efff1003df92 0xffcffffe0007fffe 0xffe7ffff0003ffff

def z1189 : W := mkw 0xa000a209162840da 0x500051048b14206d 0x1114030f1e38007f 0x088a01878f1c003f

def z1190 : W := mkw 0x00300924c9900000 0x0018049264c80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1191 : W := mkw 0x05cfdbec4893a400 0x02e7edf62449d200 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1192 : W := mkw 0xa102608b16288d92 0x508130458b1446c9 0x2090008f1e380781 0x104800478f1c03c0

def z1193 : W := mkw 0x87cfdffe002fbf02 0x43e7efff0017df81 0xefdbfffe003fff81 0xf7edffff001fffc0

def z1194 : W := mkw 0x002840ec05b00000 0x0014207602d80000 0x0af21cffe7f80001 0x05790e7ff3fc0000

def z1195 : W := mkw 0x1855bf25f897706c 0x0c2adf92fc4bb836 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z1196 : W := mkw 0x1840af017807706c 0x0c205780bc03b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1197 : W := mkw 0xa0002001366840fe 0xd00010009b34207f 0x101400011e38007f 0x080a00008f1c003f

def z1198 : W := mkw 0x07820412224c9fb6 0x83c1020911264fdb 0x7004000000043ffe 0xb802000000021fff

def z1199 : W := mkw 0x68833411a246c6f0 0x34419a08d1236378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1200 : W := mkw 0x0045bf017807706c 0x0022df80bc03b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1201 : W := mkw 0xa10240ae06b88d92 0x50812057035c46c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z1202 : W := mkw 0x2002e28b1628cdd2 0x100171458b1466e9 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1203 : W := mkw 0x07cf5dfe6ade9fb6 0x83e7aeff356f4fdb 0x22f01cfee7f80781 0x11780e7f73fc03c0

def z1204 : W := mkw 0x688374d1a746c6f0 0x3441ba68d3a36378 0xb669fc70e1c7c7f0 0xdb34fe3870e3e3f8

def z1205 : W := mkw 0x1a7dbf75f9d7726c 0x8d3edfbafcebb936 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z1206 : W := mkw 0xe8002001a76840f2 0x74001000d3b42079 0x10300001e7f80071 0x08180000f3fc0038

def z1207 : W := mkw 0xa102408a06288d92 0x50812045031446c9 0x2000000000000780 0x10000000000003c0

def z1208 : W := mkw 0x0102cbae4891ad00 0x008165d72448d680 0xeffbffffffffff81 0xf7fdffffffffffc0

def z1209 : W := mkw 0x1815bb01f801606c 0x0c0add80fc00b036 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1210 : W := mkw 0x8102e28b1029ed4a 0x408171458814f6a5 0xfd9fe38f183fffff 0xfecff1c78c1fffff

def z1211 : W := mkw 0x018354da00068f00 0x00c1aa6d00034780 0xaecbfcfe0007c780 0xd765fe7f0003e3c0

def z1212 : W := mkw 0x07ffdffe5db7bf00 0x03ffefff2edbdf80 0xefdbfffe1fffff81 0xf7edffff0fffffc0

def z1213 : W := mkw 0x0083d6d00007a600 0x0041eb680003d300 0xefcbfff00007ff80 0xf7e5fff80003ffc0

def z1214 : W := mkw 0xa302409a06688f92 0xd181204d033447c9 0x2090008e06380781 0x10480047031c03c0

def z1215 : W := mkw 0x07cb54fe0007bf00 0x03e5aa7f0003df80 0xeecbfcfe0007ff80 0xf765fe7f0003ffc0

def z1216 : W := mkw 0x07efdffe4db7bf00 0x03f7efff26dbdf80 0xeffbffffffffff81 0xf7fdffffffffffc0

def z1217 : W := mkw 0x1edd1d74e8d61224 0x8f6e8eba746b0912 0x02601c70e1c00000 0x01300e3870e00000

def z1218 : W := mkw 0x007dfbedddb32000 0x003efdf6eed99000 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1219 : W := mkw 0x688374d1a74ec6f2 0x3441ba68d3a76379 0xbefffcf1ffffc7ff 0xdf7ffe78ffffe3ff

def z1220 : W := mkw 0x12548f127a4d3bbe 0x892a47893d269ddf 0x7104030018043ffe 0xb88201800c021fff

def z1221 : W := mkw 0x1855b20190036048 0x0c2ad900c801b024 0xd40de0000007f87e 0xea06f0000003fc3f

def z1222 : W := mkw 0x1855b601f807706c 0x0c2adb00fc03b836 0xd42de001f807f87e 0xea16f000fc03fc3f

def z1223 : W := mkw 0x02000412224c1bb6 0x8100020911260ddb 0x7906030118043ffe 0xbc8301808c021fff

def z1224 : W := mkw 0x0015fbe5dd900000 0x000afdf2eec80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1225 : W := mkw 0xeb820412224ffffe 0xf5c102091127ffff 0xf00c00000007fffe 0xf80600000003ffff

def z1226 : W := mkw 0x030240be02d88f92 0x8181205f016c47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z1227 : W := mkw 0x1a559f36e8d73b24 0x8d2acf9b746b9d92 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z1228 : W := mkw 0xe9bffbedddb3e448 0x74dffdf6eed9f224 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1229 : W := mkw 0x002009244db00000 0x0010049226d80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1230 : W := mkw 0xa78a40fe06f88f92 0xd3c5207f037c47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z1231 : W := mkw 0x78102001ef4040f4 0x3c081000f7a0207a 0x10200001e7c00070 0x08100000f3e00038

def z1232 : W := mkw 0x608264d12744c6f0 0x3041326893a26378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1233 : W := mkw 0x02008f3600053b00 0x0100479b00029d80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1234 : W := mkw 0x00151924c8900000 0x000a8c9264480000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1235 : W := mkw 0x05bffbedddb08400 0x02dffdf6eed84200 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1236 : W := mkw 0x18302001fff840fe 0x8c181000fffc207f 0x10340001fff8007f 0x081a0000fffc003f

def z1237 : W := mkw 0x003dfbedddb12000 0x001efdf6eed89000 0xcffbfffffffff801 0xe7fdfffffffffc00

def z1238 : W := mkw 0x683cab2dfff040f0 0x341e5596fff82078 0x1130030ffff80071 0x08980187fffc0038

def z1239 : W := mkw 0x010ecbae0001ad00 0x008765d70000d680 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1240 : W := mkw 0x07cfdffe0507bf00 0x03e7efff0283df80 0xefcbfffe07c7ff80 0xf7e5ffff03e3ffc0

def z1241 : W := mkw 0x07efdffe0197bf00 0x03f7efff00cbdf80 0xefcbfffe01c7ff80 0xf7e5ffff00e3ffc0

def z1242 : W := mkw 0x488354d020468620 0x2441aa6810234310 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1243 : W := mkw 0x04cf54d000068600 0x0267aa6800034300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1244 : W := mkw 0x002849ec4db00000 0x001424f626d80000 0x02f01cfee7f80001 0x01780e7f73fc0000

def z1245 : W := mkw 0x0183d6d80007a600 0x00c1eb6c0003d300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1246 : W := mkw 0x68002001264040f0 0x3400100093202078 0x1000000106000070 0x0800000083000038

def z1247 : W := mkw 0x20002001162040d0 0x100010008b102068 0x101000011e380071 0x080800008f1c0038

def z1248 : W := mkw 0x067dfbedddb01000 0x033efdf6eed80800 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1249 : W := mkw 0x688370d18742c6d0 0x3441b868c3a16368 0xaeebfcf1e7c3c780 0x5775fe78f3e1e3c0

def z1250 : W := mkw 0x200020016ed840f6 0x90001000b76c207b 0x10340001fff8007f 0x081a0000fffc003f

def z1251 : W := mkw 0x000004126adc0bb6 0x80000209356e05db 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1252 : W := mkw 0x68013041a74040f0 0x34009820d3a02078 0x12601c71e7c00070 0x09300e38f3e00038

def z1253 : W := mkw 0x175c8b2e5899390e 0x8bae45972c4c9c87 0x4114030e1838380f 0x208a01870c1c1c07

def z1254 : W := mkw 0x028354f600068f00 0x0141aa7b00034780 0xaecbfcfe0007c780 0xd765fe7f0003e3c0

def z1255 : W := mkw 0x0082449000068600 0x0041224800034300 0xac8be0800007c780 0xd645f0400003e3c0

def z1256 : W := mkw 0x007dfbedddb13000 0x003efdf6eed89800 0x4ff3fffffff83801 0x27f9fffffffc1c00

def z1257 : W := mkw 0x187dbf65fdb7706c 0x0c3edfb2fedbb836 0xdf7fff71fffff87f 0xefbfffb8fffffc3f

def z1258 : W := mkw 0x6d8b74d9a746c6f0 0x36c5ba6cd3a36378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1259 : W := mkw 0x1875bf01f997706c 0x0c3adf80fccbb836 0xdf2fff01f9c7f87e 0xef97ff80fce3fc3f

def z1260 : W := mkw 0x07cac6fe0007bf00 0x03e5637f0003df80 0xedcbe3fe0007ff80 0xf6e5f1ff0003ffc0

def z1261 : W := mkw 0xa1020412224deffa 0x508102091126f7fd 0xf00c00000007fffe 0xf80600000003ffff

def z1262 : W := mkw 0xa782409a06288f92 0x53c1204d031447c9 0x2090008e06380781 0x10480047031c03c0

def z1263 : W := mkw 0x00c354d00007b600 0x0061aa680003db00 0xeecbfcf00007ff80 0xf765fe780003ffc0

def z1264 : W := mkw 0xa102608b0628cdd2 0x50813045831466e9 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1265 : W := mkw 0x07cfdffe0007bf00 0x03e7efff0003df80 0xefdbffff1e3fff81 0xf7edffff8f1fffc0

def z1266 : W := mkw 0x000009266ad809b6 0x80000493356c04db 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1267 : W := mkw 0x07cfdffe689fbf26 0x83e7efff344fdf93 0xfffffffff83fffff 0xfffffffffc1fffff

def z1268 : W := mkw 0x012ac2ee05b1ad00 0x0095617702d8d680 0xeddbe3fe07ffff81 0xf6edf1ff03ffffc0

def z1269 : W := mkw 0xa58ae2cb1629edda 0x52c571658b14f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1270 : W := mkw 0x488354d0a34686b0 0x2441aa6851a34358 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1271 : W := mkw 0x789374d1b746c6f8 0x3c49ba68dba3637c 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1272 : W := mkw 0x02000d36224c1bb2 0x0100069b11260dd9 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1273 : W := mkw 0x0047df800007b400 0x0023efc00003da00 0xef8bff800007ff80 0xf7c5ffc00003ffc0

def z1274 : W := mkw 0x00011964c9900000 0x00008cb264c80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1275 : W := mkw 0x7ac20412224ffffe 0xbd6102091127ffff 0xf00c00000007fffe 0xf80600000003ffff

def z1276 : W := mkw 0x7854ab01ff4170fc 0x3c2a5580ffa0b87e 0x51240301ffc0387e 0x28920180ffe01c3f

def z1277 : W := mkw 0x0002c2800001a400 0x000161400000d200 0xed8be3800007ff80 0xf6c5f1c00003ffc0

def z1278 : W := mkw 0x20002001060840d2 0x1000100083042069 0x101400011e38007f 0x080a00008f1c003f

def z1279 : W := mkw 0x003dbb65d9900000 0x001eddb2ecc80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1280 : W := mkw 0x187dfbedddb3704c 0x0c3efdf6eed9b826 0xcffffffffffbf80f 0x67fffffffffdfc07

def z1281 : W := mkw 0x003ddbeccdb00000 0x001eedf666d80000 0x0ff3fffee7f80001 0x07f9ffff73fc0000

def z1282 : W := mkw 0x107dfbedddb01004 0x083efdf6eed80802 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1283 : W := mkw 0x07efdffe0527bf00 0x03f7efff0293df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1284 : W := mkw 0xa102e28b1629edda 0x508171458b14f6ed 0xf51de30e183fffff 0xfa8ef1870c1fffff

def z1285 : W := mkw 0x07cf9f3e0007bf00 0x03e7cf9f0003df80 0xef0bff0e0007ff80 0xf785ff870003ffc0

def z1286 : W := mkw 0x003cab2d58b16048 0x001e5596ac58b024 0xdd1fe30f183ff87f 0xee8ff1878c1ffc3f

def z1287 : W := mkw 0x003d1964c9900000 0x001e8cb264c80000 0x02f01cfee7f80001 0x01780e7f73fc0000

def z1288 : W := mkw 0x02448b2648993906 0x81224593244c9c83 0x4114030e1838380f 0x208a01870c1c1c07

def z1289 : W := mkw 0x58fdbf75f9d7726c 0x2c7edfbafcebb936 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z1290 : W := mkw 0x002979edcdb00000 0x0014bcf6e6d80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1291 : W := mkw 0x2002e2831609edda 0x100171418b04f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1292 : W := mkw 0x00002925cd900000 0x00001492e6c80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1293 : W := mkw 0x1cddbf41f807706c 0x0e6edfa0fc03b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1294 : W := mkw 0x02024db600049f00 0x010126db00024f80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1295 : W := mkw 0x12559f36589f3b0e 0x892acf9b2c4f9d87 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z1296 : W := mkw 0xa30240ae06b88d92 0xd1812057035c46c9 0x2090008e06380781 0x10480047031c03c0

def z1297 : W := mkw 0x07ffdffe58b7bf00 0x03ffefff2c5bdf80 0xeffbffffffffff81 0xf7fdffffffffffc0

def z1298 : W := mkw 0x0015fbc9dd200000 0x000afde4ee900000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1299 : W := mkw 0x07cfdffe4897bf04 0x83e7efff244bdf82 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1300 : W := mkw 0x0102c69a0005af00 0x0081634d0002d780 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1301 : W := mkw 0xa100200b162849da 0x508010058b1424ed 0x1014000f1e38007f 0x080a00078f1c003f

def z1302 : W := mkw 0x003869edddb00000 0x001c34f6eed80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1303 : W := mkw 0x078ac2fe0001af00 0x03c5617f0000d780 0xa4c9e0fe0003c780 0x5264f07f0001e3c0

def z1304 : W := mkw 0x07cfdffe0007bf00 0x03e7efff0003df80 0xe509e30e0007ff80 0xf284f1870003ffc0

def z1305 : W := mkw 0x000170c185000000 0x0000b860c2800000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1306 : W := mkw 0x00024490224486b0 0x0001224811224358 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1307 : W := mkw 0x013fdbeec991ad00 0x009fedf764c8d680 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z1308 : W := mkw 0x07c35df60007bf00 0x03e1aefb0003df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1309 : W := mkw 0x0102e28b1209edda 0x008171458904f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1310 : W := mkw 0xe8002001b76040f8 0x74001000dbb0207c 0x10200001e7c00070 0x08100000f3e00038

def z1311 : W := mkw 0xe102e28b1769edda 0x708171458bb4f6ed 0xfd9fe38f1fffffff 0xfecff1c78fffffff

def z1312 : W := mkw 0x003df2ed95b00000 0x001ef976cad80000 0x0ef3fcffe7f80001 0x0779fe7ff3fc0000

def z1313 : W := mkw 0x008fd6d800068600 0x0047eb6c00034300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1314 : W := mkw 0x07cfdffe68d7bf24 0x83e7efff346bdf92 0xeffbffffffffff81 0xf7fdffffffffffc0

def z1315 : W := mkw 0x0015bf01f805706c 0x000adf80fc02b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1316 : W := mkw 0xa7aa40fe07b88f92 0x53d5207f03dc47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z1317 : W := mkw 0x1855bf01fc27706c 0x0c2adf80fe13b836 0xdf3fff01fe3ff87f 0xef9fff80ff1ffc3f

def z1318 : W := mkw 0x07c79f360007bf00 0x03e3cf9b0003df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1319 : W := mkw 0x003d3965ddb00000 0x001e9cb2eed80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1320 : W := mkw 0x10d7dfd05807b60c 0x086befe82c03db06 0xefcffff01807ff8e 0xf7e7fff80c03ffc7

def z1321 : W := mkw 0x0102cf8a6805bd24 0x008167c53402de92 0xffafff8ff807fffe 0xffd7ffc7fc03ffff

def z1322 : W := mkw 0xe983f2c99523e448 0x74c1f964ca91f224 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1323 : W := mkw 0x0102e28b1421ed48 0x008171458a10f6a4 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1324 : W := mkw 0xb01020015e2840de 0x58081000af14206f 0x101400011e38007f 0x080a00008f1c003f

def z1325 : W := mkw 0x078a40fe02488f92 0x83c5207f012447c9 0x20c000fe00000780 0x1060007f000003c0

def z1326 : W := mkw 0x62820412224c9fb6 0xb141020911264fdb 0x7004000000043ffe 0xb802000000021fff

def z1327 : W := mkw 0x0142c68a0007bd00 0x00a163450003de80 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1328 : W := mkw 0x18559f00e8073024 0x0c2acf8074039812 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1329 : W := mkw 0x68bf74d1a746c6f0 0x345fba68d3a36378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1330 : W := mkw 0x0055bf01f8073024 0x002adf80fc039812 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1331 : W := mkw 0x01c7dfda0007bf00 0x00e3efed0003df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1332 : W := mkw 0xa102a2031209edda 0x508151018904f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1333 : W := mkw 0x78d53d51ff4652fc 0x3c6a9ea8ffa3297e 0x12641c71ffc0007e 0x09320e38ffe0003f

def z1334 : W := mkw 0x22020412224cdff6 0x9101020911266ffb 0xf00c00000007fffe 0xf80600000003ffff

def z1335 : W := mkw 0x68813041a74240f0 0x34409820d3a12078 0x10200001e7c00070 0x08100000f3e00038

def z1336 : W := mkw 0x06c00d366ade1bb6 0x8360069b356f0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1337 : W := mkw 0x18d75dd0e8069624 0x0c6baee874034b12 0xaeebfcf0e007c780 0xd775fe787003e3c0

def z1338 : W := mkw 0x07cfdffe009fbf02 0x83e7efff004fdf81 0xefdbfffe003fff81 0xf7edffff001fffc0

def z1339 : W := mkw 0xe88374d1a76ec6f2 0x7441ba68d3b76379 0xbefbfcf1e7ffc7f1 0xdf7dfe78f3ffe3f8

def z1340 : W := mkw 0x00002003020849d2 0x00001001810424e9 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1341 : W := mkw 0x18559f007807706c 0x0c2acf803c03b836 0xdf0fff001807f87e 0xef87ff800c03fc3f

def z1342 : W := mkw 0xa132608bdfb88d92 0x50993045efdc46c9 0x20b0008ffff80781 0x10580047fffc03c0

def z1343 : W := mkw 0x0035bb25ddb00000 0x001add92eed80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1344 : W := mkw 0x187dbf2dfdb7706c 0x0c3edf96fedbb836 0xdf3fff0ffffff87f 0xef9fff87fffffc3f

def z1345 : W := mkw 0x1dfff2c99523e448 0x0efff964ca91f224 0x8409e0000003c000 0x4204f0000001e000

def z1346 : W := mkw 0x00000d346ad412b4 0x0000069a356a095a 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1347 : W := mkw 0x18102001fa0840fe 0x0c081000fd04207f 0x10340001fe38007f 0x081a0000ff1c003f

def z1348 : W := mkw 0xa102c28a16288d92 0x508161450b1446c9 0x2190038e1e380781 0x10c801c70f1c03c0

def z1349 : W := mkw 0xa102c28a0209edda 0x508161450104f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1350 : W := mkw 0x07cfd2fe0003af00 0x03e7e97f0001d780 0xedcbe3fe0007ff80 0xf6e5f1ff0003ffc0

def z1351 : W := mkw 0x6dfffbedddb3e440 0x36fffdf6eed9f220 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1352 : W := mkw 0xa0006089162840da 0x500030448b14206d 0x1094008f1e38007f 0x084a00478f1c003f

def z1353 : W := mkw 0x00835df448968600 0x0041aefa244b4300 0xaffbffffffffc781 0xd7fdffffffffe3c0

def z1354 : W := mkw 0x4a800412224e1bb6 0xa540020911270ddb 0x7004000000043ffe 0xb802000000021fff

def z1355 : W := mkw 0x788374d1a746c6fc 0x3c41ba68d3a3637e 0xbeeffcf1e7c7c7fe 0xdf77fe78f3e3e3ff

def z1356 : W := mkw 0x78102001ffd840fe 0xbc081000ffec207f 0x10340001fff8007f 0x081a0000fffc003f

def z1357 : W := mkw 0x00ab54fc05b68600 0x0055aa7e02db4300 0xaedbfcfe07ffc781 0xd76dfe7f03ffe3c0

def z1358 : W := mkw 0xa0002d017e2c50fe 0x50001680bf16287f 0x5b361f01fe3c387f 0xad9b0f80ff1e1c3f

def z1359 : W := mkw 0xa102408206088d92 0x50812041030446c9 0x2080008006000780 0x10400040030003c0

def z1360 : W := mkw 0x0015fbaddcb00000 0x000afdd6ee580000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1361 : W := mkw 0x064c0d366adc1bb6 0x8326069b356e0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1362 : W := mkw 0x07efdffe00b7bf00 0x03f7efff005bdf80 0xefdbfffe003fff81 0xf7edffff001fffc0

def z1363 : W := mkw 0xa0002001162840da 0x500010008b14206d 0x0010000006380001 0x00080000031c0000

def z1364 : W := mkw 0xa8002001b62840fa 0x54001000db14207d 0x10340001fe38007f 0x081a0000ff1c003f

def z1365 : W := mkw 0x0055bf01d8077048 0x002adf80ec03b824 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1366 : W := mkw 0x68bd3d75fff642f0 0x345e9ebafffb2178 0x12701c71fff80071 0x09380e38fffc0038

def z1367 : W := mkw 0x68202001a7f040f0 0x34101000d3f82078 0x10300001e7f80071 0x08180000f3fc0038

def z1368 : W := mkw 0x074d9f3e00073b00 0x03a6cf9f00039d80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1369 : W := mkw 0x68002001870040d0 0x34001000c3802068 0x1000000106000070 0x0800000083000038

def z1370 : W := mkw 0x200260810600c4d0 0x1001304083006268 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1371 : W := mkw 0x1855bf01f8d7706c 0x8c2adf80fc6bb836 0xdf2fff01f9c7f87e 0xef97ff80fce3fc3f

def z1372 : W := mkw 0x02008b265899390e 0x810045932c4c9c87 0x4114030e1838380f 0x208a01870c1c1c07

def z1373 : W := mkw 0xb97ff2c99523e448 0x5cbff964ca91f224 0x8409e0000003c000 0x4204f0000001e000

def z1374 : W := mkw 0xa58a40ca06288d92 0x52c52065031446c9 0x2090008e06380781 0x10480047031c03c0

def z1375 : W := mkw 0x0782c29a0001af00 0x03c1614d0000d780 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1376 : W := mkw 0xa13ffbedddb1e448 0x509ffdf6eed8f224 0xdffffffffffff87f 0xeffffffffffffc3f

def z1377 : W := mkw 0xa0302001fff840fe 0xd0181000fffc207f 0x10340001fff8007f 0x081a0000fffc003f

def z1378 : W := mkw 0x07c2cfbe0007bf00 0x03e167df0003df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1379 : W := mkw 0x1fdfdffe8007bf00 0x0fefefff4003df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1380 : W := mkw 0x1841b601b007706c 0x0c20db00d803b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1381 : W := mkw 0x8102c28a0009ad0a 0x408161450004d685 0xed8fe38e0007ff8e 0xf6c7f1c70003ffc7

def z1382 : W := mkw 0xa78a40fe02088f92 0x53c5207f010447c9 0x20c000fe00000780 0x1060007f000003c0

def z1383 : W := mkw 0x020009364ad80b92 0x8100049b256c05c9 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1384 : W := mkw 0xa102e2cb1729edda 0x508171658b94f6ed 0xfddfe3ff1fffffff 0xfeeff1ff8fffffff

def z1385 : W := mkw 0x018354d20007af00 0x00c1aa690003d780 0xeecbfcf00007ff80 0xf765fe780003ffc0

def z1386 : W := mkw 0x07ffdffed9b7bf00 0x03ffefff6cdbdf80 0xeffbfffef9ffff81 0xf7fdffff7cffffc0

def z1387 : W := mkw 0x088374d1a506c660 0x0441ba68d2836330 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1388 : W := mkw 0xa0002001120840da 0x500010008904206d 0x100400011800007e 0x080200008c00003f

def z1389 : W := mkw 0x1fcfdffe2007bf24 0x0fe7efff1003df92 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1390 : W := mkw 0x87ffdffe58bfbf0a 0x43ffefff2c5fdf85 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z1391 : W := mkw 0x07c314120007bf00 0x03e18a090003df80 0xee0bfc000007ff80 0xf705fe000003ffc0

def z1392 : W := mkw 0x187dbf6df9b7706c 0x0c3edfb6fcdbb836 0xdf7fff7ff9fff87f 0xefbfffbffcfffc3f

def z1393 : W := mkw 0x18102001fa4040fc 0x0c081000fd20207e 0x10240001ffc0007e 0x08120000ffe0003f

def z1394 : W := mkw 0xa02860ed17b840da 0x501430768bdc206d 0x10d400ff1ff8007f 0x086a007f8ffc003f

def z1395 : W := mkw 0x00000d266a9c19b6 0x00000693354e0cdb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1396 : W := mkw 0x07cfdffe0007bf00 0x03e7efff0003df80 0xa6c9fcfe0003c780 0x5364fe7f0001e3c0

def z1397 : W := mkw 0x78102001fa4040fc 0x3c081000fd20207e 0x10240001f800007e 0x08120000fc00003f

def z1398 : W := mkw 0x1eddbf75f8d7726c 0x8f6edfbafc6bb936 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z1399 : W := mkw 0x008354d200068f00 0x0041aa6900034780 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1400 : W := mkw 0xb954ab0bfe2979fe 0x5caa5585ff14bcff 0x5134030ffe38387f 0x289a0187ff1c1c3f

def z1401 : W := mkw 0x1dfffbedddb3e448 0x0efffdf6eed9f224 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1402 : W := mkw 0x07cfdffe8107bf00 0x03e7efff4083df80 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z1403 : W := mkw 0x0014ab0158016048 0x000a5580ac00b024 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1404 : W := mkw 0x008354d005068600 0x0041aa6802834300 0xaecbfcf007c7c780 0xd765fe7803e3e3c0

def z1405 : W := mkw 0x1855bf0190077048 0x0c2adf80c803b824 0xdf0fff011807f87e 0xef87ff808c03fc3f

def z1406 : W := mkw 0x6ccf74d1a746c6f0 0x3667ba68d3a36378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1407 : W := mkw 0x0102c28a0009ad02 0x008161450004d681 0xed9fe38e183fff8f 0xf6cff1c70c1fffc7

def z1408 : W := mkw 0x187dfbedddb20000 0x0c3efdf6eed90000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1409 : W := mkw 0x1850a601f807706c 0x0c285300fc03b836 0xdd2fe301f807f87e 0xee97f180fc03fc3f

def z1410 : W := mkw 0xa00260831628cdda 0x500130418b1466ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1411 : W := mkw 0x01479f020007bd00 0x00a3cf810003de80 0xef0bff000007ff80 0xf785ff800003ffc0

def z1412 : W := mkw 0x0102cf8a0005bd00 0x008167c50002de80 0xef8bff8e0007ff80 0xf7c5ffc70003ffc0

def z1413 : W := mkw 0x0000cbac48900000 0x000065d624480000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1414 : W := mkw 0xa5fff2c99523e448 0x52fff964ca91f224 0x8409e0000003c000 0x4204f0000001e000

def z1415 : W := mkw 0xa5fffbedddb3e448 0x52fffdf6eed9f224 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1416 : W := mkw 0xe983f6dbb76feffa 0x74c1fb6ddbb7f7fd 0xf40de0000007fffe 0xfa06f0000003ffff

def z1417 : W := mkw 0x0010a201d8016048 0x00085100ec00b024 0xdd2fe301f807f87e 0xee97f180fc03fc3f

def z1418 : W := mkw 0x008f5df400068600 0x0047aefa00034300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1419 : W := mkw 0xa102408a06f88d92 0xd0812045037c46c9 0x2090008e07f80781 0x1048004703fc03c0

def z1420 : W := mkw 0x280374c1a706c4f0 0x1401ba60d3836278 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1421 : W := mkw 0x688354d0a346c6f0 0x3441aa6851a36378 0xbeebfcf0e1c7c7f0 0xdf75fe7870e3e3f8

def z1422 : W := mkw 0x08002001ead840f6 0x84001000f56c207b 0x10340001fff8007f 0x081a0000fffc003f

def z1423 : W := mkw 0xa00020015eb840de 0xd0001000af5c206f 0x101400011e38007f 0x080a00008f1c003f

def z1424 : W := mkw 0x02000d364a9c1b92 0x0100069b254e0dc9 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1425 : W := mkw 0xa12a40ae06b88d92 0x50952057035c46c9 0x2090008e06380781 0x10480047031c03c0

def z1426 : W := mkw 0xe98354daa76e8fb2 0x74c1aa6d53b747d9 0x22f01cfee7f80781 0x11780e7f73fc03c0

def z1427 : W := mkw 0xe182e2cb1729edda 0x70c171658b94f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1428 : W := mkw 0x00059b2448900000 0x0002cd9224480000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1429 : W := mkw 0x60002001074040d0 0x3000100083a02068 0x1000000107c00070 0x0800000083e00038

def z1430 : W := mkw 0x688374d1a746c6f0 0x3441ba68d3a36378 0xa6e9fcf0e7c3c780 0x5374fe7873e1e3c0

def z1431 : W := mkw 0x688264912646c6f0 0x3441324893236378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1432 : W := mkw 0xa10260830609edda 0x508130418304f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1433 : W := mkw 0xe78a40fe07688f92 0x73c5207f03b447c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z1434 : W := mkw 0x02011d3600061b00 0x01008e9b00030d80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1435 : W := mkw 0x003d59eccdb00000 0x001eacf666d80000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1436 : W := mkw 0x05cfdffc0007a600 0x02e7effe0003d300 0xafcbfffe0007c780 0xd7e5ffff0003e3c0

def z1437 : W := mkw 0x000350c000008400 0x0001a86000004200 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1438 : W := mkw 0x1810af01f805706c 0x0c085780fc02b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1439 : W := mkw 0x608240d207488f92 0x3041206903a447c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z1440 : W := mkw 0x17cfdffe0007bf0c 0x0be7efff0003df86 0xefcffffe0007ff8e 0xf7e7ffff0003ffc7

def z1441 : W := mkw 0x1855b601b0076068 0x0c2adb00d803b034 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1442 : W := mkw 0xefc20412224ffffa 0x77e102091127fffd 0xf00c00000007fffe 0xf80600000003ffff

def z1443 : W := mkw 0x00835dd068069624 0x0041aee834034b12 0xffeffff1f807fffe 0xfff7fff8fc03ffff

def z1444 : W := mkw 0x0000a20110016048 0x000051008800b024 0xdd9fe38f1e3ff87f 0xeecff1c78f1ffc3f

def z1445 : W := mkw 0x003970edddb00000 0x001cb876eed80000 0x0ef3fcfffff80001 0x0779fe7ffffc0000

def z1446 : W := mkw 0x00148b2458900000 0x000a45922c480000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1447 : W := mkw 0x9955bf09f827706c 0x4caadf84fc13b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1448 : W := mkw 0x0000200100004040 0x0000100080002020 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1449 : W := mkw 0x68b374d1b766c6f0 0x3459ba68dbb36378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1450 : W := mkw 0xa0002001162840da 0x500010008b14206d 0x591603011e3c387f 0xac8b01808f1e1c3f

def z1451 : W := mkw 0x07c354d20007bf00 0x03e1aa690003df80 0xe409e0000007ff80 0xf204f0000003ffc0

def z1452 : W := mkw 0xe88374d1a74ec6fa 0x7441ba68d3a7637d 0xbeeffcf1e7c7c7fe 0xdf77fe78f3e3e3ff

def z1453 : W := mkw 0x12540d366adc1bb6 0x892a069b356e0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1454 : W := mkw 0x68002001a74040f0 0x34001000d3a02078 0x1000000000000070 0x0800000000000038

def z1455 : W := mkw 0x00459f0200073900 0x0022cf8100039c80 0xef8bff8e0007ff80 0xf7c5ffc70003ffc0

def z1456 : W := mkw 0x87cfdffe000fbf0a 0x43e7efff0007df85 0xefcffffe0007ff8e 0xf7e7ffff0003ffc7

def z1457 : W := mkw 0x1811b601f807606c 0x0c08db00fc03b036 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1458 : W := mkw 0x000dfbedcd900000 0x0006fdf6e6c80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1459 : W := mkw 0x187dbf65f997706c 0x0c3edfb2fccbb836 0xdffffffffffff87f 0xeffffffffffffc3f

def z1460 : W := mkw 0x05cfd2ca0003ad00 0x02e7e9650001d680 0xa489e08e0003c780 0x5244f0470001e3c0

def z1461 : W := mkw 0xe8002001fff840fe 0xf4001000fffc207f 0x10340001fff8007f 0x081a0000fffc003f

def z1462 : W := mkw 0x02000412224c1bb6 0x8100020911260ddb 0x2000000000000780 0x10000000000003c0

def z1463 : W := mkw 0x4a800d366ade1bb6 0xa540069b356f0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1464 : W := mkw 0x003d79edcdb00000 0x001ebcf6e6d80000 0x0ef3fcffe7f80001 0x0779fe7ff3fc0000

def z1465 : W := mkw 0x07c7df9a0007bf00 0x03e3efcd0003df80 0xef8bff8e0007ff80 0xf7c5ffc70003ffc0

def z1466 : W := mkw 0xa0002001972840da 0x50001000cb94206d 0x10340001fff8007f 0x081a0000fffc003f

def z1467 : W := mkw 0x0031f2c9ddb00000 0x0018f964eed80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1468 : W := mkw 0x020009264a981996 0x81000493254c0ccb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1469 : W := mkw 0x07cecbfe0001bf00 0x03e765ff0000df80 0xedcbe3fe0007ff80 0xf6e5f1ff0003ffc0

def z1470 : W := mkw 0x002950ec85b00000 0x0014a87642d80000 0x02f01cfee7f80001 0x01780e7f73fc0000

def z1471 : W := mkw 0x682860eda7f040f0 0x34143076d3f82078 0x10f000ffe7f80071 0x0878007ff3fc0038

def z1472 : W := mkw 0x8100a20b122969da 0x408051058914b4ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1473 : W := mkw 0x48bffffdfdf68620 0x245ffffefefb4310 0xaffbffffffffc781 0xd7fdffffffffe3c0

def z1474 : W := mkw 0x680370c1a740c4f0 0x3401b860d3a06278 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1475 : W := mkw 0x683dfbedddb04040 0x341efdf6eed82020 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1476 : W := mkw 0x0000e28b162969da 0x000071458b14b4ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1477 : W := mkw 0xe8813451b76e42fa 0x74409a28dbb7217d 0x12741c71fff8007f 0x093a0e38fffc003f

def z1478 : W := mkw 0x07400412224d3bb6 0x83a0020911269ddb 0x7004000000043ffe 0xb802000000021fff

def z1479 : W := mkw 0x8100a20910216048 0x408051048810b024 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1480 : W := mkw 0x014fdfee0007bd00 0x00a7eff70003de80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1481 : W := mkw 0xa0002001062840d2 0x5000100083142069 0x1010000106380071 0x08080000831c0038

def z1482 : W := mkw 0x1040a2011001704c 0x082051008800b826 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1483 : W := mkw 0x003dfbedddb01004 0x001efdf6eed80802 0x4ff7fffffff8380f 0x27fbfffffffc1c07

def z1484 : W := mkw 0x1156cb8a5801bd0c 0x08ab65c52c00de86 0xed8fe38e1807ff8e 0xf6c7f1c70c03ffc7

def z1485 : W := mkw 0xa300ab2f7ef979fe 0xd1805597bf7cbcff 0x5134030ffff8387f 0x289a0187fffc1c3f

def z1486 : W := mkw 0xa13ee28b1629edda 0x509f71458b14f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1487 : W := mkw 0x408240d001408600 0x2041206800a04300 0x20c000f001c00780 0x1060007800e003c0

def z1488 : W := mkw 0x0000000202080992 0x00000001010404c9 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1489 : W := mkw 0x06c354d000069600 0x0361aa6800034b00 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1490 : W := mkw 0x000dfbed95200000 0x0006fdf6ca900000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1491 : W := mkw 0xa000a201162960da 0x500051008b14b06d 0x511403011e38387f 0x288a01808f1c1c3f

def z1492 : W := mkw 0x58fd1d74e9d61224 0x2c7e8eba74eb0912 0x02601c70e1c00000 0x01300e3870e00000

def z1493 : W := mkw 0x0028ebed5db00000 0x001475f6aed80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1494 : W := mkw 0xa13f59eecfb88d92 0x509facf767dc46c9 0x22f01cfee7f80781 0x11780e7f73fc03c0

def z1495 : W := mkw 0x185dbf65f807706c 0x0c2edfb2fc03b836 0xdf6fff71f807f87e 0xefb7ffb8fc03fc3f

def z1496 : W := mkw 0x00459f0020073024 0x0022cf8010039812 0xdf0fff000007f87e 0xef87ff800003fc3f

def z1497 : W := mkw 0x0102c28a0001ad00 0x008161450000d680 0xa489e08e0003c780 0x5244f0470001e3c0

def z1498 : W := mkw 0x078b50fe00028f00 0x03c5a87f00014780 0xa4c9e0fe0003c780 0x5264f07f0001e3c0

def z1499 : W := mkw 0x000370c185008400 0x0001b860c2804200 0xaeebfcf1e7c7c780 0xd775fe78f3e3e3c0

def z1500 : W := mkw 0x488350c081028400 0x2441a86040814200 0x8409e0000003c000 0x4204f0000001e000

def z1501 : W := mkw 0x6a820412224ecff2 0xb5410209112767f9 0xb00800000007c7f0 0xd80400000003e3f8

def z1502 : W := mkw 0xa302e69b366dfffe 0xd181734d9b36ffff 0xf40de0000007fffe 0xfa06f0000003ffff

def z1503 : W := mkw 0x0005bb0110016048 0x0002dd808800b024 0xdf0fff011807f87e 0xef87ff808c03fc3f

def z1504 : W := mkw 0x68302001b76040f0 0x34181000dbb02078 0x10200001e7c00070 0x08100000f3e00038

def z1505 : W := mkw 0x07cfdffe4807bf04 0x03e7efff2403df82 0xefcffffe1807ff8e 0xf7e7ffff0c03ffc7

def z1506 : W := mkw 0x688374d1a746c6f0 0x3441ba68d3a36378 0xffeffff1ffc7fffe 0xfff7fff8ffe3ffff

def z1507 : W := mkw 0x688374d1a546c660 0x3441ba68d2a36330 0xaeebfcf0e1c7c780 0xd775fe7870e3e3c0

def z1508 : W := mkw 0x003d79e5cd900000 0x001ebcf2e6c80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1509 : W := mkw 0x93548b2e58b9390e 0xc9aa45972c5c9c87 0x4114030e1838380f 0x208a01870c1c1c07

def z1510 : W := mkw 0x02451d3468d61224 0x81228e9a346b0912 0x02601c70e1c00000 0x01300e3870e00000

def z1511 : W := mkw 0x00000d126a4c1bb6 0x0000068935260ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1512 : W := mkw 0xbb420412224ffffe 0xdda102091127ffff 0xf00c00000007fffe 0xf80600000003ffff

def z1513 : W := mkw 0x4882041020468620 0x2441020810234310 0xa00800000007c780 0xd00400000003e3c0

def z1514 : W := mkw 0x1875bf01f8b7706c 0x0c3adf80fc5bb836 0xdf3fff01f83ff87f 0xef9fff80fc1ffc3f

def z1515 : W := mkw 0xa132e28b9729edda 0x50997145cb94f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1516 : W := mkw 0x8102c28a0029ad02 0x408161450014d681 0xed9be38e003fff81 0xf6cdf1c7001fffc0

def z1517 : W := mkw 0x6a813d75efde52f6 0xb5409ebaf7ef297b 0x12741c71fff8007f 0x093a0e38fffc003f

def z1518 : W := mkw 0xa0302001972840da 0x50181000cb94206d 0x101400011e38007f 0x080a00008f1c003f

def z1519 : W := mkw 0x077c8b2e58b93906 0x83be45972c5c9c83 0x4114030e1838380f 0x208a01870c1c1c07

def z1520 : W := mkw 0x1957df8ae807bd24 0x0cabefc57403de92 0xefabff8ee007ff80 0xf7d5ffc77003ffc0

def z1521 : W := mkw 0x0000820000016048 0x000041000000b024 0xdd0fe3000007f87e 0xee87f1800003fc3f

def z1522 : W := mkw 0x05cfdfd80007b600 0x02e7efec0003db00 0xefcbfff00007ff80 0xf7e5fff80003ffc0

def z1523 : W := mkw 0x78102001b74040f8 0x3c081000dba0207c 0x10200001e7c00070 0x08100000f3e00038

def z1524 : W := mkw 0x0102c2880001a400 0x008161440000d200 0xac8be0800007c780 0xd645f0400003e3c0

def z1525 : W := mkw 0x0302cbae4899bd06 0x818165d7244cde83 0xed9fe38e183fff8f 0xf6cff1c70c1fffc7

def z1526 : W := mkw 0x0000a60130056068 0x000053009802b034 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1527 : W := mkw 0x07cfdffc0007b600 0x03e7effe0003db00 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1528 : W := mkw 0x0045b20110036048 0x0022d9008801b024 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1529 : W := mkw 0xa020200117b840da 0x501010008bdc206d 0x101400011ff8007f 0x080a00008ffc003f

def z1530 : W := mkw 0xb8102001fef840fe 0xdc081000ff7c207f 0x10340001fff8007f 0x081a0000fffc003f

def z1531 : W := mkw 0x0383dffe0007bf00 0x01c1efff0003df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1532 : W := mkw 0x813dfbedddb12008 0x409efdf6eed89004 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1533 : W := mkw 0x220240b606d88f92 0x9101205b036c47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z1534 : W := mkw 0x07cfdbfe0003bf00 0x03e7edff0001df80 0xe5c9e3fe0003ff80 0x72e4f1ff0001ffc0

def z1535 : W := mkw 0x07cfdffe000fbf02 0x03e7efff0007df81 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z1536 : W := mkw 0xb8553d01fe2e50fe 0x5c2a9e80ff17287f 0x12341c01fe38007f 0x091a0e00ff1c003f

def z1537 : W := mkw 0x4a835df6ebde9fb6 0xa541aefb75ef4fdb 0xffffffffffffffff 0xffffffffffffffff

def z1538 : W := mkw 0x177c8b2e58b1390c 0x0bbe45972c589c86 0x4114030e1838380f 0x208a01870c1c1c07

def z1539 : W := mkw 0x4fffdffee9d7bf20 0x27ffefff74ebdf90 0xefebfffee1c7ff80 0xf7f5ffff70e3ffc0

def z1540 : W := mkw 0x1010a2015801604c 0x08085100ac00b026 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1541 : W := mkw 0xb054ab015e2970de 0x582a5580af14b86f 0x511403011e38387f 0x288a01808f1c1c3f

def z1542 : W := mkw 0x833c8b2e58b9390e 0xc19e45972c5c9c87 0x4114030e1838380f 0x208a01870c1c1c07

def z1543 : W := mkw 0x68002411a74442f0 0x34001208d3a22178 0x12601c71e7c00070 0x09300e38f3e00038

def z1544 : W := mkw 0x78302001fff040fc 0x3c181000fff8207e 0x10340001fff8007f 0x081a0000fffc003f

def z1545 : W := mkw 0xa7c20412224ffffe 0xd3e102091127ffff 0xf00c00000007fffe 0xf80600000003ffff

def z1546 : W := mkw 0x07cfdffe68dfbf26 0x83e7efff346fdf93 0xeffffffef9ffff8f 0xf7ffffff7cffffc7

def z1547 : W := mkw 0x0015b20190016048 0x000ad900c800b024 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1548 : W := mkw 0x083dfbedddb24040 0x041efdf6eed92020 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1549 : W := mkw 0x184024012007706c 0x0c2012009003b836 0xdc0fe0010007f87e 0xee07f0008003fc3f

def z1550 : W := mkw 0x1855bb25d8936048 0x0c2add92ec49b024 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1551 : W := mkw 0x1fdfdffee807bf24 0x0fefefff7403df92 0xffeffffff807fffe 0xfff7fffffc03ffff

def z1552 : W := mkw 0xa0102001de2840da 0x50081000ef14206d 0x10340001fe38007f 0x081a0000ff1c003f

def z1553 : W := mkw 0x1a55bf35f8d7726c 0x8d2adf9afc6bb936 0xdffffffffffff87f 0xeffffffffffffc3f

def z1554 : W := mkw 0x1855b601b007706c 0x0c2adb00d803b836 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1555 : W := mkw 0x608354d0274686b0 0x3041aa6813a34358 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1556 : W := mkw 0x1e5dbf25f807706c 0x0f2edf92fc03b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1557 : W := mkw 0x12400412224d3bbe 0x8920020911269ddf 0x7004000000043ffe 0xb802000000021fff

def z1558 : W := mkw 0xa13ecbae5eb88d92 0x509f65d72f5c46c9 0x2190038e1e380781 0x10c801c70f1c03c0

def z1559 : W := mkw 0x185dbf2df807706c 0x0c2edf96fc03b836 0xdf2fff0ff807f87e 0xef97ff87fc03fc3f

def z1560 : W := mkw 0x0a011d34e8d61224 0x85008e9a746b0912 0x02601c70e1c00000 0x01300e3870e00000

def z1561 : W := mkw 0x07cfdffe2007bf20 0x03e7efff1003df90 0xffebffffe007fff0 0xfff5fffff003fff8

def z1562 : W := mkw 0x20002001160040d8 0x100010008b00206c 0x100400011e00007e 0x080200008f00003f

def z1563 : W := mkw 0x68820412224ecff2 0x34410209112767f9 0xf00c00000007fffe 0xf80600000003ffff

def z1564 : W := mkw 0x1855bf01f807706c 0x0c2adf80fc03b836 0xdfeffff1ffc7f87e 0xeff7fff8ffe3fc3f

def z1565 : W := mkw 0xa1002003162969da 0x508010018b14b4ed 0x501400011e38387f 0x280a00008f1c1c3f

def z1566 : W := mkw 0xe182409a06688f92 0x70c1204d033447c9 0x2090008e06380781 0x10480047031c03c0

def z1567 : W := mkw 0x008374d1a74686b0 0x0041ba68d3a34358 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1568 : W := mkw 0x208374d12646c6f0 0x1041ba6893236378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1569 : W := mkw 0x078354d200068f00 0x03c1aa6900034780 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1570 : W := mkw 0x18513401f807706c 0x0c289a00fc03b836 0xde2ffc01f807f87e 0xef17fe00fc03fc3f

def z1571 : W := mkw 0x088354d0a0068620 0x0441aa6850034310 0xaeebfcf0e007c780 0xd775fe787003e3c0

def z1572 : W := mkw 0x02000d126a4c1bb6 0x8100068935260ddb 0x7104030018043ffe 0xb88201800c021fff

def z1573 : W := mkw 0x68002001a24040f0 0x34001000d1202078 0x10200001e0000070 0x08100000f0000038

def z1574 : W := mkw 0x06cd9f7468d73224 0x8366cfba346b9912 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z1575 : W := mkw 0x1054af017805706c 0x082a5780bc02b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1576 : W := mkw 0x003dbb65d9916048 0x001eddb2ecc8b024 0xdf6fff71f9c7f87e 0xefb7ffb8fce3fc3f

def z1577 : W := mkw 0x68302001efd040f0 0x34181000f7e82078 0x10200001e7c00070 0x08100000f3e00038

def z1578 : W := mkw 0x00008b2c58b00000 0x000045962c580000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1579 : W := mkw 0x003dbb2dd8b00000 0x001edd96ec580000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1580 : W := mkw 0x20302001dfb040d0 0x10181000efd82068 0x10300001fff80071 0x08180000fffc0038

def z1581 : W := mkw 0x078bd6fe0007af00 0x03c5eb7f0003d780 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1582 : W := mkw 0x02835df400069600 0x0141aefa00034b00 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1583 : W := mkw 0x187dbf09f827706c 0x0c3edf84fc13b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1584 : W := mkw 0x203ffbedddb0c440 0x101ffdf6eed86220 0x8ffbfffffffbc001 0x47fdfffffffde000

def z1585 : W := mkw 0x68302001fff840f6 0xb4181000fffc207b 0x10340001fff8007f 0x081a0000fffc003f

def z1586 : W := mkw 0x1a400d366ade1bb6 0x8d20069b356f0ddb 0x7bf61ffffffc3fff 0xbdfb0ffffffe1fff

def z1587 : W := mkw 0xe0002001176840da 0x700010008bb4206d 0x101400011ff8007f 0x080a00008ffc003f

def z1588 : W := mkw 0x02835df468d69624 0x8141aefa346b4b12 0xaeebfcf0e1c7c780 0xd775fe7870e3e3c0

def z1589 : W := mkw 0xa102c28a0629ad92 0x508161450314d6c9 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1590 : W := mkw 0x1fc20412224ffffe 0x8fe102091127ffff 0xf00c00000007fffe 0xf80600000003ffff

def z1591 : W := mkw 0x78002001a74040fc 0x3c001000d3a0207e 0x10240001e7c0007e 0x08120000f3e0003f

def z1592 : W := mkw 0x4ecd1d74e9d61224 0xa7668eba74eb0912 0x02601c70e1c00000 0x01300e3870e00000

def z1593 : W := mkw 0x07ffdffe58bfbf06 0x83ffefff2c5fdf83 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z1594 : W := mkw 0x0146cb8a0001bd00 0x00a365c50000de80 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1595 : W := mkw 0x07cf5df60007bf00 0x03e7aefb0003df80 0xeecbfcf00007ff80 0xf765fe780003ffc0

def z1596 : W := mkw 0x07c3d6da0007bf00 0x03e1eb6d0003df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1597 : W := mkw 0x17dfdffe7807bf2c 0x0befefff3c03df96 0xffeffffff807fffe 0xfff7fffffc03ffff

def z1598 : W := mkw 0x874c8b2e58b9390e 0xc3a645972c5c9c87 0x4114030e1838380f 0x208a01870c1c1c07

def z1599 : W := mkw 0x1054ab015801704c 0x082a5580ac00b826 0x510403011800387e 0x288201808c001c3f

def z1600 : W := mkw 0x9157df8a582fbd0e 0x48abefc52c17de87 0xef9fff8e183fff8f 0xf7cfffc70c1fffc7

def z1601 : W := mkw 0x0000e28914200000 0x000071448a100000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1602 : W := mkw 0x48bdfbedddb20000 0x245efdf6eed90000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1603 : W := mkw 0xe1aa40fe07f88f92 0x70d5207f03fc47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z1604 : W := mkw 0x008350c000028400 0x0041a86000014200 0xac8be0800007c780 0xd645f0400003e3c0

def z1605 : W := mkw 0x68802411a74642f0 0x34401208d3a32178 0x10200001e7c00070 0x08100000f3e00038

def z1606 : W := mkw 0xa102409a06688f92 0x5081204d033447c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z1607 : W := mkw 0x608354d005068600 0x3041aa6802834300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1608 : W := mkw 0x0029f2ed95b00000 0x0014f976cad80000 0x0ff3fffffff80001 0x07f9fffffffc0000

def z1609 : W := mkw 0x00c79f100007b600 0x0063cf880003db00 0xef0bff000007ff80 0xf785ff800003ffc0

def z1610 : W := mkw 0x0102c28a0001ad00 0x008161450000d680 0xfd8fe38f1807fffe 0xfec7f1c78c03ffff

def z1611 : W := mkw 0x010282020001ad00 0x008141010000d680 0xed0be3000007ff80 0xf685f1800003ffc0

def z1612 : W := mkw 0xa03020015eb840da 0x50181000af5c206d 0x101400011e38007f 0x080a00008f1c003f

def z1613 : W := mkw 0x10548b245891300c 0x082a45922c489806 0x4bf61ffffff8380f 0x25fb0ffffffc1c07

def z1614 : W := mkw 0x0102e28b1629ad92 0x008171458b14d6c9 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1615 : W := mkw 0x000c8b2c48900000 0x0006459624480000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1616 : W := mkw 0x080174d1a74642f0 0x0400ba68d3a32178 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1617 : W := mkw 0xa32a40fe07f88f92 0xd195207f03fc47c9 0x20d000fe07f80781 0x1068007f03fc03c0

def z1618 : W := mkw 0x18553d01e8065064 0x0c2a9e80f4032832 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1619 : W := mkw 0x0030092458b00000 0x001804922c580000 0x0bf21ffffff80001 0x05f90ffffffc0000

def z1620 : W := mkw 0x068b54f400068600 0x0345aa7a00034300 0xaecbfcf00007c780 0xd765fe780003e3c0

def z1621 : W := mkw 0x0000a2017801606c 0x00005100bc00b036 0xdd2fe301f807f87e 0xee97f180fc03fc3f

def z1622 : W := mkw 0x1d5dbf09f807706c 0x0eaedf84fc03b836 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1623 : W := mkw 0x2102e28b0609edd2 0x108171458304f6e9 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1624 : W := mkw 0x06fd1d74e9d61224 0x837e8eba74eb0912 0x02601c70e1c00000 0x01300e3870e00000

def z1625 : W := mkw 0xa20029275eb859de 0xd1001493af5c2cef 0x5114030f1e38387f 0x288a01878f1c1c3f

def z1626 : W := mkw 0x010240820001ad00 0x008120410000d680 0xec8be0800007ff80 0xf645f0400003ffc0

def z1627 : W := mkw 0x0103d2ca0001ad00 0x0081e9650000d680 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1628 : W := mkw 0x813fdbee58b9ad0a 0x409fedf72c5cd685 0xefdffffe183fff8f 0xf7efffff0c1fffc7

def z1629 : W := mkw 0x00459f006adf30b6 0x8022cf80356f985b 0xdf3fff01fffff87f 0xef9fff80fffffc3f

def z1630 : W := mkw 0x06cdbf7510077248 0x0366dfba8803b924 0xdf4fff711807f87e 0xefa7ffb88c03fc3f

def z1631 : W := mkw 0xe18240d207488f92 0x70c1206903a447c9 0x20c000f007c00780 0x1060007803e003c0

def z1632 : W := mkw 0x1845bf01a007706c 0x0c22df80d003b836 0xdf2fff01e007f87e 0xef97ff80f003fc3f

def z1633 : W := mkw 0x6ec374d1a746d6f0 0x3761ba68d3a36b78 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1634 : W := mkw 0xa000a20114216048 0x500051008a10b024 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1635 : W := mkw 0x0182c69a0007af00 0x00c1634d0003d780 0xed8be38e0007ff80 0xf6c5f1c70003ffc0

def z1636 : W := mkw 0x0003548000068400 0x0001aa4000034200 0xae8bfc800007c780 0xd745fe400003e3c0

def z1637 : W := mkw 0x68026491a744c6f0 0x34013248d3a26378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1638 : W := mkw 0x1ed5bf11f807726c 0x0f6adf88fc03b936 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1639 : W := mkw 0x68ab74d9a766c6f0 0x3455ba6cd3b36378 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1640 : W := mkw 0x58d5bf11f847726c 0x2c6adf88fc23b936 0xdf2fff01f807f87e 0xef97ff80fc03fc3f

def z1641 : W := mkw 0x05cfd2ca0003ad00 0x02e7e9650001d680 0xe409e0000007ff80 0xf204f0000003ffc0

def z1642 : W := mkw 0x07cfdffe489fbf06 0x83e7efff244fdf83 0xefffffffffffff8f 0xf7ffffffffffffc7

def z1643 : W := mkw 0x0800a60130076068 0x040053009803b034 0xdd0fe3011807f87e 0xee87f1808c03fc3f

def z1644 : W := mkw 0x02c7dff60007bf00 0x0163effb0003df80 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1645 : W := mkw 0x78fff2c99523e448 0x3c7ff964ca91f224 0x8409e0000003c000 0x4204f0000001e000

def z1646 : W := mkw 0xa12ae2cb1729edda 0x509571658b94f6ed 0xfd9fe38f1e3fffff 0xfecff1c78f1fffff

def z1647 : W := mkw 0x78c374d1a746d6f4 0x3c61ba68d3a36b7a 0xbeebfcf1e7c7c7f0 0xdf75fe78f3e3e3f8

def z1648 : W := mkw 0x17dfdffe1007bf08 0x0befefff0803df84 0xefcbfffe0007ff80 0xf7e5ffff0003ffc0

def z1649 : W := mkw 0x1855b201f803606c 0x0c2ad900fc01b036 0xdd2fe301f807f87e 0xee97f180fc03fc3f

def z1650 : W := mkw 0x008354d020068620 0x0041aa6810034310 0xbeebfcf1e007c7f0 0xdf75fe78f003e3f8

def z1651 : W := mkw 0x68002001874040d0 0x34001000c3a02068 0x0000000007c00000 0x0000000003e00000

def z1652 : W := mkw 0x000150c081000000 0x0000a86040800000 0x0ee3fcf0e1c00000 0x0771fe7870e00000

def z1653 : W := mkw 0x07c244920007bf00 0x03e122490003df80 0xec8be0800007ff80 0xf645f0400003ffc0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6])],[(1,[z7,z2,z8,z4,z5,z6]),(0,[z9,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z10,z4,z5,z6]),(0,[z1,z11,z12,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z13]),(0,[z1,z2,z4,z14,z15,z5,z6]),(0,[z1,z16,z2,z4,z5,z17,z6])],[(0,[z18,z1,z2,z3,z4,z5,z6]),(1,[z19,z20,z3,z4,z5,z6]),(0,[z1,z11,z2,z4,z15,z5,z6]),(0,[z1,z2,z21,z4,z15,z5,z6])],[(0,[z22,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z23,z6]),(0,[z1,z2,z3,z24,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z26,z6]),(0,[z1,z2,z27,z3,z4,z6,z28])],[(0,[z1,z29,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z30,z6]),(0,[z31,z2,z3,z4,z32,z5,z6]),(0,[z33,z1,z2,z3,z4,z5,z6]),(0,[z34,z1,z16,z2,z4,z5,z6])],[(0,[z35,z1,z2,z3,z4,z5,z6]),(1,[z1,z36,z2,z3,z4,z5]),(0,[z1,z2,z37,z3,z4,z5,z6])],[(0,[z1,z38,z2,z3,z4,z32,z6]),(0,[z1,z39,z2,z3,z4,z5,z6])],[(0,[z40,z20,z2,z3,z4,z5,z6]),(1,[z1,z2,z41,z3,z4,z6]),(0,[z1,z2,z3,z42,z4,z5,z6]),(0,[z1,z2,z43,z3,z44,z5,z6]),(0,[z1,z2,z3,z45,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z46,z5,z6]),(0,[z47,z1,z2,z3,z5,z48,z6]),(0,[z49,z1,z2,z3,z4,z5,z6]),(0,[z50,z1,z16,z2,z4,z5,z6]),(0,[z1,z51,z11,z2,z4,z5,z6])],[(0,[z52,z1,z2,z3,z4,z5,z6]),(0,[z50,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z48,z6,z53])],[(0,[z20,z2,z3,z4,z5,z6,z28]),(0,[z34,z1,z54,z2,z3,z4,z5]),(0,[z1,z2,z55,z4,z15,z5,z6]),(0,[z1,z2,z3,z56,z4,z5,z6])],[(0,[z1,z2,z3,z56,z42,z5,z6]),(1,[z1,z2,z3,z57,z5,z6])],[(0,[z58,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z55,z4,z5,z6])],[(0,[z20,z20,z2,z3,z4,z5,z6]),(0,[z1,z59,z2,z3,z4,z5,z6]),(0,[z60,z1,z2,z3,z61,z5,z6]),(0,[z62,z1,z2,z4,z15,z5,z6]),(0,[z25,z1,z3,z4,z5,z63,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z64,z6]),(0,[z65,z1,z2,z4,z15,z5,z6]),(0,[z1,z2,z3,z66,z4,z5,z6]),(0,[z1,z2,z4,z15,z5,z5,z6]),(0,[z67,z1,z2,z3,z4,z5,z6])],[],[(0,[z20,z68,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z69,z5,z6])],[(0,[z1,z70,z2,z3,z4,z5,z6]),(0,[z1,z2,z71,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z14,z6,z28]),(0,[z73,z1,z2,z3,z4,z5,z6])],[(0,[z74,z2,z3,z42,z4,z5,z6]),(0,[z1,z2,z75,z3,z4,z5,z6]),(0,[z76,z1,z2,z4,z15,z5,z6]),(0,[z77,z1,z11,z2,z4,z5,z6])],[(0,[z78,z1,z2,z3,z4,z5,z6]),(0,[z34,z1,z54,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z79,z6])],[(0,[z1,z2,z3,z4,z5,z80,z6]),(0,[z81,z2,z3,z4,z5,z6,z82])],[(0,[z1,z2,z83,z84,z4,z5,z6]),(0,[z1,z2,z3,z44,z85,z5,z6])],[(0,[z74,z2,z3,z56,z4,z5,z6]),(0,[z86,z1,z11,z2,z4,z5,z6]),(1,[z1,z2,z87,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z88]),(0,[z1,z2,z3,z4,z5,z89,z6]),(0,[z1,z90,z2,z3,z4,z5,z6])],[(0,[z18,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z3,z4,z5,z6]),(0,[z1,z2,z3,z92,z5,z48,z6]),(1,[z1,z2,z4,z93,z5,z6])],[(0,[z1,z2,z3,z4,z94,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z95,z5,z6]),(1,[z96,z2,z3,z4,z5,z6])],[(0,[z1,z2,z4,z15,z5,z48,z6])],[(0,[z20,z2,z3,z97,z4,z5,z6]),(0,[z1,z2,z98,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z72,z6]),(0,[z1,z2,z4,z5,z99,z17,z6])],[(0,[z1,z2,z3,z42,z100,z5,z6]),(0,[z1,z2,z3,z4,z5,z101,z6])],[(0,[z74,z2,z3,z4,z69,z5,z6]),(0,[z102,z1,z2,z3,z4,z5,z6]),(0,[z1,z54,z2,z4,z15,z5,z6]),(0,[z103,z1,z2,z4,z15,z5,z6])],[(0,[z1,z2,z3,z5,z48,z6,z104])]],
   [[(0,[z1,z2,z3,z105,z4,z5,z6]),(0,[z1,z2,z3,z5,z48,z6,z28])],[(1,[z74,z3,z4,z5,z63,z6]),(0,[z74,z2,z3,z4,z5,z79,z6]),(0,[z106,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z92,z44,z5,z6]),(0,[z1,z2,z107,z3,z4,z5,z6]),(0,[z108,z1,z16,z2,z4,z5,z6])],[(1,[z109,z1,z11,z2,z4,z6]),(0,[z1,z2,z110,z4,z5,z72,z6]),(0,[z111,z1,z2,z3,z4,z5,z6]),(0,[z1,z11,z2,z3,z4,z15,z6])],[(0,[z50,z1,z2,z3,z4,z5,z82]),(0,[z1,z11,z2,z4,z5,z6,z28]),(0,[z1,z2,z3,z112,z4,z5,z6]),(0,[z1,z2,z56,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z113,z5,z6])],[(0,[z1,z2,z3,z4,z5,z114,z6]),(1,[z34,z1,z54,z2,z3,z5])],[(0,[z1,z2,z92,z4,z5,z72,z6]),(0,[z1,z38,z2,z3,z56,z4,z6]),(0,[z1,z2,z3,z115,z4,z5,z6]),(1,[z34,z1,z2,z3,z5,z48])],[(0,[z2,z3,z4,z44,z116,z5,z6]),(0,[z65,z2,z3,z42,z4,z5,z6]),(1,[z1,z2,z117,z4,z5,z6]),(1,[z34,z1,z16,z2,z5,z6]),(1,[z1,z2,z4,z118,z72,z6])],[(0,[z119,z1,z2,z3,z4,z5,z6]),(0,[z120,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z4,z15,z5,z6]),(0,[z1,z2,z3,z121,z4,z5,z6]),(0,[z1,z2,z122,z3,z4,z5,z6]),(0,[z1,z2,z3,z123,z4,z5,z6])],[(0,[z1,z124,z2,z8,z4,z5,z6]),(0,[z96,z1,z2,z3,z4,z5,z6])],[(0,[z20,z2,z3,z4,z5,z72,z6]),(0,[z1,z2,z71,z83,z4,z5,z6]),(0,[z1,z2,z3,z4,z14,z5,z6])],[(0,[z125,z1,z2,z3,z4,z5,z6]),(0,[z50,z1,z54,z3,z4,z5,z6])],[(0,[z1,z2,z41,z3,z4,z5,z6]),(0,[z1,z11,z2,z27,z4,z5,z6]),(0,[z1,z2,z4,z5,z126,z72,z6])],[(0,[z74,z2,z3,z105,z4,z5,z6]),(0,[z34,z7,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z127]),(0,[z1,z2,z3,z4,z5,z128,z6]),(0,[z1,z2,z129,z3,z4,z5,z6]),(0,[z1,z130,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z56,z5,z6])],[(0,[z1,z2,z3,z4,z131,z5,z6]),(0,[z1,z2,z42,z4,z5,z72,z6]),(0,[z1,z132,z2,z3,z4,z5,z6]),(0,[z1,z2,z133,z4,z5,z79,z6])],[(0,[z47,z34,z1,z2,z3,z5,z6]),(1,[z2,z3,z4,z134,z5,z6]),(0,[z1,z16,z2,z3,z5,z48,z6]),(0,[z1,z2,z3,z4,z135,z5,z6])],[]],
   [[(0,[z20,z2,z3,z4,z5,z136,z6]),(0,[z1,z2,z3,z4,z137,z5,z6]),(0,[z1,z2,z138,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z5,z6,z139])],[(1,[z1,z2,z3,z112,z5,z6])],[(0,[z1,z140,z2,z3,z4,z5,z6]),(0,[z77,z1,z2,z3,z5,z48,z6]),(0,[z1,z2,z3,z141,z4,z5,z6]),(0,[z34,z1,z142,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z143,z5,z6])],[(0,[z20,z2,z3,z4,z5,z144,z6]),(0,[z145,z1,z2,z3,z4,z5,z6]),(0,[z34,z77,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z32,z5,z72,z6]),(0,[z67,z1,z3,z4,z5,z6,z28])],[(0,[z1,z38,z2,z3,z146,z4,z6]),(0,[z1,z2,z3,z4,z147,z5,z6]),(0,[z148,z1,z2,z3,z4,z5,z6])],[(0,[z74,z2,z3,z4,z14,z5,z6]),(0,[z20,z2,z3,z4,z44,z5,z6]),(0,[z1,z2,z149,z3,z4,z5,z6]),(0,[z150,z1,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z6,z151])],[(0,[z152,z1,z2,z3,z4,z5,z6]),(0,[z60,z1,z2,z4,z5,z72,z6]),(1,[z1,z2,z3,z4,z137,z6]),(0,[z47,z1,z2,z4,z15,z5,z6]),(0,[z1,z2,z3,z5,z79,z48,z6])],[(0,[z106,z74,z2,z3,z4,z5,z6]),(0,[z153,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z154,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z155]),(0,[z1,z2,z156,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z157,z6])],[(0,[z158,z1,z2,z3,z4,z14,z6]),(0,[z76,z1,z2,z3,z4,z5,z144]),(0,[z25,z1,z2,z3,z4,z14,z6]),(0,[z1,z159,z11,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z160,z161])],[(0,[z77,z20,z2,z3,z4,z5,z6]),(0,[z162,z1,z2,z3,z4,z5,z6]),(0,[z76,z2,z3,z4,z5,z6,z163]),(0,[z1,z2,z3,z146,z100,z5,z6])],[(0,[z74,z1,z2,z4,z5,z72,z6]),(0,[z77,z1,z2,z3,z4,z5,z163]),(0,[z1,z2,z3,z32,z5,z48,z6]),(0,[z1,z2,z164,z3,z4,z5,z6]),(0,[z2,z3,z146,z165,z4,z5,z6]),(0,[z1,z2,z166,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z167,z5,z6]),(1,[z1,z2,z3,z143,z5,z6])],[(0,[z1,z2,z3,z4,z168,z5,z6]),(0,[z1,z16,z2,z4,z85,z5,z6]),(0,[z1,z2,z3,z4,z5,z169,z6]),(0,[z1,z2,z4,z15,z5,z6,z28])],[(0,[z109,z1,z2,z3,z4,z79,z6])],[(0,[z74,z1,z20,z3,z4,z5,z6]),(0,[z170,z1,z2,z3,z5,z6,z82]),(0,[z1,z2,z4,z14,z5,z72,z6])]],
   [[(0,[z1,z2,z3,z4,z171,z5,z6]),(0,[z1,z124,z11,z2,z4,z5,z6]),(0,[z1,z11,z2,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z172,z5,z6])],[(0,[z1,z2,z173,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z6,z82]),(0,[z1,z2,z3,z5,z48,z48,z6]),(0,[z1,z2,z3,z4,z174,z5,z28])],[(0,[z1,z175,z2,z4,z5,z6,z163]),(0,[z1,z54,z2,z3,z4,z14,z5])],[(1,[z1,z2,z176,z4,z5,z6]),(0,[z1,z2,z117,z4,z85,z5,z6]),(0,[z177,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z178,z6]),(0,[z1,z2,z4,z85,z15,z5,z6]),(0,[z1,z11,z2,z4,z5,z48,z6])],[(0,[z1,z179,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z180,z5,z26,z6]),(0,[z1,z2,z4,z100,z15,z5,z6]),(0,[z1,z2,z3,z4,z181,z5,z6])],[],[(0,[z1,z11,z2,z4,z5,z136,z6]),(1,[z182,z1,z3,z4,z5,z6]),(1,[z183,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z184,z15,z5,z6])],[(0,[z185,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z186,z4,z5,z6])],[(0,[z65,z1,z2,z87,z4,z5,z6]),(0,[z1,z2,z4,z187,z5,z136,z6]),(0,[z34,z1,z2,z3,z5,z26,z6]),(0,[z1,z2,z3,z4,z188,z5,z26])],[(1,[z1,z2,z3,z189,z5,z6]),(0,[z1,z11,z2,z4,z5,z144,z6]),(0,[z62,z34,z1,z2,z3,z5,z6]),(0,[z47,z1,z2,z3,z92,z5,z6]),(0,[z1,z3,z92,z4,z85,z5,z6])],[(0,[z1,z2,z3,z4,z5,z190,z6]),(0,[z1,z16,z2,z4,z191,z5,z6])],[(0,[z152,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z192]),(0,[z60,z1,z2,z83,z4,z5,z6]),(0,[z1,z2,z193,z3,z4,z5,z6]),(0,[z1,z11,z2,z4,z44,z5,z6]),(1,[z2,z3,z4,z5,z194,z6]),(0,[z34,z1,z2,z3,z5,z17,z6])],[(0,[z65,z1,z2,z4,z5,z72,z6]),(0,[z1,z2,z3,z57,z4,z5,z6]),(0,[z1,z2,z3,z195,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z158,z1,z2,z3,z189,z5,z6]),(0,[z1,z196,z2,z3,z4,z5,z6]),(0,[z1,z2,z197,z3,z4,z5,z6])],[(0,[z1,z2,z3,z198,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z199,z6]),(0,[z47,z1,z124,z2,z3,z5,z6]),(1,[z1,z2,z3,z4,z200,z5])]],
   [[(0,[z1,z2,z3,z4,z201,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z202]),(0,[z1,z2,z3,z203,z4,z5,z6])],[(0,[z50,z25,z1,z3,z4,z5,z6]),(0,[z1,z204,z2,z3,z5,z48,z6])],[(0,[z34,z86,z1,z2,z3,z5,z6]),(0,[z158,z1,z2,z3,z4,z5,z6]),(0,[z25,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z166,z4,z5,z6])],[(0,[z205,z1,z2,z3,z4,z5,z6]),(0,[z1,z16,z2,z206,z4,z5,z6])],[(0,[z74,z34,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z207]),(0,[z1,z2,z208,z3,z4,z5,z6]),(0,[z1,z2,z209,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z210,z5,z6]),(0,[z1,z16,z2,z4,z116,z5,z6]),(0,[z1,z16,z2,z4,z174,z5,z6]),(0,[z1,z2,z211,z3,z5,z48,z6])],[(0,[z1,z11,z2,z83,z4,z5,z6]),(0,[z1,z2,z3,z212,z4,z5,z6])],[(0,[z1,z16,z2,z4,z5,z63,z6])],[(1,[z1,z2,z3,z213,z5,z6]),(0,[z1,z12,z2,z3,z5,z48,z6]),(0,[z214,z1,z2,z3,z4,z5,z6])],[(0,[z20,z2,z3,z4,z5,z6,z163]),(0,[z1,z68,z2,z110,z4,z5,z6]),(0,[z1,z16,z12,z2,z4,z5,z6]),(0,[z1,z38,z2,z27,z3,z4,z6]),(0,[z1,z2,z3,z4,z100,z5,z6])],[(0,[z7,z1,z2,z8,z4,z5,z6]),(1,[z1,z2,z215,z3,z4,z5]),(0,[z1,z2,z3,z216,z4,z5,z6]),(0,[z1,z16,z2,z4,z15,z5,z6]),(0,[z1,z2,z4,z15,z5,z72,z6])],[(0,[z74,z2,z3,z198,z4,z5,z6]),(0,[z20,z2,z27,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z217,z6]),(0,[z1,z38,z2,z4,z15,z5,z6]),(0,[z1,z54,z2,z4,z5,z72,z6]),(1,[z1,z2,z4,z218,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z219])],[(0,[z1,z2,z3,z4,z5,z6,z220]),(1,[z1,z11,z38,z2,z4,z6]),(1,[z1,z124,z2,z69,z5,z6])],[(0,[z1,z71,z3,z84,z4,z5,z6]),(0,[z1,z3,z4,z32,z5,z26,z6]),(0,[z221,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z218,z15,z5,z6])],[(0,[z109,z1,z11,z2,z3,z4,z6]),(0,[z77,z2,z3,z4,z5,z144,z6]),(0,[z1,z2,z4,z5,z72,z63,z6]),(0,[z1,z124,z2,z3,z5,z48,z6])],[(1,[z1,z2,z222,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z194,z6]),(0,[z1,z2,z4,z93,z5,z26,z6]),(0,[z1,z2,z3,z4,z5,z6,z223]),(0,[z1,z2,z3,z4,z5,z224,z6]),(0,[z1,z2,z3,z225,z4,z5,z6])]],
   [[(0,[z77,z2,z3,z4,z44,z5,z6]),(0,[z1,z2,z3,z4,z5,z226,z6]),(0,[z227,z2,z3,z4,z5,z63,z6]),(0,[z1,z228,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z229])],[(0,[z1,z2,z4,z15,z5,z136,z6]),(0,[z1,z2,z222,z4,z85,z5,z6])],[(0,[z1,z2,z3,z4,z5,z230,z6]),(0,[z1,z2,z3,z15,z5,z48,z6]),(0,[z1,z2,z3,z231,z5,z48,z6])],[(0,[z86,z65,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z232,z4,z85,z6])],[(1,[z74,z2,z3,z4,z5,z6]),(0,[z233,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z72,z6]),(0,[z86,z2,z3,z4,z44,z5,z6]),(0,[z1,z2,z4,z15,z5,z144,z6]),(0,[z1,z2,z3,z56,z4,z100,z6])],[(0,[z74,z2,z3,z4,z100,z5,z6]),(0,[z1,z2,z234,z3,z4,z5,z6]),(0,[z2,z3,z4,z32,z5,z235,z6]),(0,[z1,z2,z236,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z237,z5,z6]),(1,[z1,z2,z3,z5,z6,z219])],[(0,[z1,z2,z3,z4,z5,z238,z6]),(0,[z1,z2,z43,z3,z110,z5,z6]),(0,[z1,z2,z3,z21,z4,z5,z6])],[(0,[z1,z2,z3,z4,z137,z6,z163]),(0,[z1,z2,z239,z3,z4,z5,z6]),(0,[z1,z2,z3,z240,z4,z5,z6]),(0,[z1,z2,z241,z3,z4,z5,z6]),(0,[z1,z2,z242,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z5,z6,z243])],[(0,[z25,z74,z2,z3,z4,z5,z6]),(0,[z20,z2,z3,z4,z5,z6,z161]),(0,[z1,z2,z3,z146,z4,z5,z6])],[(1,[z1,z2,z3,z5,z6,z223]),(0,[z1,z2,z43,z3,z69,z5,z6]),(0,[z1,z2,z43,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z72,z6,z244])],[(0,[z20,z2,z3,z4,z14,z5,z6]),(0,[z245,z2,z3,z84,z4,z5,z6]),(0,[z1,z2,z3,z4,z246,z6,z82])],[(0,[z1,z2,z3,z4,z187,z5,z6]),(0,[z1,z2,z3,z4,z230,z6,z82]),(0,[z1,z247,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z248,z4,z5,z6]),(0,[z1,z2,z249,z3,z4,z5,z6]),(0,[z1,z2,z3,z250,z4,z5,z6]),(0,[z1,z2,z146,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z244]),(1,[z1,z2,z3,z56,z17,z6]),(1,[z1,z2,z3,z97,z5,z48])],[(0,[z74,z1,z3,z4,z5,z63,z6]),(0,[z19,z1,z11,z2,z4,z5,z6]),(0,[z1,z2,z4,z44,z5,z72,z6]),(0,[z1,z2,z3,z5,z48,z6,z163]),(0,[z47,z1,z2,z43,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z251,z6])],[(1,[z74,z2,z3,z213,z5,z6])],[(0,[z19,z1,z252,z3,z4,z5,z6]),(0,[z1,z2,z3,z253,z4,z5,z6]),(0,[z1,z2,z3,z4,z32,z5,z6])]],
   [[(0,[z1,z2,z3,z254,z4,z5,z6]),(0,[z1,z11,z2,z4,z5,z6,z163]),(1,[z1,z2,z156,z4,z5,z6]),(0,[z255,z34,z1,z2,z3,z5,z6])],[(1,[z1,z2,z4,z256,z5,z6])],[(0,[z7,z1,z11,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z257,z6]),(1,[z1,z2,z3,z180,z5,z6]),(0,[z1,z3,z4,z32,z5,z63,z6]),(0,[z1,z2,z3,z4,z258,z5,z6]),(0,[z1,z11,z2,z3,z4,z5,z6])],[(0,[z47,z1,z2,z4,z5,z72,z6]),(0,[z259,z34,z1,z2,z3,z5,z6])],[(0,[z74,z2,z3,z146,z4,z5,z6]),(0,[z1,z2,z260,z3,z4,z5,z6]),(0,[z1,z261,z2,z3,z4,z5,z6]),(1,[z1,z11,z2,z5,z48,z6]),(0,[z1,z2,z3,z5,z6,z262,z28])],[(0,[z1,z2,z3,z44,z5,z48,z6]),(0,[z1,z2,z3,z4,z5,z263,z6])],[(0,[z2,z83,z3,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z264]),(0,[z1,z11,z2,z97,z4,z5,z6]),(0,[z1,z2,z3,z5,z126,z48,z6]),(0,[z265,z1,z2,z3,z5,z48,z6])],[(0,[z2,z3,z42,z4,z44,z5,z6]),(0,[z1,z2,z266,z3,z4,z5,z6]),(1,[z1,z12,z3,z92,z5,z6]),(1,[z1,z2,z43,z110,z5,z6])],[(0,[z1,z2,z3,z4,z267,z5,z6]),(0,[z268,z2,z3,z4,z85,z5,z6])],[(0,[z269,z1,z2,z3,z4,z5,z6]),(0,[z86,z1,z2,z3,z5,z48,z6]),(1,[z1,z2,z10,z4,z5,z6]),(0,[z270,z1,z2,z3,z4,z5,z6]),(0,[z271,z1,z11,z2,z4,z5,z6]),(0,[z272,z34,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z273,z5,z6]),(0,[z109,z1,z2,z3,z4,z116,z6]),(1,[z1,z2,z249,z3,z4,z6]),(0,[z34,z1,z12,z2,z3,z5,z6]),(0,[z274,z1,z11,z2,z4,z5,z6]),(0,[z1,z16,z2,z4,z5,z6,z28])],[(0,[z74,z2,z3,z4,z32,z5,z6])],[(0,[z1,z2,z252,z4,z5,z72,z6]),(0,[z34,z1,z2,z3,z8,z5,z6]),(0,[z1,z38,z2,z3,z4,z26,z6]),(0,[z162,z1,z16,z2,z4,z5,z6]),(0,[z1,z2,z242,z3,z112,z5,z6]),(0,[z1,z2,z3,z5,z48,z6,z161])],[(0,[z1,z2,z275,z3,z4,z5,z6]),(0,[z158,z1,z2,z10,z4,z5,z6]),(0,[z1,z70,z2,z3,z84,z4,z6]),(0,[z1,z2,z3,z4,z5,z276,z6]),(0,[z1,z2,z277,z3,z4,z5,z6]),(0,[z31,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z146,z4,z100,z6])],[(0,[z74,z11,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z146,z5,z6]),(0,[z1,z278,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z279,z4,z5,z6]),(0,[z1,z11,z2,z4,z5,z6,z161]),(0,[z1,z2,z3,z5,z48,z6,z280]),(0,[z1,z2,z3,z5,z48,z6,z281])]],
   [[(0,[z282,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z283,z4,z5,z6]),(0,[z1,z2,z71,z4,z69,z5,z6])],[(0,[z86,z20,z2,z3,z4,z5,z6]),(0,[z86,z1,z2,z3,z44,z5,z6]),(0,[z1,z2,z284,z3,z4,z5,z6]),(0,[z1,z2,z4,z85,z5,z72,z6]),(0,[z1,z285,z2,z3,z4,z5,z6]),(0,[z1,z2,z286,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z287]),(0,[z1,z2,z3,z4,z174,z5,z79])],[(0,[z1,z16,z2,z27,z4,z5,z6]),(0,[z1,z2,z4,z100,z5,z72,z6])],[(0,[z74,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z288,z4,z5,z6]),(0,[z1,z2,z3,z4,z189,z5,z6]),(0,[z1,z289,z2,z3,z4,z5,z6])],[(0,[z1,z2,z83,z3,z5,z48,z6]),(0,[z1,z12,z2,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z134,z5,z6]),(0,[z34,z1,z11,z2,z4,z5,z6])],[(0,[z290,z1,z2,z3,z4,z5,z6]),(0,[z1,z12,z3,z92,z4,z5,z6]),(0,[z1,z11,z2,z4,z5,z6,z291])],[(0,[z1,z2,z3,z4,z292,z5,z6]),(0,[z1,z11,z285,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z224,z72,z6])],[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z175,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z293]),(0,[z34,z1,z2,z3,z85,z5,z6]),(0,[z1,z2,z3,z4,z5,z294,z6])],[(0,[z109,z1,z11,z2,z4,z5,z6]),(0,[z1,z2,z71,z3,z4,z5,z6]),(0,[z1,z2,z84,z4,z69,z5,z6]),(0,[z1,z2,z3,z295,z4,z5,z6]),(0,[z1,z2,z3,z4,z296,z5,z6])],[(1,[z25,z1,z3,z4,z26,z6]),(0,[z1,z2,z297,z4,z5,z26,z6])],[(0,[z1,z298,z2,z3,z4,z5,z6]),(0,[z1,z299,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z15,z5,z6,z163]),(0,[z1,z124,z2,z4,z15,z5,z6]),(0,[z1,z2,z4,z15,z5,z89,z6]),(0,[z1,z2,z3,z100,z5,z48,z6]),(0,[z1,z2,z3,z14,z5,z48,z6]),(0,[z1,z300,z2,z4,z5,z6,z28])],[(0,[z19,z1,z2,z3,z5,z48,z6]),(0,[z47,z1,z3,z4,z85,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z301]),(0,[z302,z1,z2,z4,z5,z72,z6])],[(0,[z20,z2,z3,z42,z4,z5,z6]),(0,[z1,z2,z3,z4,z303,z5,z6])],[(0,[z1,z2,z3,z4,z5,z304,z6]),(0,[z1,z54,z3,z4,z5,z63,z6]),(0,[z1,z2,z4,z5,z6,z229,z28])],[(0,[z1,z2,z3,z305,z4,z5,z6]),(0,[z62,z1,z68,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z306,z6]),(0,[z1,z54,z2,z242,z3,z4,z5]),(0,[z1,z2,z3,z5,z224,z48,z6])],[(0,[z1,z2,z3,z4,z5,z6,z307]),(0,[z62,z1,z2,z4,z5,z72,z6]),(0,[z1,z308,z2,z3,z4,z5,z6]),(0,[z50,z1,z3,z4,z32,z5,z6]),(0,[z1,z54,z2,z3,z57,z5,z6]),(0,[z1,z2,z110,z4,z69,z5,z6]),(0,[z1,z2,z3,z4,z309,z5,z6]),(1,[z1,z2,z4,z5,z89,z6]),(0,[z1,z2,z3,z4,z5,z99,z6])]],
   [[(0,[z20,z2,z3,z56,z4,z5,z6]),(0,[z7,z1,z2,z3,z5,z48,z6]),(0,[z1,z2,z3,z4,z310,z5,z6]),(1,[z1,z16,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z213,z5,z6]),(0,[z1,z2,z3,z4,z311,z5,z6]),(0,[z312,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z313,z3,z4,z5,z6]),(0,[z25,z1,z38,z3,z4,z5,z6]),(0,[z314,z1,z2,z3,z4,z5,z6])],[(0,[z74,z19,z2,z3,z4,z5,z6]),(0,[z19,z20,z2,z3,z4,z5,z6]),(0,[z315,z1,z2,z4,z15,z5,z6]),(1,[z1,z2,z133,z4,z5,z6])],[(0,[z74,z2,z71,z3,z4,z5,z6]),(0,[z158,z1,z16,z2,z4,z5,z6]),(0,[z76,z1,z2,z4,z5,z72,z6]),(0,[z1,z316,z2,z3,z4,z5,z6]),(0,[z25,z1,z16,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z317])],[(0,[z1,z2,z3,z56,z5,z17,z6])],[(0,[z318,z1,z2,z3,z4,z5,z6]),(0,[z20,z2,z3,z4,z69,z5,z6]),(1,[z1,z2,z297,z4,z5,z6]),(0,[z34,z142,z2,z3,z4,z5,z6])],[(0,[z1,z54,z2,z3,z97,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z319]),(0,[z1,z16,z2,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z320,z5,z6]),(0,[z271,z1,z2,z3,z5,z48,z6])],[(0,[z7,z20,z2,z3,z4,z5,z6]),(0,[z321,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z44,z5,z6,z163]),(0,[z1,z12,z2,z3,z92,z5,z6]),(0,[z1,z38,z2,z4,z5,z72,z6])],[(0,[z20,z2,z3,z4,z5,z79,z6]),(0,[z322,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z15,z5,z6,z161]),(0,[z1,z2,z242,z3,z4,z5,z6])],[(1,[z74,z34,z2,z3,z5,z6]),(1,[z20,z2,z3,z5,z48,z6]),(0,[z1,z2,z3,z323,z4,z5,z6]),(0,[z47,z1,z2,z176,z4,z5,z6]),(0,[z1,z2,z4,z218,z5,z72,z6])],[(0,[z290,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z324]),(0,[z1,z2,z43,z3,z4,z5,z6]),(0,[z1,z16,z2,z4,z5,z48,z6]),(0,[z1,z2,z4,z5,z72,z325,z6]),(0,[z1,z326,z2,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z327,z5,z6])],[(0,[z1,z2,z43,z3,z42,z5,z6]),(0,[z1,z328,z2,z3,z4,z5,z6]),(1,[z1,z2,z115,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z329])],[(0,[z74,z2,z3,z4,z213,z5,z6])],[(0,[z1,z16,z2,z4,z5,z136,z6]),(1,[z1,z2,z121,z4,z5,z6]),(0,[z1,z2,z4,z5,z72,z72,z6])],[(0,[z74,z158,z2,z3,z4,z5,z6]),(0,[z271,z20,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z116,z5,z6]),(1,[z1,z11,z2,z4,z126,z6]),(0,[z1,z11,z2,z3,z4,z6,z28]),(0,[z1,z2,z3,z330,z4,z5,z6]),(0,[z34,z1,z2,z3,z174,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z331,z6]),(1,[z1,z2,z332,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z333,z6]),(0,[z1,z2,z3,z4,z5,z334,z6])],[(0,[z1,z2,z3,z4,z5,z335,z6]),(0,[z77,z1,z2,z4,z15,z5,z6]),(0,[z1,z2,z336,z3,z4,z5,z6]),(0,[z1,z16,z2,z4,z5,z144,z6]),(0,[z337,z1,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z63,z6])],[(0,[z1,z2,z3,z110,z4,z5,z6]),(0,[z1,z2,z3,z4,z338,z5,z6]),(0,[z1,z2,z4,z5,z72,z48,z6])],[(0,[z1,z16,z2,z4,z44,z5,z6]),(0,[z1,z11,z2,z42,z4,z5,z6]),(0,[z1,z2,z3,z339,z4,z5,z6]),(0,[z158,z1,z2,z3,z4,z136,z6]),(0,[z1,z2,z71,z43,z4,z5,z6]),(0,[z34,z1,z2,z27,z3,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z15,z5,z6]),(1,[z34,z142,z2,z3,z5,z6])],[(0,[z74,z2,z242,z3,z4,z5,z6]),(0,[z1,z2,z340,z3,z4,z5,z6]),(0,[z86,z1,z2,z4,z15,z5,z6])],[(1,[z74,z16,z2,z4,z5,z6]),(0,[z341,z20,z2,z3,z4,z5,z6]),(1,[z1,z2,z241,z4,z5,z6]),(0,[z1,z2,z3,z5,z72,z48,z6])],[(0,[z74,z2,z43,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z342,z6]),(0,[z1,z11,z2,z56,z4,z5,z6])],[(1,[z86,z2,z3,z44,z5,z6]),(0,[z1,z2,z4,z5,z72,z144,z6]),(0,[z343,z1,z11,z2,z4,z5,z6]),(1,[z1,z16,z2,z4,z5,z72]),(0,[z1,z2,z4,z5,z344,z72,z6])],[(0,[z20,z2,z3,z146,z4,z5,z6]),(0,[z345,z1,z2,z3,z4,z5,z6]),(0,[z1,z124,z2,z3,z44,z5,z6]),(0,[z1,z346,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z347,z4,z5,z6]),(0,[z1,z2,z146,z4,z5,z72,z6])],[(0,[z34,z20,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z2,z4,z5,z226,z6,z163])],[(0,[z60,z1,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z348])],[(0,[z1,z2,z3,z4,z5,z349,z6]),(1,[z25,z1,z11,z2,z4,z6]),(1,[z1,z2,z3,z338,z5,z6])],[(0,[z1,z20,z2,z3,z5,z48,z6]),(0,[z1,z16,z2,z83,z4,z5,z6]),(0,[z1,z11,z2,z4,z69,z5,z6]),(0,[z1,z2,z3,z350,z4,z5,z6]),(0,[z1,z351,z2,z3,z4,z5,z6])],[(0,[z74,z2,z3,z110,z4,z5,z6]),(0,[z1,z2,z252,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z352,z5,z6]),(0,[z109,z20,z2,z3,z4,z5,z6]),(1,[z245,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z231,z5,z6])],[(0,[z353,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z74,z2,z3,z4,z354,z5,z6]),(0,[z74,z1,z2,z3,z4,z5,z6]),(0,[z20,z2,z3,z4,z32,z5,z6]),(0,[z1,z355,z2,z3,z4,z5,z6]),(0,[z1,z2,z83,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z356,z6]),(0,[z1,z2,z357,z3,z4,z5,z6]),(0,[z1,z11,z2,z4,z5,z79,z6])],[(0,[z1,z358,z2,z3,z4,z5,z6]),(0,[z1,z2,z242,z3,z4,z5,z72])],[(0,[z1,z2,z3,z4,z5,z359,z6])],[(0,[z1,z2,z3,z4,z5,z360,z6]),(0,[z1,z2,z4,z174,z361,z5,z6])],[(0,[z74,z2,z3,z4,z5,z126,z6]),(0,[z34,z65,z1,z2,z3,z5,z6]),(0,[z1,z11,z16,z2,z4,z5,z6])],[(0,[z1,z362,z2,z3,z84,z5,z6])],[(0,[z1,z2,z3,z363,z4,z5,z6]),(1,[z1,z2,z3,z232,z4,z6]),(0,[z1,z2,z3,z4,z364,z5,z6])],[(0,[z19,z1,z2,z4,z15,z5,z6]),(1,[z11,z20,z2,z4,z5,z6]),(0,[z182,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z365,z6]),(0,[z1,z362,z2,z3,z4,z5,z6]),(0,[z1,z11,z2,z71,z4,z5,z6]),(0,[z1,z2,z3,z366,z4,z5,z6]),(0,[z367,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z368,z3,z4,z5,z6])],[(0,[z369,z1,z11,z2,z4,z5,z6])],[(0,[z1,z2,z370,z4,z174,z5,z6])],[(0,[z74,z1,z2,z3,z213,z5,z6]),(0,[z74,z2,z252,z3,z4,z5,z6]),(0,[z74,z109,z2,z3,z4,z5,z6]),(0,[z47,z1,z2,z3,z100,z5,z6]),(0,[z1,z2,z3,z4,z5,z371,z6]),(0,[z34,z1,z2,z3,z4,z5,z161])],[(0,[z1,z2,z3,z4,z372,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z373]),(0,[z1,z2,z3,z4,z5,z6,z374])],[(0,[z7,z1,z2,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z375,z5,z6]),(0,[z1,z3,z4,z5,z6,z287,z28])],[(0,[z1,z376,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z144,z48,z6]),(0,[z302,z1,z2,z3,z4,z5,z6]),(1,[z1,z11,z2,z4,z174,z6]),(0,[z1,z16,z377,z2,z4,z5,z6])],[(0,[z378,z1,z2,z3,z4,z5,z6]),(0,[z50,z1,z2,z3,z4,z174,z5]),(0,[z1,z2,z3,z4,z5,z6,z348])],[]],
   [[(0,[z2,z379,z3,z84,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z380,z6]),(0,[z1,z2,z3,z4,z246,z5,z6]),(1,[z1,z2,z3,z364,z5,z6]),(0,[z1,z381,z2,z3,z4,z5,z6])],[(0,[z62,z1,z2,z3,z4,z5,z6]),(0,[z1,z12,z2,z4,z5,z72,z6]),(0,[z382,z34,z1,z2,z3,z5,z6])],[(0,[z65,z1,z2,z3,z4,z5,z6]),(0,[z282,z1,z16,z2,z4,z5,z6])],[(0,[z1,z2,z3,z8,z4,z5,z6]),(0,[z65,z1,z2,z3,z42,z5,z6]),(0,[z271,z1,z2,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z383,z6])],[(0,[z1,z2,z3,z384,z4,z5,z6]),(0,[z1,z2,z3,z4,z385,z5,z6]),(0,[z1,z11,z2,z4,z14,z5,z6]),(0,[z1,z2,z4,z5,z72,z6,z28]),(0,[z34,z1,z2,z3,z5,z6,z28])],[(0,[z1,z2,z3,z4,z5,z386,z6]),(0,[z387,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z198,z4,z5,z6]),(1,[z20,z2,z4,z15,z5,z6]),(0,[z76,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z375,z5,z6]),(0,[z77,z1,z2,z3,z4,z5,z144])],[(0,[z1,z16,z2,z4,z5,z6,z163]),(1,[z1,z2,z3,z195,z5,z6])],[(0,[z1,z2,z3,z4,z388,z5,z6])],[(0,[z20,z2,z71,z3,z4,z5,z6]),(0,[z158,z1,z2,z3,z4,z79,z6]),(0,[z1,z68,z2,z84,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z389,z6]),(0,[z1,z2,z3,z4,z200,z5,z6]),(0,[z25,z1,z2,z3,z4,z79,z6])],[(1,[z343,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z15,z5,z79,z6])],[(0,[z1,z2,z4,z116,z5,z72,z6]),(1,[z1,z2,z3,z390,z5,z6]),(0,[z1,z2,z3,z391,z4,z5,z6])],[(0,[z1,z2,z392,z3,z4,z5,z6]),(0,[z1,z2,z3,z85,z5,z48,z6]),(0,[z1,z2,z3,z4,z393,z5,z6]),(0,[z50,z1,z11,z2,z4,z5,z6]),(0,[z1,z2,z166,z146,z4,z5,z6])],[(0,[z394,z1,z2,z3,z4,z5,z6]),(0,[z1,z16,z2,z97,z4,z5,z6]),(1,[z1,z2,z212,z4,z5,z6])],[(0,[z1,z395,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z83,z3,z5,z6]),(0,[z1,z2,z4,z5,z72,z6,z163])],[(0,[z74,z2,z3,z8,z4,z5,z6]),(0,[z109,z2,z3,z4,z5,z136,z6]),(0,[z1,z2,z3,z84,z4,z5,z6]),(0,[z1,z2,z117,z3,z4,z5,z6])]],
   [[(0,[z20,z2,z3,z4,z5,z6,z192]),(0,[z103,z1,z2,z3,z4,z5,z6]),(0,[z1,z54,z2,z3,z4,z5,z6]),(0,[z1,z11,z2,z43,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z344,z6]),(0,[z34,z396,z1,z2,z3,z5,z6])],[(0,[z1,z308,z16,z2,z4,z5,z6])],[(0,[z109,z2,z3,z4,z5,z144,z6]),(1,[z77,z2,z3,z4,z5,z144]),(0,[z1,z2,z3,z97,z4,z5,z161])],[(0,[z109,z65,z2,z3,z4,z5,z6]),(0,[z34,z76,z1,z2,z3,z5,z6]),(0,[z1,z2,z397,z3,z4,z5,z6]),(0,[z1,z2,z3,z398,z4,z5,z6])],[(0,[z109,z2,z3,z4,z44,z5,z6]),(0,[z1,z2,z4,z5,z26,z72,z6])],[(0,[z1,z2,z3,z399,z4,z5,z6]),(0,[z1,z400,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z401,z5,z6])],[(0,[z74,z38,z2,z3,z4,z5,z6]),(0,[z1,z2,z249,z3,z84,z4,z6]),(0,[z1,z16,z2,z4,z5,z6,z161]),(0,[z1,z2,z3,z4,z5,z6,z402])],[(0,[z62,z74,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z226,z6]),(0,[z403,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z229]),(1,[z1,z2,z3,z4,z174,z79])],[(0,[z2,z71,z404,z3,z4,z5,z6]),(0,[z1,z405,z2,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z5,z6,z406])],[(0,[z1,z2,z3,z4,z407,z5,z6]),(1,[z1,z2,z15,z5,z48,z6]),(0,[z1,z300,z2,z3,z4,z5,z6])],[(0,[z34,z60,z1,z2,z3,z5,z6]),(0,[z1,z408,z2,z3,z4,z5,z6]),(0,[z1,z409,z2,z3,z4,z5,z6])],[(0,[z74,z2,z3,z84,z4,z5,z6]),(0,[z20,z2,z3,z323,z4,z5,z6]),(0,[z410,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z411,z4,z5,z6]),(0,[z1,z54,z2,z115,z4,z5,z6]),(0,[z1,z2,z412,z3,z4,z5,z6])],[(1,[z74,z2,z198,z4,z5,z6]),(0,[z74,z54,z2,z3,z4,z5,z6]),(1,[z34,z396,z2,z3,z5,z6])],[(0,[z20,z2,z3,z4,z100,z5,z6]),(0,[z1,z124,z2,z83,z4,z5,z6]),(0,[z1,z2,z4,z5,z72,z6,z161])],[(0,[z1,z2,z3,z4,z5,z6,z413]),(0,[z77,z1,z2,z4,z5,z72,z6]),(1,[z268,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z414,z5,z6])],[(0,[z1,z2,z3,z415,z4,z5,z6]),(0,[z1,z2,z3,z416,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z417,z6]),(1,[z1,z16,z2,z4,z5,z151])]],
   [[(1,[z1,z2,z418,z4,z5,z6]),(1,[z1,z2,z4,z72,z6,z244])],[(0,[z1,z2,z4,z15,z32,z5,z6]),(0,[z2,z3,z4,z5,z6,z13,z82]),(0,[z1,z2,z3,z419,z4,z5,z6]),(0,[z1,z16,z2,z3,z4,z5,z72]),(0,[z34,z1,z2,z3,z5,z72,z6])],[(0,[z86,z1,z2,z4,z5,z72,z6]),(1,[z1,z2,z4,z187,z5,z6]),(0,[z1,z420,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z63,z6,z421])],[(0,[z7,z60,z2,z3,z4,z5,z6]),(0,[z422,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z423,z6]),(0,[z182,z1,z3,z4,z5,z6,z163]),(0,[z34,z1,z2,z3,z5,z424,z6]),(1,[z1,z2,z4,z5,z251,z6])],[(0,[z74,z1,z2,z198,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z425]),(0,[z34,z1,z2,z3,z5,z48,z6])],[(1,[z2,z3,z165,z4,z5,z6])],[(0,[z1,z2,z3,z4,z354,z5,z6]),(0,[z255,z1,z2,z3,z4,z5,z6]),(1,[z76,z2,z3,z4,z5,z163]),(0,[z1,z2,z418,z3,z4,z5,z6]),(0,[z1,z2,z4,z15,z5,z263,z6])],[(0,[z34,z1,z2,z3,z5,z136,z6]),(0,[z47,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z242,z3,z4,z5,z151]),(0,[z1,z2,z4,z5,z23,z72,z6])],[(0,[z1,z11,z2,z252,z4,z5,z6]),(0,[z109,z1,z2,z3,z5,z48,z6]),(0,[z1,z2,z4,z174,z15,z5,z6]),(0,[z1,z16,z2,z4,z426,z5,z6]),(0,[z1,z427,z2,z3,z4,z5,z6])],[(0,[z259,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z428,z6]),(0,[z429,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z430,z5,z6]),(0,[z1,z431,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z144,z6]),(0,[z1,z2,z432,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z126,z6]),(0,[z34,z396,z2,z3,z4,z5,z6])],[(1,[z109,z2,z3,z4,z136,z6]),(0,[z433,z1,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z434,z5,z6])],[(0,[z60,z1,z16,z2,z4,z5,z6]),(0,[z1,z2,z83,z4,z5,z72,z6]),(0,[z34,z1,z2,z3,z44,z5,z6])],[(1,[z1,z326,z2,z4,z5,z6])],[(0,[z1,z2,z215,z3,z84,z4,z5]),(0,[z1,z2,z3,z4,z5,z435,z6]),(0,[z396,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z436]),(0,[z1,z2,z3,z437,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z438]),(0,[z272,z1,z2,z3,z4,z5,z6])],[],[(0,[z74,z1,z16,z2,z4,z5,z6]),(0,[z50,z20,z2,z3,z4,z5,z6])],[(0,[z1,z68,z2,z3,z5,z48,z6]),(0,[z2,z3,z4,z434,z85,z5,z6]),(0,[z1,z2,z3,z4,z439,z5,z6])],[(0,[z19,z1,z2,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z5,z6,z440]),(0,[z1,z38,z2,z3,z4,z14,z6]),(0,[z1,z11,z2,z4,z100,z5,z6])],[],[(0,[z1,z2,z3,z4,z5,z6,z441]),(0,[z1,z2,z3,z4,z5,z442,z6]),(0,[z1,z2,z443,z97,z4,z5,z6]),(0,[z1,z2,z4,z5,z79,z251,z6])],[(0,[z444,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z92,z4,z5,z6]),(0,[z1,z2,z242,z3,z338,z5,z6])],[(0,[z19,z1,z20,z3,z4,z5,z6]),(0,[z1,z68,z3,z84,z4,z5,z6]),(0,[z1,z2,z3,z445,z4,z5,z6])],[(0,[z7,z1,z2,z4,z5,z72,z6]),(0,[z183,z2,z71,z3,z4,z5,z6]),(0,[z1,z2,z27,z3,z5,z48,z6]),(0,[z1,z2,z3,z4,z5,z6,z151])],[(0,[z1,z16,z2,z42,z4,z5,z6]),(1,[z1,z2,z3,z5,z6,z436]),(0,[z1,z2,z215,z3,z4,z5,z6]),(0,[z34,z1,z228,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z446,z6]),(0,[z447,z1,z2,z3,z4,z5,z6])],[],[(0,[z1,z2,z4,z15,z5,z6,z301]),(0,[z1,z2,z3,z97,z5,z48,z6])],[(0,[z1,z12,z2,z43,z3,z5,z6]),(0,[z1,z16,z2,z56,z4,z5,z6]),(0,[z271,z34,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z448,z6]),(0,[z1,z2,z3,z4,z5,z449,z6]),(0,[z1,z2,z450,z3,z4,z5,z6]),(0,[z2,z3,z92,z4,z134,z5,z6])]],
   [[(0,[z271,z1,z2,z4,z5,z72,z6])],[(0,[z1,z451,z2,z3,z4,z5,z6]),(0,[z62,z1,z124,z2,z4,z5,z6]),(1,[z170,z1,z2,z3,z5,z6])],[(1,[z1,z3,z4,z5,z6,z220]),(1,[z2,z3,z4,z5,z6,z421]),(0,[z1,z2,z452,z3,z4,z5,z6]),(1,[z1,z11,z2,z4,z15,z6]),(0,[z1,z2,z3,z4,z5,z453,z6])],[(0,[z74,z2,z3,z92,z4,z5,z6]),(0,[z62,z1,z16,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z454,z5,z6]),(0,[z1,z11,z2,z146,z4,z5,z6])],[(0,[z455,z1,z2,z3,z4,z5,z6]),(0,[z65,z1,z16,z2,z4,z5,z6]),(0,[z1,z2,z456,z3,z4,z5,z6]),(1,[z1,z2,z457,z4,z5,z6]),(0,[z1,z16,z2,z4,z69,z5,z6]),(0,[z1,z458,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z459,z5,z6])],[(0,[z74,z2,z3,z4,z5,z6,z151]),(0,[z158,z1,z2,z3,z4,z116,z6]),(0,[z1,z2,z3,z4,z5,z6,z82])],[(0,[z62,z1,z2,z71,z4,z5,z6]),(0,[z1,z2,z3,z4,z460,z5,z6]),(0,[z1,z51,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z461,z4,z5,z6]),(1,[z1,z2,z242,z4,z5,z72]),(1,[z1,z2,z4,z5,z99,z6])],[(0,[z462,z1,z2,z3,z4,z5,z6]),(0,[z1,z124,z2,z3,z110,z5,z6]),(0,[z1,z16,z2,z4,z5,z79,z6]),(0,[z1,z2,z3,z4,z14,z5,z28])],[(0,[z1,z2,z3,z4,z463,z5,z6]),(0,[z158,z1,z2,z457,z4,z5,z6]),(0,[z76,z1,z16,z2,z4,z5,z6]),(0,[z1,z11,z68,z2,z4,z5,z6]),(0,[z50,z1,z2,z3,z4,z5,z63])],[(0,[z1,z2,z3,z4,z464,z5,z6]),(1,[z1,z70,z2,z3,z4,z6]),(0,[z34,z1,z2,z368,z3,z5,z6]),(0,[z34,z34,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z465,z48,z6]),(0,[z1,z466,z2,z3,z4,z5,z6])],[(0,[z47,z1,z2,z156,z4,z5,z6]),(0,[z1,z11,z2,z4,z32,z5,z6]),(0,[z1,z124,z2,z3,z69,z5,z6]),(0,[z1,z124,z2,z4,z5,z72,z6]),(0,[z1,z467,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z56,z146,z5,z6])],[(0,[z74,z2,z3,z4,z5,z448,z6]),(0,[z1,z16,z16,z2,z4,z5,z6])],[(0,[z1,z16,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z468,z6])],[(0,[z1,z11,z20,z2,z4,z5,z6]),(0,[z1,z38,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z26,z6]),(1,[z34,z1,z11,z2,z5,z6])],[(0,[z119,z20,z2,z3,z4,z5,z6]),(1,[z16,z20,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z469,z6]),(0,[z1,z2,z3,z4,z470,z5,z6]),(0,[z1,z16,z2,z71,z4,z5,z6]),(0,[z1,z2,z4,z118,z5,z72,z6])],[(0,[z7,z1,z2,z83,z4,z5,z6]),(0,[z1,z2,z3,z42,z85,z5,z6]),(0,[z337,z1,z2,z3,z4,z85,z5]),(0,[z1,z471,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z4,z116,z5,z136,z6]),(0,[z1,z2,z3,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z5,z6,z160])],[(0,[z74,z2,z3,z4,z5,z6,z82]),(0,[z158,z2,z3,z4,z116,z5,z6]),(0,[z34,z1,z2,z3,z5,z6,z163]),(0,[z34,z1,z2,z4,z15,z5,z6]),(1,[z34,z1,z2,z3,z5,z161])],[(0,[z1,z11,z2,z242,z4,z5,z6]),(0,[z472,z1,z2,z3,z4,z5,z6])],[(0,[z76,z109,z2,z3,z4,z5,z6]),(0,[z109,z1,z2,z27,z3,z4,z6]),(0,[z2,z3,z4,z116,z5,z144,z6]),(0,[z1,z2,z3,z4,z365,z6,z163]),(1,[z1,z68,z84,z4,z5,z6]),(0,[z25,z1,z11,z2,z4,z5,z6])],[],[(0,[z86,z1,z2,z3,z42,z5,z6]),(0,[z109,z1,z2,z4,z15,z5,z6]),(0,[z183,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z421]),(0,[z1,z2,z3,z4,z79,z6,z28])],[(0,[z1,z2,z3,z116,z5,z48,z6]),(0,[z1,z2,z97,z4,z15,z5,z6])],[(0,[z124,z20,z2,z3,z4,z5,z6]),(0,[z16,z20,z2,z3,z4,z5,z6]),(0,[z473,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z474,z4,z5,z6])],[(0,[z74,z16,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z246,z6]),(0,[z1,z2,z3,z4,z475,z5,z6]),(0,[z1,z16,z2,z3,z4,z5,z151])],[(0,[z74,z2,z3,z4,z5,z26,z6]),(1,[z1,z2,z3,z66,z5,z6]),(0,[z1,z2,z4,z476,z15,z5,z6]),(0,[z1,z2,z3,z138,z4,z5,z6])],[(0,[z1,z2,z206,z3,z4,z5,z6])],[(0,[z74,z47,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z477,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z220,z163]),(0,[z1,z16,z2,z4,z14,z5,z6])],[(0,[z74,z2,z3,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z5,z6,z478]),(0,[z1,z20,z2,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z476,z5,z6])],[(0,[z20,z2,z242,z3,z4,z5,z6]),(0,[z1,z479,z2,z4,z5,z136,z6]),(0,[z158,z1,z2,z3,z66,z5,z6]),(0,[z1,z2,z3,z480,z4,z5,z6]),(1,[z1,z2,z5,z72,z48,z6])],[(0,[z1,z2,z4,z218,z14,z5,z6])],[(0,[z20,z2,z43,z3,z4,z5,z6]),(0,[z481,z1,z2,z3,z4,z5,z6]),(0,[z1,z68,z2,z4,z15,z5,z6]),(0,[z1,z2,z3,z5,z26,z48,z6])]],
   [[(1,[z1,z2,z3,z105,z5,z6]),(0,[z34,z1,z2,z3,z5,z6,z161])],[],[(0,[z1,z2,z3,z61,z4,z5,z6]),(0,[z1,z38,z2,z241,z4,z5,z6])],[(0,[z1,z2,z3,z4,z482,z5,z6]),(0,[z2,z3,z4,z5,z144,z6,z163])],[(0,[z1,z483,z2,z3,z4,z5,z6]),(0,[z1,z2,z27,z3,z4,z126,z6])],[(0,[z1,z2,z3,z44,z100,z5,z6]),(0,[z34,z1,z2,z3,z92,z5,z6]),(1,[z1,z2,z3,z4,z171,z5]),(0,[z1,z2,z27,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z484,z6]),(0,[z1,z2,z3,z4,z5,z485,z6])],[(0,[z19,z1,z3,z4,z5,z63,z6]),(0,[z20,z2,z3,z110,z4,z5,z6]),(0,[z1,z2,z3,z4,z486,z5,z6]),(0,[z60,z2,z83,z3,z4,z5,z6]),(0,[z111,z1,z11,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z487]),(0,[z1,z2,z4,z174,z5,z72,z6])],[(0,[z1,z488,z2,z3,z4,z5,z6]),(0,[z1,z16,z2,z43,z4,z5,z6])],[],[(1,[z1,z2,z489,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z490]),(0,[z1,z2,z3,z195,z174,z5,z6])],[(0,[z1,z2,z3,z42,z5,z48,z6]),(0,[z1,z2,z3,z4,z5,z6,z491]),(0,[z47,z1,z16,z2,z4,z5,z6]),(0,[z34,z1,z124,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z492,z6]),(0,[z1,z2,z3,z4,z493,z5,z6]),(0,[z1,z54,z2,z3,z4,z5,z82]),(0,[z1,z494,z2,z3,z4,z5,z6])],[(0,[z20,z2,z3,z4,z5,z126,z6]),(0,[z158,z1,z11,z2,z3,z4,z6]),(0,[z25,z1,z11,z2,z3,z4,z6]),(1,[z50,z1,z3,z4,z5,z82]),(0,[z34,z1,z16,z2,z3,z5,z6])],[(0,[z50,z1,z2,z3,z5,z48,z6]),(0,[z1,z2,z495,z3,z4,z5,z6]),(0,[z496,z1,z2,z3,z4,z5,z6])],[(0,[z497,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z366,z4,z5,z6]),(0,[z1,z2,z3,z56,z5,z48,z6])],[(0,[z498,z1,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z71,z3,z5,z6]),(0,[z1,z204,z2,z3,z4,z5,z6]),(0,[z1,z499,z2,z3,z4,z5,z6])]],
   [[(0,[z500,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z71,z8,z4,z5,z6]),(0,[z1,z2,z3,z501,z4,z5,z6]),(0,[z1,z2,z3,z502,z4,z5,z6])],[(0,[z20,z2,z252,z3,z4,z5,z6]),(1,[z81,z2,z3,z4,z5,z6]),(0,[z272,z1,z16,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z361,z5,z6])],[(1,[z158,z2,z3,z4,z116,z6]),(0,[z1,z2,z3,z4,z503,z5,z6]),(0,[z504,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z211,z3,z4,z5,z6])],[],[(0,[z1,z2,z443,z3,z4,z5,z6])],[(1,[z74,z2,z3,z105,z5,z6]),(0,[z1,z12,z2,z3,z4,z5,z6]),(0,[z505,z1,z2,z3,z4,z5,z6])],[(0,[z74,z2,z3,z4,z5,z492,z6]),(0,[z1,z2,z3,z4,z200,z85,z5])],[(0,[z20,z2,z3,z92,z4,z5,z6]),(0,[z382,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z84,z8,z4,z5,z6])],[(0,[z20,z2,z3,z4,z5,z6,z151]),(0,[z1,z2,z3,z4,z5,z506,z6]),(0,[z50,z1,z2,z3,z4,z14,z5]),(0,[z1,z2,z3,z4,z5,z507,z6]),(0,[z1,z90,z2,z3,z5,z48,z6]),(1,[z1,z300,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z508])],[(0,[z1,z2,z3,z509,z4,z5,z6]),(1,[z31,z2,z3,z4,z5,z6]),(0,[z1,z124,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z165,z4,z5,z6]),(0,[z214,z2,z3,z4,z5,z6,z28])],[(0,[z1,z124,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z216,z4,z85,z6]),(0,[z1,z2,z3,z232,z4,z5,z6]),(0,[z1,z11,z2,z110,z4,z5,z6]),(0,[z1,z2,z4,z15,z296,z5,z6])],[(0,[z510,z1,z2,z3,z4,z5,z6])],[(1,[z74,z2,z489,z4,z5,z6]),(0,[z74,z1,z2,z3,z105,z5,z6]),(0,[z1,z2,z511,z3,z4,z5,z6])]],
   [[(0,[z1,z16,z2,z252,z4,z5,z6]),(0,[z1,z2,z3,z512,z4,z5,z6]),(1,[z1,z175,z2,z4,z5,z6]),(0,[z1,z2,z513,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z514,z5,z6])],[(0,[z74,z12,z2,z3,z4,z5,z6]),(0,[z515,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z434,z5,z6]),(0,[z1,z2,z3,z4,z516,z5,z6]),(0,[z1,z54,z2,z3,z364,z5,z6]),(0,[z1,z2,z27,z3,z4,z174,z6]),(0,[z1,z2,z3,z5,z48,z6,z6])],[(0,[z1,z11,z2,z4,z5,z126,z6])],[(1,[z1,z2,z3,z517,z5,z6]),(0,[z1,z2,z3,z4,z518,z5,z6])],[(0,[z315,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z519,z6]),(0,[z34,z1,z2,z3,z520,z5,z6]),(0,[z1,z2,z3,z520,z4,z5,z6])],[(1,[z20,z2,z4,z5,z72,z6]),(0,[z521,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z522,z5,z6]),(0,[z1,z458,z16,z2,z4,z5,z6]),(0,[z523,z34,z1,z2,z3,z5,z6])],[(0,[z20,z2,z3,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z524]),(0,[z1,z2,z3,z4,z5,z525,z6]),(0,[z1,z2,z3,z4,z14,z5,z79])],[(0,[z74,z124,z2,z3,z4,z5,z6]),(0,[z1,z479,z2,z3,z4,z5,z6]),(0,[z50,z34,z1,z2,z3,z4,z5]),(0,[z34,z1,z2,z43,z3,z5,z6])],[(0,[z1,z2,z3,z526,z5,z26,z6])],[(1,[z50,z1,z16,z2,z4,z5])],[(0,[z1,z2,z3,z4,z5,z6,z527]),(0,[z1,z2,z3,z4,z85,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z528]),(0,[z1,z12,z2,z3,z100,z5,z6]),(0,[z1,z16,z2,z4,z100,z5,z6])],[(0,[z1,z2,z3,z4,z5,z529,z6]),(1,[z1,z2,z530,z4,z5,z6]),(0,[z1,z531,z2,z3,z4,z5,z6])],[(0,[z1,z532,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z533,z6]),(0,[z1,z2,z3,z4,z171,z5,z26]),(0,[z1,z405,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z534,z5,z6])],[(0,[z20,z38,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z69,z5,z6]),(1,[z34,z1,z2,z15,z5,z6]),(0,[z34,z1,z2,z4,z5,z72,z6])],[(0,[z1,z2,z3,z390,z4,z5,z6]),(0,[z1,z11,z2,z92,z4,z5,z6]),(0,[z1,z2,z3,z535,z4,z5,z6])]],
   [[(0,[z20,z2,z392,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z536,z6])],[(0,[z532,z20,z2,z3,z4,z5,z6]),(0,[z120,z20,z2,z3,z4,z5,z6]),(0,[z20,z2,z3,z4,z5,z17,z6]),(0,[z537,z1,z2,z3,z4,z5,z6]),(0,[z1,z11,z38,z2,z3,z4,z6]),(0,[z50,z34,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z538,z6]),(0,[z34,z1,z2,z3,z5,z79,z6]),(0,[z1,z2,z3,z4,z14,z174,z6])],[(0,[z1,z2,z3,z4,z539,z5,z6]),(0,[z109,z1,z2,z4,z5,z72,z6]),(0,[z77,z1,z16,z2,z4,z5,z6]),(1,[z1,z11,z2,z4,z5,z6])],[(0,[z20,z2,z3,z84,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z540,z6]),(0,[z77,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z297,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z541,z5,z6])],[(0,[z20,z54,z2,z3,z4,z5,z6]),(0,[z60,z1,z2,z8,z4,z5,z6]),(0,[z265,z1,z2,z3,z4,z5,z6]),(0,[z34,z158,z1,z2,z3,z5,z6]),(0,[z1,z542,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z230,z6]),(0,[z1,z16,z54,z2,z3,z4,z5]),(0,[z1,z39,z2,z4,z15,z5,z6])],[(0,[z158,z1,z11,z2,z4,z5,z6]),(0,[z1,z3,z4,z5,z63,z6,z82]),(0,[z1,z2,z3,z414,z5,z48,z6]),(1,[z1,z2,z3,z4,z14,z28])],[(0,[z74,z2,z3,z4,z85,z5,z6]),(0,[z1,z2,z3,z4,z543,z5,z6]),(0,[z86,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z544,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z545,z5,z6]),(0,[z1,z2,z3,z4,z526,z5,z6])],[],[(0,[z1,z20,z2,z4,z5,z72,z6]),(0,[z50,z1,z2,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z191,z5,z6])],[(0,[z1,z40,z2,z3,z4,z5,z6]),(0,[z1,z16,z2,z146,z4,z5,z6]),(0,[z1,z2,z146,z212,z4,z5,z6])],[(0,[z546,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z547,z5,z6]),(0,[z1,z68,z2,z4,z5,z72,z6]),(1,[z1,z2,z548,z3,z5,z6]),(0,[z1,z36,z2,z3,z84,z4,z5]),(0,[z1,z11,z247,z2,z4,z5,z6])],[(0,[z549,z1,z2,z3,z4,z5,z6]),(0,[z145,z20,z2,z3,z4,z5,z6]),(0,[z550,z20,z2,z3,z4,z5,z6]),(0,[z1,z2,z551,z3,z4,z5,z6]),(0,[z1,z2,z4,z15,z5,z126,z6])],[(0,[z1,z11,z2,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z552,z6]),(1,[z337,z1,z2,z3,z4,z5])],[(0,[z553,z1,z2,z3,z4,z5,z6]),(0,[z1,z16,z68,z2,z4,z5,z6]),(1,[z1,z2,z3,z4,z6,z244]),(0,[z34,z1,z2,z3,z113,z5,z6])]],
   [[(1,[z1,z479,z2,z4,z5,z6]),(0,[z77,z1,z2,z121,z4,z5,z6]),(1,[z214,z2,z3,z4,z5,z6])],[(0,[z34,z1,z2,z252,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z554,z6]),(1,[z1,z2,z3,z526,z5,z6]),(0,[z1,z16,z2,z4,z32,z5,z6]),(1,[z1,z2,z4,z5,z428,z6]),(0,[z1,z2,z4,z555,z15,z5,z6]),(0,[z1,z2,z3,z4,z556,z5,z6])],[(0,[z1,z2,z83,z3,z4,z5,z6]),(0,[z557,z1,z2,z3,z4,z5,z6]),(0,[z558,z1,z2,z3,z4,z5,z6]),(0,[z77,z1,z2,z332,z4,z5,z6]),(0,[z559,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z560]),(0,[z1,z2,z3,z4,z116,z5,z6]),(0,[z1,z2,z3,z4,z174,z5,z6])],[(0,[z1,z16,z20,z2,z4,z5,z6]),(1,[z60,z2,z83,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z561,z6]),(1,[z142,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z348,z28])],[(0,[z1,z2,z3,z4,z5,z63,z6]),(0,[z1,z2,z4,z5,z72,z6,z244]),(0,[z34,z1,z2,z3,z14,z5,z6])],[(0,[z1,z2,z3,z562,z4,z5,z6]),(0,[z1,z2,z3,z4,z563,z5,z6]),(0,[z1,z2,z43,z110,z4,z5,z6])],[(0,[z20,z2,z3,z4,z486,z5,z6]),(1,[z1,z2,z3,z4,z365,z6]),(0,[z1,z36,z2,z3,z4,z5,z6]),(2,[z1,z2,z4,z118,z6])],[(1,[z74,z11,z2,z4,z5,z6]),(0,[z20,z2,z3,z4,z5,z423,z6]),(0,[z50,z1,z3,z4,z5,z6,z82]),(0,[z1,z2,z3,z4,z15,z5,z6])],[(0,[z19,z1,z2,z3,z4,z5,z6]),(0,[z564,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z69,z15,z5,z6]),(0,[z1,z16,z2,z242,z4,z5,z6]),(1,[z1,z467,z2,z3,z5,z6]),(0,[z1,z565,z2,z3,z4,z5,z6])],[(0,[z566,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z92,z5,z6]),(0,[z1,z2,z3,z4,z567,z5,z6]),(0,[z1,z2,z332,z3,z4,z5,z6]),(0,[z1,z11,z2,z84,z4,z5,z6]),(0,[z25,z1,z2,z3,z56,z4,z6]),(0,[z1,z2,z3,z4,z568,z5,z6])],[(0,[z50,z1,z16,z2,z3,z4,z5]),(0,[z1,z2,z4,z15,z5,z6,z151])],[(0,[z1,z2,z3,z4,z569,z5,z6]),(0,[z60,z1,z11,z2,z4,z5,z6]),(0,[z47,z1,z12,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z570,z5,z6])],[(0,[z1,z2,z3,z571,z4,z5,z6]),(0,[z1,z572,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z442,z6])],[(0,[z74,z2,z83,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z573,z1,z2,z3,z4,z5,z6]),(0,[z1,z351,z11,z2,z4,z5,z6])],[(0,[z74,z2,z3,z4,z5,z6,z560]),(0,[z74,z2,z3,z4,z174,z5,z6]),(0,[z74,z2,z3,z4,z116,z5,z6]),(1,[z1,z2,z3,z216,z4,z6])]],
   [[(0,[z1,z2,z574,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z48,z6]),(1,[z67,z1,z3,z4,z5,z6]),(0,[z1,z2,z370,z3,z4,z5,z6])],[(0,[z74,z2,z3,z4,z5,z63,z6]),(0,[z74,z1,z11,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z575,z6]),(0,[z1,z576,z2,z3,z4,z5,z6]),(0,[z1,z204,z16,z2,z4,z5,z6]),(0,[z1,z2,z3,z174,z5,z48,z6])],[(1,[z47,z1,z3,z85,z5,z6]),(0,[z81,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z184,z5,z6])],[(0,[z549,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z53])],[(0,[z74,z2,z3,z4,z15,z5,z6]),(0,[z158,z1,z2,z3,z5,z48,z6]),(0,[z25,z1,z2,z3,z5,z48,z6]),(0,[z1,z2,z3,z4,z5,z6,z577])],[(0,[z271,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z548,z3,z84,z5,z6]),(1,[z1,z2,z209,z4,z5,z6]),(1,[z1,z578,z2,z4,z5,z6]),(0,[z205,z1,z2,z3,z5,z48,z6])],[(0,[z1,z11,z11,z2,z4,z5,z6])],[(0,[z74,z7,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z579]),(0,[z1,z580,z2,z3,z4,z5,z6]),(0,[z1,z2,z548,z3,z4,z5,z6]),(0,[z1,z124,z2,z4,z69,z5,z6]),(0,[z1,z2,z3,z581,z4,z5,z6]),(0,[z1,z142,z2,z3,z4,z5,z6])],[(1,[z20,z2,z3,z4,z5,z6]),(1,[z2,z404,z3,z4,z5,z6]),(0,[z1,z159,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z582,z5,z6])],[(0,[z583,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z56,z44,z5,z6]),(0,[z584,z1,z2,z3,z4,z5,z6])],[(0,[z585,z1,z2,z3,z4,z5,z6])],[(0,[z1,z11,z38,z2,z4,z5,z6])],[(0,[z25,z20,z2,z3,z4,z5,z6]),(0,[z158,z20,z2,z3,z4,z5,z6]),(0,[z341,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z586,z5,z6]),(0,[z1,z2,z3,z180,z4,z5,z6]),(0,[z1,z11,z2,z419,z4,z5,z6])],[(0,[z1,z2,z3,z4,z517,z5,z6]),(0,[z65,z1,z2,z530,z4,z5,z6])],[(0,[z74,z77,z2,z3,z4,z5,z6]),(0,[z170,z1,z2,z3,z4,z5,z6]),(0,[z1,z124,z16,z2,z4,z5,z6]),(0,[z1,z376,z11,z2,z4,z5,z6]),(0,[z1,z2,z3,z56,z4,z17,z6])],[(0,[z1,z2,z3,z4,z587,z5,z6]),(0,[z1,z2,z3,z4,z188,z5,z6]),(1,[z1,z11,z2,z4,z6,z28])]],
   [[(0,[z1,z2,z3,z588,z4,z5,z6]),(0,[z34,z1,z68,z2,z3,z5,z6]),(0,[z1,z2,z589,z3,z4,z5,z6])],[(0,[z65,z2,z3,z4,z116,z5,z6]),(0,[z34,z1,z2,z3,z42,z5,z6]),(0,[z590,z1,z2,z3,z5,z6,z163]),(0,[z1,z2,z3,z4,z5,z591,z6]),(0,[z1,z2,z3,z5,z592,z48,z6])],[(0,[z1,z2,z3,z4,z5,z593,z6]),(0,[z1,z2,z4,z15,z5,z17,z6])],[(0,[z594,z1,z2,z3,z4,z5,z6]),(0,[z403,z2,z3,z4,z5,z26,z6]),(0,[z1,z54,z2,z3,z4,z174,z5])],[(0,[z1,z38,z2,z3,z4,z79,z6])],[(0,[z34,z1,z20,z2,z3,z5,z6]),(0,[z76,z2,z3,z4,z116,z5,z6]),(0,[z1,z2,z3,z5,z6,z436,z163]),(0,[z1,z11,z2,z4,z5,z428,z6])],[(1,[z74,z2,z3,z5,z48,z6]),(0,[z1,z2,z3,z595,z4,z5,z6]),(1,[z2,z3,z4,z5,z235,z6]),(0,[z1,z2,z596,z3,z4,z5,z6])],[(0,[z1,z2,z27,z3,z4,z15,z6]),(1,[z1,z2,z4,z5,z6,z160]),(0,[z1,z2,z3,z4,z5,z6,z104])],[(0,[z77,z1,z2,z3,z375,z5,z6]),(0,[z1,z2,z3,z4,z5,z597,z6]),(0,[z1,z2,z3,z4,z5,z6,z28])],[(0,[z20,z2,z3,z4,z5,z6,z82])],[(0,[z34,z1,z2,z242,z3,z5,z6]),(0,[z1,z2,z3,z146,z5,z48,z6])],[(0,[z271,z74,z2,z3,z4,z5,z6]),(0,[z74,z1,z2,z489,z4,z5,z6]),(0,[z34,z19,z1,z2,z3,z5,z6]),(1,[z34,z1,z2,z5,z72,z6])],[(0,[z62,z1,z2,z110,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z598,z6])],[(0,[z77,z1,z2,z3,z390,z5,z6]),(0,[z1,z2,z3,z4,z555,z5,z6])],[(0,[z1,z2,z3,z4,z5,z599,z6]),(0,[z268,z1,z2,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z110,z5,z6]),(0,[z33,z34,z1,z2,z3,z5,z6])],[(0,[z25,z1,z2,z3,z4,z32,z6])]],
   [[(0,[z50,z74,z1,z3,z4,z5,z6]),(0,[z65,z77,z2,z3,z4,z5,z6])],[(0,[z20,z2,z3,z4,z5,z26,z6]),(1,[z1,z2,z3,z4,z188,z5]),(0,[z1,z38,z3,z4,z32,z5,z6]),(0,[z1,z2,z3,z4,z600,z5,z6]),(0,[z1,z2,z3,z5,z48,z6,z151])],[(0,[z60,z20,z2,z3,z4,z5,z6]),(1,[z1,z362,z2,z3,z5,z6]),(0,[z1,z16,z2,z4,z5,z333,z6])],[(0,[z1,z2,z489,z3,z4,z5,z6]),(0,[z1,z601,z2,z3,z4,z5,z6]),(0,[z1,z2,z41,z3,z8,z4,z6]),(0,[z1,z2,z43,z84,z4,z5,z6]),(0,[z34,z1,z2,z3,z97,z5,z6])],[(0,[z74,z2,z3,z4,z5,z6,z28]),(0,[z76,z77,z2,z3,z4,z5,z6]),(0,[z47,z1,z2,z3,z56,z5,z6]),(0,[z1,z16,z2,z110,z4,z5,z6]),(0,[z1,z11,z2,z4,z5,z6,z151]),(0,[z1,z11,z2,z3,z5,z48,z6]),(0,[z52,z34,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z602,z5,z6]),(0,[z1,z2,z4,z5,z72,z6,z329]),(0,[z34,z1,z2,z3,z100,z5,z6])],[(0,[z1,z2,z3,z4,z603,z5,z6]),(0,[z50,z1,z2,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z5,z6,z604]),(0,[z1,z2,z97,z4,z5,z72,z6])],[(0,[z1,z2,z3,z4,z605,z5,z6]),(0,[z1,z2,z3,z4,z606,z5,z6]),(0,[z58,z34,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z607]),(1,[z2,z379,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z287])],[(0,[z86,z1,z16,z2,z4,z5,z6])],[(0,[z1,z124,z2,z43,z4,z5,z6])],[(0,[z1,z2,z84,z4,z15,z5,z6])],[(0,[z608,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z609,z5,z6]),(1,[z1,z2,z4,z15,z5,z6]),(0,[z1,z16,z2,z4,z5,z6,z6])],[(0,[z74,z86,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z610,z6]),(0,[z1,z2,z3,z5,z48,z6,z82]),(0,[z1,z11,z54,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z611])],[(1,[z65,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z612])],[(0,[z74,z2,z489,z3,z4,z5,z6]),(0,[z20,z2,z3,z477,z4,z5,z6]),(0,[z227,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z50,z19,z1,z3,z4,z5,z6]),(0,[z601,z20,z2,z3,z4,z5,z6]),(0,[z158,z1,z2,z4,z15,z5,z6]),(0,[z25,z1,z2,z4,z15,z5,z6]),(0,[z1,z11,z2,z4,z5,z6,z82])],[(0,[z60,z1,z2,z3,z517,z5,z6]),(0,[z1,z2,z3,z87,z4,z5,z6]),(0,[z62,z1,z71,z3,z4,z5,z6]),(0,[z1,z2,z3,z613,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z614,z6]),(0,[z1,z2,z3,z615,z4,z5,z6])],[(0,[z616,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z617]),(0,[z1,z618,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z325,z6])],[(0,[z20,z2,z83,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z619,z6]),(0,[z1,z2,z620,z3,z4,z5,z6]),(0,[z621,z1,z2,z4,z5,z72,z6])],[(0,[z20,z2,z3,z4,z116,z5,z6]),(0,[z1,z2,z8,z110,z4,z5,z6]),(0,[z343,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z146,z100,z6])],[(0,[z1,z2,z92,z4,z15,z5,z6]),(0,[z1,z2,z27,z4,z5,z72,z6]),(0,[z1,z2,z3,z4,z5,z72,z6]),(0,[z1,z326,z2,z3,z4,z5,z6])],[(0,[z1,z2,z622,z3,z4,z5,z6]),(0,[z1,z2,z623,z3,z4,z5,z6]),(0,[z20,z2,z3,z4,z5,z63,z6]),(0,[z1,z624,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z69,z5,z72,z6]),(0,[z1,z2,z3,z4,z5,z625,z6])],[(0,[z1,z2,z3,z4,z626,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z11,z2,z4,z5,z26,z6]),(0,[z1,z2,z3,z4,z5,z627,z6]),(0,[z1,z2,z3,z4,z118,z5,z6]),(0,[z1,z2,z3,z4,z5,z424,z6]),(0,[z1,z2,z3,z4,z5,z6,z262])],[(0,[z20,z2,z3,z4,z15,z5,z6]),(0,[z628,z1,z2,z3,z4,z5,z6]),(0,[z47,z1,z11,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z48,z6]),(1,[z1,z2,z4,z361,z5,z6])],[(0,[z1,z2,z71,z3,z5,z48,z6]),(0,[z1,z38,z2,z366,z4,z5,z6]),(0,[z1,z2,z3,z4,z629,z5,z6])],[(0,[z19,z1,z16,z2,z4,z5,z6]),(0,[z1,z2,z379,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z32,z5,z6]),(0,[z1,z11,z2,z4,z5,z17,z6]),(0,[z1,z2,z3,z630,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z631,z6]),(0,[z1,z2,z3,z4,z5,z136,z6]),(0,[z47,z1,z2,z3,z85,z5,z6]),(1,[z2,z3,z4,z5,z6,z13]),(0,[z34,z1,z2,z589,z3,z5,z6]),(0,[z1,z2,z3,z5,z169,z48,z6]),(1,[z1,z2,z370,z4,z5,z6])],[(1,[z74,z252,z3,z4,z5,z6]),(0,[z1,z2,z42,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z632,z6]),(1,[z1,z54,z3,z4,z5,z63])],[(0,[z633,z1,z2,z3,z4,z5,z6]),(0,[z109,z1,z2,z3,z4,z14,z6])],[(0,[z1,z2,z3,z4,z5,z144,z6]),(0,[z1,z2,z3,z4,z118,z72,z6]),(0,[z1,z2,z3,z4,z5,z634,z6]),(1,[z1,z2,z3,z398,z5,z6])]],
   [[(0,[z7,z1,z16,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z635,z5,z6])],[(0,[z74,z2,z3,z4,z5,z72,z6]),(0,[z1,z2,z636,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z44,z5,z6])],[(1,[z74,z2,z4,z15,z5,z6]),(0,[z34,z109,z1,z2,z3,z5,z6]),(0,[z1,z11,z2,z596,z4,z5,z6]),(1,[z1,z16,z2,z5,z48,z6]),(1,[z1,z2,z3,z5,z6,z262])],[(0,[z1,z2,z3,z4,z5,z6,z637]),(0,[z1,z2,z3,z4,z5,z638,z6]),(0,[z343,z1,z2,z4,z14,z5,z6])],[(0,[z74,z2,z2,z3,z4,z5,z6]),(0,[z369,z1,z2,z3,z4,z5,z6]),(0,[z1,z54,z2,z209,z4,z5,z6])],[(0,[z74,z2,z3,z4,z5,z48,z6]),(0,[z1,z16,z2,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z639,z5,z6])],[(0,[z74,z1,z252,z3,z4,z5,z6]),(0,[z109,z158,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z640])],[(0,[z25,z1,z3,z4,z5,z26,z6]),(1,[z1,z2,z27,z4,z15,z6]),(0,[z271,z1,z16,z2,z4,z5,z6])],[(0,[z74,z2,z3,z4,z5,z136,z6]),(0,[z1,z2,z3,z4,z5,z6,z641]),(0,[z642,z1,z2,z3,z4,z5,z6])],[(0,[z1,z643,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z644,z5,z6]),(0,[z62,z1,z2,z84,z4,z5,z6]),(1,[z403,z2,z3,z4,z5,z6]),(0,[z274,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z645]),(1,[z396,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z646,z6]),(0,[z1,z2,z3,z4,z5,z6,z647]),(0,[z1,z2,z4,z15,z5,z6,z82]),(0,[z1,z2,z648,z3,z4,z5,z6])],[(0,[z74,z2,z3,z4,z5,z144,z6]),(0,[z1,z2,z242,z3,z5,z48,z6])],[(0,[z74,z65,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z649,z4,z5,z6]),(0,[z25,z1,z2,z3,z146,z4,z6]),(1,[z1,z2,z3,z4,z118,z6])],[(0,[z74,z2,z3,z4,z44,z5,z6]),(0,[z1,z11,z2,z4,z5,z63,z6]),(0,[z1,z2,z43,z3,z5,z48,z6]),(0,[z523,z1,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z194,z26,z6])],[(0,[z1,z11,z2,z3,z4,z126,z6]),(0,[z1,z467,z2,z3,z5,z6,z151])]],
   [[(0,[z1,z377,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z650,z4,z5,z6])],[(0,[z651,z1,z2,z3,z4,z5,z6]),(0,[z1,z16,z2,z84,z4,z5,z6]),(0,[z34,z1,z2,z3,z84,z5,z6]),(0,[z1,z2,z3,z4,z5,z652,z6])],[(0,[z653,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z15,z5,z26,z6]),(0,[z1,z2,z4,z470,z15,z5,z6])],[(1,[z227,z2,z3,z4,z5,z6]),(0,[z1,z654,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z655,z5,z6]),(0,[z34,z1,z2,z3,z4,z5,z6])],[(1,[z158,z1,z11,z2,z4,z6]),(1,[z1,z16,z54,z2,z4,z5]),(0,[z1,z2,z3,z110,z5,z48,z6])],[(0,[z20,z2,z3,z4,z514,z5,z6]),(0,[z11,z20,z2,z3,z4,z5,z6]),(0,[z62,z1,z11,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z656,z6])],[(0,[z657,z1,z2,z3,z4,z5,z6]),(0,[z65,z1,z11,z2,z4,z5,z6]),(0,[z109,z1,z16,z2,z4,z5,z6]),(1,[z50,z34,z1,z2,z3,z5]),(0,[z1,z16,z494,z2,z4,z5,z6]),(0,[z658,z1,z2,z3,z4,z5,z6])],[(0,[z109,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z592,z6])],[(0,[z1,z2,z659,z3,z4,z5,z6]),(0,[z1,z2,z457,z3,z4,z5,z6]),(0,[z1,z660,z2,z3,z4,z5,z6]),(0,[z50,z1,z2,z242,z3,z4,z5]),(0,[z661,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z465,z6]),(0,[z76,z1,z11,z2,z4,z5,z6])],[(1,[z50,z74,z3,z4,z5,z6]),(0,[z1,z2,z530,z3,z4,z5,z6]),(1,[z1,z38,z3,z4,z32,z6])],[(0,[z1,z2,z3,z176,z4,z5,z6]),(0,[z1,z2,z3,z662,z4,z5,z6]),(0,[z663,z1,z2,z3,z4,z5,z6])],[(0,[z60,z1,z2,z3,z5,z48,z6]),(0,[z1,z54,z2,z3,z4,z5,z63])],[(0,[z1,z20,z2,z3,z4,z5,z6]),(0,[z1,z2,z404,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z4,z5,z48]),(0,[z1,z578,z2,z3,z4,z5,z6])],[(0,[z47,z20,z2,z3,z4,z5,z6]),(0,[z20,z2,z3,z4,z85,z5,z6]),(0,[z1,z2,z664,z3,z4,z5,z6]),(0,[z9,z1,z2,z4,z5,z72,z6]),(0,[z1,z2,z4,z5,z72,z6,z402])]],
   [[(0,[z1,z2,z252,z3,z5,z48,z6]),(0,[z7,z2,z3,z8,z4,z5,z6]),(0,[z1,z665,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z191,z5,z6])],[(0,[z1,z68,z2,z3,z4,z5,z6])],[(0,[z74,z1,z2,z3,z5,z48,z6]),(0,[z1,z2,z4,z5,z136,z72,z6]),(0,[z1,z124,z68,z2,z4,z5,z6]),(0,[z1,z16,z38,z2,z4,z5,z6]),(0,[z50,z1,z2,z3,z97,z4,z5]),(0,[z1,z2,z418,z4,z5,z6,z82])],[(0,[z1,z68,z2,z71,z4,z5,z6]),(0,[z666,z1,z2,z3,z4,z5,z6]),(0,[z33,z1,z2,z4,z5,z72,z6])],[(1,[z594,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z667,z5,z6]),(0,[z1,z2,z3,z398,z5,z6,z28])],[(0,[z109,z1,z2,z3,z4,z136,z6]),(0,[z1,z2,z4,z15,z116,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z163]),(0,[z1,z2,z3,z5,z6,z219,z151]),(0,[z621,z1,z2,z3,z4,z5,z6])],[(1,[z1,z395,z2,z3,z4,z6]),(0,[z668,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z71,z4,z15,z5,z6]),(0,[z594,z2,z3,z92,z4,z5,z6])],[(0,[z22,z74,z2,z3,z4,z5,z6]),(0,[z12,z20,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z223,z82]),(0,[z1,z2,z4,z15,z5,z63,z6]),(0,[z1,z2,z27,z3,z4,z5,z6]),(1,[z34,z1,z2,z3,z5,z6])],[(0,[z1,z2,z84,z4,z5,z72,z6])],[(0,[z1,z2,z669,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z442,z6,z82])],[(0,[z74,z20,z2,z3,z4,z5,z6]),(0,[z670,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z671,z4,z5,z6]),(0,[z1,z2,z3,z5,z136,z48,z6]),(0,[z1,z2,z3,z4,z5,z6,z672]),(0,[z1,z2,z4,z15,z15,z5,z6]),(0,[z1,z2,z3,z146,z4,z17,z6]),(0,[z1,z2,z3,z4,z174,z79,z6])],[(0,[z74,z76,z2,z3,z4,z5,z6]),(0,[z25,z34,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z97,z4,z5,z6]),(0,[z1,z578,z2,z4,z5,z6,z161])],[(0,[z673,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z674]),(0,[z1,z2,z3,z4,z5,z235,z6]),(1,[z1,z2,z4,z118,z5,z6]),(0,[z1,z2,z3,z4,z675,z5,z6])],[(0,[z74,z68,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z676]),(0,[z158,z1,z2,z4,z5,z72,z6]),(0,[z25,z1,z2,z4,z5,z72,z6]),(0,[z1,z11,z2,z3,z4,z174,z6]),(0,[z1,z16,z2,z4,z5,z126,z6])],[(0,[z50,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z677,z5,z6])],[(0,[z678,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z679,z3,z4,z5,z6]),(0,[z312,z1,z2,z4,z15,z5,z6]),(0,[z108,z1,z2,z3,z4,z5,z6])]],
   [[],[(0,[z74,z2,z3,z4,z5,z6,z163]),(0,[z158,z1,z2,z27,z3,z4,z6]),(0,[z25,z1,z2,z27,z3,z4,z6])],[(0,[z74,z60,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z680,z6]),(0,[z1,z12,z2,z3,z56,z5,z6])],[(0,[z74,z2,z27,z3,z4,z5,z6]),(0,[z62,z1,z2,z3,z5,z48,z6]),(0,[z681,z1,z2,z3,z4,z5,z6])],[(0,[z65,z1,z2,z3,z5,z48,z6]),(0,[z34,z1,z2,z3,z5,z126,z6]),(0,[z1,z2,z3,z4,z218,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z161]),(0,[z682,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z8,z5,z48,z6]),(0,[z1,z2,z3,z4,z93,z5,z6]),(0,[z1,z2,z110,z4,z15,z5,z6]),(0,[z1,z2,z4,z5,z276,z72,z6])],[(0,[z1,z11,z2,z4,z85,z5,z6]),(0,[z1,z2,z56,z4,z15,z5,z6]),(0,[z343,z1,z16,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z72,z6,z6]),(0,[z34,z1,z2,z3,z5,z6,z6]),(0,[z1,z2,z3,z97,z4,z5,z48])],[(0,[z74,z2,z3,z97,z4,z5,z6]),(0,[z20,z2,z3,z4,z174,z5,z6]),(0,[z1,z2,z242,z4,z15,z5,z6]),(0,[z387,z1,z2,z3,z5,z48,z6]),(0,[z1,z2,z3,z4,z5,z6,z280]),(0,[z1,z2,z3,z4,z5,z6,z281]),(0,[z1,z2,z3,z4,z683,z5,z6])],[(0,[z76,z1,z2,z3,z5,z48,z6]),(0,[z1,z2,z3,z222,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z684,z6]),(0,[z20,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z685,z3,z4,z5,z6]),(0,[z1,z16,z2,z92,z4,z5,z6]),(0,[z1,z2,z43,z4,z15,z5,z6])],[(0,[z20,z2,z3,z4,z5,z48,z6]),(0,[z1,z2,z83,z110,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z291]),(1,[z1,z2,z443,z4,z5,z6])],[(0,[z62,z20,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z686,z6]),(0,[z1,z16,z2,z4,z5,z6,z151]),(0,[z1,z2,z4,z5,z79,z72,z6]),(0,[z1,z2,z97,z4,z256,z5,z6])],[(0,[z65,z20,z2,z3,z4,z5,z6]),(0,[z65,z1,z2,z3,z44,z5,z6]),(0,[z1,z2,z3,z687,z4,z5,z6]),(0,[z1,z38,z2,z3,z5,z48,z6]),(0,[z96,z2,z3,z146,z4,z5,z6])],[(0,[z20,z2,z3,z4,z5,z631,z6]),(0,[z1,z2,z4,z44,z15,z5,z6])],[(0,[z1,z11,z2,z4,z541,z5,z6]),(0,[z34,z1,z11,z2,z3,z5,z6])],[(1,[z74,z2,z4,z5,z72,z6]),(0,[z653,z1,z2,z3,z4,z5,z6]),(0,[z1,z550,z2,z3,z4,z5,z6]),(0,[z1,z2,z688,z3,z4,z5,z6]),(0,[z1,z2,z133,z3,z4,z5,z6])]],
   [[(0,[z74,z2,z3,z4,z5,z6,z161]),(0,[z76,z20,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z689]),(0,[z590,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z690,z4,z5,z6]),(0,[z76,z1,z2,z3,z4,z5,z163]),(0,[z1,z2,z3,z84,z5,z48,z6]),(0,[z1,z2,z3,z69,z5,z48,z6]),(0,[z1,z2,z3,z100,z5,z17,z6])],[(0,[z1,z54,z2,z3,z5,z48,z6]),(0,[z1,z2,z3,z4,z5,z6,z691]),(0,[z1,z2,z4,z5,z72,z6,z151])],[(1,[z74,z20,z3,z4,z5,z6]),(0,[z1,z395,z2,z3,z8,z4,z6]),(0,[z65,z2,z3,z4,z5,z6,z163]),(1,[z590,z1,z2,z3,z5,z6]),(0,[z1,z124,z12,z2,z3,z5,z6]),(0,[z34,z1,z38,z2,z3,z5,z6])],[(0,[z1,z16,z54,z2,z4,z5,z6])],[(0,[z678,z74,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z61,z5,z6]),(0,[z1,z2,z3,z4,z692,z5,z6]),(0,[z1,z2,z4,z5,z17,z72,z6]),(0,[z1,z693,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z694,z5,z6])],[(0,[z74,z34,z1,z2,z3,z5,z6]),(0,[z1,z11,z2,z4,z5,z5,z6])],[(1,[z34,z20,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z695,z6]),(0,[z696,z1,z2,z3,z4,z5,z6]),(0,[z1,z16,z2,z4,z5,z6,z82]),(0,[z1,z2,z697,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z426,z5,z6])],[(0,[z1,z2,z698,z3,z4,z5,z6]),(0,[z699,z1,z2,z3,z4,z5,z6]),(0,[z1,z16,z2,z461,z4,z5,z6])],[(0,[z60,z1,z2,z4,z15,z5,z6]),(0,[z1,z2,z3,z4,z5,z700,z6]),(0,[z1,z2,z701,z3,z4,z5,z6])],[(0,[z1,z12,z2,z3,z85,z5,z6]),(0,[z702,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z256,z5,z6]),(0,[z1,z2,z3,z174,z143,z5,z6])],[(0,[z1,z2,z3,z4,z703,z5,z6]),(0,[z444,z1,z11,z2,z4,z5,z6]),(0,[z1,z643,z16,z2,z4,z5,z6])],[(0,[z1,z2,z252,z4,z15,z5,z6]),(0,[z245,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z15,z5,z525,z6])],[(0,[z1,z2,z3,z4,z5,z704,z6]),(0,[z1,z2,z3,z5,z48,z63,z6]),(0,[z1,z2,z3,z5,z17,z48,z6])],[(0,[z74,z1,z2,z4,z15,z5,z6]),(0,[z1,z11,z2,z4,z116,z5,z6]),(0,[z1,z2,z4,z5,z72,z6,z82]),(0,[z1,z11,z2,z4,z174,z5,z6])],[(0,[z1,z705,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z706]),(0,[z1,z16,z2,z4,z5,z26,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z2,z3,z4,z5,z707,z6]),(0,[z74,z2,z242,z4,z5,z72]),(0,[z20,z3,z4,z464,z5,z6]),(0,[z1,z2,z4,z15,z5,z708]),(0,[z1,z2,z133,z4,z174,z79])],[(0,[z1,z709,z2,z4,z5,z6]),(0,[z34,z1,z2,z10,z5,z6]),(0,[z1,z2,z332,z390,z5,z6]),(0,[z47,z337,z1,z3,z85,z5]),(0,[z1,z2,z4,z118,z6,z329])],[(0,[z300,z20,z2,z4,z5,z6]),(0,[z1,z2,z710,z4,z5,z6]),(0,[z1,z2,z589,z110,z5,z6])],[(0,[z20,z2,z3,z61,z5,z6]),(0,[z47,z1,z85,z15,z5,z6]),(0,[z34,z1,z2,z5,z442,z6]),(0,[z711,z1,z2,z3,z5,z6])],[],[(0,[z170,z20,z2,z3,z5,z6]),(0,[z34,z1,z2,z712,z5,z6])],[(0,[z183,z2,z489,z4,z5,z6]),(0,[z108,z2,z83,z4,z5,z6]),(0,[z268,z2,z3,z42,z5,z6]),(0,[z77,z2,z121,z4,z5,z144])],[(0,[z1,z2,z713,z4,z5,z6]),(0,[z7,z2,z8,z5,z48,z6]),(0,[z1,z2,z418,z4,z5,z6]),(0,[z2,z3,z4,z5,z714,z6]),(0,[z1,z2,z4,z72,z6,z244])],[(0,[z77,z2,z332,z4,z5,z144]),(0,[z47,z1,z176,z85,z5,z6])],[(0,[z1,z2,z4,z715,z5,z6]),(0,[z65,z2,z87,z42,z5,z6]),(0,[z1,z716,z2,z121,z4,z6]),(0,[z1,z2,z375,z5,z72,z6]),(0,[z1,z2,z3,z4,z171,z5]),(0,[z717,z3,z4,z5,z6,z287])],[(0,[z245,z2,z198,z4,z5,z6]),(0,[z16,z20,z2,z4,z5,z72]),(0,[z50,z1,z3,z4,z246,z5])],[(0,[z1,z718,z2,z198,z4,z6]),(0,[z11,z20,z2,z4,z6,z28]),(0,[z50,z1,z3,z4,z393,z5]),(0,[z34,z2,z3,z165,z5,z6])],[(0,[z1,z38,z129,z3,z4,z6])],[(0,[z2,z3,z165,z4,z5,z6]),(0,[z76,z16,z2,z4,z5,z163]),(0,[z50,z25,z34,z1,z3,z5])],[(0,[z1,z719,z2,z4,z5,z6]),(0,[z1,z2,z720,z4,z188,z5]),(0,[z214,z1,z11,z2,z4,z6]),(0,[z1,z2,z5,z251,z48,z6])],[(0,[z74,z2,z213,z15,z5,z6]),(0,[z268,z2,z3,z213,z5,z6]),(0,[z1,z196,z2,z3,z56,z6]),(0,[z721,z2,z3,z4,z5,z6])],[(0,[z1,z722,z2,z4,z5,z6]),(0,[z723,z2,z3,z4,z5,z6])],[(0,[z1,z16,z36,z2,z4,z5])],[(0,[z1,z3,z4,z32,z6,z577]),(0,[z1,z3,z4,z5,z6,z724]),(0,[z1,z2,z725,z4,z5,z6]),(0,[z1,z2,z4,z14,z15,z28]),(0,[z1,z2,z726,z4,z118,z6]),(0,[z214,z2,z4,z5,z72,z6]),(0,[z2,z3,z56,z165,z5,z6])],[(0,[z74,z3,z4,z5,z6,z139]),(0,[z290,z1,z11,z2,z4,z6]),(0,[z2,z3,z4,z434,z5,z6]),(0,[z1,z2,z3,z4,z5,z727]),(0,[z728,z2,z3,z4,z5,z6]),(0,[z1,z11,z2,z4,z460,z6]),(0,[z1,z2,z729,z69,z5,z6])],[(0,[z1,z2,z3,z4,z730,z5]),(0,[z2,z3,z4,z434,z200,z5]),(0,[z1,z2,z4,z85,z118,z6]),(0,[z1,z3,z4,z14,z287,z28])],[(0,[z321,z1,z11,z2,z4,z6]),(0,[z1,z326,z2,z4,z5,z6])],[(0,[z74,z661,z3,z4,z5,z6]),(0,[z1,z2,z731,z4,z5,z6]),(0,[z20,z2,z41,z3,z4,z6]),(0,[z25,z403,z3,z4,z26,z6])],[(0,[z74,z2,z4,z5,z732,z6]),(0,[z74,z2,z5,z72,z48,z6]),(0,[z158,z2,z3,z4,z116,z6]),(0,[z1,z3,z4,z5,z733,z6]),(0,[z1,z2,z734,z4,z5,z6]),(0,[z1,z2,z4,z5,z735,z6])],[(0,[z74,z149,z3,z4,z5,z6]),(0,[z1,z2,z736,z4,z5,z6]),(0,[z1,z11,z2,z5,z6,z737]),(0,[z2,z3,z4,z5,z738,z6])],[(0,[z20,z2,z3,z739,z5,z6]),(0,[z1,z2,z3,z4,z740,z6]),(0,[z717,z2,z3,z4,z5,z6])],[(0,[z1,z2,z4,z5,z741,z6]),(0,[z62,z1,z36,z2,z4,z5]),(0,[z1,z11,z2,z195,z174,z6]),(0,[z1,z4,z15,z5,z6,z287])],[(0,[z1,z2,z4,z5,z742,z6]),(0,[z1,z54,z2,z418,z4,z5]),(0,[z1,z2,z3,z5,z6,z743]),(0,[z387,z2,z3,z5,z465,z6])],[(0,[z1,z2,z4,z15,z539,z6]),(0,[z1,z54,z3,z4,z135,z5]),(0,[z1,z2,z56,z17,z72,z6])],[(0,[z74,z34,z2,z198,z5,z6]),(0,[z1,z744,z2,z4,z5,z6]),(0,[z1,z745,z2,z4,z5,z6]),(0,[z1,z2,z746,z4,z5,z6]),(0,[z2,z3,z134,z5,z48,z6]),(0,[z1,z2,z4,z747,z5,z6]),(1,[z1,z2,z118,z48,z6]),(0,[z52,z1,z228,z3,z5,z6])],[(0,[z1,z2,z87,z5,z48,z6]),(0,[z1,z748,z2,z4,z5,z6]),(0,[z1,z2,z749,z4,z5,z6]),(0,[z2,z3,z398,z5,z6,z348])],[(0,[z1,z2,z5,z442,z48,z6])]],
   [[(0,[z96,z2,z3,z5,z48,z6]),(0,[z1,z2,z750,z4,z5,z6])],[(0,[z50,z74,z3,z4,z14,z5]),(0,[z1,z2,z751,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z436]),(0,[z1,z2,z752,z3,z4,z6]),(0,[z1,z3,z4,z733,z26,z6]),(0,[z1,z2,z3,z4,z733,z6])],[(0,[z34,z1,z2,z489,z5,z6]),(0,[z34,z394,z1,z2,z3,z5]),(0,[z2,z753,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z144,z192]),(0,[z47,z1,z2,z3,z216,z6]),(0,[z1,z54,z4,z15,z5,z63])],[(0,[z754,z1,z2,z4,z118,z6])],[(0,[z74,z34,z20,z3,z5,z6]),(0,[z1,z2,z3,z755,z5,z6]),(0,[z1,z11,z2,z756,z4,z5])],[(0,[z74,z346,z3,z4,z5,z6]),(0,[z594,z2,z3,z44,z5,z6]),(0,[z2,z3,z180,z5,z194,z6]),(1,[z1,z2,z3,z757,z6])],[(1,[z1,z718,z2,z4,z6]),(0,[z34,z758,z2,z3,z5,z6])],[(0,[z65,z1,z2,z4,z118,z6]),(0,[z1,z2,z457,z189,z5,z6]),(0,[z34,z1,z2,z3,z5,z306]),(0,[z2,z3,z57,z759,z5,z6]),(0,[z34,z96,z2,z3,z5,z6]),(0,[z2,z3,z5,z48,z6,z348])],[(0,[z74,z2,z366,z4,z5,z6])],[(0,[z1,z3,z4,z5,z6,z220]),(0,[z1,z16,z2,z4,z5,z478]),(0,[z1,z2,z3,z5,z760,z6])],[(0,[z268,z2,z3,z232,z4,z6]),(0,[z1,z2,z761,z4,z5,z6])],[(0,[z20,z2,z762,z4,z5,z6]),(0,[z1,z2,z3,z763,z5,z6]),(0,[z2,z4,z5,z235,z72,z6]),(0,[z1,z2,z3,z4,z764,z6])],[(0,[z1,z362,z36,z2,z3,z5]),(0,[z1,z2,z4,z174,z118,z6])],[(0,[z74,z2,z489,z213,z5,z6]),(0,[z1,z2,z3,z765,z5,z6])],[(0,[z766,z1,z2,z3,z5,z6]),(0,[z34,z1,z36,z2,z3,z5]),(0,[z1,z2,z4,z118,z118,z6])],[(0,[z158,z1,z2,z133,z4,z6])],[(0,[z1,z767,z2,z4,z5,z6]),(0,[z19,z768,z3,z4,z5,z6]),(0,[z50,z20,z3,z4,z5,z82]),(0,[z1,z2,z530,z4,z5,z6]),(0,[z1,z2,z4,z769,z5,z6]),(0,[z1,z362,z2,z15,z5,z6]),(0,[z1,z2,z4,z5,z6,z770])],[(0,[z771,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z15,z389,z6]),(0,[z50,z1,z2,z3,z4,z246]),(0,[z81,z2,z3,z5,z6,z223]),(0,[z1,z2,z4,z6,z772,z28])],[(0,[z1,z773,z2,z4,z5,z6]),(0,[z1,z11,z2,z189,z5,z6]),(0,[z1,z2,z4,z5,z774,z6]),(0,[z170,z1,z54,z2,z3,z5])],[(0,[z1,z2,z3,z775,z5,z6]),(0,[z74,z394,z3,z4,z5,z6]),(0,[z1,z2,z776,z4,z5,z6]),(0,[z124,z20,z2,z69,z5,z6]),(0,[z590,z1,z2,z3,z365,z6]),(0,[z1,z3,z4,z5,z6,z777]),(0,[z1,z326,z2,z56,z17,z6]),(0,[z396,z2,z712,z4,z5,z6])],[(0,[z20,z2,z117,z4,z5,z6]),(0,[z20,z2,z4,z118,z72,z6]),(0,[z170,z1,z16,z2,z5,z6]),(0,[z34,z1,z11,z2,z5,z6]),(0,[z1,z2,z3,z195,z174,z79])],[(0,[z16,z20,z2,z4,z5,z6]),(0,[z158,z1,z479,z2,z4,z6]),(0,[z1,z2,z4,z778,z137,z6]),(0,[z1,z2,z180,z93,z5,z6]),(0,[z1,z2,z3,z5,z6,z779]),(0,[z1,z2,z4,z14,z229,z28])],[(0,[z1,z2,z213,z5,z72,z6]),(0,[z780,z2,z3,z4,z5,z6])],[(0,[z76,z590,z2,z3,z5,z163]),(0,[z1,z3,z4,z5,z724,z82]),(0,[z396,z2,z781,z4,z5,z6])],[(0,[z1,z2,z3,z4,z782,z5]),(0,[z34,z158,z1,z11,z2,z6]),(0,[z1,z2,z180,z5,z72,z6]),(0,[z315,z2,z4,z296,z5,z6])],[(0,[z1,z36,z2,z8,z4,z5]),(0,[z1,z16,z54,z2,z364,z5]),(0,[z1,z2,z3,z414,z592,z6])],[(0,[z74,z2,z3,z783,z5,z6]),(0,[z74,z175,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z784]),(0,[z1,z2,z3,z4,z14,z28])],[(0,[z74,z3,z213,z5,z63,z6]),(0,[z20,z2,z3,z785,z5,z6]),(0,[z20,z2,z443,z4,z5,z6])],[(1,[z20,z2,z4,z118,z6]),(0,[z1,z786,z2,z4,z5,z6]),(0,[z1,z68,z787,z4,z5,z6]),(0,[z1,z2,z4,z200,z5,z72])],[(0,[z788,z2,z3,z4,z5,z6]),(0,[z25,z1,z3,z526,z26,z6]),(0,[z25,z1,z3,z4,z188,z26]),(0,[z1,z2,z4,z15,z5,z789])],[(0,[z1,z16,z2,z4,z246,z6]),(0,[z34,z1,z11,z2,z424,z6])],[(0,[z1,z68,z596,z4,z5,z6]),(0,[z34,z1,z2,z117,z5,z6]),(0,[z34,z1,z11,z2,z5,z48])]],
   [[(0,[z19,z16,z20,z4,z5,z6]),(0,[z790,z1,z2,z4,z5,z6]),(0,[z559,z1,z124,z2,z5,z6]),(0,[z1,z2,z4,z118,z32,z6]),(0,[z1,z2,z218,z5,z48,z6])],[(0,[z1,z2,z791,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z792])],[(0,[z1,z2,z3,z4,z793,z6]),(0,[z1,z572,z3,z92,z5,z6]),(0,[z1,z794,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z795,z6]),(0,[z47,z1,z3,z200,z85,z5]),(0,[z337,z1,z2,z3,z4,z5]),(0,[z170,z1,z2,z418,z5,z6]),(0,[z796,z2,z3,z4,z5,z6])],[(0,[z74,z2,z3,z5,z797,z6]),(0,[z158,z11,z20,z2,z4,z6]),(0,[z1,z2,z3,z4,z798,z6]),(0,[z1,z2,z3,z4,z5,z799]),(0,[z1,z2,z3,z4,z6,z244]),(0,[z1,z2,z5,z72,z6,z262]),(0,[z1,z2,z56,z99,z17,z6]),(0,[z2,z3,z4,z5,z6,z800])],[(0,[z1,z2,z4,z5,z732,z6]),(0,[z2,z4,z15,z5,z6,z348]),(0,[z1,z2,z5,z72,z48,z6]),(0,[z2,z3,z4,z14,z348,z28])],[(0,[z387,z2,z3,z44,z5,z6]),(0,[z1,z2,z3,z526,z5,z6]),(0,[z801,z337,z1,z2,z4,z5]),(0,[z802,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z428,z6])],[(0,[z1,z11,z395,z2,z4,z6]),(0,[z76,z1,z2,z4,z118,z6]),(0,[z1,z2,z4,z803,z5,z6]),(0,[z1,z90,z3,z5,z169,z6])],[(0,[z1,z804,z2,z3,z5,z6]),(0,[z182,z34,z1,z3,z5,z6]),(0,[z1,z2,z3,z805,z5,z6]),(0,[z16,z2,z4,z134,z5,z6]),(0,[z1,z54,z2,z4,z5,z89]),(0,[z1,z2,z4,z218,z14,z28])],[(0,[z1,z806,z2,z4,z5,z6]),(0,[z1,z2,z4,z807,z72,z6]),(0,[z1,z2,z3,z5,z468,z48])],[(0,[z1,z2,z3,z808,z188,z5]),(0,[z50,z31,z3,z4,z5,z6]),(0,[z1,z2,z809,z15,z5,z6])],[(0,[z1,z2,z517,z15,z5,z6]),(0,[z1,z810,z2,z4,z5,z6]),(0,[z2,z379,z4,z5,z72,z6]),(0,[z1,z2,z3,z811,z5,z6]),(0,[z1,z2,z398,z5,z6,z229])],[(0,[z341,z74,z3,z4,z5,z6]),(0,[z1,z16,z2,z4,z171,z5]),(0,[z1,z2,z812,z4,z5,z6])],[(0,[z74,z11,z2,z4,z5,z6]),(0,[z19,z20,z3,z5,z48,z6]),(0,[z1,z2,z66,z15,z5,z6]),(0,[z96,z2,z4,z15,z5,z6])],[(0,[z77,z2,z3,z213,z5,z6]),(0,[z60,z1,z2,z4,z118,z6]),(0,[z1,z2,z4,z778,z5,z6]),(0,[z245,z70,z2,z3,z4,z6]),(0,[z183,z2,z3,z5,z48,z6]),(0,[z1,z2,z813,z4,z5,z6]),(0,[z1,z11,z2,z5,z6,z219]),(0,[z1,z2,z4,z72,z6,z814])],[(0,[z815,z11,z2,z4,z5,z6]),(0,[z1,z11,z2,z4,z6,z53])],[(0,[z74,z2,z3,z4,z230,z6]),(0,[z74,z16,z4,z5,z63,z6]),(0,[z1,z175,z2,z4,z137,z6]),(0,[z31,z2,z3,z816,z5,z6]),(0,[z817,z1,z2,z3,z5,z6])],[(0,[z109,z1,z479,z2,z4,z6]),(0,[z1,z2,z4,z218,z6,z244]),(0,[z1,z2,z3,z757,z17,z6])],[(0,[z20,z2,z176,z4,z5,z6]),(0,[z1,z2,z4,z5,z442,z6]),(0,[z1,z2,z297,z4,z171,z5]),(0,[z1,z11,z2,z5,z6,z223]),(0,[z34,z1,z11,z54,z2,z5]),(0,[z1,z2,z3,z48,z6,z818])],[],[(0,[z50,z1,z3,z4,z5,z82])],[(0,[z1,z3,z4,z246,z63,z6]),(0,[z96,z2,z3,z146,z100,z6])],[],[(0,[z74,z2,z548,z3,z5,z6]),(0,[z1,z2,z819,z4,z5,z6]),(0,[z47,z1,z3,z85,z5,z6])],[(0,[z1,z2,z3,z820,z5,z6]),(0,[z1,z716,z2,z4,z5,z6]),(0,[z1,z2,z4,z188,z821,z5]),(0,[z822,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z823,z5,z6]),(0,[z1,z2,z5,z99,z48,z6])],[(0,[z824,z1,z2,z3,z5,z6]),(0,[z1,z16,z2,z4,z5,z627]),(0,[z1,z825,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z826])],[(0,[z74,z2,z4,z827,z5,z6]),(0,[z1,z2,z828,z4,z5,z6]),(0,[z1,z2,z4,z829,z5,z6]),(0,[z158,z16,z2,z4,z116,z6]),(0,[z1,z578,z2,z4,z5,z6])],[(0,[z1,z2,z489,z213,z5,z6]),(0,[z1,z11,z2,z180,z5,z6])],[(0,[z1,z2,z3,z4,z830,z6]),(0,[z1,z2,z4,z5,z831,z6])],[],[(0,[z245,z2,z548,z3,z5,z6]),(0,[z1,z2,z3,z4,z627,z28]),(0,[z142,z2,z3,z100,z5,z6]),(0,[z67,z214,z3,z4,z5,z6])],[(0,[z832,z2,z3,z4,z5,z6]),(0,[z2,z3,z105,z44,z5,z6]),(0,[z109,z11,z20,z2,z4,z6]),(0,[z312,z2,z4,z476,z5,z6]),(0,[z1,z458,z2,z4,z191,z6]),(0,[z1,z2,z4,z118,z6,z151]),(0,[z34,z1,z90,z2,z3,z5])],[(0,[z74,z252,z4,z5,z72,z6]),(1,[z1,z2,z4,z118,z6]),(0,[z34,z1,z2,z15,z5,z89])]],
   [[(0,[z74,z275,z3,z4,z5,z6]),(0,[z20,z2,z166,z4,z5,z6])],[(0,[z1,z833,z3,z4,z5,z6]),(0,[z1,z70,z2,z4,z72,z6])],[(0,[z74,z2,z834,z4,z5,z6])],[(0,[z74,z467,z2,z3,z5,z6]),(0,[z119,z2,z3,z514,z5,z6])],[(0,[z109,z2,z4,z187,z136,z6]),(0,[z274,z1,z2,z541,z5,z6]),(0,[z1,z835,z2,z4,z5,z6])],[(0,[z1,z2,z836,z4,z5,z6])],[(0,[z1,z11,z2,z4,z486,z6]),(0,[z1,z2,z3,z837,z5,z6]),(0,[z1,z2,z4,z428,z6,z28]),(0,[z34,z1,z2,z191,z5,z6])],[(0,[z25,z74,z3,z4,z26,z6]),(0,[z1,z175,z2,z4,z5,z6]),(0,[z1,z11,z2,z4,z598,z6]),(0,[z382,z1,z2,z3,z113,z6])],[(0,[z2,z83,z198,z4,z5,z6]),(0,[z20,z2,z215,z3,z4,z5]),(0,[z158,z2,z3,z4,z838,z6]),(0,[z403,z2,z4,z93,z5,z6]),(0,[z1,z2,z3,z839,z5,z6])],[(0,[z65,z2,z3,z4,z137,z6]),(0,[z1,z2,z3,z4,z840,z6]),(1,[z25,z1,z3,z4,z171]),(0,[z2,z297,z4,z5,z194,z6]),(0,[z1,z2,z43,z419,z5,z6]),(0,[z841,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z14,z72,z28])],[(0,[z1,z2,z3,z842,z5,z6]),(0,[z20,z2,z4,z93,z5,z6]),(0,[z1,z2,z4,z118,z6,z82]),(0,[z1,z4,z5,z6,z229,z287])],[(0,[z74,z2,z4,z5,z843,z6]),(0,[z1,z2,z3,z844,z5,z6]),(0,[z1,z2,z3,z845,z5,z6]),(0,[z2,z3,z254,z44,z5,z6]),(0,[z1,z2,z4,z5,z846,z6]),(0,[z1,z2,z3,z5,z48,z591]),(0,[z403,z2,z4,z5,z72,z6]),(0,[z1,z2,z4,z821,z5,z6])],[(0,[z1,z2,z847,z4,z5,z6]),(0,[z86,z2,z3,z213,z5,z6]),(0,[z1,z2,z848,z4,z5,z6]),(0,[z1,z16,z4,z5,z6,z287]),(0,[z1,z2,z4,z5,z6,z849]),(0,[z67,z1,z300,z4,z5,z6])],[(0,[z74,z109,z11,z2,z4,z6]),(0,[z20,z2,z222,z4,z5,z6])],[(0,[z1,z850,z2,z4,z5,z6]),(0,[z214,z2,z3,z4,z14,z6])],[(0,[z74,z2,z209,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z851]),(0,[z1,z16,z2,z4,z5,z619]),(0,[z1,z2,z55,z555,z5,z6])],[(0,[z1,z2,z3,z5,z797,z6])],[(0,[z479,z20,z2,z4,z5,z6]),(0,[z2,z3,z44,z311,z5,z6]),(0,[z1,z2,z4,z5,z852,z6]),(0,[z50,z1,z16,z2,z4,z5]),(0,[z853,z2,z3,z4,z5,z6]),(0,[z1,z2,z118,z5,z48,z6]),(0,[z2,z166,z165,z4,z5,z6])],[(0,[z74,z2,z105,z15,z5,z6]),(0,[z1,z16,z2,z4,z5,z468])],[(0,[z824,z2,z3,z4,z5,z6]),(0,[z20,z2,z3,z5,z6,z219]),(0,[z854,z1,z2,z4,z118,z6])],[(0,[z67,z20,z3,z4,z5,z6]),(0,[z1,z2,z3,z855,z5,z6])],[(0,[z1,z2,z3,z4,z188,z5]),(0,[z227,z2,z4,z5,z72,z6])],[(0,[z2,z3,z5,z235,z48,z6]),(0,[z50,z1,z11,z2,z4,z174]),(0,[z1,z11,z2,z4,z191,z6]),(0,[z1,z2,z856,z4,z5,z6])],[(0,[z549,z2,z3,z213,z5,z6]),(0,[z20,z2,z3,z5,z6,z223]),(0,[z857,z11,z2,z4,z5,z6])],[(0,[z19,z20,z4,z15,z5,z6]),(0,[z1,z2,z3,z188,z5,z48]),(0,[z1,z2,z4,z5,z6,z858]),(0,[z34,z1,z2,z27,z15,z6])],[(0,[z74,z11,z2,z4,z6,z28]),(0,[z1,z11,z2,z4,z5,z6]),(0,[z1,z2,z859,z4,z5,z6]),(0,[z183,z2,z4,z15,z5,z6])],[(0,[z1,z11,z2,z4,z680,z6]),(0,[z1,z11,z2,z4,z200,z5])],[(0,[z860,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z861,z5,z6]),(0,[z862,z1,z2,z4,z5,z6])],[(0,[z2,z379,z3,z4,z5,z6]),(0,[z1,z2,z3,z56,z700,z6]),(0,[z1,z16,z2,z4,z14,z28])],[(0,[z1,z204,z2,z5,z6,z281])],[(0,[z109,z2,z4,z136,z72,z6]),(0,[z1,z2,z863,z4,z5,z6])],[(0,[z20,z2,z4,z256,z5,z6]),(0,[z50,z1,z2,z418,z4,z5]),(0,[z50,z1,z3,z4,z246,z6]),(0,[z1,z2,z3,z864,z48,z6])]],
   [[(0,[z20,z2,z3,z180,z5,z6]),(0,[z1,z2,z3,z865,z5,z6]),(0,[z1,z38,z2,z297,z4,z6]),(0,[z1,z16,z2,z5,z219,z151]),(0,[z1,z2,z866,z5,z48,z6])],[(0,[z74,z2,z4,z5,z6,z160]),(0,[z74,z2,z3,z517,z5,z6]),(0,[z1,z16,z2,z4,z5,z536]),(0,[z1,z867,z2,z4,z5,z6]),(0,[z11,z2,z4,z5,z6,z421]),(0,[z1,z2,z3,z868,z5,z6])],[(0,[z869,z67,z3,z4,z5,z6])],[(0,[z2,z3,z4,z870,z5,z6]),(0,[z109,z2,z3,z4,z838,z6]),(0,[z1,z2,z871,z4,z5,z6]),(0,[z1,z11,z2,z4,z424,z6]),(0,[z34,z1,z2,z872,z5,z6])],[(0,[z1,z362,z2,z43,z5,z6])],[(0,[z74,z2,z873,z4,z5,z6]),(0,[z50,z1,z16,z2,z5,z48]),(0,[z1,z2,z874,z3,z5,z6]),(0,[z1,z16,z2,z4,z6,z244]),(0,[z875,z67,z3,z4,z5,z6])],[(0,[z1,z36,z68,z84,z4,z5]),(0,[z594,z2,z4,z5,z72,z6]),(0,[z1,z16,z38,z4,z32,z6]),(0,[z1,z876,z2,z4,z118,z6])],[(0,[z20,z2,z10,z4,z5,z6]),(0,[z20,z2,z3,z4,z137,z6]),(0,[z1,z11,z2,z4,z631,z6]),(0,[z182,z1,z3,z4,z365,z6]),(0,[z1,z16,z2,z526,z5,z6])],[(0,[z1,z2,z3,z877,z5,z6]),(0,[z76,z2,z3,z4,z137,z6]),(0,[z1,z787,z3,z4,z5,z6]),(0,[z1,z2,z3,z146,z100,z6])],[(0,[z1,z68,z206,z4,z5,z6]),(0,[z1,z12,z2,z3,z216,z6]),(0,[z25,z34,z1,z3,z26,z6]),(0,[z34,z1,z11,z38,z2,z6]),(0,[z1,z2,z4,z5,z878,z6]),(0,[z1,z2,z195,z15,z5,z6])],[(0,[z74,z879,z2,z4,z5,z6]),(0,[z25,z74,z11,z2,z4,z6]),(0,[z34,z183,z2,z3,z5,z6]),(0,[z205,z337,z1,z2,z3,z5]),(0,[z1,z3,z4,z5,z63,z724]),(0,[z1,z2,z3,z97,z5,z880])],[(0,[z1,z2,z4,z5,z6,z881]),(0,[z1,z2,z882,z15,z5,z6])],[(0,[z74,z362,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z14,z672])],[],[(0,[z1,z2,z418,z4,z246,z6]),(0,[z1,z2,z15,z5,z6,z883])],[(0,[z34,z20,z2,z5,z72,z6]),(0,[z20,z3,z4,z5,z6,z287]),(0,[z1,z2,z3,z5,z48,z425])],[(0,[z86,z11,z2,z44,z5,z6]),(0,[z182,z1,z3,z5,z48,z6]),(0,[z1,z2,z4,z884,z5,z6]),(0,[z1,z2,z4,z885,z5,z6])],[(0,[z74,z252,z3,z4,z5,z6]),(0,[z590,z1,z2,z15,z5,z6]),(0,[z1,z886,z2,z4,z5,z6]),(1,[z1,z3,z887,z5,z6]),(0,[z300,z2,z4,z5,z6,z348])],[(0,[z74,z2,z198,z105,z5,z6]),(0,[z1,z2,z888,z4,z5,z6]),(0,[z182,z1,z175,z4,z5,z6]),(0,[z889,z1,z2,z4,z171,z5])],[(0,[z1,z2,z3,z4,z890,z6]),(0,[z1,z2,z3,z398,z5,z6]),(0,[z1,z2,z3,z891,z48,z6])],[(0,[z74,z2,z3,z892,z5,z6]),(0,[z1,z395,z2,z4,z15,z6]),(0,[z1,z3,z4,z5,z6,z893]),(0,[z337,z1,z12,z2,z3,z5]),(0,[z1,z11,z2,z338,z5,z6]),(0,[z2,z4,z5,z6,z229,z348])],[(0,[z1,z2,z3,z4,z5,z894])],[(0,[z1,z11,z2,z249,z4,z6]),(0,[z103,z1,z11,z2,z4,z6])],[(0,[z34,z1,z2,z121,z5,z6]),(0,[z1,z70,z68,z2,z4,z6]),(0,[z895,z2,z3,z4,z5,z6]),(0,[z1,z12,z357,z3,z5,z6]),(0,[z1,z2,z4,z896,z5,z6]),(0,[z1,z2,z4,z15,z5,z897])],[(0,[z1,z2,z4,z5,z843,z6]),(0,[z1,z2,z3,z898,z5,z6])],[(0,[z1,z16,z2,z823,z5,z6])],[(0,[z34,z1,z68,z84,z5,z6]),(0,[z1,z11,z2,z4,z6,z772])],[(0,[z1,z899,z3,z4,z5,z6]),(0,[z337,z1,z2,z222,z4,z5]),(0,[z1,z2,z166,z5,z48,z6]),(0,[z34,z900,z2,z3,z5,z6])],[(0,[z1,z362,z2,z83,z5,z6]),(0,[z1,z2,z297,z5,z48,z6]),(0,[z1,z2,z3,z5,z619,z48]),(0,[z1,z467,z16,z2,z5,z6]),(0,[z1,z2,z112,z5,z72,z6])],[(0,[z74,z337,z2,z3,z4,z5]),(0,[z403,z2,z3,z4,z5,z6]),(0,[z74,z479,z2,z4,z5,z6]),(0,[z20,z2,z4,z5,z89,z6]),(0,[z1,z2,z4,z901,z5,z6]),(0,[z1,z11,z2,z902,z5,z6])],[(0,[z396,z2,z3,z42,z5,z6]),(0,[z1,z903,z2,z4,z5,z6]),(0,[z302,z1,z36,z2,z4,z5]),(0,[z1,z2,z3,z100,z359,z6]),(0,[z34,z1,z2,z443,z5,z6])],[(0,[z20,z2,z3,z4,z5,z6]),(0,[z2,z404,z3,z4,z5,z6]),(0,[z1,z2,z3,z904,z5,z6])]],
   [[(0,[z20,z2,z3,z4,z200,z5]),(0,[z1,z2,z905,z4,z5,z6]),(0,[z34,z1,z3,z5,z6,z220])],[(0,[z106,z2,z3,z4,z5,z492]),(0,[z1,z16,z2,z548,z5,z6]),(0,[z1,z2,z4,z906,z5,z6]),(0,[z1,z2,z3,z907,z5,z6]),(0,[z1,z2,z3,z118,z48,z6])],[(0,[z590,z2,z3,z44,z5,z6])],[(0,[z74,z2,z4,z361,z5,z6]),(0,[z34,z908,z2,z3,z5,z6])],[(0,[z1,z2,z3,z5,z6,z909]),(0,[z34,z2,z379,z3,z5,z6]),(0,[z910,z2,z3,z4,z5,z6])],[(0,[z74,z20,z4,z5,z72,z6]),(0,[z34,z337,z1,z2,z3,z5])],[(0,[z74,z2,z370,z4,z5,z6])],[(0,[z74,z54,z3,z4,z5,z63]),(0,[z227,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z911,z6])],[],[(0,[z343,z158,z1,z2,z4,z6]),(0,[z1,z2,z3,z5,z6,z912])],[(0,[z20,z2,z115,z4,z5,z6]),(0,[z34,z109,z2,z3,z136,z6])],[(0,[z1,z2,z3,z913,z5,z6]),(0,[z1,z3,z887,z85,z5,z6]),(0,[z50,z1,z2,z4,z5,z89])],[(0,[z74,z2,z3,z216,z4,z6]),(0,[z74,z2,z3,z5,z6,z262]),(0,[z34,z788,z2,z3,z5,z6])],[(0,[z74,z2,z3,z5,z48,z6]),(0,[z2,z914,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z235,z6]),(0,[z594,z2,z915,z4,z5,z6])],[(0,[z103,z1,z70,z2,z4,z6]),(0,[z1,z2,z4,z5,z6,z160])],[(0,[z74,z11,z20,z4,z5,z6]),(0,[z50,z74,z3,z4,z5,z492]),(0,[z74,z531,z3,z4,z5,z6])],[(0,[z50,z74,z242,z3,z4,z5]),(0,[z1,z2,z916,z4,z5,z6]),(0,[z1,z11,z2,z4,z309,z6]),(0,[z1,z2,z43,z5,z561,z6])],[(0,[z74,z2,z27,z4,z15,z6]),(0,[z67,z1,z11,z4,z5,z6])],[(0,[z1,z2,z873,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z708]),(0,[z1,z2,z3,z246,z6,z223]),(0,[z34,z1,z2,z5,z72,z6])],[(0,[z1,z2,z3,z137,z6,z436]),(0,[z1,z11,z2,z390,z5,z6]),(0,[z1,z2,z3,z230,z6,z223]),(0,[z853,z16,z2,z4,z5,z6]),(0,[z908,z2,z3,z4,z5,z6])],[(0,[z34,z1,z2,z3,z5,z575]),(0,[z20,z2,z3,z4,z917,z6]),(0,[z918,z1,z3,z4,z5,z6]),(0,[z158,z2,z4,z116,z72,z6]),(0,[z245,z2,z3,z5,z48,z6]),(0,[z1,z919,z2,z4,z5,z6]),(0,[z1,z2,z4,z191,z5,z6]),(0,[z1,z16,z2,z4,z5,z291])],[(0,[z34,z824,z2,z3,z5,z6]),(0,[z920,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z118,z26,z6]),(0,[z2,z921,z3,z4,z5,z6]),(0,[z255,z142,z2,z3,z5,z6])],[(0,[z74,z922,z2,z3,z5,z6]),(0,[z74,z2,z3,z4,z118,z6])],[(0,[z1,z879,z2,z4,z5,z6]),(0,[z1,z16,z2,z4,z188,z5])],[(0,[z74,z34,z2,z3,z5,z161])],[(0,[z50,z74,z3,z213,z5,z6]),(0,[z86,z2,z44,z5,z72,z6]),(0,[z1,z2,z923,z4,z5,z6]),(0,[z1,z362,z2,z3,z5,z6]),(0,[z1,z2,z156,z5,z48,z6])],[(0,[z1,z2,z3,z924,z5,z6]),(0,[z20,z2,z3,z338,z5,z6]),(0,[z77,z11,z2,z4,z5,z144]),(0,[z1,z2,z3,z5,z925,z6]),(0,[z1,z11,z2,z48,z6,z53])],[(0,[z1,z4,z5,z226,z6,z220]),(0,[z1,z3,z4,z137,z6,z220]),(0,[z1,z2,z3,z926,z5,z6]),(0,[z927,z2,z3,z4,z5,z6])],[(0,[z1,z11,z346,z2,z4,z6]),(0,[z1,z2,z928,z4,z5,z6]),(0,[z182,z1,z4,z15,z5,z6]),(0,[z929,z2,z3,z4,z5,z6])],[(0,[z20,z2,z3,z56,z17,z6]),(0,[z20,z2,z3,z97,z5,z48]),(0,[z1,z2,z83,z61,z5,z6]),(0,[z76,z175,z2,z4,z5,z163]),(0,[z1,z2,z930,z4,z5,z6]),(0,[z34,z1,z2,z5,z72,z48])],[(0,[z74,z412,z3,z4,z5,z6]),(0,[z50,z74,z34,z1,z3,z5])],[(0,[z1,z2,z3,z216,z4,z200]),(0,[z1,z11,z2,z4,z174,z79]),(0,[z931,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z83,z710,z4,z5,z6]),(0,[z50,z34,z1,z368,z3,z5]),(0,[z1,z2,z3,z4,z6,z932])],[(0,[z1,z2,z3,z892,z5,z6]),(0,[z1,z3,z5,z48,z6,z220]),(0,[z1,z11,z2,z4,z292,z6])],[(0,[z1,z2,z933,z4,z5,z6])],[(0,[z1,z2,z3,z4,z934,z6]),(0,[z50,z1,z3,z5,z223,z82]),(0,[z1,z2,z4,z935,z5,z6])],[(0,[z74,z2,z3,z936,z5,z6]),(0,[z1,z36,z2,z4,z15,z5]),(0,[z1,z2,z21,z5,z525,z6])],[(0,[z74,z38,z3,z4,z32,z6]),(0,[z34,z1,z2,z5,z160,z161])],[(0,[z1,z2,z41,z4,z15,z6]),(0,[z1,z2,z57,z5,z72,z6]),(0,[z1,z16,z2,z4,z5,z645])],[(0,[z74,z3,z4,z5,z423,z6]),(0,[z1,z2,z232,z222,z4,z6]),(0,[z34,z396,z2,z712,z5,z6])],[(0,[z937,z2,z3,z4,z5,z6]),(0,[z74,z278,z3,z4,z5,z6]),(0,[z34,z2,z753,z3,z5,z6]),(0,[z1,z938,z2,z3,z4,z6])],[(0,[z1,z2,z4,z939,z5,z6])],[(0,[z34,z16,z20,z2,z5,z6]),(0,[z1,z2,z517,z5,z72,z6]),(0,[z1,z124,z2,z609,z5,z6]),(0,[z940,z2,z3,z4,z5,z6]),(0,[z1,z16,z2,z146,z100,z6])],[(0,[z1,z2,z3,z941,z5,z6]),(0,[z1,z11,z54,z2,z4,z174]),(0,[z2,z4,z5,z72,z6,z348])],[(0,[z183,z2,z83,z4,z5,z6]),(0,[z1,z2,z942,z4,z5,z6]),(0,[z1,z2,z66,z5,z72,z6]),(0,[z1,z11,z2,z366,z4,z6]),(0,[z96,z2,z4,z5,z72,z6])],[],[(0,[z326,z20,z2,z4,z5,z6]),(0,[z1,z2,z4,z655,z15,z6]),(0,[z2,z3,z4,z5,z6,z943])],[(0,[z1,z11,z2,z4,z543,z6]),(0,[z76,z11,z2,z4,z5,z163]),(0,[z34,z1,z2,z944,z5,z6])],[(0,[z74,z395,z2,z3,z4,z6]),(0,[z34,z1,z2,z457,z5,z6]),(1,[z34,z1,z2,z5,z89])],[(0,[z1,z2,z42,z4,z118,z6]),(0,[z945,z2,z3,z4,z5,z6]),(0,[z946,z1,z2,z216,z4,z6]),(0,[z25,z34,z1,z11,z2,z6]),(0,[z25,z1,z596,z3,z4,z6])],[(0,[z50,z74,z34,z3,z4,z5]),(0,[z2,z3,z5,z48,z6,z784])],[(0,[z1,z2,z947,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z13]),(0,[z1,z2,z4,z5,z6,z948]),(0,[z1,z11,z36,z2,z4,z5]),(0,[z1,z2,z370,z4,z5,z6]),(0,[z1,z2,z4,z949,z5,z6])],[(0,[z20,z2,z198,z4,z5,z6]),(0,[z1,z2,z3,z4,z950,z6]),(0,[z1,z2,z4,z5,z951,z6]),(0,[z1,z54,z3,z4,z5,z63]),(0,[z34,z343,z1,z2,z5,z6])],[(0,[z1,z2,z5,z442,z6,z223]),(0,[z1,z16,z2,z398,z5,z6]),(0,[z1,z2,z56,z4,z118,z6])],[(0,[z74,z2,z4,z118,z5,z6]),(0,[z1,z2,z4,z171,z15,z5]),(0,[z952,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z953,z5,z6]),(0,[z1,z2,z4,z5,z954,z6])],[(0,[z47,z1,z368,z3,z5,z6]),(0,[z16,z2,z4,z5,z6,z421])],[(0,[z74,z2,z4,z15,z5,z6]),(0,[z20,z2,z3,z390,z5,z6])],[(0,[z1,z11,z2,z4,z6,z706]),(0,[z1,z2,z3,z5,z955,z6]),(0,[z1,z2,z3,z956,z5,z6]),(0,[z50,z1,z3,z4,z246,z82])],[(0,[z50,z74,z34,z3,z5,z6]),(0,[z20,z2,z212,z4,z5,z6]),(0,[z1,z957,z2,z4,z5,z6]),(0,[z1,z11,z2,z414,z48,z6]),(0,[z958,z1,z2,z3,z4,z6])],[(0,[z1,z2,z4,z5,z6,z959]),(0,[z1,z2,z4,z960,z5,z6])],[(0,[z67,z1,z4,z5,z6,z229])],[(0,[z1,z2,z4,z961,z5,z6]),(0,[z67,z1,z11,z4,z6,z28])],[(0,[z2,z962,z3,z4,z5,z6]),(0,[z403,z16,z2,z4,z5,z6]),(0,[z1,z11,z38,z2,z48,z6]),(0,[z1,z54,z115,z4,z5,z63]),(0,[z2,z4,z5,z72,z6,z421]),(0,[z1,z2,z4,z570,z5,z72])]],
   [[(0,[z245,z2,z4,z15,z5,z6]),(0,[z1,z36,z2,z249,z3,z4]),(0,[z1,z3,z4,z5,z63,z324]),(0,[z1,z124,z2,z4,z118,z6]),(0,[z2,z4,z5,z72,z6,z963])],[(0,[z594,z12,z3,z92,z5,z6]),(0,[z1,z2,z3,z5,z6,z964])],[(0,[z74,z2,z198,z5,z48,z6]),(0,[z74,z450,z3,z4,z5,z6]),(0,[z109,z479,z2,z4,z136,z6]),(0,[z1,z2,z232,z4,z72,z6])],[(0,[z1,z2,z3,z4,z932,z28])],[(0,[z2,z3,z4,z965,z5,z6]),(0,[z74,z824,z2,z3,z5,z6]),(0,[z20,z2,z133,z4,z5,z6]),(0,[z182,z1,z16,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z966])],[(0,[z74,z34,z2,z489,z5,z6]),(0,[z269,z1,z11,z2,z4,z6]),(0,[z20,z2,z3,z4,z174,z79]),(0,[z1,z2,z4,z5,z72,z307]),(0,[z50,z1,z3,z4,z5,z672]),(0,[z403,z2,z297,z4,z5,z6]),(0,[z1,z16,z2,z5,z48,z151])],[(0,[z1,z2,z3,z967,z5,z6]),(0,[z1,z2,z4,z5,z89,z144]),(0,[z1,z2,z418,z5,z48,z6])],[(0,[z20,z2,z15,z5,z48,z6]),(0,[z1,z124,z2,z644,z5,z6]),(0,[z34,z1,z2,z297,z5,z6]),(0,[z968,z2,z3,z4,z5,z6])],[(0,[z25,z11,z20,z2,z4,z6]),(0,[z2,z3,z4,z171,z5,z194]),(0,[z1,z204,z2,z110,z5,z6]),(0,[z34,z1,z2,z3,z5,z89])],[(0,[z227,z16,z2,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z406])],[(0,[z1,z2,z3,z969,z5,z6]),(0,[z2,z3,z562,z4,z116,z6]),(0,[z1,z3,z92,z887,z5,z6]),(0,[z1,z2,z4,z118,z970,z6])],[(0,[z74,z2,z3,z4,z5,z971]),(0,[z1,z395,z2,z4,z72,z6]),(0,[z34,z109,z1,z11,z2,z6]),(0,[z1,z2,z4,z5,z972,z6]),(0,[z1,z2,z143,z15,z5,z6])],[(0,[z1,z2,z3,z973,z5,z6]),(0,[z33,z1,z2,z43,z5,z6])],[(0,[z974,z2,z3,z4,z5,z6])],[(0,[z2,z3,z213,z354,z5,z6]),(0,[z1,z2,z975,z4,z5,z6]),(0,[z1,z2,z976,z4,z5,z6])],[(0,[z74,z2,z3,z61,z5,z6]),(0,[z60,z1,z395,z2,z4,z6]),(0,[z1,z2,z3,z977,z4,z6]),(0,[z1,z2,z3,z4,z5,z789])],[(0,[z1,z2,z978,z3,z5,z6]),(0,[z34,z19,z20,z3,z5,z6]),(0,[z1,z2,z43,z5,z6,z281]),(0,[z2,z3,z5,z48,z6,z826])],[(0,[z2,z3,z4,z5,z979,z6]),(0,[z34,z2,z3,z5,z194,z6]),(0,[z980,z2,z3,z4,z5,z6]),(0,[z1,z11,z2,z4,z361,z6]),(0,[z34,z1,z2,z218,z5,z6]),(0,[z2,z981,z3,z4,z5,z6])],[(0,[z1,z2,z982,z4,z5,z6]),(0,[z20,z2,z4,z5,z251,z6]),(0,[z337,z1,z2,z3,z42,z5]),(0,[z1,z2,z43,z480,z5,z6])],[(0,[z1,z2,z983,z4,z5,z6]),(0,[z1,z2,z984,z4,z5,z6])],[(0,[z985,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z986,z5,z6]),(0,[z142,z2,z3,z56,z5,z6])],[(0,[z74,z2,z489,z105,z5,z6]),(0,[z74,z34,z2,z15,z5,z6]),(0,[z1,z987,z2,z4,z5,z6]),(0,[z988,z2,z3,z4,z5,z6]),(0,[z1,z2,z989,z4,z5,z6])],[(0,[z1,z2,z457,z66,z5,z6]),(0,[z1,z362,z70,z2,z3,z6]),(0,[z34,z396,z11,z2,z5,z6]),(0,[z1,z2,z5,z72,z6,z219])],[(0,[z590,z20,z2,z3,z5,z6]),(0,[z1,z2,z4,z5,z6,z990]),(0,[z1,z2,z3,z991,z5,z6]),(0,[z1,z2,z97,z256,z5,z48])],[(0,[z1,z11,z2,z734,z4,z6]),(0,[z1,z2,z992,z5,z48,z6])],[(0,[z558,z20,z3,z4,z5,z6]),(0,[z447,z2,z3,z42,z5,z6]),(0,[z183,z2,z4,z5,z72,z6]),(0,[z621,z1,z2,z4,z118,z6])],[(0,[z1,z11,z957,z2,z4,z6]),(0,[z1,z2,z5,z72,z6,z223]),(0,[z1,z16,z2,z4,z118,z72]),(0,[z34,z1,z2,z3,z993,z6])],[(0,[z20,z2,z994,z4,z5,z6]),(0,[z1,z2,z995,z4,z5,z6]),(0,[z1,z2,z4,z996,z5,z6]),(0,[z34,z1,z175,z2,z5,z6]),(0,[z34,z77,z1,z16,z2,z5]),(0,[z343,z1,z38,z2,z4,z6]),(0,[z1,z2,z3,z4,z14,z380])],[(0,[z394,z1,z16,z2,z4,z5]),(0,[z1,z2,z87,z4,z5,z6]),(0,[z1,z2,z3,z997,z5,z6])],[(0,[z1,z38,z2,z734,z4,z6]),(0,[z1,z11,z2,z998,z5,z6]),(0,[z999,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z1000,z5,z6])],[(0,[z96,z2,z3,z4,z5,z6]),(0,[z1001,z1,z36,z2,z3,z5]),(0,[z1,z2,z4,z5,z1002,z6])],[]],
   [[(0,[z74,z36,z2,z3,z4,z5]),(0,[z1,z2,z4,z5,z72,z6]),(0,[z1,z2,z3,z5,z1003,z6]),(0,[z1,z11,z2,z4,z246,z6]),(0,[z1,z2,z110,z5,z525,z6])],[(0,[z74,z16,z54,z2,z4,z5]),(0,[z1,z11,z2,z66,z5,z6])],[(0,[z74,z2,z41,z3,z4,z6]),(0,[z19,z11,z20,z4,z5,z6]),(0,[z590,z1,z2,z3,z137,z6]),(0,[z862,z1,z2,z4,z246,z6])],[(0,[z50,z3,z4,z5,z13,z82]),(0,[z1,z2,z4,z118,z5,z6])],[(0,[z74,z483,z3,z4,z5,z6]),(0,[z1004,z1,z16,z2,z5,z6])],[(0,[z74,z3,z4,z5,z63,z6]),(0,[z34,z1,z2,z3,z5,z440]),(0,[z1,z204,z2,z461,z5,z6]),(0,[z272,z1,z2,z520,z5,z6])],[(0,[z47,z1,z2,z117,z5,z6]),(0,[z1,z2,z4,z1005,z5,z6]),(1,[z1,z2,z3,z4,z932])],[(0,[z245,z36,z2,z3,z4,z5]),(0,[z1,z2,z3,z1006,z5,z6]),(0,[z67,z1,z3,z4,z174,z5])],[(0,[z1,z11,z2,z105,z5,z6]),(0,[z19,z3,z4,z5,z6,z421]),(0,[z1007,z1,z2,z3,z5,z6])],[(0,[z1,z395,z16,z2,z4,z6]),(0,[z1,z38,z3,z630,z4,z6]),(0,[z1,z2,z3,z882,z5,z6]),(0,[z1,z2,z195,z5,z72,z6])],[(0,[z158,z1,z2,z4,z118,z6]),(0,[z758,z2,z3,z4,z5,z6])],[(0,[z1,z2,z117,z42,z5,z6]),(0,[z265,z2,z3,z5,z6,z104])],[(0,[z74,z3,z4,z5,z6,z490]),(0,[z1,z124,z2,z677,z5,z6]),(0,[z142,z2,z3,z85,z5,z6]),(0,[z34,z31,z2,z3,z5,z6])],[(0,[z1008,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1009,z5]),(0,[z1,z11,z2,z4,z171,z5]),(0,[z1,z54,z2,z3,z195,z5]),(0,[z1,z2,z1010,z15,z5,z6]),(0,[z1,z2,z4,z5,z1011,z6])],[(0,[z74,z2,z3,z1012,z5,z6]),(0,[z1,z2,z1013,z4,z5,z6]),(0,[z1,z2,z1014,z4,z5,z6]),(0,[z1,z2,z4,z118,z48,z6]),(0,[z2,z165,z212,z4,z5,z6]),(0,[z67,z1,z3,z4,z79,z6])],[(0,[z1,z2,z198,z5,z48,z6]),(0,[z1,z2,z398,z15,z5,z6])],[(0,[z25,z1,z3,z4,z356,z6]),(0,[z343,z1015,z2,z4,z5,z6]),(0,[z214,z2,z4,z5,z6,z229])],[(0,[z1,z11,z499,z2,z4,z6]),(0,[z1,z2,z3,z100,z757,z6])],[(0,[z481,z20,z3,z4,z5,z6]),(0,[z20,z2,z3,z4,z1016,z6]),(0,[z20,z2,z457,z4,z5,z6]),(0,[z2,z3,z870,z44,z5,z6]),(0,[z1017,z1,z2,z3,z4,z5]),(0,[z1,z11,z2,z48,z6,z28])],[(0,[z1,z2,z1018,z4,z5,z6]),(0,[z1,z2,z3,z1019,z5,z6]),(0,[z362,z2,z379,z3,z5,z6]),(0,[z343,z1,z2,z5,z48,z6])],[(0,[z20,z2,z4,z5,z99,z6]),(0,[z86,z142,z2,z3,z5,z6]),(0,[z2,z1020,z3,z4,z5,z6]),(0,[z34,z1,z2,z222,z5,z6])],[(0,[z584,z1,z16,z2,z4,z5]),(0,[z1,z38,z2,z3,z4,z171]),(0,[z1021,z2,z3,z4,z5,z6]),(0,[z2,z3,z5,z6,z13,z223]),(0,[z1,z2,z242,z4,z118,z72])],[(0,[z1,z2,z3,z174,z79,z48])],[(0,[z1,z2,z3,z1022,z5,z6])],[(0,[z1,z2,z215,z4,z15,z5])],[(0,[z62,z20,z71,z4,z5,z6]),(0,[z343,z1,z2,z4,z174,z6]),(0,[z1,z2,z370,z4,z174,z79])],[(0,[z590,z1,z2,z3,z5,z6]),(0,[z396,z2,z3,z390,z5,z6]),(0,[z1,z2,z662,z4,z15,z6])],[(0,[z158,z11,z2,z4,z116,z6])],[(0,[z1,z2,z1023,z4,z5,z6]),(0,[z1,z2,z3,z61,z5,z6]),(0,[z1,z2,z3,z4,z5,z1024]),(0,[z1,z2,z3,z4,z1025,z6]),(0,[z1,z2,z4,z1026,z5,z6]),(0,[z343,z1,z2,z4,z118,z6])],[(0,[z1027,z2,z3,z4,z5,z6])],[(0,[z20,z580,z3,z4,z5,z6]),(0,[z109,z2,z4,z15,z136,z6]),(0,[z70,z2,z379,z3,z4,z6])],[(0,[z1,z2,z4,z5,z1028,z6]),(0,[z1029,z2,z3,z5,z48,z6])]],
   [[(0,[z74,z2,z117,z4,z5,z6]),(0,[z74,z2,z4,z118,z72,z6]),(0,[z1,z2,z3,z5,z6,z1030]),(0,[z25,z1,z3,z4,z380,z6]),(0,[z1,z2,z97,z4,z5,z89]),(0,[z1,z2,z3,z143,z5,z6])],[(0,[z20,z68,z84,z4,z5,z6]),(0,[z2,z3,z4,z5,z144,z527]),(0,[z1,z2,z1031,z4,z5,z6]),(0,[z1,z2,z3,z188,z526,z5])],[(0,[z1,z2,z489,z105,z5,z6]),(0,[z34,z1,z16,z2,z5,z72]),(0,[z1,z2,z4,z764,z72,z6])],[(0,[z109,z2,z3,z4,z448,z6]),(0,[z1,z11,z2,z6,z262,z28]),(0,[z1032,z2,z3,z5,z48,z6])],[(0,[z74,z20,z3,z213,z5,z6]),(0,[z1,z2,z4,z1033,z5,z6]),(0,[z1,z2,z4,z5,z72,z849])],[(0,[z1,z2,z313,z110,z5,z6]),(0,[z109,z1,z2,z4,z118,z6]),(0,[z1,z2,z4,z1034,z5,z6]),(0,[z1,z2,z4,z1035,z5,z6]),(0,[z343,z1,z54,z2,z4,z5]),(0,[z343,z1,z2,z4,z5,z428]),(0,[z1,z11,z2,z126,z48,z6]),(0,[z1,z2,z3,z14,z262,z28])],[(0,[z1,z11,z2,z4,z190,z6]),(0,[z20,z2,z3,z4,z246,z6]),(0,[z268,z2,z3,z216,z4,z6]),(0,[z1,z1036,z54,z2,z4,z6]),(0,[z1,z2,z3,z1037,z5,z6]),(0,[z1,z2,z338,z5,z72,z6])],[(0,[z50,z74,z198,z4,z5,z6]),(0,[z74,z2,z443,z4,z5,z6]),(0,[z268,z2,z3,z5,z48,z6]),(0,[z1,z2,z915,z4,z5,z6]),(0,[z1038,z1,z2,z3,z4,z6])],[(0,[z34,z20,z54,z2,z3,z5])],[(0,[z2,z222,z4,z434,z5,z6]),(0,[z1,z2,z43,z729,z5,z6]),(0,[z1,z11,z2,z174,z143,z6])],[(0,[z19,z20,z3,z4,z5,z6]),(0,[z1,z11,z2,z4,z199,z6]),(0,[z47,z1,z3,z216,z85,z6]),(0,[z1,z2,z4,z1039,z5,z6])],[(0,[z74,z451,z3,z4,z5,z6]),(0,[z183,z2,z3,z4,z5,z6]),(0,[z11,z20,z2,z4,z126,z6]),(0,[z34,z1,z11,z2,z5,z161]),(0,[z1,z2,z4,z864,z72,z6]),(0,[z1,z2,z1040,z4,z5,z6]),(0,[z58,z396,z2,z3,z5,z6]),(0,[z1,z2,z211,z5,z224,z6])],[(0,[z74,z2,z1041,z4,z5,z6]),(0,[z1,z54,z412,z3,z4,z5])],[(0,[z1,z11,z2,z4,z567,z6]),(0,[z1042,z2,z3,z4,z5,z6]),(0,[z170,z1,z2,z5,z442,z6]),(0,[z1,z2,z3,z1043,z5,z6])],[(0,[z20,z2,z3,z105,z5,z6]),(0,[z1,z2,z4,z5,z6,z1044]),(0,[z1,z11,z4,z5,z6,z287])],[(0,[z50,z1,z4,z5,z442,z82])],[(0,[z1,z16,z4,z5,z6,z220]),(0,[z1,z2,z4,z118,z6,z28])],[(0,[z74,z1,z2,z4,z118,z6])],[],[(0,[z20,z2,z3,z4,z171,z5]),(0,[z245,z2,z83,z4,z5,z6]),(0,[z1,z16,z2,z57,z5,z6]),(0,[z1,z11,z2,z4,z1045,z6]),(0,[z1046,z1,z2,z4,z5,z6])],[(0,[z20,z768,z3,z4,z5,z6]),(0,[z60,z2,z710,z4,z5,z6]),(0,[z1,z2,z215,z249,z3,z4]),(0,[z47,z3,z434,z85,z5,z6]),(0,[z1,z2,z366,z5,z48,z6])],[(0,[z81,z2,z4,z5,z442,z6])],[(0,[z1,z11,z2,z4,z217,z6]),(0,[z1,z1047,z2,z3,z5,z6]),(0,[z343,z1,z2,z4,z333,z6]),(0,[z9,z1,z2,z4,z118,z6])],[(0,[z74,z140,z3,z4,z5,z6]),(0,[z1,z2,z55,z69,z5,z6])],[(0,[z74,z16,z252,z4,z5,z6]),(0,[z1,z2,z1048,z4,z5,z6]),(0,[z2,z3,z4,z116,z838,z6]),(0,[z1,z2,z3,z1049,z5,z6]),(0,[z81,z2,z3,z5,z48,z6])],[(0,[z1050,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z232,z48,z6]),(0,[z1,z2,z3,z146,z113,z6])],[(0,[z74,z2,z1051,z4,z5,z6]),(0,[z74,z544,z3,z4,z5,z6]),(0,[z578,z20,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1052])],[(0,[z1,z2,z3,z1012,z5,z6]),(0,[z1,z2,z4,z1053,z5,z6]),(0,[z1,z2,z4,z137,z15,z6]),(0,[z1,z11,z2,z4,z6,z229])],[(0,[z1,z38,z3,z4,z484,z6]),(0,[z1,z2,z4,z1054,z5,z6])],[(0,[z74,z2,z176,z4,z5,z6]),(0,[z109,z11,z2,z4,z44,z6]),(0,[z1,z3,z4,z5,z6,z1055]),(0,[z1,z175,z2,z4,z365,z6]),(0,[z1,z38,z2,z3,z180,z6])],[(0,[z76,z2,z3,z4,z5,z727]),(0,[z1,z11,z2,z4,z14,z28]),(0,[z1,z2,z3,z414,z17,z6]),(0,[z1,z2,z3,z181,z5,z48])],[(0,[z74,z718,z2,z3,z4,z6]),(0,[z1,z2,z1056,z4,z5,z6]),(0,[z1,z2,z1057,z4,z5,z6]),(0,[z1,z2,z3,z4,z757,z6])]],
   [[(0,[z1,z2,z249,z3,z48,z6]),(0,[z1,z2,z1057,z4,z200,z5]),(0,[z1,z2,z4,z188,z93,z5]),(0,[z96,z16,z2,z4,z5,z6]),(0,[z1,z2,z242,z4,z118,z6])],[(0,[z1,z36,z2,z3,z5,z48])],[(0,[z183,z2,z3,z1058,z5,z6]),(0,[z31,z2,z3,z5,z48,z6]),(0,[z34,z142,z2,z15,z5,z6]),(0,[z1,z2,z4,z15,z101,z6])],[(0,[z1,z2,z845,z15,z5,z6]),(0,[z1,z2,z3,z174,z143,z79])],[(0,[z34,z1,z2,z3,z5,z438]),(0,[z34,z1,z2,z212,z5,z6])],[(0,[z74,z2,z489,z5,z48,z6]),(0,[z1,z2,z1059,z4,z5,z6])],[(1,[z2,z710,z4,z5,z6]),(0,[z1,z11,z299,z2,z4,z6]),(0,[z1,z175,z2,z5,z48,z6]),(0,[z1,z38,z2,z166,z4,z6]),(0,[z1,z2,z5,z48,z6,z160])],[(0,[z1,z2,z15,z5,z6,z436]),(0,[z1,z11,z2,z4,z6,z244]),(0,[z1,z2,z3,z5,z48,z611])],[(0,[z2,z3,z1060,z4,z5,z6]),(0,[z1,z11,z38,z4,z32,z6]),(0,[z1,z1061,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z897]),(0,[z1,z2,z1062,z4,z5,z6]),(0,[z1,z11,z2,z526,z5,z6]),(0,[z1,z2,z1063,z4,z5,z6])],[(1,[z1,z1036,z2,z4,z6])],[(0,[z182,z20,z3,z4,z5,z6]),(0,[z1,z2,z1064,z4,z5,z6]),(0,[z34,z1,z2,z242,z5,z72])],[(0,[z74,z2,z166,z4,z5,z6]),(0,[z1,z2,z3,z1065,z5,z6]),(0,[z34,z1,z2,z3,z5,z508])],[(0,[z1,z2,z457,z5,z48,z6]),(0,[z2,z215,z379,z3,z4,z5]),(0,[z1,z11,z2,z4,z257,z6]),(0,[z1,z11,z466,z2,z4,z6]),(0,[z1,z2,z4,z174,z79,z72])],[(1,[z768,z3,z4,z5,z6]),(0,[z1,z395,z2,z84,z4,z6]),(0,[z642,z2,z3,z44,z5,z6]),(0,[z1,z2,z3,z4,z1066,z6]),(0,[z1,z3,z4,z5,z6,z1067])],[(0,[z1,z11,z2,z4,z365,z6]),(0,[z2,z3,z4,z1068,z5,z6]),(0,[z1,z2,z4,z5,z1069,z6]),(0,[z396,z142,z2,z3,z5,z6])],[(0,[z2,z489,z8,z4,z5,z6]),(0,[z1,z16,z2,z725,z4,z5])],[(0,[z221,z2,z3,z44,z5,z6])],[],[(0,[z1,z2,z1070,z3,z4,z6]),(0,[z20,z3,z4,z5,z6,z220]),(0,[z268,z2,z4,z15,z5,z6])],[(0,[z74,z2,z215,z3,z4,z5]),(0,[z1,z90,z3,z85,z5,z6]),(0,[z1,z11,z2,z4,z184,z6])],[(0,[z2,z3,z4,z134,z5,z6]),(0,[z20,z2,z3,z1071,z5,z6]),(0,[z2,z3,z4,z137,z144,z6]),(0,[z1,z2,z4,z1072,z5,z6]),(0,[z1073,z2,z4,z5,z72,z6]),(0,[z2,z3,z4,z5,z1074,z6])],[(0,[z74,z2,z4,z93,z5,z6]),(0,[z74,z124,z2,z69,z5,z6]),(0,[z182,z1,z3,z4,z137,z6]),(0,[z1,z1075,z2,z4,z5,z6]),(0,[z1076,z1,z2,z4,z5,z6]),(0,[z1,z1077,z2,z4,z5,z6])],[(1,[z2,z3,z4,z5,z727]),(0,[z1,z2,z4,z118,z144,z6]),(0,[z1,z16,z2,z112,z5,z6]),(0,[z1,z2,z1078,z4,z5,z6])],[(0,[z573,z20,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1079,z6]),(0,[z1,z11,z2,z5,z48,z6]),(0,[z34,z1,z16,z2,z5,z48]),(0,[z1,z2,z3,z398,z14,z28]),(0,[z1,z2,z3,z4,z14,z932])],[(0,[z74,z2,z222,z4,z5,z6]),(0,[z145,z2,z392,z4,z5,z6]),(0,[z2,z3,z477,z44,z5,z6]),(0,[z1,z2,z10,z189,z5,z6]),(0,[z1,z2,z3,z5,z1080,z6]),(0,[z1,z2,z872,z4,z5,z6])],[(0,[z74,z920,z2,z3,z5,z6]),(0,[z20,z2,z530,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1081]),(0,[z444,z1,z596,z4,z5,z6])],[(0,[z1,z2,z1082,z4,z5,z6]),(0,[z120,z2,z3,z4,z631,z6]),(0,[z34,z76,z2,z3,z5,z163]),(0,[z1,z12,z3,z92,z5,z6]),(0,[z34,z1,z2,z418,z5,z6])],[(0,[z1,z2,z215,z115,z4,z5]),(0,[z1,z1083,z2,z4,z5,z6]),(0,[z170,z1,z2,z15,z5,z6]),(0,[z1,z2,z110,z5,z619,z6])],[],[(0,[z1,z2,z866,z4,z5,z6]),(0,[z2,z3,z1084,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1085]),(0,[z25,z1,z2,z3,z4,z171])],[(0,[z74,z2,z3,z5,z6,z219]),(0,[z1,z2,z3,z100,z6,z53])]],
   [[(0,[z1,z2,z3,z1086,z5,z6]),(0,[z245,z2,z4,z5,z72,z6])],[(0,[z1,z2,z1087,z4,z5,z6]),(0,[z2,z3,z4,z5,z144,z727])],[(0,[z1,z2,z4,z1088,z5,z6]),(0,[z1,z16,z2,z143,z5,z6])],[(0,[z74,z2,z3,z5,z6,z223]),(0,[z1,z362,z68,z2,z5,z6]),(0,[z1,z11,z2,z548,z5,z6])],[(0,[z20,z2,z3,z4,z14,z28]),(0,[z1089,z1,z2,z3,z5,z6]),(0,[z34,z403,z2,z3,z5,z6]),(0,[z81,z2,z4,z15,z5,z6]),(0,[z2,z3,z1090,z4,z5,z6]),(0,[z1,z2,z1091,z5,z48,z6])],[(0,[z1,z2,z1092,z4,z5,z6])],[(0,[z1,z2,z3,z1093,z5,z6]),(0,[z1,z11,z2,z4,z6,z301])],[(0,[z1,z3,z4,z365,z6,z220])],[(0,[z50,z74,z3,z4,z5,z560]),(0,[z1,z2,z1094,z3,z5,z6]),(0,[z1,z2,z15,z5,z795,z6]),(0,[z1,z2,z4,z95,z15,z6])],[(0,[z74,z718,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z1095,z5]),(0,[z1,z2,z4,z118,z23,z6]),(0,[z1,z2,z1096,z4,z5,z6])],[(0,[z2,z3,z213,z5,z6,z560]),(0,[z2,z3,z213,z116,z5,z6]),(0,[z34,z1,z16,z54,z2,z5]),(0,[z1097,z2,z3,z4,z5,z6]),(0,[z142,z2,z3,z5,z48,z6])],[(0,[z74,z2,z4,z256,z5,z6]),(0,[z1,z2,z3,z4,z1098,z6]),(0,[z1,z16,z2,z215,z4,z5]),(0,[z2,z3,z5,z48,z6,z13]),(0,[z2,z3,z4,z1099,z5,z6])],[(0,[z74,z2,z3,z180,z5,z6]),(0,[z1,z718,z2,z3,z4,z6]),(0,[z1,z2,z4,z5,z6,z1100]),(0,[z47,z337,z1,z2,z3,z5]),(0,[z34,z1,z54,z2,z209,z5]),(0,[z1,z2,z4,z218,z5,z89])],[(0,[z74,z2,z3,z4,z1101,z6]),(0,[z1,z16,z2,z4,z5,z575]),(0,[z20,z2,z3,z4,z798,z6]),(0,[z20,z2,z3,z4,z6,z244]),(0,[z1,z2,z3,z4,z1102,z6]),(0,[z34,z1,z2,z5,z226,z6]),(0,[z183,z2,z3,z1103,z5,z6]),(0,[z183,z16,z2,z4,z5,z6]),(0,[z403,z2,z3,z526,z5,z6]),(0,[z50,z170,z1,z2,z3,z5]),(0,[z1104,z2,z3,z4,z5,z6])],[(0,[z182,z1,z3,z4,z5,z6]),(0,[z1,z2,z1105,z4,z5,z6]),(0,[z20,z2,z5,z72,z48,z6]),(0,[z31,z2,z4,z15,z5,z6]),(0,[z1,z2,z4,z14,z5,z89]),(0,[z1,z2,z4,z174,z79,z251])],[(0,[z20,z2,z3,z526,z5,z6]),(0,[z20,z2,z4,z5,z428,z6]),(0,[z1,z2,z3,z4,z891,z6]),(0,[z1,z51,z2,z419,z5,z6])],[(0,[z1106,z1,z2,z3,z5,z6]),(0,[z1107,z2,z4,z15,z5,z6])],[(0,[z1,z2,z3,z189,z5,z6]),(0,[z109,z2,z3,z4,z533,z6]),(0,[z1,z2,z3,z4,z993,z6]),(0,[z2,z3,z1108,z4,z5,z6]),(0,[z1,z2,z3,z231,z6,z53])],[(0,[z74,z2,z1109,z4,z5,z6]),(0,[z1,z2,z489,z5,z48,z6]),(0,[z1,z1110,z2,z3,z5,z6]),(0,[z25,z1,z297,z4,z26,z6])],[(0,[z74,z2,z10,z4,z5,z6]),(0,[z74,z2,z3,z4,z137,z6]),(0,[z1,z2,z5,z72,z6,z1111]),(0,[z214,z300,z2,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1112]),(0,[z34,z396,z2,z5,z72,z6])],[(0,[z74,z182,z3,z4,z5,z6]),(0,[z74,z34,z2,z5,z72,z6]),(0,[z853,z11,z2,z4,z5,z6]),(0,[z214,z11,z2,z4,z6,z28])],[(0,[z34,z1,z2,z72,z6,z244]),(0,[z67,z1,z3,z5,z48,z6])],[(0,[z1113,z1,z2,z3,z4,z5])],[(0,[z2,z3,z710,z4,z5,z6]),(0,[z337,z1,z11,z2,z4,z5]),(0,[z34,z1,z2,z133,z5,z6])],[(0,[z1,z11,z2,z4,z188,z5]),(0,[z1,z2,z3,z1114,z5,z6]),(0,[z50,z1,z3,z4,z439,z5]),(0,[z1,z2,z166,z4,z5,z6])],[(0,[z1,z2,z297,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z1115]),(0,[z369,z285,z2,z4,z5,z6]),(0,[z1,z2,z4,z118,z79,z6])],[(0,[z74,z3,z4,z5,z6,z287]),(0,[z20,z2,z4,z5,z442,z6]),(0,[z1,z2,z209,z5,z48,z6]),(0,[z1,z124,z531,z2,z5,z6]),(0,[z1,z11,z2,z4,z333,z6]),(0,[z1,z2,z4,z118,z361,z6])],[(0,[z1,z2,z3,z1116,z5,z6]),(0,[z1,z2,z3,z171,z5,z48]),(0,[z2,z3,z4,z5,z1117,z6]),(0,[z2,z3,z5,z48,z6,z966])],[(0,[z74,z2,z4,z1118,z5,z6]),(0,[z1,z2,z92,z4,z118,z6]),(1,[z67,z1,z11,z4,z6])],[(0,[z74,z34,z2,z3,z5,z6]),(0,[z1,z2,z1119,z4,z5,z6]),(0,[z34,z1,z479,z2,z5,z6]),(0,[z1,z2,z4,z5,z6,z1120]),(0,[z11,z1121,z2,z4,z5,z6]),(0,[z34,z1,z2,z4,z5,z89]),(0,[z1,z2,z1122,z3,z4,z6])],[(0,[z1,z2,z3,z213,z5,z6]),(0,[z1,z2,z4,z5,z1123,z6]),(0,[z1,z2,z4,z1124,z5,z6]),(0,[z1,z2,z4,z5,z89,z151])]],
   [[(0,[z1,z2,z1125,z4,z5,z6]),(0,[z1,z787,z84,z4,z5,z6]),(0,[z1126,z2,z3,z4,z5,z6])],[(0,[z50,z74,z3,z105,z5,z6]),(0,[z60,z2,z83,z517,z5,z6]),(0,[z1,z2,z215,z3,z4,z5])],[(0,[z1,z124,z395,z2,z4,z6]),(0,[z1,z2,z3,z4,z1127,z6]),(0,[z1,z300,z2,z5,z6,z262])],[(0,[z20,z2,z4,z829,z5,z6]),(0,[z1,z300,z2,z5,z48,z6])],[(0,[z341,z2,z3,z4,z5,z192])],[(0,[z34,z77,z2,z3,z5,z144]),(0,[z1,z2,z4,z5,z1128,z6]),(0,[z817,z1,z11,z2,z5,z6])],[(0,[z50,z74,z16,z3,z4,z5]),(0,[z25,z1,z2,z3,z180,z6])],[(0,[z1,z2,z4,z5,z6,z1129]),(0,[z1,z2,z4,z15,z230,z6]),(0,[z1,z2,z4,z15,z5,z1130])],[(0,[z34,z1,z2,z215,z3,z5]),(0,[z1,z54,z2,z4,z118,z6])],[(0,[z74,z2,z4,z5,z89,z6]),(0,[z47,z1,z452,z3,z5,z6]),(0,[z1,z16,z12,z92,z5,z6]),(0,[z1,z1131,z2,z4,z5,z6]),(0,[z2,z3,z1132,z4,z5,z6])],[(0,[z50,z74,z489,z4,z5,z6]),(0,[z2,z3,z4,z5,z1133,z6])],[(0,[z74,z2,z3,z4,z5,z6]),(0,[z1001,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z5,z89,z72])],[(0,[z74,z2,z3,z4,z200,z5]),(0,[z34,z11,z20,z2,z5,z6]),(0,[z1,z11,z2,z146,z100,z6]),(0,[z1,z2,z4,z174,z15,z79])],[(0,[z25,z20,z3,z4,z26,z6]),(0,[z86,z2,z3,z870,z5,z6]),(0,[z2,z3,z390,z44,z5,z6]),(0,[z1,z124,z2,z5,z224,z6])],[(0,[z1,z2,z3,z1134,z5,z6]),(0,[z11,z20,z2,z4,z15,z6])],[(0,[z25,z1,z2,z166,z4,z6]),(0,[z1,z2,z4,z1135,z5,z6])],[],[(0,[z25,z1,z3,z180,z26,z6]),(0,[z1,z2,z4,z5,z72,z508])],[(0,[z74,z3,z4,z5,z634,z6]),(0,[z245,z2,z3,z4,z5,z6]),(0,[z109,z65,z11,z2,z4,z6]),(0,[z1,z2,z4,z137,z72,z6])],[(0,[z65,z2,z42,z15,z5,z6]),(0,[z1,z2,z5,z89,z48,z6]),(0,[z2,z1136,z3,z4,z5,z6])],[(0,[z74,z16,z2,z213,z5,z6]),(0,[z1,z2,z3,z1137,z5,z6]),(0,[z585,z1,z11,z2,z4,z6]),(0,[z1138,z1,z2,z3,z5,z6])],[(0,[z74,z2,z4,z1139,z5,z6]),(0,[z1,z2,z3,z4,z1140,z6]),(0,[z1,z2,z215,z3,z5,z48]),(0,[z2,z4,z134,z15,z5,z6])],[(0,[z74,z2,z115,z4,z5,z6]),(0,[z1,z718,z2,z4,z5,z6]),(0,[z20,z2,z848,z4,z5,z6]),(0,[z1,z2,z4,z200,z1141,z5]),(0,[z1,z2,z3,z1142,z5,z6]),(0,[z1,z2,z110,z729,z5,z6]),(0,[z142,z2,z4,z15,z5,z6])],[(0,[z1,z2,z156,z4,z5,z6]),(0,[z1,z11,z2,z398,z5,z6]),(0,[z1,z405,z2,z4,z118,z6])],[(0,[z74,z2,z4,z5,z1143,z6]),(0,[z1,z2,z3,z4,z1144,z5]),(0,[z1,z362,z2,z176,z5,z6]),(0,[z1,z2,z923,z5,z48,z6])],[(0,[z74,z11,z2,z4,z126,z6]),(0,[z1,z2,z3,z4,z14,z491]),(0,[z1,z2,z3,z180,z5,z6]),(0,[z50,z34,z1,z3,z32,z5])],[(0,[z34,z1,z2,z176,z5,z6]),(0,[z268,z2,z117,z4,z5,z6]),(0,[z1,z2,z3,z232,z4,z6]),(0,[z1,z2,z4,z1045,z126,z6])],[(0,[z1,z2,z3,z5,z1145,z6]),(0,[z1,z1146,z3,z4,z5,z6])],[(0,[z1,z2,z232,z1147,z4,z6]),(0,[z1,z12,z3,z5,z6,z280])],[(0,[z74,z3,z5,z48,z63,z6]),(0,[z34,z1,z2,z198,z5,z6]),(0,[z68,z379,z84,z4,z5,z6]),(0,[z1,z11,z70,z2,z4,z6]),(0,[z403,z2,z3,z4,z188,z5]),(0,[z1,z2,z1148,z4,z5,z6]),(0,[z1,z2,z1149,z115,z4,z6])],[(0,[z553,z1,z16,z2,z4,z5]),(0,[z728,z2,z4,z5,z72,z6]),(0,[z1,z2,z1150,z5,z48,z6])],[(0,[z20,z2,z3,z4,z188,z5])]],
   [[(0,[z1,z2,z10,z4,z5,z6]),(0,[z2,z418,z4,z5,z6,z13]),(0,[z1151,z2,z3,z4,z5,z6]),(0,[z1,z1152,z2,z3,z5,z6]),(0,[z16,z1153,z2,z4,z5,z6]),(0,[z1154,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z880]),(0,[z67,z1,z2,z3,z4,z14])],[(0,[z1,z2,z249,z3,z4,z6]),(0,[z1,z36,z2,z4,z5,z72]),(0,[z403,z11,z2,z4,z5,z6]),(0,[z1,z1155,z2,z4,z5,z6]),(0,[z1,z54,z2,z443,z4,z5])],[(0,[z74,z343,z2,z4,z5,z6]),(0,[z74,z16,z2,z4,z5,z72]),(0,[z337,z1,z2,z3,z216,z4]),(0,[z67,z1,z4,z15,z5,z6])],[(0,[z1,z2,z4,z5,z1156,z6]),(0,[z1,z2,z1157,z4,z5,z6])],[(0,[z1,z3,z4,z5,z63,z478]),(0,[z1,z2,z249,z548,z3,z6]),(0,[z1,z2,z3,z816,z5,z6]),(0,[z1,z2,z4,z5,z849,z151])],[],[(0,[z74,z2,z3,z338,z5,z6]),(0,[z553,z1,z2,z3,z5,z48]),(0,[z50,z34,z396,z2,z3,z5])],[(0,[z11,z2,z379,z4,z5,z6]),(0,[z1,z11,z54,z4,z5,z63]),(0,[z34,z1,z2,z3,z5,z604]),(0,[z661,z1,z2,z3,z56,z6]),(0,[z1,z2,z3,z5,z880,z161])],[(0,[z1,z2,z3,z1158,z5,z6]),(0,[z1,z2,z3,z56,z757,z6]),(0,[z214,z2,z3,z5,z6,z262])],[(0,[z74,z2,z3,z56,z17,z6]),(0,[z1,z2,z4,z5,z72,z529]),(0,[z1,z479,z2,z5,z48,z6]),(0,[z34,z1,z2,z3,z5,z561]),(0,[z1,z11,z2,z4,z629,z6]),(0,[z34,z1,z2,z5,z72,z161]),(0,[z214,z2,z3,z5,z48,z6])],[(0,[z1,z2,z3,z375,z5,z6]),(0,[z142,z2,z3,z92,z5,z6])],[(0,[z227,z11,z2,z4,z5,z6])],[(0,[z74,z1159,z2,z4,z5,z6]),(0,[z1,z362,z2,z249,z3,z6])],[(0,[z1,z2,z3,z1160,z5,z6]),(0,[z60,z2,z83,z5,z48,z6])],[(0,[z50,z34,z1,z2,z15,z5]),(0,[z1,z2,z1161,z5,z72,z6])],[(0,[z1,z2,z4,z5,z6,z1162]),(0,[z34,z1,z2,z3,z5,z612])],[(0,[z175,z20,z2,z4,z5,z6]),(0,[z1,z2,z4,z1163,z5,z6]),(0,[z946,z1,z2,z4,z5,z6]),(0,[z1,z2,z1164,z4,z5,z6])],[(0,[z34,z1,z578,z2,z5,z6]),(0,[z1,z3,z398,z5,z6,z287])],[(0,[z20,z2,z3,z146,z100,z6]),(0,[z20,z3,z4,z5,z6,z373])],[(0,[z1,z1165,z2,z4,z5,z6]),(0,[z1,z16,z2,z189,z5,z6]),(0,[z1166,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z171,z5,z72]),(0,[z2,z3,z4,z1167,z5,z6])],[(0,[z1,z1168,z2,z4,z5,z6])],[(0,[z67,z1,z3,z398,z5,z6])],[(0,[z2,z3,z4,z838,z136,z6]),(0,[z1,z2,z4,z246,z442,z6])],[(0,[z74,z11,z2,z4,z174,z6]),(0,[z1,z2,z548,z15,z5,z6]),(0,[z801,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z1169,z171,z5]),(0,[z1,z2,z4,z230,z442,z6]),(0,[z34,z396,z2,z781,z5,z6]),(0,[z34,z1170,z2,z3,z5,z6])],[(0,[z109,z2,z3,z4,z556,z6]),(0,[z1,z2,z1171,z4,z5,z6])],[(0,[z77,z2,z3,z5,z144,z48]),(0,[z1,z2,z3,z246,z48,z6])],[(0,[z74,z4,z15,z5,z63,z6]),(0,[z1,z2,z752,z121,z4,z6]),(0,[z36,z2,z379,z3,z4,z5]),(0,[z343,z853,z2,z4,z5,z6]),(0,[z272,z142,z2,z3,z5,z6])],[(0,[z1,z2,z4,z5,z226,z6]),(0,[z889,z1,z2,z4,z5,z6]),(0,[z1172,z1,z2,z4,z5,z6])],[(0,[z74,z669,z3,z4,z5,z6]),(0,[z1,z2,z4,z1173,z5,z6]),(0,[z594,z11,z2,z4,z5,z6]),(0,[z25,z1,z4,z26,z72,z6])],[(0,[z20,z2,z3,z4,z890,z6]),(0,[z20,z2,z3,z398,z5,z6]),(0,[z1,z1174,z2,z4,z5,z6]),(0,[z2,z1175,z3,z4,z5,z6])],[],[(0,[z1,z2,z3,z1176,z4,z6]),(0,[z1,z2,z4,z5,z1177,z6]),(0,[z396,z2,z3,z5,z48,z6])]],
   [[(0,[z74,z2,z198,z4,z5,z6]),(0,[z1,z1178,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1179,z6]),(0,[z1,z2,z4,z15,z1045,z6]),(0,[z523,z142,z2,z3,z5,z6])],[(0,[z1,z16,z2,z213,z5,z6])],[(0,[z1,z2,z4,z1139,z5,z6]),(0,[z1,z2,z4,z1180,z5,z6]),(0,[z1,z2,z3,z200,z5,z48]),(0,[z34,z1,z2,z3,z230,z6]),(0,[z1,z2,z1149,z3,z4,z6])],[(0,[z1,z2,z4,z5,z1181,z6]),(0,[z182,z3,z4,z5,z144,z6]),(1,[z1,z3,z4,z5,z724]),(0,[z1,z16,z2,z4,z5,z151])],[(0,[z1,z2,z3,z1182,z5,z6]),(0,[z1,z2,z4,z5,z6,z1183]),(0,[z1,z11,z2,z4,z703,z6]),(0,[z1,z11,z2,z398,z6,z28]),(0,[z1,z467,z2,z15,z5,z6]),(0,[z1,z2,z4,z118,z224,z6])],[(0,[z3,z4,z5,z63,z6,z1112]),(0,[z1,z2,z4,z5,z1143,z6]),(0,[z74,z2,z3,z390,z5,z6]),(0,[z182,z3,z4,z44,z5,z6]),(0,[z76,z109,z11,z2,z4,z6]),(0,[z109,z11,z285,z2,z4,z6]),(0,[z1,z2,z4,z5,z1184,z6]),(0,[z1,z2,z3,z4,z1185,z6]),(0,[z1,z2,z4,z1186,z5,z6])],[],[(0,[z74,z2,z212,z4,z5,z6]),(0,[z1,z70,z2,z4,z15,z6])],[(0,[z1,z2,z3,z303,z5,z48]),(0,[z1,z2,z390,z5,z72,z6]),(0,[z2,z1187,z3,z4,z5,z6])],[(0,[z1,z2,z1188,z4,z5,z6]),(0,[z1,z2,z4,z5,z1189,z6]),(0,[z54,z3,z4,z5,z63,z421]),(0,[z34,z1,z54,z2,z15,z5]),(0,[z1190,z2,z3,z4,z5,z6])],[(0,[z2,z1191,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z1192,z6]),(0,[z158,z2,z3,z4,z652,z6]),(0,[z25,z1,z11,z4,z26,z6]),(0,[z1,z38,z2,z4,z428,z6]),(0,[z67,z1,z16,z4,z5,z6])],[(0,[z11,z2,z4,z5,z194,z6]),(0,[z1,z16,z2,z1122,z4,z6]),(0,[z1,z2,z146,z212,z100,z6]),(0,[z34,z142,z2,z3,z5,z6])],[(0,[z1,z2,z4,z5,z1193,z6])],[(0,[z395,z20,z2,z3,z4,z6]),(0,[z1,z2,z242,z112,z5,z72])],[(0,[z50,z19,z1,z16,z4,z5]),(0,[z343,z20,z2,z4,z5,z6]),(0,[z1194,z2,z3,z4,z5,z6])],[(0,[z74,z2,z3,z1195,z5,z6]),(0,[z1,z2,z3,z1196,z5,z6]),(0,[z1,z2,z4,z5,z1197,z6]),(0,[z315,z1,z395,z2,z4,z6]),(0,[z86,z2,z3,z44,z5,z6]),(0,[z1,z68,z452,z4,z5,z6]),(0,[z2,z1198,z3,z4,z5,z6])],[(0,[z74,z2,z133,z4,z5,z6]),(0,[z1,z2,z3,z4,z1199,z6]),(0,[z109,z2,z3,z4,z136,z6]),(0,[z1,z1200,z2,z3,z5,z6])],[(0,[z50,z74,z3,z5,z48,z6]),(0,[z74,z2,z4,z5,z6,z229]),(0,[z74,z2,z3,z4,z174,z79]),(0,[z1,z16,z2,z384,z4,z5]),(0,[z1,z2,z3,z4,z174,z428]),(0,[z1,z2,z4,z118,z6,z244])],[],[(0,[z74,z2,z15,z5,z48,z6]),(0,[z2,z548,z379,z3,z5,z6]),(0,[z268,z2,z222,z4,z5,z6]),(0,[z227,z2,z3,z907,z5,z6])],[(0,[z74,z2,z3,z5,z1201,z6]),(0,[z245,z16,z2,z4,z5,z6]),(0,[z34,z2,z3,z434,z5,z6]),(0,[z658,z34,z1,z2,z3,z5]),(0,[z1,z2,z5,z1193,z48,z6])],[(0,[z34,z142,z54,z2,z3,z5]),(0,[z214,z2,z4,z15,z5,z6])],[(0,[z1,z2,z3,z4,z1202,z5]),(0,[z1,z2,z992,z4,z5,z6]),(0,[z34,z142,z2,z3,z5,z48])],[(0,[z1,z2,z1203,z3,z5,z6]),(0,[z111,z376,z2,z4,z5,z6]),(0,[z34,z142,z16,z2,z5,z6])],[(0,[z1,z2,z3,z4,z1204,z6]),(0,[z1,z2,z3,z1205,z5,z6]),(0,[z20,z2,z4,z5,z6,z160]),(0,[z1,z2,z4,z5,z6,z1206])],[(0,[z1,z2,z3,z5,z1207,z6]),(0,[z353,z2,z83,z4,z5,z6]),(0,[z1,z3,z5,z6,z436,z220]),(0,[z1,z2,z43,z176,z5,z6])],[(0,[z74,z1208,z2,z4,z5,z6]),(0,[z1,z2,z3,z1161,z5,z6]),(0,[z1,z2,z3,z1209,z5,z6]),(0,[z34,z1126,z2,z3,z5,z6])],[],[(0,[z290,z2,z3,z4,z354,z6]),(0,[z2,z3,z213,z5,z6,z163]),(0,[z74,z2,z4,z187,z5,z6]),(0,[z1,z2,z4,z15,z365,z6]),(0,[z1,z16,z2,z232,z4,z6]),(0,[z170,z1,z2,z5,z72,z6]),(0,[z1,z2,z3,z902,z5,z6]),(0,[z510,z1,z11,z2,z4,z6]),(0,[z1,z2,z4,z15,z5,z1210]),(0,[z1,z2,z3,z5,z48,z880]),(0,[z1,z1211,z2,z5,z48,z6])],[(0,[z1,z2,z5,z226,z48,z6]),(0,[z2,z165,z4,z15,z5,z6]),(0,[z1,z2,z1212,z4,z5,z6]),(0,[z1,z1213,z2,z4,z5,z6])],[(0,[z74,z2,z4,z5,z251,z6]),(0,[z20,z2,z4,z191,z5,z6]),(0,[z1,z2,z3,z5,z6,z1214]),(0,[z2,z710,z8,z4,z5,z6]),(0,[z537,z1,z11,z2,z4,z6]),(0,[z50,z1,z4,z5,z72,z82]),(0,[z1,z2,z242,z4,z72,z244])],[(0,[z1,z2,z1215,z4,z5,z6])]],
   [[(0,[z1,z175,z4,z5,z6,z220]),(0,[z2,z4,z434,z5,z72,z6]),(0,[z594,z2,z1216,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z656])],[(0,[z1,z488,z84,z4,z5,z6])],[(0,[z7,z1,z2,z4,z118,z6]),(0,[z1,z2,z3,z4,z1217,z5]),(0,[z1218,z2,z3,z4,z5,z6]),(0,[z337,z2,z3,z4,z434,z5]),(0,[z50,z25,z1,z3,z4,z14]),(0,[z1,z2,z4,z1219,z72,z6])],[(0,[z653,z2,z3,z105,z5,z6]),(0,[z2,z3,z1220,z4,z5,z6]),(0,[z651,z1,z11,z2,z4,z6]),(0,[z1,z2,z3,z1221,z5,z6]),(0,[z67,z1,z27,z3,z4,z6])],[(0,[z74,z658,z3,z4,z5,z6]),(0,[z1,z2,z216,z222,z4,z6])],[(0,[z1,z2,z3,z1222,z5,z6]),(0,[z170,z1,z2,z3,z5,z6]),(0,[z1,z54,z2,z4,z191,z5])],[(0,[z2,z3,z4,z5,z6,z421]),(0,[z34,z245,z2,z3,z5,z6]),(0,[z1,z16,z2,z364,z5,z6]),(0,[z34,z1223,z2,z3,z5,z6])],[(0,[z1224,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1225]),(0,[z2,z3,z4,z5,z6,z963])],[(0,[z1,z2,z187,z5,z48,z6]),(0,[z1,z16,z2,z1226,z5,z6]),(0,[z34,z1,z16,z2,z5,z28]),(0,[z34,z1154,z2,z3,z5,z6])],[(0,[z77,z1,z2,z4,z118,z6]),(0,[z1,z2,z4,z1227,z5,z6])],[(0,[z1,z2,z3,z4,z864,z6]),(0,[z1,z2,z242,z4,z5,z72])],[(0,[z77,z2,z3,z375,z5,z144]),(0,[z396,z2,z4,z15,z5,z6]),(0,[z3,z4,z5,z6,z287,z1228])],[(0,[z74,z20,z3,z105,z5,z6]),(0,[z1,z395,z2,z71,z4,z6]),(0,[z1,z16,z2,z375,z5,z6]),(0,[z50,z1,z2,z4,z118,z6]),(0,[z1229,z2,z3,z4,z5,z6])],[(0,[z1,z2,z198,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z1230]),(0,[z1,z2,z364,z5,z72,z6]),(0,[z1,z16,z2,z195,z5,z6])],[(0,[z34,z1,z2,z3,z5,z676]),(0,[z1,z11,z2,z4,z587,z6]),(0,[z31,z2,z4,z5,z72,z6]),(0,[z50,z1,z2,z370,z4,z5]),(0,[z1,z2,z4,z5,z72,z561]),(0,[z343,z1,z2,z4,z191,z6]),(1,[z1,z2,z4,z1045,z6]),(0,[z1,z2,z4,z5,z1231,z6])],[(0,[z60,z2,z83,z61,z5,z6]),(0,[z65,z2,z3,z870,z5,z6]),(0,[z1,z362,z11,z2,z5,z6]),(0,[z1,z2,z3,z4,z1232,z6])],[(0,[z1,z2,z1233,z4,z5,z6]),(0,[z1234,z2,z3,z4,z5,z6])],[(0,[z109,z158,z11,z2,z4,z6]),(0,[z343,z1,z2,z4,z5,z6]),(0,[z259,z1,z368,z3,z5,z6])],[(0,[z1,z2,z3,z390,z5,z6]),(0,[z1,z11,z4,z5,z6,z220]),(0,[z2,z1235,z3,z4,z5,z6]),(0,[z1,z2,z4,z174,z5,z428])],[(0,[z1,z2,z1236,z4,z5,z6]),(0,[z1,z2,z3,z146,z516,z6]),(0,[z1237,z2,z3,z4,z5,z6])],[(0,[z34,z1,z2,z87,z5,z6]),(0,[z1,z2,z4,z1238,z5,z6]),(0,[z1,z1239,z2,z4,z5,z6]),(0,[z302,z1,z16,z2,z4,z5]),(0,[z1,z12,z92,z5,z72,z6])],[(0,[z74,z20,z489,z4,z5,z6]),(0,[z1,z2,z1240,z4,z5,z6]),(0,[z1,z2,z1241,z4,z5,z6]),(0,[z1,z2,z4,z1242,z5,z6]),(0,[z1,z2,z215,z4,z5,z72]),(0,[z1,z2,z110,z167,z5,z6]),(0,[z62,z1,z4,z401,z5,z6]),(0,[z1,z2,z1243,z4,z5,z6]),(0,[z1,z11,z2,z57,z5,z6])],[(0,[z353,z2,z3,z42,z5,z6]),(0,[z1,z2,z4,z5,z1045,z6])],[(0,[z74,z590,z2,z3,z5,z6]),(0,[z1244,z2,z3,z57,z5,z6]),(0,[z1,z1245,z2,z4,z5,z6])],[(0,[z1,z2,z4,z1246,z5,z6])],[(0,[z1,z2,z213,z15,z5,z6])],[(0,[z74,z11,z252,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z552]),(0,[z1,z2,z4,z1247,z5,z6]),(0,[z1,z2,z121,z375,z5,z6]),(0,[z1,z2,z3,z5,z48,z202]),(0,[z2,z1248,z3,z4,z5,z6]),(0,[z1,z2,z3,z146,z757,z6])],[(0,[z1,z2,z3,z4,z1249,z6]),(0,[z1153,z2,z3,z4,z5,z6]),(0,[z50,z34,z1,z54,z3,z5]),(0,[z1,z2,z350,z4,z15,z6]),(0,[z67,z3,z4,z5,z6,z348])],[(0,[z74,z11,z2,z4,z15,z6]),(0,[z1,z2,z332,z375,z5,z6]),(0,[z1,z2,z4,z1250,z5,z6])],[(0,[z50,z74,z4,z15,z5,z6]),(0,[z20,z2,z370,z4,z5,z6]),(0,[z1,z16,z2,z4,z5,z438]),(0,[z270,z1,z11,z2,z4,z6]),(0,[z1,z38,z4,z15,z32,z6]),(0,[z1029,z2,z3,z4,z5,z6])],[(0,[z74,z2,z457,z4,z5,z6]),(0,[z1,z2,z189,z5,z72,z6]),(0,[z16,z2,z379,z4,z5,z6]),(0,[z1,z2,z3,z5,z48,z207]),(0,[z1,z2,z4,z5,z6,z229]),(0,[z1251,z1,z3,z4,z5,z6])],[(0,[z1,z2,z4,z1252,z5,z6]),(0,[z1,z2,z216,z4,z72,z6]),(0,[z1,z2,z15,z5,z6,z262])]],
   [[(0,[z74,z2,z4,z5,z99,z6]),(0,[z77,z2,z3,z4,z5,z492]),(0,[z1,z2,z3,z1253,z4,z6]),(0,[z1,z2,z1254,z4,z5,z6]),(0,[z34,z1,z2,z3,z364,z5]),(0,[z1,z2,z3,z14,z48,z28])],[(0,[z1,z2,z3,z5,z1201,z6]),(0,[z1032,z2,z3,z4,z5,z6])],[(0,[z20,z660,z3,z4,z5,z6]),(0,[z1,z68,z249,z84,z4,z6]),(0,[z96,z11,z2,z4,z5,z6])],[(0,[z74,z70,z2,z3,z4,z6])],[(0,[z74,z107,z3,z4,z5,z6]),(0,[z1,z2,z4,z15,z417,z6])],[(0,[z268,z2,z3,z4,z5,z6]),(0,[z1,z11,z2,z4,z6,z491]),(0,[z1,z2,z242,z338,z5,z72])],[(0,[z1,z1255,z2,z4,z5,z6]),(0,[z268,z2,z3,z4,z200,z5]),(0,[z1,z2,z3,z232,z4,z200]),(0,[z1,z2,z4,z1124,z246,z6]),(0,[z227,z54,z3,z4,z5,z63]),(0,[z1256,z2,z3,z4,z5,z6]),(1,[z214,z11,z2,z4,z6])],[(0,[z1,z1208,z2,z4,z5,z6])],[(0,[z74,z2,z1070,z198,z4,z6]),(0,[z1,z362,z2,z8,z5,z6]),(0,[z86,z1,z2,z4,z118,z6]),(0,[z1,z2,z3,z1257,z5,z6])],[(0,[z1,z2,z4,z187,z5,z6])],[(0,[z74,z466,z3,z4,z5,z6]),(0,[z396,z2,z3,z44,z5,z6]),(0,[z1,z2,z3,z4,z1258,z6])],[(0,[z1,z2,z4,z5,z251,z6])],[],[(0,[z74,z68,z84,z4,z5,z6]),(0,[z7,z285,z2,z4,z5,z6]),(0,[z1,z2,z3,z1259,z5,z6]),(0,[z1,z2,z1260,z4,z5,z6]),(0,[z2,z3,z4,z5,z1261,z6]),(0,[z34,z396,z54,z2,z3,z5])],[(0,[z34,z396,z2,z3,z5,z48])],[(0,[z1,z2,z3,z5,z6,z1262]),(0,[z1,z1263,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1264]),(0,[z34,z396,z16,z2,z5,z6]),(0,[z33,z1,z2,z5,z6,z329])],[(0,[z34,z1,z2,z3,z545,z5]),(0,[z1,z54,z2,z3,z4,z246]),(0,[z142,z2,z43,z3,z5,z6]),(0,[z205,z1,z3,z5,z6,z280])],[(0,[z74,z2,z1265,z4,z5,z6]),(0,[z74,z3,z4,z135,z5,z6]),(0,[z1266,z1,z3,z4,z5,z6]),(0,[z76,z2,z4,z5,z226,z163]),(0,[z1,z38,z4,z32,z72,z6]),(1,[z34,z1,z2,z118,z6]),(0,[z1,z2,z1267,z4,z5,z6])],[(0,[z74,z2,z3,z4,z246,z6]),(0,[z109,z16,z2,z4,z136,z6]),(0,[z1,z2,z366,z4,z5,z6])],[(1,[z50,z74,z34,z3,z5]),(0,[z74,z2,z3,z66,z5,z6]),(0,[z20,z488,z3,z4,z5,z6]),(0,[z1,z70,z2,z83,z4,z6]),(0,[z158,z2,z3,z189,z116,z6]),(0,[z34,z1,z2,z15,z5,z301]),(0,[z1,z2,z3,z5,z757,z6])],[(0,[z245,z68,z84,z4,z5,z6]),(0,[z25,z1,z3,z4,z171,z26]),(0,[z1,z351,z2,z4,z5,z428]),(0,[z1,z2,z361,z5,z48,z6])],[(0,[z34,z20,z2,z3,z5,z161]),(0,[z1,z1268,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1269]),(0,[z1,z2,z4,z188,z15,z5]),(0,[z34,z1,z2,z874,z3,z5])],[(0,[z81,z2,z3,z4,z5,z6]),(0,[z214,z2,z27,z3,z4,z6]),(0,[z1,z2,z5,z48,z6,z1120])],[(0,[z183,z2,z8,z4,z5,z6]),(0,[z34,z1,z2,z3,z365,z6]),(0,[z1,z2,z3,z4,z1270,z6]),(0,[z1,z11,z2,z1019,z5,z6])],[(0,[z20,z2,z976,z4,z5,z6]),(0,[z1,z2,z3,z4,z1271,z6]),(0,[z1,z2,z209,z57,z5,z6]),(0,[z1,z1272,z3,z4,z5,z6]),(0,[z1,z1273,z2,z4,z5,z6])],[(0,[z1,z11,z2,z112,z5,z6]),(0,[z1274,z2,z3,z4,z5,z6])],[(0,[z74,z2,z3,z105,z5,z6])],[(0,[z20,z2,z3,z57,z5,z6]),(0,[z2,z3,z4,z5,z1275,z6]),(0,[z34,z1,z2,z3,z5,z435]),(0,[z1,z2,z4,z5,z1276,z6])],[(0,[z337,z1,z2,z4,z15,z5])],[(0,[z594,z2,z3,z5,z48,z6]),(0,[z34,z1,z2,z5,z6,z160])],[(0,[z1,z11,z2,z4,z137,z6]),(0,[z1,z2,z249,z366,z4,z6]),(0,[z1,z228,z3,z92,z5,z6]),(0,[z34,z1,z2,z3,z407,z5]),(0,[z2,z3,z4,z759,z5,z6]),(0,[z343,z1,z2,z4,z6,z28]),(0,[z34,z1,z11,z2,z6,z28]),(0,[z1277,z1,z2,z4,z5,z6])],[(0,[z74,z2,z3,z4,z171,z5]),(0,[z34,z1,z2,z3,z563,z5])]],
   [[(0,[z31,z2,z3,z4,z5,z6]),(0,[z74,z768,z3,z4,z5,z6]),(0,[z34,z1,z431,z2,z3,z5]),(0,[z1,z16,z2,z5,z6,z436]),(0,[z1,z70,z36,z2,z3,z4])],[(0,[z1,z2,z4,z1278,z5,z6]),(0,[z1279,z2,z3,z5,z48,z6])],[(0,[z1107,z2,z3,z4,z5,z6]),(0,[z16,z2,z4,z5,z194,z6]),(0,[z1,z2,z97,z15,z5,z48]),(0,[z67,z1,z4,z5,z72,z6])],[(0,[z74,z2,z489,z4,z5,z6]),(0,[z2,z3,z4,z1280,z5,z6]),(0,[z34,z1281,z2,z3,z5,z6])],[(0,[z1,z2,z3,z783,z5,z6]),(0,[z1,z11,z2,z143,z5,z6]),(0,[z2,z3,z1282,z4,z5,z6])],[(0,[z50,z74,z16,z4,z5,z6]),(0,[z1,z2,z1283,z4,z5,z6]),(0,[z1,z2,z3,z171,z526,z5])],[(0,[z20,z2,z87,z4,z5,z6]),(0,[z34,z1,z2,z209,z5,z6])],[(0,[z74,z2,z3,z4,z5,z1284]),(0,[z1,z2,z1285,z4,z5,z6]),(0,[z1286,z1,z2,z3,z5,z6]),(0,[z1287,z2,z3,z4,z5,z6])],[(0,[z1,z2,z10,z66,z5,z6]),(0,[z1,z11,z2,z4,z533,z6]),(0,[z1,z2,z1288,z3,z4,z6])],[(0,[z34,z60,z2,z83,z5,z6]),(0,[z67,z1,z11,z2,z4,z6]),(0,[z34,z1,z2,z3,z118,z6])],[(0,[z20,z2,z4,z5,z72,z6]),(0,[z2,z404,z4,z5,z72,z6]),(0,[z11,z2,z4,z5,z6,z348])],[(0,[z663,z74,z3,z4,z5,z6]),(0,[z1,z2,z457,z4,z5,z6]),(0,[z1,z2,z3,z1289,z5,z6]),(0,[z1,z2,z117,z216,z4,z6]),(0,[z1290,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z56,z424,z6])],[(0,[z1,z2,z117,z5,z48,z6]),(0,[z1,z2,z3,z4,z1291,z5]),(0,[z1292,z2,z4,z15,z5,z6])],[(0,[z20,z2,z4,z118,z5,z6]),(0,[z1,z11,z2,z215,z4,z5]),(0,[z1,z2,z3,z180,z171,z5])],[(0,[z1,z2,z3,z1293,z5,z6]),(0,[z47,z1,z117,z85,z5,z6]),(0,[z34,z594,z2,z3,z5,z6])],[(0,[z60,z2,z4,z5,z325,z6]),(0,[z183,z11,z2,z4,z5,z6]),(0,[z34,z227,z2,z3,z5,z6]),(0,[z1,z2,z1226,z3,z5,z6]),(0,[z1,z2,z1294,z4,z5,z6])],[(0,[z74,z16,z20,z4,z5,z6]),(0,[z1,z2,z1295,z4,z5,z6]),(0,[z34,z1,z326,z2,z5,z6])],[(0,[z1,z2,z530,z42,z5,z6]),(0,[z1,z2,z3,z5,z6,z1296]),(0,[z31,z2,z1297,z4,z5,z6]),(0,[z1,z11,z2,z1043,z5,z6]),(0,[z2,z4,z15,z5,z1117,z6]),(0,[z1298,z2,z3,z4,z5,z6])],[(0,[z1,z2,z41,z10,z4,z6])],[(0,[z77,z2,z3,z390,z5,z144]),(0,[z1,z2,z1299,z4,z5,z6]),(0,[z999,z1,z11,z2,z5,z6]),(0,[z1,z2,z443,z5,z48,z6])],[(0,[z74,z300,z2,z4,z5,z6]),(0,[z1,z1300,z2,z4,z5,z6])],[(0,[z1,z2,z3,z216,z48,z6]),(0,[z1237,z16,z2,z4,z5,z6]),(0,[z1,z2,z4,z118,z344,z6])],[(0,[z1,z124,z2,z463,z5,z6]),(0,[z158,z1,z11,z2,z66,z6])],[(0,[z1,z2,z548,z5,z72,z6]),(0,[z1,z2,z944,z4,z5,z6]),(0,[z1,z2,z4,z5,z1301,z6])],[(0,[z50,z1,z16,z494,z4,z5]),(0,[z1244,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1130]),(0,[z1,z2,z3,z4,z230,z6]),(0,[z2,z3,z4,z230,z6,z13])],[(0,[z1,z2,z260,z4,z5,z72]),(0,[z1302,z2,z3,z4,z5,z6]),(0,[z1,z2,z1303,z4,z5,z6])],[(0,[z922,z1,z2,z3,z5,z6])],[(0,[z74,z20,z3,z5,z48,z6]),(0,[z74,z2,z1304,z4,z5,z6]),(0,[z20,z3,z4,z5,z519,z6]),(0,[z1,z70,z16,z2,z4,z6])],[(0,[z74,z299,z3,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z127]),(0,[z1305,z2,z3,z4,z5,z6])],[(0,[z1,z2,z1265,z4,z5,z6]),(0,[z1,z2,z4,z365,z72,z6])],[(0,[z74,z3,z4,z5,z6,z220]),(0,[z20,z2,z3,z112,z5,z6]),(0,[z621,z2,z8,z4,z5,z6]),(0,[z34,z1,z2,z361,z5,z6])]],
   [[(0,[z1,z2,z3,z66,z5,z6]),(0,[z1,z2,z548,z3,z5,z6]),(0,[z47,z1,z85,z5,z72,z6])],[(0,[z74,z170,z2,z3,z5,z6]),(0,[z74,z4,z5,z72,z63,z6]),(0,[z16,z20,z2,z4,z5,z151]),(0,[z1,z2,z83,z4,z118,z6]),(0,[z1306,z1,z16,z2,z4,z6])],[(0,[z2,z3,z4,z116,z631,z6]),(0,[z158,z2,z10,z4,z116,z6]),(0,[z1,z1307,z2,z4,z5,z6]),(0,[z1,z2,z138,z69,z5,z6]),(0,[z1,z2,z1091,z4,z5,z6])],[(0,[z1,z2,z4,z827,z5,z6]),(0,[z34,z1,z2,z3,z5,z880])],[(0,[z1,z2,z1308,z4,z5,z6]),(0,[z1,z1309,z2,z3,z4,z5]),(0,[z1,z2,z4,z171,z93,z5]),(0,[z1,z2,z4,z5,z6,z1310]),(0,[z34,z1,z16,z2,z5,z161]),(0,[z1,z467,z2,z5,z72,z6])],[(0,[z50,z25,z1,z16,z4,z5]),(0,[z1,z2,z4,z15,z5,z1311])],[(0,[z74,z767,z2,z4,z5,z6]),(0,[z74,z2,z530,z4,z5,z6]),(0,[z20,z2,z1023,z4,z5,z6]),(0,[z723,z34,z2,z3,z5,z6])],[(0,[z1,z2,z3,z105,z5,z6]),(0,[z2,z3,z42,z870,z5,z6]),(0,[z268,z16,z2,z4,z5,z6])],[(0,[z74,z3,z4,z237,z5,z6]),(0,[z2,z3,z4,z486,z136,z6]),(0,[z312,z2,z8,z4,z5,z6]),(0,[z142,z2,z3,z4,z5,z6]),(0,[z1312,z2,z3,z4,z5,z6]),(0,[z1,z2,z232,z4,z15,z6])],[(0,[z74,z2,z3,z775,z5,z6]),(0,[z1,z1313,z2,z4,z5,z6]),(0,[z1,z2,z1314,z4,z5,z6]),(0,[z1,z2,z176,z5,z48,z6]),(0,[z594,z2,z4,z15,z5,z6]),(0,[z50,z1,z2,z4,z191,z5])],[(0,[z1315,z1,z2,z3,z5,z6]),(0,[z20,z2,z3,z143,z5,z6]),(0,[z1,z2,z3,z5,z6,z1316]),(0,[z1,z2,z27,z10,z4,z6]),(0,[z1,z2,z297,z526,z5,z6]),(0,[z1,z16,z2,z1257,z5,z6]),(0,[z1,z2,z1317,z5,z72,z6])],[(0,[z1,z11,z12,z92,z5,z6])],[(0,[z74,z2,z213,z5,z72,z6]),(0,[z1,z2,z834,z4,z5,z6]),(0,[z1,z2,z1318,z4,z5,z6]),(0,[z1319,z2,z3,z4,z5,z6]),(0,[z1,z2,z138,z5,z224,z6])],[(0,[z1,z768,z3,z4,z5,z6]),(0,[z1,z2,z4,z137,z226,z6]),(0,[z1,z467,z2,z3,z5,z6]),(0,[z1,z2,z4,z174,z428,z6]),(0,[z1,z2,z1320,z4,z5,z6])],[(0,[z766,z20,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z727,z163]),(0,[z1121,z2,z3,z4,z5,z6]),(0,[z1,z1321,z2,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1322]),(0,[z1,z1323,z2,z3,z4,z5]),(0,[z1,z11,z2,z4,z6,z577]),(0,[z1,z2,z4,z118,z428,z6]),(0,[z1,z2,z4,z5,z6,z1324])],[(0,[z74,z2,z3,z4,z14,z28]),(0,[z1,z2,z489,z4,z5,z6]),(0,[z20,z2,z1325,z3,z5,z6]),(0,[z590,z1,z11,z2,z5,z6]),(0,[z1,z54,z3,z57,z5,z63]),(0,[z1,z2,z4,z118,z126,z6]),(0,[z2,z3,z4,z1326,z5,z6]),(0,[z34,z1,z1213,z2,z5,z6])],[(0,[z1,z3,z5,z6,z262,z287])],[(0,[z34,z20,z2,z15,z5,z6]),(0,[z50,z34,z142,z2,z3,z5]),(0,[z1,z2,z4,z118,z6,z6])],[(0,[z1,z1327,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1284]),(0,[z20,z551,z3,z4,z5,z6]),(0,[z67,z1,z3,z4,z5,z6]),(0,[z1,z11,z2,z56,z17,z6]),(0,[z1,z11,z2,z97,z5,z48]),(0,[z1,z2,z1328,z5,z72,z6])],[(1,[z824,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z1329,z6]),(0,[z1,z362,z68,z84,z5,z6]),(0,[z1,z2,z110,z5,z6,z329])],[(0,[z74,z11,z2,z213,z5,z6]),(0,[z1,z1330,z2,z3,z5,z6]),(0,[z50,z34,z1,z11,z2,z5]),(0,[z1,z1331,z2,z4,z5,z6])],[],[(0,[z1,z11,z2,z411,z4,z6]),(0,[z1,z405,z84,z4,z5,z6]),(0,[z81,z16,z2,z4,z5,z6])],[(0,[z74,z2,z3,z4,z6,z244]),(0,[z1,z395,z2,z3,z48,z6]),(0,[z1,z2,z209,z4,z5,z6]),(0,[z34,z1,z54,z2,z115,z5]),(0,[z900,z2,z3,z4,z5,z6]),(0,[z1,z2,z27,z4,z118,z6])],[(0,[z74,z266,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1332]),(0,[z1,z2,z1216,z4,z5,z6]),(0,[z1,z2,z93,z5,z48,z6]),(0,[z1,z2,z4,z5,z1333,z6])],[(0,[z74,z2,z3,z526,z5,z6]),(0,[z74,z2,z4,z5,z428,z6]),(0,[z2,z3,z4,z1334,z5,z6])],[(0,[z74,z16,z2,z105,z5,z6]),(0,[z1,z2,z105,z15,z5,z6]),(0,[z2,z3,z4,z5,z6,z727]),(0,[z108,z643,z2,z4,z5,z6])],[(0,[z1,z2,z4,z1335,z5,z6]),(0,[z2,z165,z4,z5,z72,z6])],[(0,[z1,z1336,z3,z4,z5,z6]),(0,[z1,z2,z3,z809,z5,z6]),(0,[z1,z2,z4,z1337,z5,z6]),(0,[z1,z4,z5,z72,z6,z287])],[(0,[z1,z2,z1338,z4,z5,z6]),(0,[z1,z54,z4,z5,z72,z63]),(0,[z1,z2,z112,z15,z5,z6]),(0,[z1,z2,z191,z5,z48,z6])]],
   [[(0,[z158,z1,z957,z2,z4,z6]),(0,[z1,z16,z2,z4,z5,z604]),(0,[z1,z2,z3,z4,z6,z1339]),(0,[z1340,z1,z2,z3,z4,z5])],[(0,[z74,z2,z3,z4,z365,z6]),(0,[z25,z1,z11,z38,z4,z6]),(0,[z1,z38,z3,z4,z733,z6]),(0,[z1,z300,z2,z4,z5,z6]),(0,[z1,z2,z97,z4,z118,z6])],[(0,[z337,z20,z2,z3,z4,z5]),(0,[z1,z2,z3,z1341,z5,z6]),(0,[z1,z12,z3,z887,z5,z6]),(0,[z31,z16,z2,z4,z5,z6])],[(0,[z1,z11,z2,z4,z6,z28])],[],[(0,[z1,z36,z2,z4,z69,z5]),(0,[z1,z2,z222,z5,z48,z6]),(0,[z1,z2,z4,z1141,z5,z6]),(0,[z1,z2,z4,z246,z72,z6])],[(0,[z1,z2,z3,z5,z6,z1342]),(0,[z1343,z2,z3,z4,z5,z6]),(0,[z1,z11,z2,z141,z4,z6]),(0,[z1,z2,z4,z230,z72,z6])],[(0,[z74,z2,z4,z5,z442,z6]),(0,[z47,z1,z222,z85,z5,z6]),(0,[z31,z2,z3,z1114,z5,z6]),(0,[z1,z2,z3,z1344,z5,z6]),(0,[z1,z16,z2,z4,z5,z611])],[(0,[z74,z20,z4,z15,z5,z6])],[(0,[z1,z2,z1304,z4,z5,z6]),(0,[z20,z2,z4,z218,z5,z6])],[(0,[z678,z2,z198,z4,z5,z6]),(0,[z1,z3,z4,z1345,z5,z6]),(0,[z2,z3,z4,z44,z137,z6])],[(0,[z1,z2,z3,z517,z5,z6]),(0,[z1346,z1,z3,z4,z5,z6]),(0,[z1,z2,z1347,z4,z5,z6]),(0,[z34,z1,z16,z2,z5,z79]),(0,[z396,z2,z4,z5,z72,z6])],[(0,[z74,z34,z3,z5,z63,z6]),(0,[z170,z1,z2,z3,z246,z6]),(0,[z1,z16,z130,z2,z4,z5]),(0,[z34,z1,z2,z1000,z5,z6])],[(0,[z34,z1,z2,z3,z5,z386]),(0,[z1,z2,z3,z5,z1348,z6]),(0,[z1,z362,z2,z5,z72,z6])],[(0,[z1,z2,z3,z4,z5,z1349]),(0,[z1,z2,z3,z1071,z5,z6]),(0,[z1,z2,z1350,z4,z5,z6]),(0,[z34,z2,z3,z5,z235,z6]),(0,[z2,z3,z4,z5,z1351,z6]),(0,[z1,z2,z118,z72,z48,z6])],[(0,[z74,z578,z2,z4,z5,z6]),(0,[z1,z2,z787,z4,z5,z6])],[(0,[z1,z431,z2,z4,z5,z72]),(0,[z1,z716,z2,z3,z4,z6]),(0,[z1,z2,z5,z48,z6,z1206])],[(0,[z7,z2,z198,z4,z5,z6]),(0,[z158,z2,z3,z4,z354,z6]),(0,[z1,z2,z4,z5,z1352,z6]),(0,[z47,z1,z3,z232,z85,z6])],[(0,[z1,z2,z3,z4,z1045,z6]),(0,[z162,z377,z2,z4,z5,z6]),(0,[z34,z1,z2,z118,z5,z6])],[(0,[z1,z11,z2,z4,z6,z607]),(0,[z25,z343,z1,z2,z4,z6])],[(0,[z74,z1353,z2,z4,z5,z6]),(0,[z142,z2,z589,z3,z5,z6]),(0,[z2,z3,z4,z1354,z5,z6])],[(0,[z1,z2,z3,z4,z1355,z6]),(0,[z34,z1,z2,z15,z5,z6]),(0,[z1,z2,z4,z118,z17,z6])],[(0,[z47,z20,z3,z85,z5,z6])],[(0,[z1,z2,z117,z44,z5,z6]),(0,[z1,z2,z4,z5,z1356,z6]),(0,[z214,z3,z4,z5,z6,z287])],[(0,[z1,z2,z4,z15,z540,z6]),(0,[z1,z1357,z2,z4,z5,z6]),(0,[z47,z1,z156,z85,z5,z6]),(0,[z974,z2,z4,z5,z72,z6])],[(0,[z1,z2,z3,z4,z838,z6]),(0,[z1015,z2,z3,z4,z5,z6])],[(0,[z1,z2,z4,z44,z118,z6]),(0,[z1,z3,z4,z887,z5,z6]),(0,[z1,z2,z4,z5,z1358,z6]),(0,[z47,z1,z3,z330,z5,z6]),(0,[z1,z2,z297,z4,z188,z5])],[(0,[z1,z2,z3,z5,z1359,z6]),(0,[z1360,z2,z3,z4,z5,z6]),(0,[z1,z16,z2,z4,z230,z6]),(0,[z1,z1361,z3,z4,z5,z6]),(0,[z2,z3,z5,z6,z262,z348])],[(0,[z1,z2,z198,z105,z5,z6]),(0,[z86,z2,z44,z15,z5,z6]),(0,[z1,z2,z1362,z4,z5,z6]),(0,[z1,z2,z1150,z4,z5,z6]),(0,[z1,z2,z4,z5,z1363,z6]),(0,[z1,z2,z4,z5,z6,z1364])],[(0,[z50,z74,z4,z5,z72,z6]),(0,[z1,z1365,z2,z3,z5,z6]),(0,[z1,z16,z2,z4,z5,z637]),(0,[z182,z590,z1,z3,z5,z6])],[(0,[z245,z2,z8,z4,z5,z6]),(0,[z1,z2,z4,z5,z1366,z6]),(0,[z2,z3,z5,z48,z6,z421]),(0,[z1,z2,z4,z118,z6,z402]),(0,[z67,z1,z3,z4,z14,z6]),(0,[z1,z2,z370,z143,z5,z6])],[(0,[z1,z2,z10,z5,z48,z6]),(0,[z1,z11,z2,z4,z174,z28])]],
   [[(0,[z1,z2,z4,z1367,z5,z6]),(0,[z34,z1,z2,z15,z5,z48])],[(0,[z1,z124,z2,z541,z5,z6]),(0,[z1,z11,z2,z4,z625,z6]),(0,[z16,z2,z4,z5,z6,z348])],[(0,[z74,z2,z847,z4,z5,z6]),(0,[z20,z2,z3,z4,z1079,z6]),(0,[z65,z2,z3,z42,z5,z6]),(0,[z1,z16,z2,z66,z5,z6]),(0,[z2,z4,z93,z5,z194,z6]),(0,[z1,z2,z1341,z15,z5,z6])],[(0,[z1,z11,z2,z213,z5,z6]),(0,[z1,z2,z1368,z4,z5,z6]),(0,[z1,z2,z4,z1369,z5,z6]),(0,[z2,z3,z146,z165,z100,z6]),(0,[z52,z142,z2,z3,z5,z6])],[(0,[z7,z1,z395,z2,z4,z6]),(0,[z1,z2,z3,z562,z100,z6]),(0,[z1,z16,z2,z4,z5,z647]),(0,[z34,z81,z2,z3,z5,z6])],[(0,[z74,z2,z3,z4,z1370,z6]),(0,[z20,z2,z43,z110,z5,z6]),(0,[z1,z2,z3,z1371,z5,z6]),(0,[z34,z268,z2,z3,z5,z6]),(0,[z1,z2,z1372,z3,z4,z6])],[(0,[z74,z3,z4,z5,z6,z1112]),(0,[z1,z3,z4,z5,z6,z1373]),(0,[z1,z2,z3,z5,z6,z1374]),(0,[z25,z1,z2,z297,z4,z6]),(0,[z3,z4,z5,z6,z348,z287])],[(0,[z1,z479,z2,z4,z5,z6]),(0,[z34,z1,z2,z530,z5,z6]),(0,[z214,z2,z3,z4,z5,z6]),(0,[z158,z1,z11,z2,z189,z6])],[(0,[z1,z2,z1375,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1376])],[(0,[z1,z16,z2,z105,z5,z6]),(0,[z2,z392,z8,z4,z5,z6]),(0,[z1,z2,z57,z15,z5,z6])],[(0,[z1,z2,z4,z5,z1377,z6]),(0,[z1,z2,z1378,z4,z5,z6]),(0,[z20,z2,z3,z1086,z5,z6]),(0,[z109,z2,z3,z4,z238,z6]),(0,[z158,z1,z11,z2,z48,z6]),(0,[z1,z2,z4,z1379,z5,z6]),(0,[z1,z2,z3,z97,z364,z5]),(1,[z1,z2,z729,z5,z6]),(0,[z142,z16,z2,z4,z5,z6])],[(0,[z74,z2,z3,z4,z188,z5]),(0,[z20,z2,z1087,z4,z5,z6]),(0,[z60,z2,z83,z4,z5,z6]),(0,[z1,z2,z41,z3,z48,z6]),(0,[z50,z34,z1,z2,z5,z72])],[(0,[z1,z2,z3,z1380,z5,z6]),(0,[z1,z39,z84,z4,z5,z6]),(0,[z1,z2,z166,z146,z100,z6])],[(0,[z109,z1,z2,z133,z4,z6]),(0,[z1,z2,z4,z5,z1381,z6]),(0,[z1,z2,z3,z5,z6,z1382]),(0,[z1,z2,z4,z361,z5,z6])],[(0,[z1,z1383,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z365,z6]),(0,[z1,z2,z4,z5,z72,z155]),(0,[z1,z2,z3,z4,z5,z1210]),(0,[z1319,z16,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1384])],[(0,[z337,z1,z2,z3,z44,z5]),(0,[z1,z1385,z2,z4,z5,z6]),(0,[z50,z34,z1,z228,z3,z5]),(0,[z1,z2,z1386,z4,z5,z6])],[(0,[z337,z1,z16,z2,z4,z5])],[(0,[z1,z2,z3,z1387,z4,z6]),(0,[z1,z2,z4,z5,z1388,z6]),(0,[z25,z1,z3,z4,z171,z5]),(0,[z1,z2,z69,z5,z435,z6])],[],[(0,[z1,z2,z43,z248,z5,z6]),(0,[z34,z2,z3,z5,z6,z13]),(0,[z1,z11,z4,z6,z287,z28])],[(0,[z2,z3,z4,z116,z6,z706])],[(0,[z1,z16,z2,z4,z303,z5]),(0,[z245,z11,z2,z4,z5,z6]),(0,[z34,z2,z404,z3,z5,z6]),(0,[z1,z2,z3,z216,z4,z6]),(0,[z1,z2,z3,z5,z6,z262]),(0,[z1,z2,z5,z48,z6,z229]),(0,[z1,z2,z195,z361,z5,z6])],[(0,[z1,z2,z3,z5,z48,z6]),(0,[z1,z2,z4,z1389,z5,z6]),(0,[z1,z2,z4,z5,z1390,z6]),(0,[z227,z2,z1092,z4,z5,z6]),(0,[z1,z2,z4,z174,z361,z79])],[(0,[z1,z11,z2,z4,z414,z6])],[(0,[z337,z1,z2,z3,z5,z48]),(0,[z1,z16,z2,z4,z5,z656]),(0,[z1,z2,z3,z180,z188,z5]),(0,[z1,z124,z409,z2,z5,z6]),(0,[z1,z2,z3,z4,z174,z932])],[(0,[z1,z2,z1391,z4,z5,z6])],[(0,[z74,z252,z3,z213,z5,z6]),(0,[z20,z2,z3,z189,z5,z6]),(0,[z1,z4,z15,z5,z6,z220]),(0,[z1,z2,z1147,z4,z5,z6]),(0,[z2,z4,z15,z5,z6,z421]),(0,[z1,z2,z27,z4,z15,z6]),(0,[z900,z16,z2,z4,z5,z6]),(0,[z1,z2,z3,z1392,z5,z6])],[(0,[z34,z1,z2,z332,z5,z6]),(0,[z1,z2,z1393,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z301])],[(0,[z1,z16,z2,z41,z4,z6]),(0,[z396,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z1394,z6]),(0,[z81,z2,z3,z4,z246,z6]),(0,[z1,z409,z2,z3,z5,z48])],[(0,[z74,z2,z3,z146,z100,z6]),(0,[z532,z2,z323,z4,z5,z6]),(0,[z553,z2,z3,z4,z5,z163]),(0,[z1395,z1,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z89,z163]),(0,[z1,z2,z1396,z4,z5,z6]),(0,[z1,z11,z2,z232,z4,z6])],[(0,[z109,z111,z11,z2,z4,z6]),(0,[z1,z2,z4,z5,z1397,z6])]],
   [[(0,[z1,z2,z3,z870,z5,z6]),(0,[z1,z2,z3,z1398,z5,z6]),(0,[z38,z3,z4,z32,z235,z6]),(0,[z1,z1399,z2,z4,z5,z6]),(0,[z50,z1,z206,z3,z4,z5]),(0,[z1,z2,z3,z4,z118,z6])],[(0,[z1,z1353,z2,z4,z5,z6]),(0,[z1,z2,z3,z216,z44,z6]),(0,[z1,z68,z548,z84,z5,z6])],[(0,[z50,z1,z418,z4,z5,z82]),(0,[z1,z2,z115,z5,z48,z6]),(0,[z1,z2,z97,z5,z72,z48])],[],[(0,[z74,z576,z3,z4,z5,z6]),(0,[z20,z2,z297,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1400])],[(0,[z109,z1,z11,z2,z48,z6])],[(0,[z34,z1,z54,z2,z5,z72]),(0,[z2,z3,z4,z1401,z5,z6]),(0,[z34,z1,z2,z3,z5,z334])],[(0,[z1,z2,z5,z6,z262,z229])],[(0,[z1,z2,z1402,z4,z5,z6]),(0,[z1403,z1,z2,z3,z5,z6]),(0,[z81,z2,z418,z4,z5,z6]),(0,[z1,z11,z2,z364,z5,z6]),(0,[z11,z2,z165,z4,z5,z6]),(0,[z1,z467,z16,z2,z5,z151]),(0,[z34,z1,z578,z2,z5,z161])],[(0,[z20,z2,z3,z213,z5,z6]),(0,[z74,z2,z3,z398,z5,z6])],[(0,[z20,z2,z1125,z4,z5,z6]),(0,[z367,z2,z8,z4,z5,z6]),(0,[z1,z1404,z2,z4,z5,z6]),(0,[z1,z2,z3,z1405,z5,z6]),(0,[z1,z2,z3,z4,z1406,z6]),(0,[z25,z1,z3,z4,z733,z6]),(0,[z1170,z2,z3,z4,z5,z6])],[(0,[z549,z74,z11,z2,z4,z6])],[(0,[z74,z16,z2,z5,z48,z6]),(0,[z20,z2,z121,z4,z5,z6]),(0,[z1,z1407,z2,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z324]),(0,[z1,z11,z2,z1158,z5,z6])],[(0,[z550,z2,z3,z4,z486,z6]),(0,[z1,z16,z2,z517,z5,z6]),(0,[z2,z3,z4,z1408,z5,z6]),(0,[z1113,z1,z11,z2,z4,z5]),(0,[z1,z2,z4,z218,z118,z6])],[(0,[z1,z2,z3,z936,z5,z6]),(0,[z20,z2,z332,z4,z5,z6]),(0,[z1,z11,z2,z375,z5,z6]),(0,[z11,z2,z4,z434,z5,z6])],[(0,[z50,z74,z3,z4,z5,z6]),(0,[z74,z2,z105,z5,z72,z6]),(0,[z1,z38,z3,z4,z32,z6]),(0,[z1,z11,z2,z195,z5,z6]),(0,[z1,z2,z4,z14,z118,z6])],[(0,[z1,z2,z3,z1409,z5,z6]),(0,[z50,z1,z11,z4,z5,z82])],[(0,[z50,z1,z3,z4,z5,z560]),(0,[z158,z2,z513,z3,z4,z6])],[(0,[z1,z2,z3,z4,z1370,z6]),(0,[z1,z2,z15,z5,z6,z219]),(0,[z34,z1,z2,z781,z5,z6])],[(0,[z2,z83,z323,z4,z5,z6]),(0,[z1,z16,z2,z4,z5,z552]),(0,[z1,z2,z3,z4,z5,z1410]),(0,[z47,z1,z11,z85,z5,z6]),(0,[z1,z2,z4,z118,z15,z6])],[(0,[z50,z74,z34,z2,z3,z5]),(0,[z74,z34,z11,z2,z5,z6]),(0,[z20,z2,z241,z4,z5,z6]),(0,[z1,z1411,z2,z4,z5,z6]),(0,[z1,z1412,z2,z4,z5,z6]),(0,[z1413,z2,z3,z4,z5,z6])],[(0,[z74,z1,z718,z2,z4,z6]),(0,[z19,z20,z4,z5,z72,z6]),(0,[z1,z3,z4,z5,z6,z1414]),(0,[z1,z36,z2,z43,z4,z5]),(0,[z1,z11,z2,z4,z6,z672]),(0,[z1,z2,z4,z1278,z171,z5]),(0,[z1004,z1,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z1415]),(0,[z34,z1,z2,z1396,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1416]),(0,[z1417,z1,z2,z3,z5,z6]),(0,[z1,z1418,z2,z4,z5,z6]),(0,[z1,z2,z3,z5,z1419,z6]),(0,[z1,z2,z15,z5,z6,z223]),(0,[z343,z1,z2,z4,z14,z28])],[(0,[z1,z2,z4,z184,z5,z89])],[(0,[z50,z34,z20,z2,z3,z5]),(0,[z1,z2,z4,z14,z5,z428])],[(0,[z50,z74,z3,z97,z4,z5]),(0,[z1,z2,z3,z4,z1420,z6]),(0,[z594,z2,z3,z42,z5,z6])],[(0,[z1,z395,z2,z3,z4,z6]),(0,[z34,z1,z2,z41,z3,z6]),(0,[z1,z2,z3,z4,z1421,z6]),(0,[z1,z2,z1422,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z880]),(0,[z1,z1211,z2,z4,z5,z6])],[(0,[z25,z1,z4,z15,z26,z6]),(0,[z25,z1,z11,z247,z4,z6]),(0,[z1015,z16,z2,z4,z5,z6])],[(0,[z590,z1,z3,z5,z6,z220]),(0,[z1,z2,z526,z15,z5,z6]),(0,[z34,z1,z2,z118,z72,z6])],[(0,[z1,z2,z4,z5,z1423,z6])],[(0,[z74,z400,z3,z4,z5,z6])],[(0,[z1,z1424,z3,z4,z5,z6]),(0,[z1,z11,z2,z671,z4,z6]),(0,[z34,z1,z2,z4,z118,z6])]],
   [[],[(0,[z74,z489,z4,z5,z63,z6]),(0,[z20,z2,z156,z4,z5,z6]),(0,[z403,z2,z3,z180,z5,z6]),(0,[z1,z54,z2,z3,z112,z5])],[(0,[z1,z16,z2,z4,z5,z449]),(0,[z34,z142,z2,z3,z5,z161])],[(0,[z1,z2,z4,z15,z5,z6])],[(0,[z20,z2,z3,z232,z4,z6]),(0,[z65,z16,z2,z42,z5,z6]),(0,[z1,z2,z3,z5,z6,z1425]),(0,[z1,z124,z2,z603,z5,z6]),(0,[z1,z2,z3,z5,z6,z1426]),(0,[z34,z214,z2,z3,z5,z6])],[],[(0,[z1,z2,z3,z4,z5,z1427]),(0,[z1428,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z1429,z5,z6])],[(0,[z1,z2,z998,z3,z5,z6])],[(0,[z2,z117,z4,z434,z5,z6]),(0,[z34,z1,z2,z3,z5,z157]),(0,[z1,z2,z712,z4,z5,z6])],[(0,[z7,z2,z710,z4,z5,z6]),(0,[z214,z16,z2,z4,z5,z6]),(0,[z34,z1,z2,z3,z1430,z6])],[(0,[z290,z74,z11,z2,z4,z6]),(0,[z74,z2,z4,z191,z5,z6]),(0,[z1,z2,z3,z4,z1431,z6]),(0,[z1,z2,z4,z118,z63,z6]),(0,[z67,z1,z11,z3,z4,z6]),(0,[z34,z1,z2,z370,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1432]),(0,[z20,z2,z249,z3,z4,z6]),(0,[z1,z2,z418,z4,z230,z6]),(0,[z1,z2,z209,z364,z5,z6]),(0,[z1,z2,z3,z5,z6,z1433]),(0,[z1,z39,z4,z470,z5,z6]),(0,[z1,z2,z1434,z4,z5,z6]),(0,[z34,z1435,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z6,z814]),(0,[z1,z2,z781,z4,z5,z6]),(0,[z1,z2,z3,z48,z6,z1339])],[(0,[z20,z2,z1436,z4,z5,z6]),(0,[z1,z36,z2,z83,z4,z5]),(0,[z158,z2,z457,z4,z116,z6]),(0,[z1437,z1,z2,z4,z137,z6]),(0,[z1,z2,z3,z4,z5,z724]),(0,[z1,z2,z997,z15,z5,z6])],[(0,[z22,z2,z3,z4,z5,z560]),(0,[z74,z11,z4,z5,z63,z6]),(0,[z20,z2,z3,z364,z5,z6]),(0,[z590,z1,z2,z5,z72,z6]),(0,[z1,z2,z3,z1438,z5,z6]),(0,[z34,z1,z624,z2,z3,z5]),(0,[z1,z38,z2,z133,z4,z6]),(0,[z1,z2,z3,z1439,z5,z6])],[(0,[z34,z1,z2,z3,z5,z30])],[(0,[z7,z395,z2,z8,z4,z6]),(0,[z1,z2,z1440,z4,z5,z6]),(0,[z1,z16,z2,z4,z365,z6]),(0,[z1,z175,z2,z5,z6,z436]),(0,[z1,z2,z3,z1441,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1442])],[(0,[z1,z11,z2,z4,z695,z6]),(0,[z1,z1443,z2,z4,z5,z6])],[(0,[z74,z1444,z2,z3,z5,z6]),(0,[z1445,z2,z3,z4,z5,z6]),(0,[z1,z2,z212,z5,z48,z6])],[(0,[z20,z2,z3,z375,z5,z6]),(0,[z109,z11,z2,z4,z136,z6]),(0,[z1,z16,z2,z4,z5,z435])],[(0,[z1,z2,z3,z4,z5,z971]),(0,[z20,z2,z3,z195,z5,z6]),(0,[z1,z3,z4,z171,z32,z5]),(0,[z1,z11,z2,z4,z174,z428]),(0,[z1446,z2,z3,z4,z5,z6])],[(0,[z245,z362,z2,z3,z5,z6]),(0,[z34,z1,z2,z3,z232,z6])],[(0,[z109,z11,z2,z4,z144,z6])],[(0,[z1,z16,z2,z216,z4,z6]),(0,[z1,z2,z3,z5,z1447,z6]),(0,[z1,z16,z2,z5,z6,z262])],[(0,[z2,z3,z216,z4,z434,z6]),(0,[z1448,z1,z2,z3,z5,z6]),(0,[z34,z1,z2,z115,z5,z6]),(0,[z1,z16,z2,z5,z48,z6])],[(0,[z1,z2,z3,z4,z1449,z6]),(0,[z1,z2,z3,z4,z79,z607]),(0,[z1,z362,z2,z69,z5,z6]),(0,[z337,z1,z2,z3,z232,z4])],[(0,[z34,z20,z2,z3,z5,z6]),(0,[z1,z2,z4,z5,z1450,z6]),(0,[z1,z2,z4,z69,z118,z6])],[(0,[z2,z489,z198,z4,z5,z6]),(0,[z1,z2,z105,z5,z72,z6]),(0,[z462,z1,z11,z2,z4,z6]),(0,[z1,z2,z1451,z4,z5,z6]),(0,[z1,z2,z4,z72,z6,z1452]),(0,[z1,z3,z1453,z4,z5,z6]),(0,[z1,z2,z133,z5,z48,z6])],[(1,[z74,z718,z2,z4,z6])],[(0,[z74,z2,z4,z1454,z5,z6]),(0,[z1,z2,z3,z56,z217,z6]),(0,[z1,z2,z211,z69,z5,z6]),(0,[z1292,z2,z3,z4,z5,z6])],[(0,[z1,z1455,z2,z4,z5,z6]),(0,[z396,z16,z2,z4,z5,z6])]],
   [[(0,[z2,z3,z4,z5,z423,z163]),(0,[z1,z2,z3,z1169,z5,z6]),(0,[z1,z2,z361,z143,z5,z6])],[(0,[z74,z3,z105,z5,z63,z6]),(0,[z74,z2,z3,z941,z5,z6]),(0,[z77,z2,z3,z4,z5,z727]),(0,[z1,z11,z2,z4,z174,z291]),(0,[z1,z2,z4,z5,z72,z301])],[(0,[z1444,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z5,z1456,z6]),(0,[z158,z2,z3,z66,z116,z6]),(0,[z1,z11,z2,z5,z6,z436]),(0,[z1,z2,z3,z1457,z5,z6]),(0,[z1,z16,z2,z4,z118,z6]),(0,[z1,z2,z133,z4,z174,z6])],[(0,[z2,z3,z42,z213,z5,z6]),(0,[z182,z76,z3,z4,z5,z6]),(0,[z25,z1,z16,z4,z26,z6]),(0,[z312,z1,z11,z2,z4,z6])],[(0,[z76,z2,z3,z4,z365,z163]),(0,[z282,z1,z206,z4,z5,z6])],[(0,[z20,z2,z4,z5,z226,z6]),(0,[z1437,z1,z2,z4,z5,z6]),(0,[z1458,z2,z3,z4,z5,z6]),(0,[z1,z2,z71,z4,z118,z6]),(0,[z227,z2,z3,z1459,z5,z6]),(0,[z1046,z34,z1,z2,z5,z6])],[(0,[z34,z20,z2,z3,z5,z48]),(0,[z34,z1,z2,z3,z137,z6])],[(0,[z1,z2,z121,z5,z48,z6]),(0,[z1,z2,z1460,z5,z48,z6])],[(1,[z50,z74,z16,z4,z5]),(0,[z11,z20,z38,z2,z4,z6]),(0,[z1,z2,z4,z5,z6,z1461]),(0,[z1,z3,z4,z32,z733,z6])],[(0,[z74,z2,z947,z4,z5,z6]),(0,[z1,z2,z332,z5,z48,z6]),(0,[z2,z4,z5,z194,z72,z6]),(0,[z1,z2,z338,z15,z5,z6])],[(0,[z34,z1462,z2,z3,z5,z6]),(0,[z1,z36,z2,z3,z4,z5])],[(0,[z158,z1,z11,z2,z4,z6]),(0,[z1,z3,z4,z1463,z5,z6]),(0,[z62,z1,z2,z4,z118,z6]),(0,[z1,z16,z54,z2,z4,z5]),(0,[z1,z2,z4,z230,z1128,z6]),(0,[z1,z1036,z2,z115,z4,z6]),(0,[z1,z16,z2,z4,z5,z428]),(0,[z1,z2,z4,z174,z5,z89]),(0,[z1464,z2,z3,z4,z5,z6])],[(0,[z1,z2,z41,z3,z4,z6]),(0,[z1,z2,z1465,z4,z5,z6]),(0,[z1,z2,z4,z5,z1466,z6]),(0,[z170,z1,z2,z3,z230,z6]),(0,[z1,z54,z3,z4,z5,z724]),(0,[z1,z11,z2,z763,z5,z6])],[(0,[z76,z2,z3,z5,z48,z163]),(0,[z1,z11,z2,z4,z606,z6]),(0,[z1,z36,z2,z548,z3,z5]),(0,[z50,z34,z1,z2,z3,z5])],[(0,[z106,z2,z3,z213,z5,z6]),(0,[z20,z2,z418,z4,z5,z6]),(0,[z20,z2,z4,z72,z6,z244]),(0,[z343,z1,z2,z4,z5,z291]),(0,[z1467,z2,z3,z4,z5,z6]),(0,[z1,z2,z146,z4,z118,z6])],[(0,[z74,z198,z4,z5,z63,z6]),(0,[z1,z2,z3,z739,z5,z6]),(0,[z1,z2,z241,z5,z48,z6])],[],[(0,[z1,z1468,z3,z4,z5,z6]),(0,[z25,z1,z11,z596,z4,z6]),(0,[z1,z2,z1469,z4,z5,z6])],[(0,[z34,z1,z2,z93,z5,z6]),(0,[z1,z2,z4,z188,z5,z72]),(0,[z1,z2,z3,z48,z6,z244])],[(0,[z20,z2,z1188,z4,z5,z6]),(0,[z1,z11,z2,z4,z6,z88]),(0,[z1,z16,z2,z115,z4,z5]),(0,[z1470,z2,z3,z4,z5,z6])],[],[(0,[z34,z1,z2,z750,z5,z6])],[(0,[z50,z74,z1,z16,z4,z5]),(0,[z1,z16,z2,z4,z5,z127]),(0,[z1413,z16,z2,z4,z5,z6])],[(0,[z1,z2,z4,z1471,z5,z6]),(0,[z1,z2,z3,z4,z5,z1472]),(0,[z1,z2,z3,z4,z5,z1311]),(0,[z1,z2,z4,z118,z1473,z6])],[(0,[z74,z3,z4,z5,z6,z421]),(0,[z1,z20,z2,z4,z118,z6]),(0,[z1,z2,z215,z3,z1398,z5])],[(0,[z20,z2,z4,z5,z1197,z6]),(0,[z182,z1,z4,z5,z72,z6]),(0,[z1,z2,z4,z365,z226,z6]),(0,[z337,z1,z2,z4,z5,z72])],[(0,[z1,z2,z3,z4,z1474,z6]),(0,[z2,z3,z4,z1475,z5,z6]),(0,[z34,z1,z11,z2,z113,z6]),(0,[z34,z396,z2,z3,z5,z161]),(0,[z2,z3,z4,z5,z6,z1228])],[(0,[z2,z3,z105,z213,z5,z6]),(0,[z594,z2,z3,z4,z5,z6]),(0,[z1476,z1,z2,z3,z4,z5]),(0,[z1,z2,z4,z5,z6,z1477])],[(0,[z1,z2,z3,z200,z364,z5]),(0,[z1,z2,z1243,z4,z230,z6])],[(0,[z1,z16,z2,z4,z5,z689]),(0,[z77,z1,z716,z2,z4,z6]),(0,[z1,z409,z2,z4,z5,z72]),(0,[z523,z1,z2,z3,z424,z6])],[(0,[z937,z34,z2,z3,z5,z6]),(0,[z34,z1,z2,z3,z5,z6]),(0,[z65,z2,z3,z390,z5,z6]),(0,[z1,z2,z43,z4,z118,z6]),(0,[z214,z2,z3,z4,z79,z6])],[(0,[z34,z1,z2,z3,z200,z5]),(0,[z1279,z2,z3,z4,z5,z6]),(0,[z1,z16,z54,z2,z5,z48]),(0,[z2,z1478,z3,z4,z5,z6]),(0,[z16,z2,z165,z4,z5,z6])]],
   [[(0,[z11,z20,z2,z5,z48,z6]),(0,[z2,z4,z5,z72,z714,z6])],[(0,[z1,z2,z762,z4,z5,z6]),(0,[z34,z142,z11,z2,z5,z6])],[(0,[z7,z2,z41,z8,z4,z6]),(0,[z1,z2,z3,z5,z1479,z6]),(0,[z96,z2,z166,z4,z5,z6])],[(0,[z1,z1480,z2,z4,z5,z6]),(0,[z1,z54,z3,z364,z5,z63])],[(0,[z77,z2,z4,z15,z5,z144]),(0,[z1,z2,z4,z5,z1481,z6])],[(0,[z1,z2,z3,z1482,z5,z6]),(0,[z16,z2,z4,z434,z5,z6]),(0,[z34,z1,z2,z241,z5,z6])],[(0,[z11,z20,z2,z4,z174,z6]),(0,[z109,z1,z11,z2,z4,z6]),(0,[z1,z2,z242,z4,z5,z428])],[(0,[z74,z2,z3,z57,z5,z6]),(0,[z1483,z2,z3,z4,z5,z6]),(0,[z25,z1,z3,z4,z171,z6]),(0,[z1,z38,z241,z4,z32,z6]),(0,[z1,z2,z1484,z4,z5,z6]),(0,[z1,z2,z4,z118,z325,z6]),(0,[z34,z1,z2,z256,z5,z6])],[(0,[z20,z2,z3,z5,z6,z1214]),(0,[z20,z2,z3,z5,z6,z436]),(0,[z1,z362,z16,z2,z5,z6]),(0,[z34,z1,z54,z2,z3,z5]),(0,[z1,z2,z4,z5,z6,z1485])],[(0,[z74,z252,z198,z4,z5,z6]),(0,[z268,z11,z2,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z48]),(0,[z1,z2,z370,z195,z5,z6])],[(0,[z50,z74,z3,z4,z5,z82]),(0,[z1,z2,z3,z4,z5,z1486]),(0,[z1,z2,z117,z4,z5,z6]),(0,[z34,z1,z16,z2,z5,z6]),(0,[z1,z2,z4,z118,z72,z6]),(0,[z1,z2,z4,z1487,z118,z6])],[(0,[z1,z2,z4,z1454,z5,z6]),(0,[z1,z2,z117,z4,z200,z5]),(0,[z1,z124,z2,z729,z5,z6])],[],[],[(0,[z315,z1,z11,z2,z4,z6]),(0,[z1488,z1,z3,z4,z5,z6]),(0,[z1,z2,z1489,z4,z365,z6]),(0,[z1,z2,z720,z4,z5,z6]),(0,[z1,z2,z242,z115,z4,z5]),(0,[z1,z2,z3,z729,z5,z6]),(0,[z1490,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z1491,z6])],[],[(0,[z1,z2,z3,z4,z1492,z5]),(0,[z1493,z2,z3,z4,z5,z6]),(0,[z1,z1036,z2,z3,z4,z6])],[(0,[z1,z2,z3,z785,z5,z6]),(0,[z1,z2,z4,z118,z136,z6]),(0,[z1,z2,z3,z5,z6,z1494]),(0,[z1,z2,z443,z4,z5,z6])],[(0,[z74,z2,z87,z4,z5,z6]),(0,[z1,z2,z3,z1495,z5,z6])],[(0,[z20,z98,z3,z4,z5,z6])],[(0,[z20,z2,z242,z4,z5,z72]),(0,[z1,z2,z3,z5,z6,z737]),(0,[z271,z1,z2,z4,z118,z6])],[(0,[z1496,z20,z2,z3,z5,z6]),(0,[z1,z1497,z2,z4,z5,z6]),(0,[z1,z2,z1498,z4,z5,z6]),(0,[z472,z1,z11,z2,z4,z6]),(1,[z1,z2,z4,z5,z849])],[(0,[z74,z2,z4,z5,z72,z6]),(1,[z74,z2,z4,z118,z6]),(0,[z1,z2,z1041,z4,z5,z6]),(0,[z34,z2,z3,z134,z5,z6]),(0,[z1,z300,z4,z5,z6,z287])],[(0,[z1,z2,z252,z4,z118,z6]),(0,[z50,z34,z19,z1,z3,z5]),(0,[z590,z1,z175,z2,z5,z6]),(1,[z1,z3,z4,z733,z6]),(0,[z25,z1,z2,z133,z4,z6]),(0,[z50,z1,z3,z4,z230,z82]),(0,[z1499,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z6,z1452]),(0,[z9,z2,z4,z5,z325,z6]),(0,[z1,z2,z4,z118,z100,z6])],[(0,[z76,z2,z4,z15,z5,z163]),(0,[z76,z2,z3,z5,z436,z163]),(0,[z1,z68,z84,z5,z48,z6]),(0,[z1,z2,z4,z1500,z118,z6]),(0,[z67,z1,z3,z4,z14,z28])],[(0,[z74,z20,z3,z4,z5,z6]),(0,[z77,z2,z3,z4,z5,z469]),(0,[z81,z11,z2,z4,z5,z6]),(0,[z1,z16,z2,z4,z5,z202]),(0,[z1,z2,z4,z5,z6,z772])],[(0,[z1,z395,z2,z110,z4,z6]),(0,[z1,z16,z2,z61,z5,z6]),(0,[z2,z3,z4,z5,z1501,z6]),(0,[z170,z1,z11,z2,z5,z6]),(0,[z1,z2,z756,z3,z4,z5])],[(0,[z1,z2,z3,z365,z6,z436])],[(0,[z2,z3,z4,z5,z6,z1502]),(0,[z81,z2,z3,z4,z230,z6]),(0,[z1,z54,z3,z4,z582,z5]),(0,[z1,z2,z4,z629,z5,z72])],[(0,[z74,z11,z2,z105,z5,z6]),(0,[z111,z2,z83,z4,z5,z6])],[(0,[z1503,z1,z2,z3,z5,z6]),(0,[z2,z4,z15,z5,z235,z6]),(0,[z1223,z2,z3,z4,z5,z6])]],
   [[(0,[z76,z2,z3,z4,z5,z491]),(0,[z11,z2,z1187,z4,z5,z6]),(0,[z1,z2,z4,z218,z5,z301]),(0,[z1,z2,z3,z5,z6,z880])],[(0,[z1,z54,z2,z874,z3,z5])],[(0,[z1,z2,z4,z1504,z5,z6]),(0,[z1,z4,z5,z72,z6,z220])],[(0,[z1499,z1,z16,z2,z4,z6]),(0,[z1,z16,z2,z5,z72,z48])],[(0,[z1,z2,z1051,z4,z5,z6]),(0,[z31,z11,z2,z4,z5,z6]),(0,[z1,z2,z4,z1270,z72,z6])],[(0,[z20,z2,z3,z4,z1249,z6]),(0,[z50,z1,z2,z3,z112,z5]),(0,[z1,z124,z2,z426,z5,z6]),(0,[z34,z1,z2,z5,z89,z6]),(0,[z33,z1,z2,z4,z118,z6])],[(0,[z1,z2,z3,z4,z1219,z6]),(0,[z1,z300,z2,z4,z14,z28])],[(0,[z62,z1,z70,z2,z4,z6]),(0,[z1,z2,z176,z4,z5,z6])],[(0,[z50,z74,z16,z2,z4,z5]),(0,[z869,z2,z3,z4,z5,z6]),(0,[z20,z2,z4,z5,z6,z229]),(0,[z7,z2,z8,z4,z5,z6]),(0,[z1,z2,z1505,z4,z5,z6]),(0,[z1,z16,z54,z4,z5,z63]),(0,[z1,z2,z143,z5,z72,z6]),(0,[z34,z1,z2,z3,z1506,z6]),(0,[z1,z2,z3,z1185,z48,z6])],[(0,[z74,z2,z1018,z4,z5,z6]),(0,[z1,z2,z3,z137,z48,z6]),(0,[z2,z3,z526,z5,z194,z6]),(0,[z1,z2,z4,z1507,z72,z6])],[(0,[z74,z130,z3,z4,z5,z6])],[(0,[z74,z2,z3,z112,z5,z6]),(0,[z875,z2,z3,z4,z5,z6]),(0,[z158,z1,z2,z4,z428,z6]),(0,[z1508,z2,z3,z4,z5,z6]),(0,[z1,z2,z27,z4,z191,z6])],[(0,[z74,z34,z252,z3,z5,z6]),(0,[z3,z4,z5,z6,z220,z421]),(0,[z50,z34,z1,z3,z5,z82])],[(0,[z1,z2,z3,z4,z1509,z6]),(0,[z1,z2,z1510,z3,z4,z5]),(0,[z1511,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1328,z5,z6]),(0,[z50,z1,z2,z3,z195,z5])],[(0,[z268,z2,z3,z44,z5,z6]),(0,[z25,z1,z11,z2,z48,z6]),(0,[z2,z3,z165,z5,z48,z6]),(0,[z1,z2,z443,z97,z5,z48])],[(0,[z2,z3,z4,z5,z194,z6]),(1,[z1,z716,z2,z4,z6]),(0,[z2,z3,z4,z5,z6,z1512])],[(0,[z1,z2,z4,z1513,z118,z6])],[(0,[z1,z2,z3,z1514,z5,z6]),(0,[z2,z3,z189,z116,z5,z6])],[(0,[z20,z2,z4,z187,z5,z6]),(0,[z65,z142,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1515]),(0,[z1,z2,z3,z57,z5,z6]),(0,[z2,z3,z5,z194,z48,z6]),(0,[z1,z2,z4,z5,z1516,z6])],[(0,[z50,z1,z368,z3,z4,z5]),(0,[z34,z1237,z2,z3,z5,z6])],[(0,[z74,z2,z3,z143,z5,z6]),(0,[z1,z68,z2,z4,z118,z6]),(0,[z272,z1,z2,z426,z5,z6])],[(0,[z601,z2,z3,z477,z5,z6]),(0,[z1,z2,z4,z5,z1517,z6]),(0,[z1,z124,z2,z520,z5,z6]),(0,[z34,z396,z2,z15,z5,z6]),(0,[z1,z326,z2,z5,z48,z6])],[(0,[z25,z1,z4,z93,z26,z6])],[(0,[z1,z2,z4,z5,z1518,z6]),(0,[z1,z2,z526,z93,z5,z6])],[(0,[z1,z2,z1519,z3,z4,z6]),(0,[z1,z2,z4,z118,z6,z163]),(0,[z1,z1036,z2,z4,z5,z6]),(0,[z1,z2,z4,z1520,z5,z6]),(0,[z1,z2,z4,z993,z72,z6])],[(0,[z34,z1,z2,z3,z5,z491]),(0,[z34,z1,z70,z2,z3,z6])],[(0,[z20,z2,z366,z4,z5,z6]),(0,[z1,z2,z526,z5,z72,z6])],[(0,[z65,z2,z530,z42,z5,z6]),(0,[z594,z16,z2,z4,z5,z6]),(0,[z1,z11,z2,z4,z230,z6])],[(0,[z1,z2,z746,z216,z4,z6]),(0,[z34,z1,z11,z2,z126,z6]),(0,[z1,z2,z242,z5,z72,z48])],[(0,[z34,z1,z2,z156,z5,z6]),(0,[z1,z2,z115,z57,z5,z6]),(0,[z1,z11,z2,z4,z113,z6])]],
   [[(0,[z1,z2,z4,z93,z5,z6]),(0,[z1,z2,z3,z4,z1430,z6]),(0,[z1,z124,z2,z69,z5,z6])],[(0,[z19,z1,z2,z4,z118,z6]),(0,[z1,z2,z215,z548,z3,z5])],[(0,[z1521,z1,z2,z3,z5,z6])],[(0,[z1,z362,z2,z215,z3,z5]),(0,[z1,z2,z222,z4,z5,z6])],[(0,[z1,z2,z222,z4,z200,z5]),(0,[z34,z1,z2,z3,z174,z79])],[(0,[z2,z4,z15,z5,z6,z13])],[(0,[z34,z1,z2,z260,z3,z5]),(0,[z1,z2,z3,z216,z42,z6]),(0,[z109,z1,z2,z4,z428,z6])],[(0,[z1,z2,z1522,z4,z5,z6])],[(0,[z11,z2,z4,z5,z235,z6])],[(0,[z1,z2,z3,z808,z5,z6]),(0,[z1,z2,z3,z5,z6,z219]),(0,[z1,z2,z4,z118,z6,z161])],[(0,[z362,z20,z2,z3,z5,z6]),(0,[z815,z2,z3,z4,z5,z6])],[],[(0,[z1,z2,z4,z5,z1523,z6]),(0,[z1,z16,z54,z2,z57,z5]),(0,[z142,z11,z2,z4,z5,z6]),(0,[z1,z2,z398,z5,z72,z6]),(0,[z33,z1,z2,z589,z5,z6]),(0,[z214,z2,z3,z4,z14,z28])],[(0,[z1,z2,z3,z5,z6,z223]),(0,[z1,z1524,z2,z4,z5,z6]),(0,[z1,z2,z1525,z4,z5,z6])],[(0,[z67,z74,z3,z4,z5,z6])],[(0,[z74,z20,z198,z4,z5,z6]),(0,[z50,z74,z11,z4,z5,z6]),(0,[z1526,z1,z2,z3,z5,z6]),(0,[z1,z2,z1527,z4,z5,z6])],[(0,[z1,z1528,z2,z3,z5,z6]),(0,[z50,z1,z3,z4,z5,z724])],[(0,[z2,z768,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z1529,z6]),(0,[z272,z1,z2,z69,z5,z6]),(0,[z34,z1073,z2,z3,z5,z6])],[(0,[z1,z2,z530,z5,z48,z6]),(0,[z1,z2,z215,z3,z811,z5]),(0,[z1,z2,z4,z5,z6,z1530]),(0,[z25,z1,z3,z330,z4,z6]),(0,[z1,z2,z1531,z4,z5,z6]),(0,[z2,z3,z4,z5,z1532,z6]),(0,[z1,z2,z3,z1533,z5,z6])],[(0,[z65,z2,z3,z105,z5,z6]),(0,[z12,z3,z92,z134,z5,z6]),(0,[z25,z1,z3,z26,z48,z6]),(0,[z1,z2,z3,z4,z174,z686]),(0,[z34,z1097,z2,z3,z5,z6])],[(0,[z1,z2,z1534,z4,z5,z6]),(0,[z1,z2,z1535,z4,z5,z6])],[(0,[z74,z2,z4,z218,z5,z6]),(0,[z70,z20,z2,z3,z4,z6]),(0,[z1,z2,z4,z256,z5,z6])],[(0,[z74,z11,z38,z2,z4,z6]),(0,[z76,z3,z4,z5,z220,z163])],[(0,[z1,z2,z3,z4,z1101,z6]),(0,[z16,z20,z2,z5,z48,z6]),(0,[z1,z2,z4,z5,z6,z1536]),(0,[z1,z2,z4,z118,z1537,z6])],[(0,[z60,z2,z4,z296,z5,z6]),(0,[z410,z2,z3,z44,z5,z6]),(0,[z109,z2,z3,z4,z563,z6]),(0,[z1,z2,z3,z112,z5,z6])],[(0,[z76,z2,z3,z4,z5,z560]),(0,[z34,z1,z16,z2,z5,z151])],[(0,[z1,z2,z3,z4,z79,z88])],[(0,[z74,z3,z4,z582,z5,z6]),(0,[z1,z2,z3,z1538,z4,z6]),(0,[z1,z2,z3,z4,z807,z6]),(0,[z1,z2,z4,z1539,z5,z6]),(0,[z34,z1,z2,z3,z216,z6]),(0,[z1,z2,z3,z1540,z5,z6]),(0,[z1,z2,z4,z5,z6,z1541])],[(0,[z1,z2,z1109,z4,z5,z6]),(0,[z1,z2,z3,z4,z1542,z6]),(0,[z34,z1,z11,z2,z174,z6])],[(0,[z1,z2,z3,z4,z137,z6]),(0,[z1,z2,z43,z283,z5,z6]),(0,[z1,z2,z4,z1543,z5,z6])],[(0,[z1,z2,z61,z15,z5,z6]),(0,[z1,z2,z4,z5,z1544,z6]),(0,[z109,z2,z3,z4,z506,z6])],[(0,[z1,z16,z2,z173,z4,z5]),(0,[z1,z11,z2,z41,z4,z6]),(0,[z2,z3,z4,z5,z6,z1545]),(0,[z1,z2,z4,z200,z15,z5]),(0,[z1,z261,z2,z3,z4,z14]),(0,[z1,z2,z1546,z4,z5,z6])]],
   [[(0,[z1,z2,z41,z4,z72,z6]),(0,[z1435,z2,z3,z4,z5,z6]),(0,[z1,z11,z2,z174,z48,z6])],[(0,[z214,z11,z2,z3,z4,z6]),(0,[z34,z1,z2,z3,z5,z638])],[(0,[z74,z2,z3,z1065,z5,z6])],[(0,[z74,z252,z3,z105,z5,z6]),(0,[z1547,z1,z2,z3,z5,z6]),(0,[z20,z2,z3,z4,z230,z6]),(0,[z2,z3,z1548,z4,z5,z6]),(1,[z50,z1,z3,z4,z246]),(0,[z958,z34,z1,z2,z3,z6]),(0,[z1,z2,z3,z1549,z5,z6])],[],[(0,[z2,z3,z1550,z4,z5,z6]),(0,[z158,z2,z4,z15,z116,z6]),(0,[z1,z2,z216,z4,z15,z6]),(0,[z1,z3,z4,z5,z6,z287]),(0,[z1,z16,z2,z4,z5,z324]),(0,[z1,z11,z2,z15,z48,z6])],[(0,[z74,z2,z3,z97,z5,z48])],[(0,[z1,z2,z4,z1118,z5,z6]),(0,[z1,z2,z5,z226,z6,z436]),(0,[z1,z12,z3,z694,z5,z6])],[(0,[z1,z70,z2,z4,z69,z6]),(0,[z1,z2,z3,z5,z6,z883])],[(0,[z74,z2,z1070,z3,z4,z6]),(0,[z16,z20,z54,z2,z4,z5]),(0,[z1,z2,z1325,z3,z5,z6]),(0,[z109,z285,z2,z3,z4,z6]),(0,[z590,z1,z16,z2,z5,z6]),(0,[z1,z2,z4,z1551,z5,z6])],[(0,[z20,z2,z548,z3,z5,z6]),(0,[z20,z2,z3,z66,z5,z6]),(0,[z1,z2,z4,z5,z1552,z6]),(0,[z1,z2,z3,z1553,z5,z6])],[(0,[z74,z2,z3,z1554,z5,z6]),(0,[z40,z2,z3,z4,z5,z423]),(0,[z25,z3,z4,z194,z26,z6]),(0,[z1,z2,z110,z4,z118,z6]),(0,[z1,z11,z2,z1344,z5,z6]),(0,[z34,z1464,z2,z3,z5,z6])],[(0,[z74,z252,z489,z4,z5,z6]),(0,[z1,z11,z2,z4,z482,z6]),(0,[z1,z2,z3,z4,z1555,z6]),(0,[z1,z2,z3,z1556,z5,z6]),(0,[z34,z1,z2,z15,z5,z161]),(0,[z2,z3,z1557,z4,z5,z6]),(0,[z1470,z2,z3,z195,z5,z6])],[(0,[z62,z1,z362,z2,z5,z6]),(0,[z25,z1,z3,z4,z26,z6]),(0,[z1448,z1,z2,z3,z171,z5]),(0,[z34,z1,z2,z5,z6,z229])],[(0,[z74,z11,z2,z5,z48,z6]),(0,[z1,z2,z3,z5,z48,z469]),(0,[z628,z1,z11,z2,z4,z6]),(0,[z11,z2,z4,z5,z6,z13]),(0,[z1,z2,z4,z191,z79,z6])],[(0,[z1,z11,z2,z517,z5,z6]),(0,[z1,z2,z3,z5,z6,z1558]),(0,[z302,z1,z2,z4,z118,z6])],[(0,[z34,z1,z2,z3,z5,z478]),(0,[z1,z2,z1064,z232,z4,z6]),(0,[z1,z2,z3,z1459,z5,z6]),(0,[z67,z34,z1,z3,z5,z6])],[(0,[z74,z2,z1082,z4,z5,z6]),(0,[z74,z12,z3,z92,z5,z6]),(0,[z74,z2,z43,z110,z5,z6]),(0,[z20,z3,z4,z273,z5,z6]),(0,[z1,z2,z3,z1559,z5,z6]),(0,[z1,z2,z3,z1560,z4,z5]),(0,[z1,z2,z3,z4,z5,z932])],[(0,[z1,z11,z2,z511,z4,z6]),(0,[z1,z2,z117,z232,z4,z6]),(0,[z1,z11,z2,z4,z6,z319])],[(0,[z2,z3,z4,z5,z838,z6]),(0,[z857,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z89,z6])],[(0,[z1,z2,z1561,z4,z5,z6]),(0,[z403,z2,z3,z4,z171,z5])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z15,z518,z6]),(0,[z50,z1,z3,z5,z48,z82])],[(0,[z1,z2,z3,z4,z200,z5])],[(0,[z2,z249,z379,z3,z4,z6])],[(0,[z34,z1,z2,z187,z5,z6]),(0,[z1,z2,z3,z1010,z5,z6]),(0,[z1,z2,z4,z830,z72,z6])],[(0,[z1,z2,z4,z1562,z5,z6])],[(0,[z20,z2,z489,z4,z5,z6]),(0,[z1,z70,z2,z215,z3,z4]),(0,[z2,z3,z4,z1563,z5,z6]),(0,[z34,z1,z2,z5,z251,z6])],[(0,[z74,z2,z3,z1564,z5,z6]),(0,[z109,z2,z3,z189,z5,z6]),(0,[z1,z2,z249,z4,z15,z6]),(0,[z34,z1,z2,z366,z5,z6]),(0,[z1,z2,z4,z729,z5,z6]),(0,[z16,z2,z1136,z4,z5,z6]),(0,[z1,z578,z2,z5,z48,z6])],[(0,[z34,z1,z2,z173,z3,z5]),(0,[z1,z2,z4,z5,z1565,z6]),(0,[z1,z2,z3,z5,z6,z1566])],[(0,[z1015,z11,z2,z4,z5,z6]),(0,[z96,z2,z212,z4,z5,z6])],[(0,[z1,z1567,z2,z3,z4,z6]),(0,[z1,z11,z261,z2,z4,z6]),(0,[z50,z81,z3,z4,z5,z6])],[(0,[z1,z70,z2,z8,z4,z6]),(0,[z50,z1,z16,z54,z4,z5]),(0,[z34,z142,z2,z5,z72,z6]),(0,[z1,z300,z2,z398,z5,z6])]],
   [[(0,[z1,z2,z115,z4,z5,z6]),(0,[z1,z2,z3,z4,z1568,z6]),(0,[z1,z16,z2,z4,z72,z244]),(0,[z621,z2,z4,z5,z23,z6])],[(0,[z74,z2,z3,z4,z1098,z6]),(0,[z65,z2,z3,z5,z6,z104]),(0,[z1,z2,z27,z366,z4,z6]),(0,[z1,z16,z2,z4,z5,z157]),(0,[z1,z2,z4,z14,z191,z6])],[(0,[z60,z2,z489,z4,z5,z6]),(0,[z1,z2,z1569,z4,z5,z6]),(0,[z1,z11,z2,z4,z342,z6]),(0,[z1,z2,z4,z218,z5,z6])],[(0,[z20,z2,z209,z4,z5,z6]),(0,[z1,z11,z38,z2,z4,z6]),(0,[z1,z11,z2,z4,z126,z6]),(0,[z1,z467,z11,z2,z5,z6])],[(0,[z77,z2,z4,z5,z72,z144])],[(0,[z34,z1,z2,z3,z246,z6])],[(0,[z1,z2,z3,z1570,z5,z6]),(0,[z65,z11,z2,z42,z5,z6]),(0,[z47,z1,z2,z4,z118,z6]),(0,[z1,z2,z1297,z4,z5,z6])],[(0,[z74,z2,z3,z189,z5,z6]),(0,[z20,z2,z905,z4,z5,z6]),(0,[z1,z2,z5,z428,z48,z6]),(0,[z1281,z2,z4,z5,z72,z6])],[(0,[z1,z16,z2,z4,z5,z30]),(0,[z1,z2,z1571,z4,z5,z6]),(0,[z1,z2,z3,z1066,z48,z6])],[(0,[z109,z2,z3,z213,z5,z6]),(0,[z590,z1,z2,z5,z226,z6]),(0,[z1,z2,z375,z15,z5,z6]),(0,[z1572,z2,z3,z4,z5,z6])],[(0,[z74,z16,z2,z4,z5,z6]),(0,[z594,z2,z3,z105,z5,z6]),(0,[z1,z2,z3,z4,z917,z6]),(0,[z1,z2,z4,z1573,z5,z6]),(0,[z1,z2,z1574,z3,z5,z6]),(0,[z1,z2,z3,z1575,z5,z6])],[(0,[z1,z2,z5,z72,z6,z436]),(0,[z1,z2,z390,z15,z5,z6]),(0,[z214,z11,z2,z4,z5,z6]),(0,[z1,z16,z2,z5,z6,z219])],[(0,[z1,z2,z8,z4,z118,z6]),(0,[z1,z70,z2,z3,z48,z6]),(0,[z1,z2,z3,z1058,z5,z6]),(0,[z1,z16,z2,z4,z5,z72])],[],[(0,[z1,z1496,z2,z3,z5,z6]),(0,[z34,z7,z2,z8,z5,z6])],[(0,[z2,z3,z4,z5,z6,z348]),(0,[z1,z38,z366,z4,z32,z6]),(0,[z1,z16,z2,z5,z6,z223])],[(0,[z74,z2,z297,z4,z5,z6]),(0,[z1,z11,z2,z4,z569,z6]),(0,[z1576,z1,z2,z3,z5,z6]),(0,[z268,z2,z4,z5,z72,z6]),(0,[z25,z1,z11,z2,z4,z6]),(0,[z1,z2,z3,z338,z5,z6]),(1,[z1,z2,z4,z174,z428])],[(0,[z1,z2,z4,z1577,z5,z6]),(0,[z1,z531,z84,z4,z5,z6]),(0,[z1,z2,z4,z15,z6,z244])],[(0,[z34,z1,z2,z3,z171,z5]),(0,[z1578,z2,z3,z4,z5,z6])],[(0,[z1579,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z56,z17,z6]),(0,[z34,z2,z3,z5,z6,z348]),(0,[z1,z2,z3,z97,z5,z48]),(0,[z1,z2,z4,z1580,z5,z6])],[(0,[z1,z36,z68,z2,z4,z5]),(0,[z1,z2,z72,z48,z6,z244])],[(0,[z74,z2,z3,z213,z5,z6]),(0,[z20,z2,z3,z517,z5,z6]),(0,[z1,z11,z2,z10,z4,z6]),(0,[z1,z11,z2,z4,z371,z6]),(0,[z1,z2,z1581,z4,z5,z6])],[(0,[z1,z1159,z2,z4,z5,z6]),(0,[z1,z11,z39,z2,z4,z6]),(0,[z11,z2,z4,z6,z348,z28])],[(0,[z1,z2,z1582,z4,z5,z6])],[(0,[z1,z2,z3,z1554,z5,z6]),(0,[z74,z2,z121,z4,z5,z6]),(0,[z1,z2,z84,z4,z118,z6]),(0,[z1,z16,z2,z180,z5,z6]),(0,[z34,z1,z2,z1233,z5,z6])],[(0,[z76,z2,z4,z5,z72,z163]),(0,[z11,z2,z404,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z849])],[(0,[z74,z2,z332,z4,z5,z6]),(0,[z1,z2,z3,z1583,z5,z6]),(0,[z34,z1,z2,z3,z5,z599]),(0,[z1,z11,z2,z216,z4,z6]),(0,[z1,z11,z2,z5,z6,z262])],[(0,[z1,z11,z2,z4,z380,z6])],[(0,[z1,z11,z2,z562,z4,z6]),(0,[z34,z1,z2,z5,z99,z6])],[(0,[z1,z2,z530,z44,z5,z6]),(0,[z31,z38,z3,z4,z32,z6]),(0,[z2,z3,z4,z1584,z5,z6])],[(0,[z245,z2,z215,z3,z4,z5]),(0,[z2,z379,z3,z5,z48,z6]),(0,[z1,z11,z2,z4,z168,z6]),(0,[z1,z2,z297,z180,z5,z6]),(0,[z1,z2,z43,z110,z5,z6]),(0,[z2,z3,z195,z1132,z5,z6])],[(0,[z1,z2,z4,z1585,z5,z6]),(0,[z1,z3,z4,z1586,z5,z6]),(0,[z34,z76,z1,z16,z2,z5]),(0,[z1,z16,z2,z4,z137,z6]),(0,[z1,z68,z215,z84,z4,z5]),(0,[z1,z2,z3,z4,z1506,z6]),(0,[z16,z2,z4,z5,z235,z6]),(0,[z1,z2,z4,z5,z6,z1587])]],
   [[(0,[z74,z2,z241,z4,z5,z6])],[(0,[z74,z59,z3,z4,z5,z6]),(0,[z34,z1,z395,z2,z3,z6]),(0,[z50,z1,z4,z15,z5,z82]),(0,[z81,z2,z4,z5,z72,z6]),(0,[z1,z11,z2,z4,z174,z6]),(0,[z34,z1,z11,z2,z15,z6]),(0,[z396,z11,z2,z4,z5,z6])],[(0,[z1,z2,z1588,z4,z5,z6])],[(0,[z2,z4,z434,z15,z5,z6])],[(0,[z1,z11,z2,z4,z118,z6])],[(0,[z50,z74,z3,z4,z174,z5]),(0,[z205,z34,z1,z2,z3,z5]),(0,[z1,z2,z3,z188,z956,z5]),(0,[z214,z2,z3,z398,z5,z6])],[(0,[z590,z65,z2,z3,z5,z6]),(0,[z109,z343,z1,z2,z4,z6]),(0,[z1,z2,z3,z4,z5,z1589]),(0,[z1,z2,z27,z4,z361,z6])],[(0,[z2,z3,z4,z1590,z5,z6]),(0,[z2,z4,z5,z442,z6,z13]),(0,[z34,z2,z3,z5,z6,z421])],[(0,[z1,z2,z3,z1564,z5,z6]),(0,[z50,z34,z1,z16,z2,z5])],[(0,[z1,z2,z4,z5,z1591,z6]),(0,[z1,z38,z2,z4,z118,z6])],[(0,[z74,z2,z3,z1137,z5,z6]),(0,[z20,z3,z4,z5,z360,z6]),(0,[z1,z2,z3,z4,z1592,z5])],[(0,[z1,z2,z1593,z4,z5,z6]),(0,[z50,z25,z1,z11,z4,z6])],[(0,[z1,z1594,z2,z4,z5,z6])],[(0,[z74,z2,z156,z4,z5,z6]),(0,[z1,z2,z1595,z4,z5,z6])],[(0,[z170,z81,z2,z3,z5,z6]),(0,[z1,z2,z3,z258,z5,z48])],[(0,[z1,z11,z2,z4,z147,z6]),(0,[z2,z4,z15,z1475,z5,z6])],[(0,[z74,z2,z3,z232,z4,z6]),(0,[z1,z2,z1596,z4,z5,z6]),(0,[z1,z12,z2,z117,z5,z6]),(0,[z1,z2,z1597,z4,z5,z6]),(0,[z1,z2,z364,z15,z5,z6])],[(0,[z74,z2,z3,z5,z1145,z6]),(0,[z1,z2,z3,z4,z1598,z6]),(0,[z1,z2,z212,z4,z5,z6]),(0,[z1,z2,z1599,z4,z118,z6])],[],[(0,[z74,z252,z3,z5,z48,z6]),(0,[z76,z2,z3,z4,z137,z163])],[(0,[z182,z1,z4,z5,z226,z6]),(0,[z34,z1,z2,z3,z764,z6]),(1,[z67,z1,z3,z4,z14])],[(0,[z1,z794,z36,z2,z3,z5]),(0,[z1,z2,z4,z5,z1600,z6])],[(0,[z1,z2,z4,z118,z116,z6]),(0,[z77,z2,z3,z4,z5,z144]),(0,[z1601,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z1602,z5,z6])],[(0,[z74,z2,z249,z3,z4,z6]),(0,[z1,z16,z2,z4,z5,z6]),(0,[z20,z2,z4,z361,z5,z6]),(0,[z65,z2,z3,z279,z5,z6]),(0,[z1,z2,z3,z5,z6,z1603]),(0,[z1,z2,z3,z1103,z5,z6]),(0,[z1,z12,z92,z15,z5,z6])],[(0,[z20,z2,z3,z4,z365,z6]),(0,[z1,z70,z2,z43,z4,z6]),(0,[z47,z1,z3,z887,z5,z6]),(0,[z1,z16,z2,z4,z200,z5]),(0,[z1,z2,z180,z15,z5,z6]),(0,[z1,z54,z209,z4,z5,z63]),(0,[z67,z1,z3,z5,z6,z262])],[(0,[z1,z2,z3,z1195,z5,z6]),(0,[z1,z1604,z2,z4,z5,z6]),(0,[z1281,z2,z3,z4,z5,z6])],[(0,[z74,z2,z3,z364,z5,z6]),(0,[z74,z158,z11,z2,z4,z6]),(0,[z1,z2,z133,z4,z5,z6]),(0,[z1,z2,z56,z15,z17,z6])],[(0,[z1,z2,z4,z1605,z5,z6]),(0,[z1,z16,z2,z4,z5,z304]),(0,[z1,z124,z2,z176,z5,z6]),(0,[z1,z2,z43,z461,z5,z6]),(0,[z1,z2,z3,z4,z174,z79])],[(0,[z34,z1,z2,z1372,z3,z6])],[(1,[z2,z3,z4,z838,z6]),(0,[z1,z2,z15,z5,z48,z6])],[(0,[z74,z29,z3,z4,z5,z6]),(0,[z245,z2,z249,z3,z4,z6]),(0,[z170,z2,z3,z5,z6,z13])],[(0,[z403,z2,z3,z5,z48,z6])]],
   [[(0,[z74,z2,z3,z375,z5,z6]),(0,[z20,z2,z3,z216,z4,z6]),(0,[z20,z2,z3,z5,z6,z262]),(0,[z50,z1,z16,z206,z4,z5]),(0,[z227,z2,z812,z4,z5,z6]),(0,[z34,z396,z2,z3,z5,z6])],[(0,[z20,z2,z3,z5,z48,z6]),(0,[z74,z2,z3,z195,z5,z6]),(0,[z1,z2,z189,z15,z5,z6]),(0,[z2,z404,z3,z5,z48,z6])],[(0,[z74,z679,z3,z4,z5,z6]),(0,[z50,z1,z2,z443,z4,z5]),(0,[z1,z2,z4,z1421,z72,z6])],[(0,[z74,z47,z3,z85,z5,z6]),(0,[z1,z405,z4,z5,z276,z6]),(0,[z34,z1,z2,z3,z14,z28])],[],[(0,[z20,z2,z27,z4,z15,z6]),(0,[z1,z2,z8,z61,z5,z6]),(0,[z1,z2,z121,z4,z5,z6]),(0,[z16,z2,z4,z5,z6,z13]),(0,[z1,z2,z1460,z4,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1111]),(0,[z337,z1,z2,z117,z4,z5]),(0,[z67,z1,z3,z4,z14,z5])],[(0,[z20,z572,z3,z4,z5,z6]),(0,[z1,z2,z332,z4,z5,z6]),(0,[z34,z1,z2,z3,z5,z640])],[],[(0,[z74,z1165,z2,z4,z5,z6]),(0,[z337,z268,z2,z3,z4,z5]),(0,[z1,z2,z3,z5,z1606,z6]),(0,[z50,z1,z16,z4,z5,z82]),(0,[z227,z2,z3,z5,z48,z6])],[(0,[z74,z2,z198,z213,z5,z6]),(0,[z20,z2,z3,z4,z118,z6]),(0,[z2,z379,z4,z15,z5,z6]),(0,[z31,z2,z1451,z4,z5,z6]),(0,[z1073,z2,z3,z4,z5,z6])],[(0,[z74,z34,z54,z2,z3,z5]),(0,[z11,z20,z2,z4,z486,z6]),(0,[z76,z2,z3,z4,z5,z163]),(0,[z182,z76,z3,z4,z5,z163]),(0,[z182,z1,z11,z4,z5,z6]),(0,[z1,z2,z4,z1607,z5,z6]),(0,[z1,z2,z4,z246,z15,z6]),(0,[z1608,z2,z3,z4,z5,z6])],[(0,[z74,z34,z2,z3,z5,z48]),(0,[z74,z3,z4,z5,z684,z6]),(0,[z341,z182,z3,z4,z5,z6]),(0,[z1,z70,z68,z84,z4,z6]),(0,[z47,z1,z16,z85,z5,z6]),(0,[z2,z4,z5,z72,z6,z13]),(0,[z34,z1,z2,z3,z6,z244])],[(0,[z74,z34,z16,z2,z5,z6]),(0,[z1,z2,z241,z4,z5,z6]),(0,[z1,z54,z2,z370,z4,z5]),(0,[z1,z16,z405,z2,z4,z5])],[(0,[z549,z2,z3,z4,z448,z6]),(0,[z86,z16,z2,z44,z5,z6]),(0,[z1,z1609,z2,z4,z5,z6]),(0,[z1,z1610,z2,z4,z5,z6])],[(0,[z1,z1611,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1612,z6])],[(0,[z65,z2,z42,z5,z72,z6]),(0,[z25,z1,z2,z4,z428,z6]),(0,[z1,z2,z4,z6,z229,z244])],[(0,[z74,z2,z4,z5,z226,z6]),(0,[z1,z2,z994,z4,z5,z6]),(0,[z142,z2,z368,z3,z5,z6])],[(0,[z2,z3,z1613,z4,z5,z6]),(0,[z768,z252,z3,z4,z5,z6]),(0,[z1,z1614,z2,z3,z4,z5]),(0,[z109,z2,z3,z136,z48,z6]),(0,[z1,z2,z249,z4,z72,z6]),(0,[z2,z4,z134,z5,z72,z6]),(0,[z1,z16,z2,z338,z5,z6])],[(0,[z1,z2,z3,z1317,z5,z6]),(0,[z81,z3,z4,z5,z63,z6]),(0,[z1615,z2,z3,z4,z5,z6]),(0,[z142,z2,z4,z5,z72,z6])],[(0,[z1,z2,z3,z1616,z4,z6]),(0,[z1,z16,z2,z249,z4,z6])],[(0,[z1,z2,z3,z365,z48,z6]),(0,[z1,z2,z4,z365,z1390,z6]),(0,[z1,z16,z2,z56,z17,z6]),(0,[z1,z16,z2,z97,z5,z48])],[(0,[z1,z2,z3,z5,z6,z1617]),(0,[z2,z3,z42,z514,z5,z6]),(0,[z1,z2,z3,z1618,z5,z6])],[(0,[z1462,z2,z3,z4,z5,z6]),(0,[z182,z1,z3,z5,z6,z436]),(0,[z1,z2,z27,z15,z48,z6]),(0,[z1,z2,z3,z327,z5,z48])],[(0,[z1619,z2,z3,z4,z5,z6])],[(0,[z74,z2,z4,z5,z1181,z6]),(0,[z74,z16,z2,z4,z5,z151]),(0,[z20,z38,z3,z4,z32,z6]),(0,[z50,z81,z3,z4,z5,z82])],[(0,[z74,z2,z713,z4,z5,z6]),(0,[z74,z2,z418,z4,z5,z6]),(0,[z74,z2,z4,z72,z6,z244]),(0,[z1,z2,z1620,z4,z5,z6])],[(0,[z1621,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1622,z5,z6]),(0,[z1,z16,z2,z4,z5,z849])],[(0,[z1,z11,z2,z4,z94,z6]),(0,[z34,z1,z3,z5,z6,z287])],[(0,[z1,z11,z2,z61,z5,z6]),(0,[z1,z2,z3,z4,z1623,z5]),(0,[z47,z268,z3,z85,z5,z6]),(0,[z31,z3,z4,z5,z63,z6])],[(0,[z11,z20,z2,z4,z5,z6]),(0,[z74,z718,z2,z198,z4,z6]),(0,[z1,z2,z61,z5,z72,z6]),(0,[z1,z2,z3,z887,z5,z6]),(0,[z1,z2,z256,z5,z48,z6])],[(0,[z74,z252,z4,z15,z5,z6]),(0,[z1,z2,z1624,z3,z4,z5]),(0,[z25,z1,z11,z4,z63,z6]),(0,[z1,z2,z418,z5,z6,z223]),(0,[z1,z2,z146,z100,z72,z6]),(0,[z2,z3,z165,z100,z5,z6])]],
   [[(0,[z467,z20,z2,z3,z5,z6])],[(0,[z1,z2,z4,z72,z6,z1339])],[(0,[z18,z2,z489,z4,z5,z6]),(0,[z1,z2,z4,z118,z276,z6]),(0,[z1,z2,z138,z4,z118,z6])],[],[(1,[z2,z3,z870,z5,z6]),(0,[z1076,z337,z1,z2,z4,z5]),(0,[z2,z3,z4,z188,z5,z194]),(0,[z1,z16,z938,z2,z4,z6]),(0,[z142,z2,z3,z113,z5,z6])],[(0,[z1,z2,z3,z4,z6,z818]),(0,[z2,z4,z15,z5,z194,z6]),(0,[z1,z2,z4,z5,z6,z1625]),(0,[z1,z2,z4,z258,z5,z72])],[(0,[z1,z2,z1436,z4,z5,z6]),(0,[z1,z1626,z2,z4,z5,z6]),(0,[z1,z11,z2,z4,z15,z6])],[(0,[z1,z1627,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1628,z6]),(0,[z590,z142,z2,z3,z5,z6]),(0,[z1,z2,z3,z364,z5,z6]),(0,[z1,z2,z133,z4,z6,z28])],[(0,[z74,z326,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z1016,z6]),(0,[z1,z1629,z2,z4,z5,z6]),(0,[z2,z3,z434,z5,z48,z6]),(0,[z1,z2,z27,z4,z1045,z6]),(0,[z1,z2,z1630,z3,z5,z6]),(0,[z1,z2,z3,z4,z79,z932])],[(0,[z1,z11,z2,z4,z568,z6])],[(0,[z1,z2,z4,z5,z99,z6])],[(0,[z1,z2,z3,z5,z6,z1631]),(0,[z403,z2,z4,z15,z5,z6])],[(0,[z11,z20,z2,z4,z631,z6]),(0,[z1,z2,z3,z1632,z5,z6])],[(0,[z20,z2,z4,z15,z5,z6]),(0,[z7,z377,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z1633,z6]),(0,[z1,z70,z2,z3,z4,z6]),(0,[z1,z2,z3,z5,z1634,z6]),(0,[z2,z404,z4,z15,z5,z6]),(0,[z1,z12,z2,z4,z118,z6])],[(0,[z74,z2,z3,z4,z1204,z6]),(0,[z50,z16,z20,z2,z4,z5]),(0,[z1,z1635,z2,z4,z5,z6]),(0,[z1,z2,z3,z195,z5,z6])],[(0,[z74,z2,z3,z5,z1207,z6]),(0,[z50,z74,z3,z4,z5,z63]),(0,[z50,z170,z1,z3,z5,z82]),(0,[z34,z1,z300,z2,z5,z6])],[(0,[z74,z744,z2,z4,z5,z6]),(0,[z1,z70,z2,z548,z3,z6]),(0,[z16,z2,z404,z4,z5,z6]),(0,[z11,z2,z4,z134,z5,z6]),(0,[z1,z2,z3,z56,z310,z6]),(0,[z1636,z1,z2,z4,z5,z6]),(0,[z1,z2,z27,z4,z6,z229]),(0,[z34,z1,z2,z166,z5,z6])],[(0,[z36,z20,z2,z3,z4,z5]),(0,[z1,z16,z2,z390,z5,z6]),(0,[z34,z1,z2,z249,z3,z6]),(0,[z1,z2,z3,z4,z1637,z6])],[(0,[z152,z2,z3,z213,z5,z6]),(0,[z1,z2,z1070,z198,z4,z6]),(0,[z25,z1,z2,z4,z118,z6]),(0,[z1,z2,z115,z364,z5,z6]),(0,[z142,z124,z2,z3,z5,z6]),(0,[z1306,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z1638,z5,z6]),(0,[z50,z1,z16,z4,z32,z5]),(0,[z34,z988,z2,z3,z5,z6])],[(0,[z549,z1,z11,z2,z4,z6]),(0,[z74,z2,z3,z5,z6,z436]),(0,[z1,z16,z2,z4,z5,z491]),(0,[z25,z1,z3,z4,z439,z6])],[(0,[z1,z2,z1489,z4,z5,z6]),(0,[z2,z3,z4,z246,z6,z13]),(0,[z227,z2,z4,z15,z5,z6]),(0,[z34,z1,z2,z3,z5,z161]),(0,[z1,z2,z370,z5,z48,z6])],[(0,[z1,z2,z3,z4,z1639,z6]),(0,[z1,z2,z3,z1640,z5,z6]),(0,[z1,z54,z3,z5,z48,z63]),(0,[z1,z54,z2,z725,z4,z5]),(0,[z1,z2,z242,z4,z5,z849])],[(0,[z1,z2,z198,z213,z5,z6]),(0,[z1,z2,z1641,z4,z5,z6]),(0,[z1,z68,z84,z4,z5,z6]),(0,[z34,z1,z2,z5,z428,z6])],[(0,[z1,z2,z1642,z4,z5,z6]),(0,[z77,z16,z2,z4,z5,z144]),(0,[z50,z343,z1,z2,z4,z5]),(0,[z1,z2,z4,z184,z118,z6])],[(0,[z481,z1,z3,z85,z5,z6]),(0,[z1,z2,z3,z1643,z5,z6]),(0,[z1,z2,z4,z5,z72,z593])],[(0,[z182,z65,z3,z4,z5,z6])],[(0,[z74,z2,z3,z1222,z5,z6])],[(0,[z1,z2,z1644,z4,z5,z6]),(0,[z1,z2,z3,z4,z246,z6])],[(0,[z1,z3,z4,z5,z1645,z6]),(0,[z1,z2,z3,z230,z48,z6]),(0,[z1,z16,z2,z4,z174,z79]),(0,[z1,z3,z5,z48,z6,z287])],[(0,[z1,z2,z3,z4,z5,z1646]),(0,[z1,z2,z3,z4,z1647,z6]),(0,[z1,z2,z3,z4,z1507,z6]),(0,[z1,z2,z1648,z4,z5,z6]),(0,[z34,z1,z2,z3,z188,z5])],[(0,[z1,z2,z121,z390,z5,z6]),(0,[z1,z2,z3,z1649,z5,z6]),(0,[z1,z1650,z2,z4,z5,z6]),(0,[z1,z2,z4,z1651,z5,z6]),(0,[z2,z3,z232,z4,z434,z6]),(0,[z1652,z1,z2,z4,z118,z6]),(0,[z1,z2,z1653,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 453) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 453).take 449) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 902).take 446) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1348).take 450) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb4 : chunkB SB 1 ((bkA.flatten.flatten.drop 1798).take 28) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1826)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [453, 449, 446, 450, 28] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_cons pb4 (windowsG_nil pbend)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 106).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 106).take 120).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 226).take 119).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 345).take 114).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 459).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 566).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 673).take 111).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc7 : chunkOK 5 ((bkB.flatten.drop 784).take 127).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc8 : chunkOK 5 ((bkB.flatten.drop 911).take 113).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 1024)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [106, 120, 119, 114, 107, 107, 111, 127, 113] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_cons pc7 (windowsF_cons pc8 (windowsF_nil pcend)))))))))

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

end PEqualNP.Outside.L_meta_83309

theorem PEqualNP.Outside.L_meta_83309 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903367336 * 2 ^ 32 + 3363866624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903367336 * 2 ^ 32 + 3363866624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83309.solve