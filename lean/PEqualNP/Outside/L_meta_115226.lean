import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115226

namespace V7Cut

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

def keepChoices {α : Type} (a b : α) (r : List α) : List (List α) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {α : Type} [DecidableEq α] {ws r : List α} {a b : α} {needed : Finset α}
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

theorem singleton_list {α : Type} [DecidableEq α] {goal : α} {ws : List α} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def opsN (M x y : ℕ) : List ℕ :=
  [Nat.land x y, Nat.lor x y, Nat.land x (Nat.xor M y), Nat.land y (Nat.xor M x)]

abbrev basicOps (M : ℕ) (a b : ℕ) : Finset ℕ := (opsN M a b).toFinset

def sepN (P F x : ℕ) : ℕ := Nat.land (Nat.xor (Nat.shiftRight x P) x) F

def cutsN (P F : ℕ) (ws : List ℕ) : ℕ := ws.foldr (fun w v => Nat.lor (sepN P F w) v) 0

def differs (P i w : ℕ) : Prop := w.testBit (P + i) ≠ w.testBit i

theorem ops_differs {N P M i a b z : ℕ} (hM : M = 2 ^ N - 1) (hi : P + i < N) (hz : z ∈ basicOps M a b)
    (hd : differs P i z) : differs P i a ∨ differs P i b := by
  subst hM
  have h2 : i < N := by omega
  simp only [basicOps, opsN, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hz
  simp only [differs] at hd ⊢
  by_contra hcon
  simp only [not_or, ne_eq, not_not] at hcon
  obtain ⟨ha, hb⟩ := hcon
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp [Nat.testBit_two_pow_sub_one, hi, h2, ha, hb] at hd

theorem differs_compl {N P M i G : ℕ} (hM : M = 2 ^ N - 1) (hi : P + i < N) (hd : differs P i G) :
    differs P i (M ^^^ G) := by
  subst hM
  have h2 : i < N := by omega
  simp only [differs] at hd ⊢
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi, h2, decide_true, Bool.true_xor]
  revert hd
  cases G.testBit (P + i) <;> cases G.testBit i <;> decide

theorem cuts_sep_bit (P i : ℕ) (hi : i < P) (w : ℕ) :
    (sepN P (2 ^ P - 1) w).testBit i = true ↔ differs P i w := by
  simp only [sepN, differs, Nat.land_eq, Nat.xor_eq, Nat.shiftRight_eq', Nat.testBit_and,
    Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true]
  cases w.testBit (P + i) <;> cases w.testBit i <;> decide

theorem cuts_spec (P i : ℕ) (hi : i < P) (ws : List ℕ) :
    (cutsN P (2 ^ P - 1) ws).testBit i = true ↔ ∃ w ∈ ws, differs P i w := by
  induction ws with
  | nil => simp [cutsN]
  | cons w ws ih =>
    have e : cutsN P (2 ^ P - 1) (w :: ws) = sepN P (2 ^ P - 1) w ||| cutsN P (2 ^ P - 1) ws := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, cuts_sep_bit P i hi, ih]
    simp

theorem cuts_lt (P : ℕ) (ws : List ℕ) : cutsN P (2 ^ P - 1) ws < 2 ^ P := by
  induction ws with
  | nil => exact Nat.two_pow_pos P
  | cons w ws ih =>
    show Nat.lor (sepN P (2 ^ P - 1) w) (cutsN P (2 ^ P - 1) ws) < 2 ^ P
    exact Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos P) Nat.one_pos)) ih

theorem cuts_full {N P M G t k : ℕ} (hM : M = 2 ^ N - 1) (hPN : 2 * P ≤ N)
    (hG : ∀ i < P, differs P i G) (ht : t = G ∨ t = M ^^^ G) {ws : List ℕ}
    (h : live (basicOps M) t k ws.toFinset) : cutsN P (2 ^ P - 1) ws = 2 ^ P - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one P i]
  by_cases hi : i < P
  · have hiN : P + i < N := by omega
    have hd : differs P i t := by
      rcases ht with rfl | rfl
      · exact hG i hi
      · exact differs_compl hM hiN (hG i hi)
    obtain ⟨w, hw, hdw⟩ := live_separates (differs P i) hd
      (fun a b z hz hdz => ops_differs hM hiN hz hdz) h
    rw [decide_eq_true hi]
    exact (cuts_spec P i hi ws).mpr ⟨w, List.mem_toFinset.mp hw, hdw⟩
  · rw [decide_eq_false hi]
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (cuts_lt P ws) (Nat.pow_le_pow_right (by norm_num) (by omega)))

def wordOf (g : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | p :: ps => (bif g p then 1 else 0) + 2 * wordOf g ps

def gather (idx : List ℕ) (w : ℕ) : ℕ := wordOf w.testBit idx

def maskOf : List ℕ → ℕ
  | [] => 0
  | p :: ps => Nat.lor (2 ^ p) (maskOf ps)

theorem testBit_wordOf (g : ℕ → Bool) (ps : List ℕ) (i : ℕ) :
    (wordOf g ps).testBit i = (decide (i < ps.length) && g (ps.getD i 0)) := by
  induction ps generalizing i with
  | nil => simp [wordOf]
  | cons p ps ih =>
    have hb : (bif g p then 1 else 0) < 2 ^ 1 := by cases g p <;> decide
    have e : wordOf g (p :: ps) = 2 ^ 1 * wordOf g ps + (bif g p then 1 else 0) := by
      simp only [wordOf, Nat.pow_one]; omega
    rw [e, Nat.testBit_two_pow_mul_add _ hb]
    cases i with
    | zero => cases h : g p <;> simp [h]
    | succ j => simp [ih]

theorem wordOf_lt (g : ℕ → Bool) (ps : List ℕ) : wordOf g ps < 2 ^ ps.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_wordOf]
  simp [show ¬ i < ps.length by omega]

theorem gather_land (idx : List ℕ) (x y : ℕ) : gather idx (x &&& y) = gather idx x &&& gather idx y := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [gather, testBit_wordOf, Nat.testBit_and]
  cases decide (i < idx.length) <;> simp

theorem gather_lor (idx : List ℕ) (x y : ℕ) : gather idx (x ||| y) = gather idx x ||| gather idx y := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [gather, testBit_wordOf, Nat.testBit_or]
  cases decide (i < idx.length) <;> simp

theorem gather_xor (idx : List ℕ) (x y : ℕ) : gather idx (x ^^^ y) = gather idx x ^^^ gather idx y := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [gather, testBit_wordOf, Nat.testBit_xor]
  cases decide (i < idx.length) <;> simp

theorem testBit_maskOf (ps : List ℕ) (p : ℕ) : (maskOf ps).testBit p = decide (p ∈ ps) := by
  induction ps with
  | nil => simp [maskOf]
  | cons q ps ih =>
    simp only [maskOf, Nat.lor_eq, Nat.testBit_or, ih, Nat.testBit_two_pow, List.mem_cons]
    by_cases h : p = q
    · subst h; simp
    · simp [h, Ne.symm h]

theorem gather_getD_mem {idx : List ℕ} {i : ℕ} (hi : i < idx.length) : idx.getD i 0 ∈ idx := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem gather_mem_getD {idx : List ℕ} {p : ℕ} (hp : p ∈ idx) :
    ∃ i, i < idx.length ∧ idx.getD i 0 = p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  refine ⟨i, hi, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem gather_full {N : ℕ} {idx : List ℕ} (hidx : ∀ p ∈ idx, p < N) :
    gather idx (2 ^ N - 1) = 2 ^ idx.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [gather, testBit_wordOf, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < idx.length
  · rw [decide_eq_true hi, decide_eq_true (hidx _ (gather_getD_mem hi))]
    rfl
  · simp [hi]

theorem gather_bits_eq_iff (x y : ℕ) : x = y ↔ ∀ i, x.testBit i = y.testBit i :=
  ⟨fun h _ => by rw [h], Nat.eq_of_testBit_eq⟩

theorem gather_eq_zero_iff (idx : List ℕ) (w : ℕ) : gather idx w = 0 ↔ w &&& maskOf idx = 0 := by
  rw [gather_bits_eq_iff (gather idx w), gather_bits_eq_iff (w &&& maskOf idx)]
  simp only [gather, testBit_wordOf, Nat.testBit_and, testBit_maskOf, Nat.zero_testBit]
  constructor
  · intro h p
    by_cases hp : p ∈ idx
    · obtain ⟨i, hi, rfl⟩ := gather_mem_getD hp
      have := h i
      simp only [decide_eq_true hi, Bool.true_and] at this
      simp only [this, Bool.false_and]
    · simp [hp]
  · intro h i
    by_cases hi : i < idx.length
    · have := h (idx.getD i 0)
      simp only [decide_eq_true (gather_getD_mem hi), Bool.and_true] at this
      simp only [this, Bool.and_false]
    · simp [hi]

theorem gather_eq_full_iff {N : ℕ} {idx : List ℕ} (hidx : ∀ p ∈ idx, p < N) (w : ℕ) :
    gather idx w = gather idx (2 ^ N - 1) ↔ w &&& maskOf idx = maskOf idx := by
  rw [gather_full hidx, gather_bits_eq_iff (gather idx w), gather_bits_eq_iff (w &&& maskOf idx)]
  simp only [gather, testBit_wordOf, Nat.testBit_and, testBit_maskOf, Nat.testBit_two_pow_sub_one]
  constructor
  · intro h p
    by_cases hp : p ∈ idx
    · obtain ⟨i, hi, rfl⟩ := gather_mem_getD hp
      have := h i
      simp only [decide_eq_true hi, Bool.true_and] at this
      simp only [this, decide_eq_true hp, Bool.and_true]
    · simp [hp]
  · intro h i
    by_cases hi : i < idx.length
    · have := h (idx.getD i 0)
      simp only [decide_eq_true (gather_getD_mem hi), Bool.and_true] at this
      simp only [this, decide_eq_true hi, Bool.and_true]
    · simp [hi]

def pk : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 256 * pk xs

def cst (c w : ℕ) : Bool := Nat.beq (Nat.land w c) 0 || Nat.beq (Nat.land w c) c

def flg (cms : List ℕ) (w : ℕ) : ℕ := pk (cms.map fun c => bif cst c w then 1 else 0)

def sumF (cms : List ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => flg cms w + sumF cms ws

theorem cst_iff {N : ℕ} {idx : List ℕ} (hidx : ∀ p ∈ idx, p < N) (w : ℕ) :
    cst (maskOf idx) w = true ↔ (gather idx w = 0 ∨ gather idx w = gather idx (2 ^ N - 1)) := by
  rw [gather_eq_zero_iff, gather_eq_full_iff hidx]
  simp only [cst, Bool.or_eq_true, Nat.beq_eq, Nat.land_eq]

theorem kill_lor_field (x y a b : ℕ) (hx : x < 256) (hy : y < 256) :
    Nat.lor (x + 256 * a) (y + 256 * b) = Nat.lor x y + 256 * Nat.lor a b := by
  show (x + 256 * a) ||| (y + 256 * b) = (x ||| y) + 256 * (a ||| b)
  have e : (256 : ℕ) = 2 ^ 8 := by norm_num
  rw [e] at hx hy ⊢
  have hxy : x ||| y < 2 ^ 8 := Nat.or_lt_two_pow hx hy
  rw [Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x ||| y)]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
    Nat.testBit_two_pow_mul_add _ hxy]
  by_cases hj : j < 8 <;> simp [hj]

theorem kill_flg_lor (cms : List ℕ) (a b : ℕ) :
    Nat.lor (flg cms a) (flg cms b) = pk (cms.map fun c => bif (cst c a || cst c b) then 1 else 0) := by
  induction cms with
  | nil => simp [flg, pk]
  | cons c cs ih =>
    simp only [flg, List.map_cons, pk] at ih ⊢
    rw [kill_lor_field (bif cst c a then 1 else 0) (bif cst c b then 1 else 0) _ _
      (by cases cst c a <;> decide) (by cases cst c b <;> decide), ih]
    congr 1
    cases cst c a <;> cases cst c b <;> simp

theorem kill_pk_aux (g : ℕ → ℕ) (cms R : List ℕ) (h : List.Forall₂ (fun c r => g c ≤ r) cms R) :
    pk (cms.map g) ≤ pk R ∧
      pk R - pk (cms.map g) = pk (List.zipWith (fun c r => r - g c) cms R) := by
  induction h with
  | nil => simp [pk]
  | @cons c r cs rs hcr _ ih =>
    have hcr' : g c ≤ r := hcr
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.map_cons, List.zipWith_cons_cons, pk]
    rw [← ih2]
    constructor <;> omega

theorem kill_pk (cms R : List ℕ) (a b : ℕ) (h : List.Forall₂ (fun _ r => 1 ≤ r ∧ r < 256) cms R) :
    pk R - Nat.lor (flg cms a) (flg cms b) =
      pk (List.zipWith (fun c r => r - bif (cst c a || cst c b) then 1 else 0) cms R) := by
  have hle : List.Forall₂ (fun c r => (bif (cst c a || cst c b) then 1 else 0) ≤ r) cms R :=
    h.imp (fun c r hr => by
      obtain ⟨h1, _⟩ := hr
      show (bif (cst c a || cst c b) then 1 else 0) ≤ r
      cases (cst c a || cst c b) <;> simp <;> omega)
  rw [kill_flg_lor]
  exact (kill_pk_aux (fun c => bif (cst c a || cst c b) then 1 else 0) cms R hle).2

theorem guard_pk_add (f g : ℕ → ℕ) (cms : List ℕ) :
    pk (cms.map f) + pk (cms.map g) = pk (cms.map fun c => f c + g c) := by
  induction cms with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, pk]
    rw [← ih]
    omega

theorem guard_pk_zero (cms : List ℕ) : pk (cms.map fun _ => 0) = 0 := by
  induction cms with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, pk, ih, Nat.mul_zero, Nat.add_zero]

theorem guard_sumF (cms ws : List ℕ) :
    sumF cms ws = pk (cms.map fun c => ws.countP (fun w => cst c w)) := by
  induction ws with
  | nil =>
    simp only [sumF, List.countP_nil]
    exact (guard_pk_zero cms).symm
  | cons w ws ih =>
    rw [sumF, ih, flg, guard_pk_add]
    congr 1
    apply List.map_congr_left
    intro c _
    simp only [List.countP_cons]
    cases cst c w <;> simp <;> omega

theorem guard_land_field (x y a b : ℕ) (hx : x < 256) (hy : y < 256) :
    Nat.land (x + 256 * a) (y + 256 * b) = Nat.land x y + 256 * Nat.land a b := by
  show (x + 256 * a) &&& (y + 256 * b) = (x &&& y) + 256 * (a &&& b)
  have e : (256 : ℕ) = 2 ^ 8 := by norm_num
  rw [e] at hx hy ⊢
  have hxy : x &&& y < 2 ^ 8 := Nat.and_lt_two_pow x hy
  rw [Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x &&& y)]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
    Nat.testBit_two_pow_mul_add _ hxy]
  by_cases hj : j < 8 <;> simp [hj]

theorem guard_field (d : ℕ) (h1 : 128 ≤ d) (h2 : d < 256) : Nat.land d 128 = 128 := by
  have hl : d - 128 < 2 ^ 7 := by
    have : (2 : ℕ) ^ 7 = 128 := by norm_num
    rw [this]; omega
  have e : d = 2 ^ 7 * 1 + (d - 128) := by
    have : (2 : ℕ) ^ 7 * 1 = 128 := by norm_num
    rw [this]; omega
  have h7 : d.testBit 7 = true := by
    rw [e, Nat.testBit_two_pow_mul_add _ hl]; simp
  show d &&& 128 = 128
  rw [show (128 : ℕ) = 2 ^ 7 by norm_num]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hj : 7 = j
  · subst hj; simp [h7]
  · simp [hj]

theorem guard_land (cms D : List ℕ) (h : List.Forall₂ (fun _ d => 128 ≤ d ∧ d < 256) cms D) :
    Nat.land (pk D) (pk (cms.map fun _ => 128)) = pk (cms.map fun _ => 128) := by
  induction h with
  | nil => simp [pk]
  | @cons c d cs ds hd _ ih =>
    obtain ⟨hd1, hd2⟩ := hd
    simp only [List.map_cons, pk]
    rw [guard_land_field d 128 _ _ hd2 (by norm_num), ih, guard_field d hd1 hd2]

theorem guard_fields (cms R ws : List ℕ)
    (h : List.Forall₂ (fun c r => r < 256 ∧ ws.countP (fun w => cst c w) + 128 ≤ r) cms R) :
    List.Forall₂ (fun _ d => 128 ≤ d ∧ d < 256) cms
      (List.zipWith (fun c r => r - ws.countP (fun w => cst c w)) cms R) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons c r cs rs hr _ ih =>
    obtain ⟨hr1, hr2⟩ := hr
    simp only [List.zipWith_cons_cons]
    exact List.Forall₂.cons ⟨by omega, by omega⟩ ih

theorem guard_pk (cms R ws : List ℕ) (hws : ws.length < 128)
    (h : List.Forall₂ (fun c r => r < 256 ∧ ws.countP (fun w => cst c w) + 128 ≤ r) cms R) :
    Nat.beq (Nat.land (pk R - sumF cms ws) (pk (cms.map fun _ => 128))) (pk (cms.map fun _ => 128)) = true := by
  have hle : List.Forall₂ (fun c r => ws.countP (fun w => cst c w) ≤ r) cms R :=
    h.imp (fun c r hr => by
      obtain ⟨_, h2⟩ := hr
      show ws.countP (fun w => cst c w) ≤ r
      omega)
  rw [guard_sumF, (kill_pk_aux (fun c => ws.countP (fun w => cst c w)) cms R hle).2,
    guard_land cms _ (guard_fields cms R ws h)]
  exact Nat.beq_refl _

end V7Cut

namespace V7Cut

open PEqualNP.CircuitLowerBounds

def Hd (M : ℕ) (A : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ ∃ a ∈ A, x = a ∨ x = M ^^^ a

inductive RS (M G : ℕ) : ℕ → Finset ℕ → Prop
  | done {q : ℕ} {A : Finset ℕ} : Hd M A G → RS M G q A
  | gate {q : ℕ} {A : Finset ℕ} {x y : ℕ} : Hd M A x → Hd M A y → RS M G q (insert (x &&& y) A) →
      RS M G (q + 1) A

theorem Hd_compl {M : ℕ} {A : Finset ℕ} {x : ℕ} (h : Hd M A x) : Hd M A (M ^^^ x) := by
  rcases h with h | h | ⟨a, ha, h | h⟩ <;> rw [h]
  · exact Or.inr (Or.inl (Nat.xor_zero M))
  · exact Or.inl (Nat.xor_self M)
  · exact Or.inr (Or.inr ⟨a, ha, Or.inr rfl⟩)
  · exact Or.inr (Or.inr ⟨a, ha, Or.inl (by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])⟩)

theorem Hd_mono {M : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) {x : ℕ} (h : Hd M A x) : Hd M B x := by
  rcases h with h | h | ⟨a, ha, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, hAB ha, h⟩)

theorem Hd_insert_of {M : ℕ} {A B : Finset ℕ} {u : ℕ} (hu : Hd M B u)
    (hAB : ∀ x, Hd M A x → Hd M B x) : ∀ x, Hd M (insert u A) x → Hd M B x := by
  intro x hx
  rcases hx with h | h | ⟨a, ha, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases Finset.mem_insert.mp ha with e | ha
    · rw [e] at h
      rcases h with h | h <;> rw [h]
      · exact hu
      · exact Hd_compl hu
    · exact hAB x (Or.inr (Or.inr ⟨a, ha, h⟩))

theorem rs_mono {M G q : ℕ} {A : Finset ℕ} (h : RS M G q A) {B : Finset ℕ}
    (hAB : ∀ x, Hd M A x → Hd M B x) : RS M G q B := by
  induction h generalizing B with
  | done hG => exact RS.done (hAB _ hG)
  | @gate q A x y hx hy _ ih =>
    refine RS.gate (hAB _ hx) (hAB _ hy) (ih ?_)
    exact Hd_insert_of (Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, Or.inl rfl⟩))
      (fun z hz => Hd_mono (Finset.subset_insert _ _) (hAB z hz))

theorem rs_le {M G q q' : ℕ} {A : Finset ℕ} (h : RS M G q A) (hq : q ≤ q') : RS M G q' A := by
  induction h generalizing q' with
  | done hG => exact RS.done hG
  | @gate q A x y hx hy _ ih =>
    obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
    exact RS.gate hx hy (ih (by omega))

theorem rs_tb_high {x m i : ℕ} (hx : x < 2 ^ m) (hi : m ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))

theorem rs_full_lt (m : ℕ) : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos

theorem rs_xor_cancel (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem rs_bits_low {m x : ℕ} (hx : x < 2 ^ m) :
    x &&& (2 ^ m - 1) = x ∧ (2 ^ m - 1) &&& x = x ∧ x ||| (2 ^ m - 1) = 2 ^ m - 1 ∧
      (2 ^ m - 1) ||| x = 2 ^ m - 1 ∧ x &&& ((2 ^ m - 1) ^^^ x) = 0 ∧ ((2 ^ m - 1) ^^^ x) &&& x = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    by_cases hi : i < m <;>
    simp [hi, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one] <;>
    simp [rs_tb_high hx (Nat.le_of_not_lt hi)]

theorem rs_or_compl {m x y : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m) :
    x ||| y = (2 ^ m - 1) ^^^ (((2 ^ m - 1) ^^^ x) &&& ((2 ^ m - 1) ^^^ y)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi, decide_true]
    cases x.testBit i <;> cases y.testBit i <;> rfl
  · simp [hi, rs_tb_high hx (Nat.le_of_not_lt hi), rs_tb_high hy (Nat.le_of_not_lt hi)]

theorem rs_ops_cases {M a b z : ℕ} (hz : z ∈ basicOps M a b) :
    z = a &&& b ∨ z = a ||| b ∨ z = a &&& (M ^^^ b) ∨ z = b &&& (M ^^^ a) := by
  simpa [basicOps, opsN] using hz

theorem rs_ops_mem {M a b : ℕ} : a &&& b ∈ basicOps M a b ∧ a ||| b ∈ basicOps M a b ∧
    a &&& (M ^^^ b) ∈ basicOps M a b ∧ b &&& (M ^^^ a) ∈ basicOps M a b := by
  simp [basicOps, opsN]

theorem rs_build_lift {M t : ℕ} {av : Finset ℕ} (h : t ∈ av) (q : ℕ) : build (basicOps M) t q av := by
  induction q with
  | zero => exact h
  | succ q ih => exact Or.inl ih

theorem rs_build_hd {N M : ℕ} (hM : M = 2 ^ N - 1) {A av : Finset ℕ}
    (hA : ∀ x ∈ A, x < 2 ^ N ∧ Hd M av x) {x : ℕ} (hx : Hd M A x) : x < 2 ^ N ∧ Hd M av x := by
  have hMl : M < 2 ^ N := hM ▸ rs_full_lt N
  rcases hx with h | h | ⟨a, ha, h | h⟩ <;> rw [h]
  · exact ⟨Nat.two_pow_pos N, Or.inl rfl⟩
  · exact ⟨hMl, Or.inr (Or.inl rfl)⟩
  · exact hA a ha
  · exact ⟨Nat.xor_lt_two_pow hMl (hA a ha).1, Hd_compl (hA a ha).2⟩

theorem rs_build_and_reach {N M : ℕ} (hM : M = 2 ^ N - 1) {av : Finset ℕ} (hav : ∀ a ∈ av, a < 2 ^ N)
    {x y : ℕ} (hx : Hd M av x) (hy : Hd M av y) (hxl : x < 2 ^ N) (hyl : y < 2 ^ N) :
    Hd M av (x &&& y) ∨
      ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps M a b, Hd M (insert w av) (x &&& y) := by
  subst hM
  have hx0 := hx
  rcases hx with e | e | ⟨a, ha, ea⟩
  · left; rw [e, Nat.zero_and]; exact Or.inl rfl
  · left; rw [e, (rs_bits_low hyl).2.1]; exact hy
  have hy0 := hy
  rcases hy with e | e | ⟨b, hb, eb⟩
  · left; rw [e, Nat.and_zero]; exact Or.inl rfl
  · left; rw [e, (rs_bits_low hxl).1]; exact hx0
  have hal := hav a ha
  have hbl := hav b hb
  by_cases hab : a = b
  · subst hab
    left
    rcases ea with e1 | e1 <;> rcases eb with e2 | e2 <;> rw [e1, e2]
    · rw [Nat.and_self]; exact Or.inr (Or.inr ⟨_, ha, Or.inl rfl⟩)
    · rw [(rs_bits_low hal).2.2.2.2.1]; exact Or.inl rfl
    · rw [(rs_bits_low hal).2.2.2.2.2]; exact Or.inl rfl
    · rw [Nat.and_self]; exact Or.inr (Or.inr ⟨_, ha, Or.inr rfl⟩)
  · right
    refine ⟨a, ha, b, hb, hab, ?_⟩
    obtain ⟨m1, m2, m3, m4⟩ := rs_ops_mem (M := 2 ^ N - 1) (a := a) (b := b)
    rcases ea with e1 | e1 <;> rcases eb with e2 | e2 <;> rw [e1, e2]
    · exact ⟨_, m1, Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, Or.inl rfl⟩)⟩
    · exact ⟨_, m3, Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, Or.inl rfl⟩)⟩
    · exact ⟨_, m4, Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, Or.inl (Nat.and_comm _ _)⟩)⟩
    · have e : ((2 ^ N - 1) ^^^ a) &&& ((2 ^ N - 1) ^^^ b) = (2 ^ N - 1) ^^^ (a ||| b) := by
        rw [rs_or_compl hal hbl, rs_xor_cancel]
      rw [e]
      exact ⟨_, m2, Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, Or.inr rfl⟩)⟩

theorem rs_build_ops_lt {N M a b w : ℕ} (hM : M = 2 ^ N - 1) (ha : a < 2 ^ N) (hb : b < 2 ^ N)
    (hw : w ∈ basicOps M a b) : w < 2 ^ N := by
  have hMl : M < 2 ^ N := hM ▸ rs_full_lt N
  rcases rs_ops_cases hw with e | e | e | e <;> rw [e]
  · exact Nat.and_lt_two_pow _ hb
  · exact Nat.or_lt_two_pow ha hb
  · exact Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow hMl hb)
  · exact Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow hMl ha)

theorem rs_build {N M G : ℕ} (hM : M = 2 ^ N - 1) (hG : G < 2 ^ N) (hG0 : G ≠ 0) (hGM : G ≠ M)
    {q : ℕ} {A : Finset ℕ} (h : RS M G q A) (av : Finset ℕ) (hav : ∀ a ∈ av, a < 2 ^ N)
    (hA : ∀ x ∈ A, x < 2 ^ N ∧ Hd M av x) :
    ∃ t, (t = G ∨ t = M ^^^ G) ∧ build (basicOps M) t q av := by
  induction h generalizing av with
  | @done q A hGA =>
    rcases hGA with h0 | h1 | ⟨a, ha, ea⟩
    · exact absurd h0 hG0
    · exact absurd h1 hGM
    obtain ⟨_, hav'⟩ := hA a ha
    rcases hav' with e | e | ⟨c, hc, ec⟩
    · rw [e] at ea
      rcases ea with e' | e'
      · exact absurd e' hG0
      · exact absurd (e'.trans (Nat.xor_zero M)) hGM
    · rw [e] at ea
      rcases ea with e' | e'
      · exact absurd e' hGM
      · exact absurd (e'.trans (Nat.xor_self M)) hG0
    · have hcG : c = G ∨ c = M ^^^ G := by
        rcases ea with e1 | e1 <;> rcases ec with e2 | e2 <;> rw [e1, e2]
        · exact Or.inl rfl
        · exact Or.inr (rs_xor_cancel M c).symm
        · exact Or.inr (rs_xor_cancel M c).symm
        · exact Or.inl (rs_xor_cancel M c).symm
      exact ⟨c, hcG, rs_build_lift hc q⟩
  | @gate q A x y hx hy _ ih =>
    obtain ⟨hxl, hx'⟩ := rs_build_hd hM hA hx
    obtain ⟨hyl, hy'⟩ := rs_build_hd hM hA hy
    have hxyl : x &&& y < 2 ^ N := Nat.and_lt_two_pow _ hyl
    rcases rs_build_and_reach hM hav hx' hy' hxl hyl with hold | ⟨a, ha, b, hb, hab, w, hw, hold⟩
    · obtain ⟨t, ht, hbd⟩ := ih av hav (by
        intro u hu
        rcases Finset.mem_insert.mp hu with e | hu
        · rw [e]; exact ⟨hxyl, hold⟩
        · exact hA u hu)
      exact ⟨t, ht, Or.inl hbd⟩
    · have hwl : w < 2 ^ N := rs_build_ops_lt hM (hav a ha) (hav b hb) hw
      obtain ⟨t, ht, hbd⟩ := ih (insert w av) (by
        intro u hu
        rcases Finset.mem_insert.mp hu with e | hu
        · rw [e]; exact hwl
        · exact hav u hu) (by
        intro u hu
        rcases Finset.mem_insert.mp hu with e | hu
        · rw [e]; exact ⟨hxyl, hold⟩
        · exact ⟨(hA u hu).1, Hd_mono (Finset.subset_insert _ _) (hA u hu).2⟩)
      exact ⟨t, ht, Or.inr ⟨a, ha, b, hb, hab, w, hw, hbd⟩⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) := (gs.filter isBinary).length

def circuit_rs_act (M : ℕ) (w : List ℕ) : Gate → ℕ
  | ⟨.not, is⟩ => M ^^^ (is.head?.map fun i => w.getD i 0).getD 0
  | ⟨.and, is⟩ => (is.map fun i => w.getD i 0).foldr (· &&& ·) M
  | ⟨.or, is⟩ => (is.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem circuit_rs_read (w : List ℕ) (i k : ℕ) :
    (w.map fun u => u.testBit k).getD i false = (w.getD i 0).testBit k := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

theorem circuit_rs_read_hd {N : ℕ} {A : Finset ℕ} {w : List ℕ}
    (hw : ∀ u ∈ w, u < 2 ^ N ∧ Hd (2 ^ N - 1) A u) (i : ℕ) :
    w.getD i 0 < 2 ^ N ∧ Hd (2 ^ N - 1) A (w.getD i 0) := by
  by_cases h : i < w.length
  · apply hw
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact ⟨Nat.two_pow_pos N, Or.inl rfl⟩

theorem circuit_rs_and_bit {N k : ℕ} (hk : k < N) (w args : List ℕ) :
    ((args.map fun i => w.getD i 0).foldr (· &&& ·) (2 ^ N - 1)).testBit k =
      args.all fun i => (w.getD i 0).testBit k := by
  induction args with
  | nil => simp [hk]
  | cons i args ih => simp only [List.map_cons, List.foldr_cons, Nat.testBit_and, ih, List.all_cons]

theorem circuit_rs_or_bit (k : ℕ) (w args : List ℕ) :
    ((args.map fun i => w.getD i 0).foldr (· ||| ·) 0).testBit k =
      args.any fun i => (w.getD i 0).testBit k := by
  induction args with
  | nil => simp
  | cons i args ih => simp only [List.map_cons, List.foldr_cons, Nat.testBit_or, ih, List.any_cons]

theorem circuit_rs_spec {N : ℕ} (w : List ℕ) (g : Gate) (hg : legal g) {k : ℕ} (hk : k < N) :
    step (w.map fun u => u.testBit k) g =
      (w ++ [circuit_rs_act (2 ^ N - 1) w g]).map fun u => u.testBit k := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, -⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  simp only [step, List.map_append, List.map_cons, List.map_nil, circuit_rs_read]
  rcases hop with rfl | rfl | rfl
  · simp only [circuit_rs_act, circuit_rs_and_bit hk]
    simp [GateOp.eval, List.all_map]
  · simp only [circuit_rs_act, circuit_rs_or_bit]
    simp [GateOp.eval, List.any_map]
  · cases args with
    | nil => simp [circuit_rs_act, GateOp.eval, hk]
    | cons i rest => simp [circuit_rs_act, GateOp.eval, hk]

theorem circuit_rs_reach {N : ℕ} {A : Finset ℕ} {w : List ℕ}
    (hw : ∀ u ∈ w, u < 2 ^ N ∧ Hd (2 ^ N - 1) A u) (g : Gate) (hg : legal g) :
    circuit_rs_act (2 ^ N - 1) w g < 2 ^ N ∧ (Hd (2 ^ N - 1) A (circuit_rs_act (2 ^ N - 1) w g) ∨
      (isBinary g = true ∧ ∃ x y, Hd (2 ^ N - 1) A x ∧ Hd (2 ^ N - 1) A y ∧
        (circuit_rs_act (2 ^ N - 1) w g = x &&& y ∨
          circuit_rs_act (2 ^ N - 1) w g = (2 ^ N - 1) ^^^ (x &&& y)))) := by
  have hP := rs_full_lt N
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases hop with rfl | rfl | rfl
  · rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩
    · simp only [circuit_rs_act, List.map_nil, List.foldr_nil]
      exact ⟨hP, Or.inl (Or.inr (Or.inl rfl))⟩
    · obtain ⟨hl, hh⟩ := circuit_rs_read_hd hw i
      simp only [circuit_rs_act, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        (rs_bits_low hl).1]
      exact ⟨hl, Or.inl hh⟩
    · obtain ⟨hl, hh⟩ := circuit_rs_read_hd hw i
      obtain ⟨hl2, hh2⟩ := circuit_rs_read_hd hw j
      simp only [circuit_rs_act, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        (rs_bits_low hl2).1]
      exact ⟨Nat.and_lt_two_pow _ hl2, Or.inr ⟨rfl, _, _, hh, hh2, Or.inl rfl⟩⟩
    · simp at cap
  · rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩
    · simp only [circuit_rs_act, List.map_nil, List.foldr_nil]
      exact ⟨Nat.two_pow_pos N, Or.inl (Or.inl rfl)⟩
    · obtain ⟨hl, hh⟩ := circuit_rs_read_hd hw i
      simp only [circuit_rs_act, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
      exact ⟨hl, Or.inl hh⟩
    · obtain ⟨hl, hh⟩ := circuit_rs_read_hd hw i
      obtain ⟨hl2, hh2⟩ := circuit_rs_read_hd hw j
      simp only [circuit_rs_act, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
      exact ⟨Nat.or_lt_two_pow hl hl2,
        Or.inr ⟨rfl, _, _, Hd_compl hh, Hd_compl hh2, Or.inr (rs_or_compl hl hl2)⟩⟩
    · simp at cap
  · cases args with
    | nil =>
      simp only [circuit_rs_act, List.head?_nil, Option.map_none, Option.getD_none, Nat.xor_zero]
      exact ⟨hP, Or.inl (Or.inr (Or.inl rfl))⟩
    | cons i rest =>
      obtain ⟨hl, hh⟩ := circuit_rs_read_hd hw i
      simp only [circuit_rs_act, List.head?_cons, Option.map_some, Option.getD_some]
      exact ⟨Nat.xor_lt_two_pow hP hl, Or.inl (Hd_compl hh)⟩

theorem circuit_rs_gen {N G : ℕ} (hG : G < 2 ^ N) (o : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, legal g) :
    ∀ (w : List ℕ) (A : Finset ℕ), (∀ u ∈ w, u < 2 ^ N ∧ Hd (2 ^ N - 1) A u) →
      (∀ k < N, (gs.foldl step (w.map fun u => u.testBit k)).getD o false = G.testBit k) →
      RS (2 ^ N - 1) G (binaryCost gs) A := by
  induction gs with
  | nil =>
    intro w A hw he
    have hv : w.getD o 0 = G := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < N
      · have := he k hk
        rw [List.foldl_nil, circuit_rs_read] at this
        exact this
      · rw [rs_tb_high hG (Nat.le_of_not_lt hk),
          rs_tb_high (circuit_rs_read_hd hw o).1 (Nat.le_of_not_lt hk)]
    exact RS.done (hv ▸ (circuit_rs_read_hd hw o).2)
  | cons g gs ih =>
    intro w A hw he
    have hg0 : legal g := hg g (by simp)
    have ih' := ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    have hstep : ∀ k < N, (gs.foldl step ((w ++ [circuit_rs_act (2 ^ N - 1) w g]).map
        fun u => u.testBit k)).getD o false = G.testBit k := by
      intro k hk
      have := he k hk
      rw [List.foldl_cons, circuit_rs_spec w g hg0 hk] at this
      exact this
    have hcost : binaryCost (g :: gs) = binaryCost gs + (if isBinary g then 1 else 0) := by
      cases hb : isBinary g <;> simp [binaryCost, hb]
    obtain ⟨hzl, hz⟩ := circuit_rs_reach hw g hg0
    rcases hz with hold | ⟨hbin, x, y, hx, hy, e⟩
    · have hrs := ih' (w ++ [circuit_rs_act (2 ^ N - 1) w g]) A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact ⟨hzl, hold⟩) hstep
      exact rs_le hrs (by rw [hcost]; exact Nat.le_add_right _ _)
    · rw [hcost]
      simp only [hbin, ↓reduceIte]
      refine RS.gate hx hy (ih' (w ++ [circuit_rs_act (2 ^ N - 1) w g]) _ ?_ hstep)
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact ⟨(hw u hu).1, Hd_mono (Finset.subset_insert _ _) (hw u hu).2⟩
      · rw [List.mem_singleton.mp hu]
        refine ⟨hzl, ?_⟩
        rcases e with e | e <;> rw [e]
        · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, Or.inr rfl⟩)

theorem circuit_rs {N G : ℕ} (hG : G < 2 ^ N) (ins : List ℕ) (hins : ∀ w ∈ ins, w < 2 ^ N)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ k < N, (gs.foldl step (ins.map fun w => w.testBit k)).getD o false = G.testBit k) :
    RS (2 ^ N - 1) G (binaryCost gs) ins.toFinset := by
  exact circuit_rs_gen hG o gs hg ins ins.toFinset
    (fun u hu => ⟨hins u hu, Or.inr (Or.inr ⟨u, List.mem_toFinset.mpr hu, Or.inl rfl⟩)⟩) he

theorem rs_step_gops {idx : List ℕ} {M a b z : ℕ} (hz : z ∈ basicOps M a b) :
    gather idx z = gather idx a &&& gather idx b ∨ gather idx z = gather idx a ||| gather idx b ∨
      gather idx z = gather idx a &&& (gather idx M ^^^ gather idx b) ∨
      gather idx z = gather idx b &&& (gather idx M ^^^ gather idx a) := by
  rcases rs_ops_cases hz with e | e | e | e <;> rw [e]
  · exact Or.inl (gather_land _ _ _)
  · exact Or.inr (Or.inl (gather_lor _ _ _))
  · exact Or.inr (Or.inr (Or.inl (by rw [gather_land, gather_xor])))
  · exact Or.inr (Or.inr (Or.inr (by rw [gather_land, gather_xor])))

theorem rs_step_const_held {m A B Z : ℕ} {S : Finset ℕ} (hA : A < 2 ^ m) (hB : B < 2 ^ m)
    (hAS : A ∈ S) (hBS : B ∈ S)
    (hZ : Z = A &&& B ∨ Z = A ||| B ∨ Z = A &&& ((2 ^ m - 1) ^^^ B) ∨ Z = B &&& ((2 ^ m - 1) ^^^ A))
    (hc : (A = 0 ∨ A = 2 ^ m - 1) ∨ (B = 0 ∨ B = 2 ^ m - 1)) : Hd (2 ^ m - 1) S Z := by
  have hP := rs_full_lt m
  obtain ⟨a1, -, a3, -, -, -⟩ := rs_bits_low hA
  obtain ⟨b1, b2, -, b4, -, -⟩ := rs_bits_low hB
  obtain ⟨-, c2, -, -, -, -⟩ := rs_bits_low (Nat.xor_lt_two_pow hP hA)
  obtain ⟨-, d2, -, -, -, -⟩ := rs_bits_low (Nat.xor_lt_two_pow hP hB)
  have h0 : Hd (2 ^ m - 1) S 0 := Or.inl rfl
  have h1 : Hd (2 ^ m - 1) S (2 ^ m - 1) := Or.inr (Or.inl rfl)
  have hA1 : Hd (2 ^ m - 1) S A := Or.inr (Or.inr ⟨A, hAS, Or.inl rfl⟩)
  have hB1 : Hd (2 ^ m - 1) S B := Or.inr (Or.inr ⟨B, hBS, Or.inl rfl⟩)
  have hA2 := Hd_compl hA1
  have hB2 := Hd_compl hB1
  rcases hc with (e | e) | (e | e) <;> rcases hZ with ez | ez | ez | ez <;> rw [ez, e] <;>
    simp only [Nat.zero_and, Nat.and_zero, Nat.zero_or, Nat.or_zero, Nat.xor_zero, Nat.xor_self,
      a1, a3, b1, b2, b4, c2, d2] <;>
    first | exact h0 | exact h1 | exact hA1 | exact hB1 | exact hA2 | exact hB2

theorem rs_step_const_const {m A B Z : ℕ}
    (hZ : Z = A &&& B ∨ Z = A ||| B ∨ Z = A &&& ((2 ^ m - 1) ^^^ B) ∨ Z = B &&& ((2 ^ m - 1) ^^^ A))
    (hA : A = 0 ∨ A = 2 ^ m - 1) (hB : B = 0 ∨ B = 2 ^ m - 1) : Z = 0 ∨ Z = 2 ^ m - 1 := by
  rcases hA with e1 | e1 <;> rcases hB with e2 | e2 <;> rcases hZ with e | e | e | e <;> rw [e, e1, e2] <;>
    simp only [Nat.zero_and, Nat.and_zero, Nat.zero_or, Nat.or_zero, Nat.xor_zero, Nat.xor_self,
      Nat.and_self, Nat.or_self] <;> simp

theorem rs_step_gate {P Gw q : ℕ} {S R : Finset ℕ} {x y u : ℕ} (hx : Hd P S x) (hy : Hd P S y)
    (hR : R ⊆ S) (hu : u = x &&& y ∨ u = P ^^^ (x &&& y)) (h : RS P Gw q (insert u R)) :
    RS P Gw (q + 1) S := by
  refine RS.gate hx hy (rs_mono h (Hd_insert_of ?_
    (fun v hv => Hd_mono (hR.trans (Finset.subset_insert _ _)) hv)))
  rcases hu with e | e <;> rw [e]
  · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, Or.inr rfl⟩)

theorem rs_step {N M G : ℕ} {idx : List ℕ} (hM : M = 2 ^ N - 1) (hidx : ∀ p ∈ idx, p < N)
    {a b z q : ℕ} {rest : Finset ℕ} (hz : z ∈ basicOps M a b)
    (h : RS (gather idx M) (gather idx G) q ((insert z rest).image (gather idx))) :
    RS (gather idx M) (gather idx G) (q + bif (cst (maskOf idx) a || cst (maskOf idx) b) then 0 else 1)
      ((insert a (insert b rest)).image (gather idx)) := by
  have hP : gather idx M = 2 ^ idx.length - 1 := by rw [hM]; exact gather_full hidx
  have hcst : ∀ w, cst (maskOf idx) w = true ↔ (gather idx w = 0 ∨ gather idx w = gather idx M) := by
    intro w; rw [cst_iff hidx w, hM]
  have hzops := rs_step_gops (idx := idx) hz
  have hA : gather idx a < 2 ^ idx.length := wordOf_lt _ _
  have hB : gather idx b < 2 ^ idx.length := wordOf_lt _ _
  have haS : gather idx a ∈ (insert a (insert b rest)).image (gather idx) :=
    Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  have hbS : gather idx b ∈ (insert a (insert b rest)).image (gather idx) :=
    Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hR : rest.image (gather idx) ⊆ (insert a (insert b rest)).image (gather idx) :=
    Finset.image_subset_image (fun u hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
  have hca : cst (maskOf idx) a = true → (gather idx a = 0 ∨ gather idx a = 2 ^ idx.length - 1) := by
    intro h'; rw [← hP]; exact (hcst a).mp h'
  have hcb : cst (maskOf idx) b = true → (gather idx b = 0 ∨ gather idx b = 2 ^ idx.length - 1) := by
    intro h'; rw [← hP]; exact (hcst b).mp h'
  rw [Finset.image_insert] at h
  rw [hP] at h hzops ⊢
  cases hc : (cst (maskOf idx) a || cst (maskOf idx) b)
  · show RS _ _ (q + 1) _
    have hxa : Hd (2 ^ idx.length - 1) ((insert a (insert b rest)).image (gather idx)) (gather idx a) :=
      Or.inr (Or.inr ⟨_, haS, Or.inl rfl⟩)
    have hxb : Hd (2 ^ idx.length - 1) ((insert a (insert b rest)).image (gather idx)) (gather idx b) :=
      Or.inr (Or.inr ⟨_, hbS, Or.inl rfl⟩)
    rcases hzops with e | e | e | e
    · exact rs_step_gate hxa hxb hR (Or.inl e) h
    · exact rs_step_gate (Hd_compl hxa) (Hd_compl hxb) hR (Or.inr (e.trans (rs_or_compl hA hB))) h
    · exact rs_step_gate hxa (Hd_compl hxb) hR (Or.inl e) h
    · exact rs_step_gate hxb (Hd_compl hxa) hR (Or.inl e) h
  · show RS _ _ (q + 0) _
    refine rs_mono h (Hd_insert_of ?_ (fun v hv => Hd_mono hR hv))
    have hc' : (gather idx a = 0 ∨ gather idx a = 2 ^ idx.length - 1) ∨
        (gather idx b = 0 ∨ gather idx b = 2 ^ idx.length - 1) := by
      cases ha : cst (maskOf idx) a
      · rw [ha, Bool.false_or] at hc
        exact Or.inr (hcb hc)
      · exact Or.inl (hca ha)
    exact rs_step_const_held hA hB haS hbS hzops hc'

theorem live_elim_card {p : ℕ → Prop} [DecidablePred p] (a : ℕ) (s : Finset ℕ) :
    (s.filter p).card ≤ ((insert a s).filter p).card ∧
      ((insert a s).filter p).card ≤ (s.filter p).card + 1 ∧
      (¬ p a → ((insert a s).filter p).card = (s.filter p).card) ∧
      (a ∉ s → p a → ((insert a s).filter p).card = (s.filter p).card + 1) := by
  refine ⟨Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _)), ?_, ?_, ?_⟩
  · rw [Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_le _ _
    · omega
  · intro hp
    rw [Finset.filter_insert]
    simp only [hp, ↓reduceIte]
  · intro ha hp
    rw [Finset.filter_insert]
    simp only [hp, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]

theorem live_elim {N M G : ℕ} {idx : List ℕ} (hM : M = 2 ^ N - 1) (hidx : ∀ p ∈ idx, p < N)
    (hG0 : gather idx G ≠ 0) (hG1 : gather idx G ≠ gather idx M) {t : ℕ} (ht : t = G ∨ t = M ^^^ G)
    {k : ℕ} {S : Finset ℕ} (h : live (basicOps M) t k S) :
    ∃ q, q + (S.filter fun w => cst (maskOf idx) w = true).card ≤ k ∧
      RS (gather idx M) (gather idx G) q (S.image (gather idx)) := by
  have hP : gather idx M = 2 ^ idx.length - 1 := by rw [hM]; exact gather_full hidx
  have hcst : ∀ w, cst (maskOf idx) w = true ↔ (gather idx w = 0 ∨ gather idx w = gather idx M) := by
    intro w; rw [cst_iff hidx w, hM]
  induction k generalizing S with
  | zero =>
    change S = {t} at h
    subst h
    have ht' : cst (maskOf idx) t = false := by
      rcases Bool.eq_false_or_eq_true (cst (maskOf idx) t) with h' | h'
      · exfalso
        rw [hcst] at h'
        rcases ht with e | e <;> rw [e] at h'
        · rcases h' with h' | h'
          · exact hG0 h'
          · exact hG1 h'
        · rw [gather_xor] at h'
          rcases h' with h' | h'
          · exact hG1 (by rw [← rs_xor_cancel (gather idx M) (gather idx G), h', Nat.xor_zero])
          · exact hG0 (by rw [← rs_xor_cancel (gather idx M) (gather idx G), h', Nat.xor_self])
      · exact h'
    refine ⟨0, ?_, RS.done ?_⟩
    · simp [Finset.filter_singleton, ht']
    · rcases ht with e | e <;> rw [e]
      · exact Or.inr (Or.inr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_singleton_self _), Or.inl rfl⟩)
      · refine Or.inr (Or.inr ⟨gather idx (M ^^^ G),
          Finset.mem_image_of_mem _ (Finset.mem_singleton_self _), Or.inr ?_⟩)
        rw [gather_xor, rs_xor_cancel]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · obtain ⟨q, hq, hrs⟩ := ih skip
      exact ⟨q, by omega, hrs⟩
    · obtain ⟨q, hq, hrs⟩ := ih tail
      have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      refine ⟨_, ?_, rs_step hM hidx hz hrs⟩
      have hboth : cst (maskOf idx) a = true → cst (maskOf idx) b = true →
          cst (maskOf idx) z = true := by
        intro h1 h2
        rw [hcst] at h1 h2 ⊢
        have hzops := rs_step_gops (idx := idx) hz
        rw [hP] at h1 h2 hzops ⊢
        exact rs_step_const_const hzops h1 h2
      have pz := live_elim_card (p := fun w => cst (maskOf idx) w = true) z rest
      have pb := live_elim_card (p := fun w => cst (maskOf idx) w = true) b rest
      have pa := live_elim_card (p := fun w => cst (maskOf idx) w = true) a (insert b rest)
      cases ea : cst (maskOf idx) a <;> cases eb : cst (maskOf idx) b
      · have := pa.2.2.1 (by simp [ea]); have := pb.2.2.1 (by simp [eb]); have := pz.1
        show q + 1 + _ ≤ k + 1
        omega
      · have := pa.2.2.1 (by simp [ea]); have := pb.2.1; have := pz.1
        show q + 0 + _ ≤ k + 1
        omega
      · have := pa.2.1; have := pb.2.2.1 (by simp [eb]); have := pz.1
        show q + 0 + _ ≤ k + 1
        omega
      · have := pa.2.1; have := pb.2.1; have := pz.2.2.2 hzr (hboth ea eb)
        show q + 0 + _ ≤ k + 1
        omega

end V7Cut

namespace V7Cut

structure Cfg where
  P : ℕ
  F : ℕ
  M : ℕ
  G : ℕ
  NG : ℕ
  cms : List ℕ
  GM : ℕ

def doneN (G NG : ℕ) : List ℕ → Bool
  | [w] => Nat.beq w G || Nat.beq w NG
  | _ => false

def okG (c : Cfg) (bud : ℕ) (ws : List ℕ) : Bool :=
  Nat.beq (Nat.land (bud - sumF c.cms ws) c.GM) c.GM

def dispatch (c : Cfg) (extra : ℕ) (next : ℕ → List ℕ → ℕ → Bool) (bud a b : ℕ) (r : List ℕ) : Bool :=
  let base := cutsN c.P c.F r
  let bud' := bud - Nat.lor (flg c.cms a) (flg c.cms b)
  (opsN c.M a b).any fun w =>
    let v := Nat.lor (sepN c.P c.F w) base
    (Nat.beq v c.F && okG c bud' (w :: r) && next extra (w :: r) bud') ||
    (!(Nat.beq extra 0) &&
      ((Nat.beq (Nat.lor v (sepN c.P c.F a)) c.F && okG c bud' (w :: a :: r) &&
          next (extra - 1) (w :: a :: r) bud') ||
       (Nat.beq (Nat.lor v (sepN c.P c.F b)) c.F && okG c bud' (w :: b :: r) &&
          next (extra - 1) (w :: b :: r) bud'))) ||
    (Nat.ble 2 extra && Nat.beq (Nat.lor (Nat.lor v (sepN c.P c.F a)) (sepN c.P c.F b)) c.F &&
      okG c bud' (w :: a :: b :: r) && next (extra - 2) (w :: a :: b :: r) bud')

def optimized (c : Cfg) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, ws, _ => doneN c.G c.NG ws
  | k + 1, extra, ws, bud => doneN c.G c.NG ws ||
      (pairs ws).any (fun (a, b, r) => dispatch c extra (optimized c k) bud a b r)

def search (c : Cfg) (n bud : ℕ) (inputs : List ℕ) : Bool :=
  inputs.sublists.any fun ws =>
    Nat.ble ws.length (n + 1) && Nat.beq (cutsN c.P c.F ws) c.F && okG c bud ws &&
      optimized c n (n + 1 - ws.length) ws bud

structure Lay where
  P : ℕ
  N : ℕ
  G : ℕ
  ins : List ℕ

structure Cube where
  cm : ℕ
  lam : ℕ
  idx : List ℕ

def cfgOf (L : Lay) (cs : List Cube) : Cfg :=
  ⟨L.P, 2 ^ L.P - 1, 2 ^ L.N - 1, L.G, (2 ^ L.N - 1) ^^^ L.G, cs.map Cube.cm, pk (cs.map fun _ => 128)⟩

def bud0 (cs : List Cube) (n : ℕ) : ℕ := pk (cs.map fun c => 128 + n - c.lam)

def Lay.ok (L : Lay) : Prop :=
  1 ≤ L.P ∧ 2 * L.P ≤ L.N ∧ L.G < 2 ^ L.N ∧ (∀ w ∈ L.ins, w < 2 ^ L.N) ∧
    L.G &&& (2 ^ (2 * L.P) - 1) = (2 ^ L.P - 1) <<< L.P

instance (L : Lay) : Decidable L.ok := by unfold Lay.ok; infer_instance

def RSc (M G : ℕ) (c : Cube) (q : ℕ) (S : Finset ℕ) : Prop :=
  RS (gather c.idx M) (gather c.idx G) q (S.image (gather c.idx))

def CubeSem (L : Lay) (c : Cube) : Prop :=
  c.cm = maskOf c.idx ∧ (∀ p ∈ c.idx, p < L.N) ∧ gather c.idx L.G ≠ 0 ∧
    gather c.idx L.G ≠ gather c.idx (2 ^ L.N - 1)

def LBc (L : Lay) (c : Cube) : Prop :=
  ∀ q (S : Finset ℕ), S ⊆ L.ins.toFinset → RSc (2 ^ L.N - 1) L.G c q S → c.lam ≤ q

def LB (L : Lay) (lam : ℕ) : Prop := ∀ q, RS (2 ^ L.N - 1) L.G q L.ins.toFinset → lam ≤ q

def Inv (L : Lay) (cs : List Cube) (k : ℕ) (S : Finset ℕ) (R : List ℕ) : Prop :=
  List.Forall₂ (fun c r => r < 256 ∧ ∀ q, RSc (2 ^ L.N - 1) L.G c q S → k + 128 ≤ q + r) cs R

theorem srch_lay_bits {L : Lay} (hL : L.ok) {i : ℕ} (hi : i < L.P) :
    L.G.testBit i = false ∧ L.G.testBit (L.P + i) = true := by
  obtain ⟨-, h2, -, -, h5⟩ := hL
  have e1 := congrArg (fun x => Nat.testBit x i) h5
  have e2 := congrArg (fun x => Nat.testBit x (L.P + i)) h5
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at e1 e2
  refine ⟨?_, ?_⟩
  · have h1 : i < 2 * L.P := by omega
    have h3 : ¬ (L.P ≤ i) := by omega
    simpa [h1, h3] using e1
  · have h1 : L.P + i < 2 * L.P := by omega
    simpa [h1, hi] using e2

theorem srch_lay_differs {L : Lay} (hL : L.ok) : ∀ i < L.P, differs L.P i L.G := by
  intro i hi
  obtain ⟨h0, h1⟩ := srch_lay_bits hL hi
  unfold differs; rw [h0, h1]; decide

theorem srch_lay_G0 {L : Lay} (hL : L.ok) : L.G ≠ 0 := by
  intro h
  have hP : 0 < L.P := by obtain ⟨h1, -⟩ := hL; omega
  have := (srch_lay_bits hL hP).2
  rw [h] at this; simp at this

theorem srch_lay_GM {L : Lay} (hL : L.ok) : L.G ≠ 2 ^ L.N - 1 := by
  intro h
  have hP : 0 < L.P := by obtain ⟨h1, -⟩ := hL; omega
  have hN : 0 < L.N := by obtain ⟨h1, h2, -⟩ := hL; omega
  have h0 := (srch_lay_bits hL hP).1
  rw [h, Nat.testBit_two_pow_sub_one] at h0
  simp [hN] at h0

theorem srch_f2_imp {α : Type} {P Q : α → ℕ → Prop} {l : List α} {R : List ℕ}
    (h : List.Forall₂ P l R) (hq : ∀ c ∈ l, ∀ r, P c r → Q c r) : List.Forall₂ Q l R := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih =>
    exact .cons (hq _ (by simp) _ hp) (ih fun c hc r h => hq c (by simp [hc]) r h)

theorem srch_f2_zipWith {α : Type} {P Q : α → ℕ → Prop} {f : α → ℕ → ℕ} {l : List α} {R : List ℕ}
    (h : List.Forall₂ P l R) (hq : ∀ c ∈ l, ∀ r, P c r → Q c (f c r)) :
    List.Forall₂ Q l (List.zipWith f l R) := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih =>
    exact .cons (hq _ (by simp) _ hp) (ih fun c hc r h => hq c (by simp [hc]) r h)

theorem srch_lor_idem (x : ℕ) : Nat.lor x x = x := by
  apply Nat.eq_of_testBit_eq; intro i
  show (x ||| x).testBit i = x.testBit i
  rw [Nat.testBit_or, Bool.or_self]

theorem srch_lor_ac1 (x y u : ℕ) : Nat.lor (Nat.lor x y) u = Nat.lor x (Nat.lor u y) := by
  apply Nat.eq_of_testBit_eq; intro i
  show ((x ||| y) ||| u).testBit i = (x ||| (u ||| y)).testBit i
  simp only [Nat.testBit_or]
  cases x.testBit i <;> cases y.testBit i <;> cases u.testBit i <;> rfl

theorem srch_lor_ac2 (x y u v : ℕ) :
    Nat.lor (Nat.lor (Nat.lor x y) u) v = Nat.lor x (Nat.lor u (Nat.lor v y)) := by
  apply Nat.eq_of_testBit_eq; intro i
  show (((x ||| y) ||| u) ||| v).testBit i = (x ||| (u ||| (v ||| y))).testBit i
  simp only [Nat.testBit_or]
  cases x.testBit i <;> cases y.testBit i <;> cases u.testBit i <;> cases v.testBit i <;> rfl

theorem srch_basicOps_swap (M a b : ℕ) : basicOps M a b = basicOps M b a := by
  ext z
  simp only [basicOps, opsN, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Nat.land_eq, Nat.lor_eq]
  rw [Nat.and_comm a b, Nat.or_comm a b]
  tauto

theorem srch_countP_card {l : List ℕ} (hl : l.Nodup) (p : ℕ → Bool) :
    l.countP p = (l.toFinset.filter fun w => p w = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _), List.toFinset_filter]

theorem srch_inv_guard (L : Lay) (cs : List Cube) (hcs : ∀ c ∈ cs, CubeSem L c)
    {t : ℕ} (ht : t = L.G ∨ t = (2 ^ L.N - 1) ^^^ L.G) {k : ℕ} {S : Finset ℕ} {R : List ℕ}
    (hl : live (basicOps (2 ^ L.N - 1)) t k S) (hI : Inv L cs k S R) :
    List.Forall₂ (fun c r => r < 256 ∧ (S.filter fun w => cst c.cm w = true).card + 128 ≤ r) cs R := by
  refine srch_f2_imp hI ?_
  intro c hc r ⟨hr, hq⟩
  obtain ⟨hm, hidx, hG0, hG1⟩ := hcs c hc
  obtain ⟨q, hq1, hq2⟩ := live_elim (N := L.N) (M := 2 ^ L.N - 1) (G := L.G) rfl hidx hG0 hG1 ht hl
  have := hq q hq2
  rw [hm]
  exact ⟨hr, by omega⟩

theorem srch_guard_cfg (L : Lay) (cs : List Cube) (R l : List ℕ) (hl : l.length ≤ 128)
    (h : List.Forall₂ (fun c r => r < 256 ∧ l.countP (fun w => cst c.cm w) + 128 ≤ r) cs R) :
    okG (cfgOf L cs) (pk R) l = true := by
  have hGM : (pk (cs.map fun _ => 128)) = pk ((cs.map Cube.cm).map fun _ => 128) := by
    simp [List.map_map, Function.comp_def]
  show Nat.beq (Nat.land (pk R - sumF (cs.map Cube.cm) l) (pk (cs.map fun _ => 128)))
    (pk (cs.map fun _ => 128)) = true
  rw [hGM]
  cases l with
  | nil =>
    exact guard_pk _ R [] (by simp) (List.forall₂_map_left_iff.mpr h)
  | cons w l' =>
    have hR : List.Forall₂ (fun _ r => 1 ≤ r ∧ r < 256) (cs.map Cube.cm) R :=
      List.forall₂_map_left_iff.mpr (srch_f2_imp h fun c _ r ⟨h1, h2⟩ => ⟨by omega, h1⟩)
    have hk := kill_pk (cs.map Cube.cm) R w w hR
    rw [srch_lor_idem] at hk
    simp only [sumF]
    rw [← Nat.sub_sub, hk]
    apply guard_pk _ _ l' (by simp at hl; omega)
    rw [List.zipWith_map_left]
    apply List.forall₂_map_left_iff.mpr
    refine srch_f2_zipWith h ?_
    intro c _ r ⟨h1, h2⟩
    simp only [List.countP_cons] at h2
    cases hcw : cst c.cm w <;> simp [hcw] at h2 ⊢ <;> omega

theorem srch_dispatch_complete {c : Cfg} {k extra bud : ℕ} {a b z : ℕ} {r kept : List ℕ}
    (next : ℕ → List ℕ → ℕ → Bool)
    (hz : z ∈ opsN c.M a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cutsN c.P c.F (z :: kept) = c.F)
    (hg : okG c (bud - Nat.lor (flg c.cms a) (flg c.cms b)) (z :: kept) = true)
    (ht : next (k - kept.length) (z :: kept) (bud - Nat.lor (flg c.cms a) (flg c.cms b)) = true) :
    dispatch c extra next bud a b r = true := by
  unfold dispatch
  apply List.any_eq_true.mpr
  refine ⟨z, hz, ?_⟩
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  have hbeq : ∀ x y : ℕ, x = y → Nat.beq x y = true := fun x y h => h ▸ Nat.beq_refl x
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rcases hk with rfl | rfl | rfl | rfl
  · left; left
    refine ⟨⟨hbeq _ _ hc, hg⟩, ?_⟩
    rw [show k - kept.length = extra by omega] at ht; exact ht
  · simp only [List.length_cons] at hn ht
    left; right
    refine ⟨?_, .inl ⟨⟨hbeq _ _ ?_, hg⟩, ?_⟩⟩
    · obtain ⟨e, rfl⟩ : ∃ e, extra = e + 1 := ⟨extra - 1, by omega⟩
      rfl
    · rw [srch_lor_ac1]; exact hc
    · rw [show k - (r.length + 1) = extra - 1 by omega] at ht; exact ht
  · simp only [List.length_cons] at hn ht
    left; right
    refine ⟨?_, .inr ⟨⟨hbeq _ _ ?_, hg⟩, ?_⟩⟩
    · obtain ⟨e, rfl⟩ : ∃ e, extra = e + 1 := ⟨extra - 1, by omega⟩
      rfl
    · rw [srch_lor_ac1]; exact hc
    · rw [show k - (r.length + 1) = extra - 1 by omega] at ht; exact ht
  · simp only [List.length_cons] at hn ht
    right
    refine ⟨⟨⟨?_, hbeq _ _ ?_⟩, hg⟩, ?_⟩
    · exact Nat.ble_eq ▸ (by omega : 2 ≤ extra)
    · rw [srch_lor_ac2]; exact hc
    · rw [show k - (r.length + 1 + 1) = extra - 2 by omega] at ht; exact ht

theorem optimized_complete (L : Lay) (hL : L.ok) (cs : List Cube) (hcs : ∀ c ∈ cs, CubeSem L c)
    {t : ℕ} (ht : t = L.G ∨ t = (2 ^ L.N - 1) ^^^ L.G) :
    ∀ (n : ℕ) (ws : List ℕ) (extra : ℕ) (R : List ℕ), n < 128 → ws.Nodup → extra + ws.length = n + 1 →
      live (basicOps (2 ^ L.N - 1)) t n ws.toFinset → Inv L cs n ws.toFinset R →
      optimized (cfgOf L cs) n extra ws (pk R) = true := by
  have hdone : ∀ ws : List ℕ, ws.Nodup → ws.toFinset = {t} →
      doneN (cfgOf L cs).G (cfgOf L cs).NG ws = true := by
    intro ws hn hs
    rw [singleton_list hn hs]
    show (Nat.beq t L.G || Nat.beq t ((2 ^ L.N - 1) ^^^ L.G)) = true
    rcases ht with rfl | rfl
    · simp [Nat.beq_refl]
    · simp [Nat.beq_refl]
  have hPN : 2 * L.P ≤ L.N := by obtain ⟨-, h2, -⟩ := hL; exact h2
  intro n
  induction n with
  | zero =>
    intro ws extra R _ hn _ h _
    simp only [optimized]
    exact hdone ws hn h
  | succ k ih =>
    intro ws extra R hk128 hn room h hI
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp only [optimized, Bool.or_eq_true]; exact .inl (hdone ws hn done)
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have hfield := srch_inv_guard L cs hcs ht h hI
      have go {a b : ℕ} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps (2 ^ L.N - 1) a b) :
          dispatch (cfgOf L cs) extra (optimized (cfgOf L cs) k) (pk R) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hS' : (z :: kept).toFinset = insert z needed := by simp [hfin]
        have hl : live (basicOps (2 ^ L.N - 1)) t k (z :: kept).toFinset := by rw [hS']; exact tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        obtain ⟨R', hR'⟩ : ∃ R', List.zipWith
            (fun (c : Cube) r => r - bif (cst c.cm a || cst c.cm b) then 1 else 0) cs R = R' := ⟨_, rfl⟩
        have hR1 : List.Forall₂ (fun _ r => 1 ≤ r ∧ r < 256) (cs.map Cube.cm) R :=
          List.forall₂_map_left_iff.mpr (srch_f2_imp hfield fun c _ r ⟨h1, h2⟩ => ⟨by omega, h1⟩)
        have hbud : pk R - Nat.lor (flg (cs.map Cube.cm) a) (flg (cs.map Cube.cm) b) = pk R' := by
          rw [kill_pk _ R a b hR1, List.zipWith_map_left, ← hR']
        have hI' : Inv L cs k (z :: kept).toFinset R' := by
          rw [← hR']
          refine srch_f2_zipWith hI ?_
          intro c hc0 r0 hP
          obtain ⟨hr0, hq0⟩ := hP
          obtain ⟨hm0, hidx, -, -⟩ := hcs c hc0
          refine ⟨by omega, ?_⟩
          intro q hq
          unfold RSc at hq
          rw [hS'] at hq
          have h2 := rs_step (N := L.N) (M := 2 ^ L.N - 1) (G := L.G) rfl hidx hop hq
          rw [← hset] at h2
          have h3 := hq0 _ h2
          rw [hm0]
          cases hx : (cst (maskOf c.idx) a || cst (maskOf c.idx) b) <;> simp [hx] at h3 ⊢ <;> omega
        apply srch_dispatch_complete (c := cfgOf L cs) (bud := pk R) (k := k) (optimized (cfgOf L cs) k)
          (List.mem_toFinset.mp hop) hk (by omega) (by omega)
        · exact cuts_full rfl hPN (srch_lay_differs hL) ht hl
        · change okG (cfgOf L cs)
            (pk R - Nat.lor (flg (cs.map Cube.cm) a) (flg (cs.map Cube.cm) b)) (z :: kept) = true
          rw [hbud]
          apply srch_guard_cfg L cs R' (z :: kept) (by simp; omega)
          refine srch_f2_imp (srch_inv_guard L cs hcs ht hl hI') ?_
          intro c _ r0 ⟨h1, h2⟩
          exact ⟨h1, by rw [srch_countP_card hnd]; exact h2⟩
        · change optimized (cfgOf L cs) k (k - kept.length) (z :: kept)
            (pk R - Nat.lor (flg (cs.map Cube.cm) a) (flg (cs.map Cube.cm) b)) = true
          rw [hbud]
          exact ih _ _ R' (by omega) hnd (by simp; omega) hl hI'
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
          (by rw [srch_basicOps_swap]; exact hz)⟩

theorem search_complete (L : Lay) (hL : L.ok) (cs : List Cube) (hcs : ∀ c ∈ cs, CubeSem L c ∧ LBc L c)
    (n : ℕ) (hn : n < 128) (hlam : ∀ c ∈ cs, c.lam ≤ 128 + n) {t : ℕ}
    (ht : t = L.G ∨ t = (2 ^ L.N - 1) ^^^ L.G)
    (h : build (basicOps (2 ^ L.N - 1)) t n L.ins.toFinset) :
    search (cfgOf L cs) n (bud0 cs n) L.ins = true := by
  obtain ⟨s, hs, hl⟩ := compress h
  have hPN : 2 * L.P ≤ L.N := by obtain ⟨-, h2, -⟩ := hL; exact h2
  let ws := L.ins.dedup.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, List.mem_dedup, decide_eq_true_eq,
      and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := (List.nodup_dedup _).filter _
  have hl' : live (basicOps (2 ^ L.N - 1)) t n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have hcs' : ∀ c ∈ cs, CubeSem L c := fun c hc => (hcs c hc).1
  have hI : Inv L cs n ws.toFinset (cs.map fun c => 128 + n - c.lam) := by
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro c hc
    refine ⟨by omega, ?_⟩
    intro q hq
    have h1 := (hcs c hc).2 q ws.toFinset (eq ▸ hs) hq
    have h2 := hlam c hc
    omega
  unfold search
  apply List.any_eq_true.mpr
  refine ⟨ws, List.mem_sublists.mpr (List.filter_sublist.trans (List.dedup_sublist _)), ?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact Nat.ble_eq ▸ sz
  · exact (Nat.beq_eq).symm ▸ cuts_full rfl hPN (srch_lay_differs hL) ht hl'
  · apply srch_guard_cfg L cs _ ws (by omega)
    refine srch_f2_imp (srch_inv_guard L cs hcs' ht hl' hI) ?_
    intro c _ r0 ⟨h1, h2⟩
    exact ⟨h1, by rw [srch_countP_card hnd]; exact h2⟩
  · exact optimized_complete L hL cs hcs' ht n ws _ _ hn hnd (by omega) hl' hI

theorem lb_of_search (L : Lay) (hL : L.ok) (cs : List Cube) (hcs : ∀ c ∈ cs, CubeSem L c ∧ LBc L c)
    (n : ℕ) (hn : n < 128) (hlam : ∀ c ∈ cs, c.lam ≤ 128 + n)
    (h : search (cfgOf L cs) n (bud0 cs n) L.ins = false) : LB L (n + 1) := by
  intro q hq
  by_contra hlt
  have h1 := rs_le hq (show q ≤ n by omega)
  have hL' := hL
  obtain ⟨-, -, hG, hins, -⟩ := hL'
  obtain ⟨t, ht, hb⟩ := rs_build (N := L.N) rfl hG (srch_lay_G0 hL) (srch_lay_GM hL) h1 L.ins.toFinset
    (fun a ha => hins a (List.mem_toFinset.mp ha))
    (fun x hx => ⟨hins x (List.mem_toFinset.mp hx), .inr (.inr ⟨x, hx, .inl rfl⟩)⟩)
  have := search_complete L hL cs hcs n hn hlam ht hb
  rw [h] at this
  exact Bool.false_ne_true this

def cubeChk (L Lc : Lay) (c : Cube) : Prop :=
  L.ins.map (gather c.idx) = Lc.ins ∧ gather c.idx L.G = Lc.G ∧ c.idx.length = Lc.N ∧ c.cm = maskOf c.idx ∧
    (∀ p ∈ c.idx, p < L.N) ∧ Lc.G ≠ 0 ∧ Lc.G ≠ 2 ^ Lc.N - 1

instance (L Lc : Lay) (c : Cube) : Decidable (cubeChk L Lc c) := by unfold cubeChk; infer_instance

theorem cube_of_chk (L Lc : Lay) (c : Cube) (h : cubeChk L Lc c) (hLB : LB Lc c.lam) :
    CubeSem L c ∧ LBc L c := by
  obtain ⟨hins, hG, hlen, hcm, hidx, hG0, hGM⟩ := h
  have hfull : gather c.idx (2 ^ L.N - 1) = 2 ^ Lc.N - 1 := by rw [gather_full hidx, hlen]
  refine ⟨⟨hcm, hidx, by rw [hG]; exact hG0, by rw [hG, hfull]; exact hGM⟩, ?_⟩
  intro q S hS hq
  apply hLB q
  unfold RSc at hq
  rw [hfull, hG] at hq
  refine rs_mono hq ?_
  intro x hx
  refine Hd_mono ?_ hx
  intro y hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
  rw [← hins]
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨w, List.mem_toFinset.mp (hS hw), rfl⟩

theorem cubes_nil (L : Lay) : ∀ c ∈ ([] : List Cube), CubeSem L c ∧ LBc L c := by simp

theorem cubes_cons {L : Lay} {c : Cube} {cs : List Cube} (h : CubeSem L c ∧ LBc L c)
    (hs : ∀ c ∈ cs, CubeSem L c ∧ LBc L c) : ∀ c' ∈ c :: cs, CubeSem L c' ∧ LBc L c' := by
  intro c' hc'
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact h
  · exact hs c' hc'

end V7Cut

namespace V7Cut

def opt1 {α : Type} (b : Bool) (x : α) : List α := bif b then [x] else []

theorem any_opt1 {α : Type} (b : Bool) (x : α) (f : α → Bool) : (opt1 b x).any f = (b && f x) := by
  cases b <;> simp [opt1]

theorem any_cond_nil {α : Type} (b : Bool) (l : List α) (f : α → Bool) :
    (bif b then l else []).any f = (b && l.any f) := by
  cases b <;> rfl

def dkids (c : Cfg) (extra bud a b : ℕ) (r : List ℕ) : List (ℕ × List ℕ × ℕ) :=
  let base := cutsN c.P c.F r
  let bud' := bud - Nat.lor (flg c.cms a) (flg c.cms b)
  (opsN c.M a b).flatMap fun w =>
    let v := Nat.lor (sepN c.P c.F w) base
    opt1 (Nat.beq v c.F && okG c bud' (w :: r)) (extra, w :: r, bud') ++
    (bif !(Nat.beq extra 0) then
      opt1 (Nat.beq (Nat.lor v (sepN c.P c.F a)) c.F && okG c bud' (w :: a :: r)) (extra - 1, w :: a :: r, bud') ++
      opt1 (Nat.beq (Nat.lor v (sepN c.P c.F b)) c.F && okG c bud' (w :: b :: r)) (extra - 1, w :: b :: r, bud')
     else []) ++
    opt1 (Nat.ble 2 extra && Nat.beq (Nat.lor (Nat.lor v (sepN c.P c.F a)) (sepN c.P c.F b)) c.F &&
      okG c bud' (w :: a :: b :: r)) (extra - 2, w :: a :: b :: r, bud')

theorem dispatch_eq (c : Cfg) (extra : ℕ) (next : ℕ → List ℕ → ℕ → Bool) (bud a b : ℕ) (r : List ℕ) :
    dispatch c extra next bud a b r = (dkids c extra bud a b r).any (fun x => next x.1 x.2.1 x.2.2) := by
  unfold dispatch dkids
  simp only [List.any_flatMap, List.any_append, any_opt1, any_cond_nil]

def kids (c : Cfg) (extra : ℕ) (ws : List ℕ) (bud : ℕ) : List (ℕ × List ℕ × ℕ) :=
  (pairs ws).flatMap (fun p => dkids c extra bud p.1 p.2.1 p.2.2)

theorem optimized_succ_eq (c : Cfg) (k extra : ℕ) (ws : List ℕ) (bud : ℕ) :
    optimized c (k + 1) extra ws bud =
      (doneN c.G c.NG ws || (kids c extra ws bud).any (fun x => optimized c k x.1 x.2.1 x.2.2)) := by
  rw [optimized, kids, List.any_flatMap]
  congr 1
  congr 1
  funext p
  obtain ⟨a, b, r⟩ := p
  exact dispatch_eq c extra (optimized c k) bud a b r

theorem optimized_false_of_kids {c : Cfg} {k extra : ℕ} {ws : List ℕ} {bud : ℕ}
    (hd : doneN c.G c.NG ws = false)
    (h : (kids c extra ws bud).any (fun x => optimized c k x.1 x.2.1 x.2.2) = false) :
    optimized c (k + 1) extra ws bud = false := by
  rw [optimized_succ_eq, hd, h]; rfl

def rootKids (c : Cfg) (n bud : ℕ) (ins : List ℕ) : List (ℕ × List ℕ × ℕ) :=
  ins.sublists.flatMap fun ws =>
    opt1 (Nat.ble ws.length (n + 1) && Nat.beq (cutsN c.P c.F ws) c.F && okG c bud ws) (n + 1 - ws.length, ws, bud)

theorem search_eq_kids (c : Cfg) (n bud : ℕ) (ins : List ℕ) :
    search c n bud ins = (rootKids c n bud ins).any (fun x => optimized c n x.1 x.2.1 x.2.2) := by
  unfold search rootKids
  simp only [List.any_flatMap, any_opt1]

def chunk {α : Type} (l : List α) (a w : ℕ) : List α := (l.drop a).take w

theorem any_false_step {α : Type} (l : List α) (f : α → Bool) (a w : ℕ)
    (h1 : (chunk l a w).any f = false) (h2 : (l.drop (a + w)).any f = false) : (l.drop a).any f = false := by
  rw [← List.take_append_drop w (l.drop a), List.any_append, List.drop_drop]
  unfold chunk at h1
  rw [h1, h2]; rfl

theorem any_false_end {α : Type} (l : List α) (f : α → Bool) (a : ℕ) (h : l.length ≤ a) :
    (l.drop a).any f = false := by
  rw [List.drop_eq_nil_of_le h]; rfl

theorem any_false_drop0 {α : Type} {l : List α} {f : α → Bool} (h : (l.drop 0).any f = false) :
    l.any f = false := h

theorem chunk_one {α : Type} (l : List α) (f : α → Bool) (i : ℕ) (d : α) (h : f (l.getD i d) = false) :
    (chunk l i 1).any f = false := by
  induction l generalizing i with
  | nil => simp [chunk]
  | cons x xs ih =>
    cases i with
    | zero => simpa [chunk] using h
    | succ i => exact ih i h

theorem chunk_link {α : Type} (l : List α) (f : α → Bool) (i : ℕ) (d x : α) (hl : l.getD i d = x)
    (h : f x = false) : (chunk l i 1).any f = false :=
  chunk_one l f i d (by rw [hl]; exact h)

end V7Cut

namespace V7Cut

open PEqualNP.CircuitLowerBounds

def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (bif b then 1 else 0) + 2 * bitsVal bs

def evalW (M : ℕ) (C : Circuit) (ins : List ℕ) : ℕ :=
  (C.gates.foldl (fun w g => w ++ [circuit_rs_act M w g]) ins).getD C.output 0

def varWs (n : ℕ) : List ℕ :=
  (List.range n).map fun i => bitsVal ((List.range (2 ^ n)).map fun k => k.testBit i)

theorem upper_of_words {n : ℕ} (C : Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C) (T : ℕ) (L : Lay)
    (h1 : evalW (2 ^ 2 ^ n - 1) C (varWs n) = T)
    (h2 : L.ins.length = n ∧ evalW (2 ^ L.N - 1) C L.ins = L.G) :
    (∀ x : Fin n → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧
    ∀ j : Fin L.N, T.testBit (PEqualNP.MetaComplexity.tableIndex
      (fun i : Fin n => (L.ins.getD i.val 0).testBit j.val)) = L.G.testBit j.val := by
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hg
    simpa only [legal, Set.mem_insert_iff, Set.mem_singleton_iff] using hC g hg

  have bits : ∀ (l : List Bool) (i : ℕ), (bitsVal l).testBit i = l.getD i false := by
    intro l
    induction l with
    | nil => intro i; simp [bitsVal]
    | cons b bs ih =>
      intro i
      have hb : (bif b then 1 else 0) < 2 ^ 1 := by cases b <;> decide
      have e : bitsVal (b :: bs) = 2 ^ 1 * bitsVal bs + (bif b then 1 else 0) := by
        simp only [bitsVal, Nat.pow_one]; omega
      rw [e, Nat.testBit_two_pow_mul_add _ hb]
      cases i with
      | zero => cases b <;> simp
      | succ j => simp [ih]
  have bitsLt : ∀ l : List Bool, bitsVal l < 2 ^ l.length := by
    intro l
    induction l with
    | nil => simp [bitsVal]
    | cons b bs ih =>
      simp only [bitsVal, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

  have tIdx : ∀ (m : ℕ) (x : Fin m → Bool),
      PEqualNP.MetaComplexity.tableIndex x = bitsVal (List.ofFn x) := by
    intro m
    induction m with
    | zero => intro x; simp [PEqualNP.MetaComplexity.tableIndex, bitsVal]
    | succ m ih =>
      intro x
      have h := ih (fun i => x i.succ)
      unfold PEqualNP.MetaComplexity.tableIndex at h ⊢
      rw [Fin.sum_univ_succ, List.ofFn_succ, bitsVal, ← h, Finset.mul_sum]
      congr 1
      · cases x 0 <;> simp
      · apply Finset.sum_congr rfl
        intro i _
        cases hx : x i.succ <;> simp [hx, Fin.val_succ, Nat.pow_succ, Nat.mul_comm]

  have evalBits : ∀ {N k : ℕ}, k < N → ∀ w : List ℕ,
      C.eval (w.map fun u => u.testBit k) = (evalW (2 ^ N - 1) C w).testBit k := by
    intro N k hk w
    have wb : ∀ gs : List Gate, (∀ g ∈ gs, legal g) → ∀ w : List ℕ,
        gs.foldl step (w.map fun u => u.testBit k) =
          (gs.foldl (fun w g => w ++ [circuit_rs_act (2 ^ N - 1) w g]) w).map fun u => u.testBit k := by
      intro gs
      induction gs with
      | nil => intro _ w; rfl
      | cons g gs ih =>
        intro hgs w
        rw [List.foldl_cons, circuit_rs_spec w g (hgs g List.mem_cons_self) hk]
        exact ih (fun g' h => hgs g' (List.mem_cons_of_mem _ h)) _
    show (C.gates.foldl step (w.map fun u => u.testBit k)).getD C.output false = _
    rw [wb C.gates hg w, circuit_rs_read]
    rfl
  have up : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x) := by
    intro x
    have hk : bitsVal (List.ofFn x) < 2 ^ n := by simpa using bitsLt (List.ofFn x)
    have e : List.ofFn x = (varWs n).map fun u => u.testBit (bitsVal (List.ofFn x)) := by
      apply List.ext_getElem (by simp [varWs])
      intro i h1 h2
      have hi : i < n := by simpa using h1
      simp only [varWs, List.getElem_map, List.getElem_range, bits]
      simp [List.getD_eq_getElem?_getD, hk]
      rw [bits]
      simp [List.getD_eq_getElem?_getD, hi]
    have := evalBits (N := 2 ^ n) hk (varWs n)
    rw [← e, h1] at this
    rw [tIdx]
    exact this
  refine ⟨up, ?_⟩
  intro j
  rw [← up, ← h2.2, ← evalBits j.isLt L.ins]
  congr 1
  apply List.ext_getElem (by simp [h2.1])
  intro i hi hj
  have hlt : i < L.ins.length := by simpa using hj
  simp only [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, Option.getD_some]

def pkS (S : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2 ^ S * pkS S xs

def colsOK (Wp Wc K N : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, p :: ps => Nat.blt p N && Nat.beq (Nat.land (Nat.shiftRight Wp p) K) (Nat.land (Nat.shiftRight Wc i) K) &&
      colsOK Wp Wc K N (i + 1) ps

def cubeChkP (L Lc : Lay) (c : Cube) : Bool :=
  Nat.beq L.ins.length Lc.ins.length && Nat.beq c.idx.length Lc.N && Nat.ble Lc.N L.N &&
    (L.G :: L.ins).all (fun w => Nat.blt w (2 ^ L.N)) && (Lc.G :: Lc.ins).all (fun w => Nat.blt w (2 ^ Lc.N)) &&
    Nat.beq c.cm (maskOf c.idx) && !Nat.beq Lc.G 0 && !Nat.beq Lc.G (2 ^ Lc.N - 1) &&
    colsOK (pkS L.N (L.G :: L.ins)) (pkS L.N (Lc.G :: Lc.ins)) (pkS L.N (List.replicate (L.ins.length + 1) 1)) L.N 0
      c.idx

def cubesChkP (L : Lay) : List Cube → List Lay → Bool
  | [], [] => true
  | c :: cs, Lc :: Ls => cubeChkP L Lc c && cubesChkP L cs Ls
  | _, _ => false

def layOkB (L : Lay) : Bool :=
  Nat.ble 1 L.P && Nat.ble (2 * L.P) L.N && Nat.blt L.G (2 ^ L.N) && L.ins.all (fun w => Nat.blt w (2 ^ L.N)) &&
    Nat.beq (Nat.land L.G (2 ^ (2 * L.P) - 1)) (Nat.shiftLeft (2 ^ L.P - 1) L.P)

def lbChk (L : Lay) (cs : List Cube) (Ls : List Lay) (n : ℕ) : Bool :=
  layOkB L && Nat.blt n 128 && cs.all (fun c => Nat.ble c.lam (128 + n)) && cubesChkP L cs Ls

theorem lb_of_chk (L : Lay) (cs : List Cube) (Ls : List Lay) (n : ℕ) (h : lbChk L cs Ls n = true)
    (hLB : List.Forall₂ (fun c Lc => LB Lc c.lam) cs Ls)
    (hs : search (cfgOf L cs) n (bud0 cs n) L.ins = false) : LB L (n + 1) := by

  have pkBit : ∀ (S : ℕ) (xs : List ℕ), (∀ x ∈ xs, x < 2 ^ S) → ∀ (v p : ℕ), p < S →
      (pkS S xs).testBit (v * S + p) = (xs.getD v 0).testBit p := by
    intro S xs hxs
    induction xs with
    | nil => intro v p _; simp [pkS]
    | cons x xs ih =>
      intro v p hp
      have hx := hxs x List.mem_cons_self
      have e : pkS S (x :: xs) = 2 ^ S * pkS S xs + x := by simp only [pkS]; omega
      rw [e, Nat.testBit_two_pow_mul_add _ hx]
      cases v with
      | zero => simp [hp]
      | succ v =>
        have h1 : ¬ ((v + 1) * S + p < S) := by rw [Nat.succ_mul]; generalize v * S = t; omega
        have h2 : (v + 1) * S + p - S = v * S + p := by rw [Nat.succ_mul]; generalize v * S = t; omega
        simp only [h1, ↓reduceIte]
        rw [h2, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) v p hp]
        simp
  have onesBit : ∀ {S m v : ℕ}, 0 < S → v < m → (pkS S (List.replicate m 1)).testBit (v * S) = true := by
    intro S m v hS hv
    have h1 : (1 : ℕ) < 2 ^ S := Nat.one_lt_two_pow (by omega)
    have := pkBit S (List.replicate m 1) (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact h1) v 0 hS
    rw [Nat.add_zero] at this
    rw [this]
    simp [List.getD_eq_getElem?_getD, hv]
  have colsSpec : ∀ {Wp Wc K N : ℕ} (idx : List ℕ) (i0 : ℕ), colsOK Wp Wc K N i0 idx = true →
      ∀ i < idx.length, idx.getD i 0 < N ∧
        Nat.land (Nat.shiftRight Wp (idx.getD i 0)) K = Nat.land (Nat.shiftRight Wc (i0 + i)) K := by
    intro Wp Wc K N idx
    induction idx with
    | nil => intro i0 _ i hi; exact absurd hi (by simp)
    | cons p ps ih =>
      intro i0 h i hi
      simp only [colsOK, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      cases i with
      | zero =>
        refine ⟨by simpa [Nat.blt_eq] using h1, ?_⟩
        simpa using Nat.eq_of_beq_eq_true h2
      | succ j =>
        have := ih (i0 + 1) h3 j (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
  have colBit : ∀ {Wp Wc K p i S v : ℕ}, K.testBit (v * S) = true →
      Nat.land (Nat.shiftRight Wp p) K = Nat.land (Nat.shiftRight Wc i) K →
      Wp.testBit (v * S + p) = Wc.testBit (v * S + i) := by
    intro Wp Wc K p i S v hK h
    have := congrArg (fun z => z.testBit (v * S)) h
    simp only [Nat.land_eq, Nat.shiftRight_eq, Nat.testBit_and, Nat.testBit_shiftRight, hK, Bool.and_true] at this
    rw [Nat.add_comm _ p, Nat.add_comm _ i]
    exact this

  have chkP : ∀ (Lc : Lay) (c : Cube), cubeChkP L Lc c = true → cubeChk L Lc c := by
    intro Lc c h
    simp only [cubeChkP, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlen, hN⟩, hle⟩, hwP⟩, hwC⟩, hcm⟩, hG0⟩, hGM⟩, hcols⟩ := h
    have hlen' : L.ins.length = Lc.ins.length := Nat.eq_of_beq_eq_true hlen
    have hN' : c.idx.length = Lc.N := Nat.eq_of_beq_eq_true hN
    have hle' : Lc.N ≤ L.N := Nat.le_of_ble_eq_true hle
    have hwP' : ∀ w ∈ L.G :: L.ins, w < 2 ^ L.N := by
      intro w hw; have := List.all_eq_true.mp hwP w hw; simpa [Nat.blt_eq] using this
    have hwC' : ∀ w ∈ Lc.G :: Lc.ins, w < 2 ^ Lc.N := by
      intro w hw; have := List.all_eq_true.mp hwC w hw; simpa [Nat.blt_eq] using this
    have hwC'' : ∀ w ∈ Lc.G :: Lc.ins, w < 2 ^ L.N := fun w hw =>
      lt_of_lt_of_le (hwC' w hw) (Nat.pow_le_pow_right (by norm_num) hle')
    have hcols' := colsSpec c.idx 0 hcols
    have hpos : ∀ i < c.idx.length, c.idx.getD i 0 < L.N := fun i hi => (hcols' i hi).1
    have key : ∀ v < L.ins.length + 1,
        gather c.idx ((L.G :: L.ins).getD v 0) = (Lc.G :: Lc.ins).getD v 0 := by
      intro v hv
      have hyv : (Lc.G :: Lc.ins).getD v 0 < 2 ^ Lc.N := by
        by_cases hvy : v < (Lc.G :: Lc.ins).length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvy, Option.getD_some]
          exact hwC' _ (List.getElem_mem hvy)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hvy)]; exact Nat.two_pow_pos _
      apply Nat.eq_of_testBit_eq
      intro i
      rw [gather, testBit_wordOf]
      by_cases hi : i < c.idx.length
      · rw [decide_eq_true hi, Bool.true_and]
        obtain ⟨hp, hcol⟩ := hcols' i hi
        have hS' : 0 < L.N := lt_of_le_of_lt (Nat.zero_le _) hp
        have hb := colBit (S := L.N) (v := v) (onesBit hS' hv) hcol
        rw [pkBit L.N _ hwP' v _ hp, Nat.zero_add,
          pkBit L.N _ hwC'' v _ (lt_of_lt_of_le (hN' ▸ hi) hle')] at hb
        exact hb
      · rw [decide_eq_false hi, Bool.false_and]
        exact (rs_tb_high hyv (by omega)).symm
    refine ⟨?_, ?_, hN', Nat.eq_of_beq_eq_true hcm, ?_, ?_, ?_⟩
    · apply List.ext_getElem (by simp [hlen'])
      intro n h1 h2
      have := key (n + 1) (by simp at h1; omega)
      simp only [List.getD_cons_succ] at this
      rw [List.getElem_map, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]
      exact this
    · exact key 0 (by omega)
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := gather_mem_getD hp
      exact hpos i hi
    · intro e; rw [e] at hG0; exact absurd hG0 (by decide)
    · intro e; rw [e, Nat.beq_refl] at hGM; exact absurd hGM (by decide)

  have batch : ∀ (cs : List Cube) (Ls : List Lay), cubesChkP L cs Ls = true →
      List.Forall₂ (fun c Lc => LB Lc c.lam) cs Ls → ∀ c ∈ cs, CubeSem L c ∧ LBc L c := by
    intro cs
    induction cs with
    | nil => intro Ls _ _; exact cubes_nil L
    | cons c cs ih =>
      intro Ls h hLB
      cases hLB with
      | cons h1 h2 =>
        simp only [cubesChkP, Bool.and_eq_true] at h
        exact cubes_cons (cube_of_chk L _ c (chkP _ c h.1) h1) (ih _ h.2 h2)

  have layOk : layOkB L = true → L.ok := by
    intro h
    simp only [layOkB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, by simpa [Nat.blt_eq] using h3, ?_, ?_⟩
    · intro w hw
      have := List.all_eq_true.mp h4 w hw
      simpa [Nat.blt_eq] using this
    · have := Nat.eq_of_beq_eq_true h5
      simpa only [Nat.land_eq, Nat.shiftLeft_eq'] using this
  simp only [lbChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine lb_of_search L (layOk h1) cs (batch cs Ls h4 hLB) n (by simpa [Nat.blt_eq] using h2) ?_ hs
  intro c hc
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h3 c hc)

end V7Cut

open PEqualNP.CircuitLowerBounds
open V7Cut

def L8 : Lay := ⟨6, 28, 0x8080fc0, [0x0, 0xaaaaff6, 0xccccfed, 0xf0f0fdb, 0xfffffff, 0xff00e38, 0xfffffff]⟩
def cs8 : List Cube := []
set_option maxHeartbeats 0 in
theorem s8 : search (cfgOf L8 cs8) 1 (bud0 cs8 1) L8.ins = false := by decide +kernel
theorem lb8 : LB L8 2 :=
  lb_of_chk L8 cs8 [] 1 (by decide +kernel) .nil s8

def L9 : Lay := ⟨4, 24, 0xfffef0, [0xffffff, 0xaaaa10, 0xcccc20, 0xf0f040, 0xffffff, 0xff0080, 0xffffff]⟩
def cs9 : List Cube := []
set_option maxHeartbeats 0 in
theorem s9 : search (cfgOf L9 cs9) 2 (bud0 cs9 2) L9.ins = false := by decide +kernel
theorem lb9 : LB L9 3 :=
  lb_of_chk L9 cs9 [] 2 (by decide +kernel) .nil s9

def L10 : Lay := ⟨6, 28, 0x8080fc0, [0x0, 0xaaaaff6, 0xccccfed, 0xf0f0fdb, 0xff00e38, 0x0, 0xfffffff]⟩
def cs10 : List Cube := []
set_option maxHeartbeats 0 in
theorem s10 : search (cfgOf L10 cs10) 1 (bud0 cs10 1) L10.ins = false := by decide +kernel
theorem lb10 : LB L10 2 :=
  lb_of_chk L10 cs10 [] 1 (by decide +kernel) .nil s10

def L11 : Lay := ⟨10, 36, 0xfeaaffc00, [0xfffffffff, 0xaaaa07c00, 0xcccc9aa4a, 0xf0f0e330c, 0xff00fc0b0, 0x0, 0xfffffffff]⟩
def cs11 : List Cube := []
set_option maxHeartbeats 0 in
theorem s11 : search (cfgOf L11 cs11) 2 (bud0 cs11 2) L11.ins = false := by decide +kernel
theorem lb11 : LB L11 3 :=
  lb_of_chk L11 cs11 [] 2 (by decide +kernel) .nil s11

def L12 : Lay := ⟨10, 36, 0xaaa8ffc00, [0xaaaaffc4a, 0x0, 0xcccca4e91, 0xf0f0c7314, 0xfffffffff, 0xff00f83a0, 0xfffffffff]⟩
def cs12 : List Cube := []
set_option maxHeartbeats 0 in
theorem s12 : search (cfgOf L12 cs12) 2 (bud0 cs12 2) L12.ins = false := by decide +kernel
theorem lb12 : LB L12 3 :=
  lb_of_chk L12 cs12 [] 2 (by decide +kernel) .nil s12

def L13 : Lay := ⟨10, 36, 0xeaeaffc00, [0xaaaa39c00, 0xfffffffff, 0xccccd6a52, 0xf0f0e718c, 0xfffffffff, 0xff00f83e0, 0xfffffffff]⟩
def cs13 : List Cube := []
set_option maxHeartbeats 0 in
theorem s13 : search (cfgOf L13 cs13) 1 (bud0 cs13 1) L13.ins = false := by decide +kernel
theorem lb13 : LB L13 2 :=
  lb_of_chk L13 cs13 [] 1 (by decide +kernel) .nil s13

def L14 : Lay := ⟨8, 32, 0xa800ff00, [0xaaaaffb6, 0x0, 0xccccc7c5, 0xf0f0f8e8, 0xff00ff5b, 0x0, 0xffffffff]⟩
def cs14 : List Cube := []
set_option maxHeartbeats 0 in
theorem s14 : search (cfgOf L14 cs14) 2 (bud0 cs14 2) L14.ins = false := by decide +kernel
theorem lb14 : LB L14 3 :=
  lb_of_chk L14 cs14 [] 2 (by decide +kernel) .nil s14

def L15 : Lay := ⟨10, 36, 0xeaeaffc00, [0xaaaa39c00, 0xfffffffff, 0xccccd6a52, 0xf0f0e718c, 0xff00f83e0, 0x0, 0xfffffffff]⟩
def cs15 : List Cube := []
set_option maxHeartbeats 0 in
theorem s15 : search (cfgOf L15 cs15) 1 (bud0 cs15 1) L15.ins = false := by decide +kernel
theorem lb15 : LB L15 2 :=
  lb_of_chk L15 cs15 [] 1 (by decide +kernel) .nil s15

def L16 : Lay := ⟨10, 36, 0xaaa8ffc00, [0xaaaaffc4a, 0xcccca4e91, 0x0, 0xf0f0c7314, 0xfffffffff, 0xff00f83a0, 0xfffffffff]⟩
def cs16 : List Cube := []
set_option maxHeartbeats 0 in
theorem s16 : search (cfgOf L16 cs16) 2 (bud0 cs16 2) L16.ins = false := by decide +kernel
theorem lb16 : LB L16 3 :=
  lb_of_chk L16 cs16 [] 2 (by decide +kernel) .nil s16

def L17 : Lay := ⟨10, 36, 0xeaeaffc00, [0xaaaa39c00, 0xccccd6a52, 0xfffffffff, 0xf0f0e718c, 0xfffffffff, 0xff00f83e0, 0xfffffffff]⟩
def cs17 : List Cube := []
set_option maxHeartbeats 0 in
theorem s17 : search (cfgOf L17 cs17) 1 (bud0 cs17 1) L17.ins = false := by decide +kernel
theorem lb17 : LB L17 2 :=
  lb_of_chk L17 cs17 [] 1 (by decide +kernel) .nil s17

def L18 : Lay := ⟨10, 36, 0xa888ffc00, [0xaaaaffdaa, 0xcccc8fe15, 0x0, 0xf0f0f334c, 0xff00fc2f0, 0x0, 0xfffffffff]⟩
def cs18 : List Cube := []
set_option maxHeartbeats 0 in
theorem s18 : search (cfgOf L18 cs18) 2 (bud0 cs18 2) L18.ins = false := by decide +kernel
theorem lb18 : LB L18 3 :=
  lb_of_chk L18 cs18 [] 2 (by decide +kernel) .nil s18

def L19 : Lay := ⟨12, 40, 0xeac8fff000, [0xaaaa3f3252, 0xccccc9f889, 0xffffffffff, 0xf0f0f1c714, 0xff00fe0da0, 0x0, 0xffffffffff]⟩
def cs19 : List Cube := []
set_option maxHeartbeats 0 in
theorem s19 : search (cfgOf L19 cs19) 3 (bud0 cs19 3) L19.ins = false := by decide +kernel
theorem lb19 : LB L19 4 :=
  lb_of_chk L19 cs19 [] 3 (by decide +kernel) .nil s19

def L20 : Lay := ⟨10, 36, 0xaaa8ffc00, [0xaaaaffc4a, 0xcccca4e91, 0xf0f0c7314, 0x0, 0xfffffffff, 0xff00f83a0, 0xfffffffff]⟩
def cs20 : List Cube := []
set_option maxHeartbeats 0 in
theorem s20 : search (cfgOf L20 cs20) 2 (bud0 cs20 2) L20.ins = false := by decide +kernel
theorem lb20 : LB L20 3 :=
  lb_of_chk L20 cs20 [] 2 (by decide +kernel) .nil s20

def L21 : Lay := ⟨10, 36, 0xeaeaffc00, [0xaaaa39c00, 0xccccd6a52, 0xf0f0e718c, 0xfffffffff, 0xfffffffff, 0xff00f83e0, 0xfffffffff]⟩
def cs21 : List Cube := []
set_option maxHeartbeats 0 in
theorem s21 : search (cfgOf L21 cs21) 1 (bud0 cs21 1) L21.ins = false := by decide +kernel
theorem lb21 : LB L21 2 :=
  lb_of_chk L21 cs21 [] 1 (by decide +kernel) .nil s21

def L22 : Lay := ⟨10, 36, 0xa888ffc00, [0xaaaaffdaa, 0xcccc8fe15, 0xf0f0f334c, 0x0, 0xff00fc2f0, 0x0, 0xfffffffff]⟩
def cs22 : List Cube := []
set_option maxHeartbeats 0 in
theorem s22 : search (cfgOf L22 cs22) 2 (bud0 cs22 2) L22.ins = false := by decide +kernel
theorem lb22 : LB L22 3 :=
  lb_of_chk L22 cs22 [] 2 (by decide +kernel) .nil s22

def L23 : Lay := ⟨12, 40, 0xeac8fff000, [0xaaaa3f3252, 0xccccc9f889, 0xf0f0f1c714, 0xffffffffff, 0xff00fe0da0, 0x0, 0xffffffffff]⟩
def cs23 : List Cube := []
set_option maxHeartbeats 0 in
theorem s23 : search (cfgOf L23 cs23) 3 (bud0 cs23 3) L23.ins = false := by decide +kernel
theorem lb23 : LB L23 4 :=
  lb_of_chk L23 cs23 [] 3 (by decide +kernel) .nil s23

def L24 : Lay := ⟨10, 36, 0xc888ffc00, [0xaaaa8fe2a, 0xccccffd95, 0xf0f0f334c, 0xff00fc2f0, 0x0, 0x0, 0xfffffffff]⟩
def cs24 : List Cube := []
set_option maxHeartbeats 0 in
theorem s24 : search (cfgOf L24 cs24) 2 (bud0 cs24 2) L24.ins = false := by decide +kernel
theorem lb24 : LB L24 3 :=
  lb_of_chk L24 cs24 [] 2 (by decide +kernel) .nil s24

def L25 : Lay := ⟨12, 40, 0xeaa8fff000, [0xaaaa1ff04a, 0xcccce93c91, 0xf0f0f1cb14, 0xff00fe07a0, 0xffffffffff, 0x0, 0xffffffffff]⟩
def cs25 : List Cube := []
set_option maxHeartbeats 0 in
theorem s25 : search (cfgOf L25 cs25) 5 (bud0 cs25 5) L25.ins = false := by decide +kernel
theorem lb25 : LB L25 6 :=
  lb_of_chk L25 cs25 [] 5 (by decide +kernel) .nil s25

def L26 : Lay := ⟨10, 36, 0xeaaaffc00, [0xaaaa1fc00, 0xcccceab2a, 0xf0f0f32cc, 0xff00fc1f0, 0xfffffffff, 0xfffffffff, 0xfffffffff]⟩
def cs26 : List Cube := []
set_option maxHeartbeats 0 in
theorem s26 : search (cfgOf L26 cs26) 2 (bud0 cs26 2) L26.ins = false := by decide +kernel
theorem lb26 : LB L26 3 :=
  lb_of_chk L26 cs26 [] 2 (by decide +kernel) .nil s26

def L2 : Lay := ⟨25, 82, 0x3ebabe803fffffe000000, [0x3ffffffffffffffffffff, 0x2aaaaaaa871fc9e08aa4a, 0x0, 0x3333333325e67192e338c, 0x3c3c3c3c39f87e08dc360, 0x3fc03fc03e007ff700095, 0x3fffc0003fff801f35400]⟩
def cs2 : List Cube := []
set_option maxHeartbeats 0 in
theorem s2 : search (cfgOf L2 cs2) 4 (bud0 cs2 4) L2.ins = false := by decide +kernel
theorem lb2 : LB L2 5 :=
  lb_of_chk L2 cs2 [] 4 (by decide +kernel) .nil s2

def L3 : Lay := ⟨25, 82, 0x3ebabe803fffffe000000, [0x3ffffffffffffffffffff, 0x2aaaaaaa871fc9e08aa4a, 0x3333333325e67192e338c, 0x0, 0x3c3c3c3c39f87e08dc360, 0x3fc03fc03e007ff700095, 0x3fffc0003fff801f35400]⟩
def cs3 : List Cube := []
set_option maxHeartbeats 0 in
theorem s3 : search (cfgOf L3 cs3) 4 (bud0 cs3 4) L3.ins = false := by decide +kernel
theorem lb3 : LB L3 5 :=
  lb_of_chk L3 cs3 [] 4 (by decide +kernel) .nil s3

def L4 : Lay := ⟨19, 70, 0x3fffbfc03ffff80000, [0x3fffffffffffffffff, 0x2aaaaaaa949d5292aa, 0x3333333318e66318cc, 0x3c3c3c3c1f0783c0f0, 0x3fffffffffffffffff, 0x3fc03fc02007f80000, 0x3fffc0003ff8042500]⟩
def cs4 : List Cube := []
set_option maxHeartbeats 0 in
theorem s4 : search (cfgOf L4 cs4) 3 (bud0 cs4 3) L4.ins = false := by decide +kernel
theorem lb4 : LB L4 4 :=
  lb_of_chk L4 cs4 [] 3 (by decide +kernel) .nil s4

def L5 : Lay := ⟨20, 72, 0xa888a800fffff00000, [0xaaaaaaaafffff6b6b6, 0xcccccccc8ffc786dc5, 0x0, 0x0, 0xf0f0f0f0f38f8d38e8, 0xff00ff00fc0ffbc05b, 0xffff0000fff00fdb00]⟩
def cs5 : List Cube := []
set_option maxHeartbeats 0 in
theorem s5 : search (cfgOf L5 cs5) 4 (bud0 cs5 4) L5.ins = false := by decide +kernel
theorem lb5 : LB L5 5 :=
  lb_of_chk L5 cs5 [] 4 (by decide +kernel) .nil s5

def L6 : Lay := ⟨23, 78, 0x3aaabaaa3fffff800000, [0x2aaaaaaa87f8ff80204a, 0x333333333aa749e54c91, 0x3c3c3c3c3cc78e598b14, 0x3fc03fc03f07f03e07a0, 0x3fffffffffffffffffff, 0x3fffc0003ff8007fd000, 0x3fffffffffffffffffff]⟩
def cs6 : List Cube := [⟨0x15555555400000000000, 2, [58, 56, 52, 74, 72, 68, 60, 60, 60, 76, 76, 76, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76]⟩, ⟨0x2aaaaaaa800000000000, 3, [47, 47, 47, 47, 49, 51, 55, 63, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77]⟩, ⟨0xcccccccc00000000000, 3, [50, 47, 54, 47, 58, 62, 47, 66, 70, 74, 51, 51, 55, 55, 59, 63, 63, 67, 71, 75, 46, 47, 50, 51, 54, 55, 58, 59, 62, 63, 66, 67, 70, 71, 74, 75]⟩, ⟨0x33333333000000000000, 2, [48, 52, 56, 56, 52, 64, 68, 72, 72, 68, 49, 53, 57, 60, 60, 65, 69, 73, 76, 76, 48, 49, 52, 53, 56, 57, 60, 61, 64, 65, 68, 69, 72, 73, 76, 77]⟩, ⟨0x3c3c3c3c00000000000, 3, [48, 47, 54, 47, 56, 62, 47, 64, 70, 72, 49, 49, 55, 55, 57, 63, 63, 65, 71, 73, 46, 47, 48, 49, 54, 55, 56, 57, 62, 63, 64, 65, 70, 71, 72, 73]⟩, ⟨0x3c3c3c3c000000000000, 2, [50, 52, 58, 58, 52, 66, 68, 74, 74, 68, 51, 53, 59, 60, 60, 67, 69, 75, 76, 76, 50, 51, 52, 53, 58, 59, 60, 61, 66, 67, 68, 69, 74, 75, 76, 77]⟩, ⟨0x3fc03fc00000000000, 3, [48, 47, 50, 47, 52, 62, 47, 64, 66, 68, 49, 49, 51, 51, 53, 63, 63, 65, 67, 69, 46, 47, 48, 49, 50, 51, 52, 53, 62, 63, 64, 65, 66, 67, 68, 69]⟩, ⟨0x3fc03fc0000000000000, 2, [54, 56, 58, 58, 56, 70, 72, 74, 74, 72, 55, 57, 59, 60, 60, 71, 73, 75, 76, 76, 54, 55, 56, 57, 58, 59, 60, 61, 70, 71, 72, 73, 74, 75, 76, 77]⟩, ⟨0x3fffc00000000000, 6, [48, 47, 50, 47, 52, 54, 47, 56, 58, 58, 56, 52, 49, 49, 51, 51, 53, 55, 55, 57, 59, 60, 60, 60, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]⟩, ⟨0x3fffc000000000000000, 3, [62, 64, 66, 68, 70, 72, 74, 74, 72, 68, 63, 65, 67, 69, 71, 73, 75, 76, 76, 76, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]⟩]
set_option maxHeartbeats 0 in
theorem s6 : search (cfgOf L6 cs6) 6 (bud0 cs6 6) L6.ins = false := by decide +kernel
theorem lb6 : LB L6 7 :=
  lb_of_chk L6 cs6 [L8, L9, L12, L13, L16, L17, L20, L21, L25, L26] 6 (by decide +kernel) (.cons lb8 (.cons lb9 (.cons lb12 (.cons lb13 (.cons lb16 (.cons lb17 (.cons lb20 (.cons lb21 (.cons lb25 (.cons lb26 .nil)))))))))) s6

def L7 : Lay := ⟨25, 82, 0x3aaa32223fffffe000000, [0x2aaaaaaa87ffc7e266a2a, 0x333333333911fff888595, 0x3c3c3c3c3e1e79970d34c, 0x3fc03fc03fe07e0fd02f0, 0x3fffc0003fff801dbbc00, 0x0, 0x3ffffffffffffffffffff]⟩
def cs7 : List Cube := [⟨0x155555554000000000000, 2, [62, 60, 56, 78, 76, 72, 64, 64, 64, 80, 80, 80, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80]⟩, ⟨0x2aaaaaaa8000000000000, 3, [51, 55, 59, 63, 67, 67, 55, 67, 59, 63, 53, 57, 61, 65, 69, 71, 71, 75, 75, 79, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81]⟩, ⟨0xcccccccc000000000000, 3, [70, 67, 55, 74, 67, 59, 78, 63, 71, 71, 71, 75, 75, 75, 79, 79, 50, 51, 54, 55, 58, 59, 62, 63, 66, 67, 70, 71, 74, 75, 78, 79]⟩, ⟨0x333333330000000000000, 2, [52, 56, 60, 60, 56, 68, 72, 76, 76, 72, 53, 57, 61, 64, 64, 69, 73, 77, 80, 80, 52, 53, 56, 57, 60, 61, 64, 65, 68, 69, 72, 73, 76, 77, 80, 81]⟩, ⟨0x3c3c3c3c000000000000, 3, [52, 51, 60, 59, 68, 67, 74, 67, 59, 76, 53, 53, 61, 61, 69, 69, 75, 75, 75, 77, 50, 51, 52, 53, 58, 59, 60, 61, 66, 67, 68, 69, 74, 75, 76, 77]⟩, ⟨0x3c3c3c3c0000000000000, 4, [56, 55, 62, 56, 63, 70, 55, 72, 78, 63, 78, 72, 57, 57, 64, 64, 65, 71, 71, 73, 79, 79, 80, 80, 54, 55, 56, 57, 62, 63, 64, 65, 70, 71, 72, 73, 78, 79, 80, 81]⟩, ⟨0x3fc03fc000000000000, 3, [52, 51, 56, 55, 68, 67, 70, 67, 55, 72, 53, 53, 57, 57, 69, 69, 71, 71, 71, 73, 50, 51, 52, 53, 54, 55, 56, 57, 66, 67, 68, 69, 70, 71, 72, 73]⟩, ⟨0x3fc03fc00000000000000, 4, [60, 59, 62, 60, 63, 74, 59, 76, 78, 63, 78, 76, 61, 61, 64, 64, 65, 75, 75, 77, 79, 79, 80, 80, 58, 59, 60, 61, 62, 63, 64, 65, 74, 75, 76, 77, 78, 79, 80, 81]⟩, ⟨0x3fffc000000000000, 3, [52, 51, 56, 55, 60, 59, 62, 60, 56, 63, 53, 53, 57, 57, 61, 61, 64, 64, 64, 65, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65]⟩, ⟨0x3fffc0000000000000000, 6, [68, 67, 70, 67, 72, 74, 67, 76, 78, 78, 76, 72, 69, 69, 71, 71, 73, 75, 75, 77, 79, 80, 80, 80, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81]⟩]
set_option maxHeartbeats 0 in
theorem s7 : search (cfgOf L7 cs7) 6 (bud0 cs7 6) L7.ins = false := by decide +kernel
theorem lb7 : LB L7 7 :=
  lb_of_chk L7 cs7 [L10, L11, L14, L15, L18, L19, L22, L23, L24, L25] 6 (by decide +kernel) (.cons lb10 (.cons lb11 (.cons lb14 (.cons lb15 (.cons lb18 (.cons lb19 (.cons lb22 (.cons lb23 (.cons lb24 (.cons lb25 .nil)))))))))) s7

def L0 : Lay := ⟨52, 168, 0xeac8eac8eac80000fffffffffffff0000000000000, [0xaaaaaaaaaaaaaaaa3f38ffc78ffc72528d6c68d6c6, 0xccccccccccccccccc9ff18fff18ff889e18b5e18b5, 0xffffffffffffffffffffffffffffffffffffffffff, 0xf0f0f0f0f0f0f0f0f1cfe0f8fe0f8714de0e8de0e8, 0xff00ff00ff00ff00fe0fff00fff00da0fbd00fbd00, 0xffff0000ffff0000fff00000ffffffff0000036b5b, 0xffffffff00000000ffffffff00000fff36b5b00000]⟩
def cs0 : List Cube := []
set_option maxHeartbeats 0 in
theorem s0 : search (cfgOf L0 cs0) 5 (bud0 cs0 5) L0.ins = false := by decide +kernel
theorem lb0 : LB L0 6 :=
  lb_of_chk L0 cs0 [] 5 (by decide +kernel) .nil s0

def L1 : Lay := ⟨52, 168, 0xeac8eac8eac80000fffffffffffff0000000000000, [0xaaaaaaaaaaaaaaaa3f38ffc78ffc72528d6c68d6c6, 0xccccccccccccccccc9ff18fff18ff889e18b5e18b5, 0xf0f0f0f0f0f0f0f0f1cfe0f8fe0f8714de0e8de0e8, 0xffffffffffffffffffffffffffffffffffffffffff, 0xff00ff00ff00ff00fe0fff00fff00da0fbd00fbd00, 0xffff0000ffff0000fff00000ffffffff0000036b5b, 0xffffffff00000000ffffffff00000fff36b5b00000]⟩
def cs1 : List Cube := []
set_option maxHeartbeats 0 in
theorem s1 : search (cfgOf L1 cs1) 5 (bud0 cs1 5) L1.ins = false := by decide +kernel
theorem lb1 : LB L1 6 :=
  lb_of_chk L1 cs1 [] 5 (by decide +kernel) .nil s1

def Lmain : Lay := ⟨64, 256, 0xeaaac888eaa8c888eaaac88800000000ffffffffffffffff0000000000000000, [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa75f9fdf1ffd3efbe3059fd614b82ca88, 0xccccccccccccccccccccccccccccccccbebf7f8eec2dfdfd2ebf4b8cec0db5fc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f08e77d70f717f5ad78e77d50770774ad7, 0xff00ff00ff00ff00ff00ff00ff00ff00ab5723ce0cbe3b43a951238e0cbe3b43, 0xffff0000ffff0000ffff0000ffff0000676383f597d682bb672383f595d482bb, 0xffffffff00000000ffffffff00000000c3777cb18eef3fffc3663490866b3d37, 0xffffffffffffffff0000000000000000ffe8b34e7710d524d7e0324a37105524]⟩
def csMain : List Cube := [⟨0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000, 6, [166, 165, 135, 172, 166, 142, 173, 143, 180, 165, 149, 182, 151, 188, 173, 157, 188, 182, 158, 159, 198, 197, 135, 204, 198, 142, 205, 143, 212, 197, 149, 214, 151, 220, 205, 157, 220, 214, 158, 159, 230, 229, 236, 230, 237, 244, 229, 246, 252, 237, 252, 246, 167, 167, 167, 174, 174, 174, 175, 175, 181, 181, 181, 183, 183, 189, 189, 189, 190, 190, 190, 191, 199, 199, 199, 206, 206, 206, 207, 207, 213, 213, 213, 215, 215, 221, 221, 221, 222, 222, 222, 223, 231, 231, 238, 238, 239, 245, 245, 247, 253, 253, 254, 254, 132, 133, 134, 135, 140, 141, 142, 143, 148, 149, 150, 151, 156, 157, 158, 159, 164, 165, 166, 167, 172, 173, 174, 175, 180, 181, 182, 183, 188, 189, 190, 191, 196, 197, 198, 199, 204, 205, 206, 207, 212, 213, 214, 215, 220, 221, 222, 223, 228, 229, 230, 231, 236, 237, 238, 239, 244, 245, 246, 247, 252, 253, 254, 255]⟩, ⟨0xff00ff00ff00ff00ff00ff00ff00ff0000000000000000000000000000000000, 6, [170, 169, 139, 172, 170, 142, 173, 143, 184, 169, 153, 186, 155, 188, 173, 157, 188, 186, 158, 159, 202, 201, 139, 204, 202, 142, 205, 143, 216, 201, 153, 218, 155, 220, 205, 157, 220, 218, 158, 159, 234, 233, 236, 234, 237, 248, 233, 250, 252, 237, 252, 250, 171, 171, 171, 174, 174, 174, 175, 175, 185, 185, 185, 187, 187, 189, 189, 189, 190, 190, 190, 191, 203, 203, 203, 206, 206, 206, 207, 207, 217, 217, 217, 219, 219, 221, 221, 221, 222, 222, 222, 223, 235, 235, 238, 238, 239, 249, 249, 251, 253, 253, 254, 254, 136, 137, 138, 139, 140, 141, 142, 143, 152, 153, 154, 155, 156, 157, 158, 159, 168, 169, 170, 171, 172, 173, 174, 175, 184, 185, 186, 187, 188, 189, 190, 191, 200, 201, 202, 203, 204, 205, 206, 207, 216, 217, 218, 219, 220, 221, 222, 223, 232, 233, 234, 235, 236, 237, 238, 239, 248, 249, 250, 251, 252, 253, 254, 255]⟩, ⟨0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000000000000000000, 5, [161, 131, 169, 139, 161, 145, 147, 169, 153, 155, 193, 131, 201, 139, 209, 147, 209, 201, 153, 155, 225, 233, 225, 209, 233, 163, 163, 171, 171, 177, 177, 179, 185, 185, 187, 195, 195, 203, 203, 211, 211, 217, 217, 217, 219, 227, 235, 241, 241, 249, 129, 131, 137, 139, 145, 147, 153, 155, 161, 163, 169, 171, 177, 179, 185, 187, 193, 195, 201, 203, 209, 211, 217, 219, 225, 227, 233, 235, 241, 243, 249, 251]⟩, ⟨0xaa00aa00aa00aa00aa00aa00aa00aa00000000000000000000000000000000, 5, [161, 131, 165, 135, 161, 145, 147, 165, 149, 151, 193, 131, 197, 135, 209, 147, 209, 197, 149, 151, 225, 229, 225, 209, 229, 163, 163, 167, 167, 177, 177, 179, 181, 181, 183, 195, 195, 199, 199, 211, 211, 213, 213, 213, 215, 227, 231, 241, 241, 245, 129, 131, 133, 135, 145, 147, 149, 151, 161, 163, 165, 167, 177, 179, 181, 183, 193, 195, 197, 199, 209, 211, 213, 215, 225, 227, 229, 231, 241, 243, 245, 247]⟩, ⟨0xaaaa0000aaaa0000aaaa0000aaaa000000000000000000000000000000000000, 4, [145, 147, 149, 151, 153, 155, 157, 159, 209, 147, 209, 149, 151, 209, 153, 155, 157, 159, 209, 177, 179, 181, 183, 185, 187, 189, 191, 211, 211, 213, 213, 215, 217, 217, 219, 221, 223, 241, 145, 147, 149, 151, 153, 155, 157, 159, 177, 179, 181, 183, 185, 187, 189, 191, 209, 211, 213, 215, 217, 219, 221, 223, 241, 243, 245, 247, 249, 251, 253, 255]⟩, ⟨0xf000f000f000f000f000f000f000f00000000000000000000000000000000, 5, [162, 161, 131, 176, 161, 145, 178, 147, 194, 193, 131, 210, 209, 147, 226, 225, 240, 225, 209, 242, 163, 163, 163, 177, 177, 177, 179, 179, 195, 195, 195, 211, 211, 211, 227, 227, 241, 241, 241, 243, 128, 129, 130, 131, 144, 145, 146, 147, 160, 161, 162, 163, 176, 177, 178, 179, 192, 193, 194, 195, 208, 209, 210, 211, 224, 225, 226, 227, 240, 241, 242, 243]⟩, ⟨0xffff0000ffff0000000000000000000000000000000000000000000000000000, 7, [210, 209, 212, 209, 214, 216, 209, 218, 220, 220, 218, 214, 240, 209, 242, 244, 246, 248, 250, 252, 252, 250, 246, 211, 211, 213, 213, 215, 217, 217, 219, 221, 222, 222, 222, 241, 241, 243, 245, 247, 249, 251, 253, 254, 254, 254, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]⟩, ⟨0xffffffff000000000000000000000000000000000000000000000000, 7, [194, 193, 198, 197, 202, 201, 204, 202, 198, 205, 210, 209, 212, 209, 197, 214, 216, 209, 201, 218, 220, 205, 220, 218, 214, 195, 195, 199, 199, 203, 203, 206, 206, 206, 207, 211, 211, 213, 213, 213, 215, 217, 217, 217, 219, 221, 221, 222, 222, 222, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223]⟩]

def m_r_0_d : ℕ × List ℕ × ℕ := (3, [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa75f9fdf1ffd3efbe3059fd614b82ca88, 0xccccccccccccccccccccccccccccccccbebf7f8eec2dfdfd2ebf4b8cec0db5fc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f08e77d70f717f5ad78e77d50770774ad7, 0xff00ff00ff00ff00ff00ff00ff00ff00ab5723ce0cbe3b43a951238e0cbe3b43, 0xffff0000ffff0000ffff0000ffff0000676383f597d682bb672383f595d482bb, 0xffffffff00000000ffffffff00000000c3777cb18eef3fffc3663490866b3d37, 0xffffffffffffffff0000000000000000ffe8b34e7710d524d7e0324a37105524], 0x8282848584848383)
set_option maxHeartbeats 0 in
theorem m_r_0_l : (rootKids (cfgOf Lmain csMain) 9 (bud0 csMain 9) Lmain.ins).getD 0 ((0, [], 0) : ℕ × List ℕ × ℕ) = m_r_0_d := by decide +kernel

def m_r_0_0_d : ℕ × List ℕ × ℕ := (1, [0x8888888888888888888888888888888834b97d80ec01edbc2019490048008088, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa75f9fdf1ffd3efbe3059fd614b82ca88, 0xccccccccccccccccccccccccccccccccbebf7f8eec2dfdfd2ebf4b8cec0db5fc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f08e77d70f717f5ad78e77d50770774ad7, 0xff00ff00ff00ff00ff00ff00ff00ff00ab5723ce0cbe3b43a951238e0cbe3b43, 0xffff0000ffff0000ffff0000ffff0000676383f597d682bb672383f595d482bb, 0xffffffff00000000ffffffff00000000c3777cb18eef3fffc3663490866b3d37, 0xffffffffffffffff0000000000000000ffe8b34e7710d524d7e0324a37105524], 0x8282848483838383)
set_option maxHeartbeats 0 in
theorem m_r_0_0_l : (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2).getD 0 ((0, [], 0) : ℕ × List ℕ × ℕ) = m_r_0_0_d := by decide +kernel

set_option maxHeartbeats 0 in
theorem m_r_0_0_c0 : (chunk (kids (cfgOf Lmain csMain) m_r_0_0_d.1 m_r_0_0_d.2.1 m_r_0_0_d.2.2) 0 28).any (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem m_r_0_0_c28 : (chunk (kids (cfgOf Lmain csMain) m_r_0_0_d.1 m_r_0_0_d.2.1 m_r_0_0_d.2.2) 28 3).any (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) = false := by decide +kernel
set_option maxHeartbeats 0 in
theorem m_r_0_0 : optimized (cfgOf Lmain csMain) 8 m_r_0_0_d.1 m_r_0_0_d.2.1 m_r_0_0_d.2.2 = false :=
  optimized_false_of_kids (k := 7) (by decide +kernel) (any_false_drop0
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_0_d.1 m_r_0_0_d.2.1 m_r_0_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) 0 28 m_r_0_0_c0
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_0_d.1 m_r_0_0_d.2.1 m_r_0_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) 28 3 m_r_0_0_c28
    (any_false_end (kids (cfgOf Lmain csMain) m_r_0_0_d.1 m_r_0_0_d.2.1 m_r_0_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) 31 (by decide +kernel)))))

set_option maxHeartbeats 0 in
theorem m_r_0_c1 : (chunk (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) 1 2).any (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem m_r_0_c3 : (chunk (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) 3 6).any (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem m_r_0_c9 : (chunk (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) 9 3).any (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) = false := by decide +kernel

def m_r_0_12_d : ℕ × List ℕ × ℕ := (2, [0xaaaa0000aaaa0000aaaa0000aaaa0000656181f197d282ba2001816101808288, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa75f9fdf1ffd3efbe3059fd614b82ca88, 0xccccccccccccccccccccccccccccccccbebf7f8eec2dfdfd2ebf4b8cec0db5fc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f08e77d70f717f5ad78e77d50770774ad7, 0xff00ff00ff00ff00ff00ff00ff00ff00ab5723ce0cbe3b43a951238e0cbe3b43, 0xffffffff00000000ffffffff00000000c3777cb18eef3fffc3663490866b3d37, 0xffffffffffffffff0000000000000000ffe8b34e7710d524d7e0324a37105524], 0x8281848483838383)
set_option maxHeartbeats 0 in
theorem m_r_0_12_l : (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2).getD 12 ((0, [], 0) : ℕ × List ℕ × ℕ) = m_r_0_12_d := by decide +kernel

set_option maxHeartbeats 0 in
theorem m_r_0_12_c0 : (chunk (kids (cfgOf Lmain csMain) m_r_0_12_d.1 m_r_0_12_d.2.1 m_r_0_12_d.2.2) 0 8).any (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem m_r_0_12_c8 : (chunk (kids (cfgOf Lmain csMain) m_r_0_12_d.1 m_r_0_12_d.2.1 m_r_0_12_d.2.2) 8 17).any (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) = false := by decide +kernel
set_option maxHeartbeats 0 in
theorem m_r_0_12 : optimized (cfgOf Lmain csMain) 8 m_r_0_12_d.1 m_r_0_12_d.2.1 m_r_0_12_d.2.2 = false :=
  optimized_false_of_kids (k := 7) (by decide +kernel) (any_false_drop0
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_12_d.1 m_r_0_12_d.2.1 m_r_0_12_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) 0 8 m_r_0_12_c0
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_12_d.1 m_r_0_12_d.2.1 m_r_0_12_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) 8 17 m_r_0_12_c8
    (any_false_end (kids (cfgOf Lmain csMain) m_r_0_12_d.1 m_r_0_12_d.2.1 m_r_0_12_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) 25 (by decide +kernel)))))

set_option maxHeartbeats 0 in
theorem m_r_0_c13 : (chunk (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) 13 5).any (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem m_r_0_c18 : (chunk (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) 18 3).any (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) = false := by decide +kernel

def m_r_0_21_d : ℕ × List ℕ × ℕ := (2, [0x333300003333000033330000333300004140807113d202024100807111d00203, 0xccccccccccccccccccccccccccccccccbebf7f8eec2dfdfd2ebf4b8cec0db5fc, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa75f9fdf1ffd3efbe3059fd614b82ca88, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f08e77d70f717f5ad78e77d50770774ad7, 0xff00ff00ff00ff00ff00ff00ff00ff00ab5723ce0cbe3b43a951238e0cbe3b43, 0xffffffff00000000ffffffff00000000c3777cb18eef3fffc3663490866b3d37, 0xffffffffffffffff0000000000000000ffe8b34e7710d524d7e0324a37105524], 0x8281848484848383)
set_option maxHeartbeats 0 in
theorem m_r_0_21_l : (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2).getD 21 ((0, [], 0) : ℕ × List ℕ × ℕ) = m_r_0_21_d := by decide +kernel

set_option maxHeartbeats 0 in
theorem m_r_0_21_c0 : (chunk (kids (cfgOf Lmain csMain) m_r_0_21_d.1 m_r_0_21_d.2.1 m_r_0_21_d.2.2) 0 26).any (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem m_r_0_21_c26 : (chunk (kids (cfgOf Lmain csMain) m_r_0_21_d.1 m_r_0_21_d.2.1 m_r_0_21_d.2.2) 26 16).any (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) = false := by decide +kernel
set_option maxHeartbeats 0 in
theorem m_r_0_21 : optimized (cfgOf Lmain csMain) 8 m_r_0_21_d.1 m_r_0_21_d.2.1 m_r_0_21_d.2.2 = false :=
  optimized_false_of_kids (k := 7) (by decide +kernel) (any_false_drop0
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_21_d.1 m_r_0_21_d.2.1 m_r_0_21_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) 0 26 m_r_0_21_c0
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_21_d.1 m_r_0_21_d.2.1 m_r_0_21_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) 26 16 m_r_0_21_c26
    (any_false_end (kids (cfgOf Lmain csMain) m_r_0_21_d.1 m_r_0_21_d.2.1 m_r_0_21_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 7 x.1 x.2.1 x.2.2) 42 (by decide +kernel)))))

set_option maxHeartbeats 0 in
theorem m_r_0_c22 : (chunk (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) 22 4).any (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) = false := by decide +kernel
set_option maxHeartbeats 0 in
theorem m_r_0 : optimized (cfgOf Lmain csMain) 9 m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2 = false :=
  optimized_false_of_kids (k := 8) (by decide +kernel) (any_false_drop0
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 0 1 (chunk_link (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 0 ((0, [], 0) : ℕ × List ℕ × ℕ) m_r_0_0_d m_r_0_0_l m_r_0_0)
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 1 2 m_r_0_c1
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 3 6 m_r_0_c3
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 9 3 m_r_0_c9
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 12 1 (chunk_link (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 12 ((0, [], 0) : ℕ × List ℕ × ℕ) m_r_0_12_d m_r_0_12_l m_r_0_12)
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 13 5 m_r_0_c13
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 18 3 m_r_0_c18
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 21 1 (chunk_link (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 21 ((0, [], 0) : ℕ × List ℕ × ℕ) m_r_0_21_d m_r_0_21_l m_r_0_21)
    (any_false_step (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 22 4 m_r_0_c22
    (any_false_end (kids (cfgOf Lmain csMain) m_r_0_d.1 m_r_0_d.2.1 m_r_0_d.2.2) (fun x => optimized (cfgOf Lmain csMain) 8 x.1 x.2.1 x.2.2) 26 (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
theorem m_r : (rootKids (cfgOf Lmain csMain) 9 (bud0 csMain 9) Lmain.ins).any (fun x => optimized (cfgOf Lmain csMain) 9 x.1 x.2.1 x.2.2) = false :=
  any_false_drop0
    (any_false_step (rootKids (cfgOf Lmain csMain) 9 (bud0 csMain 9) Lmain.ins) (fun x => optimized (cfgOf Lmain csMain) 9 x.1 x.2.1 x.2.2) 0 1 (chunk_link (rootKids (cfgOf Lmain csMain) 9 (bud0 csMain 9) Lmain.ins) (fun x => optimized (cfgOf Lmain csMain) 9 x.1 x.2.1 x.2.2) 0 ((0, [], 0) : ℕ × List ℕ × ℕ) m_r_0_d m_r_0_l m_r_0)
    (any_false_end (rootKids (cfgOf Lmain csMain) 9 (bud0 csMain 9) Lmain.ins) (fun x => optimized (cfgOf Lmain csMain) 9 x.1 x.2.1 x.2.2) 1 (by decide +kernel)))
theorem sMain : search (cfgOf Lmain csMain) 9 (bud0 csMain 9) Lmain.ins = false :=
  (search_eq_kids (cfgOf Lmain csMain) 9 (bud0 csMain 9) Lmain.ins).trans m_r
theorem lbMain : LB Lmain 10 :=
  lb_of_chk Lmain csMain [L0, L1, L2, L3, L4, L5, L6, L7] 9 (by decide +kernel) (.cons lb0 (.cons lb1 (.cons lb2 (.cons lb3 (.cons lb4 (.cons lb5 (.cons lb6 (.cons lb7 .nil)))))))) sMain

theorem manyBinary (f : (Fin 7 → Bool) → Bool)
    (hs : ∀ j : Fin Lmain.N, f (fun i => (Lmain.ins.getD i.val 0).testBit j.val) = Lmain.G.testBit j.val)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x) :
    10 ≤ binaryCost gs := by
  apply lbMain
  apply circuit_rs (N := Lmain.N) (by decide +kernel) Lmain.ins (by decide +kernel) gs o hg
  intro k hk
  have same : List.ofFn (fun i : Fin 7 => (Lmain.ins.getD i.val 0).testBit k) = Lmain.ins.map (fun w => w.testBit k) := by
    apply List.ext_getElem (by simp [Lmain])
    intro i hi hj
    have hlt : i < Lmain.ins.length := by simpa using hj
    simp only [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]
  change Circuit.eval ⟨gs, o⟩ (Lmain.ins.map fun w => w.testBit k) = Lmain.G.testBit k
  rw [← same, he]
  exact hs ⟨k, hk⟩

def witness : Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩], 16⟩

theorem witFan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem upper (f : (Fin 7 → Bool) → Bool)
    (he : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = f x) :
    PEqualNP.MetaComplexity.HasCircuitSize 7 f 10 :=
  ⟨witness, witFan, by decide, he⟩

theorem lower (f : (Fin 7 → Bool) → Bool)
    (hs : ∀ j : Fin Lmain.N, f (fun i => (Lmain.ins.getD i.val 0).testBit j.val) = Lmain.G.testBit j.val)
    (s : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 f s) : 10 ≤ s := by
  obtain ⟨⟨gs, o⟩, fit, size, eval⟩ := h
  change gs.length ≤ s at size
  have legalG : ∀ g ∈ gs, legal g := by
    intro g hg
    simpa only [legal, Set.mem_insert_iff, Set.mem_singleton_iff] using fit g hg
  have short : binaryCost gs ≤ gs.length := List.length_filter_le _ _
  have enough := manyBinary f hs gs o legalG eval
  omega

end PEqualNP.Outside.L_meta_115226

theorem PEqualNP.Outside.L_meta_115226 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926108809195606065229058627650715648 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926108809195606065229058627650715648 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  have h := PEqualNP.Outside.L_meta_115226.V7Cut.upper_of_words (n := 7) PEqualNP.Outside.L_meta_115226.witness PEqualNP.Outside.L_meta_115226.witFan (311926108809195606065229058627650715648 : ℕ) PEqualNP.Outside.L_meta_115226.Lmain
    (by decide +kernel) (by decide +kernel)
  refine ⟨PEqualNP.Outside.L_meta_115226.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_115226.witness]
  · have hl : 10 ≤ s := PEqualNP.Outside.L_meta_115226.lower (fun x : Fin 7 → Bool => (311926108809195606065229058627650715648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) h.2 s hs
    have hw : PEqualNP.Outside.L_meta_115226.witness.size = 10 := by decide
    omega
  · exact h.1
