import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace PEqualNP.Outside.L_pcx_619_aux

def offset (r : ℕ) (u : List (Fin r × Bool)) (t : ℕ) (a : Fin r) : ℤ :=
  ((u.take t).map (fun e => if e.1 = a then (if e.2 then (1 : ℤ) else -1) else 0)).sum

lemma offset_zero (r : ℕ) (u : List (Fin r × Bool)) (a : Fin r) :
    offset r u 0 a = 0 := by
  simp [offset]

lemma offset_succ (r : ℕ) (u : List (Fin r × Bool)) (t : ℕ) (ht : t < u.length) (a : Fin r) :
    offset r u (t + 1) a =
      offset r u t a + (if (u[t]'ht).1 = a then (if (u[t]'ht).2 then (1 : ℤ) else -1) else 0) := by
  unfold offset
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append]
  simp

lemma offset_cons_succ (r : ℕ) (e : Fin r × Bool) (u : List (Fin r × Bool)) (t : ℕ) (a : Fin r) :
    offset r (e :: u) (t + 1) a =
      (if e.1 = a then (if e.2 then (1 : ℤ) else -1) else 0) + offset r u t a := by
  simp [offset]

lemma offset_append_left (r : ℕ) (u1 u2 : List (Fin r × Bool)) (t : ℕ) (ht : t ≤ u1.length) (a : Fin r) :
    offset r (u1 ++ u2) t a = offset r u1 t a := by
  unfold offset
  rw [List.take_append_of_le_length ht]

lemma offset_append_right (r : ℕ) (u1 u2 : List (Fin r × Bool)) (t : ℕ) (ht : u1.length ≤ t) (a : Fin r) :
    offset r (u1 ++ u2) t a = offset r u1 u1.length a + offset r u2 (t - u1.length) a := by
  unfold offset
  rw [List.take_append, List.map_append, List.sum_append]
  have h1 : u1.take t = u1.take u1.length := by
    rw [List.take_of_length_le ht, List.take_length]
  rw [h1]

lemma offset_take_self (r : ℕ) (u : List (Fin r × Bool)) (t : ℕ) (ht : t ≤ u.length) (a : Fin r) :
    offset r (u.take t) (u.take t).length a = offset r u t a := by
  unfold offset
  rw [List.take_length]

lemma walk_height_bound {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n → ℤ}
    (hf : ∀ u v, G.Adj u v → |f u - f v| = 1) {u v : Fin n} (p : G.Walk u v) :
    |f u - f v| ≤ (p.length : ℤ) ∧ (f u - f v - (p.length : ℤ)) % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons a b c hadj p ih =>
    have hab := hf a b hadj
    rcases ih with ⟨h1, h2⟩
    have hlen : ((SimpleGraph.Walk.cons hadj p).length : ℤ) = (p.length : ℤ) + 1 := by simp
    rw [hlen]
    have hcases : f a - f b = 1 ∨ f a - f b = -1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hab with h | h
      · exact Or.inl h
      · exact Or.inr h
    constructor
    · have htri : |f a - f c| ≤ |f a - f b| + |f b - f c| := by
        have : f a - f c = (f a - f b) + (f b - f c) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
    · rcases hcases with h | h <;> omega

lemma dist_height_bound {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {f : Fin n → ℤ} (hf : ∀ u v, G.Adj u v → |f u - f v| = 1) (u v : Fin n) :
    |f u - f v| ≤ (G.dist u v : ℤ) ∧ (f u - f v - (G.dist u v : ℤ)) % 2 = 0 := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  have h := walk_height_bound hf p
  rw [hp] at h
  exact h

lemma dist_self_zero {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : G.dist u u = 0 :=
  Nat.eq_zero_of_le_zero (SimpleGraph.dist_le SimpleGraph.Walk.nil)

lemma dist_symm_eq {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (u v : Fin n) :
    G.dist u v = G.dist v u := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (hconn v u).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le p.reverse
    rw [SimpleGraph.Walk.length_reverse, hp] at hle
    exact hle
  · obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le p.reverse
    rw [SimpleGraph.Walk.length_reverse, hp] at hle
    exact hle

lemma dist_tri_le {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (u v w : Fin n) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hconn v w).exists_walk_length_eq_dist
  have hle := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at hle
  exact hle

lemma dist_adj_diff {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (x u v : Fin n) (hadj : G.Adj u v) :
    |(G.dist x u : ℤ) - (G.dist x v : ℤ)| ≤ 1 := by
  have h1 : G.dist x v ≤ G.dist x u + 1 := by
    have hle := dist_tri_le hconn x u v
    have huv : G.dist u v ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    omega
  have h2 : G.dist x u ≤ G.dist x v + 1 := by
    have hle := dist_tri_le hconn x v u
    have hvu : G.dist v u ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
    omega
  rw [abs_le]; omega

lemma lift_adj_one {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ}
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (u : List (Fin n × Bool))
    (hmod : ∀ t ≤ u.length, ∀ v z, G.Adj v z →
      (H v + 2 * offset n u t v) % 3 ≠ (H z + 2 * offset n u t z) % 3) :
    ∀ t ≤ u.length, ∀ v z, G.Adj v z →
      |(H v + 2 * offset n u t v) - (H z + 2 * offset n u t z)| = 1 := by
  intro t
  induction t with
  | zero =>
    intro _ v z hadj
    simp only [offset_zero, mul_zero, add_zero]
    exact hH v z hadj
  | succ t ih =>
    intro ht v z hadj
    have hprev := ih (Nat.le_of_succ_le ht) v z hadj
    have hlt : t < u.length := Nat.lt_of_succ_le ht
    have hv := offset_succ n u t hlt v
    have hz := offset_succ n u t hlt z
    have hne := hmod (t + 1) ht v z hadj
    have hvz : v ≠ z := hadj.ne
    rw [hv, hz] at hne ⊢
    set dv := H v + 2 * offset n u t v
    set dz := H z + 2 * offset n u t z
    have hp1 : dv - dz = 1 ∨ dv - dz = -1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hprev with h | h
      · exact Or.inl h
      · exact Or.inr h
    by_cases hev : (u[t]'hlt).1 = v
    · simp only [hev, hvz, ↓reduceIte, add_zero] at hne ⊢
      by_cases hb2 : (u[t]'hlt).2 = true <;> simp only [hb2, ↓reduceIte] at hne ⊢ <;>
        rcases hp1 with h | h <;> (try rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]) <;> omega
    · by_cases hez : (u[t]'hlt).1 = z
      · simp only [hez, hvz.symm, ↓reduceIte, add_zero] at hne ⊢
        by_cases hb2 : (u[t]'hlt).2 = true <;> simp only [hb2, ↓reduceIte] at hne ⊢ <;>
          rcases hp1 with h | h <;> (try rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]) <;> omega
      · simp only [hev, hez, ↓reduceIte, add_zero]
        exact hprev

lemma find_port_eq {n k : ℕ} {port : Fin (k + 1) → Fin n} (hinj : Function.Injective port)
    (v : Fin n) (i : Fin (k + 1)) :
    ((List.finRange (k + 1)).find? (fun j => port j == v)) = some i ↔ port i = v := by
  constructor
  · intro h
    have hp := List.find?_some h
    simpa using hp
  · intro h
    have hmem : i ∈ List.finRange (k + 1) := List.mem_finRange i
    have hpred : (fun j => port j == v) i = true := by simp [h]
    have hne : ((List.finRange (k + 1)).find? (fun j => port j == v)).isSome := by
      rw [List.find?_isSome]
      exact ⟨i, hmem, hpred⟩
    rcases Option.isSome_iff_exists.mp hne with ⟨j, hj⟩
    have hpj : port j = v := by simpa using List.find?_some hj
    have hji : j = i := hinj (hpj.trans h.symm)
    rw [hj, hji]

lemma find_port_none {n k : ℕ} {port : Fin (k + 1) → Fin n} (v : Fin n) :
    ((List.finRange (k + 1)).find? (fun j => port j == v)) = none ↔ ∀ i, port i ≠ v := by
  rw [List.find?_eq_none]
  constructor
  · intro h i hi
    have := h i (List.mem_finRange i)
    simp [hi] at this
  · intro h i _
    simp [h i]

def projPort {n k : ℕ} (port : Fin (k + 1) → Fin n) (e : Fin n × Bool) :
    Option (Fin (k + 1) × Bool) :=
  ((List.finRange (k + 1)).find? (fun i => port i == e.1)).map (fun i => (i, e.2))

lemma offset_filterMap_port {n k : ℕ} {port : Fin (k + 1) → Fin n} (hinj : Function.Injective port)
    (v : List (Fin n × Bool)) (i : Fin (k + 1)) :
    offset (k + 1) (v.filterMap (projPort port)) (v.filterMap (projPort port)).length i =
      offset n v v.length (port i) := by
  induction v with
  | nil => simp [offset]
  | cons e tl ih =>
    simp only [List.filterMap_cons, projPort]
    cases hf : (List.finRange (k + 1)).find? (fun j => port j == e.1) with
    | none =>
      simp only [Option.map_none]
      have hne : ∀ j, port j ≠ e.1 := (find_port_none e.1).mp hf
      have hne_i : e.1 ≠ port i := Ne.symm (hne i)
      rw [List.length_cons, offset_cons_succ]
      simp only [hne_i, ↓reduceIte, zero_add]
      exact ih
    | some j =>
      simp only [Option.map_some, List.length_cons]
      have hpj : port j = e.1 := (find_port_eq hinj e.1 j).mp hf
      rw [offset_cons_succ, offset_cons_succ]
      have hiff : j = i ↔ e.1 = port i := by
        constructor
        · intro h; rw [← hpj, h]
        · intro h; exact hinj (hpj.trans h)
      by_cases hji : j = i
      · have he : e.1 = port i := hiff.mp hji
        simp only [hji, he, ↓reduceIte]
        rw [ih]
      · have he : e.1 ≠ port i := fun h => hji (hiff.mpr h)
        simp only [hji, he, ↓reduceIte, zero_add]
        exact ih

lemma exists_prefix_pos {α β : Type} (f : α → Option β) (u : List α) :
    ∃ pos : ℕ → ℕ,
      pos 0 = 0 ∧
      (∀ j < (u.filterMap f).length, pos j ≤ pos (j + 1)) ∧
      pos (u.filterMap f).length ≤ u.length ∧
      ∀ j ≤ (u.filterMap f).length, (u.take (pos j)).filterMap f = (u.filterMap f).take j := by
  induction u with
  | nil =>
    refine ⟨fun _ => 0, rfl, ?_, le_rfl, ?_⟩
    · intro j hj; simp at hj
    · intro j _; simp
  | cons e tl ih =>
    rcases ih with ⟨pos', h0, hmono, hlen, htake⟩
    cases hf : f e with
    | none =>
      have hfm : (e :: tl).filterMap f = tl.filterMap f := by simp [List.filterMap_cons, hf]
      rw [hfm]
      refine ⟨fun j => if j = 0 then 0 else pos' j + 1, by simp, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte, Nat.add_eq_zero, one_ne_zero, and_false]
          have := hmono j hj; omega
      · by_cases hl0 : (tl.filterMap f).length = 0
        · simp [hl0]
        · simp only [hl0, ↓reduceIte, List.length_cons]; omega
      · intro j hj
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte, List.take_succ_cons, List.filterMap_cons, hf]
          exact htake j hj
    | some x =>
      have hfm : (e :: tl).filterMap f = x :: tl.filterMap f := by simp [List.filterMap_cons, hf]
      rw [hfm]
      refine ⟨fun j => match j with | 0 => 0 | j + 1 => pos' j + 1, rfl, ?_, ?_, ?_⟩
      · intro j hj
        simp only [List.length_cons] at hj
        cases j with
        | zero => simp
        | succ j' =>
          simp only
          have := hmono j' (Nat.lt_of_succ_lt_succ hj); omega
      · simp only [List.length_cons]; omega
      · intro j hj
        cases j with
        | zero => simp
        | succ j' =>
          simp only [List.length_cons] at hj
          simp only [List.take_succ_cons, List.filterMap_cons, hf]
          rw [htake j' (Nat.le_of_succ_le_succ hj)]

lemma clamp_step_ineq (L U y a : ℤ) (haL : L ≤ a) (haU : a ≤ U) :
    (min U (max L y) - y).natAbs + (a - min U (max L y)).natAbs = (a - y).natAbs := by
  omega

lemma clamp_variation_le (m : ℕ) (L U a : ℕ → ℤ) (hLU : ∀ j, 1 ≤ j → j ≤ m → L j ≤ a j ∧ a j ≤ U j) :
    let y := fun t => (List.range t).foldl (fun acc j => min (U (j + 1)) (max (L (j + 1)) acc)) (a 0)
    ((List.range m).map (fun t => (y (t + 1) - y t).natAbs)).sum + (a m - y m).natAbs ≤
      ((List.range m).map (fun t => (a (t + 1) - a t).natAbs)).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro y
    have hih : ((List.range m).map (fun t => (y (t + 1) - y t).natAbs)).sum + (a m - y m).natAbs ≤
        ((List.range m).map (fun t => (a (t + 1) - a t).natAbs)).sum :=
      ih (fun j h1 h2 => hLU j h1 (Nat.le_succ_of_le h2))
    have hy_step : y (m + 1) = min (U (m + 1)) (max (L (m + 1)) (y m)) := by
      simp [y, List.range_succ, List.foldl_append]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hcl := clamp_step_ineq (L (m + 1)) (U (m + 1)) (y m) (a (m + 1))
      (hLU (m + 1) (Nat.succ_pos m) le_rfl).1 (hLU (m + 1) (Nat.succ_pos m) le_rfl).2
    rw [← hy_step] at hcl
    have htri : (a (m + 1) - y m).natAbs ≤ (a m - y m).natAbs + (a (m + 1) - a m).natAbs := by
      omega
    omega

lemma natAbs_offset_diff_le (n : ℕ) (u : List (Fin n × Bool)) (p q : ℕ)
    (hpq : p ≤ q) (hq : q ≤ u.length) (v : Fin n) :
    (2 * offset n u q v - 2 * offset n u p v).natAbs ≤
      2 * (((List.range q).drop p).countP (fun t => decide (∃ ht : t < u.length, (u[t]'ht).1 = v))) := by
  induction q with
  | zero =>
    have hp0 : p = 0 := Nat.eq_zero_of_le_zero hpq
    subst hp0; simp
  | succ q ih =>
    by_cases hp : p = q + 1
    · subst hp; simp
    · have hpq' : p ≤ q := by omega
      have hq' : q < u.length := Nat.lt_of_succ_le hq
      have hih := ih hpq' (Nat.le_of_lt hq')
      have hdrop : (List.range (q + 1)).drop p = (List.range q).drop p ++ [q] := by
        rw [List.range_succ, List.drop_append_of_le_length (by rw [List.length_range]; exact hpq')]
      rw [hdrop, List.countP_append]
      simp only [List.countP_cons, List.countP_nil, zero_add]
      rw [offset_succ n u q hq' v]
      by_cases he : (u[q]'hq').1 = v
      · have hd : decide (∃ ht : q < u.length, (u[q]'ht).1 = v) = true := decide_eq_true ⟨hq', he⟩
        rw [hd]
        simp only [he, ↓reduceIte]
        cases (u[q]'hq').2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · have hd : decide (∃ ht : q < u.length, (u[q]'ht).1 = v) = false :=
          decide_eq_false (by rintro ⟨_, h⟩; exact he h)
        rw [hd]
        simp only [he, ↓reduceIte, add_zero]
        omega

lemma sum_finRange_countP_eq (n : ℕ) (u : List (Fin n × Bool)) (p q : ℕ)
    (hpq : p ≤ q) (hq : q ≤ u.length) :
    ((List.finRange n).map (fun v =>
      ((List.range q).drop p).countP (fun t => decide (∃ ht : t < u.length, (u[t]'ht).1 = v)))).sum =
      q - p := by
  have hswap : ∀ (L : List ℕ), (∀ t ∈ L, t < u.length) →
      ((List.finRange n).map (fun v =>
        L.countP (fun t => decide (∃ ht : t < u.length, (u[t]'ht).1 = v)))).sum = L.length := by
    intro L
    induction L with
    | nil =>
      intro _
      simp
    | cons t tl ih =>
      intro hlt
      have ht : t < u.length := hlt t (List.mem_cons_self ..)
      have hih := ih (fun x hx => hlt x (List.mem_cons_of_mem t hx))
      have hsplit : ((List.finRange n).map (fun v =>
          (t :: tl).countP (fun x => decide (∃ hx : x < u.length, (u[x]'hx).1 = v)))).sum =
        ((List.finRange n).map (fun v =>
          (if (u[t]'ht).1 = v then 1 else 0) +
          tl.countP (fun x => decide (∃ hx : x < u.length, (u[x]'hx).1 = v)))).sum := by
        congr 1
        apply List.map_congr_left
        intro v _
        rw [List.countP_cons]
        by_cases he : (u[t]'ht).1 = v
        · have hd : decide (∃ hx : t < u.length, (u[t]'hx).1 = v) = true := decide_eq_true ⟨ht, he⟩
          rw [hd]; simp [he, Nat.add_comm]
        · have hd : decide (∃ hx : t < u.length, (u[t]'hx).1 = v) = false :=
            decide_eq_false (by rintro ⟨_, h⟩; exact he h)
          rw [hd]; simp [he]
      rw [hsplit]
      have hadd : ∀ (A : List (Fin n)) (f g : Fin n → ℕ),
          (A.map (fun v => f v + g v)).sum = (A.map f).sum + (A.map g).sum := by
        intro A f g; induction A with
        | nil => simp
        | cons x xs ihA => simp [ihA]; omega
      rw [hadd, hih, List.length_cons]
      have hone : ((List.finRange n).map (fun v => if (u[t]'ht).1 = v then (1 : ℕ) else 0)).sum = 1 := by
        have h1 : ((List.finRange n).map (fun v => if (u[t]'ht).1 = v then (1 : ℕ) else 0)).sum =
            ∑ v : Fin n, (if (u[t]'ht).1 = v then (1 : ℕ) else 0) := by
          rw [← List.sum_toFinset _ (List.nodup_finRange n)]
          simp [List.toFinset_finRange]
        rw [h1]
        simp
      rw [hone]; omega
  have hmem : ∀ t ∈ (List.range q).drop p, t < u.length := by
    intro t ht
    have ht' := List.mem_of_mem_drop ht
    rw [List.mem_range] at ht'
    omega
  rw [hswap _ hmem, List.length_drop, List.length_range]

lemma sum_range_pos_diff (m : ℕ) (pos : ℕ → ℕ) (h0 : pos 0 = 0)
    (hmono : ∀ j < m, pos j ≤ pos (j + 1)) :
    ((List.range m).map (fun j => pos (j + 1) - pos j)).sum = pos m := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hih := ih (fun j hj => hmono j (Nat.lt_succ_of_lt hj))
    have hm := hmono m (Nat.lt_succ_self m)
    omega

lemma sum_map_le_sum_map {α : Type} (L : List α) (f g : α → ℕ) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

lemma sum_comm_list {α β : Type} (A : List α) (B : List β) (f : α → β → ℕ) :
    (A.map (fun a => (B.map (fun b => f a b)).sum)).sum =
      (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction B with
    | nil => rfl
    | cons b bs ihB => simp only [List.map_cons, List.sum_cons, ← ihB, add_zero]
  | cons a as ihA =>
    simp only [List.map_cons, List.sum_cons, ihA]
    have hadd : ∀ (L : List β) (g1 g2 : β → ℕ),
        (L.map (fun b => g1 b + g2 b)).sum = (L.map g1).sum + (L.map g2).sum := by
      intro L g1 g2; induction L with
      | nil => simp
      | cons y ys ihL => simp [ihL]; omega
    rw [hadd]

lemma sum_mul_two {α : Type} (L : List α) (f : α → ℕ) :
    (L.map (fun x => 2 * f x)).sum = 2 * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

lemma step_up_exists {n : ℕ} {G : SimpleGraph (Fin n)} (h1 h2 : Fin n → ℤ)
    (hadj1 : ∀ u v, G.Adj u v → |h1 u - h1 v| = 1)
    (hadj2 : ∀ u v, G.Adj u v → |h2 u - h2 v| = 1)
    (hstep : ∀ v, h2 v = h1 v ∨ h2 v = h1 v + 2) :
    let S := Finset.univ.filter (fun v => h2 v = h1 v + 2)
    ∃ L : List (Fin n × Bool),
      L.length = S.card ∧
      (∀ e ∈ L, e.2 = true) ∧
      (L.map Prod.fst).Nodup ∧
      (∀ v, v ∈ L.map Prod.fst ↔ v ∈ S) ∧
      (∀ v, h1 v + 2 * offset n L L.length v = h2 v) ∧
      (∀ t ≤ L.length, ∀ u v, G.Adj u v →
        |(h1 u + 2 * offset n L t u) - (h1 v + 2 * offset n L t v)| = 1) := by
  intro S
  suffices hgen : ∀ (m : ℕ) (h1 : Fin n → ℤ),
      (∀ u v, G.Adj u v → |h1 u - h1 v| = 1) →
      (∀ v, h2 v = h1 v ∨ h2 v = h1 v + 2) →
      (Finset.univ.filter (fun v => h2 v = h1 v + 2)).card = m →
      ∃ L : List (Fin n × Bool),
        L.length = m ∧
        (∀ e ∈ L, e.2 = true) ∧
        (L.map Prod.fst).Nodup ∧
        (∀ v, v ∈ L.map Prod.fst ↔ h2 v = h1 v + 2) ∧
        (∀ v, h1 v + 2 * offset n L L.length v = h2 v) ∧
        (∀ t ≤ L.length, ∀ u v, G.Adj u v →
          |(h1 u + 2 * offset n L t u) - (h1 v + 2 * offset n L t v)| = 1) by
    obtain ⟨L, hlen, hdir, hnd, hmem, hend, hadj⟩ := hgen S.card h1 hadj1 hstep rfl
    refine ⟨L, hlen, hdir, hnd, ?_, hend, hadj⟩
    intro v; rw [hmem v]; simp [S]
  intro m
  induction m with
  | zero =>
    intro h1 hadj1 hstep hcard
    have hempty : Finset.univ.filter (fun v => h2 v = h1 v + 2) = ∅ := Finset.card_eq_zero.mp hcard
    have heq : ∀ v, h2 v = h1 v := by
      intro v
      rcases hstep v with h | h
      · exact h
      · exfalso
        have : v ∈ Finset.univ.filter (fun v => h2 v = h1 v + 2) := by simp [h]
        rw [hempty] at this; exact Finset.notMem_empty v this
    refine ⟨[], rfl, by simp, List.nodup_nil, ?_, ?_, ?_⟩
    · intro v; simp [heq v]
    · intro v; simp [offset_zero, heq v]
    · intro t ht u v huv
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0; simp [offset_zero]; exact hadj1 u v huv
  | succ m ih =>
    intro h1 hadj1 hstep hcard
    set T := Finset.univ.filter (fun v => h2 v = h1 v + 2)
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v0, hv0T, hv0min⟩ := Finset.exists_min_image T h1 hne
    have hv0 : h2 v0 = h1 v0 + 2 := (Finset.mem_filter.mp hv0T).2
    let h1' : Fin n → ℤ := fun v => if v = v0 then h1 v + 2 else h1 v
    have hadj1' : ∀ u v, G.Adj u v → |h1' u - h1' v| = 1 := by
      intro u v huv
      have h1uv := hadj1 u v huv
      have h2uv := hadj2 u v huv
      by_cases hu : u = v0
      · have hv : v ≠ v0 := by rw [← hu]; exact huv.ne.symm
        simp only [h1', hu, hv, ↓reduceIte]
        have hdiff : h1 v = h1 v0 + 1 := by
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hu ▸ h1uv) with h | h
          · exfalso
            rcases hstep v with hv2 | hv2
            · rw [hu, hv0, hv2] at h2uv
              rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2uv with h' | h' <;> omega
            · have hvT : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩
              have hle := hv0min v hvT
              omega
          · omega
        rw [hdiff]; norm_num
      · by_cases hv : v = v0
        · simp only [h1', hu, hv, ↓reduceIte]
          have hdiff : h1 u = h1 v0 + 1 := by
            rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hv ▸ h1uv) with h | h
            · omega
            · exfalso
              rcases hstep u with hu2 | hu2
              · rw [hv, hv0, hu2] at h2uv
                rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2uv with h' | h' <;> omega
              · have huT : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu2⟩
                have hle := hv0min u huT
                omega
          rw [hdiff]; norm_num
        · simp only [h1', hu, hv, ↓reduceIte]
          exact h1uv
    have hstep' : ∀ v, h2 v = h1' v ∨ h2 v = h1' v + 2 := by
      intro v
      by_cases hv : v = v0
      · subst hv; left; simp [h1', hv0]
      · simp only [h1', hv, ↓reduceIte]; exact hstep v
    have hT' : Finset.univ.filter (fun v => h2 v = h1' v + 2) = T.erase v0 := by
      ext v
      by_cases hv : v = v0
      · subst hv; simp [h1', hv0]
      · simp [h1', T, hv]
    have hcard' : (Finset.univ.filter (fun v => h2 v = h1' v + 2)).card = m := by
      rw [hT', Finset.card_erase_of_mem hv0T, hcard]; simp
    obtain ⟨L', hlen', hdir', hnd', hmem', hend', hadjL'⟩ := ih h1' hadj1' hstep' hcard'
    refine ⟨(v0, true) :: L', by simp [hlen'], ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | hmemL'
      · rfl
      · exact hdir' e hmemL'
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd'⟩
      intro hv0mem
      have := (hmem' v0).mp hv0mem
      simp [h1', hv0] at this
    · intro v
      rw [List.map_cons, List.mem_cons]
      by_cases hv : v = v0
      · subst hv; simp [hv0]
      · simp only [hv, false_or]
        rw [hmem' v]
        simp [h1', hv]
    · intro v
      rw [List.length_cons, offset_cons_succ]
      have hval : h1 v + 2 * (if v0 = v then (1 : ℤ) else 0) = h1' v := by
        by_cases hv : v = v0
        · subst hv; simp [h1']
        · have hv' : v0 ≠ v := Ne.symm hv
          simp [h1', hv, hv']
      have := hend' v
      simp only [↓reduceIte]
      linarith
    · intro t ht u v huv
      cases t with
      | zero =>
        simp only [offset_zero, mul_zero, add_zero]
        exact hadj1 u v huv
      | succ t' =>
        simp only [List.length_cons] at ht
        rw [offset_cons_succ, offset_cons_succ]
        have hu1 : h1 u + 2 * (if v0 = u then (1 : ℤ) else 0) = h1' u := by
          by_cases h : u = v0
          · subst h; simp [h1']
          · have h' : v0 ≠ u := Ne.symm h; simp [h1', h, h']
        have hv1 : h1 v + 2 * (if v0 = v then (1 : ℤ) else 0) = h1' v := by
          by_cases h : v = v0
          · subst h; simp [h1']
          · have h' : v0 ≠ v := Ne.symm h; simp [h1', h, h']
        have hstepL := hadjL' t' (Nat.le_of_succ_le_succ ht) u v huv
        have heq1 : h1 u + 2 * ((if v0 = u then (1 : ℤ) else 0) + offset n L' t' u) =
            h1' u + 2 * offset n L' t' u := by linarith
        have heq2 : h1 v + 2 * ((if v0 = v then (1 : ℤ) else 0) + offset n L' t' v) =
            h1' v + 2 * offset n L' t' v := by linarith
        simp only [↓reduceIte]
        rw [heq1, heq2]
        exact hstepL

lemma step_down_exists {n : ℕ} {G : SimpleGraph (Fin n)} (h1 h2 : Fin n → ℤ)
    (hadj1 : ∀ u v, G.Adj u v → |h1 u - h1 v| = 1)
    (hadj2 : ∀ u v, G.Adj u v → |h2 u - h2 v| = 1)
    (hstep : ∀ v, h2 v = h1 v ∨ h2 v = h1 v - 2) :
    let S := Finset.univ.filter (fun v => h2 v = h1 v - 2)
    ∃ L : List (Fin n × Bool),
      L.length = S.card ∧
      (∀ e ∈ L, e.2 = false) ∧
      (L.map Prod.fst).Nodup ∧
      (∀ v, v ∈ L.map Prod.fst ↔ v ∈ S) ∧
      (∀ v, h1 v + 2 * offset n L L.length v = h2 v) ∧
      (∀ t ≤ L.length, ∀ u v, G.Adj u v →
        |(h1 u + 2 * offset n L t u) - (h1 v + 2 * offset n L t v)| = 1) := by
  intro S
  have hadj1n : ∀ u v, G.Adj u v → |(-h1 u) - (-h1 v)| = 1 := by
    intro u v huv
    have : (-h1 u) - (-h1 v) = -(h1 u - h1 v) := by ring
    rw [this, abs_neg]; exact hadj1 u v huv
  have hadj2n : ∀ u v, G.Adj u v → |(-h2 u) - (-h2 v)| = 1 := by
    intro u v huv
    have : (-h2 u) - (-h2 v) = -(h2 u - h2 v) := by ring
    rw [this, abs_neg]; exact hadj2 u v huv
  have hstepn : ∀ v, (-h2 v) = (-h1 v) ∨ (-h2 v) = (-h1 v) + 2 := by
    intro v; rcases hstep v with h | h <;> [left; right] <;> omega
  obtain ⟨L0, hlen0, hdir0, hnd0, hmem0, hend0, hadj0⟩ :=
    step_up_exists (fun v => -h1 v) (fun v => -h2 v) hadj1n hadj2n hstepn
  let L := L0.map (fun e => (e.1, false))
  have hoff_neg : ∀ t v, offset n L t v = -offset n L0 t v := by
    intro t v
    have htake : L.take t = (L0.take t).map (fun e => (e.1, false)) := by
      simp [L, List.map_take]
    have hall : ∀ e ∈ L0.take t, e.2 = true := fun e he => hdir0 e (List.mem_of_mem_take he)
    unfold offset
    rw [htake, List.map_map]
    suffices hgen : ∀ (M : List (Fin n × Bool)), (∀ e ∈ M, e.2 = true) →
        (M.map ((fun e : Fin n × Bool => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0) ∘
          fun e => (e.1, false))).sum =
        -(M.map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum from
      hgen (L0.take t) hall
    intro M
    induction M with
    | nil => intro _; simp
    | cons e tl ih =>
      intro hM
      have he := hM e (List.mem_cons_self ..)
      have htl := ih (fun x hx => hM x (List.mem_cons_of_mem e hx))
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, htl]
      dsimp only [Function.comp_def]
      rw [he]
      by_cases hv : e.1 = v
      · simp [hv]; ring
      · simp [hv]
  have hSeq : Finset.univ.filter (fun v => -h2 v = -h1 v + 2) = S := by
    ext v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [L, hlen0, hSeq]
  · intro e he; obtain ⟨e0, _, rfl⟩ := List.mem_map.mp he; rfl
  · have hmap : L.map Prod.fst = L0.map Prod.fst := by simp [L, List.map_map, Function.comp_def]
    rw [hmap]; exact hnd0
  · intro v
    have hmap : L.map Prod.fst = L0.map Prod.fst := by simp [L, List.map_map, Function.comp_def]
    rw [hmap, hmem0 v, hSeq]
  · intro v
    have hLlen : L.length = L0.length := by simp [L]
    rw [hLlen, hoff_neg]
    have := hend0 v
    linarith
  · intro t ht u v huv
    have hLlen : L.length = L0.length := by simp [L]
    rw [hoff_neg, hoff_neg]
    have h0 := hadj0 t (hLlen ▸ ht) u v huv
    have hneg : (h1 u + 2 * -offset n L0 t u) - (h1 v + 2 * -offset n L0 t v) =
        -((-h1 u + 2 * offset n L0 t u) - (-h1 v + 2 * offset n L0 t v)) := by ring
    rw [hneg, abs_neg]; exact h0

lemma filterMap_unique_port {n k : ℕ} {port : Fin (k + 1) → Fin n} (hinj : Function.Injective port)
    (L : List (Fin n × Bool)) (i0 : Fin (k + 1)) (dir : Bool)
    (hdir : ∀ e ∈ L, e.2 = dir)
    (hnd : (L.map Prod.fst).Nodup)
    (hhas : port i0 ∈ L.map Prod.fst)
    (honly : ∀ i : Fin (k + 1), port i ∈ L.map Prod.fst → i = i0) :
    L.filterMap (projPort port) = [(i0, dir)] := by
  induction L with
  | nil => simp at hhas
  | cons e tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hedir : e.2 = dir := hdir e (List.mem_cons_self ..)
    have htldir : ∀ x ∈ tl, x.2 = dir := fun x hx => hdir x (List.mem_cons_of_mem e hx)
    simp only [List.filterMap_cons, projPort]
    by_cases he : e.1 = port i0
    · have hf : (List.finRange (k + 1)).find? (fun i => port i == e.1) = some i0 :=
        (find_port_eq hinj e.1 i0).mpr he.symm
      rw [hf, Option.map_some, hedir]
      have hnone : tl.filterMap (projPort port) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        simp only [projPort, Option.map_eq_none_iff]
        rw [find_port_none]
        intro j hj
        have hmem : port j ∈ (e :: tl).map Prod.fst := by
          rw [hj]; exact List.mem_map_of_mem (List.mem_cons_of_mem e hx)
        have hji0 : j = i0 := honly j hmem
        have hxin : port i0 ∈ tl.map Prod.fst := by
          rw [← hji0, hj]; exact List.mem_map_of_mem hx
        exact hnd.1 (he.symm ▸ hxin)
      rw [hnone]
    · have hf : (List.finRange (k + 1)).find? (fun i => port i == e.1) = none := by
        rw [find_port_none]
        intro j hj
        have hmem : port j ∈ (e :: tl).map Prod.fst := by
          rw [hj]; exact List.mem_map_of_mem (List.mem_cons_self ..)
        have hji0 : j = i0 := honly j hmem
        subst hji0
        exact he hj.symm
      rw [hf, Option.map_none]
      have hhas' : port i0 ∈ tl.map Prod.fst := by
        rw [List.map_cons, List.mem_cons] at hhas
        rcases hhas with h | h
        · exact absurd h.symm he
        · exact h
      have honly' : ∀ i, port i ∈ tl.map Prod.fst → i = i0 := fun i hi =>
        honly i (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hi)
      exact ih htldir hnd.2 hhas' honly'

lemma clamp_lipschitz (L1 U1 L2 U2 a1 a2 : ℤ)
    (hLU1 : L1 ≤ U1) (hLU2 : L2 ≤ U2)
    (hL : |L1 - L2| ≤ 1) (hU : |U1 - U2| ≤ 1) (ha : |a1 - a2| ≤ 1) :
    |min U1 (max L1 a1) - min U2 (max L2 a2)| ≤ 1 := by
  rw [abs_le] at hL hU ha ⊢
  omega

lemma clamp_monotone_shift (L1 U1 L2 U2 a : ℤ)
    (hL1 : L1 ≤ L2) (hL2 : L2 ≤ L1 + 2)
    (hU1 : U1 ≤ U2) (hU2 : U2 ≤ U1 + 2)
    (haL : L1 ≤ a) (haU : a ≤ U1) :
    a ≤ min U2 (max L2 a) ∧ min U2 (max L2 a) ≤ a + 2 := by
  omega

lemma clamp_monotone_shift_down (L1 U1 L2 U2 a : ℤ)
    (hL1 : L2 ≤ L1) (hL2 : L1 ≤ L2 + 2)
    (hU1 : U2 ≤ U1) (hU2 : U1 ≤ U2 + 2)
    (haL : L1 ≤ a) (haU : a ≤ U1) :
    a - 2 ≤ min U2 (max L2 a) ∧ min U2 (max L2 a) ≤ a := by
  omega

lemma sup'_le_add {α : Type} (s : Finset α) (hs : s.Nonempty) (f g : α → ℤ) (c : ℤ)
    (h : ∀ x ∈ s, f x ≤ g x + c) :
    s.sup' hs f ≤ s.sup' hs g + c := by
  rw [Finset.sup'_le_iff]
  intro x hx
  have h1 := h x hx
  have h2 : g x ≤ s.sup' hs g := Finset.le_sup' g hx
  omega

lemma inf'_le_add {α : Type} (s : Finset α) (hs : s.Nonempty) (f g : α → ℤ) (c : ℤ)
    (h : ∀ x ∈ s, f x ≤ g x + c) :
    s.inf' hs f ≤ s.inf' hs g + c := by
  obtain ⟨x, hx, hgx⟩ := Finset.exists_mem_eq_inf' hs g
  have h1 : s.inf' hs f ≤ f x := Finset.inf'_le f hx
  have h2 := h x hx
  omega

lemma sup'_even_mod {α : Type} (s : Finset α) (hs : s.Nonempty) (f : α → ℤ) (r : ℤ)
    (h : ∀ x ∈ s, (f x - r) % 2 = 0) :
    (s.sup' hs f - r) % 2 = 0 := by
  obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hfx]; exact h x hx

lemma inf'_even_mod {α : Type} (s : Finset α) (hs : s.Nonempty) (f : α → ℤ) (r : ℤ)
    (h : ∀ x ∈ s, (f x - r) % 2 = 0) :
    (s.inf' hs f - r) % 2 = 0 := by
  obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_inf' hs f
  rw [hfx]; exact h x hx

lemma abs_one_imp_mod3_ne (a b : ℤ) (h : |a - b| = 1) : a % 3 ≠ b % 3 := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1 <;> omega

lemma main_thm (n k : ℕ) (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (port : Fin (k + 1) → Fin n)
    (hconn : G.Connected) (hinj : Function.Injective port)
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (w : List (Fin (k + 1) × Bool)) (b : ℕ) :
    let hp := fun t i => H (port i) + 2 * offset (k + 1) w t i
    let feasible := ∀ t ≤ w.length, ∀ i j, |hp t i - hp t j| ≤ (G.dist (port i) (port j) : ℤ)
    let lower := fun t v => (Finset.univ : Finset (Fin (k + 1))).sup' Finset.univ_nonempty
      (fun i => hp t i - (G.dist (port i) v : ℤ))
    let upper := fun t v => (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty
      (fun i => hp t i + (G.dist (port i) v : ℤ))
    let y := fun t v => (List.range t).foldl
      (fun a j => min (upper (j + 1) v) (max (lower (j + 1) v) a)) (H v)
    let variation := ((List.range w.length).map (fun t =>
      ((List.finRange n).map (fun v => (y (t + 1) v - y t v).natAbs)).sum)).sum
    (∃ u : List (Fin n × Bool), u.length ≤ b ∧
      u.filterMap (projPort port) = w ∧
      ∀ t ≤ u.length, ∀ v z, G.Adj v z →
        (H v + 2 * offset n u t v) % 3 ≠ (H z + 2 * offset n u t z) % 3) ↔
      feasible ∧ variation ≤ 2 * b := by
  intro hp feasible lower upper y variation
  constructor
  · rintro ⟨u, hub, hfm, hmod⟩
    have hadju := lift_adj_one hH u hmod
    obtain ⟨pos, hpos0, hpos_mono, hpos_len, hpos_take⟩ := exists_prefix_pos (projPort port) u
    rw [hfm] at hpos_mono hpos_len hpos_take
    have hpos_le : ∀ j ≤ w.length, pos j ≤ u.length := by
      intro j hj
      have hinc : ∀ a b, a ≤ b → b ≤ w.length → pos a ≤ pos b := by
        intro a b hab
        induction b with
        | zero => intro _; have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha0; exact le_rfl
        | succ b ihb =>
          intro hb
          by_cases ha : a = b + 1
          · subst ha; exact le_rfl
          · exact le_trans (ihb (by omega) (Nat.le_of_succ_le hb)) (hpos_mono b (Nat.lt_of_succ_le hb))
      exact le_trans (hinc j w.length hj le_rfl) hpos_len
    have hoff_eq : ∀ j ≤ w.length, ∀ i, offset n u (pos j) (port i) = offset (k + 1) w j i := by
      intro j hj i
      have h1 := offset_filterMap_port hinj (u.take (pos j)) i
      rw [hpos_take j hj] at h1
      rw [offset_take_self n u (pos j) (hpos_le j hj) (port i)] at h1
      rw [offset_take_self (k + 1) w j hj i] at h1
      exact h1.symm
    have hfeas : feasible := by
      intro t ht i j
      have hd := (dist_height_bound hconn (hadju (pos t) (hpos_le t ht)) (port i) (port j)).1
      simpa only [hp, hoff_eq t ht i, hoff_eq t ht j] using hd
    refine ⟨hfeas, ?_⟩
    have hvar_v : ∀ v : Fin n,
        ((List.range w.length).map (fun t => (y (t + 1) v - y t v).natAbs)).sum ≤
          ((List.range w.length).map (fun t =>
            ((H v + 2 * offset n u (pos (t + 1)) v) - (H v + 2 * offset n u (pos t) v)).natAbs)).sum := by
      intro v
      let a : ℕ → ℤ := fun t => H v + 2 * offset n u (pos t) v
      have ha0 : a 0 = H v := by simp [a, hpos0, offset_zero]
      have hLU : ∀ j, 1 ≤ j → j ≤ w.length → lower j v ≤ a j ∧ a j ≤ upper j v := by
        intro j _ hj
        constructor
        · rw [Finset.sup'_le_iff]
          intro i _
          have hd := (dist_height_bound hconn (hadju (pos j) (hpos_le j hj)) (port i) v).1
          rw [hoff_eq j hj i] at hd
          rw [abs_le] at hd
          dsimp only [a, hp]; linarith
        · rw [Finset.le_inf'_iff]
          intro i _
          have hd := (dist_height_bound hconn (hadju (pos j) (hpos_le j hj)) (port i) v).1
          rw [hoff_eq j hj i] at hd
          rw [abs_le] at hd
          dsimp only [a, hp]; linarith
      have hcl := clamp_variation_le w.length (fun j => lower j v) (fun j => upper j v) a hLU
      have hy_eq : ∀ t, y t v = (List.range t).foldl
          (fun acc j => min (upper (j + 1) v) (max (lower (j + 1) v) acc)) (a 0) := by
        intro t; simp [y, ha0]
      have hmap_eq : (List.range w.length).map (fun t => (y (t + 1) v - y t v).natAbs) =
          (List.range w.length).map (fun t =>
            ((List.range (t + 1)).foldl (fun acc j => min (upper (j + 1) v) (max (lower (j + 1) v) acc)) (a 0) -
             (List.range t).foldl (fun acc j => min (upper (j + 1) v) (max (lower (j + 1) v) acc)) (a 0)).natAbs) := by
        apply List.map_congr_left
        intro t _; rw [hy_eq (t + 1), hy_eq t]
      rw [hmap_eq]
      exact le_trans (Nat.le_add_right _ _) hcl
    have hstep1 : variation ≤
        ((List.range w.length).map (fun t =>
          ((List.finRange n).map (fun v =>
            (2 * offset n u (pos (t + 1)) v - 2 * offset n u (pos t) v).natAbs)).sum)).sum := by
      dsimp only [variation]
      rw [sum_comm_list (List.range w.length) (List.finRange n)]
      rw [sum_comm_list (List.range w.length) (List.finRange n)]
      apply sum_map_le_sum_map
      intro v _
      have hv := hvar_v v
      have heq : (List.range w.length).map (fun t =>
          ((H v + 2 * offset n u (pos (t + 1)) v) - (H v + 2 * offset n u (pos t) v)).natAbs) =
        (List.range w.length).map (fun t =>
          (2 * offset n u (pos (t + 1)) v - 2 * offset n u (pos t) v).natAbs) := by
        apply List.map_congr_left; intro t _; ring_nf
      rw [heq] at hv; exact hv
    have hstep2 : ((List.range w.length).map (fun t =>
        ((List.finRange n).map (fun v =>
          (2 * offset n u (pos (t + 1)) v - 2 * offset n u (pos t) v).natAbs)).sum)).sum ≤
        2 * pos w.length := by
      rw [← sum_range_pos_diff w.length pos hpos0 hpos_mono, ← sum_mul_two]
      apply sum_map_le_sum_map
      intro t ht
      rw [List.mem_range] at ht
      have hpq := hpos_mono t ht
      have hq := hpos_le (t + 1) (Nat.succ_le_of_lt ht)
      have hle_v : ((List.finRange n).map (fun v =>
          (2 * offset n u (pos (t + 1)) v - 2 * offset n u (pos t) v).natAbs)).sum ≤
          ((List.finRange n).map (fun v =>
            2 * (((List.range (pos (t + 1))).drop (pos t)).countP
              (fun s => decide (∃ hs : s < u.length, (u[s]'hs).1 = v))))).sum := by
        apply sum_map_le_sum_map
        intro v _
        exact natAbs_offset_diff_le n u (pos t) (pos (t + 1)) hpq hq v
      rw [sum_mul_two, sum_finRange_countP_eq n u (pos t) (pos (t + 1)) hpq hq] at hle_v
      exact hle_v
    omega
  · rintro ⟨hfeas, hvar⟩
    have hLU_le : ∀ t ≤ w.length, ∀ v, lower t v ≤ upper t v := by
      intro t ht v
      rw [Finset.sup'_le_iff]
      intro i _
      rw [Finset.le_inf'_iff]
      intro j _
      have hf := hfeas t ht i j
      rw [abs_le] at hf
      have htri := dist_tri_le hconn (port i) v (port j)
      have hsym := dist_symm_eq hconn v (port j)
      omega
    have hlow_lip : ∀ t ≤ w.length, ∀ u v, G.Adj u v → |lower t u - lower t v| ≤ 1 := by
      intro t _ u v huv
      rw [abs_le]
      constructor
      · have h1 := sup'_le_add Finset.univ Finset.univ_nonempty
          (fun i => hp t i - (G.dist (port i) v : ℤ))
          (fun i => hp t i - (G.dist (port i) u : ℤ)) 1
          (fun i _ => by have := dist_adj_diff hconn (port i) u v huv; rw [abs_le] at this; omega)
        dsimp only [lower]; omega
      · have h1 := sup'_le_add Finset.univ Finset.univ_nonempty
          (fun i => hp t i - (G.dist (port i) u : ℤ))
          (fun i => hp t i - (G.dist (port i) v : ℤ)) 1
          (fun i _ => by have := dist_adj_diff hconn (port i) u v huv; rw [abs_le] at this; omega)
        dsimp only [lower]; omega
    have hup_lip : ∀ t ≤ w.length, ∀ u v, G.Adj u v → |upper t u - upper t v| ≤ 1 := by
      intro t _ u v huv
      rw [abs_le]
      constructor
      · have h1 := inf'_le_add Finset.univ Finset.univ_nonempty
          (fun i => hp t i + (G.dist (port i) v : ℤ))
          (fun i => hp t i + (G.dist (port i) u : ℤ)) 1
          (fun i _ => by have := dist_adj_diff hconn (port i) u v huv; rw [abs_le] at this; omega)
        dsimp only [upper]; omega
      · have h1 := inf'_le_add Finset.univ Finset.univ_nonempty
          (fun i => hp t i + (G.dist (port i) u : ℤ))
          (fun i => hp t i + (G.dist (port i) v : ℤ)) 1
          (fun i _ => by have := dist_adj_diff hconn (port i) u v huv; rw [abs_le] at this; omega)
        dsimp only [upper]; omega
    have hlow_par : ∀ t ≤ w.length, ∀ v, (lower t v - H v) % 2 = 0 := by
      intro t _ v
      apply sup'_even_mod
      intro i _
      have hpar := (dist_height_bound hconn hH (port i) v).2
      dsimp only [hp]; omega
    have hup_par : ∀ t ≤ w.length, ∀ v, (upper t v - H v) % 2 = 0 := by
      intro t _ v
      apply inf'_even_mod
      intro i _
      have hpar := (dist_height_bound hconn hH (port i) v).2
      dsimp only [hp]; omega
    have hy_step : ∀ t v, y (t + 1) v = min (upper (t + 1) v) (max (lower (t + 1) v) (y t v)) := by
      intro t v; simp [y, List.range_succ, List.foldl_append]
    have hy_props : ∀ t ≤ w.length,
        (∀ v, lower t v ≤ y t v ∧ y t v ≤ upper t v) ∧
        (∀ v, (y t v - H v) % 2 = 0) ∧
        (∀ u v, G.Adj u v → |y t u - y t v| = 1) := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨?_, ?_, ?_⟩
        · intro v
          simp only [y, List.range_zero, List.foldl_nil]
          constructor
          · rw [Finset.sup'_le_iff]
            intro i _
            have hd := (dist_height_bound hconn hH (port i) v).1
            rw [abs_le] at hd
            simp only [hp, offset_zero, mul_zero, add_zero]; omega
          · rw [Finset.le_inf'_iff]
            intro i _
            have hd := (dist_height_bound hconn hH (port i) v).1
            rw [abs_le] at hd
            simp only [hp, offset_zero, mul_zero, add_zero]; omega
        · intro v; simp [y]
        · intro u v huv; simp only [y, List.range_zero, List.foldl_nil]; exact hH u v huv
      | succ t ih =>
        intro ht
        rcases ih (Nat.le_of_succ_le ht) with ⟨_, hpar_prev, hadj_prev⟩
        have hLU := hLU_le (t + 1) ht
        have hbounds : ∀ v, lower (t + 1) v ≤ y (t + 1) v ∧ y (t + 1) v ≤ upper (t + 1) v := by
          intro v; rw [hy_step t v]; have := hLU v; omega
        have hpar : ∀ v, (y (t + 1) v - H v) % 2 = 0 := by
          intro v
          rw [hy_step t v]
          have h1 := hlow_par (t + 1) ht v
          have h2 := hup_par (t + 1) ht v
          have h3 := hpar_prev v
          have := hLU v
          by_cases hc1 : lower (t + 1) v ≤ y t v
          · rw [max_eq_right hc1]
            by_cases hc2 : y t v ≤ upper (t + 1) v
            · rw [min_eq_right hc2]; exact h3
            · rw [min_eq_left (le_of_not_ge hc2)]; exact h2
          · rw [max_eq_left (le_of_not_ge hc1), min_eq_right this]; exact h1
        have hadj : ∀ u v, G.Adj u v → |y (t + 1) u - y (t + 1) v| = 1 := by
          intro u v huv
          have hlip : |y (t + 1) u - y (t + 1) v| ≤ 1 := by
            rw [hy_step t u, hy_step t v]
            exact clamp_lipschitz _ _ _ _ _ _ (hLU u) (hLU v)
              (hlow_lip (t + 1) ht u v huv) (hup_lip (t + 1) ht u v huv)
              (le_of_eq (hadj_prev u v huv))
          have hpu := hpar u
          have hpv := hpar v
          have hHuv := hH u v huv
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hHuv with h | h <;>
            (rw [abs_le] at hlip; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega)
        exact ⟨hbounds, hpar, hadj⟩
    have hy_port : ∀ t ≤ w.length, ∀ i, y t (port i) = hp t i := by
      intro t ht i
      have hb := (hy_props t ht).1 (port i)
      have h1 : hp t i ≤ lower t (port i) := by
        have := Finset.le_sup' (fun j => hp t j - (G.dist (port j) (port i) : ℤ)) (Finset.mem_univ i)
        rw [dist_self_zero] at this; simpa using this
      have h2 : upper t (port i) ≤ hp t i := by
        have := Finset.inf'_le (fun j => hp t j + (G.dist (port j) (port i) : ℤ)) (Finset.mem_univ i)
        rw [dist_self_zero] at this; simpa using this
      omega
    have hstep_piece : ∀ t (ht : t < w.length),
        ∃ L : List (Fin n × Bool),
          2 * L.length = ((List.finRange n).map (fun v => (y (t + 1) v - y t v).natAbs)).sum ∧
          L.filterMap (projPort port) = [w[t]'ht] ∧
          (∀ v, y t v + 2 * offset n L L.length v = y (t + 1) v) ∧
          (∀ s ≤ L.length, ∀ u v, G.Adj u v →
            |(y t u + 2 * offset n L s u) - (y t v + 2 * offset n L s v)| = 1) := by
      intro t ht
      have ht0 : t ≤ w.length := Nat.le_of_lt ht
      have ht1 : t + 1 ≤ w.length := Nat.succ_le_of_lt ht
      rcases hy_props t ht0 with ⟨hb0, hpar0, hadj0⟩
      rcases hy_props (t + 1) ht1 with ⟨_, hpar1, hadj1⟩
      set i0 := (w[t]'ht).1
      set dir := (w[t]'ht).2
      have hhp_step : ∀ i, hp (t + 1) i = hp t i + (if i = i0 then (if dir then 2 else -2) else 0) := by
        intro i
        dsimp only [hp]
        rw [offset_succ (k + 1) w t ht i]
        by_cases hi : i = i0
        · have hi' : (w[t]'ht).1 = i := hi.symm
          simp only [hi, hi', ↓reduceIte]
          dsimp only [dir]
          by_cases hb2 : (w[t]'ht).2 = true <;> simp [hb2] <;> ring
        · have hi' : (w[t]'ht).1 ≠ i := Ne.symm hi
          simp only [hi, hi', ↓reduceIte, add_zero]
      have hsum_card : ∀ (S : Finset (Fin n)),
          (∀ v, (y (t + 1) v - y t v).natAbs = if v ∈ S then 2 else 0) →
          ((List.finRange n).map (fun v => (y (t + 1) v - y t v).natAbs)).sum = 2 * S.card := by
        intro S hS
        have h1 : ((List.finRange n).map (fun v => (y (t + 1) v - y t v).natAbs)).sum =
            ∑ v : Fin n, (if v ∈ S then (2 : ℕ) else 0) := by
          rw [← List.sum_toFinset _ (List.nodup_finRange n)]
          simp only [List.toFinset_finRange]
          apply Finset.sum_congr rfl
          intro v _; exact hS v
        rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
      cases hdir : dir with
      | true =>
        have hlow_sh : ∀ v, lower t v ≤ lower (t + 1) v ∧ lower (t + 1) v ≤ lower t v + 2 := by
          intro v
          constructor
          · have h1 := sup'_le_add Finset.univ Finset.univ_nonempty
              (fun i => hp t i - (G.dist (port i) v : ℤ))
              (fun i => hp (t + 1) i - (G.dist (port i) v : ℤ)) 0
              (fun i _ => by rw [hhp_step i, hdir]; by_cases hi : i = i0 <;> simp [hi])
            dsimp only [lower]; omega
          · have h1 := sup'_le_add Finset.univ Finset.univ_nonempty
              (fun i => hp (t + 1) i - (G.dist (port i) v : ℤ))
              (fun i => hp t i - (G.dist (port i) v : ℤ)) 2
              (fun i _ => by rw [hhp_step i, hdir]; by_cases hi : i = i0; (simp [hi]; omega); (simp [hi]))
            dsimp only [lower]; omega
        have hup_sh : ∀ v, upper t v ≤ upper (t + 1) v ∧ upper (t + 1) v ≤ upper t v + 2 := by
          intro v
          constructor
          · have h1 := inf'_le_add Finset.univ Finset.univ_nonempty
              (fun i => hp t i + (G.dist (port i) v : ℤ))
              (fun i => hp (t + 1) i + (G.dist (port i) v : ℤ)) 0
              (fun i _ => by rw [hhp_step i, hdir]; by_cases hi : i = i0 <;> simp [hi])
            dsimp only [upper]; omega
          · have h1 := inf'_le_add Finset.univ Finset.univ_nonempty
              (fun i => hp (t + 1) i + (G.dist (port i) v : ℤ))
              (fun i => hp t i + (G.dist (port i) v : ℤ)) 2
              (fun i _ => by rw [hhp_step i, hdir]; by_cases hi : i = i0; (simp [hi]; omega); (simp [hi]))
            dsimp only [upper]; omega
        have hyt : ∀ v, y (t + 1) v = y t v ∨ y (t + 1) v = y t v + 2 := by
          intro v
          have hsh := clamp_monotone_shift (lower t v) (upper t v) (lower (t + 1) v) (upper (t + 1) v) (y t v)
            (hlow_sh v).1 (hlow_sh v).2 (hup_sh v).1 (hup_sh v).2 (hb0 v).1 (hb0 v).2
          rw [← hy_step t v] at hsh
          have hp0 := hpar0 v
          have hp1 := hpar1 v
          omega
        obtain ⟨L, hlen, hdirL, hndL, hmemL, hendL, hadjL⟩ := step_up_exists (y t) (y (t + 1)) hadj0 hadj1 hyt
        set S := Finset.univ.filter (fun v => y (t + 1) v = y t v + 2)
        refine ⟨L, ?_, ?_, hendL, hadjL⟩
        · rw [hlen, hsum_card S]
          intro v
          by_cases hv : v ∈ S
          · have h2 := (Finset.mem_filter.mp hv).2
            simp [hv, h2]
          · have hne : y (t + 1) v ≠ y t v + 2 := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
            have heq : y (t + 1) v = y t v := (hyt v).resolve_right hne
            simp [hv, heq]
        · have hhas : port i0 ∈ L.map Prod.fst := by
            rw [hmemL]
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [hy_port (t + 1) ht1 i0, hy_port t ht0 i0, hhp_step i0, hdir]
            simp
          have honly : ∀ i, port i ∈ L.map Prod.fst → i = i0 := by
            intro i hi
            rw [hmemL] at hi
            have h2 := (Finset.mem_filter.mp hi).2
            rw [hy_port (t + 1) ht1 i, hy_port t ht0 i, hhp_step i, hdir] at h2
            by_contra hne
            simp [hne] at h2
          have hfmL := filterMap_unique_port hinj L i0 true hdirL hndL hhas honly
          have hwt : w[t]'ht = (i0, true) := Prod.ext rfl hdir
          rw [hwt]; exact hfmL
      | false =>
        have hlow_sh : ∀ v, lower (t + 1) v ≤ lower t v ∧ lower t v ≤ lower (t + 1) v + 2 := by
          intro v
          constructor
          · have h1 := sup'_le_add Finset.univ Finset.univ_nonempty
              (fun i => hp (t + 1) i - (G.dist (port i) v : ℤ))
              (fun i => hp t i - (G.dist (port i) v : ℤ)) 0
              (fun i _ => by rw [hhp_step i, hdir]; by_cases hi : i = i0 <;> simp [hi])
            dsimp only [lower]; omega
          · have h1 := sup'_le_add Finset.univ Finset.univ_nonempty
              (fun i => hp t i - (G.dist (port i) v : ℤ))
              (fun i => hp (t + 1) i - (G.dist (port i) v : ℤ)) 2
              (fun i _ => by rw [hhp_step i, hdir]; by_cases hi : i = i0; (simp [hi]; omega); (simp [hi]))
            dsimp only [lower]; omega
        have hup_sh : ∀ v, upper (t + 1) v ≤ upper t v ∧ upper t v ≤ upper (t + 1) v + 2 := by
          intro v
          constructor
          · have h1 := inf'_le_add Finset.univ Finset.univ_nonempty
              (fun i => hp (t + 1) i + (G.dist (port i) v : ℤ))
              (fun i => hp t i + (G.dist (port i) v : ℤ)) 0
              (fun i _ => by rw [hhp_step i, hdir]; by_cases hi : i = i0 <;> simp [hi])
            dsimp only [upper]; omega
          · have h1 := inf'_le_add Finset.univ Finset.univ_nonempty
              (fun i => hp t i + (G.dist (port i) v : ℤ))
              (fun i => hp (t + 1) i + (G.dist (port i) v : ℤ)) 2
              (fun i _ => by rw [hhp_step i, hdir]; by_cases hi : i = i0; (simp [hi]; omega); (simp [hi]))
            dsimp only [upper]; omega
        have hyt : ∀ v, y (t + 1) v = y t v ∨ y (t + 1) v = y t v - 2 := by
          intro v
          have hsh := clamp_monotone_shift_down (lower t v) (upper t v) (lower (t + 1) v) (upper (t + 1) v) (y t v)
            (hlow_sh v).1 (hlow_sh v).2 (hup_sh v).1 (hup_sh v).2 (hb0 v).1 (hb0 v).2
          rw [← hy_step t v] at hsh
          have hp0 := hpar0 v
          have hp1 := hpar1 v
          omega
        obtain ⟨L, hlen, hdirL, hndL, hmemL, hendL, hadjL⟩ := step_down_exists (y t) (y (t + 1)) hadj0 hadj1 hyt
        set S := Finset.univ.filter (fun v => y (t + 1) v = y t v - 2)
        refine ⟨L, ?_, ?_, hendL, hadjL⟩
        · rw [hlen, hsum_card S]
          intro v
          by_cases hv : v ∈ S
          · have h2 := (Finset.mem_filter.mp hv).2
            simp [hv, h2]
          · have hne : y (t + 1) v ≠ y t v - 2 := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
            have heq : y (t + 1) v = y t v := (hyt v).resolve_right hne
            simp [hv, heq]
        · have hhas : port i0 ∈ L.map Prod.fst := by
            rw [hmemL]
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [hy_port (t + 1) ht1 i0, hy_port t ht0 i0, hhp_step i0, hdir]
            simp; omega
          have honly : ∀ i, port i ∈ L.map Prod.fst → i = i0 := by
            intro i hi
            rw [hmemL] at hi
            have h2 := (Finset.mem_filter.mp hi).2
            rw [hy_port (t + 1) ht1 i, hy_port t ht0 i, hhp_step i, hdir] at h2
            by_contra hne
            simp [hne] at h2
            omega
          have hfmL := filterMap_unique_port hinj L i0 false hdirL hndL hhas honly
          have hwt : w[t]'ht = (i0, false) := Prod.ext rfl hdir
          rw [hwt]; exact hfmL
    have hprefix : ∀ m ≤ w.length,
        ∃ u : List (Fin n × Bool),
          2 * u.length = ((List.range m).map (fun t =>
            ((List.finRange n).map (fun v => (y (t + 1) v - y t v).natAbs)).sum)).sum ∧
          u.filterMap (projPort port) = w.take m ∧
          (∀ v, H v + 2 * offset n u u.length v = y m v) ∧
          (∀ s ≤ u.length, ∀ v z, G.Adj v z →
            |(H v + 2 * offset n u s v) - (H z + 2 * offset n u s z)| = 1) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨[], by simp, by simp, ?_, ?_⟩
        · intro v; simp [y, offset_zero]
        · intro s hs v z hvz
          have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
          subst hs0; simp [offset_zero]; exact hH v z hvz
      | succ m ih =>
        intro hm
        have hlt : m < w.length := Nat.lt_of_succ_le hm
        obtain ⟨u1, hlen1, hfm1, hend1, hadj1⟩ := ih (Nat.le_of_lt hlt)
        obtain ⟨L, hlenL, hfmL, hendL, hadjL⟩ := hstep_piece m hlt
        refine ⟨u1 ++ L, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          omega
        · rw [List.filterMap_append, hfm1, hfmL, List.take_succ_eq_append_getElem hlt]
        · intro v
          rw [List.length_append, offset_append_right n u1 L (u1.length + L.length) (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left]
          have h1 := hend1 v
          have h2 := hendL v
          linarith
        · intro s hs v z hvz
          by_cases hs1 : s ≤ u1.length
          · rw [offset_append_left n u1 L s hs1 v, offset_append_left n u1 L s hs1 z]
            exact hadj1 s hs1 v z hvz
          · have hge : u1.length ≤ s := Nat.le_of_not_ge hs1
            have hle : s - u1.length ≤ L.length := by rw [List.length_append] at hs; omega
            rw [offset_append_right n u1 L s hge v, offset_append_right n u1 L s hge z]
            have h1v := hend1 v
            have h1z := hend1 z
            have heqv : H v + 2 * (offset n u1 u1.length v + offset n L (s - u1.length) v) =
                y m v + 2 * offset n L (s - u1.length) v := by linarith
            have heqz : H z + 2 * (offset n u1 u1.length z + offset n L (s - u1.length) z) =
                y m z + 2 * offset n L (s - u1.length) z := by linarith
            rw [heqv, heqz]
            exact hadjL (s - u1.length) hle v z hvz
    obtain ⟨u, hlen, hfm, _, hadj⟩ := hprefix w.length le_rfl
    refine ⟨u, by omega, by rw [hfm, List.take_length], ?_⟩
    intro t ht v z hvz
    exact abs_one_imp_mod3_ne _ _ (hadj t ht v z hvz)

end PEqualNP.Outside.L_pcx_619_aux

theorem PEqualNP.Outside.L_pcx_619 : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (port : Fin (k+1) → Fin n),
  G.Connected → Function.Injective port → (∀ u v, G.Adj u v → |H u - H v| = 1) →
  let offset := fun (r : ℕ) (u : List (Fin r × Bool)) (t : ℕ) (a : Fin r) =>
    ((u.take t).map (fun e => if e.1 = a then (if e.2 then (1 : ℤ) else -1) else 0)).sum
  ∀ (w : List (Fin (k+1) × Bool)) (b : ℕ),
    let hp := fun t i => H (port i) + 2 * offset (k+1) w t i
    let feasible := ∀ t ≤ w.length, ∀ i j, |hp t i - hp t j| ≤ (G.dist (port i) (port j) : ℤ)
    let lower := fun t v => (Finset.univ : Finset (Fin (k+1))).sup' Finset.univ_nonempty
      (fun i => hp t i - (G.dist (port i) v : ℤ))
    let upper := fun t v => (Finset.univ : Finset (Fin (k+1))).inf' Finset.univ_nonempty
      (fun i => hp t i + (G.dist (port i) v : ℤ))
    let y := fun t v => (List.range t).foldl
      (fun a j => min (upper (j+1) v) (max (lower (j+1) v) a)) (H v)
    let variation := ((List.range w.length).map (fun t =>
      ((List.finRange n).map (fun v => (y (t+1) v - y t v).natAbs)).sum)).sum
    (∃ u : List (Fin n × Bool), u.length ≤ b ∧
      u.filterMap (fun e => ((List.finRange (k+1)).find? (fun i => port i == e.1)).map
        (fun i => (i, e.2))) = w ∧
      ∀ t ≤ u.length, ∀ v z, G.Adj v z →
        (H v + 2 * offset n u t v) % 3 ≠ (H z + 2 * offset n u t z) % 3) ↔
      feasible ∧ variation ≤ 2*b := by
  intro n k G H port hconn hinj hH offset w b
  exact PEqualNP.Outside.L_pcx_619_aux.main_thm n k G H port hconn hinj hH w b
