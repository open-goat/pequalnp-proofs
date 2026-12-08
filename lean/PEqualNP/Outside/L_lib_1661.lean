import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Dist
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1661


private abbrev Box (d : ℕ) (s : Fin d → ℕ) := (j : Fin d) → Fin (s j + 1)

private def gridDist {d : ℕ} {s : Fin d → ℕ} (x y : Box d s) : ℕ :=
  ∑ j : Fin d, Nat.dist (x j).val (y j).val

private def colorStep (a b : Fin 3) : ℤ :=
  if ((b.val : ℤ) - a.val) % 3 = 1 then 1 else -1

private theorem colorStep_spec (a b : Fin 3) (hne : a ≠ b) :
    (colorStep a b = 1 ∨ colorStep a b = -1) ∧
      (colorStep a b + (a.val : ℤ)) % 3 = b.val := by
  revert hne
  revert a b
  decide +kernel

-- The two paths across a unit square have increments in {-2,0,2}.
-- Their endpoint colors agree, so their increments agree modulo 3 and hence exactly.
private theorem square_step (a b c e : Fin 3)
    (hab : a ≠ b) (hbe : b ≠ e) (hac : a ≠ c) (hce : c ≠ e) :
    colorStep a b + colorStep b e = colorStep a c + colorStep c e := by
  obtain ⟨hb, hbm⟩ := colorStep_spec a b hab
  obtain ⟨he, hem⟩ := colorStep_spec b e hbe
  obtain ⟨hc, hcm⟩ := colorStep_spec a c hac
  obtain ⟨he', hem'⟩ := colorStep_spec c e hce
  rcases hb with hb | hb <;> rcases he with he | he <;>
    rcases hc with hc | hc <;> rcases he' with he' | he' <;> omega

private def joinPoint {d : ℕ} (s : Fin (d + 1) → ℕ)
    (n : ℕ) (x : Box d (s ∘ Fin.succ)) : Box (d + 1) s :=
  Fin.cases (motive := fun j => Fin (s j + 1))
    (⟨min n (s 0), by omega⟩ : Fin (s 0 + 1)) x

private theorem joinPoint_split {d : ℕ} {s : Fin (d + 1) → ℕ} (x : Box (d + 1) s) :
    joinPoint s (x 0).val (fun j => x j.succ) = x := by
  funext j
  refine Fin.cases ?_ (fun _ => ?_) j
  · apply Fin.ext
    change min (x 0).val (s 0) = (x 0).val
    have := (x 0).isLt
    omega
  · simp [joinPoint]

private theorem joinPoint_dist {d : ℕ} {s : Fin (d + 1) → ℕ} (m n : ℕ)
    (hm : m ≤ s 0) (hn : n ≤ s 0) (x y : Box d (s ∘ Fin.succ)) :
    gridDist (joinPoint s m x) (joinPoint s n y) = Nat.dist m n + gridDist x y := by
  simp [gridDist, Fin.sum_univ_succ, joinPoint, min_eq_left hm, min_eq_left hn]

private theorem gridDist_symm {d : ℕ} {s : Fin d → ℕ} (x y : Box d s) :
    gridDist x y = gridDist y x := by
  apply Finset.sum_congr rfl
  intro j _
  exact Nat.dist_comm _ _

-- Lift one slice by induction, then integrate the vertical color increments.
-- The square identity transports its horizontal derivatives to every slice.
private theorem grid_lift (d : ℕ) (s : Fin d → ℕ) (c : Box d s → Fin 3)
    (proper : ∀ x y, gridDist x y = 1 → c x ≠ c y) :
    ∃ g : Box d s → ℤ, (∀ x, g x % 3 = (c x).val) ∧
      (∀ x y, gridDist x y = 1 → g y = g x + colorStep (c x) (c y)) := by
  induction d with
  | zero =>
    refine ⟨fun x => (c x).val, ?_, fun x y h => by simp [gridDist] at h⟩
    intro x
    change ((c x).val : ℤ) % 3 = (c x).val
    have := (c x).isLt
    omega
  | succ d ih =>
    let C (n : ℕ) (x : Box d (s ∘ Fin.succ)) := c (joinPoint s n x)
    have hside (n : ℕ) (hn : n ≤ s 0) (x y : Box d (s ∘ Fin.succ))
        (h : gridDist x y = 1) : C n x ≠ C n y := by
      apply proper
      rw [joinPoint_dist n n hn hn, h]
      simp [Nat.dist]
    have hup (n : ℕ) (hn : n + 1 ≤ s 0) (x : Box d (s ∘ Fin.succ)) :
        C n x ≠ C (n+1) x := by
      apply proper
      rw [joinPoint_dist n (n+1) (by omega) hn]
      simp [gridDist, Nat.dist]
    obtain ⟨g₀, hmod₀, hstep₀⟩ := ih (s ∘ Fin.succ) (C 0) (hside 0 (Nat.zero_le _))
    let height (n : ℕ) (x : Box d (s ∘ Fin.succ)) :=
      g₀ x + ∑ i ∈ Finset.range n, colorStep (C i x) (C (i+1) x)
    have hzero (x : Box d (s ∘ Fin.succ)) : height 0 x = g₀ x := by simp [height]
    have hnext (n : ℕ) (x : Box d (s ∘ Fin.succ)) :
        height (n+1) x = height n x + colorStep (C n x) (C (n+1) x) := by
      simp only [height, Finset.sum_range_succ, add_assoc]
    have hmod (n : ℕ) (hn : n ≤ s 0) (x : Box d (s ∘ Fin.succ)) :
        height n x % 3 = (C n x).val := by
      induction n with
      | zero => rw [hzero, hmod₀]
      | succ n ih =>
        rw [hnext]
        have hprev := ih (by omega)
        have hcolor := (colorStep_spec _ _ (hup n hn x)).2
        omega
    have hhorizontal (n : ℕ) (hn : n ≤ s 0) (x y : Box d (s ∘ Fin.succ))
        (h : gridDist x y = 1) :
        height n y = height n x + colorStep (C n x) (C n y) := by
      induction n with
      | zero => simpa only [hzero] using hstep₀ x y h
      | succ n ih =>
        have hn' : n ≤ s 0 := by omega
        have hprev := ih hn'
        have hsq := square_step (C n x) (C n y) (C (n+1) x) (C (n+1) y)
          (hside n hn' x y h) (hup n hn y) (hup n hn x) (hside (n+1) hn x y h)
        rw [hnext, hnext, hprev]
        omega
    let g (z : Box (d + 1) s) := height (z 0).val (fun j => z j.succ)
    have hjoin (n : ℕ) (hn : n ≤ s 0) (x : Box d (s ∘ Fin.succ)) :
        g (joinPoint s n x) = height n x := by
      simp [g, joinPoint, min_eq_left hn]
    refine ⟨g, ?_, ?_⟩
    · intro x
      have hh := hmod (x 0).val (by have := (x 0).isLt; omega) (fun j => x j.succ)
      simpa only [C, joinPoint_split] using hh
    · intro x y he
      let tx : Box d (s ∘ Fin.succ) := fun j => x j.succ
      let ty : Box d (s ∘ Fin.succ) := fun j => y j.succ
      have hx : (x 0).val ≤ s 0 := by have := (x 0).isLt; omega
      have hy : (y 0).val ≤ s 0 := by have := (y 0).isLt; omega
      have hd := joinPoint_dist _ _ hx hy tx ty
      change gridDist (joinPoint s (x 0).val (fun j => x j.succ))
        (joinPoint s (y 0).val (fun j => y j.succ)) = _ at hd
      rw [joinPoint_split, joinPoint_split, he] at hd
      by_cases hats : (x 0).val = (y 0).val
      · have ht : gridDist tx ty = 1 := by rw [Nat.dist_eq_zero hats] at hd; omega
        have h := hhorizontal (x 0).val hx tx ty ht
        change height (y 0).val ty = height (x 0).val tx + colorStep (c x) (c y)
        rw [← hats]
        have hcx : C (x 0).val tx = c x := by simp only [C, tx, joinPoint_split]
        have hcy : C (x 0).val ty = c y := by simp only [hats, C, ty, joinPoint_split]
        simpa only [hcx, hcy] using h
      · have htail : gridDist tx ty = 0 := by
          have hd' : Nat.dist (x 0).val (y 0).val ≥ 1 := by unfold Nat.dist; omega
          omega
        have ht : tx = ty := by
          funext j
          apply Fin.ext
          have hh : Nat.dist (tx j).val (ty j).val ≤ gridDist tx ty :=
            Finset.single_le_sum (fun b _ => Nat.zero_le (Nat.dist (tx b).val (ty b).val))
              (Finset.mem_univ j)
          unfold Nat.dist at hh
          omega
        have hcX : C (x 0).val tx = c x := by simp only [C, tx, joinPoint_split]
        have hcY : C (y 0).val tx = c y := by simp only [ht, C, ty, joinPoint_split]
        have adj : (y 0).val = (x 0).val + 1 ∨ (x 0).val = (y 0).val + 1 := by
          unfold Nat.dist at hd
          omega
        change height (y 0).val ty = height (x 0).val tx + colorStep (c x) (c y)
        rw [← ht]
        rcases adj with ha | ha
        · rw [ha] at hcY ⊢
          rw [hnext, hcX, hcY]
        · rw [ha] at hcX ⊢
          have h := hnext (y 0).val tx
          rw [hcY, hcX] at h
          have hanti : colorStep (c y) (c x) = -colorStep (c x) (c y) := by
            have hxy := proper x y he
            obtain ⟨h₁, hm₁⟩ := colorStep_spec _ _ hxy
            obtain ⟨h₂, hm₂⟩ := colorStep_spec _ _ hxy.symm
            omega
          omega


private def cap (k : ℕ) : ℕ := if k ≤ 1 then 1 else if k = 2 then 3 else 2*(k-1)

private def Covers (k B : ℕ) : Prop :=
  ∀ (d : ℕ) (s : Fin d → ℕ) (p : Fin k → Box d s) (L : Fin k → Fin 3 → Bool),
    (∃ c : Box d s → Fin 3,
      (∀ x y, gridDist x y = 1 → c x ≠ c y) ∧ ∀ i, L i (c (p i)) = true) →
    ∃ (g : Box d s → ℤ) (lo : ℤ),
      (∀ x, lo ≤ g x ∧ g x ≤ lo + (B : ℤ)) ∧
      (∀ x y, gridDist x y = 1 → (g x - g y).natAbs = 1) ∧
      ∀ i, ∃ a : Fin 3, (a.val : ℤ) = g (p i) % 3 ∧ L i a = true

private abbrev Line (N : ℕ) := Box 1 (fun _ => N)

private def point (N n : ℕ) : Line N := fun _ => ⟨min n N, by
  change min n N < N+1
  omega⟩

private def lineColor {N : ℕ} (x : Line N) : Fin 3 :=
  ⟨(x 0).val % 3, Nat.mod_lt _ (by decide)⟩

private theorem color_proper {N : ℕ} (x y : Line N) (adj : gridDist x y = 1) :
    lineColor x ≠ lineColor y := by
  intro eq
  have he := congrArg Fin.val eq
  change (x 0).val % 3 = (y 0).val % 3 at he
  simp only [gridDist, Fin.sum_univ_one, Nat.dist] at adj
  omega

private theorem point_adj {N m : ℕ} (hm : m + 1 ≤ N) :
    gridDist (point N m) (point N (m+1)) = 1 := by
  simp [gridDist, point, Nat.dist, min_eq_left hm,
    min_eq_left (show m ≤ N by omega)]

private theorem line_dist_bound {N : ℕ} (g : Line N → ℤ)
    (step : ∀ x y, gridDist x y = 1 → (g x - g y).natAbs = 1)
    (m n : ℕ) (hmn : m ≤ n) (hnN : n ≤ N) :
    -((n : ℤ) - m) ≤ g (point N n) - g (point N m) ∧
      g (point N n) - g (point N m) ≤ (n : ℤ) - m ∧
      (g (point N n) - g (point N m)) % 2 = ((n : ℤ) - m) % 2 := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    simp
  | succ n ih =>
    by_cases hn : m ≤ n
    · obtain ⟨hl, hu, hp⟩ := ih hn (by omega)
      have he := step _ _ (point_adj hnN)
      omega
    · have he : m = n+1 := by omega
      subst m
      simp

private theorem force_points {k B N q : ℕ} (h : Covers k B)
    (bound : ∀ i : Fin k, q * i.val ≤ N) :
    ∃ G : ℕ → ℤ, ∃ lo : ℤ, (∀ n, lo ≤ G n ∧ G n ≤ lo + (B : ℤ)) ∧
      (∀ m n, m ≤ n → n ≤ N →
        -((n : ℤ) - m) ≤ G n - G m ∧ G n - G m ≤ (n : ℤ) - m ∧
        (G n - G m) % 2 = ((n : ℤ) - m) % 2) ∧
      ∀ i : Fin k, G (q * i.val) % 3 = ((q * i.val : ℕ) : ℤ) % 3 := by
  let pins (i : Fin k) := point N (q * i.val)
  let lists (i : Fin k) (a : Fin 3) : Bool := decide (a = lineColor (pins i))
  obtain ⟨g, lo, range, step, matchList⟩ :=
    h 1 (fun _ => N) pins lists ⟨lineColor, color_proper, by intro i; simp [lists]⟩
  refine ⟨fun n => g (point N n), lo, fun n => range _, line_dist_bound g step, ?_⟩
  intro i
  obtain ⟨a, ha, hl⟩ := matchList i
  have hcolor : a = lineColor (pins i) := of_decide_eq_true hl
  have hc : (lineColor (pins i)).val = q * i.val % 3 := by
    simp [lineColor, pins, point, min_eq_left (bound i)]
  rw [hcolor, hc] at ha
  change _ = g (point N (q * i.val)) % 3 at ha
  change g (point N (q * i.val)) % 3 = _
  omega

private theorem cap_le_of_covers {k B : ℕ} (h : Covers k B) : cap k ≤ B := by
  by_cases hk : k ≤ 1
  · obtain ⟨G, lo, hb, hd, _⟩ := force_points (N := 1) (q := 0) h (by simp)
    obtain ⟨l₀,u₀⟩ := hb 0
    obtain ⟨l₁,u₁⟩ := hb 1
    obtain ⟨hl,hu,hp⟩ := hd 0 1 (by decide) (by decide)
    simp only [cap, ite_eq_left hk]
    norm_num at hl hu hp
    omega
  by_cases htwo : k = 2
  · subst k
    obtain ⟨G, lo, hb, hd, hc⟩ := force_points (N := 3) (q := 3) h
      (by intro i; have := i.isLt; omega)
    have h₀ := hc ⟨0, by decide⟩
    have h₁ := hc ⟨1, by decide⟩
    obtain ⟨l₀,u₀⟩ := hb 0
    obtain ⟨l₃,u₃⟩ := hb 3
    obtain ⟨hl,hu,hp⟩ := hd 0 3 (by decide) (by decide)
    norm_num at h₀ h₁ hl hu hp
    simp [cap]
    omega
  · have hk' : 3 ≤ k := by omega
    obtain ⟨G, lo, hb, hd, hc⟩ := force_points (N := 2*k) (q := 2) h
      (by intro i; have := i.isLt; omega)
    have accumulate (i : ℕ) (hi : i < k) : G (2*i) = G 0 + (2*i : ℕ) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hi' : i < k := by omega
        have hprev := ih hi'
        have h₀ := hc ⟨i, hi'⟩
        have h₁ := hc ⟨i+1, hi⟩
        obtain ⟨hl,hu,hp⟩ := hd (2*i) (2*(i+1)) (by omega) (by omega)
        change G (2*i) % 3 = ((2*i : ℕ) : ℤ) % 3 at h₀
        change G (2*(i+1)) % 3 = ((2*(i+1) : ℕ) : ℤ) % 3 at h₁
        omega
    have hlast := accumulate (k-1) (by omega)
    obtain ⟨hl,_⟩ := hb 0
    obtain ⟨_,hu⟩ := hb (2*(k-1))
    simp only [cap, ite_eq_right hk, ite_eq_right htwo]
    omega


private def Walk (f : ℤ → ℤ) : Prop := ∀ n, (f (n+1) - f n).natAbs = 1

private def Span (f : ℤ → ℤ) (lo width : ℤ) : Prop :=
  ∀ n, lo ≤ f n ∧ f n ≤ lo + width

private def Fits (pins : List ℤ) (width : ℤ) : Prop :=
  ∃ (f : ℤ → ℤ) (lo : ℤ), Span f lo width ∧ Walk f ∧ ∀ n ∈ pins, f n % 6 = n % 6

private def ceiling (u n : ℤ) : ℤ := u - (u-n) % 2

private theorem ceiling_walk (u : ℤ) : Walk (ceiling u) := by
  intro n
  unfold ceiling
  omega

private theorem ceiling_parity (u n : ℤ) : ceiling u n % 2 = n % 2 := by
  unfold ceiling
  omega

private def cone (x a n : ℤ) : ℤ := a + |n-x|

private theorem cone_walk (x a : ℤ) : Walk (cone x a) := by
  intro n
  by_cases hn : x ≤ n
  · have hb : 0 ≤ n-x := by omega
    have hc : 0 ≤ n+1-x := by omega
    simp only [cone, abs_of_nonneg hb, abs_of_nonneg hc]
    omega
  · have hb : n-x ≤ 0 := by omega
    have hc : n+1-x ≤ 0 := by omega
    simp only [cone, abs_of_nonpos hb, abs_of_nonpos hc]
    omega

private theorem cone_parity (x a : ℤ) (ha : a % 2 = x % 2) (n : ℤ) :
    cone x a n % 2 = n % 2 := by
  by_cases hn : x ≤ n
  · have hb : 0 ≤ n-x := by omega
    simp only [cone, abs_of_nonneg hb]
    omega
  · have hb : n-x ≤ 0 := by omega
    simp only [cone, abs_of_nonpos hb]
    omega

private theorem min_parity {f g : ℤ → ℤ}
    (hf : ∀ n, f n % 2 = n % 2) (hg : ∀ n, g n % 2 = n % 2) :
    ∀ n, min (f n) (g n) % 2 = n % 2 := by
  intro n
  by_cases h : f n ≤ g n
  · simpa only [min_eq_left h] using hf n
  · simpa only [min_eq_right (le_of_not_ge h)] using hg n

private theorem min_walk {f g : ℤ → ℤ} (wf : Walk f) (wg : Walk g)
    (hf : ∀ n, f n % 2 = n % 2) (hg : ∀ n, g n % 2 = n % 2) :
    Walk (fun n => min (f n) (g n)) := by
  intro n
  have ha := wf n
  have hb := wg n
  have hc := min_parity hf hg n
  have hd := min_parity hf hg (n+1)
  change (min (f (n+1)) (g (n+1)) - min (f n) (g n)).natAbs = 1
  omega

-- Intersect the distance cones from the two required values with a parity-adjusted ceiling.
private theorem bridge {x y a b lo W : ℤ}
    (hxy : x ≤ y) (hle : |b-a| ≤ y-x)
    (ha : a % 2 = x % 2) (hb : b % 2 = y % 2)
    (ha' : lo ≤ a ∧ a ≤ lo+W) (hb' : lo ≤ b ∧ b ≤ lo+W) (hW : 1 ≤ W) :
    ∃ f : ℤ → ℤ, Span f lo W ∧ Walk f ∧ f x = a ∧ f y = b := by
  let f (n : ℤ) := min (ceiling (lo+W) n) (min (cone x a n) (cone y b n))
  have raw (n : ℤ) : lo ≤ ceiling (lo+W) n ∧ ceiling (lo+W) n ≤ lo+W := by
    unfold ceiling
    omega
  have coneLow (n : ℤ) : lo ≤ cone x a n ∧ lo ≤ cone y b n := by
    have h₁ := abs_nonneg (n-x)
    have h₂ := abs_nonneg (n-y)
    unfold cone
    omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨le_min (raw n).1 (le_min (coneLow n).1 (coneLow n).2),
      (min_le_left _ _).trans (raw n).2⟩
  · exact min_walk (ceiling_walk _) (min_walk (cone_walk _ _) (cone_walk _ _)
      (cone_parity _ _ ha) (cone_parity _ _ hb)) (ceiling_parity _)
      (min_parity (cone_parity _ _ ha) (cone_parity _ _ hb))
  · have hC : a ≤ ceiling (lo+W) x := by unfold ceiling; omega
    have hD : a ≤ cone y b x := by
      have hh := (abs_le.mp hle).1
      have hs : x-y ≤ 0 := by omega
      simp only [cone, abs_of_nonpos hs]
      omega
    have hh : cone x a x = a := by simp [cone]
    rw [show f x = min (ceiling (lo+W) x) (min (cone x a x) (cone y b x)) from rfl,
      hh, min_eq_left hD, min_eq_right hC]
  · have hC : b ≤ ceiling (lo+W) y := by unfold ceiling; omega
    have hD : b ≤ cone x a y := by
      have hh := (abs_le.mp hle).2
      have hs : 0 ≤ y-x := by omega
      simp only [cone, abs_of_nonneg hs]
      omega
    have hh : cone y b y = b := by simp [cone]
    rw [show f y = min (ceiling (lo+W) y) (min (cone x a y) (cone y b y)) from rfl,
      hh, min_eq_right hD, min_eq_right hC]

private def splice (f g : ℤ → ℤ) (atPoint n : ℤ) : ℤ :=
  if n ≤ atPoint then f n else g n

private theorem splice_walk {f g : ℤ → ℤ} {p : ℤ}
    (wf : Walk f) (wg : Walk g) (he : f p = g p) :
    Walk (splice f g p) := by
  intro n
  by_cases hn : n+1 ≤ p
  · have hn' : n ≤ p := by omega
    simpa only [splice, ite_eq_left hn, ite_eq_left hn'] using wf n
  · by_cases hb : n ≤ p
    · have hp : n = p := by omega
      subst n
      simp only [splice, ite_eq_right hn, ite_eq_left hb, he]
      exact wg p
    · simpa only [splice, ite_eq_right hn, ite_eq_right hb] using wg n

private def short (d : ℤ) : ℤ := if d % 6 ≤ 3 then d % 6 else d % 6 - 6

private def Opposes (u d : ℤ) : Prop :=
  |u| ≤ d ∧ u % 6 = d % 6 ∧ |u| ≤ 3

private theorem short_spec {d : ℤ} (hd : 0 ≤ d) : Opposes (short d) d := by
  have h₁ : 0 ≤ d % 6 := Int.emod_nonneg _ (by decide)
  have h₂ : d % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  unfold Opposes short
  split <;> rw [abs_le, abs_le] <;> omega

private theorem flip_short {d : ℤ} (h : Opposes 3 d) : Opposes (-3) d := by
  norm_num [Opposes] at h ⊢
  omega

private theorem short_ne_three {d : ℤ} (h : short d ≠ 3) : |short d| ≤ 2 := by
  unfold short at *
  split at * <;> rw [abs_le] <;> omega

-- If one move has length three, choose its sign to oppose its neighbor.
private theorem paired_moves {d e : ℤ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hlong : short d = 3 ∨ short e = 3) :
    ∃ a b, Opposes a d ∧ Opposes b e ∧ |a+b| ≤ 3 := by
  rcases hlong with h | h
  · have ha := short_spec hd
    rw [h] at ha
    have hb := short_spec he
    have hbc := (abs_le.mp hb.2.2)
    by_cases hsign : 0 ≤ short e
    · exact ⟨-3, short e, flip_short ha, hb, abs_le.mpr (by constructor <;> omega)⟩
    · exact ⟨3, short e, ha, hb, abs_le.mpr (by constructor <;> omega)⟩
  · have hb := short_spec he
    rw [h] at hb
    have ha := short_spec hd
    have hac := (abs_le.mp ha.2.2)
    by_cases hsign : 0 ≤ short d
    · exact ⟨short d, -3, ha, flip_short hb, abs_le.mpr (by constructor <;> omega)⟩
    · exact ⟨short d, 3, ha, hb, abs_le.mpr (by constructor <;> omega)⟩

private theorem two_moves {d e : ℤ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∃ a b, Opposes a d ∧ Opposes b e ∧ |a+b| ≤ 4 := by
  by_cases h : short d = 3 ∨ short e = 3
  · obtain ⟨a,b,ha,hb,hab⟩ := paired_moves hd he h
    exact ⟨a,b,ha,hb,hab.trans (by decide)⟩
  · push Not at h
    have ha := abs_le.mp (short_ne_three h.1)
    have hb := abs_le.mp (short_ne_three h.2)
    exact ⟨short d, short e, short_spec hd, short_spec he,
      abs_le.mpr (by constructor <;> omega)⟩

private theorem three_moves {d e f : ℤ} (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    ∃ a b c, Opposes a d ∧ Opposes b e ∧ Opposes c f ∧ |a+b+c| ≤ 6 := by
  by_cases h : short d = 3 ∨ short e = 3
  · obtain ⟨a,b,ha,hb,hab⟩ := paired_moves hd he h
    have hc := short_spec hf
    have hbnd := abs_le.mp hc.2.2
    have habnd := abs_le.mp hab
    exact ⟨a,b,short f,ha,hb,hc,abs_le.mpr (by constructor <;> omega)⟩
  · by_cases hc : short f = 3
    · obtain ⟨b,c,hb,hc,hbc⟩ := paired_moves he hf (Or.inr hc)
      have ha := short_spec hd
      have habnd := abs_le.mp ha.2.2
      have hbcbnd := abs_le.mp hbc
      exact ⟨short d,b,c,ha,hb,hc,abs_le.mpr (by constructor <;> omega)⟩
    · push Not at h
      have ha := abs_le.mp (short_ne_three h.1)
      have hb := abs_le.mp (short_ne_three h.2)
      have hc' := abs_le.mp (short_ne_three hc)
      exact ⟨short d,short e,short f,short_spec hd,short_spec he,short_spec hf,
        abs_le.mpr (by constructor <;> omega)⟩

private def Linked (a b : ℤ × ℤ) : Prop := |b.2-a.2| ≤ b.1-a.1

-- The bridges agree at each prescribed height, so they can be spliced in increasing order.
private theorem realize_samples {ps : List (ℤ × ℤ)} {lo W : ℤ} (hW : 1 ≤ W)
    (sorted : ps.Pairwise (fun a b => a.1 ≤ b.1)) (linked : ps.IsChain Linked)
    (bounded : ∀ a ∈ ps, lo ≤ a.2 ∧ a.2 ≤ lo+W)
    (parity : ∀ a ∈ ps, a.2 % 2 = a.1 % 2) :
    ∃ f : ℤ → ℤ, Span f lo W ∧ Walk f ∧ ∀ a ∈ ps, f a.1 = a.2 := by
  induction ps with
  | nil =>
    refine ⟨ceiling (lo+W), ?_, ceiling_walk _, by simp⟩
    intro n
    unfold ceiling
    omega
  | cons a ps ih =>
    have ha := bounded a (List.mem_cons_self ..)
    have hpa := parity a (List.mem_cons_self ..)
    cases ps with
    | nil =>
      obtain ⟨f, hs, hw, hf, _⟩ :=
        bridge (x := a.1) (y := a.1) (a := a.2) (b := a.2)
          le_rfl (by simp) hpa hpa ha ha hW
      exact ⟨f,hs,hw,by simpa using hf⟩
    | cons b ps =>
      have hb : b ∈ a :: b :: ps := by simp
      obtain ⟨hab, hsorted⟩ := List.pairwise_cons.mp sorted
      obtain ⟨hl, hlinked⟩ := List.isChain_cons_cons.mp linked
      obtain ⟨f, fs, fw, fa, fb⟩ := bridge (hab b (List.mem_cons_self ..)) hl hpa
        (parity b hb) ha (bounded b hb) hW
      obtain ⟨g, gs, gw, hg⟩ := ih hsorted hlinked
        (fun z hz => bounded z (List.mem_cons_of_mem _ hz))
        (fun z hz => parity z (List.mem_cons_of_mem _ hz))
      have gb : g b.1 = b.2 := hg _ (List.mem_cons_self ..)
      refine ⟨splice f g b.1, ?_, splice_walk fw gw (fb.trans gb.symm), ?_⟩
      · intro n
        by_cases hn : n ≤ b.1
        · simpa only [splice, ite_eq_left hn] using fs n
        · simpa only [splice, ite_eq_right hn] using gs n
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · simpa only [splice, ite_eq_left (hab b (List.mem_cons_self ..))] using fa
        · have hzge : b.1 ≤ z.1 := by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact le_rfl
            · exact (List.pairwise_cons.mp hsorted).1 z hz'
          by_cases hzb : z.1 ≤ b.1
          · have he := le_antisymm hzb hzge
            calc
              splice f g b.1 z.1 = f z.1 := by simp [splice, hzb]
              _ = g z.1 := by rw [he, fb, gb]
              _ = z.2 := hg z hz
          · simpa only [splice, ite_eq_right hzb] using hg z hz

private theorem fit_samples {ps : List (ℤ × ℤ)} {lo W : ℤ} (hW : 1 ≤ W)
    (sorted : ps.Pairwise (fun a b => a.1 ≤ b.1)) (linked : ps.IsChain Linked)
    (bounded : ∀ a ∈ ps, lo ≤ a.2 ∧ a.2 ≤ lo+W)
    (residues : ∀ a ∈ ps, a.2 % 6 = a.1 % 6) :
    Fits (ps.map Prod.fst) W := by
  obtain ⟨f,hs,hw,hf⟩ := realize_samples hW sorted linked bounded
    (by intro a ha; have h := residues a ha; omega)
  refine ⟨f,lo,hs,hw,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  rw [hf a ha]
  exact residues a ha

private theorem fit_nil : Fits [] 1 := by
  exact fit_samples (ps := []) (lo := 0) (by decide) (by simp) (by simp) (by simp) (by simp)

private theorem fit_one (x : ℤ) : Fits [x] 1 := by
  exact fit_samples (ps := [(x,x)]) (lo := x) (by decide)
    (by simp) (by simp) (by simp) (by simp)

private theorem fit_two {x y : ℤ} (hxy : x ≤ y) : Fits [x,y] 3 := by
  let a := short (y-x)
  have ⟨ha, hamod, hab⟩ := short_spec (d := y-x) (by omega)
  let lo := x + min 0 a
  refine fit_samples (ps := [(x,x), (y,x+a)]) (lo := lo) (by decide) ?_ ?_ ?_ ?_
  · simpa using hxy
  · simpa [Linked, a] using ha
  · have hh := abs_le.mp hab
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro p hp
    rcases hp with rfl | rfl <;> dsimp [lo, a] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro p hp
    rcases hp with rfl | rfl
    · rfl
    · change (x+a)%6 = y%6
      dsimp [a]
      omega

private theorem fit_three {x y z : ℤ} (hxy : x ≤ y) (hyz : y ≤ z) : Fits [x,y,z] 4 := by
  obtain ⟨a,b,ha,hb,hab⟩ := two_moves (d := y-x) (e := z-y) (by omega) (by omega)
  obtain ⟨hda,hma,hba⟩ := ha
  obtain ⟨hdb,hmb,hbb⟩ := hb
  let lo := x + min 0 (min a (a+b))
  refine fit_samples (ps := [(x,x), (y,x+a), (z,x+a+b)]) (lo := lo)
    (by decide) ?_ ?_ ?_ ?_
  · simp [hxy,hyz,hxy.trans hyz]
  · simpa [Linked, add_sub_cancel_left] using And.intro hda hdb
  · have h₁ := abs_le.mp hba
    have h₂ := abs_le.mp hbb
    have h₃ := abs_le.mp hab
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro p hp
    rcases hp with rfl | rfl | rfl <;> dsimp [lo] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro p hp
    rcases hp with rfl | rfl | rfl <;> dsimp <;> omega

private theorem fit_four {x y z w : ℤ} (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w) :
    Fits [x,y,z,w] 6 := by
  obtain ⟨a,b,c,ha,hb,hc,habc⟩ :=
    three_moves (d := y-x) (e := z-y) (f := w-z) (by omega) (by omega) (by omega)
  obtain ⟨hda,hma,hba⟩ := ha
  obtain ⟨hdb,hmb,hbb⟩ := hb
  obtain ⟨hdc,hmc,hbc⟩ := hc
  let lo := x + min 0 (min a (min (a+b) (a+b+c)))
  refine fit_samples (ps := [(x,x), (y,x+a), (z,x+a+b), (w,x+a+b+c)]) (lo := lo)
    (by decide) ?_ ?_ ?_ ?_
  · simp [hxy,hyz,hzw,hxy.trans hyz,hyz.trans hzw,(hxy.trans hyz).trans hzw]
  · simpa [Linked, add_sub_cancel_left] using And.intro hda (And.intro hdb hdc)
  · have h₁ := abs_le.mp hba
    have h₂ := abs_le.mp hbb
    have h₃ := abs_le.mp hbc
    have h₄ := abs_le.mp habc
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl <;> dsimp [lo] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl <;> dsimp <;> omega

-- Translate the second walk by a multiple of six to meet the first at the shared pin.
private theorem combine_fits {x y z : ℤ} {zs : List ℤ} {W : ℤ}
    (hx : x ≤ z) (hy : y ≤ z) (hzs : ∀ t ∈ zs, z ≤ t)
    (left : Fits [x,y,z] 4) (right : Fits (z :: zs) W) :
    Fits (x :: y :: z :: zs) (4+W) := by
  obtain ⟨f,l₁,hf,wf,rf⟩ := left
  obtain ⟨g,l₂,hg,wg,rg⟩ := right
  let offset := f z - g z
  let g' (n : ℤ) := g n + offset
  have he : f z = g' z := by dsimp [g',offset]; omega
  have ha := rf z (by simp)
  have hb := rg z (by simp)
  have wg' : Walk g' := by
    intro n
    have h : g' (n+1) - g' n = g (n+1)-g n := by dsimp [g']; omega
    rw [h]
    exact wg n
  let lo := min l₁ (l₂+offset)
  obtain ⟨fl,fu⟩ := hf z
  obtain ⟨gl,gu⟩ := hg z
  refine ⟨splice f g' z, lo, ?_, splice_walk wf wg' he, ?_⟩
  · intro n
    obtain ⟨l,u⟩ := hf n
    obtain ⟨l',u'⟩ := hg n
    dsimp only [lo, splice, g']
    split <;> dsimp [offset] <;> omega
  · intro n hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | rfl | rfl | hn
    · simpa only [splice, ite_eq_left hx] using rf n (by simp)
    · simpa only [splice, ite_eq_left hy] using rf n (by simp)
    · simpa only [splice, ite_eq_left le_rfl] using ha
    · by_cases hi : n ≤ z
      · have hh : n = z := le_antisymm hi (hzs n hn)
        subst n
        simpa only [splice, ite_eq_left le_rfl] using ha
      · have hh := rg n (List.mem_cons_of_mem _ hn)
        simp only [splice, ite_eq_right hi, g', offset]
        omega

private theorem fit_sorted (rs : List ℤ) (hs : rs.Pairwise (· ≤ ·)) :
    Fits rs (cap rs.length) := by
  match rs with
  | [] => simpa [cap] using fit_nil
  | [x] => simpa [cap] using fit_one x
  | [x,y] =>
    have hxy := (List.pairwise_cons.mp hs).1 y (by simp)
    simpa [cap] using fit_two hxy
  | [x,y,z] =>
    obtain ⟨hx, htail⟩ := List.pairwise_cons.mp hs
    have hxy := hx y (by simp)
    have hyz := (List.pairwise_cons.mp htail).1 z (by simp)
    simpa [cap] using fit_three hxy hyz
  | [x,y,z,w] =>
    obtain ⟨hx, htail⟩ := List.pairwise_cons.mp hs
    obtain ⟨hy, htail⟩ := List.pairwise_cons.mp htail
    have hzw := (List.pairwise_cons.mp htail).1 w (by simp)
    simpa [cap] using fit_four (hx y (by simp)) (hy z (by simp)) hzw
  | x :: y :: z :: w :: v :: rs =>
    obtain ⟨hx, htail⟩ := List.pairwise_cons.mp hs
    obtain ⟨hy, htail⟩ := List.pairwise_cons.mp htail
    have hxy := hx y (by simp)
    have hxz := hx z (by simp)
    have hyz := hy z (by simp)
    have hz := (List.pairwise_cons.mp htail).1
    have hr := fit_sorted (z :: w :: v :: rs) htail
    have comb := combine_fits hxz hyz hz (fit_three hxy hyz) hr
    convert comb using 1
    simp only [List.length_cons, cap]
    split_ifs <;> omega
termination_by rs.length
decreasing_by simp

private theorem covers_of_cap_le {k B : ℕ} (hB : cap k ≤ B) : Covers k B := by
  intro d s p L h
  obtain ⟨c, proper, listed⟩ := h
  obtain ⟨g, residue, step⟩ := grid_lift d s c proper
  let pins := List.ofFn (fun i => g (p i))
  let sorted := pins.mergeSort (fun a b => decide (a ≤ b))
  have perm : sorted.Perm pins := List.mergeSort_perm _ _
  have hs : sorted.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have nk : sorted.length = k := perm.length_eq.trans List.length_ofFn
  obtain ⟨f,lo,span,walk,resPres⟩ := fit_sorted sorted hs
  rw [nk] at span
  refine ⟨f ∘ g, lo, ?_, ?_, ?_⟩
  · intro x
    have hh := span (g x)
    change lo ≤ f (g x) ∧ f (g x) ≤ lo + (B : ℤ)
    have hB' : (cap k : ℤ) ≤ B := by exact_mod_cast hB
    omega
  · intro x y he
    have hxy := step x y he
    obtain ⟨ha | ha, _⟩ := colorStep_spec _ _ (proper x y he)
    · rw [ha] at hxy
      have hw := walk (g x)
      change (f (g x) - f (g y)).natAbs = 1
      rw [hxy]
      omega
    · rw [ha] at hxy
      have hh : g y + 1 = g x := by omega
      have hw := walk (g y)
      rw [hh] at hw
      exact hw
  · intro i
    refine ⟨c (p i), ?_, listed i⟩
    have hi : g (p i) ∈ sorted := perm.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have h6 := resPres (g (p i)) hi
    have h3 := residue (p i)
    change ((c (p i)).val : ℤ) = f (g (p i)) % 3
    omega

end PEqualNP.Outside.L_lib_1661

theorem PEqualNP.Outside.L_lib_1661 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let V := fun (d : Nat) (s : Fin d → Nat) => (j : Fin d) → Fin (s j + 1)
  let dist := fun {d : Nat} {s : Fin d → Nat} (x y : V d s) =>
    ∑ j : Fin d, Nat.dist (x j).val (y j).val
  let cap := fun k : Nat => if k ≤ 1 then 1 else if k = 2 then 3 else 2*(k-1)
  let realizes := fun {d k : Nat} {s : Fin d → Nat} (p : Fin k → V d s)
      (L : Fin k → Fin 3 → Bool) (c : V d s → Fin 3) =>
    (∀ x y, dist x y = 1 → c x ≠ c y) ∧ ∀ i, L i (c (p i)) = true
  let covers := fun (k B : Nat) => ∀ (d : Nat) (s : Fin d → Nat)
      (p : Fin k → V d s) (L : Fin k → Fin 3 → Bool),
      (∃ c, realizes p L c) →
      ∃ (g : V d s → Int) (lo : Int),
        (∀ x, lo ≤ g x ∧ g x ≤ lo + (B : Int)) ∧
        (∀ x y, dist x y = 1 → (g x - g y).natAbs = 1) ∧
        ∀ i, ∃ a : Fin 3, (a.val : Int) = g (p i) % 3 ∧ L i a = true
  ∀ k B : Nat, covers k B ↔ cap k ≤ B
  ) := by
  dsimp only
  intro k B
  have h : PEqualNP.Outside.L_lib_1661.Covers k B ↔ PEqualNP.Outside.L_lib_1661.cap k ≤ B :=
    ⟨PEqualNP.Outside.L_lib_1661.cap_le_of_covers, PEqualNP.Outside.L_lib_1661.covers_of_cap_le⟩
  simp only [PEqualNP.Outside.L_lib_1661.Covers, PEqualNP.Outside.L_lib_1661.gridDist,
    PEqualNP.Outside.L_lib_1661.Box, PEqualNP.Outside.L_lib_1661.cap] at h
  by_cases hk : k ≤ 1
  · simpa only [ite_eq_left hk] using h
  · by_cases htwo : k = 2
    · simpa only [ite_eq_right hk, ite_eq_left htwo] using h
    · simpa only [ite_eq_right hk, ite_eq_right htwo] using h
