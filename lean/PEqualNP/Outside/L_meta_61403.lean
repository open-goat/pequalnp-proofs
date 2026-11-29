import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61403

abbrev Cell := Fin 5 × Fin 5
abbrev Gt := Set Cell × Set Cell × Bool

def out (g : Gt) : Set Cell := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def nx (A : Set (Set Cell)) (g : Gt) : Set (Set Cell) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = out g}

def Up (L : List (Set Cell)) (x y : Cell) : Prop := ∀ u ∈ L, x ∈ u → y ∈ u

theorem out_up (g : Gt) (x y : Cell) (h1 : x ∈ g.1 → y ∈ g.1) (h2 : x ∈ g.2.1 → y ∈ g.2.1) :
    x ∈ out g → y ∈ out g := by
  unfold out
  split
  · exact fun h => ⟨h1 h.1, h2 h.2⟩
  · rintro (h | h)
    · exact Or.inl (h1 h)
    · exact Or.inr (h2 h)

theorem back (gs : List Gt) : ∀ (A : Set (Set Cell)) (L : List (Set Cell)),
    (∀ u ∈ L, u ∈ gs.foldl nx A) →
    ∃ K : List (Set Cell), K.length ≤ L.length + gs.length ∧ (∀ u ∈ K, u ∈ A) ∧
      ∀ x y, Up K x y → Up L x y := by
  classical
  induction gs with
  | nil => intro A L h; exact ⟨L, by simp, h, fun _ _ h => h⟩
  | cons g gs ih =>
    intro A L h
    obtain ⟨K, hlen, hK, hup⟩ := ih (nx A g) L h
    by_cases hall : ∀ u ∈ K, u ∈ A
    · exact ⟨K, by simp only [List.length_cons]; omega, hall, hup⟩
    · have key : ∀ u ∈ K, u ∉ A → g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = out g := by
        intro u hu hn
        rcases hK u hu with h' | h'
        · exact absurd h' hn
        · exact h'
      have ex : ∃ t ∈ K, t ∉ A := by
        by_contra hno
        exact hall (fun u hu => by_contra (fun hn => hno ⟨u, hu, hn⟩))
      obtain ⟨t, ht, htA⟩ := ex
      have hlt : (K.filter (fun u => decide (u ∈ A))).length < K.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨t, ht, by simpa using htA⟩
      obtain ⟨ha, hb, -⟩ := key t ht htA
      refine ⟨g.1 :: g.2.1 :: K.filter (fun u => decide (u ∈ A)), ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro u hu
        simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hu
        rcases hu with rfl | rfl | ⟨_, h⟩
        · exact ha
        · exact hb
        · exact h
      · intro x y hU
        apply hup
        intro u hu hx
        by_cases huA : u ∈ A
        · exact hU u (by simp [hu, huA]) hx
        · obtain ⟨-, -, rfl⟩ := key u hu huA
          exact out_up g x y (hU g.1 (by simp)) (hU g.2.1 (by simp)) hx

def srcs : Set (Set Cell) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def Mono (r : List (Set (Fin 5))) (i j : Fin 5) : Prop := ∀ a ∈ r, i ∈ a → j ∈ a

theorem split (K : List (Set Cell)) (hK : ∀ u ∈ K, u ∈ srcs) :
    ∃ r c : List (Set (Fin 5)), r.length + c.length = K.length ∧
      (∀ i j k, Mono r i j → Up K (i, k) (j, k)) ∧ (∀ i j k, Mono c i j → Up K (k, i) (k, j)) := by
  induction K with
  | nil => exact ⟨[], [], rfl, fun _ _ _ _ u hu => by simp at hu, fun _ _ _ _ u hu => by simp at hu⟩
  | cons u K ih =>
    obtain ⟨r, c, hl, hr, hc⟩ := ih (fun v hv => hK v (List.mem_cons_of_mem _ hv))
    rcases hK u List.mem_cons_self with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨a :: r, c, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro i j k hm v hv hx
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hm a List.mem_cons_self hx
        · exact hr i j k (fun b hb => hm b (List.mem_cons_of_mem _ hb)) v hv hx
      · intro i j k hm v hv hx
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hx
        · exact hc i j k hm v hv hx
    · refine ⟨r, a :: c, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro i j k hm v hv hx
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hx
        · exact hr i j k hm v hv hx
      · intro i j k hm v hv hx
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hm a List.mem_cons_self hx
        · exact hc i j k (fun b hb => hm b (List.mem_cons_of_mem _ hb)) v hv hx

abbrev B3 := Bool × Bool × Bool

def lq (p q : B3) : Bool := (!p.1 || q.1) && (!p.2.1 || q.2.1) && (!p.2.2 || q.2.2)

set_option maxRecDepth 10000 in
theorem four : ∀ a b c d : B3, ∃ i j : Fin 4, i ≠ j ∧ lq (![a, b, c, d] i) (![a, b, c, d] j) = true := by
  decide +kernel

theorem imp_of (x y : Bool) (h : (!x || y) = true) : x = true → y = true := by
  cases x <;> cases y <;> simp_all

theorem pinch (r : List (Set (Fin 5))) (hr : r.length ≤ 3) (q : Fin 4 → Fin 5) :
    ∃ i j : Fin 4, i ≠ j ∧ Mono r (q i) (q j) := by
  classical
  let f : Fin 4 → Nat → Bool := fun i k => decide (q i ∈ r.getD k ∅)
  let v : Fin 4 → B3 := fun i => (f i 0, f i 1, f i 2)
  obtain ⟨i, j, hij, h⟩ := four (v 0) (v 1) (v 2) (v 3)
  have hv : ∀ i : Fin 4, ![v 0, v 1, v 2, v 3] i = v i := by intro i; fin_cases i <;> rfl
  rw [hv, hv] at h
  simp only [lq, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have key : ∀ k < 3, f i k = true → f j k = true := by
    intro k hk3
    interval_cases k
    · exact imp_of _ _ h0
    · exact imp_of _ _ h1
    · exact imp_of _ _ h2
  refine ⟨i, j, hij, ?_⟩
  intro a ha hi
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  have := key k (by omega) (by simp [f, hk, hi])
  simpa [f, hk] using this

def tgt : Set Cell := {p | Nat.testBit 28094691 (5 * p.1.val + p.2.val) = true}
def rq : Fin 4 → Fin 5 := ![0, 2, 3, 4]
def cq : Fin 4 → Fin 5 := ![0, 1, 2, 3]

theorem rsep : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    Nat.testBit 28094691 (5 * (rq i).val + k.val) = true ∧ Nat.testBit 28094691 (5 * (rq j).val + k.val) = false := by
  decide +kernel

theorem csep : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    Nat.testBit 28094691 (5 * k.val + (cq i).val) = true ∧ Nat.testBit 28094691 (5 * k.val + (cq j).val) = false := by
  decide +kernel

theorem need (gs : List Gt) (hit : tgt ∈ gs.foldl nx srcs) : 7 ≤ gs.length := by
  obtain ⟨K, hK, hsrc, hup⟩ := back gs srcs [tgt] (by simpa using hit)
  obtain ⟨r, c, hl, hr, hc⟩ := split K hsrc
  simp only [List.length_singleton] at hK
  have rr : 4 ≤ r.length := by
    by_contra hlt
    obtain ⟨i, j, hij, hm⟩ := pinch r (by omega) rq
    obtain ⟨k, h1, h2⟩ := rsep i j hij
    have h3 := hup (rq i, k) (rq j, k) (hr _ _ k hm) tgt (by simp) h1
    have h4 : Nat.testBit 28094691 (5 * (rq j).val + k.val) = true := h3
    rw [h2] at h4
    exact Bool.false_ne_true h4
  have cc : 4 ≤ c.length := by
    by_contra hlt
    obtain ⟨i, j, hij, hm⟩ := pinch c (by omega) cq
    obtain ⟨k, h1, h2⟩ := csep i j hij
    have h3 := hup (k, cq i) (k, cq j) (hc _ _ k hm) tgt (by simp) h1
    have h4 : Nat.testBit 28094691 (5 * k.val + (cq j).val) = true := h3
    rw [h2] at h4
    exact Bool.false_ne_true h4
  omega

end PEqualNP.Outside.L_meta_61403

theorem PEqualNP.Outside.L_meta_61403 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 28094691 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hle, hit⟩
  have hn := PEqualNP.Outside.L_meta_61403.need gs hit
  omega
