import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27381_aux

def free (m : ℕ) (nb : List ℕ) : Bool := nb.all fun u => !m.testBit u

def dead : List (ℕ × List ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | p :: vs, m0, m1, m2 =>
      (!free m0 p.2 || dead vs (m0 ||| 2 ^ p.1) m1 m2) &&
      (!free m1 p.2 || dead vs m0 (m1 ||| 2 ^ p.1) m2) &&
      (!free m2 p.2 || dead vs m0 m1 (m2 ||| 2 ^ p.1))

def valid (E : List (ℕ × ℕ)) (vs : List (ℕ × List ℕ)) : Bool :=
  vs.all fun p => p.2.all fun u => E.contains (p.1, u) || E.contains (u, p.1)

theorem step (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) (hc : ∀ e ∈ E, col e.1 ≠ col e.2) (v : ℕ) (nb : List ℕ)
    (hnb : (nb.all fun u => E.contains (v, u) || E.contains (u, v)) = true) (m : ℕ) (c : Fin 3)
    (hm : ∀ i, m.testBit i = true → col i = c) (hv : col v = c) :
    free m nb = true ∧ ∀ i, (m ||| 2 ^ v).testBit i = true → col i = c := by
  constructor
  · unfold free
    rw [List.all_eq_true]
    intro u hu
    by_contra hb
    have hb' : m.testBit u = true := by simpa using hb
    have hcu := hm u hb'
    have hadj := List.all_eq_true.mp hnb u hu
    rw [Bool.or_eq_true] at hadj
    rcases hadj with h1 | h1
    · exact hc (v, u) (by simpa using h1) (hv.trans hcu.symm)
    · exact hc (u, v) (by simpa using h1) (hcu.trans hv.symm)
  · intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hm i hi
    · rw [Nat.testBit_two_pow] at hi
      have hvi : v = i := by simpa using hi
      subst hvi
      exact hv

theorem sound (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) (hc : ∀ e ∈ E, col e.1 ≠ col e.2) :
    ∀ (vs : List (ℕ × List ℕ)) (m0 m1 m2 : ℕ), valid E vs = true →
      (∀ i, m0.testBit i = true → col i = 0) → (∀ i, m1.testBit i = true → col i = 1) →
      (∀ i, m2.testBit i = true → col i = 2) → dead vs m0 m1 m2 = false := by
  intro vs
  induction vs with
  | nil => intros; rfl
  | cons p vs ih =>
    intro m0 m1 m2 hv h0 h1 h2
    unfold valid at hv
    rw [List.all_cons, Bool.and_eq_true] at hv
    have h3 : col p.1 = 0 ∨ col p.1 = 1 ∨ col p.1 = 2 := by
      generalize col p.1 = x
      revert x
      decide
    rcases h3 with h | h | h
    · obtain ⟨hf, hm⟩ := step E col hc p.1 p.2 hv.1 m0 0 h0 h
      have hd := ih (m0 ||| 2 ^ p.1) m1 m2 hv.2 hm h1 h2
      simp [dead, hf, hd]
    · obtain ⟨hf, hm⟩ := step E col hc p.1 p.2 hv.1 m1 1 h1 h
      have hd := ih m0 (m1 ||| 2 ^ p.1) m2 hv.2 h0 hm h2
      simp [dead, hf, hd]
    · obtain ⟨hf, hm⟩ := step E col hc p.1 p.2 hv.1 m2 2 h2 h
      have hd := ih m0 m1 (m2 ||| 2 ^ p.1) hv.2 h0 h1 hm
      simp [dead, hf, hd]

def vs : List (ℕ × List ℕ) :=
  [(0, []), (8, [0]), (12, [8]), (27, [8]), (18, [0, 27]), (7, [12, 27]), (17, [7]), (1, [12, 17]), (20, [1, 27]), (31, [17, 18, 20]), (25, [7, 20]), (6, [1, 25]), (29, [17, 25]), (2, [29, 31]), (5, [6, 12]), (14, [2, 18]), (19, [6, 29]), (26, [0, 14]), (22, [5, 8]), (4, [5, 19]), (9, [2, 19]), (13, [4, 22]), (30, [0, 22]), (3, [4, 9]), (21, [9, 14]), (15, [3, 13]), (28, [12, 15, 17]), (16, [26, 30]), (23, [15, 16]), (10, [3, 21, 23]), (24, [21, 23, 26]), (11, [13, 23, 30])]

end PEqualNP.Outside.L_lib_27381_aux

theorem PEqualNP.Outside.L_lib_27381 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 18), (0, 26), (0, 30), (1, 6), (1, 12), (1, 17), (1, 20), (2, 9), (2, 14), (2, 29), (2, 31), (3, 4), (3, 9), (3, 10), (3, 15), (4, 5), (4, 13), (4, 19), (5, 6), (5, 12), (5, 22), (6, 19), (6, 25), (7, 12), (7, 17), (7, 25), (7, 27), (8, 12), (8, 22), (8, 27), (9, 19), (9, 21), (10, 21), (10, 23), (11, 13), (11, 23), (11, 30), (12, 28), (13, 15), (13, 22), (14, 18), (14, 21), (14, 26), (15, 23), (15, 28), (16, 23), (16, 26), (16, 30), (17, 28), (17, 29), (17, 31), (18, 27), (18, 31), (19, 29), (20, 25), (20, 27), (20, 31), (21, 24), (22, 30), (23, 24), (24, 26), (25, 29)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have hd : PEqualNP.Outside.L_lib_27381_aux.dead PEqualNP.Outside.L_lib_27381_aux.vs 0 0 0 = true := by decide +kernel
  have hs := PEqualNP.Outside.L_lib_27381_aux.sound _ col h PEqualNP.Outside.L_lib_27381_aux.vs 0 0 0 (by decide +kernel)
    (fun i hi => by simp at hi) (fun i hi => by simp at hi) (fun i hi => by simp at hi)
  rw [hd] at hs
  exact Bool.noConfusion hs
