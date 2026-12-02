import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6528_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 5, 6, 9, 12, 19, 20, 24, 31, 36, 47, 48, 55, 59, 61]

def tbl : List (Nat × Nat × Nat) := [(0, 5, 1), (0, 6, 4), (0, 9, 1), (0, 12, 4), (0, 19, 1), (0, 20, 4), (0, 24, 8), (0, 31, 1), (0, 36, 4), (0, 47, 1), (0, 48, 16), (0, 55, 1), (0, 59, 1), (0, 61, 1), (5, 0, 1), (5, 6, 4), (5, 9, 1), (5, 12, 4), (5, 19, 1), (5, 20, 4), (5, 24, 1), (5, 31, 7), (5, 36, 4), (5, 47, 7), (5, 48, 1), (5, 55, 7), (5, 59, 1), (5, 61, 13), (6, 0, 4), (6, 5, 4), (6, 9, 1), (6, 12, 4), (6, 19, 3), (6, 20, 4), (6, 24, 4), (6, 31, 7), (6, 36, 4), (6, 47, 7), (6, 48, 4), (6, 55, 7), (6, 59, 3), (6, 61, 4), (9, 0, 1), (9, 5, 1), (9, 6, 1), (9, 12, 8), (9, 19, 1), (9, 20, 1), (9, 24, 8), (9, 31, 13), (9, 36, 1), (9, 47, 13), (9, 48, 1), (9, 55, 1), (9, 59, 25), (9, 61, 13), (12, 0, 4), (12, 5, 4), (12, 6, 4), (12, 9, 8), (12, 19, 1), (12, 20, 4), (12, 24, 8), (12, 31, 13), (12, 36, 4), (12, 47, 13), (12, 48, 4), (12, 55, 4), (12, 59, 8), (12, 61, 13), (19, 0, 1), (19, 5, 1), (19, 6, 3), (19, 9, 1), (19, 12, 1), (19, 20, 16), (19, 24, 16), (19, 31, 23), (19, 36, 1), (19, 47, 3), (19, 48, 16), (19, 55, 23), (19, 59, 27), (19, 61, 17), (20, 0, 4), (20, 5, 4), (20, 6, 4), (20, 9, 1), (20, 12, 4), (20, 19, 16), (20, 24, 16), (20, 31, 23), (20, 36, 4), (20, 47, 4), (20, 48, 16), (20, 55, 23), (20, 59, 16), (20, 61, 29), (24, 0, 8), (24, 5, 1), (24, 6, 4), (24, 9, 8), (24, 12, 8), (24, 19, 16), (24, 20, 16), (24, 31, 25), (24, 36, 4), (24, 47, 8), (24, 48, 16), (24, 55, 16), (24, 59, 25), (24, 61, 25), (31, 0, 1), (31, 5, 7), (31, 6, 7), (31, 9, 13), (31, 12, 13), (31, 19, 23), (31, 20, 23), (31, 24, 25), (31, 36, 4), (31, 47, 63), (31, 48, 16), (31, 55, 23), (31, 59, 27), (31, 61, 29), (36, 0, 4), (36, 5, 4), (36, 6, 4), (36, 9, 1), (36, 12, 4), (36, 19, 1), (36, 20, 4), (36, 24, 4), (36, 31, 4), (36, 47, 37), (36, 48, 32), (36, 55, 37), (36, 59, 32), (36, 61, 37), (47, 0, 1), (47, 5, 7), (47, 6, 7), (47, 9, 13), (47, 12, 13), (47, 19, 3), (47, 20, 4), (47, 24, 8), (47, 31, 63), (47, 36, 37), (47, 48, 32), (47, 55, 63), (47, 59, 63), (47, 61, 45), (48, 0, 16), (48, 5, 1), (48, 6, 4), (48, 9, 1), (48, 12, 4), (48, 19, 16), (48, 20, 16), (48, 24, 16), (48, 31, 16), (48, 36, 32), (48, 47, 32), (48, 55, 49), (48, 59, 49), (48, 61, 49), (55, 0, 1), (55, 5, 7), (55, 6, 7), (55, 9, 1), (55, 12, 4), (55, 19, 23), (55, 20, 23), (55, 24, 16), (55, 31, 23), (55, 36, 37), (55, 47, 63), (55, 48, 49), (55, 59, 63), (55, 61, 63), (59, 0, 1), (59, 5, 1), (59, 6, 3), (59, 9, 25), (59, 12, 8), (59, 19, 27), (59, 20, 16), (59, 24, 25), (59, 31, 27), (59, 36, 32), (59, 47, 63), (59, 48, 49), (59, 55, 63), (59, 61, 63), (61, 0, 1), (61, 5, 13), (61, 6, 4), (61, 9, 13), (61, 12, 13), (61, 19, 17), (61, 20, 29), (61, 24, 25), (61, 31, 29), (61, 36, 37), (61, 47, 45), (61, 48, 49), (61, 55, 63), (61, 59, 63)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((3581730405 : Nat) + (1006209168 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((3581730405 : Nat) + (1006209168 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
    ∀ i : Fin 6, pt (w p q) i = pt p i ∨ pt (w p q) i = pt q i := by
  decide +kernel

theorem pts_card : pts.toFinset.card = 15 := by decide +kernel

theorem span (c : Fin 6 → Fin 3) (x y z : Fin 6 → Bool) (hz : ∀ i, z i = x i ∨ z i = y i)
    (hx : ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0))
    (hy : ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if y i then 1 else 0)) :
    ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if z i then 1 else 0) := by
  intro i
  rcases hz i with h | h <;> rw [h]
  · exact hx i
  · exact hy i

end PEqualNP.Outside.L_lib_6528_aux

open PEqualNP.Outside.L_lib_6528_aux in
theorem PEqualNP.Outside.L_lib_6528 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3581730405 : Nat) + (1006209168 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  dsimp only
  rintro ⟨cover, hcard, h⟩
  have hc : ∀ p : Nat, ∃ c : Fin 6 → Fin 3, p ∈ pts →
      c ∈ cover ∧ ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if pt p i then 1 else 0) := by
    intro p
    by_cases hp : p ∈ pts
    · obtain ⟨c, hc1, hc2⟩ := (h (pt p)).mp (pts_on p hp)
      exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
    · exact ⟨fun _ => 2, fun h' => absurd h' hp⟩
  choose g hg using hc
  have hle : pts.toFinset.card ≤ cover.card := by
    apply Finset.card_le_card_of_injOn g
    · intro p hp
      exact (hg p (List.mem_toFinset.mp hp)).1
    · intro p hp q hq hpq
      by_contra hne
      have hp' := List.mem_toFinset.mp hp
      have hq' := List.mem_toFinset.mp hq
      obtain ⟨hoff, hz⟩ := pts_sep p hp' q hq' hne
      have hcov := span (g p) (pt p) (pt q) (pt (w p q)) hz (hg p hp').2 (by rw [hpq]; exact (hg q hq').2)
      have hon := (h (pt (w p q))).mpr ⟨g p, (hg p hp').1, hcov⟩
      rw [hoff] at hon
      exact Bool.false_ne_true hon
  rw [pts_card] at hle
  omega
