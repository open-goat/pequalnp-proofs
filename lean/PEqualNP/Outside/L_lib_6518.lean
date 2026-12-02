import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6518_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [3, 5, 6, 10, 12, 15, 24, 29, 30, 33, 46, 48, 55, 58, 60]

def tbl : List (Nat × Nat × Nat) := [(3, 5, 1), (3, 6, 2), (3, 10, 2), (3, 12, 1), (3, 15, 7), (3, 24, 1), (3, 29, 1), (3, 30, 2), (3, 33, 1), (3, 46, 2), (3, 48, 1), (3, 55, 7), (3, 58, 2), (3, 60, 1), (5, 3, 1), (5, 6, 7), (5, 10, 1), (5, 12, 13), (5, 15, 7), (5, 24, 1), (5, 29, 13), (5, 30, 7), (5, 33, 1), (5, 46, 7), (5, 48, 1), (5, 55, 7), (5, 58, 1), (5, 60, 13), (6, 3, 2), (6, 5, 7), (6, 10, 2), (6, 12, 14), (6, 15, 7), (6, 24, 2), (6, 29, 7), (6, 30, 14), (6, 33, 1), (6, 46, 14), (6, 48, 2), (6, 55, 7), (6, 58, 2), (6, 60, 14), (10, 3, 2), (10, 5, 1), (10, 6, 2), (10, 12, 14), (10, 15, 11), (10, 24, 26), (10, 29, 9), (10, 30, 14), (10, 33, 1), (10, 46, 14), (10, 48, 2), (10, 55, 2), (10, 58, 26), (10, 60, 14), (12, 3, 1), (12, 5, 13), (12, 6, 14), (12, 10, 14), (12, 15, 13), (12, 24, 28), (12, 29, 13), (12, 30, 14), (12, 33, 1), (12, 46, 14), (12, 48, 28), (12, 55, 7), (12, 58, 14), (12, 60, 28), (15, 3, 7), (15, 5, 7), (15, 6, 7), (15, 10, 11), (15, 12, 13), (15, 24, 9), (15, 29, 13), (15, 30, 14), (15, 33, 1), (15, 46, 14), (15, 48, 1), (15, 55, 7), (15, 58, 11), (15, 60, 13), (24, 3, 1), (24, 5, 1), (24, 6, 2), (24, 10, 26), (24, 12, 28), (24, 15, 9), (24, 29, 28), (24, 30, 26), (24, 33, 1), (24, 46, 14), (24, 48, 56), (24, 55, 18), (24, 58, 26), (24, 60, 28), (29, 3, 1), (29, 5, 13), (29, 6, 7), (29, 10, 9), (29, 12, 13), (29, 15, 13), (29, 24, 28), (29, 30, 28), (29, 33, 1), (29, 46, 13), (29, 48, 28), (29, 55, 23), (29, 58, 26), (29, 60, 28), (30, 3, 2), (30, 5, 7), (30, 6, 14), (30, 10, 14), (30, 12, 14), (30, 15, 14), (30, 24, 26), (30, 29, 28), (30, 33, 1), (30, 46, 14), (30, 48, 18), (30, 55, 23), (30, 58, 26), (30, 60, 28), (33, 3, 1), (33, 5, 1), (33, 6, 1), (33, 10, 1), (33, 12, 1), (33, 15, 1), (33, 24, 1), (33, 29, 1), (33, 30, 1), (33, 46, 32), (33, 48, 32), (33, 55, 37), (33, 58, 32), (33, 60, 32), (46, 3, 2), (46, 5, 7), (46, 6, 14), (46, 10, 14), (46, 12, 14), (46, 15, 14), (46, 24, 14), (46, 29, 13), (46, 30, 14), (46, 33, 32), (46, 48, 32), (46, 55, 39), (46, 58, 42), (46, 60, 62), (48, 3, 1), (48, 5, 1), (48, 6, 2), (48, 10, 2), (48, 12, 28), (48, 15, 1), (48, 24, 56), (48, 29, 28), (48, 30, 18), (48, 33, 32), (48, 46, 32), (48, 55, 50), (48, 58, 50), (48, 60, 52), (55, 3, 7), (55, 5, 7), (55, 6, 7), (55, 10, 2), (55, 12, 7), (55, 15, 7), (55, 24, 18), (55, 29, 23), (55, 30, 23), (55, 33, 37), (55, 46, 39), (55, 48, 50), (55, 58, 50), (55, 60, 52), (58, 3, 2), (58, 5, 1), (58, 6, 2), (58, 10, 26), (58, 12, 14), (58, 15, 11), (58, 24, 26), (58, 29, 26), (58, 30, 26), (58, 33, 32), (58, 46, 42), (58, 48, 50), (58, 55, 50), (58, 60, 56), (60, 3, 1), (60, 5, 13), (60, 6, 14), (60, 10, 14), (60, 12, 28), (60, 15, 13), (60, 24, 28), (60, 29, 28), (60, 30, 28), (60, 33, 32), (60, 46, 62), (60, 48, 52), (60, 55, 52), (60, 58, 56)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((3816002937 : Nat) + (887836762 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((3816002937 : Nat) + (887836762 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6518_aux

open PEqualNP.Outside.L_lib_6518_aux in
theorem PEqualNP.Outside.L_lib_6518 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3816002937 : Nat) + (887836762 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
