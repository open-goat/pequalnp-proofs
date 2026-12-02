import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6324_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [1, 4, 7, 8, 19, 22, 25, 35, 37, 42, 47, 50, 56, 61, 62]

def tbl : List (Nat × Nat × Nat) := [(1, 4, 0), (1, 7, 3), (1, 8, 0), (1, 19, 3), (1, 22, 0), (1, 25, 9), (1, 35, 3), (1, 37, 5), (1, 42, 0), (1, 47, 3), (1, 50, 0), (1, 56, 0), (1, 61, 5), (1, 62, 0), (4, 1, 0), (4, 7, 5), (4, 8, 0), (4, 19, 0), (4, 22, 6), (4, 25, 0), (4, 35, 0), (4, 37, 5), (4, 42, 0), (4, 47, 5), (4, 50, 0), (4, 56, 0), (4, 61, 5), (4, 62, 6), (7, 1, 3), (7, 4, 5), (7, 8, 0), (7, 19, 3), (7, 22, 6), (7, 25, 3), (7, 35, 3), (7, 37, 5), (7, 42, 2), (7, 47, 39), (7, 50, 2), (7, 56, 0), (7, 61, 5), (7, 62, 6), (8, 1, 0), (8, 4, 0), (8, 7, 0), (8, 19, 0), (8, 22, 0), (8, 25, 9), (8, 35, 0), (8, 37, 0), (8, 42, 40), (8, 47, 9), (8, 50, 0), (8, 56, 40), (8, 61, 9), (8, 62, 26), (19, 1, 3), (19, 4, 0), (19, 7, 3), (19, 8, 0), (19, 22, 18), (19, 25, 27), (19, 35, 3), (19, 37, 3), (19, 42, 2), (19, 47, 3), (19, 50, 18), (19, 56, 16), (19, 61, 27), (19, 62, 18), (22, 1, 0), (22, 4, 6), (22, 7, 6), (22, 8, 0), (22, 19, 18), (22, 25, 16), (22, 35, 2), (22, 37, 5), (22, 42, 2), (22, 47, 6), (22, 50, 18), (22, 56, 16), (22, 61, 28), (22, 62, 30), (25, 1, 9), (25, 4, 0), (25, 7, 3), (25, 8, 9), (25, 19, 27), (25, 22, 16), (25, 35, 3), (25, 37, 5), (25, 42, 9), (25, 47, 9), (25, 50, 16), (25, 56, 57), (25, 61, 57), (25, 62, 26), (35, 1, 3), (35, 4, 0), (35, 7, 3), (35, 8, 0), (35, 19, 3), (35, 22, 2), (35, 25, 3), (35, 37, 39), (35, 42, 34), (35, 47, 39), (35, 50, 34), (35, 56, 32), (35, 61, 39), (35, 62, 34), (37, 1, 5), (37, 4, 5), (37, 7, 5), (37, 8, 0), (37, 19, 3), (37, 22, 5), (37, 25, 5), (37, 35, 39), (37, 42, 32), (37, 47, 39), (37, 50, 32), (37, 56, 32), (37, 61, 45), (37, 62, 38), (42, 1, 0), (42, 4, 0), (42, 7, 2), (42, 8, 40), (42, 19, 2), (42, 22, 2), (42, 25, 9), (42, 35, 34), (42, 37, 32), (42, 47, 46), (42, 50, 34), (42, 56, 40), (42, 61, 40), (42, 62, 46), (47, 1, 3), (47, 4, 5), (47, 7, 39), (47, 8, 9), (47, 19, 3), (47, 22, 6), (47, 25, 9), (47, 35, 39), (47, 37, 39), (47, 42, 46), (47, 50, 34), (47, 56, 40), (47, 61, 45), (47, 62, 46), (50, 1, 0), (50, 4, 0), (50, 7, 2), (50, 8, 0), (50, 19, 18), (50, 22, 18), (50, 25, 16), (50, 35, 34), (50, 37, 32), (50, 42, 34), (50, 47, 34), (50, 56, 58), (50, 61, 51), (50, 62, 58), (56, 1, 0), (56, 4, 0), (56, 7, 0), (56, 8, 40), (56, 19, 16), (56, 22, 16), (56, 25, 57), (56, 35, 32), (56, 37, 32), (56, 42, 40), (56, 47, 40), (56, 50, 58), (56, 61, 57), (56, 62, 58), (61, 1, 5), (61, 4, 5), (61, 7, 5), (61, 8, 9), (61, 19, 27), (61, 22, 28), (61, 25, 57), (61, 35, 39), (61, 37, 45), (61, 42, 40), (61, 47, 45), (61, 50, 51), (61, 56, 57), (61, 62, 63), (62, 1, 0), (62, 4, 6), (62, 7, 6), (62, 8, 26), (62, 19, 18), (62, 22, 30), (62, 25, 26), (62, 35, 34), (62, 37, 38), (62, 42, 46), (62, 47, 46), (62, 50, 58), (62, 56, 58), (62, 61, 63)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((603643282 : Nat) + (1912049210 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((603643282 : Nat) + (1912049210 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6324_aux

open PEqualNP.Outside.L_lib_6324_aux in
theorem PEqualNP.Outside.L_lib_6324 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((603643282 : Nat) + (1912049210 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
