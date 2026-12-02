import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6492_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [1, 2, 8, 21, 22, 25, 26, 37, 38, 43, 49, 55, 56, 61]

def tbl : List (Nat × Nat × Nat) := [(1, 2, 0), (1, 8, 0), (1, 21, 17), (1, 22, 0), (1, 25, 9), (1, 26, 0), (1, 37, 33), (1, 38, 0), (1, 43, 9), (1, 49, 17), (1, 55, 7), (1, 56, 0), (1, 61, 9), (2, 1, 0), (2, 8, 0), (2, 21, 0), (2, 22, 6), (2, 25, 0), (2, 26, 18), (2, 37, 0), (2, 38, 6), (2, 43, 11), (2, 49, 0), (2, 55, 6), (2, 56, 0), (2, 61, 0), (8, 1, 0), (8, 2, 0), (8, 21, 0), (8, 22, 0), (8, 25, 9), (8, 26, 24), (8, 37, 0), (8, 38, 0), (8, 43, 9), (8, 49, 0), (8, 55, 0), (8, 56, 24), (8, 61, 9), (21, 1, 17), (21, 2, 0), (21, 8, 0), (21, 22, 23), (21, 25, 17), (21, 26, 16), (21, 37, 53), (21, 38, 6), (21, 43, 7), (21, 49, 17), (21, 55, 23), (21, 56, 16), (21, 61, 53), (22, 1, 0), (22, 2, 6), (22, 8, 0), (22, 21, 23), (22, 25, 16), (22, 26, 18), (22, 37, 6), (22, 38, 6), (22, 43, 6), (22, 49, 16), (22, 55, 23), (22, 56, 16), (22, 61, 23), (25, 1, 9), (25, 2, 0), (25, 8, 9), (25, 21, 17), (25, 22, 16), (25, 26, 24), (25, 37, 9), (25, 38, 0), (25, 43, 9), (25, 49, 17), (25, 55, 17), (25, 56, 24), (25, 61, 57), (26, 1, 0), (26, 2, 18), (26, 8, 24), (26, 21, 16), (26, 22, 18), (26, 25, 24), (26, 37, 0), (26, 38, 6), (26, 43, 11), (26, 49, 16), (26, 55, 18), (26, 56, 24), (26, 61, 24), (37, 1, 33), (37, 2, 0), (37, 8, 0), (37, 21, 53), (37, 22, 6), (37, 25, 9), (37, 26, 0), (37, 38, 39), (37, 43, 33), (37, 49, 33), (37, 55, 39), (37, 56, 32), (37, 61, 53), (38, 1, 0), (38, 2, 6), (38, 8, 0), (38, 21, 6), (38, 22, 6), (38, 25, 0), (38, 26, 6), (38, 37, 39), (38, 43, 34), (38, 49, 32), (38, 55, 39), (38, 56, 32), (38, 61, 39), (43, 1, 9), (43, 2, 11), (43, 8, 9), (43, 21, 7), (43, 22, 6), (43, 25, 9), (43, 26, 11), (43, 37, 33), (43, 38, 34), (43, 49, 33), (43, 55, 39), (43, 56, 41), (43, 61, 41), (49, 1, 17), (49, 2, 0), (49, 8, 0), (49, 21, 17), (49, 22, 16), (49, 25, 17), (49, 26, 16), (49, 37, 33), (49, 38, 32), (49, 43, 33), (49, 55, 51), (49, 56, 57), (49, 61, 53), (55, 1, 7), (55, 2, 6), (55, 8, 0), (55, 21, 23), (55, 22, 23), (55, 25, 17), (55, 26, 18), (55, 37, 39), (55, 38, 39), (55, 43, 39), (55, 49, 51), (55, 56, 50), (55, 61, 53), (56, 1, 0), (56, 2, 0), (56, 8, 24), (56, 21, 16), (56, 22, 16), (56, 25, 24), (56, 26, 24), (56, 37, 32), (56, 38, 32), (56, 43, 41), (56, 49, 57), (56, 55, 50), (56, 61, 57), (61, 1, 9), (61, 2, 0), (61, 8, 9), (61, 21, 53), (61, 22, 23), (61, 25, 57), (61, 26, 24), (61, 37, 53), (61, 38, 39), (61, 43, 41), (61, 49, 53), (61, 55, 53), (61, 56, 57)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((4000318782 : Nat) + (2978163064 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((4000318782 : Nat) + (2978163064 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
    ∀ i : Fin 6, pt (w p q) i = pt p i ∨ pt (w p q) i = pt q i := by
  decide +kernel

theorem pts_card : pts.toFinset.card = 14 := by decide +kernel

theorem span (c : Fin 6 → Fin 3) (x y z : Fin 6 → Bool) (hz : ∀ i, z i = x i ∨ z i = y i)
    (hx : ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0))
    (hy : ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if y i then 1 else 0)) :
    ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if z i then 1 else 0) := by
  intro i
  rcases hz i with h | h <;> rw [h]
  · exact hx i
  · exact hy i

end PEqualNP.Outside.L_lib_6492_aux

open PEqualNP.Outside.L_lib_6492_aux in
theorem PEqualNP.Outside.L_lib_6492 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4000318782 : Nat) + (2978163064 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
