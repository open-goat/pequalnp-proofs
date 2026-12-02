import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6530_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [3, 5, 9, 10, 12, 15, 16, 27, 32, 43, 45, 49, 50, 52]

def tbl : List (Nat × Nat × Nat) := [(3, 5, 1), (3, 9, 1), (3, 10, 11), (3, 12, 1), (3, 15, 11), (3, 16, 1), (3, 27, 11), (3, 32, 1), (3, 43, 11), (3, 45, 1), (3, 49, 1), (3, 50, 18), (3, 52, 1), (5, 3, 1), (5, 9, 1), (5, 10, 1), (5, 12, 13), (5, 15, 13), (5, 16, 1), (5, 27, 1), (5, 32, 1), (5, 43, 1), (5, 45, 13), (5, 49, 1), (5, 50, 1), (5, 52, 20), (9, 3, 1), (9, 5, 1), (9, 10, 8), (9, 12, 8), (9, 15, 11), (9, 16, 1), (9, 27, 11), (9, 32, 1), (9, 43, 11), (9, 45, 13), (9, 49, 1), (9, 50, 1), (9, 52, 1), (10, 3, 11), (10, 5, 1), (10, 9, 8), (10, 12, 8), (10, 15, 11), (10, 16, 8), (10, 27, 11), (10, 32, 8), (10, 43, 11), (10, 45, 8), (10, 49, 1), (10, 50, 18), (10, 52, 8), (12, 3, 1), (12, 5, 13), (12, 9, 8), (12, 10, 8), (12, 15, 13), (12, 16, 8), (12, 27, 8), (12, 32, 8), (12, 43, 8), (12, 45, 13), (12, 49, 1), (12, 50, 8), (12, 52, 20), (15, 3, 11), (15, 5, 13), (15, 9, 11), (15, 10, 11), (15, 12, 13), (15, 16, 1), (15, 27, 11), (15, 32, 1), (15, 43, 11), (15, 45, 13), (15, 49, 1), (15, 50, 11), (15, 52, 13), (16, 3, 1), (16, 5, 1), (16, 9, 1), (16, 10, 8), (16, 12, 8), (16, 15, 1), (16, 27, 18), (16, 32, 48), (16, 43, 1), (16, 45, 1), (16, 49, 48), (16, 50, 18), (16, 52, 20), (27, 3, 11), (27, 5, 1), (27, 9, 11), (27, 10, 11), (27, 12, 8), (27, 15, 11), (27, 16, 18), (27, 32, 1), (27, 43, 11), (27, 45, 11), (27, 49, 19), (27, 50, 18), (27, 52, 18), (32, 3, 1), (32, 5, 1), (32, 9, 1), (32, 10, 8), (32, 12, 8), (32, 15, 1), (32, 16, 48), (32, 27, 1), (32, 43, 33), (32, 45, 33), (32, 49, 33), (32, 50, 48), (32, 52, 48), (43, 3, 11), (43, 5, 1), (43, 9, 11), (43, 10, 11), (43, 12, 8), (43, 15, 11), (43, 16, 1), (43, 27, 11), (43, 32, 33), (43, 45, 41), (43, 49, 33), (43, 50, 35), (43, 52, 33), (45, 3, 1), (45, 5, 13), (45, 9, 13), (45, 10, 8), (45, 12, 13), (45, 15, 13), (45, 16, 1), (45, 27, 11), (45, 32, 33), (45, 43, 41), (45, 49, 33), (45, 50, 33), (45, 52, 37), (49, 3, 1), (49, 5, 1), (49, 9, 1), (49, 10, 1), (49, 12, 1), (49, 15, 1), (49, 16, 48), (49, 27, 19), (49, 32, 33), (49, 43, 33), (49, 45, 33), (49, 50, 48), (49, 52, 48), (50, 3, 18), (50, 5, 1), (50, 9, 1), (50, 10, 18), (50, 12, 8), (50, 15, 11), (50, 16, 18), (50, 27, 18), (50, 32, 48), (50, 43, 35), (50, 45, 33), (50, 49, 48), (50, 52, 48), (52, 3, 1), (52, 5, 20), (52, 9, 1), (52, 10, 8), (52, 12, 20), (52, 15, 13), (52, 16, 20), (52, 27, 18), (52, 32, 48), (52, 43, 33), (52, 45, 37), (52, 49, 48), (52, 50, 48)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((3401832189 : Nat) + (3463850069 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((3401832189 : Nat) + (3463850069 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6530_aux

open PEqualNP.Outside.L_lib_6530_aux in
theorem PEqualNP.Outside.L_lib_6530 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3401832189 : Nat) + (3463850069 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
