import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6322_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [1, 2, 8, 11, 20, 23, 25, 30, 42, 44, 47, 49, 54, 56, 59]

def tbl : List (Nat × Nat × Nat) := [(1, 2, 0), (1, 8, 0), (1, 11, 9), (1, 20, 0), (1, 23, 5), (1, 25, 9), (1, 30, 0), (1, 42, 0), (1, 44, 0), (1, 47, 5), (1, 49, 33), (1, 54, 0), (1, 56, 0), (1, 59, 9), (2, 1, 0), (2, 8, 0), (2, 11, 10), (2, 20, 0), (2, 23, 6), (2, 25, 0), (2, 30, 6), (2, 42, 10), (2, 44, 0), (2, 47, 6), (2, 49, 0), (2, 54, 6), (2, 56, 0), (2, 59, 10), (8, 1, 0), (8, 2, 0), (8, 11, 9), (8, 20, 0), (8, 23, 0), (8, 25, 9), (8, 30, 10), (8, 42, 10), (8, 44, 12), (8, 47, 9), (8, 49, 0), (8, 54, 0), (8, 56, 40), (8, 59, 9), (11, 1, 9), (11, 2, 10), (11, 8, 9), (11, 20, 0), (11, 23, 7), (11, 25, 9), (11, 30, 10), (11, 42, 10), (11, 44, 9), (11, 47, 43), (11, 49, 9), (11, 54, 6), (11, 56, 9), (11, 59, 43), (20, 1, 0), (20, 2, 0), (20, 8, 0), (20, 11, 0), (20, 23, 21), (20, 25, 21), (20, 30, 22), (20, 42, 0), (20, 44, 4), (20, 47, 4), (20, 49, 21), (20, 54, 22), (20, 56, 28), (20, 59, 21), (23, 1, 5), (23, 2, 6), (23, 8, 0), (23, 11, 7), (23, 20, 21), (23, 25, 21), (23, 30, 22), (23, 42, 6), (23, 44, 4), (23, 47, 7), (23, 49, 21), (23, 54, 22), (23, 56, 21), (23, 59, 31), (25, 1, 9), (25, 2, 0), (25, 8, 9), (25, 11, 9), (25, 20, 21), (25, 23, 21), (25, 30, 26), (25, 42, 9), (25, 44, 9), (25, 47, 9), (25, 49, 57), (25, 54, 21), (25, 56, 57), (25, 59, 57), (30, 1, 0), (30, 2, 6), (30, 8, 10), (30, 11, 10), (30, 20, 22), (30, 23, 22), (30, 25, 26), (30, 42, 10), (30, 44, 12), (30, 47, 14), (30, 49, 21), (30, 54, 22), (30, 56, 26), (30, 59, 26), (42, 1, 0), (42, 2, 10), (42, 8, 10), (42, 11, 10), (42, 20, 0), (42, 23, 6), (42, 25, 9), (42, 30, 10), (42, 44, 40), (42, 47, 43), (42, 49, 32), (42, 54, 58), (42, 56, 40), (42, 59, 43), (44, 1, 0), (44, 2, 0), (44, 8, 12), (44, 11, 9), (44, 20, 4), (44, 23, 4), (44, 25, 9), (44, 30, 12), (44, 42, 40), (44, 47, 45), (44, 49, 32), (44, 54, 36), (44, 56, 40), (44, 59, 40), (47, 1, 5), (47, 2, 6), (47, 8, 9), (47, 11, 43), (47, 20, 4), (47, 23, 7), (47, 25, 9), (47, 30, 14), (47, 42, 43), (47, 44, 45), (47, 49, 33), (47, 54, 39), (47, 56, 40), (47, 59, 43), (49, 1, 33), (49, 2, 0), (49, 8, 0), (49, 11, 9), (49, 20, 21), (49, 23, 21), (49, 25, 57), (49, 30, 21), (49, 42, 32), (49, 44, 32), (49, 47, 33), (49, 54, 48), (49, 56, 48), (49, 59, 57), (54, 1, 0), (54, 2, 6), (54, 8, 0), (54, 11, 6), (54, 20, 22), (54, 23, 22), (54, 25, 21), (54, 30, 22), (54, 42, 58), (54, 44, 36), (54, 47, 39), (54, 49, 48), (54, 56, 48), (54, 59, 58), (56, 1, 0), (56, 2, 0), (56, 8, 40), (56, 11, 9), (56, 20, 28), (56, 23, 21), (56, 25, 57), (56, 30, 26), (56, 42, 40), (56, 44, 40), (56, 47, 40), (56, 49, 48), (56, 54, 48), (56, 59, 57), (59, 1, 9), (59, 2, 10), (59, 8, 9), (59, 11, 43), (59, 20, 21), (59, 23, 31), (59, 25, 57), (59, 30, 26), (59, 42, 43), (59, 44, 40), (59, 47, 43), (59, 49, 57), (59, 54, 58), (59, 56, 57)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((1268746510 : Nat) + (3387872324 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((1268746510 : Nat) + (3387872324 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6322_aux

open PEqualNP.Outside.L_lib_6322_aux in
theorem PEqualNP.Outside.L_lib_6322 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1268746510 : Nat) + (3387872324 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
