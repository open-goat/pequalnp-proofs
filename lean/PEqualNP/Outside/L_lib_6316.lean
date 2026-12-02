import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6316_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 6, 9, 12, 15, 18, 20, 27, 35, 45, 49, 54, 56, 63]

def tbl : List (Nat × Nat × Nat) := [(0, 6, 2), (0, 9, 8), (0, 12, 8), (0, 15, 2), (0, 18, 2), (0, 20, 16), (0, 27, 2), (0, 35, 2), (0, 45, 8), (0, 49, 16), (0, 54, 2), (0, 56, 8), (0, 63, 2), (6, 0, 2), (6, 9, 2), (6, 12, 14), (6, 15, 14), (6, 18, 2), (6, 20, 22), (6, 27, 2), (6, 35, 2), (6, 45, 13), (6, 49, 2), (6, 54, 22), (6, 56, 2), (6, 63, 14), (9, 0, 8), (9, 6, 2), (9, 12, 8), (9, 15, 11), (9, 18, 2), (9, 20, 8), (9, 27, 11), (9, 35, 3), (9, 45, 13), (9, 49, 17), (9, 54, 2), (9, 56, 8), (9, 63, 11), (12, 0, 8), (12, 6, 14), (12, 9, 8), (12, 15, 13), (12, 18, 2), (12, 20, 28), (12, 27, 8), (12, 35, 2), (12, 45, 13), (12, 49, 8), (12, 54, 14), (12, 56, 8), (12, 63, 13), (15, 0, 2), (15, 6, 14), (15, 9, 11), (15, 12, 13), (15, 18, 2), (15, 20, 13), (15, 27, 11), (15, 35, 3), (15, 45, 13), (15, 49, 3), (15, 54, 14), (15, 56, 8), (15, 63, 31), (18, 0, 2), (18, 6, 2), (18, 9, 2), (18, 12, 2), (18, 15, 2), (18, 20, 16), (18, 27, 19), (18, 35, 2), (18, 45, 2), (18, 49, 16), (18, 54, 22), (18, 56, 16), (18, 63, 19), (20, 0, 16), (20, 6, 22), (20, 9, 8), (20, 12, 28), (20, 15, 13), (20, 18, 16), (20, 27, 16), (20, 35, 2), (20, 45, 13), (20, 49, 16), (20, 54, 22), (20, 56, 16), (20, 63, 21), (27, 0, 2), (27, 6, 2), (27, 9, 11), (27, 12, 8), (27, 15, 11), (27, 18, 19), (27, 20, 16), (27, 35, 3), (27, 45, 11), (27, 49, 17), (27, 54, 19), (27, 56, 24), (27, 63, 31), (35, 0, 2), (35, 6, 2), (35, 9, 3), (35, 12, 2), (35, 15, 3), (35, 18, 2), (35, 20, 2), (35, 27, 3), (35, 45, 33), (35, 49, 33), (35, 54, 34), (35, 56, 33), (35, 63, 55), (45, 0, 8), (45, 6, 13), (45, 9, 13), (45, 12, 13), (45, 15, 13), (45, 18, 2), (45, 20, 13), (45, 27, 11), (45, 35, 33), (45, 49, 33), (45, 54, 37), (45, 56, 41), (45, 63, 61), (49, 0, 16), (49, 6, 2), (49, 9, 17), (49, 12, 8), (49, 15, 3), (49, 18, 16), (49, 20, 16), (49, 27, 17), (49, 35, 33), (49, 45, 33), (49, 54, 53), (49, 56, 57), (49, 63, 53), (54, 0, 2), (54, 6, 22), (54, 9, 2), (54, 12, 14), (54, 15, 14), (54, 18, 22), (54, 20, 22), (54, 27, 19), (54, 35, 34), (54, 45, 37), (54, 49, 53), (54, 56, 58), (54, 63, 55), (56, 0, 8), (56, 6, 2), (56, 9, 8), (56, 12, 8), (56, 15, 8), (56, 18, 16), (56, 20, 16), (56, 27, 24), (56, 35, 33), (56, 45, 41), (56, 49, 57), (56, 54, 58), (56, 63, 57), (63, 0, 2), (63, 6, 14), (63, 9, 11), (63, 12, 13), (63, 15, 31), (63, 18, 19), (63, 20, 21), (63, 27, 31), (63, 35, 55), (63, 45, 61), (63, 49, 53), (63, 54, 55), (63, 56, 57)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((169120499 : Nat) + (3378510297 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((169120499 : Nat) + (3378510297 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6316_aux

open PEqualNP.Outside.L_lib_6316_aux in
theorem PEqualNP.Outside.L_lib_6316 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((169120499 : Nat) + (3378510297 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
