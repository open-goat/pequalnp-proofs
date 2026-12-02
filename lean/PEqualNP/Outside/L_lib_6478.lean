import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6478_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [5, 10, 16, 19, 25, 33, 34, 39, 43, 44, 52, 56, 61, 62]

def tbl : List (Nat × Nat × Nat) := [(5, 10, 8), (5, 16, 17), (5, 19, 17), (5, 25, 9), (5, 33, 37), (5, 34, 32), (5, 39, 37), (5, 43, 9), (5, 44, 12), (5, 52, 21), (5, 56, 8), (5, 61, 13), (5, 62, 12), (10, 5, 8), (10, 16, 8), (10, 19, 11), (10, 25, 8), (10, 33, 8), (10, 34, 42), (10, 39, 11), (10, 43, 11), (10, 44, 8), (10, 52, 8), (10, 56, 8), (10, 61, 8), (10, 62, 14), (16, 5, 17), (16, 10, 8), (16, 19, 17), (16, 25, 17), (16, 33, 17), (16, 34, 18), (16, 39, 17), (16, 43, 8), (16, 44, 8), (16, 52, 48), (16, 56, 48), (16, 61, 17), (16, 62, 18), (19, 5, 17), (19, 10, 11), (19, 16, 17), (19, 25, 17), (19, 33, 17), (19, 34, 18), (19, 39, 35), (19, 43, 11), (19, 44, 8), (19, 52, 17), (19, 56, 17), (19, 61, 17), (19, 62, 18), (25, 5, 9), (25, 10, 8), (25, 16, 17), (25, 19, 17), (25, 33, 9), (25, 34, 8), (25, 39, 9), (25, 43, 9), (25, 44, 8), (25, 52, 17), (25, 56, 57), (25, 61, 57), (25, 62, 28), (33, 5, 37), (33, 10, 8), (33, 16, 17), (33, 19, 17), (33, 25, 9), (33, 34, 32), (33, 39, 35), (33, 43, 35), (33, 44, 32), (33, 52, 32), (33, 56, 32), (33, 61, 37), (33, 62, 32), (34, 5, 32), (34, 10, 42), (34, 16, 18), (34, 19, 18), (34, 25, 8), (34, 33, 32), (34, 39, 35), (34, 43, 35), (34, 44, 32), (34, 52, 32), (34, 56, 32), (34, 61, 32), (34, 62, 38), (39, 5, 37), (39, 10, 11), (39, 16, 17), (39, 19, 35), (39, 25, 9), (39, 33, 35), (39, 34, 35), (39, 43, 35), (39, 44, 37), (39, 52, 37), (39, 56, 32), (39, 61, 37), (39, 62, 38), (43, 5, 9), (43, 10, 11), (43, 16, 8), (43, 19, 11), (43, 25, 9), (43, 33, 35), (43, 34, 35), (43, 39, 35), (43, 44, 40), (43, 52, 32), (43, 56, 40), (43, 61, 41), (43, 62, 42), (44, 5, 12), (44, 10, 8), (44, 16, 8), (44, 19, 8), (44, 25, 8), (44, 33, 32), (44, 34, 32), (44, 39, 37), (44, 43, 40), (44, 52, 60), (44, 56, 40), (44, 61, 45), (44, 62, 60), (52, 5, 21), (52, 10, 8), (52, 16, 48), (52, 19, 17), (52, 25, 17), (52, 33, 32), (52, 34, 32), (52, 39, 37), (52, 43, 32), (52, 44, 60), (52, 56, 48), (52, 61, 53), (52, 62, 60), (56, 5, 8), (56, 10, 8), (56, 16, 48), (56, 19, 17), (56, 25, 57), (56, 33, 32), (56, 34, 32), (56, 39, 32), (56, 43, 40), (56, 44, 40), (56, 52, 48), (56, 61, 57), (56, 62, 58), (61, 5, 13), (61, 10, 8), (61, 16, 17), (61, 19, 17), (61, 25, 57), (61, 33, 37), (61, 34, 32), (61, 39, 37), (61, 43, 41), (61, 44, 45), (61, 52, 53), (61, 56, 57), (61, 62, 60), (62, 5, 12), (62, 10, 14), (62, 16, 18), (62, 19, 18), (62, 25, 28), (62, 33, 32), (62, 34, 38), (62, 39, 38), (62, 43, 42), (62, 44, 60), (62, 52, 60), (62, 56, 58), (62, 61, 60)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((2946041087 : Nat) + (3780401302 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((2946041087 : Nat) + (3780401302 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6478_aux

open PEqualNP.Outside.L_lib_6478_aux in
theorem PEqualNP.Outside.L_lib_6478 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2946041087 : Nat) + (3780401302 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
