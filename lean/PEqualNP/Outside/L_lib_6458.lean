import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6458_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 7, 9, 10, 12, 19, 21, 31, 34, 36, 47, 55, 57, 58]

def tbl : List (Nat × Nat × Nat) := [(0, 7, 1), (0, 9, 1), (0, 10, 2), (0, 12, 4), (0, 19, 1), (0, 21, 1), (0, 31, 1), (0, 34, 2), (0, 36, 4), (0, 47, 1), (0, 55, 1), (0, 57, 1), (0, 58, 2), (7, 0, 1), (7, 9, 1), (7, 10, 2), (7, 12, 4), (7, 19, 23), (7, 21, 23), (7, 31, 15), (7, 34, 2), (7, 36, 4), (7, 47, 15), (7, 55, 23), (7, 57, 1), (7, 58, 2), (9, 0, 1), (9, 7, 1), (9, 10, 11), (9, 12, 13), (9, 19, 1), (9, 21, 1), (9, 31, 11), (9, 34, 1), (9, 36, 1), (9, 47, 11), (9, 55, 1), (9, 57, 41), (9, 58, 11), (10, 0, 2), (10, 7, 2), (10, 9, 11), (10, 12, 14), (10, 19, 2), (10, 21, 1), (10, 31, 11), (10, 34, 2), (10, 36, 2), (10, 47, 11), (10, 55, 2), (10, 57, 11), (10, 58, 42), (12, 0, 4), (12, 7, 4), (12, 9, 13), (12, 10, 14), (12, 19, 1), (12, 21, 4), (12, 31, 13), (12, 34, 2), (12, 36, 4), (12, 47, 13), (12, 55, 4), (12, 57, 13), (12, 58, 14), (19, 0, 1), (19, 7, 23), (19, 9, 1), (19, 10, 2), (19, 12, 1), (19, 21, 23), (19, 31, 23), (19, 34, 2), (19, 36, 1), (19, 47, 11), (19, 55, 23), (19, 57, 27), (19, 58, 18), (21, 0, 1), (21, 7, 23), (21, 9, 1), (21, 10, 1), (21, 12, 4), (21, 19, 23), (21, 31, 23), (21, 34, 1), (21, 36, 4), (21, 47, 13), (21, 55, 23), (21, 57, 53), (21, 58, 16), (31, 0, 1), (31, 7, 15), (31, 9, 11), (31, 10, 11), (31, 12, 13), (31, 19, 23), (31, 21, 23), (31, 34, 2), (31, 36, 4), (31, 47, 15), (31, 55, 23), (31, 57, 27), (31, 58, 27), (34, 0, 2), (34, 7, 2), (34, 9, 1), (34, 10, 2), (34, 12, 2), (34, 19, 2), (34, 21, 1), (34, 31, 2), (34, 36, 32), (34, 47, 39), (34, 55, 39), (34, 57, 32), (34, 58, 42), (36, 0, 4), (36, 7, 4), (36, 9, 1), (36, 10, 2), (36, 12, 4), (36, 19, 1), (36, 21, 4), (36, 31, 4), (36, 34, 32), (36, 47, 37), (36, 55, 37), (36, 57, 32), (36, 58, 32), (47, 0, 1), (47, 7, 15), (47, 9, 11), (47, 10, 11), (47, 12, 13), (47, 19, 11), (47, 21, 13), (47, 31, 15), (47, 34, 39), (47, 36, 37), (47, 55, 39), (47, 57, 41), (47, 58, 42), (55, 0, 1), (55, 7, 23), (55, 9, 1), (55, 10, 2), (55, 12, 4), (55, 19, 23), (55, 21, 23), (55, 31, 23), (55, 34, 39), (55, 36, 37), (55, 47, 39), (55, 57, 53), (55, 58, 59), (57, 0, 1), (57, 7, 1), (57, 9, 41), (57, 10, 11), (57, 12, 13), (57, 19, 27), (57, 21, 53), (57, 31, 27), (57, 34, 32), (57, 36, 32), (57, 47, 41), (57, 55, 53), (57, 58, 56), (58, 0, 2), (58, 7, 2), (58, 9, 11), (58, 10, 42), (58, 12, 14), (58, 19, 18), (58, 21, 16), (58, 31, 27), (58, 34, 42), (58, 36, 32), (58, 47, 42), (58, 55, 59), (58, 57, 56)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((4146730921 : Nat) + (4141781084 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((4146730921 : Nat) + (4141781084 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6458_aux

open PEqualNP.Outside.L_lib_6458_aux in
theorem PEqualNP.Outside.L_lib_6458 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4146730921 : Nat) + (4141781084 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
