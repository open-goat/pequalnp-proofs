import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6998_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [6, 10, 15, 16, 19, 29, 30, 34, 39, 40, 46, 54, 57, 58]

def tbl : List (Nat × Nat × Nat) := [(6, 10, 2), (6, 15, 7), (6, 16, 2), (6, 19, 2), (6, 29, 4), (6, 30, 14), (6, 34, 2), (6, 39, 7), (6, 40, 2), (6, 46, 14), (6, 54, 38), (6, 57, 1), (6, 58, 2), (10, 6, 2), (10, 15, 11), (10, 16, 2), (10, 19, 2), (10, 29, 9), (10, 30, 14), (10, 34, 2), (10, 39, 2), (10, 40, 42), (10, 46, 14), (10, 54, 2), (10, 57, 9), (10, 58, 42), (15, 6, 7), (15, 10, 11), (15, 16, 1), (15, 19, 3), (15, 29, 13), (15, 30, 14), (15, 34, 2), (15, 39, 7), (15, 40, 9), (15, 46, 14), (15, 54, 7), (15, 57, 9), (15, 58, 11), (16, 6, 2), (16, 10, 2), (16, 15, 1), (16, 19, 17), (16, 29, 17), (16, 30, 20), (16, 34, 2), (16, 39, 1), (16, 40, 24), (16, 46, 2), (16, 54, 20), (16, 57, 17), (16, 58, 24), (19, 6, 2), (19, 10, 2), (19, 15, 3), (19, 16, 17), (19, 29, 17), (19, 30, 27), (19, 34, 2), (19, 39, 3), (19, 40, 1), (19, 46, 2), (19, 54, 50), (19, 57, 17), (19, 58, 27), (29, 6, 4), (29, 10, 9), (29, 15, 13), (29, 16, 17), (29, 19, 17), (29, 30, 31), (29, 34, 1), (29, 39, 5), (29, 40, 9), (29, 46, 12), (29, 54, 20), (29, 57, 61), (29, 58, 24), (30, 6, 14), (30, 10, 14), (30, 15, 14), (30, 16, 20), (30, 19, 27), (30, 29, 31), (30, 34, 2), (30, 39, 7), (30, 40, 12), (30, 46, 14), (30, 54, 62), (30, 57, 24), (30, 58, 62), (34, 6, 2), (34, 10, 2), (34, 15, 2), (34, 16, 2), (34, 19, 2), (34, 29, 1), (34, 30, 2), (34, 39, 38), (34, 40, 42), (34, 46, 38), (34, 54, 38), (34, 57, 33), (34, 58, 42), (39, 6, 7), (39, 10, 2), (39, 15, 7), (39, 16, 1), (39, 19, 3), (39, 29, 5), (39, 30, 7), (39, 34, 38), (39, 40, 33), (39, 46, 38), (39, 54, 38), (39, 57, 33), (39, 58, 38), (40, 6, 2), (40, 10, 42), (40, 15, 9), (40, 16, 24), (40, 19, 1), (40, 29, 9), (40, 30, 12), (40, 34, 42), (40, 39, 33), (40, 46, 42), (40, 54, 36), (40, 57, 41), (40, 58, 42), (46, 6, 14), (46, 10, 14), (46, 15, 14), (46, 16, 2), (46, 19, 2), (46, 29, 12), (46, 30, 14), (46, 34, 38), (46, 39, 38), (46, 40, 42), (46, 54, 38), (46, 57, 41), (46, 58, 42), (54, 6, 38), (54, 10, 2), (54, 15, 7), (54, 16, 20), (54, 19, 50), (54, 29, 20), (54, 30, 62), (54, 34, 38), (54, 39, 38), (54, 40, 36), (54, 46, 38), (54, 57, 48), (54, 58, 50), (57, 6, 1), (57, 10, 9), (57, 15, 9), (57, 16, 17), (57, 19, 17), (57, 29, 61), (57, 30, 24), (57, 34, 33), (57, 39, 33), (57, 40, 41), (57, 46, 41), (57, 54, 48), (57, 58, 56), (58, 6, 2), (58, 10, 42), (58, 15, 11), (58, 16, 24), (58, 19, 27), (58, 29, 24), (58, 30, 62), (58, 34, 42), (58, 39, 38), (58, 40, 42), (58, 46, 42), (58, 54, 50), (58, 57, 56)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((1993180481 : Nat) + (2395525517 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((1993180481 : Nat) + (2395525517 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6998_aux

open PEqualNP.Outside.L_lib_6998_aux in
theorem PEqualNP.Outside.L_lib_6998 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1993180481 : Nat) + (2395525517 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
