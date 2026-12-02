import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6312_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 3, 5, 9, 10, 12, 17, 22, 24, 34, 39, 45, 59, 62]

def tbl : List (Nat × Nat × Nat) := [(0, 3, 1), (0, 5, 1), (0, 9, 1), (0, 10, 2), (0, 12, 4), (0, 17, 1), (0, 22, 2), (0, 24, 8), (0, 34, 2), (0, 39, 1), (0, 45, 1), (0, 59, 1), (0, 62, 2), (3, 0, 1), (3, 5, 1), (3, 9, 1), (3, 10, 2), (3, 12, 1), (3, 17, 1), (3, 22, 2), (3, 24, 1), (3, 34, 2), (3, 39, 35), (3, 45, 1), (3, 59, 27), (3, 62, 2), (5, 0, 1), (5, 3, 1), (5, 9, 1), (5, 10, 1), (5, 12, 4), (5, 17, 1), (5, 22, 4), (5, 24, 1), (5, 34, 1), (5, 39, 37), (5, 45, 13), (5, 59, 1), (5, 62, 4), (9, 0, 1), (9, 3, 1), (9, 5, 1), (9, 10, 8), (9, 12, 8), (9, 17, 1), (9, 22, 1), (9, 24, 8), (9, 34, 1), (9, 39, 1), (9, 45, 13), (9, 59, 25), (9, 62, 8), (10, 0, 2), (10, 3, 2), (10, 5, 1), (10, 9, 8), (10, 12, 8), (10, 17, 1), (10, 22, 2), (10, 24, 8), (10, 34, 2), (10, 39, 2), (10, 45, 8), (10, 59, 26), (10, 62, 26), (12, 0, 4), (12, 3, 1), (12, 5, 4), (12, 9, 8), (12, 10, 8), (12, 17, 1), (12, 22, 4), (12, 24, 8), (12, 34, 2), (12, 39, 4), (12, 45, 13), (12, 59, 8), (12, 62, 30), (17, 0, 1), (17, 3, 1), (17, 5, 1), (17, 9, 1), (17, 10, 1), (17, 12, 1), (17, 22, 20), (17, 24, 25), (17, 34, 1), (17, 39, 1), (17, 45, 1), (17, 59, 25), (17, 62, 20), (22, 0, 2), (22, 3, 2), (22, 5, 4), (22, 9, 1), (22, 10, 2), (22, 12, 4), (22, 17, 20), (22, 24, 20), (22, 34, 2), (22, 39, 6), (22, 45, 4), (22, 59, 26), (22, 62, 30), (24, 0, 8), (24, 3, 1), (24, 5, 1), (24, 9, 8), (24, 10, 8), (24, 12, 8), (24, 17, 25), (24, 22, 20), (24, 34, 2), (24, 39, 1), (24, 45, 8), (24, 59, 25), (24, 62, 26), (34, 0, 2), (34, 3, 2), (34, 5, 1), (34, 9, 1), (34, 10, 2), (34, 12, 2), (34, 17, 1), (34, 22, 2), (34, 24, 2), (34, 39, 35), (34, 45, 32), (34, 59, 35), (34, 62, 38), (39, 0, 1), (39, 3, 35), (39, 5, 37), (39, 9, 1), (39, 10, 2), (39, 12, 4), (39, 17, 1), (39, 22, 6), (39, 24, 1), (39, 34, 35), (39, 45, 37), (39, 59, 35), (39, 62, 38), (45, 0, 1), (45, 3, 1), (45, 5, 13), (45, 9, 13), (45, 10, 8), (45, 12, 13), (45, 17, 1), (45, 22, 4), (45, 24, 8), (45, 34, 32), (45, 39, 37), (45, 59, 47), (45, 62, 46), (59, 0, 1), (59, 3, 27), (59, 5, 1), (59, 9, 25), (59, 10, 26), (59, 12, 8), (59, 17, 25), (59, 22, 26), (59, 24, 25), (59, 34, 35), (59, 39, 35), (59, 45, 47), (59, 62, 63), (62, 0, 2), (62, 3, 2), (62, 5, 4), (62, 9, 8), (62, 10, 26), (62, 12, 30), (62, 17, 20), (62, 22, 30), (62, 24, 26), (62, 34, 38), (62, 39, 38), (62, 45, 46), (62, 59, 63)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((300932777 : Nat) + (2139832196 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((300932777 : Nat) + (2139832196 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6312_aux

open PEqualNP.Outside.L_lib_6312_aux in
theorem PEqualNP.Outside.L_lib_6312 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((300932777 : Nat) + (2139832196 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
