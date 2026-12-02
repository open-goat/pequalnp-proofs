import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6520_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 5, 9, 12, 18, 29, 33, 34, 39, 40, 43, 45, 48, 54, 57]

def tbl : List (Nat × Nat × Nat) := [(0, 5, 4), (0, 9, 8), (0, 12, 4), (0, 18, 16), (0, 29, 4), (0, 33, 32), (0, 34, 32), (0, 39, 3), (0, 40, 8), (0, 43, 3), (0, 45, 4), (0, 48, 16), (0, 54, 4), (0, 57, 8), (5, 0, 4), (5, 9, 13), (5, 12, 4), (5, 18, 3), (5, 29, 13), (5, 33, 37), (5, 34, 3), (5, 39, 37), (5, 40, 4), (5, 43, 3), (5, 45, 13), (5, 48, 4), (5, 54, 4), (5, 57, 13), (9, 0, 8), (9, 5, 13), (9, 12, 8), (9, 18, 3), (9, 29, 13), (9, 33, 41), (9, 34, 3), (9, 39, 3), (9, 40, 8), (9, 43, 11), (9, 45, 13), (9, 48, 8), (9, 54, 3), (9, 57, 25), (12, 0, 4), (12, 5, 4), (12, 9, 8), (12, 18, 4), (12, 29, 13), (12, 33, 4), (12, 34, 4), (12, 39, 4), (12, 40, 8), (12, 43, 8), (12, 45, 13), (12, 48, 4), (12, 54, 4), (12, 57, 8), (18, 0, 16), (18, 5, 3), (18, 9, 3), (18, 12, 4), (18, 29, 16), (18, 33, 3), (18, 34, 50), (18, 39, 3), (18, 40, 8), (18, 43, 3), (18, 45, 3), (18, 48, 16), (18, 54, 22), (18, 57, 16), (29, 0, 4), (29, 5, 13), (29, 9, 13), (29, 12, 13), (29, 18, 16), (29, 33, 13), (29, 34, 3), (29, 39, 13), (29, 40, 8), (29, 43, 11), (29, 45, 13), (29, 48, 16), (29, 54, 20), (29, 57, 25), (33, 0, 32), (33, 5, 37), (33, 9, 41), (33, 12, 4), (33, 18, 3), (33, 29, 13), (33, 34, 32), (33, 39, 35), (33, 40, 32), (33, 43, 35), (33, 45, 37), (33, 48, 32), (33, 54, 32), (33, 57, 41), (34, 0, 32), (34, 5, 3), (34, 9, 3), (34, 12, 4), (34, 18, 50), (34, 29, 3), (34, 33, 32), (34, 39, 35), (34, 40, 32), (34, 43, 35), (34, 45, 32), (34, 48, 32), (34, 54, 50), (34, 57, 32), (39, 0, 3), (39, 5, 37), (39, 9, 3), (39, 12, 4), (39, 18, 3), (39, 29, 13), (39, 33, 35), (39, 34, 35), (39, 40, 32), (39, 43, 35), (39, 45, 37), (39, 48, 32), (39, 54, 55), (39, 57, 35), (40, 0, 8), (40, 5, 4), (40, 9, 8), (40, 12, 8), (40, 18, 8), (40, 29, 8), (40, 33, 32), (40, 34, 32), (40, 39, 32), (40, 43, 41), (40, 45, 41), (40, 48, 32), (40, 54, 32), (40, 57, 41), (43, 0, 3), (43, 5, 3), (43, 9, 11), (43, 12, 8), (43, 18, 3), (43, 29, 11), (43, 33, 35), (43, 34, 35), (43, 39, 35), (43, 40, 41), (43, 45, 41), (43, 48, 32), (43, 54, 35), (43, 57, 41), (45, 0, 4), (45, 5, 13), (45, 9, 13), (45, 12, 13), (45, 18, 3), (45, 29, 13), (45, 33, 37), (45, 34, 32), (45, 39, 37), (45, 40, 41), (45, 43, 41), (45, 48, 32), (45, 54, 36), (45, 57, 41), (48, 0, 16), (48, 5, 4), (48, 9, 8), (48, 12, 4), (48, 18, 16), (48, 29, 16), (48, 33, 32), (48, 34, 32), (48, 39, 32), (48, 40, 32), (48, 43, 32), (48, 45, 32), (48, 54, 50), (48, 57, 56), (54, 0, 4), (54, 5, 4), (54, 9, 3), (54, 12, 4), (54, 18, 22), (54, 29, 20), (54, 33, 32), (54, 34, 50), (54, 39, 55), (54, 40, 32), (54, 43, 35), (54, 45, 36), (54, 48, 50), (54, 57, 50), (57, 0, 8), (57, 5, 13), (57, 9, 25), (57, 12, 8), (57, 18, 16), (57, 29, 25), (57, 33, 41), (57, 34, 32), (57, 39, 35), (57, 40, 41), (57, 43, 41), (57, 45, 41), (57, 48, 56), (57, 54, 50)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((741216935 : Nat) + (2925243846 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((741216935 : Nat) + (2925243846 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6520_aux

open PEqualNP.Outside.L_lib_6520_aux in
theorem PEqualNP.Outside.L_lib_6520 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((741216935 : Nat) + (2925243846 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
