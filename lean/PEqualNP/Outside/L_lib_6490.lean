import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6490_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 9, 12, 15, 17, 20, 23, 29, 33, 34, 36, 43, 46, 54, 56]

def tbl : List (Nat × Nat × Nat) := [(0, 9, 1), (0, 12, 4), (0, 15, 1), (0, 17, 1), (0, 20, 4), (0, 23, 1), (0, 29, 1), (0, 33, 1), (0, 34, 2), (0, 36, 4), (0, 43, 1), (0, 46, 2), (0, 54, 2), (0, 56, 8), (9, 0, 1), (9, 12, 8), (9, 15, 13), (9, 17, 1), (9, 20, 1), (9, 23, 1), (9, 29, 13), (9, 33, 1), (9, 34, 1), (9, 36, 1), (9, 43, 41), (9, 46, 8), (9, 54, 1), (9, 56, 8), (12, 0, 4), (12, 9, 8), (12, 15, 13), (12, 17, 1), (12, 20, 4), (12, 23, 4), (12, 29, 13), (12, 33, 1), (12, 34, 2), (12, 36, 4), (12, 43, 8), (12, 46, 44), (12, 54, 4), (12, 56, 8), (15, 0, 1), (15, 9, 13), (15, 12, 13), (15, 17, 1), (15, 20, 4), (15, 23, 31), (15, 29, 13), (15, 33, 1), (15, 34, 2), (15, 36, 4), (15, 43, 47), (15, 46, 47), (15, 54, 6), (15, 56, 8), (17, 0, 1), (17, 9, 1), (17, 12, 1), (17, 15, 1), (17, 20, 21), (17, 23, 21), (17, 29, 21), (17, 33, 1), (17, 34, 1), (17, 36, 1), (17, 43, 1), (17, 46, 1), (17, 54, 21), (17, 56, 24), (20, 0, 4), (20, 9, 1), (20, 12, 4), (20, 15, 4), (20, 17, 21), (20, 23, 21), (20, 29, 21), (20, 33, 1), (20, 34, 2), (20, 36, 4), (20, 43, 1), (20, 46, 4), (20, 54, 22), (20, 56, 24), (23, 0, 1), (23, 9, 1), (23, 12, 4), (23, 15, 31), (23, 17, 21), (23, 20, 21), (23, 29, 21), (23, 33, 1), (23, 34, 2), (23, 36, 4), (23, 43, 3), (23, 46, 6), (23, 54, 22), (23, 56, 21), (29, 0, 1), (29, 9, 13), (29, 12, 13), (29, 15, 13), (29, 17, 21), (29, 20, 21), (29, 23, 21), (29, 33, 1), (29, 34, 1), (29, 36, 4), (29, 43, 13), (29, 46, 13), (29, 54, 21), (29, 56, 24), (33, 0, 1), (33, 9, 1), (33, 12, 1), (33, 15, 1), (33, 17, 1), (33, 20, 1), (33, 23, 1), (33, 29, 1), (33, 34, 35), (33, 36, 37), (33, 43, 35), (33, 46, 35), (33, 54, 35), (33, 56, 40), (34, 0, 2), (34, 9, 1), (34, 12, 2), (34, 15, 2), (34, 17, 1), (34, 20, 2), (34, 23, 2), (34, 29, 1), (34, 33, 35), (34, 36, 38), (34, 43, 35), (34, 46, 38), (34, 54, 38), (34, 56, 40), (36, 0, 4), (36, 9, 1), (36, 12, 4), (36, 15, 4), (36, 17, 1), (36, 20, 4), (36, 23, 4), (36, 29, 4), (36, 33, 37), (36, 34, 38), (36, 43, 35), (36, 46, 38), (36, 54, 38), (36, 56, 40), (43, 0, 1), (43, 9, 41), (43, 12, 8), (43, 15, 47), (43, 17, 1), (43, 20, 1), (43, 23, 3), (43, 29, 13), (43, 33, 35), (43, 34, 35), (43, 36, 35), (43, 46, 47), (43, 54, 35), (43, 56, 40), (46, 0, 2), (46, 9, 8), (46, 12, 44), (46, 15, 47), (46, 17, 1), (46, 20, 4), (46, 23, 6), (46, 29, 13), (46, 33, 35), (46, 34, 38), (46, 36, 38), (46, 43, 47), (46, 54, 38), (46, 56, 40), (54, 0, 2), (54, 9, 1), (54, 12, 4), (54, 15, 6), (54, 17, 21), (54, 20, 22), (54, 23, 22), (54, 29, 21), (54, 33, 35), (54, 34, 38), (54, 36, 38), (54, 43, 35), (54, 46, 38), (54, 56, 48), (56, 0, 8), (56, 9, 8), (56, 12, 8), (56, 15, 8), (56, 17, 24), (56, 20, 24), (56, 23, 21), (56, 29, 24), (56, 33, 40), (56, 34, 40), (56, 36, 40), (56, 43, 40), (56, 46, 40), (56, 54, 48)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((580902529 : Nat) + (2009484311 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((580902529 : Nat) + (2009484311 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6490_aux

open PEqualNP.Outside.L_lib_6490_aux in
theorem PEqualNP.Outside.L_lib_6490 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((580902529 : Nat) + (2009484311 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
