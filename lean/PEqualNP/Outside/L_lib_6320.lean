import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6320_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 12, 20, 27, 29, 30, 33, 34, 36, 45, 46, 54, 56, 63]

def tbl : List (Nat × Nat × Nat) := [(0, 12, 4), (0, 20, 4), (0, 27, 3), (0, 29, 4), (0, 30, 4), (0, 33, 32), (0, 34, 32), (0, 36, 4), (0, 45, 4), (0, 46, 4), (0, 54, 4), (0, 56, 32), (0, 63, 3), (12, 0, 4), (12, 20, 4), (12, 27, 11), (12, 29, 13), (12, 30, 14), (12, 33, 4), (12, 34, 4), (12, 36, 4), (12, 45, 13), (12, 46, 14), (12, 54, 4), (12, 56, 28), (12, 63, 13), (20, 0, 4), (20, 12, 4), (20, 27, 17), (20, 29, 21), (20, 30, 22), (20, 33, 4), (20, 34, 4), (20, 36, 4), (20, 45, 4), (20, 46, 4), (20, 54, 22), (20, 56, 28), (20, 63, 21), (27, 0, 3), (27, 12, 11), (27, 20, 17), (27, 29, 25), (27, 30, 26), (27, 33, 3), (27, 34, 3), (27, 36, 3), (27, 45, 11), (27, 46, 11), (27, 54, 19), (27, 56, 25), (27, 63, 59), (29, 0, 4), (29, 12, 13), (29, 20, 21), (29, 27, 25), (29, 30, 28), (29, 33, 5), (29, 34, 3), (29, 36, 4), (29, 45, 13), (29, 46, 13), (29, 54, 21), (29, 56, 25), (29, 63, 61), (30, 0, 4), (30, 12, 14), (30, 20, 22), (30, 27, 26), (30, 29, 28), (30, 33, 3), (30, 34, 6), (30, 36, 4), (30, 45, 13), (30, 46, 14), (30, 54, 22), (30, 56, 26), (30, 63, 62), (33, 0, 32), (33, 12, 4), (33, 20, 4), (33, 27, 3), (33, 29, 5), (33, 30, 3), (33, 34, 32), (33, 36, 32), (33, 45, 37), (33, 46, 32), (33, 54, 32), (33, 56, 32), (33, 63, 35), (34, 0, 32), (34, 12, 4), (34, 20, 4), (34, 27, 3), (34, 29, 3), (34, 30, 6), (34, 33, 32), (34, 36, 32), (34, 45, 32), (34, 46, 38), (34, 54, 38), (34, 56, 32), (34, 63, 35), (36, 0, 4), (36, 12, 4), (36, 20, 4), (36, 27, 3), (36, 29, 4), (36, 30, 4), (36, 33, 32), (36, 34, 32), (36, 45, 37), (36, 46, 38), (36, 54, 38), (36, 56, 32), (36, 63, 37), (45, 0, 4), (45, 12, 13), (45, 20, 4), (45, 27, 11), (45, 29, 13), (45, 30, 13), (45, 33, 37), (45, 34, 32), (45, 36, 37), (45, 46, 47), (45, 54, 37), (45, 56, 57), (45, 63, 47), (46, 0, 4), (46, 12, 14), (46, 20, 4), (46, 27, 11), (46, 29, 13), (46, 30, 14), (46, 33, 32), (46, 34, 38), (46, 36, 38), (46, 45, 47), (46, 54, 38), (46, 56, 58), (46, 63, 47), (54, 0, 4), (54, 12, 4), (54, 20, 22), (54, 27, 19), (54, 29, 21), (54, 30, 22), (54, 33, 32), (54, 34, 38), (54, 36, 38), (54, 45, 37), (54, 46, 38), (54, 56, 58), (54, 63, 62), (56, 0, 32), (56, 12, 28), (56, 20, 28), (56, 27, 25), (56, 29, 25), (56, 30, 26), (56, 33, 32), (56, 34, 32), (56, 36, 32), (56, 45, 57), (56, 46, 58), (56, 54, 58), (56, 63, 57), (63, 0, 3), (63, 12, 13), (63, 20, 21), (63, 27, 59), (63, 29, 61), (63, 30, 62), (63, 33, 35), (63, 34, 35), (63, 36, 37), (63, 45, 47), (63, 46, 47), (63, 54, 62), (63, 56, 57)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((3910473479 : Nat) + (2178250518 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((3910473479 : Nat) + (2178250518 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6320_aux

open PEqualNP.Outside.L_lib_6320_aux in
theorem PEqualNP.Outside.L_lib_6320 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3910473479 : Nat) + (2178250518 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
