import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6344_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [1, 6, 10, 18, 23, 24, 27, 29, 35, 41, 44, 53, 54, 58]

def tbl : List (Nat × Nat × Nat) := [(1, 6, 0), (1, 10, 0), (1, 18, 0), (1, 23, 5), (1, 24, 0), (1, 27, 9), (1, 29, 5), (1, 35, 33), (1, 41, 9), (1, 44, 0), (1, 53, 5), (1, 54, 0), (1, 58, 0), (6, 1, 0), (6, 10, 2), (6, 18, 2), (6, 23, 22), (6, 24, 0), (6, 27, 2), (6, 29, 4), (6, 35, 2), (6, 41, 0), (6, 44, 4), (6, 53, 4), (6, 54, 22), (6, 58, 2), (10, 1, 0), (10, 6, 2), (10, 18, 2), (10, 23, 2), (10, 24, 26), (10, 27, 26), (10, 29, 9), (10, 35, 2), (10, 41, 9), (10, 44, 12), (10, 53, 0), (10, 54, 2), (10, 58, 26), (18, 1, 0), (18, 6, 2), (18, 10, 2), (18, 23, 22), (18, 24, 16), (18, 27, 26), (18, 29, 16), (18, 35, 2), (18, 41, 0), (18, 44, 0), (18, 53, 16), (18, 54, 22), (18, 58, 26), (23, 1, 5), (23, 6, 22), (23, 10, 2), (23, 18, 22), (23, 24, 16), (23, 27, 31), (23, 29, 21), (23, 35, 39), (23, 41, 5), (23, 44, 4), (23, 53, 21), (23, 54, 22), (23, 58, 22), (24, 1, 0), (24, 6, 0), (24, 10, 26), (24, 18, 16), (24, 23, 16), (24, 27, 26), (24, 29, 28), (24, 35, 0), (24, 41, 9), (24, 44, 12), (24, 53, 16), (24, 54, 16), (24, 58, 26), (27, 1, 9), (27, 6, 2), (27, 10, 26), (27, 18, 26), (27, 23, 31), (27, 24, 26), (27, 29, 31), (27, 35, 59), (27, 41, 9), (27, 44, 9), (27, 53, 17), (27, 54, 22), (27, 58, 26), (29, 1, 5), (29, 6, 4), (29, 10, 9), (29, 18, 16), (29, 23, 21), (29, 24, 28), (29, 27, 31), (29, 35, 5), (29, 41, 9), (29, 44, 12), (29, 53, 21), (29, 54, 20), (29, 58, 26), (35, 1, 33), (35, 6, 2), (35, 10, 2), (35, 18, 2), (35, 23, 39), (35, 24, 0), (35, 27, 59), (35, 29, 5), (35, 41, 33), (35, 44, 32), (35, 53, 33), (35, 54, 39), (35, 58, 59), (41, 1, 9), (41, 6, 0), (41, 10, 9), (41, 18, 0), (41, 23, 5), (41, 24, 9), (41, 27, 9), (41, 29, 9), (41, 35, 33), (41, 44, 40), (41, 53, 33), (41, 54, 32), (41, 58, 40), (44, 1, 0), (44, 6, 4), (44, 10, 12), (44, 18, 0), (44, 23, 4), (44, 24, 12), (44, 27, 9), (44, 29, 12), (44, 35, 32), (44, 41, 40), (44, 53, 36), (44, 54, 36), (44, 58, 40), (53, 1, 5), (53, 6, 4), (53, 10, 0), (53, 18, 16), (53, 23, 21), (53, 24, 16), (53, 27, 17), (53, 29, 21), (53, 35, 33), (53, 41, 33), (53, 44, 36), (53, 54, 52), (53, 58, 48), (54, 1, 0), (54, 6, 22), (54, 10, 2), (54, 18, 22), (54, 23, 22), (54, 24, 16), (54, 27, 22), (54, 29, 20), (54, 35, 39), (54, 41, 32), (54, 44, 36), (54, 53, 52), (54, 58, 62), (58, 1, 0), (58, 6, 2), (58, 10, 26), (58, 18, 26), (58, 23, 22), (58, 24, 26), (58, 27, 26), (58, 29, 26), (58, 35, 59), (58, 41, 40), (58, 44, 40), (58, 53, 48), (58, 54, 62)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((730648010 : Nat) + (74219084 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((730648010 : Nat) + (74219084 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6344_aux

open PEqualNP.Outside.L_lib_6344_aux in
theorem PEqualNP.Outside.L_lib_6344 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((730648010 : Nat) + (74219084 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
