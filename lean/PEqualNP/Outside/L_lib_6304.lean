import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6304_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 3, 6, 12, 17, 18, 23, 24, 27, 33, 39, 46, 52, 58, 63]

def tbl : List (Nat × Nat × Nat) := [(0, 3, 1), (0, 6, 2), (0, 12, 4), (0, 17, 1), (0, 18, 2), (0, 23, 1), (0, 24, 8), (0, 27, 1), (0, 33, 1), (0, 39, 1), (0, 46, 2), (0, 52, 4), (0, 58, 2), (0, 63, 1), (3, 0, 1), (3, 6, 2), (3, 12, 1), (3, 17, 1), (3, 18, 2), (3, 23, 7), (3, 24, 1), (3, 27, 19), (3, 33, 1), (3, 39, 7), (3, 46, 2), (3, 52, 1), (3, 58, 2), (3, 63, 7), (6, 0, 2), (6, 3, 2), (6, 12, 4), (6, 17, 1), (6, 18, 2), (6, 23, 7), (6, 24, 2), (6, 27, 2), (6, 33, 1), (6, 39, 7), (6, 46, 14), (6, 52, 4), (6, 58, 2), (6, 63, 7), (12, 0, 4), (12, 3, 1), (12, 6, 4), (12, 17, 1), (12, 18, 2), (12, 23, 4), (12, 24, 8), (12, 27, 8), (12, 33, 1), (12, 39, 4), (12, 46, 14), (12, 52, 4), (12, 58, 8), (12, 63, 14), (17, 0, 1), (17, 3, 1), (17, 6, 1), (17, 12, 1), (17, 18, 16), (17, 23, 19), (17, 24, 16), (17, 27, 19), (17, 33, 1), (17, 39, 1), (17, 46, 1), (17, 52, 16), (17, 58, 16), (17, 63, 19), (18, 0, 2), (18, 3, 2), (18, 6, 2), (18, 12, 2), (18, 17, 16), (18, 23, 19), (18, 24, 16), (18, 27, 19), (18, 33, 1), (18, 39, 2), (18, 46, 2), (18, 52, 16), (18, 58, 26), (18, 63, 19), (23, 0, 1), (23, 3, 7), (23, 6, 7), (23, 12, 4), (23, 17, 19), (23, 18, 19), (23, 24, 16), (23, 27, 19), (23, 33, 1), (23, 39, 7), (23, 46, 7), (23, 52, 54), (23, 58, 19), (23, 63, 31), (24, 0, 8), (24, 3, 1), (24, 6, 2), (24, 12, 8), (24, 17, 16), (24, 18, 16), (24, 23, 16), (24, 27, 26), (24, 33, 1), (24, 39, 1), (24, 46, 8), (24, 52, 16), (24, 58, 26), (24, 63, 26), (27, 0, 1), (27, 3, 19), (27, 6, 2), (27, 12, 8), (27, 17, 19), (27, 18, 19), (27, 23, 19), (27, 24, 26), (27, 33, 1), (27, 39, 7), (27, 46, 10), (27, 52, 16), (27, 58, 26), (27, 63, 31), (33, 0, 1), (33, 3, 1), (33, 6, 1), (33, 12, 1), (33, 17, 1), (33, 18, 1), (33, 23, 1), (33, 24, 1), (33, 27, 1), (33, 39, 35), (33, 46, 32), (33, 52, 32), (33, 58, 32), (33, 63, 35), (39, 0, 1), (39, 3, 7), (39, 6, 7), (39, 12, 4), (39, 17, 1), (39, 18, 2), (39, 23, 7), (39, 24, 1), (39, 27, 7), (39, 33, 35), (39, 46, 38), (39, 52, 38), (39, 58, 34), (39, 63, 47), (46, 0, 2), (46, 3, 2), (46, 6, 14), (46, 12, 14), (46, 17, 1), (46, 18, 2), (46, 23, 7), (46, 24, 8), (46, 27, 10), (46, 33, 32), (46, 39, 38), (46, 52, 38), (46, 58, 62), (46, 63, 47), (52, 0, 4), (52, 3, 1), (52, 6, 4), (52, 12, 4), (52, 17, 16), (52, 18, 16), (52, 23, 54), (52, 24, 16), (52, 27, 16), (52, 33, 32), (52, 39, 38), (52, 46, 38), (52, 58, 48), (52, 63, 54), (58, 0, 2), (58, 3, 2), (58, 6, 2), (58, 12, 8), (58, 17, 16), (58, 18, 26), (58, 23, 19), (58, 24, 26), (58, 27, 26), (58, 33, 32), (58, 39, 34), (58, 46, 62), (58, 52, 48), (58, 63, 62), (63, 0, 1), (63, 3, 7), (63, 6, 7), (63, 12, 14), (63, 17, 19), (63, 18, 19), (63, 23, 31), (63, 24, 26), (63, 27, 31), (63, 33, 35), (63, 39, 47), (63, 46, 47), (63, 52, 54), (63, 58, 62)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((1005992009 : Nat) + (2377283250 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((1005992009 : Nat) + (2377283250 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6304_aux

open PEqualNP.Outside.L_lib_6304_aux in
theorem PEqualNP.Outside.L_lib_6304 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1005992009 : Nat) + (2377283250 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
