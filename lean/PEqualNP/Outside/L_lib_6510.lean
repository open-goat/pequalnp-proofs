import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6510_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 3, 6, 13, 17, 18, 20, 24, 27, 34, 39, 44, 48, 54, 61]

def tbl : List (Nat × Nat × Nat) := [(0, 3, 2), (0, 6, 2), (0, 13, 9), (0, 17, 16), (0, 18, 2), (0, 20, 16), (0, 24, 16), (0, 27, 2), (0, 34, 2), (0, 39, 2), (0, 44, 12), (0, 48, 16), (0, 54, 2), (0, 61, 9), (3, 0, 2), (3, 6, 2), (3, 13, 7), (3, 17, 19), (3, 18, 2), (3, 20, 2), (3, 24, 2), (3, 27, 19), (3, 34, 2), (3, 39, 7), (3, 44, 2), (3, 48, 2), (3, 54, 2), (3, 61, 7), (6, 0, 2), (6, 3, 2), (6, 13, 7), (6, 17, 2), (6, 18, 2), (6, 20, 22), (6, 24, 2), (6, 27, 2), (6, 34, 2), (6, 39, 7), (6, 44, 12), (6, 48, 2), (6, 54, 22), (6, 61, 7), (13, 0, 9), (13, 3, 7), (13, 6, 7), (13, 17, 9), (13, 18, 2), (13, 20, 12), (13, 24, 9), (13, 27, 9), (13, 34, 2), (13, 39, 7), (13, 44, 12), (13, 48, 9), (13, 54, 7), (13, 61, 29), (17, 0, 16), (17, 3, 19), (17, 6, 2), (17, 13, 9), (17, 18, 16), (17, 20, 16), (17, 24, 16), (17, 27, 19), (17, 34, 2), (17, 39, 7), (17, 44, 9), (17, 48, 16), (17, 54, 16), (17, 61, 25), (18, 0, 2), (18, 3, 2), (18, 6, 2), (18, 13, 2), (18, 17, 16), (18, 20, 16), (18, 24, 16), (18, 27, 19), (18, 34, 2), (18, 39, 2), (18, 44, 2), (18, 48, 16), (18, 54, 22), (18, 61, 16), (20, 0, 16), (20, 3, 2), (20, 6, 22), (20, 13, 12), (20, 17, 16), (20, 18, 16), (20, 24, 16), (20, 27, 16), (20, 34, 2), (20, 39, 7), (20, 44, 12), (20, 48, 16), (20, 54, 22), (20, 61, 28), (24, 0, 16), (24, 3, 2), (24, 6, 2), (24, 13, 9), (24, 17, 16), (24, 18, 16), (24, 20, 16), (24, 27, 25), (24, 34, 2), (24, 39, 2), (24, 44, 12), (24, 48, 16), (24, 54, 16), (24, 61, 25), (27, 0, 2), (27, 3, 19), (27, 6, 2), (27, 13, 9), (27, 17, 19), (27, 18, 19), (27, 20, 16), (27, 24, 25), (27, 34, 2), (27, 39, 7), (27, 44, 9), (27, 48, 16), (27, 54, 19), (27, 61, 25), (34, 0, 2), (34, 3, 2), (34, 6, 2), (34, 13, 2), (34, 17, 2), (34, 18, 2), (34, 20, 2), (34, 24, 2), (34, 27, 2), (34, 39, 38), (34, 44, 32), (34, 48, 32), (34, 54, 38), (34, 61, 32), (39, 0, 2), (39, 3, 7), (39, 6, 7), (39, 13, 7), (39, 17, 7), (39, 18, 2), (39, 20, 7), (39, 24, 2), (39, 27, 7), (39, 34, 38), (39, 44, 36), (39, 48, 32), (39, 54, 38), (39, 61, 37), (44, 0, 12), (44, 3, 2), (44, 6, 12), (44, 13, 12), (44, 17, 9), (44, 18, 2), (44, 20, 12), (44, 24, 12), (44, 27, 9), (44, 34, 32), (44, 39, 36), (44, 48, 32), (44, 54, 36), (44, 61, 45), (48, 0, 16), (48, 3, 2), (48, 6, 2), (48, 13, 9), (48, 17, 16), (48, 18, 16), (48, 20, 16), (48, 24, 16), (48, 27, 16), (48, 34, 32), (48, 39, 32), (48, 44, 32), (48, 54, 52), (48, 61, 52), (54, 0, 2), (54, 3, 2), (54, 6, 22), (54, 13, 7), (54, 17, 16), (54, 18, 22), (54, 20, 22), (54, 24, 16), (54, 27, 19), (54, 34, 38), (54, 39, 38), (54, 44, 36), (54, 48, 52), (54, 61, 52), (61, 0, 9), (61, 3, 7), (61, 6, 7), (61, 13, 29), (61, 17, 25), (61, 18, 16), (61, 20, 28), (61, 24, 25), (61, 27, 25), (61, 34, 32), (61, 39, 37), (61, 44, 45), (61, 48, 52), (61, 54, 52)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((3442927995 : Nat) + (1959220364 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((3442927995 : Nat) + (1959220364 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6510_aux

open PEqualNP.Outside.L_lib_6510_aux in
theorem PEqualNP.Outside.L_lib_6510 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3442927995 : Nat) + (1959220364 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
