import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6330_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [4, 8, 13, 19, 22, 26, 28, 32, 38, 41, 42, 47, 56, 59]

def tbl : List (Nat × Nat × Nat) := [(4, 8, 12), (4, 13, 5), (4, 19, 1), (4, 22, 6), (4, 26, 2), (4, 28, 12), (4, 32, 36), (4, 38, 6), (4, 41, 1), (4, 42, 2), (4, 47, 5), (4, 56, 12), (4, 59, 1), (8, 4, 12), (8, 13, 12), (8, 19, 1), (8, 22, 2), (8, 26, 24), (8, 28, 12), (8, 32, 40), (8, 38, 2), (8, 41, 40), (8, 42, 40), (8, 47, 12), (8, 56, 24), (8, 59, 24), (13, 4, 5), (13, 8, 12), (13, 19, 1), (13, 22, 5), (13, 26, 12), (13, 28, 12), (13, 32, 1), (13, 38, 5), (13, 41, 45), (13, 42, 12), (13, 47, 15), (13, 56, 12), (13, 59, 15), (19, 4, 1), (19, 8, 1), (19, 13, 1), (19, 22, 18), (19, 26, 18), (19, 28, 16), (19, 32, 1), (19, 38, 2), (19, 41, 1), (19, 42, 2), (19, 47, 3), (19, 56, 16), (19, 59, 27), (22, 4, 6), (22, 8, 2), (22, 13, 5), (22, 19, 18), (22, 26, 18), (22, 28, 20), (22, 32, 2), (22, 38, 6), (22, 41, 1), (22, 42, 2), (22, 47, 6), (22, 56, 16), (22, 59, 18), (26, 4, 2), (26, 8, 24), (26, 13, 12), (26, 19, 18), (26, 22, 18), (26, 28, 24), (26, 32, 2), (26, 38, 2), (26, 41, 24), (26, 42, 58), (26, 47, 14), (26, 56, 24), (26, 59, 27), (28, 4, 12), (28, 8, 12), (28, 13, 12), (28, 19, 16), (28, 22, 20), (28, 26, 24), (28, 32, 12), (28, 38, 6), (28, 41, 12), (28, 42, 12), (28, 47, 12), (28, 56, 24), (28, 59, 24), (32, 4, 36), (32, 8, 40), (32, 13, 1), (32, 19, 1), (32, 22, 2), (32, 26, 2), (32, 28, 12), (32, 38, 34), (32, 41, 40), (32, 42, 34), (32, 47, 34), (32, 56, 40), (32, 59, 34), (38, 4, 6), (38, 8, 2), (38, 13, 5), (38, 19, 2), (38, 22, 6), (38, 26, 2), (38, 28, 6), (38, 32, 34), (38, 41, 34), (38, 42, 34), (38, 47, 39), (38, 56, 34), (38, 59, 34), (41, 4, 1), (41, 8, 40), (41, 13, 45), (41, 19, 1), (41, 22, 1), (41, 26, 24), (41, 28, 12), (41, 32, 40), (41, 38, 34), (41, 42, 40), (41, 47, 43), (41, 56, 40), (41, 59, 43), (42, 4, 2), (42, 8, 40), (42, 13, 12), (42, 19, 2), (42, 22, 2), (42, 26, 58), (42, 28, 12), (42, 32, 34), (42, 38, 34), (42, 41, 40), (42, 47, 43), (42, 56, 40), (42, 59, 43), (47, 4, 5), (47, 8, 12), (47, 13, 15), (47, 19, 3), (47, 22, 6), (47, 26, 14), (47, 28, 12), (47, 32, 34), (47, 38, 39), (47, 41, 43), (47, 42, 43), (47, 56, 40), (47, 59, 43), (56, 4, 12), (56, 8, 24), (56, 13, 12), (56, 19, 16), (56, 22, 16), (56, 26, 24), (56, 28, 24), (56, 32, 40), (56, 38, 34), (56, 41, 40), (56, 42, 40), (56, 47, 40), (56, 59, 58), (59, 4, 1), (59, 8, 24), (59, 13, 15), (59, 19, 27), (59, 22, 18), (59, 26, 27), (59, 28, 24), (59, 32, 34), (59, 38, 34), (59, 41, 43), (59, 42, 43), (59, 47, 43), (59, 56, 58)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((3569889041 : Nat) + (4215391811 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((3569889041 : Nat) + (4215391811 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6330_aux

open PEqualNP.Outside.L_lib_6330_aux in
theorem PEqualNP.Outside.L_lib_6330 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3569889041 : Nat) + (4215391811 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
