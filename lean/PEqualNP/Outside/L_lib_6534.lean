import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6534_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [6, 11, 19, 20, 25, 31, 33, 36, 39, 42, 45, 48, 53, 54, 59]

def tbl : List (Nat × Nat × Nat) := [(6, 11, 7), (6, 19, 7), (6, 20, 4), (6, 25, 0), (6, 31, 7), (6, 33, 0), (6, 36, 4), (6, 39, 7), (6, 42, 34), (6, 45, 4), (6, 48, 0), (6, 53, 4), (6, 54, 38), (6, 59, 7), (11, 6, 7), (11, 19, 27), (11, 20, 0), (11, 25, 27), (11, 31, 27), (11, 33, 1), (11, 36, 0), (11, 39, 7), (11, 42, 43), (11, 45, 13), (11, 48, 0), (11, 53, 1), (11, 54, 7), (11, 59, 27), (19, 6, 7), (19, 11, 27), (19, 20, 17), (19, 25, 17), (19, 31, 23), (19, 33, 1), (19, 36, 0), (19, 39, 7), (19, 42, 18), (19, 45, 1), (19, 48, 17), (19, 53, 17), (19, 54, 18), (19, 59, 27), (20, 6, 4), (20, 11, 0), (20, 19, 17), (20, 25, 17), (20, 31, 23), (20, 33, 0), (20, 36, 4), (20, 39, 4), (20, 42, 0), (20, 45, 4), (20, 48, 52), (20, 53, 52), (20, 54, 52), (20, 59, 17), (25, 6, 0), (25, 11, 27), (25, 19, 17), (25, 20, 17), (25, 31, 27), (25, 33, 1), (25, 36, 0), (25, 39, 1), (25, 42, 8), (25, 45, 13), (25, 48, 17), (25, 53, 17), (25, 54, 17), (25, 59, 27), (31, 6, 7), (31, 11, 27), (31, 19, 23), (31, 20, 23), (31, 25, 27), (31, 33, 1), (31, 36, 4), (31, 39, 7), (31, 42, 27), (31, 45, 13), (31, 48, 17), (31, 53, 23), (31, 54, 23), (31, 59, 27), (33, 6, 0), (33, 11, 1), (33, 19, 1), (33, 20, 0), (33, 25, 1), (33, 31, 1), (33, 36, 32), (33, 39, 37), (33, 42, 32), (33, 45, 37), (33, 48, 32), (33, 53, 37), (33, 54, 32), (33, 59, 41), (36, 6, 4), (36, 11, 0), (36, 19, 0), (36, 20, 4), (36, 25, 0), (36, 31, 4), (36, 33, 32), (36, 39, 37), (36, 42, 32), (36, 45, 37), (36, 48, 32), (36, 53, 37), (36, 54, 38), (36, 59, 32), (39, 6, 7), (39, 11, 7), (39, 19, 7), (39, 20, 4), (39, 25, 1), (39, 31, 7), (39, 33, 37), (39, 36, 37), (39, 42, 34), (39, 45, 37), (39, 48, 32), (39, 53, 37), (39, 54, 38), (39, 59, 43), (42, 6, 34), (42, 11, 43), (42, 19, 18), (42, 20, 0), (42, 25, 8), (42, 31, 27), (42, 33, 32), (42, 36, 32), (42, 39, 34), (42, 45, 40), (42, 48, 32), (42, 53, 32), (42, 54, 34), (42, 59, 43), (45, 6, 4), (45, 11, 13), (45, 19, 1), (45, 20, 4), (45, 25, 13), (45, 31, 13), (45, 33, 37), (45, 36, 37), (45, 39, 37), (45, 42, 40), (45, 48, 32), (45, 53, 37), (45, 54, 37), (45, 59, 41), (48, 6, 0), (48, 11, 0), (48, 19, 17), (48, 20, 52), (48, 25, 17), (48, 31, 17), (48, 33, 32), (48, 36, 32), (48, 39, 32), (48, 42, 32), (48, 45, 32), (48, 53, 52), (48, 54, 50), (48, 59, 50), (53, 6, 4), (53, 11, 1), (53, 19, 17), (53, 20, 52), (53, 25, 17), (53, 31, 23), (53, 33, 37), (53, 36, 37), (53, 39, 37), (53, 42, 32), (53, 45, 37), (53, 48, 52), (53, 54, 52), (53, 59, 55), (54, 6, 38), (54, 11, 7), (54, 19, 18), (54, 20, 52), (54, 25, 17), (54, 31, 23), (54, 33, 32), (54, 36, 38), (54, 39, 38), (54, 42, 34), (54, 45, 37), (54, 48, 50), (54, 53, 52), (54, 59, 50), (59, 6, 7), (59, 11, 27), (59, 19, 27), (59, 20, 17), (59, 25, 27), (59, 31, 27), (59, 33, 41), (59, 36, 32), (59, 39, 43), (59, 42, 43), (59, 45, 41), (59, 48, 50), (59, 53, 55), (59, 54, 50)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((3615084108 : Nat) + (762000538 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((3615084108 : Nat) + (762000538 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6534_aux

open PEqualNP.Outside.L_lib_6534_aux in
theorem PEqualNP.Outside.L_lib_6534 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3615084108 : Nat) + (762000538 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
