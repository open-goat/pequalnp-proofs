import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6314_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [3, 4, 10, 13, 18, 27, 28, 32, 39, 43, 51, 53, 54, 57, 63]

def tbl : List (Nat × Nat × Nat) := [(3, 4, 0), (3, 10, 2), (3, 13, 1), (3, 18, 2), (3, 27, 19), (3, 28, 0), (3, 32, 0), (3, 39, 7), (3, 43, 35), (3, 51, 19), (3, 53, 1), (3, 54, 2), (3, 57, 1), (3, 63, 7), (4, 3, 0), (4, 10, 0), (4, 13, 5), (4, 18, 0), (4, 27, 0), (4, 28, 12), (4, 32, 0), (4, 39, 5), (4, 43, 0), (4, 51, 0), (4, 53, 5), (4, 54, 6), (4, 57, 0), (4, 63, 5), (10, 3, 2), (10, 4, 0), (10, 13, 8), (10, 18, 2), (10, 27, 26), (10, 28, 8), (10, 32, 0), (10, 39, 2), (10, 43, 42), (10, 51, 2), (10, 53, 0), (10, 54, 2), (10, 57, 8), (10, 63, 15), (13, 3, 1), (13, 4, 5), (13, 10, 8), (13, 18, 0), (13, 27, 9), (13, 28, 12), (13, 32, 0), (13, 39, 5), (13, 43, 9), (13, 51, 1), (13, 53, 5), (13, 54, 5), (13, 57, 9), (13, 63, 15), (18, 3, 2), (18, 4, 0), (18, 10, 2), (18, 13, 0), (18, 27, 19), (18, 28, 16), (18, 32, 0), (18, 39, 2), (18, 43, 2), (18, 51, 19), (18, 53, 16), (18, 54, 22), (18, 57, 16), (18, 63, 19), (27, 3, 19), (27, 4, 0), (27, 10, 26), (27, 13, 9), (27, 18, 19), (27, 28, 24), (27, 32, 0), (27, 39, 7), (27, 43, 59), (27, 51, 19), (27, 53, 17), (27, 54, 19), (27, 57, 59), (27, 63, 59), (28, 3, 0), (28, 4, 12), (28, 10, 8), (28, 13, 12), (28, 18, 16), (28, 27, 24), (28, 32, 0), (28, 39, 5), (28, 43, 8), (28, 51, 16), (28, 53, 21), (28, 54, 22), (28, 57, 24), (28, 63, 29), (32, 3, 0), (32, 4, 0), (32, 10, 0), (32, 13, 0), (32, 18, 0), (32, 27, 0), (32, 28, 0), (32, 39, 33), (32, 43, 33), (32, 51, 33), (32, 53, 33), (32, 54, 34), (32, 57, 33), (32, 63, 33), (39, 3, 7), (39, 4, 5), (39, 10, 2), (39, 13, 5), (39, 18, 2), (39, 27, 7), (39, 28, 5), (39, 32, 33), (39, 43, 35), (39, 51, 35), (39, 53, 37), (39, 54, 55), (39, 57, 33), (39, 63, 55), (43, 3, 35), (43, 4, 0), (43, 10, 42), (43, 13, 9), (43, 18, 2), (43, 27, 59), (43, 28, 8), (43, 32, 33), (43, 39, 35), (43, 51, 35), (43, 53, 33), (43, 54, 34), (43, 57, 59), (43, 63, 59), (51, 3, 19), (51, 4, 0), (51, 10, 2), (51, 13, 1), (51, 18, 19), (51, 27, 19), (51, 28, 16), (51, 32, 33), (51, 39, 35), (51, 43, 35), (51, 53, 55), (51, 54, 55), (51, 57, 59), (51, 63, 55), (53, 3, 1), (53, 4, 5), (53, 10, 0), (53, 13, 5), (53, 18, 16), (53, 27, 17), (53, 28, 21), (53, 32, 33), (53, 39, 37), (53, 43, 33), (53, 51, 55), (53, 54, 52), (53, 57, 61), (53, 63, 55), (54, 3, 2), (54, 4, 6), (54, 10, 2), (54, 13, 5), (54, 18, 22), (54, 27, 19), (54, 28, 22), (54, 32, 34), (54, 39, 55), (54, 43, 34), (54, 51, 55), (54, 53, 52), (54, 57, 52), (54, 63, 55), (57, 3, 1), (57, 4, 0), (57, 10, 8), (57, 13, 9), (57, 18, 16), (57, 27, 59), (57, 28, 24), (57, 32, 33), (57, 39, 33), (57, 43, 59), (57, 51, 59), (57, 53, 61), (57, 54, 52), (57, 63, 59), (63, 3, 7), (63, 4, 5), (63, 10, 15), (63, 13, 15), (63, 18, 19), (63, 27, 59), (63, 28, 29), (63, 32, 33), (63, 39, 55), (63, 43, 59), (63, 51, 55), (63, 53, 55), (63, 54, 55), (63, 57, 59)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((3658771480 : Nat) + (2205133761 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((3658771480 : Nat) + (2205133761 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6314_aux

open PEqualNP.Outside.L_lib_6314_aux in
theorem PEqualNP.Outside.L_lib_6314 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3658771480 : Nat) + (2205133761 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
