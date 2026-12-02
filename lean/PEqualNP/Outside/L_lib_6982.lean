import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6982_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 7, 17, 18, 20, 29, 30, 35, 36, 41, 42, 53, 54, 59, 60]

def tbl : List (Nat × Nat × Nat) := [(0, 7, 1), (0, 17, 1), (0, 18, 16), (0, 20, 16), (0, 29, 1), (0, 30, 6), (0, 35, 1), (0, 36, 32), (0, 41, 1), (0, 42, 8), (0, 53, 1), (0, 54, 6), (0, 59, 1), (0, 60, 8), (7, 0, 1), (7, 17, 1), (7, 18, 3), (7, 20, 6), (7, 29, 21), (7, 30, 6), (7, 35, 3), (7, 36, 6), (7, 41, 1), (7, 42, 3), (7, 53, 21), (7, 54, 6), (7, 59, 3), (7, 60, 6), (17, 0, 1), (17, 7, 1), (17, 18, 16), (17, 20, 16), (17, 29, 21), (17, 30, 16), (17, 35, 1), (17, 36, 1), (17, 41, 1), (17, 42, 1), (17, 53, 21), (17, 54, 16), (17, 59, 25), (17, 60, 16), (18, 0, 16), (18, 7, 3), (18, 17, 16), (18, 20, 16), (18, 29, 16), (18, 30, 22), (18, 35, 3), (18, 36, 6), (18, 41, 1), (18, 42, 10), (18, 53, 16), (18, 54, 22), (18, 59, 27), (18, 60, 16), (20, 0, 16), (20, 7, 6), (20, 17, 16), (20, 18, 16), (20, 29, 21), (20, 30, 22), (20, 35, 1), (20, 36, 52), (20, 41, 1), (20, 42, 6), (20, 53, 21), (20, 54, 22), (20, 59, 16), (20, 60, 28), (29, 0, 1), (29, 7, 21), (29, 17, 21), (29, 18, 16), (29, 20, 21), (29, 30, 28), (29, 35, 1), (29, 36, 12), (29, 41, 9), (29, 42, 8), (29, 53, 21), (29, 54, 21), (29, 59, 25), (29, 60, 28), (30, 0, 6), (30, 7, 6), (30, 17, 16), (30, 18, 22), (30, 20, 22), (30, 29, 28), (30, 35, 3), (30, 36, 6), (30, 41, 8), (30, 42, 10), (30, 53, 21), (30, 54, 22), (30, 59, 27), (30, 60, 28), (35, 0, 1), (35, 7, 3), (35, 17, 1), (35, 18, 3), (35, 20, 1), (35, 29, 1), (35, 30, 3), (35, 36, 32), (35, 41, 43), (35, 42, 34), (35, 53, 51), (35, 54, 34), (35, 59, 43), (35, 60, 32), (36, 0, 32), (36, 7, 6), (36, 17, 1), (36, 18, 6), (36, 20, 52), (36, 29, 12), (36, 30, 6), (36, 35, 32), (36, 41, 32), (36, 42, 32), (36, 53, 52), (36, 54, 52), (36, 59, 32), (36, 60, 52), (41, 0, 1), (41, 7, 1), (41, 17, 1), (41, 18, 1), (41, 20, 1), (41, 29, 9), (41, 30, 8), (41, 35, 43), (41, 36, 32), (41, 42, 43), (41, 53, 45), (41, 54, 32), (41, 59, 43), (41, 60, 45), (42, 0, 8), (42, 7, 3), (42, 17, 1), (42, 18, 10), (42, 20, 6), (42, 29, 8), (42, 30, 10), (42, 35, 34), (42, 36, 32), (42, 41, 43), (42, 53, 32), (42, 54, 34), (42, 59, 43), (42, 60, 46), (53, 0, 1), (53, 7, 21), (53, 17, 21), (53, 18, 16), (53, 20, 21), (53, 29, 21), (53, 30, 21), (53, 35, 51), (53, 36, 52), (53, 41, 45), (53, 42, 32), (53, 54, 52), (53, 59, 51), (53, 60, 52), (54, 0, 6), (54, 7, 6), (54, 17, 16), (54, 18, 22), (54, 20, 22), (54, 29, 21), (54, 30, 22), (54, 35, 34), (54, 36, 52), (54, 41, 32), (54, 42, 34), (54, 53, 52), (54, 59, 50), (54, 60, 52), (59, 0, 1), (59, 7, 3), (59, 17, 25), (59, 18, 27), (59, 20, 16), (59, 29, 25), (59, 30, 27), (59, 35, 43), (59, 36, 32), (59, 41, 43), (59, 42, 43), (59, 53, 51), (59, 54, 50), (59, 60, 58), (60, 0, 8), (60, 7, 6), (60, 17, 16), (60, 18, 16), (60, 20, 28), (60, 29, 28), (60, 30, 28), (60, 35, 32), (60, 36, 52), (60, 41, 45), (60, 42, 46), (60, 53, 52), (60, 54, 52), (60, 59, 58)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((3835601077 : Nat) + (4225931258 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((3835601077 : Nat) + (4225931258 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6982_aux

open PEqualNP.Outside.L_lib_6982_aux in
theorem PEqualNP.Outside.L_lib_6982 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3835601077 : Nat) + (4225931258 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
