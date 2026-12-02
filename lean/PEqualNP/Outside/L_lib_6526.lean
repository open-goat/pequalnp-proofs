import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6526_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [1, 4, 13, 22, 24, 39, 40, 43, 46, 48, 51, 53, 57, 60]

def tbl : List (Nat × Nat × Nat) := [(1, 4, 0), (1, 13, 9), (1, 22, 0), (1, 24, 0), (1, 39, 3), (1, 40, 0), (1, 43, 3), (1, 46, 0), (1, 48, 0), (1, 51, 3), (1, 53, 17), (1, 57, 9), (1, 60, 0), (4, 1, 0), (4, 13, 12), (4, 22, 6), (4, 24, 0), (4, 39, 6), (4, 40, 0), (4, 43, 0), (4, 46, 6), (4, 48, 0), (4, 51, 0), (4, 53, 21), (4, 57, 0), (4, 60, 12), (13, 1, 9), (13, 4, 12), (13, 22, 6), (13, 24, 9), (13, 39, 7), (13, 40, 9), (13, 43, 9), (13, 46, 12), (13, 48, 0), (13, 51, 3), (13, 53, 21), (13, 57, 9), (13, 60, 12), (22, 1, 0), (22, 4, 6), (22, 13, 6), (22, 24, 26), (22, 39, 6), (22, 40, 0), (22, 43, 2), (22, 46, 6), (22, 48, 52), (22, 51, 19), (22, 53, 21), (22, 57, 17), (22, 60, 28), (24, 1, 0), (24, 4, 0), (24, 13, 9), (24, 22, 26), (24, 39, 0), (24, 40, 56), (24, 43, 9), (24, 46, 10), (24, 48, 56), (24, 51, 17), (24, 53, 17), (24, 57, 25), (24, 60, 28), (39, 1, 3), (39, 4, 6), (39, 13, 7), (39, 22, 6), (39, 24, 0), (39, 40, 32), (39, 43, 35), (39, 46, 47), (39, 48, 32), (39, 51, 35), (39, 53, 55), (39, 57, 33), (39, 60, 36), (40, 1, 0), (40, 4, 0), (40, 13, 9), (40, 22, 0), (40, 24, 56), (40, 39, 32), (40, 43, 42), (40, 46, 42), (40, 48, 32), (40, 51, 32), (40, 53, 32), (40, 57, 56), (40, 60, 44), (43, 1, 3), (43, 4, 0), (43, 13, 9), (43, 22, 2), (43, 24, 9), (43, 39, 35), (43, 40, 42), (43, 46, 42), (43, 48, 32), (43, 51, 35), (43, 53, 33), (43, 57, 59), (43, 60, 42), (46, 1, 0), (46, 4, 6), (46, 13, 12), (46, 22, 6), (46, 24, 10), (46, 39, 47), (46, 40, 42), (46, 43, 42), (46, 48, 32), (46, 51, 34), (46, 53, 36), (46, 57, 42), (46, 60, 44), (48, 1, 0), (48, 4, 0), (48, 13, 0), (48, 22, 52), (48, 24, 56), (48, 39, 32), (48, 40, 32), (48, 43, 32), (48, 46, 32), (48, 51, 49), (48, 53, 49), (48, 57, 49), (48, 60, 52), (51, 1, 3), (51, 4, 0), (51, 13, 3), (51, 22, 19), (51, 24, 17), (51, 39, 35), (51, 40, 32), (51, 43, 35), (51, 46, 34), (51, 48, 49), (51, 53, 49), (51, 57, 49), (51, 60, 49), (53, 1, 17), (53, 4, 21), (53, 13, 21), (53, 22, 21), (53, 24, 17), (53, 39, 55), (53, 40, 32), (53, 43, 33), (53, 46, 36), (53, 48, 49), (53, 51, 49), (53, 57, 49), (53, 60, 52), (57, 1, 9), (57, 4, 0), (57, 13, 9), (57, 22, 17), (57, 24, 25), (57, 39, 33), (57, 40, 56), (57, 43, 59), (57, 46, 42), (57, 48, 49), (57, 51, 49), (57, 53, 49), (57, 60, 56), (60, 1, 0), (60, 4, 12), (60, 13, 12), (60, 22, 28), (60, 24, 28), (60, 39, 36), (60, 40, 44), (60, 43, 42), (60, 46, 44), (60, 48, 52), (60, 51, 49), (60, 53, 52), (60, 57, 56)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((3251970354 : Nat) + (4063063008 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((3251970354 : Nat) + (4063063008 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6526_aux

open PEqualNP.Outside.L_lib_6526_aux in
theorem PEqualNP.Outside.L_lib_6526 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3251970354 : Nat) + (4063063008 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
