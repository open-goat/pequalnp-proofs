import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6438_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [4, 9, 10, 17, 23, 24, 27, 30, 34, 39, 45, 46, 53, 57, 63]

def tbl : List (Nat × Nat × Nat) := [(4, 9, 0), (4, 10, 0), (4, 17, 0), (4, 23, 21), (4, 24, 0), (4, 27, 0), (4, 30, 12), (4, 34, 0), (4, 39, 38), (4, 45, 12), (4, 46, 12), (4, 53, 21), (4, 57, 0), (4, 63, 12), (9, 4, 0), (9, 10, 8), (9, 17, 25), (9, 23, 3), (9, 24, 8), (9, 27, 25), (9, 30, 8), (9, 34, 0), (9, 39, 3), (9, 45, 41), (9, 46, 8), (9, 53, 21), (9, 57, 25), (9, 63, 15), (10, 4, 0), (10, 9, 8), (10, 17, 0), (10, 23, 3), (10, 24, 8), (10, 27, 26), (10, 30, 14), (10, 34, 42), (10, 39, 3), (10, 45, 8), (10, 46, 14), (10, 53, 0), (10, 57, 8), (10, 63, 14), (17, 4, 0), (17, 9, 25), (17, 10, 0), (17, 23, 21), (17, 24, 16), (17, 27, 25), (17, 30, 16), (17, 34, 0), (17, 39, 3), (17, 45, 21), (17, 46, 0), (17, 53, 21), (17, 57, 25), (17, 63, 21), (23, 4, 21), (23, 9, 3), (23, 10, 3), (23, 17, 21), (23, 24, 16), (23, 27, 31), (23, 30, 31), (23, 34, 3), (23, 39, 55), (23, 45, 15), (23, 46, 14), (23, 53, 21), (23, 57, 21), (23, 63, 31), (24, 4, 0), (24, 9, 8), (24, 10, 8), (24, 17, 16), (24, 23, 16), (24, 27, 25), (24, 30, 26), (24, 34, 0), (24, 39, 0), (24, 45, 8), (24, 46, 8), (24, 53, 16), (24, 57, 25), (24, 63, 25), (27, 4, 0), (27, 9, 25), (27, 10, 26), (27, 17, 25), (27, 23, 31), (27, 24, 25), (27, 30, 26), (27, 34, 3), (27, 39, 3), (27, 45, 15), (27, 46, 14), (27, 53, 21), (27, 57, 25), (27, 63, 31), (30, 4, 12), (30, 9, 8), (30, 10, 14), (30, 17, 16), (30, 23, 31), (30, 24, 26), (30, 27, 26), (30, 34, 14), (30, 39, 14), (30, 45, 12), (30, 46, 14), (30, 53, 21), (30, 57, 25), (30, 63, 31), (34, 4, 0), (34, 9, 0), (34, 10, 42), (34, 17, 0), (34, 23, 3), (34, 24, 0), (34, 27, 3), (34, 30, 14), (34, 39, 38), (34, 45, 32), (34, 46, 38), (34, 53, 32), (34, 57, 32), (34, 63, 38), (39, 4, 38), (39, 9, 3), (39, 10, 3), (39, 17, 3), (39, 23, 55), (39, 24, 0), (39, 27, 3), (39, 30, 14), (39, 34, 38), (39, 45, 47), (39, 46, 38), (39, 53, 55), (39, 57, 33), (39, 63, 47), (45, 4, 12), (45, 9, 41), (45, 10, 8), (45, 17, 21), (45, 23, 15), (45, 24, 8), (45, 27, 15), (45, 30, 12), (45, 34, 32), (45, 39, 47), (45, 46, 47), (45, 53, 61), (45, 57, 41), (45, 63, 47), (46, 4, 12), (46, 9, 8), (46, 10, 14), (46, 17, 0), (46, 23, 14), (46, 24, 8), (46, 27, 14), (46, 30, 14), (46, 34, 38), (46, 39, 38), (46, 45, 47), (46, 53, 38), (46, 57, 40), (46, 63, 47), (53, 4, 21), (53, 9, 21), (53, 10, 0), (53, 17, 21), (53, 23, 21), (53, 24, 16), (53, 27, 21), (53, 30, 21), (53, 34, 32), (53, 39, 55), (53, 45, 61), (53, 46, 38), (53, 57, 61), (53, 63, 55), (57, 4, 0), (57, 9, 25), (57, 10, 8), (57, 17, 25), (57, 23, 21), (57, 24, 25), (57, 27, 25), (57, 30, 25), (57, 34, 32), (57, 39, 33), (57, 45, 41), (57, 46, 40), (57, 53, 61), (57, 63, 61), (63, 4, 12), (63, 9, 15), (63, 10, 14), (63, 17, 21), (63, 23, 31), (63, 24, 25), (63, 27, 31), (63, 30, 31), (63, 34, 38), (63, 39, 47), (63, 45, 47), (63, 46, 47), (63, 53, 55), (63, 57, 61)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((1239035638 : Nat) + (3480973500 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((1239035638 : Nat) + (3480973500 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6438_aux

open PEqualNP.Outside.L_lib_6438_aux in
theorem PEqualNP.Outside.L_lib_6438 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1239035638 : Nat) + (3480973500 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
