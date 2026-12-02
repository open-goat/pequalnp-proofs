import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6446_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [5, 9, 12, 18, 24, 30, 32, 38, 43, 45, 52, 55, 57, 58]

def tbl : List (Nat × Nat × Nat) := [(5, 9, 13), (5, 12, 4), (5, 18, 0), (5, 24, 0), (5, 30, 4), (5, 32, 0), (5, 38, 4), (5, 43, 7), (5, 45, 13), (5, 52, 4), (5, 55, 7), (5, 57, 13), (5, 58, 0), (9, 5, 13), (9, 12, 8), (9, 18, 0), (9, 24, 8), (9, 30, 8), (9, 32, 0), (9, 38, 0), (9, 43, 41), (9, 45, 13), (9, 52, 0), (9, 55, 7), (9, 57, 41), (9, 58, 8), (12, 5, 4), (12, 9, 8), (12, 18, 0), (12, 24, 8), (12, 30, 28), (12, 32, 0), (12, 38, 4), (12, 43, 8), (12, 45, 13), (12, 52, 4), (12, 55, 4), (12, 57, 8), (12, 58, 8), (18, 5, 0), (18, 9, 0), (18, 12, 0), (18, 24, 16), (18, 30, 26), (18, 32, 0), (18, 38, 2), (18, 43, 2), (18, 45, 0), (18, 52, 16), (18, 55, 19), (18, 57, 16), (18, 58, 26), (24, 5, 0), (24, 9, 8), (24, 12, 8), (24, 18, 16), (24, 30, 26), (24, 32, 0), (24, 38, 0), (24, 43, 8), (24, 45, 8), (24, 52, 16), (24, 55, 16), (24, 57, 56), (24, 58, 26), (30, 5, 4), (30, 9, 8), (30, 12, 28), (30, 18, 26), (30, 24, 26), (30, 32, 0), (30, 38, 46), (30, 43, 10), (30, 45, 13), (30, 52, 20), (30, 55, 23), (30, 57, 26), (30, 58, 26), (32, 5, 0), (32, 9, 0), (32, 12, 0), (32, 18, 0), (32, 24, 0), (32, 30, 0), (32, 38, 36), (32, 43, 40), (32, 45, 36), (32, 52, 36), (32, 55, 36), (32, 57, 40), (32, 58, 40), (38, 5, 4), (38, 9, 0), (38, 12, 4), (38, 18, 2), (38, 24, 0), (38, 30, 46), (38, 32, 36), (38, 43, 39), (38, 45, 36), (38, 52, 36), (38, 55, 39), (38, 57, 36), (38, 58, 42), (43, 5, 7), (43, 9, 41), (43, 12, 8), (43, 18, 2), (43, 24, 8), (43, 30, 10), (43, 32, 40), (43, 38, 39), (43, 45, 41), (43, 52, 36), (43, 55, 39), (43, 57, 41), (43, 58, 42), (45, 5, 13), (45, 9, 13), (45, 12, 13), (45, 18, 0), (45, 24, 8), (45, 30, 13), (45, 32, 36), (45, 38, 36), (45, 43, 41), (45, 52, 36), (45, 55, 39), (45, 57, 41), (45, 58, 40), (52, 5, 4), (52, 9, 0), (52, 12, 4), (52, 18, 16), (52, 24, 16), (52, 30, 20), (52, 32, 36), (52, 38, 36), (52, 43, 36), (52, 45, 36), (52, 55, 54), (52, 57, 48), (52, 58, 48), (55, 5, 7), (55, 9, 7), (55, 12, 4), (55, 18, 19), (55, 24, 16), (55, 30, 23), (55, 32, 36), (55, 38, 39), (55, 43, 39), (55, 45, 39), (55, 52, 54), (55, 57, 51), (55, 58, 51), (57, 5, 13), (57, 9, 41), (57, 12, 8), (57, 18, 16), (57, 24, 56), (57, 30, 26), (57, 32, 40), (57, 38, 36), (57, 43, 41), (57, 45, 41), (57, 52, 48), (57, 55, 51), (57, 58, 56), (58, 5, 0), (58, 9, 8), (58, 12, 8), (58, 18, 26), (58, 24, 26), (58, 30, 26), (58, 32, 40), (58, 38, 42), (58, 43, 42), (58, 45, 40), (58, 52, 48), (58, 55, 51), (58, 57, 56)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((1130781290 : Nat) + (783726703 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((1130781290 : Nat) + (783726703 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6446_aux

open PEqualNP.Outside.L_lib_6446_aux in
theorem PEqualNP.Outside.L_lib_6446 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1130781290 : Nat) + (783726703 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
