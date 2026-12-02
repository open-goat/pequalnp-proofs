import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6460_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 3, 9, 10, 12, 15, 18, 21, 34, 39, 43, 49, 52, 56, 61]

def tbl : List (Nat × Nat × Nat) := [(0, 3, 2), (0, 9, 8), (0, 10, 2), (0, 12, 4), (0, 15, 2), (0, 18, 2), (0, 21, 4), (0, 34, 2), (0, 39, 2), (0, 43, 2), (0, 49, 16), (0, 52, 4), (0, 56, 8), (0, 61, 4), (3, 0, 2), (3, 9, 11), (3, 10, 2), (3, 12, 2), (3, 15, 11), (3, 18, 2), (3, 21, 19), (3, 34, 2), (3, 39, 35), (3, 43, 11), (3, 49, 19), (3, 52, 2), (3, 56, 2), (3, 61, 11), (9, 0, 8), (9, 3, 11), (9, 10, 8), (9, 12, 8), (9, 15, 11), (9, 18, 2), (9, 21, 13), (9, 34, 2), (9, 39, 11), (9, 43, 11), (9, 49, 57), (9, 52, 4), (9, 56, 8), (9, 61, 13), (10, 0, 2), (10, 3, 2), (10, 9, 8), (10, 12, 8), (10, 15, 11), (10, 18, 2), (10, 21, 2), (10, 34, 2), (10, 39, 2), (10, 43, 11), (10, 49, 2), (10, 52, 2), (10, 56, 8), (10, 61, 8), (12, 0, 4), (12, 3, 2), (12, 9, 8), (12, 10, 8), (12, 15, 13), (12, 18, 2), (12, 21, 4), (12, 34, 2), (12, 39, 4), (12, 43, 8), (12, 49, 4), (12, 52, 4), (12, 56, 8), (12, 61, 13), (15, 0, 2), (15, 3, 11), (15, 9, 11), (15, 10, 11), (15, 12, 13), (15, 18, 2), (15, 21, 13), (15, 34, 2), (15, 39, 47), (15, 43, 11), (15, 49, 11), (15, 52, 4), (15, 56, 8), (15, 61, 13), (18, 0, 2), (18, 3, 2), (18, 9, 2), (18, 10, 2), (18, 12, 2), (18, 15, 2), (18, 21, 16), (18, 34, 2), (18, 39, 2), (18, 43, 2), (18, 49, 16), (18, 52, 16), (18, 56, 16), (18, 61, 16), (21, 0, 4), (21, 3, 19), (21, 9, 13), (21, 10, 2), (21, 12, 4), (21, 15, 13), (21, 18, 16), (21, 34, 2), (21, 39, 23), (21, 43, 11), (21, 49, 53), (21, 52, 53), (21, 56, 16), (21, 61, 53), (34, 0, 2), (34, 3, 2), (34, 9, 2), (34, 10, 2), (34, 12, 2), (34, 15, 2), (34, 18, 2), (34, 21, 2), (34, 39, 35), (34, 43, 35), (34, 49, 35), (34, 52, 48), (34, 56, 42), (34, 61, 35), (39, 0, 2), (39, 3, 35), (39, 9, 11), (39, 10, 2), (39, 12, 4), (39, 15, 47), (39, 18, 2), (39, 21, 23), (39, 34, 35), (39, 43, 35), (39, 49, 35), (39, 52, 37), (39, 56, 35), (39, 61, 37), (43, 0, 2), (43, 3, 11), (43, 9, 11), (43, 10, 11), (43, 12, 8), (43, 15, 11), (43, 18, 2), (43, 21, 11), (43, 34, 35), (43, 39, 35), (43, 49, 35), (43, 52, 35), (43, 56, 42), (43, 61, 45), (49, 0, 16), (49, 3, 19), (49, 9, 57), (49, 10, 2), (49, 12, 4), (49, 15, 11), (49, 18, 16), (49, 21, 53), (49, 34, 35), (49, 39, 35), (49, 43, 35), (49, 52, 48), (49, 56, 48), (49, 61, 53), (52, 0, 4), (52, 3, 2), (52, 9, 4), (52, 10, 2), (52, 12, 4), (52, 15, 4), (52, 18, 16), (52, 21, 53), (52, 34, 48), (52, 39, 37), (52, 43, 35), (52, 49, 48), (52, 56, 48), (52, 61, 53), (56, 0, 8), (56, 3, 2), (56, 9, 8), (56, 10, 8), (56, 12, 8), (56, 15, 8), (56, 18, 16), (56, 21, 16), (56, 34, 42), (56, 39, 35), (56, 43, 42), (56, 49, 48), (56, 52, 48), (56, 61, 57), (61, 0, 4), (61, 3, 11), (61, 9, 13), (61, 10, 8), (61, 12, 13), (61, 15, 13), (61, 18, 16), (61, 21, 53), (61, 34, 35), (61, 39, 37), (61, 43, 45), (61, 49, 53), (61, 52, 53), (61, 56, 57)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((4063680171 : Nat) + (2849115095 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((4063680171 : Nat) + (2849115095 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6460_aux

open PEqualNP.Outside.L_lib_6460_aux in
theorem PEqualNP.Outside.L_lib_6460 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4063680171 : Nat) + (2849115095 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
