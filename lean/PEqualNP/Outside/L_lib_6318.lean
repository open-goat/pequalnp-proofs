import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6318_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit (i : Nat)

def pts : List Nat := [0, 5, 9, 10, 12, 15, 19, 22, 29, 43, 45, 48, 58, 60]

def tbl : List (Nat × Nat × Nat) := [(0, 5, 4), (0, 9, 8), (0, 10, 8), (0, 12, 4), (0, 15, 3), (0, 19, 3), (0, 22, 4), (0, 29, 4), (0, 43, 3), (0, 45, 4), (0, 48, 16), (0, 58, 8), (0, 60, 4), (5, 0, 4), (5, 9, 13), (5, 10, 3), (5, 12, 4), (5, 15, 13), (5, 19, 3), (5, 22, 4), (5, 29, 13), (5, 43, 3), (5, 45, 13), (5, 48, 4), (5, 58, 3), (5, 60, 4), (9, 0, 8), (9, 5, 13), (9, 10, 8), (9, 12, 8), (9, 15, 11), (9, 19, 3), (9, 22, 3), (9, 29, 13), (9, 43, 11), (9, 45, 13), (9, 48, 8), (9, 58, 8), (9, 60, 8), (10, 0, 8), (10, 5, 3), (10, 9, 8), (10, 12, 8), (10, 15, 11), (10, 19, 3), (10, 22, 18), (10, 29, 8), (10, 43, 11), (10, 45, 8), (10, 48, 8), (10, 58, 42), (10, 60, 8), (12, 0, 4), (12, 5, 4), (12, 9, 8), (12, 10, 8), (12, 15, 13), (12, 19, 3), (12, 22, 4), (12, 29, 13), (12, 43, 8), (12, 45, 13), (12, 48, 4), (12, 58, 8), (12, 60, 28), (15, 0, 3), (15, 5, 13), (15, 9, 11), (15, 10, 11), (15, 12, 13), (15, 19, 3), (15, 22, 23), (15, 29, 13), (15, 43, 11), (15, 45, 13), (15, 48, 3), (15, 58, 11), (15, 60, 13), (19, 0, 3), (19, 5, 3), (19, 9, 3), (19, 10, 3), (19, 12, 3), (19, 15, 3), (19, 22, 18), (19, 29, 17), (19, 43, 3), (19, 45, 3), (19, 48, 16), (19, 58, 18), (19, 60, 16), (22, 0, 4), (22, 5, 4), (22, 9, 3), (22, 10, 18), (22, 12, 4), (22, 15, 23), (22, 19, 18), (22, 29, 20), (22, 43, 3), (22, 45, 4), (22, 48, 16), (22, 58, 18), (22, 60, 20), (29, 0, 4), (29, 5, 13), (29, 9, 13), (29, 10, 8), (29, 12, 13), (29, 15, 13), (29, 19, 17), (29, 22, 20), (29, 43, 11), (29, 45, 13), (29, 48, 16), (29, 58, 24), (29, 60, 28), (43, 0, 3), (43, 5, 3), (43, 9, 11), (43, 10, 11), (43, 12, 8), (43, 15, 11), (43, 19, 3), (43, 22, 3), (43, 29, 11), (43, 45, 47), (43, 48, 40), (43, 58, 42), (43, 60, 40), (45, 0, 4), (45, 5, 13), (45, 9, 13), (45, 10, 8), (45, 12, 13), (45, 15, 13), (45, 19, 3), (45, 22, 4), (45, 29, 13), (45, 43, 47), (45, 48, 36), (45, 58, 40), (45, 60, 44), (48, 0, 16), (48, 5, 4), (48, 9, 8), (48, 10, 8), (48, 12, 4), (48, 15, 3), (48, 19, 16), (48, 22, 16), (48, 29, 16), (48, 43, 40), (48, 45, 36), (48, 58, 50), (48, 60, 56), (58, 0, 8), (58, 5, 3), (58, 9, 8), (58, 10, 42), (58, 12, 8), (58, 15, 11), (58, 19, 18), (58, 22, 18), (58, 29, 24), (58, 43, 42), (58, 45, 40), (58, 48, 50), (58, 60, 56), (60, 0, 4), (60, 5, 4), (60, 9, 8), (60, 10, 8), (60, 12, 28), (60, 15, 13), (60, 19, 16), (60, 22, 20), (60, 29, 28), (60, 43, 40), (60, 45, 44), (60, 48, 56), (60, 58, 56)]

def w (p q : Nat) : Nat := ((tbl.find? fun t => t.1 == p && t.2.1 == q).map (fun t => t.2.2)).getD 0

theorem pts_on : ∀ p ∈ pts,
    Nat.testBit ((3863533287 : Nat) + (339421871 : Nat) * 4294967296) (∑ i : Fin 6, if pt p i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pts_sep : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q →
    Nat.testBit ((3863533287 : Nat) + (339421871 : Nat) * 4294967296) (∑ i : Fin 6, if pt (w p q) i then 2 ^ (i : Nat) else 0) = false ∧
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

end PEqualNP.Outside.L_lib_6318_aux

open PEqualNP.Outside.L_lib_6318_aux in
theorem PEqualNP.Outside.L_lib_6318 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3863533287 : Nat) + (339421871 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
