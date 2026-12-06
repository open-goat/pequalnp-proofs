import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26078

theorem getD_map_lt (L : List ℕ) (f : ℕ → ℕ) (p : ℕ) (hp : p < L.length) :
    (L.map f).getD p 0 = f (L.getD p 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getD_eq_getElem _ _ hp, List.getElem_map]

theorem sort4 (P : ℕ → Prop)
    (H : ∀ a b c d : ℕ, a < b → b < c → c < d → P a → P b → P c → P d → False)
    (a b c d : ℕ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (ha : P a) (hb : P b) (hc : P c) (hd : P d) : False := by
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
  rcases Nat.lt_or_gt_of_ne had with h3 | h3 <;>
  rcases Nat.lt_or_gt_of_ne hbc with h4 | h4 <;>
  rcases Nat.lt_or_gt_of_ne hbd with h5 | h5 <;>
  rcases Nat.lt_or_gt_of_ne hcd with h6 | h6 <;>
  first
  | omega
  | exact H a b c d (by omega) (by omega) (by omega) ha hb hc hd
  | exact H a b d c (by omega) (by omega) (by omega) ha hb hd hc
  | exact H a c b d (by omega) (by omega) (by omega) ha hc hb hd
  | exact H a c d b (by omega) (by omega) (by omega) ha hc hd hb
  | exact H a d b c (by omega) (by omega) (by omega) ha hd hb hc
  | exact H a d c b (by omega) (by omega) (by omega) ha hd hc hb
  | exact H b a c d (by omega) (by omega) (by omega) hb ha hc hd
  | exact H b a d c (by omega) (by omega) (by omega) hb ha hd hc
  | exact H b c a d (by omega) (by omega) (by omega) hb hc ha hd
  | exact H b c d a (by omega) (by omega) (by omega) hb hc hd ha
  | exact H b d a c (by omega) (by omega) (by omega) hb hd ha hc
  | exact H b d c a (by omega) (by omega) (by omega) hb hd hc ha
  | exact H c a b d (by omega) (by omega) (by omega) hc ha hb hd
  | exact H c a d b (by omega) (by omega) (by omega) hc ha hd hb
  | exact H c b a d (by omega) (by omega) (by omega) hc hb ha hd
  | exact H c b d a (by omega) (by omega) (by omega) hc hb hd ha
  | exact H c d a b (by omega) (by omega) (by omega) hc hd ha hb
  | exact H c d b a (by omega) (by omega) (by omega) hc hd hb ha
  | exact H d a b c (by omega) (by omega) (by omega) hd ha hb hc
  | exact H d a c b (by omega) (by omega) (by omega) hd ha hc hb
  | exact H d b a c (by omega) (by omega) (by omega) hd hb ha hc
  | exact H d b c a (by omega) (by omega) (by omega) hd hb hc ha
  | exact H d c a b (by omega) (by omega) (by omega) hd hc ha hb
  | exact H d c b a (by omega) (by omega) (by omega) hd hc hb ha

end PEqualNP.Outside.L_lib_26078

theorem PEqualNP.Outside.L_lib_26078 : (∀ (Cl Cp : List (List ℕ)) (n : ℕ) (g : ℕ → ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
    Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
  let has : ℕ → ℕ → Prop := fun c v => ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v
  (∀ c : ℕ, c < Cl.length → (2 ≤ (Cl.getD c []).length ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) →
  (∀ v c1 c2 c3 c4 : ℕ, c1 < c2 → c2 < c3 → c3 < c4 → c4 < Cl.length →
     ¬ (has c1 v ∧ has c2 v ∧ has c3 v ∧ has c4 v)) →
  minl Cl → n < Cl.length →
  ¬ (cutting Cp Cl g ∧ sq Cp ∧ bad Cp)) := by
  intro Cl Cp n g naeL bad minl sq cutting has hCl h4 hmin hn hall
  obtain ⟨⟨hlen, hmap⟩, ⟨hsq1, hsq2⟩, hbad⟩ := hall
  simp only [naeL, bad, minl, has] at *
  have hf1 : ∀ l : ℕ, (2 * g (l / 2) + l % 2) / 2 = g (l / 2) := by intro l; omega
  have hf2 : ∀ l : ℕ, (2 * g (l / 2) + l % 2) % 2 = l % 2 := by intro l; omega

  have hL : ∀ c, c < Cp.length → (Cl.getD c []).length = (Cp.getD c []).length := by
    intro c hc; rw [← hmap c hc, List.length_map]
  have hV : ∀ c, c < Cp.length → ∀ p, p < (Cp.getD c []).length →
      (Cl.getD c []).getD p 0 / 2 = g ((Cp.getD c []).getD p 0 / 2) := by
    intro c hc p hp
    rw [← hmap c hc, PEqualNP.Outside.L_lib_26078.getD_map_lt _ _ _ hp, hf1]

  have hdist : ∀ c, c < Cp.length → ∀ p q, p < (Cp.getD c []).length → q < (Cp.getD c []).length →
      p ≠ q → g ((Cp.getD c []).getD p 0 / 2) ≠ g ((Cp.getD c []).getD q 0 / 2) := by
    intro c hc p q hp hq hpq
    have hc' : c < Cl.length := hlen ▸ hc
    have hd := (hCl c hc').2
    rw [← hV c hc p hp, ← hV c hc q hq]
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · exact (hd q (by rw [hL c hc]; exact hq)).2 p h
    · exact ((hd p (by rw [hL c hc]; exact hp)).2 q h).symm

  have hminCp : ∀ c, c < Cp.length → ∃ A : ℕ → Bool, ∀ d, d < Cp.length → d ≠ c →
      ∃ p : ℕ, p < (Cp.getD d []).length ∧ ∃ q : ℕ, q < (Cp.getD d []).length ∧
      (A ((Cp.getD d []).getD p 0 / 2) != ((Cp.getD d []).getD p 0 % 2 == 1)) ≠
      (A ((Cp.getD d []).getD q 0 / 2) != ((Cp.getD d []).getD q 0 % 2 == 1)) := by
    intro c hc
    obtain ⟨A, hA⟩ := hmin c (hlen ▸ hc)
    refine ⟨fun x => A (g x), ?_⟩
    intro d hd hdc
    obtain ⟨p, hp, q, hq, hne⟩ := hA d (hlen ▸ hd) hdc
    rw [← hmap d hd] at hp hq hne
    rw [List.length_map] at hp hq
    rw [PEqualNP.Outside.L_lib_26078.getD_map_lt _ _ _ hp,
      PEqualNP.Outside.L_lib_26078.getD_map_lt _ _ _ hq, hf1, hf1, hf2, hf2] at hne
    exact ⟨p, hp, q, hq, hne⟩

  have htwo : ∀ v, v < Cp.length → ∃ a b, a < Cp.length ∧ b < Cp.length ∧ a ≠ b ∧
      (∃ p, p < (Cp.getD a []).length ∧ (Cp.getD a []).getD p 0 / 2 = v) ∧
      (∃ p, p < (Cp.getD b []).length ∧ (Cp.getD b []).getD p 0 / 2 = v) := by
    intro v hv
    obtain ⟨c, hc, p, hp, hpv⟩ := hsq2 v hv
    by_contra hno
    have hone : ∀ d, d < Cp.length → d ≠ c → ∀ r, r < (Cp.getD d []).length →
        (Cp.getD d []).getD r 0 / 2 ≠ v := by
      intro d hd hdc r hr hrv
      exact hno ⟨c, d, hc, hd, Ne.symm hdc, ⟨p, hp, hpv⟩, ⟨r, hr, hrv⟩⟩
    obtain ⟨A, hA⟩ := hminCp c hc
    apply hbad
    refine ⟨Function.update A v (!A v), ?_⟩
    intro d hd
    by_cases hdc : d = c
    · subst hdc
      by_cases hsat : ∃ p : ℕ, p < (Cp.getD d []).length ∧ ∃ q : ℕ, q < (Cp.getD d []).length ∧
          (A ((Cp.getD d []).getD p 0 / 2) != ((Cp.getD d []).getD p 0 % 2 == 1)) ≠
          (A ((Cp.getD d []).getD q 0 / 2) != ((Cp.getD d []).getD q 0 % 2 == 1))
      · exfalso
        apply hbad
        refine ⟨A, fun e he => ?_⟩
        by_cases hed : e = d
        · subst hed; exact hsat
        · exact hA e he hed
      · have hlen2 : 2 ≤ (Cp.getD d []).length := by
          rw [← hL d hd]; exact (hCl d (hlen ▸ hd)).1
        obtain ⟨r, hr, hrp⟩ : ∃ r, r < (Cp.getD d []).length ∧ r ≠ p :=
          ⟨if p = 0 then 1 else 0, by split <;> omega, by split <;> omega⟩
        have hrv : (Cp.getD d []).getD r 0 / 2 ≠ v := by
          intro h
          apply hdist d hd r p hr hp hrp
          rw [h, hpv]
        have heq : (A ((Cp.getD d []).getD p 0 / 2) != ((Cp.getD d []).getD p 0 % 2 == 1)) =
            (A ((Cp.getD d []).getD r 0 / 2) != ((Cp.getD d []).getD r 0 % 2 == 1)) := by
          by_contra hh
          exact hsat ⟨p, hp, r, hr, hh⟩
        refine ⟨p, hp, r, hr, ?_⟩
        rw [Function.update_of_ne hrv, ← heq, hpv, Function.update_self]
        rw [hpv] at heq
        cases A v <;> cases ((Cp.getD d []).getD p 0 % 2 == 1) <;> decide
    · obtain ⟨p, hp, q, hq, hne⟩ := hA d hd hdc
      refine ⟨p, hp, q, hq, ?_⟩
      rw [Function.update_of_ne (hone d hd hdc p hp), Function.update_of_ne (hone d hd hdc q hq)]
      exact hne

  have hmaps : ∀ v ∈ Finset.range Cp.length, g v ∈ Finset.range n := by
    intro v hv
    rw [Finset.mem_range] at hv ⊢
    obtain ⟨c, hc, p, hp, hpv⟩ := hsq2 v hv
    have := ((hCl c (hlen ▸ hc)).2 p (by rw [hL c hc]; exact hp)).1
    rw [hV c hc p hp, hpv] at this
    exact this
  obtain ⟨v, hv, v', hv', hvv, hg⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp only [Finset.card_range]; omega) hmaps
  rw [Finset.mem_range] at hv hv'
  obtain ⟨a, b, ha, hb, hab, ⟨pa, hpa, hpav⟩, ⟨pb, hpb, hpbv⟩⟩ := htwo v hv
  obtain ⟨a', b', ha', hb', hab', ⟨pa', hpa', hpav'⟩, ⟨pb', hpb', hpbv'⟩⟩ := htwo v' hv'
  have hsep : ∀ c, c < Cp.length → ∀ p q, p < (Cp.getD c []).length → q < (Cp.getD c []).length →
      (Cp.getD c []).getD p 0 / 2 = v → (Cp.getD c []).getD q 0 / 2 = v' → False := by
    intro c hc p q hp hq hpv hqv
    have hpq : p ≠ q := by
      intro h; subst h; exact hvv (hpv ▸ hqv)
    apply hdist c hc p q hp hq hpq
    rw [hpv, hqv, hg]
  have hhas : ∀ c, c < Cp.length → ∀ p, p < (Cp.getD c []).length →
      g ((Cp.getD c []).getD p 0 / 2) = g v →
      c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = g v := by
    intro c hc p hp h
    exact ⟨hlen ▸ hc, p, by rw [hL c hc]; exact hp, by rw [hV c hc p hp, h]⟩
  refine PEqualNP.Outside.L_lib_26078.sort4
    (fun c => c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = g v)
    ?_ a b a' b' hab ?_ ?_ ?_ ?_ hab'
    (hhas a ha pa hpa (by rw [hpav])) (hhas b hb pb hpb (by rw [hpbv]))
    (hhas a' ha' pa' hpa' (by rw [hpav', hg])) (hhas b' hb' pb' hpb' (by rw [hpbv', hg]))
  · intro c1 c2 c3 c4 h12 h23 h34 h1 h2 h3 h4'
    exact h4 (g v) c1 c2 c3 c4 h12 h23 h34 h4'.1 ⟨h1.2, h2.2, h3.2, h4'.2⟩
  · intro h; subst h; exact hsep a ha pa pa' hpa hpa' hpav hpav'
  · intro h; subst h; exact hsep a ha pa pb' hpa hpb' hpav hpbv'
  · intro h; subst h; exact hsep b hb pb pa' hpb hpa' hpbv hpav'
  · intro h; subst h; exact hsep b hb pb pb' hpb hpb' hpbv hpbv'
