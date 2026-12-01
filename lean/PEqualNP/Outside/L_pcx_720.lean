import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_720

open PEqualNP.ProofComplexity

theorem lin_sat_iff {V : Type} [DecidableEq V] (a : V → Bool) (C : Clause V) :
    LinClauseSat a (linOfClause C) ↔ ∃ l ∈ C, a l.1 = l.2 := by
  unfold LinClauseSat linOfClause LinEqSat
  constructor
  · rintro ⟨q, hq, hs⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨l, hl, ?_⟩
    rw [Finset.filter_singleton] at hs
    cases h1 : a l.1 <;> cases h2 : l.2 <;> simp_all [Nat.odd_iff]
  · rintro ⟨l, hl, h⟩
    refine ⟨_, Finset.mem_image.2 ⟨l, hl, rfl⟩, ?_⟩
    rw [Finset.filter_singleton]
    cases h1 : a l.1 <;> cases h2 : l.2 <;> simp_all [Nat.odd_iff]

theorem res_sound {V : Type} [DecidableEq V] (a : V → Bool) {C D R : LinClause V}
    (h : IsLinResolvent C D R) (hC : LinClauseSat a C) (hD : LinClauseSat a D) :
    LinClauseSat a R := by
  obtain ⟨f, -, -, rfl⟩ := h
  obtain ⟨q, hq, hqs⟩ := hC
  obtain ⟨q', hq', hqs'⟩ := hD
  by_cases e1 : q = (f, false)
  · by_cases e2 : q' = (f, true)
    · subst e1 e2
      unfold LinEqSat at hqs hqs'
      exact absurd (hqs.1 (hqs'.2 rfl)) (by simp)
    · exact ⟨q', Finset.mem_union_right _ (Finset.mem_erase.2 ⟨e2, hq'⟩), hqs'⟩
  · exact ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨e1, hq⟩), hqs⟩

theorem len_filter {α : Type} [DecidableEq α] (l : List α) (x : α) (h : x ∈ l) :
    (l.filter (fun y => decide (y ≠ x))).length + 1 ≤ l.length := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.filter_cons]
    by_cases hy : y = x
    · subst hy
      have := List.length_filter_le (fun y' => decide (y' ≠ y)) l
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
        List.length_cons] at this ⊢
      omega
    · have hx : x ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hy
        · exact h
      have := ih hx
      simp only [ne_eq, hy, not_false_eq_true, decide_true, ite_true, List.length_cons] at this ⊢
      omega

theorem keep {β : Type} {π Ls : List β} {A : β} (hLs : ∀ L ∈ Ls, L ∈ A :: π) (hin : A ∉ Ls) :
    ∀ L ∈ Ls, L ∈ π := by
  intro L hL
  rcases List.mem_cons.1 (hLs L hL) with h | h
  · subst h; exact absurd hL hin
  · exact h

theorem count {V ι : Type} [DecidableEq V] [DecidableEq ι] (a : ι → V → Bool)
    (F : Set (LinClause V)) (T0 : Finset ι)
    (hax : ∀ L ∈ F, ∀ i ∈ T0, ∀ j ∈ T0, ¬ LinClauseSat (a i) L → ¬ LinClauseSat (a j) L → i = j)
    {π : List (LinClause V)} (hπ : IsLinDerivation F π) :
    ∀ (Ls : List (LinClause V)) (T : Finset ι), T ⊆ T0 → (∀ L ∈ Ls, L ∈ π) →
      (∀ i ∈ T, ∃ L ∈ Ls, ¬ LinClauseSat (a i) L) → 2 * T.card ≤ π.length + Ls.length := by
  induction hπ with
  | nil =>
    intro Ls T _ hLs hT
    have hT' : T = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨L, hL, -⟩ := hT i hi
      exact absurd (hLs L hL) (by simp)
    simp [hT']
  | @ax π A hπ hA ih =>
    intro Ls T hT0 hLs hT
    by_cases hin : A ∈ Ls
    · classical
      have h1 : (T.filter (fun i => ¬ LinClauseSat (a i) A)).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro i hi j hj
        simp only [Finset.mem_filter] at hi hj
        exact hax A hA i (hT0 hi.1) j (hT0 hj.1) hi.2 hj.2
      have h2 := Finset.card_filter_add_card_filter_not (s := T) (fun i => LinClauseSat (a i) A)
      have h3 := ih (Ls.filter (fun y => decide (y ≠ A))) (T.filter (fun i => LinClauseSat (a i) A))
        (fun i hi => hT0 (Finset.mem_filter.1 hi).1)
        (by
          intro L hL
          simp only [List.mem_filter, decide_eq_true_eq] at hL
          rcases List.mem_cons.1 (hLs L hL.1) with h | h
          · exact absurd h hL.2
          · exact h)
        (by
          intro i hi
          simp only [Finset.mem_filter] at hi
          obtain ⟨L, hL, hbad⟩ := hT i hi.1
          refine ⟨L, ?_, hbad⟩
          simp only [List.mem_filter, decide_eq_true_eq]
          refine ⟨hL, ?_⟩
          rintro rfl
          exact hbad hi.2)
      have h4 := len_filter Ls A hin
      simp only [List.length_cons]
      omega
    · have := ih Ls T hT0 (keep hLs hin) hT
      simp only [List.length_cons]
      omega
  | @res π C D R hπ hC hD hR ih =>
    intro Ls T hT0 hLs hT
    by_cases hin : R ∈ Ls
    · have h3 := ih (C :: D :: Ls.filter (fun y => decide (y ≠ R))) T hT0
        (by
          intro L hL
          simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hL
          rcases hL with rfl | rfl | ⟨hL1, hL2⟩
          · exact hC
          · exact hD
          · rcases List.mem_cons.1 (hLs L hL1) with h | h
            · exact absurd h hL2
            · exact h)
        (by
          intro i hi
          obtain ⟨L, hL, hbad⟩ := hT i hi
          by_cases hLR : L = R
          · subst hLR
            by_cases hc : LinClauseSat (a i) C
            · by_cases hd : LinClauseSat (a i) D
              · exact absurd (res_sound (a i) hR hc hd) hbad
              · exact ⟨D, by simp, hd⟩
            · exact ⟨C, by simp, hc⟩
          · exact ⟨L, by simp [hL, hLR], hbad⟩)
      have h4 := len_filter Ls R hin
      simp only [List.length_cons] at h3 ⊢
      omega
    · have := ih Ls T hT0 (keep hLs hin) hT
      simp only [List.length_cons]
      omega
  | @weak π C D hπ hC hCD ih =>
    intro Ls T hT0 hLs hT
    by_cases hin : D ∈ Ls
    · have h3 := ih (C :: Ls.filter (fun y => decide (y ≠ D))) T hT0
        (by
          intro L hL
          simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hL
          rcases hL with rfl | ⟨hL1, hL2⟩
          · exact hC
          · rcases List.mem_cons.1 (hLs L hL1) with h | h
            · exact absurd h hL2
            · exact h)
        (by
          intro i hi
          obtain ⟨L, hL, hbad⟩ := hT i hi
          by_cases hLD : L = D
          · subst hLD
            exact ⟨C, by simp, fun hc => hbad (hCD (a i) hc)⟩
          · exact ⟨L, by simp [hL, hLD], hbad⟩)
      have h4 := len_filter Ls D hin
      simp only [List.length_cons] at h3 ⊢
      omega
    · have := ih Ls T hT0 (keep hLs hin) hT
      simp only [List.length_cons]
      omega

/-- Each entry is `code * 4 ^ 27 + Σ col v * 4 ^ v`; colour 3 means uncoloured. Entry with code
`84 v` breaks only the vertex clause of `v`; entry with code `81 u + 3 w + c` breaks only the edge
clause of `(u, w)` in colour `c`. -/
def tbl : List ℕ := [
  11656379548303379, 1524865854344790044, 3038075329141276724, 4546834118307021028, 6062522778128761636, 7575364122562612260,
  9086453745517408292, 10597420210150817828, 12115080233138733092, 13626090967086727204, 15142801283417707617, 16647988689709125665,
  18161198164518195233, 19682429707873227873, 21195639185525249057, 22705347818000023588, 24218557296017735716, 25735267626826142753,
  27247175187261833252, 28760596111499023460, 30273877673415819300, 31787090446747189284, 33300241853196620900, 34813345775266119716,
  36329141273745511457, 37843195173472130081, 39357407430538772516, 65699575076749840, 83360753996354885, 95723572526754442,
  119672125485570692, 137757169114677777, 151320865003339874, 658761850058443416, 675857876996414089, 691752957805854738,
  928341865749894436, 947486580573013345, 961968952346411154, 1198530932741592164, 1216559142788556105, 1232202230377480722,
  1407834516080382308, 1430356916770767137, 1452790925987678226, 1578838404807350849, 1596923448382718484, 1614090051407577128,
  2172465692801303841, 2189420501206585444, 2208565133579518104, 2325623499778072722, 2346958237360104838, 2370694723320545304,
  2604806858820621665, 2621699751336559908, 2640913996273812120, 2819928820778287201, 2839064737307955236, 2857927904704202904,
  3090069749164823817, 3109285042076123224, 3126098517861684644, 3144113253367829641, 3163327979623416216, 3180149403533006436,
  3198226542853771657, 3217301081232114840, 3236159629832816929, 3252203732723189065, 3271410228467994648, 3288211062962349156,
  3307368467156047177, 3324331935826329624, 3337908414742368612, 3360038713073101385, 3378847787047791128, 3398363158335852641,
  3414328956132939081, 3433544232145911832, 3450357691032622436, 3900716822560134793, 3919930861608370840, 3938795251059134561,
  4873485828779754532, 4892677871614824801, 4909491321138996873, 4928668664884167969, 4945623473223389284, 4963567227973817737,
  5144810112771494945, 5161716204798297188, 5172534395638470022, 6387803607806317665, 6404779032517558564, 6422700795701651017,
  6440738491584562212, 6459930539796205921, 6476494197041224329, 6874227002418988065, 6891185109303578980, 6908808424109730377,
  6928339810471907425, 6945158692147119396, 6963165737403176585, 7955158326794518561, 7971971710461236580, 7989703671862876809,
  8009201453498499224, 8026014974650766729, 8036753052743129670, 8550407190155165985, 8568206423356363876, 8582059504859351058,
  8604239592182268001, 8622460371315528996, 8639705401317787800, 9522340287729436001, 9539295099839860772, 9552576423129554968,
  9576454121744629784, 9593267643837207881, 9610968201878137225, 9899512351120770340, 9917529291981477513, 9928264895849458310,
  9954654512924132385, 9971560599045362788, 9989301905312541257, 11089663593319890968, 11106477121854920009, 11119687809879091846,
  11143636119759947105, 11160520236315530532, 11173754247899678872, 11574922114499874852, 11594066794802856033, 11608478433869332626,
  11622002873510199585, 11644516469093519716, 11666124328711913496, 12657763992209461345, 12675425241363715425, 12691497140984900169,
  12710961457402216737, 12727780888304243812, 12745757146426795337, 12927624896620790817, 12945986392659415396, 12959557655547478546,
  13736579233503860068, 13755794646877077537, 13772294256228657481, 13953929594655613592, 13970452640099035529, 13988498375491279433,
  15303831972414379401, 15323023881642058264, 15339931413195542628, 16708672550352542345, 16727605320533150360, 16746152088647504225,
  21348333960703878473, 21370021845081301016, 21392698606881166628, 22761760242722563721, 22780984865643963032, 22790929919592710433,
  27356597007918634337, 27373557314365964324, 27391211966061435273, 27573330510360954209, 27591692714266333220, 27608864970296525464,
  28922399554406017609, 28941909429693587480, 28958754220225418340, 30327838130300147337, 30347054230932685464, 30363877853985326372,
  34968499619708103302, 34991076047527747730, 35013699338072555809, 36380185647341001097, 36399612029452814488, 36419033840775872609]

def look (k : ℕ) : ℕ := (tbl.find? (fun t => decide (t / 4 ^ 27 = k))).getD 0

def asg (k : ℕ) (p : Fin 27 × Fin 3) : Bool := decide (look k / 4 ^ p.1.val % 4 = p.2.val)

def Efs : Finset (Fin 27 × Fin 27) := {(0, 1), (0, 2), (0, 12), (0, 17), (0, 22), (0, 26), (1, 2), (1, 13), (1, 16), (1, 21), (1, 25), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 18), (3, 9), (3, 10), (3, 14), (4, 10), (4, 11), (4, 19), (4, 20), (5, 12), (5, 13), (5, 23), (5, 24), (6, 14), (6, 15), (6, 21), (6, 22), (7, 16), (7, 17), (7, 25), (7, 26), (8, 18), (8, 19), (8, 23), (9, 11), (9, 15), (10, 13), (11, 12), (14, 17), (15, 16), (18, 20), (18, 24), (19, 22), (20, 21), (23, 26), (24, 25)}

def T0 : Finset ℕ := (tbl.map (fun t => t / 4 ^ 27)).toFinset

theorem K0 : ∀ t ∈ tbl, look (t / 4 ^ 27) = t := by decide +kernel

theorem K1 : ∀ t ∈ tbl, ∀ v : Fin 27, t / 4 ^ v.val % 4 = 3 → t / 4 ^ 27 = 84 * v.val := by
  decide +kernel

theorem K2 : ∀ t ∈ tbl, ∀ e ∈ Efs, ∀ c : Fin 3, t / 4 ^ e.1.val % 4 = c.val →
    t / 4 ^ e.2.val % 4 = c.val → t / 4 ^ 27 = 81 * e.1.val + 3 * e.2.val + c.val := by
  decide +kernel

theorem T0card : T0.card = 186 := by decide +kernel

theorem asg_eq (i : ℕ) (hi : i ∈ T0) :
    ∃ t ∈ tbl, i = t / 4 ^ 27 ∧ ∀ p, asg i p = decide (t / 4 ^ p.1.val % 4 = p.2.val) := by
  simp only [T0, List.mem_toFinset, List.mem_map] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  exact ⟨t, ht, rfl, fun p => by simp only [asg, K0 t ht]⟩

theorem vert_bad (v : Fin 27) (i : ℕ) (hi : i ∈ T0)
    (hb : ¬ LinClauseSat (asg i)
      (linOfClause (Finset.univ.image (fun c : Fin 3 => ((v, c), true))))) :
    i = 84 * v.val := by
  obtain ⟨t, ht, rfl, ha⟩ := asg_eq i hi
  rw [lin_sat_iff] at hb
  have h0 : ∀ c : Fin 3, t / 4 ^ v.val % 4 ≠ c.val := by
    intro c hc
    apply hb
    refine ⟨((v, c), true), Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [ha]
    simpa using hc
  have a0 : t / 4 ^ v.val % 4 ≠ 0 := h0 ⟨0, by decide⟩
  have a1 : t / 4 ^ v.val % 4 ≠ 1 := h0 ⟨1, by decide⟩
  have a2 : t / 4 ^ v.val % 4 ≠ 2 := h0 ⟨2, by decide⟩
  have h4 : t / 4 ^ v.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  exact K1 t ht v (by omega)

theorem edge_bad (e : Fin 27 × Fin 27) (he : e ∈ Efs) (c : Fin 3) (i : ℕ) (hi : i ∈ T0)
    (hb : ¬ LinClauseSat (asg i) (linOfClause {((e.1, c), false), ((e.2, c), false)})) :
    i = 81 * e.1.val + 3 * e.2.val + c.val := by
  obtain ⟨t, ht, rfl, ha⟩ := asg_eq i hi
  rw [lin_sat_iff] at hb
  have h1 : t / 4 ^ e.1.val % 4 = c.val := by
    by_contra hne
    apply hb
    refine ⟨((e.1, c), false), by simp, ?_⟩
    rw [ha]
    simpa using hne
  have h2 : t / 4 ^ e.2.val % 4 = c.val := by
    by_contra hne
    apply hb
    refine ⟨((e.2, c), false), by simp, ?_⟩
    rw [ha]
    simpa using hne
  exact K2 t ht e he c h1 h2

theorem amo_ok (v : Fin 27) (c c' : Fin 3) (hcc : c ≠ c') (i : ℕ) (hi : i ∈ T0) :
    LinClauseSat (asg i) (linOfClause {((v, c), false), ((v, c'), false)}) := by
  obtain ⟨t, ht, rfl, ha⟩ := asg_eq i hi
  rw [lin_sat_iff]
  by_contra hb
  have h1 : t / 4 ^ v.val % 4 = c.val := by
    by_contra hne
    apply hb
    refine ⟨((v, c), false), by simp, ?_⟩
    rw [ha]
    simpa using hne
  have h2 : t / 4 ^ v.val % 4 = c'.val := by
    by_contra hne
    apply hb
    refine ⟨((v, c'), false), by simp, ?_⟩
    rw [ha]
    simpa using hne
  exact hcc (Fin.ext (h1.symm.trans h2))

theorem final (n : ℕ) (h : 2 * 186 ≤ n + 1) : ¬ n ≤ 300 := by omega

end PEqualNP.Outside.L_pcx_720

theorem PEqualNP.Outside.L_pcx_720 : (¬ (∃ π : List (PEqualNP.ProofComplexity.LinClause (Fin 27 × Fin 3)), PEqualNP.ProofComplexity.IsLinRefutation (({C | ∃ v : Fin 27, C = Finset.univ.image (fun c : Fin 3 => ((v, c), true))} ∪ {C | ∃ (v : Fin 27) (c c' : Fin 3), c ≠ c' ∧ C = {((v, c), false), ((v, c'), false)}} ∪ {C | ∃ e ∈ ({(0, 1), (0, 2), (0, 12), (0, 17), (0, 22), (0, 26), (1, 2), (1, 13), (1, 16), (1, 21), (1, 25), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 18), (3, 9), (3, 10), (3, 14), (4, 10), (4, 11), (4, 19), (4, 20), (5, 12), (5, 13), (5, 23), (5, 24), (6, 14), (6, 15), (6, 21), (6, 22), (7, 16), (7, 17), (7, 25), (7, 26), (8, 18), (8, 19), (8, 23), (9, 11), (9, 15), (10, 13), (11, 12), (14, 17), (15, 16), (18, 20), (18, 24), (19, 22), (20, 21), (23, 26), (24, 25)} : Finset (Fin 27 × Fin 27)), ∃ c : Fin 3, C = {((e.1, c), false), ((e.2, c), false)}}) : Set (PEqualNP.ProofComplexity.Clause (Fin 27 × Fin 3))) π ∧ π.length ≤ 300)) := by
  rintro ⟨π, ⟨hder, hemp⟩, hlen⟩
  have key := PEqualNP.Outside.L_pcx_720.count PEqualNP.Outside.L_pcx_720.asg _
    PEqualNP.Outside.L_pcx_720.T0 ?hax hder [∅] PEqualNP.Outside.L_pcx_720.T0
    (Finset.Subset.refl _) (by simpa using hemp) ?cover
  · rw [PEqualNP.Outside.L_pcx_720.T0card] at key
    simp only [List.length_singleton] at key
    exact PEqualNP.Outside.L_pcx_720.final _ key hlen
  case hax =>
    intro L hL i hi j hj hbi hbj
    obtain ⟨C, hC, rfl⟩ := hL
    simp only [Set.mem_union, Set.mem_setOf_eq] at hC
    rcases hC with (⟨v, rfl⟩ | ⟨v, c, c', hcc, rfl⟩) | ⟨e, he, c, rfl⟩
    · rw [PEqualNP.Outside.L_pcx_720.vert_bad v i hi hbi,
        PEqualNP.Outside.L_pcx_720.vert_bad v j hj hbj]
    · exact absurd (PEqualNP.Outside.L_pcx_720.amo_ok v c c' hcc i hi) hbi
    · rw [PEqualNP.Outside.L_pcx_720.edge_bad e he c i hi hbi,
        PEqualNP.Outside.L_pcx_720.edge_bad e he c j hj hbj]
  case cover =>
    intro i _
    exact ⟨∅, by simp, fun ⟨q, hq, _⟩ => by simp at hq⟩
