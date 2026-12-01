import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115635_aux

private abbrev Bin (α : Type) := Bool × (α → Bool) × (α → Bool)

private def bop (c a b : Bool) : Bool := if a = c then c else b

private lemma bop_comm (c a b : Bool) : bop c a b = bop c b a := by
  cases c <;> cases a <;> cases b <;> rfl

private lemma bop_diag (c a : Bool) : bop c a a = a := by
  cases c <;> cases a <;> rfl

private lemma bop_mono (c : Bool) {a b d e : Bool} (ha : a ≤ d) (hb : b ≤ e) :
    bop c a b ≤ bop c d e := by
  revert ha hb
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide +revert

private lemma bool_ne_cases {a b : Bool} (h : ¬ a ≤ b) : a = true ∧ b = false := by
  revert h
  cases a <;> cases b <;> decide +revert

private def out {α : Type} (g : Bin α) : α → Bool :=
  fun x => bop g.1 (g.2.1 x) (g.2.2 x)

private def avail {α : Type} (I : Set (α → Bool)) (gs : List (Bin α)) : Set (α → Bool) :=
  {w | w ∈ I ∨ ∃ g ∈ gs, out g = w}

private lemma avail_init {α : Type} {I : Set (α → Bool)} {gs : List (Bin α)}
    {w : α → Bool} (h : w ∈ I) : w ∈ avail I gs := Or.inl h

private lemma avail_gate {α : Type} {I : Set (α → Bool)} {gs : List (Bin α)}
    {g : Bin α} (h : g ∈ gs) : out g ∈ avail I gs := Or.inr ⟨g, h, rfl⟩

private lemma avail_nil {α : Type} (I : Set (α → Bool)) : avail I [] = I := by
  ext w
  simp [avail]

private lemma avail_cons {α : Type} (I : Set (α → Bool)) (g : Bin α) (gs : List (Bin α)) :
    avail I (g :: gs) = avail (insert (out g) I) gs := by
  ext w
  simp only [avail, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨g', rfl | hg', rfl⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨g', hg', rfl⟩
  · rintro ((rfl | h) | ⟨g', hg', rfl⟩)
    · exact Or.inr ⟨g, Or.inl rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨g', Or.inr hg', rfl⟩

private lemma avail_append {α : Type} (I : Set (α → Bool)) (gs hs : List (Bin α)) :
    avail I (gs ++ hs) = avail (avail I gs) hs := by
  induction gs generalizing I with
  | nil => simp [avail_nil]
  | cons g gs ih => simp only [List.cons_append, avail_cons, ih]

private def well {α : Type} (I : Set (α → Bool)) : List (Bin α) → Prop
  | [] => True
  | g :: gs => g.2.1 ∈ I ∧ g.2.2 ∈ I ∧ well (insert (out g) I) gs

private lemma well_append {α : Type} (I : Set (α → Bool)) (gs hs : List (Bin α)) :
    well I (gs ++ hs) ↔ well I gs ∧ well (avail I gs) hs := by
  induction gs generalizing I with
  | nil => simp [well, avail_nil]
  | cons g gs ih => simp [well, avail_cons, ih, and_assoc]

private def realizes {α : Type} (I : Set (α → Bool)) (gs : List (Bin α)) (f : α → Bool) : Prop :=
  well I gs ∧ f ∈ avail I gs

private def least {α : Type} (I : Set (α → Bool)) (gs : List (Bin α)) (f : α → Bool) : Prop :=
  realizes I gs f ∧ ∀ hs, realizes I hs f → gs.length ≤ hs.length

private lemma exists_least {α : Type} {I : Set (α → Bool)} {gs : List (Bin α)} {f : α → Bool}
    (h : realizes I gs f) :
    ∃ hs, least I hs f ∧ hs.length ≤ gs.length := by
  classical
  let P := fun t => ∃ hs : List (Bin α), realizes I hs f ∧ hs.length = t
  have hex : ∃ t, P t := ⟨gs.length, gs, h, rfl⟩
  obtain ⟨hs, whs, hlen⟩ := Nat.find_spec hex
  refine ⟨hs, ⟨whs, ?_⟩, ?_⟩
  · intro ks hk
    rw [hlen]
    exact Nat.find_min' hex ⟨ks, hk, rfl⟩
  · rw [hlen]
    exact Nat.find_min' hex ⟨gs, h, rfl⟩

private def fresh {α : Type} (I : Set (α → Bool)) (gs : List (Bin α)) : Prop :=
  ∀ pre g post, gs = pre ++ g :: post → out g ∉ avail I pre

private lemma least_fresh {α : Type} {I : Set (α → Bool)} {gs : List (Bin α)} {f : α → Bool}
    (h : least I gs f) : fresh I gs := by
  intro pre g post he hm
  subst gs
  have heq : insert (out g) (avail I pre) = avail I pre := Set.insert_eq_of_mem hm
  obtain ⟨⟨hw, hf⟩, hmin⟩ := h
  rw [well_append] at hw
  rw [avail_append, avail_cons, heq] at hf
  have hr := hw.2.2.2
  rw [heq] at hr
  have hs := hmin (pre ++ post)
    ⟨(well_append _ _ _).mpr ⟨hw.1, hr⟩, by rw [avail_append]; exact hf⟩
  simp at hs

private lemma fresh_nodup {α : Type} {I : Set (α → Bool)} {gs : List (Bin α)}
    (h : fresh I gs) : gs.Nodup := by
  induction gs generalizing I with
  | nil => simp
  | cons g gs ih =>
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hg
      obtain ⟨pre, post, hgs⟩ := List.append_of_mem hg
      exact h (g :: pre) g post (by rw [hgs]; rfl) (avail_gate (by simp))
    · apply ih (I := insert (out g) I)
      intro pre e post hgs
      rw [← avail_cons]
      exact h (g :: pre) e post (by rw [hgs]; rfl)

private lemma prefix_args {α : Type} {I : Set (α → Bool)} {gs pre post : List (Bin α)} {g : Bin α}
    (h : well I gs) (e : gs = pre ++ g :: post) :
    g.2.1 ∈ avail I pre ∧ g.2.2 ∈ avail I pre := by
  rw [e, well_append] at h
  exact ⟨h.2.1, h.2.2.1⟩

private lemma avail_ind {α : Type} {I : Set (α → Bool)} {gs : List (Bin α)}
    (h : well I gs) (P : (α → Bool) → Prop)
    (hN : ∀ w ∈ I, P w)
    (hG : ∀ g ∈ gs, P g.2.1 → P g.2.2 → P (out g)) :
    ∀ w ∈ avail I gs, P w := by
  induction gs generalizing I with
  | nil => simpa [avail_nil] using hN
  | cons g gs ih =>
    rw [avail_cons]
    apply ih h.2.2
    · intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact hG g (by simp) (hN _ h.1) (hN _ h.2.1)
      · exact hN _ hw
    · exact fun g' hg' => hG g' (List.mem_cons_of_mem _ hg')

private lemma simulate {α β : Type} {I : Set (α → Bool)} {J : Set (β → Bool)}
    {gs : List (Bin α)} (h : well I gs)
    (R : Set (α → Bool) → Set (β → Bool) → Prop) (cost : Bin α → ℕ)
    (hi : R I J)
    (hs : ∀ g ∈ gs, ∀ I' J', R I' J' → g.2.1 ∈ I' → g.2.2 ∈ I' →
      ∃ ks, well J' ks ∧ ks.length ≤ cost g ∧ R (insert (out g) I') (avail J' ks)) :
    ∃ ks, well J ks ∧ ks.length ≤ (gs.map cost).sum ∧ R (avail I gs) (avail J ks) := by
  induction gs generalizing I J with
  | nil => exact ⟨[], trivial, by simp, by simpa [avail_nil] using hi⟩
  | cons g gs ih =>
    obtain ⟨first, hf, hfl, hR⟩ := hs g (by simp) I J hi h.1 h.2.1
    obtain ⟨rest, hr, hrl, hR'⟩ := ih h.2.2 hR (fun e he => hs e (List.mem_cons_of_mem _ he))
    refine ⟨first ++ rest, (well_append _ _ _).mpr ⟨hf, hr⟩, ?_, ?_⟩
    · simp only [List.length_append, List.map_cons, List.sum_cons]
      omega
    · simpa only [avail_cons, avail_append] using hR'

private noncomputable def sel {α : Type} (gs : List (Bin α)) (p : Bin α → Prop) :
    Finset (Bin α) := by
  classical
  exact gs.toFinset.filter p

private lemma mem_sel {α : Type} {gs : List (Bin α)} {p : Bin α → Prop} {g : Bin α} :
    g ∈ sel gs p ↔ g ∈ gs ∧ p g := by
  classical
  simp [sel]

private lemma sel_subset {α : Type} {gs hs : List (Bin α)} {p q : Bin α → Prop}
    (h : ∀ g ∈ gs, p g → g ∈ hs ∧ q g) : sel gs p ⊆ sel hs q :=
  fun g hg => mem_sel.mpr (h g (mem_sel.mp hg).1 (mem_sel.mp hg).2)

private lemma sel_cons_card {α : Type} (g : Bin α) (gs : List (Bin α)) (p : Bin α → Prop)
    [DecidablePred p]
    (hg : g ∉ gs) : (sel (g :: gs) p).card = (if p g then 1 else 0) + (sel gs p).card := by
  classical
  by_cases hp : p g
  · have he : sel (g :: gs) p = insert g (sel gs p) := by
      ext v
      simp only [mem_sel, List.mem_cons, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, hv'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hv, hv'⟩
      · rintro (rfl | ⟨hv, hv'⟩)
        · exact ⟨Or.inl rfl, hp⟩
        · exact ⟨Or.inr hv, hv'⟩
    rw [he, Finset.card_insert_of_notMem (fun hm => hg (mem_sel.mp hm).1), ite_eq_left hp, Nat.add_comm]
  · have he : sel (g :: gs) p = sel gs p := by
      ext v
      simp only [mem_sel, List.mem_cons]
      constructor
      · rintro ⟨rfl | hv, hq⟩
        · exact False.elim (hp hq)
        · exact ⟨hv, hq⟩
      · exact fun hv => ⟨Or.inr hv.1, hv.2⟩
    simp [he, hp]

private noncomputable def skipCost {α : Type} (p : Bin α → Prop) (g : Bin α) : ℕ := by
  classical
  exact if p g then 0 else 1

private lemma skip_count {α : Type} (gs : List (Bin α)) (p : Bin α → Prop) (hn : gs.Nodup) :
    (gs.map (skipCost p)).sum + (sel gs p).card = gs.length := by
  classical
  induction gs with
  | nil => simp [sel]
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := List.nodup_cons.mp hn
    have h := ih hgs
    rw [sel_cons_card _ _ _ hg, List.map_cons, List.sum_cons, List.length_cons]
    by_cases hp : p g <;> simp [skipCost, hp] <;> omega

private def constant {α : Type} (w : α → Bool) : Prop := ∃ c, w = fun _ => c

private def lit {ι : Type} (i : ι) (s : Bool) : (ι → Bool) → Bool :=
  fun x => x i == s

private def initials (ι : Type) : Set ((ι → Bool) → Bool) :=
  {w | constant w ∨ ∃ i s, w = lit i s}

private lemma init_const {ι : Type} (c : Bool) : (fun _ : ι → Bool => c) ∈ initials ι :=
  Or.inl ⟨c, rfl⟩

private lemma init_lit {ι : Type} (i : ι) (s : Bool) : lit i s ∈ initials ι :=
  Or.inr ⟨i, s, rfl⟩

private def reads {α : Type} (g : Bin α) (w : α → Bool) : Prop :=
  g.2.1 = w ∨ g.2.2 = w

private lemma out_left {α : Type} (g : Bin α) (x : α) (h : g.2.1 x = g.1) :
    out g x = g.1 := by simp [out, bop, h]

private lemma out_right {α : Type} (g : Bin α) (x : α) (h : g.2.2 x = g.1) :
    out g x = g.1 := by
  rw [out, bop_comm]
  simp [bop, h]

private lemma out_left_ne {α : Type} (g : Bin α) (x : α) (h : g.2.1 x ≠ g.1) :
    out g x = g.2.2 x := by simp [out, bop, h]

private lemma out_right_ne {α : Type} (g : Bin α) (x : α) (h : g.2.2 x ≠ g.1) :
    out g x = g.2.1 x := by
  rw [out, bop_comm]
  simp [bop, h]

private lemma out_mono {α : Type} (g : Bin α) (u v : α)
    (ha : g.2.1 u ≤ g.2.1 v) (hb : g.2.2 u ≤ g.2.2 v) :
    out g u ≤ out g v := bop_mono _ ha hb

private lemma no_init_output {ι : Type} {gs : List (Bin (ι → Bool))} {f : (ι → Bool) → Bool}
    (hm : least (initials ι) gs f) {g : Bin (ι → Bool)} (hg : g ∈ gs) :
    out g ∉ initials ι := by
  obtain ⟨pre, post, he⟩ := List.append_of_mem hg
  exact fun hi => least_fresh hm pre g post he (avail_init hi)

private lemma no_same_pins {ι : Type} {gs : List (Bin (ι → Bool))} {f : (ι → Bool) → Bool}
    (hm : least (initials ι) gs f) {g : Bin (ι → Bool)} (hg : g ∈ gs) :
    g.2.1 ≠ g.2.2 := by
  obtain ⟨pre, post, he⟩ := List.append_of_mem hg
  intro hp
  have ho : out g = g.2.2 := by funext x; simp [out, hp, bop_diag]
  apply least_fresh hm pre g post he
  rw [ho]
  exact (prefix_args hm.1.1 he).2

private lemma no_const_pin {ι : Type} {gs : List (Bin (ι → Bool))} {f : (ι → Bool) → Bool}
    (hm : least (initials ι) gs f) {g : Bin (ι → Bool)} (hg : g ∈ gs)
    {w : (ι → Bool) → Bool} (hr : reads g w) : ¬ constant w := by
  obtain ⟨pre, post, he⟩ := List.append_of_mem hg
  rintro ⟨c, rfl⟩
  have hargs := prefix_args hm.1.1 he
  apply least_fresh hm pre g post he
  by_cases hc : c = g.1
  · have ho : out g = fun _ => g.1 := by
      funext x
      rcases hr with h | h
      · exact out_left g x (by rw [h]; exact hc)
      · exact out_right g x (by rw [h]; exact hc)
    exact ho ▸ avail_init (init_const _)
  · rcases hr with h | h
    · have ho : out g = g.2.2 := funext fun x => out_left_ne g x (by rw [h]; exact hc)
      exact ho ▸ hargs.2
    · have ho : out g = g.2.1 := funext fun x => out_right_ne g x (by rw [h]; exact hc)
      exact ho ▸ hargs.1

private lemma lit_eq {ι : Type} {i j : ι} {s t : Bool} (h : lit i s = lit j t) :
    i = j ∧ s = t := by
  classical
  have hst := congrFun h (fun _ => s)
  have e : s = t := by
    change (s == s) = (s == t) at hst
    cases s <;> cases t <;> simp_all
  refine ⟨?_, e⟩
  subst t
  by_contra hij
  have hel := congrFun h (fun k => if k = i then s else !s)
  cases s <;> simp [lit, Ne.symm hij] at hel

private lemma no_two_rails {ι : Type} {gs : List (Bin (ι → Bool))} {f : (ι → Bool) → Bool}
    (hm : least (initials ι) gs f) {g : Bin (ι → Bool)} (hg : g ∈ gs)
    {i : ι} {s t : Bool} (ha : g.2.1 = lit i s) (hb : g.2.2 = lit i t) : False := by
  by_cases h : s = t
  · exact no_same_pins hm hg (ha.trans (h ▸ hb.symm))
  · have he : out g = fun _ => g.1 := by
      funext x
      simp only [out, ha, hb, lit]
      generalize g.1 = c
      generalize x i = u
      revert h
      cases c <;> cases u <;> cases s <;> cases t <;> decide
    apply no_init_output hm hg
    rw [he]
    exact init_const _

private def cstAt {ι : Type} (i : ι) (b : Bool) (w : (ι → Bool) → Bool) : Prop :=
  ∃ c, ∀ x, x i = b → w x = c

private lemma forced_literal {ι : Type} (i : ι) (b s : Bool) :
    cstAt i b (lit i s) := ⟨b == s, fun x hx => by simp [lit, hx]⟩

private def flips {ι : Type} [DecidableEq ι] (f : (ι → Bool) → Bool) : Prop :=
  ∀ x i, f (Function.update x i (!x i)) = !f x

private lemma another {ι : Type} [Fintype ι] (hn : 2 ≤ Fintype.card ι) (i : ι) :
    ∃ k, k ≠ i := by
  classical
  by_contra! h
  have hs : (Finset.univ : Finset ι) ⊆ {i} := by intro j _; simp [h j]
  have hl := Finset.card_le_card hs
  simp at hl
  omega

private lemma third {ι : Type} [Fintype ι] (hn : 3 ≤ Fintype.card ι) (i j : ι) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  classical
  by_contra! h
  have hs : (Finset.univ : Finset ι) ⊆ {i, j} := by
    intro k _
    by_cases e : k = i
    · simp [e]
    · simp [h k e]
  have hl := Finset.card_le_card hs
  have hu := Finset.card_insert_le i ({j} : Finset ι)
  simp only [Finset.card_univ, Finset.card_singleton] at hl hu
  omega

private lemma not_const_on_bit {ι : Type} [DecidableEq ι] [Fintype ι]
    {f : (ι → Bool) → Bool} (hf : flips f) (hn : 2 ≤ Fintype.card ι) (i : ι) (b : Bool) :
    ¬ cstAt i b f := by
  obtain ⟨k, hk⟩ := another hn i
  rintro ⟨c, hc⟩
  let u : ι → Bool := fun _ => b
  have e := hf u k
  rw [hc _ (Function.update_of_ne (Ne.symm hk) _ _), hc u rfl] at e
  cases c <;> contradiction

private lemma not_lit {ι : Type} [DecidableEq ι] [Fintype ι]
    {f : (ι → Bool) → Bool} (hf : flips f) (hn : 2 ≤ Fintype.card ι) (i : ι) (s : Bool) :
    f ≠ lit i s := fun e => not_const_on_bit hf hn i false (e ▸ forced_literal i false s)

private def edge {ι : Type} (i : ι) (s : Bool) (u v : ι → Bool) : Prop :=
  u i = s ∧ v i = !s ∧ ∀ j, j ≠ i → u j = v j

private lemma descending_edge {ι : Type} [DecidableEq ι] {f : (ι → Bool) → Bool}
    (hf : flips f) {i k : ι} (hki : k ≠ i) (s : Bool) (p : ι → Bool) :
    ∃ u v, edge i s u v ∧ f u = true ∧ f v = false ∧
      ∀ j, j ≠ i → j ≠ k → u j = p j := by
  let w := Function.update p i s
  let u := if f w then w else Function.update w k (!w k)
  have hui : u i = s := by
    unfold u
    split <;> simp [w, Function.update_of_ne (Ne.symm hki)]
  have hu : f u = true := by
    cases he : f w
    · simp [u, he, hf w k]
    · simp [u, he]
  let v := Function.update u i (!s)
  have ev : f v = false := by
    have h := hf u i
    rw [hui, hu] at h
    exact h
  refine ⟨u, v, ⟨hui, by simp [v], ?_⟩, hu, ev, ?_⟩
  · intro j hj
    simp [v, Function.update_of_ne hj]
  · intro j hji hjk
    unfold u
    split <;> simp [w, Function.update_of_ne hji, Function.update_of_ne hjk]

private lemma other_literal_mono {ι : Type} {i j : ι} {s t : Bool} {u v : ι → Bool}
    (h : edge i s u v) (hne : lit j t ≠ lit i s) : lit j t u ≤ lit j t v := by
  by_cases e : j = i
  · subst j
    have ht : t ≠ s := fun eq => hne (by rw [eq])
    simp only [lit, h.1, h.2.1]
    revert ht
    cases s <;> cases t <;> decide
  · simp [lit, h.2.2 j e]

private lemma rail_edge_mono {ι : Type} {f : (ι → Bool) → Bool} {gs : List (Bin (ι → Bool))}
    (h : realizes (initials ι) gs f) {i : ι} {s : Bool} {u v : ι → Bool}
    (he : edge i s u v) (hne : f ≠ lit i s)
    (hg : ∀ g ∈ gs, reads g (lit i s) → out g u ≤ out g v) :
    f u ≤ f v := by
  refine (avail_ind h.1 (fun w => w ≠ lit i s → w u ≤ w v) ?_ ?_ f h.2) hne
  · intro w hw hn
    rcases hw with ⟨c, rfl⟩ | ⟨j, t, rfl⟩
    · exact le_rfl
    · exact other_literal_mono he hn
  · intro g hm ha hb _
    by_cases hr : reads g (lit i s)
    · exact hg g hm hr
    · exact out_mono g _ _ (ha (fun h => hr (Or.inl h))) (hb (fun h => hr (Or.inr h)))

private lemma rail_read {ι : Type} [DecidableEq ι] [Fintype ι]
    {f : (ι → Bool) → Bool} {gs : List (Bin (ι → Bool))}
    (h : realizes (initials ι) gs f) (hf : flips f) (hn : 2 ≤ Fintype.card ι)
    (i : ι) (s : Bool) : ∃ g ∈ gs, reads g (lit i s) := by
  obtain ⟨k, hk⟩ := another hn i
  obtain ⟨u, v, he, hu, hv, _⟩ := descending_edge hf hk s (fun _ => false)
  by_contra! hno
  have hl := rail_edge_mono h he (not_lit hf hn i s) (fun g hg hr => (hno g hg hr).elim)
  rw [hu, hv] at hl
  exact (by decide : ¬ true ≤ false) hl

private lemma sole_rail_edge {ι : Type} [DecidableEq ι] [Fintype ι]
    {f : (ι → Bool) → Bool} {gs : List (Bin (ι → Bool))}
    (h : realizes (initials ι) gs f) (hf : flips f) (hn : 2 ≤ Fintype.card ι)
    {g : Bin (ι → Bool)} {i : ι} {s : Bool}
    (hg : ∀ g' ∈ gs, reads g' (lit i s) → g' = g)
    {u v : ι → Bool} (he : edge i s u v) (hu : f u = true) (hv : f v = false) :
    out g u = true ∧ out g v = false := by
  apply bool_ne_cases
  intro hl
  have hf' := rail_edge_mono h he (not_lit hf hn i s) (fun g' hm hr => hg g' hm hr ▸ hl)
  rw [hu, hv] at hf'
  exact (by decide : ¬ true ≤ false) hf'

private def enter {α : Type} (P : (α → Bool) → Prop) (g : Bin α) : Prop :=
  P g.2.1 ∨ P g.2.2

private def dead {ι : Type} (i : ι) (b : Bool) (g : Bin (ι → Bool)) : Prop :=
  cstAt i b (out g) ∨ enter (cstAt i b) g

private def front {ι : Type} (i : ι) (b : Bool) (g : Bin (ι → Bool)) : Prop :=
  ¬ cstAt i b (out g) ∧ enter (cstAt i b) g

private def fix {ι : Type} [DecidableEq ι] (i : ι) (b : Bool)
    (x : {j : ι // j ≠ i} → Bool) : ι → Bool :=
  fun j => if h : j ≠ i then x ⟨j, h⟩ else b

private lemma fix_at {ι : Type} [DecidableEq ι] (i : ι) (b : Bool)
    (x : {j : ι // j ≠ i} → Bool) : fix i b x i = b := by simp [fix]

private def res {ι : Type} [DecidableEq ι] (i : ι) (b : Bool)
    (f : (ι → Bool) → Bool) : ({j : ι // j ≠ i} → Bool) → Bool :=
  fun x => f (fix i b x)

private lemma res_init {ι : Type} [DecidableEq ι] (i : ι) (b : Bool)
    {w : (ι → Bool) → Bool} (h : w ∈ initials ι) : res i b w ∈ initials {j : ι // j ≠ i} := by
  rcases h with ⟨c, rfl⟩ | ⟨j, s, rfl⟩
  · exact init_const c
  · by_cases h : j = i
    · subst j
      have he : res i b (lit i s) = fun _ => b == s := by funext x; simp [res, lit, fix_at]
      rw [he]
      exact init_const _
    · have he : res i b (lit j s) = lit ⟨j, h⟩ s := by funext x; simp [res, lit, fix, h]
      rw [he]
      exact init_lit _ _

private lemma res_flips {ι : Type} [DecidableEq ι] {f : (ι → Bool) → Bool} (hf : flips f)
    (i : ι) (b : Bool) : flips (res i b f) := by
  intro x j
  have he : fix i b (Function.update x j (!x j)) =
      Function.update (fix i b x) j.val (!(fix i b x) j.val) := by
    funext k
    by_cases h : k = j.val
    · subst k
      simp [fix, j.property]
    · rw [Function.update_of_ne h]
      by_cases hk : k ≠ i
      · have hk' : (⟨k, hk⟩ : {j : ι // j ≠ i}) ≠ j := fun e => h (congrArg Subtype.val e)
        simp [fix, hk, Function.update_of_ne hk']
      · simp [fix, hk]
  simp only [res, he]
  exact hf _ _

private lemma front_left {ι : Type} {i : ι} {b : Bool} {g : Bin (ι → Bool)}
    (ha : cstAt i b g.2.1) (ho : ¬ cstAt i b (out g)) :
    ∀ x, x i = b → out g x = g.2.2 x := by
  obtain ⟨c, hc⟩ := ha
  have hn : c ≠ g.1 := fun e => ho ⟨g.1, fun x hx => out_left g x ((hc x hx).trans e)⟩
  exact fun x hx => out_left_ne g x (fun e => hn ((hc x hx).symm.trans e))

private lemma front_right {ι : Type} {i : ι} {b : Bool} {g : Bin (ι → Bool)}
    (hb : cstAt i b g.2.2) (ho : ¬ cstAt i b (out g)) :
    ∀ x, x i = b → out g x = g.2.1 x := by
  obtain ⟨c, hc⟩ := hb
  have hn : c ≠ g.1 := fun e => ho ⟨g.1, fun x hx => out_right g x ((hc x hx).trans e)⟩
  exact fun x hx => out_right_ne g x (fun e => hn ((hc x hx).symm.trans e))

private lemma restrict_circuit {ι : Type} [DecidableEq ι]
    {gs : List (Bin (ι → Bool))} {f : (ι → Bool) → Bool}
    (hc : realizes (initials ι) gs f) (hn : gs.Nodup) (i : ι) (b : Bool) :
    ∃ ks, realizes (initials {j : ι // j ≠ i}) ks (res i b f) ∧
      ks.length + (sel gs (dead i b)).card ≤ gs.length := by
  classical
  let R (I : Set ((ι → Bool) → Bool)) (J : Set (({j : ι // j ≠ i} → Bool) → Bool)) :=
    initials {j : ι // j ≠ i} ⊆ J ∧ ∀ w ∈ I, res i b w ∈ J
  have hi : R (initials ι) (initials {j : ι // j ≠ i}) :=
    ⟨fun _ h => h, fun _ => res_init i b⟩
  have hsim := simulate hc.1 R (skipCost (dead i b)) hi (by
    intro g _ I J hIJ ha hb
    have step {ts : List (Bin ({j : ι // j ≠ i} → Bool))}
        (ht : well J ts) (hl : ts.length ≤ skipCost (dead i b) g)
        (hg : res i b (out g) ∈ avail J ts) :
        ∃ us, well J us ∧ us.length ≤ skipCost (dead i b) g ∧
          R (insert (out g) I) (avail J us) := by
      refine ⟨ts, ht, hl, fun _ h => avail_init (hIJ.1 h), ?_⟩
      intro w hm
      rcases Set.mem_insert_iff.mp hm with rfl | hm
      · exact hg
      · exact avail_init (hIJ.2 w hm)
    have drop (h : res i b (out g) ∈ J) := step (ts := []) trivial (Nat.zero_le _) (avail_init h)
    by_cases ho : cstAt i b (out g)
    · obtain ⟨c, hcst⟩ := ho
      have he : res i b (out g) = fun _ => c := funext fun x => hcst _ (fix_at i b x)
      exact drop (he ▸ hIJ.1 (init_const c))
    by_cases hl : cstAt i b g.2.1
    · have he : res i b (out g) = res i b g.2.2 :=
        funext fun x => front_left hl ho _ (fix_at i b x)
      exact drop (he ▸ hIJ.2 _ hb)
    by_cases hr : cstAt i b g.2.2
    · have he : res i b (out g) = res i b g.2.1 :=
        funext fun x => front_right hr ho _ (fix_at i b x)
      exact drop (he ▸ hIJ.2 _ ha)
    let g' : Bin ({j : ι // j ≠ i} → Bool) := (g.1, res i b g.2.1, res i b g.2.2)
    exact step (ts := [g']) ⟨hIJ.2 _ ha, hIJ.2 _ hb, trivial⟩
      (by simp [dead, enter, skipCost, ho, hl, hr]) (avail_gate (g := g') (by simp)))
  obtain ⟨ks, hw, hsz, hr⟩ := hsim
  refine ⟨ks, ⟨hw, hr.2 f hc.2⟩, ?_⟩
  have h := skip_count gs (dead i b) hn
  omega

private lemma both_constant {ι : Type} {i : ι} {b : Bool} {g : Bin (ι → Bool)}
    (hl : cstAt i b g.2.1) (hr : cstAt i b g.2.2) : cstAt i b (out g) := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨d, hd⟩ := hr
  exact ⟨bop g.1 a d, fun x hx => by simp [out, ha x hx, hd x hx]⟩

private lemma const_bit_mono {ι : Type} {i : ι} {b c : Bool} {w : (ι → Bool) → Bool}
    (hc : ∀ x, x i = b → w x = c) {u v : ι → Bool}
    (he : edge i (if c then !b else b) u v) : w u ≤ w v := by
  cases c
  · rw [hc u (by simpa using he.1)]
    cases w v <;> decide
  · rw [hc v (by simpa using he.2.1)]
    cases w u <;> decide

private lemma monotone_off_constants {ι : Type} {f : (ι → Bool) → Bool}
    {gs : List (Bin (ι → Bool))} (hc : realizes (initials ι) gs f)
    {i : ι} {s b : Bool} {u v : ι → Bool} (he : edge i s u v) (hf : ¬ cstAt i b f)
    (hstep : ∀ g ∈ gs, front i b g →
      (out g u ≤ out g v) ∨
        ((cstAt i b g.2.1 → g.2.1 u ≤ g.2.1 v) ∧ (cstAt i b g.2.2 → g.2.2 u ≤ g.2.2 v))) :
    f u ≤ f v := by
  refine (avail_ind hc.1 (fun w => ¬ cstAt i b w → w u ≤ w v) ?_ ?_ f hc.2) hf
  · intro w hw hn
    rcases hw with ⟨c, rfl⟩ | ⟨j, t, rfl⟩
    · exact le_rfl
    · by_cases e : j = i
      · subst j
        exact (hn (forced_literal i b t)).elim
      · simp [lit, he.2.2 j e]
  · intro g hg hl hr ho
    by_cases hb : enter (cstAt i b) g
    · rcases hstep g hg ⟨ho, hb⟩ with hn | ⟨ha, hd⟩
      · exact hn
      · by_cases hca : cstAt i b g.2.1
        · exact out_mono g _ _ (ha hca) (hr (fun h => ho (both_constant hca h)))
        · exact out_mono g _ _ (hl hca) (hd (hb.resolve_left hca))
    · exact out_mono g _ _ (hl (fun h => hb (Or.inl h))) (hr (fun h => hb (Or.inr h)))

-- A single surviving boundary pin is unate in the fixed variable. It cannot
-- transmit both directions of change, even after excluding gates that agree on the test edges.
private lemma two_fronts {ι : Type} {f : (ι → Bool) → Bool} {gs : List (Bin (ι → Bool))}
    (hc : realizes (initials ι) gs f) {i : ι} {b : Bool} (hf : ¬ cstAt i b f)
    (ignore : Bin (ι → Bool) → Prop)
    (hp : ∀ s, ∃ u v, edge i s u v ∧ f u = true ∧ f v = false ∧
      ∀ g ∈ gs, ignore g → out g u = out g v) :
    2 ≤ (sel gs (fun g => front i b g ∧ ¬ ignore g)).card := by
  classical
  let T := sel gs (fun g => front i b g ∧ ¬ ignore g)
  change 2 ≤ T.card
  by_contra hl
  have hone : T.card ≤ 1 := by omega
  obtain ⟨s, hs⟩ : ∃ s, ∀ u v, edge i s u v → ∀ g ∈ T,
      (cstAt i b g.2.1 → g.2.1 u ≤ g.2.1 v) ∧ (cstAt i b g.2.2 → g.2.2 u ≤ g.2.2 v) := by
    by_cases hn : T.Nonempty
    · obtain ⟨g, hg⟩ := hn
      obtain ⟨ho, ha⟩ := (mem_sel.mp hg).2.1
      have heq : ∀ g' ∈ T, g' = g := fun g' hg' => Finset.card_le_one.mp hone g' hg' g hg
      rcases ha with hl | hr
      · obtain ⟨c, h⟩ := hl
        refine ⟨if c then !b else b, fun _ _ he g' hg' => ?_⟩
        rw [heq g' hg']
        exact ⟨fun _ => const_bit_mono h he, fun hr => (ho (both_constant ⟨c, h⟩ hr)).elim⟩
      · obtain ⟨c, h⟩ := hr
        refine ⟨if c then !b else b, fun _ _ he g' hg' => ?_⟩
        rw [heq g' hg']
        exact ⟨fun hl => (ho (both_constant hl ⟨c, h⟩)).elim, fun _ => const_bit_mono h he⟩
    · exact ⟨false, fun _ _ _ g hg => (hn ⟨g, hg⟩).elim⟩
  obtain ⟨u, v, he, hu, hv, hagree⟩ := hp s
  have hm := monotone_off_constants hc he hf (fun g hg hfr =>
    if h : ignore g then Or.inl (le_of_eq (hagree g hg h)) else Or.inr (hs _ _ he g (mem_sel.mpr ⟨hg, hfr, h⟩)))
  rw [hu, hv] at hm
  exact (by decide : ¬ true ≤ false) hm

private def mask {ι : Type} (i : ι) (b c : Bool) (a : (ι → Bool) → Bool) :
    (ι → Bool) → Bool :=
  fun x => if x i = b then c else a x

private def guardSign (b c : Bool) : Bool := if c then b else !b

private def direct {ι : Type} (i : ι) (g : Bin (ι → Bool)) : Prop :=
  ∃ s, reads g (lit i s)

private def trapped {ι : Type} (i : ι) (b : Bool) (g : Bin (ι → Bool)) : Prop :=
  reads g (lit i (guardSign b g.1))

private lemma trapped_direct {ι : Type} {i : ι} {b : Bool} {g : Bin (ι → Bool)}
    (h : trapped i b g) : direct i g := ⟨_, h⟩

private lemma direct_either {ι : Type} {i : ι} {g : Bin (ι → Bool)} (h : direct i g) (b : Bool) :
    trapped i b g ∨ trapped i (!b) g := by
  obtain ⟨s, hs⟩ := h
  have he : s = guardSign b g.1 ∨ s = guardSign (!b) g.1 := by
    generalize g.1 = c
    cases b <;> cases c <;> cases s <;> decide
  rcases he with e | e
  · left
    unfold trapped
    rw [← e]
    exact hs
  · right
    unfold trapped
    rw [← e]
    exact hs

private lemma mask_left {ι : Type} (i : ι) (b c : Bool) (a : (ι → Bool) → Bool) :
    out (c, lit i (guardSign b c), a) = mask i b c a := by
  funext x
  simp only [out, lit, mask]
  generalize x i = d
  cases a x <;> cases d <;> cases b <;> cases c <;> rfl

private lemma trapped_repr {ι : Type} {i : ι} {b : Bool} {g : Bin (ι → Bool)}
    (h : trapped i b g) : ∃ a, reads g a ∧ out g = mask i b g.1 a := by
  rcases h with ha | hd
  · refine ⟨g.2.2, Or.inr rfl, ?_⟩
    rw [← mask_left]
    funext x
    simp only [out, ha]
  · refine ⟨g.2.1, Or.inl rfl, ?_⟩
    rw [← mask_left]
    funext x
    simp only [out, hd]
    exact bop_comm _ _ _

private lemma trapped_const {ι : Type} {i : ι} {b : Bool} {g : Bin (ι → Bool)}
    (h : trapped i b g) : cstAt i b (out g) := by
  obtain ⟨a, _, he⟩ := trapped_repr h
  exact ⟨g.1, fun x hx => by simp [he, mask, hx]⟩

private lemma only_bit {ι : Type} {i : ι} {b : Bool} {f : (ι → Bool) → Bool}
    (ha : cstAt i b f) (hd : cstAt i (!b) f) : f ∈ initials ι := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨d, hd⟩ := hd
  have hn : ∀ x : ι → Bool, x i ≠ b → x i = !b := by
    intro x h
    revert h
    generalize x i = e
    cases b <;> cases e <;> decide
  by_cases e : a = d
  · apply Or.inl
    refine ⟨a, funext fun x => ?_⟩
    by_cases h : x i = b
    · exact ha x h
    · exact (hd x (hn x h)).trans e.symm
  · refine Or.inr ⟨i, if a then b else !b, funext fun x => ?_⟩
    by_cases h : x i = b
    · rw [ha x h, lit, h]
      revert e
      cases a <;> cases d <;> cases b <;> decide
    · rw [hd x (hn x h), lit, hn x h]
      revert e
      cases a <;> cases d <;> cases b <;> decide

private lemma direct_dead {ι : Type} {i : ι} {b : Bool} {g : Bin (ι → Bool)}
    (h : direct i g) : dead i b g := by
  obtain ⟨s, hr⟩ := h
  apply Or.inr
  rcases hr with h | h
  · exact Or.inl (h ▸ forced_literal i b s)
  · exact Or.inr (h ▸ forced_literal i b s)

private lemma fresh_out_inj {α : Type} {I : Set (α → Bool)} {gs : List (Bin α)}
    (h : fresh I gs) {g e : Bin α} (hg : g ∈ gs) (he : e ∈ gs) (hge : out g = out e) :
    g = e := by
  induction gs generalizing I with
  | nil => simp at hg
  | cons a gs ih =>
    rcases List.mem_cons.mp hg with hga | hgt
    · rcases List.mem_cons.mp he with hea | het
      · exact hga.trans hea.symm
      · subst a
        obtain ⟨pre, post, hgs⟩ := List.append_of_mem het
        exact (h (g :: pre) e post (by rw [hgs]; rfl)
          (hge ▸ avail_gate (by simp))).elim
    · rcases List.mem_cons.mp he with hea | het
      · subst a
        obtain ⟨pre, post, hgs⟩ := List.append_of_mem hgt
        exact (h (e :: pre) g post (by rw [hgs]; rfl)
          (hge.symm ▸ avail_gate (by simp))).elim
      · apply ih (I := insert (out a) I) _ hgt het
        intro pre p post hgs
        rw [← avail_cons]
        exact h (a :: pre) p post (by rw [hgs]; rfl)

private noncomputable def maskCost {α : Type} (S : Set (α → Bool)) (g : Bin α) : ℕ := by
  classical
  exact if out g ∈ S then 0 else if enter (· ∈ S) g then 2 else 1

private lemma mask_count {α : Type} (gs : List (Bin α)) (S : Set (α → Bool)) (hn : gs.Nodup) :
    (gs.map (maskCost S)).sum + (sel gs (fun g => out g ∈ S)).card =
      gs.length + (sel gs (fun g => out g ∉ S ∧ enter (· ∈ S) g)).card := by
  classical
  induction gs with
  | nil => simp [sel]
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := List.nodup_cons.mp hn
    have h := ih hgs
    rw [sel_cons_card _ _ _ hg, sel_cons_card g gs (fun g => out g ∉ S ∧ enter (· ∈ S) g) hg,
      List.map_cons, List.sum_cons, List.length_cons]
    by_cases hS : out g ∈ S <;> by_cases he : enter (· ∈ S) g <;> simp [maskCost, hS, he] <;> omega

-- Move the common variable test from the masked wires to their outside readers.
-- One outside reader costs at most one extra gate, even when both its pins were masked.
private lemma compress_masked {ι : Type} {gs : List (Bin (ι → Bool))} {f : (ι → Bool) → Bool}
    (hm : least (initials ι) gs f) (i : ι) (b : Bool) (S : Set ((ι → Bool) → Bool))
    (hI : ∀ w ∈ initials ι, w ∉ S) (hf : f ∉ S)
    (hmask : ∀ g ∈ gs, out g ∈ S → ∃ w, reads g w ∧ out g = mask i b g.1 w) :
    (sel gs (fun g => out g ∈ S)).card ≤
      (sel gs (fun g => out g ∉ S ∧ enter (· ∈ S) g)).card := by
  classical
  let R (I J : Set ((ι → Bool) → Bool)) := initials ι ⊆ J ∧ ∀ w ∈ I,
    (w ∉ S → w ∈ J) ∧ (w ∈ S → ∃ c a, a ∈ J ∧ w = mask i b c a)
  have hi : R (initials ι) (initials ι) :=
    ⟨fun _ h => h, fun w hw => ⟨fun _ => hw, fun h => (hI w hw h).elim⟩⟩
  have hsim := simulate hm.1.1 R (maskCost S) hi (by
    intro g hg I J hIJ hl hr
    have record {ts : List (Bin (ι → Bool))} (hw : well J ts) (hc : ts.length ≤ maskCost S g)
        (hno : out g ∉ S → out g ∈ avail J ts)
        (hyes : out g ∈ S → ∃ c a, a ∈ avail J ts ∧ out g = mask i b c a) :
        ∃ us, well J us ∧ us.length ≤ maskCost S g ∧ R (insert (out g) I) (avail J us) := by
      refine ⟨ts, hw, hc, fun _ h => avail_init (hIJ.1 h), ?_⟩
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact ⟨hno, hyes⟩
      · refine ⟨fun h => avail_init ((hIJ.2 w hw).1 h), fun h => ?_⟩
        obtain ⟨c, a, ha, he⟩ := (hIJ.2 w hw).2 h
        exact ⟨c, a, avail_init ha, he⟩
    by_cases ho : out g ∈ S
    · refine record (ts := []) trivial (Nat.zero_le _) (fun h => (h ho).elim) (fun _ => ?_)
      obtain ⟨w, hw, he⟩ := hmask g hg ho
      have hwi : w ∈ I := hw.elim (fun h => h ▸ hl) (fun h => h ▸ hr)
      by_cases hwS : w ∈ S
      · obtain ⟨c, a, ha, hea⟩ := (hIJ.2 w hwi).2 hwS
        refine ⟨g.1, a, avail_init ha, ?_⟩
        rw [he, hea]
        funext x
        by_cases hx : x i = b <;> simp [mask, hx]
      · exact ⟨g.1, w, avail_init ((hIJ.2 w hwi).1 hwS), he⟩
    have keep {ts : List (Bin (ι → Bool))} (hw : well J ts) (hc : ts.length ≤ maskCost S g)
        (he : out g ∈ avail J ts) := record hw hc (fun _ => he) (fun h => (ho h).elim)
    have last (a d : Bin (ι → Bool)) (ha : a.2.1 ∈ J) (hd : a.2.2 ∈ J)
        (hda : d.2.1 ∈ insert (out a) J) (hdd : d.2.2 ∈ insert (out a) J)
        (he : out g = out d) (hp : enter (· ∈ S) g) :
        ∃ us, well J us ∧ us.length ≤ maskCost S g ∧ R (insert (out g) I) (avail J us) :=
      keep (ts := [a, d]) ⟨ha, hd, hda, hdd, trivial⟩
        (by simp [maskCost, ho, hp]) (he ▸ avail_gate (by simp))
    by_cases ha : g.2.1 ∈ S <;> by_cases hd : g.2.2 ∈ S
    · obtain ⟨c, a, haz, hae⟩ := (hIJ.2 _ hl).2 ha
      obtain ⟨d, w, hwz, hwe⟩ := (hIJ.2 _ hr).2 hd
      let a' : Bin (ι → Bool) := (g.1, a, w)
      let k := bop g.1 c d
      let d' : Bin (ι → Bool) := (k, lit i (guardSign b k), out a')
      refine last a' d' haz hwz (Set.mem_insert_of_mem _ (hIJ.1 (init_lit _ _)))
        (Set.mem_insert _ _) ?_ (Or.inl ha)
      change out g = out (k, lit i (guardSign b k), out a')
      rw [mask_left]
      funext x
      by_cases hx : x i = b <;> simp [out, hae, hwe, mask, hx, a', k]
    · obtain ⟨c, a, haz, hae⟩ := (hIJ.2 _ hl).2 ha
      let a' : Bin (ι → Bool) := (c, lit i (guardSign b c), a)
      let d' : Bin (ι → Bool) := (g.1, out a', g.2.2)
      refine last a' d' (hIJ.1 (init_lit _ _)) haz (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ ((hIJ.2 _ hr).1 hd)) ?_ (Or.inl ha)
      have e : out a' = g.2.1 := (mask_left _ _ _ _).trans hae.symm
      funext x
      change bop g.1 (g.2.1 x) (g.2.2 x) = bop g.1 (out a' x) (g.2.2 x)
      rw [e]
    · obtain ⟨d, w, hwz, hwe⟩ := (hIJ.2 _ hr).2 hd
      let a' : Bin (ι → Bool) := (d, lit i (guardSign b d), w)
      let d' : Bin (ι → Bool) := (g.1, g.2.1, out a')
      refine last a' d' (hIJ.1 (init_lit _ _)) hwz
        (Set.mem_insert_of_mem _ ((hIJ.2 _ hl).1 ha)) (Set.mem_insert _ _) ?_ (Or.inr hd)
      have e : out a' = g.2.2 := (mask_left _ _ _ _).trans hwe.symm
      funext x
      change bop g.1 (g.2.1 x) (g.2.2 x) = bop g.1 (g.2.1 x) (out a' x)
      rw [e]
    · exact keep (ts := [g]) ⟨(hIJ.2 _ hl).1 ha, (hIJ.2 _ hr).1 hd, trivial⟩
        (by simp [maskCost, ho, enter, ha, hd]) (avail_gate (by simp)))
  obtain ⟨ks, hw, hlen, hR⟩ := hsim
  have hmin := hm.2 ks ⟨hw, (hR.2 _ hm.1.2).1 hf⟩
  have hes := mask_count gs S (fresh_nodup (least_fresh hm))
  omega

private lemma high_degree {ι : Type} [DecidableEq ι] [Fintype ι]
    {gs : List (Bin (ι → Bool))} {f : (ι → Bool) → Bool}
    (hm : least (initials ι) gs f) (hf : flips f) (hn : 2 ≤ Fintype.card ι)
    {i : ι} (hd : 4 ≤ (sel gs (direct i)).card) :
    ∃ b, 6 ≤ (sel gs (dead i b)).card := by
  classical
  let D := sel gs (direct i)
  have hdt : D ⊆ sel gs (trapped i false) ∪ sel gs (trapped i true) := by
    intro g hg
    obtain ⟨hm, hr⟩ := mem_sel.mp hg
    rcases direct_either hr false with h | h
    · exact Finset.mem_union.mpr (Or.inl (mem_sel.mpr ⟨hm, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (mem_sel.mpr ⟨hm, h⟩))
  have ht := (Finset.card_le_card hdt).trans (Finset.card_union_le _ _)
  change 4 ≤ D.card at hd
  obtain ⟨b, hb⟩ : ∃ b, 2 ≤ (sel gs (trapped i b)).card := by
    by_cases h : 2 ≤ (sel gs (trapped i false)).card
    · exact ⟨false, h⟩
    · exact ⟨true, by omega⟩
  let S : Set ((ι → Bool) → Bool) := {w | ∃ g ∈ gs, trapped i b g ∧ out g = w}
  have hI : ∀ w ∈ initials ι, w ∉ S := by
    rintro w hw ⟨g, hg, _, rfl⟩
    exact no_init_output hm hg hw
  have hconst : ∀ w ∈ S, cstAt i b w := by
    rintro w ⟨g, hg, hb, rfl⟩
    exact trapped_const hb
  have heq : ∀ g ∈ gs, out g ∈ S ↔ trapped i b g := by
    intro g hg
    constructor
    · rintro ⟨e, he, hb, ho⟩
      exact fresh_out_inj (least_fresh hm) he hg ho ▸ hb
    · exact fun hb => ⟨g, hg, hb, rfl⟩
  let T := sel gs (fun g => out g ∉ S ∧ enter (· ∈ S) g)
  have hsize := compress_masked hm i b S hI
    (fun h => not_const_on_bit hf hn i b (hconst f h))
    (fun g hg h => trapped_repr ((heq g hg).mp h))
  have hST : sel gs (trapped i b) = sel gs (fun g => out g ∈ S) := by
    ext g
    simp only [mem_sel]
    exact ⟨fun h => ⟨h.1, (heq g h.1).mpr h.2⟩, fun h => ⟨h.1, (heq g h.1).mp h.2⟩⟩
  have hT : 2 ≤ T.card := by
    change (sel gs _).card ≤ T.card at hsize
    rw [hST] at hb
    exact hb.trans hsize
  have hdis : Disjoint D T := by
    apply Finset.disjoint_left.mpr
    intro g hgD hgT
    obtain ⟨hg, hdir⟩ := mem_sel.mp hgD
    obtain ⟨_, hnS, hread⟩ := mem_sel.mp hgT
    have hOther : trapped i (!b) g :=
      (direct_either hdir b).resolve_left (fun h => hnS ((heq g hg).mpr h))
    have hc : cstAt i b (out g) := by
      obtain ⟨s, hs⟩ := hdir
      rcases hs with hl | hr <;> rcases hread with ha | hd
      · exact (hI _ (hl ▸ init_lit i s) ha).elim
      · exact both_constant (hl ▸ forced_literal i b s) (hconst _ hd)
      · exact both_constant (hconst _ ha) (hr ▸ forced_literal i b s)
      · exact (hI _ (hr ▸ init_lit i s) hd).elim
    exact no_init_output hm hg (only_bit hc (trapped_const hOther))
  have hsub : D ∪ T ⊆ sel gs (dead i b) := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact mem_sel.mpr ⟨(mem_sel.mp hg).1, direct_dead (mem_sel.mp hg).2⟩
    · obtain ⟨hg', _, hr⟩ := mem_sel.mp hg
      exact mem_sel.mpr ⟨hg', Or.inr (hr.elim
        (fun h => Or.inl (hconst _ h)) (fun h => Or.inr (hconst _ h)))⟩
  have hl := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hl
  exact ⟨b, by omega⟩

private lemma low_choice {ι : Type} [DecidableEq ι] [Fintype ι]
    {gs : List (Bin (ι → Bool))} {f : (ι → Bool) → Bool}
    (hm : least (initials ι) gs f) (hf : flips f) (hn : 2 ≤ Fintype.card ι)
    (hdeg : ∀ i, (sel gs (direct i)).card ≤ 3) (i : ι) :
    ∃ s g, g ∈ gs ∧ reads g (lit i s) ∧ ∀ e ∈ gs, reads e (lit i s) → e = g := by
  classical
  let A (s : Bool) := sel gs (fun g => reads g (lit i s))
  have hdis : Disjoint (A false) (A true) := by
    apply Finset.disjoint_left.mpr
    intro g h0 h1
    obtain ⟨hmem, h0⟩ := mem_sel.mp h0
    have h1 := (mem_sel.mp h1).2
    rcases h0 with ha | hd <;> rcases h1 with ha' | hd'
    · cases (lit_eq (ha.symm.trans ha')).2
    · exact no_two_rails hm hmem ha hd'
    · exact no_two_rails hm hmem ha' hd
    · cases (lit_eq (hd.symm.trans hd')).2
  have hsub : A false ∪ A true ⊆ sel gs (direct i) := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact mem_sel.mpr ⟨(mem_sel.mp hg).1, false, (mem_sel.mp hg).2⟩
    · exact mem_sel.mpr ⟨(mem_sel.mp hg).1, true, (mem_sel.mp hg).2⟩
  have h := (Finset.card_le_card hsub).trans (hdeg i)
  rw [Finset.card_union_of_disjoint hdis] at h
  obtain ⟨s, hs⟩ : ∃ s, (A s).card ≤ 1 := by
    by_cases hl : (A false).card ≤ 1
    · exact ⟨false, hl⟩
    · exact ⟨true, by omega⟩
  obtain ⟨g, hg, hr⟩ := rail_read hm.1 hf hn i s
  exact ⟨s, g, hg, hr, fun e he h => Finset.card_le_one.mp hs e (mem_sel.mpr ⟨he,h⟩)
    g (mem_sel.mpr ⟨hg,hr⟩)⟩

private def orient {ι : Type} (s x : ι → Bool) : ι → Bool :=
  fun j => if s j then !x j else x j

private def twist {ι : Type} (s : ι → Bool) (a : (ι → Bool) → Bool) : (ι → Bool) → Bool :=
  fun x => a (orient s x)

private lemma twist_twist {ι : Type} (s : ι → Bool) (a : (ι → Bool) → Bool) :
    twist s (twist s a) = a := by
  have ho : ∀ x, orient s (orient s x) = x := by
    intro x
    funext j
    cases h : s j <;> simp [orient, h]
  funext x
  simp [twist, ho]

private lemma twist_inj {ι : Type} (s : ι → Bool) : Function.Injective (twist s) :=
  fun _ _ h => by simpa only [twist_twist] using congrArg (twist s) h

private lemma twist_lit {ι : Type} (s : ι → Bool) (i : ι) (r : Bool) :
    twist s (lit i r) = lit i (if s i then !r else r) := by
  funext x
  cases h : s i <;> cases r <;> cases hx : x i <;> simp [twist, lit, orient, h, hx]

private lemma twist_low {ι : Type} (s : ι → Bool) (i : ι) :
    twist s (lit i (s i)) = lit i false := by
  rw [twist_lit]
  cases s i <;> rfl

private lemma twist_init {ι : Type} (s : ι → Bool) :
    twist s '' initials ι = initials ι := by
  have h : ∀ a ∈ initials ι, twist s a ∈ initials ι := by
    rintro a (⟨c, rfl⟩ | ⟨i, r, rfl⟩)
    · exact init_const c
    · rw [twist_lit]
      exact init_lit _ _
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact h b hb
  · exact fun ha => ⟨twist s a, h a ha, twist_twist _ _⟩

private def twistGate {ι : Type} (s : ι → Bool) (g : Bin (ι → Bool)) : Bin (ι → Bool) :=
  (g.1, twist s g.2.1, twist s g.2.2)

private lemma twist_out {ι : Type} (s : ι → Bool) (g : Bin (ι → Bool)) :
    out (twistGate s g) = twist s (out g) := rfl

private lemma twist_well {ι : Type} (s : ι → Bool) {I : Set ((ι → Bool) → Bool)}
    {gs : List (Bin (ι → Bool))} (h : well I gs) :
    well (twist s '' I) (gs.map (twistGate s)) := by
  induction gs generalizing I with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨⟨_, h.1, rfl⟩, ⟨_, h.2.1, rfl⟩, ?_⟩
    rw [twist_out, ← Set.image_insert_eq]
    exact ih h.2.2

private lemma twist_realizes {ι : Type} (s : ι → Bool) {gs : List (Bin (ι → Bool))}
    {f : (ι → Bool) → Bool} (h : realizes (initials ι) gs f) :
    realizes (initials ι) (gs.map (twistGate s)) (twist s f) := by
  refine ⟨by simpa only [twist_init] using twist_well s h.1, ?_⟩
  rcases h.2 with hh | ⟨g, hg, rfl⟩
  · apply avail_init
    rw [← twist_init s]
    exact ⟨f, hh, rfl⟩
  · rw [← twist_out]
    exact avail_gate (List.mem_map.mpr ⟨g, hg, rfl⟩)

private lemma twist_least {ι : Type} (s : ι → Bool) {gs : List (Bin (ι → Bool))}
    {f : (ι → Bool) → Bool} (hm : least (initials ι) gs f) :
    least (initials ι) (gs.map (twistGate s)) (twist s f) := by
  refine ⟨twist_realizes s hm.1, fun hs hh => ?_⟩
  have hw : realizes (initials ι) (hs.map (twistGate s)) f := by
    simpa only [twist_twist] using twist_realizes s hh
  simpa only [List.length_map] using hm.2 _ hw

private lemma twist_flips {ι : Type} [DecidableEq ι] (s : ι → Bool)
    {f : (ι → Bool) → Bool} (hf : flips f) : flips (twist s f) := by
  intro x i
  have h : orient s (Function.update x i (!x i)) =
      Function.update (orient s x) i (!(orient s x) i) := by
    funext j
    by_cases h : j = i
    · subst j
      cases h' : s i <;> simp [orient, h']
    · rw [Function.update_of_ne h]
      simp [orient, Function.update_of_ne h]
  unfold twist
  rw [h]
  exact hf _ _

private lemma reads_twist {ι : Type} (s : ι → Bool) (g : Bin (ι → Bool)) (w : (ι → Bool) → Bool) :
    reads (twistGate s g) (twist s w) ↔ reads g w := by
  change (twist s g.2.1 = twist s w ∨ twist s g.2.2 = twist s w) ↔ _
  simp only [(twist_inj s).eq_iff, reads]

private lemma twist_low_choice {ι : Type} (s : ι → Bool) {gs : List (Bin (ι → Bool))}
    (h : ∀ i, ∃ g ∈ gs, reads g (lit i (s i)) ∧ ∀ e ∈ gs, reads e (lit i (s i)) → e = g)
    (i : ι) :
    ∃ g ∈ gs.map (twistGate s), reads g (lit i false) ∧
      ∀ e ∈ gs.map (twistGate s), reads e (lit i false) → e = g := by
  obtain ⟨g, hg, hr, hu⟩ := h i
  refine ⟨twistGate s g, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_, ?_⟩
  · rw [← twist_low s i, reads_twist]
    exact hr
  · intro e he hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    rw [← twist_low s i, reads_twist] at hw
    rw [hu a ha hw]

private lemma first_with {α : Type} {xs : List α} (P : α → Prop) (h : ∃ a ∈ xs, P a) :
    ∃ pre g post, xs = pre ++ g :: post ∧ P g ∧ ∀ a ∈ pre, ¬ P a := by
  classical
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases hP : P a
    · exact ⟨[], a, xs, rfl, hP, by simp⟩
    · obtain ⟨pre, g, post, hxs, hg, hpre⟩ := ih (by
        obtain ⟨v, hv, hh⟩ := h
        rcases List.mem_cons.mp hv with rfl | hv
        · exact (hP hh).elim
        · exact ⟨v, hv, hh⟩)
      refine ⟨a :: pre, g, post, by rw [hxs]; rfl, hg, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hP
      · exact hpre v hv

private def lowReads {ι : Type} (g : Bin (ι → Bool)) : Prop :=
  ∃ i, reads g (lit i false)

private def noLow {ι : Type} (w : (ι → Bool) → Bool) : Prop :=
  ∀ i, w ≠ lit i false

private def increasing {ι : Type} (w : (ι → Bool) → Bool) : Prop :=
  ∀ u v, (∀ j, u j ≤ v j) → w u ≤ w v

private lemma lit_pos {ι : Type} (i : ι) (x : ι → Bool) : lit i true x = x i := by
  cases h : x i <;> simp [lit, h]

private lemma lit_neg {ι : Type} (i : ι) (x : ι → Bool) : lit i false x = !x i := by
  cases h : x i <;> simp [lit, h]

private lemma find_low_prefix {ι : Type} {gs : List (Bin (ι → Bool))}
    (hw : well (initials ι) gs) (hg : ∀ g ∈ gs, ¬ lowReads g)
    {w : (ι → Bool) → Bool} (hm : w ∈ avail (initials ι) gs) (hn : noLow w) :
    increasing w := by
  refine (avail_ind hw (fun w => noLow w → increasing w) ?_ ?_ w hm) hn
  · intro w hw hn u v huv
    rcases hw with ⟨c, rfl⟩ | ⟨i, s, rfl⟩
    · exact le_rfl
    · cases s
      · exact (hn i rfl).elim
      · simpa only [lit_pos] using huv i
  · intro g hm ha hd _ u v huv
    exact out_mono g _ _ (ha (fun i e => hg g hm ⟨i, Or.inl e⟩) u v huv)
      (hd (fun i e => hg g hm ⟨i, Or.inr e⟩) u v huv)

private lemma eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  revert h
  cases a <;> cases b <;> decide

private lemma self_ne_not (a : Bool) : a ≠ !a := by cases a <;> decide

private lemma baseline {ι : Type} {a : (ι → Bool) → Bool} (ha : increasing a)
    (hnc : ¬ constant a) (c : Bool) : a (fun _ => c) = c := by
  by_contra h
  have he := eq_not_of_ne h
  apply hnc
  refine ⟨!c, funext fun x => ?_⟩
  cases c
  · have hm := ha (fun _ => false) x (fun j => by cases x j <;> decide)
    rw [he] at hm
    cases h : a x
    · rw [h] at hm
      exact ((by decide : ¬ true ≤ false) hm).elim
    · rfl
  · have hm := ha x (fun _ => true) (fun j => by cases x j <;> decide)
    rw [he] at hm
    cases h : a x
    · rfl
    · rw [h] at hm
      exact ((by decide : ¬ true ≤ false) hm).elim

private def spike {ι : Type} [DecidableEq ι] (c : Bool) (i : ι) : ι → Bool :=
  Function.update (fun _ => c) i (!c)

private lemma spike_forces {ι : Type} [DecidableEq ι] {a : (ι → Bool) → Bool}
    (hm : increasing a) {c : Bool} {i : ι} (h : a (spike c i) = !c) : cstAt i (!c) a := by
  refine ⟨!c, fun x hx => ?_⟩
  cases c
  · have he : ∀ j, spike false i j ≤ x j := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [spike, Function.update_self, hx]
        exact le_rfl
      · simp only [spike, Function.update_of_ne hj]
        cases x j <;> decide
    have he := hm _ _ he
    rw [h] at he
    cases h' : a x
    · rw [h'] at he
      exact ((by decide : ¬ true ≤ false) he).elim
    · rfl
  · have he : ∀ j, x j ≤ spike true i j := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [spike, Function.update_self, hx]
        exact le_rfl
      · simp only [spike, Function.update_of_ne hj]
        cases x j <;> decide
    have he := hm _ _ he
    rw [h] at he
    cases h' : a x
    · rfl
    · rw [h'] at he
      exact ((by decide : ¬ true ≤ false) he).elim

private lemma picked_pin {α : Type} {g : Bin α} {w : α → Bool} (hr : reads g w) :
    ∃ a : α → Bool, reads g a ∧
      ((g.2.1 = w ∧ g.2.2 = a) ∨ (g.2.1 = a ∧ g.2.2 = w)) ∧
      ∀ x, out g x = bop g.1 (w x) (a x) := by
  rcases hr with hl | hr
  · refine ⟨g.2.2, Or.inr rfl, Or.inl ⟨hl, rfl⟩, ?_⟩
    intro x
    simp only [out, hl]
  · refine ⟨g.2.1, Or.inl rfl, Or.inr ⟨rfl, hr⟩, ?_⟩
    intro x
    rw [out, hr, bop_comm]

private lemma neg_gate_eval {ι : Type} {g : Bin (ι → Bool)} {i : ι} {a : (ι → Bool) → Bool}
    (ha : ∀ x, out g x = bop g.1 (lit i false x) (a x)) (x : ι → Bool) :
    out g x = if x i = g.1 then a x else g.1 := by
  rw [ha, lit_neg]
  generalize g.1 = c
  generalize x i = d
  cases a x <;> cases c <;> cases d <;> rfl

private lemma active_pin {ι : Type} [DecidableEq ι] [Fintype ι]
    {gs : List (Bin (ι → Bool))} {f a : (ι → Bool) → Bool} {i : ι} {g : Bin (ι → Bool)}
    (hw : realizes (initials ι) gs f) (hf : flips f) (hn : 2 ≤ Fintype.card ι)
    (hs : ∀ e ∈ gs, reads e (lit i false) → e = g)
    (ha : ∀ x, out g x = bop g.1 (lit i false x) (a x))
    (x : ι → Bool) (hx : x i = g.1) (hfx : f x = !g.1) :
    a x = !g.1 := by
  let x' := Function.update x i (!x i)
  have hr : ∀ j, j ≠ i → x' j = x j := fun j hj => Function.update_of_ne hj _ _
  have hfx' := hf x i
  change f x' = !f x at hfx'
  cases h : g.1
  · have he : edge i false x x' := ⟨hx.trans h, by simp [x', hx, h], fun j hj => (hr j hj).symm⟩
    have htrue : f x = true := by simpa [h] using hfx
    have hfalse : f x' = false := by simp [hfx', htrue]
    have hv := (sole_rail_edge hw hf hn hs he htrue hfalse).1
    rw [neg_gate_eval ha, ite_eq_left hx] at hv
    simpa [h] using hv
  · have he : edge i false x' x := ⟨by simp [x', hx, h], hx.trans h, hr⟩
    have hfalse : f x = false := by simpa [h] using hfx
    have htrue : f x' = true := by simp [hfx', hfalse]
    have hv := (sole_rail_edge hw hf hn hs he htrue hfalse).2
    rw [neg_gate_eval ha, ite_eq_left hx] at hv
    simpa [h] using hv

private lemma other_pin_pos {ι : Type} [DecidableEq ι] [Fintype ι]
    {gs : List (Bin (ι → Bool))} {f a : (ι → Bool) → Bool} {i : ι} {g : Bin (ι → Bool)}
    (hm : least (initials ι) gs f) (hf : flips f) (hn : 3 ≤ Fintype.card ι) (hg : g ∈ gs)
    (hs : ∀ e ∈ gs, reads e (lit i false) → e = g)
    (hp : (g.2.1 = lit i false ∧ g.2.2 = a) ∨ (g.2.1 = a ∧ g.2.2 = lit i false))
    (ha : ∀ x, out g x = bop g.1 (lit i false x) (a x)) : noLow a := by
  intro j hj
  by_cases e : j = i
  · subst j
    rcases hp with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact no_two_rails hm hg hl (hr.trans hj)
    · exact no_two_rails hm hg (hl.trans hj) hr
  · obtain ⟨k, hk, hkj⟩ := third hn i j
    obtain ⟨u, v, hpair, hu, hv, hagree⟩ := descending_edge hf hk false (fun _ => !g.1)
    have hjc : a u = g.1 := by rw [hj, lit_neg, hagree j e (Ne.symm hkj)]; simp
    have hjd : a v = g.1 := by rw [hj, lit_neg, ← hpair.2.2 j e, hagree j e (Ne.symm hkj)]; simp
    have heu : out g u = g.1 := by rw [ha, bop_comm, hjc]; simp [bop]
    have hev : out g v = g.1 := by rw [ha, bop_comm, hjd]; simp [bop]
    obtain ⟨e₁, e₂⟩ := sole_rail_edge hm.1 hf (by omega) hs hpair hu hv
    rw [heu] at e₁
    rw [hev] at e₂
    rw [e₁] at e₂
    contradiction

private lemma sparse_spikes {ι : Type} [DecidableEq ι] [Fintype ι]
    {gs : List (Bin (ι → Bool))} {f a : (ι → Bool) → Bool} {i : ι} {g : Bin (ι → Bool)}
    (hw : realizes (initials ι) gs f) (hf : flips f) (hn : 2 ≤ Fintype.card ι)
    (hs : ∀ e ∈ gs, reads e (lit i false) → e = g)
    (ha : ∀ x, out g x = bop g.1 (lit i false x) (a x))
    (hm : increasing a) (hc : ¬ constant a) :
    ∀ j, j ≠ i → a (spike g.1 j) = !g.1 := by
  have hab := baseline hm hc g.1
  have hfb : f (fun _ => g.1) = g.1 := by
    by_contra hb
    exact self_ne_not g.1 (hab.symm.trans (active_pin hw hf hn hs ha _ rfl (eq_not_of_ne hb)))
  intro j hj
  apply active_pin hw hf hn hs ha
  · simp [spike, Function.update_of_ne (Ne.symm hj)]
  · have he := hf (fun _ => g.1) j
    change f (spike g.1 j) = !(f (fun _ => g.1)) at he
    rw [hfb] at he
    exact he

private lemma input_support {ι : Type} [DecidableEq ι]
    {w : (ι → Bool) → Bool} (hw : w ∈ initials ι) (hnc : ¬ constant w) (hnl : noLow w)
    (c : Bool) (T : Finset ι) (hT : ∀ j ∈ T, w (spike c j) = !c) : T.card ≤ 1 := by
  rcases hw with hc | ⟨i, s, rfl⟩
  · exact (hnc hc).elim
  cases s
  · exact (hnl i rfl).elim
  · have hsub : T ⊆ {i} := by
      intro j hj
      simp only [Finset.mem_singleton]
      by_contra hji
      have e := hT j hj
      rw [lit_pos, spike, Function.update_of_ne (Ne.symm hji)] at e
      exact self_ne_not c e
    simpa using Finset.card_le_card hsub

private lemma snoc_selection {α : Type} (gs : List (Bin α)) (g : Bin α) (p : Bin α → Prop)
    (hn : g ∉ gs) (hg : p g) :
    (sel gs p).card + 1 ≤ (sel (gs ++ [g]) p).card := by
  classical
  have hsub : insert g (sel gs p) ⊆ sel (gs ++ [g]) p := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact mem_sel.mpr ⟨by simp, hg⟩
    · exact mem_sel.mpr ⟨List.mem_append_left _ (mem_sel.mp ha).1, (mem_sel.mp ha).2⟩
  have he := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun hm => hn (mem_sel.mp hm).1)] at he
  exact he

-- A binary gate combines at most two sets of one-bit witnesses. A set larger
-- than 2^k contains a witness that activates at least k+1 earlier gates.
private lemma support_depth {ι : Type} [DecidableEq ι]
    (gs : List (Bin (ι → Bool))) (hw : well (initials ι) gs) (hn : gs.Nodup)
    (hclean : ∀ g ∈ gs, (¬ constant g.2.1 ∧ noLow g.2.1) ∧ (¬ constant g.2.2 ∧ noLow g.2.2))
    (c : Bool) (w : (ι → Bool) → Bool) (hv : w ∈ avail (initials ι) gs)
    (hnc : ¬ constant w) (hnl : noLow w)
    (T : Finset ι) (hT : ∀ j ∈ T, w (spike c j) = !c) (k : ℕ) (hk : 2 ^ k < T.card) :
    ∃ j ∈ T, k + 1 ≤ (sel gs (fun g => out g (spike c j) = !c)).card := by
  classical
  induction gs using List.reverseRecOn generalizing w T k with
  | nil =>
    rw [avail_nil] at hv
    have h := input_support hv hnc hnl c T hT
    have hp := Nat.two_pow_pos k
    omega
  | append_singleton gs g ih =>
    have hG : g ∈ gs ++ [g] := by simp
    have hsub : ∀ a ∈ gs, a ∈ gs ++ [g] := fun a ha => List.mem_append_left _ ha
    obtain ⟨hn', _, hh⟩ := List.nodup_append.mp hn
    have hng : g ∉ gs := fun h => hh g h g (by simp) rfl
    have hww := (well_append _ _ _).mp hw
    specialize ih hww.1 hn' (fun a ha => hclean a (hsub a ha))
    by_cases h : w ∈ avail (initials ι) gs
    · obtain ⟨j, hj, hjc⟩ := ih w h hnc hnl T hT k hk
      have hmon := Finset.card_le_card (sel_subset (p := fun g => out g (spike c j) = !c)
        (q := fun g => out g (spike c j) = !c) (fun a ha hp => ⟨hsub a ha, hp⟩))
      exact ⟨j, hj, hjc.trans hmon⟩
    have he : w = out g := by
      rw [avail_append] at hv
      rcases hv with hi' | ⟨q, hq, rfl⟩
      · exact (h hi').elim
      · simpa using congrArg out (List.mem_singleton.mp hq)
    subst w
    cases k with
    | zero =>
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact ⟨j, hj, Finset.one_le_card.mpr ⟨g, mem_sel.mpr ⟨hG, hT j hj⟩⟩⟩
    | succ k =>
      let TA := T.filter (fun j => g.2.1 (spike c j) = !c)
      let TB := T.filter (fun j => g.2.2 (spike c j) = !c)
      have hcover : T ⊆ TA ∪ TB := by
        intro j hj
        by_cases ha : g.2.1 (spike c j) = !c
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj, ha⟩))
        · by_cases hb : g.2.2 (spike c j) = !c
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj, hb⟩))
          · have e := hT j hj
            have ea : g.2.1 (spike c j) = c := by simpa using eq_not_of_ne ha
            have eb : g.2.2 (spike c j) = c := by simpa using eq_not_of_ne hb
            simp [out, ea, eb, bop_diag] at e
      have hcover' := (Finset.card_le_card hcover).trans (Finset.card_union_le TA TB)
      rw [pow_succ] at hk
      have desc (a : (ι → Bool) → Bool) (S : Finset ι) (hs : S ⊆ T)
          (hA : a ∈ avail (initials ι) gs) (hC : ¬ constant a) (hN : noLow a)
          (hpass : ∀ j ∈ S, a (spike c j) = !c) (hsize : 2 ^ k < S.card) :
          ∃ j ∈ T, k + 1 + 1 ≤ (sel (gs ++ [g]) (fun g => out g (spike c j) = !c)).card := by
        obtain ⟨j, hj, hcard⟩ := ih a hA hC hN S hpass k hsize
        have hnext := snoc_selection gs g (fun g => out g (spike c j) = !c) hng (hT j (hs hj))
        exact ⟨j, hs hj, (Nat.add_le_add_right hcard 1).trans hnext⟩
      by_cases hA : 2 ^ k < TA.card
      · exact desc _ TA (Finset.filter_subset _ _) hww.2.1 (hclean g hG).1.1
          (hclean g hG).1.2 (fun _ hj => (Finset.mem_filter.mp hj).2) hA
      · exact desc _ TB (Finset.filter_subset _ _) hww.2.2.1 (hclean g hG).2.1
          (hclean g hG).2.2 (fun _ hj => (Finset.mem_filter.mp hj).2) (by omega)

private def depthCount (n : ℕ) : ℕ := if 6 ≤ n then 2 else if 4 ≤ n then 1 else 0

private lemma depth_test {n : ℕ} (h : 3 ≤ n) : 2 ^ depthCount n < n - 1 := by
  by_cases hn : 6 ≤ n
  · simp [depthCount, hn]
    omega
  · interval_cases n <;> decide

private lemma depth_max (n : ℕ) : depthCount n ≤ 2 := by
  unfold depthCount
  split <;> [omega; split <;> omega]

-- In the sparse case the other pin of the first negative reader must react
-- to every one-bit witness outside its variable.
private lemma sparse_degree {ι : Type} [DecidableEq ι] [Fintype ι]
    {gs : List (Bin (ι → Bool))} {f : (ι → Bool) → Bool}
    (hm : least (initials ι) gs f) (hf : flips f) (hn : 3 ≤ Fintype.card ι)
    (hlow : ∀ i, ∃ g ∈ gs, reads g (lit i false) ∧ ∀ e ∈ gs, reads e (lit i false) → e = g) :
    ∃ j b, depthCount (Fintype.card ι) + 4 ≤ (sel gs (dead j b)).card := by
  classical
  have h2 : 2 ≤ Fintype.card ι := by omega
  have hex : ∃ g ∈ gs, lowReads g := by
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨g, hg, hr, _⟩ := hlow i
    exact ⟨g, hg, i, hr⟩
  obtain ⟨pre, g, post, hgs, ⟨i, hri⟩, hpre⟩ := first_with lowReads hex
  have hg : g ∈ gs := by simp [hgs]
  have hsub : ∀ e ∈ pre, e ∈ gs := fun e he => hgs ▸ List.mem_append_left _ he
  have hs : ∀ e ∈ gs, reads e (lit i false) → e = g := by
    obtain ⟨d, _, _, h⟩ := hlow i
    exact fun e he hr => (h e he hr).trans (h g hg hri).symm
  obtain ⟨a, hra, hpins, hae⟩ := picked_pin hri
  have hA := prefix_args hm.1.1 hgs
  have ha : a ∈ avail (initials ι) pre := hra.elim (fun h => h ▸ hA.1) (fun h => h ▸ hA.2)
  have hw : well (initials ι) pre := ((well_append _ _ _).mp (hgs ▸ hm.1.1)).1
  have hC := no_const_pin hm hg hra
  have hN := other_pin_pos hm hf hn hg hs hpins hae
  have ha_mono := find_low_prefix hw hpre ha hN
  have ha_spike := sparse_spikes hm.1 hf h2 hs hae ha_mono hC
  have hnparts := List.nodup_append.mp (hgs ▸ fresh_nodup (least_fresh hm))
  have hgn : g ∉ pre := fun h => hnparts.2.2 g h g (by simp) rfl
  have hclean : ∀ e ∈ pre, (¬ constant e.2.1 ∧ noLow e.2.1) ∧ (¬ constant e.2.2 ∧ noLow e.2.2) := by
    intro e he
    exact ⟨⟨no_const_pin hm (hsub e he) (Or.inl rfl), fun j he' => hpre e he ⟨j, Or.inl he'⟩⟩,
      ⟨no_const_pin hm (hsub e he) (Or.inr rfl), fun j he' => hpre e he ⟨j, Or.inr he'⟩⟩⟩
  let T : Finset ι := Finset.univ.erase i
  let k := depthCount (Fintype.card ι)
  have hT : T.card = Fintype.card ι - 1 := by
    simp [T, Finset.card_erase_of_mem (Finset.mem_univ _)]
  have hk : 2 ^ k < T.card := by rw [hT]; exact depth_test hn
  obtain ⟨j, hj, hjc⟩ := support_depth pre hw hnparts.1 hclean g.1 a ha hC hN T
    (fun j hj => ha_spike j (Finset.mem_erase.mp hj).1) k hk
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  let b := !g.1
  have hdead : dead j b g := by
    have hc := spike_forces ha_mono (ha_spike j hji)
    exact Or.inr (hra.elim (fun h => Or.inl (h ▸ hc)) (fun h => Or.inr (h ▸ hc)))
  obtain ⟨z, hzi, hzj⟩ := third hn i j
  obtain ⟨d, hd⟩ := spike_forces ha_mono (ha_spike z hzi)
  -- Keep another witness active, so g cannot transmit either change in j.
  have hfront : 2 ≤ (sel gs (fun e => front j b e ∧ ¬ e = g)).card := by
    obtain ⟨t, htj, htz⟩ := third hn j z
    apply two_fronts hm.1 (not_const_on_bit hf h2 j b) (fun e => e = g)
    intro s
    obtain ⟨u, v, he, hu, hv, hagree⟩ := descending_edge hf htj s (fun _ => b)
    refine ⟨u, v, he, hu, hv, ?_⟩
    rintro e _ rfl
    have hzu : u z = b := hagree z hzj (Ne.symm htz)
    have hzv : v z = b := (he.2.2 z hzj).symm.trans hzu
    rw [hae, hae, hd u hzu, hd v hzv, lit_neg, lit_neg, he.2.2 i (Ne.symm hji)]
  let P := sel pre (fun e => out e (spike g.1 j) = !g.1)
  let A := insert g P
  let B := sel gs (fun e => front j b e ∧ ¬ e = g)
  have hp_constant : ∀ e ∈ P, cstAt j b (out e) := by
    intro e he
    obtain ⟨hepre, hval⟩ := mem_sel.mp he
    have hed : noLow (out e) :=
      fun z heq => no_init_output hm (hsub e hepre) (heq ▸ init_lit z false)
    exact spike_forces (find_low_prefix hw hpre (avail_gate hepre) hed) hval
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e he hB
    obtain ⟨_, hfr, hne⟩ := mem_sel.mp hB
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hne rfl
    · exact hfr.1 (hp_constant e he)
  have hsubAB : A ∪ B ⊆ sel gs (dead j b) := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_insert.mp he with rfl | h
      · exact mem_sel.mpr ⟨hg, hdead⟩
      · exact mem_sel.mpr ⟨hsub e (mem_sel.mp h).1, Or.inl (hp_constant e h)⟩
    · obtain ⟨hm, hf, _⟩ := mem_sel.mp he
      exact mem_sel.mpr ⟨hm, Or.inr hf.2⟩
  have hcard := Finset.card_le_card hsubAB
  rw [Finset.card_union_of_disjoint hAB] at hcard
  have hAcard : A.card = P.card + 1 := Finset.card_insert_of_notMem
    (fun he => hgn (mem_sel.mp he).1)
  change k + 1 ≤ P.card at hjc
  change 2 ≤ B.card at hfront
  exact ⟨j, b, by change k + 4 ≤ _; omega⟩

private lemma paid_restriction {ι : Type} [DecidableEq ι] [Fintype ι]
    {gs : List (Bin (ι → Bool))} {f : (ι → Bool) → Bool}
    (hm : least (initials ι) gs f) (hf : flips f) (hn : 3 ≤ Fintype.card ι) :
    ∃ (i : ι) (ks : List (Bin ({j : ι // j ≠ i} → Bool))) (w : ({j : ι // j ≠ i} → Bool) → Bool),
      realizes (initials {j : ι // j ≠ i}) ks w ∧ flips w ∧
        ks.length + (depthCount (Fintype.card ι) + 4) ≤ gs.length := by
  classical
  have h2 : 2 ≤ Fintype.card ι := by omega
  by_cases h : ∃ i, 4 ≤ (sel gs (direct i)).card
  · obtain ⟨i, hi⟩ := h
    obtain ⟨b, hb⟩ := high_degree hm hf h2 hi
    obtain ⟨ks, hw, hsz⟩ := restrict_circuit hm.1 (fresh_nodup (least_fresh hm)) i b
    exact ⟨i, ks, res i b f, hw, res_flips hf i b, by have := depth_max (Fintype.card ι); omega⟩
  · have hd : ∀ i, (sel gs (direct i)).card ≤ 3 := fun i => by
      have h' : ¬ 4 ≤ (sel gs (direct i)).card := fun h' => h ⟨i, h'⟩
      omega
    choose s hs using fun i => low_choice hm hf h2 hd i
    have hm' := twist_least s hm
    have hf' := twist_flips s hf
    obtain ⟨i, b, hb⟩ := sparse_degree hm' hf' hn (twist_low_choice s hs)
    obtain ⟨ks, hw, hsz⟩ := restrict_circuit hm'.1 (fresh_nodup (least_fresh hm')) i b
    simp only [List.length_map] at hsz
    exact ⟨i, ks, res i b (twist s f), hw, res_flips hf' i b, by omega⟩

private def lower (n : ℕ) : ℕ :=
  if n ≤ 2 then 0 else if n = 3 then 4 else if n = 4 then 9 else 6 * n - 16

private lemma lower_step {n : ℕ} (hn : 3 ≤ n) :
    lower n ≤ lower (n - 1) + (depthCount n + 4) := by
  by_cases h : 6 ≤ n
  · simp only [lower, depthCount, h, ite_true]
    have h1 : ¬ n ≤ 2 := by omega
    have h2 : n ≠ 3 := by omega
    have h3 : n ≠ 4 := by omega
    have h4 : ¬ n - 1 ≤ 2 := by omega
    have h5 : n - 1 ≠ 3 := by omega
    have h6 : n - 1 ≠ 4 := by omega
    simp [h1, h2, h3, h4, h5, h6]
    omega
  · interval_cases n <;> decide

private lemma remove_card {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype]
  have he : Finset.univ.filter (fun j => j ≠ i) = Finset.univ.erase i := by ext j; simp
  rw [he, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private lemma abstract_bound (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (gs : List (Bin (ι → Bool))) (f : (ι → Bool) → Bool),
      Fintype.card ι = n → realizes (initials ι) gs f → flips f → lower n ≤ gs.length := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ _ gs f hn hw hf
    by_cases h : n ≤ 2
    · simp [lower, h]
    have h3 : 3 ≤ Fintype.card ι := by omega
    obtain ⟨hs, hm, hlen⟩ := exists_least hw
    obtain ⟨i, ks, w, hk, hflip, hpay⟩ := paid_restriction hm hf h3
    have ht := ih (n - 1) (by omega) _ ks w (by rw [remove_card, hn]) hk hflip
    have hd := lower_step (by omega : 3 ≤ n)
    rw [hn] at hpay
    omega

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def sourceAt {α : Type} (ws : List (α → Bool)) (i : ℕ) : α → Bool :=
  ws.getD i (fun _ => false)

private lemma sourceAt_mem {ι : Type} {J : Set ((ι → Bool) → Bool)} {ws : List ((ι → Bool) → Bool)}
    (hI : initials ι ⊆ J) (hw : ∀ a ∈ ws, a ∈ J) (i : ℕ) : sourceAt ws i ∈ J := by
  rw [sourceAt, List.getD_eq_getElem?_getD]
  cases he : ws[i]? with
  | none => exact hI (init_const false)
  | some a => exact hw a (List.mem_of_getElem? he)

private def sourceValue {α : Type} (ws : List (α → Bool)) (g : Gate) : α → Bool :=
  fun x => g.op.eval (g.inputs.map fun i => sourceAt ws i x)

private def kind (b : Bool) : GateOp := if b then .or else .and

private lemma kind_nil (b : Bool) : (kind b).eval [] = !b := by cases b <;> rfl

private lemma kind_one (b u : Bool) : (kind b).eval [u] = u := by
  cases b <;> cases u <;> rfl

private lemma kind_two (b u v : Bool) : (kind b).eval [u, v] = bop b u v := by
  cases b <;> cases u <;> cases v <;> rfl

private lemma source_step {ι : Type} {J : Set ((ι → Bool) → Bool)}
    {ws : List ((ι → Bool) → Bool)} (hI : initials ι ⊆ J) (hw : ∀ a ∈ ws, a ∈ J)
    (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ bs, well J bs ∧ bs.length ≤ 1 ∧ sourceValue ws g ∈ avail J bs := by
  have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hg.1
  obtain ⟨b, hb⟩ : ∃ b, g.op = kind b :=
    hop.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  cases hi : g.inputs with
  | nil =>
    have he : sourceValue ws g = fun _ => !b := by
      funext x
      simp [sourceValue, hi, hb, kind_nil]
    exact ⟨[], trivial, by simp, avail_init (he ▸ hI (init_const (!b)))⟩
  | cons i is =>
    cases is with
    | nil =>
      have he : sourceValue ws g = sourceAt ws i := by
        funext x
        simp [sourceValue, hi, hb, kind_one]
      exact ⟨[], trivial, by simp, avail_init (he ▸ sourceAt_mem hI hw i)⟩
    | cons j js =>
      have hp : js = [] := by
        have he := hg.2
        simp [hi] at he
        exact he
      subst js
      let a : Bin (ι → Bool) := (b, sourceAt ws i, sourceAt ws j)
      have he : sourceValue ws g = out a := by
        funext x
        simp [sourceValue, hi, hb, kind_two, a, out]
      exact ⟨[a], ⟨sourceAt_mem hI hw i, sourceAt_mem hI hw j, trivial⟩, by simp,
        he ▸ avail_gate (g := a) (by simp)⟩

private def sourceRun {α : Type} (gs : List Gate) (ws : List (α → Bool)) : List (α → Bool) :=
  gs.foldl (fun w g => w ++ [sourceValue w g]) ws

private lemma source_realizes {ι : Type} (gs : List Gate)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    {J : Set ((ι → Bool) → Bool)} (hI : initials ι ⊆ J)
    (ws : List ((ι → Bool) → Bool)) (hw : ∀ w ∈ ws, w ∈ J) :
    ∃ bs, well J bs ∧ bs.length ≤ gs.length ∧
      ∀ w ∈ sourceRun gs ws, w ∈ avail J bs := by
  induction gs generalizing J ws with
  | nil => exact ⟨[], trivial, le_rfl, fun w hw' => avail_init (hw w hw')⟩
  | cons g gs ih =>
    obtain ⟨as, ha, hal, hav⟩ := source_step hI hw g (hg g (by simp))
    have hw' : ∀ w ∈ ws ++ [sourceValue ws g], w ∈ avail J as := by
      intro w hm
      rcases List.mem_append.mp hm with hm | hm
      · exact avail_init (hw w hm)
      · rwa [List.mem_singleton.mp hm]
    obtain ⟨bs, hb, hbl, hr⟩ := ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
      (fun a ha => avail_init (hI ha)) _ hw'
    refine ⟨as ++ bs, (well_append _ _ _).mpr ⟨ha, hb⟩, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · rw [avail_append]
      exact hr

private lemma map_getD {α β : Type} (xs : List α) (f : α → β) (i : ℕ) (d : α) :
    (xs.map f).getD i (f d) = f (xs.getD i d) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i
    · rfl
    · exact ih _

private def boolRun (gs : List Gate) (bs : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) bs

private lemma source_run_map {α : Type} (gs : List Gate) (ws : List (α → Bool)) (x : α) :
    (sourceRun gs ws).map (fun w => w x) = boolRun gs (ws.map fun w => w x) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    change (sourceRun gs (ws ++ [sourceValue ws g])).map (fun w => w x) =
      boolRun gs ((ws.map fun w => w x) ++
        [g.op.eval (g.inputs.map fun i => (ws.map fun w => w x).getD i false)])
    rw [ih]
    have he (i : ℕ) : (ws.map (fun w => w x)).getD i false = sourceAt ws i x :=
      map_getD ws (fun w => w x) i (fun _ => false)
    simp only [List.map_append, List.map_cons, List.map_nil, he, sourceValue]

private def sourceInputs (n : ℕ) : List ((Fin n → Bool) → Bool) :=
  List.ofFn (fun j => lit j true) ++ List.ofFn (fun j => lit j false)

private lemma source_inputs_mem {n : ℕ} {w : (Fin n → Bool) → Bool}
    (h : w ∈ sourceInputs n) : w ∈ initials (Fin n) := by
  rcases List.mem_append.mp h with h | h <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  · exact init_lit i true
  · exact init_lit i false

private lemma source_inputs_map {n : ℕ} (x : Fin n → Bool) :
    (sourceInputs n).map (fun w => w x) = List.ofFn x ++ List.ofFn (fun j => !x j) := by
  simp [sourceInputs, List.map_ofFn, Function.comp_def, lit_pos, lit_neg]

private def parity {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide ((List.ofFn x).count true % 2 = 1)

private lemma parity_flips (n : ℕ) : flips (@parity n) := by
  intro x i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hs (j : Fin n) : Function.update x i (!x i) (i.succAbove j) = x (i.succAbove j) :=
      Function.update_of_ne (Fin.succAbove_ne i j) _ _
    simp only [parity, List.count_ofFn, Finset.card_filter]
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
    simp only [hs, Function.update_self]
    generalize (∑ j : Fin n, if x (i.succAbove j) = true then 1 else 0) = t
    cases x i <;> rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> simp [Nat.add_mod, ht]

private lemma translate_source (n : ℕ) (C : Circuit) (hc : Monotone2 C)
    (hp : ∀ x : Fin n → Bool, C.eval (List.ofFn x ++ List.ofFn fun j => !x j) = parity x) :
    ∃ bs, realizes (initials (Fin n)) bs (@parity n) ∧ bs.length ≤ C.size := by
  obtain ⟨bs, hbs, hsz, hw⟩ := source_realizes C.gates hc (fun _ h => h)
    (sourceInputs n) (fun _ h => source_inputs_mem h)
  let w := sourceAt (sourceRun C.gates (sourceInputs n)) C.output
  have hmem : w ∈ avail (initials (Fin n)) bs :=
    sourceAt_mem (fun _ h => avail_init h) hw _
  have he : w = @parity n := by
    funext x
    have hmap : ((sourceRun C.gates (sourceInputs n)).map (fun w => w x)).getD C.output false = w x :=
      map_getD _ (fun w => w x) _ (fun _ => false)
    rw [source_run_map, source_inputs_map] at hmap
    exact hmap.symm.trans (hp x)
  exact ⟨bs, ⟨hbs, he ▸ hmem⟩, hsz⟩

private lemma final_bound (n : ℕ) (hn : 9 ≤ n) (C : Circuit) (hc : Monotone2 C)
    (hp : ∀ x : Fin n → Bool, C.eval (List.ofFn x ++ List.ofFn fun j => !x j) = parity x) :
    6 * n - 16 ≤ C.size := by
  obtain ⟨bs, hw, hs⟩ := translate_source n C hc hp
  have h := abstract_bound n (Fin n) bs (@parity n) (Fintype.card_fin n) hw (parity_flips n)
  have he : lower n = 6 * n - 16 := by
    simp [lower, show ¬ n ≤ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega]
  exact (he ▸ h).trans hs

end PEqualNP.Outside.L_meta_115635_aux

theorem PEqualNP.Outside.L_meta_115635 :
    ∀ n : ℕ, 9 ≤ n → ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 6 * n - 17 ∧
        ∀ x : Fin n → Bool, C.eval (List.ofFn x ++ List.ofFn fun k => !x k) =
          decide ((List.ofFn x).count true % 2 = 1) := by
  rintro n hn ⟨C, hc, hsz, hp⟩
  have h := PEqualNP.Outside.L_meta_115635_aux.final_bound n hn C hc hp
  omega
