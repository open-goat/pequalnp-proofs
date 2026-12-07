import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1994

def edge (x y : ℕ) : ℕ × ℕ := (min x y, max x y)

noncomputable def value {K : Type} [CommSemiring K] (r s : ℕ) (W : ℕ × ℕ → K)
    (L R : ℕ → ℕ → K) (i j x : ℕ) : K :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if i = r ∧ j = s then W (edge x (2*r+1)) else
    (if i < r then W (edge x (2*i+1)) * L (i+1) j else 0) +
    (if j < s then W (edge x (2*(r+s+1)-2*j-1)) * R i (j+1) else 0)

def spec {K : Type} [CommSemiring K] (r s : ℕ) (W : ℕ × ℕ → K)
    (L R : ℕ → ℕ → K) : Prop :=
  ∀ i j, i ≤ r → j ≤ s →
    ((0 < i ∨ j = 0) → L i j = value r s W L R i j (2*i)) ∧
    (0 < j → R i j = value r s W L R i j (2*(r+s+1)-2*j))

noncomputable def evalGrid {K : Type} [CommSemiring K] (r s : ℕ) (W : ℕ × ℕ → K) :
    ℕ → ℕ → ℕ → ℕ → K
  | 0, _, _, _ => 0
  | fuel+1, i, j, x =>
    value r s W
      (fun a b => evalGrid r s W fuel a b (2*a))
      (fun a b => evalGrid r s W fuel a b (2*(r+s+1)-2*b))
      i j x

noncomputable def leftTable {K : Type} [CommSemiring K] (r s : ℕ) (W : ℕ × ℕ → K) (i j : ℕ) : K :=
  evalGrid r s W (r-i+(s-j)+1) i j (2*i)

noncomputable def rightTable {K : Type} [CommSemiring K] (r s : ℕ) (W : ℕ × ℕ → K) (i j : ℕ) : K :=
  evalGrid r s W (r-i+(s-j)+1) i j (2*(r+s+1)-2*j)

theorem evalGrid_step {K : Type} [CommSemiring K] (r s : ℕ) (W : ℕ × ℕ → K)
    (i j x : ℕ) :
    evalGrid r s W (r-i+(s-j)+1) i j x =
      value r s W (leftTable r s W) (rightTable r s W) i j x := by
  unfold evalGrid
  unfold value
  split
  · rfl
  · congr 1
    · split
      · rename_i h
        have hm : r - (i+1) + (s-j) + 1 = r-i+(s-j) := by omega
        simp [leftTable,hm]
      · rfl
    · split
      · rename_i h
        have hm : r-i+(s-(j+1))+1 = r-i+(s-j) := by omega
        simp [rightTable,hm]
      · rfl

theorem tables_spec {K : Type} [CommSemiring K] (r s : ℕ) (W : ℕ × ℕ → K) :
    spec r s W (leftTable r s W) (rightTable r s W) :=
  fun i j _ _ => ⟨fun _ => evalGrid_step r s W i j (2*i),
    fun _ => evalGrid_step r s W i j (2*(r+s+1)-2*j)⟩

theorem tables_unique {K : Type} [CommSemiring K] {r s : ℕ} {W : ℕ × ℕ → K}
    {L R : ℕ → ℕ → K} (h : spec r s W L R) (i j : ℕ) (hi : i ≤ r) (hj : j ≤ s) :
    ((0 < i ∨ j = 0) → L i j = leftTable r s W i j) ∧
      (0 < j → R i j = rightTable r s W i j) := by
  have main (m : ℕ) : ∀ a b, a ≤ r → b ≤ s → r-a+(s-b) = m →
      (((0 < a ∨ b = 0) → L a b = leftTable r s W a b) ∧
        (0 < b → R a b = rightTable r s W a b)) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b ha hb hm
      have hval (x : ℕ) :
          value r s W L R a b x = value r s W (leftTable r s W) (rightTable r s W) a b x := by
        unfold value
        split
        · rfl
        · congr 1
          · split
            · rename_i hlt
              have hrec := (ih (r-(a+1)+(s-b)) (by omega) (a+1) b (by omega) hb rfl).1
                (Or.inl (Nat.succ_pos _))
              rw [hrec]
            · rfl
          · split
            · rename_i hlt
              have hrec := (ih (r-a+(s-(b+1))) (by omega) a (b+1) ha (by omega) rfl).2
                (Nat.succ_pos _)
              rw [hrec]
            · rfl
      exact ⟨fun hp => ((h a b ha hb).1 hp).trans ((hval _).trans ((tables_spec r s W a b ha hb).1 hp).symm),
        fun hp => ((h a b ha hb).2 hp).trans ((hval _).trans ((tables_spec r s W a b ha hb).2 hp).symm)⟩
  exact main _ i j hi hj rfl

theorem left_zero_unique {K : Type} [CommSemiring K] {r s : ℕ} {W : ℕ × ℕ → K}
    {L R : ℕ → ℕ → K} (h : spec r s W L R) :
    L 0 0 = leftTable r s W 0 0 :=
  (tables_unique h 0 0 (Nat.zero_le _) (Nat.zero_le _)).1 (Or.inr rfl)


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

def Closed {α : Type*} (mate : α → α) (D : Finset α) : Prop :=
  ∀ x ∈ D, mate x ∈ D

def Noncrossing {α : Type*} [LT α] (mate : α → α) : Prop :=
  ∀ a x b y, a < x → x < b → b < y → mate a = b → mate x ≠ y

theorem Closed.iff_mem {α : Type*} {mate : α → α} (hinv : Function.Involutive mate)
    {D : Finset α} (hD : Closed mate D) (x : α) : x ∈ D ↔ mate x ∈ D :=
  ⟨hD x, fun h => hinv x ▸ hD (mate x) h⟩

theorem closed_sdiff {α : Type*} [DecidableEq α] {mate : α → α}
    (hinv : Function.Involutive mate) {D B : Finset α}
    (hD : Closed mate D) (hB : Closed mate B) : Closed mate (D \ B) := by
  intro x hx
  obtain ⟨hx,hxB⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨hD x hx,fun h => hxB ((hB.iff_mem hinv x).mpr h)⟩

theorem closed_pair {α : Type*} [DecidableEq α] {mate : α → α}
    (hinv : Function.Involutive mate) (a : α) :
    Closed mate ({a, mate a} : Finset α) := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (hinv a)

theorem closed_card_even {α : Type*} [DecidableEq α] {mate : α → α}
    (hinv : Function.Involutive mate) (D : Finset α)
    (hD : Closed mate D) (hfix : ∀ x ∈ D, mate x ≠ x) : Even D.card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : D.Nonempty
    · obtain ⟨a,ha⟩ := h
      have hb := hD a ha
      let B : Finset α := {a, mate a}
      have hB : B ⊆ D := by
        intro x hx
        simp only [B,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb
      have hsub : D \ B ⊂ D := by
        apply Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
        intro he
        have hx : a ∈ D \ B := he.symm ▸ ha
        exact (Finset.mem_sdiff.mp hx).2 (by simp [B])
      obtain ⟨k,hk⟩ := ih (D \ B) hsub (closed_sdiff hinv hD (closed_pair hinv a))
        (fun x hx => hfix x (Finset.mem_sdiff.mp hx).1)
      have hcard : B.card = 2 := by
        simp [B, Ne.symm (hfix a ha)]
      have hrest := Finset.card_sdiff_of_subset hB
      have hle := Finset.card_le_card hB
      refine ⟨k+1, ?_⟩
      omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he]

theorem noncrossing_between {α : Type*} [LinearOrder α] {mate : α → α}
    (hinv : Function.Involutive mate) (hplanar : Noncrossing mate)
    {a b x : α} (hb : mate a = b) (hax : a < x) (hxb : x < b) :
    a < mate x ∧ mate x < b := by
  have hba : mate b = a := hb ▸ hinv a
  have hna : mate x ≠ a := by
    intro he
    have he' : mate a = x := he ▸ hinv x
    exact hxb.ne (he'.symm.trans hb)
  have hnb : mate x ≠ b := by
    intro he
    have he' : mate b = x := he ▸ hinv x
    exact hax.ne (hba.symm.trans he')
  constructor
  · by_contra! h
    have h' : mate x < a := lt_of_le_of_ne h hna
    exact hplanar (mate x) a x b h' hax hxb (hinv x) hb
  · by_contra! h
    have h' : b < mate x := lt_of_le_of_ne h (Ne.symm hnb)
    exact hplanar a x b (mate x) hax hxb h' hb rfl

theorem closed_between {α : Type*} [LinearOrder α] {mate : α → α}
    (hinv : Function.Involutive mate) (hplanar : Noncrossing mate)
    {D : Finset α} (hD : Closed mate D) {a b : α} (hb : mate a = b) :
    Closed mate (D.filter (fun x => a < x ∧ x < b)) := by
  intro x hx
  obtain ⟨hmem,hax,hxb⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hD x hmem, noncrossing_between hinv hplanar hb hax hxb⟩


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

variable {α : Type*} [DecidableEq α]

def insideCount (S D : Finset α) : ℕ :=
  ∑ a ∈ S, if a ∈ D then 1 else 0

def splitCount (E : Finset (α × α)) (D : Finset α) : ℕ :=
  ∑ e ∈ E, if (e.1 ∈ D ↔ e.2 ∈ D) then 0 else 1

def cutCost (S : Finset α) (E : Finset (α × α)) (D : Finset α) : ℕ :=
  insideCount S D + splitCount E D

def survives (A S : Finset α) (E : Finset (α × α)) (mate : α → α) : Prop :=
  ∀ D ⊆ A, D.Nonempty → Closed mate D → 2 ≤ cutCost S E D

theorem insideCount_congr {S D D' : Finset α}
    (h : ∀ a ∈ S, a ∈ D ↔ a ∈ D') : insideCount S D = insideCount S D' := by
  unfold insideCount
  exact Finset.sum_congr rfl (fun a ha => if_congr (h a ha) rfl rfl)

theorem splitCount_congr {E : Finset (α × α)} {D D' : Finset α}
    (h : ∀ e ∈ E, (e.1 ∈ D ↔ e.1 ∈ D') ∧ (e.2 ∈ D ↔ e.2 ∈ D')) :
    splitCount E D = splitCount E D' := by
  unfold splitCount
  exact Finset.sum_congr rfl (fun e he => if_congr (iff_congr (h e he).1 (h e he).2) rfl rfl)

theorem cutCost_insert {S : Finset α} {E : Finset (α × α)}
    {x : α} {e : α × α} (hx : x ∉ S) (he : e ∉ E) (D : Finset α) :
    cutCost (insert x S) (insert e E) D =
      (if x ∈ D then 1 else 0) + (if (e.1 ∈ D ↔ e.2 ∈ D) then 0 else 1) + cutCost S E D := by
  simp only [cutCost,insideCount,splitCount,Finset.sum_insert hx,Finset.sum_insert he]
  omega

theorem cutCost_insert_single {S : Finset α} {E : Finset (α × α)}
    {z : α} (hz : z ∉ S) (D : Finset α) :
    cutCost (insert z S) E D = (if z ∈ D then 1 else 0) + cutCost S E D := by
  simp only [cutCost,insideCount,Finset.sum_insert hz, Nat.add_assoc]

theorem survives_peel {A S : Finset α} {E : Finset (α × α)}
    {x y z : α} {mate rest : α → α}
    (hinv : Function.Involutive mate) (hxy : mate x = y)
    (hx : x ∉ S) (hz : z ∉ S) (hscan : (y,z) ∉ E)
    (hkeepS : S ⊆ A \ {x,y})
    (hkeepE : ∀ e ∈ E, e.1 ∈ A \ {x,y} ∧ e.2 ∈ A \ {x,y})
    (hzA : z ∈ A \ {x,y})
    (hrest : ∀ a ∈ A \ {x,y}, rest a = mate a) :
    survives A (insert x S) (insert (y,z) E) mate ↔
      survives (A \ {x,y}) (insert z S) E rest := by
  constructor
  · intro h D hD hne hcl
    have hxD : x ∉ D := fun hmem => (Finset.mem_sdiff.mp (hD hmem)).2 (by simp)
    have hyD : y ∉ D := fun hmem => (Finset.mem_sdiff.mp (hD hmem)).2 (by simp)
    have hcl' : Closed mate D := fun a ha => hrest a (hD ha) ▸ hcl a ha
    have hcost := h D (hD.trans Finset.sdiff_subset) hne hcl'
    rw [cutCost_insert hx hscan] at hcost
    rw [cutCost_insert_single hz]
    by_cases hzd : z ∈ D <;> simpa [hxD,hyD,hzd] using hcost
  · intro h D hDA hne hcl
    let D' := D \ {x,y}
    have hD' : D' ⊆ A \ {x,y} := by
      intro a ha
      obtain ⟨hda,hrem⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_sdiff.mpr ⟨hDA hda,hrem⟩
    have hrem : Closed mate ({x,y} : Finset α) := by
      simpa [hxy] using closed_pair hinv x
    have hcl' : Closed rest D' := by
      intro a ha
      rw [hrest a (hD' ha)]
      exact closed_sdiff hinv hcl hrem a ha
    have known (a : α) (ha : a ∈ A \ {x,y}) : a ∈ D ↔ a ∈ D' :=
      ⟨fun hd => Finset.mem_sdiff.mpr ⟨hd,(Finset.mem_sdiff.mp ha).2⟩,
        fun hd => (Finset.mem_sdiff.mp hd).1⟩
    have hcost : cutCost S E D = cutCost S E D' :=
      congrArg₂ Nat.add
        (insideCount_congr (fun a ha => known a (hkeepS ha)))
        (splitCount_congr (fun e he => ⟨known e.1 (hkeepE e he).1, known e.2 (hkeepE e he).2⟩))
    have hxyD : x ∈ D ↔ y ∈ D := hxy ▸ hcl.iff_mem hinv x
    rw [cutCost_insert hx hscan,hcost]
    by_cases hne' : D'.Nonempty
    · have hsmall := h D' hD' hne' hcl'
      rw [cutCost_insert_single hz] at hsmall
      simp only [← known z hzA] at hsmall
      by_cases hxD : x ∈ D
      · have hyD := hxyD.mp hxD
        by_cases hzd : z ∈ D <;> simp [hxD,hyD,hzd] at * <;> omega
      · have hyD := hxyD.not.mp hxD
        by_cases hzd : z ∈ D <;> simpa [hxD,hyD,hzd] using hsmall
    · obtain ⟨a,ha⟩ := hne
      have hrem' : a ∈ ({x,y} : Finset α) := by
        by_contra hno
        exact hne' ⟨a,Finset.mem_sdiff.mpr ⟨ha,hno⟩⟩
      have hxD : x ∈ D := by
        rcases Finset.mem_insert.mp hrem' with rfl | hy
        · exact ha
        · rw [Finset.mem_singleton.mp hy] at ha
          exact hxyD.mpr ha
      have hyD := hxyD.mp hxD
      have hzd : z ∉ D := fun hd => hne' ⟨z,(known z hzA).mp hd⟩
      simp [hxD,hyD,hzd]


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

def block (n p q : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => p ≤ v.val ∧ v.val < q)

@[simp] theorem mem_block {n p q : ℕ} {v : Fin n} :
    v ∈ block n p q ↔ p ≤ v.val ∧ v.val < q := by simp [block]

def live (n l u : ℕ) (x : Fin n) : Finset (Fin n) :=
  insert x (block n (l+1) u)

def scans (n l u b : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => l < e.1.val ∧ e.2.val < u ∧
    e.2.val = e.1.val+1 ∧
    ((e.1.val < b ∧ e.1.val % 2 = 1) ∨ (b < e.1.val ∧ e.1.val % 2 = 0)))

@[simp] theorem mem_scans {n l u b : ℕ} {e : Fin n × Fin n} :
    e ∈ scans n l u b ↔ l < e.1.val ∧ e.2.val < u ∧
      e.2.val = e.1.val+1 ∧
      ((e.1.val < b ∧ e.1.val % 2 = 1) ∨ (b < e.1.val ∧ e.1.val % 2 = 0)) := by
  simp [scans]

theorem closed_block_between {n : ℕ} {mate : Fin n → Fin n}
    (hinv : Function.Involutive mate) (hplanar : Noncrossing mate)
    {a b : Fin n} (hb : mate a = b) :
    Closed mate (block n (a.val+1) b.val) := by
  intro x hx
  have h := mem_block.mp hx
  have h₁ : a < x := by exact h.1
  have h₂ : x < b := by exact h.2
  obtain ⟨hlo,hhi⟩ := noncrossing_between hinv hplanar hb h₁ h₂
  exact mem_block.mpr ⟨hlo,hhi⟩

theorem paired_opposite_parity {n : ℕ} {mate : Fin n → Fin n} {A : Finset (Fin n)}
    (hinv : Function.Involutive mate) (hplanar : Noncrossing mate)
    (hfix : ∀ v ∈ A, mate v ≠ v) {a b : Fin n} (hmatch : mate a = b)
    (hab : a < b) (hsub : block n (a.val+1) b.val ⊆ A) :
    a.val % 2 ≠ b.val % 2 := by
  have hev := closed_card_even hinv _ (closed_block_between hinv hplanar hmatch)
    (fun v hv => hfix v (hsub hv))
  have hD : block n (a.val+1) b.val = Finset.Ioo a b := by
    ext v
    simp only [mem_block, Finset.mem_Ioo, Fin.lt_def]
    omega
  have hcard := Fin.card_Ioo a b
  rw [hD,hcard] at hev
  obtain ⟨k,hk⟩ := hev
  have hl : a.val < b.val := hab
  omega

theorem cost_zero_of_matched_scan {n : ℕ} {S : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    {D : Finset (Fin n)} (hf : ∀ v ∈ S, v ∉ D)
    (he : ∀ e ∈ E, e.1 ∈ D ↔ e.2 ∈ D) : cutCost S E D = 0 := by
  unfold cutCost insideCount splitCount
  rw [Finset.sum_eq_zero (fun v hv => ite_eq_right (hf v hv)),
      Finset.sum_eq_zero (fun e hE => ite_eq_left (he e hE))]
  rfl

theorem empty_scan_block
    {n l u p q : ℕ} {x b : Fin n} {mate : Fin n → Fin n}
    (hs : survives (live n l u x) ({x,b} : Finset (Fin n)) (scans n l u b.val) mate)
    (hx : x.val = l ∨ x.val = u) (hpl : l < p) (hqu : q ≤ u)
    (hside : (q ≤ b.val ∧ p % 2 = 1 ∧ q % 2 = 1) ∨
      (b.val < p ∧ p % 2 = 0 ∧ q % 2 = 0))
    (hc : Closed mate (block n p q)) (hq : q ≤ n) : q ≤ p := by
  by_contra! hpq
  have hsubset : block n p q ⊆ live n l u x := by
    intro v hv
    obtain ⟨hv₁,hv₂⟩ := mem_block.mp hv
    exact Finset.mem_insert_of_mem (mem_block.mpr ⟨by omega,by omega⟩)
  let a : Fin n := ⟨p,by omega⟩
  have hne : (block n p q).Nonempty := ⟨a, mem_block.mpr ⟨Nat.le_refl _,hpq⟩⟩
  have hcost := hs _ hsubset hne hc
  apply (by decide : ¬ 2 ≤ (0 : ℕ))
  convert hcost using 1
  symm
  apply cost_zero_of_matched_scan
  · intro v hv hvD
    obtain ⟨hlo,hhi⟩ := mem_block.mp hvD
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> omega
  · intro e he
    obtain ⟨hl,hu,heq,hpar⟩ := mem_scans.mp he
    rw [mem_block, mem_block]
    omega


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

theorem sides_closed {n l u : ℕ} {x : Fin n} {mate : Fin n → Fin n}
    (hinv : Function.Involutive mate) (hplan : Noncrossing mate)
    (hactive : Closed mate (live n l u x))
    (hx : x.val = l ∨ x.val = u)
    (hy : l < (mate x).val ∧ (mate x).val < u) :
    Closed mate (block n (l+1) (mate x).val) ∧
      Closed mate (block n ((mate x).val+1) u) := by
  let y := mate x
  have hclosed : Closed mate ((live n l u x) \ {x,y}) :=
    closed_sdiff hinv hactive (closed_pair hinv x)
  have comp (P Q : Finset (Fin n))
      (heq : (live n l u x \ {x,y}) \ P = Q) (hp : Closed mate P) :
      Closed mate Q :=
    heq ▸ closed_sdiff hinv hclosed hp
  rcases hx with hx | hx
  · have hLeft : Closed mate (block n (l+1) y.val) := by
      simpa only [hx] using closed_block_between hinv hplan (a := x) (b := y) rfl
    refine ⟨hLeft, comp _ _ ?_ hLeft⟩
    ext v
    simp only [live, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_block,
      Fin.ext_iff]
    change ((v.val = x.val ∨ (l+1 ≤ v.val ∧ v.val < u)) ∧
      ¬ (v.val = x.val ∨ v.val = y.val)) ∧ ¬ (l+1 ≤ v.val ∧ v.val < y.val) ↔
      y.val+1 ≤ v.val ∧ v.val < u
    omega
  · have hRight : Closed mate (block n (y.val+1) u) := by
      simpa only [hx] using closed_block_between hinv hplan (a := y) (b := x) (hinv x)
    refine ⟨comp _ _ ?_ hRight,hRight⟩
    ext v
    simp only [live, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_block,
      Fin.ext_iff]
    change ((v.val = x.val ∨ (l+1 ≤ v.val ∧ v.val < u)) ∧
      ¬ (v.val = x.val ∨ v.val = y.val)) ∧ ¬ (y.val+1 ≤ v.val ∧ v.val < u) ↔
      l+1 ≤ v.val ∧ v.val < y.val
    omega

theorem mate_extreme {n l u : ℕ} {x b : Fin n} {mate : Fin n → Fin n}
    (hinv : Function.Involutive mate) (hplan : Noncrossing mate)
    (hactive : Closed mate (live n l u x))
    (hfix : ∀ a ∈ live n l u x, mate a ≠ a)
    (hs : survives (live n l u x) ({x,b} : Finset (Fin n)) (scans n l u b.val) mate)
    (hx : x.val = l ∨ x.val = u) (hb : l < b.val ∧ b.val < u)
    (he : l % 2 = 0 ∧ u % 2 = 0 ∧ b.val % 2 = 1) (hu : u ≤ n) :
    let y := (mate x).val
    (y < b.val ∧ y = l+1) ∨
    (b.val < y ∧ y+1 = u) ∨
    (y = b.val ∧ l+1 = b.val ∧ b.val+1 = u) := by
  dsimp only
  let y := mate x
  have hxA : x ∈ live n l u x := Finset.mem_insert_self _ _
  have hyA : y ∈ live n l u x := hactive x hxA
  have hyx : y ≠ x := hfix x hxA
  have hy : l < y.val ∧ y.val < u := by
    have hy' := Finset.mem_of_mem_insert_of_ne hyA hyx
    simpa [Nat.succ_le_iff] using (mem_block.mp hy')
  have hxpar : x.val % 2 = 0 := hx.elim (fun z => z.symm ▸ he.1) (fun z => z.symm ▸ he.2.1)
  have hypar : y.val % 2 = 1 := by
    have hop : x.val % 2 ≠ y.val % 2 := by
      rcases hx with hxl | hxu
      · apply paired_opposite_parity hinv hplan hfix rfl (by show x.val < y.val; omega)
        intro z hz
        obtain ⟨hz₁,hz₂⟩ := mem_block.mp hz
        exact Finset.mem_insert_of_mem (mem_block.mpr ⟨by omega,by omega⟩)
      · apply Ne.symm
        apply paired_opposite_parity hinv hplan hfix (hinv x) (by show y.val < x.val; omega)
        intro z hz
        obtain ⟨hz₁,hz₂⟩ := mem_block.mp hz
        exact Finset.mem_insert_of_mem (mem_block.mpr ⟨by omega,by omega⟩)
    omega
  obtain ⟨hleft,hright⟩ := sides_closed hinv hplan hactive hx hy
  have below (h : y.val ≤ b.val) : y.val = l+1 := by
    have hz := empty_scan_block hs hx (p := l+1) (q := y.val)
      (by omega) (by omega) (Or.inl ⟨h,by omega,hypar⟩) hleft (by omega)
    omega
  have above (h : b.val ≤ y.val) : y.val+1 = u := by
    have hz := empty_scan_block hs hx (p := y.val+1) (q := u)
      (by omega) (by omega) (Or.inr ⟨by omega,by omega,he.2.1⟩) hright hu
    omega
  rcases lt_trichotomy y.val b.val with hl | hEq | hr
  · exact Or.inl ⟨hl,below hl.le⟩
  · exact Or.inr (Or.inr ⟨hEq,(below hEq.le).symm.trans hEq,hEq.symm ▸ above hEq.ge⟩)
  · exact Or.inr (Or.inl ⟨hr,above hr.le⟩)


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

structure Layout {α : Type*} [LinearOrder α]
    (A S : Finset α) (E : Finset (α × α)) (mate : α → α) : Prop where
  involutive : Function.Involutive mate
  active : Closed mate A
  fixed_iff : ∀ a, mate a = a ↔ a ∉ A
  planar : Noncrossing mate
  cuts : survives A S E mate

variable {α : Type*} [LinearOrder α]

def erasePair (x y : α) (mate : α → α) (a : α) : α :=
  if a = x ∨ a = y then a else mate a

def addPair (x y : α) (rest : α → α) (a : α) : α :=
  if a = x then y else if a = y then x else rest a

theorem erasePair_keep {x y a : α} {A : Finset α} {mate : α → α}
    (ha : a ∈ A \ {x,y}) : erasePair x y mate a = mate a := by
  have h : ¬ (a = x ∨ a = y) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_sdiff.mp ha).2
  simp [erasePair, h]

theorem addPair_keep {x y a : α} {A : Finset α} {rest : α → α}
    (ha : a ∈ A \ {x,y}) : addPair x y rest a = rest a := by
  have h : ¬ (a = x ∨ a = y) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_sdiff.mp ha).2
  simp [addPair, not_or.mp h]

theorem erase_pair_layout {A S : Finset α} {E : Finset (α × α)}
    {x y z : α} {mate : α → α}
    (h : Layout A (insert x S) (insert (y,z) E) mate) (hxy : mate x = y)
    (hx : x ∉ S) (hz : z ∉ S) (hscan : (y,z) ∉ E)
    (hkeepS : S ⊆ A \ {x,y})
    (hkeepE : ∀ e ∈ E, e.1 ∈ A \ {x,y} ∧ e.2 ∈ A \ {x,y})
    (hzA : z ∈ A \ {x,y}) :
    Layout (A \ {x,y}) (insert z S) E (erasePair x y mate) := by
  have hinv := h.involutive
  have hb : Closed mate ({x,y} : Finset α) := by simpa [hxy] using closed_pair hinv x
  have ha : Closed mate (A \ {x,y}) := closed_sdiff hinv h.active hb
  have hkeep (a : α) (hm : a ∉ ({x,y} : Finset α)) : erasePair x y mate a = mate a := by
    have hm' : ¬ (a = x ∨ a = y) := by simpa [Finset.mem_insert] using hm
    simp [erasePair,hm']
  refine ⟨?_,?_,?_,?_,(survives_peel hinv hxy hx hz hscan hkeepS hkeepE hzA
    (fun _ => erasePair_keep)).mp h.cuts⟩
  · intro a
    by_cases hm : a ∈ ({x,y} : Finset α)
    · have he : erasePair x y mate a = a := by
        have hm' : a = x ∨ a = y := by simpa using hm
        simp [erasePair,hm']
      rw [he,he]
    · rw [hkeep a hm, hkeep (mate a) (fun hm' => hm ((hb.iff_mem hinv a).mpr hm'))]
      exact hinv a
  · intro a hs
    rw [erasePair_keep hs]
    exact ha a hs
  · intro a
    by_cases hm : a ∈ ({x,y} : Finset α)
    · have he : a = x ∨ a = y := by simpa using hm
      simp [erasePair,he,hm]
    · rw [hkeep a hm,h.fixed_iff]
      simp [hm]
  · intro a b c d hab hbc hcd hac hbd
    have no (u v : α) (huv : u < v) (he : erasePair x y mate u = v) :
        u ∉ ({x,y} : Finset α) := by
      intro hu
      have hu' : u = x ∨ u = y := by simpa using hu
      exact huv.ne (by simpa [erasePair,hu'] using he)
    exact h.planar a b c d hab hbc hcd
      ((hkeep a (no a c (hab.trans hbc) hac)).symm.trans hac)
      ((hkeep b (no b d (hbc.trans hcd) hbd)).symm.trans hbd)

def uniformInside (A : Finset α) (x y : α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A,
    (min x y < a ∧ a < max x y) ↔ (min x y < b ∧ b < max x y)

theorem add_pair_layout {A S : Finset α} {E : Finset (α × α)}
    {x y z : α} {rest : α → α}
    (h : Layout (A \ {x,y}) (insert z S) E rest)
    (hxA : x ∈ A) (hyA : y ∈ A) (hxy : x ≠ y)
    (hcut : uniformInside (A \ {x,y}) x y)
    (hx : x ∉ S) (hz : z ∉ S) (hscan : (y,z) ∉ E)
    (hkeepS : S ⊆ A \ {x,y})
    (hkeepE : ∀ e ∈ E, e.1 ∈ A \ {x,y} ∧ e.2 ∈ A \ {x,y})
    (hzA : z ∈ A \ {x,y}) :
    Layout A (insert x S) (insert (y,z) E) (addPair x y rest) := by
  let f := addPair x y rest
  have hxF : f x = y := by simp [f,addPair]
  have hyF : f y = x := by simp [f,addPair,Ne.symm hxy]
  have keep (a : α) (ha : a ∉ ({x,y} : Finset α)) : f a = rest a := by
    have hp : a ≠ x ∧ a ≠ y := by simpa using ha
    simp [f,addPair,hp.1,hp.2]
  have belong (a : α) (ha : a ∉ ({x,y} : Finset α)) :
      a ∈ A \ {x,y} ↔ a ∈ A := by simp [ha]
  have inv : Function.Involutive f := by
    intro a
    by_cases hp : a ∈ ({x,y} : Finset α)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [hxF,hyF]
    · by_cases ha : a ∈ A \ {x,y}
      · rw [keep a hp, keep (rest a) (Finset.mem_sdiff.mp (h.active a ha)).2]
        exact h.involutive a
      · have hh := (keep a hp).trans ((h.fixed_iff a).mpr ha)
        rw [hh,hh]
  have fixed (a : α) : f a = a ↔ a ∉ A := by
    by_cases hp : a ∈ ({x,y} : Finset α)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp [hxF,hxA,Ne.symm hxy]
      · simp [hyF,hyA,hxy]
    · rw [keep a hp,h.fixed_iff,belong a hp]
  have active : Closed f A := by
    intro a ha
    by_cases hp : a ∈ ({x,y} : Finset α)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rwa [hxF]
      · rwa [hyF]
    · rw [keep a hp]
      exact Finset.sdiff_subset (h.active a ((belong a hp).mpr ha))
  have newEdge (a b : α) (hab : a < b) (ha : a ∈ ({x,y} : Finset α))
      (hf : f a = b) : min x y = a ∧ max x y = b := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · rw [hxF] at hf
      subst b
      exact ⟨min_eq_left hab.le,max_eq_right hab.le⟩
    · rw [hyF] at hf
      subst b
      exact ⟨min_eq_right hab.le,max_eq_left hab.le⟩
  have oldEdge (a b : α) (hab : a < b) (ha : a ∉ ({x,y} : Finset α))
      (hf : f a = b) : a ∈ A \ {x,y} ∧ b ∈ A \ {x,y} := by
    have hne : f a ≠ a := fun e => hab.ne (e.symm.trans hf)
    have haA := (belong a ha).mpr (by
      by_contra hna
      exact hne ((fixed a).mpr hna))
    exact ⟨haA, (keep a ha).symm.trans hf ▸ h.active a haA⟩
  have planar : Noncrossing f := by
    intro a b c d hab hbc hcd hac hbd
    by_cases ha : a ∈ ({x,y} : Finset α)
    · obtain ⟨hlo,hhi⟩ := newEdge a c (hab.trans hbc) ha hac
      have hb : b ∉ ({x,y} : Finset α) := by
        intro he
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha he
        rcases ha with rfl | rfl <;> rcases he with rfl | rfl
        · exact lt_irrefl _ hab
        · rw [hxF] at hac
          exact hbc.ne hac
        · rw [hyF] at hac
          exact hbc.ne hac
        · exact lt_irrefl _ hab
      obtain ⟨hbA,hdA⟩ := oldEdge b d (hbc.trans hcd) hb hbd
      have hh := hcut b hbA d hdA
      rw [hlo,hhi] at hh
      exact (not_lt_of_ge hcd.le) ((hh.mp ⟨hab,hbc⟩).2)
    · by_cases hb : b ∈ ({x,y} : Finset α)
      · obtain ⟨hlo,hhi⟩ := newEdge b d (hbc.trans hcd) hb hbd
        obtain ⟨haA,hcA⟩ := oldEdge a c (hab.trans hbc) ha hac
        have hh := hcut c hcA a haA
        rw [hlo,hhi] at hh
        exact (not_lt_of_ge hab.le) ((hh.mp ⟨hbc,hcd⟩).1)
      · exact h.planar a b c d hab hbc hcd ((keep a ha).symm.trans hac)
          ((keep b hb).symm.trans hbd)
  exact ⟨inv,active,fixed,planar,
    (survives_peel inv hxF hx hz hscan hkeepS hkeepE hzA
      (fun _ ha => (addPair_keep ha).symm)).mpr h.cuts⟩


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

theorem left_live {n l u : ℕ} {x y z : Fin n}
    (hx : x.val = l ∨ x.val = u) (hy : y.val = l+1) (hz : z.val = l+2)
    (hzu : z.val < u) :
    live n l u x \ {x,y} = live n (l+2) u z := by
  ext a
  simp only [live,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,mem_block,Fin.ext_iff]
  omega

theorem right_live {n l u : ℕ} {x y z : Fin n}
    (hx : x.val = l ∨ x.val = u) (hy : y.val+1 = u) (hz : z.val+1 = y.val)
    (hlz : l < z.val) :
    live n l u x \ {x,y} = live n l (u-2) z := by
  ext a
  simp only [live,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,mem_block,Fin.ext_iff]
  omega

theorem left_scans {n l u b : ℕ} {y z : Fin n}
    (hl : l % 2 = 0) (hy : y.val = l+1) (hz : z.val = l+2)
    (hzb : z.val < b) (hbu : b < u) :
    scans n l u b = insert (y,z) (scans n (l+2) u b) := by
  ext e
  obtain ⟨a,d⟩ := e
  simp only [mem_scans,Finset.mem_insert,Prod.mk.injEq,Fin.ext_iff]
  omega

theorem right_scans {n l u b : ℕ} {y z : Fin n}
    (hu : u % 2 = 0) (hy : y.val+1 = u) (hz : z.val+1 = y.val)
    (hbz : b < z.val) (hlb : l < b) :
    scans n l u b = insert (z,y) (scans n l (u-2) b) := by
  ext e
  obtain ⟨a,d⟩ := e
  simp only [mem_scans,Finset.mem_insert,Prod.mk.injEq,Fin.ext_iff]
  omega

theorem scan_endpoints_live {n l u b : ℕ} {x : Fin n} {e : Fin n × Fin n}
    (h : e ∈ scans n l u b) : e.1 ∈ live n l u x ∧ e.2 ∈ live n l u x := by
  obtain ⟨h₁,h₂,h₃,_⟩ := mem_scans.mp h
  exact ⟨Finset.mem_insert_of_mem (mem_block.mpr ⟨by omega,by omega⟩),
    Finset.mem_insert_of_mem (mem_block.mpr ⟨by omega,by omega⟩)⟩

theorem extreme_uniform {n l u : ℕ} {x y : Fin n}
    (hx : x.val = l ∨ x.val = u)
    (hy : y.val = l+1 ∨ y.val+1 = u) :
    uniformInside (live n l u x \ {x,y}) x y := by
  intro a ha b hb
  simp only [live,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,mem_block,
    Fin.ext_iff] at ha hb
  have hl (c : Fin n) : min x y < c ↔ (x.val < c.val ∨ y.val < c.val) := by
    simp only [min_lt_iff, Fin.lt_def]
  have hu (c : Fin n) : c < max x y ↔ (c.val < x.val ∨ c.val < y.val) := by
    simp only [lt_max_iff, Fin.lt_def]
  rw [hl,hu,hl,hu]
  omega

theorem reverse_scan {A S : Finset α} [LinearOrder α] {E : Finset (α × α)}
    {x y : α} {mate : α → α}
    (hxy : (x,y) ∉ E) (hyx : (y,x) ∉ E) :
    survives A S (insert (x,y) E) mate ↔ survives A S (insert (y,x) E) mate := by
  have eqCost (D : Finset α) :
      cutCost S (insert (x,y) E) D = cutCost S (insert (y,x) E) D := by
    unfold cutCost splitCount
    rw [Finset.sum_insert hxy,Finset.sum_insert hyx]
    have h : (if (x ∈ D ↔ y ∈ D) then (0 : ℕ) else 1) =
        (if (y ∈ D ↔ x ∈ D) then 0 else 1) :=
      if_congr ⟨Iff.symm,Iff.symm⟩ rfl rfl
    change insideCount S D + ((if (x ∈ D ↔ y ∈ D) then 0 else 1) + _) =
      insideCount S D + ((if (y ∈ D ↔ x ∈ D) then 0 else 1) + _)
    rw [h]
  constructor <;> intro h D hD hne hc
  · rw [← eqCost]
    exact h D hD hne hc
  · rw [eqCost]
    exact h D hD hne hc


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

def representatives {n : ℕ} (mate : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => x < mate x)

def weight {n : ℕ} {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    (mate : Fin n → Fin n) : K :=
  ∏ x ∈ representatives mate, W (edge x.val (mate x).val)

theorem edge_swap (a b : ℕ) : edge a b = edge b a := by simp [edge,min_comm,max_comm]

theorem erasePair_representatives {n : ℕ} {x y : Fin n} {mate : Fin n → Fin n}
    (hxy : mate x = y) (hyx : mate y = x) (hne : x ≠ y) :
    representatives mate = insert (min x y) (representatives (erasePair x y mate)) := by
  ext a
  simp only [representatives, Finset.mem_filter, Finset.mem_univ, true_and,Finset.mem_insert]
  by_cases hx : a = x
  · subst a
    rcases lt_or_gt_of_ne hne with h | h
    · simp [hxy,h,min_eq_left h.le]
    · simp [hxy,h.not_gt,min_eq_right h.le,hne,erasePair]
  · by_cases hy : a = y
    · subst a
      rcases lt_or_gt_of_ne hne with h | h
      · simp [hyx,h.not_gt,min_eq_left h.le,Ne.symm hne,erasePair]
      · simp [hyx,h,min_eq_right h.le]
    · have hm : a ≠ min x y := by
        rcases le_total x y with h | h
        · simpa [min_eq_left h] using hx
        · simpa [min_eq_right h] using hy
      simp [erasePair,hx,hy,hm]

theorem erasePair_weight {n : ℕ} {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    {x y : Fin n} {mate : Fin n → Fin n}
    (hxy : mate x = y) (hyx : mate y = x) (hne : x ≠ y) :
    weight W mate = W (edge x.val y.val) * weight W (erasePair x y mate) := by
  have hm : min x y ∉ representatives (erasePair x y mate) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      intro hv
      have hh := (Finset.mem_filter.mp hv).2
      simpa [erasePair] using hh
    · rw [min_eq_right h]
      intro hv
      have hh := (Finset.mem_filter.mp hv).2
      simpa [erasePair] using hh
  unfold weight
  rw [erasePair_representatives hxy hyx hne,Finset.prod_insert hm]
  have hmain : W (edge (min x y).val (mate (min x y)).val) = W (edge x.val y.val) := by
    rcases le_total x y with h | h
    · simp [min_eq_left h,hxy]
    · simp [min_eq_right h,hyx,edge_swap y.val x.val]
  rw [hmain]
  congr 1
  apply Finset.prod_congr rfl
  intro a ha
  have hlt := (Finset.mem_filter.mp ha).2
  have hne' : a ≠ x ∧ a ≠ y := by
    constructor
    · rintro rfl
      simp [erasePair] at hlt
    · rintro rfl
      simp [erasePair] at hlt
  simp [erasePair,hne'.1,hne'.2]

theorem add_erase_pair {α : Type*} [LinearOrder α] {x y : α} {mate : α → α}
    (hx : mate x = y) (hy : mate y = x) (hne : x ≠ y) :
    addPair x y (erasePair x y mate) = mate := by
  funext a
  by_cases h₁ : a = x
  · subst a
    simp [addPair,hx]
  · by_cases h₂ : a = y
    · subst a
      simp [addPair,hy,Ne.symm hne]
    · simp [addPair,erasePair,h₁,h₂]

theorem erase_add_pair {α : Type*} [LinearOrder α] {x y : α} {mate : α → α}
    (hx : mate x = x) (hy : mate y = y) :
    erasePair x y (addPair x y mate) = mate := by
  funext a
  by_cases h₁ : a = x
  · subst a
    simp [erasePair,hx]
  · by_cases h₂ : a = y
    · subst a
      simp [erasePair,hy]
    · simp [addPair,erasePair,h₁,h₂]

noncomputable def layouts {n : ℕ} (A S : Finset (Fin n)) (E : Finset (Fin n × Fin n)) :
    Finset (Fin n → Fin n) := by
  classical
  exact Finset.univ.filter (Layout A S E)

@[simp] theorem mem_layouts {n : ℕ} {A S : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    {mate : Fin n → Fin n} : mate ∈ layouts A S E ↔ Layout A S E mate := by
  classical
  simp [layouts]

noncomputable def partitionSum {n : ℕ} {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    (A S : Finset (Fin n)) (E : Finset (Fin n × Fin n)) : K :=
  ∑ mate ∈ layouts A S E, weight W mate

theorem peel_sum {n : ℕ} {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    {A S : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    {x y z : Fin n} (hxA : x ∈ A) (hyA : y ∈ A) (hxy : x ≠ y)
    (hcut : uniformInside (A \ {x,y}) x y)
    (hx : x ∉ S) (hz : z ∉ S) (hscan : (y,z) ∉ E)
    (hkeepS : S ⊆ A \ {x,y})
    (hkeepE : ∀ e ∈ E, e.1 ∈ A \ {x,y} ∧ e.2 ∈ A \ {x,y})
    (hzA : z ∈ A \ {x,y}) :
    (∑ m ∈ (layouts A (insert x S) (insert (y,z) E)).filter (fun m => m x = y), weight W m) =
      W (edge x.val y.val) * partitionSum W (A \ {x,y}) (insert z S) E := by
  classical
  rw [partitionSum,Finset.mul_sum]
  refine Finset.sum_bij (fun m _ => erasePair x y m) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm,hxy'⟩ := Finset.mem_filter.mp hm
    exact mem_layouts.mpr
      (erase_pair_layout (mem_layouts.mp hm) hxy' hx hz hscan hkeepS hkeepE hzA)
  · intro m hm u hu heq
    obtain ⟨hm,hxy'⟩ := Finset.mem_filter.mp hm
    obtain ⟨hu,hxy''⟩ := Finset.mem_filter.mp hu
    have hm' : m y = x := hxy' ▸ (mem_layouts.mp hm).involutive x
    have hu' : u y = x := hxy'' ▸ (mem_layouts.mp hu).involutive x
    rw [← add_erase_pair hxy' hm' hxy, ← add_erase_pair hxy'' hu' hxy, heq]
  · intro m hm
    have hh := mem_layouts.mp hm
    refine ⟨addPair x y m, Finset.mem_filter.mpr ⟨mem_layouts.mpr
      (add_pair_layout hh hxA hyA hxy hcut hx hz hscan hkeepS hkeepE hzA), by simp [addPair]⟩, ?_⟩
    exact erase_add_pair ((hh.fixed_iff x).mpr (by simp)) ((hh.fixed_iff y).mpr (by simp))
  · intro m hm
    obtain ⟨hm,hxy'⟩ := Finset.mem_filter.mp hm
    exact erasePair_weight W hxy' (hxy' ▸ (mem_layouts.mp hm).involutive x) hxy


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

noncomputable def stateLayouts {n : ℕ} (l u : ℕ) (b x : Fin n) :
    Finset (Fin n → Fin n) :=
  layouts (live n l u x) {x,b} (scans n l u b.val)

noncomputable def stateSum {n : ℕ} {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    (l u : ℕ) (b x : Fin n) : K :=
  partitionSum W (live n l u x) {x,b} (scans n l u b.val)

theorem layouts_reverse_scan {n : ℕ} {A S : Finset (Fin n)}
    {E : Finset (Fin n × Fin n)} {y z : Fin n}
    (hyz : (y,z) ∉ E) (hzy : (z,y) ∉ E) :
    layouts A S (insert (y,z) E) = layouts A S (insert (z,y) E) := by
  ext mate
  simp only [mem_layouts]
  constructor
  · intro h
    exact { h with cuts := (reverse_scan hyz hzy).mp h.cuts }
  · intro h
    exact { h with cuts := (reverse_scan hyz hzy).mpr h.cuts }

theorem left_fiber {n l u : ℕ} {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    {x y z b : Fin n} (hx : x.val = l ∨ x.val = u)
    (hy : y.val = l+1) (hz : z.val = l+2)
    (hzb : z.val < b.val) (hbu : b.val < u) (hl : l % 2 = 0) :
    (∑ m ∈ (stateLayouts l u b x).filter (fun m => m x = y), weight W m) =
      W (edge x.val y.val) * stateSum W (l+2) u b z := by
  classical
  let A := live n l u x
  let E := scans n (l+2) u b.val
  have hA : A \ {x,y} = live n (l+2) u z := left_live hx hy hz (hzb.trans hbu)
  have hs : scans n l u b.val = insert (y,z) E := left_scans hl hy hz hzb hbu
  have hxA : x ∈ A := Finset.mem_insert_self _ _
  have hyA : y ∈ A := Finset.mem_insert_of_mem (mem_block.mpr ⟨by omega,by omega⟩)
  have hne : x ≠ y := by
    intro hh
    have hh' := congrArg Fin.val hh
    omega
  have hxb : x ∉ ({b} : Finset (Fin n)) := by
    rw [Finset.mem_singleton]
    intro hh
    have hh' := congrArg Fin.val hh
    omega
  have hzb' : z ∉ ({b} : Finset (Fin n)) := by
    rw [Finset.mem_singleton]
    intro hh
    exact hzb.ne (congrArg Fin.val hh)
  have hnot : (y,z) ∉ E := by
    simp only [E, mem_scans, Prod.fst, Prod.snd,hy]
    omega
  have hS : ({b} : Finset (Fin n)) ⊆ A \ {x,y} := by
    intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    rw [hA]
    exact Finset.mem_insert_of_mem (mem_block.mpr ⟨by omega, hbu⟩)
  have hE : ∀ e ∈ E, e.1 ∈ A \ {x,y} ∧ e.2 ∈ A \ {x,y} := by
    intro e he
    rw [hA]
    exact scan_endpoints_live he
  have hzA : z ∈ A \ {x,y} := by
    rw [hA]
    exact Finset.mem_insert_self _ _
  unfold stateLayouts stateSum
  rw [hs]
  simpa only [hA] using peel_sum W hxA hyA hne (extreme_uniform hx (Or.inl hy))
    hxb hzb' hnot hS hE hzA

theorem right_fiber {n l u : ℕ} {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    {x y z b : Fin n} (hx : x.val = l ∨ x.val = u)
    (hy : y.val+1 = u) (hz : z.val+1 = y.val)
    (hbz : b.val < z.val) (hlb : l < b.val) (hu : u % 2 = 0) :
    (∑ m ∈ (stateLayouts l u b x).filter (fun m => m x = y), weight W m) =
      W (edge x.val y.val) * stateSum W l (u-2) b z := by
  classical
  let A := live n l u x
  let E := scans n l (u-2) b.val
  have hA : A \ {x,y} = live n l (u-2) z := right_live hx hy hz (hlb.trans hbz)
  have hs : scans n l u b.val = insert (z,y) E := right_scans hu hy hz hbz hlb
  have hxA : x ∈ A := Finset.mem_insert_self _ _
  have hyA : y ∈ A := Finset.mem_insert_of_mem (mem_block.mpr ⟨by omega,by omega⟩)
  have hne : x ≠ y := by
    intro hh
    have hh' := congrArg Fin.val hh
    omega
  have hxb : x ∉ ({b} : Finset (Fin n)) := by
    rw [Finset.mem_singleton]
    intro hh
    have hh' := congrArg Fin.val hh
    omega
  have hzb' : z ∉ ({b} : Finset (Fin n)) := by
    rw [Finset.mem_singleton]
    intro hh
    exact hbz.ne (congrArg Fin.val hh).symm
  have hyz : (y,z) ∉ E := by
    simp only [E, mem_scans, Prod.fst, Prod.snd]
    omega
  have hzy : (z,y) ∉ E := by
    simp only [E, mem_scans, Prod.fst, Prod.snd]
    omega
  have hS : ({b} : Finset (Fin n)) ⊆ A \ {x,y} := by
    intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    rw [hA]
    exact Finset.mem_insert_of_mem (mem_block.mpr ⟨by omega,by omega⟩)
  have hE : ∀ e ∈ E, e.1 ∈ A \ {x,y} ∧ e.2 ∈ A \ {x,y} := by
    intro e he
    rw [hA]
    exact scan_endpoints_live he
  have hzA : z ∈ A \ {x,y} := by
    rw [hA]
    exact Finset.mem_insert_self _ _
  unfold stateLayouts stateSum
  rw [hs, ← layouts_reverse_scan hyz hzy]
  simpa only [hA] using peel_sum W hxA hyA hne (extreme_uniform hx (Or.inr hy))
    hxb hzb' hyz hS hE hzA


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

theorem terminal_layout {n : ℕ} {x b : Fin n} (hxb : x ≠ b) :
    Layout ({x,b} : Finset (Fin n)) {x,b} ∅ (addPair x b id) := by
  let m := addPair x b id
  have hx : m x = b := by simp [m,addPair]
  have hb : m b = x := by simp [m,addPair,hxb.symm]
  have hout (a : Fin n) (ha : a ∉ ({x,b} : Finset (Fin n))) : m a = a := by
    have hh : a ≠ x ∧ a ≠ b := by simpa using ha
    simp [m,addPair,hh.1,hh.2]
  have hinv : Function.Involutive m := by
    intro a
    by_cases h : a ∈ ({x,b} : Finset (Fin n))
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> simp [hx,hb]
    · rw [hout a h,hout a h]
  have hclosed : Closed m ({x,b} : Finset (Fin n)) := by
    simpa [hx] using closed_pair hinv x
  have hfix (a : Fin n) : m a = a ↔ a ∉ ({x,b} : Finset (Fin n)) := by
    refine ⟨?_,hout a⟩
    intro he ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hxb (he.symm.trans hx)
    · exact hxb (hb.symm.trans he)
  refine ⟨hinv,hclosed,hfix,?_,?_⟩
  · change Noncrossing m
    intro a v c t hav hvc hct hac hvt
    have ha : a ∈ ({x,b} : Finset (Fin n)) := by
      by_contra hna
      exact (hav.trans hvc).ne ((hout a hna).symm.trans hac)
    have hv : v ∈ ({x,b} : Finset (Fin n)) := by
      by_contra hnv
      exact (hvc.trans hct).ne ((hout v hnv).symm.trans hvt)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hv
    rcases ha with rfl | rfl <;> rcases hv with rfl | rfl
    · exact lt_irrefl _ hav
    · rw [hx] at hac
      exact hvc.ne hac
    · rw [hb] at hac
      exact hvc.ne hac
    · exact lt_irrefl _ hav
  · intro D hD hne hcl
    obtain ⟨a,ha⟩ := hne
    have hap := hD ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at hap
    have both : x ∈ D ∧ b ∈ D := by
      rcases hap with haEq | haEq
      · have ha' : x ∈ D := haEq ▸ ha
        exact ⟨ha',hx ▸ hcl x ha'⟩
      · have ha' : b ∈ D := haEq ▸ ha
        exact ⟨hb ▸ hcl b ha',ha'⟩
    simp [cutCost,insideCount,splitCount,hxb,both.1,both.2]

theorem terminal_unique {n : ℕ} {x b : Fin n} {m : Fin n → Fin n}
    (h : Layout ({x,b} : Finset (Fin n)) {x,b} ∅ m) :
    m = addPair x b id := by
  have hm (a : Fin n) (ha : a ∈ ({x,b} : Finset (Fin n))) :
      m a ∈ ({x,b} : Finset (Fin n)) ∧ m a ≠ a :=
    ⟨h.active a ha,fun he => ((h.fixed_iff a).mp he) ha⟩
  have hx : m x = b := by
    obtain ⟨ha,hn⟩ := hm x (by simp)
    exact (Finset.mem_insert.mp ha).resolve_left hn |> Finset.mem_singleton.mp
  have hb : m b = x := hx ▸ h.involutive x
  funext a
  by_cases hax : a = x
  · subst a
    simp [addPair,hx]
  · by_cases hab : a = b
    · subst a
      simp [addPair,hb,hax]
    · rw [(h.fixed_iff a).mpr (by simp [hax,hab])]
      simp [addPair,hax,hab]

theorem terminal_state {n l u : ℕ} {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    {x b : Fin n} (hx : x.val = l ∨ x.val = u)
    (hl : l+1 = b.val) (hu : b.val+1 = u) :
    stateSum W l u b x = W (edge x.val b.val) := by
  have hxb : x ≠ b := by
    intro he
    have hv := congrArg Fin.val he
    omega
  have hA : live n l u x = {x,b} := by
    ext a
    simp only [live,Finset.mem_insert,Finset.mem_singleton,mem_block,Fin.ext_iff]
    omega
  have hE : scans n l u b.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨h₁,h₂,h₃,_⟩ := mem_scans.mp he
    omega
  unfold stateSum partitionSum
  rw [hA,hE]
  have hL : layouts ({x,b} : Finset (Fin n)) {x,b} ∅ = {addPair x b id} := by
    ext m
    rw [mem_layouts,Finset.mem_singleton]
    exact ⟨terminal_unique,fun he => he.symm ▸ terminal_layout hxb⟩
  rw [hL,Finset.sum_singleton]
  have hm := erasePair_weight (mate := addPair x b id) W (by simp [addPair])
    (by simp [addPair,hxb.symm]) hxb
  rw [erase_add_pair rfl rfl] at hm
  have hId : weight W (id : Fin n → Fin n) = 1 := by
    have hR : representatives (id : Fin n → Fin n) = ∅ := by
      ext a
      simp [representatives]
    simp [weight,hR]
  simpa [hId] using hm


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

theorem state_recurrence {n l u : ℕ} {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    {x b : Fin n} (hx : x.val = l ∨ x.val = u)
    (hlb : l < b.val) (hbu : b.val < u) (hun : u ≤ n)
    (he : l % 2 = 0 ∧ u % 2 = 0 ∧ b.val % 2 = 1) :
    stateSum W l u b x =
      if l+1 = b.val ∧ b.val+1 = u then W (edge x.val b.val)
      else
        (if h : l+1 < b.val then
          W (edge x.val (l+1)) * stateSum W (l+2) u b ⟨l+2,by omega⟩ else 0) +
        (if h : b.val+1 < u then
          W (edge x.val (u-1)) * stateSum W l (u-2) b ⟨u-2,by omega⟩ else 0) := by
  classical
  by_cases hstop : l+1 = b.val ∧ b.val+1 = u
  · rw [ite_eq_left hstop]
    exact terminal_state W hx hstop.1 hstop.2
  · rw [ite_eq_right hstop]
    let M := stateLayouts l u b x
    let P (m : Fin n → Fin n) := l+1 < b.val ∧ (m x).val = l+1
    let Q (m : Fin n → Fin n) := b.val+1 < u ∧ (m x).val+1 = u
    have hor (m : Fin n → Fin n) (hm : m ∈ M) : ¬ P m ↔ Q m := by
      have hlayout : Layout (live n l u x) {x,b} (scans n l u b.val) m :=
        mem_layouts.mp hm
      obtain hL | hR | hzero := mate_extreme hlayout.involutive hlayout.planar hlayout.active
        (fun a ha hf => (hlayout.fixed_iff a).mp hf ha) hlayout.cuts hx ⟨hlb,hbu⟩ he hun
      · unfold P Q
        omega
      · unfold P Q
        omega
      · exact False.elim (hstop ⟨hzero.2.1,hzero.2.2⟩)
    have hsplit : stateSum W l u b x =
        (∑ m ∈ M.filter P, weight W m) + (∑ m ∈ M.filter Q, weight W m) := by
      have he : M.filter (fun m => ¬ P m) = M.filter Q := by
        ext m
        simp only [Finset.mem_filter]
        exact and_congr_right (hor m)
      change (∑ m ∈ M, weight W m) = _
      rw [← he]
      exact (Finset.sum_filter_add_sum_filter_not M P (weight W)).symm
    rw [hsplit]
    congr 1
    · by_cases hL : l+1 < b.val
      · rw [dite_eq_left hL]
        let y : Fin n := ⟨l+1,by omega⟩
        let z : Fin n := ⟨l+2,by omega⟩
        have hzb : z.val < b.val := by dsimp [z]; omega
        have hfilter : M.filter P = M.filter (fun m => m x = y) := by
          ext m
          simp [P,hL,y,Fin.ext_iff]
        rw [hfilter]
        exact left_fiber W hx rfl rfl hzb hbu he.1
      · rw [dite_eq_right hL]
        simp [P,hL]
    · by_cases hR : b.val+1 < u
      · rw [dite_eq_left hR]
        let y : Fin n := ⟨u-1,by omega⟩
        let z : Fin n := ⟨u-2,by omega⟩
        have hby : y.val+1 = u := by dsimp [y]; omega
        have hzy : z.val+1 = y.val := by dsimp [y,z]; omega
        have hbz : b.val < z.val := by dsimp [z]; omega
        have hfilter : M.filter Q = M.filter (fun m => m x = y) := by
          ext m
          simp only [Finset.mem_filter,Q,hR,true_and,Fin.ext_iff,y]
          exact and_congr_right (fun _ => by omega)
        rw [hfilter]
        exact right_fiber W hx hby hzy hbz hlb he.2.1
      · rw [dite_eq_right hR]
        simp [Q,hR]


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

def size (r s : ℕ) : ℕ := 2*(r+s+1)

def stopSite (r s : ℕ) : Fin (size r s) := ⟨2*r+1, by unfold size; omega⟩

noncomputable def geomL {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    (r s i j : ℕ) : K :=
  if h : 2*i < size r s then
    stateSum W (2*i) (size r s - 2*j) (stopSite r s) ⟨2*i,h⟩
  else 0

noncomputable def geomR {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    (r s i j : ℕ) : K :=
  if h : size r s - 2*j < size r s then
    stateSum W (2*i) (size r s - 2*j) (stopSite r s) ⟨size r s - 2*j,h⟩
  else 0

theorem geom_step {K : Type} [CommSemiring K] (W : ℕ × ℕ → K)
    {r s i j : ℕ} (hi : i ≤ r) (hj : j ≤ s) {x : Fin (size r s)}
    (hx : x.val = 2*i ∨ x.val = size r s - 2*j) :
    stateSum W (2*i) (size r s - 2*j) (stopSite r s) x =
      value r s W (geomL W r s) (geomR W r s) i j x.val := by
  have hn : size r s = 2*(r+s+1) := rfl
  have hb : (stopSite r s).val = 2*r+1 := rfl
  rw [state_recurrence W hx (by omega) (by omega) (by omega)
    ⟨by omega,by omega,by omega⟩]
  have hlast : (2*i+1 = (stopSite r s).val ∧ (stopSite r s).val+1 = size r s-2*j) ↔
      (i = r ∧ j = s) := by omega
  unfold value
  by_cases h : i = r ∧ j = s
  · rw [ite_eq_left (hlast.mpr h), ite_eq_left h,hb]
  · rw [ite_eq_right (hlast.not.mpr h),ite_eq_right h]
    congr 1
    · by_cases hL : i < r
      · have hL' : 2*i+1 < (stopSite r s).val := by omega
        have hvalid : 2*(i+1) < size r s := by omega
        rw [dite_eq_left hL',ite_eq_left hL,geomL,dite_eq_left hvalid]
        have he : 2 * (i+1) = 2*i+2 := by omega
        simp [he]
      · have hL' : ¬ 2*i+1 < (stopSite r s).val := by omega
        rw [dite_eq_right hL',ite_eq_right hL]
    · by_cases hR : j < s
      · have hR' : (stopSite r s).val+1 < size r s-2*j := by omega
        have hvalid : size r s-2*(j+1) < size r s := by omega
        rw [dite_eq_left hR',ite_eq_left hR,geomR,dite_eq_left hvalid]
        have he : size r s-2*(j+1) = size r s-2*j-2 := by omega
        have hState :
            stateSum W (2*i) (size r s-2*(j+1)) (stopSite r s) ⟨size r s-2*(j+1),hvalid⟩ =
              stateSum W (2*i) (size r s-2*j-2) (stopSite r s) ⟨size r s-2*j-2,by omega⟩ := by
          congr 1
        rw [hState]
        rfl
      · have hR' : ¬ (stopSite r s).val+1 < size r s-2*j := by omega
        rw [dite_eq_right hR',ite_eq_right hR]

theorem geom_spec {K : Type} [CommSemiring K] (W : ℕ × ℕ → K) (r s : ℕ) :
    spec r s W (geomL W r s) (geomR W r s) := by
  intro i j hi hj
  have hn : size r s = 2*(r+s+1) := rfl
  constructor
  · intro _
    have hvalid : 2*i < size r s := by omega
    rw [geomL,dite_eq_left hvalid]
    exact geom_step W hi hj (Or.inl rfl)
  · intro hj'
    have hvalid : size r s-2*j < size r s := by omega
    rw [geomR,dite_eq_left hvalid]
    exact geom_step W hi hj (Or.inr rfl)


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

theorem filter_classical {α : Type*} (S : Finset α) (p : α → Prop) (d : DecidablePred p) :
    @Finset.filter α p d S =
      @Finset.filter α p (fun a => Classical.propDecidable (p a)) S :=
  @Finset.filter_congr_decidable α S p d (fun a => Classical.propDecidable (p a))

theorem inter_classical {α : Type*} (S T : Finset α) (d : DecidableEq α) :
    @Min.min (Finset α) (@Finset.instMin α d) S T =
      @Min.min (Finset α) (@Finset.instMin α (fun a b => Classical.propDecidable (a = b))) S T := by
  have h : d = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [h]

noncomputable def initialStarts (n b : ℕ) : Finset (Fin n) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun a =>
    (0 < a.val ∧ a.val < b ∧ a.val % 2 = 1) ∨ (b < a.val ∧ a.val % 2 = 0))

@[simp] theorem mem_initialStarts {n b : ℕ} {a : Fin n} :
    a ∈ initialStarts n b ↔
      (0 < a.val ∧ a.val < b ∧ a.val % 2 = 1) ∨ (b < a.val ∧ a.val % 2 = 0) := by
  simp [initialStarts]

theorem initial_scan_count {n b : ℕ} (D : Finset (Fin n)) :
    splitCount (scans n 0 n b) D =
      ((initialStarts n b).filter (fun x => ∃ y : Fin n,
        y.val = x.val+1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card := by
  classical
  have hf (e : Fin n × Fin n) :
      (if (e.1 ∈ D ↔ e.2 ∈ D) then (0 : ℕ) else 1) =
      (if ¬ (e.1 ∈ D ↔ e.2 ∈ D) then 1 else 0) := by
    by_cases h : (e.1 ∈ D ↔ e.2 ∈ D) <;> simp [h]
  simp only [splitCount,hf,Finset.sum_boole,Nat.cast_id]
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    obtain ⟨hE,hd⟩ := Finset.mem_filter.mp he
    obtain ⟨h₀,_,hstep,hp⟩ := mem_scans.mp hE
    exact Finset.mem_filter.mpr ⟨mem_initialStarts.mpr
      (hp.elim (fun hp => Or.inl ⟨h₀,hp⟩) Or.inr),e.2,hstep,hd⟩
  · intro e he f hf h
    obtain ⟨_,_,hs,_⟩ := mem_scans.mp (Finset.mem_filter.mp he).1
    obtain ⟨_,_,ht,_⟩ := mem_scans.mp (Finset.mem_filter.mp hf).1
    refine Prod.ext h (Fin.ext ?_)
    have hh := congrArg Fin.val h
    omega
  · intro x hx
    obtain ⟨hX,y,hy,hd⟩ := Finset.mem_filter.mp hx
    have hp := mem_initialStarts.mp hX
    have hE : (x,y) ∈ scans n 0 n b := mem_scans.mpr
      ⟨hp.elim And.left (fun h => Nat.zero_lt_of_lt h.1), y.isLt, hy, hp.elim (fun h => Or.inl h.2) Or.inr⟩
    exact ⟨(x,y),Finset.mem_filter.mpr ⟨hE,hd⟩,rfl⟩

theorem initial_single_count {n : ℕ} (D S : Finset (Fin n)) :
    insideCount S D = (D ∩ S).card := by
  classical
  have hEq : S.filter (fun a => a ∈ D) = D ∩ S := by
    ext a
    simp [and_comm]
  unfold insideCount
  rw [Finset.sum_boole,hEq]
  rfl

noncomputable def initialLayouts {n : ℕ} (b : ℕ) : Finset (Fin n → Fin n) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let sites := (Finset.univ : Finset (Fin n))
  let singles := sites.filter (fun x => x.val = 0 ∨ x.val = b)
  let starts := initialStarts n b
  (Finset.univ : Finset (Fin n → Fin n)).filter (fun mate =>
    (∀ x, mate (mate x) = x ∧ mate x ≠ x) ∧
    (∀ i j k l, i < j → j < k → k < l → mate i = k → mate j ≠ l) ∧
    ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
      2 ≤ (D ∩ singles).card + (starts.filter (fun x => ∃ y : Fin n,
        y.val = x.val+1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card)

theorem initial_state {n : ℕ} {x b : Fin n} (hx : x.val = 0) :
    stateLayouts 0 n b x = initialLayouts b.val := by
  classical
  have hA : live n 0 n x = Finset.univ := by
    ext a
    have ha := a.isLt
    simp only [live, Finset.mem_insert, mem_block, Finset.mem_univ, iff_true, Fin.ext_iff]
    omega
  have hS : ({x,b} : Finset (Fin n)) =
      Finset.univ.filter (fun a : Fin n => a.val = 0 ∨ a.val = b.val) := by
    ext a
    simp [Fin.ext_iff, hx]
  unfold stateLayouts
  rw [hA]
  ext mate
  simp only [mem_layouts, initialLayouts, Finset.mem_filter, Finset.mem_univ,true_and]
  constructor
  · intro h
    refine ⟨fun a => ⟨h.involutive a, ?_⟩,h.planar,?_⟩
    · intro he
      exact (h.fixed_iff a).mp he (Finset.mem_univ a)
    · intro D hne hD
      have hc := h.cuts D (Finset.subset_univ D) hne (fun a ha => (hD a).mp ha)
      simpa only [cutCost,initial_single_count,initial_scan_count,hS,filter_classical,inter_classical] using hc
  · rintro ⟨hm,hp,hc⟩
    have hi : Function.Involutive mate := fun a => (hm a).1
    refine ⟨hi,fun a _ => Finset.mem_univ _,fun a => ?_,hp,?_⟩
    · simp [(hm a).2]
    · intro D _ hne hD
      have hh := hc D hne (hD.iff_mem hi)
      simpa only [cutCost,initial_single_count,initial_scan_count,hS,filter_classical,inter_classical] using hh

theorem geom_origin {K : Type} [CommSemiring K] (W : ℕ × ℕ → K) (r s : ℕ) :
    geomL W r s 0 0 =
      ∑ m ∈ initialLayouts (n := size r s) (2*r+1), weight W m := by
  have h : 2*0 < size r s := by unfold size; omega
  rw [geomL,dite_eq_left h]
  simp only [Nat.mul_zero,Nat.sub_zero]
  unfold stateSum partitionSum
  change ∑ m ∈ stateLayouts 0 (size r s) (stopSite r s) ⟨0,h⟩, weight W m = _
  rw [initial_state rfl]
  rfl


end PEqualNP.Outside.L_lib_1994

namespace PEqualNP.Outside.L_lib_1994

theorem filter_univ_congr {α : Type*} (f g : Fintype α) {p q : α → Prop}
    (d : DecidablePred p) (e : DecidablePred q) (h : ∀ a, p a ↔ q a) :
    @Finset.filter α p d (@Finset.univ α f) =
      @Finset.filter α q e (@Finset.univ α g) := by
  have he : f = g := Subsingleton.elim _ _
  subst g
  ext a
  rw [@Finset.mem_filter α p d, @Finset.mem_filter α q e, h a]

end PEqualNP.Outside.L_lib_1994

open PEqualNP.Outside.L_lib_1994

theorem PEqualNP.Outside.L_lib_1994 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (r s : Nat) (K : Type) [CommSemiring K] (W : Nat × Nat → K),
  let n := 2*(r+s+1)
  let b := 2*r+1
  let sites := (Finset.univ : Finset (Fin n))
  let singles := sites.filter (fun x => x.val = 0 ∨ x.val = b)
  let starts := sites.filter (fun x =>
    (0 < x.val ∧ x.val < b ∧ x.val % 2 = 1) ∨ (b < x.val ∧ x.val % 2 = 0))
  let layouts := (Finset.univ : Finset (Fin n → Fin n)).filter (fun mate =>
    (∀ x, mate (mate x) = x ∧ mate x ≠ x) ∧
    (∀ i j k l, i < j → j < k → k < l → mate i = k → mate j ≠ l) ∧
    ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
      2 ≤ (D ∩ singles).card + (starts.filter (fun x => ∃ y : Fin n,
        y.val = x.val+1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card)
  let edge := fun x y : Nat => (min x y, max x y)
  let Z : K :=
    ∑ mate ∈ layouts, ∏ x ∈ sites.filter (fun x => x < mate x), W (edge x.val (mate x).val)
  let value := fun (L R : Nat → Nat → K) (i j x : Nat) =>
    if i = r ∧ j = s then W (edge x b) else
      (if i < r then W (edge x (2*i+1)) * L (i+1) j else 0) +
      (if j < s then W (edge x (n-2*j-1)) * R i (j+1) else 0)
  let spec := fun L R : Nat → Nat → K => ∀ i j, i ≤ r → j ≤ s →
    ((0 < i ∨ j = 0) → L i j = value L R i j (2*i)) ∧
    (0 < j → R i j = value L R i j (n-2*j))
  (∃ L R, spec L R) ∧ (∀ L R, spec L R → L 0 0 = Z) := by
  dsimp only
  intro r s K _ W
  constructor
  · exact ⟨geomL W r s,geomR W r s,geom_spec W r s⟩
  · intro L R h
    have hspec : spec r s W L R := h
    calc
      L 0 0 = leftTable r s W 0 0 := left_zero_unique hspec
      _ = geomL W r s 0 0 := (left_zero_unique (geom_spec W r s)).symm
      _ = ∑ m ∈ initialLayouts (n := size r s) (2*r+1), weight W m := geom_origin W r s
      _ = _ := by
        simp only [initialLayouts, size, initialStarts, weight, representatives, edge]
        refine Finset.sum_congr (filter_univ_congr _ _ _ _ ?_) ?_
        · intro m
          constructor <;> rintro ⟨hinv, hplan, hcut⟩
          all_goals
            refine ⟨hinv,hplan,?_⟩
            intro D hD hclosed
            convert hcut D hD hclosed using 1 <;> congr!
        · intro m _
          refine Finset.prod_congr (filter_univ_congr _ _ _ _ (fun _ => Iff.rfl)) ?_
          intro x _
          rfl
