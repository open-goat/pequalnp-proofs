import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123989__k11
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def st (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun m _ => f m) (Nat.succ n)

def xw (J MJ M r : ℕ) : ℕ :=
  Nat.land r (Nat.xor M (Nat.lor (Nat.land (Nat.shiftRight r J) MJ) (Nat.shiftLeft (Nat.land r MJ) J)))
def pk (J J2 MJ M r : ℕ) : ℕ := Nat.lor (Nat.shiftLeft r J2) (xw J MJ M r)
def cov (MJ A : ℕ) : Bool := Nat.beq (Nat.land A MJ) MJ
def okA (J MJ d A : ℕ) : Bool := cond (Nat.beq d 0) (cov MJ A) (cov MJ (Nat.lor A (Nat.shiftRight A J)))

def mkS : List ℕ → (ℕ → List (ℕ × ℕ) → Bool) → Bool
  | [], c => c 0 []
  | v :: t, c => mkS t (fun tot l => st (Nat.lor tot v) fun tot' => c tot' ((v, tot) :: l))

def fresh (z : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (v, _) :: t => cond (Nat.beq z v) false (fresh z t)

def firsts : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (v, _) :: t => v :: firsts t

def rapp : List ℕ → List ℕ → List ℕ
  | [], r => r
  | a :: t, r => rapp t (a :: r)

def orS : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.lor (orS t) v

def ori (J MJ : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], acc => cov MJ acc
  | (v, s) :: t, acc =>
    st (Nat.lor s (Nat.shiftRight s J)) fun hh =>
    st (Nat.lor acc v) fun a1 => st (Nat.lor acc (Nat.shiftRight v J)) fun a2 =>
      (cov MJ (Nat.lor a1 hh) && ori J MJ t a1) || (cov MJ (Nat.lor a2 hh) && ori J MJ t a2)

def tryZ (J J2 MJ M : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ)) (a b raw Ao : ℕ)
    (oth : List ℕ) : Bool :=
  st (Nat.shiftRight raw J2) fun zr =>
    (Nat.beq a pp || (Nat.beq b pp || Nat.ble pr zr)) &&
    st (pk J J2 MJ M zr) fun z => fresh z all && st (Nat.lor Ao z) fun A0 =>
      cond (Nat.beq d 0) (cov MJ A0 && rc 0 zr z (z :: oth))
        (st (Nat.lor A0 a) fun Aa => st (Nat.lor A0 b) fun Ab =>
          ((okA J MJ d A0 && rc d zr z (z :: oth)) ||
           ((okA J MJ (Nat.sub d 1) Aa && rc (Nat.sub d 1) zr z (z :: a :: oth)) ||
           ((okA J MJ (Nat.sub d 1) Ab && rc (Nat.sub d 1) zr z (z :: b :: oth)) ||
            (Nat.ble 2 d && (okA J MJ (Nat.sub d 2) (Nat.lor Aa b) && rc (Nat.sub d 2) zr z (z :: a :: b :: oth)))))))

def tryN (J J2 MJ M MQ : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ)) (a Ao : ℕ)
    (oth : List ℕ) : Bool :=
  cond (Nat.beq d 0) false
    (st (Nat.xor MQ (Nat.shiftRight a J2)) fun zr =>
      (Nat.beq a pp || Nat.ble pr zr) &&
      st (pk J J2 MJ M zr) fun z => fresh z all && st (Nat.lor Ao z) fun A0 =>
        ((okA J MJ (Nat.sub d 1) A0 && rc (Nat.sub d 1) zr z (z :: oth)) ||
         (Nat.ble 2 d && (okA J MJ (Nat.sub d 2) (Nat.lor A0 a) && rc (Nat.sub d 2) zr z (z :: a :: oth)))))

def loopB (J J2 MJ M : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ)) (a : ℕ) :
    List (ℕ × ℕ) → List ℕ → ℕ → Bool
  | [], _, _ => false
  | (b, sb) :: r, acc, Ap =>
    (st (Nat.lor Ap sb) fun Ao =>
      tryZ J J2 MJ M rc d pr pp all a b (Nat.land a b) Ao (rapp acc (firsts r)) ||
      tryZ J J2 MJ M rc d pr pp all a b (Nat.lor a b) Ao (rapp acc (firsts r))) ||
    st (Nat.lor Ap b) fun Ap' => loopB J J2 MJ M rc d pr pp all a r (b :: acc) Ap'

def loopA (J J2 MJ M MQ : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ)) :
    List (ℕ × ℕ) → List ℕ → ℕ → Bool
  | [], _, _ => false
  | (a, sa) :: r, pre, Ap =>
    loopB J J2 MJ M rc d pr pp all a r pre Ap ||
    ((st (Nat.lor Ap sa) fun Ao => tryN J J2 MJ M MQ rc d pr pp all a Ao (rapp pre (firsts r))) ||
    st (Nat.lor Ap a) fun Ap' => loopA J J2 MJ M MQ rc d pr pp all r (a :: pre) Ap')

def isG (G : ℕ) : List (ℕ × ℕ) → Bool
  | [(v, _)] => Nat.beq v G
  | _ => false

def srch (J J2 MJ M MQ G : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, vs => mkS vs fun _ zs => isG G zs
  | f + 1, d, pr, pp, vs => st d fun d => mkS vs fun _ zs => isG G zs ||
      (cond (Nat.beq d 1) (ori J MJ zs 0) true &&
        loopA J J2 MJ M MQ (srch J J2 MJ M MQ G f) d pr pp zs zs [] 0)

def enter (J J2 MJ M MQ G K n : ℕ) (vs : List ℕ) : Bool :=
  Nat.ble n (Nat.succ K) && st (Nat.sub (Nat.succ K) n) fun d =>
    okA J MJ d (orS vs) && srch J J2 MJ M MQ G K d 0 0 vs

def tops (J J2 MJ M MQ G K : ℕ) : List ℕ → List ℕ → ℕ → Bool
  | [], c, n => enter J J2 MJ M MQ G K n c
  | a :: t, c, n => tops J J2 MJ M MQ G K t c n || st a fun a' => tops J J2 MJ M MQ G K t (a' :: c) (Nat.succ n)

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl

theorem tops_cons {J J2 MJ M MQ G K a : ℕ} {t c : List ℕ} {n : ℕ}
    (h0 : tops J J2 MJ M MQ G K t c n = false) (h1 : tops J J2 MJ M MQ G K t (a :: c) (Nat.succ n) = false) :
    tops J J2 MJ M MQ G K (a :: t) c n = false := by
  simp only [tops, st_eq]
  rw [h0, h1]; rfl

theorem tb_land (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem tb_lor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem tb_xor (a b i : ℕ) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem tb_shr (a s i : ℕ) : (Nat.shiftRight a s).testBit i = a.testBit (s + i) := Nat.testBit_shiftRight a
theorem tb_shl (a s i : ℕ) : (Nat.shiftLeft a s).testBit i = (decide (s ≤ i) && a.testBit (i - s)) :=
  Nat.testBit_shiftLeft a
theorem tb_mask (n i : ℕ) : (Nat.sub (Nat.shiftLeft 1 n) 1).testBit i = decide (i < n) := by
  have e : Nat.shiftLeft 1 n = 2 ^ n := Nat.one_shiftLeft n
  rw [e]
  exact Nat.testBit_two_pow_sub_one n i

structure Par (J J2 MJ M MQ Q : ℕ) : Prop where
  hJ2 : J2 = J + J
  hQ : J2 ≤ Q
  hMJ : ∀ i, MJ.testBit i = decide (i < J)
  hM : ∀ i, M.testBit i = decide (i < J2)
  hMQ : ∀ i, MQ.testBit i = decide (i < Q)

theorem xw_bit {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) (r i : ℕ) : (xw J MJ M r).testBit i =
    (r.testBit i && ((decide (i < J) && !r.testBit (J + i)) || (decide (J ≤ i) && (decide (i < J2) && !r.testBit (i - J))))) := by
  simp only [xw, tb_land, tb_xor, tb_lor, tb_shr, tb_shl, h.hMJ, h.hM, h.hJ2]
  generalize r.testBit i = x
  generalize r.testBit (J + i) = y
  generalize r.testBit (i - J) = w
  by_cases h1 : i < J
  · have h2 : ¬ J ≤ i := by omega
    have h3 : i < J + J := by omega
    simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3]
    cases x <;> cases y <;> cases w <;> rfl
  · by_cases h2 : i < J + J
    · have h3 : J ≤ i := by omega
      have h4 : i - J < J := by omega
      simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4]
      cases x <;> cases y <;> cases w <;> rfl
    · have h3 : J ≤ i := by omega
      have h4 : ¬ i - J < J := by omega
      simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_true h3, decide_eq_false h4]
      cases x <;> cases y <;> cases w <;> rfl

theorem pk_hi {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) (r i : ℕ) :
    (pk J J2 MJ M r).testBit (J2 + i) = r.testBit i := by
  have e := h.hJ2
  have h1 : ¬ J2 + i < J := by omega
  have h2 : ¬ J2 + i < J2 := by omega
  have h3 : J2 ≤ J2 + i := by omega
  have h4 : J2 + i - J2 = i := by omega
  simp only [pk, tb_lor, tb_shl, xw_bit h, decide_eq_false h1, decide_eq_false h2, decide_eq_true h3, h4]
  cases r.testBit i <;> cases r.testBit (J2 + i) <;> cases decide (J ≤ J2 + i) <;> rfl

theorem pk_lo {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) (r c : ℕ) (hc : c < J) :
    (pk J J2 MJ M r).testBit c = (r.testBit c && !r.testBit (J + c)) := by
  have e := h.hJ2
  have h1 : ¬ J2 ≤ c := by omega
  have h2 : ¬ J ≤ c := by omega
  simp only [pk, tb_lor, tb_shl, xw_bit h, decide_eq_false h1, decide_eq_true hc, decide_eq_false h2]
  cases r.testBit c <;> cases r.testBit (J + c) <;> rfl

theorem pk_mid {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) (r c : ℕ) (hc : c < J) :
    (pk J J2 MJ M r).testBit (J + c) = (r.testBit (J + c) && !r.testBit c) := by
  have e := h.hJ2
  have h1 : ¬ J2 ≤ J + c := by omega
  have h2 : ¬ J + c < J := by omega
  have h3 : J ≤ J + c := by omega
  have h4 : J + c < J2 := by omega
  have h5 : J + c - J = c := by omega
  simp only [pk, tb_lor, tb_shl, xw_bit h, decide_eq_false h1, decide_eq_false h2, decide_eq_true h3, decide_eq_true h4, h5]
  cases r.testBit c <;> cases r.testBit (J + c) <;> rfl

theorem pk_shr {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) (r : ℕ) : Nat.shiftRight (pk J J2 MJ M r) J2 = r :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_shr, pk_hi h]

theorem pk_inj {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) {a b : ℕ} (e : pk J J2 MJ M a = pk J J2 MJ M b) :
    a = b := by
  rw [← pk_shr h a, ← pk_shr h b, e]

theorem pk_land {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) (a b : ℕ) :
    Nat.shiftRight (Nat.land (pk J J2 MJ M a) (pk J J2 MJ M b)) J2 = Nat.land a b :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_shr, tb_land, pk_hi h, pk_hi h, tb_land]

theorem pk_lor {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) (a b : ℕ) :
    Nat.shiftRight (Nat.lor (pk J J2 MJ M a) (pk J J2 MJ M b)) J2 = Nat.lor a b :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_shr, tb_lor, pk_hi h, pk_hi h, tb_lor]

theorem pk_zero {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) : pk J J2 MJ M 0 = 0 :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [pk, tb_lor, tb_shl, xw_bit h, Nat.zero_testBit, Bool.false_and, Bool.and_false, Bool.or_false]

def Der (MQ : ℕ) (av : Finset ℕ) (z : ℕ) : Prop :=
  ∃ a ∈ av, ∃ b ∈ av, z = Nat.land a b ∨ z = Nat.lor a b ∨ z = Nat.xor MQ a

def Steps (MQ : ℕ) : Finset ℕ → List ℕ → Prop
  | _, [] => True
  | av, z :: zs => Der MQ av z ∧ Steps MQ (insert z av) zs

def Live (MQ G : ℕ) : Finset ℕ → Finset ℕ → List ℕ → Prop
  | _, s, [] => s = {G}
  | av, s, z :: zs => s ⊆ av ∧ z ∉ s ∧
      ((∃ a b, ∃ rest : Finset ℕ, s = insert a (insert b rest) ∧ (z = Nat.land a b ∨ z = Nat.lor a b) ∧
          Live MQ G (insert z av) (insert z rest) zs) ∨
       (∃ a, ∃ rest : Finset ℕ, s = insert a rest ∧ z = Nat.xor MQ a ∧ Live MQ G (insert z av) (insert z rest) zs))

def OrdP (MQ : ℕ) : Finset ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | av, prev, z :: zs => (Der MQ av z → prev ≤ z) ∧ OrdP MQ (insert prev av) z zs

def wt : List ℕ → ℕ
  | [] => 0
  | z :: zs => z * (zs.length + 1) + wt zs

theorem Der.mono {MQ : ℕ} {av av' : Finset ℕ} {z : ℕ} (hs : av ⊆ av') (d : Der MQ av z) : Der MQ av' z := by
  obtain ⟨a, ha, b, hb, e⟩ := d
  exact ⟨a, hs ha, b, hs hb, e⟩

theorem steps_mono {MQ : ℕ} : ∀ (zs : List ℕ) {av av' : Finset ℕ}, av ⊆ av' → Steps MQ av zs → Steps MQ av' zs
  | [], _, _, _, _ => trivial
  | z :: zs, _, _, hs, hst => ⟨hst.1.mono hs, steps_mono zs (Finset.insert_subset_insert z hs) hst.2⟩

theorem steps_append {MQ : ℕ} : ∀ (p q : List ℕ) (av : Finset ℕ),
    Steps MQ av (p ++ q) ↔ Steps MQ av p ∧ Steps MQ (av ∪ p.toFinset) q
  | [], q, av => by simp [Steps]
  | z :: p, q, av => by
    have e : av ∪ (z :: p).toFinset = insert z av ∪ p.toFinset := by
      ext x; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
    simp only [List.cons_append, Steps, steps_append p q (insert z av), e, and_assoc]

theorem live_steps {MQ G : ℕ} : ∀ (zs : List ℕ) (av' s av : Finset ℕ), Live MQ G av' s zs → s ⊆ av →
    Steps MQ av zs ∧ G ∈ av ∪ zs.toFinset
  | [], _, s, av, hl, hs => by
    change s = {G} at hl
    subst hl
    exact ⟨trivial, Finset.mem_union_left _ (hs (Finset.mem_singleton_self G))⟩
  | z :: zs, av', s, av, hl, hs => by
    obtain ⟨_, _, hl | hl⟩ := hl
    · obtain ⟨a, b, rest, rfl, hz, tail⟩ := hl
      have ha : a ∈ av := hs (Finset.mem_insert_self _ _)
      have hb : b ∈ av := hs (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hr : insert z rest ⊆ insert z av :=
        Finset.insert_subset_insert z (fun x hx => hs (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
      obtain ⟨h1, h2⟩ := live_steps zs _ _ _ tail hr
      refine ⟨⟨⟨a, ha, b, hb, ?_⟩, h1⟩, ?_⟩
      · rcases hz with hz | hz
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
      · simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at h2 ⊢; tauto
    · obtain ⟨a, rest, rfl, hz, tail⟩ := hl
      have ha : a ∈ av := hs (Finset.mem_insert_self _ _)
      have hr : insert z rest ⊆ insert z av :=
        Finset.insert_subset_insert z (fun x hx => hs (Finset.mem_insert_of_mem hx))
      obtain ⟨h1, h2⟩ := live_steps zs _ _ _ tail hr
      refine ⟨⟨⟨a, ha, a, ha, Or.inr (Or.inr hz)⟩, h1⟩, ?_⟩
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at h2 ⊢; tauto

theorem compress {MQ G : ℕ} (av0 : Finset ℕ) (zs : List ℕ) (hsteps : Steps MQ av0 zs) (hG : G ∈ av0 ∪ zs.toFinset)
    (hmin : ∀ zs' : List ℕ, Steps MQ av0 zs' → G ∈ av0 ∪ zs'.toFinset → zs.length ≤ zs'.length) :
    ∀ (q p : List ℕ), zs = p ++ q → ∃ s, s ⊆ av0 ∪ p.toFinset ∧ Live MQ G (av0 ∪ p.toFinset) s q
  | [], p, e => by
    refine ⟨{G}, ?_, rfl⟩
    rw [List.append_nil] at e
    subst e
    exact Finset.singleton_subset_iff.mpr hG
  | z :: q, p, e => by
    have e' : zs = (p ++ [z]) ++ q := by rw [e]; simp
    obtain ⟨t, ht, hlive⟩ := compress av0 zs hsteps hG hmin q (p ++ [z]) e'
    have hA : av0 ∪ (p ++ [z]).toFinset = insert z (av0 ∪ p.toFinset) := by
      ext x; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, insert_empty_eq]; tauto
    rw [hA] at ht hlive
    have hst := hsteps
    rw [e, steps_append] at hst
    obtain ⟨hp, hd, hq⟩ := hst
    have short : Steps MQ (av0 ∪ p.toFinset) q → G ∈ (av0 ∪ p.toFinset) ∪ q.toFinset → False := by
      intro hq' hg'
      have h1 : Steps MQ av0 (p ++ q) := (steps_append p q av0).mpr ⟨hp, hq'⟩
      have h2 : G ∈ av0 ∪ (p ++ q).toFinset := by
        simp only [List.toFinset_append, Finset.mem_union] at hg' ⊢; tauto
      have h3 := hmin (p ++ q) h1 h2
      rw [e] at h3
      simp only [List.length_append, List.length_cons] at h3
      omega
    have hzA : z ∉ av0 ∪ p.toFinset := by
      intro hz
      rw [Finset.insert_eq_of_mem hz] at hq
      refine short hq ?_
      rw [e] at hG
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hG hz ⊢
      rcases hG with hG | hG | hG | hG
      · exact Or.inl (Or.inl hG)
      · exact Or.inl (Or.inr hG)
      · subst hG; exact Or.inl hz
      · exact Or.inr hG
    by_cases hzt : z ∈ t
    · have hrest : t.erase z ⊆ av0 ∪ p.toFinset := by
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (ht hx'.2)).resolve_left hx'.1
      have hins : insert z (t.erase z) = t := Finset.insert_erase hzt
      obtain ⟨a, ha, b, hb, hz | hz | hz⟩ := hd
      · refine ⟨insert a (insert b (t.erase z)), Finset.insert_subset ha (Finset.insert_subset hb hrest), ?_⟩
        refine ⟨Finset.insert_subset ha (Finset.insert_subset hb hrest),
          fun hm => hzA (Finset.insert_subset ha (Finset.insert_subset hb hrest) hm),
          Or.inl ⟨a, b, t.erase z, rfl, Or.inl hz, ?_⟩⟩
        rw [hins]; exact hlive
      · refine ⟨insert a (insert b (t.erase z)), Finset.insert_subset ha (Finset.insert_subset hb hrest), ?_⟩
        refine ⟨Finset.insert_subset ha (Finset.insert_subset hb hrest),
          fun hm => hzA (Finset.insert_subset ha (Finset.insert_subset hb hrest) hm),
          Or.inl ⟨a, b, t.erase z, rfl, Or.inr hz, ?_⟩⟩
        rw [hins]; exact hlive
      · refine ⟨insert a (t.erase z), Finset.insert_subset ha hrest, ?_⟩
        refine ⟨Finset.insert_subset ha hrest, fun hm => hzA (Finset.insert_subset ha hrest hm),
          Or.inr ⟨a, t.erase z, rfl, hz, ?_⟩⟩
        rw [hins]; exact hlive
    · exfalso
      have hsub : t ⊆ av0 ∪ p.toFinset := fun x hx =>
        (Finset.mem_insert.mp (ht hx)).resolve_left (fun e => hzt (e ▸ hx))
      obtain ⟨h1, h2⟩ := live_steps q _ t _ hlive hsub
      exact short h1 h2

theorem wt_append : ∀ (p l : List ℕ), wt (p ++ l) = wt p + p.sum * l.length + wt l
  | [], l => by simp [wt]
  | z :: p, l => by
    simp only [List.cons_append, wt, wt_append p l, List.length_append, List.sum_cons]
    ring

theorem steps_swap {MQ : ℕ} (p q : List ℕ) (z z' : ℕ) (av : Finset ℕ) (hst : Steps MQ av (p ++ z :: z' :: q))
    (hd : Der MQ (av ∪ p.toFinset) z') : Steps MQ av (p ++ z' :: z :: q) := by
  rw [steps_append] at hst ⊢
  obtain ⟨hp, hz, _, hq⟩ := hst
  refine ⟨hp, hd, hz.mono (Finset.subset_insert _ _), ?_⟩
  rw [Finset.insert_comm]; exact hq

theorem exists_min {MQ G : ℕ} (av0 : Finset ℕ) (zs0 : List ℕ) (h0 : Steps MQ av0 zs0)
    (hG0 : G ∈ av0 ∪ zs0.toFinset) :
    ∃ zs : List ℕ, zs.length ≤ zs0.length ∧ Steps MQ av0 zs ∧ G ∈ av0 ∪ zs.toFinset ∧
      (∀ zs' : List ℕ, Steps MQ av0 zs' → G ∈ av0 ∪ zs'.toFinset → zs.length ≤ zs'.length) ∧
      (∀ (p q : List ℕ) (z z' : ℕ), zs = p ++ z :: z' :: q → Der MQ (av0 ∪ p.toFinset) z' → z ≤ z') := by
  have wf := (wellFounded_lt : WellFounded (fun a b : ℕ => a < b))
  have hne : {m : ℕ | ∃ zs : List ℕ, zs.length = m ∧ Steps MQ av0 zs ∧ G ∈ av0 ∪ zs.toFinset}.Nonempty :=
    ⟨zs0.length, zs0, rfl, h0, hG0⟩
  obtain ⟨m0, ⟨zs1, hl1, hs1, hg1⟩, hm0⟩ := wf.has_min _ hne
  have hne2 : {w : ℕ | ∃ zs : List ℕ, zs.length = m0 ∧ Steps MQ av0 zs ∧ G ∈ av0 ∪ zs.toFinset ∧ wt zs = w}.Nonempty :=
    ⟨wt zs1, zs1, hl1, hs1, hg1, rfl⟩
  obtain ⟨w0, ⟨zs, hl, hs, hg, hw⟩, hw0⟩ := wf.has_min _ hne2
  refine ⟨zs, ?_, hs, hg, ?_, ?_⟩
  · rw [hl]
    exact Nat.le_of_not_lt (hm0 zs0.length ⟨zs0, rfl, h0, hG0⟩)
  · intro zs' h1 h2
    rw [hl]
    exact Nat.le_of_not_lt (hm0 zs'.length ⟨zs', rfl, h1, h2⟩)
  · intro p q z z' e hd
    by_contra hlt
    have hlt' : z' < z := Nat.lt_of_not_le hlt
    apply hw0 (wt (p ++ z' :: z :: q))
    · refine ⟨p ++ z' :: z :: q, ?_, steps_swap p q z z' av0 (e ▸ hs) hd, ?_, rfl⟩
      · rw [← hl, e]; simp
      · rw [e] at hg
        simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hg ⊢
        tauto
    · rw [← hw, e, wt_append, wt_append]
      simp only [wt, List.length_cons]
      nlinarith [hlt']

theorem ordP_of {MQ : ℕ} (av0 : Finset ℕ) (zs : List ℕ)
    (hord : ∀ (p q : List ℕ) (z z' : ℕ), zs = p ++ z :: z' :: q → Der MQ (av0 ∪ p.toFinset) z' → z ≤ z') :
    ∀ (q p : List ℕ) (prev : ℕ), zs = p ++ prev :: q → OrdP MQ (av0 ∪ p.toFinset) prev q
  | [], _, _, _ => trivial
  | z :: q, p, prev, e => by
    refine ⟨fun hd => hord p q prev z e hd, ?_⟩
    have e' : zs = (p ++ [prev]) ++ z :: q := by rw [e]; simp
    have hA : av0 ∪ (p ++ [prev]).toFinset = insert prev (av0 ∪ p.toFinset) := by
      ext x; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, insert_empty_eq]; tauto
    rw [← hA]
    exact ordP_of av0 zs hord q (p ++ [prev]) z e'

theorem ordP_start {MQ : ℕ} (av0 : Finset ℕ) (h0 : (0 : ℕ) ∈ av0) (zs : List ℕ)
    (hord : ∀ (p q : List ℕ) (z z' : ℕ), zs = p ++ z :: z' :: q → Der MQ (av0 ∪ p.toFinset) z' → z ≤ z') :
    OrdP MQ av0 0 zs := by
  cases zs with
  | nil => trivial
  | cons z q =>
    refine ⟨fun _ => Nat.zero_le _, ?_⟩
    rw [Finset.insert_eq_of_mem h0]
    have := ordP_of av0 (z :: q) hord q [] z rfl
    simpa using this

def Sp (J w c : ℕ) : Prop := w.testBit c = true ∧ w.testBit (J + c) = false
def Sn (J w c : ℕ) : Prop := w.testBit c = false ∧ w.testBit (J + c) = true
def Sub (m w : ℕ) : Prop := ∀ i, w.testBit i = true → m.testBit i = true

theorem sp_land {J a b c : ℕ} (hz : Sp J (Nat.land a b) c) : Sp J a c ∨ Sp J b c := by
  unfold Sp at *
  simp only [tb_land] at hz
  revert hz
  cases a.testBit c <;> cases a.testBit (J + c) <;> cases b.testBit c <;> cases b.testBit (J + c) <;> decide

theorem sp_lor {J a b c : ℕ} (hz : Sp J (Nat.lor a b) c) : Sp J a c ∨ Sp J b c := by
  unfold Sp at *
  simp only [tb_lor] at hz
  revert hz
  cases a.testBit c <;> cases a.testBit (J + c) <;> cases b.testBit c <;> cases b.testBit (J + c) <;> decide

theorem sn_land {J a b c : ℕ} (hz : Sn J (Nat.land a b) c) : Sn J a c ∨ Sn J b c := by
  unfold Sn at *
  simp only [tb_land] at hz
  revert hz
  cases a.testBit c <;> cases a.testBit (J + c) <;> cases b.testBit c <;> cases b.testBit (J + c) <;> decide

theorem sn_lor {J a b c : ℕ} (hz : Sn J (Nat.lor a b) c) : Sn J a c ∨ Sn J b c := by
  unfold Sn at *
  simp only [tb_lor] at hz
  revert hz
  cases a.testBit c <;> cases a.testBit (J + c) <;> cases b.testBit c <;> cases b.testBit (J + c) <;> decide

theorem sp_xor {J MQ a c : ℕ} (hq : MQ.testBit c = true ∧ MQ.testBit (J + c) = true) (hz : Sp J (Nat.xor MQ a) c) :
    Sn J a c := by
  unfold Sp at hz
  unfold Sn
  simp only [tb_xor, hq.1, hq.2] at hz
  revert hz
  cases a.testBit c <;> cases a.testBit (J + c) <;> decide

theorem sn_xor {J MQ a c : ℕ} (hq : MQ.testBit c = true ∧ MQ.testBit (J + c) = true) (hz : Sn J (Nat.xor MQ a) c) :
    Sp J a c := by
  unfold Sn at hz
  unfold Sp
  simp only [tb_xor, hq.1, hq.2] at hz
  revert hz
  cases a.testBit c <;> cases a.testBit (J + c) <;> decide

theorem sub_land {m a b : ℕ} (ha : Sub m a) : Sub m (Nat.land a b) := by
  intro i hi
  rw [tb_land, Bool.and_eq_true] at hi
  exact ha i hi.1

theorem sub_lor {m a b : ℕ} (ha : Sub m a) (hb : Sub m b) : Sub m (Nat.lor a b) := by
  intro i hi
  rw [tb_lor, Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

theorem sub_xor {m a : ℕ} (ha : Sub m a) : Sub m (Nat.xor m a) := by
  intro i hi
  rw [tb_xor] at hi
  have := ha i
  revert hi this
  cases m.testBit i <;> cases a.testBit i <;> decide

theorem land_full {m b : ℕ} (hb : Sub m b) : Nat.land m b = b :=
  Nat.eq_of_testBit_eq fun i => by
    have := hb i
    rw [tb_land]
    revert this
    cases m.testBit i <;> cases b.testBit i <;> decide

theorem land_full' {m a : ℕ} (ha : Sub m a) : Nat.land a m = a :=
  Nat.eq_of_testBit_eq fun i => by
    have := ha i
    rw [tb_land]
    revert this
    cases m.testBit i <;> cases a.testBit i <;> decide

theorem lor_full {m b : ℕ} (hb : Sub m b) : Nat.lor m b = m :=
  Nat.eq_of_testBit_eq fun i => by
    have := hb i
    rw [tb_lor]
    revert this
    cases m.testBit i <;> cases b.testBit i <;> decide

theorem lor_full' {m a : ℕ} (ha : Sub m a) : Nat.lor a m = m :=
  Nat.eq_of_testBit_eq fun i => by
    have := ha i
    rw [tb_lor]
    revert this
    cases m.testBit i <;> cases a.testBit i <;> decide

theorem land_zero (b : ℕ) : Nat.land 0 b = 0 := Nat.zero_and b
theorem land_zero' (a : ℕ) : Nat.land a 0 = 0 := Nat.and_zero a
theorem lor_zero (b : ℕ) : Nat.lor 0 b = b := Nat.zero_or b
theorem lor_zero' (a : ℕ) : Nat.lor a 0 = a := Nat.or_zero a
theorem xor_zero' (m : ℕ) : Nat.xor m 0 = m := Nat.xor_zero m
theorem xor_self' (m : ℕ) : Nat.xor m m = 0 := Nat.xor_self m
theorem land_self' (a : ℕ) : Nat.land a a = a :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_land, Bool.and_self]
theorem lor_self' (a : ℕ) : Nat.lor a a = a :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Bool.or_self]
theorem land_comm' (a b : ℕ) : Nat.land a b = Nat.land b a :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_land, tb_land, Bool.and_comm]
theorem lor_comm' (a b : ℕ) : Nat.lor a b = Nat.lor b a :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_lor, tb_lor, Bool.or_comm]

theorem live_card {MQ G : ℕ} : ∀ (zs : List ℕ) (av s : Finset ℕ), Live MQ G av s zs → s.card ≤ zs.length + 1
  | [], _, s, hl => by
    change s = {G} at hl
    subst hl
    simp
  | z :: zs, av, s, hl => by
    obtain ⟨_, hzs, hl | hl⟩ := hl
    · obtain ⟨a, b, rest, rfl, _, tail⟩ := hl
      have hzr : z ∉ rest := fun hm => hzs (by simp [hm])
      have ih := live_card zs _ _ tail
      rw [Finset.card_insert_of_notMem hzr] at ih
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      simp only [List.length_cons]
      omega
    · obtain ⟨a, rest, rfl, _, tail⟩ := hl
      have hzr : z ∉ rest := fun hm => hzs (by simp [hm])
      have ih := live_card zs _ _ tail
      rw [Finset.card_insert_of_notMem hzr] at ih
      have h1 := Finset.card_insert_le a rest
      simp only [List.length_cons]
      omega

theorem live_nc {MQ G : ℕ} (hG0 : G ≠ 0) (hGQ : G ≠ MQ) : ∀ (zs : List ℕ) (av s : Finset ℕ), Live MQ G av s zs →
    (∀ w ∈ s, Sub MQ w) → 0 ∉ s ∧ MQ ∉ s
  | [], _, s, hl, _ => by
    change s = {G} at hl
    subst hl
    simp only [Finset.mem_singleton]
    exact ⟨fun e => hG0 e.symm, fun e => hGQ e.symm⟩
  | z :: zs, av, s, hl, hsub => by
    obtain ⟨_, hzs, hl | hl⟩ := hl
    · obtain ⟨a, b, rest, rfl, hz, tail⟩ := hl
      have ha : Sub MQ a := hsub a (by simp)
      have hb : Sub MQ b := hsub b (by simp)
      have hzm : Sub MQ z := by
        rcases hz with hz | hz
        · rw [hz]; exact sub_land ha
        · rw [hz]; exact sub_lor ha hb
      have ih := live_nc hG0 hGQ zs _ _ tail (by
        intro w hw
        rcases Finset.mem_insert.mp hw with e | hw
        · rw [e]; exact hzm
        · exact hsub w (by simp [hw]))
      obtain ⟨i0, iq⟩ := ih
      simp only [Finset.mem_insert, not_or] at i0 iq hzs ⊢
      refine ⟨⟨?_, ?_, i0.2⟩, ⟨?_, ?_, iq.2⟩⟩
      · intro e
        rcases hz with hz | hz
        · exact i0.1 (by rw [hz, ← e, land_zero])
        · exact hzs.2.1 (by rw [hz, ← e, lor_zero])
      · intro e
        rcases hz with hz | hz
        · exact i0.1 (by rw [hz, ← e, land_zero'])
        · exact hzs.1 (by rw [hz, ← e, lor_zero'])
      · intro e
        rcases hz with hz | hz
        · exact hzs.2.1 (by rw [hz, ← e, land_full hb])
        · exact iq.1 (by rw [hz, ← e, lor_full hb])
      · intro e
        rcases hz with hz | hz
        · exact hzs.1 (by rw [hz, ← e, land_full' ha])
        · exact iq.1 (by rw [hz, ← e, lor_full' ha])
    · obtain ⟨a, rest, rfl, hz, tail⟩ := hl
      have ha : Sub MQ a := hsub a (by simp)
      have hzm : Sub MQ z := by rw [hz]; exact sub_xor ha
      have ih := live_nc hG0 hGQ zs _ _ tail (by
        intro w hw
        rcases Finset.mem_insert.mp hw with e | hw
        · rw [e]; exact hzm
        · exact hsub w (by simp [hw]))
      obtain ⟨i0, iq⟩ := ih
      simp only [Finset.mem_insert, not_or] at i0 iq hzs ⊢
      refine ⟨⟨?_, i0.2⟩, ⟨?_, iq.2⟩⟩
      · intro e
        exact iq.1 (by rw [hz, ← e, xor_zero'])
      · intro e
        exact i0.1 (by rw [hz, ← e, xor_self'])

theorem live_det {J MQ G : ℕ} (hG : ∀ c < J, Sp J G c)
    (hq : ∀ c < J, MQ.testBit c = true ∧ MQ.testBit (J + c) = true) :
    ∀ (zs : List ℕ) (av s : Finset ℕ), Live MQ G av s zs → ∀ c < J, ∃ w ∈ s, Sp J w c ∨ Sn J w c
  | [], _, s, hl, c, hc => by
    change s = {G} at hl
    subst hl
    exact ⟨G, Finset.mem_singleton_self G, Or.inl (hG c hc)⟩
  | z :: zs, av, s, hl, c, hc => by
    obtain ⟨_, hzs, hl | hl⟩ := hl
    · obtain ⟨a, b, rest, rfl, hz, tail⟩ := hl
      obtain ⟨w, hw, hsep⟩ := live_det hG hq zs _ _ tail c hc
      rcases Finset.mem_insert.mp hw with e | hw
      · rw [e] at hsep
        have : (Sp J a c ∨ Sn J a c) ∨ (Sp J b c ∨ Sn J b c) := by
          rcases hz with hz | hz <;> rw [hz] at hsep <;> rcases hsep with h | h
          · exact (sp_land h).imp Or.inl Or.inl
          · exact (sn_land h).imp Or.inr Or.inr
          · exact (sp_lor h).imp Or.inl Or.inl
          · exact (sn_lor h).imp Or.inr Or.inr
        rcases this with h | h
        · exact ⟨a, Finset.mem_insert_self _ _, h⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩
      · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw), hsep⟩
    · obtain ⟨a, rest, rfl, hz, tail⟩ := hl
      obtain ⟨w, hw, hsep⟩ := live_det hG hq zs _ _ tail c hc
      rcases Finset.mem_insert.mp hw with e | hw
      · rw [e, hz] at hsep
        rcases hsep with h | h
        · exact ⟨a, Finset.mem_insert_self _ _, Or.inr (sp_xor (hq c hc) h)⟩
        · exact ⟨a, Finset.mem_insert_self _ _, Or.inl (sn_xor (hq c hc) h)⟩
      · exact ⟨w, Finset.mem_insert_of_mem hw, hsep⟩

theorem live_tight {J MQ G : ℕ} (hG : ∀ c < J, Sp J G c) :
    ∀ (zs : List ℕ) (av s : Finset ℕ), Live MQ G av s zs → s.card = zs.length + 1 →
    ∀ c < J, ∃ w ∈ s, Sp J w c
  | [], _, s, hl, _, c, hc => by
    change s = {G} at hl
    subst hl
    exact ⟨G, Finset.mem_singleton_self G, hG c hc⟩
  | z :: zs, av, s, hl, hcard, c, hc => by
    obtain ⟨_, hzs, hl | hl⟩ := hl
    · obtain ⟨a, b, rest, rfl, hz, tail⟩ := hl
      have hzr : z ∉ rest := fun hm => hzs (by simp [hm])
      have hc1 := live_card zs _ _ tail
      have hci : (insert z rest).card = rest.card + 1 := Finset.card_insert_of_notMem hzr
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      simp only [List.length_cons] at hcard
      obtain ⟨w, hw, hsp⟩ := live_tight hG zs _ _ tail (by omega) c hc
      rcases Finset.mem_insert.mp hw with e | hw
      · rw [e] at hsp
        have : Sp J a c ∨ Sp J b c := by
          rcases hz with hz | hz <;> rw [hz] at hsp
          · exact sp_land hsp
          · exact sp_lor hsp
        rcases this with h | h
        · exact ⟨a, Finset.mem_insert_self _ _, h⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩
      · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw), hsp⟩
    · obtain ⟨a, rest, rfl, hz, tail⟩ := hl
      exfalso
      have hzr : z ∉ rest := fun hm => hzs (by simp [hm])
      have hc1 := live_card zs _ _ tail
      have hci : (insert z rest).card = rest.card + 1 := Finset.card_insert_of_notMem hzr
      have h1 := Finset.card_insert_le a rest
      simp only [List.length_cons] at hcard
      omega

theorem live_or {J MQ G : ℕ} (hG : ∀ c < J, Sp J G c)
    (hq : ∀ c < J, MQ.testBit c = true ∧ MQ.testBit (J + c) = true) :
    ∀ (zs : List ℕ) (av s : Finset ℕ), Live MQ G av s zs → s.card = zs.length →
    ∃ sg : ℕ → Bool, ∀ c < J, ∃ w ∈ s, (sg w = false ∧ Sp J w c) ∨ (sg w = true ∧ Sn J w c)
  | [], _, s, hl, hcard => by
    change s = {G} at hl
    subst hl
    simp at hcard
  | z :: zs, av, s, hl, hcard => by
    obtain ⟨_, hzs, hl | hl⟩ := hl
    · obtain ⟨a, b, rest, rfl, hz, tail⟩ := hl
      have hzr : z ∉ rest := fun hm => hzs (by simp [hm])
      have hc1 := live_card zs _ _ tail
      have hci : (insert z rest).card = rest.card + 1 := Finset.card_insert_of_notMem hzr
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      simp only [List.length_cons] at hcard
      by_cases ht : rest.card = zs.length
      · refine ⟨fun _ => false, fun c hc => ?_⟩
        obtain ⟨w, hw, hsp⟩ := live_tight hG zs _ _ tail (by omega) c hc
        rcases Finset.mem_insert.mp hw with e | hw
        · rw [e] at hsp
          have : Sp J a c ∨ Sp J b c := by
            rcases hz with hz | hz <;> rw [hz] at hsp
            · exact sp_land hsp
            · exact sp_lor hsp
          rcases this with h | h
          · exact ⟨a, Finset.mem_insert_self _ _, Or.inl ⟨rfl, h⟩⟩
          · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Or.inl ⟨rfl, h⟩⟩
        · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw), Or.inl ⟨rfl, hsp⟩⟩
      · have hbr : b ∉ rest := by
          intro hm
          rw [Finset.insert_eq_of_mem hm] at hcard
          have := Finset.card_insert_le a rest
          omega
        have hab : a ∉ insert b rest := by
          intro hm
          rw [Finset.insert_eq_of_mem hm] at hcard
          omega
        obtain ⟨sg, hsg⟩ := live_or hG hq zs _ _ tail (by omega)
        refine ⟨fun w => if w = a ∨ w = b then sg z else sg w, fun c hc => ?_⟩
        obtain ⟨w, hw, hsep⟩ := hsg c hc
        rcases Finset.mem_insert.mp hw with e | hw
        · rw [e] at hsep
          rcases hsep with ⟨hs, hsp⟩ | ⟨hs, hsn⟩
          · have : Sp J a c ∨ Sp J b c := by
              rcases hz with hz | hz <;> rw [hz] at hsp
              · exact sp_land hsp
              · exact sp_lor hsp
            rcases this with h | h
            · exact ⟨a, Finset.mem_insert_self _ _, Or.inl ⟨by simp [hs], h⟩⟩
            · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Or.inl ⟨by simp [hs], h⟩⟩
          · have : Sn J a c ∨ Sn J b c := by
              rcases hz with hz | hz <;> rw [hz] at hsn
              · exact sn_land hsn
              · exact sn_lor hsn
            rcases this with h | h
            · exact ⟨a, Finset.mem_insert_self _ _, Or.inr ⟨by simp [hs], h⟩⟩
            · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Or.inr ⟨by simp [hs], h⟩⟩
        · have hwa : w ≠ a := fun e => hab (e ▸ Finset.mem_insert_of_mem hw)
          have hwb : w ≠ b := fun e => hbr (e ▸ hw)
          refine ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw), ?_⟩
          simpa [hwa, hwb] using hsep
    · obtain ⟨a, rest, rfl, hz, tail⟩ := hl
      have hzr : z ∉ rest := fun hm => hzs (by simp [hm])
      have hc1 := live_card zs _ _ tail
      have hci : (insert z rest).card = rest.card + 1 := Finset.card_insert_of_notMem hzr
      have h1 := Finset.card_insert_le a rest
      simp only [List.length_cons] at hcard
      have har : a ∉ rest := by
        intro hm
        rw [Finset.insert_eq_of_mem hm] at hcard
        omega
      refine ⟨fun w => decide (w = a), fun c hc => ?_⟩
      obtain ⟨w, hw, hsp⟩ := live_tight hG zs _ _ tail (by omega) c hc
      rcases Finset.mem_insert.mp hw with e | hw
      · rw [e, hz] at hsp
        exact ⟨a, Finset.mem_insert_self _ _, Or.inr ⟨by simp, sp_xor (hq c hc) hsp⟩⟩
      · have hwa : w ≠ a := fun e => har (e ▸ hw)
        exact ⟨w, Finset.mem_insert_of_mem hw, Or.inl ⟨by simp [hwa], hsp⟩⟩

theorem nbeq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun e => by subst e; exact Nat.beq_refl a⟩

theorem nbeq_false {a b : ℕ} (hne : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd ((nbeq_iff a b).mp hb) hne

theorem nble_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem cond_pos {d : ℕ} (hd : d ≠ 0) (x y : Bool) : cond (Nat.beq d 0) x y = y := by
  rw [nbeq_false hd]; rfl

theorem cov_iff {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) (A : ℕ) :
    cov MJ A = true ↔ ∀ c < J, A.testBit c = true := by
  unfold cov
  rw [nbeq_iff]
  constructor
  · intro e c hc
    have e2 : (Nat.land A MJ).testBit c = MJ.testBit c := by rw [e]
    rw [tb_land, h.hMJ, decide_eq_true hc, Bool.and_true] at e2
    exact e2
  · intro hh
    apply Nat.eq_of_testBit_eq
    intro i
    rw [tb_land, h.hMJ]
    by_cases hi : i < J
    · rw [decide_eq_true hi, hh i hi]; rfl
    · rw [decide_eq_false hi]; exact Bool.and_false _

theorem okA_zero (J MJ A : ℕ) : okA J MJ 0 A = cov MJ A := rfl

theorem okA_pos {d : ℕ} (hd : d ≠ 0) (J MJ A : ℕ) : okA J MJ d A = cov MJ (Nat.lor A (Nat.shiftRight A J)) :=
  cond_pos hd _ _

def IsOr (A : ℕ) (L : List ℕ) : Prop := ∀ i, A.testBit i = true ↔ ∃ v ∈ L, v.testBit i = true

theorem isOr_nil : IsOr 0 [] := fun i => by simp

theorem isOr_cons {A : ℕ} {L : List ℕ} (v : ℕ) (hA : IsOr A L) : IsOr (Nat.lor A v) (v :: L) := by
  intro i
  rw [tb_lor, Bool.or_eq_true, hA i]
  constructor
  · rintro (⟨w, hw, e⟩ | e)
    · exact ⟨w, List.mem_cons.mpr (Or.inr hw), e⟩
    · exact ⟨v, List.mem_cons.mpr (Or.inl rfl), e⟩
  · rintro ⟨w, hw, e⟩
    rcases List.mem_cons.mp hw with e' | hw'
    · rw [e'] at e; exact Or.inr e
    · exact Or.inl ⟨w, hw', e⟩

theorem isOr_append {A B : ℕ} {L L' : List ℕ} (hA : IsOr A L) (hB : IsOr B L') : IsOr (Nat.lor A B) (L ++ L') := by
  intro i
  rw [tb_lor, Bool.or_eq_true, hA i, hB i]
  constructor
  · rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
    · exact ⟨w, List.mem_append.mpr (Or.inl hw), e⟩
    · exact ⟨w, List.mem_append.mpr (Or.inr hw), e⟩
  · rintro ⟨w, hw, e⟩
    rcases List.mem_append.mp hw with hw' | hw'
    · exact Or.inl ⟨w, hw', e⟩
    · exact Or.inr ⟨w, hw', e⟩

theorem IsOr.congr {A : ℕ} {L L' : List ℕ} (hA : IsOr A L) (hm : ∀ v, v ∈ L ↔ v ∈ L') : IsOr A L' := by
  intro i
  rw [hA i]
  constructor
  · rintro ⟨w, hw, e⟩; exact ⟨w, (hm w).mp hw, e⟩
  · rintro ⟨w, hw, e⟩; exact ⟨w, (hm w).mpr hw, e⟩

theorem isOr_ins1 {A z : ℕ} {L : List ℕ} (a : ℕ) (hA : IsOr A (z :: L)) : IsOr (Nat.lor A a) (z :: a :: L) :=
  (isOr_cons a hA).congr (fun v => by simp only [List.mem_cons]; tauto)

theorem isOr_ins2 {A z : ℕ} {L : List ℕ} (a b : ℕ) (hA : IsOr A (z :: L)) :
    IsOr (Nat.lor (Nat.lor A a) b) (z :: a :: b :: L) :=
  (isOr_cons b (isOr_cons a hA)).congr (fun v => by simp only [List.mem_cons]; tauto)

theorem isOr_orS : ∀ L : List ℕ, IsOr (orS L) L
  | [] => isOr_nil
  | v :: t => isOr_cons v (isOr_orS t)

theorem isOr_foldl : ∀ (R : List ℕ) (Ap : ℕ) (L : List ℕ), IsOr Ap L → IsOr (R.foldl Nat.lor Ap) (R ++ L)
  | [], _, _, hA => hA
  | r :: R, Ap, L, hA => (isOr_foldl R (Nat.lor Ap r) (r :: L) (isOr_cons r hA)).congr (fun v => by
      simp only [List.mem_append, List.mem_cons]; tauto)

theorem okA_of {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) (l : List ℕ) (A d : ℕ)
    (hA : IsOr A (l.map (pk J J2 MJ M)))
    (h0 : d = 0 → ∀ c < J, ∃ w ∈ l, Sp J w c) (h1 : d ≠ 0 → ∀ c < J, ∃ w ∈ l, Sp J w c ∨ Sn J w c) :
    okA J MJ d A = true := by
  by_cases hd : d = 0
  · subst hd
    rw [okA_zero, cov_iff h]
    intro c hc
    obtain ⟨w, hw, hsp⟩ := h0 rfl c hc
    exact (hA c).mpr ⟨pk J J2 MJ M w, List.mem_map.mpr ⟨w, hw, rfl⟩, by rw [pk_lo h w c hc, hsp.1, hsp.2]; rfl⟩
  · rw [okA_pos hd, cov_iff h]
    intro c hc
    rw [tb_lor, tb_shr, Bool.or_eq_true]
    obtain ⟨w, hw, hsp | hsn⟩ := h1 hd c hc
    · exact Or.inl ((hA c).mpr ⟨pk J J2 MJ M w, List.mem_map.mpr ⟨w, hw, rfl⟩, by
        rw [pk_lo h w c hc, hsp.1, hsp.2]; rfl⟩)
    · exact Or.inr ((hA (J + c)).mpr ⟨pk J J2 MJ M w, List.mem_map.mpr ⟨w, hw, rfl⟩, by
        rw [pk_mid h w c hc, hsn.2, hsn.1]; rfl⟩)

theorem okA_live {J J2 MJ M MQ Q G : ℕ} (h : Par J J2 MJ M MQ Q) (hG : ∀ c < J, Sp J G c)
    (hq : ∀ c < J, MQ.testBit c = true ∧ MQ.testBit (J + c) = true)
    (zs : List ℕ) (av s : Finset ℕ) (l : List ℕ) (f d A : ℕ) (hl : Live MQ G av s zs) (hnd : l.Nodup)
    (hs : l.toFinset = s) (hf : zs.length ≤ f) (hd : l.length + d = f + 1)
    (hA : IsOr A (l.map (pk J J2 MJ M))) : okA J MJ d A = true := by
  have hcard : s.card = l.length := by rw [← hs]; exact List.toFinset_card_of_nodup hnd
  have hmem : ∀ w, w ∈ s → w ∈ l := fun w hw => by rw [← hs] at hw; exact List.mem_toFinset.mp hw
  have hc := live_card zs av s hl
  refine okA_of h l A d hA (fun h0 c hc' => ?_) (fun _ c hc' => ?_)
  · obtain ⟨w, hw, hsp⟩ := live_tight hG zs av s hl (by omega) c hc'
    exact ⟨w, hmem w hw, hsp⟩
  · obtain ⟨w, hw, hsp⟩ := live_det hG hq zs av s hl c hc'
    exact ⟨w, hmem w hw, hsp⟩

def zipS : List ℕ → List (ℕ × ℕ)
  | [] => []
  | v :: t => (v, orS t) :: zipS t

theorem mkS_eq : ∀ (vs : List ℕ) (c : ℕ → List (ℕ × ℕ) → Bool), mkS vs c = c (orS vs) (zipS vs)
  | [], _ => rfl
  | v :: t, c => by simp only [mkS, mkS_eq t, st_eq, orS, zipS]

theorem firsts_zipS : ∀ vs : List ℕ, firsts (zipS vs) = vs
  | [] => rfl
  | v :: t => by simp only [zipS, firsts, firsts_zipS t]

theorem fresh_zipS (z : ℕ) : ∀ vs : List ℕ, z ∉ vs → fresh z (zipS vs) = true
  | [], _ => rfl
  | v :: t, hz => by
    have h1 : Nat.beq z v = false := nbeq_false (fun e => hz (List.mem_cons.mpr (Or.inl e)))
    show cond (Nat.beq z v) false (fresh z (zipS t)) = true
    rw [h1]
    exact fresh_zipS z t (fun hm => hz (List.mem_cons.mpr (Or.inr hm)))

theorem isG_one (G v : ℕ) : isG G (zipS [v]) = Nat.beq v G := rfl

theorem rapp_eq : ∀ (l r : List ℕ), rapp l r = l.reverse ++ r
  | [], _ => rfl
  | a :: t, r => by simp only [rapp, rapp_eq t, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem ori_true {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) (sg : ℕ → Bool) : ∀ (vs : List ℕ) (acc : ℕ),
    (∀ c < J, acc.testBit c = true ∨
      ∃ v ∈ vs, (sg v = false ∧ v.testBit c = true) ∨ (sg v = true ∧ v.testBit (J + c) = true)) →
    ori J MJ (zipS vs) acc = true
  | [], acc, hh => by
    show cov MJ acc = true
    rw [cov_iff h]
    intro c hc
    rcases hh c hc with e | ⟨v, hv, _⟩
    · exact e
    · simp at hv
  | v :: t, acc, hh => by
    simp only [zipS, ori, st_eq, Bool.or_eq_true, Bool.and_eq_true]
    have hor := isOr_orS t
    cases hsv : sg v
    · left
      constructor
      · rw [cov_iff h]
        intro c hc
        simp only [tb_lor, tb_shr, Bool.or_eq_true]
        rcases hh c hc with e | ⟨w, hw, hsw⟩
        · exact Or.inl (Or.inl e)
        · rcases List.mem_cons.mp hw with e' | hw'
          · rw [e'] at hsw
            rcases hsw with ⟨_, e⟩ | ⟨e, _⟩
            · exact Or.inl (Or.inr e)
            · rw [hsv] at e; cases e
          · rcases hsw with ⟨_, e⟩ | ⟨_, e⟩
            · exact Or.inr (Or.inl ((hor c).mpr ⟨w, hw', e⟩))
            · exact Or.inr (Or.inr ((hor (J + c)).mpr ⟨w, hw', e⟩))
      · apply ori_true h sg t
        intro c hc
        rw [tb_lor, Bool.or_eq_true]
        rcases hh c hc with e | ⟨w, hw, hsw⟩
        · exact Or.inl (Or.inl e)
        · rcases List.mem_cons.mp hw with e' | hw'
          · rw [e'] at hsw
            rcases hsw with ⟨_, e⟩ | ⟨e, _⟩
            · exact Or.inl (Or.inr e)
            · rw [hsv] at e; cases e
          · exact Or.inr ⟨w, hw', hsw⟩
    · right
      constructor
      · rw [cov_iff h]
        intro c hc
        simp only [tb_lor, tb_shr, Bool.or_eq_true]
        rcases hh c hc with e | ⟨w, hw, hsw⟩
        · exact Or.inl (Or.inl e)
        · rcases List.mem_cons.mp hw with e' | hw'
          · rw [e'] at hsw
            rcases hsw with ⟨e, _⟩ | ⟨_, e⟩
            · rw [hsv] at e; cases e
            · exact Or.inl (Or.inr e)
          · rcases hsw with ⟨_, e⟩ | ⟨_, e⟩
            · exact Or.inr (Or.inl ((hor c).mpr ⟨w, hw', e⟩))
            · exact Or.inr (Or.inr ((hor (J + c)).mpr ⟨w, hw', e⟩))
      · apply ori_true h sg t
        intro c hc
        rw [tb_lor, tb_shr, Bool.or_eq_true]
        rcases hh c hc with e | ⟨w, hw, hsw⟩
        · exact Or.inl (Or.inl e)
        · rcases List.mem_cons.mp hw with e' | hw'
          · rw [e'] at hsw
            rcases hsw with ⟨e, _⟩ | ⟨_, e⟩
            · rw [hsv] at e; cases e
            · exact Or.inl (Or.inr e)
          · exact Or.inr ⟨w, hw', hsw⟩

theorem tryZ_true (J J2 MJ M : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ))
    (a b raw Ao : ℕ) (oth : List ℕ) (zr z : ℕ) (hzr : Nat.shiftRight raw J2 = zr) (hz : pk J J2 MJ M zr = z)
    (hord : a = pp ∨ b = pp ∨ pr ≤ zr) (hfr : fresh z all = true)
    (hbr : (okA J MJ d (Nat.lor Ao z) = true ∧ rc d zr z (z :: oth) = true) ∨
      (1 ≤ d ∧ okA J MJ (d - 1) (Nat.lor (Nat.lor Ao z) a) = true ∧ rc (d - 1) zr z (z :: a :: oth) = true) ∨
      (1 ≤ d ∧ okA J MJ (d - 1) (Nat.lor (Nat.lor Ao z) b) = true ∧ rc (d - 1) zr z (z :: b :: oth) = true) ∨
      (2 ≤ d ∧ okA J MJ (d - 2) (Nat.lor (Nat.lor (Nat.lor Ao z) a) b) = true ∧
        rc (d - 2) zr z (z :: a :: b :: oth) = true)) :
    tryZ J J2 MJ M rc d pr pp all a b raw Ao oth = true := by
  subst hzr
  subst hz
  unfold tryZ
  simp only [st_eq]
  by_cases hd : d = 0
  · subst hd
    have hb' : cov MJ (Nat.lor Ao (pk J J2 MJ M (Nat.shiftRight raw J2))) = true ∧
        rc 0 (Nat.shiftRight raw J2) (pk J J2 MJ M (Nat.shiftRight raw J2))
          (pk J J2 MJ M (Nat.shiftRight raw J2) :: oth) = true := by
      rcases hbr with hb | hb | hb | hb
      · exact hb
      · exact absurd hb.1 (by omega)
      · exact absurd hb.1 (by omega)
      · exact absurd hb.1 (by omega)
    show ((Nat.beq a pp || (Nat.beq b pp || Nat.ble pr (Nat.shiftRight raw J2))) &&
      (fresh (pk J J2 MJ M (Nat.shiftRight raw J2)) all &&
        (cov MJ (Nat.lor Ao (pk J J2 MJ M (Nat.shiftRight raw J2))) &&
          rc 0 (Nat.shiftRight raw J2) (pk J J2 MJ M (Nat.shiftRight raw J2))
            (pk J J2 MJ M (Nat.shiftRight raw J2) :: oth)))) = true
    simp only [Bool.and_eq_true, Bool.or_eq_true, nbeq_iff, nble_iff]
    exact ⟨hord, hfr, hb'⟩
  · rw [cond_pos hd]
    simp only [Nat.sub_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq_iff, nble_iff]
    refine ⟨hord, hfr, ?_⟩
    rcases hbr with hb | hb | hb | hb
    · exact Or.inl hb
    · exact Or.inr (Or.inl hb.2)
    · exact Or.inr (Or.inr (Or.inl hb.2))
    · exact Or.inr (Or.inr (Or.inr hb))

theorem tryN_true (J J2 MJ M MQ : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ))
    (a Ao : ℕ) (oth : List ℕ) (zr z : ℕ) (hd : 1 ≤ d) (hzr : Nat.xor MQ (Nat.shiftRight a J2) = zr)
    (hz : pk J J2 MJ M zr = z) (hord : a = pp ∨ pr ≤ zr) (hfr : fresh z all = true)
    (hbr : (okA J MJ (d - 1) (Nat.lor Ao z) = true ∧ rc (d - 1) zr z (z :: oth) = true) ∨
      (2 ≤ d ∧ okA J MJ (d - 2) (Nat.lor (Nat.lor Ao z) a) = true ∧ rc (d - 2) zr z (z :: a :: oth) = true)) :
    tryN J J2 MJ M MQ rc d pr pp all a Ao oth = true := by
  subst hzr
  subst hz
  unfold tryN
  rw [cond_pos (by omega)]
  simp only [st_eq, Nat.sub_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq_iff, nble_iff]
  exact ⟨hord, hfr, hbr⟩

theorem loopB_hit (J J2 MJ M : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ)) (a : ℕ) :
    ∀ (R1 : List ℕ) (b : ℕ) (R2 acc : List ℕ) (Ap : ℕ),
    (tryZ J J2 MJ M rc d pr pp all a b (Nat.land a b) (Nat.lor (R1.foldl Nat.lor Ap) (orS R2))
        (rapp (R1.reverse ++ acc) R2) = true ∨
      tryZ J J2 MJ M rc d pr pp all a b (Nat.lor a b) (Nat.lor (R1.foldl Nat.lor Ap) (orS R2))
        (rapp (R1.reverse ++ acc) R2) = true) →
    loopB J J2 MJ M rc d pr pp all a (zipS (R1 ++ b :: R2)) acc Ap = true
  | [], b, R2, acc, Ap, hh => by
    simp only [List.nil_append, zipS, loopB, st_eq, firsts_zipS, Bool.or_eq_true]
    simp only [List.foldl_nil, List.reverse_nil, List.nil_append] at hh
    exact Or.inl hh
  | r :: R1, b, R2, acc, Ap, hh => by
    simp only [List.cons_append, zipS, loopB, st_eq, Bool.or_eq_true]
    right
    apply loopB_hit J J2 MJ M rc d pr pp all a R1 b R2 (r :: acc) (Nat.lor Ap r)
    simpa only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using hh

theorem loopA_hit (J J2 MJ M MQ : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ)) :
    ∀ (P0 : List ℕ) (a : ℕ) (R pre : List ℕ) (Ap : ℕ),
    (loopB J J2 MJ M rc d pr pp all a (zipS R) (P0.reverse ++ pre) (P0.foldl Nat.lor Ap) = true ∨
      tryN J J2 MJ M MQ rc d pr pp all a (Nat.lor (P0.foldl Nat.lor Ap) (orS R))
        (rapp (P0.reverse ++ pre) R) = true) →
    loopA J J2 MJ M MQ rc d pr pp all (zipS (P0 ++ a :: R)) pre Ap = true
  | [], a, R, pre, Ap, hh => by
    simp only [List.nil_append, zipS, loopA, st_eq, firsts_zipS, Bool.or_eq_true]
    simp only [List.foldl_nil, List.reverse_nil, List.nil_append] at hh
    rcases hh with hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
  | r :: P0, a, R, pre, Ap, hh => by
    simp only [List.cons_append, zipS, loopA, st_eq, Bool.or_eq_true]
    right; right
    apply loopA_hit J J2 MJ M MQ rc d pr pp all P0 a R (r :: pre) (Nat.lor Ap r)
    simpa only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using hh

theorem nodup_single {l : List ℕ} {g : ℕ} (hnd : l.Nodup) (hs : l.toFinset = {g}) : l = [g] := by
  match l, hnd, hs with
  | [], _, hs => simp at hs
  | [x], _, hs =>
    have hx : x ∈ ([x] : List ℕ).toFinset := by simp
    rw [hs, Finset.mem_singleton] at hx
    rw [hx]
  | x :: y :: t, hnd, hs =>
    exfalso
    have hx : x ∈ (x :: y :: t).toFinset := by simp
    have hy : y ∈ (x :: y :: t).toFinset := by simp
    rw [hs, Finset.mem_singleton] at hx hy
    exact (List.nodup_cons.mp hnd).1 (by rw [hx, hy]; simp)

theorem split2 {p r1 r2 : List ℕ} {a b : ℕ} (hnd : (p ++ a :: (r1 ++ b :: r2)).Nodup) :
    (p ++ r1 ++ r2).Nodup ∧ a ∉ p ++ r1 ++ r2 ∧ b ∉ p ++ r1 ++ r2 ∧ a ≠ b ∧
    (p ++ a :: (r1 ++ b :: r2)).toFinset = insert a (insert b (p ++ r1 ++ r2).toFinset) := by
  have h1 : (p ++ a :: (r1 ++ b :: r2)).Perm (a :: b :: (p ++ r1 ++ r2)) := by
    refine List.perm_middle.trans (List.Perm.cons a ?_)
    rw [← List.append_assoc]
    exact List.perm_middle
  have h2 := h1.nodup_iff.mp hnd
  rw [List.nodup_cons, List.nodup_cons] at h2
  obtain ⟨ha, hb, hn⟩ := h2
  rw [List.mem_cons, not_or] at ha
  refine ⟨hn, ha.2, hb, ha.1, ?_⟩
  rw [List.toFinset_eq_of_perm _ _ h1, List.toFinset_cons, List.toFinset_cons]

theorem split1 {p r : List ℕ} {a : ℕ} (hnd : (p ++ a :: r).Nodup) :
    (p ++ r).Nodup ∧ a ∉ p ++ r ∧ (p ++ a :: r).toFinset = insert a (p ++ r).toFinset := by
  have h1 : (p ++ a :: r).Perm (a :: (p ++ r)) := List.perm_middle
  have h2 := h1.nodup_iff.mp hnd
  rw [List.nodup_cons] at h2
  refine ⟨h2.2, h2.1, ?_⟩
  rw [List.toFinset_eq_of_perm _ _ h1, List.toFinset_cons]

theorem bin_step {J J2 MJ M MQ Q G : ℕ} (h : Par J J2 MJ M MQ Q) (hG : ∀ c < J, Sp J G c)
    (hq : ∀ c < J, MQ.testBit c = true ∧ MQ.testBit (J + c) = true)
    (z : ℕ) (zs : List ℕ) (f d prev : ℕ) (av' : Finset ℕ)
    (IH : ∀ (d : ℕ) (s : Finset ℕ) (l : List ℕ), Live MQ G (insert z (insert prev av')) s zs → l.Nodup →
      l.toFinset = s → l.length + d = f + 1 →
      srch J J2 MJ M MQ (pk J J2 MJ M G) f d z (pk J J2 MJ M z) (l.map (pk J J2 MJ M)) = true)
    (p r1 r2 : List ℕ) (a b : ℕ) (rest : Finset ℕ)
    (hnd : (p ++ a :: (r1 ++ b :: r2)).Nodup)
    (hsr : (p ++ a :: (r1 ++ b :: r2)).toFinset = insert a (insert b rest))
    (hsub : insert a (insert b rest) ⊆ insert prev av')
    (hzs : z ∉ insert a (insert b rest))
    (hz : z = Nat.land a b ∨ z = Nat.lor a b)
    (tail : Live MQ G (insert z (insert prev av')) (insert z rest) zs)
    (hordz : Der MQ av' z → prev ≤ z)
    (hf : zs.length ≤ f) (hd : (p ++ a :: (r1 ++ b :: r2)).length + d = f + 1 + 1) :
    loopA J J2 MJ M MQ (srch J J2 MJ M MQ (pk J J2 MJ M G) f) d prev (pk J J2 MJ M prev)
      (zipS ((p ++ a :: (r1 ++ b :: r2)).map (pk J J2 MJ M)))
      (zipS ((p ++ a :: (r1 ++ b :: r2)).map (pk J J2 MJ M))) [] 0 = true := by
  obtain ⟨hno, hao, hbo, hab, hfin⟩ := split2 hnd
  have hE : insert a (insert b (p ++ r1 ++ r2).toFinset) = insert a (insert b rest) := hfin.symm.trans hsr
  have haO : a ∉ (p ++ r1 ++ r2).toFinset := fun hm => hao (List.mem_toFinset.mp hm)
  have hbO : b ∉ (p ++ r1 ++ r2).toFinset := fun hm => hbo (List.mem_toFinset.mp hm)
  have hlen : (p ++ a :: (r1 ++ b :: r2)).length = (p ++ r1 ++ r2).length + 2 := by
    simp only [List.length_append, List.length_cons]; omega
  have hfr : fresh (pk J J2 MJ M z) (zipS ((p ++ a :: (r1 ++ b :: r2)).map (pk J J2 MJ M))) = true := by
    apply fresh_zipS
    intro hm
    obtain ⟨w, hw, e⟩ := List.mem_map.mp hm
    rw [pk_inj h e] at hw
    exact hzs (by rw [← hsr]; exact List.mem_toFinset.mpr hw)
  have hordP : pk J J2 MJ M a = pk J J2 MJ M prev ∨ pk J J2 MJ M b = pk J J2 MJ M prev ∨ prev ≤ z := by
    by_cases ha : a = prev
    · exact Or.inl (by rw [ha])
    by_cases hb : b = prev
    · exact Or.inr (Or.inl (by rw [hb]))
    refine Or.inr (Or.inr (hordz ⟨a, ?_, b, ?_, ?_⟩))
    · exact (Finset.mem_insert.mp (hsub (Finset.mem_insert_self _ _))).resolve_left ha
    · exact (Finset.mem_insert.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).resolve_left hb
    · rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (Or.inl hz)
  have child : ∀ (kept : List ℕ) (k A : ℕ), kept.length = k → (kept ++ (p ++ r1 ++ r2)).Nodup →
      (kept ++ (p ++ r1 ++ r2)).toFinset = rest →
      IsOr A ((z :: (kept ++ (p ++ r1 ++ r2))).map (pk J J2 MJ M)) →
      k ≤ d ∧ okA J MJ (d - k) A = true ∧
        srch J J2 MJ M MQ (pk J J2 MJ M G) f (d - k) z (pk J J2 MJ M z)
          ((z :: (kept ++ (p ++ r1 ++ r2))).map (pk J J2 MJ M)) = true := by
    intro kept k A hk hkn hfs hA
    have hzk : z ∉ kept ++ (p ++ r1 ++ r2) := by
      rw [← List.mem_toFinset, hfs]
      exact fun hm => hzs (by simp [hm])
    have hnd' : (z :: (kept ++ (p ++ r1 ++ r2))).Nodup := List.nodup_cons.mpr ⟨hzk, hkn⟩
    have hfs' : (z :: (kept ++ (p ++ r1 ++ r2))).toFinset = insert z rest := by rw [List.toFinset_cons, hfs]
    have hc := live_card zs _ _ tail
    rw [← hfs', List.toFinset_card_of_nodup hnd'] at hc
    simp only [List.length_cons, List.length_append] at hc hlen hd
    have hkd : k ≤ d := by omega
    have hd' : (z :: (kept ++ (p ++ r1 ++ r2))).length + (d - k) = f + 1 := by
      simp only [List.length_cons, List.length_append]; omega
    exact ⟨hkd, okA_live h hG hq zs _ _ _ f _ A tail hnd' hfs' hf hd' hA, IH _ _ _ tail hnd' hfs' hd'⟩
  have hmap : (p ++ a :: (r1 ++ b :: r2)).map (pk J J2 MJ M) = p.map (pk J J2 MJ M) ++
      pk J J2 MJ M a :: (r1.map (pk J J2 MJ M) ++ pk J J2 MJ M b :: r2.map (pk J J2 MJ M)) := by
    simp only [List.map_append, List.map_cons]
  rw [hmap] at hfr ⊢
  apply loopA_hit
  left
  apply loopB_hit
  have hoth : rapp ((r1.map (pk J J2 MJ M)).reverse ++ ((p.map (pk J J2 MJ M)).reverse ++ []))
      (r2.map (pk J J2 MJ M)) = (p ++ r1 ++ r2).map (pk J J2 MJ M) := by
    rw [rapp_eq]
    simp only [List.append_nil, List.reverse_append, List.reverse_reverse, List.map_append, List.append_assoc]
  have hAo : IsOr (Nat.lor ((r1.map (pk J J2 MJ M)).foldl Nat.lor ((p.map (pk J J2 MJ M)).foldl Nat.lor 0))
      (orS (r2.map (pk J J2 MJ M)))) ((p ++ r1 ++ r2).map (pk J J2 MJ M)) := by
    refine (isOr_append (isOr_foldl _ _ _ (isOr_foldl _ _ _ isOr_nil)) (isOr_orS _)).congr (fun v => ?_)
    simp only [List.map_append, List.mem_append, List.append_nil]; tauto
  rw [hoth]
  generalize Nat.lor ((r1.map (pk J J2 MJ M)).foldl Nat.lor ((p.map (pk J J2 MJ M)).foldl Nat.lor 0))
      (orS (r2.map (pk J J2 MJ M))) = Ao at hAo ⊢
  have hA0 := isOr_cons (pk J J2 MJ M z) hAo
  have key : (okA J MJ d (Nat.lor Ao (pk J J2 MJ M z)) = true ∧
        srch J J2 MJ M MQ (pk J J2 MJ M G) f d z (pk J J2 MJ M z)
          (pk J J2 MJ M z :: (p ++ r1 ++ r2).map (pk J J2 MJ M)) = true) ∨
      (1 ≤ d ∧ okA J MJ (d - 1) (Nat.lor (Nat.lor Ao (pk J J2 MJ M z)) (pk J J2 MJ M a)) = true ∧
        srch J J2 MJ M MQ (pk J J2 MJ M G) f (d - 1) z (pk J J2 MJ M z)
          (pk J J2 MJ M z :: pk J J2 MJ M a :: (p ++ r1 ++ r2).map (pk J J2 MJ M)) = true) ∨
      (1 ≤ d ∧ okA J MJ (d - 1) (Nat.lor (Nat.lor Ao (pk J J2 MJ M z)) (pk J J2 MJ M b)) = true ∧
        srch J J2 MJ M MQ (pk J J2 MJ M G) f (d - 1) z (pk J J2 MJ M z)
          (pk J J2 MJ M z :: pk J J2 MJ M b :: (p ++ r1 ++ r2).map (pk J J2 MJ M)) = true) ∨
      (2 ≤ d ∧ okA J MJ (d - 2)
          (Nat.lor (Nat.lor (Nat.lor Ao (pk J J2 MJ M z)) (pk J J2 MJ M a)) (pk J J2 MJ M b)) = true ∧
        srch J J2 MJ M MQ (pk J J2 MJ M G) f (d - 2) z (pk J J2 MJ M z)
          (pk J J2 MJ M z :: pk J J2 MJ M a :: pk J J2 MJ M b :: (p ++ r1 ++ r2).map (pk J J2 MJ M)) = true) := by
    by_cases har : a ∈ rest
    · by_cases hbr : b ∈ rest
      · have e : insert a (insert b (p ++ r1 ++ r2).toFinset) = rest := by
          rw [hE, Finset.insert_eq_of_mem hbr, Finset.insert_eq_of_mem har]
        have hc := child [a, b] 2
          (Nat.lor (Nat.lor (Nat.lor Ao (pk J J2 MJ M z)) (pk J J2 MJ M a)) (pk J J2 MJ M b)) rfl
          (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab hao, List.nodup_cons.mpr ⟨hbo, hno⟩⟩)
          (by simp only [List.cons_append, List.nil_append, List.toFinset_cons]; exact e)
          (isOr_ins2 _ _ hA0)
        exact Or.inr (Or.inr (Or.inr hc))
      · have hbaO : b ∉ insert a (p ++ r1 ++ r2).toFinset :=
          fun hm => (Finset.mem_insert.mp hm).elim (fun e => hab e.symm) hbO
        have e1 : insert b (insert a (p ++ r1 ++ r2).toFinset) = insert b rest := by
          rw [Finset.insert_comm, hE, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem har)]
        have e : insert a (p ++ r1 ++ r2).toFinset = rest := by
          rw [← Finset.erase_insert hbaO, e1, Finset.erase_insert hbr]
        have hc := child [a] 1 (Nat.lor (Nat.lor Ao (pk J J2 MJ M z)) (pk J J2 MJ M a)) rfl
          (List.nodup_cons.mpr ⟨hao, hno⟩)
          (by simp only [List.cons_append, List.nil_append, List.toFinset_cons]; exact e)
          (isOr_ins1 _ hA0)
        exact Or.inr (Or.inl hc)
    · by_cases hbr : b ∈ rest
      · have habO : a ∉ insert b (p ++ r1 ++ r2).toFinset :=
          fun hm => (Finset.mem_insert.mp hm).elim hab haO
        have e1 : insert a (insert b (p ++ r1 ++ r2).toFinset) = insert a rest := by
          rw [hE, Finset.insert_eq_of_mem hbr]
        have e : insert b (p ++ r1 ++ r2).toFinset = rest := by
          rw [← Finset.erase_insert habO, e1, Finset.erase_insert har]
        have hc := child [b] 1 (Nat.lor (Nat.lor Ao (pk J J2 MJ M z)) (pk J J2 MJ M b)) rfl
          (List.nodup_cons.mpr ⟨hbo, hno⟩)
          (by simp only [List.cons_append, List.nil_append, List.toFinset_cons]; exact e)
          (isOr_ins1 _ hA0)
        exact Or.inr (Or.inr (Or.inl hc))
      · have habO : a ∉ insert b (p ++ r1 ++ r2).toFinset :=
          fun hm => (Finset.mem_insert.mp hm).elim hab haO
        have habr : a ∉ insert b rest := fun hm => (Finset.mem_insert.mp hm).elim hab har
        have e1 : insert b (p ++ r1 ++ r2).toFinset = insert b rest := by
          rw [← Finset.erase_insert habO, hE, Finset.erase_insert habr]
        have e : (p ++ r1 ++ r2).toFinset = rest := by
          rw [← Finset.erase_insert hbO, e1, Finset.erase_insert hbr]
        have hc := child [] 0 _ rfl hno e hA0
        exact Or.inl hc.2
  rcases hz with hz | hz
  · left
    exact tryZ_true J J2 MJ M _ d prev _ _ _ _ _ _ _ z _ ((pk_land h a b).trans hz.symm) rfl hordP hfr key
  · right
    exact tryZ_true J J2 MJ M _ d prev _ _ _ _ _ _ _ z _ ((pk_lor h a b).trans hz.symm) rfl hordP hfr key

theorem not_step {J J2 MJ M MQ Q G : ℕ} (h : Par J J2 MJ M MQ Q) (hG : ∀ c < J, Sp J G c)
    (hq : ∀ c < J, MQ.testBit c = true ∧ MQ.testBit (J + c) = true)
    (z : ℕ) (zs : List ℕ) (f d prev : ℕ) (av' : Finset ℕ)
    (IH : ∀ (d : ℕ) (s : Finset ℕ) (l : List ℕ), Live MQ G (insert z (insert prev av')) s zs → l.Nodup →
      l.toFinset = s → l.length + d = f + 1 →
      srch J J2 MJ M MQ (pk J J2 MJ M G) f d z (pk J J2 MJ M z) (l.map (pk J J2 MJ M)) = true)
    (p r : List ℕ) (a : ℕ) (rest : Finset ℕ)
    (hnd : (p ++ a :: r).Nodup)
    (hsr : (p ++ a :: r).toFinset = insert a rest)
    (hsub : insert a rest ⊆ insert prev av')
    (hzs : z ∉ insert a rest)
    (hz : z = Nat.xor MQ a)
    (tail : Live MQ G (insert z (insert prev av')) (insert z rest) zs)
    (hordz : Der MQ av' z → prev ≤ z)
    (hf : zs.length ≤ f) (hd : (p ++ a :: r).length + d = f + 1 + 1) :
    loopA J J2 MJ M MQ (srch J J2 MJ M MQ (pk J J2 MJ M G) f) d prev (pk J J2 MJ M prev)
      (zipS ((p ++ a :: r).map (pk J J2 MJ M))) (zipS ((p ++ a :: r).map (pk J J2 MJ M))) [] 0 = true := by
  obtain ⟨hno, hao, hfin⟩ := split1 hnd
  have hE : insert a (p ++ r).toFinset = insert a rest := hfin.symm.trans hsr
  have haO : a ∉ (p ++ r).toFinset := fun hm => hao (List.mem_toFinset.mp hm)
  have hlen : (p ++ a :: r).length = (p ++ r).length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  have hfr : fresh (pk J J2 MJ M z) (zipS ((p ++ a :: r).map (pk J J2 MJ M))) = true := by
    apply fresh_zipS
    intro hm
    obtain ⟨w, hw, e⟩ := List.mem_map.mp hm
    rw [pk_inj h e] at hw
    exact hzs (by rw [← hsr]; exact List.mem_toFinset.mpr hw)
  have hordP : pk J J2 MJ M a = pk J J2 MJ M prev ∨ prev ≤ z := by
    by_cases ha : a = prev
    · exact Or.inl (by rw [ha])
    have ha' : a ∈ av' := (Finset.mem_insert.mp (hsub (Finset.mem_insert_self _ _))).resolve_left ha
    exact Or.inr (hordz ⟨a, ha', a, ha', Or.inr (Or.inr hz)⟩)
  have child : ∀ (kept : List ℕ) (k A : ℕ), kept.length = k → (kept ++ (p ++ r)).Nodup →
      (kept ++ (p ++ r)).toFinset = rest →
      IsOr A ((z :: (kept ++ (p ++ r))).map (pk J J2 MJ M)) →
      k + 1 ≤ d ∧ okA J MJ (d - (k + 1)) A = true ∧
        srch J J2 MJ M MQ (pk J J2 MJ M G) f (d - (k + 1)) z (pk J J2 MJ M z)
          ((z :: (kept ++ (p ++ r))).map (pk J J2 MJ M)) = true := by
    intro kept k A hk hkn hfs hA
    have hzk : z ∉ kept ++ (p ++ r) := by
      rw [← List.mem_toFinset, hfs]
      exact fun hm => hzs (by simp [hm])
    have hnd' : (z :: (kept ++ (p ++ r))).Nodup := List.nodup_cons.mpr ⟨hzk, hkn⟩
    have hfs' : (z :: (kept ++ (p ++ r))).toFinset = insert z rest := by rw [List.toFinset_cons, hfs]
    have hc := live_card zs _ _ tail
    rw [← hfs', List.toFinset_card_of_nodup hnd'] at hc
    simp only [List.length_cons, List.length_append] at hc hlen hd
    have hkd : k + 1 ≤ d := by omega
    have hd' : (z :: (kept ++ (p ++ r))).length + (d - (k + 1)) = f + 1 := by
      simp only [List.length_cons, List.length_append]; omega
    exact ⟨hkd, okA_live h hG hq zs _ _ _ f _ A tail hnd' hfs' hf hd' hA, IH _ _ _ tail hnd' hfs' hd'⟩
  have hmap : (p ++ a :: r).map (pk J J2 MJ M) = p.map (pk J J2 MJ M) ++
      pk J J2 MJ M a :: r.map (pk J J2 MJ M) := by
    simp only [List.map_append, List.map_cons]
  rw [hmap] at hfr ⊢
  apply loopA_hit
  right
  have hoth : rapp ((p.map (pk J J2 MJ M)).reverse ++ []) (r.map (pk J J2 MJ M)) =
      (p ++ r).map (pk J J2 MJ M) := by
    rw [rapp_eq]
    simp only [List.append_nil, List.reverse_reverse, List.map_append]
  have hAo : IsOr (Nat.lor ((p.map (pk J J2 MJ M)).foldl Nat.lor 0) (orS (r.map (pk J J2 MJ M))))
      ((p ++ r).map (pk J J2 MJ M)) := by
    refine (isOr_append (isOr_foldl _ _ _ isOr_nil) (isOr_orS _)).congr (fun v => ?_)
    simp only [List.map_append, List.mem_append, List.append_nil]
  rw [hoth]
  generalize Nat.lor ((p.map (pk J J2 MJ M)).foldl Nat.lor 0) (orS (r.map (pk J J2 MJ M))) = Ao at hAo ⊢
  have hA0 := isOr_cons (pk J J2 MJ M z) hAo
  have hzr : Nat.xor MQ (Nat.shiftRight (pk J J2 MJ M a) J2) = z := by rw [pk_shr h]; exact hz.symm
  by_cases har : a ∈ rest
  · have e : insert a (p ++ r).toFinset = rest := by rw [hE, Finset.insert_eq_of_mem har]
    have hc := child [a] 1 (Nat.lor (Nat.lor Ao (pk J J2 MJ M z)) (pk J J2 MJ M a)) rfl
      (List.nodup_cons.mpr ⟨hao, hno⟩)
      (by simp only [List.cons_append, List.nil_append, List.toFinset_cons]; exact e)
      (isOr_ins1 _ hA0)
    exact tryN_true J J2 MJ M MQ _ d prev _ _ _ _ _ z _ (by omega) hzr rfl hordP hfr (Or.inr hc)
  · have e : (p ++ r).toFinset = rest := by
      rw [← Finset.erase_insert haO, hE, Finset.erase_insert har]
    have hc := child [] 0 _ rfl hno e hA0
    exact tryN_true J J2 MJ M MQ _ d prev _ _ _ _ _ z _ hc.1 hzr rfl hordP hfr (Or.inl hc.2)

theorem srch_complete {J J2 MJ M MQ Q G : ℕ} (h : Par J J2 MJ M MQ Q) (hG : ∀ c < J, Sp J G c)
    (hq : ∀ c < J, MQ.testBit c = true ∧ MQ.testBit (J + c) = true) :
    ∀ (zs : List ℕ) (f d prev : ℕ) (av' s : Finset ℕ) (l : List ℕ),
    Live MQ G (insert prev av') s zs → OrdP MQ av' prev zs → l.Nodup → l.toFinset = s →
    zs.length ≤ f → l.length + d = f + 1 →
    srch J J2 MJ M MQ (pk J J2 MJ M G) f d prev (pk J J2 MJ M prev) (l.map (pk J J2 MJ M)) = true
  | [], f, d, prev, av', s, l, hl, _, hnd, hs, _, _ => by
    change s = {G} at hl
    subst hl
    rw [nodup_single hnd hs]
    cases f with
    | zero =>
      simp only [srch, List.map, mkS_eq]
      rw [isG_one]; exact Nat.beq_refl _
    | succ f =>
      simp only [srch, st_eq, List.map, mkS_eq, Bool.or_eq_true]
      left
      rw [isG_one]; exact Nat.beq_refl _
  | z :: zs, f, d, prev, av', s, l, hl, hord, hnd, hs, hf, hd => by
    have hlive := hl
    obtain ⟨hsub, hzs, hcase⟩ := hl
    obtain ⟨hordz, hordt⟩ := hord
    cases f with
    | zero => simp at hf
    | succ f =>
      have hcard : s.card = l.length := by rw [← hs]; exact List.toFinset_card_of_nodup hnd
      have hc0 := live_card (z :: zs) _ _ hlive
      simp only [List.length_cons] at hf hc0
      have hf' : zs.length ≤ f := by omega
      have IH : ∀ (d : ℕ) (s : Finset ℕ) (l : List ℕ), Live MQ G (insert z (insert prev av')) s zs → l.Nodup →
          l.toFinset = s → l.length + d = f + 1 →
          srch J J2 MJ M MQ (pk J J2 MJ M G) f d z (pk J J2 MJ M z) (l.map (pk J J2 MJ M)) = true :=
        fun d s l hl' hn' hs' hd' => srch_complete h hG hq zs f d z (insert prev av') s l hl' hordt hn' hs' hf' hd'
      simp only [srch, st_eq, mkS_eq, Bool.or_eq_true, Bool.and_eq_true]
      right
      refine ⟨?_, ?_⟩
      · by_cases hd1 : d = 1
        · subst hd1
          show ori J MJ (zipS (l.map (pk J J2 MJ M))) 0 = true
          have hsg : ∃ sg : ℕ → Bool, ∀ c < J, ∃ w ∈ s, (sg w = false ∧ Sp J w c) ∨ (sg w = true ∧ Sn J w c) := by
            by_cases ht : s.card = zs.length + 1 + 1
            · refine ⟨fun _ => false, fun c hc => ?_⟩
              obtain ⟨w, hw, hsp⟩ := live_tight hG (z :: zs) _ _ hlive (by
                simp only [List.length_cons]; exact ht) c hc
              exact ⟨w, hw, Or.inl ⟨rfl, hsp⟩⟩
            · exact live_or hG hq (z :: zs) _ _ hlive (by simp only [List.length_cons]; omega)
          obtain ⟨sg, hsg⟩ := hsg
          apply ori_true h (fun v => sg (Nat.shiftRight v J2))
          intro c hc
          right
          obtain ⟨w, hw, hsw⟩ := hsg c hc
          have hwl : w ∈ l := by rw [← hs] at hw; exact List.mem_toFinset.mp hw
          refine ⟨pk J J2 MJ M w, List.mem_map.mpr ⟨w, hwl, rfl⟩, ?_⟩
          rw [pk_shr h, pk_lo h w c hc, pk_mid h w c hc]
          rcases hsw with ⟨e, hsp⟩ | ⟨e, hsn⟩
          · exact Or.inl ⟨e, by rw [hsp.1, hsp.2]; rfl⟩
          · exact Or.inr ⟨e, by rw [hsn.2, hsn.1]; rfl⟩
        · have hb : Nat.beq d 1 = false := nbeq_false hd1
          rw [hb]; rfl
      · rcases hcase with ⟨a, b, rest, hsr, hz, tail⟩ | ⟨a, rest, hsr, hz, tail⟩
        · subst hsr
          have hal : a ∈ l := by rw [← List.mem_toFinset, hs]; simp
          have hbl : b ∈ l := by rw [← List.mem_toFinset, hs]; simp
          have hab : a ≠ b := by
            intro e
            subst e
            apply hzs
            rcases hz with hz | hz
            · rw [hz, land_self']; simp
            · rw [hz, lor_self']; simp
          obtain ⟨p, t, hlt⟩ := List.append_of_mem hal
          have hbt : b ∈ p ∨ b ∈ t := by
            have hb2 := hbl
            rw [hlt] at hb2
            simp only [List.mem_append, List.mem_cons] at hb2
            rcases hb2 with h1 | h1 | h1
            · exact Or.inl h1
            · exact absurd h1.symm hab
            · exact Or.inr h1
          rcases hbt with hb | hb
          · obtain ⟨p1, r1, hp⟩ := List.append_of_mem hb
            have hl' : l = p1 ++ b :: (r1 ++ a :: t) := by rw [hlt, hp]; simp
            subst hl'
            exact bin_step h hG hq z zs f d prev av' IH p1 r1 t b a rest hnd
              (hs.trans (Finset.insert_comm a b rest))
              (by rw [Finset.insert_comm]; exact hsub)
              (by rw [Finset.insert_comm]; exact hzs)
              (hz.imp (fun e => e.trans (land_comm' a b)) (fun e => e.trans (lor_comm' a b)))
              tail hordz hf' hd
          · obtain ⟨r1, r2, ht⟩ := List.append_of_mem hb
            have hl' : l = p ++ a :: (r1 ++ b :: r2) := by rw [hlt, ht]
            subst hl'
            exact bin_step h hG hq z zs f d prev av' IH p r1 r2 a b rest hnd hs hsub hzs hz tail hordz hf' hd
        · subst hsr
          have hal : a ∈ l := by rw [← List.mem_toFinset, hs]; simp
          obtain ⟨p, t, hlt⟩ := List.append_of_mem hal
          subst hlt
          exact not_step h hG hq z zs f d prev av' IH p t a rest hnd hs hsub hzs hz tail hordz hf' hd

theorem enter_true {J J2 MJ M MQ Q G : ℕ} (h : Par J J2 MJ M MQ Q) (hG : ∀ c < J, Sp J G c)
    (hq : ∀ c < J, MQ.testBit c = true ∧ MQ.testBit (J + c) = true)
    (K : ℕ) (zs : List ℕ) (av0 s : Finset ℕ) (l : List ℕ) (hl : Live MQ G av0 s zs)
    (hord : OrdP MQ av0 0 zs) (h0 : (0 : ℕ) ∈ av0) (hnd : l.Nodup) (hs : l.toFinset = s) (hK : zs.length ≤ K) :
    enter J J2 MJ M MQ (pk J J2 MJ M G) K l.length (l.map (pk J J2 MJ M)) = true := by
  have hc := live_card zs av0 s hl
  rw [← hs, List.toFinset_card_of_nodup hnd] at hc
  have hl' : Live MQ G (insert 0 av0) s zs := by rw [Finset.insert_eq_of_mem h0]; exact hl
  have hd : l.length + (K + 1 - l.length) = K + 1 := by omega
  have h1 := okA_live h hG hq zs _ s l K _ _ hl' hnd hs hK hd (isOr_orS _)
  have h2 := srch_complete h hG hq zs K (K + 1 - l.length) 0 av0 s l hl' hord hnd hs hK hd
  rw [pk_zero h] at h2
  simp only [enter, st_eq, Nat.sub_eq, Nat.succ_eq_add_one, Bool.and_eq_true, nble_iff]
  exact ⟨by omega, h1, h2⟩

theorem tops_true (J J2 MJ M MQ G' K : ℕ) : ∀ (t sel c : List ℕ) (n : ℕ), sel.Sublist t →
    enter J J2 MJ M MQ G' K (n + sel.length) (sel.reverse ++ c) = true →
    tops J J2 MJ M MQ G' K t c n = true
  | [], sel, c, n, hsub, he => by
    have e : sel = [] := List.sublist_nil.mp hsub
    subst e
    simpa only [tops, List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append] using he
  | a :: t, sel, c, n, hsub, he => by
    simp only [tops, st_eq, Bool.or_eq_true]
    rcases List.sublist_cons_iff.mp hsub with hs' | ⟨r, e, hs'⟩
    · exact Or.inl (tops_true J J2 MJ M MQ G' K t sel c n hs' he)
    · right
      subst e
      apply tops_true J J2 MJ M MQ G' K t r (a :: c) (Nat.succ n) hs'
      have e1 : Nat.succ n + r.length = n + (a :: r).length := by simp only [List.length_cons]; omega
      have e2 : r.reverse ++ a :: c = (a :: r).reverse ++ c := by simp
      rw [e1, e2]; exact he

def enc (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, n + 1 => Nat.bit (f i) (enc f (i + 1) n)

theorem enc_bit (f : ℕ → Bool) : ∀ (n i j : ℕ), (enc f i n).testBit j = (decide (j < n) && f (i + j))
  | 0, i, j => by simp [enc]
  | n + 1, i, 0 => by simp [enc]
  | n + 1, i, j + 1 => by
    rw [enc, Nat.testBit_bit_succ, enc_bit f n (i + 1) j]
    have e : i + 1 + j = i + (j + 1) := by omega
    rw [e]; simp

theorem enc_congr {f g : ℕ → Bool} (hfg : ∀ c, f c = g c) (i n : ℕ) : enc f i n = enc g i n := by
  have e : f = g := funext hfg
  rw [e]

theorem enc_false (i n : ℕ) : enc (fun _ => false) i n = 0 :=
  Nat.eq_of_testBit_eq fun j => by rw [enc_bit]; simp

theorem enc_and (f g : ℕ → Bool) (i n : ℕ) :
    enc (fun c => f c && g c) i n = Nat.land (enc f i n) (enc g i n) :=
  Nat.eq_of_testBit_eq fun j => by
    simp only [tb_land, enc_bit]
    cases decide (j < n) <;> cases f (i + j) <;> cases g (i + j) <;> rfl

theorem enc_or (f g : ℕ → Bool) (i n : ℕ) :
    enc (fun c => f c || g c) i n = Nat.lor (enc f i n) (enc g i n) :=
  Nat.eq_of_testBit_eq fun j => by
    simp only [tb_lor, enc_bit]
    cases decide (j < n) <;> cases f (i + j) <;> cases g (i + j) <;> rfl

theorem enc_not {MQ Q : ℕ} (hMQ : ∀ i, MQ.testBit i = decide (i < Q)) (f : ℕ → Bool) :
    enc (fun c => !f c) 0 Q = Nat.xor MQ (enc f 0 Q) :=
  Nat.eq_of_testBit_eq fun j => by
    simp only [tb_xor, enc_bit, hMQ]
    cases decide (j < Q) <;> cases f (0 + j) <;> rfl

theorem enc_true {MQ Q : ℕ} (hMQ : ∀ i, MQ.testBit i = decide (i < Q)) : enc (fun _ => true) 0 Q = MQ :=
  Nat.eq_of_testBit_eq fun j => by rw [enc_bit, hMQ]; simp

def rin (pt : ℕ → ℕ) (Q i : ℕ) : ℕ :=
  enc (fun c => (decide (i < 5) && decide (pt c / 5 % 5 = i)) || (decide (5 ≤ i) && decide (pt c % 5 + 5 = i))) 0 Q

def gin (T : ℕ) (pt : ℕ → ℕ) (Q : ℕ) : ℕ := enc (fun c => Nat.testBit T (5 * (pt c / 5 % 5) + pt c % 5)) 0 Q

def pu (pt : ℕ → ℕ) (c : ℕ) : Fin 5 := ⟨pt c / 5 % 5, Nat.mod_lt _ (by decide)⟩
def pv (pt : ℕ → ℕ) (c : ℕ) : Fin 5 := ⟨pt c % 5, Nat.mod_lt _ (by decide)⟩

def stepW (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (pt : ℕ → ℕ) (Q : ℕ) (gs : List Gate) (w : ℕ) : ℕ :=
  enc (fun c => (gs.foldl stepW (oneEach (pu pt c) (pv pt c))).getD w false) 0 Q

def av0 (pt : ℕ → ℕ) (Q MQ : ℕ) : Finset ℕ := insert 0 (insert MQ ((Finset.range 10).image (rin pt Q)))

theorem oneEach_getD (u v : Fin 5) (i : ℕ) : (oneEach u v).getD i false =
    ((decide (i < 5) && decide (u.val = i)) || (decide (5 ≤ i) && decide (v.val + 5 = i))) := by
  by_cases hi : i < 10
  · interval_cases i <;> revert u v <;> decide
  · have hlen : (oneEach u v).length = 10 := by simp [oneEach]
    rw [List.getD_eq_default _ _ (by omega)]
    have h1 : ¬ i < 5 := by omega
    have h2 : ¬ v.val + 5 = i := by omega
    simp [h1, h2]

theorem rin_big (pt : ℕ → ℕ) (Q : ℕ) {w : ℕ} (hw : 10 ≤ w) : rin pt Q w = 0 := by
  unfold rin
  refine (enc_congr ?_ 0 Q).trans (enc_false 0 Q)
  intro c
  have h1 : ¬ w < 5 := by omega
  have h2 : ¬ pt c % 5 + 5 = w := by omega
  simp [h1, h2]

theorem beh_nil (pt : ℕ → ℕ) (Q w : ℕ) : beh pt Q [] w = rin pt Q w := by
  unfold beh rin
  apply enc_congr
  intro c
  exact oneEach_getD (pu pt c) (pv pt c) w

theorem len_fold : ∀ (gs : List Gate) (x : List Bool), (gs.foldl stepW x).length = x.length + gs.length
  | [], x => by simp
  | g :: gs, x => by
    rw [List.foldl_cons, len_fold gs (stepW x g)]
    simp only [stepW, List.length_append, List.length_cons, List.length_nil]
    omega

theorem getD_snoc : ∀ (l : List Bool) (v : Bool) (n : ℕ),
    (l ++ [v]).getD n false = if n < l.length then l.getD n false else if n = l.length then v else false
  | [], v, 0 => by simp
  | [], v, n + 1 => by simp
  | a :: t, v, 0 => by simp
  | a :: t, v, n + 1 => by
    rw [List.cons_append, List.getD_cons_succ, List.getD_cons_succ, getD_snoc t v n]
    simp

theorem gate_val {MQ Q : ℕ} (hMQ : ∀ i, MQ.testBit i = decide (i < Q)) (S : Finset ℕ) (h0 : (0 : ℕ) ∈ S) (hQ : MQ ∈ S)
    (W : ℕ → List Bool) (hW : ∀ i, enc (fun c => (W c).getD i false) 0 Q ∈ S) (op : GateOp) (ins : List ℕ)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2) :
    enc (fun c => op.eval (ins.map fun i => (W c).getD i false)) 0 Q ∈ S ∨
      Der MQ S (enc (fun c => op.eval (ins.map fun i => (W c).getD i false)) 0 Q) := by
  rcases hop with rfl | rfl | rfl
  · match ins, hlen with
    | [], _ =>
      left
      have e : (fun c : ℕ => GateOp.and.eval (([] : List ℕ).map fun i => (W c).getD i false)) = fun _ => true := by
        funext c; simp [GateOp.eval]
      rw [e, enc_true hMQ]; exact hQ
    | [a], _ =>
      left
      have e : (fun c : ℕ => GateOp.and.eval ([a].map fun i => (W c).getD i false)) =
          fun c => (W c).getD a false := by
        funext c; simp [GateOp.eval]
      rw [e]; exact hW a
    | [a, b], _ =>
      right
      have e : (fun c : ℕ => GateOp.and.eval ([a, b].map fun i => (W c).getD i false)) =
          fun c => (W c).getD a false && (W c).getD b false := by
        funext c; simp [GateOp.eval]
      rw [e, enc_and]; exact ⟨_, hW a, _, hW b, Or.inl rfl⟩
    | _ :: _ :: _ :: _, hl => simp only [List.length_cons] at hl; omega
  · match ins, hlen with
    | [], _ =>
      left
      have e : (fun c : ℕ => GateOp.or.eval (([] : List ℕ).map fun i => (W c).getD i false)) = fun _ => false := by
        funext c; simp [GateOp.eval]
      rw [e, enc_false]; exact h0
    | [a], _ =>
      left
      have e : (fun c : ℕ => GateOp.or.eval ([a].map fun i => (W c).getD i false)) =
          fun c => (W c).getD a false := by
        funext c; simp [GateOp.eval]
      rw [e]; exact hW a
    | [a, b], _ =>
      right
      have e : (fun c : ℕ => GateOp.or.eval ([a, b].map fun i => (W c).getD i false)) =
          fun c => (W c).getD a false || (W c).getD b false := by
        funext c; simp [GateOp.eval]
      rw [e, enc_or]; exact ⟨_, hW a, _, hW b, Or.inr (Or.inl rfl)⟩
    | _ :: _ :: _ :: _, hl => simp only [List.length_cons] at hl; omega
  · match ins, hlen with
    | [], _ =>
      left
      have e : (fun c : ℕ => GateOp.not.eval (([] : List ℕ).map fun i => (W c).getD i false)) = fun _ => true := by
        funext c; simp [GateOp.eval]
      rw [e, enc_true hMQ]; exact hQ
    | [a], _ =>
      right
      have e : (fun c : ℕ => GateOp.not.eval ([a].map fun i => (W c).getD i false)) =
          fun c => !(W c).getD a false := by
        funext c; simp [GateOp.eval]
      rw [e, enc_not hMQ]; exact ⟨_, hW a, _, hW a, Or.inr (Or.inr rfl)⟩
    | [a, b], _ =>
      right
      have e : (fun c : ℕ => GateOp.not.eval ([a, b].map fun i => (W c).getD i false)) =
          fun c => !(W c).getD a false := by
        funext c; simp [GateOp.eval]
      rw [e, enc_not hMQ]; exact ⟨_, hW a, _, hW a, Or.inr (Or.inr rfl)⟩
    | _ :: _ :: _ :: _, hl => simp only [List.length_cons] at hl; omega

theorem lenW (gs : List Gate) (u v : Fin 5) : (gs.foldl stepW (oneEach u v)).length = 10 + gs.length := by
  have e : (oneEach u v).length = 10 := by simp [oneEach]
  rw [len_fold, e]

def nv (pt : ℕ → ℕ) (Q : ℕ) (gs : List Gate) (g : Gate) : ℕ :=
  enc (fun c => g.op.eval (g.inputs.map fun i => (gs.foldl stepW (oneEach (pu pt c) (pv pt c))).getD i false)) 0 Q

theorem bridge {MQ Q : ℕ} (hMQ : ∀ i, MQ.testBit i = decide (i < Q)) (pt : ℕ → ℕ) : ∀ (gs : List Gate),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    ∃ zs : List ℕ, zs.length ≤ gs.length ∧ Steps MQ (av0 pt Q MQ) zs ∧
      ∀ w, beh pt Q gs w ∈ av0 pt Q MQ ∪ zs.toFinset := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨[], Nat.le_refl _, trivial, fun w => ?_⟩
    rw [beh_nil]
    apply Finset.mem_union_left
    unfold av0
    by_cases hw : w < 10
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hw)))
    · rw [rin_big pt Q (by omega)]; exact Finset.mem_insert_self _ _
  | append_singleton gs g ih =>
    intro hfan
    obtain ⟨zs, hlen, hst, hall⟩ := ih (fun g' hg' => hfan g' (List.mem_append.mpr (Or.inl hg')))
    obtain ⟨hop, hlen2⟩ := hfan g (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have h0 : (0 : ℕ) ∈ av0 pt Q MQ ∪ zs.toFinset :=
      Finset.mem_union_left _ (by unfold av0; exact Finset.mem_insert_self _ _)
    have hQ : MQ ∈ av0 pt Q MQ ∪ zs.toFinset :=
      Finset.mem_union_left _ (by unfold av0; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hN : nv pt Q gs g ∈ av0 pt Q MQ ∪ zs.toFinset ∨ Der MQ (av0 pt Q MQ ∪ zs.toFinset) (nv pt Q gs g) :=
      gate_val hMQ _ h0 hQ (fun c => gs.foldl stepW (oneEach (pu pt c) (pv pt c))) hall g.op g.inputs hop hlen2
    have pw : ∀ c w, ((gs ++ [g]).foldl stepW (oneEach (pu pt c) (pv pt c))).getD w false =
        if w < 10 + gs.length then (gs.foldl stepW (oneEach (pu pt c) (pv pt c))).getD w false
        else if w = 10 + gs.length then
          g.op.eval (g.inputs.map fun i => (gs.foldl stepW (oneEach (pu pt c) (pv pt c))).getD i false)
        else false := by
      intro c w
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      show ((gs.foldl stepW (oneEach (pu pt c) (pv pt c))) ++ [_]).getD w false = _
      rw [getD_snoc, lenW]
    have fin : ∀ S' : Finset ℕ, av0 pt Q MQ ∪ zs.toFinset ⊆ S' → nv pt Q gs g ∈ S' →
        ∀ w, beh pt Q (gs ++ [g]) w ∈ S' := by
      intro S' hS hNS w
      by_cases h1 : w < 10 + gs.length
      · have e : beh pt Q (gs ++ [g]) w = beh pt Q gs w := by
          unfold beh; apply enc_congr; intro c; rw [pw c w]; simp only [h1, ite_true]
        rw [e]; exact hS (hall w)
      · by_cases h2 : w = 10 + gs.length
        · have e : beh pt Q (gs ++ [g]) w = nv pt Q gs g := by
            unfold beh nv; apply enc_congr; intro c; rw [pw c w]
            split
            · exact absurd (by assumption) h1
            · rfl
          rw [e]; exact hNS
        · have e : beh pt Q (gs ++ [g]) w = 0 := by
            unfold beh
            refine (enc_congr ?_ 0 Q).trans (enc_false 0 Q)
            intro c; rw [pw c w]; simp only [h1, h2, ite_false]
          rw [e]; exact hS h0
    rcases hN with hN | hN
    · exact ⟨zs, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, hst,
        fin _ (Finset.Subset.refl _) hN⟩
    · refine ⟨zs ++ [nv pt Q gs g], by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        (steps_append zs [_] _).mpr ⟨hst, hN, trivial⟩, fin _ ?_ ?_⟩
      · intro x hx
        rw [List.toFinset_append, ← Finset.union_assoc]
        exact Finset.mem_union_left _ hx
      · rw [List.toFinset_append, ← Finset.union_assoc]
        exact Finset.mem_union_right _ (by simp)

theorem start_list (RL : List ℕ) (hnd : RL.Nodup) (s : Finset ℕ) (hs : ∀ w ∈ s, w ∈ RL) :
    ∃ sel : List ℕ, sel.Sublist RL ∧ sel.reverse.Nodup ∧ sel.reverse.toFinset = s := by
  refine ⟨RL.filter (fun w => decide (w ∈ s)), List.filter_sublist,
    List.nodup_reverse.mpr (hnd.sublist List.filter_sublist), ?_⟩
  ext w
  rw [List.mem_toFinset, List.mem_reverse, List.mem_filter]
  exact ⟨fun hh => of_decide_eq_true hh.2, fun hw => ⟨hs w hw, decide_eq_true hw⟩⟩

theorem lower_gen {J J2 MJ M MQ Q : ℕ} (h : Par J J2 MJ M MQ Q) (T : ℕ) (pt : ℕ → ℕ) (K : ℕ) (IL : List ℕ)
    (hI : (List.range 10).map (fun i => pk J J2 MJ M (rin pt Q i)) = IL)
    (hnd : IL.Nodup)
    (hGr : gin T pt Q = Nat.lor (Nat.shiftLeft T J2) MJ)
    (hG0 : Nat.lor (Nat.shiftLeft T J2) MJ ≠ 0) (hGQ : Nat.lor (Nat.shiftLeft T J2) MJ ≠ MQ)
    (hrun : tops J J2 MJ M MQ (pk J J2 MJ M (Nat.lor (Nat.shiftLeft T J2) MJ)) K IL [] 0 = false)
    (C : Circuit) (hfan : FanInTwo C)
    (hrep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit T (5 * i.val + j.val)) C) :
    K + 1 ≤ C.size := by
  by_contra hlt
  have hsize : C.gates.length ≤ K := by unfold Circuit.size at hlt; omega
  have hGsp : ∀ c < J, Sp J (Nat.lor (Nat.shiftLeft T J2) MJ) c := by
    intro c hc
    have e := h.hJ2
    have h1 : ¬ J2 ≤ c := by omega
    have h2 : ¬ J2 ≤ J + c := by omega
    have h3 : ¬ J + c < J := by omega
    unfold Sp
    rw [tb_lor, tb_lor, tb_shl, tb_shl, h.hMJ, h.hMJ]
    simp [h1, h2, h3, hc]
  have hq : ∀ c < J, MQ.testBit c = true ∧ MQ.testBit (J + c) = true := by
    intro c hc
    have e := h.hJ2
    have e2 := h.hQ
    rw [h.hMQ, h.hMQ]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  generalize Nat.lor (Nat.shiftLeft T J2) MJ = G at hGr hG0 hGQ hrun hGsp
  obtain ⟨zs0, hlen0, hst0, hall⟩ := bridge h.hMQ pt C.gates hfan
  have hGin : G ∈ av0 pt Q MQ ∪ zs0.toFinset := by
    have e : beh pt Q C.gates C.output = G := by
      rw [← hGr]
      unfold beh gin
      apply enc_congr
      intro c
      exact hrep (pu pt c) (pv pt c)
    rw [← e]; exact hall C.output
  obtain ⟨zs, hle, hst, hg, hmin, hordm⟩ := exists_min (av0 pt Q MQ) zs0 hst0 hGin
  have h0 : (0 : ℕ) ∈ av0 pt Q MQ := by unfold av0; exact Finset.mem_insert_self _ _
  have hord := ordP_start (av0 pt Q MQ) h0 zs hordm
  obtain ⟨s, hsub, hlive⟩ := compress (av0 pt Q MQ) zs hst hg hmin zs [] rfl
  simp only [List.toFinset_nil, Finset.union_empty] at hsub hlive
  have hcases : ∀ w ∈ s, w = 0 ∨ w = MQ ∨ ∃ i < 10, rin pt Q i = w := by
    intro w hw
    have hw2 := hsub hw
    unfold av0 at hw2
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hw2
    exact hw2
  have hsubm : ∀ w ∈ s, Sub MQ w := by
    intro w hw
    rcases hcases w hw with e | e | ⟨i, _, e⟩
    · intro j hj; rw [e] at hj; simp at hj
    · intro j hj; rw [e] at hj; exact hj
    · intro j hj
      rw [← e] at hj
      unfold rin at hj
      rw [enc_bit, Bool.and_eq_true] at hj
      rw [h.hMQ]; exact hj.1
  obtain ⟨hn0, hnQ⟩ := live_nc hG0 hGQ zs _ s hlive hsubm
  have hRL : ((List.range 10).map (rin pt Q)).map (pk J J2 MJ M) = IL := by
    rw [← hI, List.map_map]; rfl
  have hRLnd : ((List.range 10).map (rin pt Q)).Nodup := List.Nodup.of_map _ (by rw [hRL]; exact hnd)
  have hsRL : ∀ w ∈ s, w ∈ (List.range 10).map (rin pt Q) := by
    intro w hw
    rcases hcases w hw with e | e | ⟨i, hi, e⟩
    · exact absurd (e ▸ hw) hn0
    · exact absurd (e ▸ hw) hnQ
    · exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e⟩
  obtain ⟨sel, hss, hsn, hsf⟩ := start_list _ hRLnd s hsRL
  have hent := enter_true h hGsp hq K zs (av0 pt Q MQ) s sel.reverse hlive hord h0 hsn hsf
    (hle.trans (hlen0.trans hsize))
  have hsm : (sel.map (pk J J2 MJ M)).Sublist IL := by rw [← hRL]; exact hss.map _
  have e1 : 0 + (sel.map (pk J J2 MJ M)).length = sel.reverse.length := by simp
  have e2 : (sel.map (pk J J2 MJ M)).reverse ++ [] = sel.reverse.map (pk J J2 MJ M) := by
    simp [List.map_reverse]
  have htop := tops_true J J2 MJ M MQ (pk J J2 MJ M G) K IL (sel.map (pk J J2 MJ M)) [] 0 hsm (by
    rw [e1, e2]; exact hent)
  rw [htop] at hrun
  cases hrun

def loopBt (J J2 MJ M : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ)) (a : ℕ) :
    ℕ → List (ℕ × ℕ) → List ℕ → ℕ → Bool
  | _, [], _, _ => false
  | 0, (b, sb) :: r, acc, Ap =>
    st (Nat.lor Ap sb) fun Ao =>
      tryZ J J2 MJ M rc d pr pp all a b (Nat.land a b) Ao (rapp acc (firsts r)) ||
      tryZ J J2 MJ M rc d pr pp all a b (Nat.lor a b) Ao (rapp acc (firsts r))
  | j + 1, (b, _) :: r, acc, Ap =>
    st (Nat.lor Ap b) fun Ap' => loopBt J J2 MJ M rc d pr pp all a j r (b :: acc) Ap'

def loopAt (J J2 MJ M MQ : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ)) :
    ℕ → ℕ → List (ℕ × ℕ) → List ℕ → ℕ → Bool
  | _, _, [], _, _ => false
  | 0, 0, (a, sa) :: r, pre, Ap =>
    st (Nat.lor Ap sa) fun Ao => tryN J J2 MJ M MQ rc d pr pp all a Ao (rapp pre (firsts r))
  | 0, j + 1, (a, _) :: r, pre, Ap => loopBt J J2 MJ M rc d pr pp all a j r pre Ap
  | i + 1, j, (a, _) :: r, pre, Ap =>
    st (Nat.lor Ap a) fun Ap' => loopAt J J2 MJ M MQ rc d pr pp all i j r (a :: pre) Ap'

def slice (J J2 MJ M MQ G f n i j : ℕ) (vs : List ℕ) : Bool :=
  st (Nat.sub (Nat.succ (f + 1)) n) fun d => mkS vs fun _ zs =>
    isG G zs || loopAt J J2 MJ M MQ (srch J J2 MJ M MQ G f) d 0 0 zs i j zs [] 0

theorem loopB_split (J J2 MJ M : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ)) (a : ℕ) :
    ∀ (r : List (ℕ × ℕ)) (acc : List ℕ) (Ap : ℕ),
    (∀ j < r.length, loopBt J J2 MJ M rc d pr pp all a j r acc Ap = false) →
    loopB J J2 MJ M rc d pr pp all a r acc Ap = false
  | [], _, _, _ => rfl
  | (b, sb) :: r, acc, Ap, hh => by
    have h0 := hh 0 (Nat.succ_pos _)
    have ht := loopB_split J J2 MJ M rc d pr pp all a r (b :: acc) (Nat.lor Ap b) (fun j hj => by
      have h1 := hh (j + 1) (Nat.succ_lt_succ hj)
      simpa only [loopBt, st_eq] using h1)
    simp only [loopBt, st_eq] at h0
    simp only [loopB, st_eq]
    rw [h0, ht]; rfl

theorem loopA_split (J J2 MJ M MQ : ℕ) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ)) :
    ∀ (l : List (ℕ × ℕ)) (pre : List ℕ) (Ap : ℕ),
    (∀ i < l.length, ∀ j < l.length - i, loopAt J J2 MJ M MQ rc d pr pp all i j l pre Ap = false) →
    loopA J J2 MJ M MQ rc d pr pp all l pre Ap = false
  | [], _, _, _ => rfl
  | (a, sa) :: r, pre, Ap, hh => by
    have hN := hh 0 (Nat.succ_pos _) 0 (Nat.succ_pos _)
    have hB := loopB_split J J2 MJ M rc d pr pp all a r pre Ap (fun j hj => by
      have h1 := hh 0 (Nat.succ_pos _) (j + 1) (Nat.succ_lt_succ hj)
      simpa only [loopAt] using h1)
    have hT := loopA_split J J2 MJ M MQ rc d pr pp all r (a :: pre) (Nat.lor Ap a) (fun i hi j hj => by
      have h1 := hh (i + 1) (Nat.succ_lt_succ hi) j (by simp only [List.length_cons]; omega)
      simpa only [loopAt, st_eq] using h1)
    simp only [loopAt, st_eq] at hN
    simp only [loopA, st_eq]
    rw [hB, hN, hT]; rfl

theorem zipS_len : ∀ vs : List ℕ, (zipS vs).length = vs.length
  | [] => rfl
  | v :: t => by simp only [zipS, List.length_cons, zipS_len t]

theorem slice_all (J J2 MJ M MQ G f n : ℕ) (vs : List ℕ)
    (hh : ∀ i < vs.length, ∀ j < vs.length - i, slice J J2 MJ M MQ G f n i j vs = false) :
    enter J J2 MJ M MQ G (f + 1) n vs = false := by
  have hl : loopA J J2 MJ M MQ (srch J J2 MJ M MQ G f) (Nat.sub (Nat.succ (f + 1)) n) 0 0 (zipS vs) (zipS vs) [] 0 =
      false := by
    apply loopA_split
    intro i hi j hj
    rw [zipS_len] at hi hj
    have h1 := hh i hi j hj
    simp only [slice, st_eq, mkS_eq, Bool.or_eq_false_iff] at h1
    exact h1.2
  have hg : isG G (zipS vs) = false := by
    cases vs with
    | nil => rfl
    | cons v t =>
      have h1 := hh 0 (Nat.succ_pos _) 0 (Nat.succ_pos _)
      simp only [slice, st_eq, mkS_eq, Bool.or_eq_false_iff] at h1
      exact h1.1
  simp only [enter, st_eq, srch, mkS_eq]
  rw [hg, hl]
  simp

def AllLt (P : ℕ → Prop) : ℕ → Prop
  | 0 => True
  | n + 1 => AllLt P n ∧ P n

theorem allLt_get {P : ℕ → Prop} : ∀ {n : ℕ}, AllLt P n → ∀ i < n, P i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, hh, i, hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact allLt_get hh.1 i h1
    · rw [h1]; exact hh.2
def witness : Circuit := ⟨[⟨GateOp.or, [6, 0]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [14, 5]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [18, 13]⟩, ⟨GateOp.or, [19, 15]⟩], 20⟩
theorem witness_fits : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem witness_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by decide +kernel
theorem witness_size : witness.size ≤ 11 := by decide
theorem witness_rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661679 (5 * i.val + j.val)) witness := by decide +kernel
def ptL : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 4, 6, 7, 8, 10, 12, 13, 17, 18, 21, 23, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
def pt (c : ℕ) : ℕ := ptL.getD c 0
def cMJ : ℕ := Nat.sub (Nat.shiftLeft 1 154) 1
def cM : ℕ := Nat.sub (Nat.shiftLeft 1 308) 1
def cMQ : ℕ := Nat.sub (Nat.shiftLeft 1 333) 1
def I0 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1f0020040080) 64) 0x1002004008010020) 64) 0x400801002004000) 64) 0x0) 64) 0xffffffff) 64) 0xfff0020040080100) 64) 0x2004008010020040) 64) 0x0) 64) 0x0) 64) 0xffdffbff7fe
def I1 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3e001c0380700) 64) 0xe01c0380700e01c0) 64) 0x380700e01c038000) 64) 0x0) 64) 0x3fffff00000000) 64) 0x1c0380700e01) 64) 0xc0380700e0000000) 64) 0x700e01c038000000) 64) 0x3) 64) 0xf8ff100000000000
def I2 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7c000e01c03807) 64) 0xe01c0380700e01) 64) 0xc0380700e01c0000) 64) 0xfff) 64) 0xffc0000000000000) 64) 0xe01c0380700e) 64) 0x1c0000000e01c03) 64) 0x80700e01c0000000) 64) 0xf1fe3c) 64) 0x0
def I3 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf8000300600c018) 64) 0x300600c01803006) 64) 0xc0180300600000) 64) 0x1ffffffff000) 64) 0x0) 64) 0x300600c000000) 64) 0xc0180300600c) 64) 0x180300600000000) 64) 0x19ff3fe7f000000) 64) 0x0
def I4 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1) 64) 0xf00000c018030060) 64) 0xc0180300600c018) 64) 0x300600c01803fff) 64) 0xffffe00000000000) 64) 0x0) 64) 0x600c0) 64) 0x180300600c018030) 64) 0x600c01800ff9ff3) 64) 0xfe00000000000000) 64) 0x0
def I5 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1084210200400801) 64) 0x20040080100200) 64) 0x4008010020040000) 64) 0xffe000007ff000) 64) 0x7ff00000000) 64) 0x7ff0200400001002) 64) 0x80100200000) 64) 0x801002000000000f) 64) 0xde000007ef000000) 64) 0x7ef000000007ef
def I6 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2108424048090120) 64) 0x2404809012024048) 64) 0x901202404808000) 64) 0x3ff800001) 64) 0xffc00000000003ff) 64) 0x8004048090120200) 64) 0x809010004048090) 64) 0x1202000808000000) 64) 0x2fe8000017f4) 64) 0x2fe800
def I7 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x421084148290520a) 64) 0x4148290520a41482) 64) 0x90520a4148290007) 64) 0xff00000000000000) 64) 0x1ffc00) 64) 0x148000520a414) 64) 0x8290520a41482905) 64) 0x20001482900075b0) 64) 0x0) 64) 0x1d6c00000
def I8 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x842108a91522a454) 64) 0x8a91522a4548a915) 64) 0x22a4548a91520000) 64) 0x0) 64) 0xffe00000) 64) 0xa91522a4548a9) 64) 0x1522a4548a915200) 64) 0x548a91520000000) 64) 0x0) 64) 0x56e00000000
def I9 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1) 64) 0x842100020040080) 64) 0x1002004008010020) 64) 0x400801002007ff8) 64) 0x1ffc00000ffe) 64) 0x3ff80000000000) 64) 0x40080000) 64) 0x2004000010000040) 64) 0x801002007ff0000) 64) 0x1ff800000ffc003) 64) 0xff00000000000000
def run (K : ℕ) (l c : List ℕ) (n : ℕ) : Bool :=
  st cMJ fun mj => st cM fun m => st cMQ fun mq => st (pk 154 308 mj m (Nat.lor (Nat.shiftLeft 22661679 308) mj)) fun g => tops 154 308 mj m mq g K l c n
theorem run_eq (K : ℕ) (l c : List ℕ) (n : ℕ) :
    run K l c n = tops 154 308 cMJ cM cMQ (pk 154 308 cMJ cM (Nat.lor (Nat.shiftLeft 22661679 308) cMJ)) K l c n := by
  simp only [run, st_eq]
theorem run_cons {K a : ℕ} {t c : List ℕ} {n : ℕ} (h0 : run K t c n = false)
    (h1 : run K t (a :: c) (Nat.succ n) = false) : run K (a :: t) c n = false := by
  rw [run_eq] at h0 h1 ⊢
  exact tops_cons h0 h1
def runS (f n i j : ℕ) (c : List ℕ) : Bool :=
  st cMJ fun mj => st cM fun m => st cMQ fun mq => st (pk 154 308 mj m (Nat.lor (Nat.shiftLeft 22661679 308) mj)) fun g => slice 154 308 mj m mq g f n i j c
theorem run_split {f n : ℕ} {c : List ℕ} (m : ℕ) (hm : c.length = m)
    (hh : AllLt (fun i => AllLt (fun j => runS f n i j c = false) (m - i)) m) : run (f + 1) [] c n = false := by
  rw [run_eq]
  simp only [tops]
  apply slice_all
  intro i hi j hj
  rw [hm] at hi hj
  have h1 := allLt_get (allLt_get hh i hi) j hj
  simpa only [runS, st_eq] using h1
theorem par : Par 154 308 cMJ cM cMQ 333 := ⟨by decide, by decide, tb_mask _, tb_mask _, tb_mask _⟩
theorem hI : (List.range 10).map (fun i => pk 154 308 cMJ cM (rin pt 333 i)) = [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9] := by decide +kernel
theorem hnd : ([I0, I1, I2, I3, I4, I5, I6, I7, I8, I9]).Nodup := by decide +kernel
theorem hGr : gin 22661679 pt 333 = Nat.lor (Nat.shiftLeft 22661679 308) cMJ := by decide +kernel
theorem hG0 : Nat.lor (Nat.shiftLeft 22661679 308) cMJ ≠ 0 := by decide +kernel
theorem hGQ : Nat.lor (Nat.shiftLeft 22661679 308) cMJ ≠ cMQ := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_2 : run 10 [I2, I3, I4, I5, I6, I7, I8, I9] [] 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_4 : run 10 [I3, I4, I5, I6, I7, I8, I9] [I1] 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_6 : run 10 [I4, I5, I6, I7, I8, I9] [I2, I1] 2 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_8 : run 10 [I5, I6, I7, I8, I9] [I3, I2, I1] 3 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_10 : run 10 [I6, I7, I8, I9] [I4, I3, I2, I1] 4 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_12 : run 10 [I7, I8, I9] [I5, I4, I3, I2, I1] 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_14 : run 10 [I8, I9] [I6, I5, I4, I3, I2, I1] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_16 : run 10 [I9] [I7, I6, I5, I4, I3, I2, I1] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_0_0 : runS 9 8 0 0 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_0_1 : runS 9 8 0 1 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_0_2 : runS 9 8 0 2 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_0_3 : runS 9 8 0 3 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_0_4 : runS 9 8 0 4 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_0_5 : runS 9 8 0 5 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_0_6 : runS 9 8 0 6 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_0_7 : runS 9 8 0 7 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_1_0 : runS 9 8 1 0 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_1_1 : runS 9 8 1 1 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_1_2 : runS 9 8 1 2 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_1_3 : runS 9 8 1 3 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_1_4 : runS 9 8 1 4 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_1_5 : runS 9 8 1 5 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_1_6 : runS 9 8 1 6 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_2_0 : runS 9 8 2 0 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_2_1 : runS 9 8 2 1 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_2_2 : runS 9 8 2 2 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_2_3 : runS 9 8 2 3 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_2_4 : runS 9 8 2 4 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_2_5 : runS 9 8 2 5 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_3_0 : runS 9 8 3 0 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_3_1 : runS 9 8 3 1 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_3_2 : runS 9 8 3 2 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_3_3 : runS 9 8 3 3 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_3_4 : runS 9 8 3 4 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_4_0 : runS 9 8 4 0 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_4_1 : runS 9 8 4 1 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_4_2 : runS 9 8 4 2 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_4_3 : runS 9 8 4 3 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_5_0 : runS 9 8 5 0 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_5_1 : runS 9 8 5 1 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_5_2 : runS 9 8 5 2 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_6_0 : runS 9 8 6 0 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_6_1 : runS 9 8 6 1 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_18_7_0 : runS 9 8 7 0 [I8, I7, I6, I5, I4, I3, I2, I1] = false := by decide +kernel
theorem pc_18 : run 10 [] [I8, I7, I6, I5, I4, I3, I2, I1] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_18_0_0) spc_18_0_1) spc_18_0_2) spc_18_0_3) spc_18_0_4) spc_18_0_5) spc_18_0_6) spc_18_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_18_1_0) spc_18_1_1) spc_18_1_2) spc_18_1_3) spc_18_1_4) spc_18_1_5) spc_18_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_18_2_0) spc_18_2_1) spc_18_2_2) spc_18_2_3) spc_18_2_4) spc_18_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_18_3_0) spc_18_3_1) spc_18_3_2) spc_18_3_3) spc_18_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_18_4_0) spc_18_4_1) spc_18_4_2) spc_18_4_3)) (And.intro (And.intro (And.intro True.intro spc_18_5_0) spc_18_5_1) spc_18_5_2)) (And.intro (And.intro True.intro spc_18_6_0) spc_18_6_1)) (And.intro True.intro spc_18_7_0))
set_option maxRecDepth 100000 in
theorem pc_19 : run 10 [] [I9, I8, I7, I6, I5, I4, I3, I2, I1] 9 = false := by decide +kernel
theorem pc_17 : run 10 [I9] [I8, I7, I6, I5, I4, I3, I2, I1] 8 = false := run_cons pc_18 pc_19
theorem pc_15 : run 10 [I8, I9] [I7, I6, I5, I4, I3, I2, I1] 7 = false := run_cons pc_16 pc_17
theorem pc_13 : run 10 [I7, I8, I9] [I6, I5, I4, I3, I2, I1] 6 = false := run_cons pc_14 pc_15
theorem pc_11 : run 10 [I6, I7, I8, I9] [I5, I4, I3, I2, I1] 5 = false := run_cons pc_12 pc_13
theorem pc_9 : run 10 [I5, I6, I7, I8, I9] [I4, I3, I2, I1] 4 = false := run_cons pc_10 pc_11
theorem pc_7 : run 10 [I4, I5, I6, I7, I8, I9] [I3, I2, I1] 3 = false := run_cons pc_8 pc_9
theorem pc_5 : run 10 [I3, I4, I5, I6, I7, I8, I9] [I2, I1] 2 = false := run_cons pc_6 pc_7
theorem pc_3 : run 10 [I2, I3, I4, I5, I6, I7, I8, I9] [I1] 1 = false := run_cons pc_4 pc_5
theorem pc_1 : run 10 [I1, I2, I3, I4, I5, I6, I7, I8, I9] [] 0 = false := run_cons pc_2 pc_3
set_option maxRecDepth 100000 in
theorem pc_22 : run 10 [I3, I4, I5, I6, I7, I8, I9] [I0] 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_24 : run 10 [I4, I5, I6, I7, I8, I9] [I2, I0] 2 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_26 : run 10 [I5, I6, I7, I8, I9] [I3, I2, I0] 3 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_29 : run 10 [I7, I8, I9] [I4, I3, I2, I0] 4 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_31 : run 10 [I8, I9] [I6, I4, I3, I2, I0] 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_33 : run 10 [I9] [I7, I6, I4, I3, I2, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_35 : run 10 [] [I8, I7, I6, I4, I3, I2, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_0_0 : runS 9 8 0 0 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_0_1 : runS 9 8 0 1 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_0_2 : runS 9 8 0 2 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_0_3 : runS 9 8 0 3 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_0_4 : runS 9 8 0 4 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_0_5 : runS 9 8 0 5 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_0_6 : runS 9 8 0 6 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_0_7 : runS 9 8 0 7 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_1_0 : runS 9 8 1 0 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_1_1 : runS 9 8 1 1 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_1_2 : runS 9 8 1 2 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_1_3 : runS 9 8 1 3 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_1_4 : runS 9 8 1 4 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_1_5 : runS 9 8 1 5 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_1_6 : runS 9 8 1 6 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_2_0 : runS 9 8 2 0 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_2_1 : runS 9 8 2 1 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_2_2 : runS 9 8 2 2 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_2_3 : runS 9 8 2 3 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_2_4 : runS 9 8 2 4 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_2_5 : runS 9 8 2 5 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_3_0 : runS 9 8 3 0 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_3_1 : runS 9 8 3 1 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_3_2 : runS 9 8 3 2 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_3_3 : runS 9 8 3 3 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_3_4 : runS 9 8 3 4 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_4_0 : runS 9 8 4 0 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_4_1 : runS 9 8 4 1 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_4_2 : runS 9 8 4 2 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_4_3 : runS 9 8 4 3 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_5_0 : runS 9 8 5 0 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_5_1 : runS 9 8 5 1 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_5_2 : runS 9 8 5 2 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_6_0 : runS 9 8 6 0 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_6_1 : runS 9 8 6 1 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_36_7_0 : runS 9 8 7 0 [I9, I8, I7, I6, I4, I3, I2, I0] = false := by decide +kernel
theorem pc_36 : run 10 [] [I9, I8, I7, I6, I4, I3, I2, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_36_0_0) spc_36_0_1) spc_36_0_2) spc_36_0_3) spc_36_0_4) spc_36_0_5) spc_36_0_6) spc_36_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_36_1_0) spc_36_1_1) spc_36_1_2) spc_36_1_3) spc_36_1_4) spc_36_1_5) spc_36_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_36_2_0) spc_36_2_1) spc_36_2_2) spc_36_2_3) spc_36_2_4) spc_36_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_36_3_0) spc_36_3_1) spc_36_3_2) spc_36_3_3) spc_36_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_36_4_0) spc_36_4_1) spc_36_4_2) spc_36_4_3)) (And.intro (And.intro (And.intro True.intro spc_36_5_0) spc_36_5_1) spc_36_5_2)) (And.intro (And.intro True.intro spc_36_6_0) spc_36_6_1)) (And.intro True.intro spc_36_7_0))
theorem pc_34 : run 10 [I9] [I8, I7, I6, I4, I3, I2, I0] 7 = false := run_cons pc_35 pc_36
theorem pc_32 : run 10 [I8, I9] [I7, I6, I4, I3, I2, I0] 6 = false := run_cons pc_33 pc_34
theorem pc_30 : run 10 [I7, I8, I9] [I6, I4, I3, I2, I0] 5 = false := run_cons pc_31 pc_32
theorem pc_28 : run 10 [I6, I7, I8, I9] [I4, I3, I2, I0] 4 = false := run_cons pc_29 pc_30
set_option maxRecDepth 100000 in
theorem pc_39 : run 10 [I8, I9] [I5, I4, I3, I2, I0] 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_41 : run 10 [I9] [I7, I5, I4, I3, I2, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_43 : run 10 [] [I8, I7, I5, I4, I3, I2, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_0_0 : runS 9 8 0 0 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_0_1 : runS 9 8 0 1 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_0_2 : runS 9 8 0 2 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_0_3 : runS 9 8 0 3 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_0_4 : runS 9 8 0 4 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_0_5 : runS 9 8 0 5 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_0_6 : runS 9 8 0 6 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_0_7 : runS 9 8 0 7 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_1_0 : runS 9 8 1 0 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_1_1 : runS 9 8 1 1 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_1_2 : runS 9 8 1 2 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_1_3 : runS 9 8 1 3 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_1_4 : runS 9 8 1 4 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_1_5 : runS 9 8 1 5 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_1_6 : runS 9 8 1 6 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_2_0 : runS 9 8 2 0 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_2_1 : runS 9 8 2 1 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_2_2 : runS 9 8 2 2 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_2_3 : runS 9 8 2 3 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_2_4 : runS 9 8 2 4 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_2_5 : runS 9 8 2 5 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_3_0 : runS 9 8 3 0 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_3_1 : runS 9 8 3 1 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_3_2 : runS 9 8 3 2 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_3_3 : runS 9 8 3 3 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_3_4 : runS 9 8 3 4 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_4_0 : runS 9 8 4 0 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_4_1 : runS 9 8 4 1 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_4_2 : runS 9 8 4 2 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_4_3 : runS 9 8 4 3 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_5_0 : runS 9 8 5 0 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_5_1 : runS 9 8 5 1 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_5_2 : runS 9 8 5 2 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_6_0 : runS 9 8 6 0 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_6_1 : runS 9 8 6 1 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_44_7_0 : runS 9 8 7 0 [I9, I8, I7, I5, I4, I3, I2, I0] = false := by decide +kernel
theorem pc_44 : run 10 [] [I9, I8, I7, I5, I4, I3, I2, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_44_0_0) spc_44_0_1) spc_44_0_2) spc_44_0_3) spc_44_0_4) spc_44_0_5) spc_44_0_6) spc_44_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_44_1_0) spc_44_1_1) spc_44_1_2) spc_44_1_3) spc_44_1_4) spc_44_1_5) spc_44_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_44_2_0) spc_44_2_1) spc_44_2_2) spc_44_2_3) spc_44_2_4) spc_44_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_44_3_0) spc_44_3_1) spc_44_3_2) spc_44_3_3) spc_44_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_44_4_0) spc_44_4_1) spc_44_4_2) spc_44_4_3)) (And.intro (And.intro (And.intro True.intro spc_44_5_0) spc_44_5_1) spc_44_5_2)) (And.intro (And.intro True.intro spc_44_6_0) spc_44_6_1)) (And.intro True.intro spc_44_7_0))
theorem pc_42 : run 10 [I9] [I8, I7, I5, I4, I3, I2, I0] 7 = false := run_cons pc_43 pc_44
theorem pc_40 : run 10 [I8, I9] [I7, I5, I4, I3, I2, I0] 6 = false := run_cons pc_41 pc_42
theorem pc_38 : run 10 [I7, I8, I9] [I5, I4, I3, I2, I0] 5 = false := run_cons pc_39 pc_40
set_option maxRecDepth 100000 in
theorem pc_47 : run 10 [I9] [I6, I5, I4, I3, I2, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_49 : run 10 [] [I8, I6, I5, I4, I3, I2, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_0_0 : runS 9 8 0 0 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_0_1 : runS 9 8 0 1 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_0_2 : runS 9 8 0 2 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_0_3 : runS 9 8 0 3 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_0_4 : runS 9 8 0 4 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_0_5 : runS 9 8 0 5 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_0_6 : runS 9 8 0 6 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_0_7 : runS 9 8 0 7 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_1_0 : runS 9 8 1 0 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_1_1 : runS 9 8 1 1 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_1_2 : runS 9 8 1 2 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_1_3 : runS 9 8 1 3 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_1_4 : runS 9 8 1 4 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_1_5 : runS 9 8 1 5 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_1_6 : runS 9 8 1 6 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_2_0 : runS 9 8 2 0 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_2_1 : runS 9 8 2 1 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_2_2 : runS 9 8 2 2 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_2_3 : runS 9 8 2 3 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_2_4 : runS 9 8 2 4 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_2_5 : runS 9 8 2 5 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_3_0 : runS 9 8 3 0 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_3_1 : runS 9 8 3 1 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_3_2 : runS 9 8 3 2 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_3_3 : runS 9 8 3 3 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_3_4 : runS 9 8 3 4 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_4_0 : runS 9 8 4 0 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_4_1 : runS 9 8 4 1 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_4_2 : runS 9 8 4 2 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_4_3 : runS 9 8 4 3 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_5_0 : runS 9 8 5 0 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_5_1 : runS 9 8 5 1 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_5_2 : runS 9 8 5 2 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_6_0 : runS 9 8 6 0 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_6_1 : runS 9 8 6 1 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_50_7_0 : runS 9 8 7 0 [I9, I8, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
theorem pc_50 : run 10 [] [I9, I8, I6, I5, I4, I3, I2, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_50_0_0) spc_50_0_1) spc_50_0_2) spc_50_0_3) spc_50_0_4) spc_50_0_5) spc_50_0_6) spc_50_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_50_1_0) spc_50_1_1) spc_50_1_2) spc_50_1_3) spc_50_1_4) spc_50_1_5) spc_50_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_50_2_0) spc_50_2_1) spc_50_2_2) spc_50_2_3) spc_50_2_4) spc_50_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_50_3_0) spc_50_3_1) spc_50_3_2) spc_50_3_3) spc_50_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_50_4_0) spc_50_4_1) spc_50_4_2) spc_50_4_3)) (And.intro (And.intro (And.intro True.intro spc_50_5_0) spc_50_5_1) spc_50_5_2)) (And.intro (And.intro True.intro spc_50_6_0) spc_50_6_1)) (And.intro True.intro spc_50_7_0))
theorem pc_48 : run 10 [I9] [I8, I6, I5, I4, I3, I2, I0] 7 = false := run_cons pc_49 pc_50
theorem pc_46 : run 10 [I8, I9] [I6, I5, I4, I3, I2, I0] 6 = false := run_cons pc_47 pc_48
set_option maxRecDepth 100000 in
theorem pc_53 : run 10 [] [I7, I6, I5, I4, I3, I2, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_0_0 : runS 9 8 0 0 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_0_1 : runS 9 8 0 1 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_0_2 : runS 9 8 0 2 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_0_3 : runS 9 8 0 3 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_0_4 : runS 9 8 0 4 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_0_5 : runS 9 8 0 5 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_0_6 : runS 9 8 0 6 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_0_7 : runS 9 8 0 7 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_1_0 : runS 9 8 1 0 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_1_1 : runS 9 8 1 1 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_1_2 : runS 9 8 1 2 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_1_3 : runS 9 8 1 3 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_1_4 : runS 9 8 1 4 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_1_5 : runS 9 8 1 5 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_1_6 : runS 9 8 1 6 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_2_0 : runS 9 8 2 0 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_2_1 : runS 9 8 2 1 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_2_2 : runS 9 8 2 2 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_2_3 : runS 9 8 2 3 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_2_4 : runS 9 8 2 4 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_2_5 : runS 9 8 2 5 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_3_0 : runS 9 8 3 0 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_3_1 : runS 9 8 3 1 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_3_2 : runS 9 8 3 2 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_3_3 : runS 9 8 3 3 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_3_4 : runS 9 8 3 4 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_4_0 : runS 9 8 4 0 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_4_1 : runS 9 8 4 1 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_4_2 : runS 9 8 4 2 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_4_3 : runS 9 8 4 3 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_5_0 : runS 9 8 5 0 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_5_1 : runS 9 8 5 1 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_5_2 : runS 9 8 5 2 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_6_0 : runS 9 8 6 0 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_6_1 : runS 9 8 6 1 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_54_7_0 : runS 9 8 7 0 [I9, I7, I6, I5, I4, I3, I2, I0] = false := by decide +kernel
theorem pc_54 : run 10 [] [I9, I7, I6, I5, I4, I3, I2, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_54_0_0) spc_54_0_1) spc_54_0_2) spc_54_0_3) spc_54_0_4) spc_54_0_5) spc_54_0_6) spc_54_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_54_1_0) spc_54_1_1) spc_54_1_2) spc_54_1_3) spc_54_1_4) spc_54_1_5) spc_54_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_54_2_0) spc_54_2_1) spc_54_2_2) spc_54_2_3) spc_54_2_4) spc_54_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_54_3_0) spc_54_3_1) spc_54_3_2) spc_54_3_3) spc_54_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_54_4_0) spc_54_4_1) spc_54_4_2) spc_54_4_3)) (And.intro (And.intro (And.intro True.intro spc_54_5_0) spc_54_5_1) spc_54_5_2)) (And.intro (And.intro True.intro spc_54_6_0) spc_54_6_1)) (And.intro True.intro spc_54_7_0))
theorem pc_52 : run 10 [I9] [I7, I6, I5, I4, I3, I2, I0] 7 = false := run_cons pc_53 pc_54
set_option maxRecDepth 100000 in
theorem pc_56 : run 10 [] [I8, I7, I6, I5, I4, I3, I2, I0] 8 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_57 : run 10 [] [I9, I8, I7, I6, I5, I4, I3, I2, I0] 9 = false := by decide +kernel
theorem pc_55 : run 10 [I9] [I8, I7, I6, I5, I4, I3, I2, I0] 8 = false := run_cons pc_56 pc_57
theorem pc_51 : run 10 [I8, I9] [I7, I6, I5, I4, I3, I2, I0] 7 = false := run_cons pc_52 pc_55
theorem pc_45 : run 10 [I7, I8, I9] [I6, I5, I4, I3, I2, I0] 6 = false := run_cons pc_46 pc_51
theorem pc_37 : run 10 [I6, I7, I8, I9] [I5, I4, I3, I2, I0] 5 = false := run_cons pc_38 pc_45
theorem pc_27 : run 10 [I5, I6, I7, I8, I9] [I4, I3, I2, I0] 4 = false := run_cons pc_28 pc_37
theorem pc_25 : run 10 [I4, I5, I6, I7, I8, I9] [I3, I2, I0] 3 = false := run_cons pc_26 pc_27
theorem pc_23 : run 10 [I3, I4, I5, I6, I7, I8, I9] [I2, I0] 2 = false := run_cons pc_24 pc_25
theorem pc_21 : run 10 [I2, I3, I4, I5, I6, I7, I8, I9] [I0] 1 = false := run_cons pc_22 pc_23
set_option maxRecDepth 100000 in
theorem pc_60 : run 10 [I4, I5, I6, I7, I8, I9] [I1, I0] 2 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_62 : run 10 [I5, I6, I7, I8, I9] [I3, I1, I0] 3 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_65 : run 10 [I7, I8, I9] [I4, I3, I1, I0] 4 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_67 : run 10 [I8, I9] [I6, I4, I3, I1, I0] 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_69 : run 10 [I9] [I7, I6, I4, I3, I1, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_71 : run 10 [] [I8, I7, I6, I4, I3, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_0_0 : runS 9 8 0 0 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_0_1 : runS 9 8 0 1 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_0_2 : runS 9 8 0 2 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_0_3 : runS 9 8 0 3 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_0_4 : runS 9 8 0 4 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_0_5 : runS 9 8 0 5 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_0_6 : runS 9 8 0 6 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_0_7 : runS 9 8 0 7 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_1_0 : runS 9 8 1 0 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_1_1 : runS 9 8 1 1 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_1_2 : runS 9 8 1 2 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_1_3 : runS 9 8 1 3 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_1_4 : runS 9 8 1 4 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_1_5 : runS 9 8 1 5 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_1_6 : runS 9 8 1 6 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_2_0 : runS 9 8 2 0 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_2_1 : runS 9 8 2 1 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_2_2 : runS 9 8 2 2 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_2_3 : runS 9 8 2 3 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_2_4 : runS 9 8 2 4 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_2_5 : runS 9 8 2 5 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_3_0 : runS 9 8 3 0 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_3_1 : runS 9 8 3 1 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_3_2 : runS 9 8 3 2 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_3_3 : runS 9 8 3 3 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_3_4 : runS 9 8 3 4 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_4_0 : runS 9 8 4 0 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_4_1 : runS 9 8 4 1 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_4_2 : runS 9 8 4 2 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_4_3 : runS 9 8 4 3 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_5_0 : runS 9 8 5 0 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_5_1 : runS 9 8 5 1 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_5_2 : runS 9 8 5 2 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_6_0 : runS 9 8 6 0 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_6_1 : runS 9 8 6 1 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_72_7_0 : runS 9 8 7 0 [I9, I8, I7, I6, I4, I3, I1, I0] = false := by decide +kernel
theorem pc_72 : run 10 [] [I9, I8, I7, I6, I4, I3, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_72_0_0) spc_72_0_1) spc_72_0_2) spc_72_0_3) spc_72_0_4) spc_72_0_5) spc_72_0_6) spc_72_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_72_1_0) spc_72_1_1) spc_72_1_2) spc_72_1_3) spc_72_1_4) spc_72_1_5) spc_72_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_72_2_0) spc_72_2_1) spc_72_2_2) spc_72_2_3) spc_72_2_4) spc_72_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_72_3_0) spc_72_3_1) spc_72_3_2) spc_72_3_3) spc_72_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_72_4_0) spc_72_4_1) spc_72_4_2) spc_72_4_3)) (And.intro (And.intro (And.intro True.intro spc_72_5_0) spc_72_5_1) spc_72_5_2)) (And.intro (And.intro True.intro spc_72_6_0) spc_72_6_1)) (And.intro True.intro spc_72_7_0))
theorem pc_70 : run 10 [I9] [I8, I7, I6, I4, I3, I1, I0] 7 = false := run_cons pc_71 pc_72
theorem pc_68 : run 10 [I8, I9] [I7, I6, I4, I3, I1, I0] 6 = false := run_cons pc_69 pc_70
theorem pc_66 : run 10 [I7, I8, I9] [I6, I4, I3, I1, I0] 5 = false := run_cons pc_67 pc_68
theorem pc_64 : run 10 [I6, I7, I8, I9] [I4, I3, I1, I0] 4 = false := run_cons pc_65 pc_66
set_option maxRecDepth 100000 in
theorem pc_75 : run 10 [I8, I9] [I5, I4, I3, I1, I0] 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_77 : run 10 [I9] [I7, I5, I4, I3, I1, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_79 : run 10 [] [I8, I7, I5, I4, I3, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_0_0 : runS 9 8 0 0 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_0_1 : runS 9 8 0 1 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_0_2 : runS 9 8 0 2 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_0_3 : runS 9 8 0 3 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_0_4 : runS 9 8 0 4 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_0_5 : runS 9 8 0 5 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_0_6 : runS 9 8 0 6 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_0_7 : runS 9 8 0 7 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_1_0 : runS 9 8 1 0 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_1_1 : runS 9 8 1 1 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_1_2 : runS 9 8 1 2 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_1_3 : runS 9 8 1 3 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_1_4 : runS 9 8 1 4 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_1_5 : runS 9 8 1 5 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_1_6 : runS 9 8 1 6 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_2_0 : runS 9 8 2 0 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_2_1 : runS 9 8 2 1 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_2_2 : runS 9 8 2 2 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_2_3 : runS 9 8 2 3 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_2_4 : runS 9 8 2 4 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_2_5 : runS 9 8 2 5 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_3_0 : runS 9 8 3 0 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_3_1 : runS 9 8 3 1 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_3_2 : runS 9 8 3 2 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_3_3 : runS 9 8 3 3 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_3_4 : runS 9 8 3 4 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_4_0 : runS 9 8 4 0 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_4_1 : runS 9 8 4 1 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_4_2 : runS 9 8 4 2 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_4_3 : runS 9 8 4 3 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_5_0 : runS 9 8 5 0 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_5_1 : runS 9 8 5 1 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_5_2 : runS 9 8 5 2 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_6_0 : runS 9 8 6 0 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_6_1 : runS 9 8 6 1 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_80_7_0 : runS 9 8 7 0 [I9, I8, I7, I5, I4, I3, I1, I0] = false := by decide +kernel
theorem pc_80 : run 10 [] [I9, I8, I7, I5, I4, I3, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_80_0_0) spc_80_0_1) spc_80_0_2) spc_80_0_3) spc_80_0_4) spc_80_0_5) spc_80_0_6) spc_80_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_80_1_0) spc_80_1_1) spc_80_1_2) spc_80_1_3) spc_80_1_4) spc_80_1_5) spc_80_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_80_2_0) spc_80_2_1) spc_80_2_2) spc_80_2_3) spc_80_2_4) spc_80_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_80_3_0) spc_80_3_1) spc_80_3_2) spc_80_3_3) spc_80_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_80_4_0) spc_80_4_1) spc_80_4_2) spc_80_4_3)) (And.intro (And.intro (And.intro True.intro spc_80_5_0) spc_80_5_1) spc_80_5_2)) (And.intro (And.intro True.intro spc_80_6_0) spc_80_6_1)) (And.intro True.intro spc_80_7_0))
theorem pc_78 : run 10 [I9] [I8, I7, I5, I4, I3, I1, I0] 7 = false := run_cons pc_79 pc_80
theorem pc_76 : run 10 [I8, I9] [I7, I5, I4, I3, I1, I0] 6 = false := run_cons pc_77 pc_78
theorem pc_74 : run 10 [I7, I8, I9] [I5, I4, I3, I1, I0] 5 = false := run_cons pc_75 pc_76
set_option maxRecDepth 100000 in
theorem pc_83 : run 10 [I9] [I6, I5, I4, I3, I1, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_85 : run 10 [] [I8, I6, I5, I4, I3, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_0_0 : runS 9 8 0 0 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_0_1 : runS 9 8 0 1 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_0_2 : runS 9 8 0 2 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_0_3 : runS 9 8 0 3 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_0_4 : runS 9 8 0 4 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_0_5 : runS 9 8 0 5 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_0_6 : runS 9 8 0 6 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_0_7 : runS 9 8 0 7 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_1_0 : runS 9 8 1 0 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_1_1 : runS 9 8 1 1 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_1_2 : runS 9 8 1 2 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_1_3 : runS 9 8 1 3 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_1_4 : runS 9 8 1 4 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_1_5 : runS 9 8 1 5 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_1_6 : runS 9 8 1 6 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_2_0 : runS 9 8 2 0 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_2_1 : runS 9 8 2 1 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_2_2 : runS 9 8 2 2 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_2_3 : runS 9 8 2 3 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_2_4 : runS 9 8 2 4 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_2_5 : runS 9 8 2 5 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_3_0 : runS 9 8 3 0 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_3_1 : runS 9 8 3 1 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_3_2 : runS 9 8 3 2 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_3_3 : runS 9 8 3 3 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_3_4 : runS 9 8 3 4 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_4_0 : runS 9 8 4 0 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_4_1 : runS 9 8 4 1 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_4_2 : runS 9 8 4 2 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_4_3 : runS 9 8 4 3 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_5_0 : runS 9 8 5 0 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_5_1 : runS 9 8 5 1 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_5_2 : runS 9 8 5 2 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_6_0 : runS 9 8 6 0 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_6_1 : runS 9 8 6 1 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_86_7_0 : runS 9 8 7 0 [I9, I8, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
theorem pc_86 : run 10 [] [I9, I8, I6, I5, I4, I3, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_86_0_0) spc_86_0_1) spc_86_0_2) spc_86_0_3) spc_86_0_4) spc_86_0_5) spc_86_0_6) spc_86_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_86_1_0) spc_86_1_1) spc_86_1_2) spc_86_1_3) spc_86_1_4) spc_86_1_5) spc_86_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_86_2_0) spc_86_2_1) spc_86_2_2) spc_86_2_3) spc_86_2_4) spc_86_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_86_3_0) spc_86_3_1) spc_86_3_2) spc_86_3_3) spc_86_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_86_4_0) spc_86_4_1) spc_86_4_2) spc_86_4_3)) (And.intro (And.intro (And.intro True.intro spc_86_5_0) spc_86_5_1) spc_86_5_2)) (And.intro (And.intro True.intro spc_86_6_0) spc_86_6_1)) (And.intro True.intro spc_86_7_0))
theorem pc_84 : run 10 [I9] [I8, I6, I5, I4, I3, I1, I0] 7 = false := run_cons pc_85 pc_86
theorem pc_82 : run 10 [I8, I9] [I6, I5, I4, I3, I1, I0] 6 = false := run_cons pc_83 pc_84
set_option maxRecDepth 100000 in
theorem pc_89 : run 10 [] [I7, I6, I5, I4, I3, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_0_0 : runS 9 8 0 0 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_0_1 : runS 9 8 0 1 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_0_2 : runS 9 8 0 2 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_0_3 : runS 9 8 0 3 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_0_4 : runS 9 8 0 4 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_0_5 : runS 9 8 0 5 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_0_6 : runS 9 8 0 6 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_0_7 : runS 9 8 0 7 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_1_0 : runS 9 8 1 0 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_1_1 : runS 9 8 1 1 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_1_2 : runS 9 8 1 2 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_1_3 : runS 9 8 1 3 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_1_4 : runS 9 8 1 4 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_1_5 : runS 9 8 1 5 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_1_6 : runS 9 8 1 6 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_2_0 : runS 9 8 2 0 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_2_1 : runS 9 8 2 1 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_2_2 : runS 9 8 2 2 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_2_3 : runS 9 8 2 3 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_2_4 : runS 9 8 2 4 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_2_5 : runS 9 8 2 5 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_3_0 : runS 9 8 3 0 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_3_1 : runS 9 8 3 1 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_3_2 : runS 9 8 3 2 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_3_3 : runS 9 8 3 3 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_3_4 : runS 9 8 3 4 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_4_0 : runS 9 8 4 0 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_4_1 : runS 9 8 4 1 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_4_2 : runS 9 8 4 2 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_4_3 : runS 9 8 4 3 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_5_0 : runS 9 8 5 0 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_5_1 : runS 9 8 5 1 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_5_2 : runS 9 8 5 2 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_6_0 : runS 9 8 6 0 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_6_1 : runS 9 8 6 1 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_90_7_0 : runS 9 8 7 0 [I9, I7, I6, I5, I4, I3, I1, I0] = false := by decide +kernel
theorem pc_90 : run 10 [] [I9, I7, I6, I5, I4, I3, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_90_0_0) spc_90_0_1) spc_90_0_2) spc_90_0_3) spc_90_0_4) spc_90_0_5) spc_90_0_6) spc_90_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_90_1_0) spc_90_1_1) spc_90_1_2) spc_90_1_3) spc_90_1_4) spc_90_1_5) spc_90_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_90_2_0) spc_90_2_1) spc_90_2_2) spc_90_2_3) spc_90_2_4) spc_90_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_90_3_0) spc_90_3_1) spc_90_3_2) spc_90_3_3) spc_90_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_90_4_0) spc_90_4_1) spc_90_4_2) spc_90_4_3)) (And.intro (And.intro (And.intro True.intro spc_90_5_0) spc_90_5_1) spc_90_5_2)) (And.intro (And.intro True.intro spc_90_6_0) spc_90_6_1)) (And.intro True.intro spc_90_7_0))
theorem pc_88 : run 10 [I9] [I7, I6, I5, I4, I3, I1, I0] 7 = false := run_cons pc_89 pc_90
set_option maxRecDepth 100000 in
theorem pc_91 : run 10 [I9] [I8, I7, I6, I5, I4, I3, I1, I0] 8 = false := by decide +kernel
theorem pc_87 : run 10 [I8, I9] [I7, I6, I5, I4, I3, I1, I0] 7 = false := run_cons pc_88 pc_91
theorem pc_81 : run 10 [I7, I8, I9] [I6, I5, I4, I3, I1, I0] 6 = false := run_cons pc_82 pc_87
theorem pc_73 : run 10 [I6, I7, I8, I9] [I5, I4, I3, I1, I0] 5 = false := run_cons pc_74 pc_81
theorem pc_63 : run 10 [I5, I6, I7, I8, I9] [I4, I3, I1, I0] 4 = false := run_cons pc_64 pc_73
theorem pc_61 : run 10 [I4, I5, I6, I7, I8, I9] [I3, I1, I0] 3 = false := run_cons pc_62 pc_63
theorem pc_59 : run 10 [I3, I4, I5, I6, I7, I8, I9] [I1, I0] 2 = false := run_cons pc_60 pc_61
set_option maxRecDepth 100000 in
theorem pc_94 : run 10 [I5, I6, I7, I8, I9] [I2, I1, I0] 3 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_97 : run 10 [I7, I8, I9] [I4, I2, I1, I0] 4 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_99 : run 10 [I8, I9] [I6, I4, I2, I1, I0] 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_101 : run 10 [I9] [I7, I6, I4, I2, I1, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_103 : run 10 [] [I8, I7, I6, I4, I2, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_0_0 : runS 9 8 0 0 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_0_1 : runS 9 8 0 1 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_0_2 : runS 9 8 0 2 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_0_3 : runS 9 8 0 3 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_0_4 : runS 9 8 0 4 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_0_5 : runS 9 8 0 5 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_0_6 : runS 9 8 0 6 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_0_7 : runS 9 8 0 7 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_1_0 : runS 9 8 1 0 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_1_1 : runS 9 8 1 1 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_1_2 : runS 9 8 1 2 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_1_3 : runS 9 8 1 3 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_1_4 : runS 9 8 1 4 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_1_5 : runS 9 8 1 5 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_1_6 : runS 9 8 1 6 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_2_0 : runS 9 8 2 0 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_2_1 : runS 9 8 2 1 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_2_2 : runS 9 8 2 2 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_2_3 : runS 9 8 2 3 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_2_4 : runS 9 8 2 4 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_2_5 : runS 9 8 2 5 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_3_0 : runS 9 8 3 0 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_3_1 : runS 9 8 3 1 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_3_2 : runS 9 8 3 2 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_3_3 : runS 9 8 3 3 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_3_4 : runS 9 8 3 4 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_4_0 : runS 9 8 4 0 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_4_1 : runS 9 8 4 1 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_4_2 : runS 9 8 4 2 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_4_3 : runS 9 8 4 3 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_5_0 : runS 9 8 5 0 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_5_1 : runS 9 8 5 1 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_5_2 : runS 9 8 5 2 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_6_0 : runS 9 8 6 0 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_6_1 : runS 9 8 6 1 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_104_7_0 : runS 9 8 7 0 [I9, I8, I7, I6, I4, I2, I1, I0] = false := by decide +kernel
theorem pc_104 : run 10 [] [I9, I8, I7, I6, I4, I2, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_104_0_0) spc_104_0_1) spc_104_0_2) spc_104_0_3) spc_104_0_4) spc_104_0_5) spc_104_0_6) spc_104_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_104_1_0) spc_104_1_1) spc_104_1_2) spc_104_1_3) spc_104_1_4) spc_104_1_5) spc_104_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_104_2_0) spc_104_2_1) spc_104_2_2) spc_104_2_3) spc_104_2_4) spc_104_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_104_3_0) spc_104_3_1) spc_104_3_2) spc_104_3_3) spc_104_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_104_4_0) spc_104_4_1) spc_104_4_2) spc_104_4_3)) (And.intro (And.intro (And.intro True.intro spc_104_5_0) spc_104_5_1) spc_104_5_2)) (And.intro (And.intro True.intro spc_104_6_0) spc_104_6_1)) (And.intro True.intro spc_104_7_0))
theorem pc_102 : run 10 [I9] [I8, I7, I6, I4, I2, I1, I0] 7 = false := run_cons pc_103 pc_104
theorem pc_100 : run 10 [I8, I9] [I7, I6, I4, I2, I1, I0] 6 = false := run_cons pc_101 pc_102
theorem pc_98 : run 10 [I7, I8, I9] [I6, I4, I2, I1, I0] 5 = false := run_cons pc_99 pc_100
theorem pc_96 : run 10 [I6, I7, I8, I9] [I4, I2, I1, I0] 4 = false := run_cons pc_97 pc_98
set_option maxRecDepth 100000 in
theorem pc_107 : run 10 [I8, I9] [I5, I4, I2, I1, I0] 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_109 : run 10 [I9] [I7, I5, I4, I2, I1, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_111 : run 10 [] [I8, I7, I5, I4, I2, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_0_0 : runS 9 8 0 0 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_0_1 : runS 9 8 0 1 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_0_2 : runS 9 8 0 2 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_0_3 : runS 9 8 0 3 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_0_4 : runS 9 8 0 4 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_0_5 : runS 9 8 0 5 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_0_6 : runS 9 8 0 6 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_0_7 : runS 9 8 0 7 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_1_0 : runS 9 8 1 0 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_1_1 : runS 9 8 1 1 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_1_2 : runS 9 8 1 2 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_1_3 : runS 9 8 1 3 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_1_4 : runS 9 8 1 4 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_1_5 : runS 9 8 1 5 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_1_6 : runS 9 8 1 6 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_2_0 : runS 9 8 2 0 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_2_1 : runS 9 8 2 1 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_2_2 : runS 9 8 2 2 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_2_3 : runS 9 8 2 3 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_2_4 : runS 9 8 2 4 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_2_5 : runS 9 8 2 5 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_3_0 : runS 9 8 3 0 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_3_1 : runS 9 8 3 1 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_3_2 : runS 9 8 3 2 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_3_3 : runS 9 8 3 3 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_3_4 : runS 9 8 3 4 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_4_0 : runS 9 8 4 0 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_4_1 : runS 9 8 4 1 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_4_2 : runS 9 8 4 2 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_4_3 : runS 9 8 4 3 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_5_0 : runS 9 8 5 0 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_5_1 : runS 9 8 5 1 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_5_2 : runS 9 8 5 2 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_6_0 : runS 9 8 6 0 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_6_1 : runS 9 8 6 1 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_112_7_0 : runS 9 8 7 0 [I9, I8, I7, I5, I4, I2, I1, I0] = false := by decide +kernel
theorem pc_112 : run 10 [] [I9, I8, I7, I5, I4, I2, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_112_0_0) spc_112_0_1) spc_112_0_2) spc_112_0_3) spc_112_0_4) spc_112_0_5) spc_112_0_6) spc_112_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_112_1_0) spc_112_1_1) spc_112_1_2) spc_112_1_3) spc_112_1_4) spc_112_1_5) spc_112_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_112_2_0) spc_112_2_1) spc_112_2_2) spc_112_2_3) spc_112_2_4) spc_112_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_112_3_0) spc_112_3_1) spc_112_3_2) spc_112_3_3) spc_112_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_112_4_0) spc_112_4_1) spc_112_4_2) spc_112_4_3)) (And.intro (And.intro (And.intro True.intro spc_112_5_0) spc_112_5_1) spc_112_5_2)) (And.intro (And.intro True.intro spc_112_6_0) spc_112_6_1)) (And.intro True.intro spc_112_7_0))
theorem pc_110 : run 10 [I9] [I8, I7, I5, I4, I2, I1, I0] 7 = false := run_cons pc_111 pc_112
theorem pc_108 : run 10 [I8, I9] [I7, I5, I4, I2, I1, I0] 6 = false := run_cons pc_109 pc_110
theorem pc_106 : run 10 [I7, I8, I9] [I5, I4, I2, I1, I0] 5 = false := run_cons pc_107 pc_108
set_option maxRecDepth 100000 in
theorem pc_115 : run 10 [I9] [I6, I5, I4, I2, I1, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_117 : run 10 [] [I8, I6, I5, I4, I2, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_0_0 : runS 9 8 0 0 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_0_1 : runS 9 8 0 1 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_0_2 : runS 9 8 0 2 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_0_3 : runS 9 8 0 3 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_0_4 : runS 9 8 0 4 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_0_5 : runS 9 8 0 5 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_0_6 : runS 9 8 0 6 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_0_7 : runS 9 8 0 7 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_1_0 : runS 9 8 1 0 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_1_1 : runS 9 8 1 1 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_1_2 : runS 9 8 1 2 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_1_3 : runS 9 8 1 3 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_1_4 : runS 9 8 1 4 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_1_5 : runS 9 8 1 5 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_1_6 : runS 9 8 1 6 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_2_0 : runS 9 8 2 0 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_2_1 : runS 9 8 2 1 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_2_2 : runS 9 8 2 2 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_2_3 : runS 9 8 2 3 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_2_4 : runS 9 8 2 4 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_2_5 : runS 9 8 2 5 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_3_0 : runS 9 8 3 0 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_3_1 : runS 9 8 3 1 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_3_2 : runS 9 8 3 2 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_3_3 : runS 9 8 3 3 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_3_4 : runS 9 8 3 4 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_4_0 : runS 9 8 4 0 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_4_1 : runS 9 8 4 1 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_4_2 : runS 9 8 4 2 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_4_3 : runS 9 8 4 3 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_5_0 : runS 9 8 5 0 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_5_1 : runS 9 8 5 1 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_5_2 : runS 9 8 5 2 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_6_0 : runS 9 8 6 0 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_6_1 : runS 9 8 6 1 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_118_7_0 : runS 9 8 7 0 [I9, I8, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
theorem pc_118 : run 10 [] [I9, I8, I6, I5, I4, I2, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_118_0_0) spc_118_0_1) spc_118_0_2) spc_118_0_3) spc_118_0_4) spc_118_0_5) spc_118_0_6) spc_118_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_118_1_0) spc_118_1_1) spc_118_1_2) spc_118_1_3) spc_118_1_4) spc_118_1_5) spc_118_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_118_2_0) spc_118_2_1) spc_118_2_2) spc_118_2_3) spc_118_2_4) spc_118_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_118_3_0) spc_118_3_1) spc_118_3_2) spc_118_3_3) spc_118_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_118_4_0) spc_118_4_1) spc_118_4_2) spc_118_4_3)) (And.intro (And.intro (And.intro True.intro spc_118_5_0) spc_118_5_1) spc_118_5_2)) (And.intro (And.intro True.intro spc_118_6_0) spc_118_6_1)) (And.intro True.intro spc_118_7_0))
theorem pc_116 : run 10 [I9] [I8, I6, I5, I4, I2, I1, I0] 7 = false := run_cons pc_117 pc_118
theorem pc_114 : run 10 [I8, I9] [I6, I5, I4, I2, I1, I0] 6 = false := run_cons pc_115 pc_116
set_option maxRecDepth 100000 in
theorem pc_121 : run 10 [] [I7, I6, I5, I4, I2, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_0_0 : runS 9 8 0 0 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_0_1 : runS 9 8 0 1 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_0_2 : runS 9 8 0 2 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_0_3 : runS 9 8 0 3 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_0_4 : runS 9 8 0 4 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_0_5 : runS 9 8 0 5 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_0_6 : runS 9 8 0 6 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_0_7 : runS 9 8 0 7 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_1_0 : runS 9 8 1 0 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_1_1 : runS 9 8 1 1 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_1_2 : runS 9 8 1 2 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_1_3 : runS 9 8 1 3 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_1_4 : runS 9 8 1 4 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_1_5 : runS 9 8 1 5 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_1_6 : runS 9 8 1 6 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_2_0 : runS 9 8 2 0 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_2_1 : runS 9 8 2 1 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_2_2 : runS 9 8 2 2 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_2_3 : runS 9 8 2 3 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_2_4 : runS 9 8 2 4 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_2_5 : runS 9 8 2 5 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_3_0 : runS 9 8 3 0 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_3_1 : runS 9 8 3 1 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_3_2 : runS 9 8 3 2 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_3_3 : runS 9 8 3 3 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_3_4 : runS 9 8 3 4 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_4_0 : runS 9 8 4 0 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_4_1 : runS 9 8 4 1 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_4_2 : runS 9 8 4 2 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_4_3 : runS 9 8 4 3 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_5_0 : runS 9 8 5 0 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_5_1 : runS 9 8 5 1 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_5_2 : runS 9 8 5 2 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_6_0 : runS 9 8 6 0 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_6_1 : runS 9 8 6 1 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_122_7_0 : runS 9 8 7 0 [I9, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
theorem pc_122 : run 10 [] [I9, I7, I6, I5, I4, I2, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_122_0_0) spc_122_0_1) spc_122_0_2) spc_122_0_3) spc_122_0_4) spc_122_0_5) spc_122_0_6) spc_122_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_122_1_0) spc_122_1_1) spc_122_1_2) spc_122_1_3) spc_122_1_4) spc_122_1_5) spc_122_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_122_2_0) spc_122_2_1) spc_122_2_2) spc_122_2_3) spc_122_2_4) spc_122_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_122_3_0) spc_122_3_1) spc_122_3_2) spc_122_3_3) spc_122_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_122_4_0) spc_122_4_1) spc_122_4_2) spc_122_4_3)) (And.intro (And.intro (And.intro True.intro spc_122_5_0) spc_122_5_1) spc_122_5_2)) (And.intro (And.intro True.intro spc_122_6_0) spc_122_6_1)) (And.intro True.intro spc_122_7_0))
theorem pc_120 : run 10 [I9] [I7, I6, I5, I4, I2, I1, I0] 7 = false := run_cons pc_121 pc_122
set_option maxRecDepth 100000 in
theorem spc_124_0_0 : runS 9 8 0 0 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_0_1 : runS 9 8 0 1 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_0_2 : runS 9 8 0 2 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_0_3 : runS 9 8 0 3 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_0_4 : runS 9 8 0 4 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_0_5 : runS 9 8 0 5 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_0_6 : runS 9 8 0 6 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_0_7 : runS 9 8 0 7 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_1_0 : runS 9 8 1 0 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_1_1 : runS 9 8 1 1 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_1_2 : runS 9 8 1 2 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_1_3 : runS 9 8 1 3 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_1_4 : runS 9 8 1 4 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_1_5 : runS 9 8 1 5 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_1_6 : runS 9 8 1 6 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_2_0 : runS 9 8 2 0 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_2_1 : runS 9 8 2 1 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_2_2 : runS 9 8 2 2 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_2_3 : runS 9 8 2 3 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_2_4 : runS 9 8 2 4 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_2_5 : runS 9 8 2 5 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_3_0 : runS 9 8 3 0 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_3_1 : runS 9 8 3 1 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_3_2 : runS 9 8 3 2 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_3_3 : runS 9 8 3 3 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_3_4 : runS 9 8 3 4 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_4_0 : runS 9 8 4 0 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_4_1 : runS 9 8 4 1 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_4_2 : runS 9 8 4 2 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_4_3 : runS 9 8 4 3 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_5_0 : runS 9 8 5 0 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_5_1 : runS 9 8 5 1 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_5_2 : runS 9 8 5 2 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_6_0 : runS 9 8 6 0 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_6_1 : runS 9 8 6 1 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_124_7_0 : runS 9 8 7 0 [I8, I7, I6, I5, I4, I2, I1, I0] = false := by decide +kernel
theorem pc_124 : run 10 [] [I8, I7, I6, I5, I4, I2, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_124_0_0) spc_124_0_1) spc_124_0_2) spc_124_0_3) spc_124_0_4) spc_124_0_5) spc_124_0_6) spc_124_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_124_1_0) spc_124_1_1) spc_124_1_2) spc_124_1_3) spc_124_1_4) spc_124_1_5) spc_124_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_124_2_0) spc_124_2_1) spc_124_2_2) spc_124_2_3) spc_124_2_4) spc_124_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_124_3_0) spc_124_3_1) spc_124_3_2) spc_124_3_3) spc_124_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_124_4_0) spc_124_4_1) spc_124_4_2) spc_124_4_3)) (And.intro (And.intro (And.intro True.intro spc_124_5_0) spc_124_5_1) spc_124_5_2)) (And.intro (And.intro True.intro spc_124_6_0) spc_124_6_1)) (And.intro True.intro spc_124_7_0))
set_option maxRecDepth 100000 in
theorem pc_125 : run 10 [] [I9, I8, I7, I6, I5, I4, I2, I1, I0] 9 = false := by decide +kernel
theorem pc_123 : run 10 [I9] [I8, I7, I6, I5, I4, I2, I1, I0] 8 = false := run_cons pc_124 pc_125
theorem pc_119 : run 10 [I8, I9] [I7, I6, I5, I4, I2, I1, I0] 7 = false := run_cons pc_120 pc_123
theorem pc_113 : run 10 [I7, I8, I9] [I6, I5, I4, I2, I1, I0] 6 = false := run_cons pc_114 pc_119
theorem pc_105 : run 10 [I6, I7, I8, I9] [I5, I4, I2, I1, I0] 5 = false := run_cons pc_106 pc_113
theorem pc_95 : run 10 [I5, I6, I7, I8, I9] [I4, I2, I1, I0] 4 = false := run_cons pc_96 pc_105
theorem pc_93 : run 10 [I4, I5, I6, I7, I8, I9] [I2, I1, I0] 3 = false := run_cons pc_94 pc_95
set_option maxRecDepth 100000 in
theorem pc_129 : run 10 [I7, I8, I9] [I3, I2, I1, I0] 4 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_131 : run 10 [I8, I9] [I6, I3, I2, I1, I0] 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_133 : run 10 [I9] [I7, I6, I3, I2, I1, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_135 : run 10 [] [I8, I7, I6, I3, I2, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_0_0 : runS 9 8 0 0 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_0_1 : runS 9 8 0 1 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_0_2 : runS 9 8 0 2 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_0_3 : runS 9 8 0 3 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_0_4 : runS 9 8 0 4 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_0_5 : runS 9 8 0 5 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_0_6 : runS 9 8 0 6 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_0_7 : runS 9 8 0 7 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_1_0 : runS 9 8 1 0 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_1_1 : runS 9 8 1 1 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_1_2 : runS 9 8 1 2 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_1_3 : runS 9 8 1 3 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_1_4 : runS 9 8 1 4 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_1_5 : runS 9 8 1 5 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_1_6 : runS 9 8 1 6 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_2_0 : runS 9 8 2 0 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_2_1 : runS 9 8 2 1 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_2_2 : runS 9 8 2 2 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_2_3 : runS 9 8 2 3 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_2_4 : runS 9 8 2 4 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_2_5 : runS 9 8 2 5 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_3_0 : runS 9 8 3 0 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_3_1 : runS 9 8 3 1 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_3_2 : runS 9 8 3 2 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_3_3 : runS 9 8 3 3 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_3_4 : runS 9 8 3 4 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_4_0 : runS 9 8 4 0 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_4_1 : runS 9 8 4 1 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_4_2 : runS 9 8 4 2 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_4_3 : runS 9 8 4 3 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_5_0 : runS 9 8 5 0 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_5_1 : runS 9 8 5 1 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_5_2 : runS 9 8 5 2 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_6_0 : runS 9 8 6 0 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_6_1 : runS 9 8 6 1 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_136_7_0 : runS 9 8 7 0 [I9, I8, I7, I6, I3, I2, I1, I0] = false := by decide +kernel
theorem pc_136 : run 10 [] [I9, I8, I7, I6, I3, I2, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_136_0_0) spc_136_0_1) spc_136_0_2) spc_136_0_3) spc_136_0_4) spc_136_0_5) spc_136_0_6) spc_136_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_136_1_0) spc_136_1_1) spc_136_1_2) spc_136_1_3) spc_136_1_4) spc_136_1_5) spc_136_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_136_2_0) spc_136_2_1) spc_136_2_2) spc_136_2_3) spc_136_2_4) spc_136_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_136_3_0) spc_136_3_1) spc_136_3_2) spc_136_3_3) spc_136_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_136_4_0) spc_136_4_1) spc_136_4_2) spc_136_4_3)) (And.intro (And.intro (And.intro True.intro spc_136_5_0) spc_136_5_1) spc_136_5_2)) (And.intro (And.intro True.intro spc_136_6_0) spc_136_6_1)) (And.intro True.intro spc_136_7_0))
theorem pc_134 : run 10 [I9] [I8, I7, I6, I3, I2, I1, I0] 7 = false := run_cons pc_135 pc_136
theorem pc_132 : run 10 [I8, I9] [I7, I6, I3, I2, I1, I0] 6 = false := run_cons pc_133 pc_134
theorem pc_130 : run 10 [I7, I8, I9] [I6, I3, I2, I1, I0] 5 = false := run_cons pc_131 pc_132
theorem pc_128 : run 10 [I6, I7, I8, I9] [I3, I2, I1, I0] 4 = false := run_cons pc_129 pc_130
set_option maxRecDepth 100000 in
theorem pc_139 : run 10 [I8, I9] [I5, I3, I2, I1, I0] 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_141 : run 10 [I9] [I7, I5, I3, I2, I1, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_143 : run 10 [] [I8, I7, I5, I3, I2, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_0_0 : runS 9 8 0 0 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_0_1 : runS 9 8 0 1 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_0_2 : runS 9 8 0 2 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_0_3 : runS 9 8 0 3 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_0_4 : runS 9 8 0 4 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_0_5 : runS 9 8 0 5 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_0_6 : runS 9 8 0 6 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_0_7 : runS 9 8 0 7 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_1_0 : runS 9 8 1 0 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_1_1 : runS 9 8 1 1 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_1_2 : runS 9 8 1 2 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_1_3 : runS 9 8 1 3 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_1_4 : runS 9 8 1 4 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_1_5 : runS 9 8 1 5 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_1_6 : runS 9 8 1 6 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_2_0 : runS 9 8 2 0 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_2_1 : runS 9 8 2 1 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_2_2 : runS 9 8 2 2 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_2_3 : runS 9 8 2 3 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_2_4 : runS 9 8 2 4 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_2_5 : runS 9 8 2 5 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_3_0 : runS 9 8 3 0 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_3_1 : runS 9 8 3 1 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_3_2 : runS 9 8 3 2 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_3_3 : runS 9 8 3 3 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_3_4 : runS 9 8 3 4 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_4_0 : runS 9 8 4 0 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_4_1 : runS 9 8 4 1 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_4_2 : runS 9 8 4 2 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_4_3 : runS 9 8 4 3 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_5_0 : runS 9 8 5 0 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_5_1 : runS 9 8 5 1 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_5_2 : runS 9 8 5 2 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_6_0 : runS 9 8 6 0 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_6_1 : runS 9 8 6 1 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_144_7_0 : runS 9 8 7 0 [I9, I8, I7, I5, I3, I2, I1, I0] = false := by decide +kernel
theorem pc_144 : run 10 [] [I9, I8, I7, I5, I3, I2, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_144_0_0) spc_144_0_1) spc_144_0_2) spc_144_0_3) spc_144_0_4) spc_144_0_5) spc_144_0_6) spc_144_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_144_1_0) spc_144_1_1) spc_144_1_2) spc_144_1_3) spc_144_1_4) spc_144_1_5) spc_144_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_144_2_0) spc_144_2_1) spc_144_2_2) spc_144_2_3) spc_144_2_4) spc_144_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_144_3_0) spc_144_3_1) spc_144_3_2) spc_144_3_3) spc_144_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_144_4_0) spc_144_4_1) spc_144_4_2) spc_144_4_3)) (And.intro (And.intro (And.intro True.intro spc_144_5_0) spc_144_5_1) spc_144_5_2)) (And.intro (And.intro True.intro spc_144_6_0) spc_144_6_1)) (And.intro True.intro spc_144_7_0))
theorem pc_142 : run 10 [I9] [I8, I7, I5, I3, I2, I1, I0] 7 = false := run_cons pc_143 pc_144
theorem pc_140 : run 10 [I8, I9] [I7, I5, I3, I2, I1, I0] 6 = false := run_cons pc_141 pc_142
theorem pc_138 : run 10 [I7, I8, I9] [I5, I3, I2, I1, I0] 5 = false := run_cons pc_139 pc_140
set_option maxRecDepth 100000 in
theorem pc_147 : run 10 [I9] [I6, I5, I3, I2, I1, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_149 : run 10 [] [I8, I6, I5, I3, I2, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_0_0 : runS 9 8 0 0 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_0_1 : runS 9 8 0 1 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_0_2 : runS 9 8 0 2 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_0_3 : runS 9 8 0 3 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_0_4 : runS 9 8 0 4 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_0_5 : runS 9 8 0 5 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_0_6 : runS 9 8 0 6 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_0_7 : runS 9 8 0 7 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_1_0 : runS 9 8 1 0 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_1_1 : runS 9 8 1 1 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_1_2 : runS 9 8 1 2 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_1_3 : runS 9 8 1 3 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_1_4 : runS 9 8 1 4 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_1_5 : runS 9 8 1 5 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_1_6 : runS 9 8 1 6 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_2_0 : runS 9 8 2 0 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_2_1 : runS 9 8 2 1 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_2_2 : runS 9 8 2 2 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_2_3 : runS 9 8 2 3 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_2_4 : runS 9 8 2 4 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_2_5 : runS 9 8 2 5 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_3_0 : runS 9 8 3 0 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_3_1 : runS 9 8 3 1 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_3_2 : runS 9 8 3 2 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_3_3 : runS 9 8 3 3 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_3_4 : runS 9 8 3 4 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_4_0 : runS 9 8 4 0 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_4_1 : runS 9 8 4 1 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_4_2 : runS 9 8 4 2 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_4_3 : runS 9 8 4 3 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_5_0 : runS 9 8 5 0 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_5_1 : runS 9 8 5 1 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_5_2 : runS 9 8 5 2 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_6_0 : runS 9 8 6 0 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_6_1 : runS 9 8 6 1 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_150_7_0 : runS 9 8 7 0 [I9, I8, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
theorem pc_150 : run 10 [] [I9, I8, I6, I5, I3, I2, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_150_0_0) spc_150_0_1) spc_150_0_2) spc_150_0_3) spc_150_0_4) spc_150_0_5) spc_150_0_6) spc_150_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_150_1_0) spc_150_1_1) spc_150_1_2) spc_150_1_3) spc_150_1_4) spc_150_1_5) spc_150_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_150_2_0) spc_150_2_1) spc_150_2_2) spc_150_2_3) spc_150_2_4) spc_150_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_150_3_0) spc_150_3_1) spc_150_3_2) spc_150_3_3) spc_150_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_150_4_0) spc_150_4_1) spc_150_4_2) spc_150_4_3)) (And.intro (And.intro (And.intro True.intro spc_150_5_0) spc_150_5_1) spc_150_5_2)) (And.intro (And.intro True.intro spc_150_6_0) spc_150_6_1)) (And.intro True.intro spc_150_7_0))
theorem pc_148 : run 10 [I9] [I8, I6, I5, I3, I2, I1, I0] 7 = false := run_cons pc_149 pc_150
theorem pc_146 : run 10 [I8, I9] [I6, I5, I3, I2, I1, I0] 6 = false := run_cons pc_147 pc_148
set_option maxRecDepth 100000 in
theorem pc_153 : run 10 [] [I7, I6, I5, I3, I2, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_0_0 : runS 9 8 0 0 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_0_1 : runS 9 8 0 1 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_0_2 : runS 9 8 0 2 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_0_3 : runS 9 8 0 3 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_0_4 : runS 9 8 0 4 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_0_5 : runS 9 8 0 5 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_0_6 : runS 9 8 0 6 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_0_7 : runS 9 8 0 7 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_1_0 : runS 9 8 1 0 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_1_1 : runS 9 8 1 1 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_1_2 : runS 9 8 1 2 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_1_3 : runS 9 8 1 3 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_1_4 : runS 9 8 1 4 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_1_5 : runS 9 8 1 5 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_1_6 : runS 9 8 1 6 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_2_0 : runS 9 8 2 0 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_2_1 : runS 9 8 2 1 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_2_2 : runS 9 8 2 2 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_2_3 : runS 9 8 2 3 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_2_4 : runS 9 8 2 4 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_2_5 : runS 9 8 2 5 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_3_0 : runS 9 8 3 0 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_3_1 : runS 9 8 3 1 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_3_2 : runS 9 8 3 2 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_3_3 : runS 9 8 3 3 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_3_4 : runS 9 8 3 4 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_4_0 : runS 9 8 4 0 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_4_1 : runS 9 8 4 1 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_4_2 : runS 9 8 4 2 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_4_3 : runS 9 8 4 3 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_5_0 : runS 9 8 5 0 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_5_1 : runS 9 8 5 1 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_5_2 : runS 9 8 5 2 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_6_0 : runS 9 8 6 0 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_6_1 : runS 9 8 6 1 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_154_7_0 : runS 9 8 7 0 [I9, I7, I6, I5, I3, I2, I1, I0] = false := by decide +kernel
theorem pc_154 : run 10 [] [I9, I7, I6, I5, I3, I2, I1, I0] 8 = false :=
  run_split 8 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_154_0_0) spc_154_0_1) spc_154_0_2) spc_154_0_3) spc_154_0_4) spc_154_0_5) spc_154_0_6) spc_154_0_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_154_1_0) spc_154_1_1) spc_154_1_2) spc_154_1_3) spc_154_1_4) spc_154_1_5) spc_154_1_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_154_2_0) spc_154_2_1) spc_154_2_2) spc_154_2_3) spc_154_2_4) spc_154_2_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_154_3_0) spc_154_3_1) spc_154_3_2) spc_154_3_3) spc_154_3_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_154_4_0) spc_154_4_1) spc_154_4_2) spc_154_4_3)) (And.intro (And.intro (And.intro True.intro spc_154_5_0) spc_154_5_1) spc_154_5_2)) (And.intro (And.intro True.intro spc_154_6_0) spc_154_6_1)) (And.intro True.intro spc_154_7_0))
theorem pc_152 : run 10 [I9] [I7, I6, I5, I3, I2, I1, I0] 7 = false := run_cons pc_153 pc_154
set_option maxRecDepth 100000 in
theorem pc_155 : run 10 [I9] [I8, I7, I6, I5, I3, I2, I1, I0] 8 = false := by decide +kernel
theorem pc_151 : run 10 [I8, I9] [I7, I6, I5, I3, I2, I1, I0] 7 = false := run_cons pc_152 pc_155
theorem pc_145 : run 10 [I7, I8, I9] [I6, I5, I3, I2, I1, I0] 6 = false := run_cons pc_146 pc_151
theorem pc_137 : run 10 [I6, I7, I8, I9] [I5, I3, I2, I1, I0] 5 = false := run_cons pc_138 pc_145
theorem pc_127 : run 10 [I5, I6, I7, I8, I9] [I3, I2, I1, I0] 4 = false := run_cons pc_128 pc_137
set_option maxRecDepth 100000 in
theorem pc_157 : run 10 [I6, I7, I8, I9] [I4, I3, I2, I1, I0] 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_159 : run 10 [I7, I8, I9] [I5, I4, I3, I2, I1, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_161 : run 10 [I8, I9] [I6, I5, I4, I3, I2, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_163 : run 10 [I9] [I7, I6, I5, I4, I3, I2, I1, I0] 8 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_165 : run 10 [] [I8, I7, I6, I5, I4, I3, I2, I1, I0] 9 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_0_0 : runS 9 10 0 0 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_0_1 : runS 9 10 0 1 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_0_2 : runS 9 10 0 2 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_0_3 : runS 9 10 0 3 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_0_4 : runS 9 10 0 4 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_0_5 : runS 9 10 0 5 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_0_6 : runS 9 10 0 6 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_0_7 : runS 9 10 0 7 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_0_8 : runS 9 10 0 8 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_0_9 : runS 9 10 0 9 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_1_0 : runS 9 10 1 0 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_1_1 : runS 9 10 1 1 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_1_2 : runS 9 10 1 2 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_1_3 : runS 9 10 1 3 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_1_4 : runS 9 10 1 4 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_1_5 : runS 9 10 1 5 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_1_6 : runS 9 10 1 6 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_1_7 : runS 9 10 1 7 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_1_8 : runS 9 10 1 8 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_2_0 : runS 9 10 2 0 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_2_1 : runS 9 10 2 1 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_2_2 : runS 9 10 2 2 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_2_3 : runS 9 10 2 3 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_2_4 : runS 9 10 2 4 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_2_5 : runS 9 10 2 5 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_2_6 : runS 9 10 2 6 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_2_7 : runS 9 10 2 7 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_3_0 : runS 9 10 3 0 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_3_1 : runS 9 10 3 1 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_3_2 : runS 9 10 3 2 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_3_3 : runS 9 10 3 3 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_3_4 : runS 9 10 3 4 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_3_5 : runS 9 10 3 5 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_3_6 : runS 9 10 3 6 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_4_0 : runS 9 10 4 0 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_4_1 : runS 9 10 4 1 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_4_2 : runS 9 10 4 2 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_4_3 : runS 9 10 4 3 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_4_4 : runS 9 10 4 4 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_4_5 : runS 9 10 4 5 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_5_0 : runS 9 10 5 0 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_5_1 : runS 9 10 5 1 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_5_2 : runS 9 10 5 2 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_5_3 : runS 9 10 5 3 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_5_4 : runS 9 10 5 4 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_6_0 : runS 9 10 6 0 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_6_1 : runS 9 10 6 1 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_6_2 : runS 9 10 6 2 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_6_3 : runS 9 10 6 3 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_7_0 : runS 9 10 7 0 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_7_1 : runS 9 10 7 1 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_7_2 : runS 9 10 7 2 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_8_0 : runS 9 10 8 0 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_8_1 : runS 9 10 8 1 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_166_9_0 : runS 9 10 9 0 [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
theorem pc_166 : run 10 [] [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] 10 = false :=
  run_split 10 rfl (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_166_0_0) spc_166_0_1) spc_166_0_2) spc_166_0_3) spc_166_0_4) spc_166_0_5) spc_166_0_6) spc_166_0_7) spc_166_0_8) spc_166_0_9)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_166_1_0) spc_166_1_1) spc_166_1_2) spc_166_1_3) spc_166_1_4) spc_166_1_5) spc_166_1_6) spc_166_1_7) spc_166_1_8)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_166_2_0) spc_166_2_1) spc_166_2_2) spc_166_2_3) spc_166_2_4) spc_166_2_5) spc_166_2_6) spc_166_2_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_166_3_0) spc_166_3_1) spc_166_3_2) spc_166_3_3) spc_166_3_4) spc_166_3_5) spc_166_3_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_166_4_0) spc_166_4_1) spc_166_4_2) spc_166_4_3) spc_166_4_4) spc_166_4_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_166_5_0) spc_166_5_1) spc_166_5_2) spc_166_5_3) spc_166_5_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_166_6_0) spc_166_6_1) spc_166_6_2) spc_166_6_3)) (And.intro (And.intro (And.intro True.intro spc_166_7_0) spc_166_7_1) spc_166_7_2)) (And.intro (And.intro True.intro spc_166_8_0) spc_166_8_1)) (And.intro True.intro spc_166_9_0))
theorem pc_164 : run 10 [I9] [I8, I7, I6, I5, I4, I3, I2, I1, I0] 9 = false := run_cons pc_165 pc_166
theorem pc_162 : run 10 [I8, I9] [I7, I6, I5, I4, I3, I2, I1, I0] 8 = false := run_cons pc_163 pc_164
theorem pc_160 : run 10 [I7, I8, I9] [I6, I5, I4, I3, I2, I1, I0] 7 = false := run_cons pc_161 pc_162
theorem pc_158 : run 10 [I6, I7, I8, I9] [I5, I4, I3, I2, I1, I0] 6 = false := run_cons pc_159 pc_160
theorem pc_156 : run 10 [I5, I6, I7, I8, I9] [I4, I3, I2, I1, I0] 5 = false := run_cons pc_157 pc_158
theorem pc_126 : run 10 [I4, I5, I6, I7, I8, I9] [I3, I2, I1, I0] 4 = false := run_cons pc_127 pc_156
theorem pc_92 : run 10 [I3, I4, I5, I6, I7, I8, I9] [I2, I1, I0] 3 = false := run_cons pc_93 pc_126
theorem pc_58 : run 10 [I2, I3, I4, I5, I6, I7, I8, I9] [I1, I0] 2 = false := run_cons pc_59 pc_92
theorem pc_20 : run 10 [I1, I2, I3, I4, I5, I6, I7, I8, I9] [I0] 1 = false := run_cons pc_21 pc_58
theorem pc_0 : run 10 [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9] [] 0 = false := run_cons pc_1 pc_20
theorem lower (C : Circuit) (hfan : FanInTwo C) (hrep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661679 (5 * i.val + j.val)) C) : 11 ≤ C.size :=
  lower_gen par 22661679 pt 10 [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9] hI hnd hGr hG0 hGQ (by rw [← run_eq]; exact pc_0) C hfan hrep
end PEqualNP.Outside.V_meta_123989__k11

theorem PEqualNP.Outside.V_meta_123989__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661679 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661679 (5 * i.val + j.val)) C →
  11 ≤ C.size) :=
  ⟨⟨PEqualNP.Outside.V_meta_123989__k11.witness, PEqualNP.Outside.V_meta_123989__k11.witness_fits, PEqualNP.Outside.V_meta_123989__k11.witness_back, PEqualNP.Outside.V_meta_123989__k11.witness_size, PEqualNP.Outside.V_meta_123989__k11.witness_rep⟩,
    fun C h1 _ h3 => PEqualNP.Outside.V_meta_123989__k11.lower C h1 h3⟩
