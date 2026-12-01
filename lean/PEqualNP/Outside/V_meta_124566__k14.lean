import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124566__k14
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def st (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun m _ => f m) (Nat.succ n)

def xw (J MJ r : ℕ) : ℕ := Nat.land r (Nat.xor MJ (Nat.land (Nat.shiftRight r J) MJ))
def pk (J MJ r : ℕ) : ℕ := Nat.lor (Nat.shiftLeft r J) (xw J MJ r)
def cov (MJ A : ℕ) : Bool := Nat.beq (Nat.land A MJ) MJ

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

def smear : ℕ → List ℕ → ℕ
  | x, [] => x
  | x, s :: t => smear (Nat.lor x (Nat.shiftRight x s)) t

def onc (MJ : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], s1, s2 => Nat.land (Nat.xor s1 (Nat.land s1 s2)) MJ
  | v :: t, s1, s2 => onc MJ t (Nat.lor s1 v) (Nat.lor s2 (Nat.land s1 v))

def oncS (MJ : ℕ) : List ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | [], s1, s2, c => st (Nat.land (Nat.xor s1 (Nat.land s1 s2)) MJ) c
  | v :: t, s1, s2, c => st (Nat.lor s2 (Nat.land s1 v)) fun s2' => st (Nat.lor s1 v) fun s1' => oncS MJ t s1' s2' c

def compat (P Q : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (P', Q') :: t => (Nat.beq (Nat.land P P') 0 || Nat.beq (Nat.land Q Q') 0) && compat P Q t

def fit (two : Bool) (once RS MNZ : ℕ) (shP shQ : List ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], _, _ => true
  | v :: r, c0, c1 => st (Nat.land v once) fun U =>
      cond (Nat.beq U 0) (fit two once RS MNZ shP shQ r c0 c1)
        (st (Nat.land (smear U shP) RS) fun P => st (Nat.land (smear U shQ) MNZ) fun Q =>
          (compat P Q c0 && fit two once RS MNZ shP shQ r ((P, Q) :: c0) c1) ||
          (two && (compat P Q c1 && fit two once RS MNZ shP shQ r c0 ((P, Q) :: c1))))

def tst (MJ RS MNZ : ℕ) (shP shQ : List ℕ) (d : ℕ) (vs : List ℕ) : Bool :=
  cond (Nat.ble 2 d) true (oncS MJ vs 0 0 fun once => fit (Nat.beq d 1) once RS MNZ shP shQ vs [] [])

def tryZ (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ)
    (all : List (ℕ × ℕ)) (a b raw Ao : ℕ) (oth : List ℕ) : Bool :=
  st (Nat.shiftRight raw J) fun zr =>
    (Nat.beq a pp || (Nat.beq b pp || Nat.ble pr zr)) &&
    st (pk J MJ zr) fun z => st (Nat.lor Ao z) fun A0 =>
      cond (Nat.beq d 0)
        (cov MJ A0 && (fresh z all && (tp 0 (z :: oth) && rc 0 zr z (z :: oth))))
        (st (Nat.lor A0 a) fun Aa => st (Nat.lor A0 b) fun Ab =>
          cov MJ (Nat.lor Aa b) && (fresh z all &&
          ((cov MJ A0 && (tp d (z :: oth) && rc d zr z (z :: oth))) ||
           ((cov MJ Aa && (tp (Nat.sub d 1) (z :: a :: oth) && rc (Nat.sub d 1) zr z (z :: a :: oth))) ||
           ((cov MJ Ab && (tp (Nat.sub d 1) (z :: b :: oth) && rc (Nat.sub d 1) zr z (z :: b :: oth))) ||
            (Nat.ble 2 d && (tp (Nat.sub d 2) (z :: a :: b :: oth) && rc (Nat.sub d 2) zr z (z :: a :: b :: oth))))))))

def loopB (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ)
    (all : List (ℕ × ℕ)) (a : ℕ) : List (ℕ × ℕ) → List ℕ → ℕ → Bool
  | [], _, _ => false
  | (b, sb) :: r, acc, Ap =>
    (st (Nat.lor Ap sb) fun Ao =>
      tryZ J MJ tp rc d pr pp all a b (Nat.land a b) Ao (rapp acc (firsts r)) ||
      tryZ J MJ tp rc d pr pp all a b (Nat.lor a b) Ao (rapp acc (firsts r))) ||
    st (Nat.lor Ap b) fun Ap' => loopB J MJ tp rc d pr pp all a r (b :: acc) Ap'

def loopA (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ)
    (all : List (ℕ × ℕ)) : List (ℕ × ℕ) → List ℕ → ℕ → Bool
  | [], _, _ => false
  | (a, _) :: r, pre, Ap =>
    loopB J MJ tp rc d pr pp all a r pre Ap ||
    st (Nat.lor Ap a) fun Ap' => loopA J MJ tp rc d pr pp all r (a :: pre) Ap'

def isG (G : ℕ) : List (ℕ × ℕ) → Bool
  | [(v, _)] => Nat.beq v G
  | _ => false

def srch (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (G : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, vs => mkS vs fun _ zs => isG G zs
  | f + 1, d, pr, pp, vs => st d fun d => mkS vs fun _ zs => isG G zs ||
      loopA J MJ tp (srch J MJ tp G f) d pr pp zs zs [] 0

def enter (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (G K n : ℕ) (vs : List ℕ) : Bool :=
  Nat.ble n (Nat.succ K) && st (Nat.sub (Nat.succ K) n) fun d =>
    cov MJ (orS vs) && (tp d vs && srch J MJ tp G K d 0 0 vs)

def tops (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (G K : ℕ) : List ℕ → List ℕ → ℕ → Bool
  | [], c, n => enter J MJ tp G K n c
  | a :: t, c, n => tops J MJ tp G K t c n || st a fun a' => tops J MJ tp G K t (a' :: c) (Nat.succ n)

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl

theorem tops_cons {J MJ G K a : ℕ} {tp : ℕ → List ℕ → Bool} {t c : List ℕ} {n : ℕ}
    (h0 : tops J MJ tp G K t c n = false) (h1 : tops J MJ tp G K t (a :: c) (Nat.succ n) = false) :
    tops J MJ tp G K (a :: t) c n = false := by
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

structure Par (J NZ MJ MQ Q : ℕ) : Prop where
  hQ : J + J ≤ Q
  hMJ : ∀ i, MJ.testBit i = decide (i < J)
  hMQ : ∀ i, MQ.testBit i = decide (i < Q)

structure ParT (NZ RS MNZ : ℕ) (shP shQ : List ℕ) : Prop where
  hRS : ∀ k, RS.testBit k = true → k % NZ = 0
  hMNZ : ∀ k, MNZ.testBit k = true → k < NZ
  hshP : shP.sum < NZ
  hshQ : ∀ s ∈ shQ, NZ ∣ s

theorem xw_bit {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) (r i : ℕ) : (xw J MJ r).testBit i =
    (r.testBit i && (decide (i < J) && !r.testBit (J + i))) := by
  simp only [xw, tb_land, tb_xor, tb_shr, h.hMJ]
  cases r.testBit i <;> cases r.testBit (J + i) <;> cases decide (i < J) <;> rfl

theorem pk_hi {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) (r i : ℕ) :
    (pk J MJ r).testBit (J + i) = r.testBit i := by
  have h1 : ¬ J + i < J := by omega
  have h3 : J ≤ J + i := by omega
  have h4 : J + i - J = i := by omega
  simp only [pk, tb_lor, tb_shl, xw_bit h, decide_eq_false h1, decide_eq_true h3, h4]
  cases r.testBit i <;> cases r.testBit (J + i) <;> rfl

theorem pk_lo {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) (r c : ℕ) (hc : c < J) :
    (pk J MJ r).testBit c = (r.testBit c && !r.testBit (J + c)) := by
  have h1 : ¬ J ≤ c := by omega
  simp only [pk, tb_lor, tb_shl, xw_bit h, decide_eq_false h1, decide_eq_true hc]
  cases r.testBit c <;> cases r.testBit (J + c) <;> rfl

theorem pk_shr {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) (r : ℕ) : Nat.shiftRight (pk J MJ r) J = r :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_shr, pk_hi h]

theorem pk_inj {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) {a b : ℕ} (e : pk J MJ a = pk J MJ b) : a = b := by
  rw [← pk_shr h a, ← pk_shr h b, e]

theorem pk_land {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) (a b : ℕ) :
    Nat.shiftRight (Nat.land (pk J MJ a) (pk J MJ b)) J = Nat.land a b :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_shr, tb_land, pk_hi h, pk_hi h, tb_land]

theorem pk_lor {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) (a b : ℕ) :
    Nat.shiftRight (Nat.lor (pk J MJ a) (pk J MJ b)) J = Nat.lor a b :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_shr, tb_lor, pk_hi h, pk_hi h, tb_lor]

theorem pk_zero {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) : pk J MJ 0 = 0 :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [pk, tb_lor, tb_shl, xw_bit h, Nat.zero_testBit, Bool.false_and, Bool.and_false, Bool.or_false]

def Der (av : Finset ℕ) (z : ℕ) : Prop :=
  ∃ a ∈ av, ∃ b ∈ av, z = Nat.land a b ∨ z = Nat.lor a b

def Steps : Finset ℕ → List ℕ → Prop
  | _, [] => True
  | av, z :: zs => Der av z ∧ Steps (insert z av) zs

def Live (G : ℕ) : Finset ℕ → Finset ℕ → List ℕ → Prop
  | _, s, [] => s = {G}
  | av, s, z :: zs => s ⊆ av ∧ z ∉ s ∧
      ∃ a b, ∃ rest : Finset ℕ, s = insert a (insert b rest) ∧ (z = Nat.land a b ∨ z = Nat.lor a b) ∧
          Live G (insert z av) (insert z rest) zs

def OrdP : Finset ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | av, prev, z :: zs => (Der av z → prev ≤ z) ∧ OrdP (insert prev av) z zs

def wt : List ℕ → ℕ
  | [] => 0
  | z :: zs => z * (zs.length + 1) + wt zs

theorem Der.mono {av av' : Finset ℕ} {z : ℕ} (hs : av ⊆ av') (d : Der av z) : Der av' z := by
  obtain ⟨a, ha, b, hb, e⟩ := d
  exact ⟨a, hs ha, b, hs hb, e⟩

theorem steps_mono : ∀ (zs : List ℕ) {av av' : Finset ℕ}, av ⊆ av' → Steps av zs → Steps av' zs
  | [], _, _, _, _ => trivial
  | z :: zs, _, _, hs, hst => ⟨hst.1.mono hs, steps_mono zs (Finset.insert_subset_insert z hs) hst.2⟩

theorem steps_append : ∀ (p q : List ℕ) (av : Finset ℕ),
    Steps av (p ++ q) ↔ Steps av p ∧ Steps (av ∪ p.toFinset) q
  | [], q, av => by simp [Steps]
  | z :: p, q, av => by
    have e : av ∪ (z :: p).toFinset = insert z av ∪ p.toFinset := by
      ext x; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
    simp only [List.cons_append, Steps, steps_append p q (insert z av), e, and_assoc]

theorem live_steps {G : ℕ} : ∀ (zs : List ℕ) (av' s av : Finset ℕ), Live G av' s zs → s ⊆ av →
    Steps av zs ∧ G ∈ av ∪ zs.toFinset
  | [], _, s, av, hl, hs => by
    change s = {G} at hl
    subst hl
    exact ⟨trivial, Finset.mem_union_left _ (hs (Finset.mem_singleton_self G))⟩
  | z :: zs, av', s, av, hl, hs => by
    obtain ⟨_, _, a, b, rest, rfl, hz, tail⟩ := hl
    have ha : a ∈ av := hs (Finset.mem_insert_self _ _)
    have hb : b ∈ av := hs (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hr : insert z rest ⊆ insert z av :=
      Finset.insert_subset_insert z (fun x hx => hs (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
    obtain ⟨h1, h2⟩ := live_steps zs _ _ _ tail hr
    refine ⟨⟨⟨a, ha, b, hb, hz⟩, h1⟩, ?_⟩
    simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at h2 ⊢; tauto

theorem compress {G : ℕ} (av0 : Finset ℕ) (zs : List ℕ) (hsteps : Steps av0 zs) (hG : G ∈ av0 ∪ zs.toFinset)
    (hmin : ∀ zs' : List ℕ, Steps av0 zs' → G ∈ av0 ∪ zs'.toFinset → zs.length ≤ zs'.length) :
    ∀ (q p : List ℕ), zs = p ++ q → ∃ s, s ⊆ av0 ∪ p.toFinset ∧ Live G (av0 ∪ p.toFinset) s q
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
    have short : Steps (av0 ∪ p.toFinset) q → G ∈ (av0 ∪ p.toFinset) ∪ q.toFinset → False := by
      intro hq' hg'
      have h1 : Steps av0 (p ++ q) := (steps_append p q av0).mpr ⟨hp, hq'⟩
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
      obtain ⟨a, ha, b, hb, hz⟩ := hd
      refine ⟨insert a (insert b (t.erase z)), Finset.insert_subset ha (Finset.insert_subset hb hrest), ?_⟩
      refine ⟨Finset.insert_subset ha (Finset.insert_subset hb hrest),
        fun hm => hzA (Finset.insert_subset ha (Finset.insert_subset hb hrest) hm),
        a, b, t.erase z, rfl, hz, ?_⟩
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

theorem steps_swap (p q : List ℕ) (z z' : ℕ) (av : Finset ℕ) (hst : Steps av (p ++ z :: z' :: q))
    (hd : Der (av ∪ p.toFinset) z') : Steps av (p ++ z' :: z :: q) := by
  rw [steps_append] at hst ⊢
  obtain ⟨hp, hz, _, hq⟩ := hst
  refine ⟨hp, hd, hz.mono (Finset.subset_insert _ _), ?_⟩
  rw [Finset.insert_comm]; exact hq

theorem exists_min {G : ℕ} (av0 : Finset ℕ) (zs0 : List ℕ) (h0 : Steps av0 zs0)
    (hG0 : G ∈ av0 ∪ zs0.toFinset) :
    ∃ zs : List ℕ, zs.length ≤ zs0.length ∧ Steps av0 zs ∧ G ∈ av0 ∪ zs.toFinset ∧
      (∀ zs' : List ℕ, Steps av0 zs' → G ∈ av0 ∪ zs'.toFinset → zs.length ≤ zs'.length) ∧
      (∀ (p q : List ℕ) (z z' : ℕ), zs = p ++ z :: z' :: q → Der (av0 ∪ p.toFinset) z' → z ≤ z') := by
  have wf := (wellFounded_lt : WellFounded (fun a b : ℕ => a < b))
  have hne : {m : ℕ | ∃ zs : List ℕ, zs.length = m ∧ Steps av0 zs ∧ G ∈ av0 ∪ zs.toFinset}.Nonempty :=
    ⟨zs0.length, zs0, rfl, h0, hG0⟩
  obtain ⟨m0, ⟨zs1, hl1, hs1, hg1⟩, hm0⟩ := wf.has_min _ hne
  have hne2 : {w : ℕ | ∃ zs : List ℕ, zs.length = m0 ∧ Steps av0 zs ∧ G ∈ av0 ∪ zs.toFinset ∧ wt zs = w}.Nonempty :=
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

theorem ordP_of (av0 : Finset ℕ) (zs : List ℕ)
    (hord : ∀ (p q : List ℕ) (z z' : ℕ), zs = p ++ z :: z' :: q → Der (av0 ∪ p.toFinset) z' → z ≤ z') :
    ∀ (q p : List ℕ) (prev : ℕ), zs = p ++ prev :: q → OrdP (av0 ∪ p.toFinset) prev q
  | [], _, _, _ => trivial
  | z :: q, p, prev, e => by
    refine ⟨fun hd => hord p q prev z e hd, ?_⟩
    have e' : zs = (p ++ [prev]) ++ z :: q := by rw [e]; simp
    have hA : av0 ∪ (p ++ [prev]).toFinset = insert prev (av0 ∪ p.toFinset) := by
      ext x; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, insert_empty_eq]; tauto
    rw [← hA]
    exact ordP_of av0 zs hord q (p ++ [prev]) z e'

theorem ordP_start (av0 : Finset ℕ) (h0 : (0 : ℕ) ∈ av0) (zs : List ℕ)
    (hord : ∀ (p q : List ℕ) (z z' : ℕ), zs = p ++ z :: z' :: q → Der (av0 ∪ p.toFinset) z' → z ≤ z') :
    OrdP av0 0 zs := by
  cases zs with
  | nil => trivial
  | cons z q =>
    refine ⟨fun _ => Nat.zero_le _, ?_⟩
    rw [Finset.insert_eq_of_mem h0]
    have := ordP_of av0 (z :: q) hord q [] z rfl
    simpa using this

def Sp (J w c : ℕ) : Prop := w.testBit c = true ∧ w.testBit (J + c) = false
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

theorem sub_land {m a b : ℕ} (ha : Sub m a) : Sub m (Nat.land a b) := by
  intro i hi
  rw [tb_land, Bool.and_eq_true] at hi
  exact ha i hi.1

theorem sub_lor {m a b : ℕ} (ha : Sub m a) (hb : Sub m b) : Sub m (Nat.lor a b) := by
  intro i hi
  rw [tb_lor, Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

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
theorem land_self' (a : ℕ) : Nat.land a a = a :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_land, Bool.and_self]
theorem lor_self' (a : ℕ) : Nat.lor a a = a :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Bool.or_self]
theorem land_comm' (a b : ℕ) : Nat.land a b = Nat.land b a :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_land, tb_land, Bool.and_comm]
theorem lor_comm' (a b : ℕ) : Nat.lor a b = Nat.lor b a :=
  Nat.eq_of_testBit_eq fun i => by rw [tb_lor, tb_lor, Bool.or_comm]

theorem live_card {G : ℕ} : ∀ (zs : List ℕ) (av s : Finset ℕ), Live G av s zs → s.card ≤ zs.length + 1
  | [], _, s, hl => by
    change s = {G} at hl
    subst hl
    simp
  | z :: zs, av, s, hl => by
    obtain ⟨_, hzs, a, b, rest, rfl, _, tail⟩ := hl
    have hzr : z ∉ rest := fun hm => hzs (by simp [hm])
    have ih := live_card zs _ _ tail
    rw [Finset.card_insert_of_notMem hzr] at ih
    have h1 := Finset.card_insert_le a (insert b rest)
    have h2 := Finset.card_insert_le b rest
    simp only [List.length_cons]
    omega

theorem live_nc {MQ G : ℕ} (hG0 : G ≠ 0) (hGQ : G ≠ MQ) : ∀ (zs : List ℕ) (av s : Finset ℕ), Live G av s zs →
    (∀ w ∈ s, Sub MQ w) → 0 ∉ s ∧ MQ ∉ s
  | [], _, s, hl, _ => by
    change s = {G} at hl
    subst hl
    simp only [Finset.mem_singleton]
    exact ⟨fun e => hG0 e.symm, fun e => hGQ e.symm⟩
  | z :: zs, av, s, hl, hsub => by
    obtain ⟨_, hzs, a, b, rest, rfl, hz, tail⟩ := hl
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

theorem live_sp {J G : ℕ} (hG : ∀ c < J, Sp J G c) :
    ∀ (zs : List ℕ) (av s : Finset ℕ), Live G av s zs → ∀ c < J, ∃ w ∈ s, Sp J w c
  | [], _, s, hl, c, hc => by
    change s = {G} at hl
    subst hl
    exact ⟨G, Finset.mem_singleton_self G, hG c hc⟩
  | z :: zs, av, s, hl, c, hc => by
    obtain ⟨_, hzs, a, b, rest, rfl, hz, tail⟩ := hl
    obtain ⟨w, hw, hsp⟩ := live_sp hG zs _ _ tail c hc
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

def WF (J NZ w : ℕ) : Prop :=
  (∀ c < J, w.testBit c = w.testBit (c / NZ * NZ)) ∧ (∀ c < J, w.testBit (J + c) = w.testBit (J + c % NZ))

theorem wf_land {J NZ a b : ℕ} (ha : WF J NZ a) (hb : WF J NZ b) : WF J NZ (Nat.land a b) :=
  ⟨fun c hc => by rw [tb_land, tb_land, ha.1 c hc, hb.1 c hc],
   fun c hc => by rw [tb_land, tb_land, ha.2 c hc, hb.2 c hc]⟩

theorem wf_lor {J NZ a b : ℕ} (ha : WF J NZ a) (hb : WF J NZ b) : WF J NZ (Nat.lor a b) :=
  ⟨fun c hc => by rw [tb_lor, tb_lor, ha.1 c hc, hb.1 c hc],
   fun c hc => by rw [tb_lor, tb_lor, ha.2 c hc, hb.2 c hc]⟩

theorem route {J NZ z a b : ℕ} (hz : z = Nat.land a b ∨ z = Nat.lor a b) (ha : WF J NZ a) :
    ∃ (ra rp rq rp' rq' : ℕ → Bool),
      (∀ c < J, Sp J z c → ra c = true → Sp J a c ∧ rp (c / NZ) = true ∧ rq (c % NZ) = true) ∧
      (∀ c < J, Sp J z c → ra c = false → Sp J b c ∧ rp' (c / NZ) = true ∧ rq' (c % NZ) = true) ∧
      (∀ i j, ¬(rp i = true ∧ rq j = true ∧ rp' i = true ∧ rq' j = true)) := by
  rcases hz with hz | hz
  · refine ⟨fun c => !a.testBit (J + c), fun _ => true, fun j => !a.testBit (J + j), fun _ => true,
      fun j => a.testBit (J + j), ?_, ?_, ?_⟩
    · intro c hc hsp hr
      have e := ha.2 c hc
      have hr' : (!a.testBit (J + c)) = true := hr
      unfold Sp at hsp ⊢
      rw [hz, tb_land, tb_land] at hsp
      refine ⟨?_, rfl, ?_⟩
      · revert hsp hr'
        cases a.testBit c <;> cases a.testBit (J + c) <;> cases b.testBit c <;> cases b.testBit (J + c) <;> decide
      · show (!a.testBit (J + c % NZ)) = true
        rw [← e]; exact hr'
    · intro c hc hsp hr
      have e := ha.2 c hc
      have hr' : (!a.testBit (J + c)) = false := hr
      unfold Sp at hsp ⊢
      rw [hz, tb_land, tb_land] at hsp
      refine ⟨?_, rfl, ?_⟩
      · revert hsp hr'
        cases a.testBit c <;> cases a.testBit (J + c) <;> cases b.testBit c <;> cases b.testBit (J + c) <;> decide
      · show a.testBit (J + c % NZ) = true
        rw [← e]
        revert hr'
        cases a.testBit (J + c) <;> decide
    · intro i j hh
      have h2 : (!a.testBit (J + j)) = true := hh.2.1
      have h4 : a.testBit (J + j) = true := hh.2.2.2
      rw [h4] at h2
      exact absurd h2 (by decide)
  · refine ⟨fun c => a.testBit c, fun i => a.testBit (i * NZ), fun _ => true, fun i => !a.testBit (i * NZ),
      fun _ => true, ?_, ?_, ?_⟩
    · intro c hc hsp hr
      have e := ha.1 c hc
      have hr' : a.testBit c = true := hr
      unfold Sp at hsp ⊢
      rw [hz, tb_lor, tb_lor] at hsp
      refine ⟨?_, ?_, rfl⟩
      · revert hsp hr'
        cases a.testBit c <;> cases a.testBit (J + c) <;> cases b.testBit c <;> cases b.testBit (J + c) <;> decide
      · show a.testBit (c / NZ * NZ) = true
        rw [← e]; exact hr'
    · intro c hc hsp hr
      have e := ha.1 c hc
      have hr' : a.testBit c = false := hr
      unfold Sp at hsp ⊢
      rw [hz, tb_lor, tb_lor] at hsp
      refine ⟨?_, ?_, rfl⟩
      · revert hsp hr'
        cases a.testBit c <;> cases a.testBit (J + c) <;> cases b.testBit c <;> cases b.testBit (J + c) <;> decide
      · show (!a.testBit (c / NZ * NZ)) = true
        rw [← e, hr']; rfl
    · intro i j hh
      have h1 : a.testBit (i * NZ) = true := hh.1
      have h3 : (!a.testBit (i * NZ)) = true := hh.2.2.1
      rw [h1] at h3
      exact absurd h3 (by decide)

theorem own_classes {J NZ G : ℕ} (hG : ∀ c < J, Sp J G c) :
    ∀ (zs : List ℕ) (av s : Finset ℕ), Live G av s zs → (∀ w ∈ s, WF J NZ w) →
    ∃ (o cl : ℕ → ℕ) (PR QR : ℕ → ℕ → Prop),
      (∀ c < J, o c ∈ s ∧ Sp J (o c) c ∧ PR (o c) (c / NZ) ∧ QR (o c) (c % NZ)) ∧
      (∀ w ∈ s, ∀ w' ∈ s, w ≠ w' → cl w = cl w' → ∀ i j, ¬(PR w i ∧ QR w j ∧ PR w' i ∧ QR w' j)) ∧
      (∀ w ∈ s, cl w + s.card ≤ zs.length + 1)
  | [], _, s, hl, _ => by
    change s = {G} at hl
    subst hl
    refine ⟨fun _ => G, fun _ => 0, fun _ _ => True, fun _ _ => True, ?_, ?_, ?_⟩
    · intro c hc
      exact ⟨Finset.mem_singleton_self G, hG c hc, trivial, trivial⟩
    · intro w hw w' hw' hne
      rw [Finset.mem_singleton] at hw hw'
      exact absurd (hw.trans hw'.symm) hne
    · intro w _
      simp
  | z :: zs, av, s, hl, hwf => by
    obtain ⟨_, hzs, a, b, rest, rfl, hz, tail⟩ := hl
    have hwa : WF J NZ a := hwf a (Finset.mem_insert_self _ _)
    have hwb : WF J NZ b := hwf b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hwz : WF J NZ z := by
      rcases hz with hz | hz
      · rw [hz]; exact wf_land hwa hwb
      · rw [hz]; exact wf_lor hwa hwb
    have hzr : z ∉ rest := fun hm => hzs (by simp [hm])
    have hab : a ≠ b := by
      intro e
      subst e
      apply hzs
      rcases hz with hz | hz
      · rw [hz, land_self']; simp
      · rw [hz, lor_self']; simp
    have hba : b ≠ a := fun e => hab e.symm
    have hwf' : ∀ w ∈ insert z rest, WF J NZ w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with e | hw
      · rw [e]; exact hwz
      · exact hwf w (by simp [hw])
    obtain ⟨o', cl', PR', QR', ho, hdis, hlab⟩ := own_classes hG zs _ _ tail hwf'
    obtain ⟨ra, rp, rq, rp', rq', hr1, hr2, hr3⟩ := route hz hwa
    have hcz : (insert z rest).card = rest.card + 1 := Finset.card_insert_of_notMem hzr
    have hc1 := live_card zs _ _ tail
    obtain ⟨k, hkdef⟩ : ∃ k, k + rest.card = zs.length := ⟨zs.length - rest.card, by omega⟩
    have hk : ∀ u ∈ insert z rest, cl' u ≤ k := by
      intro u hu
      have := hlab u hu
      omega
    have hkz : cl' z ≤ k := hk z (Finset.mem_insert_self _ _)
    have hkr : ∀ u ∈ rest, cl' u ≤ k := fun u hu => hk u (Finset.mem_insert_of_mem hu)
    have hcs : (insert a (insert b rest)).card + (if a ∈ rest then 1 else 0) + (if b ∈ rest then 1 else 0) =
        rest.card + 2 := by
      by_cases ha : a ∈ rest
      · by_cases hb : b ∈ rest
        · rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha, if_pos ha, if_pos hb]
        · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha), Finset.card_insert_of_notMem hb,
            if_pos ha, if_neg hb]
      · by_cases hb : b ∈ rest
        · rw [Finset.insert_eq_of_mem hb, Finset.card_insert_of_notMem ha, if_pos hb, if_neg ha]
        · have hab' : a ∉ insert b rest := fun hm => (Finset.mem_insert.mp hm).elim hab ha
          rw [Finset.card_insert_of_notMem hab', Finset.card_insert_of_notMem hb, if_neg ha, if_neg hb]
    obtain ⟨o, hoZ1, hoZ0, hoO⟩ : ∃ o : ℕ → ℕ,
        (∀ c, o' c = z → ra c = true → o c = a) ∧ (∀ c, o' c = z → ra c = false → o c = b) ∧
        (∀ c, o' c ≠ z → o c = o' c) :=
      ⟨fun c => if o' c = z then (if ra c = true then a else b) else o' c,
        fun c h1 h2 => by simp [h1, h2], fun c h1 h2 => by simp [h1, h2], fun c h1 => by simp [h1]⟩
    obtain ⟨cl, hclA, hclB, hclO⟩ : ∃ cl : ℕ → ℕ,
        cl a = (if a ∈ rest then k + 1 else cl' z) ∧
        cl b = (if b ∈ rest then k + 1 + (if a ∈ rest then 1 else 0) else cl' z) ∧
        (∀ u, u ≠ a → u ≠ b → cl u = cl' u) :=
      ⟨fun w => if w = a then (if a ∈ rest then k + 1 else cl' z)
          else if w = b then (if b ∈ rest then k + 1 + (if a ∈ rest then 1 else 0) else cl' z) else cl' w,
        by simp, by simp [hba], fun u h1 h2 => by simp [h1, h2]⟩
    obtain ⟨PR, hPA, hPB, hPO⟩ : ∃ PR : ℕ → ℕ → Prop,
        (∀ i, PR a i ↔ (a ∈ rest ∨ (PR' z i ∧ rp i = true))) ∧
        (∀ i, PR b i ↔ (b ∈ rest ∨ (PR' z i ∧ rp' i = true))) ∧
        (∀ u, u ≠ a → u ≠ b → ∀ i, (PR u i ↔ PR' u i)) :=
      ⟨fun w i => if w = a then (a ∈ rest ∨ (PR' z i ∧ rp i = true))
          else if w = b then (b ∈ rest ∨ (PR' z i ∧ rp' i = true)) else PR' w i,
        fun i => by simp, fun i => by simp [hba], fun u h1 h2 i => by simp [h1, h2]⟩
    obtain ⟨QR, hQA, hQB, hQO⟩ : ∃ QR : ℕ → ℕ → Prop,
        (∀ i, QR a i ↔ (a ∈ rest ∨ (QR' z i ∧ rq i = true))) ∧
        (∀ i, QR b i ↔ (b ∈ rest ∨ (QR' z i ∧ rq' i = true))) ∧
        (∀ u, u ≠ a → u ≠ b → ∀ i, (QR u i ↔ QR' u i)) :=
      ⟨fun w i => if w = a then (a ∈ rest ∨ (QR' z i ∧ rq i = true))
          else if w = b then (b ∈ rest ∨ (QR' z i ∧ rq' i = true)) else QR' w i,
        fun i => by simp, fun i => by simp [hba], fun u h1 h2 i => by simp [h1, h2]⟩
    have other : ∀ u ∈ insert a (insert b rest), u ≠ a → u ≠ b → u ∈ rest := by
      intro u hu h1 h2
      rcases Finset.mem_insert.mp hu with e | hu
      · exact absurd e h1
      · exact (Finset.mem_insert.mp hu).resolve_left h2
    have descA : ∀ i j, PR a i → QR a j →
        (a ∈ rest ∧ cl a = k + 1) ∨ (a ∉ rest ∧ cl a = cl' z ∧ PR' z i ∧ QR' z j ∧ rp i = true ∧ rq j = true) := by
      intro i j h1 h2
      by_cases ha : a ∈ rest
      · exact Or.inl ⟨ha, by rw [hclA, if_pos ha]⟩
      · have h1' := ((hPA i).mp h1).resolve_left ha
        have h2' := ((hQA j).mp h2).resolve_left ha
        exact Or.inr ⟨ha, by rw [hclA, if_neg ha], h1'.1, h2'.1, h1'.2, h2'.2⟩
    have descB : ∀ i j, PR b i → QR b j →
        (b ∈ rest ∧ k + 1 ≤ cl b ∧ (a ∈ rest → cl b = k + 2)) ∨
        (b ∉ rest ∧ cl b = cl' z ∧ PR' z i ∧ QR' z j ∧ rp' i = true ∧ rq' j = true) := by
      intro i j h1 h2
      by_cases hb : b ∈ rest
      · refine Or.inl ⟨hb, ?_, ?_⟩
        · rw [hclB, if_pos hb]; omega
        · intro ha; rw [hclB, if_pos hb, if_pos ha]
      · have h1' := ((hPB i).mp h1).resolve_left hb
        have h2' := ((hQB j).mp h2).resolve_left hb
        exact Or.inr ⟨hb, by rw [hclB, if_neg hb], h1'.1, h2'.1, h1'.2, h2'.2⟩
    have zold : ∀ u ∈ rest, z ≠ u := fun u hu e => hzr (e ▸ hu)
    have oldz : ∀ u ∈ rest, cl' z = cl' u → ∀ i j, PR' z i → QR' z j → PR' u i → QR' u j → False :=
      fun u hu e i j h1 h2 h3 h4 =>
        hdis z (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu) (zold u hu) e i j ⟨h1, h2, h3, h4⟩
    refine ⟨o, cl, PR, QR, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨hmem, hsp, hP, hQ⟩ := ho c hc
      by_cases hoz : o' c = z
      · rw [hoz] at hsp hP hQ
        cases hra : ra c
        · obtain ⟨hsb, hp', hq'⟩ := hr2 c hc hsp hra
          rw [hoZ0 c hoz hra]
          exact ⟨by simp, hsb, (hPB _).mpr (Or.inr ⟨hP, hp'⟩), (hQB _).mpr (Or.inr ⟨hQ, hq'⟩)⟩
        · obtain ⟨hsa, hp, hq⟩ := hr1 c hc hsp hra
          rw [hoZ1 c hoz hra]
          exact ⟨by simp, hsa, (hPA _).mpr (Or.inr ⟨hP, hp⟩), (hQA _).mpr (Or.inr ⟨hQ, hq⟩)⟩
      · have hwr : o' c ∈ rest := (Finset.mem_insert.mp hmem).resolve_left hoz
        rw [hoO c hoz]
        refine ⟨by simp [hwr], hsp, ?_, ?_⟩
        · by_cases e1 : o' c = a
          · rw [e1]; exact (hPA _).mpr (Or.inl (e1 ▸ hwr))
          · by_cases e2 : o' c = b
            · rw [e2]; exact (hPB _).mpr (Or.inl (e2 ▸ hwr))
            · exact (hPO _ e1 e2 _).mpr hP
        · by_cases e1 : o' c = a
          · rw [e1]; exact (hQA _).mpr (Or.inl (e1 ▸ hwr))
          · by_cases e2 : o' c = b
            · rw [e2]; exact (hQB _).mpr (Or.inl (e2 ▸ hwr))
            · exact (hQO _ e1 e2 _).mpr hQ
    · intro w hw w' hw' hne hcl i j hh
      obtain ⟨h1, h2, h3, h4⟩ := hh
      by_cases wa : w = a
      · subst wa
        by_cases wb' : w' = b
        · subst wb'
          rcases descA i j h1 h2 with ⟨ha, ea⟩ | ⟨ha, ea, pa, qa, ra1, ra2⟩
          · rcases descB i j h3 h4 with ⟨hb, eb, eb2⟩ | ⟨hb, eb, pb, qb, rb1, rb2⟩
            · have := eb2 ha; omega
            · omega
          · rcases descB i j h3 h4 with ⟨hb, eb, eb2⟩ | ⟨hb, eb, pb, qb, rb1, rb2⟩
            · omega
            · exact hr3 i j ⟨ra1, ra2, rb1, rb2⟩
        · have hne' : w' ≠ w := fun e => hne e.symm
          have hr' := other w' hw' hne' wb'
          have ec := hclO w' hne' wb'
          have hkw := hkr w' hr'
          rcases descA i j h1 h2 with ⟨ha, ea⟩ | ⟨ha, ea, pa, qa, ra1, ra2⟩
          · omega
          · exact oldz w' hr' (by omega) i j pa qa ((hPO w' hne' wb' i).mp h3) ((hQO w' hne' wb' j).mp h4)
      · by_cases wb : w = b
        · subst wb
          by_cases wa' : w' = a
          · subst wa'
            rcases descA i j h3 h4 with ⟨ha, ea⟩ | ⟨ha, ea, pa, qa, ra1, ra2⟩
            · rcases descB i j h1 h2 with ⟨hb, eb, eb2⟩ | ⟨hb, eb, pb, qb, rb1, rb2⟩
              · have := eb2 ha; omega
              · omega
            · rcases descB i j h1 h2 with ⟨hb, eb, eb2⟩ | ⟨hb, eb, pb, qb, rb1, rb2⟩
              · omega
              · exact hr3 i j ⟨ra1, ra2, rb1, rb2⟩
          · have hne' : w' ≠ w := fun e => hne e.symm
            have hr' := other w' hw' wa' hne'
            have ec := hclO w' wa' hne'
            have hkw := hkr w' hr'
            rcases descB i j h1 h2 with ⟨hb, eb, eb2⟩ | ⟨hb, eb, pb, qb, rb1, rb2⟩
            · omega
            · exact oldz w' hr' (by omega) i j pb qb ((hPO w' wa' hne' i).mp h3) ((hQO w' wa' hne' j).mp h4)
        · have hr := other w hw wa wb
          have ec := hclO w wa wb
          have hkw := hkr w hr
          have p1 := (hPO w wa wb i).mp h1
          have q1 := (hQO w wa wb j).mp h2
          by_cases wa' : w' = a
          · subst wa'
            rcases descA i j h3 h4 with ⟨ha, ea⟩ | ⟨ha, ea, pa, qa, ra1, ra2⟩
            · omega
            · exact oldz w hr (by omega) i j pa qa p1 q1
          · by_cases wb' : w' = b
            · subst wb'
              rcases descB i j h3 h4 with ⟨hb, eb, eb2⟩ | ⟨hb, eb, pb, qb, rb1, rb2⟩
              · omega
              · exact oldz w hr (by omega) i j pb qb p1 q1
            · have hr' := other w' hw' wa' wb'
              have ec' := hclO w' wa' wb'
              exact hdis w (Finset.mem_insert_of_mem hr) w' (Finset.mem_insert_of_mem hr') hne (by omega) i j
                ⟨p1, q1, (hPO w' wa' wb' i).mp h3, (hQO w' wa' wb' j).mp h4⟩
    · intro w hw
      simp only [List.length_cons]
      by_cases wa : w = a
      · rw [wa, hclA]
        by_cases ha : a ∈ rest <;> by_cases hb : b ∈ rest <;>
          simp only [ha, hb, ite_true, ite_false] at hcs ⊢ <;> omega
      · by_cases wb : w = b
        · rw [wb, hclB]
          by_cases ha : a ∈ rest <;> by_cases hb : b ∈ rest <;>
            simp only [ha, hb, ite_true, ite_false] at hcs ⊢ <;> omega
        · have hr := other w hw wa wb
          have hkw := hkr w hr
          rw [hclO w wa wb]
          by_cases ha : a ∈ rest <;> by_cases hb : b ∈ rest <;>
            simp only [ha, hb, ite_true, ite_false] at hcs <;> omega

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

theorem cov_iff {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) (A : ℕ) :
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

theorem cov_mono {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) {A B : ℕ}
    (hs : ∀ c, A.testBit c = true → B.testBit c = true) (hc : cov MJ A = true) : cov MJ B = true := by
  rw [cov_iff h] at hc ⊢
  exact fun c hcJ => hs c (hc c hcJ)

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

theorem cov_live {J NZ MJ MQ Q G : ℕ} (h : Par J NZ MJ MQ Q) (hG : ∀ c < J, Sp J G c)
    (zs : List ℕ) (av s : Finset ℕ) (l : List ℕ) (A : ℕ) (hl : Live G av s zs)
    (hs : l.toFinset = s) (hA : IsOr A (l.map (pk J MJ))) : cov MJ A = true := by
  rw [cov_iff h]
  intro c hc
  obtain ⟨w, hw, hsp⟩ := live_sp hG zs av s hl c hc
  rw [← hs] at hw
  exact (hA c).mpr ⟨pk J MJ w, List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩, by
    rw [pk_lo h w c hc, hsp.1, hsp.2]; rfl⟩

theorem smear_bit : ∀ (L : List ℕ) (x k : ℕ), (smear x L).testBit k = true →
    ∃ t, t ≤ L.sum ∧ x.testBit (k + t) = true
  | [], x, k, hb => ⟨0, Nat.zero_le _, hb⟩
  | s :: L, x, k, hb => by
    have hb' : (smear (Nat.lor x (Nat.shiftRight x s)) L).testBit k = true := hb
    obtain ⟨t, ht, hx⟩ := smear_bit L _ k hb'
    rw [tb_lor, tb_shr, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact ⟨t, by simp only [List.sum_cons]; omega, hx⟩
    · have e : s + (k + t) = k + (s + t) := by omega
      rw [e] at hx
      exact ⟨s + t, by simp only [List.sum_cons]; omega, hx⟩

theorem smear_dvd (NZ : ℕ) : ∀ (L : List ℕ) (x k : ℕ), (∀ s ∈ L, NZ ∣ s) → (smear x L).testBit k = true →
    ∃ t, NZ ∣ t ∧ x.testBit (k + t) = true
  | [], x, k, _, hb => ⟨0, Nat.dvd_zero _, hb⟩
  | s :: L, x, k, hd, hb => by
    have hb' : (smear (Nat.lor x (Nat.shiftRight x s)) L).testBit k = true := hb
    obtain ⟨t, ht, hx⟩ := smear_dvd NZ L _ k (fun s' hs' => hd s' (List.mem_cons.mpr (Or.inr hs'))) hb'
    rw [tb_lor, tb_shr, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact ⟨t, ht, hx⟩
    · have e : s + (k + t) = k + (s + t) := by omega
      rw [e] at hx
      exact ⟨s + t, Nat.dvd_add (hd s (List.mem_cons.mpr (Or.inl rfl))) ht, hx⟩

theorem oncS_eq (MJ : ℕ) : ∀ (t : List ℕ) (s1 s2 : ℕ) (c : ℕ → Bool), oncS MJ t s1 s2 c = c (onc MJ t s1 s2)
  | [], _, _, _ => by simp only [oncS, onc, st_eq]
  | v :: t, s1, s2, c => by simp only [oncS, onc, st_eq, oncS_eq MJ t]

theorem onc_bit {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) : ∀ (t : List ℕ) (s1 s2 c : ℕ),
    (onc MJ t s1 s2).testBit c = true →
    c < J ∧ s2.testBit c = false ∧ (∀ v ∈ t, v.testBit c = true → s1.testBit c = false) ∧
      t.Pairwise (fun v v' => ¬(v.testBit c = true ∧ v'.testBit c = true))
  | [], s1, s2, c, hb => by
    have hb' : ((s1.testBit c ^^ (s1.testBit c && s2.testBit c)) && decide (c < J)) = true := by
      have h1 : (Nat.land (Nat.xor s1 (Nat.land s1 s2)) MJ).testBit c = true := hb
      rw [tb_land, tb_xor, tb_land, h.hMJ] at h1
      exact h1
    by_cases hc : c < J
    · refine ⟨hc, ?_, ?_, List.Pairwise.nil⟩
      · revert hb'
        cases s1.testBit c <;> cases s2.testBit c <;> simp
      · intro v hv
        cases hv
    · rw [decide_eq_false hc, Bool.and_false] at hb'
      cases hb'
  | v :: t, s1, s2, c, hb => by
    have hb' : (onc MJ t (Nat.lor s1 v) (Nat.lor s2 (Nat.land s1 v))).testBit c = true := hb
    obtain ⟨hc, h2, h3, h4⟩ := onc_bit h t _ _ c hb'
    rw [tb_lor, tb_land, Bool.or_eq_false_iff] at h2
    refine ⟨hc, h2.1, ?_, List.pairwise_cons.mpr ⟨?_, h4⟩⟩
    · intro u hu hub
      rcases List.mem_cons.mp hu with e | hu
      · have h5 := h2.2
        rw [e] at hub
        rw [hub, Bool.and_true] at h5
        exact h5
      · have h5 := h3 u hu hub
        rw [tb_lor, Bool.or_eq_false_iff] at h5
        exact h5.1
    · intro u hu hboth
      have h5 := h3 u hu hboth.2
      rw [tb_lor, Bool.or_eq_false_iff] at h5
      rw [hboth.1] at h5
      exact Bool.noConfusion h5.2

theorem pw_get {R : ℕ → ℕ → Prop} (hR : ∀ a b, R a b → R b a) : ∀ l : List ℕ, l.Pairwise R →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, a, ha, _, _, _ => by cases ha
  | x :: t, hp, a, ha, b, hb, hne => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with e | ha' <;> rcases List.mem_cons.mp hb with e' | hb'
    · exact absurd (e.trans e'.symm) hne
    · rw [e]; exact hp.1 b hb'
    · rw [e']; exact hR _ _ (hp.1 a ha')
    · exact pw_get hR t hp.2 a ha' b hb' hne

theorem compat_true (P Q : ℕ) : ∀ c : List (ℕ × ℕ),
    (∀ pq ∈ c, (Nat.beq (Nat.land P pq.1) 0 || Nat.beq (Nat.land Q pq.2) 0) = true) → compat P Q c = true
  | [], _ => rfl
  | (P', Q') :: t, hh => by
    have h1 := hh (P', Q') (List.mem_cons.mpr (Or.inl rfl))
    have h2 := compat_true P Q t (fun pq hpq => hh pq (List.mem_cons.mpr (Or.inr hpq)))
    show ((Nat.beq (Nat.land P P') 0 || Nat.beq (Nat.land Q Q') 0) && compat P Q t) = true
    rw [h1, h2]; rfl

theorem fit_true (two : Bool) (once RS MNZ : ℕ) (shP shQ : List ℕ) (lab : ℕ → ℕ) (L : List ℕ)
    (hlab : ∀ v ∈ L, lab v = 0 ∨ (two = true ∧ lab v = 1))
    (hconf : ∀ v ∈ L, ∀ v' ∈ L, v ≠ v' → lab v = lab v' →
      (Nat.beq (Nat.land (Nat.land (smear (Nat.land v once) shP) RS) (Nat.land (smear (Nat.land v' once) shP) RS)) 0 ||
       Nat.beq (Nat.land (Nat.land (smear (Nat.land v once) shQ) MNZ) (Nat.land (smear (Nat.land v' once) shQ) MNZ)) 0) =
        true) :
    ∀ (r : List ℕ) (c0 c1 : List (ℕ × ℕ)), r.Nodup → (∀ v ∈ r, v ∈ L) →
    (∀ pq ∈ c0, ∃ v ∈ L, v ∉ r ∧ lab v = 0 ∧
      pq = (Nat.land (smear (Nat.land v once) shP) RS, Nat.land (smear (Nat.land v once) shQ) MNZ)) →
    (∀ pq ∈ c1, ∃ v ∈ L, v ∉ r ∧ lab v = 1 ∧
      pq = (Nat.land (smear (Nat.land v once) shP) RS, Nat.land (smear (Nat.land v once) shQ) MNZ)) →
    fit two once RS MNZ shP shQ r c0 c1 = true
  | [], _, _, _, _, _, _ => rfl
  | v :: r, c0, c1, hnd, hsub, h0, h1 => by
    have hvr : v ∉ r := (List.nodup_cons.mp hnd).1
    have hndr : r.Nodup := (List.nodup_cons.mp hnd).2
    have hvL : v ∈ L := hsub v (List.mem_cons.mpr (Or.inl rfl))
    have hsubr : ∀ u ∈ r, u ∈ L := fun u hu => hsub u (List.mem_cons.mpr (Or.inr hu))
    have h0r : ∀ pq ∈ c0, ∃ u ∈ L, u ∉ r ∧ lab u = 0 ∧
        pq = (Nat.land (smear (Nat.land u once) shP) RS, Nat.land (smear (Nat.land u once) shQ) MNZ) := by
      intro pq hpq
      obtain ⟨u, hu, hur, hl, e⟩ := h0 pq hpq
      exact ⟨u, hu, fun hm => hur (List.mem_cons.mpr (Or.inr hm)), hl, e⟩
    have h1r : ∀ pq ∈ c1, ∃ u ∈ L, u ∉ r ∧ lab u = 1 ∧
        pq = (Nat.land (smear (Nat.land u once) shP) RS, Nat.land (smear (Nat.land u once) shQ) MNZ) := by
      intro pq hpq
      obtain ⟨u, hu, hur, hl, e⟩ := h1 pq hpq
      exact ⟨u, hu, fun hm => hur (List.mem_cons.mpr (Or.inr hm)), hl, e⟩
    simp only [fit, st_eq]
    cases hU : Nat.beq (Nat.land v once) 0
    · simp only [Bool.cond_false,Bool.or_eq_true, Bool.and_eq_true]
      rcases hlab v hvL with hl | ⟨ht, hl⟩
      · left
        refine ⟨compat_true _ _ c0 ?_, fit_true two once RS MNZ shP shQ lab L hlab hconf r _ c1 hndr hsubr ?_ h1r⟩
        · intro pq hpq
          obtain ⟨u, hu, hur, hlu, e⟩ := h0 pq hpq
          rw [e]
          exact hconf v hvL u hu (fun e' => hur (e' ▸ List.mem_cons.mpr (Or.inl rfl))) (by rw [hl, hlu])
        · intro pq hpq
          rcases List.mem_cons.mp hpq with e | hpq
          · exact ⟨v, hvL, hvr, hl, e⟩
          · exact h0r pq hpq
      · right
        refine ⟨ht, compat_true _ _ c1 ?_, fit_true two once RS MNZ shP shQ lab L hlab hconf r c0 _ hndr hsubr h0r ?_⟩
        · intro pq hpq
          obtain ⟨u, hu, hur, hlu, e⟩ := h1 pq hpq
          rw [e]
          exact hconf v hvL u hu (fun e' => hur (e' ▸ List.mem_cons.mpr (Or.inl rfl))) (by rw [hl, hlu])
        · intro pq hpq
          rcases List.mem_cons.mp hpq with e | hpq
          · exact ⟨v, hvL, hvr, hl, e⟩
          · exact h1r pq hpq
    · simp only [Bool.cond_true]
      exact fit_true two once RS MNZ shP shQ lab L hlab hconf r c0 c1 hndr hsubr h0r h1r

theorem bit_of_ne {x : ℕ} (hx : x ≠ 0) : ∃ k, x.testBit k = true := by
  by_contra hcon
  apply hx
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  cases hb : x.testBit i with
  | false => rfl
  | true => exact absurd ⟨i, hb⟩ hcon

theorem row_of {NZ k t : ℕ} (hk : k % NZ = 0) (ht : t < NZ) : (k + t) / NZ = k / NZ := by
  have h1 := Nat.div_add_mod k NZ
  rw [hk, Nat.add_zero] at h1
  have hpos : 0 < NZ := by omega
  have e : (NZ * (k / NZ) + t) / NZ = k / NZ := by
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt ht, Nat.add_zero]
  rw [h1] at e
  exact e

theorem col_of {NZ j t : ℕ} (hj : j < NZ) (ht : NZ ∣ t) : (j + t) % NZ = j := by
  obtain ⟨r, rfl⟩ := ht
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem tst_live {J NZ MJ MQ Q G RS MNZ : ℕ} {shP shQ : List ℕ} (h : Par J NZ MJ MQ Q)
    (hT : ParT NZ RS MNZ shP shQ) (hG : ∀ c < J, Sp J G c)
    (zs : List ℕ) (av s : Finset ℕ) (l : List ℕ) (f d : ℕ) (hl : Live G av s zs)
    (hwf : ∀ w ∈ s, WF J NZ w) (hnd : l.Nodup) (hs : l.toFinset = s) (hf : zs.length ≤ f)
    (hd : l.length + d = f + 1) : tst MJ RS MNZ shP shQ d (l.map (pk J MJ)) = true := by
  unfold tst
  by_cases hd2 : 2 ≤ d
  · rw [(nble_iff 2 d).mpr hd2]; rfl
  · have hb : Nat.ble 2 d = false := by
      cases hbb : Nat.ble 2 d with
      | false => rfl
      | true => exact absurd ((nble_iff 2 d).mp hbb) hd2
    rw [hb]
    simp only [Bool.cond_false,oncS_eq]
    obtain ⟨o, cl, PR, QR, ho, hdis, hlab⟩ := own_classes hG zs av s hl hwf
    have hcard : s.card = l.length := by rw [← hs]; exact List.toFinset_card_of_nodup hnd
    have hmem : ∀ w, w ∈ s ↔ w ∈ l := fun w => by rw [← hs]; exact List.mem_toFinset
    have hinj : Function.Injective (pk J MJ) := fun x y e => pk_inj h e
    have owner : ∀ w ∈ l, ∀ c, (Nat.land (pk J MJ w) (onc MJ (l.map (pk J MJ)) 0 0)).testBit c = true →
        PR w (c / NZ) ∧ QR w (c % NZ) := by
      intro w hw c hbit
      rw [tb_land, Bool.and_eq_true] at hbit
      obtain ⟨hcJ, _, _, hpw⟩ := onc_bit h _ 0 0 c hbit.2
      obtain ⟨hom, hosp, hP, hQ⟩ := ho c hcJ
      have hol : o c ∈ l := (hmem _).mp hom
      have hob : (pk J MJ (o c)).testBit c = true := by rw [pk_lo h _ c hcJ, hosp.1, hosp.2]; rfl
      have heq : o c = w := by
        by_contra hne
        have hne' : pk J MJ (o c) ≠ pk J MJ w := fun e => hne (hinj e)
        exact pw_get (fun a b hab hba => hab ⟨hba.2, hba.1⟩) _ hpw _ (List.mem_map.mpr ⟨o c, hol, rfl⟩) _
          (List.mem_map.mpr ⟨w, hw, rfl⟩) hne' ⟨hob, hbit.1⟩
      rw [heq] at hP hQ
      exact ⟨hP, hQ⟩
    have rowbit : ∀ w ∈ l, ∀ kp,
        (Nat.land (smear (Nat.land (pk J MJ w) (onc MJ (l.map (pk J MJ)) 0 0)) shP) RS).testBit kp = true →
        PR w (kp / NZ) := by
      intro w hw kp hbit
      rw [tb_land, Bool.and_eq_true] at hbit
      obtain ⟨t, ht, hx⟩ := smear_bit shP _ kp hbit.1
      have e := row_of (hT.hRS kp hbit.2) (Nat.lt_of_le_of_lt ht hT.hshP)
      rw [← e]
      exact (owner w hw _ hx).1
    have colbit : ∀ w ∈ l, ∀ kq,
        (Nat.land (smear (Nat.land (pk J MJ w) (onc MJ (l.map (pk J MJ)) 0 0)) shQ) MNZ).testBit kq = true →
        QR w kq := by
      intro w hw kq hbit
      rw [tb_land, Bool.and_eq_true] at hbit
      obtain ⟨t, ht, hx⟩ := smear_dvd NZ shQ _ kq hT.hshQ hbit.1
      have e := col_of (hT.hMNZ kq hbit.2) ht
      have := (owner w hw _ hx).2
      rw [e] at this
      exact this
    apply fit_true (Nat.beq d 1) _ RS MNZ shP shQ (fun v => cl (Nat.shiftRight v J)) (l.map (pk J MJ))
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      have h1 := hlab w ((hmem w).mpr hw)
      have e : cl (Nat.shiftRight (pk J MJ w) J) = cl w := by rw [pk_shr h]
      show cl (Nat.shiftRight (pk J MJ w) J) = 0 ∨ (Nat.beq d 1 = true ∧ cl (Nat.shiftRight (pk J MJ w) J) = 1)
      rw [e]
      by_cases h0 : cl w = 0
      · exact Or.inl h0
      · exact Or.inr ⟨(nbeq_iff d 1).mpr (by omega), by omega⟩
    · intro v hv v' hv' hne hcl
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hv'
      have hcl' : cl w = cl w' := by
        have e1 : cl (Nat.shiftRight (pk J MJ w) J) = cl (Nat.shiftRight (pk J MJ w') J) := hcl
        rw [pk_shr h, pk_shr h] at e1
        exact e1
      have hww : w ≠ w' := fun e => hne (by rw [e])
      by_contra hcon
      have hP0 : Nat.land (Nat.land (smear (Nat.land (pk J MJ w) (onc MJ (l.map (pk J MJ)) 0 0)) shP) RS)
          (Nat.land (smear (Nat.land (pk J MJ w') (onc MJ (l.map (pk J MJ)) 0 0)) shP) RS) ≠ 0 := by
        intro e
        apply hcon
        rw [e]
        rfl
      have hQ0 : Nat.land (Nat.land (smear (Nat.land (pk J MJ w) (onc MJ (l.map (pk J MJ)) 0 0)) shQ) MNZ)
          (Nat.land (smear (Nat.land (pk J MJ w') (onc MJ (l.map (pk J MJ)) 0 0)) shQ) MNZ) ≠ 0 := by
        intro e
        apply hcon
        rw [e]
        exact Bool.or_true _
      obtain ⟨kp, hkp⟩ := bit_of_ne hP0
      obtain ⟨kq, hkq⟩ := bit_of_ne hQ0
      rw [tb_land, Bool.and_eq_true] at hkp hkq
      exact hdis w ((hmem w).mpr hw) w' ((hmem w').mpr hw') hww hcl' (kp / NZ) kq
        ⟨rowbit w hw kp hkp.1, colbit w hw kq hkq.1, rowbit w' hw' kp hkp.2, colbit w' hw' kq hkq.2⟩
    · exact hnd.map hinj
    · exact fun v hv => hv
    · intro pq hpq
      cases hpq
    · intro pq hpq
      cases hpq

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

theorem tryZ_true {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) (tp : ℕ → List ℕ → Bool)
    (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ) (all : List (ℕ × ℕ))
    (a b raw Ao : ℕ) (oth : List ℕ) (zr z : ℕ) (hzr : Nat.shiftRight raw J = zr) (hz : pk J MJ zr = z)
    (hord : a = pp ∨ b = pp ∨ pr ≤ zr) (hfr : fresh z all = true)
    (hbr : (cov MJ (Nat.lor Ao z) = true ∧ tp d (z :: oth) = true ∧ rc d zr z (z :: oth) = true) ∨
      (1 ≤ d ∧ cov MJ (Nat.lor (Nat.lor Ao z) a) = true ∧ tp (d - 1) (z :: a :: oth) = true ∧
        rc (d - 1) zr z (z :: a :: oth) = true) ∨
      (1 ≤ d ∧ cov MJ (Nat.lor (Nat.lor Ao z) b) = true ∧ tp (d - 1) (z :: b :: oth) = true ∧
        rc (d - 1) zr z (z :: b :: oth) = true) ∨
      (2 ≤ d ∧ cov MJ (Nat.lor (Nat.lor (Nat.lor Ao z) a) b) = true ∧ tp (d - 2) (z :: a :: b :: oth) = true ∧
        rc (d - 2) zr z (z :: a :: b :: oth) = true)) :
    tryZ J MJ tp rc d pr pp all a b raw Ao oth = true := by
  subst hzr
  subst hz
  unfold tryZ
  simp only [st_eq]
  have ordb : (Nat.beq a pp || (Nat.beq b pp || Nat.ble pr (Nat.shiftRight raw J))) = true := by
    simp only [Bool.or_eq_true, nbeq_iff, nble_iff]
    exact hord
  rw [ordb, Bool.true_and]
  by_cases hd : d = 0
  · subst hd
    rw [(nbeq_iff 0 0).mpr rfl]
    simp only [Bool.cond_true, Bool.and_eq_true]
    rcases hbr with hb | hb | hb | hb
    · exact ⟨hb.1, hfr, hb.2.1, hb.2.2⟩
    · exact absurd hb.1 (by omega)
    · exact absurd hb.1 (by omega)
    · exact absurd hb.1 (by omega)
  · rw [cond_pos hd]
    simp only [Nat.sub_eq, Bool.and_eq_true, Bool.or_eq_true, nble_iff]
    refine ⟨?_, hfr, ?_⟩
    · rcases hbr with hb | hb | hb | hb
      · refine cov_mono h (fun c hc => ?_) hb.1
        simp only [tb_lor, Bool.or_eq_true] at hc ⊢; tauto
      · refine cov_mono h (fun c hc => ?_) hb.2.1
        simp only [tb_lor, Bool.or_eq_true] at hc ⊢; tauto
      · refine cov_mono h (fun c hc => ?_) hb.2.1
        simp only [tb_lor, Bool.or_eq_true] at hc ⊢; tauto
      · exact hb.2.1
    · rcases hbr with hb | hb | hb | hb
      · exact Or.inl hb
      · exact Or.inr (Or.inl hb.2)
      · exact Or.inr (Or.inr (Or.inl hb.2))
      · exact Or.inr (Or.inr (Or.inr ⟨hb.1, hb.2.2⟩))

theorem loopB_hit (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ)
    (all : List (ℕ × ℕ)) (a : ℕ) :
    ∀ (R1 : List ℕ) (b : ℕ) (R2 acc : List ℕ) (Ap : ℕ),
    (tryZ J MJ tp rc d pr pp all a b (Nat.land a b) (Nat.lor (R1.foldl Nat.lor Ap) (orS R2))
        (rapp (R1.reverse ++ acc) R2) = true ∨
      tryZ J MJ tp rc d pr pp all a b (Nat.lor a b) (Nat.lor (R1.foldl Nat.lor Ap) (orS R2))
        (rapp (R1.reverse ++ acc) R2) = true) →
    loopB J MJ tp rc d pr pp all a (zipS (R1 ++ b :: R2)) acc Ap = true
  | [], b, R2, acc, Ap, hh => by
    simp only [List.nil_append, zipS, loopB, st_eq, firsts_zipS, Bool.or_eq_true]
    simp only [List.foldl_nil, List.reverse_nil, List.nil_append] at hh
    exact Or.inl hh
  | r :: R1, b, R2, acc, Ap, hh => by
    simp only [List.cons_append, zipS, loopB, st_eq, Bool.or_eq_true]
    right
    apply loopB_hit J MJ tp rc d pr pp all a R1 b R2 (r :: acc) (Nat.lor Ap r)
    simpa only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using hh

theorem loopA_hit (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ)
    (all : List (ℕ × ℕ)) :
    ∀ (P0 : List ℕ) (a : ℕ) (R pre : List ℕ) (Ap : ℕ),
    loopB J MJ tp rc d pr pp all a (zipS R) (P0.reverse ++ pre) (P0.foldl Nat.lor Ap) = true →
    loopA J MJ tp rc d pr pp all (zipS (P0 ++ a :: R)) pre Ap = true
  | [], a, R, pre, Ap, hh => by
    simp only [List.nil_append, zipS, loopA, st_eq, Bool.or_eq_true]
    simp only [List.foldl_nil, List.reverse_nil, List.nil_append] at hh
    exact Or.inl hh
  | r :: P0, a, R, pre, Ap, hh => by
    simp only [List.cons_append, zipS, loopA, st_eq, Bool.or_eq_true]
    right
    apply loopA_hit J MJ tp rc d pr pp all P0 a R (r :: pre) (Nat.lor Ap r)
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

theorem bin_step {J NZ MJ MQ Q G : ℕ} (h : Par J NZ MJ MQ Q) (hG : ∀ c < J, Sp J G c)
    (tp : ℕ → List ℕ → Bool)
    (htp : ∀ (zs : List ℕ) (av s : Finset ℕ) (l : List ℕ) (f d : ℕ), Live G av s zs →
      (∀ w ∈ s, WF J NZ w) → l.Nodup → l.toFinset = s → zs.length ≤ f → l.length + d = f + 1 →
      tp d (l.map (pk J MJ)) = true)
    (z : ℕ) (zs : List ℕ) (f d prev : ℕ) (av' : Finset ℕ)
    (IH : ∀ (d : ℕ) (s : Finset ℕ) (l : List ℕ), Live G (insert z (insert prev av')) s zs →
      (∀ w ∈ s, WF J NZ w) → l.Nodup → l.toFinset = s → l.length + d = f + 1 →
      srch J MJ tp (pk J MJ G) f d z (pk J MJ z) (l.map (pk J MJ)) = true)
    (p r1 r2 : List ℕ) (a b : ℕ) (rest : Finset ℕ)
    (hnd : (p ++ a :: (r1 ++ b :: r2)).Nodup)
    (hsr : (p ++ a :: (r1 ++ b :: r2)).toFinset = insert a (insert b rest))
    (hsub : insert a (insert b rest) ⊆ insert prev av')
    (hzs : z ∉ insert a (insert b rest))
    (hz : z = Nat.land a b ∨ z = Nat.lor a b)
    (tail : Live G (insert z (insert prev av')) (insert z rest) zs)
    (hwf : ∀ w ∈ insert a (insert b rest), WF J NZ w)
    (hordz : Der av' z → prev ≤ z)
    (hf : zs.length ≤ f) (hd : (p ++ a :: (r1 ++ b :: r2)).length + d = f + 1 + 1) :
    loopA J MJ tp (srch J MJ tp (pk J MJ G) f) d prev (pk J MJ prev)
      (zipS ((p ++ a :: (r1 ++ b :: r2)).map (pk J MJ)))
      (zipS ((p ++ a :: (r1 ++ b :: r2)).map (pk J MJ))) [] 0 = true := by
  obtain ⟨hno, hao, hbo, hab, hfin⟩ := split2 hnd
  have hE : insert a (insert b (p ++ r1 ++ r2).toFinset) = insert a (insert b rest) := hfin.symm.trans hsr
  have haO : a ∉ (p ++ r1 ++ r2).toFinset := fun hm => hao (List.mem_toFinset.mp hm)
  have hbO : b ∉ (p ++ r1 ++ r2).toFinset := fun hm => hbo (List.mem_toFinset.mp hm)
  have hlen : (p ++ a :: (r1 ++ b :: r2)).length = (p ++ r1 ++ r2).length + 2 := by
    simp only [List.length_append, List.length_cons]; omega
  have hwfc : ∀ w ∈ insert z rest, WF J NZ w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with e | hw
    · rw [e]
      rcases hz with hz | hz
      · rw [hz]; exact wf_land (hwf a (by simp)) (hwf b (by simp))
      · rw [hz]; exact wf_lor (hwf a (by simp)) (hwf b (by simp))
    · exact hwf w (by simp [hw])
  have hfr : fresh (pk J MJ z) (zipS ((p ++ a :: (r1 ++ b :: r2)).map (pk J MJ))) = true := by
    apply fresh_zipS
    intro hm
    obtain ⟨w, hw, e⟩ := List.mem_map.mp hm
    rw [pk_inj h e] at hw
    exact hzs (by rw [← hsr]; exact List.mem_toFinset.mpr hw)
  have hordP : pk J MJ a = pk J MJ prev ∨ pk J MJ b = pk J MJ prev ∨ prev ≤ z := by
    by_cases ha : a = prev
    · exact Or.inl (by rw [ha])
    by_cases hb : b = prev
    · exact Or.inr (Or.inl (by rw [hb]))
    refine Or.inr (Or.inr (hordz ⟨a, ?_, b, ?_, hz⟩))
    · exact (Finset.mem_insert.mp (hsub (Finset.mem_insert_self _ _))).resolve_left ha
    · exact (Finset.mem_insert.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).resolve_left hb
  have child : ∀ (kept : List ℕ) (k A : ℕ), kept.length = k → (kept ++ (p ++ r1 ++ r2)).Nodup →
      (kept ++ (p ++ r1 ++ r2)).toFinset = rest →
      IsOr A ((z :: (kept ++ (p ++ r1 ++ r2))).map (pk J MJ)) →
      k ≤ d ∧ cov MJ A = true ∧ tp (d - k) ((z :: (kept ++ (p ++ r1 ++ r2))).map (pk J MJ)) = true ∧
        srch J MJ tp (pk J MJ G) f (d - k) z (pk J MJ z)
          ((z :: (kept ++ (p ++ r1 ++ r2))).map (pk J MJ)) = true := by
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
    exact ⟨hkd, cov_live h hG zs _ _ _ A tail hfs' hA, htp zs _ _ _ f _ tail hwfc hnd' hfs' hf hd',
      IH _ _ _ tail hwfc hnd' hfs' hd'⟩
  have hmap : (p ++ a :: (r1 ++ b :: r2)).map (pk J MJ) = p.map (pk J MJ) ++
      pk J MJ a :: (r1.map (pk J MJ) ++ pk J MJ b :: r2.map (pk J MJ)) := by
    simp only [List.map_append, List.map_cons]
  rw [hmap] at hfr ⊢
  apply loopA_hit
  apply loopB_hit
  have hoth : rapp ((r1.map (pk J MJ)).reverse ++ ((p.map (pk J MJ)).reverse ++ []))
      (r2.map (pk J MJ)) = (p ++ r1 ++ r2).map (pk J MJ) := by
    rw [rapp_eq]
    simp only [List.append_nil, List.reverse_append, List.reverse_reverse, List.map_append, List.append_assoc]
  have hAo : IsOr (Nat.lor ((r1.map (pk J MJ)).foldl Nat.lor ((p.map (pk J MJ)).foldl Nat.lor 0))
      (orS (r2.map (pk J MJ)))) ((p ++ r1 ++ r2).map (pk J MJ)) := by
    refine (isOr_append (isOr_foldl _ _ _ (isOr_foldl _ _ _ isOr_nil)) (isOr_orS _)).congr (fun v => ?_)
    simp only [List.map_append, List.mem_append, List.append_nil]; tauto
  rw [hoth]
  generalize Nat.lor ((r1.map (pk J MJ)).foldl Nat.lor ((p.map (pk J MJ)).foldl Nat.lor 0))
      (orS (r2.map (pk J MJ))) = Ao at hAo ⊢
  have hA0 := isOr_cons (pk J MJ z) hAo
  have key : (cov MJ (Nat.lor Ao (pk J MJ z)) = true ∧
        tp d (pk J MJ z :: (p ++ r1 ++ r2).map (pk J MJ)) = true ∧
        srch J MJ tp (pk J MJ G) f d z (pk J MJ z)
          (pk J MJ z :: (p ++ r1 ++ r2).map (pk J MJ)) = true) ∨
      (1 ≤ d ∧ cov MJ (Nat.lor (Nat.lor Ao (pk J MJ z)) (pk J MJ a)) = true ∧
        tp (d - 1) (pk J MJ z :: pk J MJ a :: (p ++ r1 ++ r2).map (pk J MJ)) = true ∧
        srch J MJ tp (pk J MJ G) f (d - 1) z (pk J MJ z)
          (pk J MJ z :: pk J MJ a :: (p ++ r1 ++ r2).map (pk J MJ)) = true) ∨
      (1 ≤ d ∧ cov MJ (Nat.lor (Nat.lor Ao (pk J MJ z)) (pk J MJ b)) = true ∧
        tp (d - 1) (pk J MJ z :: pk J MJ b :: (p ++ r1 ++ r2).map (pk J MJ)) = true ∧
        srch J MJ tp (pk J MJ G) f (d - 1) z (pk J MJ z)
          (pk J MJ z :: pk J MJ b :: (p ++ r1 ++ r2).map (pk J MJ)) = true) ∨
      (2 ≤ d ∧ cov MJ (Nat.lor (Nat.lor (Nat.lor Ao (pk J MJ z)) (pk J MJ a)) (pk J MJ b)) = true ∧
        tp (d - 2) (pk J MJ z :: pk J MJ a :: pk J MJ b :: (p ++ r1 ++ r2).map (pk J MJ)) = true ∧
        srch J MJ tp (pk J MJ G) f (d - 2) z (pk J MJ z)
          (pk J MJ z :: pk J MJ a :: pk J MJ b :: (p ++ r1 ++ r2).map (pk J MJ)) = true) := by
    by_cases har : a ∈ rest
    · by_cases hbr : b ∈ rest
      · have e : insert a (insert b (p ++ r1 ++ r2).toFinset) = rest := by
          rw [hE, Finset.insert_eq_of_mem hbr, Finset.insert_eq_of_mem har]
        have hc := child [a, b] 2
          (Nat.lor (Nat.lor (Nat.lor Ao (pk J MJ z)) (pk J MJ a)) (pk J MJ b)) rfl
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
        have hc := child [a] 1 (Nat.lor (Nat.lor Ao (pk J MJ z)) (pk J MJ a)) rfl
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
        have hc := child [b] 1 (Nat.lor (Nat.lor Ao (pk J MJ z)) (pk J MJ b)) rfl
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
    exact tryZ_true h tp _ d prev _ _ _ _ _ _ _ z _ ((pk_land h a b).trans hz.symm) rfl hordP hfr key
  · right
    exact tryZ_true h tp _ d prev _ _ _ _ _ _ _ z _ ((pk_lor h a b).trans hz.symm) rfl hordP hfr key

theorem srch_complete {J NZ MJ MQ Q G : ℕ} (h : Par J NZ MJ MQ Q) (hG : ∀ c < J, Sp J G c)
    (tp : ℕ → List ℕ → Bool)
    (htp : ∀ (zs : List ℕ) (av s : Finset ℕ) (l : List ℕ) (f d : ℕ), Live G av s zs →
      (∀ w ∈ s, WF J NZ w) → l.Nodup → l.toFinset = s → zs.length ≤ f → l.length + d = f + 1 →
      tp d (l.map (pk J MJ)) = true) :
    ∀ (zs : List ℕ) (f d prev : ℕ) (av' s : Finset ℕ) (l : List ℕ),
    Live G (insert prev av') s zs → OrdP av' prev zs → (∀ w ∈ s, WF J NZ w) → l.Nodup → l.toFinset = s →
    zs.length ≤ f → l.length + d = f + 1 →
    srch J MJ tp (pk J MJ G) f d prev (pk J MJ prev) (l.map (pk J MJ)) = true
  | [], f, d, prev, av', s, l, hl, _, _, hnd, hs, _, _ => by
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
  | z :: zs, f, d, prev, av', s, l, hl, hord, hwf, hnd, hs, hf, hd => by
    obtain ⟨hsub, hzs, a, b, rest, hsr, hz, tail⟩ := hl
    obtain ⟨hordz, hordt⟩ := hord
    cases f with
    | zero => simp at hf
    | succ f =>
      simp only [List.length_cons] at hf
      have hf' : zs.length ≤ f := by omega
      have IH : ∀ (d : ℕ) (s : Finset ℕ) (l : List ℕ), Live G (insert z (insert prev av')) s zs →
          (∀ w ∈ s, WF J NZ w) → l.Nodup → l.toFinset = s → l.length + d = f + 1 →
          srch J MJ tp (pk J MJ G) f d z (pk J MJ z) (l.map (pk J MJ)) = true :=
        fun d s l hl' hw' hn' hs' hd' =>
          srch_complete h hG tp htp zs f d z (insert prev av') s l hl' hordt hw' hn' hs' hf' hd'
      simp only [srch, st_eq, mkS_eq, Bool.or_eq_true]
      right
      subst hsr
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
        exact bin_step h hG tp htp z zs f d prev av' IH p1 r1 t b a rest hnd
          (hs.trans (Finset.insert_comm a b rest))
          (by rw [Finset.insert_comm]; exact hsub)
          (by rw [Finset.insert_comm]; exact hzs)
          (hz.imp (fun e => e.trans (land_comm' a b)) (fun e => e.trans (lor_comm' a b)))
          tail (by rw [Finset.insert_comm]; exact hwf) hordz hf' hd
      · obtain ⟨r1, r2, ht⟩ := List.append_of_mem hb
        have hl' : l = p ++ a :: (r1 ++ b :: r2) := by rw [hlt, ht]
        subst hl'
        exact bin_step h hG tp htp z zs f d prev av' IH p r1 r2 a b rest hnd hs hsub hzs hz tail hwf hordz hf' hd

theorem enter_true {J NZ MJ MQ Q G : ℕ} (h : Par J NZ MJ MQ Q) (hG : ∀ c < J, Sp J G c)
    (tp : ℕ → List ℕ → Bool)
    (htp : ∀ (zs : List ℕ) (av s : Finset ℕ) (l : List ℕ) (f d : ℕ), Live G av s zs →
      (∀ w ∈ s, WF J NZ w) → l.Nodup → l.toFinset = s → zs.length ≤ f → l.length + d = f + 1 →
      tp d (l.map (pk J MJ)) = true)
    (K : ℕ) (zs : List ℕ) (av0 s : Finset ℕ) (l : List ℕ) (hl : Live G av0 s zs)
    (hord : OrdP av0 0 zs) (h0 : (0 : ℕ) ∈ av0) (hwf : ∀ w ∈ s, WF J NZ w) (hnd : l.Nodup)
    (hs : l.toFinset = s) (hK : zs.length ≤ K) :
    enter J MJ tp (pk J MJ G) K l.length (l.map (pk J MJ)) = true := by
  have hc := live_card zs av0 s hl
  rw [← hs, List.toFinset_card_of_nodup hnd] at hc
  have hl' : Live G (insert 0 av0) s zs := by rw [Finset.insert_eq_of_mem h0]; exact hl
  have hd : l.length + (K + 1 - l.length) = K + 1 := by omega
  have h1 := cov_live h hG zs _ s l _ hl' hs (isOr_orS _)
  have h2 := srch_complete h hG tp htp zs K (K + 1 - l.length) 0 av0 s l hl' hord hwf hnd hs hK hd
  have h3 := htp zs _ s l K _ hl' hwf hnd hs hK hd
  rw [pk_zero h] at h2
  simp only [enter, st_eq, Nat.sub_eq, Nat.succ_eq_add_one, Bool.and_eq_true, nble_iff]
  exact ⟨by omega, h1, h3, h2⟩

theorem tops_true (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (G' K : ℕ) : ∀ (t sel c : List ℕ) (n : ℕ),
    sel.Sublist t → enter J MJ tp G' K (n + sel.length) (sel.reverse ++ c) = true →
    tops J MJ tp G' K t c n = true
  | [], sel, c, n, hsub, he => by
    have e : sel = [] := List.sublist_nil.mp hsub
    subst e
    simpa only [tops, List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append] using he
  | a :: t, sel, c, n, hsub, he => by
    simp only [tops, st_eq, Bool.or_eq_true]
    rcases List.sublist_cons_iff.mp hsub with hs' | ⟨r, e, hs'⟩
    · exact Or.inl (tops_true J MJ tp G' K t sel c n hs' he)
    · right
      subst e
      apply tops_true J MJ tp G' K t r (a :: c) (Nat.succ n) hs'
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

theorem enc_true {MQ Q : ℕ} (hMQ : ∀ i, MQ.testBit i = decide (i < Q)) : enc (fun _ => true) 0 Q = MQ :=
  Nat.eq_of_testBit_eq fun j => by rw [enc_bit, hMQ]; simp

theorem parT {NZ J RS MNZ : ℕ} {shP shQ : List ℕ} (hRS : RS = enc (fun c => decide (c % NZ = 0)) 0 J)
    (hM : MNZ = Nat.sub (Nat.shiftLeft 1 NZ) 1) (hP : shP.sum < NZ) (hQ : ∀ s ∈ shQ, NZ ∣ s) :
    ParT NZ RS MNZ shP shQ := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, hP, hQ⟩
  · rw [hRS, enc_bit, Bool.and_eq_true, Nat.zero_add] at hk
    exact of_decide_eq_true hk.2
  · rw [hM, tb_mask] at hk
    exact of_decide_eq_true hk

def rin (pt : ℕ → ℕ) (Q i : ℕ) : ℕ :=
  enc (fun c => (decide (i < 6) && decide (pt c / 6 % 6 = i)) || (decide (6 ≤ i) && decide (pt c % 6 + 6 = i))) 0 Q

def gin (T : ℕ) (pt : ℕ → ℕ) (Q : ℕ) : ℕ := enc (fun c => Nat.testBit T (6 * (pt c / 6 % 6) + pt c % 6)) 0 Q

def pu (pt : ℕ → ℕ) (c : ℕ) : Fin 6 := ⟨pt c / 6 % 6, Nat.mod_lt _ (by decide)⟩
def pv (pt : ℕ → ℕ) (c : ℕ) : Fin 6 := ⟨pt c % 6, Nat.mod_lt _ (by decide)⟩

def stepW (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (pt : ℕ → ℕ) (Q : ℕ) (gs : List Gate) (w : ℕ) : ℕ :=
  enc (fun c => (gs.foldl stepW (oneEach (pu pt c) (pv pt c))).getD w false) 0 Q

def av0 (pt : ℕ → ℕ) (Q MQ : ℕ) : Finset ℕ := insert 0 (insert MQ ((Finset.range 12).image (rin pt Q)))

theorem oneEach_getD (u v : Fin 6) (i : ℕ) : (oneEach u v).getD i false =
    ((decide (i < 6) && decide (u.val = i)) || (decide (6 ≤ i) && decide (v.val + 6 = i))) := by
  by_cases hi : i < 12
  · interval_cases i <;> revert u v <;> decide
  · have hlen : (oneEach u v).length = 12 := by simp [oneEach]
    rw [List.getD_eq_default _ _ (by omega)]
    have h1 : ¬ i < 6 := by omega
    have h2 : ¬ v.val + 6 = i := by omega
    simp [h1, h2]

theorem rin_big (pt : ℕ → ℕ) (Q : ℕ) {w : ℕ} (hw : 12 ≤ w) : rin pt Q w = 0 := by
  unfold rin
  refine (enc_congr ?_ 0 Q).trans (enc_false 0 Q)
  intro c
  have h1 : ¬ w < 6 := by omega
  have h2 : ¬ pt c % 6 + 6 = w := by omega
  simp [h1, h2]

theorem rin_wf {J NZ MJ MQ Q : ℕ} (h : Par J NZ MJ MQ Q) (pt : ℕ → ℕ)
    (hpt : ∀ c < J, pt c = pt (c / NZ * NZ) ∧ pt (J + c) = pt (J + c % NZ)) (i : ℕ) : WF J NZ (rin pt Q i) := by
  have hQ := h.hQ
  constructor
  · intro c hc
    have h1 : c / NZ * NZ ≤ c := Nat.div_mul_le_self c NZ
    unfold rin
    rw [enc_bit, enc_bit, Nat.zero_add, Nat.zero_add, ← (hpt c hc).1,
      decide_eq_true (show c < Q by omega), decide_eq_true (show c / NZ * NZ < Q by omega)]
  · intro c hc
    have h1 : c % NZ ≤ c := Nat.mod_le c NZ
    unfold rin
    rw [enc_bit, enc_bit, Nat.zero_add, Nat.zero_add, ← (hpt c hc).2,
      decide_eq_true (show J + c < Q by omega), decide_eq_true (show J + c % NZ < Q by omega)]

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
    (hop : op = GateOp.and ∨ op = GateOp.or) (hlen : ins.length ≤ 2) :
    enc (fun c => op.eval (ins.map fun i => (W c).getD i false)) 0 Q ∈ S ∨
      Der S (enc (fun c => op.eval (ins.map fun i => (W c).getD i false)) 0 Q) := by
  rcases hop with rfl | rfl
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
      rw [e, enc_or]; exact ⟨_, hW a, _, hW b, Or.inr rfl⟩
    | _ :: _ :: _ :: _, hl => simp only [List.length_cons] at hl; omega

theorem lenW (gs : List Gate) (u v : Fin 6) : (gs.foldl stepW (oneEach u v)).length = 12 + gs.length := by
  have e : (oneEach u v).length = 12 := by simp [oneEach]
  rw [len_fold, e]

def nv (pt : ℕ → ℕ) (Q : ℕ) (gs : List Gate) (g : Gate) : ℕ :=
  enc (fun c => g.op.eval (g.inputs.map fun i => (gs.foldl stepW (oneEach (pu pt c) (pv pt c))).getD i false)) 0 Q

theorem bridge {MQ Q : ℕ} (hMQ : ∀ i, MQ.testBit i = decide (i < Q)) (pt : ℕ → ℕ) : ∀ (gs : List Gate),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    ∃ zs : List ℕ, zs.length ≤ gs.length ∧ Steps (av0 pt Q MQ) zs ∧
      ∀ w, beh pt Q gs w ∈ av0 pt Q MQ ∪ zs.toFinset := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨[], Nat.le_refl _, trivial, fun w => ?_⟩
    rw [beh_nil]
    apply Finset.mem_union_left
    unfold av0
    by_cases hw : w < 12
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
    have hN : nv pt Q gs g ∈ av0 pt Q MQ ∪ zs.toFinset ∨ Der (av0 pt Q MQ ∪ zs.toFinset) (nv pt Q gs g) :=
      gate_val hMQ _ h0 hQ (fun c => gs.foldl stepW (oneEach (pu pt c) (pv pt c))) hall g.op g.inputs hop hlen2
    have pw : ∀ c w, ((gs ++ [g]).foldl stepW (oneEach (pu pt c) (pv pt c))).getD w false =
        if w < 12 + gs.length then (gs.foldl stepW (oneEach (pu pt c) (pv pt c))).getD w false
        else if w = 12 + gs.length then
          g.op.eval (g.inputs.map fun i => (gs.foldl stepW (oneEach (pu pt c) (pv pt c))).getD i false)
        else false := by
      intro c w
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      show ((gs.foldl stepW (oneEach (pu pt c) (pv pt c))) ++ [_]).getD w false = _
      rw [getD_snoc, lenW]
    have fin : ∀ S' : Finset ℕ, av0 pt Q MQ ∪ zs.toFinset ⊆ S' → nv pt Q gs g ∈ S' →
        ∀ w, beh pt Q (gs ++ [g]) w ∈ S' := by
      intro S' hS hNS w
      by_cases h1 : w < 12 + gs.length
      · have e : beh pt Q (gs ++ [g]) w = beh pt Q gs w := by
          unfold beh; apply enc_congr; intro c; rw [pw c w]; simp only [h1, ite_true]
        rw [e]; exact hS (hall w)
      · by_cases h2 : w = 12 + gs.length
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

theorem lower_gen {J NZ MJ MQ Q RS MNZ : ℕ} {shP shQ : List ℕ} (h : Par J NZ MJ MQ Q)
    (hT : ParT NZ RS MNZ shP shQ) (T : ℕ) (pt : ℕ → ℕ) (K : ℕ) (IL : List ℕ)
    (hpt : ∀ c < J, pt c = pt (c / NZ * NZ) ∧ pt (J + c) = pt (J + c % NZ))
    (hI : (List.range 12).map (fun i => pk J MJ (rin pt Q i)) = IL)
    (hnd : IL.Nodup)
    (hGr : gin T pt Q = Nat.lor (Nat.shiftLeft T (J + J)) MJ)
    (hG0 : Nat.lor (Nat.shiftLeft T (J + J)) MJ ≠ 0) (hGQ : Nat.lor (Nat.shiftLeft T (J + J)) MJ ≠ MQ)
    (hrun : tops J MJ (tst MJ RS MNZ shP shQ) (pk J MJ (Nat.lor (Nat.shiftLeft T (J + J)) MJ)) K IL [] 0 = false)
    (C : Circuit) (hfan : Monotone2 C)
    (hrep : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit T (6 * i.val + j.val)) C) :
    K + 1 ≤ C.size := by
  by_contra hlt
  have hsize : C.gates.length ≤ K := by unfold Circuit.size at hlt; omega
  have hGsp : ∀ c < J, Sp J (Nat.lor (Nat.shiftLeft T (J + J)) MJ) c := by
    intro c hc
    have h1 : ¬ J + J ≤ c := by omega
    have h2 : ¬ J + J ≤ J + c := by omega
    have h3 : ¬ J + c < J := by omega
    unfold Sp
    rw [tb_lor, tb_lor, tb_shl, tb_shl, h.hMJ, h.hMJ]
    simp [h1, h2, h3, hc]
  generalize Nat.lor (Nat.shiftLeft T (J + J)) MJ = G at hGr hG0 hGQ hrun hGsp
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
  have hcases : ∀ w ∈ s, w = 0 ∨ w = MQ ∨ ∃ i < 12, rin pt Q i = w := by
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
  have hRL : ((List.range 12).map (rin pt Q)).map (pk J MJ) = IL := by
    rw [← hI, List.map_map]; rfl
  have hRLnd : ((List.range 12).map (rin pt Q)).Nodup := List.Nodup.of_map _ (by rw [hRL]; exact hnd)
  have hsRL : ∀ w ∈ s, w ∈ (List.range 12).map (rin pt Q) := by
    intro w hw
    rcases hcases w hw with e | e | ⟨i, hi, e⟩
    · exact absurd (e ▸ hw) hn0
    · exact absurd (e ▸ hw) hnQ
    · exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e⟩
  have hwf : ∀ w ∈ s, WF J NZ w := by
    intro w hw
    obtain ⟨i, _, e⟩ := List.mem_map.mp (hsRL w hw)
    rw [← e]
    exact rin_wf h pt hpt i
  obtain ⟨sel, hss, hsn, hsf⟩ := start_list _ hRLnd s hsRL
  have hent := enter_true h hGsp (tst MJ RS MNZ shP shQ)
    (fun zs av s l f d hl hw hn hs hf hd => tst_live h hT hGsp zs av s l f d hl hw hn hs hf hd)
    K zs (av0 pt Q MQ) s sel.reverse hlive hord h0 hwf hsn hsf (hle.trans (hlen0.trans hsize))
  have hsm : (sel.map (pk J MJ)).Sublist IL := by rw [← hRL]; exact hss.map _
  have e1 : 0 + (sel.map (pk J MJ)).length = sel.reverse.length := by simp
  have e2 : (sel.map (pk J MJ)).reverse ++ [] = sel.reverse.map (pk J MJ) := by
    simp [List.map_reverse]
  have htop := tops_true J MJ (tst MJ RS MNZ shP shQ) (pk J MJ G) K IL (sel.map (pk J MJ)) [] 0 hsm (by
    rw [e1, e2]; exact hent)
  rw [htop] at hrun
  cases hrun

def loopBt (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ)
    (all : List (ℕ × ℕ)) (a : ℕ) : ℕ → List (ℕ × ℕ) → List ℕ → ℕ → Bool
  | _, [], _, _ => false
  | 0, (b, sb) :: r, acc, Ap =>
    st (Nat.lor Ap sb) fun Ao =>
      tryZ J MJ tp rc d pr pp all a b (Nat.land a b) Ao (rapp acc (firsts r)) ||
      tryZ J MJ tp rc d pr pp all a b (Nat.lor a b) Ao (rapp acc (firsts r))
  | j + 1, (b, _) :: r, acc, Ap =>
    st (Nat.lor Ap b) fun Ap' => loopBt J MJ tp rc d pr pp all a j r (b :: acc) Ap'

def loopAt (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ)
    (all : List (ℕ × ℕ)) : ℕ → ℕ → List (ℕ × ℕ) → List ℕ → ℕ → Bool
  | _, _, [], _, _ => false
  | 0, j, (a, _) :: r, pre, Ap => loopBt J MJ tp rc d pr pp all a j r pre Ap
  | i + 1, j, (a, _) :: r, pre, Ap =>
    st (Nat.lor Ap a) fun Ap' => loopAt J MJ tp rc d pr pp all i j r (a :: pre) Ap'

def slice (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (G f n i j : ℕ) (vs : List ℕ) : Bool :=
  st (Nat.sub (Nat.succ (f + 1)) n) fun d => mkS vs fun _ zs =>
    isG G zs || loopAt J MJ tp (srch J MJ tp G f) d 0 0 zs i j zs [] 0

theorem loopB_split (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ)
    (all : List (ℕ × ℕ)) (a : ℕ) :
    ∀ (r : List (ℕ × ℕ)) (acc : List ℕ) (Ap : ℕ),
    (∀ j < r.length, loopBt J MJ tp rc d pr pp all a j r acc Ap = false) →
    loopB J MJ tp rc d pr pp all a r acc Ap = false
  | [], _, _, _ => rfl
  | (b, sb) :: r, acc, Ap, hh => by
    have h0 := hh 0 (Nat.succ_pos _)
    have ht := loopB_split J MJ tp rc d pr pp all a r (b :: acc) (Nat.lor Ap b) (fun j hj => by
      have h1 := hh (j + 1) (Nat.succ_lt_succ hj)
      simpa only [loopBt, st_eq] using h1)
    simp only [loopBt, st_eq] at h0
    simp only [loopB, st_eq]
    rw [h0, ht]; rfl

theorem loopA_split (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (rc : ℕ → ℕ → ℕ → List ℕ → Bool) (d pr pp : ℕ)
    (all : List (ℕ × ℕ)) :
    ∀ (l : List (ℕ × ℕ)) (pre : List ℕ) (Ap : ℕ),
    (∀ i < l.length, ∀ j < l.length - i - 1, loopAt J MJ tp rc d pr pp all i j l pre Ap = false) →
    loopA J MJ tp rc d pr pp all l pre Ap = false
  | [], _, _, _ => rfl
  | (a, sa) :: r, pre, Ap, hh => by
    have hB := loopB_split J MJ tp rc d pr pp all a r pre Ap (fun j hj => by
      have h1 := hh 0 (Nat.succ_pos _) j (by simp only [List.length_cons]; omega)
      simpa only [loopAt] using h1)
    have hT := loopA_split J MJ tp rc d pr pp all r (a :: pre) (Nat.lor Ap a) (fun i hi j hj => by
      have h1 := hh (i + 1) (Nat.succ_lt_succ hi) j (by simp only [List.length_cons]; omega)
      simpa only [loopAt, st_eq] using h1)
    simp only [loopA, st_eq]
    rw [hB, hT]; rfl

theorem zipS_len : ∀ vs : List ℕ, (zipS vs).length = vs.length
  | [] => rfl
  | v :: t => by simp only [zipS, List.length_cons, zipS_len t]

theorem isG_two (G a b : ℕ) (t : List ℕ) : isG G (zipS (a :: b :: t)) = false := rfl

theorem slice_all (J MJ : ℕ) (tp : ℕ → List ℕ → Bool) (G f n : ℕ) (vs : List ℕ) (h2 : 2 ≤ vs.length)
    (hh : ∀ i < vs.length, ∀ j < vs.length - i - 1, slice J MJ tp G f n i j vs = false) :
    enter J MJ tp G (f + 1) n vs = false := by
  have hl : loopA J MJ tp (srch J MJ tp G f) (Nat.sub (Nat.succ (f + 1)) n) 0 0 (zipS vs) (zipS vs) [] 0 =
      false := by
    apply loopA_split
    intro i hi j hj
    rw [zipS_len] at hi hj
    have h1 := hh i hi j hj
    simp only [slice, st_eq, mkS_eq, Bool.or_eq_false_iff] at h1
    exact h1.2
  have hg : isG G (zipS vs) = false := by
    match vs, h2 with
    | a :: b :: t, _ => exact isG_two G a b t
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

def flt (S : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (m, r) :: _, z => Nat.beq (Nat.mod (Nat.shiftRight z S) m) r

def tpF (S : ℕ) (tp : ℕ → List ℕ → Bool) (F : List (ℕ × ℕ)) (d : ℕ) (L : List ℕ) : Bool :=
  flt S F (L.headD 0) && tp d L

def srchF (J MJ S : ℕ) (tp : ℕ → List ℕ → Bool) (G : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, vs => mkS vs fun _ zs => isG G zs
  | f + 1, F, d, pr, pp, vs => st d fun d => mkS vs fun _ zs => isG G zs ||
      loopA J MJ (tpF S tp F) (srchF J MJ S tp G f F.tail) d pr pp zs zs [] 0

def sliceF (J MJ S : ℕ) (tp : ℕ → List ℕ → Bool) (G : ℕ) (F : List (ℕ × ℕ)) (f n i j : ℕ) (vs : List ℕ) : Bool :=
  st (Nat.sub (Nat.succ (f + 1)) n) fun d => mkS vs fun _ zs =>
    isG G zs || loopAt J MJ (tpF S tp F) (srchF J MJ S tp G f F.tail) d 0 0 zs i j zs [] 0

theorem tpF_nil (S : ℕ) (tp : ℕ → List ℕ → Bool) : tpF S tp [] = tp := by
  funext d L
  rfl

theorem srchF_nil (J MJ S : ℕ) (tp : ℕ → List ℕ → Bool) (G : ℕ) : ∀ f, srchF J MJ S tp G f [] = srch J MJ tp G f
  | 0 => by
    funext d pr pp vs
    rfl
  | f + 1 => by
    funext d pr pp vs
    simp only [srchF, srch, tpF_nil, List.tail_nil, srchF_nil J MJ S tp G f]

theorem sliceF_nil (J MJ S : ℕ) (tp : ℕ → List ℕ → Bool) (G f n i j : ℕ) (vs : List ℕ) :
    sliceF J MJ S tp G [] f n i j vs = slice J MJ tp G f n i j vs := by
  simp only [sliceF, slice, tpF_nil, List.tail_nil, srchF_nil]

def Rep (Fn : (ℕ → List ℕ → Bool) → (ℕ → ℕ → ℕ → List ℕ → Bool) → Bool) : Prop :=
  ∃ C : ℕ → ℕ → ℕ → List ℕ → Prop, ∀ tp rc,
    Fn tp rc = true ↔ ∃ d zr z L, C d zr z L ∧ tp d L = true ∧ rc d zr z L = true

theorem rep_base (d zr z : ℕ) (L : List ℕ) : Rep (fun tp rc => tp d L && rc d zr z L) :=
  ⟨fun d' zr' z' L' => d' = d ∧ zr' = zr ∧ z' = z ∧ L' = L, fun tp rc => by
    rw [Bool.and_eq_true]
    constructor
    · intro hh
      exact ⟨d, zr, z, L, ⟨rfl, rfl, rfl, rfl⟩, hh.1, hh.2⟩
    · rintro ⟨d', zr', z', L', ⟨rfl, rfl, rfl, rfl⟩, h1, h2⟩
      exact ⟨h1, h2⟩⟩

theorem rep_false : Rep (fun _ _ => false) :=
  ⟨fun _ _ _ _ => False, fun tp rc => by
    constructor
    · intro hh
      cases hh
    · rintro ⟨_, _, _, _, hf, _⟩
      exact hf.elim⟩

theorem rep_and (b : Bool) {Fn : (ℕ → List ℕ → Bool) → (ℕ → ℕ → ℕ → List ℕ → Bool) → Bool} (hF : Rep Fn) :
    Rep (fun tp rc => b && Fn tp rc) := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨fun d zr z L => b = true ∧ C d zr z L, fun tp rc => ?_⟩
  rw [Bool.and_eq_true, hC]
  constructor
  · rintro ⟨hb, d, zr, z, L, hc, h1, h2⟩
    exact ⟨d, zr, z, L, ⟨hb, hc⟩, h1, h2⟩
  · rintro ⟨d, zr, z, L, ⟨hb, hc⟩, h1, h2⟩
    exact ⟨hb, d, zr, z, L, hc, h1, h2⟩

theorem rep_or {Fn Gn : (ℕ → List ℕ → Bool) → (ℕ → ℕ → ℕ → List ℕ → Bool) → Bool} (hF : Rep Fn) (hG : Rep Gn) :
    Rep (fun tp rc => Fn tp rc || Gn tp rc) := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨D, hD⟩ := hG
  refine ⟨fun d zr z L => C d zr z L ∨ D d zr z L, fun tp rc => ?_⟩
  rw [Bool.or_eq_true, hC, hD]
  constructor
  · rintro (⟨d, zr, z, L, hc, h1, h2⟩ | ⟨d, zr, z, L, hc, h1, h2⟩)
    · exact ⟨d, zr, z, L, Or.inl hc, h1, h2⟩
    · exact ⟨d, zr, z, L, Or.inr hc, h1, h2⟩
  · rintro ⟨d, zr, z, L, hc | hc, h1, h2⟩
    · exact Or.inl ⟨d, zr, z, L, hc, h1, h2⟩
    · exact Or.inr ⟨d, zr, z, L, hc, h1, h2⟩

theorem rep_cond (b : Bool) {Fn Gn : (ℕ → List ℕ → Bool) → (ℕ → ℕ → ℕ → List ℕ → Bool) → Bool} (hF : Rep Fn)
    (hG : Rep Gn) : Rep (fun tp rc => cond b (Fn tp rc) (Gn tp rc)) := by
  cases b
  · exact hG
  · exact hF

theorem tryZ_rep (J MJ d pr pp : ℕ) (all : List (ℕ × ℕ)) (a b raw Ao : ℕ) (oth : List ℕ) :
    Rep (fun tp rc => tryZ J MJ tp rc d pr pp all a b raw Ao oth) := by
  unfold tryZ
  simp only [st_eq]
  exact rep_and _ (rep_cond _ (rep_and _ (rep_and _ (rep_base _ _ _ _)))
    (rep_and _ (rep_and _ (rep_or (rep_and _ (rep_base _ _ _ _)) (rep_or (rep_and _ (rep_base _ _ _ _))
      (rep_or (rep_and _ (rep_base _ _ _ _)) (rep_and _ (rep_base _ _ _ _))))))))

theorem loopB_rep (J MJ d pr pp : ℕ) (all : List (ℕ × ℕ)) (a : ℕ) : ∀ (r : List (ℕ × ℕ)) (acc : List ℕ) (Ap : ℕ),
    Rep (fun tp rc => loopB J MJ tp rc d pr pp all a r acc Ap)
  | [], _, _ => rep_false
  | (b, sb) :: r, acc, Ap => by
    simp only [loopB, st_eq]
    exact rep_or (rep_or (tryZ_rep _ _ _ _ _ _ _ _ _ _ _) (tryZ_rep _ _ _ _ _ _ _ _ _ _ _))
      (loopB_rep J MJ d pr pp all a r _ _)

theorem loopA_rep (J MJ d pr pp : ℕ) (all : List (ℕ × ℕ)) : ∀ (l : List (ℕ × ℕ)) (pre : List ℕ) (Ap : ℕ),
    Rep (fun tp rc => loopA J MJ tp rc d pr pp all l pre Ap)
  | [], _, _ => rep_false
  | (a, sa) :: r, pre, Ap => by
    simp only [loopA, st_eq]
    exact rep_or (loopB_rep _ _ _ _ _ _ _ _ _ _) (loopA_rep J MJ d pr pp all r _ _)

theorem loopBt_rep (J MJ d pr pp : ℕ) (all : List (ℕ × ℕ)) (a : ℕ) :
    ∀ (r : List (ℕ × ℕ)) (j : ℕ) (acc : List ℕ) (Ap : ℕ),
    Rep (fun tp rc => loopBt J MJ tp rc d pr pp all a j r acc Ap)
  | [], j, _, _ => by
    cases j <;> exact rep_false
  | (b, sb) :: r, 0, acc, Ap => by
    simp only [loopBt, st_eq]
    exact rep_or (tryZ_rep _ _ _ _ _ _ _ _ _ _ _) (tryZ_rep _ _ _ _ _ _ _ _ _ _ _)
  | (b, sb) :: r, j + 1, acc, Ap => by
    simp only [loopBt, st_eq]
    exact loopBt_rep J MJ d pr pp all a r j _ _

theorem loopAt_rep (J MJ d pr pp : ℕ) (all : List (ℕ × ℕ)) :
    ∀ (l : List (ℕ × ℕ)) (i j : ℕ) (pre : List ℕ) (Ap : ℕ),
    Rep (fun tp rc => loopAt J MJ tp rc d pr pp all i j l pre Ap)
  | [], i, _, _, _ => by
    cases i <;> exact rep_false
  | (a, sa) :: r, 0, j, pre, Ap => by
    simp only [loopAt]
    exact loopBt_rep _ _ _ _ _ _ _ _ _ _ _
  | (a, sa) :: r, i + 1, j, pre, Ap => by
    simp only [loopAt, st_eq]
    exact loopAt_rep J MJ d pr pp all r i j _ _

theorem rep_step {Fn : (ℕ → List ℕ → Bool) → (ℕ → ℕ → ℕ → List ℕ → Bool) → Bool} (hF : Rep Fn)
    (J MJ S : ℕ) (tp : ℕ → List ℕ → Bool) (G f m : ℕ) (hm : 0 < m)
    (IH : ∀ (P : List (ℕ × ℕ)) (d pr pp : ℕ) (vs : List ℕ), srchF J MJ S tp G f P d pr pp vs = true →
      ∃ r, r < m ∧ srchF J MJ S tp G f (P ++ [(m, r)]) d pr pp vs = true)
    (P : List (ℕ × ℕ)) (hh : Fn (tpF S tp P) (srchF J MJ S tp G f P.tail) = true) :
    ∃ r, r < m ∧ Fn (tpF S tp (P ++ [(m, r)])) (srchF J MJ S tp G f (P ++ [(m, r)]).tail) = true := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨d, zr, z, L, hc, h1, h2⟩ := (hC _ _).mp hh
  cases P with
  | nil =>
    refine ⟨Nat.mod (Nat.shiftRight (L.headD 0) S) m, Nat.mod_lt _ hm, (hC _ _).mpr ⟨d, zr, z, L, hc, ?_, h2⟩⟩
    have h3 : tp d L = true := h1
    show (Nat.beq (Nat.mod (Nat.shiftRight (L.headD 0) S) m) (Nat.mod (Nat.shiftRight (L.headD 0) S) m) && tp d L) = true
    rw [Nat.beq_refl, h3]; rfl
  | cons p P' =>
    obtain ⟨r, hr, h3⟩ := IH P' d zr z L h2
    exact ⟨r, hr, (hC _ _).mpr ⟨d, zr, z, L, hc, h1, h3⟩⟩

theorem srchF_split (J MJ S : ℕ) (tp : ℕ → List ℕ → Bool) (G m : ℕ) (hm : 0 < m) :
    ∀ (f : ℕ) (P : List (ℕ × ℕ)) (d pr pp : ℕ) (vs : List ℕ), srchF J MJ S tp G f P d pr pp vs = true →
      ∃ r, r < m ∧ srchF J MJ S tp G f (P ++ [(m, r)]) d pr pp vs = true
  | 0, P, d, pr, pp, vs, hh => ⟨0, hm, hh⟩
  | f + 1, P, d, pr, pp, vs, hh => by
    simp only [srchF, st_eq, mkS_eq, Bool.or_eq_true] at hh ⊢
    rcases hh with hg | hl
    · exact ⟨0, hm, Or.inl hg⟩
    · obtain ⟨r, hr, h3⟩ := rep_step (loopA_rep J MJ d pr pp (zipS vs) (zipS vs) [] 0) J MJ S tp G f m hm
        (srchF_split J MJ S tp G m hm f) P hl
      exact ⟨r, hr, Or.inr h3⟩

theorem sliceF_split (J MJ S : ℕ) (tp : ℕ → List ℕ → Bool) (G m : ℕ) (hm : 0 < m) (P : List (ℕ × ℕ))
    (f n i j : ℕ) (vs : List ℕ)
    (hall : ∀ r < m, sliceF J MJ S tp G (P ++ [(m, r)]) f n i j vs = false) :
    sliceF J MJ S tp G P f n i j vs = false := by
  cases hb : sliceF J MJ S tp G P f n i j vs with
  | false => rfl
  | true =>
    exfalso
    simp only [sliceF, st_eq, mkS_eq, Bool.or_eq_true] at hb
    have hex : ∃ r, r < m ∧ sliceF J MJ S tp G (P ++ [(m, r)]) f n i j vs = true := by
      simp only [sliceF, st_eq, mkS_eq, Bool.or_eq_true]
      rcases hb with hg | hl
      · exact ⟨0, hm, Or.inl hg⟩
      · obtain ⟨r, hr, h3⟩ := rep_step (loopAt_rep J MJ _ 0 0 (zipS vs) (zipS vs) i j [] 0) J MJ S tp G f m hm
          (srchF_split J MJ S tp G m hm f) P hl
        exact ⟨r, hr, Or.inr h3⟩
    obtain ⟨r, hr, h3⟩ := hex
    rw [hall r hr] at h3
    cases h3
def witness : Circuit := ⟨[⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.and, [14, 6]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.or, [16, 2]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [16, 8]⟩, ⟨GateOp.or, [20, 4]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.and, [22, 21]⟩, ⟨GateOp.or, [23, 19]⟩, ⟨GateOp.or, [24, 10]⟩], 25⟩
theorem witness_fits : Monotone2 witness := by
  simp [witness, Monotone2]
theorem witness_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by decide +kernel
theorem witness_size : witness.size ≤ 14 := by decide
theorem witness_rep : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18661201340 (6 * i.val + j.val)) witness := by decide +kernel
def ptL : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 6, 9, 11, 13, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 33, 35, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
def pt (c : ℕ) : ℕ := ptL.getD c 0
def cMJ : ℕ := Nat.sub (Nat.shiftLeft 1 323) 1
def cMQ : ℕ := Nat.sub (Nat.shiftLeft 1 682) 1
def cMNZ : ℕ := Nat.sub (Nat.shiftLeft 1 19) 1
def cRS : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1000020000400) 64) 0x80001000020000) 64) 0x4000080001000020) 64) 0x4000080001000) 64) 0x200004000080001
def cShP : List ℕ := [1, 2, 4, 8, 3]
def cShQ : List ℕ := [19, 38, 76, 152, 19]
def I0 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7e00) 64) 0xc0001800030000) 64) 0x60000c0001800030) 64) 0x60000c0001800) 64) 0x3000060000c0001) 64) 0x80003000060000c0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x7fff) 64) 0xfffffffffffffff8) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0xfff) 64) 0xf9ffff3fffe7fffc
def I1 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1f8000) 64) 0x70000e0001c0003) 64) 0x800070000e0001c0) 64) 0x3800070000e000) 64) 0x1c0003800070000e) 64) 0x1c00038000700) 64) 0x0) 64) 0x0) 64) 0xff) 64) 0xffffffffffff8000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x1f) 64) 0xff8ffff1fffe3000) 64) 0x0
def I2 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7e00000) 64) 0x180003000060000c) 64) 0x1800030000600) 64) 0xc0001800030000) 64) 0x60000c0001800030) 64) 0x60000c0001800) 64) 0x0) 64) 0xfffff) 64) 0xffffffffffffff00) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x1ffe7) 64) 0xfffcffff9ffff3e0) 64) 0x0) 64) 0x0
def I3 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1f8000001) 64) 0xe0003c00078000f0) 64) 0x1e0003c0007800) 64) 0xf0001e0003c0007) 64) 0x8000f0001e0003c0) 64) 0x78000f0001e000) 64) 0x0) 64) 0x3fffffffff00000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x7f87fff0fe0000) 64) 0x0) 64) 0x0) 64) 0x0
def I4 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7e0000001e) 64) 0x3c00078000f00) 64) 0x1e0003c00078000) 64) 0xf0001e0003c00078) 64) 0xf0001e0003c00) 64) 0x78000f0001e0000) 64) 0xffffffff) 64) 0xfc00000000000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x1e1fffc3) 64) 0xff80000000000000) 64) 0x0) 64) 0x0) 64) 0x0
def I5 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1f80000001e0) 64) 0x3c00078000f000) 64) 0x1e0003c00078000f) 64) 0x1e0003c000780) 64) 0xf0001e0003c000) 64) 0x78000f0001e0003f) 64) 0xffffffff00000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x7fff0fffe0000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def I6 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x8208208202) 64) 0x2140442808850110) 64) 0xa022140442808850) 64) 0x110a022140442808) 64) 0x850110a022140442) 64) 0x808850110a022140) 64) 0x7ffff00000000) 64) 0x0) 64) 0x7ffff00) 64) 0x0) 64) 0x0) 64) 0xfeef40000000) 64) 0x0) 64) 0xfeef40) 64) 0x0) 64) 0x0
def I7 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10410410424) 64) 0x884811090221204) 64) 0x4240884811090221) 64) 0x2044240884811090) 64) 0x2212044240884811) 64) 0x902212044240880) 64) 0x0) 64) 0x7ffff00000) 64) 0x0) 64) 0x3ffff8000) 64) 0x0) 64) 0x0) 64) 0xedfba0000) 64) 0x0) 64) 0x76fdd000) 64) 0x0
def I8 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x20820820848) 64) 0x4009080121002420) 64) 0x484009080121002) 64) 0x4200484009080121) 64) 0x24200484009080) 64) 0x1210024200484000) 64) 0x0) 64) 0x0) 64) 0x3ffff8000000) 64) 0x1ffffc00000000) 64) 0x3ffff8) 64) 0x0) 64) 0x0) 64) 0x6deff000000) 64) 0x36f7f80000000) 64) 0x6deff
def I9 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x41041041080) 64) 0x9210124202484049) 64) 0x809210124202484) 64) 0x490809210124202) 64) 0x4840490809210124) 64) 0x2024840490809200) 64) 0x1fff) 64) 0xfc00000000000000) 64) 0x0) 64) 0x0) 64) 0x1ffffc00000) 64) 0x2fe) 64) 0xdb80000000000000) 64) 0x0) 64) 0x0) 64) 0x2fedb80000
def I10 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x82082082000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x3f) 64) 0xfff80000ffffe000) 64) 0x3ffff8000000001) 64) 0xffffc000000000ff) 64) 0xffe0000000000000) 64) 0xffffe0000000007) 64) 0xffff00001ffffc00) 64) 0x7ffff000000000) 64) 0x3ffff8000000001f) 64) 0xfffc000000000000) 64) 0x1ffffc000000000
def I11 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x104104104111) 64) 0x422208444108882) 64) 0x1110422208444108) 64) 0x8821110422208444) 64) 0x1088821110422208) 64) 0x4441088821110400) 64) 0x0) 64) 0xffffe) 64) 0x0) 64) 0x7fff) 64) 0xf000000000000000) 64) 0x0) 64) 0xeefb) 64) 0xc000000000000000) 64) 0x777) 64) 0xde00000000000000
def run (K : ℕ) (l c : List ℕ) (n : ℕ) : Bool :=
  st cMJ fun mj => st cRS fun rs => st cMNZ fun mnz => st (pk 323 mj (Nat.lor (Nat.shiftLeft 18661201340 (323 + 323)) mj)) fun g => tops 323 mj (tst mj rs mnz cShP cShQ) g K l c n
theorem run_eq (K : ℕ) (l c : List ℕ) (n : ℕ) :
    run K l c n = tops 323 cMJ (tst cMJ cRS cMNZ cShP cShQ) (pk 323 cMJ (Nat.lor (Nat.shiftLeft 18661201340 (323 + 323)) cMJ)) K l c n := by
  simp only [run, st_eq]
theorem run_cons {K a : ℕ} {t c : List ℕ} {n : ℕ} (h0 : run K t c n = false)
    (h1 : run K t (a :: c) (Nat.succ n) = false) : run K (a :: t) c n = false := by
  rw [run_eq] at h0 h1 ⊢
  exact tops_cons h0 h1
def runF (F : List (ℕ × ℕ)) (f n i j : ℕ) (c : List ℕ) : Bool :=
  st cMJ fun mj => st cRS fun rs => st cMNZ fun mnz => st (pk 323 mj (Nat.lor (Nat.shiftLeft 18661201340 (323 + 323)) mj)) fun g => sliceF 323 mj 969 (tst mj rs mnz cShP cShQ) g F f n i j c
theorem runF_eq (F : List (ℕ × ℕ)) (f n i j : ℕ) (c : List ℕ) :
    runF F f n i j c = sliceF 323 cMJ 969 (tst cMJ cRS cMNZ cShP cShQ) (pk 323 cMJ (Nat.lor (Nat.shiftLeft 18661201340 (323 + 323)) cMJ)) F f n i j c := by
  simp only [runF, st_eq]
theorem runF_split {f n i j : ℕ} {c : List ℕ} (P : List (ℕ × ℕ)) (m : ℕ) (hm : 0 < m)
    (hh : AllLt (fun r => runF (P ++ [(m, r)]) f n i j c = false) m) : runF P f n i j c = false := by
  rw [runF_eq]
  refine sliceF_split _ _ _ _ _ m hm P f n i j c (fun r hr => ?_)
  have h1 := allLt_get hh r hr
  rw [runF_eq] at h1
  exact h1
theorem run_split {f n : ℕ} {c : List ℕ} (m : ℕ) (hm : c.length = m) (h2 : 2 ≤ m)
    (hh : AllLt (fun i => AllLt (fun j => runF [] f n i j c = false) (m - i)) m) : run (f + 1) [] c n = false := by
  rw [run_eq]
  simp only [tops]
  refine slice_all _ _ _ _ _ _ _ (by rw [hm]; exact h2) (fun i hi j hj => ?_)
  rw [hm] at hi hj
  have h1 := allLt_get (allLt_get hh i hi) j (by omega)
  rw [runF_eq, sliceF_nil] at h1
  exact h1
theorem par : Par 323 19 cMJ cMQ 682 := ⟨by decide, tb_mask _, tb_mask _⟩
theorem hRS : cRS = enc (fun c => decide (c % 19 = 0)) 0 323 := by decide +kernel
theorem parT0 : ParT 19 cRS cMNZ cShP cShQ := parT hRS rfl (by decide) (by decide)
theorem hpt : ∀ c < 323, pt c = pt (c / 19 * 19) ∧ pt (323 + c) = pt (323 + c % 19) := by decide +kernel
theorem hI : (List.range 12).map (fun i => pk 323 cMJ (rin pt 682 i)) = [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11] := by decide +kernel
theorem hnd : ([I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11]).Nodup := by decide +kernel
theorem hGr : gin 18661201340 pt 682 = Nat.lor (Nat.shiftLeft 18661201340 (323 + 323)) cMJ := by decide +kernel
theorem hG0 : Nat.lor (Nat.shiftLeft 18661201340 (323 + 323)) cMJ ≠ 0 := by decide +kernel
theorem hGQ : Nat.lor (Nat.shiftLeft 18661201340 (323 + 323)) cMJ ≠ cMQ := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_1 : run 13 [I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11] [] 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_3 : run 13 [I2, I3, I4, I5, I6, I7, I8, I9, I10, I11] [I0] 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_5 : run 13 [I3, I4, I5, I6, I7, I8, I9, I10, I11] [I1, I0] 2 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_7 : run 13 [I4, I5, I6, I7, I8, I9, I10, I11] [I2, I1, I0] 3 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_9 : run 13 [I5, I6, I7, I8, I9, I10, I11] [I3, I2, I1, I0] 4 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_11 : run 13 [I6, I7, I8, I9, I10, I11] [I4, I3, I2, I1, I0] 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_13 : run 13 [I7, I8, I9, I10, I11] [I5, I4, I3, I2, I1, I0] 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_15 : run 13 [I8, I9, I10, I11] [I6, I5, I4, I3, I2, I1, I0] 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_17 : run 13 [I9, I10, I11] [I7, I6, I5, I4, I3, I2, I1, I0] 8 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_19 : run 13 [I10, I11] [I8, I7, I6, I5, I4, I3, I2, I1, I0] 9 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_21 : run 13 [I11] [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] 10 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem pc_23 : run 13 [] [I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_0 : runF [] 12 12 0 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_1 : runF [] 12 12 0 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_2 : runF [] 12 12 0 2 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_3 : runF [] 12 12 0 3 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_4 : runF [] 12 12 0 4 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_5 : runF [] 12 12 0 5 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_6 : runF [] 12 12 0 6 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_7 : runF [] 12 12 0 7 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_8 : runF [] 12 12 0 8 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_9 : runF [] 12 12 0 9 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_10 : runF [] 12 12 0 10 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_0_11 : runF [] 12 12 0 11 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_1_0 : runF [] 12 12 1 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_1_1 : runF [] 12 12 1 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_1_2 : runF [] 12 12 1 2 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_1_3 : runF [] 12 12 1 3 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_1_4 : runF [] 12 12 1 4 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_1_5 : runF [] 12 12 1 5 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_1_6 : runF [] 12 12 1 6 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_1_7 : runF [] 12 12 1 7 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_1_8 : runF [] 12 12 1 8 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_1_9 : runF [] 12 12 1 9 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_1_10 : runF [] 12 12 1 10 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_2_0 : runF [] 12 12 2 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_2_1 : runF [] 12 12 2 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_2_2 : runF [] 12 12 2 2 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_2_3 : runF [] 12 12 2 3 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_2_4 : runF [] 12 12 2 4 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_2_5 : runF [] 12 12 2 5 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_2_6 : runF [] 12 12 2 6 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_2_7 : runF [] 12 12 2 7 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_2_8 : runF [] 12 12 2 8 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_2_9 : runF [] 12 12 2 9 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_3_0 : runF [] 12 12 3 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_3_1 : runF [] 12 12 3 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_3_2 : runF [] 12 12 3 2 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_3_3 : runF [] 12 12 3 3 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_3_4 : runF [] 12 12 3 4 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_3_5 : runF [] 12 12 3 5 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_3_6 : runF [] 12 12 3 6 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_3_7 : runF [] 12 12 3 7 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_3_8 : runF [] 12 12 3 8 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_4_0 : runF [] 12 12 4 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_4_1 : runF [] 12 12 4 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_4_2 : runF [] 12 12 4 2 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_4_3 : runF [] 12 12 4 3 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_4_4 : runF [] 12 12 4 4 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_4_5 : runF [] 12 12 4 5 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_4_6 : runF [] 12 12 4 6 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_4_7 : runF [] 12 12 4 7 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_0 : runF [] 12 12 5 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_1_0 : runF [(5, 0)] 12 12 5 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_1_1 : runF [(5, 1)] 12 12 5 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_1_2_0 : runF [(5, 2), (5, 0)] 12 12 5 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_1_2_1 : runF [(5, 2), (5, 1)] 12 12 5 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_1_2_2 : runF [(5, 2), (5, 2)] 12 12 5 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_1_2_3 : runF [(5, 2), (5, 3)] 12 12 5 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_1_2_4 : runF [(5, 2), (5, 4)] 12 12 5 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
theorem spc_24_5_1_2 : runF [(5, 2)] 12 12 5 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false :=
  runF_split [(5, 2)] 5 (by decide) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_24_5_1_2_0) spc_24_5_1_2_1) spc_24_5_1_2_2) spc_24_5_1_2_3) spc_24_5_1_2_4)
set_option maxRecDepth 100000 in
theorem spc_24_5_1_3 : runF [(5, 3)] 12 12 5 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_1_4 : runF [(5, 4)] 12 12 5 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
theorem spc_24_5_1 : runF [] 12 12 5 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false :=
  runF_split [] 5 (by decide) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_24_5_1_0) spc_24_5_1_1) spc_24_5_1_2) spc_24_5_1_3) spc_24_5_1_4)
set_option maxRecDepth 100000 in
theorem spc_24_5_2 : runF [] 12 12 5 2 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_3 : runF [] 12 12 5 3 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_4 : runF [] 12 12 5 4 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_5 : runF [] 12 12 5 5 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_5_6 : runF [] 12 12 5 6 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_6_0 : runF [] 12 12 6 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_6_1 : runF [] 12 12 6 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_6_2 : runF [] 12 12 6 2 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_6_3 : runF [] 12 12 6 3 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_6_4 : runF [] 12 12 6 4 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_6_5 : runF [] 12 12 6 5 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_7_0 : runF [] 12 12 7 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_7_1 : runF [] 12 12 7 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_7_2 : runF [] 12 12 7 2 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_7_3 : runF [] 12 12 7 3 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_7_4 : runF [] 12 12 7 4 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_8_0 : runF [] 12 12 8 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_8_1 : runF [] 12 12 8 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_8_2 : runF [] 12 12 8 2 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_8_3 : runF [] 12 12 8 3 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_9_0 : runF [] 12 12 9 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_9_1 : runF [] 12 12 9 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_9_2 : runF [] 12 12 9 2 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_10_0 : runF [] 12 12 10 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_10_1 : runF [] 12 12 10 1 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem spc_24_11_0 : runF [] 12 12 11 0 [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] = false := by decide +kernel
theorem pc_24 : run 13 [] [I11, I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] 12 = false :=
  run_split 12 rfl (by decide) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_24_0_0) spc_24_0_1) spc_24_0_2) spc_24_0_3) spc_24_0_4) spc_24_0_5) spc_24_0_6) spc_24_0_7) spc_24_0_8) spc_24_0_9) spc_24_0_10) spc_24_0_11)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_24_1_0) spc_24_1_1) spc_24_1_2) spc_24_1_3) spc_24_1_4) spc_24_1_5) spc_24_1_6) spc_24_1_7) spc_24_1_8) spc_24_1_9) spc_24_1_10)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_24_2_0) spc_24_2_1) spc_24_2_2) spc_24_2_3) spc_24_2_4) spc_24_2_5) spc_24_2_6) spc_24_2_7) spc_24_2_8) spc_24_2_9)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_24_3_0) spc_24_3_1) spc_24_3_2) spc_24_3_3) spc_24_3_4) spc_24_3_5) spc_24_3_6) spc_24_3_7) spc_24_3_8)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_24_4_0) spc_24_4_1) spc_24_4_2) spc_24_4_3) spc_24_4_4) spc_24_4_5) spc_24_4_6) spc_24_4_7)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_24_5_0) spc_24_5_1) spc_24_5_2) spc_24_5_3) spc_24_5_4) spc_24_5_5) spc_24_5_6)) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_24_6_0) spc_24_6_1) spc_24_6_2) spc_24_6_3) spc_24_6_4) spc_24_6_5)) (And.intro (And.intro (And.intro (And.intro (And.intro True.intro spc_24_7_0) spc_24_7_1) spc_24_7_2) spc_24_7_3) spc_24_7_4)) (And.intro (And.intro (And.intro (And.intro True.intro spc_24_8_0) spc_24_8_1) spc_24_8_2) spc_24_8_3)) (And.intro (And.intro (And.intro True.intro spc_24_9_0) spc_24_9_1) spc_24_9_2)) (And.intro (And.intro True.intro spc_24_10_0) spc_24_10_1)) (And.intro True.intro spc_24_11_0))
theorem pc_22 : run 13 [I11] [I10, I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] 11 = false := run_cons pc_23 pc_24
theorem pc_20 : run 13 [I10, I11] [I9, I8, I7, I6, I5, I4, I3, I2, I1, I0] 10 = false := run_cons pc_21 pc_22
theorem pc_18 : run 13 [I9, I10, I11] [I8, I7, I6, I5, I4, I3, I2, I1, I0] 9 = false := run_cons pc_19 pc_20
theorem pc_16 : run 13 [I8, I9, I10, I11] [I7, I6, I5, I4, I3, I2, I1, I0] 8 = false := run_cons pc_17 pc_18
theorem pc_14 : run 13 [I7, I8, I9, I10, I11] [I6, I5, I4, I3, I2, I1, I0] 7 = false := run_cons pc_15 pc_16
theorem pc_12 : run 13 [I6, I7, I8, I9, I10, I11] [I5, I4, I3, I2, I1, I0] 6 = false := run_cons pc_13 pc_14
theorem pc_10 : run 13 [I5, I6, I7, I8, I9, I10, I11] [I4, I3, I2, I1, I0] 5 = false := run_cons pc_11 pc_12
theorem pc_8 : run 13 [I4, I5, I6, I7, I8, I9, I10, I11] [I3, I2, I1, I0] 4 = false := run_cons pc_9 pc_10
theorem pc_6 : run 13 [I3, I4, I5, I6, I7, I8, I9, I10, I11] [I2, I1, I0] 3 = false := run_cons pc_7 pc_8
theorem pc_4 : run 13 [I2, I3, I4, I5, I6, I7, I8, I9, I10, I11] [I1, I0] 2 = false := run_cons pc_5 pc_6
theorem pc_2 : run 13 [I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11] [I0] 1 = false := run_cons pc_3 pc_4
theorem pc_0 : run 13 [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11] [] 0 = false := run_cons pc_1 pc_2
theorem lower (C : Circuit) (hfan : Monotone2 C) (hrep : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18661201340 (6 * i.val + j.val)) C) : 14 ≤ C.size :=
  lower_gen par parT0 18661201340 pt 13 [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11] hpt hI hnd hGr hG0 hGQ (by rw [← run_eq]; exact pc_0) C hfan hrep
end PEqualNP.Outside.V_meta_124566__k14

theorem PEqualNP.Outside.V_meta_124566__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18661201340 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18661201340 (6 * i.val + j.val)) C →
  14 ≤ C.size) :=
  ⟨⟨PEqualNP.Outside.V_meta_124566__k14.witness, PEqualNP.Outside.V_meta_124566__k14.witness_fits, PEqualNP.Outside.V_meta_124566__k14.witness_back, PEqualNP.Outside.V_meta_124566__k14.witness_size, PEqualNP.Outside.V_meta_124566__k14.witness_rep⟩,
    fun C h1 _ h3 => PEqualNP.Outside.V_meta_124566__k14.lower C h1 h3⟩
