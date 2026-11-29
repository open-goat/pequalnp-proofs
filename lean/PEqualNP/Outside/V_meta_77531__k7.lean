import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77531__k7_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def f (x : Fin 6 → Bool) : Bool := (4395194341375 : ℕ).testBit (tableIndex x)

def val (k : ℕ) : Fin 6 → Bool := fun i => k.testBit i.val

theorem index_val : ∀ k : Fin 64, tableIndex (val k.val) = k.val := by decide

theorem val_index : ∀ m : Fin 6 → Bool, val (tableIndex m) = m ∧ tableIndex m < 64 := by decide

theorem f_val (k : ℕ) (hk : k < 64) : f (val k) = (4395194341375 : ℕ).testBit k := by
  have h : tableIndex (val k) = k := index_val ⟨k, hk⟩
  unfold f
  rw [h]

def wit0 : List (ℕ × ℕ) := [(42, 11), (13, 11), (13, 11), (11, 13), (11, 13), (25, 11), (25, 11), (48, 11), (42, 11), (13, 11), (13, 11), (11, 13), (11, 13), (25, 11), (25, 11), (11, 25), (11, 25), (11, 48), (11, 48), (11, 13), (11, 13), (11, 48), (11, 48), (11, 25), (11, 25), (13, 11), (13, 11), (11, 13), (11, 13), (48, 11), (42, 11), (11, 42), (11, 48), (11, 42), (11, 48), (11, 13), (11, 13), (11, 42), (11, 48), (11, 42), (48, 11), (11, 42), (13, 11), (11, 13), (11, 13), (11, 42), (25, 11), (11, 25), (11, 25), (11, 42), (11, 48), (11, 13), (11, 13), (11, 42), (11, 48), (11, 25), (11, 25), (11, 42), (13, 11), (11, 13), (11, 13), (11, 42)]

def wit1 : List (ℕ × ℕ) := [(1, 10), (2, 9), (1, 12), (4, 9), (1, 10), (2, 9), (1, 24), (8, 3), (8, 34), (8, 5), (8, 36), (8, 3), (8, 34), (8, 17), (9, 16), (16, 9), (1, 10), (2, 9), (1, 12), (4, 9), (1, 10), (2, 9), (2, 40), (8, 3), (8, 34), (8, 5), (8, 36), (8, 3), (8, 34), (10, 1), (10, 32), (32, 10), (1, 10), (2, 9), (1, 12), (4, 9), (1, 10), (2, 9), (1, 24), (8, 3), (9, 2), (8, 5), (9, 4), (8, 3), (9, 2), (8, 17), (9, 16), (16, 9), (1, 10), (2, 9), (1, 12), (4, 9), (1, 10), (2, 9), (3, 8), (8, 3), (9, 2), (8, 5), (9, 4), (8, 3), (9, 2), (10, 1)]

def good (b : Bool) (k : ℕ) (w : ℕ × ℕ) : Bool :=
  decide (w.1 < 64) && decide (w.2 < 64) &&
  ((4395194341375 : ℕ).testBit w.1 == b) && ((4395194341375 : ℕ).testBit w.2 == b) &&
  ((4395194341375 : ℕ).testBit ((w.1 &&& k) ||| (w.2 &&& (63 ^^^ k))) != b)

theorem good0 : ∀ k : Fin 62, good false (k.val + 1) (wit0.getD k.val (0, 0)) = true := by decide

theorem good1 : ∀ k : Fin 62, good true (k.val + 1) (wit1.getD k.val (0, 0)) = true := by decide

theorem good_ex (b : Bool) (k : ℕ) (h0 : 0 < k) (h1 : k < 63) : ∃ w, good b k w = true := by
  have e : k - 1 + 1 = k := by omega
  cases b
  · have h := good0 ⟨k - 1, by omega⟩
    simp only [e] at h
    exact ⟨_, h⟩
  · have h := good1 ⟨k - 1, by omega⟩
    simp only [e] at h
    exact ⟨_, h⟩

theorem bit63 : ∀ i : Fin 6, Nat.testBit 63 i.val = true := by decide

theorem idx_extreme : ∀ m : Fin 6 → Bool, (∃ i, m i = true) → (∃ i, m i = false) →
    0 < tableIndex m ∧ tableIndex m < 63 := by decide

theorem split (b : Bool) (m : Fin 6 → Bool) (ht : ∃ i, m i = true) (hf : ∃ i, m i = false) :
    ∃ x y : Fin 6 → Bool, f x = b ∧ f y = b ∧ f (fun i => if m i then x i else y i) ≠ b := by
  obtain ⟨h0, h1⟩ := idx_extreme m ht hf
  obtain ⟨⟨p, q⟩, h⟩ := good_ex b (tableIndex m) h0 h1
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, hfp⟩, hfq⟩, hz⟩ := h
  refine ⟨val p, val q, by rw [f_val p hp]; exact hfp, by rw [f_val q hq]; exact hfq, ?_⟩
  have hk : tableIndex m < 64 := (val_index m).2
  have hzlt : (p &&& tableIndex m) ||| (q &&& (63 ^^^ tableIndex m)) < 64 := by
    have a : p &&& tableIndex m < 2 ^ 6 := Nat.and_lt_two_pow p (show tableIndex m < 2 ^ 6 by omega)
    have c : q &&& (63 ^^^ tableIndex m) < 2 ^ 6 :=
      Nat.and_lt_two_pow q (Nat.xor_lt_two_pow (show 63 < 2 ^ 6 by omega)
        (show tableIndex m < 2 ^ 6 by omega))
    exact Nat.or_lt_two_pow a c
  have hmix : (fun i => if m i then val p i else val q i) =
      val ((p &&& tableIndex m) ||| (q &&& (63 ^^^ tableIndex m))) := by
    funext i
    have hm : (tableIndex m).testBit i.val = m i := congrFun (val_index m).1 i
    simp only [val, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, bit63 i, hm]
    cases m i <;> simp
  rw [hmix, f_val _ hzlt]
  exact hz

theorem depends : ∀ i : Fin 6, ∃ x : Fin 6 → Bool, f (Function.update x i (!x i)) ≠ f x := by
  decide

theorem not_input : ∀ (j : Fin 6) (c : Bool), ∃ x : Fin 6 → Bool, x j ≠ xor c (f x) := by decide

theorem not_const : ∀ c : Bool, ∃ x : Fin 6 → Bool, false ≠ xor c (f x) := by decide

theorem constant (v c : Bool) : ∃ x : Fin 6 → Bool, v ≠ xor c (f x) := by
  cases v
  · exact not_const c
  · obtain ⟨x, hx⟩ := not_const (!c)
    refine ⟨x, ?_⟩
    revert hx
    cases c <;> cases f x <;> simp

def reads (g : Gate) : List ℕ :=
  match g.op with
  | GateOp.not => g.inputs.take 1
  | _ => g.inputs

def cost (g : Gate) : ℕ :=
  match g.op with
  | GateOp.not => 0
  | _ => 1

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

structure Inv (t : ℕ) (S : List (Finset (Fin 6))) (V : (Fin 6 → Bool) → List Bool) : Prop where
  len : ∀ x, (V x).length = S.length
  dep : ∀ j x y, (∀ i ∈ S.getD j ∅, x i = y i) → (V x).getD j false = (V y).getD j false
  cnt : ∀ W : Finset ℕ, (W.biUnion fun j => S.getD j ∅).card ≤ t + W.card
  con : ∀ W : Finset ℕ, ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ Disjoint (S.getD a ∅) (S.getD b ∅) →
    (W.biUnion fun j => S.getD j ∅).card + 1 ≤ t + W.card
  nf : ∀ (j : ℕ) (c : Bool), ∃ x, (V x).getD j false ≠ xor c (f x)

theorem snoc_ne {α : Type} (L : List α) (s d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [s]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem snoc_eq {α : Type} (L : List α) (s d : α) : (L ++ [s]).getD L.length d = s := by
  simp

theorem inv_step (t : ℕ) (S : List (Finset (Fin 6))) (V : (Fin 6 → Bool) → List Bool) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hfan : g.inputs.length ≤ 2) (ht : t + cost g ≤ 5) (h : Inv t S V) :
    Inv (t + cost g) (S ++ [(reads g).toFinset.biUnion fun j => S.getD j ∅])
      (fun x => step (V x) g) := by
  obtain ⟨R, hR⟩ : ∃ R, R = (reads g).toFinset := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = R.biUnion fun j => S.getD j ∅ := ⟨_, rfl⟩
  rw [← hR, ← hN]
  have hRc : R.card ≤ cost g + 1 := by
    rw [hR]
    refine le_trans (List.toFinset_card_le _) ?_
    rcases hop with e | e | e
    · simp only [reads, cost, e]; omega
    · simp only [reads, cost, e]; omega
    · simp only [reads, cost, e, List.length_take]; omega
  have old : ∀ j, j ≠ S.length → (S ++ [N]).getD j ∅ = S.getD j ∅ := fun j hj => snoc_ne _ _ _ _ hj
  have new : (S ++ [N]).getD S.length ∅ = N := snoc_eq _ _ _
  have vold : ∀ x j, j ≠ S.length → (step (V x) g).getD j false = (V x).getD j false := by
    intro x j hj
    exact snoc_ne _ _ _ _ (by rw [h.len]; exact hj)
  have vnew : ∀ x, (step (V x) g).getD S.length false =
      g.op.eval (g.inputs.map fun i => (V x).getD i false) := by
    intro x
    rw [← h.len x]
    exact snoc_eq _ _ _
  have same : ∀ W : Finset ℕ, S.length ∉ W →
      (W.biUnion fun j => (S ++ [N]).getD j ∅) = W.biUnion fun j => S.getD j ∅ := by
    intro W hW
    exact Finset.biUnion_congr rfl fun j hj => old j fun e => hW (e ▸ hj)
  have sub : ∀ W : Finset ℕ, (W.biUnion fun j => (S ++ [N]).getD j ∅) ⊆
      (W.erase S.length ∪ R).biUnion fun j => S.getD j ∅ := by
    intro W i hi
    rw [Finset.mem_biUnion] at hi ⊢
    obtain ⟨j, hj, hij⟩ := hi
    by_cases e : j = S.length
    · rw [e, new, hN, Finset.mem_biUnion] at hij
      obtain ⟨a, ha, hia⟩ := hij
      exact ⟨a, Finset.mem_union_right _ ha, hia⟩
    · rw [old j e] at hij
      exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨e, hj⟩), hij⟩
  have wc : ∀ W : Finset ℕ, S.length ∈ W → (W.erase S.length ∪ R).card ≤ W.card + cost g := by
    intro W hW
    have h1 := Finset.card_union_le (W.erase S.length) R
    have h2 := Finset.card_erase_of_mem hW
    have h3 : 0 < W.card := Finset.card_pos.2 ⟨_, hW⟩
    omega
  have conNew : ∀ W : Finset ℕ, S.length ∈ W → ∀ b ∈ W, b ≠ S.length →
      ¬ Disjoint N (S.getD b ∅) →
      (W.biUnion fun j => (S ++ [N]).getD j ∅).card + 1 ≤ t + cost g + W.card := by
    intro W hW b hb hbn hd
    obtain ⟨i, hiN, hib⟩ := Finset.not_disjoint_iff.1 hd
    rw [hN, Finset.mem_biUnion] at hiN
    obtain ⟨c, hc, hic⟩ := hiN
    have hbW : b ∈ W.erase S.length := Finset.mem_erase.2 ⟨hbn, hb⟩
    have hle := Finset.card_le_card (sub W)
    by_cases e : c = b
    · have hcR : b ∈ R := e ▸ hc
      have h1 := Finset.card_union_add_card_inter (W.erase S.length) R
      have h2 : 0 < (W.erase S.length ∩ R).card :=
        Finset.card_pos.2 ⟨b, Finset.mem_inter.2 ⟨hbW, hcR⟩⟩
      have h3 := Finset.card_erase_of_mem hW
      have h4 : 0 < W.card := Finset.card_pos.2 ⟨_, hW⟩
      have h5 := h.cnt (W.erase S.length ∪ R)
      omega
    · have h5 := h.con (W.erase S.length ∪ R) c (Finset.mem_union_right _ hc)
        b (Finset.mem_union_left _ hbW) e (Finset.not_disjoint_iff.2 ⟨i, hic, hib⟩)
      have h6 := wc W hW
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [step, h.len x]
  · intro j x y hxy
    by_cases ej : j = S.length
    · rw [ej, new] at hxy
      rw [ej, vnew, vnew]
      have key : ∀ a ∈ reads g, (V x).getD a false = (V y).getD a false := by
        intro a ha
        refine h.dep a x y fun i hi => hxy i ?_
        rw [hN, hR, Finset.mem_biUnion]
        exact ⟨a, List.mem_toFinset.2 ha, hi⟩
      rcases hop with e | e | e
      · simp only [reads, e] at key
        rw [List.map_congr_left key]
      · simp only [reads, e] at key
        rw [List.map_congr_left key]
      · simp only [reads, e] at key
        rw [e]
        rcases hl : g.inputs with _ | ⟨a, l⟩
        · rfl
        · rw [hl] at key
          have ka := key a (by simp)
          simp only [GateOp.eval, List.map_cons, List.headD_cons, ka]
    · rw [old j ej] at hxy
      rw [vold x j ej, vold y j ej]
      exact h.dep j x y hxy
  · intro W
    by_cases hW : S.length ∈ W
    · have h1 := Finset.card_le_card (sub W)
      have h2 := h.cnt (W.erase S.length ∪ R)
      have h3 := wc W hW
      omega
    · rw [same W hW]
      have := h.cnt W
      omega
  · intro W a ha b hb hab hd
    by_cases hW : S.length ∈ W
    · by_cases ea : a = S.length
      · have eb : b ≠ S.length := fun e => hab (ea.trans e.symm)
        rw [ea, new, old b eb] at hd
        exact conNew W hW b hb eb hd
      · by_cases eb : b = S.length
        · rw [eb, new, old a ea] at hd
          exact conNew W hW a ha ea fun k => hd k.symm
        · rw [old a ea, old b eb] at hd
          have h1 := Finset.card_le_card (sub W)
          have h2 := h.con (W.erase S.length ∪ R)
            a (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨ea, ha⟩))
            b (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨eb, hb⟩)) hab hd
          have h3 := wc W hW
          omega
    · rw [same W hW]
      rw [old a fun e => hW (e ▸ ha), old b fun e => hW (e ▸ hb)] at hd
      have := h.con W a ha b hb hab hd
      omega
  · intro j c
    by_cases ej : j = S.length
    swap
    · obtain ⟨x, hx⟩ := h.nf j c
      exact ⟨x, by rw [vold x j ej]; exact hx⟩
    rw [ej]
    simp only [vnew]
    rcases (show (g.op = GateOp.and ∨ g.op = GateOp.or) ∨ g.op = GateOp.not by tauto) with o | e
    swap
    · rw [e]
      rcases hl : g.inputs with _ | ⟨a, l⟩
      · exact constant _ c
      · obtain ⟨x, hx⟩ := h.nf a (!c)
        refine ⟨x, ?_⟩
        simp only [GateOp.eval, List.map_cons, List.headD_cons]
        revert hx
        cases (V x).getD a false <;> cases c <;> cases f x <;> simp
    rcases hl : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · rcases o with o | o <;> rw [o] <;> exact constant _ c
    · obtain ⟨x, hx⟩ := h.nf a c
      refine ⟨x, ?_⟩
      rcases o with o | o <;> rw [o] <;> simpa [GateOp.eval] using hx
    swap
    · rw [hl] at hfan
      simp at hfan
    by_contra hall
    push_neg at hall
    have hv : ∀ x, g.op.eval [(V x).getD a false, (V x).getD b false] = xor c (f x) :=
      fun x => hall x
    have hc1 : cost g = 1 := by
      rcases o with o | o <;> simp [cost, o]
    have hRab : R = {a, b} := by
      rw [hR]
      rcases o with o | o <;> simp [reads, o, hl]
    have full : ∀ i : Fin 6, i ∈ S.getD a ∅ ∨ i ∈ S.getD b ∅ := by
      intro i
      by_contra hi
      rw [not_or] at hi
      obtain ⟨x, hx⟩ := depends i
      apply hx
      have ea : (V (Function.update x i (!x i))).getD a false = (V x).getD a false :=
        h.dep a _ _ fun k hk => Function.update_of_ne (fun q : k = i => hi.1 (by rw [← q]; exact hk)) _ _
      have eb : (V (Function.update x i (!x i))).getD b false = (V x).getD b false :=
        h.dep b _ _ fun k hk => Function.update_of_ne (fun q : k = i => hi.2 (by rw [← q]; exact hk)) _ _
      have h1 := hv (Function.update x i (!x i))
      have h2 := hv x
      rw [ea, eb] at h1
      have h3 := h1.symm.trans h2
      revert h3
      cases c <;> simp
    have huniv : ({a, b} : Finset ℕ).biUnion (fun j => S.getD j ∅) = Finset.univ := by
      rw [Finset.biUnion_insert, Finset.singleton_biUnion]
      exact Finset.eq_univ_of_forall fun i => Finset.mem_union.2 (full i)
    have ca := h.cnt {a}
    have cb := h.cnt {b}
    simp only [Finset.singleton_biUnion, Finset.card_singleton] at ca cb
    have cab := h.cnt {a, b}
    rw [huniv, Finset.card_univ, Fintype.card_fin] at cab
    have two : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have ne : a ≠ b := by
      intro q
      have one : ({a, b} : Finset ℕ).card = 1 := by simp [q]
      omega
    have disj : Disjoint (S.getD a ∅) (S.getD b ∅) := by
      by_contra nd
      have k := h.con {a, b} a (by simp) b (by simp) ne nd
      rw [huniv, Finset.card_univ, Fintype.card_fin] at k
      omega
    have nea : ∃ i : Fin 6, i ∈ S.getD a ∅ := by
      by_contra q
      have k : S.getD b ∅ = Finset.univ :=
        Finset.eq_univ_of_forall fun i => (full i).resolve_left fun p => q ⟨i, p⟩
      rw [k, Finset.card_univ, Fintype.card_fin] at cb
      omega
    have neb : ∃ i : Fin 6, i ∈ S.getD b ∅ := by
      by_contra q
      have k : S.getD a ∅ = Finset.univ :=
        Finset.eq_univ_of_forall fun i => (full i).resolve_right fun p => q ⟨i, p⟩
      rw [k, Finset.card_univ, Fintype.card_fin] at ca
      omega
    obtain ⟨m, hm⟩ : ∃ m : Fin 6 → Bool, m = fun i => decide (i ∈ S.getD a ∅) := ⟨_, rfl⟩
    have mt : ∃ i, m i = true := by
      obtain ⟨i, hi⟩ := nea
      exact ⟨i, by rw [hm]; exact decide_eq_true hi⟩
    have mf : ∃ i, m i = false := by
      obtain ⟨i, hi⟩ := neb
      exact ⟨i, by rw [hm]; exact decide_eq_false fun q => Finset.disjoint_left.1 disj q hi⟩
    have mixa : ∀ x y : Fin 6 → Bool,
        (V (fun i => if m i then x i else y i)).getD a false = (V x).getD a false := by
      intro x y
      refine h.dep a _ _ fun i hi => ?_
      have k : m i = true := by rw [hm]; exact decide_eq_true hi
      simp [k]
    have mixb : ∀ x y : Fin 6 → Bool,
        (V (fun i => if m i then x i else y i)).getD b false = (V y).getD b false := by
      intro x y
      refine h.dep b _ _ fun i hi => ?_
      have k : m i = false := by
        rw [hm]; exact decide_eq_false fun q => Finset.disjoint_left.1 disj q hi
      simp [k]
    have finish : ∀ b0 : Bool, (∀ pa pb qa qb fz : Bool,
        g.op.eval [pa, pb] = xor c b0 → g.op.eval [qa, qb] = xor c b0 →
        g.op.eval [pa, qb] = xor c fz → fz ≠ b0 → False) → False := by
      intro b0 k
      obtain ⟨x, y, hx, hy, hz⟩ := split b0 m mt mf
      have h1 := hv x
      have h2 := hv y
      have h3 := hv (fun i => if m i then x i else y i)
      rw [hx] at h1
      rw [hy] at h2
      rw [mixa x y, mixb x y] at h3
      exact k _ _ _ _ _ h1 h2 h3 hz
    rcases o with o | o
    · refine finish (!c) ?_
      rw [o]
      intro pa pb qa qb fz
      cases c <;> cases pa <;> cases pb <;> cases qa <;> cases qb <;> cases fz <;>
        simp [GateOp.eval]
    · refine finish c ?_
      rw [o]
      intro pa pb qa qb fz
      cases c <;> cases pa <;> cases pb <;> cases qa <;> cases qb <;> cases fz <;>
        simp [GateOp.eval]

theorem inv_all (gs : List Gate) : ∀ (t : ℕ) (S : List (Finset (Fin 6)))
    (V : (Fin 6 → Bool) → List Bool), FanInTwo ⟨gs, 0⟩ → t + (gs.map cost).sum ≤ 5 →
    Inv t S V → ∀ (j : ℕ), ∃ x, (gs.foldl step (V x)).getD j false ≠ f x := by
  induction gs with
  | nil =>
    intro t S V _ _ h j
    obtain ⟨x, hx⟩ := h.nf j false
    exact ⟨x, by simpa using hx⟩
  | cons g gs ih =>
    intro t S V ok ht h j
    simp only [List.map_cons, List.sum_cons] at ht
    have hg := ok g List.mem_cons_self
    have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
      simpa using hg.1
    have hs := inv_step t S V g hop hg.2 (by omega) h
    exact ih (t + cost g) _ _ (fun a ha => ok a (List.mem_cons_of_mem _ ha)) (by omega) hs j

theorem getD_six {α : Type} (x : Fin 6 → α) (d : α) (j : ℕ) (h : j < 6) :
    (List.ofFn x).getD j d = x ⟨j, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

theorem inv_start : Inv 0 (List.ofFn fun i : Fin 6 => ({i} : Finset (Fin 6)))
    (fun x => List.ofFn x) := by
  have sup : ∀ j, (List.ofFn fun i : Fin 6 => ({i} : Finset (Fin 6))).getD j ∅ =
      if h : j < 6 then {⟨j, h⟩} else ∅ := by
    intro j
    by_cases h : j < 6
    · rw [getD_six _ _ j h, dif_pos h]
    · rw [List.getD_eq_default _ _ (by simp; omega), dif_neg h]
  have cnt : ∀ W : Finset ℕ,
      (W.biUnion fun j => (List.ofFn fun i : Fin 6 => ({i} : Finset (Fin 6))).getD j ∅).card
        ≤ 0 + W.card := by
    intro W
    refine le_trans Finset.card_biUnion_le ?_
    rw [zero_add, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [sup]
    split_ifs <;> simp
  refine ⟨by simp, ?_, cnt, ?_, ?_⟩
  · intro j x y hxy
    by_cases h : j < 6
    · have k := hxy ⟨j, h⟩ (by rw [sup, dif_pos h]; simp)
      rw [getD_six _ _ j h, getD_six _ _ j h]
      exact k
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  · intro W a _ b _ hab hd
    exfalso
    obtain ⟨i, hia, hib⟩ := Finset.not_disjoint_iff.1 hd
    rw [sup] at hia hib
    split_ifs at hia hib with p q
    · rw [Finset.mem_singleton] at hia hib
      exact hab (Fin.mk.inj_iff.1 (hia.symm.trans hib))
    all_goals simp at hia hib
  · intro j c
    by_cases h : j < 6
    · obtain ⟨x, hx⟩ := not_input ⟨j, h⟩ c
      exact ⟨x, by rw [getD_six _ _ j h]; exact hx⟩
    · obtain ⟨x, hx⟩ := not_const c
      refine ⟨x, ?_⟩
      rw [List.getD_eq_default _ _ (by simp; omega)]
      exact hx

def Le (u v : List Bool) : Prop := u.length = v.length ∧ ∀ j, u.getD j false = true → v.getD j false = true

theorem mono (gs : List Gate) : ∀ u v : List Bool, (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    Le u v → Le (gs.foldl step u) (gs.foldl step v) := by
  induction gs with
  | nil => intro u v _ h; exact h
  | cons g gs ih =>
    intro u v ok h
    refine ih (step u g) (step v g) (fun a ha => ok a (List.mem_cons_of_mem _ ha)) ?_
    refine ⟨by simp [step, h.1], fun j => ?_⟩
    by_cases ej : j = u.length
    · have a : (step u g).getD j false = g.op.eval (g.inputs.map fun i => u.getD i false) := by
        rw [ej]; exact snoc_eq _ _ _
      have b : (step v g).getD j false = g.op.eval (g.inputs.map fun i => v.getD i false) := by
        rw [ej, h.1]; exact snoc_eq _ _ _
      rw [a, b]
      rcases ok g List.mem_cons_self with o | o
      · rw [o]
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
        rintro k y ⟨i, hi, rfl⟩
        exact h.2 i (k _ ⟨i, hi, rfl⟩)
      · rw [o]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
        rintro ⟨y, ⟨i, hi, rfl⟩, k⟩
        exact ⟨_, ⟨i, hi, rfl⟩, h.2 i k⟩
    · have a : (step u g).getD j false = u.getD j false := snoc_ne _ _ _ _ ej
      have b : (step v g).getD j false = v.getD j false := snoc_ne _ _ _ _ (by rw [← h.1]; exact ej)
      rw [a, b]
      exact h.2 j

theorem cost_sum (gs : List Gate) : (gs.map cost).sum ≤ gs.length ∧
    ((gs.map cost).sum = gs.length → ∀ g ∈ gs, g.op ≠ GateOp.not) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have one : cost g ≤ 1 := by
      unfold cost
      split <;> omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨by omega, fun e a ha => ?_⟩
    have i1 := ih.1
    rcases List.mem_cons.1 ha with r | r
    · rw [r]
      intro o
      have z : cost g = 0 := by simp [cost, o]
      omega
    · exact ih.2 (by omega) a r

theorem lower (t : ℕ) (h : HasCircuitSize 6 f t) : 7 ≤ t := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  by_contra small
  have len : C.gates.length ≤ 6 := by
    have k : C.gates.length ≤ t := hsz
    omega
  have ev : ∀ x, (C.gates.foldl step (List.ofFn x)).getD C.output false = f x := hev
  by_cases five : (C.gates.map cost).sum ≤ 5
  · obtain ⟨x, hx⟩ := inv_all C.gates 0 _ _ ok (by omega) inv_start C.output
    exact hx (ev x)
  · have cs := cost_sum C.gates
    have c1 := cs.1
    have nonot := cs.2 (by omega)
    have ops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      have k : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
        simpa using (ok g hg).1
      rcases k with k | k | k
      · exact Or.inl k
      · exact Or.inr k
      · exact absurd k (nonot g hg)
    have start : Le (List.ofFn fun _ : Fin 6 => false) (List.ofFn fun _ : Fin 6 => true) := by
      refine ⟨by simp, fun j k => ?_⟩
      by_cases hj : j < 6
      · rw [getD_six _ _ j hj]
      · rw [List.getD_eq_default _ _ (by simp; omega)] at k
        exact absurd k (by simp)
    have m := (mono C.gates _ _ ops start).2 C.output
    rw [ev, ev] at m
    have lo : f (fun _ => false) = true := by decide
    have hi : f (fun _ => true) = false := by decide
    rw [lo, hi] at m
    exact absurd (m rfl) (by simp)

def circuit : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [3, 0]⟩,
    ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem upper : HasCircuitSize 6 f 7 := by
  refine ⟨circuit, ?_, le_refl 7, ?_⟩
  · intro g hg
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with r | r | r | r | r | r | r <;> subst r <;> simp
  · unfold f
    decide

end PEqualNP.Outside.V_meta_77531__k7_aux

theorem PEqualNP.Outside.V_meta_77531__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4395194341375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4395194341375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77531__k7_aux.upper, PEqualNP.Outside.V_meta_77531__k7_aux.lower⟩
