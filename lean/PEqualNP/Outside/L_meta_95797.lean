import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Choose
import PEqualNP.Defs.ComparatorBank

namespace PEqualNP.Outside.L_meta_95797
open ComparatorBank Finset

private def sep {α : Type} (e : Bool) (i j : α) (f : α → Bool) : Prop :=
  f i = !e ∧ f j = e

private theorem splitAnd : ∀ e a b c d : Bool,
    (a && b) = !e → (c && d) = e →
    (a = !e ∧ c = e) ∨ (b = !e ∧ d = e) := by decide

private theorem splitOr : ∀ e a b c d : Bool,
    (a || b) = !e → (c || d) = e →
    (a = !e ∧ c = e) ∨ (b = !e ∧ d = e) := by decide

-- Replacing the last gate on a frontier by its parents adds at most one wire.
private theorem frontier {n : Nat} (B : List ((Fin n → Bool) → Bool))
    (G : List Gate) (hp : Positive G) (hw : WellFormed B G)
    (e : Bool) (x : Fin n → Bool) (y : Fin n → Fin n → Bool) (J : Finset (Fin n))
    (hb : ∀ f ∈ B, ∀ a ∈ J, ∀ b ∈ J, sep e x (y a) f → sep e x (y b) f → a = b)
    (P : Finset Nat) (hP : ∀ w ∈ P, w < B.length + G.length)
    (hJ : ∀ j ∈ J, ∃ w ∈ P, sep e x (y j) (fun z => evalWire B G z w)) :
    J.card ≤ P.card + G.length := by
  induction G using List.reverseRecOn generalizing P with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hP ⊢
    classical
    choose f hfP hf using hJ
    refine card_le_card_of_injOn (fun j => if h : j ∈ J then f j h else 0) ?_ ?_
    · intro j hj
      change j ∈ J at hj
      dsimp only
      rw [dif_pos hj]
      exact hfP j hj
    · intro a ha b hb' heq
      change a ∈ J at ha
      change b ∈ J at hb'
      dsimp only at heq
      rw [dif_pos ha, dif_pos hb'] at heq
      have hlt := hP _ (hfP a ha)
      have heval (z : Fin n → Bool) : evalWire B [] z (f a ha) = B[f a ha] z := by
        simp [evalWire, wireVals, List.getD_eq_getElem, hlt]
      apply hb _ (List.getElem_mem hlt) a ha b hb'
      · simpa only [sep, heval] using hf a ha
      · have h := hf b hb'
        rw [← heq] at h
        simpa only [sep, heval] using h
  | append_singleton G g ih =>
    let L := B.length + G.length
    have hplen (z : Fin n → Bool) : (wireVals B G z).length = L := by
      unfold wireVals L
      have aux (V : List Bool) (G : List Gate) :
          (G.foldl (fun vals g => vals ++ [gateVal vals g]) V).length = V.length + G.length := by
        induction G generalizing V with
        | nil => simp
        | cons g G ih => simp [ih]; omega
      simp [aux]
    have hpos : Positive G := fun h hh => hp h (List.mem_append_left _ hh)
    have hwell : WellFormed B G := by
      intro j
      have h := hw ⟨j.val, by simpa using Nat.lt_succ_of_lt j.isLt⟩
      simpa [List.getElem_append_left j.isLt] using h
    have ha : g.a < L := by
      have h := (hw ⟨G.length, by simp⟩).1
      simpa [L, List.getElem_append_right] using h
    have hgb : g.b < L := by
      have h := (hw ⟨G.length, by simp⟩).2
      simpa [L, List.getElem_append_right] using h
    have hvals (z) : wireVals B (G ++ [g]) z = wireVals B G z ++ [gateVal (wireVals B G z) g] := by
      simp [wireVals, List.foldl_append]
    have hold (z) (w) (hh : w < L) : evalWire B (G ++ [g]) z w = evalWire B G z w := by
      unfold evalWire
      rw [hvals, List.getD_append _ _ _ _ (by rwa [hplen])]
    have hlast (z) : evalWire B (G ++ [g]) z L = gateVal (wireVals B G z) g := by
      unfold evalWire
      rw [hvals, List.getD_append_right _ _ _ _ (by rw [hplen]), hplen]
      simp
    have hnot := hp g (by simp)
    have hsplit (j) (hj : sep e x (y j) (fun z => evalWire B (G ++ [g]) z L)) :
        sep e x (y j) (fun z => evalWire B G z g.a) ∨
        sep e x (y j) (fun z => evalWire B G z g.b) := by
      simp only [sep, hlast] at hj
      unfold sep evalWire
      cases he : g.op with
      | and =>
        simp only [gateVal, he] at hj
        exact splitAnd _ _ _ _ _ hj.1 hj.2
      | or =>
        simp only [gateVal, he] at hj
        exact splitOr _ _ _ _ _ hj.1 hj.2
      | not => exact False.elim (hnot he)
    by_cases hLP : L ∈ P
    · let Q := insert g.a (insert g.b (P.erase L))
      have hQ : ∀ w ∈ Q, w < B.length + G.length := by
        intro w h
        simp only [Q, mem_insert, mem_erase] at h
        rcases h with rfl | rfl | ⟨hne, hmem⟩
        · exact ha
        · exact hgb
        · have := hP w hmem
          simp only [List.length_append, List.length_singleton] at this
          change w < L
          omega
      have hcover : ∀ j ∈ J, ∃ w ∈ Q, sep e x (y j) (fun z => evalWire B G z w) := by
        intro j hj
        obtain ⟨w, hw, hs⟩ := hJ j hj
        by_cases heq : w = L
        · subst w
          rcases hsplit j hs with h | h
          · exact ⟨g.a, by simp [Q], h⟩
          · exact ⟨g.b, by simp [Q], h⟩
        · have hm : w ∈ Q := by simp [Q, heq, hw]
          exact ⟨w, hm, by simpa only [sep, hold _ _ (hQ w hm)] using hs⟩
      have h := ih hpos hwell Q hQ hcover
      have hc := card_insert_le (s := insert g.b (P.erase L)) (a := g.a)
      have hc' := card_insert_le (s := P.erase L) (a := g.b)
      have her := card_erase_of_mem hLP
      change Q.card ≤ _ at hc
      simp only [List.length_append, List.length_singleton]
      have := card_pos.mpr ⟨L, hLP⟩
      omega
    · have hsmall (w) (hw : w ∈ P) : w < B.length + G.length := by
        have := hP w hw
        have : w ≠ L := fun heq => hLP (heq ▸ hw)
        simp only [List.length_append, List.length_singleton] at *
        change w < L
        omega
      have h := ih hpos hwell P hsmall (by
        intro j hj
        obtain ⟨w, hw, hs⟩ := hJ j hj
        exact ⟨w, hw, by simpa only [sep, hold _ _ (hsmall w hw)] using hs⟩)
      simp only [List.length_append, List.length_singleton]
      omega

private def fiber {n : Nat} (A : Finset (Fin n)) (p : Fin n → Fin n) (l : Fin n) :=
  A.filter (fun j => p j = l)

-- A history map sends each flipped input to the lane carrying its extra bit.
-- A lane not carrying the representative's extra bit sees at most one witness.
private def witness {n : Nat} (H : List (Fin n → Fin n)) (S : Finset (Fin n)) : Prop :=
  S.Nonempty → ∃ i ∈ S, ∃ J : Finset (Fin n), J ⊆ S.erase i ∧ S.card ≤ 2 ^ J.card ∧
    ∀ h ∈ H, ∀ a ∈ J, ∀ b ∈ J, h a = h b → h a ≠ h i → a = b

private def stateInv {n : Nat} (A : Finset (Fin n)) (H : List (Fin n → Fin n))
    (p : Fin n → Fin n) : Prop :=
  (∀ h ∈ H, ∀ a b, h a = h b → p a = p b) ∧ ∀ l, witness H (fiber A p l)

private theorem witness_union {n : Nat} {H : List (Fin n → Fin n)}
    {S T : Finset (Fin n)} (hs : witness H S) (ht : witness H T)
    (hcross : ∀ h ∈ H, ∀ a ∈ S, ∀ b ∈ T, h a ≠ h b)
    (hdis : Disjoint S T) : witness H (S ∪ T) := by
  classical
  by_cases hS : S.Nonempty
  · by_cases hT : T.Nonempty
    · obtain ⟨is, his, Js, hJs, hcs, hsepS⟩ := hs hS
      obtain ⟨it, hit, Jt, hJt, hct, hsepT⟩ := ht hT
      have build (U V : Finset (Fin n)) (i j : Fin n) (J K : Finset (Fin n))
          (hi : i ∈ U) (hj : j ∈ V) (hJ : J ⊆ U.erase i)
          (hc : U.card ≤ 2 ^ J.card) (hk : V.card ≤ 2 ^ K.card)
          (hkj : K.card ≤ J.card)
          (hd : Disjoint U V) (hx : ∀ h ∈ H, ∀ a ∈ U, ∀ b ∈ V, h a ≠ h b)
          (hsep : ∀ h ∈ H, ∀ a ∈ J, ∀ b ∈ J, h a = h b → h a ≠ h i → a = b) :
          witness H (U ∪ V) := by
        intro _
        have hjU : j ∉ U := fun hh => Finset.disjoint_left.mp hd hh hj
        have hjJ : j ∉ J := fun hh => hjU (Finset.mem_of_mem_erase (hJ hh))
        refine ⟨i, mem_union_left _ hi, insert j J, ?_, ?_, ?_⟩
        · intro a ha
          rcases mem_insert.mp ha with rfl | ha
          · exact mem_erase.mpr ⟨fun he => hjU (he ▸ hi), mem_union_right _ hj⟩
          · obtain ⟨hne, hm⟩ := mem_erase.mp (hJ ha)
            exact mem_erase.mpr ⟨hne, mem_union_left _ hm⟩
        · rw [card_insert_of_notMem hjJ, pow_succ]
          have hpow : 2 ^ K.card ≤ (2 : Nat) ^ J.card := Nat.pow_le_pow_right (by decide) hkj
          have hsum := card_union_le U V
          omega
        · intro h hh a ha b hb he hn
          rcases mem_insert.mp ha with hja | ha <;> rcases mem_insert.mp hb with hjb | hb
          · exact hja.trans hjb.symm
          · exact False.elim (hx h hh b (Finset.mem_of_mem_erase (hJ hb)) a (hja.symm ▸ hj) he.symm)
          · exact False.elim (hx h hh a (Finset.mem_of_mem_erase (hJ ha)) b (hjb.symm ▸ hj) he)
          · exact hsep h hh a ha b hb he hn
      by_cases hh : Jt.card ≤ Js.card
      · exact build S T is it Js Jt his hit hJs hcs hct hh hdis hcross hsepS
      · rw [union_comm]
        exact build T S it is Jt Js hit his hJt hct hcs (by omega) hdis.symm
          (fun h hh a ha b hb => (hcross h hh b hb a ha).symm) hsepT
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hT] using hs
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hS] using ht

private theorem pushState {n : Nat} {A : Finset (Fin n)} {H : List (Fin n → Fin n)}
    {p : Fin n → Fin n} (hinv : stateInv A H p) (f : Fin n → Fin n)
    (hf : ∀ l, (∃ a, ∀ j, f j = l ↔ j = a) ∨
      (∃ a b, a ≠ b ∧ ∀ j, f j = l ↔ j = a ∨ j = b) ∨ (∀ j, f j ≠ l)) :
    stateInv A ((f ∘ p) :: H) (f ∘ p) := by
  have hW (l : Fin n) : witness H (fiber A (f ∘ p) l) := by
    rcases hf l with ⟨a, ha⟩ | ⟨a,b,hab,hh⟩ | hh
    · have he : fiber A (f ∘ p) l = fiber A p a := by ext j; simp [fiber, ha]
      rw [he]
      exact hinv.2 a
    · have he : fiber A (f ∘ p) l = fiber A p a ∪ fiber A p b := by
        ext j
        simp [fiber, hh, and_or_left]
      rw [he]
      have hneq : ∀ x ∈ fiber A p a, ∀ y ∈ fiber A p b, p x ≠ p y := by
        intro x hx y hy
        simp only [fiber, mem_filter] at hx hy
        rw [hx.2, hy.2]
        exact hab
      exact witness_union (hinv.2 a) (hinv.2 b)
        (fun h hh x hx y hy heq => hneq x hx y hy (hinv.1 h hh x y heq))
        (Finset.disjoint_left.mpr (fun x hx hy => hneq x hx x hy rfl))
    · have he : fiber A (f ∘ p) l = ∅ := by ext j; simp [fiber, hh]
      simp [he, witness]
  refine ⟨?_, ?_⟩
  · intro h hh a b he
    rcases List.mem_cons.mp hh with rfl | hh
    · exact he
    · exact congrArg f (hinv.1 h hh a b he)
  · intro l hs
    obtain ⟨i, hi, J, hJ, hc, hp⟩ := hW l hs
    refine ⟨i, hi, J, hJ, hc, ?_⟩
    intro h hh a ha b hb he hn
    rcases List.mem_cons.mp hh with rfl | hh
    · have ha' := Finset.mem_of_mem_erase (hJ ha)
      simp only [fiber, mem_filter] at hi ha'
      exact False.elim (hn (ha'.2.trans hi.2.symm))
    · exact hp h hh a ha b hb he hn

private def norm (e x : Bool) : Bool := if e then x else !x

private def turn {n : Nat} (e : Bool) (c : Fin n × Fin n) := if e then c else c.swap

private theorem diagComp {n : Nat} (v : Fin n → Bool) (a : Fin n) :
    applyComp v (a,a) = v := by
  funext l
  by_cases h : l = a <;> simp [applyComp, h]

private theorem norm_apply {n : Nat} (e : Bool) (v : Fin n → Bool) (c : Fin n × Fin n) :
    (fun l => norm e (applyComp v c l)) = applyComp (fun l => norm e (v l)) (turn e c) := by
  funext l
  rcases c with ⟨a,b⟩
  cases e with
  | true => rfl
  | false =>
    by_cases hab : a = b
    · subst b
      simp [turn, diagComp]
    · by_cases ha : l = a <;> by_cases hb : l = b <;>
        simp_all [norm, turn, applyComp, Bool.not_and, Bool.not_or, Bool.and_comm, Bool.or_comm]

-- The movement of an extra bit depends only on its old lane and the baseline.
private def jump {n : Nat} (a b : Fin n) (u v : Bool) (j : Fin n) :=
  if a = b then j else if j = a then (if v then a else b)
    else if j = b then (if u then a else b) else j

private theorem jump_fibers {n : Nat} (a b : Fin n) (u v : Bool) (l : Fin n) :
    (∃ a', ∀ j, jump a b u v j = l ↔ j = a') ∨
      (∃ a' b', a' ≠ b' ∧ ∀ j, jump a b u v j = l ↔ j = a' ∨ j = b') ∨
      (∀ j, jump a b u v j ≠ l) := by
  by_cases h : a = b
  · exact Or.inl ⟨l, by simp [jump, h]⟩
  · by_cases ha : l = a
    · subst l
      cases u <;> cases v
      · right; right; intro j
        by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [jump, Ne.symm h]
      · left; refine ⟨a, ?_⟩; intro j
        by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [jump, Ne.symm h]
      · left; refine ⟨b, ?_⟩; intro j
        by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [jump, Ne.symm h]
      · right; left; refine ⟨a, b, h, ?_⟩; intro j
        by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [jump, Ne.symm h]
    · by_cases hb : l = b
      · subst l
        cases u <;> cases v
        · right; left; refine ⟨a, b, h, ?_⟩; intro j
          by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [jump, Ne.symm h]
        · left; refine ⟨b, ?_⟩; intro j
          by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [jump, Ne.symm h]
        · left; refine ⟨a, ?_⟩; intro j
          by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [jump, Ne.symm h]
        · right; right; intro j
          by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [jump, Ne.symm h]
      · left
        refine ⟨l, ?_⟩
        intro j
        by_cases hja : j = a <;> by_cases hjb : j = b <;> cases u <;> cases v <;>
          simp_all [jump, Ne.symm ha, Ne.symm hb]

private def extra {n : Nat} (v w : Fin n → Bool) (j : Fin n) : Prop :=
  v j = false ∧ ∀ l, w l = if l = j then true else v l

private theorem moveExtra {n : Nat} (v w : Fin n → Bool) (j : Fin n) (h : extra v w j)
    (a b : Fin n) :
    extra (applyComp v (a,b)) (applyComp w (a,b)) (jump a b (v a) (v b) j) := by
  obtain ⟨hj, hw⟩ := h
  by_cases hab : a = b
  · subst b
    simpa [diagComp, jump] using (show extra v w j from ⟨hj, hw⟩)
  · have hba := Ne.symm hab
    by_cases hja : j = a
    · subst j
      cases hv : v b <;> refine ⟨?_, fun l => ?_⟩
      all_goals
        first | (simp [jump, applyComp, hab, hba, hj, hv] <;> done)
              | by_cases hla : l = a <;> by_cases hlb : l = b <;>
                  simp_all [jump, applyComp, hw]
    · by_cases hjb : j = b
      · subst j
        cases hv : v a <;> refine ⟨?_, fun l => ?_⟩
        all_goals
          first | (simp [jump, applyComp, hab, hba, hj, hv] <;> done)
                | by_cases hla : l = a <;> by_cases hlb : l = b <;>
                    simp_all [jump, applyComp, hw]
      · refine ⟨by simp [jump, applyComp, hab, hja, hjb, hj], fun l => ?_⟩
        by_cases hla : l = a <;> by_cases hlb : l = b <;>
          simp_all [jump, applyComp, hw, Ne.symm hja, Ne.symm hjb]

private def sample {n : Nat} (e : Bool) (base : Fin n → Bool) (j l : Fin n) :=
  if l = j then e else base l

private def tracks {n : Nat} (A : Finset (Fin n)) (e : Bool) (base : Fin n → Bool)
    (N : Network n) (p : Fin n → Fin n) : Prop :=
  ∀ j ∈ A, extra (fun l => norm e (run N base l))
    (fun l => norm e (run N (sample e base j) l)) (p j)

private theorem run_snoc {n : Nat} (N : Network n) (x : Fin n → Bool) (c : Fin n × Fin n) :
    run (N ++ [c]) x = applyComp (run N x) c := by
  simp [run, List.foldl_append]

private theorem traceNet {n : Nat} (A : Finset (Fin n)) (e : Bool) (base : Fin n → Bool)
    (hA : ∀ j ∈ A, base j = !e) (N : Network n) :
    ∃ H p, stateInv A H p ∧ tracks A e base N p ∧
      ∀ t, t ≤ N.length → ∃ q ∈ H, tracks A e base (N.take t) q := by
  induction N using List.reverseRecOn with
  | nil =>
    refine ⟨[id], id, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro h hh a b he
      simp at hh
      simpa [hh] using he
    · intro l hl
      have he : fiber A id l = {l} := by
        obtain ⟨j, hj⟩ := hl
        have hjl : j ∈ A ∧ j = l := by simpa [fiber] using hj
        ext k
        have hmem : l ∈ A := hjl.2 ▸ hjl.1
        simp [fiber]
        exact fun hk => hk.symm ▸ hmem
      rw [he]
      exact ⟨l, by simp, ∅, by simp⟩
    · intro j hj
      refine ⟨?_, fun l => ?_⟩
      · cases e <;> simp_all [norm, run, hA j hj]
      · by_cases hl : l = j <;> cases e <;> simp [norm, run, sample, hl]
    · intro t ht
      exact ⟨id, by simp, by simpa using (show tracks A e base [] id from by
        intro j hj
        refine ⟨?_, fun l => ?_⟩
        · cases e <;> simp_all [norm, run, hA j hj]
        · by_cases hl : l = j <;> cases e <;> simp [norm, run, sample, hl])⟩
  | append_singleton N c ih =>
    obtain ⟨H, p, hInv, hTr, hHist⟩ := ih
    let d := turn e c
    let f := jump d.1 d.2 (norm e (run N base d.1)) (norm e (run N base d.2))
    have hf : tracks A e base (N ++ [c]) (f ∘ p) := by
      intro j hj
      simp only [run_snoc, norm_apply, Function.comp_apply]
      exact moveExtra _ _ _ (hTr j hj) d.1 d.2
    refine ⟨(f ∘ p) :: H, f ∘ p, pushState hInv f (jump_fibers _ _ _ _), hf, ?_⟩
    intro t ht
    by_cases hs : t ≤ N.length
    · obtain ⟨q, hq, htr⟩ := hHist t hs
      exact ⟨q, List.mem_cons_of_mem _ hq, by simpa only [List.take_append_of_le_length hs]⟩
    · have he : t = (N ++ [c]).length := by simp at ht ⊢; omega
      exact ⟨f ∘ p, by simp, by rwa [he, List.take_length]⟩

private theorem norm_true (e : Bool) : norm e e = true := by cases e <;> decide
private theorem norm_false (e : Bool) : norm e (!e) = false := by cases e <;> decide

private theorem commonLane {n : Nat} {A : Finset (Fin n)} {e : Bool} {base : Fin n → Bool}
    {N : Network n} {p : Fin n → Fin n} (hs : Sorts N) (ht : tracks A e base N p)
    {a b : Fin n} (ha : a ∈ A) (hb : b ∈ A) : p a = p b := by
  have aux (a b : Fin n) (ha : a ∈ A) (hb : b ∈ A) (hlt : p a < p b) : False := by
    have haa := (ht a ha).2 (p a)
    have hab := (ht a ha).2 (p b)
    have hba := (ht b hb).2 (p a)
    have hbb := (ht b hb).2 (p b)
    rw [if_pos rfl] at haa hbb
    rw [if_neg (ne_of_gt hlt), (ht b hb).1] at hab
    rw [if_neg (ne_of_lt hlt), (ht a ha).1] at hba
    have hs' := hs (sample e base a) (p a) (p b) hlt.le
    have hs'' := hs (sample e base b) (p a) (p b) hlt.le
    cases e <;> simp_all [norm] <;> exact (by decide : ¬ (true ≤ false)) (by assumption)
  rcases lt_trichotomy (p a) (p b) with h | h | h
  · exact False.elim (aux a b ha hb h)
  · exact h
  · exact False.elim (aux b a hb ha h)

private theorem bank_prefix {n : Nat} (N : Network n) (f : (Fin n → Bool) → Bool)
    (hm : f ∈ bank N) : ∃ t ≤ N.length, ∃ l, ∀ x, f x = run (N.take t) x l := by
  simp only [bank, List.mem_append, List.mem_map, List.mem_flatMap] at hm
  rcases hm with ⟨l, _, rfl⟩ | ⟨t, _, ht⟩
  · exact ⟨0, Nat.zero_le _, l, fun _ => rfl⟩
  · have ht' := t.isLt
    simp only [compOut, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨t.val + 1, Nat.succ_le_of_lt ht', N[t.val].1, fun x => ?_⟩
      rw [List.take_succ_eq_append_getElem ht', run_snoc]
      simp [applyComp]
    · refine ⟨t.val + 1, Nat.succ_le_of_lt ht', N[t.val].2, fun x => ?_⟩
      rw [List.take_succ_eq_append_getElem ht', run_snoc]
      by_cases h : N[t.val].2 = N[t.val].1
      · simp [applyComp, h]
      · simp [applyComp, h]

private theorem sampleBound {n : Nat} (N : Network n) (hs : Sorts N)
    (A : Finset (Fin n)) (hA : A.Nonempty) (e : Bool) (base : Fin n → Bool)
    (hb : ∀ j ∈ A, base j = !e) (k : Nat)
    (htarget : ∀ i ∈ A, ∀ j ∈ A, del i k (sample e base j) = if j = i then !e else e) :
    ∃ i : Fin n, ∀ G : List Gate,
      WellFormed (bank N) G → Positive G → Computes (bank N) G (del i k) →
      Nat.clog 2 A.card - 1 ≤ G.length := by
  obtain ⟨H, p, hInv, hTr, hHist⟩ := traceNet A e base hb N
  obtain ⟨a, ha⟩ := hA
  have heq : fiber A p (p a) = A := by
    ext j
    simp only [fiber, mem_filter, and_iff_left_iff_imp]
    exact fun hj => commonLane hs hTr hj ha
  have hW := hInv.2 (p a)
  rw [heq] at hW
  obtain ⟨i, hi, J, hJ, hc, hsep⟩ := hW ⟨a, ha⟩
  refine ⟨i, fun G hw hp hcomp => ?_⟩
  obtain ⟨w, hw', heval⟩ := hcomp
  have hbase (f : (Fin n → Bool) → Bool) (hf : f ∈ bank N) (a : Fin n) (ha : a ∈ J)
      (b : Fin n) (hb : b ∈ J) (hsa : sep e (sample e base i) (sample e base a) f)
      (hsb : sep e (sample e base i) (sample e base b) f) : a = b := by
    obtain ⟨t, ht, l, hl⟩ := bank_prefix N f hf
    obtain ⟨q, hq, htr⟩ := hHist t ht
    have falseNorm := congrArg (norm e) (hsa.1)
    have hi' := (htr i hi).2 l
    dsimp only at hi'
    rw [hl, norm_false, hi'] at falseNorm
    have hli : l ≠ q i := by intro he; simp [he] at falseNorm
    rw [if_neg hli] at falseNorm
    have loc (j) (hj : j ∈ J) (hh : f (sample e base j) = e) : l = q j := by
      have ht' := congrArg (norm e) hh
      have hj' := (htr j (mem_of_mem_erase (hJ hj))).2 l
      dsimp only at hj'
      rw [hl, norm_true, hj'] at ht'
      by_contra hn
      rw [if_neg hn, falseNorm] at ht'
      contradiction
    have hla := loc a ha hsa.2
    have hlb := loc b hb hsb.2
    exact hsep q hq a ha b hb (hla.symm.trans hlb) (fun he => hli (hla.trans he))
  have hcard := frontier (bank N) G hp hw e (sample e base i) (sample e base) J
    hbase {w} (by simpa using hw') (by
      intro j hj
      have hj' := mem_erase.mp (hJ hj)
      refine ⟨w, by simp, ?_, ?_⟩
      · dsimp only
        rw [heval, htarget i hi i hi, if_pos rfl]
      · dsimp only
        rw [heval, htarget i hi j hj'.2, if_neg hj'.1])
  have hlog := Nat.clog_le_of_le_pow hc
  simp at hcard
  omega

private theorem delCard {n : Nat} (i : Fin n) (k : Nat) (x : Fin n → Bool) :
    del i k x = decide (k ≤ (univ.filter (fun j => j ≠ i ∧ x j = true)).card) := by
  unfold del
  have hc := (List.nodup_finRange n).card_eq_countP (P := fun j => j ≠ i ∧ x j = true)
  have he : (List.finRange n).toFinset = (univ : Finset (Fin n)) := by ext; simp
  rw [he] at hc
  congr 1
  rw [hc]
  congr 1

private def baseline {n : Nat} (A : Finset (Fin n)) (e : Bool) (j : Fin n) :=
  if j ∈ A then !e else e

private theorem targetHigh {n k : Nat} (A : Finset (Fin n)) (hc : A.card = n-k+1)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin n) (hi : i ∈ A) (j : Fin n) (hj : j ∈ A) :
    del i k (sample true (baseline A true) j) = if j = i then !true else true := by
  rw [delCard]
  have hcc := card_compl A
  simp only [Fintype.card_fin, hc] at hcc
  by_cases hji : j = i
  · subst j
    have he : univ.filter (fun a => a ≠ i ∧ sample true (baseline A true) i a = true) = Aᶜ := by
      ext a
      by_cases ha : a = i
      · subst a; simp [hi]
      · simp [sample, baseline, ha]
    rw [he, hcc, if_pos rfl]
    exact decide_eq_false_iff_not.mpr (by omega)
  · have he : univ.filter (fun a => a ≠ i ∧ sample true (baseline A true) j a = true) =
        insert j Aᶜ := by
      ext a
      by_cases hai : a = i
      · subst a; simp [hi, Ne.symm hji]
      · by_cases haj : a = j <;> simp [sample, baseline, hai, haj, hji]
    rw [he, card_insert_of_notMem (by simpa using hj), hcc, if_neg hji]
    exact decide_eq_true_eq.mpr (by omega)

private theorem targetLow {n k : Nat} (A : Finset (Fin n)) (hc : A.card = k+1)
    (hk : 1 ≤ k) (i : Fin n) (hi : i ∈ A) (j : Fin n) (hj : j ∈ A) :
    del i k (sample false (baseline A false) j) = if j = i then !false else false := by
  rw [delCard]
  have he : univ.filter (fun a => a ≠ i ∧ sample false (baseline A false) j a = true) =
        (A.erase j).erase i := by
    ext a
    by_cases haj : a = j <;> simp [sample, baseline, haj, and_assoc]
  rw [he]
  by_cases hji : j = i
  · subst j
    rw [erase_idem, card_erase_of_mem hi, hc, if_pos rfl]
    exact decide_eq_true_eq.mpr (by omega)
  · rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hji, hi⟩), card_erase_of_mem hj, hc, if_neg hji]
    exact decide_eq_false_iff_not.mpr (by omega)

private theorem chooseActive {n m : Nat} (h : m ≤ n) (hp : 0 < m) :
    ∃ A : Finset (Fin n), A.Nonempty ∧ A.card = m := by
  let A := (univ : Finset (Fin m)).map (Fin.castLEEmb h)
  have hc : A.card = m := by simp [A]
  exact ⟨A, card_pos.mp (hc ▸ hp), hc⟩

theorem main (n : Nat) (N : Network n) (hs : Sorts N)
    (k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    ∃ i : Fin n, ∀ G : List Gate,
      WellFormed (bank N) G → Positive G → Computes (bank N) G (del i k) →
      Nat.clog 2 (max (n-k+1) (k+1)) - 1 ≤ G.length := by
  by_cases h : k+1 ≤ n-k+1
  · rw [max_eq_left h]
    obtain ⟨A, hA, hc⟩ := chooseActive (n := n) (m := n-k+1) (by omega) (by omega)
    simpa only [hc] using sampleBound N hs A hA true (baseline A true)
      (fun j hj => if_pos hj) k (targetHigh A hc hk (by omega))
  · rw [max_eq_right (by omega)]
    obtain ⟨A, hA, hc⟩ := chooseActive (n := n) (m := k+1) (by omega) (by omega)
    simpa only [hc] using sampleBound N hs A hA false (baseline A false)
      (fun j hj => if_pos hj) k (targetLow A hc hk)

end PEqualNP.Outside.L_meta_95797

theorem PEqualNP.Outside.L_meta_95797 :
    ∀ (n : Nat) (N : PEqualNP.ComparatorBank.Network n), PEqualNP.ComparatorBank.Sorts N →
      ∀ k : Nat, 1 ≤ k → k ≤ n - 1 →
        ∃ i : Fin n, ∀ gates : List PEqualNP.ComparatorBank.Gate,
          PEqualNP.ComparatorBank.WellFormed (PEqualNP.ComparatorBank.bank N) gates →
          PEqualNP.ComparatorBank.Positive gates →
          PEqualNP.ComparatorBank.Computes (PEqualNP.ComparatorBank.bank N) gates (PEqualNP.ComparatorBank.del i k) →
          Nat.clog 2 (max (n - k + 1) (k + 1)) - 1 ≤ gates.length := by
  exact PEqualNP.Outside.L_meta_95797.main
