import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_30909_aux

inductive Tree
  | leaf (colour : Nat)
  | fork (row mask : Nat) (yes no : Tree)

abbrev Domain := Nat → Nat → Bool
def initial (N : List (List Nat)) : Domain := fun v w =>
  if 3 ≤ (N.getD v []).toFinset.card then (N.getD v []).contains w else w != v && !(N.getD v []).contains w
def cut (D : Domain) (r mask : Nat) (b : Bool) : Domain := fun v w =>
  D v w && (v != r || mask.testBit w == b)
def leafOK (N : List (List Nat)) (n s t : Nat) (D : Domain) (c : Nat) : Bool :=
  c.testBit s != c.testBit t && decide (∀ v : Fin n,
    (N.getD v []).any (fun w => c.testBit w == c.testBit v.val) = true ∨
    ∀ w : Fin n, D v w = true → c.testBit w.val = c.testBit v.val)
def check (N : List (List Nat)) (n s t : Nat) : Tree → Domain → Bool
  | .leaf c,D => leafOK N n s t D c
  | .fork r m a b,D => check N n s t a (cut D r m true) && check N n s t b (cut D r m false)

theorem completeColour {N : List (List Nat)} {n s t : Nat} (f : Fin n → Fin n)
    (tree : Tree) (D : Domain) (ok : check N n s t tree D = true)
    (valid : ∀ v : Fin n, D v (f v) = true) :
    ∃ c : Nat, c.testBit s ≠ c.testBit t ∧ ∀ v : Fin n,
      (∃ w ∈ N.getD v [], c.testBit w = c.testBit v.val) ∨ c.testBit (f v).val = c.testBit v.val := by
  induction tree generalizing D with
  | leaf c =>
    change leafOK N n s t D c = true at ok
    simp only [leafOK,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
    refine ⟨c,ok.1,fun v => ?_⟩
    rcases ok.2 v with h | h
    · left
      simpa only [List.any_eq_true,beq_iff_eq] using h
    · exact Or.inr (h (f v) (valid v))
  | fork r m a b ia ib =>
    change (_ && _) = true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨ha,hb⟩ := ok
    by_cases hr : r < n
    · let bit := m.testBit (f ⟨r,hr⟩).val
      have pass : ∀ v : Fin n, cut D r m bit v (f v) = true := by
        intro v
        by_cases eq : v.val = r
        · have ev : v = ⟨r,hr⟩ := Fin.ext eq
          simpa [cut,bit,ev] using valid v
        · simp [cut,valid,eq]
      cases he : bit
      · exact ib _ hb (he ▸ pass)
      · exact ia _ ha (he ▸ pass)
    · apply ia _ ha
      intro v
      have diff := show v.val ≠ r by omega
      simp [cut,valid,diff]

theorem walk {N M : List (List Nat)} {n s t : Nat} (hs : s < n) (ht : t < n)
    (ext : ∀ v : Nat, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (tree : Tree) (ok : check N n s t tree (initial N) = true) :
    ∃ p q : Nat → Nat, p 0 = s ∧ q 0 = t ∧
      (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧ ∀ i j, p i ≠ q j := by
  classical
  have extra (v : Fin n) : ∃ w : Fin n, w.val ∈ M.getD v [] ∧ initial N v w = true := by
    obtain ⟨inc,good,large⟩ := ext v v.isLt
    by_cases rich : 3 ≤ (N.getD v []).toFinset.card
    · obtain ⟨w,mem⟩ := Finset.card_pos.mp (show 0 < (N.getD v []).toFinset.card by omega)
      have old := List.mem_toFinset.mp mem
      have wm := inc w old
      refine ⟨⟨w,(good w wm).1⟩,wm,?_⟩
      unfold initial
      rw [if_pos rich]
      exact List.contains_iff_mem.mpr old
    · have nsub : ¬ (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := fun sub =>
        (by have := Finset.card_le_card sub; omega)
      obtain ⟨w,hw,hn⟩ := Finset.not_subset.mp nsub
      have wm := List.mem_toFinset.mp hw
      obtain ⟨bound,diff⟩ := good w wm
      refine ⟨⟨w,bound⟩,wm,?_⟩
      unfold initial
      rw [if_neg rich]
      simpa [diff] using (show w ∉ N.getD v [] from fun h => hn (List.mem_toFinset.mpr h))
  choose f mem valid using extra
  obtain ⟨colour,sep,keep⟩ := completeColour f tree _ ok valid
  have successor (v : Fin n) : ∃ w : Fin n, w.val ∈ M.getD v [] ∧ colour.testBit w.val = colour.testBit v.val := by
    rcases keep v with ⟨w,hw,hc⟩ | h
    · have edge := (ext v v.isLt).1 w hw
      exact ⟨⟨w,((ext v v.isLt).2.1 w edge).1⟩,edge,hc⟩
    · exact ⟨f v,mem v,h⟩
  choose step edge colourStep using successor
  let path (v : Fin n) (i : Nat) := Nat.iterate step i v
  have next (v : Fin n) (i : Nat) : path v (i+1) = step (path v i) := Function.iterate_succ_apply' step i v
  have constant (v : Fin n) (i : Nat) : colour.testBit (path v i).val = colour.testBit v.val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [next,colourStep,ih]
  let u : Fin n := ⟨s,hs⟩
  let v : Fin n := ⟨t,ht⟩
  refine ⟨fun i => (path u i).val,fun i => (path v i).val,rfl,rfl,?_,?_⟩
  · intro i
    change (path u (i+1)).val ∈ M.getD (path u i).val [] ∧ (path v (i+1)).val ∈ M.getD (path v i).val []
    rw [next,next]
    exact ⟨edge _,edge _⟩
  · intro i j eq
    exact sep ((constant u i).symm.trans ((congrArg (Nat.testBit colour) eq).trans (constant v j)))

end PEqualNP.Outside.L_lib_30909_aux

namespace PEqualNP.Outside.L_lib_30909_aux
theorem template_credit_kokoro_aya_L_lib_28962 : True := trivial
def cert : Tree :=
  (.fork 19 998644 (.leaf 49931) (.fork 15 1045386 (.leaf 1045386) (.fork 18 474356 (.leaf 574219)
  (.fork 14 1012618 (.leaf 1012618) (.fork 19 1015824 (.leaf 32751) (.fork 18 491536 (.leaf 557039)
  (.fork 13 48359 (.leaf 48359) (.fork 17 212212 (.leaf 836363) (.fork 17 229392 (.leaf 819183)
  (.fork 3 996234 (.leaf 996234) (.fork 19 999440 (.leaf 49135) (.fork 18 475152 (.leaf 573423)
  (.fork 17 213008 (.leaf 835567) (.fork 13 64743 (.leaf 64743) (.fork 9 999298 (.leaf 999298)
  (.fork 12 56551 (.leaf 56551) (.fork 11 52455 (.leaf 52455) (.fork 16 81140 (.leaf 967435) (.fork 16 98320
  (.leaf 950255) (.fork 16 81936 (.leaf 966639) (.fork 10 50407 (.leaf 50407) (.fork 4 15604 (.leaf 1032971)
  (.fork 4 49176 (.leaf 999399) (.fork 7 49401 (.leaf 999174) (.fork 3 14 (.leaf 14) (.fork 2 49383
  (.leaf 49383) (.fork 6 49273 (.leaf 999302) (.fork 0 991249 (.leaf 57326) (.fork 0 49177 (.leaf 999398)
  (.fork 8 983426 (.leaf 983426) (.fork 1 49379 (.leaf 49379) (.fork 1 983074 (.leaf 983074) (.fork 5 49209
  (.leaf 999366) (.fork 9 50147 (.fork 19 998428 (.leaf 50147) (.fork 9 999408 (.leaf 49167) (.fork 9 1016592
  (.leaf 31983) (.fork 9 1000208 (.leaf 48367) (.fork 18 474140 (.leaf 574435) (.fork 15 49166 (.leaf 49166)
  (.fork 17 211996 (.leaf 836579) (.fork 1 61675 (.leaf 61675) (.fork 1 50411 (.leaf 50411) (.fork 14 16398
  (.leaf 16398) (.fork 16 80924 (.leaf 967651) (.fork 0 785 (.leaf 1047790) (.fork 15 1033002 (.leaf 1033002)
  (.fork 14 1000234 (.leaf 1000234) (.fork 5 992049 (.leaf 56526) (.fork 3 983850 (.leaf 983850)
  (.fork 8 983330 (.leaf 983330) (.fork 7 998385 (.fork 15 50190 (.leaf 50190) (.fork 14 17422 (.leaf 17422)
  (.fork 3 1038 (.leaf 1038) (.fork 5 999345 (.fork 15 49230 (.leaf 49230) (.fork 7 992241 (.leaf 56334)
  (.fork 14 1000270 (.leaf 1000270) (.fork 10 993030 (.leaf 993030) (.fork 10 1141 (.leaf 1047434)
  (.fork 7 51449 (.leaf 997126) (.fork 11 1036046 (.leaf 1036046) (.leaf 1044230)))))))) (.fork 15 1045450
  (.leaf 1045450) (.fork 7 992241 (.leaf 56334) (.fork 10 993030 (.leaf 993030) (.fork 10 1077
  (.leaf 1047498) (.fork 7 51449 (.leaf 997126) (.fork 11 1036046 (.leaf 1036046) (.leaf 1044230)))))))))))
  (.fork 2 998150 (.leaf 998150) (.fork 15 1048458 (.leaf 1048458) (.fork 5 15537 (.leaf 1033038)
  (.leaf 1048522)))))))))))))))))))))) (.fork 19 983824 (.leaf 64751) (.fork 18 459536 (.leaf 589039)
  (.fork 17 197392 (.leaf 851183) (.fork 13 65511 (.leaf 65511) (.fork 1 998530 (.leaf 998530) (.fork 4 784
  (.leaf 1047791) (.fork 16 66320 (.leaf 982255) (.fork 15 49166 (.leaf 49166) (.fork 12 57319 (.leaf 57319)
  (.fork 14 16398 (.leaf 16398) (.fork 11 53223 (.leaf 53223) (.fork 0 785 (.leaf 1047790) (.fork 15 1033002
  (.leaf 1033002) (.fork 14 1000234 (.leaf 1000234) (.fork 5 992049 (.leaf 56526) (.fork 3 983850
  (.leaf 983850) (.fork 8 49635 (.leaf 49635) (.fork 8 998786 (.leaf 998786) (.fork 10 51175 (.leaf 51175)
  (.fork 2 50151 (.leaf 50151) (.fork 15 51082 (.leaf 51082) (.fork 14 18314 (.leaf 18314) (.fork 3 1930
  (.leaf 1930) (.fork 7 50169 (.leaf 998406) (.fork 6 50041 (.leaf 998534) (.fork 5 998577 (.fork 15 49998
  (.leaf 49998) (.fork 10 992373 (.leaf 56202) (.fork 11 1035146 (.leaf 1035146) (.leaf 60298))))
  (.fork 15 1045450 (.leaf 1045450) (.fork 10 992309 (.leaf 56266) (.fork 11 1035210 (.leaf 1035210)
  (.leaf 60362))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.L_lib_30909_aux

theorem PEqualNP.Outside.L_lib_30909 : (
let N : List (List ℕ) := [[1, 5], [2, 8], [3, 10], [4, 14], [0, 16], [1, 6], [2, 7], [1, 2], [2, 9], [2, 3], [3, 11], [4, 12], [3, 13], [3, 4], [4, 15], [0, 4], [0, 17], [1, 18], [0, 19], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N M _ ext
  exact PEqualNP.Outside.L_lib_30909_aux.walk (N:=N) (M:=M) (n:=20) (s:=1) (t:=4) (by decide) (by decide) ext PEqualNP.Outside.L_lib_30909_aux.cert (by decide +kernel)
