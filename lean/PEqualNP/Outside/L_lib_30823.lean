import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_30823_aux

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

end PEqualNP.Outside.L_lib_30823_aux

namespace PEqualNP.Outside.L_lib_30823_aux
theorem template_credit_kokoro_aya_L_lib_28962 : True := trivial
def cert : Tree :=
  (.fork 10 210834 (.leaf 51309) (.fork 11 52197 (.leaf 52197) (.fork 1 209810 (.leaf 52333) (.fork 17 208912
  (.leaf 53231) (.fork 16 77840 (.leaf 184303) (.fork 4 12304 (.leaf 249839) (.fork 13 12288 (.leaf 249855)
  (.fork 3 2056 (.leaf 2056) (.fork 11 199702 (.fork 9 62441 (.leaf 199702) (.fork 10 200594 (.leaf 200594)
  (.fork 8 61929 (.leaf 200214) (.fork 7 61673 (.leaf 200470) (.fork 6 61545 (.leaf 200598) (.fork 3 13068
  (.leaf 249075) (.fork 5 61481 (.leaf 200662) (.fork 0 61449 (.leaf 200694) (.fork 15 61448 (.leaf 200695)
  (.fork 0 4113 (.leaf 258030) (.fork 4 20496 (.leaf 241647) (.fork 14 28680 (.leaf 233463) (.fork 4 36880
  (.leaf 225263) (.fork 11 198678 (.fork 9 63465 (.leaf 198678) (.fork 8 62953 (.leaf 199190) (.fork 7 62697
  (.leaf 199446) (.fork 1 199570 (.leaf 199570) (.fork 6 62569 (.leaf 199574) (.fork 3 13320 (.leaf 248823)
  (.fork 0 62473 (.leaf 199670) (.fork 5 62505 (.leaf 199638) (.fork 15 62472 (.leaf 199671) (.fork 14 29704
  (.leaf 232439) (.fork 11 199686 (.fork 9 62457 (.leaf 199686) (.fork 8 61945 (.leaf 200198) (.fork 7 61689
  (.leaf 200454) (.fork 6 61561 (.leaf 200582) (.fork 4 13084 (.leaf 249059) (.fork 4 13336 (.leaf 248807)
  (.fork 5 61497 (.leaf 200646) (.fork 11 134150 (.fork 9 127993 (.leaf 134150) (.fork 8 127481
  (.leaf 134662) (.fork 7 127225 (.leaf 134918) (.fork 6 127097 (.leaf 135046) (.fork 5 127033 (.leaf 135110)
  (.fork 0 126985 (.leaf 135158) (.fork 16 78620 (.leaf 183523) (.fork 16 128024 (.leaf 134119)
  (.fork 9 259065 (.fork 11 3078 (.leaf 3078) (.fork 16 79002 (.leaf 183141) (.fork 16 78906 (.leaf 183237)
  (.fork 17 199668 (.leaf 199668) (.fork 17 200468 (.leaf 200468) (.fork 4 13466 (.leaf 248677)
  (.fork 4 13370 (.leaf 248773) (.fork 3 13450 (.leaf 248693) (.fork 3 13354 (.leaf 248789) (.fork 15 63370
  (.leaf 198773) (.fork 17 248804 (.leaf 248804) (.fork 3 207628 (.leaf 207628) (.fork 13 63459
  (.leaf 198684) (.fork 10 5139 (.leaf 257004) (.fork 10 218130 (.leaf 44013) (.fork 15 60430 (.leaf 60430)
  (.fork 15 62506 (.leaf 199637) (.fork 10 5171 (.leaf 256972) (.fork 5 13117 (.leaf 249026) (.fork 16 78942
  (.leaf 183201) (.fork 15 125966 (.leaf 125966) (.fork 15 62542 (.leaf 199601) (.fork 10 5363 (.leaf 256780)
  (.leaf 249730)))))))))))))))))))))))) (.fork 2 209942 (.leaf 52201) (.fork 13 62437 (.leaf 199706)
  (.fork 3 207882 (.leaf 207882) (.fork 10 218130 (.leaf 44013) (.fork 1 217106 (.leaf 45037) (.fork 12 54245
  (.leaf 207898) (.fork 14 27404 (.leaf 27404) (.fork 2 217110 (.leaf 45033) (.fork 14 224266 (.leaf 224266)
  (.fork 10 234514 (.leaf 27629) (.fork 1 233490 (.leaf 28653) (.fork 2 233494 (.leaf 28649) (.fork 15 257034
  (.leaf 257034) (.fork 10 201747 (.leaf 60396) (.fork 0 60173 (.leaf 60173) (.fork 0 135185 (.leaf 126958)
  (.fork 10 201778 (.leaf 60365) (.fork 5 60205 (.leaf 60205) (.fork 1 200754 (.leaf 61389) (.fork 1 4115
  (.leaf 258028) (.fork 15 60172 (.leaf 60172) (.fork 2 200758 (.leaf 61385) (.fork 15 257066 (.leaf 257066)
  (.fork 5 200753 (.leaf 61390) (.fork 6 200274 (.leaf 200274) (.fork 7 59565 (.leaf 59565) (.fork 7 62125
  (.leaf 200018) (.fork 15 61262 (.leaf 61262) (.fork 2 4981 (.leaf 257162) (.leaf 61289)))))))))))))))))))))))))))))))))))))))
  (.fork 4 144538 (.leaf 117605) (.fork 4 13370 (.leaf 248773) (.fork 17 199668 (.leaf 199668)
  (.fork 17 200468 (.leaf 200468) (.fork 3 144522 (.leaf 117621) (.fork 3 13354 (.leaf 248789)
  (.fork 15 194442 (.leaf 67701) (.fork 17 248804 (.leaf 248804) (.fork 3 207628 (.leaf 207628)
  (.fork 16 117732 (.leaf 117732) (.fork 16 69396 (.leaf 69396) (.fork 13 63459 (.leaf 198684) (.fork 10 5139
  (.leaf 257004) (.fork 10 218130 (.leaf 44013) (.fork 15 62478 (.leaf 199665) (.fork 15 62506 (.leaf 199637)
  (.fork 10 5171 (.leaf 256972) (.fork 1 4147 (.leaf 257996) (.fork 1 217106 (.leaf 45037) (.fork 5 13117
  (.leaf 249026) (.fork 4 13406 (.leaf 248737) (.fork 13 242915 (.leaf 19228) (.fork 3 13390 (.leaf 248753)
  (.fork 15 62542 (.leaf 199601) (.fork 10 5363 (.leaf 256780) (.leaf 249730))))))))))))))))))))))))))))))))))
  (.fork 3 210058 (.leaf 52085) (.fork 3 13354 (.leaf 248789) (.fork 10 218130 (.leaf 44013) (.fork 15 259978
  (.leaf 2165) (.fork 10 201747 (.leaf 60396) (.fork 15 62478 (.leaf 199665) (.fork 15 62506 (.leaf 199637)
  (.fork 10 201779 (.leaf 60364) (.fork 1 200755 (.leaf 61388) (.fork 1 217106 (.leaf 45037) (.fork 17 199668
  (.leaf 199668) (.fork 17 216852 (.leaf 216852) (.fork 4 3060 (.leaf 3060) (.fork 4 20244 (.leaf 20244)
  (.fork 5 200753 (.leaf 61390) (.fork 14 227210 (.leaf 34933) (.fork 17 233488 (.leaf 28655)
  (.fork 10 234514 (.leaf 27629) (.fork 5 60205 (.leaf 60205) (.fork 15 256780 (.leaf 256780) (.leaf 199601))))))))))))))))))))))))))))))))
  (.fork 1 258299 (.leaf 3844) (.fork 9 259065 (.leaf 3078) (.leaf 53217))))))))))))))))) (.fork 13 60389
  (.leaf 60389) (.fork 9 54265 (.leaf 207878) (.fork 10 208770 (.leaf 208770) (.fork 8 53753 (.leaf 208390)
  (.fork 7 53497 (.leaf 208646) (.fork 4 2844 (.leaf 2844) (.fork 4 53272 (.leaf 208871) (.fork 6 53369
  (.leaf 208774) (.fork 5 53305 (.leaf 208838) (.fork 3 11020 (.leaf 11020) (.fork 0 53273 (.leaf 208870)
  (.fork 1 250107 (.fork 13 12036 (.leaf 12036) (.fork 9 55289 (.leaf 206854) (.fork 4 5144 (.leaf 256999)
  (.fork 8 54777 (.leaf 207366) (.fork 7 54521 (.leaf 207622) (.fork 6 54393 (.leaf 207750) (.fork 5 54329
  (.leaf 207814) (.fork 0 54297 (.leaf 207846) (.fork 4 3068 (.fork 10 259075 (.leaf 3068) (.fork 0 256781
  (.leaf 256781) (.fork 10 209954 (.leaf 52189) (.fork 1 258051 (.leaf 4092) (.fork 1 208930 (.leaf 53213)
  (.fork 5 60205 (.leaf 60205) (.fork 9 13296 (.leaf 248847) (.fork 8 12784 (.leaf 249359) (.fork 7 12528
  (.leaf 249615) (.fork 12 251403 (.leaf 10740) (.fork 2 13300 (.leaf 248843) (.fork 9 3064 (.leaf 3064)
  (.fork 13 11302 (.leaf 11302) (.fork 4 52286 (.leaf 52286) (.fork 5 208929 (.leaf 53214) (.fork 4 52318
  (.leaf 52318) (.leaf 256869))))))))))))))))) (.fork 13 125925 (.leaf 125925) (.fork 9 119801 (.leaf 142342)
  (.fork 8 119289 (.leaf 142854) (.fork 7 119033 (.leaf 143110) (.fork 6 118905 (.leaf 143238)
  (.fork 16 68380 (.leaf 68380) (.fork 16 119832 (.leaf 142311) (.fork 5 118841 (.leaf 143302)
  (.fork 0 118809 (.leaf 143334) (.fork 4 5146 (.fork 13 256997 (.leaf 256997) (.fork 9 250873 (.leaf 11270)
  (.fork 8 250361 (.leaf 11782) (.fork 10 5170 (.leaf 256973) (.fork 7 250105 (.leaf 12038) (.fork 1 12291
  (.leaf 249852) (.fork 1 4146 (.leaf 257997) (.fork 6 249977 (.leaf 12166) (.fork 17 199452 (.leaf 199452)
  (.fork 17 250904 (.leaf 11239) (.fork 10 62467 (.leaf 199676) (.fork 5 256813 (.leaf 256813)
  (.fork 9 209904 (.leaf 52239) (.fork 6 208450 (.leaf 208450) (.fork 7 256173 (.leaf 256173) (.leaf 208194))))))))))))))))
  (.fork 16 68604 (.fork 10 193539 (.leaf 68604) (.fork 0 191245 (.leaf 191245) (.fork 10 144418
  (.leaf 117725) (.fork 5 125741 (.leaf 125741) (.fork 9 78832 (.leaf 183311) (.fork 1 192515 (.leaf 69628)
  (.fork 1 143394 (.leaf 118749) (.fork 8 78320 (.leaf 183823) (.fork 7 78064 (.leaf 184079) (.fork 2 78836
  (.leaf 183307) (.fork 9 68600 (.leaf 68600) (.fork 13 11302 (.leaf 11302) (.fork 16 117822 (.leaf 117822)
  (.fork 5 143393 (.leaf 118750) (.fork 16 117854 (.leaf 117854) (.leaf 191333))))))))))))))))
  (.fork 13 191461 (.leaf 191461) (.fork 9 185337 (.leaf 76806) (.fork 8 184825 (.leaf 77318) (.fork 10 70706
  (.leaf 191437) (.fork 7 184569 (.leaf 77574) (.fork 1 12291 (.leaf 249852) (.fork 1 69682 (.leaf 192461)
  (.fork 6 184441 (.leaf 77702) (.fork 17 199452 (.leaf 199452) (.fork 17 185368 (.leaf 76775)
  (.fork 10 62467 (.leaf 199676) (.fork 5 191277 (.leaf 191277) (.fork 9 144368 (.leaf 117775)
  (.fork 6 208450 (.leaf 208450) (.fork 7 125101 (.leaf 125101) (.leaf 208194))))))))))))))))))))))))))))))))))))
  (.fork 13 207746 (.leaf 207746) (.fork 9 61409 (.leaf 61409) (.leaf 11270))))))))))))))))))))))))
end PEqualNP.Outside.L_lib_30823_aux

theorem PEqualNP.Outside.L_lib_30823 : (
let N : List (List ℕ) := [[1, 5], [2, 10], [3, 11], [4, 14], [0, 16], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [4, 15], [0, 4], [0, 17], [0, 1]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N M _ ext
  exact PEqualNP.Outside.L_lib_30823_aux.walk (N:=N) (M:=M) (n:=18) (s:=11) (t:=12) (by decide) (by decide) ext PEqualNP.Outside.L_lib_30823_aux.cert (by decide +kernel)
