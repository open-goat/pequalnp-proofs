import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_30999_aux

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

end PEqualNP.Outside.L_lib_30999_aux

namespace PEqualNP.Outside.L_lib_30999_aux
theorem template_credit_kokoro_aya_L_lib_28962 : True := trivial
def cert : Tree :=
  (.fork 14 403693165225 (.leaf 146062648662) (.fork 14 403374463657 (.leaf 146381350230)
  (.fork 14 403691985577 (.leaf 146063828310) (.fork 37 512707482964 (.leaf 37048330923)
  (.fork 37 202928686416 (.leaf 346827127471) (.fork 37 512707480916 (.leaf 37048332971)
  (.fork 34 375268530517 (.leaf 174487283370) (.fork 34 31129993552 (.leaf 518625820335)
  (.fork 34 340908792149 (.leaf 208847021738) (.fork 14 382252113409 (.leaf 167503700478)
  (.fork 36 253352540842 (.leaf 253352540842) (.fork 36 128815301288 (.leaf 420940512599)
  (.fork 14 193273551873 (.leaf 356482262014) (.fork 36 128495289000 (.leaf 421260524887)
  (.fork 36 346285974186 (.leaf 346285974186) (.fork 31 236172672170 (.leaf 236172672170)
  (.fork 31 449365191851 (.leaf 449365191851) (.fork 7 440183618731 (.leaf 440183618731)
  (.fork 7 172339799210 (.leaf 172339799210) (.fork 7 206699537578 (.leaf 206699537578) (.fork 6 403185818197
  (.leaf 146569995690) (.fork 36 127775277952 (.leaf 421980535935) (.fork 14 476741393665 (.leaf 73014420222)
  (.fork 34 24696062336 (.leaf 525059751551) (.fork 6 386005950037 (.leaf 163749863850)
  (.fork 30 476690840875 (.leaf 476690840875) (.fork 30 207941051434 (.leaf 207941051434)
  (.fork 31 2856362154 (.leaf 2856362154) (.fork 7 708878506 (.leaf 708878506) (.fork 28 403185818517
  (.leaf 146569995370) (.fork 34 22724739424 (.leaf 527031074463) (.fork 28 385469079189 (.leaf 164286734698)
  (.fork 14 403366239201 (.leaf 146389574686) (.fork 36 128488309728 (.leaf 421267504159)
  (.fork 6 402648947285 (.leaf 147106866602) (.fork 10 375268529492 (.leaf 174487284395)
  (.fork 34 512707481941 (.leaf 37048331946) (.fork 37 249066161824 (.leaf 300689652063)
  (.fork 10 111623014048 (.leaf 438132799839) (.fork 10 375268527444 (.leaf 174487286443)
  (.fork 28 540624771733 (.leaf 9131042154) (.fork 6 540624771669 (.leaf 9131042218) (.fork 5 440720489771
  (.leaf 440720489771) (.fork 5 34531746858 (.leaf 34531746858) (.fork 5 68723713066 (.leaf 68723713066)
  (.fork 23 475113782731 (.leaf 475113782731) (.fork 23 77858907466 (.leaf 77858907466) (.fork 30 1631625258
  (.leaf 1631625258) (.fork 31 2705367210 (.leaf 2705367210) (.fork 23 9676301642 (.leaf 9676301642)
  (.fork 7 557883562 (.leaf 557883562) (.fork 5 21012522 (.leaf 21012522) (.fork 23 8954881034
  (.leaf 8954881034) (.fork 21 540809321445 (.leaf 8946492442) (.fork 34 22726115672 (.leaf 527029698215)
  (.fork 37 249074353832 (.leaf 300681460055) (.fork 10 111635400360 (.leaf 438120413527)
  (.fork 21 523948220069 (.leaf 25807593818) (.fork 30 1617600554 (.leaf 1617600554) (.fork 31 2691342506
  (.leaf 2691342506) (.fork 23 15376394 (.leaf 15376394) (.fork 7 543858858 (.leaf 543858858)
  (.fork 6 403181621844 (.leaf 146574192043) (.fork 28 540620577301 (.leaf 9135236586) (.fork 5 6987818
  (.leaf 6987818) (.fork 9 150290102954 (.leaf 150290102954) (.fork 21 541107116709 (.leaf 8648697178)
  (.fork 14 541163084793 (.leaf 8592729094) (.leaf 24576)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.L_lib_30999_aux

theorem PEqualNP.Outside.L_lib_30999 : (
let N : List (List ℕ) := [[11, 12, 38], [2, 15], [16, 17], [22, 23], [24, 25], [29, 30], [7, 8], [8, 31], [32, 33], [35, 36], [0, 37], [1, 12, 13, 38], [2, 13, 14], [1, 2, 14], [1, 2], [2, 3], [3, 17, 18], [4, 18, 19], [3, 19, 20], [4, 20, 21], [3, 4, 21], [3, 4], [4, 5, 23], [4, 5], [5, 25, 26], [6, 26, 27], [5, 27, 28], [5, 6, 28], [5, 6], [6, 7, 30], [6, 7], [8, 9], [9, 33, 34], [9, 10, 34], [9, 10], [0, 10, 36], [0, 10], [0, 1], [2, 13, 14]]
∀ M : List (List ℕ), M.length = 39 →
  (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 32 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N M _ ext
  exact PEqualNP.Outside.L_lib_30999_aux.walk (N:=N) (M:=M) (n:=39) (s:=13) (t:=32) (by decide) (by decide) ext PEqualNP.Outside.L_lib_30999_aux.cert (by decide +kernel)
