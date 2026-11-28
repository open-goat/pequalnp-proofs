import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1900_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical
def extend (f : List α → Gate → α) (w : List α) (g : Gate) := w++[f w g]
def run (f : List α → Gate → α) (w : List α) (gs : List Gate) := gs.foldl (extend f) w
theorem appendRun (f : List α → Gate → α) (w) (gs more : List Gate) : run f w (gs++more)=run f (run f w gs) more := by simp [run]
theorem runLength (f : List α → Gate → α) (w) (gs : List Gate) : (run f w gs).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih => change (run f (extend f w g) gs).length=_;rw [ih];simp [extend];omega
theorem kept (f : List α → Gate → α) (w) (gs : List Gate) (d : α) {i} (h : i<w.length) :
    (run f w gs).getD i d=w.getD i d := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run f (extend f w g) gs).getD i d=_
    rw [ih (extend f w g) (by simp [extend];omega)];exact List.getD_append _ _ _ _ h
theorem atGate (f : List α → Gate → α) (w) (C : Circuit) (d : α) {j} (hj : j<C.size) :
    (run f w C.gates).getD (w.length+j) d=f (run f w (C.gates.take j)) (gateAt C j) := by
  have len : (C.gates.take j).length=j := by simp [List.length_take,show j≤C.gates.length from hj.le]
  have decomp : C.gates=(C.gates.take j++[gateAt C j])++C.gates.drop (j+1) := by
    change j<C.gates.length at hj
    have e : gateAt C j=C.gates[j] := by simp [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    rw [e,←List.take_succ_eq_append_getElem (l:=C.gates) (i:=j) hj,List.take_append_drop]
  conv_lhs => rw [decomp,appendRun]
  rw [kept _ _ _ _ (by simp [runLength,len])]
  rw [appendRun];change ((run f w (C.gates.take j))++[_]).getD _ d=_
  have p : (run f w (C.gates.take j)).length=w.length+j := by rw [runLength,len]
  rw [←p,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self];rfl
theorem atParent (f : List α → Gate → α) (w) (C : Circuit) (d : α) {j i} (hj : j≤C.size) (lt : i<w.length+j) :
    (run f w (C.gates.take j)).getD i d=(run f w C.gates).getD i d := by
  conv_rhs => rw [←List.take_append_drop j C.gates,appendRun]
  symm;apply kept;rw [runLength,List.length_take,Nat.min_eq_left (show j≤C.gates.length from hj)];exact lt
def opEval (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)
def worth (C : Circuit) (x : List Bool) (i : Nat) := (C.wires x).getD i false
theorem worthInput (C : Circuit) (x : List Bool) {i} (h : i<x.length) : worth C x i=x.getD i false := kept opEval x C.gates false h
theorem worthGate (C : Circuit) (x : List Bool) (back : ReadsBack x.length C) {j} (hj : j<C.size)
    {a b} (parents : (gateAt C j).inputs=[a,b]) :
    worth C x (x.length+j)=(gateAt C j).op.eval [worth C x a,worth C x b] := by
  change (run opEval x C.gates).getD _ false=_
  rw [atGate _ _ _ _ hj];unfold opEval
  simp only [parents,List.map_cons,List.map_nil];rw [atParent _ _ _ _ hj.le (back j hj a (by simp [parents])),atParent _ _ _ _ hj.le (back j hj b (by simp [parents]))];rfl
theorem pairInputs {l : List Nat} (sz : l.length=2) : ∃a b,l=[a,b] := by
  cases l with
  | nil => simp at sz
  | cons a l => cases l with
    | nil => simp at sz
    | cons b l => cases l <;> simp_all
end PEqualNP.Outside.L_lib_1900_aux

namespace PEqualNP.Outside.L_lib_1900_aux

structure Diagram (α : Type) [DecidableEq α] (raw total : Nat) where
  supp : Nat → Finset α
  level : Nat → Nat
  leaf : ∀ w < raw, (supp w).card ≤ 1
  node : ∀ w, raw ≤ w → w < total → ∃ a b, a<w ∧ b<w ∧ level a<level w ∧ level b<level w ∧
    supp w=supp a ∪ supp b

namespace Diagram
variable {α : Type} [DecidableEq α] {raw total : Nat} (N : Diagram α raw total)
theorem slots (d : Nat) (w : Nat) (hw : w<total) (depth : N.level w≤d) : (N.supp w).card≤2^d := by
  induction d generalizing w with
  | zero =>
    by_cases h : w<raw
    · simpa using N.leaf w h
    · obtain ⟨a,b,_,_,al,_,_⟩:=N.node w (by omega) hw;omega
  | succ d ih =>
    by_cases h : w<raw
    · exact (N.leaf w h).trans (Nat.one_le_pow _ _ (by decide))
    obtain ⟨a,b,aw,bw,al,bl,eq⟩:=N.node w (by omega) hw
    have aa:=ih a (by omega) (by omega)
    have bb:=ih b (by omega) (by omega)
    rw [eq,pow_succ]
    have := Finset.card_union_le (N.supp a) (N.supp b);omega

theorem privatePath (d w : Nat) (hw : w<total) (depth : N.level w≤d) (z : α) (hz : z∈N.supp w) :
    ∃ T : Finset Nat, (∀ v∈T, raw≤v ∧ v≤w ∧ z∈N.supp v ∧ N.supp v ⊆ N.supp w) ∧
      T.card≤d ∧ (N.supp w).card+2^(d-T.card) ≤ 2^d+1 := by
  induction d generalizing w with
  | zero =>
    have h : w<raw := by
      by_contra! h;obtain ⟨_,_,_,_,l,_,_⟩:=N.node w h hw;omega
    exact ⟨∅,by simp,by simp,by simpa using N.leaf w h⟩
  | succ d ih =>
    by_cases h : w<raw
    · exact ⟨∅,by simp,by simp,by simp;have := N.leaf w h;omega⟩
    obtain ⟨a,b,aw,bw,al,bl,eq⟩:=N.node w (by omega) hw
    suffices grow : ∀ a b, a<w → b<w → N.level a≤d → N.level b≤d →
        N.supp w=N.supp a ∪ N.supp b → z∈N.supp a →
        ∃ T : Finset Nat, (∀ v∈T, raw≤v ∧ v≤w ∧ z∈N.supp v ∧ N.supp v ⊆ N.supp w) ∧
          T.card≤d+1 ∧ (N.supp w).card+2^(d+1-T.card)≤2^(d+1)+1 by
      rcases Finset.mem_union.mp (eq ▸ hz) with za|zb
      · exact grow a b aw bw (by omega) (by omega) eq za
      · exact grow b a bw aw (by omega) (by omega) (eq.trans (Finset.union_comm ..)) zb
    intro a b aw bw al bl both za
    obtain ⟨T,prop,td,bound⟩:=ih a (by omega) al za
    have fresh : w∉T := fun hm => (Nat.not_le_of_lt aw) (prop w hm).2.1
    refine ⟨insert w T,?_,by rw [Finset.card_insert_of_notMem fresh];omega,?_⟩
    · intro v hv;rcases Finset.mem_insert.mp hv with rfl|mem
      · exact ⟨by omega,le_rfl,hz,Finset.Subset.rfl⟩
      · obtain ⟨vr,va,m,sg⟩:=prop v mem
        exact ⟨vr,by omega,m,sg.trans (both ▸ Finset.subset_union_left)⟩
    · rw [Finset.card_insert_of_notMem fresh,show d+1-(T.card+1)=d-T.card by omega,pow_succ,both]
      have sb:=N.slots d b (by omega) bl
      have := Finset.card_union_le (N.supp a) (N.supp b);omega

end Diagram
end PEqualNP.Outside.L_lib_1900_aux

namespace PEqualNP.Outside.L_lib_1900_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical

def token (i j : Fin n) : Fin (2*n) := ⟨2*j.val+(if j=i then 1 else 0),by split <;> omega⟩
def word (i : Fin n) := Finset.univ.image (token i)
theorem wordCard (i : Fin n) : (word i).card=n := by
  have inj : Function.Injective (token i) := by
    intro x y eq
    have h:=congrArg Fin.val eq
    change 2*x.val+(if x=i then 1 else 0) = 2*y.val+(if y=i then 1 else 0) at h
    apply Fin.ext;split at h <;> split at h <;> omega
  simp [word,Finset.card_image_of_injective _ inj]
theorem owns (i j : Fin n) : token i i  ∈  word j ↔ i=j := by
  constructor
  · intro h;obtain ⟨z,_,eq⟩:=Finset.mem_image.mp h
    have v:=congrArg Fin.val eq
    change (token j z).val = (token i i).val at v
    by_cases zj : z=j
    · subst z; simp [token] at v; exact Fin.ext (by omega)
    · simp [token,zj] at v; omega
  · rintro rfl;exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

def hot (l : Fin t) := List.ofFn (fun x : Fin t => decide (x=l))
def actualBits (t : Nat) (C : Circuit) (w : Nat) := Finset.univ.filter (fun l : Fin t => worth C (hot l) w=true)
def binaryOR (C : Circuit) := ∀ g ∈ C.gates, g.op=GateOp.or ∧ g.inputs.length=2
def shallow (t : Nat) (C : Circuit) (m : Nat) := ∃ lv : Nat → Nat,
  (∀ w<t, lv w=0) ∧ ∀ j<C.size, lv (t+j) ≤ m ∧ ∀ w ∈ (gateAt C j).inputs, lv w<lv (t+j)
def makes (n : Nat) (C : Circuit) := ReadsBack (2*n) C ∧ binaryOR C ∧
    ∀ i : Fin n, ∃ w<2*n+C.size, actualBits (2*n) C w=word i

theorem bitsRaw {C : Circuit} (x : Fin t) : actualBits t C x.val={x} := by
  ext l
  have h:=worthInput C (hot l) (i:=x.val) (by simp [hot])
  change l ∈ Finset.univ.filter (fun y : Fin t => worth C (hot y) x.val=true) ↔ _
  rw [Finset.mem_filter,Finset.mem_singleton]
  change (_ ∧ worth C (hot l) x.val=true) ↔ _
  rw [h]
  simp [hot,List.getD_eq_getElem?_getD,eq_comm (a:=x) (b:=l)]


theorem bitsNode (C : Circuit) (back : ReadsBack t C) (ors : binaryOR C) (j) (hj : j<C.size) :
    ∃ a b, (gateAt C j).inputs=[a,b] ∧
      actualBits t C (t+j)=actualBits t C a ∪ actualBits t C b := by
  have mem : gateAt C j ∈ C.gates := by
    have h : j<C.gates.length := hj
    simp [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  obtain ⟨op,len⟩:=ors _ mem
  obtain ⟨a,b,parents⟩:=pairInputs len
  refine ⟨a,b,parents,?_⟩
  ext l
  have wt:=worthGate C (hot l) (show ReadsBack (hot l).length C by simpa [hot] using back) hj parents
  simp only [hot,List.length_ofFn] at wt
  have h : worth C (hot l) (t+j) = (worth C (hot l) a || worth C (hot l) b) := by
    simpa [hot,op,GateOp.eval] using wt
  simp [actualBits,h]

theorem wireLower {n m r : Nat} {C : Circuit} (hm : makes n C) (hs : shallow (2*n) C m)
    (slack : 2^m+1-n<2^(r+1)) : n*(m-r) ≤ C.size := by
  classical
  obtain ⟨back,ors,outputs⟩:=hm
  obtain ⟨lv,base,depth⟩:=hs
  let N : Diagram (Fin (2*n)) (2*n) (2*n+C.size) := {
    supp := actualBits (2*n) C, level := lv,
    leaf := fun w bound => by rw [bitsRaw (C:=C) (⟨w,bound⟩ : Fin (2*n))];simp,
    node := fun w isgate lim => by
      let j:=w-2*n
      have eq : 2*n+j=w := by dsimp [j];omega
      have hj : j<C.size := by omega
      obtain ⟨a,b,pars,eqb⟩:=bitsNode C back ors j hj
      have ma : a ∈ (gateAt C j).inputs := by simp [pars]
      have mb : b ∈ (gateAt C j).inputs := by simp [pars]
      rw [←eq];exact ⟨a,b,back j hj a ma,back j hj b mb,(depth j hj).2 a ma,(depth j hj).2 b mb,eqb⟩ }
  have each (i : Fin n) : ∃ T : Finset Nat, m-r ≤ T.card ∧ ∀ v ∈ T, 2*n ≤ v ∧ v<2*n+C.size ∧
      token i i ∈ N.supp v ∧ N.supp v ⊆ word i := by
    obtain ⟨w,hw,out⟩:=outputs i
    have dim : N.level w ≤ m := by
      by_cases raw : w<2*n
      · change lv w ≤ m;rw [base w raw];omega
      · have eq : w=2*n+(w-2*n) := by omega
        rw [eq];exact (depth _ (by omega)).1
    have wout : N.supp w=word i := out
    obtain ⟨T,sub,td,count⟩:=N.privatePath m w hw dim (token i i) (wout ▸ (owns i i).mpr rfl)
    rw [wout,wordCard] at count
    have lt : 2^(m-T.card) < (2:Nat)^(r+1) := by omega
    have lim := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:Nat))).mp lt
    exact ⟨T,by omega,fun v hv => by obtain ⟨lo,hi,mark,inc⟩:=sub v hv;exact ⟨lo,by omega,mark,wout ▸ inc⟩⟩
  choose T card props using each
  have dis : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint T := by
    intro i _ j _ ne
    rw [Function.onFun,Finset.disjoint_left]
    intro w wi wj
    exact ne ((owns i j).mp ((props j w wj).2.2.2 (props i w wi).2.2.1))
  have sub : Finset.univ.biUnion T  ⊆  Finset.Ico (2*n) (2*n+C.size) := by
    intro w hw;obtain ⟨i,_,wi⟩:=Finset.mem_biUnion.mp hw
    exact Finset.mem_Ico.mpr ⟨(props i w wi).1,(props i w wi).2.1⟩
  have upper:=Finset.card_le_card sub
  rw [Finset.card_biUnion dis,Nat.card_Ico] at upper
  have lo:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => card i)
  simpa using lo.trans upper

end PEqualNP.Outside.L_lib_1900_aux

namespace PEqualNP.Outside.L_lib_1900_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical

inductive Tree (t : Nat) where
  | leaf (i : Fin t)
  | join (a b : Tree t)
  deriving DecidableEq
namespace Tree
def ht : Tree t → Nat
  | .leaf _ => 0
  | .join a b => max a.ht b.ht + 1
def bits : Tree t → Finset (Fin t)
  | .leaf i => {i}
  | .join a b => a.bits ∪ b.bits
def nodes : Tree t → Finset (Tree t)
  | .leaf _ => ∅
  | .join a b => insert (.join a b) (a.nodes ∪ b.nodes)
def Available (B : Finset (Tree t)) (x : Tree t) := match x with
  | .leaf _ => True
  | .join a b => Tree.join a b ∈ B

structure Good (B : Finset (Tree t)) : Prop where
  gates : ∀ x ∈ B, ∃ a b, x=Tree.join a b
  closed : ∀ a b, Tree.join a b ∈ B → Available B a ∧ Available B b

def push (C : Circuit) (a b : Nat) : Circuit := ⟨C.gates++[⟨.or,[a,b]⟩],0⟩
@[simp] theorem pushedSize (C : Circuit) (a b : Nat) : (push C a b).size=C.size+1 := by simp [push,Circuit.size]
theorem oldGate (C : Circuit) (a b j : Nat) (hj : j<C.size) :
    gateAt (push C a b) j=gateAt C j := by
  unfold gateAt push
  rw [List.getD_append _ _ _ _ hj]
theorem newGate (C : Circuit) (a b : Nat) : gateAt (push C a b) C.size=⟨.or,[a,b]⟩ := by
  unfold gateAt push Circuit.size
  rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self];rfl

def levels (t : Nat) (C : Circuit) (lv : Nat → Nat) := (∀ w<t, lv w=0) ∧
  ∀ j<C.size, ∀ w ∈ (gateAt C j).inputs, lv w<lv (t+j)

structure Built (t : Nat) (B : Finset (Tree t)) (m : Nat) where
  circ : Circuit
  lv : Nat → Nat
  size : circ.size=B.card
  back : ReadsBack t circ
  ors : binaryOR circ
  levelsOK : levels t circ lv
  bounded : ∀ j<circ.size, lv (t+j) ≤ m
  has : ∀ x, Available B x → ∃ w<t+circ.size, lv w=x.ht ∧ actualBits t circ w=x.bits

theorem oldBits (C : Circuit) (a b w : Nat) (hw : w<t+C.size) :
    actualBits t (push C a b) w=actualBits t C w := by
  ext l
  have eq : worth (push C a b) (hot l) w=worth C (hot l) w := by
    change (run opEval (hot l) (C.gates++[_])).getD w false=(run opEval (hot l) C.gates).getD w false
    rw [appendRun]
    apply kept
    simpa [runLength,hot,Circuit.size] using hw
  constructor <;> intro mem <;> apply Finset.mem_filter.mpr <;> refine ⟨Finset.mem_univ _,?_⟩
  · exact eq ▸ (Finset.mem_filter.mp mem).2
  · exact eq.symm ▸ (Finset.mem_filter.mp mem).2

noncomputable def addNode {B : Finset (Tree t)} (bld : Built t B m) {u v : Tree t}
    (fresh : Tree.join u v ∉ B) (au : Available B u) (av : Available B v)
    (bound : (Tree.join u v).ht ≤ m) : Built t (insert (Tree.join u v) B) m := by
  classical
  let C:=bld.circ
  let a:= (bld.has u au).choose
  let b:= (bld.has v av).choose
  have A:= (bld.has u au).choose_spec
  have Bp:= (bld.has v av).choose_spec
  change a<t+C.size ∧ bld.lv a=u.ht ∧ actualBits t C a=u.bits at A
  change b<t+C.size ∧ bld.lv b=v.ht ∧ actualBits t C b=v.bits at Bp
  let D:=push C a b
  let rank:=fun i => if i=t+C.size then (Tree.join u v).ht else bld.lv i
  have sz : D.size=C.size+1 := pushedSize ..
  have back : ReadsBack t D := by
    intro j hj w mem
    change j<D.size at hj;rw [sz] at hj
    by_cases old : j<C.size
    · rw [show gateAt D j=gateAt C j from oldGate _ _ _ _ old] at mem
      exact bld.back j old w mem
    · have ej : j=C.size := by omega
      subst j;rw [show gateAt D C.size=_ from newGate C a b] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem;rcases mem with rfl|rfl <;> omega
  have ors : binaryOR D := by
    intro g hg
    change g ∈ C.gates++[_] at hg
    rcases List.mem_append.mp hg with h|h
    · exact bld.ors g h
    · obtain rfl:=List.mem_singleton.mp h;exact ⟨rfl,rfl⟩
  refine ⟨D,rank,?_,back,ors,⟨?_,?_⟩,?_,?_⟩
  · rw [sz,Finset.card_insert_of_notMem fresh];exact congrArg (·+1) bld.size
  · intro w hw;change (if _ then _ else _)=0;rw [if_neg (by omega)];exact bld.levelsOK.1 w hw
  · intro j hj w mw
    rw [sz] at hj
    by_cases old : j<C.size
    · have eq := oldGate C a b j old
      change w ∈ (gateAt (push C a b) j).inputs at mw;rw [eq] at mw
      have lt:=bld.back j old w mw
      simp only [rank,if_neg (show w≠t+C.size by omega),if_neg (show t+j≠t+C.size by omega)]
      exact bld.levelsOK.2 j old w mw
    · obtain rfl : j=C.size := by omega
      change w ∈ (gateAt (push C a b) C.size).inputs at mw;rw [newGate] at mw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mw
      have less : w<t+C.size := by rcases mw with rfl|rfl <;> omega
      simp only [rank,if_neg (show w≠t+C.size by omega),if_pos rfl,ht]
      rcases mw with rfl|rfl <;> omega
  · intro j hj;rw [sz] at hj
    by_cases old : j<C.size
    · simp only [rank,if_neg (show t+j≠t+C.size by omega)];exact bld.bounded j old
    · have ej : j=C.size := by omega
      simpa [rank,ej] using bound
  · intro x hx
    by_cases top : x=Tree.join u v
    · subst x
      have node:=bitsNode D back ors C.size (by omega)
      obtain ⟨l,r,par,eq⟩:=node
      change (gateAt (push C a b) C.size).inputs=[l,r] at par;rw [newGate] at par
      have vals : a=l ∧ b=r := by simpa using par
      obtain ⟨rfl,rfl⟩:=vals
      refine ⟨t+C.size,by omega,by simp [rank],?_⟩
      rw [eq,show actualBits t D a=actualBits t C a from oldBits C a b a A.1,
        show actualBits t D b=actualBits t C b from oldBits C a b b Bp.1,A.2.2,Bp.2.2];rfl
    · have was : Available B x := by cases x with
         | leaf => trivial
         | join u' v' => exact (Finset.mem_insert.mp hx).resolve_left top
      obtain ⟨w,hw,atlv,bits⟩:=bld.has x was
      change w<t+C.size at hw
      exact ⟨w,by omega,by simpa [rank,show w≠t+C.size by omega] using atlv,(oldBits C a b w hw).trans bits⟩
end Tree
end PEqualNP.Outside.L_lib_1900_aux

namespace PEqualNP.Outside.L_lib_1900_aux.Tree
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical

noncomputable def emptyBuild (t m : Nat) : Built t ∅ m := by
  let C : Circuit := ⟨[],0⟩
  refine ⟨C,fun _ => 0,rfl,?_,?_,⟨by simp,?_⟩,?_,?_⟩
  · simp [ReadsBack,C]
  · simp [binaryOR,C]
  · simp [C,Circuit.size]
  · simp [C,Circuit.size]
  · intro x hx;cases x with
    | leaf i => exact ⟨i.val,by simpa [C,Circuit.size] using i.isLt,rfl,bitsRaw _⟩
    | join a b => exact (Finset.notMem_empty _ hx).elim

theorem availableErase {B : Finset (Tree t)} {x y : Tree t} (hx : Available B x) (ne : x≠y) :
    Available (B.erase y) x := by
  cases x with
  | leaf => trivial
  | join a b => exact Finset.mem_erase.mpr ⟨ne,hx⟩

theorem compileGood (B : Finset (Tree t)) (good : Good B) (bound : ∀ x ∈ B,x.ht ≤ m) : Nonempty (Built t B m) := by
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases empty : B=∅
    · subst B;exact ⟨emptyBuild _ _⟩
    obtain ⟨root,member,largest⟩:=Finset.exists_max_image B ht (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨a,b,rfl⟩:=good.gates root member
    let top:=Tree.join a b
    have lessA : a.ht<top.ht := by simp [top,ht]
    have lessB : b.ht<top.ht := by simp [top,ht]
    have sub : B.erase top ⊂ B := Finset.erase_ssubset member
    have closed : Good (B.erase top) := by
      refine ⟨fun x hx => good.gates x (Finset.mem_of_mem_erase hx),?_⟩
      intro l r mem
      have orig:=Finset.mem_of_mem_erase mem
      have below:=largest _ orig
      change (max l.ht r.ht)+1 ≤ top.ht at below
      obtain ⟨hl,hr⟩:=good.closed l r orig
      exact ⟨availableErase hl (by intro eq; rw [eq] at below;omega),
        availableErase hr (by intro eq;rw [eq] at below;omega)⟩
    obtain ⟨built⟩:=ih _ sub closed (fun x hx => bound x (Finset.mem_of_mem_erase hx))
    obtain ⟨ha,hb⟩:=good.closed a b member
    have made:=addNode built (Finset.notMem_erase top B)
      (availableErase ha (by intro eq; rw [eq] at lessA;omega))
      (availableErase hb (by intro eq; rw [eq] at lessB;omega)) (bound _ member)
    rw [Finset.insert_erase member] at made
    exact ⟨made⟩

theorem availableOwn (x : Tree t) : Available x.nodes x := by
  cases x with
  | leaf => trivial
  | join a b => exact Finset.mem_insert_self ..
theorem availableMono {B D : Finset (Tree t)} (sub : B ⊆ D) {x : Tree t} (hx : Available B x) :
    Available D x := by cases x with | leaf => trivial | join _ _ => exact sub hx

theorem goodNodes (x : Tree t) : Good x.nodes ∧ ∀ y ∈ x.nodes, y.ht ≤ x.ht := by
  induction x with
  | leaf => simp [nodes,Good.mk,show Good (∅ : Finset (Tree t)) from ⟨by simp,by simp⟩]
  | join a b ia ib =>
    let D:=(Tree.join a b).nodes
    have la : a.nodes ⊆ D := Finset.subset_union_left.trans (Finset.subset_insert ..)
    have lb : b.nodes ⊆ D := Finset.subset_union_right.trans (Finset.subset_insert ..)
    constructor
    · constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|mem
        · exact ⟨_,_,rfl⟩
        · rcases Finset.mem_union.mp mem with h|h
          · exact ia.1.gates _ h
          · exact ib.1.gates _ h
      · intro u v h
        rcases Finset.mem_insert.mp h with eq|mem
        · cases eq;exact ⟨availableMono la (availableOwn _),availableMono lb (availableOwn _)⟩
        · rcases Finset.mem_union.mp mem with h|h
          · exact ⟨availableMono la (ia.1.closed _ _ h).1,availableMono la (ia.1.closed _ _ h).2⟩
          · exact ⟨availableMono lb (ib.1.closed _ _ h).1,availableMono lb (ib.1.closed _ _ h).2⟩
    · intro x hx;rcases Finset.mem_insert.mp hx with rfl|mem
      · rfl
      · rcases Finset.mem_union.mp mem with h|h
        · have :=ia.2 _ h;simp only [ht];omega
        · have :=ib.2 _ h;simp only [ht];omega

theorem compileRows (out : Fin n → Tree (2*n)) (row : ∀ i, (out i).bits=word i)
    (depth : ∀ i, (out i).ht ≤ m) (sz : (Finset.univ.biUnion (fun i => (out i).nodes)).card ≤ s) :
    ∃ C, makes n C ∧ shallow (2*n) C m ∧ C.size ≤ s := by
  let B:=Finset.univ.biUnion (fun i => (out i).nodes)
  have sub i : (out i).nodes ⊆ B := Finset.subset_biUnion_of_mem (fun j => (out j).nodes) (Finset.mem_univ i)
  have g : Good B := by
    constructor
    · intro x hx;obtain ⟨i,_,h⟩:=Finset.mem_biUnion.mp hx;exact (goodNodes _).1.gates _ h
    · intro l r h;obtain ⟨i,_,h⟩:=Finset.mem_biUnion.mp h
      obtain ⟨hl,hr⟩:=(goodNodes _).1.closed _ _ h
      exact ⟨availableMono (sub i) hl,availableMono (sub i) hr⟩
  obtain ⟨built⟩:=compileGood B g (by intro x hx; obtain ⟨i,_,h⟩:=Finset.mem_biUnion.mp hx; exact ((goodNodes _).2 _ h).trans (depth i))
  refine ⟨built.circ,⟨built.back,built.ors,?_⟩,⟨built.lv,built.levelsOK.1,fun j hj => ⟨built.bounded j hj,built.levelsOK.2 j hj⟩⟩,built.size ▸ sz⟩
  intro i
  obtain ⟨w,hw,_,val⟩:=built.has _ (availableMono (sub i) (availableOwn _))
  exact ⟨w,hw,val.trans (row i)⟩

end PEqualNP.Outside.L_lib_1900_aux.Tree

namespace PEqualNP.Outside.L_lib_1900_aux.Tree
open scoped Classical
def fold (f : Nat → Tree t) : Nat → Nat → Tree t
  | 0,s => f s
  | d+1,s => .join (fold f d s) (fold f d (s+2^d))

theorem foldAgree (d s) {f g : Nat → Tree t} (h : ∀ j, s ≤ j → j<s+2^d → f j=g j) :
    fold f d s=fold g d s := by
  induction d generalizing s with
  | zero => exact h s le_rfl (by simp)
  | succ d ih =>
    rw [fold,fold];congr 1
    · exact ih s (fun j lo hi => h j lo (by rw [pow_succ];omega))
    · exact ih _ (fun j lo hi => h j (by omega) (by rw [pow_succ];omega))

theorem foldBits (f : Nat → Tree t) (d s) (l : Fin t) :
    l ∈ (fold f d s).bits ↔ ∃ j, s ≤ j ∧ j<s+2^d ∧ l ∈ (f j).bits := by
  induction d generalizing s with
  | zero =>
    simp only [fold,pow_zero]
    constructor
    · intro h;exact ⟨s,le_rfl,by omega,h⟩
    · rintro ⟨j,lo,hi,h⟩;have e : j=s := by omega
      simpa [e] using h
  | succ d ih =>
    simp only [fold,bits,Finset.mem_union,ih,pow_succ]
    constructor
    · rintro (⟨j,lo,hi,h⟩|⟨j,lo,hi,h⟩) <;> exact ⟨j,by omega,by omega,h⟩
    · rintro ⟨j,lo,hi,h⟩;by_cases part : j<s+2^d
      · exact Or.inl ⟨j,lo,part,h⟩
      · exact Or.inr ⟨j,by omega,by omega,h⟩

theorem foldDepth (f : Nat → Tree t) (d s) (h : ∀ j, s ≤ j → j<s+2^d → (f j).ht ≤ p) :
    (fold f d s).ht ≤ p+d := by
  induction d generalizing s with
  | zero => exact h s le_rfl (by simp)
  | succ d ih =>
    have a:=ih s (fun j lo hi => h j lo (by rw [pow_succ];omega))
    have b:=ih (s+2^d) (fun j lo hi => h j (by omega) (by rw [pow_succ];omega))
    simp only [fold,ht];omega

theorem joinCost (a b : Tree t) (P : Finset (Tree t)) :
    ((join a b).nodes\P).card  ≤  (a.nodes\P).card+(b.nodes\P).card+1 := by
  have sub : (join a b).nodes\P  ⊆  insert (.join a b) ((a.nodes\P) ∪ (b.nodes\P)) := by
    intro x hx;rcases Finset.mem_sdiff.mp hx with ⟨ma,mb⟩
    simp only [nodes,Finset.mem_insert,Finset.mem_union] at ma
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_sdiff];tauto
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) 1))

theorem foldCost (f : Nat → Tree t) (P : Finset (Tree t)) (d s)
    (base : ∀ j, s ≤ j → j<s+2^d → (f j).nodes ⊆ P) :
    ((fold f d s).nodes\P).card < 2^d := by
  induction d generalizing s with
  | zero => have h:=base s le_rfl (by simp);simp [fold,Finset.sdiff_eq_empty_iff_subset.mpr h]
  | succ d ih =>
    have a:=ih s (fun j lo hi => base j lo (by rw [pow_succ];omega))
    have b:=ih (s+2^d) (fun j lo hi => base j (by omega) (by rw [pow_succ];omega))
    have z:=joinCost (fold f d s) (fold f d (s+2^d)) P
    rw [fold,pow_succ];omega

theorem oneEdit (f g : Nat → Tree t) (P : Finset (Tree t)) (key d s : Nat)
    (same : ∀ j, s ≤ j → j<s+2^d → j≠key → f j=g j)
    (pure : (fold g d s).nodes ⊆ P) (leaf : (f key).nodes ⊆ P) :
    ((fold f d s).nodes\P).card  ≤  d := by
  induction d generalizing s with
  | zero =>
    have sub : (f s).nodes ⊆ P := by
      by_cases e : s=key
      · simpa [e] using leaf
      · rw [same s le_rfl (by simp) e];exact pure
    simp [fold,Finset.sdiff_eq_empty_iff_subset.mpr sub]
  | succ d ih =>
    let w:=2^d
    have pl : (fold g d s).nodes ⊆ P := Finset.subset_union_left.trans ((Finset.subset_insert ..).trans pure)
    have pr : (fold g d (s+w)).nodes ⊆ P := Finset.subset_union_right.trans ((Finset.subset_insert ..).trans pure)
    have sl : ∀ j, s ≤ j → j<s+w → j≠key → f j=g j := fun j lo hi => same j lo (by rw [pow_succ];dsimp [w] at hi;omega)
    have sr : ∀ j, s+w ≤ j → j<s+w+w → j≠key → f j=g j := fun j lo hi => same j (by omega) (by rw [pow_succ];dsimp [w] at hi;omega)
    have cost:=joinCost (fold f d s) (fold f d (s+w)) P
    change ((join _ _).nodes\P).card ≤ _ at cost ⊢
    by_cases left : key<s+w
    · have eq:=foldAgree d (s+w) (f:=f) (g:=g) (fun j lo hi => sr j lo hi (by omega))
      have small:=ih s sl pl
      have zr : ((fold f d (s+w)).nodes\P).card=0 := by rw [eq,Finset.sdiff_eq_empty_iff_subset.mpr pr,Finset.card_empty]
      exact cost.trans (by omega)
    · have eq:=foldAgree d s (f:=f) (g:=g) (fun j lo hi => sl j lo hi (by omega))
      have small:=ih (s+w) sr pr
      have zl : ((fold f d s).nodes\P).card=0 := by rw [eq,Finset.sdiff_eq_empty_iff_subset.mpr pl,Finset.card_empty]
      exact cost.trans (by omega)

end PEqualNP.Outside.L_lib_1900_aux.Tree

namespace PEqualNP.Outside.L_lib_1900_aux.Tree
open scoped Classical

theorem priceRows {t n : Nat} (out : Fin n → Tree t) (P : Finset (Tree t)) {c : Nat}
    (each : ∀ i, ((out i).nodes\P).card ≤ c) :
    (Finset.univ.biUnion (fun i => (out i).nodes)).card  ≤  P.card + n*c := by
  let ext:=fun i => (out i).nodes\P
  have sub : Finset.univ.biUnion (fun i => (out i).nodes)  ⊆  P ∪ Finset.univ.biUnion ext := by
    intro x hx
    obtain ⟨i,_,mem⟩:=Finset.mem_biUnion.mp hx
    by_cases paid : x ∈ P
    · exact Finset.mem_union_left _ paid
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨mem,paid⟩⟩)
  have pay : ∑ i, (ext i).card ≤ n*c := by
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
    simpa [ext] using h
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left ((Finset.card_biUnion_le).trans pay) _))

def clamp (n j : Nat) (hn : 0<n) : Fin n := ⟨min j (n-1),by omega⟩
def neg (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩

theorem directUpper {n m : Nat} (hn : 0<n) (width : n ≤ 2^m) :
    ∃ C, makes n C ∧ shallow (2*n) C m ∧ C.size ≤ n*m+2*2^m := by
  let last : Fin n := ⟨n-1,by omega⟩
  let site := fun j => clamp n j hn
  let raw := fun j => Tree.leaf (neg (site j))
  let signed := fun (i : Fin n) j => Tree.leaf (token i (site j))
  let out := fun i => fold (signed i) m 0
  let base := fold raw m 0
  let P := base.nodes ∪ (out last).nodes
  have each (i : Fin n) : ((out i).nodes\P).card ≤ m := by
    by_cases endrow : i=last
    · subst i;rw [Finset.sdiff_eq_empty_iff_subset.mpr (show (out last).nodes  ⊆  P from Finset.subset_union_right)];simp
    apply oneEdit (signed i) raw P i.val m 0 _ Finset.subset_union_left (Finset.empty_subset _)
    intro j lo hi different
    have ne : site j≠i := by
      intro eq
      have v:=congrArg Fin.val eq
      change min j (n-1)=i.val at v
      have il : i.val≠n-1 := fun h => endrow (Fin.ext h)
      omega
    simp [signed,raw,neg,token,ne]
  have rawCount : base.nodes.card < 2^m := by
    simpa using foldCost raw ∅ m 0 (by intro j _ _; exact Finset.empty_subset _)
  have lastCount : (out last).nodes.card < 2^m := by
    simpa using foldCost (signed last) ∅ m 0 (by intro j _ _;exact Finset.empty_subset _)
  have pool : P.card ≤ 2*2^m := by have h:=Finset.card_union_le base.nodes (out last).nodes;dsimp only [P];omega
  apply compileRows out
  · intro i;ext x;rw [show (out i).bits=(fold (signed i) m 0).bits from rfl,foldBits]
    constructor
    · rintro ⟨j,_,_,mem⟩;exact Finset.mem_image.mpr ⟨site j,Finset.mem_univ _,(Finset.mem_singleton.mp mem).symm⟩
    · intro mem;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem
      have id : site j.val=j := Fin.ext (Nat.min_eq_left (by omega))
      refine ⟨j.val,Nat.zero_le _,by omega,?_⟩
      change token i j  ∈  ({token i (site j.val)} : Finset _);rw [id];simp
  · intro i;simpa using foldDepth (p:=0) (signed i) m 0 (by intro j _ _;rfl)
  · exact (priceRows out P each).trans (by omega)

theorem smallSlackIndex {n m r : Nat} (hn : 0<n) (near : 2^m<2*n) (width : n ≤ 2^m) (small : r ≤ 28) :
    ∃ C, makes n C ∧ shallow (2*n) C m ∧ C.size ≤ n*(m-r)+32*n := by
  obtain ⟨C,hm,hs,price⟩:=directUpper hn width
  have gap : m ≤ (m-r)+28 := by omega
  have h:=Nat.mul_le_mul_left n gap
  rw [Nat.mul_add,Nat.mul_comm n 28] at h
  exact ⟨C,hm,hs,by omega⟩

end PEqualNP.Outside.L_lib_1900_aux.Tree

namespace PEqualNP.Outside.L_lib_1900_aux.Tree
open scoped Classical

theorem spliceCost (f g h : Nat → Tree t) (P : Finset (Tree t)) (key d s : Nat)
    (left : ∀ j, s ≤ j → j<s+2^d → j<key → h j=f j)
    (right : ∀ j, s ≤ j → j<s+2^d → key<j → h j=g j)
    (pf : (fold f d s).nodes ⊆ P) (pg : (fold g d s).nodes ⊆ P) (pk : (h key).nodes ⊆ P) :
    ((fold h d s).nodes\P).card ≤ d := by
  induction d generalizing s with
  | zero =>
    have sub : (h s).nodes ⊆ P := by
      rcases lt_trichotomy s key with l|e|r
      · rw [left s le_rfl (by simp) l];exact pf
      · simpa [e] using pk
      · rw [right s le_rfl (by simp) r];exact pg
    simp [fold,Finset.sdiff_eq_empty_iff_subset.mpr sub]
  | succ d ih =>
    let w:=2^d
    have lsub (v : Nat → Tree t) : (fold v d s).nodes ⊆ (fold v (d+1) s).nodes :=
      Finset.subset_union_left.trans (Finset.subset_insert ..)
    have rsub (v : Nat → Tree t) : (fold v d (s+w)).nodes ⊆ (fold v (d+1) s).nodes :=
      Finset.subset_union_right.trans (Finset.subset_insert ..)
    have within (j l : Nat) (which : l=s ∨ l=s+w) (lo : l ≤ j) (hi : j<l+w) :
        s ≤ j ∧ j<s+2^(d+1) := by rw [pow_succ];dsimp [w] at *;omega
    have half (l : Nat) (wh : l=s ∨ l=s+w) (af : (fold f d l).nodes ⊆ P) (ag : (fold g d l).nodes ⊆ P) :=
      ih l (fun j lo hi => left j (within j l wh lo hi).1 (within j l wh lo hi).2)
        (fun j lo hi => right j (within j l wh lo hi).1 (within j l wh lo hi).2) af ag
    have cost:=joinCost (fold h d s) (fold h d (s+w)) P
    by_cases first : key<s+w
    · have e:=foldAgree d (s+w) (f:=h) (g:=g) (fun j lo hi =>
        right j (within j _ (Or.inr rfl) lo hi).1 (within j _ (Or.inr rfl) lo hi).2 (by omega))
      have zero : ((fold h d (s+w)).nodes\P).card=0 := by
        rw [e,Finset.sdiff_eq_empty_iff_subset.mpr ((rsub g).trans pg),Finset.card_empty]
      have :=half s (Or.inl rfl) ((lsub f).trans pf) ((lsub g).trans pg)
      exact cost.trans (by omega)
    · have e:=foldAgree d s (f:=h) (g:=f) (fun j lo hi =>
        left j (within j _ (Or.inl rfl) lo hi).1 (within j _ (Or.inl rfl) lo hi).2 (by dsimp [w] at first;omega))
      have zero : ((fold h d s).nodes\P).card=0 := by
        rw [e,Finset.sdiff_eq_empty_iff_subset.mpr ((lsub f).trans pf),Finset.card_empty]
      have :=half (s+w) (Or.inr rfl) ((rsub f).trans pf) ((rsub g).trans pg)
      exact cost.trans (by omega)

end PEqualNP.Outside.L_lib_1900_aux.Tree

namespace PEqualNP.Outside.L_lib_1900_aux.Tree
open scoped Classical

def plain (f : Nat → Fin t) (d s : Nat) := fold (fun j => Tree.leaf (f j)) d s
theorem plainHeight (f : Nat → Fin t) (d s) : (plain f d s).ht ≤ d := by
  simpa [plain] using foldDepth (p:=0) (fun j => Tree.leaf (f j)) d s (by intro j _ _;rfl)
theorem plainCost (f : Nat → Fin t) (d s) : (plain f d s).nodes.card<2^d := by
  simpa [plain] using foldCost (fun j => Tree.leaf (f j)) ∅ d s (by intro j _ _;exact Finset.empty_subset _)
theorem plainBits (f : Nat → Fin t) (d s) (l : Fin t) :
    l ∈ (plain f d s).bits ↔ ∃ j,s ≤ j ∧ j<s+2^d ∧ l=f j := by
  change l ∈ (fold _ d s).bits ↔ _
  rw [foldBits];simp only [bits,Finset.mem_singleton]

def down (f g : Nat → Fin t) (key : Nat) : Nat → Nat → Tree t → Tree t
  | 0,s,c => join (.leaf (g s)) c
  | d+1,s,c =>
    if key<s+2^d then down f g key d s (join c (plain f d (s+2^d)))
    else down f g key d (s+2^d) (join c (plain f d s))

def extra (f g : Nat → Fin t) : Nat → Nat → Tree t → Finset (Tree t)
  | 0,s,c => {join (.leaf (g s)) c}
  | d+1,s,c =>
    let lc:=join c (plain f d (s+2^d))
    let rc:=join c (plain f d s)
    insert lc (insert rc (extra f g d s lc ∪ extra f g d (s+2^d) rc))

theorem extraCost (f g : Nat → Fin t) (d s) (c) : (extra f g d s c).card+2  ≤  3*2^d := by
  induction d generalizing s c with
  | zero => simp [extra]
  | succ d ih =>
    let lc:=join c (plain f d (s+2^d))
    let rc:=join c (plain f d s)
    let L:=extra f g d s lc
    let R:=extra f g d (s+2^d) rc
    have l : L.card+2 ≤ 3*2^d := ih _ _
    have r : R.card+2 ≤ 3*2^d := ih _ _
    change (insert lc (insert rc (L∪R))).card+2 ≤ _
    have :=Finset.card_union_le L R
    have :=Finset.card_insert_le rc (L∪R)
    have :=Finset.card_insert_le lc (insert rc (L∪R))
    rw [pow_succ];omega

theorem downDepth (f g : Nat → Fin t) (key d s) (c) :
    (down f g key d s c).ht ≤ max c.ht d+d+1 := by
  induction d generalizing s c with
  | zero => simp [down,ht]
  | succ d ih =>
    rw [down];split
    · have a:=ih s (join c (plain f d (s+2^d)));have b:=plainHeight f d (s+2^d)
      simp only [ht] at a;omega
    · have a:=ih (s+2^d) (join c (plain f d s));have b:=plainHeight f d s
      simp only [ht] at a;omega

theorem downNodes (f g : Nat → Fin t) (key d s) (c) :
    (down f g key d s c).nodes  ⊆  c.nodes ∪ (plain f d s).nodes ∪ extra f g d s c := by
  induction d generalizing s c with
  | zero => simp [down,extra,nodes,plain,fold,Finset.insert_subset_iff]
  | succ d ih =>
    rw [down];split
    · apply (ih s _).trans;intro x hx
      simp only [extra,plain,fold,nodes,Finset.mem_insert,Finset.mem_union] at hx ⊢;tauto
    · apply (ih (s+2^d) _).trans;intro x hx
      simp only [extra,plain,fold,nodes,Finset.mem_insert,Finset.mem_union] at hx ⊢;tauto

theorem downBits (f g : Nat → Fin t) (key d s) (lo : s ≤ key) (hi : key<s+2^d) (c) (l : Fin t) :
    l ∈ (down f g key d s c).bits ↔ l=g key ∨ l ∈ c.bits ∨ ∃ j, s ≤ j ∧ j<s+2^d ∧ j≠key ∧ l=f j := by
  induction d generalizing s c with
  | zero =>
    have e : s=key := by simp only [pow_zero] at hi;omega
    subst s
    have no : ¬ ∃ j, key≤j ∧ j<key+1 ∧ j≠key ∧ l=f j := by rintro ⟨j,a,b,c,_⟩;omega
    simp only [down,bits,Finset.mem_union,Finset.mem_singleton,pow_zero,no,or_false]
  | succ d ih =>
    rw [pow_succ] at hi ⊢
    rw [down];split
    · rename_i first
      rw [ih s lo first];simp only [bits,Finset.mem_union,plainBits]
      constructor
      · rintro (h|(h|⟨j,a,b,val⟩)|⟨j,a,b,ne,val⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨j,by omega,by omega,by omega,val⟩)
        · exact Or.inr (Or.inr ⟨j,a,by omega,ne,val⟩)
      · rintro (h|h|⟨j,a,b,ne,val⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · by_cases part : j<s+2^d
          · exact Or.inr (Or.inr ⟨j,a,part,ne,val⟩)
          · exact Or.inr (Or.inl (Or.inr ⟨j,by omega,by omega,val⟩))
    · rename_i second
      rw [ih (s+2^d) (by omega) (by omega)];simp only [bits,Finset.mem_union,plainBits]
      constructor
      · rintro (h|(h|⟨j,a,b,val⟩)|⟨j,a,b,ne,val⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨j,a,by omega,by omega,val⟩)
        · exact Or.inr (Or.inr ⟨j,by omega,by omega,ne,val⟩)
      · rintro (h|h|⟨j,a,b,ne,val⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · by_cases part : j<s+2^d
          · exact Or.inr (Or.inl (Or.inr ⟨j,a,part,val⟩))
          · exact Or.inr (Or.inr ⟨j,by omega,by omega,ne,val⟩)

end PEqualNP.Outside.L_lib_1900_aux.Tree

namespace PEqualNP.Outside.L_lib_1900_aux.Tree
open scoped Classical

def alternate (p : Nat) := if p=0 then 1 else 0
theorem alternateNe (p : Nat) : alternate p≠p := by unfold alternate;split <;> omega
theorem alternateLt {G : Nat} (h : 2 ≤ G) (p : Nat) : alternate p<G := by unfold alternate;split <;> omega
def cohort (f : Nat → Fin t) (z p : Nat) := plain f z (p*2^z)
def remote (f : Nat → Fin t) (z y p : Nat) :=
  fold (fun j => cohort f z (if j=p then alternate p else j)) y 0
def localPart (f g : Nat → Fin t) (z i : Nat) :=
  down f g i z (i/2^z*2^z) (.leaf (f (alternate (i/2^z)*2^z)))
def blockOut (f g : Nat → Fin t) (z y i : Nat) :=
  join (localPart f g z i) (remote f z y (i/2^z))

theorem chunkOf {j p B : Nat} (h : 0<B) : j/B=p ↔ p*B ≤ j ∧ j<p*B+B := by
  rw [Nat.div_eq_iff h];omega

theorem remoteBits (f : Nat → Fin t) (z y p : Nat) (many : 2 ≤ 2^y) (l : Fin t) :
    l ∈ (remote f z y p).bits ↔ ∃ j, j<2^y*2^z ∧ j/2^z≠p ∧ l=f j := by
  let S:=2^z
  let G:=2^y
  have hS : 0<S := Nat.two_pow_pos _
  rw [remote,foldBits]
  constructor
  · rintro ⟨b,_,hb,x⟩
    let v:=if b=p then alternate p else b
    have vG : v<G := by dsimp [v];split <;> first | exact alternateLt many _ | simpa [G] using hb
    have vp : v≠p := by dsimp [v];split <;> first | exact alternateNe _ | assumption
    obtain ⟨j,lo,hi,eq⟩:=(plainBits f z (v*S) l).mp x
    have part : j/S=v := (chunkOf hS).mpr ⟨lo,hi⟩
    exact ⟨j,(Nat.div_lt_iff_lt_mul hS).mp (part ▸ vG),part ▸ vp,eq⟩
  · rintro ⟨j,lim,diff,eq⟩
    have bound : j/S<G := (Nat.div_lt_iff_lt_mul hS).mpr lim
    refine ⟨j/S,Nat.zero_le _,by simpa [G] using bound,?_⟩
    rw [show (if j/S=p then alternate p else j/S)=j/S from if_neg diff]
    exact (plainBits ..).mpr ⟨j,((chunkOf hS).mp rfl).1,((chunkOf hS).mp rfl).2,eq⟩

theorem blockBits (f g : Nat → Fin t) (z y i : Nat) (many : 2 ≤ 2^y) (hi : i<2^y*2^z) (l : Fin t) :
    l ∈ (blockOut f g z y i).bits ↔ l=g i ∨ ∃ j, j<2^y*2^z ∧ j≠i ∧ l=f j := by
  let S:=2^z
  let G:=2^y
  let p:=i/S
  have hS : 0<S := Nat.two_pow_pos _
  have cell : p*S ≤ i ∧ i<p*S+S := (chunkOf hS).mp rfl
  have pG : p<G := (Nat.div_lt_iff_lt_mul hS).mpr hi
  have other : alternate p*S/S=alternate p := Nat.mul_div_cancel _ hS
  simp only [blockOut,bits,Finset.mem_union,remoteBits f z y _ many l,localPart]
  rw [downBits f g i z (p*S) cell.1 cell.2 (.leaf (f (alternate p*S))) l]
  simp only [bits,Finset.mem_singleton]
  constructor
  · rintro ((val|val|⟨j,lo,up,ne,val⟩)|⟨j,lim,away,val⟩)
    · exact Or.inl val
    · refine Or.inr ⟨alternate p*S,Nat.mul_lt_mul_of_pos_right (alternateLt many p) hS,?_,val⟩
      intro e;have eq := congrArg (·/S) e;exact alternateNe p (other.symm.trans eq)
    · have part : j/S=p := (chunkOf hS).mpr ⟨lo,up⟩
      exact Or.inr ⟨j,(Nat.div_lt_iff_lt_mul hS).mp (part ▸ pG),ne,val⟩
    · exact Or.inr ⟨j,lim,fun e => away (e ▸ rfl),val⟩
  · rintro (val|⟨j,lim,ne,val⟩)
    · exact Or.inl (Or.inl val)
    · by_cases same : j/S=p
      · obtain ⟨lo,up⟩:=(chunkOf hS).mp same
        exact Or.inl (Or.inr (Or.inr ⟨j,lo,up,ne,val⟩))
      · exact Or.inr ⟨j,lim,same,val⟩

theorem blockDepth (f g : Nat → Fin t) (z y i : Nat) (enough : 2*z+1 ≤ z+y) :
    (blockOut f g z y i).ht ≤ z+y+1 := by
  have a:=downDepth f g i z (i/2^z*2^z) (.leaf (f (alternate (i/2^z)*2^z)))
  have b:=foldDepth (p:=z) (fun j => cohort f z (if j=i/2^z then alternate (i/2^z) else j)) y 0
      (fun j _ _ => plainHeight f z _)
  change (remote f z y (i/2^z)).ht ≤ z+y at b
  simp only [ht,Nat.zero_max] at a
  change (localPart f g z i).ht ≤ z+z+1 at a
  change max _ _+1 ≤ _;omega

theorem sumBound (F : Nat → Finset α) [DecidableEq α] (G c : Nat) (each : ∀ i<G,(F i).card ≤ c) :
    ((Finset.range G).biUnion F).card ≤ G*c := by
  apply Finset.card_biUnion_le.trans
  have h:=Finset.sum_le_sum (s:=Finset.range G) (fun i hi => each i (Finset.mem_range.mp hi))
  simpa using h

theorem blockCost (f g : Nat → Fin t) (z y : Nat) (many : 2 ≤ 2^y) :
    ∃ P : Finset (Tree t), P.card ≤ 5*(2^y*2^z)+(2^y)^2 ∧
      ∀ i<2^y*2^z,(blockOut f g z y i).nodes ⊆ P := by
  let G:=2^y
  let S:=2^z
  have hs : 0<S := Nat.two_pow_pos _
  let A:=(Finset.range G).biUnion (fun p => (cohort f z p).nodes)
  let E:=(Finset.range G).biUnion (fun p => extra f g z (p*S) (.leaf (f (alternate p*S))))
  let R:=(Finset.range G).biUnion (fun p => (remote f z y p).nodes\A)
  let T:=(Finset.range (G*S)).image (blockOut f g z y)
  have cohortIn (p) (hp : p<G) : (cohort f z p).nodes ⊆ A :=
    Finset.subset_biUnion_of_mem (fun p => (cohort f z p).nodes) (Finset.mem_range.mpr hp)
  have ac : A.card ≤ G*S := sumBound _ _ _ (fun i _ => (plainCost f z (i*S)).le)
  have ec : E.card ≤ G*(3*S) := sumBound _ _ _ (fun i _ => by have h:=extraCost f g z (i*S) (.leaf (f (alternate i*S)));omega)
  have rc : R.card ≤ G*G := by
    apply sumBound
    intro p hp
    apply Nat.le_of_lt
    apply foldCost
    intro j _ hj
    apply cohortIn
    split
    · exact alternateLt many _
    · simpa [G] using hj
  have tc : T.card ≤ G*S := Finset.card_image_le.trans_eq (Finset.card_range _)
  refine ⟨A∪E∪R∪T,?_,?_⟩
  · have a:=Finset.card_union_le A E
    have b:=Finset.card_union_le (A∪E) R
    have c:=Finset.card_union_le (A∪E∪R) T
    change _ ≤ 5*(G*S)+G^2
    rw [show G*(3*S)=3*(G*S) by ring] at ec;rw [pow_two];omega
  · intro i hi
    let p:=i/S
    have hp : p<G := (Nat.div_lt_iff_lt_mul hs).mpr hi
    have ex : extra f g z (p*S) (.leaf (f (alternate p*S)))  ⊆  E :=
      Finset.subset_biUnion_of_mem (fun p => extra f g z (p*S) (.leaf (f (alternate p*S)))) (Finset.mem_range.mpr hp)
    have down:=downNodes f g i z (p*S) (.leaf (f (alternate p*S)))
    have moved : (remote f z y p).nodes\A  ⊆  R :=
      Finset.subset_biUnion_of_mem (fun p => (remote f z y p).nodes\A) (Finset.mem_range.mpr hp)
    have top : blockOut f g z y i ∈ T := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
    intro x mem
    rcases Finset.mem_insert.mp mem with head|rest
    · exact Finset.mem_union_right _ (head ▸ top)
    · simp only [Finset.mem_union]
      rcases Finset.mem_union.mp rest with lower|upper
      · rcases Finset.mem_union.mp (down lower) with hc|he
        · rcases Finset.mem_union.mp hc with h|h
          · exact (Finset.notMem_empty _ h).elim
          · exact Or.inl (Or.inl (Or.inl (cohortIn p hp h)))
        · exact Or.inl (Or.inl (Or.inr (ex he)))
      · by_cases h : x ∈ A
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inr (moved (Finset.mem_sdiff.mpr ⟨upper,h⟩)))

end PEqualNP.Outside.L_lib_1900_aux.Tree

namespace PEqualNP.Outside.L_lib_1900_aux.Tree
open scoped Classical

def turn (G o j : Nat) := if j+o<G then j+o else j+o-G
theorem turnBound {G o j : Nat} (big : 2 ≤ G) (off : o ≤ 1) (lim : j ≤ G) : turn G o j<G := by
  unfold turn;split <;> omega
theorem turnInj {G o j k : Nat} (off : o ≤ 1) (lo : j<G) (hi : k<G) (eq : turn G o j=turn G o k) : j=k := by
  unfold turn at eq;split at eq <;> split at eq <;> omega
theorem turnOnto {G o v : Nat} (off : o ≤ 1) (hv : v<G) : ∃ j<G, turn G o j=v := by
  by_cases le : o ≤ v
  · exact ⟨v-o,by omega,by unfold turn;split <;> omega⟩
  · exact ⟨G-1,by omega,by unfold turn;split <;> omega⟩
theorem keyTurn {G p : Nat} (hp : p<G) : turn G (p % 2) (2*(p/2))=p := by unfold turn;split <;> omega

def paired (f : Nat → Tree t) (G o : Nat) (before : Bool) (j : Nat) :=
  if before then join (f (turn G o (2*j))) (f (turn G o (2*j+1)))
  else join (f (turn G o (2*j-1))) (f (turn G o (2*j)))
def mix (f : Nat → Tree t) (G p : Nat) (signed : Tree t) (j : Nat) :=
  if j<p/2 then paired f G (p % 2) true j else if j=p/2 then signed else paired f G (p % 2) false j

theorem mixMember (f : Nat → Tree t) {G p d : Nat} (hp : p<G) (bound : G+1=2*2^d)
    (signed : Tree t) (l : Fin t) : l ∈ (fold (mix f G p signed) d 0).bits ↔
      l ∈ signed.bits ∨ ∃ v<G,v≠p ∧ l ∈ (f v).bits := by
  let k:=p/2
  let o:=p % 2
  have key : 2*k<G := by dsimp [k];omega
  have ok : k<2^d := by omega
  have one : o ≤ 1 := by dsimp [o];omega
  have marked : turn G o (2*k)=p := keyTurn hp
  have forward (v : Nat) (hv : v<G) (ne : v≠2*k) (hl : l ∈ (f (turn G o v)).bits) :
      ∃ w<G, w≠p ∧ l ∈ (f w).bits := by
    refine ⟨_,?_,?_,hl⟩
    · unfold turn;split <;> omega
    · intro e;exact ne (turnInj one hv key (e.trans marked.symm))
  rw [foldBits]
  constructor
  · rintro ⟨j,_,hj,hl⟩
    simp only [Nat.zero_add] at hj
    unfold mix at hl
    split at hl
    next prev =>
      change j<k at prev
      rcases Finset.mem_union.mp hl with a|b
      · exact Or.inr (forward (2*j) (by omega) (by omega) a)
      · exact Or.inr (forward (2*j+1) (by omega) (by omega) b)
    next prev =>
      split at hl
      next => exact Or.inl hl
      next after =>
        change ¬j<k at prev;change j≠k at after
        rcases Finset.mem_union.mp hl with a|b
        · exact Or.inr (forward (2*j-1) (by omega) (by omega) a)
        · exact Or.inr (forward (2*j) (by omega) (by omega) b)
  · rintro (hl|⟨v,hv,ne,hl⟩)
    · exact ⟨k,Nat.zero_le _,by omega,by simpa [mix,k] using hl⟩
    obtain ⟨u,hu,eu⟩:=turnOnto one hv
    have nu : u≠2*k := by rintro rfl;exact ne (eu.symm.trans marked)
    have here : l ∈ (f (turn G o u)).bits := eu ▸ hl
    by_cases earlier : u<2*k
    · let j:=u/2
      have jleft : j<k := by dsimp [j];omega
      refine ⟨j,Nat.zero_le _,by omega,?_⟩
      rw [mix,if_pos (show j<p/2 from jleft)]
      change l ∈ (f (turn G o (2*j))).bits ∪ (f (turn G o (2*j+1))).bits
      by_cases even : u=2*j
      · exact Finset.mem_union_left _ (even ▸ here)
      · have odd : u=2*j+1 := by dsimp [j] at *;omega
        exact Finset.mem_union_right _ (odd ▸ here)
    · let j:=(u+1)/2
      have jright : k<j := by dsimp [j];omega
      refine ⟨j,Nat.zero_le _,by dsimp [j];omega,?_⟩
      rw [mix,if_neg (show ¬j<p/2 by omega),if_neg (show j≠p/2 by omega)]
      change l ∈ (f (turn G o (2*j-1))).bits ∪ (f (turn G o (2*j))).bits
      by_cases even : u=2*j
      · exact Finset.mem_union_right _ (even ▸ here)
      · have odd : u=2*j-1 := by dsimp [j] at *;omega
        exact Finset.mem_union_left _ (odd ▸ here)

end PEqualNP.Outside.L_lib_1900_aux.Tree

namespace PEqualNP.Outside.L_lib_1900_aux.Tree
open scoped Classical

theorem foldUnit (f : Nat → Tree t) (P : Finset (Tree t)) (d s)
    (base : ∀ j, s ≤ j → j<s+2^d → ((f j).nodes\P).card ≤ 1) :
    ((fold f d s).nodes\P).card < 2*2^d := by
  induction d generalizing s with
  | zero => have :=base s le_rfl (by simp);simpa only [fold,pow_zero,Nat.mul_one] using (show ((f s).nodes\P).card<2 by omega)
  | succ d ih =>
    have a:=ih s (fun j lo hi => base j lo (by rw [pow_succ];omega))
    have b:=ih (s+2^d) (fun j lo hi => base j (by omega) (by rw [pow_succ];omega))
    have z:=joinCost (fold f d s) (fold f d (s+2^d)) P
    rw [fold,pow_succ];omega

theorem pairCost (f : Nat → Tree t) (Q : Finset (Tree t)) {G d : Nat} (wide : 2 ≤ G) (dim : G+1=2*2^d)
    (inside : ∀ j<G,(f j).nodes ⊆ Q) (o : Fin 2) (before : Bool) :
    ((fold (paired f G o.val before) d 0).nodes\Q).card ≤ 2*2^d := by
  apply Nat.le_of_lt
  apply foldUnit
  intro j _ hj
  have ko : o.val ≤ 1 := by omega
  have g (j) (hj : j ≤ G) : ((f (turn G o.val j)).nodes\Q).card=0 :=
    by rw [Finset.sdiff_eq_empty_iff_subset.mpr (inside _ (turnBound wide ko hj)),Finset.card_empty]
  have a:=g (2*j) (by omega);have b:=g (2*j+1) (by omega);have c:=g (2*j-1) (by omega)
  cases before
  · exact (joinCost _ _ Q).trans (by rw [c,a])
  · exact (joinCost _ _ Q).trans (by rw [a,b])

theorem paidMix (f : Nat → Tree t) (Q : Finset (Tree t)) {G d : Nat} (wide : 2 ≤ G) (dim : G+1=2*2^d)
    (inside : ∀ j<G,(f j).nodes ⊆ Q) :
    ∃ P : Finset (Tree t), Q ⊆ P ∧ P.card ≤ Q.card+8*2^d ∧
      ∀ p<G, ∀ s : Tree t,s.nodes ⊆ P → ((fold (mix f G p s) d 0).nodes\P).card ≤ d := by
  let H := fun v : Fin 2 × Bool => (fold (paired f G v.1.val v.2) d 0).nodes
  let added := Finset.univ.biUnion (fun v => H v\Q)
  let P:= Q∪added
  have cover (v) : H v ⊆ P := by
    intro x hx
    by_cases h : x ∈ Q
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hx,h⟩⟩)
  have ac : added.card ≤ 8*2^d := by
    have a:=Finset.sum_le_sum (s:=Finset.univ) (fun (v : Fin 2 × Bool) _ => pairCost f Q wide dim inside v.1 v.2)
    have b : added.card ≤ ∑ v, (H v\Q).card := Finset.card_biUnion_le
    calc
      _  ≤  ∑ _v : Fin 2 × Bool, 2*2^d := b.trans a
      _ = _ := by simp;ring
  refine ⟨P,Finset.subset_union_left,(Finset.card_union_le ..).trans (Nat.add_le_add_left ac _),?_⟩
  intro p hp s hs
  let o : Fin 2 := ⟨p % 2,by omega⟩
  apply spliceCost (paired f G (p % 2) true) (paired f G (p % 2) false) _ P (p/2) d 0
  · intro j _ _ hj;simp [mix,hj]
  · intro j _ _ hj;simp [mix,show ¬j<p/2 by omega,show j≠p/2 by omega]
  · exact cover (o,true)
  · exact cover (o,false)
  · simpa [mix] using hs

theorem mixDepth (f : Nat → Tree t) (s : Tree t) {G p d k : Nat} (wide : 2 ≤ G)
    (dim : G+1=2*2^d) (depth : ∀ i<G,(f i).ht ≤ k) (localBound : s.ht ≤ k+1) :
    (fold (mix f G p s) d 0).ht ≤ (k+1)+d := by
  apply foldDepth
  intro j _ hi
  have h (v) (hv : v ≤ G) := depth (turn G (p % 2) v) (turnBound wide (by omega) hv)
  have a:=h (2*j) (by omega);have b:=h (2*j+1) (by omega);have c:=h (2*j-1) (by omega)
  unfold mix
  split
  · simp only [paired,ite_true,ht];omega
  · split
    · exact localBound
    · simp only [paired,Bool.false_eq_true,ite_false,ht];omega
end PEqualNP.Outside.L_lib_1900_aux.Tree

namespace PEqualNP.Outside.L_lib_1900_aux.Tree
open scoped Classical

def piece (f : Nat → Fin t) (B p : Nat) := fun j => f (p*B+j)
def localSigned (f g : Nat → Fin t) (k z y i : Nat) :=
  blockOut (piece f (2^k) (i/2^k)) (piece g (2^k) (i/2^k)) z y (i % 2^k)
def template (f g : Nat → Fin t) (G k z y d i : Nat) :=
  fold (mix (fun v => cohort f k v) G (i/2^k) (localSigned f g k z y i)) d 0

theorem templateBits (f g : Nat → Fin t) (G k z y d i : Nat) (sum : y+z=k)
    (units : 2 ≤ 2^y) (dim : G+1=2*2^d) (hi : i<G*2^k) (l : Fin t) :
    l ∈ (template f g G k z y d i).bits ↔ l=g i ∨ ∃ j<G*2^k,j≠i ∧ l=f j := by
  let B:=2^k
  let p:=i/B
  let q:=i % B
  have bpos : 0<B := Nat.two_pow_pos _
  have pG : p<G := (Nat.div_lt_iff_lt_mul bpos).mpr hi
  have iq : p*B+q=i := Nat.div_add_mod' i B
  have qb : q<B := Nat.mod_lt _ bpos
  have area : 2^y*2^z=B := by rw [←pow_add,sum]
  have part := blockBits (piece f B p) (piece g B p) z y q units (by omega) l
  rw [area] at part
  change l ∈ (localSigned f g k z y i).bits ↔ l=g (p*B+q) ∨ ∃ j<B,j≠q ∧ l=f (p*B+j) at part
  rw [iq] at part
  rw [template,mixMember _ pG dim,part]
  constructor
  · rintro ((hl|⟨j,small,ne,val⟩)|⟨v,vg,vp,hl⟩)
    · exact Or.inl hl
    · have upper:=Nat.mul_le_mul_right B (show p+1 ≤ G by omega)
      rw [Nat.add_mul,Nat.one_mul] at upper
      exact Or.inr ⟨p*B+j,(show p*B+j<G*B by omega),by omega,val⟩
    · obtain ⟨j,low,high,val⟩:=(plainBits f k (v*B) l).mp hl
      have eq : j/B=v := (chunkOf bpos).mpr ⟨low,high⟩
      exact Or.inr ⟨j,(Nat.div_lt_iff_lt_mul bpos).mp (eq ▸ vg),fun e => vp (eq.symm.trans (congrArg (·/B) e)),val⟩
  · rintro (hl|⟨j,jg,ne,val⟩)
    · exact Or.inl (Or.inl hl)
    by_cases same : j/B=p
    · have e:=Nat.div_add_mod' j B; rw [same] at e
      refine Or.inl (Or.inr ⟨j % B,Nat.mod_lt _ bpos,by omega,?_⟩);rwa [e]
    · have vg : j/B<G := (Nat.div_lt_iff_lt_mul bpos).mpr jg
      refine Or.inr ⟨j/B,vg,same,?_⟩
      exact (plainBits ..).mpr ⟨j,((chunkOf bpos).mp rfl).1,((chunkOf bpos).mp rfl).2,val⟩

theorem templateDepth (f g : Nat → Fin t) (G k z y d i : Nat) (sum : z+y=k) (enough : 2*z+1 ≤ k)
    (wide : 2 ≤ G) (dim : G+1=2*2^d) : (template f g G k z y d i).ht ≤ k+1+d := by
  apply mixDepth _ _ wide dim (fun j _ => plainHeight f k _)
  exact (blockDepth _ _ z y _ (by omega)).trans (by omega)

theorem templateCost (f g : Nat → Fin t) (G k z y d : Nat) (sum : y+z=k)
    (units : 2 ≤ 2^y) (wide : 2 ≤ G) (dim : G+1=2*2^d) (groupCost : (2^y)^2  ≤ 4*2^k) :
    ∃ P : Finset (Tree t), P.card ≤ 10*(G*2^k)+8*2^d ∧ ∀ i<G*2^k,
      ((template f g G k z y d i).nodes\P).card ≤ d := by
  let B:=2^k
  have area : 2^y*2^z=B := by rw [←pow_add,sum]
  have each (p : Nat) := blockCost (piece f B p) (piece g B p) z y units
  choose S price serves using each
  let Q:= (Finset.range G).biUnion (fun p => S p ∪ (cohort f k p).nodes)
  have covered (p) (hp : p<G) : S p ∪ (cohort f k p).nodes  ⊆  Q :=
    Finset.subset_biUnion_of_mem (fun p => S p ∪ (cohort f k p).nodes) (Finset.mem_range.mpr hp)
  have negs (p) (hp : p<G) : (cohort f k p).nodes ⊆ Q := Finset.subset_union_right.trans (covered p hp)
  have qc : Q.card ≤ G*(10*B) := by
    apply sumBound;intro p _
    have one:=price p;rw [area] at one
    have a : (cohort f k p).nodes.card<B := plainCost f k _
    have b:=Finset.card_union_le (S p) (cohort f k p).nodes
    change (2^y)^2 ≤ 4*B at groupCost;omega
  obtain ⟨P,sub,pc,each⟩:=paidMix (cohort f k) Q wide dim negs
  refine ⟨P,?_,?_⟩
  · rw [show G*(10*B)=10*(G*B) by ring] at qc
    change _ ≤ 10*(G*B)+_;omega
  · intro i hi
    have pos : 0<B := Nat.two_pow_pos _
    have pg : i/B<G := (Nat.div_lt_iff_lt_mul pos).mpr hi
    apply each _ pg
    exact (serves (i/B) (i % B) (by rw [area];exact Nat.mod_lt i pos)).trans (Finset.subset_union_left.trans ((covered _ pg).trans sub))

end PEqualNP.Outside.L_lib_1900_aux.Tree

namespace PEqualNP.Outside.L_lib_1900_aux.Tree
open scoped Classical

theorem generalUpper {n m r : Nat} (hn : 3 ≤ n) (near : 2^m<2*n) (width : n ≤ 2^m)
    (slack : 2^r ≤ 2^m+1-n) : ∃ C, makes n C ∧ shallow (2*n) C m ∧ C.size ≤ n*(m-r)+32*n := by
  by_cases small : r ≤ 28
  · exact smallSlackIndex (by omega) near width small
  have rm : r < m := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:Nat))).mp (show 2^r<2^m by omega)
  let k:=r-1
  let d:=m-r
  let z:=(k-1)/2
  let y:=k-z
  let G:=2*2^d-1
  let B:=2^k
  have kr : k+1=r := by dsimp [k];omega
  have md : k+1+d=m := by dsimp [k,d];omega
  have kd : 2*z+1 ≤ k := by dsimp [z,k];omega
  have yz : z+y=k := by dsimp [z,y,k];omega
  have yp : 1 ≤ y := by omega
  have units : 2 ≤ 2^y := by simpa using Nat.pow_le_pow_right (by decide : 0<2) yp
  have Gwide : 2 ≤ G := by
    have dp : 1 ≤ d := by dsimp [d];omega
    have dpow : 2 ≤ 2^d := by simpa using Nat.pow_le_pow_right (by decide : 0<2) dp
    dsimp [G];omega
  have dim : G+1=2*2^d := by dsimp [G];omega
  have big : (2^y)^2 ≤ 4*B := by
    have exp : y+y ≤ k+2 := by dsimp [y,z,k];omega
    have h:=Nat.pow_le_pow_right (by decide : 0<2) exp
    rw [pow_add (2:Nat) y y,pow_add (2:Nat) k 2] at h
    change (2^y)^2 ≤ 4*2^k;rw [pow_two];omega
  have split : G*B+B=2^m := by
    calc
      G*B+B = (G+1)*B := by ring
      _ = 2^(k+1+d) := by rw [dim,pow_add,pow_succ];dsimp [B];ring
      _ = 2^m := by rw [md]
  have bpos : 0<B := Nat.two_pow_pos _
  have side : 2*B=2^r := by rw [←kr,pow_succ,Nat.mul_comm]
  have enough : n ≤ G*B := by omega
  have short : 2^d ≤ n := by
    have gb := Nat.le_mul_of_pos_right G bpos
    omega
  let last : Fin n:=⟨n-1,by omega⟩
  let site := fun j => clamp n j (by omega : 0<n)
  let f := fun j => neg (site j)
  let g := fun j => token (site j) (site j)
  let special := fold (fun j => Tree.leaf (token last (site j))) m 0
  let row := fun i : Fin n => if i=last then special else template f g G k z y d i.val
  have kept (j : Fin n) : site j.val=j := Fin.ext (Nat.min_eq_left (by omega))
  have fit (i : Fin n) : i.val<G*B := by omega
  have cardSp : special.nodes.card<2^m := by
    simpa [special] using foldCost (fun j => Tree.leaf (token last (site j))) ∅ m 0 (by intro j _ _;exact Finset.empty_subset _)
  obtain ⟨P,pp,rowCost⟩:=templateCost f g G k z y d (by omega) units Gwide dim big
  let paid:=P∪special.nodes
  apply compileRows row
  · intro i;by_cases isLast : i=last
    · subst i;dsimp only [row]
      rw [if_pos rfl];ext l
      rw [show special.bits=(fold _ m 0).bits from rfl,foldBits]
      constructor
      · rintro ⟨j,_,_,h⟩;exact Finset.mem_image.mpr ⟨site j,Finset.mem_univ _,(Finset.mem_singleton.mp h).symm⟩
      · intro mem;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem
        refine ⟨j.val,Nat.zero_le _,by omega,?_⟩
        change token last j ∈ ({token last (site j.val)} : Finset _);rw [kept];simp
    · dsimp only [row]
      rw [if_neg isLast];ext l
      rw [templateBits f g G k z y d i.val (by omega) units dim (fit i)]
      have fixed : g i.val=token i i := by dsimp [g];rw [kept]
      have distinct (j : Nat) (diff : j≠i.val) : site j≠i := by
        intro eq;have h:=congrArg Fin.val eq
        change min j (n-1)=i.val at h
        have e : i.val≠n-1 := fun h => isLast (Fin.ext h)
        omega
      constructor
      · rintro (h|⟨j,lim,diff,val⟩)
        · rw [h,fixed];exact (owns i i).mpr rfl
        · have eq : token i (site j)=f j := by simp [token,f,neg,distinct j diff]
          exact Finset.mem_image.mpr ⟨site j,Finset.mem_univ _,eq.trans val.symm⟩
      · intro mem;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem
        by_cases same : j=i
        · subst j;exact Or.inl fixed.symm
        · refine Or.inr ⟨j.val,fit j,fun eq => same (Fin.ext eq),?_⟩
          simp [token,f,neg,kept,same]
  · intro i;by_cases isLast : i=last
    · simp only [row,if_pos isLast]
      simpa [special] using foldDepth (p:=0) (fun j => Tree.leaf (token last (site j))) m 0 (by intro j _ _;rfl)
    · simp only [row,if_neg isLast]
      exact (templateDepth _ _ _ _ _ _ _ _ yz kd Gwide dim).trans_eq md
  · have per (i : Fin n) : ((row i).nodes\paid).card ≤ d := by
      by_cases isLast : i=last
      · simp only [row,if_pos isLast]
        rw [Finset.sdiff_eq_empty_iff_subset.mpr (show special.nodes ⊆ paid from Finset.subset_union_right)];simp
      · simp only [row,if_neg isLast]
        apply le_trans _ (rowCost i.val (fit i))
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun hp => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hp)⟩
    have paidCost := Finset.card_union_le P special.nodes
    have total:=priceRows row paid per
    change paid.card ≤ P.card+special.nodes.card at paidCost
    change P.card ≤ 10*(G*B)+8*2^d at pp
    change _ ≤ n*d+32*n;omega

end PEqualNP.Outside.L_lib_1900_aux.Tree

namespace PEqualNP.Outside.L_lib_1900_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical
theorem wordTest (i : Fin n) (l : Fin (2*n)) :
    l ∈ word i ↔ ∃ j ∈ (Finset.univ : Finset (Fin n)),l.val=2*j.val+(if j=i then 1 else 0) := by
  constructor
  · intro h;obtain ⟨j,hj,e⟩:=Finset.mem_image.mp h;exact ⟨j,hj,congrArg Fin.val e.symm⟩
  · rintro ⟨j,hj,e⟩;exact Finset.mem_image.mpr ⟨j,hj,Fin.ext e.symm⟩

theorem accepts (C : Circuit) : makes n C ↔ ReadsBack (2*n) C ∧ binaryOR C ∧
    ∀ (_ : Bool) (i : Fin n), ∃ w<2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h=l)))).getD w false =
        decide (∃ j ∈ (Finset.univ : Finset (Fin n)), l.val=2*j.val+(if j=i then 1 else 0)) := by
  constructor
  · rintro ⟨back,ors,all⟩;refine ⟨back,ors,fun _ i => ?_⟩
    obtain ⟨w,hw,out⟩:=all i;refine ⟨w,hw,fun l => ?_⟩
    have test : worth C (hot l) w=true ↔ l ∈ word i := by
      rw [←out]; change _ ↔ l ∈ Finset.univ.filter (fun j : Fin (2*n) => worth C (hot j) w=true)
      rw [Finset.mem_filter];simp only [Finset.mem_univ,true_and]
    change worth C (hot l) w=_
    have iff := test.trans (wordTest i l)
    by_cases b : worth C (hot l) w=true
    · rw [b,decide_eq_true (iff.mp b)]
    · rw [Bool.eq_false_iff.mpr b,decide_eq_false (fun h => b (iff.mpr h))]
  · rintro ⟨back,ors,all⟩;refine ⟨back,ors,fun i => ?_⟩
    obtain ⟨w,hw,out⟩:=all false i;refine ⟨w,hw,?_⟩
    ext l
    change l ∈ Finset.univ.filter (fun l : Fin (2*n) => worth C (hot l) w=true) ↔ _
    rw [Finset.mem_filter,wordTest];simp only [Finset.mem_univ,true_and]
    change _ = true ↔ _
    rw [show worth C (hot l) w=_ from out l,decide_eq_true_eq];simp
end PEqualNP.Outside.L_lib_1900_aux

open PEqualNP.Outside.L_lib_1900_aux in
theorem PEqualNP.Outside.L_lib_1900 : ∀ n : Nat, 3 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  let M := fun (_ : Bool) (_ : Fin n) => (Finset.univ : Finset (Fin n))
  ∀ m r : Nat, 2^m < 2*n → n ≤ 2^m →
    2^r ≤ 2^m+1-n → 2^m+1-n < 2^(r+1) →
    (∀ C, makes M C → shallow C m → n*(m-r) ≤ C.size) ∧
    ∃ C, makes M C ∧ shallow C m ∧ C.size ≤ n*(m-r)+32*n := by
  intro n hn
  dsimp only
  intro m r near width lo hi
  constructor
  · intro C hw hs
    apply wireLower ((accepts C).mpr hw) hs hi
  · obtain ⟨C,hw,hs,price⟩:=Tree.generalUpper hn near width lo
    exact ⟨C,(accepts C).mp hw,hs,price⟩
