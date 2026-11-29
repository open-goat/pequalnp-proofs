import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61241_aux
abbrev W := BitVec 25
abbrev Point := Fin 5 × Fin 5
abbrev Raw := Set Point
abbrev Gate := Raw × Raw × Bool
def goal : W := 24612929
def op (d : Bool) (a b : W) := if d then a &&& b else a ||| b
inductive Live : Nat → Finset W → Prop
| stop : Live 0 {goal}
| step {k U a b d} (fresh : op d a b ∉ insert a (insert b U)) (different : a ≠ b)
    (tail : Live k (insert (op d a b) U)) : Live (k+1) (insert a (insert b U))
theorem liveSize {k S} (h : Live k S) : S.card ≤ k+1 := by
  induction h with
  | stop => simp
  | @step k U a b d fresh diff tail ih =>
    have h0 : op d a b ∉ U := fun h => fresh (by simp [h])
    rw [Finset.card_insert_of_notMem h0] at ih
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega
def bit (w : W) (i : Nat) := w.getLsbD i
theorem liveSep {k S} (h : Live k S) {p n : Nat} (hp : bit goal p = true) (hn : bit goal n = false) :
    ∃ w ∈ S, bit w p = true ∧ bit w n = false := by
  induction h with
  | stop => exact ⟨goal, by simp,hp,hn⟩
  | @step k U a b d fresh diff tail ih =>
    obtain ⟨w,hw,wp,wn⟩ := ih
    rcases Finset.mem_insert.mp hw with rfl | hw
    · cases d <;> simp [bit,op] at wp wn
      · rcases wp with ha | hb
        · exact ⟨a,by simp,ha,wn.1⟩
        · exact ⟨b,by simp,hb,wn.2⟩
      · cases e : a.getLsbD n with
        | false => exact ⟨a,by simp,wp.1,e⟩
        | true => exact ⟨b,by simp,wp.2,wn e⟩
    · exact ⟨w,by simp [hw],wp,wn⟩
def upd (A : Set Raw) (g : Gate) : Set Raw :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1}
noncomputable def encode (s : Raw) : W := by
  classical
  exact (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 25 => decide ((⟨i.val/5,by omega⟩,⟨i.val % 5,by omega⟩) ∈ s)))).cast List.length_ofFn
theorem encodeBit (s : Raw) (i : Fin 25) :
   (encode s).getLsbD i.val = true ↔ (⟨i.val/5,by omega⟩,⟨i.val % 5,by omega⟩) ∈ s := by
  classical
  simp only [encode,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem encodeOp (d : Bool) (x y : Raw) :
    encode (if d then x ∩ y else x ∪ y) = op d (encode x) (encode y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  apply Bool.eq_iff_iff.mpr
  cases d <;> simp [op,BitVec.getLsbD_and,BitVec.getLsbD_or,encodeBit _ ⟨i,hi⟩]
theorem pull {k S} (h : Live k S) (A : Set Raw) (g : Gate)
    (sub : ∀ w ∈ S, ∃ s ∈ upd A g, encode s = w) :
    ∃ k' S', k' ≤ k+1 ∧ Live k' S' ∧ ∀ w ∈ S', ∃ s ∈ A, encode s = w := by
  classical
  let z := op g.2.2 (encode g.1) (encode g.2.1)
  by_cases ok : ∀ w ∈ S, ∃ s ∈ A, encode s = w
  · exact ⟨k,S,by omega,h,ok⟩
  push Not at ok
  obtain ⟨v,hv,bad⟩ := ok
  obtain ⟨s,hs,eq⟩ := sub v hv
  rcases hs with hs | ⟨hg1,hg2,rfl⟩
  · exact False.elim ((bad s hs) eq)
  have vz : z = v := (encodeOp ..).symm.trans eq
  rw [← vz] at hv bad
  have absent : ∀ s ∈ A, encode s ≠ z := bad
  have allOther : ∀ w ∈ S.erase z, ∃ s ∈ A, encode s = w := by
    intro w hw
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hw
    obtain ⟨s,hs,es⟩ := sub w mem
    rcases hs with hs | ⟨_,_,rfl⟩
    · exact ⟨s,hs,es⟩
    · exact False.elim (ne (es.symm.trans (encodeOp ..)))
  have diff : encode g.1 ≠ encode g.2.1 := by
    intro eq
    apply absent g.1 hg1
    dsimp [z,op]
    rw [← eq]
    split <;> simp
  have fresh : z ∉ insert (encode g.1) (insert (encode g.2.1) (S.erase z)) := by
    simp [Ne.symm (absent _ hg1), Ne.symm (absent _ hg2)]
  have tail : Live k (insert z (S.erase z)) := by rwa [Finset.insert_erase hv]
  refine ⟨k+1,_,Nat.le_refl _,Live.step (d := g.2.2) fresh diff tail,?_⟩
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact ⟨_,hg1,rfl⟩
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact ⟨_,hg2,rfl⟩
  · exact allOther _ hw
theorem trace (gs : List Gate) (A : Set Raw) {s : Raw} (mem : s ∈ gs.foldl upd A) (target : encode s = goal) :
    ∃ k S, k ≤ gs.length ∧ Live k S ∧ ∀ w ∈ S, ∃ s ∈ A, encode s = w := by
  induction gs generalizing A with
  | nil =>
    exact ⟨0,{goal},by simp,Live.stop,by simpa using (show ∃ t ∈ A, encode t = goal from ⟨s,mem,target⟩)⟩
  | cons g gs ih =>
    obtain ⟨k,S,cap,h,sub⟩ := ih (upd A g) mem
    obtain ⟨k',S',cap',tail,sub'⟩ := pull h A g sub
    exact ⟨k',S',by simp; omega,tail,sub'⟩
abbrev Tag := BitVec 154
def pairs : List (Nat × Nat) := (List.range 25).flatMap fun i =>
  ((List.range 25).filter fun j => bit goal i && !bit goal j).map (fun j => (i,j))
def up (w : W) : Tag := (BitVec.ofBoolListLE (pairs.map (fun ij => bit w ij.1))).setWidth 154
def down (w : W) : Tag := (BitVec.ofBoolListLE (pairs.map (fun ij => bit w ij.2))).setWidth 154
def cover (a : List W) : Tag := a.foldr (fun w acc => (up w &&& ~~~down w) ||| acc) 0
theorem tagPoint (w : W) (i : Nat) (hi : i < 154) :
    (up w).getLsbD i = bit w (pairs.getD i (0,0)).1 ∧
    (down w).getLsbD i = bit w (pairs.getD i (0,0)).2 := by
  have hl : pairs.length = 154 := by decide +kernel
  have hh : i < pairs.length := by omega
  simp only [up,down,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListLE,hi,decide_true,Bool.true_and,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hh,Option.map_some,Option.getD_some,and_self]
theorem pairSigns (i : Fin 154) :
   bit goal (pairs.getD i.val (0,0)).1 = true ∧ bit goal (pairs.getD i.val (0,0)).2 = false := by
  revert i
  decide +kernel
theorem coverAt {w : W} {i : Nat} (hi : i<154) {a : List W} (hw : w ∈ a)
    (hp : (up w).getLsbD i = true) (hn : (down w).getLsbD i = false) :
    (cover a).getLsbD i = true := by
  induction a with
  | nil => simp at hw
  | cons x xs ih =>
    change (((up x &&& ~~~down x) ||| cover xs).getLsbD i) = true
    rcases List.mem_cons.mp hw with rfl | hx
    · simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_or,hi,hn,hp];simp
    · simp [BitVec.getLsbD_or,ih hx]
theorem covers {k : Nat} {ws : List W} (h : Live k ws.toFinset) : cover ws = BitVec.allOnes 154 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ps := pairSigns ⟨i,hi⟩
  obtain ⟨w,hw,wp,wn⟩ := liveSep h ps.1 ps.2
  have eq := tagPoint w i hi
  rw [←eq.1] at wp
  rw [←eq.2] at wn
  rw [BitVec.getLsbD_allOnes,decide_eq_true hi]; exact coverAt hi (List.mem_toFinset.mp hw) wp wn
structure Wire where
  val : W
  pos : Tag
  neg : Tag
  deriving DecidableEq
def wire (w : W) : Wire := ⟨w,up w,down w⟩
def both (d : Bool) (a b : Wire) : Wire :=
  if d then ⟨a.val &&& b.val,a.pos &&& b.pos,a.neg &&& b.neg⟩ else
    ⟨a.val ||| b.val,a.pos ||| b.pos,a.neg ||| b.neg⟩
theorem boolOp (d : Bool) (a b : W) (i : Nat) : bit (op d a b) i = if d then bit a i && bit b i else bit a i || bit b i := by
  cases d <;> simp [op,bit]
theorem bothWire (d : Bool) (a b : W) : both d (wire a) (wire b) = wire (op d a b) := by
  have hv : (both d (wire a) (wire b)).val = op d a b := by cases d <;> rfl
  have hp : (both d (wire a) (wire b)).pos = up (op d a b) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have A := (tagPoint a i hi).1
    have B := (tagPoint b i hi).1
    have C := (tagPoint (op d a b) i hi).1
    rw [C,boolOp]
    cases d <;> simp [both,wire,A,B]
  have hn : (both d (wire a) (wire b)).neg = down (op d a b) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have A := (tagPoint a i hi).2
    have B := (tagPoint b i hi).2
    have C := (tagPoint (op d a b) i hi).2
    rw [C,boolOp]
    cases d <;> simp [both,wire,A,B]
  cases e : both d (wire a) (wire b) with
  | mk v p n => rw [e] at hv hp hn; change v = _ at hv; change p = _ at hp; change n = _ at hn; subst v; subst p; subst n; rfl
def sig (a : List Wire) := a.foldr (fun w v => (w.pos &&& ~~~w.neg) ||| v) 0
theorem sigWire (ws : List W) : sig (ws.map wire) = cover ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact congrArg (fun x => (up w &&& ~~~down w) ||| x) ih
def rwWord (c : Nat) : W := BitVec.ofNat 25 (((List.range 5).foldl (fun a i => if c.testBit i then a ||| (31 <<< (5*i)) else a) 0))
def cwWord (c : Nat) : W := BitVec.ofNat 25 (c*1082401)
def rpool := ((List.range 32).map rwWord)
def cpool := ((List.range 32).map cwWord).filter (fun x => !(rpool.contains x))
noncomputable def axes (A : Set (Fin 5)) : Fin 32 := by
  classical
  exact ⟨(BitVec.ofBoolListLE (List.ofFn (fun i : Fin 5 => decide (i∈A)))).toNat, by
    have h := (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 5 => decide (i∈A)))).isLt
    simpa using h⟩
theorem axisBit (A : Set (Fin 5)) (i : Fin 5) : (axes A).val.testBit i.val = true ↔ i∈A := by
  classical
  change (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 5 => decide (j∈A)))).getLsbD i.val = true ↔ _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem rb : ∀ c : Fin 32, ∀ i : Fin 25, (rwWord c.val).getLsbD i.val = c.val.testBit (i.val/5) := by decide +kernel
theorem cb : ∀ c : Fin 32, ∀ i : Fin 25, (cwWord c.val).getLsbD i.val = c.val.testBit (i.val % 5) := by decide +kernel
def free : Set Raw := {s | (∃ A : Set (Fin 5), s = {p | p.1 ∈ A}) ∨ (∃ A : Set (Fin 5), s = {p | p.2 ∈ A})}
theorem freeMem {s : Raw} (h : s∈free) : encode s ∈ rpool ++ cpool := by
  rcases h with ⟨A,rfl⟩ | ⟨A,rfl⟩
  · have eq : encode {p : Point | p.1 ∈ A} = rwWord (axes A).val := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      apply Bool.eq_iff_iff.mpr
      rw [encodeBit _ ⟨i,hi⟩,rb _ ⟨i,hi⟩,axisBit A ⟨i/5,by omega⟩];rfl
    rw [eq]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (axes A).isLt))
  · have eq : encode {p : Point | p.2 ∈ A} = cwWord (axes A).val := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      apply Bool.eq_iff_iff.mpr
      rw [encodeBit _ ⟨i,hi⟩,cb _ ⟨i,hi⟩,axisBit A ⟨i%5,by omega⟩];rfl
    rw [eq]
    by_cases hr : cwWord (axes A).val ∈ rpool
    · exact List.mem_append_left _ hr
    · apply List.mem_append_right
      exact List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_range.mpr (axes A).isLt),by simpa using hr⟩
def sideGood (isRow : Bool) (ws : List W) : Bool :=
  (List.range 25).all fun p => (List.range 25).all fun n =>
    !(bit goal p && !bit goal n && (if isRow then p%5 == n%5 else p/5 == n/5)) ||
    ws.any fun w => bit w p && !bit w n
theorem rowUniform {w : W} (hw : w ∈ rpool) (i j : Fin 25) (eq : i.val/5 = j.val/5) : bit w i.val = bit w j.val := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
  exact (rb ⟨c,List.mem_range.mp hc⟩ i).trans (eq ▸ (rb ⟨c,List.mem_range.mp hc⟩ j).symm)
theorem colUniform {w : W} (hw : w ∈ cpool) (i j : Fin 25) (eq : i.val % 5 = j.val % 5) : bit w i.val = bit w j.val := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw).1
  exact (cb ⟨c,List.mem_range.mp hc⟩ i).trans (eq ▸ (cb ⟨c,List.mem_range.mp hc⟩ j).symm)
theorem sideTrue {k : Nat} {rs cs : List W} (h : Live k (rs++cs).toFinset)
    (pr : rs.Sublist rpool) (pc : cs.Sublist cpool) :
    sideGood true rs = true ∧ sideGood false cs = true := by
  constructor <;> apply List.all_eq_true.mpr <;> intro p hp <;> apply List.all_eq_true.mpr <;> intro n hn
  all_goals
    simp only [List.mem_range] at hp hn
    apply Bool.or_eq_true_iff.mpr
    by_cases yes : bit goal p = true ∧ bit goal n = false
    swap
    · left; cases h1 : bit goal p <;> cases h2 : bit goal n <;> simp_all
    obtain ⟨w,mem,wp,wn⟩ := liveSep h yes.1 yes.2
    rcases List.mem_append.mp (List.mem_toFinset.mp mem) with left | right
  · exact Or.inr (List.any_eq_true.mpr ⟨w,left,by simp [wp,wn]⟩)

  · have neq : p%5 ≠ n%5 := fun eq => Bool.noConfusion (wp.symm.trans ((colUniform (pc.subset right) ⟨p,hp⟩ ⟨n,hn⟩ eq).trans wn))
    exact Or.inl (by simp [neq])
  · have neq : p/5 ≠ n/5 := fun eq => Bool.noConfusion (wp.symm.trans ((rowUniform (pr.subset left) ⟨p,hp⟩ ⟨n,hn⟩ eq).trans wn))
    exact Or.inl (by simp [neq])
  · exact Or.inr (List.any_eq_true.mpr ⟨w,right,by simp [wp,wn]⟩)
def pool (r : Bool) := if r then rpool else cpool
def axisPairs (r : Bool) : List (Nat × Nat) :=
  (List.range 25).flatMap fun p => ((List.range 25).filter (fun n =>
      bit goal p && !bit goal n && (if r then p%5 == n%5 else p/5 == n/5))).map (fun n => (p,n))
def tagSide (r : Bool) (w : W) : Nat :=
  (BitVec.ofBoolListLE ((axisPairs r).map (fun pn => bit w pn.1 && !bit w pn.2))).toNat
def fullSide (r : Bool) : Nat := 2^(axisPairs r).length-1
def sumSide (r : Bool) (ws : List W) := ws.foldr (fun w res => tagSide r w ||| res) 0
theorem trBit (r : Bool) (w : W) {i : Nat} (hi : i<(axisPairs r).length) :
    (tagSide r w).testBit i = (bit w ((axisPairs r).getD i (0,0)).1 && !bit w ((axisPairs r).getD i (0,0)).2) := by
  change (BitVec.ofBoolListLE _).getLsbD i = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
theorem sumTagMem (r : Bool) {w : W} {ws : List W} {i : Nat} (mem : w∈ws) (hi : (tagSide r w).testBit i=true) :
    (sumSide r ws).testBit i = true := by
  induction ws with
  | nil => simp at mem
  | cons x xs ih =>
    change (tagSide r x ||| sumSide r xs).testBit i = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl | hm
    · exact Or.inl hi
    · exact Or.inr (ih hm)
theorem sideEnough (r : Bool) {ws : List W} (good : sideGood r ws = true) :
    sumSide r ws &&& fullSide r = fullSide r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hh : i < (axisPairs r).length
  · have hi : (fullSide r).testBit i = true := by simp [fullSide,Nat.testBit_two_pow_sub_one,hh]
    let pair := (axisPairs r).getD i (0,0)
    have mem : pair ∈ axisPairs r := by simpa [pair,List.getD_eq_getElem?_getD,hh] using List.getElem_mem hh
    obtain ⟨p,hp,ns⟩ := List.mem_flatMap.mp mem
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp ns
    obtain ⟨hn,condition⟩ := List.mem_filter.mp hn
    have g := List.all_eq_true.mp (List.all_eq_true.mp good p hp) n hn
    change (!(bit goal p && !bit goal n && (if r then p%5 == n%5 else p/5 == n/5)) || _) = true at g
    rw [condition] at g
    obtain ⟨w,hw,sep⟩ := List.any_eq_true.mp g
    have wt := trBit r w hh
    change (tagSide r w).testBit i = (bit w pair.1 && !bit w pair.2) at wt
    rw [←eq] at wt
    rw [hi,sumTagMem r hw (wt.trans sep)]
    rfl
  · simp [fullSide,Nat.testBit_two_pow_sub_one,hh]
def symPool (r : Bool) := (pool r).map fun w => (w,tagSide r w)
def optsOf (r : Bool) (n : Nat) (syms : List (W × Nat)) : List (List W) :=
  ((syms.sublistsLen n).filter (fun ws => (ws.foldr (fun v acc => v.2 ||| acc) 0) &&& fullSide r == fullSide r)).map (List.map Prod.fst)
def options (r : Bool) (n : Nat) := optsOf r n (symPool r)
theorem inOpt {r : Bool} {ws : List W} (sub : ws.Sublist (pool r)) (good : sideGood r ws = true) :
    ws ∈ options r ws.length := by
  let f := fun w => (w,tagSide r w)
  refine List.mem_map.mpr ⟨ws.map f,List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨sub.map f,by simp⟩,?_⟩,by simp [f,Function.comp_def]⟩
  simpa [f,List.foldr_map,Function.comp_def,sumSide] using sideEnough r good
def checked : Nat → List Wire → Bool
  | 0, ws => ws.any fun w => w.val == goal
  | k+1, ws =>
    ws.any (fun w => w.val == goal) ||
    (decide (ws.length ≤ k+2) && sig ws == BitVec.allOnes 154 &&
     ws.any (fun a => ws.any (fun b => a.val < b.val &&
      [false,true].any (fun d => [false,true].any (fun ka => [false,true].any (fun kb =>
        let child := both d a b :: ws.filter (fun w => (ka || w.val != a.val) && (kb || w.val != b.val))
        decide (child.length ≤ k+1) && checked k child))))))
def relevant (a b : W) (U : Finset W) (v : W) : Bool :=
   (decide (a ∈ U) || v != a) && (decide (b ∈ U) || v != b)
theorem filtEq {ws : List W} {a b : W} {U : Finset W}
    (old : ws.toFinset = insert a (insert b U)) :
    (ws.filter (relevant a b U)).toFinset = U := by
  ext v
  have h : v ∈ ws ↔ v = a ∨ v = b ∨ v ∈ U := by rw [← List.mem_toFinset,old];simp
  simp only [List.mem_toFinset,List.mem_filter,relevant,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,bne_iff_ne]
  rw [h]
  by_cases ha : v=a <;> by_cases hb : v=b <;> simp_all
theorem visitStep {k : Nat} {ws : List W} {a b : W} {d ka kb : Bool} (ha : a∈ws) (hb : b∈ws)
    (ord : a<b) (len : ws.length ≤ k+2) (cv : sig (ws.map wire) = BitVec.allOnes 154)
    (fit : (op d a b :: ws.filter (fun v => (ka || v != a) && (kb || v != b))).length ≤ k+1)
    (rec : checked k ((op d a b :: ws.filter (fun v => (ka || v != a) && (kb || v != b))).map wire) = true) :
    checked (k+1) (ws.map wire) = true := by
  simp only [checked,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.length_map,List.any_eq_true]
  refine Or.inr ⟨⟨len,cv⟩,wire a,List.mem_map_of_mem ha,wire b,List.mem_map_of_mem hb,?_,d,by cases d <;> simp,ka,by cases ka <;> simp,kb,by cases kb <;> simp,?_⟩
  · simpa [wire] using ord
  · have eq : (ws.map wire).filter (fun w => (ka || w.val != (wire a).val) && (kb || w.val != (wire b).val)) =
          (ws.filter (fun v => (ka || v != a) && (kb || v != b))).map wire := by
        rw [List.filter_map]; rfl
    rw [eq,bothWire]
    simpa using And.intro fit rec
theorem checkedLive (cap : Nat) (ws : List W) (nd : ws.Nodup) {k : Nat} (le : k≤cap)
    (live : Live k ws.toFinset) : checked cap (ws.map wire) = true := by
  induction cap generalizing k ws with
  | zero =>
    have kz : k=0 := by omega
    subst k
    generalize hs : ws.toFinset = S at live
    cases live with
    | stop =>
      have hm : goal ∈ ws := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_singleton_self goal)
      simp [checked,List.any_eq_true,wire,hm]
  | succ cap ih =>
    have big : ws.length ≤ cap+2 := by
      have z := liveSize live
      rw [List.toFinset_card_of_nodup nd] at z
      omega
    have cv := (sigWire ws).trans (covers live)
    generalize hs : ws.toFinset = S at live
    cases live with
    | stop =>
        have hm : goal ∈ ws := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_singleton_self goal)
        simp [checked,List.any_eq_true,wire, hm]
    | @step k U a b d fresh diff tail =>
        have aux (a b : W) (ord : a<b) (old : ws.toFinset = insert a (insert b U))
            (nf : op d a b ∉ insert a (insert b U)) (ht : Live k (insert (op d a b) U)) :
            checked (cap+1) (ws.map wire) = true := by
          let rest := ws.filter (relevant a b U)
          let w := op d a b
          have eq : rest.toFinset = U := filtEq old
          have eq' : (w::rest).toFinset = insert (op d a b) U := by simp [eq,w]
          have hf : w ∉ rest := by
            intro hh
            apply nf
            have mem := List.mem_toFinset.mpr hh
            rw [eq] at mem
            simp [w,mem]
          have nn : (w::rest).Nodup := List.nodup_cons.mpr ⟨hf,nd.filter _⟩
          have l' : Live k (w::rest).toFinset := eq' ▸ ht
          have bd := liveSize l'
          rw [List.toFinset_card_of_nodup nn] at bd
          have hi : k≤cap := by omega
          have ha : a ∈ ws := List.mem_toFinset.mp (old.symm ▸ Finset.mem_insert_self ..)
          have hb : b ∈ ws := List.mem_toFinset.mp (old.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
          exact visitStep (d:=d) (ka:=decide (a∈U)) (kb:=decide (b∈U)) ha hb ord big cv (by exact Nat.le_trans bd (by omega)) (ih _ nn hi l')
        have hn : a.toNat ≠ b.toNat := fun eq => diff (BitVec.eq_of_toNat_eq eq)
        rcases lt_or_gt_of_ne hn with hab | hba
        · exact aux a b hab hs fresh tail
        · have swap : op d a b = op d b a := by cases d <;> simp [op,BitVec.and_comm,BitVec.or_comm]
          rw [swap] at fresh tail
          rw [Finset.insert_comm a b] at fresh hs
          exact aux b a hba hs fresh tail
def short (r : Bool) (sz : Nat) : Bool := (options r sz).isEmpty
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minThree : ∀ r : Bool, ∀ n : Fin 3, short r n.val = true := by decide +kernel
theorem optLen {r : Bool} {ws : List W} (sub : ws.Sublist (pool r)) (good : sideGood r ws = true) :
    3 ≤ ws.length := by
  by_contra! small
  have mem : ws ∈ options r ws.length := inOpt sub good
  have none := minThree r ⟨_,small⟩
  simp only [short,List.isEmpty_iff] at none
  rw [none] at mem
  simp at mem
def bag (xs : List (List W)) : List (List Wire) := xs.map (List.map wire)
theorem noSmall
    (cert : ∀ i j, (i=3 ∧ j=3) ∨ (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) →
      ∀ a ∈ options true i, ∀ b ∈ options false j, checked 6 ((a++b).map wire) = false) :
    ¬ ∃ gs : List Gate, gs.length ≤ 6 ∧ {p : Point | Nat.testBit 24612929 (5*p.1.val+p.2.val) = true} ∈ gs.foldl upd free := by
  classical
  rintro ⟨gs,cap,out⟩
  have eq : encode {p : Point | Nat.testBit 24612929 (5*p.1.val+p.2.val) = true} = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [encodeBit _ ⟨i,hi⟩]
    change (24612929 : Nat).testBit (5*(i/5)+i%5) = true ↔ (24612929 : Nat).testBit i = true
    rw [Nat.div_add_mod]
  obtain ⟨k,S,hk,h,sub⟩ := trace gs free out eq
  let rs := rpool.filter (fun w => decide (w∈S))
  let cs := cpool.filter (fun w => decide (w∈S))
  have total : (rs++cs).toFinset = S := by
    ext w
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,decide_eq_true_eq,rs,cs]
    constructor
    · tauto
    · intro hw
      obtain ⟨s,mem,rfl⟩ := sub w hw
      rcases List.mem_append.mp (freeMem mem) with hr | hc <;> tauto
  have run : Live k (rs++cs).toFinset := total ▸ h
  have nd : (rs++cs).Nodup := by
    have base : (rpool++cpool).Nodup := by decide +kernel
    simpa [rs,cs,List.filter_append] using base.filter (fun w => decide (w∈S))
  have bd := liveSize run
  rw [List.toFinset_card_of_nodup nd,List.length_append] at bd
  have pr : rs.Sublist rpool := List.filter_sublist
  have pc : cs.Sublist cpool := List.filter_sublist
  obtain ⟨rr,cc⟩ := sideTrue run pr pc
  have r3 := optLen (r:=true) pr rr
  have c3 := optLen (r:=false) pc cc
  have A : rs ∈ options true rs.length := inOpt pr rr
  have B : cs ∈ options false cs.length := inOpt pc cc
  have neg := cert _ _ (by omega) rs A cs B
  have pos := checkedLive 6 _ nd (by omega) run
  exact Bool.noConfusion (neg.symm.trans pos)
def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun k _ => f (k+1)) n
theorem forceNatEq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by cases n <;> rfl
def forceBV {n : Nat} {α : Type} (x : BitVec n) (f : BitVec n → α) : α :=
  forceNat x.toNat (fun v => f (BitVec.ofNat n v))
theorem forceBVEq {n : Nat} {α : Type} (x : BitVec n) (f : BitVec n → α) : forceBV x f = f x := by
  simp [forceBV,forceNatEq]
def forceW {α : Type} (x : Wire) (f : Wire → α) : α :=
  forceBV x.val fun v => forceBV x.pos fun p => forceBV x.neg fun n => f ⟨v,p,n⟩
theorem forceWEq {α : Type} (x : Wire) (f : Wire → α) : forceW x f = f x := by cases x; simp [forceW,forceBVEq]
def walk : Nat → List Wire → Bool
  | 0, ws => ws.any fun w => w.val == goal
  | k+1, ws =>
    ws.any (fun w => w.val == goal) ||
    (decide (ws.length ≤ k+2) && sig ws == BitVec.allOnes 154 &&
     ws.any (fun a => ws.any (fun b => a.val < b.val &&
      [false,true].any (fun d => forceW (both d a b) fun v => [false,true].any (fun ka => [false,true].any (fun kb =>
        let child := v :: ws.filter (fun w => (ka || w.val != a.val) && (kb || w.val != b.val))
        decide (child.length ≤ k+1) && walk k child))))))
theorem walkEq (k : Nat) (ws : List Wire) : walk k ws = checked k ws := by
  induction k generalizing ws with
  | zero => rfl
  | succ k ih => simp only [walk,checked,forceWEq,ih]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR0 : Wire := ⟨0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR1 : Wire := ⟨31,0x3fff,0xf003c00f003c00f003c00f003c00f003c00f⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR2 : Wire := ⟨992,0xfffc000,0xf003c00f003c00f003c00f003c00f003c00f0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR3 : Wire := ⟨1023,0xfffffff,0xff03fc0ff03fc0ff03fc0ff03fc0ff03fc0ff⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR4 : Wire := ⟨31744,0x3fff0000000,0xf003c00f003c00f003c00f003c00f003c00f00⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR5 : Wire := ⟨31775,0x3fff0003fff,0xf0f3c3cf0f3c3cf0f3c3cf0f3c3cf0f3c3cf0f⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR6 : Wire := ⟨32736,0x3ffffffc000,0xff03fc0ff03fc0ff03fc0ff03fc0ff03fc0ff0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR7 : Wire := ⟨32767,0x3ffffffffff,0xfff3ffcfff3ffcfff3ffcfff3ffcfff3ffcfff⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR8 : Wire := ⟨1015808,0x3fffffffffffffc0000000000,0x100040010004001000400100040010004001000⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR9 : Wire := ⟨1015839,0x3fffffffffffffc0000003fff,0x100f403d00f403d00f403d00f403d00f403d00f⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR10 : Wire := ⟨1016800,0x3fffffffffffffc000fffc000,0x10f043c10f043c10f043c10f043c10f043c10f0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR11 : Wire := ⟨1016831,0x3fffffffffffffc000fffffff,0x10ff43fd0ff43fd0ff43fd0ff43fd0ff43fd0ff⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR12 : Wire := ⟨1047552,0x3fffffffffffffffff0000000,0x1f007c01f007c01f007c01f007c01f007c01f00⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR13 : Wire := ⟨1047583,0x3fffffffffffffffff0003fff,0x1f0f7c3df0f7c3df0f7c3df0f7c3df0f7c3df0f⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR14 : Wire := ⟨1048544,0x3ffffffffffffffffffffc000,0x1ff07fc1ff07fc1ff07fc1ff07fc1ff07fc1ff0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR15 : Wire := ⟨1048575,0x3ffffffffffffffffffffffff,0x1fff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR16 : Wire := ⟨32505856,0x3fffffffffffffc000000000000000000000000,0x200080020008002000800200080020008002000⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR17 : Wire := ⟨32505887,0x3fffffffffffffc000000000000000000003fff,0x200f803e00f803e00f803e00f803e00f803e00f⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR18 : Wire := ⟨32506848,0x3fffffffffffffc00000000000000000fffc000,0x20f083c20f083c20f083c20f083c20f083c20f0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR19 : Wire := ⟨32506879,0x3fffffffffffffc00000000000000000fffffff,0x20ff83fe0ff83fe0ff83fe0ff83fe0ff83fe0ff⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR20 : Wire := ⟨32537600,0x3fffffffffffffc00000000000003fff0000000,0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR21 : Wire := ⟨32537631,0x3fffffffffffffc00000000000003fff0003fff,0x2f0fbc3ef0fbc3ef0fbc3ef0fbc3ef0fbc3ef0f⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR22 : Wire := ⟨32538592,0x3fffffffffffffc00000000000003ffffffc000,0x2ff0bfc2ff0bfc2ff0bfc2ff0bfc2ff0bfc2ff0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR23 : Wire := ⟨32538623,0x3fffffffffffffc00000000000003ffffffffff,0x2fffbffefffbffefffbffefffbffefffbffefff⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR24 : Wire := ⟨33521664,0x3fffffffffffffffffffffffffffc0000000000,0x3000c003000c003000c003000c003000c003000⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR25 : Wire := ⟨33521695,0x3fffffffffffffffffffffffffffc0000003fff,0x300fc03f00fc03f00fc03f00fc03f00fc03f00f⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR26 : Wire := ⟨33522656,0x3fffffffffffffffffffffffffffc000fffc000,0x30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR27 : Wire := ⟨33522687,0x3fffffffffffffffffffffffffffc000fffffff,0x30ffc3ff0ffc3ff0ffc3ff0ffc3ff0ffc3ff0ff⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR28 : Wire := ⟨33553408,0x3fffffffffffffffffffffffffffffff0000000,0x3f00fc03f00fc03f00fc03f00fc03f00fc03f00⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR29 : Wire := ⟨33553439,0x3fffffffffffffffffffffffffffffff0003fff,0x3f0ffc3ff0ffc3ff0ffc3ff0ffc3ff0ffc3ff0f⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR30 : Wire := ⟨33554400,0x3ffffffffffffffffffffffffffffffffffc000,0x3ff0ffc3ff0ffc3ff0ffc3ff0ffc3ff0ffc3ff0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WR31 : Wire := ⟨33554431,0x3ffffffffffffffffffffffffffffffffffffff,0x3ffffffffffffffffffffffffffffffffffffff⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR3_0 : List (List Wire) := [[WR9,WR18,WR28],[WR9,WR20,WR26],[WR10,WR17,WR28],[WR10,WR20,WR25],[WR12,WR17,WR26],[WR12,WR18,WR25]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR3 : List (List Wire) := GR3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_0 : List (List Wire) := [[WR0,WR9,WR18,WR28],[WR0,WR9,WR20,WR26],[WR0,WR10,WR17,WR28],[WR0,WR10,WR20,WR25],[WR0,WR12,WR17,WR26],[WR0,WR12,WR18,WR25],[WR1,WR8,WR18,WR20],[WR1,WR8,WR18,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_1 : List (List Wire) := [[WR1,WR8,WR20,WR26],[WR1,WR9,WR18,WR28],[WR1,WR9,WR20,WR26],[WR1,WR10,WR12,WR16],[WR1,WR10,WR16,WR28],[WR1,WR10,WR17,WR28],[WR1,WR10,WR18,WR28],[WR1,WR10,WR19,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_2 : List (List Wire) := [[WR1,WR10,WR20,WR24],[WR1,WR10,WR20,WR25],[WR1,WR11,WR18,WR28],[WR1,WR12,WR16,WR26],[WR1,WR12,WR17,WR26],[WR1,WR12,WR18,WR24],[WR1,WR12,WR18,WR25],[WR1,WR12,WR20,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_3 : List (List Wire) := [[WR1,WR12,WR21,WR26],[WR1,WR13,WR20,WR26],[WR2,WR8,WR17,WR20],[WR2,WR8,WR17,WR28],[WR2,WR8,WR20,WR25],[WR2,WR9,WR12,WR16],[WR2,WR9,WR16,WR28],[WR2,WR9,WR17,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_4 : List (List Wire) := [[WR2,WR9,WR18,WR28],[WR2,WR9,WR19,WR28],[WR2,WR9,WR20,WR24],[WR2,WR9,WR20,WR26],[WR2,WR10,WR17,WR28],[WR2,WR10,WR20,WR25],[WR2,WR11,WR17,WR28],[WR2,WR12,WR16,WR25]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_5 : List (List Wire) := [[WR2,WR12,WR17,WR24],[WR2,WR12,WR17,WR26],[WR2,WR12,WR18,WR25],[WR2,WR12,WR20,WR25],[WR2,WR12,WR22,WR25],[WR2,WR14,WR20,WR25],[WR3,WR9,WR18,WR28],[WR3,WR9,WR20,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_6 : List (List Wire) := [[WR3,WR10,WR17,WR28],[WR3,WR10,WR20,WR25],[WR3,WR12,WR17,WR26],[WR3,WR12,WR18,WR25],[WR3,WR12,WR21,WR26],[WR3,WR12,WR22,WR25],[WR3,WR13,WR20,WR26],[WR3,WR13,WR22,WR24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_7 : List (List Wire) := [[WR3,WR14,WR20,WR25],[WR3,WR14,WR21,WR24],[WR4,WR8,WR17,WR18],[WR4,WR8,WR17,WR26],[WR4,WR8,WR18,WR25],[WR4,WR9,WR10,WR16],[WR4,WR9,WR16,WR26],[WR4,WR9,WR17,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_8 : List (List Wire) := [[WR4,WR9,WR18,WR24],[WR4,WR9,WR18,WR28],[WR4,WR9,WR20,WR26],[WR4,WR9,WR21,WR26],[WR4,WR10,WR16,WR25],[WR4,WR10,WR17,WR24],[WR4,WR10,WR17,WR28],[WR4,WR10,WR18,WR25]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_9 : List (List Wire) := [[WR4,WR10,WR20,WR25],[WR4,WR10,WR22,WR25],[WR4,WR12,WR17,WR26],[WR4,WR12,WR18,WR25],[WR4,WR13,WR17,WR26],[WR4,WR14,WR18,WR25],[WR5,WR9,WR18,WR28],[WR5,WR9,WR20,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_10 : List (List Wire) := [[WR5,WR10,WR17,WR28],[WR5,WR10,WR19,WR28],[WR5,WR10,WR20,WR25],[WR5,WR10,WR22,WR25],[WR5,WR11,WR18,WR28],[WR5,WR11,WR22,WR24],[WR5,WR12,WR17,WR26],[WR5,WR12,WR18,WR25]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_11 : List (List Wire) := [[WR5,WR14,WR18,WR25],[WR5,WR14,WR19,WR24],[WR6,WR9,WR18,WR28],[WR6,WR9,WR19,WR28],[WR6,WR9,WR20,WR26],[WR6,WR9,WR21,WR26],[WR6,WR10,WR17,WR28],[WR6,WR10,WR20,WR25]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_12 : List (List Wire) := [[WR6,WR11,WR17,WR28],[WR6,WR11,WR21,WR24],[WR6,WR12,WR17,WR26],[WR6,WR12,WR18,WR25],[WR6,WR13,WR17,WR26],[WR6,WR13,WR19,WR24],[WR7,WR9,WR18,WR28],[WR7,WR9,WR20,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_13 : List (List Wire) := [[WR7,WR10,WR17,WR28],[WR7,WR10,WR20,WR25],[WR7,WR12,WR17,WR26],[WR7,WR12,WR18,WR25],[WR8,WR9,WR18,WR20],[WR8,WR9,WR18,WR28],[WR8,WR9,WR20,WR26],[WR8,WR10,WR17,WR20]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_14 : List (List Wire) := [[WR8,WR10,WR17,WR28],[WR8,WR10,WR20,WR25],[WR8,WR12,WR17,WR18],[WR8,WR12,WR17,WR26],[WR8,WR12,WR18,WR25],[WR8,WR17,WR18,WR20],[WR8,WR17,WR18,WR28],[WR8,WR17,WR20,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_15 : List (List Wire) := [[WR8,WR17,WR26,WR28],[WR8,WR18,WR20,WR25],[WR8,WR18,WR25,WR28],[WR8,WR19,WR21,WR22],[WR8,WR19,WR21,WR30],[WR8,WR19,WR22,WR29],[WR8,WR19,WR29,WR30],[WR8,WR20,WR25,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_16 : List (List Wire) := [[WR8,WR21,WR22,WR27],[WR8,WR21,WR27,WR30],[WR8,WR22,WR27,WR29],[WR9,WR10,WR12,WR16],[WR9,WR10,WR16,WR20],[WR9,WR10,WR16,WR28],[WR9,WR10,WR17,WR20],[WR9,WR10,WR17,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_17 : List (List Wire) := [[WR9,WR10,WR18,WR20],[WR9,WR10,WR18,WR28],[WR9,WR10,WR19,WR20],[WR9,WR10,WR19,WR28],[WR9,WR10,WR20,WR24],[WR9,WR10,WR20,WR25],[WR9,WR10,WR20,WR26],[WR9,WR10,WR20,WR27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_18 : List (List Wire) := [[WR9,WR11,WR18,WR28],[WR9,WR11,WR20,WR26],[WR9,WR12,WR16,WR18],[WR9,WR12,WR16,WR26],[WR9,WR12,WR17,WR18],[WR9,WR12,WR17,WR26],[WR9,WR12,WR18,WR20],[WR9,WR12,WR18,WR21]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_19 : List (List Wire) := [[WR9,WR12,WR18,WR24],[WR9,WR12,WR18,WR25],[WR9,WR12,WR18,WR28],[WR9,WR12,WR18,WR29],[WR9,WR12,WR20,WR26],[WR9,WR12,WR21,WR26],[WR9,WR13,WR18,WR28],[WR9,WR13,WR20,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_20 : List (List Wire) := [[WR9,WR14,WR18,WR20],[WR9,WR14,WR18,WR21],[WR9,WR14,WR18,WR28],[WR9,WR14,WR18,WR29],[WR9,WR14,WR19,WR20],[WR9,WR14,WR19,WR28],[WR9,WR14,WR20,WR26],[WR9,WR14,WR20,WR27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_21 : List (List Wire) := [[WR9,WR14,WR21,WR26],[WR9,WR15,WR18,WR28],[WR9,WR15,WR20,WR26],[WR9,WR16,WR18,WR28],[WR9,WR16,WR20,WR26],[WR9,WR16,WR26,WR28],[WR9,WR17,WR18,WR28],[WR9,WR17,WR20,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_22 : List (List Wire) := [[WR9,WR17,WR26,WR28],[WR9,WR18,WR19,WR28],[WR9,WR18,WR20,WR24],[WR9,WR18,WR20,WR26],[WR9,WR18,WR20,WR28],[WR9,WR18,WR20,WR30],[WR9,WR18,WR21,WR28],[WR9,WR18,WR21,WR30]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_23 : List (List Wire) := [[WR9,WR18,WR22,WR28],[WR9,WR18,WR23,WR28],[WR9,WR18,WR24,WR28],[WR9,WR18,WR25,WR28],[WR9,WR18,WR26,WR28],[WR9,WR18,WR27,WR28],[WR9,WR18,WR28,WR29],[WR9,WR18,WR28,WR30]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_24 : List (List Wire) := [[WR9,WR18,WR28,WR31],[WR9,WR18,WR29,WR30],[WR9,WR19,WR20,WR26],[WR9,WR19,WR20,WR30],[WR9,WR19,WR21,WR30],[WR9,WR19,WR22,WR28],[WR9,WR19,WR26,WR28],[WR9,WR19,WR28,WR30]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_25 : List (List Wire) := [[WR9,WR19,WR29,WR30],[WR9,WR20,WR21,WR26],[WR9,WR20,WR22,WR26],[WR9,WR20,WR23,WR26],[WR9,WR20,WR24,WR26],[WR9,WR20,WR25,WR26],[WR9,WR20,WR26,WR27],[WR9,WR20,WR26,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_26 : List (List Wire) := [[WR9,WR20,WR26,WR29],[WR9,WR20,WR26,WR30],[WR9,WR20,WR26,WR31],[WR9,WR20,WR27,WR30],[WR9,WR21,WR22,WR26],[WR9,WR21,WR26,WR28],[WR9,WR21,WR26,WR30],[WR9,WR21,WR27,WR30]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_27 : List (List Wire) := [[WR9,WR22,WR26,WR28],[WR9,WR22,WR26,WR29],[WR9,WR22,WR27,WR28],[WR9,WR23,WR26,WR28],[WR10,WR11,WR17,WR28],[WR10,WR11,WR20,WR25],[WR10,WR12,WR16,WR17],[WR10,WR12,WR16,WR25]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_28 : List (List Wire) := [[WR10,WR12,WR17,WR18],[WR10,WR12,WR17,WR20],[WR10,WR12,WR17,WR22],[WR10,WR12,WR17,WR24],[WR10,WR12,WR17,WR26],[WR10,WR12,WR17,WR28],[WR10,WR12,WR17,WR30],[WR10,WR12,WR18,WR25]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_29 : List (List Wire) := [[WR10,WR12,WR20,WR25],[WR10,WR12,WR22,WR25],[WR10,WR13,WR17,WR20],[WR10,WR13,WR17,WR22],[WR10,WR13,WR17,WR28],[WR10,WR13,WR17,WR30],[WR10,WR13,WR19,WR20],[WR10,WR13,WR19,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_30 : List (List Wire) := [[WR10,WR13,WR20,WR25],[WR10,WR13,WR20,WR27],[WR10,WR13,WR22,WR25],[WR10,WR14,WR17,WR28],[WR10,WR14,WR20,WR25],[WR10,WR15,WR17,WR28],[WR10,WR15,WR20,WR25],[WR10,WR16,WR17,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_31 : List (List Wire) := [[WR10,WR16,WR20,WR25],[WR10,WR16,WR25,WR28],[WR10,WR17,WR18,WR28],[WR10,WR17,WR19,WR28],[WR10,WR17,WR20,WR24],[WR10,WR17,WR20,WR25],[WR10,WR17,WR20,WR28],[WR10,WR17,WR20,WR29]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_32 : List (List Wire) := [[WR10,WR17,WR21,WR28],[WR10,WR17,WR22,WR28],[WR10,WR17,WR22,WR29],[WR10,WR17,WR23,WR28],[WR10,WR17,WR24,WR28],[WR10,WR17,WR25,WR28],[WR10,WR17,WR26,WR28],[WR10,WR17,WR27,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_33 : List (List Wire) := [[WR10,WR17,WR28,WR29],[WR10,WR17,WR28,WR30],[WR10,WR17,WR28,WR31],[WR10,WR17,WR29,WR30],[WR10,WR18,WR20,WR25],[WR10,WR18,WR25,WR28],[WR10,WR19,WR20,WR25],[WR10,WR19,WR20,WR29]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_34 : List (List Wire) := [[WR10,WR19,WR21,WR28],[WR10,WR19,WR22,WR29],[WR10,WR19,WR25,WR28],[WR10,WR19,WR28,WR29],[WR10,WR19,WR29,WR30],[WR10,WR20,WR21,WR25],[WR10,WR20,WR22,WR25],[WR10,WR20,WR23,WR25]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_35 : List (List Wire) := [[WR10,WR20,WR24,WR25],[WR10,WR20,WR25,WR26],[WR10,WR20,WR25,WR27],[WR10,WR20,WR25,WR28],[WR10,WR20,WR25,WR29],[WR10,WR20,WR25,WR30],[WR10,WR20,WR25,WR31],[WR10,WR20,WR27,WR29]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_36 : List (List Wire) := [[WR10,WR21,WR22,WR25],[WR10,WR21,WR25,WR28],[WR10,WR21,WR25,WR30],[WR10,WR21,WR27,WR28],[WR10,WR22,WR25,WR28],[WR10,WR22,WR25,WR29],[WR10,WR22,WR27,WR29],[WR10,WR23,WR25,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_37 : List (List Wire) := [[WR11,WR12,WR17,WR18],[WR11,WR12,WR17,WR22],[WR11,WR12,WR17,WR26],[WR11,WR12,WR17,WR30],[WR11,WR12,WR18,WR21],[WR11,WR12,WR18,WR25],[WR11,WR12,WR18,WR29],[WR11,WR12,WR21,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_38 : List (List Wire) := [[WR11,WR12,WR22,WR25],[WR11,WR13,WR14,WR16],[WR11,WR13,WR16,WR30],[WR11,WR13,WR17,WR30],[WR11,WR13,WR18,WR28],[WR11,WR13,WR20,WR26],[WR11,WR13,WR22,WR24],[WR11,WR14,WR16,WR29]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_39 : List (List Wire) := [[WR11,WR14,WR17,WR28],[WR11,WR14,WR18,WR29],[WR11,WR14,WR20,WR25],[WR11,WR14,WR21,WR24],[WR11,WR16,WR29,WR30],[WR11,WR17,WR18,WR28],[WR11,WR17,WR22,WR28],[WR11,WR17,WR26,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_40 : List (List Wire) := [[WR11,WR17,WR28,WR30],[WR11,WR17,WR29,WR30],[WR11,WR18,WR21,WR28],[WR11,WR18,WR25,WR28],[WR11,WR18,WR28,WR29],[WR11,WR18,WR29,WR30],[WR11,WR19,WR29,WR30],[WR11,WR20,WR25,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_41 : List (List Wire) := [[WR11,WR20,WR25,WR30],[WR11,WR20,WR26,WR29],[WR11,WR21,WR22,WR24],[WR11,WR21,WR24,WR30],[WR11,WR21,WR25,WR30],[WR11,WR21,WR26,WR28],[WR11,WR22,WR24,WR29],[WR11,WR22,WR25,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_42 : List (List Wire) := [[WR11,WR22,WR26,WR29],[WR12,WR13,WR17,WR26],[WR12,WR13,WR18,WR25],[WR12,WR14,WR17,WR26],[WR12,WR14,WR18,WR25],[WR12,WR15,WR17,WR26],[WR12,WR15,WR18,WR25],[WR12,WR16,WR17,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_43 : List (List Wire) := [[WR12,WR16,WR18,WR25],[WR12,WR16,WR25,WR26],[WR12,WR17,WR18,WR24],[WR12,WR17,WR18,WR25],[WR12,WR17,WR18,WR26],[WR12,WR17,WR18,WR27],[WR12,WR17,WR19,WR26],[WR12,WR17,WR20,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_44 : List (List Wire) := [[WR12,WR17,WR21,WR26],[WR12,WR17,WR22,WR26],[WR12,WR17,WR22,WR27],[WR12,WR17,WR23,WR26],[WR12,WR17,WR24,WR26],[WR12,WR17,WR25,WR26],[WR12,WR17,WR26,WR27],[WR12,WR17,WR26,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_45 : List (List Wire) := [[WR12,WR17,WR26,WR29],[WR12,WR17,WR26,WR30],[WR12,WR17,WR26,WR31],[WR12,WR17,WR27,WR30],[WR12,WR18,WR19,WR25],[WR12,WR18,WR20,WR25],[WR12,WR18,WR21,WR25],[WR12,WR18,WR21,WR27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_46 : List (List Wire) := [[WR12,WR18,WR22,WR25],[WR12,WR18,WR23,WR25],[WR12,WR18,WR24,WR25],[WR12,WR18,WR25,WR26],[WR12,WR18,WR25,WR27],[WR12,WR18,WR25,WR28],[WR12,WR18,WR25,WR29],[WR12,WR18,WR25,WR30]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_47 : List (List Wire) := [[WR12,WR18,WR25,WR31],[WR12,WR18,WR27,WR29],[WR12,WR19,WR21,WR26],[WR12,WR19,WR22,WR25],[WR12,WR19,WR25,WR26],[WR12,WR19,WR25,WR30],[WR12,WR19,WR26,WR29],[WR12,WR20,WR25,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_48 : List (List Wire) := [[WR12,WR21,WR22,WR27],[WR12,WR21,WR25,WR26],[WR12,WR21,WR26,WR27],[WR12,WR21,WR27,WR30],[WR12,WR22,WR25,WR26],[WR12,WR22,WR25,WR27],[WR12,WR22,WR27,WR29],[WR12,WR23,WR25,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_49 : List (List Wire) := [[WR13,WR14,WR16,WR27],[WR13,WR14,WR17,WR26],[WR13,WR14,WR18,WR25],[WR13,WR14,WR19,WR24],[WR13,WR14,WR20,WR27],[WR13,WR16,WR27,WR30],[WR13,WR17,WR20,WR26],[WR13,WR17,WR22,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_50 : List (List Wire) := [[WR13,WR17,WR26,WR28],[WR13,WR17,WR26,WR30],[WR13,WR17,WR27,WR30],[WR13,WR18,WR25,WR28],[WR13,WR18,WR25,WR30],[WR13,WR18,WR27,WR28],[WR13,WR19,WR20,WR26],[WR13,WR19,WR22,WR24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_51 : List (List Wire) := [[WR13,WR19,WR24,WR30],[WR13,WR19,WR25,WR30],[WR13,WR19,WR26,WR28],[WR13,WR20,WR25,WR26],[WR13,WR20,WR26,WR27],[WR13,WR20,WR27,WR30],[WR13,WR21,WR27,WR30],[WR13,WR22,WR24,WR27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_52 : List (List Wire) := [[WR13,WR22,WR25,WR26],[WR13,WR22,WR27,WR28],[WR14,WR16,WR27,WR29],[WR14,WR17,WR26,WR28],[WR14,WR17,WR26,WR29],[WR14,WR17,WR27,WR28],[WR14,WR18,WR20,WR25],[WR14,WR18,WR21,WR25]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_53 : List (List Wire) := [[WR14,WR18,WR25,WR28],[WR14,WR18,WR25,WR29],[WR14,WR18,WR27,WR29],[WR14,WR19,WR20,WR25],[WR14,WR19,WR21,WR24],[WR14,WR19,WR24,WR29],[WR14,WR19,WR25,WR28],[WR14,WR19,WR26,WR29]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_54 : List (List Wire) := [[WR14,WR20,WR25,WR26],[WR14,WR20,WR25,WR27],[WR14,WR20,WR27,WR29],[WR14,WR21,WR24,WR27],[WR14,WR21,WR25,WR26],[WR14,WR21,WR27,WR28],[WR14,WR22,WR27,WR29],[WR15,WR17,WR26,WR28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4_55 : List (List Wire) := [[WR15,WR18,WR25,WR28],[WR15,WR20,WR25,WR26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GR4 : List (List Wire) := GR4_0 ++ GR4_1 ++ GR4_2 ++ GR4_3 ++ GR4_4 ++ GR4_5 ++ GR4_6 ++ GR4_7 ++ GR4_8 ++ GR4_9 ++ GR4_10 ++ GR4_11 ++ GR4_12 ++ GR4_13 ++ GR4_14 ++ GR4_15 ++ GR4_16 ++ GR4_17 ++ GR4_18 ++ GR4_19 ++ GR4_20 ++ GR4_21 ++ GR4_22 ++ GR4_23 ++ GR4_24 ++ GR4_25 ++ GR4_26 ++ GR4_27 ++ GR4_28 ++ GR4_29 ++ GR4_30 ++ GR4_31 ++ GR4_32 ++ GR4_33 ++ GR4_34 ++ GR4_35 ++ GR4_36 ++ GR4_37 ++ GR4_38 ++ GR4_39 ++ GR4_40 ++ GR4_41 ++ GR4_42 ++ GR4_43 ++ GR4_44 ++ GR4_45 ++ GR4_46 ++ GR4_47 ++ GR4_48 ++ GR4_49 ++ GR4_50 ++ GR4_51 ++ GR4_52 ++ GR4_53 ++ GR4_54 ++ GR4_55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC0 : Wire := ⟨0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC1 : Wire := ⟨1082401,0xfffc0000000000fffc0000003fff,0x11004401100440110044011004401100440110⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC2 : Wire := ⟨2164802,0x3fff00000000003fff0000000fffc000,0x20108042010804201080420108042010804201⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC3 : Wire := ⟨3247203,0x3ffffffc0000003ffffffc000fffffff,0x3110c443110c443110c443110c443110c44311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC4 : Wire := ⟨4329604,0xfffc0000000000fffc0000003fff0000000,0x2200880220088022008802200880220088022⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC5 : Wire := ⟨5412005,0xfffc000fffc000fffc000fffffff0003fff,0x13204c813204c813204c813204c813204c8132⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC6 : Wire := ⟨6494406,0xfffffff0000000fffffff0003ffffffc000,0x223088c223088c223088c223088c223088c223⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC7 : Wire := ⟨7576807,0xffffffffffc000fffffffffffffffffffff,0x3330ccc3330ccc3330ccc3330ccc3330ccc333⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC8 : Wire := ⟨8659208,0x3fff000000000000000000000,0x244491124449112444911244491124449112444⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC9 : Wire := ⟨9741609,0xfffffff0000000fffc0000003fff,0x255495525549552554955255495525549552554⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC10 : Wire := ⟨10824010,0x3fff0003fff0003fff0000000fffc000,0x264599166459916645991664599166459916645⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC11 : Wire := ⟨11906411,0x3ffffffffff0003ffffffc000fffffff,0x27559d567559d567559d567559d567559d56755⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC12 : Wire := ⟨12988812,0xfffc0000003ffffffc0000003fff0000000,0x2466919a466919a466919a466919a466919a466⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC13 : Wire := ⟨14071213,0xfffc000ffffffffffc000fffffff0003fff,0x257695da57695da57695da57695da57695da576⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC14 : Wire := ⟨15153614,0xfffffff0003ffffffffff0003ffffffc000,0x2667999e667999e667999e667999e667999e667⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC15 : Wire := ⟨16236015,0xfffffffffffffffffffffffffffffffffff,0x27779dde7779dde7779dde7779dde7779dde777⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC16 : Wire := ⟨17318416,0x3fff00000000000000000000000000000000000,0x188862218886221888622188862218886221888⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC17 : Wire := ⟨18400817,0x3fff0000000fffc0000000000fffc0000003fff,0x199866619986661998666199866619986661998⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC18 : Wire := ⟨19483218,0x3fff0003fff00000000003fff0000000fffc000,0x1a896a25a896a25a896a25a896a25a896a25a89⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC19 : Wire := ⟨20565619,0x3fff0003ffffffc0000003ffffffc000fffffff,0x1b996e65b996e65b996e65b996e65b996e65b99⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC20 : Wire := ⟨21648020,0x3ffffffc0000000000fffc0000003fff0000000,0x18aa62a98aa62a98aa62a98aa62a98aa62a98aa⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC21 : Wire := ⟨22730421,0x3ffffffc000fffc000fffc000fffffff0003fff,0x19ba66e99ba66e99ba66e99ba66e99ba66e99ba⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC22 : Wire := ⟨23812822,0x3ffffffffff0000000fffffff0003ffffffc000,0x1aab6aadaab6aadaab6aadaab6aadaab6aadaab⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC23 : Wire := ⟨24895223,0x3fffffffffffffc000fffffffffffffffffffff,0x1bbb6eedbbb6eedbbb6eedbbb6eedbbb6eedbbb⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC24 : Wire := ⟨25977624,0x3fff00000000003fff000000000000000000000,0x3cccf333cccf333cccf333cccf333cccf333ccc⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC25 : Wire := ⟨27060025,0x3fff0000000fffffff0000000fffc0000003fff,0x3ddcf773ddcf773ddcf773ddcf773ddcf773ddc⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC26 : Wire := ⟨28142426,0x3fff0003fff0003fff0003fff0000000fffc000,0x3ecdfb37ecdfb37ecdfb37ecdfb37ecdfb37ecd⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC27 : Wire := ⟨29224827,0x3fff0003ffffffffff0003ffffffc000fffffff,0x3fddff77fddff77fddff77fddff77fddff77fdd⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC28 : Wire := ⟨30307228,0x3ffffffc0000003ffffffc0000003fff0000000,0x3ceef3bbceef3bbceef3bbceef3bbceef3bbcee⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC29 : Wire := ⟨31389629,0x3ffffffc000ffffffffffc000fffffff0003fff,0x3dfef7fbdfef7fbdfef7fbdfef7fbdfef7fbdfe⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC30 : Wire := ⟨32472030,0x3ffffffffff0003ffffffffff0003ffffffc000,0x3eeffbbfeeffbbfeeffbbfeeffbbfeeffbbfeef⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WC31 : Wire := ⟨33554431,0x3ffffffffffffffffffffffffffffffffffffff,0x3ffffffffffffffffffffffffffffffffffffff⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC3_0 : List (List Wire) := [[WC3,WC13,WC22],[WC3,WC14,WC21],[WC5,WC11,WC22],[WC5,WC14,WC19],[WC6,WC11,WC21],[WC6,WC13,WC19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC3 : List (List Wire) := GC3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_0 : List (List Wire) := [[WC1,WC2,WC12,WC20],[WC1,WC2,WC12,WC21],[WC1,WC2,WC12,WC22],[WC1,WC2,WC12,WC23],[WC1,WC2,WC13,WC20],[WC1,WC2,WC13,WC22],[WC1,WC2,WC14,WC20],[WC1,WC2,WC14,WC21]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_1 : List (List Wire) := [[WC1,WC2,WC15,WC20],[WC1,WC3,WC12,WC22],[WC1,WC3,WC13,WC22],[WC1,WC3,WC14,WC20],[WC1,WC3,WC14,WC21],[WC1,WC4,WC10,WC18],[WC1,WC4,WC10,WC19],[WC1,WC4,WC10,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_2 : List (List Wire) := [[WC1,WC4,WC10,WC23],[WC1,WC4,WC11,WC18],[WC1,WC4,WC11,WC22],[WC1,WC4,WC14,WC18],[WC1,WC4,WC14,WC19],[WC1,WC4,WC15,WC18],[WC1,WC5,WC10,WC22],[WC1,WC5,WC11,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_3 : List (List Wire) := [[WC1,WC5,WC14,WC18],[WC1,WC5,WC14,WC19],[WC1,WC6,WC10,WC20],[WC1,WC6,WC10,WC21],[WC1,WC6,WC11,WC20],[WC1,WC6,WC11,WC21],[WC1,WC6,WC12,WC18],[WC1,WC6,WC12,WC19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_4 : List (List Wire) := [[WC1,WC6,WC13,WC18],[WC1,WC6,WC13,WC19],[WC1,WC7,WC10,WC20],[WC1,WC7,WC12,WC18],[WC1,WC10,WC12,WC22],[WC1,WC10,WC12,WC23],[WC1,WC10,WC13,WC22],[WC1,WC11,WC12,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_5 : List (List Wire) := [[WC1,WC11,WC13,WC22],[WC1,WC14,WC18,WC20],[WC1,WC14,WC18,WC21],[WC1,WC14,WC19,WC20],[WC1,WC14,WC19,WC21],[WC1,WC15,WC18,WC20],[WC2,WC3,WC12,WC21],[WC2,WC3,WC13,WC20]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_6 : List (List Wire) := [[WC2,WC3,WC13,WC22],[WC2,WC3,WC14,WC21],[WC2,WC4,WC9,WC17],[WC2,WC4,WC9,WC19],[WC2,WC4,WC9,WC21],[WC2,WC4,WC9,WC23],[WC2,WC4,WC11,WC17],[WC2,WC4,WC11,WC21]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_7 : List (List Wire) := [[WC2,WC4,WC13,WC17],[WC2,WC4,WC13,WC19],[WC2,WC4,WC15,WC17],[WC2,WC5,WC9,WC20],[WC2,WC5,WC9,WC22],[WC2,WC5,WC11,WC20],[WC2,WC5,WC11,WC22],[WC2,WC5,WC12,WC17]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_8 : List (List Wire) := [[WC2,WC5,WC12,WC19],[WC2,WC5,WC14,WC17],[WC2,WC5,WC14,WC19],[WC2,WC6,WC9,WC21],[WC2,WC6,WC11,WC21],[WC2,WC6,WC13,WC17],[WC2,WC6,WC13,WC19],[WC2,WC7,WC9,WC20]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_9 : List (List Wire) := [[WC2,WC7,WC12,WC17],[WC2,WC9,WC12,WC21],[WC2,WC9,WC12,WC23],[WC2,WC9,WC14,WC21],[WC2,WC11,WC12,WC21],[WC2,WC11,WC14,WC21],[WC2,WC13,WC17,WC20],[WC2,WC13,WC17,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_10 : List (List Wire) := [[WC2,WC13,WC19,WC20],[WC2,WC13,WC19,WC22],[WC2,WC15,WC17,WC20],[WC3,WC4,WC9,WC18],[WC3,WC4,WC9,WC22],[WC3,WC4,WC10,WC17],[WC3,WC4,WC10,WC21],[WC3,WC4,WC13,WC18]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_11 : List (List Wire) := [[WC3,WC4,WC13,WC22],[WC3,WC4,WC14,WC17],[WC3,WC4,WC14,WC21],[WC3,WC5,WC8,WC22],[WC3,WC5,WC9,WC22],[WC3,WC5,WC10,WC20],[WC3,WC5,WC10,WC22],[WC3,WC5,WC11,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_12 : List (List Wire) := [[WC3,WC5,WC12,WC18],[WC3,WC5,WC12,WC22],[WC3,WC5,WC13,WC22],[WC3,WC5,WC14,WC16],[WC3,WC5,WC14,WC17],[WC3,WC5,WC14,WC18],[WC3,WC5,WC14,WC19],[WC3,WC5,WC14,WC20]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_13 : List (List Wire) := [[WC3,WC5,WC14,WC21],[WC3,WC5,WC14,WC22],[WC3,WC5,WC14,WC23],[WC3,WC5,WC15,WC22],[WC3,WC6,WC8,WC21],[WC3,WC6,WC9,WC20],[WC3,WC6,WC9,WC21],[WC3,WC6,WC10,WC21]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_14 : List (List Wire) := [[WC3,WC6,WC11,WC21],[WC3,WC6,WC12,WC17],[WC3,WC6,WC12,WC21],[WC3,WC6,WC13,WC16],[WC3,WC6,WC13,WC17],[WC3,WC6,WC13,WC18],[WC3,WC6,WC13,WC19],[WC3,WC6,WC13,WC20]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_15 : List (List Wire) := [[WC3,WC6,WC13,WC21],[WC3,WC6,WC13,WC22],[WC3,WC6,WC13,WC23],[WC3,WC6,WC14,WC21],[WC3,WC6,WC15,WC21],[WC3,WC7,WC13,WC22],[WC3,WC7,WC14,WC21],[WC3,WC8,WC13,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_16 : List (List Wire) := [[WC3,WC8,WC14,WC21],[WC3,WC9,WC12,WC22],[WC3,WC9,WC13,WC22],[WC3,WC9,WC14,WC20],[WC3,WC9,WC14,WC21],[WC3,WC10,WC12,WC21],[WC3,WC10,WC13,WC20],[WC3,WC10,WC13,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_17 : List (List Wire) := [[WC3,WC10,WC14,WC21],[WC3,WC11,WC13,WC22],[WC3,WC11,WC14,WC21],[WC3,WC12,WC13,WC22],[WC3,WC12,WC14,WC21],[WC3,WC12,WC17,WC22],[WC3,WC12,WC18,WC21],[WC3,WC12,WC21,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_18 : List (List Wire) := [[WC3,WC12,WC21,WC26],[WC3,WC12,WC21,WC30],[WC3,WC12,WC22,WC25],[WC3,WC12,WC22,WC29],[WC3,WC13,WC14,WC20],[WC3,WC13,WC14,WC21],[WC3,WC13,WC14,WC22],[WC3,WC13,WC14,WC23]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_19 : List (List Wire) := [[WC3,WC13,WC15,WC22],[WC3,WC13,WC16,WC22],[WC3,WC13,WC17,WC22],[WC3,WC13,WC18,WC20],[WC3,WC13,WC18,WC22],[WC3,WC13,WC19,WC22],[WC3,WC13,WC20,WC22],[WC3,WC13,WC20,WC26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_20 : List (List Wire) := [[WC3,WC13,WC20,WC30],[WC3,WC13,WC21,WC22],[WC3,WC13,WC21,WC30],[WC3,WC13,WC22,WC23],[WC3,WC13,WC22,WC24],[WC3,WC13,WC22,WC25],[WC3,WC13,WC22,WC26],[WC3,WC13,WC22,WC27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_21 : List (List Wire) := [[WC3,WC13,WC22,WC28],[WC3,WC13,WC22,WC29],[WC3,WC13,WC22,WC30],[WC3,WC13,WC23,WC30],[WC3,WC14,WC15,WC21],[WC3,WC14,WC16,WC21],[WC3,WC14,WC17,WC20],[WC3,WC14,WC17,WC21]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_22 : List (List Wire) := [[WC3,WC14,WC18,WC21],[WC3,WC14,WC19,WC21],[WC3,WC14,WC20,WC21],[WC3,WC14,WC20,WC25],[WC3,WC14,WC20,WC29],[WC3,WC14,WC21,WC22],[WC3,WC14,WC21,WC23],[WC3,WC14,WC21,WC24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_23 : List (List Wire) := [[WC3,WC14,WC21,WC25],[WC3,WC14,WC21,WC26],[WC3,WC14,WC21,WC27],[WC3,WC14,WC21,WC28],[WC3,WC14,WC21,WC29],[WC3,WC14,WC21,WC30],[WC3,WC14,WC22,WC29],[WC3,WC14,WC23,WC29]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_24 : List (List Wire) := [[WC3,WC15,WC21,WC22],[WC3,WC15,WC21,WC30],[WC3,WC15,WC22,WC29],[WC4,WC5,WC10,WC19],[WC4,WC5,WC11,WC18],[WC4,WC5,WC11,WC22],[WC4,WC5,WC14,WC19],[WC4,WC6,WC9,WC19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_25 : List (List Wire) := [[WC4,WC6,WC11,WC17],[WC4,WC6,WC11,WC21],[WC4,WC6,WC13,WC19],[WC4,WC7,WC9,WC18],[WC4,WC7,WC10,WC17],[WC4,WC9,WC10,WC19],[WC4,WC9,WC10,WC23],[WC4,WC9,WC14,WC19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_26 : List (List Wire) := [[WC4,WC10,WC13,WC19],[WC4,WC11,WC17,WC18],[WC4,WC11,WC17,WC22],[WC4,WC11,WC18,WC21],[WC4,WC11,WC21,WC22],[WC4,WC13,WC14,WC19],[WC4,WC15,WC17,WC18],[WC5,WC6,WC8,WC19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_27 : List (List Wire) := [[WC5,WC6,WC9,WC18],[WC5,WC6,WC9,WC19],[WC5,WC6,WC10,WC17],[WC5,WC6,WC10,WC19],[WC5,WC6,WC11,WC16],[WC5,WC6,WC11,WC17],[WC5,WC6,WC11,WC18],[WC5,WC6,WC11,WC19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_28 : List (List Wire) := [[WC5,WC6,WC11,WC20],[WC5,WC6,WC11,WC21],[WC5,WC6,WC11,WC22],[WC5,WC6,WC11,WC23],[WC5,WC6,WC12,WC19],[WC5,WC6,WC13,WC19],[WC5,WC6,WC14,WC19],[WC5,WC6,WC15,WC19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_29 : List (List Wire) := [[WC5,WC7,WC11,WC22],[WC5,WC7,WC14,WC19],[WC5,WC8,WC11,WC22],[WC5,WC8,WC14,WC19],[WC5,WC9,WC10,WC22],[WC5,WC9,WC11,WC22],[WC5,WC9,WC14,WC18],[WC5,WC9,WC14,WC19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_30 : List (List Wire) := [[WC5,WC10,WC11,WC22],[WC5,WC10,WC12,WC19],[WC5,WC10,WC14,WC19],[WC5,WC10,WC17,WC22],[WC5,WC10,WC19,WC20],[WC5,WC10,WC19,WC22],[WC5,WC10,WC19,WC28],[WC5,WC10,WC19,WC30]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_31 : List (List Wire) := [[WC5,WC10,WC22,WC25],[WC5,WC10,WC22,WC27],[WC5,WC11,WC12,WC18],[WC5,WC11,WC12,WC22],[WC5,WC11,WC13,WC22],[WC5,WC11,WC14,WC18],[WC5,WC11,WC14,WC19],[WC5,WC11,WC14,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_32 : List (List Wire) := [[WC5,WC11,WC14,WC23],[WC5,WC11,WC15,WC22],[WC5,WC11,WC16,WC22],[WC5,WC11,WC17,WC22],[WC5,WC11,WC18,WC20],[WC5,WC11,WC18,WC22],[WC5,WC11,WC18,WC28],[WC5,WC11,WC18,WC30]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_33 : List (List Wire) := [[WC5,WC11,WC19,WC22],[WC5,WC11,WC19,WC30],[WC5,WC11,WC20,WC22],[WC5,WC11,WC21,WC22],[WC5,WC11,WC22,WC23],[WC5,WC11,WC22,WC24],[WC5,WC11,WC22,WC25],[WC5,WC11,WC22,WC26]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_34 : List (List Wire) := [[WC5,WC11,WC22,WC27],[WC5,WC11,WC22,WC28],[WC5,WC11,WC22,WC29],[WC5,WC11,WC22,WC30],[WC5,WC11,WC23,WC30],[WC5,WC12,WC14,WC19],[WC5,WC13,WC14,WC19],[WC5,WC14,WC15,WC19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_35 : List (List Wire) := [[WC5,WC14,WC16,WC19],[WC5,WC14,WC17,WC18],[WC5,WC14,WC17,WC19],[WC5,WC14,WC18,WC19],[WC5,WC14,WC18,WC25],[WC5,WC14,WC18,WC27],[WC5,WC14,WC19,WC20],[WC5,WC14,WC19,WC21]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_36 : List (List Wire) := [[WC5,WC14,WC19,WC22],[WC5,WC14,WC19,WC23],[WC5,WC14,WC19,WC24],[WC5,WC14,WC19,WC25],[WC5,WC14,WC19,WC26],[WC5,WC14,WC19,WC27],[WC5,WC14,WC19,WC28],[WC5,WC14,WC19,WC29]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_37 : List (List Wire) := [[WC5,WC14,WC19,WC30],[WC5,WC14,WC22,WC27],[WC5,WC14,WC23,WC27],[WC5,WC15,WC19,WC22],[WC5,WC15,WC19,WC30],[WC5,WC15,WC22,WC27],[WC6,WC7,WC11,WC21],[WC6,WC7,WC13,WC19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_38 : List (List Wire) := [[WC6,WC8,WC11,WC21],[WC6,WC8,WC13,WC19],[WC6,WC9,WC10,WC21],[WC6,WC9,WC11,WC21],[WC6,WC9,WC12,WC19],[WC6,WC9,WC13,WC19],[WC6,WC9,WC18,WC21],[WC6,WC9,WC19,WC20]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_39 : List (List Wire) := [[WC6,WC9,WC19,WC21],[WC6,WC9,WC19,WC28],[WC6,WC9,WC19,WC29],[WC6,WC9,WC21,WC26],[WC6,WC9,WC21,WC27],[WC6,WC10,WC11,WC21],[WC6,WC10,WC13,WC17],[WC6,WC10,WC13,WC19]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_40 : List (List Wire) := [[WC6,WC11,WC12,WC17],[WC6,WC11,WC12,WC21],[WC6,WC11,WC13,WC17],[WC6,WC11,WC13,WC19],[WC6,WC11,WC13,WC21],[WC6,WC11,WC13,WC23],[WC6,WC11,WC14,WC21],[WC6,WC11,WC15,WC21]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_41 : List (List Wire) := [[WC6,WC11,WC16,WC21],[WC6,WC11,WC17,WC20],[WC6,WC11,WC17,WC21],[WC6,WC11,WC17,WC28],[WC6,WC11,WC17,WC29],[WC6,WC11,WC18,WC21],[WC6,WC11,WC19,WC21],[WC6,WC11,WC19,WC29]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_42 : List (List Wire) := [[WC6,WC11,WC20,WC21],[WC6,WC11,WC21,WC22],[WC6,WC11,WC21,WC23],[WC6,WC11,WC21,WC24],[WC6,WC11,WC21,WC25],[WC6,WC11,WC21,WC26],[WC6,WC11,WC21,WC27],[WC6,WC11,WC21,WC28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_43 : List (List Wire) := [[WC6,WC11,WC21,WC29],[WC6,WC11,WC21,WC30],[WC6,WC11,WC23,WC29],[WC6,WC12,WC13,WC19],[WC6,WC13,WC14,WC19],[WC6,WC13,WC15,WC19],[WC6,WC13,WC16,WC19],[WC6,WC13,WC17,WC18]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_44 : List (List Wire) := [[WC6,WC13,WC17,WC19],[WC6,WC13,WC17,WC26],[WC6,WC13,WC17,WC27],[WC6,WC13,WC18,WC19],[WC6,WC13,WC19,WC20],[WC6,WC13,WC19,WC21],[WC6,WC13,WC19,WC22],[WC6,WC13,WC19,WC23]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_45 : List (List Wire) := [[WC6,WC13,WC19,WC24],[WC6,WC13,WC19,WC25],[WC6,WC13,WC19,WC26],[WC6,WC13,WC19,WC27],[WC6,WC13,WC19,WC28],[WC6,WC13,WC19,WC29],[WC6,WC13,WC19,WC30],[WC6,WC13,WC21,WC27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_46 : List (List Wire) := [[WC6,WC13,WC23,WC27],[WC6,WC15,WC19,WC21],[WC6,WC15,WC19,WC29],[WC6,WC15,WC21,WC27],[WC7,WC9,WC10,WC20],[WC7,WC9,WC12,WC18],[WC7,WC9,WC18,WC20],[WC7,WC9,WC18,WC28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_47 : List (List Wire) := [[WC7,WC9,WC20,WC26],[WC7,WC10,WC12,WC17],[WC7,WC10,WC17,WC20],[WC7,WC10,WC17,WC28],[WC7,WC10,WC20,WC25],[WC7,WC11,WC13,WC22],[WC7,WC11,WC14,WC21],[WC7,WC11,WC21,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_48 : List (List Wire) := [[WC7,WC11,WC21,WC30],[WC7,WC11,WC22,WC29],[WC7,WC12,WC17,WC18],[WC7,WC12,WC17,WC26],[WC7,WC12,WC18,WC25],[WC7,WC13,WC14,WC19],[WC7,WC13,WC19,WC22],[WC7,WC13,WC19,WC30]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_49 : List (List Wire) := [[WC7,WC13,WC22,WC27],[WC7,WC14,WC19,WC21],[WC7,WC14,WC19,WC29],[WC7,WC14,WC21,WC27],[WC9,WC10,WC12,WC23],[WC9,WC14,WC18,WC21],[WC9,WC14,WC19,WC20],[WC9,WC14,WC19,WC21]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_50 : List (List Wire) := [[WC10,WC13,WC17,WC22],[WC10,WC13,WC19,WC20],[WC10,WC13,WC19,WC22],[WC11,WC12,WC17,WC22],[WC11,WC12,WC18,WC21],[WC11,WC12,WC21,WC22],[WC11,WC13,WC14,WC23],[WC11,WC13,WC17,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_51 : List (List Wire) := [[WC11,WC13,WC19,WC22],[WC11,WC13,WC21,WC22],[WC11,WC13,WC22,WC23],[WC11,WC13,WC23,WC30],[WC11,WC14,WC18,WC21],[WC11,WC14,WC19,WC21],[WC11,WC14,WC21,WC22],[WC11,WC14,WC21,WC23]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_52 : List (List Wire) := [[WC11,WC14,WC23,WC29],[WC11,WC15,WC21,WC22],[WC13,WC14,WC19,WC20],[WC13,WC14,WC19,WC21],[WC13,WC14,WC19,WC22],[WC13,WC14,WC19,WC23],[WC13,WC14,WC23,WC27],[WC13,WC15,WC19,WC22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4_53 : List (List Wire) := [[WC14,WC15,WC19,WC21],[WC15,WC17,WC18,WC20],[WC15,WC19,WC21,WC22],[WC15,WC19,WC21,WC30],[WC15,WC19,WC22,WC29],[WC15,WC21,WC22,WC27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GC4 : List (List Wire) := GC4_0 ++ GC4_1 ++ GC4_2 ++ GC4_3 ++ GC4_4 ++ GC4_5 ++ GC4_6 ++ GC4_7 ++ GC4_8 ++ GC4_9 ++ GC4_10 ++ GC4_11 ++ GC4_12 ++ GC4_13 ++ GC4_14 ++ GC4_15 ++ GC4_16 ++ GC4_17 ++ GC4_18 ++ GC4_19 ++ GC4_20 ++ GC4_21 ++ GC4_22 ++ GC4_23 ++ GC4_24 ++ GC4_25 ++ GC4_26 ++ GC4_27 ++ GC4_28 ++ GC4_29 ++ GC4_30 ++ GC4_31 ++ GC4_32 ++ GC4_33 ++ GC4_34 ++ GC4_35 ++ GC4_36 ++ GC4_37 ++ GC4_38 ++ GC4_39 ++ GC4_40 ++ GC4_41 ++ GC4_42 ++ GC4_43 ++ GC4_44 ++ GC4_45 ++ GC4_46 ++ GC4_47 ++ GC4_48 ++ GC4_49 ++ GC4_50 ++ GC4_51 ++ GC4_52 ++ GC4_53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def blocked (A B : List (List Wire)) :=
   A.all (fun a => B.all (fun b => !(walk 6 (a++b))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockedAt {A B : List (List Wire)} (h : blocked A B = true) {a b} (aa : a∈A) (bb : b∈B) : checked 6 (a++b) = false := by
  have z := List.all_eq_true.mp (List.all_eq_true.mp h a aa) b bb
  simpa [walkEq] using z
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR0Spec : wire (0 : W) = WR0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR1Spec : wire (31 : W) = WR1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR2Spec : wire (992 : W) = WR2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR3Spec : wire (1023 : W) = WR3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR4Spec : wire (31744 : W) = WR4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR5Spec : wire (31775 : W) = WR5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR6Spec : wire (32736 : W) = WR6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR7Spec : wire (32767 : W) = WR7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR8Spec : wire (1015808 : W) = WR8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR9Spec : wire (1015839 : W) = WR9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR10Spec : wire (1016800 : W) = WR10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR11Spec : wire (1016831 : W) = WR11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR12Spec : wire (1047552 : W) = WR12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR13Spec : wire (1047583 : W) = WR13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR14Spec : wire (1048544 : W) = WR14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR15Spec : wire (1048575 : W) = WR15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR16Spec : wire (32505856 : W) = WR16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR17Spec : wire (32505887 : W) = WR17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR18Spec : wire (32506848 : W) = WR18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR19Spec : wire (32506879 : W) = WR19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR20Spec : wire (32537600 : W) = WR20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR21Spec : wire (32537631 : W) = WR21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR22Spec : wire (32538592 : W) = WR22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR23Spec : wire (32538623 : W) = WR23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR24Spec : wire (33521664 : W) = WR24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR25Spec : wire (33521695 : W) = WR25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR26Spec : wire (33522656 : W) = WR26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR27Spec : wire (33522687 : W) = WR27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR28Spec : wire (33553408 : W) = WR28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR29Spec : wire (33553439 : W) = WR29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR30Spec : wire (33554400 : W) = WR30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WR31Spec : wire (33554431 : W) = WR31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC0Spec : wire (0 : W) = WC0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC1Spec : wire (1082401 : W) = WC1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC2Spec : wire (2164802 : W) = WC2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC3Spec : wire (3247203 : W) = WC3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC4Spec : wire (4329604 : W) = WC4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC5Spec : wire (5412005 : W) = WC5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC6Spec : wire (6494406 : W) = WC6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC7Spec : wire (7576807 : W) = WC7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC8Spec : wire (8659208 : W) = WC8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC9Spec : wire (9741609 : W) = WC9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC10Spec : wire (10824010 : W) = WC10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC11Spec : wire (11906411 : W) = WC11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC12Spec : wire (12988812 : W) = WC12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC13Spec : wire (14071213 : W) = WC13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC14Spec : wire (15153614 : W) = WC14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC15Spec : wire (16236015 : W) = WC15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC16Spec : wire (17318416 : W) = WC16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC17Spec : wire (18400817 : W) = WC17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC18Spec : wire (19483218 : W) = WC18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC19Spec : wire (20565619 : W) = WC19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC20Spec : wire (21648020 : W) = WC20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC21Spec : wire (22730421 : W) = WC21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC22Spec : wire (23812822 : W) = WC22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC23Spec : wire (24895223 : W) = WC23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC24Spec : wire (25977624 : W) = WC24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC25Spec : wire (27060025 : W) = WC25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC26Spec : wire (28142426 : W) = WC26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC27Spec : wire (29224827 : W) = WC27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC28Spec : wire (30307228 : W) = WC28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC29Spec : wire (31389629 : W) = WC29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC30Spec : wire (32472030 : W) = WC30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem WC31Spec : wire (33554431 : W) = WC31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def smartR : List (W × Nat) := [(0,0),(31,3),(992,12),(1023,10),(31744,48),(31775,33),(32736,20),(32767,0),(1015808,65472),(1015839,60099),(1016800,55180),(1016831,49802),(1047552,48496),(1047583,43105),(1048544,38164),(1048575,32768),(32505856,67043328),(32505887,61538307),(32506848,56492044),(32506879,50987018),(32537600,49610800),(32537631,44105761),(32538592,39059476),(32538623,33554432),(33521664,33521600),(33521695,28011203),(33522656,22960012),(33522687,17449610),(33553408,16072048),(33553439,10561633),(33554400,5510420),(33554431,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smartREq : symPool true = smartR := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullREq : fullSide true = 67108863 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR3_0 : List (List W) := [[1015839,32506848,33553408],[1015839,32537600,33522656],[1016800,32505887,33553408],[1016800,32537600,33521695],[1047552,32505887,33522656],[1047552,32506848,33521695]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR3_0 : (SR3_0.map (List.map wire)) = GR3_0 := by simp only [SR3_0,GR3_0,List.map_cons,List.map_nil,WR9Spec,WR10Spec,WR12Spec,WR17Spec,WR18Spec,WR20Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR3 : List (List W) := SR3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR3 : (SR3.map (List.map wire)) = GR3 := by simp only [SR3,GR3,List.map_append,mapR3_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem optR3 : options true 3 = SR3.reverse := by
  unfold options
  rw [smartREq]
  unfold optsOf
  rw [fullREq]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_0 : List (List W) := [[0,1015839,32506848,33553408],[0,1015839,32537600,33522656],[0,1016800,32505887,33553408],[0,1016800,32537600,33521695],[0,1047552,32505887,33522656],[0,1047552,32506848,33521695],[31,1015808,32506848,32537600],[31,1015808,32506848,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_0 : (SR4_0.map (List.map wire)) = GR4_0 := by simp only [SR4_0,GR4_0,List.map_cons,List.map_nil,WR0Spec,WR1Spec,WR8Spec,WR9Spec,WR10Spec,WR12Spec,WR17Spec,WR18Spec,WR20Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_1 : List (List W) := [[31,1015808,32537600,33522656],[31,1015839,32506848,33553408],[31,1015839,32537600,33522656],[31,1016800,1047552,32505856],[31,1016800,32505856,33553408],[31,1016800,32505887,33553408],[31,1016800,32506848,33553408],[31,1016800,32506879,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_1 : (SR4_1.map (List.map wire)) = GR4_1 := by simp only [SR4_1,GR4_1,List.map_cons,List.map_nil,WR1Spec,WR8Spec,WR9Spec,WR10Spec,WR12Spec,WR16Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_2 : List (List W) := [[31,1016800,32537600,33521664],[31,1016800,32537600,33521695],[31,1016831,32506848,33553408],[31,1047552,32505856,33522656],[31,1047552,32505887,33522656],[31,1047552,32506848,33521664],[31,1047552,32506848,33521695],[31,1047552,32537600,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_2 : (SR4_2.map (List.map wire)) = GR4_2 := by simp only [SR4_2,GR4_2,List.map_cons,List.map_nil,WR1Spec,WR10Spec,WR11Spec,WR12Spec,WR16Spec,WR17Spec,WR18Spec,WR20Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_3 : List (List W) := [[31,1047552,32537631,33522656],[31,1047583,32537600,33522656],[992,1015808,32505887,32537600],[992,1015808,32505887,33553408],[992,1015808,32537600,33521695],[992,1015839,1047552,32505856],[992,1015839,32505856,33553408],[992,1015839,32505887,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_3 : (SR4_3.map (List.map wire)) = GR4_3 := by simp only [SR4_3,GR4_3,List.map_cons,List.map_nil,WR1Spec,WR2Spec,WR8Spec,WR9Spec,WR12Spec,WR13Spec,WR16Spec,WR17Spec,WR20Spec,WR21Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_4 : List (List W) := [[992,1015839,32506848,33553408],[992,1015839,32506879,33553408],[992,1015839,32537600,33521664],[992,1015839,32537600,33522656],[992,1016800,32505887,33553408],[992,1016800,32537600,33521695],[992,1016831,32505887,33553408],[992,1047552,32505856,33521695]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_4 : (SR4_4.map (List.map wire)) = GR4_4 := by simp only [SR4_4,GR4_4,List.map_cons,List.map_nil,WR2Spec,WR9Spec,WR10Spec,WR11Spec,WR12Spec,WR16Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_5 : List (List W) := [[992,1047552,32505887,33521664],[992,1047552,32505887,33522656],[992,1047552,32506848,33521695],[992,1047552,32537600,33521695],[992,1047552,32538592,33521695],[992,1048544,32537600,33521695],[1023,1015839,32506848,33553408],[1023,1015839,32537600,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_5 : (SR4_5.map (List.map wire)) = GR4_5 := by simp only [SR4_5,GR4_5,List.map_cons,List.map_nil,WR2Spec,WR3Spec,WR9Spec,WR12Spec,WR14Spec,WR17Spec,WR18Spec,WR20Spec,WR22Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_6 : List (List W) := [[1023,1016800,32505887,33553408],[1023,1016800,32537600,33521695],[1023,1047552,32505887,33522656],[1023,1047552,32506848,33521695],[1023,1047552,32537631,33522656],[1023,1047552,32538592,33521695],[1023,1047583,32537600,33522656],[1023,1047583,32538592,33521664]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_6 : (SR4_6.map (List.map wire)) = GR4_6 := by simp only [SR4_6,GR4_6,List.map_cons,List.map_nil,WR3Spec,WR10Spec,WR12Spec,WR13Spec,WR17Spec,WR18Spec,WR20Spec,WR21Spec,WR22Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_7 : List (List W) := [[1023,1048544,32537600,33521695],[1023,1048544,32537631,33521664],[31744,1015808,32505887,32506848],[31744,1015808,32505887,33522656],[31744,1015808,32506848,33521695],[31744,1015839,1016800,32505856],[31744,1015839,32505856,33522656],[31744,1015839,32505887,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_7 : (SR4_7.map (List.map wire)) = GR4_7 := by simp only [SR4_7,GR4_7,List.map_cons,List.map_nil,WR3Spec,WR4Spec,WR8Spec,WR9Spec,WR10Spec,WR14Spec,WR16Spec,WR17Spec,WR18Spec,WR20Spec,WR21Spec,WR24Spec,WR25Spec,WR26Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_8 : List (List W) := [[31744,1015839,32506848,33521664],[31744,1015839,32506848,33553408],[31744,1015839,32537600,33522656],[31744,1015839,32537631,33522656],[31744,1016800,32505856,33521695],[31744,1016800,32505887,33521664],[31744,1016800,32505887,33553408],[31744,1016800,32506848,33521695]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_8 : (SR4_8.map (List.map wire)) = GR4_8 := by simp only [SR4_8,GR4_8,List.map_cons,List.map_nil,WR4Spec,WR9Spec,WR10Spec,WR16Spec,WR17Spec,WR18Spec,WR20Spec,WR21Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_9 : List (List W) := [[31744,1016800,32537600,33521695],[31744,1016800,32538592,33521695],[31744,1047552,32505887,33522656],[31744,1047552,32506848,33521695],[31744,1047583,32505887,33522656],[31744,1048544,32506848,33521695],[31775,1015839,32506848,33553408],[31775,1015839,32537600,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_9 : (SR4_9.map (List.map wire)) = GR4_9 := by simp only [SR4_9,GR4_9,List.map_cons,List.map_nil,WR4Spec,WR5Spec,WR9Spec,WR10Spec,WR12Spec,WR13Spec,WR14Spec,WR17Spec,WR18Spec,WR20Spec,WR22Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_10 : List (List W) := [[31775,1016800,32505887,33553408],[31775,1016800,32506879,33553408],[31775,1016800,32537600,33521695],[31775,1016800,32538592,33521695],[31775,1016831,32506848,33553408],[31775,1016831,32538592,33521664],[31775,1047552,32505887,33522656],[31775,1047552,32506848,33521695]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_10 : (SR4_10.map (List.map wire)) = GR4_10 := by simp only [SR4_10,GR4_10,List.map_cons,List.map_nil,WR5Spec,WR10Spec,WR11Spec,WR12Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR22Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_11 : List (List W) := [[31775,1048544,32506848,33521695],[31775,1048544,32506879,33521664],[32736,1015839,32506848,33553408],[32736,1015839,32506879,33553408],[32736,1015839,32537600,33522656],[32736,1015839,32537631,33522656],[32736,1016800,32505887,33553408],[32736,1016800,32537600,33521695]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_11 : (SR4_11.map (List.map wire)) = GR4_11 := by simp only [SR4_11,GR4_11,List.map_cons,List.map_nil,WR5Spec,WR6Spec,WR9Spec,WR10Spec,WR14Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR21Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_12 : List (List W) := [[32736,1016831,32505887,33553408],[32736,1016831,32537631,33521664],[32736,1047552,32505887,33522656],[32736,1047552,32506848,33521695],[32736,1047583,32505887,33522656],[32736,1047583,32506879,33521664],[32767,1015839,32506848,33553408],[32767,1015839,32537600,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_12 : (SR4_12.map (List.map wire)) = GR4_12 := by simp only [SR4_12,GR4_12,List.map_cons,List.map_nil,WR6Spec,WR7Spec,WR9Spec,WR11Spec,WR12Spec,WR13Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR21Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_13 : List (List W) := [[32767,1016800,32505887,33553408],[32767,1016800,32537600,33521695],[32767,1047552,32505887,33522656],[32767,1047552,32506848,33521695],[1015808,1015839,32506848,32537600],[1015808,1015839,32506848,33553408],[1015808,1015839,32537600,33522656],[1015808,1016800,32505887,32537600]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_13 : (SR4_13.map (List.map wire)) = GR4_13 := by simp only [SR4_13,GR4_13,List.map_cons,List.map_nil,WR7Spec,WR8Spec,WR9Spec,WR10Spec,WR12Spec,WR17Spec,WR18Spec,WR20Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_14 : List (List W) := [[1015808,1016800,32505887,33553408],[1015808,1016800,32537600,33521695],[1015808,1047552,32505887,32506848],[1015808,1047552,32505887,33522656],[1015808,1047552,32506848,33521695],[1015808,32505887,32506848,32537600],[1015808,32505887,32506848,33553408],[1015808,32505887,32537600,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_14 : (SR4_14.map (List.map wire)) = GR4_14 := by simp only [SR4_14,GR4_14,List.map_cons,List.map_nil,WR8Spec,WR10Spec,WR12Spec,WR17Spec,WR18Spec,WR20Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_15 : List (List W) := [[1015808,32505887,33522656,33553408],[1015808,32506848,32537600,33521695],[1015808,32506848,33521695,33553408],[1015808,32506879,32537631,32538592],[1015808,32506879,32537631,33554400],[1015808,32506879,32538592,33553439],[1015808,32506879,33553439,33554400],[1015808,32537600,33521695,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_15 : (SR4_15.map (List.map wire)) = GR4_15 := by simp only [SR4_15,GR4_15,List.map_cons,List.map_nil,WR8Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR21Spec,WR22Spec,WR25Spec,WR26Spec,WR28Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_16 : List (List W) := [[1015808,32537631,32538592,33522687],[1015808,32537631,33522687,33554400],[1015808,32538592,33522687,33553439],[1015839,1016800,1047552,32505856],[1015839,1016800,32505856,32537600],[1015839,1016800,32505856,33553408],[1015839,1016800,32505887,32537600],[1015839,1016800,32505887,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_16 : (SR4_16.map (List.map wire)) = GR4_16 := by simp only [SR4_16,GR4_16,List.map_cons,List.map_nil,WR8Spec,WR9Spec,WR10Spec,WR12Spec,WR16Spec,WR17Spec,WR20Spec,WR21Spec,WR22Spec,WR27Spec,WR28Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_17 : List (List W) := [[1015839,1016800,32506848,32537600],[1015839,1016800,32506848,33553408],[1015839,1016800,32506879,32537600],[1015839,1016800,32506879,33553408],[1015839,1016800,32537600,33521664],[1015839,1016800,32537600,33521695],[1015839,1016800,32537600,33522656],[1015839,1016800,32537600,33522687]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_17 : (SR4_17.map (List.map wire)) = GR4_17 := by simp only [SR4_17,GR4_17,List.map_cons,List.map_nil,WR9Spec,WR10Spec,WR18Spec,WR19Spec,WR20Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_18 : List (List W) := [[1015839,1016831,32506848,33553408],[1015839,1016831,32537600,33522656],[1015839,1047552,32505856,32506848],[1015839,1047552,32505856,33522656],[1015839,1047552,32505887,32506848],[1015839,1047552,32505887,33522656],[1015839,1047552,32506848,32537600],[1015839,1047552,32506848,32537631]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_18 : (SR4_18.map (List.map wire)) = GR4_18 := by simp only [SR4_18,GR4_18,List.map_cons,List.map_nil,WR9Spec,WR11Spec,WR12Spec,WR16Spec,WR17Spec,WR18Spec,WR20Spec,WR21Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_19 : List (List W) := [[1015839,1047552,32506848,33521664],[1015839,1047552,32506848,33521695],[1015839,1047552,32506848,33553408],[1015839,1047552,32506848,33553439],[1015839,1047552,32537600,33522656],[1015839,1047552,32537631,33522656],[1015839,1047583,32506848,33553408],[1015839,1047583,32537600,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_19 : (SR4_19.map (List.map wire)) = GR4_19 := by simp only [SR4_19,GR4_19,List.map_cons,List.map_nil,WR9Spec,WR12Spec,WR13Spec,WR18Spec,WR20Spec,WR21Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec,WR29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_20 : List (List W) := [[1015839,1048544,32506848,32537600],[1015839,1048544,32506848,32537631],[1015839,1048544,32506848,33553408],[1015839,1048544,32506848,33553439],[1015839,1048544,32506879,32537600],[1015839,1048544,32506879,33553408],[1015839,1048544,32537600,33522656],[1015839,1048544,32537600,33522687]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_20 : (SR4_20.map (List.map wire)) = GR4_20 := by simp only [SR4_20,GR4_20,List.map_cons,List.map_nil,WR9Spec,WR14Spec,WR18Spec,WR19Spec,WR20Spec,WR21Spec,WR26Spec,WR27Spec,WR28Spec,WR29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_21 : List (List W) := [[1015839,1048544,32537631,33522656],[1015839,1048575,32506848,33553408],[1015839,1048575,32537600,33522656],[1015839,32505856,32506848,33553408],[1015839,32505856,32537600,33522656],[1015839,32505856,33522656,33553408],[1015839,32505887,32506848,33553408],[1015839,32505887,32537600,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_21 : (SR4_21.map (List.map wire)) = GR4_21 := by simp only [SR4_21,GR4_21,List.map_cons,List.map_nil,WR9Spec,WR14Spec,WR15Spec,WR16Spec,WR17Spec,WR18Spec,WR20Spec,WR21Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_22 : List (List W) := [[1015839,32505887,33522656,33553408],[1015839,32506848,32506879,33553408],[1015839,32506848,32537600,33521664],[1015839,32506848,32537600,33522656],[1015839,32506848,32537600,33553408],[1015839,32506848,32537600,33554400],[1015839,32506848,32537631,33553408],[1015839,32506848,32537631,33554400]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_22 : (SR4_22.map (List.map wire)) = GR4_22 := by simp only [SR4_22,GR4_22,List.map_cons,List.map_nil,WR9Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR21Spec,WR24Spec,WR26Spec,WR28Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_23 : List (List W) := [[1015839,32506848,32538592,33553408],[1015839,32506848,32538623,33553408],[1015839,32506848,33521664,33553408],[1015839,32506848,33521695,33553408],[1015839,32506848,33522656,33553408],[1015839,32506848,33522687,33553408],[1015839,32506848,33553408,33553439],[1015839,32506848,33553408,33554400]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_23 : (SR4_23.map (List.map wire)) = GR4_23 := by simp only [SR4_23,GR4_23,List.map_cons,List.map_nil,WR9Spec,WR18Spec,WR22Spec,WR23Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_24 : List (List W) := [[1015839,32506848,33553408,33554431],[1015839,32506848,33553439,33554400],[1015839,32506879,32537600,33522656],[1015839,32506879,32537600,33554400],[1015839,32506879,32537631,33554400],[1015839,32506879,32538592,33553408],[1015839,32506879,33522656,33553408],[1015839,32506879,33553408,33554400]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_24 : (SR4_24.map (List.map wire)) = GR4_24 := by simp only [SR4_24,GR4_24,List.map_cons,List.map_nil,WR9Spec,WR18Spec,WR19Spec,WR20Spec,WR21Spec,WR22Spec,WR26Spec,WR28Spec,WR29Spec,WR30Spec,WR31Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_25 : List (List W) := [[1015839,32506879,33553439,33554400],[1015839,32537600,32537631,33522656],[1015839,32537600,32538592,33522656],[1015839,32537600,32538623,33522656],[1015839,32537600,33521664,33522656],[1015839,32537600,33521695,33522656],[1015839,32537600,33522656,33522687],[1015839,32537600,33522656,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_25 : (SR4_25.map (List.map wire)) = GR4_25 := by simp only [SR4_25,GR4_25,List.map_cons,List.map_nil,WR9Spec,WR19Spec,WR20Spec,WR21Spec,WR22Spec,WR23Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_26 : List (List W) := [[1015839,32537600,33522656,33553439],[1015839,32537600,33522656,33554400],[1015839,32537600,33522656,33554431],[1015839,32537600,33522687,33554400],[1015839,32537631,32538592,33522656],[1015839,32537631,33522656,33553408],[1015839,32537631,33522656,33554400],[1015839,32537631,33522687,33554400]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_26 : (SR4_26.map (List.map wire)) = GR4_26 := by simp only [SR4_26,GR4_26,List.map_cons,List.map_nil,WR9Spec,WR20Spec,WR21Spec,WR22Spec,WR26Spec,WR27Spec,WR28Spec,WR29Spec,WR30Spec,WR31Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_27 : List (List W) := [[1015839,32538592,33522656,33553408],[1015839,32538592,33522656,33553439],[1015839,32538592,33522687,33553408],[1015839,32538623,33522656,33553408],[1016800,1016831,32505887,33553408],[1016800,1016831,32537600,33521695],[1016800,1047552,32505856,32505887],[1016800,1047552,32505856,33521695]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_27 : (SR4_27.map (List.map wire)) = GR4_27 := by simp only [SR4_27,GR4_27,List.map_cons,List.map_nil,WR9Spec,WR10Spec,WR11Spec,WR12Spec,WR16Spec,WR17Spec,WR20Spec,WR22Spec,WR23Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec,WR29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_28 : List (List W) := [[1016800,1047552,32505887,32506848],[1016800,1047552,32505887,32537600],[1016800,1047552,32505887,32538592],[1016800,1047552,32505887,33521664],[1016800,1047552,32505887,33522656],[1016800,1047552,32505887,33553408],[1016800,1047552,32505887,33554400],[1016800,1047552,32506848,33521695]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_28 : (SR4_28.map (List.map wire)) = GR4_28 := by simp only [SR4_28,GR4_28,List.map_cons,List.map_nil,WR10Spec,WR12Spec,WR17Spec,WR18Spec,WR20Spec,WR22Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_29 : List (List W) := [[1016800,1047552,32537600,33521695],[1016800,1047552,32538592,33521695],[1016800,1047583,32505887,32537600],[1016800,1047583,32505887,32538592],[1016800,1047583,32505887,33553408],[1016800,1047583,32505887,33554400],[1016800,1047583,32506879,32537600],[1016800,1047583,32506879,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_29 : (SR4_29.map (List.map wire)) = GR4_29 := by simp only [SR4_29,GR4_29,List.map_cons,List.map_nil,WR10Spec,WR12Spec,WR13Spec,WR17Spec,WR19Spec,WR20Spec,WR22Spec,WR25Spec,WR28Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_30 : List (List W) := [[1016800,1047583,32537600,33521695],[1016800,1047583,32537600,33522687],[1016800,1047583,32538592,33521695],[1016800,1048544,32505887,33553408],[1016800,1048544,32537600,33521695],[1016800,1048575,32505887,33553408],[1016800,1048575,32537600,33521695],[1016800,32505856,32505887,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_30 : (SR4_30.map (List.map wire)) = GR4_30 := by simp only [SR4_30,GR4_30,List.map_cons,List.map_nil,WR10Spec,WR13Spec,WR14Spec,WR15Spec,WR16Spec,WR17Spec,WR20Spec,WR22Spec,WR25Spec,WR27Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_31 : List (List W) := [[1016800,32505856,32537600,33521695],[1016800,32505856,33521695,33553408],[1016800,32505887,32506848,33553408],[1016800,32505887,32506879,33553408],[1016800,32505887,32537600,33521664],[1016800,32505887,32537600,33521695],[1016800,32505887,32537600,33553408],[1016800,32505887,32537600,33553439]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_31 : (SR4_31.map (List.map wire)) = GR4_31 := by simp only [SR4_31,GR4_31,List.map_cons,List.map_nil,WR10Spec,WR16Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR24Spec,WR25Spec,WR28Spec,WR29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_32 : List (List W) := [[1016800,32505887,32537631,33553408],[1016800,32505887,32538592,33553408],[1016800,32505887,32538592,33553439],[1016800,32505887,32538623,33553408],[1016800,32505887,33521664,33553408],[1016800,32505887,33521695,33553408],[1016800,32505887,33522656,33553408],[1016800,32505887,33522687,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_32 : (SR4_32.map (List.map wire)) = GR4_32 := by simp only [SR4_32,GR4_32,List.map_cons,List.map_nil,WR10Spec,WR17Spec,WR21Spec,WR22Spec,WR23Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec,WR29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_33 : List (List W) := [[1016800,32505887,33553408,33553439],[1016800,32505887,33553408,33554400],[1016800,32505887,33553408,33554431],[1016800,32505887,33553439,33554400],[1016800,32506848,32537600,33521695],[1016800,32506848,33521695,33553408],[1016800,32506879,32537600,33521695],[1016800,32506879,32537600,33553439]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_33 : (SR4_33.map (List.map wire)) = GR4_33 := by simp only [SR4_33,GR4_33,List.map_cons,List.map_nil,WR10Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR25Spec,WR28Spec,WR29Spec,WR30Spec,WR31Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_34 : List (List W) := [[1016800,32506879,32537631,33553408],[1016800,32506879,32538592,33553439],[1016800,32506879,33521695,33553408],[1016800,32506879,33553408,33553439],[1016800,32506879,33553439,33554400],[1016800,32537600,32537631,33521695],[1016800,32537600,32538592,33521695],[1016800,32537600,32538623,33521695]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_34 : (SR4_34.map (List.map wire)) = GR4_34 := by simp only [SR4_34,GR4_34,List.map_cons,List.map_nil,WR10Spec,WR19Spec,WR20Spec,WR21Spec,WR22Spec,WR23Spec,WR25Spec,WR28Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_35 : List (List W) := [[1016800,32537600,33521664,33521695],[1016800,32537600,33521695,33522656],[1016800,32537600,33521695,33522687],[1016800,32537600,33521695,33553408],[1016800,32537600,33521695,33553439],[1016800,32537600,33521695,33554400],[1016800,32537600,33521695,33554431],[1016800,32537600,33522687,33553439]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_35 : (SR4_35.map (List.map wire)) = GR4_35 := by simp only [SR4_35,GR4_35,List.map_cons,List.map_nil,WR10Spec,WR20Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec,WR29Spec,WR30Spec,WR31Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_36 : List (List W) := [[1016800,32537631,32538592,33521695],[1016800,32537631,33521695,33553408],[1016800,32537631,33521695,33554400],[1016800,32537631,33522687,33553408],[1016800,32538592,33521695,33553408],[1016800,32538592,33521695,33553439],[1016800,32538592,33522687,33553439],[1016800,32538623,33521695,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_36 : (SR4_36.map (List.map wire)) = GR4_36 := by simp only [SR4_36,GR4_36,List.map_cons,List.map_nil,WR10Spec,WR21Spec,WR22Spec,WR23Spec,WR25Spec,WR27Spec,WR28Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_37 : List (List W) := [[1016831,1047552,32505887,32506848],[1016831,1047552,32505887,32538592],[1016831,1047552,32505887,33522656],[1016831,1047552,32505887,33554400],[1016831,1047552,32506848,32537631],[1016831,1047552,32506848,33521695],[1016831,1047552,32506848,33553439],[1016831,1047552,32537631,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_37 : (SR4_37.map (List.map wire)) = GR4_37 := by simp only [SR4_37,GR4_37,List.map_cons,List.map_nil,WR11Spec,WR12Spec,WR17Spec,WR18Spec,WR21Spec,WR22Spec,WR25Spec,WR26Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_38 : List (List W) := [[1016831,1047552,32538592,33521695],[1016831,1047583,1048544,32505856],[1016831,1047583,32505856,33554400],[1016831,1047583,32505887,33554400],[1016831,1047583,32506848,33553408],[1016831,1047583,32537600,33522656],[1016831,1047583,32538592,33521664],[1016831,1048544,32505856,33553439]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_38 : (SR4_38.map (List.map wire)) = GR4_38 := by simp only [SR4_38,GR4_38,List.map_cons,List.map_nil,WR11Spec,WR12Spec,WR13Spec,WR14Spec,WR16Spec,WR17Spec,WR18Spec,WR20Spec,WR22Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_39 : List (List W) := [[1016831,1048544,32505887,33553408],[1016831,1048544,32506848,33553439],[1016831,1048544,32537600,33521695],[1016831,1048544,32537631,33521664],[1016831,32505856,33553439,33554400],[1016831,32505887,32506848,33553408],[1016831,32505887,32538592,33553408],[1016831,32505887,33522656,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_39 : (SR4_39.map (List.map wire)) = GR4_39 := by simp only [SR4_39,GR4_39,List.map_cons,List.map_nil,WR11Spec,WR14Spec,WR16Spec,WR17Spec,WR18Spec,WR20Spec,WR21Spec,WR22Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_40 : List (List W) := [[1016831,32505887,33553408,33554400],[1016831,32505887,33553439,33554400],[1016831,32506848,32537631,33553408],[1016831,32506848,33521695,33553408],[1016831,32506848,33553408,33553439],[1016831,32506848,33553439,33554400],[1016831,32506879,33553439,33554400],[1016831,32537600,33521695,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_40 : (SR4_40.map (List.map wire)) = GR4_40 := by simp only [SR4_40,GR4_40,List.map_cons,List.map_nil,WR11Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR21Spec,WR25Spec,WR26Spec,WR28Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_41 : List (List W) := [[1016831,32537600,33521695,33554400],[1016831,32537600,33522656,33553439],[1016831,32537631,32538592,33521664],[1016831,32537631,33521664,33554400],[1016831,32537631,33521695,33554400],[1016831,32537631,33522656,33553408],[1016831,32538592,33521664,33553439],[1016831,32538592,33521695,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_41 : (SR4_41.map (List.map wire)) = GR4_41 := by simp only [SR4_41,GR4_41,List.map_cons,List.map_nil,WR11Spec,WR20Spec,WR21Spec,WR22Spec,WR24Spec,WR25Spec,WR26Spec,WR28Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_42 : List (List W) := [[1016831,32538592,33522656,33553439],[1047552,1047583,32505887,33522656],[1047552,1047583,32506848,33521695],[1047552,1048544,32505887,33522656],[1047552,1048544,32506848,33521695],[1047552,1048575,32505887,33522656],[1047552,1048575,32506848,33521695],[1047552,32505856,32505887,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_42 : (SR4_42.map (List.map wire)) = GR4_42 := by simp only [SR4_42,GR4_42,List.map_cons,List.map_nil,WR11Spec,WR12Spec,WR13Spec,WR14Spec,WR15Spec,WR16Spec,WR17Spec,WR18Spec,WR22Spec,WR25Spec,WR26Spec,WR29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_43 : List (List W) := [[1047552,32505856,32506848,33521695],[1047552,32505856,33521695,33522656],[1047552,32505887,32506848,33521664],[1047552,32505887,32506848,33521695],[1047552,32505887,32506848,33522656],[1047552,32505887,32506848,33522687],[1047552,32505887,32506879,33522656],[1047552,32505887,32537600,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_43 : (SR4_43.map (List.map wire)) = GR4_43 := by simp only [SR4_43,GR4_43,List.map_cons,List.map_nil,WR12Spec,WR16Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_44 : List (List W) := [[1047552,32505887,32537631,33522656],[1047552,32505887,32538592,33522656],[1047552,32505887,32538592,33522687],[1047552,32505887,32538623,33522656],[1047552,32505887,33521664,33522656],[1047552,32505887,33521695,33522656],[1047552,32505887,33522656,33522687],[1047552,32505887,33522656,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_44 : (SR4_44.map (List.map wire)) = GR4_44 := by simp only [SR4_44,GR4_44,List.map_cons,List.map_nil,WR12Spec,WR17Spec,WR21Spec,WR22Spec,WR23Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_45 : List (List W) := [[1047552,32505887,33522656,33553439],[1047552,32505887,33522656,33554400],[1047552,32505887,33522656,33554431],[1047552,32505887,33522687,33554400],[1047552,32506848,32506879,33521695],[1047552,32506848,32537600,33521695],[1047552,32506848,32537631,33521695],[1047552,32506848,32537631,33522687]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_45 : (SR4_45.map (List.map wire)) = GR4_45 := by simp only [SR4_45,GR4_45,List.map_cons,List.map_nil,WR12Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR21Spec,WR25Spec,WR26Spec,WR27Spec,WR29Spec,WR30Spec,WR31Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_46 : List (List W) := [[1047552,32506848,32538592,33521695],[1047552,32506848,32538623,33521695],[1047552,32506848,33521664,33521695],[1047552,32506848,33521695,33522656],[1047552,32506848,33521695,33522687],[1047552,32506848,33521695,33553408],[1047552,32506848,33521695,33553439],[1047552,32506848,33521695,33554400]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_46 : (SR4_46.map (List.map wire)) = GR4_46 := by simp only [SR4_46,GR4_46,List.map_cons,List.map_nil,WR12Spec,WR18Spec,WR22Spec,WR23Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_47 : List (List W) := [[1047552,32506848,33521695,33554431],[1047552,32506848,33522687,33553439],[1047552,32506879,32537631,33522656],[1047552,32506879,32538592,33521695],[1047552,32506879,33521695,33522656],[1047552,32506879,33521695,33554400],[1047552,32506879,33522656,33553439],[1047552,32537600,33521695,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_47 : (SR4_47.map (List.map wire)) = GR4_47 := by simp only [SR4_47,GR4_47,List.map_cons,List.map_nil,WR12Spec,WR18Spec,WR19Spec,WR20Spec,WR21Spec,WR22Spec,WR25Spec,WR26Spec,WR27Spec,WR29Spec,WR30Spec,WR31Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_48 : List (List W) := [[1047552,32537631,32538592,33522687],[1047552,32537631,33521695,33522656],[1047552,32537631,33522656,33522687],[1047552,32537631,33522687,33554400],[1047552,32538592,33521695,33522656],[1047552,32538592,33521695,33522687],[1047552,32538592,33522687,33553439],[1047552,32538623,33521695,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_48 : (SR4_48.map (List.map wire)) = GR4_48 := by simp only [SR4_48,GR4_48,List.map_cons,List.map_nil,WR12Spec,WR21Spec,WR22Spec,WR23Spec,WR25Spec,WR26Spec,WR27Spec,WR29Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_49 : List (List W) := [[1047583,1048544,32505856,33522687],[1047583,1048544,32505887,33522656],[1047583,1048544,32506848,33521695],[1047583,1048544,32506879,33521664],[1047583,1048544,32537600,33522687],[1047583,32505856,33522687,33554400],[1047583,32505887,32537600,33522656],[1047583,32505887,32538592,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_49 : (SR4_49.map (List.map wire)) = GR4_49 := by simp only [SR4_49,GR4_49,List.map_cons,List.map_nil,WR13Spec,WR14Spec,WR16Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR22Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_50 : List (List W) := [[1047583,32505887,33522656,33553408],[1047583,32505887,33522656,33554400],[1047583,32505887,33522687,33554400],[1047583,32506848,33521695,33553408],[1047583,32506848,33521695,33554400],[1047583,32506848,33522687,33553408],[1047583,32506879,32537600,33522656],[1047583,32506879,32538592,33521664]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_50 : (SR4_50.map (List.map wire)) = GR4_50 := by simp only [SR4_50,GR4_50,List.map_cons,List.map_nil,WR13Spec,WR17Spec,WR18Spec,WR19Spec,WR20Spec,WR22Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_51 : List (List W) := [[1047583,32506879,33521664,33554400],[1047583,32506879,33521695,33554400],[1047583,32506879,33522656,33553408],[1047583,32537600,33521695,33522656],[1047583,32537600,33522656,33522687],[1047583,32537600,33522687,33554400],[1047583,32537631,33522687,33554400],[1047583,32538592,33521664,33522687]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_51 : (SR4_51.map (List.map wire)) = GR4_51 := by simp only [SR4_51,GR4_51,List.map_cons,List.map_nil,WR13Spec,WR19Spec,WR20Spec,WR21Spec,WR22Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec,WR30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_52 : List (List W) := [[1047583,32538592,33521695,33522656],[1047583,32538592,33522687,33553408],[1048544,32505856,33522687,33553439],[1048544,32505887,33522656,33553408],[1048544,32505887,33522656,33553439],[1048544,32505887,33522687,33553408],[1048544,32506848,32537600,33521695],[1048544,32506848,32537631,33521695]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_52 : (SR4_52.map (List.map wire)) = GR4_52 := by simp only [SR4_52,GR4_52,List.map_cons,List.map_nil,WR13Spec,WR14Spec,WR16Spec,WR17Spec,WR18Spec,WR20Spec,WR21Spec,WR22Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec,WR29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_53 : List (List W) := [[1048544,32506848,33521695,33553408],[1048544,32506848,33521695,33553439],[1048544,32506848,33522687,33553439],[1048544,32506879,32537600,33521695],[1048544,32506879,32537631,33521664],[1048544,32506879,33521664,33553439],[1048544,32506879,33521695,33553408],[1048544,32506879,33522656,33553439]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_53 : (SR4_53.map (List.map wire)) = GR4_53 := by simp only [SR4_53,GR4_53,List.map_cons,List.map_nil,WR14Spec,WR18Spec,WR19Spec,WR20Spec,WR21Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec,WR29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_54 : List (List W) := [[1048544,32537600,33521695,33522656],[1048544,32537600,33521695,33522687],[1048544,32537600,33522687,33553439],[1048544,32537631,33521664,33522687],[1048544,32537631,33521695,33522656],[1048544,32537631,33522687,33553408],[1048544,32538592,33522687,33553439],[1048575,32505887,33522656,33553408]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_54 : (SR4_54.map (List.map wire)) = GR4_54 := by simp only [SR4_54,GR4_54,List.map_cons,List.map_nil,WR14Spec,WR15Spec,WR17Spec,WR20Spec,WR21Spec,WR22Spec,WR24Spec,WR25Spec,WR26Spec,WR27Spec,WR28Spec,WR29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4_55 : List (List W) := [[1048575,32506848,33521695,33553408],[1048575,32537600,33521695,33522656]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4_55 : (SR4_55.map (List.map wire)) = GR4_55 := by simp only [SR4_55,GR4_55,List.map_cons,List.map_nil,WR15Spec,WR18Spec,WR20Spec,WR25Spec,WR26Spec,WR28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SR4 : List (List W) := SR4_0 ++ SR4_1 ++ SR4_2 ++ SR4_3 ++ SR4_4 ++ SR4_5 ++ SR4_6 ++ SR4_7 ++ SR4_8 ++ SR4_9 ++ SR4_10 ++ SR4_11 ++ SR4_12 ++ SR4_13 ++ SR4_14 ++ SR4_15 ++ SR4_16 ++ SR4_17 ++ SR4_18 ++ SR4_19 ++ SR4_20 ++ SR4_21 ++ SR4_22 ++ SR4_23 ++ SR4_24 ++ SR4_25 ++ SR4_26 ++ SR4_27 ++ SR4_28 ++ SR4_29 ++ SR4_30 ++ SR4_31 ++ SR4_32 ++ SR4_33 ++ SR4_34 ++ SR4_35 ++ SR4_36 ++ SR4_37 ++ SR4_38 ++ SR4_39 ++ SR4_40 ++ SR4_41 ++ SR4_42 ++ SR4_43 ++ SR4_44 ++ SR4_45 ++ SR4_46 ++ SR4_47 ++ SR4_48 ++ SR4_49 ++ SR4_50 ++ SR4_51 ++ SR4_52 ++ SR4_53 ++ SR4_54 ++ SR4_55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapR4 : (SR4.map (List.map wire)) = GR4 := by simp only [SR4,GR4,List.map_append,mapR4_0,mapR4_1,mapR4_2,mapR4_3,mapR4_4,mapR4_5,mapR4_6,mapR4_7,mapR4_8,mapR4_9,mapR4_10,mapR4_11,mapR4_12,mapR4_13,mapR4_14,mapR4_15,mapR4_16,mapR4_17,mapR4_18,mapR4_19,mapR4_20,mapR4_21,mapR4_22,mapR4_23,mapR4_24,mapR4_25,mapR4_26,mapR4_27,mapR4_28,mapR4_29,mapR4_30,mapR4_31,mapR4_32,mapR4_33,mapR4_34,mapR4_35,mapR4_36,mapR4_37,mapR4_38,mapR4_39,mapR4_40,mapR4_41,mapR4_42,mapR4_43,mapR4_44,mapR4_45,mapR4_46,mapR4_47,mapR4_48,mapR4_49,mapR4_50,mapR4_51,mapR4_52,mapR4_53,mapR4_54,mapR4_55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem optR4 : options true 4 = SR4.reverse := by
  unfold options
  rw [smartREq]
  unfold optsOf
  rw [fullREq]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def smartC : List (W × Nat) := [(1082401,69647),(2164802,139504),(3247203,209134),(4329604,282368),(5412005,351757),(6494406,421328),(7576807,490700),(8659208,32768),(9741609,36875),(10824010,41136),(11906411,45226),(12988812,51968),(14071213,55817),(15153614,59792),(16236015,63624),(17318416,524288),(18400817,589831),(19483218,655472),(20565619,720998),(21648020,788224),(22730421,853509),(23812822,918864),(24895223,984132),(25977624,0),(27060025,3),(28142426,48),(29224827,34),(30307228,768),(31389629,513),(32472030,272)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smartCEq : symPool false = smartC := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullCEq : fullSide false = 1048575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC3_0 : List (List W) := [[3247203,14071213,23812822],[3247203,15153614,22730421],[5412005,11906411,23812822],[5412005,15153614,20565619],[6494406,11906411,22730421],[6494406,14071213,20565619]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC3_0 : (SC3_0.map (List.map wire)) = GC3_0 := by simp only [SC3_0,GC3_0,List.map_cons,List.map_nil,WC3Spec,WC5Spec,WC6Spec,WC11Spec,WC13Spec,WC14Spec,WC19Spec,WC21Spec,WC22Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC3 : List (List W) := SC3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC3 : (SC3.map (List.map wire)) = GC3 := by simp only [SC3,GC3,List.map_append,mapC3_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem optC3 : options false 3 = SC3.reverse := by
  unfold options
  rw [smartCEq]
  unfold optsOf
  rw [fullCEq]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_0 : List (List W) := [[1082401,2164802,12988812,21648020],[1082401,2164802,12988812,22730421],[1082401,2164802,12988812,23812822],[1082401,2164802,12988812,24895223],[1082401,2164802,14071213,21648020],[1082401,2164802,14071213,23812822],[1082401,2164802,15153614,21648020],[1082401,2164802,15153614,22730421]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_0 : (SC4_0.map (List.map wire)) = GC4_0 := by simp only [SC4_0,GC4_0,List.map_cons,List.map_nil,WC1Spec,WC2Spec,WC12Spec,WC13Spec,WC14Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_1 : List (List W) := [[1082401,2164802,16236015,21648020],[1082401,3247203,12988812,23812822],[1082401,3247203,14071213,23812822],[1082401,3247203,15153614,21648020],[1082401,3247203,15153614,22730421],[1082401,4329604,10824010,19483218],[1082401,4329604,10824010,20565619],[1082401,4329604,10824010,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_1 : (SC4_1.map (List.map wire)) = GC4_1 := by simp only [SC4_1,GC4_1,List.map_cons,List.map_nil,WC1Spec,WC2Spec,WC3Spec,WC4Spec,WC10Spec,WC12Spec,WC13Spec,WC14Spec,WC15Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec,WC22Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_2 : List (List W) := [[1082401,4329604,10824010,24895223],[1082401,4329604,11906411,19483218],[1082401,4329604,11906411,23812822],[1082401,4329604,15153614,19483218],[1082401,4329604,15153614,20565619],[1082401,4329604,16236015,19483218],[1082401,5412005,10824010,23812822],[1082401,5412005,11906411,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_2 : (SC4_2.map (List.map wire)) = GC4_2 := by simp only [SC4_2,GC4_2,List.map_cons,List.map_nil,WC1Spec,WC4Spec,WC5Spec,WC10Spec,WC11Spec,WC14Spec,WC15Spec,WC18Spec,WC19Spec,WC22Spec,WC23Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_3 : List (List W) := [[1082401,5412005,15153614,19483218],[1082401,5412005,15153614,20565619],[1082401,6494406,10824010,21648020],[1082401,6494406,10824010,22730421],[1082401,6494406,11906411,21648020],[1082401,6494406,11906411,22730421],[1082401,6494406,12988812,19483218],[1082401,6494406,12988812,20565619]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_3 : (SC4_3.map (List.map wire)) = GC4_3 := by simp only [SC4_3,GC4_3,List.map_cons,List.map_nil,WC1Spec,WC5Spec,WC6Spec,WC10Spec,WC11Spec,WC12Spec,WC14Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_4 : List (List W) := [[1082401,6494406,14071213,19483218],[1082401,6494406,14071213,20565619],[1082401,7576807,10824010,21648020],[1082401,7576807,12988812,19483218],[1082401,10824010,12988812,23812822],[1082401,10824010,12988812,24895223],[1082401,10824010,14071213,23812822],[1082401,11906411,12988812,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_4 : (SC4_4.map (List.map wire)) = GC4_4 := by simp only [SC4_4,GC4_4,List.map_cons,List.map_nil,WC1Spec,WC6Spec,WC7Spec,WC10Spec,WC11Spec,WC12Spec,WC13Spec,WC18Spec,WC19Spec,WC20Spec,WC22Spec,WC23Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_5 : List (List W) := [[1082401,11906411,14071213,23812822],[1082401,15153614,19483218,21648020],[1082401,15153614,19483218,22730421],[1082401,15153614,20565619,21648020],[1082401,15153614,20565619,22730421],[1082401,16236015,19483218,21648020],[2164802,3247203,12988812,22730421],[2164802,3247203,14071213,21648020]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_5 : (SC4_5.map (List.map wire)) = GC4_5 := by simp only [SC4_5,GC4_5,List.map_cons,List.map_nil,WC1Spec,WC2Spec,WC3Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC15Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec,WC22Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_6 : List (List W) := [[2164802,3247203,14071213,23812822],[2164802,3247203,15153614,22730421],[2164802,4329604,9741609,18400817],[2164802,4329604,9741609,20565619],[2164802,4329604,9741609,22730421],[2164802,4329604,9741609,24895223],[2164802,4329604,11906411,18400817],[2164802,4329604,11906411,22730421]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_6 : (SC4_6.map (List.map wire)) = GC4_6 := by simp only [SC4_6,GC4_6,List.map_cons,List.map_nil,WC2Spec,WC3Spec,WC4Spec,WC9Spec,WC11Spec,WC13Spec,WC14Spec,WC17Spec,WC19Spec,WC21Spec,WC22Spec,WC23Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_7 : List (List W) := [[2164802,4329604,14071213,18400817],[2164802,4329604,14071213,20565619],[2164802,4329604,16236015,18400817],[2164802,5412005,9741609,21648020],[2164802,5412005,9741609,23812822],[2164802,5412005,11906411,21648020],[2164802,5412005,11906411,23812822],[2164802,5412005,12988812,18400817]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_7 : (SC4_7.map (List.map wire)) = GC4_7 := by simp only [SC4_7,GC4_7,List.map_cons,List.map_nil,WC2Spec,WC4Spec,WC5Spec,WC9Spec,WC11Spec,WC12Spec,WC13Spec,WC15Spec,WC17Spec,WC19Spec,WC20Spec,WC22Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_8 : List (List W) := [[2164802,5412005,12988812,20565619],[2164802,5412005,15153614,18400817],[2164802,5412005,15153614,20565619],[2164802,6494406,9741609,22730421],[2164802,6494406,11906411,22730421],[2164802,6494406,14071213,18400817],[2164802,6494406,14071213,20565619],[2164802,7576807,9741609,21648020]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_8 : (SC4_8.map (List.map wire)) = GC4_8 := by simp only [SC4_8,GC4_8,List.map_cons,List.map_nil,WC2Spec,WC5Spec,WC6Spec,WC7Spec,WC9Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC17Spec,WC19Spec,WC20Spec,WC21Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_9 : List (List W) := [[2164802,7576807,12988812,18400817],[2164802,9741609,12988812,22730421],[2164802,9741609,12988812,24895223],[2164802,9741609,15153614,22730421],[2164802,11906411,12988812,22730421],[2164802,11906411,15153614,22730421],[2164802,14071213,18400817,21648020],[2164802,14071213,18400817,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_9 : (SC4_9.map (List.map wire)) = GC4_9 := by simp only [SC4_9,GC4_9,List.map_cons,List.map_nil,WC2Spec,WC7Spec,WC9Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC17Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_10 : List (List W) := [[2164802,14071213,20565619,21648020],[2164802,14071213,20565619,23812822],[2164802,16236015,18400817,21648020],[3247203,4329604,9741609,19483218],[3247203,4329604,9741609,23812822],[3247203,4329604,10824010,18400817],[3247203,4329604,10824010,22730421],[3247203,4329604,14071213,19483218]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_10 : (SC4_10.map (List.map wire)) = GC4_10 := by simp only [SC4_10,GC4_10,List.map_cons,List.map_nil,WC2Spec,WC3Spec,WC4Spec,WC9Spec,WC10Spec,WC13Spec,WC15Spec,WC17Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec,WC22Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_11 : List (List W) := [[3247203,4329604,14071213,23812822],[3247203,4329604,15153614,18400817],[3247203,4329604,15153614,22730421],[3247203,5412005,8659208,23812822],[3247203,5412005,9741609,23812822],[3247203,5412005,10824010,21648020],[3247203,5412005,10824010,23812822],[3247203,5412005,11906411,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_11 : (SC4_11.map (List.map wire)) = GC4_11 := by simp only [SC4_11,GC4_11,List.map_cons,List.map_nil,WC3Spec,WC4Spec,WC5Spec,WC8Spec,WC9Spec,WC10Spec,WC11Spec,WC13Spec,WC14Spec,WC17Spec,WC20Spec,WC21Spec,WC22Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_12 : List (List W) := [[3247203,5412005,12988812,19483218],[3247203,5412005,12988812,23812822],[3247203,5412005,14071213,23812822],[3247203,5412005,15153614,17318416],[3247203,5412005,15153614,18400817],[3247203,5412005,15153614,19483218],[3247203,5412005,15153614,20565619],[3247203,5412005,15153614,21648020]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_12 : (SC4_12.map (List.map wire)) = GC4_12 := by simp only [SC4_12,GC4_12,List.map_cons,List.map_nil,WC3Spec,WC5Spec,WC12Spec,WC13Spec,WC14Spec,WC16Spec,WC17Spec,WC18Spec,WC19Spec,WC20Spec,WC22Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_13 : List (List W) := [[3247203,5412005,15153614,22730421],[3247203,5412005,15153614,23812822],[3247203,5412005,15153614,24895223],[3247203,5412005,16236015,23812822],[3247203,6494406,8659208,22730421],[3247203,6494406,9741609,21648020],[3247203,6494406,9741609,22730421],[3247203,6494406,10824010,22730421]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_13 : (SC4_13.map (List.map wire)) = GC4_13 := by simp only [SC4_13,GC4_13,List.map_cons,List.map_nil,WC3Spec,WC5Spec,WC6Spec,WC8Spec,WC9Spec,WC10Spec,WC14Spec,WC15Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_14 : List (List W) := [[3247203,6494406,11906411,22730421],[3247203,6494406,12988812,18400817],[3247203,6494406,12988812,22730421],[3247203,6494406,14071213,17318416],[3247203,6494406,14071213,18400817],[3247203,6494406,14071213,19483218],[3247203,6494406,14071213,20565619],[3247203,6494406,14071213,21648020]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_14 : (SC4_14.map (List.map wire)) = GC4_14 := by simp only [SC4_14,GC4_14,List.map_cons,List.map_nil,WC3Spec,WC6Spec,WC11Spec,WC12Spec,WC13Spec,WC16Spec,WC17Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_15 : List (List W) := [[3247203,6494406,14071213,22730421],[3247203,6494406,14071213,23812822],[3247203,6494406,14071213,24895223],[3247203,6494406,15153614,22730421],[3247203,6494406,16236015,22730421],[3247203,7576807,14071213,23812822],[3247203,7576807,15153614,22730421],[3247203,8659208,14071213,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_15 : (SC4_15.map (List.map wire)) = GC4_15 := by simp only [SC4_15,GC4_15,List.map_cons,List.map_nil,WC3Spec,WC6Spec,WC7Spec,WC8Spec,WC13Spec,WC14Spec,WC15Spec,WC21Spec,WC22Spec,WC23Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_16 : List (List W) := [[3247203,8659208,15153614,22730421],[3247203,9741609,12988812,23812822],[3247203,9741609,14071213,23812822],[3247203,9741609,15153614,21648020],[3247203,9741609,15153614,22730421],[3247203,10824010,12988812,22730421],[3247203,10824010,14071213,21648020],[3247203,10824010,14071213,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_16 : (SC4_16.map (List.map wire)) = GC4_16 := by simp only [SC4_16,GC4_16,List.map_cons,List.map_nil,WC3Spec,WC8Spec,WC9Spec,WC10Spec,WC12Spec,WC13Spec,WC14Spec,WC20Spec,WC21Spec,WC22Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_17 : List (List W) := [[3247203,10824010,15153614,22730421],[3247203,11906411,14071213,23812822],[3247203,11906411,15153614,22730421],[3247203,12988812,14071213,23812822],[3247203,12988812,15153614,22730421],[3247203,12988812,18400817,23812822],[3247203,12988812,19483218,22730421],[3247203,12988812,22730421,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_17 : (SC4_17.map (List.map wire)) = GC4_17 := by simp only [SC4_17,GC4_17,List.map_cons,List.map_nil,WC3Spec,WC10Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC17Spec,WC18Spec,WC21Spec,WC22Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_18 : List (List W) := [[3247203,12988812,22730421,28142426],[3247203,12988812,22730421,32472030],[3247203,12988812,23812822,27060025],[3247203,12988812,23812822,31389629],[3247203,14071213,15153614,21648020],[3247203,14071213,15153614,22730421],[3247203,14071213,15153614,23812822],[3247203,14071213,15153614,24895223]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_18 : (SC4_18.map (List.map wire)) = GC4_18 := by simp only [SC4_18,GC4_18,List.map_cons,List.map_nil,WC3Spec,WC12Spec,WC13Spec,WC14Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec,WC25Spec,WC26Spec,WC29Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_19 : List (List W) := [[3247203,14071213,16236015,23812822],[3247203,14071213,17318416,23812822],[3247203,14071213,18400817,23812822],[3247203,14071213,19483218,21648020],[3247203,14071213,19483218,23812822],[3247203,14071213,20565619,23812822],[3247203,14071213,21648020,23812822],[3247203,14071213,21648020,28142426]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_19 : (SC4_19.map (List.map wire)) = GC4_19 := by simp only [SC4_19,GC4_19,List.map_cons,List.map_nil,WC3Spec,WC13Spec,WC15Spec,WC16Spec,WC17Spec,WC18Spec,WC19Spec,WC20Spec,WC22Spec,WC26Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_20 : List (List W) := [[3247203,14071213,21648020,32472030],[3247203,14071213,22730421,23812822],[3247203,14071213,22730421,32472030],[3247203,14071213,23812822,24895223],[3247203,14071213,23812822,25977624],[3247203,14071213,23812822,27060025],[3247203,14071213,23812822,28142426],[3247203,14071213,23812822,29224827]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_20 : (SC4_20.map (List.map wire)) = GC4_20 := by simp only [SC4_20,GC4_20,List.map_cons,List.map_nil,WC3Spec,WC13Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec,WC24Spec,WC25Spec,WC26Spec,WC27Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_21 : List (List W) := [[3247203,14071213,23812822,30307228],[3247203,14071213,23812822,31389629],[3247203,14071213,23812822,32472030],[3247203,14071213,24895223,32472030],[3247203,15153614,16236015,22730421],[3247203,15153614,17318416,22730421],[3247203,15153614,18400817,21648020],[3247203,15153614,18400817,22730421]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_21 : (SC4_21.map (List.map wire)) = GC4_21 := by simp only [SC4_21,GC4_21,List.map_cons,List.map_nil,WC3Spec,WC13Spec,WC14Spec,WC15Spec,WC16Spec,WC17Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec,WC28Spec,WC29Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_22 : List (List W) := [[3247203,15153614,19483218,22730421],[3247203,15153614,20565619,22730421],[3247203,15153614,21648020,22730421],[3247203,15153614,21648020,27060025],[3247203,15153614,21648020,31389629],[3247203,15153614,22730421,23812822],[3247203,15153614,22730421,24895223],[3247203,15153614,22730421,25977624]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_22 : (SC4_22.map (List.map wire)) = GC4_22 := by simp only [SC4_22,GC4_22,List.map_cons,List.map_nil,WC3Spec,WC14Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec,WC24Spec,WC25Spec,WC29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_23 : List (List W) := [[3247203,15153614,22730421,27060025],[3247203,15153614,22730421,28142426],[3247203,15153614,22730421,29224827],[3247203,15153614,22730421,30307228],[3247203,15153614,22730421,31389629],[3247203,15153614,22730421,32472030],[3247203,15153614,23812822,31389629],[3247203,15153614,24895223,31389629]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_23 : (SC4_23.map (List.map wire)) = GC4_23 := by simp only [SC4_23,GC4_23,List.map_cons,List.map_nil,WC3Spec,WC14Spec,WC21Spec,WC22Spec,WC23Spec,WC25Spec,WC26Spec,WC27Spec,WC28Spec,WC29Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_24 : List (List W) := [[3247203,16236015,22730421,23812822],[3247203,16236015,22730421,32472030],[3247203,16236015,23812822,31389629],[4329604,5412005,10824010,20565619],[4329604,5412005,11906411,19483218],[4329604,5412005,11906411,23812822],[4329604,5412005,15153614,20565619],[4329604,6494406,9741609,20565619]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_24 : (SC4_24.map (List.map wire)) = GC4_24 := by simp only [SC4_24,GC4_24,List.map_cons,List.map_nil,WC3Spec,WC4Spec,WC5Spec,WC6Spec,WC9Spec,WC10Spec,WC11Spec,WC14Spec,WC15Spec,WC18Spec,WC19Spec,WC21Spec,WC22Spec,WC29Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_25 : List (List W) := [[4329604,6494406,11906411,18400817],[4329604,6494406,11906411,22730421],[4329604,6494406,14071213,20565619],[4329604,7576807,9741609,19483218],[4329604,7576807,10824010,18400817],[4329604,9741609,10824010,20565619],[4329604,9741609,10824010,24895223],[4329604,9741609,15153614,20565619]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_25 : (SC4_25.map (List.map wire)) = GC4_25 := by simp only [SC4_25,GC4_25,List.map_cons,List.map_nil,WC4Spec,WC6Spec,WC7Spec,WC9Spec,WC10Spec,WC11Spec,WC13Spec,WC14Spec,WC17Spec,WC18Spec,WC19Spec,WC21Spec,WC23Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_26 : List (List W) := [[4329604,10824010,14071213,20565619],[4329604,11906411,18400817,19483218],[4329604,11906411,18400817,23812822],[4329604,11906411,19483218,22730421],[4329604,11906411,22730421,23812822],[4329604,14071213,15153614,20565619],[4329604,16236015,18400817,19483218],[5412005,6494406,8659208,20565619]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_26 : (SC4_26.map (List.map wire)) = GC4_26 := by simp only [SC4_26,GC4_26,List.map_cons,List.map_nil,WC4Spec,WC5Spec,WC6Spec,WC8Spec,WC10Spec,WC11Spec,WC13Spec,WC14Spec,WC15Spec,WC17Spec,WC18Spec,WC19Spec,WC21Spec,WC22Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_27 : List (List W) := [[5412005,6494406,9741609,19483218],[5412005,6494406,9741609,20565619],[5412005,6494406,10824010,18400817],[5412005,6494406,10824010,20565619],[5412005,6494406,11906411,17318416],[5412005,6494406,11906411,18400817],[5412005,6494406,11906411,19483218],[5412005,6494406,11906411,20565619]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_27 : (SC4_27.map (List.map wire)) = GC4_27 := by simp only [SC4_27,GC4_27,List.map_cons,List.map_nil,WC5Spec,WC6Spec,WC9Spec,WC10Spec,WC11Spec,WC16Spec,WC17Spec,WC18Spec,WC19Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_28 : List (List W) := [[5412005,6494406,11906411,21648020],[5412005,6494406,11906411,22730421],[5412005,6494406,11906411,23812822],[5412005,6494406,11906411,24895223],[5412005,6494406,12988812,20565619],[5412005,6494406,14071213,20565619],[5412005,6494406,15153614,20565619],[5412005,6494406,16236015,20565619]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_28 : (SC4_28.map (List.map wire)) = GC4_28 := by simp only [SC4_28,GC4_28,List.map_cons,List.map_nil,WC5Spec,WC6Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC15Spec,WC19Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_29 : List (List W) := [[5412005,7576807,11906411,23812822],[5412005,7576807,15153614,20565619],[5412005,8659208,11906411,23812822],[5412005,8659208,15153614,20565619],[5412005,9741609,10824010,23812822],[5412005,9741609,11906411,23812822],[5412005,9741609,15153614,19483218],[5412005,9741609,15153614,20565619]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_29 : (SC4_29.map (List.map wire)) = GC4_29 := by simp only [SC4_29,GC4_29,List.map_cons,List.map_nil,WC5Spec,WC7Spec,WC8Spec,WC9Spec,WC10Spec,WC11Spec,WC14Spec,WC18Spec,WC19Spec,WC22Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_30 : List (List W) := [[5412005,10824010,11906411,23812822],[5412005,10824010,12988812,20565619],[5412005,10824010,15153614,20565619],[5412005,10824010,18400817,23812822],[5412005,10824010,20565619,21648020],[5412005,10824010,20565619,23812822],[5412005,10824010,20565619,30307228],[5412005,10824010,20565619,32472030]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_30 : (SC4_30.map (List.map wire)) = GC4_30 := by simp only [SC4_30,GC4_30,List.map_cons,List.map_nil,WC5Spec,WC10Spec,WC11Spec,WC12Spec,WC14Spec,WC17Spec,WC19Spec,WC20Spec,WC22Spec,WC28Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_31 : List (List W) := [[5412005,10824010,23812822,27060025],[5412005,10824010,23812822,29224827],[5412005,11906411,12988812,19483218],[5412005,11906411,12988812,23812822],[5412005,11906411,14071213,23812822],[5412005,11906411,15153614,19483218],[5412005,11906411,15153614,20565619],[5412005,11906411,15153614,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_31 : (SC4_31.map (List.map wire)) = GC4_31 := by simp only [SC4_31,GC4_31,List.map_cons,List.map_nil,WC5Spec,WC10Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC18Spec,WC19Spec,WC22Spec,WC25Spec,WC27Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_32 : List (List W) := [[5412005,11906411,15153614,24895223],[5412005,11906411,16236015,23812822],[5412005,11906411,17318416,23812822],[5412005,11906411,18400817,23812822],[5412005,11906411,19483218,21648020],[5412005,11906411,19483218,23812822],[5412005,11906411,19483218,30307228],[5412005,11906411,19483218,32472030]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_32 : (SC4_32.map (List.map wire)) = GC4_32 := by simp only [SC4_32,GC4_32,List.map_cons,List.map_nil,WC5Spec,WC11Spec,WC14Spec,WC15Spec,WC16Spec,WC17Spec,WC18Spec,WC20Spec,WC22Spec,WC23Spec,WC28Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_33 : List (List W) := [[5412005,11906411,20565619,23812822],[5412005,11906411,20565619,32472030],[5412005,11906411,21648020,23812822],[5412005,11906411,22730421,23812822],[5412005,11906411,23812822,24895223],[5412005,11906411,23812822,25977624],[5412005,11906411,23812822,27060025],[5412005,11906411,23812822,28142426]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_33 : (SC4_33.map (List.map wire)) = GC4_33 := by simp only [SC4_33,GC4_33,List.map_cons,List.map_nil,WC5Spec,WC11Spec,WC19Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec,WC24Spec,WC25Spec,WC26Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_34 : List (List W) := [[5412005,11906411,23812822,29224827],[5412005,11906411,23812822,30307228],[5412005,11906411,23812822,31389629],[5412005,11906411,23812822,32472030],[5412005,11906411,24895223,32472030],[5412005,12988812,15153614,20565619],[5412005,14071213,15153614,20565619],[5412005,15153614,16236015,20565619]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_34 : (SC4_34.map (List.map wire)) = GC4_34 := by simp only [SC4_34,GC4_34,List.map_cons,List.map_nil,WC5Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC15Spec,WC19Spec,WC22Spec,WC23Spec,WC27Spec,WC28Spec,WC29Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_35 : List (List W) := [[5412005,15153614,17318416,20565619],[5412005,15153614,18400817,19483218],[5412005,15153614,18400817,20565619],[5412005,15153614,19483218,20565619],[5412005,15153614,19483218,27060025],[5412005,15153614,19483218,29224827],[5412005,15153614,20565619,21648020],[5412005,15153614,20565619,22730421]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_35 : (SC4_35.map (List.map wire)) = GC4_35 := by simp only [SC4_35,GC4_35,List.map_cons,List.map_nil,WC5Spec,WC14Spec,WC16Spec,WC17Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec,WC25Spec,WC27Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_36 : List (List W) := [[5412005,15153614,20565619,23812822],[5412005,15153614,20565619,24895223],[5412005,15153614,20565619,25977624],[5412005,15153614,20565619,27060025],[5412005,15153614,20565619,28142426],[5412005,15153614,20565619,29224827],[5412005,15153614,20565619,30307228],[5412005,15153614,20565619,31389629]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_36 : (SC4_36.map (List.map wire)) = GC4_36 := by simp only [SC4_36,GC4_36,List.map_cons,List.map_nil,WC5Spec,WC14Spec,WC19Spec,WC22Spec,WC23Spec,WC24Spec,WC25Spec,WC26Spec,WC27Spec,WC28Spec,WC29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_37 : List (List W) := [[5412005,15153614,20565619,32472030],[5412005,15153614,23812822,29224827],[5412005,15153614,24895223,29224827],[5412005,16236015,20565619,23812822],[5412005,16236015,20565619,32472030],[5412005,16236015,23812822,29224827],[6494406,7576807,11906411,22730421],[6494406,7576807,14071213,20565619]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_37 : (SC4_37.map (List.map wire)) = GC4_37 := by simp only [SC4_37,GC4_37,List.map_cons,List.map_nil,WC5Spec,WC6Spec,WC7Spec,WC11Spec,WC13Spec,WC14Spec,WC15Spec,WC19Spec,WC21Spec,WC22Spec,WC23Spec,WC27Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_38 : List (List W) := [[6494406,8659208,11906411,22730421],[6494406,8659208,14071213,20565619],[6494406,9741609,10824010,22730421],[6494406,9741609,11906411,22730421],[6494406,9741609,12988812,20565619],[6494406,9741609,14071213,20565619],[6494406,9741609,19483218,22730421],[6494406,9741609,20565619,21648020]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_38 : (SC4_38.map (List.map wire)) = GC4_38 := by simp only [SC4_38,GC4_38,List.map_cons,List.map_nil,WC6Spec,WC8Spec,WC9Spec,WC10Spec,WC11Spec,WC12Spec,WC13Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_39 : List (List W) := [[6494406,9741609,20565619,22730421],[6494406,9741609,20565619,30307228],[6494406,9741609,20565619,31389629],[6494406,9741609,22730421,28142426],[6494406,9741609,22730421,29224827],[6494406,10824010,11906411,22730421],[6494406,10824010,14071213,18400817],[6494406,10824010,14071213,20565619]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_39 : (SC4_39.map (List.map wire)) = GC4_39 := by simp only [SC4_39,GC4_39,List.map_cons,List.map_nil,WC6Spec,WC9Spec,WC10Spec,WC11Spec,WC13Spec,WC17Spec,WC19Spec,WC21Spec,WC26Spec,WC27Spec,WC28Spec,WC29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_40 : List (List W) := [[6494406,11906411,12988812,18400817],[6494406,11906411,12988812,22730421],[6494406,11906411,14071213,18400817],[6494406,11906411,14071213,20565619],[6494406,11906411,14071213,22730421],[6494406,11906411,14071213,24895223],[6494406,11906411,15153614,22730421],[6494406,11906411,16236015,22730421]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_40 : (SC4_40.map (List.map wire)) = GC4_40 := by simp only [SC4_40,GC4_40,List.map_cons,List.map_nil,WC6Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC15Spec,WC17Spec,WC19Spec,WC21Spec,WC23Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_41 : List (List W) := [[6494406,11906411,17318416,22730421],[6494406,11906411,18400817,21648020],[6494406,11906411,18400817,22730421],[6494406,11906411,18400817,30307228],[6494406,11906411,18400817,31389629],[6494406,11906411,19483218,22730421],[6494406,11906411,20565619,22730421],[6494406,11906411,20565619,31389629]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_41 : (SC4_41.map (List.map wire)) = GC4_41 := by simp only [SC4_41,GC4_41,List.map_cons,List.map_nil,WC6Spec,WC11Spec,WC16Spec,WC17Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec,WC28Spec,WC29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_42 : List (List W) := [[6494406,11906411,21648020,22730421],[6494406,11906411,22730421,23812822],[6494406,11906411,22730421,24895223],[6494406,11906411,22730421,25977624],[6494406,11906411,22730421,27060025],[6494406,11906411,22730421,28142426],[6494406,11906411,22730421,29224827],[6494406,11906411,22730421,30307228]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_42 : (SC4_42.map (List.map wire)) = GC4_42 := by simp only [SC4_42,GC4_42,List.map_cons,List.map_nil,WC6Spec,WC11Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec,WC24Spec,WC25Spec,WC26Spec,WC27Spec,WC28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_43 : List (List W) := [[6494406,11906411,22730421,31389629],[6494406,11906411,22730421,32472030],[6494406,11906411,24895223,31389629],[6494406,12988812,14071213,20565619],[6494406,14071213,15153614,20565619],[6494406,14071213,16236015,20565619],[6494406,14071213,17318416,20565619],[6494406,14071213,18400817,19483218]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_43 : (SC4_43.map (List.map wire)) = GC4_43 := by simp only [SC4_43,GC4_43,List.map_cons,List.map_nil,WC6Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC15Spec,WC16Spec,WC17Spec,WC18Spec,WC19Spec,WC21Spec,WC23Spec,WC29Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_44 : List (List W) := [[6494406,14071213,18400817,20565619],[6494406,14071213,18400817,28142426],[6494406,14071213,18400817,29224827],[6494406,14071213,19483218,20565619],[6494406,14071213,20565619,21648020],[6494406,14071213,20565619,22730421],[6494406,14071213,20565619,23812822],[6494406,14071213,20565619,24895223]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_44 : (SC4_44.map (List.map wire)) = GC4_44 := by simp only [SC4_44,GC4_44,List.map_cons,List.map_nil,WC6Spec,WC13Spec,WC17Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec,WC26Spec,WC27Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_45 : List (List W) := [[6494406,14071213,20565619,25977624],[6494406,14071213,20565619,27060025],[6494406,14071213,20565619,28142426],[6494406,14071213,20565619,29224827],[6494406,14071213,20565619,30307228],[6494406,14071213,20565619,31389629],[6494406,14071213,20565619,32472030],[6494406,14071213,22730421,29224827]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_45 : (SC4_45.map (List.map wire)) = GC4_45 := by simp only [SC4_45,GC4_45,List.map_cons,List.map_nil,WC6Spec,WC13Spec,WC19Spec,WC21Spec,WC24Spec,WC25Spec,WC26Spec,WC27Spec,WC28Spec,WC29Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_46 : List (List W) := [[6494406,14071213,24895223,29224827],[6494406,16236015,20565619,22730421],[6494406,16236015,20565619,31389629],[6494406,16236015,22730421,29224827],[7576807,9741609,10824010,21648020],[7576807,9741609,12988812,19483218],[7576807,9741609,19483218,21648020],[7576807,9741609,19483218,30307228]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_46 : (SC4_46.map (List.map wire)) = GC4_46 := by simp only [SC4_46,GC4_46,List.map_cons,List.map_nil,WC6Spec,WC7Spec,WC9Spec,WC10Spec,WC12Spec,WC13Spec,WC15Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec,WC23Spec,WC27Spec,WC28Spec,WC29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_47 : List (List W) := [[7576807,9741609,21648020,28142426],[7576807,10824010,12988812,18400817],[7576807,10824010,18400817,21648020],[7576807,10824010,18400817,30307228],[7576807,10824010,21648020,27060025],[7576807,11906411,14071213,23812822],[7576807,11906411,15153614,22730421],[7576807,11906411,22730421,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_47 : (SC4_47.map (List.map wire)) = GC4_47 := by simp only [SC4_47,GC4_47,List.map_cons,List.map_nil,WC7Spec,WC9Spec,WC10Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC17Spec,WC20Spec,WC21Spec,WC22Spec,WC25Spec,WC26Spec,WC28Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_48 : List (List W) := [[7576807,11906411,22730421,32472030],[7576807,11906411,23812822,31389629],[7576807,12988812,18400817,19483218],[7576807,12988812,18400817,28142426],[7576807,12988812,19483218,27060025],[7576807,14071213,15153614,20565619],[7576807,14071213,20565619,23812822],[7576807,14071213,20565619,32472030]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_48 : (SC4_48.map (List.map wire)) = GC4_48 := by simp only [SC4_48,GC4_48,List.map_cons,List.map_nil,WC7Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC17Spec,WC18Spec,WC19Spec,WC21Spec,WC22Spec,WC25Spec,WC26Spec,WC29Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_49 : List (List W) := [[7576807,14071213,23812822,29224827],[7576807,15153614,20565619,22730421],[7576807,15153614,20565619,31389629],[7576807,15153614,22730421,29224827],[9741609,10824010,12988812,24895223],[9741609,15153614,19483218,22730421],[9741609,15153614,20565619,21648020],[9741609,15153614,20565619,22730421]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_49 : (SC4_49.map (List.map wire)) = GC4_49 := by simp only [SC4_49,GC4_49,List.map_cons,List.map_nil,WC7Spec,WC9Spec,WC10Spec,WC12Spec,WC13Spec,WC14Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec,WC27Spec,WC29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_50 : List (List W) := [[10824010,14071213,18400817,23812822],[10824010,14071213,20565619,21648020],[10824010,14071213,20565619,23812822],[11906411,12988812,18400817,23812822],[11906411,12988812,19483218,22730421],[11906411,12988812,22730421,23812822],[11906411,14071213,15153614,24895223],[11906411,14071213,18400817,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_50 : (SC4_50.map (List.map wire)) = GC4_50 := by simp only [SC4_50,GC4_50,List.map_cons,List.map_nil,WC10Spec,WC11Spec,WC12Spec,WC13Spec,WC14Spec,WC17Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_51 : List (List W) := [[11906411,14071213,20565619,23812822],[11906411,14071213,22730421,23812822],[11906411,14071213,23812822,24895223],[11906411,14071213,24895223,32472030],[11906411,15153614,19483218,22730421],[11906411,15153614,20565619,22730421],[11906411,15153614,22730421,23812822],[11906411,15153614,22730421,24895223]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_51 : (SC4_51.map (List.map wire)) = GC4_51 := by simp only [SC4_51,GC4_51,List.map_cons,List.map_nil,WC11Spec,WC13Spec,WC14Spec,WC18Spec,WC19Spec,WC21Spec,WC22Spec,WC23Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_52 : List (List W) := [[11906411,15153614,24895223,31389629],[11906411,16236015,22730421,23812822],[14071213,15153614,20565619,21648020],[14071213,15153614,20565619,22730421],[14071213,15153614,20565619,23812822],[14071213,15153614,20565619,24895223],[14071213,15153614,24895223,29224827],[14071213,16236015,20565619,23812822]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_52 : (SC4_52.map (List.map wire)) = GC4_52 := by simp only [SC4_52,GC4_52,List.map_cons,List.map_nil,WC11Spec,WC13Spec,WC14Spec,WC15Spec,WC19Spec,WC20Spec,WC21Spec,WC22Spec,WC23Spec,WC27Spec,WC29Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4_53 : List (List W) := [[15153614,16236015,20565619,22730421],[16236015,18400817,19483218,21648020],[16236015,20565619,22730421,23812822],[16236015,20565619,22730421,32472030],[16236015,20565619,23812822,31389629],[16236015,22730421,23812822,29224827]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4_53 : (SC4_53.map (List.map wire)) = GC4_53 := by simp only [SC4_53,GC4_53,List.map_cons,List.map_nil,WC14Spec,WC15Spec,WC17Spec,WC18Spec,WC19Spec,WC20Spec,WC21Spec,WC22Spec,WC27Spec,WC29Spec,WC30Spec]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SC4 : List (List W) := SC4_0 ++ SC4_1 ++ SC4_2 ++ SC4_3 ++ SC4_4 ++ SC4_5 ++ SC4_6 ++ SC4_7 ++ SC4_8 ++ SC4_9 ++ SC4_10 ++ SC4_11 ++ SC4_12 ++ SC4_13 ++ SC4_14 ++ SC4_15 ++ SC4_16 ++ SC4_17 ++ SC4_18 ++ SC4_19 ++ SC4_20 ++ SC4_21 ++ SC4_22 ++ SC4_23 ++ SC4_24 ++ SC4_25 ++ SC4_26 ++ SC4_27 ++ SC4_28 ++ SC4_29 ++ SC4_30 ++ SC4_31 ++ SC4_32 ++ SC4_33 ++ SC4_34 ++ SC4_35 ++ SC4_36 ++ SC4_37 ++ SC4_38 ++ SC4_39 ++ SC4_40 ++ SC4_41 ++ SC4_42 ++ SC4_43 ++ SC4_44 ++ SC4_45 ++ SC4_46 ++ SC4_47 ++ SC4_48 ++ SC4_49 ++ SC4_50 ++ SC4_51 ++ SC4_52 ++ SC4_53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapC4 : (SC4.map (List.map wire)) = GC4 := by simp only [SC4,GC4,List.map_append,mapC4_0,mapC4_1,mapC4_2,mapC4_3,mapC4_4,mapC4_5,mapC4_6,mapC4_7,mapC4_8,mapC4_9,mapC4_10,mapC4_11,mapC4_12,mapC4_13,mapC4_14,mapC4_15,mapC4_16,mapC4_17,mapC4_18,mapC4_19,mapC4_20,mapC4_21,mapC4_22,mapC4_23,mapC4_24,mapC4_25,mapC4_26,mapC4_27,mapC4_28,mapC4_29,mapC4_30,mapC4_31,mapC4_32,mapC4_33,mapC4_34,mapC4_35,mapC4_36,mapC4_37,mapC4_38,mapC4_39,mapC4_40,mapC4_41,mapC4_42,mapC4_43,mapC4_44,mapC4_45,mapC4_46,mapC4_47,mapC4_48,mapC4_49,mapC4_50,mapC4_51,mapC4_52,mapC4_53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem optC4 : options false 4 = SC4.reverse := by
  unfold options
  rw [smartCEq]
  unfold optsOf
  rw [fullCEq]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test33_0 : blocked GR3_0 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_0 : blocked GR3 GC4_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_1 : blocked GR3 GC4_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_2 : blocked GR3 GC4_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_3 : blocked GR3 GC4_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_4 : blocked GR3 GC4_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_5 : blocked GR3 GC4_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_6 : blocked GR3 GC4_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_7 : blocked GR3 GC4_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_8 : blocked GR3 GC4_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_9 : blocked GR3 GC4_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_10 : blocked GR3 GC4_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_11 : blocked GR3 GC4_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_12 : blocked GR3 GC4_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_13 : blocked GR3 GC4_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_14 : blocked GR3 GC4_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_15 : blocked GR3 GC4_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_16 : blocked GR3 GC4_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_17 : blocked GR3 GC4_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_18 : blocked GR3 GC4_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_19 : blocked GR3 GC4_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_20 : blocked GR3 GC4_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_21 : blocked GR3 GC4_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_22 : blocked GR3 GC4_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_23 : blocked GR3 GC4_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_24 : blocked GR3 GC4_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_25 : blocked GR3 GC4_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_26 : blocked GR3 GC4_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_27 : blocked GR3 GC4_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_28 : blocked GR3 GC4_28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_29 : blocked GR3 GC4_29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_30 : blocked GR3 GC4_30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_31 : blocked GR3 GC4_31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_32 : blocked GR3 GC4_32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_33 : blocked GR3 GC4_33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_34 : blocked GR3 GC4_34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_35 : blocked GR3 GC4_35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_36 : blocked GR3 GC4_36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_37 : blocked GR3 GC4_37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_38 : blocked GR3 GC4_38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_39 : blocked GR3 GC4_39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_40 : blocked GR3 GC4_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_41 : blocked GR3 GC4_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_42 : blocked GR3 GC4_42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_43 : blocked GR3 GC4_43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_44 : blocked GR3 GC4_44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_45 : blocked GR3 GC4_45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_46 : blocked GR3 GC4_46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_47 : blocked GR3 GC4_47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_48 : blocked GR3 GC4_48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_49 : blocked GR3 GC4_49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_50 : blocked GR3 GC4_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_51 : blocked GR3 GC4_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_52 : blocked GR3 GC4_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test34_53 : blocked GR3 GC4_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_0 : blocked GR4_0 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_1 : blocked GR4_1 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_2 : blocked GR4_2 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_3 : blocked GR4_3 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_4 : blocked GR4_4 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_5 : blocked GR4_5 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_6 : blocked GR4_6 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_7 : blocked GR4_7 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_8 : blocked GR4_8 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_9 : blocked GR4_9 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_10 : blocked GR4_10 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_11 : blocked GR4_11 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_12 : blocked GR4_12 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_13 : blocked GR4_13 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_14 : blocked GR4_14 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_15 : blocked GR4_15 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_16 : blocked GR4_16 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_17 : blocked GR4_17 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_18 : blocked GR4_18 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_19 : blocked GR4_19 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_20 : blocked GR4_20 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_21 : blocked GR4_21 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_22 : blocked GR4_22 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_23 : blocked GR4_23 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_24 : blocked GR4_24 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_25 : blocked GR4_25 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_26 : blocked GR4_26 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_27 : blocked GR4_27 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_28 : blocked GR4_28 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_29 : blocked GR4_29 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_30 : blocked GR4_30 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_31 : blocked GR4_31 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_32 : blocked GR4_32 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_33 : blocked GR4_33 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_34 : blocked GR4_34 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_35 : blocked GR4_35 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_36 : blocked GR4_36 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_37 : blocked GR4_37 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_38 : blocked GR4_38 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_39 : blocked GR4_39 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_40 : blocked GR4_40 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_41 : blocked GR4_41 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_42 : blocked GR4_42 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_43 : blocked GR4_43 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_44 : blocked GR4_44 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_45 : blocked GR4_45 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_46 : blocked GR4_46 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_47 : blocked GR4_47 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_48 : blocked GR4_48 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_49 : blocked GR4_49 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_50 : blocked GR4_50 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_51 : blocked GR4_51 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_52 : blocked GR4_52 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_53 : blocked GR4_53 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_54 : blocked GR4_54 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem test43_55 : blocked GR4_55 GC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem judge33 {a b : List W} (ha : a ∈ options true 3) (hb : b ∈ options false 3) : checked 6 ((a++b).map wire) = false := by
  rw [optR3,List.mem_reverse] at ha
  have ha1 : a.map wire ∈ GR3 := (mapR3 ▸ List.mem_map_of_mem (f := List.map wire) ha)
  rw [optC3,List.mem_reverse] at hb
  have hb1 : b.map wire ∈ GC3 := (mapC3 ▸ List.mem_map_of_mem (f := List.map wire) hb)
  rw [List.map_append]
  exact blockedAt test33_0 ha1 hb1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem judge34 {a b : List W} (ha : a ∈ options true 3) (hb : b ∈ options false 4) : checked 6 ((a++b).map wire) = false := by
  rw [optR3,List.mem_reverse] at ha
  have ha1 : a.map wire ∈ GR3 := (mapR3 ▸ List.mem_map_of_mem (f := List.map wire) ha)
  rw [optC4,List.mem_reverse] at hb
  have hb1 : b.map wire ∈ GC4 := (mapC4 ▸ List.mem_map_of_mem (f := List.map wire) hb)
  rw [List.map_append]
  simp only [GC4,List.mem_append] at hb1
  rcases hb1 with (((((((((((((((((((((((((((((((((((((((((((((((((((((hb1 | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1) | hb1)
  · exact blockedAt test34_0 ha1 hb1
  · exact blockedAt test34_1 ha1 hb1
  · exact blockedAt test34_2 ha1 hb1
  · exact blockedAt test34_3 ha1 hb1
  · exact blockedAt test34_4 ha1 hb1
  · exact blockedAt test34_5 ha1 hb1
  · exact blockedAt test34_6 ha1 hb1
  · exact blockedAt test34_7 ha1 hb1
  · exact blockedAt test34_8 ha1 hb1
  · exact blockedAt test34_9 ha1 hb1
  · exact blockedAt test34_10 ha1 hb1
  · exact blockedAt test34_11 ha1 hb1
  · exact blockedAt test34_12 ha1 hb1
  · exact blockedAt test34_13 ha1 hb1
  · exact blockedAt test34_14 ha1 hb1
  · exact blockedAt test34_15 ha1 hb1
  · exact blockedAt test34_16 ha1 hb1
  · exact blockedAt test34_17 ha1 hb1
  · exact blockedAt test34_18 ha1 hb1
  · exact blockedAt test34_19 ha1 hb1
  · exact blockedAt test34_20 ha1 hb1
  · exact blockedAt test34_21 ha1 hb1
  · exact blockedAt test34_22 ha1 hb1
  · exact blockedAt test34_23 ha1 hb1
  · exact blockedAt test34_24 ha1 hb1
  · exact blockedAt test34_25 ha1 hb1
  · exact blockedAt test34_26 ha1 hb1
  · exact blockedAt test34_27 ha1 hb1
  · exact blockedAt test34_28 ha1 hb1
  · exact blockedAt test34_29 ha1 hb1
  · exact blockedAt test34_30 ha1 hb1
  · exact blockedAt test34_31 ha1 hb1
  · exact blockedAt test34_32 ha1 hb1
  · exact blockedAt test34_33 ha1 hb1
  · exact blockedAt test34_34 ha1 hb1
  · exact blockedAt test34_35 ha1 hb1
  · exact blockedAt test34_36 ha1 hb1
  · exact blockedAt test34_37 ha1 hb1
  · exact blockedAt test34_38 ha1 hb1
  · exact blockedAt test34_39 ha1 hb1
  · exact blockedAt test34_40 ha1 hb1
  · exact blockedAt test34_41 ha1 hb1
  · exact blockedAt test34_42 ha1 hb1
  · exact blockedAt test34_43 ha1 hb1
  · exact blockedAt test34_44 ha1 hb1
  · exact blockedAt test34_45 ha1 hb1
  · exact blockedAt test34_46 ha1 hb1
  · exact blockedAt test34_47 ha1 hb1
  · exact blockedAt test34_48 ha1 hb1
  · exact blockedAt test34_49 ha1 hb1
  · exact blockedAt test34_50 ha1 hb1
  · exact blockedAt test34_51 ha1 hb1
  · exact blockedAt test34_52 ha1 hb1
  · exact blockedAt test34_53 ha1 hb1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem judge43 {a b : List W} (ha : a ∈ options true 4) (hb : b ∈ options false 3) : checked 6 ((a++b).map wire) = false := by
  rw [optR4,List.mem_reverse] at ha
  have ha1 : a.map wire ∈ GR4 := (mapR4 ▸ List.mem_map_of_mem (f := List.map wire) ha)
  rw [optC3,List.mem_reverse] at hb
  have hb1 : b.map wire ∈ GC3 := (mapC3 ▸ List.mem_map_of_mem (f := List.map wire) hb)
  rw [List.map_append]
  simp only [GR4,List.mem_append] at ha1
  rcases ha1 with (((((((((((((((((((((((((((((((((((((((((((((((((((((((ha1 | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1) | ha1)
  · exact blockedAt test43_0 ha1 hb1
  · exact blockedAt test43_1 ha1 hb1
  · exact blockedAt test43_2 ha1 hb1
  · exact blockedAt test43_3 ha1 hb1
  · exact blockedAt test43_4 ha1 hb1
  · exact blockedAt test43_5 ha1 hb1
  · exact blockedAt test43_6 ha1 hb1
  · exact blockedAt test43_7 ha1 hb1
  · exact blockedAt test43_8 ha1 hb1
  · exact blockedAt test43_9 ha1 hb1
  · exact blockedAt test43_10 ha1 hb1
  · exact blockedAt test43_11 ha1 hb1
  · exact blockedAt test43_12 ha1 hb1
  · exact blockedAt test43_13 ha1 hb1
  · exact blockedAt test43_14 ha1 hb1
  · exact blockedAt test43_15 ha1 hb1
  · exact blockedAt test43_16 ha1 hb1
  · exact blockedAt test43_17 ha1 hb1
  · exact blockedAt test43_18 ha1 hb1
  · exact blockedAt test43_19 ha1 hb1
  · exact blockedAt test43_20 ha1 hb1
  · exact blockedAt test43_21 ha1 hb1
  · exact blockedAt test43_22 ha1 hb1
  · exact blockedAt test43_23 ha1 hb1
  · exact blockedAt test43_24 ha1 hb1
  · exact blockedAt test43_25 ha1 hb1
  · exact blockedAt test43_26 ha1 hb1
  · exact blockedAt test43_27 ha1 hb1
  · exact blockedAt test43_28 ha1 hb1
  · exact blockedAt test43_29 ha1 hb1
  · exact blockedAt test43_30 ha1 hb1
  · exact blockedAt test43_31 ha1 hb1
  · exact blockedAt test43_32 ha1 hb1
  · exact blockedAt test43_33 ha1 hb1
  · exact blockedAt test43_34 ha1 hb1
  · exact blockedAt test43_35 ha1 hb1
  · exact blockedAt test43_36 ha1 hb1
  · exact blockedAt test43_37 ha1 hb1
  · exact blockedAt test43_38 ha1 hb1
  · exact blockedAt test43_39 ha1 hb1
  · exact blockedAt test43_40 ha1 hb1
  · exact blockedAt test43_41 ha1 hb1
  · exact blockedAt test43_42 ha1 hb1
  · exact blockedAt test43_43 ha1 hb1
  · exact blockedAt test43_44 ha1 hb1
  · exact blockedAt test43_45 ha1 hb1
  · exact blockedAt test43_46 ha1 hb1
  · exact blockedAt test43_47 ha1 hb1
  · exact blockedAt test43_48 ha1 hb1
  · exact blockedAt test43_49 ha1 hb1
  · exact blockedAt test43_50 ha1 hb1
  · exact blockedAt test43_51 ha1 hb1
  · exact blockedAt test43_52 ha1 hb1
  · exact blockedAt test43_53 ha1 hb1
  · exact blockedAt test43_54 ha1 hb1
  · exact blockedAt test43_55 ha1 hb1
end PEqualNP.Outside.L_meta_61241_aux

open PEqualNP.Outside.L_meta_61241_aux in
theorem PEqualNP.Outside.L_meta_61241 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 24612929 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  apply noSmall
  intro i j ij a ha b hb
  rcases ij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact judge33 ha hb
  · exact judge34 ha hb
  · exact judge43 ha hb
