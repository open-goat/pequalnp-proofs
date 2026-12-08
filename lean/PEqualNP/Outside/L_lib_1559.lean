import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1559_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
noncomputable section

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma foldl_stepWire_length (w : List Bool) (gs : List Gate) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g t ih =>
    simp only [List.foldl_cons, ih, stepWire, List.length_append, List.length_cons, List.length_nil]
    omega

lemma getD_append_left {α : Type*} (l1 l2 : List α) (d : α) {i : Nat} (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

lemma foldl_stepWire_prefix (w : List Bool) (gs : List Gate) {i : Nat} (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g t ih =>
    simp only [List.foldl_cons]
    have hi' : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hi']
    exact getD_append_left w _ false hi

lemma foldl_stepWire_append (w : List Bool) (gs1 gs2 : List Gate) :
    (gs1 ++ gs2).foldl stepWire w = gs2.foldl stepWire (gs1.foldl stepWire w) :=
  List.foldl_append

lemma getD_singleton_last {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD]

def remapWire (n_old base : Nat) (inpMap : Nat → Nat) (w : Nat) : Nat :=
  if w < n_old then inpMap w else base + (w - n_old)

def remapGates (n_old base : Nat) (inpMap : Nat → Nat) (gs : List Gate) : List Gate :=
  gs.map (fun g => ⟨g.op, g.inputs.map (remapWire n_old base inpMap)⟩)

lemma remapGates_eval {n_old base : Nat} (inpMap : Nat → Nat) (gs : List Gate)
    (w_old w_new : List Bool)
    (ho : w_old.length = n_old) (hn : w_new.length = base)
    (hmap : ∀ i < n_old, inpMap i < base)
    (hagree : ∀ i < n_old, w_new.getD (inpMap i) false = w_old.getD i false) :
    ∀ u < n_old + gs.length,
      ((remapGates n_old base inpMap gs).foldl stepWire w_new).getD (remapWire n_old base inpMap u) false =
      (gs.foldl stepWire w_old).getD u false := by
  have hgen : ∀ (gs1 gs2 : List Gate),
      gs1 ++ gs2 = gs →
      ∀ u < n_old + gs1.length,
        ((remapGates n_old base inpMap gs1).foldl stepWire w_new).getD (remapWire n_old base inpMap u) false =
        (gs1.foldl stepWire w_old).getD u false := by
    intro gs1
    induction gs1 using List.reverseRecOn with
    | nil =>
      intro _ _ u hu
      simp only [remapGates, List.map_nil, List.foldl_nil, List.length_nil, Nat.add_zero] at hu ⊢
      unfold remapWire
      rw [ite_eq_left hu]
      exact hagree u hu
    | append_singleton gs1 g ih =>
      intro gs2 hcat u hu
      have hih := ih (g :: gs2) (by simpa [List.append_assoc] using hcat)
      simp only [remapGates, List.map_append, List.map_singleton, foldl_stepWire_append,
        List.foldl_cons, List.foldl_nil]
      let wn1 := (remapGates n_old base inpMap gs1).foldl stepWire w_new
      let wo1 := gs1.foldl stepWire w_old
      have hwn1 : wn1.length = base + gs1.length := by
        simp [wn1, foldl_stepWire_length, hn, remapGates]
      have hwo1 : wo1.length = n_old + gs1.length := by
        simp [wo1, foldl_stepWire_length, ho]
      simp only [List.length_append, List.length_singleton] at hu
      by_cases hlt : u < n_old + gs1.length
      · have hrm : remapWire n_old base inpMap u < wn1.length := by
          rw [hwn1]; unfold remapWire
          split_ifs with hu0
          · exact Nat.lt_of_lt_of_le (hmap u hu0) (Nat.le_add_right _ _)
          · omega
        change (stepWire wn1 _).getD (remapWire n_old base inpMap u) false = (stepWire wo1 g).getD u false
        dsimp only [stepWire]
        rw [getD_append_left wn1 _ false hrm, getD_append_left wo1 _ false (by omega)]
        exact hih u hlt
      · have hueq : u = n_old + gs1.length := by omega
        subst hueq
        have hrm : remapWire n_old base inpMap (n_old + gs1.length) = wn1.length := by
          rw [hwn1]; unfold remapWire
          rw [ite_eq_right (by omega)]
          omega
        change (stepWire wn1 _).getD (remapWire n_old base inpMap (n_old + gs1.length)) false =
          (stepWire wo1 g).getD (n_old + gs1.length) false
        rw [hrm]
        dsimp only [stepWire]
        rw [getD_singleton_last wn1, ← hwo1, getD_singleton_last wo1]
        congr 1
        rw [List.map_map]
        apply List.map_congr_left
        intro v hv
        simp only [Function.comp_apply]
        by_cases hvb : v < n_old + gs1.length
        · exact hih v hvb
        · have hv_oob1 : wn1.length ≤ remapWire n_old base inpMap v := by
            rw [hwn1]; unfold remapWire; rw [ite_eq_right (by omega)]; omega
          have hv_oob2 : wo1.length ≤ v := by omega
          simp [List.getD, List.getElem?_eq_none hv_oob1, List.getElem?_eq_none hv_oob2]
  exact hgen gs [] (List.append_nil gs)

def Pins (a : Nat) := 2*a+2
def mask {a} (I O : Finset (Fin a)) :=
  List.ofFn (fun i : Fin a => decide (i ∈ I)) ++ List.ofFn (fun i : Fin a => decide (i ∈ O)) ++ [false,true]
def Fits {a} (I O X : Finset (Fin a)) := X ⊆ I ∧ Finset.univ \ X ⊆ O
def Can {a} (R : Finset (Finset (Fin a))) (t g : Nat) :=
  ∃ (C : Circuit) (tap : Fin a → Bool → Nat), FanInTwo C ∧ ReadsBack (Pins a) C ∧
    PEqualNP.NotBracket.notCount C ≤ t ∧ C.size ≤ g ∧ C.output < Pins a+C.size ∧
    (∀ i b, tap i b < Pins a+C.size) ∧ ∀ I O : Finset (Fin a),
      let ws := C.wires (mask I O)
      (ws.getD C.output false = true ↔ ∃ X ∈ R, Fits I O X) ∧
      ∀ i b, (ws.getD (tap i b) false = true ↔ ∃ X ∈ R, Fits I O X ∧ decide (i ∈ X) = b)
def pack {k h} (tag : Fin k → Option (Fin h)) (X : Finset (Fin k)) : Finset (Fin h) :=
  Finset.univ.filter (fun j => (X.filter (fun i => tag i = some j)).card % 2 = 1)
def expanded {k h} (tag : Fin k → Option (Fin h)) (R : Finset (Finset (Fin h))) :=
  Finset.univ.filter (fun X => pack tag X ∈ R)

lemma len_mask {a} (I O : Finset (Fin a)) : (mask I O).length = Pins a := by
  simp [mask,Pins]; omega

def renamed (n m : Nat) (f : Nat → Nat) (C : Circuit) : Circuit :=
  ⟨remapGates n m f C.gates, remapWire n m f C.output⟩

lemma renamed_props {n m : Nat} {f : Nat → Nat} {C : Circuit} (hf : ∀ i < n, f i < m)
    (hfan : FanInTwo C) (hback : ReadsBack n C) :
    FanInTwo (renamed n m f C) ∧ ReadsBack m (renamed n m f C) ∧
    PEqualNP.NotBracket.notCount (renamed n m f C) = PEqualNP.NotBracket.notCount C ∧
    (renamed n m f C).size = C.size ∧
    (∀ u < n+C.size, remapWire n m f u < m+(renamed n m f C).size) := by
  have sizeEq : (renamed n m f C).size = C.size := by simp [renamed, Circuit.size, remapGates]
  refine ⟨?_, ?_, ?_, sizeEq, ?_⟩
  · intro g hg
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    simpa using hfan z hz
  · intro j hj i hi
    have hj0 : j < C.gates.length := by simpa [renamed, remapGates] using hj
    simp only [gateAt, renamed, remapGates, List.getD, List.getElem?_map,
      List.getElem?_eq_getElem hj0, Option.map_some, Option.getD_some, List.mem_map] at hi
    obtain ⟨v,hv,rfl⟩ := hi
    have hv' := hback j hj0 v (by simpa [gateAt,List.getD,List.getElem?_eq_getElem hj0] using hv)
    unfold remapWire
    split_ifs with hu
    · exact Nat.lt_of_lt_of_le (hf v hu) (Nat.le_add_right _ _)
    · omega
  · simp [PEqualNP.NotBracket.notCount,renamed,remapGates,List.filter_map,Function.comp_def]
  · intro u hu
    rw [sizeEq]; unfold remapWire
    split_ifs with hi
    · exact Nat.lt_of_lt_of_le (hf u hi) (Nat.le_add_right _ _)
    · omega

lemma transfer {a d : Nat} {R : Finset (Finset (Fin a))} {S : Finset (Finset (Fin d))}
    (src : List Nat) (sizeSrc : src.length = Pins a) (valid : ∀ j ∈ src, j < Pins d)
    (I' O' : Finset (Fin d) → Finset (Fin a)) (j' : Fin d → Fin a)
    (agree : ∀ I O, src.map (fun j => (mask I O).getD j false) = mask (I' I) (O' O))
    (out : ∀ I O, (∃ X ∈ R, Fits (I' I) (O' O) X) ↔ ∃ X ∈ S, Fits I O X)
    (tapEq : ∀ I O j b, (∃ X ∈ R, Fits (I' I) (O' O) X ∧ decide (j' j ∈ X) = b) ↔
      ∃ X ∈ S, Fits I O X ∧ decide (j ∈ X) = b)
    {t g : Nat} (hc : Can R t g) : Can S t g := by
  obtain ⟨C, tap, hfan,hback,hn,hg,ho,ht,he⟩ := hc
  let f := fun i => src.getD i 0
  let rw' := remapWire (Pins a) (Pins d) f
  have hf : ∀ i < Pins a, f i < Pins d := by
    intro i hi
    have hi' : i < src.length := by omega
    apply valid
    simp [f, List.getD,List.getElem?_eq_getElem hi']
  obtain ⟨h1,h2,h3,h4,h5⟩ := renamed_props hf hfan hback
  refine ⟨_,fun j b => rw' (tap (j' j) b),h1,h2,h3 ▸ hn,h4 ▸ hg,h5 _ ho,fun j b => h5 _ (ht _ _),?_⟩
  intro I O
  have agree' : ∀ i < Pins a, (mask I O).getD (f i) false = (mask (I' I) (O' O)).getD i false := by
    intro i hi
    have h := congrArg (fun l : List Bool => l.getD i false) (agree I O)
    have hi' : i < src.length := by omega
    simpa [f,List.getD,List.getElem?_map,List.getElem?_eq_getElem hi'] using h
  have vals := remapGates_eval f C.gates (mask (I' I) (O' O)) (mask I O)
    (len_mask _ _) (len_mask _ _) hf agree'
  exact ⟨(congrArg (· = true) (vals _ ho) |> Iff.of_eq).trans ((he _ _).1.trans (out I O)),
    fun j b => (congrArg (· = true) (vals _ (ht _ b)) |> Iff.of_eq).trans
      (((he _ _).2 (j' j) b).trans (tapEq I O j b))⟩

def pin {a : Nat} (i : Option (Fin a)) (b : Bool) : Nat :=
  match i, b with
  | some j, true => j.val
  | some j, false => a+j.val
  | none, true => 2*a
  | none, false => 2*a+1

lemma pin_lt {a} (i : Option (Fin a)) (b : Bool) : pin i b < Pins a := by
  cases i <;> cases b <;> simp [pin,Pins] <;> omega

lemma pin_value {a} (I O : Finset (Fin a)) (i : Option (Fin a)) (b : Bool) :
    (mask I O).getD (pin i b) false = match i,b with
      | some j,true => decide (j ∈ I)
      | some j,false => decide (j ∈ O)
      | none,true => false
      | none,false => true := by
  let A := List.ofFn (fun i : Fin a => decide (i ∈ I))
  let B := List.ofFn (fun i : Fin a => decide (i ∈ O))
  have hab : (A++B).length = 2*a := by simp [A,B]; omega
  change ((A++B)++[false,true]).getD _ false = _
  cases i with
  | none =>
    cases b <;> simp only [pin,List.getD,List.getElem?_append_right (by omega : (A++B).length ≤ 2*a+1),
      List.getElem?_append_right (by omega : (A++B).length ≤ 2*a),hab,Nat.add_sub_cancel_left,Nat.sub_self] <;> simp
  | some j =>
    have hj := j.isLt
    cases b <;> rw [List.getD_append _ _ _ _ (by rw [hab]; simp [pin]; omega)]
    · simp [A,B,pin,List.getD,hj]
    · rw [List.getD_append _ _ _ _ (by simp [A,pin])]
      simp [A,pin,List.getD,hj]

def srcPins {k h : Nat} (p : Fin k → Option (Fin h)) :=
  List.ofFn (fun i => pin (p i) true) ++ List.ofFn (fun i => pin (p i) false) ++
    [pin (a:=h) none true,pin (a:=h) none false]

lemma src_len {k h} (p : Fin k → Option (Fin h)) : (srcPins p).length = Pins k := by
  simp [srcPins,Pins]; omega

lemma src_valid {k h} (p : Fin k → Option (Fin h)) : ∀ j ∈ srcPins p, j < Pins h := by
  intro j hj
  simp only [srcPins,List.mem_append,List.mem_ofFn,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with ((⟨i,rfl⟩ | ⟨i,rfl⟩) | (rfl | rfl)) <;> exact pin_lt _ _

def up {k h} (p : Fin k → Option (Fin h)) (U : Finset (Fin h)) (c : Bool) : Finset (Fin k) :=
  by classical exact Finset.univ.filter (fun i => match p i with | some j => j ∈ U | none => c = true)

lemma mem_up {k h} (p : Fin k → Option (Fin h)) (U : Finset (Fin h)) (c : Bool) (i : Fin k) :
    i ∈ up p U c ↔ match p i with | some j => j ∈ U | none => c = true := by simp [up]

lemma src_agree {k h} (p : Fin k → Option (Fin h)) (I O : Finset (Fin h)) :
    (srcPins p).map (fun j => (mask I O).getD j false) = mask (up p I false) (up p O true) := by
  simp only [srcPins,mask,List.map_append,List.map_cons,List.map_nil,List.map_ofFn]
  change (_ ++ _) ++ [(mask I O).getD _ _, (mask I O).getD _ _] = _
  simp only [pin_value]
  congr 2 <;> apply congrArg List.ofFn <;> funext i <;>
    change (mask I O).getD _ _ = _ <;> rw [pin_value] <;>
    cases hpi : p i <;> simp [up,hpi]

lemma restrict {k h : Nat} (tag : Fin k → Option (Fin h)) (R : Finset (Finset (Fin h)))
    (onto : ∀ j, ∃ i, tag i = some j) {t g} : Can (expanded tag R) t g → Can R t g := by
  classical
  choose e he using onto
  let p (i : Fin k) := (tag i).bind fun j => if e j = i then some j else none
  have pe (j) : p (e j) = some j := by simp [p,he]
  have ep {i j} (hi : p i = some j) : e j = i := by
    cases hh : tag i with
    | none => simp [p,hh] at hi
    | some z =>
      by_cases hz : e z = i
      · have hzj : z = j := by simpa [p,hh,hz] using hi
        simpa [← hzj] using hz
      · simp [p,hh,hz] at hi
  let lift := fun X => up p X false
  have fiber (X : Finset (Fin h)) (j : Fin h) :
      ((lift X).filter (fun i => tag i = some j)) = (if j ∈ X then {e j} else ∅) := by
    ext i
    by_cases hX : j ∈ X
    · simp only [ite_eq_left hX,Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hi,hti⟩
        rw [show lift X = up p X false from rfl,mem_up] at hi
        cases hpi : p i with
        | none => simp [hpi] at hi
        | some z =>
          have hz := ep hpi
          have hj : z = j := Option.some.inj ((he z).symm.trans (hz ▸ hti))
          simpa [hj] using hz.symm
      · rintro rfl
        exact ⟨(mem_up ..).2 (by simp [pe,hX]), he j⟩
    · simp only [ite_eq_right hX,Finset.notMem_empty,iff_false,Finset.mem_filter]
      rintro ⟨hi,hti⟩
      rw [show lift X = up p X false from rfl,mem_up] at hi
      cases hpi : p i with
      | none => simp [hpi] at hi
      | some z =>
        have hz := ep hpi
        have hj : z = j := Option.some.inj ((he z).symm.trans (hz ▸ hti))
        simp [hpi,hj,hX] at hi
  have pack_lift (X : Finset (Fin h)) : pack tag (lift X) = X := by
    ext j
    by_cases hj : j ∈ X <;> simp [pack,fiber,hj]
  have fit_lift (I O X : Finset (Fin h)) :
      Fits (up p I false) (up p O true) (lift X) ↔ Fits I O X := by
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨fun j hj => ?_,fun j hj => ?_⟩
      · have h := h1 (x:=e j) ((mem_up ..).2 (by simp [pe,hj]))
        simpa [up,pe] using h
      · have h := h2 (x:=e j) (by simpa [lift,up,pe] using hj)
        simpa [up,pe] using h
    · rintro ⟨h1,h2⟩
      constructor
      · intro i hi
        rw [show lift X = up p X false from rfl,mem_up] at hi
        rw [mem_up]; cases hh : p i <;> simp_all
        exact h1 hi
      · intro i hi
        rw [mem_up]; cases hh : p i with
        | none => trivial
        | some j =>
          apply h2
          simpa [lift,up,hh] using hi
  have get_lift (I O Z) (hf : Fits (up p I false) (up p O true) Z) :
      ∃ X, Z = lift X := by
    refine ⟨Finset.univ.filter (fun j => e j ∈ Z), ?_⟩
    ext i
    cases hh : p i with
    | none =>
      have hn : i ∉ Z := by
        intro hi
        have h := hf.1 hi
        simp [up,hh] at h
      simp [lift,up,hh,hn]
    | some j => simp [lift,up,hh,ep hh]
  apply transfer (srcPins p) (src_len p) (src_valid p) (fun I => up p I false)
    (fun O => up p O true) e (src_agree p)
  · intro I O
    constructor
    · rintro ⟨Z,hZ,hf⟩
      obtain ⟨X,rfl⟩ := get_lift I O Z hf
      exact ⟨X,by simpa [expanded,pack_lift] using hZ, (fit_lift ..).1 hf⟩
    · rintro ⟨X,hX,hf⟩
      exact ⟨lift X,by simpa [expanded,pack_lift] using hX,(fit_lift ..).2 hf⟩
  · intro I O j b
    constructor
    · rintro ⟨Z,hZ,hf,hj⟩
      obtain ⟨X,rfl⟩ := get_lift I O Z hf
      exact ⟨X,by simpa [expanded,pack_lift] using hZ,(fit_lift ..).1 hf,by simpa [lift,up,pe] using hj⟩
    · rintro ⟨X,hX,hf,hj⟩
      exact ⟨lift X,by simpa [expanded,pack_lift] using hX,(fit_lift ..).2 hf,by simpa [lift,up,pe] using hj⟩

end
end PEqualNP.Outside.L_lib_1559_aux

namespace PEqualNP.Outside.L_lib_1559_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
noncomputable section

abbrev Nots (l : List Gate) := PEqualNP.NotBracket.notCount ⟨l,0⟩
structure Code (n : Nat) where
  gs : List Gate
  fan : FanInTwo ⟨gs,0⟩
  back : ReadsBack n ⟨gs,0⟩

def Code.empty (n : Nat) : Code n := ⟨[], by intro z hz; simp at hz, by intro j hj; simp at hj⟩

def Code.append {n} (C : Code n) (A : Code (n+C.gs.length)) : Code n where
  gs := C.gs ++ A.gs
  fan := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact C.fan z hz
    · exact A.fan z hz
  back := by
    intro j hj i hi
    change i ∈ ((C.gs ++ A.gs).getD j ⟨.or,[]⟩).inputs at hi
    change j < (C.gs ++ A.gs).length at hj
    by_cases hx : j < C.gs.length
    · rw [List.getD_append _ _ _ _ hx] at hi
      exact C.back j hx i hi
    · have hj' : j-C.gs.length < A.gs.length := by simp only [List.length_append] at hj; omega
      have he : ((C.gs ++ A.gs).getD j ⟨.or,[]⟩) = A.gs.getD (j-C.gs.length) ⟨.or,[]⟩ := by
        simp [List.getD,List.getElem?_append_right (by omega : C.gs.length ≤ j)]
      rw [he] at hi
      have := A.back _ hj' i hi
      omega

def Ext {n} (C E : Code n) (t g : Nat) : Prop :=
  ∃ a, E.gs = C.gs++a ∧ Nots a ≤ t ∧ a.length ≤ g

lemma Ext.trans {n t g t' g'} {A B C : Code n} (h : Ext A B t g) (h' : Ext B C t' g') :
    Ext A C (t+t') (g+g') := by
  obtain ⟨u,hu,h1,h2⟩ := h
  obtain ⟨v,hv,h3,h4⟩ := h'
  refine ⟨u++v,by simp [hv,hu,List.append_assoc],?_,?_⟩
  · simpa [Nots,PEqualNP.NotBracket.notCount] using Nat.add_le_add h1 h3
  · simpa using Nat.add_le_add h2 h4
lemma Ext.mono {n t g t' g'} {A B : Code n} (h : Ext A B t g) (ht : t ≤ t') (hg : g ≤ g') :
    Ext A B t' g' := by
  obtain ⟨u,h1,h2,h3⟩ := h
  exact ⟨u,h1,h2.trans ht,h3.trans hg⟩

structure Env (D : Type) (n : Nat) where
  xs : D → List Bool
  len : ∀ d, (xs d).length = n

def val {D n} (e : Env D n) (C : Code n) (d : D) := C.gs.foldl stepWire (e.xs d)
lemma len_val {D n} (e : Env D n) (C : Code n) (d : D) :
    (val e C d).length = n+C.gs.length := by simp [val,foldl_stepWire_length,e.len]

def Wire {D n} (e : Env D n) (C : Code n) (f : D → Prop) :=
  ∃ u < n+C.gs.length, ∀ d, ((val e C d).getD u false = true ↔ f d)

lemma Wire.convert {D n} {e : Env D n} {C : Code n} {f f' : D → Prop}
    (w : Wire e C f) (eq : ∀ d, f d ↔ f' d) : Wire e C f' := by
  obtain ⟨u,hu,h⟩ := w
  exact ⟨u,hu,fun d => (h d).trans (eq d)⟩

lemma Wire.lift {D n t g} {e : Env D n} {C A : Code n} {f}
    (w : Wire e C f) (h : Ext C A t g) : Wire e A f := by
  obtain ⟨u,hu,hh⟩ := w
  obtain ⟨gs,he,_,_⟩ := h
  refine ⟨u,by simp only [he,List.length_append]; omega,?_⟩
  intro d
  change ((A.gs.foldl stepWire (e.xs d)).getD u false = true ↔ _)
  rw [he, List.foldl_append,foldl_stepWire_prefix]
  · exact hh d
  · exact (len_val e C d) ▸ hu

lemma gate {D n} {e : Env D n} {C : Code n} {f q : D → Prop}
    (wf : Wire e C f) (wq : Wire e C q) (b : Bool) :
    ∃ A, Ext C A 0 1 ∧ Wire e A (fun d => if b then f d ∧ q d else f d ∨ q d) := by
  obtain ⟨i,hi,hf⟩ := wf
  obtain ⟨j,hj,hq⟩ := wq
  let z : Gate := ⟨if b then .and else .or, [i,j]⟩
  let T : Code (n+C.gs.length) := ⟨[z], by
    intro v hv; obtain rfl : v = z := by simpa using hv
    cases b <;> simp [z], by
    intro l hl u hu
    obtain rfl : l = 0 := by change l < [z].length at hl; simpa using hl
    change u ∈ [i,j] at hu
    rcases (show u=i ∨ u=j by simpa using hu) with rfl|rfl <;> omega⟩
  refine ⟨C.append T, ⟨[z],rfl,by cases b <;> simp [Nots,PEqualNP.NotBracket.notCount,z],by simp⟩,
    n+C.gs.length,by simp [Code.append,T],?_⟩
  intro d
  change (((C.gs++[z]).foldl stepWire (e.xs d)).getD (n+C.gs.length) false = true ↔ _)
  rw [List.foldl_append]
  change (((val e C d)++[_]).getD (n+C.gs.length) false = true ↔ _)
  rw [← len_val e C d, getD_singleton_last]
  cases b <;> simp [z,GateOp.eval,← hf d,← hq d,val]

lemma mix3 {D n} {e : Env D n} {C : Code n} {a b c d : D → Prop}
    (wa : Wire e C a) (wb : Wire e C b) (wc : Wire e C c) (wd : Wire e C d) :
    ∃ E, Ext C E 0 3 ∧ Wire e E (fun x => (a x ∧ b x) ∨ (c x ∧ d x)) := by
  obtain ⟨E1,h1,w1⟩ := gate wa wb true
  obtain ⟨E2,h2,w2⟩ := gate (wc.lift h1) (wd.lift h1) true
  obtain ⟨E3,h3,w3⟩ := gate (w1.lift h2) w2 false
  exact ⟨E3,(h1.trans h2).trans h3,w3⟩

lemma mix4 {D n} {e : Env D n} {C : Code n} {p a b c d : D → Prop}
    (wp : Wire e C p) (wa : Wire e C a) (wb : Wire e C b) (wc : Wire e C c) (wd : Wire e C d) :
    ∃ E, Ext C E 0 4 ∧ Wire e E (fun x => p x ∧ ((a x ∧ b x) ∨ (c x ∧ d x))) := by
  obtain ⟨E,h,w⟩ := mix3 wa wb wc wd
  obtain ⟨A,h',w'⟩ := gate (wp.lift h) w true
  exact ⟨A,h.trans h',w'⟩

end
end PEqualNP.Outside.L_lib_1559_aux

namespace PEqualNP.Outside.L_lib_1559_aux
noncomputable section
open Function

variable {α : Type} [DecidableEq α]
abbrev Pred (α : Type) := (α → Bool) → Prop
abbrev Mask (α : Type) := α → Bool → Prop
def Sol (s : Finset α) (P : Pred α) (m : Mask α) (x : α → Bool) :=
  P x ∧ ∀ j ∈ s, m j (x j)
def Yes (s : Finset α) (P : Pred α) (m : Mask α) := ∃ x, Sol s P m x
def Report (s : Finset α) (P : Pred α) (m : Mask α) (j : α) (a : Bool) :=
  ∃ x, Sol s P m x ∧ x j = a

def Implements (s : Finset α) (P : Pred α) (t g : Nat) :=
  ∀ (D : Type) (n : Nat) (env : Env D n) (C : Code n) (m : D → Mask α),
    (∀ b : Bool, Wire env C (fun _ => b = true)) →
    (∀ j ∈ s, ∀ b, Wire env C (fun d => m d j b)) →
    ∃ E, Ext C E t g ∧ Wire env E (fun d => Yes s P (m d)) ∧
      ∀ j ∈ s, ∀ b, Wire env E (fun d => Report s P (m d) j b)

def comb (u a b : Bool) := if u then a ^^ b else a
lemma comb_inv (u a b : Bool) : comb u (comb u a b) b = a := by
  cases u <;> cases a <;> cases b <;> decide

def joined (u : Bool) (p i : α) (m : Mask α) (j : α) (v : Bool) : Prop :=
  if j = p then
    (m p (comb u v false) ∧ m i false) ∨ (m p (comb u v true) ∧ m i true)
  else m j v

def collapse (u : Bool) (p i : α) (x : α → Bool) :=
  update x p (comb u (x p) (x i))
def expandAt (u : Bool) (p i : α) (x : α → Bool) (b : Bool) :=
  update (update x p (comb u (x p) b)) i b

structure SplitRule (s : Finset α) (P Q : Pred α) (u : Bool) (p i : α) : Prop where
  parent : p ∈ s
  fresh : i ∉ s
  law : ∀ x y : α → Bool, (∀ j ∈ s, y j = collapse u p i x j) → (Q x ↔ P y)

namespace SplitRule
variable {s : Finset α} {P Q : Pred α} {u : Bool} {p i : α}
variable (r : SplitRule s P Q u p i) {m : Mask α}
include r

lemma ne : p ≠ i := fun h => r.fresh (h ▸ r.parent)

lemma down {x} (hx : Sol (insert i s) Q m x) :
    Sol s P (joined u p i m) (collapse u p i x) := by
  refine ⟨(r.law x _ (fun _ _ => rfl)).1 hx.1,?_⟩
  intro j hj
  have hp := hx.2 p (Finset.mem_insert_of_mem r.parent)
  have hi := hx.2 i (Finset.mem_insert_self ..)
  by_cases h : j = p
  · subst j
    cases hb : x i <;> simp_all [joined,collapse,comb_inv]
  · simpa [joined,collapse,h] using hx.2 j (Finset.mem_insert_of_mem hj)

lemma upSol {x b} (hx : Sol s P (joined u p i m) x)
    (hp : m p (comb u (x p) b)) (hi : m i b) :
    Sol (insert i s) Q m (expandAt u p i x b) := by
  have hpi := r.ne
  refine ⟨(r.law _ x ?_).2 hx.1,?_⟩
  · intro j hj
    have hji : j ≠ i := fun h => r.fresh (h ▸ hj)
    by_cases h : j = p <;> simp [collapse,expandAt,h,hji,hpi,comb_inv]
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simpa [expandAt] using hi
    · have hji : j ≠ i := fun h => r.fresh (h ▸ hj)
      by_cases h : j = p
      · simpa [expandAt,h,hpi] using hp
      · simpa [expandAt,h,hji,joined] using hx.2 j hj

lemma liftSol {x} (hx : Sol s P (joined u p i m) x) :
    ∃ b, Sol (insert i s) Q m (expandAt u p i x b) := by
  have h := hx.2 p r.parent
  simp only [joined,ite_true] at h
  rcases h with h|h
  · exact ⟨false,r.upSol hx h.1 h.2⟩
  · exact ⟨true,r.upSol hx h.1 h.2⟩

lemma yes : Yes s P (joined u p i m) ↔ Yes (insert i s) Q m := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,hb⟩ := r.liftSol hx
    exact ⟨_,hb⟩
  · rintro ⟨x,hx⟩; exact ⟨_,r.down hx⟩

lemma other (j : α) (hjp : j ≠ p) (hji : j ≠ i) (b : Bool) :
    Report s P (joined u p i m) j b ↔ Report (insert i s) Q m j b := by
  constructor
  · rintro ⟨x,hx,hb⟩
    obtain ⟨z,hz⟩ := r.liftSol hx
    exact ⟨_,hz,by simpa [expandAt,hjp,hji] using hb⟩
  · rintro ⟨x,hx,hb⟩
    exact ⟨_,r.down hx,by simpa [collapse,hjp] using hb⟩

lemma pair (a b : Bool) :
    (m p a ∧ m i b ∧ Report s P (joined u p i m) p (comb u a b)) ↔
    ∃ x, Sol (insert i s) Q m x ∧ x p = a ∧ x i = b := by
  have hpi := r.ne
  constructor
  · rintro ⟨hp,hi,x,hx,hpx⟩
    have h := r.upSol hx (b:=b) (by simpa [hpx,comb_inv] using hp) hi
    exact ⟨_,h,by simp [expandAt,hpi,hpx,comb_inv],by simp [expandAt]⟩
  · rintro ⟨x,hx,rfl,rfl⟩
    exact ⟨hx.2 _ (Finset.mem_insert_of_mem r.parent),hx.2 _ (Finset.mem_insert_self ..),
      _,r.down hx,by simp [collapse]⟩

lemma parent_report (a : Bool) :
    (m p a ∧ ((Report s P (joined u p i m) p (comb u a false) ∧ m i false) ∨
              (Report s P (joined u p i m) p (comb u a true) ∧ m i true))) ↔
    Report (insert i s) Q m p a := by
  have aux (b : Bool) := r.pair (m:=m) a b
  constructor
  · rintro ⟨hp, ⟨ho,hi⟩ | ⟨ho,hi⟩⟩
    all_goals obtain ⟨x,hx,ha,_⟩ := (aux _).1 ⟨hp,hi,ho⟩; exact ⟨x,hx,ha⟩
  · rintro ⟨x,hx,ha⟩
    have hh := (aux (x i)).2 ⟨x,hx,ha,rfl⟩
    cases h : x i <;> rw [h] at hh <;> tauto

lemma child_report (b : Bool) :
    (m i b ∧ ((Report s P (joined u p i m) p (comb u false b) ∧ m p false) ∨
              (Report s P (joined u p i m) p (comb u true b) ∧ m p true))) ↔
    Report (insert i s) Q m i b := by
  have aux (a : Bool) := r.pair (m:=m) a b
  constructor
  · rintro ⟨hi, ⟨ho,hp⟩ | ⟨ho,hp⟩⟩
    all_goals obtain ⟨x,hx,_,hb⟩ := (aux _).1 ⟨hp,hi,ho⟩; exact ⟨x,hx,hb⟩
  · rintro ⟨x,hx,hb⟩
    have hh := (aux (x p)).2 ⟨x,hx,rfl,hb⟩
    cases h : x p <;> rw [h] at hh <;> tauto

lemma implement {t g} (impl : Implements s P t g) : Implements (insert i s) Q t (g+22) := by
  intro D n env C m consts ports
  have wp := ports p (Finset.mem_insert_of_mem r.parent)
  have wi := ports i (Finset.mem_insert_self ..)
  obtain ⟨A,hA,w0⟩ := mix3 (wp (comb u false false)) (wi false) (wp (comb u false true)) (wi true)
  obtain ⟨B,hB,w1⟩ := mix3 ((wp (comb u true false)).lift hA) ((wi false).lift hA)
    ((wp (comb u true true)).lift hA) ((wi true).lift hA)
  have hAB := hA.trans hB
  let M := fun d => joined u p i (m d)
  have wM (j) (hj : j ∈ s) (b) : Wire env B (fun d => M d j b) := by
    by_cases hh : j = p
    · subst j; cases b
      · exact (w0.lift hB).convert (fun _ => by simp [M,joined])
      · exact w1.convert (fun _ => by simp [M,joined])
    · exact ((ports j (Finset.mem_insert_of_mem hj) b).lift hAB).convert (fun _ => by simp [M,joined,hh])
  obtain ⟨E,hE,wo,wr⟩ := impl _ _ env B M (fun b => (consts b).lift hAB) wM
  have hCE := hAB.trans hE

  have par' {E' : Code n} {t' g'} (he : Ext E E' t' g') (a : Bool) :
      ∃ A, Ext E' A 0 4 ∧ Wire env A (fun d => Report (insert i s) Q (m d) p a) := by
    obtain ⟨A,h,w⟩ := mix4 (((wp a).lift hCE).lift he) ((wr p r.parent (comb u a false)).lift he)
      (((wi false).lift hCE).lift he) ((wr p r.parent (comb u a true)).lift he) (((wi true).lift hCE).lift he)
    exact ⟨A,h,w.convert (fun d => r.parent_report a)⟩
  have child' {E' : Code n} {t' g'} (he : Ext E E' t' g') (b : Bool) :
      ∃ A, Ext E' A 0 4 ∧ Wire env A (fun d => Report (insert i s) Q (m d) i b) := by
    obtain ⟨A,h,w⟩ := mix4 (((wi b).lift hCE).lift he) ((wr p r.parent (comb u false b)).lift he)
      (((wp false).lift hCE).lift he) ((wr p r.parent (comb u true b)).lift he) (((wp true).lift hCE).lift he)
    exact ⟨A,h,w.convert (fun d => r.child_report b)⟩
  obtain ⟨E1,h1,w1⟩ := par' (show Ext E E 0 0 from ⟨[],by simp,by decide,by simp⟩) false
  obtain ⟨E2,h2,w2⟩ := par' h1 true
  obtain ⟨E3,h3,w3⟩ := child' (h1.trans h2) false
  obtain ⟨E4,h4,w4⟩ := child' ((h1.trans h2).trans h3) true
  have tail := ((h1.trans h2).trans h3).trans h4
  refine ⟨E4,(hCE.trans tail).mono (by omega) (by omega),(wo.lift tail).convert (fun _ => r.yes),?_⟩
  intro j hj b
  by_cases hji : j = i
  · subst j; cases b
    · exact w3.lift h4
    · exact w4
  by_cases hjp : j = p
  · subst j; cases b
    · exact w1.lift ((h2.trans h3).trans h4)
    · exact w2.lift (h3.trans h4)
  exact ((wr j ((Finset.mem_insert.mp hj).resolve_left hji) b).lift tail).convert
    (fun _ => r.other j hjp hji b)

end SplitRule
end
end PEqualNP.Outside.L_lib_1559_aux

namespace PEqualNP.Outside.L_lib_1559_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
noncomputable section

def aset {h : Nat} (x : Fin h → Bool) : Finset (Fin h) := Finset.univ.filter (fun i => x i)
def allow {h : Nat} (I O : Finset (Fin h)) (j : Fin h) (b : Bool) : Prop := if b then j ∈ I else j ∈ O
def accepted {h} (R : Finset (Finset (Fin h))) : Pred (Fin h) := fun x => aset x ∈ R

lemma mem_aset {h} (x : Fin h → Bool) (j) : j ∈ aset x ↔ x j = true := by simp [aset]
lemma bit_aset {h} (x : Fin h → Bool) (j) : decide (j ∈ aset x) = x j := by simp [aset]
lemma aset_bits {h} (X : Finset (Fin h)) : aset (fun j => decide (j ∈ X)) = X := by ext; simp [aset]
lemma fits_bits {h} (I O X : Finset (Fin h)) :
    Fits I O X ↔ ∀ j, allow I O j (decide (j ∈ X)) := by
  constructor
  · rintro ⟨hi,ho⟩ j
    by_cases hj : j ∈ X
    · simpa [allow,hj] using hi hj
    · simpa [allow,hj] using ho (show j ∈ Finset.univ \ X by simp [hj])
  · intro hh
    constructor <;> intro j hj
    · simpa [allow,hj] using hh j
    · have hn : j ∉ X := (Finset.mem_sdiff.mp hj).2
      simpa [allow,hn] using hh j

lemma can_yes {h} (R : Finset (Finset (Fin h))) (I O) :
    (∃ X ∈ R, Fits I O X) ↔ Yes Finset.univ (accepted R) (allow I O) := by
  constructor
  · rintro ⟨X,hr,hf⟩
    exact ⟨fun j => decide (j ∈ X),by simpa [accepted,aset_bits] using hr,fun j _ => (fits_bits ..).1 hf j⟩
  · rintro ⟨x,hr,hf⟩
    exact ⟨aset x,hr,(fits_bits ..).2 (fun j => by simpa [bit_aset] using hf j (Finset.mem_univ j))⟩
lemma can_report {h} (R : Finset (Finset (Fin h))) (I O) (j : Fin h) (b) :
    (∃ X ∈ R, Fits I O X ∧ decide (j ∈ X) = b) ↔ Report Finset.univ (accepted R) (allow I O) j b := by
  constructor
  · rintro ⟨X,hr,hf,hj⟩
    exact ⟨fun j => decide (j ∈ X),⟨by simpa [accepted,aset_bits] using hr,fun j _ => (fits_bits ..).1 hf j⟩,hj⟩
  · rintro ⟨x,⟨hr,hf⟩,hj⟩
    exact ⟨aset x,hr,(fits_bits ..).2 (fun j => by simpa [bit_aset] using hf j (Finset.mem_univ j)),
      by simpa [bit_aset] using hj⟩

lemma of_can {h t g} {R : Finset (Finset (Fin h))} (hr : Can R t g) :
    Implements Finset.univ (accepted R) t g := by
  classical
  intro D n e C m constants ports
  choose c hc wc using constants
  have ports' (j : Fin h) := ports j (Finset.mem_univ j)
  choose p hp wp using ports'
  let U (d : D) (b : Bool) := Finset.univ.filter (fun j => m d j b)
  have am (d) : allow (U d true) (U d false) = m d := by
    funext j b; apply propext; cases b <;> simp [allow,U]
  let pins := (List.ofFn (fun j => p j true) ++ List.ofFn (fun j => p j false)) ++ [c false,c true]
  have lpin : pins.length = Pins h := by simp [pins,Pins]; omega
  let f i := pins.getD i 0
  have hf (i) (hi : i < Pins h) : f i < n+C.gs.length := by
    have hl : i < pins.length := by omega
    have hm : f i ∈ pins := by simp [f,List.getD,List.getElem?_eq_getElem hl]
    simp only [pins,List.mem_append,List.mem_ofFn,List.mem_cons,List.not_mem_nil,or_false] at hm
    generalize f i = v at hm ⊢
    rcases hm with ((⟨_,rfl⟩|⟨_,rfl⟩)| (rfl|rfl)) <;> first | apply hp | apply hc
  have read (d) : pins.map (fun j => (val e C d).getD j false) = mask (U d true) (U d false) := by
    have W (j b) : (val e C d).getD (p j b) false = decide (j ∈ U d b) := by
      apply Bool.eq_iff_iff.mpr
      simpa [U] using wp j b d
    have K (b) : (val e C d).getD (c b) false = b := Bool.eq_iff_iff.mpr (wc b d)
    simp only [pins,mask,List.map_append,List.map_cons,List.map_nil,List.map_ofFn,Function.comp_def,W,K]
  obtain ⟨src,tap,hs1,hs2,hs3,hs4,hs5,hs6,hs7⟩ := hr
  let base := n+C.gs.length
  let ren := renamed (Pins h) base f src
  obtain ⟨h1,h2,h3,h4,h5⟩ := renamed_props hf hs1 hs2
  let B : Code base := ⟨ren.gates,h1,h2⟩
  let E := C.append B
  have wr (i) (hi : i < Pins h+src.size) (d) :
      (val e E d).getD (remapWire (Pins h) base f i) false =
      (src.wires (mask (U d true) (U d false))).getD i false := by
    change (((C.gs++ren.gates).foldl stepWire (e.xs d)).getD _ false = _)
    rw [List.foldl_append]
    apply remapGates_eval f src.gates _ (val e C d) (len_mask ..) (len_val ..) hf _ i hi
    intro l hl
    have hll : l < pins.length := by omega
    have eq := congrArg (fun z : List Bool => z.getD l false) (read d)
    simpa [f,List.getD,List.getElem?_map,List.getElem?_eq_getElem hll] using eq
  have bounds (i) (hi : i < Pins h+src.size) : remapWire (Pins h) base f i < n+E.gs.length := by
    simpa [E,Code.append,base,B,ren,Circuit.size,Nat.add_assoc] using h5 i hi
  refine ⟨E,⟨B.gs,rfl,le_trans h3.le hs3,le_trans h4.le hs4⟩,⟨_,bounds _ hs5,?_⟩,?_⟩
  · intro d
    rw [wr _ hs5 d, (hs7 _ _).1, can_yes, am]
  · intro j _ b
    refine ⟨_,bounds _ (hs6 j b),?_⟩
    intro d
    rw [wr _ (hs6 j b) d, (hs7 _ _).2 j b, can_report, am]

lemma to_can {h t g} {R : Finset (Finset (Fin h))}
    (impl : Implements Finset.univ (accepted R) t g) : Can R t g := by
  let D := Finset (Fin h) × Finset (Fin h)
  let env : Env D (Pins h) := ⟨fun d => mask d.1 d.2,fun d => len_mask ..⟩
  let C := Code.empty (Pins h)
  let m := fun d : D => allow d.1 d.2
  have input (j : Option (Fin h)) (b : Bool) :
      Wire env C (fun d => (mask d.1 d.2).getD (pin j b) false = true) :=
    ⟨_,pin_lt j b,fun _ => Iff.rfl⟩
  have constants (b : Bool) : Wire env C (fun _ => b = true) := by
    exact (input none (!b)).convert (fun d => by rw [pin_value]; cases b <;> exact Iff.rfl)
  have ports (j : Fin h) (_ : j ∈ Finset.univ) (b : Bool) : Wire env C (fun d => m d j b) := by
    exact (input (some j) b).convert (fun d => by rw [pin_value]; cases b <;> simp [m,allow])
  obtain ⟨E,⟨a,ha,hn,hg⟩,⟨out,ho,wo⟩,wt⟩ := impl _ _ env C m constants ports
  have he : E.gs = a := by simpa [C,Code.empty] using ha
  have wt' (j : Fin h) := wt j (Finset.mem_univ j)
  choose tap htap wtap using wt'
  refine ⟨⟨E.gs,out⟩,tap,E.fan,E.back,?_,?_,ho,htap,?_⟩
  · change Nots E.gs ≤ t
    simpa [he] using hn
  · change E.gs.length ≤ g
    simpa [he] using hg
  · intro I O
    exact ⟨(wo (I,O)).trans (can_yes R I O).symm,fun j b => (wtap j b (I,O)).trans (can_report R I O j b).symm⟩

end
end PEqualNP.Outside.L_lib_1559_aux

namespace PEqualNP.Outside.L_lib_1559_aux
noncomputable section
open Function

variable {k h : Nat}
def parity (tag : Fin k → Option (Fin h)) (s : Finset (Fin k)) (x : Fin k → Bool) (j : Fin h) : Bool :=
  decide ((s.filter (fun i => x i = true ∧ tag i = some j)).card % 2 = 1)

def family (tag : Fin k → Option (Fin h)) (R : Finset (Finset (Fin h))) (s : Finset (Fin k)) : Pred (Fin k) :=
  fun x => aset (parity tag s x) ∈ R

lemma parity_add {s : Finset (Fin k)} {i} (hi : i ∉ s) (tag : Fin k → Option (Fin h))
    (x : Fin k → Bool) (j) :
    parity tag (insert i s) x j = comb (decide (tag i = some j)) (parity tag s x j) (x i) := by
  have hn : i ∉ s.filter (fun l => x l = true ∧ tag l = some j) := fun hh => hi (Finset.mem_filter.mp hh).1
  by_cases hh : tag i = some j <;> cases hx : x i <;> simp [parity,comb,Finset.filter_insert,hh,hx,hn]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

lemma parity_congr {s : Finset (Fin k)} {x y : Fin k → Bool}
    (eq : ∀ j ∈ s, x j = y j) (tag : Fin k → Option (Fin h)) (j) : parity tag s x j = parity tag s y j := by
  have he : s.filter (fun i => x i = true ∧ tag i = some j) = s.filter (fun i => y i = true ∧ tag i = some j) := by
    ext i
    by_cases hi : i ∈ s
    · simp [hi, eq i hi]
    · simp [hi]
  simp [parity,he]

lemma family_split {s : Finset (Fin k)} {i p} (hi : i ∉ s) (hp : p ∈ s)
    (tag : Fin k → Option (Fin h)) (R : Finset (Finset (Fin h))) (u : Bool)
    (ht : ∀ j, decide (tag i = some j) = (u && decide (tag p = some j))) :
    SplitRule s (family tag R s) (family tag R (insert i s)) u p i := by
  refine ⟨hp,hi,?_⟩
  intro x y eq
  have he : insert p (s.erase p) = s := Finset.insert_erase hp
  have hn : p ∉ s.erase p := by simp
  have h0 (j) : parity tag (s.erase p) y j = parity tag (s.erase p) x j := by
    apply parity_congr
    intro z hz
    have h := Finset.mem_erase.mp hz
    simpa [collapse,h.1] using eq z h.2
  have h1 : y p = comb u (x p) (x i) := by simpa [collapse] using eq p hp
  have aux (b c d v u : Bool) :
      comb (u && b) (comb b c d) v = comb b c (comb u d v) := by
    cases b <;> cases c <;> cases d <;> cases v <;> cases u <;> decide
  have heq : parity tag (insert i s) x = parity tag s y := by
    funext j
    rw [parity_add hi, ht, ← he, parity_add hn, parity_add hn,h0,h1,aux]
  change aset (parity tag (insert i s) x) ∈ R ↔ aset (parity tag s y) ∈ R
  rw [heq]

lemma family_all (tag : Fin k → Option (Fin h)) (R : Finset (Finset (Fin h))) :
    family tag R Finset.univ = accepted (expanded tag R) := by
  funext x; apply propext
  have he : aset (parity tag Finset.univ x) = pack tag (aset x) := by
    ext j
    have hh : Finset.univ.filter (fun i => x i = true ∧ tag i = some j) =
        (aset x).filter (fun i => tag i = some j) := by ext; simp [aset]
    rw [mem_aset]
    simp only [parity, decide_eq_true_eq,pack,Finset.mem_filter,Finset.mem_univ,true_and,hh]
  simp [family,accepted,expanded,he]

def reps (e : Fin h → Fin k) := Finset.univ.image e

lemma base_impl (tag : Fin k → Option (Fin h)) (R : Finset (Finset (Fin h))) (e : Fin h → Fin k)
    (he : ∀ j, tag (e j) = some j) {t g} (impl : Implements Finset.univ (accepted R) t g) :
    Implements (reps e) (family tag R (reps e)) t g := by
  have mem (j) : e j ∈ reps e := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have eqf (x : Fin k → Bool) : parity tag (reps e) x = fun j => x (e j) := by
    funext j
    have hs : (reps e).filter (fun i => x i = true ∧ tag i = some j) = if x (e j) then {e j} else ∅ := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz,hx,ht⟩ := Finset.mem_filter.mp hz
        obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hz
        obtain rfl : l = j := Option.some.inj ((he l).symm.trans ht)
        simp [hx]
      · cases hx : x (e j) <;> simp
        rintro rfl
        simp [mem,he,hx]
    cases hx : x (e j) <;> simp [parity,hs,hx]
  intro D n env C m consts ports
  let M (d : D) (j : Fin h) := m d (e j)
  obtain ⟨E,hE,wo,wt⟩ := impl _ _ env C M consts (fun j _ => ports _ (mem j))
  have small (d) (x) (hx : Sol (reps e) (family tag R (reps e)) (m d) x) :
      Sol Finset.univ (accepted R) (M d) (fun j => x (e j)) :=
    ⟨by simpa [family,accepted,eqf] using hx.1,fun j _ => hx.2 _ (mem j)⟩
  let ext (x : Fin h → Bool) (i : Fin k) := (tag i).elim false x
  have ext_e (x) (j) : ext x (e j) = x j := by simp [ext,he]
  have large (d) (x) (hx : Sol Finset.univ (accepted R) (M d) x) :
      Sol (reps e) (family tag R (reps e)) (m d) (ext x) := by
    refine ⟨by simpa [family,eqf,ext_e,accepted] using hx.1,?_⟩
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    simpa [ext_e,M] using hx.2 j (Finset.mem_univ j)
  refine ⟨E,hE,wo.convert (fun d => ⟨fun ⟨x,hx⟩ => ⟨_,large d x hx⟩,fun ⟨x,hx⟩ => ⟨_,small d x hx⟩⟩),?_⟩
  intro i hi b
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  apply (wt j (Finset.mem_univ _) b).convert
  intro d
  exact ⟨fun ⟨x,hx,hb⟩ => ⟨_,large d x hx,by simpa [ext_e] using hb⟩,fun ⟨x,hx,hb⟩ => ⟨_,small d x hx,hb⟩⟩

lemma bootstrap (T : Prop) (i : Fin k) {t g : Nat} (impl : Implements (∅ : Finset (Fin k)) (fun _ => T) t g) :
    Implements {i} (fun _ => T) t (g+22) := by
  intro D n env C m consts ports
  obtain ⟨E,hE,wo,_⟩ := impl _ _ env C m consts (by simp)
  have wT : Wire env E (fun _ => T) := wo.convert (fun d => by
    constructor
    · rintro ⟨x,hx⟩; exact hx.1
    · intro ht; exact ⟨fun _ => false,ht,by simp⟩)
  have w (b) := (ports i (Finset.mem_singleton_self i) b).lift hE
  obtain ⟨A,hA,wa⟩ := gate (w false) (w true) false
  obtain ⟨B,hB,wb⟩ := gate (wT.lift hA) wa true
  have hAB := hA.trans hB
  obtain ⟨F,hF,wf⟩ := gate (wT.lift hAB) ((w false).lift hAB) true
  obtain ⟨G,hG,wg⟩ := gate (wT.lift (hAB.trans hF)) ((w true).lift (hAB.trans hF)) true
  have rep (d : D) (b : Bool) : (T ∧ m d i b) ↔ Report {i} (fun _ => T) (m d) i b := by
    constructor
    · rintro ⟨ht,hm⟩
      exact ⟨fun _ => b,⟨ht, by simpa using hm⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx.1,hx.2 _ (Finset.mem_singleton_self _)⟩
  have final (d : D) : (T ∧ (m d i false ∨ m d i true)) ↔ Yes {i} (fun _ => T) (m d) := by
    constructor
    · rintro ⟨ht,h|h⟩
      all_goals obtain ⟨x,hx,_⟩ := (rep d _).1 ⟨ht,h⟩; exact ⟨x,hx⟩
    · rintro ⟨x,hx⟩
      have hh := hx.2 i (Finset.mem_singleton_self _)
      cases h : x i <;> rw [h] at hh <;> exact ⟨hx.1,by tauto⟩
  refine ⟨G,(hE.trans ((hAB.trans hF).trans hG)).mono (by omega) (by omega),
    (wb.lift (hF.trans hG)).convert final,?_⟩
  intro j hj b
  obtain rfl : j = i := Finset.mem_singleton.mp hj
  cases b
  · exact (wf.lift hG).convert (fun d => rep d false)
  · exact wg.convert (fun d => rep d true)

lemma expand {t g : Nat} (tag : Fin k → Option (Fin h)) (R : Finset (Finset (Fin h)))
    (onto : ∀ j, ∃ i, tag i = some j) (hc : Can R t g) :
    Can (expanded tag R) t (g+22*(k-h)) := by
  classical
  choose e he using onto
  have mem (j) : e j ∈ reps e := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have inj : Injective e := fun j l h => Option.some.inj ((he j).symm.trans ((congrArg tag h).trans (he l)))
  have card : (reps e).card = h := by simp [reps,Finset.card_image_of_injective _ inj]
  let P := family tag R
  have build (a : Finset (Fin k)) (dis : Disjoint a (reps e)) :
      Implements (a ∪ reps e) (P (a ∪ reps e)) t (g+22*a.card) := by
    induction a using Finset.induction_on with
    | empty => simpa only [Finset.empty_union,Finset.card_empty,Nat.mul_zero,Nat.add_zero,P] using base_impl tag R e he (of_can hc)
    | @insert i a ha ih =>
      obtain ⟨hno,hdis⟩ := Finset.disjoint_insert_left.mp dis
      have old := ih hdis
      let s := a ∪ reps e
      have hi : i ∉ s := by simp [s,ha,hno]
      have step : Implements (insert i s) (P (insert i s)) t ((g+22*a.card)+22) := by
        cases ht : tag i with
        | some j =>
          have rule := family_split hi (Finset.mem_union_right a (mem j)) tag R true
            (fun l => by simp [ht,he])
          exact rule.implement old
        | none =>
          by_cases hn : s.Nonempty
          · obtain ⟨p,hp⟩ := hn
            exact (family_split hi hp tag R false (fun l => by simp [ht])).implement old
          · have hs : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
            have h0 : P ∅ = (fun _ => aset (fun _ : Fin h => false) ∈ R) := by
              funext x
              have eq : parity tag ∅ x = fun _ => false := by funext j; simp [parity]
              simp [P,family,eq]
            have h1 : P {i} = (fun _ => aset (fun _ : Fin h => false) ∈ R) := by
              funext x
              have eq : parity tag {i} x = fun _ => false := by
                funext j
                change parity tag (insert i ∅) x j = false
                rw [parity_add (by simp)]
                simp [ht,comb,parity]
              simp [P,family,eq]
            change Implements s (P s) _ _ at old
            rw [hs,h0] at old
            simpa [hs,h1] using bootstrap _ i old
      simpa [s,Finset.insert_union,Finset.card_insert_of_notMem ha,Nat.mul_add,Nat.add_assoc] using step
  have out := build (Finset.univ \ reps e) Finset.sdiff_disjoint
  have hu : (Finset.univ \ reps e) ∪ reps e = Finset.univ := by ext x; simp
  rw [hu] at out
  rw [show P Finset.univ = accepted (expanded tag R) from family_all ..,Finset.card_sdiff_of_subset (Finset.subset_univ _),card] at out
  exact to_can (by simpa using out)

end
end PEqualNP.Outside.L_lib_1559_aux

open PEqualNP.Outside.L_lib_1559_aux

theorem PEqualNP.Outside.L_lib_1559 : (
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let can := fun {a : Nat} (R : Finset (Finset (Fin a))) (t g : Nat) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin a → Bool → Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*a+2) C ∧
      PEqualNP.NotBracket.notCount C ≤ t ∧ C.size ≤ g ∧
      C.output < 2*a+2+C.size ∧ (∀ i b, tap i b < 2*a+2+C.size) ∧
      ∀ I O : Finset (Fin a),
        let ws := C.wires (List.ofFn (fun i : Fin a => decide (i ∈ I)) ++
          List.ofFn (fun i : Fin a => decide (i ∈ O)) ++ [false,true])
        let fits := fun (X : Finset (Fin a)) => X ⊆ I ∧ Finset.univ \ X ⊆ O
        (ws.getD C.output false = true ↔ ∃ X ∈ R, fits X) ∧
        ∀ i b, (ws.getD (tap i b) false = true ↔
          ∃ X ∈ R, fits X ∧ decide (i ∈ X) = b)
  ∀ (k h : Nat) (tag : Fin k → Option (Fin h)) (R : Finset (Finset (Fin h))),
    (∀ j, ∃ i, tag i = some j) →
    let pack := fun (X : Finset (Fin k)) => Finset.univ.filter
      (fun j : Fin h => (X.filter (fun i => tag i = some j)).card % 2 = 1)
    let expanded := Finset.univ.filter (fun X : Finset (Fin k) => pack X ∈ R)
    ∀ t g : Nat, (can expanded t g → can R t g) ∧
      (can R t g → can expanded t (g+22*(k-h)))
  ) := by
  classical
  dsimp only
  intro k h tag R onto t g
  have hp : (Can (expanded tag R) t g → Can R t g) ∧
      (Can R t g → Can (expanded tag R) t (g+22*(k-h))) :=
    ⟨restrict tag R onto, expand tag R onto⟩
  unfold Can Pins mask Fits expanded pack at hp
  convert! hp using 0
  congr!
