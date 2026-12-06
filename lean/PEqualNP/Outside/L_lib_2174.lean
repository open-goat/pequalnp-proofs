import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2174_aux

open PEqualNP

namespace WireEval

open CircuitLowerBounds

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  unfold run; rw [List.foldl_append]

theorem run_nil (w : List Bool) : run [] w = w := rfl

theorem run_singleton (g : Gate) (w : List Bool) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem run_prefix (gs : List Gate) :
    ∀ w : List Bool, ∃ t, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, ?_⟩
    · rw [show g :: gs = [g] ++ gs from rfl, run_append, run_singleton, ht]; simp
    · simp [hl]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gs w
  rw [ht, List.length_append, hl]

theorem getD_run (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := run_prefix gs w
  rw [ht]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_snoc_length (l : List Bool) (a : Bool) : (l ++ [a]).getD l.length false = a := by
  simp

theorem eval_or2 (a b : Bool) : GateOp.eval GateOp.or [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and2 (a b : Bool) : GateOp.eval GateOp.and [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

end WireEval

namespace GateBank

open CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open WireEval (run run_length run_append run_singleton)

open Classical

variable {X J : Type} {n : Nat}

structure Net (n : Nat) where
  gates : List Gate
  fan : FanInTwo ⟨gates,0⟩
  back : ∀ j (hj : j < gates.length), ∀ i ∈ gates[j].inputs, i < n+j

def empty (n : Nat) : Net n := ⟨[],by simp [FanInTwo],by simp⟩

def Net.cost (p : Net n) := NotBracket.notCount ⟨p.gates,0⟩

def Net.has (p : Net n) (raw : X → List Bool) (f : X → Bool) :=
  ∃ i, i < n+p.gates.length ∧ ∀ x, (run p.gates (raw x)).getD i false = f x

def Grow (raw : X → List Bool) (p q : Net n) (size neg : Nat) : Prop :=
  (∀ f, p.has raw f → q.has raw f) ∧ q.gates.length ≤ p.gates.length+size ∧ q.cost=p.cost+neg

theorem start (raw : X → List Bool) (p : Net n) : Grow raw p p 0 0 := by simp [Grow]

theorem chain {raw : X → List Bool} {p q r : Net n} {a b c d : Nat}
    (pq : Grow raw p q a b) (qr : Grow raw q r c d) : Grow raw p r (a+c) (b+d) :=
  ⟨fun f h => qr.1 f (pq.1 f h),by have := pq.2.1; have := qr.2.1; omega,
    by rw [qr.2.2,pq.2.2,Nat.add_assoc]⟩

theorem allowance {raw : X → List Bool} {p q : Net n} {a b c : Nat}
    (grow : Grow raw p q a b) (le : a≤c) : Grow raw p q c b :=
  ⟨grow.1,grow.2.1.trans (Nat.add_le_add_left le _),grow.2.2⟩

private def extend (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) : Net n where
  gates := p.gates++[g]
  fan := by
    intro v hv
    rcases List.mem_append.mp hv with old | last
    · exact p.fan v old
    · exact (List.mem_singleton.mp last) ▸ ops
  back := by
    intro j hj i hi
    by_cases h : j < p.gates.length
    · rw [List.getElem_append_left h] at hi
      exact p.back j h i hi
    · have len : j=p.gates.length := by simp at hj; omega
      subst j
      simp at hi
      exact ok i hi

private theorem emit {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) :
    ∃ q, Grow raw p q 1 (if g.op=.not then 1 else 0) ∧
      q.has raw (fun x => g.op.eval (g.inputs.map (fun i => (run p.gates (raw x)).getD i false))) := by
  let q := extend p g ops ok
  have len (x : X) : (run p.gates (raw x)).length=n+p.gates.length := by rw [run_length,width]
  refine ⟨q,⟨?_,by simp [q,extend],?_⟩,n+p.gates.length,by simp [q,extend],?_⟩
  · rintro f ⟨i,hi,read⟩
    refine ⟨i,by simp [q,extend]; omega,?_⟩
    intro x
    change (run (p.gates++[g]) (raw x)).getD i false = _
    rw [run_append,run_singleton,List.getD_append _ _ _ _ ((len x).symm ▸ hi),read]
  · unfold Net.cost NotBracket.notCount
    simp only [q,extend,List.filter_append,List.length_append]
    split <;> simp_all
  · intro x
    change (run (p.gates++[g]) (raw x)).getD (n+p.gates.length) false = _
    rw [run_append,run_singleton,←len x]; simp

theorem binary {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a b : X → Bool) (ha : p.has raw a) (hb : p.has raw b) (isAnd : Bool) :
    ∃ q, Grow raw p q 1 0 ∧ q.has raw (fun x => if isAnd then a x && b x else a x || b x) := by
  obtain ⟨i,hi,readI⟩ := ha
  obtain ⟨j,hj,readJ⟩ := hb
  let g : Gate := ⟨if isAnd then .and else .or,[i,j]⟩
  obtain ⟨q,grow,w⟩ := emit width p g (by cases isAnd <;> simp [g]) (by simp [g,hi,hj])
  refine ⟨q,by cases isAnd <;> simpa [g] using grow,?_⟩
  convert w using 2 with x
  cases isAnd <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.map_nil,
    WireEval.eval_and2,WireEval.eval_or2, readI,readJ]

theorem invert {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a : X → Bool) (ha : p.has raw a) :
    ∃ q, Grow raw p q 1 1 ∧ q.has raw (fun x => !(a x)) := by
  obtain ⟨i,hi,readI⟩ := ha
  let g : Gate := ⟨.not,[i]⟩
  obtain ⟨q,grow,w⟩ := emit width p g (by simp [g]) (by simp [g,hi])
  refine ⟨q,by simpa [g] using grow,?_⟩
  convert w using 2 with x
  change (!(a x)) = (!((run p.gates (raw x)).getD i false))
  rw [readI]

theorem batch {raw : X → List Bool} (p : Net n) (l : List J) (f : J → X → Bool) (s z : Nat)
    (build : ∀ j ∈ l, ∀ q : Net n, (∀ a, p.has raw a → q.has raw a) →
      ∃ r, Grow raw q r s z ∧ r.has raw (f j)) :
    ∃ r, Grow raw p r (l.length*s) (l.length*z) ∧ ∀ j ∈ l, r.has raw (f j) := by
  induction l with
  | nil => exact ⟨p,by simpa using start raw p,by simp⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => build i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := build j (by simp) q gq.1
    refine ⟨r,by simpa [Nat.succ_mul] using chain gq gr,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ans
    · exact gr.1 _ (old i h)

theorem anyList {raw : X → List Bool} (width : ∀ x, (raw x).length=n) (p : Net n)
    (zero : p.has raw (fun _ => false)) (l : List J) (f : J → X → Bool)
    (known : ∀ i ∈ l, p.has raw (f i)) :
    ∃ q, Grow raw p q l.length 0 ∧ q.has raw (fun x => l.any (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p,start _ _,zero⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => known i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := binary width q _ _ (gq.1 _ (known j (by simp))) old false
    exact ⟨r,chain gq gr,by simpa [List.any_cons] using ans⟩

theorem Net.readsBack (p : Net n) : ReadsBack n ⟨p.gates,0⟩ := by
  intro j hj i hi
  exact p.back j hj i (by simpa [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using hi)

end GateBank

namespace Thresholds

variable {X : Type} {n : Nat}

def high (r : X → Nat) (i : Nat) (x : X) := decide (i ≤ r x)
def low (r : X → Nat) (i : Nat) (x : X) := decide (r x < i)

end Thresholds

namespace ComplementaryDriver2174
open PEqualNP.CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) := gs.foldl
  (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

private def tick (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, w =>
    let a := tick w g
    match g.op with
    | .not => (g.op.eval (g.inputs.map fun i => w.getD i false)) :: code gs a
    | _ => code gs a

private def mark (g : Gate) : Bool := match g.op with | .not => true | _ => false

private theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [code,h,mark,List.filter_cons,ih]

private def ordered (x y : List Bool) :=
  x.length=y.length ∧ ∀ i, x.getD i false=true → y.getD i false=true

private theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a=true → b=true) : ordered (x++[a]) (y++[b]) := by
  refine ⟨by simp [w.1],?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before,List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by rw [←w.1]; omega),←w.1]
    cases i-x.length <;> simpa using ab <;> simp

private theorem output_order {gs : List Gate}
    (ops : ∀ g∈gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : code gs x=code gs y) :
    ordered (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a∈gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (run gs (tick x g)) (run gs (tick y g))
    have casesG := ops g (List.mem_cons_self ..)
    rcases casesG with h|h|h
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨z,⟨i,hi,rfl⟩,yes⟩
      exact ⟨_,⟨i,hi,rfl⟩,w.2 i yes⟩
    · simp only [code,h,List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact fun e => same.1.symm.trans e

private theorem input_order {n : Nat} {x y : Fin n → Bool} (xy : ∀ i, x i=true → y i=true) :
    ordered (List.ofFn x ++ [false,true]) (List.ofFn y ++ [false,true]) := by
  refine ⟨by simp,?_⟩
  intro i
  by_cases h : i<n
  · rw [List.getD_append _ _ _ _ (by simpa),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h] using xy ⟨i,h⟩
  · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h),
        List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp
private def driverNumber : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 2^bs.length) + driverNumber bs

private theorem driver_bound (l : List Bool) : driverNumber l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b bs ih => cases b <;> simp [driverNumber,pow_succ] <;> omega

private theorem driver_injective {a b : List Bool} (len : a.length=b.length)
    (num : driverNumber a=driverNumber b) : a=b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sz : xs.length=ys.length := by simpa using len
      have h₁ := driver_bound xs
      have h₂ := driver_bound ys
      rw [sz] at h₁
      cases x <;> cases y <;> simp [driverNumber,sz] at num ⊢ <;> first | exact ih sz num | omega

private theorem driver_mono (gs : List Gate) (ops : ∀ g∈gs, g.op=.and ∨ g.op=.or ∨ g.op=.not)
    {a b : List Bool} (ab : ordered a b) :
    driverNumber (code gs a) ≤ driverNumber (code gs b) := by
  induction gs generalizing a b with
  | nil => rfl
  | cons g gs ih =>
    have tailops := fun h (hh : h∈gs) => ops h (by simp [hh])
    have oneops : ∀ u ∈ [g], u.op=.and ∨ u.op=.or ∨ u.op=.not := by
      simpa using ops g (by simp)
    have growth (same : code [g] a=code [g] b) : ordered (tick a g) (tick b g) :=
      output_order oneops ab same
    rcases ops g (by simp) with eq|eq|eq
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · let out (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
      have anti : out b=true → out a=true := by
        cases inp : g.inputs with
        | nil => simp [out,eq,inp,GateOp.eval]
        | cons i more =>
          simp only [out,eq,inp,GateOp.eval,List.map_cons,List.headD_cons,Bool.not_eq_true']
          intro bz
          cases az : a.getD i false
          · rfl
          · have := ab.2 i az
            simp_all
      have len : (code gs (tick a g)).length=(code gs (tick b g)).length := by simp [code_len]
      change driverNumber (code (g::gs) a) ≤ driverNumber (code (g::gs) b)
      simp only [code,eq]
      rw [←eq]
      change driverNumber (out a :: code gs (tick a g)) ≤ driverNumber (out b :: code gs (tick b g))
      by_cases same : out a=out b
      · have next : ordered (tick a g) (tick b g) := extend_order ab (by change out a=true → out b=true; rw [same]; exact id)
        simpa only [driverNumber,same,len,Nat.add_le_add_iff_left] using
          Nat.add_le_add_left (ih tailops next) (if out b then 0 else 2^(code gs (tick b g)).length)
      · have zero : out b=false := by cases hb : out b <;> simp_all
        have one : out a=true := by cases ha : out a <;> simp_all
        have bound := driver_bound (code gs (tick a g))
        rw [len] at bound
        simp only [driverNumber,one,zero,Bool.false_eq_true,if_false,if_true,Nat.zero_add]
        omega

theorem circuit_driver (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ h : List Bool → Nat,
      (∀ x y, x.length = y.length → (∀ i, x.getD i false = true → y.getD i false = true) → h x ≤ h y) ∧
      (∀ x, h x < 2 ^ PEqualNP.NotBracket.notCount C) ∧
      ∀ x y, x.length = y.length → (∀ i, x.getD i false = true → y.getD i false = true) →
        h x = h y → ∀ w, (C.wires x).getD w false = true → (C.wires y).getD w false = true := by
  let h (x : List Bool) := driverNumber (code C.gates x)
  have ops (g : Gate) (mem : g ∈ C.gates) := (fan g mem).1
  have size : (C.gates.filter mark).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases eq : g.op <;> simp [mark,eq]
  refine ⟨h,fun x y len le => driver_mono _ ops ⟨len, le⟩,?_,?_⟩
  · intro x
    simpa only [h,code_len,size] using driver_bound (code C.gates x)
  · intro x y len le eq w
    have same : code C.gates x=code C.gates y := driver_injective (by simp [code_len]) eq
    exact (output_order ops ⟨len, le⟩ same).2 w

end ComplementaryDriver2174

namespace ComplementaryChain2174

private theorem switches_le (d : ℕ → ℕ) (monotoneD : Monotone d) (g : ℕ → Bool)
    (constant : ∀ i j, d i = d j → g i = g j) (k : ℕ) :
    ((Finset.range k).filter (fun j => g j ≠ g (j + 1))).card + d 0 ≤ d k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have le : d k ≤ d (k + 1) := monotoneD (Nat.le_succ k)
    have range : Finset.range (k + 1) = insert k (Finset.range k) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    by_cases same : g k = g (k + 1)
    · simpa [range, Finset.filter_insert, same] using ih.trans le
    · have strict := lt_of_le_of_ne le (fun eq => same (constant k (k + 1) eq))
      rw [range, Finset.filter_insert, ite_eq_left same]
      have upper := Finset.card_insert_le (s := (Finset.range k).filter (fun j => g j ≠ g (j + 1))) (a := k)
      omega

theorem complete (k : ℕ) (d : ℕ → ℕ) (monotoneD : Monotone d) (f : ℕ → Bool)
    (success : ℕ → Prop)
    (consistent : ∀ i j, i ≤ k → j ≤ k → success i → success j → d i = d j → f i = f j) :
    ∃ g : ℕ → Bool, ((Finset.range k).filter (fun j => g j ≠ g (j + 1))).card ≤ d k ∧
      ∀ i, i ≤ k → success i → g i = f i := by
  classical
  let existsSuccess (s : ℕ) := ∃ i, i ≤ k ∧ success i ∧ d i = s
  let fill (s : ℕ) := if h : existsSuccess s then f h.choose else false
  let g (i : ℕ) := fill (d i)
  have constant (i j : ℕ) (eq : d i = d j) : g i = g j := congrArg fill eq
  refine ⟨g, ?_, ?_⟩
  · have := switches_le d monotoneD g constant k
    omega
  · intro i le hi
    have hit : existsSuccess (d i) := ⟨i, le, hi, rfl⟩
    have h := hit.choose_spec
    have eq := consistent hit.choose i h.1 le h.2.1 hi h.2.2
    change fill (d i) = f i
    simpa [fill, dite_eq_left hit] using eq

theorem labels_equal {a b : Bool} (first : a = true → b = true)
    (second : (!a) = true → (!b) = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem some_chain_le {C I X : Type} [Fintype C] [Nonempty C] [Fintype I] [Fintype X] [DecidableEq X]
    (rank : X → I) (point : C → I → X) (correctRank : ∀ c j, rank (point c j) = j)
    (size : I → ℕ) (score : X → ℕ)
    (multiplicity : ∀ j x, rank x = j →
      ((Finset.univ : Finset C).filter (fun c => point c j = x)).card * size j = Fintype.card C) :
    ∃ c, (∑ j, size j * score (point c j)) ≤ ∑ x, score x := by
  classical
  let layer (j : I) := Finset.univ.filter (fun x => rank x = j)
  let total := ∑ x, score x
  let weighted (c : C) := ∑ j, size j * score (point c j)
  have uniform (j : I) : size j * (∑ c, score (point c j)) =
      Fintype.card C * (layer j).sum score := by
    have mapped (c : C) (_ : c ∈ (Finset.univ : Finset C)) : point c j ∈ layer j := by
      simp [layer, correctRank]
    rw [← Finset.sum_fiberwise_of_maps_to' mapped score]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Nat.mul_assoc, Nat.mul_comm (size j)]
    exact congrArg (fun z => z * score x) (multiplicity j x (Finset.mem_filter.mp hx).2)
  have expect : (∑ c, weighted c) = Fintype.card C * total := by
    calc
      (∑ c, weighted c) = ∑ j, size j * (∑ c, score (point c j)) := by
        simp only [weighted, Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ j, Fintype.card C * (layer j).sum score := Finset.sum_congr rfl (fun j _ => uniform j)
      _ = Fintype.card C * total := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_fiberwise Finset.univ rank score
  change ∃ c, weighted c ≤ total
  by_contra! no
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset C))
    (f := fun _ => total + 1) (g := weighted) (fun c _ => no c)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  change Fintype.card C * (total + 1) ≤ ∑ c, weighted c at bound
  rw [expect, Nat.mul_succ] at bound
  have positive := Fintype.card_pos (α := C)
  omega

theorem fibre_multiplicity {C I X : Type} [Fintype C] [Fintype X] [DecidableEq X] [DecidableEq I]
    (rank : X → I) (point : C → I → X) (correctRank : ∀ c j, rank (point c j) = j)
    (homogeneous : ∀ j x y, rank x = j → rank y = j →
      ((Finset.univ : Finset C).filter (fun c => point c j = x)).card =
        ((Finset.univ : Finset C).filter (fun c => point c j = y)).card)
    (j : I) (x : X) (hx : rank x = j) :
    ((Finset.univ : Finset C).filter (fun c => point c j = x)).card *
        ((Finset.univ : Finset X).filter (fun y => rank y = j)).card = Fintype.card C := by
  let layer := (Finset.univ : Finset X).filter (fun y => rank y = j)
  let count (y : X) := ((Finset.univ : Finset C).filter (fun c => point c j = y)).card
  have mapped : Set.MapsTo (fun c => point c j) ((Finset.univ : Finset C) : Set C) (layer : Set X) := by
    intro c _
    simp [layer, correctRank]
  have partition := Finset.card_eq_sum_card_fiberwise mapped
  change (Finset.univ : Finset C).card = ∑ y ∈ layer, count y at partition
  change count x * layer.card = Fintype.card C
  rw [← Finset.card_univ, partition]
  calc
    count x * layer.card = ∑ _y ∈ layer, count x := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
      rfl
    _ = ∑ y ∈ layer, count y := Finset.sum_congr rfl (fun y hy => homogeneous j x y hx (Finset.mem_filter.mp hy).2)

end ComplementaryChain2174

namespace IntersectionChains2174

abbrev Word (k : ℕ) := Fin k → Option (Fin 3)

abbrev Chain (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Fin 3)

def active {k : ℕ} (x : Word k) : Finset (Fin k) := Finset.univ.filter (fun i => x i = none)

def point {k : ℕ} (c : Chain k) (j : Fin (k + 1)) : Word k := fun i =>
  if (c.1 i).val < j.val then none else some (c.2 i)

@[simp] theorem mem_active {k : ℕ} {x : Word k} {i : Fin k} : i ∈ active x ↔ x i = none := by
  simp [active]

theorem pointRank {k : ℕ} (c : Chain k) (j : Fin (k + 1)) : (active (point c j)).card = j.val := by
  have image : (active (point c j)).map c.1.toEmbedding = Finset.univ.filter (fun i : Fin k => i.val < j.val) := by
    ext i
    simp [Finset.mem_map_equiv, point]
  have limit : j.val ≤ k := by have := j.isLt; omega
  rw [← Finset.card_map c.1.toEmbedding, image, Fin.card_filter_val_lt, Nat.min_eq_right limit]

private def reindex {k : ℕ} (π : Equiv.Perm (Fin k)) (τ : Fin k → Equiv.Perm (Fin 3)) :
    Chain k ≃ Chain k where
  toFun c := (π.trans c.1, fun i => τ i (c.2 (π i)))
  invFun c := (π.symm.trans c.1, fun i => (τ (π.symm i)).symm (c.2 (π.symm i)))
  left_inv := by
    intro c
    apply Prod.ext
    · ext i
      simp
    · funext i
      simp
  right_inv := by
    intro c
    apply Prod.ext
    · ext i
      simp
    · funext i
      simp

private theorem point_reindex {k : ℕ} (π : Equiv.Perm (Fin k)) (τ : Fin k → Equiv.Perm (Fin 3))
    (c : Chain k) (j : Fin (k + 1)) (i : Fin k) :
    point (reindex π τ c) j i = (point c j (π i)).map (τ i) := by
  simp only [point, reindex, Equiv.coe_fn_mk, Equiv.trans_apply]
  by_cases h : (c.1 (π i)).val < j.val <;> simp [h]

theorem homogeneous {k : ℕ} (j : Fin (k + 1)) (x y : Word k)
    (sameRank : (active x).card = (active y).card) :
    ((Finset.univ : Finset (Chain k)).filter (fun c => point c j = x)).card =
      ((Finset.univ : Finset (Chain k)).filter (fun c => point c j = y)).card := by
  classical
  obtain ⟨π, map⟩ := Equiv.Perm.exists_map_finset_eq (active y) (active x) sameRank.symm
  let τ (i : Fin k) := Equiv.swap ((x (π i)).getD 0) ((y i).getD 0)
  have none_iff (i : Fin k) : x (π i) = none ↔ y i = none := by
    rw [← mem_active, ← mem_active, ← map]
    simp
  have converted (i : Fin k) : (x (π i)).map (τ i) = y i := by
    have iff_ := none_iff i
    cases hx : x (π i) <;> cases hy : y i <;> simp_all [τ]
  have iff_ (c : Chain k) : point (reindex π τ c) j = y ↔ point c j = x := by
    constructor
    · intro eq
      funext h
      obtain ⟨i, rfl⟩ := π.surjective h
      have maps := congrFun eq i
      rw [point_reindex, ← converted i] at maps
      cases a : point c j (π i) <;> cases b : x (π i) <;> simp_all
    · intro eq
      funext i
      rw [point_reindex, eq, converted]
  let sx := Finset.univ.filter (fun c => point c j = x)
  let sy := Finset.univ.filter (fun c => point c j = y)
  have map_eq : sx.map (reindex π τ).toEmbedding = sy := by
    ext c
    obtain ⟨v, rfl⟩ := (reindex π τ).surjective c
    simp [sx, sy, iff_]
  change sx.card = sy.card
  rw [← Finset.card_map (reindex π τ).toEmbedding, map_eq]

private abbrev ActiveSets (k j : ℕ) := (Finset.univ : Finset (Fin k)).powersetCard j

private abbrev Outside {k j : ℕ} (s : ActiveSets k j) := {i : Fin k // i ∉ s.val}

private def fill {k j : ℕ} (s : ActiveSets k j) (colors : Outside s → Fin 3) : Word k := fun i =>
  if hi : i ∈ s.val then none else some (colors ⟨i, hi⟩)

private theorem active_fill {k j : ℕ} (s : ActiveSets k j) (colors : Outside s → Fin 3) :
    active (fill s colors) = s.val := by
  ext i
  by_cases hi : i ∈ s.val <;> simp [fill, hi]

private noncomputable def layerEquiv (k j : ℕ) : {x : Word k // (active x).card = j} ≃
    (s : ActiveSets k j) × (Outside s → Fin 3) := by
  let build (sc : (s : ActiveSets k j) × (Outside s → Fin 3)) : {x : Word k // (active x).card = j} :=
    ⟨fill sc.1 sc.2, by rw [active_fill]; exact (Finset.mem_powersetCard.mp sc.1.property).2⟩
  refine (Equiv.ofBijective build ⟨?_, ?_⟩).symm
  · rintro ⟨s, colors⟩ ⟨t, other⟩ eq
    have eqWords : fill s colors = fill t other := congrArg Subtype.val eq
    have masks := congrArg active eqWords
    rw [active_fill, active_fill] at masks
    have st : s = t := Subtype.ext masks
    subst t
    have same : colors = other := by
      funext i
      simpa [fill, i.property] using congrFun eqWords i.val
    subst other
    rfl
  · intro x
    let s : ActiveSets k j := ⟨active x.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.property⟩⟩
    refine ⟨⟨s, fun i => (x.val i.val).getD 0⟩, ?_⟩
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ active x.val
    · simp [build, fill, s, hi, (mem_active.mp hi)]
    · have hn : x.val i ≠ none := fun hn => hi (mem_active.mpr hn)
      cases hx : x.val i <;> simp_all [build, fill, s]

theorem layerCard (k j : ℕ) :
    ((Finset.univ : Finset (Word k)).filter (fun x => (active x).card = j)).card =
      k.choose j * 3 ^ (k - j) := by
  classical
  have domain := Fintype.subtype_card (p := fun x : Word k => (active x).card = j)
    ((Finset.univ : Finset (Word k)).filter (fun x => (active x).card = j)) (fun x => by simp)
  rw [← domain, Fintype.card_congr (layerEquiv k j), Fintype.card_sigma]
  have count (s : ActiveSets k j) : Fintype.card (Outside s) = k - j := by
    let comp : Finset (Fin k) := s.valᶜ
    have fibre : Fintype.card (Outside s) = comp.card := by
      calc
        Fintype.card (Outside s) = Fintype.card (↥comp) :=
          Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by simp [comp]))
        _ = comp.card := Fintype.card_coe _
    rw [fibre, Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp s.property).2]
  simp [count, ActiveSets, Finset.card_powersetCard]

private def decode : Option (Fin 3) ≃ Bool × Bool where
  toFun
    | none => (true, true)
    | some a => (decide (a = 1), decide (a = 2))
  invFun
    | (false, false) => some 0
    | (true, false) => some 1
    | (false, true) => some 2
    | (true, true) => none
  left_inv := by
    rintro (_ | a)
    · rfl
    · fin_cases a <;> decide
  right_inv := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl

def addresses (k : ℕ) : Word k ≃ (Fin k → Bool) × (Fin k → Bool) where
  toFun x := (fun i => (decode (x i)).1, fun i => (decode (x i)).2)
  invFun xy i := decode.symm (xy.1 i, xy.2 i)
  left_inv := by intro x; funext i; exact decode.symm_apply_apply (x i)
  right_inv := by
    intro xy
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (decode.apply_symm_apply (xy.1 i, xy.2 i))
    · exact congrArg Prod.snd (decode.apply_symm_apply (xy.1 i, xy.2 i))

theorem intersection_eq_active {k : ℕ} (x : Word k) :
    (Finset.univ.filter (fun i : Fin k => (addresses k x).1 i = true ∧ (addresses k x).2 i = true)) =
      active x := by
  ext i
  rw [Finset.mem_filter, mem_active]
  simp only [Finset.mem_univ, true_and, addresses, Equiv.coe_fn_mk]
  cases h : x i with
  | none => decide
  | some a => fin_cases a <;> decide

def raw {k : ℕ} (x : Word k) : List Bool :=
  List.ofFn (addresses k x).1 ++ List.ofFn (addresses k x).2

private theorem left_mono {k : ℕ} (c : Chain k) {i j : Fin (k + 1)} (le : i ≤ j) (b : Fin k) :
    (addresses k (point c i)).1 b = true → (addresses k (point c j)).1 b = true := by
  by_cases upper : (c.1 b).val < j.val
  · simp [addresses, point, upper, decode]
  · have lower : ¬ (c.1 b).val < i.val := fun h => upper (h.trans_le le)
    simp [addresses, point, upper, lower]

private theorem right_mono {k : ℕ} (c : Chain k) {i j : Fin (k + 1)} (le : i ≤ j) (b : Fin k) :
    (addresses k (point c i)).2 b = true → (addresses k (point c j)).2 b = true := by
  by_cases upper : (c.1 b).val < j.val
  · simp [addresses, point, upper, decode]
  · have lower : ¬ (c.1 b).val < i.val := fun h => upper (h.trans_le le)
    simp [addresses, point, upper, lower]

theorem raw_mono {k : ℕ} (c : Chain k) {i j : Fin (k + 1)} (le : i ≤ j) :
    (raw (point c i)).length = (raw (point c j)).length ∧
      ∀ w, (raw (point c i)).getD w false = true → (raw (point c j)).getD w false = true := by
  refine ⟨by simp [raw], ?_⟩
  intro w
  by_cases left : w < k
  · simp only [raw]
    rw [List.getD_append _ _ _ _ (by simpa using left), List.getD_append _ _ _ _ (by simpa using left)]
    simpa [List.getD_eq_getElem?_getD, left] using left_mono c le ⟨w, left⟩
  · simp only [raw]
    rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt left),
      List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt left)]
    simp only [List.length_ofFn]
    by_cases right : w - k < k
    · simpa [List.getD_eq_getElem?_getD, right] using right_mono c le ⟨w - k, right⟩
    · simp [List.getD_eq_getElem?_getD, right]

end IntersectionChains2174

namespace WeightedIntersectionLower2174

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ComplementaryChain2174 ComplementaryDriver2174 IntersectionChains2174

def rank {k : ℕ} (x y : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i = true ∧ y i = true)).card

def taps {k : ℕ} (C : Circuit) (u v : ℕ) (x y : Fin k → Bool) : Bool × Bool :=
  let ws := C.wires (List.ofFn x ++ List.ofFn y)
  (ws.getD u false, ws.getD v false)

noncomputable def loss {k : ℕ} (f : ℕ → Bool) (weight : ℕ → ℕ) (C : Circuit) (u v : ℕ) : ℕ :=
  ∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
    if taps C u v x y = (f (rank x y), !(f (rank x y))) then 0 else weight (rank x y)

noncomputable def cost (k : ℕ) (f g : ℕ → Bool) (weight : ℕ → ℕ) : ℕ :=
  (Finset.range (k + 1)).sum (fun j => if g j = f j then 0 else k.choose j * 3 ^ (k - j) * weight j)

theorem lower (k b : ℕ) (f : ℕ → Bool) (weight : ℕ → ℕ) (C : Circuit) (u v : ℕ)
    (fan : FanInTwo C) (budget : PEqualNP.NotBracket.notCount C ≤ b) :
    ∃ g : ℕ → Bool, ((Finset.range k).filter (fun j => g j ≠ g (j + 1))).card < 2 ^ b ∧
      cost k f g weight ≤ loss (k := k) f weight C u v := by
  classical
  letI : Nonempty (Chain k) := ⟨(Equiv.refl _, fun _ => 0)⟩
  let rankWord (x : Word k) : Fin (k + 1) := ⟨(active x).card, by
    have h : (active x).card ≤ k := by simpa using (Finset.card_le_univ (active x))
    omega⟩
  let size (j : Fin (k + 1)) := k.choose j.val * 3 ^ (k - j.val)
  let score (x : Word k) := if taps C u v (addresses k x).1 (addresses k x).2 =
    (f (rankWord x).val, !(f (rankWord x).val)) then 0 else weight (rankWord x).val
  have correctRank (c : Chain k) (j : Fin (k + 1)) : rankWord (point c j) = j := Fin.ext (pointRank c j)
  have layers (j : Fin (k + 1)) : (Finset.univ.filter (fun x : Word k => rankWord x = j)).card = size j := by
    change _ = k.choose j.val * 3 ^ (k - j.val)
    rw [← layerCard k j.val]
    congr 1
  have mult (j : Fin (k + 1)) (x : Word k) (hx : rankWord x = j) :
      ((Finset.univ : Finset (Chain k)).filter (fun c => point c j = x)).card * size j = Fintype.card (Chain k) := by
    rw [← layers]
    refine fibre_multiplicity rankWord point correctRank ?_ j x hx
    intro r a d ha hd
    exact homogeneous r a d (congrArg Fin.val (ha.trans hd.symm))
  obtain ⟨c, average⟩ := some_chain_le rankWord point correctRank size score mult
  obtain ⟨driver, nondecr, cap, preserves⟩ := circuit_driver C fan
  let clamp (i : ℕ) : Fin (k + 1) := ⟨min i k, by have := Nat.min_le_right i k; omega⟩
  let seq (i : ℕ) := raw (point c (clamp i))
  let d (i : ℕ) := driver (seq i)
  let success (i : ℕ) := ((C.wires (seq i)).getD u false, (C.wires (seq i)).getD v false) = (f i, !(f i))
  have seq_mono {i j : ℕ} (le : i ≤ j) : (seq i).length = (seq j).length ∧
      ∀ w, (seq i).getD w false = true → (seq j).getD w false = true :=
    raw_mono c (show clamp i ≤ clamp j from min_le_min_right _ le)
  have monoD : Monotone d := fun _ _ le => nondecr _ _ (seq_mono le).1 (seq_mono le).2
  have compare {i j : ℕ} (le : i ≤ j) (a : success i) (b : success j) (eq : d i = d j) : f i = f j := by
    have step := preserves _ _ (seq_mono le).1 (seq_mono le).2 eq
    have au : (C.wires (seq i)).getD u false = f i := congrArg Prod.fst a
    have bu : (C.wires (seq j)).getD u false = f j := congrArg Prod.fst b
    have av : (C.wires (seq i)).getD v false = !(f i) := congrArg Prod.snd a
    have bv : (C.wires (seq j)).getD v false = !(f j) := congrArg Prod.snd b
    apply labels_equal
    · simpa only [au, bu] using step u
    · simpa only [av, bv] using step v
  obtain ⟨g, switches, agrees⟩ := complete k d monoD f success (by
    intro i j _ _ hi hj eq
    rcases le_total i j with le | le
    · exact compare le hi hj eq
    · exact (compare le hj hi eq.symm).symm)
  have powBound : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) budget
  refine ⟨g, switches.trans_lt ((cap (seq k)).trans_le powBound), ?_⟩
  have chain_cost : cost k f g weight ≤ ∑ j, size j * score (point c j) := by
    unfold cost
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro j _
    have clamp_eq : clamp j.val = j := Fin.ext (Nat.min_eq_left (by have := j.isLt; omega))
    have bound : j.val ≤ k := by have := j.isLt; omega
    have eq : score (point c j) = if success j.val then 0 else weight j.val := by
      simp only [score, correctRank, success, seq, clamp_eq, taps, raw]
    rw [eq]
    by_cases good : success j.val
    · simp [good, agrees j.val bound good]
    · by_cases isEqual : g j.val = f j.val <;> simp [good, isEqual, size]
  have same_loss : (∑ x, score x) = loss (k := k) f weight C u v := by
    let s (xy : (Fin k → Bool) × (Fin k → Bool)) :=
      if taps C u v xy.1 xy.2 = (f (rank xy.1 xy.2), !(f (rank xy.1 xy.2))) then 0 else weight (rank xy.1 xy.2)
    calc
      (∑ x, score x) = ∑ xy, s xy := Fintype.sum_equiv (addresses k) score s (by
        intro x
        have eq : rank (addresses k x).1 (addresses k x).2 = (rankWord x).val := by
          unfold rank
          rw [intersection_eq_active]
        simp only [score, s, eq])
      _ = _ := Fintype.sum_prod_type _
  exact chain_cost.trans (average.trans_eq same_loss)

end WeightedIntersectionLower2174

namespace SharpThresholdDecoding

open GateBank Thresholds

variable {X : Type} {n : ℕ}

theorem decode (raw : X → List Bool) (width : ∀ x, (raw x).length = n) (b k : ℕ)
    (room : k < 2 ^ b) (r : X → ℕ) (bound : ∀ x, r x ≤ k) (p : Net n)
    (known : ∀ i, 0 < i → i ≤ k → p.has raw (high r i)) :
    ∃ q z, z ≤ b ∧ Grow raw p q (4 * k) z ∧
      ∀ i, 0 < i → i ≤ k → q.has raw (low r i) := by
  induction b generalizing k r p with
  | zero =>
    have : k = 0 := by simpa using room
    subst k
    exact ⟨p, 0, le_rfl, by simpa using start raw p, fun _ pos le => by omega⟩
  | succ b ih =>
    rcases Nat.eq_zero_or_pos k with rfl | positive
    · exact ⟨p, 0, Nat.zero_le _, by simpa using start raw p, fun _ pos le => by omega⟩
    let a := k / 2
    let mid := a + 1
    let rem (x : X) := if r x < mid then r x else r x - mid
    have mid_le : mid ≤ k := by dsimp [mid, a]; omega
    have rem_le (x) : rem x ≤ a := by
      have := bound x
      dsimp [rem, mid, a] at *
      split <;> omega
    have limited : a < 2 ^ b := by dsimp [a]; rw [pow_succ] at room; omega
    obtain ⟨p₁, g₁, hneg⟩ := invert width p (high r mid) (known mid (by dsimp [mid]; omega) mid_le)
    obtain ⟨p₂, g₂, hrem⟩ := batch (raw := raw) p₁ (List.range a)
        (fun j => high rem (j + 1)) 2 0 (by
      intro j hj q keep
      have index := List.mem_range.mp hj
      have hlow := known (j + 1) (by omega) (by omega)
      obtain ⟨u, gu, band⟩ := binary width q _ _ (keep _ hneg) (keep _ (g₁.1 _ hlow)) true
      by_cases upper : mid + (j + 1) ≤ k
      · have source := known (mid + (j + 1)) (by omega) upper
        obtain ⟨v, gv, bor⟩ := binary width u _ _ band (gu.1 _ (keep _ (g₁.1 _ source))) false
        refine ⟨v, chain gu gv, ?_⟩
        convert bor using 2 with x
        apply Bool.eq_iff_iff.mpr
        simp only [high, rem, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, ite_true, ite_false, Bool.false_eq_true]
        split <;> omega
      · refine ⟨u, allowance gu (by decide), ?_⟩
        convert band using 2 with x
        have := bound x
        apply Bool.eq_iff_iff.mpr
        simp only [high, rem, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, ite_true]
        split <;> omega)
    have residual (i) (pos : 0 < i) (le : i ≤ a) : p₂.has raw (high rem i) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact hrem j (List.mem_range.mpr (by omega))
    obtain ⟨p₃, z, hz, g₃, remneg⟩ := ih a limited rem rem_le p₂ residual
    have middle := g₃.1 _ (g₂.1 _ hneg)
    let ids := List.range (k - 1)
    let index (j : ℕ) := if j < a then j + 1 else j + 2
    obtain ⟨q, g₄, outs⟩ := batch (raw := raw) p₃ ids (fun j => low r (index j)) 1 0 (by
      intro j hj u keep
      have jk := List.mem_range.mp hj
      by_cases below : j < a
      · have le : j + 1 ≤ a := by omega
        obtain ⟨v, g, h⟩ := binary width u _ _ (keep _ middle) (keep _ (remneg (j + 1) (by omega) le)) true
        refine ⟨v, g, ?_⟩
        convert h using 2 with x
        apply Bool.eq_iff_iff.mpr
        simp only [index, below, ite_true, low, high, rem, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        split <;> omega
      · have above : mid < j + 2 := by dsimp [mid]; omega
        have ix : j + 2 - mid ≤ a := by dsimp [mid, a]; omega
        obtain ⟨v, g, h⟩ := binary width u _ _ (keep _ middle)
          (keep _ (remneg (j + 2 - mid) (by omega) ix)) false
        refine ⟨v, g, ?_⟩
        convert h using 2 with x
        apply Bool.eq_iff_iff.mpr
        simp only [index, below, ite_false, low, high, rem, Bool.false_eq_true,
          Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        split <;> omega)
    have gr := chain (chain (chain g₁ g₂) g₃) g₄
    simp only [ids, List.length_range, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at gr
    refine ⟨q, 1 + z, by omega, allowance gr (by dsimp [a]; omega), ?_⟩
    intro i pos le
    rcases lt_trichotomy i mid with below | rfl | above
    · have ix : i - 1 < k - 1 := by omega
      have eq : index (i - 1) = i := by
        dsimp [index]
        rw [ite_eq_left (by dsimp [mid] at below; omega)]
        omega
      simpa only [eq] using outs (i - 1) (List.mem_range.mpr ix)
    · convert g₄.1 _ middle using 2 with x
      apply Bool.eq_iff_iff.mpr
      simp only [high, low, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    · have ix : i - 2 < k - 1 := by omega
      have eq : index (i - 2) = i := by
        dsimp [index]
        rw [ite_eq_right (by dsimp [mid] at above; omega)]
        omega
      simpa only [eq] using outs (i - 2) (List.mem_range.mpr ix)

end SharpThresholdDecoding

namespace ComplementaryThresholds2174

open GateBank Thresholds

private def changes (k : ℕ) (g : ℕ → Bool) : Finset ℕ :=
  (Finset.range k).filter (fun j => g j ≠ g (j + 1))

private def place (s : Finset ℕ) (x : ℕ) : ℕ :=
  Finset.univ.sup (fun i : Fin s.card => if s.orderEmbOfFin rfl i < x then i.val + 1 else 0)

private theorem place_le (s : Finset ℕ) (x : ℕ) : place s x ≤ s.card := by
  apply Finset.sup_le
  intro i _
  split <;> have := i.isLt <;> omega

private theorem place_at (s : Finset ℕ) (i : Fin s.card) (x : ℕ) :
    i.val + 1 ≤ place s x ↔ s.orderEmbOfFin rfl i < x := by
  classical
  constructor
  · intro large
    by_contra! bad
    have upper : place s x ≤ i.val := by
      apply Finset.sup_le
      intro j _
      split
      · rename_i yes
        have lt := yes.trans_le bad
        have jj : j < i := (s.orderEmbOfFin rfl).lt_iff_lt.mp lt
        omega
      · omega
    omega
  · intro le
    have z := Finset.le_sup (s := Finset.univ)
      (f := fun j : Fin s.card => if s.orderEmbOfFin rfl j < x then j.val + 1 else 0) (Finset.mem_univ i)
    simpa only [place, ite_eq_left le] using z

private theorem place_mono (s : Finset ℕ) : Monotone (place s) := by
  intro a b le
  apply Finset.sup_le
  intro i _
  split
  · rename_i hi
    exact (place_at s i b).mpr (hi.trans_le le)
  · omega

private theorem same_place (k : ℕ) (g : ℕ → Bool) {a b : ℕ} (ab : a ≤ b) (bk : b ≤ k)
    (same : place (changes k g) a = place (changes k g) b) : g a = g b := by
  induction b generalizing a with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases eq : a = b + 1
    · simp [eq]
    have ae : a ≤ b := by omega
    let s := changes k g
    have lo : place s a ≤ place s b := place_mono s ae
    have hi : place s b ≤ place s (b + 1) := place_mono s (Nat.le_succ b)
    have mid : place s a = place s b := by
      change place s a = place s (b + 1) at same
      omega
    apply (ih ae (by omega) mid).trans
    by_contra h
    have mem : b ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
    obtain ⟨i, atB⟩ : ∃ i : Fin s.card, s.orderEmbOfFin rfl i = b :=
      show b ∈ Set.range (s.orderEmbOfFin rfl) by simpa using mem
    have low : place s b < i.val + 1 := lt_of_not_ge (fun large => by
      have q := (place_at s i b).mp large
      omega)
    have high := (place_at s i (b + 1)).mpr (by omega)
    change place s a = place s (b + 1) at same
    omega

theorem build {X : Type} {n : ℕ} (raw : X → List Bool) (width : ∀ x, (raw x).length = n)
    (k b : ℕ) (g : ℕ → Bool) (r : X → ℕ) (bound : ∀ x, r x ≤ k)
    (room : ((Finset.range k).filter (fun j => g j ≠ g (j + 1))).card < 2 ^ b)
    (p : Net n) (zero : p.has raw (fun _ => false)) (one : p.has raw (fun _ => true))
    (threshold : ∀ i, 0 < i → i ≤ k → p.has raw (high r i)) :
    ∃ q z, z ≤ b ∧ Grow raw p q (7 * k + 3) z ∧
      q.has raw (fun x => g (r x)) ∧ q.has raw (fun x => !(g (r x))) := by
  classical
  let s := changes k g
  let rank (x : X) := place s (r x)
  have known (j : ℕ) (pos : 0 < j) (le : j ≤ s.card) : p.has raw (high rank j) := by
    let i : Fin s.card := ⟨j - 1, by omega⟩
    let cut := s.orderEmbOfFin rfl i
    have mem : cut ∈ s := by
      have elem : cut ∈ Set.range (s.orderEmbOfFin rfl) := ⟨i, rfl⟩
      simpa using elem
    have cutLt : cut < k := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
    have eqWire : high rank j = high r (cut + 1) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [high, rank, decide_eq_true_eq]
      have atI := place_at s i (r x)
      have eq : i.val + 1 = j := by dsimp [i]; omega
      rw [eq] at atI
      change j ≤ place s (r x) ↔ cut + 1 ≤ r x
      rw [atI]
      omega
    rw [eqWire]
    exact threshold (cut + 1) (by omega) (by omega)
  obtain ⟨q, z, hz, gq, neg⟩ := SharpThresholdDecoding.decode raw width b s.card room rank
    (fun x => place_le s (r x)) p known
  let label (i : ℕ) := if h : ∃ j, j ≤ k ∧ place s j = i then g h.choose else false
  have label_eq (x : X) : label (rank x) = g (r x) := by
    have hit : ∃ j, j ≤ k ∧ place s j = rank x := ⟨r x, bound x, rfl⟩
    dsimp [label]
    rw [dite_eq_left hit]
    rcases le_total hit.choose (r x) with le | le
    · exact same_place k g le (bound x) hit.choose_spec.2
    · exact (same_place k g le hit.choose_spec.1 hit.choose_spec.2.symm).symm
  let interval (i : Fin (s.card + 1)) (x : X) := high rank i.val x && low rank (i.val + 1) x
  obtain ⟨u, gu, intervals⟩ := batch (raw := raw) q (List.finRange (s.card + 1)) interval 1 0 (by
    intro i _ w keep
    have before : w.has raw (high rank i.val) := by
      by_cases h : i.val = 0
      · convert keep _ (gq.1 _ one) using 2 with x
        simp [high, h]
      · exact keep _ (gq.1 _ (known i.val (by omega) (by have := i.isLt; omega)))
    have after : w.has raw (low rank (i.val + 1)) := by
      by_cases h : i.val = s.card
      · convert keep _ (gq.1 _ one) using 2 with x
        have capRank : rank x ≤ s.card := place_le s (r x)
        simp [low, h, capRank]
      · exact keep _ (neg (i.val + 1) (by omega) (by have := i.isLt; omega))
    obtain ⟨v, gv, hv⟩ := binary width w _ _ before after true
    exact ⟨v, gv, by simpa [interval] using hv⟩)
  let ids (value : Bool) := (List.finRange (s.card + 1)).filter (fun i => label i.val == value)
  have select (value : Bool) (x : X) : (ids value).any (fun i => interval i x) = decide (g (r x) = value) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, ids, List.mem_filter, List.mem_finRange, true_and,
      beq_iff_eq, interval, Bool.and_eq_true, high, low, decide_eq_true_eq]
    constructor
    · rintro ⟨i, mark, lo, hi⟩
      have eq : i.val = rank x := by omega
      rwa [eq, label_eq] at mark
    · intro hit
      have capRank : rank x ≤ s.card := place_le s (r x)
      refine ⟨⟨rank x, by omega⟩, ?_, le_rfl, Nat.lt_succ_self _⟩
      exact (label_eq x).trans hit
  obtain ⟨v, gv, yes⟩ := anyList width u (gu.1 _ (gq.1 _ zero)) (ids true) interval
    (fun i hi => intervals i (List.mem_filter.mp hi).1)
  obtain ⟨w, gw, no⟩ := anyList width v (gv.1 _ (gu.1 _ (gq.1 _ zero))) (ids false) interval
    (fun i hi => gv.1 _ (intervals i (List.mem_filter.mp hi).1))
  have cap (val : Bool) : (ids val).length ≤ s.card + 1 := by
    simpa [ids] using List.length_filter_le (p := fun i : Fin (s.card + 1) => label i.val == val)
      (List.finRange (s.card + 1))
  have size : s.card ≤ k := (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
  have full := chain (chain (chain gq gu) gv) gw
  simp only [List.length_finRange, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at full
  refine ⟨w, z, hz, allowance full (by have := cap true; have := cap false; omega), ?_, ?_⟩
  · convert gw.1 _ yes using 2 with x
    rw [select]
    cases g (r x) <;> decide
  · convert no using 2 with x
    rw [select]
    cases g (r x) <;> decide

end ComplementaryThresholds2174

namespace IntersectionThresholds2174

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open GateBank Thresholds
open WireEval (getD_run run)

private abbrev Address (k : ℕ) := (Fin k → Bool) × (Fin k → Bool)

private def raw {k : ℕ} (xy : Address k) : List Bool := List.ofFn xy.1 ++ List.ofFn xy.2

private theorem width {k : ℕ} (xy : Address k) : (raw xy).length = 2 * k := by
  simp [raw, two_mul]

private def matchSet {k : ℕ} (xy : Address k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => xy.1 i = true ∧ xy.2 i = true)

private def initial (n : ℕ) : Net n where
  gates := [⟨.or, []⟩, ⟨.and, []⟩]
  fan := by simp [FanInTwo]
  back := by
    intro j hj i hi
    have : j < 2 := by simpa using hj
    interval_cases j <;> simp at hi

private theorem constants (k : ℕ) (b : Bool) : (initial (2 * k)).has raw (fun _ : Address k => b) := by
  have wires (xy : Address k) : run (initial (2 * k)).gates (raw xy) = raw xy ++ [false, true] := by
    simp [run, initial, GateOp.eval, List.append_assoc]
  cases b
  · refine ⟨2 * k, by simp [initial], fun xy => ?_⟩
    rw [wires, List.getD_append_right _ _ _ _ (by simp [width])]
    simp [width]
  · refine ⟨2 * k + 1, by simp [initial], fun xy => ?_⟩
    rw [wires, List.getD_append_right _ _ _ _ (by simp [width])]
    simp [width]

private theorem left_input {k : ℕ} (p : Net (2 * k)) (i : Fin k) :
    p.has raw (fun xy => xy.1 i) := by
  refine ⟨i.val, by have := i.isLt; omega, fun xy => ?_⟩
  rw [getD_run _ _ _ (by rw [width]; have := i.isLt; omega)]
  unfold raw
  rw [List.getD_append _ _ _ _ (by simpa using i.isLt)]
  simp [List.getD_eq_getElem?_getD, i.isLt]

private theorem right_input {k : ℕ} (p : Net (2 * k)) (i : Fin k) :
    p.has raw (fun xy => xy.2 i) := by
  refine ⟨k + i.val, by have := i.isLt; omega, fun xy => ?_⟩
  rw [getD_run _ _ _ (by rw [width]; have := i.isLt; omega)]
  unfold raw
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, i.isLt]

private def prefixWeight {k : ℕ} (l : ℕ) (xy : Address k) : ℕ :=
  ((matchSet xy).filter (fun i => i.val < l)).card

private theorem prefixWeight_step {k l : ℕ} (hl : l < k) (xy : Address k) :
    prefixWeight (l + 1) xy = prefixWeight l xy + if (⟨l, hl⟩ : Fin k) ∈ matchSet xy then 1 else 0 := by
  let j : Fin k := ⟨l, hl⟩
  change prefixWeight (l + 1) xy = prefixWeight l xy + if j ∈ matchSet xy then 1 else 0
  have index (i : Fin k) : i.val = l ↔ i = j := @Fin.val_inj k i j
  by_cases hj : j ∈ matchSet xy
  · have eq : (matchSet xy).filter (fun i => i.val < l + 1) =
        insert j ((matchSet xy).filter (fun i => i.val < l)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert, ← index]
      constructor
      · rintro ⟨hi, hi'⟩
        by_cases eq : i.val = l
        · exact Or.inl eq
        · exact Or.inr ⟨hi, by omega⟩
      · rintro (eq | ⟨hi, hi'⟩)
        · exact ⟨((index i).mp eq).symm ▸ hj, by omega⟩
        · exact ⟨hi, by omega⟩
    unfold prefixWeight
    rw [eq, Finset.card_insert_of_notMem (by simp [j]), ite_eq_left hj]
  · have eq : (matchSet xy).filter (fun i => i.val < l + 1) = (matchSet xy).filter (fun i => i.val < l) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hi'⟩
        have neq : i.val ≠ l := fun eq => hj (((index i).mp eq) ▸ hi)
        exact ⟨hi, by omega⟩
      · rintro ⟨hi, hi'⟩
        exact ⟨hi, by omega⟩
    unfold prefixWeight
    rw [eq, ite_eq_right hj, Nat.add_zero]

private theorem thresholds {k : ℕ} (l : ℕ) (hl : l ≤ k) (p : Net (2 * k))
    (zero : p.has (raw (k := k)) (fun _ => false)) (one : p.has (raw (k := k)) (fun _ => true))
    (bits : ∀ i : Fin k, p.has raw (fun xy => decide (i ∈ matchSet xy))) :
    ∃ q, Grow (raw (k := k)) p q (2 * k * l) 0 ∧
      ∀ i ≤ k, q.has (raw (k := k)) (high (prefixWeight (k := k) l) i) := by
  induction l with
  | zero =>
    refine ⟨p, by simpa using start raw p, fun i _ => ?_⟩
    cases i with
    | zero => convert one using 2 with xy; simp [high]
    | succ i => convert zero using 2 with xy; simp [high, prefixWeight]
  | succ l ih =>
    have before : l < k := by omega
    obtain ⟨q, gq, old⟩ := ih (by omega)
    let j : Fin k := ⟨l, before⟩
    obtain ⟨v, gv, ready⟩ := batch (raw := raw (k := k)) q (List.range k)
      (fun i => high (prefixWeight (k := k) (l + 1)) (i + 1)) 2 0 (by
      intro i hi u keep
      have ix := List.mem_range.mp hi
      obtain ⟨w, gw, wa⟩ := binary width u _ _ (keep _ (gq.1 _ (bits j))) (keep _ (old i (by omega))) true
      obtain ⟨v, gv, wb⟩ := binary width w _ _ wa (gw.1 _ (keep _ (old (i + 1) ix))) false
      refine ⟨v, chain gw gv, ?_⟩
      convert wb using 2 with xy
      apply Bool.eq_iff_iff.mpr
      simp only [high, prefixWeight_step before, decide_eq_true_eq, ite_true, ite_false,
        Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true]
      change (i + 1 ≤ prefixWeight l xy + if j ∈ matchSet xy then 1 else 0) ↔ _
      by_cases hj : j ∈ matchSet xy <;> simp only [hj, ite_true, ite_false, true_and, false_and, false_or] <;> omega)
    refine ⟨v, ?_, fun i hi => ?_⟩
    · have hg := chain gq gv
      simpa [Nat.mul_succ, Nat.mul_comm k 2] using hg
    · cases i with
      | zero => convert gv.1 _ (gq.1 _ one) using 2 with xy; simp [high]
      | succ i => exact ready i (List.mem_range.mpr (by omega))

theorem upper (k b : ℕ) (g : ℕ → Bool)
    (runs : ((Finset.range k).filter (fun j => g j ≠ g (j + 1))).card < 2 ^ b) :
    ∃ (C : Circuit) (u v : ℕ), FanInTwo C ∧ NestedCover.ReadsBack (2 * k) C ∧
      PEqualNP.NotBracket.notCount C ≤ b ∧ u < 2 * k + C.size ∧ v < 2 * k + C.size ∧
      C.size ≤ 8 * (k + 1)^2 ∧ ∀ x y : Fin k → Bool,
        let w := C.wires (List.ofFn x ++ List.ofFn y)
        let r := (Finset.univ.filter (fun i => x i = true ∧ y i = true)).card
        (w.getD u false, w.getD v false) = (g r, !(g r)) := by
  classical
  let p := initial (2 * k)
  obtain ⟨q, gq, bits⟩ := batch (raw := raw (k := k)) p (List.finRange k)
    (fun i xy => decide (i ∈ matchSet xy)) 1 0 (by
    intro i _ w _
    obtain ⟨v, gv, h⟩ := binary width w _ _ (left_input w i) (right_input w i) true
    refine ⟨v, gv, ?_⟩
    convert h using 2 with xy
    simp [matchSet, Bool.and_eq_true])
  have zq := gq.1 _ (constants k false)
  have oq := gq.1 _ (constants k true)
  obtain ⟨v, gv, full⟩ := thresholds k le_rfl q zq oq (fun i => bits i (List.mem_finRange i))
  let rank (xy : Address k) := (matchSet xy).card
  have eqRank : prefixWeight (k := k) k = rank := by
    funext xy
    change ((matchSet xy).filter (fun i => i.val < k)).card = (matchSet xy).card
    rw [Finset.filter_eq_self.mpr (fun i _ => i.isLt)]
  have hfull (i : ℕ) (_ : 0 < i) (hi : i ≤ k) : v.has (raw (k := k)) (high rank i) := by
    rw [← eqRank]
    exact full i hi
  have bound (xy : Address k) : rank xy ≤ k := by simpa [rank] using Finset.card_le_univ (matchSet xy)
  obtain ⟨w, z, hz, gw, h_yes, h_no⟩ := ComplementaryThresholds2174.build raw width k b g rank bound runs v
    (gv.1 _ zq) (gv.1 _ oq) hfull
  obtain ⟨u, hu, yes⟩ := h_yes
  obtain ⟨v', hv, no⟩ := h_no
  let C : Circuit := ⟨w.gates, 0⟩
  refine ⟨C, u, v', w.fan, w.readsBack, ?_, hu, hv, ?_, ?_⟩
  · change w.cost ≤ b
    rw [gw.2.2, gv.2.2, gq.2.2]
    simpa [p, initial, Net.cost, PEqualNP.NotBracket.notCount] using hz
  · have big := (chain (chain gq gv) gw).2.1
    simp only [List.length_finRange, Nat.mul_one, p, initial, List.length_cons,
      List.length_nil] at big
    change w.gates.length ≤ _
    nlinarith
  · intro x y
    exact Prod.ext (yes (x, y)) (no (x, y))

end IntersectionThresholds2174

end PEqualNP.Outside.L_lib_2174_aux

open PEqualNP.Outside.L_lib_2174_aux

theorem PEqualNP.Outside.L_lib_2174 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k b : Nat) (f : Nat → Bool) (weight : Nat → Nat),
  let V := Fin k → Bool
  let rank := fun x y : V => (Finset.univ.filter
    (fun i : Fin k => x i = true ∧ y i = true)).card
  let legal := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k) C ∧
    PEqualNP.NotBracket.notCount C ≤ b ∧ u < 2*k+C.size ∧ v < 2*k+C.size
  let taps := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) (x y : V) =>
    let ws := C.wires (List.ofFn x ++ List.ofFn y)
    (ws.getD u false, ws.getD v false)
  let loss := fun C u v => Finset.univ.sum (fun x : V => Finset.univ.sum (fun y : V =>
    let j := rank x y
    if taps C u v x y = (f j, !(f j)) then 0 else weight j))
  let runsOK := fun g : Nat → Bool =>
    ((Finset.range k).filter (fun j => g j ≠ g (j+1))).card < 2^b
  let cost := fun g : Nat → Bool => (Finset.range (k+1)).sum (fun j =>
    if g j = f j then 0 else (k.choose j)*3^(k-j)*weight j)
  (∀ C u v, legal C u v → ∃ g, runsOK g ∧ cost g ≤ loss C u v) ∧
  (∀ g, runsOK g → ∃ C u v, legal C u v ∧ C.size ≤ 8*(k+1)^2 ∧
    ∀ x y, taps C u v x y = (g (rank x y), !(g (rank x y))))) := by
  intro k b f weight
  dsimp only
  have switches_eq (g : Nat → Bool) :
      @Finset.filter Nat (fun j => g j ≠ g (j + 1)) (fun _ => Classical.propDecidable _) (Finset.range k) =
        (Finset.range k).filter (fun j => g j ≠ g (j + 1)) :=
    congrArg (fun d : DecidablePred (fun j : Nat => g j ≠ g (j + 1)) =>
      @Finset.filter Nat (fun j => g j ≠ g (j + 1)) d (Finset.range k)) (Subsingleton.elim _ _)
  have rank_eq (x y : Fin k → Bool) :
      @Finset.filter (Fin k) (fun i => x i = true ∧ y i = true) (fun _ => Classical.propDecidable _) Finset.univ =
        Finset.univ.filter (fun i => x i = true ∧ y i = true) :=
    congrArg (fun d : DecidablePred (fun i : Fin k => x i = true ∧ y i = true) =>
      @Finset.filter (Fin k) (fun i => x i = true ∧ y i = true) d Finset.univ) (Subsingleton.elim _ _)
  have univ_eq (a b : Fintype (Fin k → Bool)) : @Finset.univ _ a = @Finset.univ _ b := by
    ext i
    exact Iff.intro (fun _ => @Finset.mem_univ _ b i) (fun _ => @Finset.mem_univ _ a i)
  have decide_ite (p : Prop) (inst : Decidable p) (x y : Nat) :
      @ite Nat p inst x y = @ite Nat p (Classical.propDecidable p) x y :=
    congrArg (fun d => @ite Nat p d x y) (Subsingleton.elim _ _)
  have cost_eq (g : Nat → Bool) :
      (∑ j ∈ Finset.range (k + 1),
        @ite Nat (g j = f j) (Classical.propDecidable _) 0 (k.choose j * 3 ^ (k - j) * weight j)) =
        WeightedIntersectionLower2174.cost k f g weight := by
    unfold WeightedIntersectionLower2174.cost
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : g j = f j <;> simp [h]
  constructor
  · intro C u v legal
    obtain ⟨g, hg, hloss⟩ := WeightedIntersectionLower2174.lower k b f weight C u v legal.1 legal.2.2.1
    refine ⟨g, ?_, ?_⟩
    · rw [switches_eq]
      exact hg
    · rw [cost_eq]
      simp only [rank_eq, decide_ite]
      simp only [WeightedIntersectionLower2174.loss, WeightedIntersectionLower2174.taps,
        WeightedIntersectionLower2174.rank, decide_ite] at hloss
      convert hloss using 1
      apply Finset.sum_congr (univ_eq _ _)
      intro x _
      apply Finset.sum_congr (univ_eq _ _)
      intro y _
      split
      · rename_i h
        first | rw [ite_eq_left h] | (simp at h; simp [*])
      · rename_i h
        first
        | rw [ite_eq_right h]
        | simp at h ⊢
          intro hu hv
          have noComplement : ∀ b : Bool, b ≠ !b := by decide
          exact (noComplement _ ((h hu).symm.trans hv)).elim
  · intro g hg
    rw [switches_eq] at hg
    obtain ⟨C, u, v, fan, back, budget, hu, hv, size, taps⟩ := IntersectionThresholds2174.upper k b g hg
    refine ⟨C, u, v, ⟨fan, back, budget, hu, hv⟩, size, ?_⟩
    intro x y
    rw [rank_eq]
    exact taps x y
