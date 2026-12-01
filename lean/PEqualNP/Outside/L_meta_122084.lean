import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_122084.SmallBody

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fromWords (ws : List ℕ) : ℕ := ws.foldl (fun a w => (a <<< 64) + w) 0

abbrev Wire := Bool × ℕ
def zero : Wire := (false,0)
def flip (a : Wire) : Wire := (!a.1,a.2)
def combine (d a b : ℕ) : ℕ :=
  match d with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)
def opIndex (a b : Bool) : ℕ :=
  if a then (if b then 1 else 3) else (if b then 2 else 0)
def meet (a b : Wire) : Wire := (a.1 && b.1,combine (opIndex a.1 b.1) a.2 b.2)
def join (a b : Wire) : Wire := flip (meet (flip a) (flip b))
def read (j : ℕ) (a : Wire) : Bool := a.1 != a.2.testBit j
lemma read_zero (j : ℕ) : read j zero=false := by simp [read,zero]
lemma read_flip (j : ℕ) (a : Wire) : read j (flip a)=!(read j a) := by
  cases a with | mk s a => cases s <;> cases h : a.testBit j <;> simp [read,flip,h]
lemma read_meet (j : ℕ) (a b : Wire) : read j (meet a b) = (read j a && read j b) := by
  obtain ⟨s,a⟩ := a;obtain ⟨t,b⟩ := b
  cases s <;> cases t <;> cases h : a.testBit j <;> cases g : b.testBit j <;>
    simp [read,meet,combine,opIndex,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,h,g]
lemma read_join (j : ℕ) (a b : Wire) : read j (join a b) = (read j a || read j b) := by
  simp only [join,read_flip,read_meet];cases read j a <;> cases read j b <;> rfl

def gate (w : List Wire) (g : Gate) : Wire :=
  let arg := fun i => w.getD i zero
  match g.op,g.inputs with
  | .not, xs => flip (arg (xs.headD w.length))
  | .and, [] => flip zero
  | .or, [] => zero
  | .and, [i] | .or, [i] => arg i
  | .and, i::j::_ => meet (arg i) (arg j)
  | .or, i::j::_ => join (arg i) (arg j)
  | _,_ => zero
def execute (gs : List Gate) (w : List Wire) : List Wire :=
  gs.foldl (fun w g => w++[gate w g]) w
def boolRun (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma read_get (j : ℕ) (w : List Wire) (i : ℕ) :
    (w.map (read j)).getD i false = read j (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases h : w[i]? with
  | none => exact (read_zero j).symm
  | some a => rfl
lemma gate_read (w : List Wire) (g : Gate) (legal : g.op ∈ ({.and,.or,.not} : Set GateOp) ∧ g.inputs.length ≤ 2) (j : ℕ) :
    read j (gate w g) = g.op.eval (g.inputs.map fun i => (w.map (read j)).getD i false) := by
  simp_rw [read_get]
  obtain ⟨op,xs⟩ := g
  obtain ⟨ops,len⟩ := legal
  change op ∈ ({.and,.or,.not} : Set GateOp) at ops
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops
  rcases ops with rfl|rfl|rfl <;>
    rcases xs with _|⟨i,_|⟨k,_|⟨h,rest⟩⟩⟩ <;>
    simp_all [gate,GateOp.eval,read_flip,read_meet,read_join,read_get,read_zero,List.getD_eq_default]
lemma execute_read (j : ℕ) (gs : List Gate) (w : List Wire) (legal : ∀ g ∈ gs,
    g.op ∈ ({.and,.or,.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (execute gs w).map (read j) = boolRun gs (w.map (read j)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gate w g])).map (read j) = boolRun gs (_++[_])
    rw [ih _ (fun v hv => legal v (.tail _ hv))]
    simp [gate_read w g (legal g List.mem_cons_self) j]

def counted (g : Gate) : Bool := match g.op with | .not => false | _ => true
def reps (w : List Wire) := w.map Prod.snd
def simple (w : List Wire) (z : ℕ) := z=0 ∨ z∈reps w
def priced (w : List Wire) (paid : Bool) (z : ℕ) := simple w z ∨
    (paid = true ∧ ∃ d < 4, ∃ a ∈ reps w, ∃ b ∈ reps w, a≠0 ∧ b≠0 ∧ a≠b ∧ z=combine d a b)
lemma get_simple (w : List Wire) (i : ℕ) : simple w (w.getD i zero).2 := by
  simp only [List.getD_eq_getElem?_getD]
  cases eq : w[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (List.mem_map.mpr ⟨a,List.mem_of_getElem? eq,rfl⟩)
lemma combine_eq_cases (d a b : ℕ) (hd : d<4) (h : a=0 ∨ b=0 ∨ a=b) :
    combine d a b=0 ∨ combine d a b=a ∨ combine d a b=b := by
  rcases h with h|h|h <;> subst_vars <;> interval_cases d <;> simp [combine]
lemma made (w : List Wire) (d : ℕ) (a b : Wire) (hd : d<4) (pa : simple w a.2) (pb : simple w b.2) :
    priced w true (combine d a.2 b.2) := by
  by_cases h : a.2=0 ∨ b.2=0 ∨ a.2=b.2
  · rcases combine_eq_cases _ _ _ hd h with e|e|e
    · exact Or.inl (Or.inl e)
    · apply Or.inl; rw [e]; exact pa
    · apply Or.inl; rw [e]; exact pb
  · push Not at h
    exact Or.inr ⟨rfl,d,hd,a.2,pa.resolve_left h.1,b.2,pb.resolve_left h.2.1,h.1,h.2.1,h.2.2,rfl⟩
lemma op_lt (s t : Bool) : opIndex s t < 4 := by cases s <;> cases t <;> decide
lemma gate_priced (w : List Wire) (g : Gate) : priced w (counted g) (gate w g).2 := by
  obtain ⟨op,xs⟩ := g
  cases op with
  | and =>
    rcases xs with _|⟨i,_|⟨j,t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made w _ _ _ (op_lt _ _) (get_simple w i) (get_simple w j)
  | or =>
    rcases xs with _|⟨i,_|⟨j,t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made w _ _ _ (op_lt _ _) (get_simple w i) (get_simple w j)
  | mod _ | maj => exact Or.inl (Or.inl rfl)
  | _ => exact Or.inl (get_simple w _)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Good (m a : ℕ) := ∀ i<m, a.testBit i ≠ a.testBit (m+i)

def Live (m : ℕ) : ℕ → Finset ℕ → Prop
  | 0, S => ∃ a, S = {a} ∧ Good m a ∧ a ≠ 0
  | k+1, S => ∃ (U : Finset ℕ) (a b d : ℕ),
      S = insert a (insert b U) ∧
      d < 4 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      combine d a b ∉ insert a (insert b U) ∧
      Live m k (insert (combine d a b) U)

namespace Live

lemma done {m a : ℕ} (hg : Good m a) (nonzero : a ≠ 0) : Live m 0 {a} := by
  rw [Live]
  exact ⟨a, rfl, hg, nonzero⟩

lemma step {m k : ℕ} {U : Finset ℕ} {a b d : ℕ}
    (hd : d < 4) (ha : a ≠ 0) (hb : b ≠ 0) (diff : a ≠ b)
    (fresh : combine d a b ∉ insert a (insert b U))
    (next : Live m k (insert (combine d a b) U)) :
    Live m (k+1) (insert a (insert b U)) := by
  rw [Live]
  exact ⟨U, a, b, d, rfl, hd, ha, hb, diff, fresh, next⟩

end Live

lemma liveNonzero {m k S} (h : Live m k S) : ∀ a∈S,a≠0 := by
  induction k generalizing S with
  | zero =>
    rw [Live] at h
    obtain ⟨a, rfl, _, hn⟩ := h
    simpa using hn
  | succ k ih =>
    rw [Live] at h
    obtain ⟨U, a, b, d, rfl, _, ha, hb, _, _, tail⟩ := h
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hb
    exact ih tail x (Finset.mem_insert_of_mem hx)
lemma liveSize {m k S} (h : Live m k S) : S.card≤k+1 := by
  induction k generalizing S with
  | zero =>
    rw [Live] at h
    obtain ⟨a, rfl, _, _⟩ := h
    simp
  | succ k ih =>
    rw [Live] at h
    obtain ⟨U, a, b, d, rfl, _, _, _, _, fresh, tail⟩ := h
    have bound := ih tail
    have z : combine d a b ∉ U := fun m => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
    rw [Finset.card_insert_of_notMem z] at bound
    have u := Finset.card_insert_le a (insert b U)
    have v := Finset.card_insert_le b U
    omega
lemma combine_congr_bits (d a b i j : ℕ) (p : a.testBit i=a.testBit j) (q : b.testBit i=b.testBit j) :
    (combine d a b).testBit i=(combine d a b).testBit j := by
  rcases d with _|(_|(_|d)) <;> simp [combine,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,p,q]
lemma liveSeparates {m k S} (h : Live m k S) (i : ℕ) (hi : i<m) :
    ∃ a∈S,a.testBit i≠a.testBit (m+i) := by
  induction k generalizing S with
  | zero =>
    rw [Live] at h
    obtain ⟨a, rfl, hg, _⟩ := h
    exact ⟨a, Finset.mem_singleton_self a, hg i hi⟩
  | succ k ih =>
    rw [Live] at h
    obtain ⟨U, a, b, d, rfl, _, _, _, _, _, tail⟩ := h
    obtain ⟨x,hx,dist⟩ := ih tail
    rcases Finset.mem_insert.mp hx with rfl|hx
    · by_cases v : a.testBit i=a.testBit (m+i)
      · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),fun u => dist (combine_congr_bits _ _ _ _ _ v u)⟩
      · exact ⟨a,Finset.mem_insert_self _ _,v⟩
    · exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),dist⟩

lemma pull {m k S w z p} (h : Live m k S) (op : priced w p z)
    (sub : ∀ a∈S, a∈reps w ++ [z]) :
    ∃ l T, l ≤ k + p.toNat ∧ Live m l T ∧ ∀ a∈T, a∈reps w := by
  by_cases needed : z∈S
  · by_cases available : z∈reps w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      rcases (by simpa using sub a ha : a∈reps w ∨ a=z) with old|rfl
      · exact old
      · exact available
    · rcases op with easy|⟨rfl,d,hd,a,xa,b,xb,na,nb,ab,rfl⟩
      · rcases easy with e|e
        · exact ((liveNonzero h z needed) e).elim
        · exact (available e).elim
      · let g := combine d a b
        let U := S.erase g
        have tail : Live m k (insert g U) := by change Live m k (insert g (S.erase g)); rw [Finset.insert_erase (show g∈S from needed)]; exact h
        have old (x : ℕ) (hx : x∈U) : x∈reps w := by
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
          have h' : x∈reps w ∨ x=g := by simpa using sub x mem
          exact h'.resolve_right ne
        have fresh : g ∉ insert a (insert b U) := by
          intro eq
          rcases Finset.mem_insert.mp eq with e|h'
          · exact available (show g∈reps w by rw [e];exact xa)
          rcases Finset.mem_insert.mp h' with e|u
          · exact available (show g∈reps w by rw [e];exact xb)
          · exact available (old _ u)
        refine ⟨k+1,insert a (insert b U),by simp,Live.step hd na nb ab fresh tail,?_⟩
        simpa using And.intro xa (And.intro xb old)
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have ne : a≠z := fun e => needed (e ▸ ha)
    simpa [ne] using sub a ha

lemma extract {m out} (hg : Good m out) (hn : out≠0) (gs : List Gate) (w : List Wire)
    (found : out∈reps (execute gs w)) :
    ∃ k S, k≤gs.countP counted ∧ Live m k S ∧ ∀ a∈S, a∈reps w := by
  induction gs generalizing w with
  | nil => exact ⟨0,{out},by simp,Live.done hg hn,by simpa [execute] using found⟩
  | cons g gs ih =>
    obtain ⟨k,S,lim,h,sub⟩ := ih (w++[gate w g]) found
    have sub' : ∀ a∈S,a∈reps w ++ [(gate w g).2] := by simpa [reps] using sub
    obtain ⟨l,T,cost,ht,raw⟩ := pull h (gate_priced w g) sub'
    refine ⟨l,T,?_,ht,raw⟩
    cases e : counted g <;> simp [e,Bool.toNat] at cost ⊢ <;> omega

def separation (m a : ℕ) := a ^^^ (a >>> m)
def cover (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::t => separation m a ||| cover m t
def full (m : ℕ) := (1 <<< m)-1
def enough (m c : ℕ) := (c &&& full m) == full m
lemma coverBit (m i : ℕ) (v : List ℕ) : (cover m v).testBit i=true ↔
    ∃ a∈v,a.testBit i≠a.testBit (m+i) := by
  induction v with
  | nil => simp [cover]
  | cons a t ih =>
    simp only [cover,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons,separation,Nat.testBit_xor,Nat.testBit_shiftRight]
    cases v1 : a.testBit i <;> cases v2 : a.testBit (m+i) <;> simp [v1,v2] <;> aesop
lemma enoughLive {m k S} (h : Live m k S) (v : List ℕ) (rep : v.toFinset=S) : enough m (cover m v)=true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have bit : (full m).testBit i=decide (i<m) := by simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
  by_cases hi : i<m
  · have ⟨x,hx,good⟩ := liveSeparates h i hi
    have xc : x∈v := List.mem_toFinset.mp (rep ▸ hx)
    have mark := (coverBit m i v).2 ⟨x,xc,good⟩
    simp [mark,bit,hi]
  · simp [bit,hi]

def save (keep : Bool) (a : ℕ) (rest : List ℕ) := if keep then a::rest else rest
def without (v : List ℕ) (a b : ℕ) := v.filter (fun x => x != a && x != b)
def optionStep (m fuel : ℕ) (go : List ℕ → Bool) (rest : List ℕ) (n cv a b z : ℕ) (ka kb : Bool) : Bool :=
  let len := 1+n+ka.toNat+kb.toNat
  len ≤ fuel+1 && enough m (((separation m z ||| cv) ||| (if ka then separation m a else 0)) |||
    (if kb then separation m b else 0)) && go (z::save ka a (save kb b rest))
def gateStep (m fuel : ℕ) (go : List ℕ → Bool) (v rest : List ℕ) (n cv a b z : ℕ) : Bool :=
  z != 0 && !(v.contains z) &&
  (optionStep m fuel go rest n cv a b z false false || optionStep m fuel go rest n cv a b z true false ||
   optionStep m fuel go rest n cv a b z false true || optionStep m fuel go rest n cv a b z true true)
def pairStep (m fuel : ℕ) (go : List ℕ → Bool) (v : List ℕ) (a b : ℕ) : Bool :=
  if a<b then
    let rest := without v a b
    let check := gateStep m fuel go v rest rest.length (cover m rest) a b
    check (a &&& b) || check (a ||| b) || check (a ^^^ (a &&& b)) || check (b ^^^ (a &&& b))
  else false
def anyGate (m fuel : ℕ) (go : List ℕ → Bool) (v : List ℕ) : Bool :=
  v.any (fun a => v.any (fun b => pairStep m fuel go v a b))
def terminal (m : ℕ) (v : List ℕ) := v.any (fun a => enough m (separation m a))
def search (m : ℕ) : ℕ → List ℕ → Bool
  | 0, v => terminal m v
  | fuel+1, v => terminal m v || anyGate m fuel (search m fuel) v

lemma surface (m a i : ℕ) : (separation m a).testBit i=true ↔ a.testBit i≠a.testBit (m+i) := by
  simp only [separation,Nat.testBit_xor,Nat.testBit_shiftRight]
  cases a.testBit i <;> cases a.testBit (m+i) <;> decide
lemma ends {m a} (h : Good m a) (v : List ℕ) (mem : a∈v) : terminal m v=true := by
  apply List.any_eq_true.mpr;refine ⟨a,mem,?_⟩
  apply beq_iff_eq.mpr;apply Nat.eq_of_testBit_eq;intro i;rw [Nat.testBit_and]
  have e : (full m).testBit i=decide (i<m) := by simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
  by_cases l : i<m
  · simp [e,l,(surface _ _ _).2 (h i l)]
  · simp [e,l]
lemma option_ok {m fuel go rest a b z ka kb} (lim : (z::save ka a (save kb b rest)).length≤fuel+1)
    (cov : enough m (cover m (z::save ka a (save kb b rest)))=true)
    (next : go (z::save ka a (save kb b rest))=true) :
    optionStep m fuel go rest rest.length (cover m rest) a b z ka kb=true := by
  have size : 1+rest.length+ka.toNat+kb.toNat≤fuel+1 := by
    cases ka <;> cases kb <;> simp [save,Bool.toNat] at lim ⊢ <;> omega
  have eq : enough m (((separation m z ||| cover m rest) ||| (if ka then separation m a else 0)) ||| (if kb then separation m b else 0))=true := by
    cases ka <;> cases kb <;> simpa [save,cover,Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
  simp [optionStep,size,eq,next]
lemma gate_ok {m fuel go v rest n cv a b z ka kb} (nz : z≠0) (fresh : z∉v)
    (which : optionStep m fuel go rest n cv a b z ka kb=true) :
    gateStep m fuel go v rest n cv a b z=true := by
  cases ka <;> cases kb <;> simp [gateStep,nz,fresh,which]
lemma pair_ok {m fuel go v a b d} (ordered : a<b) (hd : d<4)
    (step : let rest := without v a b;gateStep m fuel go v rest rest.length (cover m rest) a b (combine d a b)=true) :
    pairStep m fuel go v a b=true := by
  interval_cases d <;> simp only [combine] at step <;> simp [pairStep,ordered,step]
lemma swapOp (d a b : ℕ) (hd : d<4) : ∃ e<4,combine d a b=combine e b a := by
  interval_cases d
  · exact ⟨0,by decide,Nat.and_comm a b⟩
  · exact ⟨1,by decide,Nat.or_comm a b⟩
  · exact ⟨3,by decide,by simp [combine,Nat.and_comm]⟩
  · exact ⟨2,by decide,by simp [combine,Nat.and_comm]⟩
lemma listNext {v : List ℕ} {a b z : ℕ} {U : Finset ℕ} (rep : v.toFinset=insert a (insert b U))
    (ab : a≠b) (fz : z∉insert a (insert b U)) (nd : v.Nodup) :
    let rest := without v a b
    let next := z::save (decide (a∈U)) a (save (decide (b∈U)) b rest)
    next.toFinset=insert z U ∧ next.Nodup := by
  dsimp only
  have mem (x : ℕ) : x∈without v a b ↔ x∈U ∧ x≠a ∧ x≠b := by
    simp only [without,List.mem_filter,Bool.and_eq_true,bne_iff_ne]
    have e : x∈v ↔ x=a ∨ x=b ∨ x∈U := by rw [← List.mem_toFinset,rep];simp
    tauto
  have nr := nd.filter (fun x => x != a && x != b)
  change (without v a b).Nodup at nr
  have md (x : ℕ) : (x∈save (decide (a∈U)) a (save (decide (b∈U)) b (without v a b))) ↔ x∈U := by
    by_cases xa : x=a
    · subst x; by_cases ka : a∈U <;> by_cases kb : b∈U <;> simp [save,ka,kb,mem,ab]
    by_cases xb : x=b
    · subst x; by_cases ka : a∈U <;> by_cases kb : b∈U <;> simp [save,ka,kb,mem,Ne.symm ab]
    by_cases ka : a∈U <;> by_cases kb : b∈U <;> simp [save,ka,kb,mem,xa,xb]
  constructor
  · ext x;simp [md]
  · simp only [List.nodup_cons,md]
    refine ⟨fun m => fz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m)),?_⟩
    have an : a∉without v a b := fun x => (mem _).1 x |>.2.1 rfl
    have bn : b∉without v a b := fun x => (mem _).1 x |>.2.2 rfl
    by_cases ka : a∈U <;> by_cases kb : b∈U <;> simp [save,ka,kb,nr,ab,an,bn]
lemma orderedStep {m fuel n U a b d v} {go : List ℕ→Bool} (hd : d<4)
    (lt : a<b) (nz : combine d a b≠0) (fresh : combine d a b∉insert a (insert b U))
    (rep : List.toFinset v=insert a (insert b U)) (nd : v.Nodup) (lim : n≤fuel)
    (tail : Live m n (insert (combine d a b) U))
    (nextOK : ∀ v : List ℕ, v.toFinset=insert (combine d a b) U → v.Nodup → go v=true) :
    pairStep m fuel go v a b=true := by
  let z := combine d a b
  let rest := without v a b
  let next := z::save (decide (a∈U)) a (save (decide (b∈U)) b rest)
  obtain ⟨r,nu⟩ := listNext (z:=z) rep (Nat.ne_of_lt lt) fresh nd
  have small := liveSize tail
  change (insert z U).card≤n+1 at small
  have length : next.length=(insert z U).card := by rw [←r,List.toFinset_card_of_nodup nu]
  have bound : next.length≤fuel+1 := by omega
  have coverOK := enoughLive tail next r
  have ok := option_ok bound coverOK (nextOK next r nu)
  apply pair_ok lt hd
  exact gate_ok nz (fun h => fresh (rep ▸ List.mem_toFinset.mpr h)) ok
lemma transition {m fuel n U a b d v} {go : List ℕ→Bool} (hd : d<4)
    (ab : a≠b) (fresh : combine d a b∉insert a (insert b U))
    (rep : List.toFinset v=insert a (insert b U)) (nd : v.Nodup) (lim : n≤fuel)
    (tail : Live m n (insert (combine d a b) U))
    (nextOK : ∀ v : List ℕ, v.toFinset=insert (combine d a b) U → v.Nodup → go v=true) :
    anyGate m fuel go v=true := by
  have ma : a∈v := List.mem_toFinset.mp (rep ▸ Finset.mem_insert_self _ _)
  have mb : b∈v := List.mem_toFinset.mp (rep ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have nz := liveNonzero tail _ (Finset.mem_insert_self _ _)
  rcases lt_or_gt_of_ne ab with lt|gt
  · exact List.any_eq_true.mpr ⟨a,ma,List.any_eq_true.mpr ⟨b,mb,orderedStep hd lt nz fresh rep nd lim tail nextOK⟩⟩
  · obtain ⟨e,he,eq⟩ := swapOp d a b hd
    have rev : insert a (insert b U)=insert b (insert a U) := Finset.insert_comm a b U
    rw [rev] at fresh rep
    rw [eq] at fresh nz tail nextOK
    exact List.any_eq_true.mpr ⟨b,mb,List.any_eq_true.mpr ⟨a,ma,orderedStep he gt nz fresh rep nd lim tail nextOK⟩⟩

theorem complete (m fuel : ℕ) {n S} (h : Live m n S) (lim : n≤fuel)
    (v : List ℕ) (rep : v.toFinset=S) (nd : v.Nodup) : search m fuel v=true := by
  induction fuel generalizing n S v with
  | zero =>
    cases n with
    | zero =>
      rw [Live] at h
      obtain ⟨a, rfl, hg, _⟩ := h
      exact ends hg v (List.mem_toFinset.mp (rep ▸ Finset.mem_singleton_self a))
    | succ n => omega
  | succ k ih =>
    rw [search,Bool.or_eq_true]
    cases n with
    | zero =>
      rw [Live] at h
      obtain ⟨a, rfl, hg, _⟩ := h
      exact Or.inl (ends hg v (List.mem_toFinset.mp (rep ▸ Finset.mem_singleton_self a)))
    | succ n =>
      rw [Live] at h
      obtain ⟨U, a, b, d, rfl, hd, _, _, ab, fresh, tail⟩ := h
      exact Or.inr (transition hd ab fresh rep nd (by omega) tail (fun v hv nv => ih tail (by omega) v hv nv))

abbrev Projection (m h : ℕ) := { f : ℕ → ℕ //
  f 0 = 0 ∧ (∀ d a b, d < 4 → f (combine d a b) = combine d (f a) (f b)) ∧
  (∀ a, Good m a → Good h (f a)) ∧ 0 < h }

namespace Projection
def toFun {m h : ℕ} (p : Projection m h) : ℕ → ℕ := p.val
theorem atZero {m h : ℕ} (p : Projection m h) : p.toFun 0 = 0 := p.property.1
theorem combineEq {m h : ℕ} (p : Projection m h) (d a b : ℕ) (hd : d < 4) :
    p.toFun (combine d a b) = combine d (p.toFun a) (p.toFun b) :=
  p.property.2.1 d a b hd
theorem good {m h : ℕ} (p : Projection m h) (a : ℕ) (ha : Good m a) :
    Good h (p.toFun a) := p.property.2.2.1 a ha
theorem someRow {m h : ℕ} (p : Projection m h) : 0 < h := p.property.2.2.2
end Projection

def Possible (m k : ℕ) (av : List ℕ) :=
  ∃ j S, j≤k ∧ Live m j S ∧ ∀ x∈S,x∈av
def charge (av : List ℕ) (z : ℕ) := z != 0 && !(av.contains z)
lemma pullPaid {m k d a b : ℕ} {av : List ℕ} (hd : d<4) (ha : a∈av) (hb : b∈av)
    (later : Possible m k (av++[combine d a b])) :
    Possible m (k+(charge av (combine d a b)).toNat) av := by
  let w := av.map (fun x => (false,x))
  have repr : reps w=av := by simp [w,reps,List.map_map,Function.comp_def]
  obtain ⟨j,S,lim,live,sub⟩ := later
  have needed : ∀ x∈S,x∈reps w++[combine d a b] := by simpa [repr] using sub
  have price : priced w (charge av (combine d a b)) (combine d a b) := by
    by_cases nz : combine d a b=0
    · exact Or.inl (Or.inl nz)
    by_cases old : combine d a b∈av
    · exact Or.inl (Or.inr (repr ▸ old))
    have paid : charge av (combine d a b)=true := by simp [charge,nz,old]
    have special : ¬(a=0 ∨ b=0 ∨ a=b) := by
      intro h
      rcases combine_eq_cases _ _ _ hd h with zero|rfl'|rfl'
      · exact nz zero
      · exact old (by rw [rfl'];exact ha)
      · exact old (by rw [rfl'];exact hb)
    exact Or.inr ⟨paid,d,hd,a,repr ▸ ha,b,repr ▸ hb,
      fun x => special (Or.inl x),fun x => special (Or.inr (Or.inl x)),fun x => special (Or.inr (Or.inr x)),rfl⟩
  obtain ⟨l,T,le,ok,sub'⟩ := pull live price needed
  exact ⟨l,T,by omega,ok,by simpa [repr] using sub'⟩

def dead (p : ℕ→ℕ) (S : Finset ℕ) := (S.filter (fun x => p x=0)).card
lemma deadStay {p : ℕ→ℕ} {a : ℕ} {S : Finset ℕ} (h : p a≠0) : dead p (insert a S)=dead p S := by
  simp [dead,Finset.filter_insert,h]
lemma deadLimit (p : ℕ→ℕ) (a : ℕ) (S : Finset ℕ) : dead p (insert a S)≤dead p S+1 := by
  by_cases x : p a=0
  · simpa [dead,Finset.filter_insert,x] using Finset.card_insert_le a (S.filter (fun x => p x=0))
  · simp [deadStay x]
lemma deadMono (p : ℕ→ℕ) (a : ℕ) (S : Finset ℕ) : dead p S ≤ dead p (insert a S) := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
lemma deadGrow {p : ℕ→ℕ} {a : ℕ} {S : Finset ℕ} (z : p a=0) (fresh : a∉S) :
    dead p (insert a S)=dead p S+1 := by
  have nf : a∉S.filter (fun x => p x=0) := fun h => fresh (Finset.mem_filter.mp h).1
  simp [dead,Finset.filter_insert,z,Finset.card_insert_of_notMem nf]
lemma countCharge {m h d a b : ℕ} (p : Projection m h) (hd : d<4) (U : Finset ℕ)
    (fz : combine d a b∉insert a (insert b U)) (av : List ℕ) (ma : p.toFun a∈av) (mb : p.toFun b∈av) :
    (charge av (p.toFun (combine d a b))).toNat + dead p.toFun (insert a (insert b U)) ≤
      1+dead p.toFun (insert (combine d a b) U) := by
  have up := deadMono p.toFun (combine d a b) U
  have la := deadLimit p.toFun a (insert b U)
  have lb := deadLimit p.toFun b U
  have free (bad : p.toFun a=0 ∨ p.toFun b=0) : charge av (p.toFun (combine d a b))=false := by
    rw [p.combineEq _ _ _ hd]
    rcases combine_eq_cases _ _ _ hd (bad.imp_right Or.inl) with e|e|e <;> simp [charge,e,ma,mb]
  by_cases az : p.toFun a=0
  · rw [free (Or.inl az)];simp only [Bool.toNat_false,Nat.zero_add]
    by_cases bz : p.toFun b=0
    · have zz : p.toFun (combine d a b)=0 := by
        rw [p.combineEq _ _ _ hd,az,bz];interval_cases d <;> decide
      have fresh : combine d a b∉U := fun m => fz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
      rw [deadGrow zz fresh];omega
    · rw [deadStay bz] at la;omega
  · rw [deadStay az]
    by_cases bz : p.toFun b=0
    · rw [free (Or.inr bz)];simp only [Bool.toNat_false,Nat.zero_add];omega
    · rw [deadStay bz];cases charge av (p.toFun (combine d a b)) <;> simp [Bool.toNat] <;> omega

theorem projectLive {m h k S} (p : Projection m h) (live : Live m k S) :
    ∃ j T,j+dead p.toFun S≤k ∧ Live h j T ∧ ∀ x∈T,x∈S.image p.toFun := by
  induction k generalizing S with
  | zero =>
    rw [Live] at live
    obtain ⟨a, rfl, hg, _⟩ := live
    have gp := p.good a hg
    have nz : p.toFun a≠0 := by intro e;have x := gp 0 p.someRow;simp [e] at x
    exact ⟨0,{p.toFun a},by simp [dead,nz],Live.done gp nz,by simp⟩
  | succ k ih =>
    rw [Live] at live
    obtain ⟨U, a, b, d, rfl, hd, ha, hb, ab, fz, tail⟩ := live
    obtain ⟨j,T,cost,ok,raw⟩ := ih tail
    let av := ((insert a (insert b U)).image p.toFun).toList
    have ma : p.toFun a∈av := by simp [av]
    have mb : p.toFun b∈av := by simp [av]
    have later : Possible h j (av++[combine d (p.toFun a) (p.toFun b)]) := by
      refine ⟨j,T,le_rfl,ok,?_⟩
      intro z hz
      have has := raw _ hz
      simp only [Finset.image_insert,Finset.mem_insert] at has
      rcases has with rfl|old
      · simp [p.combineEq d a b hd]
      · have inav : z∈av := by simpa [av] using (Or.inr (Or.inr old) : z=p.toFun a ∨ z=p.toFun b ∨ z∈U.image p.toFun)
        simp [inav]
    obtain ⟨l,V,lim,good,sub⟩ := pullPaid hd ma mb later
    rw [←p.combineEq d a b hd] at lim
    have bound := countCharge p hd U fz av ma mb
    exact ⟨l,V,by omega,good,by simpa [av] using sub⟩

lemma full_bit (m i : ℕ) : (full m).testBit i=decide (i<m) := by
  simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

lemma enoughSup {m k S} (h : Live m k S) (v : List ℕ) (sub : ∀ x∈S,x∈v) : enough m (cover m v)=true := by
  apply beq_iff_eq.mpr;apply Nat.eq_of_testBit_eq;intro i
  rw [Nat.testBit_and,full_bit]
  by_cases hi : i<m
  · obtain ⟨x,hx,g⟩ := liveSeparates h i hi
    have bit := (coverBit m i v).2 ⟨x,sub _ hx,g⟩
    simp [bit,hi]
  · simp [hi]
def start (m fuel : ℕ) (av : List ℕ) :=
  let v := av.eraseDups.filter (fun x => x != 0)
  let needed := fun a => !(enough m (cover m (v.filter (fun x => x != a))))
  let must := v.filter needed
  let extra := v.filter (fun x => !needed x)
  extra.sublists.any (fun t =>
    let s := (must++t).dedup
    s.length≤fuel+1 && enough m (cover m s) && search m fuel s)

theorem start_complete {m k S} (h : Live m k S) (av : List ℕ) (sub : ∀ x∈S,x∈av)
    (fuel : ℕ) (lim : k≤fuel) : start m fuel av=true := by
  let v := av.eraseDups.filter (fun x => x != 0)
  let needed := fun a => !(enough m (cover m (v.filter (fun x => x != a))))
  let must := v.filter needed
  let extra := v.filter (fun x => !needed x)
  let t := extra.filter (fun x => decide (x∈S))
  let s := (must++t).dedup
  have inV (x : ℕ) (hx : x∈S) : x∈v := by simp [v,sub x hx,liveNonzero h x hx]
  have fixed (a : ℕ) (ha : a∈must) : a∈S := by
    by_contra absent
    have no := (List.mem_filter.mp ha).2
    have all (x : ℕ) (hx : x∈S) : x∈v.filter (fun y => y != a) := by
      have ne : x≠a := by rintro rfl;exact absent hx
      simp [inV x hx,ne]
    have yes := enoughSup h _ all
    simpa [needed,yes] using no
  have eq : s.toFinset=S := by
    ext x
    constructor
    · intro mem
      have e : x∈must ∨ x∈t := by simpa [s] using mem
      rcases e with l|r
      · exact fixed x l
      · simpa using (List.mem_filter.mp r).2
    · intro mem
      have raw := inV x mem
      cases H : needed x <;> simp [s,must,t,extra,H,raw,mem]
  have nd : s.Nodup := List.nodup_dedup _
  have size : s.length≤fuel+1 := by
    have vsize := liveSize h
    rw [←eq,List.toFinset_card_of_nodup nd] at vsize;omega
  have test := complete m fuel h lim s eq nd
  have cov := enoughLive h s eq
  apply List.any_eq_true.mpr
  refine ⟨t,List.mem_sublists.mpr (List.filter_sublist),?_⟩
  change (decide (s.length≤fuel+1) && enough m (cover m s) && search m fuel s)=true
  simp [size,cov,test]

def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, w => Nat.bit (w.testBit p) (actL ps w)

theorem actL_testBit : ∀ (pi : List ℕ) (w k : ℕ),
    (actL pi w).testBit k = (pi[k]?.map w.testBit).getD false
  | [], w, k => by simp [actL]
  | p :: ps, w, 0 => by simp [actL, Nat.testBit_bit_zero]
  | p :: ps, w, k + 1 => by simp [actL, Nat.testBit_bit_succ, actL_testBit ps w k]

theorem actL_and (pi : List ℕ) (a b : ℕ) : actL pi (a &&& b) = actL pi a &&& actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_and]

theorem actL_or (pi : List ℕ) (a b : ℕ) : actL pi (a ||| b) = actL pi a ||| actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_or]

theorem actL_xor (pi : List ℕ) (a b : ℕ) : actL pi (a ^^^ b) = actL pi a ^^^ actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_xor]

def coord (m : ℕ) (r : List ℕ) := actL (r ++ r.map (m+·))

theorem coordC (m : ℕ) (r : List ℕ) (d a b : ℕ) (hd : d < 4) :
    coord m r (combine d a b) = combine d (coord m r a) (coord m r b) := by
  interval_cases d <;> simp [combine,coord,actL_and,actL_or,actL_xor]

def pick {m h : ℕ} (r : List ℕ) (len : r.length=h) (small : ∀ i∈r,i<m) (pos : 0<h) : Projection m h := by
  refine ⟨coord m r, ?_, coordC m r, ?_, pos⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [coord,actL_testBit,Nat.zero_testBit]
    cases (r ++ r.map (m+·))[i]? <;> simp
  · intro a ha i hi
    have ir : i<r.length := by omega
    have b := ha r[i] (small _ (List.getElem_mem ir))
    have H₁ : (r ++ r.map (m+·))[i]? = some r[i] := by simp [List.getElem?_append,ir]
    have H₂ : (r ++ r.map (m+·))[h+i]? = some (m+r[i]) := by
      have ne : ¬h+i<r.length := by omega
      have sub : h+i-r.length=i := by omega
      simp [List.getElem?_append,ne,sub,ir]
    simpa [coord,actL_testBit,H₁,H₂] using b

def Ban (m fuel : ℕ) (v : List ℕ) := ∀ n, n ≤ fuel → ¬Live m n v.toFinset
def Wide (m fuel : ℕ) (v : List ℕ) := ¬Possible m fuel v

theorem viaSearch {m fuel v} (test : start m fuel v=false) : Wide m fuel v := by
  rintro ⟨k,S,le,live,sub⟩
  have := start_complete live v sub fuel le
  simp_all

theorem viaCut {m h f t : ℕ} {v w : List ℕ} (p : Projection m h)
    (bound : Wide h t w) (nd : v.Nodup)
    (mem : ∀ a∈v, p.toFun a=0 ∨ p.toFun a∈w)
    (cost : f≤t+(v.map p.toFun).count 0) : Ban m f v := by
  intro k lim run
  obtain ⟨j,T,c,ok,incl⟩ := projectLive p run
  have fixed : dead p.toFun v.toFinset=(v.map p.toFun).count 0 := by
    dsimp [dead]
    have E : v.toFinset.filter (fun x => p.toFun x=0) = (v.filter (fun x => decide (p.toFun x=0))).toFinset := by ext x;simp
    rw [E,List.toFinset_card_of_nodup (nd.filter _)]
    simp only [List.count_eq_countP,List.countP_map,Function.comp_apply]
    rw [List.countP_eq_length_filter]
    congr 2
  rw [fixed] at c
  apply bound
  refine ⟨j,T,by omega,ok,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (incl _ hx)
  exact (mem y (List.mem_toFinset.mp hy)).resolve_left (liveNonzero ok _ hx)

theorem renameLive {m h k S} (p : Projection m h) (q : Projection h m)
    (run : Live m k S) (rec : ∀ x∈S, q.toFun (p.toFun x)=x) : Live h k (S.image p.toFun) := by
  induction k generalizing S with
  | zero =>
    rw [Live] at run
    obtain ⟨a,rfl,good,nz⟩ := run
    simp only [Finset.image_singleton]
    apply Live.done (p.good a good)
    intro e
    have := rec a (Finset.mem_singleton_self a)
    rw [e,q.atZero] at this
    exact nz this.symm
  | succ k ih =>
    rw [Live] at run
    obtain ⟨U,a,b,d,rfl,hd,ha,hb,ab,fr,tail⟩ := run
    let z := combine d a b
    have ra := rec a (Finset.mem_insert_self _ _)
    have rb := rec b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have rz : q.toFun (p.toFun z)=z := by simp only [z,p.combineEq _ _ _ hd,q.combineEq _ _ _ hd,ra,rb]
    have ru (x) (hx : x∈U) := rec x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
    have nr := ih tail (by intro x hx; rcases Finset.mem_insert.mp hx with rfl|h; exact rz; exact ru _ h)
    have eqz : p.toFun z=combine d (p.toFun a) (p.toFun b) := p.combineEq _ _ _ hd
    simp only [Finset.image_insert] at nr ⊢
    apply Live.step hd
    · intro e;rw [e,q.atZero] at ra;exact ha ra.symm
    · intro e;rw [e,q.atZero] at rb;exact hb rb.symm
    · intro e;rw [e,rb] at ra;exact ab ra.symm
    · rw [←eqz]
      intro bad
      rcases Finset.mem_insert.mp bad with e|bad
      · have hza := congrArg q.toFun e
        rw [rz,ra] at hza
        exact fr (Finset.mem_insert.mpr (Or.inl hza))
      rcases Finset.mem_insert.mp bad with e|bad
      · have hzb := congrArg q.toFun e
        rw [rz,rb] at hzb
        exact fr (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hzb)))
      obtain ⟨x,hx,e⟩ := Finset.mem_image.mp bad
      have eq := congrArg q.toFun e
      rw [ru x hx,rz] at eq
      exact fr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (eq ▸ hx : z ∈ U)))
    · simpa only [p.combineEq _ _ _ hd] using nr

theorem viaPerm {m h f v w} (p : Projection m h) (q : Projection h m)
    (ban : Ban h f w) (rec : ∀ a∈v, q.toFun (p.toFun a)=a)
    (eq : (v.map p.toFun).toFinset=w.toFinset) : Ban m f v := by
  intro n hn live
  have ok := renameLive p q live (by simpa using rec)
  apply ban n hn
  have E : (v.map p.toFun).toFinset=v.toFinset.image p.toFun := by ext x;simp
  rw [←eq,E];exact ok

def ordered (v : List ℕ) := v.insertionSort (· ≤ ·)
theorem ord_eq (v : List ℕ) : (ordered v).toFinset=v.toFinset := by
  ext x;simp [ordered,List.mem_insertionSort]
def banList (m f : ℕ) (vs : List (List ℕ)) := ∀ v∈vs, Ban m f v
theorem consBan {m f a l} (h : Ban m f a) (t : banList m f l) : banList m f (a::l) := by
  intro v hv;rcases List.mem_cons.mp hv with rfl|e;exact h;exact t _ e
theorem nilBan (m f) : banList m f [] := by simp [banList]

theorem viaBranch {m f : ℕ} {v : List ℕ} {ws : List (List ℕ)} (closed : banList m f ws)
    (nd : v.Nodup) (no : terminal m v=false)
    (test : anyGate m f (fun u => !ws.contains (ordered u)) v=false) : Ban m (f+1) v := by
  intro n lim live
  cases n with
  | zero =>
    rw [Live] at live
    obtain ⟨a,rep,g,_⟩ := live
    have ev := ends g v (List.mem_toFinset.mp (rep ▸ Finset.mem_singleton_self a))
    simp_all
  | succ n =>
    rw [Live] at live
    obtain ⟨U,a,b,d,rep,hd,_,_,ab,fr,tail⟩ := live
    have yes := @transition m f n U a b d v (fun u => !ws.contains (ordered u)) hd ab fr rep nd (by omega) tail (by
      intro u hu nu
      change (!ws.contains (ordered u))=true
      simp
      intro found
      have hv := closed _ found n (by omega)
      rw [ord_eq,hu] at hv
      exact hv tail)
    simp_all

theorem widen {m f v} (ess : ∀ a∈v, ∃ i : Fin m, ∀ b∈v, b.testBit i.val≠b.testBit (m+i.val) → b=a)
    (h : Ban m f v) : Wide m f v := by
  rintro ⟨n,S,le,live,sub⟩
  have eq : S=v.toFinset := by
    apply Finset.Subset.antisymm (fun x hx => List.mem_toFinset.mpr (sub _ hx))
    intro a ha
    obtain ⟨i,hi⟩ := ess a (List.mem_toFinset.mp ha)
    obtain ⟨b,hb,sep⟩ := liveSeparates live i.val i.isLt
    exact hi b (sub b hb) sep ▸ hb
  exact h n le (eq ▸ live)

theorem viaSmall {m f v} (ex : search m f v=false) (nd : v.Nodup) : Ban m f v := by
  intro n le live
  have := complete m f live le v rfl nd
  simp_all

theorem viaSub {m f v ws} (bs : banList m f ws) (nd : v.Nodup)
    (check : v.sublists.all (fun u => !(u.length≤f+1 && enough m (cover m u)) || ws.contains u)=true) :
    Wide m f v := by
  rintro ⟨n,S,lim,live,sub⟩
  let u := v.filter (fun x => decide (x∈S))
  have eq : u.toFinset=S := by ext x; simp [u]; exact fun hx => sub _ hx
  have nd' : u.Nodup := nd.filter _
  have len := liveSize live
  rw [←eq,List.toFinset_card_of_nodup nd'] at len
  have ok := List.all_eq_true.mp check u (List.mem_sublists.mpr List.filter_sublist)
  have cap : u.length≤f+1 := by omega
  have cov := enoughLive live u eq
  simp [cap,cov] at ok
  exact bs u ok n lim (eq ▸ live)

def rowsMask (i : ℕ) : ℕ :=
  let block := (#[(fromWords [511,0x1ff000000000000,0,0,0x175000000000000,0,0,30605312,0,0,0,0,0,207,0,0,0,0x45000000000000,0,0,0,0,0,0,0,0,0,0x3f000000000000,0,0,0,0,0,1245184,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(fromWords [0x7ff07ff07ff07ff,0x7ff000000000000,0,0x77507750000,0x775000000000000,0,0x7d30000,0x7d3000007d30000,0,1873,0,0,0,0x6cf06cf06cf,0,0,0x6450000,0x645000000000000,0,0,0x6c3000000000000,0,0,0,0,0,0x23f023f023f0000,0x23f000000000000,0,0x23502350000,0,0,34799616,0x213000002130000,0,529,0,0,0,0x20f020f0000,0,0,33882112,0,0,0,0x203000000000000,0,0,0]),(fromWords [0x19ff19ff19ff,6655,0x19ff000000000000,427104629,0,0x1975000000000000,6611,0x19d300000000,433258496,0,0x1951000000000000,0,0,0x8cf08cf08cf,2255,0,0x8450845,0,0x845000000000000,2243,0x8c300000000,0,0,0x841000000000000,0,0,406788159,0,0x183f000000000000,6197,0,0,0,0x181300000000,403898368,0,0,0,0,0x80f080f,0,0,2053,0,0,0,0x80300000000,0,0,0,0]),(fromWords [0x3fff3fff3fff,0x3fff3fff3fff3fff,0x3fff000000000000,0x3f753f75,0x3f753f750000,0x3f75000000000000,16339,0x3fd33fd30000,0x3fd300003fd30000,0,0x3f51000000003f51,0,0,0x2ecf2ecf2ecf,0x2ecf2ecf2ecf,0,776285765,776273920,0x2e45000000000000,11971,0x2ec300000000,0x2ec3000000000000,0,0x2e41000000000000,0,0,977222207,0x3a3f3a3f3a3f0000,0x3a3f000000000000,14901,0x3a353a350000,0,0,0x3a133a130000,0x3a1300003a130000,0,14865,0,0,705636879,0x2a0f2a0f0000,0,10757,704970752,0,0,0x2a0300000000,0x2a03000000000000,0,0,0]),(fromWords [0xc1ffc1ff,0xc1ff000000000000,49663,0xc1ff00000000c175,0xc175000000000000,0,0xc175000000000000,0xc1d30000c1d30000,0,0xc1d30000,0xc15100000000,0,0,49359,0xc0cf000000000000,49359,0,0xc045000000000000,0,0xc045000000000000,0xc0c30000,0,0,0,0,0,0x403f403f,0x403f000000000000,0,0x403f000000004035,0x4035000000000000,0,0,0x4013000040130000,0,0x40130000,0x401100000000,0,0,16399,0x400f000000000000,0,0,0x4005000000000000,0,0,0x40030000,0,0,0,0,0]),(fromWords [0xc7ffc7ffc7ff,0xc7ff000000000000,0xc7ffc7ffc7ffc7ff,0xc7ff0000c775c775,0xc775000000000000,0xc775c7750000,0xc77500000000c7d3,0xc7d30000c7d30000,0xc7d30000,0xc7d30000c7d30000,0xc751c75100000000,51025,0,0xc6cf0000c6cf,0xc6cf000000000000,0xc6cfc6cfc6cf,0xc6450000,0xc645000000000000,0xc6450000,0xc64500000000c6c3,0xc6c30000,0,0xc6c3000000000000,0xc641000000000000,0,0,0x423f423f423f,0x423f000000000000,0x423f423f423f0000,0x423f000042354235,0x4235000000000000,0x423542350000,16915,0x4213000042130000,0x42130000,0x4213000042130000,0x4211421100000000,16913,0,0x420f0000420f,0x420f000000000000,0x420f420f0000,0x42050000,0x4205000000000000,0x42050000,16899,0x42030000,0,0x4203000000000000,0x4201000000000000,0,0]),(fromWords [0xd9ff0000d9ffd9ff,0xd9ffd9ffd9ffd9ff,55807,0xd9ffd9750000d975,0xd9750000d975d975,0,0xd9750000d9d30000,0xd9d30000d9d3d9d3,0xd9d300000000,0xd9d3d951,0xd95100000000,0xd951000000000000,0,0xc8cf00000000c8cf,0xc8cfc8cfc8cfc8cf,51407,0xc84500000000,0xc8450000c845c845,0,0xc8450000c8c30000,0xc8c3c8c3,0xc8c300000000,51265,0,0xc841000000000000,0,0x583f0000583f583f,0x583f0000583f583f,0,0x583f583500005835,0x5835000000005835,0,0x58130000,0x5813000058130000,0x581300000000,0x58135811,0x581100000000,0,0,0x480f00000000480f,0x480f0000480f480f,0,0x480500000000,0x4805000000004805,0,0x48030000,0x48030000,0x480300000000,18433,0,0,0]),(fromWords [0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,0xffffff75ff75ff75,0xff750000ff75ff75,0xff75ff750000,0xff750000ffd3ffd3,0xffd30000ffd3ffd3,0xffd3ffd30000,0xffd30000ffd3ff51,0xff51ff5100000000,0xff5100000000ff51,0,0xeecfeecf0000eecf,0xeecfeecfeecfeecf,0xeecfeecfeecf,0xee45ee450000,0xee450000ee45ee45,0xee450000,0xee450000eec3eec3,0xeec3eec3,0xeec300000000,0xeec300000000ee41,0xee41000000000000,0xee41000000000000,0,0x7a3f7a3f7a3f7a3f,0x7a3f00007a3f7a3f,0x7a3f7a3f7a3f0000,0x7a3f7a357a357a35,0x7a35000000007a35,0x7a357a350000,0x7a137a13,0x7a1300007a130000,0x7a137a130000,0x7a1300007a137a11,0x7a117a1100000000,31249,0,0x6a0f6a0f00006a0f,0x6a0f00006a0f6a0f,0x6a0f6a0f0000,0x6a056a050000,0x6a05000000006a05,0x6a050000,0x6a036a03,0x6a030000,0x6a0300000000,0x6a03000000006a01,0x6a01000000000000,0,0])] : Array ℕ)[i/16]?.getD 0
  (block >>> ((i%16)*208)) &&& (fromWords [65535,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff])
def firstRow (i : ℕ) : ℕ :=
  let block := (#[(fromWords [0x10000010100000,0]),(fromWords [0x10004010102000,0x30004020302000]),(fromWords [0x10007010105070,0x60000050605000]),(fromWords [0x10004010102070,0x30004020302000]),(fromWords [0x1000a010108000,0x9000a080908000]),(fromWords [0x100040101020b0,0x300040203020b0]),(fromWords [0x10007010105070,0x6000a0506050c0]),(fromWords [0x10004010102070,0x300040203020b0])] : Array ℕ)[i/16]?.getD 0
  (block >>> ((i%16)*8)) &&& 0xff
def lb (i : ℕ) : ℕ :=
  let block := (#[0x3110110010100000,0x7441421052412110,0x7441542141202110,0x9773654164513220,0x7441421052412110,0xa774754185745441,0xa774755275525441,0xaa79774a7856552] : Array ℕ)[i/16]?.getD 0
  (block >>> ((i%16)*4)) &&& 0xf
def rawBit (i : ℕ) : ℕ :=
  let block := (#[(fromWords [0xc000c000,0xc000c000c000c000,0xc000c000c000c000,0xc000c000c000ffff,0xffffffffffffffff,0,0,0x3800380038003800,0x3800380038003800,0x3800380038003800,0x3800ffff00000000,0xffffffff,0xffff000000000000,637543936,0x2600260026002600,0x2600260026002600,0x2600260026000000,0xffff000000000000,65535,0xffffffff00000000,0x85c085c085c085c0,0x85c085c085c085c0,0x85c085c085c085c0,0x85c0000000000000,0xffff0000,0,0xffff000011301130,0x1130113011301130,0x1130113011301130,0x1130113011300000,0xffff00000000,65535,65535,0x2c002c002c002c,0x2c002c002c002c,0x2c002c002c002c,0x2c000000000000,0xffff00000000ffff,0xffff0000,0xffff0000008a008a,0x8a008a008a008a,0x8a008a008a008a,0x8a008a008a0000,65535,0xffff0000,0xffff0000ffff])] : Array ℕ)[i/16]?.getD 0
  (block >>> ((i%16)*416)) &&& (fromWords [0xffffffff,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff])
def normaliser (s w : ℕ) : ℕ :=
  let mask := rowsMask s
  let k := firstRow s
  let absent := (2^208-1) ^^^ mask
  (w &&& (mask ||| (mask <<< 208))) ||| (if w.testBit k then absent else 0) |||
    (if w.testBit (208+k) then absent <<< 208 else 0)

def basis (s : ℕ) : List ℕ :=
  let indices := (#[[],[0],[1],[0,1],[0],[0,2],[1,0],[0,1,2],[1],[0,1],[1,3],[0,1,3],[0,1],[0,2,3],[1,2,3],[0,1,2,3],[1],[0,4],[1,4],[0,1,4],[2,4],[0,2,4],[1,2,4],[0,1,2,4],[1,1],[0,3,4],[1,3,4],[0,1,3,4],[2,3,4],[0,2,3,4],[1,2,3,4],[0,1,2,3,4],[1],[0,5],[1,5],[0,1,5],[0,1],[0,2,5],[1,2,5],[0,1,2,5],[3,5],[0,3,5],[1,3,5],[0,1,3,5],[2,3,5],[0,2,3,5],[1,2,3,5],[0,1,2,3,5],[1,1],[0,4,5],[1,4,5],[0,1,4,5],[2,4,5],[0,2,4,5],[1,2,4,5],[0,1,2,4,5],[3,4,5],[0,3,4,5],[1,3,4,5],[0,1,3,4,5],[2,3,4,5],[0,2,3,4,5],[1,2,3,4,5],[0,1,2,3,4,5],[1],[0,6],[1,6],[0,1,6],[2,6],[0,2,6],[1,2,6],[0,1,2,6],[1,1],[0,3,6],[1,3,6],[0,1,3,6],[2,3,6],[0,2,3,6],[1,2,3,6],[0,1,2,3,6],[4,6],[0,4,6],[1,4,6],[0,1,4,6],[2,4,6],[0,2,4,6],[1,2,4,6],[0,1,2,4,6],[3,4,6],[0,3,4,6],[1,3,4,6],[0,1,3,4,6],[2,3,4,6],[0,2,3,4,6],[1,2,3,4,6],[0,1,2,3,4,6],[5,6],[0,5,6],[1,5,6],[0,1,5,6],[2,5,6],[0,2,5,6],[1,2,5,6],[0,1,2,5,6],[3,5,6],[0,3,5,6],[1,3,5,6],[0,1,3,5,6],[2,3,5,6],[0,2,3,5,6],[1,2,3,5,6],[0,1,2,3,5,6],[4,5,6],[0,4,5,6],[1,4,5,6],[0,1,4,5,6],[2,4,5,6],[0,2,4,5,6],[1,2,4,5,6],[0,1,2,4,5,6],[3,4,5,6],[0,3,4,5,6],[1,3,4,5,6],[0,1,3,4,5,6],[2,3,4,5,6],[0,2,3,4,5,6],[1,2,3,4,5,6],[0,1,2,3,4,5,6]] : Array (List ℕ))[s]?.getD []
  indices.map (fun j => normaliser s (rawBit j))

def pinch (m mask i w : ℕ) : ℕ :=
  let absent := (2^m-1) ^^^ mask
  (w &&& (mask ||| (mask <<< m))) |||
    (if w.testBit i then absent else 0) |||
    (if w.testBit (m+i) then absent <<< m else 0)

private theorem pinchBits (m mask i w j : ℕ) (hm : mask < 2^m) :
    (pinch m mask i w).testBit j =
      if j < m then w.testBit (if mask.testBit j then j else i)
      else if j < m+m then w.testBit (if mask.testBit (j-m) then j else m+i)
      else false := by
  have off (k : ℕ) (hk : m ≤ k) : mask.testBit k = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hk))
  by_cases lo : j < m
  · have n := Nat.not_le_of_lt lo
    cases h₁ : w.testBit i <;> cases h₂ : w.testBit (m+i) <;> cases h₃ : mask.testBit j <;>
      simp [pinch, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
        Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, lo, n, h₁, h₂, h₃]
  have mj : m ≤ j := by omega
  by_cases mid : j < m+m
  · have sub : j-m < m := by omega
    cases h₁ : w.testBit i <;> cases h₂ : w.testBit (m+i) <;> cases h₃ : mask.testBit (j-m) <;>
      simp [pinch, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
        Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, lo, mj, off _ mj, mid, sub, h₁, h₂, h₃]
  · have sub : m ≤ j-m := by omega
    cases h₁ : w.testBit i <;> cases h₂ : w.testBit (m+i) <;>
      simp [pinch, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
        Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, lo, mj, off _ mj, mid,
        Nat.not_lt_of_ge sub, off _ sub, h₁, h₂]

def pinchProj (m mask i : ℕ) (hm : mask < 2^m) (hi : i < m) : Projection m m := by
  refine ⟨pinch m mask i, by simp [pinch], ?_, ?_, by omega⟩
  · intro d a b hd
    apply Nat.eq_of_testBit_eq
    intro j
    interval_cases d <;>
      simp only [combine, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, pinchBits _ _ _ _ _ hm] <;>
      split <;> split <;> simp [*]
  · intro a ha j hj
    have big : ¬ m+j < m := by omega
    have small : m+j < m+m := by omega
    cases h : mask.testBit j <;>
      simp [pinchBits _ _ _ _ _ hm, hj, big, small, h, ha i hi, ha j hj]

def extraTest (av : List ℕ) : List ℕ → Bool
  | [] => true
  | z::zs =>
    (av.any (fun a => av.any (fun b => (List.range 4).any (fun d => combine d a b == z)))) &&
      extraTest (av++[z]) zs

def cutTest (f t : ℕ) (p : ℕ → ℕ) (av v extra : List ℕ) : Bool :=
  let w := v.map p
  decide (f+extra.length ≤ t+w.count 0) &&
    w.all (fun x => x == 0 || (av++extra).contains x) && extraTest av extra

private theorem extraTest_pull {m k : ℕ} (av extra : List ℕ) (ok : extraTest av extra = true)
    (run : Possible m k (av++extra)) : Possible m (k+extra.length) av := by
  induction extra generalizing av with
  | nil => simpa using run
  | cons z zs ih =>
    simp only [extraTest, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at ok
    obtain ⟨⟨a, ha, b, hb, d, hd, rfl⟩, tail⟩ := ok
    have prev := ih (av++[combine d a b]) tail (by simpa using run)
    obtain ⟨l, S, lim, live, sub⟩ := pullPaid hd ha hb prev
    refine ⟨l, S, ?_, live, sub⟩
    have one : (charge av (combine d a b)).toNat ≤ 1 := by cases charge av (combine d a b) <;> decide
    simp only [List.length_cons]; omega

theorem cutTest_ok {m h f t : ℕ} (p : Projection m h) {av v extra : List ℕ}
    (hw : Wide h t av) (nd : v.Nodup) (hc : cutTest f t p.toFun av v extra = true) : Ban m f v := by
  simp only [cutTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
  obtain ⟨⟨cost, mem⟩, cert⟩ := hc
  intro k lim run
  obtain ⟨j,T,c,ok,incl⟩ := projectLive p run
  have fixed : dead p.toFun v.toFinset=(v.map p.toFun).count 0 := by
    dsimp [dead]
    have E : v.toFinset.filter (fun x => p.toFun x=0) = (v.filter (fun x => decide (p.toFun x=0))).toFinset := by ext x; simp
    rw [E,List.toFinset_card_of_nodup (nd.filter _)]
    simp only [List.count_eq_countP,List.countP_map]
    rw [List.countP_eq_length_filter]; congr 2
  rw [fixed] at c
  have bound : Possible h j (av++extra) := by
    refine ⟨j,T,le_rfl,ok,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (incl _ hx)
    have found := mem _ (List.mem_map.mpr ⟨y,List.mem_toFinset.mp hy,rfl⟩)
    exact found.resolve_left (liveNonzero ok _ hx)
  obtain ⟨l,S,le,live,sub⟩ := extraTest_pull av extra cert bound
  exact hw ⟨l,S,by omega,live,sub⟩

open PEqualNP.CircuitLowerBounds
def bouts : List ℕ := [0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6]
def graph (x : Fin 7 → Bool) := decide (∃ i < bouts.length / 2,
  (List.ofFn x).getD (bouts.getD (2*i) 0) false = true ∧
  (List.ofFn x).getD (bouts.getD (2*i+1) 0) false = true)
def temoin : List Gate := [⟨.or,[0,1]⟩,⟨.or,[7,2]⟩,⟨.or,[4,6]⟩,⟨.or,[4,5]⟩,⟨.or,[7,6]⟩,⟨.or,[1,5]⟩,⟨.and,[0,2]⟩,⟨.and,[8,9]⟩,⟨.and,[10,11]⟩,⟨.and,[3,12]⟩,⟨.or,[13,14]⟩,⟨.or,[15,16]⟩,⟨.or,[17,18]⟩]
theorem legalite : ∀ g ∈ temoin, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by simp [temoin]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem correct : ∀ x : Fin 7 → Bool, Circuit.eval ⟨temoin,19⟩ (List.ofFn x) = graph x := by decide +kernel
theorem remplacement (k : ℕ) (h : 13 ≤ k) : ∃ (gs : List Gate) (o : ℕ),
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length ≤ k ∧
    ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = graph x :=
  ⟨temoin, 19, legalite, h, correct⟩

def repsIso : List ℕ := [5,15,19,21,23,27,31,51,55,63,83,85,87,91,95,103,111,115,119,123]
def refIso (s : ℕ) : ℕ := (#[0x0,0x0,0x0,0x0,0x0,0x5,0x0,0x5,0x0,0x0,0x5,0x5,0x0,0x5,0x5,0xf,0x0,0x5,0x5,0x13,0x5,0x15,0x13,0x17,0x0,0x5,0x13,0x1b,0x5,0x15,0x1b,0x1f,0x0,0x5,0x5,0x13,0x0,0x13,0x5,0x1b,0x5,0x13,0x15,0x17,0x5,0x1b,0x15,0x1f,0x0,0x13,0x13,0x33,0x5,0x17,0x1b,0x37,0x5,0x1b,0x17,0x37,0xf,0x1f,0x1f,0x3f,0x0,0x5,0x5,0x13,0x5,0x15,0x13,0x17,0x0,0x5,0x13,0x1b,0x5,0x15,0x1b,0x1f,0x5,0x15,0x15,0x53,0x15,0x55,0x53,0x57,0x5,0x15,0x17,0x5b,0x15,0x55,0x5b,0x5f,0x5,0x15,0x15,0x53,0x13,0x53,0x17,0x67,0x13,0x17,0x53,0x67,0x1b,0x5b,0x5b,0x6f,0x13,0x53,0x53,0x73,0x17,0x57,0x67,0x77,0x1b,0x5b,0x67,0x7b,0x1f,0x5f,0x6f] : Array ℕ)[s]?.getD 0
def posIso (s : ℕ) : ℕ := (#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1,0x1,0x0,0x0,0x1,0x10,0x0,0x2,0x3,0x3200,0x4,0x40200,0x4300,0x43200,0x0,0x2,0x3100,0x3210,0x4,0x40200,0x3410,0x43210,0x0,0x5,0x6,0x6500,0x0,0x5000,0x6,0x5600,0x7,0x7500,0x70601,0x75601,0x7,0x5700,0x70601,0x75601,0x0,0x5200,0x6300,0x6503200,0x4,0x25004,0x3460,0x6543200,0x7,0x5720,0x63107,0x2375601,0x74,0x25074,0x63147,0x76543210,0x0,0x8,0x9,0x9800,0xa,0xa0800,0xa900,0xa9800,0x0,0x8,0x9100,0x9810,0xa,0xa0800,0x9a10,0xa9810,0xb,0xb0802,0xb0903,0xb09800003200,0xb0a04,0xba0800040200,0xb0a900004300,0xba9800043200,0xb,0xb0802,0x9130b,0xb09800003210,0xb0a04,0xba0800040200,0xb09a00003410,0xba9800043210,0xc,0xc0805,0xc0906,0xc09800006500,0xca00,0x80ca00005000,0xca906,0xc0a9806500000,0xc700,0xc7508,0x60c700009100,0xc075608900001,0xca70,0x80ca00005070,0x60c7000091a0,0xc0a9876500010,0xcb00,0x80cb00005200,0x90cb00006300,0xcb09806503200,0xbca04,0x8bca00025004,0xb0ca904300006,0xcba9806543200,0xcb70,0x80cb00005270,0x901360bc00007,0xcb09876503210,0xbca74,0x8bca00025074,0x90acb16300074] : Array ℕ)[s]?.getD 0
def negIso (s : ℕ) : ℕ := (#[0x0,0x0,0x0,0x0,0x0,0x40010,0x0,0x40010,0x0,0x0,0x60020,0x60020,0x0,0x40010,0x60020,0x876543210,0x0,0x90010,0x90020,0x9000003210,0x90040,0x9000040010,0x9000005420,0x9000543210,0x0,0x90010,0x200000a960,0xa9076003210,0x90040,0x9000040010,0xa9086005240,0xa9876543210,0x0,0xb0010,0xb0020,0xb000003210,0x0,0x100000cb40,0xb0020,0xcb054003120,0xb0060,0xb000007610,0xb000060020,0xb000763120,0xb0060,0xcb084007160,0xb000060020,0xcb854763120,0x0,0x100000db90,0x200000db90,0xd0b09000003210,0x90040,0x1000d9cb40,0xd90cb005240,0xdcb09000543210,0xb0060,0xdb0a9007160,0x2000dba960,0xda90b000763120,0xdcba98640,0x71a86d9cb40,0x52c84dba960,0xdcba9876543210,0x0,0xe0010,0xe0020,0xe000003210,0xe0040,0xe000040010,0xe000005420,0xe000543210,0x0,0xe0010,0x200000fe60,0xfe076003210,0xe0040,0xe000040010,0xfe086005240,0xfe876543210,0xe0090,0xe000090010,0xe000090020,0xe00009000003210,0xe000090040,0xe00009000040010,0xe00009000005420,0xe00009000543210,0xe0090,0xe000090010,0x2000fea690,0xfe000a9076003210,0xe000090040,0xe00009000040010,0xfe000a9086005240,0xfe000a9876543210,0xe00b0,0xe0000b0010,0xe0000b0020,0xe0000b000003210,0xe00000cb40,0xe0000100000cb40,0xe000cb5420,0xe0cb00000543210,0xb00000fe60,0xb000fe7610,0xb0000200000fe60,0xb0fe00000763120,0xfe08600cb40,0xfe0007108600cb40,0xcb0005208400fe60,0xfe0cb00876543210,0xe00000db90,0xe0000100000db90,0xe0000200000db90,0xed0b09000003210,0xe000d9cb40,0xe00001000d9cb40,0xe0d900000cb5420,0xedcb09000543210,0xfe0a600db90,0xfe000710a600db90,0x20fe00000a6d9b0,0xfed0ba9076003210,0xfea86d9cb40,0xfe00071a86d9cb40,0xfe052008a6c4db90] : Array ℕ)[s]?.getD 0
def indiceIso (s i : ℕ) : ℕ :=
  let t := refIso s
  let j := if (rowsMask t).testBit i then i else firstRow t
  16 * ((((posIso s) >>> (4*(j/16))) % 16) % 13) + (((negIso s) >>> (4*(j%16))) % 16)
def lignesIso (s : ℕ) : List ℕ := (List.range 208).map (indiceIso s)
def projIso (s : ℕ) : Projection 208 208 := pick (lignesIso s) (by simp [lignesIso]) (by
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  unfold indiceIso
  dsimp only
  omega) (by decide)

theorem largeIso {m h k : ℕ} {av bv : List ℕ} (p : Projection m h)
    (mène : ∀ x∈av, p.toFun x = 0 ∨ p.toFun x ∈ bv) (but : Wide h k bv) : Wide m k av := by
  rintro ⟨n,S,lim,live,sub⟩
  obtain ⟨j,T,t,ok,incl⟩ := projectLive p live
  refine but ⟨j,T,by omega,ok,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (incl _ hx)
  exact (mène a (sub a ha)).resolve_left (liveNonzero ok _ hx)

def testIso (s : ℕ) : Bool :=
  let t := refIso s
  lb s == 0 || (repsIso.contains t && lb t == lb s &&
    (t == s || (decide (t<s) && (basis s).all (fun a => let z := coord 208 (lignesIso s) a;
      z == 0 || (basis t).contains z))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc0 : ∀ j : Fin 8, testIso (0+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc1 : ∀ j : Fin 8, testIso (8+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc2 : ∀ j : Fin 8, testIso (16+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc3 : ∀ j : Fin 8, testIso (24+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc4 : ∀ j : Fin 8, testIso (32+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc5 : ∀ j : Fin 8, testIso (40+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc6 : ∀ j : Fin 8, testIso (48+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc7 : ∀ j : Fin 8, testIso (56+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc8 : ∀ j : Fin 8, testIso (64+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc9 : ∀ j : Fin 8, testIso (72+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc10 : ∀ j : Fin 8, testIso (80+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc11 : ∀ j : Fin 8, testIso (88+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc12 : ∀ j : Fin 8, testIso (96+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc13 : ∀ j : Fin 8, testIso (104+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc14 : ∀ j : Fin 8, testIso (112+j.val) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem isoBloc15 : ∀ j : Fin 8, testIso (120+j.val) = true := by decide +kernel

private theorem isoTous (s : Fin 127) : testIso s.val = true := by
  let j : Fin 8 := ⟨s.val % 8,by omega⟩
  have n : s.val/8 < 16 := by omega
  interval_cases e : s.val/8
  · have p := isoBloc0 j; rwa [show 0+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc1 j; rwa [show 8+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc2 j; rwa [show 16+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc3 j; rwa [show 24+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc4 j; rwa [show 32+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc5 j; rwa [show 40+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc6 j; rwa [show 48+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc7 j; rwa [show 56+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc8 j; rwa [show 64+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc9 j; rwa [show 72+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc10 j; rwa [show 80+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc11 j; rwa [show 88+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc12 j; rwa [show 96+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc13 j; rwa [show 104+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc14 j; rwa [show 112+j.val=s.val by dsimp [j]; omega] at p
  · have p := isoBloc15 j; rwa [show 120+j.val=s.val by dsimp [j]; omega] at p

set_option maxRecDepth 8192 in
theorem petitsParIso (H : ∀ s : Fin 127, s.val ∈ repsIso →
    (∀ t : Fin 127, t.val < s.val → 0 < lb t.val → Wide 208 (lb t.val-1) (basis t.val)) →
    Wide 208 (lb s.val-1) (basis s.val))
    (s : Fin 127) (hs : 0 < lb s.val) : Wide 208 (lb s.val-1) (basis s.val) := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
   have test := isoTous s
   simp only [testIso, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at test
   rcases test with zero|⟨⟨mem,cost⟩,eq|⟨lt,iter⟩⟩
   · omega
   · exact H s (eq ▸ mem) (fun t ht hp => ih t ht hp)
   · apply largeIso (projIso s.val) (bv := basis (refIso s.val))
     · intro a ha
       exact iter a ha
     · let t : Fin 127 := ⟨refIso s.val,lt_trans lt s.isLt⟩
       have hp : 0 < lb (refIso s.val) := Eq.mpr (congrArg (fun q : ℕ => 0 < q) cost) hs
       have h := ih t (show t.val<s.val from lt) hp
       change Wide 208 (lb (refIso s.val)-1) (basis (refIso s.val)) at h
       exact Eq.mp (congrArg (fun q : ℕ => Wide 208 (q-1) (basis (refIso s.val))) cost) h

def vzSecond (k : ℕ → List ℕ → ℕ → Bool) (p : List ℕ) (c : ℕ) : List ℕ → Bool
  | [] => false
  | b :: t => k b (p ++ t) (c ||| cover 208 t) ||
      vzSecond k (b :: p) (separation 208 b ||| c) t

def vzPremier (k : ℕ → ℕ → List ℕ → ℕ → Bool) (p : List ℕ) (c : ℕ) : List ℕ → Bool
  | [] => false
  | a :: t => vzSecond (k a) p c t ||
      vzPremier k (a :: p) (separation 208 a ||| c) t

def vzRecherche : ℕ → List ℕ → Bool
  | 0, v => terminal 208 v
  | f+1, v =>
    vzPremier (fun a b r c =>
      let test := fun z => enough 208 (separation 208 z ||| c) &&
        (f == 0 || (z != 0 && !(v.contains z) && vzRecherche f (z :: r)))
      let ab := a &&& b
      test ab || test (a ||| b) || test (a ^^^ ab) || test (b ^^^ ab)) [] 0 v

theorem vzCouverture (p t : List ℕ) :
    cover 208 (p ++ t) = cover 208 p ||| cover 208 t := by
  induction p with
  | nil => simp [cover]
  | cons x p ih => simp [cover, ih, Nat.or_assoc]

theorem vzSecond_ok (k) {b : ℕ} (p t : List ℕ) (h : b ∈ t)
    (ok : ∀ r, (b :: r).Perm (p ++ t) → k b r (cover 208 r) = true) :
    vzSecond k p (cover 208 p) t = true := by
  induction t generalizing p with
  | nil => simp at h
  | cons x t ih =>
    rw [vzSecond, Bool.or_eq_true]
    rcases List.mem_cons.mp h with eq | ht
    · subst x
      exact Or.inl (vzCouverture p t ▸ ok _ List.perm_middle.symm)
    · right
      apply ih _ ht
      intro r hr
      exact ok _ (hr.trans List.perm_middle.symm)

theorem vzPremier_ok (k) {a b : ℕ} (p t : List ℕ) (ha : a ∈ t) (hb : b ∈ t) (ab : a ≠ b)
    (ok : ∀ x y r, ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      (x :: y :: r).Perm (p ++ t) → k x y r (cover 208 r) = true) :
    vzPremier k p (cover 208 p) t = true := by
  induction t generalizing p with
  | nil => simp at ha
  | cons x t ih =>
    rw [vzPremier, Bool.or_eq_true]
    by_cases xa : x = a
    · subst x
      left
      apply vzSecond_ok _ (b := b) _ _ (List.mem_cons.mp hb |>.resolve_left (Ne.symm ab))
      intro r hr
      exact ok _ _ _ (Or.inl ⟨rfl,rfl⟩) ((hr.cons a).trans List.perm_middle.symm)
    by_cases xb : x = b
    · subst x
      left
      apply vzSecond_ok _ (b := a) _ _ (List.mem_cons.mp ha |>.resolve_left ab)
      intro r hr
      exact ok _ _ _ (Or.inr ⟨rfl,rfl⟩) ((hr.cons b).trans List.perm_middle.symm)
    · right
      apply ih _ ((List.mem_cons.mp ha).resolve_left (Ne.symm xa))
        ((List.mem_cons.mp hb).resolve_left (Ne.symm xb))
      intro i j r h hr
      exact ok _ _ _ h (hr.trans List.perm_middle.symm)

theorem vzRecherche_ok {f n v} (h : Live 208 n (List.toFinset v)) (lim : n ≤ f)
    (nd : List.Nodup v) (len : v.length = f+1) : vzRecherche f v = true := by
  have exactN := liveSize h
  rw [List.toFinset_card_of_nodup nd] at exactN
  have eq : n = f := by omega
  subst n
  clear exactN lim
  induction f generalizing v with
  | zero =>
    rw [Live] at h
    obtain ⟨a, rep, good, _⟩ := h
    exact ends good v (List.mem_toFinset.mp (rep ▸ Finset.mem_singleton_self a))
  | succ f ih =>
    rw [Live] at h
    obtain ⟨U,a,b,d,rep,hd,_,_,ab,fresh,tail⟩ := h
    have ma : a ∈ v := List.mem_toFinset.mp (rep ▸ Finset.mem_insert_self _ _)
    have mb : b ∈ v := List.mem_toFinset.mp (rep ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    unfold vzRecherche
    apply vzPremier_ok _ [] v ma mb ab
    intro x y r side perm
    change (x :: y :: r).Perm v at perm
    have ndxy := perm.nodup_iff.mpr nd
    simp only [List.nodup_cons, List.mem_cons, not_or] at ndxy
    have lr := perm.length_eq
    simp only [List.length_cons] at lr
    have lr' : r.length = f := by omega
    let z := combine d a b
    have fr : z ∉ U := fun hz => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
    have sm := liveSize tail
    rw [Finset.card_insert_of_notMem fr] at sm
    have sub : r.toFinset ⊆ U := by
      intro i hi
      have mr := List.mem_toFinset.mp hi
      have mv : i ∈ v := perm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mr))
      have ms := rep ▸ List.mem_toFinset.mpr mv
      simp only [Finset.mem_insert] at ms
      rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> aesop
    have er : r.toFinset = U := Finset.eq_of_subset_of_card_le sub (by
      rw [List.toFinset_card_of_nodup ndxy.2.2, lr']; omega)
    have child : Live 208 f (z :: r).toFinset := by simpa [er,z] using tail
    have nz := liveNonzero tail _ (Finset.mem_insert_self _ _)
    have nv : z ∉ v := fun hz => fresh (rep ▸ List.mem_toFinset.mpr hz)
    have nr : z ∉ r := fun hz => fr (er ▸ List.mem_toFinset.mpr hz)
    have cov := enoughLive child _ rfl
    have suite := ih (List.nodup_cons.mpr ⟨nr,ndxy.2.2⟩) (by simp [lr']) child
    have nz' : z ≠ 0 := nz
    have ok : (enough 208 (separation 208 z ||| cover 208 r) &&
        (f == 0 || (z != 0 && !(v.contains z) && vzRecherche f (z :: r)))) = true := by
      change (enough 208 (cover 208 (z :: r)) && _) = true
      simp [cov, nz', nv, suite]
    obtain ⟨e,he,ze⟩ : ∃ e<4, z = combine e x y := by
      rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨d,hd,rfl⟩
      · exact swapOp d _ _ hd
    rw [ze] at ok
    interval_cases e <;> simp only [combine] at ok <;> simp only [Bool.or_eq_true]
    · exact Or.inl (Or.inl (Or.inl ok))
    · exact Or.inl (Or.inl (Or.inr ok))
    · exact Or.inl (Or.inr ok)
    · exact Or.inr ok

def vitesseZero (f : ℕ) (v : List ℕ) : Bool :=
  if v.length = f+1 then !(vzRecherche f v) else !(search 208 f v)

theorem vitesseZero_ok {f v} (h : vitesseZero f v = true) (nd : List.Nodup v) :
    PEqualNP.Outside.L_meta_122084.SmallBody.Ban 208 f v := by
  unfold vitesseZero at h
  split at h
  · rename_i len
    intro n lim live
    simp [vzRecherche_ok live lim nd len] at h
  · exact viaSmall (by simpa using h) nd

def l2Children (m f : ℕ) (v : List ℕ) : List (List ℕ) :=
  v.flatMap fun a => v.flatMap fun b =>
    if a < b then
    let rest := without v a b
    let n := rest.length
    let cv := cover m rest
    let both := a &&& b
    [both,a ||| b,a ^^^ both,b ^^^ both].flatMap fun z =>
      if z == 0 || v.contains z then [] else
      let base := separation m z ||| cv
      let xa := separation m a
      let xb := separation m b
      let k := fun (ka kb : Bool) =>
        if 1+n+ka.toNat+kb.toNat ≤ f+1 && enough m ((base ||| (if ka then xa else 0)) ||| (if kb then xb else 0)) then
          [z::save ka a (save kb b rest)] else []
      k false false ++ k true false ++ k false true ++ k true true
    else []

theorem l2Any (m f : ℕ) (v : List ℕ) (go : List ℕ → Bool) :
    anyGate m f go v = (l2Children m f v).any go := by
  simp only [anyGate,l2Children,List.any_flatMap]
  apply congrArg (List.any v); funext a
  apply congrArg (List.any v); funext b
  by_cases ab : a<b
  · simp only [pairStep,ab,ite_true,List.any_flatMap,
      List.any_cons,List.any_nil,Bool.or_false]
    have gate (z : ℕ) : gateStep m f go v (without v a b) (without v a b).length (cover m (without v a b)) a b z =
        ((if z == 0 || v.contains z then [] else
          let k := fun (ka kb : Bool) => if 1+(without v a b).length+ka.toNat+kb.toNat ≤ f+1 &&
              enough m (((separation m z ||| cover m (without v a b)) ||| (if ka then separation m a else 0)) ||| (if kb then separation m b else 0)) then
              [z::save ka a (save kb b (without v a b))] else []
          k false false ++ k true false ++ k false true ++ k true true) : List (List ℕ)).any go := by
      have sel (c : Prop) [Decidable c] (w : List ℕ) : (if c then [w] else []).any go = (decide c && go w) := by by_cases h : c <;> simp [h]
      by_cases h : z=0 <;> by_cases j : z∈v <;> simp [gateStep,h,j,optionStep,sel,bne_iff_ne,Bool.or_assoc,Bool.and_assoc]
    simp only [gate,Bool.or_assoc,ite_true]
  · simp [pairStep,ab]

theorem l2Branch {m f : ℕ} {v : List ℕ} (nd : v.Nodup) (no : terminal m v = false)
    (closed : ∀ u∈l2Children m f v, u.Nodup → Ban m f u) : Ban m (f+1) v := by
  intro n hn live
  cases n with
  | zero =>
    rw [Live] at live
    obtain ⟨a,rep,g,_⟩ := live
    have := ends g v (List.mem_toFinset.mp (rep ▸ Finset.mem_singleton_self a)); simp_all
  | succ n =>
    rw [Live] at live
    obtain ⟨U,a,b,d,rep,hd,_,_,ab,fr,tail⟩ := live
    have yes := @transition m f n U a b d v (fun u => !(l2Children m f v).contains u) hd ab fr rep nd (by omega) tail (by
      intro u hu nu
      simp
      intro h
      exact closed u h nu n (by omega) (hu.symm ▸ tail))
    rw [l2Any,List.any_eq_true] at yes
    obtain ⟨x,hx,bad⟩ := yes
    simp [hx] at bad

def l2Subs (f : ℕ) (v : List ℕ) := v.sublists.filter (fun u => u.length≤f+1 && enough 208 (cover 208 u))

theorem l2Wide {f : ℕ} {v : List ℕ} (nd : v.Nodup)
    (closed : ∀ u∈l2Subs f v, u.Nodup → Ban 208 f u) : Wide 208 f v := by
  rintro ⟨n,S,lim,live,sub⟩
  let u := v.filter (fun x => decide (x∈S))
  have eq : u.toFinset=S := by ext x; simp [u]; exact fun hx => sub _ hx
  have nd' : u.Nodup := nd.filter _
  have len := liveSize live
  rw [←eq,List.toFinset_card_of_nodup nd'] at len
  have cap : u.length ≤ f+1 := by omega
  have cov := enoughLive live u eq
  have ms : u∈v.sublists := List.mem_sublists.mpr List.filter_sublist
  exact closed u (by simp [l2Subs,ms,cap,cov]) nd' n lim (eq.symm ▸ live)

def l2IH (s : ℕ) := ∀ t : Fin 127, t.val<s → 0<lb t.val → Wide 208 (lb t.val-1) (basis t.val)

abbrev L2Cell := ℕ × ℕ × Bool × List ℕ × ℕ
def L2Cell.s (c : L2Cell) := c.1
def L2Cell.f (c : L2Cell) := c.2.1
def L2Cell.wide (c : L2Cell) := c.2.2.1
def L2Cell.av (c : L2Cell) := c.2.2.2.1
def L2Cell.tape (c : L2Cell) := c.2.2.2.2

def L2Cell.claim (c : L2Cell) := l2IH c.s → if c.wide then Wide 208 c.f c.av else Ban 208 c.f c.av

def l2Proj (s : ℕ) (h : s < 127) : Projection 208 208 := pinchProj 208 (rowsMask s) (firstRow s)
  (by have hh : ∀ t : Fin 127, rowsMask t.val < 2^208 := by decide +kernel
      exact hh ⟨s,h⟩)
  (by have hh : ∀ t : Fin 127, firstRow t.val < 208 := by decide +kernel
      exact hh ⟨s,h⟩)

def l2Extra (av : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, c =>
    match av[c % 16]?, av[(c >>> 4) % 16]? with
    | some a, some b =>
      let z := combine ((c >>> 8) % 4) a b
      z :: l2Extra (av++[z]) n (c >>> 10)
    | _, _ => []

theorem l2ExtraOK (av n c) : extraTest av (l2Extra av n c)=true := by
  induction n generalizing av c with
  | zero => rfl
  | succ n ih =>
    simp only [l2Extra]; split
    · rename_i a b ha hb
      simp only [extraTest, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
      exact ⟨⟨a,List.mem_of_getElem? ha,b,List.mem_of_getElem? hb,_,Nat.mod_lt _ (by decide),rfl⟩,ih _ _⟩
    · rfl

abbrev L2Rule := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ

def l2RT (r : L2Rule) := r.1
def l2RM (r : L2Rule) := r.2.1
def l2RB (r : L2Rule) := r.2.2.1
def l2RF (r : L2Rule) := r.2.2.2.1
def l2RG (r : L2Rule) := r.2.2.2.2.1
def l2RP (r : L2Rule) := r.2.2.2.2.2

def l2RCert (r : L2Rule) :=
  let t := l2RT r
  let ma := rowsMask t
  let ex := l2Extra (basis t) (l2RF r) (l2RG r)
  t < 127 && 0 < lb t && l2RB r == lb t-1 && l2RM r == ma ||| (ma <<< 208) &&
    (l2RM r).testBit (firstRow t) && (l2RM r).testBit (208+firstRow t) &&
    ex.length ≤ l2RF r && (l2RP r).all (fun y => (basis t ++ ex).contains (normaliser t y))

def l2RuleTest (r : L2Rule) (s f : ℕ) (v : List ℕ) :=
  let w := v.map (fun x => x &&& l2RM r)
  l2RT r < s && f + l2RF r ≤ l2RB r + w.count 0 && w.all (fun y => y == 0 || (l2RP r).contains y)

theorem l2Norm (t m : ℕ) (hm : m = rowsMask t ||| (rowsMask t <<< 208))
    (b : m.testBit (firstRow t) = true) (c : m.testBit (208+firstRow t) = true) (x : ℕ) :
    normaliser t (x &&& m) = normaliser t x := by
  simp only [normaliser,Nat.testBit_and,b,c,Bool.and_true,←hm,Nat.and_assoc,Nat.and_self]

theorem l2Zeros (t m : ℕ) (agree : ∀ x, normaliser t (x &&& m)=normaliser t x) (v : List ℕ) :
    (v.map (fun x => x &&& m)).count 0 ≤ (v.map (normaliser t)).count 0 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    by_cases z : a &&& m = 0
    · have other : normaliser t a = 0 := by rw [←agree,z]; simp [normaliser]
      simpa [z,other] using ih
    · by_cases other : normaliser t a = 0 <;> simp [z,other] <;> omega

theorem l2RuleOK {r s f v} (cert : l2RCert r=true) (ih : l2IH s) (nd : List.Nodup v) (h : l2RuleTest r s f v=true) : Ban 208 f v := by
  simp only [l2RCert,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨lt,pos⟩,bud⟩,mask⟩,b⟩,c⟩,len⟩,all⟩ := cert
  have agr := l2Norm _ _ mask b c
  simp only [l2RuleTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_map,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨⟨ls,cost⟩,ok⟩ := h
  apply cutTest_ok (l2Proj _ lt) (ih ⟨_,lt⟩ ls pos) nd (extra:=l2Extra (basis (l2RT r)) (l2RF r) (l2RG r))
  simp only [cutTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_map,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem]
  refine ⟨⟨?_,?_⟩,l2ExtraOK ..⟩
  · change f+_≤lb (l2RT r)-1+(v.map (normaliser (l2RT r))).count 0
    have := l2Zeros _ _ agr v; omega
  · rintro _ ⟨x,hx,rfl⟩
    change normaliser (l2RT r) x=0 ∨ _
    rw [←agr x]
    rcases ok _ ⟨x,hx,rfl⟩ with z|mem
    · left; rw [z]; simp [normaliser]
    · right
      change normaliser (l2RT r) x ∈ _
      rw [←agr x]; exact all _ mem

def doubleRows (s : ℕ) : ℕ :=
  let m := rowsMask s
  m ||| (m <<< 208)
def l2M0 : ℕ := doubleRows 5
def l2M1 : ℕ := doubleRows 69
def l2M2 : ℕ := doubleRows 42
def l2M3 : ℕ := doubleRows 98
def l2M4 : ℕ := doubleRows 97
def l2M5 : ℕ := doubleRows 103
def l2M6 : ℕ := doubleRows 82
def l2M7 : ℕ := doubleRows 21
def l2M8 : ℕ := doubleRows 79
def l2M9 : ℕ := doubleRows 107
def l2M10 : ℕ := doubleRows 47
def l2M11 : ℕ := doubleRows 81
def l2M12 : ℕ := doubleRows 99
def l2M13 : ℕ := doubleRows 71
def l2M14 : ℕ := doubleRows 23
def l2M15 : ℕ := doubleRows 83
def l2M16 : ℕ := doubleRows 84
def l2M17 : ℕ := doubleRows 102
def l2M18 : ℕ := doubleRows 109
def l2M19 : ℕ := doubleRows 101
def l2M20 : ℕ := doubleRows 85
def l2M21 : ℕ := doubleRows 110
def l2M22 : ℕ := doubleRows 106
def l2M23 : ℕ := doubleRows 43
def l2M24 : ℕ := doubleRows 105
def l2M25 : ℕ := doubleRows 31
def l2M26 : ℕ := doubleRows 114
def l2M27 : ℕ := doubleRows 39
def l2M28 : ℕ := doubleRows 87
def l2M29 : ℕ := doubleRows 75
def l2M30 : ℕ := doubleRows 91
def l2M31 : ℕ := doubleRows 113
def l2M32 : ℕ := doubleRows 90
def l2M33 : ℕ := doubleRows 62
def l2M34 : ℕ := doubleRows 55
def l2M35 : ℕ := doubleRows 115
def l2M36 : ℕ := doubleRows 95
def l2M37 : ℕ := doubleRows 53
def l2M38 : ℕ := doubleRows 117
def l2M39 : ℕ := doubleRows 125
def l2M40 : ℕ := doubleRows 118
def l2M41 : ℕ := doubleRows 86
def l2M42 : ℕ := doubleRows 122
def l2M43 : ℕ := doubleRows 63
def l2M44 : ℕ := doubleRows 126
def l2M45 : ℕ := doubleRows 94
def l2M46 : ℕ := doubleRows 111
def l2M47 : ℕ := doubleRows 123
def l2M48 : ℕ := doubleRows 108
def l2M49 : ℕ := doubleRows 116
def l2M50 : ℕ := doubleRows 121
def l2M51 : ℕ := doubleRows 119
def l2M52 : ℕ := doubleRows 78
def l2M53 : ℕ := doubleRows 27
def l2M54 : ℕ := doubleRows 30
def l2M55 : ℕ := doubleRows 45
def l2M56 : ℕ := doubleRows 61
def l2M57 : ℕ := doubleRows 58
def l2M58 : ℕ := doubleRows 59
def l2M59 : ℕ := doubleRows 54
def l2M60 : ℕ := doubleRows 15
def l2M61 : ℕ := doubleRows 19
def l2M62 : ℕ := doubleRows 51
def l2M63 : ℕ := doubleRows 93
def l2M64 : ℕ := doubleRows 26
def l2M65 : ℕ := doubleRows 74
def l2M66 : ℕ := doubleRows 22
def l2M67 : ℕ := doubleRows 70
def l2M68 : ℕ := doubleRows 67
def l2M69 : ℕ := doubleRows 89
def l2M70 : ℕ := doubleRows 92
def l2M71 : ℕ := doubleRows 35
def l2M72 : ℕ := doubleRows 77
def l2M73 : ℕ := doubleRows 46
def l2M74 : ℕ := doubleRows 41
def l2M75 : ℕ := doubleRows 104
def l2M76 : ℕ := doubleRows 100
def l2M77 : ℕ := doubleRows 37
def l2M78 : ℕ := doubleRows 127
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2Sp (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 120)) &&& (fromWords [31,0,255])
  let x := (x ||| (x <<< 60)) &&& (fromWords [1,15,15,15])
  let x := (x ||| (x <<< 30)) &&& (fromWords [1,0x300000003,0x300000003,0x300000003])
  let x := (x ||| (x <<< 15)) &&& (fromWords [1,0x1000100010001,0x1000100010001,0x1000100010001])
  x
def l2Flat (v : ℕ) := (l2Sp (v &&& 8191) * 65535) ||| (((v >>> 13) * (fromWords [1,0x1000100010001,0x1000100010001,0x1000100010001])) <<< 208)
def l2Key (m v : ℕ) := l2Flat v &&& m
def k4 : ℕ := l2Key l2M1 134219008
def k7 : ℕ := l2Key l2M2 16777408
def k10 : ℕ := l2Key l2M3 134222336
def k13 : ℕ := l2Key l2M4 134222080
def k15 : ℕ := l2Key l2M5 361024
def k17 : ℕ := l2Key l2M5 50335840
def k18 : ℕ := l2Key l2M5 134223616
def k21 : ℕ := l2Key l2M6 134220288
def k22 : ℕ := l2Key l2M5 377697
def k25 : ℕ := l2Key l2M7 4194324
def k27 : ℕ := l2Key l2M8 360962
def k29 : ℕ := l2Key l2M8 272105474
def k30 : ℕ := l2Key l2M8 402654976
def k31 : ℕ := l2Key l2M5 50730081
def k32 : ℕ := l2Key l2M9 1130784
def k35 : ℕ := l2Key l2M9 16781536
def k36 : ℕ := l2Key l2M9 402658048
def k37 : ℕ := l2Key l2M9 1164130
def k39 : ℕ := l2Key l2M10 360514
def k41 : ℕ := l2Key l2M10 3670146
def k42 : ℕ := l2Key l2M10 50331872
def k45 : ℕ := l2Key l2M11 134220032
def k46 : ℕ := l2Key l2M10 52822241
def k47 : ℕ := l2Key l2M9 404231042
def k48 : ℕ := l2Key l2M8 406324994
def k50 : ℕ := l2Key l2M12 98880
def k52 : ℕ := l2Key l2M12 134222592
def k54 : ℕ := l2Key l2M13 360960
def k56 : ℕ := l2Key l2M13 134219520
def k58 : ℕ := l2Key l2M14 360456
def k60 : ℕ := l2Key l2M14 4194332
def k61 : ℕ := l2Key l2M8 1426179
def k63 : ℕ := l2Key l2M15 98824
def k65 : ℕ := l2Key l2M15 134220544
def k68 : ℕ := l2Key l2M16 134220800
def k70 : ℕ := l2Key l2M17 33948672
def k72 : ℕ := l2Key l2M17 134223360
def k75 : ℕ := l2Key l2M18 272105600
def k76 : ℕ := l2Key l2M18 50335904
def k77 : ℕ := l2Key l2M18 402658560
def k80 : ℕ := l2Key l2M19 50335776
def k81 : ℕ := l2Key l2M19 134223104
def k84 : ℕ := l2Key l2M20 4196372
def k85 : ℕ := l2Key l2M20 134221056
def k86 : ℕ := l2Key l2M20 134352145
def k87 : ℕ := l2Key l2M10 1425507
def k89 : ℕ := l2Key l2M21 36045824
def k91 : ℕ := l2Key l2M21 50335936
def k92 : ℕ := l2Key l2M21 402658816
def k95 : ℕ := l2Key l2M22 16781504
def k96 : ℕ := l2Key l2M22 402657792
def k97 : ℕ := l2Key l2M8 2590211
def k98 : ℕ := l2Key l2M23 1130528
def k101 : ℕ := l2Key l2M23 16777440
def k103 : ℕ := l2Key l2M24 270008448
def k105 : ℕ := l2Key l2M24 402657536
def k106 : ℕ := l2Key l2M18 406328704
def k107 : ℕ := l2Key l2M21 52827328
def k108 : ℕ := l2Key l2M10 1572994
def k109 : ℕ := l2Key l2M8 272187651
def k111 : ℕ := l2Key l2M25 360458
def k113 : ℕ := l2Key l2M25 12058626
def k114 : ℕ := l2Key l2M25 12582940
def k120 : ℕ := l2Key l2M10 3752099
def k121 : ℕ := l2Key l2M20 4328469
def k122 : ℕ := l2Key l2M18 272122273
def k124 : ℕ := l2Key l2M27 360512
def k126 : ℕ := l2Key l2M27 50331744
def k128 : ℕ := l2Key l2M28 360968
def k130 : ℕ := l2Key l2M28 4196380
def k131 : ℕ := l2Key l2M28 134221568
def k132 : ℕ := l2Key l2M28 134614801
def k133 : ℕ := l2Key l2M18 52565153
def k134 : ℕ := l2Key l2M29 1130752
def k137 : ℕ := l2Key l2M29 402653952
def k138 : ℕ := l2Key l2M30 1130756
def k141 : ℕ := l2Key l2M30 12584972
def k142 : ℕ := l2Key l2M30 402656000
def k143 : ℕ := l2Key l2M30 412617474
def k144 : ℕ := l2Key l2M20 148757
def k148 : ℕ := l2Key l2M31 134224128
def k149 : ℕ := l2Key l2M21 405280386
def k150 : ℕ := l2Key l2M21 36079170
def k151 : ℕ := l2Key l2M10 36143171
def k152 : ℕ := l2Key l2M20 138415380
def k153 : ℕ := l2Key l2M20 4213013
def k154 : ℕ := l2Key l2M20 134237445
def k157 : ℕ := l2Key l2M32 12584968
def k158 : ℕ := l2Key l2M32 402655744
def k160 : ℕ := l2Key l2M33 36044816
def k162 : ℕ := l2Key l2M33 79691800
def k164 : ℕ := l2Key l2M33 44957842
def k165 : ℕ := l2Key l2M13 377601
def k168 : ℕ := l2Key l2M34 360520
def k170 : ℕ := l2Key l2M34 71303196
def k171 : ℕ := l2Key l2M34 117440608
def k172 : ℕ := l2Key l2M28 138415900
def k174 : ℕ := l2Key l2M35 98888
def k176 : ℕ := l2Key l2M35 83890272
def k177 : ℕ := l2Key l2M35 134224640
def k178 : ℕ := l2Key l2M10 37617795
def k180 : ℕ := l2Key l2M28 4590621
def k181 : ℕ := l2Key l2M28 134303493
def k183 : ℕ := l2Key l2M36 360970
def k185 : ℕ := l2Key l2M36 280494082
def k186 : ℕ := l2Key l2M36 12584988
def k187 : ℕ := l2Key l2M36 402657024
def k188 : ℕ := l2Key l2M36 405147409
def k189 : ℕ := l2Key l2M36 415108883
def k190 : ℕ := l2Key l2M28 4278557
def k193 : ℕ := l2Key l2M37 71303188
def k197 : ℕ := l2Key l2M38 71305236
def k198 : ℕ := l2Key l2M38 117444640
def k199 : ℕ := l2Key l2M38 134225152
def k200 : ℕ := l2Key l2M38 167910673
def k207 : ℕ := l2Key l2M39 438443281
def k208 : ℕ := l2Key l2M39 448404881
def k209 : ℕ := l2Key l2M28 377613
def k210 : ℕ := l2Key l2M28 493081
def k212 : ℕ := l2Key l2M5 34047553
def k213 : ℕ := l2Key l2M5 134305569
def k214 : ℕ := l2Key l2M28 476437
def k215 : ℕ := l2Key l2M17 50730048
def k217 : ℕ := l2Key l2M40 33948688
def k219 : ℕ := l2Key l2M40 117444672
def k220 : ℕ := l2Key l2M40 134225408
def k231 : ℕ := l2Key l2M8 394241
def k233 : ℕ := l2Key l2M43 360522
def k235 : ℕ := l2Key l2M43 12058754
def k236 : ℕ := l2Key l2M43 79691804
def k237 : ℕ := l2Key l2M43 117440736
def k238 : ℕ := l2Key l2M43 46006419
def k245 : ℕ := l2Key l2M44 438705680
def k246 : ℕ := l2Key l2M44 447618706
def k248 : ℕ := l2Key l2M45 2491408
def k250 : ℕ := l2Key l2M45 12584984
def k251 : ℕ := l2Key l2M45 402656768
def k253 : ℕ := l2Key l2M10 33947649
def k254 : ℕ := l2Key l2M23 1163362
def k257 : ℕ := l2Key l2M46 361026
def k259 : ℕ := l2Key l2M46 272105602
def k260 : ℕ := l2Key l2M46 50335968
def k261 : ℕ := l2Key l2M46 402659072
def k262 : ℕ := l2Key l2M46 406329218
def k263 : ℕ := l2Key l2M46 404231042
def k264 : ℕ := l2Key l2M43 1425519
def k265 : ℕ := l2Key l2M25 2588699
def k266 : ℕ := l2Key l2M25 1425423
def k267 : ℕ := l2Key l2M47 1130788
def k270 : ℕ := l2Key l2M47 79693836
def k271 : ℕ := l2Key l2M47 83890400
def k272 : ℕ := l2Key l2M47 402660096
def k273 : ℕ := l2Key l2M47 412621698
def k274 : ℕ := l2Key l2M9 270090658
def k275 : ℕ := l2Key l2M25 16252958
def k280 : ℕ := l2Key l2M33 8913026
def k281 : ℕ := l2Key l2M30 282593294
def k283 : ℕ := l2Key l2M5 184555360
def k288 : ℕ := l2Key l2M47 1164142
def k291 : ℕ := l2Key l2M9 419435488
def k292 : ℕ := l2Key l2M36 414715650
def k293 : ℕ := l2Key l2M36 412617474
def k294 : ℕ := l2Key l2M20 1024
def k296 : ℕ := l2Key l2M50 278397056
def k298 : ℕ := l2Key l2M50 83890336
def k299 : ℕ := l2Key l2M50 402659584
def k302 : ℕ := l2Key l2M9 16880354
def k303 : ℕ := l2Key l2M10 16777440
def k305 : ℕ := l2Key l2M45 283641882
def k306 : ℕ := l2Key l2M45 413666818
def k308 : ℕ := l2Key l2M8 270008322
def k309 : ℕ := l2Key l2M8 405145345
def k310 : ℕ := l2Key l2M30 1164046
def k311 : ℕ := l2Key l2M36 280888339
def k312 : ℕ := l2Key l2M36 12451859
def k313 : ℕ := l2Key l2M24 404230528
def k315 : ℕ := l2Key l2M51 361032
def k317 : ℕ := l2Key l2M51 71305244
def k318 : ℕ := l2Key l2M51 117444704
def k319 : ℕ := l2Key l2M51 134225664
def k320 : ℕ := l2Key l2M51 168173329
def k321 : ℕ := l2Key l2M46 438703873
def k322 : ℕ := l2Key l2M46 440276867
def k323 : ℕ := l2Key l2M20 134220032
def k324 : ℕ := l2Key l2M40 121641048
def k325 : ℕ := l2Key l2M44 413671042
def k326 : ℕ := l2Key l2M44 411572866
def k327 : ℕ := l2Key l2M40 33982040
def k328 : ℕ := l2Key l2M39 314180753
def k329 : ℕ := l2Key l2M39 45744273
def k330 : ℕ := l2Key l2M20 132112
def k331 : ℕ := l2Key l2M20 132097
def k332 : ℕ := l2Key l2M39 414719360
def k333 : ℕ := l2Key l2M39 412621184
def k335 : ℕ := l2Key l2M28 134221312
def k336 : ℕ := l2Key l2M28 134219520
def k340 : ℕ := l2Key l2M28 393233
def k341 : ℕ := l2Key l2M10 2490369
def k342 : ℕ := l2Key l2M9 286789858
def k343 : ℕ := l2Key l2M45 2524698
def k344 : ℕ := l2Key l2M10 294978
def k345 : ℕ := l2Key l2M18 36848929
def k346 : ℕ := l2Key l2M37 121634868
def k347 : ℕ := l2Key l2M51 117838961
def k348 : ℕ := l2Key l2M51 252059505
def k349 : ℕ := l2Key l2M46 306054275
def k350 : ℕ := l2Key l2M46 37617795
def k351 : ℕ := l2Key l2M36 2590235
def k353 : ℕ := l2Key l2M10 54001890
def k354 : ℕ := l2Key l2M46 52827361
def k357 : ℕ := l2Key l2M52 2491392
def k359 : ℕ := l2Key l2M52 402654720
def k361 : ℕ := l2Key l2M38 121641012
def k362 : ℕ := l2Key l2M46 36144707
def k364 : ℕ := l2Key l2M38 117576753
def k365 : ℕ := l2Key l2M18 452990368
def k366 : ℕ := l2Key l2M38 33685521
def k368 : ℕ := l2Key l2M38 134241573
def k369 : ℕ := l2Key l2M51 34047577
def k370 : ℕ := l2Key l2M51 168271705
def k371 : ℕ := l2Key l2M21 452990656
def k372 : ℕ := l2Key l2M38 71321909
def k373 : ℕ := l2Key l2M38 205528340
def k374 : ℕ := l2Key l2M8 403785473
def k377 : ℕ := l2Key l2M8 271056898
def k380 : ℕ := l2Key l2M18 51401121
def k383 : ℕ := l2Key l2M8 134219520
def k384 : ℕ := l2Key l2M53 1130500
def k387 : ℕ := l2Key l2M53 12582924
def k388 : ℕ := l2Key l2M25 9961474
def k391 : ℕ := l2Key l2M36 1426191
def k392 : ℕ := l2Key l2M39 119674033
def k394 : ℕ := l2Key l2M8 3670018
def k395 : ℕ := l2Key l2M10 98370
def k397 : ℕ := l2Key l2M10 51462369
def k398 : ℕ := l2Key l2M47 96475372
def k399 : ℕ := l2Key l2M43 119931121
def k400 : ℕ := l2Key l2M43 36143195
def k401 : ℕ := l2Key l2M28 509725
def k402 : ℕ := l2Key l2M21 271352514
def k405 : ℕ := l2Key l2M38 134224896
def k406 : ℕ := l2Key l2M46 1426275
def k407 : ℕ := l2Key l2M44 313394322
def k408 : ℕ := l2Key l2M44 44957842
def k410 : ℕ := l2Key l2M10 4030658
def k412 : ℕ := l2Key l2M54 2490384
def k414 : ℕ := l2Key l2M54 12582936
def k419 : ℕ := l2Key l2M25 13713437
def k420 : ℕ := l2Key l2M25 15073309
def k421 : ℕ := l2Key l2M18 16673
def k424 : ℕ := l2Key l2M44 119936208
def k427 : ℕ := l2Key l2M8 295426
def k428 : ℕ := l2Key l2M21 402953794
def k432 : ℕ := l2Key l2M56 12058752
def k434 : ℕ := l2Key l2M56 117440672
def k442 : ℕ := l2Key l2M10 2621570
def k443 : ℕ := l2Key l2M44 36079194
def k444 : ℕ := l2Key l2M30 415238924
def k449 : ℕ := l2Key l2M18 33686529
def k450 : ℕ := l2Key l2M18 270008448
def k451 : ℕ := l2Key l2M8 2229249
def k452 : ℕ := l2Key l2M13 132097
def k453 : ℕ := l2Key l2M23 524418
def k459 : ℕ := l2Key l2M45 415239704
def k461 : ℕ := l2Key l2M18 438441217
def k462 : ℕ := l2Key l2M35 115564
def k463 : ℕ := l2Key l2M43 130023676
def k467 : ℕ := l2Key l2M21 33346
def k468 : ℕ := l2Key l2M5 295488
def k469 : ℕ := l2Key l2M5 168171265
def k471 : ℕ := l2Key l2M8 403015426
def k473 : ℕ := l2Key l2M40 205528600
def k474 : ℕ := l2Key l2M47 9961602
def k475 : ℕ := l2Key l2M43 9961602
def k476 : ℕ := l2Key l2M10 81953
def k477 : ℕ := l2Key l2M5 34030881
def k478 : ℕ := l2Key l2M21 321392834
def k481 : ℕ := l2Key l2M30 13715724
def k482 : ℕ := l2Key l2M30 403786500
def k484 : ℕ := l2Key l2M17 33344
def k487 : ℕ := l2Key l2M21 33948672
def k488 : ℕ := l2Key l2M21 268959874
def k489 : ℕ := l2Key l2M35 88086636
def k492 : ℕ := l2Key l2M20 134219008
def k493 : ℕ := l2Key l2M20 131089
def k494 : ℕ := l2Key l2M32 33288
def k495 : ℕ := l2Key l2M8 98818
def k500 : ℕ := l2Key l2M5 134219520
def k502 : ℕ := l2Key l2M51 134224640
def k505 : ℕ := l2Key l2M45 15076376
def k506 : ℕ := l2Key l2M45 405147152
def k507 : ℕ := l2Key l2M9 1065248
def k508 : ℕ := l2Key l2M40 117838928
def k509 : ℕ := l2Key l2M51 33947665
def k514 : ℕ := l2Key l2M28 134220544
def k515 : ℕ := l2Key l2M20 4194324
def k520 : ℕ := l2Key l2M47 402758474
def k521 : ℕ := l2Key l2M47 486546400
def k523 : ℕ := l2Key l2M28 394241
def k524 : ℕ := l2Key l2M28 4196364
def k525 : ℕ := l2Key l2M20 134220800
def k528 : ℕ := l2Key l2M5 50696800
def k529 : ℕ := l2Key l2M5 50418017
def k530 : ℕ := l2Key l2M10 50692322
def k533 : ℕ := l2Key l2M59 33947664
def k543 : ℕ := l2Key l2M18 3670144
def k545 : ℕ := l2Key l2M10 37175329
def k546 : ℕ := l2Key l2M9 403788576
def k547 : ℕ := l2Key l2M10 50331840
def k548 : ℕ := l2Key l2M18 134223104
def k549 : ℕ := l2Key l2M9 402756418
def k550 : ℕ := l2Key l2M5 134584128
def k551 : ℕ := l2Key l2M38 121773109
def k552 : ℕ := l2Key l2M36 1065221
def k553 : ℕ := l2Key l2M36 295434
def k554 : ℕ := l2Key l2M36 414060050
def k555 : ℕ := l2Key l2M36 403017482
def k556 : ℕ := l2Key l2M39 532290993
def k559 : ℕ := l2Key l2M36 415207195
def k561 : ℕ := l2Key l2M20 4196356
def k565 : ℕ := l2Key l2M8 272466434
def k566 : ℕ := l2Key l2M9 270107330
def k567 : ℕ := l2Key l2M9 17912288
def k570 : ℕ := l2Key l2M46 295490
def k571 : ℕ := l2Key l2M46 439228034
def k572 : ℕ := l2Key l2M46 403019586
def k573 : ℕ := l2Key l2M46 452990944
def k574 : ℕ := l2Key l2M39 130029748
def k576 : ℕ := l2Key l2M47 483924878
def k577 : ℕ := l2Key l2M28 4194332
def k580 : ℕ := l2Key l2M20 4196368
def k584 : ℕ := l2Key l2M21 2491392
def k585 : ℕ := l2Key l2M21 16781504
def k587 : ℕ := l2Key l2M17 134222336
def k588 : ℕ := l2Key l2M5 134223360
def k593 : ℕ := l2Key l2M39 520101280
def k594 : ℕ := l2Key l2M44 130029784
def k597 : ℕ := l2Key l2M28 4196376
def k598 : ℕ := l2Key l2M28 81925
def k599 : ℕ := l2Key l2M20 16641
def k600 : ℕ := l2Key l2M47 411572866
def k602 : ℕ := l2Key l2M44 520101568
def k603 : ℕ := l2Key l2M44 531504850
def k605 : ℕ := l2Key l2M46 440375235
def k607 : ℕ := l2Key l2M28 82177
def k611 : ℕ := l2Key l2M20 16389
def k613 : ℕ := l2Key l2M24 16672
def k616 : ℕ := l2Key l2M18 271057024
def k617 : ℕ := l2Key l2M5 394241
def k618 : ℕ := l2Key l2M5 16781408
def k619 : ℕ := l2Key l2M21 50331840
def k620 : ℕ := l2Key l2M18 322441376
def k621 : ℕ := l2Key l2M18 402654464
def k629 : ℕ := l2Key l2M21 438703616
def k630 : ℕ := l2Key l2M8 402654464
def k632 : ℕ := l2Key l2M40 168173072
def k633 : ℕ := l2Key l2M51 377709
def k634 : ℕ := l2Key l2M43 12451859
def k635 : ℕ := l2Key l2M47 412617474
def k636 : ℕ := l2Key l2M43 45744273
def k637 : ℕ := l2Key l2M47 412621184
def k638 : ℕ := l2Key l2M43 44957842
def k639 : ℕ := l2Key l2M20 16644
def k641 : ℕ := l2Key l2M25 3670018
def k642 : ℕ := l2Key l2M28 98824
def k643 : ℕ := l2Key l2M9 1572994
def k644 : ℕ := l2Key l2M21 35783680
def k646 : ℕ := l2Key l2M18 2229249
def k647 : ℕ := l2Key l2M18 16781472
def k648 : ℕ := l2Key l2M9 134222592
def k650 : ℕ := l2Key l2M46 457054179
def k651 : ℕ := l2Key l2M44 447651546
def k654 : ℕ := l2Key l2M28 295432
def k659 : ℕ := l2Key l2M40 33947664
def k662 : ℕ := l2Key l2M28 82180
def k663 : ℕ := l2Key l2M28 394256
def k665 : ℕ := l2Key l2M21 2621570
def k668 : ℕ := l2Key l2M21 134223360
def k669 : ℕ := l2Key l2M5 81953
def k671 : ℕ := l2Key l2M10 1163362
def k673 : ℕ := l2Key l2M36 402656000
def k676 : ℕ := l2Key l2M46 440358819
def k678 : ℕ := l2Key l2M43 46104795
def k679 : ℕ := l2Key l2M43 129892595
def k680 : ℕ := l2Key l2M51 121641084
def k686 : ℕ := l2Key l2M25 11010050
def k688 : ℕ := l2Key l2M13 134219008
def k693 : ℕ := l2Key l2M9 16781472
def k694 : ℕ := l2Key l2M38 16676
def k695 : ℕ := l2Key l2M38 33686544
def k696 : ℕ := l2Key l2M36 2490385
def k697 : ℕ := l2Key l2M36 1024
def k698 : ℕ := l2Key l2M51 16677
def k699 : ℕ := l2Key l2M51 295496
def k712 : ℕ := l2Key l2M28 115468
def k715 : ℕ := l2Key l2M28 427544
def k726 : ℕ := l2Key l2M5 134222592
def k727 : ℕ := l2Key l2M9 16781408
def k731 : ℕ := l2Key l2M36 9961474
def k733 : ℕ := l2Key l2M51 134221568
def k734 : ℕ := l2Key l2M51 134225152
def k735 : ℕ := l2Key l2M51 168173072
def k738 : ℕ := l2Key l2M36 12058626
def k741 : ℕ := l2Key l2M51 134222592
def k742 : ℕ := l2Key l2M51 134224384
def k744 : ℕ := l2Key l2M38 134224128
def k756 : ℕ := l2Key l2M14 4194324
def k784 : ℕ := l2Key l2M28 1024
def k797 : ℕ := l2Key l2M51 262656
def k800 : ℕ := l2Key l2M51 257
def k802 : ℕ := l2Key l2M51 251666272
def k803 : ℕ := l2Key l2M51 33558528
def k809 : ℕ := l2Key l2M51 134586184
def k810 : ℕ := l2Key l2M51 1
def k812 : ℕ := l2Key l2M51 33948688
def k813 : ℕ := l2Key l2M51 134225408
def k818 : ℕ := l2Key l2M51 50335840
def k830 : ℕ := l2Key l2M36 278396930
def k833 : ℕ := l2Key l2M51 134223616
def k838 : ℕ := l2Key l2M51 71303196
def k841 : ℕ := l2Key l2M51 205528860
def k850 : ℕ := l2Key l2M36 98826
abbrev LCR := { p : Bool × (ℕ → ℕ → List ℕ → Bool) // ∀ s f v,
  p.1=true → l2IH s → List.Nodup v → p.2 s f v=true → Ban 208 f v }
def lcFab (r : L2Rule) : LCR := ⟨(l2RCert r,l2RuleTest r),fun _ _ _ c ih nd h => l2RuleOK c ih nd h⟩
def lcVide : LCR := ⟨(false,fun _ _ _ => false),by simp⟩
def l2Q0 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨5,l2M0,0,n,g,[(l2Key l2M0 16385),(l2Key l2M0 131073)]++u⟩
def l2Q1 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨69,l2M1,3,n,g,[(l2Key l2M1 16641),(l2Key l2M1 132097),k4]++u⟩
def l2Q2 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨42,l2M2,3,n,g,[(l2Key l2M2 32834),(l2Key l2M2 524418),k7]++u⟩
def l2Q3 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨98,l2M3,3,n,g,[(l2Key l2M3 33344),(l2Key l2M3 16781376),k10]++u⟩
def l2Q4 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨97,l2M4,3,n,g,[(l2Key l2M4 16672),(l2Key l2M4 16781344),k13]++u⟩
def l2Q5 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨103,l2M5,6,n,g,[(l2Key l2M5 82209),k15,(l2Key l2M5 33948673),k17,k18]++u⟩
def l2Q6 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨82,l2M6,3,n,g,[(l2Key l2M6 33288),(l2Key l2M6 4196360),k21]++u⟩
def l2Q7 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨21,l2M7,3,n,g,[(l2Key l2M7 16389),(l2Key l2M7 131089),k25]++u⟩
def l2Q8 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨79,l2M8,6,n,g,[(l2Key l2M8 1130753),k27,(l2Key l2M8 2491393),k29,k30]++u⟩
def l2Q9 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨107,l2M9,6,n,g,[k32,(l2Key l2M9 98882),(l2Key l2M9 270008450),k35,k36]++u⟩
def l2Q10 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨47,l2M10,6,n,g,[(l2Key l2M10 1130529),k39,(l2Key l2M10 36044801),k41,k42]++u⟩
def l2Q11 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨81,l2M11,3,n,g,[(l2Key l2M11 16644),(l2Key l2M11 4196356),k45]++u⟩
def l2Q12 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨99,l2M12,4,n,g,[(l2Key l2M12 82208),k50,(l2Key l2M12 16781408),k52]++u⟩
def l2Q13 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨71,l2M13,4,n,g,[(l2Key l2M13 82177),k54,(l2Key l2M13 394241),k56]++u⟩
def l2Q14 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨23,l2M14,4,n,g,[(l2Key l2M14 81925),k58,(l2Key l2M14 393233),k60]++u⟩
def l2Q15 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨83,l2M15,4,n,g,[(l2Key l2M15 82180),k63,(l2Key l2M15 4196364),k65]++u⟩
def l2Q16 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨84,l2M16,3,n,g,[(l2Key l2M16 132112),(l2Key l2M16 4196368),k68]++u⟩
def l2Q17 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨102,l2M17,4,n,g,[(l2Key l2M17 295488),k70,(l2Key l2M17 50335808),k72]++u⟩
def l2Q18 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨109,l2M18,6,n,g,[(l2Key l2M18 1065249),(l2Key l2M18 35783681),k75,k76,k77]++u⟩
def l2Q19 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨101,l2M19,4,n,g,[(l2Key l2M19 16673),(l2Key l2M19 33686529),k80,k81]++u⟩
def l2Q20 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨85,l2M20,6,n,g,[(l2Key l2M20 16645),(l2Key l2M20 132113),k84,k85]++u⟩
def l2Q21 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨110,l2M21,6,n,g,[(l2Key l2M21 295490),k89,(l2Key l2M21 271057026),k91,k92]++u⟩
def l2Q22 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨106,l2M22,4,n,g,[(l2Key l2M22 33346),(l2Key l2M22 268959874),k95,k96]++u⟩
def l2Q23 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨43,l2M23,4,n,g,[k98,(l2Key l2M23 98370),(l2Key l2M23 1572994),k101]++u⟩
def l2Q24 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨105,l2M24,4,n,g,[(l2Key l2M24 1065248),k103,(l2Key l2M24 16781472),k105]++u⟩
def l2Q25 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨31,l2M25,6,n,g,[(l2Key l2M25 1130501),k111,(l2Key l2M25 2490385),k113,k114]++u⟩
def l2Q26 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨114,l2M26,4,n,g,[(l2Key l2M26 33352),(l2Key l2M26 71305224),(l2Key l2M26 83890240),(l2Key l2M26 134224384)]++u⟩
def l2Q27 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨39,l2M27,3,n,g,[(l2Key l2M27 81953),k124,(l2Key l2M27 33947649),k126]++u⟩
def l2Q28 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨87,l2M28,7,n,g,[(l2Key l2M28 82181),k128,(l2Key l2M28 394257),k130,k131]++u⟩
def l2Q29 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨75,l2M29,3,n,g,[k134,(l2Key l2M29 98818),(l2Key l2M29 270008322),k137]++u⟩
def l2Q30 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨91,l2M30,6,n,g,[k138,(l2Key l2M30 98826),(l2Key l2M30 278396930),k141,k142]++u⟩
def l2Q31 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨113,l2M31,4,n,g,[(l2Key l2M31 16676),(l2Key l2M31 71305220),(l2Key l2M31 83890208),k148]++u⟩
def l2Q32 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨90,l2M32,4,n,g,[(l2Key l2M32 33290),(l2Key l2M32 277348354),k157,k158]++u⟩
def l2Q33 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨62,l2M33,6,n,g,[(l2Key l2M33 294986),k160,(l2Key l2M33 11010178),k162,(l2Key l2M33 117440704)]++u⟩
def l2Q34 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨55,l2M34,5,n,g,[(l2Key l2M34 81957),k168,(l2Key l2M34 33947665),k170,k171]++u⟩
def l2Q35 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨115,l2M35,5,n,g,[(l2Key l2M35 82212),k174,(l2Key l2M35 71305228),k176,k177]++u⟩
def l2Q36 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨95,l2M36,9,n,g,[(l2Key l2M36 1130757),k183,(l2Key l2M36 2491409),k185,k186,k187]++u⟩
def l2Q37 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨53,l2M37,4,n,g,[(l2Key l2M37 16421),(l2Key l2M37 33685521),k193,(l2Key l2M37 117440544)]++u⟩
def l2Q38 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨117,l2M38,7,n,g,[(l2Key l2M38 16677),(l2Key l2M38 33686545),k197,k198,k199]++u⟩
def l2Q39 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨125,l2M39,9,n,g,[(l2Key l2M39 1065253),(l2Key l2M39 35783697),(l2Key l2M39 280494208),(l2Key l2M39 79693844),(l2Key l2M39 117444768),(l2Key l2M39 402660608)]++u⟩
def l2Q40 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨118,l2M40,6,n,g,[(l2Key l2M40 295496),k217,(l2Key l2M40 71305240),k219,k220]++u⟩
def l2Q41 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨86,l2M41,4,n,g,[(l2Key l2M41 295432),(l2Key l2M41 394256),(l2Key l2M41 4196376),(l2Key l2M41 134221312)]++u⟩
def l2Q42 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨122,l2M42,6,n,g,[(l2Key l2M42 33354),(l2Key l2M42 277348482),(l2Key l2M42 79693832),(l2Key l2M42 83890368),(l2Key l2M42 402659840)]++u⟩
def l2Q43 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨63,l2M43,8,n,g,[(l2Key l2M43 1130533),k233,(l2Key l2M43 36044817),k235,k236,k237]++u⟩
def l2Q44 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨126,l2M44,9,n,g,[(l2Key l2M44 295498),(l2Key l2M44 36045840),(l2Key l2M44 279445634),(l2Key l2M44 79693848),(l2Key l2M44 117444800),(l2Key l2M44 402660864)]++u⟩
def l2Q45 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨94,l2M45,6,n,g,[(l2Key l2M45 295434),k248,(l2Key l2M45 279445506),k250,k251]++u⟩
def l2Q46 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨111,l2M46,9,n,g,[(l2Key l2M46 1130785),k257,(l2Key l2M46 36045825),k259,k260,k261]++u⟩
def l2Q47 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨123,l2M47,8,n,g,[k267,(l2Key l2M47 98890),(l2Key l2M47 278397058),k270,k271,k272]++u⟩
def l2Q48 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨108,l2M48,3,n,g,[(l2Key l2M48 35783680),(l2Key l2M48 271057024),(l2Key l2M48 50335872),(l2Key l2M48 402658304)]++u⟩
def l2Q49 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨116,l2M49,4,n,g,[(l2Key l2M49 33686544),(l2Key l2M49 71305232),(l2Key l2M49 117444608),(l2Key l2M49 134224896)]++u⟩
def l2Q50 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨121,l2M50,6,n,g,[(l2Key l2M50 1065252),k296,(l2Key l2M50 79693828),k298,k299]++u⟩
def l2Q51 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨119,l2M51,9,n,g,[(l2Key l2M51 82213),k315,(l2Key l2M51 33948689),k317,k318,k319]++u⟩
def l2Q52 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨78,l2M52,3,n,g,[(l2Key l2M52 295426),k357,(l2Key l2M52 271056898),k359]++u⟩
def l2Q53 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨27,l2M53,3,n,g,[k384,(l2Key l2M53 98314),(l2Key l2M53 9961474),k387]++u⟩
def l2Q54 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨30,l2M54,3,n,g,[(l2Key l2M54 294922),k412,(l2Key l2M54 11010050),k414]++u⟩
def l2Q55 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨45,l2M55,3,n,g,[(l2Key l2M55 1064993),(l2Key l2M55 35782657),(l2Key l2M55 3670144),(l2Key l2M55 50331808)]++u⟩
def l2Q56 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨61,l2M56,6,n,g,[(l2Key l2M56 1064997),(l2Key l2M56 35782673),k432,(l2Key l2M56 79691796),k434]++u⟩
def l2Q57 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨58,l2M57,4,n,g,[(l2Key l2M57 32842),(l2Key l2M57 8913026),(l2Key l2M57 79691784),(l2Key l2M57 83886272)]++u⟩
def l2Q58 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨59,l2M58,5,n,g,[(l2Key l2M58 1130532),(l2Key l2M58 98378),(l2Key l2M58 9961602),(l2Key l2M58 79691788),(l2Key l2M58 83886304)]++u⟩
def l2Q59 (n g : ℕ) (u : List ℕ) : LCR := lcFab ⟨54,l2M59,3,n,g,[(l2Key l2M59 294984),k533,(l2Key l2M59 71303192),(l2Key l2M59 117440576)]++u⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB0 : Array LCR := #[l2Q0 0 0 [],l2Q1 0 0 [],l2Q2 0 0 [],l2Q3 0 0 [],l2Q4 0 0 [],l2Q5 0 0 [],l2Q6 0 0 [],l2Q5 1 272 [k22],l2Q7 0 0 [],l2Q8 0 0 [],l2Q5 1 306 [k31],l2Q9 1 272 [k37],l2Q10 0 0 [],l2Q11 0 0 [],l2Q9 0 0 [],l2Q10 1 322 [k46],l2Q9 1 322 [k47],l2Q8 1 323 [k48],l2Q12 0 0 [],l2Q13 0 0 [],l2Q14 0 0 [],l2Q8 1 272 [k61],l2Q15 0 0 [],l2Q16 0 0 [],l2Q17 0 0 [],l2Q18 0 0 [],l2Q19 0 0 [],l2Q20 1 305 [k86],l2Q10 1 272 [k87],l2Q20 0 0 [],l2Q21 0 0 [],l2Q22 0 0 []]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB1 : Array LCR := #[l2Q8 1 289 [k97],l2Q23 0 0 [],l2Q24 0 0 [],l2Q18 1 322 [k106],l2Q21 1 305 [k107],l2Q10 1 818 [k108],l2Q8 1 304 [k109],l2Q25 0 0 [],l2Q26 0 0 [],l2Q8 1 306 [(l2Key l2M8 272499715)],l2Q10 1 304 [k120],l2Q20 1 289 [k121],l2Q18 1 288 [k122],l2Q27 0 0 [],l2Q28 1 322 [k132],l2Q28 0 0 [],l2Q18 1 305 [k133],l2Q29 0 0 [],l2Q30 1 322 [k143],l2Q20 1 272 [k144],l2Q31 0 0 [],l2Q21 1 322 [k149],l2Q30 0 0 [],l2Q21 1 272 [k150],l2Q10 1 289 [k151],l2Q20 1 306 [k152],l2Q20 1 288 [k153],l2Q20 1 304 [k154],l2Q32 0 0 [],l2Q33 1 289 [k164],l2Q13 1 272 [k165],l2Q12 1 272 [(l2Key l2M12 115552)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB2 : Array LCR := #[l2Q34 0 0 [],l2Q28 1 323 [k172],l2Q35 0 0 [],l2Q10 1 306 [k178],l2Q13 1 289 [(l2Key l2M13 493057)],l2Q28 1 306 [k180],l2Q28 1 320 [k181],l2Q36 2 363858 [k188,k189],l2Q28 1 304 [k190],l2Q37 0 0 [],l2Q38 1 321 [k200],l2Q39 2 362833 [k207,k208],l2Q28 1 272 [k209],l2Q28 1 289 [k210],l2Q25 1 306 [(l2Key l2M25 12451859)],l2Q5 1 289 [k212],l2Q5 1 320 [k213],l2Q28 1 288 [k214],l2Q17 1 289 [k215],l2Q40 0 0 [],l2Q41 0 0 [],l2Q42 1 321 [(l2Key l2M42 411572866)],l2Q8 1 562 [k231],l2Q43 1 306 [k238],l2Q44 2 362833 [k245,k246],l2Q45 0 0 [],l2Q14 1 272 [(l2Key l2M14 376845)],l2Q10 1 562 [k253],l2Q23 1 272 [k254],l2Q15 1 272 [(l2Key l2M15 115468)],l2Q46 2 887123 [k262,k263],l2Q43 2 313616 [k264,k238]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB3 : Array LCR := #[l2Q25 1 289 [k265],l2Q25 1 272 [k266],l2Q28 2 327952 [k209,k181],l2Q28 2 311568 [k209,k190],l2Q47 1 338 [k273],l2Q9 1 288 [k274],l2Q25 1 323 [k275],l2Q48 0 0 [],l2Q33 1 801 [k280],l2Q30 1 306 [k281],l2Q25 1 304 [(l2Key l2M25 12140551)],l2Q5 1 323 [k283],l2Q49 0 0 [],l2Q47 2 346384 [k288,k273],l2Q23 1 288 [(l2Key l2M23 1654946)],l2Q8 1 288 [(l2Key l2M8 3622145)],l2Q9 1 323 [k291],l2Q36 2 887123 [k292,k293],l2Q20 1 49 [k294],l2Q50 1 321 [(l2Key l2M50 412621184)],l2Q19 1 289 [(l2Key l2M19 50467873)],l2Q9 1 305 [k302],l2Q10 1 834 [k303],l2Q31 1 289 [(l2Key l2M31 88086564)],l2Q45 1 306 [k305],l2Q45 1 322 [k306],l2Q14 1 289 [(l2Key l2M14 491545)],l2Q8 1 818 [k308],l2Q8 1 322 [k309],l2Q30 1 272 [k310],l2Q36 2 890162 [k311,k312],l2Q24 1 305 [k313]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB4 : Array LCR := #[l2Q51 1 338 [k320],l2Q46 2 363858 [k321,k322],l2Q36 2 362835 [k292,k189],l2Q28 2 330017 [k210,k132],l2Q20 1 817 [k323],l2Q38 0 0 [],l2Q40 1 306 [k324],l2Q36 1 338 [k188],l2Q44 2 886098 [k325,k326],l2Q40 1 272 [k327],l2Q51 0 0 [],l2Q39 2 890145 [k328,k329],l2Q20 1 784 [k330],l2Q20 1 545 [k331],l2Q36 2 365874 [k311,k189],l2Q39 2 886098 [k332,k333],l2Q32 1 305 [(l2Key l2M32 411568642)],l2Q28 1 832 [k335],l2Q28 1 835 [k336],l2Q5 1 545 [(l2Key l2M5 98880)],l2Q5 1 801 [(l2Key l2M5 33686529)],l2Q32 1 289 [(l2Key l2M32 281544714)],l2Q28 1 578 [k340],l2Q10 1 578 [k341],l2Q5 2 331058 [k31,k283],l2Q9 1 306 [k342],l2Q36 1 339 [k292],l2Q9 2 331074 [k47,k291],l2Q45 1 272 [k343],l2Q10 1 784 [k344],l2Q18 1 272 [k345],l2Q37 1 306 [k346]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB5 : Array LCR := #[l2Q51 2 365890 [k347,k348],l2Q46 2 890162 [k349,k350],l2Q36 2 365857 [k351,(l2Key l2M36 405245723)],l2Q10 1 323 [k353],l2Q36 0 0 [],l2Q46 2 365890 [k354,(l2Key l2M46 455481313)],l2Q52 0 0 [],l2Q17 1 272 [(l2Key l2M17 33982016)],l2Q38 1 306 [k361],l2Q39 2 361810 [k332,k208],l2Q46 2 365857 [k362,(l2Key l2M46 438802243)],l2Q8 2 331024 [k61,k48],l2Q18 2 330033 [k133,k106],l2Q38 1 305 [k364],l2Q18 1 323 [k365],l2Q38 1 577 [k366],l2Q38 1 272 [(l2Key l2M38 33703221)],l2Q38 1 320 [k368],l2Q46 1 338 [k321],l2Q51 2 365857 [k369,k370],l2Q21 1 323 [k371],l2Q38 1 288 [k372],l2Q38 1 322 [k373],l2Q39 1 337 [k207],l2Q36 1 306 [k311],l2Q46 2 365874 [k349,k322],l2Q46 2 362835 [k262,k322],l2Q28 2 313633 [k210,k180],l2Q8 1 320 [k374],l2Q10 1 528 [(l2Key l2M10 1064993)],l2Q36 3 389368097 [k351,k188,k189],l2Q46 3 389368130 [k354,k321,k322]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB6 : Array LCR := #[l2Q51 1 322 [k347],l2Q39 2 365857 [k328,k208],l2Q36 2 347425 [k351,k292],l2Q25 1 288 [(l2Key l2M25 3620885)],l2Q8 1 816 [k377],l2Q9 1 544 [(l2Key l2M9 82208)],l2Q8 1 528 [(l2Key l2M8 1065217)],l2Q18 1 304 [k380],l2Q10 1 801 [(l2Key l2M10 35782657)],l2Q9 1 800 [(l2Key l2M9 268959874)],l2Q21 2 330033 [k107,k149],l2Q8 1 835 [k383],l2Q38 2 313632 [k372,k361],l2Q38 2 330034 [k361,k373],l2Q46 2 346434 [k354,k321],l2Q46 1 322 [k354],l2Q53 0 0 [],l2Q25 1 818 [k388],l2Q22 1 305 [(l2Key l2M22 403182210)],l2Q38 1 289 [(l2Key l2M38 104991765)],l2Q51 2 346434 [k347,k320],l2Q36 3 285576530 [k188,k189,k391],l2Q39 2 365889 [k392,(l2Key l2M39 522329521)],l2Q46 2 347458 [k354,k262],l2Q36 1 289 [k351],l2Q8 1 579 [k394],l2Q10 1 545 [k395],l2Q18 1 320 [(l2Key l2M18 403723553)],l2Q10 1 320 [k397],l2Q36 3 928353618 [k188,k189,k312],l2Q47 2 346435 [k398,k273],l2Q43 1 338 [k399]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB7 : Array LCR := #[l2Q36 2 346401 [k351,k188],l2Q43 1 289 [k400],l2Q28 2 331072 [k181,k172],l2Q28 2 346384 [k209,k401],l2Q21 1 288 [k402],l2Q5 2 313616 [k22,k31],l2Q10 2 330000 [k87,k46],l2Q18 1 289 [(l2Key l2M18 305792129)],l2Q38 1 834 [(l2Key l2M38 134223104)],l2Q38 1 832 [k405],l2Q46 3 285576530 [k321,k322,k406],l2Q46 2 346401 [k362,k321],l2Q39 2 346433 [k392,k332],l2Q44 2 890145 [k407,k408],l2Q39 1 338 [k332],l2Q51 1 289 [k369],l2Q46 1 289 [k362],l2Q25 1 562 [(l2Key l2M25 393233)],l2Q5 2 327952 [k22,k213],l2Q10 1 305 [k410],l2Q39 3 928352593 [k207,k208,k329],l2Q36 3 925207890 [k188,k189,k293],l2Q39 3 388318529 [k392,k207,k208],l2Q46 3 389368097 [k362,k321,k322],l2Q46 2 347425 [k362,k262],l2Q54 0 0 [],l2Q55 0 0 [],l2Q25 1 320 [k419],l2Q25 1 322 [k420],l2Q28 2 331024 [k209,k172],l2Q28 2 344353 [k210,k401],l2Q18 1 544 [k421]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB8 : Array LCR := #[l2Q24 1 272 [(l2Key l2M24 270025120)],l2Q49 1 289 [(l2Key l2M49 121640976)],l2Q46 0 0 [],l2Q51 2 346401 [k369,k320],l2Q44 2 365889 [k424,(l2Key l2M44 522591952)],l2Q8 1 560 [(l2Key l2M8 82177)],l2Q8 1 784 [k427],l2Q21 1 320 [k428],l2Q21 1 289 [(l2Key l2M21 305005698)],l2Q39 3 924158289 [k207,k208,k333],l2Q46 1 306 [k349],l2Q44 2 365857 [k407,k246],l2Q46 1 339 [k262],l2Q44 2 361810 [k325,k246],l2Q56 1 289 [(l2Key l2M56 45744273)],l2Q57 0 0 [],l2Q41 1 272 [(l2Key l2M41 427544)],l2Q20 2 313632 [k153,k152],l2Q28 2 327969 [k210,k181],l2Q10 2 575760 [k87,k253],l2Q10 2 837904 [k87,k108],l2Q21 1 304 [(l2Key l2M21 50631362)],l2Q10 2 330546 [k108,k46],l2Q10 1 816 [k442],l2Q39 0 0 [],l2Q46 3 928353618 [k321,k322,k350],l2Q46 3 925207890 [k321,k322,k263],l2Q44 3 388318480 [k443,k245,k246],l2Q30 1 323 [k444],l2Q41 1 528 [(l2Key l2M41 33288)],l2Q9 2 330000 [k37,k47],l2Q10 1 579 [(l2Key l2M10 3670018)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB9 : Array LCR := #[l2Q44 3 388318529 [k424,k245,k246],l2Q44 2 346433 [k424,k325],l2Q44 2 365840 [k443,(l2Key l2M44 438738522)],l2Q20 2 312592 [k144,k86],l2Q19 1 545 [(l2Key l2M19 132097)],l2Q18 1 545 [k449],l2Q8 2 575760 [k61,k231],l2Q18 1 801 [k450],l2Q8 2 837904 [k61,k308],l2Q8 1 801 [k451],l2Q13 1 801 [k452],l2Q23 1 800 [k453],l2Q44 3 928352593 [k245,k246,k408],l2Q44 3 924158289 [k245,k246,k326],l2Q39 1 321 [k392],l2Q39 1 289 [k328],l2Q44 2 346384 [k443,k325],l2Q56 0 0 [],l2Q58 0 0 [],l2Q45 1 323 [k459],l2Q28 3 339018000 [k209,k181,k172],l2Q5 1 528 [(l2Key l2M5 16673)],l2Q8 2 331314 [k231,k48],l2Q18 1 321 [k461],l2Q35 1 272 [k462],l2Q43 2 348466 [k238,k463],l2Q39 2 345409 [k392,k207],l2Q23 1 544 [(l2Key l2M23 81952)],l2Q13 1 545 [(l2Key l2M13 98816)],l2Q12 1 784 [(l2Key l2M12 33344)],l2Q21 1 528 [k467],l2Q5 1 784 [k468]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB10 : Array LCR := #[l2Q5 1 322 [k469],l2Q9 1 816 [(l2Key l2M9 16781504)],l2Q8 1 321 [k471],l2Q5 1 833 [(l2Key l2M5 134223104)],l2Q40 2 330034 [k324,k473],l2Q50 0 0 [],l2Q44 1 337 [k245],l2Q47 2 346706 [k474,k273],l2Q43 1 818 [k475],l2Q10 1 560 [k476],l2Q5 1 288 [k477],l2Q21 1 306 [k478],l2Q40 1 322 [k473],l2Q43 2 314162 [k475,k238],l2Q56 1 545 [(l2Key l2M56 33685521)],l2Q56 1 801 [(l2Key l2M56 9961600)],l2Q30 1 304 [k481],l2Q30 1 320 [k482],l2Q19 1 801 [(l2Key l2M19 16781344)],l2Q17 1 528 [k484],l2Q47 1 594 [k474],l2Q44 2 345409 [k424,k245],l2Q44 1 321 [k424],l2Q43 2 348978 [k475,k463],l2Q43 2 837904 [k264,k475],l2Q8 1 800 [(l2Key l2M8 2491392)],l2Q22 1 561 [(l2Key l2M22 524418)],l2Q21 1 545 [k487],l2Q21 1 801 [k488],l2Q35 1 306 [k489],l2Q34 1 323 [(l2Key l2M34 121634940)],l2Q34 1 272 [(l2Key l2M34 376941)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB11 : Array LCR := #[l2Q44 2 345360 [k443,k245],l2Q44 1 289 [k407],l2Q44 1 338 [k325],l2Q44 1 272 [k443],l2Q28 2 313632 [k214,k180],l2Q28 2 330016 [k214,k132],l2Q28 2 311584 [k214,k190],l2Q28 2 327968 [k214,k181],l2Q28 2 331056 [k190,k172],l2Q28 2 331058 [k180,k172],l2Q20 2 313633 [k121,k152],l2Q28 2 331074 [k132,k172],l2Q28 2 330000 [k209,k132],l2Q20 1 818 [k492],l2Q20 1 561 [k493],l2Q32 1 528 [k494],l2Q8 1 545 [k495],l2Q9 1 784 [(l2Key l2M9 33346)],l2Q18 1 528 [(l2Key l2M18 1065248)],l2Q10 1 817 [(l2Key l2M10 3670144)],l2Q9 1 579 [(l2Key l2M9 16777440)],l2Q5 1 835 [k500],l2Q49 1 288 [(l2Key l2M49 117576720)],l2Q51 1 850 [k502],l2Q47 2 360786 [k273,(l2Key l2M47 412703654)],l2Q36 3 390957395 [k292,k293,(l2Key l2M36 416811806)],l2Q36 3 928352595 [k292,k189,k312],l2Q39 3 928351570 [k332,k208,k329],l2Q45 1 305 [k505],l2Q45 1 321 [k506],l2Q9 1 528 [k507],l2Q40 1 305 [k508]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB12 : Array LCR := #[l2Q47 0 0 [],l2Q51 1 594 [k509],l2Q33 0 0 [],l2Q23 1 528 [(l2Key l2M23 1064992)],l2Q32 1 545 [(l2Key l2M32 268959746)],l2Q32 1 561 [(l2Key l2M32 8912898)],l2Q20 2 311568 [k144,k154],l2Q28 2 311585 [k210,k190],l2Q28 2 313616 [k209,k180],l2Q15 1 784 [(l2Key l2M15 33288)],l2Q8 2 327952 [k61,k374],l2Q28 1 834 [k514],l2Q20 1 562 [k515],l2Q28 2 331041 [k210,k172],l2Q13 1 784 [(l2Key l2M13 295424)],l2Q12 1 528 [(l2Key l2M12 16672)],l2Q10 2 330288 [k476,k46],l2Q10 2 330544 [k442,k46],l2Q42 0 0 [],l2Q43 2 313872 [(l2Key l2M43 1064997),k238],l2Q43 2 314128 [(l2Key l2M43 294986),k238],l2Q33 2 296737 [k280,k164],l2Q47 2 346449 [k520,k273],l2Q47 3 354764048 [k288,k520,k273],l2Q47 2 348498 [k273,k521],l2Q47 3 356862275 [k398,k273,k521],l2Q39 3 389907794 [k332,k333,(l2Key l2M39 483924372)],l2Q25 2 327952 [k266,k419],l2Q28 1 562 [k523],l2Q28 1 818 [k524],l2Q25 2 330017 [k265,k420],l2Q20 2 313648 [k154,k152]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB13 : Array LCR := #[l2Q20 2 313649 [k86,k152],l2Q8 2 330017 [k97,k309],l2Q20 1 816 [k525],l2Q17 1 784 [(l2Key l2M17 33686528)],l2Q8 2 331297 [k495,k48],l2Q18 1 576 [(l2Key l2M18 1064993)],l2Q8 2 331553 [k451,k48],l2Q5 1 305 [k528],l2Q5 1 304 [k529],l2Q10 1 321 [k530],l2Q10 1 835 [(l2Key l2M10 50331744)],l2Q59 0 0 [],l2Q38 2 329009 [k364,k200],l2Q47 2 346640 [(l2Key l2M47 1065252),k273],l2Q47 2 346896 [(l2Key l2M47 33354),k273],l2Q47 2 279122 [k474,k288],l2Q39 3 924161313 [k328,k208,k333],l2Q36 3 925209906 [k311,k189,k293],l2Q44 3 389907794 [k325,k326,(l2Key l2M44 482876058)],l2Q33 1 545 [(l2Key l2M33 33947664)],l2Q20 2 296208 [k144,k121],l2Q20 2 295184 [k144,k153],l2Q20 2 312609 [k121,k86],l2Q8 1 578 [(l2Key l2M8 2490369)],l2Q30 1 288 [(l2Key l2M30 278479110)],l2Q20 1 50 [(l2Key l2M20 2048)],l2Q18 1 578 [k543],l2Q22 1 817 [(l2Key l2M22 134222336)],l2Q10 1 288 [k545],l2Q10 2 330016 [k545,k46],l2Q9 1 320 [k546],l2Q10 1 832 [k547]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB14 : Array LCR := #[l2Q5 2 330034 [k31,k469],l2Q18 1 834 [k548],l2Q9 1 321 [k549],l2Q5 1 321 [k550],l2Q38 2 330048 [k368,k373],l2Q38 2 327986 [k361,k368],l2Q38 2 345394 [k361,k551],l2Q44 0 0 [],l2Q43 0 0 [],l2Q51 2 346706 [k509,k320],l2Q51 2 346962 [k502,k320],l2Q36 3 554011986 [k188,k189,k552],l2Q36 3 822447442 [k188,k189,k553],l2Q36 3 923110738 [k188,k189,k554],l2Q36 3 353733970 [k188,k189,k555],l2Q39 3 392513857 [k392,k332,k556],l2Q36 3 286102834 [k311,k312,k391],l2Q36 3 927828307 [k292,k293,(l2Key l2M36 404226818)],l2Q36 3 923634003 [k292,k293,(l2Key l2M36 411568642)],l2Q36 3 286099795 [k292,k293,k391],l2Q36 3 392514849 [k351,k292,k559],l2Q28 3 339001616 [k209,k190,k172],l2Q20 2 311584 [k153,k154],l2Q28 3 339003681 [k210,k180,k172],l2Q28 3 339020065 [k210,k132,k172],l2Q20 1 33 [(l2Key l2M20 16)],l2Q20 1 801 [k561],l2Q8 2 331041 [k97,k48],l2Q13 1 528 [(l2Key l2M13 16641)],l2Q23 1 784 [(l2Key l2M23 32834)],l2Q21 1 544 [(l2Key l2M21 295488)],l2Q5 2 313632 [k477,k31]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB15 : Array LCR := #[l2Q8 1 305 [k565],l2Q9 2 330017 [k566,k47],l2Q8 2 331057 [k565,k48],l2Q9 1 304 [k567],l2Q10 1 833 [(l2Key l2M10 50331808)],l2Q46 3 554011986 [k321,k322,(l2Key l2M46 1065249)],l2Q46 3 822447442 [k321,k322,k570],l2Q46 3 923110738 [k321,k322,k571],l2Q46 3 353733970 [k321,k322,k572],l2Q46 3 356879698 [k321,k322,k573],l2Q39 3 339052881 [k207,k208,k574],l2Q46 3 286102834 [k349,k350,k406],l2Q44 3 924161313 [k407,k246,k326],l2Q46 3 925209906 [k349,k322,k263],l2Q46 3 923634003 [k262,k263,(l2Key l2M46 403182210)],l2Q47 2 363858 [k273,k576],l2Q39 3 339576146 [k332,k333,k574],l2Q46 3 286099795 [k262,k263,k406],l2Q44 3 928351570 [k325,k246,k408],l2Q46 3 928352595 [k262,k322,k350],l2Q20 2 296224 [k153,k121],l2Q20 2 312624 [k154,k86],l2Q28 1 579 [k577],l2Q45 1 289 [(l2Key l2M45 279839762)],l2Q20 1 48 [(l2Key l2M20 256)],l2Q20 1 800 [k580],l2Q25 2 331024 [k266,k275],l2Q25 2 331041 [k265,k275],l2Q21 1 560 [(l2Key l2M21 295426)],l2Q18 1 560 [(l2Key l2M18 1065217)],l2Q10 1 577 [(l2Key l2M10 360450)],l2Q21 1 561 [k584]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB16 : Array LCR := #[l2Q10 2 279106 [k341,k87],l2Q21 1 817 [k585],l2Q10 2 854288 [k87,k303],l2Q24 1 801 [(l2Key l2M24 16781344)],l2Q18 3 339020081 [k133,k106,k365],l2Q9 2 330034 [k342,k47],l2Q17 1 817 [k587],l2Q21 2 331074 [k149,k371],l2Q5 1 832 [k588],l2Q10 2 311585 [k151,k120],l2Q26 1 289 [(l2Key l2M26 88086600)],l2Q38 3 337969458 [k361,k368,k373],l2Q34 1 322 [(l2Key l2M34 117833841)],l2Q38 2 330033 [k364,k373],l2Q38 2 346417 [k364,k551],l2Q38 2 348465 [k364,(l2Key l2M38 251796785)],l2Q5 2 313633 [k212,k31],l2Q43 2 346418 [k238,k399],l2Q43 2 313633 [k400,k238],l2Q39 3 923109713 [k207,k208,(l2Key l2M39 447356048)],l2Q36 4 292980886866 [k188,k189,k554,k391],l2Q36 4 292411510098 [k188,k189,k555,k391],l2Q39 3 356878673 [k207,k208,k593],l2Q39 4 347175487825 [k207,k208,k593,k574],l2Q44 3 339052881 [k245,k246,k594],l2Q39 3 926778706 [k332,k333,(l2Key l2M39 404230528)],l2Q39 3 923632978 [k332,k333,(l2Key l2M39 411572352)],l2Q44 3 339576146 [k325,k326,k594],l2Q28 1 816 [k597],l2Q28 1 576 [k598],l2Q20 1 544 [k599],l2Q18 2 312592 [k345,k133]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB17 : Array LCR := #[l2Q9 1 289 [k566],l2Q18 2 331057 [k133,k365],l2Q21 3 339020081 [k107,k149,k371],l2Q18 2 329009 [k133,k461],l2Q8 2 311585 [k97,k109],l2Q40 2 312592 [k327,k508],l2Q39 4 967829701953 [k392,k207,k208,k329],l2Q36 4 967830751521 [k351,k188,k189,k312],l2Q46 4 292980886866 [k321,k322,k571,k406],l2Q47 2 885074 [k273,k600],l2Q44 3 352684369 [k245,k246,(l2Key l2M44 402955850)],l2Q46 4 292411510098 [k321,k322,k572,k406],l2Q44 3 356878673 [k245,k246,k602],l2Q44 4 347175487825 [k245,k246,k602,k594],l2Q44 3 392513857 [k424,k325,k603],l2Q44 3 926778706 [k325,k326,(l2Key l2M44 403182210)],l2Q46 3 392514849 [k362,k262,k605],l2Q37 1 305 [(l2Key l2M37 117571633)],l2Q28 1 560 [k607],l2Q8 1 832 [(l2Key l2M8 402654720)],l2Q20 1 32 [(l2Key l2M20 4)],l2Q20 1 16 [(l2Key l2M20 1)],l2Q20 1 560 [k611],l2Q17 1 545 [(l2Key l2M17 394240)],l2Q8 2 279107 [k394,k61],l2Q24 1 528 [k613],l2Q24 1 784 [(l2Key l2M24 268959872)],l2Q21 1 576 [(l2Key l2M21 294978)],l2Q18 1 800 [k616],l2Q5 1 562 [k617],l2Q18 2 313121 [k450,k133],l2Q5 1 818 [k618]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB18 : Array LCR := #[l2Q21 1 579 [k619],l2Q8 2 855312 [k61,k383],l2Q21 2 330034 [k478,k149],l2Q18 2 330034 [k620,k106],l2Q18 1 835 [k621],l2Q18 2 331074 [k106,k365],l2Q34 1 289 [(l2Key l2M34 34046041)],l2Q51 2 870994 [k509,k502],l2Q46 4 967830751554 [k354,k321,k322,k350],l2Q44 4 967829701904 [k443,k245,k246,k408],l2Q47 2 361810 [k273,(l2Key l2M47 412720074)],l2Q47 2 364882 [k273,(l2Key l2M47 496507874)],l2Q43 2 361266 [k475,(l2Key l2M43 10043559)],l2Q43 2 365362 [k475,(l2Key l2M43 81264798)],l2Q8 1 576 [(l2Key l2M8 1130497)],l2Q30 2 313616 [k310,k281],l2Q30 2 330000 [k310,k143],l2Q18 2 312864 [k421,k133],l2Q18 1 832 [(l2Key l2M18 402658304)],l2Q5 2 575760 [k22,k617],l2Q21 2 330273 [k487,k149],l2Q18 2 313120 [k616,k133],l2Q21 2 330016 [k402,k149],l2Q5 2 837904 [k22,k618],l2Q21 2 331057 [k107,k371],l2Q21 2 329009 [k107,k629],l2Q18 1 306 [k620],l2Q8 1 833 [k630],l2Q5 1 578 [(l2Key l2M5 33947649)],l2Q40 1 321 [k632],l2Q44 4 967829701953 [k424,k245,k246,k408],l2Q46 4 967830751521 [k362,k321,k322,k350]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB19 : Array LCR := #[l2Q51 2 870672 [k633,k502],l2Q43 2 890162 [k238,k634],l2Q47 2 889170 [k273,k635],l2Q43 2 886066 [k238,k636],l2Q47 2 886098 [k273,k637],l2Q43 2 885042 [k238,k638],l2Q20 1 528 [k639],l2Q30 2 311568 [k310,k481],l2Q8 1 834 [(l2Key l2M8 402653952)],l2Q45 2 312592 [k343,k505],l2Q30 2 327952 [k310,k482],l2Q25 1 579 [k641],l2Q45 2 328976 [k343,k506],l2Q28 1 545 [k642],l2Q9 1 578 [k643],l2Q21 1 784 [k644],l2Q21 1 816 [(l2Key l2M21 50335872)],l2Q18 1 561 [k646],l2Q18 1 817 [k647],l2Q9 1 834 [k648],l2Q21 1 321 [k629],l2Q35 2 313616 [k462,k489],l2Q40 1 289 [(l2Key l2M40 105253912)],l2Q51 2 279122 [k509,k633],l2Q46 3 392514882 [k354,k262,k650],l2Q44 3 392513808 [k443,k325,k651],l2Q14 1 545 [(l2Key l2M14 98312)],l2Q30 1 578 [(l2Key l2M30 9961474)],l2Q28 1 784 [k654],l2Q45 2 313616 [k343,k305],l2Q45 2 330000 [k343,k306],l2Q24 1 561 [(l2Key l2M24 1572992)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB20 : Array LCR := #[l2Q9 2 279106 [k643,k37],l2Q24 2 312848 [k613,k313],l2Q21 2 330256 [k467,k149],l2Q10 1 576 [(l2Key l2M10 1130497)],l2Q10 1 49 [(l2Key l2M10 2)],l2Q9 2 312592 [k37,k302],l2Q18 2 330273 [k449,k106],l2Q21 2 330512 [k644,k149],l2Q9 2 854288 [k37,k648],l2Q10 1 67 [(l2Key l2M10 128)],l2Q40 1 577 [k659],l2Q26 1 801 [(l2Key l2M26 16781376)],l2Q51 3 354715218 [k509,k369,k320],l2Q43 3 923060496 [k264,k238,k638],l2Q43 3 911561010 [k238,k463,k634],l2Q43 3 924109072 [k264,k238,k636],l2Q47 3 923093264 [k288,k273,k600],l2Q14 1 784 [(l2Key l2M14 294920)],l2Q28 1 544 [k662],l2Q28 1 800 [k663],l2Q8 1 544 [(l2Key l2M8 1130752)],l2Q20 2 295474 [k515,k153],l2Q21 1 578 [k665],l2Q18 2 312898 [k543,k133],l2Q24 1 817 [(l2Key l2M24 134222080)],l2Q5 2 312592 [k22,k528],l2Q9 2 327952 [k37,k546],l2Q18 2 330289 [k646,k106],l2Q5 2 330017 [k212,k469],l2Q21 2 313121 [k488,k107],l2Q18 2 330545 [k647,k106],l2Q8 1 32 [(l2Key l2M8 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB21 : Array LCR := #[l2Q21 1 834 [k668],l2Q18 2 854321 [k133,k548],l2Q5 1 576 [k669],l2Q8 2 871696 [k61,(l2Key l2M8 377601)],l2Q10 2 870672 [k87,k671],l2Q40 1 834 [(l2Key l2M40 134223360)],l2Q36 1 850 [k673],l2Q51 3 354749010 [k509,k347,k320],l2Q39 3 386238801 [k207,k208,(l2Key l2M39 448421301)],l2Q43 2 360754 [k238,(l2Key l2M43 46088375)],l2Q46 3 386239826 [k321,k322,k676],l2Q36 3 386239826 [k188,k189,(l2Key l2M36 415190807)],l2Q43 2 361778 [k238,k678],l2Q43 2 365874 [k238,k679],l2Q51 2 870723 [k680,k502],l2Q51 1 272 [k633],l2Q39 3 386762066 [k332,k333,(l2Key l2M39 412637605)],l2Q46 3 386763091 [k262,k263,(l2Key l2M46 404312995)],l2Q36 3 386763091 [k292,k293,(l2Key l2M36 412699399)],l2Q57 1 289 [(l2Key l2M57 80216202)],l2Q20 2 295472 [k611,k153],l2Q20 2 311840 [k599,k154],l2Q20 2 296720 [k330,k121],l2Q20 2 803361 [k331,k330],l2Q25 1 832 [(l2Key l2M25 12582936)],l2Q20 2 312113 [k323,k154],l2Q28 2 331584 [k335,k172],l2Q25 1 816 [k686],l2Q28 2 279104 [k598,k209],l2Q25 1 834 [(l2Key l2M25 12582924)],l2Q13 1 817 [k688],l2Q28 2 279107 [k577,k209]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB22 : Array LCR := #[l2Q28 2 331536 [k654,k172],l2Q17 1 801 [(l2Key l2M17 16781376)],l2Q21 2 312898 [k665,k107],l2Q10 1 65 [(l2Key l2M10 64)],l2Q10 1 48 [(l2Key l2M10 1048576)],l2Q10 1 561 [(l2Key l2M10 360512)],l2Q23 2 819472 [k254,k453],l2Q10 2 328976 [k87,k530],l2Q8 2 328976 [k61,k471],l2Q10 2 327952 [k87,k397],l2Q21 2 330289 [k584,k149],l2Q10 2 330032 [k120,k46],l2Q21 2 330545 [k585,k149],l2Q21 2 854321 [k107,k668],l2Q9 1 817 [k693],l2Q38 1 528 [k694],l2Q38 1 784 [k695],l2Q36 1 594 [k696],l2Q36 3 389368402 [k696,k188,k189],l2Q51 3 355289682 [k509,k502,k320],l2Q36 3 389367890 [k697,k188,k189],l2Q51 2 346384 [k633,k320],l2Q51 2 346640 [k698,k320],l2Q51 2 346896 [k699,k320],l2Q47 3 910512466 [k273,k521,k635],l2Q47 3 927287619 [k398,k273,k635],l2Q47 3 924141905 [k520,k273,k637],l2Q47 3 924141840 [k288,k273,k637],l2Q10 2 313616 [k87,k178],l2Q43 3 321702160 [k264,k475,k238],l2Q47 1 340 [k521],l2Q47 1 337 [k520]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB23 : Array LCR := #[l2Q30 1 562 [(l2Key l2M30 270008322)],l2Q28 2 345376 [k214,k401],l2Q45 1 562 [(l2Key l2M45 271056898)],l2Q45 1 578 [(l2Key l2M45 11010050)],l2Q45 1 835 [(l2Key l2M45 402654720)],l2Q20 2 295713 [k561,k153],l2Q20 2 296736 [k580,k121],l2Q20 2 295440 [k639,k153],l2Q28 2 279088 [k607,k209],l2Q30 1 835 [(l2Key l2M30 402653952)],l2Q28 2 331570 [k524,k172],l2Q20 2 296497 [k493,k121],l2Q20 2 312865 [k331,k86],l2Q25 1 800 [(l2Key l2M25 2490384)],l2Q45 1 579 [(l2Key l2M45 12582936)],l2Q20 2 313136 [k525,k86],l2Q28 2 328515 [k336,k181],l2Q28 3 336399632 [k209,k336,k181],l2Q28 2 296512 [k598,k210],l2Q28 2 328225 [k642,k181],l2Q28 2 852257 [k210,k335],l2Q20 2 311824 [k639,k154],l2Q25 1 544 [(l2Key l2M25 1130500)],l2Q30 1 579 [(l2Key l2M30 12582924)],l2Q28 2 854288 [k209,k514],l2Q20 2 313104 [k330,k86],l2Q28 2 296514 [k340,k210],l2Q25 1 576 [(l2Key l2M25 1130497)],l2Q25 1 578 [(l2Key l2M25 2490369)],l2Q28 2 855312 [k209,k336],l2Q20 2 314144 [k580,k152],l2Q20 2 314161 [k323,k152]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB24 : Array LCR := #[l2Q20 2 314145 [k561,k152],l2Q32 1 16 [(l2Key l2M32 2)],l2Q20 2 279073 [k331,k144],l2Q20 2 312114 [k492,k154],l2Q20 2 279089 [k493,k144],l2Q20 2 296498 [k515,k121],l2Q28 2 870672 [k209,k712],l2Q28 2 608528 [k209,(l2Key l2M28 132112)],l2Q28 2 606497 [k210,(l2Key l2M28 16644)],l2Q28 2 868641 [k210,k715],l2Q17 2 296464 [k484,k215],l2Q10 1 64 [(l2Key l2M10 32)],l2Q10 1 33 [(l2Key l2M10 262144)],l2Q18 1 784 [(l2Key l2M18 35783680)],l2Q13 2 820496 [k165,k452],l2Q9 2 328976 [k37,k549],l2Q5 2 328976 [k22,k550],l2Q9 2 311568 [k37,k567],l2Q5 2 311568 [k22,k529],l2Q18 2 313632 [k122,k620],l2Q9 2 313632 [k274,k342],l2Q10 2 331056 [k120,k353],l2Q10 1 16 [(l2Key l2M10 65536)],l2Q18 2 312624 [k380,k133],l2Q5 2 313648 [k529,k31],l2Q9 1 561 [(l2Key l2M9 98818)],l2Q8 1 33 [(l2Key l2M8 262144)],l2Q8 1 50 [(l2Key l2M8 2097152)],l2Q23 1 816 [(l2Key l2M23 16777408)],l2Q21 2 330048 [k428,k149],l2Q9 2 330049 [k549,k47],l2Q10 1 50 [(l2Key l2M10 2097152)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB25 : Array LCR := #[l2Q10 1 66 [(l2Key l2M10 33554432)],l2Q5 1 834 [k726],l2Q9 1 818 [k727],l2Q8 2 869699 [k48,(l2Key l2M8 406324480)],l2Q10 2 868674 [k46,(l2Key l2M10 52822208)],l2Q40 2 329009 [k508,k632],l2Q40 2 328976 [k327,k632],l2Q30 1 834 [(l2Key l2M30 134220544)],l2Q36 2 626002 [k188,k731],l2Q44 4 345599478097 [k245,k246,k408,k424],l2Q39 4 345599478097 [k207,k208,k329,k392],l2Q46 4 346673220946 [k321,k322,k350,k354],l2Q28 2 330306 [k340,k132],l2Q44 4 292986128721 [k245,k246,k408,k443],l2Q38 2 329281 [k366,k200],l2Q46 4 311239740754 [k321,k322,k350,k362],l2Q36 4 311239740754 [k188,k189,k312,k351],l2Q46 3 927305042 [k321,k322,(l2Key l2M46 406718211)],l2Q51 2 346964 [k733,k320],l2Q51 2 346961 [k734,k320],l2Q51 2 885074 [k320,k735],l2Q46 4 964606397778 [k321,k322,k676,(l2Key l2M46 404312994)],l2Q44 3 386238801 [k245,k246,k651],l2Q46 3 387288402 [k321,k322,k605],l2Q36 3 387288402 [k188,k189,k559],l2Q44 3 390433105 [k245,k246,k603],l2Q39 3 390433105 [k207,k208,k556],l2Q46 3 390434130 [k321,k322,k650],l2Q33 2 331041 [k164,(l2Key l2M33 130023640)],l2Q36 3 389368080 [k391,k188,k189],l2Q36 1 595 [k738],l2Q43 2 363858 [k399,k679]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB26 : Array LCR := #[l2Q36 2 624979 [k292,(l2Key l2M36 393233)],l2Q51 2 890178 [k347,(l2Key l2M51 117833841)],l2Q51 2 888658 [k502,k741],l2Q51 2 885586 [k502,k742],l2Q51 2 870992 [(l2Key l2M51 81957),k502],l2Q51 1 323 [k680],l2Q38 1 833 [k744],l2Q43 2 363809 [k400,k678],l2Q51 2 890145 [k369,(l2Key l2M51 34046041)],l2Q39 1 849 [(l2Key l2M39 402659584)],l2Q57 1 801 [(l2Key l2M57 71303176)],l2Q37 1 817 [(l2Key l2M37 83886112)],l2Q28 2 295474 [k523,k214],l2Q28 2 314144 [k663,k180],l2Q28 2 295490 [k340,k214],l2Q28 2 330528 [k663,k132],l2Q28 2 295472 [k607,k214],l2Q28 2 311840 [k662,k190],l2Q28 2 295488 [k598,k214],l2Q28 2 328224 [k662,k181],l2Q45 1 561 [(l2Key l2M45 2491392)],l2Q28 2 311875 [k577,k190],l2Q28 2 331568 [k597,k172],l2Q28 3 319046211 [k577,k209,k190],l2Q28 2 296496 [k607,k210],l2Q28 2 311841 [k642,k190],l2Q28 2 835873 [k210,k597],l2Q20 2 541216 [k599,k639],l2Q30 1 560 [(l2Key l2M30 1130752)],l2Q28 2 313923 [k577,k180],l2Q28 3 321160771 [k577,k210,k180],l2Q28 2 314128 [k654,k180]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB27 : Array LCR := #[l2Q28 2 575760 [k209,k523],l2Q28 2 837904 [k209,k524],l2Q28 2 296498 [k523,k210],l2Q45 1 577 [(l2Key l2M45 2490384)],l2Q20 2 541232 [k611,k639],l2Q30 1 576 [(l2Key l2M30 1130500)],l2Q28 2 330563 [k336,k132],l2Q28 2 331586 [k514,k172],l2Q28 3 338496801 [k210,k336,k132],l2Q28 2 279106 [k340,k209],l2Q28 2 330512 [k654,k132],l2Q25 1 66 [(l2Key l2M25 16)],l2Q28 2 83267 [k172,(l2Key l2M28 520)],l2Q25 1 64 [(l2Key l2M25 4)],l2Q14 1 817 [k756],l2Q25 2 869699 [k275,(l2Key l2M25 16252948)],l2Q20 2 314160 [k525,k152],l2Q28 2 296515 [k577,k210],l2Q28 2 331297 [k642,k172],l2Q28 2 855329 [k210,k336],l2Q20 2 279072 [k599,k144],l2Q20 2 313138 [k492,k86],l2Q20 2 279088 [k611,k144],l2Q10 1 32 [(l2Key l2M10 1)],l2Q10 1 544 [(l2Key l2M10 1130528)],l2Q21 1 800 [(l2Key l2M21 271057024)],l2Q18 1 816 [(l2Key l2M18 50335872)],l2Q21 1 832 [(l2Key l2M21 402658304)],l2Q8 2 576067 [k394,k231],l2Q21 2 328976 [k150,k629],l2Q10 2 838210 [k341,k108],l2Q8 1 16 [(l2Key l2M8 65536)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB28 : Array LCR := #[l2Q8 1 48 [(l2Key l2M8 1048576)],l2Q21 1 835 [(l2Key l2M21 402654720)],l2Q10 1 800 [(l2Key l2M10 36044800)],l2Q9 1 562 [(l2Key l2M9 270008322)],l2Q9 1 835 [(l2Key l2M9 402653952)],l2Q18 1 579 [(l2Key l2M18 50331808)],l2Q5 1 579 [(l2Key l2M5 50331744)],l2Q8 1 577 [(l2Key l2M8 360450)],l2Q5 1 577 [(l2Key l2M5 360512)],l2Q5 1 64 [(l2Key l2M5 256)],l2Q5 1 65 [(l2Key l2M5 512)],l2Q5 1 66 [(l2Key l2M5 1024)],l2Q9 1 48 [(l2Key l2M9 32)],l2Q9 1 49 [(l2Key l2M9 64)],l2Q9 1 560 [(l2Key l2M9 1130752)],l2Q21 2 869698 [k149,(l2Key l2M21 403182210)],l2Q18 2 870705 [k133,(l2Key l2M18 50467873)],l2Q28 1 32 [(l2Key l2M28 1)],l2Q28 1 33 [(l2Key l2M28 262144)],l2Q28 1 50 [(l2Key l2M28 16)],l2Q28 1 66 [k784],l2Q20 2 329777 [k294,(l2Key l2M20 4197396)],l2Q20 2 327729 [k294,(l2Key l2M20 17669)],l2Q28 1 577 [(l2Key l2M28 360456)],l2Q28 1 64 [(l2Key l2M28 256)],l2Q28 1 65 [(l2Key l2M28 512)],l2Q28 1 67 [(l2Key l2M28 2048)],l2Q5 2 279104 [k669,k22],l2Q40 1 578 [(l2Key l2M40 71303192)],l2Q38 2 328208 [k694,k368],l2Q28 2 330273 [k642,k132],l2Q28 2 610593 [k210,(l2Key l2M28 134220032)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB29 : Array LCR := #[l2Q28 2 854305 [k210,k514],l2Q28 2 348449 [k210,(l2Key l2M28 134713113)],l2Q20 2 820786 [k515,k561],l2Q40 2 327952 [k327,(l2Key l2M40 134520392)],l2Q36 4 415892801106 [k696,k351,k188,k189],l2Q50 1 577 [(l2Key l2M50 9961600)],l2Q39 3 388318289 [(l2Key l2M39 1024),k207,k208],l2Q36 3 389368658 [k673,k188,k189],l2Q36 3 657803553 [k351,k188,k731],l2Q20 2 312881 [k493,k86],l2Q51 2 541266 [k509,k698],l2Q51 2 870928 [k698,k502],l2Q36 3 389368336 [k552,k188,k189],l2Q51 2 803410 [k509,k699],l2Q51 2 871184 [k699,k502],l2Q36 3 389368592 [k553,k188,k189],l2Q51 3 118835472 [k633,k320,k797],l2Q51 2 622930 [k320,(l2Key l2M51 81956)],l2Q51 2 623954 [k320,(l2Key l2M51 98376)],l2Q51 2 98642 [k320,k800],l2Q51 2 99666 [k320,k797],l2Q51 2 346690 [(l2Key l2M51 394257),k320],l2Q51 3 356862804 [k733,k320,k802],l2Q51 3 105206098 [k320,k802,k803],l2Q51 2 348498 [k320,k802],l2Q51 2 364882 [k320,k348],l2Q51 3 120932675 [k680,k320,(l2Key l2M51 2064)],l2Q51 3 121981251 [k680,k320,k803],l2Q51 2 346145 [(l2Key l2M51 262144),k320],l2Q36 3 924159314 [k188,k189,(l2Key l2M36 414846225)],l2Q51 2 346193 [(l2Key l2M51 512),k320],l2Q51 2 346913 [(l2Key l2M51 33686545),k320]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB30 : Array LCR := #[l2Q51 2 361810 [k320,k370],l2Q51 3 118835537 [k809,k320,k797],l2Q51 2 346449 [k809,k320],l2Q51 3 354764625 [k734,k809,k320],l2Q51 3 117786896 [k633,k320,k800],l2Q51 3 923093264 [k633,k320,k735],l2Q51 2 346144 [k810,k320],l2Q51 2 346192 [(l2Key l2M51 256),k320],l2Q51 2 346912 [k812,k320],l2Q51 2 346960 [k813,k320],l2Q51 2 360786 [k320,(l2Key l2M51 168255285)],l2Q47 2 622930 [k273,(l2Key l2M47 81956)],l2Q51 2 886098 [k320,(l2Key l2M51 167910673)],l2Q51 2 889170 [k320,(l2Key l2M51 134614801)],l2Q51 2 346947 [k818,k320],l2Q51 2 345938 [k502,k809],l2Q43 3 118802704 [k264,k238,(l2Key l2M43 262146)],l2Q51 3 354240784 [k633,k502,k809],l2Q28 3 337970448 [k209,(l2Key l2M28 134582024),k132],l2Q51 2 349010 [k502,k802],l2Q51 3 357386563 [k680,k502,k802],l2Q38 3 339019058 [k361,k200,(l2Key l2M38 251665696)],l2Q51 2 331346 [k509,k680],l2Q51 2 346691 [(l2Key l2M51 4196380),k320],l2Q38 2 329010 [k361,k200],l2Q20 2 313137 [k323,k86],l2Q51 3 891568722 [k509,k633,k502],l2Q51 3 355289872 [k699,k502,k320],l2Q38 2 329537 [k744,k200],l2Q36 2 296530 [k696,k351],l2Q36 2 98610 [k311,(l2Key l2M36 1048577)],l2Q36 2 99634 [k311,(l2Key l2M36 262146)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB31 : Array LCR := #[l2Q36 2 102706 [k311,(l2Key l2M36 8388624)],l2Q36 2 313938 [k696,k311],l2Q36 2 622898 [k311,(l2Key l2M36 82180)],l2Q36 2 623922 [k311,(l2Key l2M36 98824)],l2Q36 2 313426 [k697,k311],l2Q36 2 103730 [k311,(l2Key l2M36 268436480)],l2Q36 2 626994 [k311,(l2Key l2M36 4196364)],l2Q36 1 818 [k830],l2Q36 2 628018 [k311,(l2Key l2M36 134220544)],l2Q36 3 391433010 [k830,k311,k189],l2Q51 2 628018 [(l2Key l2M51 105253917),k741],l2Q51 2 887635 [k833,k741],l2Q51 2 628000 [(l2Key l2M51 34030901),k742],l2Q51 2 887632 [k813,k742],l2Q51 2 870432 [k810,k502],l2Q51 2 870482 [(l2Key l2M51 1024),k502],l2Q51 2 871200 [k812,k502],l2Q51 2 361298 [k502,(l2Key l2M51 134306597)],l2Q51 2 344914 [k502,(l2Key l2M51 134307621)],l2Q51 2 870995 [k838,k502],l2Q51 2 870962 [(l2Key l2M51 33948673),k502],l2Q51 2 364370 [k502,(l2Key l2M51 205527836)],l2Q51 2 347986 [k502,k841],l2Q51 1 595 [k838],l2Q47 2 362835 [(l2Key l2M47 482351884),k576],l2Q51 1 339 [k841],l2Q51 2 871235 [k818,k502],l2Q51 2 346435 [k680,k320],l2Q36 2 622931 [k292,(l2Key l2M36 81925)],l2Q36 2 623955 [k292,(l2Key l2M36 360456)],l2Q36 2 627027 [k292,(l2Key l2M36 4194332)],l2Q36 2 98643 [k292,(l2Key l2M36 1048832)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2RuleB32 : Array LCR := #[l2Q36 2 99667 [k292,(l2Key l2M36 514)],l2Q36 2 347218 [k697,k292],l2Q36 2 100691 [k292,(l2Key l2M36 2098176)],l2Q36 2 102739 [k292,(l2Key l2M36 8390656)],l2Q36 2 347986 [k673,k292],l2Q36 3 388320851 [k738,k292,k189],l2Q36 2 296531 [k738,k351],l2Q36 2 347681 [k850,k292],l2Q36 3 660950305 [k351,k292,(l2Key l2M36 491545)],l2Q36 3 929385761 [k351,k292,(l2Key l2M36 412616960)],l2Q36 1 545 [k850],l2Q36 2 890145 [k351,(l2Key l2M36 2588699)],l2Q36 2 628001 [k351,(l2Key l2M36 402655488)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2Rule (i : ℕ) : LCR :=
  let bloc := (if i < 512 then (if i < 256 then (if i < 128 then (if i < 64 then (if i < 32 then l2RuleB0 else l2RuleB1) else (if i < 96 then l2RuleB2 else l2RuleB3)) else (if i < 192 then (if i < 160 then l2RuleB4 else l2RuleB5) else (if i < 224 then l2RuleB6 else l2RuleB7))) else (if i < 384 then (if i < 320 then (if i < 288 then l2RuleB8 else l2RuleB9) else (if i < 352 then l2RuleB10 else l2RuleB11)) else (if i < 448 then (if i < 416 then l2RuleB12 else l2RuleB13) else (if i < 480 then l2RuleB14 else l2RuleB15)))) else (if i < 768 then (if i < 640 then (if i < 576 then (if i < 544 then l2RuleB16 else l2RuleB17) else (if i < 608 then l2RuleB18 else l2RuleB19)) else (if i < 704 then (if i < 672 then l2RuleB20 else l2RuleB21) else (if i < 736 then l2RuleB22 else l2RuleB23))) else (if i < 896 then (if i < 832 then (if i < 800 then l2RuleB24 else l2RuleB25) else (if i < 864 then l2RuleB26 else l2RuleB27)) else (if i < 960 then (if i < 928 then l2RuleB28 else l2RuleB29) else (if i < 992 then l2RuleB30 else (if i < 1024 then l2RuleB31 else l2RuleB32))))))
  bloc.getD (i % 32) lcVide
abbrev lcInterval (P : ℕ → Bool) (a n : ℕ) := ∀ j : Fin n, P (a+j.val)=true
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem lcJoin {P a n k} (g : lcInterval P a n) (d : lcInterval P (a+n) k) : lcInterval P a (n+k) := by
  intro j
  by_cases h : j.val<n
  · exact g ⟨j.val,h⟩
  · have H := d ⟨j.val-n,by omega⟩
    simpa only [show a+n+(j.val-n)=a+j.val by omega] using H
def lcRule (i : ℕ) := (l2Rule i).val.1
theorem lcR0 : lcInterval lcRule 0 16 := by decide +kernel
theorem lcR16 : lcInterval lcRule 16 16 := by decide +kernel
theorem lcR32 : lcInterval lcRule 32 16 := by decide +kernel
theorem lcR48 : lcInterval lcRule 48 16 := by decide +kernel
theorem lcR64 : lcInterval lcRule 64 16 := by decide +kernel
theorem lcR80 : lcInterval lcRule 80 16 := by decide +kernel
theorem lcR96 : lcInterval lcRule 96 16 := by decide +kernel
theorem lcR112 : lcInterval lcRule 112 16 := by decide +kernel
theorem lcR128 : lcInterval lcRule 128 16 := by decide +kernel
theorem lcR144 : lcInterval lcRule 144 16 := by decide +kernel
theorem lcR160 : lcInterval lcRule 160 16 := by decide +kernel
theorem lcR176 : lcInterval lcRule 176 16 := by decide +kernel
theorem lcR192 : lcInterval lcRule 192 16 := by decide +kernel
theorem lcR208 : lcInterval lcRule 208 16 := by decide +kernel
theorem lcR224 : lcInterval lcRule 224 16 := by decide +kernel
theorem lcR240 : lcInterval lcRule 240 16 := by decide +kernel
theorem lcR256 : lcInterval lcRule 256 16 := by decide +kernel
theorem lcR272 : lcInterval lcRule 272 16 := by decide +kernel
theorem lcR288 : lcInterval lcRule 288 16 := by decide +kernel
theorem lcR304 : lcInterval lcRule 304 16 := by decide +kernel
theorem lcR320 : lcInterval lcRule 320 16 := by decide +kernel
theorem lcR336 : lcInterval lcRule 336 16 := by decide +kernel
theorem lcR352 : lcInterval lcRule 352 16 := by decide +kernel
theorem lcR368 : lcInterval lcRule 368 16 := by decide +kernel
theorem lcR384 : lcInterval lcRule 384 16 := by decide +kernel
theorem lcR400 : lcInterval lcRule 400 16 := by decide +kernel
theorem lcR416 : lcInterval lcRule 416 16 := by decide +kernel
theorem lcR432 : lcInterval lcRule 432 16 := by decide +kernel
theorem lcR448 : lcInterval lcRule 448 16 := by decide +kernel
theorem lcR464 : lcInterval lcRule 464 16 := by decide +kernel
theorem lcR480 : lcInterval lcRule 480 16 := by decide +kernel
theorem lcR496 : lcInterval lcRule 496 16 := by decide +kernel
theorem lcR512 : lcInterval lcRule 512 16 := by decide +kernel
theorem lcR528 : lcInterval lcRule 528 16 := by decide +kernel
theorem lcR544 : lcInterval lcRule 544 16 := by decide +kernel
theorem lcR560 : lcInterval lcRule 560 16 := by decide +kernel
theorem lcR576 : lcInterval lcRule 576 16 := by decide +kernel
theorem lcR592 : lcInterval lcRule 592 16 := by decide +kernel
theorem lcR608 : lcInterval lcRule 608 16 := by decide +kernel
theorem lcR624 : lcInterval lcRule 624 16 := by decide +kernel
theorem lcR640 : lcInterval lcRule 640 16 := by decide +kernel
theorem lcR656 : lcInterval lcRule 656 16 := by decide +kernel
theorem lcR672 : lcInterval lcRule 672 16 := by decide +kernel
theorem lcR688 : lcInterval lcRule 688 16 := by decide +kernel
theorem lcR704 : lcInterval lcRule 704 16 := by decide +kernel
theorem lcR720 : lcInterval lcRule 720 16 := by decide +kernel
theorem lcR736 : lcInterval lcRule 736 16 := by decide +kernel
theorem lcR752 : lcInterval lcRule 752 16 := by decide +kernel
theorem lcR768 : lcInterval lcRule 768 16 := by decide +kernel
theorem lcR784 : lcInterval lcRule 784 16 := by decide +kernel
theorem lcR800 : lcInterval lcRule 800 16 := by decide +kernel
theorem lcR816 : lcInterval lcRule 816 16 := by decide +kernel
theorem lcR832 : lcInterval lcRule 832 16 := by decide +kernel
theorem lcR848 : lcInterval lcRule 848 16 := by decide +kernel
theorem lcR864 : lcInterval lcRule 864 16 := by decide +kernel
theorem lcR880 : lcInterval lcRule 880 16 := by decide +kernel
theorem lcR896 : lcInterval lcRule 896 16 := by decide +kernel
theorem lcR912 : lcInterval lcRule 912 16 := by decide +kernel
theorem lcR928 : lcInterval lcRule 928 16 := by decide +kernel
theorem lcR944 : lcInterval lcRule 944 16 := by decide +kernel
theorem lcR960 : lcInterval lcRule 960 16 := by decide +kernel
theorem lcR976 : lcInterval lcRule 976 16 := by decide +kernel
theorem lcR992 : lcInterval lcRule 992 16 := by decide +kernel
theorem lcR1008 : lcInterval lcRule 1008 16 := by decide +kernel
theorem lcR1024 : lcInterval lcRule 1024 13 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem lcTout : lcInterval lcRule 0 1037 := (lcJoin (a:=0) (n:=512) (k:=525) (lcJoin (a:=0) (n:=256) (k:=256) (lcJoin (a:=0) (n:=128) (k:=128) (lcJoin (a:=0) (n:=64) (k:=64) (lcJoin (a:=0) (n:=32) (k:=32) (lcJoin (a:=0) (n:=16) (k:=16) lcR0 lcR16) (lcJoin (a:=32) (n:=16) (k:=16) lcR32 lcR48)) (lcJoin (a:=64) (n:=32) (k:=32) (lcJoin (a:=64) (n:=16) (k:=16) lcR64 lcR80) (lcJoin (a:=96) (n:=16) (k:=16) lcR96 lcR112))) (lcJoin (a:=128) (n:=64) (k:=64) (lcJoin (a:=128) (n:=32) (k:=32) (lcJoin (a:=128) (n:=16) (k:=16) lcR128 lcR144) (lcJoin (a:=160) (n:=16) (k:=16) lcR160 lcR176)) (lcJoin (a:=192) (n:=32) (k:=32) (lcJoin (a:=192) (n:=16) (k:=16) lcR192 lcR208) (lcJoin (a:=224) (n:=16) (k:=16) lcR224 lcR240)))) (lcJoin (a:=256) (n:=128) (k:=128) (lcJoin (a:=256) (n:=64) (k:=64) (lcJoin (a:=256) (n:=32) (k:=32) (lcJoin (a:=256) (n:=16) (k:=16) lcR256 lcR272) (lcJoin (a:=288) (n:=16) (k:=16) lcR288 lcR304)) (lcJoin (a:=320) (n:=32) (k:=32) (lcJoin (a:=320) (n:=16) (k:=16) lcR320 lcR336) (lcJoin (a:=352) (n:=16) (k:=16) lcR352 lcR368))) (lcJoin (a:=384) (n:=64) (k:=64) (lcJoin (a:=384) (n:=32) (k:=32) (lcJoin (a:=384) (n:=16) (k:=16) lcR384 lcR400) (lcJoin (a:=416) (n:=16) (k:=16) lcR416 lcR432)) (lcJoin (a:=448) (n:=32) (k:=32) (lcJoin (a:=448) (n:=16) (k:=16) lcR448 lcR464) (lcJoin (a:=480) (n:=16) (k:=16) lcR480 lcR496))))) (lcJoin (a:=512) (n:=256) (k:=269) (lcJoin (a:=512) (n:=128) (k:=128) (lcJoin (a:=512) (n:=64) (k:=64) (lcJoin (a:=512) (n:=32) (k:=32) (lcJoin (a:=512) (n:=16) (k:=16) lcR512 lcR528) (lcJoin (a:=544) (n:=16) (k:=16) lcR544 lcR560)) (lcJoin (a:=576) (n:=32) (k:=32) (lcJoin (a:=576) (n:=16) (k:=16) lcR576 lcR592) (lcJoin (a:=608) (n:=16) (k:=16) lcR608 lcR624))) (lcJoin (a:=640) (n:=64) (k:=64) (lcJoin (a:=640) (n:=32) (k:=32) (lcJoin (a:=640) (n:=16) (k:=16) lcR640 lcR656) (lcJoin (a:=672) (n:=16) (k:=16) lcR672 lcR688)) (lcJoin (a:=704) (n:=32) (k:=32) (lcJoin (a:=704) (n:=16) (k:=16) lcR704 lcR720) (lcJoin (a:=736) (n:=16) (k:=16) lcR736 lcR752)))) (lcJoin (a:=768) (n:=128) (k:=141) (lcJoin (a:=768) (n:=64) (k:=64) (lcJoin (a:=768) (n:=32) (k:=32) (lcJoin (a:=768) (n:=16) (k:=16) lcR768 lcR784) (lcJoin (a:=800) (n:=16) (k:=16) lcR800 lcR816)) (lcJoin (a:=832) (n:=32) (k:=32) (lcJoin (a:=832) (n:=16) (k:=16) lcR832 lcR848) (lcJoin (a:=864) (n:=16) (k:=16) lcR864 lcR880))) (lcJoin (a:=896) (n:=64) (k:=77) (lcJoin (a:=896) (n:=32) (k:=32) (lcJoin (a:=896) (n:=16) (k:=16) lcR896 lcR912) (lcJoin (a:=928) (n:=16) (k:=16) lcR928 lcR944)) (lcJoin (a:=960) (n:=32) (k:=45) (lcJoin (a:=960) (n:=16) (k:=16) lcR960 lcR976) (lcJoin (a:=992) (n:=16) (k:=29) lcR992 (lcJoin (a:=1008) (n:=16) (k:=13) lcR1008 lcR1024)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2Rules (i : Fin 1037) : (l2Rule i.val).val.1=true := by
  simpa only [Nat.zero_add,lcRule] using lcTout i
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2Leaf (get : ℕ → L2Cell) (i s f code : ℕ) (v : List ℕ) :=
  if code = 0 then vitesseZero f v
  else if code < 1037 then (l2Rule code).val.2 s f v
  else
    let j := code-1037
    let c := get j
    j < i && c.s≤s && (if c.wide then
      c.s < 127 && cutTest f c.f (normaliser c.s) c.av v []
    else c.f = f && v.all (fun w => c.av.contains w) && c.av.all v.contains)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2LeafOK {get : ℕ → L2Cell} {i s f code v} (before : ∀ j < i, (get j).claim) (ih : l2IH s)
    (nd : List.Nodup v) (h : l2Leaf get i s f code v = true) : Ban 208 f v := by
  unfold l2Leaf at h
  split at h
  · exact vitesseZero_ok h nd
  split at h
  · exact (l2Rule code).property s f v (l2Rules ⟨code,by assumption⟩) ih nd h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨lt,le⟩,ok⟩ := h
  have H := before _ lt (fun t ht hp => ih t (lt_of_lt_of_le ht le) hp)
  split at ok <;> rename_i flag
  · simp only [flag,ite_true] at H
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact cutTest_ok (l2Proj _ ok.1) H nd ok.2
  · simp [flag] at H
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at ok
    obtain ⟨⟨eq,sub⟩,rev⟩ := ok
    have e : v.toFinset=(get (code-1037)).av.toFinset := by ext x; simp only [List.mem_toFinset]; exact ⟨sub x,rev x⟩
    simpa only [Ban,eq,←e] using H

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2Walk (get : ℕ → L2Cell) (i s f : ℕ) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | v::vs, n =>
    l2Leaf get i s f (n &&& 4095) v && l2Walk get i s f vs (n >>> 12)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2WalkOK {get : ℕ → L2Cell} {i s f vs n} (before : ∀ j < i, (get j).claim) (ih : l2IH s)
    (h : l2Walk get i s f vs n = true) : ∀ v∈vs, v.Nodup → Ban 208 f v := by
  induction vs generalizing n with
  | nil => simp
  | cons a vs rec =>
    simp only [l2Walk,Bool.and_eq_true] at h
    intro v hv nd
    rcases List.mem_cons.mp hv with rfl|hx
    · exact l2LeafOK before ih nd h.1
    · exact rec h.2 _ hx nd

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2Check (get : ℕ → L2Cell) (i : ℕ) :=
  let c := get i
  decide c.av.Nodup &&
    (if c.wide then l2Walk get i c.s c.f (l2Subs c.f c.av) c.tape
    else 0<c.f && !(terminal 208 c.av) && l2Walk get i c.s (c.f-1) (l2Children 208 (c.f-1) c.av) c.tape)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2CheckOK {get : ℕ → L2Cell} {i} (before : ∀ j < i, (get j).claim) (h : l2Check get i = true) : (get i).claim := by
  intro ih
  simp only [l2Check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨nd,h⟩ := h
  split at h <;> rename_i flag
  · simp only [flag,ite_true]; exact l2Wide nd (l2WalkOK before ih h)
  · simp [flag]; simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
    obtain ⟨⟨pos,no⟩,kids⟩ := h
    have B := l2Branch nd no (l2WalkOK before ih kids)
    simpa only [Nat.sub_add_cancel pos] using B

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2Scatter : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, w => (w &&& 1) ||| (l2Scatter k (w >>> 1) <<< 16)

def l2Expand (s w : ℕ) := normaliser s ((l2Scatter 13 w * 65535) |||
  (((w >>> 13) * ((2^208-1)/65535)) <<< 208))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2Unpack (get : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, w => if w=0 then [] else get (w &&& 2047) :: l2Unpack get k (w >>> 11)

abbrev l2Span (get : ℕ → L2Cell) (a n : ℕ) := ∀ j : Fin n, l2Check get (a+j.val)=true

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2SpanAdd {get a n k} (left : l2Span get a n) (right : l2Span get (a+n) k) : l2Span get a (n+k) := by
  intro j
  by_cases h : j.val<n
  · exact left ⟨j.val,h⟩
  · have H := right ⟨j.val-n,by omega⟩
    simpa only [show a+n+(j.val-n)=a+j.val by omega] using H

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2Global {get n} (span : l2Span get 0 n) (i : ℕ) (hi : i<n) : (get i).claim := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply l2CheckOK (fun j lt => ih j lt (lt_trans lt hi))
    simpa using span ⟨i,hi⟩

def l2Pl (m v : ℕ) := (l2Flat v &&& m) ||| ((2^208-1) ^^^ (m &&& (2^208-1)))
def w3 : ℕ := l2Key l2M60 3670018
def w4 : ℕ := l2Pl l2M60 2490369
def w5 : ℕ := l2Key l2M60 360450
def w6 : ℕ := l2Pl l2M60 1130497
def w8 : ℕ := l2Key l2M61 98312
def w9 : ℕ := l2Pl l2M61 81924
def w11 : ℕ := l2Pl l2M7 131089
def w12 : ℕ := l2Pl l2M7 16389
def w14 : ℕ := l2Pl l2M14 393233
def w16 : ℕ := l2Pl l2M14 81925
def w19 : ℕ := l2Pl l2M53 98314
def w22 : ℕ := l2Pl l2M25 12140551
def w23 : ℕ := l2Pl l2M25 2490385
def w25 : ℕ := l2Pl l2M25 1130501
def w27 : ℕ := l2Pl l2M25 1425423
def w28 : ℕ := l2Pl l2M25 2588699
def w29 : ℕ := l2Pl l2M25 12451859
def w37 : ℕ := l2Pl l2M34 33947665
def w39 : ℕ := l2Pl l2M34 81957
def w42 : ℕ := l2Pl l2M10 3752099
def w44 : ℕ := l2Pl l2M10 36143171
def w45 : ℕ := l2Pl l2M10 36044801
def w47 : ℕ := l2Pl l2M10 1130529
def w48 : ℕ := l2Key l2M33 119931088
def w51 : ℕ := l2Pl l2M33 11010178
def w52 : ℕ := l2Pl l2M33 294986
def w56 : ℕ := l2Pl l2M10 37617795
def w57 : ℕ := l2Pl l2M10 1425507
def w64 : ℕ := l2Pl l2M43 36044817
def w66 : ℕ := l2Pl l2M43 1130533
def w70 : ℕ := l2Key l2M56 83361940
def w72 : ℕ := l2Pl l2M56 35782673
def w73 : ℕ := l2Pl l2M56 1064997
def w77 : ℕ := l2Pl l2M15 4196364
def w81 : ℕ := l2Pl l2M20 4213013
def w83 : ℕ := l2Pl l2M20 148757
def w84 : ℕ := l2Pl l2M20 132113
def w85 : ℕ := l2Pl l2M20 134237445
def w86 : ℕ := l2Pl l2M20 4328469
def w87 : ℕ := l2Pl l2M20 16645
def w88 : ℕ := l2Pl l2M20 134352145
def w92 : ℕ := l2Pl l2M28 394257
def w94 : ℕ := l2Pl l2M28 82181
def w95 : ℕ := l2Pl l2M30 412617474
def w98 : ℕ := l2Pl l2M30 98826
def w100 : ℕ := l2Pl l2M30 282593294
def w101 : ℕ := l2Pl l2M30 278396930
def w102 : ℕ := l2Pl l2M60 3653635
def w103 : ℕ := l2Pl l2M25 13713437
def w104 : ℕ := l2Pl l2M25 3620885
def w106 : ℕ := l2Pl l2M36 284772639
def w107 : ℕ := l2Pl l2M36 13715741
def w109 : ℕ := l2Pl l2M36 3622165
def w110 : ℕ := l2Pl l2M36 2491409
def w113 : ℕ := l2Pl l2M25 15073309
def w114 : ℕ := l2Pl l2M36 414797575
def w115 : ℕ := l2Pl l2M36 403787525
def w118 : ℕ := l2Pl l2M32 33290
def w121 : ℕ := l2Pl l2M6 4196360
def w122 : ℕ := l2Pl l2M6 33288
def w125 : ℕ := l2Pl l2M36 3655455
def w126 : ℕ := l2Pl l2M36 1130757
def w127 : ℕ := l2Pl l2M36 285084703
def w128 : ℕ := l2Pl l2M36 15076381
def w129 : ℕ := l2Pl l2M36 415108883
def w130 : ℕ := l2Pl l2M36 405147409
def w131 : ℕ := l2Pl l2M30 412699398
def w132 : ℕ := l2Pl l2M30 282675470
def w133 : ℕ := l2Pl l2M30 278479110
def w135 : ℕ := l2Pl l2M28 4672797
def w138 : ℕ := l2Pl l2M1 132097
def w139 : ℕ := l2Pl l2M1 16641
def w140 : ℕ := l2Pl l2M28 134696725
def w141 : ℕ := l2Pl l2M25 12533783
def w143 : ℕ := l2Key l2M36 418909982
def w146 : ℕ := l2Pl l2M8 272581891
def w147 : ℕ := l2Pl l2M8 2491393
def w149 : ℕ := l2Pl l2M8 1130753
def w150 : ℕ := l2Key l2M36 284690462
def w152 : ℕ := l2Key l2M36 415239964
def w155 : ℕ := l2Pl l2M11 4196356
def w156 : ℕ := l2Pl l2M11 16644
def w157 : ℕ := l2Pl l2M20 138431765
def w159 : ℕ := l2Key l2M63 402656512
def w160 : ℕ := l2Key l2M63 12584980
def w161 : ℕ := l2Pl l2M63 2229265
def w162 : ℕ := l2Pl l2M63 1065221
def w163 : ℕ := l2Pl l2M25 3751939
def w164 : ℕ := l2Pl l2M36 280576263
def w166 : ℕ := l2Pl l2M30 12683790
def w167 : ℕ := l2Pl l2M30 10043398
def w168 : ℕ := l2Pl l2M30 402754314
def w169 : ℕ := l2Pl l2M8 3751939
def w170 : ℕ := l2Pl l2M30 270090498
def w172 : ℕ := l2Pl l2M60 3751939
def w173 : ℕ := l2Pl l2M60 2588675
def w175 : ℕ := l2Pl l2M28 134303493
def w176 : ℕ := l2Pl l2M28 4278557
def w177 : ℕ := l2Pl l2M28 493081
def w179 : ℕ := l2Pl l2M30 1164046
def w181 : ℕ := l2Pl l2M8 1426179
def w182 : ℕ := l2Pl l2M8 377601
def w183 : ℕ := l2Pl l2M28 134598413
def w184 : ℕ := l2Pl l2M28 377613
def w185 : ℕ := l2Pl l2M8 272499715
def w187 : ℕ := l2Pl l2M36 1426191
def w188 : ℕ := l2Pl l2M8 272187651
def w190 : ℕ := l2Pl l2M36 416370461
def w191 : ℕ := l2Pl l2M20 4210709
def w193 : ℕ := l2Pl l2M36 2590235
def w197 : ℕ := l2Pl l2M45 279445506
def w198 : ℕ := l2Pl l2M45 2524698
def w200 : ℕ := l2Pl l2M8 2590211
def w201 : ℕ := l2Pl l2M8 493057
def w203 : ℕ := l2Pl l2M45 414060050
def w205 : ℕ := l2Pl l2M45 295434
def w206 : ℕ := l2Pl l2M45 284036122
def w207 : ℕ := l2Pl l2M45 279839762
def w208 : ℕ := l2Pl l2M28 4590621
def w211 : ℕ := l2Pl l2M16 4196368
def w212 : ℕ := l2Pl l2M16 132112
def w213 : ℕ := l2Pl l2M36 16207133
def w214 : ℕ := l2Key l2M20 4212996
def w215 : ℕ := l2Pl l2M8 405145345
def w216 : ℕ := l2Pl l2M8 403785473
def w218 : ℕ := l2Pl l2M36 418991903
def w222 : ℕ := l2Pl l2M52 295426
def w225 : ℕ := l2Pl l2M25 376845
def w226 : ℕ := l2Pl l2M28 4573981
def w227 : ℕ := l2Pl l2M20 134235393
def w229 : ℕ := l2Pl l2M25 491545
def w230 : ℕ := l2Pl l2M28 134614801
def w231 : ℕ := l2Pl l2M36 406277909
def w232 : ℕ := l2Key l2M20 134236420
def w236 : ℕ := l2Pl l2M54 294922
def w238 : ℕ := l2Pl l2M45 413666818
def w239 : ℕ := l2Pl l2M45 33290
def w240 : ℕ := l2Pl l2M45 283641882
def w253 : ℕ := l2Key l2M45 295432
def w255 : ℕ := l2Pl l2M28 509725
def w262 : ℕ := l2Pl l2M67 134612480
def w263 : ℕ := l2Pl l2M67 134514176
def w264 : ℕ := l2Key l2M67 394240
def w265 : ℕ := l2Pl l2M67 295424
def w272 : ℕ := l2Pl l2M60 1425411
def w274 : ℕ := l2Pl l2M60 4063235
def w275 : ℕ := l2Pl l2M30 33290
def w277 : ℕ := l2Pl l2M28 134713113
def w278 : ℕ := l2Pl l2M20 138546453
def w280 : ℕ := l2Pl l2M36 417730333
def w281 : ℕ := l2Pl l2M20 4325397
def w284 : ℕ := l2Pl l2M28 4689437
def w285 : ℕ := l2Pl l2M20 134350081
def w288 : ℕ := l2Pl l2M29 98818
def w295 : ℕ := l2Key l2M30 98824
def w310 : ℕ := l2Pl l2M25 4063235
def w311 : ℕ := l2Pl l2M36 280888339
def w313 : ℕ := l2Pl l2M45 12880410
def w314 : ℕ := l2Pl l2M45 11403282
def w315 : ℕ := l2Pl l2M45 402951690
def w316 : ℕ := l2Pl l2M8 4063235
def w317 : ℕ := l2Pl l2M45 271451138
def w320 : ℕ := l2Key l2M20 4328464
def w321 : ℕ := l2Pl l2M36 419303199
def w324 : ℕ := l2Key l2M20 134351888
def w327 : ℕ := l2Key l2M63 413666304
def w328 : ℕ := l2Pl l2M63 3294485
def w329 : ℕ := l2Pl l2M63 13650197
def w330 : ℕ := l2Pl l2M63 14814229
def w331 : ℕ := l2Pl l2M20 134351889
def w332 : ℕ := l2Key l2M20 138415124
def w333 : ℕ := l2Key l2M63 412616960
def w334 : ℕ := l2Pl l2M20 134236421
def w335 : ℕ := l2Key l2M20 138414356
def w340 : ℕ := l2Key l2M63 418909460
def w345 : ℕ := l2Pl l2M63 403721477
def w346 : ℕ := l2Key l2M20 138415120
def w347 : ℕ := l2Pl l2M63 404884753
def w348 : ℕ := l2Key l2M20 138414340
def w351 : ℕ := l2Key l2M63 406324480
def w352 : ℕ := l2Pl l2M20 134235397
def w353 : ℕ := l2Pl l2M20 134350097
def w354 : ℕ := l2Key l2M63 283641872
def w357 : ℕ := l2Key l2M63 282593284
def w362 : ℕ := l2Pl l2M13 394241
def w363 : ℕ := l2Pl l2M13 82177
def w365 : ℕ := l2Key l2M63 16252948
def w367 : ℕ := l2Key l2M7 4210692
def w373 : ℕ := l2Key l2M8 405276162
def w375 : ℕ := l2Key l2M8 404226818
def w378 : ℕ := l2Pl l2M5 33948673
def w380 : ℕ := l2Pl l2M5 82209
def w382 : ℕ := l2Pl l2M19 50352417
def w384 : ℕ := l2Pl l2M19 33703201
def w385 : ℕ := l2Pl l2M19 33686529
def w387 : ℕ := l2Pl l2M13 377601
def w389 : ℕ := l2Pl l2M10 52822241
def w390 : ℕ := l2Pl l2M10 37175329
def w394 : ℕ := l2Pl l2M46 37176609
def w395 : ℕ := l2Pl l2M46 36045825
def w396 : ℕ := l2Pl l2M46 1426275
def w398 : ℕ := l2Pl l2M46 36144707
def w399 : ℕ := l2Pl l2M46 1130785
def w400 : ℕ := l2Key l2M23 17907936
def w402 : ℕ := l2Pl l2M23 1572994
def w403 : ℕ := l2Pl l2M23 1163362
def w406 : ℕ := l2Pl l2M21 271057026
def w407 : ℕ := l2Pl l2M21 36079170
def w408 : ℕ := l2Pl l2M21 33346
def w410 : ℕ := l2Pl l2M5 34064225
def w411 : ℕ := l2Pl l2M46 37209955
def w413 : ℕ := l2Pl l2M17 50730048
def w414 : ℕ := l2Pl l2M17 50631232
def w416 : ℕ := l2Pl l2M17 295488
def w418 : ℕ := l2Key l2M2 16810048
def w419 : ℕ := l2Pl l2M2 32834
def w420 : ℕ := l2Key l2M46 50696930
def w421 : ℕ := l2Pl l2M5 50730081
def w422 : ℕ := l2Key l2M5 50730048
def w423 : ℕ := l2Pl l2M5 34030881
def w424 : ℕ := l2Pl l2M46 52926179
def w425 : ℕ := l2Pl l2M46 52827361
def w427 : ℕ := l2Pl l2M2 524418
def w428 : ℕ := l2Pl l2M21 305005698
def w430 : ℕ := l2Pl l2M21 295490
def w433 : ℕ := l2Pl l2M9 270008450
def w434 : ℕ := l2Pl l2M9 98882
def w436 : ℕ := l2Pl l2M23 1654946
def w437 : ℕ := l2Pl l2M23 98370
def w440 : ℕ := l2Pl l2M12 16880224
def w441 : ℕ := l2Pl l2M12 16863584
def w443 : ℕ := l2Pl l2M12 82208
def w445 : ℕ := l2Pl l2M9 270090658
def w448 : ℕ := l2Pl l2M18 272122273
def w449 : ℕ := l2Pl l2M18 2229249
def w450 : ℕ := l2Pl l2M18 1065249
def w451 : ℕ := l2Pl l2M21 2621570
def w452 : ℕ := l2Pl l2M46 272187811
def w453 : ℕ := l2Pl l2M9 270124002
def w454 : ℕ := l2Pl l2M46 272483299
def w455 : ℕ := l2Pl l2M9 16880354
def w456 : ℕ := l2Pl l2M17 50335808
def w457 : ℕ := l2Pl l2M17 33982016
def w462 : ℕ := l2Key l2M13 134579968
def w463 : ℕ := l2Pl l2M13 493057
def w467 : ℕ := l2Pl l2M72 406340865
def w468 : ℕ := l2Key l2M72 402654464
def w469 : ℕ := l2Pl l2M72 2229249
def w470 : ℕ := l2Pl l2M72 1065217
def w474 : ℕ := l2Pl l2M3 16781376
def w475 : ℕ := l2Pl l2M3 33344
def w476 : ℕ := l2Key l2M12 134320960
def w477 : ℕ := l2Pl l2M12 134304544
def w478 : ℕ := l2Pl l2M12 16781408
def w479 : ℕ := l2Pl l2M9 404312994
def w480 : ℕ := l2Pl l2M9 402756418
def w484 : ℕ := l2Pl l2M73 52854978
def w485 : ℕ := l2Key l2M73 50331840
def w486 : ℕ := l2Pl l2M73 2621570
def w487 : ℕ := l2Pl l2M73 294978
def w488 : ℕ := l2Pl l2M21 52860610
def w489 : ℕ := l2Key l2M21 52565120
def w490 : ℕ := l2Pl l2M21 402953794
def w491 : ℕ := l2Pl l2M21 405280386
def w497 : ℕ := l2Key l2M21 50730048
def w498 : ℕ := l2Key l2M21 52822208
def w501 : ℕ := l2Key l2M72 405275648
def w502 : ℕ := l2Pl l2M72 272122113
def w503 : ℕ := l2Pl l2M18 406345121
def w504 : ℕ := l2Pl l2M18 35783681
def w507 : ℕ := l2Pl l2M46 406411171
def w508 : ℕ := l2Pl l2M9 1654946
def w510 : ℕ := l2Pl l2M5 34047553
def w511 : ℕ := l2Key l2M17 168171008
def w513 : ℕ := l2Pl l2M24 286789792
def w514 : ℕ := l2Pl l2M24 16781472
def w515 : ℕ := l2Pl l2M24 270025120
def w516 : ℕ := l2Pl l2M18 16673
def w518 : ℕ := l2Pl l2M5 16673
def w520 : ℕ := l2Pl l2M5 394241
def w523 : ℕ := l2Key l2M1 134234368
def w524 : ℕ := l2Pl l2M5 50418017
def w525 : ℕ := l2Pl l2M5 377697
def w528 : ℕ := l2Pl l2M4 16781344
def w529 : ℕ := l2Pl l2M4 16672
def w530 : ℕ := l2Pl l2M24 403722528
def w532 : ℕ := l2Pl l2M46 403789601
def w534 : ℕ := l2Pl l2M9 1164130
def w536 : ℕ := l2Key l2M46 272466626
def w537 : ℕ := l2Pl l2M21 50631362
def w538 : ℕ := l2Pl l2M5 134305569
def w540 : ℕ := l2Key l2M46 322441442
def w544 : ℕ := l2Pl l2M46 82209
def w546 : ℕ := l2Pl l2M10 81953
def w550 : ℕ := l2Pl l2M18 403723553
def w553 : ℕ := l2Key l2M46 271057026
def w560 : ℕ := l2Key l2M23 96
def w561 : ℕ := l2Pl l2M23 1163266
def w562 : ℕ := l2Key l2M9 1130848
def w563 : ℕ := l2Pl l2M74 17842336
def w564 : ℕ := l2Key l2M74 1572992
def w566 : ℕ := l2Pl l2M74 18350240
def w568 : ℕ := l2Pl l2M74 1064992
def w569 : ℕ := l2Pl l2M9 404231042
def w571 : ℕ := l2Key l2M23 16777312
def w573 : ℕ := l2Key l2M23 17842336
def w574 : ℕ := l2Pl l2M46 51466721
def w575 : ℕ := l2Pl l2M5 50828897
def w579 : ℕ := l2Pl l2M9 17945570
def w580 : ℕ := l2Pl l2M5 50713441
def w581 : ℕ := l2Pl l2M46 51762147
def w583 : ℕ := l2Pl l2M10 51462369
def w589 : ℕ := l2Key l2M9 420565984
def w590 : ℕ := l2Pl l2M46 454121441
def w600 : ℕ := l2Pl l2M18 305792129
def w602 : ℕ := l2Pl l2M24 1065248
def w603 : ℕ := l2Pl l2M5 134600545
def w604 : ℕ := l2Pl l2M9 403821410
def w605 : ℕ := l2Pl l2M46 404084579
def w606 : ℕ := l2Key l2M5 134304544
def w608 : ℕ := l2Pl l2M73 53346498
def w613 : ℕ := l2Pl l2M8 1065217
def w617 : ℕ := l2Key l2M13 768
def w618 : ℕ := l2Pl l2M13 376833
def w619 : ℕ := l2Key l2M5 361280
def w623 : ℕ := l2Key l2M13 134218496
def w625 : ℕ := l2Key l2M46 1164130
def w627 : ℕ := l2Pl l2M46 406706147
def w628 : ℕ := l2Pl l2M46 377697
def w629 : ℕ := l2Pl l2M46 1425507
def w631 : ℕ := l2Pl l2M18 440014209
def w632 : ℕ := l2Pl l2M10 33947649
def w633 : ℕ := l2Pl l2M46 33948673
def w634 : ℕ := l2Key l2M46 270008450
def w636 : ℕ := l2Pl l2M46 438703873
def w642 : ℕ := l2Pl l2M18 51401121
def w643 : ℕ := l2Key l2M18 405279872
def w644 : ℕ := l2Pl l2M18 52565153
def w647 : ℕ := l2Key l2M18 404230528
def w649 : ℕ := l2Key l2M18 406324480
def w650 : ℕ := l2Key l2M46 3670146
def w651 : ℕ := l2Key l2M46 134223616
def w652 : ℕ := l2Pl l2M46 53991395
def w653 : ℕ := l2Pl l2M46 1426179
def w654 : ℕ := l2Pl l2M8 394241
def w655 : ℕ := l2Pl l2M46 2491393
def w656 : ℕ := l2Key l2M46 16781536
def w659 : ℕ := l2Key l2M13 134514176
def w660 : ℕ := l2Pl l2M8 2229249
def w662 : ℕ := l2Pl l2M9 33346
def w666 : ℕ := l2Pl l2M10 1064993
def w667 : ℕ := l2Pl l2M46 1065249
def w673 : ℕ := l2Pl l2M27 81953
def w674 : ℕ := l2Key l2M73 52560000
def w675 : ℕ := l2Pl l2M73 36077634
def w676 : ℕ := l2Pl l2M24 16781344
def w677 : ℕ := l2Pl l2M5 493057
def w680 : ℕ := l2Pl l2M9 1572994
def w682 : ℕ := l2Pl l2M5 168171265
def w686 : ℕ := l2Key l2M46 98882
def w690 : ℕ := l2Pl l2M46 35783681
def w691 : ℕ := l2Pl l2M22 402690626
def w694 : ℕ := l2Pl l2M22 268993218
def w695 : ℕ := l2Pl l2M22 268959874
def w696 : ℕ := l2Key l2M9 404230528
def w697 : ℕ := l2Pl l2M9 270107330
def w699 : ℕ := l2Pl l2M72 406455553
def w700 : ℕ := l2Key l2M9 16880224
def w702 : ℕ := l2Key l2M5 184915808
def w705 : ℕ := l2Key l2M46 453351394
def w707 : ℕ := l2Pl l2M46 322835683
def w708 : ℕ := l2Pl l2M46 306054275
def w709 : ℕ := l2Pl l2M73 36569218
def w710 : ℕ := l2Key l2M73 50724928
def w711 : ℕ := l2Pl l2M72 272237569
def w712 : ℕ := l2Key l2M72 404226304
def w713 : ℕ := l2Pl l2M46 50730209
def w714 : ℕ := l2Pl l2M10 34046019
def w715 : ℕ := l2Pl l2M8 270090499
def w716 : ℕ := l2Key l2M46 404232066
def w717 : ℕ := l2Key l2M46 52827328
def w719 : ℕ := l2Pl l2M17 50724928
def w722 : ℕ := l2Key l2M21 419435200
def w723 : ℕ := l2Pl l2M46 455481313
def w724 : ℕ := l2Pl l2M46 52822241
def w726 : ℕ := l2Pl l2M46 52565153
def w729 : ℕ := l2Pl l2M10 50724961
def w731 : ℕ := l2Pl l2M10 52560033
def w732 : ℕ := l2Key l2M46 456660962
def w733 : ℕ := l2Pl l2M18 322573473
def w734 : ℕ := l2Pl l2M46 50730081
def w738 : ℕ := l2Pl l2M46 440276867
def w740 : ℕ := l2Key l2M22 419435200
def w742 : ℕ := l2Pl l2M22 33346
def w743 : ℕ := l2Key l2M19 184554784
def w744 : ℕ := l2Pl l2M19 167908609
def w745 : ℕ := l2Pl l2M19 16673
def w746 : ℕ := l2Key l2M46 406328704
def w749 : ℕ := l2Key l2M24 404226304
def w750 : ℕ := l2Key l2M18 184554784
def w751 : ℕ := l2Key l2M46 406324994
def w753 : ℕ := l2Key l2M46 405280386
def w759 : ℕ := l2Pl l2M22 285741250
def w761 : ℕ := l2Key l2M46 452990656
def w763 : ℕ := l2Key l2M46 452990368
def w764 : ℕ := l2Key l2M46 419435488
def w765 : ℕ := l2Key l2M46 184555360
def w772 : ℕ := l2Key l2M20 134352144
def w778 : ℕ := l2Pl l2M51 71387453
def w779 : ℕ := l2Pl l2M51 33948689
def w780 : ℕ := l2Pl l2M51 377709
def w783 : ℕ := l2Pl l2M38 117576753
def w784 : ℕ := l2Pl l2M38 71321909
def w785 : ℕ := l2Pl l2M38 33686545
def w786 : ℕ := l2Pl l2M38 16677
def w790 : ℕ := l2Pl l2M51 134307621
def w791 : ℕ := l2Pl l2M51 34064253
def w794 : ℕ := l2Pl l2M40 71305240
def w796 : ℕ := l2Pl l2M40 295496
def w806 : ℕ := l2Pl l2M51 82213
def w808 : ℕ := l2Pl l2M38 167910673
def w811 : ℕ := l2Pl l2M38 33703221
def w812 : ℕ := l2Pl l2M40 33352
def w813 : ℕ := l2Key l2M28 134220800
def w817 : ℕ := l2Pl l2M40 121641048
def w818 : ℕ := l2Pl l2M40 71600728
def w831 : ℕ := l2Key l2M37 117571632
def w833 : ℕ := l2Pl l2M37 33685521
def w834 : ℕ := l2Pl l2M37 16421
def w835 : ℕ := l2Pl l2M38 134241573
def w840 : ℕ := l2Pl l2M51 34047577
def w841 : ℕ := l2Pl l2M51 205610813
def w842 : ℕ := l2Pl l2M34 34046041
def w843 : ℕ := l2Pl l2M34 117833841
def w852 : ℕ := l2Key l2M5 33982016
def w853 : ℕ := l2Pl l2M51 117838961
def w855 : ℕ := l2Pl l2M51 168173329
def w856 : ℕ := l2Pl l2M5 33947649
def w857 : ℕ := l2Pl l2M40 205528600
def w858 : ℕ := l2Pl l2M40 105253912
def w860 : ℕ := l2Pl l2M40 134520392
def w861 : ℕ := l2Pl l2M40 122035288
def w866 : ℕ := l2Pl l2M51 122035325
def w867 : ℕ := l2Pl l2M38 239213845
def w869 : ℕ := l2Pl l2M14 491529
def w871 : ℕ := l2Pl l2M20 134352129
def w872 : ℕ := l2Pl l2M28 394241
def w873 : ℕ := l2Pl l2M20 132097
def w877 : ℕ := l2Key l2M40 50730048
def w881 : ℕ := l2Key l2M28 4197404
def w883 : ℕ := l2Pl l2M17 50729024
def w884 : ℕ := l2Pl l2M17 33980992
def w888 : ℕ := l2Pl l2M38 121657653
def w889 : ℕ := l2Pl l2M38 33686529
def w890 : ℕ := l2Pl l2M38 121773109
def w894 : ℕ := l2Key l2M38 255860020
def w899 : ℕ := l2Key l2M38 88086564
def w900 : ℕ := l2Key l2M38 134219008
def w903 : ℕ := l2Pl l2M47 412621698
def w906 : ℕ := l2Pl l2M47 278397058
def w907 : ℕ := l2Pl l2M47 98890
def w912 : ℕ := l2Pl l2M50 349702276
def w914 : ℕ := l2Pl l2M50 1065252
def w915 : ℕ := l2Pl l2M78 448667539
def w916 : ℕ := l2Pl l2M78 438705937
def w917 : ℕ := l2Key l2M78 117444832
def w918 : ℕ := l2Key l2M78 79693852
def w919 : ℕ := l2Pl l2M78 36144731
def w920 : ℕ := l2Pl l2M78 1130789
def w921 : ℕ := l2Pl l2M78 46006419
def w922 : ℕ := l2Key l2M78 402661120
def w923 : ℕ := l2Key l2M78 280494210
def w925 : ℕ := l2Pl l2M78 36045841
def w926 : ℕ := l2Pl l2M78 448765915
def w927 : ℕ := l2Key l2M78 414719874
def w928 : ℕ := l2Pl l2M78 448782335
def w929 : ℕ := l2Key l2M78 447618706
def w930 : ℕ := l2Key l2M78 361034
def w931 : ℕ := l2Pl l2M78 448749495
def w932 : ℕ := l2Key l2M78 412703654
def w933 : ℕ := l2Key l2M78 403021642
def w934 : ℕ := l2Pl l2M78 1426287
def w935 : ℕ := l2Key l2M78 447651546
def w936 : ℕ := l2Key l2M78 412736494
def w937 : ℕ := l2Pl l2M78 440391651
def w938 : ℕ := l2Pl l2M78 415223583
def w939 : ℕ := l2Key l2M78 412621698
def w940 : ℕ := l2Key l2M78 130029820
def w941 : ℕ := l2Pl l2M78 118575589
def w942 : ℕ := l2Key l2M78 520101856
def w943 : ℕ := l2Pl l2M78 532553715
def w944 : ℕ := l2Pl l2M78 1311491
def w945 : ℕ := l2Key l2M78 447717082
def w946 : ℕ := l2Pl l2M78 81005343
def w947 : ℕ := l2Pl l2M78 118756323
def w948 : ℕ := l2Pl l2M78 36160637
def w949 : ℕ := l2Key l2M78 447356048
def w950 : ℕ := l2Key l2M78 114796
def w951 : ℕ := l2Pl l2M78 448404881
def w956 : ℕ := l2Pl l2M78 536748031
def w957 : ℕ := l2Pl l2M78 406718211
def w958 : ℕ := l2Pl l2M78 415108883
def w959 : ℕ := l2Pl l2M78 134086911
def w961 : ℕ := l2Pl l2M78 440276867
def w962 : ℕ := l2Pl l2M78 457054179
def w963 : ℕ := l2Pl l2M78 519970719
def w964 : ℕ := l2Pl l2M78 314442899
def w965 : ℕ := l2Pl l2M78 119936241
def w971 : ℕ := l2Key l2M78 483924894
def v0 : List ℕ := [k84,k85,w88]
def v1 : List ℕ := [k84,w85,w88]
def v2 : List ℕ := [w84,k84,k85]
def v3 : List ℕ := [w92,k130,k131]
def v4 : List ℕ := [k186,w107,k187]
def v5 : List ℕ := [k186,k187,w115]
def v6 : List ℕ := [k185,k186,k187]
def v7 : List ℕ := [k186,w128,k187]
def v8 : List ℕ := [k186,k187,w130]
def v9 : List ℕ := [k186,k187,w152]
def v10 : List ℕ := [w181,w147,k30]
def v11 : List ℕ := [w147,k30,k48]
def v12 : List ℕ := [w378,k17,k18]
def v13 : List ℕ := [k259,k260,k261]
def v14 : List ℕ := [w406,k91,k92]
def v15 : List ℕ := [k260,w420,k261]
def v16 : List ℕ := [w425,w424,k261]
def v17 : List ℕ := [k259,w425,k261]
def v18 : List ℕ := [k260,w425,k261]
def v19 : List ℕ := [w433,k35,k36]
def v20 : List ℕ := [k35,k567,k36]
def v21 : List ℕ := [w448,k76,k77]
def v22 : List ℕ := [w452,k260,k261]
def v23 : List ℕ := [w454,k260,k261]
def v24 : List ℕ := [k91,k107,k92]
def v25 : List ℕ := [k260,k261,k573]
def v26 : List ℕ := [w510,k17,k18]
def v27 : List ℕ := [k17,k18,k550]
def v28 : List ℕ := [k260,k261,w532]
def v29 : List ℕ := [k260,k261,k262]
def v30 : List ℕ := [w425,k261,k262]
def v31 : List ℕ := [k260,k262,k573]
def v32 : List ℕ := [k17,k18,w538]
def v33 : List ℕ := [k76,k77,k106]
def v34 : List ℕ := [w45,k41,k42]
def v35 : List ℕ := [k41,k42,w389]
def v36 : List ℕ := [w147,k29,k30]
def v37 : List ℕ := [k259,k260,k262]
def v38 : List ℕ := [w644,k77,k106]
def v39 : List ℕ := [w425,k261,k573]
def v40 : List ℕ := [w425,w707,k261]
def v41 : List ℕ := [k318,k319,w790]
def v42 : List ℕ := [k317,k318,k319]
def v43 : List ℕ := [k130,k514,k131]
def v44 : List ℕ := [w918,w917,w922]
def v45 : List ℕ := [w922,w915,w931]
def v46 : List ℕ := [w932,w922,w915]
def v47 : List ℕ := [w917,w933,w915]
def v48 : List ℕ := [w917,w922,w915]
def v49 : List ℕ := [w940,w922,w915]
def v50 : List ℕ := w411::v13
def v51 : List ℕ := k259::v18
def v52 : List ℕ := w433::v20
def v53 : List ℕ := w378::v27
def v54 : List ℕ := k260::v30
def v55 : List ℕ := w395::v13
def v56 : List ℕ := k259::v25
def v57 : List ℕ := w918::v48
def v58 : List ℕ := w395::k259::v23
def v59 : List ℕ := k257::v55
def v60 : List ℕ := w396::v55
def v61 : List ℕ := w925::w918::v47
def v62 : List ℕ := w925::v57
def l2C (s f b : ℕ) (v : List ℕ) (t : ℕ) : L2Cell := ⟨s,f,b != 0,v,t⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB0 : Array L2Cell := #[l2C 5 0 1 [(l2Pl l2M0 16385),(l2Pl l2M0 131073)] 0x0,l2C 15 2 1 [w6,w5,w4,w3] 0x0,l2C 19 1 1 [w9,w8,(l2Pl l2M61 4194316)] 0x0,l2C 21 3 1 [w12,w11,k25] 0x0,l2C 23 4 1 [w16,k58,w14,k60] 0x8,l2C 27 3 1 [k384,w19,(l2Pl l2M53 9961474),k387] 0x0,l2C 31 5 0 [w25,k111,w23,w22,k114] (fromWords [0x800800800800,0x80080f9014014]),l2C 31 5 0 [w25,w27,w23,k113,k114] (fromWords [368730,0x5a05a05a05a0,0x5a0000000f,0x900005a0f9008291]),l2C 31 5 0 [w25,w23,w28,k113,k114] (fromWords [499834,0x7a00007a0d00,0x7a0d000827a07,0xa07a07a000000000]),l2C 31 5 0 [w25,k111,w23,w29,k114] (fromWords [320,0x140080080080d000,0x8008000008000000]),l2C 31 5 0 [w25,k111,w23,k114,k275] (fromWords [0x14014000000000,0x80080080080080,0x800800800000800,0x8008000008000000]),l2C 31 6 0 [w25,k111,w23,k113,k114] (fromWords [5370020160,0x1401441701401400,0xd00000d0014014,0x140140140144160,0x1400800800800801,0x4014008014014014,0x80080080080084,0x1500800800800800,0x8008008414008008,0xf90000f90140,0x1401401401401441,0x30140d00f90000d0]),l2C 31 6 1 [w25,k111,w23,k113,k114] 0x418,l2C 51 2 1 [(l2Pl l2M62 81956),(l2Key l2M62 98376),(l2Pl l2M62 71303180),(l2Key l2M62 83886176)] 0x0,l2C 55 5 1 [w39,k168,w37,k170,k171] 0x14,l2C 31 5 0 [w23,w28,k113,w22,k114] (fromWords [0x7a07a00007a00,33402]),l2C 31 5 0 [(l2Pl l2M25 81925),k111,w23,w22,k114] (fromWords [0x800800800800,0x80140140080f9]),l2C 31 6 0 [k111,w23,k113,w22,k114] (fromWords [1311040,0x1401401401401441,0xd014000000000000,320,0x1401401401401400,0x8008008008008008,0x80080080080140,0x1401401400800800,0x800800841c008008]),l2C 31 6 1 [k111,w23,k113,w22,k114] 0x41e,l2C 47 5 0 [w45,w44,k41,w42,k42] (fromWords [2177792,0x6e06e00006e]),l2C 47 5 0 [w47,k395,w44,k41,k42] (fromWords [0x210210020fa00,0x2002000002002002]),l2C 47 6 0 [w47,w45,w44,k41,k42] (fromWords [0x2102102102,0x1021021000000000,0x210210210210,0x2102102142102100,0x2002002002002002,0x20020024200020,0x200200200200200,0x2002021021021021]),l2C 47 6 1 [w47,w45,w44,k41,k42] 0x422,l2C 62 5 0 [w52,w51,k162,(l2Key l2M33 83886272),w48] (fromWords [72763768864,0x20f90f900000000,0x2002002000000000]),l2C 62 5 0 [w52,k160,w51,(l2Pl l2M33 82313370),w48] (fromWords [2312704,0x2b30000002b32b3]),l2C 62 6 0 [w52,k160,w51,k162,w48] (fromWords [2,0x20020020020020,512,0x2002002002002425,0x210f10f10f10f1,0xf10f10f42410f10,0xf10f10f10f000000,537002016,0x200000000000010,0xf10f10f10f10f10f]),l2C 62 6 1 [w52,k160,w51,k162,w48] 0x426,l2C 31 5 0 [w25,w27,k113,w29,k114] (fromWords [0x5a05a00005a00,33425]),l2C 31 5 0 [w25,k111,(l2Pl l2M25 393233),w29,k114] (fromWords [320,0x140080080080d000,0x8008000008000000]),l2C 31 6 0 [w25,k111,k113,w29,k114] (fromWords [1311040,0x1401401401401442,0x9014008008008008,0x80080080080080,0x801401401401400,0x8008008008008428,0x80080000000000,1,0x4014014014014014]),l2C 31 6 1 [w25,k111,k113,w29,k114] 0x42a,l2C 47 5 0 [k39,w57,w45,w56,k42] (fromWords [0x5c05c00005c00,8579])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB1 : Array L2Cell := #[l2C 47 5 0 [w47,k39,k108,w56,k42] (fromWords [528,0x2100000000200200,0x200000200202d02d]),l2C 47 6 0 [w47,k39,w45,w56,k42] (fromWords [2163216,0x2102102102102142,0xd021000000000000,528,0x2102102102102100,0x2002002002002002,0x42c0020020020020,0x200200200200200,0x2002021021021021]),l2C 47 6 1 [w47,k39,w45,w56,k42] 0x42e,l2C 63 7 0 [w66,k233,w64,k235,(l2Pl l2M43 46006419),k236,k237] (fromWords [0x4e04e04e0430270,0x4e04e02700c04304,0x300c04e04e04e04e,0x430430430430430,0x400431320f113204,0x132040040040040,0x4004e04e04e04e0,0x4e13204e04304304,0x30430400d110e131,0x10e13110e10e10e1,0xe10e10e10e10e13,0x210e10e10e10e03d,0x10e03d18203d1820,0x3d03d03d03d04003,0xd03d03d03d03d03d]),l2C 63 7 0 [w66,k233,w64,k475,k236,k237] (fromWords [0xd10d10d1,0xd10d10d10250d10,0xd10d10d10d102502,0x5025025025025040,0x2504004e0400d10,0xd10d10d10d10d113,0x20d1025025025025,0xd10d10d10d10250,0x2502502514f14f14,0xf14f14f14f14f14f,0x14f13214f14f14f1,0x4f14f14f14f06814,0xf14f0d10d10d10d1,0x250250250250680,0x6806806806804006,0x8068068068068068]),l2C 63 7 0 [w66,k233,(l2Pl l2M43 33947665),k235,k236,k237] (fromWords [0xf10f10f1,0xf10f10f105b0f10,0xf10f10f10f105b05,0xb05b05b05b05b040,0x5b04013204e0f10,0xf10f10f10f10f113,0x20f105b05b05b05b,0xf10f10f10f105b0,0x5b05b05b14e14e14,0xe14e14e14e14e14e,0x14e13214e14e14e1,0x4e14e14e14e1b314,0xe14e0f10f10f10f1,0x5b05b05b05b1b31,0xb31b31b31b30401b,0x31b31b31b31b31b3]),l2C 61 5 0 [w73,w72,k432,w70,(l2Pl l2M56 119668913)] (fromWords [0x23100834b00,0x231231000000]),l2C 61 5 0 [w73,w72,(l2Key l2M56 71303188),w70,k434] (fromWords [0x80080080,0xfa04904900800800,0x8000000000000000]),l2C 61 6 0 [w73,w72,k432,w70,k434] (fromWords [8,0x80080080080080,0x4904904904904943,0x4049049049049049,0x490490080080080,0x800800843300800,32776,0x80080000000000,0x4904904904904,0x9049000000000000]),l2C 61 6 1 [w73,w72,k432,w70,k434] 0x435,l2C 63 8 0 [w66,k233,w64,k235,k236,k237] (fromWords [40904450,0x702702702700c027,0x2702702702700c0,0xc00c00c00c00c43,0x600c132432040431,0x43042f42b0400270,0x2702702702702742,0x702700c00c00c00c,0x2702702702700c0,0xc00c00c13113113,0x1131131131131131,0x1314231311311311,0x3113113113118213,0x1131027027027027,0xc00c00c00c1821,0x8218218218241f18,0x2182182182182182]),l2C 63 8 1 [w66,k233,w64,k235,k236,k237] 0x437,l2C 83 4 1 [(l2Pl l2M15 82180),k63,w77,k65] 0xd,l2C 85 4 0 [w84,w83,k84,w81,k85] 0x100100d000,l2C 85 4 0 [w84,w83,k84,k85,w85] 0x800800d000,l2C 85 4 0 [w87,w83,k84,w86,k85] 0x1001017000,l2C 85 4 0 (w87::w83::v0) 0x8008017000,l2C 85 5 0 [w87,w84,w83,k84,k85] (fromWords [0x800000000,0x800100000000100d,0x43d00d43c01700d0,0x1743b01743a00d00,0xd00d01700d00d00d]),l2C 85 4 0 [w84,k84,w81,k85,w85] 0x8008001000,l2C 85 4 0 [w87,w84,w81,w86,k85] 0xd00d017000,l2C 85 4 0 [w87,w84,w81,k85,k152] 0x8008017000,l2C 85 5 0 [w87,w84,k84,w81,k85] (fromWords [0x800000000,0x8001441017001000,0xd00000d0014400,0x1743f00100100101,0x700100100101743a]),l2C 85 4 0 (w87::w84::v1) 0xd00d017000,l2C 85 4 0 [w87,w84,k84,w85,k152] 0x1001017000,l2C 85 5 0 [w87,w84,k84,k85,w85] (fromWords [98792636416,0x1000001008444000,0xd00000d0084430,0x800800801700800,0x800801743f01743b]),l2C 85 4 0 [w87,k84,w86,k85,w88] 0x8008001000,l2C 85 4 0 [w87,w84,w86,k85,k152] 0x800800d000,l2C 85 5 0 [w87,w84,k84,w86,k85] (fromWords [0x800000000,0x800144700d00100d,0x44600100100100d0,0x100100100001700,0x1700144000d43c]),l2C 85 4 0 [w87,w84,k84,w88,k152] 0x100100d000,l2C 85 5 0 (w87::w84::v0) (fromWords [0xd00800000,0x1000001008449008,0x800800d0080080,0x800d44600001700,0x1700844300d43d]),l2C 85 5 0 [w87,w84,k84,k85,k152] (fromWords [4303357952,0x8008001008008008,0xd00000d0084,0x4900144700001700,0x17008444001441]),l2C 85 6 0 (w87::v2) (fromWords [8388932,0xb00800800d44a008,0x100d4480010080,0x1744500800101744,0x200100d01743e00d])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB2 : Array L2Cell := #[l2C 85 6 1 (w87::v2) 0x44c,l2C 87 7 1 (w94::k128::v3) 0x1d,l2C 91 5 0 [k138,w98,k141,k142,w95] (fromWords [5907021824,0xd00d0d000d09,0x9009000d090090]),l2C 91 5 0 [k138,w98,k141,w100,k142] (fromWords [352,0x1600d00d03100d09,0x509509500d095095]),l2C 91 6 0 [k138,w98,w101,k141,k142] (fromWords [0xd00310000d001,0x6016016016016016,0x4500160160160160,0x1601644f0160160d,0xd00d0d003100d,0xd03101601600d0,0x1601601603c03c03,0xc03c03c03c00d03c,0x3c03c03c03c03c0,0x3c03c03c01601601,0x601601601603c016]),l2C 91 6 1 [k138,w98,w101,k141,k142] 0x451,l2C 15 4 0 [w6,w4,w102,w3] 0x0,l2C 15 4 1 [w6,w4,w102,w3] 0x453,l2C 85 4 0 [w83,w81,w86,k85] (fromWords [13,0x1700d01700d0000,0x101700101700,0x100100d00100d001]),l2C 85 4 1 [w83,w81,w86,k85] 0x455,l2C 31 5 1 [k111,w23,w104,k113,k114,w103] 0x0,l2C 95 6 0 [k183,w110,w109,k186,w107,w106,k187] (fromWords [188929,0x3026000095000000]),l2C 95 7 0 (k183::w110::w109::k185::v4) (fromWords [1111,0x16616616645806f0,0x5935016616616,0x606f166166000166,0x3c0000090360090,0x6f00900903c00906,0xf16616616603c150,0x4570a60361500360,0x3606f06f06f15045,0x6166166166150059,0x3511b51b506f1b51,0xb51661b51b503c1b,0x54541b51b51501b5]),l2C 31 5 1 [w25,k111,w104,k113,k114,w113] 0x0,l2C 85 4 0 (w83::v1) (fromWords [0xd01700d01700d,128,0x1700801700800800,0xd00800d008000000]),l2C 85 4 1 (w83::v1) 0x45b,l2C 95 6 0 [k183,w110,w109,k186,k187,w115,w114] (fromWords [189185,0x406a000090000000]),l2C 95 7 0 (k183::w110::w109::k185::v5) (fromWords [365394,0x4570c30001671,0x6716700016716745,0xd1671671670c3167,0x270360270c30270,0x2703c0270c303c00,0x16716716703c0f9,0x361510360360c30,0xc30c315145c15145,0xa167167167151059,0x3531861860c31861,0x8616718618603c18,0x6454186186151186]),l2C 90 4 0 [k494,w118,k157,k158] 0x6006,l2C 90 4 1 [k494,w118,k157,k158] 0x45f,l2C 15 3 1 [w6,w4,w102,w3] 0x0,l2C 82 3 1 [(l2Key l2M6 33280),w122,w121,k21] 0x0,l2C 82 3 1 [(l2Pl l2M6 32776),w122,w121,k21] 0x0,l2C 95 7 0 (w126::w110::w125::v6) (fromWords [0x4614614610000330,0x3303303303303345,0x4033033033033033,0x334540330330004,0x6345446100046245,0x4461033033460033,0x3303307d07d07d0,0x7d45407d07d07d07,0xd07d45407d033033,0x3303307d03307d0,0x1726609c09c09c09,0xc45409c09c09c09c,0x9c45409c0330330,0x3303309c03309c00,0xd08c07d07d2e107d]),l2C 95 6 0 [w126,k183,w109,k186,w128,w127,k187] (fromWords [188417,0x3029000000095000]),l2C 95 7 0 (w126::k183::w109::k185::v7) (fromWords [1114,0x16416416446506f0,0x3634c16416416,0x406f164164000164,0x3c0000090590090,0x6f00900903c00906,0xf16416416403c1b4,0x1b406f1b41b41641,0xb41b403c1b44541b,0x41b417c1b417c45a,0x3105917c0590590,0x6f06f06f17c45616,0x416416417c03634d]),l2C 95 6 0 [w126,k183,w109,k186,k187,w130,w129] (fromWords [162561,0x404e000000090000]),l2C 95 7 0 (w126::k183::w109::k185::v8) (fromWords [222030,0x45a0c30001651,0x6516500016516546,0x71651651650c3165,0x270590270c30270,0x2703c0270c303c00,0x16516516503c123,0x1230c31231231651,0x2312303c12345412,0x312317d1230d0059,0x17d0590590c30c30,0xc317d45c17d45716,0x516516517d03634f]),l2C 91 5 0 [k138,w98,k141,k142,w131] (fromWords [97,0x8500000000d00d00,0x90090000090]),l2C 91 5 0 [k138,w98,k141,w132,k142] (fromWords [0x618400d00d00,0x95095000095]),l2C 91 6 0 [k138,w98,w133,k141,k142] (fromWords [0x600600600646a00,0x6006006006006469,0x600000d00000d0,0xd00000d00600,0xd00d00600d00d03c,0x3c03c03c03c03c0,0x3c03c03c03c03c03,0xc03c03c016016016]),l2C 91 6 1 [k138,w98,w133,k141,k142] 0x46b]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB3 : Array L2Cell := #[l2C 21 3 1 [w12,w11,k25,(l2Pl l2M7 4341781)] 0x0,l2C 87 6 0 [w94,k128,w92,k130,w135,k131] (fromWords [5368709120,0x1400046d00600600,0x600000000600001d,0x1d0000000060,0x600600000600000,0x6006006000006]),l2C 87 6 1 [w94,k128,w92,k130,w135,k131] 0x46e01d,l2C 69 3 1 [w139,w138,k4,(l2Pl l2M1 134366465)] 0x0,l2C 87 6 0 [w94,k128,w92,k130,k131,w140] (fromWords [0x60060000,0x1300001300047000,0x600600000001d,0x1d0000000060,0x600600000000600,0x6000006006000006]),l2C 87 6 1 [w94,k128,w92,k130,k131,w140] 0x47101d,l2C 31 5 0 [w25,k111,w23,w141,k114] (fromWords [8390656,0]),l2C 31 5 1 [w25,k111,w23,w141,k114] 0x473,l2C 91 4 1 [k138,w98,k141,k142,(l2Pl l2M30 416811790)] 0x0,l2C 95 6 0 [w126,k183,w110,w109,k186,k187,w143] 0x33039000475,l2C 95 7 0 [w126,k183,w110,w109,k186,k187,k292] (fromWords [81,0x510004760140900,0x1409000009047401,0x40270c30c3027011,0x900000110320320,0x320c30c303200,0x792920330330c3,0x3303303301d01d0,0x9003345401d03303,0x3032033033033079,0x330790790000790,0xc30c307900003229,0x3032079032032032]),l2C 79 5 0 [w149,k27,w147,w146,k30] (fromWords [1048832,0]),l2C 79 5 1 [w149,k27,w147,w146,k30] 0x478,l2C 95 7 0 [w126,k183,w110,w109,k186,w150,k187] (fromWords [0x4760510510660950,0x6601309501309,0x5000095479013009,0x6f06f0090690000,0x6906900006906f06,0xf07829203303306f,0x3303303301d01d0,0x9503345401d03303,0x3069033033033078,0x330780000780780,0x7806f06f06929,0x3069078069069069]),l2C 85 4 1 [w87,w84,k84,(l2Key l2M20 138414080),k85] 0x8,l2C 95 7 0 (w126::k183::w110::w109::k185::v9) (fromWords [0xc305147,0x647b03c00003c027,0x90000410000,0x3645a00000003946,0x105945700000011c]),l2C 95 8 0 (w126::k183::w110::w109::v6) (fromWords [0xc306f47c0c30510,0x5105105105105147,0xa051051051051051,0x514770510510c30,0x2703c03c03c4720c,0x302706f00903c03c,0x3c46f06f0090510,0x2f05102f05105105,0x105103c46c05102f,0xc30360360364680,0xc306f03603603646,0x606f051051051051,0x510510360510360,0x592920c30330330c,0x306f03303306f051,0x510330510510510,0x3303303303301d01,0xd03303c033464033,0x1d0330330330330,0x3303603303303303,0x3033033033059033,0x330c30590590594,0x5e0c306f05905905,0x945906f051051051,0x510510510590510,0x3603629303603603,0x6059036036036036]),l2C 91 5 1 [k138,w98,k141,k142,w131] 0x469,l2C 85 5 0 (w87::v2) (fromWords [8390656,0x8008008008008008,0x10010010010080,0x800800800100100,0x100100d00d00d00d]),l2C 81 3 1 [w156,w155,k45,(l2Pl l2M11 138430724)] 0x0,l2C 85 5 0 [w87,w84,k84,k85,w157] (fromWords [851968,0xd00d00048000,0x480000000000480]),l2C 85 5 1 [w87,w84,k84,k85,w157] 0x48147f,l2C 93 5 1 [w162,w161,w160,w159,(l2Pl l2M63 418925845)] 0x48201d,l2C 31 5 0 [w163,w25,k111,w23,k114] (fromWords [8390656,0x14014000000]),l2C 31 5 1 [w163,w25,k111,w23,k114] 0x484,l2C 95 7 0 [w126,k183,w110,k186,k187,w114] (fromWords [0x6a05421,0xd000485000000483,0x6a06a06a06a0,0x47e09000047409,0x6a06a06a06a000,0x9000009003b03b0,0x1d03b03b01d06a06,0xa06a06a03b06a03b,0x3b03b03b03b03b0,0x3b03b03b47e03b03,0xb03b03b03b03b079,0x3b07901409106a0,0x6a04606a07907907,0x9079079079079079]),l2C 95 7 0 [w126,k183,w110,w164,k186,k187,w114] (fromWords [0x5421d000026000,0x2606a0000540000,0x5406a09106a06,0xa05405406a06a006,0x1b80061b806a0060,0x5409000605403b01,0xd03b01d06a03b03b,0x3b03b03b03b03b0,0x603b03b07901409,0x109107906a046046]),l2C 91 5 0 [k138,w98,k141,(l2Pl l2M30 14239758),k142] (fromWords [0x600600d0,0xd00000000600600,0x6006006006006006]),l2C 91 5 0 [w167,k138,w98,k141,w166,k142] 0xd000006000,l2C 91 5 0 [w167,k138,w98,k141,k142,w168] 0xd00d301000,l2C 91 6 0 [w167,k138,w98,k141,k142] (fromWords [4,0x8a00000000048900,0x185006006006006,0x18500600600d0060,0x600d00600618500,0x6006185006185006,0x1850060161850060,0x618500646900600,0x6006006006488006]),l2C 91 6 1 [w167,k138,w98,k141,k142] 0x48b]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB4 : Array L2Cell := #[l2C 91 5 1 [k138,w98,k141,w132,k142] 0x46a,l2C 79 5 0 [w169,w149,k27,w147,k30] (fromWords [1048832,0x13013000000]),l2C 79 5 1 [w169,w149,k27,w147,k30] 0x48e,l2C 95 7 0 [w126,k183,w110,k186,w106,k187] (fromWords [72,0xf000483000026026,0x260260260542320,0x9500009500048,0xd095000479095026,0x2602602603a03a0,0x3a03a03a03a01d03,0xa03a01d026026026,0x2603a02603a03a0,0x3a03a03a48d03a03,0xa03a03a03a03a078,0x3a0780780780780,0x7801321c02602604,0x8026078078078078]),l2C 95 7 0 [w126,k183,w110,w164,k186,w106,k187] (fromWords [0x6a00000006a026,0x542320540260,0x5402602602600005,0x400005402621c006,0x1b80061b80260060,0x5409500605403a01,0xd03a01d02603a03a,0x3a03a03a03a03a0,0x603a03a07801321,0xc21c078026048048]),l2C 91 5 0 [k138,w98,w170,k141,w166,k142] 0xd30100000000d,l2C 91 5 0 [k138,w98,w170,k141,k142,w168] 0x600000d,l2C 91 5 0 [k138,w98,k141,k142,(l2Pl l2M30 404310786)] (fromWords [24582,208,0xd00000000600600,0x6006006006006006]),l2C 91 6 0 [k138,w98,w170,k141,k142] (fromWords [393316,0x6a00600600600649,0x4006000000493000,0x4920000060,0x600d00600600d18,0x4006006006006184,0x61840061840060,0x618400600618400,0x6016184006006184]),l2C 91 6 1 [k138,w98,w170,k141,k142] 0x495,l2C 15 3 1 [w6,w4,w173,w172] 0x0,l2C 15 3 1 [w6,w5,(l2Key l2M60 1654786),w4] 0x0,l2C 15 3 1 [w6,w5,w4,w172] 0x0,l2C 95 7 0 (w126::k183::w110::w164::v9) (fromWords [2498400,0x6a09206a02606a06,0xa06a026026000026,0x540544990,0x48305406a06a06,0xa0000001b80001b8,0x6a0000260004980,0x3901d03901d06,0xa039026039039039,0x390394970390391,0x3313305913305906,0xa133026133041041]),l2C 95 8 0 [w126,k183,w110,w164,k186,k187] (fromWords [0x6a02649a06,0xa054496026491490,0x2606a05448c4874,0x8606a06a1b846c06,0xa0261b846c026054,0x46c1b800646c1b80,0x6a01d01d06a02601,0xd01d02601d01d01d,0x1d01d01d01d01d0,0x1d01d01d46c01d01,0xd01d01d01d01d059,0x1d06a05905906a0,0x2605905902602f02,0xf02f1b80590591b8]),l2C 87 5 0 [w92,w177,k130,w176,k131,w175] 0x7a000000000000000,l2C 85 4 0 [w84,w81,w85,k152] (fromWords [0x1017001017001,0x80170080170080,0x800100800100800,0]),l2C 85 4 1 [w84,w81,w85,k152] 0x49d,l2C 87 6 0 [k128,w92,k130,w176,k131,w175] (fromWords [0x542b401401301,0x4013014014000014,5100273968,302597,0x42b5000000000000,7521,0xd61d61d61d61d61d,0x61d61d61d649c1d6]),l2C 87 6 1 [k128,w92,k130,w176,k131,w175] 0x49f,l2C 91 5 0 [w179,w101,k141,k481,k142] (fromWords [23808,0x605d00005d000000,0x3c03c0060060060,0x600600000600,0xd00d000000000006]),l2C 91 5 1 [w179,w101,k141,k481,k142] 0x4a1,l2C 87 5 0 [k712,w92,k130,w176,k131] (fromWords [4563,0x5b05d05d00600601,0x72e70170171b5017]),l2C 87 5 1 [k712,w92,k130,w176,k131] 0x4a3,l2C 79 5 0 (w149::w182::v10) (fromWords [0x3e03e00100,16781313]),l2C 79 5 1 (w149::w182::v10) 0x4a5,l2C 87 5 0 [w184,w92,k130,w176,k131,w183] 0x803e00003e000017,l2C 87 5 1 [w184,w92,k130,w176,k131,w183] 0x4a703a,l2C 79 5 0 [w149,w181,w147,w185,k30] (fromWords [0x3e03e0000000,0,4097]),l2C 79 5 1 [w149,w181,w147,w185,k30] 0x4a9,l2C 87 5 1 [w184,w92,k130,w176,w135,k131] 0x3a,l2C 79 5 0 (w149::w181::v11) (fromWords [62,0x3e0000000000000,0,4097])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB5 : Array L2Cell := #[l2C 79 5 1 (w149::w181::v11) 0x4ac,l2C 95 6 0 [w187,w110,k185,w107,k187,w152] (fromWords [0x1535705919b0a61,0x9b1d50001d51d500,0x1d51d51d519b1d5,0x19b0001d51,0xd51d500001701719,0xb0000001d5000000]),l2C 79 5 0 [w149,w181,w147,w188,k30] (fromWords [16,0xa600003,0xe03e0a6000001001]),l2C 79 5 1 [w149,w181,w147,w188,k30] 0x4af,l2C 87 5 1 [w184,w92,k130,k131,(l2Pl l2M28 138497821)] 0x482,l2C 95 6 0 [w187,w110,k185,k186,w107,k187,w190] (fromWords [0xa600000,0x2e4063000000267]),l2C 85 5 0 (w191::w87::v2) (fromWords [1,0x7008017008000000,851968,0xd00000000000000,0x1008001008000000]),l2C 85 5 1 (w191::w87::v2) 0x4b347f,l2C 87 5 1 ((l2Pl l2M28 4276253)::w184::v3) 0x4b4,l2C 95 7 0 (w187::w110::k185::v4) (fromWords [105226,0x64b54b24b119b063,0x630630634b00631,0x9b0150150154ae19,0xb0150592e8063063,0x630630630630150,0x6306306306306306,0x34ad06306319b267,0x4a219b0a62674ab2,0x670150150150154a,0x2015063063063063,0x630634aa06319b0,0x174a819b01503a01,0xd015015015015015,0x170150150150630,0x634a606306306326,0x70174a44a2454267]),l2C 95 6 0 (w110::w193::w125::k185::v4) (fromWords [33562624,0xd0001b50002e7]),l2C 94 5 0 [w198,w197,k250,k505,k251] (fromWords [69632,0x6110000110000000,0x3c03c0060060060,0x600600000601,0x7017000000000006]),l2C 94 5 1 [w198,w197,k250,k505,k251] 0x4b8,l2C 94 5 0 [w198,w197,k250,k251,k506] (fromWords [0x3c03c00000,0x6006006,0x61101100001,0x1000600600000601,0x7017000000000006]),l2C 94 5 1 [w198,w197,k250,k251,k506] 0x4ba,l2C 79 5 0 [w149,w147,w201,w200,k30] (fromWords [4457536,0x100000000000000,0x1001001000000]),l2C 79 5 1 [w149,w147,w201,w200,k30] 0x4bc,l2C 91 5 1 [k138,w98,w101,k481,k142,k444] 0x0,l2C 79 5 0 [w149,w147,w200,w188,k30] 0x1001044044000000,l2C 79 5 1 [w149,w147,w200,w188,k30] 0x4bf,l2C 95 7 0 (w126::w110::w193::k185::v4) (fromWords [393216,0x6004d18704d1,0x871874c048d04d02,0x4be09c358187187,0x1870201871870001,0x8700000d00000d02,0x4bd1871504bb,0x1500361500360200,0x200201504b918715,0x3a35909c000020,0x35a02009c0200201,0x8718718709c09c09,0xc4b709c454150150]),l2C 94 5 0 [w205,k248,k250,k251,w203] (fromWords [97,0x8500000000009001,0x7017000000090090]),l2C 94 5 0 [w205,k248,k250,w206,k251] (fromWords [0x618400009501,0x7017000000095095]),l2C 94 6 0 [w205,k248,w207,k250,k251] (fromWords [0x60060060064c300,0x60060060060064c2,0x603c03c03c03c0,0x3c03c03c03c05405,0x4054000017000017,0x170000170060,0x601700600600603,0xc03c03c03c03c03c]),l2C 94 6 1 [w205,k248,w207,k250,k251] 0x4c4,l2C 87 5 0 [w184,w92,w176,w208,k131] (fromWords [0x5d05405d054,0x5d00600003e2e50,0x5d00605d01701,0x7006006006000456]),l2C 87 5 0 [w94,w177,w176,w208,k131] (fromWords [0x16110016110,0x1600d00d0060000,0x1100061100442e,0x6006006000006456]),l2C 84 3 1 [w212,w211,k68,(l2Pl l2M16 138546192)] 0x0,l2C 87 6 0 [w94,k128,w92,w176,w208,k131] (fromWords [4,0xc800048001605401,0x6054016006000013,0x2e50000160060161,0xf41f41f41f41f41f,0x40061f44c7006000,0x540060540132,0xe600600600600645,0x61f41f41f40064c6]),l2C 87 6 1 [w94,k128,w92,w176,w208,k131] 0x4c9,l2C 95 7 0 [w126,k183,w110,k185,k186,w107,w213,k187] (fromWords [0x4800015900600,0x3540a61504ab159]),l2C 85 5 0 [w87,w84,k84,w214,k85] (fromWords [8388608,0x8000000017001,0x170010000000000,0,0x100d00100d000000])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB6 : Array L2Cell := #[l2C 85 5 1 [w87,w84,k84,w214,k85] 0x4cc47f,l2C 31 5 1 [w25,k111,w23,k113,w103,w113] 0x0,l2C 79 5 1 [w149,k27,w147,k29,w216,w215] 0x0,l2C 95 7 0 [w126,k183,w110,k185,k186,w107,k187,w130] (fromWords [13,0xa60000d00274cf,0x2e0000094ce4be0,0x480000360000004b,0xb4a2059000000457]),l2C 95 6 0 [w126,k183,w110,k186,w107,k187,w218] 0x1400000003a000000,l2C 95 7 0 [w126,k183,w110,k186,w107,k187,k292] (fromWords [0x480480140000,0x140000004d148301,0x40270fb0fb027011,0x110000110fb0fb0,0x7923200000000003,0x200003201100003a,0x3a0fb03a03a01d0,0x3a01d01103a03a03,0xa00003a03a03a079,0x3a4ad0790790000,0x790fb0fb01121c01,0x1079011011079000]),l2C 95 6 0 [w126,k183,w110,w107,k187,w152,w143] (fromWords [0xd901406606,0x611100000000049e]),l2C 95 6 0 [w126,k183,w110,w107,w106,k187,w152] 0x540000780a60000000c4,l2C 95 7 0 [w126,k183,w110,k185,w107,k187,w152] (fromWords [0x9355027059,0x270fb0270270a60,0x270fb02716816816,0x84d41681684d3168,0x1681680fb1680004,0xce0fb4be00000016,0x8168168000111111,0xfb1111111111111,0x681111114be11111,0x11111331114ae000,0x591330590fb0fb0,0xfb13349e00935616,0x8168168133133000]),l2C 95 6 0 [w126,k183,w110,k186,w107,(l2Key l2M36 282675470),k187] (fromWords [0x2f04805409500,77824]),l2C 95 6 0 [w126,k183,w110,k186,w106,k187,w190] 0x2f000000000095000,l2C 78 3 1 [(l2Pl l2M52 2621442),w222,k357,k359] 0x0,l2C 95 7 0 [w126,k183,w110,k186,w107,w106,k187] (fromWords [77,0x84d10000a64d70a6,0x4804802f0264d40,0x540262e20780264d,0x60000a6095000095,0x264ca03a03a03a0,0x3a03a03a02603a03,0xa03a4c003a03a03a,0x7803a4b00784a00,0x130c40c402602602,0x6078026026078458]),l2C 95 7 0 [w126,k183,w110,k185,k186,w107,k187,w190] (fromWords [624,0xa60fb4804d72e404,0x84d10001504b2233]),l2C 95 8 0 (w126::k183::w110::k185::v4) (fromWords [0xfb0270a64,0xb44da4820fb02704,0x802f04802f048048,0x480484d94900480,0x2f0fb0090090094d,0x50fb009059232048,0x480480480480480,0x904804804804804,0x80484d20480480fb,0x1504d00fb0a64cd1,0x500364cb46f15003,0x60090090090094ca,0x90480480480480,0x480484c50480fb03,0xa03a0fb03a03a03a,0x1d03a03a03a01d0,0x900900900903a00,0x904804803a048048,0x4803a03a03a03a0,0x3a4c103a03a03a03,0xa03a03a03a05903a,0x4b603a0fb0590590,0x594a00fb00900921,0xc009009009059009,0x90090480480480,0x4804804805904815,0x59059059459150]),l2C 91 5 0 [w179,w101,k141,k142,k482] (fromWords [0x3c03c00000,0x6006006,0x605d05d0000,0x5d00600600000600,0xd00d000000000006]),l2C 91 5 1 [w179,w101,k141,k142,k482] 0x4dc,l2C 87 5 0 [k712,w92,k130,k131,w175] (fromWords [0x11d3640000000000,0x5d05d00600601,0x72f5017017186017]),l2C 87 5 1 [k712,w92,k130,k131,w175] 0x4de,l2C 31 5 0 [w25,w225,w27,w23,k114] (fromWords [0x5a05a00800,0x8008008]),l2C 31 5 1 [w25,w225,w27,w23,k114] 0x4e0,l2C 87 5 0 [w184,w92,k130,w226,k131,w175] 0x105a00005a000017,l2C 87 5 1 [w184,w92,k130,w226,k131,w175] 0x4e203b,l2C 31 5 0 [w25,w27,w23,w29,k114] (fromWords [0x5a05a0000000,0,32776]),l2C 31 5 1 [w25,w27,w23,w29,k114] 0x4e4,l2C 87 5 1 [w184,w92,k130,k131,w175,w140] 0x3b,l2C 31 5 0 [w25,w27,w23,w22,k114] (fromWords [128,0xf900005,0xa05a0f9000008008]),l2C 31 5 1 [w25,w27,w23,w22,k114] 0x4e7,l2C 31 5 0 [w25,w27,w23,k114,k275] (fromWords [90,0x5a0000000000000,0,32776]),l2C 31 5 1 [w25,w27,w23,k114,k275] 0x4e9,l2C 95 6 0 [w187,w110,k185,k186,w115,w152] (fromWords [0x5918a0612f10f91,0x8a13413413418a13,0x4134000134134000,0x18a0001341,0x3413400001701718,0xa000000134000000]),l2C 95 6 0 [w187,w110,k185,k186,k187,w115,w190] (fromWords [786495750,0x200000000000026a])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB7 : Array L2Cell := #[l2C 85 5 0 [w87,w84,w227,k84,k85] (fromWords [24119297,0x7008000000000000,0,0xd00000d00000000,0x8001008001000000]),l2C 85 5 1 [w87,w84,w227,k84,k85] 0x4ed47f,l2C 87 5 1 [w184,w92,(l2Pl l2M28 134301441),k130,k131] 0x4ee,l2C 95 7 0 (w187::w110::k185::v5) (fromWords [24837,0x92bc0f94ef18a4ec,0x4b118a0610610610,0x614eb06106206206,0x20620620624ea062,0x620620620624e80,0x6206206206206206,0x20610620620f926a,0x4e626a0610610610,0x614dd06118a26a4d,0xd18a062062062062,0x620624e50620610,0x3b01d06106106106,0x1061017061061061,0x18a0174e318a0620,0x624e106206206226,0xa0174df4dd45426a]),l2C 95 6 0 (w110::w193::w125::k185::v5) (fromWords [0x6006000,0xd0001860002f5]),l2C 31 5 0 [w25,w23,w229,w28,k114] (fromWords [7997344,0x800000000000000,0x8008008000000]),l2C 31 5 1 [w25,w23,w229,w28,k114] 0x4f2,l2C 31 5 0 [w25,w23,w28,w22,k114] 0x800807a07a000000,l2C 31 5 1 [w25,w23,w28,w22,k114] 0x4f4,l2C 91 5 1 [k138,w98,w101,k141,k482,k444] 0x0,l2C 95 7 0 (w126::w110::w193::k185::v5) (fromWords [639730,0x200000200604,0xf611211211200011,0x211204d04d4f5112,0x47e04d1121120601,0x1200000d00000d06,0x4f3112151036,0x1510360600600601,0x514bb1514b911215,0x103b2f30602f4060,0x9c06006009c0001,0x1211211209c09c09,0xc4f109c454151151]),l2C 95 7 0 [w126,k183,w110,k185,k186,w128,k187,w115] (fromWords [15,0x90310000f90274cf,0x460000094ce4f60,0x450000360000004b,0x94dd05900000045a]),l2C 87 5 0 [w184,w92,k130,w175,w230] (fromWords [97539077,0xd05405d000000000,0x5a2b900005d0,0x605d00600001701,0x700600600600045c]),l2C 87 5 0 [w94,w177,k130,w175,w230] (fromWords [23138305,0x6110016000000000,0xd00d0001100,0x611007a2ef00600,0x600600000645c]),l2C 87 6 0 [w94,k128,w92,k130,w175,w230] (fromWords [352,0x540160540160004c,0x80004800142b9000,0x160060160060001,0xf51f51f51f51f51f,0x50061f54fa000054,0x60540142ef0060,0x600600600645,0xc1f51f51f50064f9]),l2C 87 6 1 [w94,k128,w92,k130,w175,w230] 0x4fb,l2C 95 7 0 [w126,k183,w110,k185,k186,k187,w115,w231] (fromWords [0x2ed36304600000,0x60000f91514e62ed]),l2C 85 5 0 [w87,w84,k84,w232,k85] (fromWords [24119297,0x7008000000000001,0x10000000000,8391936,0x800d000000000000]),l2C 85 5 1 [w87,w84,k84,w232,k85] 0x4fe47f,l2C 95 6 0 [w126,k183,w110,k186,(l2Key l2M36 412699398),k187,w115] (fromWords [0x2f04605409000,81920]),l2C 95 6 0 [w126,k183,w110,k186,w115,w114,w152] 0x540790000f90002bb000,l2C 95 6 0 [w126,k183,w110,k186,k187,w114,w190] 0x2f000000000090000,l2C 95 6 0 [w126,k183,w110,k186,k187,w115,w218] 0x1300000003b000000,l2C 30 3 1 [(l2Pl l2M54 2621442),w236,k412,k414] 0x0,l2C 95 7 0 [w126,k183,w110,k186,k187,w115,w114] (fromWords [4,0x604602f05406a2e3,0x7906a5045030f90,0x5020f906a50150,0xf9090000090,0x6a4fc03b03b03b0,0x3b03b03b06a03b03,0xb03b4f503b03b03b,0x7903b4e80142bb2,0xbb06a06a06a07906,0xa06a0794a007945d]),l2C 95 7 0 [w126,k183,w110,k186,w150,k187,w115] (fromWords [0x7821d0000000,0x1301350300048301,0x30660660660000bc,0x90bc0090660bc0,0x4604600006900006,0x906600000000003b,0x1d03b01d06603b0,0x3b03b0bc03b03b03,0xb00003b03b03b078,0x3b4ea0660910660,0x7806606607807800,0x780bc0bc078000]),l2C 95 6 0 [w126,k183,w110,k186,w115,w152,w143] (fromWords [81622362881,0x119f00000000049e]),l2C 95 7 0 [w126,k183,w110,k185,k186,w115,w152] (fromWords [0x90590090bc,0x90272f00f90090,0xbc0090090e20e20e,0x20bc0e20e25070e2,0xe20e25010e20004,0xcf0000000bc4f60e,0x20e20e200019f19f,0x19f19f0bc19f19f0,0xe219f19f4f619f19,0xf19f13319f4eb000,0x591330590272ba0,0xbc0bc0bc13349e0e,0x20e20e2133133000]),l2C 95 7 0 [w126,k183,w110,k185,k186,k187,w115,w190] (fromWords [11138,0xee0f90bc04650348,0x5020001514ec2b8]),l2C 95 8 0 (w126::k183::w110::k185::v5) (fromWords [0x2705921d0,0xf94ee0bc00950948,0x20bc009027027027,0x275080270460460,0x4604604604650604,0x604604604604602f,0x2f0465050464860,0x4602f04604604604,0x60460270460460f9,0x4ff1510364fd4721,0x5103602702702702,0x74fc0270bc1514f8,0xbc0460460460460,0x460464c504603b03,0xb03b01d03b03b03b,0x1d0270270270270,0x3b0270bc03b03b0b,0xc04604603b046046,0x4603b03b03b03b0,0x3b4f703b03b03b03,0xb03b03b03b05903b,0x4f003b0270270910,0x2702702705902702,0x70270bc059059059,0x4a00bc0460460460,0x4604604605904615,0x105905905945e151]),l2C 95 6 0 (w126::w187::w125::k185::v7) (fromWords [22025472,0x170001b40002b6]),l2C 95 6 0 (w126::w187::w125::k185::v8) (fromWords [0x6106100,0x170001230002f9])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB8 : Array L2Cell := #[l2C 95 7 0 (w126::w187::w110::w125::v6) (fromWords [58126,0x30e30000e30e3000,0xe30610000000610,0x1500000001504c0e,0x30004600e304c0e3,0x4c07d50c07d50b0,0xe30e30e307d01730,0x6000017000017000,0x170000170330e30,0x174600e30330e303,0x307d30707d07d017,0x1707d07d09c4dd0,0x9c4a20e309c00d08,0xc08c09c07d033033]),l2C 94 5 0 [w239,k248,k250,k251,w238] (fromWords [4561,0x1d00000009009001,0x7017017017090017]),l2C 94 5 0 [w239,k248,k250,w240,k251] (fromWords [0x11d11d09509501,0x7017017017095017]),l2C 94 5 0 [w239,k248,w197,k250,k251,k459] 0x11d00000003c,l2C 94 6 0 [w239,k248,w197,k250,k251] (fromWords [0x51000011d,0x60060060060065,0xf11d00600611d00,0x600650e00611d03c,0x3c03c03c03c03c0,0x3c03c11d03c03c03,0xc03c00603c11d017,0x170170170170170,0x1701711d00601700,0x611d00603c03c017]),l2C 94 6 1 [w239,k248,w197,k250,k251] 0x511,l2C 94 5 0 [w205,(l2Key l2M45 2524696),k250,k251] (fromWords [94231,0x170170000170170,0x1701701700001716,0xf110110017460017]),l2C 94 5 0 [w205,k248,k250,(l2Key l2M45 12880408),k251] (fromWords [0x170170000000000,0x1700005405401,0x7017017017000017]),l2C 94 5 0 [w205,k248,k250,k251,(l2Key l2M45 402951688)] (fromWords [0x17017000000,0,0x5405401701701,0x7000017017000017]),l2C 26 3 1 [(l2Key l2M64 32776),(l2Key l2M64 12582920),(l2Pl l2M64 12615690)] 0x0,l2C 74 3 1 [(l2Key l2M65 33280),(l2Key l2M65 402653696),(l2Pl l2M65 402686466)] 0x0,l2C 78 3 1 [(l2Key l2M52 295424),w222,k357,k359] 0x0,l2C 30 3 1 [(l2Key l2M54 294920),w236,k412,k414] 0x0,l2C 94 5 0 [w253,w205,k248,k250,k251,k459] (fromWords [0x16f01700000000,0x17000000000000]),l2C 94 6 0 [w253,w205,k248,k250,k251] (fromWords [0x51951851,0xa51951916f46016f,0x51816f46016f0170,0x1701701751701701,0x7017017017516017,0x16f0170170170174,0x6001716f01701701,0x7017515017017017,0x1701751401716f0,0x1701701701746001,0x751316f054054054]),l2C 94 6 1 [w253,w205,k248,k250,k251] 0x51b,l2C 87 5 0 [w184,k663,w92,k130,w226,k131] 0x5d0000011d900001703a,l2C 87 5 0 [w94,w92,w255,k130,w226,k131] 0x3e03e00005d017,l2C 22 3 1 [(l2Pl l2M66 294920),(l2Key l2M66 393232),(l2Pl l2M66 4489240),(l2Pl l2M66 4587544)] 0x0,l2C 84 3 1 [w212,(l2Key l2M16 4196352),w211,k68] 0x0,l2C 87 5 0 [w94,w184,w92,w226,k131,k172] 0x5a05a0000002fe,l2C 87 6 0 [w94,w184,w92,k130,w226,k131] (fromWords [0x5a000000,0x5a00052101721e5,0x2005d00005d00051,0xf01700003e1f903e,0x1703e01701751e0,0x174e20011f91f901,0x703a51d01703a03a]),l2C 87 6 1 [w94,w184,w92,k130,w226,k131] 0x52201d,l2C 87 5 0 [w184,k663,w92,k130,k131,w183] 0x5d00000807200001703b,l2C 87 5 0 [w94,w92,w255,k130,k131,w183] 0x5a05a00005d017,l2C 70 3 1 [w265,w264,w263,w262] 0x0,l2C 84 3 1 [w212,w211,(l2Key l2M16 134219776),k68] 0x0,l2C 87 5 0 [w94,w184,w92,k130,w183,k172] 0x3e03e000370000,l2C 87 6 0 [w94,w184,w92,k130,k131,w183] (fromWords [388194304,0x3e00003e0005285,0x2705d00005d00052,0x605a1a205a01705a,0x170170000175250,0x81a21a201703b01,0x74a752401703b03b]),l2C 87 6 1 [w94,w184,w92,k130,k131,w183] 0x52901d,l2C 94 5 1 [w205,k248,w197,k505,k251,k459] 0x0,l2C 94 5 1 [w205,k248,k250,w206,k251] 0x4c3]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB9 : Array L2Cell := #[l2C 95 7 0 (w126::w187::w110::k185::v7) (fromWords [397312,0x6104c18804c1,0x881884aa52c04c01,0x552b07d360188188,0x1880151881880001,0x8807d00001536101,0x507d015015188188,0x18807d0000170000,0x170150004a618807,0xd07d07d50b45417c,0x4dd17c05917c0590,0x1501501517c4a218,0x817c07d17c02b35f]),l2C 94 5 1 [w205,k248,k250,k251,w203] 0x4c2,l2C 94 5 1 [w205,k248,w197,k250,k506,k459] 0x0,l2C 95 7 0 (w126::w187::w110::k185::v8) (fromWords [512873,0x150000150615,0x2f16c16c16c00016,0xc16c04c04c4e516c,0x52e04c16c16c0611,0x6c0612f806107d06,0x106107d00016c16c,0x16c07d0000170000,0x170610004e116c07,0xd07d07d50c45417d,0x5917d0590610610,0x6117d4dd17d4a216,0xc17d07d17d01b36a]),l2C 94 5 1 [w239,k248,k250,k251,w238] 0x50e,l2C 31 5 0 [w25,w27,w23,k388,k114] (fromWords [0x5a05a00005a05a0,0x5a00000000,0x5a000008291]),l2C 31 5 1 [w25,w27,w23,k388,k114] 0x532,l2C 31 5 0 [k641,w25,w27,w23,k114] (fromWords [0x5a05a05a0000000,0x5a00000000,0x829105a00000005a]),l2C 31 5 1 [k641,w25,w27,w23,k114] 0x534,l2C 95 7 0 [w126,w187,w110,k186,k187,k292] (fromWords [79711236,0xc05a5350ab0004ea,0xab0610610610610,0x5a53325000052e25,0x610610610610ab,0x2500000ab05a0170,0x1700005a01706106,0x10610610ab017000,0xab2500175310004,0x5425007907907907,0x9079079061061061,0x610610610ab0790,0x790794ad0ab25007,0x907925001d01d27c]),l2C 94 5 1 [w239,k248,k250,w240,k251] 0x50f,l2C 79 5 0 [w149,w181,w147,k308,k30] (fromWords [0x3e03e00003e03e0,0x3e00000000,0x3e00000118e]),l2C 79 5 1 [w149,w181,w147,k308,k30] 0x538,l2C 79 5 0 (k394::w149::v10) (fromWords [0x3e03e03e0000000,0x3e00000000,0x118e03e00000003e]),l2C 79 5 1 (k394::w149::v10) 0x53a,l2C 95 7 0 [w126,w187,w110,k186,w150,k187] (fromWords [530595411,0xb0004ea1fa1fa015,0x151fa04c04c04c1,0xfa24f0001fa03e53,0x924f00052c24f015,0x150150151fa0170,0x1fa03e01701700,0x3e017015015015,0x1524f0175370004,0x5424f1fa07807807,0x84ea1fa078078078,0x780780780150150,0x1501501501524f07,0x807824f01d01d27c]),l2C 15 3 1 [w6,(l2Key l2M60 1163266),w4,w3] 0x0,l2C 15 3 1 [(l2Pl l2M60 376833),w6,w272,w4] 0x0,l2C 87 5 1 [w94,w184,w92,w226,k131,k172] 0x521,l2C 87 5 1 [w94,w184,w92,k130,w183,k172] 0x528,l2C 15 3 1 [w6,w272,w4,w274] 0x0,l2C 15 3 1 [w6,w272,w4,w3] 0x0,l2C 95 7 0 (w126::w187::w110::k185::v9) (fromWords [5419,0xf0612fd061015061,0x610610fd0fd0fd0,0x150fd0fd04c04c54,0x20fd4ea04c0fd0fd,0x610fd54207d0000,0x7d06152f01552b0f,0xd0fd0fd541000017,0x170615400155,0x3f53e0fd53d46113,0x3133059059000133,0x4b10590610610611,0x334eb01501501513,0x34ae0fd1330392c0]),l2C 95 8 0 (w126::w187::w110::v6) (fromWords [97,0x1554306104c04c0,0x4c04c04c04c53c04,0xc04c04c04c04c04c,0x53604c04c06107d5,0x3006101507d52d01,0x504c04c04c04c04c,0x4c4c504c0610175,0x2a06101501752301,0x504c04c51c04c04c,0x4c07d01751250d4,0x6407d06105905905,0x94f0061015059059,0x594b601504c04c0,0x4c04c05904c07d05,0x905907d01d01d27c]),l2C 95 7 0 (w126::w110::w193::w125::v6) (fromWords [65039,0xe0fe0000fe0fe000,0xfe0600000000600,0x2000000002004d0f,0xe0004600fe04d0fe,0x4d00000d00000d0,0xd00000d0330f,0xe00d4600fe0330fe,0x3309c30807d4bb0,0x7d4b90fe07d01726,0x626603303309c4f1,0x9c4b70fe0fe0fe0,0x9c00d30900d09c00,0xd09c09c09c07d07d]),l2C 91 5 0 [k138,w275,k141,k142,w95] (fromWords [6289,0x8900000000d00d00,0xd00d09000d090090]),l2C 91 5 0 [k138,w275,k141,w100,k142] (fromWords [0x18918900d00d00,0xd00d09500d095095]),l2C 91 5 0 [k138,w275,w101,k141,k142,k444] 0x18900000003c,l2C 91 6 0 [k138,w275,w101,k141,k142] (fromWords [0x548000189,0xd00d00d00d00d5,0x4718900d00d18900,0xd00d54600d18900d,0xd00d00d00d00d0,0xd00d18900d00d00,0xd18900d03c03c00d,0x3c03c03c03c03c0,0x3c03c03c18903c03,0xc03c03c00d03c189]),l2C 91 6 1 [k138,w275,w101,k141,k142] 0x549,l2C 87 5 0 [w94,k715,k130,w208,k131] (fromWords [6290,0xb700d2b600d00d11,0x11000600600d1b4]),l2C 87 5 1 [w94,k715,k130,w208,k131] 0x54b]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB10 : Array L2Cell := #[l2C 87 5 1 [w94,w177,k130,w208,w135,k131] 0x2b,l2C 87 5 0 [w94,w177,k130,w208,k131,w277] 0x804400004400000d,l2C 87 5 1 [w94,w177,k130,w208,k131,w277] 0x54e02b,l2C 79 5 0 [w149,w147,w200,k30,k48] (fromWords [68,0x440000000000000,0,0x1001000000000000]),l2C 79 5 1 [w149,w147,w200,k30,k48] 0x550,l2C 95 6 0 [w126,w193,k185,w128,k187,w152] (fromWords [0x2035e03619e0311,0x9e1d70001d71d700,0x1d71d71d719e1d7,0xd00d19e0000001,0xd700000019e0001d,0x71d71d7000000000]),l2C 79 5 0 [w149,w147,w200,w185,k30] (fromWords [268436240,0x4404400100100,200704]),l2C 79 5 1 [w149,w147,w200,w185,k30] 0x553,l2C 85 5 0 [w87,w84,k84,k85,w278] (fromWords [0x1700000001701700,0x4c80004c80004c8]),l2C 85 5 1 [w87,w84,k84,k85,w278] 0x55547f,l2C 87 5 1 [w94,w177,k130,k131,(l2Pl l2M28 138809117)] 0x556,l2C 95 6 0 [w126,w193,k185,k186,w128,k187,w280] (fromWords [51380224,0x2e90bb000000269]),l2C 85 5 0 (w281::w87::v2) (fromWords [0xd00800d008000000,0x10080010080000,0,0x17000017000000]),l2C 85 5 1 (w281::w87::v2) 0x55947f,l2C 87 5 1 [(l2Pl l2M28 4587549),w94,w177,k130,k131] 0x55a,l2C 95 7 0 (w126::w193::k185::v7) (fromWords [105987,0x155b55855719e0bb,0xbb0bb0bb5540bb1,0x9e02002002055219,0xe0200363620bb0bb,0xbb0bb0bb0bb0200,0xbb0bb0bb0bb0bb0b,0xb5510bb0bb19e00d,0x54f19e02002b01d0,0x2002002002002000,0xd0200200200bb0bb,0x4bd0bb0bb0bb19e2,0x694b919e03126954,0xd269020020020020,0x4b90200bb0bb0bb0,0xbb0bb0bb4c00bb00,0xd54c2694b9454269]),l2C 85 4 0 (w87::k330::v1) 0xd008017000,l2C 85 5 0 (w87::k330::v0) (fromWords [0xd00d000000000,0xd00800d0,0x800d00800d00001,0x701700055d00d43d]),l2C 85 5 1 (w87::k330::v0) 0x55e,l2C 87 5 1 [w94,k715,k130,k131,w230] 0x55f,l2C 87 5 1 [w94,w177,k130,k131,w230,w140] 0x1b,l2C 87 5 0 [w94,w177,k130,w284,k131,w230] 0x107a00007a00000d,l2C 87 5 1 [w94,w177,k130,w284,k131,w230] 0x56201b,l2C 31 5 0 [w25,w23,w28,w29,k114] (fromWords [0x80000d00,0x7a07a00800800,851968]),l2C 31 5 1 [w25,w23,w28,w29,k114] 0x564,l2C 31 5 0 [w25,w23,w28,k114,k275] (fromWords [122,0x7a0000000000000,0,0x8008000000000000]),l2C 31 5 1 [w25,w23,w28,k114,k275] 0x566,l2C 95 6 0 [w126,w193,k185,k186,w130,w152] (fromWords [0x361a10603680d01,0xa11d81d81d81a11d,0x81d80001d81d8000,0xd00d1a10000001,0xd80000001a10001d,0x81d81d8000000000]),l2C 95 6 0 [w126,w193,k185,k186,k187,w130,w280] (fromWords [795922440,0x300000000000026c]),l2C 85 5 0 [w87,w84,w285,k84,k85] (fromWords [0xd00800,0xd008000000000000,0x80010080,0x100000000000000,0x17000017000000]),l2C 85 5 1 [w87,w84,w285,k84,k85] 0x56a47f,l2C 87 5 1 [w94,w177,(l2Pl l2M28 134612737),k130,k131] 0x56b]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB11 : Array L2Cell := #[l2C 95 7 0 (w126::w193::k185::v8) (fromWords [24579,0x62fa0d056c1a1569,0x5571a10600600600,0x6056806008308308,0x3083083083567083,0x830830830835650,0x8308308308308308,0x306008308306001b,0x1d0600600600600,0x6000d0600600601a,0x100d5631a1083083,0x4f30830830830d02,0x6c56126c06006006,0x604bb0601a126c,0x4bb1a10830830830,0x830830834f508300,0xd56026c4bb45426c]),l2C 75 3 1 [k134,(l2Key l2M29 98816),w288,k137] 0x0,l2C 27 3 1 [k384,(l2Key l2M53 98312),w19,k387] 0x0,l2C 91 5 0 [w98,(l2Key l2M30 1164044),k141,k142] (fromWords [53261,0xd00d00000d00d0,0xd00d00d00000d16,0xf05d05d00d46000d]),l2C 91 5 0 [k138,w98,k141,(l2Key l2M30 12683788),k142] (fromWords [0xd00d00d0000160,0x1600d00d00d00d00,0xd000000000000]),l2C 91 5 0 [k138,w98,k141,k142,(l2Key l2M30 402754312)] (fromWords [0xd00d000000,5907022032,0xd00d00000d00d00,0xd000000000000]),l2C 91 5 0 [k138,w295,w98,k141,k142,k444] (fromWords [0xd00000000000d00,367]),l2C 91 6 0 [k138,w295,w98,k141,k142] (fromWords [0x56f56e57,0x356f00d00d00d00d,0x51700d00d00d00d0,0xd51600d16f00d00,0xd00d00d46000d16f,0xd00d00d00d5720,0xd00d00d00d00d57,0x100d01601601616f,0xd00d00d00d4600,0xd57016f56f16f46,0x16f56e16f46016f]),l2C 91 6 1 [k138,w295,w98,k141,k142] 0x574,l2C 87 5 0 [k662,w94,w177,k130,w284,k131] (fromWords [69632,0xd00123400002b]),l2C 87 5 0 [w94,w92,w255,k130,w284,k131] 0x4404400011000d,l2C 19 3 1 [w9,w8,(l2Pl l2M61 4276236),(l2Pl l2M61 4292620)] 0x0,l2C 81 3 1 [w156,(l2Key l2M11 4196352),w155,k45] 0x0,l2C 87 5 0 [w94,w92,w177,w284,k131,k172] 0x7a07a000000300,l2C 87 6 0 [w94,w92,w177,k130,w284,k131] (fromWords [0x7a000000,0x7a00057a00d08d0,0xd0000441da04400,0xd04400d00d562001,0x1da1da00d02b02b0,0x2b57911000011000,0x57800d57757600d]),l2C 87 6 1 [w94,w92,w177,k130,w284,k131] 0x57b01d,l2C 87 5 0 [k662,w94,w177,k130,k131,w277] (fromWords [69632,0xd0081f800001b]),l2C 87 5 0 [w94,w92,w255,k130,k131,w277] 0x7a07a00011000d,l2C 67 3 1 [(l2Pl l2M68 82176),(l2Key l2M68 98816),(l2Pl l2M68 134300416),(l2Pl l2M68 134316800)] 0x0,l2C 81 3 1 [w156,w155,(l2Key l2M11 134219776),k45] 0x0,l2C 87 5 0 [w94,w92,w177,k130,w277,k172] 0x440440002ff000,l2C 87 6 0 [w94,w92,w177,k130,k131,w277] (fromWords [0xd16e000,0x440000440005810,0x7a08407a00d07a00,0xd00d000008084084,0xd01b00d54e01b0,0x1b58011000011000,0x57f00d57e57d00d]),l2C 87 6 1 [w94,w92,w177,k130,k131,w277] 0x58201d,l2C 91 5 1 [k138,w275,k141,k142,w95] 0x546,l2C 31 5 0 [w25,w23,w28,k686,k114] (fromWords [0x7a07a00007a0000,0x7a00000007a00000,0x827a07a000000000]),l2C 31 5 1 [w25,w23,w28,k686,k114] 0x585,l2C 31 5 0 [k641,w25,w23,w28,k114] (fromWords [0x7a0000000082,0x7a07a00000000007,0xa07a07a00000007a]),l2C 31 5 1 [k641,w25,w23,w28,k114] 0x587,l2C 95 7 0 [w126,w110,w193,k186,k187,k292] (fromWords [80760068,0xd07a5881db000567,0x1db0600600600600,0x7a00d00d00007a00,0xd0600600600601db,0xd0001db0320320,0x3203203203206006,0x600600600601db,0x320320325511db0,0x1d01d26d07a58627,0xe00047e27e060060,0x600601db27e0001,0xdb00d58427e00045,0x427e032032032032]),l2C 91 5 1 [k138,w275,k141,w100,k142] 0x547,l2C 79 5 0 [w149,w147,w200,k377,k30] (fromWords [0x440440000440000,0x4400000004400000,0x113c044000000000]),l2C 79 5 1 [w149,w147,w200,k377,k30] 0x58b]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB12 : Array L2Cell := #[l2C 79 5 0 [k394,w149,w147,w200,k30] (fromWords [0x440000000011,0x3c04400000000004,0x4044044000000044]),l2C 79 5 1 [k394,w149,w147,w200,k30] 0x58d,l2C 95 7 0 [w126,w110,w193,k186,w150,k187] (fromWords [531645528,0xe0005671fb1fb020,0x201fb04d04d04d1,0xfb00d0001fb04400,0xd00d00004400d020,0x200200201fb0690,0x690695671fb06906,0x9069069069069020,0x200200200200200,0x1d01d26d1fb27d00,0x1fb04458c27d000,0x48d27d0200200200,0x2000d58a27d00045,0x427d069069069069]),l2C 15 3 1 [w6,w4,(l2Key l2M60 2523138),w3] 0x0,l2C 15 3 1 [w6,w4,w173,w3] 0x0,l2C 15 3 1 [(l2Pl l2M60 491521),w6,w4,w173] 0x0,l2C 87 5 1 [w94,w92,w177,w284,k131,k172] 0x57a,l2C 87 5 1 [w94,w92,w177,k130,w277,k172] 0x581,l2C 95 7 0 (w126::w110::w193::k185::v9) (fromWords [8247,0x1060373060020060,0x6006018d18d18d0,0x2018d18d04d04d59,0x118d56704d18d18d,0x6018d00000d0000,0xd06059402059359,0x218d11c11c036036,0x11c5570360600,0x6006011c56802002,0x2011c55218d11c,0x3937259109c0000,0x9c0604f60204be18,0xd18d18d497590461]),l2C 95 8 0 (w126::w110::w193::v6) (fromWords [96,0x2059506004d04d0,0x4d04d04d04d58f04,0xd04d04d04d04d04d,0x58904d04d06000d5,0x8306002000d57c02,0x4d04d57504d04d,0x4d0600360360365,0x6d06002003603603,0x655c02004d04d04d,0x4d03604d01d01d2,0x6d06009c4f706002,0x9c4c102004d04d,0x4d04d04d04d46c0,0x4d00d54a09c54546,0x409c036036036036]),l2C 93 5 1 [w162,w161,w160,w159,(l2Pl l2M63 419040533)] 0x55601d,l2C 31 5 0 [w310,w25,k111,w23,k114] (fromWords [5370019840,0,0x8008000000000000]),l2C 31 5 1 [w310,w25,k111,w23,k114] 0x598,l2C 95 7 0 [w126,k183,w110,k186,k187,w129] (fromWords [81794569,0x6000599000000597,0x4e04e04e04e0,0x3201418b04e04e02,0xe04e032032032032,0x1b01b01d01b01b0,0x1d04e04e04e04e01,0xb04e01b01b01b01b,0x1b01b01b01b0320,0x1b01b01b01b01b01,0xb52e01b01b00052e,0x9000047409004e0,0x4e04e04e00009000,0x90032032032032]),l2C 95 7 0 [w126,k183,w110,w311,k186,k187,w129] (fromWords [0x16096000029000,0x2904e0000160000,0x1604e18b04e04,0xe01601604e04e014,0x18b18b03204e02e0,0x2e01b01d01b01d04,0xe01b01b01b01b01b,0x1b03201b01b0060,0x1b0061f70061f704,0xe006016090006016]),l2C 94 5 0 [w205,k248,k250,(l2Pl l2M45 15599642),k251] (fromWords [0x60060060,0x600600600600601,0x7017000000006006]),l2C 94 5 0 [w314,w205,k248,k250,w313,k251] 0x17000006000,l2C 94 5 0 [w314,w205,k248,k250,k251,w315] 0x17017301000,l2C 94 6 0 [w314,w205,k248,k250,k251] (fromWords [393313,0x8500600618500618,0x5006185006054185,0x60061850000005,0x9e00000000059d00,0x185006006006006,0x1850060060170060,0x60060064c200600,0x600600600659c006]),l2C 94 6 1 [w314,w205,k248,k250,k251] 0x59f,l2C 79 5 0 [w316,w149,k27,w147,k30] (fromWords [5101518848,0,0x1001000000000000]),l2C 79 5 1 [w316,w149,k27,w147,k30] 0x5a1,l2C 95 7 0 [w126,k183,w110,k186,w127,k187] (fromWords [90,0x2000597000029029,0x2902902901619c0,0x6906906906906901,0x319d029029045029,0x2b02b02b02b02b0,0x2b01d02b02b01d02,0x902902902902b029,0x2b02b02b02b0690,0x2b02b02b02b02b02,0xb52c02b02b000095,0x9500052c0950,0x47909502902902,0x9029069069069069]),l2C 95 7 0 [w126,k183,w110,w311,k186,w127,k187] (fromWords [0x4e00000004e029,0x1619c0160290,0x1602902902900001,0x600001602919d013,0x19d19d0690290450,0x4502b01d02b01d02,0x902b02b02b02b02b,0x2b06902b02b0060,0x2b0061f70061f702,0x9006016095006016]),l2C 94 5 0 [w205,k248,w317,k250,w313,k251] 0x17301000000017,l2C 94 5 0 [w205,k248,w317,k250,k251,w315] 0x6000017,l2C 94 5 0 [w205,k248,k250,k251,(l2Pl l2M45 405671426)] (fromWords [24582,96,0x600600600600601,0x7017000000006006]),l2C 94 6 0 [w205,k248,w317,k250,k251] (fromWords [393316,0xc30060060060065a,0x7006006184006184,0x60061840060061,0x8400605418400600,0x61840000005a6000,0x5a50000060,0x601700600600618,0x4006006006006184]),l2C 94 6 1 [w205,k248,w317,k250,k251] 0x5a8,l2C 15 3 1 [w6,w5,w4,(l2Key l2M60 3014658)] 0x0,l2C 15 3 1 [w6,w5,w4,w274] 0x0,l2C 95 7 0 (w126::k183::w110::w311::v9) (fromWords [2695008,0x4e09204e02904e04,0xe04e029029000029,5907045040,0x59701604e04e04,0xe00011c03611c036,0x4e11c02911c0410,0x4103901d03901d04,0xe039029039039039,0x3911c0390395410,0x390001f70001f704,0xe0000290005aa000])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB13 : Array L2Cell := #[l2C 95 8 0 [w126,k183,w110,w311,k186,k187] (fromWords [0x4e0295ac04,0xe0165a90295a45a3,0x2904e0165a059b5,0x9a04e04e03603604,0xe02903603602902f,0x2f02f04e01d01d0,0x4e02901d01d02901,0xd01d01d01d01d01d,0x1d01d01d01d0360,0x1d01d01d01d01d01,0xd4c501d01d04e1f7,0x4c504e0291f74c50,0x290164c51f700646,0xc1f7036036036036]),l2C 95 7 0 [w126,k183,w110,k185,k186,w128,w213,k187] (fromWords [0x4500029400600,0x35c29454d03117c]),l2C 85 5 0 [w87,w84,k84,w320,k85] (fromWords [8388608,0x800000000d001,0xd0010000000010,0xd00100d00000000,0]),l2C 85 5 1 [w87,w84,k84,w320,k85] 0x5af47f,l2C 87 5 0 [w94,w184,k130,w208,k131,w230] 0x5a000000000000000,l2C 85 4 0 [w87,w86,w88,k152] (fromWords [0x100d00100d001,0x800d00800d0080,0x800100800100800,0]),l2C 85 4 1 [w87,w86,w88,k152] 0x5b2,l2C 87 6 0 [w94,k128,k130,w208,k131,w230] (fromWords [0x162eb01401301,0x4013014014000014,5100273968,373505,0x62ec1b61b61b61b6,0x1b61b61b61b60000,0,0x1b61b61b65b1]),l2C 87 6 1 [w94,k128,k130,w208,k131,w230] 0x5b4,l2C 95 6 0 [w126,k183,w110,k186,w128,k187,w321] 0x1400000002b000000,l2C 95 7 0 [w126,k183,w110,k186,w128,k187,k292] (fromWords [0x450450140000,0x140000005b659701,0x40270fc0fc027011,0x110000110fc0fc0,0x3219c03203200003,0x20fc0fc01119d011,0x3201101102b02b0,0xfc02b02b01d02b01,0xd01102b02b02b032,0x2b55102b02b0000,0x2b00000000007900,0x79011000032000]),l2C 95 6 0 [w126,k183,w110,w128,k187,w152,w143] (fromWords [0xd901406606,0x60000005b316a000]),l2C 95 6 0 [w126,k183,w110,w128,w127,k187,w152] 0x1600006903100007b000,l2C 95 7 0 [w126,k183,w110,k185,w128,k187,w152] (fromWords [0x935d027036,0x270fc0270270310,0x270fc02716916916,0x95b91691695b8169,0x1691690fc1690000,0x3611c0360fc0fc0f,0xc11c5b30092ea169,0x16916911c16a16a0,0xfc16a16a16a16a16,0x916a16a11c16a552,0x16a16a52b16a0004,0xce0fc4f600000016,0x916916900011c000]),l2C 95 6 0 [w126,k183,w110,k186,w128,(l2Key l2M36 284036122),k187] (fromWords [0x2f04501601300,0x95000000000]),l2C 95 6 0 [w126,k183,w110,k186,w127,k187,w280] 0x2f000000000000095,l2C 75 3 1 [(l2Pl l2M29 1572866),k134,w288,k137] 0x0,l2C 95 7 0 [w126,k183,w110,k186,w128,w127,k187] (fromWords [91,0xd5b60000315bc031,0x4504502f0295b90,0x160292e006902906,0x95b501307b07b029,0x290290690290290,0x2b02b02b02b02b02,0xb02902b02b02b069,0x2b55402b02b4aa0,0x2b5bb00003109500,0x950294ca069465]),l2C 95 7 0 [w126,k183,w110,k185,k186,w128,k187,w280] (fromWords [624,0x310fc4c85bc2e904,0x55b626855800017c]),l2C 95 8 0 (w126::k183::w110::k185::v7) (fromWords [0xfc0270315,0x5a5bf5560fc02704,0x502f04502f045045,0x450455be5a30450,0x2f0fc0090090095b,0xa0fc00903619c045,0x450450450450450,0x904504504504504,0x50455b70450450fc,0x360360365b50fc0,0x900919d00900900,0x9036009009009045,0x450450450450450,0x360450fc02b02b0f,0xc02b02b02b01d02b,0x2b02b01d0090090,0x900902b00904504,0x502b04504504502b,0x2b02b02b02b0360,0x2b55c02b02b02b02,0xb02b02b52d02b02b,0xfc17c4f80fc0315,0xb017c0595ae46f17,0xc059009009009009,0x4ca0090450450450,0x4504504546c04503,0x6036036036466036]),l2C 95 7 0 [w126,k183,w110,k185,k186,k187,w130,w231] (fromWords [0x2f636502e00000,0x60002f65610d017d]),l2C 85 5 0 [w87,w84,k84,w324,k85] (fromWords [0xd00800,0xd008000000000001,0x100800d0080,0xd00000000000000,0]),l2C 85 5 1 [w87,w84,k84,w324,k85] 0x5c247f,l2C 95 6 0 [w126,k183,w110,k186,k554,k187,w130] (fromWords [0x2f02e01601400,0x90000000000]),l2C 95 6 0 [w126,k183,w110,k186,w130,w129,w152] 0x160320000d00d1000000,l2C 95 6 0 [w126,k183,w110,k186,k187,w129,w280] 0x2f000000000000090,l2C 95 6 0 [w126,k183,w110,k186,k187,w130,w321] 0x1300000001b000000,l2C 27 3 1 [(l2Pl l2M53 1572866),k384,w19,k387] 0x0,l2C 95 7 0 [w126,k183,w110,k186,k187,w130,w129] (fromWords [2,0xe02e02f01604e27b,0x3204e5c85c70d00,0x5c60d004e5c501,0x40d10d104e04e04e,0x3204e04e0325b50,0x1b01b01b01b01b01,0xb04e01b01b01b032,0x1b56501b01b4e50,0x1b5c40000d009000,0x9004e4fc032467]),l2C 95 7 0 [w126,k183,w110,k186,w150,k187,w130] (fromWords [0x690960000000,0x130135c700059701,0x306606606600007c,0x907c00906607c0,0x2e02e06618b06606,0x9066066069069000,0x6907c07c01b01d0,0x1b01d06601b01b01,0xb07c01b01b01b069,0x1b56701b01b0000,0x1b00007800007806,0x6000000000069000]),l2C 95 6 0 [w126,k183,w110,k186,w130,w152,w143] (fromWords [81622362881,0x10000005b31a0000]),l2C 95 7 0 [w126,k183,w110,k185,k186,w130,w152] (fromWords [0x903600907c,0x90273660d00090,0x7c00900916b16b16,0xb07c16b16b5cb16b,0x16b16b5c516b0000,0x3611c03602736707,0xc07c07c11c5b316b,0x16b16b11c1a01a01,0xa01a007c1a01a016,0xb1a01a011c1a0568,0x1a01a052f1a00004,0xcf00000007c4be16,0xb16b16b00011c000])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB14 : Array L2Cell := #[l2C 95 7 0 [w126,k183,w110,k185,k186,k187,w130,w280] (fromWords [11218,0xf70d007c02e5c74c,0x85c62bd56900017d]),l2C 95 8 0 (w126::k183::w110::k185::v8) (fromWords [0x270360960,0xd056b07c0095cd55,0x607c009027027027,0x275cc02702e02e0,0x2e02e02e02e5ca02,0xe02e02e02e02e02f,0x2f02e5c902e59a0,0x2e02f02e02e02e02,0xe02e02702e02e027,0x2718b0270270270,0x3602702702707c03,0x60360365b507c02e,0x2e02e02e02e02e0,0x3602e01b01b01b01,0xd01b01b01b01d027,0x2702702701b0270,0x7c01b01b07c02e02,0xe01b02e02e02e01b,0x1b01b01b01b0360,0x1b56d01b01b01b01,0xb01b01b53001b01b,0xd05c317d0595c14,0x7217d05902702702,0x70274fc02707c17d,0x4d007c02e02e02e0,0x2e02e02e46c02e03,0x6036036036468036]),l2C 95 7 0 [w126,k183,w110,k186,k187,k292,w114] (fromWords [31009,0xd05421d21d046046,0x110000110140,85899358720,0x32014090000014,0x3b01d03b01d03b0,0x3b03b03b06a03b03,0xb03b00003b03b03b,0x7903b0140910140,0x7901407907907906,0xa06a079000079000]),l2C 93 5 0 [w162,w161,w328,w160,w327,w159] 0x800d000072304000017,l2C 93 5 0 [w162,w161,w160,w329,w327,w159] 0x80010001b9295000017,l2C 93 5 0 [w162,w161,w160,w330,w327,w159] (fromWords [0x800000000,0x83052eb000000017]),l2C 85 5 0 [w87,w84,k84,w331,k85] (fromWords [8390656,0x8008008000000001,0x10080080080,0x800000000800800,0xd00000d000000]),l2C 85 5 1 [w87,w84,k84,w331,k85] 0x5d347f,l2C 85 5 0 [w87,w84,k84,w332,k85] (fromWords [8390656,0x8008008008008008,0x800000000d0000,0xd00000000800800,0x1000001000000]),l2C 85 5 1 [w87,w84,k84,w332,k85] 0x5d547f,l2C 93 6 0 [w162,w161,w160,w327,w159] (fromWords [0x1a201d0081f81a2,0x1d1a21a20080080,0x800800800800818,0xc0085d60081b9008,0x80080080080080,0x816e0085d400807,0x20000005d20001a2,0x80080080080080,0x800803b0000175d,0x10170000175d0017]),l2C 93 6 1 [w162,w161,w160,w327,w159] 0x5d701d,l2C 95 7 0 [w126,k183,w110,k186,k187,k292,w129] (fromWords [12809,0x601609609602e02e,0x110000110140,85920418561,0x4032014032032032,0x4e04e03200001b0,0x1d01b01d01b01b01,0xb01b04e01b01b01b,0x3201b01b01b0000,0x1b00007900007901,0x4090000014032000]),l2C 93 5 0 [w162,w161,w328,w160,w333,w159] 0x80170001f837600000d,l2C 93 5 0 [w162,w161,w160,w329,w333,w159] (fromWords [0x800000000,0x829500000d2b4000]),l2C 85 5 0 [w87,w84,k84,w334,k85] (fromWords [8390656,0x8008008000000001,0x10080080000,0xd00000d00800800,0x8008000000000000]),l2C 85 5 1 [w87,w84,k84,w334,k85] 0x5dc47f,l2C 93 5 0 [w162,w161,w160,w330,w333,w159] 0x80010001b930500000d,l2C 85 5 0 [w87,w84,k84,w335,k85] (fromWords [8390656,0x8008008008008008,0x80080000010000,0x100000000800000,0x17000017000000]),l2C 85 5 1 [w87,w84,k84,w335,k85] 0x5df47f,l2C 93 6 0 [w162,w161,w160,w333,w159] (fromWords [0x8401d008072084,0x1d0840840080080,0x800800800800818,0xc0085e00081b9084,0x80080080080080,0x800801b00000d5d,0xe00d008008008008,0x80080082360085,0xdd0081f80000005d,0xb00000d0005da00d]),l2C 93 6 1 [w162,w161,w160,w333,w159] 0x5e101d,l2C 89 3 1 [(l2Pl l2M69 1065220),(l2Pl l2M69 12584964),(l2Key l2M69 402655488),(l2Pl l2M69 416811268)] 0xd,l2C 93 5 0 [w162,w161,w328,w160,w159,w340] 0xd017000,l2C 92 3 1 [(l2Pl l2M70 2229264),(l2Pl l2M70 12584976),(l2Key l2M70 402656256),(l2Pl l2M70 417860624)] 0x17,l2C 93 5 0 [w162,w161,w160,w329,w159,w340] 0x8017000008000017001,l2C 93 5 0 [w162,w161,w160,w159,w345,w340] 0x1017000001000017008,l2C 85 5 0 [w87,w84,k84,w346,k85] (fromWords [1050624,0x1008008001008001,851968,0xd00000000000000,0]),l2C 85 5 1 [w87,w84,k84,w346,k85] 0x5e847f,l2C 93 5 0 [w162,w161,w160,w330,w159,w340] 0x800d00000800000d001,l2C 93 5 0 [w162,w161,w160,w159,w347,w340] 0x100d00000100000d008,l2C 85 5 0 [w87,w84,k84,w348,k85] (fromWords [1050624,0x1008008001008001,0,5888,0x17000000000000])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB15 : Array L2Cell := #[l2C 85 5 1 [w87,w84,k84,w348,k85] 0x5ec47f,l2C 93 6 0 [w162,w161,w160,w159,w340] (fromWords [268507328,0x800816d00800103,0x90080005ed5e300d,0x5565e300d0080,0x5eb0080010005e,0xa0010005e95e5017,0x4825e50170080,0x5e70080010005e,0x60015e35e55e45e3]),l2C 93 6 1 [w162,w161,w160,w159,w340] 0x5ee01d,l2C 94 4 1 [w205,k248,k250,k251,(l2Pl l2M45 417861146)] 0x0,l2C 23 4 0 [w16,w14,k756,k60] (fromWords [0x800800000000,0]),l2C 23 4 1 [w16,w14,k756,k60] 0x5f1,l2C 95 7 0 [w126,k183,w110,k186,k187,k292,w143] (fromWords [1122144,0x131f61f604104101,0x4092014011014011,0x110110660660000,0x3200003201447500,0x14011000000039,0x5f201d03903901d0,0x1d03903903903906,0x6039011039039039,0x390390390000,0x3900007900007901,0x45f0000014011000]),l2C 93 5 0 [w162,w161,w328,w351,w160,w159] (fromWords [1050624,0x8304376000]),l2C 85 5 0 [w87,w84,w352,k84,k85] (fromWords [8390656,0x8008008008000001,0x10080000000,0xd00000d00800800,0x8008000000]),l2C 85 5 1 [w87,w84,w352,k84,k85] 0x5f547f,l2C 93 5 0 [w162,w161,w351,w160,w329,w159] 0x80170001f80012b4000,l2C 85 5 0 [w87,w84,w353,k84,k85] (fromWords [8390656,0x8008008008000001,0x10080080000,0x800800800000,0x17000017000000]),l2C 85 5 1 [w87,w84,w353,k84,k85] 0x5f847f,l2C 93 5 0 [w162,w161,w351,w160,w330,w159] 0x800d0000720012eb000,l2C 93 6 0 [w162,w161,w351,w160,w159] (fromWords [0x16d01d0081b916d,0x1d16d16d16d0080,0x800800800800800,0x8039008008008008,0x10005fa0010080,0x800816e0085f900,0x8072008008008008,0x10005f70010080,0x80082360085f600,0x81f80000005f4000]),l2C 93 6 1 [w162,w161,w351,w160,w159] 0x5fb01d,l2C 95 8 0 [w126,k183,w110,k186,k187,k292] (fromWords [3080944,0x2f0145fc0115f35e,0xf011027027027027,0x145e20325d959a0,0x3202702702702701,0x10325b701101d01d,0x1d01d01d01d0270,0x2702702701d02701,0x101d01d01101d01d,0x1d01d01d58901d0,0x1d01d01d01d01d01,0xd53601d01d0145d8,0x795cf4860790270,0x270270270110794d,0x2011032079477032]),l2C 95 7 0 [w126,k183,w110,k186,w150,w106,k187] (fromWords [26112,0x66000013000,0x130782320542322,0x3204804800006900,0x69013095000013,0x3a01d03a01d03a0,0x3a03a03a02603a03,0xa03a00003a03a03a,0x7803a0780000132,0x1c01307801307807,0x8078026026078000]),l2C 93 5 0 [w162,w161,w328,w160,w354,w159] 0x100d0001d9302000017,l2C 93 5 0 [w162,w161,w160,w354,w159,w345] 0x80010001b9303000017,l2C 93 5 0 [w162,w161,w160,(l2Pl l2M63 283773969),w159] (fromWords [32768,0x808d23402b1,0xf900100100026600,0x235001001000000]),l2C 93 5 0 [w162,w161,w160,w354,w159,w347] (fromWords [1048576,0x13750002ec000017]),l2C 93 5 0 [w162,w161,w160,w159,(l2Key l2M63 417860880)] (fromWords [4097,0x16d2340391f90000,0xd00000d00023600,0x1f8000000001001]),l2C 93 6 0 [w162,w161,w160,w354,w159] (fromWords [0x116d001001001,0x6030011b90010010,0x10011f901d00123,0x41f901d1f91f9000,0x6020000010010,0x108d0016010011d,0x9001001001001000,0x176000170010010,0x3a1f900100100100,0x10010000175ff017]),l2C 93 6 1 [w162,w161,w160,w354,w159] 0x60401d,l2C 95 7 0 [w126,k183,w110,k186,w150,w127,k187] (fromWords [26112,0x66000013000,0x1306919c01619c1,0x9c04504506900001,0x319d013069013069,0x6906902902902b0,0x1d02b01d02b02b02,0xb02b02902b02b02b,0x6902b02b02b0000,0x2b00007800007801,0x3095000013069000]),l2C 93 5 0 [w162,w161,w328,w160,w357,w159] 0x101700023437400000d,l2C 93 5 0 [w162,w161,w160,(l2Pl l2M63 282609925),w159] (fromWords [32768,0x821e1d903a1,0xda00008c00023500,0x1001001001000000]),l2C 93 5 0 [w162,w161,w160,w357,w159,w345] (fromWords [1048576,0x130300000d0002b5]),l2C 93 5 0 [w162,w161,w160,w357,w159,w347] 0x80010001b937500000d,l2C 93 5 0 [w162,w161,w160,w159,(l2Key l2M63 416812292)] (fromWords [4097,0x16d1d90391da0001,0x6e00007200000000,0x1001000017000017]),l2C 93 6 0 [w162,w161,w160,w357,w159] (fromWords [0x116d001001001,0x60b0011b90010010,0x10011da01d0011d,0x91da01d1da1da000,0xd60a00d0010010,0x2b1da00100100100,0x1001000000609000,0x100100121e0016,0x800123400100100,0x100100d00060700d])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB16 : Array L2Cell := #[l2C 93 6 1 [w162,w161,w160,w357,w159] 0x60c01d,l2C 71 4 0 [w363,w362,k688,k56] (fromWords [0x100100000000,0]),l2C 71 4 1 [w363,w362,k688,k56] 0x60e,l2C 95 7 0 [w126,k183,w110,k186,w150,k187,w143] (fromWords [1253216,0x6609206606601301,0x3066066014092092,0x110660410410000,0x6900006906600001,0x3475000013000039,0x60f01d03903901d0,0x1d06603903903903,0x9039011039039039,0x390390390000,0x3900007800007806,0x60000135f0000013]),l2C 93 5 0 [w162,(l2Pl l2M63 16269589),w161,w160,w159] (fromWords [4097,0x21e1b903a18c0000,0xd00000d1a200000,0x1f8000000001001]),l2C 93 5 0 [w365,w162,w161,w328,w160,w159] (fromWords [8388864,81637933940]),l2C 93 5 0 [w365,w162,w161,w160,w159,w345] 0x82b5000017001000234,l2C 93 5 0 [w162,w161,(l2Pl l2M63 16385045),w160,w159] (fromWords [4097,0x8d1b902b18c0840,0x7200000000,0x1001000017000017]),l2C 93 5 0 [w365,w162,w161,w160,w159,w347] 0x82ec00000d0010001d9,l2C 93 6 0 [w365,w162,w161,w160,w159] (fromWords [0x800118c001001,0x818c01d0081b91,0x8c01d18c18c00800,0x615008001001001,0x100100100108d0,0x16140011d900800,0x613008001001001,0x10000006120000,0x100100121e00161,0x1001234001039001]),l2C 93 6 1 [w365,w162,w161,w160,w159] 0x61601d,l2C 95 8 0 [w126,k183,w110,k186,w150,k187] (fromWords [6684982,0x176105ef06606600,0x900906602f02f02f,0x660695ca0660136,0xd0696065a306900,0x900900900906601d,0x1d06601d01d01d0,0x1d01d01d00900900,0x900901d00901d01d,0x1d01d01d58f01d0,0x1d01d01d01d01d01,0xd53c01d01d066078,0x5060660136050785,0xfe49007800900900,0x900906907847a069]),l2C 21 3 1 [w12,w367,k25] 0x0,l2C 95 6 0 [w126,k183,w110,k186,k187,w190,w143] 0x2f000000000000000000,l2C 95 7 0 [w126,k183,w110,k185,k186,k187,w152,w190] (fromWords [50013410,0xfb0fb04149900061,0xa61911c000000133]),l2C 95 6 0 [w126,k183,w110,k186,(l2Key l2M36 418909722),k187,w152] (fromWords [0x2f0410d900026,0xb36c000000000000]),l2C 95 7 0 [w126,k183,w110,k185,k186,(l2Key l2M36 415239704),k187,w152] (fromWords [0x92ba36d2,0xb802735600000004,0x161c133000000000]),l2C 21 3 1 [w11,(l2Key l2M7 4325392),k25] 0x0,l2C 95 6 0 [w126,k183,w110,k186,k187,w280,w143] 0x2f000000000000000000,l2C 95 7 0 [w126,k183,w110,k185,k186,k187,w152,w280] (fromWords [50076530,0xfc0fc0415ab00061,0xf00011c00061e133]),l2C 95 6 0 [w126,k183,w110,k186,(l2Key l2M36 418908942),k187,w152] (fromWords [0x2f0410d900026,0xb00000000000036c]),l2C 95 7 0 [w126,k183,w110,k185,k186,(l2Key l2M36 415238924),k187,w152] (fromWords [0x936736b2,0xbd0272ea00000004,0x162111c000000000]),l2C 79 5 0 [w149,k27,w147,w373,k30] (fromWords [81624301568,4096,0x10010000000000,0,0]),l2C 79 5 1 [w149,k27,w147,w373,k30] 0x623,l2C 95 6 0 [w126,w110,k186,(l2Key l2M36 418909460),k187,w152,w143] 0x392be36c36e36f,l2C 79 5 0 [w149,k27,w147,w375,k30] (fromWords [81624301568,0,0x10000010010000,0,0]),l2C 79 5 1 [w149,k27,w147,w375,k30] 0x626,l2C 95 7 0 [w126,k183,w110,k186,k187,w152,w143] (fromWords [0x4104102f0130660d,0x901106601426b26b,0x660660660110660,0x660666275ab00047,0x561f4750665cb011,0x5b86250390390390,0x3903903903903906,0x6039011039039039,0x5910390390395420,0x396244990005f061,0xa5f00665070114d3]),l2C 95 8 0 (w126::k183::w110::k185::v9) (fromWords [0x270091f60270270,0x9202702702700902,0x7027027027041041,0x410410410410090,0x4104104104104102,0xf02f0416280415ef,0x4102f0410410410,0x4104102704104162,0x25ed11c036620556,0x11c0360270270270,0x275cc02700900900,0x90095ba009041041,0x410410410415ac0,0x4103903903901d03,0x903903901d027027,0x270270390270090,0x900900903900904,0x1041039041041041,0x390390390390395,0x9503903903903903,0x9039039543039039,0x61d5e913305961b4,0x8213305902702702,0x7027508027009009,0x90094d50090410,0x4104104104104149,0xa04111c13347c11c]),l2C 95 9 0 (w126::k183::w110::v6) (fromWords [2,0x700962902702f02f,0x2f02f02f02f6180,0x2f02f02f02f02f02,0xf5fd02f02f027036,0x5ce0270090365c00,0x902f02f02f02f02,0xf02f5ad02f02701d,0x1d02700901d01d0,0x902f02f01d02f02,0xf02f01d01d01d01d,0x1d59601d01d01d0,0x1d01d01d01d54401,0xd01d02705950a027,0x90594db00902f0,0x2f02f02f02f02f49,0xb02f03605947d036]),l2C 95 9 1 (w126::k183::w110::v6) 0x62a,l2C 103 6 0 (w380::k15::v12) (fromWords [0x13013013013,0x120120120120130,0x1301301301301301,0x201301a01a01a01a,0x130130130130120,0x1201201201201201,0xa012018018018018,0x130130130130120,0x1201201201a01a01,0xa01a01a01a01801a])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB17 : Array L2Cell := #[l2C 103 6 1 (w380::k15::v12) 0x62c,l2C 101 5 0 [w385,w384,k80,w382,k81] (fromWords [16793601,0x40010010000010,0x100000000000,0x4000004004000000]),l2C 101 5 1 [w385,w384,k80,w382,k81] 0x62e,l2C 71 4 1 [k54,w387,w362,(l2Pl l2M13 476417),k56] 0x1,l2C 47 5 0 [k39,w57,w390,k41,w389] (fromWords [8194,0x20000000000,0x2102100000000,0x2002002002]),l2C 47 5 1 [k39,w57,w390,k41,w389] 0x631,l2C 111 7 0 (k257::w396::w395::w394::v13) (fromWords [0x200200200401c,0x1f00201c01501f0,0x1500701f00701,0xf00401f00700b002,0xb00b63000b6320,0xb00b00400b01e00,0xb002002000000004,0x400e00b01900b0,0xe00b00e00e06700,0xe00b09e00209e630,0x9e00401f09e01f0,0x1900b09e01900b00,0xb00b09e00b01e17e]),l2C 111 7 0 (w399::k257::w394::w398::v13) (fromWords [8194,0x20040220020220,0x2200401e17201,0x909e09e019019038,0x1f00203802001f0,0x2004f01f04f01,0xf00401f04f09e002,0x9e00009e00400e0,0xe01f09e01f01909,0xe09e01903709e037,0x9e09e0370020370,0x3703700403702,0x201e03701e00e00e]),l2C 43 4 0 [w403,w402,k101,w400] (fromWords [0x200200000000,0]),l2C 43 4 1 [w403,w402,k101,w400] 0x635,l2C 110 5 0 (w408::w407::v14) (fromWords [537002016,0x300200200000000,0x30030020020a7153]),l2C 110 5 1 (w408::w407::v14) 0x637,l2C 103 5 1 [w380,w378,w410,k17,(l2Pl l2M5 50845537),k18] 0x3,l2C 111 7 0 (w399::w395::v50) (fromWords [0x5c00200205c03,0xf00300303f05c002,0x3f0020020020030,0x5c05c00200205c00,0x63900003f003,0x303f00b00b00b0,0xb00200b00b00b00,0xb00b00b00b00b00b,0xb00b00b00b00b6,0x3800b03703703703,0x7002037037037037,0x376360370370370,0x3703703703703702,0x217100b00b00b00b]),l2C 111 7 0 (w399::k257::w395::v50) (fromWords [0x200200200400c002,0x200c0090000000,0x900500400400500,0xb00200b00b00000b,0xb00b00400b0670,0xb05c09e00209e00,0x9e00009e03f09e,0x409e01f17e00b0,0xb00b00b00b09e00,0xb03709e03709e00b,0xb09e0370020370,0x3703700403702,0x217100b03700b00b]),l2C 102 4 1 [w416,k70,w414,w413,k72] 0x3,l2C 42 2 1 [w419,w418,k7] 0x0,l2C 111 7 0 (w399::k257::w395::w394::k259::v15) (fromWords [0x63d14a00101f,0x1f0090001a70,0xe00063c01900,0x63001e000000]),l2C 103 5 0 [k15,w423,w422,w421,k18] (fromWords [1312,0x5205200301201200,12291]),l2C 103 5 1 [k15,w423,w422,w421,k18] 0x63f,l2C 111 6 0 (w399::k257::w394::k259::v16) (fromWords [122624,0x1024020000024000]),l2C 111 7 0 (w399::k257::w394::v17) (fromWords [7465869314,0x1bd1df0030031df1,0xbd0021df00200200,0x20031bd1bd01f01f,0x1f0021bd06f0090,0x240240240091df01,0xf01f01f01f1df1bd,0x21f0021bd00021f6,0x4121f1df21f0041d,0xf01f21f01f01f01f,0x21f02402421f0240,0x2402463221f1bd02,0x40240240021bd024,0x6400240240240241,0xdf02402402402400,0x30241df00e00e00e]),l2C 42 3 1 [w419,w427,(l2Key l2M2 16777344),k7] 0x0,l2C 111 7 0 (w399::k257::w394::v51) (fromWords [0x20020030031bd0,0x6f0021bd00e06f1d,0xf06f00306f002002,0x200300f01f0020,0xf00929401e06f00,0x906f00900906f009,0x6f01f01f06f0240,0x906f00a01f00a01,0xf00301f00a643000,0x6f21f63c06f01f0,0x1f03003001f00003,0x24024024630024,0x203101e02401e0,0x1e06f02402406f02,0x402400302400e159]),l2C 110 6 0 [w430,k89,w428,k91,k92] (fromWords [131104,0x200200300300300,0x3002002002002002,0x201f01f01f01f0,0x1f01f01f01f01f01,0xf018018018002002,0x20020000000000,0x300300300301,0xf01f01f01f01f01f]),l2C 110 6 1 [w430,k89,w428,k91,k92] 0x645,l2C 107 6 0 (k32::w434::v19) (fromWords [0x21021021021,0x120120120120210,0x2102102102102101,0x2021021021021021,0x220220220220120,0x1201201202202202,0x202202201f022022,0x2102102102101f0,0x1f01f01f01201201,0x201201201201f012]),l2C 43 4 0 [w437,w436,k101,w400] (fromWords [0x200200000000,0]),l2C 43 4 1 [w437,w436,k101,w400] 0x648,l2C 107 6 0 (k32::w434::v52) (fromWords [0x2100200202101,0x2003003012002002,0x1f01f0030030020,0x200200300002200,0x2200000001f01f,0x1f00063601f0020,0x3101f03101f01f01,0xf01f01f00301f649]),l2C 107 6 1 (k32::w434::v52) 0x64a647,l2C 111 8 0 (w399::k257::w395::w394::v13) (fromWords [7104,0x6f0021bc14a06f00,0x306f1bc00214a002,0x20020031bc1bc0,0xc01f01f01f0021b,0xc00c06f00901f01f,0x1f64b06f00914a0,0x501f00501f01f01,0xf00301f64614a005,0x1bc00e00e00e0021,0xbc06f00e00e00e00,0xe64400e64206f14a,0xe00e00e00e0030,0xe14a00e01e00e1b,0xc09e0021bc06f09e,0x63e06f14a09e0041,0x4a01f01f09e01f01,0x901901f01f63b63a,0x9e01900e00e00e0,0xe00e00e63400e01,0xe01e09e01e01e01e,0x63309e1bc01e01e0,0x1e0021bc06f01e01,0xe01e62f06f14a01e,0x1e01e01e00301e1,0x4a00e00e00e00e00,0xe00e01e00e00e00e])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB18 : Array L2Cell := #[l2C 99 5 0 [w443,k50,w441,w440,k52] (fromWords [1024,0x3004003004000000,262144,0x400400000000000,0x3000003003000000]),l2C 99 5 1 [w443,k50,w441,w440,k52] 0x64d,l2C 107 5 0 [w434,w445,k693,k567,k36] (fromWords [3146496,0]),l2C 107 6 0 (w434::w445::v20) (fromWords [2,537067808,0x300300200,0x64900064900201f,0x1f01f0030030000,0x300300200364,0x9649649002002000,0x6490020000000000,0x64f00000064,0xe000003000000003]),l2C 107 6 1 (w434::w445::v20) 0x650,l2C 79 5 0 [w149,k27,w200,w188,k30] (fromWords [0x100000000100100,0x1001000001044044]),l2C 79 5 1 [w149,k27,w200,w188,k30] 0x652,l2C 47 5 0 [w47,k39,w44,w42,k42] (fromWords [0x6e06e00200000000,0x2000002002002002]),l2C 47 5 1 [w47,k39,w44,w42,k42] 0x654,l2C 109 5 0 (w450::w449::v21) (fromWords [16,0x100000000110010,0x100001001124124]),l2C 109 5 1 (w450::w449::v21) 0x656,l2C 110 5 0 [w451,w430,w407,k91,k92] (fromWords [32,0x200000000200215,0xa1a30020a70a70a7]),l2C 110 5 1 [w451,w430,w407,k91,k92] 0x658,l2C 15 3 1 [w6,w5,w173,w172] 0x0,l2C 111 7 0 (w399::k257::w398::v22) (fromWords [2134564,0x65a2090a72240002,0x242090a765900065,0x5209209100000209,0x2241006570006532,0x240a71000000a720,0x902c02c02c655209,0x22402c02c22402c0,0x2c02c02c06506506,0x502c02c02c02c209,0x370372092240370,0x3703765322404f04,0xf04f037037037037]),l2C 107 6 0 [k32,w434,w445,k35,k36] (fromWords [7208992,0x206e00300300300,0x306e002002002002,0x6e06e10000206e0,0x10000010000310,0x310001f10001f,0x1f01f10006e01f0,0x1f06e01f01f01f01,0xf64901f012012012]),l2C 107 6 1 [k32,w434,w445,k35,k36] 0x65c,l2C 107 5 1 (w434::w445::w453::v20) 0x649,l2C 111 7 0 (w399::k257::w395::w452::v23) (fromWords [0x260000260180,0x2a00000002a01,0x800002c02c003003,0x30030650030,0x6501800302c00002,0xc00001802c01802c,0x2c02c02c02c0030,0x2c02c0e40e465e01,0xa0e401a007007007]),l2C 107 5 1 [w434,w445,k567,w455,k36] 0x64e,l2C 102 4 1 [k70,w457,w456,w414,k72] 0x3,l2C 35 3 1 [(l2Pl l2M71 81952),(l2Key l2M71 98368),(l2Pl l2M71 16859232),(l2Pl l2M71 16875616)] 0x0,l2C 71 4 0 [w363,w463,k56,w462] (fromWords [0x100100000000,0]),l2C 71 4 1 [w363,w463,k56,w462] 0x663,l2C 103 5 0 [w380,w378,k528,k550,k283] (fromWords [0x1301a01301a02d01,0xa00101a02d013001,0x130000000000000,0x100100100000000,4096]),l2C 103 6 0 [w380,w378,k17,k528,k18,k550] (fromWords [0x1a01a02d01300101,0x301302d00102d001,0x130010130010,0x100000166501a01,0xa000000000000001,0x10010006640010,0x100100000000000,0x57f001000001662]),l2C 103 6 1 [w380,w378,k17,k528,k18,k550] 0x666,l2C 107 5 1 [k32,w434,w445,k35,w455,k36] 0x1f,l2C 77 3 1 [w470,w469,w468,w467] 0x1,l2C 107 5 1 [k32,w434,w445,w455,k36,k291] 0x0,l2C 98 3 1 [w475,w474,k10,(l2Pl l2M3 151032384)] 0x0,l2C 111 7 0 (w399::k257::w395::w452::v15) (fromWords [2752534,0x6b02a01800100100,0x1000018001018026,0x66a02c0260260000,0x66900100106506,0x5001668653065026,0x260260000000000,0x2c66702602602602,0xc02602602c00002c,0x2c66102c02c1151,0x1501e11501e02602,0x60261156601a70c4])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB19 : Array L2Cell := #[l2C 47 5 0 [w47,k39,w42,k42,w389] (fromWords [110,0x6e0000000000000,0x200200200200200,0x2000002000000002]),l2C 47 5 1 [w47,k39,w42,k42,w389] 0x66d,l2C 99 5 0 [w443,k50,w478,w477,w476] (fromWords [0x400300400300400,0,0x40000040040,3145728,0x3003000000000000]),l2C 99 5 1 [w443,k50,w478,w477,w476] 0x66f,l2C 107 5 1 [k32,w434,k35,w480,w479] 0x670,l2C 107 5 1 [k32,w434,w445,k35,w480,k291] 0x0,l2C 111 7 0 [w399,k257,w395,w452,k260,k261,k572] (fromWords [46148096,0x2666b02602a672,0x1800001802a0,0x2a02a00067100206,0x500206502a002002,0x266e0020020020,0x2a02a02a02c02a02,0xa02c66702c00002c,0x2c00202c65502c1,0x710701e10701e02,0xa1071076491c3117]),l2C 110 5 0 (w430::w406::(l2Pl l2M21 271352514)::v24) 0xa6000,l2C 46 3 1 [w487,w486,w485,w484] 0x2,l2C 110 5 0 [w430,w406,k91,w488,k92] (fromWords [0x2000002000002000,0,103,0x5000000000000000]),l2C 110 5 0 [w430,w406,k91,w489,k92] (fromWords [0x20020000000000,0x1f01f00000000,0]),l2C 110 5 0 [w430,w406,k91,k107,k92,w490] 0x2000000000,l2C 110 5 0 [w430,w406,k91,k107,w491] (fromWords [0x520000000520,0x520d223705200000,0x2052000000052000]),l2C 110 4 0 [w430,k107,w491,k371] (fromWords [8810136077,0x20d2000000000000]),l2C 110 5 0 [w430,k91,k107,k92,w491] (fromWords [0x52052000000,0x20000020020020,0x200200200067a0d,0x20d2002000000675]),l2C 110 5 0 [w430,w406,k91,k107,k92,w491] 0x2002000000000002052,l2C 110 5 0 (w451::w430::v24) (fromWords [32,0x200200215a23700,0x2052052052]),l2C 110 5 0 [w430,w406,k91,k107,k668] (fromWords [1312,0x200200205205200,0x20021bb237000000]),l2C 110 5 0 [w430,w406,k91,k107,(l2Pl l2M21 321392834),k92] 0x237052000052000,l2C 110 5 0 [w430,w406,k107,k92,k371] (fromWords [10,0x600200201f00201f,0x1f0020000020020,8592032256,0x67a002000000000]),l2C 110 5 0 [k619,w430,w406,k107,k92] (fromWords [537001984,0x200200200000,0x20a6002002]),l2C 110 5 0 [w430,w406,k91,(l2Pl l2M21 321787074),k92] (fromWords [32,0x200000000323705,0x2052000052000000]),l2C 110 5 0 [w430,w406,k91,w497,k92] (fromWords [33562706,37160224,0x5200005205200005,0x2000000000000052]),l2C 110 5 0 (w498::w430::w406::v24) 0x1f002000002,l2C 110 6 0 (w430::w406::v24) (fromWords [33564292,0x20020520006,0x830006820520020a,0x668100068000201f,0x1f01f0520a667f0,0x5200267e05267d67,0xc67b679052002000,0x6780020006770000,0x6760000a600000,0xa6052000674052]),l2C 110 6 1 (w430::w406::v24) 0x685,l2C 107 5 0 [w434,k35,(l2Pl l2M9 403182210),k36,w479] (fromWords [0x30020d200006e1,0x2b00000000200000,8192]),l2C 107 5 0 [k32,w434,k35,w455,k36,w479] 0x6e000000000000,l2C 107 5 0 [k32,w434,k35,w479,k291] (fromWords [0x300306e06e000,0,0x20020d20d200000,0x2002002000002000]),l2C 75 3 1 [k134,w288,k137,(l2Pl l2M29 404308738)] 0x0,l2C 107 6 0 [k32,w434,k35,k36,w479] (fromWords [0x20030020000000,0x68a06e00200200,0x268906e000000000,0x6e0020020026,0x7006e00000068800,0xd2002002002002,0xd200268700206e0,0xd20d200206e0d200,0x20d20020026490d2]),l2C 107 6 1 [k32,w434,k35,k36,w479] 0x68b]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB20 : Array L2Cell := #[l2C 77 4 0 [w469,w502,w501,w468] (fromWords [1048832,0x1000000000000]),l2C 77 4 1 [w469,w502,w501,w468] 0x68d,l2C 109 4 1 [w450,w504,k76,k77,w503] 0x0,l2C 102 4 0 [w416,w456,k587,k72] (fromWords [0x300300000000,0]),l2C 102 4 1 [w416,w456,k587,k72] 0x690,l2C 111 6 0 [w399,k257,w395,w452,k260,w507,k573] 0x26018000000000000,l2C 111 7 0 [w399,k257,w395,w452,k260,k261,w507] (fromWords [0x1802a0000260,0x2602a69201868,0xa00001802a02a02a,0x2a01801802a02a0,0x269106500200,0x206506502a002002,0x266e00201806e0,0x206e00002c00002,0xc02a00001868f000,0x180020020020000,0x3503500003568e03,0x502a035649050050]),l2C 107 5 0 [w508,k32,w434,k35,w455,k36] 0x6e000000003,l2C 107 6 0 [w508,k32,w434,k35,k36] (fromWords [0x6e00200206e0,0x6e00200206e00000,0x69400015a002002,0x200215a0030030,0x300306e00215a00,0x200206e00215a002,0x264915a0020120,0x6e00200215a00200,0x2003003003003003]),l2C 107 6 1 [w508,k32,w434,k35,k36] 0x695,l2C 111 7 0 [w399,k257,w395,w452,k260,(l2Pl l2M46 322523619),k261] (fromWords [0x2a00000002a0,0x2600001802601802,0x6026026018000026,0x260030650030650,0x2602602600301800,0x300002c00002c026,0x180000030030,0x300014b14b01314,0xb0130260261a81a8]),l2C 107 5 1 [k32,w434,k35,w479,k291] 0x689,l2C 111 7 0 (w399::k257::w395::w452::v25) (fromWords [0x2602a02a02a02a02,0x602a02a026000000,0x1800001802a02a0,0x2a69269800206500,0x206502a002026026,0x2600266e0020020,0x2c66b02c02a67,0x202666a002002002,0x65a0b40b40b401e0,0xb401e02a0b402602,0x60260b464906b117]),l2C 111 8 0 (w399::k257::w395::v22) (fromWords [0x2a02669902a01802,0x669702602a018696,0x69368c02a02a0650,0x202a02665d06565,0xd65d68665d026018,0x65d0650036460650,0x2a02c67302a02602,0xc66c02601802c65f,0x2c06565d02c65d6,0x5d65d65b06501e02,0xc01e01e01e02c02a,0x1e01e02a02601e0,0x1e01e65102600500,0x500506501e01e065]),l2C 103 6 0 (w380::k15::v26) (fromWords [66624,0x104400400400400,0x4044001001001001,0x4401a01a01a01a6,0x6401a04401a01a04,0x40120120120000a7,0xa70440a70010,0x440040a70040a701,0xa01a01a01a01a01a]),l2C 103 6 1 (w380::k15::v26) 0x69b,l2C 102 4 0 [w457,w456,k72,w511] (fromWords [0x300300000000,0]),l2C 102 4 1 [w457,w456,k72,w511] 0x69d,l2C 103 6 0 (w380::w378::v26) (fromWords [1088,0x4400400400400,0x4044004004044012,0x1201201269e0120,0x4401201201201204,0x401201a0120030a7,0x30a70440a70030,0x440040040a700400,0x30a7012012012012]),l2C 103 6 1 (w380::w378::v26) 0x69f,l2C 105 4 0 [w515,w514,w513,k105] 0x4004000000000000,l2C 105 4 1 [w515,w514,w513,k105] 0x6a1,l2C 107 6 0 [w434,w433,w445,k35,k36] (fromWords [7208960,0x6e00300300300,0x30120120120126a2,0x1206e00300306e0,0x6e01201201201206,0xe01201f01206e100,0x406e0041000041,0x400410000400,0x4100012012012012]),l2C 107 6 1 [w434,w433,w445,k35,k36] 0x6a3,l2C 71 4 0 [w387,w362,k56,w462] (fromWords [0x100100000000,0]),l2C 71 4 1 [w387,w362,k56,w462] 0x6a5,l2C 109 5 0 (w516::w504::v21) (fromWords [268500992,0x100100100400,0x400400100101a01a]),l2C 109 5 1 (w516::w504::v21) 0x6a7,l2C 107 5 1 [w434,w433,w453,k35,k36,(l2Pl l2M9 404345826)] 0x4,l2C 111 7 0 (k257::v58) (fromWords [0x103e00103e00,0x103e00103e007007,0x70070010070000,0x6a900000700700,0x70070070070076a8,0x700403f00403f0,0x3e00103f00100100,0x100403e00403f004,0x3f0070070070070,0x700702c02c02c02,0xc6a602c02c02c02c,0x2c00102c02c0181,0x3500700700700702,0xc02c02c02c02c02c]),l2C 111 7 0 (k257::w395::k259::w452::v23) (fromWords [0x102600102601803,0xe00103e00700102a,0x2a0000180,0x1802c13f00700,0x70000076a80e4007,0x10010010040040,0x6500406501803f00,0x403f00700702c000,0x2c0010181350180,0x2c01802c02c02c00,0x700702c02c00402c]),l2C 103 6 0 (w518::k15::v12) (fromWords [0x11dc0011dc0,0x418f00418f1dc00,0x118f001001001004,0x1dc01a01a01a01a1,0xdc01a01a1dc18f01,0xa01a01a01a00401a,0x18f0180180180181,0xdc0180181dc18f01,0x801818f01a01a018])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB21 : Array L2Cell := #[l2C 103 6 1 (w518::k15::v12) 0x6ac,l2C 103 6 0 (w380::k15::v53) (fromWords [0x1a01a00101300,0x1013001001004012,0x40120040040010,0x100100402d01a02,0xd01a01a01a01a001,0x1a01a00401a6640,0x1800001800000,0x1a01a01a0006a6]),l2C 103 6 1 (w380::k15::v53) 0x6ae62c,l2C 79 5 0 [w147,w200,k29,w188,k30] (fromWords [0x4404400004400,4412]),l2C 79 5 0 [(l2Pl l2M8 82177),k27,w147,w188,k30] (fromWords [0x100100100100,0x10130130010a6]),l2C 79 6 0 [k27,w147,k29,w188,k30] (fromWords [1245488,0x130130130130136b,0x1013000000000000,304,0x1301301301301300,0x1001001001001001,0x10010010010130,0x1301301300100100,0x10010016b0001001]),l2C 79 6 1 [k27,w147,k29,w188,k30] 0x6b2,l2C 103 6 0 [w380,k15,w520,k17,k18] (fromWords [0x130130130130,0x1201201201201301,0x3012001124001124,0x130130130130120,0x1201201201201200,0x1012003237003237,0x130130130130120,0x1201201212400123,0x7001001001003124]),l2C 103 6 1 [w380,k15,w520,k17,k18] 0x6b4,l2C 103 6 0 [w380,k15,w378,k618,k18] (fromWords [0x130130130130,0x1301201301201201,0x2012001152001152,0x130130130130120,0x1201201201201200,0x10120032c10032c1,0x130130130130120,0x120120121520012c,0x1001001001003152]),l2C 103 6 1 [w380,k15,w378,k618,k18] 0x6b6,l2C 79 5 1 [k27,w147,k29,w188,k30,(l2Pl l2M8 406406915)] 0x13,l2C 69 3 1 [w139,w523,k4] 0x0,l2C 107 5 1 [w434,w433,w445,k35,w479,k291] 0x0,l2C 111 7 0 [k257,w395,k259,w452,k260,k261,w507] (fromWords [25176576,0x2600002602a6ba,0x180000506b802a0,0x2a02a01802a02a00,0x205000202a050035,0x500350000036b90,0x6500300306506502,0xa0030030036b8003,0x180030500500000,0x2c00002c02a57f01,0x8000003003003000]),l2C 111 8 0 (k257::w395::k259::v22) (fromWords [0x2a0266b302a01802,0x66b3026005005026,0x56b302602a0186,0xbb02a02a00500500,0x500502a00501e005,0x2a0656a402a0266,0xb70656b56a46b36a,0x4026018065003065,0x50050050050050,0x502a02c6af02a02,0x602c0010260186ad,0x2c6ab6aa02c0050,0x50050050656a402,0xc6a40046a069c065]),l2C 103 5 0 [w525,w378,k17,w524,k18] (fromWords [62,0x1803e03f03f0,0x3e03e03e00300001,0xa03e00003e003003]),l2C 103 5 0 [w380,k15,w524,w421,k18] (fromWords [18,0x120010010740740,0x5200000005201301,0x3052052001052000]),l2C 97 3 1 [w529,w528,k13,(l2Pl l2M4 151015712)] 0x0,l2C 103 6 0 [w380,k15,w378,k17,w524,k18] (fromWords [0x2d0006bf02d01,0x3000018013003012,0x30120130130130,0x36be00101a00101,0xa013001001001003,0x10180000130130,0x1301801301301800,0x30180180010186bd]),l2C 103 6 1 [w380,k15,w378,k17,w524,k18] 0x6c062c,l2C 105 4 1 [k103,w515,w514,k105,w530] 0x4,l2C 79 5 1 [k27,w147,k29,w188,k30,w216] 0x13,l2C 111 7 0 (k257::w395::k259::w452::v28) (fromWords [7682,0xa00202600002602a,0x180000500000,0xc02a00502a00c02,0xa00c00c01800c02a,0x205000200502a0,0x5000502a02a02a05,0x2a01e149002002,0x6b90650020020650,0x6502a0020020026c,0x3002018002050050,0x5000200202c0000,0x2c02a57f01800005,0x20020026c2]),l2C 103 5 1 (w380::w525::v53) 0x6a6018,l2C 111 6 0 (k257::w396::w395::w452::v29) 0x1c01802a00502c000018,l2C 107 5 1 [w434,w534,w433,k35,k36,w479] 0x22,l2C 111 7 0 (k257::w396::w395::k259::v22) (fromWords [0x180150010150,0x700101c0186c701,0xc0070076c600701e,0x70010010010040,0x1800b00400b00700,0x700700402a000000,0x2a0260010010260,0x500713f01900700,0x7007005007005005,0x70676a80070050,0x706500400406502,0xc6c502c00101802c,0x1801900702c0190,0x702c00700700702,0xc02c00402c01e135]),l2C 103 6 0 (w380::k468::v12) (fromWords [0x118e00118e0,0x413d00413d18e00,0x113d001001001004,0x18e01a01a01a01a1,0x8e01a01a18e13d01,0xa01a01a01a00401a,0x13d0180180180181,0x8e01801818e13d01,0x801813d01a01a018]),l2C 103 6 1 (w380::k468::v12) 0x6c9,l2C 111 7 0 [w399,k257,w395,w452,w536,k260,k261] (fromWords [106534,0x102601800102a0,0x1a00002a01800001,0x902c01e02c01902c,0x190010010010040,0x1a01a06506501a00,0x406501800402c000,0x2c0010050050180,0x1902c01902c02c00,0x402c02c02c02c0e4,0x2c0e40000e40010,0x1a0e401a01e02c0e,0x401e0050050e4004]),l2C 111 7 0 (w399::k257::v58) (fromWords [0x1009001009007001,0xc00000000c0070,0x700000706700700,0x100100100400400e,0x400e0070070070,0x402c00002c00101,0x813500702c007007,0x2c02c00402c02c0,0x2c02c02c00700702,0xc0000e40000e403e,0xe40010e401a13f0,0x700700700700702,0xc00703f0e40040e4])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB22 : Array L2Cell := #[l2C 111 6 0 (w399::k257::w452::v54) 0x2cb00f0520002cb000,l2C 111 6 0 (w399::k257::w395::w452::v31) 0x2601802a000035000000,l2C 111 7 0 (w399::k257::w395::w452::v29) (fromWords [0x502a0000260,0x2602a6ce01801,0x100001100c02a149,0x1e02a02a02a00c0,0x2a00c00c02a01801,0x802a00c02a002065,0x206502a0020020,0x26cd00201801000,0x201000002c00002c,0x2a6af0180230000,0x2300200200269c03,0x50350356c602d035,0x68e01e02a03501e0,0x2a03502a02a02a03,0x56c1005117035002]),l2C 110 5 0 [w430,w407,w406,k91,k668] (fromWords [2672,0x20020020000000a,0x70a70020021bb1a3]),l2C 110 5 0 [w430,k89,w406,k91,w537,k668] 0x181bb000000,l2C 110 6 0 [w430,k89,w406,k91,k668] (fromWords [0x18018002002002,0x20020180180180,0x180020021bb0021b,0xb0020020021bb002,0x267e0021bb0180,0x1801801801801800,0x2018002002002002,0x6d10000180,0x180180181bb00200,0x20020020026d01bb]),l2C 110 6 1 [w430,k89,w406,k91,k668] 0x6d2,l2C 103 5 1 [k15,w378,k17,w524,k18,w538] 0x0,l2C 103 5 1 (w380::k15::w510::v32) 0x1a,l2C 111 6 0 [w399,k257,k259,k260,w425,k261,w507] 0x310000002cb0000ca,l2C 107 5 1 [k32,w434,k35,(l2Pl l2M9 286789858),k36,w479] 0x2,l2C 107 5 1 [k32,w434,w433,k35,w479,k291] 0x689,l2C 111 7 0 [w399,k257,w395,k259,k260,k261,w507] (fromWords [1573536,0x900000902a6d,0x805068a6d7050002,0x14902a02a02a02a0,0x2a05002a0000026b,0x900e00200200e00e,0x2a0020020026d60,0x205005006e00205,0x2050000019000,0x1902a57f05068f0,0x500020020026d,0x50350350356c702d,0x11702a03502a02a0,0x356d405005003503,0x502a02a050035002]),l2C 111 7 0 [w399,k257,w395,w452,k260,w540,k261] (fromWords [2752816,0x2a02600000502,0x6018009026009018,0x6d700902601e0260,0x902600901301306,0x5065013003065026,0x260260030180030,0x1302c00102c02600,0x1018001001001003,0x114b14b3130011,0x4b00131331514b00,0x31501314b01314b,0x1e01e02602614b0,0x1e02602602602600,0x50c431414b003314]),l2C 103 5 1 [w380,k15,w378,w524,k18,k283] 0x0,l2C 110 5 1 [w430,w406,k107,k92,k371] 0x680,l2C 111 7 0 (w399::k257::w395::k259::w452::v25) (fromWords [589824,0x2600000001800001,0x800c6d8000005000,0x502a6ce6dc0020,0x100001e00001e02,0xa0000266db06b0b4]),l2C 111 8 0 (w399::k257::w395::k259::v22) (fromWords [0x2a0266dd02a01,0x80180260090186c1,0x260090050050260,0x260056da02602602,0xa00c0180180186d9,0x2a00c02a02a0056,0xd30050050056cf00,0x502a02a00501e005,0x2a06500202a0260,0x306500300368600,0x302601801806500e,0x1800306500e0050,0x500500506565d00,0x500500300500502a,0x2c6af02a02602c0,0x102601801802c01,0x90186cc02c019005,0x500502c0056cb0,0x500506500302c00,0x300400369c06501e,0x1e02c01e02c6ca0,0x1e01e6c802c02c02,0xa02a01e01e01e6c4,0x2a02a02602601e0,0x1e01e6c102602600,0x5005005005005005,0x500500501e01e0,0x500500506506501,0xe01e01e003065065]),l2C 109 5 0 [w516,w504,k75,k76,k77,(l2Pl l2M18 402674977)] 0x1a000000000239067,l2C 109 5 0 (w516::w504::v33) (fromWords [106522,0x10010010010040,0x428128100100100,0x1004000000000000]),l2C 109 6 0 [w516,w504,k75,k76,k77] (fromWords [0x100100100101a,0x1a00101a01a01a0,0x1a01a01a01a01a6e,0x1a01a004239004,0x2390010012390010,0x100100423901a01,0xa01a01a01a01a004,0x1a0000676df0670,0x100100100101a01,0xa6a7239004004239]),l2C 109 6 1 [w516,w504,k75,k76,k77] 0x6e1,l2C 111 7 0 (w544::k257::w395::v17) (fromWords [0x19000200219000,0xa00a00a00a19000a,0xa00a00a00200a1,0x901900c50c50c500,0x219010510510500a,0xa00a00a0c500a1,0x9025100219000425,0x100425100a00a00a,0xa0c50c50c50c50,0xc50c519002402419,0x2402402402400a,0xa0240c50c50c50,0xc50240c525102402,0x4024024004024251]),l2C 111 7 0 (w544::k257::w395::v51) (fromWords [5264,0x200214900500a00,0xa005190105002190,0xc510500a10500a1,0x500a00a00200a19,0xc5002190105105,0x1051051051050c50,0xc510510500a00a00,0xa00a00a0c500a001,0xff0010ff1052510,0x11050c50c525100,0x10c50010c502401e,0x2401e1050240241,0x50260240c502402,0x40c5024024001024]),l2C 47 5 0 (k39::(l2Pl l2M10 376931)::v34) (fromWords [512,0x2002000002002000,0x20000000000020,512,0x2002000002002002]),l2C 47 5 0 [k39,w45,k41,w42,k42] (fromWords [110,0x2d00000213b06e0,0x2d06e06e00006e00,0x6e06e06e000]),l2C 47 5 0 [w546,k39,w44,k41,k42] (fromWords [330382080,0x2002002002000]),l2C 47 5 0 [w546,k39,w45,k41,k410,k42] 0x13b00002d002000000,l2C 47 5 0 [w546,k39,w45,k41,k42,k530] 0x2d13b000000,l2C 47 5 0 (w546::k39::v35) (fromWords [5286113280,32,0x200200200200200,0x2002002000002]),l2C 47 5 0 [w546,k39,k41,w56,k42] (fromWords [5041,0x3b00000000213b02,0xd002002002000002]),l2C 47 5 0 [w546,k39,w45,k41,k42,k353] 0x2d13b000000000000]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB23 : Array L2Cell := #[l2C 47 6 0 (w546::k39::v34) (fromWords [47639554,0xd13b00202d002002,0x26eb13b0020021,0x3b0020026ea00213,0xb0000006e900002d,0x6e802d13b0020,0x20020020026e713,0xb002002002002002,0x6e600213b0020020,0x213b00200200200,0x20020026e5002002]),l2C 47 6 1 (w546::k39::v34) 0x6ed,l2C 111 8 0 (w544::v59) (fromWords [0x1491056ee1490,0x510500510514900,0x50050050056ee005,0x1491490c50021491,0x56b70c56b56e468,0x66e3105005005005,0x50050056460051,0x490ff6e21491050f,0xf001105005005005,0x50c56e20ff6e20,0x46a069c0c514901,0xe01e14910501e01e,0x10500500501e0c50,0x1e01e0c50ff01e01,0xe01e01e6e201e0ff]),l2C 109 5 0 (w450::w504::v21) (fromWords [268500992,0x10010000110010,0x10000100101a01a]),l2C 109 5 0 [w450,w504,k616,k76,k77,w550] 0x1a00000000023a067,l2C 109 5 0 [w450,w504,k76,k77,(l2Key l2M18 405280128)] (fromWords [106522,0x10010010010040,0x400400400100100,0x1004000000000000]),l2C 109 6 0 [w450,w504,k616,k76,k77] (fromWords [0x100100100101a,0x1a00101a01a01a0,0x1a01a01a01a01a6f,0x201a01a00423a004,0x23a00100123a0010,0x100100423a01a01,0xa01a01a01a01a004,0x1a0000676f10670,0x100100100101a01,0xa6f023a00400423a]),l2C 109 6 1 [w450,w504,k616,k76,k77] 0x6f3,l2C 111 7 0 [w399,k257,w395,w553,w425,k261] (fromWords [0x19100200219100,0xa00a00a00a19100a,0xa00a00a00200a1,0x911910c90c90c900,0x21910c40c40c400a,0xa00a00a0c900a1,0x9125500219100425,0x500425500a00a00a,0xa0c90c90c90c90,0xc90c902402425502,0x4024024004255191,0x240241910240240,0x2402400a00a0650c,0x90c90c90c90240c9]),l2C 111 7 0 (w399::k257::w395::w553::v18) (fromWords [4464,0x200211700500a00,0xa0051910c4002191,0xc90c400a0c400a0,0xc400a00a00200a19,0x10c90021910c40c4,0xc40c40c40c40c90,0xc90c40c400a00a00,0xa00a00a0c900a001,0x23c00123c0c42550,0x10c40c90c925500,0x10c90010c9024024,0x2400102401e0240,0x1e0c40240240c400,0xa0260c90240240c9]),l2C 47 5 0 [k39,w45,k442,w42,k42] (fromWords [2,0x2d00006e12b02d0,0x2d00200200000200,0x2002002000]),l2C 47 5 0 [k39,w57,w45,k442,k42] (fromWords [512,0x2002000002002000,0x20000000000020,181760,0x20020002c6002002]),l2C 47 5 0 [w47,k39,w44,k442,k42] (fromWords [313600768,0x2000000002002002]),l2C 47 5 0 [w47,k39,w45,k442,(l2Key l2M10 2982082),k42] 0x12b00002d000002000,l2C 47 5 0 [w47,k39,w45,k442,k42,k530] 0x2d12b000000,l2C 47 5 0 [w47,k39,k442,k42,w389] (fromWords [5017612288,131104,0x200000000200200,0x2002002002000002]),l2C 47 5 0 [w47,k39,k442,(l2Pl l2M10 36569219),k42] (fromWords [4785,0x2b00000000200200,0x200000212b02d002]),l2C 47 5 0 [w47,k39,w45,k442,k42,(l2Key l2M10 52953314)] 0x2d12b000000000000,l2C 47 6 0 [w47,k39,w45,k442,k42] (fromWords [47644162,0xd12b00202d002002,0x26fd12b0020021,0x2b0020026fc00212,0xb0000006fb00002d,0x6fa02d12b0020,0x20020020026f912,0xb002002002002002,0x26f80020020020,0x20020026f700212,0xb00200200212b002]),l2C 47 6 1 [w47,k39,w45,k442,k42] 0x6ff,l2C 111 8 0 [w399,k257,w395,w553,k260,k261] (fromWords [0x1170c47001170,0x50c40050c411700,0x5005005005700005,0x1171170c90021170,0xc46b70c96b56f668,0x66f50c4005005005,0x50050056460051,0x1723c6f41170c423,0xc0010c4005005005,0x50c96f423c6f40,0x46a069c0c901e01,0xe23c01e01e01e6f4,0x23c11701e01e1170,0xc401e01e0c400500,0x501e0c901e01e0c9]),l2C 107 5 0 [w434,w433,k567,k546,k291] (fromWords [0x3101f00201f02101,0xf02101f021031021,0x20000000000000,0x200200200000000,0x2000000000]),l2C 107 6 0 [w434,w433,k35,k567,k36,k546] (fromWords [0x1f01f02103102100,0x2021021000021002,540082208,0x200200200200070,0x201f01f000000002,0x20020006490020,0x200200000200000,0x257f000000000662]),l2C 107 6 1 [w434,w433,k35,k567,k36,k546] 0x703,l2C 107 5 0 ((l2Key l2M9 115552)::w534::v52) (fromWords [0x3f00000023,0x9000000000000000]),l2C 43 4 0 [w560,w403,w402,w400] 0x0,l2C 43 4 1 [w560,w403,w402,w400] 0x706,l2C 43 4 0 [w561,w403,w402,w400] 0x2002000000000000,l2C 43 4 1 [w561,w403,w402,w400] 0x708,l2C 107 5 0 (w562::w534::v19) (fromWords [4,0x40000040000000,0x1f01f03f00,0x403f00003f022022]),l2C 107 5 0 (w562::w534::v52) 0x2200000001f00001f000,l2C 41 3 0 [(l2Pl l2M74 1048608),w564,w563] 0x0]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB24 : Array L2Cell := #[l2C 41 3 0 [w568,(l2Key l2M74 1048704),w566] 0x0,l2C 41 4 0 [w568,w564,w563,w566] (fromWords [0x70d00000000,0x70c000000000]),l2C 41 4 1 [w568,w564,w563,w566] 0x70e,l2C 107 5 0 [w534,w433,k35,k567,w569] (fromWords [3,0xf00003f00303f000,0xd20d20030030,0x300070f00200207,0xf004000000000003]),l2C 43 4 1 [w403,w402,w400,(l2Pl l2M23 18350306)] 0x70f,l2C 43 4 0 [w403,w571,w402,w400] 0x0,l2C 43 4 1 [w403,w571,w402,w400] 0x712,l2C 107 5 0 [w534,w433,k35,(l2Key l2M9 16863584),k567,k36] 0x303f01f003000000,l2C 107 6 0 (w534::v52) (fromWords [512,0x636000636002003,0x3f71400000303f0,0x200063663663600,0x201f01f01f003000,0x7130007110030026,0x3600363663663671,0x2002636000002,9126834359,0xa00000070900000,0x707003705000003]),l2C 107 6 1 (w534::v52) 0x715,l2C 107 5 1 (w434::w534::v52) 0x636022,l2C 43 4 0 [w403,w402,w573,k101] (fromWords [0x200200000000,8194]),l2C 43 4 1 [w403,w402,w573,k101] 0x718,l2C 111 6 0 [k257,w396,w395,k260,w574,k261,k262] 0x112c9000000023002,l2C 107 5 1 [w434,w534,w433,k567,k36,k291] 0x636,l2C 111 7 0 [k257,w396,w395,k259,k260,w574,k261] (fromWords [0x1c00000001c0,0x700100100701571,0xb01e015015001001,0x171a00100000b0,0xb01501501571,0x7686001001001000,0x90150190,0x1500901500900906,0x7009015001001000,0x2c90c70002c90,0xa60c77190c701901,0x90150150c7019015,0x150150153120c70,0x13123110c76360c,0x77170c731101e0c6]),l2C 103 5 1 [w380,k15,w524,w575,k18] 0x64e,l2C 79 5 0 [w149,k27,w200,k30,k48] (fromWords [68,0x440000000010010,0x100100000100000,0x1001001000000]),l2C 79 5 1 [w149,k27,w200,k30,k48] 0x71e,l2C 103 5 1 [w380,k15,w510,w524,k18,k283] 0x0,l2C 111 7 0 [w399,k257,w398,k259,k260,w574,k261] (fromWords [58720363,0xf03804f00100104f,0x207200370200200,0x100100171f00100,0x22000022020020,0x2000071d0010010,0xc76640c70190c701,0x90200c71e31290c7,0xc70377040200200,0x2003702002003703,0x7001037653037000]),l2C 110 5 0 [w408,k89,w406,k91,(l2Pl l2M21 50369218),k92] 0x15301f000000067,l2C 110 5 0 (w408::w406::v24) (fromWords [8194,0x300300200201f0,0x1f30a30a00200200,0x2003000000000000]),l2C 110 6 0 (w408::k89::v14) (fromWords [0x2002002002153,0x30031530020021,0x5300200200200315,0x301f00201f01f01f,0x1f01f01f01f01f0,0x1f72301f01f15301,0xf01f01f01f00301f,0x1530020020020020,0x6772206715300,0x300315301f01f637]),l2C 110 6 1 (w408::k89::v14) 0x724,l2C 110 5 0 (w430::w407::v14) (fromWords [0xa70a70020,0xa70020020000000a,0x70a700200201f1a3]),l2C 110 5 0 [w430,k644,w406,k91,w537,k92] 0x1a301f000000067,l2C 110 5 0 [w430,w406,k91,(l2Key l2M21 52565184),k92] (fromWords [8194,0x300300200201f0,0x1f00300300200200,0x2003000000000000]),l2C 110 6 0 (w430::k644::v14) (fromWords [0x20020020021a3,0x30031a30020021,0xa30020020020031a,0x301f00201f01f01f,0x1f01f01f01f01f0,0x1f72801f01f1a301,0xf01f01f01f00301f,0x1a30020020020020,0x677270671a300,0x30031a301f01f726]),l2C 110 6 1 (w430::k644::v14) 0x729,l2C 107 5 1 [w434,w433,k35,w579,k36,k546] 0x0,l2C 103 5 1 [w380,k15,w378,w580,k18,k283] 0x0]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB25 : Array L2Cell := #[l2C 42 3 1 [w419,w418,k7] 0x0,l2C 111 7 0 [w399,k257,w395,k259,k260,w581,k261] (fromWords [0xc0000000,0xc00500100072d00,0x100500100501572c,0x670150150010010,0x100000100000e00,0xe015015015000,0x10010010000c70,0xa60c60150150c,0x70010c70c70000c7,0xc70c70150151157,0x2b00110601501511,0x5115001115115000]),l2C 107 5 1 [w434,w445,k35,k567,w579,k36] 0x649,l2C 111 6 0 [w399,k257,k259,w574,w581,w425,k261] (fromWords [202752,0x317015106015000]),l2C 111 7 0 [w399,k257,w395,k259,k260,w574,w581,k261] (fromWords [29393,0xa81061fc7300a60c,0x701501510601572f]),l2C 111 7 0 [w399,k257,w395,k259,k260,(l2Pl l2M46 51401121),k261] (fromWords [0xc0a60000,0xc0c40010013800c,0x60000c62c30c61e4,0xc60010010010000,0x10a615900029f0c,0x60c60c6000001001,0x10000a60150c60,0xc60c70c70000c70c,0x60c72700c7719270,0xc60093160090,0xc60bd0bd0c60c627,0x270001270270000]),l2C 47 5 0 [w47,k39,k41,w583,w389] (fromWords [0x2100202100,0x2021000000000000,0x20020020000000,0x200200200000,0x2002002000002000]),l2C 47 5 1 [w47,k39,k41,w583,w389] 0x733,l2C 79 5 0 [w149,k27,w147,k471,k48] (fromWords [81605432064,0x1013000000000001,0x10010000010010,0x100000100000100,0x1000001000000000]),l2C 79 5 1 [w149,k27,w147,k471,k48] 0x735,l2C 111 7 0 [w399,k257,w395,k259,k260,w574,k261,k572] (fromWords [0xfa0a60000fa,0xc57f0096620007,0x3673401900066266,0x400001e00057f649]),l2C 110 5 0 [w430,w406,(l2Pl l2M21 305039042),k91,k92] (fromWords [0x20020a70a700,0xa70000000031a3]),l2C 110 6 0 [w430,w406,w428,k91,k92] (fromWords [0x20000000020,0x300300300368200,0x3018018018018002,0x20030030020020,0x1801801801801801,0x801801f018002000,0x20000000000,0x300300300373,0x8003018018018018]),l2C 110 6 1 [w430,w406,w428,k91,k92] 0x739,l2C 111 6 0 [k257,w395,k260,w574,k261,k262,w507] 0x1801102d000000000,l2C 107 5 0 [k32,w434,k567,w569,k291] (fromWords [0x210d20210d202100,0,0x20020020000000,0xd20020d200200,0x2000002000000002]),l2C 107 5 1 [k32,w434,k567,w569,k291] 0x73c,l2C 111 7 0 [w399,k257,w395,k260,w574,k261,k262] (fromWords [0x1a80dc02d0,0x2d00c0dc0d,0xc00c0110000dc0dc,0xdc01173d0352830,0x200200201000201,0x11011011002734,0xdc7360000230000,0x2301166200200200,0x271f03503503571a,0x63603503573b0356,0x490dc0dc0111bf01,0x1035011011035002]),l2C 110 5 0 [w451,w430,k89,k91,w537,k92] 0x15a000000000018,l2C 110 6 0 [w451,w430,k89,k91,k92] (fromWords [0x2002002002002,0x215a00215a0020,0x200215a00200267,0xd00215a002002002,0x200000073f0001,0x5a00200200200200,0x265815a018018018,0x180180020180180,0x1801801801801801,0x8018018002018018]),l2C 110 6 1 [w451,w430,k89,k91,k92] 0x740,l2C 43 4 1 [k98,w437,w402,k101,(l2Pl l2M23 17940706)] 0x2,l2C 107 5 0 [k32,w434,w433,k567,w569,k291] 0x21000000000000002000,l2C 107 6 0 [k32,w434,w433,k567,k36,k291] (fromWords [539034096,0x2101f02102100002,0x1002000000000000,0x200200274373c0,0x66200200000074,0x2002002002000636,0x1f00201f0020,0x200200270200000,0x2002002000002649]),l2C 107 6 1 [k32,w434,w433,k567,k36,k291] 0x744,l2C 97 3 1 [w528,(l2Key l2M4 150999040),k13] 0x0,l2C 107 6 0 [k32,w434,w433,k35,k36,w589] (fromWords [2,0x20020000000000,0x1200001200200200,0x26bf000022000022,0x20000006620020,0x200200063600000,0x2746002002000002]),l2C 107 6 1 [k32,w434,w433,k35,k36,w589] 0x747647,l2C 111 7 0 [w399,k257,w395,k259,k260,w574,k261,w590] (fromWords [0xc0a60dc38100,0x1e3734636233000]),l2C 110 5 1 [k619,w430,w406,k107,k92] 0x681,l2C 69 3 1 [(l2Pl l2M1 16385),w139,w138,k4] 0x0,l2C 111 7 0 ((l2Pl l2M46 51462369)::w399::v59) (fromWords [0xdc24e24e00028,0x300c0dc00c0dc0dc,0xdc74b24e24e24e0,0x274a00200200000,0x200215900229f24e,0x20020020002,0x402402400006360a,0x610600037f0dc240,0x2402400002402400,0x21bf00c0dc00c0d,0xc0a60c40a6000380])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB26 : Array L2Cell := #[l2C 111 8 0 [w399,k257,w395,k259,k260,w574,k261] (fromWords [0xdc00c0a674c74,0x97480dc00c1a8005,0xa66c16c16c11a80,0x50dc00900900974,0x50dc00901e009009,0x900900970f0090,0xdc6d31a87416c173,0xe6c10dc0dc1e3002,0xdc0a664b1e300e6,0x4b64b1e300e00900,0x900900900900964b,0x6860091a86c11e36,0xc100373a6461a80d,0xc0c77370dc0a6732,0xc701973172e0c70,0x1900900900900964,0xe0091a80c70011a8,0x1e372a0c772564b6,0x4b7211e301e01e0c,0x701e01e01e71c716,0xc70dc01e01e01e7,0x40dc00900900900,0x900900901e009009,0x91a801e01e01e0,0x1e6c101e6511a81e,0x301e01e01e62f1e3]),l2C 47 5 0 (k344::w57::v34) (fromWords [8194,0x20000020020000,0x20000000000020f,0xa0000020fa05c1dd]),l2C 47 5 0 [w47,k671,k41,k42] (fromWords [0x20020020020000,0x200200200200200,0x200200205c002002]),l2C 47 5 0 [w47,k671,w57,k41,k42] (fromWords [0x5c05c00200000,0x200200000205c002]),l2C 47 5 0 [w47,w57,w45,k41,(l2Pl l2M10 4047075),k42] 0x5c000000000000,l2C 47 5 0 [w47,w57,w45,k41,k42,(l2Pl l2M10 51757283)] 0x5c000000000,l2C 42 3 1 [(l2Pl l2M2 32770),w419,w427,k7] 0x0,l2C 47 5 0 (w47::w57::v35) (fromWords [92,0x5c0000000000000,0x200200200200000,0x2000002002000002]),l2C 47 5 0 [w47,w57,k41,w56,k42] (fromWords [6030784,8589934592,0x2002002002000002]),l2C 47 5 0 [w47,w57,w45,k41,k42,k353] 0x5c000000000000000,l2C 47 6 0 (w47::w57::v34) (fromWords [0x54200075600005,0xc002002002002002,0x75505c00200205c0,0x200275400205c00,0x753752542000000,0x75100005c0020027,0x5074f00200205c00,0x2002002002002636,0x20020020020020,0x200205c00200200,0x205c00200274e002]),l2C 47 6 1 (w47::w57::v34) 0x757,l2C 43 4 1 [k98,w403,w402,(l2Pl l2M23 1671362),k101] 0x2,l2C 111 6 0 [w396,w395,k259,k260,w420,k261,w532] (fromWords [8590983183,0x200029900028529a]),l2C 42 3 1 [(l2Key l2M2 32832),w419,w427,k7] 0x0,l2C 109 5 1 [w450,k75,w600,k76,k77,w550] 0x1a,l2C 105 4 1 [w602,k103,w514,w530,k313] 0x4,l2C 107 5 0 [w534,w433,k35,k546,k291] (fromWords [0x1f01f05c05c0020,0x200000000000000,0x2002000000000000]),l2C 107 5 1 [w434,w534,w433,k35,k546,k291] 0x75e,l2C 111 7 0 (k257::w396::w395::k259::v28) (fromWords [1,0xe01c002015000015,0x1c75f0020020070,0x70026c700701c01,0xc01c75d0020026b9,0xb00200200b00b0,0x1c00200200268600,0x200200275c00200c,0x1c01901c00c01c0,0xc00c06700c01c00,0xc00072b75b000002,0x20020db0020db0,0x1901901c01c0db01,0x901c01c01c01c18a,0xdb75a18a0f20db7,0x590f229a0db0020d,0xb0020db29a01e0bd]),l2C 103 5 1 [w380,w510,k17,w538,k550] 0x670,l2C 103 5 1 [w380,k15,w510,k17,w538,k283] 0x0,l2C 111 7 0 (w399::k257::w398::k259::v28) (fromWords [3605376,0x20206bf02003876,0x200200204f04f002,0x6d565504f0380380,0x3800000200200202,0x2000002022022038,0x6750000000,0xdb0190db01903803,0x80380db7611be0c8,0xdb0db0380380380,0x3703803803770403,0x70376c2037037000]),l2C 69 2 1 [w139,w523,k4] 0x0,l2C 111 7 0 (w399::k257::w395::k259::w536::v28) (fromWords [0x201a00001a,0xc00000500075d7,0x642201be00001900,0x75901e000000]),l2C 103 5 1 [w380,w378,k17,k528,k18,w603] 0x0,l2C 103 5 0 [w380,k15,w378,k528,w538,k283] 0x0,l2C 103 5 1 [w380,k15,w378,k528,w538,k283] 0x767,l2C 111 7 0 [w399,k257,w395,k259,k260,w420,k261,w532] (fromWords [2097408,0x200c57f63d050,0x96627681a76697,0x640751be67501976,0x657f75a01e72b662]),l2C 107 5 1 [k32,w434,w433,k35,w604,k291] 0x0,l2C 111 7 0 [w399,k257,w395,k259,k260,k261,w605] (fromWords [0x6701c0000,0x900000901c76a00,0x500000501c01c,0x1c0000000026b90,0xe00200200e00e01,0xc002002002000002,0x20020000020020,0xbd01c01c0db7660d,0xb0000db0db0020db,0xdb0db01c01c0fa0,0x9d01c01c10700010,0x7107000107107002]),l2C 103 6 0 [w380,k15,k17,w606,k18] (fromWords [32,0x60030000000006b9,0x7646b96b90000006,0xb90000006b900000,0x6b97640006b9000,0x6b97640006b90,0x76476476476400,0x206000206000206,0x2067642066b96,0xb96b92067646b920,0x66b90006b9691206])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB27 : Array L2Cell := #[l2C 103 6 1 [w380,k15,k17,w606,k18] 0x76c,l2C 107 5 0 [w534,w433,k35,k546,w569] (fromWords [66068227,0xf01f03f000000002,0x300005c05c0,0x203f00203f03f00,0x7f002000003]),l2C 107 5 1 [w534,w433,k35,k546,w569] 0x76e,l2C 111 6 0 [w399,k257,k259,k260,w425,w532,k262] (fromWords [0xa00200201,0x10000020000000ca]),l2C 105 4 1 [w602,k103,w514,w530,(l2Pl l2M24 421007776)] 0x0,l2C 111 7 0 [w399,k257,w395,k259,k260,w532,k262] (fromWords [0x52a201e05000,0x5050005000771002,0x116bf0110500000,0xc00c00205000200,0x5050050005002002,0x20026b90100020,0x201001000200277,0x2050050050002,539164672,0x2305075d00200200,0x200003503503575d,0x76f02d01e03501e0,0xc00c0356d405003,0x5035050050035002]),l2C 111 6 0 [w396,w395,k259,k260,w540,k261,w532] 0x1c00000000000029a000,l2C 46 3 1 [w487,w486,w485,w608] 0x2,l2C 104 3 1 [(l2Pl l2M75 268959872),(l2Pl l2M75 285741184),(l2Key l2M75 402657280),(l2Pl l2M75 419434624)] 0x0,l2C 41 3 1 [w568,w564,w563,w566] 0x0,l2C 111 7 0 [w399,k257,w395,k259,k260,w540,k261,w532] (fromWords [0x201300001300c,0x7710097767750056,0xd70007640991be77,0x477301e000000000]),l2C 107 5 0 [k32,w434,w433,w455,k546,k291] 0x0,l2C 107 6 0 [k32,w434,w433,k35,k546,k291] (fromWords [0x3101f0020,0x1f01f02102100203,0x1002002000000000,0x20020020006,0x8900057f00200000,0x778002002002000,0x75e00001f00201f0,0x2102100200200000,0x2702002002000002]),l2C 107 6 1 [k32,w434,w433,k35,k546,k291] 0x779,l2C 111 8 0 (w399::k257::w395::k259::v28) (fromWords [0xc01e00c0020020,0xbc0090027480bc00,0x900c00c00c00c77a,0xc0500bc7770bc0,0x200205000200500,0x50020026d968c050,0x500c00c00c00c0,0xc00c77200c00200,0x200276d1be00e002,0x21be00200e00e0,0xc00c00c00c00200,0xc0bc0021be002002,0x6860020bc0500021,0xbe00200273a00205,0x20020db019002,0x76b0db01900c00c0,0xc00c67000c0bc0d,0xb7690bc0500db765,0x501be0020db0020,0x20027631be01e01,0xe0db01e01e01e760,0x7580db00c00c00c0,0xc00c00c01e00c00,0xc00c0bc01e01e01e,0x7040bc05001e01e0,0x1e01e6c401e0501b,0xe01e01e01e0021be]),l2C 79 5 0 (w613::w181::v36) (fromWords [4097,0x10010010010,4294967306,0x60000010a603e1dc]),l2C 79 5 0 [k27,w181,w147,(l2Pl l2M8 3655427),k29,k30] 0x3e000000000000,l2C 79 5 0 [k27,w182,w147,k30] (fromWords [0x10010010010000,0x100100100100100,0x100100103e001001]),l2C 79 5 0 (k27::w182::v10) (fromWords [0x3e03e00100000,0x100100000103e001]),l2C 15 3 1 [w5,w272,w4,w3] 0x0,l2C 79 5 0 [k27,w181,w147,k29,k30,(l2Pl l2M8 404080387)] 0x3e000000000000000,l2C 79 5 0 [k27,w181,w147,w185,k30] (fromWords [4064224,4294967296,0x1001001001000001]),l2C 79 5 0 [k27,w181,w147,k29,k30,w215] 0x3e000000000000000,l2C 79 5 0 (k27::w181::v11) (fromWords [62,0x3e0000000000000,0x100100100100000,0x1000001001000001]),l2C 79 6 0 (k27::w181::v36) (fromWords [0x100103e00100,0x178400103e780000,0x78300003e0010010,0x100100178203e00,0x74b78178003e001,0x177f77e0010010,0x3e00100000077d00,0x10010010016a6,0x103e0010010010,0x3e00100100100100,0x100100100177c001]),l2C 79 6 1 (k27::w181::v36) 0x785,l2C 103 5 0 ((l2Key l2M5 115552)::w525::v53) (fromWords [0x3f00000015,0x3000000000000000]),l2C 71 4 0 [w617,w387,w362,w462] 0x0,l2C 71 4 1 [w617,w387,w362,w462] 0x788,l2C 71 4 0 [w618,w387,w362,w462] 0x1001000000000000,l2C 71 4 1 [w618,w387,w362,w462] 0x78a,l2C 103 5 0 (w619::w525::v12) (fromWords [3,0x30000030000000,0x1a01a00000003f00,0x303f00003f018018])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB28 : Array L2Cell := #[l2C 103 5 0 (w619::w525::v53) 0x1800000001a00001a000,l2C 70 3 0 [(l2Pl l2M67 262656),w264,w263] 0x0,l2C 70 3 0 [w265,(l2Key l2M67 263168),w262] 0x0,l2C 70 4 0 [w265,w264,w263,w262] (fromWords [0x78f00000000,0x78e000000000]),l2C 70 4 1 [w265,w264,w263,w262] 0x790,l2C 103 5 0 [w525,w378,w421,k18,k550] (fromWords [0x7407400,63,0x403f03f0040040,0x479100100105,0x2003000000000004]),l2C 71 4 1 [w387,w362,w462,(l2Pl l2M13 134612737)] 0x791,l2C 71 4 0 [w387,w623,w362,w462] 0x0,l2C 71 4 1 [w387,w623,w362,w462] 0x794,l2C 103 5 0 [w525,w378,k17,(l2Key l2M5 134320960),k18,k550] 0x1a00403f004000000,l2C 103 6 0 (w525::v53) (fromWords [6657,0xa01a0006a6001000,0x6a60010006a60016,0xa66a600179600403,0xf00000403f000795,0x40007930040016,0xa60046a66a66a679,0x2001000000018000,0x78d78c00000078b0,0x7890016a600,0x1004787000004]),l2C 103 6 1 (w525::v53) 0x797,l2C 107 5 0 [w534,w433,k35,k36,w480] (fromWords [570802176,0x5c00003f03f0,0x5c05c05c00400001,0xf05c00005c004004]),l2C 107 5 1 [w534,w433,k35,k36,w480] 0x799,l2C 111 7 0 (k257::w396::w395::v50) (fromWords [0x4004000004,0x1c00000001c0150,90201654272,0x400700b00000b00b,0xb00b00b0040,0xb06700b00000000,0x400400b00b,0xb06700b00b09e7,0x9a09e00001f09e01,0xf00b09e03709e037]),l2C 111 7 0 (k257::w625::v60) (fromWords [0x40040000042a4,0x2a400b00b00000b0,0xb00b00400b06700,0x6700000400400b,0xb06700b01c0670,0x1c01506700001,0x500700400400700b,0x6700b00b1720001,0x7200000b17213e17,0x213e17200b00b00b]),l2C 15 3 1 [w5,w4,w3,(l2Pl l2M60 4046851)] 0x0,l2C 111 6 0 (k257::w396::w395::w454::v29) 0x1c000000000018,l2C 111 6 0 [k257,w396,w395,k259,k260,k261,w627] 0x1500000b000000000,l2C 111 7 0 (k257::w396::v58) (fromWords [65872,0x101500700101c00,0x79f01c00700779e,0x70670070010010,0x100400400b00400,0xb007007007004000,0x79d03e0010,0x103e00700700700,0x70676a800700703f,0x400403f02c6a60,0x2c00101802c01802,0xc00702c02c0e402c]),l2C 111 6 0 [k257,w628,w395,k259,k260,k261,w605] 0x700000000003f01c,l2C 111 7 0 (k257::w628::v60) (fromWords [0x2a32a30070070,0x700100100100,0x4007007007004000,0x677a106703e0010,0x103e00700700700,0x70676a800703f004,0x403f01c0670000,0x1c01500100101500,0x706700b00400400b,0x70070ff0000ff0,0x10070ff0ff0ff1d,0xe0ff0ff007007007]),l2C 111 6 0 [w396,w395,k259,k260,w420,k261,w605] (fromWords [8611954689,0x50000002852c7000]),l2C 107 5 1 [w434,w433,k35,w579,k36,w604] 0x0,l2C 107 5 1 [w434,w534,w433,k35,w604,k291] 0x0,l2C 111 7 0 [k257,w396,w395,k259,k260,k261,w605] (fromWords [0x6701c00001500,0x1501c7a5000007,0x79f00701c01c01c0,0x6b900b00,0xb00b01c000,0,0x75c00001c01c01,0xc06701c01c01c000,0x7a47a10000000000,0x20db00201c01c0d,0xb7a30db0db1070db]),l2C 111 7 0 (w629::k257::v60) (fromWords [0x1c01c01c00,0,1835456,0x6701c06700006700,0x6700001c01c01c,0x1a578b1a50001a51,0xa523b1a523b1a501,0xe01c01c01c01c01c,0x1c0670150670000,0x1500706700000700,0xb06700000b01c01c]),l2C 109 5 0 [w450,w504,(l2Pl l2M18 305808801),k76,k77] (fromWords [16,0x100000010010000,0x10000000000423a]),l2C 109 5 0 [w450,w504,k76,k77,w631] (fromWords [66,0x7f00100100000000,0x7f07f07f000000]),l2C 109 6 0 [w450,w504,w600,k76,k77] (fromWords [268435472,0x400100100400100,0x10040040040047a9,0x40220220220220,0x2202202202202202,0x201a01a01a000000,268435456,0x10040040040047a,0x8004022022022022]),l2C 109 6 1 [w450,w504,w600,k76,k77] 0x7aa,l2C 109 6 0 [w450,k75,w600,k76,k77] (fromWords [65552,0x100100100100100,0x100100101a01a01a,0x1a0040040040040,0x1a01a01a01a01a01,0xa01a02201a000000,268501008,0x100400400400401,0xa01a01a01a01a01a])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB29 : Array L2Cell := #[l2C 109 6 1 [w450,k75,w600,k76,k77] 0x7ac,l2C 47 5 0 [k39,w57,w632,k41,k42] (fromWords [0x5c00005c05c0000,0x5c00000000005c00,0x5c000002183]),l2C 47 5 1 [k39,w57,w632,k41,k42] 0x7ae,l2C 111 7 0 (k257::w396::w633::v13) (fromWords [0x11312600111300,0x7126007126113007,0x70070077af0071,0x1311300b00b11312,0x600b00b00b00b001,0xb12600700700b1,0x1300000011312600,0x1001126007007007,0x700700700b00b0,0xb00b11312512512,0x56a6113126125125,0x1250011260070070,0x700700b00b00b00,0xb12500b12515b135]),l2C 47 5 0 [k39,w57,w45,k108,k42] (fromWords [0x5c00005c05c0000,0x5c00000000005c00,0x5c000002183]),l2C 47 5 1 [k39,w57,w45,k108,k42] 0x7b1,l2C 111 7 0 [k257,w396,w395,w634,k260,k261] (fromWords [0x11412800111400,0x7128007128114007,0x70070077b20071,0x1411400b00b11412,0x800b00b00b00b001,0xb12800700700b1,0x1400000011412800,0x1001128007007007,0x700700700b00b0,0xb00b11412712712,0x76a6114128127127,0x1270011280070070,0x700700b00b00b00,0xb12700b12715c135]),l2C 47 5 0 [k39,w57,w45,k41,w389] (fromWords [0x5c05c00005c00,8579]),l2C 47 5 1 [k39,w57,w45,k41,w389] 0x7b4,l2C 111 7 0 (k257::w396::w395::v17) (fromWords [14,0x60000000e60e5004,0x40e50e60040e50,0x40047b50040e60e,0x600b00b00b7b50e6,0x150150150e500b0,0xb00b00b0e50e600,0xe6000000000,0xe50040040040,0x40e500b00b00b00,0xb0e60300300307b5,0xe60300300300300,0xe50300300e500b00,0xb00b00b03002417e]),l2C 109 5 0 [w450,w449,k75,k76,k77,w550] 0x124000000022000,l2C 109 5 0 (w450::w449::v33) (fromWords [4673,0x2400100100100107,0xf07f00107f000000]),l2C 109 6 0 [w450,w449,k75,k76,k77] (fromWords [0x1001001001124,0x10010011240010,0x10011240010017b,0x8001124022022022,0x220220010221240,0x2202202202200102,0x21240000007b7000,0x10010010011240,0x100100100100165,0x6124022022022022]),l2C 109 6 1 [w450,w449,k75,k76,k77] 0x7b9,l2C 109 5 0 [w450,w504,w448,k647,k77] (fromWords [16,0x110000100000010,0x100001001152152]),l2C 109 5 0 [w450,w504,k75,k647,k77,w550] 0x152000000022000,l2C 109 5 0 [w450,w504,k647,k77,k106] (fromWords [5409,0x5200100100100107,0xf00107f07f000000]),l2C 109 6 0 [w450,w504,k75,k647,k77] (fromWords [0x1001001001152,0x10010011520010,0x2202200100100115,0x20010017bd001152,0x220220220221520,0x2202202202200102,0x21520000007bc000,0x10010010011520,0x10010010010017b,0xb152022022022022]),l2C 109 6 1 [w450,w504,k75,k647,k77] 0x7be,l2C 111 6 0 [w396,w395,k259,k260,w420,k261,w636] 0x15000000299000000,l2C 111 6 0 [k257,w396,k259,k260,w425,k261,w636] 0x1c05c0150e5000223000,l2C 47 5 1 [k39,w57,w45,w56,k42] 0x42c,l2C 100 3 1 [(l2Pl l2M76 33686528),(l2Key l2M76 50335744),(l2Pl l2M76 167908352),(l2Pl l2M76 184554496)] 0x0,l2C 111 7 0 [k257,w396,w395,k259,k260,k261,w636] (fromWords [176,0x1c05c01500001501,0xc7c305c05c007007,0x5c0047c200701c0,0x1c01c00401c01c01,0xc00b01c01c00b00b,0x7c100b7b500b00b0,0x400b05c06700005,0xc01c00000400400b,0x1370191370190,0x1c01c01c13779a13,0x77c000b1372740bd]),l2C 111 7 0 (k257::w396::w395::v37) (fromWords [0x10ab0010ab00,0x70070ab0070010ab,0x1c01c01c00411e0,0x411e0ab00111e00,0x10010010040ab007,0x70070070070070,43776,0x10010ab007007007,0x700700711e0040,0x411e02302302302,0x30ab023023023001,0xab0070070070070,0x2300711e02302302,0x302311e023035135]),l2C 109 5 0 (w450::w504::(l2Pl l2M18 36848929)::v33) 0xfa000,l2C 109 5 0 [w450,w504,k76,w642,k77,k106] 0x1000000000,l2C 109 5 0 [w450,w504,k76,k77,w503] (fromWords [16777217,0x10000000000000,102,0x9000000000000000]),l2C 109 5 0 [w450,w504,k76,w643,k77] (fromWords [0x1a01a0000000010,0x100000000000000,0]),l2C 109 5 0 (w450::w504::v38) (fromWords [116,0x7400000000007f0,0x7f07f07f00000,0x107f00000007f000]),l2C 109 4 0 [w450,w644,k106,k365] (fromWords [4416602375,0x4074000000000000]),l2C 109 5 0 (w450::k76::v38) (fromWords [0x74074000000,0x10010010010,0x10010000017cb07,0xf07f000669001000])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB30 : Array L2Cell := #[l2C 109 5 0 (w450::w504::k76::v38) 0x100100000000000107f,l2C 109 5 0 [w450,w504,k76,k77,(l2Pl l2M18 438441217),k106] 0x1a07f00007f000,l2C 109 5 0 [w450,w504,k76,w647,k77] (fromWords [436314112,0x100107f0000,0x7f07f07f00007,0xf00000000000007f]),l2C 109 5 0 [w450,w504,k76,k106,k365] (fromWords [0x101a00101a01a0fa,0xfa0000010010010,4296016128,0x7cb000000001000]),l2C 109 5 0 [w450,w504,k621,k76,k106] (fromWords [268504992,0x10010fa00000000,0x1001001000000000]),l2C 109 5 0 (w450::w504::w649::v33) 0x1a0fa000001000,l2C 109 6 0 (w450::w504::v33) (fromWords [436314138,0x7d20010010000010,0x10fa7d10010007d,0xfa0007cf07f000,0x7a907f0fa07f7ce0,0x7f0017bd07f7b87c,0xd7cc7ca07f0007c9,0x7c80000fa0,0xfa0010007c,0x700107f0007c607f]),l2C 109 6 1 (w450::w504::v33) 0x7d3,l2C 109 5 1 (w516::w504::v33) 0x6e0,l2C 111 7 0 (k257::w396::w395::k259::v29) (fromWords [0x701c0010150010,0x1501c0ab00101c00,0x70ab0010ab01c01c,0x1c01c01c01c0070,0x701c01c00400b00,0x400b01c11e00401c,0x10010010040070,0x711e7af00700400,0x700006779f06701c,7516651632,0x7d500779e00702,0x301902301901c01c,0x2302301c0236a60,0x1c02300100702302,0x30070230230350bd]),l2C 111 7 0 [w650,k257,w396,w395,k260,k261] (fromWords [0x1c01c01c01c01,0xc01c01c01c238001,0x2800010010010042,0x3801c01c01c01c23,0x8001001238280004,0x42800070070070,0x700700701c01c01,0xc01c01c01c2381ba,0x1ba1ba0012382801,0xba1ba1ba1ba2801b,0xa2960bd007007007,0x701c01c0072380,0x700723800700700,0x7007007004007007]),l2C 111 7 0 [k257,w396,w395,k259,k260,w651] (fromWords [0x1c00701c01c01,0xc01c01c007241007,0x24101c01c01c01c2,0x4100128800100100,0x1004241007007007,0x70070070040070,0x1c01c01c01c24100,0x1001241007007007,0x70070072880040,0x428801c01c01c01,0xc01c01c2411c11c1,0x1c10012410070070,0x70072881c11c11c,0x11c12881c12a00bd]),l2C 111 8 0 (k257::v60) (fromWords [0x1c01578601c0,0x701500101501c7d,0x80077d77d67d47c5,0x1c01c00b7c401c0,0x157bf00b7ba78678,0x67b60150077b300b,0x7b00047ad7ab0070,0x1c7a77a601c01578,0x67860150077a26e2,0x7a06aa00700b79c7,0x9b00b01c01901901,0x979801c015019019,0x197860150070190,0x1900700b01901901,0x901900b01901e019]),l2C 111 6 0 (w399::w396::w411::v51) 0x15000000000022,l2C 111 6 0 [w399,w396,w395,k259,k260,w652,k261] 0x1c000007000000000,l2C 111 7 0 (w399::w396::w395::v50) (fromWords [131104,0x200301c00200201,0xc0150007db015007,0x300300700b0020,0xb00b7da00b00b00,0xb00300b06700b05c,0x200205c0000000,0x46103f00300303,0xf00b00b00b00b067,0x63800b00b0370020,0x3763603703702203,0x702203700b09e09e]),l2C 111 6 0 [w399,w625,w395,k259,k260,w581,k261] 0x3f00b000000015,l2C 111 7 0 (w399::w625::v60) (fromWords [0x20020020032,0xa42a400b00b00000,0xb00b00b00300b05c,0x200205c0000677,0xdd06703f00300303,0xf00b00b00b00b067,0x63800b01c0020020,0x1c01506700001500,0x700300300700b067,0xb00b13e00213e0,0x13e13e00b13e17,0x217201900b00b00b]),l2C 103 5 1 [w525,w378,k17,w524,k18] 0x6bd,l2C 111 7 0 (w399::w396::v58) (fromWords [352321557,0x700001c0000000,0x1c00700700000706,0x7007003003000003,0x300b00300b0070,0x700700300000000,0x7007007067,0x70070030030e40,0xe47df01a0e401,0xa0070e402c02c02c]),l2C 111 7 0 (w399::w628::v60) (fromWords [0x2a32a3007007000,0x70030030000030,0x700700700306700,0x67000007007067,0x700300301c0670,0x1c01506700001,0x500706700b003003,0xb0070070070190,0x70071de0001de00,0x71de0ff0ff0ff]),l2C 111 6 0 [w396,w395,k259,k260,w581,k261,w532] (fromWords [4324327425,0xc0000f200000018a]),l2C 103 5 1 [w380,w378,k17,w580,k18,w603] 0x0,l2C 110 5 1 [w430,k89,w428,k91,w537,k92] 0x1f,l2C 103 5 1 [w380,w525,w378,w580,k18,k283] 0x0,l2C 111 7 0 [w399,w396,w395,k259,k260,w581,k261] (fromWords [0x1c00000001c00,0x700000072d000007,0x70157e50670,0x1501500000000000,0xb7db00b,0x150150150000000,0x7e40007e301,0x5015015067015015,0x150000007dd0001,0x157e200111500101,0x50151151150c70c7]),l2C 111 7 0 (w399::w653::v60) (fromWords [0x15015015000000,6750208,0x1501506701506700,0x6700001c067000,0x1c0150670070670,0x700b06700000,0xb0150151fc000015,0x150151fc7091fc1,0xfc1fd1fd1fd01901,0x9015015015015015]),l2C 79 5 0 [w149,w181,w654,k29,k30] (fromWords [0x3e03e00003e03e0,15872,0x3e00000118e]),l2C 79 5 1 [w149,w181,w654,k29,k30] 0x7e8,l2C 111 7 0 (w399::w396::w633::v13) (fromWords [0x11312600211300,0x7126007126113007,0x70070070020071,0x1311300b00b11312,0x600b00b00b00b7e9,0xb12600700700b1,0x1300200211312600,0x126007007007,0x700b00b00b00b0,0xb00b11315b15b15,0xb00211312615b15b,0x15b6361260070070,0x700715b00700b00,0xb00b00b12512513f]),l2C 111 7 0 [w399,w396,w395,w634,k260,k261] (fromWords [0x11412800211400,0x7128007128114007,0x70070070020071,0x1411400b00b11412,0x800b00b00b00b539,0xb12800700700b1,0x1400200211412800,0x128007007007,0x700b00b00b00b0,0xb00b11415c15c15,0xc00211412815c15c,0x15c6361280070070,0x700715c00700b00,0xb00b00b12712713f]),l2C 111 7 0 (w399::w396::w395::v17) (fromWords [0xe60020020e60e,0x50030030e50e6002,0xe50020020020030,0xe60e600b00b00b00,0x20e60150150150e5,0xb00b00b00b0e50,0xe60020020e600000,0xe5003003,0xe500b00b00b00b0,0xb00b0e602402402,0x40020e6024024024,0x240e50240240240,0x240e500b00b00b00,0xb02400b030030171])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB31 : Array L2Cell := #[l2C 110 5 1 (w408::w406::v24) 0x723,l2C 111 7 0 (w399::w396::w395::v51) (fromWords [0x1c00200201c0070,0x30030070e601500,0x20e600b0150e5015,0x30150020020020,0x30e600b0020e601,0x5015015015015015,0xb00b0150150e50,0xb53900b00300b0e,0x50000677db067015,5637865648,0x7ed00b7da00b02,0x400202401e02401e,0x150150240240150,0x2463601502402400,0xb02402400b030106]),l2C 111 7 0 (w399::w396::w655::v13) (fromWords [0x20001501520001,0x5015015015200002,0x2530020020020032,0x20000b00b20001,0x501500b25300b00b,0xb00b00300b2532,0x200220001501,0x5015015253003003,0x25300b00b00b00b0,0xb00b2001ff1ff1f,0xf002200015015015,0x150150152531ff1,0xff1ff1ff25300b00,0xb00b00b271271106]),l2C 111 7 0 [w399,w396,w395,k259,w656,k261] (fromWords [0x20201501520201,0x501501501501500b,0x152020022570020,0x200200320220200,0xb00b20225700b00b,0xb00b00300b2572,0x200200220201501,0x5015015257003003,0x25700b00b00b00b0,0xb00b20220120120,0x1002202015015015,0x150150152572012,0x120120125700b00,0xb00b00b272272106]),l2C 79 5 0 [w149,w181,w147,k29,k48] (fromWords [0x3e03e03e00,4494]),l2C 79 5 1 [w149,w181,w147,k29,k48] 0x7f1,l2C 111 7 0 (w399::w396::w395::v37) (fromWords [0xab0000ab007007,0xab0077f20ab01c0,0x1c01c00311e00311,0xe0ab00311e003003,0x7f20030ab0070070,0x700700700700000,0xab000000,0xab0070070070071,0x1e00300300300311,0xe0350350350350ab,0x350350357f20ab0,0x700700700711e03,0x503511e02302313f]),l2C 79 5 0 [w149,w181,k29,w185,k30] (fromWords [0x3e03e00003e00,4494]),l2C 79 5 1 [w149,w181,k29,w185,k30] 0x7f4,l2C 111 6 0 [w399,w396,w395,k260,w540,k261,k262] 0x1c01c03e11e242000000,l2C 111 7 0 [w399,w396,w395,k259,k260,w540,k261] (fromWords [448,0x3e00001c01577500,0x7015007015015015,0x70077f60077f20,0x1501503e03e00b00,0xb03e0037f500b015,0x150150030070070,0x700303e06700003,0xe015000007000003,0x314b77314b01e1,0x4b01e01501501514,0xb7df00714b25a106]),l2C 111 8 0 (w399::v60) (fromWords [0x1c01575801c0,0x70157f701501c6d,0x30077417587587f3,0x1c01c00b00201c0,0x157f000b7ef7ee68,0x67ec0150077eb00b,0x7ea00373a6460070,0x1c75875801c0157e,0x77e60150077e17e0,0x700b7de7257dc6,0x3a00b01c01e01e01,0xe75801c01501e01e,0x1e71601500701e0,0x1e01e01e00700b01,0xe01e00b019019019]),l2C 111 6 0 (w399::w396::w398::v51) 0x1502202000e037000022,l2C 103 5 1 [w380,w525,w378,k17,w575,k18] 0x18,l2C 111 7 0 (w399::w396::w395::w398::v13) (fromWords [0x20020020040,0x1c02200201c01502,0x27fa015007022004,0x700b00200b00b7,0xf900b00b00b00400,0xb01900b038002002,0x380200000000200,0x4f00400404f00e00,0xb17e01e00b00b00b,0xe00b00e00e00b0,0x6763800b00e00b03,0x7002037717037037,0x40370220370220,0x1e00b03701e00b03,0x700b00b00b019171]),l2C 79 5 0 [w149,w181,w147,k565,k48] (fromWords [1,0x10010000000130,0x1300000000000000,0x1001000000001001]),l2C 79 5 1 [w149,w181,w147,k565,k48] 0x7fc,l2C 111 7 0 [w399,w396,w395,k259,w536,k260,k261] (fromWords [0x1a015001015007,0x101c01a00001c0,0x70077590077fd01,0x9007001001001004,0x1a01a00b00b01a0,0x400b00700700700,0x4000000001001005,0x701e0070050070,0x500506700500700,0x40040e47590e4001,0x1a0e401a01e0070,0xe401e0070070070e,0x40070e400401913f]),l2C 69 3 1 [(l2Key l2M1 16640),w139,w138,k4] 0x0,l2C 103 5 0 [w525,w378,k528,k18,k283] (fromWords [0x3e03e01a01a0010,0x100000000000000,0x1001000000000000]),l2C 103 5 1 [w380,w525,w378,k528,k18,k283] 0x800,l2C 111 7 0 (w399::w396::w395::k259::v15) (fromWords [1,0xc00100001c007001,0x172d0010070010,0x701580101901501,0x50010010017d4001,0x100100b00b0017,0xfa00b01501501563,0xc0010010017e4000,0x76600901501e0150,0x901500900906700,0x90150090010017ff,0x2c711575a2c70,0x111500111501e01,0xe01501511501e015,0x150150152991150,0x111500111529928,0x5115630285019106]),l2C 71 4 0 [w387,w362,w659,k56] (fromWords [0x100100000000,4097]),l2C 71 4 1 [w387,w362,w659,k56] 0x803,l2C 111 6 0 [w399,w396,k259,k260,w425,k261,k572] 0xf0000242c8000001,l2C 103 5 1 [w380,w525,w378,k17,k550,k283] 0x6a6,l2C 111 7 0 [w399,w396,w395,k259,k260,k261,k572] (fromWords [0x1901c0000150,0x1501c80600000,0x700000701c01c01c,0x6c57d400200b0020,0xb01c00200200280,0x5002002002000002,0xc01c01e01c00c0,0x1c00c00c06700c01,0xc000000000000002,0x20fa1078041070,0x1e01e01c01c10701,0xe01c01c01c01c2c8,0x1070002c83101076,0xa61076c510731030,0xf10700230f01909d]),l2C 111 7 0 (w399::k257::w396::w395::v50) (fromWords [224,0x6700b26f00b03703,0x709e00430d03700b]),l2C 111 7 0 (w399::k257::w625::v55) (fromWords [0x2002002004,0x200b00b00b7ff0,0xb00b00b00400b00,0xc00200200c009067,0x90050040040,0x500b06705c17200,0x21720001727ff172,0x3f17200417200b0,0xb00b00b00b17263,0x800b13e17e00b30c,0xb00b00b00b0da0,0xda13e17213e17200,0xb00b17213e00213e,0x13e13e00413e0,0xb00b13e00b17100,0xb37700b00b00b378]),l2C 111 7 0 (w399::k257::w396::v58) (fromWords [80,0x6700737902c00700,0x30e402c23c00702c]),l2C 111 7 0 (w399::k257::w628::v55) (fromWords [68836945927,0x75b0070010010010,0x400700700700400,0xc06700000c009001,0x100900706700e0,0x400400e2c400713,0xf0ff007007007149,0x71490ff0000ff0,0x10070070ff0070f,0xf0ff0040ff135007,0x2840070070072c50,0xff0ff0ff0ff00700,0x70ff0001de75b1de,0x3e1de0011de0070,0x70070070071de6a,0x800703f1de0041de]),l2C 79 5 0 [w149,w181,w660,k29,k30] (fromWords [256,0x1000001001001001,268435456,0x30e00100100,0x30e000000001001])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB32 : Array L2Cell := #[l2C 79 5 1 [w149,w181,w660,k29,k30] 0x80c,l2C 111 7 0 [w399,k257,w396,w395,k259,k260,w581,k261] (fromWords [0x700906701527,0x80d1150c737a001]),l2C 111 7 0 (w399::k257::w653::v55) (fromWords [68736253953,0x150150150000010,0x100100000c06700,0xc015067005001,0x100500e0670000,0xe1fd0000150151f,0xd0151fd0011fd1fd,0x1fd0c60152c30,0x150150151fe1fd1f,0xd0150151fc000015,0x151fc0151fc1fc0,0x11fc1fc00010601,0x530b015015015283]),l2C 47 5 1 [k39,w57,w45,k442,k42] 0x6f8,l2C 111 7 0 [w399,k257,w396,w395,k259,k260,k261,w605] (fromWords [0xb00c06701c37,0xb0021070db252810]),l2C 111 7 0 (w629::w399::v59) (fromWords [0x1c01c01c000,0x20020000020020,0x200000201c01c1a,0x501c1a50001a5000,0x1a51a50021a51a51,0xa501c01c0bd01c00,0xc01c01c01c00c01c,0x1c23b01c23b0002,0x3b23b00023b23b00,0x209d01c00c01c01c,0x1c00c01c0670090,0x6700000900506700,0x500e00200200e]),l2C 111 7 0 (w399::k257::w396::w633::v13) (fromWords [112,0x700200700b00b00,0x100b00700b05b002,0x205b0560010010,0x5600500700700500,0xe00b00b00e113125,0x21131261250011,0x2600700700700700,0xb00b00b00b00b125,0xb15b13515b1251,0x5b12512512512512,0x511315b002113126,0x15b0011260070070,0x700700715b00700,0xb00b00b00b12513f]),l2C 111 7 0 [w399,k257,w396,w395,w634,k260,k261] (fromWords [112,0x700200700b00b00,0x100b00700b025002,0x202507b0010010,0x7b00500700700500,0xe00b00b00e114127,0x21141281270011,0x2800700700700700,0xb00b00b00b00b127,0xb15c13515c1271,0x5c12712712712712,0x711415c002114128,0x15c0011280070070,0x700700715c00700,0xb00b00b00b12713f]),l2C 111 6 0 (w399::w396::w395::k259::v16) 0xe5001024031000285,l2C 111 7 0 (w399::k257::w396::w395::v17) (fromWords [131104,0x200400b00201501,0x500b00b00f002002,0xf0310000000310,0xa00400400a00e00,0xb00b00e0e6030002,0xe60000308150300,0xe50300040e500b00,0xb00b00b02417e024,0x300240300300300,0x300300e60240020e,0x60000240000240e5,0x240040240040240,0xe500b00b00b00b00,0xb02463200b030171]),l2C 111 7 0 (w399::k257::w396::w395::v51) (fromWords [0x1500b00103106,0x7000031009000000,0x900e7ff00000e6,0x430197fa01901503,0x63c01500b0307f9,0xb02403000001e0,0x1e01502471701,0x500100b02463000b]),l2C 111 6 0 [k257,w396,w395,k259,k260,k262,w507] 0x200011e02302d0000f2,l2C 111 7 0 (w399::k257::w396::w395::v37) (fromWords [458768,0x1c01c00100100100,0x400700702d000000,0x2d0110010010110,0x500700700501000,0x4004010000023000,0x230ab0230010ab0,0x700700700700702,0x37fd00711e023003,0x2300402311e0351,0x3503502303502302,0x3023023023000035,0x8180350ab0350010,0xab00700700700711,0xe03500411e02313f]),l2C 69 3 1 [w139,w138,(l2Key l2M1 134218752),k4] 0x0,l2C 111 7 0 (w399::k257::w396::w395::k259::v29) (fromWords [0x1c00700202d06,0x700002d00c000000,0xc00575b0000050,0x1900001901c02,0x36c501c007023759,0x700203502381a0,0x1e6c701e01c03575,0xd01c0070356c6007]),l2C 109 5 0 [w450,k75,w644,k77,k365] (fromWords [65552,0x2202200000000100,68736254068,0x10740740010010,0x17cb00000000,68736258048]),l2C 109 5 1 [w450,k75,w644,k77,k365] 0x81c,l2C 109 5 1 [w450,w504,k76,k106,k365] 0x7d0,l2C 111 7 0 (w399::k257::w396::w395::v56) (fromWords [0x81e81d0000,0x6700006700c76a00,0x972c000019000019,0x1c8060158010020,0xb40ae00001e00001,0xe01c75f01571b001]),l2C 111 8 0 (w399::k257::v60) (fromWords [0x1c01581f01c00701,0x500101501c6d3007,0x74181b7d481901c0,0x1c00b00201c0157b,0xf00b7ba817686816,0x1500781400b8130,0x47ad64600701c00,0xc06781281176b01c,0xc01500906780f8,0xe72e01500900700,0x506780b80a6cc007,0x500b00e0678098,0x863b00b00e01c01,0xc01901901980701c,0x1c0150150190190,0x1980201501500700,0x70190190197fe007,0x700b00b01972a0,0x190190197fb01900,0xb00b01901e019019,0x1e01901e0190190,0x1901901901901901,0xc01c01e01e01e760,0x1c01c01501501e0,0x1e01e71c01501500,0x700701e6f401e01e,0x1e6c801e0070070,0xb00b01e01e01e63,0x300b00b019019019]),l2C 107 6 0 (k32::w662::v19) (fromWords [0x1dd0020021dd1,0x3d00400413d1dd00,0x213d002002002004,0x1dd1dd0220221dd0,0x2202202202213d02,0x202213d02201f022,0x1dd01f01f1dd01f0,0x1f01f01f13d01f01,0xf01f01f00401f13d]),l2C 107 6 1 (k32::w662::v19) 0x821,l2C 47 5 0 (w47::k344::v35) (fromWords [8004685824,131072,0x200200200200,0x2002002002000002]),l2C 47 5 1 (w47::k344::v35) 0x823,l2C 79 5 0 (w149::k427::v11) (fromWords [6678962176,268501008,0x100100100100100,0x1000001000000]),l2C 79 5 1 (w149::k427::v11) 0x825,l2C 111 7 0 (w399::k570::w395::v56) (fromWords [4192,0x9d09d09d09d10609,0xd09d10600100113f,0x113f09d09d09d0,0x182600217100217,0x109d002106106106,0x28240020020010,0x20ae0190ae01909,0xd0ae1060ae0ae0ae,0x20ae01c0ae0b40,0x1e0b401e09d0b410,0x60b40b40b40010b4]),l2C 111 8 0 (w399::k570::v55) (fromWords [0x9d10682709d1,0x3f10600110609d6c,0xa13f6ca6ca7d46ca,0x9d09d17100209d1,0x682217182282268,0x682210613f6ca171,0x6ca0047ad64613f0,0x9d01901909d10601,0x901910613f019019,0x13f1710190190190,0x1982201917101901,0xe01909d01e01e09d,0x10601e01e10613f0,0x1e01e01e01e6ca01,0xe13f17101e01e171]),l2C 107 6 0 (k507::w434::v19) (fromWords [0x1830020021831,0x8f00400418f18300,0x218f002002002004,0x1831830220221830,0x2202202202218f02,0x202218f02201f022,0x18301f01f18301f0,0x1f01f01f18f01f01,0xf01f01f00401f18f]),l2C 107 6 1 (k507::w434::v19) 0x829,l2C 47 5 0 (w666::k39::v35) (fromWords [6494367744,131072,0x200200200200,0x2002002002000002]),l2C 47 5 1 (w666::k39::v35) 0x82b]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB33 : Array L2Cell := #[l2C 79 5 0 (w613::k27::v11) (fromWords [7987904512,268501008,0x100100100100100,0x1000001000000]),l2C 79 5 1 (w613::k27::v11) 0x82d,l2C 111 7 0 (w667::k257::w395::v56) (fromWords [3168,0xbd0bd0bd0bd0c60b,0xd0bd0c6001001135,0x11350bd0bd0bd0,0x182e00217e00217,0xe0bd0020c60c60c6,0x282c0020020010,0x20ae0190ae0190b,0xd0ae0c60ae0ae0ae,0x20ae0b401c0b40,0x1e0b401e0bd0b40c,0x60b40b40b40010b4]),l2C 111 8 0 (w667::v59) (fromWords [0xbd0c682f0bd1,0x350c60010c60bd6a,0xd1356ad6ad7d46ad,0xbd0bd17e0020bd0,0xc682a17e82a82a68,0x682a0c61356ad17e,0x6ad0047ad6461350,0xbd0190190bd0c601,0x90190c6135019019,0x13517e0190190190,0x1982a01917e01901,0xe0190bd01e01e0bd,0xc601e01e0c61350,0x1e01e01e01e6ad01,0xe13517e01e01e17e]),l2C 103 5 1 (w380::w510::w410::v27) 0x664,l2C 111 7 0 (w399::k257::w398::v50) (fromWords [0x40040000040380,0x3802000000,0x2004f00400404f,0x220000220000220,0x403717209e83101,0xf09e01f00b00b00b,0x9e09e0370000370,0x3703700403702,0x230d022037037037]),l2C 103 5 0 [w380,w510,k17,k588,k550] (fromWords [4195328,0]),l2C 103 6 0 (w380::w510::v27) (fromWords [26,0x1a01a0000010000,0x100066400100066,0x4001000004012000,0x40040000040040,0x400400100466,0x4664664001000000,0x8330000,0x67000000100066,0x4001004000000004]),l2C 103 6 1 (w380::w510::v27) 0x834,l2C 103 5 0 [w380,k15,k17,w575,k18,w538] 0x44000000000000,l2C 103 5 0 [w380,k17,(l2Pl l2M5 50467873),w575,k18] (fromWords [1089,0x2a00100000400107,0x4000000000001000]),l2C 103 5 0 [w380,k15,w575,k18,k283] (fromWords [0x44044004004000,0x740740010010,0x100000000100,4097]),l2C 39 3 1 [w673,k124,k126,(l2Pl l2M27 50823265)] 0x0,l2C 103 6 0 [w380,k15,k17,w575,k18] (fromWords [0x8390010,0x4400100183804400,0x1004001001074001,0x16640740018370,0x104407407400104,0x4074000000836000,1088,0x100100164e04407,0x4001001001001074]),l2C 103 6 1 [w380,k15,k17,w575,k18] 0x83a,l2C 110 4 1 [w430,w406,k91,w488,k92] 0x0,l2C 46 4 0 [w675,w486,w674,w485] 0x2002000002,l2C 46 4 1 [w675,w486,w674,w485] 0x83d,l2C 111 6 0 [w399,k257,w398,k259,w424,k261,k573] 0x38000000022000000,l2C 105 4 0 [w602,w676,w514,k105] 0x4004000000000000,l2C 105 4 1 [w602,w676,w514,k105] 0x840,l2C 111 7 0 [w399,k257,w398,k259,k260,w424,k261] (fromWords [0x380000000380,0x4f00100084100104,0xf00104f02083f022,0x200200010010017,0x1f00183902200002,0x2020020020020022,0x220200200440220,0x104403066400003,0x83e030020075075,0x300300000370000,0x3702000000100100,0x100002283c000022]),l2C 103 5 0 (w380::k15::w677::v32) 0x44000004000,l2C 103 6 0 [w380,k15,w677,k17,k18] (fromWords [0x10440010440,0x400400400400100,0x1004001124001001,0x6641240440011240,0x100104400101204,0x4001001124000000,0x8430000440010010,0x4400400400400412,0x4001001001001124]),l2C 103 6 1 [w380,k15,w677,k17,k18] 0x844,l2C 111 7 0 [w399,k257,w398,k259,k260,k261,(l2Pl l2M46 438802243)] (fromWords [0x220380000200,0x2003800000404,0xf00404f038038038,0x40380380380220,0x3803802200002200,0x4021137021038038,0x1c21c21371370000,0x3700003703800000,0x4004004000022000]),l2C 103 5 1 [w380,k15,w575,k18,k283] 0x838,l2C 111 7 0 (w399::k257::w398::v56) (fromWords [0x2003803803803802,0x38038020001001,0x4f00104f0380380,0x3800171f00002200,0x22038000020020,0x2083f8470010010,0xae0190ae01903803,0x80380ae6640200ae,0x700c80ae0ae0000,0x376bf03703876202,0x72000100100165a]),l2C 111 8 0 (w399::k257::w398::v13) (fromWords [0x3802084803804f02,0x102003869c04f,0x69c69c7d469c0380,0x3802284603802002,0x284584283b02004f,0x2269c0047ad04f0,0x3801901901983503,0x802001901902004f,0x1901904f00e00e0,0xe01901901901901,0x9019038037763038,0x2003772102004f6,0x9c03769c69c69c65,0xb04f022037832037]),l2C 111 7 0 (w399::w395::w398::v50) (fromWords [0x200200200403800,0x2002038020000000,0x2004f00400404f0,0x5c02200205c00002,0x200002203f022004,0x3f03717e00b0020,0xb00b00b00b00000,0xb63809e00b037002,0x370000370370040,0x3702217102203702,0x203703703700b00b]),l2C 47 5 1 [w47,w45,w44,k41,k42,(l2Pl l2M10 52920547)] 0x21,l2C 103 5 1 [w380,w378,w510,w575,k18,k283] 0x0]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB34 : Array L2Cell := #[l2C 111 7 0 [w399,w395,w398,k259,k260,w424,k261] (fromWords [58720256,0x3804f00400072d,0x404f00404f0208,0x4c02202002000400,0x400484b004022000,0x200200200220200,0x2002200407584b00,0x1075001020075075,0x750300750300000,0x3700003702066200,0x4004004000022000]),l2C 107 6 0 [w680,k32,w434,k35,k36] (fromWords [0x210210210210,0x2102102102100427,0xf00427f15a00227f,0x200200200427f0,0x1201201201202102,0x102102100215a002,0x15a0120120120120,0x1201200201202102,0x1012012012012012]),l2C 107 6 1 [w680,k32,w434,k35,k36] 0x84e,l2C 107 6 0 [k32,w434,w433,k35,k648] (fromWords [0x210120210210,0x2102102101201201,0x2012021021021021,0x42980042980120,0x120120121bb00229,0x8002002002004298,0x210210210210021,0xbb0021bb01201201,0x2012012012002012]),l2C 107 6 1 [k32,w434,w433,k35,k648] 0x850,l2C 111 8 0 (w399::w395::w398::v13) (fromWords [0x3802042303804f02,0x6a002003885104f,0x84f6a04236a00380,0x3802242303802002,0x284d02004f022004,0x4f03800e00e00e4,0x2303802000e00e00,0xe00e02004f00e00e,0xe00e04f00e0190,0xe03803700203802,0x3764b02004f6a0,0x376a00036a065d0,0x4f02282203784a63,0xa03700e00e00e00e]),l2C 47 5 1 [w47,w45,w44,k41,k42,k530] 0x21,l2C 111 7 0 (w399::w395::w398::k259::v15) (fromWords [14336,0x100003804f001001,0x72d00104f00104f0,0x2000001902002000,0x1001001853001022,0x902000e0200,0x902000900902200,0x9020022001075000,0x107500100e0200,0x7500e02002002007,0x5020075075001075,0x191700010370000,0x3702066200100100,0x1661022000075000]),l2C 107 5 0 [k32,w434,k35,w480,w569] (fromWords [302063616,0x7f0210210,0x7f00007f07f00207,0xf0000020020d20d2]),l2C 107 6 0 [k32,w434,w433,k35,k36,w480] (fromWords [0x2202100003166,0xb031021000004012,0x40120210210210,0x485502102102102,0x2021021022000022,0x40220220020227,0x9900201f00201f02,0x1002002002004002]),l2C 107 6 1 [k32,w434,w433,k35,k36,w480] 0x856647,l2C 111 6 0 (w399::k257::w398::v54) 0x1db01107f0000001db,l2C 111 6 0 (w399::k257::w398::k259::v39) 0x38000022020030000000,l2C 111 7 0 (w399::k257::w398::v51) (fromWords [0x380000000380,0x4f00100104f02085,0x900e020020001001,0x185800100f0220,0xf00902017001,0x9020020020009020,0x90090200220220,0x2000902000a02200,0x100a030857031030,0x83e0190200300190,0x2003002002002003,0x100e129030030,0x7f90300000370000,0x3702064b00100100,0x165d022024000024]),l2C 103 5 1 [w380,k15,k17,w575,k18,w682] 0x1,l2C 111 7 0 [w399,k257,w398,k259,k260,k261,w636] (fromWords [918400,0x2102000002003800,0x2102104f04f021,0x404f0380380380,0x400c03801903800,0xc03800c00c02200c,0x3802285b0220040,0x2113702113701901,0x9038038137019038,0x380380381a11370,0x1a129c13700429,0xc00e0c837d137002,0x1370021371370210,0x3700203703800200,0x2002004002022002]),l2C 107 5 1 [k32,w433,k35,w455,k36,w480] 0x0,l2C 111 6 0 [w399,k257,w395,k260,w424,k261,k262] 0x2d0000001db0000ac,l2C 103 5 1 [w380,k15,w378,w575,k18,k283] 0x838,l2C 111 7 0 [w399,k257,w395,k259,k260,w424,k261] (fromWords [786432,0xc00500100072,0xd001005001005020,0x85f0220200200010,0x100185e00183907,0x585b075001170020,0x200200200200750,0x2004407500107500,0x107507503085d031,0x1290200300200200,0x3000107507503003,0x20020075030030,0x7fa03000001e0000,0x1e02066200100100,0x166807583c000075]),l2C 107 5 1 [k32,w434,w433,k35,w480,k291] 0x0,l2C 111 7 0 (w399::k257::w395::w398::v56) (fromWords [0x81e0000,0x2200002200c00000,0x985f00000e00000e,0x380000208590010,0x1900001903886,0x10200000700ae002]),l2C 111 8 0 (w399::k257::w395::w398::v13) (fromWords [0x3802086203804,0xf020001020038004,0x4f0040047d40040,0x3803800c02202202,0x285703800c020009,0x220220228600200,0x904f00502202202,0x200404f005038038,0xe00e00e85c0380,0x3802002000e7bf00,0xe00e00e85a00e020,0x2004f04f00e69c0,0xe00e00e00400e04,0xf04f00e01900e038,0x380190190198570,0x3803802002001901,0x901985402002004f,0x4f0190190190040,0x4f04f00e00e00e00,0xe00e00e00e00e00e,0x1901900e00e00e0,0x1903701982a01901,0x90197fb019019019,0x380370020380200,0x3764b02004f00403,0x700400400465d04f,0x2202203701e0226,0x3b03701e00e00e00,0xe03700e63400e00e]),l2C 79 5 0 [w149,k495,w147,(l2Pl l2M8 3622145),k29,k30] 0x13c000001000000031,l2C 79 5 0 [w149,k495,w147,w188,k30] (fromWords [1048832,0x100100013c13c]),l2C 79 5 0 [w149,k495,w147,k29,k30,w216] 0x13c000000031000,l2C 79 5 0 (w149::(l2Pl l2M8 1164035)::v36) (fromWords [256,0x1000001001001001,268435456,4296016128,0x1000000001001]),l2C 79 5 0 [w149,w147,w200,k29,k30] (fromWords [278596,0x440000440310,0x4403100113c04,0x4044044000000000]),l2C 79 5 0 [w149,k495,w147,w185,k30] (fromWords [5057,0x3c00113c03100100,0x1001000001000000]),l2C 79 5 0 [w149,k495,w147,k29,k30,w215] 0x13c000031000000000,l2C 79 5 0 (w149::k495::v11) (fromWords [5302894592,268501008,0x100100100000100,0x1001000001000000]),l2C 79 6 0 (w149::k495::v36) (fromWords [4296096768,0x100186b00113c000,0x3186a03113c0010,0x100100100186913,0xc00100100100113c,0x100100113c0010,0x186800100100100,0x1001001867001001,0x86600013c0,0x100100100100186,0x513c031000864031])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB35 : Array L2Cell := #[l2C 79 6 1 (w149::k495::v36) 0x86c,l2C 111 7 0 (w399::w686::w395::v37) (fromWords [0x11a40011a409,0x30931a40930011a4,0xda0da0da0100100,0x100101a401001001,0x100010101a4093,0x930930930930930,0x230230230231a402,0x30231a4093093093,0x9302309301004f0,0x2302302302302302,0x3003023023003282,0x32821a42820011,0xa409309309309309,0x3093010010010010]),l2C 111 7 0 (w399::w686::w395::k259::v29) (fromWords [2352,0xda0011700011700d,0xa1a40010da0931a4,0x11a40da0da0da0,0xda0da0da0930930d,0xa0da01000e01000e,0xda0100100da0100,0x1000101009309301,0x10093010093023,0x190230190da0230,0x230da09302302309,0x3038023023023002,0x2300213e00213e0,0xda2820020da09309,0x3282002093002093]),l2C 111 8 0 (w399::w686::v55) (fromWords [0xda17086d0da0,0x931700011700da85,0x109384f86f7d486e,0xda0da00e00e0da1,0x7000e00e00e00e86,0xd00e17009300e00e,0xe00e7ad00e0930,0xda0190190da17001,0x9019170093019019,0x9300e00e0190190,0x1901901901972501,0x90190da13e0020da,0x17013e7251700936,0xf413e6e20036a465,0xd09300e00e00e00e]),l2C 79 5 0 [w149,k27,w660,(l2Pl l2M8 3360001),k29,k30] 0x12a000001000000031,l2C 79 5 0 [w149,k27,w660,w188,k30] (fromWords [1048832,0x100100012a12a]),l2C 79 5 0 [w149,k27,w660,k29,k30,w216] 0x12a000000031000,l2C 79 5 0 [w149,w660,w200,k29,k30] (fromWords [4097,0x10000010310,0x103104412a00,0x1001001000000000]),l2C 79 5 0 [w149,k27,w660,(l2Pl l2M8 272237571),k30] (fromWords [4769,0x2a00112a03100100,0x1001000001000000]),l2C 79 5 0 [w149,k27,w660,k29,k30,(l2Pl l2M8 404883201)] 0x12a000031000000000,l2C 79 5 0 [w149,k27,w660,k30,k48] (fromWords [5000830976,268501008,0x100100100000100,0x1001000001000000]),l2C 79 6 0 [w149,k27,w660,k29,k30] (fromWords [4296092160,0x100187700112a000,0x3187603112a0010,0x100100100187512,0xa00100100100112a,0x100100112a0010,0x187400100100100,0x100100180c001001,0x87300012a0,0x100100100100187,0x212a031000871031]),l2C 79 6 1 [w149,k27,w660,k29,k30] 0x878,l2C 111 7 0 (w399::k257::w690::v37) (fromWords [0x11a60011a609,0x40941a60940011a6,0xc80c80c80100100,0x100101a601001001,0x100010101a6094,0x940940940940940,0x230230230231a602,0x30231a6094094094,0x940230940100100,0x4f02302302302302,0x3003023023003287,0x32871a62870011,0xa609409409409409,0x4094010010010010]),l2C 111 7 0 (w399::k257::w690::k259::v29) (fromWords [2368,0xc80011290011290c,0x81a60010c80941a6,0x11a60c80c80c80,0xc80c80c80940940c,0x80c801000e01000e,0xc80100100c80100,0x1000101009409401,0x10094010094023,0x190230190c80230,0x230c809402302309,0x4010038023023002,0x2300226f00226f0,0xc82870020c809409,0x4287002094002094]),l2C 111 8 0 (w399::k257::w690::v13) (fromWords [0xc81298790c80,0x941290011290c885,0x109484f87b7d487a,0xc80c800e00e0c81,0x2900e00e00e00e87,0x900e12909400e00e,0xe00e7ad00e0940,0xc80190190c812901,0x9019129094019019,0x9400e00e0190190,0x1901901901972a01,0x90190c826f0020c8,0x12926f72a1290946,0xf426f6e20036a465,0xd09400e00e00e00e]),l2C 106 5 0 [w695,w694,k95,k96,w691] (fromWords [2,0x30020030020020,0x200000200000,0x3000003003000000]),l2C 106 5 1 [w695,w694,k95,k96,w691] 0x87d,l2C 111 6 0 [w399,k257,w395,w536,k260,k262,w507] (fromWords [2106114,0xa0001e1000023000]),l2C 107 5 0 [k32,w697,k35,w696,w569] (fromWords [0x7f07f0000000000,0x7f00401201200,16388]),l2C 107 5 1 [k32,w697,k35,w696,w569] 0x880,l2C 111 7 0 [w399,k257,w395,w536,k260,k262] (fromWords [18751489,0x1e201a01a1e201a0,0x11e20f300c02302,0x302300c0041e1004,0x1e11e20011e10010,0x10010041e201a1e,0x101a01a01a1e1023,0x8810230230230231,0xe20230230230011e,0x20050050051e1023,0x230230230040231,0xe102302302302302,0x37fd023023000256,0x87f2561e22560011,0xe201a25601a01a01,0xa2561e12560041e1]),l2C 111 7 0 (w399::k257::w395::w536::v29) (fromWords [0x50f30010010f31,0xe20010f301a01100,0x101100c2c50190f3,0xc0f300c00c0f30,0xc0f301a01a0f302,0x300c0f30040040f3,0x1e10040f30010010,0x100401a01a01001,0x1a00401002d019,0x230190190f30230,0x230f302300100517,0x3023023004023023,0x2375902381a0000,0xf325675d0f301a01,0xa03503501a000035]),l2C 111 8 0 [w399,k257,w395,k259,w536,k260,k261] (fromWords [3889,0xe00010f301a01a1e,0x901a0011e0009,0x50051e00050011,0xe00f300c01a01a01,0xa6af0f300c0f3005,0x50050058830058,0x820f30050190050f,0x32200040f31e0001,0x2200010010010041,0xe001a01a22001a00,0xe00e01a01a0047ad,0x22000e0050050050,0x50050050040050f,0x301901901987e0f3,0x1e00190190190011,0xe000500500500500,0x5005019005005005,0x2200190190190190,0x401922001901901,0x90190197fe019019,0xf30e47650f31e00,0xe40011e001a01a0e,0x401a01e01e01a01a,0x6cc6aa0e401e0050,0x50050050050056c,0xb0052200e4004220]),l2C 103 5 0 [w525,w378,k528,w421,k18] (fromWords [0x100003f01a03f01a,0x3f00400003e03e0,0x103f00103f03f00,0x52001000004]),l2C 103 5 1 [w525,w378,k528,w421,k18] 0x885,l2C 103 5 1 [w380,w378,k528,w421,k18,k550] 0x0,l2C 111 6 0 (w399::k257::w395::w420::v30) (fromWords [4296019712,0x100010000ac000]),l2C 102 4 1 [w416,k70,w414,k72,(l2Pl l2M17 184948288)] 0x0,l2C 111 7 0 [w399,k257,w395,k259,w420,w425,k261] (fromWords [0x88900100100,0xf00166b00f00e319,0x1907500e07500e0,0xa00100172d00100,0xa00100a001001888,0x10750000090090,0x107500100e07507,0x500e075075001075,0x308870310190300,0x1900900903000107,0x5030030075075030,0x3063c0308860000,0x102400002400,0x100100100007563c]),l2C 77 3 1 [w470,w469,w468,w699] 0x1,l2C 111 7 0 [w399,k257,w395,k259,k260,w420,k261,w636] (fromWords [0x2100100002100c,0x52663d1400098897,0xc31a788b00e85b00,0x190000000007c0])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB36 : Array L2Cell := #[l2C 103 6 0 [w380,k15,w378,k528,k18,k283] (fromWords [5101519568,0x1a00101a01a02d00,0x102d001000000000,0x10010010008,0x3800001a00101a00,0x1001000001665013,0x130010010000010,0x66200076700100,0x1001001000800]),l2C 103 6 1 [w380,k15,w378,k528,k18,k283] 0x88d,l2C 107 6 0 [k32,w434,k35,w700,k36] (fromWords [0x72d00072d000,0x63d00072d72d72d0,0x20300400000063,0xd20372d72d72d203,0x2030002030002,0x300020363d72d20,0x372d00072d841203,0x63d63d63d63d0007,0x2d63d00072d00000,0x72d63d00072d000]),l2C 107 6 1 [k32,w434,k35,w700,k36] 0x88f,l2C 98 3 1 [w474,(l2Key l2M3 150999040),k10] 0x0,l2C 103 6 0 [w380,k15,w378,k17,k18,w702] (fromWords [4097,0x10000120000,0x1200000000100100,0x166b000001891001,0x10000010000180,0x1800057f00100,0x10010010006a6]),l2C 103 6 1 [w380,k15,w378,k17,k18,w702] 0x89262c,l2C 111 8 0 (w399::k257::w395::k259::v15) (fromWords [0x1a900c0010010018,0x931a900c1a700500,0x1001001890001001,0x1a70050010051a90,0x900900988e1a900,0x9019009009009009,0x90010091a90011,0xa70010017d40011a,0x91a907588c1a9001,0x107500100e00e0,0x100186083b07500,0xe009009009009009,0x988a0091a70010,0x750010010017ab1a,0x71a9019019019667,0x1a90090090090090,0x900901900900900,0x91a7019019019001,0x1a70750190190190,0x1985401907501901,0x9019019019802019,0x7860191a91157691,0xa900100111501e00,0x172e11501e009009,0x900964e0091a70,0x111500100100166,0xc1a707511563e075]),l2C 103 5 1 [w380,w510,k17,k18,k550,w603] 0x664,l2C 111 6 0 [w399,k257,w395,k260,k572,w605,k262] (fromWords [204299,0xd01c00001c00031d]),l2C 111 7 0 [w399,k257,w395,k259,k260,k261,k572,w605] (fromWords [3025,0xa58966b91c20bd01,0xc89501c0fa10701c]),l2C 111 7 0 [w399,k257,w395,k259,k260,(l2Key l2M46 402953794),k261] (fromWords [0x9d00c09d0,0xc09d0000fa1e400,0x2c309d09d09d000,0xfa17300028409d0,0x20020c800230c00,0x2002000002002002,0x209d09d09d0,0xc31600c09d09d09,0xd252000252000252,0x25200225225209d1,0x725280409d09d0f,0xa01c107107000107]),l2C 111 6 0 [w399,k259,k260,w425,w424,k261,k572] 0xf000031000022000,l2C 103 5 0 [w380,k15,w421,k550,k283] (fromWords [0x1307401307401300,0x74001074,0x10010010000,0x100000000000000,0x1001001000000]),l2C 103 5 1 [w380,k15,w421,k550,k283] 0x89a,l2C 111 7 0 [w399,k257,k259,k260,w425,k261,k572] (fromWords [0x3000f0000,0x3100003100f00000,0x1001142009142009,0xf00f00f14289b1,0xc209700100a00100,0xa00f00f00f001736,0xf00f00f03000f0,0xf03003089903066,0x4142142030001030,0x308050306a60000,0x2400002400f57f14,0x273400100100166e]),l2C 71 4 1 [w363,k54,w362,k56,(l2Pl l2M13 134596353)] 0x1,l2C 103 5 0 [w380,k15,w378,w421,k550,k283] 0x13000000000001000000,l2C 103 6 0 [w380,k15,w378,k17,k550,k283] (fromWords [0x1301a01301a0,0x1300000100001300,0x1013000000000000,0x100100189e89a0,0x1a00101a00000,0x1001001001001665,0x10010000016640,0x57f00089d00100,0x10010010006a6]),l2C 103 6 1 [w380,k15,w378,k17,k550,k283] 0x89f,l2C 111 7 0 [w399,k257,w395,k259,k260,k261,k572,w705] (fromWords [0x1e43850fa14200,0x1c37361e40006a6]),l2C 109 5 1 [w450,w504,k621,k76,k106] 0x7d1,l2C 111 7 0 [w399,k257,w395,k259,(l2Key l2M46 403015426),k260,k261] (fromWords [0x1fe00c1fe00c1f,0xe1fe0fa1a91fe1fe,0x1fe0018a20fa1730,0x12841fe00014214,0x21427530fa0c8000,0x30c0010010010001,0x4224400c2c300c1f,0xe244001244244000,0x2442442440002446,0xa61fe0000fa0bd00,0x316001001001000]),l2C 111 8 0 [w399,k257,w395,k259,k260,k261,k572] (fromWords [0xc01900c0fa8a,0x31420098a1893142,0x900c00c00c00c8,0xa000c1c314200114,0x20fa6af1c30056af,0x6af1c300500c00c0,0xc00c00c00c6af7d,0x400c0fa8571c200e,0x8578571c200e00c0,0xc00c00c79100c14,0x27bf1c27ba85789c,0x8571421c36af1c26,0xaf0047ad7ab1c300,0xc00c00c00c00c00c,0x1900c00c00c1420,0x190190196671421c,0x301901901987e1c3,0x1c20190190190198,0x570198351c201901,0x9019019019807019,0x7980190fa8981070,0x1e89776b10701e00,0xc00c00c00c67000c,0x1421077371421c36,0xf41076e26af6af67,0x31c31c21070021c2]),l2C 111 7 0 [w399,k257,w395,w708,k260,w707,k261] (fromWords [0x430000000,0x4302900001202901,0x2029029029012000,0x290290130990130,0x2909900a00a00a00,0x40e70040e7029004,0x120040990990040,0x400300400310800,0x3108029003012003]),l2C 111 8 0 [w399,k257,w395,w708,k260,k261] (fromWords [17154,0x942f0430120298a5,0x2904301284f42f4,0x2f04304300e00e04,0x302900e00e00e00e,0x290050050050430,0xe77ab0430290e77a,0xb0290120e70040e7,0xe00e00e00e00e0,0xe1086460e764664,0x66467ab0e7043108,0x20430291086460,0x2901264610800364,0x610800e00e00e00e]),l2C 102 4 0 [w416,w413,k72,w511] (fromWords [0x300300000000,0]),l2C 102 4 1 [w416,w413,k72,w511] 0x8a7,l2C 103 6 0 [w380,k15,w378,k17,k18,w682] (fromWords [0x1201200001300,0x1300000002d012,0x2d0120120120120,0x120000128a800401,0xa00401a004004012,0x1201200469e0030,0x1800301800300301,0x2003004004004003]),l2C 103 6 1 [w380,k15,w378,k17,k18,w682] 0x8a962c,l2C 79 5 0 [w149,k27,w654,w185,k30] (fromWords [304,0x1300100100103100,0x1001000001000000]),l2C 79 6 0 [w149,k27,k29,w185,k30] (fromWords [1245488,0x130130130130138a,0xb013001001001001,0x10010010010010,0x101301301301300,0x10010010010017f4,0x10010000000000,1,0x3013013013013013])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB37 : Array L2Cell := #[l2C 79 6 1 [w149,k27,k29,w185,k30] 0x8ac,l2C 111 8 0 [w399,k257,k259,w708,k260,k261] (fromWords [17154,0x98ad0430126b5029,0x8ad8ad0290050290,0x50290430128aa04,0x3043005005005005,0x4300500e0050430,0xe77ad0430290e700,0x10290127ad0e7004,0x7ad0e70050050050,0x51087ad0e77ad7a,0xd73a7ad0e7043108,0x73a04302910873a0,0x2901210800310800,0x5005005005005005]),l2C 111 6 0 (w399::k257::w708::v54) 0x4301102900001200f012,l2C 111 6 0 (w399::k257::k259::w708::v39) 0x4302900001200a000,l2C 46 4 0 [w487,w710,w709,w485] (fromWords [2097664,0x2000000000000]),l2C 46 4 1 [w487,w710,w709,w485] 0x8b1,l2C 111 7 0 (w399::k257::k259::w708::v18) (fromWords [4390912,0x4300507b02900,0x9029029029029009,0x900500a0318b20,0x2900500a0298b000,0xe029012029012009,0x2902900900a0290,0x2902902900f01200,0xf00a00a8af00a,0xe0560010e70010,0xe702900101203000,0x103000a001001001,0x30010031080031,0x802900301202400,0x302400a00a00a003]),l2C 77 4 0 [w470,w712,w711,w468] (fromWords [1048832,0x1000000000000]),l2C 77 4 1 [w470,w712,w711,w468] 0x8b4,l2C 111 6 0 (w399::k257::w395::w708::v31) 0x29012043010000000,l2C 111 7 0 (w399::k257::w395::w708::v29) (fromWords [328752,0x290000290438b,0x601201100001100c,0x4305b00e0430430,0x4300c04300c00c04,0x301201204300c043,0x2d0108b500e0430,0x1000e04301004304,0x30430100108af010,0x50250040e70040,0xe704300401202300,0x4023010010010004,0x20020020040021,0x800210804300201,0x2035002035010002]),l2C 111 7 0 [w399,k257,w395,w708,k260,w540,k261] (fromWords [0x430130000430,0x2900000502901200,0x9029009012000009,0x2900e0290090290,0x909900001309901,0x300e02909900e029,0x290290990290050,0x7b0130e70010e702,0x9001012001099099,0x990010010010030,0x101310800310802,0x9003012003099003]),l2C 111 7 0 [w399,k257,w395,k259,k260,w707,k261] (fromWords [3072,0xc029000012,0x2900a0290290290,0xa00a00000a03105,0x6000099000099013,0x7b0290290290290,0x2900a02900a00a00,0xa00a02902900a001,0x190010190290010,0xa00109909907400,0x1099001099001001,0x300100301e0030,0x1e02900300a00a00,0xa003099052003099]),l2C 111 7 0 (w399::k257::w395::k259::w708::v25) (fromWords [144,0x2900000001200,0x1200c000000005,0x50438b60000,0xe00000e04300002,0x98b006b070001002]),l2C 111 8 0 [w399,k257,w395,k259,w708,k260,k261] (fromWords [0x430298ba04,0x3012012029009012,0x8b90290090050050,0x290290058b802902,0x904300c012012012,0x8aa04300c0430430,0x58510050050058b,0x700504304300500e,0x504304300e00e0,0xe8aa04304302902,0x900e6b700e00e00e,0x8b300e0290290050,0x500500500500500,0x500500500e00e005,0x50050430e70040,0x430290e700102901,0x20120e7019012004,0xe70190050050050,0xe700500400500500,0xe00e00e00e0e77ad,0xe00e00400e00e1,0x80040e700400400,0x30040e7043108002,0x430291080030290,0x1201210801e01200,0x310801e005005005,0x51086460050050,0x300500500e00e00,0xe10800e00300e00e]),l2C 79 5 0 [w149,k27,w654,w188,k30] (fromWords [0x100100100100,0x1001000013013]),l2C 79 5 1 [w149,k27,w654,w188,k30] 0x8bc,l2C 103 5 1 [w380,k15,w524,w421,k18] 0x6be,l2C 111 6 0 [w399,k257,k260,w713,k261,k262] (fromWords [669632,0x2100013600013613,0x6021136000010136,0x210010010010741,0x3600200200200100,0x2002052021136002]),l2C 111 6 0 [w399,k257,k259,w713,k261,k573] (fromWords [86,0x5600e00e0310210,0x5602909809809809,0x8021098000074074,0x210010010010020,0x200200100200202,0x1002098098098002]),l2C 111 7 0 [w399,k257,k259,k260,w713,k261] (fromWords [553848832,0x2105605605600a0,0x2905605605605605,0x68c005605600e056,0x5605605605600a0,0x5600a00a00a00a00,0xa8bf00a00a021074,0x10210010010740,0x100107405605607,0x405605605600a00a,0xa00a0520010740,0x10017e900107402,0x1052002021031052,0x520560560560,0x568be05600a00a00,0xa00a00a00a8bd00a]),l2C 47 5 0 [w47,k39,w714,k41,k42] (fromWords [0x2102100200000,0x2002000002002002]),l2C 47 5 1 [w47,k39,w714,k41,k42] 0x8c2,l2C 107 5 1 [k32,w434,k35,w480,w569] 0x855,l2C 111 6 0 (w399::k257::w633::v31) (fromWords [5,0x13605b05b02d1360,0x9b09b05b09b13613,0x613609b000001001,0x13600109b09b09b0,0x100200200200125,0x4254002002136002]),l2C 111 7 0 (w399::k257::w633::v29) (fromWords [0x5b00505b,0x2d13600013605b0,0x5b05b05b8c505b05,0xb05b05b01001005b,0x5b05b05b05b0100,0x5b13601001001001,0x8bf01013602d286,0x28605b05b05b0,0x5b8c405b13628600,0x1136010010010010,0x100108c30102540,0x22860020020027a,0xf28602d002254002,0x225405b05b2540,0x5b05b05b13625400,0x2136010010010010]),l2C 111 7 0 (w399::k257::w633::v56) (fromWords [1376,0x5b05b05b05b05605,0xb05b05606b06b005,0x6b00505b05b05b0,0x6b8c507000e07000,0xe05b070056056056,0x708c00430700011,0x2500112505b00105,0x6001070070070001,0x20020020010021,0x5b00215b05b00205,0x600206b06b06b002]),l2C 111 8 0 (w399::k257::w633::v13) (fromWords [0x5b0568c705b0,0x505600505605b00,0x50050050058c6005,0x5b05b00e00e05b0,0x5600e00e00e00e8c,0x100e05600500500e,0x5b1256af05b0561,0x2500105600500500,0x500500e00e00e00e,0xe00e69c00e15b6,0xad1256ca8137ea7b,0x12505b15b00205b,0x5615b6c10560050,0x500500500500565,0xd00500e00e00e00e]),l2C 79 5 0 [w149,k27,w147,w715,k30] (fromWords [16,0x100100100000100,0x1000013013000000]),l2C 79 5 1 [w149,k27,w147,w715,k30] 0x8c9,l2C 111 6 0 [w399,k257,k260,w425,k261,w716] (fromWords [659809,0x1600001300011611,0x611601300001037e,0x1160010010010740,0x1300200200200100,0x2002052116013002]),l2C 111 6 0 (w399::k257::w634::v39) (fromWords [123,0x11600e1160311160,0x7b09809809811611,0x611609800023e23e,0x1160010010010020,0x200200100200211,0x6002098098098002])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB38 : Array L2Cell := #[l2C 111 7 0 (w399::k257::w634::v18) (fromWords [4664266752,0x11607b07b07b00a0,0xa07b11607b07b07,0xb8cc11607b00e07b,0x7b07b07b07b00a0,0x7b11600a00a00a00,0xa8cb00a11611623e,0x111600100123e0,0x100123e07b07b23,0xe07b07b07b00a00a,0xa00a29d00123e0,0x100153900123e11,0x629d00211603129d,0x29d07b07b07b0,0x7b8be07b00a00a00,0xa00a00a00a8ca00a]),l2C 47 5 0 [w47,k39,w44,k108,k42] (fromWords [0x2102100200000,0x2002000002002002]),l2C 47 5 1 [w47,k39,w44,k108,k42] 0x8ce,l2C 111 6 0 [w399,k257,w395,k260,w716,k573] (fromWords [5,0x502502502d0130,0x9b09b02504309b09,0xb01309b000001001,0x1300109b09b09b0,0x100200200200101,0x8018002002013002]),l2C 111 7 0 [w399,k257,w395,k260,k261,w716] (fromWords [620777509,0x2d0130000130250,0x250250258d002502,0x5025025010043025,0x250250250250100,0x2501001001001001,0x8cb01001002d01a,0x1a0250250250,0x258c402501301a00,0x1013010010010010,0x100108cf0100180,0x201a0020020027b,0x201a02d002018002,0x20180250250180,0x2502502501301800,0x2013010010010010]),l2C 111 7 0 (w399::k257::w395::w634::v25) (fromWords [1968,0x2502502502507b02,0x502507b06b06b005,0x6b0050250250250,0x6b8d007000e07000,0xe02507007b07b07b,0x708cc06b0430011,0x2700112702500107,0xb001070070070001,0x20020020010021,0x5c00215c02500207,0xb00206b06b06b002]),l2C 111 8 0 [w399,k257,w395,w634,k260,k261] (fromWords [0x2507b8d20250,0x507b00507b02500,0x50050050058d1005,0x2502500e00e0250,0x7b00e00e00e00e8c,0xd00e07b00500500e,0x251276af02507b1,0x2700107b00500500,0x500500e00e00e00e,0xe00e69c00e15c6,0xad1276ca8147eb7b,0x312702515c002025,0x7b15c6c107b0050,0x500500500500565,0xd00500e00e00e00e]),l2C 111 7 0 [w399,k257,w395,k259,w717,w425,k261] (fromWords [131104,0x3100300f00200200,0xf38c02400a031003,0xa0020020020031,0x4100215915915900,0x900900e00914100e,0xe1411410310000,0x3131900038d14114,0x1024024024000324,0x3240240240310240,0x311e302402400302,0x4141141141024640]),l2C 103 5 1 [w380,w378,w421,w575,k18,k550] 0x0,l2C 111 6 0 [w399,k257,k259,w425,w424,k261,w636] (fromWords [1052416,0xf0001c0020000]),l2C 111 7 0 (w399::k257::w395::k259::v16) (fromWords [240,0xf00a00400,0x72d00400a00400a,0x303190040,0x400400400000407,0x58d6001075001020,0x200200750750308,0xd50312ce03103003,0x30030004075075,0x300308150300000,0x2400002400000000,0x4004004000075641]),l2C 107 6 0 [k32,w434,w433,k693,k35,k36] (fromWords [3,0x1000031004021031,0x210220220120,0x3100401200400400,0x4022022031022,0x310220220220000,0x2203100003101f00,0x1f004004004000]),l2C 107 6 1 [k32,w434,w433,k693,k35,k36] 0x8d8647,l2C 110 5 1 [w430,w406,k107,w490,k629] 0x791,l2C 102 4 0 [w719,w416,w413,w511] 0x3003000000,l2C 102 4 1 [w719,w416,w413,w511] 0x8db,l2C 111 7 0 [w399,k257,k259,w425,k261,w636] (fromWords [0xf00e00f,0xf07c00900f00f0,0xf00f00f8dc00f00,0xf00f1c00000001c0,0x211c00210210211,0xc000f00f00f00f00,0xf00f8a800f021223,0x2122300f00f00f0,0xf8da00f0002238d,0x62231c02230041c0,0x2590022230020020,0x27b522302102125,0x902100225900f00f,0xf00f00200f0022,0x590022591c000225,0x90020028a80021c0]),l2C 111 7 0 [w399,k257,w395,k259,w425,k262] (fromWords [40970,0xa00a00f00f00f0,0x1001001001001101,0x101100a00a00a00a,0x40ac0040ac0040,0xac0040ac00a00a00,0xa00a00400a010010,0x100100100100ca0,0x40ac00400400300,0x40ac0030ca0030ca,0x30ca0030ca00a0,0xa00a00a00a00a01,0x10010010003010]),l2C 109 5 1 (w450::w504::v38) 0x7ca,l2C 107 5 1 [k32,w434,k35,k36,w569,(l2Pl l2M9 404329410)] 0x21,l2C 111 7 0 (w399::k257::w395::v30) (fromWords [0xf00a00f00000,0xf00f00f,0xf0100100100100,0x1001000f00f00f00,0xf00f00f011011076,0xac8e00ac00f0,0xf00f00f8df00f00,0xac0000ac010010,0x100100100100ca0,0x20ac0020020027b,0x50ac0020020ca002,0x20ca00f00f00f0,0xf0020ca0020ca01,0x10010010002010]),l2C 111 7 0 (w399::k257::w395::k259::v30) (fromWords [655600,0x3100003100f00,0xf00a000000,0xa00f00f00f00f0,0xf00f00a00a00f00,0xf01000e01000e00f,0xf01001000f0108,0xa800f01107600a01,0x1000a004030004,0x3000f0ac00400f0,0xa0ac00400a01001,0x2002002004002,0x2400202400f0ca0,0x200f00a00a0ca00,0x200a00200a010002]),l2C 111 7 0 (w399::k257::w395::k259::v40) (fromWords [0xf00000000f000000,0xa00a00a03100a0,0xa00a00a00000a03,0x100a099000013099,0x1302902902900a0,0x9900403000403000,0x400400a004099099,0x40040030040030,0x2400302400300300,0xa00a00a003099003]),l2C 107 6 0 [k32,w434,w433,k727,k35,k36] (fromWords [51380225,0x2012031012021031,0x210120120120,0x3101201200001203,0x1004031022004022,0x2030120040040030,0x403100303101f00,0x301f012012012003]),l2C 107 6 1 [k32,w434,w433,k727,k35,k36] 0x8e4647,l2C 110 5 0 [w430,w406,k107,w722,k92] (fromWords [0x2002002000,0x20020020520020,0x1f00000000200200,0x2000002000000000]),l2C 110 5 1 [w430,w406,k107,w722,k92] 0x8e6,l2C 111 7 0 [w399,k257,w395,k259,w425,k261,w723] (fromWords [0x3100f00f00f00f03,0x100f00f000000000,0xa00000a00f00f0,0xf0000000708e700,0xf00f07c07c070070,0x3000003000f0,0x7007000,0x2002002000000002,0x7460240020020240,0x2400f00200200200,0x2002000002070002]),l2C 111 7 0 (w724::w399::k257::w395::v17) (fromWords [0xf00f03100f03100,0xf00f00f00000f,0xf00f1748dc1b71,0xb71741741b700900,0x900f00f00f00f00f,0x310001741740020,0x200200003131900,0x38d002002002002,0x21740020023,0x8e00238c00f03100,0xf00f00a03100000a]),l2C 111 8 0 (w399::k257::w395::v17) (fromWords [0xf8e98e800f0,0xa8e58e300a00f85,0x100a84f8e28e18de,0xf00f00e00e00e8,0xdd00f00900900900,0xa00e00e00e00e00a,0xf03085700f8d90,0x308d703000a03000,0x400a00e00e00e00e,0xe00e02482a0308,0x228167ec7b603000,0xf02400200f8d4024,0x64b02400a6f50246,0xe30036a465d00a00,0xe00e00e00e64200e]),l2C 111 6 0 (w399::k257::k259::w574::v16) (fromWords [0x31802202407500,603979776]),l2C 111 6 0 [w399,k257,k259,k260,w425,w652,k261] 0xf00000a000000000]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB39 : Array L2Cell := #[l2C 69 3 1 [w139,(l2Key l2M1 132096),w138,k4] 0x0,l2C 111 6 0 (w399::w396::k259::k260::v16) 0xe5022024000000000,l2C 46 4 0 [w486,w674,w485,w484] 0x2000000000000000,l2C 46 4 1 [w486,w674,w485,w484] 0x8ef,l2C 109 5 1 (w450::k76::v38) 0x7cc,l2C 111 6 0 [w399,k257,k259,k260,w424,k261,w723] 0xf00f000000000000,l2C 111 7 0 (w399::k257::k259::k260::v16) (fromWords [15,0xf00a0010,0x89000100a00100,0xa8390008f2839030,0x1700440010010440,0x2081d02202002207,0x50200010018f1001,0x308990311290310,0x308f003003003002,0x20030001030030,0x8ee0308ed0248ec0,0x2400083c00083c02,0x8eb001001001000]),l2C 111 6 0 [w399,k257,k259,w574,w726,w425,k261] (fromWords [753080064,0x3103129f000]),l2C 111 7 0 [w399,k257,k259,k260,w726,w425,k261] (fromWords [0x3100003112a00,0x100112a00f031000,0xf31a03007b0010,0x131b12981d2ce12,0x9129009129009001,0x10000010300300,0x300310308f003003,0x1020129129030030,0x300310000000,0x3103129400029f12,0x98f4001001001000]),l2C 110 5 1 [w430,w406,k91,k107,w491] 0x679,l2C 103 5 1 [w380,k15,k17,w421,(l2Pl l2M5 50812257),k18] 0x13,l2C 111 7 0 [w399,k257,k259,k260,w425,k262] (fromWords [0xa00a00a00a00a00a,0x110110110110110,0x1001101101101101,0x101101100f00f00f,0x10ac0010ac0010,0x10ac0010010ac01,0x101101101100a00a,0xa00a00100a0ca0,0x10ac0010017f200,0x10ac0000ca0000ca,0xca8f70ca0110,0x110110118f601100,0xa00a00a00a00a00a]),l2C 110 5 1 [w430,k91,k107,k92,w491] 0x67b,l2C 47 5 1 [w47,k39,k442,k42,w389] 0x6fc,l2C 47 5 0 (k39::w57::v35) (fromWords [92,0x5c0000000000000,0,8194]),l2C 47 5 1 (k39::w57::v35) 0x8fb,l2C 47 5 1 (w47::w57::v35) 0x754,l2C 79 5 1 [w149,k27,w660,k30,k48] 0x877,l2C 109 4 0 [w450,w644,w643,k365] 0x0,l2C 109 4 1 [w450,w644,w643,k365] 0x8ff,l2C 110 4 0 [w430,w489,w491,k371] 0x0,l2C 110 4 1 [w430,w489,w491,k371] 0x901,l2C 111 6 0 [w399,k257,w425,k262,k573] (fromWords [0x1109801101100f0,0x9b00f00f00000000,8657043972,0x2040002040009,0x220400000020422,0x2000204000000000,0x2040002220002,0x2200090022200000,0x222000222000222]),l2C 111 6 0 [w399,k257,k260,w425,k261,k262,(l2Pl l2M46 457054179)] 0xac0000ca,l2C 111 7 0 (w399::k257::v54) (fromWords [0xf00a00f00000090,0x400000f00f00f00f,0x1101101101100f0,0xf00f00f00f00f01,0x190300f011010097,0xac8f10ac00f0,0xf00f00f73600f00,0x8fe0ac8f171f0ac,0x110110110110ca8,0x2c0ac8248f18fd8f,0xc0ac0008fa0ca8f9,0x66e0ca00f00f00f0,0xf0000ca8f90ca01,0x1011011011734011]),l2C 47 5 1 (w546::k39::v35) 0x6ea,l2C 110 4 1 [w430,k107,w491,k371] 0x67a,l2C 111 6 0 [w399,k257,k259,w425,k262,k573] (fromWords [2304,0x901000f031031098,0x980000980,0x1109800f00f00100,0x1001001098204001,0x980010010000010,38921,0x8222907098000098]),l2C 111 6 0 [w399,k257,k260,w425,w707,k261,k262] 0xf000000000012,l2C 47 5 0 [w47,k39,w729,k41,k42] (fromWords [0x2102100000,0,0,0,0x2000002002]),l2C 47 5 1 [w47,k39,w729,k41,k42] 0x90a,l2C 111 7 0 (w399::k257::k259::v54) (fromWords [0xa00f0000310000,0x3100f00000000f00,0xa00a00090b00a909,0xa0110090110090,0xf00f01101100f01,0x190800f010097011,0x1101101100f00f0,0xf00f00f00f00a00,0xa00f00f001030001,0x3000f0ac00100f0,0x100100a0ac00100,0xa0010018fd00181a,0x246d602400f0ca7,0x7000f01173400a00,0xa0ca90600a6cd00a])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB40 : Array L2Cell := #[l2C 110 5 1 (w451::w430::v24) 0x67d,l2C 111 7 0 (w650::w399::k257::v18) (fromWords [0xf00f00f00f00,0xf00f00f00f00f00f,0xd926e09700f00f0,0xf00f00100129700,0x10012970d90d90d9,0xd92c20012970010,0x190d00129700a00,0xa00a00a00f00f00f,0xf0002c20002c20,0xd90d90d90d990d0d,0x900a00a00a00a00a,0xa90d00a00f00f0,0xa00a00a00a00a00,0xa00a0d90d90d90d9]),l2C 110 5 1 [w430,w406,k91,k107,k668] 0x67e,l2C 111 7 0 [w399,k257,k259,k260,w425,w651] (fromWords [0xf01100f00f00,0xf00f00f00a00a00a,0xa00a00a00f00f0,0xf00f00f00f0cb27,0x30970cb0cb0cb0cb,0xf00f00f00f0010,0x12a10010012a10c,0xb0cb0cb0cb00a00a,0xa00a2cd0012a10,0x100190f0012a100,0xf00f00f00f0002cd,0x2cd0cb0cb0cb0,0xcb90f0cb00a00a00,0xa00a00a00a90f00a]),l2C 47 5 0 [k39,k41,w42,k42,w389] (fromWords [110,0x6e0000000000000,0,0x2002000000000000]),l2C 47 5 1 [k39,k41,w42,k42,w389] 0x911,l2C 47 5 0 [w47,k39,k41,k547,w389] (fromWords [0x2002000000000,0x20020020000,0x200200200200,0x2002002000002]),l2C 47 5 1 [w47,k39,k41,k547,w389] 0x913,l2C 47 5 0 [w47,k39,k41,w731,k42] (fromWords [0x2102100000,0,0,2097152,0x2002000000000000]),l2C 47 5 1 [w47,k39,k41,w731,k42] 0x915,l2C 111 6 0 [w399,k257,k259,w425,k261,k573,w732] 0xd9011000098011000221,l2C 109 5 0 [w450,k75,w733,k77,k365] (fromWords [1,0x10040040000000,0x7407400000100000,4097]),l2C 109 5 1 [w450,k75,w733,k77,k365] 0x918,l2C 111 6 0 [w399,k257,k259,w425,w707,k261,k573] (fromWords [18878208,0xf099000000000]),l2C 110 5 0 [w430,w406,w497,k92,k371] (fromWords [537001984,0,0]),l2C 110 5 1 [w430,w406,w497,k92,k371] 0x91b,l2C 111 6 0 (w399::k257::k259::w734::v39) (fromWords [205315,0x109800003100f000]),l2C 110 5 0 [w498,w430,w406,k107,k371] (fromWords [536870912,0,0x20a6002002000000]),l2C 110 5 1 [w498,w430,w406,k107,k371] 0x91e,l2C 111 7 0 (w399::k257::k259::v39) (fromWords [0xf00900f00f07000e,0xf00f00f00f00f9,0x1f00f00f00f09891,0xd91c91a919098000,0x9891709800f00f0,0xf00f00f00f90890,0x300f00022181d221,0xf00f00f00f89b0,0xf81d91622181d84,0x7221098221001098,0x25882c22182481d8,0xfd8fc22100091425,0x86dc73425800f00f,0xf00f6dc00f6dc2,0x586dc2580988fa25,0x89066dc91266e098]),l2C 111 6 0 (w399::k257::w452::k260::v40) 0x12024000052000,l2C 111 6 0 (w399::w396::k259::k260::v40) 0x3f000024000,l2C 46 4 0 [w487,w710,w485,w608] 0x2000000000000000,l2C 46 4 1 [w487,w710,w485,w608] 0x923,l2C 111 7 0 (w399::k257::k259::k260::v40) (fromWords [0xf00000000f00000,0xa07b00a,0xa03192400a00a0,0x2991a01202901209,0x902902902900a00a,0x90900a0310560010,0x3000103000107400,0x107400a001001001,0x9220018ed0240000,0x2400005200005202,0x98be00a00a00a921]),l2C 42 3 1 [w419,(l2Key l2M2 16777280),w427,k7] 0x0,l2C 111 7 0 [w399,k257,k259,k260,w734,k261] (fromWords [200704,0x3100a0299240560,0x5605605691c05605,0x6056056056056056,0x560560560560560,0x5600a00a00a00a00,0xa90b00a00a001074,0x10740010010740,0x100107405605605,0x605600a00a00100a,0xa00a0520010740,0x10017e900107400,0x52926052031052,0x520560560560,0x568be05600a00a00,0xa00a00a00a8bd00a]),l2C 111 7 0 [w399,k257,k259,k260,w734,w425,k261] (fromWords [784,0x3100a00a00a00,0xa03192400a00f031,0xf31b00a0290,0x3105691d32205605,0x6009056009056056,0xa00a00000a0010,0x7400107400117000,0x131a39000a001001,0x10310520000,0x5203129400029f05,0x68be00a00a00a000]),l2C 69 3 1 [w138,(l2Key l2M1 134349824),k4] 0x0,l2C 111 7 0 [w399,k257,k259,k260,w425,k261,w723] (fromWords [12544,0xf00f00f00f03100f,0xf00000002107c0,0x2100f00f07007c00,0xa00000a00f00f,0xf0000000300000,0x3000f0000008f200,0,0x9290240000000240,0x2400f00000000007,0xc734000000000000]),l2C 69 3 1 [(l2Pl l2M1 131073),w139,w138,k4] 0x0,l2C 111 7 0 (w724::w399::k257::v51) (fromWords [3840,0xf03100f03100000f,0xf00f1b791f1741,0xb71741b700e00f00,0xf00f00f00f00f00f,0xf0000310000000,51474578,0xb31a0310001b7000,786,0x9400029f00f03100,0xf00f07b03100031b])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB41 : Array L2Cell := #[l2C 111 8 0 (w399::k257::v51) (fromWords [0xf92c92a00f0,0xa9289279258ad00,0xa00f009009009920,0xf00900e0090090,0x900900900f91000,0xa90e90c9058f800f,0xf03089c00f8f58,0x790308f383b03000,0x900900900900a030,0x100a0246860306,0x8668668678603000,0xf02468600f686024,0x6860240090090090,0x968600900a68602,0x46866866b368600a]),l2C 111 7 0 [w399,k257,w395,k259,k260,w717,k261] (fromWords [0xc00200200c07b031,0x331b1590021591,0x5930b14115900e1b,0xf159003002002002,0x31410020091413,0x7715900900938215,0x9159159141141141,0x31410311700003,0x1a15900014114114,0x1000024024024000,0x31c02403106f1590,0x2415915902402400,0x3024141024141141]),l2C 111 7 0 (w399::k257::w395::k259::k260::v16) (fromWords [661251,0x1917002002007500,0x1031030020020030]),l2C 111 7 0 [w399,k257,k259,k260,w425,k261,w636] (fromWords [0xe00f00c0,0xf00900f00c00f00,0xc00c03100c00f000,0x2107c02107c0,0x900900f00f07c00,0x900f00f00f00f00e,0x971c007c00007c0,0x2102100a00a02100,0xa00f00f00f000,0x2103000003000f0,0x85b07c22300,0x7c0020020027c1,0x2102400202400f0,0x200200207c25900,0x207c002002000002]),l2C 105 4 0 [w602,w514,w513,k313] 0x4004000000000000,l2C 105 4 1 [w602,w514,w513,k313] 0x931,l2C 111 7 0 [w399,k257,w395,k259,k260,w425,k262] (fromWords [2949120,0x2d00500a00a00,0x5000011000011010,0x1100a01100a0110,0xa01193201100f00,0xf000010000010011,0x110110110110110,0x1001001101100a00,0xa00a00a001023001,0x230110ac0010110,0xa0010100100ac00,0x1010001010001001,0x30010030350030,0x350110ca00301100,0xa00a0100ca003010]),l2C 79 5 1 (k27::w181::v11) 0x784,l2C 79 5 1 (w149::k495::v11) 0x86b,l2C 111 6 0 [w399,k257,k260,w425,k261,k262,w738] 0x12011000000000,l2C 109 4 1 [w450,w644,k106,k365] 0x7cb,l2C 111 6 0 [w399,k257,w395,w425,k262,k573] (fromWords [2561,0x100c00c02d02d000,0x9b00f09b00009b0,0x9b01107600000,0x9b09b204,0x93709b00009b0020,0x200200000200200,0x200209b22200209b]),l2C 111 7 0 (w399::k257::w395::v54) (fromWords [0xa00f02d0000000,0x2d00c00f00f00c00,0x1100001100f00f,0xf00f00f0119380,0xf01009700001062,0x701093601001000f,0xf00f00f0110760,0x1101101101101001,0x1101100f736643,0x2385e0230110ac8,0x880110100100ac93,0x5010858010002002,0x29340020020020,0x350020350110ca00,0x20110100ca002010]),l2C 69 3 1 [w139,(l2Key l2M1 134217984),w138,k4] 0x0,l2C 111 6 0 [w399,k257,w395,k259,w425,k262,k573] (fromWords [590016,0x2d00000a00001009,0x809b000098001002]),l2C 111 7 0 (w399::k257::w395::k259::v54) (fromWords [0x2d03100002d00,0xc00000000c005926,0x50000090000,0x900f01193b00f00,0xa01100001100f00a,0x93a00e00000e00f0,0x1000000f01101000,0xa0108af00a001002]),l2C 111 7 0 [w399,k257,w395,k259,w425,w540,k261] (fromWords [0xf01300000f000,0x500a00e00a0,0x500a00500503100,0x500a00a00a00000a,0x9320090090990000,0x1309901300e00a09,0x900e00900900a00a,0xa09900a0130300,0x103000100100a00,0x1099099099001001,0x10030010130240,0x302400300300a00,0xa00a0036a2099003]),l2C 106 4 1 [w742,w695,(l2Key l2M22 16781440),k96,w740] 0x0,l2C 111 7 0 (w399::k257::w395::k259::v39) (fromWords [36879,0xc00f00e00f00c0,0xf00c00c03100c00,0xf00000000000a000,0xa00f00f00f93b9,0x380000708e707000,0xe00e00f00f07000e,0xf00f00f00f0090,0x760980708cc0708b,0x7009800003066b,0x3000f86193e85f0,0x7007022181d07085,0x9070002002002786,0x202400202400f0,0x200200200200200,0x2070258002070]),l2C 111 7 0 (w399::k257::w395::k259::k260::v40) (fromWords [1968,0x3100a38302902907,0xb02902909900a001]),l2C 111 7 0 [w399,k257,w395,k259,k260,k261,w723] (fromWords [0x3100f0210,0x9700f00f07c00000,0x500000500f00f,0xf00000007600f0,0xf07c07c00f00f07,0x70000070000019,0x1900f00007c8,0x8907007007000000,0x2002002000000002,0x92901e00200201e0,0x1e00f00207c00200,0x2002000002070002]),l2C 111 7 0 [w399,k257,w395,k259,k260,w425,k261,w723] (fromWords [0xc03100f38426807,0xc070000000000024]),l2C 111 7 0 (w724::w399::v59) (fromWords [0xf00f1b700f,0x1b700009700f00c0,0xf00f00f00c00f00,0xf00f00000f00f174,0xf1b71b700f00f1,0x7417400017407600,0xf00c00f00f00f00c,0x1b70001741741740,0x200200200003,0x117000031a1b7002,0x20020000021740,0x200229400229f00,0xf03107b03100031b]),l2C 111 8 0 (w399::k257::w395::v51) (fromWords [0xf00c03194394294,0x100f00c00a005031,0x8e59408b900a0050,0xf00f00900900993,0xf00f00f00900e009,0x900a0090090099,0x3d00900900f85100,0xa84f93c93993300f,0xf00f00e00e00e9,0x3000f00f00900900,0x9009009009009009,0x900e00e0090090,0x900a00a00e8cd00,0xe00e00e8b300e00a,0xa00f03085700f0,0x318d903001992f86,0x30019009009009,0x3000988a0090090,0xa03000100a00e00,0xe00e00e03086d00e,0xe85a00e00e0248,0x2a0308228177ee78,0x603000f02400200f,0x3192e02401e64b6,0x4b02401e00900900,0x902400964b009009,0xa6f60246e40036,0xa465d00a00e00e00,0xe02400e64400e00e]),l2C 109 5 1 (w450::w449::v33) 0x7b8,l2C 111 7 0 (w399::k257::w655::v29) (fromWords [0x9723d09701101,0x1011011097097097,0x970110970100100,0x1001001001009709,0x709709701100f010,0x29b00029b0970,0x9709709794509701,0x1011011011010010,0x100100100109450,0x102ca00229b00200,0x200294529b002002,0x2ca0020022ca0970,0x9709709701101101,0x1011010010010010]),l2C 111 8 0 (w399::k257::w655::v13) (fromWords [0x970090090970,0x90090090090976b,0x523d6b56b59466b5,0x9709700e00e0970,0x900900e23d00e00,0xe00e00e6b500e23d,0x972717ba0970090,0x900900923d27100,0x123d00e00e00e00e,0xe00e7ba00e1ff8,0x2a2718227ba7ef7b,0xa2710971ff002097,0x900900900923d6,0xb51ff6b50036b565,0xd23d00e00e00e00e]),l2C 109 5 1 [w450,w504,k647,k77,k106] 0x7bd,l2C 111 7 0 [w399,k257,w395,w656,k261,k262] (fromWords [0x7623f07601101,0x1011011076076076,0x7601107601100f0,0x1101001001001001,0x10076076076076,0x29e00029e0760,0x7607607694807601,0x1011011011010010,0x100100100109480,0x102cc00229e00200,0x200294829e002002,0x2cc0020022cc0760,0x7607607601101101,0x1011010010010010]),l2C 111 8 0 [w399,k257,w395,k259,w656,k261] (fromWords [0x760090090760,0x900900900900900,0xe0090766b723f6b7,0x6b79496b70760760,0xe00e07623f00e00,0xe00e00e6b700e23f,0x762727bf0760090,0x900900923f27200,0x123f00e00e00e00e,0xe00e7bf00e2018,0x2a2728227bf7f07b,0xf272076201002076,0x900900900923f6,0xb72016b70036b765,0xd23f00e00e00e00e]),l2C 101 5 0 [w745,w385,k80,w744,w743] (fromWords [0x100400100400100,16777217,0x10000040000040,0x400000000000000,0]),l2C 101 5 1 [w745,w385,k80,w744,w743] 0x94b]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB42 : Array L2Cell := #[l2C 111 8 0 [w399,k257,w395,k259,k260,k261,w636] (fromWords [0xc00e00c02102107,0xc00902194107c009,0xc00c00c00c94c0,0xc14007c8aa07c02,0x1021140021005005,0x210218aa42f1400,0x500c00c00c00c00,0xc00c8aa00c00c00c,0xc00c00c00c00e0,0xc00c00c07c00e00,0xe00e00e93000e8dd,0x7c14000e00e00e0,0xe8aa00e14002102,0x1137019021857137,0x1900c00c00c00c7,0x9100c07c13788c07,0xc14013700414000e,0xe00e00e00e00e8,0x5c42300e27400213,0x70020020027c4137,0x2102127401e0210,0x227401e00c00c00,0xc00c00200c07c274,0x207c1400022740,0x20026a400214000,0xe00e00e00e00200e]),l2C 111 6 0 [w399,k257,w395,k260,w540,k262,w507] (fromWords [2101506,0xa000011000000205]),l2C 111 7 0 [w399,k257,w395,k259,k260,k262,w507] (fromWords [850,0xa200001100001100,0x5094e002050,0x202a02a02a0000,0x36b901000300301,0x10003003003003,0x30500500000,0x2300002300000005,0x87f003003003000,0x3503503581802d2,0x802d03503503503,0x56d4050050035003]),l2C 103 6 0 [w380,k15,w378,k17,k588,k18] (fromWords [1,0x801802d00002d013,0x1302d00302d0,0x1200301200300300,0x302d00002d01a,0x1a0030030030,0x1801802d01802,0xd018018018000018]),l2C 103 6 1 [w380,k15,w378,k17,k588,k18] 0x95062c,l2C 111 7 0 [w399,k257,w395,k259,k260,w746,k262] (fromWords [59376176,0x2d00102d01100101,0x1143001173173173,0xc00c00500c1430,0x500502d00402d25,0xc00438b001001001,0x41431430230230,0x2d02302d1c332332,0x3143143143023881,0x230230040230230,0x2300002302d00002,0xd2a2000389143143]),l2C 103 6 0 [w380,k15,w378,k17,k726,k18] (fromWords [18878978,0xd00002d013000013,0x1201202d01202d0,0x1201201200001202,0xd00402d01a00401a,0x1201201200402d0,0x302d01800301820,0x6012004004004003]),l2C 103 6 1 [w380,k15,w378,k17,k726,k18] 0x95362c,l2C 109 5 1 [w450,w504,w642,k620,k106] 0x70f,l2C 105 4 0 [w602,w749,w513,k313] (fromWords [0x400400000000,0]),l2C 105 4 1 [w602,w749,w513,k313] 0x956,l2C 111 7 0 [w399,k257,w395,k260,w540,k262] (fromWords [0xa300c011,0x1101100c0119570,0x1101101101101100,0x5011000205000205,0x132050130130132,0x501101101101101,0x1011932011001243,0x12430130132430,0x1300124301101101,0x1011001011205001,0x2430010019320012,0x524200124300100,0x17f2001243000242,0x94e2420132420132,0x4201101101101195,0x5011205242003205]),l2C 109 5 0 [w450,w504,k76,w750,k106] (fromWords [0x1a00101a001,0x10010010fa0,0x100000000100100,0x1000000000001000]),l2C 109 5 1 [w450,w504,k76,w750,k106] 0x959,l2C 111 7 0 [w399,k257,w395,k259,k260,k262,w732] (fromWords [0x1101102d01102d01,0x1011011011011000,0x6b95a0a30a30000,0x1000001000000001,0x101101100006b06b,0x18910230010,0x102302300100101,0x100106b001001001,0x10010010000,0x100003500003500,0x1100006b06b]),l2C 111 7 0 [w399,k257,w395,k259,w751,k260,k262] (fromWords [0x1101102d01102d01,0x1011011175011957,0x1101111f11f11f0,0xc00c01100c01101,0x101102d000011011,0x1100002d25c0003,0x8b17517502d00102,0xd38800138a175001,0x10010000010010,0x100000102d00002,0xd2a2000389175175]),l2C 111 8 0 (w399::k257::w395::v37) (fromWords [0x95c01195b0110,0x500501100595801,0x100c00c00c954010,0x8aa0100116b70106,0xb59338f88de01100,0x5005005005005005,0x9520236af0230110,0x2300101100500500,0x500588200501087a,0x2386e0046a069c0,0x100356ad0236ca81,0x97f37c5023951035,0x94f0350110356c10,0x1100500500500500,0x5005010035003010]),l2C 77 4 0 [w469,w501,w468,w467] 0x1000000000000000,l2C 77 4 1 [w469,w501,w468,w467] 0x95e,l2C 111 6 0 [k257,w396,w395,k260,k261,k262,w507] 0x1800011e023000000000,l2C 111 6 0 [w399,k257,w395,k260,k572,k262,w507] (fromWords [0x1802305000031e00,0x23000000000000]),l2C 111 6 0 [w399,k257,w395,k260,k261,k262,w627] 0x11000010000000,l2C 42 3 1 [w419,(l2Key l2M2 524416),w427,k7] 0x0,l2C 111 6 0 [w399,k257,w395,k260,k262,w507,k573] (fromWords [384,0x1105000001100000,0x9b000000000]),l2C 111 6 0 [w399,k257,w395,k260,k261,w507,w732] 0x11011000000000000,l2C 111 7 0 [w399,k257,w395,k260,k261,k262,w507] (fromWords [53,0x14901802a0180500,0x2a00001100001100,0x68a96568a02a964,0x276d0100020,0x201001000206e00,0x206e0020028f9002,0x9630239620230006,0x8f00068f02a96100,0x2002002000035035,0x3596002d11702d0,0x3595f03503503502,0xa02a03573b035002]),l2C 111 6 0 [w399,k257,w395,k260,w753,k572,k262] (fromWords [545271042,0xd28400000031d000]),l2C 111 6 0 [w399,k257,w395,k260,w753,k262,k573] (fromWords [545271042,0xd02d289000207000]),l2C 111 7 0 [w399,k257,w395,k260,w753,k261,k262] (fromWords [2,0x811711700c11700,0xc2c403502d000000,0x2d11796802d1aa0,0x28902d12b00212,0xb02d05b00231f002,0x200000202d0000,0x2d11796702d2c,0x5000284002002002,0x350350350000,0x3503503502d03595,0xf03511711702d02a]),l2C 111 6 0 [k257,w396,w395,k260,k261,k262,w738] 0x3f000000023000,l2C 111 6 0 [w399,k257,w398,k260,k261,k262,w738] 0x1202300007f000,l2C 77 4 0 [w470,w712,w468,w699] 0x1000000000000000]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB43 : Array L2Cell := #[l2C 77 4 1 [w470,w712,w468,w699] 0x96c,l2C 111 6 0 [w399,k257,w395,k260,k262,w738,k573] (fromWords [18878740,0x11000000000]),l2C 111 7 0 [w399,k257,w395,k260,k261,k262,w738] (fromWords [0x1005b01204301214,0x43000011000011,1081,0x6e02d02502d01096,0xd010010010043043,0x100109360109630,0x2300002300007f00,0x7f0438c4010010,0x1096b0020020029,0x6a00203500203500,0x20d20020d2010002]),l2C 109 5 0 [w450,w504,k76,w647,k365] (fromWords [268500992,0,0]),l2C 109 5 1 [w450,w504,k76,w647,k365] 0x970,l2C 111 7 0 [w399,k257,w395,k260,k263,k261] (fromWords [620908581,0x250250250250250,0x2502597102502d00,0x2d025025025,0x2502502501096d0,0x4301001001001001,0x627010010025025,0x250258c402502d0,0x7f00007f00007f93,0xa07f010010010010,0x100108cf0100d20,0x207f0020020027b,0x207f025025025025,0x2d0020d20020020,0xd20020d20020d201,0x10002010010010]),l2C 111 6 0 [w399,k257,w395,k260,k263,k262,k573] (fromWords [205058,0xd02d28909b000000]),l2C 111 7 0 [w399,k257,w395,k260,k263,k261,k262] (fromWords [52494928,0x2500c02500c31f01,0x2d00000002d025,0x97302d1aa0002890,0x1001001002d01096,0xd01002502502d043,0x1001000001002d0,0x7f00007f0258c402,0xd2c5000284010010,0x100000020020020,0x2d0d20020d202,0xd1490022c438f010]),l2C 111 6 0 [w399,k257,w395,k260,k262,k573,w590] 0x28300009b000000207,l2C 79 5 0 [w149,k27,w147,k630,k48] (fromWords [0x1001000000000,0x10010010010000,0x100100100000100,0x1001000001000000]),l2C 79 5 1 [w149,k27,w147,k630,k48] 0x976,l2C 109 5 1 [w450,w504,k76,w631,k365] 0x94c,l2C 111 6 0 [w399,k257,w395,k260,k262,k573,w723] 0x9700f09b00000f000207,l2C 109 5 0 [w450,w504,w649,k106,k365] (fromWords [268435472,0xfa00100100000000,0]),l2C 109 5 1 [w450,w504,w649,k106,k365] 0x97a,l2C 111 7 0 (w399::k257::w395::v31) (fromWords [1,0x106b005011011011,0xc00c00c01197b0,0x1101101101100009,0xb97909b97397109b,0x96e97809b0110110,0x1101101101193890,0x301100097724581e,0x73624581e24581e2,0x4501101101101181,0xe01109b8fe245935,0x81e55171f09b2078,0x2e24582681e4ad93,0x4245000207975207,0x9686242079646982,0x701101101101173,0xd01109b20700209b]),l2C 42 3 1 [w427,(l2Key l2M2 17301632),k7] 0x0,l2C 111 7 0 [w399,k257,w395,k260,k261,k262,w732] (fromWords [4378,0xa0130a301306b0a3,0x2d11f02d0110110,0x110a301100001000,0x10000000011011,0x1100000000097d0,0x2300000002302300,0xa3736011000,0,13568,0x35000965011000]),l2C 42 3 1 [(l2Pl l2M2 524290),w419,w427,k7] 0x0,l2C 111 7 0 (w399::k257::w395::w751::v29) (fromWords [95505,0xf17511f00500c11f,0x11f00c00c0110110,0x2d01111f11f11f01,0x197b02d0a3289011,0x2d0000110110110,0x2d05b00031f02,0xd00011f00002d2c5,0x2840000000000,2,0xd00002d14997f2c4]),l2C 111 8 0 (w399::k257::w395::v29) (fromWords [0xc00500c9800,0x1197e01100c00c00,0xc00c97c00c974972,0x1096f42f01000c0,0xc00c00c01194901,0x9469399058e1011,0x7d40237d402300c0,0xc00c00c7d400c01,0x10237d40110107d4,0x237d47d44237d40,0x100357d40237d47d,0x47587d4023969700,0x3596668c03500c0,0xc00c00c01103573,0xe011010035002010]),l2C 111 7 0 [w399,k257,w395,k259,k260,k261,k262,w507] (fromWords [88359441552,0x2a02a05000001000,0x202d03502a02a035]),l2C 111 7 0 [w399,k257,w395,k259,k260,w746,k261] (fromWords [23,0x317300c143173005,0xc17300102d1aa0,0x128914300117317,0x317314300c143284,0x17300c00c1731730,0x402d05b00431f00,0x1001001004143143,0x1430041730231731,0x7302d0f32be02314,0x3023143143023023,0x40230230230000,0x2317300002d14900,0x2c4143143143000]),l2C 111 7 0 [w399,k257,w395,k260,w540,k261,k262] (fromWords [0x50a300c1,0xaa0090a300c0a300,0xc00c0a300c0a3013,0x130a301100c0a30,0x2d0090110090a301,0x10110a300511f000,0xa32050000a30,0x1301301001001300,0x10011011011000,0x10010a32430010,0xa301302300102301,0x1001001001000001,0x10017f60010006,0xd70a32420000a301,0x3035000035011000]),l2C 109 4 0 [w516,w644,k106,k365] (fromWords [67392,0x107407428100400,0]),l2C 109 5 0 [w516,w504,k76,k106,k365] (fromWords [0x101a00101a01,0xa000001000001001,0x12812810000000,0x100100100098500,4096]),l2C 109 5 1 [w516,w504,k76,k106,k365] 0x986,l2C 101 4 1 [w745,w385,k80,(l2Key l2M19 134222848),w743] 0x0,l2C 111 7 0 (w399::k257::w395::k259::v31) (fromWords [36881,0x50110090110090,0xc00c02d00901100,0x9011011011011000,0x6b95a06b0050050,0x1101106b00500c00,0xc000010000010000,0x1101101193b9,0x806b06b09b8c506,0xb8b606b001023001,0x230010010110010,0x6b24500106b00100,0x1000001001001758,0x10000356bf0359,0x886d80116db06b06,0xb20798706b6ce06b]),l2C 111 7 0 [w399,k257,w395,k259,k260,k261,w732] (fromWords [5110956753,0x1f0110a301101100,0x1aa0a30a30a3011,0xe00000e0a30,0x1101101100006,0xb06b06b000000001,0x97d0190010010190,0x190a300101100106,0xb001001001000001,0x10010000010000,0x1e00001e0a377101,0x100006b06b06b000]),l2C 111 7 0 [w399,k257,w395,k259,k260,k261,k262,w732] (fromWords [1,0xaa38602d0111aa0a,0x306b000000023000]),l2C 111 7 0 [w399,k257,w395,k259,w751,k260,k261] (fromWords [0x11f11f00c011,0x11f01100c11f0111,0x1f11f02d0a301101,0x117501111f11f11f,0x1100c01128911f0,0xc00c11f11f00001,0x101101100002d05b,0x31f1751751750,0x11f00102d2c500,0x1284175001001001,0x10010010000,0x111f00002d14900,0x2c4175175175000])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB44 : Array L2Cell := #[l2C 111 8 0 (w399::k257::w395::k259::v29) (fromWords [0xc00500c02d98c01,0x100998b98a011009,0xc00c00c01100c9,0x8900c00c00500501,0x1011005984011011,0xc00c00c00c00c0,0xc00c00c00c00500,0x500c00c00c02d954,0x1000e8aa8aa0100,0xe00c00c00c01000,0xc8aa00c00c0116b7,0x106b593c90c8e20,0x1100500500500501,0x8c60050058b7005,0x502d9830230196,0xaf6af02301900c00,0xc00c02300c6af00c,0xc0110230010110,0x500500502300588,0x300500501087b023,0x86f0046a069c0100,0x356ad0236ca81b75,0x87d602302d951035,0x1e9826d903501e0,0xc00c00c03500c77,0x200c00c0110356c1,0x110050050050050,0x356ee0050056cf00,0x5005010035002010]),l2C 111 8 0 [w650,w399,k257,w395,k260,k261] (fromWords [0xc00c00c00c0,0xc00c00c00c0d96b,0x726e6b584f90e84f,0xd900c00c00c00c0,0xd91ba0010d926e84,0xf1ba84f00484f69c,0x26e2966ad1ba6ca7,0x417417d71ba00500,0x500500500c00c00c,0xc0d92967410d92,0x6e29600226e00500,0x5005005005005741,0x500c00c0050d90,0x50050d900500500,0x500500584f005005]),l2C 111 8 0 [w399,k257,w395,k259,k260,w651] (fromWords [0xc00500c00c0,0xc00c00c0050cb00,0x50cb00c00c00c00c,0xcb6b72736b58519,0x108510cb00500500,0x5005005005851005,0xc00c00c00c0cb1,0xc10010cb00500500,0x50052738511c1851,0x485169c2732a06,0xad1c16ca6d36d37d,0x81c100c00c00c00c,0xcb2a06d30cb0050,0x50050050050056d,0x30052732a0002273]),l2C 106 5 0 [w742,w695,w759,k96,w740] (fromWords [8593080832,0x3002002000002000,0x20000030000030,0x300000000000000,0]),l2C 106 5 1 [w742,w695,w759,k96,w740] 0x990,l2C 111 8 0 [w399,k257,w395,k259,k260,w540,k261] (fromWords [0xa300c01301301398,0xa0a300c0a3009009,0x99910a30090050,0x900900500900900,0x90090090a3005005,0x50059840059580,0xa30090090090a309,0x98aa0a3013013099,0x1300e00e0130138,0xb98ad09900e00900,0x900900900900993d,0x90050050050050,0x50058b80050a325,0xa0010a301301325a,0x1901300125a0190,0x900900900900100,0x9005005005005001,0x509900125a0010,0x16a000109914b00,0x125a0010017f7001,0x25a0a314b7770a30,0x1301314b01e0136c,0x114b01e009009009,0x970f0090050050,0x50050050056da6b,0x300509914b003099]),l2C 111 7 0 [w399,k257,w395,k259,k260,k261,k573,w590] (fromWords [0x28324e28397500,0x706dc0000000b4]),l2C 103 5 1 [w380,k15,w378,k528,(l2Key l2M5 184555072),k18] 0x0,l2C 111 7 0 [w399,k257,w395,k259,k260,w761,k261] (fromWords [29294785,0xbf00c00c30b00c1b,0xf2330001bf1bf1bf,77040986257,0xbf00200209700232,0x233233233002914,0x20020000021bf0,0x1fe0002c323,0x3994002002002000,0xb40b40b40001bf1,0xbf0000dc2332330b,0x40b40000b431c0b4]),l2C 111 7 0 [w399,k257,w395,k259,k260,w761,k261,k573] (fromWords [0x900c30b00c1bf00,0xb4000000000]),l2C 111 7 0 [w399,k257,w395,k259,k260,k261,k573,w705] (fromWords [0x1fe3871fe00006,0xb81e81d0000ae000]),l2C 107 5 1 [k32,w434,w433,k35,(l2Key l2M9 419434912),k546] 0x0,l2C 111 7 0 [w399,k257,w395,k259,k260,w763,k261] (fromWords [31719617,0xe400c00c2c300c1e,0x425b0011e41e41e4,0x197700111f0012,0x891e400000009700,0x32025b25b25b000,0x10010010001e41,0xe40001a925b25b2b,0xe0ae0ae0ae0000ae,0xae0ae0000ae1e49,0x9800028300030b25,0xb000001001001000]),l2C 111 7 0 [w399,k257,w395,k259,k260,w763,k261,k573] (fromWords [0x900c2c300c1e400,0xae000000000]),l2C 111 7 0 [w399,k257,w395,k259,k260,k261,k573,w723] (fromWords [0x971b709700f97900,0x7000f00f0000b4]),l2C 111 7 0 [w399,k257,w395,k259,k260,w764,k261] (fromWords [483340,0x7600c0760760760,0xc32000c07607607,0x6268000076076076,77040986256,0x7607600000f07626,0x82680708e7070070,0x700760000001,0xfe0002c326800007,0x70070000002002,0x20000760020022,0x8300230b26800200,0x2002000002002070]),l2C 111 7 0 [w399,k257,w395,k259,k260,w764,k261,k573] (fromWords [0x900c32007600c07,0x6000070000000000]),l2C 111 7 0 [w399,k257,w395,k259,k260,k261,k573,w732] (fromWords [1,0x1f0d901111f01100,0x6b0119170000ae]),l2C 111 7 0 [w399,k257,w395,k259,k260,w765,k261] (fromWords [49578,0xcb1aa00c1aa00c0,0xa30000cb1aa00c28,0x900c1aa0cb0cb1aa,0x1aa1aa06b95a1aa0,0x970003200c,0xb0cb0cb00006b06b,0x6b0001aa0010011,0xfe0012c30cb00100,0x106b001001000001,0x10010000011aa0,0x28300030b0c,0xb00006b06b06b000]),l2C 111 7 0 [w399,k257,w395,k259,k260,w765,k261,k573] (fromWords [0xcb28900900c00c1a,0xa00006b000000000]),l2C 111 8 0 (w399::k257::w395::v56) (fromWords [0xc00900c00c00c00,0xc00c00c00c00900c,0xc00c0090090090,0x99910099a099f06,0xb00599e98a06b005,0xc00c00c00c00c0,0xc98997c00c99d99,0xc07000e99b941070,0xe00c00c00c00c9,0x4c00c00900900900,0x900900993f920009,0x6b8d20708c78ba8,0xad42f06b99a9990a,0xe0199978930ae019,0xc00c00c00c8a00,0xc00900900900988,0xe00906b0ae00106b,0x708790ae86d8624,0x238480700b482f0a,0xe82781f7587860ae,0x9969950b401e9937,0x480b401e00c00c00,0xc00c77a00c009009,0x900974500906b7,0xb46ee6dd6b369,0x906b0700b4002070]),l2C 111 9 0 (w399::v59) (fromWords [0xc0099a100c,0x500999200900c9,0x8f00598e98d98195,0xd00c00c00e94d00c,0x994a00e9479449,0x2d8ea0090058d300,0xe8c88bb8ae8a6005,0xc0198a400c0090,0x1989400900501988,0x400500e87c019870,0x86385284900e01e8,0x300198288207f87d,0x901900c01e77b00c,0x901e74d0090057,0x101e6ef6de6bc69,0xa00500e01e64c00e]),l2C 111 9 1 (w399::v59) 0x9a2,l2C 115 5 1 [(l2Pl l2M35 82212),k174,(l2Pl l2M35 71305228),k176,k177] 0x16,l2C 87 5 0 [w184,w92,k130,(l2Key l2M28 4590620),k131] (fromWords [0x5d05d05d0,0x23508c05d05d21,0xe23400000005d05d]),l2C 85 5 0 [w87,w84,k84,k85,w772] (fromWords [0xd00d00,0x1000001000000,0x800d00800d00d0,0xd00d00000000800,0x800000000d00d]),l2C 85 5 1 [w87,w84,k84,k85,w772] 0x9a647f,l2C 87 5 0 [w184,k663,k130,w208,k131] (fromWords [0x5d2b705d0,0x5d05d05d01,0x70170000002b605d]),l2C 23 3 1 [(l2Pl l2M14 376845),(l2Key l2M14 393232),w14,k60] 0x0,l2C 87 5 0 [w184,k663,w92,k130,k131,k172] (fromWords [0x5d00000000005d00,94265]),l2C 87 6 0 (w184::k663::v3) (fromWords [154,0xa9a905d05d05d05d,0x55f05d05d05d05d0,0x5d9a805d05d05d05,0xd05d9a705d05d05d,0x5d05d9a505d05d2,0x3505d00001752401,0x700001751d01708c,0x5d05d01705d05d0,0x5d05d08c08c08c01,0xd01d05d05d08c01d]),l2C 87 6 1 (w184::k663::v3) 0x9ab]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB45 : Array L2Cell := #[l2C 103 5 1 [w380,w525,w378,k17,k18,w603] 0x18,l2C 98 3 1 [w475,w474,(l2Key l2M3 134221824),k10] 0x0,l2C 119 6 0 [w780,w779,w778,k680,k319] (fromWords [0x3e00003e0180,0x1801801848201806,0x308606306300303f,0x303f03e00303f0,0x300303e01803f27,0x501803f275000101,0x10103e10103a0,0x3e0070cc0cc0cc03,0xf10100300300303f]),l2C 117 5 0 [w786,w785,w784,w783,k199,k373] 0x231000000000000000,l2C 117 6 0 [w786,w785,w784,k198,k199,k373] (fromWords [0x1a29511111111,0x111104906c04906c,0x490490000490001,0x1111100000000000,0x1111111119b0000,0x6c00006c0,302609,0x111101a2fe000000]),l2C 117 6 1 [w786,w785,w784,k198,k199,k373] 0x9b1,l2C 119 7 0 [w780,w779,k317,w778,k318,k319] (fromWords [0x63063063063,0x180180180184b10,0x1806306306306306,0x3063007007007007,0x9b20070630630630,0x630630630079af06,0x30070532e800303f,0x303f0630630630,0x6306306300306301,0x803f13801803f138,0x70070070070030,0x79ae06c9ad06c06,0x30630630630070b5,0x850b50b50850070,0x706c0b500700703,0xf06c00300300303f]),l2C 103 5 0 (w378::w410::v32) (fromWords [0xa70a7000000000,0x40040000000,0x3f03f00300300000,0x3000003003000003]),l2C 103 5 1 (w378::w410::v32) 0x9b4,l2C 119 6 0 (w780::w779::w791::k317::v41) (fromWords [0x3415f00015f13,0x80000b006c06c06c]),l2C 118 6 0 [w796,k217,w794,k508,k220] (fromWords [393312,0x600600305200305,0x2006006052006003,0x520280280280288,0xa802805405405405,0x2028028052000176,0x1760061760061,0x7605217600305202,0x8028028028028028]),l2C 118 6 1 [w796,k217,w794,k508,k220] 0x9b7,l2C 103 5 0 [w525,w378,k17,w538,w682] (fromWords [0x3f01803f01803f00,3,0x3f00303f0030,0x300000300000000,0x3003003000000]),l2C 103 5 1 [w525,w378,k17,w538,w682] 0x9b9,l2C 118 6 0 [w796,k217,w794,k219,k220] (fromWords [0x54054054054,0x180180180180540,0x5405405405405401,0x8054028028028028,0x540540540540540,0x5402805401801801,0x801806c06c06c06c,0x540540540540180,0x1801801802802802,0x802802802806c028]),l2C 118 6 0 [w796,k217,w794,k219,k220,k632] (fromWords [0x2802800605400,0x6054006006003018,0x30180030030060,0x60060031ab0281a,0xb028028028028028,0x60288a80280030,0x6c00006c00000,0x2802802800069e]),l2C 118 6 1 [w796,k217,w794,k219,k220,k632] 0x9bc9bb,l2C 85 4 0 [w84,w83,k84,k323,w85] 0x800800d000,l2C 85 5 0 [w87,w84,k84,k323,w85] (fromWords [0x8000000008,0xd00d0084430,0x800800801700800,0x80080000000009be]),l2C 85 5 1 [w87,w84,k84,k323,w85] 0x9bf,l2C 87 5 1 [w184,w92,k130,k514,w175] 0x9c0,l2C 119 6 0 [w780,w779,k317,k680,k319,w790] (fromWords [549564,3872,0xf20000f24820f20f,0x20000f2000062062,0x2752750030030030,0x320a0f20a80a810,0x11010f2000003003]),l2C 119 6 0 [w780,w779,k317,k318,w790,k841] (fromWords [5443361,0x3413413413415f2f,0x11ab0f2134134134,0xf20000030031341,0x341340030f200306,0xc06c0f2000003003]),l2C 119 6 0 [w780,w779,k317,k318,k319,w790,k841] 0x39b0f21ab15f0f2000,l2C 85 4 0 [w84,k492,k84,w81,w85] 0x8008001000,l2C 85 5 0 [w87,w84,k492,k84,w85] (fromWords [0x1001008444000,0x80000000080000,0x80080009c500801,0x7008008008000000]),l2C 85 5 1 [w87,w84,k492,k84,w85] 0x9c6,l2C 87 5 1 [w184,w92,k336,k130,w175] 0x9c7,l2C 119 7 0 (w780::w779::k317::v41) (fromWords [0x530532bc062062,0x620620620620620,0x620620620620621a,0xb4ef0f20004b10f2,0x15f9c80f29c49c30,0xf206206206206206,0x20629c20621ab028,0x1384e602813815f9,0xc10289bd9ba15f06,0x2062062062062062,0x9b80620f20280030,0xf215f0b10850b10b,0x108515f06c06c0b1,0x15f06c0620620620,0x620f206c4e30f202,0x806c4df9b69b5028]),l2C 39 3 1 [w673,(l2Pl l2M27 33947649),(l2Pl l2M27 34062433),k126] 0x0,l2C 119 7 0 (w806::w779::w791::v42) (fromWords [816,0x3303303300303f00,0x303f033033033033,0x330330030330000,0x9ca03303303,0x303303f00300303f,0x2813802802869e1,0x3803303303303302,0x803303f13802803f,0x313802806c2cf0,0x890890890899b508,0x9033033033033033,0x330890890890890,0x30890890342d008,0x91380892e1089089]),l2C 119 6 0 [w806,w779,w791,k317,k318,k319,(l2Pl l2M51 134602605)] 0x3315f15f0003a3]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB46 : Array L2Cell := #[l2C 117 5 0 [w786,w811,k197,k361,k199,w808] 0x9f000000000,l2C 117 6 0 [w786,w811,k197,k198,k199,w808] (fromWords [0x3430412312312,0x3123000000000000,0x1231231239cd0490,0x6c04906c04904900,0x49000123123000,0x6c00006c0,285714,0x31230000000342f9]),l2C 117 6 1 [w786,w811,k197,k198,k199,w808] 0x9ce,l2C 119 7 0 (w806::w780::w779::w791::v42) (fromWords [0xe30e30e30,0x315f00000015f04,0xc0e30e304c007003,0x30070289cf0e30,0xe30e302802800306,0xc30600006c9cc06c,0x330e30e303303f0,0x6c00303f13830713,0x802806c06c138028,0x899b60e30e30890,0x30342d02d013808,0x90890890890b00b0]),l2C 118 6 0 [w812,k217,w794,k219,k220] (fromWords [0x611d00611d0,0x315300315311d00,0x6153006006006003,0x11d0280280280281,0x1d02802802802800,0x602811d153028028,0x15306c06c06c06c1,0x1d06c06c11d15306,0xc06c15302802806c]),l2C 118 6 1 [w812,k217,w794,k219,k220] 0x9d1,l2C 87 5 0 [w184,w92,k130,w176,w813,k131] 0x3e0000002950001a2017,l2C 82 3 1 [w122,w121,(l2Key l2M6 134219776),k21] 0x0,l2C 85 4 0 [w87,w84,w81,k525,k152] 0x8008017000,l2C 85 5 0 [w87,w84,k84,k525,k152] (fromWords [0x8008008008,0x10080080080000,0x800000000001,0x70170084440009d5]),l2C 85 5 1 [w87,w84,k84,k525,k152] 0x9d6,l2C 87 6 0 [w94,w184,w92,k130,w813,k131] (fromWords [8456085594,0x9d705a18c0001b90,0x5a00005a16e9d407,0x205a01705a05a05a,0x3b0000170179d40,0x5a05a05a03b03b01,0x79d30000171a21a2]),l2C 87 6 1 [w94,w184,w92,k130,w813,k131] 0x9d801d,l2C 87 5 0 [w184,w92,k130,w176,k514,k131] 0x29500005d,l2C 84 3 1 [w212,w211,(l2Pl l2M16 138414096),k68] 0x0,l2C 87 6 0 (w94::w184::w92::v43) (fromWords [0x7205a05a00,0x5a18c9db1b905a,0x5d05a05a05a01b0,0x5a00005a2360001f,0x800600605a05a05a,0x69c005a05a2362,0x3605a0065dd1f800,0x69da05d05d084084]),l2C 87 6 1 (w94::w184::w92::v43) 0x9dc01d,l2C 118 5 0 [w796,k217,w818,w817,k220] (fromWords [84,0x5400300320a20a1,0x100000010101801,0x8101101003101000]),l2C 118 5 1 [w796,k217,w818,w817,k220] 0x9de,l2C 103 5 1 [w380,w525,w378,k17,w580,k18] 0x18,l2C 119 6 0 [w806,w780,w779,k680,k319,k841] (fromWords [29375,0x4c04c03e03e2752,0x7500300300300300,12291,0x1441440001444821,0x4414400014400014,0x400003f1440cd2c0]),l2C 118 5 1 [w796,k217,w794,w817,k220,(l2Pl l2M40 255860312)] 0x18,l2C 98 3 1 [w475,(l2Key l2M3 134218240),w474,k10] 0x0,l2C 119 7 0 [w806,w780,w779,k317,k680,k319] (fromWords [0x9e303e9e203e0,0x70070070079e100,0x704c04c04c00303f,0x303f03e00303f0,0x300303e00700720,0xa0070070079ae101,0x9ad10103e1019e00,0x3e0070070070079d,0xf00703f101003003,0x303f0860860860,0x869c208608608608,0x60867df086007007,0x70070070070869,0xaf00708603f08608,0x60860860a80a827c]),l2C 82 3 1 [w122,w121,k21,(l2Pl l2M6 138447368)] 0x0,l2C 119 7 0 [w806,w780,w779,k317,k318,k319,k841] (fromWords [7,0x2bf0fd04c0fd04c0,0xfd0fd15f2fd15f00,0x70070070fd0fd0fd,0x79e10031380031,0x380030030fd0fd0f,0xd00300700300006c,0x9e506c0009ad0070,0x300314c14c05,0x305300014c4b1053,0x14c14c9c414c9c30,0xfd0fd00700700714,0xc9b203f14c0b62c0]),l2C 83 3 1 [(l2Pl l2M15 115468),(l2Key l2M15 134218496),w77,k65] 0xd,l2C 82 3 1 [w122,(l2Key l2M6 134218240),w121,k21] 0x0,l2C 87 6 0 [w94,w184,w92,k336,k130,k131] (fromWords [0x5a03e05a05,0xa05a0391b905a05a,0x5a16e9e80720,0x5a00005a2360001f,0x80009e805a05a05a,0x9c700000005a0,0x5a23623605a0005f,0x61f80009e716d16d]),l2C 87 6 1 [w94,w184,w92,k336,k130,k131] 0x9e901d,l2C 119 8 0 (w806::w780::w779::v42) (fromWords [4981952,0x4c04c9ea0079e600,0x704c04c04c04c04c,0x4c9e404c9dd0289,0xbd02804c04c04c04,0xc04c04c9b804c007,0x280030079d906c5,0x2a06c04c04c04c04,0xc00706c523007028,0x6c9d29d09cb0280,0x530530530539c905,0x304c04c04c04c04c,0x4c0070530530539,0xb30070539ac05305,0x305305308508527c]),l2C 103 5 0 [k15,w423,w421,k18,w538] (fromWords [0x520520000000000,0x1201200300300,12291])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB47 : Array L2Cell := #[l2C 103 5 0 [k15,w423,k17,w538,w682] (fromWords [0x1201801201800000,755073027,0x1802d0120030120,0x300000000000000,0x3003003000000]),l2C 103 5 0 [k15,w378,w423,k17,w538,k283] 0x0,l2C 37 3 1 [(l2Pl l2M77 33685505),(l2Pl l2M77 33701921),(l2Key l2M77 50331680),(l2Pl l2M77 50348065)] 0x0,l2C 103 6 0 (k15::w378::w423::v32) (fromWords [6444023817,0xef0009ee02d01200,0x301201202d00302d,0x30030000000120,0x301200300300000,0x39ed003003000003,0x9ec0180180000000,0x300300300,0x9b4003003003000]),l2C 103 6 1 (k15::w378::w423::v32) 0x9f0,l2C 119 8 0 (w806::k315::w779::(l2Pl l2M51 34030901)::v42) (fromWords [0x51051051051,0x314a00314a0510,0x5105105105105100,0x3051028040028028,0x284720280400510,0x2f05105105105105,0x102f14a005028028,0x2800314a0050280,0x420280289cf04205,0x1051051051051051,0x289b805114a0420,0x2801200314a05305,0x32920b00b00b00b0,0x510510510510b00,0xb00b00b00b00b00b,0xb00850850b0028,0xb09cb0b00850b00,0xb00b00b00b00280b,0xb0053053053053,0x9f10530510510510,0x5105105114a05305,0x305300314a053042,0x2930530420530530,0x530530530b00b00b,0xb00b00b00530b0]),l2C 53 4 0 [w834,w833,k193,w831] 0x8008008008000000,l2C 53 4 1 [w834,w833,k193,w831] 0x9f3,l2C 117 5 0 [w786,k695,k197,w783,k199,w835] 0xd034000000176186,l2C 85 4 1 (w87::k330::v1) 0x55d,l2C 117 6 0 [w786,k695,w785,k197,k198,k199,w835] (fromWords [0x8c0000349f69f50,0x490340000722b900,0x3b9f406c06c186]),l2C 21 3 1 [w12,(l2Key l2M7 131088),w11,k25] 0x0,l2C 117 6 0 [w786,w785,k197,(l2Key l2M38 117576752),k199] (fromWords [0xd00d00d00d0040,0x400400400d00d00,0xd00d00400d034034,0x340349f403408c0,0x1d03408c01d08c03,0x4034034034000176,0x9f417608c08c00d0,0x8c00417600417608,0xc034034034034034]),l2C 117 6 0 [w786,k695,k197,w783,k199] (fromWords [208,0xd00d00d00400400,0x400400d00d00d00d,0x400d0340340340,0x349a703403423503,0x40341da034034034,0x1d90001769f51760,0x8c17600d17600417,0x6004176034034033]),l2C 117 7 0 [w786,k695,w785,k197,k198,k199] (fromWords [0x8c08c08c08c00,0x400400400408c08c,0x8c08c08c08c0040,0x8c03403403403455,0xf03408c08c08c08c,0x8c08c0349fa08c0,0x3403403403400403,0x4034084034034034,0x9a703407208c01d0,0x8c01d08c08c08c08,0xc0349f908c01d034,0x1da0340340340040,0x341d90342350349f,0x806c9f706c08c08c,0x8c08c00406c0040,0x6c03403406c03403,0x4034034034034033]),l2C 117 7 1 [w786,k695,w785,k197,k198,k199] 0x9fb01d,l2C 117 5 1 [w786,w785,k361,k199,(l2Pl l2M38 205544757)] 0x482,l2C 119 7 0 [w806,k315,w779,w778,k680,k319] (fromWords [0x9e30139e2013,0x180180180189fd0,0x1804802f08604804,0x802f003012003012,0x130030120030030,0x1301801215d01801,0x215d0cc0cc0cc0cc,0xcc0cc0cc0cc0cc0,0xcc0cc0cc0cc0cc0c,0xc0cc0cc0cc0cc003,0xcc0cc0860860860,0x864a008608601308,0x6048086086005005,0x21c0860860860860,0x30860cc0cc0cc0c,0xc0cc0cc0869af0cc]),l2C 119 8 0 [w806,k315,w779,k317,w778,k318,k319] (fromWords [0x48048048,0x480180400180180,0x1848201804004802,0xf048048048048048,0x2f0050050050059,0xb200504804804804,0x80480480059fe048,0x50532320030120,0x301204804804804,0x8048048003048018,0x180120420180030,0x1204200500500500,0x50030050b50b50b5,0xb50480480480480,0xb50b50b50850b50b,0x50b50850b50b50b5,0xb50b50b50b50b50,0xb50b50b50030b50b,0x50530530530534a0,0x530480480480480,0x4804800500521c00,0x5005005053005005,0x50530530530530,0x30530b50b50b50b,0x50b50b50539b30b5]),l2C 119 6 0 (w779::w840::w791::k317::v41) 0x24624603403400039d,l2C 119 7 0 (w806::w779::w840::k317::v41) (fromWords [0x892f211,0x204d11204d112112,0x304f00304f0030,0x311211211200300,0x34000034000000,0x280420280420280,0x2800002869e11202,0x80280030b12f3246,0x2f42460890890891,0x1211208900308908,0x9a000899b5089028]),l2C 119 6 0 [w806,k315,w779,k680,w790,k841] (fromWords [327760,0x1301300300300300,0x320b20b20b20b20b,0x20b00320b02d1441,0x5e2ba14400014400,0x320b20b20b144000]),l2C 119 6 0 [w806,k315,w779,k680,k319,w790,k841] 0x505002d15e144000,l2C 119 7 0 [w806,k315,w779,k317,k680,k319,w790] (fromWords [134,0x21d0000136bf0130,0x9e205005000500,0x50000509fd005050,0x50a03050a020460,0x4600315d00315d00,0x300300300320a050,0x1c50a81c50a81c51,0xc51c51c51c51c500,0x31c515e09115e086,0x860860860000500,0x500500864a008600,0x31c51c51c50869c2]),l2C 119 7 0 [w806,k315,w779,k317,k318,w790,k841] (fromWords [80,0x530050500050e20e,0x20e20e20402f01ab,0x50500050e20e20,0xe2050a0200300300,0x30030e20e20e2003,0x500031c41c41c41,0xc41c41c41c41c400,0x31c402d05314c053,0x402ba0e20e20500,0x5005014c49e14c00,0x31c41c41c414c9c3]),l2C 119 7 0 [w806,k315,w779,k317,k318,k319,w790,k841] (fromWords [0x52a20500051,0xab005040050a0302,0xd05304014c0009c4]),l2C 119 7 0 [w806,k315,w779,k317,k318,k319,w790,w841] (fromWords [0x539c1ab05,671272960]),l2C 119 8 0 (w806::k315::w779::k317::v41) (fromWords [0x5305321d046,0x4604602f0460460,0x4602f04604604604,0x60460461ab4ee050,0x5a074820500050,0x409c7050a06a0505,0x46046046046046,0x46a040461ab4ff0,0x280429bd47202804,0x20409c00289bd9bd,0x400460460460460,0x460469b804605002,0x80030500b10b10b1,0x850b10b10b10850,0xb10b10b10b10b10b,0x10460460460460b1,0xb10b10b10b10b10,0xb10b10b1a010b10b,0x1053040091053040,0x530530530530530,0x4604604604604604,0x60500530530534a0,0x500530530530539,0xf10530b10b10b10b,0x10b10b10539c90b1]),l2C 55 5 0 [w39,w37,w842,k170,k171] (fromWords [1952,0x7a07a00007a00000,0x4927a000000]),l2C 55 5 1 [w39,w37,w842,k170,k171] 0xa09,l2C 55 5 0 [w39,k168,w37,k170,w843] (fromWords [0x1401423100000,0x231231231000]),l2C 55 5 1 [w39,k168,w37,k170,w843] 0xa0b]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB48 : Array L2Cell := #[l2C 85 4 0 [w87,w83,k84,k525,w88] 0x8008017000,l2C 85 5 0 [w87,w84,k84,k525,w88] (fromWords [0x8000000008,0x800800800d0,0x800800800000001,0x7017008443000a0d]),l2C 85 5 1 [w87,w84,k84,k525,w88] 0xa0e,l2C 113 3 1 [(l2Pl l2M31 16676),(l2Pl l2M31 88086564),(l2Key l2M31 134223872),k148] 0xd,l2C 97 3 1 [w529,w528,(l2Key l2M4 134221824),k13] 0x0,l2C 69 3 1 [w139,w138,(l2Pl l2M1 134349825),k4] 0x0,l2C 117 6 0 [w786,w785,k197,k361,k405,k199] (fromWords [0x1f809f09f00,0x9f18c0001b909f,0x9f09f0009d709f0,0x9f18c18c09f0005d,0x61b91a21a209f000,0x9f16ea12072000a,0x11000a1009f10109,0xf09f09f03b000000]),l2C 117 6 1 [w786,w785,k197,k361,k405,k199] 0xa1301d,l2C 119 8 0 [w806,k315,w779,k317,k318,k813,k319] (fromWords [5454208,0x5309109109109109,0x109109109109102f,0x9109109102f0400,0x402080409d720804,0x402081f60405d6,0x20839a0910910910,0x91091091a1409104,0x40040040a0f040,0x400400400960405,0xd404039409109109,0x1091091091a0c091,0x2080280032080e90,0xe90e90e90e90e90e,0x90e90e93970e90e9,0xe93990910910910,0x910e90e90e90e90e,0x90e90e90e90e9a0a,0xe90e90530530530,0x5304005305305304,0x46091091091091,0x2080530532080530,0x530530530e90e90e,0x90e90e90e90530e9]),l2C 119 7 0 (w806::w779::w840::w791::v42) (fromWords [0xfe0fe0fe00424,0x600000024604d0fe,0xfe04d04f0040040,0x4f00003400003403,0x30fe0fe03303f034,0x403f0893080346,0x9e0fe03403400406,0xc2cf2cf0b00b0089,0xa000fe0fe0890040,0x3430903408903408,0x9089089089138089]),l2C 103 5 0 [w380,w378,w852,k17,k18,k283] 0x40000000a7,l2C 103 6 0 [w380,w378,w852,k17,k18] (fromWords [0xa170000,0x400400400400400,0x400400400413d004,0x469e13d0040041,0x3d00400413d00401,0xa13d00400413d003,0xa70030a70030a70,0x30a700400400313,0xd0a700400400413d]),l2C 103 6 1 [w380,w378,w852,k17,k18] 0xa18,l2C 102 4 0 [w457,w413,k72,w511] (fromWords [0x300300000000,0]),l2C 102 4 1 [w457,w413,k72,w511] 0xa1a,l2C 119 7 0 [w806,w779,w840,k317,w853,k319] (fromWords [0x16016016016,0x122100122100160,0x1621001601221003,0x403403403404d0ad,0x4d04d2100120122,0x10042042042042a1,0xb04204d04d04d210,0x420420420122100,0xad0ad26d02822502,0x8225016225016225,0x2102250122100340,0x3422503402822504,0x2042225042028225]),l2C 103 5 0 [w380,w510,k500,k17,w682] 0x4004000000000000,l2C 103 6 0 [w380,w510,k17,k18,w682] (fromWords [18,0x120120000000000,0xa1d00000094,0xc00000000401a000,0x40040000040040,0x400400000400,0x4000003000003,0x69e00300069e0,0x300000369e00300,0x469e00369e69e004]),l2C 103 6 1 [w380,w510,k17,k18,w682] 0xa1e,l2C 119 7 0 [w806,w779,w840,k317,k318,k319,w855] (fromWords [0x422fa08304d08,0x304d08308301204f,0x1204f0120120830,0x8308301239f0853a,0x10850340342463a0,0x2460420420422460,0x4208308308308308,0x3042a1b08329c042,0x1229c04a39e0280,0x8902808902802803,0x4028042326028326]),l2C 103 5 0 [w856,w380,w510,k17,k18,k283] 0x4000,l2C 103 6 0 (w856::w380::v26) (fromWords [0xa2100000,0x4004004004004004,0x40040030030030,0x300300300300300,0x4004004004003004,0x120120120120126,0x9e01201201201201,0x2012012012004012]),l2C 103 6 1 (w856::w380::v26) 0xa22,l2C 119 8 0 (w806::w779::w840::v42) (fromWords [19716,0xd04d04da0a04f6a0,0x4f04d04d04d04d0,0x4d04d6a004da0a03,0x458303404d04d04d,0x4d04f03400404fa,0xa042a23a20a1f04,0x204d04d04d04da1c,0x4d04f0426a00126,0xa004f08508526da0,0xa089a0108904d04d,0x4d04d04f0890030,0x4f034a19089a169c,0xb089042089028089]),l2C 118 5 0 [(l2Pl l2M40 33982040),w858,k219,k220,w857] (fromWords [0xa70a70000000000,0x2802800300300,0x3003000000000000]),l2C 118 5 0 [w796,k217,w858,k219,w860,w857] 0x0,l2C 118 5 0 [w796,w858,k219,k632,w857] (fromWords [0x1802801802800000,7164035075,0x281ab0180030180,0x300300000300000,12288]),l2C 118 5 0 [w796,k217,w861,k220,w857] (fromWords [0x52052006006000,0x20a20a0030030,0x300000000300,12291]),l2C 118 6 0 [w796,k217,w858,k219,k220,w857] (fromWords [6444023808,447752192,0x30280281ab0031ab,0x3003003000003a,0x2800002800302800,0x3003000003a27003,0x30000030180180,0x51f000a2600300,0x3003003000a25]),l2C 118 6 1 [w796,k217,w858,k219,k220,w857] 0xa29,l2C 118 5 1 [w796,k217,w861,k220,w857] 0xa28,l2C 54 3 1 [(l2Pl l2M59 294984),k533,(l2Pl l2M59 71303192),(l2Pl l2M59 122028120)] 0x0]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB49 : Array L2Cell := #[l2C 119 7 0 [w806,k315,w779,k317,w866,k319] (fromWords [0xa2c00a00a00,0xa00aa2b00a00a016,0x19c01215d0120128,0xa815d01301319d00,0xa00a15d04500a00a,0x2b02b02b02b02b0,0x2b02b02b02b02b02,0xb02b02b02b02b02b,0x2b02b01202b0030,0x5200305200305200,0x305200a00a00a00a,0x300a15d0120120,0x1200315d02b02b02,0xb02b02b02b00302b]),l2C 117 6 1 [w786,w785,k197,k198,k199,w867] 0x55601d,l2C 119 8 0 [w806,k315,w779,k317,(l2Pl l2M51 105253917),k318,k319] (fromWords [0x45045045045,0x12040012012012a,0x2e01204004502f04,0x502f045045045045,0x12a2d04502f0050,0x5005005a2a00504,0x5045045045045045,0x504500504219c0,0x120420120125b504,0x2045045045045045,0x450120450050051,0x9d00500500504200,0x50050050d30d30d3,0xd30450450450450,0xd30d30d30850d30d,0x30d30850d30d30d3,0xd30d30d30d30d30,0xd30d30d30120d36a,0xd3003276003276,0x450450450450120,0x1227605301200327,0x6053005005005005,0x30050420122760,0x120032760d30d30d,0x30d30d30d30030d3]),l2C 23 4 0 [w16,w869,w14,k60] 0x8008008008000000,l2C 23 4 1 [w16,w869,w14,k60] 0xa30,l2C 87 6 0 [w94,w92,(l2Pl l2M28 493065),k130,k131] (fromWords [0x44a3104400d0,0xd00d00d08d08d00,0xd08d016016016016,0xa3101604401608d0,0x1601604408d01d04,0x408d01d08d006006,0x60060440060060,0x4400d00d00d00d00,0x600d016016016016]),l2C 85 5 0 [w87,w84,k84,k85,w871] (fromWords [0xd00d00,0x8000008000000,0x800100800100d0,0xd00d00d00001700,0x1700000000d000]),l2C 85 5 1 [w87,w84,k84,k85,w871] 0xa3347f,l2C 87 5 0 [w94,w872,w177,k130,k131,k172] 0x4400000d01600000016a,l2C 87 6 0 [w94,w872,w177,k130,k131] (fromWords [0x44a3504400d00d00,0xd00d04408d00d044,0x16016016016a340,0x1601602b0160161d,0x9016006006006006,0x4400600604400d0,0xd00d00d00600d01,0x6016266016016235]),l2C 85 4 0 [w87,w873,k84,w88,k152] 0x1001008000,l2C 85 5 0 (w87::w873::v0) (fromWords [0xd00d001001000,0xa3700000d00800d0,0x800d00844600d00,53248]),l2C 85 5 1 (w87::w873::v0) 0xa38,l2C 85 4 1 [w87,w873,k84,w88,k152] 0xa37,l2C 87 6 0 [w94,k128,w872,w92,k130,k131,k172] (fromWords [19,0x16a3a0130140,0x160000722ff00016,0xa00008da35039a31]),l2C 21 3 1 [(l2Pl l2M7 131073),w12,w11,k25] 0x0,l2C 87 7 0 (w94::k128::w872::v3) (fromWords [0xa3c013a3b01301,0x6016016016a39016,0x130130160160160,0x1301301608401601,0x6016a34016072016,0x2b0160131d90130,0x8d08d08d08d08d08,0xd08d08d08d08d08d,0x8d08d01608da360,0x8d08d08d08d08d01,0xd01d08d01608da32,0x8d01d0060060060,0x601300600601301,0x6016016016006016,0x160160162660160,0x601623508d08d08,0xd08d08d08d00608d]),l2C 87 7 1 (w94::k128::w872::v3) 0xa3d01d,l2C 118 5 0 [w796,w794,k508,(l2Key l2M40 134224896),k632] (fromWords [0x600600000000,0]),l2C 118 6 0 [w796,w794,k508,k220,k632] (fromWords [40,0x280280000060540,0x600600000600,0x6000006006000003,0x30008a80030,0x8a80030068a800,0x38a88a8006000000,0xa3f0000,0x79100000600000,0x60030008a8003]),l2C 118 6 1 [w796,w794,k508,k220,k632] 0xa40,l2C 119 7 0 [w806,k315,w779,k317,w853,k319,w855] (fromWords [0x4209618b02f02,0xe02f01601601200a,0x1200a0120120160,0x1220c18b20c04204,0x204220c04202e02e,0x1c00420121c01ac0,0xad1ac0ad1ac1ac1a,0xc1ac1ac1ac0421ac,0xa1b1ac02817f0281,0x7f02802804232502,0x83251ac1ac1ac028]),l2C 118 5 0 [k659,w796,w794,k508,k220,w860] 0x6000000,l2C 118 6 0 [k659,w796,w794,k508,k220] (fromWords [0x600600600600,0x3003003003006006,0x60060030060000,0xa4300000600600,0x6006003003003003,0x280280280280280,0x280288a802802800,0x6028028028028028]),l2C 118 6 1 [k659,w796,w794,k508,k220] 0xa44,l2C 119 6 0 [w806,k315,w779,w853,w866,k319,k841] 0x20c20c0160160002ea,l2C 119 7 0 [w806,k315,w779,k317,w853,w866,k319] (fromWords [0x20c00000020c00,0x1600001600a19d,0xaa4601619c0160,0xa01600a00a00a00,0xa0168a801319d19d,0x4504515d00a20e0,0xad20e0ad20e02b20,0xe02b20e20e20e016,0x617f00617f0160,0x5200601600a00601,0x600620e20e20e006]),l2C 118 5 0 [w796,k217,w794,w877,k220,w860] 0x6000052000,l2C 118 6 0 [w796,k217,w794,w877,k220] (fromWords [0x60060060060,0x600300600305200,0x305200628b006006,0x8a828b0060540520,0x600628b05200628,0xb006006052000000,0xa480000060060060,0x605200300305228,0xb00600600600628b]),l2C 118 6 1 [w796,k217,w794,w877,k220] 0xa49,l2C 119 7 0 [w806,k315,w779,k317,w853,k319,k841] (fromWords [0xa1f600,0x16000016000000,0x20c09220c00a00a0,0xa00a00aa4600aa2,0xb012042012042012,0x120000128a80410,0x4100a01220d0ad20,0xd0ad20d20d20d20d,0x20d01200317f0031,0x7f00300300a00301,0x200320d20d20d003]),l2C 119 7 0 [w806,k315,w779,k317,w853,k319,(l2Pl l2M51 252059505)] (fromWords [0x1609620c18b2,0xc01620c01600000,0xa00000a000000016,0x1418b18b0160,0x2e02e02e20f0ad20,0xf0ad20f20f20f20f,0x20f01600617f0061,0x7f00600601600601,0x600620f20f20f006])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB50 : Array L2Cell := #[l2C 119 8 0 [w806,k315,w779,k317,w853,k319] (fromWords [658433,0x6a4c016a0c00aa4b,0xa016a4a00aa47a,0x2d00aa0c042a45a4,0x2a4104202f02f02f,0xa04201200a0ad0,0xad0ad0ad0ad0ad0a,0xd0ad0ad0ad0ad0ad,0xad0ad0ad0ada1c0,0xada0c17f9b817f01,0x617f00617f00a17f,0x300a0429b817f0,0x289b817f0ad0ad0a,0xd0ad0ad0ad9b80ad]),l2C 87 6 0 [k128,w92,(l2Pl l2M28 83205),k130,k131] (fromWords [0x14014014014,0x140140140140060,0x600600601601601,0x6016008008008008,0x80080060080140,0x1401401401401401,0x6396016016016016,0x140140140140080,0x800800801601601,0x6016016016008016]),l2C 87 6 0 [w94,w92,(l2Key l2M28 361992),k130,k131] (fromWords [81940,0x140140140720720,0x7207207200807201,0x601607201d07201d,0x720720140140140,0x1401407201601601,0x6016014014014014,0x60060060060720,0x7207207200800800,0x6072016016016016]),l2C 87 6 0 [w94,k128,w92,w881,k131] (fromWords [0x14014014014,0x140140140140140,0x1401639501601601,0x6016014014014014,0x80080080080160,0x1601601601601600,0x8016014014014014,0x60060060060160,0x1601601600800800,0x8008008008006008]),l2C 87 6 0 [w94,k128,w92,k130,w881,k131] (fromWords [5394662288,0x1401401401401439,0x5072014014014016,0x1da01602b0160160,0x1601601600801d00,0x801d008008008008,0x160160160080062,0x1e00623400600600,0x6006008008008006]),l2C 87 7 0 (w94::k128::k784::v3) (fromWords [0x14014014014014,0x140140140140140,0x1601601601601601,0x4084014014a51014,0xa5001416e0140720,0x72014a4f01400601,0x4a4e072072072072,0x720720720720720,0x7207207207201607,0x2072014014014014,0x60060060060160,0x1601601607207207,0x2072072072006072]),l2C 87 7 1 (w94::k128::k784::v3) 0xa5201d,l2C 85 4 0 [w87,k492,k84,w86,w88] 0x8008001000,l2C 85 5 0 [w87,w84,k492,k84,w88] (fromWords [0x1001008449000,0x8008008000a540,0x800d00800800800,0x8000000000]),l2C 85 5 1 [w87,w84,k492,k84,w88] 0xa55,l2C 119 8 0 [w806,k315,w779,k317,k318,k319,w855] (fromWords [0x42042096,0x2e02e02e02f02e0,0x2e02e02f02e02e02,0xe02e02e02e8aa56b,0x1400058aaa2e1400,0x5040a561408aa8a,0xa14002e02e02e02e,0x2e02e8aa02e0400,0x4018b04004004204,0x204004004202e02e,0x2e02e02e02ea42a,0x4102e140042a3901,0x25b514004a04a04a,0x8504a04a04a0850,0x4a04a04a04a04a04,0xa02e02e02e02e04a,0x4a04a04a04a04a0,0x4a04a04aa2004aa1,0xf04a9bd5c325d053,0x9bd47225d053040a,0xf25d9bd9bd25d02,0xe02e02e02e14025d,0x314004255f25d0,0x289cf25d04a04a04,0xa04a04a04a9bd04a]),l2C 102 5 0 [w416,k70,w883,k72] (fromWords [0x300300300300,0x3003003003003003,0x30030000000000,0,0x3003003003003003]),l2C 102 5 1 [w416,k70,w883,k72] 0xa58,l2C 102 5 0 [w884,k70,w456,k72] (fromWords [0x300300300300,0x3003003003003003,0x30030030030030,0x300300300000000,0]),l2C 102 5 1 [w884,k70,w456,k72] 0xa5a,l2C 119 8 0 ((l2Pl l2M51 33947665)::w806::k315::w779::v42) (fromWords [0x96096096,0x9604025c01225c0,0x9609609609609609,0x6012096040040042,0x420420400400960,0x9609609609609604,0x2a4509625c042042,0x4201225c0af0af0,0xaf0af09609609609,0x60af0af0af0af0af,0xaf0af0af0af0420,0xafa230af0af0af0a,0xf0af26d26d0af042,0xafa5b0af3920402,0x8a02828a09609609,0x609625c28a01225c,0x4204228a0420282,0x8a0af0af0af0af0a,0xf0af0280af042042,0x28a29204202828a3,0x9104202e04209602,0xf09602f096096096,0x96042a5909602f2,0x5c19d04204204201,0x225c393040394040]),l2C 21 2 1 [w12,w367,k25] 0x0,l2C 85 4 1 [w87,w84,w81,w335,k85] 0x0,l2C 85 4 1 [w87,w84,w81,k323,k152] 0x0,l2C 87 6 0 [w94,k128,w92,k130,w176,k514,k131] (fromWords [0x140000140000,0x14a5f295a5ea5,0xd0160002b40009da]),l2C 21 3 1 [w12,w11,(l2Key l2M7 4194320),k25] 0x0,l2C 85 4 0 [w87,w84,k323,w86,k152] 0x800800d000,l2C 85 5 0 [w87,w84,k84,k323,k152] (fromWords [0x8008008008,0x100800800800d0,0xd008449000a6200,0x8000000000]),l2C 85 5 1 [w87,w84,k84,k323,k152] 0xa63,l2C 87 6 0 (w94::w92::w177::v43) (fromWords [0x7207a07a,0xa6407a18c5e01b90,0xd07a08401d01b01,0xd07a01607a07a07a,0x1b01b0160000840,0x8407a00607a23600,0x61f800d006006016]),l2C 85 4 1 [w87,w84,k323,w86,k152] 0xa62,l2C 87 6 0 [w94,k128,w92,k130,k514,w208,k131] (fromWords [0x140140130001b9a6,0x63050000161b6000]),l2C 21 3 1 [w12,(l2Key l2M7 4194308),w11,k25] 0x0,l2C 87 7 0 (w94::k128::w92::v43) (fromWords [5127,0x2014014014014014,0xa640140140140141,0x8c0145e00141b901,0x4014016014014014,0x1401401401ba680,0x16a6701608408408,0x4084084084084084,0x8401d0840840840,0x1d08408408408408,0x4084084084084a65,0x840840140140140,0x149c001401401401,0x42360145dd0141f8,0xa61006a600060160,0x600601608408408,0x40840840849dc084]),l2C 87 7 1 (w94::k128::w92::v43) 0xa6901d,l2C 117 5 0 [w785,k197,k361,w888,k199,w835] 0x9f09f0000002b5,l2C 117 5 0 [w786,w889,w785,k361,w888,k199] 0x7700101723503a000000]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB51 : Array L2Cell := #[l2C 117 5 0 [w786,w785,k197,w888,w890,k199] 0x77000077001101,l2C 117 5 0 [w786,w785,k361,w888,k199,k373] 0x1709f00009f001000,l2C 117 6 0 [w786,w785,k197,k361,w888,k199] (fromWords [0x9f000000,0x9f00100010121e0,0x1a6e01721e21e03,0xa03a7ff077000077,0x1a6da6c001000a,0x6b0011f900110100,0x110100103a0009ef]),l2C 117 6 1 [w786,w785,k197,k361,w888,k199] 0xa6f01d,l2C 117 5 0 [w786,w785,(l2Pl l2M38 33703205),k361,k199] (fromWords [0x1f92340770000770,0x771d908d00000000,0x77077077077]),l2C 117 5 0 [w786,w889,w811,k361,k199] (fromWords [0x10010770003020,0x7700007700000000,0x772b7077077]),l2C 53 3 1 [w834,(l2Pl l2M37 33685505),w833,k346] 0x0,l2C 117 5 0 [w786,w889,w785,k361,k199,w835] (fromWords [0x107700000007700,0x3b000000000]),l2C 117 5 0 [w786,w889,w785,k361,k199,w894] 0x77000001008072000039,l2C 117 6 0 [w786,w889,w785,k361,k199] (fromWords [423,0x5001077077077077,0xa390770770010770,0x8d07707707707707,0x7077077077a34077,0x8d01d08d01d08d0,0x7707708d01d01a1d,0x901a000000a74a73,0x1000a6c0010770,0x77077077a7207707,0x7077077077a71077]),l2C 117 6 1 [w786,w889,w785,k361,k199] 0xa76,l2C 119 6 0 [w806,k315,w779,k680,w866,k319,k841] (fromWords [0x1615e00015e04,0x501301315d000013]),l2C 119 6 0 [w806,k315,w779,k317,w866,k319,(l2Key l2M51 255860604)] 0x15e15e00009800002b,l2C 119 7 0 [w806,k315,w779,k317,k680,w866,k319] (fromWords [93952409601,0x5e000013a7901315,0xd19c00aa7801619c,0x19c0450450125b50,0x1319d01301301315,0xd01315d00a15d00a,0xa00a1c60a81c60,0xa81c602b1c602b1c,0x61c61c61c60121c6,0x30860030860130,0x5200301300a00301,0x20031c61c61c6003]),l2C 117 5 0 [w786,w785,w784,k361,k744,k199] 0x770002b4000,l2C 69 3 1 [w139,(l2Pl l2M1 134234369),w138,k4] 0x0,l2C 117 6 0 [w786,w785,k197,k361,k744,k199] (fromWords [0x7209f09f00,0x9f18c0001b909f,0x9f09f004a6409f0,0x9f18c18c09f0045e,0x1b908408409f077,0x9f09f09f01b0040,0x407707709f00009,0xf236a7c1f8004a7b]),l2C 117 6 1 [w786,w785,k197,k361,k744,k199] 0xa7d01d,l2C 117 5 1 [w786,w785,k361,k405,k373] 0x9d7,l2C 117 5 1 [w786,w785,k361,(l2Key l2M38 205528080),k199] 0x5e9,l2C 117 5 0 [w786,w785,w899,k199,k373] (fromWords [0x1523a20013000010,0x107707700400400,0x116a000000000000]),l2C 117 5 1 [w786,w785,w899,k199,k373] 0xa81,l2C 118 5 0 [w796,k217,w817,k632,w857] (fromWords [0x1820a01820a01800,8757719562,0x30030030000,0x300000000000000,0x3003003000000]),l2C 118 5 1 [w796,k217,w817,k632,w857] 0xa83,l2C 117 5 1 [w786,w785,k361,k744,k373] 0xa64,l2C 117 5 1 [w786,w785,k361,k199,k373,w867] 0x39,l2C 119 7 0 [w806,k315,w779,k680,k319,k841] (fromWords [0x50051f615e041,0x2f04104102f15e0,0x1301304115e01302,0xd01215da8601215d,0x15ea850128aaa841,0x5e013a82012a78a2,0xb0130cd0cd0cd0cd,0xcd0cd0cd0cd0cd0,0xcd0cd0cd0cd0cd0c,0xd0cd0cd0cd0cd0cd,0xcd6a00cd0cd02da,0x801440009fd14415,0xea7f144a03a02144,0x131446c11440121,0x440031440cd0cd0c,0xd0cd0cd0cd9e10cd]),l2C 117 5 0 [w786,w785,w784,k361,k199,w894] 0x8101000101000001,l2C 117 5 0 [w786,w785,k197,k361,w835,w894] 0x101303101000000,l2C 117 5 0 [w786,w785,k197,w890,k199,w894] 0x9f09f000077001,l2C 117 6 0 [w786,w785,k197,k361,k199,w894] (fromWords [18399391,0x16d09f00109f0010,0x816d16d00103903,0x903993a077000077,0x7c3001a8aa750,0x100010100010100,0xa89001000001a88]),l2C 117 6 1 [w786,w785,k197,k361,k199,w894] 0xa8b01d]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB52 : Array L2Cell := #[l2C 117 5 0 [w786,w785,w900,w784,k361,k199] (fromWords [93456,0x10000000012b4000]),l2C 97 3 1 [w529,(l2Key l2M4 134217984),w528,k13] 0x0,l2C 117 6 0 [w786,w785,w900,k197,k361,k199] (fromWords [0x9f00109f,0x9f09f03909f09f1,0x6d16d09f0390391b,0x909f09f000001a8e,0x109f16ea8e0,0x7209f9c700000100,0x1a8d09f2360001f8]),l2C 117 6 1 [w786,w785,w900,k197,k361,k199] 0xa8f01d,l2C 119 8 0 [w806,k315,w779,k317,k680,k319] (fromWords [0xa90013a,0x8c01300500500500,0x5a8700502f02f02f,0xa7e0128aa0120136,0xb7012a7aa2d01300,0x5005a77005005005,0xa80a80a80a80a80,0xa80a80a80a80a80a,0x80a80a80a80a80a8,0xa80a80a86a00a80,0xa8a14086a0408601,0x3086a70086005005,0x50059fe0050120,0x860030860a80a80a,0x80a80a80a89e40a8]),l2C 119 7 0 [w806,k315,w779,k317,k318,k319,k841,w841] (fromWords [0x2a22a21ab00,0x1202d14c000]),l2C 119 8 0 [w806,k315,w779,k317,k318,k319,k841] (fromWords [0x50051f6041,0x4104102f0410410,0x4102f04104104104,0x1041041005040092,0x50400050050050,0x500504104104104,0x1041041005a87041,0x2d5ed0120428aaa,0x2e012042040a6401,0x28aa8aa040041041,0x41041041041a4b0,0x41005005005005a2,0xa0050b60b60b6085,0xb60b60b60850b60,0xb60b60b60b60b604,0x10410410410b60b6,0xb60b60b60b60b60,0xb60b60b60b66a00b,0x60b602d5e914c053,0xa9248214c0530409,0xd714ca06a0514c04,0x1041041041005005,0x50059b20050121,0x4c00314c0b60b60b,0x60b60b60b69e60b6]),l2C 119 8 0 [w806,k315,w779,k317,k318,k833,k319] (fromWords [342432,0x509209209209209,0x209209209209202f,0x9209209202f0050,0x500500504000500,0x5005040041092092,0x920920920920050,0x92040040040040a5,0x6040040040040096,0x405f90403940920,0x92092092092092a0,0xc092005005005005,0xe80e80e80e80e80,0xe80e80e80e83970e,0x80e80e8399092092,0x920920e80e80e80,0xe80e80e80e80e80e,0x8a0a0e80e8040040,0x2a50409c72a50400,0x402a521d0405f62a,0x5398092092092092,0x50050050050122,0xa50032a50e80e80e,0x80e80e80e89ea0e8]),l2C 119 9 0 (w806::k315::w779::v42) (fromWords [752,0x2f02f02fa94005a9,0x300502f02f02f02f,0x2f02fa9102fa6aa,0x5ca57a5302f02f02,0xf02f02f02fa4d02f,0x5a3ea2f0050850,0x8508508502f02f02,0xf02f085085085085,0x85085085085085a,0x24085085a15053a0,0x805302f02f02f02f,0x50539ff0059fc0,0x539f205308508508,0x50850850859eb085]),l2C 119 9 1 (w806::k315::w779::v42) 0xa95,l2C 91 6 0 [w98,w101,w133,k141,k142] (fromWords [0x600600600,0x6016016016016016,0x160060060060060,0x1601601601601601,0x601603c01600d00d,0xd00d00d00d00d0,0xd00d00d00d00d00,0xd00d016016016016]),l2C 91 6 1 [w98,w101,w133,k141,k142] 0xa97,l2C 123 7 0 [k267,w907,w906,k270,k271,w903] (fromWords [0x3203203203203203,0x2032032032032010,0x100100100320320,0x3203203203201003,0x2010010010010042,0x101321323270730,0x7307307303203203,0x2032010010010010,0x730730730730730,0x7307307307307307,0x3055073073055055,0x550550320320320,0x3201001001001005,0x5055055055042055]),l2C 123 7 0 [k267,w907,k270,k271,k272,w903] (fromWords [1,0x3204227b03203203,0x2032032032032032,0x320320100100100,0x1001001001001001,0x10032032032032,0x320320100320730,0x7307307307307307,0x3073073073032032,0x320320100100100,0x1007307307307307,0x3055073073055055,0x550550550550550,0x5505505503203203,0x2032010010010010]),l2C 123 7 0 [k267,w907,w906,k270,k271,k272,w903] (fromWords [0x4227b03203603,0x2036032032032032,0x320320320320100,0xe01000e01001001,0x10032032032010,0x100100100100420,0x1001013232713213,0x2132132042042132,0x1320731450731450,0x7307307307307307,0x3073073073073055,0x730551920551920,0x5505505505505505,0x5055055042055055]),l2C 121 6 0 [w914,k296,w912,k298,k299] (fromWords [852176,0xd00d00d00d00d00,0xd00d00d034034034,0x340040040040040,0x3403403403403403,0x4022022022000000,0xd00d00d0,0xd00400400400403,0x4034034034034034]),l2C 121 6 1 [w914,k296,w912,k298,k299] 0xa9c,l2C 123 8 0 [k267,w907,w906,k270,k271,k272] (fromWords [0x360360360360360,0x3603603600e00e00,0xe00e036036036036,0x3603600e03600e0,0xe00e00e00ea9d00,0xe00e13285104284f,0xa9ba9aa991321451,0x4514514503603603,0x603600e00e00e00e,0x1451451451451451,0x4514514514519214,0x5145192192192192,0x3603603603600e0,0xe00e00e19219219,0x2192192a98192192]),l2C 123 8 1 [k267,w907,w906,k270,k271,k272] 0xa9e,l2C 127 7 0 [w921,w920,w919,w918,w917,w916,w915] (fromWords [0x28c28c2273,0x3022733022722725,0xf32f25f32f25f25f,0x22722722725f0343,0x2e0f43a532e2123a,0x628c24932d24932d,0x2492492492492492,0x490be28c0be28c3a,0x428c22722725f25f]),l2C 127 8 0 [w920,w919,w918,w917,w922,w916,w915] (fromWords [4145,0x33a8212aa021215,0x42120642120be0be,0xbe0be0be0be0be0,0xbe0be0be0be0be0b,0xe0be0be0be0f70f7,0xf70f70f70f70f70,0xf70f70f70f70f70f,0x70f70f70f70f70f7,0xbe0be0be0be0be0,0xbe0f70bea0a04b04,0xb04b21204b04a04b,0x4b2122122120730,0x4b2122120be0be0b,0xe0be0f70f70f70f7,0x11b11b11b11b11b1,0x1b11b11b11b11b11,0xb11b11b11b11b11b,0x11b11b0be0be0be0,0xbe0f70f70f70f711,0xb11b11b11b11b11b]),l2C 127 9 0 [w920,w919,w923,w918,w917,w922,w916] (fromWords [0xe11803dd,0xe00e00e00e00e00,0xe00e00e00e00e00e,0xe00e00e00eb0eb,0xeb0eb0eb0eb0eb0,0xeb0eb0eb0eb0eb0e,0xe00e00e00e00e0,0xeb0e00eb0eb0eb0,0xeb0eb1030eb0eb10,0x3103103103aa1103,0x1031031031031030,0xe11031030e10b711,0x80b70b71180e10e1,0x1450b70e10e10e00,0xe00e00e00eb0eb0e,0xb0eb103103103103,0x1601601601601601,0x601601601601600e,0xe00e00e00eb0eb,0xeb0eb1031031031,0x310310316010316,0x160160160160160]),l2C 127 9 0 [w920,w925,w919,w923,w918,w917,w922,(l2Pl l2M78 438804315)] (fromWords [14,0x114540b0a20a20a2,0xd80a20a20a20d80,0xa20a20a20a20a20a,0x20a20a20a20a20aa,0xaa0aa0f00aa0aa0,0xaa0f00aa0aa0aa0a,0xa0aa0aa0a20a20a2,0xa20a20a20aa0a20,0xaa0aa0aa0aa0aa0b,0x30aa0aa0b30b30b3,0xef0b30b30b30ef0,0xb30b30b30b30b30e,0x10b30b30e10e140c,0xe10e10e11450e10,0xe10e10a20a20a20a,0x20a20a20aa0aa0aa,0xaa0aa0aa0b30b30,0xb30b30b30b32df13,0x13493490e10e10e1,0xb70b70e10a20a20,0xa20a22df0a20aa0a,0xa0aa0aa0aa0aa0b3,0xb30b30b32df0b30,0xb70b70b712212212,0x2163122122122163,0x1221221221221221,0x220a20a20a20a20a,0xa0aa0aa0aa0b30b3,0xb30b30b30b31220,0xb312212212212212,0x2122122122122122]),l2C 127 8 0 [w920,w925,w919,w918,w917,w922,w927,w926] (fromWords [0x7340803,0x43483480b30b31d4,0xc21d40c21d41d41,0xd41d42300f82300f,0x82302301d41d41d4,0x2302464092460730,0x730731d41d423023,0x4908f08f24a24a,0x3473471d424a2302,0x300a90a927913027,0x9130279279279279]),l2C 127 9 0 [w920,w925,w919,w918,w917,w922,w927] (fromWords [14,0xf0ef4060c20c20c2,0xc20c20c20c20c20,0xc20c20f80f80f80f,0x80f80f80f80f80f8,0xf80c20c20c20c20,0xc20c20f80c2a0a07,0x3aa40730e10e10e1,0xe10c20c20c20c20,0xf80f80f80f806406,0x40640640640640e1,0xe10e10e10e10e10,0xc20c20c20c20640c,0x20f80f80f80f80f8,0xf80ee0ee4071301,0x3013013013013013,0x1301301300c20c2,0xc20c20f80f80f80,0xf813013013013013,0x130130130130130]),l2C 127 10 0 (w920::w925::w919::w923::v44) (fromWords [0xd80d80,0xd80d80d80d80d80d,0x80f00f00f00f00d8,0xd80d80d80d80d80,0xf00d80f00f00f00f,0xf00ef0f00f00ef,0xef0ef0ef0efaa50,0xef0ef0e1145aa30e,0x10d80d80d80d80f0,0xf00f00f00ef0ef0,0xef0ef0e118018018,0xaa20e10d80d80d8,0xd81800d80f00f00,0xf00f00f00f00ef0e,0xf0ef0ef1800ef118,0x11840a1631631631,0x630d80d80d80d80f,0xf00f00f00ef0ef,0xef0ef0ef0ef1630,0xef16316316316316,0x3163163163163163]),l2C 127 6 0 [w930,w925,w918,w917,w929,w922,w928] 0x0,l2C 127 6 0 [w930,w918,w917,w932,w929,w922,w931] 0x28,l2C 127 7 0 [w930,w925,w918,w917,w929,w922,w931] (fromWords [2,0x803d03d03d03d52e,0x52e52e00200252e0,0x2aa805505505596,0x3aa703d791055055]),l2C 127 6 0 [w930,w918,w917,w932,w929,w922,w915] 0x0,l2C 127 7 0 (w930::w925::w918::w917::w929::v45) 0x3d028080aaa,l2C 127 5 0 [w934,w918,w917,w932,w933,w915] 0x0]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB53 : Array L2Cell := #[l2C 127 6 0 (w930::w934::w918::w917::v46) 0xaac,l2C 127 7 0 (w930::w934::w925::w918::w917::v45) 0x28aad04a96304a470791,l2C 127 6 0 [w930,w925,w918,w917,w935,w922,w931] 0x0,l2C 127 6 0 [w920,w930,w918,w917,w932,w922,w926] 0x0,l2C 127 7 0 [w920,w930,w925,w918,w917,w922,w931,w926] 0x4aab0aaf,l2C 127 6 0 [w920,w930,w918,w917,w936,w922,w915] 0x0,l2C 127 6 0 [w920,w930,w925,w917,w937,w922,w915] 0x0,l2C 127 6 0 [w920,w930,w925,w918,w938,w922,w915] 0x0,l2C 127 7 0 [w920,w930,w925,w918,w917,w922,w915,w928] (fromWords [287659,0x402eab3043ab2aa7]),l2C 127 7 0 (w920::w930::w918::w917::w939::v45) 0x280283cb03d,l2C 127 5 0 (w930::w941::w940::v46) 0x0,l2C 127 5 0 [w930,w918,w941,w932,w915,w942] 0x0,l2C 127 6 0 (w930::w918::w917::w941::v46) 0xab8ab7,l2C 127 6 0 [w920,w930,w918,w917,w932,w933,w915] 0x963aac,l2C 127 5 0 [w920,w930,w940,w932,w915,w942] 0x0,l2C 127 6 0 (w920::w930::w917::w940::v46) 0x97fabbab7,l2C 127 6 0 [w920,w930,w918,w917,w932,w915,w942] 0x97fabbab8,l2C 127 6 0 [w920,w930,w918,w917,w932,w922,w943] 0x0,l2C 127 7 0 (w920::w930::w918::w917::v46) (fromWords [0x281950800681951,0xca97fabe195abd33,0x5335002002abc002,0x963ab0195aba1951,0x95195aadaaa19519,0x5195195ab9195002]),l2C 127 7 0 (w920::w930::w918::w917::w932::v45) 0x2808003daaaaa8,l2C 127 8 0 (w920::w930::w925::w918::w917::v45) (fromWords [0x583b10282a90280,0x282a952e2ab52e2a,0xb52e2ab52e2ab2a9,0x52e0022aa0022aa0,0x22aa0022aa00200,0x252e002ac0178abf,0xab61781781789632,0xa8ab52a89632a8ab,0x12a82a9791178178,0x3d03d03daaeaab3,0x34aab03daa905803,0xd05803d52e03d002]),l2C 127 5 0 [w934,w918,w917,w936,w929,w922] 0x0,l2C 127 5 0 [w934,w925,w917,w937,w929,w922] 0x0,l2C 127 5 0 [w934,w925,w918,w938,w929,w922] 0x0,l2C 127 6 0 [w934,w925,w918,w917,w929,w922,w928] 0x463ac4090ac32c6ac2,l2C 127 7 0 [w934,w925,w918,w917,w929,w922] (fromWords [0x3d03d03d03d03,0xd03d03d03d21403d,0x5c32145c32145c32,0x1403d22803d22800,0x2002228002002228,0x2140022280020025,0xc300221403d03d3c,0x503d05503d03d03d,0x2140550550550552,0x1422805505522803,0xd03d03d03d5c35c3,0xac55c32145c35c32,0x1422800200222805,0x5055055055055055]),l2C 127 8 0 [w920,w930,w925,w918,w917,w929,w922] (fromWords [0x3d03d0580,0x3d03d03d03d03d1c,0xd03d5c31cd5c31cd,0x5c31cd03d1e703d1,0xe70020021e700200,0x21e71cd0021e7002,0x25c30021cd03d0,0x3d33403d05506805,0x803d03d03d1cd055,0x550550551cd1e70,0x550551e703d03d21,0x303d5c32135c3213,0x5c32131cd2135c31,0xcd1e72130021e705,0x5213055055055213,0x5803d21303d03d0,0x3d5c3ac621303d05,0x803d03d03d05803d,0xaa903d1cd05803d1,0xcd1e705803d1e703,0xd05803d03d055058]),l2C 127 6 0 [w944,w934,w925,w918,w917,w929,w922] 0x0,l2C 127 7 0 [w934,w925,w918,w917,w929,w922,w915] (fromWords [0x2828d28d28d,0x3c403d52e21452e2,0x1428d52e52e52e00,0x2228002228002002,0x200252e0029f82,0x902902905c375bac,0x5ac804a3b0290290]),l2C 127 6 0 [w934,w925,w918,w917,w945,w922,w915] 0x3d,l2C 127 6 0 [w934,w925,w918,w917,w929,w922,w926] 0x0,l2C 127 7 0 [w930,w934,w925,w918,w917,w929,w922,w915] (fromWords [7,0x5baa704a9635c3ac,0xb5c328d791aca3b0])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB54 : Array L2Cell := #[l2C 127 7 0 [w920,w930,w925,w918,w917,w945,w922,w915] 0x3daca2d6,l2C 127 7 0 [w920,w930,w925,w918,w917,w929,w922,w926] 0xacb03daa7,l2C 127 8 0 [w920,w930,w925,w918,w917,w929,w922,w915] (fromWords [0x282652653c7,0x2653c93b305852e1,0xcd52e1cd26552e52,0xe3bd52e0470021e7,0x21e70023310023,0x3100200252e0029f,0x82292293c62293c8,0x229229963213ace2,0x132657919633b2ac,0xd3b422922903d03d,0x3daccac903d0580,0x3daab03daa905826,0x5265aab3ca229229]),l2C 127 5 0 (w934::w925::w946::v47) 0x0,l2C 127 5 0 [w934,w925,w918,w947,w933,w915] 0x0,l2C 127 6 0 (w944::w934::v61) 0xad1ad0,l2C 127 5 0 [w934,w918,w917,w936,w933,w915] 0x0,l2C 127 5 0 [w934,w925,w917,w937,w933,w915] 0x470,l2C 127 5 0 [w934,w925,w918,w938,w933,w915] 0x0,l2C 127 6 0 [w934,w925,w918,w917,w933,w915,w928] 0x28470ad53d2ad42dcad3,l2C 127 5 0 (w934::w948::w918::v47) 0x0,l2C 127 5 0 [w950,w925,w918,w917,w949,w933] 0x0,l2C 127 6 0 (w950::w934::v61) 0xad83d003dad7,l2C 127 6 0 [w934,w925,w918,w917,w949,w933,w915] 0x5c3ad8,l2C 127 7 0 (w934::v61) (fromWords [69139,0x804a04a04a04a01b,0x21501b21501b01b2,0x1501b01b21579356,0xb22b793a2e22b10e,0x22b10e22b21501b2,0x2b01b01b01b79321,0x51970493d1197197,0x4b1972151971971,0x9719721522b19719,0x722badaad9ad6ad2,0x5f10e05f05f2150,0x1b01b21522b79379,0x322b197197197197]),l2C 127 5 0 [w934,w925,w946,w917,w951,w922] 0x0,l2C 127 5 0 [w934,w925,w918,w947,w951,w922] 0x0,l2C 127 6 0 [w944,w934,w925,w918,w917,w951,w922] 0xaddadc,l2C 127 5 0 [w934,w948,w918,w917,w951,w922] 0x0,l2C 127 6 0 [w950,w934,w925,w918,w917,w951,w922] 0x470adf,l2C 127 7 0 [w934,w925,w918,w917,w951,w922,w915] (fromWords [0x3428f03428f1382,0x8f28f3b004a01b01,0xb28f01b01b01b963,0x96396396301b01b0,0x1b9630492db0492d,0xb2dbae0ade03d3c4]),l2C 127 6 0 (w930::w934::w925::w946::v48) 0xadcad0,l2C 127 6 0 [w930,w934,w925,w918,w947,w922,w915] 0xaddad1,l2C 127 7 0 (w930::w944::w934::v62) 0xae3ae2adead23c43b0,l2C 127 6 0 [w930,w934,w918,w917,w936,w922,w915] 0xad3,l2C 127 6 0 [w930,w934,w925,w917,w937,w922,w915] 0x470ad4,l2C 127 6 0 [w930,w934,w925,w918,w938,w922,w915] 0xad5,l2C 127 6 0 [(l2Pl l2M78 46121215),w930,w934,w925,w918,w917,w915] 0x28,l2C 127 7 0 [w930,w934,w925,w918,w917,w922,w915,w928] (fromWords [0xae8ae716cae,0x62dcae5963470ad6]),l2C 127 6 0 (w930::w934::w948::v57) 0xadfad7,l2C 127 6 0 [w930,w934,w925,w918,w917,(l2Key l2M78 402775916),w915] 0x3d,l2C 127 6 0 [w950,w930,w925,w918,w917,w949,w922] 0xad8]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB55 : Array L2Cell := #[l2C 127 7 0 (w950::w930::w934::v62) (fromWords [715950,0xad9aebaea3b003d]),l2C 127 7 0 [w930,w934,w925,w918,w917,w949,w922,w915] 0xaec5c3adaaca,l2C 127 8 0 (w930::w934::v62) (fromWords [5,0xf03427701b0d501b,0xd505f05f0d505f0,0x1b0d57c256b0ea7c,0x2a2e0ea05f0ea05f,0xea0d501b0ea01b0,0x1b01b7c20d506d04,0x926005f05f33d05f,0xd506d06d06d06d0,0xd50ea06d06d0eaae,0xeaedae9ae405f05f,0x5f05f0d501b01b0,0xd50ea7c27c20ea06,0xd06d06d06d04aae1,0x4b04a04b04a05f0,0x5f04b05f05f05f04,0xaadb04b0d504b04a,0x4a01b0d50ea04b0,0x4a04a7c20ea06d04,0xb06d04b04a03d2d6]),l2C 127 6 0 (w920::w934::w925::w946::v48) 0x0,l2C 127 6 0 [w920,w934,w925,w918,w947,w922,w915] 0x0,l2C 127 7 0 (w920::w944::w934::v62) 0xaf1af0ac83b03c4,l2C 127 6 0 [w934,w925,w918,w917,w935,w922,w915] 0x3d,l2C 127 6 0 [w920,w934,w918,w917,w936,w922,w915] 0xac2,l2C 127 6 0 [w920,w934,w925,w917,w937,w922,w915] 0xac3,l2C 127 6 0 [w920,w934,w925,w918,w938,w922,w915] 0xac4,l2C 127 7 0 [w920,w934,w925,w918,w917,w922,w915,w928] (fromWords [0x463af616,0xcaf52dcaf4af3ac5]),l2C 127 7 0 [w920,w934,w918,w917,w939,w922,w915] (fromWords [2,0x83da2d526005a05a,0x2dd05a05a05a05a0,0x29f81952dd2dd19,0x505a1950023dc3db]),l2C 127 8 0 (w920::w934::v62) (fromWords [99624999,0x74e50d54e50d505f,0x5f0d505f4e50d50,0x20020ea0020020e,0xa05f0ea05f0ea0d5,0x20ea0020024e50,0x20d506daf826005,0xf05f33d05f0d506d,0x6d06d06d0d50ea0,0x6d06d0ea96375baf,0x7af205f05f05f05f,0xd54e54e50d50ea0,0x20020ea06d06d06,0xd06d06d06d03dac9,0x3dac605803d03d0,0x5803d05f05805f05,0xf05f0580d505803d,0x3d4e50d50ea0580,0x3d03d0020ea06d05,0x806d05804a04a2d7]),l2C 127 5 0 (w920::w925::w946::v47) 0x0,l2C 127 5 0 [w920,w925,w918,w947,w933,w915] 0x0,l2C 127 6 0 (w920::w944::v61) 0xafbafa04a,l2C 127 6 0 (w920::w930::w925::w946::v48) 0xafa,l2C 127 6 0 [w920,w930,w925,w918,w947,w922,w915] 0xafb,l2C 127 7 0 (w920::w930::w944::v62) 0xafeafdafc03d04a,l2C 127 8 0 (w920::w930::w934::v62) (fromWords [3417968,0x5f01b00200201b01,0xb01b00204926006d,0x6d96375bab5aff0,0x5705f05f0570d501,0xb01b0d50ea002002,0xea06406d06d0649,0x6304a75904a05f05,0xf05f05f05f04a791,0x5f0d504a01b0d50,0xea04a0020ea06d06,0xd06d06d0582d6058,0x4a03d04a04b04a0,0x5804bacc03d5c303,0xdaae03d03d05f05f,0x5f05f0d501b01b0,0xd50ea03d0020ea06,0xd06d06d06d04b2d7]),l2C 127 8 0 (w920::(l2Key l2M78 295498)::v62) (fromWords [404,0x343ad01b1cc01b1,0xcc1941941cc19401,0xb1cc0020021e6002,0x21e61941e61941,0xe61cc01b1e601b01,0xb01b0021cc1ae049,0x3ae1941943af1941,0xcc1ae1ae1ae1ae1c,0xc1e61ae1ae1e604a,0x4b04a04b1941940,0x4b19404a04b1cc04,0xb04a1cc1e604b04a,0x1e61ae04b1ae1ae1,0xae04b04a2d504a03,0xd03d05803d03d058,0x1940581940581cc0,0x5801b1cc1e605803,0xd1e61ae0581ae058]),l2C 127 8 0 ((l2Pl l2M78 1065253)::w930::v62) (fromWords [403,0x343aa01b1cb01b1,0xcb1931931cb19301,0xb1cb0020021e5002,0x21e51931e51931,0xe51cb01b1e501b01,0xb01b0021cb1ad049,0x3ab1931933ac1931,0xcb1ad1ad1ad1ad1c,0xb1e51ad1ad1e504a,0x4b04a04b1931930,0x4b19304a04b1cb04,0xb04a1cb1e504b04a,0x1e51ad04b1ad1ad1,0xad04b04a03d2d503,0xd03d05803d03d058,0x1930581930581cb0,0x5801b1cb1e505803,0xd1e51ad0581ad058]),l2C 127 7 0 [w920,w925,w918,w917,w951,w933,w915] (fromWords [0x4a04a3c23c33c104,0xa01b01b01b01b963,0x96396396301b01b0,0x1b9630492da0492d,0xa2da963963963963]),l2C 127 8 0 (w920::w930::v61) (fromWords [1,0xe04204b04a04a04,0xa01b1ce01b1ce01b,0x1b1ce01b01b1ce8,0xc48c41e88c48c41e,0x810e1e810e1e81ce,0x1b1e801b01b01b8,0xc41ce1960493cf19,0x619604b1961ce196,0x1961961961ce1e81,0x961961e804ab0304,0xb04a04b04a057057,0x3331ce04b04a04a0,0x1b1ce1e804b04a04,0xa8c41e819604b196,0x4b22a04a04b04a0,0x4a79104aadb04b79,0x15c322a79167122a,0x10e22a10e22a1ce2,0x2a01b1ce1e822a00,0x21e819622a19622a]),l2C 127 7 0 [w920,w930,w925,w918,w917,w935,w922,w915] 0x3d2d7af3aaf,l2C 127 7 0 [w920,w925,w918,w917,w951,w922,w915,w926] 0x34080049049,l2C 127 8 0 [w920,w930,w925,w918,w917,w922,w915,w926] (fromWords [0x4b3b20342a,0xc0340342ac01b338,0x1b33801b01b2ac0,0x1b8e03378e03378e,0x8e001b01b01b8e0,0x4924a04904924a0,0x4924a24ab063ccb0,0x604b04a04b2ac04a,0x4a01b04a8e024a2,0x4a04a04a75904ab0,0x5336ab5336aceab1]),l2C 127 8 0 [w920,w930,w925,w918,w917,w951,w922,w915] (fromWords [0x342630342630,0x423be26326333333,0x33b404b01b01b263,0x1b01b3bd01b0479,0x6396396333196333,0x101b01b01b963049,0x2640492643bc2643,0xbf26426404a04bb0,0x604b26326326304a,0xb03b063c02642640,0x4a04a96304aae196,0x39639633b19633b3]),l2C 127 7 0 [w921,w920,w930,w918,w917,w939,w915] (fromWords [479348481,0x4014012012014014,0x140120490490490,0x4902804904204902,0x80281ca247042014]),l2C 127 8 0 [w920,w930,w918,w917,w939,w922,w915] (fromWords [1366793,0x2471ca14d1ca1ca1,0xca0801770140140f,0x50140140f514d14d,0xf514d0140f50400,0xf50400f596d11a96,0xd11a14d11a14d11a,0x4011a04011a0f50,0x1411a01401401496,0xd0f5049049109049,0x4910914d14d1091,0x4d04910904010904,0x1090f51093d90f5,0x11a10904911a12d0,0x49109049049af804,0x91099f812dab612d,0x14d12d14d12d0401,0x2d04012d0f512d01,0x40f511a12d00211a]),l2C 127 6 0 [w920,w930,w925,w940,w915,w942,w956] 0x124c896d97d3d561e33c,l2C 127 6 0 [w920,w930,w925,w957,w940,w915,w942] 0x56b88b]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB56 : Array L2Cell := #[l2C 127 7 0 [w920,w930,w925,w940,w915,w942] (fromWords [11780,0xe15d02e02e02e139,0x4e139139b0c88bb,0xb88b19919904719,0x91990143d4199199,0x19919901b01b2170,0x1b01b21701b21701,0xb21701b21701b217,0x1992171991991992,0x1722d01b21701b01,0xb4e501b21704e22d,0x4e22d52e5c322d5,0x2e6d822d88b22d52,0xe22d19922d19922d]),l2C 127 7 0 (w920::w930::w925::w958::v49) (fromWords [0x1628e01628e15d2,0x8e28e88b88b0433b,0xa3bb02e0142d9014,0x1b01b28e01b01b0,0x1b2d92d901b01b4e,0x501b52e52e52e52e]),l2C 127 6 0 [w959,w920,w930,w925,w917,w940,w915] 0x12,l2C 127 7 0 [w920,w930,w925,w917,w940,w922,w915,w956] (fromWords [0xb0f97f4c8b0,0xb96d97d3d861e33c]),l2C 127 6 0 (w920::w930::w925::(l2Pl l2M78 524163043)::v49) 0x43,l2C 127 7 0 (w920::w930::w925::w957::w917::v49) 0x88b56bb0cb11,l2C 127 8 0 (w920::w930::w925::w917::v49) (fromWords [19,0x90163d6b1288bb10,0x88b1391391391390,0x2eb0e04702e04702,0xe139139047139139,0x13902eb0d04702e0,0x433d70de0142ae13,0x91390471390de0de,0xde0de0470de0de0,0x4701b1ea01b1ea13,0x91391ea13901b1ea,0x1b1ea01b1ea0470,0x2e1ea02e01b0470d,0xe1ea0de0de0de1ea,0x21801b1ea01b01b4,0xe501b1ea52e5c321,0x852e68c218139218,0x13921888b21852e2,0x1804702e21802e52,0xe0470de2180de218]),l2C 127 7 0 [w920,w930,w925,w918,w958,w915,w942] (fromWords [0x2e02e3b83b63b702,0xe97f97f97f97f014,0x2d801401b01b01b0,0x1b2d82d801b01b4e,0x501b52e52e52e52e]),l2C 127 8 0 [w920,w930,w925,w918,w917,w915,w942] (fromWords [0x4704e04202e02e02,0xe05705733202eb14,0x4702e04702e04e1,0xe904e1e997856b1e,0x99785561e904702e,0x1e902e02e02e978b,0xd04719819804719,0x81980143d3047198,0x1980471e91981981,0xe901b01b21601b01,0xb21601b21601b216,0x4702e21602e01b0,0x471e921601b1e919,0x8216198198198216,0x22c01b21601b01b4,0xe501b21604e22c04,0xe22c52e5c322c52e,0x6d822c04702e22c0,0x2e73d0471e922c00,0x21e919822c19822c]),l2C 127 6 0 [w920,w930,w925,w961,w940,w922,w943] 0x0,l2C 127 6 0 (w920::w930::w925::w962::v49) 0x43,l2C 127 7 0 [w920,w930,w925,w918,w940,w922,w915,w943] 0x16043b17043b16014,l2C 127 6 0 [w920,w930,w925,w917,w962,w922,w963] 0x0,l2C 127 7 0 [w920,w930,w925,w918,w917,w922,w963,w943] 0x2eb1996d,l2C 127 6 0 [w920,w930,w925,w917,w961,w922,w956] 0x0,l2C 127 7 0 [w920,w930,w925,w918,w917,w961,w922,w943] 0x43b1bb16,l2C 127 6 0 [w959,w920,w930,w925,w918,w917,w915] 0x0,l2C 127 7 0 [w920,w930,w925,w918,w917,w922,w915,w956] (fromWords [728497,0xb96d97d04a61e03d]),l2C 127 7 0 [w920,w930,w925,w918,w917,w962,w922,w915] 0x433ceb19b17,l2C 127 7 0 [w920,w930,w925,w918,w958,w922,w915,w943] 0x16080014014,l2C 127 8 0 [w920,w930,w925,w918,w917,w922,w915,w943] (fromWords [0x473bd0162a,0xd0160162adb203cd,0xb2004702e0472ad0,0x2eb1f33bb1e33bb1,0xcb1a02e02e02eb18,0x1424b01401424b0,0x1424b24b01b33a01,0xb33a01b01b2ad01b,0x2e01b24b24b01b0,0x1b4e501b52e33952,0xe33952e52e02e52e]),l2C 127 8 0 (w920::w930::w925::w918::w958::v48) (fromWords [0x162610162610,0x4204726126133233,0x202e047b20047261,0x26126102eb14b203,0xb904704797f97f02,0xe02e02e97fb0e97f,0x33197f3310142620,0x1426226226204726,0x23b501b01b26101b,0x1b3b201b3b42622,0x6201b01b4e501b52,0xe52e52e3b152e3b3]),l2C 127 8 0 [w921,w920,w930,w925,w918,w917,w915] (fromWords [90333,0x160dd0121190121,0x190dd01611901601,0x60160120dd147b09,0x2470dd1471471471,0x470dd11914714711,0x91c90571c91c9034,0xf40340f40dd0f43,0xa90dd1190f401211,0x91470f4147147147,0xf412c0340f40340,0x340280340f404204,0x20f40420340f4028,0x12c02812c0dd12c0,0x160dd11912c01211,0x914712c14712c042,0x12c04212c1c90801,0x810dd04204204201,0x60dd119042042119]),l2C 127 9 0 (w920::w930::v62) (fromWords [5,0x7b23181b22047b21,0x47057057047057b,0x1504742f42f08142,0xf42f081057081057,0x8104742f08142f4,0x2fb1342f047064b0,0xa177057057047057,0x470640640640640,0x47081064064081b0,0x804bb0704b057057,0x4b057b0404b0470,0x4b01b04708104b42,0xf08106404b064064,0x6404b058b0204bb,0x1b00af9aef04bac,0xfac7058ac168c058,0x570580570580470,0x5852e04708105800,0x2081064058064058]),l2C 127 8 0 [w920,w930,w964,w918,w917,w939,w922,w915] (fromWords [4,0x224724714d1ca08e,0x1770b81b11b11b11,0xb11b11b11b11b11b,0x11b11ed1ed1ed1ed,0x1ed1ed1b11b11b11,0xed1ed1ed1ed1ed1c,0xa1771ca14d042b09,0x14d14d1ca1ca08e0,0x801ca3e91b01b01b,0x1b01b01b01b01b0,0x1b01b01b01b01ec1,0xb01ec1ec1ec1ec1e,0xc1ec1ec1ec1ec1ec]),l2C 127 9 0 (w920::w930::w925::w964::v57) (fromWords [91243015,0xe08e08e08e0b808e,0x8e08e0b808e08e0,0x8e08e08e08e08e08,0xe08e08e08e08e08e,0x8e0b90b90b910a0,0xb90b90b910a0b90b,0x90b90b90b90b908e,0x8e08e08e08e08e0,0xb908e0b90b90b90b,0x90b90b90b90b9057,0x573e80570570570,0x57042b2305705705,0x7064b25177177057,0x570640800570570,0x8e08e08e08e06408,0xe0b90b90b90b9080,0x800800c10c10c11,0x2f0c10c10c112f0c,0x10c10c10c10c10c1,0x8e08e08e08e0b90,0xb90b90b90c10c10c,0x10c10c10c10c10c1,0xc10c10c10c10640,0xc10c10c10c10c10c,0x110b0c10c110b10b,0x10b16110b10b10b1,0x6110b10b10b10b10,0xb10b08e08e08e08e,0xb90b90b90b910b1,0xb10b10b10b10b10,0xb10b10b10b10b10b]),l2C 127 8 0 (w921::w930::w934::w925::v44) (fromWords [5,0xf1d005f1d005f1eb,0x5f1eb1d016e1eb1,0x6e16e16e0041d005,0xf05f27705f1af05f,0x1d01af1af1af1af1,0xd01eb1af1af1eb27,0x72af05f2772af277,0x5f05f05f05f1d01,0x6e16e1d01eb00400,0x41eb1af1af1af1af,0x13803403413805f0,0x8b05f05f05f08b1d,0x8b0af0af16e1d0,0x1eb08b0af0af0041,0xeb1af08b1af08b0a,0xf03d3aa0af13808b,0xaf08b0af05f2d50,0x341d016e16e1d01e,0xb13803403f0041eb]),l2C 127 9 0 (w921::w920::w930::w925::v44) (fromWords [22279,0xe05707e0570a1057,0xa107e84f0a184f8,0x4f5a084f07e05705,0x718105715405707e,0x15415415415407e0,0xa11541540a118108,0xa05718108a181057,0x8b05708b07e08b1,0x6e07e0a108b0040a,0x115408b154154154,0x8b0ed5a008b5a05,0xa05a0b2708b04208,0xb03408b0570ed057,0xed07e0ed00607e0,0xa10ed0020a11540e,0xd1540ed0425a00ed,0x285a00ed057080b,0x2307e04201607e0a,0x104284f01284f0a1]),l2C 127 9 0 (w921::w920::w930::w925::w964::v44) (fromWords [0x7e07e07e07e07e,0x7e07e07e07e07e0,0x7e07e0a10a10a10a,0x107e07e07e07e07e,0x7e0a107e0a10a10,0xa10a10a10a10a10a,0x1057057057057057,0x57042b230570570,0x5705718105715405,0x707e07e07e07e154,0x7e0a10a10a10a11,0x8118118118108a05,0x73e418108a1813e1,0x8b08b08b08b07e0,0x7e07e07e0a10a10a,0x10a108b08b08b08b,0x8b08b08b08b08b0,0x8b08b08b15408b08,0xb08b08b08b08b0ed,0x8b08b08b08b08b3,0xe308b08b08b3df0e,0xd0ed0ed0ed07e07e,0x7e07e0a10a10a10,0xa10ed0ed0ed0ed0e,0xd0ed0ed0ed0ed0ed,0xed0ed0ed0ed0ed3,0xe20ed0ed0ed3de05,0x708e04207e0b807e,0x7e07e07e07e0b80,0xa13e60a10a10a10a,0x10a13e00573e5057]),l2C 127 10 0 (w920::w930::w925::w964::v44) (fromWords [0xb80b80b80b80b8,0xb80b80b810a10a1,0xa10a0b80b80b80b,0x80b80b810a0b810a,0x10a10a10a10a10a0,0x57b29b28b26b2405,0x70571801800570b8,0xb80b80b81800b81,0xa10a10a10a08a08,0xa3e712f12f12f12f,0xb80b80b80b810a1,0xa10a10a12f12f12,0xf12f12f12f12f12f,0x18012f12f12f12f1,0x2f12f16112f12f16,0x11611611610b80b8,0xb80b810a10a10a1,0xa16116116116116,0x1161161161161161]),l2C 127 7 0 [w921,w920,w930,w918,w965,w916,w915] (fromWords [0x2a72a70163,0x2c0dd27b32c21124,0x832b24832b248248,0x24824822632a2263,0x2a22622622622625,0xe22622622625e329,0x25e32925e25e25e2,0x5e0472a70472a72d,0x22a72d42d2248248]),l2C 127 8 0 [w920,w930,w918,w965,w922,w916,w915] (fromWords [3392,0xd4328211b2b21115,0x4211064211a0c047,0x4704721104702e0,0x4704721121121103,0x20472112110bf0bf,0xbf0bf0bf0bf0bf0,0xbf0bf0bf0bf0bf0b,0xf0bf0bf0bf0bf0bf,0xbf0bf0bf0bf0bf0,0xbf0f60f60f60f60f,0x60f60f60f60f60f6,0xf60f60f60f60f60,0xf60f60f60f60f60b,0xf0bf0bf0bf0f60f6,0xf60f60f61200f60,0xf612012012012012,0x120120120120120,0x1201201201201201,0x2012012012012012,0x1200bf0bf0bf0bf])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2DataB57 : Array L2Cell := #[l2C 127 9 0 [w920,w930,w923,w918,w965,w922,w916] (fromWords [0xdf1802d1,0xdf0870a40870870,0xa40df0df0360870d,0xf0df0d40d40d40d4,0xce0ce0ce0ce0ce0,0xce0ce0ce0ce0ce0c,0xe0ce0ce0ce0ce0ce,0xce0ce0ce0ce0ce0,0xd40ce0ce0d40d40d,0x40d4b2c0d40d40d4,0xd40d40d40df0d40,0xd413a13a13a13a13,0xa13a13a13a13a13a,0x13a13a13a13a0ce0,0xce0ce0ce0d40d40d,0x40d413a13a13a13a,0x13a15513a13a1551,0x5515515515515515,0x5155155155155155,0x1551551551550ce0,0xce0ce0ce0d40d40d,0x40d40d40d41550d4]),l2C 127 8 0 [w920,w930,w925,w918,w965,w922,w927,w943] (fromWords [52641793,0x63413410a00a020c,0x7120c0320320322,0x780d72780d727827,0x8278278014071071,0x24b24b33f33f0820,0x821cf0ec1cf0ec1c,0xf1cf1cf1cf1cf1cf,0x1cf24b1cf1cf22e1,0xcf22e12122e12122,0xe22e22e22e22e22e]),l2C 127 9 0 [w920,w930,w925,w918,w965,w922,w927] (fromWords [12,0xc033ea0c032b2e,0x320df0df0df0df0,0xd70d70d70d70d70d,0x70d70d70d70d70d7,0xd70d70d70d70d70,0x6406406406406406,0x40df0df0df0df0df,0xdf09a09a09a0d70,0xd70d70d70ec0ec0e,0xc0ec0ec0ec0ec0ec,0xec0ec0ec0ec0ec0,0xec0d70d70d70d70e,0xc0ec0ec0ec0640ec,0xec0ec0ec0ec0ec1,0x210ec0ec12112112,0x1121121121121121,0x1211211211211211,0x210d70d70d70d712,0x1121121121121121]),l2C 127 9 0 [w920,w930,w925,w923,w918,w965,w922,(l2Pl l2M78 522592241)] (fromWords [13,0xf0362d10df0df2a6,0xdf0df0df0360df0,0xdf0df0a00a00a00a,0xa00a00a50a50a5,0xcf0a50a50a50cf0,0xa50a50a50a50a50a,0x50a50a50a50a50a5,0xa50a50a50a50a50,0xa50a00a50a50a00a,0xa00c00a00a00a0,0xc00a00a00a00a00,0xa00df0a00a02de02,0x72a62a60df0df0df,0x870870df0870870,0x870a50a50a50a50a,0xa00a00a02de0a0,0xd60d60d612e0d60,0xd60d612e0d60d60d,0x60d60d60d60d60d6,0xd60d60d60d60a50,0xa50a50a50a00a00a,0xa00d60d60d60d6,0x2de0d60d60d60d60,0xd60d61040d60d610,0x4104104156104104,0x1041561041041041,0x410410410410410,0x41041041040a50a5,0xa50a50a00a00a00,0xa00a00a01040a010,0x4104104104104104]),l2C 127 10 0 [w920,w930,w925,w923,w918,w965,w922] (fromWords [0xdf036b,0x300df0c00c00c00c,0xcf0cf0cf0cf0cf,0xcf0cf0cf0cf0cf0,0xcf0cf0cf0cf0cf0c,0xcf0cf0c00c00c0,0xc00c0b2f0c00c00,0xdf180180180b2d0d,0xf0a40a40a40cf0cf,0xcf0cf0c00c00c00,0xc01800c012e12e12,0xe12e12e12e12e12e,0xcf0cf0cf0cf0c00,0xc00c00c012e12e12,0xe12e18012e12e12e,0x12e12e12e15612e1,0x2e15615615615615,0x61561561560cf0cf,0xcf0cf0c00c00c00,0xc00c00c01560c015,0x6156156156156156]),l2C 127 7 0 [w921,w920,w930,w918,w917,w939,w916] (fromWords [7314,0x472d32d313201404,0x14132021040021,0x140140140211320,0x4904004904904910,0xf04904204913210f,0x4010f04210f1ca2,0x472d32d32d32d314,0xd057042014042021]),l2C 127 7 0 [w921,w920,w930,w918,w917,w939,w916,w915] 0x1c91c91ca1ca,l2C 127 8 0 [w920,w930,w918,w917,w939,w922,w916,w915] (fromWords [1,0xca1cab3314db3206,0x414d14d2d41ca3a7,0x471ca0471ca0801,0xca3a71ca0f50f50f,0x50f50f50f50f50f5,0xf50f50f50f511a1,0x1a11a11a11a11a11,0xa11a11a11a11a11a,0xf50f50f511a1091,0x910910910910910,0x9109109109109109,0x10910912d10912d1,0x2d12d12d12d12d12,0xd12d12d12d12d12d]),l2C 127 8 0 [w921,w920,w930,w925,w918,w917,w916,w915] (fromWords [457,0x1c90dd0dd0dd0dd0,0xdd0dd0dd0dd11911,0x9119119119119119,0x1190dd0dd0dd119b,0x33147b320570570d,0xd0dd0dd147b2b119,0x1190572d41c92d20,0xf40f40f40f40f40f,0x40f40f40f40f4147,0xf4aa00f40f412c0,0xf40f40f412c12c12,0xc12c12c12c12c12c,0x12c12c12c12c0471,0xc90471c90801c92d,0x21c90dd0dd119119]),l2C 127 9 0 [w920,w930,w925,w918,w917,w922,w916,w915] (fromWords [0x80080328,0x8a057b350571540,0x5706405704704704,0x7047047047047047,0x470470470470470,0x4704704704704708,0x1081081081081081,0x810810810810810,0x8108108108108108,0x1081081081047047,0x470470470470810,0x47064b3414814805,0x7057057057057057,0x640570570570470,0x4704704704704706,0x4b2c047081081081,0x8108108104b04b0,0x4b04b04b04b04b04,0xb04b04b04b04b04b,0x4b04b04b04b04b0,0x4704704704708108,0x108108104b04b04b,0x4b04b06404baa10,0x4b04b04b04b04b04,0xb05804b04b058058,0x580580580580580,0x5805805805805805,0x8058058058058058,0x580580470470470,0x4708108108108105,0x8058058058058058]),l2C 127 10 0 [w920,w930,w925,w923,w918,w917,w922,w916] (fromWords [116760,0x2d10870870870a4,0x870870870a40870,0x8708708708708708,0x70870870870b20b2,0xb21020b20b20b21,0x20b20b20b20b20b,0x20b2087087087087,0x870870b20870b20,0xb20b20b20b20800b,0x20b2080080080080,0x8a08a080b36080b,0x2408008a08008008,0x800801c8080080,0x1c81c82a61c81c81,0xc81801c81c81c808,0x7087087087087087,0x180b2d0870b20b20,0xb20b20b20b208008,0x80080080080180,0x800b70b70b71180,0xb70b70b71180b70b,0x70b70b70b70b7087,0x870870870b20b20,0xb20b208008008008,0xb70b70b70b70b7,0x1800b7aa20b70b70,0xb70b70b70b71460b,0x70b71461461461c7,0x1461461461c71461,0x4614614614614608,0x70870870870b20b2,0xb20b20800800800,0x8008008014608014,0x6146146146146146]),l2C 127 8 0 [w921,w920,w930,w925,w918,w917,w927,w915] (fromWords [0x1c918117a1,0x7a17a17a17a17a17,0xa17a1f31f31f31f3,0x1f31f31f31f317a1,0x7a17a1f304024724,0x7040147b091c9147,0x14717a17a17a1471,0xf31f30571c917b17,0xb17b17b17b17b17b,0x17b17b17b14717b1,0x7b17b1f217b17b17,0xb1f21f21f21f21f2,0x1f21f21f21f21f20,0x8218109a0821c908,0x1c94051c917a17a]),l2C 127 9 0 [w920,w930,w925,w918,w917,w922,w927,w915] (fromWords [1600,0x64340057b3818118,0x1080080080082082,0x8209a0820820820,0x9a08208208208208,0x2082082082082082,0x820820820820ba0,0xba0ba10c0ba0ba0b,0xa10c0ba0ba0ba0ba,0xba0ba0ba0ba0ba0,0xba0ba0ba08208208,0x20820820820ba082,0x640400710640400,0x64b0a06406406406,0x4064057057057080,0x570570820820820,0x820820820640820b,0xa0ba0ba0ba0ba0ba,0xa90a90a90ee0a90,0xa90a90ee0a90a90a,0x90a90a90a90a90a9,0xa90a90a90a90a90,0xa90820820820820b,0xa0ba0ba0ba0a90a9,0xa90a90a90640a90,0xa90a90a90a90a90a,0x910d0a90a910d10d,0x10d16210d10d10d1,0x6210d10d10d10d10,0xd10d10d10d10d10d,0x10d10d0820820820,0x820ba0ba0ba0ba10,0xd10d10d10d10d10d]),l2C 127 8 0 [w920,w930,w925,w918,w917,w939,(l2Pl l2M78 412703655),w922] (fromWords [0x3443ef3f21,0x7724c06824c3f108,0x834424c0140142b2,0x142b20402b20142,0xb20022b10022b104,0x2b10022b1014014,0x1400224c24c1783,0xf01783ee04017817,0x817801417824c049,0x492b00492b00402,0xb00492b017817817,0x8049068068068049,0x24c24c0403430400,0x6804008806808806,0x8014068002178178]),l2C 127 8 0 [w920,w930,w925,w918,w917,(l2Key l2M78 411572866),w922] (fromWords [0x6808a0680,0x6808a0680680681d,0x20680141d20401d2,0x401d20681ee0681,0xee0400401ee04000,0x21ee1d20141ee014,0x140140021d23430,0x6806806806806805,0x504003d1d2055055,0x550550140551d21,0xee0550551ee06806,0x821a06804921a040,0x21a04021a1d221a0,0x141d21ee21a0491e,0xe05505521a055055,0x5504921a0880682,0x1a06806806804921,0xa3ed088068068068,0x880680400681d20,0x880681d21ee08806,0x81ee0680883ec088]),l2C 127 6 0 [w920,w934,w925,w918,(l2Pl l2M78 412994319),w939,w922] 0x0,l2C 127 7 0 [w920,w934,w925,w918,w917,w939,(l2Pl l2M78 412998639),w922] 0xb3c2f8049,l2C 127 8 0 [w920,w934,w925,w918,w917,w939,w922] (fromWords [9730,0xaf1582602af26015,0x81581d31585e21d3,0x15f1d305a1d31581,0xf11581f115f0021f,0x10020021f11d3002,0x1f10020025e20021,0xd326015815815815,0x815806daf82d51d3,0x6d06d06d06d5e20,0x6d1d31f106d06d1f,0x115815815815815f,0x527b3d15f1d35275,0x271d31f10020021f,0x106d06d06d06d06d,0x6d1580881581581,0x5808806806808806,0x80680881d3088068,0x685e21d31f10880,0x680680021f106d08,0x806d0883463463ae]),l2C 127 8 0 [w920,w930,w925,w918,w940,w939,w922] (fromWords [10979,0x451572ae3452ae15,0x715715715715e627,0x62715e15705e1571,0x5715705e02502505,0xe02502505e18b18b,0x3fa2ae1571571571,0x571570de96d3fb0d,0xe0de0de0de0de0de,0x5e0de0de05e1571,0x571f01578c41f015,0xe1f009f1f0a7e1f0,0xa7e1f005e0251f00,0x25a7e05e0de0de1f,0xde0de0dea7e1f0,0x21b0021f00020020,0x2a7e1f015721b15,0x721b15e00221b002,0x221b00221b0022,0x1b05e02521b02500,0x205e0de21b0de21b]),l2C 127 8 0 [w920,w930,w925,w918,w917,w971,w922] (fromWords [37,0x3f70250253f93f50,0x250251790255e017,0x902d1795e0179025,0x5e3f805e0250400,0x2517902505e02502,0x51793f5025025025,0x250250250250250,0x1004305e17901001,0x100105e0010179,0x5e0250250250100,0x5e02502519a0258c,0x419a02d19a8e019a,0x17919a00817905e0,0x2519a0255e005e01,0x1019a010010010,0x5e019a1b200219a0,0x20020025e019a02,0x51b20251b2002002,0x1b20020021b21791,0xb200217905e1b202,0x505e0101b20101b2]),l2C 127 8 0 [w920,w930,w925,w918,w917,w939,w971,w922] (fromWords [0x3f33ef3f61,0x7724d02524d3f505,0xe05e24d014014179,0x141790401790141,0x7924d24d04034204,0x2504005e02505e,0x2502501402524d2,0x4d1ef3f41ef05e04,0x1ef1ef1ef0141ef,0x1ef1ef24d0490491,0x9a04919a04019a04,0x919a0250491ef1ef,0x1ef0490490490020,0x490021b20021b204,0x1b20021b2025002]),l2C 127 8 0 [w920,w930,w925,w918,w917,(l2Key l2M78 404231042),w922] (fromWords [9941156432,0x2508a0250250251d,0x10250141d10401d1,0x401d13eb05e0250,0x2502505e02504002,0x51d102505e025025,0x140251d13420250,0x2502502502501004,0x431d1010010010,0x100140101d105e0,0x253ea05e02502521,0x9025049219040219,0x402191d12190141,0xd105e21902505e01,0x10219010010010,0x4921922f0492190,0x4904900204921902,0x522f02522f040040,0x22f04000222f1d12,0x2f0141d105e22f02,0x505e01022f01022f]),l2C 127 9 0 [w920,w930,w925,w918,w917,w939,w922] (fromWords [0x17708a1481770,0x8a17714814807114,0x85e2071040071014,0x7114805e14805e0,0x40b4205eb41b4005,0xe0715e205e5e25e2,0x5e2b3f0711771481,0x48148148148064b0,0xa080071064064064,0x645e206407105e0,0x6406405e14814808,0xf1485e208f04008f,0x4908f07108f0840,0x7105e08f5e205e06,0x406408f064064064,0x5e208f0885e208f5,0xe25e2b3e5e208f14,0x8088148088040b3b,0x88b3a68c0880710,0x885e207105e08800,0x205e064088064088]),l2C 127 9 0 [w920,w930,w925,w918,w917,w939,w922,w927] (fromWords [24582001,0x7717708a14840117,0x708a177404064402,0x640710710710710,0x7107107107107107,0x1071071071071071,0x7107109a0710710,0x7109a05e05e05e05,0xe05e05e05e05e05e,0x5e05e05e05e05e0,0x5e3fe05e05e05e40,0x3071071071071071,0x7105e0710640640,0x64064064040064b0,0xa064064177148148,0x1481481480640400,0x8207107107107107,0x107106407105e05e,0x5e05e08f08f08f0,0x8f08f08f08f08f08,0xf08f08f08f08f08f,0x8f08f08f3fd08f0,0x8f08f40007107107,0x107105e05e05e05e,0x8f08f08f08f08f0,0x6408f08f08f08f08,0xf08f08f08808f08f,0x880880880880880,0x8808808808808808,0x80880880880883fc,0x880880883ff0710,0x7107107105e05e05,0xe05e088088088088]),l2C 127 10 0 [w920,w930,w925,w918,w917,w922,w927] (fromWords [9046179,0x3e09a09a09a09a09,0xa09a09a09a09a09a,0x10c10c10c10c10c1,0xc10c10c10c10c09,0xa09a09a09a09a09a,0x10c09ab44b43064b,0x39b240641c81c81c,0x81c809a09a09a09a,0x9a09ab2f09a10c1,0xc10c10c0ee0ee0e,0xe0ee0ee0ee0ee0ee,0xee0ee09a09a09a0,0x9a10c10c10c10c0e,0xe0ee0ee0ee0eeaa5,0xee0ee0ee0ee0ee0,0xee0ee1620ee0ee16,0x2162162162162162,0x16216216216209a0,0x9a09a09a10c10c10,0xc10c162162162162]),l2C 127 11 0 (w920::w930::w925::w923::v44) (fromWords [0xa40a40a40a4,0xa40a40a40a41021,0x21021020a40a40a,0x40a40a40a41020a4,0x1021021021021020,0x8a10210208a08a08,0xa08a08ab4508a08a,0x1c8180b371c80a40,0xa40a40a40a40a4b3,0x10a4102102102102,0x8a08a08a08a08a0,0x8ab2a08a11811811,0x81180a40a40a40a4,0x10210210210208a0,0x8a08a08a11811811,0x8118118aa6118118,0x1181181181181181,0xc71181181c71c71c,0x71c70a40a40a40a4,0x10210210210208a0,0x8a08a08a08a08a1c,0x708a1c71c71c71c7]),l2C 127 11 1 (w920::w930::w925::w923::v44) 0xb46]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
def l2Data (i : ℕ) : L2Cell :=
  let bloc := (if i < 928 then (if i < 448 then (if i < 224 then (if i < 96 then (if i < 32 then l2DataB0 else (if i < 64 then l2DataB1 else l2DataB2)) else (if i < 160 then (if i < 128 then l2DataB3 else l2DataB4) else (if i < 192 then l2DataB5 else l2DataB6))) else (if i < 320 then (if i < 256 then l2DataB7 else (if i < 288 then l2DataB8 else l2DataB9)) else (if i < 384 then (if i < 352 then l2DataB10 else l2DataB11) else (if i < 416 then l2DataB12 else l2DataB13)))) else (if i < 672 then (if i < 544 then (if i < 480 then l2DataB14 else (if i < 512 then l2DataB15 else l2DataB16)) else (if i < 608 then (if i < 576 then l2DataB17 else l2DataB18) else (if i < 640 then l2DataB19 else l2DataB20))) else (if i < 800 then (if i < 736 then (if i < 704 then l2DataB21 else l2DataB22) else (if i < 768 then l2DataB23 else l2DataB24)) else (if i < 864 then (if i < 832 then l2DataB25 else l2DataB26) else (if i < 896 then l2DataB27 else l2DataB28))))) else (if i < 1376 then (if i < 1152 then (if i < 1024 then (if i < 960 then l2DataB29 else (if i < 992 then l2DataB30 else l2DataB31)) else (if i < 1088 then (if i < 1056 then l2DataB32 else l2DataB33) else (if i < 1120 then l2DataB34 else l2DataB35))) else (if i < 1248 then (if i < 1184 then l2DataB36 else (if i < 1216 then l2DataB37 else l2DataB38)) else (if i < 1312 then (if i < 1280 then l2DataB39 else l2DataB40) else (if i < 1344 then l2DataB41 else l2DataB42)))) else (if i < 1600 then (if i < 1472 then (if i < 1408 then l2DataB43 else (if i < 1440 then l2DataB44 else l2DataB45)) else (if i < 1536 then (if i < 1504 then l2DataB46 else l2DataB47) else (if i < 1568 then l2DataB48 else l2DataB49))) else (if i < 1728 then (if i < 1664 then (if i < 1632 then l2DataB50 else l2DataB51) else (if i < 1696 then l2DataB52 else l2DataB53)) else (if i < 1792 then (if i < 1760 then l2DataB54 else l2DataB55) else (if i < 1824 then l2DataB56 else l2DataB57))))))
  bloc.getD (i % 32) default
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem lcBloc (a n k : ℕ) (g : l2Span l2Data a n) (d : l2Span l2Data (a+n) k) : l2Span l2Data a (n+k) := l2SpanAdd g d
theorem lp0 : l2Span l2Data 0 11 := by decide +kernel
theorem lp11 : l2Span l2Data 11 6 := by decide +kernel
theorem lp17 : l2Span l2Data 17 6 := by decide +kernel
theorem lp23 : l2Span l2Data 23 6 := by decide +kernel
theorem lp29 : l2Span l2Data 29 6 := by decide +kernel
theorem lp35 : l2Span l2Data 35 1 := by decide +kernel
theorem lp36 : l2Span l2Data 36 1 := by decide +kernel
theorem lp37 : l2Span l2Data 37 3 := by decide +kernel
theorem lp40 : l2Span l2Data 40 2 := by decide +kernel
theorem lp42 : l2Span l2Data 42 7 := by decide +kernel
theorem lp49 : l2Span l2Data 49 10 := by decide +kernel
theorem lp59 : l2Span l2Data 59 8 := by decide +kernel
theorem lp67 : l2Span l2Data 67 9 := by decide +kernel
theorem lp76 : l2Span l2Data 76 5 := by decide +kernel
theorem lp81 : l2Span l2Data 81 6 := by decide +kernel
theorem lp87 : l2Span l2Data 87 2 := by decide +kernel
theorem lp89 : l2Span l2Data 89 2 := by decide +kernel
theorem lp91 : l2Span l2Data 91 3 := by decide +kernel
theorem lp94 : l2Span l2Data 94 8 := by decide +kernel
theorem lp102 : l2Span l2Data 102 7 := by decide +kernel
theorem lp109 : l2Span l2Data 109 3 := by decide +kernel
theorem lp112 : l2Span l2Data 112 1 := by decide +kernel
theorem lp113 : l2Span l2Data 113 8 := by decide +kernel
theorem lp121 : l2Span l2Data 121 2 := by decide +kernel
theorem lp123 : l2Span l2Data 123 8 := by decide +kernel
theorem lp131 : l2Span l2Data 131 2 := by decide +kernel
theorem lp133 : l2Span l2Data 133 8 := by decide +kernel
theorem lp141 : l2Span l2Data 141 1 := by decide +kernel
theorem lp142 : l2Span l2Data 142 4 := by decide +kernel
theorem lp146 : l2Span l2Data 146 10 := by decide +kernel
theorem lp156 : l2Span l2Data 156 10 := by decide +kernel
theorem lp166 : l2Span l2Data 166 5 := by decide +kernel
theorem lp171 : l2Span l2Data 171 9 := by decide +kernel
theorem lp180 : l2Span l2Data 180 3 := by decide +kernel
theorem lp183 : l2Span l2Data 183 5 := by decide +kernel
theorem lp188 : l2Span l2Data 188 9 := by decide +kernel
theorem lp197 : l2Span l2Data 197 3 := by decide +kernel
theorem lp200 : l2Span l2Data 200 4 := by decide +kernel
theorem lp204 : l2Span l2Data 204 2 := by decide +kernel
theorem lp206 : l2Span l2Data 206 1 := by decide +kernel
theorem lp207 : l2Span l2Data 207 12 := by decide +kernel
theorem lp219 : l2Span l2Data 219 8 := by decide +kernel
theorem lp227 : l2Span l2Data 227 6 := by decide +kernel
theorem lp233 : l2Span l2Data 233 4 := by decide +kernel
theorem lp237 : l2Span l2Data 237 7 := by decide +kernel
theorem lp244 : l2Span l2Data 244 5 := by decide +kernel
theorem lp249 : l2Span l2Data 249 2 := by decide +kernel
theorem lp251 : l2Span l2Data 251 2 := by decide +kernel
theorem lp253 : l2Span l2Data 253 1 := by decide +kernel
theorem lp254 : l2Span l2Data 254 6 := by decide +kernel
theorem lp260 : l2Span l2Data 260 9 := by decide +kernel
theorem lp269 : l2Span l2Data 269 8 := by decide +kernel
theorem lp277 : l2Span l2Data 277 11 := by decide +kernel
theorem lp288 : l2Span l2Data 288 3 := by decide +kernel
theorem lp291 : l2Span l2Data 291 6 := by decide +kernel
theorem lp297 : l2Span l2Data 297 6 := by decide +kernel
theorem lp303 : l2Span l2Data 303 7 := by decide +kernel
theorem lp310 : l2Span l2Data 310 1 := by decide +kernel
theorem lp311 : l2Span l2Data 311 1 := by decide +kernel
theorem lp312 : l2Span l2Data 312 4 := by decide +kernel
theorem lp316 : l2Span l2Data 316 9 := by decide +kernel
theorem lp325 : l2Span l2Data 325 10 := by decide +kernel
theorem lp335 : l2Span l2Data 335 6 := by decide +kernel
theorem lp341 : l2Span l2Data 341 11 := by decide +kernel
theorem lp352 : l2Span l2Data 352 4 := by decide +kernel
theorem lp356 : l2Span l2Data 356 8 := by decide +kernel
theorem lp364 : l2Span l2Data 364 12 := by decide +kernel
theorem lp376 : l2Span l2Data 376 6 := by decide +kernel
theorem lp382 : l2Span l2Data 382 8 := by decide +kernel
theorem lp390 : l2Span l2Data 390 3 := by decide +kernel
theorem lp393 : l2Span l2Data 393 4 := by decide +kernel
theorem lp397 : l2Span l2Data 397 2 := by decide +kernel
theorem lp399 : l2Span l2Data 399 7 := by decide +kernel
theorem lp406 : l2Span l2Data 406 2 := by decide +kernel
theorem lp408 : l2Span l2Data 408 7 := by decide +kernel
theorem lp415 : l2Span l2Data 415 1 := by decide +kernel
theorem lp416 : l2Span l2Data 416 5 := by decide +kernel
theorem lp421 : l2Span l2Data 421 5 := by decide +kernel
theorem lp426 : l2Span l2Data 426 3 := by decide +kernel
theorem lp429 : l2Span l2Data 429 4 := by decide +kernel
theorem lp433 : l2Span l2Data 433 2 := by decide +kernel
theorem lp435 : l2Span l2Data 435 1 := by decide +kernel
theorem lp436 : l2Span l2Data 436 9 := by decide +kernel
theorem lp445 : l2Span l2Data 445 2 := by decide +kernel
theorem lp447 : l2Span l2Data 447 2 := by decide +kernel
theorem lp449 : l2Span l2Data 449 1 := by decide +kernel
theorem lp450 : l2Span l2Data 450 6 := by decide +kernel
theorem lp456 : l2Span l2Data 456 4 := by decide +kernel
theorem lp460 : l2Span l2Data 460 6 := by decide +kernel
theorem lp466 : l2Span l2Data 466 9 := by decide +kernel
theorem lp475 : l2Span l2Data 475 9 := by decide +kernel
theorem lp484 : l2Span l2Data 484 7 := by decide +kernel
theorem lp491 : l2Span l2Data 491 5 := by decide +kernel
theorem lp496 : l2Span l2Data 496 1 := by decide +kernel
theorem lp497 : l2Span l2Data 497 6 := by decide +kernel
theorem lp503 : l2Span l2Data 503 4 := by decide +kernel
theorem lp507 : l2Span l2Data 507 8 := by decide +kernel
theorem lp515 : l2Span l2Data 515 6 := by decide +kernel
theorem lp521 : l2Span l2Data 521 2 := by decide +kernel
theorem lp523 : l2Span l2Data 523 6 := by decide +kernel
theorem lp529 : l2Span l2Data 529 10 := by decide +kernel
theorem lp539 : l2Span l2Data 539 1 := by decide +kernel
theorem lp540 : l2Span l2Data 540 1 := by decide +kernel
theorem lp541 : l2Span l2Data 541 2 := by decide +kernel
theorem lp543 : l2Span l2Data 543 7 := by decide +kernel
theorem lp550 : l2Span l2Data 550 1 := by decide +kernel
theorem lp551 : l2Span l2Data 551 6 := by decide +kernel
theorem lp557 : l2Span l2Data 557 1 := by decide +kernel
theorem lp558 : l2Span l2Data 558 7 := by decide +kernel
theorem lp565 : l2Span l2Data 565 2 := by decide +kernel
theorem lp567 : l2Span l2Data 567 2 := by decide +kernel
theorem lp569 : l2Span l2Data 569 6 := by decide +kernel
theorem lp575 : l2Span l2Data 575 1 := by decide +kernel
theorem lp576 : l2Span l2Data 576 9 := by decide +kernel
theorem lp585 : l2Span l2Data 585 6 := by decide +kernel
theorem lp591 : l2Span l2Data 591 8 := by decide +kernel
theorem lp599 : l2Span l2Data 599 8 := by decide +kernel
theorem lp607 : l2Span l2Data 607 7 := by decide +kernel
theorem lp614 : l2Span l2Data 614 7 := by decide +kernel
theorem lp621 : l2Span l2Data 621 9 := by decide +kernel
theorem lp630 : l2Span l2Data 630 8 := by decide +kernel
theorem lp638 : l2Span l2Data 638 8 := by decide +kernel
theorem lp646 : l2Span l2Data 646 4 := by decide +kernel
theorem lp650 : l2Span l2Data 650 3 := by decide +kernel
theorem lp653 : l2Span l2Data 653 3 := by decide +kernel
theorem lp656 : l2Span l2Data 656 8 := by decide +kernel
theorem lp664 : l2Span l2Data 664 6 := by decide +kernel
theorem lp670 : l2Span l2Data 670 3 := by decide +kernel
theorem lp673 : l2Span l2Data 673 6 := by decide +kernel
theorem lp679 : l2Span l2Data 679 7 := by decide +kernel
theorem lp686 : l2Span l2Data 686 1 := by decide +kernel
theorem lp687 : l2Span l2Data 687 4 := by decide +kernel
theorem lp691 : l2Span l2Data 691 5 := by decide +kernel
theorem lp696 : l2Span l2Data 696 4 := by decide +kernel
theorem lp700 : l2Span l2Data 700 3 := by decide +kernel
theorem lp703 : l2Span l2Data 703 3 := by decide +kernel
theorem lp706 : l2Span l2Data 706 3 := by decide +kernel
theorem lp709 : l2Span l2Data 709 7 := by decide +kernel
theorem lp716 : l2Span l2Data 716 1 := by decide +kernel
theorem lp717 : l2Span l2Data 717 4 := by decide +kernel
theorem lp721 : l2Span l2Data 721 1 := by decide +kernel
theorem lp722 : l2Span l2Data 722 4 := by decide +kernel
theorem lp726 : l2Span l2Data 726 1 := by decide +kernel
theorem lp727 : l2Span l2Data 727 4 := by decide +kernel
theorem lp731 : l2Span l2Data 731 7 := by decide +kernel
theorem lp738 : l2Span l2Data 738 4 := by decide +kernel
theorem lp742 : l2Span l2Data 742 2 := by decide +kernel
theorem lp744 : l2Span l2Data 744 1 := by decide +kernel
theorem lp745 : l2Span l2Data 745 4 := by decide +kernel
theorem lp749 : l2Span l2Data 749 7 := by decide +kernel
theorem lp756 : l2Span l2Data 756 2 := by decide +kernel
theorem lp758 : l2Span l2Data 758 12 := by decide +kernel
theorem lp770 : l2Span l2Data 770 11 := by decide +kernel
theorem lp781 : l2Span l2Data 781 7 := by decide +kernel
theorem lp788 : l2Span l2Data 788 3 := by decide +kernel
theorem lp791 : l2Span l2Data 791 5 := by decide +kernel
theorem lp796 : l2Span l2Data 796 5 := by decide +kernel
theorem lp801 : l2Span l2Data 801 4 := by decide +kernel
theorem lp805 : l2Span l2Data 805 5 := by decide +kernel
theorem lp810 : l2Span l2Data 810 7 := by decide +kernel
theorem lp817 : l2Span l2Data 817 4 := by decide +kernel
theorem lp821 : l2Span l2Data 821 10 := by decide +kernel
theorem lp831 : l2Span l2Data 831 1 := by decide +kernel
theorem lp832 : l2Span l2Data 832 1 := by decide +kernel
theorem lp833 : l2Span l2Data 833 9 := by decide +kernel
theorem lp842 : l2Span l2Data 842 9 := by decide +kernel
theorem lp851 : l2Span l2Data 851 3 := by decide +kernel
theorem lp854 : l2Span l2Data 854 8 := by decide +kernel
theorem lp862 : l2Span l2Data 862 3 := by decide +kernel
theorem lp865 : l2Span l2Data 865 6 := by decide +kernel
theorem lp871 : l2Span l2Data 871 7 := by decide +kernel
theorem lp878 : l2Span l2Data 878 1 := by decide +kernel
theorem lp879 : l2Span l2Data 879 9 := by decide +kernel
theorem lp888 : l2Span l2Data 888 11 := by decide +kernel
theorem lp899 : l2Span l2Data 899 9 := by decide +kernel
theorem lp908 : l2Span l2Data 908 3 := by decide +kernel
theorem lp911 : l2Span l2Data 911 4 := by decide +kernel
theorem lp915 : l2Span l2Data 915 2 := by decide +kernel
theorem lp917 : l2Span l2Data 917 4 := by decide +kernel
theorem lp921 : l2Span l2Data 921 2 := by decide +kernel
theorem lp923 : l2Span l2Data 923 6 := by decide +kernel
theorem lp929 : l2Span l2Data 929 5 := by decide +kernel
theorem lp934 : l2Span l2Data 934 3 := by decide +kernel
theorem lp937 : l2Span l2Data 937 3 := by decide +kernel
theorem lp940 : l2Span l2Data 940 5 := by decide +kernel
theorem lp945 : l2Span l2Data 945 6 := by decide +kernel
theorem lp951 : l2Span l2Data 951 1 := by decide +kernel
theorem lp952 : l2Span l2Data 952 5 := by decide +kernel
theorem lp957 : l2Span l2Data 957 9 := by decide +kernel
theorem lp966 : l2Span l2Data 966 3 := by decide +kernel
theorem lp969 : l2Span l2Data 969 1 := by decide +kernel
theorem lp970 : l2Span l2Data 970 1 := by decide +kernel
theorem lp971 : l2Span l2Data 971 1 := by decide +kernel
theorem lp972 : l2Span l2Data 972 3 := by decide +kernel
theorem lp975 : l2Span l2Data 975 2 := by decide +kernel
theorem lp977 : l2Span l2Data 977 3 := by decide +kernel
theorem lp980 : l2Span l2Data 980 5 := by decide +kernel
theorem lp985 : l2Span l2Data 985 2 := by decide +kernel
theorem lp987 : l2Span l2Data 987 3 := by decide +kernel
theorem lp990 : l2Span l2Data 990 1 := by decide +kernel
theorem lp991 : l2Span l2Data 991 2 := by decide +kernel
theorem lp993 : l2Span l2Data 993 1 := by decide +kernel
theorem lp994 : l2Span l2Data 994 1 := by decide +kernel
theorem lp995 : l2Span l2Data 995 3 := by decide +kernel
theorem lp998 : l2Span l2Data 998 4 := by decide +kernel
theorem lp1002 : l2Span l2Data 1002 1 := by decide +kernel
theorem lp1003 : l2Span l2Data 1003 3 := by decide +kernel
theorem lp1006 : l2Span l2Data 1006 3 := by decide +kernel
theorem lp1009 : l2Span l2Data 1009 4 := by decide +kernel
theorem lp1013 : l2Span l2Data 1013 5 := by decide +kernel
theorem lp1018 : l2Span l2Data 1018 2 := by decide +kernel
theorem lp1020 : l2Span l2Data 1020 2 := by decide +kernel
theorem lp1022 : l2Span l2Data 1022 4 := by decide +kernel
theorem lp1026 : l2Span l2Data 1026 3 := by decide +kernel
theorem lp1029 : l2Span l2Data 1029 1 := by decide +kernel
theorem lp1030 : l2Span l2Data 1030 1 := by decide +kernel
theorem lp1031 : l2Span l2Data 1031 2 := by decide +kernel
theorem lp1033 : l2Span l2Data 1033 2 := by decide +kernel
theorem lp1035 : l2Span l2Data 1035 3 := by decide +kernel
theorem lp1038 : l2Span l2Data 1038 5 := by decide +kernel
theorem lp1043 : l2Span l2Data 1043 1 := by decide +kernel
theorem lp1044 : l2Span l2Data 1044 6 := by decide +kernel
theorem lp1050 : l2Span l2Data 1050 1 := by decide +kernel
theorem lp1051 : l2Span l2Data 1051 1 := by decide +kernel
theorem lp1052 : l2Span l2Data 1052 6 := by decide +kernel
theorem lp1058 : l2Span l2Data 1058 1 := by decide +kernel
theorem lp1059 : l2Span l2Data 1059 2 := by decide +kernel
theorem lp1061 : l2Span l2Data 1061 5 := by decide +kernel
theorem lp1066 : l2Span l2Data 1066 11 := by decide +kernel
theorem lp1077 : l2Span l2Data 1077 4 := by decide +kernel
theorem lp1081 : l2Span l2Data 1081 3 := by decide +kernel
theorem lp1084 : l2Span l2Data 1084 1 := by decide +kernel
theorem lp1085 : l2Span l2Data 1085 4 := by decide +kernel
theorem lp1089 : l2Span l2Data 1089 4 := by decide +kernel
theorem lp1093 : l2Span l2Data 1093 2 := by decide +kernel
theorem lp1095 : l2Span l2Data 1095 2 := by decide +kernel
theorem lp1097 : l2Span l2Data 1097 4 := by decide +kernel
theorem lp1101 : l2Span l2Data 1101 2 := by decide +kernel
theorem lp1103 : l2Span l2Data 1103 4 := by decide +kernel
theorem lp1107 : l2Span l2Data 1107 3 := by decide +kernel
theorem lp1110 : l2Span l2Data 1110 1 := by decide +kernel
theorem lp1111 : l2Span l2Data 1111 8 := by decide +kernel
theorem lp1119 : l2Span l2Data 1119 2 := by decide +kernel
theorem lp1121 : l2Span l2Data 1121 1 := by decide +kernel
theorem lp1122 : l2Span l2Data 1122 1 := by decide +kernel
theorem lp1123 : l2Span l2Data 1123 5 := by decide +kernel
theorem lp1128 : l2Span l2Data 1128 5 := by decide +kernel
theorem lp1133 : l2Span l2Data 1133 1 := by decide +kernel
theorem lp1134 : l2Span l2Data 1134 1 := by decide +kernel
theorem lp1135 : l2Span l2Data 1135 5 := by decide +kernel
theorem lp1140 : l2Span l2Data 1140 2 := by decide +kernel
theorem lp1142 : l2Span l2Data 1142 1 := by decide +kernel
theorem lp1143 : l2Span l2Data 1143 1 := by decide +kernel
theorem lp1144 : l2Span l2Data 1144 7 := by decide +kernel
theorem lp1151 : l2Span l2Data 1151 4 := by decide +kernel
theorem lp1155 : l2Span l2Data 1155 4 := by decide +kernel
theorem lp1159 : l2Span l2Data 1159 1 := by decide +kernel
theorem lp1160 : l2Span l2Data 1160 7 := by decide +kernel
theorem lp1167 : l2Span l2Data 1167 5 := by decide +kernel
theorem lp1172 : l2Span l2Data 1172 3 := by decide +kernel
theorem lp1175 : l2Span l2Data 1175 1 := by decide +kernel
theorem lp1176 : l2Span l2Data 1176 2 := by decide +kernel
theorem lp1178 : l2Span l2Data 1178 7 := by decide +kernel
theorem lp1185 : l2Span l2Data 1185 5 := by decide +kernel
theorem lp1190 : l2Span l2Data 1190 4 := by decide +kernel
theorem lp1194 : l2Span l2Data 1194 1 := by decide +kernel
theorem lp1195 : l2Span l2Data 1195 1 := by decide +kernel
theorem lp1196 : l2Span l2Data 1196 2 := by decide +kernel
theorem lp1198 : l2Span l2Data 1198 1 := by decide +kernel
theorem lp1199 : l2Span l2Data 1199 5 := by decide +kernel
theorem lp1204 : l2Span l2Data 1204 4 := by decide +kernel
theorem lp1208 : l2Span l2Data 1208 2 := by decide +kernel
theorem lp1210 : l2Span l2Data 1210 1 := by decide +kernel
theorem lp1211 : l2Span l2Data 1211 4 := by decide +kernel
theorem lp1215 : l2Span l2Data 1215 2 := by decide +kernel
theorem lp1217 : l2Span l2Data 1217 3 := by decide +kernel
theorem lp1220 : l2Span l2Data 1220 1 := by decide +kernel
theorem lp1221 : l2Span l2Data 1221 1 := by decide +kernel
theorem lp1222 : l2Span l2Data 1222 1 := by decide +kernel
theorem lp1223 : l2Span l2Data 1223 3 := by decide +kernel
theorem lp1226 : l2Span l2Data 1226 6 := by decide +kernel
theorem lp1232 : l2Span l2Data 1232 1 := by decide +kernel
theorem lp1233 : l2Span l2Data 1233 3 := by decide +kernel
theorem lp1236 : l2Span l2Data 1236 1 := by decide +kernel
theorem lp1237 : l2Span l2Data 1237 1 := by decide +kernel
theorem lp1238 : l2Span l2Data 1238 5 := by decide +kernel
theorem lp1243 : l2Span l2Data 1243 2 := by decide +kernel
theorem lp1245 : l2Span l2Data 1245 9 := by decide +kernel
theorem lp1254 : l2Span l2Data 1254 2 := by decide +kernel
theorem lp1256 : l2Span l2Data 1256 3 := by decide +kernel
theorem lp1259 : l2Span l2Data 1259 11 := by decide +kernel
theorem lp1270 : l2Span l2Data 1270 2 := by decide +kernel
theorem lp1272 : l2Span l2Data 1272 4 := by decide +kernel
theorem lp1276 : l2Span l2Data 1276 5 := by decide +kernel
theorem lp1281 : l2Span l2Data 1281 2 := by decide +kernel
theorem lp1283 : l2Span l2Data 1283 5 := by decide +kernel
theorem lp1288 : l2Span l2Data 1288 11 := by decide +kernel
theorem lp1299 : l2Span l2Data 1299 5 := by decide +kernel
theorem lp1304 : l2Span l2Data 1304 2 := by decide +kernel
theorem lp1306 : l2Span l2Data 1306 1 := by decide +kernel
theorem lp1307 : l2Span l2Data 1307 4 := by decide +kernel
theorem lp1311 : l2Span l2Data 1311 1 := by decide +kernel
theorem lp1312 : l2Span l2Data 1312 1 := by decide +kernel
theorem lp1313 : l2Span l2Data 1313 2 := by decide +kernel
theorem lp1315 : l2Span l2Data 1315 3 := by decide +kernel
theorem lp1318 : l2Span l2Data 1318 5 := by decide +kernel
theorem lp1323 : l2Span l2Data 1323 3 := by decide +kernel
theorem lp1326 : l2Span l2Data 1326 3 := by decide +kernel
theorem lp1329 : l2Span l2Data 1329 3 := by decide +kernel
theorem lp1332 : l2Span l2Data 1332 2 := by decide +kernel
theorem lp1334 : l2Span l2Data 1334 1 := by decide +kernel
theorem lp1335 : l2Span l2Data 1335 1 := by decide +kernel
theorem lp1336 : l2Span l2Data 1336 2 := by decide +kernel
theorem lp1338 : l2Span l2Data 1338 2 := by decide +kernel
theorem lp1340 : l2Span l2Data 1340 1 := by decide +kernel
theorem lp1341 : l2Span l2Data 1341 3 := by decide +kernel
theorem lp1344 : l2Span l2Data 1344 1 := by decide +kernel
theorem lp1345 : l2Span l2Data 1345 4 := by decide +kernel
theorem lp1349 : l2Span l2Data 1349 6 := by decide +kernel
theorem lp1355 : l2Span l2Data 1355 3 := by decide +kernel
theorem lp1358 : l2Span l2Data 1358 2 := by decide +kernel
theorem lp1360 : l2Span l2Data 1360 7 := by decide +kernel
theorem lp1367 : l2Span l2Data 1367 5 := by decide +kernel
theorem lp1372 : l2Span l2Data 1372 6 := by decide +kernel
theorem lp1378 : l2Span l2Data 1378 3 := by decide +kernel
theorem lp1381 : l2Span l2Data 1381 2 := by decide +kernel
theorem lp1383 : l2Span l2Data 1383 8 := by decide +kernel
theorem lp1391 : l2Span l2Data 1391 2 := by decide +kernel
theorem lp1393 : l2Span l2Data 1393 3 := by decide +kernel
theorem lp1396 : l2Span l2Data 1396 2 := by decide +kernel
theorem lp1398 : l2Span l2Data 1398 1 := by decide +kernel
theorem lp1399 : l2Span l2Data 1399 5 := by decide +kernel
theorem lp1404 : l2Span l2Data 1404 1 := by decide +kernel
theorem lp1405 : l2Span l2Data 1405 2 := by decide +kernel
theorem lp1407 : l2Span l2Data 1407 1 := by decide +kernel
theorem lp1408 : l2Span l2Data 1408 1 := by decide +kernel
theorem lp1409 : l2Span l2Data 1409 1 := by decide +kernel
theorem lp1410 : l2Span l2Data 1410 3 := by decide +kernel
theorem lp1413 : l2Span l2Data 1413 1 := by decide +kernel
theorem lp1414 : l2Span l2Data 1414 6 := by decide +kernel
theorem lp1420 : l2Span l2Data 1420 3 := by decide +kernel
theorem lp1423 : l2Span l2Data 1423 3 := by decide +kernel
theorem lp1426 : l2Span l2Data 1426 2 := by decide +kernel
theorem lp1428 : l2Span l2Data 1428 1 := by decide +kernel
theorem lp1429 : l2Span l2Data 1429 4 := by decide +kernel
theorem lp1433 : l2Span l2Data 1433 9 := by decide +kernel
theorem lp1442 : l2Span l2Data 1442 4 := by decide +kernel
theorem lp1446 : l2Span l2Data 1446 4 := by decide +kernel
theorem lp1450 : l2Span l2Data 1450 4 := by decide +kernel
theorem lp1454 : l2Span l2Data 1454 5 := by decide +kernel
theorem lp1459 : l2Span l2Data 1459 9 := by decide +kernel
theorem lp1468 : l2Span l2Data 1468 2 := by decide +kernel
theorem lp1470 : l2Span l2Data 1470 3 := by decide +kernel
theorem lp1473 : l2Span l2Data 1473 3 := by decide +kernel
theorem lp1476 : l2Span l2Data 1476 8 := by decide +kernel
theorem lp1484 : l2Span l2Data 1484 11 := by decide +kernel
theorem lp1495 : l2Span l2Data 1495 2 := by decide +kernel
theorem lp1497 : l2Span l2Data 1497 5 := by decide +kernel
theorem lp1502 : l2Span l2Data 1502 4 := by decide +kernel
theorem lp1506 : l2Span l2Data 1506 3 := by decide +kernel
theorem lp1509 : l2Span l2Data 1509 1 := by decide +kernel
theorem lp1510 : l2Span l2Data 1510 7 := by decide +kernel
theorem lp1517 : l2Span l2Data 1517 1 := by decide +kernel
theorem lp1518 : l2Span l2Data 1518 3 := by decide +kernel
theorem lp1521 : l2Span l2Data 1521 1 := by decide +kernel
theorem lp1522 : l2Span l2Data 1522 1 := by decide +kernel
theorem lp1523 : l2Span l2Data 1523 4 := by decide +kernel
theorem lp1527 : l2Span l2Data 1527 2 := by decide +kernel
theorem lp1529 : l2Span l2Data 1529 2 := by decide +kernel
theorem lp1531 : l2Span l2Data 1531 1 := by decide +kernel
theorem lp1532 : l2Span l2Data 1532 12 := by decide +kernel
theorem lp1544 : l2Span l2Data 1544 1 := by decide +kernel
theorem lp1545 : l2Span l2Data 1545 6 := by decide +kernel
theorem lp1551 : l2Span l2Data 1551 3 := by decide +kernel
theorem lp1554 : l2Span l2Data 1554 5 := by decide +kernel
theorem lp1559 : l2Span l2Data 1559 4 := by decide +kernel
theorem lp1563 : l2Span l2Data 1563 5 := by decide +kernel
theorem lp1568 : l2Span l2Data 1568 2 := by decide +kernel
theorem lp1570 : l2Span l2Data 1570 1 := by decide +kernel
theorem lp1571 : l2Span l2Data 1571 6 := by decide +kernel
theorem lp1577 : l2Span l2Data 1577 7 := by decide +kernel
theorem lp1584 : l2Span l2Data 1584 3 := by decide +kernel
theorem lp1587 : l2Span l2Data 1587 4 := by decide +kernel
theorem lp1591 : l2Span l2Data 1591 5 := by decide +kernel
theorem lp1596 : l2Span l2Data 1596 3 := by decide +kernel
theorem lp1599 : l2Span l2Data 1599 2 := by decide +kernel
theorem lp1601 : l2Span l2Data 1601 2 := by decide +kernel
theorem lp1603 : l2Span l2Data 1603 2 := by decide +kernel
theorem lp1605 : l2Span l2Data 1605 5 := by decide +kernel
theorem lp1610 : l2Span l2Data 1610 1 := by decide +kernel
theorem lp1611 : l2Span l2Data 1611 4 := by decide +kernel
theorem lp1615 : l2Span l2Data 1615 1 := by decide +kernel
theorem lp1616 : l2Span l2Data 1616 12 := by decide +kernel
theorem lp1628 : l2Span l2Data 1628 6 := by decide +kernel
theorem lp1634 : l2Span l2Data 1634 7 := by decide +kernel
theorem lp1641 : l2Span l2Data 1641 4 := by decide +kernel
theorem lp1645 : l2Span l2Data 1645 7 := by decide +kernel
theorem lp1652 : l2Span l2Data 1652 6 := by decide +kernel
theorem lp1658 : l2Span l2Data 1658 4 := by decide +kernel
theorem lp1662 : l2Span l2Data 1662 6 := by decide +kernel
theorem lp1668 : l2Span l2Data 1668 2 := by decide +kernel
theorem lp1670 : l2Span l2Data 1670 1 := by decide +kernel
theorem lp1671 : l2Span l2Data 1671 1 := by decide +kernel
theorem lp1672 : l2Span l2Data 1672 4 := by decide +kernel
theorem lp1676 : l2Span l2Data 1676 1 := by decide +kernel
theorem lp1677 : l2Span l2Data 1677 1 := by decide +kernel
theorem lp1678 : l2Span l2Data 1678 3 := by decide +kernel
theorem lp1681 : l2Span l2Data 1681 2 := by decide +kernel
theorem lp1683 : l2Span l2Data 1683 1 := by decide +kernel
theorem lp1684 : l2Span l2Data 1684 1 := by decide +kernel
theorem lp1685 : l2Span l2Data 1685 1 := by decide +kernel
theorem lp1686 : l2Span l2Data 1686 1 := by decide +kernel
theorem lp1687 : l2Span l2Data 1687 1 := by decide +kernel
theorem lp1688 : l2Span l2Data 1688 1 := by decide +kernel
theorem lp1689 : l2Span l2Data 1689 3 := by decide +kernel
theorem lp1692 : l2Span l2Data 1692 12 := by decide +kernel
theorem lp1704 : l2Span l2Data 1704 12 := by decide +kernel
theorem lp1716 : l2Span l2Data 1716 5 := by decide +kernel
theorem lp1721 : l2Span l2Data 1721 1 := by decide +kernel
theorem lp1722 : l2Span l2Data 1722 2 := by decide +kernel
theorem lp1724 : l2Span l2Data 1724 6 := by decide +kernel
theorem lp1730 : l2Span l2Data 1730 12 := by decide +kernel
theorem lp1742 : l2Span l2Data 1742 7 := by decide +kernel
theorem lp1749 : l2Span l2Data 1749 12 := by decide +kernel
theorem lp1761 : l2Span l2Data 1761 6 := by decide +kernel
theorem lp1767 : l2Span l2Data 1767 5 := by decide +kernel
theorem lp1772 : l2Span l2Data 1772 6 := by decide +kernel
theorem lp1778 : l2Span l2Data 1778 2 := by decide +kernel
theorem lp1780 : l2Span l2Data 1780 1 := by decide +kernel
theorem lp1781 : l2Span l2Data 1781 2 := by decide +kernel
theorem lp1783 : l2Span l2Data 1783 3 := by decide +kernel
theorem lp1786 : l2Span l2Data 1786 2 := by decide +kernel
theorem lp1788 : l2Span l2Data 1788 2 := by decide +kernel
theorem lp1790 : l2Span l2Data 1790 5 := by decide +kernel
theorem lp1795 : l2Span l2Data 1795 4 := by decide +kernel
theorem lp1799 : l2Span l2Data 1799 1 := by decide +kernel
theorem lp1800 : l2Span l2Data 1800 5 := by decide +kernel
theorem lp1805 : l2Span l2Data 1805 8 := by decide +kernel
theorem lp1813 : l2Span l2Data 1813 1 := by decide +kernel
theorem lp1814 : l2Span l2Data 1814 1 := by decide +kernel
theorem lp1815 : l2Span l2Data 1815 1 := by decide +kernel
theorem lp1816 : l2Span l2Data 1816 1 := by decide +kernel
theorem lp1817 : l2Span l2Data 1817 1 := by decide +kernel
theorem lp1818 : l2Span l2Data 1818 1 := by decide +kernel
theorem lp1819 : l2Span l2Data 1819 1 := by decide +kernel
theorem lp1820 : l2Span l2Data 1820 1 := by decide +kernel
theorem lp1821 : l2Span l2Data 1821 1 := by decide +kernel
theorem lp1822 : l2Span l2Data 1822 1 := by decide +kernel
theorem lp1823 : l2Span l2Data 1823 1 := by decide +kernel
theorem lp1824 : l2Span l2Data 1824 1 := by decide +kernel
theorem lp1825 : l2Span l2Data 1825 1 := by decide +kernel
theorem lp1826 : l2Span l2Data 1826 1 := by decide +kernel
theorem lp1827 : l2Span l2Data 1827 1 := by decide +kernel
theorem lp1828 : l2Span l2Data 1828 1 := by decide +kernel
theorem lp1829 : l2Span l2Data 1829 3 := by decide +kernel
theorem lp1832 : l2Span l2Data 1832 1 := by decide +kernel
theorem lp1833 : l2Span l2Data 1833 1 := by decide +kernel
theorem lp1834 : l2Span l2Data 1834 1 := by decide +kernel
theorem lp1835 : l2Span l2Data 1835 1 := by decide +kernel
theorem lp1836 : l2Span l2Data 1836 1 := by decide +kernel
theorem lp1837 : l2Span l2Data 1837 1 := by decide +kernel
theorem lp1838 : l2Span l2Data 1838 3 := by decide +kernel
theorem lp1841 : l2Span l2Data 1841 1 := by decide +kernel
theorem lp1842 : l2Span l2Data 1842 1 := by decide +kernel
theorem lp1843 : l2Span l2Data 1843 1 := by decide +kernel
theorem lp1844 : l2Span l2Data 1844 1 := by decide +kernel
theorem lp1845 : l2Span l2Data 1845 1 := by decide +kernel
theorem lp1846 : l2Span l2Data 1846 1 := by decide +kernel
theorem lp1847 : l2Span l2Data 1847 1 := by decide +kernel
theorem lp1848 : l2Span l2Data 1848 1 := by decide +kernel
theorem lp1849 : l2Span l2Data 1849 2 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2All : l2Span l2Data 0 1851 := (lcBloc 0 1095 756 (lcBloc 0 607 488 (lcBloc 0 311 296 (lcBloc 0 146 165 (lcBloc 0 81 65 (lcBloc 0 37 44 (lcBloc 0 23 14 (lcBloc 0 11 12 lp0 (lcBloc 11 6 6 lp11 lp17)) (lcBloc 23 12 2 (lcBloc 23 6 6 lp23 lp29) (lcBloc 35 1 1 lp35 lp36))) (lcBloc 37 12 32 (lcBloc 37 3 9 lp37 (lcBloc 40 2 7 lp40 lp42)) (lcBloc 49 18 14 (lcBloc 49 10 8 lp49 lp59) (lcBloc 67 9 5 lp67 lp76)))) (lcBloc 81 31 34 (lcBloc 81 10 21 (lcBloc 81 6 4 lp81 (lcBloc 87 2 2 lp87 lp89)) (lcBloc 91 11 10 (lcBloc 91 3 8 lp91 lp94) (lcBloc 102 7 3 lp102 lp109))) (lcBloc 112 19 15 (lcBloc 112 9 10 (lcBloc 112 1 8 lp112 lp113) (lcBloc 121 2 8 lp121 lp123)) (lcBloc 131 10 5 (lcBloc 131 2 8 lp131 lp133) (lcBloc 141 1 4 lp141 lp142))))) (lcBloc 146 87 78 (lcBloc 146 51 36 (lcBloc 146 25 26 (lcBloc 146 10 15 lp146 (lcBloc 156 10 5 lp156 lp166)) (lcBloc 171 12 14 (lcBloc 171 9 3 lp171 lp180) (lcBloc 183 5 9 lp183 lp188))) (lcBloc 197 9 27 (lcBloc 197 3 6 lp197 (lcBloc 200 4 2 lp200 lp204)) (lcBloc 206 13 14 (lcBloc 206 1 12 lp206 lp207) (lcBloc 219 8 6 lp219 lp227)))) (lcBloc 233 27 51 (lcBloc 233 16 11 (lcBloc 233 4 12 lp233 (lcBloc 237 7 5 lp237 lp244)) (lcBloc 249 4 7 (lcBloc 249 2 2 lp249 lp251) (lcBloc 253 1 6 lp253 lp254))) (lcBloc 260 31 20 (lcBloc 260 17 14 (lcBloc 260 9 8 lp260 lp269) (lcBloc 277 11 3 lp277 lp288)) (lcBloc 291 12 8 (lcBloc 291 6 6 lp291 lp297) (lcBloc 303 7 1 lp303 lp310)))))) (lcBloc 311 145 151 (lcBloc 311 88 57 (lcBloc 311 45 43 (lcBloc 311 14 31 (lcBloc 311 1 13 lp311 (lcBloc 312 4 9 lp312 lp316)) (lcBloc 325 16 15 (lcBloc 325 10 6 lp325 lp335) (lcBloc 341 11 4 lp341 lp352))) (lcBloc 356 26 17 (lcBloc 356 8 18 lp356 (lcBloc 364 12 6 lp364 lp376)) (lcBloc 382 11 6 (lcBloc 382 8 3 lp382 lp390) (lcBloc 393 4 2 lp393 lp397)))) (lcBloc 399 30 27 (lcBloc 399 16 14 (lcBloc 399 7 9 lp399 (lcBloc 406 2 7 lp406 lp408)) (lcBloc 415 6 8 (lcBloc 415 1 5 lp415 lp416) (lcBloc 421 5 3 lp421 lp426))) (lcBloc 429 16 11 (lcBloc 429 6 10 (lcBloc 429 4 2 lp429 lp433) (lcBloc 435 1 9 lp435 lp436)) (lcBloc 445 4 7 (lcBloc 445 2 2 lp445 lp447) (lcBloc 449 1 6 lp449 lp450))))) (lcBloc 456 84 67 (lcBloc 456 41 43 (lcBloc 456 19 22 (lcBloc 456 4 15 lp456 (lcBloc 460 6 9 lp460 lp466)) (lcBloc 475 16 6 (lcBloc 475 9 7 lp475 lp484) (lcBloc 491 5 1 lp491 lp496))) (lcBloc 497 24 19 (lcBloc 497 10 14 (lcBloc 497 6 4 lp497 lp503) (lcBloc 507 8 6 lp507 lp515)) (lcBloc 521 8 11 (lcBloc 521 2 6 lp521 lp523) (lcBloc 529 10 1 lp529 lp539)))) (lcBloc 540 25 42 (lcBloc 540 10 15 (lcBloc 540 1 9 lp540 (lcBloc 541 2 7 lp541 lp543)) (lcBloc 550 7 8 (lcBloc 550 1 6 lp550 lp551) (lcBloc 557 1 7 lp557 lp558))) (lcBloc 565 11 31 (lcBloc 565 4 7 (lcBloc 565 2 2 lp565 lp567) (lcBloc 569 6 1 lp569 lp575)) (lcBloc 576 15 16 (lcBloc 576 9 6 lp576 lp585) (lcBloc 591 8 8 lp591 lp599))))))) (lcBloc 607 304 184 (lcBloc 607 135 169 (lcBloc 607 80 55 (lcBloc 607 46 34 (lcBloc 607 23 23 (lcBloc 607 7 16 lp607 (lcBloc 614 7 9 lp614 lp621)) (lcBloc 630 16 7 (lcBloc 630 8 8 lp630 lp638) (lcBloc 646 4 3 lp646 lp650))) (lcBloc 653 17 17 (lcBloc 653 3 14 lp653 (lcBloc 656 8 6 lp656 lp664)) (lcBloc 670 9 8 (lcBloc 670 3 6 lp670 lp673) (lcBloc 679 7 1 lp679 lp686)))) (lcBloc 687 29 26 (lcBloc 687 13 16 (lcBloc 687 4 9 lp687 (lcBloc 691 5 4 lp691 lp696)) (lcBloc 700 6 10 (lcBloc 700 3 3 lp700 lp703) (lcBloc 706 3 7 lp706 lp709))) (lcBloc 716 10 16 (lcBloc 716 5 5 (lcBloc 716 1 4 lp716 lp717) (lcBloc 721 1 4 lp721 lp722)) (lcBloc 726 5 11 (lcBloc 726 1 4 lp726 lp727) (lcBloc 731 7 4 lp731 lp738))))) (lcBloc 742 79 90 (lcBloc 742 39 40 (lcBloc 742 7 32 (lcBloc 742 2 5 lp742 (lcBloc 744 1 4 lp744 lp745)) (lcBloc 749 9 23 (lcBloc 749 7 2 lp749 lp756) (lcBloc 758 12 11 lp758 lp770))) (lcBloc 781 20 20 (lcBloc 781 10 10 (lcBloc 781 7 3 lp781 lp788) (lcBloc 791 5 5 lp791 lp796)) (lcBloc 801 9 11 (lcBloc 801 4 5 lp801 lp805) (lcBloc 810 7 4 lp810 lp817)))) (lcBloc 821 41 49 (lcBloc 821 12 29 (lcBloc 821 10 2 lp821 (lcBloc 831 1 1 lp831 lp832)) (lcBloc 833 18 11 (lcBloc 833 9 9 lp833 lp842) (lcBloc 851 3 8 lp851 lp854))) (lcBloc 862 17 32 (lcBloc 862 9 8 (lcBloc 862 3 6 lp862 lp865) (lcBloc 871 7 1 lp871 lp878)) (lcBloc 879 20 12 (lcBloc 879 9 11 lp879 lp888) (lcBloc 899 9 3 lp899 lp908)))))) (lcBloc 911 91 93 (lcBloc 911 58 33 (lcBloc 911 26 32 (lcBloc 911 10 16 (lcBloc 911 4 6 lp911 (lcBloc 915 2 4 lp915 lp917)) (lcBloc 921 8 8 (lcBloc 921 2 6 lp921 lp923) (lcBloc 929 5 3 lp929 lp934))) (lcBloc 937 14 18 (lcBloc 937 3 11 lp937 (lcBloc 940 5 6 lp940 lp945)) (lcBloc 951 6 12 (lcBloc 951 1 5 lp951 lp952) (lcBloc 957 9 3 lp957 lp966)))) (lcBloc 969 16 17 (lcBloc 969 3 13 (lcBloc 969 1 2 lp969 (lcBloc 970 1 1 lp970 lp971)) (lcBloc 972 5 8 (lcBloc 972 3 2 lp972 lp975) (lcBloc 977 3 5 lp977 lp980))) (lcBloc 985 8 9 (lcBloc 985 5 3 (lcBloc 985 2 3 lp985 lp987) (lcBloc 990 1 2 lp990 lp991)) (lcBloc 993 2 7 (lcBloc 993 1 1 lp993 lp994) (lcBloc 995 3 4 lp995 lp998))))) (lcBloc 1002 41 52 (lcBloc 1002 20 21 (lcBloc 1002 7 13 (lcBloc 1002 1 6 lp1002 (lcBloc 1003 3 3 lp1003 lp1006)) (lcBloc 1009 9 4 (lcBloc 1009 4 5 lp1009 lp1013) (lcBloc 1018 2 2 lp1018 lp1020))) (lcBloc 1022 9 12 (lcBloc 1022 7 2 (lcBloc 1022 4 3 lp1022 lp1026) (lcBloc 1029 1 1 lp1029 lp1030)) (lcBloc 1031 4 8 (lcBloc 1031 2 2 lp1031 lp1033) (lcBloc 1035 3 5 lp1035 lp1038)))) (lcBloc 1043 18 34 (lcBloc 1043 8 10 (lcBloc 1043 1 7 lp1043 (lcBloc 1044 6 1 lp1044 lp1050)) (lcBloc 1051 7 3 (lcBloc 1051 1 6 lp1051 lp1052) (lcBloc 1058 1 2 lp1058 lp1059))) (lcBloc 1061 23 11 (lcBloc 1061 16 7 (lcBloc 1061 5 11 lp1061 lp1066) (lcBloc 1077 4 3 lp1077 lp1081)) (lcBloc 1084 5 6 (lcBloc 1084 1 4 lp1084 lp1085) (lcBloc 1089 4 2 lp1089 lp1093)))))))) (lcBloc 1095 378 378 (lcBloc 1095 186 192 (lcBloc 1095 95 91 (lcBloc 1095 40 55 (lcBloc 1095 24 16 (lcBloc 1095 8 16 (lcBloc 1095 2 6 lp1095 (lcBloc 1097 4 2 lp1097 lp1101)) (lcBloc 1103 7 9 (lcBloc 1103 4 3 lp1103 lp1107) (lcBloc 1110 1 8 lp1110 lp1111))) (lcBloc 1119 4 12 (lcBloc 1119 2 2 lp1119 (lcBloc 1121 1 1 lp1121 lp1122)) (lcBloc 1123 10 2 (lcBloc 1123 5 5 lp1123 lp1128) (lcBloc 1133 1 1 lp1133 lp1134)))) (lcBloc 1135 24 31 (lcBloc 1135 8 16 (lcBloc 1135 5 3 lp1135 (lcBloc 1140 2 1 lp1140 lp1142)) (lcBloc 1143 8 8 (lcBloc 1143 1 7 lp1143 lp1144) (lcBloc 1151 4 4 lp1151 lp1155))) (lcBloc 1159 16 15 (lcBloc 1159 8 8 (lcBloc 1159 1 7 lp1159 lp1160) (lcBloc 1167 5 3 lp1167 lp1172)) (lcBloc 1175 3 12 (lcBloc 1175 1 2 lp1175 lp1176) (lcBloc 1178 7 5 lp1178 lp1185))))) (lcBloc 1190 33 58 (lcBloc 1190 18 15 (lcBloc 1190 6 12 (lcBloc 1190 4 2 lp1190 (lcBloc 1194 1 1 lp1194 lp1195)) (lcBloc 1196 3 9 (lcBloc 1196 2 1 lp1196 lp1198) (lcBloc 1199 5 4 lp1199 lp1204))) (lcBloc 1208 9 6 (lcBloc 1208 3 6 (lcBloc 1208 2 1 lp1208 lp1210) (lcBloc 1211 4 2 lp1211 lp1215)) (lcBloc 1217 4 2 (lcBloc 1217 3 1 lp1217 lp1220) (lcBloc 1221 1 1 lp1221 lp1222)))) (lcBloc 1223 20 38 (lcBloc 1223 10 10 (lcBloc 1223 3 7 lp1223 (lcBloc 1226 6 1 lp1226 lp1232)) (lcBloc 1233 4 6 (lcBloc 1233 3 1 lp1233 lp1236) (lcBloc 1237 1 5 lp1237 lp1238))) (lcBloc 1243 16 22 (lcBloc 1243 11 5 (lcBloc 1243 2 9 lp1243 lp1245) (lcBloc 1254 2 3 lp1254 lp1256)) (lcBloc 1259 13 9 (lcBloc 1259 11 2 lp1259 lp1270) (lcBloc 1272 4 5 lp1272 lp1276)))))) (lcBloc 1281 91 101 (lcBloc 1281 48 43 (lcBloc 1281 30 18 (lcBloc 1281 18 12 (lcBloc 1281 2 16 lp1281 (lcBloc 1283 5 11 lp1283 lp1288)) (lcBloc 1299 7 5 (lcBloc 1299 5 2 lp1299 lp1304) (lcBloc 1306 1 4 lp1306 lp1307))) (lcBloc 1311 4 14 (lcBloc 1311 1 3 lp1311 (lcBloc 1312 1 2 lp1312 lp1313)) (lcBloc 1315 8 6 (lcBloc 1315 3 5 lp1315 lp1318) (lcBloc 1323 3 3 lp1323 lp1326)))) (lcBloc 1329 12 31 (lcBloc 1329 6 6 (lcBloc 1329 3 3 lp1329 (lcBloc 1332 2 1 lp1332 lp1334)) (lcBloc 1335 3 3 (lcBloc 1335 1 2 lp1335 lp1336) (lcBloc 1338 2 1 lp1338 lp1340))) (lcBloc 1341 14 17 (lcBloc 1341 4 10 (lcBloc 1341 3 1 lp1341 lp1344) (lcBloc 1345 4 6 lp1345 lp1349)) (lcBloc 1355 5 12 (lcBloc 1355 3 2 lp1355 lp1358) (lcBloc 1360 7 5 lp1360 lp1367))))) (lcBloc 1372 41 60 (lcBloc 1372 26 15 (lcBloc 1372 11 15 (lcBloc 1372 6 5 lp1372 (lcBloc 1378 3 2 lp1378 lp1381)) (lcBloc 1383 10 5 (lcBloc 1383 8 2 lp1383 lp1391) (lcBloc 1393 3 2 lp1393 lp1396))) (lcBloc 1398 9 6 (lcBloc 1398 6 3 (lcBloc 1398 1 5 lp1398 lp1399) (lcBloc 1404 1 2 lp1404 lp1405)) (lcBloc 1407 2 4 (lcBloc 1407 1 1 lp1407 lp1408) (lcBloc 1409 1 3 lp1409 lp1410)))) (lcBloc 1413 20 40 (lcBloc 1413 10 10 (lcBloc 1413 1 9 lp1413 (lcBloc 1414 6 3 lp1414 lp1420)) (lcBloc 1423 5 5 (lcBloc 1423 3 2 lp1423 lp1426) (lcBloc 1428 1 4 lp1428 lp1429))) (lcBloc 1433 21 19 (lcBloc 1433 13 8 (lcBloc 1433 9 4 lp1433 lp1442) (lcBloc 1446 4 4 lp1446 lp1450)) (lcBloc 1454 14 5 (lcBloc 1454 5 9 lp1454 lp1459) (lcBloc 1468 2 3 lp1468 lp1470))))))) (lcBloc 1473 214 164 (lcBloc 1473 114 100 (lcBloc 1473 54 60 (lcBloc 1473 36 18 (lcBloc 1473 22 14 (lcBloc 1473 3 19 lp1473 (lcBloc 1476 8 11 lp1476 lp1484)) (lcBloc 1495 7 7 (lcBloc 1495 2 5 lp1495 lp1497) (lcBloc 1502 4 3 lp1502 lp1506))) (lcBloc 1509 9 9 (lcBloc 1509 1 8 lp1509 (lcBloc 1510 7 1 lp1510 lp1517)) (lcBloc 1518 4 5 (lcBloc 1518 3 1 lp1518 lp1521) (lcBloc 1522 1 4 lp1522 lp1523)))) (lcBloc 1527 27 33 (lcBloc 1527 5 22 (lcBloc 1527 2 3 lp1527 (lcBloc 1529 2 1 lp1529 lp1531)) (lcBloc 1532 13 9 (lcBloc 1532 12 1 lp1532 lp1544) (lcBloc 1545 6 3 lp1545 lp1551))) (lcBloc 1554 16 17 (lcBloc 1554 9 7 (lcBloc 1554 5 4 lp1554 lp1559) (lcBloc 1563 5 2 lp1563 lp1568)) (lcBloc 1570 7 10 (lcBloc 1570 1 6 lp1570 lp1571) (lcBloc 1577 7 3 lp1577 lp1584))))) (lcBloc 1587 65 35 (lcBloc 1587 23 42 (lcBloc 1587 12 11 (lcBloc 1587 4 8 lp1587 (lcBloc 1591 5 3 lp1591 lp1596)) (lcBloc 1599 4 7 (lcBloc 1599 2 2 lp1599 lp1601) (lcBloc 1603 2 5 lp1603 lp1605))) (lcBloc 1610 18 24 (lcBloc 1610 5 13 (lcBloc 1610 1 4 lp1610 lp1611) (lcBloc 1615 1 12 lp1615 lp1616)) (lcBloc 1628 13 11 (lcBloc 1628 6 7 lp1628 lp1634) (lcBloc 1641 4 7 lp1641 lp1645)))) (lcBloc 1652 24 11 (lcBloc 1652 16 8 (lcBloc 1652 6 10 lp1652 (lcBloc 1658 4 6 lp1658 lp1662)) (lcBloc 1668 3 5 (lcBloc 1668 2 1 lp1668 lp1670) (lcBloc 1671 1 4 lp1671 lp1672))) (lcBloc 1676 7 4 (lcBloc 1676 2 5 (lcBloc 1676 1 1 lp1676 lp1677) (lcBloc 1678 3 2 lp1678 lp1681)) (lcBloc 1683 2 2 (lcBloc 1683 1 1 lp1683 lp1684) (lcBloc 1685 1 1 lp1685 lp1686)))))) (lcBloc 1687 129 35 (lcBloc 1687 85 44 (lcBloc 1687 35 50 (lcBloc 1687 5 30 (lcBloc 1687 1 4 lp1687 (lcBloc 1688 1 3 lp1688 lp1689)) (lcBloc 1692 24 6 (lcBloc 1692 12 12 lp1692 lp1704) (lcBloc 1716 5 1 lp1716 lp1721))) (lcBloc 1722 20 30 (lcBloc 1722 2 18 lp1722 (lcBloc 1724 6 12 lp1724 lp1730)) (lcBloc 1742 19 11 (lcBloc 1742 7 12 lp1742 lp1749) (lcBloc 1761 6 5 lp1761 lp1767)))) (lcBloc 1772 18 26 (lcBloc 1772 9 9 (lcBloc 1772 6 3 lp1772 (lcBloc 1778 2 1 lp1778 lp1780)) (lcBloc 1781 5 4 (lcBloc 1781 2 3 lp1781 lp1783) (lcBloc 1786 2 2 lp1786 lp1788))) (lcBloc 1790 15 11 (lcBloc 1790 9 6 (lcBloc 1790 5 4 lp1790 lp1795) (lcBloc 1799 1 5 lp1799 lp1800)) (lcBloc 1805 9 2 (lcBloc 1805 8 1 lp1805 lp1813) (lcBloc 1814 1 1 lp1814 lp1815))))) (lcBloc 1816 17 18 (lcBloc 1816 7 10 (lcBloc 1816 3 4 (lcBloc 1816 1 2 lp1816 (lcBloc 1817 1 1 lp1817 lp1818)) (lcBloc 1819 2 2 (lcBloc 1819 1 1 lp1819 lp1820) (lcBloc 1821 1 1 lp1821 lp1822))) (lcBloc 1823 4 6 (lcBloc 1823 2 2 (lcBloc 1823 1 1 lp1823 lp1824) (lcBloc 1825 1 1 lp1825 lp1826)) (lcBloc 1827 2 4 (lcBloc 1827 1 1 lp1827 lp1828) (lcBloc 1829 3 1 lp1829 lp1832)))) (lcBloc 1833 9 9 (lcBloc 1833 3 6 (lcBloc 1833 1 2 lp1833 (lcBloc 1834 1 1 lp1834 lp1835)) (lcBloc 1836 2 4 (lcBloc 1836 1 1 lp1836 lp1837) (lcBloc 1838 3 1 lp1838 lp1841))) (lcBloc 1842 4 5 (lcBloc 1842 2 2 (lcBloc 1842 1 1 lp1842 lp1843) (lcBloc 1844 1 1 lp1844 lp1845)) (lcBloc 1846 2 3 (lcBloc 1846 1 1 lp1846 lp1847) (lcBloc 1848 1 2 lp1848 lp1849)))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R5 (ih : l2IH 5) : Wide 208 (lb 5-1) (basis 5) := by
  have h := l2Global l2All 0 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R15 (ih : l2IH 15) : Wide 208 (lb 15-1) (basis 15) := by
  have h := l2Global l2All 1 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R19 (ih : l2IH 19) : Wide 208 (lb 19-1) (basis 19) := by
  have h := l2Global l2All 2 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R21 (ih : l2IH 21) : Wide 208 (lb 21-1) (basis 21) := by
  have h := l2Global l2All 3 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R23 (ih : l2IH 23) : Wide 208 (lb 23-1) (basis 23) := by
  have h := l2Global l2All 4 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R27 (ih : l2IH 27) : Wide 208 (lb 27-1) (basis 27) := by
  have h := l2Global l2All 5 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R31 (ih : l2IH 31) : Wide 208 (lb 31-1) (basis 31) := by
  have h := l2Global l2All 12 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R51 (ih : l2IH 51) : Wide 208 (lb 51-1) (basis 51) := by
  have h := l2Global l2All 13 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R55 (ih : l2IH 55) : Wide 208 (lb 55-1) (basis 55) := by
  have h := l2Global l2All 14 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R63 (ih : l2IH 63) : Wide 208 (lb 63-1) (basis 63) := by
  have h := l2Global l2All 43 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R83 (ih : l2IH 83) : Wide 208 (lb 83-1) (basis 83) := by
  have h := l2Global l2All 44 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R85 (ih : l2IH 85) : Wide 208 (lb 85-1) (basis 85) := by
  have h := l2Global l2All 64 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R87 (ih : l2IH 87) : Wide 208 (lb 87-1) (basis 87) := by
  have h := l2Global l2All 65 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R91 (ih : l2IH 91) : Wide 208 (lb 91-1) (basis 91) := by
  have h := l2Global l2All 69 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R95 (ih : l2IH 95) : Wide 208 (lb 95-1) (basis 95) := by
  have h := l2Global l2All 542 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R103 (ih : l2IH 103) : Wide 208 (lb 103-1) (basis 103) := by
  have h := l2Global l2All 544 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R111 (ih : l2IH 111) : Wide 208 (lb 111-1) (basis 111) := by
  have h := l2Global l2All 1430 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R115 (ih : l2IH 115) : Wide 208 (lb 115-1) (basis 115) := by
  have h := l2Global l2All 1431 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R119 (ih : l2IH 119) : Wide 208 (lb 119-1) (basis 119) := by
  have h := l2Global l2All 1673 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2R123 (ih : l2IH 123) : Wide 208 (lb 123-1) (basis 123) := by
  have h := l2Global l2All 1682 (by decide)
  exact h ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem l2rep (s : Fin 127) (hs : s.val ∈ repsIso) (ih : l2IH s.val) : Wide 208 (lb s.val-1) (basis s.val) := by
  simp only [repsIso,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq] at ih ⊢
  · exact l2R5 ih
  · exact l2R15 ih
  · exact l2R19 ih
  · exact l2R21 ih
  · exact l2R23 ih
  · exact l2R27 ih
  · exact l2R31 ih
  · exact l2R51 ih
  · exact l2R55 ih
  · exact l2R63 ih
  · exact l2R83 ih
  · exact l2R85 ih
  · exact l2R87 ih
  · exact l2R91 ih
  · exact l2R95 ih
  · exact l2R103 ih
  · exact l2R111 ih
  · exact l2R115 ih
  · exact l2R119 ih
  · exact l2R123 ih
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem petits (s : Fin 127) (h : 0 < lb s.val) : Wide 208 (lb s.val - 1) (basis s.val) := petitsParIso l2rep s h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem racine (H : ∀ t : Fin 127, 0 < lb t.val → Wide 208 (lb t.val-1) (basis t.val)) : Ban 208 11 (basis 127) := by
  have w := l2Global l2All 1850 (by decide)
  have cert : Wide 208 11 (basis 127) := w (fun t _ hp => H t hp)
  intro k lim run
  exact cert ⟨k,_,lim,run,fun x hx => List.mem_toFinset.mp hx⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def posBits : ℕ := (fromWords [0xc183060c1830,0x60c183060c183060,0xa142850a142850a1,0x42850a1428508912,0x2448912244891224,0x48912244850a1428,0x50a142850a142850,0xa14283060c183060,0xc183060c183060c1,0x50a142850a142850,0xa142850a14284489,0x1224489122448912,0x2448912242850a14,0x2850a142850a1428,0x50a12850a142850a,0x142850a142850a14,0x2448912244891224,0x4891224489122244,0x8912244891224489,0x12244891142850a1,0x42850a142850a142,0x850a0a142850a142,0x850a142850a14285])
def negBits : ℕ := (fromWords [0x910182440608,0xc12203040608080,0x9101824406080c12,0x2030406080809101,0x824406080c122030,0x4060808091018244,0x6080c1220304060,0x8080910182440608,0xc12203040608080,0x9101824406080c12,0x2030406080809101,0x824406080c122030,0x4060808091018244,0x6080c1220304060,0x8080910182440608,0xc12203040608080,0x9101824406080c12,0x2030406080809101,0x824406080c122030,0x4060808091018244,0x6080c1220304060,0x8080910182440608,0xc12203040608080])
def sample (bank : ℕ) (i : Fin 208) (j : Fin 7) := bank.testBit (7*i.val+j.val)
def inputs : List ℕ := basis 127
def seeds : List Wire := inputs.map (fun a => (false,a))
set_option maxHeartbeats 1000000 in
theorem listed : ∀ i : Fin 208, seeds.map (read i.val)=List.ofFn (sample posBits i) ∧
    seeds.map (read (208+i.val))=List.ofFn (sample negBits i) := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem labels : ∀ i : Fin 208, graph (sample posBits i)=true ∧ graph (sample negBits i)=false := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem essential : ∀ a∈inputs, ∃ i : Fin 208, ∀ b∈inputs, b.testBit i.val≠b.testBit (208+i.val) → b=a := by decide +kernel
theorem initial {k S} (live : Live 208 k S) (sub : ∀ a∈S,a∈inputs) : S=inputs.toFinset := by
  apply Finset.Subset.antisymm (fun a ha => List.mem_toFinset.mpr (sub a ha))
  intro a ha
  obtain ⟨i,h⟩ := essential a (List.mem_toFinset.mp ha)
  obtain ⟨b,hb,sep⟩ := liveSeparates live i.val i.isLt
  exact h b (sub b hb) sep ▸ hb
theorem trace (C : Circuit) (fan : FanInTwo C) (eq : circuitFun 7 C=graph) :
    ∃ k≤C.gates.countP counted, Live 208 k inputs.toFinset := by
  let final := execute C.gates seeds
  let out := final.getD C.output zero
  have ev (i : ℕ) : read i out = C.eval (seeds.map (read i)) := by
    rw [show read i out = (final.map (read i)).getD C.output false from (read_get i final C.output).symm]
    rw [show final=execute C.gates seeds from rfl,execute_read i _ _ fan];rfl
  have result (x : Fin 7 → Bool) : C.eval (List.ofFn x)=graph x := congrFun eq x
  have good : Good 208 out.2 := by
    intro i hi same
    let j : Fin 208 := ⟨i,hi⟩
    have diff : read i out=read (208+i) out := by simp [read,same]
    have p := ev i;have n := ev (208+i)
    rw [(listed j).1,result,(labels j).1] at p
    rw [(listed j).2,result,(labels j).2] at n
    rw [p,n] at diff;contradiction
  have nz : out.2≠0 := by
    intro z;have bad := good 0 (by decide);simp [z] at bad
  have found : out.2∈ reps final := (get_simple final C.output).resolve_left nz
  obtain ⟨k,S,limit,live,sub⟩ := extract good nz C.gates seeds found
  have stays : ∀ a∈S, a∈inputs := by simpa [reps,seeds,List.map_map,Function.comp_def] using sub
  exact ⟨k,limit,initial live stays ▸ live⟩

theorem lt_count {gs : List Gate} (h : ∃ g ∈ gs, g.op = .not) : gs.countP counted < gs.length := by
  apply Nat.lt_of_le_of_ne List.countP_le_length
  intro eq
  obtain ⟨g,hg,hop⟩ := h
  have bad := List.countP_eq_length.mp eq g hg
  simp [counted,hop] at bad

theorem finit (cert : Ban 208 11 (basis 127)) : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o hfan _ he
  by_cases hn : ∃ g ∈ gs, g.op = .not
  · have fan : FanInTwo ⟨gs,o⟩ := fun g hg => ⟨(hfan g hg).1,(hfan g hg).2⟩
    obtain ⟨k,kle,live⟩ := trace ⟨gs,o⟩ fan (funext he)
    have grand : 12 ≤ k := by
      by_contra! small
      exact cert k (by omega) live
    have less := lt_count hn
    change k ≤ gs.countP counted at kle
    exact ⟨temoin,19,legalite,by change 13 ≤ gs.length; omega,correct⟩
  · refine ⟨gs,o,?_,le_rfl,he⟩
    intro g hg
    exact ⟨(hfan g hg).1.imp_right (fun h => h.resolve_right (fun e => hn ⟨g,hg,e⟩)),(hfan g hg).2⟩

end PEqualNP.Outside.L_meta_122084.SmallBody



namespace PEqualNP.Outside.L_meta_122084.SmallResult

theorem noSavings : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  exact PEqualNP.Outside.L_meta_122084.SmallBody.finit (PEqualNP.Outside.L_meta_122084.SmallBody.racine PEqualNP.Outside.L_meta_122084.SmallBody.petits)

end PEqualNP.Outside.L_meta_122084.SmallResult


namespace PEqualNP.Outside.L_meta_122084.TwinLift

open PEqualNP.CircuitLowerBounds

def stepG (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map (fun i => ws.getD i false))]

def rewire (r : Nat → Nat) (g : Gate) : Gate := ⟨g.op, g.inputs.map r⟩

theorem foldSim (r : Nat → Nat) (hf : ∀ i, i < 7 → r i < 9)
    (hi : ∀ i, 7 ≤ i → r i = i + 2) (gs : List Gate) (xs ys : List Bool)
    (hlen : ys.length = xs.length + 2) (hmin : 7 ≤ xs.length)
    (hxs : ∀ i, ys.getD (r i) false = xs.getD i false) :
    ∀ i, ((gs.map (rewire r)).foldl stepG ys).getD (r i) false =
      (gs.foldl stepG xs).getD i false := by
  induction gs generalizing xs ys with
  | nil => exact hxs
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hg : (rewire r g).op.eval ((rewire r g).inputs.map (fun j => ys.getD j false)) =
        g.op.eval (g.inputs.map fun i => xs.getD i false) := by
      simp only [rewire, List.map_map, Function.comp_def, hxs]
    apply ih
    · simp [stepG, hlen, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [stepG]; omega
    · intro i
      unfold stepG
      rw [hg]
      by_cases hx : i < xs.length
      · have hy : r i < ys.length := by
          by_cases he : i < 7
          · have := hf i he
            omega
          · rw [hi i (by omega)]
            omega
        rw [List.getD_append _ _ _ _ hy, List.getD_append _ _ _ _ hx, hxs]
      · have he := hi i (by omega)
        rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
        congr 1
        omega

def ren (i : Nat) : Nat := if i < 7 then ([6, 0, 8, 4, 5, 3, 7] : List ℕ).getD i 0 else i + 2

def merged (x : Fin 8 → Bool) : Fin 7 → Bool := ![x 6, x 0, x 1 || x 2, x 4, x 5, x 3, x 7]

def firstGate : Gate := ⟨.or, [1, 2]⟩

theorem renSmall (i : Nat) (hi : i < 7) : ren i < 9 := by
  interval_cases i <;> decide

theorem renBig (i : Nat) (hi : 7 ≤ i) : ren i = i + 2 := by simp [ren, Nat.not_lt.mpr hi]

theorem initMap (x : Fin 8 → Bool) (i : Nat) :
    (stepG (List.ofFn x) firstGate).getD (ren i) false = (List.ofFn (merged x)).getD i false := by
  by_cases h : i < 7
  · interval_cases i <;> simp [stepG, firstGate, GateOp.eval, ren, merged, List.ofFn_succ, List.getD]
  · have he : 7 ≤ i := by omega
    rw [renBig _ he, List.getD_eq_default _ _ (by simp [stepG]; omega),
      List.getD_eq_default _ _ (by simp; omega)]

theorem evalLift (gs : List Gate) (out : Nat) (x : Fin 8 → Bool) :
    Circuit.eval ⟨firstGate :: gs.map (rewire ren), ren out⟩ (List.ofFn x) =
      Circuit.eval ⟨gs, out⟩ (List.ofFn (merged x)) := by
  apply foldSim ren renSmall renBig gs (List.ofFn (merged x)) (stepG (List.ofFn x) firstGate)
  · simp [stepG]
  · simp
  · exact initMap x

theorem basisLift (gs : List Gate)
    (hs : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ firstGate :: gs.map (rewire ren), (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  rintro g (hg : g ∈ _)
  rcases List.mem_cons.1 hg with rfl | h
  · exact ⟨Or.inr rfl, by decide⟩
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.1 h
    simpa [rewire] using hs v hv

end PEqualNP.Outside.L_meta_122084.TwinLift


namespace PEqualNP.Outside.L_meta_122084.Elim
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def negOp : GateOp → Bool
  | .not => true
  | _ => false

def negGate (g : Gate) : Bool := negOp g.op

def oneNeg (gs : List Gate) : Prop :=
  ∀ i j : Fin gs.length, (gs.get i).op = .not → (gs.get j).op = .not → i = j

theorem negGate_iff (g : Gate) : negGate g = true ↔ g.op = .not := by
  rcases g with ⟨o,is⟩
  cases o <;> simp [negGate,negOp]

theorem pairwise_count (gs : List Gate) :
    gs.Pairwise (fun a b => negGate a = true → negGate b ≠ true) ↔ gs.countP negGate ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.pairwise_cons,ih,List.countP_cons]
    by_cases h : negGate g = true
    · simp only [h,true_implies,if_true]
      rw [← List.countP_eq_zero]
      omega
    · simp [h]

theorem oneNeg_count (gs : List Gate) : oneNeg gs ↔ gs.countP negGate ≤ 1 := by
  rw [← pairwise_count,List.pairwise_iff_get]
  constructor
  · intro h i j hij hi hj
    exact (ne_of_lt hij) (h i j ((negGate_iff _).1 hi) ((negGate_iff _).1 hj))
  · intro h i j hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h i j hlt ((negGate_iff _).2 hi) ((negGate_iff _).2 hj)
    · exact h j i hlt ((negGate_iff _).2 hj) ((negGate_iff _).2 hi)

theorem simplify_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

theorem simplify_neg (o : GateOp) (m : ℕ) (ins : List Stat) :
    (simplify o m ins).1.toList.countP negGate ≤ (if negOp o then 1 else 0) := by
  cases h : (simplify o m ins).1 with
  | none => simp
  | some g =>
    have hop := simplify_op o m ins g (by rw [h]; rfl)
    simp [List.countP_cons,negGate,hop]

theorem elim_neg (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    (elim n gs acc).2.countP negGate ≤ acc.2.countP negGate + gs.countP negGate := by
  induction gs generalizing acc with
  | nil => simp [elim]
  | cons g gs ih =>
    rw [elim_cons,List.countP_cons]
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep,List.countP_append,negGate]
    have hs := simplify_neg g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    change (acc.2.countP negGate + (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList.countP negGate) + gs.countP negGate ≤
      acc.2.countP negGate + (gs.countP negGate + if negOp g.op then 1 else 0)
    omega

theorem norm_neg (gs : List Gate) : (gs.map normGate).countP negGate = gs.countP negGate := by
  have e : negGate ∘ normGate = negGate := by
    funext g
    rcases g with ⟨op,i⟩
    cases op <;> rfl
  rw [List.countP_map,e]

theorem gate_elim_one_not (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (C : Circuit) (ok : FanInTwo C) (one : oneNeg C.gates)
    (hev : ∀ x : Fin (n+1) → Bool, C.eval (List.ofFn x) = f x) :
    ∃ D : Circuit, FanInTwo D ∧ oneNeg D.gates ∧ D.gates.length + 1 ≤ C.gates.length ∧
      ∀ y : Fin n → Bool, D.eval (List.ofFn y) = f (Fin.snoc y b) := by
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ C.gates.length := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    have hneg : acc.2.countP negGate ≤ C.gates.countP negGate := by
      have h := elim_neg n gs (initStats n b, [])
      simpa only [hacc,hgs,List.countP_nil,Nat.zero_add,norm_neg] using h
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), (oneNeg_count _).2 (hneg.trans ((oneNeg_count _).1 one)), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.L_meta_122084.Elim

namespace PEqualNP.Outside.L_meta_122084.Permute
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TwinLift

def reorder (y : Fin 8 → Bool) : Fin 8 → Bool := ![y 1, y 2, y 7, y 5, y 3, y 4, y 0, y 6]
def perm (i : ℕ) : ℕ := if i < 8 then ([1, 2, 7, 5, 3, 4, 0, 6] : List ℕ).getD i 0 else i

theorem permSmall (i : ℕ) (h : i < 8) : perm i < 8 := by interval_cases i <;> decide

theorem permBig (i : ℕ) (h : 8 ≤ i) : perm i = i := by simp [perm, Nat.not_lt.mpr h]

theorem sim (gs : List Gate) (xs ys : List Bool) (hlen : ys.length = xs.length)
    (hmin : 8 ≤ xs.length) (hxs : ∀ i, ys.getD (perm i) false = xs.getD i false) :
    ∀ i, ((gs.map (rewire perm)).foldl stepG ys).getD (perm i) false =
      (gs.foldl stepG xs).getD i false := by
  induction gs generalizing xs ys with
  | nil => exact hxs
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hg : (rewire perm g).op.eval ((rewire perm g).inputs.map (fun j => ys.getD j false)) =
        g.op.eval (g.inputs.map fun i => xs.getD i false) := by
      simp only [rewire, List.map_map, Function.comp_def, hxs]
    apply ih
    · simp [stepG, hlen]
    · simp [stepG]; omega
    · intro i
      unfold stepG
      rw [hg]
      by_cases hx : i < xs.length
      · have hy : perm i < ys.length := by
          by_cases he : i < 8
          · have := permSmall i he
            omega
          · rw [permBig i (by omega)]
            omega
        rw [List.getD_append _ _ _ _ hy, List.getD_append _ _ _ _ hx, hxs]
      · have he := permBig i (by omega)
        rw [he, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hlen]

def circuit (gs : List Gate) (o : ℕ) : Circuit := ⟨gs.map (rewire perm), perm o⟩

theorem eval (gs : List Gate) (o : ℕ) (y : Fin 8 → Bool) :
    (circuit gs o).eval (List.ofFn y) = Circuit.eval ⟨gs,o⟩ (List.ofFn (reorder y)) := by
  apply sim gs (List.ofFn (reorder y)) (List.ofFn y) (by simp) (by simp)
  intro i
  by_cases h : i < 8
  · interval_cases i <;> simp [perm, reorder, List.ofFn_succ, List.getD]
  · rw [permBig _ (by omega), List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]

theorem ok (gs : List Gate) (o : ℕ) (legal : FanInTwo ⟨gs,o⟩) :
    FanInTwo (circuit gs o) := by
  rintro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hg
  simpa [rewire] using legal v hv

theorem one (gs : List Gate) (o : ℕ) (h : Elim.oneNeg gs) :
    Elim.oneNeg (circuit gs o).gates := by
  apply (Elim.oneNeg_count _).2
  change (gs.map (rewire perm)).countP Elim.negGate ≤ 1
  rw [List.countP_map]
  exact (Elim.oneNeg_count _).1 h

end PEqualNP.Outside.L_meta_122084.Permute

namespace PEqualNP.Outside.L_meta_122084.Target

def edge {n : ℕ} (es : List ℕ) (x : Fin n → Bool) := decide (∃ i < es.length / 2,
    (List.ofFn x).getD (es.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (es.getD (2 * i + 1) 0) false = true)
def graph7 : (Fin 7 → Bool) → Bool := edge [0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6]
def graph8 : (Fin 8 → Bool) → Bool := edge [0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7]
def standard (x : Fin 8 → Bool) : Bool := graph8 (Permute.reorder x)

theorem dep : ∃ x : Fin 8 → Bool, standard (Function.update x (Fin.last 7) (!x (Fin.last 7))) ≠ standard x :=
  ⟨fun i => decide (i = 0), by decide +kernel⟩

theorem nonconst : ∃ y y' : Fin 7 → Bool,
    standard (Fin.snoc y false) ≠ standard (Fin.snoc y' false) :=
  ⟨fun _ => false, fun i => decide (i = 0 ∨ i = 2), by decide +kernel⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem restrict_correct : ∀ x : Fin 7 → Bool, standard (Fin.snoc x false) = graph7 x := by
  intro x
  have eq : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] := by funext i; fin_cases i <;> rfl
  suffices h : ∀ a b c d e u v : Bool, standard (Fin.snoc ![a,b,c,d,e,u,v] false) = graph7 ![a,b,c,d,e,u,v] by
    conv_lhs => rw [eq]
    conv_rhs => rw [eq]
    exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem lift_correct : ∀ x : Fin 8 → Bool, graph7 (TwinLift.merged x) = graph8 x := by
  intro x
  have eq : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  suffices h : ∀ a b c d e u v w : Bool,
      graph7 (TwinLift.merged ![a,b,c,d,e,u,v,w]) = graph8 ![a,b,c,d,e,u,v,w] by
    conv_lhs => rw [eq]
    conv_rhs => rw [eq]
    exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  decide +kernel
end PEqualNP.Outside.L_meta_122084.Target

open PEqualNP.Outside.L_meta_122084 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_122084 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gs o legal one computes
  have valid : FanInTwo ⟨gs,o⟩ := by
    intro g hg
    obtain ⟨op, len⟩ := legal g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using op,len⟩
  obtain ⟨D, okD, oneD, saving, evalD⟩ := Elim.gate_elim_one_not 7 Target.standard false
    Target.dep Target.nonconst (Permute.circuit gs o) (Permute.ok gs o valid) (Permute.one gs o one)
    (fun y => (Permute.eval gs o y).trans (computes (Permute.reorder y)))
  have opsD : ∀ g ∈ D.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨op,len⟩ := okD g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using op,len⟩
  obtain ⟨M, j, basis, short, good⟩ := SmallResult.noSavings D.gates D.output opsD oneD
    (fun x => (evalD x).trans (Target.restrict_correct x))
  refine ⟨TwinLift.firstGate :: M.map (TwinLift.rewire TwinLift.ren), TwinLift.ren j,
    TwinLift.basisLift _ basis, ?_, ?_⟩
  · simp only [Permute.circuit, List.length_map] at saving
    simp only [List.length_cons, List.length_map]
    omega
  · intro x
    exact (TwinLift.evalLift _ _ x).trans ((good (TwinLift.merged x)).trans (Target.lift_correct x))
