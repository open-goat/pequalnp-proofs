import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_24527.Base

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
lemma ZZ {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
def ZU (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ ZU u target k (insert (bin d a b) U)
lemma ZU.stop {u} {target : Sig} (hp : proper target) : ZU u target 0 {target} := ⟨rfl, hp⟩
lemma ZU.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZU u target k (insert (bin d a b) U)) :
    ZU u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
lemma ZU.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), ZU u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (ZU.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZU u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (ZU.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : ZU u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma Zdi {u target k S} (h : ZU u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZU.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZoC {u target k S} (h : ZU u target k S) : S.card ≤ k + 1 := by
  induction h using ZU.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zar (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma ZaE (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zaj (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zav (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zao {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbJ (a : Sig) : nrm false a = a := rfl
lemma ZsF (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zaj, Bool.not_true]
lemma ZoD {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma Zit (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma Zjt (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zaj, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Zit]
lemma Zcg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma ZjI {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact Zcg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaU (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma ZoE (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zao
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaU, ha, hb, Zav, Zaj, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def ZaJ (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma Ziu (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zao <;> intro i <;>
    simp only [Zav, Zar, ZaE, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma ZqU : neg zero = one ∧ neg one = zero := by decide
private lemma Zcs {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma Zju {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := Ziu a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := Ziu b
  by_cases he : a = b
  · subst b
    left
    rcases ZZ hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Zcs ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases ZZ hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ZZ hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases Zcs hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases ZZ hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ZZ hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma Zdj (a : Sig) : nrm true a ≠ one := by
  intro h
  have := ZsF a
  rw [h, ZaE] at this
  exact Bool.noConfusion this
lemma ZgN {u w a b} (d : Bool) (ha : ZaJ u w a) (hb : ZaJ u w b) :
    ZaJ u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := Zju (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaJ
    simp only [ZbJ] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := ZoE d a b
    unfold ZaJ
    rw [eq]
    exact Zju e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨Zdj a, Zdj b⟩)
lemma ZaW {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaJ u w v := by
  refine Or.inr fun hp => ?_
  have := ZjI hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcL {u} (w : List Sig) (i : Nat) : ZaJ u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaW (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma ZqV {w a} (h : ZaJ true w a) : ZaJ true w (neg a) := by
  unfold ZaJ
  rwa [Zjt]
def ZG (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma ZqW (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZG g = false) :
    ZaJ u (w.map (nrm u)) (gv w g) ∨ (ZG g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaJ u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zao
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaU, ZaE, Bool.and_true]; simp only [ite_true, ZaU, Zar, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaW (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcL w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact ZgN d (ZcL w i) (ZcL w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaW (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, ZqU]))
    | cons i l => exact ZqV (ZcL w i)
private lemma ZoF {u target} {w : List Sig} {z : Sig} {k S c} (h : ZU u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ ZU u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := Zdi h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : ZU u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, ZU.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma ZoG (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zar _).symm
  | some a => rfl
private lemma ZsG (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, ZoG]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaE _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaU]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zar _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaU]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zaj, Zar]
    | cons a l => exact Zaj _ _
private lemma Ziv (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, ZsG i g w (hg g (List.mem_cons_self ..))]
abbrev Zr (R : Type) := R → Bool
def inv {R} (a : Zr R) : Zr R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Zr R) : Zr R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Zr R) : Zr R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Zu {R} (a : Zr R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Zr R) : Nat := by
  classical exact if Zu a then 1 else 0
noncomputable def mass {R} (xs : List (Zr R)) : Nat := (xs.map cost).sum
def Zn {R} (u : Bool) (pool : List (Zr R)) (v : Zr R) : Prop :=
  v ∈ pool ∨ Zu v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zr R)) := ∀ a ∈ xs, Zn u pool a
def ZC {R} (u : Bool) (roots : List (Zr R)) : Nat → List (Zr R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zr R)) (a b : Zr R), ZC u roots p bank ∧ Zn u bank a ∧
      Zn u bank b ∧ c = combine op a b :: bank
lemma ZC.start {R u} {roots : List (Zr R)} : ZC u roots 0 roots := rfl
lemma ZC.two {R u} {roots : List (Zr R)} {p bank a b} (op : Bool) (h : ZC u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) : ZC u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZC.ind {R u} {roots : List (Zr R)} {motive : ∀ p bank, ZC u roots p bank → Prop}
    (start : motive 0 roots ZC.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZC u roots p bank) (ha : Zn u bank a)
      (hb : Zn u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZC.two op h ha hb))
    {p bank} (h : ZC u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Zr R) : Nat → List (Zr R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Zr R) (rest : List (Zr R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : Zr R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : Zr R} {s : Nat} {xs zs : List (Zr R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
lemma Run.two {R u} {goal : Zr R} {s : Nat} {a b : Zr R} {rest : List (Zr R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
lemma Run.ind {R u} {goal : Zr R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma Zbm {R} (a : Zr R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma ZgO {R} (a : Zr R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zay {R} {a : Zr R} (h : Zu a) : Zu (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaR {R} (a : Zr R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zdq {R} (a : Zr R) : cost (inv a) = cost a := by
  have : Zu (inv a) ↔ Zu a := ⟨fun h => ZaR a ▸ Zay h, Zay⟩
  by_cases h : Zu a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Zu (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaV {R u} {bank : List (Zr R)} {a} (hu : u = true) (h : Zn u bank a) : Zn u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaR a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zay h))
  · exact Or.inl h
lemma ZhQ {R} {a b : Zr R} (op) (h : Zu a) (g : Zu b) : Zu (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma ZhR {R u} (op) {a b : Zr R} {bank}
    (h : Zu a ∨ Zu b) (ha : Zn u bank a) (hb : Zn u bank b) : Zn u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
lemma ZaF {R u} {bank v} (w : Zr R) (h : Zn u bank v) : Zn u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZjJ {R u} (roots : List (Zr R)) {p bank a b} (op) (hp : ZC u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ q next, ZC u roots q next ∧ Zn u next (combine op a b) ∧
      (∀ v, Zn u bank v → Zn u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Zu a ∨ Zu b
  · refine ⟨p, bank, hp, ZhR op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Zu a <;> by_cases cb : Zu b
    · simp only [cost, ca, cb, ZhQ op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Zu a := fun h => c (Or.inl h)
    have cb : ¬Zu b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZC.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaF _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma ZdA {R u} {bank : List (Zr R)} {d a b} (hd : allowed u d) (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zn u bank x ∧ Zn u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZZ hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaV hu hb, rfl, Zdq b⟩
  · exact ⟨false, inv a, b, rfl, ZaV hu ha, hb, Zdq a, rfl⟩
lemma Zdk {R u} (roots : List (Zr R)) {p bank a b} (d) (hd : allowed u d) (hp : ZC u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ q next, ZC u roots q next ∧ Zn u next (comb d a b) ∧
      (∀ v, Zn u bank v → Zn u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := ZdA hd ha hb
  rw [e, ← cx, ← cy]
  exact ZjJ roots op hp hx hy
lemma Zaz {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zr R} (nc : ¬Zu goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zr R)) {p bank}
    (hp : ZC u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZC u roots q next ∧ Zn u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := Zdk roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zaz hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zaz hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := ZgO a (kept kb b rest) ka
    have hlen' := ZgO b rest kb
    rw [Zbm] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbm, Zbm]
    omega
def observe (a : Sig) : Zr Row := fun r => bit r a
def table (f : Zr Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma ZaA (f : Zr Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbp (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact ZaA (observe v) ⟨j, hj⟩
lemma ZhS (f : Zr Row) : observe (table f) = f := by funext r; exact ZaA f r
lemma Zjv (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zaj _ _
lemma ZfW (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zav, comb]; split_ifs <;> rfl
lemma Zch {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaG {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaS (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaK (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
lemma ZqX {u} {T : Sig} {k S} (h : ZU u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using ZU.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := ZaG kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaG ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaS, ZaS, er]
      exact ZaK a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, Zch, Zch, ZfW] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma ZoH (f : Zr Row) : table (inv f) = neg (table f) := by
  rw [← Zbp (neg (table f)), Zjv, ZhS]
lemma Zjo (d : Bool) (f g : Zr Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zao; intro r; rw [ZaA, ZaU, ZaA, ZaA]; cases d <;> rfl
lemma Zbq {u} {bank : List (Zr Row)} {a} (h : Zn u bank a) :
    ZaJ u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaW
    cases b
    · exact Or.inl (Zao fun i => (ZaA _ i).trans (Zar i).symm)
    · exact Or.inr (Zao fun i => (ZaA _ i).trans (ZaE i).symm)
  · have := ZoH a
    refine Or.inl ?_
    rw [← Zjt, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma ZfX {u} {roots : List (Zr Row)} {p bank}
    (h : ZC u roots p bank) {T k S} (run : ZU u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZU u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZC.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zjo] at sub
    have rep := ZgN d (Zbq ha) (Zbq hb)
    obtain ⟨k', S', hk, run', sub'⟩ := ZoF (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zae (a : Sig) : Bool := !(bit 0 a)
lemma ZsH {u} {w : List Sig} (h : w.all Zae = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZoD (by have hw := List.all_eq_true.mp h a ha; simp only [Zae, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZjK {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zae T = true) (nR : roots.all Zae = true)
    (h : ZC u (roots.map observe) p bank) (hit : Zn u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZU u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbq hit
  rw [Zbp] at hm
  unfold ZaJ at hm
  rw [ZoD (by simp only [Zae, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := ZfX h (ZU.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbp, List.map_id']
  rw [e, ZsH nR] at hs
  exact hs
lemma Zbc {u T k S} (h : ZU u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZU.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zav, Zav, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Ziw {u T k S} (h : ZU u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := Zbc h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
def Zsf (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZC u (roots.map observe) p bank → Zn u bank (observe T) → L ≤ p
def Zw (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZU u T k S
def Zcv (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zdr {u roots T L} (hp : proper T) (nT : Zae T = true) (nR : roots.all Zae = true)
    (essential : ∀ a ∈ roots, Zcv T roots a)
    (noRun : Zw u T L roots.toFinset) : Zsf u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZjK hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Ziw run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma Zbd {v : Sig} (hv : proper v) : ¬Zu (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaJ false [] v := by
    apply ZaW
    cases b
    · exact Or.inl (Zao fun i => (congrFun h i).trans (Zar i).symm)
    · exact Or.inr (Zao fun i => (congrFun h i).trans (ZaE i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma ZoI (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZjL (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
lemma Zx (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
lemma ZQ (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zal (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaX (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZfY (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zao; intro r; rw [Zav, Zx, Zx, Zx]
  by_cases h0 : o = 0
  · subst h0; exact ZQ a b _
  by_cases h1 : o = 1
  · subst h1; exact Zal a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaX, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaX, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma ZqY (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
def Zah (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZY (u : Bool) (R : List Nat) (T L : Nat) : Prop := Zsf u (Zah R) (W T) L
def ZA (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zah R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev ZxW (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zae (W T) = true ∧ (Zah R).Nodup ∧ (Zah R).all Zae = true ∧
  (∀ a ∈ Zah R, Zcv (W T) (Zah R) a) ∧ proper (W T)
lemma ZbK {T R E} (h : ZA T R E = true) : ZxW T R := by
  simp only [ZA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zah R, Zcv (W T) (Zah R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [Zx, Zx]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [Zx, Zx]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (Zx 0 T).trans h0; simp only [Zae, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (Zx 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zae, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zar, Zar] at hd; exact hd rfl
      · intro hh; rw [hh, ZaE, ZaE] at hd; exact hd rfl
lemma ZxX {u T R E K} (hB : ZA T R E = true) (h : Zw u (W T) K (Zah R).toFinset) :
    ZY u R T (K + 1) := by
  have b := ZbK hB
  exact Zdr b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbu : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zak (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbn {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma ZoK {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zak ws a b d ka kb).length ≤ cap →
      Zw u T (cap - 1) (Zak ws a b d ka kb).toFinset) :
    Zw u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZU.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := Zdi tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbn (hn.erase _) b, Zbn hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaS, ZaS, er, he, her]
      exact ZaK a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaG kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zak ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaG ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zak ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZoC tail
    have len : (Zak ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Zci (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def Zm {R S : Type} (rows : S → R) (a : Zr R) : Zr S := fun r => a (rows r)
lemma ZhT {R S : Type} (rows : S → R) (k : Bool) (a : Zr R) (ws) :
    (kept k a ws).map (Zm rows) = kept k (Zm rows a) (ws.map (Zm rows)) := by cases k <;> rfl
lemma Zbr {R S : Type} (rows : S → R) (d) (a b : Zr R) :
    Zm rows (comb d a b) = comb d (Zm rows a) (Zm rows b) := by unfold comb; split_ifs <;> rfl
lemma Ziy {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zm rows goal) s (ws.map (Zm rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, ZhT, Zbr] at ih ⊢; exact Run.two op hd ka kb ih
lemma ZdC {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Zu (Zm rows goal)) {roots : List (Zr S)} {p bank L}
    (hp : ZC u roots p bank) (hs : supply u bank (ws.map (Zm rows)))
    (hl : ∀ q bs, ZC u roots q bs → Zn u bs (Zm rows goal) → L ≤ q) :
    L + mass (ws.map (Zm rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (Ziy rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZI := Nat × Nat × List Nat × Bool
def Zd (u : Bool) (R : List Nat) (T : Nat) (s : ZI) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zah R, Zn u (roots.map observe) (Zm f (observe a))) ∧
    ¬Zu (Zm f (observe (W T))) ∧
    ∀ p bank, ZC u (roots.map observe) p bank → Zn u bank (Zm f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def ZdD : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && ZdD xs
lemma ZoL {l : List Nat} (h : ZdD l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [ZdD, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbv : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbv vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma Zck (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma ZqZ (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbv vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
lemma ZbC (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (Zbv vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbv, ih _ _ hni, Zal, Zck, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma Ziz (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbv vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbv, List.getElem_cons_zero]
      rw [ZbC vs _ _ v hv_not, Zal, Zck, hw v (List.mem_cons_self ..), ZjL, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbv, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zal, Zck, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def ZiA (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  ZdD vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbv vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zl {u R T E R' E' G d L vs w flip} (_hB : ZA T R E = true) (hB' : ZA G R' E' = true)
    (hL : ZY u R' G L) (h : ZiA u R T R' G d vs w flip = true) : Zd u R T (d, L, vs, flip) := by
  have b' := ZbK hB'
  simp only [ZiA, ZoI, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := ZoL hnd
  let f : Row → Row := fun r => ⟨Zbv vs w r.val, ZqZ vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := Zx _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zah R, Zn u ((Zah R').map observe) (Zm f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zm f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, Zx, Zbu ⟨vs[j], hi6⟩ (f r), Zbu ⟨j, hj6⟩ r]
        exact Ziz vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zm f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbu ⟨i, hi6⟩ (f r)]
        exact ZbC vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zah R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zm f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact Zbd b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zm f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => Zbd b'.2.2.2.2.2 (by rw [← ZaR (observe (W G))]; exact Zay hc)
  · cases flip
    · have obs : Zm f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zm f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaV hu ha
      rw [ZaR] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def ZiB (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => ZiB u (bif Zci u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def ZiC (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zr Row := Zm f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zr Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zn u bank (RF f v)
lemma ZbD (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := Zx _ _
lemma ZfZ {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [Zx] at h; rw [ZbD, ZbD]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma Zga {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [ZbD]; exact Nat.zero_testBit _
lemma ZoM {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma ZvG {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [Zx] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [ZbD, ZbD]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma ZjN {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Zu (RF f v) := by
      rw [← ZfZ dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, Zga]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, ZoM dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma ZxY {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zn u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← ZfZ dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, Zga]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, ZoM dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, ZvG dom] at e
    have e' := ZaV hu e; rwa [ZaR] at e'
lemma ZoN {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : Zci u o = true) (hr : ZC u roots p bank) (hP : PS u f bank P)
    (ha : Zn u bank (RF f a)) (hb : Zn u bank (RF f b)) :
    ∃ next, ZC u roots (p + 1) next ∧ PS u f next P ∧ Zn u next (RF f (nb o a b)) ∧ ∀ v, Zn u bank v → Zn u next v := by
  obtain ⟨e, he, heq⟩ := ZqY u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [ZfY, heq, ZfW, Zbr]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := ZdA (d := e) he ha hb
  refine ⟨_, ZC.two op hr hx hy, fun v hv => ZaF _ (hP v hv), ?_, fun v hv => ZaF _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma Zjw {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zn u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, Zga⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma ZoO {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZC u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZC u roots (p + cs.length) next ∧ PS u f next (ZiB u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZC u roots (p + 1) next ∧ PS u f next (bif Zci u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : Zci u c.1
      · refine ⟨_, ZC.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaF _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := ZoN c.1 _ _ ho hr hP (Zjw hP c.2.1) (Zjw hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev ZP := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def Zap (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then Zap u d P vs (Nat.add acc 1)
    else if avD u d P m then Zap u d P vs acc
    else none
lemma ZbE {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zn u bank (RF f v) :=
  ZxY dom hP (by simpa only [av, avD] using h)
lemma Zbw {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), Zap u d P l acc = some s0 →
      (∀ v ∈ l, Zn u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [Zap, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold Zap at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := Zbw dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ZbE dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbw dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ZbE dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma Zjx {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbm]; exact Nat.add_le_add (ZjN dom v) ih
def ZbY (u : Bool) (_R : List Nat) (T : Nat) (c : ZP) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zr Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Zu (Zm f (observe (W T))) ∧ ZC u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZC u (roots.map observe) p bank → Zn u bank (Zm f (observe (W T))) → c.2.1 ≤ p
def ZR (u : Bool) (Z : List ZI) (c : Nat × List (Nat × Nat × Nat)) : ZP :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, ZiB u (ZiC s.1 s.2.2.1) c.2)
lemma ZB {u R T} {Z : List ZI} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zd u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZR u Z), ZbY u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (ZiC (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [ZfZ dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := ZoO q.2 (ZC.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZR, Nat.zero_add] using b1, b2, lo⟩
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev ZK := List ZP × List KwD × List (List Nat) × List Nat × List Nat
def ZK.cuts (t : ZK) : List ZP := t.1
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZX : List Sig := Zah [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZX.getD i.val zero)
lemma ZsK : List.ofFn (fun i : Fin 6 => ZX.getD i.val zero) = ZX := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZX.map (bit r) := by rw [← ZsK, List.map_ofFn]; rfl
lemma ZoV : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
lemma ZgT (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (Zx r (xN 0)).trans (Zbu 0 r)
  | ⟨1, _⟩ => exact (Zx r (xN 1)).trans (Zbu 1 r)
  | ⟨2, _⟩ => exact (Zx r (xN 2)).trans (Zbu 2 r)
  | ⟨3, _⟩ => exact (Zx r (xN 3)).trans (Zbu 3 r)
  | ⟨4, _⟩ => exact (Zx r (xN 4)).trans (Zbu 4 r)
  | ⟨5, _⟩ => exact (Zx r (xN 5)).trans (Zbu 5 r)
lemma ZoW (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (ZgT r)
  rw [he]; exact ZoV r
lemma ZiI (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [Zx]; simp only [fOf, ZoW]
lemma ZjA (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZX).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← ZoG, Ziv _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
lemma ZoX (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma ZaH (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact ZoX g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma Zbf (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, ZG g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [ZG, h, Bool.true_eq_false] at this
private lemma ZdK (gs : List Gate) (h : gs.countP ZG = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ ZG g = true ∧
      (∀ x ∈ pre, ZG x = false) ∧ (∀ x ∈ post, ZG x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : ZG g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP ZG = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : ZG x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma ZbN (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbO (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma ZdL {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma Zbs (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
def ZjS (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZD (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZD T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZD T n k (m - 1) (insert (neg a) U))
lemma ZD.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZD T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZD.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZD T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZD.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZD T n k m (insert (bin d a b) U)) :
    ZD T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZD.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZD T n k m (insert (neg a) U)) : ZD T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZD.mono {T : Sig} : ∀ {n k m S}, ZD T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZD T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZD.proper_mem {T : Sig} {n k m S} (h : ZD T n k m S) : ∀ x ∈ S, proper x := by
  refine ZD.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
  · intro _ _ hp x hx; rw [Finset.mem_singleton.mp hx]; exact hp
  · intro k m U a b d _ _ ha hb _ _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact ih x (Finset.mem_insert_of_mem hx)
  · intro k m U a _ ha _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact ih x (Finset.mem_insert_of_mem hx)
lemma ZD.size {T : Sig} {n k m S} (h : ZD T n k m S) : S.card ≤ k + 1 := by
  refine ZD.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
  · intro _ _ _; simp only [Finset.card_singleton]; omega
  · intro k m U a b d _ hk _ _ _ hf ih
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
  · intro k m U a _ _ hf ih
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    omega
lemma ZD.diff {T : Sig} {n k m S} (h : ZD T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZD.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zav, Zav, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zaj, Zaj, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zm f (observe s))
lemma ZaZ (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zm f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma ZcB (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zm f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zas (f : Row → Row) (a : Sig) :
    Zm f (observe (neg a)) = inv (Zm f (observe a)) := by
  rw [Zjv]; rfl
lemma ZD.contract {T : Sig} {n k m S} (h : ZD T n k m S) (f : Row → Row)
    (nc : ¬Zu (Zm f (observe T))) :
    ∀ {roots : List (Zr Row)} {p bank}, ZC true roots p bank →
      (∀ s ∈ S, Zn true bank (Zm f (observe s))) →
      ∃ q next, ZC true roots q next ∧ Zn true next (Zm f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZD.ind (motive := fun k _ S => ∀ {roots : List (Zr Row)} {p bank}, ZC true roots p bank →
      (∀ s ∈ S, Zn true bank (Zm f (observe s))) →
      ∃ q next, ZC true roots q next ∧ Zn true next (Zm f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := Zdk roots d (Or.inl hd) hp ha hb
    rw [← Zbr, ← ZfW] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zn true n1 (Zm f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [ZcB f hu] at le2
    have m1 := ZaZ f a (insert b U)
    have m2 := ZaZ f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zn true bank (Zm f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zas]; exact ZaV rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [ZcB f hu, Zas, Zdq] at le2
    have m1 := ZaZ f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaO (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZdM {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zao; intro r; rw [Zaj, Zx, Zx, ZaX]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma ZcO {T Tp : Nat} (h : ZaO T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaO, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZdM])
lemma ZgU {T Tp : Nat} (h : ZaO T Tp = true) (f : Row → Row) {bank : List (Zr Row)}
    (ha : Zn true bank (Zm f (observe (W T)))) : Zn true bank (Zm f (observe (W Tp))) := by
  rcases ZcO h with e | e
  · rwa [← e]
  · rw [e, Zas] at ha
    have := ZaV rfl ha; rwa [ZaR] at this
lemma Zdo {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma ZjW (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZG g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZG g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZG g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbJ a)
    have r := ZqW false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaJ represented at r; rw [ZbJ] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbJ] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [ZG] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := Zcg hp
      exact ⟨w.getD i zero, Zdo rfl pa.1, pa, rfl⟩
lemma Zrf {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZD T n (gs.countP (fun g => !ZG g)) (gs.countP ZG) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZD.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !ZG g) = gs.countP (fun g => !ZG g) + (if ZG g then 0 else 1) := by
      rw [List.countP_cons]; try (cases ZG g <;> simp)
    have c2 : (g :: gs).countP ZG = gs.countP ZG + (if ZG g then 1 else 0) := by
      rw [List.countP_cons]; try (cases ZG g <;> simp)
    rw [c1, c2]
    set z := gv w g
    by_cases hz : z ∈ S ∧ z ∉ w
    · obtain ⟨hzS, hzw⟩ := hz
      have zp := run.proper_mem z hzS
      have hU : ∀ a ∈ S.erase z, a ∈ w := by
        intro a ha
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
        exact (List.mem_append.mp (sub a hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
      have hSz : insert z (S.erase z) = S := Finset.insert_erase hzS
      rcases ZjW w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZD.two' hd pa pb hab
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact hb)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hb
          · exact hU v hv
      · rw [hg]; simp only [ite_true, Nat.add_zero]
        refine ⟨n + 1, insert a (S.erase z), ?_, ?_⟩
        · apply ZD.one' pa
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          · exact hU v hv
    · refine ⟨n, S, run.mono (by split <;> omega) (by split <;> omega), ?_⟩
      intro a ha
      rcases List.mem_append.mp (sub a ha) with h | h
      · exact h
      · have := List.mem_singleton.mp h; subst this
        by_contra hw; exact hz ⟨ha, hw⟩
lemma Zjs {T p0 p1 p2 p3 : Nat} (hnm : ZjS T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZG := by
  classical
  simp only [ZjS, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP ZG := by
    by_contra hlt2
    have hle1 : C.gates.countP ZG ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ZoV ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZG) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZG g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaH C.gates (Zbf C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbO p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZG = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZdK C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [ZG, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p0) (x p1) rfl (ZbO p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p1) (x p2) rfl (ZbO p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p2) (x p3) rfl (ZbO p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbN, ZbN]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbN, ZbN]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbs g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbs g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := ZdL l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaH post (Zbf post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbs g hgop hpre01 hv1
        have hstep01 := ZdL l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaH post (Zbf post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots

end PEqualNP.Outside.L_lib_24527.Base

namespace PEqualNP.Outside.L_lib_24527
namespace SmallFloor
open PEqualNP.Outside.L_lib_24527.Base
def ops (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]

theorem op_mem {u d} (h : allowed u d) : d ∈ ops u := by
  rcases ZZ h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | (cases u <;> decide) | decide

def bits : List Bool := [false,true]

end SmallFloor
namespace RestrictedFloor
open PEqualNP.Outside.L_lib_24527.Base

def acceptsCut (u : Bool) (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match Zap u c.1 c.2.2.2 l 0 with
  | none => false
  | some count => decide (k + c.2.2.1 < c.2.1 + count)

theorem cut_sound {u R T k l c} (hc : ZbY u R T c)
    (nd : (l.map W).Nodup) (h : acceptsCut u k l c = true) :
    Zw u (W T) k (l.map W).toFinset := by
  intro j hj run
  obtain ⟨f, roots, bank, dom, nc, reach, supplies, lower⟩ := hc
  unfold acceptsCut at h
  cases calcBound : Zap u c.1 c.2.2.2 l 0 with
  | none => rw [calcBound] at h; contradiction
  | some count =>
    rw [calcBound] at h
    simp only [decide_eq_true_eq] at h
    obtain ⟨known, eq⟩ := Zbw dom supplies l 0 count calcBound
    have supp : supply u bank (((l.map W).map observe).map (Zm f)) := by
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩ := ha
      exact known b hb
    have bound := ZdC f (ZqX run _ nd rfl) nc reach supp lower
    have listEq : (((l.map W).map observe).map (Zm f)) = l.map (RF f) := by
      simp only [List.map_map, Function.comp_def, RF]
    rw [listEq] at bound
    have massLB := Zjx dom l
    omega

theorem cut_at {u R T k c} {ws : List Sig} (hc : ZbY u R T c)
    (nd : ws.Nodup)
    (h : acceptsCut u k (ws.map BitVec.toNat) c = true) :
    Zw u (W T) k ws.toFinset := by
  have he : (ws.map BitVec.toNat).map W = ws := by
    simp [List.map_map, Function.comp_def, W, BitVec.ofNat_toNat]
  simpa only [he] using cut_sound hc (he.symm ▸ nd) h

theorem bank_valid {u R T Z} (hz : ∀ s ∈ Z, Zd u R T s)
    (i : Nat) (cs : List (Nat × Nat × Nat)) (hi : i < Z.length) :
    ZbY u R T (ZR u Z (i, cs)) := by
  apply ZB (C := [(i,cs)]) hz
  · simpa using hi
  · simp

end RestrictedFloor

namespace BranchFloor
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor
def same (s t : List Sig) : Bool :=
  s.all t.contains && t.all s.contains

theorem same_set {s t} (h : same s t = true) : s.toFinset = t.toFinset := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  ext v
  simp only [List.mem_toFinset]
  exact ⟨h.1 v, h.2 v⟩

def expand (u : Bool) (T : Sig) (k : Nat) (ws : List Sig) (accept : List Sig → Bool) : Bool :=
  !ws.contains T && decide ws.Nodup &&
      ws.all fun a => ws.all fun b => (ops u).all fun d =>
        let z := bin d a b
        a == b || ws.contains z || z == zero || z == one ||
          bits.all fun ka => bits.all fun kb =>
            let kid := Zak ws a b d ka kb
            decide (k+1 < kid.length) || accept kid

theorem expand_sound {u T k ws accept}
    (hchild : ∀ kid, accept kid = true → Zw u T k kid.toFinset)
    (h : expand u T k ws accept = true) : Zw u T (k+1) ws.toFinset := by
  simp only [expand, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, List.all_eq_true] at h
  apply ZoK h.1.2 (by simpa using h.1.1)
  intro a ha b hb d hd ka kb ab fresh properZ len
  have hh := h.2 a ha b hb d (op_mem hd)
  have hka : ka ∈ bits := by cases ka <;> decide
  have hkb : kb ∈ bits := by cases kb <;> decide
  simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
  rcases hh with ((((bad | bad) | bad) | bad) | hh)
  · exact (ab bad).elim
  · exact (fresh bad).elim
  · exact (properZ.1 bad).elim
  · exact (properZ.2 bad).elim
  · rcases hh ka hka kb hkb with len' | pass
    · omega
    · exact hchild _ pass

end BranchFloor
namespace QuickFloor
open PEqualNP.Outside.L_lib_24527.Base SmallFloor BranchFloor RestrictedFloor
def collision (t f : Nat) : List Sig → Nat → Nat
  | [], m => m
  | w :: rest, m =>
    let l := m &&& w.toNat
    let r := m ^^^ l
    let hit := if (l &&& t) != 0 && (l &&& f) != 0 then collision t f rest l else 0
    if hit != 0 then hit else
      if (r &&& t) != 0 && (r &&& f) != 0 then collision t f rest r else 0

def short (T : Nat) (s : List Sig) : Bool :=
  let m := collision T (full ^^^ T) s full
  let p : Row := ⟨((m &&& T).log2)%64, Nat.mod_lt _ (by decide)⟩
  let q : Row := ⟨((m &&& (full ^^^ T)).log2)%64, Nat.mod_lt _ (by decide)⟩
  m != 0 && bit p (W T) && !bit q (W T) && s.all (fun a => bit p a == bit q a)

theorem short_sound {T s k} (h : short T s = true) : Zw true (W T) k s.toFinset := by
  unfold short at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨_,hp⟩,hq⟩,wires⟩ := h
  intro j _ run
  obtain ⟨a, ha, ne⟩ := Zbc run (fun bad => Bool.noConfusion (hp.symm.trans (bad.trans hq)))
  exact ne (wires a (List.mem_toFinset.mp ha))

def accept (T k : Nat) (cuts : List ZP) (known : List (List Sig)) (ws : List Sig) : Bool :=
  short T ws || known.any (same ws) || (decide ws.Nodup && cuts.any (acceptsCut true k (ws.map BitVec.toNat)))

theorem sound {R T k cuts known ws}
    (hc : ∀ c ∈ cuts, ZbY true R T c) (hw : ∀ s ∈ known, Zw true (W T) k s.toFinset)
    (h : accept T k cuts known ws = true) : Zw true (W T) k ws.toFinset := by
  simp only [accept, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | ⟨s,hs,he⟩) | ⟨nd,c,hm,ha⟩
  · exact short_sound h
  · rw [same_set he]; exact hw s hs
  · exact cut_at (hc _ hm) nd ha

def rejects (T : Nat) : Nat → List Sig → Bool
  | 0,s => !s.contains (W T)
  | k+1,s => short T s || expand true (W T) k s (rejects T k)

theorem rejects_sound (T : Nat) : ∀ k s, rejects T k s = true → Zw true (W T) k s.toFinset := by
  intro k
  induction k with
  | zero =>
    intro s h j hj run
    obtain rfl : j = 0 := by omega
    have mem : W T ∈ s := List.mem_toFinset.mp (run.1.symm ▸ Finset.mem_singleton_self (W T))
    simpa [rejects, mem] using h
  | succ k ih =>
    intro s h
    rcases Bool.or_eq_true_iff.mp h with cut | checks
    · exact short_sound cut
    · exact expand_sound ih checks
theorem node {R T k cuts known ws}
    (hc : ∀ c ∈ cuts, ZbY true R T c)
    (hw : ∀ s ∈ known, Zw true (W T) k s.toFinset)
    (h : expand true (W T) k ws (accept T k cuts known) = true) :
    Zw true (W T) (k+1) ws.toFinset :=
  expand_sound (fun _ hh => sound hc hw hh) h
end QuickFloor
namespace CertificatePack
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor

abbrev Job := List Nat × List Nat × List Nat

def select {α : Type} (a : Array α) (ids : List Nat) : List α :=
  ids.filterMap fun i => a[i]?

theorem select_mem {α : Type} {a : Array α} {ids : List Nat} {x}
    (h : x ∈ select a ids) : x ∈ a := by
  obtain ⟨i, _, eq⟩ := List.mem_filterMap.mp h
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp eq
  exact Array.getElem_mem hi

def signals (a : Array Sig) (j : Job) : List Sig := select a j.1

def Sound (u : Bool) (T k : Nat) (v : List (List Sig)) :=
  ∀ s ∈ v, Zw u (W T) k s.toFinset

theorem join {u T k a b} (ha : Sound u T k a) (hb : Sound u T k b) :
    Sound u T k (a ++ b) := by
  intro x h
  exact (List.mem_append.mp h).elim (ha x) (hb x)

def valid (T k : Nat) (sig : Array Sig) (cs : Array ZP) (prev : Array (List Sig)) (j : Job) : Bool :=
  expand true (W T) k (signals sig j) (QuickFloor.accept T k (select cs j.2.1) (select prev j.2.2))

theorem block {T R k} {sig : Array Sig} {cs : Array ZP} {prev : Array (List Sig)} {rows : List Job}
    (hc : ∀ c ∈ cs, ZbY true R T c) (hp : Sound true T k prev.toList)
    (h : rows.all (valid T k sig cs prev) = true) : Sound true T (k+1) (rows.map (signals sig)) := by
  intro s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  apply expand_sound (accept := QuickFloor.accept T k (select cs j.2.1) (select prev j.2.2))
  · intro _ h
    exact QuickFloor.sound (fun c h2 => hc c (select_mem h2)) (fun w h2 => hp w (Array.mem_toList_iff.mpr (select_mem h2))) h
  · exact List.all_eq_true.mp h j hj
theorem seeds {T k} {sig : Array Sig} {rows : List Job}
    (h : rows.all (fun j => QuickFloor.rejects T k (signals sig j)) = true) :
    Sound true T k (rows.map (signals sig)) := by
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
  exact QuickFloor.rejects_sound T _ _ (List.all_eq_true.mp h j hj)

end CertificatePack
namespace TotalLower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_lib_24527.Base

theorem counts (gs : List Gate) : gs.countP ZG + gs.countP (fun g => !ZG g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases ZG g <;> simp_all <;> omega

theorem total {T Tp L p0 p1 p2 p3 : Nat} {E}
    (hr : ZaO T Tp = true) (hn : ZjS T p0 p1 p2 p3 = true)
    (he : ZA Tp [0,1,2,3,4,5] E = true) (hsigned : ZY true [0,1,2,3,4,5] Tp L)
    {t : Nat} (h : HasCircuitSize 6 (fOf T) t) : L+2 ≤ t := by
  obtain ⟨C,leg,size,eval⟩ := h
  change C.gates.length ≤ t at size
  have inv := Zjs hn C leg eval
  have cnt := counts C.gates
  have hp := (ZbK he).2.2.2.2.2
  have properT : proper (W T) := by
    rcases ZcO hr with eq | eq
    · rw [eq]; exact hp
    · rw [eq]; apply Zcg; rw [Zit]; exact hp
  have matchT : (execute C.gates ZX).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (ZjA C leg C.output r).trans ((eval (sample r)).trans (ZiI T r).symm)
  obtain ⟨w,S,run,sub⟩ := Zrf C.gates ZX leg properT (Zdo matchT properT.1)
  have nc : ¬Zu (Zm id (observe (W T))) := Zbd properT
  obtain ⟨q,bank,reach,hit,budget⟩ := run.contract id nc (ZC.start (u := true) (roots := ZX.map observe))
    (fun a ha => Or.inl (List.mem_map_of_mem (sub a ha)))
  have lower := hsigned q bank reach (ZgU hr id hit)
  omega
end TotalLower
namespace A3_58_3
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 4195730024608447034
theorem edges : ZA goal axes [(0,0,1),(1,4,6),(2,0,4)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 3 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_58_3
namespace A4_21758_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 6124425994594833662
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,0,4),(3,1,9)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_21758_4
namespace A4_61524_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 17317730714746417236
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,0,4),(3,2,10)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_61524_4
namespace A3_66_5
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 4774451407313060418
theorem edges : ZA goal axes [(0,0,1),(1,1,3),(2,1,5)] = true := by decide +kernel
def cuts : List ZI := []
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  simp [cuts]
open CertificatePack
def dictionary : Array Sig := #[W 12297829382473034410,W 14757395258967641292,W 17940362863843014904,W 8102099357864587376,W 9838263505978427528,W 17361641481138401520,W 16204198715729174752,W 1012762419733073422,W 17216961135462248174,W 2459565876494606882,W 4919131752989213764,W 17072280789786094828,W 5497853135693827148,W 11574427654092267680,W 14468034567615334600,W 3617008641903833650,W 18085043209519168250,W 723401728380766730,W 5787213827046133840,W 13889313184910721216,W 18229723555195321596,W 12587190073825341102,W 11719107999768421026,W 868082074056920076,W 13455272147882261178,W 9982943851654580874,W 3472328296227680304]
def recipes : List (Nat × List (Nat × Nat × Nat)) := []
def bankList : Array ZP := (recipes.map (ZR true cuts)).toArray
set_option maxRecDepth 40000 in
theorem banks_sound : ∀ c ∈ bankList, ZbY true axes goal c := by
  intro c hc
  apply ZB (C := recipes) cert (by decide +kernel) c
  exact List.mem_toArray.mp hc
def b2_0 : List Job := [([0,1,2],[],[]),([3,0,1],[],[]),([0,1,6],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_0 : Sound true goal 2 (b2_0.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_1 : List Job := [([7,0,1],[],[]),([9,10,5],[],[]),([0,11,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_1 : Sound true goal 2 (b2_1.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_2 : List Job := [([12,0,5],[],[]),([0,14,5],[],[]),([15,0,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_2 : Sound true goal 2 (b2_2.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_3 : List Job := [([17,18,1],[],[]),([0,19,20],[],[]),([21,1,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_3 : Sound true goal 2 (b2_3.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_4 : List Job := [([22,1,5],[],[]),([24,1,5],[],[]),([25,1,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_4 : Sound true goal 2 (b2_4.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def L2 : List (List Sig) := (b2_0.map (signals dictionary)) ++ ((b2_1.map (signals dictionary)) ++ ((b2_2.map (signals dictionary)) ++ ((b2_3.map (signals dictionary)) ++ (b2_4.map (signals dictionary)))))
theorem hL2 : Sound true goal 2 L2 := join hb2_0 (join hb2_1 (join hb2_2 (join hb2_3 (hb2_4))))
def b3_0 : List Job := [([4,0,1,5],[],[0,1]),([0,1,8,5],[],[2,3]),([9,0,1,5],[],[4])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_0 : Sound true goal 3 (b3_0.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_1 : List Job := [([10,0,1,5],[],[4]),([13,0,1,5],[],[5,6]),([0,1,5,16],[],[7,8])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_1 : Sound true goal 3 (b3_1.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_2 : List Job := [([17,0,1,5],[],[9]),([18,0,1,5],[],[9]),([0,19,1,5],[],[10])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_2 : Sound true goal 3 (b3_2.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_3 : List Job := [([0,1,5,20],[],[10]),([23,0,1,5],[],[11,12]),([26,0,1,5],[],[13,14])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_3 : Sound true goal 3 (b3_3.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def L3 : List (List Sig) := (b3_0.map (signals dictionary)) ++ ((b3_1.map (signals dictionary)) ++ ((b3_2.map (signals dictionary)) ++ (b3_3.map (signals dictionary))))
theorem hL3 : Sound true goal 3 L3 := join hb3_0 (join hb3_1 (join hb3_2 (hb3_3)))
def b4_0 : List Job := [([0,1,5],[],[0,1,2,3,4,5,6,7,8,9,10,11])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_0 : Sound true goal 4 (b4_0.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def L4 : List (List Sig) := b4_0.map (signals dictionary)
theorem hL4 : Sound true goal 4 L4 := hb4_0
theorem floor : ZY true axes goal 5 := by
  apply ZxX edges
  apply hL4
  decide +kernel
end A3_66_5
namespace A4_12460_6
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 3507231725923872940
theorem edges : ZA goal axes [(0,4,5),(1,0,2),(2,1,5),(3,2,10)] = true := by decide +kernel
def c0 : ZI := (21845,5,[1,2,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_66_5.edges A3_66_5.floor (by decide +kernel)
def cuts : List ZI := [c0]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  all_goals first | exact h0
def w0 : Sig := W 12297829382473034410
def w1 : Sig := W 14757395258967641292
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,1)])
def p2 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,2)])
def p3 : Nat × List (Nat × Nat × Nat) := (0,[(0,1,2)])
def p4 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,1)])
def p5 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,2)])
def p6 : Nat × List (Nat × Nat × Nat) := (0,[(1,1,2)])
def p7 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,1)])
def p8 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,2)])
def p9 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,2)])
def p10 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,1)])
def p11 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,2)])
def p12 : Nat × List (Nat × Nat × Nat) := (0,[(3,1,2)])
def s0 : List Sig := [w0,w1,w2,w3]
def c0r := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 5 s0.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 6 := ZxX edges p0ok
end A4_12460_6
namespace A4_172_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 48414434739880108
theorem edges : ZA goal axes [(0,4,5),(1,0,2),(2,1,5),(3,2,10)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_172_4
namespace A4_65074_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 18316982129435803186
theorem edges : ZA goal axes [(0,0,1),(1,1,3),(2,0,4),(3,2,10)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_65074_4
namespace A4_64762_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 18229160596651834618
theorem edges : ZA goal axes [(0,0,1),(1,8,10),(2,0,4),(3,1,9)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_64762_4
namespace A4_52898_6
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 14889690516687081122
theorem edges : ZA goal axes [(0,0,1),(1,1,3),(2,3,7),(3,2,10)] = true := by decide +kernel
def c0 : ZI := (43690,5,[1,2,3],true)
theorem h0 : Zd true axes goal c0 := Zl (w := 1) edges A3_66_5.edges A3_66_5.floor (by decide +kernel)
def cuts : List ZI := [c0]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  all_goals first | exact h0
def w0 : Sig := W 12297829382473034410
def w1 : Sig := W 14757395258967641292
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,1)])
def p2 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,2)])
def p3 : Nat × List (Nat × Nat × Nat) := (0,[(0,1,2)])
def p4 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,1)])
def p5 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,2)])
def p6 : Nat × List (Nat × Nat × Nat) := (0,[(1,1,2)])
def p7 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,1)])
def p8 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,2)])
def p9 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,2)])
def p10 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,1)])
def p11 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,2)])
def p12 : Nat × List (Nat × Nat × Nat) := (0,[(3,1,2)])
def s0 : List Sig := [w0,w1,w2,w3]
def c0r := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 5 s0.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 6 := ZxX edges p0ok
end A4_52898_6
namespace A4_61124_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 17205139006049021636
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,3,7),(3,1,9)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_61124_4
namespace A4_4346_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 1223308914997203194
theorem edges : ZA goal axes [(0,0,1),(1,12,14),(2,0,4),(3,1,9)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_4346_4
namespace A4_4106_6
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 1155753889778765834
theorem edges : ZA goal axes [(0,0,1),(1,12,14),(2,1,5),(3,1,9)] = true := by decide +kernel
def c0 : ZI := (13107,5,[0,2,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_66_5.edges A3_66_5.floor (by decide +kernel)
def cuts : List ZI := [c0]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  all_goals first | exact h0
def w0 : Sig := W 12297829382473034410
def w1 : Sig := W 14757395258967641292
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,1)])
def p2 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,2)])
def p3 : Nat × List (Nat × Nat × Nat) := (0,[(0,1,2)])
def p4 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,1)])
def p5 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,2)])
def p6 : Nat × List (Nat × Nat × Nat) := (0,[(1,1,2)])
def p7 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,1)])
def p8 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,2)])
def p9 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,2)])
def p10 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,1)])
def p11 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,2)])
def p12 : Nat × List (Nat × Nat × Nat) := (0,[(3,1,2)])
def s0 : List Sig := [w0,w1,w2,w3]
def c0r := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 5 s0.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 6 := ZxX edges p0ok
end A4_4106_6
namespace A3_78_3
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 5642533481369980494
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 3 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_78_3
namespace A3_172_3
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 12442509728149187756
theorem edges : ZA goal axes [(0,4,5),(1,0,2),(2,1,5)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 3 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_172_3
namespace A4_17422_5
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 4903931872315065358
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5),(3,1,9)] = true := by decide +kernel
def c0 : ZI := (3855,3,[0,1,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_78_3.edges A3_78_3.floor (by decide +kernel)
def c1 : ZI := (52428,3,[0,2,3],true)
theorem h1 : Zd true axes goal c1 := Zl (w := 2) edges A3_172_3.edges A3_172_3.floor (by decide +kernel)
def cuts : List ZI := [c0,c1]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  all_goals first | exact h0 | exact h1
def w0 : Sig := W 4919131752989213764
def w1 : Sig := W 12297829382473034410
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def w4 : Sig := W 14757395258967641292
def w5 : Sig := W 18442521884633399280
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (1,[])
def s0 : List Sig := [w0,w1,w2,w3]
def c0r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 3 s0.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s1 : List Sig := [w1,w4,w3,w5]
def c1r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p1ok : Zw true (W goal) 3 s1.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c1r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s2 : List Sig := [w1,w4,w2,w3]
def c2r := [p0,p1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p2ok : Zw true (W goal) 4 s2.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c2r.map (ZR true cuts)) (known := [s0,s1])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p0ok
    · exact p1ok
  · decide +kernel
theorem floor : ZY true axes goal 5 := ZxX edges p2ok
end A4_17422_5
namespace A5_1430523662_6
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 6144052345874681614
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,1,17)] = true := by decide +kernel
def c0 : ZI := (16711935,5,[0,1,2,4],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A4_17422_5.edges A4_17422_5.floor (by decide +kernel)
def cuts : List ZI := [c0]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  all_goals first | exact h0
def w0 : Sig := W 12297829382473034410
def w1 : Sig := W 14757395258967641292
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def w4 : Sig := W 18446462603027742720
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,1)])
def p2 : Nat × List (Nat × Nat × Nat) := (0,[(1,2,3)])
def p3 : Nat × List (Nat × Nat × Nat) := (0,[(2,2,3)])
def p4 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,1)])
def s0 : List Sig := [w0,w1,w2,w3,w4]
def c0r := [p0,p1,p2,p3,p4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 5 s0.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 6 := ZxX edges p0ok
end A5_1430523662_6
namespace A4_65038_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 18306848875653037582
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5),(3,4,12)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_65038_4
namespace A5_4294840078_5
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 18446197680854929166
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,4,20)] = true := by decide +kernel
def c0 : ZI := (16711935,4,[0,1,2,4],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A4_65038_4.edges A4_65038_4.floor (by decide +kernel)
def cuts : List ZI := [c0]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  all_goals first | exact h0
def w0 : Sig := W 12297829382473034410
def w1 : Sig := W 14757395258967641292
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def w4 : Sig := W 18446462603027742720
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,1)])
def s0 : List Sig := [w0,w1,w2,w3,w4]
def c0r := [p0,p1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 4 s0.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 5 := ZxX edges p0ok
end A5_4294840078_5
namespace A4_61508_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 17313227046398521412
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,8,12),(3,2,10)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_61508_4
namespace A4_64592_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 18181309120455441488
theorem edges : ZA goal axes [(0,4,5),(1,8,10),(2,0,4),(3,2,10)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_64592_4
namespace A4_938_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 264027556895392682
theorem edges : ZA goal axes [(0,0,1),(1,8,10),(2,8,12),(3,0,8)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_938_4
namespace A5_4293940548_6
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 18442334228922258756
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,16,20),(3,0,8),(4,2,18)] = true := by decide +kernel
def c0 : ZI := (16711935,4,[0,1,2,4],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A4_61508_4.edges A4_61508_4.floor (by decide +kernel)
def c1 : ZI := (252645135,4,[0,1,3,4],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 0) edges A4_61524_4.edges A4_61524_4.floor (by decide +kernel)
def c2 : ZI := (858993459,4,[0,2,3,4],false)
theorem h2 : Zd true axes goal c2 := Zl (w := 0) edges A4_64592_4.edges A4_64592_4.floor (by decide +kernel)
def c3 : ZI := (3435973836,4,[0,2,3,4],true)
theorem h3 : Zd true axes goal c3 := Zl (w := 2) edges A4_938_4.edges A4_938_4.floor (by decide +kernel)
def c4 : ZI := (1431655765,4,[1,2,3,4],false)
theorem h4 : Zd true axes goal c4 := Zl (w := 0) edges A4_64762_4.edges A4_64762_4.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3,c4]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
def w0 : Sig := W 14757395258967641292
def w1 : Sig := W 17361641481138401520
def w2 : Sig := W 18374966859414961920
def w3 : Sig := W 18446462603027742720
def w4 : Sig := W 18446650250148948650
def w5 : Sig := W 1085086035472220160
def w6 : Sig := W 12297829382473034410
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (1,[])
def p2 : Nat × List (Nat × Nat × Nat) := (2,[])
def p3 : Nat × List (Nat × Nat × Nat) := (3,[])
def p4 : Nat × List (Nat × Nat × Nat) := (4,[])
def s0 : List Sig := [w0,w1,w2,w3,w4]
def c0r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 4 s0.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s1 : List Sig := [w5,w6,w0,w2,w3]
def c1r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p1ok : Zw true (W goal) 4 s1.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c1r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s2 : List Sig := [w6,w0,w1,w2,w3]
def c2r := [p0,p1,p2,p3,p4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p2ok : Zw true (W goal) 5 s2.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c2r.map (ZR true cuts)) (known := [s0,s1])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p0ok
    · exact p1ok
  · decide +kernel
theorem floor : ZY true axes goal 6 := ZxX edges p2ok
end A5_4293940548_6
namespace A3_202_3
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 14612714913291487946
theorem edges : ZA goal axes [(0,0,1),(1,4,6),(2,1,5)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 3 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_202_3
namespace A4_3662_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 1030777093124656718
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5),(3,6,14)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_3662_4
namespace A5_4043195406_8
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 17365392044150637582
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,4,20)] = true := by decide +kernel
def c0 : ZI := (3855,3,[0,1,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_78_3.edges A3_78_3.floor (by decide +kernel)
def c1 : ZI := (1426085120,3,[1,2,4],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 8) edges A3_202_3.edges A3_202_3.floor (by decide +kernel)
def c2 : ZI := (65535,5,[0,1,2,3],false)
theorem h2 : Zd true axes goal c2 := Zl (w := 0) edges A4_17422_5.edges A4_17422_5.floor (by decide +kernel)
def c3 : ZI := (16711935,4,[0,1,2,4],false)
theorem h3 : Zd true axes goal c3 := Zl (w := 0) edges A4_65038_4.edges A4_65038_4.floor (by decide +kernel)
def c4 : ZI := (4278255360,4,[0,1,2,4],false)
theorem h4 : Zd true axes goal c4 := Zl (w := 8) edges A4_61508_4.edges A4_61508_4.floor (by decide +kernel)
def c5 : ZI := (252645135,4,[0,1,3,4],false)
theorem h5 : Zd true axes goal c5 := Zl (w := 0) edges A4_3662_4.edges A4_3662_4.floor (by decide +kernel)
def c6 : ZI := (3435973836,6,[0,2,3,4],true)
theorem h6 : Zd true axes goal c6 := Zl (w := 2) edges A4_12460_6.edges A4_12460_6.floor (by decide +kernel)
def c7 : ZI := (1431655765,6,[1,2,3,4],false)
theorem h7 : Zd true axes goal c7 := Zl (w := 0) edges A4_52898_6.edges A4_52898_6.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3,c4,c5,c6,c7]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
open CertificatePack
def dictionary : Array Sig := #[W 12297829382473034410,W 14757395258967641292,W 17294086455919964160,W 17361641481138401520,W 18374966859414961920,W 18446462603027742720,W 280375465148160,W 18442521884633399280,W 281406257299440,W 17361657973812822000,W 12320347724212513530,W 14703351238792891404,W 67555025218437360,W 18446479095702163200,W 1080880403494997760,W 18446742978492890880,W 18446727516610621680,W 264913582878960,W 1085102528146640640,W 17361377598347673840]
def recipes : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(5,[]),(6,[]),(6,[(0,1,2)]),(6,[(2,1,2)]),(6,[(3,1,2)]),(7,[]),(7,[(0,1,2)]),(2,[(1,2,3)]),(6,[(1,1,2),(2,4,3)]),(7,[(1,1,2),(2,4,3)]),(6,[(2,2,3),(1,4,1)]),(4,[]),(6,[(1,1,2)]),(7,[(1,1,2)]),(1,[]),(6,[(2,1,2),(1,4,0)]),(7,[(2,1,2),(3,4,0)]),(2,[(2,2,3)]),(7,[(2,1,2)]),(7,[(3,1,2)]),(6,[(1,1,3)]),(6,[(2,1,3)]),(6,[(3,1,3)]),(7,[(1,1,3)]),(6,[(0,1,3)]),(7,[(2,1,3)]),(6,[(1,2,3)]),(6,[(2,2,3)]),(6,[(3,2,3)]),(7,[(1,2,3)]),(7,[(2,2,3),(1,4,1)]),(6,[(2,2,3),(3,4,1)]),(7,[(2,2,3),(3,4,1)]),(6,[(0,2,3)]),(7,[(2,2,3)])]
def bankList : Array ZP := (recipes.map (ZR true cuts)).toArray
set_option maxRecDepth 40000 in
theorem banks_sound : ∀ c ∈ bankList, ZbY true axes goal c := by
  intro c hc
  apply ZB (C := recipes) cert (by decide +kernel) c
  exact List.mem_toArray.mp hc
def L3 : List (List Sig) := []
theorem hL3 : Sound true goal 3 L3 := by simp [Sound,L3]
def b4_0 : List Job := [([8,0,1,9,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_0 : Sound true goal 4 (b4_0.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def L4 : List (List Sig) := b4_0.map (signals dictionary)
theorem hL4 : Sound true goal 4 L4 := hb4_0
def b5_0 : List Job := [([6,0,1,3,7,5],[1,10,3],[]),([8,0,1,3,4],[10,11,12],[0]),([8,0,1,3,4,5],[10,13],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_0 : Sound true goal 5 (b5_0.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_1 : List Job := [([10,1,3,4,5],[17,14,3,18],[]),([0,11,3,4,5],[14,3,19],[]),([0,1,3,4,5,13],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_1 : Sound true goal 5 (b5_1.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_2 : List Job := [([14,0,1,3,5,15],[],[]),([17,6,0,1,3,4],[11],[]),([18,0,1,3,4,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_2 : Sound true goal 5 (b5_2.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_3 : List Job := [([0,1,9,4,5],[10,13,33],[0]),([0,1,3,9,4,5],[10,11],[]),([0,1,19,4,5],[20,3,34,35],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_3 : Sound true goal 5 (b5_3.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def L5 : List (List Sig) := (b5_0.map (signals dictionary)) ++ ((b5_1.map (signals dictionary)) ++ ((b5_2.map (signals dictionary)) ++ (b5_3.map (signals dictionary))))
theorem hL5 : Sound true goal 5 L5 := join hb5_0 (join hb5_1 (join hb5_2 (hb5_3)))
def b6_0 : List Job := [([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9],[]),([0,1,3,4,7,5],[1,10,2,14,3,4,15,6,7,8,16],[0,1,2]),([12,0,1,3,4,5],[0,1,20,2,14,3,4,5,15,6,8,21],[3,4])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_0 : Sound true goal 6 (b6_0.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_1 : List Job := [([14,0,1,3,4,5],[1,2,3,4,5,15,7,8,22],[5,6]),([0,1,3,4,5,16],[1,2,14,3,4,23,24,25,8,26],[]),([17,0,1,3,4,5],[1,2,14,3,4,27,23,24,8,28],[7])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_1 : Sound true goal 6 (b6_1.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_2 : List Job := [([0,1,3,4,5,15],[1,2,14,3,4,29,30,31,8,32],[6,8]),([6,0,1,3,4,5],[1,2,3,4,36,29,30,8,37],[0,7,9,10,11])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_2 : Sound true goal 6 (b6_2.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def L6 : List (List Sig) := (b6_0.map (signals dictionary)) ++ ((b6_1.map (signals dictionary)) ++ (b6_2.map (signals dictionary)))
theorem hL6 : Sound true goal 6 L6 := join hb6_0 (join hb6_1 (hb6_2))
def b7_0 : List Job := [([0,1,3,4,5],[1,4,8],[0,1,2,3,4,5,6,7])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_0 : Sound true goal 7 (b7_0.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def L7 : List (List Sig) := b7_0.map (signals dictionary)
theorem hL7 : Sound true goal 7 L7 := hb7_0
theorem floor : ZY true axes goal 8 := by
  apply ZxX edges
  apply hL7
  decide +kernel
end A5_4043195406_8
namespace A4_52814_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 14866046257860628046
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5),(3,7,15)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_52814_4
namespace A4_12448_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 3503853974662951072
theorem edges : ZA goal axes [(0,4,5),(1,12,14),(2,1,5),(3,4,12)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_12448_4
namespace A5_4043199742_7
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 17365410667128837374
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,10,26)] = true := by decide +kernel
def c0 : ZI := (3855,3,[0,1,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_78_3.edges A3_78_3.floor (by decide +kernel)
def c1 : ZI := (13107,3,[0,2,3],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 0) edges A3_78_3.edges A3_78_3.floor (by decide +kernel)
def c2 : ZI := (3422604288,3,[0,2,4],true)
theorem h2 : Zd true axes goal c2 := Zl (w := 10) edges A3_58_3.edges A3_58_3.floor (by decide +kernel)
def c3 : ZI := (65535,4,[0,1,2,3],false)
theorem h3 : Zd true axes goal c3 := Zl (w := 0) edges A4_21758_4.edges A4_21758_4.floor (by decide +kernel)
def c4 : ZI := (4278255360,4,[0,1,2,4],false)
theorem h4 : Zd true axes goal c4 := Zl (w := 8) edges A4_61524_4.edges A4_61524_4.floor (by decide +kernel)
def c5 : ZI := (252645135,4,[0,1,3,4],false)
theorem h5 : Zd true axes goal c5 := Zl (w := 0) edges A4_3662_4.edges A4_3662_4.floor (by decide +kernel)
def c6 : ZI := (858993459,4,[0,2,3,4],false)
theorem h6 : Zd true axes goal c6 := Zl (w := 0) edges A4_52814_4.edges A4_52814_4.floor (by decide +kernel)
def c7 : ZI := (3435973836,4,[0,2,3,4],true)
theorem h7 : Zd true axes goal c7 := Zl (w := 2) edges A4_12448_4.edges A4_12448_4.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3,c4,c5,c6,c7]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
open CertificatePack
def dictionary : Array Sig := #[W 17216961135462248174,W 17361641481138401520,W 18374873400926579200,W 18446462603027742720,W 18374966859414961920,W 18446650250148948650,W 187647121205930,W 1012762419733073422,W 12297829382473034410,W 17651002172490708212,W 280375465148160,W 4919131752989213764,W 14757395258967641292,W 18085043209519168250,W 18446473641093696010,W 723401728380766730,W 12249977906276641280,W 18374686483949813760,W 6124988953138320640,W 17361652519204354810,W 6076574518398440532,W 18229723555195321596,W 12587190073825341102,W 868082074056920076,W 1080880403494997760]
def recipes : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(6,[]),(7,[]),(1,[]),(3,[]),(4,[]),(5,[]),(0,[]),(3,[(1,1,2)])]
def bankList : Array ZP := (recipes.map (ZR true cuts)).toArray
set_option maxRecDepth 40000 in
theorem banks_sound : ∀ c ∈ bankList, ZbY true axes goal c := by
  intro c hc
  apply ZB (C := recipes) cert (by decide +kernel) c
  exact List.mem_toArray.mp hc
def L2 : List (List Sig) := []
theorem hL2 : Sound true goal 2 L2 := by simp [Sound,L2]
def b3_0 : List Job := [([0,1,2,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_0 : Sound true goal 3 (b3_0.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def L3 : List (List Sig) := b3_0.map (signals dictionary)
theorem hL3 : Sound true goal 3 L3 := hb3_0
def b4_0 : List Job := [([0,1,4,3,5],[],[0]),([6,0,1,4,3],[],[]),([7,8,1,4,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_0 : Sound true goal 4 (b4_0.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_1 : List Job := [([8,1,9,4,3],[],[]),([10,11,8,1,4],[],[]),([8,12,1,4,14],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_1 : Sound true goal 4 (b4_1.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_2 : List Job := [([16,8,12,1,17],[0],[]),([8,12,1,2,3],[],[0]),([8,12,19,4,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_2 : Sound true goal 4 (b4_2.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_3 : List Job := [([20,8,1,4,3],[],[]),([8,22,1,4,3],[],[]),([10,23,8,1,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_3 : Sound true goal 4 (b4_3.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_4 : List Job := [([10,24,8,12,1],[0],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_4 : Sound true goal 4 (b4_4.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def L4 : List (List Sig) := (b4_0.map (signals dictionary)) ++ ((b4_1.map (signals dictionary)) ++ ((b4_2.map (signals dictionary)) ++ ((b4_3.map (signals dictionary)) ++ (b4_4.map (signals dictionary)))))
theorem hL4 : Sound true goal 4 L4 := join hb4_0 (join hb4_1 (join hb4_2 (join hb4_3 (hb4_4))))
def b5_0 : List Job := [([8,0,1,4,3],[0,1,2],[0,1,2]),([11,8,1,4,3],[3,1,2],[3,4]),([8,12,1,13,4,3],[1,2],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_0 : Sound true goal 5 (b5_0.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_1 : List Job := [([15,8,12,1,4,3],[4,1,2],[5]),([16,8,12,1,4,3],[0,1,2],[6]),([18,8,12,1,4,3],[0],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_1 : Sound true goal 5 (b5_1.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_2 : List Job := [([8,12,1,4,3,5],[5],[0,7]),([6,8,12,1,4,3],[6,1,2],[1,8]),([8,1,21,4,3],[7,0,8,6,1,2],[9])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_2 : Sound true goal 5 (b5_2.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_3 : List Job := [([23,8,1,4,3],[7,6,1],[10,11]),([24,8,12,1,4,3],[0],[12]),([8,12,1,17,4],[7,3,0,4,5],[6])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_3 : Sound true goal 5 (b5_3.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_4 : List Job := [([10,8,12,1,4],[0,4,5],[4,11,12]),([10,8,12,1,4,3],[4],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_4 : Sound true goal 5 (b5_4.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def L5 : List (List Sig) := (b5_0.map (signals dictionary)) ++ ((b5_1.map (signals dictionary)) ++ ((b5_2.map (signals dictionary)) ++ ((b5_3.map (signals dictionary)) ++ (b5_4.map (signals dictionary)))))
theorem hL5 : Sound true goal 5 L5 := join hb5_0 (join hb5_1 (join hb5_2 (join hb5_3 (hb5_4))))
def b6_0 : List Job := [([8,12,1,4,3],[7,4,5,6,1,2],[0,1,2,3,4,5,6,7,8,9,10,11,12,13])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_0 : Sound true goal 6 (b6_0.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def L6 : List (List Sig) := b6_0.map (signals dictionary)
theorem hL6 : Sound true goal 6 L6 := hb6_0
theorem floor : ZY true axes goal 7 := by
  apply ZxX edges
  apply hL6
  decide +kernel
end A5_4043199742_7
namespace A3_226_3
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 16348879061405328098
theorem edges : ZA goal axes [(0,0,1),(1,1,3),(2,2,6)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 3 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_226_3
namespace A3_228_3
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 16493559407081481444
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,1,5)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 3 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_228_3
namespace A4_20530_5
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 5778769448893829170
theorem edges : ZA goal axes [(0,0,1),(1,1,3),(2,0,4),(3,1,9)] = true := by decide +kernel
def c0 : ZI := (61680,3,[0,1,3],true)
theorem h0 : Zd true axes goal c0 := Zl (w := 4) edges A3_172_3.edges A3_172_3.floor (by decide +kernel)
def c1 : ZI := (13107,3,[0,2,3],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 0) edges A3_78_3.edges A3_78_3.floor (by decide +kernel)
def cuts : List ZI := [c0,c1]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  all_goals first | exact h0 | exact h1
def w0 : Sig := W 5787213827046133840
def w1 : Sig := W 12297829382473034410
def w2 : Sig := W 14757395258967641292
def w3 : Sig := W 18374966859414961920
def w4 : Sig := W 17361641481138401520
def w5 : Sig := W 18432388630850633676
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (1,[])
def s0 : List Sig := [w0,w1,w2,w3]
def c0r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 3 s0.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s1 : List Sig := [w1,w4,w3,w5]
def c1r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p1ok : Zw true (W goal) 3 s1.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c1r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s2 : List Sig := [w1,w2,w4,w3]
def c2r := [p0,p1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p2ok : Zw true (W goal) 4 s2.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c2r.map (ZR true cuts)) (known := [s0,s1])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p0ok
    · exact p1ok
  · decide +kernel
theorem floor : ZY true axes goal 5 := ZxX edges p2ok
end A4_20530_5
namespace A4_52738_4
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 14844653833208122882
theorem edges : ZA goal axes [(0,0,1),(1,1,3),(2,1,5),(3,2,10)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_52738_4
namespace A5_4244525106_8
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 18230096521565458482
theorem edges : ZA goal axes [(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,2,18)] = true := by decide +kernel
def c0 : ZI := (61680,3,[0,1,3],true)
theorem h0 : Zd true axes goal c0 := Zl (w := 4) edges A3_172_3.edges A3_172_3.floor (by decide +kernel)
def c1 : ZI := (983055,3,[0,1,4],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 0) edges A3_226_3.edges A3_226_3.floor (by decide +kernel)
def c2 : ZI := (13107,3,[0,2,3],false)
theorem h2 : Zd true axes goal c2 := Zl (w := 0) edges A3_78_3.edges A3_78_3.floor (by decide +kernel)
def c3 : ZI := (5570645,3,[1,2,4],false)
theorem h3 : Zd true axes goal c3 := Zl (w := 0) edges A3_228_3.edges A3_228_3.floor (by decide +kernel)
def c4 : ZI := (168430090,3,[1,3,4],true)
theorem h4 : Zd true axes goal c4 := Zl (w := 1) edges A3_78_3.edges A3_78_3.floor (by decide +kernel)
def c5 : ZI := (65535,5,[0,1,2,3],false)
theorem h5 : Zd true axes goal c5 := Zl (w := 0) edges A4_20530_5.edges A4_20530_5.floor (by decide +kernel)
def c6 : ZI := (16711935,4,[0,1,2,4],false)
theorem h6 : Zd true axes goal c6 := Zl (w := 0) edges A4_65074_4.edges A4_65074_4.floor (by decide +kernel)
def c7 : ZI := (4278255360,4,[0,1,2,4],false)
theorem h7 : Zd true axes goal c7 := Zl (w := 8) edges A4_64592_4.edges A4_64592_4.floor (by decide +kernel)
def c8 : ZI := (252645135,4,[0,1,3,4],false)
theorem h8 : Zd true axes goal c8 := Zl (w := 0) edges A4_52738_4.edges A4_52738_4.floor (by decide +kernel)
def c9 : ZI := (4042322160,4,[0,1,3,4],true)
theorem h9 : Zd true axes goal c9 := Zl (w := 4) edges A4_172_4.edges A4_172_4.floor (by decide +kernel)
def c10 : ZI := (858993459,4,[0,2,3,4],false)
theorem h10 : Zd true axes goal c10 := Zl (w := 0) edges A4_52814_4.edges A4_52814_4.floor (by decide +kernel)
def c11 : ZI := (1431655765,4,[1,2,3,4],false)
theorem h11 : Zd true axes goal c11 := Zl (w := 0) edges A4_61124_4.edges A4_61124_4.floor (by decide +kernel)
def c12 : ZI := (2863311530,4,[1,2,3,4],true)
theorem h12 : Zd true axes goal c12 := Zl (w := 1) edges A4_4346_4.edges A4_4346_4.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12
open CertificatePack
def dictionary : Array Sig := #[W 12297829382473034410,W 14757395258967641292,W 17940362863843014904,W 18374966859414961920,W 18446462603027742720,W 8102099357864587376,W 17361641481138401520,W 18413248040372076424,W 8574984534393648896,W 9838263505978427528,W 12249977906276641280,W 17216961135462248174,W 187647121205930,W 66992066674950382,W 17149969068787297792,W 262705969688302,W 18446500132451983906,W 2459565876494606882,W 5787213827046133840,W 18446650250148948650,W 4919131752989213764,W 260498356497644,W 17072280789786094828,W 18446639212082995360,W 11574427654092267680,W 3617008641903833650,W 18014673391583296000,W 70369817935872250,W 18085043209519168250,W 723401728380766730,W 15914838024376868060,W 18446550907555369040,W 18229723555195321596,W 262559940800204,W 17207390840222969548,W 18446649520004508160,W 12307399677712313036,W 57421771435671756,W 18446742978492890880,W 18422818335611355050,W 14766965554206919918,W 17364456273855836410,W 17316604797659443280,W 18446463333172183210,W 47851476196393130,W 15982393049595305420,W 18446556061516125440,W 6124988953138320640,W 18432388630850633676,W 3689330050029789730,W 14757432788391882478,W 17361652519204354810,W 225176545447116,W 17361464872083148880,W 13889313184910721216,W 17294086455919964160,W 281251638476748,W 278159262022908,W 12587190073825341102,W 11719107999768421026,W 18378344610675883788,W 17510262536618963712,W 868082074056920076,W 18446515585744318512,W 3472328296227680304,W 18446727516610621680,W 14699973487531969536,W 280375465148160,W 14757451334060670924,W 12316969972951591662,W 12259548201515919906,W 17365019232399323388,W 17307597460963651632,W 18446518678120772352,W 3674993371882992384,W 18446687779573189836,W 264913582878960,W 18215934597048041472,W 18216212550151634124,W 277953103592652,W 922126094231669964,W 18446726485818470400,W 18442521884633399280,W 12320347724212513530,W 12252792698994076170,W 14770906264011328764,W 18446463633819894000,W 67555025218437360,W 12658122850304700330,W 11577242446809702570,W 14973571339666640844,W 1080880403494997760,W 3689345503322124336,W 3689348595698578176,W 14757170958595522764]
def recipes : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(2,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(11,[]),(4,[]),(12,[]),(3,[]),(1,[]),(0,[]),(8,[(2,0,2)]),(5,[(1,0,2)]),(5,[(3,0,2)]),(6,[(1,0,2)]),(5,[(1,1,3)]),(5,[(2,1,3)])]
def bankList : Array ZP := (recipes.map (ZR true cuts)).toArray
set_option maxRecDepth 40000 in
theorem banks_sound : ∀ c ∈ bankList, ZbY true axes goal c := by
  intro c hc
  apply ZB (C := recipes) cert (by decide +kernel) c
  exact List.mem_toArray.mp hc
def L3 : List (List Sig) := []
theorem hL3 : Sound true goal 3 L3 := by simp [Sound,L3]
def b4_0 : List Job := [([12,13,1,6,4],[8],[]),([21,0,1,6,3],[],[]),([33,0,1,6,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_0 : Sound true goal 4 (b4_0.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_1 : List Job := [([0,36,1,6,4],[],[]),([52,0,1,53,3],[],[]),([0,55,32,48,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_1 : Sound true goal 4 (b4_1.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_2 : List Job := [([56,0,6,32,3],[],[]),([56,62,0,6,3],[],[]),([56,0,68,6,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_2 : Sound true goal 4 (b4_2.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_3 : List Job := [([0,6,77,78,3],[],[]),([79,0,6,78,3],[],[]),([79,0,1,6,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_3 : Sound true goal 4 (b4_3.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def L4 : List (List Sig) := (b4_0.map (signals dictionary)) ++ ((b4_1.map (signals dictionary)) ++ ((b4_2.map (signals dictionary)) ++ (b4_3.map (signals dictionary))))
theorem hL4 : Sound true goal 4 L4 := join hb4_0 (join hb4_1 (join hb4_2 (hb4_3)))
def b5_0 : List Job := [([0,1,2,3,4],[],[]),([5,0,1,3,4],[0],[]),([0,1,6,7,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_0 : Sound true goal 5 (b5_0.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_1 : List Job := [([8,0,1,6,4],[0],[]),([10,1,11,6,3,4],[4],[]),([12,1,11,6,3,4],[8,2],[0])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_1 : Sound true goal 5 (b5_1.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_2 : List Job := [([0,1,14,6,4],[],[]),([13,0,1,6,4],[8,4,9],[0]),([15,0,1,6,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_2 : Sound true goal 5 (b5_2.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_3 : List Job := [([15,0,1,6,3,4],[],[]),([0,1,6,3,4,16],[],[]),([17,18,1,6,3,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_3 : Sound true goal 5 (b5_3.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_4 : List Job := [([17,1,6,3,4,19],[],[]),([0,1,22,6,3,4],[2],[1]),([0,1,6,3,4,23],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_4 : Sound true goal 5 (b5_4.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_5 : List Job := [([25,0,1,6,3,4],[],[]),([0,1,6,26,4],[11,6],[]),([27,0,1,6,4],[12,4,13,9],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_5 : Sound true goal 5 (b5_5.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_6 : List Job := [([0,1,30,6,3,4],[],[]),([0,1,6,3,4,31],[15],[]),([18,0,1,32,3,4],[15],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_6 : Sound true goal 5 (b5_6.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_7 : List Job := [([0,1,34,6,3,4],[2,3],[2]),([0,1,6,3,4,35],[],[]),([37,10,0,1,6,4],[11,9],[3])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_7 : Sound true goal 5 (b5_7.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_8 : List Job := [([10,0,1,6,4,38],[],[]),([0,1,40,6,3,4],[4],[]),([0,1,41,3,4],[12,16,4,6,7],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_8 : Sound true goal 5 (b5_8.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_9 : List Job := [([0,1,42,3,4],[],[]),([0,1,6,3,4,43],[],[]),([44,1,6,3,4,19],[12],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_9 : Sound true goal 5 (b5_9.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_10 : List Job := [([0,1,45,6,3,4],[],[]),([0,1,6,3,4,46],[],[]),([47,0,1,6,48,4],[],[3])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_10 : Sound true goal 5 (b5_10.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_11 : List Job := [([49,0,1,6,3,4],[],[]),([0,1,50,6,3,4],[9],[]),([0,1,51,3,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_11 : Sound true goal 5 (b5_11.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_12 : List Job := [([0,1,53,3,4],[11,8,15,5,7],[4]),([12,52,0,1,6,3],[9],[4]),([0,6,32,3,48,4],[17,3],[5,6])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_12 : Sound true goal 5 (b5_12.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_13 : List Job := [([37,0,6,32,3,4],[18,5],[]),([0,1,55,32,3,4],[0],[5]),([57,0,1,6,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_13 : Sound true goal 5 (b5_13.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_14 : List Job := [([58,1,6,3,4],[6,0],[]),([59,1,6,3,4],[],[]),([0,1,6,60,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_14 : Sound true goal 5 (b5_14.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_15 : List Job := [([0,1,6,61,4],[3,6,0],[]),([62,0,6,3,48,4],[3],[7]),([0,1,6,3,4,63],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_15 : Sound true goal 5 (b5_15.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_16 : List Job := [([64,0,1,3,4,65],[],[]),([0,1,55,6,48,4],[0],[5]),([67,0,1,6,48,4],[2,0],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_16 : Sound true goal 5 (b5_16.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_17 : List Job := [([56,0,1,6,3],[17],[6,7,8]),([56,0,1,6,3,4],[17],[]),([69,1,6,3,4],[4,0,9],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_17 : Sound true goal 5 (b5_17.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_18 : List Job := [([70,1,6,3,4],[],[]),([0,1,71,3,4],[],[]),([0,1,72,3,4],[11,4,5,0],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_18 : Sound true goal 5 (b5_18.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_19 : List Job := [([0,1,6,3,4,73],[],[]),([74,0,1,6,4,38],[],[]),([52,76,0,1,6,3],[12,6],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_19 : Sound true goal 5 (b5_19.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_20 : List Job := [([52,67,0,1,6,3],[4],[]),([0,6,78,3,4],[10,5],[9,10]),([0,1,6,78,3,4],[2],[11])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_20 : Sound true goal 5 (b5_20.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_21 : List Job := [([80,0,6,3,4],[10,3,5,0],[]),([0,1,6,3,4,81],[],[]),([83,1,6,3,4],[11,16,4,9],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_21 : Sound true goal 5 (b5_21.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_22 : List Job := [([84,1,6,3,4],[],[]),([0,1,85,6,3,4],[],[]),([0,1,6,3,4,86],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_22 : Sound true goal 5 (b5_22.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_23 : List Job := [([88,1,6,3,4],[11,6],[]),([89,1,6,3,4],[12,3,13,6,7],[]),([0,1,90,6,3,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_23 : Sound true goal 5 (b5_23.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_24 : List Job := [([92,0,1,6,3,4],[],[]),([93,0,1,6,3,4],[],[]),([0,68,6,3,4],[17],[8])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_24 : Sound true goal 5 (b5_24.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_25 : List Job := [([0,1,68,6,3,4],[17,4],[]),([0,94,6,3,4],[10,18,3,0],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_25 : Sound true goal 5 (b5_25.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def L5 : List (List Sig) := (b5_0.map (signals dictionary)) ++ ((b5_1.map (signals dictionary)) ++ ((b5_2.map (signals dictionary)) ++ ((b5_3.map (signals dictionary)) ++ ((b5_4.map (signals dictionary)) ++ ((b5_5.map (signals dictionary)) ++ ((b5_6.map (signals dictionary)) ++ ((b5_7.map (signals dictionary)) ++ ((b5_8.map (signals dictionary)) ++ ((b5_9.map (signals dictionary)) ++ ((b5_10.map (signals dictionary)) ++ ((b5_11.map (signals dictionary)) ++ ((b5_12.map (signals dictionary)) ++ ((b5_13.map (signals dictionary)) ++ ((b5_14.map (signals dictionary)) ++ ((b5_15.map (signals dictionary)) ++ ((b5_16.map (signals dictionary)) ++ ((b5_17.map (signals dictionary)) ++ ((b5_18.map (signals dictionary)) ++ ((b5_19.map (signals dictionary)) ++ ((b5_20.map (signals dictionary)) ++ ((b5_21.map (signals dictionary)) ++ ((b5_22.map (signals dictionary)) ++ ((b5_23.map (signals dictionary)) ++ ((b5_24.map (signals dictionary)) ++ (b5_25.map (signals dictionary))))))))))))))))))))))))))
theorem hL5 : Sound true goal 5 L5 := join hb5_0 (join hb5_1 (join hb5_2 (join hb5_3 (join hb5_4 (join hb5_5 (join hb5_6 (join hb5_7 (join hb5_8 (join hb5_9 (join hb5_10 (join hb5_11 (join hb5_12 (join hb5_13 (join hb5_14 (join hb5_15 (join hb5_16 (join hb5_17 (join hb5_18 (join hb5_19 (join hb5_20 (join hb5_21 (join hb5_22 (join hb5_23 (join hb5_24 (hb5_25)))))))))))))))))))))))))
def b6_0 : List Job := [([9,0,1,6,3,4],[1,2,3,4,5,6,0,7],[0,1,2,3]),([0,1,11,6,3,4],[8,2,3,4,5,6,0,7,9],[4,5,6,7,8,9]),([17,0,1,6,3,4],[10,2,3,4,5,6,0,7,9],[10,11,12])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_0 : Sound true goal 6 (b6_0.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_1 : List Job := [([20,0,1,6,3,4],[1,2,3,4,5,6,0,7,9],[]),([24,0,1,6,3,4],[11,8,2,3,4,5,6,0,7],[13,14]),([0,1,6,28,3,4],[12,11,10,8,2,14,3,4,5,6,0,7,9],[15,16,17])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_1 : Sound true goal 6 (b6_1.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_2 : List Job := [([29,0,1,6,3,4],[12,11,8,2,3,4,5,6,0,7],[]),([18,0,1,6,3,4],[11,2,15,3,4,5,6,0,7,9],[11,18,19,20]),([10,0,1,6,3,4],[11,2,3,4,5,6,0,7],[4,21,22,23,24])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_2 : Sound true goal 6 (b6_2.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_3 : List Job := [([0,1,6,3,39,4],[11,10,2,3,4,5,6,0,7,9],[]),([44,0,1,6,3,4],[11,10,2,3,4,5,6,0,7],[25,26,27,28,29]),([47,0,1,6,3,4],[11,10,2,3,4,5,6,0,7,9],[30,31,32])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_3 : Sound true goal 6 (b6_3.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_4 : List Job := [([0,1,6,3,4,19],[12,2,3,4,5,6,0,7,9],[12,29,33]),([12,0,1,6,3,4],[12,10,2,3,4,5,6,0,7],[5,34,35,36,37]),([0,54,1,6,3,4],[1,2,3,4,5,6,0,7,9],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_4 : Sound true goal 6 (b6_4.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_5 : List Job := [([0,1,6,32,3,4],[12,2,3,4,5,6,0,7,9],[20,38,39,40,41]),([62,0,1,6,3,4],[12,2,3,4,5,6,0,7,9],[42,43,44,45,46]),([64,0,1,6,3,4],[11,8,2,3,4,5,6,0,7,9],[47,48])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_5 : Sound true goal 6 (b6_5.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_6 : List Job := [([0,66,1,6,3,4],[1,10,2,3,4,5,6,0,7,9],[]),([0,1,6,3,48,4],[2,17,3,4,5,6,0,7,9],[32,38,46,49,50,51,52]),([37,0,1,6,3,4],[1,2,18,3,4,5,6,0,7,9],[23,39,53,54,55,56])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_6 : Sound true goal 6 (b6_6.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_7 : List Job := [([74,0,1,6,3,4],[11,10,2,3,4,5,6,0,7,9],[57,58]),([0,1,6,3,4,75],[12,2,3,4,5,6,0,7,9],[]),([52,0,1,6,3,4],[12,2,3,4,5,6,0,7,9],[37,59,60])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_7 : Sound true goal 6 (b6_7.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_8 : List Job := [([0,1,55,6,3,4],[10,2,3,4,5,0,7,9],[40,49,61,62,63,64]),([0,1,6,3,82,4],[12,11,2,3,4,5,0,7,9],[]),([87,0,1,6,3,4],[11,2,3,4,5,0,7,9],[65,66,67,68])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_8 : Sound true goal 6 (b6_8.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_9 : List Job := [([91,0,1,6,3,4],[12,11,2,3,4,5,6,0,7,9],[69,70,71]),([0,1,6,3,4,65],[2,3,4,5,6,0,7,9],[48,72]),([76,0,1,6,3,4],[12,2,3,4,5,0,7,9],[59])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_9 : Sound true goal 6 (b6_9.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_10 : List Job := [([0,1,6,3,4,38],[12,2,3,4,5,6,0,7,9],[24,58,73]),([67,0,1,6,3,4],[12,10,2,3,5,6,0,7,9],[50,60,74,75,76])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_10 : Sound true goal 6 (b6_10.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def L6 : List (List Sig) := (b6_0.map (signals dictionary)) ++ ((b6_1.map (signals dictionary)) ++ ((b6_2.map (signals dictionary)) ++ ((b6_3.map (signals dictionary)) ++ ((b6_4.map (signals dictionary)) ++ ((b6_5.map (signals dictionary)) ++ ((b6_6.map (signals dictionary)) ++ ((b6_7.map (signals dictionary)) ++ ((b6_8.map (signals dictionary)) ++ ((b6_9.map (signals dictionary)) ++ (b6_10.map (signals dictionary)))))))))))
theorem hL6 : Sound true goal 6 L6 := join hb6_0 (join hb6_1 (join hb6_2 (join hb6_3 (join hb6_4 (join hb6_5 (join hb6_6 (join hb6_7 (join hb6_8 (join hb6_9 (hb6_10))))))))))
def b7_0 : List Job := [([0,1,6,3,4],[2],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_0 : Sound true goal 7 (b7_0.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def L7 : List (List Sig) := b7_0.map (signals dictionary)
theorem hL7 : Sound true goal 7 L7 := hb7_0
theorem floor : ZY true axes goal 8 := by
  apply ZxX edges
  apply hL7
  decide +kernel
end A5_4244525106_8
namespace A5_50375372_7
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 216360575314209484
theorem edges : ZA goal axes [(0,8,9),(1,0,2),(2,24,28),(3,1,9),(4,2,18)] = true := by decide +kernel
def c0 : ZI := (252645135,6,[0,1,3,4],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A4_12460_6.edges A4_12460_6.floor (by decide +kernel)
def cuts : List ZI := [c0]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  all_goals first | exact h0
def w0 : Sig := W 12297829382473034410
def w1 : Sig := W 14757395258967641292
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def w4 : Sig := W 18446462603027742720
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,1)])
def p2 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,2)])
def p3 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,3)])
def p4 : Nat × List (Nat × Nat × Nat) := (0,[(0,1,2)])
def p5 : Nat × List (Nat × Nat × Nat) := (0,[(0,1,3)])
def p6 : Nat × List (Nat × Nat × Nat) := (0,[(0,2,3)])
def p7 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,1)])
def p8 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,2)])
def p9 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,3)])
def p10 : Nat × List (Nat × Nat × Nat) := (0,[(1,1,2)])
def p11 : Nat × List (Nat × Nat × Nat) := (0,[(1,1,3)])
def p12 : Nat × List (Nat × Nat × Nat) := (0,[(1,2,3)])
def p13 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,1)])
def p14 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,2)])
def p15 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,3)])
def p16 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,2)])
def p17 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,3)])
def p18 : Nat × List (Nat × Nat × Nat) := (0,[(2,2,3)])
def p19 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,1)])
def p20 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,2)])
def p21 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,3)])
def p22 : Nat × List (Nat × Nat × Nat) := (0,[(3,1,2)])
def p23 : Nat × List (Nat × Nat × Nat) := (0,[(3,1,3)])
def p24 : Nat × List (Nat × Nat × Nat) := (0,[(3,2,3)])
def s0 : List Sig := [w0,w1,w2,w3,w4]
def c0r := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 6 s0.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 7 := ZxX edges p0ok
end A5_50375372_7
namespace A5_4244568626_7
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 18230283438542223922
theorem edges : ZA goal axes [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,2,18)] = true := by decide +kernel
def c0 : ZI := (252645135,6,[0,1,3,4],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A4_52898_6.edges A4_52898_6.floor (by decide +kernel)
def cuts : List ZI := [c0]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  all_goals first | exact h0
def w0 : Sig := W 12297829382473034410
def w1 : Sig := W 14757395258967641292
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def w4 : Sig := W 18446462603027742720
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,1)])
def p2 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,2)])
def p3 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,3)])
def p4 : Nat × List (Nat × Nat × Nat) := (0,[(0,1,2)])
def p5 : Nat × List (Nat × Nat × Nat) := (0,[(0,1,3)])
def p6 : Nat × List (Nat × Nat × Nat) := (0,[(0,2,3)])
def p7 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,1)])
def p8 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,2)])
def p9 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,3)])
def p10 : Nat × List (Nat × Nat × Nat) := (0,[(1,1,2)])
def p11 : Nat × List (Nat × Nat × Nat) := (0,[(1,1,3)])
def p12 : Nat × List (Nat × Nat × Nat) := (0,[(1,2,3)])
def p13 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,1)])
def p14 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,2)])
def p15 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,3)])
def p16 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,2)])
def p17 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,3)])
def p18 : Nat × List (Nat × Nat × Nat) := (0,[(2,2,3)])
def p19 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,1)])
def p20 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,2)])
def p21 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,3)])
def p22 : Nat × List (Nat × Nat × Nat) := (0,[(3,1,2)])
def p23 : Nat × List (Nat × Nat × Nat) := (0,[(3,1,3)])
def p24 : Nat × List (Nat × Nat × Nat) := (0,[(3,2,3)])
def s0 : List Sig := [w0,w1,w2,w3,w4]
def c0r := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 6 s0.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 7 := ZxX edges p0ok
end A5_4244568626_7
namespace A6_18442521941899480846_10
open PEqualNP.Outside.L_lib_24527.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4,5]
def goal : Nat := 18442521941899480846
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,1,17),(5,4,36)] = true := by decide +kernel
def c0 : ZI := (868068828377776128,3,[0,3,5],true)
theorem h0 : Zd true axes goal c0 := Zl (w := 18) edges A3_58_3.edges A3_58_3.floor (by decide +kernel)
def c1 : ZI := (252645135,4,[0,1,3,4],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 0) edges A4_21758_4.edges A4_21758_4.floor (by decide +kernel)
def c2 : ZI := (1085086035472220160,4,[0,1,3,5],false)
theorem h2 : Zd true axes goal c2 := Zl (w := 16) edges A4_61524_4.edges A4_61524_4.floor (by decide +kernel)
def c3 : ZI := (57421771435671756,6,[0,2,4,5],true)
theorem h3 : Zd true axes goal c3 := Zl (w := 2) edges A4_12460_6.edges A4_12460_6.floor (by decide +kernel)
def c4 : ZI := (3674993371882992384,4,[0,2,4,5],true)
theorem h4 : Zd true axes goal c4 := Zl (w := 8) edges A4_172_4.edges A4_172_4.floor (by decide +kernel)
def c5 : ZI := (93823560602965,4,[1,2,3,5],false)
theorem h5 : Zd true axes goal c5 := Zl (w := 0) edges A4_65074_4.edges A4_65074_4.floor (by decide +kernel)
def c6 : ZI := (6148820867675914240,4,[1,2,3,5],false)
theorem h6 : Zd true axes goal c6 := Zl (w := 16) edges A4_64762_4.edges A4_64762_4.floor (by decide +kernel)
def c7 : ZI := (23925738098196565,6,[1,2,4,5],false)
theorem h7 : Zd true axes goal c7 := Zl (w := 0) edges A4_52898_6.edges A4_52898_6.floor (by decide +kernel)
def c8 : ZI := (1229782938247303441,4,[2,3,4,5],false)
theorem h8 : Zd true axes goal c8 := Zl (w := 0) edges A4_61124_4.edges A4_61124_4.floor (by decide +kernel)
def c9 : ZI := (2459565876494606882,4,[2,3,4,5],true)
theorem h9 : Zd true axes goal c9 := Zl (w := 1) edges A4_4346_4.edges A4_4346_4.floor (by decide +kernel)
def c10 : ZI := (4919131752989213764,6,[2,3,4,5],true)
theorem h10 : Zd true axes goal c10 := Zl (w := 2) edges A4_4106_6.edges A4_4106_6.floor (by decide +kernel)
def c11 : ZI := (4294967295,6,[0,1,2,3,4],false)
theorem h11 : Zd true axes goal c11 := Zl (w := 0) edges A5_1430523662_6.edges A5_1430523662_6.floor (by decide +kernel)
def c12 : ZI := (281470681808895,5,[0,1,2,3,5],false)
theorem h12 : Zd true axes goal c12 := Zl (w := 0) edges A5_4294840078_5.edges A5_4294840078_5.floor (by decide +kernel)
def c13 : ZI := (18446462603027742720,6,[0,1,2,3,5],false)
theorem h13 : Zd true axes goal c13 := Zl (w := 16) edges A5_4293940548_6.edges A5_4293940548_6.floor (by decide +kernel)
def c14 : ZI := (71777214294589695,8,[0,1,2,4,5],false)
theorem h14 : Zd true axes goal c14 := Zl (w := 0) edges A5_4043195406_8.edges A5_4043195406_8.floor (by decide +kernel)
def c15 : ZI := (1085102592571150095,7,[0,1,3,4,5],false)
theorem h15 : Zd true axes goal c15 := Zl (w := 0) edges A5_4043199742_7.edges A5_4043199742_7.floor (by decide +kernel)
def c16 : ZI := (3689348814741910323,8,[0,2,3,4,5],false)
theorem h16 : Zd true axes goal c16 := Zl (w := 0) edges A5_4244525106_8.edges A5_4244525106_8.floor (by decide +kernel)
def c17 : ZI := (14757395258967641292,7,[0,2,3,4,5],true)
theorem h17 : Zd true axes goal c17 := Zl (w := 2) edges A5_50375372_7.edges A5_50375372_7.floor (by decide +kernel)
def c18 : ZI := (6148914691236517205,7,[1,2,3,4,5],false)
theorem h18 : Zd true axes goal c18 := Zl (w := 0) edges A5_4244568626_7.edges A5_4244568626_7.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14 | exact h15 | exact h16 | exact h17 | exact h18
open CertificatePack
def dictionary : Array Sig := #[W 1085086035472220160,W 17216961135462248174,W 17361641481138401520,W 18374966859414961920,W 18446744069414584320,W 18446744070846218240,W 18446462603027742720,W 1431633920,W 18446727516610621680,W 1085102592318504960,W 6148820867675914240,W 18446744073456906480,W 4294963440,W 18446744072277895850,W 18446727515178967200,W 1085102592486935050,W 18446462601596108800,W 18446744073709486080,W 17361641481391042800,W 4294901760,W 281470681787050,W 6148909172203540560,W 12297829382473034410,W 18446727512315658240,W 1431654480,W 12659530246579202730,W 18446650248717314730,W 18374967881632776174,W 262709978263278,W 18446727516357980400,W 18446462598732840960,W 6148914691236495360,W 5787213827130347600,W 12297923206033615530,W 281470681743360,W 14757395258967641292,W 18085043209519168250,W 18446744073625272320,W 18084767257870336000,W 18374967933156786170,W 275951648832250,W 18446744069498798080,W 361695345157406720,W 18085043205308416000,W 18446462602943528960,W 18446744073625336570,W 4210752250,W 275955859520250,W 18085043209519104000,W 18085043205308480250,W 17361658038237327600,W 18084767257870400250,W 18446650250148948650,W 1085097073538173450,W 17361641481391045370,W 4294945450,W 17723336826295808240,W 4126535920,W 1085102592402718720,W 17361641481222615280,W 18446727516526407920,W 17723342345244569840,W 18085032171537428720,W 12297641736783462400,W 12297818345838735600,W 6148914689804861440,W 12297829383904668330,W 12297829383904688890,W 4919131752989213764,W 18432388630850633676,W 18442521884634382320,W 57421771435671756,W 67555025219420400,W 12659524727630441130,W 18446744069667225600,W 252641280,W 281470681807610,W 6148914691152302160,W 1085102592571146240,W 18446462602775101440,W 18446744073709547760,W 17361376567808163840,W 18446725308711104238,W 18085043209603382010,W 17361641477096141040]
def recipes : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(12,[(1,0,1)]),(14,[(0,0,3),(2,5,4),(1,0,1)]),(14,[(1,0,1),(2,0,4),(3,6,3)]),(14,[(1,0,1),(3,0,3),(1,6,4)]),(14,[(3,0,3),(2,5,4),(1,0,1)]),(16,[(0,0,4)]),(16,[(2,0,4)]),(17,[(3,0,3),(1,5,4)]),(15,[(1,0,1),(1,0,4),(0,6,3)]),(14,[(1,0,1),(1,0,4),(0,6,3)]),(16,[]),(17,[(3,0,3),(2,5,4)]),(13,[(1,0,1)]),(14,[(3,0,3),(1,0,1),(1,2,3)]),(14,[(3,2,3),(3,0,3),(1,0,1)]),(15,[(0,0,3),(1,0,1)]),(15,[(3,0,3),(1,0,1)]),(17,[(3,0,3),(1,1,3)]),(18,[(2,1,3)]),(17,[(3,1,3),(3,0,3)]),(18,[]),(14,[(0,0,3),(1,0,1)]),(14,[(3,0,3),(1,0,1)]),(16,[(3,0,3)]),(17,[(3,0,3)]),(9,[]),(11,[(1,0,1)]),(14,[(1,0,1),(0,0,3),(1,6,4)]),(15,[(1,0,1),(1,0,4)]),(16,[(0,0,3)]),(16,[(2,0,3)]),(17,[(1,0,4),(0,5,3)]),(16,[(2,0,3),(1,0,4)]),(17,[(1,0,4)]),(14,[(1,0,1),(1,0,4)]),(14,[(2,0,4),(1,0,1)]),(16,[(1,0,4)]),(14,[(1,2,3),(2,5,0),(1,0,1)]),(14,[(1,0,1),(2,3,4),(1,6,2)]),(15,[(1,0,1)]),(14,[(1,0,1),(1,2,3),(0,6,4)]),(14,[(3,0,1),(1,2,3),(0,6,4)]),(15,[(1,0,1),(0,3,4)]),(16,[(1,1,3),(0,5,4)]),(17,[(1,1,3),(0,5,4)]),(18,[(1,1,3),(0,5,4)]),(14,[(1,2,3),(2,5,4),(1,0,1)]),(14,[(1,2,3),(2,5,4),(3,0,1)]),(15,[(2,3,4),(1,0,1)]),(16,[(1,1,3),(2,5,4)]),(18,[(1,1,3),(2,5,4)]),(14,[(1,0,1)]),(14,[(1,0,1),(1,2,3)]),(14,[(2,2,3),(1,0,1)]),(14,[(3,0,1),(1,2,3)]),(14,[(3,2,3),(1,0,1)]),(16,[(1,1,3)]),(17,[]),(17,[(1,1,3)]),(18,[(1,1,3)]),(0,[]),(5,[]),(14,[(1,0,1),(0,2,3)]),(14,[(3,2,3),(3,0,1)]),(16,[(3,1,3)]),(17,[(3,1,3)]),(18,[(3,1,3)]),(14,[(1,0,1),(1,2,4)]),(14,[(2,2,4),(1,0,1)]),(14,[(3,0,1),(1,2,4)]),(14,[(3,2,4),(1,0,1)]),(16,[(1,1,4)]),(17,[(1,1,4)]),(18,[(1,1,4)]),(14,[(3,2,4),(1,5,0),(1,0,1)]),(14,[(1,0,1),(0,2,4)]),(14,[(3,2,4),(3,0,1)]),(16,[(3,1,4)]),(17,[(3,1,4)]),(18,[(3,1,4)]),(14,[(1,0,1),(0,3,4),(1,6,0)]),(16,[(0,3,4),(1,5,0)]),(4,[]),(7,[(0,2,3),(3,4,0)]),(11,[(1,0,1),(1,5,3)]),(12,[(1,0,1),(1,5,3)]),(17,[(3,2,3),(0,5,4)]),(3,[(0,2,3)]),(8,[]),(16,[(0,3,4),(3,5,0)]),(18,[(0,3,4),(3,5,0)]),(14,[(1,0,1),(0,3,4)]),(14,[(2,3,4),(1,0,1)]),(14,[(3,0,1),(0,3,4)]),(14,[(3,3,4),(1,0,1)]),(16,[(0,3,4)]),(17,[(0,3,4)]),(18,[(0,3,4)]),(14,[(1,3,4),(2,5,0),(1,0,1)]),(17,[(1,3,4),(2,5,0)]),(14,[(1,0,1),(1,3,4)]),(14,[(3,0,1),(1,3,4)]),(16,[(1,3,4)]),(17,[(1,3,4)]),(18,[(1,3,4)]),(14,[(3,0,1),(2,3,4),(1,6,2)]),(16,[(2,3,4),(1,5,1)]),(18,[(2,3,4),(1,5,1)]),(14,[(2,3,4),(3,0,1)]),(16,[(2,3,4)]),(17,[(2,3,4)]),(18,[(2,3,4)]),(14,[(3,3,4),(1,5,0),(1,0,1)]),(14,[(3,3,4),(3,0,1)]),(16,[(3,3,4)]),(17,[(3,3,4)]),(18,[(3,3,4)]),(14,[(3,0,1)]),(13,[]),(14,[(0,0,3),(1,0,2)]),(14,[(2,0,2),(3,0,3)]),(14,[(2,2,3),(1,5,0)]),(14,[(3,0,3),(1,0,2)]),(15,[]),(15,[(3,0,3)]),(16,[(3,0,3),(1,0,1)]),(13,[(1,0,4)]),(11,[]),(14,[(0,2,4),(1,5,0)]),(14,[(1,0,2),(1,0,4)]),(14,[(2,0,2),(1,0,4)]),(14,[(2,0,4),(1,0,2)]),(15,[(1,0,4)]),(16,[(1,0,1),(1,0,4)]),(15,[(1,0,4),(0,5,3)]),(12,[]),(14,[]),(14,[(0,0,3)]),(14,[(0,0,3),(1,5,2)]),(14,[(0,2,3)]),(14,[(0,2,3),(1,5,0)]),(14,[(1,0,2),(0,5,3)]),(14,[(1,0,2),(3,5,3)]),(14,[(2,0,2),(0,5,3)]),(14,[(2,0,3)]),(14,[(2,2,3)]),(14,[(3,0,2),(0,5,3)]),(15,[(0,0,3)]),(16,[(1,0,1),(0,5,3)]),(18,[(0,1,3)]),(14,[(1,0,2),(2,5,3)]),(14,[(1,0,2)]),(16,[(1,0,1)]),(17,[(1,0,1)]),(14,[(3,0,3),(1,5,2)]),(14,[(3,2,3),(1,5,0)]),(16,[(1,0,1),(3,5,3)]),(14,[(1,0,2),(2,5,4)]),(7,[(1,1,3),(0,4,2)]),(18,[(1,1,4),(0,5,3)]),(1,[]),(14,[(1,0,2),(1,5,4)]),(14,[(1,0,4),(2,5,2)]),(14,[(1,2,4),(2,5,0)]),(16,[(1,0,1),(1,5,4)]),(16,[(1,0,1),(2,5,4)]),(15,[(1,0,3),(2,5,4)]),(14,[(0,0,4)]),(14,[(0,2,4)]),(14,[(2,0,2),(2,5,4)]),(14,[(2,0,4)]),(14,[(2,0,4),(1,5,2)]),(14,[(2,2,4)]),(14,[(2,2,4),(1,5,0)]),(14,[(3,0,2),(2,5,4)]),(15,[(2,0,4)]),(18,[(2,1,4)]),(14,[(1,0,2),(0,5,4)]),(14,[(0,3,4),(3,5,0)]),(11,[(1,2,4)]),(14,[(2,3,4),(3,5,2)]),(14,[(2,0,2)]),(14,[(3,0,2)]),(14,[(0,3,4),(1,5,0)]),(14,[(1,0,3),(1,0,4)]),(14,[(2,0,3),(1,0,4)]),(14,[(2,0,4),(1,0,3)]),(16,[(1,0,3),(1,0,4)]),(14,[(1,0,3),(1,2,3)]),(14,[(3,2,3),(1,0,3)]),(14,[(3,2,3),(3,0,3)]),(15,[(2,0,3)]),(16,[(3,1,3),(1,0,3)]),(2,[]),(14,[(0,0,2)]),(14,[(1,0,2),(1,5,3)]),(14,[(1,0,3),(2,5,2)]),(14,[(2,0,2),(1,5,3)]),(14,[(2,0,2),(2,5,3)]),(14,[(3,2,3)]),(15,[(1,0,3)]),(16,[(1,0,3),(2,5,1)]),(13,[(3,2,4)]),(14,[(0,3,4)]),(14,[(1,0,3),(1,5,4)]),(14,[(1,0,3),(2,5,4)]),(14,[(2,0,3),(2,5,4)]),(14,[(2,0,4),(1,5,3)]),(14,[(2,3,4)]),(14,[(2,3,4),(1,5,0)]),(14,[(3,0,3),(2,5,4)]),(16,[(1,0,3),(2,5,4)]),(14,[(1,0,3)]),(14,[(3,0,3)]),(16,[(1,0,3)]),(14,[(1,2,3)]),(14,[(1,2,3),(2,5,0)]),(14,[(2,0,2),(3,5,3)]),(16,[(3,0,3),(1,5,1)]),(13,[(2,0,4)]),(14,[(0,0,3),(2,5,4)]),(14,[(1,3,4)]),(14,[(1,3,4),(2,5,0)]),(14,[(2,0,4),(3,5,3)]),(14,[(3,0,3),(1,5,4)]),(14,[(3,3,4)]),(16,[(3,0,3),(1,5,4)]),(7,[(2,2,3),(1,4,1)]),(14,[(1,0,4),(0,5,3)]),(16,[(3,0,3),(2,5,4)]),(14,[(3,0,3),(1,2,3)]),(16,[(3,0,3),(1,1,3)]),(14,[(0,0,2),(3,5,3)]),(16,[(3,1,3),(3,0,3)]),(15,[(2,0,3),(1,5,4)]),(15,[(2,3,4)]),(14,[(1,2,3),(0,5,4)]),(15,[(0,3,4),(1,5,0)]),(14,[(0,0,2),(1,5,4)]),(14,[(1,0,2),(3,5,4)]),(14,[(2,0,2),(1,5,4)]),(14,[(3,2,4)]),(14,[(3,2,4),(1,5,0)]),(16,[(1,0,4),(2,5,1)]),(14,[(1,0,4),(0,5,2)]),(14,[(0,0,3),(1,5,4)]),(14,[(2,0,3),(1,5,4)]),(10,[(0,2,3)]),(14,[(3,0,3),(0,5,4)]),(16,[(1,0,4),(0,5,3)]),(14,[(1,0,4),(2,5,3)]),(14,[(1,0,4)]),(14,[(3,0,4)]),(14,[(1,2,4)]),(14,[(2,0,2),(0,5,4)]),(14,[(2,0,2),(3,5,4)]),(14,[(3,0,4),(1,5,2)]),(15,[(3,0,4)]),(16,[(3,0,4),(1,5,1)]),(14,[(1,2,3),(2,5,4)]),(14,[(0,0,3),(0,5,4)]),(14,[(0,0,3),(3,5,4)]),(14,[(3,0,4),(3,5,3)]),(16,[(3,0,4),(3,5,3)]),(16,[(3,0,4)]),(14,[(3,0,2),(1,5,3)]),(14,[(3,0,2),(2,5,3)]),(16,[(1,1,3),(2,5,0)]),(14,[(0,2,4),(1,2,3)]),(14,[(2,2,3),(3,2,4)]),(14,[(2,3,4),(1,5,2)]),(14,[(3,2,4),(1,2,3)]),(16,[(3,1,4),(1,1,3)]),(14,[(2,3,4),(3,5,2),(1,2,3)]),(14,[(1,2,3),(1,3,4)]),(14,[(2,3,4),(1,2,3)]),(14,[(2,3,4),(3,2,3)]),(15,[(0,3,4)]),(16,[(2,3,4),(1,1,3)]),(14,[(0,2,4),(2,3,4),(1,6,2)]),(14,[(1,2,3),(2,5,4),(0,2,4)]),(14,[(1,2,3),(1,5,4)]),(14,[(2,2,3),(2,5,4)]),(14,[(2,2,4),(1,5,3)]),(14,[(3,2,3),(2,5,4)]),(14,[(3,0,2),(3,5,3)]),(16,[(3,1,3),(1,5,0)]),(14,[(0,2,3),(2,5,4)]),(14,[(1,3,4),(2,5,2)]),(14,[(2,2,4),(3,5,3)]),(14,[(3,2,3),(1,5,4)]),(15,[(1,3,4)]),(16,[(3,1,3),(1,5,4)]),(14,[(1,2,4),(0,5,3)]),(16,[(3,1,3),(2,5,4)]),(14,[(3,2,3),(1,3,4)]),(15,[(3,3,4)]),(16,[(3,1,3),(1,3,4)]),(14,[(0,2,4),(3,5,3)]),(16,[(2,3,4),(3,1,3)]),(14,[(3,0,2),(1,5,4)]),(16,[(1,1,4),(2,5,0)]),(14,[(0,2,3),(1,5,4)]),(14,[(2,2,3),(1,5,4)]),(14,[(2,2,4),(2,3,4)]),(14,[(0,3,4),(1,5,2)]),(14,[(3,2,3),(0,5,4)]),(16,[(1,1,4),(0,5,3)]),(14,[(3,0,2),(0,5,4)]),(14,[(3,0,2),(3,5,4)]),(16,[(3,1,4),(1,5,0)]),(14,[(0,2,3),(0,5,4)]),(14,[(0,2,3),(3,5,4)]),(14,[(3,2,4),(3,5,3)]),(16,[(3,1,4),(3,5,3)]),(3,[(0,2,3),(1,4,0)]),(17,[(0,3,4),(1,5,0)]),(17,[(2,0,4)]),(14,[(1,0,3),(0,5,4)]),(14,[(1,0,3),(3,5,4)]),(14,[(1,2,3),(3,5,4)]),(16,[(0,3,4),(1,5,1)]),(14,[(3,0,4),(1,5,3)]),(16,[(1,3,4),(2,5,0)]),(14,[(3,2,4),(1,5,3)]),(16,[(1,3,4),(2,5,1)]),(16,[(2,3,4),(1,5,0)]),(14,[(2,3,4),(0,2,4)]),(11,[(2,2,4)]),(13,[(0,2,4)]),(16,[(2,3,4),(3,5,1)]),(18,[(2,3,4),(3,5,1)]),(14,[(3,0,3),(3,5,4)]),(14,[(3,3,4),(1,5,0)]),(16,[(3,3,4),(1,5,0)]),(14,[(1,2,4),(2,5,3)]),(14,[(3,2,3),(3,5,4)]),(14,[(3,3,4),(1,5,2)]),(16,[(3,3,4),(1,5,1)])]
def bankList : Array ZP := (recipes.map (ZR true cuts)).toArray
set_option maxRecDepth 40000 in
theorem banks_sound : ∀ c ∈ bankList, ZbY true axes goal c := by
  intro c hc
  apply ZB (C := recipes) cert (by decide +kernel) c
  exact List.mem_toArray.mp hc
def L3 : List (List Sig) := []
theorem hL3 : Sound true goal 3 L3 := by simp [Sound,L3]
def b4_0 : List Job := [([12,22,69,70,6],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_0 : Sound true goal 4 (b4_0.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def L4 : List (List Sig) := b4_0.map (signals dictionary)
theorem hL4 : Sound true goal 4 L4 := hb4_0
def b5_0 : List Job := [([0,1,2,3,4,5],[],[]),([7,1,2,3,8,4],[9],[]),([9,10,1,3,8,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_0 : Sound true goal 5 (b5_0.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_1 : List Job := [([12,1,2,3,6,13],[],[]),([1,2,3,6,14,4],[],[]),([1,2,3,16,4,17],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_1 : Sound true goal 5 (b5_1.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_2 : List Job := [([1,18,3,6,4,13],[],[]),([24,12,1,2,3,6],[],[]),([12,22,1,18,3,6],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_2 : Sound true goal 5 (b5_2.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_3 : List Job := [([22,2,27,6,4],[83,84,85,86,87],[]),([32,1,18,3,6,4],[],[]),([12,22,35,59,3,6],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_3 : Sound true goal 5 (b5_3.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_4 : List Job := [([12,68,22,18,3,6],[],[]),([12,22,18,3,69,6],[],[0]),([12,71,22,18,3,6],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_4 : Sound true goal 5 (b5_4.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_5 : List Job := [([12,22,35,3,70,6],[],[0]),([12,72,22,35,3,6],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_5 : Sound true goal 5 (b5_5.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def L5 : List (List Sig) := (b5_0.map (signals dictionary)) ++ ((b5_1.map (signals dictionary)) ++ ((b5_2.map (signals dictionary)) ++ ((b5_3.map (signals dictionary)) ++ ((b5_4.map (signals dictionary)) ++ (b5_5.map (signals dictionary))))))
theorem hL5 : Sound true goal 5 L5 := join hb5_0 (join hb5_1 (join hb5_2 (join hb5_3 (join hb5_4 (hb5_5)))))
def b6_0 : List Job := [([1,2,3,6,4,5],[0,1,2,3,4,5,6,7,8],[0]),([7,1,2,3,6,4],[1,10,4,5,11,12],[1]),([10,1,2,3,8,4],[0,13,14,15,16,17,18,19],[1,2])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_0 : Sound true goal 6 (b6_0.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_1 : List Job := [([0,10,1,2,3,4],[1,13,14,15,17,20,21],[0]),([10,1,2,3,6,4,11],[],[]),([9,10,1,2,3,6,4],[0,1],[2])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_1 : Sound true goal 6 (b6_1.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_2 : List Job := [([1,2,3,6,8,4,13],[26,27],[1,3,4]),([0,1,2,3,6,4,13],[1],[]),([1,2,3,6,4,13,11],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_2 : Sound true goal 6 (b6_2.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_3 : List Job := [([15,1,2,3,6,4,13],[],[]),([1,2,3,6,4,13,17],[28,5],[5]),([19,1,2,3,6,4,13],[1,2,5,29],[6])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_3 : Sound true goal 6 (b6_3.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_4 : List Job := [([1,2,3,16,6,4],[1,2,28,10,5,9,30,31,32],[5]),([1,2,3,16,6,4,13],[1,33,34],[]),([20,1,2,3,6,4,13],[10],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_4 : Sound true goal 6 (b6_4.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_5 : List Job := [([21,1,2,3,6,4],[0,26,22,38,23,11],[]),([9,22,1,3,6,8,4],[39],[2]),([19,22,1,2,3,8,4],[27,40],[1])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_5 : Sound true goal 6 (b6_5.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_6 : List Job := [([22,1,2,3,6,23],[27,13,41,42,43,44,45,46],[]),([12,22,1,2,3,6],[13,47,48,49,50,51],[7,8]),([12,22,1,2,3,6,4],[26,39,49,21,51],[3])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_6 : Sound true goal 6 (b6_6.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_7 : List Job := [([25,1,2,3,6,4],[1,35,36,75,11],[]),([1,2,3,6,26,4],[81,35,10,36,5,11,82],[]),([28,22,2,3,6,4],[61,88,89,27,1,11,90,91],[9])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_7 : Sound true goal 6 (b6_7.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_8 : List Job := [([22,1,2,3,6,29,4],[41],[]),([31,1,2,3,6,4],[61,13,22,4,99,23,5,11,100],[]),([22,1,18,3,6,4],[1,39,106,49,107,108],[6,8,10])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_8 : Sound true goal 6 (b6_8.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_9 : List Job := [([22,1,2,18,3,6,4],[26,47,49,21],[]),([33,1,2,3,6,4],[22,35,36,23,113,11],[]),([35,2,36,3,6,4,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_9 : Sound true goal 6 (b6_9.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_10 : List Job := [([35,2,36,3,16,6,4],[127],[]),([22,35,2,3,6,4,37],[135],[]),([34,22,35,2,38,3,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_10 : Sound true goal 6 (b6_10.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_11 : List Job := [([22,35,2,36,39,6,4],[],[]),([22,35,2,3,6,4,41],[],[]),([22,35,2,3,44,4],[159,160],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_11 : Sound true goal 6 (b6_11.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_12 : List Job := [([46,22,35,2,3,30,6],[26,166],[]),([46,19,22,35,2,3,6],[167],[]),([47,22,35,2,3,6,4],[179],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_12 : Sound true goal 6 (b6_12.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_13 : List Job := [([22,35,2,48,3,6,4],[],[]),([22,35,18,36,3,6,4],[180,21],[]),([22,35,2,49,3,6,4],[181,124,11,58],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_13 : Sound true goal 6 (b6_13.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_14 : List Job := [([22,35,50,36,3,6,4],[21],[]),([22,35,2,51,3,6,4],[],[]),([0,35,2,3,52,4,13],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_14 : Sound true goal 6 (b6_14.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_15 : List Job := [([53,35,2,3,6,4,13],[],[]),([22,35,2,54,3,6,4],[167],[]),([9,22,35,56,3,6,4],[108],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_15 : Sound true goal 6 (b6_15.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_16 : List Job := [([57,22,35,2,3,6,4],[108],[]),([0,22,35,2,3,4,5],[],[0]),([58,22,35,2,3,6,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_16 : Sound true goal 6 (b6_16.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_17 : List Job := [([22,35,59,3,6,4],[228,108],[]),([22,35,2,59,3,6,4],[],[]),([7,22,35,2,3,8,4],[124,135],[1])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_17 : Sound true goal 6 (b6_17.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_18 : List Job := [([9,10,22,35,3,8,4],[],[2]),([15,22,35,3,6,8,4],[108],[]),([12,22,35,2,3,6,13],[235,236],[3])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_18 : Sound true goal 6 (b6_18.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_19 : List Job := [([22,35,2,3,6,14,4],[237,124,238,11,58],[4]),([15,22,35,3,6,4,11],[137],[]),([22,35,2,3,16,4,17],[],[5])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_19 : Sound true goal 6 (b6_19.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_20 : List Job := [([22,35,18,3,6,4,13],[],[6]),([22,35,2,3,6,60,4],[237,135],[]),([22,35,2,62,3,6,4],[260],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_20 : Sound true goal 6 (b6_20.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_21 : List Job := [([63,22,35,2,3,8,4],[128],[]),([64,22,35,2,3,6,4],[260],[]),([12,65,22,35,2,3,6],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_21 : Sound true goal 6 (b6_21.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_22 : List Job := [([22,66,35,2,3,8,4],[],[]),([19,22,35,18,3,8,4],[161,180,274],[]),([12,22,67,35,2,3,6],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_22 : Sound true goal 6 (b6_22.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_23 : List Job := [([24,12,22,35,2,3,6],[236],[7,11]),([12,22,35,18,3,6],[280,281],[8,12,13,14,15,16]),([12,22,35,18,3,6,4],[281],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_23 : Sound true goal 6 (b6_23.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_24 : List Job := [([0,31,22,35,2,3,4],[61],[]),([22,35,2,3,44,4,11],[],[]),([76,22,35,2,3,4,11],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_24 : Sound true goal 6 (b6_24.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_25 : List Job := [([78,22,35,3,6,4,11],[137],[]),([22,35,18,3,6,4,11],[203,137],[]),([2,3,6,26,82,4],[316,82,317,34,32,318,12],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_25 : Sound true goal 6 (b6_25.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_26 : List Job := [([22,35,18,83,3,6,4],[180,203],[]),([32,22,35,18,3,6,4],[],[10]),([19,12,22,35,18,3,6],[236],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_26 : Sound true goal 6 (b6_26.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def L6 : List (List Sig) := (b6_0.map (signals dictionary)) ++ ((b6_1.map (signals dictionary)) ++ ((b6_2.map (signals dictionary)) ++ ((b6_3.map (signals dictionary)) ++ ((b6_4.map (signals dictionary)) ++ ((b6_5.map (signals dictionary)) ++ ((b6_6.map (signals dictionary)) ++ ((b6_7.map (signals dictionary)) ++ ((b6_8.map (signals dictionary)) ++ ((b6_9.map (signals dictionary)) ++ ((b6_10.map (signals dictionary)) ++ ((b6_11.map (signals dictionary)) ++ ((b6_12.map (signals dictionary)) ++ ((b6_13.map (signals dictionary)) ++ ((b6_14.map (signals dictionary)) ++ ((b6_15.map (signals dictionary)) ++ ((b6_16.map (signals dictionary)) ++ ((b6_17.map (signals dictionary)) ++ ((b6_18.map (signals dictionary)) ++ ((b6_19.map (signals dictionary)) ++ ((b6_20.map (signals dictionary)) ++ ((b6_21.map (signals dictionary)) ++ ((b6_22.map (signals dictionary)) ++ ((b6_23.map (signals dictionary)) ++ ((b6_24.map (signals dictionary)) ++ ((b6_25.map (signals dictionary)) ++ (b6_26.map (signals dictionary)))))))))))))))))))))))))))
theorem hL6 : Sound true goal 6 L6 := join hb6_0 (join hb6_1 (join hb6_2 (join hb6_3 (join hb6_4 (join hb6_5 (join hb6_6 (join hb6_7 (join hb6_8 (join hb6_9 (join hb6_10 (join hb6_11 (join hb6_12 (join hb6_13 (join hb6_14 (join hb6_15 (join hb6_16 (join hb6_17 (join hb6_18 (join hb6_19 (join hb6_20 (join hb6_21 (join hb6_22 (join hb6_23 (join hb6_24 (join hb6_25 (hb6_26))))))))))))))))))))))))))
def b7_0 : List Job := [([10,1,2,3,6,4],[0,1,13,22,23,17,11,24,25,21],[0,1,2,3,4,5]),([1,2,3,6,4,13],[26,27,35,36,29,11,37,34,21],[1,6,7,8,9,10,11,12,13,14]),([22,1,2,3,6,8,4],[27,13,52,53,54,55,56,40,57,58,59,21,60],[2,6,15,16,17,18,19,20])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_0 : Sound true goal 7 (b7_0.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_1 : List Job := [([0,22,1,2,3,6,4],[61,62,27,1,13,52,63,53,56,64,40,65,58,66,21,67],[3,7]),([22,1,2,3,6,4,11],[62,27,13,52,68,69,70,71,40,72,58,73,21,74],[4,8]),([9,22,1,2,3,6,4],[62,27,13,52,76,68,71,77,40,78,58,79,21,80],[5,16,21])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_1 : Sound true goal 7 (b7_1.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_2 : List Job := [([22,1,2,3,30,6,4],[27,1,13,52,92,93,94,95,40,43,96,58,97,21,98],[22,23,24]),([22,1,2,3,6,4,17],[61,27,13,52,101,93,102,95,40,103,58,104,21,105],[10,25]),([19,22,1,2,3,6,4],[62,27,1,13,52,92,101,93,109,40,49,110,58,111,21,112],[1,11,17,26,27])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_2 : Sound true goal 7 (b7_2.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_3 : List Job := [([34,22,1,2,3,6,4],[61,27,13,52,92,101,95,114,40,115,58,116,21,117],[28]),([10,35,2,36,3,6,4],[0,26,119,120,121,122,123,124,125,126,21],[29]),([35,2,36,3,6,4,13],[26,128,127,129,130,131,132,124,133,134,21],[30])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_3 : Sound true goal 7 (b7_3.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_4 : List Job := [([22,35,2,38,3,6,4],[128,136,137,138,139,140,141,142,143,144,145,146,147,148,11,149,150],[31,32]),([22,35,2,38,36,3,6,4],[26,136,120,151,124],[]),([40,22,35,2,36,3,6,4],[26,119,120,152,142,124,153,154],[33])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_4 : Sound true goal 7 (b7_4.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_5 : List Job := [([42,22,35,2,3,6,4],[128,136,137,142,143,155,156,11,157,67],[34]),([22,35,2,43,36,3,6,4],[26,128,158,132,124,153,154],[]),([22,35,2,3,6,4,45],[161,26,136,119,137,162,158,163,164,11,165,74],[35])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_5 : Sound true goal 7 (b7_5.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_6 : List Job := [([46,22,35,2,3,6,4],[26,136,119,137,168,169,162,158,170,171,172,173,174,175,176,11,166,177],[36,37]),([46,22,35,2,36,3,6,4],[26,178,132,124],[]),([22,35,2,36,3,30,6,4],[26,128,136,119,153,154,21],[36,38])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_6 : Sound true goal 7 (b7_6.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_7 : List Job := [([22,35,2,36,3,6,4,17],[26,119,21],[39]),([19,22,35,2,36,3,6,4],[26,128,136,124,21],[37,40,41]),([34,22,35,2,36,3,6,4],[26,128,119,124,21],[32,42,43])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_7 : Sound true goal 7 (b7_7.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_8 : List Job := [([35,2,3,6,52,4,13],[26,128,127,184,185,186,187,188,21],[44,45]),([0,22,35,2,3,52,4],[62,119,189,190,191,124,192,193,21,150,67],[44]),([53,22,35,2,3,6,4],[194,62,128,119,137,195,140,196,143,197,182,198,199,200,156,201,11,202,67],[45])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_8 : Sound true goal 7 (b7_8.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_9 : List Job := [([22,35,2,3,6,52,4,11],[161,62,119],[]),([9,22,35,2,3,6,52,4],[62,26,128,119,203,21],[]),([55,22,35,2,3,6,4],[62,119,137,168,204,205,206,207,171,208,209,210,211,124,167,11,212,112],[46])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_9 : Sound true goal 7 (b7_9.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_10 : List Job := [([22,35,2,56,3,6,4],[0,128,136,137,195,196,143,216,217,182,144,218,146,155,125,11,219,60],[47,48]),([22,35,2,3,6,4,5],[0,136,220,137,221,168,205,222,223,171,224,225,211,226,124,11,227,105],[0,29,49,50]),([7,22,35,2,3,6,4],[26,136,127,137,229,210,225,211,124,11,230,112],[1,51,52,53])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_10 : Sound true goal 7 (b7_10.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_11 : List Job := [([10,22,35,2,3,8,4],[0,119,189,231,191,124,148,125,232,21,60,19],[2,53,54]),([0,10,22,35,2,3,4],[136,119,233,231,190,191,124,125,234,21,67],[3,49]),([10,22,35,2,3,6,4,11],[161,0,136],[4])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_11 : Sound true goal 7 (b7_11.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_12 : List Job := [([9,10,22,35,2,3,6,4],[0,128,136,124],[5,47,54]),([22,35,2,3,6,8,4,13],[26,128,119,127,124,21],[6,53,55,56,57]),([0,22,35,2,3,6,4,13],[194,26,136,119,21],[7,44])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_12 : Sound true goal 7 (b7_12.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_13 : List Job := [([22,35,2,3,6,4,13,11],[161,239,162,170,175,124,21],[8,58]),([15,22,35,2,3,6,4],[26,136,119,137,195,169,162,240,163,182,241,170,242,243,133,11,244,80],[55,58]),([15,22,35,2,3,6,4,13],[26,128,245,131,133],[9])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_13 : Sound true goal 7 (b7_13.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_14 : List Job := [([22,35,2,3,6,4,13,17],[26,119,246,205,207,211,21],[10,59]),([19,22,35,2,3,6,4,13],[26,136,119,221,205,247,211,133,21],[11,60]),([22,35,2,3,16,6,4],[248,136,127,137,138,246,221,204,184,229,145,249,211,226,124,135,11,250,58,98],[12,30,59,61])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_14 : Sound true goal 7 (b7_14.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_15 : List Job := [([22,35,2,3,16,6,4,13],[26,128,136,251,186,37,34],[13]),([20,22,35,2,3,6,4,13],[26,128,119,127,229,186],[14]),([22,35,2,61,3,6,4],[128,136,119,137,195,162,240,254,164,182,255,256,173,257,258,11,259,74],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_15 : Sound true goal 7 (b7_15.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_16 : List Job := [([63,22,35,2,3,6,4],[128,136,137,138,261,262,222,145,209,210,249,211,263,124,11,264,112],[62,63]),([65,22,35,2,3,6,8,4],[128,119],[63,64,65]),([0,65,22,35,2,3,6,4],[194,128,136,119],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_16 : Sound true goal 7 (b7_16.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_17 : List Job := [([21,22,35,2,3,6,4],[0,26,128,119,137,195,138,196,143,217,183,266,267,214,155,125,11,268,60],[15]),([9,22,35,3,6,8,4],[180,203,269,270,271,272,124,273],[16,54]),([19,22,35,2,3,8,4],[161,128,180,119,275,276,277,124,278,236,279],[17,53,66,67])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_17 : Sound true goal 7 (b7_17.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_18 : List Job := [([22,35,2,3,6,23],[128,119,237,278,44,46],[18]),([12,22,35,2,3,6],[119,260,236,50,51],[19,68,69,70]),([12,22,35,2,3,6,4],[26,180,119,137,169,204,282,260,283,173,284,209,271,285,236,11,50,21,51],[20,56,65,71])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_18 : Sound true goal 7 (b7_18.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_19 : List Job := [([22,73,35,2,3,6,4],[194,62,26,128,136,137,195,196,143,213,197,145,183,147,286,156,201,11,287,67],[]),([22,35,2,3,6,4,74],[61,194,26,136,137,288,169,282,222,289,173,290,291,285,226,292,11,293,21],[]),([75,22,35,2,3,6,4],[62,136,137,294,271,291,285,236,11,295,21],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_19 : Sound true goal 7 (b7_19.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_20 : List Job := [([0,22,35,2,3,4,17],[61,128,119,275,277,296,124,297,298],[72]),([19,0,22,35,2,3,4],[62,128,136,119,299,276,277,296,124,236,300],[]),([22,35,2,3,6,4,11,45],[161,170,176,74],[58,73,74])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_20 : Sound true goal 7 (b7_20.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_21 : List Job := [([77,22,35,2,3,6,4],[161,136,119,137,195,168,162,240,164,183,301,175,253,257,258,11,302,74],[]),([22,35,2,3,6,4,11,17],[161,119,303,282,283,285,124],[75]),([19,22,35,2,3,6,4,11],[136,119,288,282,304,305,285,124],[76])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_21 : Sound true goal 7 (b7_21.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_22 : List Job := [([22,35,2,3,79,6,4],[161,62,136,137,140,303,288,204,306,294,146,307,285,226,278,11,308,21,160],[]),([22,35,2,3,6,4,11,80],[161,180,119,285,236],[75]),([75,22,35,2,3,6,4,11],[161,136,282,292,236],[76])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_22 : Sound true goal 7 (b7_22.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_23 : List Job := [([22,25,35,2,3,6,4],[26,128,136,119,137,195,162,240,252,163,171,183,309,310,243,133,11,311,80],[21]),([22,35,81,2,3,6,4],[62,128,136,203,137,140,312,313,222,146,209,271,307,285,314,236,11,315,21],[]),([35,2,3,6,26,4],[62,26,128,136,127,184,238,82,98],[77])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_23 : Sound true goal 7 (b7_23.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_24 : List Job := [([22,35,2,3,6,26,4],[62,26,248,128,136,127,137,184,213,319,320,252,229,145,171,249,211,124,238,11,82,58,98],[22]),([22,35,2,3,6,29,4],[161,26,128,136,137,306,216,237,321,254,294,146,173,307,285,278,11,322,21],[24]),([31,22,35,2,3,6,4],[0,26,119,137,138,168,205,320,223,214,225,211,253,323,124,11,324,105],[25,72])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_24 : Sound true goal 7 (b7_24.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_25 : List Job := [([78,22,35,2,3,6,4],[61,194,26,119,137,140,169,282,321,289,200,291,285,242,325,292,11,326,21],[75]),([22,66,35,2,3,6,4],[62,26,136,137,168,213,205,206,145,210,249,211,253,263,124,11,327,112],[66]),([22,35,18,3,6,4],[180,136,203,271,236,107,108],[26,60,70,71,78,79])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_25 : Sound true goal 7 (b7_25.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_26 : List Job := [([22,35,2,18,3,6,4],[26,180,136,203,137,169,216,282,260,146,271,307,285,242,314,236,11,107,21,108],[27,40,76]),([19,22,35,18,3,6,4],[62,180,136,203,271,181,236,107,108],[67,80]),([19,22,35,2,18,3,6,4],[128,136,328,276,181,236],[67])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_26 : Sound true goal 7 (b7_26.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def b7_27 : List Job := [([19,22,35,84,3,6,4],[62,329,136,330,271,181,278,292,236,331,332],[]),([22,33,35,2,3,6,4],[0,26,128,119,137,138,205,320,252,251,171,214,249,333,334,124,11,335,117],[28]),([22,35,2,50,3,6,4],[61,161,26,128,119,137,140,282,321,254,336,173,200,307,337,338,297,11,339,21],[42])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_27 : Sound true goal 7 (b7_27.map (signals dictionary)) := by
  exact block (prev := L6.toArray) banks_sound (by simpa using hL6) (by decide +kernel)
def L7 : List (List Sig) := (b7_0.map (signals dictionary)) ++ ((b7_1.map (signals dictionary)) ++ ((b7_2.map (signals dictionary)) ++ ((b7_3.map (signals dictionary)) ++ ((b7_4.map (signals dictionary)) ++ ((b7_5.map (signals dictionary)) ++ ((b7_6.map (signals dictionary)) ++ ((b7_7.map (signals dictionary)) ++ ((b7_8.map (signals dictionary)) ++ ((b7_9.map (signals dictionary)) ++ ((b7_10.map (signals dictionary)) ++ ((b7_11.map (signals dictionary)) ++ ((b7_12.map (signals dictionary)) ++ ((b7_13.map (signals dictionary)) ++ ((b7_14.map (signals dictionary)) ++ ((b7_15.map (signals dictionary)) ++ ((b7_16.map (signals dictionary)) ++ ((b7_17.map (signals dictionary)) ++ ((b7_18.map (signals dictionary)) ++ ((b7_19.map (signals dictionary)) ++ ((b7_20.map (signals dictionary)) ++ ((b7_21.map (signals dictionary)) ++ ((b7_22.map (signals dictionary)) ++ ((b7_23.map (signals dictionary)) ++ ((b7_24.map (signals dictionary)) ++ ((b7_25.map (signals dictionary)) ++ ((b7_26.map (signals dictionary)) ++ (b7_27.map (signals dictionary))))))))))))))))))))))))))))
theorem hL7 : Sound true goal 7 L7 := join hb7_0 (join hb7_1 (join hb7_2 (join hb7_3 (join hb7_4 (join hb7_5 (join hb7_6 (join hb7_7 (join hb7_8 (join hb7_9 (join hb7_10 (join hb7_11 (join hb7_12 (join hb7_13 (join hb7_14 (join hb7_15 (join hb7_16 (join hb7_17 (join hb7_18 (join hb7_19 (join hb7_20 (join hb7_21 (join hb7_22 (join hb7_23 (join hb7_24 (join hb7_25 (join hb7_26 (hb7_27)))))))))))))))))))))))))))
def b8_0 : List Job := [([22,1,2,3,6,4],[52,118,40,11,58,21],[0,1,2,3,4,5,6,7,8,9]),([22,35,2,36,3,6,4],[26,128,119,137,152,182,183,124,11,153,21],[10,11,12,13,14,15,16,17,18,19,20,21,22,23]),([22,35,2,3,6,52,4],[128,119,137,213,145,214,124,201,11,215,21],[24,25,26,27,28,29])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_0 : Sound true goal 8 (b8_0.map (signals dictionary)) := by
  exact block (prev := L7.toArray) banks_sound (by simpa using hL7) (by decide +kernel)
def b8_1 : List Job := [([10,22,35,2,3,6,4],[0,128,136,119,137,138,213,214,124,125,11,24,21],[0,10,15,30,31,32,33,34,35,36]),([22,35,2,3,6,4,13],[26,128,119,137,252,171,253,124,133,11,37,21],[1,11,17,24,32,37,38,39,40,41,42,43,44,45,46]),([65,22,35,2,3,6,4],[128,119,137,168,252,253,124,258,11,265,21],[47,48,49,50])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_1 : Sound true goal 8 (b8_1.map (signals dictionary)) := by
  exact block (prev := L7.toArray) banks_sound (by simpa using hL7) (by decide +kernel)
def b8_2 : List Job := [([22,35,2,3,6,8,4],[128,119,137,216,146,200,124,11,57,21,60],[2,33,37,49,51,52,53,54,55,56]),([0,22,35,2,3,6,4],[194,128,136,119,137,140,216,200,124,11,65,21,67],[3,15,25,34,38,50,57,58,59,60,61]),([22,35,2,3,6,4,11],[161,128,119,137,254,173,242,124,11,72,21,74],[4,17,27,35,39,59,62,63,64,65,66,67,68])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_2 : Sound true goal 8 (b8_2.map (signals dictionary)) := by
  exact block (prev := L7.toArray) banks_sound (by simpa using hL7) (by decide +kernel)
def b8_3 : List Job := [([9,22,35,2,3,6,4],[128,119,137,169,254,242,124,11,78,21,80],[5,28,36,52,69,70]),([22,35,2,3,30,6,4],[128,136,119,137,204,209,226,124,278,11,96,58,21,98],[6,20,71,72,73]),([22,35,2,3,6,4,17],[128,119,137,222,209,226,124,292,11,103,21,105],[7,21,42,60,64,74,75])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_3 : Sound true goal 8 (b8_3.map (signals dictionary)) := by
  exact block (prev := L7.toArray) banks_sound (by simpa using hL7) (by decide +kernel)
def b8_4 : List Job := [([19,22,35,2,3,6,4],[62,128,136,119,137,204,222,209,124,236,11,110,21,112],[8,22,32,43,53,59,61,65,76,77,78,79,80,81]),([34,22,35,2,3,6,4],[128,119,137,204,222,226,124,297,11,115,21,117],[9,23,82,83])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_4 : Sound true goal 8 (b8_4.map (signals dictionary)) := by
  exact block (prev := L7.toArray) banks_sound (by simpa using hL7) (by decide +kernel)
def L8 : List (List Sig) := (b8_0.map (signals dictionary)) ++ ((b8_1.map (signals dictionary)) ++ ((b8_2.map (signals dictionary)) ++ ((b8_3.map (signals dictionary)) ++ (b8_4.map (signals dictionary)))))
theorem hL8 : Sound true goal 8 L8 := join hb8_0 (join hb8_1 (join hb8_2 (join hb8_3 (hb8_4))))
def b9_0 : List Job := [([22,35,2,3,6,4],[137,124,11,21],[0,1,2,3,4,5,6,7,8,9,10,11,12,13])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_0 : Sound true goal 9 (b9_0.map (signals dictionary)) := by
  exact block (prev := L8.toArray) banks_sound (by simpa using hL8) (by decide +kernel)
def L9 : List (List Sig) := b9_0.map (signals dictionary)
theorem hL9 : Sound true goal 9 L9 := hb9_0
theorem floor : ZY true axes goal 10 := by
  apply ZxX edges
  apply hL9
  decide +kernel
end A6_18442521941899480846_10
end PEqualNP.Outside.L_lib_24527
open PEqualNP.Outside.L_lib_24527 PEqualNP.Outside.L_lib_24527.Base
theorem PEqualNP.Outside.L_lib_24527 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool =>
    (18442521941899480846 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro hyp
  have bad := TotalLower.total (T := 18442521941899480846) (Tp := A6_18442521941899480846_10.goal) (L := 10) (p0 := 2) (p1 := 6) (p2 := 30) (p3 := 31) (by decide +kernel) (by decide +kernel) A6_18442521941899480846_10.edges A6_18442521941899480846_10.floor hyp
  omega
