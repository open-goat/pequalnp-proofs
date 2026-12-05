import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_24516.Base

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
def Zcw (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
lemma ZaM (w p : Nat) : Zcw w (Nat.pow 2 p) = w.testBit p := by
  unfold Zcw
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [ZQ, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [ZQ, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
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
lemma ZoJ : W full = one := by
  apply Zao; intro r; rw [Zx, ZaE]; revert r; decide +kernel
lemma ZcM {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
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
def ZO (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma ZbA : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (ZbA h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma Zix {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
lemma ZgQ {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := Zix h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcM (h2 x hx) (h2 y hy) e⟩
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
private lemma ZiK (gs : List Gate) :
    gs.countP ZG + gs.countP (fun q => !ZG q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZG g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma ZcN {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zav] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma ZD.markov {T : Sig} {n k m S} (h : ZD T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZD.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (ZcN hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (ZcN hd h12) (ZcN hd h23) (ZcN hd h34)⟩
  · intro k m U a hm0 _ _ ih
    refine ⟨fun hm => absurd hm (by omega), fun hm r1 r2 r3 r4 h12 h23 h34 t1 t2 t3 t4 => ?_⟩
    have m1 : m - 1 = 0 := by omega
    have mono := ih.1 m1
    have sub : ∀ {r s}, LeS (insert a U) r s → ∀ e ∈ U, bit r e = true → bit s e = true :=
      fun hl e he => hl e (Finset.mem_insert_of_mem he)
    have ha := fun {r s : Row} (hl : LeS (insert a U) r s) => hl a (Finset.mem_insert_self _ _)
    cases e2 : bit r2 a
    · have e1 : bit r1 a = false := by
        cases e1 : bit r1 a
        · rfl
        · have := ha h12 e1; rw [e2] at this; exact Bool.noConfusion this
      have l : LeS (insert (neg a) U) r1 r2 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zaj, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zaj, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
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
lemma ZvJ {T Tp : Nat} (h : ZaO T Tp = true) (f : Row → Row)
    (nc : ¬Zu (Zm f (observe (W Tp)))) : ¬Zu (Zm f (observe (W T))) := by
  rcases ZcO h with e | e
  · rwa [e]
  · rw [e, Zas]; intro hc; exact nc (ZaR (Zm f (observe (W Tp))) ▸ Zay hc)
def ZbF (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match Zap true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZjT (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma Zrb {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : ZP} (hc : ZbY true R Tp c) (hr : ZaO T Tp = true)
    (nd : (l.map W).Nodup) (h : ZbF k l c = true) : ∀ n m, ¬ZD (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold ZbF at h
  cases hr0 : Zap true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbw dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zn true bank (Zm f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (ZvJ hr f nc) hreach hs
    have hb := lo q nx r2 (ZgU hr f hT)
    rw [ZjT f nd] at le2
    have := Zjx dom l
    omega
def tbP (w r : Nat) : Bool := Zcw w (Nat.pow 2 r)
lemma ZoY (w r : Nat) : tbP w r = w.testBit r := ZaM w r
def ZcP (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma ZiL {T k m p q : Nat} {l : List Nat} (h : ZcP T m p q l = true) :
    ∀ n, ¬ZD (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZcP, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, ZoY] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (Zx r T).trans tp
  have ts : bit s (W T) = false := (Zx s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [Zx, Zx]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [Zx] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def Zcd (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma ZgV {T k m c : Nat} {l : List Nat} (h : Zcd T m c l = true) :
    ∀ n, ¬ZD (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zcd, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, ZoY, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [Zx] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((Zx _ _).trans t1) ((Zx _ _).trans t2) ((Zx _ _).trans t3) ((Zx _ _).trans t4)
def ZjU (T p q : Nat) : Bool := Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q)
def ZhW (m p q : Nat) (l : List Nat) : Bool :=
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zrc {T m p q : Nat} {l : List Nat} (h1 : ZjU T p q = true) (h2 : ZhW m p q l = true) :
    ZcP T m p q l = true := by
  unfold ZcP; unfold ZjU at h1; unfold ZhW at h2; rw [h1, h2]; rfl
def ZiM (T c : Nat) : Bool :=
  tbP T (c % 64) && !(tbP T (c / 64 % 64)) && tbP T (c / 4096 % 64) && !(tbP T (c / 262144 % 64))
def ZdN (m c : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (fun e => (!(tbP e (c % 64)) || tbP e (c / 64 % 64)) && (!(tbP e (c / 64 % 64)) || tbP e (c / 4096 % 64)) &&
    (!(tbP e (c / 4096 % 64)) || tbP e (c / 262144 % 64)))
lemma ZoZ {T m c : Nat} {l : List Nat} (h1 : ZiM T c = true) (h2 : ZdN m c l = true) :
    Zcd T m c l = true := by
  unfold ZiM at h1; unfold ZdN at h2; unfold Zcd
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact ⟨⟨⟨⟨⟨b1, a1⟩, a2⟩, a3⟩, a4⟩, b2⟩
def Zba (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: Zba w xs
def ZcQ (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZO z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def ZcR (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZO z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def Zbo (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then ZcQ s k m a b (Zba b (Zba a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => ZcR s k m a (Zba a s)) else [])
abbrev Zh := List Nat × Nat × Nat
def Zbg (T : Nat) (cuts : List ZP) (D : List Zh) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => ZbF k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZO x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then ZcP T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => Zcd T m c kid
  | none => false
def ZcS (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then ZhW m (c / 64) (c % 64) kid else ZdN m (c - 4096) kid)
def ZcT (T : Nat) (CP : List Nat) : Bool :=
  CP.all (fun c => bif Nat.blt c 4096 then ZjU T (c / 64) (c % 64) else ZiM T (c - 4096))
def Zaq (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || ZcS T CP kid m then Zaq T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zbg T cuts D CH kid k m h then Zaq T cuts D CH CP ks hs' else none
def Zcn (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (e : Zh) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZO T e.1) then Zaq T cuts D CH CP (Zbo e.1 e.2.1 e.2.2) hs else none
def ZcK (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) : List Zh → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Zcn T cuts D CH CP e hs with
    | none => false
    | some hs' => ZcK T cuts D CH CP es hs'
def Zsh (T : Nat) (e : Zh) : Prop := ∀ n, ¬ZD (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zc (T : Nat) (D : List Zh) : Prop := ∀ e ∈ D, Zsh T e
lemma ZdO (T : Nat) : Zc T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Zc T D1) (h2 : Zc T D2) : Zc T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma ZbG {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zaq T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || ZcS T CP x.1 x.2.2) = true ∨
      ∃ h, Zbg T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zaq at hc
    cases he : (Nat.blt (k + 1) kid.length || ZcS T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : Zbg T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact ZbG ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact ZbG ks hs r hc x hx
lemma Zrd {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hraw : ZaO T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zc T D) (hH : ZcT T CP = true)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || ZcS T CP kid m) = true ∨ ∃ h, Zbg T cuts D CH kid k m h = true) :
    ∀ n, ¬ZD (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp hH c hcm
      cases hb : Nat.blt c 4096
      · rw [hb] at hc hh; exact ZgV (ZoZ hh hc) n run
      · rw [hb] at hc hh; exact ZiL (Zrc hh hc) n run
  unfold Zbg at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact ZgV h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact ZiL h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (ZbA hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [ZO, List.any_eq_true] at this
          obtain ⟨y', hy', e'⟩ := this
          rw [← Nat.eq_of_beq_eq_true e']
          exact List.mem_toFinset.mpr (List.mem_map_of_mem hy')
        have eq : (kid.map W).toFinset = (e.1.map W).toFinset := by
          apply Finset.eq_of_subset_of_card_le sub
          rw [List.toFinset_card_of_nodup nd, List.length_map, ← Nat.eq_of_beq_eq_true hl]
          exact (List.toFinset_card_le _).trans (by rw [List.length_map])
        exact de n (eq ▸ run.mono hk hm)
  · rw [hb] at h; simp only [Bool.cond_true] at h
    cases hn : nth cuts hh with
    | none => rw [hn] at h; exact Bool.noConfusion h
    | some c =>
      rw [hn] at h
      exact Zrb (hcuts c (ZbA hn)) hraw nd h n m run
lemma Zco {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (Zba w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zco hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [Zba, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcM (h x (List.mem_cons_self ..)) hw h')
      simp only [Zba, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma ZiN (w : Nat) : ∀ (l : List Nat), ∀ x ∈ Zba w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold Zba at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ZiN w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma Zpa {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma ZjB {z : Nat} {s : List Nat} (h : z ∈ s) : ZO z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zre (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma ZiO {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZO z s = false := by
  cases hm1 : ZO z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma ZjV {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaO T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zc T D) (hH : ZcT T CP = true)
    {e : Zh} {hs r : List Nat} (h : Zcn T cuts D CH CP e hs = some r) : Zsh T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Zcn at h
  cases hst : (asc s && !(ZO T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := ZgQ hasc
  have s64 := (Zix hasc).2
  have allk := ZbG _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ Zbo s k m, (x.1.map W).Nodup → ∀ n, ¬ZD (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zrd hraw hcuts hD hH nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcM (s64 a ha) hT ea] at ha
    rw [ZjB ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcM (s64 a ha) hT ea] at ha
    rw [ZjB ha] at hTs; exact Bool.noConfusion hTs
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    obtain ⟨b, hb, rfl⟩ := memS (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hab : a ≠ b := fun e => hAB (by rw [e])
    have zp := tail.proper_mem _ (Finset.mem_insert_self _ _)
    have key : ∀ x y : Nat, x ∈ s → y ∈ s → x < y → (W x = W a ∧ W y = W b ∨ W x = W b ∧ W y = W a) → False := by
      intro x y hx hy hxy hcase
      have Seq : (s.map W).toFinset = insert (W x) (insert (W y) U) := by
        rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]; exact hS
        · rw [ex, ey, hS, Finset.insert_comm]
      have Zeq : bin d (W a) (W b) = W (nb d x y) := by
        rw [ZfY]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, Zpa hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := Zba y (Zba x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zco (s64 x hx) s s64'
        have h2 := Zco (s64 y hy) (Zba x s) (fun t ht => s64 t (ZiN _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ Zbo s k m := by
        unfold Zbo
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold ZcQ
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZO (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, ZoJ])⟩, ZiO hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, Zch, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbn (swnd.erase _), Zbn swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcM (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaS, ZaS, restS, Zeq]
        congr 1
        exact ZaK (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaG ka _ _ (ZaG kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases Zaz hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases Zaz hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases Zaz hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := ZdM.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := Zba a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zco (s64 a ha) s s64'
    have kmem : kid ∈ Zbo s k m := by
      unfold Zbo
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold ZcR
      dsimp only; rw [ZiO hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, Zch, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaS, Zbn swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zre (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaG ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zaz hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma ZiP {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaO T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zc T D) (hH : ZcT T CP = true) :
    ∀ (D' : List Zh) (hs : List Nat), ZcK T cuts D CH CP D' hs = true → Zc T D'
  | [], _, _ => ZdO T
  | e :: es, hs, h => by
    unfold ZcK at h
    cases hst : Zcn T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ZjV hT hraw hcuts hD hH hst
      · exact ZiP hT hraw hcuts hD hH es hs' h x hx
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
lemma Zdz {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaO T Tp = true) (hnm : ZjS T p0 p1 p2 p3 = true)
    (hB : ZA Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZY true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zc T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := Zjs hnm C legal correct
  have hsum := ZiK C.gates
  have b := ZbK hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaO, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases ZcO hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply Zcg; rw [Zit]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZX).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (ZjA C legal C.output r).trans ((correct (sample r)).trans (ZiI T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zrf C.gates ZX legal pT (Zdo goalEq pT.1)
  have eqS : S = ZX.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases ZcO hraw with e | e
        · rwa [e]
        · rw [e, Zaj, Zaj]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZG
  · have nc : ¬Zu (Zm id (observe (W T))) := Zbd pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZC.start (u := true) (roots := ZX.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (ZgU hraw id hT)
    omega
  · have m2 : C.gates.countP ZG = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZX.toFinset := by
      simp only [ZX, Zah, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')

end PEqualNP.Outside.L_lib_24516.Base

namespace PEqualNP.Outside.L_lib_24516
namespace SmallFloor
open PEqualNP.Outside.L_lib_24516.Base
def ops (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]

theorem op_mem {u d} (h : allowed u d) : d ∈ ops u := by
  rcases ZZ h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | (cases u <;> decide) | decide

def bits : List Bool := [false,true]

end SmallFloor
namespace RestrictedFloor
open PEqualNP.Outside.L_lib_24516.Base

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
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor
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
open PEqualNP.Outside.L_lib_24516.Base SmallFloor BranchFloor RestrictedFloor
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
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor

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
namespace PaidPack
open PEqualNP.Outside.L_lib_24516.Base CertificatePack

def digits (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x = 0 then [] else ((x % 2^b) - 1) :: digits b n (x / 2^b)

abbrev RowData := Nat × Nat × Nat × Nat × Nat × Nat
abbrev Sizes := Nat × Nat × Nat × Nat × Nat

def root (sz : Sizes) (words : Array Nat) (d : Nat) (j : RowData) : Zh :=
  (select words (digits sz.1 16 j.2.1),d-j.1,j.1)

def checks (T : Nat) (sz : Sizes) (ws : Array Nat) (cp : Array Nat) (ss : Array ZP)
    (prev : Array Zh) (d : Nat) (j : RowData) : Bool :=
  let cps := select cp (digits sz.2.1 512 j.2.2.1)
  let c := select ss (digits sz.2.2.1 256 j.2.2.2.1)
  let hist := select prev (digits sz.2.2.2.1 256 j.2.2.2.2.1)
  let hints := digits sz.2.2.2.2 1024 j.2.2.2.2.2
  ZcT T cps && ZcK T c hist [] cps [root sz ws d j] hints

theorem batch {T Tp R sz ws cp ss prev d} (ht : T < 2^64) (hr : ZaO T Tp = true)
    (hc : ∀ c ∈ ss, ZbY true R Tp c) (hp : Zc T prev.toList) (rows : List RowData)
    (h : rows.all (checks T sz ws cp ss prev d) = true) : Zc T (rows.map (root sz ws d)) := by
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  have hcheck := List.all_eq_true.mp h j hj
  simp only [checks, Bool.and_eq_true] at hcheck
  let c := select ss (digits sz.2.2.1 256 j.2.2.2.1)
  let hist := select prev (digits sz.2.2.2.1 256 j.2.2.2.2.1)
  have cgood : ∀ s ∈ c, ZbY true R Tp s := fun s h2 => hc s (select_mem h2)
  have bgood : Zc T hist := fun z h2 => hp z (Array.mem_toList_iff.mpr (select_mem h2))
  exact ZiP ht hr cgood bgood hcheck.1 _ _ hcheck.2 _ (List.mem_singleton_self _)
end PaidPack
namespace A3_228_3
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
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
namespace A3_116_3
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 8391460049216894068
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,0,4)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 3 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_116_3
namespace A3_58_3
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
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
namespace A3_46_3
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 3327647950551526958
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,2,6)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 3 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_46_3
namespace A4_36736_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 10340422526768811904
theorem edges : ZA goal axes [(0,6,7),(1,5,7),(2,3,7),(3,0,8)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_36736_4
namespace A4_32624_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 9182979761359585136
theorem edges : ZA goal axes [(0,6,7),(1,5,7),(2,0,4),(3,0,8)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_32624_4
namespace A4_64112_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 18046199070018566768
theorem edges : ZA goal axes [(0,6,7),(1,5,7),(2,0,4),(3,1,9)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_64112_4
namespace A4_2696_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 758868116620446344
theorem edges : ZA goal axes [(0,2,3),(1,1,3),(2,9,13),(3,1,9)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_2696_4
namespace A4_63460_5
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 17862674584841811940
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,1,5),(3,0,8)] = true := by decide +kernel
def c0 : ZI := (255,3,[0,1,2],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_228_3.edges A3_228_3.floor (by decide +kernel)
def c1 : ZI := (3855,3,[0,1,3],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 0) edges A3_116_3.edges A3_116_3.floor (by decide +kernel)
def cuts : List ZI := [c0,c1]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  all_goals first | exact h0 | exact h1
def w0 : Sig := W 723401728380766730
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
def s1 : List Sig := [w1,w2,w4,w5]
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
end A4_63460_5
namespace A4_58436_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 16448522723602523204
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,9,13),(3,5,13)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_58436_4
namespace A3_36_5
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 2604246222170760228
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,1,5)] = true := by decide +kernel
def cuts : List ZI := []
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  simp [cuts]
open CertificatePack
def dictionary : Array Sig := #[W 12297829382473034410,W 14757395258967641292,W 17940362863843014904,W 8102099357864587376,W 9838263505978427528,W 17361641481138401520,W 16204198715729174752,W 1012762419733073422,W 17216961135462248174,W 2459565876494606882,W 4919131752989213764,W 11574427654092267680,W 18085043209519168250,W 14902075604643794638,W 14178673876263027908,W 723401728380766730,W 15914838024376868060,W 10127624197330734220,W 5787213827046133840,W 16927600444109941482,W 3038287259199220266,W 13889313184910721216,W 12153149036796881064,W 6076574518398440532,W 18229723555195321596,W 868082074056920076,W 3472328296227680304]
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
def b2_1 : List Job := [([7,0,1],[],[]),([9,10,5],[],[]),([11,1,12],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_1 : Sound true goal 2 (b2_1.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_2 : List Job := [([0,13,5],[],[]),([0,14,5],[],[]),([0,16,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_2 : Sound true goal 2 (b2_2.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_3 : List Job := [([17,0,5],[],[]),([1,19,5],[],[]),([20,1,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_3 : Sound true goal 2 (b2_3.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_4 : List Job := [([22,1,5],[],[]),([23,1,5],[],[]),([25,26,0],[],[])]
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
def b3_1 : List Job := [([10,0,1,5],[],[4]),([11,0,1,5],[],[5]),([0,1,5,12],[],[5])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_1 : Sound true goal 3 (b3_1.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_2 : List Job := [([15,0,1,5],[],[6,7]),([18,0,1,5],[],[8,9]),([0,21,1,5],[],[10,11])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_2 : Sound true goal 3 (b3_2.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_3 : List Job := [([0,1,5,24],[],[12,13]),([25,0,1,5],[],[14]),([26,0,1,5],[],[14])]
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
end A3_36_5
namespace A4_2096_6
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 589980553574352944
theorem edges : ZA goal axes [(0,10,11),(1,4,6),(2,0,4),(3,3,11)] = true := by decide +kernel
def c0 : ZI := (43690,5,[1,2,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 1) edges A3_36_5.edges A3_36_5.floor (by decide +kernel)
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
end A4_2096_6
namespace A3_184_3
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 13310591802206107832
theorem edges : ZA goal axes [(0,2,3),(1,1,3),(2,0,4)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 3 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_184_3
namespace A4_2232_5
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 628261734531467448
theorem edges : ZA goal axes [(0,2,3),(1,1,3),(2,0,4),(3,4,12)] = true := by decide +kernel
def c0 : ZI := (255,3,[0,1,2],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_184_3.edges A3_184_3.floor (by decide +kernel)
def c1 : ZI := (43690,3,[1,2,3],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 1) edges A3_46_3.edges A3_46_3.floor (by decide +kernel)
def cuts : List ZI := [c0,c1]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  all_goals first | exact h0 | exact h1
def w0 : Sig := W 9838263505978427528
def w1 : Sig := W 14757395258967641292
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def w4 : Sig := W 67555025218437360
def w5 : Sig := W 12297829382473034410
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
def s1 : List Sig := [w4,w5,w1,w2]
def c1r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p1ok : Zw true (W goal) 3 s1.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c1r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s2 : List Sig := [w5,w1,w2,w3]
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
end A4_2232_5
namespace A4_29948_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 8429741230174008572
theorem edges : ZA goal axes [(0,10,11),(1,0,2),(2,0,4),(3,3,11)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_29948_4
namespace A4_65092_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 18322048756327185988
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,8,12),(3,1,9)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_65092_4
namespace A4_63536_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 17884067009494317104
theorem edges : ZA goal axes [(0,10,11),(1,4,6),(2,0,4),(3,3,11)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_63536_4
namespace A4_18244_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 5135307833688213316
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,8,12),(3,0,8)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_18244_4
namespace A4_3256_6
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 916496508796800184
theorem edges : ZA goal axes [(0,2,3),(1,1,3),(2,0,4),(3,2,10)] = true := by decide +kernel
def c0 : ZI := (21845,5,[1,2,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_36_5.edges A3_36_5.floor (by decide +kernel)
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
end A4_3256_6
namespace A4_12404_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 3491468886706237556
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,0,4),(3,2,10)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_12404_4
namespace A4_56506_6
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 15905267729137589434
theorem edges : ZA goal axes [(0,0,1),(1,4,6),(2,0,4),(3,1,9)] = true := by decide +kernel
def c0 : ZI := (61680,5,[0,1,3],true)
theorem h0 : Zd true axes goal c0 := Zl (w := 4) edges A3_36_5.edges A3_36_5.floor (by decide +kernel)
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
end A4_56506_6
namespace A4_56336_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 15857416252941196304
theorem edges : ZA goal axes [(0,4,5),(1,4,6),(2,0,4),(3,2,10)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_56336_4
namespace A5_1887400048_5
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 8106321482516230256
theorem edges : ZA goal axes [(0,6,7),(1,5,7),(2,0,4),(3,16,24),(4,0,16)] = true := by decide +kernel
def c0 : ZI := (4294901760,4,[0,1,2,3],true)
theorem h0 : Zd true axes goal c0 := Zl (w := 16) edges A4_36736_4.edges A4_36736_4.floor (by decide +kernel)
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
end A5_1887400048_5
namespace A4_58572_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 16486803904559637708
theorem edges : ZA goal axes [(0,10,11),(1,0,2),(2,9,13),(3,3,11)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A4_58572_4
namespace A4_61508_4
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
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
namespace A5_4199575664_6
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 18037040138157060208
theorem edges : ZA goal axes [(0,6,7),(1,5,7),(2,0,4),(3,17,25),(4,5,21)] = true := by decide +kernel
def c0 : ZI := (858980352,3,[0,2,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 16) edges A3_228_3.edges A3_228_3.floor (by decide +kernel)
def c1 : ZI := (4278255360,4,[0,1,2,4],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 8) edges A4_64112_4.edges A4_64112_4.floor (by decide +kernel)
def c2 : ZI := (4042322160,4,[0,1,3,4],true)
theorem h2 : Zd true axes goal c2 := Zl (w := 4) edges A4_2696_4.edges A4_2696_4.floor (by decide +kernel)
def c3 : ZI := (858993459,4,[0,2,3,4],false)
theorem h3 : Zd true axes goal c3 := Zl (w := 0) edges A4_58572_4.edges A4_58572_4.floor (by decide +kernel)
def c4 : ZI := (3435973836,4,[0,2,3,4],false)
theorem h4 : Zd true axes goal c4 := Zl (w := 2) edges A4_58436_4.edges A4_58436_4.floor (by decide +kernel)
def c5 : ZI := (2863311530,4,[1,2,3,4],false)
theorem h5 : Zd true axes goal c5 := Zl (w := 1) edges A4_61508_4.edges A4_61508_4.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3,c4,c5]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
def w0 : Sig := W 12297829382473034410
def w1 : Sig := W 14757395258967641292
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def w4 : Sig := W 18446462603027742720
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (1,[])
def p2 : Nat × List (Nat × Nat × Nat) := (2,[])
def p3 : Nat × List (Nat × Nat × Nat) := (3,[])
def p4 : Nat × List (Nat × Nat × Nat) := (4,[])
def p5 : Nat × List (Nat × Nat × Nat) := (5,[])
def s0 : List Sig := [w0,w1,w2,w3,w4]
def c0r := [p0,p1,p2,p3,p4,p5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 5 s0.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 6 := ZxX edges p0ok
end A5_4199575664_6
namespace A5_10522496_7
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 45193776202813312
theorem edges : ZA goal axes [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,5,21)] = true := by decide +kernel
def c0 : ZI := (858993459,6,[0,2,3,4],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A4_2096_6.edges A4_2096_6.floor (by decide +kernel)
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
end A5_10522496_7
namespace A5_1599111024_5
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 6868129552352182128
theorem edges : ZA goal axes [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,5,21)] = true := by decide +kernel
def c0 : ZI := (65535,4,[0,1,2,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A4_32624_4.edges A4_32624_4.floor (by decide +kernel)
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
def s0 : List Sig := [w0,w1,w2,w3,w4]
def c0r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 4 s0.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 5 := ZxX edges p0ok
end A5_1599111024_5
namespace A5_4294602864_5
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 18445178854482538608
theorem edges : ZA goal axes [(0,6,7),(1,5,7),(2,0,4),(3,16,24),(4,1,17)] = true := by decide +kernel
def cuts : List ZI := []
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  simp [cuts]
def w0 : Sig := W 12297829382473034410
def w1 : Sig := W 14757395258967641292
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def w4 : Sig := W 18446462603027742720
def s0 : List Sig := [w0,w1,w2,w3,w4]
def c0r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 4 s0.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 5 := ZxX edges p0ok
end A5_4294602864_5
namespace A5_4158967756_8
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 17862630501297475532
theorem edges : ZA goal axes [(0,18,19),(1,0,2),(2,8,12),(3,0,8),(4,3,19)] = true := by decide +kernel
def c0 : ZI := (16711680,3,[0,1,2],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 16) edges A3_228_3.edges A3_228_3.floor (by decide +kernel)
def c1 : ZI := (252641280,3,[0,1,3],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 16) edges A3_116_3.edges A3_116_3.floor (by decide +kernel)
def c2 : ZI := (4294901760,5,[0,1,2,3],false)
theorem h2 : Zd true axes goal c2 := Zl (w := 16) edges A4_63460_5.edges A4_63460_5.floor (by decide +kernel)
def c3 : ZI := (16711935,4,[0,1,2,4],false)
theorem h3 : Zd true axes goal c3 := Zl (w := 0) edges A4_58572_4.edges A4_58572_4.floor (by decide +kernel)
def c4 : ZI := (4278255360,6,[0,1,2,4],true)
theorem h4 : Zd true axes goal c4 := Zl (w := 8) edges A4_2096_6.edges A4_2096_6.floor (by decide +kernel)
def c5 : ZI := (252645135,4,[0,1,3,4],false)
theorem h5 : Zd true axes goal c5 := Zl (w := 0) edges A4_29948_4.edges A4_29948_4.floor (by decide +kernel)
def c6 : ZI := (858993459,4,[0,2,3,4],false)
theorem h6 : Zd true axes goal c6 := Zl (w := 0) edges A4_63536_4.edges A4_63536_4.floor (by decide +kernel)
def c7 : ZI := (2863311530,6,[1,2,3,4],false)
theorem h7 : Zd true axes goal c7 := Zl (w := 1) edges A4_56506_6.edges A4_56506_6.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3,c4,c5,c6,c7]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
open CertificatePack
def dictionary : Array Sig := #[W 9838113388281462784,W 12297641735351828480,W 14757395258967641292,W 17361641481138401520,W 18374966859414961920,W 18446462603027742720,W 3674993371882992384,W 17216923606038006988,W 3689292520605548544,W 2459528347070365696,W 17651011002943470844,W 4919281870686178508,W 17361376567555522560,W 18085032171453214960,W 723390690314813440,W 12152963597288865792,W 6076759957906455804,W 18229723555195321596,W 18229445395933298688,W 17578393774649966592,W 868082074056920076,W 18229670572478745804,W 3038287259199220266,W 4539697694678990592,W 12297829382473034410,W 4557361348983324672,W 13889313184910721216,W 6269106340270987008,W 12153149036796881064,W 6293499005738876928,W 278159262022908,W 1085086035472220160,W 12153151244410071722,W 217017207094444032,W 17510262536618963712,W 3472328296227680304,W 9847833801217706154,W 17577817561837401072,W 13902824189954408688,W 12153140206344118432,W 18229710309516177648,W 3675217672255110912,W 14757170082422194176,W 17578658688232845552,W 12153113714985830536]
def recipes : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[(0,0,3)]),(7,[(3,0,3)]),(4,[(0,0,3),(1,1,3)]),(7,[]),(7,[(0,0,3)]),(1,[]),(2,[(2,0,2)]),(4,[(2,2,3),(0,0,3)]),(7,[(0,1,3)]),(2,[]),(2,[(3,1,3)]),(3,[(0,0,3)]),(4,[(3,0,3)]),(7,[(3,0,2)]),(4,[(3,1,3),(0,0,3)]),(5,[(0,0,3)]),(4,[(0,0,3),(0,2,3),(1,5,1)]),(4,[(0,0,3),(0,2,3)]),(4,[(0,1,2),(3,4,0)]),(5,[]),(6,[]),(4,[]),(7,[(0,0,1),(3,4,2)]),(4,[(0,1,2),(3,4,3)]),(7,[(0,0,1),(3,4,3)]),(4,[(0,1,2)]),(4,[(2,1,2)]),(4,[(3,1,2)]),(7,[(0,0,1)]),(4,[(3,0,1)]),(4,[(1,1,2),(0,4,0)]),(4,[(1,1,2),(2,4,0)]),(4,[(2,1,3),(1,4,2)]),(4,[(1,1,2),(0,4,3)]),(7,[(1,0,1),(0,4,3)]),(4,[(1,1,2),(2,4,3)]),(7,[(1,0,1),(2,4,3)]),(4,[(1,1,2)]),(7,[(1,0,1)]),(3,[]),(7,[(2,0,1),(3,4,2)]),(7,[(2,0,1)]),(7,[(3,0,1)]),(4,[(0,0,1)]),(7,[(3,0,2),(1,4,1)]),(7,[(0,0,3),(3,4,2)]),(4,[(0,1,3)]),(4,[(2,1,3)]),(4,[(3,1,3)]),(4,[(1,1,3)]),(4,[(0,2,3),(1,4,1)]),(4,[(0,2,3)]),(4,[(2,2,3)]),(4,[(3,2,3)]),(4,[(1,2,3)]),(7,[(3,1,3)])]
def bankList : Array ZP := (recipes.map (ZR true cuts)).toArray
set_option maxRecDepth 40000 in
theorem banks_sound : ∀ c ∈ bankList, ZbY true axes goal c := by
  intro c hc
  apply ZB (C := recipes) cert (by decide +kernel) c
  exact List.mem_toArray.mp hc
def L2 : List (List Sig) := []
theorem hL2 : Sound true goal 2 L2 := by simp [Sound,L2]
def b3_0 : List Job := [([16,2,12,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_0 : Sound true goal 3 (b3_0.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def L3 : List (List Sig) := b3_0.map (signals dictionary)
theorem hL3 : Sound true goal 3 L3 := hb3_0
def b4_0 : List Job := [([6,1,7,3,5],[],[]),([8,1,7,3,4],[],[]),([1,2,10,4,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_0 : Sound true goal 4 (b4_0.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_1 : List Job := [([6,11,1,3,5],[],[]),([8,11,1,3,4],[],[]),([1,2,12,13,4],[7],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_1 : Sound true goal 4 (b4_1.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_2 : List Job := [([15,2,3,4,5],[],[]),([16,2,3,4,5],[],[0]),([1,2,12,17,4],[],[0])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_2 : Sound true goal 4 (b4_2.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_3 : List Job := [([1,2,3,18,4],[],[]),([1,2,3,19,4],[],[]),([6,8,1,2,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_3 : Sound true goal 4 (b4_3.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_4 : List Job := [([6,1,2,12,3],[],[]),([1,2,3,21,4],[17],[]),([27,28,2,3,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_4 : Sound true goal 4 (b4_4.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_5 : List Job := [([29,2,3,4,5],[],[]),([6,28,2,3,5],[30],[]),([28,2,3,18,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_5 : Sound true goal 4 (b4_5.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_6 : List Job := [([30,28,2,3,4],[],[]),([6,24,2,3,18],[],[]),([15,2,3,18,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_6 : Sound true goal 4 (b4_6.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_7 : List Job := [([32,2,3,4,5],[],[]),([39,2,3,4,5],[],[]),([44,2,3,4,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_7 : Sound true goal 4 (b4_7.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def L4 : List (List Sig) := (b4_0.map (signals dictionary)) ++ ((b4_1.map (signals dictionary)) ++ ((b4_2.map (signals dictionary)) ++ ((b4_3.map (signals dictionary)) ++ ((b4_4.map (signals dictionary)) ++ ((b4_5.map (signals dictionary)) ++ ((b4_6.map (signals dictionary)) ++ (b4_7.map (signals dictionary))))))))
theorem hL4 : Sound true goal 4 L4 := join hb4_0 (join hb4_1 (join hb4_2 (join hb4_3 (join hb4_4 (join hb4_5 (join hb4_6 (hb4_7)))))))
def b5_0 : List Job := [([0,1,2,3,4,5],[0,1,2],[]),([1,2,7,3,4,5],[3,4],[0,1]),([9,1,2,3,4,5],[5],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_0 : Sound true goal 5 (b5_0.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_1 : List Job := [([11,1,2,3,4,5],[0,6,1,3,4],[2,3,4]),([1,2,3,13,4,5],[8,4],[5]),([14,1,2,3,4,5],[7,9],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_1 : Sound true goal 5 (b5_1.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_2 : List Job := [([1,2,3,17,4,5],[10],[6,7,8,9]),([20,1,2,3,4,5],[0,10,1],[10]),([6,1,2,3,5],[0,11,12,1,13,14],[0,3,11,12])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_2 : Sound true goal 5 (b5_2.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_3 : List Job := [([8,1,2,3,4],[10,3,15,16,4],[1,4,11]),([1,2,12,3,4],[10,18,8,16,4],[5,8,12,13]),([22,2,3,4,5],[6,19,20,21],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_3 : Sound true goal 5 (b5_3.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_4 : List Job := [([23,24,2,3,5],[0,22,23],[]),([25,24,2,3,4],[6,24,20,21,25],[]),([28,2,3,4,5],[31],[6,14,15,16])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_4 : Sound true goal 5 (b5_4.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_5 : List Job := [([28,2,3,17,4,5],[32],[17,18]),([6,24,2,3,17,5],[11,14],[16,19]),([24,2,12,17,4,5],[10],[8])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_5 : Sound true goal 5 (b5_5.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_6 : List Job := [([31,24,2,17,4,5],[33],[]),([24,2,3,18,4],[34,35],[19,20]),([24,2,3,18,4,5],[4,35],[6,9])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_6 : Sound true goal 5 (b5_6.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_7 : List Job := [([24,2,3,18,17,4],[36,35],[17]),([30,24,2,3,17,4],[34,37],[18]),([33,24,2,3,4,5],[34,4],[21])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_7 : Sound true goal 5 (b5_7.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_8 : List Job := [([24,2,3,34,5],[0,40,22,41],[]),([24,2,3,19,4,5],[],[10]),([35,6,24,2,3,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_8 : Sound true goal 5 (b5_8.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_9 : List Job := [([6,36,2,3,5],[0,44,30,14],[]),([6,24,2,3,37,5],[45],[]),([6,24,38,2,3,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_9 : Sound true goal 5 (b5_9.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_10 : List Job := [([6,8,24,2,3,5],[],[11]),([6,24,2,12,3,5],[],[12]),([31,6,24,2,3,5],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_10 : Sound true goal 5 (b5_10.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_11 : List Job := [([24,2,3,40,4,5],[34,4],[22]),([41,24,2,3,5],[11,40,22,46],[]),([24,42,2,12,3,4],[34],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_11 : Sound true goal 5 (b5_11.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_12 : List Job := [([24,2,3,43,4,5],[],[]),([31,8,24,2,3,4],[24],[]),([24,2,3,21,4,5],[51,34,4],[13,23])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_12 : Sound true goal 5 (b5_12.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def L5 : List (List Sig) := (b5_0.map (signals dictionary)) ++ ((b5_1.map (signals dictionary)) ++ ((b5_2.map (signals dictionary)) ++ ((b5_3.map (signals dictionary)) ++ ((b5_4.map (signals dictionary)) ++ ((b5_5.map (signals dictionary)) ++ ((b5_6.map (signals dictionary)) ++ ((b5_7.map (signals dictionary)) ++ ((b5_8.map (signals dictionary)) ++ ((b5_9.map (signals dictionary)) ++ ((b5_10.map (signals dictionary)) ++ ((b5_11.map (signals dictionary)) ++ (b5_12.map (signals dictionary)))))))))))))
theorem hL5 : Sound true goal 5 L5 := join hb5_0 (join hb5_1 (join hb5_2 (join hb5_3 (join hb5_4 (join hb5_5 (join hb5_6 (join hb5_7 (join hb5_8 (join hb5_9 (join hb5_10 (join hb5_11 (hb5_12))))))))))))
def b6_0 : List Job := [([1,2,3,4,5],[6,10,1,13,4],[0,1,2,3,4,5,6,7,8,9,10]),([24,26,2,3,4,5],[6,10,22,26,27,28,20,21,4,29],[11,12,13]),([24,2,3,17,4,5],[10,22,38,27,28,20,21,4,39],[6,14,15,16,17,18,19,20,21,22,23])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_0 : Sound true goal 6 (b6_0.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_1 : List Job := [([20,24,2,3,4,5],[10,22,26,38,27,20,21,4,42],[7,24,25]),([35,24,2,3,4,5],[6,10,22,26,38,28,20,21,4,43],[26]),([6,24,2,3,5],[0,11,40,22,21,14],[8,16,26,27,28,29,30,31,32])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_1 : Sound true goal 6 (b6_1.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_2 : List Job := [([24,42,2,3,4,5],[10,22,47,48,49,20,21,4,5],[33,34,35]),([8,24,2,3,4,5],[10,22,47,50,49,20,21,4,2],[9,23,30,36,37]),([24,2,12,3,4,5],[10,22,52,53,54,20,21,4,9],[10,17,31,35,38])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_2 : Sound true goal 6 (b6_2.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_3 : List Job := [([31,24,2,3,4,5],[6,10,22,52,55,54,20,21,4,56],[18,23,32,37])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_3 : Sound true goal 6 (b6_3.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def L6 : List (List Sig) := (b6_0.map (signals dictionary)) ++ ((b6_1.map (signals dictionary)) ++ ((b6_2.map (signals dictionary)) ++ (b6_3.map (signals dictionary))))
theorem hL6 : Sound true goal 6 L6 := join hb6_0 (join hb6_1 (join hb6_2 (hb6_3)))
def b7_0 : List Job := [([24,2,3,4,5],[10,22,4],[0,1,2,3,4,5,6,7,8,9])]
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
end A5_4158967756_8
namespace A5_4158932804_7
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 17862480383600510788
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,8,12),(3,0,8),(4,5,21)] = true := by decide +kernel
def c0 : ZI := (3855,3,[0,1,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_116_3.edges A3_116_3.floor (by decide +kernel)
def c1 : ZI := (15728880,3,[0,1,4],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 4) edges A3_228_3.edges A3_228_3.floor (by decide +kernel)
def c2 : ZI := (572662306,3,[2,3,4],false)
theorem h2 : Zd true axes goal c2 := Zl (w := 1) edges A3_228_3.edges A3_228_3.floor (by decide +kernel)
def c3 : ZI := (4294901760,5,[0,1,2,3],false)
theorem h3 : Zd true axes goal c3 := Zl (w := 16) edges A4_63460_5.edges A4_63460_5.floor (by decide +kernel)
def c4 : ZI := (16711935,4,[0,1,2,4],false)
theorem h4 : Zd true axes goal c4 := Zl (w := 0) edges A4_58436_4.edges A4_58436_4.floor (by decide +kernel)
def c5 : ZI := (4278255360,5,[0,1,2,4],true)
theorem h5 : Zd true axes goal c5 := Zl (w := 8) edges A4_2232_5.edges A4_2232_5.floor (by decide +kernel)
def c6 : ZI := (4042322160,4,[0,1,3,4],false)
theorem h6 : Zd true axes goal c6 := Zl (w := 4) edges A4_65092_4.edges A4_65092_4.floor (by decide +kernel)
def c7 : ZI := (858993459,4,[0,2,3,4],false)
theorem h7 : Zd true axes goal c7 := Zl (w := 0) edges A4_63536_4.edges A4_63536_4.floor (by decide +kernel)
def c8 : ZI := (2863311530,4,[1,2,3,4],false)
theorem h8 : Zd true axes goal c8 := Zl (w := 1) edges A4_56336_4.edges A4_56336_4.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3,c4,c5,c6,c7,c8]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8
def w0 : Sig := W 3674993371882992384
def w1 : Sig := W 12297829382473034410
def w2 : Sig := W 14757395258967641292
def w3 : Sig := W 17361641481138401520
def w4 : Sig := W 18446462603027742720
def w5 : Sig := W 17361376567555522560
def w6 : Sig := W 18374966859414961920
def p0 : Nat × List (Nat × Nat × Nat) := (1,[])
def p1 : Nat × List (Nat × Nat × Nat) := (3,[(1,1,3)])
def p2 : Nat × List (Nat × Nat × Nat) := (3,[(3,1,3)])
def p3 : Nat × List (Nat × Nat × Nat) := (4,[])
def p4 : Nat × List (Nat × Nat × Nat) := (5,[])
def p5 : Nat × List (Nat × Nat × Nat) := (7,[])
def p6 : Nat × List (Nat × Nat × Nat) := (8,[(3,0,2)])
def p7 : Nat × List (Nat × Nat × Nat) := (0,[])
def p8 : Nat × List (Nat × Nat × Nat) := (3,[])
def p9 : Nat × List (Nat × Nat × Nat) := (5,[(0,2,3)])
def p10 : Nat × List (Nat × Nat × Nat) := (6,[])
def p11 : Nat × List (Nat × Nat × Nat) := (2,[])
def p12 : Nat × List (Nat × Nat × Nat) := (8,[])
def s0 : List Sig := [w0,w1,w2,w3,w4]
def c0r := [p0,p1,p2,p3,p4,p5,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 5 s0.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s1 : List Sig := [w1,w2,w5,w3,w6]
def c1r := [p7,p0,p8,p9,p10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p1ok : Zw true (W goal) 5 s1.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c1r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s2 : List Sig := [w1,w2,w3,w6,w4]
def c2r := [p7,p11,p8,p4,p10,p5,p12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p2ok : Zw true (W goal) 6 s2.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c2r.map (ZR true cuts)) (known := [s0,s1])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p0ok
    · exact p1ok
  · decide +kernel
theorem floor : ZY true axes goal 7 := ZxX edges p2ok
end A5_4158932804_7
namespace A5_4092610372_7
open PEqualNP.Outside.L_lib_24516.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 17577627707103004484
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,8,12),(3,0,8),(4,2,18)] = true := by decide +kernel
def c0 : ZI := (4278255360,6,[0,1,2,4],true)
theorem h0 : Zd true axes goal c0 := Zl (w := 8) edges A4_3256_6.edges A4_3256_6.floor (by decide +kernel)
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
end A5_4092610372_7
open PEqualNP.Outside.L_lib_24516.Base RestrictedFloor CertificatePack
def rawTarget : Nat := 18401701825850863728
def target : Nat := 18401701825850863728
def axes : List Nat := [0,1,2,3,4,5]
theorem essential : ZA target axes [(0,6,7),(1,5,7),(2,0,4),(3,16,24),(4,0,16),(5,5,37)] = true := by decide +kernel
def s0 : ZI := (56294136348672,3,[0,2,3],false)
theorem h0 : Zd true axes target s0 := Zl (w := 32) essential A3_228_3.edges A3_228_3.floor (by decide +kernel)
def s1 : ZI := (13369548,3,[0,2,4],false)
theorem h1 : Zd true axes target s1 := Zl (w := 2) essential A3_116_3.edges A3_116_3.floor (by decide +kernel)
def s2 : ZI := (14355442855575552,3,[0,2,4],false)
theorem h2 : Zd true axes target s2 := Zl (w := 32) essential A3_116_3.edges A3_116_3.floor (by decide +kernel)
def s3 : ZI := (224300372118528,3,[0,2,5],false)
theorem h3 : Zd true axes target s3 := Zl (w := 10) essential A3_228_3.edges A3_228_3.floor (by decide +kernel)
def s4 : ZI := (11141290,3,[1,2,4],false)
theorem h4 : Zd true axes target s4 := Zl (w := 1) essential A3_116_3.edges A3_116_3.floor (by decide +kernel)
def s5 : ZI := (176609055252640,3,[1,3,5],true)
theorem h5 : Zd true axes target s5 := Zl (w := 5) essential A3_58_3.edges A3_58_3.floor (by decide +kernel)
def s6 : ZI := (9838113388281462784,3,[2,3,5],true)
theorem h6 : Zd true axes target s6 := Zl (w := 19) essential A3_46_3.edges A3_46_3.floor (by decide +kernel)
def s7 : ZI := (144680345676153346,3,[3,4,5],false)
theorem h7 : Zd true axes target s7 := Zl (w := 1) essential A3_228_3.edges A3_228_3.floor (by decide +kernel)
def s8 : ZI := (578721382704613384,3,[3,4,5],false)
theorem h8 : Zd true axes target s8 := Zl (w := 3) essential A3_228_3.edges A3_228_3.floor (by decide +kernel)
def s9 : ZI := (4294901760,4,[0,1,2,3],true)
theorem h9 : Zd true axes target s9 := Zl (w := 16) essential A4_36736_4.edges A4_36736_4.floor (by decide +kernel)
def s10 : ZI := (16711935,4,[0,1,2,4],false)
theorem h10 : Zd true axes target s10 := Zl (w := 0) essential A4_32624_4.edges A4_32624_4.floor (by decide +kernel)
def s11 : ZI := (280375465148160,4,[0,1,2,5],false)
theorem h11 : Zd true axes target s11 := Zl (w := 8) essential A4_64112_4.edges A4_64112_4.floor (by decide +kernel)
def s12 : ZI := (264913582878960,4,[0,1,3,5],true)
theorem h12 : Zd true axes target s12 := Zl (w := 4) essential A4_2696_4.edges A4_2696_4.floor (by decide +kernel)
def s13 : ZI := (17361376567555522560,4,[0,1,3,5],true)
theorem h13 : Zd true axes target s13 := Zl (w := 20) essential A4_2696_4.edges A4_2696_4.floor (by decide +kernel)
def s14 : ZI := (3689348813882916864,5,[0,2,3,4],false)
theorem h14 : Zd true axes target s14 := Zl (w := 32) essential A4_63460_5.edges A4_63460_5.floor (by decide +kernel)
def s15 : ZI := (14757395255531667456,5,[0,2,3,4],false)
theorem h15 : Zd true axes target s15 := Zl (w := 34) essential A4_63460_5.edges A4_63460_5.floor (by decide +kernel)
def s16 : ZI := (225176545447116,4,[0,2,3,5],false)
theorem h16 : Zd true axes target s16 := Zl (w := 2) essential A4_58436_4.edges A4_58436_4.floor (by decide +kernel)
def s17 : ZI := (3689292520605548544,6,[0,2,3,5],true)
theorem h17 : Zd true axes target s17 := Zl (w := 16) essential A4_2096_6.edges A4_2096_6.floor (by decide +kernel)
def s18 : ZI := (14757170082422194176,5,[0,2,3,5],true)
theorem h18 : Zd true axes target s18 := Zl (w := 18) essential A4_2232_5.edges A4_2232_5.floor (by decide +kernel)
def s19 : ZI := (14355442858917939,4,[0,2,4,5],false)
theorem h19 : Zd true axes target s19 := Zl (w := 0) essential A4_29948_4.edges A4_29948_4.floor (by decide +kernel)
def s20 : ZI := (14699973487531969536,4,[0,2,4,5],false)
theorem h20 : Zd true axes target s20 := Zl (w := 10) essential A4_65092_4.edges A4_65092_4.floor (by decide +kernel)
def s21 : ZI := (217020518514230019,4,[0,3,4,5],false)
theorem h21 : Zd true axes target s21 := Zl (w := 0) essential A4_63536_4.edges A4_63536_4.floor (by decide +kernel)
def s22 : ZI := (868082074056920076,4,[0,3,4,5],false)
theorem h22 : Zd true axes target s22 := Zl (w := 2) essential A4_63536_4.edges A4_63536_4.floor (by decide +kernel)
def s23 : ZI := (2863311530,4,[1,2,3,4],false)
theorem h23 : Zd true axes target s23 := Zl (w := 1) essential A4_18244_4.edges A4_18244_4.floor (by decide +kernel)
def s24 : ZI := (12297641735351828480,6,[1,2,3,5],true)
theorem h24 : Zd true axes target s24 := Zl (w := 17) essential A4_3256_6.edges A4_3256_6.floor (by decide +kernel)
def s25 : ZI := (47851476196393130,4,[1,2,4,5],false)
theorem h25 : Zd true axes target s25 := Zl (w := 1) essential A4_12404_4.edges A4_12404_4.floor (by decide +kernel)
def s26 : ZI := (2459565876494606882,6,[2,3,4,5],false)
theorem h26 : Zd true axes target s26 := Zl (w := 1) essential A4_56506_6.edges A4_56506_6.floor (by decide +kernel)
def s27 : ZI := (9838263505978427528,4,[2,3,4,5],false)
theorem h27 : Zd true axes target s27 := Zl (w := 3) essential A4_56336_4.edges A4_56336_4.floor (by decide +kernel)
def s28 : ZI := (4294967295,5,[0,1,2,3,4],false)
theorem h28 : Zd true axes target s28 := Zl (w := 0) essential A5_1887400048_5.edges A5_1887400048_5.floor (by decide +kernel)
def s29 : ZI := (281470681808895,6,[0,1,2,3,5],false)
theorem h29 : Zd true axes target s29 := Zl (w := 0) essential A5_4199575664_6.edges A5_4199575664_6.floor (by decide +kernel)
def s30 : ZI := (18446462603027742720,7,[0,1,2,3,5],true)
theorem h30 : Zd true axes target s30 := Zl (w := 16) essential A5_10522496_7.edges A5_10522496_7.floor (by decide +kernel)
def s31 : ZI := (71777214294589695,5,[0,1,2,4,5],false)
theorem h31 : Zd true axes target s31 := Zl (w := 0) essential A5_1599111024_5.edges A5_1599111024_5.floor (by decide +kernel)
def s32 : ZI := (18374966859414961920,5,[0,1,2,4,5],false)
theorem h32 : Zd true axes target s32 := Zl (w := 8) essential A5_4294602864_5.edges A5_4294602864_5.floor (by decide +kernel)
def s33 : ZI := (3689348814741910323,8,[0,2,3,4,5],false)
theorem h33 : Zd true axes target s33 := Zl (w := 0) essential A5_4158967756_8.edges A5_4158967756_8.floor (by decide +kernel)
def s34 : ZI := (14757395258967641292,7,[0,2,3,4,5],false)
theorem h34 : Zd true axes target s34 := Zl (w := 2) essential A5_4158932804_7.edges A5_4158932804_7.floor (by decide +kernel)
def s35 : ZI := (12297829382473034410,7,[1,2,3,4,5],false)
theorem h35 : Zd true axes target s35 := Zl (w := 1) essential A5_4092610372_7.edges A5_4092610372_7.floor (by decide +kernel)
def cuts : List ZI := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35]
theorem cert : ∀ s ∈ cuts, Zd true axes target s := by
  intro s hm
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14 | exact h15 | exact h16 | exact h17 | exact h18 | exact h19 | exact h20 | exact h21 | exact h22 | exact h23 | exact h24 | exact h25 | exact h26 | exact h27 | exact h28 | exact h29 | exact h30 | exact h31 | exact h32 | exact h33 | exact h34 | exact h35
theorem signed : ZY true axes target 9 := by
  apply ZxX essential
  apply cut_at (bank_valid (Z := cuts) cert 33 [] (by decide +kernel)) (by decide +kernel)
  decide +kernel
def words : Array Nat := #[0x5fff5fff5fff5fff,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xa000a000a000a000,0x5f005f005f005f,0xff00ff0000000000,0xffa0ffa0ffa0ffa0,0xffa0ffa000000000,0xa0a0a0a000000000,0x55ff55ff55ff55ff,0xaaa0aaa0aaa0aaa0,0x555f555f555f555f,0xaa00aa00aa00aa00,0xff00ff00ff00ff,0xa0a0a0a0a0a0a0a0,0xfaf0faf0faf0faf0,0x5f5f5f5f5f5f5f5f,0xaa00aa0000000000,0x5f5f5f5f7f7f7f7f,0xffffffff00ff00ff,0xa0a0a0a080808080,0xffffffffcccccccc,0xffffffffff00ff00,0xff00ff,0x5f5f00005f5f0000,0xdfdfdfdfdfdfdfdf,0xff5faa00ff5faa00,0x55ff000055ff0000,0x50f050f050f050f0,0xf0f00000f0f0000,0xf0f0f0f0f0f0f0f,0xaaaaaaaa00000000,0xeeeeeeeecccccccc,0xfafafafaf0f0f0f0,0xaaffaaff00ff00ff,0xaaaaaaaa88888888,0x5555555577777777,0xaaaaaaaaaa00aa00,0x5555555555ff55ff,0xa0a0a0a0a0a0a0a,0x8a8a8a8a8a8a8a8a,0x5f005f005f005f00,0xa0ffa0ffa0ffa0ff,0x50f0000050f0000,0x50f050f050f050f,0x5050505070707070,0xafafafaf8f8f8f8f,0x50f050f373f373f,0xfaf0faf0c8c0c8c0,0xfaf0faf0f0f0f0f0,0xfff0fff0fff0fff0,0xf000f000f000f,0xaf0faa000f0f0000,0xf0f0f0f0c0c0c0c0,0xf0f0f0f3f3f3f3f,0xffffffff000f000f,0xaa00aa00aa00aa,0xf5fff0f0f5fff0f0,0xaf0faa00af0faa00,0xcfcfcfcfcfcfcfcf,0xf000f000f000f00,0xcfcfcccccfcfcccc,0xf000f000f000f0,0xf0fff0fff0fff0ff,0xffff000000ff0000,0xe0e0e0e0c0c0c0c0,0x50505050f0f0f0f,0x1f1f1f1f3f3f3f3f,0xffaaffaaff00ff00,0x55005500ff00ff,0xafafafaf0f0f0f0f,0x8888888888888888,0xaaafaaaf000f000f,0xfffffffff0f0f0f0,0xf0f0f0f,0xafaf00000f0f0000,0xaf00af000f000f00,0xaf00aa000f000000,0xafafaaaa0f0f0000,0x555f555f777f777f,0xaaa0aaa088808880,0xff50ff5070707070,0xff55ff55ff77ff77,0xaa00aa0088008800,0x55ff55ff77ff77ff,0x5f5f00007f7f0000,0xfafafafaf8f8f8f8,0x505050507070707,0xfaf0faf0f8f0f8f0,0xfffff0f0fffff0f0,0x50f050f070f070f,0xfffffaf0fffff8f0,0x50f0000070f0000,0x55ff50f077ff70f0,0x50f050f070f070f0,0x55ff000077ff0000,0xaf0faa008f0f8800,0xff000000ff0000,0xffaaffaaff88ff88,0x55005500770077,0x5555ffff7777ffff,0xaaaa000088880000,0xf000f000f000f000,0xfff00000fff0000,0xfff0fff0fff0fff,0xffffaaa0ffff8880,0xff0fff0f000f000f,0xfff0fff000000000,0x5550555077707770,0xaaafaaaf888f888f,0xf0f00000f0f00000,0xf0fffff0f0fffff,0xf0f0f0f000000000,0xfff0f0f0fff0f0f0,0xf0f0f000f0f0f,0xff000000ff000000,0xffffff00ffffff,0xff555555ff777777,0x555f555f7f7f7f7f,0xaaa0aaa080808080,0xfff0fff0f0f0f0f0,0xf000f0f0f0f0f,0xff55ff5577777777,0xffaaffaa88888888,0x55005577777777,0x5550555070707070,0xaaafaaaf8f8f8f8f,0xf5f5f5f5f7f7f7f7,0xff0fff0f0f0f0f0f,0xf0fff0f0f0fff0f0,0xfffff0f0f0f0f0f0,0xf0f0f0f0f0f,0xffff000000000000,0x5500550077007700,0xff55ff5500000000,0x5555000077770000,0xff50ff50ff70ff70,0xaf00af008f008f00,0xafaf00008f8f0000,0xf0f0f0f00000000,0xafafaaaa8f8f8888,0xaaffaaff88ff88ff,0xffffaaa0ffffaaa0,0xfff0fff0ccc0ccc0,0xf000f333f333f,0x555f555f557f557f,0xaaa0aaa0aa80aa80,0xfff0fff0ffc0ffc0,0xf000f003f003f,0xfffff0f0ffffc0c0,0xfff0fff0c0c0c0c0,0xf000f3f3f3f3f,0xf000f003f003f00,0xf0f00003f3f0000,0xff0fff0f3f3f3f3f,0xf0fff0ffc0ffc0ff,0xf0f0f333f3f3f,0xfff0f0f0ccc0c0c0,0x555f555f5f5f5f5f,0xaaa0aaa0a0a0a0a0,0xafafaaaa8c8c8888,0xafafaaaaafafaaaa,0xfffff000fffff000,0xf000f00000000000,0xff00ff00ff00ff0,0xf00ff00ff00ff00f,0xfff00f00fff00f0,0xff0ff000ff0ff000,0x777f777f777f777f,0xaaa0aaa000000000,0x8880888088808880,0xff00ff000f000f00,0xffffffff0f0f0f0f,0x555f0000555f0000,0xffffffff555f555f,0xdddfdddfdddfdddf,0xff00ff0055005500,0xffccffcccccccccc,0xaaafaaafaaafaaaf,0xcccfcccfcccfcccf,0x5557555777777777,0xaaa8aaa888888888,0xfffcfffccccccccc,0xff0fff0f00000000,0xff0fff0fff0fff0f,0xf00ff000f00ff,0xfff0ff00fff0ff00,0xf00ff000f00ff00,0xf0ff00fff0ff00ff,0xf000f00ff00ff,0xfff0fff0ff00ff00,0xf0fff0ff00ff00ff,0x555555555f5f5f5f,0xaaaaaaaaa0a0a0a0,0xff00ff0fff0fff,0xff00ff00f000f000,0xfffff0f00f0f0000,0xff00ff00000000,0xfffff0f000ff00f0,0xfcfcfcfccccccccc,0xfffff0f0ffff0000,0xf0f0f0f00f0f0f0f,0xf0fff0f000ff0000,0xff55ff55ff5fff5f,0xff0f00000f0f0000,0xff0fff000f0f0000,0xffffffff0f0f0000,0xf0f0f0f0fff0fff,0xf0f0f0f0f000f000,0xf0f0f0f0f000f00,0xf0f0f0f0f0fff0ff,0xffffff00ff00ff00,0xff00ff00ff,0xffff0f0f0f0f0f0f,0xffff00ff00ff00ff,0xcfcccfcccfcccfcc,0xff0f0000ff0f0000,0xff0fff00ff0fff00,0xff00ff000f000000,0x8a8a88888a8a8888,0xaa0aaa00aa0aaa00,0xff0fff0000000000,0xaaaaaaaa0a0a0000,0xff0fff0fff00ff00,0xffff00000f0f0000,0xf0f0f0f000f000f0,0xfffff0f0f0fff0f0]
def pairs : Array Nat := #[1239,1397,1219,10421197,327,1431,8250896,256,1113,2763,2794,1887,3169,3381,1178,1946,3189,3738,3754,4063,8246800,8255122,847,321,1367,3023,2787,6361092,8250961,14100585,1943,1243,357,2664,345,3831,3959,1369,6121041,903,3047,3063,9724358,841,1089,2986,3957,10421196,3994053,2336,4087,8250960,1881,386,1951,8255120,3299,911,2466,4023,3673,3234,2471,14615500,3746,3935,1855504,3990121,1816,907,3990092,1947,2912709,1154,1439,3255,922,1375,3610,1909,2666,1049,2903,863,857,1047,2633,1056,1817,1333,2933,288,3608,1823,2341,3125,3616,1048,1024,263,808,1303,3893,2887,2895,14083020,3104,391,1415,416,2786,3226,1179,3803,2983,3495,3990096,2343,6361093,1163,1801,1423,3624,3991056,2856,8254992,2337,3871,9888716,938,2465,3999,2467,9204165,936,3319,1935,2959,3235,792,840,10252741,2657,418,3479,1025,3609,257,1111,1879,2625,1351,3927,1064,1121,2911,2917,3675,7160004,3986960,2635,2627,387,1155,6627396,6627397,3291,1859652,10377541,6893700,6673936,1242,2965956,6682128,3303,2661,793,3679,2649,777,783,353,3105,7160260,7206416,3807,3701,2767,2791,10404812,264,329,1432,1115,1434,2779,1305,1269,1311,296,3168,3637,1304,6116880,9888717,1050,6125202,1112,2474,1271,2755,13981200,1861964,14013968,3994052,10286029,1864653,3173,1097,2984,3175,3593,6627780,14095888,3723,2428932,1091,1099,3595,3171,6628880,2978,1871,8675782,2639,3509,3739,8250993,6122865,3611,3511,1077,293,1141,3317,3767,1944,1251,6788624,10383812,3722,8251000,3607,2647,1217,3671,6098948,2677,6365252,1223,6111465,13985232,13985235,1051,1819,1287,1027,775,259,1249,280,1307,779,7198224,9872076,8246995,1253,1803,2651,3931,3109,2938384,2853,8213968,8213971,1227,2344,1240,14082500,8246739,4052496,1807,6378963,14132947,1317,2953220,3655,1857040,3685,3096,3163,271,3672,3985924,776,7161300,1917161,9906281,8365779,14099923,3112,10658515,3985936,14149596,14100179,1032,8181264,8214032,2920,6218180,10659539,6362579,6362835,6361107,6361284,6361540,6218700,1033,4060818,1931,1880,1176,920,3995282,408,1861201,1865362,335,3991121,3991120,3995280,6125072,1192,1095,839,3995152,6627782,3995140,1241,6153809,4056657,1863,9789894,872,3161,1832,6361094,1859689,13918662,9852932,6894020,3986948,6578630,6844869,3242,3994116,3985412,4014532,1247,2913,3990085,3994246,3815,1855500,1856012,14633193,410,1381,2650565,2434,3365,1175,2970,2919,10413004,6121040,2792,2458,1255,2659,3703,2935,14112272,4059,6125200,2785,3191,3043,7291332,3127,1186,2754,1207,9372100,9355716,6111684,869,3271,3791,3279,3986992,1125,1861988,906,3015,14631364,3929,3019,3994,3287,3482,8246788,14614980,14682076,14607308,3991876,8246832,904,2778,3239,1187,3626,8323524,8324044,9852944,3039,1863684,6361156,2961860,6627524,10420676,4055]
def recipes : List (Nat × List (Nat × Nat × Nat)) := [(33,[]),(33,[(0,0,1)]),(21,[]),(33,[(0,0,1),(0,5,2)]),(24,[(0,1,2)]),(30,[]),(28,[]),(14,[]),(10,[]),(31,[]),(33,[(0,0,1),(3,5,2)]),(29,[]),(5,[]),(33,[(0,0,1),(1,5,2)]),(35,[(1,1,2)]),(32,[]),(33,[(1,1,2),(0,5,0)]),(33,[(1,0,2)]),(20,[]),(33,[(1,0,2),(0,5,1)]),(33,[(1,1,2)]),(24,[(1,1,2)]),(35,[(1,1,2),(0,5,4)]),(26,[(1,0,1),(0,4,3)]),(24,[(1,1,2),(0,4,3)]),(33,[(3,1,2)]),(24,[]),(30,[(0,0,2)]),(33,[(0,0,1),(0,5,4)]),(34,[]),(24,[(0,1,3)]),(35,[]),(30,[(1,2,3),(0,5,0)]),(11,[]),(33,[(0,0,1),(0,0,2)]),(12,[]),(17,[(0,0,1),(0,4,3)]),(30,[(0,0,2),(1,1,4)]),(17,[(0,0,1)]),(33,[(3,1,3),(1,1,2),(0,6,0)]),(33,[(1,1,4),(0,5,0)]),(33,[(0,0,1),(0,0,4)]),(33,[(0,0,4)]),(34,[(1,1,4),(0,5,0)]),(33,[(0,0,4),(0,2,4)]),(33,[(0,0,1),(3,5,3),(0,0,4)]),(33,[(3,1,3),(1,1,4),(0,6,0)]),(33,[(3,1,3),(0,0,4)]),(33,[(2,2,4),(0,0,4)]),(24,[(1,0,3)]),(30,[(1,1,4)]),(34,[(0,0,1)]),(24,[(1,0,3),(0,4,1)]),(35,[(1,0,4),(0,5,1)]),(33,[(0,0,4),(3,5,1)]),(35,[(1,0,4)]),(10,[(0,0,1)]),(30,[(1,1,4),(0,5,0)]),(28,[(0,0,1)]),(27,[]),(30,[(1,1,4),(0,5,0),(0,3,4)]),(31,[(1,1,4),(0,5,0)]),(3,[]),(22,[]),(29,[(1,1,4),(0,5,0)]),(8,[]),(34,[(2,0,1)]),(30,[(2,3,4),(1,1,4),(0,6,0)]),(30,[(0,3,4),(1,1,4)]),(31,[(1,1,4)]),(34,[(0,0,1),(3,5,3)]),(35,[(3,1,3),(1,0,4)]),(30,[(2,3,4),(1,1,4)]),(33,[(0,2,4)]),(30,[(0,3,4)]),(33,[(1,2,4)]),(30,[(1,3,4)]),(33,[(1,2,4),(0,5,0)]),(33,[(0,0,1),(3,5,3)]),(0,[]),(35,[(3,1,3)]),(33,[(0,0,1),(1,0,1)]),(33,[(2,0,1),(0,0,1)]),(34,[(3,0,1)]),(1,[]),(24,[(3,0,1)]),(35,[(3,1,3),(3,0,1)]),(35,[(3,1,3),(0,0,1)]),(15,[]),(35,[(3,0,1)]),(35,[(0,0,1)]),(24,[(3,1,2)]),(35,[(3,1,2)]),(33,[(0,0,1),(1,1,3)]),(33,[(3,0,1)]),(33,[(3,1,3),(0,0,1)]),(33,[(3,1,3)]),(14,[(3,1,3)]),(33,[(2,2,4)]),(30,[(2,3,4)]),(33,[(0,0,2)]),(33,[(0,0,2),(1,1,2)]),(30,[(0,0,3)]),(33,[(0,0,2),(1,5,1)]),(33,[(1,0,1)]),(34,[(1,1,2),(0,5,0)]),(29,[(1,1,4)]),(33,[(1,0,1),(0,5,2)]),(2,[]),(33,[(0,0,2),(0,5,4)]),(35,[(0,2,4),(1,5,1)]),(26,[(0,1,3),(1,4,0)]),(24,[(0,2,3),(1,4,1)]),(24,[(0,2,3)]),(14,[(0,0,2)]),(34,[(3,1,3)]),(34,[(0,0,2)]),(34,[(2,0,2)]),(17,[(0,0,3),(3,4,1)]),(34,[(2,2,4),(0,0,2)]),(24,[(2,2,3),(1,0,3)]),(30,[(1,1,4),(0,5,2)]),(35,[(3,2,3),(1,0,4)]),(34,[(0,0,2),(3,5,3)]),(35,[(2,2,4),(1,0,4)]),(30,[(1,2,3)]),(33,[(3,1,2),(0,0,2)]),(24,[(1,1,2),(2,4,3)]),(33,[(1,1,2),(2,5,4),(0,0,2)]),(24,[(1,2,3)]),(33,[(0,0,2),(1,2,4)]),(33,[(2,2,4),(0,0,2)]),(35,[(3,2,3)]),(33,[(0,0,2),(3,5,3)]),(33,[(0,0,2),(1,0,2)]),(33,[(2,0,2),(0,0,2)]),(30,[(3,1,2)]),(33,[(3,1,3),(1,5,0)]),(29,[(0,0,3)]),(33,[(3,1,3),(0,0,2)]),(33,[(3,0,2)]),(24,[(2,2,3)]),(35,[(2,2,4)]),(33,[(0,0,2),(2,2,4),(3,6,3)]),(35,[(2,2,4),(3,5,3)]),(33,[(0,0,4),(1,5,1)]),(33,[(3,1,3),(0,0,4),(1,6,1)]),(30,[(0,0,4),(1,5,1)]),(33,[(0,0,4),(1,1,4)]),(35,[(1,1,4)]),(33,[(1,0,1),(0,5,4)]),(24,[(1,1,3)]),(33,[(1,1,4)]),(35,[(3,1,3),(1,1,4)]),(33,[(2,1,4)]),(33,[(0,0,4),(1,5,2)]),(35,[(1,2,4)]),(33,[(1,0,2),(0,5,4)]),(30,[(0,0,4)]),(34,[(1,1,2)]),(33,[(0,0,4),(1,1,2)]),(34,[(0,2,4),(1,1,2)]),(33,[(0,0,4),(0,2,4),(1,1,2)]),(34,[(1,1,2),(2,5,0)]),(33,[(1,1,2),(2,5,4)]),(35,[(2,1,4)]),(34,[(0,2,4)]),(35,[(0,2,4)]),(34,[(3,1,3),(0,2,4)]),(33,[(3,1,3),(1,0,2),(0,6,4)]),(33,[(3,1,3),(0,0,4),(0,2,4)]),(16,[]),(35,[(2,1,4),(3,5,2)]),(26,[(2,0,3),(3,4,1)]),(24,[(2,1,3),(3,4,2)]),(24,[(2,1,3)]),(33,[(3,1,3),(2,1,4),(3,6,0)]),(33,[(2,1,4),(3,5,0)]),(29,[(0,0,4)]),(33,[(0,0,4),(3,5,2)]),(34,[(2,2,4)]),(28,[(3,3,4)]),(33,[(0,0,4),(2,2,4),(3,6,3)]),(4,[]),(23,[]),(35,[(0,2,4),(1,0,4)]),(24,[(0,2,3),(1,0,3)]),(25,[(1,0,3)]),(35,[(3,0,1),(2,5,4)]),(24,[(3,0,1),(2,4,3)]),(34,[(0,0,2),(1,5,1)]),(6,[]),(33,[(2,1,4),(0,0,4)]),(33,[(0,0,4),(1,2,4)]),(17,[(0,0,3)]),(33,[(0,0,4),(3,5,3)]),(33,[(3,1,2),(0,0,4)]),(9,[(0,0,1)]),(14,[(1,1,3)]),(29,[(1,1,4),(0,5,0),(0,3,4)]),(33,[(3,1,2),(0,0,4),(0,2,4)]),(33,[(0,0,4),(1,1,3)]),(33,[(2,2,4),(0,0,4),(1,1,3)]),(35,[(1,1,3),(1,0,4)]),(33,[(0,0,4),(0,2,4),(1,1,3)]),(33,[(3,2,3),(0,0,4),(0,2,4)]),(33,[(3,2,3),(0,0,4)]),(33,[(0,0,4),(1,1,2),(0,6,4)]),(33,[(0,0,4),(2,0,2),(3,6,4)]),(33,[(0,0,4),(0,3,4)]),(33,[(0,0,4),(1,3,4)]),(14,[(2,0,2)]),(34,[(0,1,2)]),(34,[(0,1,2),(3,5,3)]),(9,[]),(34,[(3,1,2),(0,2,4)]),(34,[(3,1,2)]),(29,[(0,3,4),(1,1,4)]),(33,[(3,1,2),(0,2,4)]),(34,[(1,1,2),(0,5,4)]),(33,[(0,1,4)]),(33,[(1,1,2),(0,5,4)]),(34,[(0,1,3)]),(34,[(1,1,3)]),(33,[(1,1,3)]),(34,[(0,2,4),(1,1,3)]),(33,[(3,1,3),(0,2,4)]),(33,[(2,2,4),(1,1,3)]),(33,[(0,2,4),(1,1,3)]),(34,[(2,2,4),(1,1,3)]),(34,[(0,1,4)]),(33,[(2,2,4),(0,1,4)]),(33,[(0,1,4),(1,5,3)]),(33,[(0,1,4),(1,1,3)]),(33,[(0,1,4),(3,5,3)]),(33,[(2,1,2),(0,5,4)]),(33,[(1,1,3),(0,5,4)]),(7,[]),(18,[]),(33,[(0,1,4),(0,2,4)]),(34,[(0,2,3)]),(34,[(0,2,3),(0,2,4)]),(33,[(3,2,3),(0,2,4)]),(33,[(3,2,3)]),(33,[(0,2,4),(1,1,2)]),(34,[(3,2,3),(0,2,4)]),(34,[(0,3,4)]),(34,[(3,1,3),(1,5,0)]),(34,[(3,2,3)]),(33,[(0,1,2)]),(35,[(0,1,2)]),(30,[(0,2,3)]),(33,[(0,1,2),(1,5,3)]),(35,[(0,1,2),(1,5,3)]),(13,[]),(33,[(0,1,2),(1,1,3)]),(30,[(3,2,3)]),(33,[(0,1,2),(3,5,3)]),(33,[(0,1,2),(0,5,4)]),(33,[(0,1,2),(1,1,2)]),(19,[]),(33,[(2,1,2),(1,1,2)]),(33,[(3,1,2),(1,1,2)]),(35,[(1,1,3)]),(33,[(3,1,2),(1,1,3)]),(17,[(0,1,2)]),(33,[(3,1,2),(0,1,2)]),(35,[(0,1,2),(3,5,3)]),(25,[]),(33,[(2,1,2),(3,1,2)]),(33,[(2,1,2),(0,1,2)]),(33,[(2,1,2)]),(33,[(3,1,3),(0,1,2)]),(33,[(1,1,2),(0,5,0),(0,5,4)]),(33,[(1,1,2),(2,5,0)]),(33,[(1,1,2),(2,5,4),(0,5,0)]),(17,[(1,1,2),(0,4,0)]),(33,[(1,1,2),(0,5,0),(1,1,3)]),(26,[(1,0,1)]),(30,[(3,0,2)]),(33,[(1,1,2),(1,1,3)]),(33,[(1,1,2),(0,5,4),(1,1,3)]),(30,[(1,2,3),(0,5,4)]),(33,[(3,1,3),(1,1,2)]),(33,[(1,1,2),(2,5,4),(1,1,3)]),(29,[(0,3,4)]),(33,[(1,1,2),(2,5,4),(0,2,4)]),(34,[(1,1,2),(2,5,4)]),(33,[(0,2,4),(1,5,1)]),(33,[(0,1,4),(1,5,2)]),(33,[(3,1,3),(1,1,2),(0,6,4)]),(33,[(2,1,4),(3,5,2)]),(35,[(3,0,1),(1,1,2)]),(35,[(1,1,2),(2,5,4)]),(30,[(1,2,3),(2,5,4)]),(35,[(1,1,2),(2,5,0)]),(24,[(1,1,2),(2,4,0)]),(33,[(1,1,2),(2,5,4),(2,5,0)]),(33,[(0,1,3)]),(35,[(0,1,3)]),(33,[(0,1,3),(1,5,2)]),(33,[(1,2,3),(0,5,1)]),(33,[(1,1,2),(0,5,3)]),(33,[(1,2,3)]),(33,[(1,1,2),(3,5,3)]),(33,[(3,1,2),(0,5,3)]),(33,[(0,1,3),(3,5,2)]),(33,[(2,1,3)]),(33,[(3,1,2),(3,5,3)]),(33,[(1,1,3),(1,1,4)]),(33,[(1,1,4),(0,5,0),(1,1,3)]),(30,[(1,2,4),(0,5,0)]),(15,[(1,1,3)]),(33,[(0,2,4),(1,5,1),(1,1,3)]),(30,[(1,2,4)]),(33,[(1,1,3),(1,5,4)]),(33,[(3,1,3),(1,1,4)]),(33,[(2,1,4),(1,1,3)]),(30,[(0,3,4),(1,5,2)]),(33,[(2,1,4),(3,5,2),(1,1,3)]),(33,[(1,1,3),(1,2,4)]),(33,[(3,1,3),(1,2,4)]),(35,[(3,0,1),(1,1,3)]),(30,[(2,2,4)]),(17,[(2,1,3)]),(17,[(2,2,3)]),(35,[(0,1,4)]),(30,[(0,2,4)]),(35,[(0,1,4),(1,5,0)]),(30,[(0,2,4),(1,5,1)]),(33,[(1,2,4),(0,5,1)]),(35,[(0,1,4),(1,5,3)]),(33,[(0,1,4),(1,1,4)]),(33,[(2,1,4),(1,1,4)]),(33,[(2,1,4),(0,2,4)]),(33,[(3,1,3),(0,1,4)]),(33,[(0,1,4),(3,5,2)]),(33,[(0,0,1),(1,5,4)]),(33,[(0,0,1),(2,5,4)]),(15,[(3,1,3)]),(33,[(1,1,4),(0,5,2)]),(33,[(0,1,2),(1,5,4)]),(33,[(3,1,2),(2,5,4)]),(33,[(0,1,2),(2,5,4)]),(33,[(3,1,3),(0,5,4)]),(33,[(3,1,4)]),(33,[(0,2,3)]),(35,[(0,2,3)]),(33,[(0,2,3),(1,5,1)]),(33,[(1,1,3),(0,5,2)]),(33,[(0,2,3),(0,2,4)]),(33,[(1,3,4),(0,5,2)]),(33,[(2,2,3)]),(35,[(0,2,4),(1,5,0)]),(30,[(0,3,4),(1,5,1)]),(33,[(0,2,4),(3,5,1)]),(33,[(0,2,4),(1,2,4)]),(33,[(3,2,4),(0,2,4)]),(33,[(3,1,3),(2,1,4),(3,6,2)]),(30,[(2,2,4),(3,5,3)]),(33,[(0,0,2),(1,5,4)]),(33,[(0,0,2),(2,5,4)]),(33,[(3,1,3),(1,2,4),(0,6,0)]),(33,[(3,1,2),(1,5,4)]),(33,[(1,2,4),(2,5,1)]),(33,[(3,2,4)]),(33,[(0,3,4)]),(35,[(0,3,4)]),(33,[(0,3,4),(1,5,1)]),(33,[(1,1,4),(0,5,3)]),(33,[(3,1,3),(2,5,4)]),(33,[(0,3,4),(1,5,2)]),(33,[(1,2,4),(0,5,3)]),(33,[(1,2,3),(0,5,4)]),(33,[(3,2,3),(2,5,4)]),(33,[(0,3,4),(3,5,1)]),(33,[(2,1,4),(3,5,3)]),(33,[(0,3,4),(3,5,2)]),(33,[(2,2,4),(3,5,3)]),(33,[(2,0,1)]),(33,[(2,0,1),(3,1,3)]),(33,[(3,1,3),(1,0,1)]),(29,[(3,1,2)]),(30,[(3,1,2),(3,0,2)]),(33,[(3,1,2),(3,1,3)]),(35,[(3,1,2),(1,5,0)]),(33,[(2,1,2),(3,1,3)]),(33,[(2,1,2),(3,5,3)]),(33,[(1,2,3),(2,5,1)]),(33,[(3,1,3),(1,5,2)]),(35,[(3,1,3),(1,5,0)]),(33,[(2,1,4),(3,1,3)]),(33,[(3,1,3),(3,1,4)]),(33,[(3,1,3),(1,5,4)]),(33,[(1,1,2),(1,5,4)]),(33,[(2,1,4),(3,1,4)]),(35,[(2,1,4),(3,5,3)]),(33,[(2,0,2)]),(33,[(1,1,3),(2,5,2)]),(33,[(3,2,3),(1,5,1)]),(33,[(2,2,4),(3,2,4)]),(33,[(2,2,4),(1,2,4)])]
def banks : Array ZP := (recipes.map (ZR true cuts)).toArray
set_option maxRecDepth 50000 in
theorem banks_sound : ∀ c ∈ banks, ZbY true axes target c := by
  intro c hc
  apply ZB (C := recipes) cert (by decide +kernel) c
  exact List.mem_toArray.mp hc
def sizes : PaidPack.Sizes := (8,9,9,9,6)
def level3 : List Zh := []
theorem ok3 : Zc rawTarget level3 := ZdO rawTarget
def b4_0 : List PaidPack.RowData := [(0,0x1806041117,0x15cac552a020a652,0,0,0),(0,0x60a023238,0x3da5c30c82b3f4cc92,0,0,0),(0,0x1806045817,0x50959186429820bd08,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_0 : Zc rawTarget (b4_0.map (PaidPack.root sizes words 4)) := by
  exact PaidPack.batch (prev := level3.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok3) b4_0 (by decide +kernel)
def b4_1 : List PaidPack.RowData := [(0,0x60a5b2938,0x3d888065d5118e1a08,0,0,0),(0,0x60a283238,0x3da89900833159fb0b,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_1 : Zc rawTarget (b4_1.map (PaidPack.root sizes words 4)) := by
  exact PaidPack.batch (prev := level3.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok3) b4_1 (by decide +kernel)
def level4 : List Zh := (b4_0.map (PaidPack.root sizes words 4)) ++ (b4_1.map (PaidPack.root sizes words 4))
theorem ok4 : Zc rawTarget level4 := Za hb4_0 (hb4_1)
def b5_0 : List PaidPack.RowData := [(0,0x70604111712,0xc2602f978ba5c2d968b258,0,1,1),(1,0x1806041119,0x299a4cc55041a0c464,0,1,1),(0,0x60a04021712,0x3da5d2c664a954ca054a1492692,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_0 : Zc rawTarget (b5_0.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_0 (by decide +kernel)
def b5_1 : List PaidPack.RowData := [(0,0x180605040217,0x174ae972f26812184a85cb292,0,1,1),(1,0x706051432,0x2c0b45930174c662,0,0,0),(1,0x706051433,0x22599e410b02b15cc862,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_1 : Zc rawTarget (b5_1.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_1 (by decide +kernel)
def b5_2 : List PaidPack.RowData := [(0,0x70604112938,0x328c2c92db20a49363b198a58,0,0,0),(1,0x60a044d4c,0x1e6201980de464,0,0,0),(1,0x706050f32,0x58008aa3d319885856,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_2 : Zc rawTarget (b5_2.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_2 (by decide +kernel)
def b5_3 : List PaidPack.RowData := [(1,0x6370a0232,0x7ebf924c811064c662,0,2,1),(0,0x60a04022938,0xf6a27f86190662924d8a92,0,2,1),(1,0x6370a3302,0x3f41100310885abf,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_3 : Zc rawTarget (b5_3.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_3 (by decide +kernel)
def b5_4 : List PaidPack.RowData := [(0,0x70605023238,0xf65d013d030ca048884c9b,0,2,1),(1,0x656050402,0x2249150c8630ba54ca62,0,0,0),(0,0x70604581712,0xc2602f974bc5c2d96a1258,0,3,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_4 : Zc rawTarget (b5_4.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_4 (by decide +kernel)
def b5_5 : List PaidPack.RowData := [(1,0x1806045819,0x299a6148c34020c464,0,3,1),(0,0x60a04281712,0xf6a200995190886bc2190b,0,0,0),(0,0x180605042817,0xbaa110005344251192130b,0,3,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_5 : Zc rawTarget (b5_5.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_5 (by decide +kernel)
def b5_6 : List PaidPack.RowData := [(1,0x6370a5b29,0x2200b221e5d319917e62,0,4,1),(1,0x6370a285c,0x1003e888c408019ed7e64,0,0,0),(1,0x60a5b2838,0x80289967b009f40664,0,4,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_6 : Zc rawTarget (b5_6.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_6 (by decide +kernel)
def b5_7 : List PaidPack.RowData := [(0,0x706055b2938,0x7b2e9884510631fd9658,0,4,1),(1,0x75e055d29,0x64bce1e6931c10c862,0,0,0),(1,0x75e05285f,0xb711454109d019a4c464,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_7 : Zc rawTarget (b5_7.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_7 (by decide +kernel)
def b5_8 : List PaidPack.RowData := [(1,0x706055d32,0x2c0b50930174c662,0,0,0),(1,0x706055d33,0x228bc5810b02b284c862,0,0,0),(1,0x7055d2822,0x3681ab0312841064,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_8 : Zc rawTarget (b5_8.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_8 (by decide +kernel)
def b5_9 : List PaidPack.RowData := [(1,0x706055d54,0x1119518642e98d6062,0,0,0),(1,0x760055d29,0x64a861f0431974c862,0,0,0),(1,0x76005285f,0x1195bc5410b001a84c464,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_9 : Zc rawTarget (b5_9.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_9 (by decide +kernel)
def b5_10 : List PaidPack.RowData := [(1,0x7055d2861,0x6d2de1c0858284c464,0,0,0),(0,0x70604582938,0x65185925b63880c45d2131a1e58,0,0,0),(1,0x705042862,0x46d6a0d349891864,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_10 : Zc rawTarget (b5_10.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_10 (by decide +kernel)
def b5_11 : List PaidPack.RowData := [(1,0x185e042858,0x1a118a131c10c464,0,0,0),(1,0x705046528,0x36a3f1e019a41064,0,0,0),(1,0x706055532,0x58425187d30174c662,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_11 : Zc rawTarget (b5_11.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_11 (by decide +kernel)
def b5_12 : List PaidPack.RowData := [(1,0x76e050454,0x11935994c9274e98c8a62,0,0,0),(1,0x75e050454,0x1a61e2231974c862,0,0,0),(1,0x75e055523,0x35a741069509884464,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_12 : Zc rawTarget (b5_12.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_12 (by decide +kernel)
def b5_13 : List PaidPack.RowData := [(1,0x706055432,0x19444452b174c662,0,0,0),(1,0x5e370a0429,0x1a0450831974c862,0,0,0),(1,0x5e370a2823,0x3ea860868019884464,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_13 : Zc rawTarget (b5_13.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_13 (by decide +kernel)
def b5_14 : List PaidPack.RowData := [(1,0x5e0a042838,0x1293da8a0908319a04464,0,0,0),(1,0x6370a2832,0xfd1142d910f32400c662,0,5,1),(0,0x60a04282938,0xf65d51080066287a64c608,0,0x805,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_14 : Zc rawTarget (b5_14.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_14 (by decide +kernel)
def b5_15 : List PaidPack.RowData := [(1,0x6370a2932,0x80088acc887974c662,0,0,0),(1,0x6370a3328,0x3f411001118806bf,0,0,0),(1,0x66f0a0428,0x3ea89350f040880664,0xc8,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_15 : Zc rawTarget (b5_15.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_15 (by decide +kernel)
def b5_16 : List PaidPack.RowData := [(0,0x70605283238,0x101ec646084b29e10e,0,5,1),(1,0x5e0a042841,0x89430f01988d064,0,0,0),(1,0x5e0a440428,0x1ec41043418c4464,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_16 : Zc rawTarget (b5_16.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_16 (by decide +kernel)
def b5_17 : List PaidPack.RowData := [(1,0x6760a0429,0x400450f2e98cc862,0,0,0),(1,0x6760a2823,0x26440082e80c4464,0xc8,0,1),(1,0x60a042877,0x3d88a1e08512640664,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_17 : Zc rawTarget (b5_17.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_17 (by decide +kernel)
def b5_18 : List PaidPack.RowData := [(1,0x70605047b,0x19444452e98cc862,0,0,0),(1,0x6050a047b,0x174ca222298cc862,0,0,0),(1,0x60a047c12,0x9985230f67d318881064,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_18 : Zc rawTarget (b5_18.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_18 (by decide +kernel)
def b5_19 : List PaidPack.RowData := [(1,0x6050a0482,0x1ec445e31990fa56,0,0,0),(1,0x6050a0483,0x272787d11158c664,0,0,0),(1,0x656050428,0x1042cc89e31804ca62,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_19 : Zc rawTarget (b5_19.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_19 (by decide +kernel)
def b5_20 : List PaidPack.RowData := [(1,0x656050429,0x2108a10632e804ca62,0,0,0),(1,0xa04282241,0x683ec5e080801a844064,0,0,0),(1,0x60a860428,0x8a14203d9a00264,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_20 : Zc rawTarget (b5_20.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_20 (by decide +kernel)
def b5_21 : List PaidPack.RowData := [(1,0x793050454,0x11935994c8214e98c5948,0,0,0),(1,0x5e0a3a0241,0x8a9e680443cae6c,0,0,0),(1,0x5e0a443a02,0x1ec460534020446c,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_21 : Zc rawTarget (b5_21.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_21 (by decide +kernel)
def b5_22 : List PaidPack.RowData := [(1,0x60a863a02,0x5336d60466802820446c,0,0,0),(1,0x75eb0030f,0x6007e22bf814110f,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_22 : Zc rawTarget (b5_22.map (PaidPack.root sizes words 5)) := by
  exact PaidPack.batch (prev := level4.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok4) b5_22 (by decide +kernel)
def level5 : List Zh := (b5_0.map (PaidPack.root sizes words 5)) ++ ((b5_1.map (PaidPack.root sizes words 5)) ++ ((b5_2.map (PaidPack.root sizes words 5)) ++ ((b5_3.map (PaidPack.root sizes words 5)) ++ ((b5_4.map (PaidPack.root sizes words 5)) ++ ((b5_5.map (PaidPack.root sizes words 5)) ++ ((b5_6.map (PaidPack.root sizes words 5)) ++ ((b5_7.map (PaidPack.root sizes words 5)) ++ ((b5_8.map (PaidPack.root sizes words 5)) ++ ((b5_9.map (PaidPack.root sizes words 5)) ++ ((b5_10.map (PaidPack.root sizes words 5)) ++ ((b5_11.map (PaidPack.root sizes words 5)) ++ ((b5_12.map (PaidPack.root sizes words 5)) ++ ((b5_13.map (PaidPack.root sizes words 5)) ++ ((b5_14.map (PaidPack.root sizes words 5)) ++ ((b5_15.map (PaidPack.root sizes words 5)) ++ ((b5_16.map (PaidPack.root sizes words 5)) ++ ((b5_17.map (PaidPack.root sizes words 5)) ++ ((b5_18.map (PaidPack.root sizes words 5)) ++ ((b5_19.map (PaidPack.root sizes words 5)) ++ ((b5_20.map (PaidPack.root sizes words 5)) ++ ((b5_21.map (PaidPack.root sizes words 5)) ++ (b5_22.map (PaidPack.root sizes words 5)))))))))))))))))))))))
theorem ok5 : Zc rawTarget level5 := Za hb5_0 (Za hb5_1 (Za hb5_2 (Za hb5_3 (Za hb5_4 (Za hb5_5 (Za hb5_6 (Za hb5_7 (Za hb5_8 (Za hb5_9 (Za hb5_10 (Za hb5_11 (Za hb5_12 (Za hb5_13 (Za hb5_14 (Za hb5_15 (Za hb5_16 (Za hb5_17 (Za hb5_18 (Za hb5_19 (Za hb5_20 (Za hb5_21 (hb5_22))))))))))))))))))))))
def b6_0 : List PaidPack.RowData := [(1,0x70605041117,0x6016194444532174c662,0x25,1,0x81),(1,0x7060504190e,0x5e6733114c463041084464,0,0,0),(1,0x70604111912,0x612e990d4081a908c60c,0,0x202,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_0 : Zc rawTarget (b6_0.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_0 (by decide +kernel)
def b6_1 : List PaidPack.RowData := [(1,0x1a1806041113,0xa66936934186c3403c1005,0,2,1),(1,0x71f05040315,0xf43a16190427905128f005,0,0,0),(1,0x70605042417,0x17422223f9941a45320bcc662,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_1 : Zc rawTarget (b6_1.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_1 (by decide +kernel)
def b6_2 : List PaidPack.RowData := [(1,0x6050a040217,0x652a92329902e5d110d4c662,0,3,1),(1,0x60a04021912,0x21264f6982aa50ba2d110241005,0,3,1),(0,0x7060504021712,0x1ec1c110615444523f815269b,0,0xc0204,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_2 : Zc rawTarget (b6_2.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_2 (by decide +kernel)
def b6_3 : List PaidPack.RowData := [(1,0x180605040219,0xba0949270a622060d41005,0,0x802,0x81),(1,0x6050a042815,0x4200a30c87d4f0800605,0x7e3e,0,0x81),(1,0x6050a041329,0x2e98c8462229ec3222,0x7a13,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_3 : Zc rawTarget (b6_3.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_3 (by decide +kernel)
def b6_4 : List PaidPack.RowData := [(1,0x60a04281312,0x84993d88118084f0880605,0x7a3e,0,0x81),(1,0x70504281d,0x4e8c8c45d500888a0d101a53e64,0x7e41,0,0x81),(1,0x180605042813,0x13c200ba644469511140605,0x44,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_4 : Zc rawTarget (b6_4.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_4 (by decide +kernel)
def b6_5 : List PaidPack.RowData := [(1,0x70605140429,0xb249889622f2e98cc862,0x3a,5,0x42),(1,0x70605142823,0x568bd681c50834c464,0,6,1),(1,0x70605042831,0x5d110205e592100cc464,0x41,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_5 : Zc rawTarget (b6_5.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_5 (by decide +kernel)
def b6_6 : List PaidPack.RowData := [(1,0x70605040234,0x12611272d8ba17228b4126c,0,0,0),(1,0x70504033902,0xaf2f8b874c4018b01e05,0,0,0),(1,0x70637041129,0x329265b0b8b190cb32174c662,0x3c,7,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_6 : Zc rawTarget (b6_6.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_6 (by decide +kernel)
def b6_7 : List PaidPack.RowData := [(1,0x70637281123,0x1945d160205e625f8354264,0,0,0),(1,0x70604281138,0x2ed64612e880102f1aa780664,0xe63c,7,0x3081),(1,0x705042820,0x50274d2663d988ba22019f40264,0x3e,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_7 : Zc rawTarget (b6_7.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_7 (by decide +kernel)
def b6_8 : List PaidPack.RowData := [(1,0x70605041132,0x65174c41707108c656,0x77,5,0x42),(1,0x70605043311,0xca2e9901062359a4ac17,0x77,6,0x42),(1,0x70504281122,0xea5d2a85c586206820d264,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_8 : Zc rawTarget (b6_8.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_8 (by decide +kernel)
def b6_9 : List PaidPack.RowData := [(1,0x1806042811,0xa2318b13266311a40203342781017,0x1ccf278,2,0xc2103081),(1,0x705043a0220,0x880c984da300a6904274c46c,0,0,0),(1,0x1806043a0211,0xa66936864aa6836020c405,0,2,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_9 : Zc rawTarget (b6_9.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_9 (by decide +kernel)
def b6_10 : List PaidPack.RowData := [(1,0x70504403f02,0x1bcdd02821b8db2b8b42e5f,0,0,0),(1,0x70504423f02,0x728b1c81a71820be05,0,0,0),(1,0x70526250222,0x20740d758b01e05,0x93,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_10 : Zc rawTarget (b6_10.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_10 (by decide +kernel)
def b6_11 : List PaidPack.RowData := [(1,0x1a0705260222,0x5c10eb069f4126c,0x93,0,1),(1,0x6370a034b02,0xf5f8201212170885a19,0,0,0),(1,0x60a04034d02,0x170840c3310129e805,0,8,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_11 : Zc rawTarget (b6_11.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_11 (by decide +kernel)
def b6_12 : List PaidPack.RowData := [(1,0x70605044d4c,0x40020ba5f1980cc064,0xa4,8,0x81),(1,0x70504242d22,0x126dd068a4be5d3e8b41264,0xb1,0,1),(1,0x70403520222,0x2bd16e6622d810292f8481e05,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_12 : Zc rawTarget (b6_12.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_12 (by decide +kernel)
def b6_13 : List PaidPack.RowData := [(1,0x70605040254,0x498445ab6321142e2f2e98c5862,0,0,0),(1,0x70605042810,0xba11461908462018bc1005,0x41,0,1),(1,0x70605040f29,0x12665321145e172e98c5862,0x3a,9,0x42)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_13 : Zc rawTarget (b6_13.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_13 (by decide +kernel)
def b6_14 : List PaidPack.RowData := [(1,0x6370a040229,0x24d84d049190fa052e898c662,0,0x160a,0x81),(1,0x6370a022823,0xf6a171b0010202e9885abf,0,0xc,1),(1,0x60a04022838,0x264baa231020fa203d8980605,0,0xb,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_14 : Zc rawTarget (b6_14.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_14 (by decide +kernel)
def b6_15 : List PaidPack.RowData := [(1,0x70637050232,0x194b72b808c8bb22974c695,0,0x341409,0x3081),(0,0x7060504022938,0xbc1a5e3d988ca4e630992692,0,0x2c0e0d,0x3081),(1,0x70637053302,0x328bb022286602222ba541a2c,0,0xc,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_15 : Zc rawTarget (b6_15.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_15 (by decide +kernel)
def b6_16 : List PaidPack.RowData := [(1,0x6050a040232,0x694905cba6211064c695,0,0x140e,0x81),(1,0x6050a043302,0x348552a222e8b4c405,0,0xc,1),(1,0x50a04022822,0xf66982188ba7d018b04005,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_16 : Zc rawTarget (b6_16.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_16 (by decide +kernel)
def b6_17 : List PaidPack.RowData := [(1,0x70605045817,0x6084994444532174c662,0x25,0xf,0x81),(1,0x70605041959,0x5e6733114c463110208464,0,0,0),(1,0x70604581912,0xc25d33189186321020d464,0,0x1e10,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_17 : Zc rawTarget (b6_17.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_17 (by decide +kernel)
def b6_18 : List PaidPack.RowData := [(1,0x6050a042817,0x10a120185a30c87d11174c662,0x7e3e,0x11,0x3081),(1,0x6050a041929,0x2ec20c8421118c8a62,0x7a13,0,0x81),(1,0x60a04281912,0x21264f62085a321a2204420ba63,0x7a3e,0x11,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_18 : Zc rawTarget (b6_18.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_18 (by decide +kernel)
def b6_19 : List PaidPack.RowData := [(1,0x70504285a,0x4e8c8c45d500888a0d101a53e64,0x7e25,0,0x81),(0,0x7060504281712,0xf611462d445083f991e10e,0,0x441e12,0x3081),(1,0x180605042819,0x10910264ba2246288d203,0x44,0x2410,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_19 : Zc rawTarget (b6_19.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_19 (by decide +kernel)
def b6_20 : List PaidPack.RowData := [(2,0x6370a5b28,0x32d99003e988c803,0,0x542813,0x3081),(1,0x70637055b29,0xf62232a3222bf31990ba01,0xbf,0x2c13,0x3081),(1,0x7063705285c,0x1c223f98cba015d8348a64,0,0x14,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_20 : Zc rawTarget (b6_20.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_20 (by decide +kernel)
def b6_21 : List PaidPack.RowData := [(1,0x706055b2838,0x10965880f61122a780664,0,0x2c15,0x81),(1,0x6050a5b0429,0x5d1108006420098cc862,0,0x13,1),(1,0x6050a04285c,0x8a13043118c105d2100c4064,0,0x14,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_21 : Zc rawTarget (b6_21.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_21 (by decide +kernel)
def b6_22 : List PaidPack.RowData := [(1,0x60a5b042812,0x1325d10434f601311080664,0,0,0),(1,0x1806055b0428,0x7b10434d25d4c8040664,0x3e,0,1),(2,0x75e055d28,0x40c45400d5098918b5,0,0x3017,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_22 : Zc rawTarget (b6_22.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_22 (by decide +kernel)
def b6_23 : List PaidPack.RowData := [(1,0x706055d0429,0x88842f31974c862,0x3a,0x2e19,0x10c2),(1,0x706055d2823,0x56c605e1c509881a64,0,0x361a,0x81),(1,0x7060504285f,0x2284820ba2f01908c464,0x41,0x18,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_23 : Zc rawTarget (b6_23.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_23 (by decide +kernel)
def b6_24 : List PaidPack.RowData := [(2,0x706055d55,0x44c38b08bc5919122298a22a1,0,0x1c,1),(2,0x760055d28,0x89c68f60346284c511,0,0x3c1d,0x81),(1,0x706055d2829,0x5d9741a454f004c662,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_24 : Zc rawTarget (b6_24.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_24 (by decide +kernel)
def b6_25 : List PaidPack.RowData := [(1,0x706055d29,0x3d8381ab050c24c45d31990fa01,0x3e,0x3a19,0x10c2),(1,0x706055d285f,0x713cbb321740662,0,0x783e1a,0x3081),(1,0x70637045829,0x176ca2db1c84cb32174c662,0x3c,0x20,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_25 : Zc rawTarget (b6_25.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_25 (by decide +kernel)
def b6_26 : List PaidPack.RowData := [(1,0x70637285823,0xca2e96c10625f8354264,0x40,0,1),(1,0x70604285838,0x2ed64612e96c400865a780664,0xe63c,0x20,0x3081),(1,0x75e05042859,0xf65d4ec6d6a0331230d264,0x40,0x21,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_26 : Zc rawTarget (b6_26.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_26 (by decide +kernel)
def b6_27 : List PaidPack.RowData := [(1,0x75e05045829,0xc934ad61f0431990ba62,0x3a,0x17,0x42),(1,0x75e04285812,0xc25d35c10c48101a30d264,0,0x22,1),(1,0x706052863,0x5d47a84cccc3d8893c2001990fa01,0x7c40,0,0x2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_27 : Zc rawTarget (b6_27.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_27 (by decide +kernel)
def b6_28 : List PaidPack.RowData := [(1,0x705042864,0x50274d2663d988ba22019f40264,0x3e,0,1),(1,0x70605045832,0x65174b4628e108c656,0x77,0x19,0x42),(1,0x70605043358,0x651741062321acd256,0x77,0x1a,0x42)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_28 : Zc rawTarget (b6_28.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_28 (by decide +kernel)
def b6_29 : List PaidPack.RowData := [(1,0x70504285822,0x5d6d47e406206820d264,0,0x3623,0x81),(1,0x70604285866,0x198ba01909a41064,0x73,0,1),(1,0x1806042858,0x2280cc8a231020d2664c98d3c01,0xe63e,0x4410,0x21020c2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_29 : Zc rawTarget (b6_29.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_29 (by decide +kernel)
def b6_30 : List PaidPack.RowData := [(1,0x70504286c,0x50198f69d34988ba7d1100c0264,0x3e,0,1),(1,0x70605042854,0xba113f80cc82f21114c662,0x41,0,1),(1,0x70605045529,0x2eb24c82f21114c662,0x74bf,0x24,0x2043)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_30 : Zc rawTarget (b6_30.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_30 (by decide +kernel)
def b6_31 : List PaidPack.RowData := [(2,0x76e050455,0x8191ca11863921f54262,0,0x25,1),(2,0x75e050455,0x40a80d28c35ad54262,0,0x4e26,0x81),(1,0x70605045554,0xba2f21114c662,0x3f,0x943824,0x103042)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_31 : Zc rawTarget (b6_31.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_31 (by decide +kernel)
def b6_32 : List PaidPack.RowData := [(1,0x706050454,0x7b19178c65d4e914c464359a41022,0x263f,0x4c28,0x84043),(1,0x70605045523,0x17908445e359894264,0x3f,0x27,0x81),(2,0x5e370a0428,0x4a84403341894264,0,0xac5429,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_32 : Zc rawTarget (b6_32.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_32 (by decide +kernel)
def b6_33 : List PaidPack.RowData := [(1,0x75e37050429,0x1ed190f319a4c822,0x18cc0,0x29,0x20c1),(1,0x75e37052823,0xd4e9f5708c3d8894264,0,0x5427,0x81),(1,0x75e05042838,0x12b6d080f603461a44464,0x18ec0,0x2b,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_33 : Zc rawTarget (b6_33.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_33 (by decide +kernel)
def b6_34 : List PaidPack.RowData := [(1,0x706370a0429,0x12c841ecfa226598cc862,0,0,0),(1,0x706370a2823,0x12d3e820f622312fc0664,0,0,0),(1,0x7060a042838,0x8f041f4407b1132c0664,8,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_34 : Zc rawTarget (b6_34.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_34 (by decide +kernel)
def b6_35 : List PaidPack.RowData := [(1,0x6370a042829,0x2e880070f31a657e62,0,0xb4262c,0x3081),(1,0x6370a0429,0xc45d3e99806203432cf622,0x19013,0x522e,0x84043),(1,0x6370a042823,0x132224f1880664,0x7ec9,0x2a,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_35 : Zc rawTarget (b6_35.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_35 (by decide +kernel)
def b6_36 : List PaidPack.RowData := [(1,0x6370a2823,0x993d888cc200e1f4ba6201a859664,0x4c7e3e,0x2f,0xc2044),(1,0x60a042838,0xba7d11288cc62041ecd02065a780664,0x643247c13,0x168ac2a30,0x81c6105043081),(1,0x67005042829,0x17908066231974fa01,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_36 : Zc rawTarget (b6_36.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_36 (by decide +kernel)
def b6_37 : List PaidPack.RowData := [(1,0x670050429,0x7b2e9a4bc034e988c842319f44401,0x5ac6,0,0x81),(1,0x67005042823,0x5c0bc84224f0800664,0x3f,0,1),(1,0x70637052832,0x3296ea16599518645d974c601,0,0xc45824,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_37 : Zc rawTarget (b6_37.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_37 (by decide +kernel)
def b6_38 : List PaidPack.RowData := [(0,0x7060504282938,0x5e5d06988f6426332cb12e,0,0x168802c31,0x103081),(1,0x70637052932,0x9799444455d98cba01,0,0x2e,1),(1,0x706050471,0x178bb08319913a7b349f4ac22,0x18013,0,0x1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_38 : Zc rawTarget (b6_38.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_38 (by decide +kernel)
def b6_39 : List PaidPack.RowData := [(1,0x70637053328,0x1945d3ec0a0222228354201,0x39,0x2f,0x81),(1,0x706050472,0x7b4e97a10632e9f4442f359a4ac64,0x4d803c,0,0x3081),(1,0x5e050a042829,0x2e88208033498d1862,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_39 : Zc rawTarget (b6_39.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_39 (by decide +kernel)
def b6_40 : List PaidPack.RowData := [(1,0x5e050a0429,0x1a441043da84448c01974c862,0x7ac6,0x29,0x20c1),(1,0x5e050a042823,0x14269019884464,0xab,0x5432,0x3042),(1,0x5e050a042812,0x1ee086334a304464,0xcb,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_40 : Zc rawTarget (b6_40.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_40 (by decide +kernel)
def b6_41 : List PaidPack.RowData := [(1,0x5e0a042812,0x3d97440034618cd3043108a6664,0x3187ac7,0x33,0xc2044),(1,0x75e57050429,0x6c125c2231a30d262,0xbb,0,1),(1,0x75e05042841,0x7b6d035189d509a44464,0,0x32,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_41 : Zc rawTarget (b6_41.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_41 (by decide +kernel)
def b6_42 : List PaidPack.RowData := [(1,0x75e05440428,0x9e3d8813b04019a44464,0,0x33,1),(1,0x185e05042812,0x1ed42b582230c664,0xcd,0,1),(1,0x185e050428,0x3da86088c5a80cd268510894064,0xc7,0x22,0x1042)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_42 : Zc rawTarget (b6_42.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_42 (by decide +kernel)
def b6_43 : List PaidPack.RowData := [(2,0x6760a0428,0x10521c00442087a640664,0,0xd86a34,0x3081),(1,0x70676050429,0xb250a311e2f2e98cc822,0xca,0x34,0x42),(1,0x70676052823,0x2e889702f228354264,0x41,0x35,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_43 : Zc rawTarget (b6_43.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_43 (by decide +kernel)
def b6_44 : List PaidPack.RowData := [(1,0x70605042877,0xf68c04108448f178354264,0,0x36,1),(1,0x60a78042829,0x2e88002032118c8a62,0,0,0),(1,0x60a780429,0x3e88002032e98c8a682f0881062,0x3d,0x34,0x41042)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_44 : Zc rawTarget (b6_44.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_44 (by decide +kernel)
def b6_45 : List PaidPack.RowData := [(1,0x60a78042823,0x2e0842201a784064,0xc8,0x35,0x2041),(1,0x60a042879,0x7b11080c67d2f004c4032e9a08a64,0xf59cc8,0,0xc3081041),(1,0x7067a050429,0x2e834026b348213a62,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_45 : Zc rawTarget (b6_45.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_45 (by decide +kernel)
def b6_46 : List PaidPack.RowData := [(2,0x70605047c,0x204389d4e491181534914c4b5,0,0x37,1),(1,0x7067d050429,0x3d9945e222118cc862,0x3418cbd,0,0x3081),(1,0x7067d052823,0x2f3d9f4441c2100c4064,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_46 : Zc rawTarget (b6_46.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_46 (by decide +kernel)
def b6_47 : List PaidPack.RowData := [(1,0x7060504287e,0x9e3d8885eb82100c4064,0xbd,0,1),(1,0x7067f050428,0x220185422202e914c662,0,0,0),(1,0x7067f050429,0x97880c65d3e8340262,0xd1,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_47 : Zc rawTarget (b6_47.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_47 (by decide +kernel)
def b6_48 : List PaidPack.RowData := [(1,0x7050a042822,0x6d4b4fa083d80c4464,0,0,0),(1,0x680050a0429,0x221018cc842009ec8a62,0,0,0),(1,0x6800a042812,0x1328059080067b31020c601,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_48 : Zc rawTarget (b6_48.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_48 (by decide +kernel)
def b6_49 : List PaidPack.RowData := [(1,0x6050a042881,0x2c8ba9c01988c8800098e6220,0,0,0),(2,0x6050a047c,0x71649c11199181531988fab5,0,0x7238,0x81),(1,0x67d050a0429,0x1f4c463329eccc22,0x146c6,0x3a,0x2043)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_49 : Zc rawTarget (b6_49.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_49 (by decide +kernel)
def b6_50 : List PaidPack.RowData := [(1,0x67d050a2823,0x3d9f4441c210800664,0x1463e,0,0x81),(1,0x67d0a042812,0x26564203d8880664,0x318103e,0x39,0xc4081),(1,0x6050a04287e,0x4f088f6b83e8800664,8,0x3b,0x42)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_50 : Zc rawTarget (b6_50.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_50 (by decide +kernel)
def b6_51 : List PaidPack.RowData := [(1,0x6050a042832,0x27d3d2ec2cc82221004c662,0,0x583c,0x81),(1,0x67f050a0428,0x2201988c85d009f4c620,0,0,0),(1,0x6050a042932,0x11420ac420098cba62,0x7a13,0x5c3d,0x102043)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_51 : Zc rawTarget (b6_51.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_51 (by decide +kernel)
def b6_52 : List PaidPack.RowData := [(1,0x6050a840429,0x1767e200080cca4532278c662,0,0,0),(1,0x67f050a0429,0x4bc407b3e8040662,0,0,0),(1,0x6050a043328,0x1a42a5d110040662,0x7e3e,0x2f,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_52 : Zc rawTarget (b6_52.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_52 (by decide +kernel)
def b6_53 : List PaidPack.RowData := [(1,0x685050a0428,0x1f62eb8110800664,0x7e08,0,0x81),(1,0x60a04282341,0x2e132224f0800664,0xa3,0x3e,0x81),(1,0x60a042841,0x4c9ec400866284cc012e8880662,0x320103e,0x32,0x4043081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_53 : Zc rawTarget (b6_53.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_53 (by decide +kernel)
def b6_54 : List PaidPack.RowData := [(1,0x50a04282322,0x5c1a4451701a844064,0x3f,0x3e,0x42),(1,0x50a042822,0x5c1ec406931174fa03112813e64,0x1903f,0,0x1081),(1,0x60a440428,0x2e888cc203d9a0106200a780664,0x320103e,0x33,0xc2101)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_54 : Zc rawTarget (b6_54.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_54 (by decide +kernel)
def b6_55 : List PaidPack.RowData := [(1,0x60a042866,0x1ecfa2231174cc01100228064,0x3207ac6,0x3f,0x3082044),(1,0x78706050429,0x6d191422f11108c662,0xca,0,1),(1,0x78706052823,0x5099084b8178880662,0x41,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_55 : Zc rawTarget (b6_55.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_55 (by decide +kernel)
def b6_56 : List PaidPack.RowData := [(1,0x70605042888,0x1b40d110214264179080662,0,0,0),(1,0x68b05042829,0x2e880020321114c662,0,0,0),(1,0x7068d0429,0x3d974d20d4eb1cc51f21004c622,0x8013,0,0x1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_56 : Zc rawTarget (b6_56.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_56 (by decide +kernel)
def b6_57 : List PaidPack.RowData := [(1,0x68b050429,0x5d3488002033d8c8cc2221114c662,0x5d0b57613,0,0x2103081),(1,0x706048e28,0x7b4e998062231174642f069a40264,0x1007c39,0,0x3081),(1,0x705048f28,0x274c4a02e9f4442f069a40264,0x7e41,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_57 : Zc rawTarget (b6_57.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_57 (by decide +kernel)
def b6_58 : List PaidPack.RowData := [(1,0x70504282241,0xf6da4e9a4fa32068894264,0,0x3e,1),(1,0x70504289022,0x1a7d1123e08699880d6a62,0,0,0),(1,0x706050491,0x17a165d4e8896e62349f4ac64,0x3f3baf8823c,0,0x144103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_58 : Zc rawTarget (b6_58.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_58 (by decide +kernel)
def b6_59 : List PaidPack.RowData := [(1,0x705049122,0x1753b0ba31f444b7321a68a62,0x1087e77,0,0x20c3081),(1,0x70605860428,0x1409e11490407b4e804d264,0,0x3f,1),(2,0x793050455,0x409d5c4630b9a6902c,0,0x40,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_59 : Zc rawTarget (b6_59.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_59 (by decide +kernel)
def b6_60 : List PaidPack.RowData := [(1,0x1a0793050410,0x7a438e89e893185c5862,0,0,0),(1,0x70605040f54,0x12665321142e2f2e98c5862,0,0x8009,0x81),(1,0x70605045510,0xbcbb4b749908a62319081005,0x3f,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_60 : Zc rawTarget (b6_60.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_60 (by decide +kernel)
def b6_61 : List PaidPack.RowData := [(1,0x1a075e050410,0xa6088c68c34814be62,0,0,0),(1,0x1a075e050f23,0x14d0b820c49e4e98caa3a,0,0x27,1),(1,0x70605043a10,0x296e946190842f1d174c662,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_61 : Zc rawTarget (b6_61.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_61 (by decide +kernel)
def b6_62 : List PaidPack.RowData := [(1,0x70605040f3b,0x1ee89328bc8a173595cc46c,0,0,0),(1,0x1a5e370a0223,0x286080fa7b00d009110b40a6c,0,0x2a,1),(1,0x1a5e0a040238,0x1ed450438b08d02d118880a6c,0,0x2b,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_62 : Zc rawTarget (b6_62.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_62 (by decide +kernel)
def b6_63 : List PaidPack.RowData := [(1,0x75e94050223,0x1b49d11020aa0d312847417,0,0x27,1),(1,0x75e05040295,0x1b421a9190f62d461a4126c,0,0,0),(1,0x6370a04023b,0x7d11b20c4052e8885a6c,0xd8,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_63 : Zc rawTarget (b6_63.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_63 (by decide +kernel)
def b6_64 : List PaidPack.RowData := [(1,0x6370a3a0223,0x1327d4c020c4bf2e8b44406,0,0,0),(1,0x60a043a0238,0xf6224b94810264c8645a6c,0xd8,0,1),(1,0x6700504023b,0x9c95328206a171e8b4126c,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_64 : Zc rawTarget (b6_64.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_64 (by decide +kernel)
def b6_65 : List PaidPack.RowData := [(1,0x1a066f0a0402,0xabb08d87d110980605,0xda,0x30,0x42),(1,0x5e050a04023b,0x158168161e692b988446c,0xa9,0,1),(1,0x5e050a3a0223,0x15816d6410691115cc43a,0,0x41,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_65 : Zc rawTarget (b6_65.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_65 (by decide +kernel)
def b6_66 : List PaidPack.RowData := [(1,0x5e0a043a0212,0x7b3418cab5234814446c,0,0x42,1),(1,0x75e053a0241,0x1b45fa68b13a0834888ae3a,0,0x41,1),(1,0x75e05443a02,0x7b4608d3a05041a4446c,0,0x42,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_66 : Zc rawTarget (b6_66.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_66 (by decide +kernel)
def b6_67 : List PaidPack.RowData := [(1,0x185e05043a02,0xd0222b82474690ba312e6c,0,0,0),(1,0x1a5e0a040241,0xa1aec784668110b4d805,0,0x8232,0x81),(1,0x1a5e0a440402,0x3dc10d009110b4d805,0,0x8433,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_67 : Zc rawTarget (b6_67.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_67 (by decide +kernel)
def b6_68 : List PaidPack.RowData := [(1,0x70605043a96,0x296e946190842f1d174c662,0,0,0),(1,0x7060504973b,0x1ee89328bc8a173595cc46c,0,0,0),(1,0x6980a04023b,0xfa19328206b591e9885a6c,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_68 : Zc rawTarget (b6_68.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_68 (by decide +kernel)
def b6_69 : List PaidPack.RowData := [(1,0x60a043a0299,0x2652e192a820f696048885a6c,0,0,0),(1,0x9a050a04023b,0x5602e652e8d5302d31020446c,0,0,0),(1,0x9a0a043a0212,0xf6682a820d2980498c446c,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_69 : Zc rawTarget (b6_69.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_69 (by decide +kernel)
def b6_70 : List PaidPack.RowData := [(1,0x189a05043a02,0x44091d1545a574c1a0106c,0,0,0),(1,0x60a7804023b,0x4ab207a4516814126c,0,0,0),(1,0x60a043a0279,0x3d94c4435259b53009041a00a6c,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_70 : Zc rawTarget (b6_70.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_70 (by decide +kernel)
def b6_71 : List PaidPack.RowData := [(1,0x7067d05023b,0x224e4dd882e65228b4126c,0,0,0),(1,0x69b0a040212,0x26500b225954f6090c8205a6c,0,0x39,1),(1,0x6050a04029c,0x402c87a9c0ca548a17048b4106c,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_71 : Zc rawTarget (b6_71.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_71 (by decide +kernel)
def b6_72 : List PaidPack.RowData := [(1,0x67d050a023b,0x2c8194ad88ca450b8245a6c,0,0,0),(1,0x67d0a3a0212,0x9959024107b110645a6c,0,0,0),(1,0x60a043a029d,0x964c26444351e8245a6c,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_72 : Zc rawTarget (b6_72.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_72 (by decide +kernel)
def b6_73 : List PaidPack.RowData := [(1,0x50a043a029e,0x69113a6b23d228b4126c,0,0,0),(1,0x69f050a0402,0x166194a85cca221a8245a6c,0,0,0),(1,0x60a04023b9d,0x95328206a051e8245a6c,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_73 : Zc rawTarget (b6_73.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_73 (by decide +kernel)
def b6_74 : List PaidPack.RowData := [(1,0x50a04023b9e,0x3e9947a05228b4126c,0,0,0),(1,0x60a043a0241,0x2653022ab0f45a6c,0,0x41,1),(1,0x50a043a0222,0x69acb02b422168f4126c,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_74 : Zc rawTarget (b6_74.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_74 (by decide +kernel)
def b6_75 : List PaidPack.RowData := [(1,0x60aa0043a02,0x6804954107b0c8885a6c,0,0,0),(1,0x60a44043a02,0x34024107b0c8885a6c,0,0x42,1),(1,0x60a043a0266,0x1329c1108c0c1934014106c,0,0x43,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_75 : Zc rawTarget (b6_75.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_75 (by decide +kernel)
def b6_76 : List PaidPack.RowData := [(1,0x7870605023b,0x59a55b6925b02022450b95c126c,0,0,0),(1,0x70605863a02,0x16d3889749553a05041a4446c,0,0x43,1),(1,0x1a06760a0223,0xc10413c3209168884c06,0xda,0x35,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_76 : Zc rawTarget (b6_76.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_76 (by decide +kernel)
def b6_77 : List PaidPack.RowData := [(1,0x1a060a040277,0xf62251308106c4c8980605,0,0x36,1),(1,0x706050402a1,0x11598dc9cdb2a2d810172b914126c,0,0,0),(1,0x1a07060504a3,0x52c974c2521c9e3a02914c662,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_77 : Zc rawTarget (b6_77.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_77 (by decide +kernel)
def b6_78 : List PaidPack.RowData := [(1,0x1a06050a04a3,0x14c31a1c8a063d8141022,0,0,0),(1,0x1a060a04a412,0x4ca00966d27134f67d251b01005,0,0x39,1),(1,0x1a0a04022241,0xd10407b000a084f00c126c,0,0x3e,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_78 : Zc rawTarget (b6_78.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_78 (by decide +kernel)
def b6_79 : List PaidPack.RowData := [(1,0x1a060a860402,0x88020934018f605,0,0x863f,0x81),(1,0x70504a522,0x1404f4e88864625aaded2699ccc41e5f,0xfc90f8,0,0x3081),(1,0x75e05030f6d,0xa4342c040882f0f3d8287405,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_79 : Zc rawTarget (b6_79.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_79 (by decide +kernel)
def b6_80 : List PaidPack.RowData := [(1,0x75e6b030f12,0x41148e82e210d020be05,0,0,0),(1,0x75e050302a9,0xf61a050e95e39090882f0f,0,0,0),(1,0x7066f04030f,0xa80d7a4c08cde21600a41c05,0x13,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_80 : Zc rawTarget (b6_80.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_80 (by decide +kernel)
def b6_81 : List PaidPack.RowData := [(1,0x3c060a04030f,0x1501af4986708c162114b001c05,0,0,0),(1,0x7060504aead,0x5d2b1941c9d32114c662,0,0,0),(1,0xb1075e05030f,0x13abda6820fa0a1103c7417,0,0x44,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_81 : Zc rawTarget (b6_81.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_81 (by decide +kernel)
def b6_82 : List PaidPack.RowData := [(1,0x706b5040310,0x5884243f229281e05,0,0,0),(1,0x706b004030f,0x543f032601402148201c05,0,0x44,1),(1,0x75e37b00302,0x1b5800508a080d11dfc7e05,0,0x44,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_82 : Zc rawTarget (b6_82.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_82 (by decide +kernel)
def b6_83 : List PaidPack.RowData := [(1,0x6706f040302,0x184c031482c0423698801c05,0,0,0),(1,0x3c060a0403b7,0x38557e84084520605929e405,0,0,0),(1,0x6700504bab9,0x17908066231974fa01,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_83 : Zc rawTarget (b6_83.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_83 (by decide +kernel)
def b6_84 : List PaidPack.RowData := [(1,0x6700504b9,0x7b2e9a4bc034e988c842319f44401,0x14ec6,0,0x81),(1,0x6700504ba23,0x5c0bc84224f0800664,0x3f,0,1),(1,0xc9050a040302,0x179041d300e42001820be05,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_84 : Zc rawTarget (b6_84.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_84 (by decide +kernel)
def b6_85 : List PaidPack.RowData := [(1,0x706b60504a3,0x258849e22229281e05,0,0,0),(1,0x7d2050403a6,0x35c3a5b0235a5f520b01e05,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_85 : Zc rawTarget (b6_85.map (PaidPack.root sizes words 6)) := by
  exact PaidPack.batch (prev := level5.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok5) b6_85 (by decide +kernel)
def level6 : List Zh := (b6_0.map (PaidPack.root sizes words 6)) ++ ((b6_1.map (PaidPack.root sizes words 6)) ++ ((b6_2.map (PaidPack.root sizes words 6)) ++ ((b6_3.map (PaidPack.root sizes words 6)) ++ ((b6_4.map (PaidPack.root sizes words 6)) ++ ((b6_5.map (PaidPack.root sizes words 6)) ++ ((b6_6.map (PaidPack.root sizes words 6)) ++ ((b6_7.map (PaidPack.root sizes words 6)) ++ ((b6_8.map (PaidPack.root sizes words 6)) ++ ((b6_9.map (PaidPack.root sizes words 6)) ++ ((b6_10.map (PaidPack.root sizes words 6)) ++ ((b6_11.map (PaidPack.root sizes words 6)) ++ ((b6_12.map (PaidPack.root sizes words 6)) ++ ((b6_13.map (PaidPack.root sizes words 6)) ++ ((b6_14.map (PaidPack.root sizes words 6)) ++ ((b6_15.map (PaidPack.root sizes words 6)) ++ ((b6_16.map (PaidPack.root sizes words 6)) ++ ((b6_17.map (PaidPack.root sizes words 6)) ++ ((b6_18.map (PaidPack.root sizes words 6)) ++ ((b6_19.map (PaidPack.root sizes words 6)) ++ ((b6_20.map (PaidPack.root sizes words 6)) ++ ((b6_21.map (PaidPack.root sizes words 6)) ++ ((b6_22.map (PaidPack.root sizes words 6)) ++ ((b6_23.map (PaidPack.root sizes words 6)) ++ ((b6_24.map (PaidPack.root sizes words 6)) ++ ((b6_25.map (PaidPack.root sizes words 6)) ++ ((b6_26.map (PaidPack.root sizes words 6)) ++ ((b6_27.map (PaidPack.root sizes words 6)) ++ ((b6_28.map (PaidPack.root sizes words 6)) ++ ((b6_29.map (PaidPack.root sizes words 6)) ++ ((b6_30.map (PaidPack.root sizes words 6)) ++ ((b6_31.map (PaidPack.root sizes words 6)) ++ ((b6_32.map (PaidPack.root sizes words 6)) ++ ((b6_33.map (PaidPack.root sizes words 6)) ++ ((b6_34.map (PaidPack.root sizes words 6)) ++ ((b6_35.map (PaidPack.root sizes words 6)) ++ ((b6_36.map (PaidPack.root sizes words 6)) ++ ((b6_37.map (PaidPack.root sizes words 6)) ++ ((b6_38.map (PaidPack.root sizes words 6)) ++ ((b6_39.map (PaidPack.root sizes words 6)) ++ ((b6_40.map (PaidPack.root sizes words 6)) ++ ((b6_41.map (PaidPack.root sizes words 6)) ++ ((b6_42.map (PaidPack.root sizes words 6)) ++ ((b6_43.map (PaidPack.root sizes words 6)) ++ ((b6_44.map (PaidPack.root sizes words 6)) ++ ((b6_45.map (PaidPack.root sizes words 6)) ++ ((b6_46.map (PaidPack.root sizes words 6)) ++ ((b6_47.map (PaidPack.root sizes words 6)) ++ ((b6_48.map (PaidPack.root sizes words 6)) ++ ((b6_49.map (PaidPack.root sizes words 6)) ++ ((b6_50.map (PaidPack.root sizes words 6)) ++ ((b6_51.map (PaidPack.root sizes words 6)) ++ ((b6_52.map (PaidPack.root sizes words 6)) ++ ((b6_53.map (PaidPack.root sizes words 6)) ++ ((b6_54.map (PaidPack.root sizes words 6)) ++ ((b6_55.map (PaidPack.root sizes words 6)) ++ ((b6_56.map (PaidPack.root sizes words 6)) ++ ((b6_57.map (PaidPack.root sizes words 6)) ++ ((b6_58.map (PaidPack.root sizes words 6)) ++ ((b6_59.map (PaidPack.root sizes words 6)) ++ ((b6_60.map (PaidPack.root sizes words 6)) ++ ((b6_61.map (PaidPack.root sizes words 6)) ++ ((b6_62.map (PaidPack.root sizes words 6)) ++ ((b6_63.map (PaidPack.root sizes words 6)) ++ ((b6_64.map (PaidPack.root sizes words 6)) ++ ((b6_65.map (PaidPack.root sizes words 6)) ++ ((b6_66.map (PaidPack.root sizes words 6)) ++ ((b6_67.map (PaidPack.root sizes words 6)) ++ ((b6_68.map (PaidPack.root sizes words 6)) ++ ((b6_69.map (PaidPack.root sizes words 6)) ++ ((b6_70.map (PaidPack.root sizes words 6)) ++ ((b6_71.map (PaidPack.root sizes words 6)) ++ ((b6_72.map (PaidPack.root sizes words 6)) ++ ((b6_73.map (PaidPack.root sizes words 6)) ++ ((b6_74.map (PaidPack.root sizes words 6)) ++ ((b6_75.map (PaidPack.root sizes words 6)) ++ ((b6_76.map (PaidPack.root sizes words 6)) ++ ((b6_77.map (PaidPack.root sizes words 6)) ++ ((b6_78.map (PaidPack.root sizes words 6)) ++ ((b6_79.map (PaidPack.root sizes words 6)) ++ ((b6_80.map (PaidPack.root sizes words 6)) ++ ((b6_81.map (PaidPack.root sizes words 6)) ++ ((b6_82.map (PaidPack.root sizes words 6)) ++ ((b6_83.map (PaidPack.root sizes words 6)) ++ ((b6_84.map (PaidPack.root sizes words 6)) ++ (b6_85.map (PaidPack.root sizes words 6))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem ok6 : Zc rawTarget level6 := Za hb6_0 (Za hb6_1 (Za hb6_2 (Za hb6_3 (Za hb6_4 (Za hb6_5 (Za hb6_6 (Za hb6_7 (Za hb6_8 (Za hb6_9 (Za hb6_10 (Za hb6_11 (Za hb6_12 (Za hb6_13 (Za hb6_14 (Za hb6_15 (Za hb6_16 (Za hb6_17 (Za hb6_18 (Za hb6_19 (Za hb6_20 (Za hb6_21 (Za hb6_22 (Za hb6_23 (Za hb6_24 (Za hb6_25 (Za hb6_26 (Za hb6_27 (Za hb6_28 (Za hb6_29 (Za hb6_30 (Za hb6_31 (Za hb6_32 (Za hb6_33 (Za hb6_34 (Za hb6_35 (Za hb6_36 (Za hb6_37 (Za hb6_38 (Za hb6_39 (Za hb6_40 (Za hb6_41 (Za hb6_42 (Za hb6_43 (Za hb6_44 (Za hb6_45 (Za hb6_46 (Za hb6_47 (Za hb6_48 (Za hb6_49 (Za hb6_50 (Za hb6_51 (Za hb6_52 (Za hb6_53 (Za hb6_54 (Za hb6_55 (Za hb6_56 (Za hb6_57 (Za hb6_58 (Za hb6_59 (Za hb6_60 (Za hb6_61 (Za hb6_62 (Za hb6_63 (Za hb6_64 (Za hb6_65 (Za hb6_66 (Za hb6_67 (Za hb6_68 (Za hb6_69 (Za hb6_70 (Za hb6_71 (Za hb6_72 (Za hb6_73 (Za hb6_74 (Za hb6_75 (Za hb6_76 (Za hb6_77 (Za hb6_78 (Za hb6_79 (Za hb6_80 (Za hb6_81 (Za hb6_82 (Za hb6_83 (Za hb6_84 (hb6_85)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def b7_0 : List PaidPack.RowData := [(1,0x7060a04030209,0x1289036031188842131007c1005,0x2608,0,0x81),(1,0x7060504030f0e,0x331e0386e0c04018280f1f0d44205,0x22,0,1),(1,0x7060504031110,0x6e0c0a0d41e3f1f0841005,0x21,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_0 : Zc rawTarget (b7_0.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_0 (by decide +kernel)
def b7_1 : List PaidPack.RowData := [(1,0x70604030f1112,0x211041c0c0403c0c40108f86a05,0,0,0),(1,0x706051403130e,0x331e038160c0a0188c45078f84205,0,0,0),(1,0x7060504031615,0x984b1082c243a2283c9405,0x3824,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_1 : Zc rawTarget (b7_1.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_1 (by decide +kernel)
def b7_2 : List PaidPack.RowData := [(1,0x7060403161312,0x2093c0c4e2683c4208200387c05,0,0,0),(2,0x70605041119,0x7088432e888580c31114d669,0x25,0xc0401,0x103081),(1,0x1a070605041115,0x13c903531888845f2283cd605,0x26,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_2 : Zc rawTarget (b7_2.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_2 (by decide +kernel)
def b7_3 : List PaidPack.RowData := [(1,0x1a07060504130e,0x5e67060880c422283c9405,0,2,1),(1,0x1a070604111312,0x184180f269b81c4f25020d405,0,0x604,0x81),(1,0x1b070604031115,0x380a89035031bc7e142283c9405,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_3 : Zc rawTarget (b7_3.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_3 (by decide +kernel)
def b7_4 : List PaidPack.RowData := [(1,0x706040311131c,0x7c5006008e20f269b010330a0389405,0,0,0),(1,0x705040311131d,0x3a9d0e6480b848be3e228681e05,0x22,0,1),(1,0x70605041e1115,0xae593b814447622988d621,0x27,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_4 : Zc rawTarget (b7_4.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_4 (by decide +kernel)
def b7_5 : List PaidPack.RowData := [(1,0x705040311151d,0x120583e2282c7e0f041c84205,0,5,1),(1,0x7050403111320,0x3a8f01c022305c0c3e228681e05,0x22,0,1),(1,0x7060503130e21,0x1e038160c388500c0f228f84205,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_5 : Zc rawTarget (b7_5.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_5 (by decide +kernel)
def b7_6 : List PaidPack.RowData := [(1,0x7050403130e20,0x3c070a41e0b2285c343e030204205,0,0,0),(1,0x7050403111322,0x1ccbe461f1f4f812058681e05,0x28,0,1),(1,0x18070604031113,0x1c0f0b8206606228847c05,0xd,4,0x42)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_6 : Zc rawTarget (b7_6.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_6 (by decide +kernel)
def b7_7 : List PaidPack.RowData := [(2,0x70605042419,0x40871007f328541a622f1145e63,0x2b,6,0x81),(1,0x7060504252415,0x110694506624113424081d0bc9405,0,0,0),(1,0x1a070605042415,0x4f08888fe62439341a081d0bc9405,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_7 : Zc rawTarget (b7_7.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_7 (by decide +kernel)
def b7_8 : List PaidPack.RowData := [(1,0x6050a04032415,0x4401904100784816391d0204205,0,0,0),(1,0x60a0403241312,0x6684278e4964e268b81602040182605,0x2d,0,1),(1,0x705040324131d,0x45a290a89410e81612229281e05,0x5c24,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_8 : Zc rawTarget (b7_8.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_8 (by decide +kernel)
def b7_9 : List PaidPack.RowData := [(1,0x70605041e2415,0x2e9fcca8c068880a643b8bcc662,0,0,0),(1,0x705040324151d,0x68a50a824682c7412229281e05,0,0,0),(1,0x7050403241322,0x22d14851d1f0fa4a0902c1e05,0x602f,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_9 : Zc rawTarget (b7_9.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_9 (by decide +kernel)
def b7_10 : List PaidPack.RowData := [(1,0x7060504032713,0x301e4d040381633090f84205,0,0,0),(1,0x18060504032413,0x420a8a20f0b820421b1b9147205,0x1a31,0,0x81),(2,0x6050a040219,0x1c349743a0c110d4c42d,0,0x1007,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_10 : Zc rawTarget (b7_10.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_10 (by decide +kernel)
def b7_11 : List PaidPack.RowData := [(1,0x70605040217,0x7b089f4448f2b8642e0d210605e1522974c662,0x351b0046e03,0x481c0c01,0x248147106103042041),(1,0x7060504021912,0x687b2e81410221a9085a0c,0,0x4820060a,0x103081),(2,0x6050a042813,0x389e3ea302a19101084403,0x7a13,0x34180b,0x5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_11 : Zc rawTarget (b7_11.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_11 (by decide +kernel)
def b7_12 : List PaidPack.RowData := [(1,0x70605042815,0x74f8bcba3202854f6a1478888a033b9081862,0x40c88039,0x160e,0x60c4143081),(1,0x70605041329,0x7b2e9a4640d4e914c442318203222,0x81d8e864131c900861e,0xc,0xa1892071c6185103081),(1,0x7060504281312,0x790215211ec0a3222a784403,0x7439,0x1a0f,0x1020c1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_12 : Zc rawTarget (b7_12.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_12 (by decide +kernel)
def b7_13 : List PaidPack.RowData := [(1,0x1a06050a040215,0x90350a93c44422280c1e05,0x7e46,0xb,0x3081),(1,0x1a060a04021312,0x1327b27081484d3628c84710413c9405,0x8a46,0x1a08,0x103081),(1,0x1a070504021d,0x50274fa050c13c1e220b9ecd21016824106c,0x3f019208e26,0xe,0x5106083081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_13 : Zc rawTarget (b7_13.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_13 (by decide +kernel)
def b7_14 : List PaidPack.RowData := [(1,0x1a180605040213,0x2408148173613d444534a640605,0x49,0x3c080a,0x103081),(1,0x7050a0403021d,0x29c16450997c5c0f01814103a,0x7e47,0,0x81),(1,0x7060504032a15,0x49104841114166c1c8281e05,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_14 : Zc rawTarget (b7_14.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_14 (by decide +kernel)
def b7_15 : List PaidPack.RowData := [(1,0x706050403132b,0x1833058182845091281e05,0x4e,0,1),(1,0x705041e021d,0xc82ea9531140a5d11034c4a04ea944264,0x11cb057,0,0xc2041),(1,0x70605042d15,0x7528891e323d97c8a05168cc2a0c3b8f4c421,0xac03,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_15 : Zc rawTarget (b7_15.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_15 (by decide +kernel)
def b7_16 : List PaidPack.RowData := [(1,0x7050403021130,0x2eabcbeac0b8e41e2c3a8203405,0,0,0),(2,0x70605140428,0x812ea742a5931034d2b5,0x746a,0x482210,0x5103081),(2,0x70605350402,0x1021c4ea7090192a838741d348242e2c,0x6a,0x13,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_16 : Zc rawTarget (b7_16.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_16 (by decide +kernel)
def b7_17 : List PaidPack.RowData := [(1,0x1a070605140223,0x572b45eb7508706e2c278305a62,0,0x11,1),(1,0x1a070605040231,0x13c44483f0bc1835210b4c46c,0x6b,0x12,0x81),(1,0x7063703021623,0x8b6080c1ec0040cc1c1204afc1a19,3,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_17 : Zc rawTarget (b7_17.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_17 (by decide +kernel)
def b7_18 : List PaidPack.RowData := [(1,0x7060403021638,0x129049e0e1f06d8606610205e71010980605,0x73,0,1),(1,0x7050403021622,0xaf1d0b8be12018b01e05,0x4874,0x14,0x2043),(2,0x70637042811,0x1765d0716cc4cc1a834d217,0,0x5c2c15,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_18 : Zc rawTarget (b7_18.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_18 (by decide +kernel)
def b7_19 : List PaidPack.RowData := [(1,0x7060504280e,0x334ba692f8d42a7b06188fa342100c0264,0x1f0206439,0x418,0x40860c5081),(1,0x7060504281129,0xa834ba01319085862,0x3c1d078ea39,0,0x5103081),(1,0x70605041129,0x1ec640d31038d22c2e98c2e01,0x731f020763a190e4ec1e,0x542019,0x920410c1c61451042c30ca081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_19 : Zc rawTarget (b7_19.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_19 (by decide +kernel)
def b7_20 : List PaidPack.RowData := [(1,0x7060504281123,0x170422e8701807310354264,0x7439,0xb044361a,0x182144043),(1,0x70604281112,0x1e008d0f6032e97cd4321a9acd20c,0x7675398f86439,0x61c,0x22060851c40c2041),(1,0x1a070637021123,0x27add82ac160205e194f1885abf,0,0x16,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_20 : Zc rawTarget (b7_20.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_20 (by decide +kernel)
def b7_21 : List PaidPack.RowData := [(1,0x1a070604021138,0xb23093c6ace040d05ec34f1b00605,0x73,0x17,0x81),(1,0x70605043a020e,0x1799cba37061886a2d211b01005,0,0x41d,0x81),(1,0x706050402113b,0x2e84432d0162d8ae622285c1a6c,0x7a,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_21 : Zc rawTarget (b7_21.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_21 (by decide +kernel)
def b7_22 : List PaidPack.RowData := [(1,0x706043a021112,0x184ba62029a8106c1a9085a0c,0,0x61e,0x81),(1,0x1a0705040220,0xa0278440c190b8b0d262040153a7b110b4026c,0x118f87b,0x3a18,0x3144081),(1,0x1a070504021122,0x27ab0c4550685c586c34820ea05,0,0x1b,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_22 : Zc rawTarget (b7_22.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_22 (by decide +kernel)
def b7_23 : List PaidPack.RowData := [(1,0x1a1806040211,0x604288326c16a64c44a3485c5801,0x3e9e0e679,0x783804,0x21c1183102143081),(1,0x3c0604030211,0x734d863f0603c5a2f0d1280a2c030a5a402,0x6a04e680,0,0x81083103081),(1,0x1b070403021122,0x6551d83c52702f820ea05,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_23 : Zc rawTarget (b7_23.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_23 (by decide +kernel)
def b7_24 : List PaidPack.RowData := [(1,0x7050403022021,0x1f05217160841c12058e41e05,0x67,0,1),(1,0x7053e0403020e,0x1a293997c2e136d068064d361f04205,0x67,0,1),(1,0x7050440021122,0x375a00504174346206b70be17,0x24,0x1f,0x42)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_24 : Zc rawTarget (b7_24.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_24 (by decide +kernel)
def b7_25 : List PaidPack.RowData := [(1,0x70504033f0223,0x1d55ae270b6c345f0500c1e05,0x1a06,0x1f,0x820c1),(1,0x70504033f0222,0x49542e213a848105f160681e05,0xa28a,0x20,0x2043),(1,0x7050442021122,0x175bad00298858e60d17c1017,0,0x20,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_25 : Zc rawTarget (b7_25.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_25 (by decide +kernel)
def b7_26 : List PaidPack.RowData := [(1,0x74504030211,0x706c3217160bc7e3e03008102905220ea05,0x488352073,0,0x3042103081),(2,0x70605264602,0x102ea0e22458423fba43a9d0491474b6,0,0,0),(1,0x7060526250223,0x220d47870840c2e8b4d809,0x92,0x21,0x42)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_26 : Zc rawTarget (b7_26.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_26 (by decide +kernel)
def b7_27 : List PaidPack.RowData := [(1,0x7060504250247,0x6d034a21c211b05e7e0900c1e05,0x92,0,1),(1,0x7060504022448,0x1261106914c42b750bc5a6c,0,0,0),(1,0x7050425022422,0x3b49eda018b93a6c068b02e09,0x30,0x21,0x42)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_27 : Zc rawTarget (b7_27.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_27 (by decide +kernel)
def b7_28 : List PaidPack.RowData := [(1,0x7052603022422,0x1da4f018e85c1b1c8b01e05,0x93,0x21,0x42),(2,0x70605263a02,0x102ea0e1fc5842073a43a9d0491474b6,0,0,0),(1,0x1a070605260223,0x220d47870840c278b4d809,0x92,0x22,0x42)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_28 : Zc rawTarget (b7_28.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_28 (by decide +kernel)
def b7_29 : List PaidPack.RowData := [(1,0x1a070605040247,0x3f13db40d110bc380c210b4126c,0x92,0,1),(1,0x70526030222,0xc1217171fc1a0f0901410130d8e970b6,0x24c489a,0x22,0x103083081),(1,0x706050402243b,0x1261106914c42b750bc5a6c,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_29 : Zc rawTarget (b7_29.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_29 (by decide +kernel)
def b7_30 : List PaidPack.RowData := [(1,0x1a070504022422,0x1e0da01a1c0a0d360213a09,0x30,0x22,0x42),(1,0x7060504032410,0x78a201a85410cc243a229281e05,0x6a,0,1),(1,0x6370a03022423,0x53b7032c00403c665d0682426bf,0x146a2,0x23,0x2043)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_30 : Zc rawTarget (b7_30.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_30 (by decide +kernel)
def b7_31 : List PaidPack.RowData := [(1,0x60a0403022438,0x4c5c1b040800c33010989405,0x146a2,0x24,0x2043),(1,0x7063705034b02,0x3d8243d7ab997a510e2ec201111034142c,0xa,0x23,0x81),(1,0x7060504034d02,0xe1084f018400c29098d02205,0xa5,0x4825,0x3042)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_31 : Zc rawTarget (b7_31.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_31 (by decide +kernel)
def b7_32 : List PaidPack.RowData := [(1,0x6050a04034b02,0x1083c247e1100de805,0xd,0x23,0x81),(1,0x50a0403022422,0x76abd4ef85b0485c3a018b01e05,0x2ad54a9,0,0x3081),(1,0x7050403500224,0x1da4f068e81e081980c2205,0xa0ac,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_32 : Zc rawTarget (b7_32.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_32 (by decide +kernel)
def b7_33 : List PaidPack.RowData := [(1,0x70604035102,0x9848523b0c8340a0a0782044061780c0401,0xaf04ab814ad,0,0x1440c2081),(1,0x7050440022422,0x24dba2d02820ba0d6e0e93a62,0x4874,0x26,0x3081),(1,0x7060504242d23,0x2adf49870660e2e8b41264,0x2cac8062b,0x26,0x40c5081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_33 : Zc rawTarget (b7_33.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_33 (by decide +kernel)
def b7_34 : List PaidPack.RowData := [(1,0x7050403530222,0xf5ccc45c0345c3a160481e05,0x289d0a08a,0x27,0x4143081),(1,0x7050442022422,0x24cbadd71a0874e6028213a62,0x1404874,0,0x3081),(1,0x450504030224,0x2f7d8440c190b8b01a1b050e804081980c0a01,0x9106add6c59,0,0x40c51030c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_34 : Zc rawTarget (b7_34.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_34 (by decide +kernel)
def b7_35 : List PaidPack.RowData := [(2,0x70605040255,0x40870325d5ba748a1d3485cc42c,0,0x28,1),(2,0x7060504280f,0x204385d4e8548a0d349882e2c,0x746a,0x5429,0x103081),(2,0x6370a040228,0xf65d628244e99310980a03,0,0xb4582b,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_35 : Zc rawTarget (b7_35.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_35 (by decide +kernel)
def b7_36 : List PaidPack.RowData := [(1,0x7063705040229,0x4998858655f9905a2f229ec2e5d,0x2e4703c,0x2f158a82a2e,0x2031c2185044),(1,0x7063705022823,0x2067b50914382f0c8b4ba2c,0,0xb02c30,0x3081),(1,0x7060504022838,0x2ecba59040bc687b211140605,0x103c,0xbc5a17,0x5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_36 : Zc rawTarget (b7_36.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_36 (by decide +kernel)
def b7_37 : List PaidPack.RowData := [(1,0x6050a04022829,0x2a082e88002032118c5862,0,0,0),(1,0x6050a040229,0x3d8642e693100cba200a98cfa01,0xf5763e1dae972a7,0xac1831,0x186287183143103242201),(1,0x6050a04022823,0x1707b3101d4a422e8800605,0xbc,0xb06632,0x103042)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_37 : Zc rawTarget (b7_37.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_37 (by decide +kernel)
def b7_38 : List PaidPack.RowData := [(1,0x60a04022812,0x5d3e80418203d8220a62210d40605,0xf476bb042f17413,0x1a08,0x147142182242205103081),(1,0x70605040232,0x1ecba224a9882e69830353a110a8f4c609,0x1baf806bd,0xc45c19,0x70c3184045041083081),(1,0x7065705040229,0x499789cd00b820220d2e98c5862,0x17475,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_38 : Zc rawTarget (b7_38.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_38 (by decide +kernel)
def b7_39 : List PaidPack.RowData := [(1,0x70605043302,0x2a5d11188d2193da7602111e8245a17,0x17c9b018dd7a54,0xc8601a,0x246205084103087081),(1,0x70504022822,0x5c2742e5d311f5400d348813e05,0xc08061019208242,0x661b,0x2431c3203185103081),(1,0x180605040228,0x4f6a20ca64d235018541017,0x10443c8f8fabc,0x701e0a,0x61840861440890c2088047)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_39 : Zc rawTarget (b7_39.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_39 (by decide +kernel)
def b7_40 : List PaidPack.RowData := [(2,0x70605045819,0x386784854ba0e22988d669,0x4a6a,0xd86a34,0x5103081),(2,0x6050a042819,0x387d84a302a5d111888403,0x7a13,0xe47037,0x5103081),(1,0x70605042817,0xbcf6111128464152e8353e8f22908c662,0x4a2b208e46e40,0x3b1b818683a,0xb2812462011471010c2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_40 : Zc rawTarget (b7_40.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_40 (by decide +kernel)
def b7_41 : List PaidPack.RowData := [(1,0x70605041929,0x3d974d21506a74642221114c662,0x2b1d8e882131c9088043,0x38,0xa0892071c2185103081),(1,0x7060504281912,0x790215211ecfe3222888ba03,0xe88439,0x1d8e46c3c,0x71850c4081),(2,0x70637055b28,0x89838fb023f91624cb00c441aa1,0xbf,0x200fc7c3d,0x5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_41 : Zc rawTarget (b7_41.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_41 (by decide +kernel)
def b7_42 : List PaidPack.RowData := [(2,0x6050a5b0428,0x27cf709104102ab534974c403,0,0x21908823d,0x103081),(1,0x706055b0429,0x7b07088020d349793a112e990c662,0x12a381d1042639600dc7840,0x823e,0x30a2481c614410b043081),(1,0x7060504285c,0x54f65d071a4440d08a76281c21188c664,0x180c1208e46e40,0x843f,0x2061c5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_42 : Zc rawTarget (b7_42.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_42 (by decide +kernel)
def b7_43 : List PaidPack.RowData := [(1,0x706055b042812,0x1ecba6486a042a0300908d65e,0x39,0x8644,0xc1081),(2,0x706055d0428,0x8184854ba9d06988d2b5,0x746a,0x2411c8c45,0x1851020c1),(2,0x706055d28,0x2261c2ea86247b072c0fa6200a780711,0x723e,0x4d2612c9449,0x21c6141103)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_43 : Zc rawTarget (b7_43.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_43 (by decide +kernel)
def b7_44 : List PaidPack.RowData := [(2,0x70637042858,0xba5b4e97d98663132c1a69,0,0x1409e4e,0x3081),(2,0x75e05042858,0x170a03dc6cba62463681aa1,0x3a,0x29948a245,0x5103042),(1,0x70605042859,0x2e9a42a7b07078fa423200dac01,0x7c2b20ad08039,0x288d4aa54,0x62812452040431c2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_44 : Zc rawTarget (b7_44.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_44 (by decide +kernel)
def b7_45 : List PaidPack.RowData := [(1,0x7060504285829,0xa9741a0121114c662,0xf07439,0x4b,0xc2101),(1,0x70605045829,0xf65d3197cc46906c74fa01,0x398f8563b1d1047276,0x52271308c56,0x20708d3061441020cb282082241),(1,0x7060504285823,0x2ab82ec803842310354264,0xe87240,0x2791cb057,0x70c6142101)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_45 : Zc rawTarget (b7_45.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_45 (by decide +kernel)
def b7_46 : List PaidPack.RowData := [(1,0x70604285812,0x1e34988ba0e19114f66a321080601,0x1d9cc7c39,0x298d8b459,0x81c4041183085041041),(1,0x70667050429,0xf65d34990109d2f0344042111f4c601,0xc21c0e882c0202d02639,0,0x2482021c6085084043081),(1,0x70605042868,0x7b4e9a48a2032056445d11034642f2f108c601,0x600f06241099096839,0,0x4207186105103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_46 : Zc rawTarget (b7_46.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_46 (by decide +kernel)
def b7_47 : List PaidPack.RowData := [(1,0x70605042869,0xbcba0d22854226b11284c49d918208464,0xfc56c4208e4803a,0,0x1c1185103081),(1,0x70605046a29,0x5e423d888c65d4e854d65f349f40262,0xfc56c309b00823a,0,0x1c11851020c2081),(1,0x7060504286a23,0x2e16e22478545e1c212d54262,0x8240,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_47 : Zc rawTarget (b7_47.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_47 (by decide +kernel)
def b7_48 : List PaidPack.RowData := [(1,0x70605046b29,0x931ecba6900988c80d478c8bc4292880c622,0x1f100103b1d1048439,0,0x207185104043081),(1,0x7060504286d,0x5d32054f6a119204022201908c45e,0x7c40041058a39,0x5b,0x1850441c3042041),(2,0x70605042855,0x204385d5ba74fe15311a41a45,0x74bf,0xba5c,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_48 : Zc rawTarget (b7_48.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_48 (by decide +kernel)
def b7_49 : List PaidPack.RowData := [(2,0x706050455,0x204387b1118c2a9d191741c6235914d2b5,0x13,0xc4613017cbc49,0x471850440c2),(2,0x75e37050428,0x102a095834d25f461ed42b5,0xc6,0x6632990c65f,0x1851010c2),(2,0x706370a0428,0x4b4b62233439987d3132cbe03,0,0x1a4d067,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_49 : Zc rawTarget (b7_49.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_49 (by decide +kernel)
def b7_50 : List PaidPack.RowData := [(2,0x6370a0428,0x1ecfa20661999662341740622,0x19013,0x1b8da6c359a8c63d,0x241207185084043),(2,0x670050428,0x1021c3d9f42a0e008893a5d01988d2b5,0xe45ac6,0x1c4e06f,0xc6144081),(1,0x7063705042829,0x5d06afc2a2f31914847b,0x263c,0x1ccde6a2e9387c72,0x9207086144043)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_50 : Zc rawTarget (b7_50.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_50 (by decide +kernel)
def b7_51 : List PaidPack.RowData := [(1,0x70637050429,0x7b4e9f4bc62069a64d252e990c622,0x103b1d1047813,0xe06b33990ea74,0x18c1411032ca049048042047),(1,0x7063705042823,0xa8bcf6a1110348464,0x1007ec5,0x389b0ca62,0x71850c4081),(1,0x70637052823,0x1702f211f4c85d4e888069f229ed425e,0x40fc2639,0x369a09e76,0x102207082183042045)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_51 : Zc rawTarget (b7_51.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_51 (by decide +kernel)
def b7_52 : List PaidPack.RowData := [(1,0x70605042838,0xbcba7d2f0202a9d229a4f622982780664,0x1001041628e47813,0x1ccdc69331408077,0x38d3012c72891860450440c8081),(1,0x70605047329,0xbc847b2f2301a9d34820fa2231974c862,0xfc7408099008441,0,0x1c6185044043081),(1,0x70605042874,0x545e69110c81a5d2fa7664a098988845e,0x1f8c07241,0,0x40430c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_52 : Zc rawTarget (b7_52.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_52 (by decide +kernel)
def b7_53 : List PaidPack.RowData := [(2,0x5e050a0428,0xb8501ecbb043100c4469460814264,0x7ac6,0xf87b3d1e4f063,0x2071851020c1),(1,0x75e05042829,0xa03d9741a9d319a51eda461ad4262,0x650e98040,0xf052,0x61040c3085081103081),(1,0x75e050429,0xf65d4e888d28f31ad518da0697d4262,0x63b1994cc1d3008440,0x1e4c87d,0x41082c7104207281185104243081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_53 : Zc rawTarget (b7_53.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_53 (by decide +kernel)
def b7_54 : List PaidPack.RowData := [(1,0x75e05042823,0xb8501753a643d80c446947a856a62,0x638e86040,0x1e8ca7e,0x1c41811020c2141),(1,0x75e05042812,0x268a03d97444692f80d02da461ad42b5,0x6331c74c0,0xf87b29a05007f,0x2842481c3182141),(1,0x70605047529,0xf65d50990100d4ecd81c45314d4c622,0x31874411c8ec8438,0,0xc71860c5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_54 : Zc rawTarget (b7_54.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_54 (by decide +kernel)
def b7_55 : List PaidPack.RowData := [(2,0x70676050428,0x2041c220a8bcd28f2283542b5,0xca,0x42a110682,0x5103042),(2,0x60a780428,0x387d11188c65e00854ba20019a08a64,0x1903d,0x894421d0c82,0x7086144041043),(1,0x7060578042829,0x2a0d9ba748a5d359a4fa01,0xe47841,0x86,0x40c2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_55 : Zc rawTarget (b7_55.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_55 (by decide +kernel)
def b7_56 : List PaidPack.RowData := [(1,0x70605780429,0x4e914d66947888bd382e9f4c801,0x18c3e040e87e41,0x21d068a,0x2461431010c80421c1),(1,0x7060578042823,0x849d50c78bc155c0893c64,0x41,0x11084,0xc2041),(1,0x70605042879,0x54f65d04034448f5099274119c9088a5e,0x18c3e1d0e59e41,0x89,0x1c61440c1081041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_56 : Zc rawTarget (b7_56.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_56 (by decide +kernel)
def b7_57 : List PaidPack.RowData := [(2,0x7067d050428,0x205647b070882a9d10034d2b5,0x1a0c6,0x47235188b,0x185102043),(1,0x706050a042829,0x2a7b96080020d3e98c8a62,0xe0762d,0x8f,0x410c2044),(1,0x706050a0429,0x1a5e3118e76643d9f44401,0x3d1d10410c61d8b57438,0x19d1890,0x24418520718414c2c40c2281)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_57 : Zc rawTarget (b7_57.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_57 (by decide +kernel)
def b7_58 : List PaidPack.RowData := [(1,0x706050a042823,0xacb5707b110800664,0x207240,0x1a11a91,0x31850c4081),(1,0x7060a042812,0x78cc20311a8f67d008880664,0x7a2d1db181039,0,0x6102103145102082103081),(2,0x680050a0428,0x71009c3e80cc415228800263,0,0x2512692,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_58 : Zc rawTarget (b7_58.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_58 (by decide +kernel)
def b7_59 : List PaidPack.RowData := [(2,0x67d050a0428,0xb23e9984015111ec06b5,0x146c6,0x994c25d2c95,0x7185102043),(1,0x6050a042829,0x15101740662349ecfa01,0x3d098ec7e3e,0x431e0d492208e1369a,0xd30b1421012832480811c6),(1,0x6050a0429,0x405d34988067b3e9984401,0x763d1f84c7cba,0x21cf26b4b2793a9c,0x534214630510b0c22861440c2241207)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_59 : Zc rawTarget (b7_59.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_59 (by decide +kernel)
def b7_60 : List PaidPack.RowData := [(1,0x6050a042823,0x2ab83d97444a131108bc9f4f0800664,0x4c7e3e,0x220f46d3625d48a351285409f,0x38d3032ca242207046144),(1,0x6050a042812,0xa9ecba22019a4c8013ea78c65e,0x3d09820623e,0x7b,0x50461011011020c2041),(1,0x60a042812,0x34998407b31174027d1100e0a64,0x7e3b1e8207c13,0x1f13093218e54ca5,0x414d1063051062c52891080430c7081081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_60 : Zc rawTarget (b7_60.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_60 (by decide +kernel)
def b7_61 : List PaidPack.RowData := [(2,0x78706050428,0x2041cda110553aa11010806b5,0xca,0x2a550a7,0x103081),(1,0x7068905042829,0x226901960c46317854fa01,0xe1a4c3,0,0x20c1081),(1,0x70689050429,0x2f089a41c9d112868263311f4c801,0xec723a20b498638,0xa7,0x147184148103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_61 : Zc rawTarget (b7_61.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_61 (by decide +kernel)
def b7_62 : List PaidPack.RowData := [(1,0x7068905042823,0x545e0e8bae0d2225080c4064,0x8240,0xa8,0x3081),(1,0x70605042832,0x7b2e8880262348353a1508a78c620,0x6e774a9047240,0x268e456,0x90412061470411040410c1081),(1,0x7060504288a,0x4054ba5f1000d3a4534998f611,0x7cc0213088239,0,0x61410440c2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_62 : Zc rawTarget (b7_62.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_62 (by decide +kernel)
def b7_63 : List PaidPack.RowData := [(1,0x7065705042829,0x1081a112298cba62,0x1d4263c,0xaa,0x103081),(1,0x7060504288c,0x18202a5d4e888c40d349908a11,0x1fb4c823a,0,0x40410420c2081),(1,0x70605042932,0x1ec2222a118cba9d348041a62,0x17a771e254703a2084c8039,0x270e8ab,0x34208c2892021c70861450842c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_63 : Zc rawTarget (b7_63.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_63 (by decide +kernel)
def b7_64 : List PaidPack.RowData := [(1,0x70605840429,0x4f1ec1c0d10004c65e3e974c89da11acd262,0x158ec7441098e48440,0x9d,0x9207185103081),(1,0x7060504298a,0xa19ec1a9d3497c411d2e98cfa01,0x3e600f184381d1048439,0,0x9207185103081),(1,0x70657050429,0x1ee3a0d348896b432e98cfa01,0x158ec74416a0fc8013,0x1587d,0x8287046144043241081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_64 : Zc rawTarget (b7_64.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_64 (by decide +kernel)
def b7_65 : List PaidPack.RowData := [(1,0x7060504298c,0x138068888a9d5a976885f34988fa01,0xfc74d31c04c8441,0,0x71861440c1081),(1,0x70605043328,0xa9744462349ed3b0108a780620,0x182411c8dcee40,0x9f3b2b95a57,0xb04a1812450481010c21c1),(1,0x7060504282341,0x17909707b110354264,0x80a1,0x142af,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_65 : Zc rawTarget (b7_65.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_65 (by decide +kernel)
def b7_66 : List PaidPack.RowData := [(1,0x70605042841,0x2f2e9902a9d508c844033d804845e,0x3e04104723c,0x1447e,0x7085182082103081),(1,0x7060504282322,0x5e42922e0ba2247a844064,0x7442,0,0x81),(1,0x70504282322,0xb83d9a406622ea753e2206a844064,0x3f311019442,0x28d60af,0x81051070c60c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_66 : Zc rawTarget (b7_66.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_66 (by decide +kernel)
def b7_67 : List PaidPack.RowData := [(1,0x70605042822,0xa8c8c49d11174bcb8989a44064,0x3f1d0207841,0xb1,0x101144044044043046081),(1,0x705042822,0x4e8c8c45d5c089400d989a44064,0xc080621f8e88441,0x52244b0b2,0x52ca1461061c71090861411010c8081),(1,0x7060504282390,0x2f2100d708f320881a62,0x1095,0xb0,0x20c1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_67 : Zc rawTarget (b7_67.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_67 (by decide +kernel)
def b7_68 : List PaidPack.RowData := [(1,0x70605049228,0x9d22880cc153d9a4642f2f9740601,0x7cc0189047242,0,0x61440c2082081),(1,0x70605440428,0x152e9785e6904078f611112780664,0x1f0208239,0x14a7f,0x60440c2141041),(1,0x70605042866,0xa9ec448f229741c11909a410b5,0x18c131d020823c,0x298b2b3,0x22461421042030c21c1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_68 : Zc rawTarget (b7_68.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_68 (by decide +kernel)
def b7_69 : List PaidPack.RowData := [(1,0x180605042812,0x1053d80406642e9a68e222298c105e,0x8169107c13,0x80,0x1441441820c1081081),(1,0x1806050428,0x991128806453d9a4bc01340541064,0x103122140263e,0x40968883c,0x41861861011862840c20451440c2241207),(1,0x1a070504026c,0xa027a74d206040641e223d85d3c7d048b4026c,0x2300dacb8,0x5b,0x40c5081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_69 : Zc rawTarget (b7_69.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_69 (by decide +kernel)
def b7_70 : List PaidPack.RowData := [(1,0x1a070605040210,0x9eb70a8bc6a42061145a62,0x6b,0x29,0x81),(2,0x1a079305040f,0x102e2a55251269318141e2c,0,0x16ab4,0x81),(2,0x70605040f55,0x40870f6190a9753a45349882e2c,0,0x2dd6cb4,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_70 : Zc rawTarget (b7_70.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_70 (by decide +kernel)
def b7_71 : List PaidPack.RowData := [(2,0x1a075e05040f,0x812ad380a69319341e3a,0,0x2e5705f,0x3081),(2,0x70605043a0f,0x204384421a75382244864581734914c43a,0,0x176ba,0x81),(1,0x1a070605040f10,0x151793c6a4206114c662,0x3f,0x16eb5,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_71 : Zc rawTarget (b7_71.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_71 (by decide +kernel)
def b7_72 : List PaidPack.RowData := [(1,0x1a0706050410,0x4f07274d2633d8c818620a8d4842f250141022,0x4cd43f,0x174b8,0x3144081),(1,0x1a070605040f23,0x1f8382f44908440c4f18cc46c,0x3f,0x17262,0x3081),(2,0x1a5e370a0402,0x2a22207d401223340b40a6c,0,0x2f57863,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_72 : Zc rawTarget (b7_72.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_72 (by decide +kernel)
def b7_73 : List PaidPack.RowData := [(2,0x75e94050402,0x2041a5fa99a444550b825423a,0,0x2fd7c5f,0x3081),(1,0x1a075e37050223,0x17e9a2c5c2745a553da840a3a,0,0x5f2f0cab9,0x103081),(1,0x1a075e05040238,0xaacadb44daa1ecaa9d169a40a6c,0xc7,0x17a66,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_73 : Zc rawTarget (b7_73.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_73 (by decide +kernel)
def b7_74 : List PaidPack.RowData := [(2,0x6370a043a02,0x11098326213a645a6c,0,0x30982c0,0x3081),(2,0x67005043a02,0x1021c4ea7044192a8383a090b8b0d23a,0,0xc3,1),(1,0x706370504023b,0x3dc9c5532afcf6220b834ae6c,0xd9,0x30d80bb,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_74 : Zc rawTarget (b7_74.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_74 (by decide +kernel)
def b7_75 : List PaidPack.RowData := [(1,0x70637053a0223,0x210381a227b8bc321c161ecae37,0,0xc1,1),(1,0x70605043a0238,0x304c081a1ec8a19210885a6c,0x10d9,0xc2,0x3081),(1,0x1a0706370a0223,0x25a7d04820440f169ed8006,0,0x68,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_75 : Zc rawTarget (b7_75.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_75 (by decide +kernel)
def b7_76 : List PaidPack.RowData := [(1,0x1a07060a040238,0x11e083e9ec4426100645a6c,8,0x69,0x81),(1,0x1a06370a040223,0x156112841e094c8645a6c,0x7edb,0x305786c,0x5103081),(1,0x1a06370a0223,0x264fa0607814f6a113070324f110245abf,0x9a887e46,0xda2c,0x1060c5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_76 : Zc rawTarget (b7_76.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_76 (by decide +kernel)
def b7_77 : List PaidPack.RowData := [(1,0x1a060a040238,0x4f112880c0f0481410683d898fa204f0645a6c,0xa26d36c8c13,0xc25e9b85ac4,0x2892051c5106043081),(1,0x1a067005040223,0x1f9701c17908440c4f0b4126c,0x3f,0x71,0x81),(1,0x7069405040223,0xfc1c17908440c06a84126c,0x3f,0x17c62,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_77 : Zc rawTarget (b7_77.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_77 (by decide +kernel)
def b7_78 : List PaidPack.RowData := [(1,0x70605040295,0x349f46e6227a74f6223f060840916840566c,0x1bc13,0xbf,0x43081),(2,0x5e050a043a02,0x34889b75911d4cae6c,0,0x31d8cc5,0x3081),(1,0x75e0504023b,0x1753a223497c5b5bad1ed1e8c1595c7462,0x31cf474,0xc5,0x40c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_78 : Zc rawTarget (b7_78.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_78 (by decide +kernel)
def b7_79 : List PaidPack.RowData := [(1,0x75e053a0223,0x3d9751e5f2a85c1adf348893b5c0e15c7462,0x708d58e7a,0x18cc8,0x1840c2045),(1,0x75e05043a0212,0xf617461b0d22d02cd0443a,0,0x31d94c9,0x3081),(1,0x1a5e050a040223,0xad284442d3485c126c,0xe3,0x632f0f4cb,0x5103042)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_79 : Zc rawTarget (b7_79.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_79 (by decide +kernel)
def b7_80 : List PaidPack.RowData := [(1,0x1a5e050a040212,0x7b8205cd22d2a814446c,0xe4,0x7b,0x81),(1,0x1a5e0a040212,0x1ec9e5502888122d349342f330792a086c,0xd7712ec8ac7,0x31cf8cc,0x22051c40c2046),(1,0x1a075e05040241,0xda5088ab42d4e9a4d805,0,0x32d907e,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_80 : Zc rawTarget (b7_80.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_80 (by decide +kernel)
def b7_81 : List PaidPack.RowData := [(1,0x1a075e05440402,0x7b822813a6916888d805,0,0x331927f,0x3081),(1,0x1a185e05040212,0x1424d1d05cf70416954d805,0xe5,0x80,0x42),(1,0x1a185e050402,0x3d9a5442d268e82e5502889420334411406c,0x24b1dcc79,0x19481,0x40c20c6142041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_81 : Zc rawTarget (b7_81.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_81 (by decide +kernel)
def b7_82 : List PaidPack.RowData := [(2,0x70605043a97,0x204384421a75382244ba4581734914c43a,0,0x19ccd,0x81),(2,0x6980a043a02,0x1c1125abc991a9885a6c,0,0x1a0cf,0x81),(1,0x706980504023b,0x3dbdc32625b0205e172b8348a6c,0,0x30d9ece,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_82 : Zc rawTarget (b7_82.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_82 (by decide +kernel)
def b7_83 : List PaidPack.RowData := [(1,0x70605043a0299,0x25832081a1ec440c1a9085a6c,0xe8,0xd0,0x81),(2,0x9a050a043a02,0x70d222b00b4aa2caf95c126c,0,0x1a4d1,0x81),(1,0x79a0504023b,0xf65d4e8b42e6c04568d22247d6c1b612295c7462,0x63ba8f4eb,0xd1,0x5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_83 : Zc rawTarget (b7_83.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_83 (by decide +kernel)
def b7_84 : List PaidPack.RowData := [(1,0x79a05043a0212,0x7b748d5302d34820446c,0,0x1a4d3,0x81),(2,0x60a78043a02,0xe1084406028603a6806114126c,0,0x1aad4,0x81),(1,0x706057804023b,0x5d08831b6625b11432370415c2e6c,0,0xd4,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_84 : Zc rawTarget (b7_84.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_84 (by decide +kernel)
def b7_85 : List PaidPack.RowData := [(1,0x70605043a0279,0x2f3d96c4435210dc189d041a40a6c,0,0xd5,1),(2,0x7067d053a02,0x1021c4ea7044e9160383a090b914d23a,0,0xd6,1),(1,0x706050a04023b,0x11b188804195b1ec6a090405c5a6c,0xec,0xd6,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_85 : Zc rawTarget (b7_85.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_85 (by decide +kernel)
def b7_86 : List PaidPack.RowData := [(1,0x7060a043a0212,0xaab6409ec12080c8885a6c,0x9408,0,0x81),(2,0x69b050a0402,0x7138692a8183a0c048b4442c,0,0x361ae95,0x3081),(2,0x67d050a3a02,0x713869030883a0c228245a3a,0,0x1b4d9,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_86 : Zc rawTarget (b7_86.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_86 (by decide +kernel)
def b7_87 : List PaidPack.RowData := [(1,0x6050a043a023b,0x3f15c4435210245a6c,0,0x68b3db8db,0x103081),(1,0x6050a04023b,0x3f1ecba223115c6e190b8d4122d21056ca6c,0,0x3518ac06cb7dbcdd,0x7185103081),(1,0x6050a043a0223,0x3f088840c1e8245a6c,0,0x63305c2e0,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_87 : Zc rawTarget (b7_87.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_87 (by decide +kernel)
def b7_88 : List PaidPack.RowData := [(1,0x6050a043a0212,0x4206020f6350c8885a6c,0xe8,0,1),(1,0x60a043a0212,0xd222049ec6e5d060d45a08311b2cc05,8,0x63b69a4d704391c6e2,0x92071851010c2),(2,0x78706053a02,0x1021c4ea7044e9160383a090b914d23a,0,0xe5,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_88 : Zc rawTarget (b7_88.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_88 (by decide +kernel)
def b7_89 : List PaidPack.RowData := [(1,0x706890504023b,0xbc22b35b0211e0e22826ce6c,0,0xe5,1),(1,0x70605043a029d,0x1ec440c041085e1922834ae6c,0,0xdb,1),(1,0x70605043a029e,0x891205040553a69228f4126c,0x7a,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_89 : Zc rawTarget (b7_89.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_89 (by decide +kernel)
def b7_90 : List PaidPack.RowData := [(1,0x705043a029e,0xba9d349880a220b8346a3d04da2b46c,0x7580cf4ee,0xdc,0x5103081),(1,0x7060504023b9d,0x1ec224e028208a422b834446c,0,0xde,1),(1,0x7060504023b9e,0x2f2e9f51254320211e422295c126c,0x36,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_90 : Zc rawTarget (b7_90.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_90 (by decide +kernel)
def b7_91 : List PaidPack.RowData := [(1,0x70504023b9e,0x3a8f62d3105d3a5d110d4560d049a6ca6c,0x1d1d4ee,0xdf,0x40c1081),(1,0x7060504023b90,0x178092a2d0bba91e35068886e62,0,0,0),(1,0x70605043a0241,0x42040645e7e11034ae6c,0,0x1c0c8,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_91 : Zc rawTarget (b7_91.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_91 (by decide +kernel)
def b7_92 : List PaidPack.RowData := [(1,0x70605043a0222,0x1f8448903ba410694e8f4126c,0x7a,0,1),(1,0x705043a0222,0xba693105c5805068893b68ad0f4126c,0x61019e9deee,0xe1,0x185103081),(1,0x70605a0043a02,0xf53a09041ecd2191a8881a6c,0,0xe2,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_92 : Zc rawTarget (b7_92.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_92 (by decide +kernel)
def b7_93 : List PaidPack.RowData := [(1,0x7060544043a02,0xf609041a4322f1e8881a6c,0,0x1c6c9,0x81),(1,0x70605043a0266,0xbc44553d8183269042740a6c,8,0x1c8e6,0x3042),(1,0x180605043a0212,0xf669110306e35040645a6c,0xf0,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_93 : Zc rawTarget (b7_93.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_93 (by decide +kernel)
def b7_94 : List PaidPack.RowData := [(1,0x180605043a02,0x132224b8b4f60c348dc6a68028202a6c,8,0x6534c3c0a,0x411440c2),(2,0x1a06760a0402,0xcf110244e2602a64066c,0,0x3a1ce82,0x3081),(2,0x706a2050402,0x1021c0727538192a8dc3a22348242e2c,0,0xe9,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_94 : Zc rawTarget (b7_94.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_94 (by decide +kernel)
def b7_95 : List PaidPack.RowData := [(1,0x1a070676050223,0x2e01c227b8bc322d4f0706a37,0x6b,0x1ce84,0x3081),(1,0x1a070605040277,0x1c1ed42081123c6a420c8bc5a6c,0,0x1d085,0x81),(1,0x1a060a78040223,0xfcb80e108449e060b4126c,0xda,0x1ce88,0xc2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_95 : Zc rawTarget (b7_95.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_95 (by decide +kernel)
def b7_96 : List PaidPack.RowData := [(1,0x1a060a040279,0x3d9f444351b9281205278201868078b4026c,0x45792ede6da,0x1aa89,0x147146103081041),(2,0x1a07060504a4,0x810e27538892685c2c19349141e3a,0,0x1d48b,0x81),(1,0x1a07067d050223,0x5e7b3e888380c210b4126c,0,0x8d,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_96 : Zc rawTarget (b7_96.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_96 (by decide +kernel)
def b7_97 : List PaidPack.RowData := [(1,0x1a07060504027e,0x3f01d709e3d8bc380c210b4126c,0,0x8e,1),(1,0x1a07050a040222,0x25a553d8882e083e80c126c,0,0x91,1),(2,0x1a06050a04a4,0x7138060c9a42e16079288a3a,0,0x3b1d695,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_97 : Zc rawTarget (b7_97.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_97 (by decide +kernel)
def b7_98 : List PaidPack.RowData := [(1,0x1a067d050a0223,0x7b3e8883842060245a6c,0x1ea46,0x97,0x20c1),(1,0x1a067d0a040212,0x9959138407b11014066c,0x35c1046,0x6bb6930ec,0x7183144081),(1,0x1a06050a04027e,0x3f01d709e111ecfa1c060245a6c,8,0x99,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_98 : Zc rawTarget (b7_98.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_98 (by decide +kernel)
def b7_99 : List PaidPack.RowData := [(1,0x1a0685050a0402,0xfcb83ec5c441c02880066c,0x7e08,0xa0,0x2043),(1,0x1a060a04022341,0x1701c4c83c44194f0245a6c,0x1b0f5,0x142ed,0x1020c1),(1,0x1a060a040241,0x9927889420602821987b0c8041e9e168d8126c,0xbc6c3681046,0x38196a2,0x207046105103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_99 : Zc rawTarget (b7_99.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_99 (by decide +kernel)
def b7_100 : List PaidPack.RowData := [(1,0x1a050a04022322,0xb80e1a4449e0185c126c,0x7ea9,0x146ed,0x84043),(1,0x1a050a040222,0x170055013cd20f1105cf618169f4126c,0x2a5b43f,0x3854833,0x181143103081),(1,0x1a060a440402,0x22030641205279a0107b078045a6c,0xda04119b0bc,0x38d98a5,0x31442070c6081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_100 : Zc rawTarget (b7_100.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_100 (by decide +kernel)
def b7_101 : List PaidPack.RowData := [(1,0x1a060a040266,0x7b110209e0607814320900d00fa6c,0xda7b2ec8ad7,0x3914cee,0x1052021c40c2046),(1,0x1a078706050223,0x1702f2107022a1060b4d809,0x6b,0xa8,0x81),(1,0x1a070605040288,0x3f3681a22508bc380c210b4d809,0,0xa9,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_101 : Zc rawTarget (b7_101.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_101 (by decide +kernel)
def b7_102 : List PaidPack.RowData := [(1,0x1a070504022241,0x1edb469160213a0511035426c,0x74,0x1daaf,0x3081),(1,0x1a070504029022,0x69f4448f2a8b0d2170400cd809,0,0xb0,1),(1,0x1a070504a622,0x5a49e220b9f0d23a02add3a183a9f4be62,0x1fbb890f8,0xef,0x103141082081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_102 : Zc rawTarget (b7_102.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_102 (by decide +kernel)
def b7_103 : List PaidPack.RowData := [(1,0x1a070605860402,0x22361a40215071ed3a05,0,0x3b9ccb3,0x3081),(2,0x75e056b030f,0x16cb58697a222ada87e230b9ec143a,0,0x1e2f0,0x81),(1,0x70605046b0310,0x3c4183a108201f6c0a1281605,0x21,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_103 : Zc rawTarget (b7_103.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_103 (by decide +kernel)
def b7_104 : List PaidPack.RowData := [(1,0x7060504030f6d,0x330a092da35010306e32050f81c05,0x22,0xf0,0x81),(1,0x706046b030f12,0x104180f0708480080a0f86e05,0,0xf1,1),(1,0x75e370503026d,0x6d0a4342c8205c450f068287405,0,0x1e0f2,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_104 : Zc rawTarget (b7_104.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_104 (by decide +kernel)
def b7_105 : List PaidPack.RowData := [(1,0x75e376b030212,0xda068a441041d05c421301868be05,0,0xf1,1),(1,0x70605040302a9,0x661412038720b060d46e05098280c02,0x105,0xf2,0x81),(1,0x7060504aa0302,0xb80902639100300a0e0d5bc043a,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_105 : Zc rawTarget (b7_105.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_105 (by decide +kernel)
def b7_106 : List PaidPack.RowData := [(1,0x70604aa0302,0x5e2406dc816120604c1c29740680a0f1d00c0571,0x1004803,0,0x83081),(1,0x706050302a9,0x2812442f40c2c02808077104088f60c050dc02bf,0x1305,0,0x81),(1,0x705040302ab,0x120d4101e0505884605f0b8b0722e39280d809,0x810a,0,0x2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_106 : Zc rawTarget (b7_106.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_106 (by decide +kernel)
def b7_107 : List PaidPack.RowData := [(1,0x7ac0504030222,0x1715a1eaf436173e068be081d0281e05,0,0,0),(1,0x706370a040310,0x1282da271255e4c4bf1f8842605,0x13,0,1),(1,0x706370a030f23,0x94e00817128c406112fcf619,0x13,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_107 : Zc rawTarget (b7_107.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_107 (by decide +kernel)
def b7_108 : List PaidPack.RowData := [(1,0x7060a04030f38,0x25120180471670201613130389405,0x13,0x1e8f3,0x10c2),(1,0x7067005040310,0x3a08128667b059f41862,0x266a,0,0x81),(1,0x67005040310,0x1ec943a17030c40e1a848260514820420b,0x124484413,0,0x4043081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_108 : Zc rawTarget (b7_108.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_108 (by decide +kernel)
def b7_109 : List PaidPack.RowData := [(1,0x3c07060504030f,0x90262c1c0b8660e02928203a,0x4413,0xf4,0x20c1),(1,0x3c060504030f,0x2c247b14864581abe05c5e0e25040043a,0x442409bfc1b14,0xf4,0x61c5144043081),(1,0x79305040310,0x74171d988ea123d9285874148141021,0x8a884440d,0xb5,0x30c3143103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_109 : Zc rawTarget (b7_109.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_109 (by decide +kernel)
def b7_110 : List PaidPack.RowData := [(1,0x7930504030f12,0x9df4d6890b8b0344a368204205,0,0,0),(2,0x7060504aeaf,0x300e200bb24328541c2931914c4b5,0x6a,0xf5,0x81),(1,0x706050403ae10,0x1e37e410cc7412229281e05,0x84486a,0,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_110 : Zc rawTarget (b7_110.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_110 (by decide +kernel)
def b7_111 : List PaidPack.RowData := [(1,0x75e05040310,0xba3a0b988be553d8141429255b01621,0x108922c0d,0xb8,0x40c5082041),(1,0x75e05030f23,0x243f2a8145213268882e0a310707421,0x4584224,0x172f6,0x2143083102041),(1,0x75e0504030f12,0x4cd64d0b884744a2a868be05,0x24,0xf1,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_111 : Zc rawTarget (b7_111.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_111 (by decide +kernel)
def b7_112 : List PaidPack.RowData := [(1,0x7060504750310,0x660b410dc24451f9281e05,0x426a,0,0x81),(1,0x706050a040310,0xe04b05840940f3e84c7405,0x266a,0,0x81),(1,0x7060a04030f12,0x30233098b81606271541e211f0201c05,0x13,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_112 : Zc rawTarget (b7_112.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_112 (by decide +kernel)
def b7_113 : List PaidPack.RowData := [(1,0x70504030fb2,0x280162c028a47c5f0b988243b228e8ea21,0x3f120344421,0,0x5103081),(1,0xb307060504030f,0x60852820a8382012250b01e05,0x22,0,1),(1,0x7060504b410,0xbc645e06188c65d320d40a7b148230621,0x69aa2e3f,0,0x40c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_113 : Zc rawTarget (b7_113.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_113 (by decide +kernel)
def b7_114 : List PaidPack.RowData := [(1,0x705040310b2,0xec741716188be12081280a7b1482c1021,0xfc4822,0,0x3083081),(1,0xb3070605040310,0x82798d4243f229281e05,0x446a,0xf7,0x20c1),(1,0x70504030f22,0x1482c76620ba807c5f1603c0a08091d4423a,0x3f140844518,0,0x144103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_114 : Zc rawTarget (b7_114.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_114 (by decide +kernel)
def b7_115 : List PaidPack.RowData := [(1,0xb107060504030f,0x293f04c1c7d050e81e05,0x22,0x1f0f6,0x10c2),(1,0x1807060504030f,0x1e171a884262907014103a,0x4413,0,0x81),(1,0x75e370a030223,0xaf5380c1f4f60610520906888d805,3,0xbc,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_115 : Zc rawTarget (b7_115.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_115 (by decide +kernel)
def b7_116 : List PaidPack.RowData := [(1,0x75e0a04030238,0x135786c066c1082c460d14880be05,0xc7,0xbd,0x81),(1,0x5e700504030212,0x4e0817360845a5505868be05,0,0,0),(1,0xb1075e37050302,0x6d0ff094d162e13a22068287417,0,0x1f2f6,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_116 : Zc rawTarget (b7_116.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_116 (by decide +kernel)
def b7_117 : List PaidPack.RowData := [(1,0x3c5e05040302,0x4817850ba745a5502828be13699347421,0x31d011d,0,0x30c3041081),(1,0x6370a75030223,0x33488b9837a0782012125f8885a19,0xa2,0,1),(1,0x60a0475030238,0x260b69de8e2c2040bc1c26390149406,0x1446d,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_117 : Zc rawTarget (b7_117.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_117 (by decide +kernel)
def b7_118 : List PaidPack.RowData := [(1,0x7066f05040302,0x5b474081c02c04031a86c1c05,0x2941813,0,0x3081),(1,0x70637b60a0223,0xe53834fa19048204403079ed8006,0xf5,0,1),(1,0x706b60a040238,0x30e0ec3008067161020f622130147c06,0x1ea08,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_118 : Zc rawTarget (b7_118.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_118 (by decide +kernel)
def b7_119 : List PaidPack.RowData := [(1,0x637700a030223,0x941e09040b826bf168880c19,0xa2,0,1),(1,0x6700a04030238,0x25120180471610201613131281c05,0x1451f,0xfa,0x2043),(1,0x7370a04030222,0x583cd8230988580290480cbe05,0x3f,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_119 : Zc rawTarget (b7_119.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_119 (by decide +kernel)
def b7_120 : List PaidPack.RowData := [(1,0x706370a400223,0x941cdc31014441c178b40406,0xa2,0,1),(1,0x7370a03022322,0x53e001e08098b97e091100cd805,0x3f,0,1),(1,0xb106370a030223,0x31409108485c2d0e0880c19,0xa2,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_120 : Zc rawTarget (b7_120.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_120 (by decide +kernel)
def b7_121 : List PaidPack.RowData := [(1,0x706376f040302,0x5b51e061002c04261480c1c05,0x13,0x1f4f3,0x3042),(1,0x3c06370a040302,0x1c0b01e2c4229130142606,0x11f,0xf4,0x42),(1,0x7060a0403b738,0x2512038986f8404c0c0b130089405,0x13,0xfb,0x42)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_121 : Zc rawTarget (b7_121.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_121 (by decide +kernel)
def b7_122 : List PaidPack.RowData := [(1,0x7060a04b80238,0x250983b1b8c8402c0a26178b40406,0x14459,0,0x81),(1,0x7066f04030238,0x6381606018084c1b148f81c05,0x13,0,1),(1,0x7066f0a040302,0x3adb86610b80c0b010980605,0x23f1e,0xc4,0x2043)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_122 : Zc rawTarget (b7_122.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_122 (by decide +kernel)
def b7_123 : List PaidPack.RowData := [(1,0x3c060a04030238,0x1284c1c0b69b485e26108149406,0x14459,0xfb,0x2043),(1,0x3c067005040302,0x48131c0385c331a80c7405,0x8a3f20,0,0x3081),(1,0x7700504030222,0x2083a098a45c5f018b02e09,0x7e74,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_123 : Zc rawTarget (b7_123.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_123 (by decide +kernel)
def b7_124 : List PaidPack.RowData := [(1,0xb1067005040302,0x7e5c0e8e47d0700c4005,0x4409,0,0x81),(2,0x6700504ba,0x1021c3d9f42a0e008893a5d01988d2b5,0xe54ec6,0x3f9fafc,0xc6144081),(1,0x6bb7005040223,0x1f9701c17908440c4f0b4126c,0x3f,0xfe,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_124 : Zc rawTarget (b7_124.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_124 (by decide +kernel)
def b7_125 : List PaidPack.RowData := [(1,0x700504030222,0x982c1e17170240a5f01821401214ae0423a,0xfe4622,0,0x3082041),(1,0x70637b0040302,0x480e1c9f452050504c0c02,0x1324,0x1f2f8,0x84043),(1,0x70637bc030223,0x9406081723c1ebf068880c19,0x13,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_125 : Zc rawTarget (b7_125.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_125 (by decide +kernel)
def b7_126 : List PaidPack.RowData := [(1,0x70637b0030223,0x4c24f10e0cc5c0a068880419,0,0,0),(1,0x7060504b8b7,0x2f05808c67bc80a4681207040746b0d4205805,0x94a925113,0,0x103081),(1,0x3c0706050403b7,0x2191388e81c350b8bc944c,0x894813,0xfb,0xc4081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_126 : Zc rawTarget (b7_126.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_126 (by decide +kernel)
def b7_127 : List PaidPack.RowData := [(1,0x3c06050403b7,0x2f26130905c5e1a160383263c9040043a,0x224004e4d2a,0xfb,0x51840c1081),(1,0x706bc04030238,0x586c0c02018206626100f81c05,0x13,0,1),(1,0x7060a040302be,0xf04a2478abc525f0c880262101814106c,0x13,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_127 : Zc rawTarget (b7_127.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_127 (by decide +kernel)
def b7_128 : List PaidPack.RowData := [(1,0x75e05040302c2,0x34404dcb85c42138200cd8292a868be05,0,0,0),(1,0x75e05c4040302,0xd1005c42130193474da390a4be05,0,0,0),(1,0x185e0504750302,0x4e82841041d05c5a0b2ab4cbe05,0xe6,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_128 : Zc rawTarget (b7_128.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_128 (by decide +kernel)
def b7_129 : List PaidPack.RowData := [(1,0x75e050403c5,0xe4523a0babcbe4a3104918053d86c1621,0x9c31e6f39,0,0x40c2081),(1,0x75e0503c623,0x4c523f0b8149a121c8891eda078707421,0x63cde7139,0,0x840c3081),(1,0x75e050403c612,0x4c1a1710b689a3a25068be05,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_129 : Zc rawTarget (b7_129.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_129 (by decide +kernel)
def b7_130 : List PaidPack.RowData := [(1,0x75e05040302c7,0x3904db40d14c102e6c1195416030d080be05,0,0,0),(1,0x75ec804030212,0x26da068802e6c10c1016030d0c0be05,0,0,0),(1,0x75e7d05030212,0x6c109a17108b8063a0d154be05,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_130 : Zc rawTarget (b7_130.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_130 (by decide +kernel)
def b7_131 : List PaidPack.RowData := [(1,0x1b5e0a04030212,0x279a1488208030b9b034da0682cbe05,0,0,0),(1,0x75e0a04030241,0x29e08233db685203360884005,0x140,0xcb,0x81),(1,0xb15e050a040302,0x2d8984ce0845b5a05080be05,0x24,0xff,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_131 : Zc rawTarget (b7_131.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_131 (by decide +kernel)
def b7_132 : List PaidPack.RowData := [(1,0x75e0a44040302,0x9c10066c1082c12da068a4be05,0,0xcc,1),(1,0x75e05b0040302,0x4c75596d034162105568be05,0,0xf9,1),(1,0x75eb0040302,0x481a0b0d81426da0517e08034e9b0420f,0x63ce55f40,0xf9,0x51010c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_132 : Zc rawTarget (b7_132.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_132 (by decide +kernel)
def b7_133 : List PaidPack.RowData := [(1,0x7c905040302,0x120682c361702820145f502bd3a3d01e781e3a,0x31e7345,0xff,0x1030c2041),(1,0x75e0544030243,0xd148809a5f0185c261a2a8e84205,0,0,0),(1,0x185e05040302ca,0x3e14e7c14200185c1a3a6d134be05,0xe6,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_133 : Zc rawTarget (b7_133.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_133 (by decide +kernel)
def b7_134 : List PaidPack.RowData := [(1,0x7cb0504030212,0x4c17040185c143a108b0be05,0,0,0),(1,0x7cb05040302,0x4c160557834141716274be1b018873c3a,0x631d1d46,0,0x3103042081),(1,0x60504ce0302,0x1a30d689a42f066843612028382602058b5740f,0x90b208,0,0xc1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_134 : Zc rawTarget (b7_134.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_134 (by decide +kernel)
def b7_135 : List PaidPack.RowData := [(1,0x50a0475030222,0x622f2083acbb00100305080be05,0x246a9,0xff,0x2043),(1,0x7c90504030222,0xf5782c5c06cbe08028281e3a,0x1d272b0,0,0x3081),(1,0x70605cf040302,0x380419040540c29098282205,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_135 : Zc rawTarget (b7_135.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_135 (by decide +kernel)
def b7_136 : List PaidPack.RowData := [(1,0x706d0050403c5,0x440e4184b2283c240b1f0841005,0,0,0),(1,0x7050403c622,0x2c760514928105f0ba80246206e78423a,0xc42417ce2a918,0,0x6105103081),(1,0x705c804030222,0x9abc2e21170e810390d080be05,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_136 : Zc rawTarget (b7_136.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_136 (by decide +kernel)
def b7_137 : List PaidPack.RowData := [(1,0x706760a030223,0x53a3d8203046940c33068881219,0x11e,0xe7,0x81),(1,0x7060a04030277,0x4d1ec2040186602130880605,8,0xe8,0x81),(2,0x706b60504a4,0x3022b0e61c9a15c4008320e1d1a48a17,0,0x100,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_137 : Zc rawTarget (b7_137.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_137 (by decide +kernel)
def b7_138 : List PaidPack.RowData := [(1,0x7067db6050223,0x12834fa221b870847b0600c1c09,0,0,0),(1,0x706b60504027e,0x7e03ae13c0e129ec38372100c1e05,0,0,0),(1,0x7b6050a040222,0x3da9c445f2a9f41e211c814103a,0xe3,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_138 : Zc rawTarget (b7_138.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_138 (by decide +kernel)
def b7_139 : List PaidPack.RowData := [(1,0x706050a0403a3,0xe04b05840940f3e84c7405,0,0x1d700,0x81),(1,0x7060a0403a412,0x30233098b81606271341e21040387c05,0,0xec,1),(1,0x706050403a3,0x763a0b928c40e08048327b149dc420b,0x480d,0xea,0x20c2081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_139 : Zc rawTarget (b7_139.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_139 (by decide +kernel)
def b7_140 : List PaidPack.RowData := [(1,0x706050403a412,0x260c0a0dc20211f0201c05,0,0,0),(1,0x7050a04400222,0x7b6ed8db8222f8200bac06988423a,0x15274,0,0x81),(1,0x7d1050a040302,0x2bd4e0bac84c5c5f01814103a,0x7eac,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_140 : Zc rawTarget (b7_140.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_140 (by decide +kernel)
def b7_141 : List PaidPack.RowData := [(1,0x70a0403022241,0x57a9d6cc03d8a444081000cd805,0x167,0xed,0x81),(1,0xb1050a04030222,0x30a3a10820fa721000cbe05,0xa9,0,1),(1,0x706d205040302,0xb8b6b10043a059f8e413070b04005,0x1968,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_141 : Zc rawTarget (b7_141.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_141 (by decide +kernel)
def b7_142 : List PaidPack.RowData := [(1,0x7050a0403a622,0x6b8e00bd78e85c0f52020be05,0x7ef8,0x101,0x2043),(1,0x7050a04420222,0x376c60bd817c5c6271814103a,0x15274,0,0x81),(1,0x7d20504030222,0x2e3616d05884102e2f8481e05,0x23c74,0x101,0x2043)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_142 : Zc rawTarget (b7_142.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_142 (by decide +kernel)
def b7_143 : List PaidPack.RowData := [(1,0xd3050a04030222,0x30a3a109c85c207c020be05,0xa9,0,1),(1,0x7060a86040302,0x16060082442111484c1c05,0,0xee,1),(1,0x7050403022a22,0x578e43417360a45c2c018481e05,0x16b,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_143 : Zc rawTarget (b7_143.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_143 (by decide +kernel)
def b7_144 : List PaidPack.RowData := [(1,0x7050440a622,0x44920bd18badc02adcbe624e8eb6c21,0xf84515c7f80,0,0x51030c3081),(1,0x70504022d22,0xdf0d17c2e0d3e814baa0149894a21,0x1988c257,0x26,0x50440c2041),(1,0x7bc0504030222,0xe4161b8217c102e018e81e05,0x8074,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_144 : Zc rawTarget (b7_144.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_144 (by decide +kernel)
def b7_145 : List PaidPack.RowData := [(1,0x7de050403a623,0x36ee20d0fc4478520287405,0x11460483f,0,0x103081),(1,0x7df0403022322,0x2e038e6068a47e21090881e05,0x154,0,1),(1,0x705b004030222,0x4d5f5905884103917048be05,0x74,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_145 : Zc rawTarget (b7_145.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_145 (by decide +kernel)
def b7_146 : List PaidPack.RowData := [(1,0x7b004030222,0x4c5c0b07814be0304820240d5c0a4d821,0x62b3d02a850,0,0x5084103081),(1,0x7050402e022,0x1be1a1105dcc7d2f814baa01498b7021,0x2818b0e61,0,0x40c1081),(1,0x705040302e122,0xd817c12550b8481075160681e05,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_146 : Zc rawTarget (b7_146.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_146 (by decide +kernel)
def b7_147 : List PaidPack.RowData := [(1,0x7e20504030222,0x2e09970997c0a081700c1e3a,0x307e74,0,0x3081),(1,0x705040302e322,0xf5880f5c04c5c39160484005,0xc474,0,0x81),(1,0x705df04030222,0x2beb2131702c24211c820be05,0x74,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_147 : Zc rawTarget (b7_147.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_147 (by decide +kernel)
def b7_148 : List PaidPack.RowData := [(1,0x7df04030222,0x4c5c0b07814be0309024100d5c0a4426c,0xaa18ad11e,0,0x31030c2041),(1,0x7e70504030212,0x306d03416210297e0803098687417,0x22,0,1),(1,0x7e705040302,0x1a0b0bb693a0302828bf040986c423a,0x881ac7,0,0x10c1041082081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb7_148 : Zc rawTarget (b7_148.map (PaidPack.root sizes words 7)) := by
  exact PaidPack.batch (prev := level6.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok6) b7_148 (by decide +kernel)
def level7 : List Zh := (b7_0.map (PaidPack.root sizes words 7)) ++ ((b7_1.map (PaidPack.root sizes words 7)) ++ ((b7_2.map (PaidPack.root sizes words 7)) ++ ((b7_3.map (PaidPack.root sizes words 7)) ++ ((b7_4.map (PaidPack.root sizes words 7)) ++ ((b7_5.map (PaidPack.root sizes words 7)) ++ ((b7_6.map (PaidPack.root sizes words 7)) ++ ((b7_7.map (PaidPack.root sizes words 7)) ++ ((b7_8.map (PaidPack.root sizes words 7)) ++ ((b7_9.map (PaidPack.root sizes words 7)) ++ ((b7_10.map (PaidPack.root sizes words 7)) ++ ((b7_11.map (PaidPack.root sizes words 7)) ++ ((b7_12.map (PaidPack.root sizes words 7)) ++ ((b7_13.map (PaidPack.root sizes words 7)) ++ ((b7_14.map (PaidPack.root sizes words 7)) ++ ((b7_15.map (PaidPack.root sizes words 7)) ++ ((b7_16.map (PaidPack.root sizes words 7)) ++ ((b7_17.map (PaidPack.root sizes words 7)) ++ ((b7_18.map (PaidPack.root sizes words 7)) ++ ((b7_19.map (PaidPack.root sizes words 7)) ++ ((b7_20.map (PaidPack.root sizes words 7)) ++ ((b7_21.map (PaidPack.root sizes words 7)) ++ ((b7_22.map (PaidPack.root sizes words 7)) ++ ((b7_23.map (PaidPack.root sizes words 7)) ++ ((b7_24.map (PaidPack.root sizes words 7)) ++ ((b7_25.map (PaidPack.root sizes words 7)) ++ ((b7_26.map (PaidPack.root sizes words 7)) ++ ((b7_27.map (PaidPack.root sizes words 7)) ++ ((b7_28.map (PaidPack.root sizes words 7)) ++ ((b7_29.map (PaidPack.root sizes words 7)) ++ ((b7_30.map (PaidPack.root sizes words 7)) ++ ((b7_31.map (PaidPack.root sizes words 7)) ++ ((b7_32.map (PaidPack.root sizes words 7)) ++ ((b7_33.map (PaidPack.root sizes words 7)) ++ ((b7_34.map (PaidPack.root sizes words 7)) ++ ((b7_35.map (PaidPack.root sizes words 7)) ++ ((b7_36.map (PaidPack.root sizes words 7)) ++ ((b7_37.map (PaidPack.root sizes words 7)) ++ ((b7_38.map (PaidPack.root sizes words 7)) ++ ((b7_39.map (PaidPack.root sizes words 7)) ++ ((b7_40.map (PaidPack.root sizes words 7)) ++ ((b7_41.map (PaidPack.root sizes words 7)) ++ ((b7_42.map (PaidPack.root sizes words 7)) ++ ((b7_43.map (PaidPack.root sizes words 7)) ++ ((b7_44.map (PaidPack.root sizes words 7)) ++ ((b7_45.map (PaidPack.root sizes words 7)) ++ ((b7_46.map (PaidPack.root sizes words 7)) ++ ((b7_47.map (PaidPack.root sizes words 7)) ++ ((b7_48.map (PaidPack.root sizes words 7)) ++ ((b7_49.map (PaidPack.root sizes words 7)) ++ ((b7_50.map (PaidPack.root sizes words 7)) ++ ((b7_51.map (PaidPack.root sizes words 7)) ++ ((b7_52.map (PaidPack.root sizes words 7)) ++ ((b7_53.map (PaidPack.root sizes words 7)) ++ ((b7_54.map (PaidPack.root sizes words 7)) ++ ((b7_55.map (PaidPack.root sizes words 7)) ++ ((b7_56.map (PaidPack.root sizes words 7)) ++ ((b7_57.map (PaidPack.root sizes words 7)) ++ ((b7_58.map (PaidPack.root sizes words 7)) ++ ((b7_59.map (PaidPack.root sizes words 7)) ++ ((b7_60.map (PaidPack.root sizes words 7)) ++ ((b7_61.map (PaidPack.root sizes words 7)) ++ ((b7_62.map (PaidPack.root sizes words 7)) ++ ((b7_63.map (PaidPack.root sizes words 7)) ++ ((b7_64.map (PaidPack.root sizes words 7)) ++ ((b7_65.map (PaidPack.root sizes words 7)) ++ ((b7_66.map (PaidPack.root sizes words 7)) ++ ((b7_67.map (PaidPack.root sizes words 7)) ++ ((b7_68.map (PaidPack.root sizes words 7)) ++ ((b7_69.map (PaidPack.root sizes words 7)) ++ ((b7_70.map (PaidPack.root sizes words 7)) ++ ((b7_71.map (PaidPack.root sizes words 7)) ++ ((b7_72.map (PaidPack.root sizes words 7)) ++ ((b7_73.map (PaidPack.root sizes words 7)) ++ ((b7_74.map (PaidPack.root sizes words 7)) ++ ((b7_75.map (PaidPack.root sizes words 7)) ++ ((b7_76.map (PaidPack.root sizes words 7)) ++ ((b7_77.map (PaidPack.root sizes words 7)) ++ ((b7_78.map (PaidPack.root sizes words 7)) ++ ((b7_79.map (PaidPack.root sizes words 7)) ++ ((b7_80.map (PaidPack.root sizes words 7)) ++ ((b7_81.map (PaidPack.root sizes words 7)) ++ ((b7_82.map (PaidPack.root sizes words 7)) ++ ((b7_83.map (PaidPack.root sizes words 7)) ++ ((b7_84.map (PaidPack.root sizes words 7)) ++ ((b7_85.map (PaidPack.root sizes words 7)) ++ ((b7_86.map (PaidPack.root sizes words 7)) ++ ((b7_87.map (PaidPack.root sizes words 7)) ++ ((b7_88.map (PaidPack.root sizes words 7)) ++ ((b7_89.map (PaidPack.root sizes words 7)) ++ ((b7_90.map (PaidPack.root sizes words 7)) ++ ((b7_91.map (PaidPack.root sizes words 7)) ++ ((b7_92.map (PaidPack.root sizes words 7)) ++ ((b7_93.map (PaidPack.root sizes words 7)) ++ ((b7_94.map (PaidPack.root sizes words 7)) ++ ((b7_95.map (PaidPack.root sizes words 7)) ++ ((b7_96.map (PaidPack.root sizes words 7)) ++ ((b7_97.map (PaidPack.root sizes words 7)) ++ ((b7_98.map (PaidPack.root sizes words 7)) ++ ((b7_99.map (PaidPack.root sizes words 7)) ++ ((b7_100.map (PaidPack.root sizes words 7)) ++ ((b7_101.map (PaidPack.root sizes words 7)) ++ ((b7_102.map (PaidPack.root sizes words 7)) ++ ((b7_103.map (PaidPack.root sizes words 7)) ++ ((b7_104.map (PaidPack.root sizes words 7)) ++ ((b7_105.map (PaidPack.root sizes words 7)) ++ ((b7_106.map (PaidPack.root sizes words 7)) ++ ((b7_107.map (PaidPack.root sizes words 7)) ++ ((b7_108.map (PaidPack.root sizes words 7)) ++ ((b7_109.map (PaidPack.root sizes words 7)) ++ ((b7_110.map (PaidPack.root sizes words 7)) ++ ((b7_111.map (PaidPack.root sizes words 7)) ++ ((b7_112.map (PaidPack.root sizes words 7)) ++ ((b7_113.map (PaidPack.root sizes words 7)) ++ ((b7_114.map (PaidPack.root sizes words 7)) ++ ((b7_115.map (PaidPack.root sizes words 7)) ++ ((b7_116.map (PaidPack.root sizes words 7)) ++ ((b7_117.map (PaidPack.root sizes words 7)) ++ ((b7_118.map (PaidPack.root sizes words 7)) ++ ((b7_119.map (PaidPack.root sizes words 7)) ++ ((b7_120.map (PaidPack.root sizes words 7)) ++ ((b7_121.map (PaidPack.root sizes words 7)) ++ ((b7_122.map (PaidPack.root sizes words 7)) ++ ((b7_123.map (PaidPack.root sizes words 7)) ++ ((b7_124.map (PaidPack.root sizes words 7)) ++ ((b7_125.map (PaidPack.root sizes words 7)) ++ ((b7_126.map (PaidPack.root sizes words 7)) ++ ((b7_127.map (PaidPack.root sizes words 7)) ++ ((b7_128.map (PaidPack.root sizes words 7)) ++ ((b7_129.map (PaidPack.root sizes words 7)) ++ ((b7_130.map (PaidPack.root sizes words 7)) ++ ((b7_131.map (PaidPack.root sizes words 7)) ++ ((b7_132.map (PaidPack.root sizes words 7)) ++ ((b7_133.map (PaidPack.root sizes words 7)) ++ ((b7_134.map (PaidPack.root sizes words 7)) ++ ((b7_135.map (PaidPack.root sizes words 7)) ++ ((b7_136.map (PaidPack.root sizes words 7)) ++ ((b7_137.map (PaidPack.root sizes words 7)) ++ ((b7_138.map (PaidPack.root sizes words 7)) ++ ((b7_139.map (PaidPack.root sizes words 7)) ++ ((b7_140.map (PaidPack.root sizes words 7)) ++ ((b7_141.map (PaidPack.root sizes words 7)) ++ ((b7_142.map (PaidPack.root sizes words 7)) ++ ((b7_143.map (PaidPack.root sizes words 7)) ++ ((b7_144.map (PaidPack.root sizes words 7)) ++ ((b7_145.map (PaidPack.root sizes words 7)) ++ ((b7_146.map (PaidPack.root sizes words 7)) ++ ((b7_147.map (PaidPack.root sizes words 7)) ++ (b7_148.map (PaidPack.root sizes words 7)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem ok7 : Zc rawTarget level7 := Za hb7_0 (Za hb7_1 (Za hb7_2 (Za hb7_3 (Za hb7_4 (Za hb7_5 (Za hb7_6 (Za hb7_7 (Za hb7_8 (Za hb7_9 (Za hb7_10 (Za hb7_11 (Za hb7_12 (Za hb7_13 (Za hb7_14 (Za hb7_15 (Za hb7_16 (Za hb7_17 (Za hb7_18 (Za hb7_19 (Za hb7_20 (Za hb7_21 (Za hb7_22 (Za hb7_23 (Za hb7_24 (Za hb7_25 (Za hb7_26 (Za hb7_27 (Za hb7_28 (Za hb7_29 (Za hb7_30 (Za hb7_31 (Za hb7_32 (Za hb7_33 (Za hb7_34 (Za hb7_35 (Za hb7_36 (Za hb7_37 (Za hb7_38 (Za hb7_39 (Za hb7_40 (Za hb7_41 (Za hb7_42 (Za hb7_43 (Za hb7_44 (Za hb7_45 (Za hb7_46 (Za hb7_47 (Za hb7_48 (Za hb7_49 (Za hb7_50 (Za hb7_51 (Za hb7_52 (Za hb7_53 (Za hb7_54 (Za hb7_55 (Za hb7_56 (Za hb7_57 (Za hb7_58 (Za hb7_59 (Za hb7_60 (Za hb7_61 (Za hb7_62 (Za hb7_63 (Za hb7_64 (Za hb7_65 (Za hb7_66 (Za hb7_67 (Za hb7_68 (Za hb7_69 (Za hb7_70 (Za hb7_71 (Za hb7_72 (Za hb7_73 (Za hb7_74 (Za hb7_75 (Za hb7_76 (Za hb7_77 (Za hb7_78 (Za hb7_79 (Za hb7_80 (Za hb7_81 (Za hb7_82 (Za hb7_83 (Za hb7_84 (Za hb7_85 (Za hb7_86 (Za hb7_87 (Za hb7_88 (Za hb7_89 (Za hb7_90 (Za hb7_91 (Za hb7_92 (Za hb7_93 (Za hb7_94 (Za hb7_95 (Za hb7_96 (Za hb7_97 (Za hb7_98 (Za hb7_99 (Za hb7_100 (Za hb7_101 (Za hb7_102 (Za hb7_103 (Za hb7_104 (Za hb7_105 (Za hb7_106 (Za hb7_107 (Za hb7_108 (Za hb7_109 (Za hb7_110 (Za hb7_111 (Za hb7_112 (Za hb7_113 (Za hb7_114 (Za hb7_115 (Za hb7_116 (Za hb7_117 (Za hb7_118 (Za hb7_119 (Za hb7_120 (Za hb7_121 (Za hb7_122 (Za hb7_123 (Za hb7_124 (Za hb7_125 (Za hb7_126 (Za hb7_127 (Za hb7_128 (Za hb7_129 (Za hb7_130 (Za hb7_131 (Za hb7_132 (Za hb7_133 (Za hb7_134 (Za hb7_135 (Za hb7_136 (Za hb7_137 (Za hb7_138 (Za hb7_139 (Za hb7_140 (Za hb7_141 (Za hb7_142 (Za hb7_143 (Za hb7_144 (Za hb7_145 (Za hb7_146 (Za hb7_147 (hb7_148))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def b8_0 : List PaidPack.RowData := [(1,0x7060504030201,0x150a04c24110803c1c0d0602c14090401c0c050200c0401,0x24080806014160a,0,0x31c6185103042041),(2,0x7060b0a040302,0x2b0e0a81e291409c0426048880605,0x13,1,0x81),(2,0x60c05040302,0x18074382f1708804130b8a40c010b0485a190d02c1e2c,0x200d0c81c3017,0,0x185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_0 : Zc rawTarget (b8_0.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_0 (by decide +kernel)
def b8_1 : List PaidPack.RowData := [(1,0x7060504030209,0x702f068a46e361103026351a0cc4232188480605,0x184c1c080b068200f,1,0x91081c6046145084083081),(2,0x7060504030f11,0xac3844218f01c19080181e1a1f0082e2c,0x21,0x100602,0x103081),(2,0x7060514031113,0xac92192411c6a45078687c17,0,5,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_1 : Zc rawTarget (b8_1.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_1 (by decide +kernel)
def b8_2 : List PaidPack.RowData := [(2,0x7060504031613,0x561c27944a0190a83c7421071147c17,0x3824,0xe06,0x40c2041),(2,0x1a070605041113,0xe19c9019278382c0f349142e6b,0x4c11,0x58281208,0x1851020c1),(2,0x1b070604031113,0x10561c2210c76500c8bc1e72071149417,0,0x1a0c,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_2 : Zc rawTarget (b8_2.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_2 (by decide +kernel)
def b8_3 : List PaidPack.RowData := [(1,0x706050403111315,0xe480a82c1445078f84205,0xe06c460d,0xe,0x40c1081141),(1,0x7060504031115,0x3b82c7662111ec1845078fc94053901c9221,0x230e06c1a24,0xc04818200f,0xa0c30891481040c11c2181),(1,0x70605040311130e,0xf01806108d01e14228387c05,0x1b,0x140411,0x440c2)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_3 : Zc rawTarget (b8_3.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_3 (by decide +kernel)
def b8_4 : List PaidPack.RowData := [(1,0x706050403130e,0xd0283f1d928f62206038c41204014083e080182a21,0x6c4610,0x282612,0x31820c1085101),(1,0x706050403111323,0x3f070283c0901c1c0b050f81e05,0x1b0e090220d,0x14,0x50440c2181),(1,0x706050403111312,0x98389034028202806080847c0c,0x702011,0,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_4 : Zc rawTarget (b8_4.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_4 (by decide +kernel)
def b8_5 : List PaidPack.RowData := [(1,0x7060403111312,0x6b1f83c44320601826101a0848072250388e05,0x1186c1a10,0x581c0815,0x32041c30c41850c2081),(2,0x7060504252413,0x20438842783506194103c2c372285c5e4a,0x2c,0x2e16,0x3081),(2,0x7060526032413,0x180ad0c1c278e46e0f410550a45088bc9417,0,0,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_5 : Zc rawTarget (b8_5.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_5 (by decide +kernel)
def b8_6 : List PaidPack.RowData := [(2,0x1a070605042413,0x1021c401fc32870683c2e161b9145e4a,0x29,0x3016,0x3081),(2,0x6050a04032413,0x561c420649a210a8dcfa0f090e41617,0x2d,0x3419,0x3081),(1,0x706050403241315,0x38cc1a854105416122283c9405,0x6c540d,0x1b,0x10c2044)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_6 : Zc rawTarget (b8_6.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_6 (by decide +kernel)
def b8_7 : List PaidPack.RowData := [(1,0x7060504032415,0xee132e834448f06128240f059140e8e198e50c05,0x1b150701a24,0x32180305c3a1c,0x14b0852840c9048087181),(1,0x706050403241323,0x3f070668406a240e0b0903c9405,0xd0d8905629,0x1e,0x1440c2046),(1,0x706050403241312,0x269145a146e0c4802c2012040189405,0x5629,0xd01c401f,0x185081103)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_7 : Zc rawTarget (b8_7.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_7 (by decide +kernel)
def b8_8 : List PaidPack.RowData := [(2,0x70605040219,0x1021c2e9f444193105d3a7b34874300c228245a3d,0x18d80235,0x23110842c08,0x2442041c1183143081),(2,0x70605042813,0x204387b1100c2a320c9753a620b8348a69,0x108803c040ec7432098e43c34,0x138984a24,0xf28e2cd28c149207186145103081),(2,0x1a06050a040213,0xb0709019278883a0f211142e03,0x8a13,0x148a04821,0x185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_8 : Zc rawTarget (b8_8.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_8 (by decide +kernel)
def b8_9 : List PaidPack.RowData := [(1,0x1a070605040215,0x2aa61123d423216864f64f038405e420185d4a62,0x18987034040c81240,0x2812860122a,0xd20330518b1ca1851090c1081),(1,0x1a07060504021312,0x3c813d9fcd8342101420081113c060c,0x6609,0x291382c462b,0x71851020c1),(1,0x706050a04030215,0x2214e48098402a7d1103c0605,0x1a0201403,0x140640c2c,0x2041c60c5081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_9 : Zc rawTarget (b8_9.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_9 (by decide +kernel)
def b8_10 : List PaidPack.RowData := [(1,0x7060a0403021312,0x1e09a2d0a4e268884008180847c05,0x392c940a,0xa43407,0x7185103081),(2,0x7060504032a13,0x180ac38442184816480c8183445078bc7217,0x9c08,0x5c2d,0x103081),(1,0x1b07060504030215,0x2214e0d240310421040cc2a12111140605,0x1222,0x5a0c,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_10 : Zc rawTarget (b8_10.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_10 (by decide +kernel)
def b8_11 : List PaidPack.RowData := [(1,0x70605040302131c,0x50365001134d8a31c88810331a0489405,0x1349809,0xd,0x103081),(1,0x705040302131d,0x163b0485c4410078e40a2954048f821,0x144a0220193c801c,0x360e,0x20c92070c61051030c30c2041),(1,0x706050403152c,0x1dc260e0d8894a0d0c8e8163b038cc8a17019c81221,0x6c805301870a424,0,0x1c61411010c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_11 : Zc rawTarget (b8_11.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_11 (by decide +kernel)
def b8_12 : List PaidPack.RowData := [(1,0x70605041e0215,0x1ed1e3216854440c029754c2f228344262,0x2d8d0b4592b154a803,0xe03c602f,0x1071c83062c6287185244043081),(1,0x706050403022e,0x7090202a2f0503004293da204406018508a05,0x125d05820b80a,0,0x42046105103081),(1,0x705040302151d,0x13058ec740553034520f110402e03048494a21,0x220680c9e5112178801c,0x74202f,0x8630b1461c824814a187185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_12 : Zc rawTarget (b8_12.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_12 (by decide +kernel)
def b8_13 : List PaidPack.RowData := [(1,0x7050403021d,0x291702c2e1850024be0302848200f06820423a,0x9044030613c3851,0x582a,0x62471461480c30c30c30c10410410c30c31041040811030c2081),(1,0x7050403021322,0x2905814440f172a0721704848f821,0x621100cc2600e100a21b,0x3c14,0xc52ca085247207146185103081),(1,0x706050403022f,0xe01c0d0d0ec200c0f04c0c08010d06612058040605,0x28125d04170340b,0,0x1c3181141103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_13 : Zc rawTarget (b8_13.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_13 (by decide +kernel)
def b8_14 : List PaidPack.RowData := [(1,0x1807060504030213,0x3648268882a08108cc7205,0xd04024c863,0xac4015,0x1481c6103081),(1,0x70605140403020e,0x1c02020fc6a07078480605,0x19cca24,0x405,0x3085101),(1,0x706051403021123,0x15c1c56a2c18ac0903858ab0503c7205,0x1982c0a,0,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_14 : Zc rawTarget (b8_14.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_14 (by decide +kernel)
def b8_15 : List PaidPack.RowData := [(1,0x706050403021131,0xfc340e1741c8b062b00e35078500605,0x16,0x31,0x42),(1,0x706140403021112,0x1041c551f9002447018146802,0x19cca0a,4,0xc2101),(2,0x1a070605140402,0x810b13d3a480c8742e353483c1a3a,0x6611,0x1a8d06632,0x1851020c1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_15 : Zc rawTarget (b8_15.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_15 (by decide +kernel)
def b8_16 : List PaidPack.RowData := [(1,0x7060514030223,0xe04c240d0c8b01c295c85c14625c00c043a,0x40582a6836828480f,0x34,0x207189142144083081),(1,0x7060504030231,0xfc3409974520d061886a0e0d01c0a3301aa8043a,0xd00806058480f,0x35,0x831c60861440c2081),(1,0x706051404030212,0x389003090d40a13180d00406,0x636004220a,0,0x144043081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_16 : Zc rawTarget (b8_16.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_16 (by decide +kernel)
def b8_17 : List PaidPack.RowData := [(2,0x70605360302,0xbe0e87026125eaf00488068641c165d8402eba018e81e2c,0x1471039c0486f,0,0x6085103081),(2,0x7063704030216,0xac9e0e150fd8606078a44e02048980605,0,0x6e36,0x81),(1,0x706050403021623,0x3f2e11602048700e0e0900c1e05,0x6120781403,0x6c38,0x71440c6081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_17 : Zc rawTarget (b8_17.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_17 (by decide +kernel)
def b8_18 : List PaidPack.RowData := [(1,0x7060403021612,0x3c0d1d8d41c0c078484208098dc8009028fc0601,0x6e399c81407,7,0xc1146143041103081),(2,0x70605042811,0x70c4150b9a4f62c071742203,0xe63e1e020763a190e43c75,0x1f0f4783b1d0e41032,0x4834503ce0ca24410d20c1c61451042c3081),(2,0x1a070637040211,0x1d2796cbe1961818c4cf348d42e0d,0,0x1007e39,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_18 : Zc rawTarget (b8_18.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_18 (by decide +kernel)
def b8_19 : List PaidPack.RowData := [(2,0x70605043a0211,0xe19cbe172e8b03a6234914320d,0x7a,0x219088208,0x5103081),(1,0x1a07060504020e,0x13c2269061880acd0a838107b1a83c3234211b05a01,0x8c751c0206409,0x208e81444,0x62822451042031c2041),(1,0x1a07060504021123,0x7e5c1089e0c560700e6c5083c1a05,0x6609,0x1f8f46845,0x1850840c1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_19 : Zc rawTarget (b8_19.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_19 (by decide +kernel)
def b8_20 : List PaidPack.RowData := [(1,0x1a070604021112,0x1e348c86a0f278380a08350d0f60c211b05a01,0xe0ea07399186409,0x218f81646,0xb08a1872461422040c2041),(1,0x70637050403020e,0x1e03818c3098488a03028d00c02,0x24ca22,2,0xc2101),(1,0x706370503021123,0x1e048181c098385810050343202,0xfc0a,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_20 : Zc rawTarget (b8_20.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_20 (by decide +kernel)
def b8_21 : List PaidPack.RowData := [(1,0x706370403021112,0x704080cc098180a021a80ce40c,0x24ca0a,4,0xc2101),(1,0x706050403021138,0xe0780e080318606041c826341a8080605,0xfc6d,0,0x81),(1,0x7063703021123,0x14090f41c0d0534458291f8641ec3098bc0ca53900c2ebf,0x1cccc16050341e03,0x7e36,0x70c9183188143103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_21 : Zc rawTarget (b8_21.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_21 (by decide +kernel)
def b8_22 : List PaidPack.RowData := [(1,0x7060403021138,0xbc1c0d14820243f0603c681a6884c66061a8140602,0x3300ce6163f8281e0d,0x1006e47,0x52c80482851c91811440c1081),(1,0x1b07060403021123,0x3f2e0283e0e01c660e3803c0605,0xe609,0x48,0x2043),(1,0x706040302111c,0x39380d41e4a0706c0a34040305e72169b1aa88,0x83422081273,0xd,0x3045185043103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_22 : Zc rawTarget (b8_22.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_22 (by decide +kernel)
def b8_23 : List PaidPack.RowData := [(1,0x7050403021120,0x5004822081c83c34190705c58d76b008ea01,0x1224052190a67,0x11,0x1831c31841440c3081),(1,0x7060504030e3d,0x1b214088887e0c018141062070e826121a81832d81a0344201,0x3609440290e10,0,0x185103081),(1,0x706050403020e21,0x70fc1812078d40e051c8180821,0xce10,0x2449,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_23 : Zc rawTarget (b8_23.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_23 (by decide +kernel)
def b8_24 : List PaidPack.RowData := [(1,0x7050403020e20,0x221a1f80c74083105c1c13090645804030344201,0x4a190a0a,0x4c924a,0x40c21c30440811830c2045),(1,0x70504030220,0x48220d1482c32620b8b1400e0d03c0a080100c7401,0x12024440a06218ce85,0x44,0x71481c61490c30c30c30c10410c10430c31040811040c3081),(1,0x706050440021123,0x7e6f9756ed002870280e3115c1a17,0x1a8912154b403,0x4b,0x61441c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_24 : Zc rawTarget (b8_24.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_24 (by decide +kernel)
def b8_25 : List PaidPack.RowData := [(1,0x7060403021141,0xe00a0bc243d070a414081f8301e7b1d8cc0c720080c0e05,0x120d3f970145d,0,0xc61051020c2083082041),(1,0x705040302112322,0x2e0241a5605c385f1c83c1405,0x69440624,0x964c,0x1011060c2045),(1,0x7050403021122,0x2803417738b8be39078b00ad7092e0ea21,0xd31090068c30a2ca20c,0x90450a0e09c4d,0xf24e14d1483071851032c2281)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_25 : Zc rawTarget (b8_25.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_25 (by decide +kernel)
def b8_26 : List PaidPack.RowData := [(1,0x706040311123d,0x1c81c0d078887606108d02637060d47e14180140601,0x12880d8282065,0,0x4185103103081),(1,0x706040302111243,0x820e740fc200c078d40c21201c87205,0xce10,0,0x81),(1,0x7064404030211,0x481c0d0d0041e3f0607804081a04c0c33089c80605,0xe609069fcb80a,0,0x1820850c30440c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_26 : Zc rawTarget (b8_26.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_26 (by decide +kernel)
def b8_27 : List PaidPack.RowData := [(1,0x18070604030211,0x5e0e1f03c42080686c1806010d0663f018145888,0x947a10e68e,0x13c8c15,0x2020421411c20c3084183082081),(2,0x7060526042502,0x2042cec6d0350619092743a200b908063a,0xac5892,0x148a250,0x1850c4081),(2,0x7060504460224,0x810e2101a8f031943a0c048e88a2d,0x2b,0x14c2c50,0x4043081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_27 : Zc rawTarget (b8_27.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_27 (by decide +kernel)
def b8_28 : List PaidPack.RowData := [(1,0x706050425022423,0x3f2e1da0d038705e6c0900c1e05,0x1645640,0xa254,0x3085101),(1,0x706052603022423,0xa84dda0d4787110370900c1e05,0x12a92,0xa255,0x81103),(1,0x706050403022447,0x3f071da39520cc0e110900c1e05,0x12437,0x52,0x20c1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_28 : Zc rawTarget (b8_28.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_28 (by decide +kernel)
def b8_29 : List PaidPack.RowData := [(2,0x1a070605260402,0x2042c0e6d034fe1927a743a200b908063a,0x25d2429,0x160ae56,0x1850c4081),(1,0x7060526030223,0x1c1984c0415060381a8f442e034052e80c1e3a,0x13210492604896,0xae59,0x61481021070c2081),(1,0x7060504030247,0xfc130d0081217039741c881c8a438190a0b41e3a,0x1249b4c0284896,0x58,0x4087182185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_29 : Zc rawTarget (b8_29.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_29 (by decide +kernel)
def b8_30 : List PaidPack.RowData := [(1,0x706052604030212,0x54260e1ca140430090fc0a11018506e0c,0x4520a,0,0x43081),(1,0x706490504030223,0xb80a29c1a0c0e0ccfc06090880605,0x4f0404409,0,0x103081),(1,0x706050403024a,0x68121a819de050d888343809830102f360b5dc88,0x13a9c31a080e09,0,0x83045185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_30 : Zc rawTarget (b8_30.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_30 (by decide +kernel)
def b8_31 : List PaidPack.RowData := [(2,0x70605043a0224,0x810e2001a8f031943a0c048e88a2d,0x5697,0x1682c56,0x50840c1),(1,0x1a07060504022423,0x3f2e1e00d038705e4f061b05a09,0x205640,0xae5b,0x3085101),(2,0x706050403240f,0x180ac388427a150415178e42037079282e2c,0x1a85608,0x5c,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_31 : Zc rawTarget (b8_31.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_31 (by decide +kernel)
def b8_32 : List PaidPack.RowData := [(2,0x6370a04030224,0x1583452091709c5e021303cd803,0x146a2,0xbc5d,0x103081),(1,0x706370503022423,0x4ddaf70e0480606160bc1a0c,0x28420a0,0x1746c5f,0x183085044),(1,0x706050403022438,0xe10824278342082040182634198d40605,0x508914008,0x1786e60,0x71060c2045)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_32 : Zc rawTarget (b8_32.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_32 (by decide +kernel)
def b8_33 : List PaidPack.RowData := [(1,0x4e060503022423,0x3309854240601065101a1d0342ea547970060f,0x1095069652c03,0,0x146145143103081),(1,0x4e06050403022412,0x4c6e0c01050ba82360440605,0x252a08,0,0x3081),(1,0x605040302244f,0x70e4390d0081e121d014520609a080e14088305a09,0x6a5406594c2594c08,0,0x1072071c7185101043081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_33 : Zc rawTarget (b8_33.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_33 (by decide +kernel)
def b8_34 : List PaidPack.RowData := [(1,0x6050a0403022423,0x7e0e04ddaa70480970070900c1e05,0xd16a794e09,0x174c461,0x205103087046),(1,0x60a0403022412,0x13088845c0c079b0ba0d040086037048149401,0x2a14e2d390201207,0x1a,0x1011472051451c11850440c2041),(1,0x7060504034b0224,0x3f07026ed068a40e110900c1e05,0x246e40,0x63,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_34 : Zc rawTarget (b8_34.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_34 (by decide +kernel)
def b8_35 : List PaidPack.RowData := [(1,0x7060504034b02,0xfc1c1784c7a880682818071481822121100c0a0f,0x2026d4c0c580280637,0x184be64,0x2c210a2011c61440890c2081),(1,0x706050440022423,0x70f6932e9f81a056f8bc5a62,0x5912078b403,0xcc65,0x51c40c6081),(1,0x705040302242322,0x2e1da0d07870523a0900c2e09,0x6074069440624,0x65,0x41811441c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_35 : Zc rawTarget (b8_35.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_35 (by decide +kernel)
def b8_36 : List PaidPack.RowData := [(1,0x7050403022422,0x523a028481e087d3e5402e1c85d7009,0x1a221200ce83030acca20c,0x622d87870592a950d067,0x1329215114514940f20e1c614d1033022c1),(1,0x7060504032702,0xe0260d1f8ec6a0c018481c1b040840a34178047c37,0x24c68e038291eb4,0x1f,0x41470461440c2201),(1,0x18060504030224,0x5e130904458210686c1806010e810331a00c0a01,0x84723c200704ad46259,0xd220,0x2c9209248087282082185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_36 : Zc rawTarget (b8_36.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_36 (by decide +kernel)
def b8_37 : List PaidPack.RowData := [(2,0x7063705040228,0x40aed3a590c9ec3a69228342e5d,0x17238,0x1bcdc6d361ac726a,0x9207086045103),(2,0x6050a040228,0x38693e9ecba19100740242019882e2c,0x1783d5d8f876ba,0x1cce471381b04821,0x34630b284109144043042048047),(1,0x7060504022829,0x54f6692e8353a423118cfa01,0x1c0e97042158c8781e,0xe03b,0xa0c81070c82481441070c21821440c2081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_37 : Zc rawTarget (b8_37.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_37 (by decide +kernel)
def b8_38 : List PaidPack.RowData := [(1,0x70605040229,0x3d85e0e6906a742a5d3118cfa01,0x10b95c0ac703a19108781e,0xe26d1e098ea74,0x510a40914428910510f2061871c514418618e18618d18718510c0832c2041),(1,0x7060504022823,0xb817a840e19211ed3e8f2e80c2e62,0xac74400082064b81c1087803,0x72370f4ee76,0x40718f10b28610e1092011cd1831440cc081),(1,0x7060504022812,0x3c690080c685d029a8f632210d45a0c,0x5c8ac74390082178325c0e0263c,0x731f09c4678,0x113061432ca1434090c33c810e347185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_38 : Zc rawTarget (b8_38.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_38 (by decide +kernel)
def b8_39 : List PaidPack.RowData := [(2,0x70605042819,0x204387b8480cc4154e888645d228801a69,0x84251e0ac763a201042639,0xfa7c3d9e82c79,0x1010f28e10d10c24b1081c6145103081),(2,0x706055b0428,0x2053e7b08c240615071753a015a9881a69,0x84951c0e882131cb00803c,0x8240a00fe7e,0x3ce04a3413092071851030cb081),(2,0x70605042858,0x1c339a4c4152e97cf67d331080601,0x398f8782b1d8e88239,0x1168a44a210e86429e50883,0x1205140f38120704d30118b1440c3042289041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_39 : Zc rawTarget (b8_39.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_39 (by decide +kernel)
def b8_40 : List PaidPack.RowData := [(2,0x70667050428,0x1021c339acd222191782a5d4e8816a7b3e9080203,0x84c21c0e882c009900723c,0x11a8c,0x30410a2c12482041c6105103081),(2,0x7060504286a,0x204389e3d88a48200098c2a7d2f9753a6b22ad4c469,0xfc742b6184d8041,0x2411e8e,0x1ca2422011c61861440c1081),(2,0x70605046b28,0xf071767b1100c2a8f2e838640131034d2b5,0x421f100103b1d1047839,0x12491,0x472c1289207047185104043081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_40 : Zc rawTarget (b8_40.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_40 (by decide +kernel)
def b8_41 : List PaidPack.RowData := [(2,0x70637050428,0x205767b4e9f444030a8bcba0e22834d2b5,0x20763a208e48013,0x9d4e26d34994c25d2c954a24d0a7e,0x140414d24501cf18114438d04c0c204b04a248),(2,0x70605047328,0x1021c17908f6da1100c2a322e8393a0d989896a69,0x40210fc740809b007841,0x13e9e,0x1c92c12881c6185044043081),(2,0x75e050428,0x40ae1405d4e97cf6da01888d28f461896aa1,0x18ec6650e98040,0x29146a250a812a86,0xd30b2830c62450c31852011040c3087081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_41 : Zc rawTarget (b8_41.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_41 (by decide +kernel)
def b8_42 : List PaidPack.RowData := [(2,0x70605047528,0x40871642200cc42a5d0197d3a4531284f65e,0x40210218c3a208e4703b,0xa5,0xc92880471c61450440c1081),(2,0x70605780428,0x1021c3596d3a7d111780615479741c11069a48ab5,0x3187c081d0e47841,0x156aa54aa14ea6,0x334130b2891c6104141108043081),(2,0x706050a0428,0xe4b44015071ecfa220098806b5,0x391e8e88208630b4703b,0x160af572b52cac,0x3c938d3080451441c614110b2810c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_42 : Zc rawTarget (b8_42.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_42 (by decide +kernel)
def b8_43 : List PaidPack.RowData := [(2,0x6050a0428,0x387b2e888401534998027d3127806b5,0x3d1f84c7c3b,0x5bad96ab459a9d4097592c4fe7a,0x4503ce3453021412c510a0c22411440c22011c6),(2,0x70689050428,0x810e0bc229c34888c61507274020350988fab5,0xec723a20b4870c3,0x5dae972b8,0x18b2891451c5184148103081),(1,0x70605042829,0x54f65d348353a622118cfa01,0x21802b1c0e8843c,0x5cacd5aa850a651e8c44a21007c5faf97abc,0xd71d65435070930c24821451450c34464013ce3413021451032c1289042201)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_43 : Zc rawTarget (b8_43.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_43 (by decide +kernel)
def b8_44 : List PaidPack.RowData := [(1,0x706050429,0x7b2e9a4bc0d4e988c8423e98c4401,0x40ac703a,0x174b4572a54aa24f26922c461b0982c0,0x521114013c438d04c2ca0c2049207185),(1,0x70605042823,0xaae05e5d50978c4423da3d3e224f00c4064,0x2b040e88042,0xbb5aabd54a34e26d208a6632d94c96431d8cc5,0xd61155034c41024830914021450cf04e04210434330b2890881c6081),(1,0x70605042812,0x3c153d88810032e97cd411359a48a5e,0x563f040e87213,0x5bac16ca445a08fad16833d9ccd,0x30844914020c21023c314108618314138234c2c4284083241202047081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_44 : Zc rawTarget (b8_44.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_44 (by decide +kernel)
def b8_45 : List PaidPack.RowData := [(1,0x1a07060504026d,0xe4f1903c44a1029ec6e08409f81801210b4126c,0x4601901aab8041ac3409,0x124d2,0x920704b18510a0c1081),(2,0x1a07060504020f,0x102160e13d6e9d080643a0f3485c6a0d,0x33,0x34cd66a,0x103081),(2,0x1a070605040f,0x2043869110642e4f19058f69d1603818622118c203a,0x266a,0x6d365b0d76b251aad4,0x22892021c6141103)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_45 : Zc rawTarget (b8_45.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_45 (by decide +kernel)
def b8_46 : List PaidPack.RowData := [(2,0x1a075e37050402,0x1034e959a4be4d2a85ea62d029ed423a,0xd7,0x1bcdd6e36d2ad6,0x71850440c2),(2,0x7063705043a02,0x4083844260b9ec3a450c9a41a3a,0,0x1c6e270b81bed7,0x185103081),(2,0x1a0706370a0402,0x19f2d2d8880d0e048144e263e83cbe03,0,0x395c896,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_46 : Zc rawTarget (b8_46.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_46 (by decide +kernel)
def b8_47 : List PaidPack.RowData := [(2,0x1a06370a0402,0x6793c4406029ecd00913898327d07a785a6c,0x3694413,0x3a1cee66fb6d2e6c,0x2812480431c6142101),(2,0x1a0670050402,0x40858384f11004127b3485c3a0e4e8d4322d4f03cfa3a,0x92535db8b9,0x3a5c098,0x1481070c6081),(2,0x70694050402,0x20438693e88832173d93c3a0e4e8601862210b4203a,0xb79ba13,0xeb75371286a,0x241048103047086045)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_47 : Zc rawTarget (b8_47.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_47 (by decide +kernel)
def b8_48 : List PaidPack.RowData := [(1,0x1a07063705040223,0x7b11284fc2f0c9085a6c,0x1007e1a,0x3a9d2e67137536da,0x289207183144081),(1,0x1a070637050223,0x1c179081c7d27a744419080b42eb8509ec5837,0x8500fc2609,0xe772270dc3f,0x214210a2422041c21840c1081),(1,0x1a070605040238,0x702f348dc104f4e9f40a341a888f60c210b6606c,0x1014008358681213,0x3a1cae36f274de40,0x18e34130b1ca189206145044043081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_48 : Zc rawTarget (b8_48.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_48 (by decide +kernel)
def b8_49 : List PaidPack.RowData := [(1,0x1a070605040274,0x7500bc844f1b83cd205041ed3a223f032642d4f1f4126c,0xfc06df19184d609,0x9f,0x1c62051020c3081),(2,0x75e05043a02,0x1027b2ea3cbe2d2a85cd28c02d4c1a224e9887457,0x6380dc235,0x77bb9daec,0x2070c60c5103081),(2,0x1a5e050a0402,0x1714e3d93e082d02d4d420f2a8882e03348249a6c,0x22b5dc4bb,0x1e4f1783b1b6a0,0xa2481041c60c5081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_49 : Zc rawTarget (b8_49.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_49 (by decide +kernel)
def b8_50 : List PaidPack.RowData := [(1,0x1a075e05040223,0xb8ad1ec9e9d07814f82d34a3c1a220ba84d809,0x6327031c6661,0xf07737546f3,0x22ca1060c9204145103042047),(1,0x1a075e05040212,0x26954278885a5502a0543552fb68f617019a49a3a,0xd7700c98e33,0x3c9e2ef523d9eaf4,0x110c14b2891030c8087046),(2,0x7069805043a02,0x810e03844960c1ec181d349141a3a,0,0xfa7cb81f0f7,0x5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_50 : Zc rawTarget (b8_50.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_50 (by decide +kernel)
def b8_51 : List PaidPack.RowData := [(2,0x79a05043a02,0x204387b2ea3cbee9169a5315f110613a0d229887457,0x363ba9d235,0x3f5f8fb,0x8147146103081),(2,0x7060578043a02,0x40870840e2d8891e0c160dc321d349142e3a,0,0x401fefe,0x3081),(2,0x706050a043a02,0xe58c3eb63d8883a0c048d45a3a,0x94de,0x40e0501,0x5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_51 : Zc rawTarget (b8_51.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_51 (by decide +kernel)
def b8_52 : List PaidPack.RowData := [(2,0x6050a043a02,0x387b049a4321d2e8b4c445030882e18,0,0x10a84c220f067f3b1bf057dbe20821,0xd30b289207185103081),(2,0x7068905043a02,0x204382f4e1a444191605c8a090e8393a3a,0xed,0x2190b,0x3081),(1,0x70605043a023b,0x3f0bcba3731054f68f2b860444516908126c,0x107a1b374061e,0x20cfc7cc3e1d0d,0xc1820c32c50822821020c92021c1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_52 : Zc rawTarget (b8_52.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_52 (by decide +kernel)
def b8_53 : List PaidPack.RowData := [(1,0x7060504023b,0xea179746e623da3cae223f0d45a42b28ac126c,0x40d5ba7a018786cee,0x8641e04ff76b84b44289c4a2310,0x1542134854481901443c408e14708d08418c14b284243081),(1,0x70605043a0223,0xfc2f21174ae3731294f68f0281c440c1e8b4126c,0x7a00820069b,0x210ee7145a2b14,0xb0ca1422440820c81c2181),(1,0x70605043a0212,0x78f6221a0b4ba053517ed035061a4d637,0x208,0x8540e12ef7e90c471b8d4663117,0x38d30b08a2481c1185103)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_53 : Zc rawTarget (b8_53.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_53 (by decide +kernel)
def b8_54 : List PaidPack.RowData := [(2,0x1a070676050402,0x2042c0e112846a1917a3c3a17348401a3a,0xe1,0x11f8f47638a6,0x1851010c2),(2,0x1a060a780402,0x2c1c3e83c9409168309e1d340dc2020018144418,0x6d115e4bb,0x121903fa38a7,0x91080c31c3185081),(1,0x1a07060578040223,0x1709d110dc191e3f070848f06a840a6c,0x6b,0x4823caa,0x40c2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_54 : Zc rawTarget (b8_54.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_54 (by decide +kernel)
def b8_55 : List PaidPack.RowData := [(1,0x1a070605040279,0x707b060891e350b83468691b820324f9d4e4226c,0x35c8c33788c9e86b,0x48600ab,0x10a1c62452040c3042041),(2,0x1a07067d050402,0x10216591ec1c220ca742e1d101a41a3a,0x1bcd7,0x12491c055922,0x1c6082141103),(1,0x1a0706050a040223,0x1712d111f8f61c060245a6c,0x201240,0x7248d5f25,0xc71850c4081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_55 : Zc rawTarget (b8_55.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_55 (by decide +kernel)
def b8_56 : List PaidPack.RowData := [(1,0x1a07060a040212,0x3c06040301e6a04814447b3e8b4d801,0x22a9d72ba03b5c1009,0x206b0,0x810a0840c91c6144102082103081),(2,0x1a067d050a0402,0xb2c8fa060c880441d3d85c063a,0x1ead7,0x4a65127824156526,0x9207182141103),(1,0x1a06050a040223,0x7e0e1089ea1031ec1e0503ae0449e060b4126c,0x9a9c7e46,0x120843c1cee693ad4e52e96cb2572a,0x4503ce10d30b0ca0c90881c1185)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_56 : Zc rawTarget (b8_56.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_56 (by decide +kernel)
def b8_57 : List PaidPack.RowData := [(1,0x1a06050a040212,0x1c13c440c02820d2373d8d13c193e8b4026c,0x4a22a9d78ba09820c646,0x425e2b6,0x1c920130b101287185044083081),(1,0x1a060a040212,0x1a44408278dc12053d8301f053e8b4026c,0x3f5d81d4e45041197413,0x853ca50b7398a6612f,0x51851c644640524f1c638634614808708c18614b04410a0c1081),(2,0x1a078706050402,0x102160736844194ea843a200b908063a,0x1dae1,0x994c616b8,0x185081103)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_57 : Zc rawTarget (b8_57.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_57 (by decide +kernel)
def b8_58 : List PaidPack.RowData := [(1,0x1a07068905040223,0xb817838d2228b9f838a1060b4126c,0xd640,0x262bb,0x103081),(1,0x1a07060504022341,0x2e08422169b05e1c508dcf605,0x6c9003c15,0x4ad8d33,0x7184143081),(1,0x1a070605040241,0x7e1793c646c4ea843207040885a17211ec0237,0x8cb86c820d609,0x96451e6c7,0x10a0462480411c4141103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_58 : Zc rawTarget (b8_58.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_58 (by decide +kernel)
def b8_59 : List PaidPack.RowData := [(1,0x1a07060504022322,0xb81790844897493d1e1c0ba84126c,0x3a0cc3c38,0xc8,0x5103081),(1,0x1a070504022322,0xd20f0bae09e05111ed3aaa16a84126c,0x18fcc440241d1c242,0x96b266933,0x3081872c30430c30c6285244043081),(1,0x1a070605040222,0x1f81e08038889e9d1b8657017349f4126c,0x7e333a020d632,0x22aca,0x5105086142205087101141103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_59 : Zc rawTarget (b8_59.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_59 (by decide +kernel)
def b8_60 : List PaidPack.RowData := [(1,0x1a0705040222,0x5c13d3a6902a801e7b1105c309e169f4126c,0x100e8621f8cc906b,0x974962ccb3b96c8b35,0x18614f38634614710718c18b1822822421c61861411010c8081),(1,0x1a07060504022390,0x3f2e05e4216870448f02834d809,0x1099,0x19934,0x1020c1),(1,0x1a070605440402,0x38278dc1034179a40a1e191ec440c4f0045a6c,0x8c0835b657009,0x97c61e8ce,0xca0460451092011c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_60 : Zc rawTarget (b8_60.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_60 (by decide +kernel)
def b8_61 : List PaidPack.RowData := [(1,0x1a070605040266,0x1c1ec448f16014681927838232134830103a,0x35c26f9198c8106b,0x984659f36,0x14114b1c604a109143103082048),(1,0x1a180605040212,0x829ec9e221a9a4182d3601411474f1280237,0x208252f0c6b524918fa13,0x469ead0,0x28914824834c2c51c31851010c1081),(1,0x1a1806050402,0x442c3da882e370c820d29916854026c,0x632804d6a08249e48c7d,0x236f6689e08c2b,0x24910610514618614510218f18514e1081c218d18c1811440c12c204a)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_61 : Zc rawTarget (b8_61.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_61 (by decide +kernel)
def b8_62 : List PaidPack.RowData := [(1,0x7a7050403026d,0x15a09848161b010241c0d0b828f840440fc0605040681e3a,0x40012fd7e40a020a,0,0x7046145043103081),(2,0x70605046b030f,0xac384421890e56d0c8c82e0e1f068043a,0x21,0x9d4e67137,0x5103081),(2,0x75e37056b0302,0x2d96b6d0687e3ab5410aa23068284417,0,0x4f27737,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_62 : Zc rawTarget (b8_62.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_62 (by decide +kernel)
def b8_63 : List PaidPack.RowData := [(1,0x70637050403026d,0x661412038720b060d46e05098280c02,0x4bea0822,0x4ee733d,0x41c3086045),(1,0x70637056b030223,0xa04de20c0e5b81a0a110646e02,0xfc0a,0,0x81),(1,0x70637046b030212,0x78260e3902c0a406600c0c02,0x26080a,0x2793a,0x3142101)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_63 : Zc rawTarget (b8_63.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_63 (by decide +kernel)
def b8_64 : List PaidPack.RowData := [(1,0x70605046b030238,0x38b50301034098501d300280c6e02,0xfc6d,0x13e,0x2043),(1,0x706376b030223,0x4c243d13034521b050643930178886ebd018242817,0x3fc80038202a0c24,0,0x451c6101144043081),(1,0x706046b030238,0x34161b1304852195e84c1c1a0785c5ec30f00c043a,0x1fe40820280624,0x13f,0x421851021010c7081041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_64 : Zc rawTarget (b8_64.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_64 (by decide +kernel)
def b8_65 : List PaidPack.RowData := [(1,0x706370503026d,0xa0481a2e1b8981803082fd100a110b01005098c00c02,0x9820401507,0x140,0xc5103102183081),(1,0x706376b030212,0x1e0a04c1a3f1b8401803070486a885e8200a30660f84206,0x4842080a,0,0x3044083081),(1,0x75e050403026d,0x7c09848341b078e82e0d2f815b40b050260803ad0c0426c,0x1000b0063bf21203,0x27741,0x2471451851080c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_65 : Zc rawTarget (b8_65.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_65 (by decide +kernel)
def b8_66 : List PaidPack.RowData := [(1,0x75e05046b030212,0xa009b681a0505c10345f0185c423a,0x109,0x13c,0x81),(1,0x706046b030241,0x5e121e8a4760a061ec6e080d8cc4415008500605,0x2404c2c340a,0,0x1410440c10c1081),(1,0x70605046b03026c,0x151206c2e7208864403a040681c05,0x1f80c,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_66 : Zc rawTarget (b8_66.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_66 (by decide +kernel)
def b8_67 : List PaidPack.RowData := [(1,0x705046b03026c,0x340b0b8e598124406c320e504c0043a,0x98602a04fc,0,0x143142082103081),(1,0x7060503026d43,0x14068b86e09bb8381803058402576440b00a080d84c4206,0x130f054382104,0,0x185103081),(1,0x706050403026d6c,0x121c822290d8fc182c0c8506e08100281c05,0xfc,0,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_67 : Zc rawTarget (b8_67.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_67 (by decide +kernel)
def b8_68 : List PaidPack.RowData := [(1,0x7050403026d6c,0x4c241a058641e171603414094400c0a0e18020043a,0x24440a814321b00,0,0x147104147146144103081),(1,0x7050403026c,0xd03c1c2e0485c720b090641029032800401,0x241102414037e40a180c,0xd2,0x71891c80ca0c30c30c30c21c21821430c30411011010c3081),(1,0x70605046b030222,0x7e5c2f4361a060e81007100481c05,0xc0c,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_68 : Zc rawTarget (b8_68.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_68 (by decide +kernel)
def b8_69 : List PaidPack.RowData := [(1,0x705046b030222,0xd02c363b0b825705f0283e6039500487421,0x12188c25101c4480ee,0x142,0x81c40830c61440c9081),(1,0x70605046b030266,0x9af4362000808320e040687417,0xd01,0,0x81),(1,0x7060504030210,0x1a341d8300615091886a13148141021,0x1083c2208060581a10,0x34cb803,0x32c61ca2031c91c21861861440c2081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_69 : Zc rawTarget (b8_69.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_69 (by decide +kernel)
def b8_70 : List PaidPack.RowData := [(1,0x706050403020f12,0xc0268b1a0141012108f86a0c,0x8818ca01,4,0x5103081),(2,0x706370a04030f,0x158a81606660845226310387c05,0x13,0x5168943,0x103081),(2,0x706700504030f,0x602b0e0385c151784c1637078d42e4a,0x266a,0x146,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_70 : Zc rawTarget (b8_70.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_70 (by decide +kernel)
def b8_71 : List PaidPack.RowData := [(2,0x6700504030f,0xc0381a1702c1e7b0c8bc24170b0d4940e148086c3a,0x200d1204dff12,0x147,0x61071440c1081),(1,0x7063705040310,0xb8943a3d8a43234090d42e2f1f5ec420b,0x8448111103c2013,0x51e8d43,0x2289087108186045145145103081),(1,0x7063705030f23,0x93c45c290caa8f610110bc2e0a161286e02,0x1084dfe0d088882024,0x144,0x822091c4185103082081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_71 : Zc rawTarget (b8_71.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_71 (by decide +kernel)
def b8_72 : List PaidPack.RowData := [(1,0x7060504030f38,0x381784cd6290580894081703068121a8cc1c3e1d06a6005,0x4dfe0d088902113,0x5169348,0xa0c31c41851092020820c2081),(2,0x7930504030f,0xc1c4054483e927bbe9282417160ed3a21,0xff068843915,0x52e94d4,0x2051c40c30c60c1081),(2,0x7060504030fae,0x602b0e2100c820a848200f179282e2c,0x84486a,0x29b4c,0x5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_72 : Zc rawTarget (b8_72.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_72 (by decide +kernel)
def b8_73 : List PaidPack.RowData := [(2,0x75e0504030f,0x1804816550ba74f65f02d38144d079287421,0x68904316,0x150a7d3a6ed6,0x92031c4083185041081),(2,0x706050475030f,0xc0561c17ae86e10050d41e151484c1c17,0x426a,0x151,0x3081),(2,0x706050a04030f,0xac3813059404c191085474351f0b81c17,0x266a,0x2a752,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_73 : Zc rawTarget (b8_73.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_73 (by decide +kernel)
def b8_74 : List PaidPack.RowData := [(1,0x7060504030f10,0xf6341d8309415310486a13148141021,0x421012044440d,0x1b14da500eab54,0x4c0c12ca1810852440430c30c81c2041),(1,0x70605040310,0x743b0b928c40e1a848327b14820420b,0x344222080901e11,0xa95469d386cd62af56,0x61443c614338d18504c2c1041041041041287189144083088041),(1,0x7060504030f23,0x1f824f103aa8327b148881417311286e02,0x217f8444424,0xa7b6ab559,0x491410c80c40431c6081041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_74 : Zc rawTarget (b8_74.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_74 (by decide +kernel)
def b8_75 : List PaidPack.RowData := [(1,0x7060504030f12,0xe094401a02c26051d8386a0c091ac4237,0x98442024,0x2a7509d52c095b,0x2892040c31c60c5081),(2,0x75e370a040302,0x2b0580c1e6ca80844609068a4be05,0,0x576b8db,0x3081),(2,0x5e7005040302,0xc171530902e081716954269d2fd380a0a079347421,0x1246daf1a,0x15e,0x1440c2042041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_75 : Zc rawTarget (b8_75.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_75 (by decide +kernel)
def b8_76 : List PaidPack.RowData := [(1,0x75e3705030223,0x124e8fc06550b8b1700d14934440509828423a,0x31dc2168c9fa3824,0xae3769f5f,0x1c10cb0ca1061062411451080c2041041),(1,0x75e370504030212,0x500349a210284cbe032a8687417,0x1c224,0x57a7950,0x51020c1),(1,0x75e0504030238,0x55424af4e82c9a550b836a8292f84c140501da8423a,0x232c73f4244816,0x575bd60,0x2440822061811871421020c2081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_76 : Zc rawTarget (b8_76.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_76 (by decide +kernel)
def b8_77 : List PaidPack.RowData := [(2,0x6370a04750302,0x2b075e81e29058981227029c87e03,0xa2,0x2c561,0x3081),(1,0x706370575030223,0x9849e22e7b8705e2c05034440c,0x1f806a0,0x161,0x103081),(1,0x706050475030238,0xe174134f0dc2026018206a34198f80a0e,0x7e01a80106d,0x162,0x185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_77 : Zc rawTarget (b8_77.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_77 (by decide +kernel)
def b8_78 : List PaidPack.RowData := [(1,0x70637050a030223,0x1378834a0960e0b832220100c5837,0x4d400a,0,0x3081),(1,0x706370a04030212,0xc08cc1606010d4062e09b301c05,0x384c940a,0x153,0x40c2141),(1,0x706050a04030238,0xe02637282584c03040b8680b1a8f81c05,0x4d4008,0x163,0xc2044)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_78 : Zc rawTarget (b8_78.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_78 (by decide +kernel)
def b8_79 : List PaidPack.RowData := [(2,0x70637b60a0402,0x2b07623000f1089c4c09110147206,0xf5,0x2cb64,0x3081),(2,0x637700a040302,0x560e1502c0c0f010244e29130fc0605,0xa2,0x2cf66,0x3081),(1,0x706370a04030223,0x31356078181233110080605,0x3d5b603,0xb0d71cd68,0x1c60450c4081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_79 : Zc rawTarget (b8_79.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_79 (by decide +kernel)
def b8_80 : List PaidPack.RowData := [(1,0x706370a030223,0x681804191780c44201708452050e04c4cf1,0x43d41403,0x2cce772590bb441b5aed569,0x10e34c0c32ca2480c7182045),(1,0x706370a04030238,0x18bc1094260e0580c5e02130147c06,0x4dea0a,0xb3d16db6c,0x70c2185101),(1,0x7060a04030238,0x2f09834521b010641e09040385c03058984021198147c06,0x6f504479b60a,0xb1575d0e5b29786f72b8dc2df6e,0x1244640f14e14d3051042c3289081207)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_80 : Zc rawTarget (b8_80.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_80 (by decide +kernel)
def b8_81 : List PaidPack.RowData := [(1,0x706377005030223,0xc7bc41a1c178b8440c0184c5837,0x3d426a0,0x166,0x103081),(1,0x706700504030238,0x1c0906e08170d02635198380605,0x7a84d40a5,0x2cf73,0x1840c2141),(1,0x6377005030223,0x1c17849e229098d42e2e19ae0440a0c8b40437,0x260d6f0882024,0x166,0x7106085103082081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_81 : Zc rawTarget (b8_81.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_81 (by decide +kernel)
def b8_82 : List PaidPack.RowData := [(1,0x6700504030238,0x38178a4342e058085a080984818341a8cc1c1401816603a,0x90260d6f2941210,0x2cf73,0x2471c61051010c80c1081041),(1,0x706700504030223,0x2e01e7e0e04c6637110140609,0x124843c9b,0x3a6eb74,0x40c7086141),(2,0x6bb70050402,0x40858384f11004127b3485c3a0e4e8d4322d4f03cfa3a,0x953b5db8b9,0x5ddc176,0x1481031c6081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_82 : Zc rawTarget (b8_82.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_82 (by decide +kernel)
def b8_83 : List PaidPack.RowData := [(1,0x6700504030223,0xfc1c098286e0f1681c32295c00844030b849e209,0x6f0881224,0x5def175,0x41107104183045081),(1,0x6700504030212,0x38098481034058b48021060380205251c85c37,0x3b782009,0x15e,0x41410430c10c2041),(1,0x7370504030222,0x345c9d0585c58295017c0b3001848423a,0x188483f309441b1c03030fc22,0xbc5d2d159,0x2cf38134a2452052051cc046185103042041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_83 : Zc rawTarget (b8_83.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_83 (by decide +kernel)
def b8_84 : List PaidPack.RowData := [(1,0xb107063705040302,0x723ac49f8fa0a1484c1c05,0x88129b,0xbade6bf5a,0x3087185044),(1,0x7063705400223,0xe175b87b070a5ee191115c2edf178b40437,0x8500344925,0x169,0x1421841020830c2082081),(1,0x7063705030241,0x12788b85219160bd1010040882e0a3d80c6e02,0x48420e0a,0,0xc11020c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_84 : Zc rawTarget (b8_84.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_84 (by decide +kernel)
def b8_85 : List PaidPack.RowData := [(1,0x70637bd030223,0x49e20d1706c5219018b0402f080882e0a098706e02,0x54260d830882024,0x17a,0x88087184085103081),(1,0x7370503022322,0xe04d3a3f0b8b01a29170880a035c048423a,0xc43f06c704822,0x16a,0x60471430440c1041081041),(1,0xb107063705030223,0x62826f10e0b85e0a068881837,0x44a0,0x2f76b,0x840c1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_85 : Zc rawTarget (b8_85.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_85 (by decide +kernel)
def b8_86 : List PaidPack.RowData := [(1,0x7063705440302,0x1a1a058b05e0c170491008070a4260501854043a,0x1a048401507,0,0xc2142101043081),(1,0x1807063705040302,0x90262e0a8cc1c3501014063a,0x110242663,0x15b,0x40c2045),(1,0x3c07063705040302,0x48291704c1c35028e0063a,0x1102026a5,0x5cedb48,0x40c7182045)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_86 : Zc rawTarget (b8_86.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_86 (by decide +kernel)
def b8_87 : List PaidPack.RowData := [(1,0x3c063705040302,0x2f098a4162d170302a3519838340302cc0043a,0x938884813930401aa5,0x5cedb49,0x72c81ca1861410410411090c2081),(1,0x706050403b738,0x1784c986b1482c044a1a0b818121a8cc1c3e1d06a6005,0x90260f0b1762610,0xb75fafb7c,0xb107182142289044043048081),(1,0x7060504b80238,0x5f8d148681638170306a123d838660516cc0043a,0x122802a0d2cb665010,0x2df7c,0xa2081c6145104041043049081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_87 : Zc rawTarget (b8_87.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_87 (by decide +kernel)
def b8_88 : List PaidPack.RowData := [(1,0x7060544030238,0x1a1a058b86a19ca04c240e1785d116f9800c043a,0x482a0e10,0,0x30c4083081041),(1,0x706bd04030238,0x6868160fca0bc200c0484c2435070a40a1bca80c043a,0x92081306c1a1c10,0x17f,0x2011c6143103042041),(1,0x3c07060504030238,0x2409a205c1b1a80c660e028407c37,0x44f55004c2059,0x2e57d,0x1852040c2047)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_88 : Zc rawTarget (b8_88.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_88 (by decide +kernel)
def b8_89 : List PaidPack.RowData := [(1,0x3c060504030238,0x5e290d02da6d21705c26350903866191680a603a,0x22098364e242ca964c10,0x2e57e,0x24b1452031c3181041141103043282041),(1,0x3c0605040302,0x2da4130905c5e1a16038322d69840043a,0x110224e8036c981aa5,0x2c047,0x61c71c71c62071ca1880441c10410410410410c71850c9103081041),(2,0x706bf0a040302,0x561c12838163f138bc4c02100e80605,0x13,0x180,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_89 : Zc rawTarget (b8_89.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_89 (by decide +kernel)
def b8_90 : List PaidPack.RowData := [(1,0x70605040302be,0x180e05e120682c760c1b84cbe35108d0660839014066c,0x3f3fc261696822621a,0x180,0x2481c6105103081),(1,0x706050a04030274,0xaf5382c7421098b840030a820be05,0x3f6fb8c140c,0,0x5103081),(1,0x7060a0473030212,0x13578189c0501020400b109001c19,0x7e0a,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_90 : Zc rawTarget (b8_90.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_90 (by decide +kernel)
def b8_91 : List PaidPack.RowData := [(1,0x70605040302c0,0x38bc241a0106458f10b8f51022199f87208500e82805,0x40414092e4cc1132,0,0x61c6143103081),(1,0x70605c1040302,0x1c0481a1a0586402170f04c0434160cc1c3b3900c0a3a,0x50226b010d024b933,0,0x81c61440c1081),(2,0x75ec305040302,0x3015ae0261acb85c17042a9b2a60d14828be05,0x11a,0x181,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_91 : Zc rawTarget (b8_91.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_91 (by decide +kernel)
def b8_92 : List PaidPack.RowData := [(1,0x75e050475030212,0x2689ecc00c9a553604e080d18280be05,0x1aee0,0x30782,0x81103),(2,0x75e050403c6,0x60130902c361710b6a9c0d4e97c0a4d250681e3a,0x2406ce18f37,0x61b0b84,0x207146103081041),(2,0x75e05c8040302,0x15ae3320d0588c0b530d17c26da0185c7421,0x13a,0x31187,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_92 : Zc rawTarget (b8_92.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_92 (by decide +kernel)
def b8_93 : List PaidPack.RowData := [(1,0x4e075e05030223,0x170131706c1e3a1081406a0578a434220685c7e09,0x385313663cee7b39,0x185,0x30c41c51c4148106185103081),(1,0x4e075e0504030212,0x60a0cc02c062102b68be13068687417,0x1c2c7,0x31186,0x1020c1),(1,0x75e050403024f,0x568e429058242e213e04db41b2f8b570050d1281e3a,0x49369f4ed8e98,0,0x31860851410451020c2081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_93 : Zc rawTarget (b8_93.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_93 (by decide +kernel)
def b8_94 : List PaidPack.RowData := [(2,0x75e7d050302,0xc17153068fcaa17108ba9caf4e8880a030d1341e3a,0x13f6b9c4493a,0x189,0x86144145101043081),(2,0x1b5e050a040302,0xad715305c1006173666d4e0d0d154be05,0,0x18a,1),(1,0x75e050a04030223,0x2e026a706d6844031083c7405,0x2470395c603,0xae3c3198b,0x91481031c2181)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_94 : Zc rawTarget (b8_94.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_94 (by decide +kernel)
def b8_95 : List PaidPack.RowData := [(1,0x75e050a04030212,0x5004c1b040282cbe03109547417,0x1c0e4,0x62b12f1,0x5103081),(1,0x75e0a04030212,0x134098342e212f83c9a036d0c01205058f8d904,0x7272b5c96c7,0x1e58d,0x20c31c31040c41451010c2046),(1,0x1b075e0504030223,0xb85380c2f5a068a4341b05088d805,0x63d044942,0,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_95 : Zc rawTarget (b8_95.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_95 (by decide +kernel)
def b8_96 : List PaidPack.RowData := [(1,0x1b075e0504030212,0xa02f80c9a0509c10d80d0d1542e3a,0xc7,0x18a,0x81),(1,0x75e050403021c,0x55424af2f9542e1316a760954058280a1b251373a6c,0x10541721358e24,0,0x82145185103081),(1,0x75e0504400223,0x37eb45d1123c2e053d97c5a9d2b8847462,0x70384ad39449844943,0,0x50880c40c71c7186143103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_96 : Zc rawTarget (b8_96.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_96 (by decide +kernel)
def b8_97 : List PaidPack.RowData := [(1,0x75e0504030241,0xad0493a3f0bb68f8298200c44053d8287421,0x5c84b1e0224,0x316f3,0x1c20411841051440c2041),(1,0xb1075e05040302,0x2b4120586c06173e0f5b4135c274be0d02828740f,0xa231d613e,0x190c7e3b195f,0x90c42031c60c50c3041081),(1,0x75e050403021243,0x134069342e210997caa03180687405,0,0x191,1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_97 : Zc rawTarget (b8_97.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_97 (by decide +kernel)
def b8_98 : List PaidPack.RowData := [(1,0x75e054404030212,0xc268726d03416212fc102e13018687405,0xe1,0x191,0x42),(1,0x75e0544040302,0x1550903416056d0a6a9042f84c2f340500c423a,0xc780890b909,0x31af4,0x71440c6041042081),(1,0x75e0504030212ca,0x1800c9a056d034343a2a84cbe17,0x1aee0,0x192,0x20c1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_98 : Zc rawTarget (b8_98.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_98 (by decide +kernel)
def b8_99 : List PaidPack.RowData := [(1,0x18075e0504030212,0x18036084d0297c06212a84c7417,0xe5,0x64deb92,0x1010c2),(1,0x18075e05040302,0xaa83416550b8853a03aa2bc365f099340a3a,0x3231d1ce4,0x65306f6,0x70c41030c30c6143041042081),(1,0x706c30504030223,0xb80a0bc1a500e030fc13050880c05,0x6f054441a,0,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_99 : Zc rawTarget (b8_99.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_99 (by decide +kernel)
def b8_100 : List PaidPack.RowData := [(1,0x70605040302c2,0x34018201c290284c5c0b06048702f068073a6c,0x1322318300e1a,0x181,0x21c6185185103081),(1,0x4e060575030223,0x1984c340a013c41a1b0c9701e1c0a888283dd000c2e09,0x3fc1003a68929c59,0,0x7101185103081),(1,0x4e06050475030212,0x120600920ba1e8dc06b60a04c1c05,0x1208,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_100 : Zc rawTarget (b8_100.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_100 (by decide +kernel)
def b8_101 : List PaidPack.RowData := [(1,0x605047503024f,0x6804090e04c160c168385212d22082805221281e37,0x48ff2cd340608,0x195,0x1850c4083047081041),(1,0x6050a0475030223,0x2e03850bd1f9e2121100c1e05,0x246f29c134f,0x2c396,0x71440c6081),(1,0x60a0475030212,0x13108c0180f168381602048486c3525016cc06,0x14ef06b8201207,0,0x1010410451811411440c2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_101 : Zc rawTarget (b8_101.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_101 (by decide +kernel)
def b8_102 : List PaidPack.RowData := [(1,0x706050475030222,0xfc071e83978e95c0fc5208050dc1e05,0x3030e944,0,0x103081),(1,0x7050475030222,0x121482c2eb81e80c122c5017c0b68068281e3a,0x24111d0c251a800c80ee,0x65b2197,0x3092030841c310614310b0ca081),(1,0x70605c4040302,0x1e1a04c240d1d8d41c2901830160a028200438178f80206,0x1cc60c0d0241551,0x182,0x71852040c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_102 : Zc rawTarget (b8_102.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_102 (by decide +kernel)
def b8_103 : List PaidPack.RowData := [(1,0x706050475030266,0xed20642a2903004260a0406c7e05,0x6b819f208,0x198,0x40c2045),(1,0x18060504750302,0xb008841c0c168bc040a1a84da63f0a8200a37,0x10105a96412e8,0x183,0x61861c2141103042081),(1,0x70605040302c5,0x1c7209040302a2d0781424292284c4288,0x2706d4b03453534c028b208,0,0x10118804a1082481c6186185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_103 : Zc rawTarget (b8_103.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_103 (by decide +kernel)
def b8_104 : List PaidPack.RowData := [(1,0x70605040302c612,0xc07234098840a1009044060c,0x368a4020a,0,0x40c1081),(1,0x706050403c6c5,0x38e4946204054f629060481e05228f84288,0x4e01a2904090da59,0,0x61051041c31820c6145145103081),(1,0x706050403c5,0x3914914943a3d830c40e092200a331f020420b,0x22706d12258b229,0x30999,0x1871c71840472461041470410410410410470c61081440c2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_104 : Zc rawTarget (b8_104.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_104 (by decide +kernel)
def b8_105 : List PaidPack.RowData := [(1,0x706050403c623,0x7e1984de21a03aa8180d478086e121103c9405,0x138148204859,0x30b9a,0x41c50820c40840c6082081),(1,0x706050403c612,0x1e098481038058841a0c071002214028409437,0x14820486d,0x186,0xc50c40440c2081),(1,0x70605c804030223,0xb809bc418023f0706e141100c1e05,0x12484100a,0x19b,0x40c2141)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_105 : Zc rawTarget (b8_105.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_105 (by decide +kernel)
def b8_106 : List PaidPack.RowData := [(1,0x70605040302c7,0x1c260d078385c0c01850120b02820fc30108f80c01,0x1009aad601957,0x187,0x51c6105103081),(1,0x706c804030212,0x3c130682c180307820420e049002805170f80237,0x9409aa890100a,0x188,0x1851c2105044083081),(1,0x4e070504030222,0x520b0b884125fb40143439172801e3a,0x184a20d4d4f40d59314eea824,0x3379a,0x10d0472c72c41ca304249207185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_106 : Zc rawTarget (b8_106.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_106 (by decide +kernel)
def b8_107 : List PaidPack.RowData := [(1,0x4e0706bd05030223,0x1e38e0d830041c068b84403078506e19,0x24,0,1),(1,0x4e070503022322,0x1c0983c742102834fa290d08876b80b80c123f,0x1b3d4d18aa824,0,0xc50c31850c30c2103081),(2,0x706760a040302,0x158381606138084c09198fc0605,0,0x677391c,0x3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_107 : Zc rawTarget (b8_107.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_107 (by decide +kernel)
def b8_108 : List PaidPack.RowData := [(1,0x7067605030223,0x1c093c47c350686466105c23c44170500c0437,0x80a85aba503f0301424,0x3391e,0x2442c420a1871850c40c3081),(1,0x706760504030212,0xf0282a0e0110016351b9c80605,0x70804180a,0,0x103081),(1,0x7060504030277,0x1c04de23e2b8406a081a034188f1b8cc05a61100c2405,0x3f05aba0898cc81824,0x33b1f,0x2880482461c6144083081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_108 : Zc rawTarget (b8_108.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_108 (by decide +kernel)
def b8_109 : List PaidPack.RowData := [(1,0x7060a7804030223,0x1c53db452370d808fcb8018884005,0x580a11e,0x33920,0xc5102041),(1,0x7060a04030279,0x1a8098353a1b1b8081c0c0182c6a0f108b812051f69c0c01,0x12dae0a3957de71e,0x121,0x71872060c50c4103041081041),(2,0x7067db6050402,0x60456b23d888320e3485c3a201ce00043a,0x6e129af05,0x6833f9e,0x71840c2045)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_109 : Zc rawTarget (b8_109.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_109 (by decide +kernel)
def b8_110 : List PaidPack.RowData := [(1,0x706b6050a040223,0x5c0394e223f070040307814f637,0x251641440,0x5933fa1,0x41c60c5081),(1,0x706b60a040212,0x2f00d110081c0c07884107b048df52053e8fc0601,0x950503b5c100a,0,0x1861840c5105102103081),(2,0x706050a0403a4,0xac383e05940320f10854203a09838fa17,0,0xd1e8a4d9e,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_110 : Zc rawTarget (b8_110.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_110 (by decide +kernel)
def b8_111 : List PaidPack.RowData := [(1,0x7067d050a030223,0x1c09a9c6e020183c5c15110241a0c,0x1ea0a,0x24f9f,0x840c1),(1,0x7067d0a04030212,0x1815f0cc267d0313840020580c1c05,0x76b928100a,0x251a3,0x1451070c6081),(1,0x706050a0403027e,0x7e09a9c16370181d707d100f81c05,0x53c1164,0x253a0,0x5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_111 : Zc rawTarget (b8_111.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_111 (by decide +kernel)
def b8_112 : List PaidPack.RowData := [(2,0x706050403a4,0xc0382f0d11474291d9ec04190b0382e120803c940b,0x3fc480d,0x6974922,0x182141084083081),(1,0x7067d05030223,0x38130d0dc040f068640e29172e044140b80c12f1,0x1321506c841424,0x123,0x1811470c4043041081),(1,0x7067d0504030212,0x300aae8260e010fc0a7d018506e0c,0xdeaa806ae0a,0x313a5,0x1441c10c6081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_112 : Zc rawTarget (b8_112.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_112 (by decide +kernel)
def b8_113 : List PaidPack.RowData := [(1,0x706050403027e,0x3f2e0e40d0d02c0409038b81813070a54a050a00c1e3a,0x1b214d832ae24,0x124,0x411c51851010c2041),(1,0x1b060a04030212,0x9848e00d010381803040847b97058146015170f80c01,0x5904d96cc08,0x18a,0x4183143103081),(1,0x706050a04400223,0x3f37c1d6311070042d31014f637,0x48a70f164aa03,0x2d3a6,0x2061440c7081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_113 : Zc rawTarget (b8_113.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_113 (by decide +kernel)
def b8_114 : List PaidPack.RowData := [(1,0x70685050a040302,0x7e5c29cfa0b1d00840030e04c1c05,0x53c1040,0x34f2a,0x3142101),(1,0x7068505040302,0x3f2e026120586c140206830122e038394a720280c1e3a,0x1360c921000764,0,0x61450840840820c2041),(1,0x7060a0403022341,0x170a70e0086606078880605,0x6d0195648f5,0x257a8,0x7146103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_114 : Zc rawTarget (b8_114.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_114 (by decide +kernel)
def b8_115 : List PaidPack.RowData := [(1,0x7060a04030241,0x3b01065c0cc17818422907820f605110040609,0x12db8f490100a,0x3172c,0x6201047185045181141103081041),(1,0x7050a0403022322,0x38a71d08426b8018881e05,0x1d00624,0x16a96ea751a6,0x80470c6142044),(1,0x706050a04030222,0x7e5c29c16e9bd03c5c3a038201c05,0xc0c1f9d0111e,0x1aa,0x461440c2047)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_115 : Zc rawTarget (b8_115.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_115 (by decide +kernel)
def b8_116 : List PaidPack.RowData := [(1,0x7050a04030222,0x1700b0b82754a00997c0a181700c1e3a,0x621200ce86128b8e3c0c,0x65ad12e92e84c438d76b759ab,0x95132074910c64031433c43833423012ca),(1,0xb106050a04030223,0x1c1b8857012078880605,0x539b44859,0x2d7a9,0x6084143081),(1,0xb106050a040302,0x4c243d1702c142d06085a4203f0383872c480c0a3a,0x5012020b34f,0x18c,0x30c51840c2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_116 : Zc rawTarget (b8_116.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_116 (by decide +kernel)
def b8_117 : List PaidPack.RowData := [(1,0x706050a04030266,0x1c2e0106441970b88426061602c2205,0x11e0604df264,0,0x5103081),(1,0x7060a0403021243,0x98300d71100d41621180e41c05,0x4c0e4b,0,0x3081),(1,0x7060a44040302,0x781a0b1d864420e0484c520602808100f178fc0601,0x11e0402414db,0x31b2f,0x1021440c70860c1081043081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_117 : Zc rawTarget (b8_117.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_117 (by decide +kernel)
def b8_118 : List PaidPack.RowData := [(1,0x7060a0403021266,0x1f8306a210c8dc0408071002205,0x4c204b,0,0x3081),(1,0x7060a04030266,0x1ec5c9d0586c040f048383221098191020d3814103f,0x23c4b393cc10d7,0x261af,0x1860452010c10c41440c2047),(1,0x60a04030212ca,0x98481a3b010b8180307838103d058244205180f80206,0x6b840100a2529ecc07,0,0x80420871851010c2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_118 : Zc rawTarget (b8_118.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_118 (by decide +kernel)
def b8_119 : List PaidPack.RowData := [(1,0x706050403022b,0x11039030202a1a360142629090d05c0c310b5dc01,0x9d275a90408,0x2e,0x81105146104103081),(1,0x706050403022a23,0x7e0e04c1a0c1985170070900c1e05,0x9c24,0x1b0,0x2043),(1,0x70605040302d4,0x1c261b078484403028df3a3300820fc0c06828126c,0x18429758060243408,0,0x481c1186144103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_119 : Zc rawTarget (b8_119.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_119 (by decide +kernel)
def b8_120 : List PaidPack.RowData := [(1,0x1b07050403022322,0x170a7b6834521a0b870361201888d805,0x1884954,0,0xc3081),(1,0x1b070504030222,0x17c06055c06c5c120585c729dd5021406c,0x1984a34231032a822,0x36048,0x1042051c41462891440c1081),(1,0x70605040302d6,0x7e09bc4140d478306e081981c24011100c0405,0x2408026db6c060681059,0,0x2089202187185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_120 : Zc rawTarget (b8_120.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_120 (by decide +kernel)
def b8_121 : List PaidPack.RowData := [(1,0x70605d7040302,0x702f09068161b0b8086813040386619390045a3a,0x55c182408020136d,0,0x31c60c5103041081),(1,0x7870605030223,0x1c198dc1e150c8b436b844008440a0b929e209,0x2642098b8cec1824,0x131,0x70c3183204144083081),(1,0x787060504030212,0xf03816151f9000437050440605,0x70804140c,0,0x103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_121 : Zc rawTarget (b8_121.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_121 (by decide +kernel)
def b8_122 : List PaidPack.RowData := [(1,0x7060504030288,0x1f8721b1b8081e070c8b510571987044170a129e209,0x13b11262e29bb98301424,0x132,0x924920a187185103081),(1,0x7d8060504030223,0x5c04c187e0e0cc0c22018484205,0x40120c,0,0x3081),(1,0x70605040302d9,0xc0702f0917c6a13060b416211a0206605391280c88,0x1c9a82ba18eee09,0,0x1c6041105103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_122 : Zc rawTarget (b8_122.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_122 (by decide +kernel)
def b8_123 : List PaidPack.RowData := [(1,0x7da0605040302,0xfc2f0982c420709220180d14838381a0280c1e3a,0x9b065e41544111004978,0,0x91c81c61440c2041),(1,0x7db0605040302,0xf0e1103e05828042c178301a340403860050d00c023a,0x63065ec0e0a320251d7a,0,0x91c81c6105103042081),(1,0x705040302222c,0x28be0f1d05c0a393ea807e295c0481221,0x8462115f8e97d121840c51,0,0xa144144049108107185103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_123 : Zc rawTarget (b8_123.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_123 (by decide +kernel)
def b8_124 : List PaidPack.RowData := [(1,0x7060504400241,0x174447e178305a0ec695c0a29da9ec0437,0x6c868aa0d045fc485a,0,0x6082088207185103081),(1,0x7050440022322,0x37cf6221685cba212f8154a0d4e95cc43a,0x3a1841b540195dc224,0,0x50481c61411010c1081),(1,0x7060504400222,0x1f8521a1137db85d060141c2f01294c43a,0x1d0c289045fcb456,0,0x1431431431c51861410440c2081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_124 : Zc rawTarget (b8_124.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_124 (by decide +kernel)
def b8_125 : List PaidPack.RowData := [(1,0x70504400222,0x1be220bb700a5d2fd681a624ea94423a,0x243080ce9541fa24af7f,0x1a63292f65b1,0x14e1472471861861882023423021c62c61411010ca081),(1,0x7060504022d23,0x37c665d0701cf61952a3cbe570b8b40462,0x1820b2560696af801,0xcdb2,0x61442832070462451040c1081),(1,0x706bd0504030241,0xb83c4720c3f088056f050dc2605,0x4810,0,0x81)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_125 : Zc rawTarget (b8_125.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_125 (by decide +kernel)
def b8_126 : List PaidPack.RowData := [(1,0x706bd04030241,0x1278dc85e0c3d8a437710adbc44050500c6e02,0x26164006c382024,0,0x1c1046143103081),(1,0x7050403022241,0x2747e3b0b8b0107b1481444035c048423a,0x6c24c51c111d30261288900c0c,0x35133,0xe2033463060cb0c32832481c60c5103081),(1,0x7060504dc0241,0x5d06888767e17830060e2b8200a29009ec0437,0x91b21a829641582,0,0x870821850840c2081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_126 : Zc rawTarget (b8_126.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_126 (by decide +kernel)
def b8_127 : List PaidPack.RowData := [(1,0x7bd0504030222,0x586c2ea0048b0be03028b8240d07ae0423a,0x31444806128bbb0622,0x1b3,0x82470460850840c2041),(1,0x7dd0504030223,0xfc1c068a47e0903830060f5c08824050d84c6e21,0x70840818401830c224,0,0x481c61451020c2041),(1,0x706bc0504030223,0x711e370100d707e110e41e05,0x132400f00ec809,0x2f5b3,0x1881440c7081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_127 : Zc rawTarget (b8_127.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_127 (by decide +kernel)
def b8_128 : List PaidPack.RowData := [(1,0x706de0504030223,0x1c3d82a3cf106009707e090881e05,0x1840861b0a24,0,0x5103081),(1,0x7050403a62322,0x1c1f8156e291d5a548220b848c421,0x21140442445146300c,0x363b4,0x1462040c310714614a1051030c9081),(1,0x7050442022322,0x38291f85f600571b7c448f2e988423a,0x7406d504461c3891120c,0,0x71891481c3183145145103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_128 : Zc rawTarget (b8_128.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_128 (by decide +kernel)
def b8_129 : List PaidPack.RowData := [(1,0x7de050403022322,0xb8d83107f1e0b8704222078287405,0x22c1818483f,0x1b4,0x1440c2046),(1,0xd307050403022322,0xe3981ac4078e852b8090882e09,0xc474c40184954,0x1b5,0x7185103081),(1,0x7050403029022,0x1700d148b81e3a1081434a00d888301701e787e09,0x34453d311d31261288900d59,0x134,0x80cc18b18a0c92071831440c30c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_129 : Zc rawTarget (b8_129.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_129 (by decide +kernel)
def b8_130 : List PaidPack.RowData := [(1,0xb1070504030222,0x9848520b0b8f4125f01814fa0d5c0281e3a,0x2a07430988a2eec44faa850,0x6df6da9,0x734730b2872471081c4185103081),(1,0x7050403a622,0x1f0161717189165f028202475148ead221,0x9044ee28c60188a,0x35735,0x62471461480410410410441041041031010410820820c2041),(1,0x70504420222,0x161717016b45d2fb9810624eb7c423a,0xaa088c2403a2270e0c,0xd61a09db8,0x83081471441041040c61822c22821442440410410c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_130 : Zc rawTarget (b8_130.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_130 (by decide +kernel)
def b8_131 : List PaidPack.RowData := [(1,0x7de0504030222,0x280161717024265f028201e75092e0423a,0x6203444443f309470c0c,0x375b9,0x24b1881c61421020ca081041),(1,0xd3070504030222,0x98a4161704820245f028e45c3dd9ae01e3a,0x6a81d0c26228e2a880c,0xdeef35dbb,0x534530b2481471431850c4283042041),(1,0x706e40504030223,0xe3c6da0d061f97012110080605,0x18b0808ada09,0,0x5103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_131 : Zc rawTarget (b8_131.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_131 (by decide +kernel)
def b8_132 : List PaidPack.RowData := [(1,0xb1060504030290,0x151984c7af1443481a0a0623c041c0d68424220280c6e0f,0x18c125381059,0,0x82102145103081),(1,0x70605b004030223,0x2e1e20d4b00838220504c6e05,0x543c03055903459,0x2f7b6,0x91c6205103081),(1,0x706b004030223,0xe0cc26120781406025c06c3222068280c09,0x8b4140060a2cc915aee,0x2f7b7,0x918b2440c30c920a1c6185103103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_132 : Zc rawTarget (b8_132.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_132 (by decide +kernel)
def b8_133 : List PaidPack.RowData := [(1,0x7e50504030223,0xe0cc260f1d0141a1b5c05c442101849e209,0xe104030c2222cde71a24,0,0x82452070c30c81c61c6141103103081),(1,0x70605b0040302,0x3f04c240b04034140c038385c050100c023a,0xb45b018082cab41524,0x31d79,0x514808718a242141044043081),(1,0x706b0040302,0x2f098280c19068081029070145c120580c1e01,0x2c822d0af052b40724,0x31f79,0x61c71c61071ca1822441c10410480410410431c6143103081041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_133 : Zc rawTarget (b8_133.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_133 (by decide +kernel)
def b8_134 : List PaidPack.RowData := [(1,0x7e505040302,0x2f09034161710821400e14a200a721700c1e3a,0xa2088100c36e340779,0,0x1451861451862051c2181045041041041043183143103081041),(1,0x706054404030243,0xf04c1815070c016211c8dce405,0x21d01,0x191,0x3081),(1,0x7060544030243,0x1306ba0022c0f0381971018205c300a8441605090f84206,0x4c382107,0,0x40c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_134 : Zc rawTarget (b8_134.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_134 (by decide +kernel)
def b8_135 : List PaidPack.RowData := [(1,0x1807060504030243,0x33075b436201f8300a351c8845c37,0x1104c2064,0,0x103081),(1,0x706058604030212,0x78160c070c04213089c86e05,0x1c2018086b1e10,0,0x185103081),(1,0x7060586040302,0x380984816023d84418340d0bf2c0e0d9c80a3a,0x30113508404b990,0x35f36,0x72471831431080410c2081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_135 : Zc rawTarget (b8_135.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_135 (by decide +kernel)
def b8_136 : List PaidPack.RowData := [(1,0x180605040302ca,0x6e876350103416970604c3421040380bb90a8f80237,0x2015925ae44b210,0x192,0x1c7203183141103081),(1,0x7060504e6030212,0x3c300a84c1c10010fc0a35019c86e0c,0x181551,0,0x3081),(1,0x7450504030212,0x1e0682c76190b8b0260a0701410400100c023a,0x24100c055ed2222,0x1be,0x62060c71030c61451010c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_136 : Zc rawTarget (b8_136.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_136 (by decide +kernel)
def b8_137 : List PaidPack.RowData := [(1,0x74505040302,0x4c160d17064360a0705c10021780c7401,0x32088100c052441b7b,0x6fcd24f,0x51461862051862c51471060410410410410432860c50c9103081041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb8_137 : Zc rawTarget (b8_137.map (PaidPack.root sizes words 8)) := by
  exact PaidPack.batch (prev := level7.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok7) b8_137 (by decide +kernel)
def level8 : List Zh := (b8_0.map (PaidPack.root sizes words 8)) ++ ((b8_1.map (PaidPack.root sizes words 8)) ++ ((b8_2.map (PaidPack.root sizes words 8)) ++ ((b8_3.map (PaidPack.root sizes words 8)) ++ ((b8_4.map (PaidPack.root sizes words 8)) ++ ((b8_5.map (PaidPack.root sizes words 8)) ++ ((b8_6.map (PaidPack.root sizes words 8)) ++ ((b8_7.map (PaidPack.root sizes words 8)) ++ ((b8_8.map (PaidPack.root sizes words 8)) ++ ((b8_9.map (PaidPack.root sizes words 8)) ++ ((b8_10.map (PaidPack.root sizes words 8)) ++ ((b8_11.map (PaidPack.root sizes words 8)) ++ ((b8_12.map (PaidPack.root sizes words 8)) ++ ((b8_13.map (PaidPack.root sizes words 8)) ++ ((b8_14.map (PaidPack.root sizes words 8)) ++ ((b8_15.map (PaidPack.root sizes words 8)) ++ ((b8_16.map (PaidPack.root sizes words 8)) ++ ((b8_17.map (PaidPack.root sizes words 8)) ++ ((b8_18.map (PaidPack.root sizes words 8)) ++ ((b8_19.map (PaidPack.root sizes words 8)) ++ ((b8_20.map (PaidPack.root sizes words 8)) ++ ((b8_21.map (PaidPack.root sizes words 8)) ++ ((b8_22.map (PaidPack.root sizes words 8)) ++ ((b8_23.map (PaidPack.root sizes words 8)) ++ ((b8_24.map (PaidPack.root sizes words 8)) ++ ((b8_25.map (PaidPack.root sizes words 8)) ++ ((b8_26.map (PaidPack.root sizes words 8)) ++ ((b8_27.map (PaidPack.root sizes words 8)) ++ ((b8_28.map (PaidPack.root sizes words 8)) ++ ((b8_29.map (PaidPack.root sizes words 8)) ++ ((b8_30.map (PaidPack.root sizes words 8)) ++ ((b8_31.map (PaidPack.root sizes words 8)) ++ ((b8_32.map (PaidPack.root sizes words 8)) ++ ((b8_33.map (PaidPack.root sizes words 8)) ++ ((b8_34.map (PaidPack.root sizes words 8)) ++ ((b8_35.map (PaidPack.root sizes words 8)) ++ ((b8_36.map (PaidPack.root sizes words 8)) ++ ((b8_37.map (PaidPack.root sizes words 8)) ++ ((b8_38.map (PaidPack.root sizes words 8)) ++ ((b8_39.map (PaidPack.root sizes words 8)) ++ ((b8_40.map (PaidPack.root sizes words 8)) ++ ((b8_41.map (PaidPack.root sizes words 8)) ++ ((b8_42.map (PaidPack.root sizes words 8)) ++ ((b8_43.map (PaidPack.root sizes words 8)) ++ ((b8_44.map (PaidPack.root sizes words 8)) ++ ((b8_45.map (PaidPack.root sizes words 8)) ++ ((b8_46.map (PaidPack.root sizes words 8)) ++ ((b8_47.map (PaidPack.root sizes words 8)) ++ ((b8_48.map (PaidPack.root sizes words 8)) ++ ((b8_49.map (PaidPack.root sizes words 8)) ++ ((b8_50.map (PaidPack.root sizes words 8)) ++ ((b8_51.map (PaidPack.root sizes words 8)) ++ ((b8_52.map (PaidPack.root sizes words 8)) ++ ((b8_53.map (PaidPack.root sizes words 8)) ++ ((b8_54.map (PaidPack.root sizes words 8)) ++ ((b8_55.map (PaidPack.root sizes words 8)) ++ ((b8_56.map (PaidPack.root sizes words 8)) ++ ((b8_57.map (PaidPack.root sizes words 8)) ++ ((b8_58.map (PaidPack.root sizes words 8)) ++ ((b8_59.map (PaidPack.root sizes words 8)) ++ ((b8_60.map (PaidPack.root sizes words 8)) ++ ((b8_61.map (PaidPack.root sizes words 8)) ++ ((b8_62.map (PaidPack.root sizes words 8)) ++ ((b8_63.map (PaidPack.root sizes words 8)) ++ ((b8_64.map (PaidPack.root sizes words 8)) ++ ((b8_65.map (PaidPack.root sizes words 8)) ++ ((b8_66.map (PaidPack.root sizes words 8)) ++ ((b8_67.map (PaidPack.root sizes words 8)) ++ ((b8_68.map (PaidPack.root sizes words 8)) ++ ((b8_69.map (PaidPack.root sizes words 8)) ++ ((b8_70.map (PaidPack.root sizes words 8)) ++ ((b8_71.map (PaidPack.root sizes words 8)) ++ ((b8_72.map (PaidPack.root sizes words 8)) ++ ((b8_73.map (PaidPack.root sizes words 8)) ++ ((b8_74.map (PaidPack.root sizes words 8)) ++ ((b8_75.map (PaidPack.root sizes words 8)) ++ ((b8_76.map (PaidPack.root sizes words 8)) ++ ((b8_77.map (PaidPack.root sizes words 8)) ++ ((b8_78.map (PaidPack.root sizes words 8)) ++ ((b8_79.map (PaidPack.root sizes words 8)) ++ ((b8_80.map (PaidPack.root sizes words 8)) ++ ((b8_81.map (PaidPack.root sizes words 8)) ++ ((b8_82.map (PaidPack.root sizes words 8)) ++ ((b8_83.map (PaidPack.root sizes words 8)) ++ ((b8_84.map (PaidPack.root sizes words 8)) ++ ((b8_85.map (PaidPack.root sizes words 8)) ++ ((b8_86.map (PaidPack.root sizes words 8)) ++ ((b8_87.map (PaidPack.root sizes words 8)) ++ ((b8_88.map (PaidPack.root sizes words 8)) ++ ((b8_89.map (PaidPack.root sizes words 8)) ++ ((b8_90.map (PaidPack.root sizes words 8)) ++ ((b8_91.map (PaidPack.root sizes words 8)) ++ ((b8_92.map (PaidPack.root sizes words 8)) ++ ((b8_93.map (PaidPack.root sizes words 8)) ++ ((b8_94.map (PaidPack.root sizes words 8)) ++ ((b8_95.map (PaidPack.root sizes words 8)) ++ ((b8_96.map (PaidPack.root sizes words 8)) ++ ((b8_97.map (PaidPack.root sizes words 8)) ++ ((b8_98.map (PaidPack.root sizes words 8)) ++ ((b8_99.map (PaidPack.root sizes words 8)) ++ ((b8_100.map (PaidPack.root sizes words 8)) ++ ((b8_101.map (PaidPack.root sizes words 8)) ++ ((b8_102.map (PaidPack.root sizes words 8)) ++ ((b8_103.map (PaidPack.root sizes words 8)) ++ ((b8_104.map (PaidPack.root sizes words 8)) ++ ((b8_105.map (PaidPack.root sizes words 8)) ++ ((b8_106.map (PaidPack.root sizes words 8)) ++ ((b8_107.map (PaidPack.root sizes words 8)) ++ ((b8_108.map (PaidPack.root sizes words 8)) ++ ((b8_109.map (PaidPack.root sizes words 8)) ++ ((b8_110.map (PaidPack.root sizes words 8)) ++ ((b8_111.map (PaidPack.root sizes words 8)) ++ ((b8_112.map (PaidPack.root sizes words 8)) ++ ((b8_113.map (PaidPack.root sizes words 8)) ++ ((b8_114.map (PaidPack.root sizes words 8)) ++ ((b8_115.map (PaidPack.root sizes words 8)) ++ ((b8_116.map (PaidPack.root sizes words 8)) ++ ((b8_117.map (PaidPack.root sizes words 8)) ++ ((b8_118.map (PaidPack.root sizes words 8)) ++ ((b8_119.map (PaidPack.root sizes words 8)) ++ ((b8_120.map (PaidPack.root sizes words 8)) ++ ((b8_121.map (PaidPack.root sizes words 8)) ++ ((b8_122.map (PaidPack.root sizes words 8)) ++ ((b8_123.map (PaidPack.root sizes words 8)) ++ ((b8_124.map (PaidPack.root sizes words 8)) ++ ((b8_125.map (PaidPack.root sizes words 8)) ++ ((b8_126.map (PaidPack.root sizes words 8)) ++ ((b8_127.map (PaidPack.root sizes words 8)) ++ ((b8_128.map (PaidPack.root sizes words 8)) ++ ((b8_129.map (PaidPack.root sizes words 8)) ++ ((b8_130.map (PaidPack.root sizes words 8)) ++ ((b8_131.map (PaidPack.root sizes words 8)) ++ ((b8_132.map (PaidPack.root sizes words 8)) ++ ((b8_133.map (PaidPack.root sizes words 8)) ++ ((b8_134.map (PaidPack.root sizes words 8)) ++ ((b8_135.map (PaidPack.root sizes words 8)) ++ ((b8_136.map (PaidPack.root sizes words 8)) ++ (b8_137.map (PaidPack.root sizes words 8))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem ok8 : Zc rawTarget level8 := Za hb8_0 (Za hb8_1 (Za hb8_2 (Za hb8_3 (Za hb8_4 (Za hb8_5 (Za hb8_6 (Za hb8_7 (Za hb8_8 (Za hb8_9 (Za hb8_10 (Za hb8_11 (Za hb8_12 (Za hb8_13 (Za hb8_14 (Za hb8_15 (Za hb8_16 (Za hb8_17 (Za hb8_18 (Za hb8_19 (Za hb8_20 (Za hb8_21 (Za hb8_22 (Za hb8_23 (Za hb8_24 (Za hb8_25 (Za hb8_26 (Za hb8_27 (Za hb8_28 (Za hb8_29 (Za hb8_30 (Za hb8_31 (Za hb8_32 (Za hb8_33 (Za hb8_34 (Za hb8_35 (Za hb8_36 (Za hb8_37 (Za hb8_38 (Za hb8_39 (Za hb8_40 (Za hb8_41 (Za hb8_42 (Za hb8_43 (Za hb8_44 (Za hb8_45 (Za hb8_46 (Za hb8_47 (Za hb8_48 (Za hb8_49 (Za hb8_50 (Za hb8_51 (Za hb8_52 (Za hb8_53 (Za hb8_54 (Za hb8_55 (Za hb8_56 (Za hb8_57 (Za hb8_58 (Za hb8_59 (Za hb8_60 (Za hb8_61 (Za hb8_62 (Za hb8_63 (Za hb8_64 (Za hb8_65 (Za hb8_66 (Za hb8_67 (Za hb8_68 (Za hb8_69 (Za hb8_70 (Za hb8_71 (Za hb8_72 (Za hb8_73 (Za hb8_74 (Za hb8_75 (Za hb8_76 (Za hb8_77 (Za hb8_78 (Za hb8_79 (Za hb8_80 (Za hb8_81 (Za hb8_82 (Za hb8_83 (Za hb8_84 (Za hb8_85 (Za hb8_86 (Za hb8_87 (Za hb8_88 (Za hb8_89 (Za hb8_90 (Za hb8_91 (Za hb8_92 (Za hb8_93 (Za hb8_94 (Za hb8_95 (Za hb8_96 (Za hb8_97 (Za hb8_98 (Za hb8_99 (Za hb8_100 (Za hb8_101 (Za hb8_102 (Za hb8_103 (Za hb8_104 (Za hb8_105 (Za hb8_106 (Za hb8_107 (Za hb8_108 (Za hb8_109 (Za hb8_110 (Za hb8_111 (Za hb8_112 (Za hb8_113 (Za hb8_114 (Za hb8_115 (Za hb8_116 (Za hb8_117 (Za hb8_118 (Za hb8_119 (Za hb8_120 (Za hb8_121 (Za hb8_122 (Za hb8_123 (Za hb8_124 (Za hb8_125 (Za hb8_126 (Za hb8_127 (Za hb8_128 (Za hb8_129 (Za hb8_130 (Za hb8_131 (Za hb8_132 (Za hb8_133 (Za hb8_134 (Za hb8_135 (Za hb8_136 (hb8_137)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def b9_0 : List PaidPack.RowData := [(2,0x7060504030208,0x3c1d0e04c1c110d83434100c8600c090b858240f058040602,0xa018241007030140801,1,0x920a2432070821851040c3081),(2,0x7060b05040302,0x601d0e0f0260d1b8080629110d432120b0bc763a1c85c581a,0x341007030582a140184c0212088401e0e,0x100602,0x4830cf39134330b40b289207046046045103103081),(2,0x706050403020d,0x300e870263d148881a0a0c8b80c2f008582e120183c162c,0x9018183e100f0740e01,0,0x2480881820c31c7186142103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_0 : Zc rawTarget (b9_0.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_0 (by decide +kernel)
def b9_1 : List PaidPack.RowData := [(2,0x7060504031113,0x1c1e1c81c1a05920040f110fcf63b0c858c414228182e4a,0x70481b0808c220d,0x803c1c0d0602c14090401c0c05,0x4d24503ce34c14504b0ca1c71462451010c2201),(2,0x7060504032413,0x601c4204cba1b1121432171d048160f0b1287645030305e0d,0xe090362b150a4100d,0x180b8582a140981c2411,0x4503ce18d04630420b1ca242046145103081),(2,0x1a070605040213,0x2042c1c27a744448079a412170e9ec8a324f0645e2d,0x20098701e1a00c1007198c82609,0x74381b0d04c1019,0x133123111c340828f2ce28a24d2071851040c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_1 : Zc rawTarget (b9_1.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_1 (by decide +kernel)
def b9_2 : List PaidPack.RowData := [(2,0x706050a04030213,0x561c09920a019080843a0f3e8882e39,0x34258340e4a,0x3e1e0d8500e02,0x2ca245207084183081),(2,0x1b07060504030213,0x3015870721a0d920a0191b0745e12111140617,0x40249a4c,0x110844009,0x207185103081),(1,0x706050403021315,0xe330982c2aa50d80c0a0f110ec8a0c090341221,0x10038020d8344003,0x541423,0x10714a1890850c11061040c11451450481010c2041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_2 : Zc rawTarget (b9_2.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_2 (by decide +kernel)
def b9_3 : List PaidPack.RowData := [(1,0x7060504030215,0x554c330982c761b018141e0711040240c06a941221,0x20381b018340420,0x421e0e0581628138984a24,0x61514061431051850c43c208208208208204e04618104d04104208208710318c14b144283049082201),(1,0x706050403021323,0xfcaa1984c160a03a941a1b0c83c44020900c2e09,0x20070400803004041b0680c485f,0x5c1c29,0x1052c510c18f2ce2862432081451031871c60cd143103081),(1,0x706050403021312,0x1e1c0481a0b190881810098d042a8201c80605,0x70100903004041b100341410,0x7c3a180803c562a,0x121511902cf3841062892081450421871c63450c4303081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_3 : Zc rawTarget (b9_3.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_3 (by decide +kernel)
def b9_4 : List PaidPack.RowData := [(2,0x706051404030211,0x158f01c191f874240f1a8e43417,0x67331942c0a,0x5e2e168b00a06,0xb2892051031c6081),(2,0x7060514040302,0xc03a2f09868902c068a41c190b0482e3507808063a,0x8038182a6c0b0280269088901e68,0x198c86230,0x4500cf0cd30b2c820a243207381181181045103103081),(2,0x7060504030216,0x1d0e04c1a100c83c421609039103a018242e2c,0xa39818e4240f1b80e01,0x371b0d40e34,0xe24d20618c0832c31c7186285082103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_4 : Zc rawTarget (b9_4.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_4 (by decide +kernel)
def b9_5 : List PaidPack.RowData := [(2,0x1a070605040211,0x160e19c20620305c3a7b3483c585f0c93c222d,0xe6461c078ea08038cc6409,0x1e8f0763a1c8e01030,0x1205140128908f08e34620820c1c61440c30822c1),(2,0x706370504030211,0x563c0704186020c84c0c1d1a8e43417,0x24ca7e,0x41200fc7c05,0x2071850c2101),(2,0x7063704030211,0x1d1783852020183da83f3105c2612688cc0ccc1a8641a1a,0xe620069982c03,0x219087235,0x2842441840822030c51040c7081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_5 : Zc rawTarget (b9_5.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_5 (by decide +kernel)
def b9_6 : List PaidPack.RowData := [(2,0x1b070604030211,0x705e3d072207c100786c06626b0fc2e70160740c330c8681a01,0x1020ce682,0x1148809,0x70860420420c4143081),(1,0x70605040302110e,0x4c24111a038060f028207e150a0d40c0c6b0344201,0x12673286c400a,0x305846,0x30c61022441810c50c32011040470c1081),(1,0x706050403020e,0xa0447e0c018142a35310382612040100c191a0344201,0x3682012670d828ca20,0xf8760d251249047,0x51060c51081841443c33820820820820820411410410813410820870c614c10b1010ca082241)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_6 : Zc rawTarget (b9_6.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_6 (by decide +kernel)
def b9_7 : List PaidPack.RowData := [(1,0x706050403021123,0xfc1c6b84c240e0781c1a191fae014177380c0c02,0x200c65009b4360a068800624,0x221087e3c070d8622d27134984b,0x5c61c659511425324b48a2861910500892073c638d144303081),(1,0x706050403021112,0x1c1c8260d1f8d0060e060ec24051a8f84206,0xce09100200c650086c148d,0x1001e33,0x908a0c334224514520820c1470861830cb0851020c2081),(1,0x7060403021112,0xf1c8760c1a818060f0283826081f90024191a0344201,0x1b412670d828ca20,0x1e8406e2f29144a04f,0x1441c610510f08208208208104504138108208634310510c0c208b0c614410a0c9082048041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_7 : Zc rawTarget (b9_7.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_7 (by decide +kernel)
def b9_8 : List PaidPack.RowData := [(2,0x7060504250224,0x810b071085d08834200f0c8e83a12168b00c090b84d3a01,0x164702b4a0c81207,0x2a9502253,0x8b0c11c314a186245145103081201),(2,0x706052604030224,0x3015a100c2001848741d088bc1a0c,0x95158212407,0x2b9582453,0x92051031c2046),(2,0x7060526040302,0x1807426880d06d0a02090641c11068585e170a0e8060f,0x994b818200a03a600269148912c92,0x2d968b258,0x4500cf0cd30b1ca2481c70ce046046045103103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_8 : Zc rawTarget (b9_8.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_8 (by decide +kernel)
def b9_9 : List PaidPack.RowData := [(2,0x7064905040302,0xc03a1c0984910a70684006191e86c44060b0bc023a1c85c342c,0x262780c07410401201091393a9c,0xba5c,0xe1c734c2cb08a2091c81c6181141103081),(2,0x1a070605040224,0x810b071004f088353a0f16040323a0e8b412060b8d4f68f,0x205638198c81207,0x2f9782658,0x22c304a1c3186185149103081201),(2,0x706370504030224,0x180ad0824098d40c82068745e0c090407403,0x56a10801c48a0,0x6331184c035,0x2ca0c91881440c7081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_9 : Zc rawTarget (b9_9.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_9 (by decide +kernel)
def b9_10 : List PaidPack.RowData := [(2,0x4e060504030224,0xc03a1201974320f1d03434820b0445e060105c261b,0x4a60400806a540659,0x198ca64,0x2c52891072070c31851030c3081),(2,0x6050a04030224,0xe871085d538085c19078e842160903510060484c2e2c,0x1272068413ca81029c5a07,0x3419cc214,0xe28d24924c20108510b082087046144043081),(1,0x706050403022423,0x7e0e0cc260d03be46e0c01849708f7d0e41e05,0x183c2b008201a1b048800624,0x19cc8622f85cb8362c958aa6d361acd469,0x56991c61585c95892492c55544c14822894481c64053c438334c081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_10 : Zc rawTarget (b9_10.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_10 (by decide +kernel)
def b9_11 : List PaidPack.RowData := [(1,0x706050403022412,0x3c38060d406057e0446e1209821f434200641a01,0x800c070f0ac02080d8241410,0x1a0ca181b96cde6e,0x1122434440c72d01c71ca1013c224e0c81c318d143103303081),(2,0x70605040228,0x204386922974321d3d8453a42019882e2c,0x10b91c004563a192e07842,0x753a1cce471380e03419,0x4d245014428f24510a2441443832081861451082083482083081c61851020c22c1),(2,0x706050428,0x40870f6220080c2a7d2e8393a6206914d2b5,0x20563a,0x10e8642a11068240a00fe7e3e9f0f67a3c9e0ee76,0x5544d20510d03c138334c04b2890820481c6144)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_11 : Zc rawTarget (b9_11.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_11 (by decide +kernel)
def b9_12 : List PaidPack.RowData := [(2,0x1a070605046b02,0x1e0b071764f1123c30690485c3a7b07004320f192785a3a,0x2300c801e0401c666b6aae07009,0x1107b,0x4a38130b2812891081c618114d103081),(2,0x1a070637050402,0x2042c2f5d93c44190ba74d21d3d838fa35062785a3a,0x3c08038ccd609202807013,0x1269248a411e8e46a31167c382291239,0x180415d62950c12542011c60d34814501443c338234130b),(2,0x1a070605047302,0x2042c1c17908f67d2a8601c9d0c8b43a4f110245817069a41e3a,0x1007e0319878101335b7c7032,0x1287d,0xa2cd10a2482070c610510c0c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_12 : Zc rawTarget (b9_12.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_12 (by decide +kernel)
def b9_13 : List PaidPack.RowData := [(2,0x1a075e050402,0x815c5389eda4e8881e17a99540a69168e812a13d934be8f,0x31dae40700cd9832,0x130974b255167e,0x34c0c30c30c41072c60c310a1071891442040440810c3081081),(2,0x1a070605047502,0x4085838b211004124f0b8753a5f0c8b1422d07840f637,0x101ba086b8ccd60973ae47007,0x7f,0x14b04a2492071c118504c103081),(2,0x70605043a02,0x1021c2e88832173d9a41c9d0c0741845310b47a3a,0x2002dd3d0d46c03,0x28942a04fa793a9c4da55189a4c9787419,0x5955131121d14043c71c538404d04614530404b0422840c2242042201)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_13 : Zc rawTarget (b9_13.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_13 (by decide +kernel)
def b9_14 : List PaidPack.RowData := [(2,0x1a070605780402,0x102160e044d65b4e8886e0c0c8b43a4f0723c200d0b9a4583a,0x12d723078103335bc47032,0x14ca55226d4680,0x29010f0ce2481451c31843453042c3041081),(2,0x1a0706050a0402,0xb070232d110242e1d3d838fa19078d45a3a,0x248a3335821aea75cae87007,0x152a84e2354e81,0x44b40a0471c62483c704638d04c1440c1081),(2,0x1a06050a0402,0xb070fa7b0485c3a06348049e19078b4442c,0x4a1f84d4e455d9180eba,0x2b558ab522752c8e55208e21b,0x51348518624544314219018f1483870cd0863062c614404304204a)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_14 : Zc rawTarget (b9_14.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_14 (by decide +kernel)
def b9_15 : List PaidPack.RowData := [(2,0x1a070689050402,0x810b0705e114e08942092505c3a0e4e8b0d2191683c203a,0x1c123335bdc7032,0x57a795c83,0x18b1451c5184285244203041081),(1,0x1a070605040223,0x1f8382f2113d4237078140e7b47ae0440c4f0b4126c,0xc83c08199007042,0x2bd56a852a852e9248a18e85f1e2d96ab459ac962b0,0x10611a1861596045c65861450d51035130c648644609010708f08318618514e10d30b283248081),(1,0x1a070605040212,0x3c383d88864350613cbe2d040d00a6a349ac0237,0x1f8c83c08198247013,0xad54ab14498439d47a1d5d2e570b7,0x41840c61861555130c40c64861434442010c64063c608310708e0c234618c14b14310a0490c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_15 : Zc rawTarget (b9_15.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_15 (by decide +kernel)
def b9_16 : List PaidPack.RowData := [(2,0x7a705046b0302,0x7839531204c241a0d8601c0d0485c774e058280a0f0080c043a,0x1c01fe0a04bf80afd,0xbb,0x1482451c5184144041043081),(2,0x7060504a80302,0x1e0e87026120586d100d0c8241c0a0b8b02c020183c203a,0x14d701818181e008800f03,0,0xa2092071c2182045081103083081),(2,0x7063705046b0302,0x159c8260b0c8741c171c868043a,0x49f9f504,0x182c05faf97abc,0x2892071060c2045)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_16 : Zc rawTarget (b9_16.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_16 (by decide +kernel)
def b9_17 : List PaidPack.RowData := [(2,0x70637046b0302,0x5e131482c360213350060f0baf4240e048cc4ec30c834741a,0xff200900704,0x186c2,0x1c31830c3085101043081),(2,0x70637056b0302,0x13090898618ba034322e5e8eee6f11a8044c1a0b80c7402,0x50242104,0x18ac4,0x1841440840c1081),(2,0x75e05046b0302,0x268b8a9dd4240d0d02c36176d024265f825380605078287421,0x31231dae4070c200b00,0x31d8cbd,0xc24b24a207185041044083081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_17 : Zc rawTarget (b9_17.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_17 (by decide +kernel)
def b9_18 : List PaidPack.RowData := [(1,0x70605046b03026d,0x3f05026120d8dc1c0d063300e880582840050400c0406,0x6fc04bedf40a,0x5db2992c8,0x604404a1410440820830420492011c1041),(1,0x706050403026d,0x3f050240d1b83c1c0c0182416880501c0a13180200406,0x3681410097e030340a01be9f70d,0x633117c886733598cb,0x824914814c2542044d20d10c30c30c30c30c22482c21421030c32852484073ce1853440c3081),(1,0x70605046b030223,0x1f8381409849e21b0383418095c02844050780c6e02,0x368200c0c2000440fa050922003,0xc25fb419ec8,0xc0514032c128a0492051471811413ce04d103081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_18 : Zc rawTarget (b9_18.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_18 (by decide +kernel)
def b9_19 : List PaidPack.RowData := [(1,0x70605046b030212,0x380a04c1b781a02c060c440382405040f84237,0x1f808030301201103e8141a,0x63b1580d1,0x228e3423090882021c60c31421020c22c2081081),(2,0x706050403020f,0x300e8701a290d0641e1309058762f0b8d40403,0x21078341007030581c65340080211,0xd369224c005,0x122d12c740130f34730e30b0410412892081c7185103042081),(2,0x706370504030f,0x602405808947b14864242e0b0bc1c350b8f8343a,0x10888202409bfc1a11,0x1b2d86bb59aad4,0x38618d14c0862ca1881c9146144041041043081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_19 : Zc rawTarget (b9_19.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_19 (by decide +kernel)
def b9_20 : List PaidPack.RowData := [(2,0x7060504030f,0xc0382f0d02c523b3d86458170b0481c0f25040043a,0x4222080901a11,0x71385c0df6f375b8bc4536db405,0x124503c614438614334c18504b2810410410410410892061441c3081041),(2,0x75e3705040302,0xc2a775090353a0b2a85c062926d38be210284c143a,0xc76b818fce1840902d19,0x73b99cae471af516dc,0x110d03c324e2031c63460cc0cb04114114110a0c2081),(2,0x706370504750302,0xc056ba098386e10130d4141d1785c723f,0x73f00dbaa0,0x753a5d0dd,0x92051c40c2046)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_20 : Zc rawTarget (b9_20.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_20 (by decide +kernel)
def b9_21 : List PaidPack.RowData := [(2,0x70637050a040302,0x5613171404c190702c3a350100c2e3a,0x384c94a0,0x76bb1d6de,0x2071840c2045),(2,0x706370a040302,0x1a020cb505e0e1703c0627058981221148142606,0x447806f5,0xf3793c5e0ef7438d1c8d77185a835,0x4503ce10d0cc2c22890412011c6141),(2,0x706377005040302,0x180ac482f17074260e1a85c063a,0x107a84dbca0,0x7abd1ded5,0x92051c40c2046)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_21 : Zc rawTarget (b9_21.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_21 (by decide +kernel)
def b9_22 : List PaidPack.RowData := [(2,0x6377005040302,0xc03a240982c042d148645c120b0bc1c350185c343a,0x8d88848130b8401ade,0x7bbd9ded6,0xc0c32c62072860c60410411411090c2081),(2,0x7067005040302,0x601d0e04c523a170641a161783802170183c162c,0x98d81818109112848d790b743c010b8800ede,0x1f08f,0x114d008f38d08c2ca089207482041182045044083081),(2,0x67005040302,0x300e8705e120d02c02130105c520e0b0d4322d390b81e3a,0x20221246c32070485c1ade,0x7dbe9c8f9,0x38d1c51c428530724814110104b041041041047183143103081041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_22 : Zc rawTarget (b9_22.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_22 (by decide +kernel)
def b9_23 : List PaidPack.RowData := [(1,0x706370504030223,0x3f0bc2612788a40e0d060cc14220280c6e02,0x4018187e008801e0d0a8883424,0x3e9f0f074b9584bf48b85fafc,0xc5d604b2950544c90434910501081081041041cf04514614438d0c1081081041),(1,0x7063705030223,0x3813093c45c0d14864582f082e0440a0b80c0437,0x80b034fc22080541e24,0x1ecf478bad24626c1087f0280c01fefe,0x1852445d61851155061530c30c30c30c30c24862024470903c30c338118d14b04c10b04a0c3081),(1,0x706370504030212,0x38098345c340580c5840060380a12080f84237,0x40240c0c09804401508440480a,0x1f6ec7331580e2699020903,0x3162c42895544c14881471471451911103c53840cd081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_23 : Zc rawTarget (b9_23.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_23 (by decide +kernel)
def b9_24 : List PaidPack.RowData := [(1,0x706370504030238,0xe05e0d1486816341703026350903866059800c043a,0x3f088260f068544810,0x3ddeaf26cc1a0b03,0x13ce0481cd0821830c30c314c0441032ca041049081041),(1,0x7060504030238,0x1c0bc1a290d02c102e060d0263509038660501cc0043a,0x882c0d041f8181a120541e10,0xf376ba9cec360a4cc64320c36190b854261107,0x1cb05c6c72c46991cb0d85d60c30c30c30c30c25472825130890c30d22114011c604f0453843430cc081),(2,0x706bf05040302,0x801d0e0bc262e058fc2e031081424330b038301906840343a,0x200803cc25e7e0acb9fe13008802d2d,0x21f0e,0x40e38634c2ca3c92481c61411010c2081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_24 : Zc rawTarget (b9_24.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_24 (by decide +kernel)
def b9_25 : List PaidPack.RowData := [(2,0x706050a04730302,0x2b0e04d5ea70585c582101074062e10038323a,0x7f8307edf,0x446210e,0x7185103081),(1,0x7060504030274,0x7e990cc1a0b1b8485c0c5017c420803a740a035c0501e3a,0x241100cc20c034ae581b,0x4412912,0x10420c1042471032072c30c30c30c30c30811040810810c30c514518614414a1440c3081),(1,0x706050473030223,0x1f83833098286e0f03834321b5c00844030b849e209,0x22043fc80011006e5603030326824,0,0x110d3032c32861892071850c40c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_25 : Zc rawTarget (b9_25.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_25 (by decide +kernel)
def b9_26 : List PaidPack.RowData := [(1,0x706050473030212,0xf0e0260d1d808580b0600c1034071000a12cb0f84237,0x40407e011006e565003090140c,0x22313,0xe10c04b04a186247207185103341081),(2,0x75e0504750302,0x60b8a9e647a0d05c102e9d05154060f1d538264d09014be1b,0x363891c0d770c203eea,0x22b14,0xb245207285141046141103081),(2,0x4e075e05040302,0xc2a79957834161b0b885b54e0997d3a030d0141e3a,0x9e4ec48e18431d3136,0x11a8cc622f16,0xd0cc2c62071c32831860450450c1044243082081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_26 : Zc rawTarget (b9_26.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_26 (by decide +kernel)
def b9_27 : List PaidPack.RowData := [(2,0x75e050a040302,0x171535383416550b8269c135797c0a210183c9a3a,0x18e0625891c0d770c20e4e5,0x47e3d1d8e38e3696,0x4503c828e20920534c14714b141046141101083081),(2,0x1b075e05040302,0xc17153090f55ea70697caa174e82a0803a702c0a130d8689a6c,0x313406e163c210541,0x91486411c,0xc10b2881c42441811440410c2081),(1,0x75e0504030223,0x1715a098a4140f1d014f80d0d80c42220b8487e09,0x1840c0312386101b,0x9047630e54bc964923,0x1863ce18634414c1052c30c30c30c30c30c30c20461820420410c30ca1441c61c61491080c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_27 : Zc rawTarget (b9_27.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_27 (by decide +kernel)
def b9_28 : List PaidPack.RowData := [(1,0x75e0504030212,0x30aa8481a0b9a5502e050997db40a01934423a,0x3386101b,0x2431f8f4662ae663a62572a94ca24f26,0x41124501043ce34c2c30c30c30c30c30c20441020410810c30ca2481041071850c3081),(2,0x70605cc047502,0x102160e2e8240d2f804123d018643a9d110b02e0f050402637,0x10596bb75df4a0480e9207,0,0x40c11ca2481c6141044043081),(2,0x706c305040302,0x18074382f09848522e059400c010185c7a2c0b0cc1c1906868203a,0x263780c0c038402b4b008801322,0x4b65914,0x3c71ce30b2c72892073461420811010c2081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_28 : Zc rawTarget (b9_28.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_28 (by decide +kernel)
def b9_29 : List PaidPack.RowData := [(2,0x7cd0504750302,0x601d0e2e826120586c020d0c8282e2c0b274be3d0800c1e3a,0x6c77fba812ef03d303ee9,0,0x62842481c6104045101043081),(2,0x4e060504750302,0xc03a2f0903434025b0f41603070642da405208280f0b8a42637,0x2448ff2c820074d,0x4c25f2e,0x283248187185041103081),(2,0x6050a04750302,0x3a1c5d04c7a10280b4420a0c83c04010b04806090b838162c,0x4b5c48106f29c0ef0,0x4ca62e8,0xb20a1c7242182142102082043081081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_29 : Zc rawTarget (b9_29.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_29 (by decide +kernel)
def b9_30 : List PaidPack.RowData := [(1,0x706050475030223,0x1f83833098f46e0f0383414190dae044120b80de209,0x3030801e00881ba24048213603,0x2632e74cb26933,0x1244314140c3012cf04a1890462070460c538d044083081),(1,0x706050475030212,0x787013090346a3d0583006081a1001da0050147c37,0x1c0c0c0f00440dd040241410,0x2652f8acde6d35,0x44b0d03ca2832410831480c51c318314e103343303081),(2,0x70605040302c6,0xc03a1c09848342e0d8083211068585e170a040060f,0x22706d4b036a42b03260200a490080229,0x27338,0x112d02c73c130f38730d30b041041289207185103042081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_30 : Zc rawTarget (b9_30.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_30 (by decide +kernel)
def b9_31 : List PaidPack.RowData := [(2,0x706050403c6,0x180705e13090b816020b844524a0b038321a0803c1a3a,0x1138368901a29,0x13d9e4ee7516,0x2ca2481461861430461c50c31060410410410410461850c2103081041),(2,0x70605c8040302,0x3a1c0982c300d0c86812160705c02021703c063a,0x15625018182490be81001048801555,0xa04fe7d17,0x4424023c608d30b284389207181141103081),(1,0x4e07060504030223,0x7e1984c34370103c0e0d0c86c44140b80de209,0x6064ecda01102581a99ad0204859,0x13e974627941,0xd3034910c240b08208a1491490c51451483c31861c61440c30ce082081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_31 : Zc rawTarget (b9_31.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_31 (by decide +kernel)
def b9_32 : List PaidPack.RowData := [(1,0x4e070605030223,0xe0cc261a170dc040f068642a1b112e028880b80de209,0x4c1b4113b2ca652c24,0x1928742,0x1461461861861850430c31830c30c30c218608b1852021c30c318618614a0490440c3081),(1,0x4e07060504030212,0x3c380983468110580c1821170388014d00147c37,0xc0c05004406d4c8401024,0x2812f8ccf67265,0xa2424022023ce10710708418d08c2c51020820c2041),(1,0x706050403024f,0x1f8e41a0580812070885c5213070b838140c8b41e3a,0x489836835373b062652c08,0x4c23466,0x14104114a0cd04c14a2880430c30c30c30c308b0452422021c30c31810451010410410430c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_32 : Zc rawTarget (b9_32.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_32 (by decide +kernel)
def b9_33 : List PaidPack.RowData := [(2,0x7067605040302,0xc03a2f090f816100185c36350b03804330c834143a,0x803b865e15af090fc0a008802d5d,0x147a351688a3,0x121d140734c2cb18a3c62481c61853811011010c2081),(2,0x7060a78040302,0xe8701ca71f0a93a1b07824420d170302c02148dc2020018141618,0x88f5800c4b6b828e55f,0xa4d2288a4,0xd20c1852481c518414b284043042081),(1,0x706057804030223,0xfc1c788351e070900f4e0c5c00836221f0dc1405,0x2044011006eb650030281824,0x5228aa5,0xe10b08110a3420423062461c81c61421020c1082081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_33 : Zc rawTarget (b9_33.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_33 (by decide +kernel)
def b9_34 : List PaidPack.RowData := [(1,0x7060504030279,0xe026121727416370600836350b8e414340403b50199c850023a,0x480911029e8060656eb81b,0x292a6,0x14524c1c50ca2451452072c30c30c30c30c30811450810420430c31041061051441040c3081),(1,0x706057804030212,0xf0e07c0b1d8d4240e068304234200207e05018500237,0x100900880375b03032c20a,0x146,0x110a0c42c3245205187185043103081),(2,0x706b6050a0402,0x74387b44088a021068641e020b1f41c090b8d4063a,0x4a0416415636bc16c407,0xa652ddd4a,0xd18c2492481c61410440cb281043081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_34 : Zc rawTarget (b9_34.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_34 (by decide +kernel)
def b9_35 : List PaidPack.RowData := [(2,0x7067d050a040302,0x2b09a9c323a3e8803a0e0105c060b,0x7ab5c0e4a,0x2a14fa72aa954d,0x2892021020c21c1185),(2,0x7067d05040302,0x180757413148685c0207034fa190b0dc5e170a00c1e0b,0x265bc0606056aa079f828022012034df21,0x2a953a946d4f51,0x54451310f38e10d30b2891122041d1046046043150103081),(2,0x1b06050a040302,0x7756131e8385d9710858e00d0c86805aa280182e120080c162c,0x51641365,0x2ab1c,0x61021410c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_35 : Zc rawTarget (b9_35.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_35 (by decide +kernel)
def b9_36 : List PaidPack.RowData := [(1,0x706050a04030223,0x7e0e0346e02078240e0c01ae354221004c0af1,0xc0c0f004404a040280624,0x522631d78bade152a72ad514b338dabf5eaed72b75aacd62af56,0x1212891207de75c6da0426581485c51c55865455044d24503c338d30204b),(1,0x706050a04030212,0x1c04c1a021a0380608060841605170f80c01,0x25818181e00825502025020c60a,0x2ab1e7654d5960,0x48304c04b28745004f04e1c410424110810718114110304d083081),(1,0x7060a04030212,0x3c0d058081c0c078841013048dc8005170fc0601,0x3901c960805129510d,0x4ca3f11a7ab5534c340dc3f65b258ec561,0x1871871571d61955074d20c30c30d10c30c30c240718808f1c23830c314534718c2c514a1090c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_36 : Zc rawTarget (b9_36.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_36 (by decide +kernel)
def b9_37 : List PaidPack.RowData := [(2,0x706050403022a,0x1807438131e86c0c100c834346c1785910170900c1e2c,0x4276d22b032093865120249c01,0x59ecc20,0xcf3830c73022cb342082289207185103081),(2,0x7060504d50302,0x300e8702612148601a0b0c8045e0e0d05c2c360780c7a3a,0x308559ba0606489f40800880134b,0x168,0x234e08214d30b289242207185041103081),(1,0x1b07060504030223,0x7e0e0cc1a8f038300c035c048441b02ea82637,0x30300610008809824040881259,0x24167225aed569,0x30b1041042844891881061d140610f10510e0cd081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_37 : Zc rawTarget (b9_37.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_37 (by decide +kernel)
def b9_38 : List PaidPack.RowData := [(1,0x1b07060504030212,0xf0e0261206818680b018f4183b200386a050d0f80237,0xc0c05004404cb70202009,0x2ab21,0x28930320304b1470c51810451030c3081),(1,0x706050403021c,0x341ae741c050d8e0261a040305e0bd58b5106c,0x441041024c64d061313a08,0x91114456c,0x1410c10451c104e14a2470430c30c30c30c308114808d1c23030c318114404104b0410c3081),(2,0x7870605040302,0x300e8bd100b2505c220e148580419168281e3a,0x489976b86e4100501e7622008813171,0xb7dbadaae,0x48e45038d3062c62ca24818718614f0440440420c2081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_38 : Zc rawTarget (b9_38.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_38 (by decide +kernel)
def b9_39 : List PaidPack.RowData := [(2,0x7d80605040302,0x200743833098391010168645e160080c2e1203084162c,0x265da6175038409a09008810574,0x2e370,0x3871cd30b2892061c51851411010c2081),(1,0x706890504030223,0xfc1c1995c6e0f038645a210dae0444a0bec5e209,0x883c011006ede08030301224,0xb85b55f72,0x410f0c510e0c10cb34a0c62461c81c6143103303043081),(1,0x706890504030212,0x3db31c0284234058b48088060d41c4ad90141037,0x38403c011006ede08030281809,0x2dd73,0xc10b08438204a0862461c81c718508408d083081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_39 : Zc rawTarget (b9_39.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_39 (by decide +kernel)
def b9_40 : List PaidPack.RowData := [(1,0x70605040302232c,0xfc1c1984c24070686c320e5c03c740a0b80c0409,0x10840080306ddc690f5f04801,0x174,0x21c22c308318c1c20822890881c6085103081),(1,0x7060504400223,0x3f37cba8f3d83818222b8154a2f010b46e62,0x9583c594480cb424,0x2ad237f1ac9779bc5deed75,0x1011521011450d11014010c61861061861882023c41c23820c634614504430b2810c9042081),(1,0x706050403022341,0x70247b788bc18035c0085222098dc1405,0x1a6d04c04ba08030302a1e0d0044024,0x2b2b0be5eef575,0x140410414c438434c2d204145004f10110a0490481c6181144043081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_40 : Zc rawTarget (b9_40.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_40 (by decide +kernel)
def b9_41 : List PaidPack.RowData := [(1,0x7060504030241,0xfc123dbc45e0a060080e03440a44408098dc2805,0xb80d04026020c12068ba0a,0x56a48c858931ff7d,0x61c744118110740610c10f04e0c30c30c30c30c21c62823410890c30c81c118504c10b0c3081),(1,0x706bd0504030223,0xfc1c09849e21b0383418095c02844050780c6e02,0x803031f4102000440ee880884803,0x602ff42805faf77a,0xd50c4cb05204a4490881071061440500c13ce081),(1,0x706050403022322,0x383378824241b062e00422028281e37,0x50030884851043843c6106004401b,0x2caef81,0xc10c10a3042d014514c04534a30c30b28f14a14904810e107185103082041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_41 : Zc rawTarget (b9_41.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_41 (by decide +kernel)
def b9_42 : List PaidPack.RowData := [(1,0x7050403022322,0x70263f0485c1a295c0880a0307848423a,0xc48e103184a20c,0x2d35ba1c05666c26e1f0d7ebe5e2ed74c2e130782,0x196171875861d50c30c30c30c25024c21c30c34874464073c63833430c30823062c12811442430c8081),(1,0x7060504030222,0x3f06816090401c520c070b8240507ae0043a,0x12088100606184a21b,0xae4cd9eb4,0x1451051cc14510520b1451051ca2430c30c30c30c30c30811450450810810c30c61041041051030c1081),(1,0x70504030222,0x583c2ea017014065f04820240d14ae0423a,0x3184a20c,0x2d55da0cd1f8d05a9b49c29c5e2b1388,0x49140f38d3030c30c30c308b08a0890c30c80470441830c5081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_42 : Zc rawTarget (b9_42.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_42 (by decide +kernel)
def b9_43 : List PaidPack.RowData := [(1,0x706050403022390,0xfc1c1984de21a0101c1a0c5c23c6e141100c0a0f,0x34120606264101ead0044024,0x5b6370d8c,0x604104f10b10e18134104a04920c0471c6144043081),(1,0xb107060504030223,0x1c1984c7a370783414190dae0441701849e209,0x3031ba1e008801024a2140066d2ca6d4cee,0x6431f8eaf40b1b87,0x105ca3ca58a55438a28a19334a0cc2832c10d22892111c6185103103081),(1,0xb1070605040302,0x1f8382f09848160d0601c520a088385c051e80c1e3a,0xc2802288b036a98069b,0x32792c8d7e4afd,0x18f1c91c61c73873471cc1c62071c71cb1822821c10470410410410410431c31c6143103081041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_43 : Zc rawTarget (b9_43.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_43 (by decide +kernel)
def b9_44 : List PaidPack.RowData := [(1,0x70605040302123d,0x78700d1d8dc6a121103042131a100103a0a0140601,0x4c1420040183612868431c01,0x4f,0x418b08c2890841842480c7185103081),(1,0x706050403021243,0x787013090345c340580c580c200384210390147c37,0x260a040181815880044010,0x2c3262865b2b94,0x103c928438434130b2480471c1185103081),(1,0x706054404030212,0xf04c1a3b05830060e200141012108f86e01,0x803031f40110026022405068bb0d,0x49f2b94,0x434730b2901070c90c90c42010c41c614f3840c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_44 : Zc rawTarget (b9_44.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_44 (by decide +kernel)
def b9_45 : List PaidPack.RowData := [(1,0x7060544040302,0xe0240d0d02c100c010782634070ec660539004063a,0x20182404c04b80a869741a1a,0x1629440d6e51,0x72084051c52c520728914920f1c938914d0410410410410410410c81c60cc143103081041),(1,0x706050403021266,0x1e098ec183503084f619200380a080902c0401,0x1328018481042822600c7a004401b,0x2c797,0x53c52cd10b0443092cb2ca244108047146385103081),(1,0x7060504030266,0x1c04c349d0586c0417160d0247b0ca201da70a014103a,0x120401006063d10a1b,0x2c9609b3457198,0x14414738d1441483051451cb2830c30c30c30c30811451420410810c30c61041491040c3081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_45 : Zc rawTarget (b9_45.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_45 (by decide +kernel)
def b9_46 : List PaidPack.RowData := [(1,0x7060504030212ca,0x3c38098481a34058f418032003876350d0147c37,0x704028120606130da1eb70044010,0x5965399,0x40d2cf28428438c2c1289207181144043081),(1,0x1807060504030212,0x1e09834763501030060e10820800b028f80237,0x606128022004820c8500518d1f0d,0x3379a952e73396,0xd4c730b1cb1c71d22110ca4070c32412040cf1c418510e0c3081),(1,0x18070605040302,0xe05e134402c58210686c18021a020660e0280c023a,0x61401064470291e63,0xce4de57045d1bca42b,0x54062061461861861861431861863c63851cd0c104c1810410410410410421822c614408a0c2241041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb9_46 : Zc rawTarget (b9_46.map (PaidPack.root sizes words 9)) := by
  exact PaidPack.batch (prev := level8.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok8) b9_46 (by decide +kernel)
def level9 : List Zh := (b9_0.map (PaidPack.root sizes words 9)) ++ ((b9_1.map (PaidPack.root sizes words 9)) ++ ((b9_2.map (PaidPack.root sizes words 9)) ++ ((b9_3.map (PaidPack.root sizes words 9)) ++ ((b9_4.map (PaidPack.root sizes words 9)) ++ ((b9_5.map (PaidPack.root sizes words 9)) ++ ((b9_6.map (PaidPack.root sizes words 9)) ++ ((b9_7.map (PaidPack.root sizes words 9)) ++ ((b9_8.map (PaidPack.root sizes words 9)) ++ ((b9_9.map (PaidPack.root sizes words 9)) ++ ((b9_10.map (PaidPack.root sizes words 9)) ++ ((b9_11.map (PaidPack.root sizes words 9)) ++ ((b9_12.map (PaidPack.root sizes words 9)) ++ ((b9_13.map (PaidPack.root sizes words 9)) ++ ((b9_14.map (PaidPack.root sizes words 9)) ++ ((b9_15.map (PaidPack.root sizes words 9)) ++ ((b9_16.map (PaidPack.root sizes words 9)) ++ ((b9_17.map (PaidPack.root sizes words 9)) ++ ((b9_18.map (PaidPack.root sizes words 9)) ++ ((b9_19.map (PaidPack.root sizes words 9)) ++ ((b9_20.map (PaidPack.root sizes words 9)) ++ ((b9_21.map (PaidPack.root sizes words 9)) ++ ((b9_22.map (PaidPack.root sizes words 9)) ++ ((b9_23.map (PaidPack.root sizes words 9)) ++ ((b9_24.map (PaidPack.root sizes words 9)) ++ ((b9_25.map (PaidPack.root sizes words 9)) ++ ((b9_26.map (PaidPack.root sizes words 9)) ++ ((b9_27.map (PaidPack.root sizes words 9)) ++ ((b9_28.map (PaidPack.root sizes words 9)) ++ ((b9_29.map (PaidPack.root sizes words 9)) ++ ((b9_30.map (PaidPack.root sizes words 9)) ++ ((b9_31.map (PaidPack.root sizes words 9)) ++ ((b9_32.map (PaidPack.root sizes words 9)) ++ ((b9_33.map (PaidPack.root sizes words 9)) ++ ((b9_34.map (PaidPack.root sizes words 9)) ++ ((b9_35.map (PaidPack.root sizes words 9)) ++ ((b9_36.map (PaidPack.root sizes words 9)) ++ ((b9_37.map (PaidPack.root sizes words 9)) ++ ((b9_38.map (PaidPack.root sizes words 9)) ++ ((b9_39.map (PaidPack.root sizes words 9)) ++ ((b9_40.map (PaidPack.root sizes words 9)) ++ ((b9_41.map (PaidPack.root sizes words 9)) ++ ((b9_42.map (PaidPack.root sizes words 9)) ++ ((b9_43.map (PaidPack.root sizes words 9)) ++ ((b9_44.map (PaidPack.root sizes words 9)) ++ ((b9_45.map (PaidPack.root sizes words 9)) ++ (b9_46.map (PaidPack.root sizes words 9)))))))))))))))))))))))))))))))))))))))))))))))
theorem ok9 : Zc rawTarget level9 := Za hb9_0 (Za hb9_1 (Za hb9_2 (Za hb9_3 (Za hb9_4 (Za hb9_5 (Za hb9_6 (Za hb9_7 (Za hb9_8 (Za hb9_9 (Za hb9_10 (Za hb9_11 (Za hb9_12 (Za hb9_13 (Za hb9_14 (Za hb9_15 (Za hb9_16 (Za hb9_17 (Za hb9_18 (Za hb9_19 (Za hb9_20 (Za hb9_21 (Za hb9_22 (Za hb9_23 (Za hb9_24 (Za hb9_25 (Za hb9_26 (Za hb9_27 (Za hb9_28 (Za hb9_29 (Za hb9_30 (Za hb9_31 (Za hb9_32 (Za hb9_33 (Za hb9_34 (Za hb9_35 (Za hb9_36 (Za hb9_37 (Za hb9_38 (Za hb9_39 (Za hb9_40 (Za hb9_41 (Za hb9_42 (Za hb9_43 (Za hb9_44 (Za hb9_45 (hb9_46))))))))))))))))))))))))))))))))))))))))))))))
def b10_0 : List PaidPack.RowData := [(2,0x7060504030213,0x601d0e0bc26120d02c900f068a404220c8ec2c450b9c84003,0x2004018381b0680c0202,0x602c14090401c0c050200c0401,0x5544d21854501851031461440cf0410410410410493891862493492492410412043031c71461452c4283041082041),(2,0x7060504030211,0x1d0e0f0260e4403c580d0d0400c190b0fcc4120b8d40602,0xda20040240c670d8280265,0x30170b0542813090442004078381a01,0x6175955051131c314410a1c41444910d004104104104104924524924924f24104120738318610510434c2c3041081),(2,0x7060504030224,0x1807438842e8400619078e8240d0b0bd10060b84c362c,0x10200327c360903878022b,0x22108803e1e0e814380f0d8680619,0x175871862951071942841871931520410410410410492491c92492512410410412071864053c438d3040c12c1081)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb10_0 : Zc rawTarget (b10_0.map (PaidPack.root sizes words 10)) := by
  exact PaidPack.batch (prev := level9.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok9) b10_0 (by decide +kernel)
def b10_1 : List PaidPack.RowData := [(2,0x1a0706050402,0x40858381134888124f0b874f60e4e8b03242078405a3a,0x80f0cc6438,0x30178b85a2c158a85228138984a24118742006,0x5950c40d410415348344440414f38334c2c42842440480c2047046),(2,0x70605046b0302,0x3c1d0e090260b0d860240d0c8241c3b0b858340f0080c043a,0x6d04018180104bf00a03103ec14fa,0x1d0e470371b0d46833190c44a01,0x1961758720808708d2151c551348c21108b2d01ca08f0410410410410410490432071830831440ce081041),(2,0x7063705040302,0x180745e24098a416020185c242e0b0cc1c350c834343a,0x803030202411004fc161003c1a15,0x1289248239188a442190882401f8f86a34198983c3d1e0ec2411,0x9238a180620d29f79d70c18b20a6da1882596062175955010410410470470410410410d31851034914020cf383081041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb10_1 : Zc rawTarget (b10_1.map (PaidPack.root sizes words 10)) := by
  exact PaidPack.batch (prev := level9.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok9) b10_1 (by decide +kernel)
def b10_2 : List PaidPack.RowData := [(2,0x7060504730302,0x300e87026af1482c04030b8605c12070585e0d0c8681e3a,0x904403040300206104b0372b,0x9e4e269309627,0x4503c714528e1452c914514a2481c71cd1c71cc0410410410410410460430851430830840c2081041),(2,0x75e05040302,0x305c54c240d0586caa170284d5e5fa7274062126828740f,0x342036e1,0x552a14ca451280f86c28,0x34c1042ca1042481c6141041041041041043084103083081041),(2,0x7060504750302,0x601d0e0bd7412068047a0b018641c29160582e0f050402637,0x8030303c01a407c12031051c0edd,0x2e16cb459280fcb057190a4ac03,0x65820235708818d58d54815418c31320b09219109004104104104104a3c10490430881c31831440ce081041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb10_2 : Zc rawTarget (b10_2.map (PaidPack.root sizes words 10)) := by
  exact PaidPack.batch (prev := level9.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok9) b10_2 (by decide +kernel)
def b10_3 : List PaidPack.RowData := [(2,0x4e070605040302,0x18075741314868160206864222e0b0385e170a00c1e3a,0x3030480110022769836a581a99,0xc66230980be5928978ba1f,0x161d55133062c71871c74871c718a1d11d018a2840412412411c10410410410412033c73870cd1c6143103081041),(2,0x7060578040302,0xc03a1c1f034540c0100c1c1b08064249d0b0dd10390b868162c,0x4090122205030020610570375b,0xd06733194c82b,0x1244740514a3c814514c1c71cb2851452483871c73410410410410460410410c21450c20840c2083081041),(2,0x706050a040302,0x743813538b8420d0c83c74020b03812174400c162c,0x3030101e0092ce40a1001d504a,0x1bcdc6d36194b45226104806b350c85a2c348801e07,0x7de7470ca70a1db14c1cb0ca6836476175855544c349104104104104940104804104108f0c718214408e0c2341041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb10_3 : Zc rawTarget (b10_3.map (PaidPack.root sizes words 10)) := by
  exact PaidPack.batch (prev := level9.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok9) b10_3 (by decide +kernel)
def b10_4 : List PaidPack.RowData := [(2,0x1b070605040302,0x601d0e04c7a0e53840020d0c8683616178482e064400c162c,0x3030441000880104d410253a4c,0x74399c8d871299c02608,0x5465133052c61461921850c619118619014a2430412011810410410410411c23c608614408e0c2341041),(2,0x7068905040302,0x300e87053b405040420e2505c5e881b858342d0c83c162c,0x401c44090f0300206105c0376f,0x783b9d8ea2e,0x1140514530b14514f1c71cc2c51453871c72893410410481c10460410410410c20851440c2083083081041),(1,0x7060504030223,0x1f83833098286e0f03834321b5c008441701849e209,0xd8180220,0x3b9c8da6630980b6542711c8c39178842c0b4220d0481401fcfc7d3e1ecf479,0xe07de0dd71b6990d85d65540820820820820814c310148144208240f38334c2ca2481c6082045)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb10_4 : Zc rawTarget (b10_4.map (PaidPack.root sizes words 10)) := by
  exact PaidPack.batch (prev := level9.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok9) b10_4 (by decide +kernel)
def b10_5 : List PaidPack.RowData := [(1,0x7060504030212,0xf0e0260d1d8d4240b0600c42340702080050a0f80237,0xd8180220,0x78399bcdc6831170aa4f240e860220c05c188d4622d14894421d0c85,0x375c6da0d96175835544d208208208208208144310140f04e08208d30b0ca2481c6082045)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb10_5 : Zc rawTarget (b10_5.map (PaidPack.root sizes words 10)) := by
  exact PaidPack.batch (prev := level9.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok9) b10_5 (by decide +kernel)
def level10 : List Zh := (b10_0.map (PaidPack.root sizes words 10)) ++ ((b10_1.map (PaidPack.root sizes words 10)) ++ ((b10_2.map (PaidPack.root sizes words 10)) ++ ((b10_3.map (PaidPack.root sizes words 10)) ++ ((b10_4.map (PaidPack.root sizes words 10)) ++ (b10_5.map (PaidPack.root sizes words 10))))))
theorem ok10 : Zc rawTarget level10 := Za hb10_0 (Za hb10_1 (Za hb10_2 (Za hb10_3 (Za hb10_4 (hb10_5)))))
def b11_0 : List PaidPack.RowData := [(2,0x70605040302,0x300e87026290d040740d0c8085e0e0b05d10120183c162c,0x306c4001,0x803c1c0d0602c14090401c0c050200c0401,0x51311245010f38d3042ca2480410410410410421c40c2182141041)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb11_0 : Zc rawTarget (b11_0.map (PaidPack.root sizes words 11)) := by
  exact PaidPack.batch (prev := level10.toArray) (cp := pairs) (by decide +kernel) (by decide +kernel) banks_sound (by simpa using ok10) b11_0 (by decide +kernel)
def level11 : List Zh := b11_0.map (PaidPack.root sizes words 11)
theorem ok11 : Zc rawTarget level11 := hb11_0
theorem counted : Zc rawTarget [(axes.map xN,9,2)] := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ok11 _ (by decide +kernel)
end PEqualNP.Outside.L_lib_24516
open PEqualNP.Outside.L_lib_24516 PEqualNP.Outside.L_lib_24516.Base
theorem PEqualNP.Outside.L_lib_24516 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401701825850863728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  exact Zdz (T := rawTarget) (Tp := target) (V := 12) (Lf := 9) (p0 := 17) (p1 := 25) (p2 := 29) (p3 := 31) (E := [(0,6,7),(1,5,7),(2,0,4),(3,16,24),(4,0,16),(5,5,37)]) (by decide +kernel) (by decide +kernel) essential signed (by decide) counted h (by decide)
