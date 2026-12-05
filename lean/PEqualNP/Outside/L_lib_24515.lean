import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_24515.Base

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
abbrev Zh := List Nat × Nat × Nat
def Zsh (T : Nat) (e : Zh) : Prop := ∀ n, ¬ZD (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zc (T : Nat) (D : List Zh) : Prop := ∀ e ∈ D, Zsh T e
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

end PEqualNP.Outside.L_lib_24515.Base

namespace PEqualNP.Outside.L_lib_24515
namespace SmallFloor
open PEqualNP.Outside.L_lib_24515.Base
def ops (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]

theorem op_mem {u d} (h : allowed u d) : d ∈ ops u := by
  rcases ZZ h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | (cases u <;> decide) | decide

def bits : List Bool := [false,true]

end SmallFloor
namespace RestrictedFloor
open PEqualNP.Outside.L_lib_24515.Base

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
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor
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
open PEqualNP.Outside.L_lib_24515.Base SmallFloor BranchFloor RestrictedFloor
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
namespace A3_88_4
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 6365935209750747224
theorem edges : ZA goal axes [(0,2,3),(1,1,3),(2,0,4)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_88_4
namespace A3_92_3
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 6655295901103053916
theorem edges : ZA goal axes [(0,4,5),(1,0,2),(2,0,4)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 3 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_92_3
namespace A3_28_4
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 2025524839466146844
theorem edges : ZA goal axes [(0,4,5),(1,0,2),(2,0,4)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_28_4
namespace A3_94_4
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 6799976246779207262
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,0,4)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_94_4
namespace A3_70_4
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 5063812098665367110
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_70_4
namespace A3_184_3
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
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
namespace A3_72_4
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 5208492444341520456
theorem edges : ZA goal axes [(0,2,3),(1,1,3),(2,2,6)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_72_4
namespace A3_222_4
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 16059518370053021406
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,0,4)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_222_4
namespace A4_21960_5
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 6181284807487018440
theorem edges : ZA goal axes [(0,2,3),(1,1,3),(2,2,6),(3,0,8)] = true := by decide +kernel
def c0 : ZI := (3855,4,[0,1,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_88_4.edges A3_88_4.floor (by decide +kernel)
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
def p1 : Nat × List (Nat × Nat × Nat) := (0,[(1,1,2)])
def p2 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,2)])
def s0 : List Sig := [w0,w1,w2,w3]
def c0r := [p0,p1,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 4 s0.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 5 := ZxX edges p0ok
end A4_21960_5
namespace A4_4296_6
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 1209234951410028744
theorem edges : ZA goal axes [(0,2,3),(1,1,3),(2,2,6),(3,3,11)] = true := by decide +kernel
def c0 : ZI := (61680,4,[0,1,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 4) edges A3_28_4.edges A3_28_4.floor (by decide +kernel)
def c1 : ZI := (21845,4,[1,2,3],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 0) edges A3_72_4.edges A3_72_4.floor (by decide +kernel)
def cuts : List ZI := [c0,c1]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  all_goals first | exact h0 | exact h1
def w0 : Sig := W 14757395258967641292
def w1 : Sig := W 17197820544983690922
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 18374966859414961920
def w4 : Sig := W 3526372316402430192
def w5 : Sig := W 12297829382473034410
def w6 : Sig := W 14699973487531969536
def w7 : Sig := W 6144129543616877892
def w8 : Sig := W 17348130476094714048
def w9 : Sig := W 18432388630850633676
def w10 : Sig := W 57421771435671756
def w11 : Sig := W 3674993371882992384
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
def s1 : List Sig := [w4,w5,w0,w3]
def c1r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p1ok : Zw true (W goal) 3 s1.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c1r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s2 : List Sig := [w5,w6,w0,w2,w3]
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
def s3 : List Sig := [w7,w0,w2,w3]
def c3r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p3ok : Zw true (W goal) 3 s3.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c3r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s4 : List Sig := [w5,w0,w8,w3]
def c4r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p4ok : Zw true (W goal) 3 s4.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c4r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s5 : List Sig := [w5,w0,w2,w3,w9]
def c5r := [p0,p1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p5ok : Zw true (W goal) 4 s5.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c5r.map (ZR true cuts)) (known := [s3,s4])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p3ok
    · exact p4ok
  · decide +kernel
def s6 : List Sig := [w10,w11,w5,w2]
def c6r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p6ok : Zw true (W goal) 3 s6.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c6r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s7 : List Sig := [w10,w5,w0,w2,w3]
def c7r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p7ok : Zw true (W goal) 4 s7.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c7r.map (ZR true cuts)) (known := [s6])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p6ok
  · decide +kernel
def s8 : List Sig := [w11,w5,w0,w2,w3]
def c8r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p8ok : Zw true (W goal) 4 s8.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c8r.map (ZR true cuts)) (known := [s6])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p6ok
  · decide +kernel
def s9 : List Sig := [w5,w0,w2,w3]
def c9r := [p0,p1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p9ok : Zw true (W goal) 5 s9.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c9r.map (ZR true cuts)) (known := [s2,s5,s7,s8])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p2ok
    · exact p5ok
    · exact p7ok
    · exact p8ok
  · decide +kernel
theorem floor : ZY true axes goal 6 := ZxX edges p9ok
end A4_4296_6
namespace A4_20568_5
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 5789465661220081752
theorem edges : ZA goal axes [(0,2,3),(1,1,3),(2,0,4),(3,3,11)] = true := by decide +kernel
def c0 : ZI := (255,4,[0,1,2],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_88_4.edges A3_88_4.floor (by decide +kernel)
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
def p2 : Nat × List (Nat × Nat × Nat) := (0,[(1,1,2)])
def p3 : Nat × List (Nat × Nat × Nat) := (0,[(2,0,1)])
def p4 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,2)])
def s0 : List Sig := [w0,w1,w2,w3]
def c0r := [p0,p1,p2,p3,p4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 4 s0.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 5 := ZxX edges p0ok
end A4_20568_5
namespace A4_20828_6
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 5862650271873388892
theorem edges : ZA goal axes [(0,4,5),(1,0,2),(2,0,4),(3,0,8)] = true := by decide +kernel
def c0 : ZI := (255,3,[0,1,2],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_92_3.edges A3_92_3.floor (by decide +kernel)
def c1 : ZI := (3855,4,[0,1,3],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 0) edges A3_28_4.edges A3_28_4.floor (by decide +kernel)
def c2 : ZI := (52428,3,[0,2,3],true)
theorem h2 : Zd true axes goal c2 := Zl (w := 2) edges A3_184_3.edges A3_184_3.floor (by decide +kernel)
def c3 : ZI := (21845,4,[1,2,3],false)
theorem h3 : Zd true axes goal c3 := Zl (w := 0) edges A3_222_4.edges A3_222_4.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3
def w0 : Sig := W 57421771435671756
def w1 : Sig := W 12297829382473034410
def w2 : Sig := W 14757395258967641292
def w3 : Sig := W 17361641481138401520
def w4 : Sig := W 18374966859414961920
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (1,[])
def p2 : Nat × List (Nat × Nat × Nat) := (2,[])
def p3 : Nat × List (Nat × Nat × Nat) := (3,[])
def s0 : List Sig := [w0,w1,w2,w3,w4]
def c0r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 4 s0.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s1 : List Sig := [w1,w2,w3,w4]
def c1r := [p0,p1,p2,p3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p1ok : Zw true (W goal) 5 s1.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c1r.map (ZR true cuts)) (known := [s0])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p0ok
  · decide +kernel
theorem floor : ZY true axes goal 6 := ZxX edges p1ok
end A4_20828_6
namespace A4_20574_5
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 5791154536850542686
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,0,4),(3,1,9)] = true := by decide +kernel
def c0 : ZI := (255,4,[0,1,2],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_94_4.edges A3_94_4.floor (by decide +kernel)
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
def p1 : Nat × List (Nat × Nat × Nat) := (0,[(1,0,1)])
def p2 : Nat × List (Nat × Nat × Nat) := (0,[(1,1,2)])
def p3 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,2)])
def p4 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,1)])
def s0 : List Sig := [w0,w1,w2,w3]
def c0r := [p0,p1,p2,p3,p4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 4 s0.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 5 := ZxX edges p0ok
end A4_20574_5
namespace A4_62712_5
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 17652128089577682168
theorem edges : ZA goal axes [(0,2,3),(1,1,3),(2,0,4),(3,2,10)] = true := by decide +kernel
def c0 : ZI := (3855,4,[0,1,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_72_4.edges A3_72_4.floor (by decide +kernel)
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
def p2 : Nat × List (Nat × Nat × Nat) := (0,[(0,1,2)])
def p3 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,2)])
def p4 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,1)])
def s0 : List Sig := [w0,w1,w2,w3]
def c0r := [p0,p1,p2,p3,p4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 4 s0.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
theorem floor : ZY true axes goal 5 := ZxX edges p0ok
end A4_62712_5
namespace A5_1427133896_9
open PEqualNP.Outside.L_lib_24515.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3,4]
def goal : Nat := 6129493411760199112
theorem edges : ZA goal axes [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,3,19)] = true := by decide +kernel
def c0 : ZI := (3855,4,[0,1,3],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_88_4.edges A3_88_4.floor (by decide +kernel)
def c1 : ZI := (61680,3,[0,1,3],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 4) edges A3_92_3.edges A3_92_3.floor (by decide +kernel)
def c2 : ZI := (15728880,4,[0,1,4],false)
theorem h2 : Zd true axes goal c2 := Zl (w := 4) edges A3_28_4.edges A3_28_4.floor (by decide +kernel)
def c3 : ZI := (52428,4,[0,2,3],false)
theorem h3 : Zd true axes goal c3 := Zl (w := 2) edges A3_94_4.edges A3_94_4.floor (by decide +kernel)
def c4 : ZI := (202116108,4,[0,3,4],false)
theorem h4 : Zd true axes goal c4 := Zl (w := 2) edges A3_70_4.edges A3_70_4.floor (by decide +kernel)
def c5 : ZI := (3233857728,3,[0,3,4],true)
theorem h5 : Zd true axes goal c5 := Zl (w := 6) edges A3_184_3.edges A3_184_3.floor (by decide +kernel)
def c6 : ZI := (5570645,4,[1,2,4],false)
theorem h6 : Zd true axes goal c6 := Zl (w := 0) edges A3_72_4.edges A3_72_4.floor (by decide +kernel)
def c7 : ZI := (1347440720,4,[1,3,4],false)
theorem h7 : Zd true axes goal c7 := Zl (w := 4) edges A3_222_4.edges A3_222_4.floor (by decide +kernel)
def c8 : ZI := (65535,5,[0,1,2,3],false)
theorem h8 : Zd true axes goal c8 := Zl (w := 0) edges A4_21960_5.edges A4_21960_5.floor (by decide +kernel)
def c9 : ZI := (16711935,6,[0,1,2,4],false)
theorem h9 : Zd true axes goal c9 := Zl (w := 0) edges A4_4296_6.edges A4_4296_6.floor (by decide +kernel)
def c10 : ZI := (252645135,5,[0,1,3,4],false)
theorem h10 : Zd true axes goal c10 := Zl (w := 0) edges A4_20568_5.edges A4_20568_5.floor (by decide +kernel)
def c11 : ZI := (4042322160,6,[0,1,3,4],false)
theorem h11 : Zd true axes goal c11 := Zl (w := 4) edges A4_20828_6.edges A4_20828_6.floor (by decide +kernel)
def c12 : ZI := (3435973836,5,[0,2,3,4],false)
theorem h12 : Zd true axes goal c12 := Zl (w := 2) edges A4_20574_5.edges A4_20574_5.floor (by decide +kernel)
def c13 : ZI := (1431655765,5,[1,2,3,4],false)
theorem h13 : Zd true axes goal c13 := Zl (w := 0) edges A4_62712_5.edges A4_62712_5.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13
def w0 : Sig := W 4919131752989213764
def w1 : Sig := W 12297829382473034410
def w2 : Sig := W 14757395258967641292
def w3 : Sig := W 17361641481138401520
def w4 : Sig := W 18374966859414961920
def w5 : Sig := W 18446462603027742720
def w6 : Sig := W 8102099357864587376
def w7 : Sig := W 18446612720724707464
def w8 : Sig := W 9838263505978427528
def w9 : Sig := W 17216961135462248174
def w10 : Sig := W 18085043209519168250
def w11 : Sig := W 57421771435671756
def w12 : Sig := W 66992066674950382
def w13 : Sig := W 18442521884633399280
def w14 : Sig := W 876173328588
def w15 : Sig := W 18446742978492890880
def w16 : Sig := W 17216960113260031488
def w17 : Sig := W 1022202216686
def w18 : Sig := W 15046755950319947984
def w19 : Sig := W 18384537154654240546
def w20 : Sig := W 18446500132451983906
def w21 : Sig := W 15986934255957377024
def w22 : Sig := W 2459565876494606882
def w23 : Sig := W 12316969972951591662
def w24 : Sig := W 18394107449893519172
def w25 : Sig := W 71776995251257548
def w26 : Sig := W 18446687779573189836
def w27 : Sig := W 225176545447116
def w28 : Sig := W 19140590478557252
def w29 : Sig := W 18446743270550667076
def w30 : Sig := W 280667522924356
def w31 : Sig := W 18446462895085518916
def w32 : Sig := W 292057776196
def w33 : Sig := W 18446537661876225092
def w34 : Sig := W 5787213827046133840
def w35 : Sig := W 14757320200119158920
def w36 : Sig := W 18446650250148948650
def w37 : Sig := W 6147507294877799760
def w38 : Sig := W 18442315520044713024
def w39 : Sig := W 67555025218437360
def w40 : Sig := W 17361447211177623616
def w41 : Sig := W 1085090450698601476
def w42 : Sig := W 71776411135705156
def w43 : Sig := W 75058848482372
def w44 : Sig := W 18374967151472738116
def w45 : Sig := W 18084988019189401800
def w46 : Sig := W 18432388630850633676
def w47 : Sig := W 18446463479201071308
def w48 : Sig := W 13527556026583976072
def w49 : Sig := W 13527611517561453312
def w50 : Sig := W 6148914326164296960
def w51 : Sig := W 4919131460931437568
def w52 : Sig := W 18446743854666219468
def w53 : Sig := W 71776119077928960
def w54 : Sig := W 11574427654092267680
def w55 : Sig := W 3617229403222899450
def w56 : Sig := W 14757170082422194176
def w57 : Sig := W 6148820867675914240
def w58 : Sig := W 18084768116863795400
def w59 : Sig := W 18441958926089912302
def w60 : Sig := W 12316969680893815466
def w61 : Sig := W 18028748214163929850
def w62 : Sig := W 18432387754677305088
def w63 : Sig := W 57420895262343168
def w64 : Sig := W 12297829674530810606
def w65 : Sig := W 18389041707765399552
def w66 : Sig := W 3689292520605548544
def w67 : Sig := W 17216886076613765802
def w68 : Sig := W 14074822580633850
def w69 : Sig := W 70369817935872250
def w70 : Sig := W 6148895926524396612
def w71 : Sig := W 70369603187507400
def w72 : Sig := W 13527593556008217258
def w73 : Sig := W 6129774027743515904
def w74 : Sig := W 18389322083230547712
def w75 : Sig := W 23925373025976320
def w76 : Sig := W 3617009500897293050
def w77 : Sig := W 14757394382794312704
def w78 : Sig := W 6148914618222073156
def w79 : Sig := W 18085042994770803400
def w80 : Sig := W 3689348595698578176
def w81 : Sig := W 18397485201154441040
def w82 : Sig := W 22518341739479120
def w83 : Sig := W 13889313184910721216
def w84 : Sig := W 18422818335611355050
def w85 : Sig := W 18388477864458649392
def w86 : Sig := W 18427322003959250874
def w87 : Sig := W 3472328296227680304
def w88 : Sig := W 12315844055864617706
def w89 : Sig := W 54044020174749888
def w90 : Sig := W 17307597460963651632
def w91 : Sig := W 17307598285597372656
def w92 : Sig := W 18441958634032136106
def w93 : Sig := W 17361377392189243584
def w94 : Sig := W 18445336333753450410
def w95 : Sig := W 17361376567555522560
def w96 : Sig := W 264913582878960
def w97 : Sig := W 3472540227093983472
def w98 : Sig := W 17361588498421825728
def w99 : Sig := W 18446743708637331370
def w100 : Sig := W 23925665083752516
def w101 : Sig := W 18427603410216550314
def w102 : Sig := W 18442520853841248000
def w103 : Sig := W 3472329120861401328
def w104 : Sig := W 17361641274979971264
def w105 : Sig := W 17361640450346250240
def w106 : Sig := W 12297829726070418170
def w107 : Sig := W 1030792151280
def w108 : Sig := W 14757394966909865096
def w109 : Sig := W 71776849222369450
def w110 : Sig := W 18446687195457637444
def w111 : Sig := W 224592429894724
def w112 : Sig := W 14719114078010526788
def w113 : Sig := W 17316604797659443280
def w114 : Sig := W 18446463333172183210
def w115 : Sig := W 14757170666537746568
def w116 : Sig := W 14766740961777025194
def w117 : Sig := W 47851476196393130
def w118 : Sig := W 18398836449405684804
def w119 : Sig := W 3727573847591551146
def w120 : Sig := W 17216923606038006988
def w121 : Sig := W 4919281870686178508
def w122 : Sig := W 5787390436101386480
def w123 : Sig := W 18422817605466914560
def w124 : Sig := W 12297641735351828480
def w125 : Sig := W 18389228770771053090
def w126 : Sig := W 18432388338792857480
def w127 : Sig := W 57421479377895560
def w128 : Sig := W 18446650542206724846
def w129 : Sig := W 3689480167726754474
def w130 : Sig := W 18229719139968940280
def w131 : Sig := W 3472398939849781360
def w132 : Sig := W 3688579418595293040
def w133 : Sig := W 14699973779589745732
def w134 : Sig := W 14757245141270676548
def w135 : Sig := W 17361464872083148880
def w136 : Sig := W 187647121205930
def w137 : Sig := W 18398892232440938240
def w138 : Sig := W 6187102340690804940
def w139 : Sig := W 38281473014890700
def w140 : Sig := W 16927600444109941482
def w141 : Sig := W 65866149587976426
def w142 : Sig := W 6143003626529903936
def w143 : Sig := W 18429010879589711808
def w144 : Sig := W 18446743803126611904
def w145 : Sig := W 4557430618215890688
def w146 : Sig := W 52355144544288954
def w147 : Sig := W 13455272147882261178
def w148 : Sig := W 6129492621486216464
def w149 : Sig := W 18446743184651321136
def w150 : Sig := W 14974414888423640832
def w151 : Sig := W 6144129543616877892
def w152 : Sig := W 187939178982126
def w153 : Sig := W 18440833009002938346
def w154 : Sig := W 18067028536127584954
def w155 : Sig := W 18086169109426273018
def w156 : Sig := W 18067028811005491962
def w157 : Sig := W 6144129251559101696
def w158 : Sig := W 18445899584354713584
def w159 : Sig := W 18389042583938728140
def w160 : Sig := W 18442521678474969024
def w161 : Sig := W 6148821159733690436
def w162 : Sig := W 18084955179869448938
def w163 : Sig := W 6147507226158323008
def w164 : Sig := W 1085086087011827724
def w165 : Sig := W 18427509951728167594
def w166 : Sig := W 57685860384829692
def w167 : Sig := W 17364755143450165452
def w168 : Sig := W 3378575894642892
def w169 : Sig := W 18084954904991541930
def w170 : Sig := W 6147506951280416000
def w171 : Sig := W 57420946801950732
def w172 : Sig := W 12297917687000660730
def w173 : Sig := W 3689293396778877132
def w174 : Sig := W 13455342791504362234
def w175 : Sig := W 18085025548613642986
def w176 : Sig := W 18374399485645093626
def w177 : Sig := W 66991774617174186
def w178 : Sig := W 1229576500644173136
def w179 : Sig := W 52355419422195962
def w180 : Sig := W 6129492896364123472
def w181 : Sig := W 18388478689092370416
def w182 : Sig := W 3688729501932519408
def w183 : Sig := W 361699760383788036
def w184 : Sig := W 18398892524498714436
def w185 : Sig := W 6147488534460646464
def w186 : Sig := W 18442465603381939392
def w187 : Sig := W 70369749216395498
def w188 : Sig := W 12321755047556786926
def w189 : Sig := W 4222176191250444
def w190 : Sig := W 52636550801588394
def w191 : Sig := W 12320347724212513530
def w192 : Sig := W 70369474338488490
def w193 : Sig := W 47851819793776890
def w194 : Sig := W 6124989296735704400
def w195 : Sig := W 18374967890207113200
def w196 : Sig := W 9838263798036203724
def w197 : Sig := W 12321754755499010730
def w198 : Sig := W 17216960843404471978
def w199 : Sig := W 18229723503655714032
def w200 : Sig := W 13455272422760168186
def w201 : Sig := W 3689349471871906764
def w202 : Sig := W 361700859895416068
def w203 : Sig := W 18085043140799691498
def w204 : Sig := W 13527612247705893802
def w205 : Sig := W 18085042865921784490
def w206 : Sig := W 18422818679208738810
def p0 : Nat × List (Nat × Nat × Nat) := (3,[])
def p1 : Nat × List (Nat × Nat × Nat) := (8,[])
def p2 : Nat × List (Nat × Nat × Nat) := (9,[])
def p3 : Nat × List (Nat × Nat × Nat) := (9,[(0,0,1)])
def p4 : Nat × List (Nat × Nat × Nat) := (9,[(1,0,1)])
def p5 : Nat × List (Nat × Nat × Nat) := (9,[(3,0,1)])
def p6 : Nat × List (Nat × Nat × Nat) := (11,[])
def p7 : Nat × List (Nat × Nat × Nat) := (11,[(3,0,1)])
def p8 : Nat × List (Nat × Nat × Nat) := (12,[])
def p9 : Nat × List (Nat × Nat × Nat) := (13,[])
def p10 : Nat × List (Nat × Nat × Nat) := (0,[])
def p11 : Nat × List (Nat × Nat × Nat) := (4,[])
def p12 : Nat × List (Nat × Nat × Nat) := (6,[])
def p13 : Nat × List (Nat × Nat × Nat) := (9,[(0,0,1),(3,4,2)])
def p14 : Nat × List (Nat × Nat × Nat) := (9,[(1,0,2)])
def p15 : Nat × List (Nat × Nat × Nat) := (9,[(3,0,2)])
def p16 : Nat × List (Nat × Nat × Nat) := (10,[])
def p17 : Nat × List (Nat × Nat × Nat) := (11,[(0,0,1)])
def p18 : Nat × List (Nat × Nat × Nat) := (12,[(3,0,1)])
def p19 : Nat × List (Nat × Nat × Nat) := (0,[(0,0,1)])
def p20 : Nat × List (Nat × Nat × Nat) := (9,[(1,0,3)])
def p21 : Nat × List (Nat × Nat × Nat) := (9,[(1,1,3)])
def p22 : Nat × List (Nat × Nat × Nat) := (9,[(3,0,3)])
def p23 : Nat × List (Nat × Nat × Nat) := (9,[(3,1,3)])
def p24 : Nat × List (Nat × Nat × Nat) := (7,[])
def p25 : Nat × List (Nat × Nat × Nat) := (3,[(1,0,1)])
def p26 : Nat × List (Nat × Nat × Nat) := (8,[(1,0,2)])
def p27 : Nat × List (Nat × Nat × Nat) := (9,[(1,0,1),(1,0,2)])
def p28 : Nat × List (Nat × Nat × Nat) := (11,[(1,0,1)])
def p29 : Nat × List (Nat × Nat × Nat) := (11,[(2,0,1)])
def p30 : Nat × List (Nat × Nat × Nat) := (12,[(1,0,1)])
def p31 : Nat × List (Nat × Nat × Nat) := (8,[(2,1,3)])
def p32 : Nat × List (Nat × Nat × Nat) := (9,[(2,0,1)])
def p33 : Nat × List (Nat × Nat × Nat) := (10,[(2,1,2)])
def p34 : Nat × List (Nat × Nat × Nat) := (11,[(2,1,2)])
def p35 : Nat × List (Nat × Nat × Nat) := (13,[(2,0,2)])
def p36 : Nat × List (Nat × Nat × Nat) := (3,[(1,1,2)])
def p37 : Nat × List (Nat × Nat × Nat) := (8,[(1,2,3)])
def p38 : Nat × List (Nat × Nat × Nat) := (12,[(1,1,2)])
def p39 : Nat × List (Nat × Nat × Nat) := (13,[(1,1,2)])
def p40 : Nat × List (Nat × Nat × Nat) := (12,[(1,2,3)])
def p41 : Nat × List (Nat × Nat × Nat) := (9,[(0,0,3),(1,4,1)])
def p42 : Nat × List (Nat × Nat × Nat) := (10,[(1,2,3)])
def p43 : Nat × List (Nat × Nat × Nat) := (11,[(1,2,3)])
def p44 : Nat × List (Nat × Nat × Nat) := (4,[(1,1,2)])
def p45 : Nat × List (Nat × Nat × Nat) := (13,[(1,2,3)])
def p46 : Nat × List (Nat × Nat × Nat) := (9,[(2,0,1),(3,4,2)])
def p47 : Nat × List (Nat × Nat × Nat) := (11,[(2,0,1),(1,4,2)])
def p48 : Nat × List (Nat × Nat × Nat) := (9,[(2,0,1),(1,4,3)])
def p49 : Nat × List (Nat × Nat × Nat) := (11,[(2,0,1),(1,4,3)])
def p50 : Nat × List (Nat × Nat × Nat) := (9,[(2,0,1),(3,4,3)])
def p51 : Nat × List (Nat × Nat × Nat) := (11,[(2,0,1),(3,4,3)])
def p52 : Nat × List (Nat × Nat × Nat) := (9,[(0,0,3),(3,4,1)])
def p53 : Nat × List (Nat × Nat × Nat) := (9,[(1,1,3),(2,4,0)])
def p54 : Nat × List (Nat × Nat × Nat) := (13,[(1,0,2)])
def p55 : Nat × List (Nat × Nat × Nat) := (11,[(0,0,3)])
def p56 : Nat × List (Nat × Nat × Nat) := (2,[])
def p57 : Nat × List (Nat × Nat × Nat) := (4,[(2,0,2)])
def p58 : Nat × List (Nat × Nat × Nat) := (9,[(0,0,3)])
def p59 : Nat × List (Nat × Nat × Nat) := (9,[(2,0,3)])
def p60 : Nat × List (Nat × Nat × Nat) := (11,[(0,0,3),(3,4,1)])
def p61 : Nat × List (Nat × Nat × Nat) := (8,[(3,0,2)])
def p62 : Nat × List (Nat × Nat × Nat) := (9,[(3,0,1),(3,0,2)])
def p63 : Nat × List (Nat × Nat × Nat) := (8,[(1,1,3)])
def p64 : Nat × List (Nat × Nat × Nat) := (10,[(1,1,2)])
def p65 : Nat × List (Nat × Nat × Nat) := (11,[(1,1,2)])
def p66 : Nat × List (Nat × Nat × Nat) := (10,[(1,1,3)])
def p67 : Nat × List (Nat × Nat × Nat) := (8,[(2,2,3)])
def p68 : Nat × List (Nat × Nat × Nat) := (10,[(2,1,3)])
def p69 : Nat × List (Nat × Nat × Nat) := (9,[(3,0,2),(0,0,1)])
def p70 : Nat × List (Nat × Nat × Nat) := (12,[(2,1,2)])
def p71 : Nat × List (Nat × Nat × Nat) := (13,[(2,1,2)])
def p72 : Nat × List (Nat × Nat × Nat) := (10,[(3,2,3)])
def p73 : Nat × List (Nat × Nat × Nat) := (11,[(3,2,3)])
def p74 : Nat × List (Nat × Nat × Nat) := (12,[(3,2,3)])
def p75 : Nat × List (Nat × Nat × Nat) := (13,[(3,2,3)])
def p76 : Nat × List (Nat × Nat × Nat) := (9,[(0,0,2)])
def p77 : Nat × List (Nat × Nat × Nat) := (3,[(3,0,1)])
def p78 : Nat × List (Nat × Nat × Nat) := (11,[(1,0,3)])
def p79 : Nat × List (Nat × Nat × Nat) := (11,[(2,0,3)])
def p80 : Nat × List (Nat × Nat × Nat) := (11,[(3,0,3)])
def p81 : Nat × List (Nat × Nat × Nat) := (9,[(3,0,3),(1,0,2)])
def p82 : Nat × List (Nat × Nat × Nat) := (11,[(2,1,2),(1,1,2)])
def p83 : Nat × List (Nat × Nat × Nat) := (9,[(2,0,1),(1,0,2)])
def p84 : Nat × List (Nat × Nat × Nat) := (11,[(2,1,2),(1,4,0)])
def p85 : Nat × List (Nat × Nat × Nat) := (5,[])
def p86 : Nat × List (Nat × Nat × Nat) := (1,[])
def p87 : Nat × List (Nat × Nat × Nat) := (11,[(0,1,3)])
def p88 : Nat × List (Nat × Nat × Nat) := (12,[(1,0,1),(2,4,3)])
def p89 : Nat × List (Nat × Nat × Nat) := (11,[(2,1,3)])
def p90 : Nat × List (Nat × Nat × Nat) := (11,[(3,1,3)])
def p91 : Nat × List (Nat × Nat × Nat) := (8,[(1,0,2),(0,4,1)])
def p92 : Nat × List (Nat × Nat × Nat) := (11,[(1,1,3)])
def p93 : Nat × List (Nat × Nat × Nat) := (11,[(2,1,3),(3,1,3),(1,5,2)])
def p94 : Nat × List (Nat × Nat × Nat) := (11,[(2,1,3),(3,1,3)])
def p95 : Nat × List (Nat × Nat × Nat) := (11,[(3,1,3),(1,4,2)])
def p96 : Nat × List (Nat × Nat × Nat) := (9,[(0,0,3),(1,0,2)])
def p97 : Nat × List (Nat × Nat × Nat) := (11,[(1,2,3),(2,4,0)])
def p98 : Nat × List (Nat × Nat × Nat) := (11,[(3,2,3),(1,2,3)])
def p99 : Nat × List (Nat × Nat × Nat) := (3,[(3,0,1),(1,3,2)])
def p100 : Nat × List (Nat × Nat × Nat) := (11,[(2,0,2)])
def p101 : Nat × List (Nat × Nat × Nat) := (9,[(3,0,2),(1,0,3)])
def p102 : Nat × List (Nat × Nat × Nat) := (0,[(1,1,2)])
def p103 : Nat × List (Nat × Nat × Nat) := (7,[(2,0,1)])
def p104 : Nat × List (Nat × Nat × Nat) := (0,[(2,1,2)])
def p105 : Nat × List (Nat × Nat × Nat) := (7,[(1,1,2)])
def p106 : Nat × List (Nat × Nat × Nat) := (6,[(0,0,1)])
def p107 : Nat × List (Nat × Nat × Nat) := (9,[(1,0,2),(2,4,1)])
def p108 : Nat × List (Nat × Nat × Nat) := (6,[(3,0,1)])
def p109 : Nat × List (Nat × Nat × Nat) := (10,[(2,0,1),(1,4,2)])
def p110 : Nat × List (Nat × Nat × Nat) := (11,[(2,1,2),(1,0,2)])
def p111 : Nat × List (Nat × Nat × Nat) := (11,[(1,0,2),(1,2,3)])
def p112 : Nat × List (Nat × Nat × Nat) := (11,[(1,0,2)])
def p113 : Nat × List (Nat × Nat × Nat) := (11,[(0,0,3),(1,4,2)])
def p114 : Nat × List (Nat × Nat × Nat) := (9,[(1,0,2),(0,4,3)])
def p115 : Nat × List (Nat × Nat × Nat) := (6,[(0,1,2)])
def p116 : Nat × List (Nat × Nat × Nat) := (6,[(2,1,2)])
def p117 : Nat × List (Nat × Nat × Nat) := (10,[(0,0,3),(1,4,2)])
def p118 : Nat × List (Nat × Nat × Nat) := (11,[(0,0,3),(1,4,1)])
def p119 : Nat × List (Nat × Nat × Nat) := (9,[(0,0,3),(3,4,2)])
def p120 : Nat × List (Nat × Nat × Nat) := (9,[(0,1,3),(1,4,0)])
def p121 : Nat × List (Nat × Nat × Nat) := (10,[(0,1,3)])
def p122 : Nat × List (Nat × Nat × Nat) := (9,[(0,1,3)])
def p123 : Nat × List (Nat × Nat × Nat) := (9,[(2,0,3),(3,0,2)])
def p124 : Nat × List (Nat × Nat × Nat) := (9,[(2,0,3),(3,4,2)])
def p125 : Nat × List (Nat × Nat × Nat) := (9,[(0,1,2),(1,4,0)])
def p126 : Nat × List (Nat × Nat × Nat) := (9,[(1,0,2),(0,4,1)])
def p127 : Nat × List (Nat × Nat × Nat) := (13,[(0,0,1)])
def p128 : Nat × List (Nat × Nat × Nat) := (9,[(2,0,2)])
def p129 : Nat × List (Nat × Nat × Nat) := (9,[(0,1,2)])
def p130 : Nat × List (Nat × Nat × Nat) := (9,[(2,1,2)])
def p131 : Nat × List (Nat × Nat × Nat) := (9,[(3,1,2)])
def p132 : Nat × List (Nat × Nat × Nat) := (9,[(1,1,3),(0,4,2)])
def p133 : Nat × List (Nat × Nat × Nat) := (9,[(3,2,3),(3,4,1)])
def p134 : Nat × List (Nat × Nat × Nat) := (10,[(2,1,2),(2,4,3)])
def p135 : Nat × List (Nat × Nat × Nat) := (13,[(3,0,1)])
def p136 : Nat × List (Nat × Nat × Nat) := (11,[(2,1,2),(1,4,0),(1,2,3)])
def p137 : Nat × List (Nat × Nat × Nat) := (11,[(2,1,2),(1,2,3)])
def p138 : Nat × List (Nat × Nat × Nat) := (9,[(1,1,2)])
def p139 : Nat × List (Nat × Nat × Nat) := (11,[(0,1,2)])
def p140 : Nat × List (Nat × Nat × Nat) := (9,[(0,1,3),(3,4,2)])
def p141 : Nat × List (Nat × Nat × Nat) := (9,[(3,2,3),(1,4,1)])
def p142 : Nat × List (Nat × Nat × Nat) := (9,[(0,1,3),(1,4,2)])
def p143 : Nat × List (Nat × Nat × Nat) := (9,[(2,1,3)])
def p144 : Nat × List (Nat × Nat × Nat) := (3,[(2,1,2)])
def p145 : Nat × List (Nat × Nat × Nat) := (9,[(2,1,3),(3,1,3)])
def p146 : Nat × List (Nat × Nat × Nat) := (9,[(1,1,3),(2,4,2)])
def p147 : Nat × List (Nat × Nat × Nat) := (9,[(1,1,2),(2,4,3)])
def p148 : Nat × List (Nat × Nat × Nat) := (9,[(1,1,2),(0,4,3)])
def p149 : Nat × List (Nat × Nat × Nat) := (11,[(2,1,2),(1,2,3),(2,5,0)])
def p150 : Nat × List (Nat × Nat × Nat) := (9,[(0,2,3)])
def p151 : Nat × List (Nat × Nat × Nat) := (9,[(2,2,3)])
def p152 : Nat × List (Nat × Nat × Nat) := (9,[(3,2,3)])
def p153 : Nat × List (Nat × Nat × Nat) := (9,[(1,0,2),(2,4,3)])
def p154 : Nat × List (Nat × Nat × Nat) := (9,[(2,2,3),(1,4,0)])
def p155 : Nat × List (Nat × Nat × Nat) := (9,[(1,2,3)])
def p156 : Nat × List (Nat × Nat × Nat) := (12,[(2,1,3)])
def p157 : Nat × List (Nat × Nat × Nat) := (8,[(0,1,2)])
def p158 : Nat × List (Nat × Nat × Nat) := (3,[(2,1,2),(1,3,0)])
def p159 : Nat × List (Nat × Nat × Nat) := (13,[(0,1,3)])
def p160 : Nat × List (Nat × Nat × Nat) := (11,[(2,2,3)])
def p161 : Nat × List (Nat × Nat × Nat) := (13,[(2,1,3)])
def s0 : List Sig := [w0,w1,w2,w3,w4,w5]
def c0r := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 6 s0.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s1 : List Sig := [w6,w1,w2,w4,w5]
def c1r := [p10,p11,p12,p13,p14,p15,p16,p17,p18,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p1ok : Zw true (W goal) 6 s1.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c1r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s2 : List Sig := [w1,w2,w3,w4,w5,w7]
def c2r := [p19,p0,p12,p2,p20,p21,p22,p23,p16,p6,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p2ok : Zw true (W goal) 6 s2.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c2r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s3 : List Sig := [w8,w1,w2,w3,w4,w5]
def c3r := [p0,p11,p12,p24,p1,p2,p3,p16,p6,p17,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p3ok : Zw true (W goal) 7 s3.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c3r.map (ZR true cuts)) (known := [s0,s1,s2])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p0ok
    · exact p1ok
    · exact p2ok
  · decide +kernel
def s4 : List Sig := [w1,w2,w9,w10,w4,w5]
def c4r := [p25,p12,p26,p27,p14,p6,p28,p29,p7,p30,p18,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p4ok : Zw true (W goal) 6 s4.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c4r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s5 : List Sig := [w11,w1,w9,w3,w4,w5]
def c5r := [p0,p11,p12,p31,p2,p4,p32,p5,p33,p34,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p5ok : Zw true (W goal) 6 s5.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c5r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s6 : List Sig := [w12,w1,w2,w3,w4,w5]
def c6r := [p0,p11,p12,p1,p2,p4,p32,p5,p16,p6,p8,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p6ok : Zw true (W goal) 6 s6.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c6r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s7 : List Sig := [w1,w2,w9,w4,w13,w5]
def c7r := [p36,p12,p37,p2,p4,p32,p5,p6,p28,p38,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p7ok : Zw true (W goal) 6 s7.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c7r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s8 : List Sig := [w14,w1,w9,w3,w4,w15]
def c8r := [p0,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p8ok : Zw true (W goal) 5 s8.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c8r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s9 : List Sig := [w1,w2,w16,w3,w4,w15]
def c9r := [p41,p42,p43,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p9ok : Zw true (W goal) 5 s9.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c9r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s10 : List Sig := [w17,w1,w2,w3,w4,w15]
def c10r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p10ok : Zw true (W goal) 5 s10.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c10r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s11 : List Sig := [w1,w2,w9,w3,w4,w15]
def c11r := [p0,p44,p12,p2,p4,p32,p5,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p11ok : Zw true (W goal) 6 s11.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c11r.map (ZR true cuts)) (known := [s8,s9,s10])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p8ok
    · exact p9ok
    · exact p10ok
  · decide +kernel
def s12 : List Sig := [w1,w2,w9,w3,w4,w5]
def c12r := [p0,p11,p12,p1,p2,p4,p16,p6,p28,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p12ok : Zw true (W goal) 7 s12.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c12r.map (ZR true cuts)) (known := [s0,s4,s5,s6,s7,s11])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p0ok
    · exact p4ok
    · exact p5ok
    · exact p6ok
    · exact p7ok
    · exact p11ok
  · decide +kernel
def s13 : List Sig := [w1,w2,w18,w4,w5]
def c13r := [p10,p12,p14,p46,p15,p16,p29,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p13ok : Zw true (W goal) 6 s13.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c13r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s14 : List Sig := [w1,w2,w3,w19,w5]
def c14r := [p0,p11,p12,p32,p47,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p14ok : Zw true (W goal) 6 s14.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c14r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s15 : List Sig := [w1,w2,w3,w4,w20]
def c15r := [p0,p11,p12,p48,p49,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p15ok : Zw true (W goal) 6 s15.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c15r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s16 : List Sig := [w1,w2,w21,w3,w4]
def c16r := [p10,p12,p1,p50,p51,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p16ok : Zw true (W goal) 6 s16.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c16r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s17 : List Sig := [w22,w1,w2,w3,w4,w5]
def c17r := [p0,p11,p12,p1,p2,p32,p16,p6,p29,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p17ok : Zw true (W goal) 7 s17.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c17r.map (ZR true cuts)) (known := [s13,s14,s15,s16])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p13ok
    · exact p14ok
    · exact p15ok
    · exact p16ok
  · decide +kernel
def s18 : List Sig := [w11,w23,w3,w24,w5]
def c18r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p18ok : Zw true (W goal) 4 s18.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c18r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s19 : List Sig := [w11,w1,w3,w24,w5]
def c19r := [p12,p2,p4,p5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p19ok : Zw true (W goal) 5 s19.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c19r.map (ZR true cuts)) (known := [s18])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p18ok
  · decide +kernel
def s20 : List Sig := [w11,w1,w2,w3,w24,w5]
def c20r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p20ok : Zw true (W goal) 5 s20.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c20r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s21 : List Sig := [w25,w1,w3,w24,w5]
def c21r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p21ok : Zw true (W goal) 4 s21.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c21r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s22 : List Sig := [w1,w3,w4,w24,w5,w26]
def c22r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p22ok : Zw true (W goal) 5 s22.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c22r.map (ZR true cuts)) (known := [s21])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p21ok
  · decide +kernel
def s23 : List Sig := [w27,w1,w3,w4,w24,w5]
def c23r := [p1,p52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p23ok : Zw true (W goal) 5 s23.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c23r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s24 : List Sig := [w28,w1,w2,w3,w24,w5]
def c24r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p24ok : Zw true (W goal) 5 s24.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c24r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s25 : List Sig := [w1,w2,w3,w4,w5,w29]
def c25r := [p53,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p25ok : Zw true (W goal) 5 s25.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c25r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s26 : List Sig := [w30,w1,w2,w3,w4,w5]
def c26r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p26ok : Zw true (W goal) 5 s26.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c26r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s27 : List Sig := [w1,w2,w3,w4,w24,w5]
def c27r := [p12,p1,p2,p3,p4,p5,p16,p6,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p27ok : Zw true (W goal) 6 s27.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c27r.map (ZR true cuts)) (known := [s19,s20,s22,s23,s24,s25,s26])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p19ok
    · exact p20ok
    · exact p22ok
    · exact p23ok
    · exact p24ok
    · exact p25ok
    · exact p26ok
  · decide +kernel
def s28 : List Sig := [w11,w0,w1,w3,w24,w5]
def c28r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p28ok : Zw true (W goal) 5 s28.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c28r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s29 : List Sig := [w0,w1,w2,w3,w4,w24,w5]
def c29r := [p2,p5,p9,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p29ok : Zw true (W goal) 6 s29.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c29r.map (ZR true cuts)) (known := [s24,s28])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p24ok
    · exact p28ok
  · decide +kernel
def s30 : List Sig := [w28,w23,w2,w3,w4,w5]
def c30r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p30ok : Zw true (W goal) 5 s30.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c30r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s31 : List Sig := [w1,w2,w3,w4,w5,w31]
def c31r := [p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p31ok : Zw true (W goal) 5 s31.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c31r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s32 : List Sig := [w32,w1,w2,w3,w4,w5]
def c32r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p32ok : Zw true (W goal) 5 s32.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c32r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s33 : List Sig := [w28,w1,w3,w4,w5,w26]
def c33r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p33ok : Zw true (W goal) 5 s33.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c33r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s34 : List Sig := [w27,w28,w1,w3,w4,w5]
def c34r := [p1,p52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p34ok : Zw true (W goal) 5 s34.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c34r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s35 : List Sig := [w28,w1,w2,w3,w4,w5]
def c35r := [p12,p1,p3,p4,p5,p16,p6,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p35ok : Zw true (W goal) 6 s35.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c35r.map (ZR true cuts)) (known := [s24,s30,s31,s32,s33,s34])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p24ok
    · exact p30ok
    · exact p31ok
    · exact p32ok
    · exact p33ok
    · exact p34ok
  · decide +kernel
def s36 : List Sig := [w0,w23,w2,w3,w4,w5]
def c36r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p36ok : Zw true (W goal) 5 s36.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c36r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s37 : List Sig := [w28,w0,w1,w2,w3,w4,w5]
def c37r := [p12,p2,p5,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p37ok : Zw true (W goal) 6 s37.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c37r.map (ZR true cuts)) (known := [s24,s36])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p24ok
    · exact p36ok
  · decide +kernel
def s38 : List Sig := [w1,w2,w10,w4,w5,w33]
def c38r := [p10,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p38ok : Zw true (W goal) 5 s38.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c38r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s39 : List Sig := [w34,w1,w2,w4,w5,w33]
def c39r := [p16,p55]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p39ok : Zw true (W goal) 5 s39.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c39r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s40 : List Sig := [w1,w35,w3,w4,w33]
def c40r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p40ok : Zw true (W goal) 4 s40.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c40r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s41 : List Sig := [w1,w2,w3,w4,w33,w36]
def c41r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p41ok : Zw true (W goal) 5 s41.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c41r.map (ZR true cuts)) (known := [s40])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p40ok
  · decide +kernel
def s42 : List Sig := [w11,w1,w3,w4,w5,w33]
def c42r := [p33,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p42ok : Zw true (W goal) 5 s42.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c42r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s43 : List Sig := [w37,w2,w4,w5,w33]
def c43r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p43ok : Zw true (W goal) 4 s43.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c43r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s44 : List Sig := [w1,w2,w4,w38,w5]
def c44r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p44ok : Zw true (W goal) 4 s44.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c44r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s45 : List Sig := [w1,w2,w4,w13,w5,w33]
def c45r := [p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p45ok : Zw true (W goal) 5 s45.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c45r.map (ZR true cuts)) (known := [s43,s44])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p43ok
    · exact p44ok
  · decide +kernel
def s46 : List Sig := [w39,w1,w2,w4,w5,w33]
def c46r := [p56,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p46ok : Zw true (W goal) 5 s46.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c46r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s47 : List Sig := [w1,w2,w40,w4,w5,w33]
def c47r := [p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p47ok : Zw true (W goal) 5 s47.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c47r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s48 : List Sig := [w41,w1,w2,w4,w5,w33]
def c48r := [p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p48ok : Zw true (W goal) 5 s48.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c48r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s49 : List Sig := [w42,w1,w2,w3,w15]
def c49r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p49ok : Zw true (W goal) 4 s49.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c49r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s50 : List Sig := [w1,w2,w3,w4,w33,w15]
def c50r := [p2,p42,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p50ok : Zw true (W goal) 5 s50.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c50r.map (ZR true cuts)) (known := [s49])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p49ok
  · decide +kernel
def s51 : List Sig := [w42,w1,w2,w3,w4,w5]
def c51r := [p2,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p51ok : Zw true (W goal) 5 s51.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c51r.map (ZR true cuts)) (known := [s49])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p49ok
  · decide +kernel
def s52 : List Sig := [w43,w1,w2,w3,w4,w33]
def c52r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p52ok : Zw true (W goal) 5 s52.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c52r.map (ZR true cuts)) (known := [s40])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p40ok
  · decide +kernel
def s53 : List Sig := [w1,w2,w3,w4,w5,w33]
def c53r := [p0,p57,p2,p58,p21,p59,p23,p16,p6,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p53ok : Zw true (W goal) 6 s53.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c53r.map (ZR true cuts)) (known := [s25,s38,s39,s41,s42,s45,s46,s47,s48,s50,s51,s52])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p25ok
    · exact p38ok
    · exact p39ok
    · exact p41ok
    · exact p42ok
    · exact p45ok
    · exact p46ok
    · exact p47ok
    · exact p48ok
    · exact p50ok
    · exact p51ok
    · exact p52ok
  · decide +kernel
def s54 : List Sig := [w27,w0,w1,w3,w4,w33]
def c54r := [p11,p1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p54ok : Zw true (W goal) 5 s54.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c54r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s55 : List Sig := [w0,w1,w2,w3,w4,w5,w33]
def c55r := [p0,p11,p1,p7,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p55ok : Zw true (W goal) 6 s55.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c55r.map (ZR true cuts)) (known := [s52,s54])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p52ok
    · exact p54ok
  · decide +kernel
def s56 : List Sig := [w43,w1,w35,w3,w4,w5]
def c56r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p56ok : Zw true (W goal) 5 s56.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c56r.map (ZR true cuts)) (known := [s40])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p40ok
  · decide +kernel
def s57 : List Sig := [w11,w1,w3,w44,w5]
def c57r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p57ok : Zw true (W goal) 4 s57.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c57r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s58 : List Sig := [w37,w2,w44,w5]
def c58r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p58ok : Zw true (W goal) 3 s58.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c58r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s59 : List Sig := [w1,w2,w44,w13,w5]
def c59r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p59ok : Zw true (W goal) 4 s59.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c59r.map (ZR true cuts)) (known := [s58])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p58ok
  · decide +kernel
def s60 : List Sig := [w1,w2,w3,w44,w15]
def c60r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p60ok : Zw true (W goal) 4 s60.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c60r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s61 : List Sig := [w1,w2,w3,w4,w44,w5]
def c61r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p61ok : Zw true (W goal) 5 s61.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c61r.map (ZR true cuts)) (known := [s57,s59,s60])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p57ok
    · exact p59ok
    · exact p60ok
  · decide +kernel
def s62 : List Sig := [w43,w1,w2,w10,w4,w5]
def c62r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p62ok : Zw true (W goal) 5 s62.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c62r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s63 : List Sig := [w43,w34,w1,w2,w4,w5]
def c63r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p63ok : Zw true (W goal) 5 s63.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c63r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s64 : List Sig := [w43,w11,w1,w3,w4,w5]
def c64r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p64ok : Zw true (W goal) 5 s64.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c64r.map (ZR true cuts)) (known := [s57])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p57ok
  · decide +kernel
def s65 : List Sig := [w43,w37,w2,w4,w5]
def c65r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p65ok : Zw true (W goal) 4 s65.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c65r.map (ZR true cuts)) (known := [s58])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p58ok
  · decide +kernel
def s66 : List Sig := [w43,w1,w2,w4,w13,w5]
def c66r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p66ok : Zw true (W goal) 5 s66.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c66r.map (ZR true cuts)) (known := [s59,s65])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p59ok
    · exact p65ok
  · decide +kernel
def s67 : List Sig := [w43,w39,w1,w2,w4,w5]
def c67r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p67ok : Zw true (W goal) 5 s67.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c67r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s68 : List Sig := [w43,w1,w2,w3,w4,w15]
def c68r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p68ok : Zw true (W goal) 5 s68.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c68r.map (ZR true cuts)) (known := [s60])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p60ok
  · decide +kernel
def s69 : List Sig := [w43,w1,w2,w3,w4,w5]
def c69r := [p0,p2,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p69ok : Zw true (W goal) 6 s69.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c69r.map (ZR true cuts)) (known := [s32,s52,s56,s61,s62,s63,s64,s66,s67,s68])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p32ok
    · exact p52ok
    · exact p56ok
    · exact p61ok
    · exact p62ok
    · exact p63ok
    · exact p64ok
    · exact p66ok
    · exact p67ok
    · exact p68ok
  · decide +kernel
def s70 : List Sig := [w0,w1,w35,w3,w4,w5]
def c70r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p70ok : Zw true (W goal) 5 s70.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c70r.map (ZR true cuts)) (known := [s40])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p40ok
  · decide +kernel
def s71 : List Sig := [w43,w0,w1,w2,w3,w4,w5]
def c71r := [p0,p1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p71ok : Zw true (W goal) 6 s71.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c71r.map (ZR true cuts)) (known := [s52,s70])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p52ok
    · exact p70ok
  · decide +kernel
def s72 : List Sig := [w0,w1,w45,w4,w5]
def c72r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p72ok : Zw true (W goal) 4 s72.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c72r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s73 : List Sig := [w0,w1,w10,w4,w5,w26]
def c73r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p73ok : Zw true (W goal) 5 s73.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c73r.map (ZR true cuts)) (known := [s72])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p72ok
  · decide +kernel
def s74 : List Sig := [w27,w0,w1,w10,w4,w5]
def c74r := [p26,p60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p74ok : Zw true (W goal) 5 s74.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c74r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s75 : List Sig := [w0,w1,w2,w10,w4,w5]
def c75r := [p12,p26,p14,p6,p17,p28,p7,p30,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p75ok : Zw true (W goal) 6 s75.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c75r.map (ZR true cuts)) (known := [s38,s62,s73,s74])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p38ok
    · exact p62ok
    · exact p73ok
    · exact p74ok
  · decide +kernel
def s76 : List Sig := [w27,w0,w34,w1,w4,w5]
def c76r := [p61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p76ok : Zw true (W goal) 5 s76.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c76r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s77 : List Sig := [w0,w34,w1,w2,w4,w5]
def c77r := [p11,p12,p61,p62,p15,p16,p6,p7,p18,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p77ok : Zw true (W goal) 6 s77.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c77r.map (ZR true cuts)) (known := [s39,s63,s76])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p39ok
    · exact p63ok
    · exact p76ok
  · decide +kernel
def s78 : List Sig := [w27,w0,w1,w3,w4,w36]
def c78r := [p1,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p78ok : Zw true (W goal) 5 s78.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c78r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s79 : List Sig := [w0,w1,w2,w3,w4,w5,w36]
def c79r := [p0,p1,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p79ok : Zw true (W goal) 6 s79.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c79r.map (ZR true cuts)) (known := [s41,s70,s78])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p41ok
    · exact p70ok
    · exact p78ok
  · decide +kernel
def s80 : List Sig := [w0,w1,w3,w4,w46,w5]
def c80r := [p0,p11,p12,p63,p2,p3,p4,p5,p64,p65,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p80ok : Zw true (W goal) 6 s80.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c80r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s81 : List Sig := [w11,w0,w23,w3,w4,w5]
def c81r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p81ok : Zw true (W goal) 5 s81.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c81r.map (ZR true cuts)) (known := [s18])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p18ok
  · decide +kernel
def s82 : List Sig := [w0,w1,w3,w4,w5,w47]
def c82r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p82ok : Zw true (W goal) 5 s82.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c82r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s83 : List Sig := [w14,w0,w1,w3,w4,w5]
def c83r := [p31,p52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p83ok : Zw true (W goal) 5 s83.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c83r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s84 : List Sig := [w11,w0,w1,w3,w4,w5]
def c84r := [p12,p31,p2,p3,p4,p5,p33,p34,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p84ok : Zw true (W goal) 6 s84.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c84r.map (ZR true cuts)) (known := [s19,s28,s42,s64,s81,s82,s83])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p19ok
    · exact p28ok
    · exact p42ok
    · exact p64ok
    · exact p81ok
    · exact p82ok
    · exact p83ok
  · decide +kernel
def s85 : List Sig := [w11,w0,w1,w2,w3,w4,w5]
def c85r := [p2,p3,p5,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p85ok : Zw true (W goal) 6 s85.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c85r.map (ZR true cuts)) (known := [s20,s36])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p20ok
    · exact p36ok
  · decide +kernel
def s86 : List Sig := [w0,w1,w48,w3,w4,w5]
def c86r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p86ok : Zw true (W goal) 5 s86.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c86r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s87 : List Sig := [w0,w37,w4,w5,w26]
def c87r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p87ok : Zw true (W goal) 4 s87.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c87r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s88 : List Sig := [w0,w1,w4,w13,w5,w26]
def c88r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p88ok : Zw true (W goal) 5 s88.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c88r.map (ZR true cuts)) (known := [s87])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p87ok
  · decide +kernel
def s89 : List Sig := [w25,w0,w1,w3,w15]
def c89r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p89ok : Zw true (W goal) 4 s89.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c89r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s90 : List Sig := [w0,w1,w3,w4,w26,w15]
def c90r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p90ok : Zw true (W goal) 5 s90.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c90r.map (ZR true cuts)) (known := [s89])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p89ok
  · decide +kernel
def s91 : List Sig := [w25,w0,w1,w3,w4,w5]
def c91r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p91ok : Zw true (W goal) 5 s91.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c91r.map (ZR true cuts)) (known := [s21,s89])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p21ok
    · exact p89ok
  · decide +kernel
def s92 : List Sig := [w0,w1,w3,w4,w5,w26]
def c92r := [p0,p11,p1,p66,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p92ok : Zw true (W goal) 6 s92.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c92r.map (ZR true cuts)) (known := [s22,s33,s73,s86,s88,s90,s91])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p22ok
    · exact p33ok
    · exact p73ok
    · exact p86ok
    · exact p88ok
    · exact p90ok
    · exact p91ok
  · decide +kernel
def s93 : List Sig := [w27,w0,w37,w4,w5]
def c93r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p93ok : Zw true (W goal) 4 s93.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c93r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s94 : List Sig := [w27,w0,w1,w4,w13,w5]
def c94r := [p37,p52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p94ok : Zw true (W goal) 5 s94.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c94r.map (ZR true cuts)) (known := [s93])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p93ok
  · decide +kernel
def s95 : List Sig := [w27,w39,w0,w1,w4,w5]
def c95r := [p67,p52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p95ok : Zw true (W goal) 5 s95.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c95r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s96 : List Sig := [w27,w1,w49,w3,w4]
def c96r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p96ok : Zw true (W goal) 4 s96.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c96r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s97 : List Sig := [w27,w0,w50,w3,w4]
def c97r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p97ok : Zw true (W goal) 4 s97.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c97r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s98 : List Sig := [w27,w0,w1,w3,w4,w15]
def c98r := [p0,p52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p98ok : Zw true (W goal) 5 s98.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c98r.map (ZR true cuts)) (known := [s96,s97])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p96ok
    · exact p97ok
  · decide +kernel
def s99 : List Sig := [w27,w0,w1,w3,w4,w5]
def c99r := [p0,p11,p1,p68,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p99ok : Zw true (W goal) 6 s99.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c99r.map (ZR true cuts)) (known := [s23,s34,s54,s74,s76,s78,s83,s94,s95,s98])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p23ok
    · exact p34ok
    · exact p54ok
    · exact p74ok
    · exact p76ok
    · exact p78ok
    · exact p83ok
    · exact p94ok
    · exact p95ok
    · exact p98ok
  · decide +kernel
def s100 : List Sig := [w0,w37,w2,w4,w5]
def c100r := [p24,p62,p69,p6,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p100ok : Zw true (W goal) 5 s100.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c100r.map (ZR true cuts)) (known := [s43,s65,s87,s93])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p43ok
    · exact p65ok
    · exact p87ok
    · exact p93ok
  · decide +kernel
def s101 : List Sig := [w0,w1,w2,w4,w13,w5]
def c101r := [p12,p37,p2,p3,p4,p5,p6,p7,p38,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p101ok : Zw true (W goal) 6 s101.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c101r.map (ZR true cuts)) (known := [s45,s66,s88,s94,s100])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p45ok
    · exact p66ok
    · exact p88ok
    · exact p94ok
    · exact p100ok
  · decide +kernel
def s102 : List Sig := [w39,w0,w1,w2,w4,w5]
def c102r := [p56,p11,p12,p67,p2,p3,p4,p5,p16,p7,p70,p71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p102ok : Zw true (W goal) 6 s102.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c102r.map (ZR true cuts)) (known := [s46,s67,s95])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p46ok
    · exact p67ok
    · exact p95ok
  · decide +kernel
def s103 : List Sig := [w51,w1,w2,w3,w4,w15]
def c103r := [p42,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p103ok : Zw true (W goal) 5 s103.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c103r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s104 : List Sig := [w1,w2,w3,w4,w15,w29]
def c104r := [p53,p42,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p104ok : Zw true (W goal) 5 s104.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c104r.map (ZR true cuts)) (known := [s49])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p49ok
  · decide +kernel
def s105 : List Sig := [w32,w1,w2,w3,w4,w15]
def c105r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p105ok : Zw true (W goal) 5 s105.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c105r.map (ZR true cuts)) (known := [s60])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p60ok
  · decide +kernel
def s106 : List Sig := [w14,w1,w49,w3,w4]
def c106r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p106ok : Zw true (W goal) 4 s106.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c106r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s107 : List Sig := [w1,w49,w2,w3,w4,w15]
def c107r := [p52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p107ok : Zw true (W goal) 5 s107.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c107r.map (ZR true cuts)) (known := [s106])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p106ok
  · decide +kernel
def s108 : List Sig := [w14,w0,w50,w3,w4]
def c108r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p108ok : Zw true (W goal) 4 s108.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c108r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s109 : List Sig := [w0,w50,w2,w3,w4,w15]
def c109r := [p53]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p109ok : Zw true (W goal) 5 s109.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c109r.map (ZR true cuts)) (known := [s108])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p108ok
  · decide +kernel
def s110 : List Sig := [w0,w1,w3,w4,w15,w52]
def c110r := [p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p110ok : Zw true (W goal) 5 s110.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c110r.map (ZR true cuts)) (known := [s89])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p89ok
  · decide +kernel
def s111 : List Sig := [w14,w0,w1,w3,w4,w15]
def c111r := [p0,p52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p111ok : Zw true (W goal) 5 s111.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c111r.map (ZR true cuts)) (known := [s106,s108])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p106ok
    · exact p108ok
  · decide +kernel
def s112 : List Sig := [w0,w1,w2,w3,w4,w15]
def c112r := [p0,p12,p2,p3,p4,p5,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p112ok : Zw true (W goal) 6 s112.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c112r.map (ZR true cuts)) (known := [s103,s104,s105,s107,s109,s110,s111])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p103ok
    · exact p104ok
    · exact p105ok
    · exact p107ok
    · exact p109ok
    · exact p110ok
    · exact p111ok
  · decide +kernel
def s113 : List Sig := [w51,w1,w2,w3,w4,w5]
def c113r := [p2,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p113ok : Zw true (W goal) 5 s113.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c113r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s114 : List Sig := [w1,w49,w2,w3,w4,w5]
def c114r := [p2,p52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p114ok : Zw true (W goal) 5 s114.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c114r.map (ZR true cuts)) (known := [s96])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p96ok
  · decide +kernel
def s115 : List Sig := [w0,w50,w2,w3,w4,w5]
def c115r := [p53]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p115ok : Zw true (W goal) 5 s115.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c115r.map (ZR true cuts)) (known := [s97])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p97ok
  · decide +kernel
def s116 : List Sig := [w0,w1,w2,w3,w4,w5,w15]
def c116r := [p0,p1,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p116ok : Zw true (W goal) 6 s116.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c116r.map (ZR true cuts)) (known := [s25,s32,s50,s68,s83,s90,s98,s113,s114,s115])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p25ok
    · exact p32ok
    · exact p50ok
    · exact p68ok
    · exact p83ok
    · exact p90ok
    · exact p98ok
    · exact p113ok
    · exact p114ok
    · exact p115ok
  · decide +kernel
def s117 : List Sig := [w53,w0,w1,w2,w3,w4]
def c117r := [p0,p12,p1,p2,p3,p4,p5,p72,p73,p74,p75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p117ok : Zw true (W goal) 6 s117.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c117r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s118 : List Sig := [w0,w1,w2,w3,w4,w5]
def c118r := [p0,p11,p12,p1,p2,p5,p16,p6,p7,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p118ok : Zw true (W goal) 7 s118.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c118r.map (ZR true cuts)) (known := [s27,s29,s35,s37,s53,s55,s69,s71,s75,s77,s79,s80,s84,s85,s92,s99,s101,s102,s112,s116,s117])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p27ok
    · exact p29ok
    · exact p35ok
    · exact p37ok
    · exact p53ok
    · exact p55ok
    · exact p69ok
    · exact p71ok
    · exact p75ok
    · exact p77ok
    · exact p79ok
    · exact p80ok
    · exact p84ok
    · exact p85ok
    · exact p92ok
    · exact p99ok
    · exact p101ok
    · exact p102ok
    · exact p112ok
    · exact p116ok
    · exact p117ok
  · decide +kernel
def s119 : List Sig := [w34,w1,w2,w4,w5]
def c119r := [p10,p61,p14,p15,p16,p6,p18,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p119ok : Zw true (W goal) 6 s119.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c119r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s120 : List Sig := [w54,w1,w2,w3,w4,w5]
def c120r := [p10,p11,p12,p1,p2,p76,p16,p6,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p120ok : Zw true (W goal) 7 s120.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c120r.map (ZR true cuts)) (known := [s119])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p119ok
  · decide +kernel
def s121 : List Sig := [w55,w1,w2,w4,w36]
def c121r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p121ok : Zw true (W goal) 4 s121.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c121r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s122 : List Sig := [w1,w56,w2,w10,w4,w36]
def c122r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p122ok : Zw true (W goal) 5 s122.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c122r.map (ZR true cuts)) (known := [s121])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p121ok
  · decide +kernel
def s123 : List Sig := [w27,w1,w2,w10,w4,w36]
def c123r := [p49,p30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p123ok : Zw true (W goal) 5 s123.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c123r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s124 : List Sig := [w1,w35,w2,w10,w4,w5]
def c124r := [p77,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p124ok : Zw true (W goal) 5 s124.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c124r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s125 : List Sig := [w1,w2,w10,w4,w5,w36]
def c125r := [p12,p26,p14,p6,p78,p79,p80,p30,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p125ok : Zw true (W goal) 6 s125.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c125r.map (ZR true cuts)) (known := [s62,s122,s123,s124])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p62ok
    · exact p122ok
    · exact p123ok
    · exact p124ok
  · decide +kernel
def s126 : List Sig := [w57,w1,w2,w10,w4,w5]
def c126r := [p25,p12,p26,p61,p14,p81,p6,p55,p78,p80,p30,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p126ok : Zw true (W goal) 6 s126.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c126r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s127 : List Sig := [w11,w23,w10,w46,w5]
def c127r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p127ok : Zw true (W goal) 4 s127.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c127r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s128 : List Sig := [w11,w1,w10,w46,w5]
def c128r := [p12,p14,p15,p82,p30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p128ok : Zw true (W goal) 5 s128.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c128r.map (ZR true cuts)) (known := [s127])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p127ok
  · decide +kernel
def s129 : List Sig := [w1,w10,w4,w46,w5]
def c129r := [p25,p12,p14,p15,p65,p30,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p129ok : Zw true (W goal) 6 s129.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c129r.map (ZR true cuts)) (known := [s128])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p128ok
  · decide +kernel
def s130 : List Sig := [w1,w2,w10,w4,w46,w5]
def c130r := [p25,p12,p26,p14,p15,p6,p65,p30,p9,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p130ok : Zw true (W goal) 6 s130.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c130r.map (ZR true cuts)) (known := [s128])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p128ok
  · decide +kernel
def s131 : List Sig := [w23,w58,w4,w5]
def c131r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p131ok : Zw true (W goal) 3 s131.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c131r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s132 : List Sig := [w23,w10,w4,w5,w47]
def c132r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p132ok : Zw true (W goal) 4 s132.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c132r.map (ZR true cuts)) (known := [s131])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p131ok
  · decide +kernel
def s133 : List Sig := [w14,w23,w10,w4,w5]
def c133r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p133ok : Zw true (W goal) 4 s133.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c133r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s134 : List Sig := [w11,w23,w10,w59,w5]
def c134r := [p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p134ok : Zw true (W goal) 4 s134.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c134r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s135 : List Sig := [w11,w23,w10,w4,w5]
def c135r := [p27,p83,p84,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p135ok : Zw true (W goal) 5 s135.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c135r.map (ZR true cuts)) (known := [s127,s132,s133,s134])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p127ok
    · exact p132ok
    · exact p133ok
    · exact p134ok
  · decide +kernel
def s136 : List Sig := [w11,w60,w10,w4,w5]
def c136r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p136ok : Zw true (W goal) 4 s136.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c136r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s137 : List Sig := [w11,w1,w61,w4,w5]
def c137r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p137ok : Zw true (W goal) 4 s137.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c137r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s138 : List Sig := [w11,w1,w10,w62,w5]
def c138r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p138ok : Zw true (W goal) 4 s138.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c138r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s139 : List Sig := [w63,w11,w1,w10,w4,w5]
def c139r := [p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p139ok : Zw true (W goal) 5 s139.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c139r.map (ZR true cuts)) (known := [s136,s137,s138])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p136ok
    · exact p137ok
    · exact p138ok
  · decide +kernel
def s140 : List Sig := [w11,w1,w58,w4,w5]
def c140r := [p85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p140ok : Zw true (W goal) 4 s140.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c140r.map (ZR true cuts)) (known := [s131])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p131ok
  · decide +kernel
def s141 : List Sig := [w11,w1,w10,w4,w5,w47]
def c141r := [p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p141ok : Zw true (W goal) 5 s141.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c141r.map (ZR true cuts)) (known := [s132,s140])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p132ok
    · exact p140ok
  · decide +kernel
def s142 : List Sig := [w11,w64,w10,w4,w5]
def c142r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p142ok : Zw true (W goal) 4 s142.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c142r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s143 : List Sig := [w14,w1,w10,w4,w65]
def c143r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p143ok : Zw true (W goal) 4 s143.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c143r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s144 : List Sig := [w14,w11,w1,w10,w4,w5]
def c144r := [p25,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p144ok : Zw true (W goal) 5 s144.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c144r.map (ZR true cuts)) (known := [s133,s142,s143])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p133ok
    · exact p142ok
    · exact p143ok
  · decide +kernel
def s145 : List Sig := [w11,w1,w10,w4,w65,w5]
def c145r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p145ok : Zw true (W goal) 5 s145.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c145r.map (ZR true cuts)) (known := [s143])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p143ok
  · decide +kernel
def s146 : List Sig := [w11,w1,w10,w4,w5]
def c146r := [p12,p14,p15,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p146ok : Zw true (W goal) 6 s146.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c146r.map (ZR true cuts)) (known := [s128,s135,s139,s141,s144,s145])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p128ok
    · exact p135ok
    · exact p139ok
    · exact p141ok
    · exact p144ok
    · exact p145ok
  · decide +kernel
def s147 : List Sig := [w23,w45,w4,w5]
def c147r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p147ok : Zw true (W goal) 3 s147.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c147r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s148 : List Sig := [w23,w10,w4,w5,w26]
def c148r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p148ok : Zw true (W goal) 4 s148.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c148r.map (ZR true cuts)) (known := [s147])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p147ok
  · decide +kernel
def s149 : List Sig := [w27,w23,w10,w4,w5]
def c149r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p149ok : Zw true (W goal) 4 s149.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c149r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s150 : List Sig := [w23,w2,w10,w4,w5]
def c150r := [p27,p84,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p150ok : Zw true (W goal) 5 s150.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c150r.map (ZR true cuts)) (known := [s148,s149])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p148ok
    · exact p149ok
  · decide +kernel
def s151 : List Sig := [w11,w23,w2,w10,w4,w5]
def c151r := [p83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p151ok : Zw true (W goal) 5 s151.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c151r.map (ZR true cuts)) (known := [s127])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p127ok
  · decide +kernel
def s152 : List Sig := [w1,w2,w58,w4,w5]
def c152r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p152ok : Zw true (W goal) 4 s152.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c152r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s153 : List Sig := [w1,w2,w10,w4,w5,w47]
def c153r := [p14,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p153ok : Zw true (W goal) 5 s153.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c153r.map (ZR true cuts)) (known := [s152])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p152ok
  · decide +kernel
def s154 : List Sig := [w64,w2,w10,w4,w5]
def c154r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p154ok : Zw true (W goal) 4 s154.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c154r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s155 : List Sig := [w14,w66,w1,w10,w4]
def c155r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p155ok : Zw true (W goal) 4 s155.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c155r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s156 : List Sig := [w14,w1,w2,w10,w4,w5]
def c156r := [p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p156ok : Zw true (W goal) 5 s156.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c156r.map (ZR true cuts)) (known := [s154,s155])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p154ok
    · exact p155ok
  · decide +kernel
def s157 : List Sig := [w11,w55,w1,w4,w5]
def c157r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p157ok : Zw true (W goal) 4 s157.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c157r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s158 : List Sig := [w11,w1,w56,w10,w4,w5]
def c158r := [p14,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p158ok : Zw true (W goal) 5 s158.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c158r.map (ZR true cuts)) (known := [s138,s157])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p138ok
    · exact p157ok
  · decide +kernel
def s159 : List Sig := [w11,w1,w45,w4,w5]
def c159r := [p85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p159ok : Zw true (W goal) 4 s159.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c159r.map (ZR true cuts)) (known := [s147])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p147ok
  · decide +kernel
def s160 : List Sig := [w11,w1,w10,w4,w5,w26]
def c160r := [p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p160ok : Zw true (W goal) 5 s160.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c160r.map (ZR true cuts)) (known := [s148,s159])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p148ok
    · exact p159ok
  · decide +kernel
def s161 : List Sig := [w27,w11,w1,w10,w4,w5]
def c161r := [p25,p26,p14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p161ok : Zw true (W goal) 5 s161.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c161r.map (ZR true cuts)) (known := [s149])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p149ok
  · decide +kernel
def s162 : List Sig := [w11,w66,w1,w10,w4,w5]
def c162r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p162ok : Zw true (W goal) 5 s162.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c162r.map (ZR true cuts)) (known := [s155])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p155ok
  · decide +kernel
def s163 : List Sig := [w11,w1,w2,w10,w4,w5]
def c163r := [p12,p26,p14,p15,p6,p34,p30,p9,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p163ok : Zw true (W goal) 6 s163.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c163r.map (ZR true cuts)) (known := [s128,s150,s151,s153,s156,s158,s160,s161,s162])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p128ok
    · exact p150ok
    · exact p151ok
    · exact p153ok
    · exact p156ok
    · exact p158ok
    · exact p160ok
    · exact p161ok
    · exact p162ok
  · decide +kernel
def s164 : List Sig := [w1,w2,w67,w10,w4,w5]
def c164r := [p61,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p164ok : Zw true (W goal) 5 s164.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c164r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s165 : List Sig := [w68,w1,w2,w4,w5]
def c165r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p165ok : Zw true (W goal) 4 s165.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c165r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s166 : List Sig := [w55,w50,w2,w4]
def c166r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p166ok : Zw true (W goal) 3 s166.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c166r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s167 : List Sig := [w55,w1,w2,w4,w15]
def c167r := [p86]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p167ok : Zw true (W goal) 4 s167.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c167r.map (ZR true cuts)) (known := [s166])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p166ok
  · decide +kernel
def s168 : List Sig := [w55,w1,w2,w4,w5]
def c168r := [p86,p25,p26,p61,p87,p88]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p168ok : Zw true (W goal) 5 s168.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c168r.map (ZR true cuts)) (known := [s121,s157,s165,s167])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p121ok
    · exact p157ok
    · exact p165ok
    · exact p167ok
  · decide +kernel
def s169 : List Sig := [w1,w2,w10,w4,w62,w5]
def c169r := [p26,p14,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p169ok : Zw true (W goal) 5 s169.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c169r.map (ZR true cuts)) (known := [s138,s165])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p138ok
    · exact p165ok
  · decide +kernel
def s170 : List Sig := [w69,w1,w56,w2,w4,w5]
def c170r := [p56]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p170ok : Zw true (W goal) 5 s170.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c170r.map (ZR true cuts)) (known := [s165])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p165ok
  · decide +kernel
def s171 : List Sig := [w50,w56,w2,w10,w4]
def c171r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p171ok : Zw true (W goal) 4 s171.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c171r.map (ZR true cuts)) (known := [s166])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p166ok
  · decide +kernel
def s172 : List Sig := [w1,w56,w2,w10,w4,w15]
def c172r := [p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p172ok : Zw true (W goal) 5 s172.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c172r.map (ZR true cuts)) (known := [s167,s171])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p167ok
    · exact p171ok
  · decide +kernel
def s173 : List Sig := [w1,w56,w2,w10,w4,w5]
def c173r := [p25,p26,p61,p14,p6,p87,p89,p90,p30,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p173ok : Zw true (W goal) 6 s173.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c173r.map (ZR true cuts)) (known := [s122,s158,s164,s168,s169,s170,s172])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p122ok
    · exact p158ok
    · exact p164ok
    · exact p168ok
    · exact p169ok
    · exact p170ok
    · exact p172ok
  · decide +kernel
def s174 : List Sig := [w70,w1,w2,w10,w4,w5]
def c174r := [p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p174ok : Zw true (W goal) 5 s174.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c174r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s175 : List Sig := [w71,w1,w2,w4,w5]
def c175r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p175ok : Zw true (W goal) 4 s175.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c175r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s176 : List Sig := [w69,w1,w2,w4,w5,w26]
def c176r := [p56]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p176ok : Zw true (W goal) 5 s176.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c176r.map (ZR true cuts)) (known := [s175])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p175ok
  · decide +kernel
def s177 : List Sig := [w1,w2,w45,w4,w15]
def c177r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p177ok : Zw true (W goal) 4 s177.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c177r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s178 : List Sig := [w1,w2,w45,w4,w5]
def c178r := [p25,p85,p91,p16,p92,p30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p178ok : Zw true (W goal) 5 s178.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c178r.map (ZR true cuts)) (known := [s72,s159,s175,s177])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p72ok
    · exact p159ok
    · exact p175ok
    · exact p177ok
  · decide +kernel
def s179 : List Sig := [w25,w1,w2,w10,w15]
def c179r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p179ok : Zw true (W goal) 4 s179.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c179r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s180 : List Sig := [w1,w2,w10,w4,w26,w15]
def c180r := [p14,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p180ok : Zw true (W goal) 5 s180.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c180r.map (ZR true cuts)) (known := [s177,s179])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p177ok
    · exact p179ok
  · decide +kernel
def s181 : List Sig := [w25,w1,w2,w10,w4,w5]
def c181r := [p14,p6,p30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p181ok : Zw true (W goal) 5 s181.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c181r.map (ZR true cuts)) (known := [s175,s179])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p175ok
    · exact p179ok
  · decide +kernel
def s182 : List Sig := [w1,w2,w10,w4,w5,w26]
def c182r := [p25,p26,p14,p6,p92,p89,p90,p30,p18,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p182ok : Zw true (W goal) 6 s182.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c182r.map (ZR true cuts)) (known := [s73,s160,s174,s176,s178,s180,s181])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p73ok
    · exact p160ok
    · exact p174ok
    · exact p176ok
    · exact p178ok
    · exact p180ok
    · exact p181ok
  · decide +kernel
def s183 : List Sig := [w27,w1,w72,w10,w4]
def c183r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p183ok : Zw true (W goal) 4 s183.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c183r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s184 : List Sig := [w27,w73,w10,w4]
def c184r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p184ok : Zw true (W goal) 3 s184.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c184r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s185 : List Sig := [w27,w1,w10,w4,w74]
def c185r := [p25,p93]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p185ok : Zw true (W goal) 4 s185.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c185r.map (ZR true cuts)) (known := [s184])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p184ok
  · decide +kernel
def s186 : List Sig := [w27,w69,w66,w1,w4]
def c186r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p186ok : Zw true (W goal) 4 s186.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c186r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s187 : List Sig := [w27,w66,w1,w10,w4]
def c187r := [p25,p26,p61,p94]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p187ok : Zw true (W goal) 5 s187.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c187r.map (ZR true cuts)) (known := [s155,s183,s185,s186])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p155ok
    · exact p183ok
    · exact p185ok
    · exact p186ok
  · decide +kernel
def s188 : List Sig := [w27,w69,w1,w2,w4,w5]
def c188r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p188ok : Zw true (W goal) 5 s188.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c188r.map (ZR true cuts)) (known := [s186])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p186ok
  · decide +kernel
def s189 : List Sig := [w27,w50,w2,w10,w4]
def c189r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p189ok : Zw true (W goal) 4 s189.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c189r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s190 : List Sig := [w27,w1,w2,w10,w4,w15]
def c190r := [p25,p14,p30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p190ok : Zw true (W goal) 5 s190.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c190r.map (ZR true cuts)) (known := [s189])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p189ok
  · decide +kernel
def s191 : List Sig := [w27,w1,w2,w10,w4,w5]
def c191r := [p10,p25,p26,p14,p6,p87,p92,p89,p30,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p191ok : Zw true (W goal) 6 s191.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c191r.map (ZR true cuts)) (known := [s62,s74,s123,s156,s161,s187,s188,s190])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p62ok
    · exact p74ok
    · exact p123ok
    · exact p156ok
    · exact p161ok
    · exact p187ok
    · exact p188ok
    · exact p190ok
  · decide +kernel
def s192 : List Sig := [w1,w72,w2,w10,w4,w5]
def c192r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p192ok : Zw true (W goal) 5 s192.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c192r.map (ZR true cuts)) (known := [s183])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p183ok
  · decide +kernel
def s193 : List Sig := [w73,w2,w10,w4,w5]
def c193r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p193ok : Zw true (W goal) 4 s193.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c193r.map (ZR true cuts)) (known := [s184])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p184ok
  · decide +kernel
def s194 : List Sig := [w1,w2,w10,w4,w74,w5]
def c194r := [p26,p14,p95,p30,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p194ok : Zw true (W goal) 5 s194.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c194r.map (ZR true cuts)) (known := [s185,s193])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p185ok
    · exact p193ok
  · decide +kernel
def s195 : List Sig := [w69,w66,w1,w2,w4,w5]
def c195r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p195ok : Zw true (W goal) 5 s195.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c195r.map (ZR true cuts)) (known := [s186])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p186ok
  · decide +kernel
def s196 : List Sig := [w66,w1,w2,w10,w4,w15]
def c196r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p196ok : Zw true (W goal) 5 s196.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c196r.map (ZR true cuts)) (known := [s155])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p155ok
  · decide +kernel
def s197 : List Sig := [w66,w1,w2,w10,w4,w5]
def c197r := [p26,p61,p14,p6,p87,p92,p90,p30,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p197ok : Zw true (W goal) 6 s197.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c197r.map (ZR true cuts)) (known := [s162,s187,s192,s194,s195,s196])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p162ok
    · exact p187ok
    · exact p192ok
    · exact p194ok
    · exact p195ok
    · exact p196ok
  · decide +kernel
def s198 : List Sig := [w69,w1,w2,w4,w5]
def c198r := [p56,p12,p14,p15,p6,p71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p198ok : Zw true (W goal) 6 s198.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c198r.map (ZR true cuts)) (known := [s170,s176,s188,s195])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p170ok
    · exact p176ok
    · exact p188ok
    · exact p195ok
  · decide +kernel
def s199 : List Sig := [w75,w50,w2,w10,w15]
def c199r := [p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p199ok : Zw true (W goal) 4 s199.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c199r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s200 : List Sig := [w76,w50,w2,w4]
def c200r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p200ok : Zw true (W goal) 3 s200.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c200r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s201 : List Sig := [w50,w77,w2,w10,w4]
def c201r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p201ok : Zw true (W goal) 4 s201.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c201r.map (ZR true cuts)) (known := [s200])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p200ok
  · decide +kernel
def s202 : List Sig := [w14,w50,w2,w10,w4]
def c202r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p202ok : Zw true (W goal) 4 s202.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c202r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s203 : List Sig := [w53,w50,w2,w10,w15]
def c203r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p203ok : Zw true (W goal) 4 s203.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c203r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s204 : List Sig := [w50,w2,w10,w4,w15]
def c204r := [p96,p81,p97,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p204ok : Zw true (W goal) 5 s204.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c204r.map (ZR true cuts)) (known := [s199,s201,s202,s203])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p199ok
    · exact p201ok
    · exact p202ok
    · exact p203ok
  · decide +kernel
def s205 : List Sig := [w76,w1,w2,w4,w15]
def c205r := [p86]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p205ok : Zw true (W goal) 4 s205.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c205r.map (ZR true cuts)) (known := [s200])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p200ok
  · decide +kernel
def s206 : List Sig := [w1,w77,w2,w10,w4,w15]
def c206r := [p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p206ok : Zw true (W goal) 5 s206.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c206r.map (ZR true cuts)) (known := [s201,s205])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p201ok
    · exact p205ok
  · decide +kernel
def s207 : List Sig := [w78,w2,w10,w4,w15]
def c207r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p207ok : Zw true (W goal) 4 s207.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c207r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s208 : List Sig := [w1,w2,w79,w4,w15]
def c208r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p208ok : Zw true (W goal) 4 s208.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c208r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s209 : List Sig := [w1,w2,w10,w4,w15,w52]
def c209r := [p43,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p209ok : Zw true (W goal) 5 s209.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c209r.map (ZR true cuts)) (known := [s179,s207,s208])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p179ok
    · exact p207ok
    · exact p208ok
  · decide +kernel
def s210 : List Sig := [w64,w2,w10,w4,w15]
def c210r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p210ok : Zw true (W goal) 4 s210.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c210r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s211 : List Sig := [w14,w80,w1,w10,w4]
def c211r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p211ok : Zw true (W goal) 4 s211.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c211r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s212 : List Sig := [w14,w1,w2,w10,w4,w15]
def c212r := [p25,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p212ok : Zw true (W goal) 5 s212.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c212r.map (ZR true cuts)) (known := [s202,s210,s211])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p202ok
    · exact p210ok
    · exact p211ok
  · decide +kernel
def s213 : List Sig := [w80,w1,w2,w10,w4,w15]
def c213r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p213ok : Zw true (W goal) 5 s213.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c213r.map (ZR true cuts)) (known := [s211])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p211ok
  · decide +kernel
def s214 : List Sig := [w53,w1,w2,w10,w15]
def c214r := [p12,p26,p14,p15,p98]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p214ok : Zw true (W goal) 5 s214.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c214r.map (ZR true cuts)) (known := [s203])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p203ok
  · decide +kernel
def s215 : List Sig := [w1,w2,w10,w4,w15]
def c215r := [p12,p14,p15,p43,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p215ok : Zw true (W goal) 6 s215.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c215r.map (ZR true cuts)) (known := [s204,s206,s209,s212,s213,s214])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p204ok
    · exact p206ok
    · exact p209ok
    · exact p212ok
    · exact p213ok
    · exact p214ok
  · decide +kernel
def s216 : List Sig := [w50,w2,w10,w4,w5]
def c216r := [p81,p97,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p216ok : Zw true (W goal) 5 s216.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c216r.map (ZR true cuts)) (known := [s171,s189])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p171ok
    · exact p189ok
  · decide +kernel
def s217 : List Sig := [w50,w2,w10,w4,w5,w15]
def c217r := [p96]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p217ok : Zw true (W goal) 5 s217.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c217r.map (ZR true cuts)) (known := [s203])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p203ok
  · decide +kernel
def s218 : List Sig := [w76,w1,w2,w4,w5]
def c218r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p218ok : Zw true (W goal) 4 s218.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c218r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s219 : List Sig := [w1,w77,w2,w10,w4,w5]
def c219r := [p14,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p219ok : Zw true (W goal) 5 s219.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c219r.map (ZR true cuts)) (known := [s218])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p218ok
  · decide +kernel
def s220 : List Sig := [w1,w2,w10,w4,w5,w15]
def c220r := [p12,p26,p14,p15,p6,p43,p30,p9,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p220ok : Zw true (W goal) 6 s220.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c220r.map (ZR true cuts)) (known := [s156,s172,s180,s190,s196,s214,s216,s217,s219])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p156ok
    · exact p172ok
    · exact p180ok
    · exact p190ok
    · exact p196ok
    · exact p214ok
    · exact p216ok
    · exact p217ok
    · exact p219ok
  · decide +kernel
def s221 : List Sig := [w53,w1,w2,w10,w4]
def c221r := [p25,p12,p26,p14,p15,p73,p75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p221ok : Zw true (W goal) 6 s221.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c221r.map (ZR true cuts)) (known := [s214])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p214ok
  · decide +kernel
def s222 : List Sig := [w53,w1,w2,w10,w4,w5]
def c222r := [p25,p12,p26,p14,p15,p6,p73,p30,p9,p75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p222ok : Zw true (W goal) 6 s222.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c222r.map (ZR true cuts)) (known := [s214])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p214ok
  · decide +kernel
def s223 : List Sig := [w1,w2,w10,w4,w5]
def c223r := [p12,p14,p6,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p223ok : Zw true (W goal) 7 s223.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c223r.map (ZR true cuts)) (known := [s4,s75,s119,s125,s126,s129,s130,s146,s163,s173,s182,s191,s197,s198,s215,s220,s221,s222])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p4ok
    · exact p75ok
    · exact p119ok
    · exact p125ok
    · exact p126ok
    · exact p129ok
    · exact p130ok
    · exact p146ok
    · exact p163ok
    · exact p173ok
    · exact p182ok
    · exact p191ok
    · exact p197ok
    · exact p198ok
    · exact p215ok
    · exact p220ok
    · exact p221ok
    · exact p222ok
  · decide +kernel
def s224 : List Sig := [w27,w1,w2,w4,w81,w5]
def c224r := [p10,p99,p15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p224ok : Zw true (W goal) 5 s224.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c224r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s225 : List Sig := [w1,w2,w4,w81,w5]
def c225r := [p10,p11,p12,p24,p14,p15,p16,p100,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p225ok : Zw true (W goal) 6 s225.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c225r.map (ZR true cuts)) (known := [s224])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p224ok
  · decide +kernel
def s226 : List Sig := [w82,w1,w2,w4,w5]
def c226r := [p10,p11,p14,p15,p16,p71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p226ok : Zw true (W goal) 6 s226.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c226r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s227 : List Sig := [w27,w34,w1,w2,w4,w36]
def c227r := [p18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p227ok : Zw true (W goal) 5 s227.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c227r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s228 : List Sig := [w34,w1,w35,w2,w4,w5]
def c228r := [p61,p29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p228ok : Zw true (W goal) 5 s228.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c228r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s229 : List Sig := [w34,w1,w2,w4,w5,w36]
def c229r := [p10,p12,p61,p15,p101,p16,p6,p78,p18,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p229ok : Zw true (W goal) 6 s229.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c229r.map (ZR true cuts)) (known := [s63,s227,s228])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p63ok
    · exact p227ok
    · exact p228ok
  · decide +kernel
def s230 : List Sig := [w34,w1,w4,w46,w5]
def c230r := [p102,p77,p11,p12,p14,p15,p64,p65,p18,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p230ok : Zw true (W goal) 6 s230.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c230r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s231 : List Sig := [w11,w34,w1,w4,w5,w47]
def c231r := [p103,p33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p231ok : Zw true (W goal) 5 s231.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c231r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s232 : List Sig := [w14,w11,w34,w1,w4,w5]
def c232r := [p104,p77]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p232ok : Zw true (W goal) 5 s232.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c232r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s233 : List Sig := [w11,w34,w1,w4,w5]
def c233r := [p104,p11,p12,p103,p14,p15,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p233ok : Zw true (W goal) 6 s233.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c233r.map (ZR true cuts)) (known := [s231,s232])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p231ok
    · exact p232ok
  · decide +kernel
def s234 : List Sig := [w34,w1,w2,w4,w5,w47]
def c234r := [p24,p15,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p234ok : Zw true (W goal) 5 s234.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c234r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s235 : List Sig := [w14,w34,w1,w2,w4,w5]
def c235r := [p104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p235ok : Zw true (W goal) 5 s235.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c235r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s236 : List Sig := [w27,w11,w34,w1,w4,w5]
def c236r := [p77,p61,p15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p236ok : Zw true (W goal) 5 s236.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c236r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s237 : List Sig := [w11,w34,w1,w2,w4,w5]
def c237r := [p104,p11,p12,p61,p14,p15,p16,p33,p34,p18,p9,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p237ok : Zw true (W goal) 6 s237.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c237r.map (ZR true cuts)) (known := [s234,s235,s236])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p234ok
    · exact p235ok
    · exact p236ok
  · decide +kernel
def s238 : List Sig := [w27,w34,w1,w2,w4,w15]
def c238r := [p77,p15,p18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p238ok : Zw true (W goal) 5 s238.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c238r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s239 : List Sig := [w27,w34,w1,w2,w4,w5]
def c239r := [p10,p77,p61,p15,p16,p68,p89,p18,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p239ok : Zw true (W goal) 6 s239.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c239r.map (ZR true cuts)) (known := [s63,s76,s224,s227,s235,s236,s238])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p63ok
    · exact p76ok
    · exact p224ok
    · exact p227ok
    · exact p235ok
    · exact p236ok
    · exact p238ok
  · decide +kernel
def s240 : List Sig := [w34,w1,w77,w2,w4,w15]
def c240r := [p105,p42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p240ok : Zw true (W goal) 5 s240.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c240r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s241 : List Sig := [w14,w34,w1,w2,w4,w15]
def c241r := [p77,p44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p241ok : Zw true (W goal) 5 s241.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c241r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s242 : List Sig := [w34,w1,w2,w4,w15]
def c242r := [p10,p44,p12,p105,p14,p15,p42,p43,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p242ok : Zw true (W goal) 6 s242.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c242r.map (ZR true cuts)) (known := [s240,s241])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p240ok
    · exact p241ok
  · decide +kernel
def s243 : List Sig := [w34,w1,w77,w2,w4,w5]
def c243r := [p24,p15,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p243ok : Zw true (W goal) 5 s243.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c243r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s244 : List Sig := [w34,w1,w2,w4,w5,w15]
def c244r := [p10,p44,p12,p61,p14,p15,p16,p42,p43,p18,p9,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p244ok : Zw true (W goal) 6 s244.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c244r.map (ZR true cuts)) (known := [s235,s238,s243])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p235ok
    · exact p238ok
    · exact p243ok
  · decide +kernel
def s245 : List Sig := [w53,w34,w1,w2,w4]
def c245r := [p10,p77,p12,p61,p14,p15,p72,p73,p75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p245ok : Zw true (W goal) 6 s245.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c245r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s246 : List Sig := [w34,w1,w2,w4,w5]
def c246r := [p10,p11,p12,p24,p15,p16,p6,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p246ok : Zw true (W goal) 7 s246.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c246r.map (ZR true cuts)) (known := [s77,s225,s226,s229,s230,s233,s237,s239,s242,s244,s245])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p77ok
    · exact p225ok
    · exact p226ok
    · exact p229ok
    · exact p230ok
    · exact p233ok
    · exact p237ok
    · exact p239ok
    · exact p242ok
    · exact p244ok
    · exact p245ok
  · decide +kernel
def s247 : List Sig := [w11,w34,w1,w3,w4,w5]
def c247r := [p104,p11,p12,p103,p31,p2,p76,p14,p15,p33,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p247ok : Zw true (W goal) 6 s247.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c247r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s248 : List Sig := [w34,w1,w2,w3,w4,w15]
def c248r := [p10,p44,p12,p105,p2,p76,p14,p15,p42,p43,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p248ok : Zw true (W goal) 6 s248.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c248r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s249 : List Sig := [w34,w1,w2,w3,w4,w5]
def c249r := [p10,p11,p12,p24,p1,p2,p15,p16,p6,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p249ok : Zw true (W goal) 7 s249.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c249r.map (ZR true cuts)) (known := [s247,s248])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p247ok
    · exact p248ok
  · decide +kernel
def s250 : List Sig := [w11,w1,w83,w3,w84,w5]
def c250r := [p85,p47]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p250ok : Zw true (W goal) 5 s250.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c250r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s251 : List Sig := [w1,w83,w2,w3,w84,w15]
def c251r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p251ok : Zw true (W goal) 5 s251.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c251r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s252 : List Sig := [w1,w83,w2,w3,w4,w84,w5]
def c252r := [p85,p12,p106,p16,p6,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p252ok : Zw true (W goal) 6 s252.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c252r.map (ZR true cuts)) (known := [s250,s251])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p250ok
    · exact p251ok
  · decide +kernel
def s253 : List Sig := [w1,w2,w3,w85,w84,w5]
def c253r := [p2,p16,p47]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p253ok : Zw true (W goal) 5 s253.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c253r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s254 : List Sig := [w1,w2,w3,w86,w15]
def c254r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p254ok : Zw true (W goal) 4 s254.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c254r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s255 : List Sig := [w1,w2,w3,w4,w86,w5]
def c255r := [p14,p107]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p255ok : Zw true (W goal) 5 s255.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c255r.map (ZR true cuts)) (known := [s254])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p254ok
  · decide +kernel
def s256 : List Sig := [w11,w87,w1,w3,w84,w5]
def c256r := [p47]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p256ok : Zw true (W goal) 5 s256.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c256r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s257 : List Sig := [w87,w1,w2,w3,w84,w15]
def c257r := [p12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p257ok : Zw true (W goal) 5 s257.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c257r.map (ZR true cuts)) (known := [s254])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p254ok
  · decide +kernel
def s258 : List Sig := [w87,w1,w2,w3,w4,w84,w5]
def c258r := [p12,p108,p2,p16,p6,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p258ok : Zw true (W goal) 6 s258.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c258r.map (ZR true cuts)) (known := [s253,s255,s256,s257])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p253ok
    · exact p255ok
    · exact p256ok
    · exact p257ok
  · decide +kernel
def s259 : List Sig := [w23,w3,w84,w5,w47]
def c259r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p259ok : Zw true (W goal) 4 s259.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c259r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s260 : List Sig := [w14,w23,w3,w84,w5]
def c260r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p260ok : Zw true (W goal) 4 s260.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c260r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s261 : List Sig := [w11,w23,w3,w84,w5]
def c261r := [p12,p2,p32,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p261ok : Zw true (W goal) 5 s261.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c261r.map (ZR true cuts)) (known := [s259,s260])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p259ok
    · exact p260ok
  · decide +kernel
def s262 : List Sig := [w11,w88,w3,w84,w5]
def c262r := [p109]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p262ok : Zw true (W goal) 4 s262.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c262r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s263 : List Sig := [w89,w11,w1,w3,w84,w5]
def c263r := [p85,p109,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p263ok : Zw true (W goal) 5 s263.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c263r.map (ZR true cuts)) (known := [s262])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p262ok
  · decide +kernel
def s264 : List Sig := [w11,w1,w90,w3,w84,w5]
def c264r := [p109]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p264ok : Zw true (W goal) 5 s264.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c264r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s265 : List Sig := [w11,w60,w3,w84,w5]
def c265r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p265ok : Zw true (W goal) 4 s265.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c265r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s266 : List Sig := [w11,w1,w91,w84,w5]
def c266r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p266ok : Zw true (W goal) 4 s266.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c266r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s267 : List Sig := [w11,w1,w3,w92,w5]
def c267r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p267ok : Zw true (W goal) 4 s267.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c267r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s268 : List Sig := [w63,w11,w1,w3,w84,w5]
def c268r := [p110,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p268ok : Zw true (W goal) 5 s268.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c268r.map (ZR true cuts)) (known := [s265,s266,s267])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p265ok
    · exact p266ok
    · exact p267ok
  · decide +kernel
def s269 : List Sig := [w11,w1,w93,w84,w5]
def c269r := [p85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p269ok : Zw true (W goal) 4 s269.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c269r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s270 : List Sig := [w11,w1,w3,w84,w5,w47]
def c270r := [p110]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p270ok : Zw true (W goal) 5 s270.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c270r.map (ZR true cuts)) (known := [s259,s269])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p259ok
    · exact p269ok
  · decide +kernel
def s271 : List Sig := [w11,w64,w3,w84,w5]
def c271r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p271ok : Zw true (W goal) 4 s271.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c271r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s272 : List Sig := [w14,w1,w3,w65,w84]
def c272r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p272ok : Zw true (W goal) 4 s272.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c272r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s273 : List Sig := [w14,w11,w1,w3,w84,w5]
def c273r := [p0,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p273ok : Zw true (W goal) 5 s273.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c273r.map (ZR true cuts)) (known := [s260,s271,s272])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p260ok
    · exact p271ok
    · exact p272ok
  · decide +kernel
def s274 : List Sig := [w11,w1,w3,w65,w84,w5]
def c274r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p274ok : Zw true (W goal) 5 s274.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c274r.map (ZR true cuts)) (known := [s272])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p272ok
  · decide +kernel
def s275 : List Sig := [w11,w1,w3,w94,w5]
def c275r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p275ok : Zw true (W goal) 4 s275.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c275r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s276 : List Sig := [w11,w1,w95,w3,w84,w5]
def c276r := [p12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p276ok : Zw true (W goal) 5 s276.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c276r.map (ZR true cuts)) (known := [s275])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p275ok
  · decide +kernel
def s277 : List Sig := [w96,w11,w1,w3,w84,w5]
def c277r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p277ok : Zw true (W goal) 5 s277.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c277r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s278 : List Sig := [w11,w1,w3,w84,w5]
def c278r := [p12,p2,p110,p8,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p278ok : Zw true (W goal) 6 s278.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c278r.map (ZR true cuts)) (known := [s261,s263,s264,s268,s270,s273,s274,s276,s277])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p261ok
    · exact p263ok
    · exact p264ok
    · exact p268ok
    · exact p270ok
    · exact p273ok
    · exact p274ok
    · exact p276ok
    · exact p277ok
  · decide +kernel
def s279 : List Sig := [w11,w23,w2,w3,w84,w5]
def c279r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p279ok : Zw true (W goal) 5 s279.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c279r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s280 : List Sig := [w1,w2,w3,w84,w5,w47]
def c280r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p280ok : Zw true (W goal) 5 s280.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c280r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s281 : List Sig := [w14,w66,w1,w3,w84]
def c281r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p281ok : Zw true (W goal) 4 s281.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c281r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s282 : List Sig := [w14,w1,w2,w3,w84,w5]
def c282r := [p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p282ok : Zw true (W goal) 5 s282.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c282r.map (ZR true cuts)) (known := [s281])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p281ok
  · decide +kernel
def s283 : List Sig := [w11,w97,w1,w84,w5]
def c283r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p283ok : Zw true (W goal) 4 s283.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c283r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s284 : List Sig := [w11,w1,w56,w3,w84,w5]
def c284r := [p2,p110]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p284ok : Zw true (W goal) 5 s284.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c284r.map (ZR true cuts)) (known := [s267,s283])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p267ok
    · exact p283ok
  · decide +kernel
def s285 : List Sig := [w11,w1,w98,w84,w5]
def c285r := [p85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p285ok : Zw true (W goal) 4 s285.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c285r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s286 : List Sig := [w11,w1,w3,w84,w5,w26]
def c286r := [p110]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p286ok : Zw true (W goal) 5 s286.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c286r.map (ZR true cuts)) (known := [s285])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p285ok
  · decide +kernel
def s287 : List Sig := [w27,w11,w1,w3,w84,w5]
def c287r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p287ok : Zw true (W goal) 5 s287.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c287r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s288 : List Sig := [w11,w66,w1,w3,w84,w5]
def c288r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p288ok : Zw true (W goal) 5 s288.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c288r.map (ZR true cuts)) (known := [s281])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p281ok
  · decide +kernel
def s289 : List Sig := [w11,w1,w2,w3,w84,w5]
def c289r := [p12,p2,p110,p8,p9,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p289ok : Zw true (W goal) 6 s289.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c289r.map (ZR true cuts)) (known := [s250,s256,s279,s280,s282,s284,s286,s287,s288])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p250ok
    · exact p256ok
    · exact p279ok
    · exact p280ok
    · exact p282ok
    · exact p284ok
    · exact p286ok
    · exact p287ok
    · exact p288ok
  · decide +kernel
def s290 : List Sig := [w97,w1,w2,w84,w15]
def c290r := [p86]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p290ok : Zw true (W goal) 4 s290.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c290r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s291 : List Sig := [w97,w1,w2,w4,w84,w5]
def c291r := [p86,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p291ok : Zw true (W goal) 5 s291.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c291r.map (ZR true cuts)) (known := [s283,s290])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p283ok
    · exact p290ok
  · decide +kernel
def s292 : List Sig := [w1,w2,w3,w84,w62,w5]
def c292r := [p1,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p292ok : Zw true (W goal) 5 s292.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c292r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s293 : List Sig := [w1,w2,w3,w4,w92,w5]
def c293r := [p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p293ok : Zw true (W goal) 5 s293.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c293r.map (ZR true cuts)) (known := [s267])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p267ok
  · decide +kernel
def s294 : List Sig := [w1,w56,w2,w3,w84,w15]
def c294r := [p111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p294ok : Zw true (W goal) 5 s294.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c294r.map (ZR true cuts)) (known := [s290])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p290ok
  · decide +kernel
def s295 : List Sig := [w1,w56,w2,w3,w4,w99]
def c295r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p295ok : Zw true (W goal) 5 s295.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c295r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s296 : List Sig := [w1,w56,w2,w3,w4,w84,w5]
def c296r := [p10,p12,p1,p2,p87,p112]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p296ok : Zw true (W goal) 6 s296.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c296r.map (ZR true cuts)) (known := [s284,s291,s292,s293,s294,s295])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p284ok
    · exact p291ok
    · exact p292ok
    · exact p293ok
    · exact p294ok
    · exact p295ok
  · decide +kernel
def s297 : List Sig := [w1,w2,w98,w84,w15]
def c297r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p297ok : Zw true (W goal) 4 s297.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c297r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s298 : List Sig := [w1,w2,w98,w4,w84,w5]
def c298r := [p85,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p298ok : Zw true (W goal) 5 s298.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c298r.map (ZR true cuts)) (known := [s285,s297])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p285ok
    · exact p297ok
  · decide +kernel
def s299 : List Sig := [w100,w1,w2,w3,w15]
def c299r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p299ok : Zw true (W goal) 4 s299.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c299r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s300 : List Sig := [w1,w2,w3,w84,w26,w15]
def c300r := [p2,p111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p300ok : Zw true (W goal) 5 s300.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c300r.map (ZR true cuts)) (known := [s297,s299])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p297ok
    · exact p299ok
  · decide +kernel
def s301 : List Sig := [w25,w1,w2,w3,w84,w5]
def c301r := [p2,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p301ok : Zw true (W goal) 5 s301.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c301r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s302 : List Sig := [w100,w1,w2,w3,w4,w5]
def c302r := [p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p302ok : Zw true (W goal) 5 s302.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c302r.map (ZR true cuts)) (known := [s299])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p299ok
  · decide +kernel
def s303 : List Sig := [w1,w2,w3,w4,w84,w5,w26]
def c303r := [p10,p12,p2,p112,p92,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p303ok : Zw true (W goal) 6 s303.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c303r.map (ZR true cuts)) (known := [s33,s286,s298,s300,s301,s302])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p33ok
    · exact p286ok
    · exact p298ok
    · exact p300ok
    · exact p301ok
    · exact p302ok
  · decide +kernel
def s304 : List Sig := [w27,w1,w3,w74,w84]
def c304r := [p93]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p304ok : Zw true (W goal) 4 s304.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c304r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s305 : List Sig := [w27,w1,w3,w4,w101]
def c305r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p305ok : Zw true (W goal) 4 s305.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c305r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s306 : List Sig := [w27,w66,w1,w3,w4,w84]
def c306r := [p10,p1,p94]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p306ok : Zw true (W goal) 5 s306.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c306r.map (ZR true cuts)) (known := [s281,s304,s305])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p281ok
    · exact p304ok
    · exact p305ok
  · decide +kernel
def s307 : List Sig := [w27,w1,w2,w3,w84,w15]
def c307r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p307ok : Zw true (W goal) 5 s307.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c307r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s308 : List Sig := [w27,w1,w2,w3,w4,w99]
def c308r := [p48,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p308ok : Zw true (W goal) 5 s308.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c308r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s309 : List Sig := [w27,w1,w2,w3,w4,w84,w5]
def c309r := [p10,p0,p12,p1,p2,p89,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p309ok : Zw true (W goal) 6 s309.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c309r.map (ZR true cuts)) (known := [s32,s34,s282,s287,s306,s307,s308])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p32ok
    · exact p34ok
    · exact p282ok
    · exact p287ok
    · exact p306ok
    · exact p307ok
    · exact p308ok
  · decide +kernel
def s310 : List Sig := [w1,w2,w3,w74,w84,w5]
def c310r := [p1,p2,p95]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p310ok : Zw true (W goal) 5 s310.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c310r.map (ZR true cuts)) (known := [s304])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p304ok
  · decide +kernel
def s311 : List Sig := [w1,w2,w3,w4,w101,w5]
def c311r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p311ok : Zw true (W goal) 5 s311.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c311r.map (ZR true cuts)) (known := [s305])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p305ok
  · decide +kernel
def s312 : List Sig := [w66,w1,w2,w3,w84,w15]
def c312r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p312ok : Zw true (W goal) 5 s312.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c312r.map (ZR true cuts)) (known := [s281])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p281ok
  · decide +kernel
def s313 : List Sig := [w66,w1,w2,w3,w4,w84,w5]
def c313r := [p10,p12,p1,p2,p90]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p313ok : Zw true (W goal) 6 s313.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c313r.map (ZR true cuts)) (known := [s288,s306,s310,s311,s312])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p288ok
    · exact p306ok
    · exact p310ok
    · exact p311ok
    · exact p312ok
  · decide +kernel
def s314 : List Sig := [w1,w2,w3,w84,w102,w5]
def c314r := [p2,p16,p113]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p314ok : Zw true (W goal) 5 s314.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c314r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s315 : List Sig := [w1,w2,w3,w4,w94,w5]
def c315r := [p14,p114]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p315ok : Zw true (W goal) 5 s315.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c315r.map (ZR true cuts)) (known := [s275])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p275ok
  · decide +kernel
def s316 : List Sig := [w1,w2,w95,w3,w84,w15]
def c316r := [p113]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p316ok : Zw true (W goal) 5 s316.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c316r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s317 : List Sig := [w1,w2,w95,w3,w4,w84,w5]
def c317r := [p12,p115,p1,p2,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p317ok : Zw true (W goal) 6 s317.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c317r.map (ZR true cuts)) (known := [s276,s314,s315,s316])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p276ok
    · exact p314ok
    · exact p315ok
    · exact p316ok
  · decide +kernel
def s318 : List Sig := [w96,w1,w2,w3,w84,w15]
def c318r := [p86,p113]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p318ok : Zw true (W goal) 5 s318.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c318r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s319 : List Sig := [w96,w1,w2,w3,w4,w84,w5]
def c319r := [p86,p12,p116,p1,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p319ok : Zw true (W goal) 6 s319.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c319r.map (ZR true cuts)) (known := [s277,s318])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p277ok
    · exact p318ok
  · decide +kernel
def s320 : List Sig := [w50,w77,w2,w3,w84]
def c320r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p320ok : Zw true (W goal) 4 s320.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c320r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s321 : List Sig := [w14,w50,w2,w3,w84]
def c321r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p321ok : Zw true (W goal) 4 s321.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c321r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s322 : List Sig := [w50,w2,w3,w84,w15]
def c322r := [p12,p2,p58,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p322ok : Zw true (W goal) 5 s322.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c322r.map (ZR true cuts)) (known := [s320,s321])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p320ok
    · exact p321ok
  · decide +kernel
def s323 : List Sig := [w103,w1,w2,w84,w15]
def c323r := [p86]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p323ok : Zw true (W goal) 4 s323.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c323r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s324 : List Sig := [w1,w77,w2,w3,w84,w15]
def c324r := [p111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p324ok : Zw true (W goal) 5 s324.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c324r.map (ZR true cuts)) (known := [s320,s323])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p320ok
    · exact p323ok
  · decide +kernel
def s325 : List Sig := [w78,w2,w3,w84,w15]
def c325r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p325ok : Zw true (W goal) 4 s325.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c325r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s326 : List Sig := [w1,w2,w104,w84,w15]
def c326r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p326ok : Zw true (W goal) 4 s326.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c326r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s327 : List Sig := [w1,w2,w3,w84,w15,w52]
def c327r := [p111,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p327ok : Zw true (W goal) 5 s327.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c327r.map (ZR true cuts)) (known := [s299,s325,s326])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p299ok
    · exact p325ok
    · exact p326ok
  · decide +kernel
def s328 : List Sig := [w64,w2,w3,w84,w15]
def c328r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p328ok : Zw true (W goal) 4 s328.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c328r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s329 : List Sig := [w14,w80,w1,w3,w84]
def c329r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p329ok : Zw true (W goal) 4 s329.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c329r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s330 : List Sig := [w14,w1,w2,w3,w84,w15]
def c330r := [p0,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p330ok : Zw true (W goal) 5 s330.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c330r.map (ZR true cuts)) (known := [s321,s328,s329])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p321ok
    · exact p328ok
    · exact p329ok
  · decide +kernel
def s331 : List Sig := [w80,w1,w2,w3,w84,w15]
def c331r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p331ok : Zw true (W goal) 5 s331.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c331r.map (ZR true cuts)) (known := [s329])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p329ok
  · decide +kernel
def s332 : List Sig := [w1,w2,w105,w3,w84,w15]
def c332r := [p117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p332ok : Zw true (W goal) 5 s332.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c332r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s333 : List Sig := [w106,w2,w3,w84,w15]
def c333r := [p117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p333ok : Zw true (W goal) 4 s333.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c333r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s334 : List Sig := [w107,w1,w2,w3,w84,w15]
def c334r := [p86,p117,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p334ok : Zw true (W goal) 5 s334.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c334r.map (ZR true cuts)) (known := [s333])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p333ok
  · decide +kernel
def s335 : List Sig := [w1,w2,w3,w84,w15]
def c335r := [p12,p1,p2,p111,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p335ok : Zw true (W goal) 6 s335.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c335r.map (ZR true cuts)) (known := [s251,s257,s322,s324,s327,s330,s331,s332,s334])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p251ok
    · exact p257ok
    · exact p322ok
    · exact p324ok
    · exact p327ok
    · exact p330ok
    · exact p331ok
    · exact p332ok
    · exact p334ok
  · decide +kernel
def s336 : List Sig := [w50,w2,w3,w84,w5,w15]
def c336r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p336ok : Zw true (W goal) 5 s336.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c336r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s337 : List Sig := [w1,w77,w2,w3,w84,w5]
def c337r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p337ok : Zw true (W goal) 5 s337.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c337r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s338 : List Sig := [w1,w2,w3,w84,w5,w15]
def c338r := [p12,p1,p2,p111,p9,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p338ok : Zw true (W goal) 6 s338.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c338r.map (ZR true cuts)) (known := [s282,s294,s300,s307,s312,s316,s318,s336,s337])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p282ok
    · exact p294ok
    · exact p300ok
    · exact p307ok
    · exact p312ok
    · exact p316ok
    · exact p318ok
    · exact p336ok
    · exact p337ok
  · decide +kernel
def s339 : List Sig := [w50,w2,w3,w4,w5,w99]
def c339r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p339ok : Zw true (W goal) 5 s339.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c339r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s340 : List Sig := [w1,w108,w2,w3,w4,w5]
def c340r := [p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p340ok : Zw true (W goal) 5 s340.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c340r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s341 : List Sig := [w109,w1,w2,w3,w5,w99]
def c341r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p341ok : Zw true (W goal) 5 s341.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c341r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s342 : List Sig := [w1,w2,w3,w4,w5,w99]
def c342r := [p12,p20,p59,p22,p16,p6,p8,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p342ok : Zw true (W goal) 6 s342.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c342r.map (ZR true cuts)) (known := [s32,s295,s308,s339,s340,s341])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p32ok
    · exact p295ok
    · exact p308ok
    · exact p339ok
    · exact p340ok
    · exact p341ok
  · decide +kernel
def s343 : List Sig := [w1,w2,w3,w4,w84,w5]
def c343r := [p12,p1,p2,p16,p6,p112,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p343ok : Zw true (W goal) 7 s343.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c343r.map (ZR true cuts)) (known := [s35,s226,s252,s258,s278,s289,s296,s303,s309,s313,s317,s319,s335,s338,s342])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p35ok
    · exact p226ok
    · exact p252ok
    · exact p258ok
    · exact p278ok
    · exact p289ok
    · exact p296ok
    · exact p303ok
    · exact p309ok
    · exact p313ok
    · exact p317ok
    · exact p319ok
    · exact p335ok
    · exact p338ok
    · exact p342ok
  · decide +kernel
def s344 : List Sig := [w1,w2,w3,w4,w5,w110]
def c344r := [p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p344ok : Zw true (W goal) 5 s344.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c344r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s345 : List Sig := [w111,w1,w2,w3,w4,w5]
def c345r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p345ok : Zw true (W goal) 5 s345.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c345r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s346 : List Sig := [w1,w112,w3,w4,w5,w26]
def c346r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p346ok : Zw true (W goal) 5 s346.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c346r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s347 : List Sig := [w27,w1,w112,w3,w4,w5]
def c347r := [p1,p52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p347ok : Zw true (W goal) 5 s347.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c347r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s348 : List Sig := [w1,w112,w2,w3,w4,w5]
def c348r := [p1,p2,p3,p4,p5,p16,p6,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p348ok : Zw true (W goal) 6 s348.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c348r.map (ZR true cuts)) (known := [s344,s345,s346,s347])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p344ok
    · exact p345ok
    · exact p346ok
    · exact p347ok
  · decide +kernel
def s349 : List Sig := [w1,w2,w113,w4,w5]
def c349r := [p10,p14,p15,p16,p100,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p349ok : Zw true (W goal) 6 s349.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c349r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s350 : List Sig := [w1,w56,w2,w3,w4,w114]
def c350r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p350ok : Zw true (W goal) 5 s350.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c350r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s351 : List Sig := [w27,w1,w2,w3,w4,w114]
def c351r := [p48,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p351ok : Zw true (W goal) 5 s351.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c351r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s352 : List Sig := [w1,w115,w2,w3,w4,w5]
def c352r := [p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p352ok : Zw true (W goal) 5 s352.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c352r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s353 : List Sig := [w1,w2,w3,w4,w5,w114]
def c353r := [p2,p20,p59,p22,p16,p6,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p353ok : Zw true (W goal) 6 s353.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c353r.map (ZR true cuts)) (known := [s345,s350,s351,s352])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p345ok
    · exact p350ok
    · exact p351ok
    · exact p352ok
  · decide +kernel
def s354 : List Sig := [w1,w2,w116,w3,w4,w5]
def c354r := [p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p354ok : Zw true (W goal) 5 s354.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c354r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s355 : List Sig := [w117,w97,w1,w2,w4,w5]
def c355r := [p86,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p355ok : Zw true (W goal) 5 s355.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c355r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s356 : List Sig := [w117,w1,w56,w2,w3,w4,w5]
def c356r := [p10,p1,p87,p100,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p356ok : Zw true (W goal) 6 s356.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c356r.map (ZR true cuts)) (known := [s350,s354,s355])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p350ok
    · exact p354ok
    · exact p355ok
  · decide +kernel
def s357 : List Sig := [w1,w2,w3,w4,w118,w5]
def c357r := [p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p357ok : Zw true (W goal) 5 s357.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c357r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s358 : List Sig := [w117,w1,w2,w98,w4,w5]
def c358r := [p85,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p358ok : Zw true (W goal) 5 s358.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c358r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s359 : List Sig := [w117,w1,w2,w3,w4,w5,w26]
def c359r := [p10,p92,p100,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p359ok : Zw true (W goal) 6 s359.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c359r.map (ZR true cuts)) (known := [s346,s357,s358])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p346ok
    · exact p357ok
    · exact p358ok
  · decide +kernel
def s360 : List Sig := [w27,w119,w1,w3,w4]
def c360r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p360ok : Zw true (W goal) 4 s360.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c360r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s361 : List Sig := [w27,w117,w66,w1,w3,w4]
def c361r := [p10,p1,p94]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p361ok : Zw true (W goal) 5 s361.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c361r.map (ZR true cuts)) (known := [s360])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p360ok
  · decide +kernel
def s362 : List Sig := [w27,w117,w1,w2,w3,w4,w5]
def c362r := [p10,p0,p1,p89,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p362ok : Zw true (W goal) 6 s362.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c362r.map (ZR true cuts)) (known := [s345,s347,s351,s361])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p345ok
    · exact p347ok
    · exact p351ok
    · exact p361ok
  · decide +kernel
def s363 : List Sig := [w119,w1,w2,w3,w4,w5]
def c363r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p363ok : Zw true (W goal) 5 s363.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c363r.map (ZR true cuts)) (known := [s360])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p360ok
  · decide +kernel
def s364 : List Sig := [w117,w66,w1,w2,w3,w4,w5]
def c364r := [p10,p1,p90,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p364ok : Zw true (W goal) 6 s364.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c364r.map (ZR true cuts)) (known := [s361,s363])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p361ok
    · exact p363ok
  · decide +kernel
def s365 : List Sig := [w117,w1,w2,w3,w4,w5]
def c365r := [p24,p1,p2,p16,p6,p100,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p365ok : Zw true (W goal) 7 s365.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c365r.map (ZR true cuts)) (known := [s348,s349,s353,s356,s359,s362,s364])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p348ok
    · exact p349ok
    · exact p353ok
    · exact p356ok
    · exact p359ok
    · exact p362ok
    · exact p364ok
  · decide +kernel
def s366 : List Sig := [w1,w120,w3,w4,w5]
def c366r := [p10,p12,p1,p41,p118,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p366ok : Zw true (W goal) 6 s366.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c366r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s367 : List Sig := [w121,w1,w3,w4,w5]
def c367r := [p10,p0,p12,p1,p52,p60,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p367ok : Zw true (W goal) 6 s367.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c367r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s368 : List Sig := [w122,w1,w2,w4,w5]
def c368r := [p0,p12,p1,p119,p14,p15,p16,p55,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p368ok : Zw true (W goal) 6 s368.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c368r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s369 : List Sig := [w1,w2,w3,w123,w5]
def c369r := [p10,p0,p12,p1,p58,p113,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p369ok : Zw true (W goal) 6 s369.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c369r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s370 : List Sig := [w124,w1,w2,w3,w4,w5]
def c370r := [p10,p0,p12,p1,p2,p58,p16,p6,p55,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p370ok : Zw true (W goal) 7 s370.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c370r.map (ZR true cuts)) (known := [s366,s367,s368,s369])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p366ok
    · exact p367ok
    · exact p368ok
    · exact p369ok
  · decide +kernel
def s371 : List Sig := [w1,w3,w4,w46,w5,w36]
def c371r := [p0,p12,p63,p2,p20,p59,p22,p64,p65,p8,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p371ok : Zw true (W goal) 6 s371.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c371r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s372 : List Sig := [w14,w23,w3,w4,w36]
def c372r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p372ok : Zw true (W goal) 4 s372.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c372r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s373 : List Sig := [w11,w23,w3,w4,w5,w36]
def c373r := [p120]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p373ok : Zw true (W goal) 5 s373.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c373r.map (ZR true cuts)) (known := [s372])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p372ok
  · decide +kernel
def s374 : List Sig := [w11,w1,w3,w62,w36]
def c374r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p374ok : Zw true (W goal) 4 s374.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c374r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s375 : List Sig := [w63,w11,w1,w3,w4,w36]
def c375r := [p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p375ok : Zw true (W goal) 5 s375.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c375r.map (ZR true cuts)) (known := [s374])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p374ok
  · decide +kernel
def s376 : List Sig := [w14,w1,w3,w4,w125]
def c376r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p376ok : Zw true (W goal) 4 s376.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c376r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s377 : List Sig := [w14,w11,w1,w3,w4,w36]
def c377r := [p0,p48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p377ok : Zw true (W goal) 5 s377.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c377r.map (ZR true cuts)) (known := [s372,s376])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p372ok
    · exact p376ok
  · decide +kernel
def s378 : List Sig := [w11,w1,w3,w126,w5]
def c378r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p378ok : Zw true (W goal) 4 s378.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c378r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s379 : List Sig := [w127,w11,w1,w3,w4,w5]
def c379r := [p120,p33,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p379ok : Zw true (W goal) 5 s379.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c379r.map (ZR true cuts)) (known := [s378])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p378ok
  · decide +kernel
def s380 : List Sig := [w11,w1,w3,w4,w5,w128]
def c380r := [p33,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p380ok : Zw true (W goal) 5 s380.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c380r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s381 : List Sig := [w32,w11,w1,w3,w4,w5]
def c381r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p381ok : Zw true (W goal) 5 s381.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c381r.map (ZR true cuts)) (known := [s57])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p57ok
  · decide +kernel
def s382 : List Sig := [w11,w1,w3,w4,w125,w5]
def c382r := [p48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p382ok : Zw true (W goal) 5 s382.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c382r.map (ZR true cuts)) (known := [s376])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p376ok
  · decide +kernel
def s383 : List Sig := [w11,w1,w3,w4,w5,w36]
def c383r := [p0,p12,p31,p2,p20,p59,p22,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p383ok : Zw true (W goal) 6 s383.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c383r.map (ZR true cuts)) (known := [s373,s375,s377,s379,s380,s381,s382])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p373ok
    · exact p375ok
    · exact p377ok
    · exact p379ok
    · exact p380ok
    · exact p381ok
    · exact p382ok
  · decide +kernel
def s384 : List Sig := [w27,w23,w3,w4,w36]
def c384r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p384ok : Zw true (W goal) 4 s384.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c384r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s385 : List Sig := [w23,w2,w3,w4,w5,w36]
def c385r := [p120]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p385ok : Zw true (W goal) 5 s385.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c385r.map (ZR true cuts)) (known := [s384])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p384ok
  · decide +kernel
def s386 : List Sig := [w14,w1,w2,w3,w4,w36]
def c386r := [p48,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p386ok : Zw true (W goal) 5 s386.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c386r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s387 : List Sig := [w127,w1,w2,w3,w4,w5]
def c387r := [p120,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p387ok : Zw true (W goal) 5 s387.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c387r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s388 : List Sig := [w1,w2,w3,w4,w5,w128]
def c388r := [p2,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p388ok : Zw true (W goal) 5 s388.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c388r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s389 : List Sig := [w27,w1,w3,w4,w125]
def c389r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p389ok : Zw true (W goal) 4 s389.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c389r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s390 : List Sig := [w1,w2,w3,w4,w125,w5]
def c390r := [p2,p48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p390ok : Zw true (W goal) 5 s390.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c390r.map (ZR true cuts)) (known := [s389])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p389ok
  · decide +kernel
def s391 : List Sig := [w11,w1,w56,w3,w4,w36]
def c391r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p391ok : Zw true (W goal) 5 s391.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c391r.map (ZR true cuts)) (known := [s374])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p374ok
  · decide +kernel
def s392 : List Sig := [w27,w11,w1,w3,w4,w36]
def c392r := [p0,p48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p392ok : Zw true (W goal) 5 s392.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c392r.map (ZR true cuts)) (known := [s384,s389])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p384ok
    · exact p389ok
  · decide +kernel
def s393 : List Sig := [w11,w1,w35,w3,w4,w5]
def c393r := [p2,p33,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p393ok : Zw true (W goal) 5 s393.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c393r.map (ZR true cuts)) (known := [s378])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p378ok
  · decide +kernel
def s394 : List Sig := [w11,w1,w2,w3,w4,w5,w36]
def c394r := [p0,p1,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p394ok : Zw true (W goal) 6 s394.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c394r.map (ZR true cuts)) (known := [s32,s64,s385,s386,s387,s388,s390,s391,s392,s393])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p32ok
    · exact p64ok
    · exact p385ok
    · exact p386ok
    · exact p387ok
    · exact p388ok
    · exact p390ok
    · exact p391ok
    · exact p392ok
    · exact p393ok
  · decide +kernel
def s395 : List Sig := [w109,w1,w2,w3,w62]
def c395r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p395ok : Zw true (W goal) 4 s395.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c395r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s396 : List Sig := [w1,w2,w3,w4,w62,w36]
def c396r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p396ok : Zw true (W goal) 5 s396.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c396r.map (ZR true cuts)) (known := [s374,s395])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p374ok
    · exact p395ok
  · decide +kernel
def s397 : List Sig := [w129,w1,w2,w3,w4,w36]
def c397r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p397ok : Zw true (W goal) 5 s397.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c397r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s398 : List Sig := [w37,w56,w2,w4,w36]
def c398r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p398ok : Zw true (W goal) 4 s398.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c398r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s399 : List Sig := [w1,w56,w2,w4,w13,w36]
def c399r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p399ok : Zw true (W goal) 5 s399.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c399r.map (ZR true cuts)) (known := [s398])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p398ok
  · decide +kernel
def s400 : List Sig := [w109,w1,w56,w2,w3,w4]
def c400r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p400ok : Zw true (W goal) 5 s400.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c400r.map (ZR true cuts)) (known := [s395])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p395ok
  · decide +kernel
def s401 : List Sig := [w1,w56,w2,w3,w4,w36]
def c401r := [p10,p0,p1,p121,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p401ok : Zw true (W goal) 6 s401.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c401r.map (ZR true cuts)) (known := [s122,s295,s391,s396,s397,s399,s400])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p122ok
    · exact p295ok
    · exact p391ok
    · exact p396ok
    · exact p397ok
    · exact p399ok
    · exact p400ok
  · decide +kernel
def s402 : List Sig := [w27,w1,w35,w3,w4,w36]
def c402r := [p10,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p402ok : Zw true (W goal) 5 s402.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c402r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s403 : List Sig := [w27,w37,w2,w4,w36]
def c403r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p403ok : Zw true (W goal) 4 s403.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c403r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s404 : List Sig := [w27,w1,w2,w4,w13,w36]
def c404r := [p48,p38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p404ok : Zw true (W goal) 5 s404.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c404r.map (ZR true cuts)) (known := [s403])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p403ok
  · decide +kernel
def s405 : List Sig := [w27,w39,w1,w2,w4,w36]
def c405r := [p48,p70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p405ok : Zw true (W goal) 5 s405.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c405r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s406 : List Sig := [w27,w109,w1,w2,w3,w4]
def c406r := [p48,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p406ok : Zw true (W goal) 5 s406.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c406r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s407 : List Sig := [w27,w1,w2,w3,w4,w36]
def c407r := [p10,p0,p1,p68,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p407ok : Zw true (W goal) 6 s407.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c407r.map (ZR true cuts)) (known := [s78,s123,s227,s308,s386,s392,s402,s404,s405,s406])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p78ok
    · exact p123ok
    · exact p227ok
    · exact p308ok
    · exact p386ok
    · exact p392ok
    · exact p402ok
    · exact p404ok
    · exact p405ok
    · exact p406ok
  · decide +kernel
def s408 : List Sig := [w1,w35,w2,w130,w4,w5]
def c408r := [p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p408ok : Zw true (W goal) 5 s408.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c408r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s409 : List Sig := [w131,w1,w35,w2,w4,w5]
def c409r := [p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p409ok : Zw true (W goal) 5 s409.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c409r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s410 : List Sig := [w1,w2,w3,w4,w126,w5]
def c410r := [p2,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p410ok : Zw true (W goal) 5 s410.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c410r.map (ZR true cuts)) (known := [s378])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p378ok
  · decide +kernel
def s411 : List Sig := [w37,w35,w2,w4,w5]
def c411r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p411ok : Zw true (W goal) 4 s411.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c411r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s412 : List Sig := [w132,w1,w2,w4,w5]
def c412r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p412ok : Zw true (W goal) 4 s412.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c412r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s413 : List Sig := [w1,w35,w2,w4,w13,w5]
def c413r := [p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p413ok : Zw true (W goal) 5 s413.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c413r.map (ZR true cuts)) (known := [s411,s412])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p411ok
    · exact p412ok
  · decide +kernel
def s414 : List Sig := [w39,w1,w35,w2,w4,w5]
def c414r := [p56,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p414ok : Zw true (W goal) 5 s414.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c414r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s415 : List Sig := [w1,w35,w2,w3,w4,w15]
def c415r := [p42,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p415ok : Zw true (W goal) 5 s415.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c415r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s416 : List Sig := [w1,w35,w2,w3,w4,w5]
def c416r := [p19,p0,p1,p2,p3,p122,p32,p23,p16,p6,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p416ok : Zw true (W goal) 6 s416.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c416r.map (ZR true cuts)) (known := [s56,s70,s124,s228,s387,s393,s408,s409,s410,s413,s414,s415])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p56ok
    · exact p70ok
    · exact p124ok
    · exact p228ok
    · exact p387ok
    · exact p393ok
    · exact p408ok
    · exact p409ok
    · exact p410ok
    · exact p413ok
    · exact p414ok
    · exact p415ok
  · decide +kernel
def s417 : List Sig := [w1,w35,w2,w3,w4,w5,w36]
def c417r := [p10,p0,p1,p78,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p417ok : Zw true (W goal) 6 s417.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c417r.map (ZR true cuts)) (known := [s56,s402])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p56ok
    · exact p402ok
  · decide +kernel
def s418 : List Sig := [w43,w1,w2,w3,w4,w5,w36]
def c418r := [p0,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p418ok : Zw true (W goal) 6 s418.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c418r.map (ZR true cuts)) (known := [s41,s56])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p41ok
    · exact p56ok
  · decide +kernel
def s419 : List Sig := [w37,w2,w4,w5,w36]
def c419r := [p24,p123,p101,p6,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p419ok : Zw true (W goal) 5 s419.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c419r.map (ZR true cuts)) (known := [s65,s398,s403,s411])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p65ok
    · exact p398ok
    · exact p403ok
    · exact p411ok
  · decide +kernel
def s420 : List Sig := [w1,w2,w4,w13,w5,w36]
def c420r := [p12,p37,p2,p20,p59,p22,p6,p78,p38,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p420ok : Zw true (W goal) 6 s420.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c420r.map (ZR true cuts)) (known := [s66,s399,s404,s413,s419])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p66ok
    · exact p399ok
    · exact p404ok
    · exact p413ok
    · exact p419ok
  · decide +kernel
def s421 : List Sig := [w39,w1,w2,w4,w5,w36]
def c421r := [p10,p12,p67,p2,p20,p59,p22,p16,p78,p70,p71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p421ok : Zw true (W goal) 6 s421.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c421r.map (ZR true cuts)) (known := [s67,s405,s414])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p67ok
    · exact p405ok
    · exact p414ok
  · decide +kernel
def s422 : List Sig := [w109,w50,w2,w3,w15]
def c422r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p422ok : Zw true (W goal) 4 s422.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c422r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s423 : List Sig := [w50,w2,w3,w4,w36,w15]
def c423r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p423ok : Zw true (W goal) 5 s423.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c423r.map (ZR true cuts)) (known := [s422])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p422ok
  · decide +kernel
def s424 : List Sig := [w1,w77,w2,w3,w4,w36]
def c424r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p424ok : Zw true (W goal) 5 s424.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c424r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s425 : List Sig := [w109,w1,w2,w3,w15]
def c425r := [p12,p2,p20,p22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p425ok : Zw true (W goal) 5 s425.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c425r.map (ZR true cuts)) (known := [s422])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p422ok
  · decide +kernel
def s426 : List Sig := [w109,w1,w2,w3,w36,w15]
def c426r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p426ok : Zw true (W goal) 5 s426.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c426r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s427 : List Sig := [w1,w2,w3,w4,w36,w15]
def c427r := [p12,p1,p2,p20,p59,p22,p42,p43,p40,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p427ok : Zw true (W goal) 6 s427.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c427r.map (ZR true cuts)) (known := [s68,s386,s415,s423,s424,s425,s426])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p68ok
    · exact p386ok
    · exact p415ok
    · exact p423ok
    · exact p424ok
    · exact p425ok
    · exact p426ok
  · decide +kernel
def s428 : List Sig := [w50,w2,w3,w4,w5,w36]
def c428r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p428ok : Zw true (W goal) 5 s428.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c428r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s429 : List Sig := [w109,w1,w2,w3,w5,w15]
def c429r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p429ok : Zw true (W goal) 5 s429.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c429r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s430 : List Sig := [w1,w2,w3,w4,w5,w36,w15]
def c430r := [p1,p2,p20,p59,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p430ok : Zw true (W goal) 6 s430.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c430r.map (ZR true cuts)) (known := [s428,s429])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p428ok
    · exact p429ok
  · decide +kernel
def s431 : List Sig := [w53,w1,w2,w3,w4,w36]
def c431r := [p10,p0,p12,p1,p2,p20,p59,p22,p72,p73,p74,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p431ok : Zw true (W goal) 6 s431.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c431r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s432 : List Sig := [w1,w2,w3,w4,w5,w36,w99]
def c432r := [p12,p2,p20,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p432ok : Zw true (W goal) 6 s432.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c432r.map (ZR true cuts)) (known := [s341,s428])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p341ok
    · exact p428ok
  · decide +kernel
def s433 : List Sig := [w1,w133,w2,w3,w4,w5]
def c433r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p433ok : Zw true (W goal) 5 s433.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c433r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s434 : List Sig := [w109,w1,w2,w3,w4,w5]
def c434r := [p12,p2,p20,p59,p22,p16,p6,p8,p75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p434ok : Zw true (W goal) 6 s434.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c434r.map (ZR true cuts)) (known := [s341,s387,s400,s406,s425,s429,s433])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p341ok
    · exact p387ok
    · exact p400ok
    · exact p406ok
    · exact p425ok
    · exact p429ok
    · exact p433ok
  · decide +kernel
def s435 : List Sig := [w109,w1,w2,w3,w4,w5,w36]
def c435r := [p2,p20,p9,p75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p435ok : Zw true (W goal) 6 s435.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c435r.map (ZR true cuts)) (known := [s341,s426])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p341ok
    · exact p426ok
  · decide +kernel
def s436 : List Sig := [w1,w2,w3,w4,w5,w36]
def c436r := [p10,p0,p12,p1,p2,p20,p16,p6,p78,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p436ok : Zw true (W goal) 7 s436.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c436r.map (ZR true cuts)) (known := [s69,s79,s125,s229,s342,s371,s383,s394,s401,s407,s416,s417,s418,s420,s421,s427,s430,s431,s432,s434,s435])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p69ok
    · exact p79ok
    · exact p125ok
    · exact p229ok
    · exact p342ok
    · exact p371ok
    · exact p383ok
    · exact p394ok
    · exact p401ok
    · exact p407ok
    · exact p416ok
    · exact p417ok
    · exact p418ok
    · exact p420ok
    · exact p421ok
    · exact p427ok
    · exact p430ok
    · exact p431ok
    · exact p432ok
    · exact p434ok
    · exact p435ok
  · decide +kernel
def s437 : List Sig := [w1,w134,w2,w3,w4,w5]
def c437r := [p0,p57,p12,p1,p2,p122,p4,p5,p23,p16,p6,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p437ok : Zw true (W goal) 6 s437.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c437r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s438 : List Sig := [w1,w2,w135,w4,w5]
def c438r := [p10,p77,p11,p12,p61,p14,p124,p15,p16,p79,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p438ok : Zw true (W goal) 6 s438.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c438r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s439 : List Sig := [w1,w2,w3,w4,w5,w36]
def c439r := [p0,p1,p2,p20,p59,p22,p6,p78,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p439ok : Zw true (W goal) 6 s439.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c439r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s440 : List Sig := [w136,w1,w2,w3,w4,w5]
def c440r := [p10,p0,p12,p24,p1,p2,p59,p16,p6,p79,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p440ok : Zw true (W goal) 7 s440.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c440r.map (ZR true cuts)) (known := [s437,s438,s439])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p437ok
    · exact p438ok
    · exact p439ok
  · decide +kernel
def s441 : List Sig := [w1,w2,w3,w4,w137,w5]
def c441r := [p10,p0,p12,p1,p2,p58,p20,p22,p16,p6,p8,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p441ok : Zw true (W goal) 6 s441.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c441r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s442 : List Sig := [w11,w138,w1,w3,w4,w5]
def c442r := [p31,p50,p33,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p442ok : Zw true (W goal) 5 s442.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c442r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s443 : List Sig := [w139,w11,w1,w3,w4,w5]
def c443r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p443ok : Zw true (W goal) 5 s443.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c443r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s444 : List Sig := [w14,w11,w57,w1,w3,w4]
def c444r := [p0,p31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p444ok : Zw true (W goal) 5 s444.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c444r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s445 : List Sig := [w11,w57,w1,w3,w4,w5]
def c445r := [p104,p0,p12,p31,p2,p58,p20,p22,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p445ok : Zw true (W goal) 6 s445.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c445r.map (ZR true cuts)) (known := [s442,s443,s444])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p442ok
    · exact p443ok
    · exact p444ok
  · decide +kernel
def s446 : List Sig := [w57,w1,w2,w4,w13,w5]
def c446r := [p36,p12,p37,p2,p58,p20,p22,p6,p80,p38,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p446ok : Zw true (W goal) 6 s446.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c446r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s447 : List Sig := [w57,w1,w2,w3,w4,w15]
def c447r := [p10,p0,p12,p1,p2,p58,p20,p22,p42,p43,p40,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p447ok : Zw true (W goal) 6 s447.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c447r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s448 : List Sig := [w57,w1,w2,w3,w4,w5]
def c448r := [p10,p0,p12,p1,p2,p22,p16,p6,p80,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p448ok : Zw true (W goal) 7 s448.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c448r.map (ZR true cuts)) (known := [s126,s439,s441,s445,s446,s447])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p126ok
    · exact p439ok
    · exact p441ok
    · exact p445ok
    · exact p446ok
    · exact p447ok
  · decide +kernel
def s449 : List Sig := [w11,w1,w140,w3,w4,w5]
def c449r := [p85,p125,p14,p126,p33,p127]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p449ok : Zw true (W goal) 5 s449.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c449r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s450 : List Sig := [w141,w1,w2,w3,w4,w5]
def c450r := [p125,p14,p126]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p450ok : Zw true (W goal) 5 s450.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c450r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s451 : List Sig := [w1,w2,w140,w3,w4,w15]
def c451r := [p125,p14,p126,p42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p451ok : Zw true (W goal) 5 s451.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c451r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s452 : List Sig := [w1,w2,w140,w3,w4,w5]
def c452r := [p10,p11,p85,p1,p2,p125,p4,p14,p32,p128,p16,p6,p28,p7,p127]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p452ok : Zw true (W goal) 6 s452.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c452r.map (ZR true cuts)) (known := [s449,s450,s451])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p449ok
    · exact p450ok
    · exact p451ok
  · decide +kernel
def s453 : List Sig := [w11,w142,w1,w3,w5]
def c453r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p453ok : Zw true (W goal) 4 s453.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c453r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s454 : List Sig := [w142,w1,w2,w3,w4,w5]
def c454r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p454ok : Zw true (W goal) 5 s454.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c454r.map (ZR true cuts)) (known := [s453])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p453ok
  · decide +kernel
def s455 : List Sig := [w11,w1,w3,w143,w5]
def c455r := [p85,p2,p129,p33,p82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p455ok : Zw true (W goal) 5 s455.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c455r.map (ZR true cuts)) (known := [s453])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p453ok
  · decide +kernel
def s456 : List Sig := [w1,w2,w3,w4,w143,w5]
def c456r := [p10,p11,p85,p106,p1,p2,p129,p130,p131,p16,p65,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p456ok : Zw true (W goal) 6 s456.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c456r.map (ZR true cuts)) (known := [s454,s455])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p454ok
    · exact p455ok
  · decide +kernel
def s457 : List Sig := [w11,w1,w83,w3,w4,w5]
def c457r := [p104,p31,p2,p129,p130,p131,p33,p6,p34,p8,p127,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p457ok : Zw true (W goal) 6 s457.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c457r.map (ZR true cuts)) (known := [s250,s449,s455])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p250ok
    · exact p449ok
    · exact p455ok
  · decide +kernel
def s458 : List Sig := [w1,w2,w3,w4,w15,w144]
def c458r := [p10,p132]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p458ok : Zw true (W goal) 5 s458.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c458r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s459 : List Sig := [w14,w145,w1,w3,w4]
def c459r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p459ok : Zw true (W goal) 4 s459.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c459r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s460 : List Sig := [w145,w1,w2,w3,w4,w15]
def c460r := [p133]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p460ok : Zw true (W goal) 5 s460.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c460r.map (ZR true cuts)) (known := [s459])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p459ok
  · decide +kernel
def s461 : List Sig := [w14,w1,w83,w3,w4,w15]
def c461r := [p102,p133,p134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p461ok : Zw true (W goal) 5 s461.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c461r.map (ZR true cuts)) (known := [s459])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p459ok
  · decide +kernel
def s462 : List Sig := [w1,w83,w2,w3,w4,w15]
def c462r := [p10,p44,p106,p2,p129,p130,p131,p42,p43,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p462ok : Zw true (W goal) 6 s462.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c462r.map (ZR true cuts)) (known := [s251,s451,s458,s460,s461])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p251ok
    · exact p451ok
    · exact p458ok
    · exact p460ok
    · exact p461ok
  · decide +kernel
def s463 : List Sig := [w1,w83,w2,w3,w4,w5]
def c463r := [p10,p11,p24,p1,p2,p129,p16,p6,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p463ok : Zw true (W goal) 7 s463.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c463r.map (ZR true cuts)) (known := [s252,s452,s456,s457,s462])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p252ok
    · exact p452ok
    · exact p456ok
    · exact p457ok
    · exact p462ok
  · decide +kernel
def s464 : List Sig := [w146,w1,w2,w3,w4,w5]
def c464r := [p14,p107]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p464ok : Zw true (W goal) 5 s464.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c464r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s465 : List Sig := [w11,w1,w147,w3,w4,w5]
def c465r := [p14,p107,p33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p465ok : Zw true (W goal) 5 s465.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c465r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s466 : List Sig := [w1,w147,w2,w3,w4,w15]
def c466r := [p2,p14,p107,p42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p466ok : Zw true (W goal) 5 s466.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c466r.map (ZR true cuts)) (known := [s254])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p254ok
  · decide +kernel
def s467 : List Sig := [w1,w147,w2,w3,w4,w5]
def c467r := [p10,p1,p2,p3,p14,p128,p5,p16,p6,p28,p7,p8,p135]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p467ok : Zw true (W goal) 6 s467.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c467r.map (ZR true cuts)) (known := [s255,s464,s465,s466])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p255ok
    · exact p464ok
    · exact p465ok
    · exact p466ok
  · decide +kernel
def s468 : List Sig := [w148,w1,w2,w3,w15]
def c468r := [p136]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p468ok : Zw true (W goal) 4 s468.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c468r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s469 : List Sig := [w148,w1,w2,w3,w4,w5]
def c469r := [p2,p84]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p469ok : Zw true (W goal) 5 s469.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c469r.map (ZR true cuts)) (known := [s468])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p468ok
  · decide +kernel
def s470 : List Sig := [w14,w1,w3,w85,w15]
def c470r := [p31,p134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p470ok : Zw true (W goal) 4 s470.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c470r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s471 : List Sig := [w1,w2,w3,w85,w15]
def c471r := [p108,p1,p131,p42,p137,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p471ok : Zw true (W goal) 5 s471.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c471r.map (ZR true cuts)) (known := [s254,s468,s470])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p254ok
    · exact p468ok
    · exact p470ok
  · decide +kernel
def s472 : List Sig := [w1,w2,w3,w4,w85,w5]
def c472r := [p10,p108,p1,p2,p129,p138,p131,p16,p34,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p472ok : Zw true (W goal) 6 s472.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c472r.map (ZR true cuts)) (known := [s253,s255,s469,s471])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p253ok
    · exact p255ok
    · exact p469ok
    · exact p471ok
  · decide +kernel
def s473 : List Sig := [w11,w87,w1,w3,w4,w5]
def c473r := [p104,p31,p2,p129,p138,p131,p33,p6,p139,p34,p8,p35,p135]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p473ok : Zw true (W goal) 6 s473.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c473r.map (ZR true cuts)) (known := [s256,s465])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p256ok
    · exact p465ok
  · decide +kernel
def s474 : List Sig := [w1,w2,w3,w4,w15,w149]
def c474r := [p10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p474ok : Zw true (W goal) 5 s474.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c474r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s475 : List Sig := [w1,w2,w150,w3,w4,w15]
def c475r := [p1,p2,p140,p141]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p475ok : Zw true (W goal) 5 s475.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c475r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s476 : List Sig := [w14,w87,w1,w3,w4,w15]
def c476r := [p102,p134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p476ok : Zw true (W goal) 5 s476.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c476r.map (ZR true cuts)) (known := [s470])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p470ok
  · decide +kernel
def s477 : List Sig := [w87,w1,w2,w3,w4,w15]
def c477r := [p10,p108,p2,p129,p138,p131,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p477ok : Zw true (W goal) 6 s477.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c477r.map (ZR true cuts)) (known := [s257,s466,s471,s474,s475,s476])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p257ok
    · exact p466ok
    · exact p471ok
    · exact p474ok
    · exact p475ok
    · exact p476ok
  · decide +kernel
def s478 : List Sig := [w87,w1,w2,w3,w4,w5]
def c478r := [p10,p24,p1,p2,p131,p16,p6,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p478ok : Zw true (W goal) 7 s478.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c478r.map (ZR true cuts)) (known := [s258,s467,s472,s473,s477])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p258ok
    · exact p467ok
    · exact p472ok
    · exact p473ok
    · exact p477ok
  · decide +kernel
def s479 : List Sig := [w11,w151,w23,w3,w5]
def c479r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p479ok : Zw true (W goal) 4 s479.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c479r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s480 : List Sig := [w11,w151,w1,w3,w5]
def c480r := [p0,p11,p12,p2,p4,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p480ok : Zw true (W goal) 5 s480.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c480r.map (ZR true cuts)) (known := [s479])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p479ok
  · decide +kernel
def s481 : List Sig := [w151,w1,w3,w4,w46,w5]
def c481r := [p0,p11,p12,p63,p2,p3,p4,p5,p64,p65,p8,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p481ok : Zw true (W goal) 6 s481.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c481r.map (ZR true cuts)) (known := [s480])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p480ok
  · decide +kernel
def s482 : List Sig := [w11,w1,w23,w3,w46,w5]
def c482r := [p2,p4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p482ok : Zw true (W goal) 5 s482.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c482r.map (ZR true cuts)) (known := [s127,s479])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p127ok
    · exact p479ok
  · decide +kernel
def s483 : List Sig := [w28,w11,w1,w3,w46,w5]
def c483r := [p3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p483ok : Zw true (W goal) 5 s483.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c483r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s484 : List Sig := [w11,w1,w3,w46,w5]
def c484r := [p0,p11,p12,p2,p82,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p484ok : Zw true (W goal) 6 s484.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c484r.map (ZR true cuts)) (known := [s128,s480,s482,s483])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p128ok
    · exact p480ok
    · exact p482ok
    · exact p483ok
  · decide +kernel
def s485 : List Sig := [w1,w3,w4,w46,w5]
def c485r := [p0,p11,p12,p2,p65,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p485ok : Zw true (W goal) 7 s485.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c485r.map (ZR true cuts)) (known := [s129,s230,s371,s481,s484])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p129ok
    · exact p230ok
    · exact p371ok
    · exact p481ok
    · exact p484ok
  · decide +kernel
def s486 : List Sig := [w151,w1,w2,w3,w4,w5]
def c486r := [p0,p11,p12,p1,p2,p3,p4,p5,p16,p6,p8,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p486ok : Zw true (W goal) 6 s486.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c486r.map (ZR true cuts)) (known := [s480])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p480ok
  · decide +kernel
def s487 : List Sig := [w1,w2,w3,w4,w46,w5]
def c487r := [p0,p11,p12,p1,p2,p16,p6,p65,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p487ok : Zw true (W goal) 7 s487.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c487r.map (ZR true cuts)) (known := [s80,s130,s484,s486])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p80ok
    · exact p130ok
    · exact p484ok
    · exact p486ok
  · decide +kernel
def s488 : List Sig := [w28,w11,w23,w3,w4,w5]
def c488r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p488ok : Zw true (W goal) 5 s488.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c488r.map (ZR true cuts)) (known := [s18])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p18ok
  · decide +kernel
def s489 : List Sig := [w1,w23,w3,w4,w5,w47]
def c489r := [p31,p41]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p489ok : Zw true (W goal) 5 s489.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c489r.map (ZR true cuts)) (known := [s132,s259])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p132ok
    · exact p259ok
  · decide +kernel
def s490 : List Sig := [w14,w1,w23,w3,w4,w5]
def c490r := [p31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p490ok : Zw true (W goal) 5 s490.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c490r.map (ZR true cuts)) (known := [s133,s260,s372])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p133ok
    · exact p260ok
    · exact p372ok
  · decide +kernel
def s491 : List Sig := [w11,w1,w23,w3,w59,w5]
def c491r := [p2,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p491ok : Zw true (W goal) 5 s491.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c491r.map (ZR true cuts)) (known := [s134,s479])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p134ok
    · exact p479ok
  · decide +kernel
def s492 : List Sig := [w152,w11,w1,w3,w4,w5]
def c492r := [p0,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p492ok : Zw true (W goal) 5 s492.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c492r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s493 : List Sig := [w11,w1,w23,w3,w4,w5]
def c493r := [p12,p31,p2,p4,p32,p5,p33,p34,p84,p8,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p493ok : Zw true (W goal) 6 s493.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c493r.map (ZR true cuts)) (known := [s135,s261,s373,s380,s482,s488,s489,s490,s491,s492])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p135ok
    · exact p261ok
    · exact p373ok
    · exact p380ok
    · exact p482ok
    · exact p488ok
    · exact p489ok
    · exact p490ok
    · exact p491ok
    · exact p492ok
  · decide +kernel
def s494 : List Sig := [w28,w11,w1,w3,w24,w5]
def c494r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p494ok : Zw true (W goal) 5 s494.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c494r.map (ZR true cuts)) (known := [s18])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p18ok
  · decide +kernel
def s495 : List Sig := [w11,w1,w3,w4,w5,w31]
def c495r := [p33,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p495ok : Zw true (W goal) 5 s495.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c495r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s496 : List Sig := [w28,w1,w3,w4,w5,w47]
def c496r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p496ok : Zw true (W goal) 5 s496.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c496r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s497 : List Sig := [w14,w28,w1,w3,w4,w5]
def c497r := [p31,p52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p497ok : Zw true (W goal) 5 s497.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c497r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s498 : List Sig := [w28,w11,w1,w3,w4,w5]
def c498r := [p12,p31,p3,p4,p5,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p498ok : Zw true (W goal) 6 s498.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c498r.map (ZR true cuts)) (known := [s19,s381,s483,s488,s494,s495,s496,s497])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p19ok
    · exact p381ok
    · exact p483ok
    · exact p488ok
    · exact p494ok
    · exact p495ok
    · exact p496ok
    · exact p497ok
  · decide +kernel
def s499 : List Sig := [w11,w88,w3,w153,w5]
def c499r := [p109]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p499ok : Zw true (W goal) 4 s499.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c499r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s500 : List Sig := [w11,w88,w3,w4,w5]
def c500r := [p104,p11,p106,p125,p33,p84]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p500ok : Zw true (W goal) 5 s500.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c500r.map (ZR true cuts)) (known := [s499])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p499ok
  · decide +kernel
def s501 : List Sig := [w11,w1,w88,w3,w4,w5]
def c501r := [p85,p106,p2,p125,p14,p126,p33,p84]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p501ok : Zw true (W goal) 5 s501.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c501r.map (ZR true cuts)) (known := [s262])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p262ok
  · decide +kernel
def s502 : List Sig := [w89,w11,w1,w3,w4,w5]
def c502r := [p104,p11,p12,p106,p31,p129,p130,p131,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p502ok : Zw true (W goal) 6 s502.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c502r.map (ZR true cuts)) (known := [s263,s455,s500,s501])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p263ok
    · exact p455ok
    · exact p500ok
    · exact p501ok
  · decide +kernel
def s503 : List Sig := [w11,w1,w3,w154,w4,w5]
def c503r := [p14,p107,p33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p503ok : Zw true (W goal) 5 s503.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c503r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s504 : List Sig := [w11,w1,w90,w3,w4,w5]
def c504r := [p104,p11,p108,p31,p2,p129,p138,p131,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p504ok : Zw true (W goal) 6 s504.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c504r.map (ZR true cuts)) (known := [s264,s503])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p264ok
    · exact p503ok
  · decide +kernel
def s505 : List Sig := [w11,w60,w155,w4,w5]
def c505r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p505ok : Zw true (W goal) 4 s505.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c505r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s506 : List Sig := [w11,w60,w3,w92,w5]
def c506r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p506ok : Zw true (W goal) 4 s506.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c506r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s507 : List Sig := [w11,w60,w3,w4,w5]
def c507r := [p104,p0,p31,p120]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p507ok : Zw true (W goal) 5 s507.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c507r.map (ZR true cuts)) (known := [s505,s506])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p505ok
    · exact p506ok
  · decide +kernel
def s508 : List Sig := [w11,w1,w60,w3,w4,w5]
def c508r := [p104,p2,p120,p33,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p508ok : Zw true (W goal) 5 s508.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c508r.map (ZR true cuts)) (known := [s136,s265,s267])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p136ok
    · exact p265ok
    · exact p267ok
  · decide +kernel
def s509 : List Sig := [w11,w1,w156,w4,w5]
def c509r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p509ok : Zw true (W goal) 4 s509.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c509r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s510 : List Sig := [w11,w1,w91,w4,w5]
def c510r := [p0,p31,p140,p33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p510ok : Zw true (W goal) 5 s510.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c510r.map (ZR true cuts)) (known := [s266,s509])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p266ok
    · exact p509ok
  · decide +kernel
def s511 : List Sig := [w11,w1,w3,w62,w47]
def c511r := [p104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p511ok : Zw true (W goal) 4 s511.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c511r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s512 : List Sig := [w11,w157,w1,w3,w5]
def c512r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p512ok : Zw true (W goal) 4 s512.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c512r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s513 : List Sig := [w11,w1,w62,w158,w5]
def c513r := [p142]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p513ok : Zw true (W goal) 4 s513.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c513r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s514 : List Sig := [w11,w1,w3,w62,w5]
def c514r := [p104,p31,p2,p122]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p514ok : Zw true (W goal) 5 s514.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c514r.map (ZR true cuts)) (known := [s138,s267,s374,s511,s512,s513])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p138ok
    · exact p267ok
    · exact p374ok
    · exact p511ok
    · exact p512ok
    · exact p513ok
  · decide +kernel
def s515 : List Sig := [w11,w1,w3,w4,w159]
def c515r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p515ok : Zw true (W goal) 4 s515.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c515r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s516 : List Sig := [w63,w11,w1,w3,w4,w47]
def c516r := [p104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p516ok : Zw true (W goal) 5 s516.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c516r.map (ZR true cuts)) (known := [s511,s515])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p511ok
    · exact p515ok
  · decide +kernel
def s517 : List Sig := [w63,w11,w1,w3,w4,w5]
def c517r := [p104,p0,p12,p31,p122,p143,p23,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p517ok : Zw true (W goal) 6 s517.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c517r.map (ZR true cuts)) (known := [s139,s268,s375,s507,s508,s510,s514,s516])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p139ok
    · exact p268ok
    · exact p375ok
    · exact p507ok
    · exact p508ok
    · exact p510ok
    · exact p514ok
    · exact p516ok
  · decide +kernel
def s518 : List Sig := [w14,w11,w1,w160]
def c518r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p518ok : Zw true (W goal) 3 s518.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c518r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s519 : List Sig := [w14,w11,w1,w93,w4]
def c519r := [p144]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p519ok : Zw true (W goal) 4 s519.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c519r.map (ZR true cuts)) (known := [s518])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p518ok
  · decide +kernel
def s520 : List Sig := [w14,w11,w1,w3,w4,w47]
def c520r := [p0,p2,p145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p520ok : Zw true (W goal) 5 s520.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c520r.map (ZR true cuts)) (known := [s519])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p519ok
  · decide +kernel
def s521 : List Sig := [w11,w161,w1,w3,w4,w5]
def c521r := [p53,p33,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p521ok : Zw true (W goal) 5 s521.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c521r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s522 : List Sig := [w11,w1,w162,w4,w5]
def c522r := [p85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p522ok : Zw true (W goal) 4 s522.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c522r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s523 : List Sig := [w11,w163,w1,w5]
def c523r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p523ok : Zw true (W goal) 3 s523.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c523r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s524 : List Sig := [w11,w1,w160,w5]
def c524r := [p104,p85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p524ok : Zw true (W goal) 4 s524.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c524r.map (ZR true cuts)) (known := [s518,s523])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p518ok
    · exact p523ok
  · decide +kernel
def s525 : List Sig := [w11,w1,w93,w4,w5]
def c525r := [p104,p144,p132,p33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p525ok : Zw true (W goal) 5 s525.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c525r.map (ZR true cuts)) (known := [s269,s519,s522,s524])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p269ok
    · exact p519ok
    · exact p522ok
    · exact p524ok
  · decide +kernel
def s526 : List Sig := [w11,w1,w160,w5,w47]
def c526r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p526ok : Zw true (W goal) 4 s526.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c526r.map (ZR true cuts)) (known := [s518])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p518ok
  · decide +kernel
def s527 : List Sig := [w11,w1,w93,w4,w5,w47]
def c527r := [p146]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p527ok : Zw true (W goal) 5 s527.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c527r.map (ZR true cuts)) (known := [s519,s526])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p519ok
    · exact p526ok
  · decide +kernel
def s528 : List Sig := [w11,w164,w1,w4,w5,w47]
def c528r := [p132]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p528ok : Zw true (W goal) 5 s528.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c528r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s529 : List Sig := [w11,w1,w3,w4,w5,w47]
def c529r := [p104,p0,p31,p2,p21,p143,p23,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p529ok : Zw true (W goal) 6 s529.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c529r.map (ZR true cuts)) (known := [s141,s231,s270,s380,s489,s496,s516,s520,s521,s525,s527,s528])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p141ok
    · exact p231ok
    · exact p270ok
    · exact p380ok
    · exact p489ok
    · exact p496ok
    · exact p516ok
    · exact p520ok
    · exact p521ok
    · exact p525ok
    · exact p527ok
    · exact p528ok
  · decide +kernel
def s530 : List Sig := [w11,w1,w64,w3,w4,w5]
def c530r := [p0,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p530ok : Zw true (W goal) 5 s530.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c530r.map (ZR true cuts)) (known := [s142,s271])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p142ok
    · exact p271ok
  · decide +kernel
def s531 : List Sig := [w14,w1,w3,w4,w159]
def c531r := [p134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p531ok : Zw true (W goal) 4 s531.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c531r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s532 : List Sig := [w14,w1,w3,w4,w165]
def c532r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p532ok : Zw true (W goal) 4 s532.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c532r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s533 : List Sig := [w14,w1,w3,w4,w65]
def c533r := [p104,p0,p31,p145,p134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p533ok : Zw true (W goal) 5 s533.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c533r.map (ZR true cuts)) (known := [s143,s272,s531,s532])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p143ok
    · exact p272ok
    · exact p531ok
    · exact p532ok
  · decide +kernel
def s534 : List Sig := [w14,w11,w1,w3,w4,w65]
def c534r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p534ok : Zw true (W goal) 5 s534.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c534r.map (ZR true cuts)) (known := [s515])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p515ok
  · decide +kernel
def s535 : List Sig := [w14,w11,w1,w3,w102]
def c535r := [p31,p134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p535ok : Zw true (W goal) 4 s535.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c535r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s536 : List Sig := [w14,w11,w1,w95,w3,w4]
def c536r := [p0,p31,p134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p536ok : Zw true (W goal) 5 s536.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c536r.map (ZR true cuts)) (known := [s535])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p535ok
  · decide +kernel
def s537 : List Sig := [w14,w166,w1,w3,w4]
def c537r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p537ok : Zw true (W goal) 4 s537.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c537r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s538 : List Sig := [w14,w96,w11,w1,w3,w4]
def c538r := [p0,p147,p134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p538ok : Zw true (W goal) 5 s538.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c538r.map (ZR true cuts)) (known := [s537])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p537ok
  · decide +kernel
def s539 : List Sig := [w14,w11,w1,w3,w4,w5]
def c539r := [p104,p0,p31,p122,p21,p143,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p539ok : Zw true (W goal) 6 s539.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c539r.map (ZR true cuts)) (known := [s144,s232,s273,s377,s381,s444,s490,s497,s520,s530,s533,s534,s536,s538])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p144ok
    · exact p232ok
    · exact p273ok
    · exact p377ok
    · exact p381ok
    · exact p444ok
    · exact p490ok
    · exact p497ok
    · exact p520ok
    · exact p530ok
    · exact p533ok
    · exact p534ok
    · exact p536ok
    · exact p538ok
  · decide +kernel
def s540 : List Sig := [w11,w1,w3,w4,w165,w5]
def c540r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p540ok : Zw true (W goal) 5 s540.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c540r.map (ZR true cuts)) (known := [s532])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p532ok
  · decide +kernel
def s541 : List Sig := [w11,w1,w3,w4,w65,w5]
def c541r := [p104,p0,p31,p2,p122,p21,p23,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p541ok : Zw true (W goal) 6 s541.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c541r.map (ZR true cuts)) (known := [s145,s274,s533,s534,s540])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p145ok
    · exact p274ok
    · exact p533ok
    · exact p534ok
    · exact p540ok
  · decide +kernel
def s542 : List Sig := [w11,w1,w3,w167,w4,w5]
def c542r := [p2,p148,p132,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p542ok : Zw true (W goal) 5 s542.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c542r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s543 : List Sig := [w168,w11,w1,w3,w4,w5]
def c543r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p543ok : Zw true (W goal) 5 s543.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c543r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s544 : List Sig := [w11,w1,w3,w169,w4,w5]
def c544r := [p2,p14,p114,p33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p544ok : Zw true (W goal) 5 s544.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c544r.map (ZR true cuts)) (known := [s275])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p275ok
  · decide +kernel
def s545 : List Sig := [w11,w170,w1,w3,w5]
def c545r := [p149]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p545ok : Zw true (W goal) 4 s545.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c545r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s546 : List Sig := [w11,w1,w3,w102,w5]
def c546r := [p115,p31,p150,p33,p137,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p546ok : Zw true (W goal) 5 s546.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c546r.map (ZR true cuts)) (known := [s275,s535,s545])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p275ok
    · exact p535ok
    · exact p545ok
  · decide +kernel
def s547 : List Sig := [w11,w1,w95,w3,w4,w5]
def c547r := [p0,p115,p31,p2,p150,p151,p152,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p547ok : Zw true (W goal) 6 s547.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c547r.map (ZR true cuts)) (known := [s276,s536,s542,s543,s544,s546])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p276ok
    · exact p536ok
    · exact p542ok
    · exact p543ok
    · exact p544ok
    · exact p546ok
  · decide +kernel
def s548 : List Sig := [w11,w166,w1,w3,w4,w5]
def c548r := [p147]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p548ok : Zw true (W goal) 5 s548.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c548r.map (ZR true cuts)) (known := [s537])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p537ok
  · decide +kernel
def s549 : List Sig := [w171,w11,w1,w3,w4,w5]
def c549r := [p11,p140]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p549ok : Zw true (W goal) 5 s549.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c549r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s550 : List Sig := [w11,w1,w172,w3,w4,w5]
def c550r := [p14,p153,p154,p33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p550ok : Zw true (W goal) 5 s550.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c550r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s551 : List Sig := [w96,w11,w1,w3,w4,w5]
def c551r := [p104,p0,p116,p31,p2,p150,p155,p151,p33,p34,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p551ok : Zw true (W goal) 6 s551.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c551r.map (ZR true cuts)) (known := [s277,s538,s548,s549,s550])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p277ok
    · exact p538ok
    · exact p548ok
    · exact p549ok
    · exact p550ok
  · decide +kernel
def s552 : List Sig := [w11,w1,w3,w4,w5]
def c552r := [p12,p2,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p552ok : Zw true (W goal) 7 s552.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c552r.map (ZR true cuts)) (known := [s146,s233,s247,s278,s383,s445,s484,s493,s498,s502,s504,s517,s529,s539,s541,s547,s551])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p146ok
    · exact p233ok
    · exact p247ok
    · exact p278ok
    · exact p383ok
    · exact p445ok
    · exact p484ok
    · exact p493ok
    · exact p498ok
    · exact p502ok
    · exact p504ok
    · exact p517ok
    · exact p529ok
    · exact p539ok
    · exact p541ok
    · exact p547ok
    · exact p551ok
  · decide +kernel
def s553 : List Sig := [w152,w1,w2,w3,w4,w5]
def c553r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p553ok : Zw true (W goal) 5 s553.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c553r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s554 : List Sig := [w1,w23,w3,w4,w5,w26]
def c554r := [p1,p41]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p554ok : Zw true (W goal) 5 s554.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c554r.map (ZR true cuts)) (known := [s148])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p148ok
  · decide +kernel
def s555 : List Sig := [w27,w1,w23,w3,w4,w5]
def c555r := [p1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p555ok : Zw true (W goal) 5 s555.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c555r.map (ZR true cuts)) (known := [s149,s384])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p149ok
    · exact p384ok
  · decide +kernel
def s556 : List Sig := [w1,w23,w2,w3,w4,w5]
def c556r := [p12,p1,p2,p4,p32,p5,p16,p6,p84,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p556ok : Zw true (W goal) 6 s556.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c556r.map (ZR true cuts)) (known := [s30,s36,s150,s385,s388,s553,s554,s555])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p30ok
    · exact p36ok
    · exact p150ok
    · exact p385ok
    · exact p388ok
    · exact p553ok
    · exact p554ok
    · exact p555ok
  · decide +kernel
def s557 : List Sig := [w11,w1,w23,w2,w3,w4,w5]
def c557r := [p12,p2,p4,p32,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p557ok : Zw true (W goal) 6 s557.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c557r.map (ZR true cuts)) (known := [s30,s81,s151,s279,s482])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p30ok
    · exact p81ok
    · exact p151ok
    · exact p279ok
    · exact p482ok
  · decide +kernel
def s558 : List Sig := [w28,w11,w1,w2,w3,w4,w5]
def c558r := [p12,p3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p558ok : Zw true (W goal) 6 s558.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c558r.map (ZR true cuts)) (known := [s20,s30,s483])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p20ok
    · exact p30ok
    · exact p483ok
  · decide +kernel
def s559 : List Sig := [w161,w1,w2,w3,w4,w5]
def c559r := [p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p559ok : Zw true (W goal) 5 s559.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c559r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s560 : List Sig := [w1,w2,w93,w4,w5,w47]
def c560r := [p44,p132,p146]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p560ok : Zw true (W goal) 5 s560.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c560r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s561 : List Sig := [w164,w1,w2,w4,w5,w47]
def c561r := [p132,p146]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p561ok : Zw true (W goal) 5 s561.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c561r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s562 : List Sig := [w14,w1,w2,w3,w4,w47]
def c562r := [p44,p2,p145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p562ok : Zw true (W goal) 5 s562.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c562r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s563 : List Sig := [w1,w2,w3,w4,w5,w47]
def c563r := [p104,p0,p31,p2,p21,p143,p23,p16,p6,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p563ok : Zw true (W goal) 6 s563.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c563r.map (ZR true cuts)) (known := [s82,s153,s234,s280,s388,s559,s560,s561,s562])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p82ok
    · exact p153ok
    · exact p234ok
    · exact p280ok
    · exact p388ok
    · exact p559ok
    · exact p560ok
    · exact p561ok
    · exact p562ok
  · decide +kernel
def s564 : List Sig := [w11,w173,w1,w3,w4]
def c564r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p564ok : Zw true (W goal) 4 s564.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c564r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s565 : List Sig := [w11,w1,w56,w3,w4,w47]
def c565r := [p104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p565ok : Zw true (W goal) 5 s565.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c565r.map (ZR true cuts)) (known := [s511,s564])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p511ok
    · exact p564ok
  · decide +kernel
def s566 : List Sig := [w27,w11,w1,w3,w4,w47]
def c566r := [p0,p11,p2,p145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p566ok : Zw true (W goal) 5 s566.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c566r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s567 : List Sig := [w11,w1,w2,w3,w4,w5,w47]
def c567r := [p0,p11,p2,p21,p23,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p567ok : Zw true (W goal) 6 s567.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c567r.map (ZR true cuts)) (known := [s562,s565,s566])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p562ok
    · exact p565ok
    · exact p566ok
  · decide +kernel
def s568 : List Sig := [w1,w64,w2,w3,w4,w5]
def c568r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p568ok : Zw true (W goal) 5 s568.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c568r.map (ZR true cuts)) (known := [s154])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p154ok
  · decide +kernel
def s569 : List Sig := [w14,w1,w77,w3,w4,w5]
def c569r := [p104,p2,p145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p569ok : Zw true (W goal) 5 s569.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c569r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s570 : List Sig := [w14,w173,w1,w3,w4]
def c570r := [p134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p570ok : Zw true (W goal) 4 s570.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c570r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s571 : List Sig := [w14,w1,w72,w3,w4]
def c571r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p571ok : Zw true (W goal) 4 s571.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c571r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s572 : List Sig := [w14,w66,w1,w3,w4]
def c572r := [p104,p0,p31,p145,p134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p572ok : Zw true (W goal) 5 s572.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c572r.map (ZR true cuts)) (known := [s155,s281,s570,s571])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p155ok
    · exact p281ok
    · exact p570ok
    · exact p571ok
  · decide +kernel
def s573 : List Sig := [w14,w1,w2,w3,w4,w5]
def c573r := [p104,p0,p44,p31,p122,p21,p143,p16,p6,p40,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p573ok : Zw true (W goal) 6 s573.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c573r.map (ZR true cuts)) (known := [s32,s83,s156,s235,s282,s386,s562,s568,s569,s572])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p32ok
    · exact p83ok
    · exact p156ok
    · exact p235ok
    · exact p282ok
    · exact p386ok
    · exact p562ok
    · exact p568ok
    · exact p569ok
    · exact p572ok
  · decide +kernel
def s574 : List Sig := [w14,w11,w1,w98,w4]
def c574r := [p74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p574ok : Zw true (W goal) 4 s574.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c574r.map (ZR true cuts)) (known := [s518])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p518ok
  · decide +kernel
def s575 : List Sig := [w14,w11,w1,w3,w4,w26]
def c575r := [p2,p145,p74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p575ok : Zw true (W goal) 5 s575.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c575r.map (ZR true cuts)) (known := [s574])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p574ok
  · decide +kernel
def s576 : List Sig := [w14,w11,w66,w1,w3,w4]
def c576r := [p74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p576ok : Zw true (W goal) 5 s576.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c576r.map (ZR true cuts)) (known := [s564])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p564ok
  · decide +kernel
def s577 : List Sig := [w14,w11,w1,w2,w3,w4,w5]
def c577r := [p0,p122]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p577ok : Zw true (W goal) 6 s577.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c577r.map (ZR true cuts)) (known := [s562,s575,s576])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p562ok
    · exact p575ok
    · exact p576ok
  · decide +kernel
def s578 : List Sig := [w11,w1,w67,w3,w4,w5]
def c578r := [p120,p33,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p578ok : Zw true (W goal) 5 s578.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c578r.map (ZR true cuts)) (known := [s267])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p267ok
  · decide +kernel
def s579 : List Sig := [w11,w1,w174,w4,w5]
def c579r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p579ok : Zw true (W goal) 4 s579.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c579r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s580 : List Sig := [w11,w97,w1,w4,w5]
def c580r := [p31,p140,p33,p156]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p580ok : Zw true (W goal) 5 s580.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c580r.map (ZR true cuts)) (known := [s283,s579])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p283ok
    · exact p579ok
  · decide +kernel
def s581 : List Sig := [w11,w1,w56,w3,w4,w5]
def c581r := [p104,p31,p2,p122,p143,p23,p33,p34,p8,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p581ok : Zw true (W goal) 6 s581.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c581r.map (ZR true cuts)) (known := [s158,s284,s391,s514,s565,s578,s580])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p158ok
    · exact p284ok
    · exact p391ok
    · exact p514ok
    · exact p565ok
    · exact p578ok
    · exact p580ok
  · decide +kernel
def s582 : List Sig := [w11,w70,w1,w3,w4,w5]
def c582r := [p53,p33,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p582ok : Zw true (W goal) 5 s582.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c582r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s583 : List Sig := [w11,w1,w175,w4,w5]
def c583r := [p85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p583ok : Zw true (W goal) 4 s583.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c583r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s584 : List Sig := [w11,w1,w98,w4,w5]
def c584r := [p104,p132,p33,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p584ok : Zw true (W goal) 5 s584.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c584r.map (ZR true cuts)) (known := [s285,s524,s574,s583])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p285ok
    · exact p524ok
    · exact p574ok
    · exact p583ok
  · decide +kernel
def s585 : List Sig := [w11,w1,w3,w4,w5,w26]
def c585r := [p0,p11,p1,p2,p21,p143,p23,p66,p33,p34,p8,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p585ok : Zw true (W goal) 6 s585.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c585r.map (ZR true cuts)) (known := [s33,s160,s286,s554,s575,s582,s584])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p33ok
    · exact p160ok
    · exact p286ok
    · exact p554ok
    · exact p575ok
    · exact p582ok
    · exact p584ok
  · decide +kernel
def s586 : List Sig := [w27,w11,w1,w3,w4,w5]
def c586r := [p0,p11,p1,p2,p122,p21,p143,p33,p68,p34,p8,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p586ok : Zw true (W goal) 6 s586.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c586r.map (ZR true cuts)) (known := [s34,s64,s161,s236,s287,s392,s555,s566])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p34ok
    · exact p64ok
    · exact p161ok
    · exact p236ok
    · exact p287ok
    · exact p392ok
    · exact p555ok
    · exact p566ok
  · decide +kernel
def s587 : List Sig := [w11,w1,w72,w3,w4,w5]
def c587r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p587ok : Zw true (W goal) 5 s587.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c587r.map (ZR true cuts)) (known := [s571])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p571ok
  · decide +kernel
def s588 : List Sig := [w11,w66,w1,w3,w4,w5]
def c588r := [p104,p31,p2,p122,p21,p23,p33,p34,p8,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p588ok : Zw true (W goal) 6 s588.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c588r.map (ZR true cuts)) (known := [s162,s288,s572,s576,s587])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p162ok
    · exact p288ok
    · exact p572ok
    · exact p576ok
    · exact p587ok
  · decide +kernel
def s589 : List Sig := [w11,w1,w2,w3,w4,w5]
def c589r := [p0,p11,p12,p1,p2,p16,p6,p34,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p589ok : Zw true (W goal) 7 s589.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c589r.map (ZR true cuts)) (known := [s5,s35,s84,s85,s163,s237,s289,s394,s457,s473,s484,s556,s557,s558,s563,s567,s573,s577,s581,s585,s586,s588])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p5ok
    · exact p35ok
    · exact p84ok
    · exact p85ok
    · exact p163ok
    · exact p237ok
    · exact p289ok
    · exact p394ok
    · exact p457ok
    · exact p473ok
    · exact p484ok
    · exact p556ok
    · exact p557ok
    · exact p558ok
    · exact p563ok
    · exact p567ok
    · exact p573ok
    · exact p577ok
    · exact p581ok
    · exact p585ok
    · exact p586ok
    · exact p588ok
  · decide +kernel
def s590 : List Sig := [w1,w2,w67,w176,w4,w5]
def c590r := [p61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p590ok : Zw true (W goal) 5 s590.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c590r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s591 : List Sig := [w177,w1,w2,w3,w4,w5]
def c591r := [p120,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p591ok : Zw true (W goal) 5 s591.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c591r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s592 : List Sig := [w37,w2,w67,w4,w5]
def c592r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p592ok : Zw true (W goal) 4 s592.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c592r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s593 : List Sig := [w178,w1,w2,w4,w5]
def c593r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p593ok : Zw true (W goal) 4 s593.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c593r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s594 : List Sig := [w1,w2,w67,w4,w13,w5]
def c594r := [p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p594ok : Zw true (W goal) 5 s594.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c594r.map (ZR true cuts)) (known := [s592,s593])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p592ok
    · exact p593ok
  · decide +kernel
def s595 : List Sig := [w1,w2,w67,w3,w4,w15]
def c595r := [p120,p42,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p595ok : Zw true (W goal) 5 s595.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c595r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s596 : List Sig := [w1,w2,w67,w3,w4,w5]
def c596r := [p10,p0,p1,p2,p120,p4,p20,p32,p59,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p596ok : Zw true (W goal) 6 s596.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c596r.map (ZR true cuts)) (known := [s164,s293,s578,s590,s591,s594,s595])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p164ok
    · exact p293ok
    · exact p578ok
    · exact p590ok
    · exact p591ok
    · exact p594ok
    · exact p595ok
  · decide +kernel
def s597 : List Sig := [w179,w1,w2,w4,w5]
def c597r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p597ok : Zw true (W goal) 4 s597.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c597r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s598 : List Sig := [w1,w174,w2,w4,w15]
def c598r := [p86]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p598ok : Zw true (W goal) 4 s598.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c598r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s599 : List Sig := [w1,w174,w2,w4,w5]
def c599r := [p86,p25,p26,p61,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p599ok : Zw true (W goal) 5 s599.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c599r.map (ZR true cuts)) (known := [s579,s597,s598])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p579ok
    · exact p597ok
    · exact p598ok
  · decide +kernel
def s600 : List Sig := [w180,w1,w2,w15]
def c600r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p600ok : Zw true (W goal) 3 s600.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c600r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s601 : List Sig := [w180,w1,w2,w4,w5]
def c601r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p601ok : Zw true (W goal) 4 s601.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c601r.map (ZR true cuts)) (known := [s600])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p600ok
  · decide +kernel
def s602 : List Sig := [w14,w1,w181,w15]
def c602r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p602ok : Zw true (W goal) 3 s602.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c602r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s603 : List Sig := [w1,w2,w181,w15]
def c603r := [p86,p36]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p603ok : Zw true (W goal) 4 s603.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c603r.map (ZR true cuts)) (known := [s600,s602])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p600ok
    · exact p602ok
  · decide +kernel
def s604 : List Sig := [w1,w2,w4,w181,w5]
def c604r := [p86,p37,p140,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p604ok : Zw true (W goal) 5 s604.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c604r.map (ZR true cuts)) (known := [s601,s603])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p601ok
    · exact p603ok
  · decide +kernel
def s605 : List Sig := [w14,w97,w1,w4,w15]
def c605r := [p63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p605ok : Zw true (W goal) 4 s605.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c605r.map (ZR true cuts)) (known := [s602])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p602ok
  · decide +kernel
def s606 : List Sig := [w97,w1,w2,w4,w15]
def c606r := [p0,p1,p140,p42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p606ok : Zw true (W goal) 5 s606.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c606r.map (ZR true cuts)) (known := [s290,s598,s603,s605])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p290ok
    · exact p598ok
    · exact p603ok
    · exact p605ok
  · decide +kernel
def s607 : List Sig := [w97,w1,w2,w4,w5]
def c607r := [p0,p1,p140,p16,p87,p156]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p607ok : Zw true (W goal) 6 s607.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c607r.map (ZR true cuts)) (known := [s291,s355,s580,s599,s604,s606])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p291ok
    · exact p355ok
    · exact p580ok
    · exact p599ok
    · exact p604ok
    · exact p606ok
  · decide +kernel
def s608 : List Sig := [w157,w1,w2,w3,w4,w5]
def c608r := [p2,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p608ok : Zw true (W goal) 5 s608.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c608r.map (ZR true cuts)) (known := [s512])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p512ok
  · decide +kernel
def s609 : List Sig := [w14,w1,w3,w4,w62,w5]
def c609r := [p104,p63,p31,p2,p145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p609ok : Zw true (W goal) 5 s609.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c609r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s610 : List Sig := [w1,w2,w4,w62,w158,w5]
def c610r := [p37,p67,p142,p140]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p610ok : Zw true (W goal) 5 s610.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c610r.map (ZR true cuts)) (known := [s513])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p513ok
  · decide +kernel
def s611 : List Sig := [w1,w2,w3,w4,w62,w5]
def c611r := [p10,p0,p1,p2,p122,p143,p23,p16,p6,p40,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p611ok : Zw true (W goal) 6 s611.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c611r.map (ZR true cuts)) (known := [s169,s292,s293,s396,s514,s608,s609,s610])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p169ok
    · exact p292ok
    · exact p293ok
    · exact p396ok
    · exact p514ok
    · exact p608ok
    · exact p609ok
    · exact p610ok
  · decide +kernel
def s612 : List Sig := [w37,w1,w56,w2,w4,w5]
def c612r := [p24,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p612ok : Zw true (W goal) 5 s612.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c612r.map (ZR true cuts)) (known := [s398,s592,s593])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p398ok
    · exact p592ok
    · exact p593ok
  · decide +kernel
def s613 : List Sig := [w182,w1,w2,w4,w5]
def c613r := [p86,p37,p140]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p613ok : Zw true (W goal) 5 s613.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c613r.map (ZR true cuts)) (known := [s593])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p593ok
  · decide +kernel
def s614 : List Sig := [w1,w56,w2,w4,w13,w5]
def c614r := [p37,p2,p122,p143,p23,p6,p87,p38,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p614ok : Zw true (W goal) 6 s614.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c614r.map (ZR true cuts)) (known := [s399,s594,s612,s613])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p399ok
    · exact p594ok
    · exact p612ok
    · exact p613ok
  · decide +kernel
def s615 : List Sig := [w50,w1,w56,w2,w3,w4]
def c615r := [p50,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p615ok : Zw true (W goal) 5 s615.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c615r.map (ZR true cuts)) (known := [s171])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p171ok
  · decide +kernel
def s616 : List Sig := [w14,w1,w56,w3,w4,w15]
def c616r := [p63,p2,p145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p616ok : Zw true (W goal) 5 s616.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c616r.map (ZR true cuts)) (known := [s605])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p605ok
  · decide +kernel
def s617 : List Sig := [w1,w56,w2,w3,w4,w15]
def c617r := [p10,p0,p1,p2,p122,p143,p23,p121,p42,p43,p8,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p617ok : Zw true (W goal) 6 s617.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c617r.map (ZR true cuts)) (known := [s172,s294,s295,s595,s606,s615,s616])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p172ok
    · exact p294ok
    · exact p295ok
    · exact p595ok
    · exact p606ok
    · exact p615ok
    · exact p616ok
  · decide +kernel
def s618 : List Sig := [w1,w56,w2,w3,w4,w5]
def c618r := [p10,p0,p1,p2,p122,p16,p6,p87,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p618ok : Zw true (W goal) 7 s618.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c618r.map (ZR true cuts)) (known := [s173,s296,s356,s401,s581,s596,s607,s611,s614,s617])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p173ok
    · exact p296ok
    · exact p356ok
    · exact p401ok
    · exact p581ok
    · exact p596ok
    · exact p607ok
    · exact p611ok
    · exact p614ok
    · exact p617ok
  · decide +kernel
def s619 : List Sig := [w183,w70,w1,w2,w4,w5]
def c619r := [p16,p18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p619ok : Zw true (W goal) 5 s619.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c619r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s620 : List Sig := [w1,w2,w3,w4,w184,w5]
def c620r := [p53,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p620ok : Zw true (W goal) 5 s620.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c620r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s621 : List Sig := [w185,w1,w2,w4,w5]
def c621r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p621ok : Zw true (W goal) 4 s621.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c621r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s622 : List Sig := [w37,w70,w2,w4,w5]
def c622r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p622ok : Zw true (W goal) 4 s622.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c622r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s623 : List Sig := [w70,w1,w2,w4,w13,w5]
def c623r := [p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p623ok : Zw true (W goal) 5 s623.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c623r.map (ZR true cuts)) (known := [s621,s622])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p621ok
    · exact p622ok
  · decide +kernel
def s624 : List Sig := [w70,w1,w2,w3,w4,w15]
def c624r := [p53,p42,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p624ok : Zw true (W goal) 5 s624.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c624r.map (ZR true cuts)) (known := [s299])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p299ok
  · decide +kernel
def s625 : List Sig := [w70,w1,w2,w3,w4,w5]
def c625r := [p0,p11,p1,p2,p3,p58,p53,p5,p22,p16,p6,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p625ok : Zw true (W goal) 6 s625.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c625r.map (ZR true cuts)) (known := [s174,s302,s582,s619,s620,s623,s624])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p174ok
    · exact p302ok
    · exact p582ok
    · exact p619ok
    · exact p620ok
    · exact p623ok
    · exact p624ok
  · decide +kernel
def s626 : List Sig := [w37,w1,w2,w4,w5,w26]
def c626r := [p24,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p626ok : Zw true (W goal) 5 s626.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c626r.map (ZR true cuts)) (known := [s87,s621,s622])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p87ok
    · exact p621ok
    · exact p622ok
  · decide +kernel
def s627 : List Sig := [w1,w2,w4,w186,w5]
def c627r := [p85,p132,p38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p627ok : Zw true (W goal) 5 s627.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c627r.map (ZR true cuts)) (known := [s621])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p621ok
  · decide +kernel
def s628 : List Sig := [w1,w2,w4,w13,w5,w26]
def c628r := [p37,p2,p21,p143,p23,p6,p92,p38,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p628ok : Zw true (W goal) 6 s628.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c628r.map (ZR true cuts)) (known := [s88,s623,s626,s627])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p88ok
    · exact p623ok
    · exact p626ok
    · exact p627ok
  · decide +kernel
def s629 : List Sig := [w187,w1,w2,w4,w5]
def c629r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p629ok : Zw true (W goal) 4 s629.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c629r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s630 : List Sig := [w1,w2,w175,w4,w15]
def c630r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p630ok : Zw true (W goal) 4 s630.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c630r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s631 : List Sig := [w1,w2,w175,w4,w5]
def c631r := [p10,p85,p16,p30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p631ok : Zw true (W goal) 5 s631.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c631r.map (ZR true cuts)) (known := [s583,s629,s630])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p583ok
    · exact p629ok
    · exact p630ok
  · decide +kernel
def s632 : List Sig := [w163,w1,w2,w4,w5]
def c632r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p632ok : Zw true (W goal) 4 s632.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c632r.map (ZR true cuts)) (known := [s523])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p523ok
  · decide +kernel
def s633 : List Sig := [w1,w2,w4,w160,w5]
def c633r := [p85,p132,p16,p38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p633ok : Zw true (W goal) 5 s633.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c633r.map (ZR true cuts)) (known := [s524,s632])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p524ok
    · exact p632ok
  · decide +kernel
def s634 : List Sig := [w1,w2,w98,w4,w15]
def c634r := [p157,p132,p42,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p634ok : Zw true (W goal) 5 s634.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c634r.map (ZR true cuts)) (known := [s297,s630])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p297ok
    · exact p630ok
  · decide +kernel
def s635 : List Sig := [w1,w2,w98,w4,w5]
def c635r := [p10,p157,p132,p16,p92,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p635ok : Zw true (W goal) 6 s635.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c635r.map (ZR true cuts)) (known := [s298,s358,s584,s631,s633,s634])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p298ok
    · exact p358ok
    · exact p584ok
    · exact p631ok
    · exact p633ok
    · exact p634ok
  · decide +kernel
def s636 : List Sig := [w173,w1,w3,w4,w15]
def c636r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p636ok : Zw true (W goal) 4 s636.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c636r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s637 : List Sig := [w25,w1,w77,w3,w15]
def c637r := [p104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p637ok : Zw true (W goal) 4 s637.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c637r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s638 : List Sig := [w1,w77,w3,w4,w26,w15]
def c638r := [p10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p638ok : Zw true (W goal) 5 s638.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c638r.map (ZR true cuts)) (known := [s636,s637])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p636ok
    · exact p637ok
  · decide +kernel
def s639 : List Sig := [w1,w188,w2,w3,w15]
def c639r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p639ok : Zw true (W goal) 4 s639.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c639r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s640 : List Sig := [w189,w25,w1,w2,w15]
def c640r := [p146]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p640ok : Zw true (W goal) 4 s640.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c640r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s641 : List Sig := [w25,w1,w2,w3,w15]
def c641r := [p104,p44,p31,p2,p21,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p641ok : Zw true (W goal) 5 s641.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c641r.map (ZR true cuts)) (known := [s89,s179,s299,s637,s639,s640])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p89ok
    · exact p179ok
    · exact p299ok
    · exact p637ok
    · exact p639ok
    · exact p640ok
  · decide +kernel
def s642 : List Sig := [w1,w2,w3,w4,w26,w15]
def c642r := [p10,p44,p1,p2,p21,p143,p23,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p642ok : Zw true (W goal) 6 s642.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c642r.map (ZR true cuts)) (known := [s90,s180,s300,s624,s634,s638,s641])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p90ok
    · exact p180ok
    · exact p300ok
    · exact p624ok
    · exact p634ok
    · exact p638ok
    · exact p641ok
  · decide +kernel
def s643 : List Sig := [w1,w188,w2,w3,w4,w5]
def c643r := [p2,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p643ok : Zw true (W goal) 5 s643.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c643r.map (ZR true cuts)) (known := [s639])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p639ok
  · decide +kernel
def s644 : List Sig := [w189,w25,w1,w2,w4,w5]
def c644r := [p132,p146,p38,p70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p644ok : Zw true (W goal) 5 s644.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c644r.map (ZR true cuts)) (known := [s640])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p640ok
  · decide +kernel
def s645 : List Sig := [w14,w25,w1,w2,w3,w4]
def c645r := [p44,p2,p145,p40,p74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p645ok : Zw true (W goal) 5 s645.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c645r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s646 : List Sig := [w25,w1,w2,w3,w4,w5]
def c646r := [p104,p0,p11,p31,p2,p21,p143,p23,p16,p6,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p646ok : Zw true (W goal) 6 s646.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c646r.map (ZR true cuts)) (known := [s91,s181,s301,s302,s641,s643,s644,s645])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p91ok
    · exact p181ok
    · exact p301ok
    · exact p302ok
    · exact p641ok
    · exact p643ok
    · exact p644ok
    · exact p645ok
  · decide +kernel
def s647 : List Sig := [w1,w2,w3,w4,w5,w26]
def c647r := [p10,p0,p11,p1,p2,p21,p16,p6,p92,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p647ok : Zw true (W goal) 7 s647.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c647r.map (ZR true cuts)) (known := [s92,s182,s303,s359,s585,s625,s628,s635,s642,s646])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p92ok
    · exact p182ok
    · exact p303ok
    · exact p359ok
    · exact p585ok
    · exact p625ok
    · exact p628ok
    · exact p635ok
    · exact p642ok
    · exact p646ok
  · decide +kernel
def s648 : List Sig := [w27,w190,w1,w3,w4]
def c648r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p648ok : Zw true (W goal) 4 s648.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c648r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s649 : List Sig := [w27,w37,w72,w4]
def c649r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p649ok : Zw true (W goal) 3 s649.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c649r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s650 : List Sig := [w27,w1,w72,w4,w13]
def c650r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p650ok : Zw true (W goal) 4 s650.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c650r.map (ZR true cuts)) (known := [s649])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p649ok
  · decide +kernel
def s651 : List Sig := [w27,w1,w72,w3,w4]
def c651r := [p10,p0,p1,p68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p651ok : Zw true (W goal) 5 s651.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c651r.map (ZR true cuts)) (known := [s183,s305,s571,s648,s650])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p183ok
    · exact p305ok
    · exact p571ok
    · exact p648ok
    · exact p650ok
  · decide +kernel
def s652 : List Sig := [w27,w73,w1,w3,w4]
def c652r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p652ok : Zw true (W goal) 4 s652.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c652r.map (ZR true cuts)) (known := [s184])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p184ok
  · decide +kernel
def s653 : List Sig := [w27,w37,w1,w74]
def c653r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p653ok : Zw true (W goal) 3 s653.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c653r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s654 : List Sig := [w27,w1,w74,w13]
def c654r := [p36,p145,p93]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p654ok : Zw true (W goal) 4 s654.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c654r.map (ZR true cuts)) (known := [s653])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p653ok
  · decide +kernel
def s655 : List Sig := [w27,w1,w3,w4,w74]
def c655r := [p10,p0,p1,p145,p68,p93]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p655ok : Zw true (W goal) 5 s655.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c655r.map (ZR true cuts)) (known := [s185,s304,s305,s652,s654])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p185ok
    · exact p304ok
    · exact p305ok
    · exact p652ok
    · exact p654ok
  · decide +kernel
def s656 : List Sig := [w27,w66,w37,w1,w4]
def c656r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p656ok : Zw true (W goal) 4 s656.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c656r.map (ZR true cuts)) (known := [s649,s653])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p649ok
    · exact p653ok
  · decide +kernel
def s657 : List Sig := [w27,w66,w1,w4,w13]
def c657r := [p36,p37,p145,p94]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p657ok : Zw true (W goal) 5 s657.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c657r.map (ZR true cuts)) (known := [s650,s654,s656])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p650ok
    · exact p654ok
    · exact p656ok
  · decide +kernel
def s658 : List Sig := [w27,w66,w1,w3,w4]
def c658r := [p10,p0,p1,p145,p68,p94]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p658ok : Zw true (W goal) 6 s658.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c658r.map (ZR true cuts)) (known := [s187,s306,s361,s572,s651,s655,s657])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p187ok
    · exact p306ok
    · exact p361ok
    · exact p572ok
    · exact p651ok
    · exact p655ok
    · exact p657ok
  · decide +kernel
def s659 : List Sig := [w27,w37,w1,w2,w4,w5]
def c659r := [p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p659ok : Zw true (W goal) 5 s659.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c659r.map (ZR true cuts)) (known := [s65,s93,s403,s656])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p65ok
    · exact p93ok
    · exact p403ok
    · exact p656ok
  · decide +kernel
def s660 : List Sig := [w27,w1,w2,w4,w13,w5]
def c660r := [p36,p37,p2,p122,p21,p143,p6,p89,p38,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p660ok : Zw true (W goal) 6 s660.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c660r.map (ZR true cuts)) (known := [s66,s94,s404,s657,s659])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p66ok
    · exact p94ok
    · exact p404ok
    · exact p657ok
    · exact p659ok
  · decide +kernel
def s661 : List Sig := [w27,w1,w191,w2,w4,w5]
def c661r := [p10,p158,p71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p661ok : Zw true (W goal) 5 s661.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c661r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s662 : List Sig := [w27,w39,w1,w2,w4,w5]
def c662r := [p10,p144,p67,p2,p122,p21,p143,p16,p68,p89,p70,p71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p662ok : Zw true (W goal) 6 s662.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c662r.map (ZR true cuts)) (known := [s67,s95,s405,s661])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p67ok
    · exact p95ok
    · exact p405ok
    · exact p661ok
  · decide +kernel
def s663 : List Sig := [w27,w50,w1,w2,w3,w4]
def c663r := [p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p663ok : Zw true (W goal) 5 s663.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c663r.map (ZR true cuts)) (known := [s97,s189])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p97ok
    · exact p189ok
  · decide +kernel
def s664 : List Sig := [w27,w1,w77,w3,w4,w15]
def c664r := [p10,p0,p2,p145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p664ok : Zw true (W goal) 5 s664.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c664r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s665 : List Sig := [w27,w1,w2,w3,w4,w15]
def c665r := [p10,p0,p1,p2,p122,p21,p143,p42,p68,p43,p8,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p665ok : Zw true (W goal) 6 s665.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c665r.map (ZR true cuts)) (known := [s68,s98,s190,s238,s307,s308,s663,s664])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p68ok
    · exact p98ok
    · exact p190ok
    · exact p238ok
    · exact p307ok
    · exact p308ok
    · exact p663ok
    · exact p664ok
  · decide +kernel
def s666 : List Sig := [w27,w1,w2,w3,w4,w5]
def c666r := [p10,p0,p11,p1,p2,p143,p16,p6,p89,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p666ok : Zw true (W goal) 7 s666.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c666r.map (ZR true cuts)) (known := [s69,s99,s191,s239,s309,s362,s407,s573,s586,s658,s660,s662,s665])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p69ok
    · exact p99ok
    · exact p191ok
    · exact p239ok
    · exact p309ok
    · exact p362ok
    · exact p407ok
    · exact p573ok
    · exact p586ok
    · exact p658ok
    · exact p660ok
    · exact p662ok
    · exact p665ok
  · decide +kernel
def s667 : List Sig := [w190,w1,w2,w3,w4,w5]
def c667r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p667ok : Zw true (W goal) 5 s667.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c667r.map (ZR true cuts)) (known := [s648])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p648ok
  · decide +kernel
def s668 : List Sig := [w37,w72,w2,w4,w5]
def c668r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p668ok : Zw true (W goal) 4 s668.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c668r.map (ZR true cuts)) (known := [s649])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p649ok
  · decide +kernel
def s669 : List Sig := [w1,w72,w2,w4,w13,w5]
def c669r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p669ok : Zw true (W goal) 5 s669.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c669r.map (ZR true cuts)) (known := [s650,s668])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p650ok
    · exact p668ok
  · decide +kernel
def s670 : List Sig := [w1,w72,w2,w3,w4,w15]
def c670r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p670ok : Zw true (W goal) 5 s670.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c670r.map (ZR true cuts)) (known := [s571])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p571ok
  · decide +kernel
def s671 : List Sig := [w1,w72,w2,w3,w4,w5]
def c671r := [p10,p1,p2,p3,p20,p59,p5,p16,p6,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p671ok : Zw true (W goal) 6 s671.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c671r.map (ZR true cuts)) (known := [s192,s311,s587,s651,s667,s669,s670])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p192ok
    · exact p311ok
    · exact p587ok
    · exact p651ok
    · exact p667ok
    · exact p669ok
    · exact p670ok
  · decide +kernel
def s672 : List Sig := [w73,w1,w2,w3,w4,w5]
def c672r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p672ok : Zw true (W goal) 5 s672.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c672r.map (ZR true cuts)) (known := [s193,s652])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p193ok
    · exact p652ok
  · decide +kernel
def s673 : List Sig := [w37,w1,w2,w74,w5]
def c673r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p673ok : Zw true (W goal) 4 s673.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c673r.map (ZR true cuts)) (known := [s653])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p653ok
  · decide +kernel
def s674 : List Sig := [w1,w2,w74,w13,w5]
def c674r := [p37,p23,p95,p38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p674ok : Zw true (W goal) 5 s674.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c674r.map (ZR true cuts)) (known := [s654,s673])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p654ok
    · exact p673ok
  · decide +kernel
def s675 : List Sig := [w1,w2,w3,w4,w74,w5]
def c675r := [p10,p1,p2,p122,p21,p23,p16,p6,p95,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p675ok : Zw true (W goal) 6 s675.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c675r.map (ZR true cuts)) (known := [s194,s310,s311,s655,s672,s674])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p194ok
    · exact p310ok
    · exact p311ok
    · exact p655ok
    · exact p672ok
    · exact p674ok
  · decide +kernel
def s676 : List Sig := [w66,w37,w1,w2,w4,w5]
def c676r := [p15,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p676ok : Zw true (W goal) 5 s676.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c676r.map (ZR true cuts)) (known := [s656,s668,s673])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p656ok
    · exact p668ok
    · exact p673ok
  · decide +kernel
def s677 : List Sig := [w66,w1,w2,w4,w13,w5]
def c677r := [p37,p2,p122,p21,p23,p6,p90,p38,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p677ok : Zw true (W goal) 6 s677.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c677r.map (ZR true cuts)) (known := [s657,s669,s674,s676])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p657ok
    · exact p669ok
    · exact p674ok
    · exact p676ok
  · decide +kernel
def s678 : List Sig := [w14,w66,w1,w3,w4,w15]
def c678r := [p63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p678ok : Zw true (W goal) 5 s678.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c678r.map (ZR true cuts)) (known := [s636])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p636ok
  · decide +kernel
def s679 : List Sig := [w66,w1,w2,w3,w4,w15]
def c679r := [p10,p1,p2,p122,p21,p23,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p679ok : Zw true (W goal) 6 s679.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c679r.map (ZR true cuts)) (known := [s196,s312,s572,s670,s678])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p196ok
    · exact p312ok
    · exact p572ok
    · exact p670ok
    · exact p678ok
  · decide +kernel
def s680 : List Sig := [w66,w1,w2,w3,w4,w5]
def c680r := [p10,p1,p2,p23,p16,p6,p90,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p680ok : Zw true (W goal) 7 s680.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c680r.map (ZR true cuts)) (known := [s197,s313,s364,s588,s658,s671,s675,s677,s679])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p197ok
    · exact p313ok
    · exact p364ok
    · exact p588ok
    · exact p658ok
    · exact p671ok
    · exact p675ok
    · exact p677ok
    · exact p679ok
  · decide +kernel
def s681 : List Sig := [w37,w1,w2,w4,w5]
def c681r := [p12,p24,p14,p15,p6,p39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p681ok : Zw true (W goal) 6 s681.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c681r.map (ZR true cuts)) (known := [s100,s419,s612,s626,s659,s676])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p100ok
    · exact p419ok
    · exact p612ok
    · exact p626ok
    · exact p659ok
    · exact p676ok
  · decide +kernel
def s682 : List Sig := [w1,w2,w4,w13,w5]
def c682r := [p12,p2,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p682ok : Zw true (W goal) 7 s682.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c682r.map (ZR true cuts)) (known := [s7,s101,s420,s446,s614,s628,s660,s677,s681])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p7ok
    · exact p101ok
    · exact p420ok
    · exact p446ok
    · exact p614ok
    · exact p628ok
    · exact p660ok
    · exact p677ok
    · exact p681ok
  · decide +kernel
def s683 : List Sig := [w1,w191,w2,w4,w5]
def c683r := [p10,p56,p11,p12,p14,p15,p16,p71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p683ok : Zw true (W goal) 6 s683.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c683r.map (ZR true cuts)) (known := [s661])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p661ok
  · decide +kernel
def s684 : List Sig := [w39,w1,w2,w4,w5]
def c684r := [p10,p56,p11,p12,p2,p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p684ok : Zw true (W goal) 7 s684.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c684r.map (ZR true cuts)) (known := [s102,s226,s421,s662,s683])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p102ok
    · exact p226ok
    · exact p421ok
    · exact p662ok
    · exact p683ok
  · decide +kernel
def s685 : List Sig := [w39,w1,w2,w3,w4,w5]
def c685r := [p10,p56,p11,p1,p2,p16,p6,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p685ok : Zw true (W goal) 7 s685.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c685r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s686 : List Sig := [w192,w1,w2,w3,w4,w5]
def c686r := [p14,p114]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p686ok : Zw true (W goal) 5 s686.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c686r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s687 : List Sig := [w1,w2,w3,w169,w4,w15]
def c687r := [p14,p114,p42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p687ok : Zw true (W goal) 5 s687.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c687r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s688 : List Sig := [w1,w2,w3,w169,w4,w5]
def c688r := [p0,p1,p2,p14,p20,p128,p59,p16,p6,p78,p80,p8,p159]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p688ok : Zw true (W goal) 6 s688.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c688r.map (ZR true cuts)) (known := [s315,s544,s686,s687])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p315ok
    · exact p544ok
    · exact p686ok
    · exact p687ok
  · decide +kernel
def s689 : List Sig := [w170,w1,w2,w3,w4,w5]
def c689r := [p2,p97]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p689ok : Zw true (W goal) 5 s689.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c689r.map (ZR true cuts)) (known := [s545])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p545ok
  · decide +kernel
def s690 : List Sig := [w1,w2,w3,w4,w102,w5]
def c690r := [p0,p115,p1,p2,p150,p151,p152,p16,p43,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p690ok : Zw true (W goal) 6 s690.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c690r.map (ZR true cuts)) (known := [s314,s315,s546,s689])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p314ok
    · exact p315ok
    · exact p546ok
    · exact p689ok
  · decide +kernel
def s691 : List Sig := [w1,w2,w95,w3,w4,w15]
def c691r := [p0,p1,p2,p150,p151,p152,p42,p6,p43,p160,p40,p159,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p691ok : Zw true (W goal) 6 s691.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c691r.map (ZR true cuts)) (known := [s316,s687])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p316ok
    · exact p687ok
  · decide +kernel
def s692 : List Sig := [w1,w2,w95,w3,w4,w5]
def c692r := [p0,p24,p1,p2,p150,p16,p6,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p692ok : Zw true (W goal) 7 s692.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c692r.map (ZR true cuts)) (known := [s317,s547,s688,s690,s691])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p317ok
    · exact p547ok
    · exact p688ok
    · exact p690ok
    · exact p691ok
  · decide +kernel
def s693 : List Sig := [w193,w1,w2,w3,w4,w5]
def c693r := [p14,p153,p154]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p693ok : Zw true (W goal) 5 s693.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c693r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s694 : List Sig := [w1,w172,w2,w3,w4,w15]
def c694r := [p86,p14,p153,p154,p42,p161]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p694ok : Zw true (W goal) 5 s694.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c694r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s695 : List Sig := [w1,w172,w2,w3,w4,w5]
def c695r := [p10,p86,p11,p26,p2,p58,p14,p128,p154,p22,p16,p6,p78,p80,p8,p161]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p695ok : Zw true (W goal) 6 s695.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c695r.map (ZR true cuts)) (known := [s550,s693,s694])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p550ok
    · exact p693ok
    · exact p694ok
  · decide +kernel
def s696 : List Sig := [w194,w1,w2,w3,w15]
def c696r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p696ok : Zw true (W goal) 4 s696.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c696r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s697 : List Sig := [w194,w1,w2,w3,w4,w5]
def c697r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p697ok : Zw true (W goal) 5 s697.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c697r.map (ZR true cuts)) (known := [s696])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p696ok
  · decide +kernel
def s698 : List Sig := [w1,w2,w3,w195,w15]
def c698r := [p86,p37,p2,p151,p42,p98]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p698ok : Zw true (W goal) 5 s698.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c698r.map (ZR true cuts)) (known := [s696])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p696ok
  · decide +kernel
def s699 : List Sig := [w1,w2,w3,w4,w195,w5]
def c699r := [p10,p86,p11,p116,p37,p2,p150,p155,p151,p16,p73,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p699ok : Zw true (W goal) 6 s699.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c699r.map (ZR true cuts)) (known := [s697,s698])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p697ok
    · exact p698ok
  · decide +kernel
def s700 : List Sig := [w96,w1,w2,w3,w4,w15]
def c700r := [p44,p1,p2,p150,p155,p151,p42,p6,p43,p40,p45,p161]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p700ok : Zw true (W goal) 6 s700.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c700r.map (ZR true cuts)) (known := [s318,s694,s698])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p318ok
    · exact p694ok
    · exact p698ok
  · decide +kernel
def s701 : List Sig := [w96,w1,w2,w3,w4,w5]
def c701r := [p10,p0,p11,p24,p1,p2,p151,p16,p6,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p701ok : Zw true (W goal) 7 s701.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c701r.map (ZR true cuts)) (known := [s319,s551,s695,s699,s700])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p319ok
    · exact p551ok
    · exact p695ok
    · exact p699ok
    · exact p700ok
  · decide +kernel
def s702 : List Sig := [w50,w2,w3,w4,w15,w99]
def c702r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p702ok : Zw true (W goal) 5 s702.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c702r.map (ZR true cuts)) (known := [s422])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p422ok
  · decide +kernel
def s703 : List Sig := [w1,w77,w2,w3,w4,w99]
def c703r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p703ok : Zw true (W goal) 5 s703.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c703r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s704 : List Sig := [w14,w1,w2,w3,w4,w99]
def c704r := [p48,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p704ok : Zw true (W goal) 5 s704.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c704r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s705 : List Sig := [w1,w108,w2,w3,w4,w15]
def c705r := [p42,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p705ok : Zw true (W goal) 5 s705.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c705r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s706 : List Sig := [w53,w1,w2,w3,w15,w99]
def c706r := [p59]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p706ok : Zw true (W goal) 5 s706.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c706r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s707 : List Sig := [w109,w1,w2,w3,w15,w99]
def c707r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p707ok : Zw true (W goal) 5 s707.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c707r.map (ZR true cuts)) (known := [s422])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p422ok
  · decide +kernel
def s708 : List Sig := [w1,w2,w3,w4,w15,w99]
def c708r := [p12,p20,p59,p22,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p708ok : Zw true (W goal) 6 s708.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c708r.map (ZR true cuts)) (known := [s105,s425,s702,s703,s704,s705,s706,s707])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p105ok
    · exact p425ok
    · exact p702ok
    · exact p703ok
    · exact p704ok
    · exact p705ok
    · exact p706ok
    · exact p707ok
  · decide +kernel
def s709 : List Sig := [w196,w1,w2,w3,w4,w15]
def c709r := [p0,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p709ok : Zw true (W goal) 5 s709.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c709r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s710 : List Sig := [w50,w197,w2,w3,w15]
def c710r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p710ok : Zw true (W goal) 4 s710.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c710r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s711 : List Sig := [w75,w50,w1,w2,w3,w15]
def c711r := [p2,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p711ok : Zw true (W goal) 5 s711.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c711r.map (ZR true cuts)) (known := [s199,s710])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p199ok
    · exact p710ok
  · decide +kernel
def s712 : List Sig := [w50,w1,w77,w2,w3,w4]
def c712r := [p50,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p712ok : Zw true (W goal) 5 s712.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c712r.map (ZR true cuts)) (known := [s201,s320])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p201ok
    · exact p320ok
  · decide +kernel
def s713 : List Sig := [w14,w50,w1,w2,w3,w4]
def c713r := [p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p713ok : Zw true (W goal) 5 s713.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c713r.map (ZR true cuts)) (known := [s108,s202,s321])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p108ok
    · exact p202ok
    · exact p321ok
  · decide +kernel
def s714 : List Sig := [w53,w50,w1,w2,w3,w15]
def c714r := [p2,p22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p714ok : Zw true (W goal) 5 s714.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c714r.map (ZR true cuts)) (known := [s203,s710])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p203ok
    · exact p710ok
  · decide +kernel
def s715 : List Sig := [w50,w1,w2,w3,w4,w15]
def c715r := [p12,p1,p2,p58,p20,p22,p42,p43,p97,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p715ok : Zw true (W goal) 6 s715.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c715r.map (ZR true cuts)) (known := [s103,s109,s204,s322,s702,s709,s711,s712,s713,s714])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p103ok
    · exact p109ok
    · exact p204ok
    · exact p322ok
    · exact p702ok
    · exact p709ok
    · exact p711ok
    · exact p712ok
    · exact p713ok
    · exact p714ok
  · decide +kernel
def s716 : List Sig := [w1,w2,w198,w3,w4,w15]
def c716r := [p120,p42,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p716ok : Zw true (W goal) 5 s716.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c716r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s717 : List Sig := [w14,w103,w1,w4,w15]
def c717r := [p102]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p717ok : Zw true (W goal) 4 s717.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c717r.map (ZR true cuts)) (known := [s602])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p602ok
  · decide +kernel
def s718 : List Sig := [w14,w1,w77,w3,w4,w15]
def c718r := [p0,p2,p145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p718ok : Zw true (W goal) 5 s718.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c718r.map (ZR true cuts)) (known := [s717])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p717ok
  · decide +kernel
def s719 : List Sig := [w1,w77,w2,w199,w4,w15]
def c719r := [p140]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p719ok : Zw true (W goal) 5 s719.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c719r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s720 : List Sig := [w1,w200,w2,w4,w15]
def c720r := [p86]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p720ok : Zw true (W goal) 4 s720.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c720r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s721 : List Sig := [w103,w1,w2,w4,w15]
def c721r := [p10,p44,p140,p42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p721ok : Zw true (W goal) 5 s721.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c721r.map (ZR true cuts)) (known := [s323,s603,s717,s720])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p323ok
    · exact p603ok
    · exact p717ok
    · exact p720ok
  · decide +kernel
def s722 : List Sig := [w1,w77,w2,w181,w15]
def c722r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p722ok : Zw true (W goal) 4 s722.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c722r.map (ZR true cuts)) (known := [s602])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p602ok
  · decide +kernel
def s723 : List Sig := [w103,w1,w77,w2,w4,w15]
def c723r := [p142]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p723ok : Zw true (W goal) 5 s723.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c723r.map (ZR true cuts)) (known := [s717,s722])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p717ok
    · exact p722ok
  · decide +kernel
def s724 : List Sig := [w201,w1,w3,w4,w15]
def c724r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p724ok : Zw true (W goal) 4 s724.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c724r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s725 : List Sig := [w1,w77,w3,w4,w15,w52]
def c725r := [p44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p725ok : Zw true (W goal) 5 s725.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c725r.map (ZR true cuts)) (known := [s637,s724])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p637ok
    · exact p724ok
  · decide +kernel
def s726 : List Sig := [w1,w77,w2,w3,w4,w15]
def c726r := [p0,p44,p2,p122,p143,p23,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p726ok : Zw true (W goal) 6 s726.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c726r.map (ZR true cuts)) (known := [s103,s206,s240,s324,s703,s712,s716,s718,s719,s721,s723,s725])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p103ok
    · exact p206ok
    · exact p240ok
    · exact p324ok
    · exact p703ok
    · exact p712ok
    · exact p716ok
    · exact p718ok
    · exact p719ok
    · exact p721ok
    · exact p723ok
    · exact p725ok
  · decide +kernel
def s727 : List Sig := [w202,w78,w2,w4,w15]
def c727r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p727ok : Zw true (W goal) 4 s727.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c727r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s728 : List Sig := [w100,w78,w2,w3,w15]
def c728r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p728ok : Zw true (W goal) 4 s728.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c728r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s729 : List Sig := [w78,w2,w3,w4,w15]
def c729r := [p0,p44,p53,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p729ok : Zw true (W goal) 5 s729.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c729r.map (ZR true cuts)) (known := [s727,s728])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p727ok
    · exact p728ok
  · decide +kernel
def s730 : List Sig := [w78,w1,w2,w3,w4,w15]
def c730r := [p44,p2,p53,p42,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p730ok : Zw true (W goal) 5 s730.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c730r.map (ZR true cuts)) (known := [s207,s299,s325])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p207ok
    · exact p299ok
    · exact p325ok
  · decide +kernel
def s731 : List Sig := [w1,w2,w203,w4,w15]
def c731r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p731ok : Zw true (W goal) 4 s731.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c731r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s732 : List Sig := [w1,w2,w104,w4,w15]
def c732r := [p10,p132,p42,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p732ok : Zw true (W goal) 5 s732.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c732r.map (ZR true cuts)) (known := [s326,s731])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p326ok
    · exact p731ok
  · decide +kernel
def s733 : List Sig := [w1,w2,w3,w4,w15,w52]
def c733r := [p0,p44,p12,p21,p143,p23,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p733ok : Zw true (W goal) 6 s733.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c733r.map (ZR true cuts)) (known := [s110,s209,s327,s641,s725,s729,s730,s732])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p110ok
    · exact p209ok
    · exact p327ok
    · exact p641ok
    · exact p725ok
    · exact p729ok
    · exact p730ok
    · exact p732ok
  · decide +kernel
def s734 : List Sig := [w1,w64,w2,w3,w4,w15]
def c734r := [p0,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p734ok : Zw true (W goal) 5 s734.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c734r.map (ZR true cuts)) (known := [s210,s328])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p210ok
    · exact p328ok
  · decide +kernel
def s735 : List Sig := [w14,w201,w1,w3,w4]
def c735r := [p134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p735ok : Zw true (W goal) 4 s735.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c735r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s736 : List Sig := [w14,w1,w204,w3,w4]
def c736r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p736ok : Zw true (W goal) 4 s736.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c736r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s737 : List Sig := [w14,w80,w1,w3,w4]
def c737r := [p0,p44,p145,p134,p40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p737ok : Zw true (W goal) 5 s737.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c737r.map (ZR true cuts)) (known := [s211,s329,s735,s736])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p211ok
    · exact p329ok
    · exact p735ok
    · exact p736ok
  · decide +kernel
def s738 : List Sig := [w14,w80,w1,w3,w4,w15]
def c738r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p738ok : Zw true (W goal) 5 s738.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c738r.map (ZR true cuts)) (known := [s724])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p724ok
  · decide +kernel
def s739 : List Sig := [w14,w1,w2,w3,w4,w15]
def c739r := [p0,p44,p122,p21,p143,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p739ok : Zw true (W goal) 6 s739.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c739r.map (ZR true cuts)) (known := [s8,s105,s111,s212,s241,s330,s461,s476,s704,s713,s718,s734,s737,s738])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p8ok
    · exact p105ok
    · exact p111ok
    · exact p212ok
    · exact p241ok
    · exact p330ok
    · exact p461ok
    · exact p476ok
    · exact p704ok
    · exact p713ok
    · exact p718ok
    · exact p734ok
    · exact p737ok
    · exact p738ok
  · decide +kernel
def s740 : List Sig := [w1,w204,w2,w3,w4,w15]
def c740r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p740ok : Zw true (W goal) 5 s740.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c740r.map (ZR true cuts)) (known := [s736])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p736ok
  · decide +kernel
def s741 : List Sig := [w80,w1,w2,w3,w4,w15]
def c741r := [p0,p44,p2,p122,p21,p23,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p741ok : Zw true (W goal) 6 s741.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c741r.map (ZR true cuts)) (known := [s213,s331,s737,s738,s740])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p213ok
    · exact p331ok
    · exact p737ok
    · exact p738ok
    · exact p740ok
  · decide +kernel
def s742 : List Sig := [w1,w2,w3,w205,w4,w15]
def c742r := [p14,p114,p42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p742ok : Zw true (W goal) 5 s742.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c742r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s743 : List Sig := [w1,w2,w105,w3,w4,w15]
def c743r := [p10,p44,p115,p2,p150,p151,p152,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p743ok : Zw true (W goal) 6 s743.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c743r.map (ZR true cuts)) (known := [s332,s742])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p332ok
    · exact p742ok
  · decide +kernel
def s744 : List Sig := [w106,w2,w3,w206,w15]
def c744r := [p117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p744ok : Zw true (W goal) 4 s744.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c744r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s745 : List Sig := [w106,w2,w3,w4,w15]
def c745r := [p10,p44,p116,p154,p42,p97]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p745ok : Zw true (W goal) 5 s745.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c745r.map (ZR true cuts)) (known := [s744])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p744ok
  · decide +kernel
def s746 : List Sig := [w1,w106,w2,w3,w4,w15]
def c746r := [p86,p116,p2,p14,p153,p154,p42,p97]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p746ok : Zw true (W goal) 5 s746.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c746r.map (ZR true cuts)) (known := [s333])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p333ok
  · decide +kernel
def s747 : List Sig := [w107,w1,w2,w3,w4,w15]
def c747r := [p10,p44,p12,p116,p150,p155,p151,p42,p43,p40,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p747ok : Zw true (W goal) 6 s747.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c747r.map (ZR true cuts)) (known := [s334,s698,s745,s746])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p334ok
    · exact p698ok
    · exact p745ok
    · exact p746ok
  · decide +kernel
def s748 : List Sig := [w1,w197,w2,w3,w15]
def c748r := [p10,p0,p12,p1,p2,p22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p748ok : Zw true (W goal) 5 s748.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c748r.map (ZR true cuts)) (known := [s710])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p710ok
  · decide +kernel
def s749 : List Sig := [w53,w1,w2,w3,w15]
def c749r := [p10,p0,p12,p1,p2,p98]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p749ok : Zw true (W goal) 6 s749.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c749r.map (ZR true cuts)) (known := [s214,s706,s714,s748])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p214ok
    · exact p706ok
    · exact p714ok
    · exact p748ok
  · decide +kernel
def s750 : List Sig := [w1,w2,w3,w4,w15]
def c750r := [p12,p2,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p750ok : Zw true (W goal) 7 s750.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c750r.map (ZR true cuts)) (known := [s11,s112,s215,s242,s248,s335,s462,s477,s708,s715,s726,s733,s739,s741,s743,s747,s749])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p11ok
    · exact p112ok
    · exact p215ok
    · exact p242ok
    · exact p248ok
    · exact p335ok
    · exact p462ok
    · exact p477ok
    · exact p708ok
    · exact p715ok
    · exact p726ok
    · exact p733ok
    · exact p739ok
    · exact p741ok
    · exact p743ok
    · exact p747ok
    · exact p749ok
  · decide +kernel
def s751 : List Sig := [w1,w2,w3,w4,w5,w15,w99]
def c751r := [p12,p59]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p751ok : Zw true (W goal) 6 s751.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c751r.map (ZR true cuts)) (known := [s339,s429,s706])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p339ok
    · exact p429ok
    · exact p706ok
  · decide +kernel
def s752 : List Sig := [w196,w1,w2,w3,w4,w5]
def c752r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p752ok : Zw true (W goal) 5 s752.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c752r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s753 : List Sig := [w50,w1,w2,w3,w4,w5]
def c753r := [p12,p2,p58,p20,p22,p16,p6,p97,p8,p45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p753ok : Zw true (W goal) 6 s753.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c753r.map (ZR true cuts)) (known := [s113,s115,s216,s339,s428,s615,s663,s752])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p113ok
    · exact p115ok
    · exact p216ok
    · exact p339ok
    · exact p428ok
    · exact p615ok
    · exact p663ok
    · exact p752ok
  · decide +kernel
def s754 : List Sig := [w50,w1,w2,w3,w4,w5,w15]
def c754r := [p12,p1,p2,p58,p22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p754ok : Zw true (W goal) 6 s754.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c754r.map (ZR true cuts)) (known := [s217,s336,s339,s423,s714])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p217ok
    · exact p336ok
    · exact p339ok
    · exact p423ok
    · exact p714ok
  · decide +kernel
def s755 : List Sig := [w1,w2,w198,w3,w4,w5]
def c755r := [p16,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p755ok : Zw true (W goal) 5 s755.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c755r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s756 : List Sig := [w1,w77,w2,w199,w4,w5]
def c756r := [p142,p140]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p756ok : Zw true (W goal) 5 s756.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c756r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s757 : List Sig := [w103,w1,w77,w2,w4,w5]
def c757r := [p104,p142,p140]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p757ok : Zw true (W goal) 5 s757.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c757r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s758 : List Sig := [w1,w77,w2,w3,w4,w5]
def c758r := [p0,p44,p2,p122,p143,p23,p16,p6,p40,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p758ok : Zw true (W goal) 6 s758.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c758r.map (ZR true cuts)) (known := [s113,s219,s243,s337,s424,s569,s755,s756,s757])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p113ok
    · exact p219ok
    · exact p243ok
    · exact p337ok
    · exact p424ok
    · exact p569ok
    · exact p755ok
    · exact p756ok
    · exact p757ok
  · decide +kernel
def s759 : List Sig := [w1,w77,w2,w3,w4,w5,w15]
def c759r := [p10,p0,p2,p122,p23,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p759ok : Zw true (W goal) 6 s759.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c759r.map (ZR true cuts)) (known := [s569,s638,s664])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p569ok
    · exact p638ok
    · exact p664ok
  · decide +kernel
def s760 : List Sig := [w14,w1,w2,w3,w4,w5,w15]
def c760r := [p0,p21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p760ok : Zw true (W goal) 6 s760.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c760r.map (ZR true cuts)) (known := [s569,s616,s678])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p569ok
    · exact p616ok
    · exact p678ok
  · decide +kernel
def s761 : List Sig := [w1,w2,w3,w4,w5,w15]
def c761r := [p10,p0,p12,p1,p2,p16,p6,p43,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p761ok : Zw true (W goal) 7 s761.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c761r.map (ZR true cuts)) (known := [s116,s220,s244,s338,s342,s427,s430,s447,s573,s617,s642,s665,s679,s691,s700,s749,s751,s753,s754,s758,s759,s760])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p116ok
    · exact p220ok
    · exact p244ok
    · exact p338ok
    · exact p342ok
    · exact p427ok
    · exact p430ok
    · exact p447ok
    · exact p573ok
    · exact p617ok
    · exact p642ok
    · exact p665ok
    · exact p679ok
    · exact p691ok
    · exact p700ok
    · exact p749ok
    · exact p751ok
    · exact p753ok
    · exact p754ok
    · exact p758ok
    · exact p759ok
    · exact p760ok
  · decide +kernel
def s762 : List Sig := [w53,w1,w197,w2,w3,w4]
def c762r := [p10,p0,p12,p1,p2,p20,p59,p22,p72,p73,p74,p75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p762ok : Zw true (W goal) 6 s762.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c762r.map (ZR true cuts)) (known := [s748])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p748ok
  · decide +kernel
def s763 : List Sig := [w53,w1,w2,w3,w4]
def c763r := [p10,p0,p12,p1,p2,p73]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p763ok : Zw true (W goal) 7 s763.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c763r.map (ZR true cuts)) (known := [s117,s221,s245,s749,s762])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p117ok
    · exact p221ok
    · exact p245ok
    · exact p749ok
    · exact p762ok
  · decide +kernel
def s764 : List Sig := [w1,w197,w2,w3,w4,w5]
def c764r := [p10,p0,p12,p1,p2,p20,p59,p22,p16,p6,p8,p75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p764ok : Zw true (W goal) 6 s764.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c764r.map (ZR true cuts)) (known := [s748])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p748ok
  · decide +kernel
def s765 : List Sig := [w53,w1,w2,w3,w4,w5]
def c765r := [p10,p0,p12,p1,p2,p16,p6,p73,p8,p9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p765ok : Zw true (W goal) 7 s765.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c765r.map (ZR true cuts)) (known := [s222,s431,s749,s764])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p222ok
    · exact p431ok
    · exact p749ok
    · exact p764ok
  · decide +kernel
def s766 : List Sig := [w1,w2,w3,w4,w5]
def c766r := [p2,p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p766ok : Zw true (W goal) 8 s766.toFinset := by
  apply QuickFloor.node (k := 7) (cuts := c766r.map (ZR true cuts)) (known := [s3,s12,s17,s118,s120,s223,s246,s249,s343,s365,s370,s436,s440,s448,s463,s478,s485,s487,s552,s589,s618,s647,s666,s680,s682,s684,s685,s692,s701,s750,s761,s763,s765])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3ok
    · exact p12ok
    · exact p17ok
    · exact p118ok
    · exact p120ok
    · exact p223ok
    · exact p246ok
    · exact p249ok
    · exact p343ok
    · exact p365ok
    · exact p370ok
    · exact p436ok
    · exact p440ok
    · exact p448ok
    · exact p463ok
    · exact p478ok
    · exact p485ok
    · exact p487ok
    · exact p552ok
    · exact p589ok
    · exact p618ok
    · exact p647ok
    · exact p666ok
    · exact p680ok
    · exact p682ok
    · exact p684ok
    · exact p685ok
    · exact p692ok
    · exact p701ok
    · exact p750ok
    · exact p761ok
    · exact p763ok
    · exact p765ok
  · decide +kernel
theorem floor : ZY true axes goal 9 := ZxX edges p766ok
end A5_1427133896_9
open PEqualNP.Outside.L_lib_24515.Base RestrictedFloor
def rawTarget : Nat := 2531589239911674048
def target : Nat := 2531589239911674048
def axes : List Nat := [0,1,2,3,4,5]
theorem essential : ZA target axes [(0,16,17),(1,4,6),(2,2,6),(3,4,12),(4,1,17),(5,6,38)] = true := by decide +kernel
def sc : ZI := (12297829382473034410,9,[1,2,3,4,5],false)
theorem sc_ok : Zd true axes target sc := Zl (w := 1) essential A5_1427133896_9.edges A5_1427133896_9.floor (by decide +kernel)
def bank : ZP := ZR true [sc] (0,[])
theorem bank_ok : ZbY true axes target bank := by
  apply bank_valid (Z := [sc])
  · intro s hs; exact (List.mem_singleton.mp hs).symm ▸ sc_ok
  · decide
theorem signed : ZY true axes target 10 := by
  apply ZxX essential
  apply cut_at bank_ok (by decide +kernel)
  decide +kernel
end PEqualNP.Outside.L_lib_24515
open PEqualNP.Outside.L_lib_24515 PEqualNP.Outside.L_lib_24515.Base
theorem PEqualNP.Outside.L_lib_24515 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool =>
    (2531589239911674048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro hyp
  apply Zdz (T := rawTarget) (Tp := target) (V := 12) (Lf := 10) (p0 := 13) (p1 := 45) (p2 := 61) (p3 := 63) (E := [(0,16,17),(1,4,6),(2,2,6),(3,4,12),(4,1,17),(5,6,38)]) (by decide +kernel) (by decide +kernel) essential signed (by decide) _ hyp (by decide)
  intro e he
  obtain rfl := List.mem_singleton.mp he
  intro n
  exact Zrb (T := rawTarget) (l := axes.map xN) bank_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) n 2
